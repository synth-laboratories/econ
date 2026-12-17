"""Offline FrontierEcon solution package checks. Never execute submitted code."""

import argparse
import hashlib
import json
import re
import sys
import tomllib
from datetime import datetime
from pathlib import Path
from urllib.parse import unquote, urlsplit

MAX_TEXT = 16 * 1024 * 1024
# Repeated full-source follow-ups can exceed the per-document limit.
MAX_PROVENANCE = 64 * 1024 * 1024
DIGEST = r"[0-9a-f]{64}"


def valid_interval(start, end):
    if not all(filled(t) and t.endswith("Z") for t in (start, end)):
        return False
    try:
        return datetime.fromisoformat(start) <= datetime.fromisoformat(end)
    except ValueError:
        return False


def filled(value):
    return isinstance(value, str) and bool(value.strip())


def strings(value):
    return isinstance(value, list) and bool(value) and all(map(filled, value))


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key {key}")
        result[key] = value
    return result


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def reject_constant(value):
    raise ValueError(f"invalid JSON constant {value}")


class Validator:
    def __init__(self, folder, draft):
        self.root = folder.resolve()
        self.archive = self.root.parents[2] if len(self.root.parents) >= 3 else self.root
        self.draft = draft
        self.errors = []
        self.warnings = []

    def require(self, condition, message):
        if not condition:
            self.errors.append(message)
        return condition

    def file(self, name):
        path = self.root / name
        if not self.require(
            path.resolve().is_relative_to(self.root), f"{name}: outside submission"
        ):
            return None
        if not self.require(path.is_file() and path.stat().st_size, f"{name}: missing or empty"):
            return None
        return path

    def text(self, name):
        path = self.file(name)
        limit = MAX_PROVENANCE if name == "provenance.json" else MAX_TEXT
        if not path or not self.require(
            path.stat().st_size <= limit, f"{name}: exceeds {limit // (1024 * 1024)} MiB"
        ):
            return ""
        content = path.read_text(encoding="utf-8")
        self.require(content.strip(), f"{name}: blank")
        self.require(not re.search(r"\{\{TODO\b", content), f"{name}: unfilled template")
        return content

    def metadata(self, name):
        content = self.text(name)
        if not content:
            return {}
        try:
            obj = json.loads(
                content, object_pairs_hook=unique_object, parse_constant=reject_constant
            )
        except ValueError as exc:
            self.errors.append(f"{name}: {exc}")
            return {}
        if not self.require(isinstance(obj, dict), f"{name}: expected JSON object"):
            return {}
        if name != "lean/check.json":
            for field, expected in (
                ("problem", self.root.parent.name),
                ("version", self.root.name),
            ):
                self.require(obj.get(field) == expected, f"{name}: {field} must match {expected}")
        return obj

    def markdown(self, name):
        text = self.text(name)
        # Inspect ordinary inline links, excluding fenced examples.
        prose = re.sub(r"(?ms)^```.*?^```[^\n]*", "", text)
        for link in re.findall(r"\]\(([^)\s]+)\)", prose):
            url = urlsplit(link)
            if url.scheme in ("https", "http", "mailto"):
                continue
            if not url.path and link.startswith("#"):
                continue
            path = unquote(url.path)
            dest = ((self.root / name).parent / path).resolve()
            self.require(
                not url.scheme
                and not url.netloc
                and path
                and not Path(path).is_absolute()
                and dest.is_relative_to(self.archive)
                and dest.exists(),
                f"{name}: broken or nonportable link {link}",
            )
        return text

    def check_lean(self, check):
        source = self.file("lean/Solution.lean")
        toolchain = self.text("lean/lean-toolchain").strip()
        config = tomllib.loads(self.text("lean/lakefile.toml"))
        deps = config.get("require")
        self.require(
            isinstance(deps, list)
            and any(
                isinstance(d, dict)
                and d.get("name") == "mathlib"
                and filled(d.get("rev"))
                and re.fullmatch("[a-f0-9]{40}", d["rev"])
                for d in deps
            ),
            "lean/lakefile.toml: pin mathlib to a commit",
        )
        if not self.require(isinstance(check, dict), "Missing Lean check record"):
            return
        self.require(check.get("source") == "lean/Solution.lean", "Lean check: wrong source")
        if source:
            self.require(digest(source) == check.get("sha256"), "Lean source SHA-256 mismatch")
            code = self.text("lean/Solution.lean")
            theorem = check.get("theorem")
            self.require(
                filled(theorem)
                and re.search(r"(?m)^\s*#print\s+axioms\s+" + re.escape(theorem) + r"\s*$", code),
                "Lean: missing #print axioms for reported theorem",
            )
        version = check.get("lean")
        self.require(
            filled(version)
            and re.fullmatch(r"\d+\.\d+\.\d+", version)
            and toolchain == f"leanprover/lean4:v{version}",
            "Lean toolchain mismatch",
        )
        self.require(filled(check.get("environment")), "Missing Lean environment")
        self.require(
            type(check.get("exit_code")) is int and check["exit_code"] == 0,
            "Lean check did not report success",
        )
        axioms = check.get("axioms")
        self.require(
            axioms == []
            or (strings(axioms) and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}),
            "Missing or unexpected Lean axioms",
        )

    def attempts(self, record, stages):
        attempts = record.get("attempts")
        complete = record.get("trace_status") == "complete"
        if complete:
            self.require(record.get("omissions") == "", "Complete trace must have empty omissions")
            self.require(filled(record.get("replay")), "Missing replay instructions")
        else:
            self.require(
                record.get("trace_status") == "partial" and filled(record.get("omissions")),
                "Expected complete or documented partial trace",
            )
            target = self.warnings if self.draft else self.errors
            target.append(
                "Partial AI record. Supply ordered prompts, attempts, trace hashes and replay instructions."
            )
            if attempts is None:
                return
        if not self.require(isinstance(attempts, list) and attempts, "Missing ordered attempts"):
            return
        seen = set()
        covered = set()
        for i, run in enumerate(attempts):
            prefix = f"attempts[{i}]"
            if not self.require(isinstance(run, dict), f"{prefix}: expected object"):
                continue
            for key in (
                "id",
                "stage",
                "model",
                "effort",
                "started",
                "ended",
                "settings",
                "inherited",
                "outcome",
                "trace",
                "sha256",
            ):
                self.require(filled(run.get(key)), f"{prefix}: missing {key}")
            self.require(strings(run.get("prompts")), f"{prefix}: missing ordered prompts")
            self.require(
                valid_interval(run.get("started"), run.get("ended")),
                f"{prefix}: invalid UTC interval",
            )
            parent = run.get("parent")
            self.require(
                "parent" in run and (parent is None or (filled(parent) and parent in seen)),
                f"{prefix}: parent must be null or an earlier attempt",
            )
            if filled(run.get("id")):
                self.require(run["id"] not in seen, f"{prefix}: duplicate id")
                seen.add(run["id"])
            stage = run.get("stage")
            if self.require(filled(stage) and stage in stages, f"{prefix}: unknown stage"):
                covered.add(stage)
                self.require(
                    run.get("model") in stages[stage]["models"]
                    and run.get("effort") in stages[stage]["efforts"],
                    f"{prefix}: model or effort mismatch",
                )
            sha = run.get("sha256")
            self.require(filled(sha) and re.fullmatch(DIGEST, sha), f"{prefix}: invalid SHA-256")
            trace = run.get("trace")
            if filled(trace):
                url = urlsplit(trace)
                if url.scheme == "https" and url.hostname:
                    self.warnings.append(f"{prefix}: verify external trace and digest separately")
                elif self.require(
                    not url.scheme and not Path(trace).is_absolute(),
                    f"{prefix}: use a relative path or HTTPS",
                ):
                    path = self.file(trace)
                    if path:
                        self.require(digest(path) == sha, f"{prefix}: trace SHA-256 mismatch")
        if complete:
            self.require(covered == set(stages), "Missing attempts for declared stage")

    def provenance(self, record):
        rows = record.get("stages")
        if not self.require(isinstance(rows, list) and rows, "Missing AI stages"):
            return
        stages = {}
        for row in rows:
            if self.require(
                isinstance(row, dict)
                and filled(row.get("stage"))
                and strings(row.get("models"))
                and strings(row.get("efforts")),
                "Invalid stage, models or efforts",
            ):
                self.require(row["stage"] not in stages, "Duplicate stage")
                stages[row["stage"]] = row
        self.attempts(record, stages)

    def run(self):
        self.require(
            self.root.parent.parent.name == "solutions"
            and re.fullmatch(r"FE[1-9][0-9]*", self.root.parent.name)
            and re.fullmatch(r"v[1-9][0-9]*", self.root.name),
            "Expected solutions/FE<number>/v<number>",
        )
        if not self.require(self.root.is_dir(), "Submission directory missing"):
            return
        meta = self.metadata("submission.json")
        author = meta.get("authorship")
        self.require(author in ("human", "ai-assisted", "model-generated"), "Invalid authorship")
        if author == "model-generated":
            if "credits" not in meta:
                self.warnings.append(
                    "Missing model design and compute credits on legacy submission"
                )
            for field in ("author", "authors", "byline", "solution_credit"):
                self.require(not meta.get(field), "AI-generated solutions have no byline")
        if "credits" in meta:
            credits = meta["credits"]
            self.require(
                isinstance(credits, dict)
                and set(credits) == {"model_design", "compute"}
                and all(
                    strings(names) and all("{{TODO" not in n for n in names)
                    for names in credits.values()
                ),
                "Credits must list only model design and compute suppliers",
            )
        self.require(type(meta.get("lean")) is bool, "lean must be a boolean")
        self.markdown("README.md")
        self.markdown("summary.md")
        self.markdown("review/scope.md")
        for name in ("exercise.md", "one-pager.md", "manuscript.md"):
            if (self.root / name).exists():
                self.markdown(name)
        if (self.root / "paper.pdf").exists():
            pdf = self.file("paper.pdf")
            if pdf:
                with pdf.open("rb") as stream:
                    self.require(stream.read(5) == b"%PDF-", "Invalid PDF header")
        else:
            self.require(
                (self.root / "manuscript.md").is_file(), "Supply manuscript.md or paper.pdf"
            )
        record = {}
        if author != "human" or (self.root / "provenance.json").exists():
            record = self.metadata("provenance.json")
            self.provenance(record)
        if meta.get("lean") is True:
            if "check" in record:
                self.require(
                    not (self.root / "lean/check.json").exists(), "Use only one Lean check record"
                )
                self.check_lean(record["check"])
            else:
                self.check_lean(self.metadata("lean/check.json"))
        else:
            self.require(
                not (self.root / "lean").exists() and "check" not in record,
                "Declare lean=true for formal evidence",
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path)
    parser.add_argument("--draft", action="store_true", help="allow documented partial AI records")
    parser.add_argument("--json", action="store_true", help="print a machine-readable report")
    args = parser.parse_args()
    try:
        validator = Validator(args.submission, args.draft)
        validator.run()
        errors, warnings = validator.errors, validator.warnings
    except (OSError, ValueError, RuntimeError) as exc:
        errors, warnings = [str(exc)], []
    mode = "draft" if args.draft else "submission"
    if args.json:
        print(
            json.dumps(
                {"mode": mode, "ok": not errors, "errors": errors, "warnings": warnings}, indent=2
            )
        )
    else:
        for message in warnings:
            print(f"WARNING {message}")
        for message in errors:
            print(f"ERROR {message}")
        print(
            f"{'FAIL' if errors else 'PASS'} {mode} structure · {len(errors)} errors · {len(warnings)} warnings"
        )
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
