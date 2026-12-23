"""Reconstruct the recorded Lean buffer from the public traces, without running Lean."""

from __future__ import annotations

import hashlib
import io
import json
import re
import sys
import zipfile
from collections import Counter
from pathlib import Path

MAX_TRACE = 250 * 1024 * 1024


def need(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def digest(source: bytes) -> str:
    return hashlib.sha256(source).hexdigest()


def load_trace(root: Path, row: dict) -> zipfile.ZipFile:
    path = (root / row["trace"]).resolve()
    need(
        path.parent == root / "traces" and path.stat().st_size <= MAX_TRACE,
        "trace path",
    )
    blob = path.read_bytes()
    need(digest(blob) == row["sha256"], "trace digest")
    bundle = zipfile.ZipFile(io.BytesIO(blob))
    need(sum(f.file_size for f in bundle.infolist()) <= MAX_TRACE, "archive size")
    need(len(bundle.namelist()) == len(set(bundle.namelist())), "duplicate file")
    return bundle


def key(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"), sort_keys=True)


def reconcile(events, tools, preview=False):
    """Keep both channels. Only the single-file workbench determines mutation order."""
    requested = {}
    completed = set()
    denied = set()
    copies = Counter()
    for event in events:
        item = event.get("item", {})
        if item.get("type") != "mcp_tool_call":
            continue
        name, args = item["tool"], item["arguments"]
        need(
            item["server"] == "formal"
            and name in {"read", "reference", "edit", "check"},
            "tool type",
        )
        ident = item["id"]
        if event["type"] == "item.started":
            need(ident not in requested, "duplicate start")
            requested[ident] = (name, key(args))
            continue
        need(
            event["type"] == "item.completed"
            and ident not in completed
            and requested.get(ident) == (name, key(args)),
            "call order",
        )
        completed.add(ident)
        result = item["result"]
        if result is None:
            need(
                item["status"] == "failed"
                and "approval is unavailable" in item["error"]["message"],
                "unknown client failure",
            )
            denied.add(ident)
            continue
        need(item["status"] in ("completed", "failed"), "tool status")
        copies[name, key(args), key(result["content"]), item["status"] == "failed"] += 1
    starts = Counter(r for ident, r in requested.items() if ident not in denied)
    ordered = []
    recorded = Counter()
    if preview and len(tools) % 2:
        tools = tools[:-1]
    for call, reply in zip(tools[::2], tools[1::2], strict=True):
        name = call["name"]
        need(
            call["kind"] == "call"
            and reply["kind"] == "response"
            and reply["name"] == name,
            "tool pair",
        )
        need(call["utc_ms"] <= reply["utc_ms"], "workbench time")
        args = call["args"]
        sig = name, key(args)
        need(starts[sig] > 0, "missing client start")
        starts[sig] -= 1
        result = reply["result"]
        recorded[name, key(args), key(result["content"]), result["isError"]] += 1
        ordered.append((name, args, result))
    need(not any(starts.values()) or preview, "unrecorded dispatch")
    for response, count in copies.items():
        tool = response[0]
        why = {"edit": "edit digest", "check": "check response"}.get(
            tool, "tool response"
        )
        need(recorded[response] >= count, why + " disagreement")
    extra = recorded - copies
    if not preview:
        need(all(tag[0] == "check" for tag in extra), "unexplained response")
        need(
            all(
                requested[ident][0] == "check"
                for ident in requested
                if ident not in completed
            ),
            "unfinished client tool",
        )
        need(
            sum(extra.values()) == len(requested) - len(completed),
            "response accounting",
        )
    report = {
        "client_starts": len(requested),
        "client_finishes": len(completed),
        "blocked_before_dispatch": len(denied),
        "workbench_pairs": len(ordered),
        "client_starts_without_finish": sorted(set(requested) - completed),
        "checks_without_client_copy": [
            json.loads(tag[2])[0]["text"].splitlines()[0]
            for tag in extra.elements()
            if tag[0] == "check"
        ],
    }
    return ordered, report


def validate_kernel(kernel: dict, tag: str, log: bytes, task: str, final: bool):
    """Check every recorded step against its segment of the unchanged log."""
    steps = kernel["steps"]
    need(kernel["source"] == tag and len(steps) == 3, "kernel input")
    commands = [
        ["lean", "--version"],
        ["lean", "-j1", "-M", "3500", "-o", "Entry.olean", "Entry.lean"],
        ["leanchecker", "--verbose", "Entry"],
    ]
    offset = 0
    chunks = []
    for step, expected in zip(steps, commands, strict=True):
        need(step["exit"] == 0 and step["argv"] == expected, "kernel invocation")
        n = step["log_bytes"]
        need(type(n) is int and 0 <= n <= len(log) - offset, "kernel log size")
        part = log[offset : offset + n]
        need(step["log_sha256"] == digest(part), "kernel log segment")
        chunks.append(part)
        offset += n
    need(offset == len(log), "log tail")
    need(b"4.36.0" in chunks[0] and b"replaying Entry" in chunks[2], "kernel evidence")
    output = chunks[1].decode()
    need(
        not re.search(r"\bsorryAx\b|uses 'sorry'|: error", output), "compiler rejection"
    )
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    need(reports == kernel["axioms"], "axiom report")
    for group in reports:
        axioms = {value.strip() for value in group.split(",")}
        need(
            axioms <= {"propext", "Classical.choice", "Quot.sound"},
            "axiom outside baseline",
        )
    if final:
        headline = re.escape(task) + r"\.resolution"
        report = r"['‘]?" + headline + r"['’]?\s+depends on axioms:\s*\[([^\]]*)\]"
        need(
            len(reports) == 1 and re.findall(report, output) == reports,
            "principal axiom report",
        )


def check_source(buffer: str, final: bool) -> str:
    source = buffer if final else buffer + "\n#print axioms Nat.add_comm\n"
    return digest(source.encode())


def verify_admission(bundle: zipfile.ZipFile, request: dict, buffer: str, counts: dict):
    """A refused local check has no compiler evidence and can never qualify a file."""
    counts["admissions_refused"] = counts.get("admissions_refused", 0) + 1
    number = counts["checks"] + counts["admissions_refused"]
    sequence = f"check-{number:03}"
    prefix = "checks/" + sequence
    receipt = json.loads(bundle.read(prefix + ".admission.json"))
    final = request["final"]
    need(
        receipt["sequence"] == sequence
        and receipt["final"] == final
        and receipt["source_sha256"] == check_source(buffer, final),
        "refused input",
    )
    need(
        receipt["status"] == "local_queue_timeout"
        and receipt["released"] - receipt["queued"] >= 2400
        and receipt["controller_exit"] != 0
        and receipt["compiler_started"] is False
        and re.fullmatch(r"[a-f0-9]{64}", receipt["controller_sha256"]),
        "pre-compiler interruption",
    )
    need(
        [p for p in bundle.namelist() if p.startswith(prefix + ".")]
        == [prefix + ".admission.json"],
        "ambiguous check",
    )


def verify_attempt(
    bundle: zipfile.ZipFile, row: dict, buffer: str, counts: dict
) -> str:
    recipe = json.loads(bundle.read("request.json"))
    prompt = bundle.read("prompt.md")
    need(digest(prompt) == recipe["prompt_sha256"], "prompt digest")
    need(row["prompts"] == [prompt.decode()], "prompt changed")
    need(row["model"] == recipe["model"] and row["effort"] == recipe["effort"], "model")
    receipt = json.loads(bundle.read("receipt.json"))
    need(
        receipt["started"] == row["started"] and receipt["ended"] == row["ended"],
        "clock",
    )
    formal = recipe["role"] == "formal"
    if formal:
        need(bundle.read("initial.lean").decode() == buffer, "broken proof handoff")
        need(
            prompt.endswith(
                ("Initial buffer SHA-256 " + digest(buffer.encode()) + "\n").encode()
            ),
            "initial digest",
        )
    events = [
        json.loads(line)["event"] for line in bundle.read("events.jsonl").splitlines()
    ]
    need(len(events) == receipt["state"]["events"], "event count")
    outputs = [
        e["item"]["text"]
        for e in events
        if e.get("item", {}).get("type") == "agent_message"
        and e["item"].get("phase") == "final_answer"
    ]
    preview = receipt["stopped"] == "preview"
    need(not preview or row["ended"] is None, "invalid preview")
    tools = []
    if "workbench.jsonl" in bundle.namelist():
        tools = [
            json.loads(line) for line in bundle.read("workbench.jsonl").splitlines()
        ]
    ordered, report = reconcile(events, tools, preview)
    need(formal or report["client_starts"] == 0, "unexpected tool")
    if not preview:
        need(report == receipt["capture"] == row["capture"], "channel accounting")
        need(report["client_finishes"] == receipt["tool_calls"], "tool count")
    counts["rejections"] += report["blocked_before_dispatch"]
    for name, args, result in ordered:
        reply = result["content"][0]["text"]
        if result["isError"]:
            if (
                name == "check"
                and reply
                == "No verifier receipt. Contact coordinator without retrying."
            ):
                verify_admission(bundle, args, buffer, counts)
            counts["rejections"] += 1
            continue
        if name == "edit":
            for change in args["changes"]:
                old, new = change["old"], change["new"]
                need(not old or buffer.count(old) == 1, "edit target")
                buffer = buffer.replace(old, new, 1) if old else buffer + new
            need(digest(buffer.encode()) in reply, "edit digest")
            counts["edits"] += 1
        if name == "check":
            counts["checks"] += 1
            number = counts["checks"] + counts.get("admissions_refused", 0)
            prefix = f"checks/check-{number:03}"
            need(prefix + ".admission.json" not in bundle.namelist(), "ambiguous check")
            final = args["final"]
            tag = check_source(buffer, final)
            check = json.loads(bundle.read(prefix + ".json"))
            need(
                check["source_sha256"] == tag and check["final"] == final,
                "compiled input",
            )
            need(
                check["log_sha256"] == digest(bundle.read(prefix + ".log")),
                "compiler log",
            )
            status = "PASSED" if check["passed"] else "FAILED"
            expected = f"{status} check-{number:03} (final={final}, SHA-256 {tag})"
            need(reply.startswith(expected), "check response")
            if check["passed"]:
                kernel = json.loads(bundle.read(prefix + ".kernel.json"))
                need(
                    check["code"] == 0 and check["controller_exit"] == 0,
                    "verification status",
                )
                validate_kernel(
                    kernel, tag, bundle.read(prefix + ".log"), recipe["task"], final
                )
                if final:
                    counts["verified"] = tag
    if receipt["success"]:
        need(
            outputs
            and outputs[-1].strip() == bundle.read("answer.md").decode().strip(),
            "answer",
        )
    return buffer


def verify(root: Path) -> None:
    record = json.loads((root / "provenance.json").read_text())
    counts = {"edits": 0, "rejections": 0, "checks": 0, "verified": ""}
    buffer = (root / "traces/inputs/imports.lean").read_text()
    for run in record["attempts"]:
        need(bool(run["ended"]), "publication cannot include a preview")
        with load_trace(root, run) as bundle:
            buffer = verify_attempt(bundle, run, buffer, counts)
    proof = (root / "lean/Solution.lean").read_bytes()
    need(buffer.encode() == proof, "distributed proof differs")
    need(
        counts["verified"] == digest(proof) == record["check"]["sha256"],
        "unverified proof",
    )
    need(
        re.search(
            r"(?m)^#print axioms " + re.escape(record["check"]["theorem"]) + r"\s*$",
            buffer,
        )
        is not None,
        "principal theorem",
    )
    print(record["problem"], json.dumps(counts))


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("Run this file without arguments.")
    verify(Path(__file__).resolve().parents[1])
