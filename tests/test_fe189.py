"""Reconstruct the FE189 checkpoints without running any model or submitted code."""

import gzip
import hashlib
import json
import unittest
import zipfile
from pathlib import Path

VERSION = Path(__file__).resolve().parents[1] / "solutions/FE189/v1"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def rendered(text):
    return (
        text.replace(r"\(", "$")
        .replace(r"\)", "$")
        .replace(r"\[", "$$")
        .replace(r"\]", "$$")
        .replace(r"\$$4pt]", r"\\[4pt]")
        .strip()
    )


class RecoveredTraces(unittest.TestCase):
    def test_replay(self):
        record = json.loads((VERSION / "provenance.json").read_bytes())
        archives = {p.stem: p for p in (VERSION / "traces").glob("*.zip")}
        self.assertEqual(len(archives), 39)
        runs = record["attempts"]
        self.assertEqual(len(runs), 39)
        outputs = {}
        source = ""
        feedback = b""
        for index, run in enumerate(runs):
            name = run["id"]
            archive = archives.pop(name)
            self.assertEqual(archive.relative_to(VERSION).as_posix(), run["trace"])
            self.assertEqual(digest(archive.read_bytes()), run["sha256"])
            with zipfile.ZipFile(archive) as z:
                self.assertIsNone(z.testzip())
                prompt = z.read("prompt.md")
                self.assertEqual(run["prompts"], [prompt.decode()])
                self.assertTrue(run["inherited"].endswith(digest(prompt)))
                self.assertEqual(run["parent"], run["inputs"][0] if run["inputs"] else None)
                for parent in run["inputs"]:
                    self.assertIn(parent, outputs)
                    if parent != "research-03":
                        self.assertTrue(outputs[parent].strip() in prompt, name)
                if index < 29:
                    raw = gzip.decompress(z.read("events.jsonl.gz"))
                    events = [
                        json.loads(line) for line in raw.splitlines() if line.startswith(b"{")
                    ]
                    self.assertEqual(events[-1]["type"], "turn.completed")
                    call = json.loads(z.read("call.json"))
                    self.assertEqual(call["usage"]["turns"], [events[-1]["usage"]])
                    answer = json.loads(z.read("answer.json"))
                    self.assertEqual(json.loads(events[-2]["item"]["text"]), answer)
                    if index in (0, 3):
                        journal = [
                            json.loads(s)["event"]
                            for s in z.read("controller/progress.jsonl").splitlines()
                        ]
                        self.assertEqual(
                            journal.count("reasoning") + journal.count("finish_check"),
                            3 if index == 0 else 26,
                        )
                        self.assertEqual(journal[-1], "finished")
                        if index == 3:
                            results = [e for e in journal if e in ("compiler_error", "compiled")]
                            self.assertEqual(results.count("compiler_error"), 22)
                            self.assertEqual(results.count("compiled"), 4)
                    if index < 2:
                        out = z.read("draft.md")
                        self.assertEqual(answer["content"].strip(), out.decode().strip())
                    elif index == 2:
                        out = z.read("decision.json")
                        self.assertEqual(answer, json.loads(out))
                        self.assertEqual(answer["decision"], "finish")
                    else:
                        self.assertTrue(feedback.strip() in prompt)
                        for edit in answer["edits"]:
                            self.assertEqual(source.count(edit["before"]), 1)
                            source = source.replace(edit["before"], edit["after"], 1)
                        source += "\n" + answer["append"]
                        out = z.read("candidate.lean")
                        self.assertTrue(source.encode() == out, name)
                        self.assertEqual(z.read("notes.md").decode(), answer["notes"])
                        feedback = z.read("compiler.txt")
                        self.assertTrue(run["outcome"].startswith(results[index - 3]))
                else:
                    out = z.read("answer.md")
                    receipt = json.loads(z.read("receipt.json"))
                    self.assertEqual(receipt["input_sha"], digest(prompt))
                    self.assertEqual(receipt["output_sha"], digest(out))
                    events = [json.loads(s) for s in z.read("events.jsonl").splitlines()]
                    self.assertEqual(events[-1]["type"], "turn.completed")
                    self.assertTrue(events[-2]["item"]["text"].strip() == out.decode().strip())
                self.assertTrue(run["outcome"].endswith(digest(out)))
                outputs[name] = out
        self.assertTrue(outputs["lean-26"] == (VERSION / "lean/Solution.lean").read_bytes())
        for call, path in (
            ("revision2", "manuscript.md"),
            ("one-pager", "summary.md"),
            ("audit", "review/scope.md"),
            ("challenge", "exercise.md"),
        ):
            text = rendered(outputs[call].decode())
            if call == "audit":
                text = text.replace(
                    "ACCEPT",
                    "# Model review of FE189\n\n**Verdict** · Accepted for the benchmark formulation, subject to the limitations below.",
                    1,
                ).replace("**Conclusion:**", "**Conclusion.**")
            if call == "challenge":
                text = (
                    "# What changes if private errors are correlated?\n\n[Setting](summary.md)\n\n"
                    + text
                )
            self.assertTrue(text == (VERSION / path).read_text().strip(), path)
