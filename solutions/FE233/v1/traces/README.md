# Reconstructing FE233 v1

**The recorded starting point is a supplied mathematical draft.** These files cover a fresh formalization and its submission checks. They are unsuitable as evidence that the model discovered the solution from the question alone.

## Starting material

- [Question and scope](inputs/question.md)
- [Scoped mathematical notes](inputs/argument.md) supplied as an untrusted input
- [Suggested imports](inputs/imports.lean) extracted from earlier work, with no proof terms

The notes draw on earlier machine-generated work. Historical assignment prompts were incomplete. No reconstruction of that earlier generation is claimed. The recorded author sessions started with the three items above. The literature comparison and edited teaching materials entered later sessions as supplied text. Each appearance is preserved in the exact prompt. Editorial selection, release packaging and the literature search are outside this generation record.

## Order of attempts

The [manifest](../provenance.json) gives full UTC dates, clocks, effort, ordered prompts and digests. In its parent field, the preceding stage records workflow order. Each session had a fresh context. Only the inputs in its prompt and the stated tools were available.

| Archive | UTC start | UTC end | Outcome |
| --- | --- | --- | --- |
| [formal-01](formal-01.zip) | 04:20:37 | 04:20:53 | Initial tool requests were declined by the noninteractive client. The editor received no calls. The import-only buffer was retained. |
| [formal-02](formal-02.zip) | 04:21:39 | 05:42:56 | The exact final buffer passed Lean and the independent kernel replay. |
| [article-01](article-01.zip) | 05:42:56 | 05:46:57 | The editor clarified how the lexicographic tie rule relates to the existential statement in Lean, and specified that the quarter-grid example starts at an off-grid report. The first statement review received the revised text. |
| [scope-01](scope-01.zip) | 05:48:59 | 05:50:57 | ACCEPT. The editor clarified the conditioning of the two draws and asked directly which prior the experiment must preserve. The revised materials went to a fresh referee. |
| [scope-02](scope-02.zip) | 05:51:31 | 05:53:00 | ACCEPT. The editor specified which sequence supplies the attaining limit in the catalog and clarified the request for a calibration check on each new report. The mathematical statement did not change. |
| [scope-03](scope-03.zip) | 05:53:45 | 05:55:12 | Statement assessment recorded. Disposition ACCEPT. |
| [reader-01](reader-01.zip) | 05:55:22 | 05:55:55 | One response to all six questions, including the counterfactual. |
| [grade-01](grade-01.zip) | 05:56:14 | 05:56:32 | 11/12, including 1/2 on the counterfactual. The reader missed the surviving movement bound and its role in comparing feasible experiments. The revised page explains both directions of the comparison. A new test uses a different initial report and grid, with the same six requirements. |
| [scope-04](scope-04.zip) | 05:57:30 | 05:58:39 | ACCEPT. The catalog now states that each forecaster learns only their own coordinate. The mathematical and teaching materials are unchanged. |
| [reader-02](reader-02.zip) | 05:59:02 | 05:59:39 | One response to all six questions, including the counterfactual. |
| [grade-02](grade-02.zip) | 05:59:58 | 06:00:11 | Cold read passed. |
| [scope-05](scope-05.zip) | 06:00:20 | 06:01:53 | Statement assessment recorded. Disposition ACCEPT. |

The first noninteractive client could not open the proof buffer. The next attempt used the same imports with access to just the four recorded workbench tools. There were 2 formalization attempts in total. A client exit code alone never establishes Lean success.

## Artifact replay

From this submission's v1 directory, with Python 3.11 or newer, inspect the code and use the following commands.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B traces/verify.py
python3 -B ../../../validate.py --json .
```

The [reconstruction script](verify.py) checks prompt and trace digests, applies successful replacements in order, compares the buffer at every compiler call and verifies the recorded commands, log segments and axiom report for successful checks. It verifies the saved bytes against [Solution.lean](../lean/Solution.lean). This operation does not execute the formal proof.

For a fresh source check use Lean 4.36.0 and [the pinned Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The [Lake manifest](../lean/lake-manifest.json) pins the full dependency graph. The following Lake commands require Elan, access to the dependency repositories and space for the compiled cache.

```sh
cd lean
lake exe cache get
lake env lean -j1 -M 3500 -o Solution.olean Solution.lean
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH leanchecker --verbose Solution'
```

Expect a successful exit and the axiom report for `FE233.resolution`. Our [release check](../lean/replay.json) used a prepopulated library and a fresh, network-isolated working directory on arm64 macOS. It compiled the identical bytes as Entry.lean and replayed module Entry. Renaming a module can change the object-file hash. We compare source hashes and the named theorem. We did not test downloading a fresh dependency cache.

## Generation replay

1. Extract one archive at a time. Use the provider, model, reasoning effort, timeout and settings in its request.json. The client path and edition root are portable labels. Supply its prompt.md verbatim. No sampler seed was exposed. The optional tool files contain the exact interface and observed calls. Fresh runs can differ.
2. For a formal turn, load initial.lean into a single-file editor. The tool schema is tools.json. Reads select the proof, supplied notes, question or latest compiler output. Reference calls select the named Mathlib modules only. An edit applies the entire ordered list atomically. A nonempty old string must be unique and an empty one appends. Preserve the buffer after a failed edit.
3. A check requests a full compile and kernel replay. A source screening refusal carries code 126 and a diagnostic without invoking Lean. A queue refusal has a separate admission record and gives no evidence of verification. For a nonfinal check only, append a newline, `#print axioms Nat.add_comm` and a newline to the temporary copy. The final check takes exactly the submitted bytes. Match the theorem and standard axioms against the records in checks/. The recording includes failed checks and retries. The workbench allowed 1,100 calls per process and 85 checks per question.
4. Use the remaining prompts in order. The blind reader gets only the stated materials and no tools. For a new sampled proof, reassess the statement and update the downstream inputs before relying on the result. The stored follow-ups reproduce the recorded branch.

## Comparing the two logs

The workbench serializes proof edits and compiler calls. Use its order to recover the file. Client-side starts can overlap while a request waits. The replay compares every workbench request with a client start and checks every client result against the server. It rejects a missing edit, an absent workbench response or a conflicting diagnostic. A call blocked before dispatch never reaches the editor.

Each dispatched call has a matching response on both channels.

## Record boundaries

Public prompts, replies, client tool events, workbench calls, accepted and rejected edits and compiler responses are preserved. Local thread identifiers become attempt labels. Machine paths in launch settings and verifier receipts become relative names. Host telemetry, process identifiers, environment credentials, orchestration internals and private model reasoning are excluded. UTC timestamps are retained. Compiler logs are unchanged. Each archive carries the available final reply, the ordered event stream and a receipt. A stopped run can have an empty final reply. The workbench ledger independently records dispatched commands and responses. Mathlib excerpts in reference outputs retain their source locations and license in the corresponding archive. They are selections with line numbers and status text. No Harbor job or timed leaderboard measurement is attributed to this version.

Checked source SHA-256 · `148e43d199cd635cf1c0d723499ea63d79280b897276e5dbcc708cbaf953a006`
