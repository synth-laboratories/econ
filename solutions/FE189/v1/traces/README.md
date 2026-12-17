# FE189 · Execution record

[Result](../README.md) · [Manifest with exact prompts](../provenance.json) · [Submitted theorem](../lean/Solution.lean)

**Research archive.** Two Harbor trials produced the argument and Lean file. Ten subsequent Codex calls produced or reviewed the explanatory assets. Each ZIP below contains one recorded invocation. The 39 calls were recovered from existing records, with no new model sampling.

## How to read the record

Each `prompt.md` is the full rendered input for that invocation. The runner made fresh calls with earlier work embedded in the prompt. The manifest therefore gives each follow-up its own attempt with a one-element prompt array. The parent identifies the immediate continuation. The inputs list also tracks earlier sources. The finish decision authorized the transition to formalization, while the revised report supplied its mathematical content.

Harbor ZIPs preserve the native request schema, structured answer, completion timestamp and compressed event stream with thread identifiers redacted. Decompress **all** concatenated gzip members. The CLI printed four warning lines before the JSON events. The first archive of each trial includes the task, controller journal, usage and selected trial metadata. The last includes the verifier output. The research reward measures report completeness. The formal reward measures compilation only.

The subsequent editorial calls have JSON events with thread identifiers redacted, stderr, original output and a timing receipt without authentication metadata. Review 1 and review 2 requested changes. Review 3 accepted revision 2. The manuscript and technical note use GitHub math delimiters. The scope report and exercise gained headings. The PDF and diagram are presentation derivatives.

## Check or replay

From the archive root, run the structural validator and then reconstruct the stored outputs offline.

```sh
python3 validate.py --json solutions/FE189/v1
python3 -B -m unittest discover -s tests -p test_fe189.py
```

The replay reads archives without executing submitted code. It applies each edit to a unique match, appends a newline and the reported addition, and compares every checkpoint with the saved source. It checks compiler feedback against the next prompt, then compares pass 26 to the submitted proof. It also checks the model outputs behind the four editorial files. The [Lean instructions](../README.md#checking-the-proof) cover compilation separately.

For a new sampling experiment, use the pinned task inputs in each first ZIP, the recorded model and effort, a fresh read-only session for each prompt, web search and shell tools disabled, and the supplied JSON schema for Harbor calls. Both Harbor trials had a four-hour cap. The formal runner mounted Lean, mathlib and tools read-only. The first Lean ZIP includes the checker and dependency manifest. Replay a single call with the stored prompt to hold inputs fixed. For an independent end-to-end attempt, substitute new reports, notes, source and compiler feedback at each handoff. Save the new run separately. Exact answers may differ.

## Coverage and limits

Complete here means all captured calls behind these research, proof and teaching assets. This is a native runner export. No ATIF file was present. No private reasoning, host authentication or learner assessment is included. The later student exercise responses and grading did not feed these assets. Model snapshots, undocumented sampling defaults and exact historical runner binaries are unavailable. The package has not been cleared for public release.

## Calls in order

| Call | Evidence | Outcome |
| --- | --- | --- |
| 1 | [research-01](research-01.zip) | research draft |
| 2 | [research-02](research-02.zip) | revised report selected for formalization |
| 3 | [research-03](research-03.zip) | finish decision |
| 4 | [lean-01](lean-01.zip) | compiled |
| 5 | [lean-02](lean-02.zip) | Compiler error |
| 6 | [lean-03](lean-03.zip) | compiled |
| 7 | [lean-04](lean-04.zip) | Compiler error |
| 8 | [lean-05](lean-05.zip) | Compiler error |
| 9 | [lean-06](lean-06.zip) | Compiler error |
| 10 | [lean-07](lean-07.zip) | Compiler error |
| 11 | [lean-08](lean-08.zip) | Compiler error |
| 12 | [lean-09](lean-09.zip) | Compiler error |
| 13 | [lean-10](lean-10.zip) | compiled |
| 14 | [lean-11](lean-11.zip) | Compiler error |
| 15 | [lean-12](lean-12.zip) | Compiler error |
| 16 | [lean-13](lean-13.zip) | Compiler error |
| 17 | [lean-14](lean-14.zip) | Compiler error |
| 18 | [lean-15](lean-15.zip) | Compiler error |
| 19 | [lean-16](lean-16.zip) | Compiler error |
| 20 | [lean-17](lean-17.zip) | Compiler error |
| 21 | [lean-18](lean-18.zip) | Compiler error |
| 22 | [lean-19](lean-19.zip) | Compiler error |
| 23 | [lean-20](lean-20.zip) | Compiler error |
| 24 | [lean-21](lean-21.zip) | Compiler error |
| 25 | [lean-22](lean-22.zip) | Compiler error |
| 26 | [lean-23](lean-23.zip) | Compiler error |
| 27 | [lean-24](lean-24.zip) | Compiler error |
| 28 | [lean-25](lean-25.zip) | Compiler error |
| 29 | [lean-26](lean-26.zip) | compiled · selected proof |
| 30 | [audit](audit.zip) | Scope review |
| 31 | [manuscript](manuscript.zip) | Initial manuscript |
| 32 | [review1](review1.zip) | Revise |
| 33 | [revision1](revision1.zip) | First revision |
| 34 | [review2](review2.zip) | Revise |
| 35 | [revision2](revision2.zip) | Selected manuscript |
| 36 | [review3](review3.zip) | Accept |
| 37 | [one-pager](one-pager.zip) | Technical note |
| 38 | [lesson](lesson.zip) | Lesson used to draft the exercise |
| 39 | [challenge](challenge.zip) | Counterfactual exercise |
