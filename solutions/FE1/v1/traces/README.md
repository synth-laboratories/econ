# Execution evidence

The archives cover the original research, review and formalization calls, including the continuation after a Harbor upload failure, and the original editorial calls through the failed revision. The unchanged checkpoint was recompiled locally before continuing. The final offline verification is separate from Harbor. The failure description omits local paths. The companion proof, additional reviews and teaching materials were produced separately in Codex. See traces/editorial for outputs. Native session event streams are unavailable. Host authentication omitted. Historical sampler defaults unavailable.

Each archive contains one call. Read prompt.md and the recorded answer. Harbor events use gzip compression with CLI warnings preceding the JSON events. Each unchanged prompt includes its inherited inputs. A fresh sample may differ.



- [theory-1220-fe-001-001](theory-1220-fe-001-001.zip) · reasoning / checkpoint

- [theory-1220-fe-001-002](theory-1220-fe-001-002.zip) · reasoning / checkpoint

- [theory-1220-fe-001-003](theory-1220-fe-001-003.zip) · finish_check / early_finish / finished

- [nl-review-001-8e75fd17b6](nl-review-001-8e75fd17b6.zip) · nl-review-001-8e75fd17b6

- [theory-1220-lean-fe-001-001](theory-1220-lean-fe-001-001.zip) · reasoning / compiling / compiled

- [theory-1220-lean-fe-001-002](theory-1220-lean-fe-001-002.zip) · reasoning / compiling / compiler_error

- [theory-1220-lean-fe-001-003](theory-1220-lean-fe-001-003.zip) · reasoning / compiling / compiler_error

- [theory-1220-lean-fe-001-004](theory-1220-lean-fe-001-004.zip) · reasoning / compiling / compiler_error

- [theory-1220-lean-fe-001-005](theory-1220-lean-fe-001-005.zip) · reasoning / compiling / compiled

- [theory-1220-lean-fe-001-006](theory-1220-lean-fe-001-006.zip) · reasoning / compiling / compiler_error

- [theory-1220-lean-fe-001-007](theory-1220-lean-fe-001-007.zip) · reasoning / compiling / compiler_error

- [theory-1220-lean-fe-001-008](theory-1220-lean-fe-001-008.zip) · reasoning / compiling / compiler_error

- [theory-1220-lean-fe-001-009](theory-1220-lean-fe-001-009.zip) · reasoning / rejected

- [theory-1220-lean-fe-001-010](theory-1220-lean-fe-001-010.zip) · reasoning / Docker upload failed

- [offline-001-001](offline-001-001.zip) · reasoning / compiling / compiler_error

- [offline-001-002](offline-001-002.zip) · reasoning / compiling / compiler_error

- [offline-001-003](offline-001-003.zip) · reasoning / compiling / compiler_error

- [offline-001-004](offline-001-004.zip) · reasoning / compiling / compiler_error

- [offline-001-005](offline-001-005.zip) · reasoning / compiling / compiler_error

- [offline-001-006](offline-001-006.zip) · reasoning / compiling / compiler_error

- [offline-001-007](offline-001-007.zip) · reasoning / compiling / compiler_error

- [offline-001-008](offline-001-008.zip) · reasoning / compiling / compiled

- [offline-001-009](offline-001-009.zip) · reasoning / compiling / compiled / candidate_for_review / finished

- [audit](audit.zip) · audit

- [manuscript](manuscript.zip) · manuscript

- [review1](review1.zip) · review1

- [revision1-failed](revision1-failed.zip) · Usage limit, no revision returned. Digest refers to events

## Absolute-moment supplement

The original agent run ends with the submitted Solution.lean. During editorial review an OpenAI Codex agent wrote Paper.lean separately after comparing the benchmark and the paper. The supplement imports Solution and provides an additional checked corollary. It was outside the Harbor solver and teaching runs. The archived production calls cover the original submission. They do not capture the editorial conversation or the independent literature searches. See [compiler output](paper-replay.txt).

To check both files after installing the pinned dependencies, run these commands from the lean directory.

```sh
lake env lean -o Solution.olean Solution.lean
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean Paper.lean'
```

[Independent reviews, teaching materials and assessment](editorial/README.md)

The published exposition includes editorial scope and attribution notes and the independent verification result. Original responses remain in the archives.
