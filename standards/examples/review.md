# Calibration example · FE189 v1

**Editorial desk review by Codex, 17 December 2026.** The reviewer also wrote the one-pager. This is a worked scoring example, without independent review or a learner trial.

**Historical example.** This review concerns the record before trace recovery. See the [recovered archive](../../solutions/FE189/v1/traces/README.md) for current evidence.

**Asset** · An earlier, incomplete run record against [AI traces and replay](../verification.md#ai-traces-and-replay). The [solution page](../../solutions/FE189/v1/README.md) supplies context.

**Reader test.** Can I identify the checked artifact and reconstruct the sequence of model attempts? I can identify the Lean source by digest. I cannot determine which follow-ups led to that source.

| Criterion | Mark | Evidence and next edit |
| --- | --- | --- |
| 1. Manifest | 1 | The stages give model, effort and counts. Add per-attempt IDs, parentage, environment and budgets. Usage rows alone cannot establish attempt boundaries. |
| 2. Prompt order | 0 | The omissions field explicitly excludes prompts. Supply the ordered prompts and inherited state or retain the partial label. |
| 3. Shareable evidence | 1 | The check lists the digest and axioms. Attach a sanitized trajectory bundle with checksums and a redaction record. |
| 4. Replay | 1 | The solution page proposes a clean proof check and records cached compilation. Add the exact verification receipt and separate generation procedure. |

**Disposition** · Ready to describe as a partial record. Hold any claim that readers can replay the entire generation process. This finding does not challenge the proof.

**Why the distinction matters.** A reader can verify the distributed theorem even if the original sampling process is unavailable. Conversely, a perfect transcript could faithfully document a flawed argument.
