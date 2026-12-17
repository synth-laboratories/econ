# Verification and provenance

[Standards](README.md) · [Review form](review-form.md)

## Lean package

1. Identify the source digest, exact declaration, Lean toolchain, mathlib revision and dependency lock. Give working-directory-specific commands and expected output. Separate a cached build from a clean checkout test.
2. Recheck the distributed source. Record date, environment, commands, exit status, warnings, log and the output of `#print axioms` for each headline result. Explain every extra assumption. Check for placeholders and skipped obligations.
3. Map economic definitions, quantifiers and conclusions to declarations. State which numerical, interpretive or supplementary claims remain outside Lean. Record independent comparator results separately when actually run.
4. Have a second reader inspect the statement for empty domains, inconsistent premises, weakened conclusions and hidden restrictions. Check whether the constructed objects coexist on the required common space.

**Stop** the Lean-checked label for an unverified source change, a placeholder dependency or unexplained axiom. A proof of a weaker statement can be reported under its exact scope.

## Referee report

1. Name the reviewer or model, independence, evidence seen, date and version. State the strongest supported conclusion in the first paragraph.
2. Compare the original source, benchmark wording, manuscript and formal theorem side by side. For each material difference give exact locators and explain which direction of implication is needed.
3. Present the strongest objection first. Record an attempted falsification, its outcome and remaining uncertainty. Separate blocking errors, scope issues and editorial suggestions.
4. End with a disposition for each claim, a concrete remedy and who rechecked it. Preserve dissent and distinguish an author's response from a reviewer's acceptance.

## AI traces and replay

1. Provide a manifest per result with stable attempt IDs, parent IDs, stage, start and end times, model and effort, sampler settings, budgets, environment pins, tool access and input/output hashes. Explicitly mark unavailable fields.
2. Preserve the ordered initial prompt and all follow-ups, including edits, inherited files, retries and failed branches that influenced the result. Identify which output continued and why. Keep Harbor trajectories in ATIF where available.
3. Supply shareable tool calls, outputs, patches, verification receipts and immutable bundle hashes. Document redactions and missing intervals. Remove secrets, personal data, restricted content and private reasoning. Mark incomplete records partial.
4. Give two distinct procedures. **Artifact check** verifies the submitted bytes and reruns deterministic checks. **Generation replay** reconstructs the available inputs, continuation order and budget for another sampled attempt. Record what was actually run and how success was judged.

**Stop** release of an unsafe trace. A partial trajectory cannot support a claim of full replayability. A successful artifact check does not imply the model will rediscover the result.

## Corrections

1. Record the affected version, exact issue, evidence and impact on downstream claims. Flag the old entry promptly if a serious objection is unresolved.
2. Preserve the prior record. Link the corrected version in both directions and identify changed statements and hashes. Remove exposed sensitive material from circulation if necessary.
3. Repeat affected checks and update the paper, summary, quiz, website and archive together. Record which previous reviews still apply and why.
