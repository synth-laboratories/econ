# Publishing Lean results

[Editorial standards](README.md) · [Verification](verification.md) · [Presentation](presentation.md)

FrontierEcon publishes only complete Lean-checked proofs or disproofs of the stated question, including fully supported replications and alternative proofs. Keep partial arguments, bounds that leave the question unresolved and unfinished formalizations private. Human review is a visible field on each version. A proof can be listed while that review is pending. Public release still requires permission to distribute the exact files.

## What readers see

| Field | Evidence |
| --- | --- |
| Lean checked | The distributed proof builds in the pinned environment. Record the theorem, source hash, dependencies, axiom report and check log. Report separate target comparison when performed. |
| Reader confirmed | A person confirmed understanding of this version. Record the date, scope and exact artifact hashes. Automated tutoring never sets this field. |
| Human technical review | Default to pending. Link a dated, independent human assessment of the economic statement and its correspondence to the formal theorem. State objections and limitations. |
| Priority | Distinguish known previous work, replication, priority unassessed and documented literature review. Credit earlier work directly. |
| Trace coverage | Require complete provenance for all published solutions. Document missing stages in private records. |

A result page leads with the claim Lean actually checks. Compare the quantifiers and hypotheses against the question as originally listed. If the proof adds a restriction or misses a case, list only the question and its sources. Include the original timed cohort and questions with full proofs. Absence of a listed proof makes no claim about the literature. Count one problem once, with separate links to each proof version. Never transfer a review to a changed proof by problem ID.

## Release sequence

1. Inventory all candidate endpoints and deduplicate identical artifacts. Assign stable problem and version IDs. Preserve source attribution and the relationship to earlier results.
2. Rebuild the distributed files, inspect axioms and record the checked proposition. Hold unsupported claims and unsafe or restricted files. Keep legacy packages with incomplete provenance private until the missing evidence is recovered. Require complete traces and a clean strict submission check before considering a version for publication. Review the mathematics, explanatory materials, attribution and distribution permissions separately.
3. Generate the repository index and website from one versioned catalog. Each entry binds the problem, version, source digests, evidence links, review fields, priority, trace coverage and release decision. Keep the research library separate from timed benchmark scores and private test inputs.
4. Verify links, equations, figures and release permissions locally. Publish only approved artifacts. Accept corrections and later reviews against that version, with a dated change log and a link to any replacement.
