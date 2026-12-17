# FrontierEcon editorial standards

[Credits](credits.md) · [Archive](../README.md) · [Publication policy](archive.md) · [Submission process](../CONTRIBUTING.md) · [Blank review form](review-form.md) · [Scored example](examples/review.md)

**Edition 1** · Shared by authors, tutors, editors and reviewers. The same standards apply to human and model outputs. The length targets are local editorial choices. A short proof can still have a gap.

| Asset | What the reader should be able to do | Guide |
| --- | --- | --- |
| Archive, website and result page | Find the precise claim and tell who checked it | [Presentation](presentation.md) |
| Open problem and literature record | State what remains unresolved and why | [Research](research.md) |
| Manuscript and PDF | Reconstruct the argument and challenge its hardest step | [Research](research.md) |
| One-pager and technical note | Explain the mechanism and locate the proof obligation | [Teaching](teaching.md) · [Markdown](examples/FE189.md) · [One-page PDF](examples/FE189.pdf) |
| Tutor, quiz and counterfactual | Apply the argument when an assumption changes | [Teaching](teaching.md) |
| Lean package and scope review | Check the proof and compare statements | [Verification](verification.md) |
| Run manifest, traces and corrections | Audit how this version came about and attempt a replay | [Verification](verification.md) |

## How to review an asset

Read the asset alone first. Answer its reader test in your own words. Then compare it with the underlying evidence. Each numbered row in a guide is one criterion. Record a locator and a reason for every mark.

- **2 · Ready.** The evidence is present, accurate and usable without asking the author.
- **1 · Revise.** The substance is recoverable, but a reader has to infer a step or follow an avoidable detour. Name the edit.
- **0 · Missing or wrong.** The evidence is absent, contradicts the claim or fails the reader test.
- **N/A** requires a reason. Use it for a genuinely inapplicable criterion, never for evidence that has yet to arrive.

An asset is ready when all applicable rows score 2. Otherwise return it with the smallest changes needed. Any **stop** blocks the affected claim even if the rest reads beautifully. Do not average across assets. A ready one-pager can accurately describe a provisional proof. An unpublished or missing artifact gets its own status.

## Keep the claims separate

| Statement | Minimum evidence |
| --- | --- |
| Proposed solution | Versioned argument with a precise scope |
| Lean checked | Successful check of the identified declaration and recorded axiom output |
| Scope reviewed | Named human or identified model, exact statements compared and discrepancies recorded |
| Human reviewed | Dated human assessment with its scope and disposition |
| Novelty reviewed | Dated search log, closest prior results and unresolved leads |
| Learner demonstrated mastery | Assessed answers for this version, including a new counterfactual |

None of these labels confers another. Reserve “certified” for a separately defined approval process. Keep the evidence attached to the exact version.

## Sources of inspiration

- [OpenAI’s mathematics archive](https://github.com/openai/math) separates manuscripts, formalizations and production details. Its [discrete geometry article](https://openai.com/index/model-disproves-discrete-geometry-conjecture/) introduces the question and its significance before the technical evidence.
- The [AEA data and code policy](https://www.aeaweb.org/journals/data/data-code-policy) and [social science replication README](https://social-science-data-editors.github.io/template_README/) inform our expectations for dependencies, provenance, access restrictions and reproduction instructions.
- The [Institute of Education Sciences practice guide](https://ies.ed.gov/ncee/WWC/PracticeGuide/1/Published) motivates retrieval practice and questions that demand explanation. Our five stages, word budgets and mastery rule are FrontierEcon choices.
