# FE251 · Scope and evidence

21 December 2026 · Automated technical review · Human review and reader confirmation pending

**Assessment.** The checked result answers the question within the stated scope. The aggregator knows the prior mean and receives ordered individual posterior means. Under projective substitutes and squared error, a fixed multiplier attains the best uniform guarantee among Borel rules.

## Strongest objection

A naive mixture of hard instances may reveal its component through the reports. A nonlinear rule could then switch multipliers. The proof combines inner products and realizes one signal structure where conditioning on every ordered report gives exactly the best linear forecast.

The construction enforces the inequalities for projected forecasts as well as the forecasts themselves. Symmetrization makes each individual report orthogonal to the fitted residual. A reflection preserves the entire vector of reports, which makes the result apply to every Borel rule. `FE251.attainable_rates_eq` proves equality of attainable rate sets for every positive expert count, including laws with no pooled improvement. `resolution` verifies attainment in the requested range.

**Boundary.** A nonlinear rule tailored to one known signal structure may outperform the multiplier there. The general optimal guarantee need not have a known closed form.

## Attribution

[Eric Neyman and Tim Roughgarden, §4.4](https://arxiv.org/pdf/2111.03153#page=20) · [Information model, §2](https://arxiv.org/pdf/2111.03153#page=5)

Neyman and Roughgarden studied this comparison under projective substitutes and asked whether more general aggregation can do better. Their two-expert analysis predates this result. The question here starts with three experts.

[Four tests for binary informational substitutes](https://zenodo.org/records/23238557) addresses a related substitutes condition. Characterizing a signal structure differs from optimizing aggregation over unknown structures using only reports and a prior mean.

The literature check through 21 December 2026 found no matching earlier resolution in the sources examined. Coverage of unindexed work, workshops, recent preprints and model-generated solutions is incomplete. No claim of first discovery is made.

## Formal check

Lean 4.36.0 · mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

[Submitted file](../lean/Solution.lean) · SHA-256 `f3fc87c948b07a442b414383d23524b90958cbd662f5ecd211864893f97ba8d9`

An offline replay of the archived file in the existing cached environment exited successfully. The declarations checked were `resolution`, `FE251.attainable_rates_eq`. Only `propext`, `Classical.choice` and `Quot.sound` were reported. Additional declaration checks were appended to a disposable copy where necessary. No clean-machine test or separate Comparator run is claimed.

The [original model audit](scope.md) addresses the translation. The kernel checks the formal propositions. Interpreting those propositions as economic statements still requires judgment.

## Reading and transfer

Both the reader and the assessor were separate GPT-6.3 Astra calls. The reader received the archived [short note](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any earlier reteaching. The assessor saw the reference manuscript, questions and responses without a separate copy of the reader’s packet. Counts include headings and notation, and exclude test questions.

| Attempt | Words | Exercise | Explain | Apply | Paired assessment |
|---:|---:|---|---|---|---|
| 1 | 1,265 | [Question](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [PASS](../traces/assessment1.zip) |

The [exercise](../exercise.md) corresponds to the passing pair. The archived scores apply only to the original packets. The [new reading page](../one-pager.md) and the editorial revisions below have no recorded reader trial.

## Edition record

Restored a lost line break in a cases formula, updated compiler evidence and distinguished the three-expert upper bound from an exact rate. The proof, original model audit, provenance and all 37 call archives retain their recorded bytes. Original drafts and unsuccessful attempts remain available in the [trace index](../traces/README.md). Rechecking the proof cannot reproduce the stochastic discovery process.
