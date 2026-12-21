# FE266 · Scope and evidence

21 December 2026 · Automated technical review · Human review and reader confirmation pending

**Assessment.** The checked result answers the question within the stated scope. With four contestants and positive drift, a single prize gives strictly higher expected runner-up performance than either two or three equal prizes. The lower bound proposed for optimal cutoff ranks therefore fails even under a favorable tie convention.

## Strongest objection

Could a broader cutoff tie? Under the given law the second-highest of four uniforms has density 12y²(1−y). The winning cutoff lies strictly above 79/200 and both rivals strictly below. The upper polynomial is applied only where its argument is below one-half. The fourth prize is constrained to zero. These exhaust the eligible cutoffs.

`LowerCutoffConjecture` permits ties. [Lines 812–837](../lean/Solution.lean#L812-L837) supply strict comparisons and `FE266.resolution`. The admissible witness uses unit volatility, drift one-half and starting wealth log(400/301). The proof takes the equilibrium distribution as part of the question.

**Boundary.** No claim that the entire stopping equilibrium has been formalized, that the global optimum is unique, or that the reversal occurs at every positive drift. The upper restriction survives.

## Attribution

[Nutz and Zhang, Reward Design in Risk-Taking Contests, Remark 3.13(b)](https://arxiv.org/pdf/2102.03417#page=13)

The authors supply the contest model, the equilibrium law and Proposition 3.12. Their proposition guarantees some optimal cutoff under positive drift. Combining it with the two comparisons makes winner-take-all globally optimal here. Only the comparisons and refutation are claimed as formal results.

Nutz and Zhang’s Proposition 3.12 gives an upper bound on the optimal cutoff index. It is compatible with a cutoff below the target rank. Their zero-drift result and positive-drift numerical example do not decide the lower restriction for every positive drift.

The literature check through 21 December 2026 found no matching earlier resolution in the sources examined. Coverage of unindexed work, workshops, recent preprints and model-generated solutions is incomplete. No claim of first discovery is made.

## Formal check

Lean 4.36.0 · mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

[Submitted file](../lean/Solution.lean) · SHA-256 `6402decd16101e06b9036efaddde1512f9a52b14af68673253b16285ba351b7f`

An offline replay of the archived file in the existing cached environment exited successfully. The declarations checked were `FE266.resolution`. Only `propext`, `Classical.choice` and `Quot.sound` were reported. Additional declaration checks were appended to a disposable copy where necessary. No clean-machine test or separate Comparator run is claimed.

The [original model audit](scope.md) addresses the translation. The kernel checks the formal propositions. Interpreting those propositions as economic statements still requires judgment.

## Reading and transfer

Both the reader and the assessor were separate GPT-6.3 Astra calls. The reader received the archived [short note](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any earlier reteaching. The assessor saw the reference manuscript, questions and responses without a separate copy of the reader’s packet. Counts include headings and notation, and exclude test questions.

| Attempt | Words | Exercise | Explain | Apply | Paired assessment |
|---:|---:|---|---|---|---|
| 1 | 1,214 | [Question](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [REVISE](../traces/assessment1.zip) |
| 2 | 1,483 | [Question](../traces/challenge-retry1.zip) | [Reconstruction](../traces/teachback2.zip) | [Transfer](../traces/transfer2.zip) | [PASS](../traces/assessment2.zip) |

The [exercise](../exercise.md) corresponds to the passing pair. The archived scores apply only to the original packets. The [new reading page](../one-pager.md) and the editorial revisions below have no recorded reader trial.

## Edition record

Added the monotonicity and domain checks. Corrected the global optimum discussion to credit Proposition 3.12. Restored the challenge corresponding to the passing retry. The proof, original model audit, provenance and all 21 call archives retain their recorded bytes. Original drafts and unsuccessful attempts remain available in the [trace index](../traces/README.md). Rechecking the proof cannot reproduce the stochastic discovery process.
