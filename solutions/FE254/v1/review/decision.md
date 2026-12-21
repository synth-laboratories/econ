# FE254 · Scope and evidence

21 December 2026 · Automated technical review · Human review and reader confirmation pending

**Assessment.** The checked result answers the question within the stated scope. For every lower-tail probability strictly between zero and one, the minimum report dimension is three on all positive continuous densities with finite first absolute moment.

## Strongest objection

Could a clever two-coordinate loss encode tail risk indirectly? The proof allows arbitrary report meanings and decoders. It never requires a report to literally contain a quantile and a mean.

`CVaR.IsLaw` and `CVaR.Elicits` enforce the rich domain, a finite jointly measurable convex loss, existence of minimizers and correctness of every minimizer. The auxiliary bumps themselves lack full support. Mixing them into a positive density before invoking elicitation resolves that objection. `Elicits.aux_finite`, `Elicits.chart` and `Elicits.uniform_column` justify the reduction. `threeLoss_excess` controls every scale, including negative ones. `resolution` proves both bounds.

**Boundary.** Smaller families, constrained reports and infinite-valued losses require separate treatment. The lower bound uses exact minimizers. The excess-risk inequality concerns the explicit construction.

## Attribution

[Jessie Finocchiaro, Rafael Frongillo and Bo Waggoner, §4.1 after Corollary 4](https://papers.nips.cc/paper_files/paper/2021/file/b91a76b0b2fa7ce160212f53f3d2edba-Paper.pdf#page=9) · [Long version after Corollary 19](https://arxiv.org/pdf/2102.08218#page=12)

The authors proved a lower bound of two and conjectured three. Their discussion credits earlier work on joint elicitation of a quantile and tail risk. Here the impossibility covers indirect elicitation through any decoder and an explicit construction attains the bound.

The hinge formula uses the lower quantile F(q) = α. The adjacent upper-tail probability notation in the long version would give a different cut for α other than one half. The formalization fixes the convention through the displayed objective.

The literature check through 21 December 2026 found no matching earlier resolution in the sources examined. Coverage of unindexed work, workshops, recent preprints and model-generated solutions is incomplete. No claim of first discovery is made.

## Formal check

Lean 4.36.0 · mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

[Submitted file](../lean/Solution.lean) · SHA-256 `5fdbd6019117864c259c9c4a923c7c638008de7b6253a67550c4a747abd5c143`

An offline replay of the archived file in the existing cached environment exited successfully. The declarations checked were `resolution`. Only `propext`, `Classical.choice` and `Quot.sound` were reported. Additional declaration checks were appended to a disposable copy where necessary. No clean-machine test or separate Comparator run is claimed.

The [original model audit](scope.md) addresses the translation. The kernel checks the formal propositions. Interpreting those propositions as economic statements still requires judgment.

## Reading and transfer

Both the reader and the assessor were separate GPT-6.3 Astra calls. The reader received the archived [short note](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any earlier reteaching. The assessor saw the reference manuscript, questions and responses without a separate copy of the reader’s packet. Counts include headings and notation, and exclude test questions.

| Attempt | Words | Exercise | Explain | Apply | Paired assessment |
|---:|---:|---|---|---|---|
| 1 | 1,304 | [Question](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [PASS](../traces/assessment1.zip) |

The [exercise](../exercise.md) corresponds to the passing pair. The archived scores apply only to the original packets. The [new reading page](../one-pager.md) and the editorial revisions below have no recorded reader trial.

## Edition record

Repaired an escaped 2 mm line break and updated compiler evidence. The reading page makes the tail convention explicit. The proof, original model audit, provenance and all 22 call archives retain their recorded bytes. Original drafts and unsuccessful attempts remain available in the [trace index](../traces/README.md). Rechecking the proof cannot reproduce the stochastic discovery process.
