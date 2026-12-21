# FE262 · Scope and evidence

21 December 2026 · Automated technical review · Human review and reader confirmation pending

**Assessment.** The checked result answers the question within the stated scope. The same initial distribution and utility support two distinct stationary pairs at arbitrarily small positive discounts in the specified evolutionary mean field game.

## Strongest objection

Changing the payoff function with the discount would leave the fixed-game assertion intact. Nonexistence would be compatible with at most one solution. This example fixes all primitives once and supplies two distinct solutions at the same discount.

`fixedGame` starts every type with an equal mixture at the endpoints. One branch keeps that mixture and the other changes the weights. `branch_solution` verifies a positive denominator throughout the interval and the value equation even off support. `small_branches` supplies arbitrarily small positive discounts. `resolution` refutes `EventualUniqueness`.

**Boundary.** The initial law has atoms. The utility can respond to the mass at a single point for one type. Total variation controls this statistic. No smooth-density or weak-topology claim is made. The exploratory report used different examples from the simpler construction checked in Lean.

## Attribution

[Hidekazu Yoshioka, Motoh Tsujimura and Tomohiro Tanaka, §5](https://arxiv.org/pdf/2506.02644#page=29) · [Equations (24) and (25)](https://arxiv.org/pdf/2506.02644#page=11)

Yoshioka, Tsujimura and Tanaka pose well-posedness at small discounts. This result concerns uniqueness. The existence question has a separate formulation, FE261.

Höfer and Soner [already obtained multiple stationary equilibria](https://arxiv.org/pdf/2402.08842#page=5) under strong coupling with different jump dynamics. This comparison uses the available preprint of the original question. The full journal version was inaccessible.

The literature check through 21 December 2026 found no matching earlier resolution in the sources examined. Coverage of unindexed work, workshops, recent preprints and model-generated solutions is incomplete. No claim of first discovery is made.

## Formal check

Lean 4.36.0 · mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

[Submitted file](../lean/Solution.lean) · SHA-256 `108d0ece0af49b0627af1c8e2afd2f2d3e7bf88c1b57ea4b626d6ecb84fa5c9f`

An offline replay of the archived file in the existing cached environment exited successfully. The declarations checked were `resolution`. Only `propext`, `Classical.choice` and `Quot.sound` were reported. Additional declaration checks were appended to a disposable copy where necessary. No clean-machine test or separate Comparator run is claimed.

The [original model audit](scope.md) addresses the translation. The kernel checks the formal propositions. Interpreting those propositions as economic statements still requires judgment.

## Reading and transfer

Both the reader and the assessor were separate GPT-6.3 Astra calls. The reader received the archived [short note](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any earlier reteaching. The assessor saw the reference manuscript, questions and responses without a separate copy of the reader’s packet. Counts include headings and notation, and exclude test questions.

| Attempt | Words | Exercise | Explain | Apply | Paired assessment |
|---:|---:|---|---|---|---|
| 1 | 1,130 | [Question](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [PASS](../traces/assessment1.zip) |

The [exercise](../exercise.md) corresponds to the passing pair. The archived scores apply only to the original packets. The [new reading page](../one-pager.md) and the editorial revisions below have no recorded reader trial.

## Edition record

Removed a stray byte-order mark, updated compiler evidence and identified the construction that passed verification. The proof, original model audit, provenance and all 16 call archives retain their recorded bytes. Original drafts and unsuccessful attempts remain available in the [trace index](../traces/README.md). Rechecking the proof cannot reproduce the stochastic discovery process.
