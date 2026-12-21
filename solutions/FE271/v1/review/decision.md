# FE271 · Scope and evidence

21 December 2026 · Automated technical review · Human review and reader confirmation pending

**Assessment.** The checked result answers the question within the stated scope. Fix any stopping floor strictly between zero and one. There is one rational four-action game with a unique equilibrium. For every positive common constant step, some initial pair stays a positive distance from that equilibrium forever. Both the pair and the distance can depend on the step.

## Strongest objection

Could the construction choose a different game for each step? The rational parameters are chosen before the step. For large steps a projected two-cycle suffices. For smaller steps the proof controls both queries, including the predictor, and uses connectedness to produce an infinite trapped trajectory. The equilibrium is unique. Crossing between different equilibria cannot explain the failure.

`RatioEG.Step`, `orbit_unique` and `SeparatedOrbit` specify updates, determinism and uniform separation in time. [Lines 2288–2303](../lean/Solution.lean#L2288-L2303) give the stronger `RatioEG.Four.separated_counterexamples`. The short `resolution` only needs the floor one-half. The replay separately checked both the separated and rational counterexample declarations.

**Boundary.** No inference about all starts, typical starts, rate of failure, averaged iterates, step selection after initialization, adaptive or unequal steps, or the constant-denominator endpoint. No explicit universal numerical game is needed. The small-step starting point is existential.

## Attribution

[Daskalakis, Foster and Golowich, NeurIPS 2020, §5.1, Open Problem 1](https://papers.nips.cc/paper_files/paper/2020/file/3b2acfe2e38102074656ed938abf4ac3-Paper.pdf#page=8)

The authors formulate the convergence question for the last iterate of projected extragradient. Their [longer version](https://arxiv.org/pdf/2101.04233#page=10) uses the same step for both queries, each from the original base.

[Böhm, §5.1](https://arxiv.org/pdf/2201.12247#page=10) studies numerical behavior on a particular instance. [Homotopy policy optimization](https://arxiv.org/pdf/2303.03095#page=6) changes the algorithm. Neither provides a counterexample with a single game defeating every positive common constant step.

The literature check through 21 December 2026 found no matching earlier resolution in the sources examined. Coverage of unindexed work, workshops, recent preprints and model-generated solutions is incomplete. No claim of first discovery is made.

## Formal check

Lean 4.36.0 · mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

[Submitted file](../lean/Solution.lean) · SHA-256 `fbef24f40d220e4e3681e3f7aa318d47f8a8335e940126b7049c68c37f1c8ea7`

An offline replay of the archived file in the existing cached environment exited successfully. The declarations checked were `resolution`, `RatioEG.Four.separated_counterexamples`, `RatioEG.Four.rational_counterexamples`. Only `propext`, `Classical.choice` and `Quot.sound` were reported. Additional declaration checks were appended to a disposable copy where necessary. No clean-machine test or separate Comparator run is claimed.

The [original model audit](scope.md) addresses the translation. The kernel checks the formal propositions. Interpreting those propositions as economic statements still requires judgment.

## Reading and transfer

Both the reader and the assessor were separate GPT-6.3 Astra calls. The reader received the archived [short note](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any earlier reteaching. The assessor saw the reference manuscript, questions and responses without a separate copy of the reader’s packet. Counts include headings and notation, and exclude test questions.

| Attempt | Words | Exercise | Explain | Apply | Paired assessment |
|---:|---:|---|---|---|---|
| 1 | 1,204 | [Question](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [PASS](../traces/assessment1.zip) |

The [exercise](../exercise.md) corresponds to the passing pair. The archived scores apply only to the original packets. The [new reading page](../one-pager.md) and the editorial revisions below have no recorded reader trial.

## Edition record

Distinguished rotation speed from drift of invariant quantities, specified the region where clipping agrees with the original vector field, and explained the amplitude coefficients. The four-action proof supersedes the earlier five-action approach. The proof, original model audit, provenance and all 24 call archives retain their recorded bytes. Original drafts and unsuccessful attempts remain available in the [trace index](../traces/README.md). Rechecking the proof cannot reproduce the stochastic discovery process.
