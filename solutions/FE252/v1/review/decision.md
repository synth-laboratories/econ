# FE252 · Scope and evidence

21 December 2026 · Automated technical review · Human review and reader confirmation pending

**Assessment.** The checked result answers the question within the stated scope. Values are independent, absolutely continuous and supported within [1, 2]. With an exactly optimizing receiver, the required simultaneous approximation factor can grow at least linearly in the number of candidates.

## Strongest objection

Can a public lottery spread selection across all ranks? Each target policy is feasible under the local signal restriction. The budget bound applies after averaging over the lottery and depends only on receiver optimality and the upper endpoints of the value laws.

`feasible_budget` prices choosing a challenger by its gap from two. A targeted pooling scheme gives the intended winner a strict advantage. Weight separate objectives by the geometrically decreasing gaps. Every rank then consumes a comparable amount of the same budget. `FairSelection.Gaps.obstruction` gives m ≤ 128 C for m challengers. `FairSelection.counterexample_at_two` fixes the common upper bound at two. `resolution` rejects a universal constant.

**Boundary.** The right endpoints differ. The densities jump and the laws are absolutely continuous. The proof imposes neither identical full supports nor smooth densities. Lean gives (n−1)/128. The tighter (n−1)/64 in the manuscript is a separate arithmetic refinement.

## Attribution

[Siddhartha Banerjee, Kamesh Munagala, Yiheng Shen and Kangning Wang, §6](https://arxiv.org/pdf/2410.11798#page=23) · [Theorem 2.8](https://arxiv.org/pdf/2410.11798#page=9)

Banerjee, Munagala, Shen and Wang asked whether monotone hazard rates permit a constant approximation. Their bicriteria theorem allows a receiver who is approximately optimal. This formulation requires exact maximization of posterior expected value.

The guarantee in Theorem 2.8 and this negative answer for exact response are compatible. Here the range stays bounded even as the number of fairness targets increases.

The literature check through 21 December 2026 found no matching earlier resolution in the sources examined. Coverage of unindexed work, workshops, recent preprints and model-generated solutions is incomplete. No claim of first discovery is made.

## Formal check

Lean 4.36.0 · mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

[Submitted file](../lean/Solution.lean) · SHA-256 `1432991bc1cb6bdab0b5954114b6655dd72e47836c19bdfd020ec3901f5055eb`

An offline replay of the archived file in the existing cached environment exited successfully. The declarations checked were `resolution`, `FairSelection.Gaps.obstruction`, `FairSelection.counterexample_at_two`. Only `propext`, `Classical.choice` and `Quot.sound` were reported. Additional declaration checks were appended to a disposable copy where necessary. No clean-machine test or separate Comparator run is claimed.

The [original model audit](scope.md) addresses the translation. The kernel checks the formal propositions. Interpreting those propositions as economic statements still requires judgment.

## Reading and transfer

Both the reader and the assessor were separate GPT-6.3 Astra calls. The reader received the archived [short note](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any earlier reteaching. The assessor saw the reference manuscript, questions and responses without a separate copy of the reader’s packet. Counts include headings and notation, and exclude test questions.

| Attempt | Words | Exercise | Explain | Apply | Paired assessment |
|---:|---:|---|---|---|---|
| 1 | 1,250 | [Question](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [PASS](../traces/assessment1.zip) |

The [exercise](../exercise.md) corresponds to the passing pair. The archived scores apply only to the original packets. The [new reading page](../one-pager.md) and the editorial revisions below have no recorded reader trial.

## Edition record

Distinguished containment in a common interval from equal supports, separated the two numerical constants and updated the compiler evidence. The proof, original model audit, provenance and all 24 call archives retain their recorded bytes. Original drafts and unsuccessful attempts remain available in the [trace index](../traces/README.md). Rechecking the proof cannot reproduce the stochastic discovery process.
