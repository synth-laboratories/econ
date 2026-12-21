# FE264 · Scope and evidence

21 December 2026 · Automated technical review · Human review and reader confirmation pending

**Assessment.** The checked result answers the question within the stated scope. For every discount strictly between zero and one and every grid with at least three intervals, an off-grid threshold makes a two-date policy optimal and strictly better than every greedy rule. This holds for every horizon including date three, even an infinite horizon.

## Strongest objection

Could a different greedy tie break recover at a later date? At date two greedy use exhausts the upper branch. No surviving history reaches the threshold at date three. Even giving subsequent adopters the date-four discount cannot close the gap. The competing feasible policy attains both resource bounds exactly. The construction includes existence of greedy play.

`Game` encodes history-dependent stopping probabilities and the associated path masses. `Greedy` requires maximal feasible mass as well as priority and uniform splitting. [Persuasion.counterexamples](../lean/Solution.lean#L803-L837) is the stronger family result checked separately from `resolution`. The behavioral interpretation as randomized stopping uses the correspondence explained in §2.2.

**Boundary.** The threshold varies with the discount. No claim about thresholds required to lie on the grid, every signal structure, a single game defeating all discounts, or strictly greater eventual adoption probability.

## Attribution

[Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, 2024, §4.3](https://arxiv.org/pdf/2407.13964#page=22)

The authors discuss greedy stopping on belief grids with a deterministic initial belief. Section 4.1 allows a threshold between grid points. The counterexample concerns that uniform-grid branch.

[Pengbo Wang, October 2026, §2](https://zenodo.org/records/23474393/files/main.pdf#page=6) considers repeated public disclosures and per-period action payoffs. The timing and absorption constraints of this adoption problem differ.

The literature check through 21 December 2026 found no matching earlier resolution in the sources examined. Coverage of unindexed work, workshops, recent preprints and model-generated solutions is incomplete. No claim of first discovery is made.

## Formal check

Lean 4.36.0 · mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

[Submitted file](../lean/Solution.lean) · SHA-256 `b9b402c341af1aa9f3355022c804acf3a7b6adde64b1ce3e6f06f80f885ff642`

An offline replay of the archived file in the existing cached environment exited successfully. The declarations checked were `resolution`, `Persuasion.counterexamples`. Only `propext`, `Classical.choice` and `Quot.sound` were reported. Additional declaration checks were appended to a disposable copy where necessary. No clean-machine test or separate Comparator run is claimed.

The [original model audit](scope.md) addresses the translation. The kernel checks the formal propositions. Interpreting those propositions as economic statements still requires judgment.

## Reading and transfer

Both the reader and the assessor were separate GPT-6.3 Astra calls. The reader received the archived [short note](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any earlier reteaching. The assessor saw the reference manuscript, questions and responses without a separate copy of the reader’s packet. Counts include headings and notation, and exclude test questions.

| Attempt | Words | Exercise | Explain | Apply | Paired assessment |
|---:|---:|---|---|---|---|
| 1 | 1,237 | [Question](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [PASS](../traces/assessment1.zip) |

The [exercise](../exercise.md) corresponds to the passing pair. The archived scores apply only to the original packets. The [new reading page](../one-pager.md) and the editorial revisions below have no recorded reader trial.

## Edition record

Narrowed the interpretation of the gain to discounted timing and identified the behavioral stopping representation. The broader classification in the discovery notes is outside the checked statement. The proof, original model audit, provenance and all 18 call archives retain their recorded bytes. Original drafts and unsuccessful attempts remain available in the [trace index](../traces/README.md). Rechecking the proof cannot reproduce the stochastic discovery process.
