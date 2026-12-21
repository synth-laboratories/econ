# FE152 · Scope and evidence

21 December 2026 · Automated technical review · Human review and reader confirmation pending

**Assessment.** The checked result answers the question within the stated scope. With fixed predecessor lists and K recurring positions, some position has upper cumulative rate at most $2-1/K$. Full observation attains this bound. A different, time-varying design with 298 positions keeps every cumulative rate above two after generation one. Rates divide effective Gaussian signal counts by elapsed generations.

## Strongest objection

Could apparent gains come from changing both the network and the meaning of rate? Fixed lists imply an upper bound on a limsup, stronger than ruling out a gain only along a subsequence. The positive schedules vary across dates and control the liminf of cumulative rates. They cannot give every position an ordinary limit above two. Periodic schedules also fail.

`fixed_lists_limsup`, `fullSchedule_sharp`, `economic_298`, `economic_299` and `economic_two_observations` appear in [the combined theorem](../lean/Solution.lean#L6984-L7048). The statistical reduction covers optimal posterior reports for admissible priors and positive Gaussian noise. Directed matrices and unequal list sizes are different conditions.

**Boundary.** The result is about cumulative rates. A gain of two fresh signals at every transition is a different requirement. For the arbitrary-target extension, choose the target before choosing a sufficiently large cohort. A single finite cohort cannot beat arbitrarily high targets.

## Attribution

[Dasaratha and He, Aggregative Efficiency of Bayesian Learning in Networks, August 2023 draft, §4.1](https://arxiv.org/pdf/1911.10116v8#page=16)

The authors give the symmetric benchmark and full-observation example. Their [November 2026 specification](https://kevinhe.net/papers/aggregative.pdf#page=12) fixes each position’s observation list. Their [question about all positions](https://kevinhe.net/papers/aggregative.pdf#page=15) motivates the upper bound. The varying-list construction extends the model.

[Tohya Sugano, December 2026](https://arxiv.org/abs/2612.21919) asks when deterministic networks allow asymptotic learning with bounded private signals. Eventual learning there does not determine the Gaussian effective-count rate in a fixed cohort.

The literature check through 21 December 2026 found no matching earlier resolution in the sources examined. Coverage of unindexed work, workshops, recent preprints and model-generated solutions is incomplete. No claim of first discovery is made.

## Formal check

Lean 4.36.0 · mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

[Submitted file](../lean/Solution.lean) · SHA-256 `63d423681039fc91d9d16120e4efbcc7b560012a292beea3a15b2f540a318702`

An offline replay of the archived file in the existing cached environment exited successfully. The declarations checked were `resolution`. Only `propext`, `Classical.choice` and `Quot.sound` were reported. Additional declaration checks were appended to a disposable copy where necessary. No clean-machine test or separate Comparator run is claimed.

The [original model audit](scope.md) addresses the translation. The kernel checks the formal propositions. Interpreting those propositions as economic statements still requires judgment.

## Reading and transfer

Both the reader and the assessor were separate GPT-6.3 Astra calls. The reader received the archived [short note](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any earlier reteaching. The assessor saw the reference manuscript, questions and responses without a separate copy of the reader’s packet. Counts include headings and notation, and exclude test questions.

| Attempt | Words | Exercise | Explain | Apply | Paired assessment |
|---:|---:|---|---|---|---|
| 1 | 1,290 | [Question](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [REVISE](../traces/assessment1.zip) |
| 2 | 1,607 | [Question](../traces/challenge-retry1.zip) | [Reconstruction](../traces/teachback2.zip) | [Transfer](../traces/transfer2.zip) | [REVISE](../traces/assessment2.zip) |
| 3 | 1,949 | [Question](../traces/challenge-retry2.zip) | [Reconstruction](../traces/teachback3.zip) | [Transfer](../traces/transfer3.zip) | [PASS](../traces/assessment3.zip) |

The first assessment criticized a missing detail using the longer reference. The reader had received a shorter packet. Preserve that original assessment, but discount that criticism. The passing third trial included two supplementary lessons. It exceeded 1,500 words.

The [exercise](../exercise.md) corresponds to the passing pair. The archived scores apply only to the original packets. The [new reading page](../one-pager.md) and the editorial revisions below have no recorded reader trial.

## Edition record

Led with the fixed-list theorem. Distinguished asymmetric matrices from the source’s equal-size condition, and added positivity at mergers and predecessor closure in §7.3. Restored the challenge corresponding to the passing second retry. The proof, original model audit, provenance and all 46 call archives retain their recorded bytes. Original drafts and unsuccessful attempts remain available in the [trace index](../traces/README.md). Rechecking the proof cannot reproduce the stochastic discovery process.
