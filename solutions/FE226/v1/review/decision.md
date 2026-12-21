# FE226 · What the proof establishes

Automated technical review · Human review pending

The result covers every odd population size of at least three and every binary prior. Private signals may be correlated, and the objective is expected variance within a realized population.

## Strongest objection

A bounded search over finite trees gives a lower bound by exhibiting feasible signals. Why can arbitrary information structures do no better? The upper bound comes from a supporting inequality that applies to every calibrated law. The recursive argument would turn any violation of the price conditions into a bounded tree that violates the support inequality.

In the intervening ranges the value is specified by a finite optimization. The result makes no computational efficiency claim. A minimizing mixture may use two trees with different state probabilities.

## Question and prior work

Itai Arieli and Yakov Babichenko, [*A Population’s Feasible Posterior Beliefs*, §4 after Proposition 2](https://arxiv.org/pdf/2202.01846#page=14).

The source gives the general ceiling and earlier attainment results. The odd-population calculation distinguishes where that ceiling is attainable from where a different maximum applies. Compare also [Cichomski’s earlier variance bounds](https://arxiv.org/abs/2007.0802).

The original report was independently rechecked against the question after formalization. The later natural-language draft was not an input. Historical screening opinions are separate and only the reports survive here. See the [screening record](prior/screening.json).

The literature comparison through 21 December 2026 is limited to accessible sources. Unindexed work, newly posted results, workshop presentations and AI-generated proofs can be missed. No claim of first discovery is made.

## Formal checks

The original verifier gave zero. The identical source passed a separate offline replay. Both outcomes are preserved.

The separate suffix checked the upper bound over arbitrary information structures, finite attainment, a three-person central case and a five-person gap. No diagnostic edit to a prior draft is included.

The checks used Lean 4.36.0 and the pinned mathlib version. They reported only `propext`, `Classical.choice` and `Quot.sound` for the following declarations.

- `FE226Audit.all_information`
- `FE226Audit.finite_optimum`
- `FE226Audit.five_gap`
- `FE226Audit.three_center`
- `resolution`

[Original source](../lean/Solution.lean) · SHA-256 `86f024c7fa85b027677472a173eebe16896d100a5c7049a9cd2ba268b23631b9`

This file retains the original proof. Any additional checks were made on copies, and any appended mathematical corollary is separate. No independent Comparator or clean-machine test is claimed. [Statement review](scope.md) addresses interpretation.

## Learning check

The learner received the [archived summary](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any intervening teaching. A separate assessor received the reference manuscript and both responses. Both used GPT-6.3 Astra in separate contexts. The counts include notation and headings, and exclude questions.

| Attempt | Words | Question | Explain | Apply | Paired result |
|---:|---:|---|---|---|---|
| 1 | 1,207 | [Exercise](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [PASS](../traces/assessment1.zip) |

The learner explained the calibration identity, the isolated contacts and the role of trees. It then analyzed how a restriction on individual supports changes attainment.

The [exercise](../exercise.md) is the one used on the passing attempt. The new [reading page](../one-pager.md) has no associated learner trial. No human certification has taken place.

## Reading edition

The reading copy clarifies the continuity hypothesis, the stabilization inequality, incomplete-tree accounting and the choice of a minimizing action. All 43 call archives and their recorded prompts and outputs are unchanged. See [the original calls](../traces/README.md) for the earlier drafts, critiques and any unsuccessful trials.
