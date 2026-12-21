# FE214 · What the proof establishes

Automated technical review · Human review pending

All payoff bits are independent with a common success probability. The guarantee is uniform on any fixed positive band for that probability times the square root of the number of actions.

## Strongest objection

The failure probability for the first scan alone may not pay for exhaustive search. The alternating-square test and the common-neighbor condition provide the stronger tail estimate needed to control the product of the fallback time and its probability. The fallback must still return an exact equilibrium on every input.

The analysis excludes the separate regime where the success probability is of order 1/n. The lower bound applies to this stack representation. It is not a lower bound for every method of computing Nash equilibrium.

## Question and prior work

Andrea Collevecchio, Gábor Lugosi, Adrian Vetta and Rui-Ray Zhang, [*Finding a Nash equilibrium of a random win-lose game in expected polynomial time*, p. 4](https://arxiv.org/pdf/2510.12846#page=4).

The source isolates the remaining density ranges. The present proof covers the square-root range. The separately checked quadratic refinement concerns the finite program and the input and output conventions used here.

Use the original theorem when describing the submitted file. Identify the quadratic argument as a separate formal corollary.

The literature comparison through 21 December 2026 is limited to accessible sources. Unindexed work, newly posted results, workshop presentations and AI-generated proofs can be missed. No claim of first discovery is made.

## Formal checks

The submitted Lean file passed its original verifier.

The submitted file states an expected upper bound of $O(n^2\log(n+1))$. An independent audit appended the quadratic corollary to a copy. In the specified machine, at least one length-$n^2$ stack must be emptied. Each transition removes at most one bit per stack. Keeping the exact first-stage charge and using the two tail estimates bounds the expected number of transitions by $513n^2$ eventually throughout each fixed positive band. The original source and score are unchanged.

The checks used Lean 4.36.0 and the pinned mathlib version. They reported only `propext`, `Classical.choice` and `Quot.sound` for the following declarations.

- `FE214.BitMachine.SpeedAudit.quadratic_expected`
- `FE214.BitMachine.all_sizes_bit_complexity`
- `resolution`

[Original source](../lean/Solution.lean) · SHA-256 `877690f64260218b95c08646b855e0afe0dc7d9458159a1eda944540881a534e`

This file retains the original proof. Any additional checks were made on copies, and any appended mathematical corollary is separate. No independent Comparator or clean-machine test is claimed. [Statement review](scope.md) addresses interpretation.

## Learning check

The learner received the [archived summary](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any intervening teaching. A separate assessor received the reference manuscript and both responses. Both used GPT-6.3 Astra in separate contexts. The counts include notation and headings, and exclude questions.

| Attempt | Words | Question | Explain | Apply | Paired result |
|---:|---:|---|---|---|---|
| 1 | 1,276 | [Exercise](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [REVISE](../traces/assessment1.zip) |
| 2 | 1,621 | [Exercise](../traces/challenge-retry1.zip) | [Reconstruction](../traces/teachback2.zip) | [Transfer](../traces/transfer2.zip) | [PASS](../traces/assessment2.zip) |

The first reconstruction misstated the bit cost of the fallback and omitted the parity argument. A further lesson preceded the second pair, which allowed correlation within payoff cells. Its total packet exceeded 1,500 words. The exercise is a transfer test, outside the theorem’s independence assumptions.

The [exercise](../exercise.md) is the one used on the passing attempt. The new [reading page](../one-pager.md) has no associated learner trial. No human certification has taken place.

## Reading edition

The manuscript distinguishes bases from representations, the existence proof from the acceptance test, and binary choices from unary counters. All 38 call archives and their recorded prompts and outputs are unchanged. See [the original calls](../traces/README.md) for the earlier drafts, critiques and any unsuccessful trials.

[Separate Lean corollary and replay](corollary.md)
