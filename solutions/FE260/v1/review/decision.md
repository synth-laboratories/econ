# FE260 · What the proof establishes

Automated technical review · Human review pending

The population is finite. The cutoff applies to every probability law with a finite second moment. The empirical velocity is a primitive of this formulation.

## Strongest objection

Pointwise bounded derivatives force the initial statistic to vanish. The mean-square bound does not. A negative example would be vacuous if no entropy solution existed. The proof establishes existence and rules out agreement for every solution in the higher-dimensional example. In the scalar case it uses averaged entropy inequalities to control shocks.

No claim is made that the constructed velocity pulse arises from a specified time-independent Hamiltonian via [equation (2.2)](https://arxiv.org/pdf/2506.11868#page=4). The interval and positive margin of discrepancy may depend on the population and solution. Uniqueness refers to the frozen fixed point in an open region.

## Question and prior work

P. Jameson Graber, [2025 preprint, Remark 3.5](https://arxiv.org/pdf/2506.11868#page=20) and [journal version](https://doi.org/10.3934/mcrf.2025062).

**Earlier selection failures by P. Jameson Graber and Alpár R. Mészáros.** See [§4.4.3](https://arxiv.org/pdf/2208.10360#page=22) for smooth data with a nonconvex flux. The classification here concerns the stipulated increasing velocities and the cutoff on all laws.

Present as a resolution of the displayed empirical formulation. Preserve the earlier authors’ selection counterexamples and qualify any connection to the full Hamiltonian formulation.

The literature comparison through 21 December 2026 is limited to accessible sources. Unindexed work, newly posted results, workshop presentations and AI-generated proofs can be missed. No claim of first discovery is made.

## Formal checks

The original verifier gave zero. The identical source passed a separate offline replay. Both outcomes are preserved.

The original 95-second verifier returned zero. The offline replay passed in 200.50 seconds under a 300-second cap, on exactly the same file. The historical grade remains unchanged.

The checks used Lean 4.36.0 and the pinned mathlib version. They reported only `propext`, `Classical.choice` and `Quot.sound` for the following declarations.

- `resolution`

[Original source](../lean/Solution.lean) · SHA-256 `c5b3d0903e5abae8c25266b3a40770d620c5f10c210e48acafd7ccd6aab7e4df`

This file retains the original proof. Any additional checks were made on copies, and any appended mathematical corollary is separate. No independent Comparator or clean-machine test is claimed. [Statement review](scope.md) addresses interpretation.

## Learning check

The learner received the [archived summary](../traces/one-pager.zip), [lesson](../traces/lesson.zip) and any intervening teaching. A separate assessor received the reference manuscript and both responses. Both used GPT-6.3 Astra in separate contexts. The counts include notation and headings, and exclude questions.

| Attempt | Words | Question | Explain | Apply | Paired result |
|---:|---:|---|---|---|---|
| 1 | 1,262 | [Exercise](../traces/challenge.zip) | [Reconstruction](../traces/teachback1.zip) | [Transfer](../traces/transfer1.zip) | [REVISE](../traces/assessment1.zip) |
| 2 | 1,528 | [Exercise](../traces/challenge-retry1.zip) | [Reconstruction](../traces/teachback2.zip) | [Transfer](../traces/transfer2.zip) | [PASS](../traces/assessment2.zip) |

The first reconstruction exchanged quantifiers on the discrepancy interval and used agreement at a single time in a step that requires a late interval. The counterfactual alone was insufficient.

The [exercise](../exercise.md) is the one used on the passing attempt. The new [reading page](../one-pager.md) has no associated learner trial. No human certification has taken place.

## Reading edition

The manuscript makes time averaging, integrability of the currents, telescoping and point-dependent subsequence extraction explicit. All 66 call archives and their recorded prompts and outputs are unchanged. See [the original calls](../traces/README.md) for the earlier drafts, critiques and any unsuccessful trials.
