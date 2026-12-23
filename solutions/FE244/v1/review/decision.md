# FE244 · Review decision

**Full answer to the listed question. Human technical review pending.**

Yes. With one farsighted receiver, observing just the reached terminal suffices for both rates on a single high-probability event. For 2/3 < α ≤ 1 the sender exponent is α and the receiver exponent is 1 − α/2, up to logarithms and factors depending on the fixed tree. The learner uses exact optimization.

## What to check

The receiver can keep following advice before choosing a time to stop, then act without further signals. At a decision where obedience has continued, perfect recall identifies the earlier recommendations with that receiver’s past actions. A policy can therefore select an entire continuation using its information set and current recommendation. Projecting that policy onto the original plan gives a new recommendation scheme. The composition argument is the part that would be missed by bounding only the gain from changing the next action.

In `FE244.resolution` the learner is chosen before the unknown chance law. Its input between rounds is a list of reached terminal nodes. Each observation identifies one leaf, even if several leaves pay the same amount. The formal proof uses accumulated recommendation exposure for each leaf to control estimation error. An event of probability at least $1-\delta$ bounds both sums of expected payoff gaps for the specified horizon and exponent.

The tree is fixed, play during learning is obedient, and chance draws are fresh. The bound covers $2/3<\alpha\leq 1$, including the endpoint with a linear sender allowance. Optimization is exact. These guarantees give no running-time bound.

[Question supplied to the formalizer](../traces/inputs/question.md) · [Independent automated statement review](scope.md)

## Prior work

Bernasconi and coauthors established the lower frontier and matching upper exponents through two thirds. Bacchiocchi and coauthors already obtained this rate pair with myopic receivers. This result concerns one receiver who can stop taking advice and then choose an entire continuation. [Detailed comparison with sources](prior.md). We make no claim of priority.

## Verification

The source of `FE244.resolution` passed an isolated Lean 4.36.0 check followed by kernel replay. The release copy passed another check at 2026-12-23T05:56:22Z. The reported axioms are `propext`, `Classical.choice`, `Quot.sound`. The compiler log contains 58 warning lines. [Log](../lean/compiler.log) · [Machine-readable result](../lean/replay.json)

- Source SHA-256 · `8c4cf1096f3dc47b82d98fc3289019cd73c1101cf4d106ee16ba187be3d0cafe`
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) · `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- [Reader assessment](reader.md) · 12/12 with all six answers justified, including the required counterfactual. Both reader and grader were automated.

## Limits of the record

A mathematical argument and an import list were supplied at the start of this edition. The previous draft history is incomplete. The [recording](../traces/README.md) covers the new formalization, its retries and submission reviews. Compiler success concerns the named formal statement. Interpretation, economic significance and the literature comparison remain open to human scrutiny.
