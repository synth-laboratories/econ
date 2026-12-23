# FE229 · Review decision

**Full answer to the listed question. Human technical review pending.**

Under aggregate incentive compatibility and the market assumptions in §2, including footnote 11, a target in Region B is attainable exactly when it passes every test in a sequence of finite linear programs. A failure has a finite witness. At any such target, approximate attainability implies exact implementation. Every firm stays available.

## What to check

The issue is the prescribed tie rule. A weak limit of price and value distributions alone can put a buyer at a tie without preserving the seller’s revenue. The proof carries a sale label, checks deviations locally in the firm’s own recommendation and approaches a positive price from below. This forces the label to give the seller every positive-price weak win almost surely. When only zero-price ties remain, the label cannot change profit.

The statement of `FE229.resolution` fixes a market from §2, a measurable efficient choice rule and a target in Region B. The hypotheses specify the distributional decomposition, unique favorite and aggregate incentive condition. Some hypotheses locate the question in the paper and need not be used by every step of the reduction. The implementation definition quantifies over private-message laws and unilateral changes of mixed strategies. It keeps all firms available.

At each depth the tests use the market’s exact cell masses. Each depth can have a different feasible solution. The grid and the families of deviation prices, weights and tolerances are specified independently of an equilibrium. One infeasible depth rules out a target. No finite stopping rule for a positive answer is claimed.

[Question supplied to the formalizer](../traces/inputs/question.md) · [Independent automated statement review](scope.md)

## Prior work

Elliott, Galeotti, Koh and Li already restrict profit at zero consumer surplus and characterize a market where the intermediary may also limit access. The present criterion keeps every firm available and the market fixed. [Detailed comparison with sources](prior.md). We make no claim of priority.

## Verification

The source of `FE229.resolution` passed an isolated Lean 4.36.0 check followed by kernel replay. The release copy passed another check at 2026-12-23T06:11:11Z. The reported axioms are `propext`, `Classical.choice`, `Quot.sound`. The compiler log contains 28 warning lines. [Log](../lean/compiler.log) · [Machine-readable result](../lean/replay.json)

- Source SHA-256 · `3935defc06ccf9d0dd63f834bae4d6733569116f1ecf84414433e3a8f43e18de`
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) · `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- [Reader assessment](reader.md) · 12/12 with all six answers justified, including the required counterfactual. Both reader and grader were automated.

## Limits of the record

A mathematical argument and an import list were supplied at the start of this edition. The previous draft history is incomplete. The [recording](../traces/README.md) covers the new formalization, its retries and submission reviews. Compiler success concerns the named formal statement. Interpretation, economic significance and the literature comparison remain open to human scrutiny.
