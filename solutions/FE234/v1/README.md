# The price of enforcing disclosure constraints after every signal

FE234 · v1 · Lean checked · Human review pending

The optimal payoff ratio is strictly below Mᵐ for every m ≥ 2 and M > 1. The largest ratio of optimal ex ante to ex post payoffs equals (m + 1) divided by the maximum sum of discounted leaf weights in a binary tree with m + 1 leaves and discount 1/M. At M = 2 the ratio is exactly m + 1.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Offline replay](traces/replay.txt)

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

[Yakov Babichenko, Inbal Talgam-Cohen and Konstantin Zabarnyi](https://arxiv.org/pdf/2012.03272v2#page=14) proved the general bound and gave the matching example at M = 2 with a uniform prior and coordinate constraints. Their tightness result for a particular conversion algorithm concerns a different ratio. The result here optimizes both policies and establishes the attained maximum across the parameter range.

The binary tree objective is the uniform-weight case of exponential prefix coding. See [Michael B. Baer, §I](https://arxiv.org/abs/cs/0701011). The economic argument links that score to disclosure and constructs a payoff attaining the bound.

The uniform-prior construction appears in Appendix E, Proposition 5.5(3) of the source paper. [Baer’s generalized Huffman analysis](https://arxiv.org/pdf/cs/0702059) treats the underlying discounted tree optimization. [Dilworth, Howard and Roberts](https://arxiv.org/abs/math/0011239) connect code lengths to additive approximate convexity. This comparison uses a multiplicative pooling condition.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
