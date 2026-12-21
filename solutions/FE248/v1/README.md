# Additive risk statistics for arbitrary payoff distributions

FE248 · v1 · Lean checked · Human review pending

No. Every finite, nonnegative statistic that adds under independent sums vanishes on all real payoff distributions. This requires no continuity, measurability of the statistic, monotonicity, or moment bounds.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Offline replay](traces/replay.txt)

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

[Tobias Fritz, Xiaosheng Mu and Omer Tamuz](https://arxiv.org/pdf/1912.01733v6#page=18) proved a result under stochastic monotonicity and asked in Section 7 whether nonnegativity alone rules out nonzero additive statistics. The result here covers arbitrary distributions, including heavy tails. It leaves the signed-valued question open.

**Classical precedents.** [Ruzsa and Székely (1983)](https://doi.org/10.1007/BF01352002) studied convolution smoothing. Their [1985 paper, Sections 3–4](https://doi.org/10.1007/BF02451431) already gives the local cancellation and Fourier techniques that also provide a route to this conclusion. [Mattner (2004)](https://doi.org/10.1007/s00440-004-0354-y) ruled out nontrivial continuous homomorphisms. We present a formalized answer without a continuity assumption and make no claim that the smoothing method is new.

[Mark Whitmeyer](https://arxiv.org/abs/2608.10883) addressed the separate second question in Section 7, about convex order and distributions with finite second moment.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
