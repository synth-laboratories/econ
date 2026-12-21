# Base-rate neglect and minimax forecast regret

FE250 · v1 · Lean checked · Human review pending

Yes. Worst-case regret strictly decreases to zero at half weight and strictly increases thereafter. For every weight, a single rule matches the lower bound of Kong, Wang and Wang across all conditionally independent discrete experiments.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Offline replay](traces/replay.txt)

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

[Yuqing Kong, Shu Wang and Ying Wang](https://arxiv.org/pdf/2406.13490#page=11) posed the minimax conjecture. Their Theorem 2 and Table 1 supply the lower bound and the two indistinguishable worlds. They also explain exact pooling at half weight. The contribution here is the matching upper bound for every weight, obtained by intersecting intervals of feasible forecasts. This yields the exact minimax curve and strict monotonicity on both sides of its minimum.

**Earlier solution for Bayesian forecasters.** [Evidence Press, Theorem 2](https://evidencepress.org/releases/hidden-base-rate-forecast-combination/) already gives the exact value at weight one and an explicit optimal rule, allowing more general signal spaces. Its [14 December 2026 candidate manuscript](https://doi.org/10.5281/zenodo.25212704) uses a related conditional-density bound. The manuscript is AI-assisted and has not been peer reviewed. No priority is claimed for that endpoint.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
