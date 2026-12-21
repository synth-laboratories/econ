# How much approximation guarantees a pure equilibrium in weighted congestion games?

**Previous solution · 30 October 2026 · [SOMEBODYJUN/co-work-anl · A Linear Nonexistence Bound for Approximate Pure Nash Equilibria in Weighted Congestion Games](https://github.com/SOMEBODYJUN/co-work-anl/blob/057468b3fbfe99cd6ed32cfa099734a9ab3a4055/archives/weighted-congestion/papers/linear-article-assets/linear_threshold_article.tex)**

The earlier draft gives the same Θ(d) result and a stronger asymptotic lower bound of d/10 for d ≥ 2²⁰. Its Git history traces the construction to October 16. The manuscript omits author names. Its proof and peer-review status have not been independently verified here. See the [October 16 construction](https://github.com/SOMEBODYJUN/co-work-anl/blob/6fea2ee6b5117033eb3b522853f18a31cf396c6f/research/current/weighted_congestion/linear_degree_allstate_lower_bound.md). Dates refer to Git records.

FE222 · v1 · Lean checked · Human review pending

The factor grows linearly. This separate Lean proof establishes a lower bound of d/128 for d ≥ 16 and an upper bound of d + 1. The asymptotic order was already given in the earlier draft.

[George Christodoulou, Martin Gairing, Yiannis Giannakopoulos, Diogo Poças and Clara Waldmann, *Existence and Complexity of Approximate Equilibria in Weighted Congestion Games*, Section 7, p. 20, first follow-up question](https://arxiv.org/pdf/2002.07466#page=21)

Finite weighted atomic congestion games with arbitrary positive weights and latency polynomials of degree at most d with nonnegative coefficients. The authors asked to narrow the gap. This formulation asks for the asymptotic order.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md)

Harbor checked the proof offline. No claim of priority is made.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
