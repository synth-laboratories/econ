# Can we find an exact Nash equilibrium quickly at square-root density?

FE214 · v1 · Lean checked · Human review pending

**Yes. Rare fallback makes expected running time quadratic.**

All payoff bits are independent with a common success probability. The guarantee is uniform on any fixed positive band for that probability times the square root of the number of actions.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

Andrea Collevecchio, Gábor Lugosi, Adrian Vetta and Rui-Ray Zhang, [*Finding a Nash equilibrium of a random win-lose game in expected polynomial time*, p. 4](https://arxiv.org/pdf/2510.12846#page=4).

The source isolates the remaining density ranges. The present proof covers the square-root range. The separately checked quadratic refinement concerns the finite program and the input and output conventions used here.

[Review and limits](review/decision.md) · [Statement review](review/scope.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Checksums](SHA256SUMS)

[Separate Lean corollary](review/corollary.md) · expected quadratic running time

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
