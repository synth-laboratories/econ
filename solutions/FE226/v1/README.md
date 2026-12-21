# How much can an odd population of Bayesians disagree?

FE226 · v1 · Lean checked · Human review pending

**Finite tree mixtures attain the maximum at every prior.**

The result covers every odd population size of at least three and every binary prior. Private signals may be correlated, and the objective is expected variance within a realized population.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

Itai Arieli and Yakov Babichenko, [*A Population’s Feasible Posterior Beliefs*, §4 after Proposition 2](https://arxiv.org/pdf/2202.01846#page=14).

The source gives the general ceiling and earlier attainment results. The odd-population calculation distinguishes where that ceiling is attainable from where a different maximum applies. Compare also [Cichomski’s earlier variance bounds](https://arxiv.org/abs/2007.0802).

[Review and limits](review/decision.md) · [Statement review](review/scope.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Checksums](SHA256SUMS)

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
