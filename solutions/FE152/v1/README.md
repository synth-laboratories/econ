# Can fixed observation lists beat two signals per generation for everyone?

FE152 · v1 · Lean checked · Human review pending

**No. Changing lists can lift everyone’s lower rate above two.**

With fixed predecessor lists and K recurring positions, some position has upper cumulative rate at most $2-1/K$. Full observation attains this bound. A different, time-varying design with 298 positions keeps every cumulative rate above two after generation one. Rates divide effective Gaussian signal counts by elapsed generations.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Counterfactual](exercise.md)

**Question and prior work** · [Dasaratha and He, Aggregative Efficiency of Bayesian Learning in Networks, August 2023 draft, §4.1](https://arxiv.org/pdf/1911.10116v8#page=16)

The authors give the symmetric benchmark and full-observation example. Their [November 2026 specification](https://kevinhe.net/papers/aggregative.pdf#page=12) fixes each position’s observation list. Their [question about all positions](https://kevinhe.net/papers/aggregative.pdf#page=15) motivates the upper bound. The varying-list construction extends the model.

[Scope review](review/scope.md) · [Review and limits](review/decision.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Checksums](SHA256SUMS)

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
