# Can a nonlinear rule beat linear forecast extremization?

FE251 · v1 · Lean checked · Human review pending

**No. One fixed multiplier attains the best uniform guarantee.**

The aggregator knows the prior mean and receives ordered individual posterior means. Under projective substitutes and squared error, a fixed multiplier attains the best uniform guarantee among Borel rules.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Counterfactual](exercise.md)

**Question and prior work** · [Eric Neyman and Tim Roughgarden, §4.4](https://arxiv.org/pdf/2111.03153#page=20) · [Information model, §2](https://arxiv.org/pdf/2111.03153#page=5)

Neyman and Roughgarden studied this comparison under projective substitutes and asked whether more general aggregation can do better. Their two-expert analysis predates this result. The question here starts with three experts.

[Scope review](review/scope.md) · [Review and limits](review/decision.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Checksums](SHA256SUMS)

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
