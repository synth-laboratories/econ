# Must optimal contest prizes reach the target rank?

FE266 · v1 · Lean checked · Human review pending

**No. One prize beats both broader cutoffs for runner-up performance.**

With four contestants and positive drift, a single prize gives strictly higher expected runner-up performance than either two or three equal prizes. The lower bound proposed for optimal cutoff ranks therefore fails even under a favorable tie convention.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Counterfactual](exercise.md)

**Question and prior work** · [Nutz and Zhang, Reward Design in Risk-Taking Contests, Remark 3.13(b)](https://arxiv.org/pdf/2102.03417#page=13)

The authors supply the contest model, the equilibrium law and Proposition 3.12. Their proposition guarantees some optimal cutoff under positive drift. Combining it with the two comparisons makes winner-take-all globally optimal here. Only the comparisons and refutation are claimed as formal results.

[Scope review](review/scope.md) · [Review and limits](review/decision.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Checksums](SHA256SUMS)

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
