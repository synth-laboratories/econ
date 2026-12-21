# Do monotone hazard rates guarantee a fair signaling policy?

FE252 · v1 · Lean checked · Human review pending

**No. Different fairness targets compete for one welfare budget.**

Values are independent, absolutely continuous and supported within [1, 2]. With an exactly optimizing receiver, the required simultaneous approximation factor can grow at least linearly in the number of candidates.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Counterfactual](exercise.md)

**Question and prior work** · [Siddhartha Banerjee, Kamesh Munagala, Yiheng Shen and Kangning Wang, §6](https://arxiv.org/pdf/2410.11798#page=23) · [Theorem 2.8](https://arxiv.org/pdf/2410.11798#page=9)

Banerjee, Munagala, Shen and Wang asked whether monotone hazard rates permit a constant approximation. Their bicriteria theorem allows a receiver who is approximately optimal. This formulation requires exact maximization of posterior expected value.

[Scope review](review/scope.md) · [Review and limits](review/decision.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Checksums](SHA256SUMS)

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
