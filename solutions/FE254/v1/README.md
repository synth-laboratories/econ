# Does convex elicitation of tail risk require three coordinates?

FE254 · v1 · Lean checked · Human review pending

**Yes. Three coordinates suffice, and two cannot work.**

For every lower-tail probability strictly between zero and one, the minimum report dimension is three on all positive continuous densities with finite first absolute moment.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Counterfactual](exercise.md)

**Question and prior work** · [Jessie Finocchiaro, Rafael Frongillo and Bo Waggoner, §4.1 after Corollary 4](https://papers.nips.cc/paper_files/paper/2021/file/b91a76b0b2fa7ce160212f53f3d2edba-Paper.pdf#page=9) · [Long version after Corollary 19](https://arxiv.org/pdf/2102.08218#page=12)

The authors proved a lower bound of two and conjectured three. Their discussion credits earlier work on joint elicitation of a quantile and tail risk. Here the impossibility covers indirect elicitation through any decoder and an explicit construction attains the bound.

[Scope review](review/scope.md) · [Review and limits](review/decision.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Checksums](SHA256SUMS)

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
