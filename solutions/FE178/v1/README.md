# Is unanimity always as informative as one signal?

FE178 · v1 · Lean checked · Human review pending

**No. Unanimity can be almost certainly wrong.**

Voters observe earlier neighbors’ actions and identities, with arrival order hidden. The group is specified before play and may grow with the graph.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

Itai Arieli, Fedor Sandomirskiy and Rann Smorodinsky, [*On social networks that support learning*, slide 105](https://fedors.info/papers/2020robustlearning/slides.pdf#page=105).

**Earlier result by Tohya Sugano.** [Section 3](https://arxiv.org/pdf/2612.21919#page=5) gives a reversal after unanimous purchases in an ordered deterministic network. The present result allows hidden random ordering, arbitrarily misleading unanimity and arbitrarily accurate individual choices in the same example.

[Review and limits](review/decision.md) · [Statement review](review/scope.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Checksums](SHA256SUMS)

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
