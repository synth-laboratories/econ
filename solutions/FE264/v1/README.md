# Is greedy persuasion always optimal on a uniform belief grid?

FE264 · v1 · Lean checked · Human review pending

**No. Saving favorable histories can speed up adoption.**

For every discount strictly between zero and one and every grid with at least three intervals, an off-grid threshold makes a two-date policy optimal and strictly better than every greedy rule. This holds for every horizon including date three, even an infinite horizon.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Counterfactual](exercise.md)

**Question and prior work** · [Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, 2024, §4.3](https://arxiv.org/pdf/2407.13964#page=22)

The authors discuss greedy stopping on belief grids with a deterministic initial belief. Section 4.1 allows a threshold between grid points. The counterexample concerns that uniform-grid branch.

[Scope review](review/scope.md) · [Review and limits](review/decision.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Checksums](SHA256SUMS)

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
