# Does extragradient converge in every ratio game?

FE271 · v1 · Lean checked · Human review pending

**No. One four-action game defeats every positive common fixed step.**

Fix any stopping floor strictly between zero and one. There is one rational four-action game with a unique equilibrium. For every positive common constant step, some initial pair stays a positive distance from that equilibrium forever. Both the pair and the distance can depend on the step.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Counterfactual](exercise.md)

**Question and prior work** · [Daskalakis, Foster and Golowich, NeurIPS 2020, §5.1, Open Problem 1](https://papers.nips.cc/paper_files/paper/2020/file/3b2acfe2e38102074656ed938abf4ac3-Paper.pdf#page=8)

The authors formulate the convergence question for the last iterate of projected extragradient. Their [longer version](https://arxiv.org/pdf/2101.04233#page=10) uses the same step for both queries, each from the original base.

[Scope review](review/scope.md) · [Review and limits](review/decision.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Checksums](SHA256SUMS)

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
