# Do the other information-cost axioms imply continuity?

**Previous solution for bounded experiments** · [Davide Bordoli and Ryota Iijima · Remark 1 and Appendix B.3.3](https://arxiv.org/html/2509.00229v1#A3.SS3.SSS3) · 29 August 2025

Bordoli and Iijima proved the characterization for any finite number of states when likelihood ratios are bounded. The extension here allows unbounded ratios and derives convergence of costs under truncation from the axioms themselves.

FE001 · v1 · Lean checked · Human review pending

Yes. The first moment order suffices. Every such cost is a fixed nonnegative weighted sum of directed Kullback–Leibler divergences. The Lean proofs cover both the paper’s absolute moments and the benchmark’s signed moments.

[Luciano Pomatto, Philipp Strack and Omer Tamuz, *The Cost of Information*, Appendix A, p. 25](https://arxiv.org/pdf/1812.04211v1#page=25)

Any nonempty finite state space and arbitrary measurable signals. The state laws are mutually absolutely continuous, with finite absolute mixed moments of all orders for the log likelihood ratios. No bound on likelihood ratios or prior continuity assumption is required.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Paper metric](lean/Paper.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md)

After a Harbor upload failure, the retained formalization was continued from the unchanged checkpoint. The final [offline replay](traces/replay.txt) verified the proof. The separately checked absolute-moment supplement is documented in the execution record. The interrupted Harbor trial received no final proof reward. No claim of priority is made.

**Model design** · OpenAI (GPT-6.3 Astra for the research proof, GPT-6.2 Sol for review and teaching, Codex for the editorial supplement)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
