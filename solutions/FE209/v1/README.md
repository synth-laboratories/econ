# Must a definable stochastic game have a definable Shapley operator?

FE209 · v1 · Lean checked · Human review pending

No. In a two-state game with continuous semialgebraic rewards and transitions, the two state values agree at exactly the positive dyadic powers $2^{-n}$ along a specified interval of continuation values. This infinite discrete set rules out every o-minimal expansion.

[Bolte, Gaubert and Vigeral, question Q](https://arxiv.org/pdf/1301.1967v1#page=3) already give an example where the operator ceases to be semialgebraic but remains globally subanalytic. This submission addresses the larger-structure question for unrestricted mixed actions. It makes no priority claim. The example has constant finite-horizon average values.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md)

The original Harbor upload failed at pass 17. An isolated compiler replayed the identical checkpoint. One further model call used the resulting diagnostics. A separate [offline check](traces/replay.txt) verified the final file with the three standard axioms. Harbor issued no final reward for this proof.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
