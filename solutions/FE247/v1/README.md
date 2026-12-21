# Learning contracts with a payment cap in every round

FE247 · v1 · Lean checked · Human review pending

Even with three hidden actions, a fixed agent can force expected regret of at least (T − 1)/12 for T = 2ʰ and m = 512h + 1 outcomes, for every positive integer h. Each outcome payment must lie in [0, 1] in every round. This rules out uniform polynomial dependence on dimension with a fixed sublinear power of T.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Offline replay](traces/replay.txt)

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

This is the strict payment-cap formulation motivated by [Paul Dütting, Michal Feldman and Inbal Talgam-Cohen, §7.2](https://arxiv.org/pdf/2412.16384#page=83). The distinction matters even for three actions.

[Bacchiocchi et al., Algorithms 1 and 5](https://arxiv.org/html/2309.09801v4) allow larger exploratory payments while comparing against bounded contracts. Their positive result stands. The polynomial-action question with that extra freedom remains outside this proof.

The paired perturbations are related to [Paninski’s uniformity-testing construction](https://www.columbia.edu/cu/neurotheory/pdfs/Paninski_2008.pdf). Here the principal observes a sample from the hidden distribution only when a contract induces the corresponding action.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
