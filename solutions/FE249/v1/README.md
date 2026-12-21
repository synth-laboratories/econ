# Two messages per receiver under signal leakage

FE249 · v1 · Lean checked · Human review pending

No. With a fixed leakage graph, identical adoption thresholds and a binary sender payoff, three messages per receiver achieve the unrestricted optimum of one while the best two-message payoff can approach zero. The construction uses a growing population, a prior tending to zero and a monotone set payoff that rewards complementary actions.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Offline replay](traces/replay.txt)

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

[Nika Haghtalab, Mingda Qiao and Kunhe Yang](https://arxiv.org/pdf/2411.16624v2#page=21) asked whether two messages per receiver can approximate the best expected payoff under leakage. Their Appendix E.2 gives computational evidence of a strict gap on three receivers and uses equality relations between messages. This family rules out every positive constant approximation. Receivers respond to their observations, with no requirement that messages be obeyed as recommendations. The result concerns expected utility for a general nondecreasing set payoff.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
