# Two messages per receiver under signal leakage

FE249 · v1 · Lean checked · Human review pending

No. With a fixed leakage graph, identical adoption thresholds and a binary sender payoff, three messages per receiver achieve the unrestricted optimum of one while the best two-message payoff can approach zero. The construction uses a growing population, a prior tending to zero and a monotone set payoff that rewards complementary actions.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Offline replay](traces/replay.txt)

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

[Nika Haghtalab, Mingda Qiao and Kunhe Yang](https://arxiv.org/pdf/2411.16624v2#page=21) asked whether two messages per receiver can approximate the best expected payoff under leakage. Their Appendix E.2 gives computational evidence of a strict gap on three receivers and uses equality relations between messages. This family rules out every positive constant approximation. Receivers respond to their observations, with no requirement that messages be obeyed as recommendations. The result concerns expected utility for a general nondecreasing set payoff.

[Haghtalab, Qiao and Yang, Appendices B and E](https://arxiv.org/pdf/2411.16624v2#page=28) develop related public-versus-private bounds and examples based on matching messages. Related ways to encode information appear in [Liporace, Chapter 2](https://iris.unibocconi.it/retrieve/66c6abb6-9091-46be-93a0-61950e68abd5/Liporace_Revised_Thesis.pdf#page=99) and [Babichenko, Talgam-Cohen, Xu and Zabarnyi](https://arxiv.org/pdf/2111.09789#page=8). [Kerman and Tenev](https://www.cerge-ei.cz/pdf/wp/Wp772.pdf#page=6) study one-hop spillovers in undirected networks. The separation here uses growing directed networks, a prior tending to zero and complementary adoption decisions.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
