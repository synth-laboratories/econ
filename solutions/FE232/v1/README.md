# Information costs without continuity or Blackwell monotonicity

FE232 · v1 · Lean checked · Human review pending

Continuity is unnecessary. On the full finite-moment domain, the three axioms force a unique nonnegative weighted sum of ordered Kullback–Leibler divergences. Likelihood ratios can be unbounded. Neither continuity nor monotonicity under strict Blackwell dominance is assumed.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Offline replay](traces/replay.txt)

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

[Luciano Pomatto, Philipp Strack and Omer Tamuz](https://arxiv.org/pdf/1812.04211v4#page=40) established the characterization with continuity and asked whether that axiom was necessary. Their Appendix H treats the bounded binary case with monotonicity. [Davide Bordoli and Ryota Iijima](https://arxiv.org/html/2509.00229v1#A3.SS3.SSS3) treated bounded experiments with finitely many states under monotonicity.

**Earlier FrontierEcon result.** [FE001](https://frontierecontheory.com/#p1) allowed unbounded likelihood ratios but required Blackwell monotonicity. FE232 only requires equal costs for Blackwell-equivalent experiments. The same characterization follows from weaker assumptions.

The [October 2026 revision by Bordoli and Iijima](https://drive.google.com/file/d/1mNnJhvVGjMtfa8_3rBzgpmMokn4l-tyb/view?usp=sharing) retains the bounded domain and monotonicity assumption. For a related characterization by monotone derivations on finite matrices, see [Farooq, Fritz, Haapasalo and Tomamichel, Proposition 14](https://arxiv.org/pdf/2301.07353#page=20).

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
