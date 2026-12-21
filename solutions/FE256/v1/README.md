# Is Zhu’s two-arc posterior law extreme?

FE256 · v1 · Lean checked · Human review pending

No. Zhu’s law is a mixture of two distinct coherent laws. Both keep the same prior of one half, but their marginal distributions change. Zhu already proved extremality when both marginals must remain uniform.

[Summary](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Scope review](review/scope.md) · [Exercise](exercise.md) · [Provenance](provenance.json) · [Traces](traces/README.md) · [Offline replay](traces/replay.txt)

Harbor and a separate offline replay checked the original Lean proof with Lean 4.36.0. The pinned environment includes Mathlib.Basic.Real.Basic. The axiom report for Zhu.resolution lists only propext, Classical.choice and Quot.sound. Human review is pending. No priority claim is made.

[Theodore Zhu, §3.7](https://escholarship.org/uc/item/8001f519) established coherence and uniform marginals, and suggested a decomposition along zigzag orbits. The arc construction draws on [Dubins and Pitman, Lemma 2](https://doi.org/10.1007/BF00538887). Zhu proved extremality with fixed uniform marginals using a theorem of [Seethoff and Shiflett](https://doi.org/10.1007/BF00533599).

[Cichomski and Osękowski, Theorem 1.8](https://doi.org/10.1017/jpr.2024.1) characterized extremality through uniqueness and minimality. Their [work on atomless laws](https://doi.org/10.1007/s10959-024-01370-0) relates invariant sets to minimality. Here the specific step is constructing a nontrivial invariant set for Zhu’s two arcs and conditioning on it and its complement. The two resulting laws retain the original prior.

**Model design** · OpenAI (GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)
