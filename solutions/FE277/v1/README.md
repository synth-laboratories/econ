# Unique coordination cycle under best-response dynamics

FE277 · v1 · Lean checked · Human technical review pending

Yes. For every s > 0, r > 0, and k ∈ (0, 1), there exists a unique cycle Γ ⊂ [0, 1] × ℝ, and Γ equals the ω-limit set of every locally absolutely continuous best-response trajectory starting in [0, 1] × ℝ \ {(k, k)} under arbitrary tie-breaking on x = y. Every such trajectory escapes the repelling sliding segment and converges via a strictly monotone Poincaré return map to the unique orbit.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [George Loginov, *Cyclical behavior of evolutionary dynamics in coordination games with changing payoffs*](https://arxiv.org/pdf/2106.08224#page=28), Conclusion conjecture, pp. 27–28.

**Prior work.** Loginov (IJGT 2022, arXiv:2106.08224, Prop. 1, pp. 14–16) proved each non-steady trajectory approaches a cycle and conjectured in the Conclusion (pp. 27–28) that all trajectories share one unique limit cycle. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Unique coordination cycle under best-response dynamics*, FrontierEcon FE277, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE277/v1/) · [FrontierEcon](https://frontierecontheory.com/#p277).
