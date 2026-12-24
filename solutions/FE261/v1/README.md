# Existence in heterogeneous evolutionary games at small discounts

FE261 · v1 · Lean checked · Human technical review pending

No. Whenever the inverse utility gap is integrable against the initial profile, the coupled Bellman and literal-density equations force δ > 1/(2K_y). For smooth μ⁰_y(dx) = 2(1−x)dx and U(x,y,m) = x, no literal-density solution exists for any 0 < δ ≤ 1/4 (certified by I(1/4) = 19/24 < 1), though solutions exist for δ > 1/2.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Hidekazu Yoshioka, Motoh Tsujimura and Yuta Tanaka, *Mean Field Games with Heterogeneous Agents and Stationary Equilibria*](https://arxiv.org/pdf/2506.02644#page=29), §5, p. 29, equation (24).

**Prior work.** Yoshioka, Tsujimura, and Tanaka (2025/2026, §5) prove stationary existence at sufficiently large discounts and leave existence at small discounts open. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Existence in heterogeneous evolutionary games at small discounts*, FrontierEcon FE261, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE261/v1/) · [FrontierEcon](https://frontierecontheory.com/#p261).
