# Finite-player error rate for correlated equilibria

FE257 · v1 · Lean checked · Human technical review pending

No. For every fixed finite-horizon, finite-state and finite-action mean-field game with Euclidean-Lipschitz rewards and transitions, every Borel correlation device ρ on Δ(Π), and both CE and CCE, |D_N − D_∞| ≤ (1 + √2) C₀ N^(−1/2) (and identically for nonnegative tolerances ε_N, ε_∞), where C₀ depends only on (T, |X|, L_r, L_p, R_osc) and never on N, ρ, or |Π|. Thus D_N − D_∞ ≥ c N^(−1/4) can hold for at most finitely many N for any c > 0.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Paul Muller, Romuald Elie, Mark Rowland, Mathieu Laurière, Julien Perolat, Sarah Perrin, Matthieu Geist, Georgios Piliouras, Olivier Pietquin and Karl Tuyls, *Learning Correlated Equilibria in Mean-Field Games*](https://arxiv.org/pdf/2208.10138#page=32), §5.1, Theorems 24–25, pp. 31–32.

**Prior work.** Muller et al. (2022, arXiv:2208.10138, §5.1) proved O(N^(-1/2)) for finitely supported devices (Theorem 24) and O(N^(-1/4)) for general Borel devices (Theorem 25), leaving whether N^(-1/4) is sharp open. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Finite-player error rate for correlated equilibria*, FrontierEcon FE257, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE257/v1/) · [FrontierEcon](https://frontierecontheory.com/#p257).
