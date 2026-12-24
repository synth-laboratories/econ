# Approximating costly two-sided matching

FE285 · v1 · Lean checked · Human technical review pending

No. Costly two-sided matching is APX-hard even on simple graphs of maximum degree 5 with one-sided inspection and nonnegative Bernoulli prizes, via an exact martingale embedding of weighted Query-Commit Stochastic Matching and a 4-way supermodular threshold reduction from cubic MAX-IS. Consequently, no polynomial-time algorithm can output a (possibly randomized) feasible policy attaining (1−ε₀)OPT unless NP = RP, and no deterministic PTAS for OPT exists unless P = NP.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Robin Bowers and Bo Waggoner, *Matching with Nested and Bundled Pandora Boxes*](https://arxiv.org/pdf/2406.08711v2#page=20), arXiv:2406.08711v2, §6.1 Open Problem 1, p. 20.

**Prior work.** Bowers and Waggoner (Nov 2024, arXiv:2406.08711v2, §6.1 Open Problem 1, p. 20) proved a constant-factor approximation for Pandora's Matching Problem and asked whether it admits a PTAS or is APX-hard. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Approximating costly two-sided matching*, FrontierEcon FE285, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE285/v1/) · [FrontierEcon](https://frontierecontheory.com/#p285).
