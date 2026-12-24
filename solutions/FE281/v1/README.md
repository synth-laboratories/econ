# Incremental learning optimization is not idempotent

FE281 · v1 · Lean checked · Human technical review pending

No. For every finite state space with at least two states, there exist a direct cost C vanishing on point masses and a two-point belief law π with I(C)(π) = 1/18 and I(I(C))(π) = +∞, whereas I(I(C)) ≥ I(C) holds universally. The first application eliminates a hyperplane sustained only by macroscopic jumps, enabling a disconnecting open cover in the second application.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Alexander W. Bloedel and Weijie Zhong, *The Cost of Optimally Acquired Information*](https://arxiv.org/pdf/2511.05466v1#page=42), §6.2, Table 5 and footnote 67, p. 42.

**Prior work.** Bloedel and Zhong (Nov 2025, arXiv:2511.05466v1, §6.2, Table 5 & fn. 67) proved idempotence for unrestricted sequential learning Φ (Theorem 1) and conditional incremental cases, leaving general idempotence of I open. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Incremental learning optimization is not idempotent*, FrontierEcon FE281, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE281/v1/) · [FrontierEcon](https://frontierecontheory.com/#p281).
