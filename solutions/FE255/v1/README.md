# Fair persuasion with correlated signals

FE255 · v1 · Lean checked · Human technical review pending

No absolute constant C ≥ 1 exists. On an explicit star correlated-persuasion instance with n = 2M + 1 agents, K = 2 buckets, and an integer monotone submodular constraint, every joint policy under the approximate receiver (and under exact selection) satisfies min_k L_k(U)/B_k < 46/(7M), defeating every C ≥ 1 at M = ⌈14C⌉.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Yanhan Bai, Kamesh Munagala, Yiheng Shen and Kangning Zhu, *Fair Persuasion*](https://arxiv.org/pdf/2511.08538#page=20), §5 / Theorem 4.9, p. 20.

**Prior work.** Bai, Munagala, Shen, and Zhu (FORC 2026, §5) prove an O(K)-approximation under independent signals and leave the correlated-signals simultaneous guarantee open. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Fair persuasion with correlated signals*, FrontierEcon FE255, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE255/v1/) · [FrontierEcon](https://frontierecontheory.com/#p255).
