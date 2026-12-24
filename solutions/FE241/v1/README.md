# Optimal truthful unit-interval covering for four agents

FE241 · v1 · Lean checked · Human technical review pending

The exact infimum over all universally strategyproof randomized rules for four agents is 5/4, attained by randomizing uniformly between the second and third order statistics. The matching lower bound holds without anonymity, onto-reports, rank-based selection, continuity, or Moulin structure, and remains 5/4 even if zero-optimum profiles are omitted.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Alexandros A. Voudouris, *Optimal Rank Lotteries for Truthful Unit-Interval Covering*](https://arxiv.org/pdf/2608.24193v2#page=12), §6, pp. 9 and 12.

**Prior work.** Voudouris (2026) proves 5/4 is optimal among rank lotteries and establishes a 9/8 general lower bound, leaving the (9/8, 5/4) gap open for arbitrary universally strategyproof randomized rules. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Optimal truthful unit-interval covering for four agents*, FrontierEcon FE241, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE241/v1/) · [FrontierEcon](https://frontierecontheory.com/#p241).
