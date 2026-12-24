# Can prior invariance coexist with other sequential information costs?

FE279 · v1 · Lean checked · Human technical review pending

Yes, for every finite state space with at least three states. Scaling M(π) by 2 on the three-state interior and by 1 on two-state faces yields a finite, nonnegative, weakly lower semicontinuous cost satisfying Ψ(C*) = C* pointwise on all of R and identical-support prior invariance for all Polish-signal experiments, yet not proportional to M.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Alexander W. Bloedel and Weijie Zhong, *The Cost of Optimally Acquired Information*](https://arxiv.org/pdf/2511.05466v1#page=37), §5.3, p. 37, footnote 56.

**Prior work.** Bloedel and Zhong (Nov 2025, §5.3 & Theorem 5(iii)) show M satisfies prior invariance and dynamic consistency and leave open whether other full-domain costs exist. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Can prior invariance coexist with other sequential information costs?*, FrontierEcon FE279, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE279/v1/) · [FrontierEcon](https://frontierecontheory.com/#p279).
