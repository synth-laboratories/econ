# Optimal local tolls and load balancing on identical machines

FE274 · v1 · Lean checked · Human technical review pending

Yes. For every integer d ≥ 2 (and d ≥ 1), the worst-case Price of Anarchy P_d under optimal real-valued local tolls equals the untolled worst-case ratio Q_d on restricted identical-machine load balancing. Both equal L*_{≤d} and are attained by an explicit linear, nonnegative, monotone-effective-cost local toll rule.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Dario Paccagnan, Rahul Chandan, Bryce L. Ferguson and Jason R. Marden, *Optimal Taxes in Atomic Congestion Games*](https://arxiv.org/pdf/1911.09806#page=22), §7, first conjecture.

**Prior work.** Paccagnan, Chandan, Ferguson, and Marden (2019 / ACM TEAC 2021, §7) characterize optimal local taxes via smoothness programs and conjecture P_d = Q_d for every polynomial degree d ≥ 2. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Optimal local tolls and load balancing on identical machines*, FrontierEcon FE274, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE274/v1/) · [FrontierEcon](https://frontierecontheory.com/#p274).
