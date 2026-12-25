# Computational complexity of sender-optimal cheap talk

FE327 · v1 · Lean checked · Human technical review pending

Complete dichotomy (proof). Sender-optimal finite cheap talk with a constant number of receiver actions |A| = k ≥ 3 exhibits a sharp computational and message-complexity phase transition right between k = 3 and k = 4. For k = 3, the problem is in deterministic P: every instance attains its supremum V*_CT at an exact cheap-talk equilibrium using at most 3 messages—proved via a 2D fixed-normal support-function LP whose boundary constraints across the three 1D edges of Δ₂ have rank at most 3—and this bound is tight on a 4-state uniform-prior integer-payoff game (5/2 < 5 = 5 < 55/6); enumerating at most O(n³) cyclic breakpoint partitions and 7³ = 343 support triples decouples receiver obedience (LP1) from sender incentive compatibility (LP2) to compute V*_CT in deterministic poly(n, L) time. For k = 4 (and every fixed constant k ≥ 4 via strictly dominated action padding), deciding V*_CT ≥ τ is NP-hard even under a uniform prior and exact integer utilities, proved by a deterministic polynomial-time Karp reduction from Subset Sum using a 3D parabolic guard pyramid on a 2D facet of Δ₃ with n = 2m + 1 states, YES value (3T - A)/(2m + 1), and sharp NO gap 1/(2m + 1); setting a_i = 1, T = m simultaneously yields a linear message lower bound |M| ≥ (n + 1)/2 for every optimal equilibrium. Strong NP-hardness under unary encoding at k = 4 remains open.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Yakov Babichenko, Inbal Talgam-Cohen, Haifeng Xu and Konstantin Zabarnyi, *Algorithmic Cheap Talk*](https://arxiv.org/pdf/2311.09011), ACM EC 2024 (doi:10.1145/3670865.3673604) / arXiv:2311.09011, constant |A| ≥ 3 open problem.

**Prior work.** Building on Crawford and Sobel (1982) and Lipnowski and Ravid (2020), Babichenko, Talgam-Cohen, Xu, and Zabarnyi (ACM EC 2024, doi:10.1145/3670865.3673604, arXiv:2311.09011) proved that computing sender-optimal cheap talk is NP-hard for general (|Ω|, |A|), solvable in linear time for |A| = 2, and solvable in polynomial time for constant |Ω| or state-independent sender preferences, explicitly posing constant |A| ≥ 3 as an open problem. Related geometric analyses of unmediated and informed communication appear in Salamanca (2021) and Koessler and Skreta (2023). No matching resolution for fixed k ≥ 3 was located as of 2026-12-25. No claim of discovery priority is made. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Computational complexity of sender-optimal cheap talk*, FrontierEcon FE327, v1 (2026-12-25). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE327/v1/) · [FrontierEcon](https://frontierecontheory.com/#p327).
