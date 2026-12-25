# Balanced fair and efficient allocation

FE210 · v1 · Lean checked · Human technical review pending

No (conditional disproof under PPAD ⊄ P). No pseudopolynomial-time algorithm running in time poly(n, m, v_max) can compute an integral balanced, envy-free up to one good (EF1), and constrained fractionally Pareto optimal (balanced fPO) allocation for an arbitrary number of agents n under nonnegative integer additive valuations unless PPAD ⊆ P. Specifically, there is a deterministic polynomial-time Turing reduction from ε-approximate Hylland–Zeckhauser (HZ) equilibrium (with n agents, integer utilities in {0, ..., U_0}, U := U_0 + 1, and accuracy ε = 1/E) to balanced EF1 + balanced fPO on an explicit divisible instance I = (N', M', v) with |N'| = O(n^9 U^3 E^6) agents, |M'| = O(n^17 U^7 E^14) indivisible goods (|N'| ∣ |M'|), and valuations bounded by v_max = O(n^4 U^3 E^4). The reduction combines an Exact Replication Reduction (yielding exact type-level fPO and (V/K)-EF) with a Gold–Trash–Interpolation market (forcing p_bot = 0, p_top = 1, p_t ≥ 0, α_k ≥ 0, W_max ≤ 1/U, spending spread ≤ 4/L + 12L/K, B ≥ 1/(2Q), p_g/B ≤ 2n, and w_k/B ≥ 1/(4U)) and a rank-1 doubly stochastic repair plus two-case price normalization that recovers all five conditions of an ε-HZ equilibrium in polynomial time via a single dual LP. Applying the 3v + 1 shift shows that hardness persists when n ∣ m and all valuations are strictly positive integers. Combining with Chen, Chen, Peng, and Yannakakis (SODA 2022, Theorem 1) refutes pseudopolynomial-time algorithms unless PPAD ⊆ P. Complementing this general-n impossibility, balanced EF1 + balanced fPO is computable in strongly polynomial time O(m^2 log m) for n = 2 agents.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Benjamin Cookson, Nisarg Shah and Paritosh Verma, *Fair and Efficient Balanced Allocations for Additive Valuations*](https://arxiv.org/pdf/2608.06325#page=34), 2026 · §6 Open Question 6, fractional constraints in Eq. (1).

**Prior work.** In the unconstrained additive setting, Barman, Krishnamurthy, and Vaish (EC 2018) proved that EF1 + fPO can be computed in pseudopolynomial time via linear Fisher market price-rise dynamics. Under balanced cardinality constraints, the underlying fractional equilibrium is the Hylland–Zeckhauser (1979) pseudomarket, whose complexity was studied by Vazirani and Yannakakis (ITCS 2021) and whose inverse-polynomial ε-approximate equilibrium computation was proved PPAD-complete (even for 4-valued utilities) by Chen, Chen, Peng, and Yannakakis (SODA 2022, arXiv:2107.05746), with subsequent approximation work by Tröbst and Vazirani (2024). Cookson, Shah, and Verma (2026, arXiv:2608.06325, §6 Open Question 6) proved unconditional existence of integral balanced EF1 + balanced fPO via KKM and price-interlacing and left pseudopolynomial computability open. No claim of discovery priority is made. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Balanced fair and efficient allocation*, FrontierEcon FE210, v1 (2026-12-25). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE210/v1/) · [FrontierEcon](https://frontierecontheory.com/#p210).
