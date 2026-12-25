# Roberts' theorem on the full monotone combinatorial domain

FE309 · v1 · Lean checked · Human technical review pending

No (disproof). For every n ≥ 2 and every m ≥ 1 (in particular every n ≥ 2, m ≥ 3), the explicit closed-form Mechanism Δ_n on feasible allocations A is deterministic, exact DSIC, ex-post IR, NPT, zero-empty-pay, strongly onto A on int(V_mon)^n, exact Allocation Non-Bossy (ANB), exact Monotone Weak-IIA, fully Player-Decisive, and has globally continuous menu prices—yet is NOT a global affine maximizer on int(V_mon)^n (certified by an exact 4(n-1)-profile rational Farkas certificate). A companion Mechanism Γ_n yields the analogous disproof on complete allocations A_full for all n ≥ 2, m ≥ 2 (with continuous menus on {∅, M}). Mechanism Δ_n simultaneously refutes Lavi, Mu'alem, and Nisan's (FOCS 2003) conjecture that the 'almost' qualifier in their combinatorial-auction Roberts theorem is merely a proof artifact, while leaving open whether dropping Weak-IIA/ANB still forces almost affine maximization.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Ron Lavi, Ahuva Mu'alem and Noam Nisan, *Towards a Characterization of Truthful Combinatorial Auctions*](https://doi.org/10.1109/SFCS.2003.1238230), FOCS 2003, pp. 574–583, §1 & §4–5.

**Prior work.** Roberts (1979) proved affine maximization on unrestricted domains with externalities. Lavi, Mu'alem, and Nisan (FOCS 2003, §1 & §4–5) proved that onto deterministic DSIC combinatorial auctions on V_mon^n satisfying Weak-IIA and decisiveness are almost affine maximizers (coinciding with an affine maximizer above a finite valuation threshold) and conjectured that 'almost' was merely a proof artifact; Bikhchandani et al. (Econometrica 2006) characterized DSIC via weak monotonicity; Dobzinski and Nisan (STOC 2007 / Combinatorica 2011) studied limitations of VCG-based mechanisms; and Nath and Sen (ACM TEAC 2015) proved affine maximization on unrestricted selfish domains under non-bossiness. This disproof separates two questions: (Q1) removing 'almost' (global affine maximization on int(V_mon)^n) is unconditionally refuted by Mechanism Δ_n even when Monotone Weak-IIA, ANB, Player Decisiveness, IR, NPT, strong interior surjectivity, and continuous menus all hold; (Q2) whether dropping Weak-IIA and ANB still forces almost affine maximization (or global linear maximization under scale invariance) remains open. No claim of discovery priority is made. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Roberts' theorem on the full monotone combinatorial domain*, FrontierEcon FE309, v1 (2026-12-25). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE309/v1/) · [FrontierEcon](https://frontierecontheory.com/#p309).
