# Zero value of commitment in general non-normal evidence games

FE326 · v1 · Lean checked · Human technical review pending

Complete Three-Regime Trichotomy (proof). Normality is neither necessary in Regime I nor sufficient in Regimes II and III. (1) Regime I (U_{1D-aff-conc}, including all binary-action games |A| = 2 with arbitrary state-dependent (u_S, u_R) and all 1D compact-interval games with concave u_R and bidirectional affine u_S(θ, a) = s(θ)a + c(θ)): V_commit = V_PBE holds unconditionally for every finite evidence structure (normal or non-normal) and every full-support prior. (2) Regime II (relaxing any pillar of Regime I while preserving a common ordinal sender ranking—U_SI for finite |A| ≥ 3, U_{multi-proj}, U_{multi-SI-conc} for d ≥ 2, U_{1D-SI-quasi}, or U_{1D-SD-mon}): V_commit = V_PBE holds if and only if (Θ, E, M) satisfies (C_SI)—every connected component C = (Θ_C, E_C) of the bipartite incidence graph G_M has |E_C| = 1 or a singleton-support message for every θ ∈ Θ_C. (3) Regime III (general continuous (u_S, u_R) on finite |A| ≥ 3 or 1D quadratic-bias preferences on [0, 1]): V_commit = V_PBE holds if and only if (Θ, E, M) satisfies (C_all)—every connected component has |Θ_C| = 1 or |E_C| = 1. Both Regimes II and III satisfy prior-quantifier invariance (∀μ ∈ Δ°(Θ) ⟺ ∃μ ∈ Δ°(Θ)). Finally, Proposition 4 separates pure-sender from mixed PBE in Regime I: normality (even with a grand no-evidence message) fails pure-sender equivalence (V_{pure-PBE} = 0 < 1 = V_commit = V_PBE), whereas laminarity guarantees V_{pure-PBE} = V_commit.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Elchanan Ben-Porath, Eddie Dekel and Barton L. Lipman, *Mechanisms with Evidence: Commitment and Robustness*](https://doi.org/10.3982/ECTA14991), Econometrica 87(2), 2019, pp. 529–566 (with Hart, Kremer, and Perry, AER 2017, and Sher, GEB 2011).

**Prior work.** Glazer and Rubinstein (Econometrica 2004; JET 2006) established zero value of commitment in binary persuasion games with state-independent senders; Bull and Watson (JET 2007) formalized hard-evidence normality; Sher (Games and Economic Behavior 71(2), 2011, 409–419) identified receiver concavity in state-independent u_S as the driving mechanism; Hart, Kremer, and Perry (AER 2017) and Ben-Porath, Dekel, and Lipman (Econometrica 87(2), 2019, 529–566) proved commitment equivalence under normal evidence structures and simple single-dimensional or monotone preferences; and Rappoport (2024) studied verifiable-disclosure mechanisms under evidence structures. No matching complete necessary-and-sufficient characterization for general non-normal or multidimensional single-sender evidence games was located as of 2026-12-25. No claim of discovery priority is made. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Zero value of commitment in general non-normal evidence games*, FrontierEcon FE326, v1 (2026-12-25). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE326/v1/) · [FrontierEcon](https://frontierecontheory.com/#p326).
