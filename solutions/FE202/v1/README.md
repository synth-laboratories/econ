# Symmetric capacity of Blackwell’s binary multiplying channel

FE202 · v1 · Lean checked · Human technical review pending

Strictly smaller (C_sym < R_ZBS*). A genie-free single-letter symmetric-pair converse proves that the symmetric capacity of Blackwell’s binary multiplying channel satisfies C_sym ≤ R_sym-pair*, and an explicit 4-parameter rational dual certificate certifies R_sym-pair* ≤ 0.63914 bits per channel use. Meanwhile, an explicit 3-point rational configuration witnesses R_ZBS* ≥ 0.64628315 bits, establishing a strict separation exceeding 0.007143 bits below the Zhang–Berger–Schalkwijk (1986) / Hekstra–Willems (1989) dependence-balance outer bound.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Andries P. Hekstra and Frans M. J. Willems, *Dependence balance bounds for single-output two-way channels*](https://doi.org/10.1109/18.42175), IEEE Trans. Inf. Theory 35(1), 1989, §VI, pp. 44–53.

**Prior work.** Shannon (1961) introduced Blackwell’s binary multiplying channel with outer bound log₂((1+√5)/2) ≈ 0.69424 bits; Schalkwijk (1982, 1983) reached ≈ 0.63056 bits; Zhang, Berger, and Schalkwijk (1986) and Hekstra and Willems (1989, §VI) proved the dependence-balance outer bound R_ZBS* ≈ 0.64628315 bits and left tightness open. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Symmetric capacity of Blackwell’s binary multiplying channel*, FrontierEcon FE202, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE202/v1/) · [FrontierEcon](https://frontierecontheory.com/#p202).
