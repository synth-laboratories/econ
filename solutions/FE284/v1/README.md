# Approximating Pandora's Box with optional inspection

FE284 · v1 · Lean checked · Human technical review pending

No. Exact optimization of Pandora's Box with optional inspection is strongly NP-hard via a polynomial-time reduction from CLIQUE producing O(n₀²) boxes with polynomially bounded rational prizes, probabilities, and costs and a Ω(1/poly(n₀)) relative optimum gap. Consequently, no polynomial-time algorithm in (L, 1/ε) can output a (possibly randomized) feasible executable policy with polynomial online work attaining (1−ε)OPT unless NP = RP, and no deterministic FPTAS exists unless P = NP.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Hu Fu, Jiawei Li and Daogao Liu, *Pandora Box Problem with Nonobligatory Inspection: Hardness and Approximation Scheme*](https://arxiv.org/pdf/2207.09545v2#page=14), STOC 2023 / arXiv:2207.09545v2, §5, p. 14.

**Prior work.** Fu, Li, and Liu (STOC 2023 / arXiv:2207.09545v2) proved weak NP-hardness and a PTAS for Pandora's Box with nonobligatory inspection and left the existence of an FPTAS open in §5 (p. 14); Beyhaghi and Cai (STOC 2023) independently gave a PTAS. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Approximating Pandora's Box with optional inspection*, FrontierEcon FE284, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE284/v1/) · [FrontierEcon](https://frontierecontheory.com/#p284).
