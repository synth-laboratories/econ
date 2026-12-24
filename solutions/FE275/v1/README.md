# Which memory rules sustain cooperation under implementation errors?

FE275 · v1 · Lean checked · Human technical review pending

No. At n = 3, b = 4, c = 1, and ε = 1/4, the reactive-3 rule p(d₁,d₂,d₃) = 1/2 + (1/4)(d₁ + d₃ + d₁d₂ − d₂d₃) equalizes every memory-3 opponent's payoff at 2, attains self-play payoff 3/(1 + 2u) → 3 = b − c as u ↓ 0, and lies outside the candidate affine family because its cross-difference is 1/4 ≠ 0.

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Nikoleta E. Glynatsi, Ethan Akin, Martin A. Nowak and Christian Hilbe, *Conditional cooperation with longer memory*](https://pure.mpg.de/rest/items/item_3628530_4/component/file_3628531/content#page=17), SI pp. 15–17, Remark 1(ii), Eq. (52).

**Prior work.** Glynatsi, Akin, Nowak, and Hilbe (PNAS 2024, SI pp. 15–17) derive the affine reactive-n partner family and ask whether every reactive-n partner under implementation errors must have that form. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Which memory rules sustain cooperation under implementation errors?*, FrontierEcon FE275, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE275/v1/) · [FrontierEcon](https://frontierecontheory.com/#p275).
