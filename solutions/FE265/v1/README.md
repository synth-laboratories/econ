# Equal tail exponents and social learning efficiency

FE265 · v1 · Lean checked · Human technical review pending

Yes. Fixing G = Uniform(0,1) at tail exponent α = 1, the smooth symmetric densities f_in(q) = 1/2 + 3q(1−q) and f_eff(q) = 3(q^5 + (1−q)^5) both have tail exponent 1 and differ from G, yet learning is inefficient under (F_in, G) (expected total errors = ∞) and efficient under (F_eff, G) (expected total errors ≤ 42).

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Itai Arieli, Yakov Babichenko, Stephan Müller, Farzad Pourbabaee and Omer Tamuz, *The Hazards and Benefits of Condescension in Social Learning*](https://www.econstor.eu/bitstream/10419/320280/1/192052424X.pdf#page=8), §3, p. 33 (after Theorem 1) and note 5.

**Prior work.** Arieli, Babichenko, Müller, Pourbabaee, and Tamuz (Theoretical Economics, 2025, §3, note 5) characterized efficiency for unequal tail exponents and left equal tail exponents open; Rosenberg and Vieille (2019) resolved the well-specified case F = G. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Equal tail exponents and social learning efficiency*, FrontierEcon FE265, v1 (2026-12-24). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE265/v1/) · [FrontierEcon](https://frontierecontheory.com/#p265).
