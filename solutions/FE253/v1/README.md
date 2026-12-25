# Anecdotes versus statistics in high-dimensional electorates

FE253 · v1 · Lean checked · Human technical review pending

Yes (proof). For every admissible choice of primitives (μ, v₀, τ) with v₀ > μ and every fixed voting quota q ∈ (0, 1], there exists a finite dimension threshold k₀ = k₀(q, τ) ≥ 1 such that for all k ≥ k₀, disclosing the population mean strictly outperforms the supremum over all single-anecdote locations in [0, 1]^k. For unanimous quota q = 1, strict dominance holds in every dimension (k₀ = 1). The proof establishes exact Gaussian passage probabilities, proves center optimality x₀* = (1/2, ..., 1/2) via coordinatewise Fubini symmetrization, derives Schoenberg's representation τ(d) = ∫_{(0,∞)} e^{-s d²} dν(s) via isometric cube embedding, and combines a Decreasing-Ratio Association Lemma, universal 1D spectral inequalities, Chebyshev and Efron–Stein Poincaré radius concentration, and a three-region spectral decomposition—without assuming a unique crossover (indeed, explicit two-scale mixtures exhibit non-monotone finite-k reversals).

[One-page explanation](one-pager.md) · [Technical note](summary.md) · [Manuscript](manuscript.md) · [Lean](lean/Solution.lean) · [Exercise](exercise.md)

**Question.** [Arjada Bardhi and Nina Bobkova, *Anecdotes or Statistics?*](https://static1.squarespace.com/static/5a961a34f8370a38a4fc0685/t/6a533fa1fb742f7c1c10bae7/1783840673264/draft_12_forposting.pdf#page=31), 10 July 2026 draft, PDF pp. 30–31, fixed-quota conjecture.

**Prior work.** Bardhi and Bobkova (10 July 2026 draft, Anecdotes or Statistics?) established the one-dimensional comparison (Proposition 4.1, PDF p. 16) and varying-correlation-length comparative statics (Proposition 4.2), while proposing the high-dimensional fixed-quota dominance prediction on PDF pp. 30–31 without a proof; no matching resolution was located as of 2026-12-20. The proof draws on Schoenberg's (1938) and Bernstein's (1928) characterization of radial positive-definite kernels valid in all Euclidean dimensions. No claim of discovery priority is made. [Full comparison](review/prior.md)

## Evidence

- [Statement and decision](review/decision.md) · [Technical assessment](review/scope.md) · [Automated reader test](review/reader.md)
- [Kernel replay 1](lean/replay.json) · [Kernel replay 2](lean/replay2.json) · [Checksums](SHA256SUMS)

No timed leaderboard score or discovery priority is claimed.

**Model design** · Google DeepMind (Gemini 4 Neon, research, formalization, and review)

**Compute** · Google (inference), Synth Laboratories (local compute)

## Citation and corrections

*Anecdotes versus statistics in high-dimensional electorates*, FrontierEcon FE253, v1 (2026-12-25). [Version directory](https://github.com/synth-laboratories/econ/tree/main/solutions/FE253/v1/) · [FrontierEcon](https://frontierecontheory.com/#p253).
