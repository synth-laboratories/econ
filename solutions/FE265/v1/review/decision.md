# FE265 · Review decision

**Full answer to the listed question. Human technical review pending.**

The answer to FE-265 is **yes**: there exists a single tail exponent $\alpha > 0$ (constructively $\alpha = 1$, and in prose every $\alpha > 0$) and two valid misspecified pairs $(F_1, G_1)$ and $(F_2, G_2)$ with $F_i \neq G_i$ sharing that tail exponent such that learning is efficient for one pair and inefficient for the other. Fixing $G = \mathrm{Uniform}(0,1)$, the smooth symmetric polynomial densities $f_{\mathrm{eff}}(q) = 3(q^5 + (1-q)^5)$ and $f_{\mathrm{in}}(q) = \frac{1}{2} + 3q(1-q)$ both have tail exponent $\alpha = 1$ and differ from $G$, yet $(F_{\mathrm{eff}}, G)$ achieves finite expected total errors ($W \le 42$) while $(F_{\mathrm{in}}, G)$ has infinite expected total errors ($W = \infty$).

## What to check

In [`../lean/Solution.lean`](../lean/Solution.lean) (lines 2354–2388), `FE265.fe265_main` proves the exact existential statement of FE-265: there exist `α > 0` and four measures `F₁, G₁, F₂, G₂ : Measure ℝ` all satisfying `IsSymmetricAtomlessLaw` and `HasTailExponent · α`, with `F₁ ≠ G₁`, `F₂ ≠ G₂`, `IsEfficient F₁ G₁`, and `¬ IsEfficient F₂ G₂`.

- `IsSymmetricAtomlessLaw` asserts `IsProbabilityMeasure μ`, `NullSingletonClass μ` (equivalent to atomlessness for finite Borel measures on `ℝ`), full support on `Set.Ioo 0 1`, and reflection invariance `μ.map (fun q => 1 - q) = μ`.
- `HasTailExponent` requires `0 < α` and `∃ c₁ c₂ δ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < δ` with `ENNReal.ofReal (c₁ * x ^ α) ≤ μ (Set.Ioc 0 x) ≤ ENNReal.ofReal (c₂ * x ^ α)` for all `x ∈ Set.Ioc 0 δ`, applied independently to each law so constants may depend on the law.
- `condSignalLaw₁` and `condSignalLaw₀` apply `F.withDensity` to `2 * q` and `2 * (1 - q)` (both proved to be probability measures on `(0, 1)`), and `jointLaw` mixes the `Measure.infinitePi` product laws with equal prior weights `1/2` on `Bool × (ℕ → ℝ)`.
- `oddsStep`, `oddsSeq`, `publicBelief`, and `actionSeq` start from `oddsSeq G q 0 = 1` (`p = 1/2`), use `decideAction` (`x ≤ qVal` for `true`, `qVal < x` for `false`), and depend on `qVal` *only* through `decideAction`, preventing private-signal leakage. For `G_unif`, `R_n > 0`, `x_n ∈ (0, 1)`, and `actionLikelihood ∈ (0, 1)` hold on every path, so Lean's `x / 0 = 0` division convention never triggers.
- `expectedWrongActions` integrates the measurable error count `∑' n : ℕ, if actionSeq G ω.2 n ≠ ω.1 then 1 else 0` in `ℝ≥0∞` under `jointLaw F`, and `IsEfficient F G` is `expectedWrongActions F G < ⊤`, constructively witnessed at `α = 1` by `(F_eff, G_unif)` (`≤ 42`) and `(F_in, G_unif)` (`= ⊤`).

The prose manuscript's Theorem 2 (extending the sharp dichotomy $c_F \gtrless \alpha c_G$ to every $\alpha > 0$) is verified mathematically and numerically, and is appropriately left outside the existential Lean headline.

Independent reviews: mathematical audit verdict `verified` / `full` / `novel` and independent Lean fidelity and scope review verdict `ACCEPT` ([scope.md](scope.md)).

## Prior work

Itai Arieli, Yakov Babichenko, Stephan Müller, Farzad Pourbabaee, and Omer Tamuz (2023 preprint; *Theoretical Economics* 20(1):27–56, 2025, [DOI:10.3982/TE5743](https://doi.org/10.3982/TE5743)), §3 (p. 33 after Theorem 1) and note 5, characterize efficiency for unequal tail exponents and explicitly leave the equal-exponent boundary open. Rosenberg and Vieille (*Econometrica*, 2019) and Hann-Caruthers, Martynov, and Tamuz (*JET*, 2018) treat the well-specified case $F = G$. [Detailed comparison with sources](prior.md). We make no claim of discovery priority.

## Verification

[`../lean/Solution.lean`](../lean/Solution.lean) (2,393 lines) passed two independent Lean `4.36.0` compilations and `leanchecker` kernel replays, both reporting `replay_passed: true` with identical hashes:

- Lean version · `4.36.0`
- Source SHA-256 · `0faa047707555953b5a7e44e4c75c76c5c6e0b5070f75deedd3fe91202498fc3`
- `.olean` SHA-256 · `bb01d7b5855b6fc52401c03123aebf1d5d7f986a96f5a0f0094b02359fa896dd`
- Reported axioms (`#print axioms FE265.fe265_main`) · `[propext, Classical.choice, Quot.sound]`
- First replay · `2026-12-24T05:40:51Z`, `compile_seconds: 11.6`, `replay_seconds: 3.37`
- Second replay · `2026-12-24T05:42:20Z`, `compile_seconds: 10.17`, `replay_seconds: 2.49`
- Source inspection ([scope.md](scope.md)) · zero `sorry`, `admit`, custom `axiom`, `opaque`, `unsafe`, `partial`, or `native_decide`
- Computational verification (`verify.py` + independent audit) · `verify.py` exited `0` under `python3 -W error` with exact `fractions.Fraction` checks for Theorem 1, numerical checks for Theorem 2 across $\alpha \in [0.3, 5.0]$, and Monte Carlo simulation; independent review added exhaustive $2^{12}$-path exact-rational verification for Lemma 3 and 60-digit `decimal.Decimal` plus $2^{10}$-path checks for Lemma 4

## Limits of the record

Kernel replay certifies `FE265.fe265_main` (Theorem 1 at $\alpha = 1$) against Lean's three standard axioms only. Theorem 2 (all $\alpha > 0$) is backed by mathematical audit and numerical checks rather than a Lean formalization, and neither theorem claims behavior on the exact critical boundary $c_F / c_G = \alpha$. No claim of discovery priority is made; economic interpretation, exposition, and literature comparison remain open to human scrutiny. **Human technical review pending.**

[One-pager](../one-pager.md) · [Technical summary](../summary.md) · [Exercises](../exercise.md) · [Scope review](scope.md) · [Prior work](prior.md)
