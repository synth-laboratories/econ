# Independent Lean Fidelity & Scope Review — FE-261

**Verdict: `ACCEPT`**

- **Target file:** [`Solution.lean`](../lean/Solution.lean) (929 lines, unmodified)
- **Specification:** `specs/261.md`
- **Prior mathematical review:** `review.md`
- **Second kernel replay receipt:** [`replay2.json`](../lean/replay2.json)

---

## 1. Independent Kernel Replay Verification

Executed:
```sh
python3 -B /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE261/Solution.lean \
  --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE261/replay2.json
```

| Field | Verified Result |
| --- | --- |
| Status | **`PASS`** (exit code `0`, `replay_passed: true`) |
| Lean version | `4.36.0` |
| Compile / replay time | `6.74s` / `3.62s` |
| `source_sha256` | `6edcd23bf74dd39c9553fcc712106c2a7cbb6b910698b7ac72c52ff273e1417d` |
| `olean_sha256` | `b186d2cd0526821a911e7f8b11e67cbdc7b495e1ce1aae2ee87f3d36d9ce479c` |
| `sorry` / custom axioms | Zero `sorry`s, zero `axiom`/`unsafe`/`native_decide` declarations across lines 1–929 |
| Axioms of `FE261.fe261_disproof` | **`[propext, Classical.choice, Quot.sound]`** only |

---

## 2. Line-by-Line Statement Fidelity Audit

Because `FE261.fe261_disproof` proves a **negation** (`¬ FE261Statement`), every definition was audited for both exact spec alignment and polarity safety (ensuring `AdmissiblePrimitives` is not weakened to admit illegal primitives, and `Profile` / `IsSolution` are not strengthened to falsely exclude valid solutions).

| Construct | Location in `Solution.lean` | Audit against `specs/261.md` | Status |
| --- | --- | --- | --- |
| `Ω`, `I` | [L34–38](../lean/Solution.lean) | `Set.Icc (0 : ℝ) 1` with standard subspace metric and Borel $\sigma$-algebra (`Subtype.instMeasurableSpace` agrees with `borel`). | **Exact** |
| `signedIntegral`, `tvNorm` | [L42–48](../lean/Solution.lean), [L108–143](../lean/Solution.lean) | `tvNorm ν` is literally $\sup \{|\int f\,d\nu| : f \text{ Borel}, |f| \le 1\}$ via Hahn–Jordan integral `∫ f dν⁺ - ∫ f dν⁻`. `tvNorm_eq_totalVariation_real` proves `tvNorm ν = ν.totalVariation.real Set.univ` (no spurious $1/2$ factor; nonempty and bounded above, so `Real.sSup` is never junk-valued). | **Exact** |
| `SignedFamily`, `familyNorm`, `FamilyBall` | [L214–237](../lean/Solution.lean) | `familyNorm m = sSup (Set.range (tvNorm ∘ m))`. Crucially, `FamilyBall` requires `BddAbove (Set.range (tvNorm ∘ m)) ∧ familyNorm m ≤ 2`, preventing Lean's `Real.sSup` junk-value `0` on unbounded families and matching $\sup_{y\in I}\|m_y\|_{\mathrm{TV}} \le 2$ exactly. `bddAbove_sub_of_familyBall` ensures `familyNorm (m₁.1 - m₂.1)` is always a true supremum in $[0, 4]$. | **Exact** |
| `Profile`, `toFamilyBall` | [L243–267](../lean/Solution.lean) | Assigns each $y \in I$ a Borel probability measure `meas y` (`IsProbabilityMeasure`), continuous in `tvNorm` via standard $\varepsilon$-$\eta$ metric continuity (`tvCont`). `toFamilyBall` faithfully embeds every probability profile into `FamilyBall` (norm $\le 1 \le 2$). Notably, the nonexistence proof does not even rely on `m.tvCont`, so no solution profile could be falsely excluded by continuity. | **Exact** |
| `AdmissiblePrimitives` | [L270–284](../lean/Solution.lean) | Fixes `(μ0, M, U, ω, L)` independently of `δ`: `0 < M`, `0 ≤ U ≤ M` on all of `Ω × I × FamilyBall` (not merely probability profiles), common `Continuous` `Monotone` modulus `ω : ℝ → ℝ` with `ω 0 = 0`, uniform family-norm Lipschitz constant `L ≥ 0`, and no monotonicity in `m`. Using Mathlib's product metric `dist (x, y) (x', y') = max(|x - x'|, |y - y'|)` ($\ell_\infty$) makes `hU_mod` *stronger* than $\ell_2$ or $\ell_1$ (hence conservative for a disproof), and `counterexamplePrimitives` (`U = x`, `ω = id`, `L = 1`, `M = 1`, `μ⁰_y(dx) = 2(1-x)dx`) satisfies it under $\ell_\infty$, $\ell_2$, and $\ell_1$ alike. | **Exact** |
| `avgPayoff` | [L287–288](../lean/Solution.lean) | `∫ z, Φ (z, y) ∂(m.meas y)`. Because `Φ` is continuous on compact `Ω` and `m.meas y` is a probability measure, the integrand is always integrable (never junk-valued). | **Exact** |
| `IsSolution` | [L291–304](../lean/Solution.lean) | Checks all six clauses verbatim: (1) `Continuous Φ`; (2) `0 ≤ Φ p ≤ P.M`; (3) `∀ᵐ x ∂(P.μ0.meas y), 0 < δ - Φ (x, y) + avgPayoff m Φ y` (allows vanishing/negativity on $\mu^0_y$-null sets such as $\{1\}$); (4) `Integrable (fun x => δ / (δ - Φ (x, y) + avgPayoff m Φ y)) (P.μ0.meas y)` (measurable via `ℝ` division with `0⁻¹ = 0`, unaffected on $\mu^0_y$-null sets); (5) literal density equation `(m.meas y).real E = ∫ x in E, δ / (δ - Φ (x, y) + avgPayoff m Φ y) ∂(P.μ0.meas y)` for every Borel `E` (exact since `m.meas y` is finite, with no singular component); (6) pointwise Bellman equation `Φ (x, y) = P.U x y m.toFamilyBall + (1 / (2 * δ)) * ∫ z, (max (Φ (z, y) - Φ (x, y)) 0) ^ 2 ∂(m.meas y)`. Non-vacuously satisfiable (e.g., constant `U = 0`, `m = μ⁰`, `Φ = 0`, or the adversarial `μ⁰ = δ_0`, `U = x`, `m = δ_0`, `Φ = x` check). | **Exact** |
| `FE261Statement` | [L307–309](../lean/Solution.lean) | `∀ P : AdmissiblePrimitives, ∃ δ₀ > 0, ∀ 0 < δ < δ₀, ∃ m Φ, IsSolution P δ m Φ`. Quantifier order matches `specs/261.md` verbatim: `δ₀` may depend on fixed `P`, `(m, Φ)` may depend on `δ`, and no uniqueness or convergence as `δ → 0⁺` is required. | **Exact** |
| `counterexamplePrimitives`, `counterexample_no_solution`, `FE261.fe261_disproof` | [L737–754](../lean/Solution.lean), [L840–926](../lean/Solution.lean) | Explicitly constructs the fully admissible counterexample `M = 1`, `μ⁰_y(dx) = 2(1-x)dx` (proved probability measure & TV-continuous, with `1 ∈ supp(μ0Base)`), `U(x, y, m) = x`, proves no solution exists for any `δ ∈ (0, 1/4]` via `pointwise_density_bound` and the exact FTC rational certificate `I(1/4) = 19/24 < 1`, and derives `¬ FE261Statement` by instantiating `δ = min (δ₀ / 2) (1 / 4)`. Also includes the general condensation obstruction theorem ([L414–572](../lean/Solution.lean)) with explicit `μ⁰_y({η = 0}) = 0` guard against Lean's `0⁻¹ = 0` convention. | **Exact** |

---

## 3. Conclusion

No vacuous quantifiers, hidden assumptions, junk-value `sSup`/`0⁻¹` artifacts, or specification mismatches were found. The Lean statement faithfully formalizes `specs/261.md`, the second independent kernel replay passes cleanly with standard axioms only, and the disproof is complete and sound.

**Final Verdict: `ACCEPT`**
