# Lean Fidelity & Scope Review — FE279

- **Spec:** `specs/279.md`
- **Lean file:** [`Solution.lean`](../lean/Solution.lean)
- **Prior review:** `review.md`
- **Second replay receipt:** [`replay2.json`](../lean/replay2.json)

## Verdict: **ACCEPT**

`FE279.fe279_proof` faithfully formalizes the exact full-domain question of `specs/279.md` with zero `sorry`, zero custom axioms, no hidden restrictions, no vacuous quantifiers, and no topology/measurable-space diamonds.

---

## 1. Independent Kernel Replay Verification

Command executed:
```sh
python3 -B /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE279/Solution.lean \
  --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE279/replay2.json
```

Result (`replay2.json`):
- **Status:** `PASS` (`replay_passed: true`, exit code `0`, Lean `4.36.0`)
- **Timings:** `compile_seconds: 8.62`, `replay_seconds: 11.22`
- **Hashes:**
  - `source_sha256`: `28e39f38760cc31a2a06ef35a4206a5d8872fb137805509ede68f98c946ad662`
  - `olean_sha256`: `ae49913f29059837b06fda59950da2869c8b0c57f5b1bbd026461339f985e612`
- **Axioms of `FE279.fe279_proof`:** `[propext, Classical.choice, Quot.sound]` only.
- **Integrity scan of `Solution.lean`:** Zero `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, or relaxed kernel options.

---

## 2. Line-by-Line Statement Fidelity Audit

| Spec concept (`specs/279.md`) | Lean definition (`Solution.lean`) | Audit result |
| --- | --- | --- |
| Finite state set $\Theta$ with $\|\Theta\| \ge 2$ | `∃ (Θ : Type) (_ : Fintype Θ), 2 ≤ Fintype.card Θ` (witnessed by `Fin 3`) | **Exact match.** |
| Probability simplex $P$ with relative Euclidean topology, all faces included | `Simplex Θ := { p : Θ → ℝ \| (∀ θ, 0 ≤ p θ) ∧ ∑ θ, p θ = 1 }`, `P Θ := Simplex Θ` | **Exact match.** `Θ → ℝ` has `Pi.topologicalSpace` (identical to Euclidean topology for finite `Θ`); `P Θ` carries the subtype topology and its Borel σ-algebra (`BorelSpace (P Θ)`). Uses `0 ≤ p θ`, so all boundary faces and vertices are included. |
| $R$ = Borel probability laws on $P$ with weak topology and its Borel σ-algebra | `R Θ := ProbLaw (P Θ)`, `instTopologicalSpaceR`, `instBorelSpaceR` | **Exact match (no Giry/Borel diamond).** `instTopologicalSpaceR` is induced by `μ ↦ (f ↦ ∫ q, f q ∂μ.1)` for `f : C(P Θ, ℝ)`; since `P Θ` is compact (`instCompactSpaceP`), `C(P Θ, ℝ) = C_b(P Θ, ℝ)`, so this is literally the weak topology. `instBorelSpaceR` proves equality between the inherited Giry σ-algebra on `R Θ` and `borel (R Θ)` from `instTopologicalSpaceR` (via countable rational-polynomial density `denseRange_evalPoly`, `isEmbedding_evalCountable`, `instSecondCountableTopologyR`, `instT2SpaceR`, and monotone continuous approximations `approxClosed`). Thus `ProbLaw (R Θ)` is the exact space of Borel probability laws on `(R Θ, weak topology)`. |
| Point masses $T \subseteq R$ | `diracLaw`, `T Θ := Set.range (diracLaw : P Θ → R Θ)` | **Exact match.** Exactly `{ δ_p \| p ∈ P Θ }`. |
| Mean belief $b(\pi)$ | `bary π : P Θ`, `(bary π).1 θ = ∫ q : P Θ, q.1 θ ∂π.1` | **Exact match.** Continuous (`continuous_bary`) and measurable (`measurable_bary`); integrands are continuous on compact `P Θ`. |
| Closed topological support $\mathrm{supp}(\Lambda)$ | `measSupport μ := { x \| ∀ U ∈ 𝓝 x, 0 < μ U }` | **Exact match.** Equivalent to `{ x \| ∀ open U ∋ x, 0 < μ U }` by monotonicity of outer measures and open-neighborhood bases; proved closed (`isClosed_measSupport`), minimal (`measSupport_subset_of_isClosed`), and of full measure on second-countable spaces (`measSupport_mem_ae`). |
| First-round law $\alpha$ = law of $b(\rho)$ under $\rho \sim \Lambda$ | `alpha Λ := mapLaw Λ bary` | **Exact match.** Although helper `mapLaw` does not take a `Measurable f` parameter, `bary` is proved measurable (`measurable_bary`), so `(alpha Λ).1 = Λ.1.map bary` is the genuine pushforward `b_# Λ`. |
| Terminal mixture $\beta = \int \rho\,d\Lambda(\rho)$ | `beta Λ := ⟨Λ.1.bind (fun ρ => ρ.1), ...⟩` | **Exact match.** `Subtype.val : R Θ → Measure (P Θ)` is measurable, so `(beta Λ).1 A = ∫⁻ ρ, ρ.1 A ∂Λ.1` for all Borel `A ⊆ P Θ` and `∫ f d(beta Λ) = ∫ (∫ f dρ) dΛ(ρ)` (`integral_beta_of_nonneg_bounded`). |
| Mean-preserving spread ($\beta$ MPS of $\pi$) | `MPS π β := bary β = bary π ∧ ∀ φ : (Θ → ℝ) → ℝ, ContinuousOn φ (Simplex Θ) → ConvexOn ℝ (Simplex Θ) φ → ∫ q, φ q.1 ∂π.1 ≤ ∫ q, φ q.1 ∂β.1` | **Exact match.** Quantifying over `φ : (Θ → ℝ) → ℝ` with `ContinuousOn` and `ConvexOn` on `Simplex Θ` is strictly equivalent to quantifying over continuous convex functions `P Θ → ℝ`, because both predicates depend only on values in `Simplex Θ` (any `ψ : P Θ → ℝ` extends by `0` outside `Simplex Θ`). Continuity on compact `P Θ` ensures Bochner integrability. Direction `MPS π (beta Λ)` matches `specs/279.md`. |
| Admissible two-round laws $\Lambda$ with $\mathrm{supp}(\Lambda) \setminus T$ finite | `Adm π := { Λ : ProbLaw (R Θ) \| (measSupport Λ.1 \ T Θ).Finite ∧ MPS π (beta Λ) }` | **Exact match.** Only `supp(Λ) \ T` is required finite; `supp(Λ) ∩ T` is unrestricted (may be infinite/continuous). |
| Operator $\Psi(D)(\pi) = \inf_{\Lambda \in \mathrm{Adm}(\pi)} [D(\alpha) + \int D(\rho)\,d\Lambda(\rho)]$ | `Psi D π := sInf ((fun Λ => D (alpha Λ) + ∫ ρ, D ρ ∂Λ.1) '' Adm π)` | **Exact match (checked for Lean pitfalls).** (1) *Bochner measurability:* `integrable_of_vanish_on_T` proves that any `D : R Θ → ℝ` vanishing on `T Θ` (even non-Borel) equals a finite linear combination of measurable singleton indicators `Λ.1`-a.e., hence is genuinely `Integrable` against `Λ.1` with integral `∑_{ρ ∈ supp(Λ) \ T} Λ({ρ}) D(ρ)`. (2) *`sInf` in `ℝ`:* `diracLaw_mem_Adm` ensures `Adm π` is nonempty and `∀ π, 0 ≤ C π` ensures lower-boundedness by `0`, so `sInf` is the true infimum in `[0, ∞)`. |
| Polish-signal experiment $\sigma$ | `Experiment.{u} Θ` with `S : Type u`, `[TopologicalSpace S]`, `[PolishSpace S]`, `[MeasurableSpace S]`, `[BorelSpace S]`, `σ : Θ → ProbLaw S` | **Exact match.** Captures every Polish signal space equipped with its Borel σ-algebra and a Borel probability distribution per state. |
| Bayesian posterior law $H(\sigma, p)$ | `marginalMeasure`, `IsBayesianPosterior`, `H e p` | **Exact match.** `IsBayesianPosterior e p q` characterizes `q : e.S → P Θ` via `Measurable q` and Bayes' rule `∫_{s ∈ B} (q s).1 θ dμ_p(s) = p.1 θ * σ_θ(B)` for all Borel `B` and `θ`. Existence (`canonPosterior` via normalized Radon–Nikodym densities w.r.t. `ν_F = ∑_{θ ∈ supp(p)} σ_θ`) and `μ_p`-a.e. uniqueness (`bayesianPosterior_ae_eq`) make `H e p` version-independent (`H_eq_map_of_isBayesianPosterior`). |
| Identical-support prior invariance | `PriorInvariant.{u} C := ∀ e p p', suppP p = suppP p' → C (H e p) = C (H e p')` | **Exact match.** On finite `Θ`, `suppP p = { θ \| 0 < p.1 θ }` is the exact support (`θ ∉ suppP p ↔ p.1 θ = 0`). Universe polymorphism in `u` covers `Type 0` (which already contains every Polish space up to homeomorphism, since every Polish space embeds in `[0,1]^ℕ : Type 0`) and every higher universe `Type u` with the same `u`-independent witness `(Fin 3, C_star)`. |
| Benchmark $M(\pi) = \int [1 - \min_{\theta : b(\pi)(\theta) > 0} q(\theta)/b(\pi)(\theta)]\,d\pi(q)$ | `hFun`, `M π := ∫ q : P Θ, hFun (bary π) q.1 ∂π.1` | **Exact match.** `suppP (bary π)` is proved nonempty (`suppP_nonempty`), denominators are strictly positive, and `hFun (bary π)` is continuous on compact `P Θ` (`integrable_hFun`). |
| Headline claim `FE279.fe279_proof` | `∃ (Θ : Type) (_ : Fintype Θ), 2 ≤ Fintype.card Θ ∧ ∃ C : R Θ → ℝ, (∀ π, 0 ≤ C π) ∧ (∀ π ∈ T Θ, C π = 0) ∧ (∃ π, 0 < C π) ∧ (∀ π, Psi C π = C π) ∧ PriorInvariant.{u} C ∧ ¬ ∃ lam : ℝ, 0 < lam ∧ ∀ π, C π = lam * M π` | **Exact match.** Codomain `ℝ` guarantees finiteness everywhere; full-domain quantifiers cover all faces of `P Θ`; no unrequested continuity/separability restrictions are hidden anywhere; non-proportionality to `λ M` is witnessed on `Fin 3` by `C_star` at `pi3` (`M = 1, C_star = 2`) and `pi2` (`M = 1, C_star = 1`). |

---

## 3. Scope Observations (Non-Blocking)

1. **Full coverage of `specs/279.md`:** `Solution.lean` completely resolves the exact existential question posed in `specs/279.md` (`FE279.fe279_proof`), and additionally formalizes the general face-scaled sufficiency theorems (`Psi_C_face`, `C_face_priorInvariant`) for arbitrary finite `Θ` and arbitrary nonnegative `lam : Finset Θ → ℝ`.
2. **Comparison with `review.md` / `research.md`:** As expected for a proof of the spec question, `Solution.lean` formalizes Theorem 1 (affirmative existence witness on `Fin 3` and general `C_face` sufficiency), and does not formalize the bonus necessity/classification theorem (Theorem 2 of `research.md`, characterizing all solutions as `C_λ` and analyzing weak LSC), which is not requested by `specs/279.md`.
3. **Minor style note (`mapLaw`):** `mapLaw` does not require `Measurable f` in its signature, though both call sites (`alpha` and `H`) supply provably measurable functions. This does not affect statement fidelity or soundness.
