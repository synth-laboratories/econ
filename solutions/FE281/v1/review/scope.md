# Independent Lean Fidelity & Scope Review — FE-281

**Verdict:** **`ACCEPT`**

[Solution.lean](../lean/Solution.lean) is a faithful, complete, self-contained Lean 4 disproof of 281.md with zero `sorry`, zero extra axioms, and exact alignment of every mathematical definition and quantifier.

---

## 1. Independent Kernel Replay & Axiom Verification

Executed a fresh second kernel replay via:

```sh
python3 -B /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
  /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE281/Solution.lean \
  --replay --receipt /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE281/replay2.json
```

- **Result:** `PASS` (`replay_passed: true`, exit code `0`, `compile=19.02s`, `replay=3.04s`, Lean `4.36.0`)
- **Receipt:** [replay2.json](../lean/replay2.json)
- **Hashes:**
  - `source_sha256`: `9cada5125549794ad29c61cf647d842dda0c6f289426708b290aa1b8f6cdcf81`
  - `olean_sha256`: `67fa1aede8f292113164555ee280349edac857ecfd7f3b05221125785dd0b7d2`
- **Axioms (kernel-printed):**
  - `FE281.fe281_disproof`: `[propext, Classical.choice, Quot.sound]`
  - `FE281.fe281_disproof_forall`: `[propext, Classical.choice, Quot.sound]`
  - `FE281.theorem2_fin2`: `[propext, Classical.choice, Quot.sound]`
- **Forbidden-token scan:** Zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, or `implemented_by` in [Solution.lean](../lean/Solution.lean).

---

## 2. Line-by-Line Statement Fidelity Audit against 281.md

| Spec object (281.md) | Lean definition ([Solution.lean](../lean/Solution.lean)) | Fidelity verdict & notes |
| --- | --- | --- |
| Finite state set $\Theta$, $\|\Theta\| \ge 2$ | `[Fintype Θ]`, `2 ≤ Fintype.card Θ` ([L2888](../lean/Solution.lean), [L2900](../lean/Solution.lean)) | **Exact.** Non-vacuous; proved for `Fin 2` and universally for every finite `Θ : Type*` with `2 ≤ Fintype.card Θ`. |
| Simplex $P$ with relative Euclidean topology | `simplexSet` / `Simplex` ([L53](../lean/Solution.lean), [L57](../lean/Solution.lean)) | **Exact.** Subtype `{ p : Θ → ℝ \| (∀ θ, 0 ≤ p θ) ∧ ∑ θ, p θ = 1 }`. On finite `Θ`, the product ($\ell_\infty$) topology on `Θ → ℝ` equals the Euclidean ($\ell_2$) topology, so the subspace topology on `Simplex Θ` is the relative Euclidean topology, with `BorelSpace (Simplex Θ)` synthesized from Mathlib. |
| Borel probability laws $R$ with weak topology and Borel σ-algebra | `ProbLaw`, `Law`, `instTopologicalSpaceLaw`, `instBorelSpaceLaw` ([L97](../lean/Solution.lean), [L155](../lean/Solution.lean), [L159](../lean/Solution.lean), [L489](../lean/Solution.lean)) | **Exact.** `instTopologicalSpaceLaw` takes `⨅ (f : C(Simplex Θ, ℝ)), induced (fun ρ => ∫ p, f p ∂ρ.1) inferInstance`, which in Mathlib's `TopologicalSpace` lattice is the coarsest topology making `ρ ↦ ∫ f dρ` continuous for all `f ∈ C(P, ℝ) = C_b(P, ℝ)` (since `P` is compact), verified by `continuous_iff_forall_continuous_integral_law`. `instBorelSpaceLaw` proves the Giry subspace σ-algebra on `Law Θ` equals `borel (Law Θ)` for `instTopologicalSpaceLaw` (no instance diamond), and `instSecondCountableTopologyLaw` / `instT2SpaceLaw` ([L372](../lean/Solution.lean), [L476](../lean/Solution.lean)) establish second-countability and Hausdorffness. |
| Closed topological support | `measureSupport` ([L112](../lean/Solution.lean)) | **Exact.** `{ x \| ∀ U, IsOpen U → x ∈ U → 0 < μ U }`, proved closed (`isClosed_measureSupport`) and of full measure (`measure_compl_measureSupport`) on second-countable spaces (`Simplex Θ` and `Law Θ`). |
| Point masses $T \subseteq R$ | `diracLaw`, `PointMasses` ([L103](../lean/Solution.lean), [L583](../lean/Solution.lean)) | **Exact.** `Set.range (diracLaw : Simplex Θ → Law Θ)`, proved closed (`isClosed_pointMasses`). |
| Mean belief $b(\pi)$ | `barycenter` ([L624](../lean/Solution.lean)) | **Exact.** Coordinatewise Bochner integral `θ ↦ ∫ p, p.1 θ ∂π.1`, proved in `Simplex Θ`, continuous (`continuous_barycenter`), and equal to the vector Bochner integral in `Θ → ℝ`. |
| First-round law $\alpha = b_\# \Lambda$ & mixture $\beta = \int \rho\,d\Lambda(\rho)$ | `firstRound`, `mixture` ([L741](../lean/Solution.lean), [L650](../lean/Solution.lean)) | **Exact.** `firstRound Λ = mapLaw Λ (continuous_barycenter Θ).measurable`; `mixture Λ = ⟨Λ.1.bind Subtype.val, _⟩`, proved to satisfy `(mixture Λ).1 A = ∫⁻ ρ, ρ.1 A ∂Λ.1` (`mixture_apply`) and `∫ f d(mixture Λ) = ∫ (∫ f dρ) dΛ` (`integral_mixture`). |
| Mean-preserving spread $\beta \succeq_{\mathrm{MPS}} \pi$ | `IsConvexOnSimplex`, `MPS` ([L760](../lean/Solution.lean), [L802](../lean/Solution.lean)) | **Exact.** `barycenter β = barycenter π ∧ ∀ f, Continuous f → IsConvexOnSimplex f → ∫ f ∂π.1 ≤ ∫ f ∂β.1`. Every continuous `f` on compact `Simplex Θ` is integrable (`integrable_continuous_simplex`), so Bochner integrals are never degenerate. |
| Direct costs $D : R \to [0, \infty]$ zero on $T$ | `Cost` ([L813](../lean/Solution.lean)) | **Exact.** Arbitrary `Law Θ → ℝ≥0∞` vanishing on `diracLaw p`; allows discontinuous and non-measurable costs with no hidden regularity hypothesis. |
| Two-round operator $\Psi$ | `Admissible`, `Psi` ([L832](../lean/Solution.lean), [L856](../lean/Solution.lean)) | **Exact.** Only `(measureSupport Λ.1 \ PointMasses Θ).Finite` is restricted; `MPS (mixture Λ) π` matches $\beta \succeq_{\mathrm{MPS}} \pi$; feasible set is always nonempty (`mapLaw π diracLaw` in `psi_mps_le`). See measurability check below. |
| Iterated limit $\Phi(D) = \lim_{n\to\infty}\Psi^n(D)$ | `Phi`, `tendsto_psi_iterate_phi` ([L885](../lean/Solution.lean), [L1132](../lean/Solution.lean)) | **Exact.** Defined as `⨅ n, (Psi^[n] D) π` and explicitly proven to be the pointwise limit in `ℝ≥0∞` because `n ↦ (Psi^[n] D) π` is antitone (`psi_iterate_antitone`). |
| Feasible-prior set $B(D)$ | `feasiblePriors` ([L893](../lean/Solution.lean)) | **Exact.** `{ q \| ∃ π, π ∉ PointMasses Θ ∧ D π < ⊤ ∧ barycenter π = q }`. |
| Relatively open cover $\mathcal{U}$ of $B(D)$ | `IsOpenCover` ([L897](../lean/Solution.lean)) | **Exact.** `(∀ u ∈ U, IsOpen u) ∧ s ⊆ ⋃₀ U` for `U : Set (Set (Simplex Θ))`. Equivalent to arbitrary indexed open families `(U_i)_{i ∈ ι}`, since both the union and `∃ u ∈ U, supp(π) ⊆ u` depend only on the image set `{U_i}`. |
| Cover-restricted cost $D_{\mathcal{U}}$ | `restrictCover` ([L901](../lean/Solution.lean)) | **Exact.** `if π ∈ PointMasses Θ ∨ ∃ u ∈ U, measureSupport π.1 ⊆ u then D π else ⊤`. |
| Incremental-learning cost $I(D)$ | `I` ([L908](../lean/Solution.lean)) | **Exact.** `⨆ U, ⨆ (_ : IsOpenCover (feasiblePriors D) U), Phi (restrictCover D U) π`. Cover family is always nonempty (`{Set.univ}`), and `I (I C)` forms `feasiblePriors (I C)` and its covers from `I C`. |
| Headline disproof | `FE281.fe281_disproof` ([L2900](../lean/Solution.lean)), `FE281.fe281_disproof_forall` ([L2888](../lean/Solution.lean)), `FE281.theorem2_any_finite` ([L2873](../lean/Solution.lean)) | **Exact.** `fe281_disproof` proves `¬ (∀ (Θ : Type) [Fintype Θ] (_ : 2 ≤ Fintype.card Θ) (C : Cost Θ) (π : Law Θ), I (I C) π = I C π)`; `theorem2_any_finite` and `fe281_disproof_forall` construct `C_counter θ₁` and two-point `π_counter θ₁ θ₂ hne` for every finite `Θ` with `|Θ| ≥ 2`, proving `I C π = 1 / 18` and `I (I C) π = ⊤`. |

---

## 3. Subtlety & Scope Checks

1. **Non-measurable costs in `∫⁻ ρ, D ρ ∂Λ.1`:** Because `Cost Θ` imposes no Borel measurability on `D`, one must verify that Mathlib's lower Lebesgue integral `lintegral` does not misbehave for arbitrary `D` (including `I C` inside `I (I C)`). For any admissible `Λ`, `T = PointMasses Θ` is closed, `F = measureSupport Λ.1 \ T` is finite (hence closed with measurable singletons), `Λ((T ∪ F)ᶜ) = 0`, and `D = 0` on `T`. Thus `g(ρ) := if ρ ∈ F then D ρ else 0` is measurable, satisfies `g ≤ D` everywhere and `g = D` on the measurable full-measure set `T ∪ F`, and `Λ({ρ}) > 0` for every `ρ ∈ F` (`pos_measure_singleton_of_mem_support_diff_pointMasses`). Consequently `∫⁻ ρ, D ρ ∂Λ.1 = ∑_{ρ ∈ F} Λ({ρ}) D(ρ)` unconditionally for every `D : Cost Θ`, even non-Borel ones.
2. **Metric choice in proof only:** The Lebesgue-number step in `I_C_counter_le` uses Mathlib's `Pi.pseudoMetricSpace` ($\ell_\infty$) metric on `Simplex Θ` (`dist_edgePoint_le`), giving `h < δ` directly instead of `2√2 h ≤ δ`. This is purely internal to the proof and valid because `Pi.pseudoMetricSpace` induces the same relative Euclidean topology on `Simplex Θ` used by `IsOpenCover`.
3. **Scope vs. manuscript (review.md):** [Solution.lean](../lean/Solution.lean) formalizes **Theorem 2** for every finite $|\Theta| \ge 2$ (plus the required parts of Lemma 1 / Theorem 1(1)–(2), Lemma 2, and Lemma 3), which completely settles the question in 281.md. The supplementary strengthenings in review.md (Theorem 1(3)–(4), Theorem 3 weak-LSC cost, and Theorem 4 finite-vs-finite on $|\Theta| \ge 3$) are not formalized in `Solution.lean` and are not needed for the disproof of 281.md.
