import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
FE-261: Disproof of Existence in Heterogeneous Evolutionary Games at Small Discounts

This file formalizes the exact model from `specs/261.md` on `Ω = [0, 1]` and `I = [0, 1]`
and proves `FE261.fe261_disproof`, refuting the universal small-discount existence statement.

Specifically:
1. We faithfully define the total variation norm via the supremum of absolute integrals against
   Borel functions bounded in absolute value by `1`, the supremum family norm over types `I`,
   TV-continuous probability profiles, admissible primitives `(μ⁰, U, M)` with common continuous
   nondecreasing modulus `ω` (`ω 0 = 0`) and uniform family-norm Lipschitz constant `L` on
   signed-measure families of family norm at most `2`, and literal-density solutions `(m, Φ)`.
2. We prove the general Bose–Einstein condensation obstruction (`general_condensation_obstruction`):
   for any admissible primitives and any solution at discount `δ > 0`, if `x* ∈ supp(μ⁰_y)`
   maximizes `x ↦ U(x, y, m)` with `η(x) = U(x*, y, m) - U(x, y, m)` satisfying
   `K = ∫ η(x)⁻¹ ∂μ⁰_y < ∞`, then `δ > 1 / (2 * K)`.
3. We exhibit the admissible primitives `M = 1`, `μ⁰_y(dx) = 2(1 - x) dx`, and `U(x, y, m) = x`,
   certify `1 ≤ I(1/4) = 19/24 < 1`, and prove that no solution pair `(m, Φ)` exists for any
   `δ ∈ (0, 1/4]` (`counterexample_no_solution`), yielding `FE261.fe261_disproof`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace FE261

/-! ## 1. Model Specification -/

/-- The action space `Ω = [0, 1]`. -/
abbrev Ω : Type := Set.Icc (0 : ℝ) 1

/-- The type space `I = [0, 1]`. -/
abbrev I : Type := Set.Icc (0 : ℝ) 1

/-- Integral of a real-valued function against a finite signed Borel measure `ν` on `Ω`,
defined via its Jordan decomposition `ν = ν⁺ - ν⁻`. -/
noncomputable def signedIntegral (ν : SignedMeasure Ω) (f : Ω → ℝ) : ℝ :=
  (∫ x, f x ∂ν.toJordanDecomposition.posPart) - (∫ x, f x ∂ν.toJordanDecomposition.negPart)

/-- Total variation norm of a finite signed Borel measure on `Ω`:
the supremum of `|∫ f dν|` over Borel measurable `f : Ω → ℝ` with `|f x| ≤ 1`. -/
noncomputable def tvNorm (ν : SignedMeasure Ω) : ℝ :=
  sSup { r : ℝ | ∃ f : Ω → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧ r = |signedIntegral ν f| }

lemma signedIntegral_zero_measure (f : Ω → ℝ) : signedIntegral 0 f = 0 := by
  simp [signedIntegral, SignedMeasure.toJordanDecomposition_zero]

lemma signedIntegral_zero_fun (ν : SignedMeasure Ω) : signedIntegral ν (fun _ => 0) = 0 := by
  simp [signedIntegral]

lemma abs_integral_le_measureReal_of_le_one (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf_bound : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ| ≤ μ.real Set.univ := by
  by_cases hfi : Integrable f μ
  · calc |∫ x, f x ∂μ|
        ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x : Ω, (1 : ℝ) ∂μ :=
          integral_mono hfi.abs (integrable_const 1) hf_bound
      _ = μ.real Set.univ := by simp
  · rw [integral_undef hfi, abs_zero]
    exact ENNReal.toReal_nonneg

lemma abs_signedIntegral_le_totalVariation_real (ν : SignedMeasure Ω) {f : Ω → ℝ}
    (hf_bound : ∀ x, |f x| ≤ 1) :
    |signedIntegral ν f| ≤ ν.totalVariation.real Set.univ := by
  dsimp [signedIntegral]
  have hp : |∫ x, f x ∂ν.toJordanDecomposition.posPart| ≤
      ν.toJordanDecomposition.posPart.real Set.univ :=
    abs_integral_le_measureReal_of_le_one _ hf_bound
  have hn : |∫ x, f x ∂ν.toJordanDecomposition.negPart| ≤
      ν.toJordanDecomposition.negPart.real Set.univ :=
    abs_integral_le_measureReal_of_le_one _ hf_bound
  calc |(∫ x, f x ∂ν.toJordanDecomposition.posPart) -
          (∫ x, f x ∂ν.toJordanDecomposition.negPart)|
      ≤ |∫ x, f x ∂ν.toJordanDecomposition.posPart| +
          |∫ x, f x ∂ν.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ ν.toJordanDecomposition.posPart.real Set.univ +
          ν.toJordanDecomposition.negPart.real Set.univ := add_le_add hp hn
    _ = ν.totalVariation.real Set.univ := by
        rw [SignedMeasure.totalVariation, measureReal_add_apply]

lemma tvNorm_set_nonempty (ν : SignedMeasure Ω) :
    { r : ℝ | ∃ f : Ω → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧ r = |signedIntegral ν f| }.Nonempty :=
  ⟨0, fun _ => 0, measurable_const, fun _ => by norm_num, by simp [signedIntegral_zero_fun]⟩

lemma tvNorm_set_bddAbove (ν : SignedMeasure Ω) :
    BddAbove { r : ℝ | ∃ f : Ω → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧ r = |signedIntegral ν f| } := by
  refine ⟨ν.totalVariation.real Set.univ, ?_⟩
  rintro r ⟨f, _, hfb, rfl⟩
  exact abs_signedIntegral_le_totalVariation_real ν hfb

lemma tvNorm_le_totalVariation_real (ν : SignedMeasure Ω) :
    tvNorm ν ≤ ν.totalVariation.real Set.univ := by
  apply csSup_le (tvNorm_set_nonempty ν)
  rintro r ⟨f, _, hfb, rfl⟩
  exact abs_signedIntegral_le_totalVariation_real ν hfb

/-- The supremum total variation norm agrees identically with Mathlib's Hahn–Jordan
total variation measure evaluated on `Ω`. -/
theorem tvNorm_eq_totalVariation_real (ν : SignedMeasure Ω) :
    tvNorm ν = ν.totalVariation.real Set.univ := by
  classical
  refine le_antisymm (tvNorm_le_totalVariation_real ν) ?_
  obtain ⟨s, hs, hpos_s, hneg_sc⟩ := ν.toJordanDecomposition.mutuallySingular
  let f : Ω → ℝ := fun x => if x ∈ s then (-1 : ℝ) else 1
  have hfm : Measurable f := Measurable.ite hs measurable_const measurable_const
  have hfb : ∀ x, |f x| ≤ 1 := by
    intro x
    dsimp [f]
    split_ifs <;> norm_num
  have hpos_ae : ∀ᵐ x ∂ν.toJordanDecomposition.posPart, f x = 1 := by
    have hns : ∀ᵐ x ∂ν.toJordanDecomposition.posPart, x ∉ s := by
      rw [ae_iff]
      simpa using hpos_s
    filter_upwards [hns] with x hx
    simp [f, hx]
  have hneg_ae : ∀ᵐ x ∂ν.toJordanDecomposition.negPart, f x = -1 := by
    have hs' : ∀ᵐ x ∂ν.toJordanDecomposition.negPart, x ∈ s := by
      rw [ae_iff]
      simpa [Set.compl_def] using hneg_sc
    filter_upwards [hs'] with x hx
    simp [f, hx]
  have hint_pos : ∫ x, f x ∂ν.toJordanDecomposition.posPart =
      ν.toJordanDecomposition.posPart.real Set.univ := by
    rw [integral_congr_ae hpos_ae, integral_const]
    simp
  have hint_neg : ∫ x, f x ∂ν.toJordanDecomposition.negPart =
      -(ν.toJordanDecomposition.negPart.real Set.univ) := by
    rw [integral_congr_ae hneg_ae, integral_const]
    simp
  have hval : signedIntegral ν f = ν.totalVariation.real Set.univ := by
    rw [signedIntegral, hint_pos, hint_neg, SignedMeasure.totalVariation, measureReal_add_apply]
    ring
  have habs : |signedIntegral ν f| = ν.totalVariation.real Set.univ := by
    rw [hval, abs_of_nonneg measureReal_nonneg]
  exact habs ▸ le_csSup (tvNorm_set_bddAbove ν) ⟨f, hfm, hfb, rfl⟩

lemma tvNorm_nonneg (ν : SignedMeasure Ω) : 0 ≤ tvNorm ν := by
  refine le_csSup (tvNorm_set_bddAbove ν) ?_
  exact ⟨fun _ => 0, measurable_const, fun _ => by norm_num, by simp [signedIntegral_zero_fun]⟩

@[simp]
lemma tvNorm_zero : tvNorm 0 = 0 := by
  refine le_antisymm ?_ (tvNorm_nonneg 0)
  apply csSup_le (tvNorm_set_nonempty 0)
  rintro r ⟨f, _, _, rfl⟩
  simp [signedIntegral_zero_measure]

lemma toJordanDecomposition_of_measure (μ : Measure Ω) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition =
      ⟨μ, 0, Measure.MutuallySingular.zero_right⟩ := by
  apply SignedMeasure.toJordanDecomposition_eq
  simp [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_zero]

lemma tvNorm_toSignedMeasure_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] :
    tvNorm μ.toSignedMeasure ≤ 1 := by
  calc tvNorm μ.toSignedMeasure
      ≤ μ.toSignedMeasure.totalVariation.real Set.univ := tvNorm_le_totalVariation_real _
    _ = μ.real Set.univ := by
        rw [SignedMeasure.totalVariation, toJordanDecomposition_of_measure]
        simp
    _ = 1 := by simp [Measure.real]

lemma signedIntegral_sub (ν₁ ν₂ : SignedMeasure Ω) {f : Ω → ℝ}
    (hfm : Measurable f) (hfb : ∀ x, |f x| ≤ 1) :
    signedIntegral (ν₁ - ν₂) f = signedIntegral ν₁ f - signedIntegral ν₂ f := by
  set p := (ν₁ - ν₂).toJordanDecomposition.posPart
  set n := (ν₁ - ν₂).toJordanDecomposition.negPart
  set p₁ := ν₁.toJordanDecomposition.posPart
  set n₁ := ν₁.toJordanDecomposition.negPart
  set p₂ := ν₂.toJordanDecomposition.posPart
  set n₂ := ν₂.toJordanDecomposition.negPart
  have hmeas_eq : p + n₁ + p₂ = n + p₁ + n₂ := by
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff]
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    have h0 : p.toSignedMeasure - n.toSignedMeasure = ν₁ - ν₂ :=
      (ν₁ - ν₂).toSignedMeasure_toJordanDecomposition
    have h1 : p₁.toSignedMeasure - n₁.toSignedMeasure = ν₁ :=
      ν₁.toSignedMeasure_toJordanDecomposition
    have h2 : p₂.toSignedMeasure - n₂.toSignedMeasure = ν₂ :=
      ν₂.toSignedMeasure_toJordanDecomposition
    ext s hs
    have e0 := congrArg (fun (μ : SignedMeasure Ω) => μ s) h0
    have e1 := congrArg (fun (μ : SignedMeasure Ω) => μ s) h1
    have e2 := congrArg (fun (μ : SignedMeasure Ω) => μ s) h2
    simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply] at e0 e1 e2 ⊢
    linarith
  have hint : ∀ (μ : Measure Ω) [IsFiniteMeasure μ], Integrable f μ := fun μ _ =>
    Integrable.of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hfb x)
  have heq := congrArg (fun (μ : Measure Ω) => ∫ x, f x ∂μ) hmeas_eq
  rw [integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _),
    integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _)] at heq
  dsimp [signedIntegral]
  linarith

lemma tvNorm_sub_le (ν₁ ν₂ : SignedMeasure Ω) :
    tvNorm (ν₁ - ν₂) ≤ tvNorm ν₁ + tvNorm ν₂ := by
  apply csSup_le (tvNorm_set_nonempty (ν₁ - ν₂))
  rintro r ⟨f, hfm, hfb, rfl⟩
  rw [signedIntegral_sub ν₁ ν₂ hfm hfb]
  calc |signedIntegral ν₁ f - signedIntegral ν₂ f|
      ≤ |signedIntegral ν₁ f| + |signedIntegral ν₂ f| := abs_sub _ _
    _ ≤ tvNorm ν₁ + tvNorm ν₂ := by
        gcongr
        · exact le_csSup (tvNorm_set_bddAbove ν₁) ⟨f, hfm, hfb, rfl⟩
        · exact le_csSup (tvNorm_set_bddAbove ν₂) ⟨f, hfm, hfb, rfl⟩

/-- A family of finite signed Borel measures on `Ω` indexed by types `y ∈ I`. -/
abbrev SignedFamily : Type := I → SignedMeasure Ω

/-- The supremum total variation norm of a family of signed measures over types `I`. -/
noncomputable def familyNorm (m : SignedFamily) : ℝ :=
  sSup (Set.range fun y : I => tvNorm (m y))

/-- Families of finite signed Borel measures on `Ω` with family norm at most `2`. -/
abbrev FamilyBall : Type :=
  { m : SignedFamily // BddAbove (Set.range fun y : I => tvNorm (m y)) ∧ familyNorm m ≤ 2 }

lemma familyNorm_nonneg_of_bddAbove {m : SignedFamily}
    (hb : BddAbove (Set.range fun y : I => tvNorm (m y))) :
    0 ≤ familyNorm m := by
  let y₀ : I := ⟨0, by norm_num⟩
  exact (tvNorm_nonneg (m y₀)).trans (le_csSup hb ⟨y₀, rfl⟩)

lemma bddAbove_sub_of_familyBall (m₁ m₂ : FamilyBall) :
    BddAbove (Set.range fun y : I => tvNorm ((m₁.1 - m₂.1) y)) := by
  refine ⟨4, ?_⟩
  rintro r ⟨y, rfl⟩
  have h1 : tvNorm (m₁.1 y) ≤ 2 := (le_csSup m₁.2.1 ⟨y, rfl⟩).trans m₁.2.2
  have h2 : tvNorm (m₂.1 y) ≤ 2 := (le_csSup m₂.2.1 ⟨y, rfl⟩).trans m₂.2.2
  calc tvNorm (m₁.1 y - m₂.1 y)
      ≤ tvNorm (m₁.1 y) + tvNorm (m₂.1 y) := tvNorm_sub_le _ _
    _ ≤ 2 + 2 := add_le_add h1 h2
    _ = 4 := by norm_num

lemma familyNorm_sub_nonneg (m₁ m₂ : FamilyBall) :
    0 ≤ familyNorm (m₁.1 - m₂.1) :=
  familyNorm_nonneg_of_bddAbove (bddAbove_sub_of_familyBall m₁ m₂)

/-- A profile assigns each type `y ∈ I` a Borel probability measure `m_y` on `Ω`,
continuously with respect to the total variation norm. -/
structure Profile where
  meas : I → Measure Ω
  isProb : ∀ y : I, IsProbabilityMeasure (meas y)
  tvCont : ∀ (y₀ : I) (ε : ℝ), 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ y : I, dist y y₀ < η →
    haveI := isProb y
    haveI := isProb y₀
    tvNorm ((meas y).toSignedMeasure - (meas y₀).toSignedMeasure) < ε

attribute [instance] Profile.isProb

/-- Coerce a probability profile to a family of signed measures. -/
noncomputable def Profile.toSignedFamily (m : Profile) : SignedFamily :=
  fun y => (m.meas y).toSignedMeasure

/-- Every probability profile lies in the signed-measure ball of family norm at most `2`. -/
noncomputable def Profile.toFamilyBall (m : Profile) : FamilyBall :=
  ⟨m.toSignedFamily,
    ⟨1, by rintro r ⟨y, rfl⟩; exact tvNorm_toSignedMeasure_le_one (m.meas y)⟩,
    by
      have hne : (Set.range fun y : I => tvNorm (m.toSignedFamily y)).Nonempty :=
        ⟨tvNorm (m.toSignedFamily ⟨0, by norm_num⟩), ⟨⟨0, by norm_num⟩, rfl⟩⟩
      refine (csSup_le hne ?_).trans (by norm_num : (1 : ℝ) ≤ 2)
      rintro r ⟨y, rfl⟩
      exact tvNorm_toSignedMeasure_le_one (m.meas y)⟩

/-- Admissible primitives `(μ⁰, U, M)` of FE-261, fixed independently of `δ`. -/
structure AdmissiblePrimitives where
  μ0 : Profile
  M : ℝ
  hM : 0 < M
  U : Ω → I → FamilyBall → ℝ
  hU_bounds : ∀ (x : Ω) (y : I) (m : FamilyBall), 0 ≤ U x y m ∧ U x y m ≤ M
  ω : ℝ → ℝ
  hω_cont : Continuous ω
  hω_mono : Monotone ω
  hω_zero : ω 0 = 0
  hU_mod : ∀ (x x' : Ω) (y y' : I) (m : FamilyBall),
    |U x y m - U x' y' m| ≤ ω (dist (x, y) (x', y'))
  L : ℝ
  hL : 0 ≤ L
  hU_lip : ∀ (x : Ω) (y : I) (m₁ m₂ : FamilyBall),
    |U x y m₁ - U x y m₂| ≤ L * familyNorm (m₁.1 - m₂.1)

/-- Average value `A_y = ∫ Φ(z, y) m_y(dz)`. -/
noncomputable def avgPayoff (m : Profile) (Φ : Ω × I → ℝ) (y : I) : ℝ :=
  ∫ z, Φ (z, y) ∂(m.meas y)

/-- A literal-density solution `(m, Φ)` at discount `δ > 0` for primitives `P`. -/
structure IsSolution (P : AdmissiblePrimitives) (δ : ℝ) (m : Profile) (Φ : Ω × I → ℝ) : Prop where
  phi_cont : Continuous Φ
  phi_bounds : ∀ p : Ω × I, 0 ≤ Φ p ∧ Φ p ≤ P.M
  denom_pos_ae : ∀ y : I,
    ∀ᵐ x ∂(P.μ0.meas y), 0 < δ - Φ (x, y) + avgPayoff m Φ y
  density_integrable : ∀ y : I,
    Integrable (fun x => δ / (δ - Φ (x, y) + avgPayoff m Φ y)) (P.μ0.meas y)
  density_eq : ∀ (y : I) (E : Set Ω), MeasurableSet E →
    (m.meas y).real E =
      ∫ x in E, δ / (δ - Φ (x, y) + avgPayoff m Φ y) ∂(P.μ0.meas y)
  bellman : ∀ (x : Ω) (y : I),
    Φ (x, y) = P.U x y m.toFamilyBall +
      (1 / (2 * δ)) * ∫ z, (max (Φ (z, y) - Φ (x, y)) 0) ^ 2 ∂(m.meas y)

/-- The universal existence question of FE-261 (`specs/261.md`). -/
def FE261Statement : Prop :=
  ∀ P : AdmissiblePrimitives, ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ (m : Profile) (Φ : Ω × I → ℝ), IsSolution P δ m Φ

/-! ## 2. General Condensation Obstruction -/

section Condensation

variable {P : AdmissiblePrimitives} {δ : ℝ} {m : Profile} {Φ : Ω × I → ℝ}

/-- Step 1: The maximum of `Φ(·, y)` equals the maximum of `U(·, y, m)` and is attained at `x*`. -/
lemma phi_max_eq_umax (hδ : 0 < δ) (hsol : IsSolution P δ m Φ) (y : I) (xStar : Ω)
    (hmax : ∀ x : Ω, P.U x y m.toFamilyBall ≤ P.U xStar y m.toFamilyBall) :
    (∀ x : Ω, Φ (x, y) ≤ P.U xStar y m.toFamilyBall) ∧ Φ (xStar, y) = P.U xStar y m.toFamilyBall := by
  have hφ_cont : Continuous (fun x : Ω => Φ (x, y)) :=
    hsol.phi_cont.comp (Continuous.prodMk_left y)
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Ω))
    hφ_cont.continuousOn
  have h_upper : Φ (x₀, y) ≤ P.U xStar y m.toFamilyBall := by
    have hzero : ∀ z : Ω, (max (Φ (z, y) - Φ (x₀, y)) 0) ^ 2 = 0 := by
      intro z
      have hz : Φ (z, y) ≤ Φ (x₀, y) := hx₀_max (Set.mem_univ z)
      have hsub : Φ (z, y) - Φ (x₀, y) ≤ 0 := sub_nonpos.mpr hz
      simp [max_eq_right hsub]
    have hB := hsol.bellman x₀ y
    simp_rw [hzero] at hB
    simp only [integral_zero, mul_zero, add_zero] at hB
    rw [hB]
    exact hmax x₀
  have h_all : ∀ x : Ω, Φ (x, y) ≤ P.U xStar y m.toFamilyBall :=
    fun x => (hx₀_max (Set.mem_univ x)).trans h_upper
  have h_lower : P.U xStar y m.toFamilyBall ≤ Φ (xStar, y) := by
    have hB := hsol.bellman xStar y
    have hint_nonneg : 0 ≤ ∫ z, (max (Φ (z, y) - Φ (xStar, y)) 0) ^ 2 ∂(m.meas y) :=
      integral_nonneg (fun z => sq_nonneg _)
    have hcoef : 0 ≤ 1 / (2 * δ) := by positivity
    linarith [mul_nonneg hcoef hint_nonneg]
  exact ⟨h_all, le_antisymm (h_all xStar) h_lower⟩

/-- Step 2: If `x*` lies in the topological support of `μ⁰_y`, then `δ - Φ(x*, y) + A_y ≥ 0`. -/
lemma denom_at_maximizer_nonneg (hsol : IsSolution P δ m Φ) (y : I) (xStar : Ω)
    (hsupp : ∀ U : Set Ω, IsOpen U → xStar ∈ U → 0 < P.μ0.meas y U) :
    0 ≤ δ - Φ (xStar, y) + avgPayoff m Φ y := by
  by_contra hlt
  push Not at hlt
  set D : Ω → ℝ := fun x => δ - Φ (x, y) + avgPayoff m Φ y
  have hD_cont : Continuous D :=
    (continuous_const.sub (hsol.phi_cont.comp (Continuous.prodMk_left y))).add continuous_const
  set V : Set Ω := { x : Ω | D x < 0 }
  have hV_open : IsOpen V := isOpen_lt hD_cont continuous_const
  have hxStar_V : xStar ∈ V := hlt
  have hV_pos : 0 < P.μ0.meas y V := hsupp V hV_open hxStar_V
  have hsub : V ⊆ { x : Ω | ¬ (0 < D x) } := fun x hx => not_lt.mpr (le_of_lt hx)
  have hzero : P.μ0.meas y { x : Ω | ¬ (0 < D x) } = 0 := ae_iff.mp (hsol.denom_pos_ae y)
  have hle : P.μ0.meas y V ≤ 0 := hzero ▸ measure_mono hsub
  exact (not_le_of_gt hV_pos) hle

/-- Step 3: Pointwise quadratic lower bound on `Δ(x) = u(x*) - Φ(x, y)` and upper bound on
the stationary density `δ / (δ - Φ(x, y) + A_y)`. -/
lemma pointwise_density_bound (hδ : 0 < δ) (hsol : IsSolution P δ m Φ) (y : I) (xStar : Ω)
    (hmax : ∀ x : Ω, P.U x y m.toFamilyBall ≤ P.U xStar y m.toFamilyBall)
    (hsupp : ∀ U : Set Ω, IsOpen U → xStar ∈ U → 0 < P.μ0.meas y U)
    (x : Ω) (hη : 0 < P.U xStar y m.toFamilyBall - P.U x y m.toFamilyBall) :
    0 < δ - Φ (x, y) + avgPayoff m Φ y ∧
      δ / (δ - Φ (x, y) + avgPayoff m Φ y) ≤
        (δ + Real.sqrt (δ ^ 2 + 2 * δ * (P.U xStar y m.toFamilyBall - P.U x y m.toFamilyBall))) /
          (2 * (P.U xStar y m.toFamilyBall - P.U x y m.toFamilyBall)) := by
  obtain ⟨hφ_le, hφ_star⟩ := phi_max_eq_umax hδ hsol y xStar hmax
  have hD_star : 0 ≤ δ - Φ (xStar, y) + avgPayoff m Φ y :=
    denom_at_maximizer_nonneg hsol y xStar hsupp
  set ubar : ℝ := P.U xStar y m.toFamilyBall
  set η : ℝ := ubar - P.U x y m.toFamilyBall
  set Δ : ℝ := ubar - Φ (x, y)
  have hΔ_nonneg : 0 ≤ Δ := sub_nonneg.mpr (hφ_le x)
  have h_integrand_le : ∀ z : Ω, (max (Φ (z, y) - Φ (x, y)) 0) ^ 2 ≤ Δ ^ 2 := by
    intro z
    have hz : Φ (z, y) - Φ (x, y) ≤ Δ := by
      dsimp [Δ]; linarith [hφ_le z]
    have hmax_le : max (Φ (z, y) - Φ (x, y)) 0 ≤ Δ := max_le hz hΔ_nonneg
    have hmax_nonneg : 0 ≤ max (Φ (z, y) - Φ (x, y)) 0 := le_max_right _ _
    nlinarith
  have hφ_cont : Continuous (fun z : Ω => Φ (z, y)) :=
    hsol.phi_cont.comp (Continuous.prodMk_left y)
  have h_int_left : Integrable (fun z : Ω => (max (Φ (z, y) - Φ (x, y)) 0) ^ 2) (m.meas y) :=
    (((hφ_cont.sub continuous_const).max continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_int_le : ∫ z, (max (Φ (z, y) - Φ (x, y)) 0) ^ 2 ∂(m.meas y) ≤ Δ ^ 2 := by
    calc ∫ z, (max (Φ (z, y) - Φ (x, y)) 0) ^ 2 ∂(m.meas y)
        ≤ ∫ _z : Ω, Δ ^ 2 ∂(m.meas y) :=
          integral_mono h_int_left (integrable_const _) h_integrand_le
      _ = Δ ^ 2 := by simp [Measure.real]
  have hη_le : η ≤ Δ + Δ ^ 2 / (2 * δ) := by
    have hB := hsol.bellman x y
    have h1 : (1 / (2 * δ)) * ∫ z, (max (Φ (z, y) - Φ (x, y)) 0) ^ 2 ∂(m.meas y) ≤
        Δ ^ 2 / (2 * δ) := by
      have hcoef : 0 ≤ 1 / (2 * δ) := by positivity
      calc (1 / (2 * δ)) * ∫ z, (max (Φ (z, y) - Φ (x, y)) 0) ^ 2 ∂(m.meas y)
          ≤ (1 / (2 * δ)) * Δ ^ 2 := mul_le_mul_of_nonneg_left h_int_le hcoef
        _ = Δ ^ 2 / (2 * δ) := by ring
    dsimp [η, Δ]
    linarith
  have hsq : δ ^ 2 + 2 * δ * η ≤ (Δ + δ) ^ 2 := by
    have hmul : 2 * δ * η ≤ 2 * δ * (Δ + Δ ^ 2 / (2 * δ)) :=
      mul_le_mul_of_nonneg_left hη_le (by positivity)
    have hsimp : 2 * δ * (Δ + Δ ^ 2 / (2 * δ)) = 2 * δ * Δ + Δ ^ 2 := by
      field_simp
    nlinarith
  set R : ℝ := Real.sqrt (δ ^ 2 + 2 * δ * η)
  have hR_le : R ≤ Δ + δ := by
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith)] at hsqrt
  have hR_gt : δ < R := by
    have h1 : δ ^ 2 < δ ^ 2 + 2 * δ * η := by nlinarith
    have h2 : Real.sqrt (δ ^ 2) < R := Real.sqrt_lt_sqrt (sq_nonneg δ) h1
    rwa [Real.sqrt_sq (le_of_lt hδ)] at h2
  have hR_sub_pos : 0 < R - δ := sub_pos.mpr hR_gt
  have hΔ_ge : R - δ ≤ Δ := by linarith
  have hD_ge_Δ : Δ ≤ δ - Φ (x, y) + avgPayoff m Φ y := by
    dsimp [Δ, ubar] at hD_star ⊢
    rw [hφ_star] at hD_star
    linarith
  have hD_pos : 0 < δ - Φ (x, y) + avgPayoff m Φ y := lt_of_lt_of_le hR_sub_pos (hΔ_ge.trans hD_ge_Δ)
  have hR_sq : R ^ 2 = δ ^ 2 + 2 * δ * η := Real.sq_sqrt (by positivity)
  have hprod : (R - δ) * (δ + R) = 2 * δ * η := by nlinarith
  refine ⟨hD_pos, ?_⟩
  rw [div_le_div_iff₀ hD_pos (by positivity)]
  have h1 : δ * (2 * η) = (R - δ) * (δ + R) := by linarith
  have h2 : (R - δ) * (δ + R) ≤ (δ - Φ (x, y) + avgPayoff m Φ y) * (δ + R) :=
    mul_le_mul_of_nonneg_right (hΔ_ge.trans hD_ge_Δ) (by linarith)
  linarith

/-- Step 4 (Theorem 2 of `research.md`): General condensation obstruction.
If `x* ∈ supp(μ⁰_y)` maximizes `x ↦ U(x, y, m)` and `η(x) = U(x*, y, m) - U(x, y, m)` has
`μ⁰_y({η = 0}) = 0` and finite `K = ∫ η(x)⁻¹ ∂μ⁰_y`, then any solution at discount `δ > 0`
must satisfy `δ > 1 / (2 * K)`. -/
theorem general_condensation_obstruction (hδ : 0 < δ) (hsol : IsSolution P δ m Φ) (y : I)
    (xStar : Ω)
    (hmax : ∀ x : Ω, P.U x y m.toFamilyBall ≤ P.U xStar y m.toFamilyBall)
    (hsupp : ∀ U : Set Ω, IsOpen U → xStar ∈ U → 0 < P.μ0.meas y U)
    (hzero : P.μ0.meas y { x : Ω | P.U xStar y m.toFamilyBall - P.U x y m.toFamilyBall = 0 } = 0)
    (hK_int : Integrable (fun x : Ω => (P.U xStar y m.toFamilyBall - P.U x y m.toFamilyBall)⁻¹)
      (P.μ0.meas y)) :
    let K := ∫ x : Ω, (P.U xStar y m.toFamilyBall - P.U x y m.toFamilyBall)⁻¹ ∂(P.μ0.meas y)
    0 < K ∧ 1 / (2 * K) < δ := by
  set μ := P.μ0.meas y
  set η : Ω → ℝ := fun x => P.U xStar y m.toFamilyBall - P.U x y m.toFamilyBall
  set K : ℝ := ∫ x : Ω, (η x)⁻¹ ∂μ
  have hη_nonneg : ∀ x : Ω, 0 ≤ η x := fun x => sub_nonneg.mpr (hmax x)
  have hη_pos_ae : ∀ᵐ x ∂μ, 0 < η x := by
    have hne : ∀ᵐ x ∂μ, η x ≠ 0 := ae_iff.mpr (by simpa [η] using hzero)
    filter_upwards [hne] with x hx
    exact lt_of_le_of_ne (hη_nonneg x) (Ne.symm hx)
  have hK_pos : 0 < K := by
    have h_pos_ae : ∀ᵐ x ∂μ, 0 < (η x)⁻¹ := hη_pos_ae.mono fun x hx => inv_pos.mpr hx
    have h_supp_pos : 0 < μ (Function.support fun x => (η x)⁻¹) := by
      have hsub : { x : Ω | 0 < (η x)⁻¹ } ⊆ Function.support (fun x => (η x)⁻¹) :=
        fun x hx => ne_of_gt hx
      have hcompl : μ { x : Ω | ¬ (0 < (η x)⁻¹) } = 0 := ae_iff.mp h_pos_ae
      have h1 : μ { x : Ω | 0 < (η x)⁻¹ } = 1 := by
        have hunion := measure_add_measure_compl (μ := μ)
          (s := { x : Ω | 0 < (η x)⁻¹ })
        have hlt_eq : ({ x : Ω | 0 < (η x)⁻¹ } : Set Ω)ᶜ = { x : Ω | ¬ (0 < (η x)⁻¹) } := rfl
        have hmeas_η : Measurable η := by
          have hU_cont : Continuous (fun x : Ω => P.U x y m.toFamilyBall) := by
            rw [Metric.continuous_iff]
            intro x₀ ε hε
            have hω0 : ContinuousAt P.ω 0 := P.hω_cont.continuousAt
            rw [Metric.continuousAt_iff] at hω0
            obtain ⟨r, hr, hωr⟩ := hω0 ε hε
            refine ⟨r, hr, fun x hx => ?_⟩
            have hdist : dist (x, y) (x₀, y) = dist x x₀ := by simp [Prod.dist_eq]
            have hle := P.hU_mod x x₀ y y m.toFamilyBall
            rw [hdist] at hle
            have hlt : P.ω (dist x x₀) < ε := by
              have h1 := hωr (by
                rw [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg (x := x) (y := x₀))]
                exact hx)
              rw [P.hω_zero, Real.dist_eq, sub_zero] at h1
              exact (le_abs_self _).trans_lt h1
            exact lt_of_le_of_lt hle hlt
          exact (continuous_const.sub hU_cont).measurable
        have hmset : MeasurableSet { x : Ω | 0 < (η x)⁻¹ } :=
          measurableSet_lt measurable_const hmeas_η.inv
        have hsum := hunion hmset
        rw [hlt_eq, hcompl, add_zero, measure_univ] at hsum
        exact hsum
      calc (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = μ { x : Ω | 0 < (η x)⁻¹ } := h1.symm
        _ ≤ μ (Function.support fun x => (η x)⁻¹) := measure_mono hsub
    exact (integral_pos_iff_support_of_nonneg_ae (h_pos_ae.mono fun _ h => le_of_lt h) hK_int).2
      h_supp_pos
  -- Pointwise strict bound using AM-GM:
  -- `(δ + √(δ² + 2δη)) / (2η) < δ / η + √(δ / 2) * (1 / (2√K * η) + √K / 2)`
  set g : Ω → ℝ := fun x => δ / (δ - Φ (x, y) + avgPayoff m Φ y)
  set H : Ω → ℝ := fun x =>
    δ * (η x)⁻¹ + Real.sqrt (δ / 2) * ((η x)⁻¹ / (2 * Real.sqrt K) + Real.sqrt K / 2)
  have hH_int : Integrable H μ := by
    have h1 : Integrable (fun x => δ * (η x)⁻¹) μ := hK_int.const_mul δ
    have h2 : Integrable (fun x => (η x)⁻¹ / (2 * Real.sqrt K)) μ := hK_int.div_const _
    have h3 : Integrable (fun _ : Ω => Real.sqrt K / 2) μ := integrable_const _
    exact h1.add ((h2.add h3).const_mul _)
  have hlt_ae : ∀ᵐ x ∂μ, g x < H x := by
    filter_upwards [hη_pos_ae] with x hx
    have hbd := (pointwise_density_bound hδ hsol y xStar hmax hsupp x hx).2
    have hR_lt : Real.sqrt (δ ^ 2 + 2 * δ * η x) < δ + Real.sqrt (2 * δ * η x) := by
      have hpos : 0 < Real.sqrt (2 * δ * η x) := Real.sqrt_pos.mpr (by positivity)
      have hsq_lt : δ ^ 2 + 2 * δ * η x < (δ + Real.sqrt (2 * δ * η x)) ^ 2 := by
        have h2 : (Real.sqrt (2 * δ * η x)) ^ 2 = 2 * δ * η x := Real.sq_sqrt (by positivity)
        nlinarith
      have h3 := Real.sqrt_lt_sqrt (by positivity) hsq_lt
      rwa [Real.sqrt_sq (by positivity)] at h3
    have hstep1 : (δ + Real.sqrt (δ ^ 2 + 2 * δ * η x)) / (2 * η x) <
        δ * (η x)⁻¹ + Real.sqrt (δ / 2) * Real.sqrt (η x)⁻¹ := by
      have hdiv : (δ + Real.sqrt (δ ^ 2 + 2 * δ * η x)) / (2 * η x) <
          (δ + (δ + Real.sqrt (2 * δ * η x))) / (2 * η x) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      have hEq : (δ + (δ + Real.sqrt (2 * δ * η x))) / (2 * η x) =
          δ * (η x)⁻¹ + Real.sqrt (δ / 2) * Real.sqrt (η x)⁻¹ := by
        have hsqrt_prod : Real.sqrt (2 * δ * η x) / (2 * η x) =
            Real.sqrt (δ / 2) * Real.sqrt (η x)⁻¹ := by
          have hL : 0 ≤ Real.sqrt (2 * δ * η x) / (2 * η x) := by positivity
          have hR : 0 ≤ Real.sqrt (δ / 2) * Real.sqrt (η x)⁻¹ := by positivity
          have hsq : (Real.sqrt (2 * δ * η x) / (2 * η x)) ^ 2 =
              (Real.sqrt (δ / 2) * Real.sqrt (η x)⁻¹) ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp
          nlinarith [sq_eq_sq₀ hL hR |>.mp hsq]
        calc (δ + (δ + Real.sqrt (2 * δ * η x))) / (2 * η x)
            = (2 * δ) / (2 * η x) + Real.sqrt (2 * δ * η x) / (2 * η x) := by ring
          _ = δ * (η x)⁻¹ + Real.sqrt (δ / 2) * Real.sqrt (η x)⁻¹ := by
              rw [hsqrt_prod]; field_simp
      linarith
    have hAMGM : Real.sqrt (η x)⁻¹ ≤ (η x)⁻¹ / (2 * Real.sqrt K) + Real.sqrt K / 2 := by
      have hc : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
      have hsq : (Real.sqrt (η x)⁻¹ - Real.sqrt K) ^ 2 ≥ 0 := sq_nonneg _
      have h1 : (Real.sqrt (η x)⁻¹) ^ 2 = (η x)⁻¹ := Real.sq_sqrt (by positivity)
      have h2 : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt (le_of_lt hK_pos)
      have hmul : 2 * Real.sqrt K * Real.sqrt (η x)⁻¹ ≤ (η x)⁻¹ + K := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * Real.sqrt K)
      have hL : 2 * Real.sqrt K * Real.sqrt (η x)⁻¹ / (2 * Real.sqrt K) = Real.sqrt (η x)⁻¹ := by
        field_simp
      have hR : ((η x)⁻¹ + K) / (2 * Real.sqrt K) =
          (η x)⁻¹ / (2 * Real.sqrt K) + Real.sqrt K / 2 := by
        have hKeq : K / (2 * Real.sqrt K) = Real.sqrt K / 2 := by
          field_simp
          linarith
        rw [add_div, hKeq]
      linarith
    have hstep2 : δ * (η x)⁻¹ + Real.sqrt (δ / 2) * Real.sqrt (η x)⁻¹ ≤ H x := by
      dsimp [H]
      gcongr
    exact lt_of_le_of_lt hbd (lt_of_lt_of_le hstep1 hstep2)
  -- Integrate `g < H` strictly over `μ`
  have hg_int : Integrable g μ := hsol.density_integrable y
  have hg_eq_one : ∫ x, g x ∂μ = 1 := by
    have hde := hsol.density_eq y Set.univ MeasurableSet.univ
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, Measure.restrict_univ] at hde
    exact hde.symm
  have hdiff_pos : 0 < ∫ x, (H x - g x) ∂μ := by
    have hpos_ae : ∀ᵐ x ∂μ, 0 < H x - g x := hlt_ae.mono fun x hx => sub_pos.mpr hx
    have hsupp_pos : 0 < μ (Function.support fun x => H x - g x) := by
      have hsub : { x : Ω | 0 < H x - g x } ⊆ Function.support (fun x => H x - g x) :=
        fun x hx => ne_of_gt hx
      have hcompl : μ { x : Ω | ¬ (0 < H x - g x) } = 0 := ae_iff.mp hpos_ae
      have h1 : (1 : ℝ≥0∞) ≤ μ (Function.support fun x => H x - g x) := by
        have htot : μ Set.univ ≤ μ (Function.support fun x => H x - g x) +
            μ { x : Ω | ¬ (0 < H x - g x) } := by
          calc μ Set.univ
              ≤ μ ({ x : Ω | 0 < H x - g x } ∪ { x : Ω | ¬ (0 < H x - g x) }) :=
                measure_mono (fun x _ => by
                  by_cases hx : 0 < H x - g x
                  · exact Or.inl hx
                  · exact Or.inr hx)
            _ ≤ μ { x : Ω | 0 < H x - g x } + μ { x : Ω | ¬ (0 < H x - g x) } :=
                measure_union_le _ _
            _ ≤ μ (Function.support fun x => H x - g x) + μ { x : Ω | ¬ (0 < H x - g x) } := by
                gcongr
        rw [measure_univ, hcompl, add_zero] at htot
        exact htot
      exact lt_of_lt_of_le zero_lt_one h1
    exact (integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h => le_of_lt h)
      (hH_int.sub hg_int)).2 hsupp_pos
  have hH_val : ∫ x, H x ∂μ = δ * K + Real.sqrt (δ * K / 2) := by
    have h1 : ∫ x, δ * (η x)⁻¹ ∂μ = δ * K := integral_const_mul δ _
    have h2 : ∫ x, ((η x)⁻¹ / (2 * Real.sqrt K) + Real.sqrt K / 2) ∂μ = Real.sqrt K := by
      have hdiv_eq : ∫ x, (η x)⁻¹ / (2 * Real.sqrt K) ∂μ = K / (2 * Real.sqrt K) :=
        integral_div _ _
      rw [integral_add (hK_int.div_const _) (integrable_const _), hdiv_eq, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      have hc : Real.sqrt K ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hK_pos)
      have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt (le_of_lt hK_pos)
      field_simp
      linarith
    have h2_int : Integrable (fun x : Ω =>
        Real.sqrt (δ / 2) * ((η x)⁻¹ / (2 * Real.sqrt K) + Real.sqrt K / 2)) μ :=
      ((hK_int.div_const _).add (integrable_const _)).const_mul _
    have h3 : ∫ x, H x ∂μ = δ * K + Real.sqrt (δ / 2) * Real.sqrt K := by
      change ∫ x, (δ * (η x)⁻¹ +
        Real.sqrt (δ / 2) * ((η x)⁻¹ / (2 * Real.sqrt K) + Real.sqrt K / 2)) ∂μ = _
      rw [integral_add (hK_int.const_mul δ) h2_int, h1, integral_const_mul, h2]
    rw [h3, ← Real.sqrt_mul (by positivity : 0 ≤ δ / 2)]
    congr 2
    ring
  have h_one_lt : 1 < δ * K + Real.sqrt (δ * K / 2) := by
    rw [integral_sub hH_int hg_int, hH_val, hg_eq_one] at hdiff_pos
    linarith
  refine ⟨hK_pos, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  by_contra hle
  push Not at hle
  have hs : δ * K ≤ 1 / 2 := by linarith
  have hsqrt_le : Real.sqrt (δ * K / 2) ≤ 1 / 2 := by
    have h1 : δ * K / 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h2
  linarith

end Condensation

/-! ## 3. Primary Counterexample (`μ⁰_y(dx) = 2(1 - x) dx`, `U(x, y, m) = x`, `M = 1`) -/

/-- Lebesgue measure restricted to the subtype `Ω = [0, 1]`. -/
noncomputable def lebΩ : Measure Ω :=
  Measure.comap ((↑) : Ω → ℝ) (volume : Measure ℝ)

lemma lebΩ_apply (s : Set Ω) : lebΩ s = volume (((↑) : Ω → ℝ) '' s) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply volume s

instance isProbabilityMeasure_lebΩ : IsProbabilityMeasure lebΩ where
  measure_univ := by
    rw [lebΩ_apply, Subtype.coe_image_univ, Real.volume_Icc]
    norm_num

lemma integral_lebΩ_coe (g : ℝ → ℝ) :
    ∫ x : Ω, g (x : ℝ) ∂lebΩ = ∫ x in (0 : ℝ)..1, g x := by
  rw [lebΩ, integral_subtype_comap measurableSet_Icc g,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

lemma lebΩ_singleton_one : lebΩ {⟨1, by norm_num⟩} = 0 := by
  rw [lebΩ_apply, Set.image_singleton, Real.volume_singleton]

/-- The density `2(1 - x)` as an `ℝ≥0∞`-valued function on `Ω`. -/
noncomputable def μ0Density (x : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (1 - (x : ℝ)))

lemma measurable_μ0Density : Measurable μ0Density :=
  ((continuous_const.mul (continuous_const.sub continuous_subtype_val)).measurable).ennreal_ofReal

lemma μ0Density_lt_top (x : Ω) : μ0Density x < ∞ := ENNReal.ofReal_lt_top

lemma μ0Density_toReal (x : Ω) : (μ0Density x).toReal = 2 * (1 - (x : ℝ)) :=
  ENNReal.toReal_ofReal (by linarith [x.2.2])

/-- The initial measure `μ⁰_y(dx) = 2(1 - x) dx` on `Ω = [0, 1]`. -/
noncomputable def μ0Base : Measure Ω :=
  lebΩ.withDensity μ0Density

instance isProbabilityMeasure_μ0Base : IsProbabilityMeasure μ0Base where
  measure_univ := by
    rw [μ0Base, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun x : Ω => 2 * (1 - (x : ℝ))) lebΩ :=
      (continuous_const.mul (continuous_const.sub continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnonneg : ∀ᵐ (x : Ω) ∂lebΩ, 0 ≤ 2 * (1 - (x : ℝ)) :=
      Eventually.of_forall fun (x : Ω) => by linarith [x.2.2]
    dsimp only [μ0Density]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    have hval : ∫ x : Ω, 2 * (1 - (x : ℝ)) ∂lebΩ = 1 := by
      rw [integral_lebΩ_coe (fun t => 2 * (1 - t))]
      have h1 : ∫ t in (0 : ℝ)..1, 2 * (1 - t) = 2 * ∫ t in (0 : ℝ)..1, (1 - t) :=
        intervalIntegral.integral_const_mul 2 _
      have hint_t : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
        continuous_id.intervalIntegrable 0 1
      have h_int_t : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          intro t _
          convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_t]
        norm_num
      rw [h1, intervalIntegral.integral_sub intervalIntegrable_const hint_t, h_int_t]
      simp
      norm_num
    rw [hval, ENNReal.ofReal_one]

/-- The constant initial profile `μ⁰_y = μ0Base` is trivially TV-continuous. -/
noncomputable def counterexampleμ0 : Profile where
  meas := fun _ => μ0Base
  isProb := fun _ => isProbabilityMeasure_μ0Base
  tvCont := fun _ ε hε => ⟨1, zero_lt_one, fun _ _ => by simpa using hε⟩

/-- The primary counterexample primitives: `μ⁰_y(dx) = 2(1 - x) dx`, `U(x, y, m) = x`, `M = 1`. -/
noncomputable def counterexamplePrimitives : AdmissiblePrimitives where
  μ0 := counterexampleμ0
  M := 1
  hM := zero_lt_one
  U := fun x _ _ => (x : ℝ)
  hU_bounds := fun x _ _ => ⟨x.2.1, x.2.2⟩
  ω := id
  hω_cont := continuous_id
  hω_mono := monotone_id
  hω_zero := rfl
  hU_mod := fun x x' y y' _ => by
    change |(x : ℝ) - (x' : ℝ)| ≤ dist (x, y) (x', y')
    calc |(x : ℝ) - (x' : ℝ)|
        = dist x x' := (Real.dist_eq x.1 x'.1).symm
      _ ≤ max (dist x x') (dist y y') := le_max_left _ _
      _ = dist (x, y) (x', y') := rfl
  L := 1
  hL := zero_le_one
  hU_lip := fun x _ m₁ m₂ => by
    simp only [sub_self, abs_zero, one_mul]
    exact familyNorm_sub_nonneg m₁ m₂

/-- The maximizer `x* = 1` lies in the topological support of `μ0Base`. -/
lemma one_in_support_μ0Base (U : Set Ω) (hU : IsOpen U) (h1 : (⟨1, by norm_num⟩ : Ω) ∈ U) :
    0 < μ0Base U := by
  rw [Metric.isOpen_iff] at hU
  obtain ⟨r, hr, hball⟩ := hU ⟨1, by norm_num⟩ h1
  set η : ℝ := min (r / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_lt_r : η < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set S : Set Ω := { x : Ω | 1 - η ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 - η / 2 }
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const continuous_subtype_val.measurable).inter
      (measurableSet_le continuous_subtype_val.measurable measurable_const)
  have hS_sub : S ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2, x.2.2]
  have hS_img : ((↑) : Ω → ℝ) '' S = Set.Icc (1 - η) (1 - η / 2) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro ht
      have hmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨⟨t, hmem⟩, ht, rfl⟩
  have hS_leb : lebΩ S = ENNReal.ofReal (η / 2) := by
    rw [lebΩ_apply, hS_img, Real.volume_Icc]
    congr 1
    ring
  have h_lower : ENNReal.ofReal η * ENNReal.ofReal (η / 2) ≤ μ0Base S := by
    rw [μ0Base, withDensity_apply _ hS_meas]
    calc ENNReal.ofReal η * ENNReal.ofReal (η / 2)
        = ENNReal.ofReal η * lebΩ S := by rw [hS_leb]
      _ = ∫⁻ _x in S, ENNReal.ofReal η ∂lebΩ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S, μ0Density x ∂lebΩ := by
          refine setLIntegral_mono' hS_meas (fun x hx => ?_)
          exact ENNReal.ofReal_le_ofReal (by linarith [hx.2])
  have hpos_prod : 0 < ENNReal.ofReal η * ENNReal.ofReal (η / 2) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hη_pos).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact lt_of_lt_of_le hpos_prod (h_lower.trans (measure_mono hS_sub))

/-! ## 4. Exact Rational Certificate `I(1/4) = 19/24 < 1` and Disproof -/

/-- Exact rational certificate:
`I(1/4) = ∫₀¹ (1/4 + √(1/16 + (1/2)(1 - x))) dx = 19/24`. -/
lemma integral_quarter_certificate :
    ∫ x in (0 : ℝ)..1,
      ((1 / 4 : ℝ) + Real.sqrt ((1 / 4) ^ 2 + 2 * (1 / 4) * (1 - x))) = 19 / 24 := by
  let a : ℝ → ℝ := fun x => (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * (1 - x)
  let F : ℝ → ℝ := fun x => (1 / 4 : ℝ) * x - (4 / 3 : ℝ) * (a x) ^ ((3 : ℝ) / 2)
  have ha_pos : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 0 < a x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    dsimp [a]
    linarith [hx.2]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 / 4 : ℝ) + Real.sqrt (a x)) x := by
    intro x hx
    have hax : 0 < a x := ha_pos x hx
    have h1 : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * t) (1 / 4 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 4 : ℝ)
    have ha_deriv : HasDerivAt a (-(1 / 2 : ℝ)) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hmul : HasDerivAt (fun t : ℝ => 2 * (1 / 4 : ℝ) * (1 - t)) (-(1 / 2 : ℝ)) x := by
        convert hsub.const_mul (2 * (1 / 4 : ℝ)) using 1
        norm_num
      simpa [a] using hmul.const_add ((1 / 4 : ℝ) ^ 2)
    have hrpow := ha_deriv.rpow_const (p := (3 : ℝ) / 2) (Or.inl (ne_of_gt hax))
    have h2 : HasDerivAt (fun t : ℝ => (4 / 3 : ℝ) * (a t) ^ ((3 : ℝ) / 2))
        (-Real.sqrt (a x)) x := by
      convert hrpow.const_mul (4 / 3 : ℝ) using 1
      have hexp : ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 := by norm_num
      rw [hexp, ← Real.sqrt_eq_rpow]
      ring
    have hsubF : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * t - (4 / 3 : ℝ) * (a t) ^ ((3 : ℝ) / 2))
        ((1 / 4 : ℝ) - (-Real.sqrt (a x))) x := h1.sub h2
    convert hsubF using 1
    ring
  have hcont : IntervalIntegrable
      (fun x : ℝ => (1 / 4 : ℝ) + Real.sqrt (a x)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_const.add
      (Real.continuous_sqrt.comp (continuous_const.add
        (continuous_const.mul (continuous_const.sub continuous_id))))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
  rw [hFTC]
  have h_a1 : a 1 = (1 / 4 : ℝ) ^ 2 := by dsimp [a]; norm_num
  have h_a0 : a 0 = (3 / 4 : ℝ) ^ 2 := by dsimp [a]; norm_num
  have hp1 : ((1 / 4 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = 1 / 64 := by
    rw [← Real.rpow_natCast (1 / 4 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have hp0 : ((3 / 4 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = 27 / 64 := by
    rw [← Real.rpow_natCast (3 / 4 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  dsimp [F]
  rw [h_a1, h_a0, hp1, hp0]
  norm_num

/-- No literal-density solution exists for `counterexamplePrimitives` at any `δ ∈ (0, 1/4]`. -/
theorem counterexample_no_solution (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ¬ ∃ (m : Profile) (Φ : Ω × I → ℝ), IsSolution counterexamplePrimitives δ m Φ := by
  rintro ⟨m, Φ, hsol⟩
  let y0 : I := ⟨0, by norm_num⟩
  let x1 : Ω := ⟨1, by norm_num⟩
  have hmax : ∀ x : Ω,
      counterexamplePrimitives.U x y0 m.toFamilyBall ≤
        counterexamplePrimitives.U x1 y0 m.toFamilyBall := fun x => x.2.2
  have hsupp : ∀ U : Set Ω, IsOpen U → x1 ∈ U →
      0 < counterexamplePrimitives.μ0.meas y0 U := one_in_support_μ0Base
  set g : Ω → ℝ := fun x => δ / (δ - Φ (x, y0) + avgPayoff m Φ y0)
  -- Express mass normalization `1 = ∫ g ∂μ0Base` as an integral against `lebΩ`.
  have hg_int_μ0 : Integrable g μ0Base := hsol.density_integrable y0
  have hg_eq_one : ∫ x, g x ∂μ0Base = 1 := by
    have hde := hsol.density_eq y0 Set.univ MeasurableSet.univ
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, Measure.restrict_univ] at hde
    exact hde.symm
  have h_withDens_int : Integrable (fun x : Ω => (2 * (1 - (x : ℝ))) * g x) lebΩ := by
    have h1 := (integrable_withDensity_iff measurable_μ0Density
      (Eventually.of_forall μ0Density_lt_top)).mp hg_int_μ0
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [μ0Density_toReal, mul_comm]
  have h_withDens_eq : ∫ x : Ω, (2 * (1 - (x : ℝ))) * g x ∂lebΩ = 1 := by
    calc ∫ x : Ω, (2 * (1 - (x : ℝ))) * g x ∂lebΩ
        = ∫ x : Ω, (μ0Density x).toReal • g x ∂lebΩ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [μ0Density_toReal, smul_eq_mul]
      _ = ∫ x : Ω, g x ∂μ0Base :=
          (integral_withDensity_eq_integral_toReal_smul measurable_μ0Density
            (Eventually.of_forall μ0Density_lt_top) g).symm
      _ = 1 := hg_eq_one
  -- Pointwise bound on `x < 1` (hence `lebΩ`-almost everywhere) by the `δ = 1/4` integrand.
  set rhs : Ω → ℝ :=
    fun x => (1 / 4 : ℝ) + Real.sqrt ((1 / 4) ^ 2 + 2 * (1 / 4) * (1 - (x : ℝ)))
  have h_ae_lt_one : ∀ᵐ (x : Ω) ∂lebΩ, (x : ℝ) < 1 := by
    have hne : ∀ᵐ (x : Ω) ∂lebΩ, x ≠ x1 := by
      rw [ae_iff]
      simpa [x1] using lebΩ_singleton_one
    filter_upwards [hne] with x hx
    refine lt_of_le_of_ne x.2.2 ?_
    intro heq
    exact hx (Subtype.ext heq)
  have h_ae_le : ∀ᵐ (x : Ω) ∂lebΩ, (2 * (1 - (x : ℝ))) * g x ≤ rhs x := by
    filter_upwards [h_ae_lt_one] with x hx
    have hη : 0 < counterexamplePrimitives.U x1 y0 m.toFamilyBall -
        counterexamplePrimitives.U x y0 m.toFamilyBall := sub_pos.mpr hx
    have hbd := (pointwise_density_bound hδ0 hsol y0 x1 hmax hsupp x hη).2
    change g x ≤
        (δ + Real.sqrt (δ ^ 2 + 2 * δ * (1 - (x : ℝ)))) / (2 * (1 - (x : ℝ))) at hbd
    have h1 : (2 * (1 - (x : ℝ))) * g x ≤
        δ + Real.sqrt (δ ^ 2 + 2 * δ * (1 - (x : ℝ))) := by
      have hpos : 0 < 2 * (1 - (x : ℝ)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hbd (le_of_lt hpos)
      have hsimp : 2 * (1 - (x : ℝ)) *
          ((δ + Real.sqrt (δ ^ 2 + 2 * δ * (1 - (x : ℝ)))) / (2 * (1 - (x : ℝ)))) =
          δ + Real.sqrt (δ ^ 2 + 2 * δ * (1 - (x : ℝ))) := by
        field_simp
      linarith
    have h2 : δ + Real.sqrt (δ ^ 2 + 2 * δ * (1 - (x : ℝ))) ≤ rhs x := by
      dsimp [rhs]
      have hsub_nonneg : 0 ≤ 1 - (x : ℝ) := by linarith
      have hinner : δ ^ 2 + 2 * δ * (1 - (x : ℝ)) ≤
          (1 / 4 : ℝ) ^ 2 + 2 * (1 / 4) * (1 - (x : ℝ)) := by nlinarith
      linarith [Real.sqrt_le_sqrt hinner]
    exact h1.trans h2
  have hrhs_int : Integrable rhs lebΩ := by
    have hcont : Continuous rhs :=
      continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add
        (continuous_const.mul (continuous_const.sub continuous_subtype_val))))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_one_le : (1 : ℝ) ≤ 19 / 24 := by
    calc (1 : ℝ)
        = ∫ x : Ω, (2 * (1 - (x : ℝ))) * g x ∂lebΩ := h_withDens_eq.symm
      _ ≤ ∫ x : Ω, rhs x ∂lebΩ := integral_mono_ae h_withDens_int hrhs_int h_ae_le
      _ = ∫ x in (0 : ℝ)..1,
            ((1 / 4 : ℝ) + Real.sqrt ((1 / 4) ^ 2 + 2 * (1 / 4) * (1 - x))) :=
          integral_lebΩ_coe (fun t => (1 / 4 : ℝ) + Real.sqrt ((1 / 4) ^ 2 + 2 * (1 / 4) * (1 - t)))
      _ = 19 / 24 := integral_quarter_certificate
  norm_num at h_one_le

/-- Headline disproof of FE-261: there exist admissible primitives (`μ⁰_y(dx) = 2(1 - x) dx`,
`U(x, y, m) = x`, `M = 1`) for which no `δ₀ > 0` admits solutions at all `0 < δ < δ₀`. -/
theorem fe261_disproof : ¬ FE261Statement := by
  intro h
  obtain ⟨δ₀, hδ₀, hsols⟩ := h counterexamplePrimitives
  set δ : ℝ := min (δ₀ / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  exact counterexample_no_solution δ hδ_pos hδ_le (hsols δ hδ_pos hδ_lt)

end FE261

#print axioms FE261.fe261_disproof
