import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped BigOperators BoundedContinuousFunction ENNReal Topology Matrix

namespace FE233

noncomputable section

abbrev UnitInterval := Set.Icc (0 : ℝ) 1
abbrev Outcome := Bool × UnitInterval × UnitInterval

def stateValue (t : Bool) : ℝ := if t then 1 else 0

def belief (a : Bool) (z : Outcome) : UnitInterval :=
  if a then z.2.2 else z.2.1

private theorem stateValue_nonneg (t : Bool) : 0 ≤ stateValue t := by
  cases t <;> norm_num [stateValue]

private theorem stateValue_le_one (t : Bool) : stateValue t ≤ 1 := by
  cases t <;> norm_num [stateValue]

private theorem continuous_stateValue : Continuous stateValue :=
  continuous_of_discreteTopology

private theorem continuous_belief (a : Bool) : Continuous (belief a) := by
  cases a
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private theorem continuous_belief_real (a : Bool) :
    Continuous (fun z : Outcome => (belief a z : ℝ)) :=
  continuous_subtype_val.comp (continuous_belief a)

/-- The posterior is signal-measurable and integrates to the probability of the true state
on every event in the signal sigma algebra. -/
def IsPosterior {Ω : Type*} {S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) (θ : Ω → Bool) (signal : Ω → S) (X : Ω → UnitInterval) : Prop :=
  Measurable[MeasurableSpace.comap signal inferInstance] X ∧
    ∀ E : Set Ω, MeasurableSet[MeasurableSpace.comap signal inferInstance] E →
      (∫⁻ ω in E, ENNReal.ofReal (stateValue (θ ω)) ∂μ) =
      ∫⁻ ω in E, ENNReal.ofReal (X ω : ℝ) ∂μ

def HasPrior {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θ : Ω → Bool) (p : ℝ) : Prop :=
  (∫ ω, stateValue (θ ω) ∂μ) = p

def polarization (α : ℝ) (x y : UnitInterval) : ℝ :=
  |(x : ℝ) - (y : ℝ)| ^ α

def expectedPolarization {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → UnitInterval) (α : ℝ) : ℝ :=
  ∫ ω, polarization α (X ω) (Y ω) ∂μ

def value (μ : ProbabilityMeasure Outcome) (α : ℝ) : ℝ :=
  expectedPolarization (μ : Measure Outcome) (belief false) (belief true) α

private def weightedLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → UnitInterval) (f : Ω → ℝ) : Measure UnitInterval :=
  (μ.withDensity (fun ω => ENNReal.ofReal (f ω))).map X

private theorem weightedLaw_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → UnitInterval} (hX : Measurable X) (f : Ω → ℝ)
    {E : Set UnitInterval} (hE : MeasurableSet E) :
    weightedLaw μ X f E = ∫⁻ ω in X ⁻¹' E, ENNReal.ofReal (f ω) ∂μ := by
  rw [weightedLaw, Measure.map_apply hX hE, withDensity_apply _ (hX hE)]

private theorem weightedLaw_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → UnitInterval} (hX : Measurable X) {f : Ω → ℝ} (hf : Measurable f)
    {g : UnitInterval → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂weightedLaw μ X f) =
      ∫⁻ ω, ENNReal.ofReal (f ω) * g (X ω) ∂μ := by
  rw [weightedLaw, lintegral_map hg hX]
  exact lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal (hg.comp hX)

private theorem weightedLaw_finite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → UnitInterval} {f : Ω → ℝ}
    (hf : ∀ ω, f ω ≤ 1) : IsFiniteMeasure (weightedLaw μ X f) := by
  letI : IsFiniteMeasure (μ.withDensity (fun ω => ENNReal.ofReal (f ω))) :=
    isFiniteMeasure_withDensity (ne_of_lt (calc
      (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ :=
        lintegral_mono fun ω => by simpa using ENNReal.ofReal_le_ofReal (hf ω)
      _ < ∞ := by simp))
  unfold weightedLaw
  infer_instance

def Calibrated (μ : ProbabilityMeasure Outcome) (a : Bool) : Prop :=
  weightedLaw (μ : Measure Outcome) (belief a) (fun z => stateValue z.1) =
    weightedLaw (μ : Measure Outcome) (belief a) (fun z => (belief a z : ℝ))

def Feasible (p : ℝ) (μ : ProbabilityMeasure Outcome) : Prop :=
  HasPrior (μ : Measure Outcome) Prod.fst p ∧ ∀ a : Bool, Calibrated μ a

private theorem posterior_measurable {Ω : Type*} {S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} {θ : Ω → Bool} {s : Ω → S}
    {X : Ω → UnitInterval} (hs : Measurable s) (h : IsPosterior μ θ s X) :
    Measurable X :=
  h.1.mono hs.comap_le le_rfl

private theorem posterior_weightedLaw {Ω : Type*} {S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} {θ : Ω → Bool} {s : Ω → S}
    {X : Ω → UnitInterval} (hs : Measurable s) (h : IsPosterior μ θ s X) :
    weightedLaw μ X (fun ω => stateValue (θ ω)) =
      weightedLaw μ X (fun ω => (X ω : ℝ)) := by
  have hX := posterior_measurable hs h
  apply Measure.ext
  intro E hE
  rw [weightedLaw_apply hX _ hE, weightedLaw_apply hX _ hE]
  exact h.2 _ (h.1 hE)

theorem coordinate_posterior {μ : ProbabilityMeasure Outcome} {a : Bool}
    (h : Calibrated μ a) :
    IsPosterior (μ : Measure Outcome) Prod.fst (belief a) (belief a) := by
  have hX := (continuous_belief a).measurable
  refine ⟨fun E hE => MeasurableSpace.measurableSet_comap.mpr ⟨E, hE, rfl⟩, ?_⟩
  intro E hE
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  simpa only [weightedLaw_apply hX _ hB] using congrArg (fun η : Measure UnitInterval => η B) h

private theorem calibrated_test {μ : ProbabilityMeasure Outcome} {a : Bool}
    (h : Calibrated μ a) {g : UnitInterval → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) :
    (∫ z, stateValue z.1 * g (belief a z) ∂(μ : Measure Outcome)) =
      ∫ z, (belief a z : ℝ) * g (belief a z) ∂(μ : Measure Outcome) := by
  have hx := (continuous_belief a).measurable
  have ht : Measurable (fun z : Outcome => stateValue z.1) :=
    continuous_stateValue.measurable.comp measurable_fst
  have hy := (continuous_belief_real a).measurable
  have hg' : Measurable (fun z => g (belief a z)) := hg.comp hx
  have test (f : Outcome → ℝ) (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) :
      (∫ z, f z * g (belief a z) ∂(μ : Measure Outcome)) =
        (∫⁻ x, ENNReal.ofReal (g x) ∂weightedLaw (μ : Measure Outcome) (belief a) f).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun z => f z * g (belief a z))
      (ae_of_all _ fun z => mul_nonneg (hf0 z) (hg0 _)) (hf.mul hg').aestronglyMeasurable,
      weightedLaw_lintegral hx hf hg.ennreal_ofReal]
    exact congrArg ENNReal.toReal (lintegral_congr fun z => ENNReal.ofReal_mul (hf0 z))
  rw [test _ ht (fun z => stateValue_nonneg z.1), test _ hy (fun z => (belief a z).2.1), h]

private theorem calibrated_of_tests {μ : ProbabilityMeasure Outcome} {a : Bool}
    (h : ∀ g : UnitInterval →ᵇ NNReal,
      (∫ z, stateValue z.1 * (g (belief a z) : ℝ) ∂(μ : Measure Outcome)) =
        ∫ z, (belief a z : ℝ) * (g (belief a z) : ℝ) ∂(μ : Measure Outcome)) :
    Calibrated μ a := by
  letI : IsFiniteMeasure (weightedLaw (μ : Measure Outcome) (belief a)
    (fun z => stateValue z.1)) := weightedLaw_finite fun z => stateValue_le_one z.1
  letI : IsFiniteMeasure (weightedLaw (μ : Measure Outcome) (belief a)
    (fun z => (belief a z : ℝ))) := weightedLaw_finite fun z => (belief a z).2.2
  have hx := (continuous_belief a).measurable
  have ht : Continuous (fun z : Outcome => stateValue z.1) :=
    continuous_stateValue.comp continuous_fst
  have hy := continuous_belief_real a
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro g
  have hg : Continuous (fun z => (g (belief a z) : ℝ)) :=
    NNReal.continuous_coe.comp (g.continuous.comp (continuous_belief a))
  have hg' : Measurable (fun x : UnitInterval => (g x : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp g.continuous.measurable
  rw [weightedLaw_lintegral hx ht.measurable hg', weightedLaw_lintegral hx hy.measurable hg']
  simp_rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (stateValue_nonneg _),
    ← ENNReal.ofReal_mul (belief a _).2.1]
  rw [← ofReal_integral_eq_lintegral_ofReal
        (f := fun z => stateValue z.1 * (g (belief a z) : ℝ))
        ((ht.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (ae_of_all _ fun z => mul_nonneg (stateValue_nonneg z.1) (g _).coe_nonneg),
      ← ofReal_integral_eq_lintegral_ofReal
        (f := fun z => (belief a z : ℝ) * (g (belief a z) : ℝ))
        ((hy.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (ae_of_all _ fun z => mul_nonneg (belief a z).2.1 (g _).coe_nonneg),
      h g]

private theorem payoff_continuous (α : ℝ) (hα : 0 < α) :
    Continuous (fun z : Outcome => polarization α (belief false z) (belief true z)) := by
  unfold polarization
  exact ((continuous_belief_real false).sub (continuous_belief_real true)).abs.rpow_const
    (fun _ => Or.inr hα.le)

private theorem continuous_value (α : ℝ) (hα : 0 < α) :
    Continuous (fun μ : ProbabilityMeasure Outcome => value μ α) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, payoff_continuous α hα⟩ : C(Outcome, ℝ))

private theorem feasible_closed (p : ℝ) :
    IsClosed {μ : ProbabilityMeasure Outcome | Feasible p μ} := by
  have hprior : Continuous (fun μ : ProbabilityMeasure Outcome =>
      ∫ z, stateValue z.1 ∂(μ : Measure Outcome)) :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_, continuous_stateValue.comp continuous_fst⟩ : C(Outcome, ℝ))
  have hcal (a : Bool) (g : UnitInterval →ᵇ NNReal) :
      IsClosed {μ : ProbabilityMeasure Outcome |
        (∫ z, stateValue z.1 * (g (belief a z) : ℝ) ∂(μ : Measure Outcome)) =
          ∫ z, (belief a z : ℝ) * (g (belief a z) : ℝ) ∂(μ : Measure Outcome)} := by
    have hg := NNReal.continuous_coe.comp (g.continuous.comp (continuous_belief a))
    exact isClosed_eq
      (ProbabilityMeasure.continuous_integral_continuousMap
        (⟨_, (continuous_stateValue.comp continuous_fst).mul hg⟩ : C(Outcome, ℝ)))
      (ProbabilityMeasure.continuous_integral_continuousMap
        (⟨_, (continuous_belief_real a).mul hg⟩ : C(Outcome, ℝ)))
  have heq : {μ : ProbabilityMeasure Outcome | Feasible p μ} =
      {μ : ProbabilityMeasure Outcome | (∫ z, stateValue z.1 ∂(μ : Measure Outcome)) = p} ∩
        ⋂ (a : Bool) (g : UnitInterval →ᵇ NNReal), {μ : ProbabilityMeasure Outcome |
          (∫ z, stateValue z.1 * (g (belief a z) : ℝ) ∂(μ : Measure Outcome)) =
            ∫ z, (belief a z : ℝ) * (g (belief a z) : ℝ) ∂(μ : Measure Outcome)} := by
    ext μ
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, Feasible, HasPrior]
    exact and_congr_right fun _ => forall_congr' fun a =>
      ⟨fun ha g => calibrated_test ha
        (NNReal.continuous_coe.comp g.continuous).measurable (fun x => (g x).coe_nonneg),
        calibrated_of_tests⟩
  rw [heq]
  exact (isClosed_eq hprior continuous_const).inter (isClosed_iInter fun a => isClosed_iInter (hcal a))

private theorem actual_law {Ω : Type*} {S : Type*} {T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] (μ : ProbabilityMeasure Ω) (θ : Ω → Bool) (s : Ω → S)
    (t : Ω → T) (X Y : Ω → UnitInterval) {p α : ℝ}
    (hθ : Measurable θ) (hs : Measurable s) (ht : Measurable t)
    (hX : IsPosterior (μ : Measure Ω) θ s X) (hY : IsPosterior (μ : Measure Ω) θ t Y)
    (hp : HasPrior (μ : Measure Ω) θ p) (hα : 0 < α) :
    ∃ ν : ProbabilityMeasure Outcome, Feasible p ν ∧
      value ν α = expectedPolarization (μ : Measure Ω) X Y α := by
  let F : Ω → Outcome := fun ω => (θ ω, X ω, Y ω)
  have hF : Measurable F :=
    hθ.prodMk ((posterior_measurable hs hX).prodMk (posterior_measurable ht hY))
  refine ⟨μ.map F, ⟨?_, ?_⟩, ?_⟩
  · unfold HasPrior at *
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (f := fun z : Outcome => stateValue z.1) hF.aemeasurable
        (continuous_stateValue.comp continuous_fst).measurable.aestronglyMeasurable]
    exact hp
  · intro a
    have hB := (continuous_belief a).measurable
    apply Measure.ext
    intro E hE
    rw [weightedLaw_apply hB _ hE, weightedLaw_apply hB _ hE,
      ProbabilityMeasure.toMeasure_map,
      setLIntegral_map (f := fun z : Outcome => ENNReal.ofReal (stateValue z.1))
        (hB hE) ((continuous_stateValue.comp continuous_fst).measurable.ennreal_ofReal) hF,
      setLIntegral_map (hB hE) ((continuous_belief_real a).measurable.ennreal_ofReal) hF]
    cases a
    · exact hX.2 _ (hX.1 hE)
    · exact hY.2 _ (hY.1 hE)
  · unfold value expectedPolarization
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hF.aemeasurable (payoff_continuous α hα).measurable.aestronglyMeasurable]
    rfl

private theorem polarization_bound (x y : UnitInterval) : |(x : ℝ) - (y : ℝ)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩

private theorem polarization_error (α : ℝ) (hα : 2 < α)
    (x y u v : UnitInterval) :
    |polarization α x y - polarization α u v| ≤
      α * (|(x : ℝ) - (u : ℝ)| + |(y : ℝ) - (v : ℝ)|) := by
  let d := |(x : ℝ) - (y : ℝ)|
  let e := |(u : ℝ) - (v : ℝ)|
  have hd : d ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg _, polarization_bound x y⟩
  have he : e ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg _, polarization_bound u v⟩
  have hα₀ : 0 ≤ α := by linarith
  have hD (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun r : ℝ => r ^ α) (α * r ^ (α - 1)) (Icc 0 1) r :=
    (Real.hasDerivAt_rpow_const (Or.inr (by linarith))).hasDerivWithinAt
  have hb (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ‖α * r ^ (α - 1)‖ ≤ α := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα₀ (Real.rpow_nonneg hr.1 _))]
    exact mul_le_of_le_one_right hα₀ (Real.rpow_le_one hr.1 hr.2 (by linarith))
  have hh := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hD hb he hd
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ hα₀)
  have ht : |d - e| ≤ |((x : ℝ) - (y : ℝ)) - ((u : ℝ) - (v : ℝ))| := by
    refine abs_le.mpr ⟨?_, abs_sub_abs_le_abs_sub _ _⟩
    have h := abs_sub_abs_le_abs_sub ((u : ℝ) - (v : ℝ)) ((x : ℝ) - (y : ℝ))
    rw [abs_sub_comm ((u : ℝ) - (v : ℝ)) ((x : ℝ) - (y : ℝ))] at h
    exact neg_le.mpr (by simpa only [neg_sub] using h)
  refine ht.trans ?_
  rw [show (x : ℝ) - (y : ℝ) - ((u : ℝ) - (v : ℝ)) =
    ((x : ℝ) - (u : ℝ)) + ((v : ℝ) - (y : ℝ)) by ring]
  simpa only [abs_sub_comm (v : ℝ) (y : ℝ)] using
    abs_add_le ((x : ℝ) - (u : ℝ)) ((v : ℝ) - (y : ℝ))

end
end FE233

namespace FE233

noncomputable section

abbrev GridIndex (n : ℕ) := Fin (n + 1)
abbrev Atom (n : ℕ) := Bool × GridIndex n × GridIndex n
abbrev Row (n : ℕ) := Option (Option (Bool × GridIndex n))

def index {n : ℕ} (a : Bool) (q : Atom n) : GridIndex n :=
  if a then q.2.2 else q.2.1

def gridPoint {n : ℕ} (i : GridIndex n) : UnitInterval :=
  ⟨(i.val : ℝ) / n, by
    refine ⟨by positivity, ?_⟩
    by_cases hn : n = 0
    · simp [hn]
    · rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)]
      have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
      simpa using (show (i.val : ℝ) ≤ n by exact_mod_cast hi)⟩

def gridOutcome {n : ℕ} (q : Atom n) : Outcome :=
  (q.1, gridPoint q.2.1, gridPoint q.2.2)

private theorem grid_belief {n : ℕ} (a : Bool) (q : Atom n) :
    belief a (gridOutcome q) = gridPoint (index a q) := by cases a <;> rfl

def integerMatrix (n : ℕ) : Matrix (Row n) (Atom n) ℤ
  | none, _ => 1
  | some none, q => if q.1 then 1 else 0
  | some (some (a, i)), q =>
    if index a q = i then (n : ℤ) * (if q.1 then 1 else 0) - ((index a q).val : ℤ) else 0

def gridMatrix (n : ℕ) : Matrix (Row n) (Atom n) ℝ :=
  fun r q => (integerMatrix n r q : ℝ)

def rhs (n : ℕ) (p : ℝ) : Row n → ℝ
  | none => 1
  | some none => p
  | some (some _) => 0

@[simp] private theorem gridMatrix_mass (n : ℕ) (q : Atom n) :
    gridMatrix n none q = 1 := by simp [gridMatrix, integerMatrix]

@[simp] private theorem gridMatrix_prior (n : ℕ) (q : Atom n) :
    gridMatrix n (some none) q = stateValue q.1 := by
  rcases q with ⟨t, i, j⟩
  cases t <;> norm_num [gridMatrix, integerMatrix, stateValue]

private theorem gridMatrix_agent {n : ℕ} (hn : 0 < n) (a : Bool) (i : GridIndex n)
    (q : Atom n) : gridMatrix n (some (some (a, i))) q =
      if index a q = i then (n : ℝ) * (stateValue q.1 - (gridPoint i : ℝ)) else 0 := by
  by_cases h : index a q = i
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rcases q with ⟨t, j, k⟩
    cases t <;> simp [gridMatrix, integerMatrix, h, stateValue, gridPoint, mul_sub,
      mul_div_cancel₀, hn', mul_comm (n : ℝ)] <;> field_simp
  · simp [gridMatrix, integerMatrix, h]

def GridFeasible {n : ℕ} (p : ℝ) (w : Atom n → ℝ) : Prop :=
  (∀ q, 0 ≤ w q) ∧ gridMatrix n *ᵥ w = rhs n p

private theorem grid_mass {n : ℕ} {p : ℝ} {w : Atom n → ℝ}
    (hw : GridFeasible p w) : ∑ q, w q = 1 := by
  simpa [Matrix.mulVec, dotProduct, rhs] using congrFun hw.2 none

private theorem grid_prior {n : ℕ} {p : ℝ} {w : Atom n → ℝ}
    (hw : GridFeasible p w) : ∑ q, stateValue q.1 * w q = p := by
  simpa [Matrix.mulVec, dotProduct, rhs] using congrFun hw.2 (some none)

private theorem grid_agent {n : ℕ} (hn : 0 < n) {p : ℝ} {w : Atom n → ℝ}
    (hw : GridFeasible p w) (a : Bool) (i : GridIndex n) :
    (∑ q, if index a q = i then (stateValue q.1 - (gridPoint i : ℝ)) * w q else 0) = 0 := by
  have h := congrFun hw.2 (some (some (a, i)))
  simp only [Matrix.mulVec, dotProduct, gridMatrix_agent hn, rhs] at h
  have h' : (n : ℝ) * (∑ q, if index a q = i then (stateValue q.1 - (gridPoint i : ℝ)) *
      w q else 0) = 0 := by
    rw [Finset.mul_sum]
    convert h using 1
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> ring
  exact (mul_eq_zero.mp h').resolve_left (by exact_mod_cast hn.ne')

private theorem grid_feasible_of_conditions {n : ℕ} (hn : 0 < n) {p : ℝ}
    {w : Atom n → ℝ} (hw : ∀ q, 0 ≤ w q) (hm : ∑ q, w q = 1)
    (hp : ∑ q, stateValue q.1 * w q = p)
    (ha : ∀ a i,
      (∑ q, if index a q = i then (stateValue q.1 - (gridPoint i : ℝ)) * w q else 0) = 0) :
    GridFeasible p w := by
  refine ⟨hw, ?_⟩
  funext r
  rcases r with _ | (_ | ⟨a, i⟩)
  · simpa [Matrix.mulVec, dotProduct, rhs] using hm
  · simpa [Matrix.mulVec, dotProduct, rhs] using hp
  · simp only [Matrix.mulVec, dotProduct, gridMatrix_agent hn, rhs]
    have h := congrArg ((n : ℝ) * ·) (ha a i)
    rw [Finset.mul_sum, mul_zero] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> ring

def gridPayoff {n : ℕ} (α : ℝ) (w : Atom n → ℝ) : ℝ :=
  ∑ q, polarization α (gridPoint q.2.1) (gridPoint q.2.2) * w q

private theorem gridPayoff_nonneg {n : ℕ} {α : ℝ} {w : Atom n → ℝ}
    (hw : ∀ q, 0 ≤ w q) : 0 ≤ gridPayoff α w :=
  Finset.sum_nonneg fun q _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw q)

private theorem gridPayoff_step {n : ℕ} (α c : ℝ) (w v : Atom n → ℝ) :
    gridPayoff α (w + c • v) = gridPayoff α w + c * gridPayoff α v := by
  unfold gridPayoff
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

def gridLaw {n : ℕ} {p : ℝ} (w : Atom n → ℝ) (hw : GridFeasible p w) :
    ProbabilityMeasure Outcome := by
  refine ⟨∑ q, ENNReal.ofReal (w q) • Measure.dirac (gridOutcome q), ⟨?_⟩⟩
  simp only [Measure.finsetSum_apply, MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => hw.1 q), grid_mass hw, ENNReal.ofReal_one]

private theorem gridLaw_integral {n : ℕ} {p : ℝ} {w : Atom n → ℝ}
    (hw : GridFeasible p w) (f : Outcome → ℝ) :
    (∫ z, f z ∂(gridLaw w hw : Measure Outcome)) = ∑ q, f (gridOutcome q) * w q := by
  change (∫ z, f z ∂(∑ q, ENNReal.ofReal (w q) • Measure.dirac (gridOutcome q))) = _
  rw [integral_finsetSum_measure (fun q _ =>
    (integrable_dirac (by finiteness)).smul_measure (by simp))]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw.1 _),
    smul_eq_mul, mul_comm]

private theorem gridLaw_feasible {n : ℕ} (hn : 0 < n) {p : ℝ} {w : Atom n → ℝ}
    (hw : GridFeasible p w) : Feasible p (gridLaw w hw) := by
  refine ⟨?_, fun a => calibrated_of_tests fun g => ?_⟩
  · unfold HasPrior
    rw [gridLaw_integral]
    exact grid_prior hw
  · rw [gridLaw_integral, gridLaw_integral, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hq (q : Atom n) :
        stateValue q.1 * (g (belief a (gridOutcome q)) : ℝ) * w q -
          (belief a (gridOutcome q) : ℝ) * (g (belief a (gridOutcome q)) : ℝ) * w q =
        ∑ i : GridIndex n, (if index a q = i then
          (stateValue q.1 - (gridPoint i : ℝ)) * w q else 0) * (g (gridPoint i) : ℝ) := by
      rw [Finset.sum_eq_single (index a q), grid_belief, if_pos rfl]
      · ring
      · intro i _ hi
        rw [if_neg (Ne.symm hi), zero_mul]
      · simp
    calc
      _ = ∑ q : Atom n, ∑ i : GridIndex n, (if index a q = i then
          (stateValue q.1 - (gridPoint i : ℝ)) * w q else 0) *
            (g (gridPoint i) : ℝ) := Finset.sum_congr rfl fun q _ => hq q
      _ = 0 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, grid_agent hn hw, zero_mul]
        simp

private theorem gridLaw_value {n : ℕ} {p α : ℝ} {w : Atom n → ℝ} (hw : GridFeasible p w) :
    value (gridLaw w hw) α = gridPayoff α w :=
  gridLaw_integral hw _

private theorem grid_nonempty {n : ℕ} (hn : 0 < n) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∃ w : Atom n → ℝ, GridFeasible p w ∧ ∀ α : ℝ, gridPayoff α w = 0 ∨ α ≤ 0 := by
  classical
  let low : Atom n := (false, 0, 0)
  let high : Atom n := (true, Fin.last n, Fin.last n)
  let w : Atom n → ℝ := fun q => (if q = low then 1 - p else 0) + (if q = high then p else 0)
  have hsum (f : Atom n → ℝ) : ∑ q, f q * w q = f low * (1 - p) + f high * p := by
    simp [w, mul_add, Finset.sum_add_distrib, mul_ite]
  have hlow (a : Bool) : (gridPoint (index a low) : ℝ) = 0 := by
    cases a <;> simp [gridPoint, index, low]
  have hhigh (a : Bool) : (gridPoint (index a high) : ℝ) = 1 := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    cases a <;> simp [gridPoint, index, high, hn']
  refine ⟨w, ⟨fun q => add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith), ?_⟩, ?_⟩
  · funext r
    rw [Matrix.mulVec, dotProduct, hsum]
    rcases r with _ | (_ | ⟨a, i⟩)
    · simp [rhs]
    · simp [low, high, rhs, stateValue]
    · rw [gridMatrix_agent hn, gridMatrix_agent hn]
      have hl : (if index a low = i then (n : ℝ) *
          (stateValue low.1 - (gridPoint i : ℝ)) else 0) = 0 := by
        split_ifs with h
        · rw [← h, hlow]
          simp [low, stateValue]
        · rfl
      have hh : (if index a high = i then (n : ℝ) *
          (stateValue high.1 - (gridPoint i : ℝ)) else 0) = 0 := by
        split_ifs with h
        · rw [← h, hhigh]
          simp [high, stateValue]
        · rfl
      simp [rhs, hl, hh]
  · intro α
    by_cases hα : α ≤ 0
    · exact Or.inr hα
    · left
      unfold gridPayoff
      rw [hsum]
      simp [polarization, low, high, Real.zero_rpow (ne_of_gt (lt_of_not_ge hα))]

open Matrix

def submatrixColumns {n : ℕ} (J : Finset (Atom n)) : Matrix (Row n) J ℝ :=
  fun r q => gridMatrix n r q

def gram {n : ℕ} (J : Finset (Atom n)) : Matrix J J ℝ :=
  (submatrixColumns J)ᵀ * submatrixColumns J

def determinant {n : ℕ} (J : Finset (Atom n)) : ℝ :=
  (gram J).det

theorem determinant_pos_iff {n : ℕ} (J : Finset (Atom n)) :
    0 < determinant J ↔ Function.Injective (submatrixColumns J).mulVec := by
  let A := submatrixColumns J
  refine ⟨fun h x y hxy => ?_, fun h => ?_⟩
  · have hi : Function.Injective (gram J).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h.ne'))
    apply hi
    change (Aᵀ * A) *ᵥ x = (Aᵀ * A) *ᵥ y
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  · have hd := Matrix.PosDef.conjTranspose_mul_self A h
    have ht : Aᴴ = Aᵀ := by ext i j; simp [Matrix.conjTranspose]
    rw [ht] at hd
    exact hd.det_pos

def numerator {n : ℕ} (p : ℝ) (J : Finset (Atom n)) : J → ℝ :=
  (gram J).adjugate *ᵥ ((submatrixColumns J)ᵀ *ᵥ rhs n p)

def Retained {n : ℕ} (p : ℝ) (J : Finset (Atom n)) : Prop :=
  J.Nonempty ∧ 0 < determinant J ∧ (∀ q, 0 ≤ numerator p J q) ∧
    submatrixColumns J *ᵥ numerator p J = determinant J • rhs n p

private def extend {n : ℕ} (J : Finset (Atom n)) (u : J → ℝ) (q : Atom n) : ℝ :=
  if h : q ∈ J then u ⟨q, h⟩ else 0

private theorem sum_extend {n : ℕ} (J : Finset (Atom n)) (u : J → ℝ) (f : Atom n → ℝ) :
    (∑ q, f q * extend J u q) = ∑ q : J, f q * u q := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q => q ∈ J)
    (fun q => f q * extend J u q)]
  have hfilter : Finset.univ.filter (fun q => q ∈ J) = J := by ext q; simp
  rw [hfilter]
  have hout : ∑ q ∈ Finset.univ.filter (fun q => q ∉ J), f q * extend J u q = 0 :=
    Finset.sum_eq_zero fun q hq => by simp [extend, (Finset.mem_filter.mp hq).2]
  rw [hout, add_zero]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro q _
  simp [extend, q.2]

private theorem matrix_extend {n : ℕ} (J : Finset (Atom n)) (u : J → ℝ) :
    gridMatrix n *ᵥ extend J u = submatrixColumns J *ᵥ u := by
  funext r
  exact sum_extend J u (gridMatrix n r)

def candidate {n : ℕ} (p : ℝ) (J : Finset (Atom n)) : Atom n → ℝ :=
  extend J ((determinant J)⁻¹ • numerator p J)

def score {n : ℕ} (p α : ℝ) (J : Finset (Atom n)) : ℝ :=
  open Classical in if Retained p J then gridPayoff α (candidate p J) else 0

/-- The maximum fold implements the absolute-value fold in any enumeration order. -/
def L (n : ℕ) (p α : ℝ) : ℝ :=
  Finset.univ.fold max 0 (score (n := n) p α)

theorem fold_operation (u v : ℝ) : max u v = (u + v + |u - v|) / 2 := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem retained_score {n : ℕ} (hn : 0 < n) {p α : ℝ}
    {J : Finset (Atom n)} (h : Retained p J) :
    score p α J =
      (∑ q : J, numerator p J q *
        (|(q.val.2.1.val : ℝ) - (q.val.2.2.val : ℝ)| / (n : ℝ)) ^ α) / determinant J := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [score, if_pos h, gridPayoff, candidate, sum_extend, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Pi.smul_apply, smul_eq_mul, polarization]
  change |(q.val.2.1.val : ℝ) / n - (q.val.2.2.val : ℝ) / n| ^ α *
    ((determinant J)⁻¹ * numerator p J q) = _
  rw [← sub_div, abs_div, abs_of_pos hn']
  ring

private theorem candidate_feasible {n : ℕ} {p : ℝ} {J : Finset (Atom n)}
    (h : Retained p J) : GridFeasible p (candidate p J) := by
  refine ⟨fun q => ?_, ?_⟩
  · unfold candidate extend
    split
    · exact mul_nonneg (inv_nonneg.mpr h.2.1.le) (h.2.2.1 _)
    · exact le_rfl
  · rw [candidate, matrix_extend, mulVec_smul, h.2.2.2, smul_smul,
      inv_mul_cancel₀ h.2.1.ne', one_smul]

private def support {n : ℕ} (w : Atom n → ℝ) : Finset (Atom n) :=
  open Classical in Finset.univ.filter fun q => 0 < w q

@[simp] private theorem mem_support {n : ℕ} (w : Atom n → ℝ) (q : Atom n) :
    q ∈ support w ↔ 0 < w q := by classical simp [support]

private theorem support_zero {n : ℕ} {w : Atom n → ℝ} (hw : ∀ q, 0 ≤ w q)
    {q : Atom n} (hq : q ∉ support w) : w q = 0 :=
  le_antisymm (le_of_not_gt (fun h => hq ((mem_support w q).mpr h))) (hw q)

private theorem independent_candidate {n : ℕ} {p : ℝ} {w : Atom n → ℝ}
    (hw : GridFeasible p w) (hI : Function.Injective (submatrixColumns (support w)).mulVec) :
    Retained p (support w) ∧ candidate p (support w) = w := by
  let J := support w
  let A := submatrixColumns J
  let u : J → ℝ := fun q => w q
  have he : extend J u = w := by
    funext q
    by_cases h : q ∈ J
    · simp [extend, u, h]
    · simp [extend, h, support_zero hw.1 h]
  have hu : A *ᵥ u = rhs n p := by
    rw [← matrix_extend, he, hw.2]
  have hD : 0 < determinant J := (determinant_pos_iff J).mpr hI
  have hz : numerator p J = determinant J • u := by
    unfold numerator
    change (gram J).adjugate *ᵥ (Aᵀ *ᵥ rhs n p) = _
    rw [← hu, mulVec_mulVec u Aᵀ A, ← show gram J = Aᵀ * A from rfl,
      mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rfl
  have hJ : J.Nonempty := by
    by_contra h
    have hz : ∀ q, w q = 0 := fun q => support_zero hw.1 (fun hq => h ⟨q, hq⟩)
    have hm := grid_mass hw
    simp [hz] at hm
  refine ⟨⟨hJ, hD, ?_, ?_⟩, ?_⟩
  · rw [hz]
    exact fun q => mul_nonneg hD.le (hw.1 q)
  · rw [hz, mulVec_smul, hu]
  · rw [candidate, hz, smul_smul, inv_mul_cancel₀ hD.ne', one_smul, he]

private theorem move_support {n : ℕ} {p α : ℝ} {w : Atom n → ℝ}
    (hw : GridFeasible p w) (hI : ¬ Function.Injective (submatrixColumns (support w)).mulVec) :
    ∃ v : Atom n → ℝ, GridFeasible p v ∧ gridPayoff α w ≤ gridPayoff α v ∧
      support v ⊂ support w := by
  classical
  let J := support w
  have hex : ∃ u v : J → ℝ, (submatrixColumns J) *ᵥ u = (submatrixColumns J) *ᵥ v ∧ u ≠ v := by
    by_contra h
    apply hI
    intro u v huv
    by_contra hne
    exact h ⟨u, v, huv, hne⟩
  obtain ⟨u, v, huv, hne⟩ := hex
  let d := extend J (u - v)
  have hdz : gridMatrix n *ᵥ d = 0 := by
    change gridMatrix n *ᵥ extend J (u - v) = 0
    rw [matrix_extend, mulVec_sub, huv, sub_self]
  have hdne : d ≠ 0 := by
    intro h
    apply hne
    funext q
    have hq := congrFun h q.val
    exact sub_eq_zero.mp (by simpa [d, extend, q.2] using hq)
  let ε : ℝ := if 0 ≤ gridPayoff α d then 1 else -1
  let e : Atom n → ℝ := ε • d
  have hez : gridMatrix n *ᵥ e = 0 := by
    change gridMatrix n *ᵥ (ε • d) = 0
    rw [mulVec_smul, hdz, smul_zero]
  have hε : ε ≠ 0 := by unfold ε; split_ifs <;> norm_num
  have hene : e ≠ 0 := by
    intro h
    apply hdne
    funext q
    exact (mul_eq_zero.mp (congrFun h q)).resolve_left hε
  have heoff (q : Atom n) (hq : q ∉ J) : e q = 0 := by
    simp [e, d, extend, hq]
  have hepay : 0 ≤ gridPayoff α e := by
    unfold e gridPayoff
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      0 ≤ ε * gridPayoff α d := by unfold ε; split_ifs <;> linarith
      _ = _ := by
        rw [gridPayoff, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
  have hsum : ∑ q, e q = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hez none
  let N : Finset (Atom n) := Finset.univ.filter (fun q => e q < 0)
  have hN : N.Nonempty := by
    by_contra h
    have he (q : Atom n) : 0 ≤ e q :=
      le_of_not_gt (fun hq => h ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩)
    apply hene
    funext q
    have hq := Finset.single_le_sum (f := e) (fun i (_ : i ∈ Finset.univ) => he i)
      (Finset.mem_univ q)
    rw [hsum] at hq
    exact le_antisymm hq (he q)
  let ratios := N.image fun q => w q / (-e q)
  have hrat : ratios.Nonempty := hN.image _
  let c : ℝ := ratios.min' hrat
  obtain ⟨j, hjN, hjc⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hrat)
  have hj : e j < 0 := (Finset.mem_filter.mp hjN).2
  have hjJ : j ∈ J := by by_contra h; rw [heoff j h] at hj; exact lt_irrefl _ hj
  change w j / (-e j) = c at hjc
  have hc : 0 ≤ c := by rw [← hjc]; exact div_nonneg (hw.1 j) (neg_nonneg.mpr hj.le)
  let w' : Atom n → ℝ := w + c • e
  have hj' : w' j = 0 := by
    change w j + c * e j = 0
    rw [← hjc]
    field_simp [ne_of_lt hj]
    ring
  refine ⟨w', ⟨fun q => ?_, ?_⟩, ?_, ?_⟩
  · change 0 ≤ w q + c * e q
    by_cases hq : e q < 0
    · have hle : c ≤ w q / (-e q) :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
      have := (le_div_iff₀ (neg_pos.mpr hq)).mp hle
      linarith
    · exact add_nonneg (hw.1 q) (mul_nonneg hc (le_of_not_gt hq))
  · change gridMatrix n *ᵥ (w + c • e) = _
    rw [mulVec_add, mulVec_smul, hez, smul_zero, add_zero, hw.2]
  · change gridPayoff α w ≤ gridPayoff α (w + c • e)
    rw [gridPayoff_step]
    linarith [mul_nonneg hc hepay]
  · apply lt_of_le_of_ne
    · intro q hq
      by_contra hn
      have hz : w' q = 0 := by
        change w q + c * e q = 0
        simp [support_zero hw.1 hn, heoff q hn]
      simpa [hz] using (mem_support w' q).mp hq
    · intro h
      have hpos := (mem_support w' j).mp (h.symm ▸ hjJ)
      rw [hj'] at hpos
      exact lt_irrefl _ hpos

private theorem grid_le_L {n : ℕ} {p α : ℝ} {w : Atom n → ℝ}
    (hw : GridFeasible p w) : gridPayoff α w ≤ L n p α := by
  classical
  have aux : ∀ J : Finset (Atom n), ∀ w : Atom n → ℝ,
      support w = J → GridFeasible p w → gridPayoff α w ≤ L n p α := by
    intro J
    induction J using Finset.strongInduction with
    | H J ih =>
      intro w hJ hw
      by_cases hI : Function.Injective (submatrixColumns (support w)).mulVec
      · obtain ⟨hR, hW⟩ := independent_candidate hw hI
        refine (Finset.le_fold_max (s := Finset.univ) (f := score (n := n) p α)
          (b := 0) (c := gridPayoff α w)).mpr (Or.inr ⟨support w, Finset.mem_univ _, ?_⟩)
        simp [score, hR, hW]
      · obtain ⟨v, hv, hle, hlt⟩ := move_support (α := α) hw hI
        exact hle.trans (ih (support v) (hJ ▸ hlt) v rfl hv)
  exact aux _ w rfl hw

private theorem grid_maximizer {n : ℕ} (hn : 0 < n) {p α : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hα : 0 < α) :
    ∃ w : Atom n → ℝ, GridFeasible p w ∧ gridPayoff α w = L n p α := by
  classical
  obtain ⟨w₀, hw₀, h₀⟩ := grid_nonempty hn hp₀ hp₁
  have hz := (h₀ α).resolve_right (not_le_of_gt hα)
  have he := (Finset.le_fold_max (s := Finset.univ) (f := score (n := n) p α)
    (b := 0) (c := L n p α)).mp le_rfl
  rcases he with h | ⟨J, _, hJ⟩
  · exact ⟨w₀, hw₀, le_antisymm (grid_le_L hw₀) (h.trans_eq hz.symm)⟩
  · by_cases hR : Retained p J
    · have hw := candidate_feasible hR
      exact ⟨candidate p J, hw, le_antisymm (grid_le_L hw) (by simpa [score, hR] using hJ)⟩
    · have h : L n p α ≤ 0 := by simpa [score, hR] using hJ
      exact ⟨w₀, hw₀, le_antisymm (grid_le_L hw₀) (h.trans_eq hz.symm)⟩

end
end FE233

namespace FE233

noncomputable section

/-- Linear interpolation on the uniform grid. -/
def hat {n : ℕ} (i : GridIndex n) (x : UnitInterval) : ℝ :=
  max 0 (1 - |(n : ℝ) * (x : ℝ) - i.val|)

private theorem hat_nonneg {n : ℕ} (i : GridIndex n) (x : UnitInterval) :
    0 ≤ hat i x := le_max_left _ _

private theorem hat_continuous {n : ℕ} (i : GridIndex n) : Continuous (hat i) := by
  unfold hat
  fun_prop

private theorem grid_distance {n : ℕ} (hn : 0 < n) (i : GridIndex n) (x : UnitInterval) :
    |(gridPoint i : ℝ) - (x : ℝ)| = |(n : ℝ) * (x : ℝ) - i.val| / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change |(i.val : ℝ) / n - (x : ℝ)| = _
  rw [← abs_neg ((i.val : ℝ) / n - (x : ℝ)), neg_sub,
      show (x : ℝ) - (i.val : ℝ) / n = ((n : ℝ) * (x : ℝ) - i.val) / n by
        field_simp, abs_div, abs_of_pos hn']

private theorem hat_close {n : ℕ} (hn : 0 < n) (i : GridIndex n) (x : UnitInterval)
    (h : hat i x ≠ 0) : |(gridPoint i : ℝ) - (x : ℝ)| < 1 / n := by
  rw [grid_distance hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_lt_div_iff_of_pos_right hn').mpr
  by_contra! hh
  exact h (max_eq_left (sub_nonpos.mpr hh))

private theorem hat_sum {n : ℕ} (hn : 0 < n) (x : UnitInterval) :
    (∑ i : GridIndex n, hat i x) = 1 ∧
      (∑ i : GridIndex n, (gridPoint i : ℝ) * hat i x) = (x : ℝ) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let r : ℝ := (n : ℝ) * (x : ℝ)
  have hr : 0 ≤ r := mul_nonneg hn'.le x.2.1
  have hr' : r ≤ n := mul_le_of_le_one_right hn'.le x.2.2
  let k := min ⌊r⌋₊ (n - 1)
  have hklt : k < n := (min_le_right _ _).trans_lt (Nat.sub_lt hn Nat.one_pos)
  let i : GridIndex n := ⟨k, hklt.trans (Nat.lt_succ_self _)⟩
  let j : GridIndex n := ⟨k + 1, Nat.succ_lt_succ hklt⟩
  have hij : i ≠ j := by
    intro h
    have he : k = k + 1 := congrArg Fin.val h
    omega
  have hk₀ : (k : ℝ) ≤ r := by
    have hle : k ≤ ⌊r⌋₊ := min_le_left _ _
    exact (show (k : ℝ) ≤ (⌊r⌋₊ : ℕ) by exact_mod_cast hle).trans (Nat.floor_le hr)
  have hk₁ : r ≤ (k : ℝ) + 1 := by
    by_cases hh : ⌊r⌋₊ ≤ n - 1
    · simpa [k, min_eq_left hh] using (Nat.lt_floor_add_one r).le
    · have hkn : n - 1 + 1 = n := by omega
      have hc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkn
      simpa [k, min_eq_right (le_of_not_ge hh), hc] using hr'
  have hw (f : GridIndex n → ℝ) :
      (∑ l, f l * hat l x) = f i * (1 - (r - k)) + f j * (r - k) := by
    have hterm (l : GridIndex n) : hat l x =
        (if l = i then 1 - (r - k) else 0) + (if l = j then r - k else 0) := by
      by_cases hi : l = i
      · subst l
        simp only [if_pos rfl, if_neg hij, add_zero, hat, if_true]
        change max 0 (1 - |r - k|) = _
        rw [abs_of_nonneg (sub_nonneg.mpr hk₀), max_eq_right (by linarith)]
      · by_cases hj : l = j
        · subst l
          simp only [if_neg hi, if_pos rfl, zero_add, hat]
          change max 0 (1 - |r - ((k + 1 : ℕ) : ℝ)|) = _
          push_cast
          rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
          ring
        · simp only [if_neg hi, if_neg hj, add_zero, hat]
          apply max_eq_left
          apply sub_nonpos.mpr
          have hi' : l.val ≠ k := fun hh => hi (Fin.ext hh)
          have hj' : l.val ≠ k + 1 := fun hh => hj (Fin.ext hh)
          change 1 ≤ |r - (l.val : ℝ)|
          by_cases hl : l.val < k
          · have hl' : (l.val : ℝ) + 1 ≤ (k : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hl
            exact le_trans (by linarith) (le_abs_self _)
          · have hl' : (k : ℝ) + 1 + 1 ≤ (l.val : ℝ) := by
              have : k + 1 + 1 ≤ l.val := by omega
              exact_mod_cast this
            exact le_trans (by linarith) (neg_le_abs _)
    simp_rw [hterm, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    simp
  constructor
  · simpa using hw (fun _ => (1 : ℝ))
  · rw [hw]
    change (k : ℝ) / n * (1 - (r - k)) +
      ((k + 1 : ℕ) : ℝ) / n * (r - k) = _
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hn'.ne']
    dsimp [r]
    ring

private theorem hat_at_node {n : ℕ} (hn : 0 < n) (i j : GridIndex n) (h : hat i (gridPoint j) ≠ 0) :
    i = j := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hh : |(j.val : ℝ) - i.val| < 1 := by
    have hx : (n : ℝ) * (gridPoint j : ℝ) = j.val := by
      change (n : ℝ) * ((j.val : ℝ) / n) = _
      field_simp
    by_contra! hc
    exact h (by unfold hat; rw [hx, max_eq_left (sub_nonpos.mpr hc)])
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · have hh' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hlt
    have := (abs_lt.mp hh).2
    linarith
  · exact he
  · have hh' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hgt
    have := (abs_lt.mp hh).1
    linarith

def likelihood (t : Bool) (x : UnitInterval) : ℝ :=
  if t then (x : ℝ) else 1 - (x : ℝ)

private theorem likelihood_nonneg (t : Bool) (x : UnitInterval) : 0 ≤ likelihood t x := by
  cases t
  · exact sub_nonneg.mpr x.2.2
  · exact x.2.1

def kernel {n : ℕ} (t : Bool) (i : GridIndex n) (x : UnitInterval) : ℝ :=
  if likelihood t x = 0 then hat i x else likelihood t (gridPoint i) * hat i x / likelihood t x

private theorem kernel_measurable {n : ℕ} (t : Bool) (i : GridIndex n) :
    Measurable (kernel t i) := by
  have hl : Continuous (likelihood t) := by
    cases t
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_subtype_val
  unfold kernel
  exact (hat_continuous i).measurable.ite
    (measurableSet_eq_fun hl.measurable measurable_const)
    ((measurable_const.mul (hat_continuous i).measurable).div hl.measurable)

private theorem likelihood_hat_sum {n : ℕ} (hn : 0 < n) (t : Bool) (x : UnitInterval) :
    ∑ i : GridIndex n, likelihood t (gridPoint i) * hat i x = likelihood t x := by
  cases t
  · simp only [likelihood, Bool.false_eq_true, ↓reduceIte, sub_mul, one_mul,
      Finset.sum_sub_distrib, (hat_sum hn x).1, (hat_sum hn x).2]
  · exact (hat_sum hn x).2

private theorem kernel_nonneg {n : ℕ} (t : Bool) (i : GridIndex n) (x : UnitInterval) :
    0 ≤ kernel t i x := by
  unfold kernel
  split_ifs
  · exact hat_nonneg i x
  · exact div_nonneg (mul_nonneg (likelihood_nonneg t _) (hat_nonneg i x))
      (likelihood_nonneg t x)

private theorem kernel_sum {n : ℕ} (hn : 0 < n) (t : Bool) (x : UnitInterval) :
    ∑ i : GridIndex n, kernel t i x = 1 := by
  by_cases hx : likelihood t x = 0
  · simp only [kernel, if_pos hx, (hat_sum hn x).1]
  · simp only [kernel, if_neg hx]
    rw [← Finset.sum_div, likelihood_hat_sum hn, div_self hx]

private theorem kernel_le_one {n : ℕ} (hn : 0 < n) (t : Bool) (i : GridIndex n)
    (x : UnitInterval) : kernel t i x ≤ 1 :=
  (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => kernel_nonneg t j x)
    (Finset.mem_univ i)).trans_eq (kernel_sum hn t x)

private theorem kernel_times_likelihood {n : ℕ} (hn : 0 < n) (t : Bool)
    (i : GridIndex n) (x : UnitInterval) :
    likelihood t x * kernel t i x = likelihood t (gridPoint i) * hat i x := by
  by_cases hx : likelihood t x = 0
  · rw [hx, zero_mul]
    symm
    apply le_antisymm _ (mul_nonneg (likelihood_nonneg t _) (hat_nonneg i x))
    exact (Finset.single_le_sum
      (fun j (_ : j ∈ Finset.univ) => mul_nonneg (likelihood_nonneg t _) (hat_nonneg j x))
      (Finset.mem_univ i)).trans_eq ((likelihood_hat_sum hn t x).trans hx)
  · simp only [kernel, if_neg hx]
    field_simp

private theorem hat_ne_zero_of_kernel {n : ℕ} {t : Bool} {i : GridIndex n} {x : UnitInterval}
    (h : kernel t i x ≠ 0) : hat i x ≠ 0 := by
  contrapose! h
  simp [kernel, h]

end
end FE233

namespace FE233

noncomputable section

private theorem integrable_unit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (h₀ : ∀ z, 0 ≤ f z)
    (h₁ : ∀ z, f z ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (h₀ z)] using h₁ z)

private theorem kernel_integrable {μ : ProbabilityMeasure Outcome} {n : ℕ}
    (hn : 0 < n) (t : Bool) (i : GridIndex n) (a : Bool) :
    Integrable (fun z => kernel t i (belief a z)) (μ : Measure Outcome) :=
  integrable_unit ((kernel_measurable t i).comp (continuous_belief a).measurable)
    (fun _ => kernel_nonneg t i _) (fun _ => kernel_le_one hn t i _)

private def jointKernel {n : ℕ} (q : Atom n) (z : Outcome) : ℝ :=
  if z.1 = q.1 then kernel q.1 q.2.1 z.2.1 * kernel q.1 q.2.2 z.2.2 else 0

private theorem jointKernel_nonneg {n : ℕ} (q : Atom n) (z : Outcome) :
    0 ≤ jointKernel q z := by
  unfold jointKernel
  split_ifs
  · exact mul_nonneg (kernel_nonneg _ _ _) (kernel_nonneg _ _ _)
  · exact le_rfl

private theorem jointKernel_integrable {μ : ProbabilityMeasure Outcome} {n : ℕ}
    (hn : 0 < n) (q : Atom n) :
    Integrable (jointKernel q) (μ : Measure Outcome) := by
  refine integrable_unit ?_ (jointKernel_nonneg q) ?_
  · exact (((kernel_measurable q.1 q.2.1).comp (continuous_belief false).measurable).mul
      ((kernel_measurable q.1 q.2.2).comp (continuous_belief true).measurable)).ite
        (measurable_fst (measurableSet_singleton q.1)) measurable_const
  · intro z
    unfold jointKernel
    split_ifs
    · exact (mul_le_mul_of_nonneg_left (kernel_le_one hn _ _ _) (kernel_nonneg _ _ _)).trans
        (by simpa using kernel_le_one hn q.1 q.2.1 z.2.1)
    · norm_num

private theorem kernel_marginal {n : ℕ} (hn : 0 < n) (z : Outcome) (a : Bool)
    (f : Bool → GridIndex n → ℝ) :
    (∑ q : Atom n, f q.1 (index a q) * jointKernel q z) =
      ∑ i : GridIndex n, f z.1 i * kernel z.1 i (belief a z) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z.1]
  · simp only [jointKernel, if_pos rfl]
    rw [Fintype.sum_prod_type]
    cases a
    · simp only [index, Bool.false_eq_true, ↓reduceIte, belief, ← mul_assoc, ← Finset.mul_sum,
        kernel_sum hn, mul_one]
    · simp only [index, if_true, belief]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      calc
        (∑ i : GridIndex n, f z.1 j * (kernel z.1 i z.2.1 * kernel z.1 j z.2.2)) =
            ∑ i : GridIndex n, (f z.1 j * kernel z.1 j z.2.2) * kernel z.1 i z.2.1 :=
          Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [← Finset.mul_sum, kernel_sum hn, mul_one]
  · intro t _ ht
    simp [jointKernel, Ne.symm ht]
  · simp

private theorem jointKernel_sum {n : ℕ} (hn : 0 < n) (z : Outcome) :
    ∑ q : Atom n, jointKernel q z = 1 := by
  simpa [kernel_sum hn] using kernel_marginal hn z false (fun _ _ => 1)

def roundedWeights (n : ℕ) (μ : ProbabilityMeasure Outcome) (q : Atom n) : ℝ :=
  ∫ z, jointKernel q z ∂(μ : Measure Outcome)

private theorem rounded_sum {n : ℕ} (hn : 0 < n) (μ : ProbabilityMeasure Outcome)
    (f : Atom n → ℝ) :
    (∑ q, f q * roundedWeights n μ q) =
      ∫ z, ∑ q, f q * jointKernel q z ∂(μ : Measure Outcome) := by
  rw [integral_finsetSum Finset.univ (fun q _ =>
    (jointKernel_integrable (μ := μ) hn q).const_mul (f q))]
  simp only [roundedWeights, integral_const_mul]

private theorem kernel_calibrated {μ : ProbabilityMeasure Outcome} {a : Bool}
    (h : Calibrated μ a) {n : ℕ} (hn : 0 < n) (t : Bool) (i : GridIndex n) :
    (∫ z, (if z.1 = t then kernel t i (belief a z) else 0) ∂(μ : Measure Outcome)) =
      likelihood t (gridPoint i) * ∫ z, hat i (belief a z) ∂(μ : Measure Outcome) := by
  let g : UnitInterval → ℝ := kernel t i
  have ht := calibrated_test h (kernel_measurable t i) (kernel_nonneg t i)
  have hswitch : (∫ z, (if z.1 = t then g (belief a z) else 0) ∂(μ : Measure Outcome)) =
      ∫ z, likelihood t (belief a z) * g (belief a z) ∂(μ : Measure Outcome) := by
    cases t
    · have hg : Integrable (fun z => g (belief a z)) (μ : Measure Outcome) :=
        kernel_integrable hn false i a
      have hs : Integrable (fun z => stateValue z.1 * g (belief a z)) (μ : Measure Outcome) :=
        integrable_unit
          ((continuous_stateValue.measurable.comp (measurable_fst : Measurable (Prod.fst : Outcome → Bool))).mul
            ((kernel_measurable false i).comp (continuous_belief a).measurable))
          (fun z => mul_nonneg (stateValue_nonneg z.1) (kernel_nonneg _ _ _))
          (fun z => calc
            stateValue z.1 * g (belief a z) ≤ stateValue z.1 * 1 :=
              mul_le_mul_of_nonneg_left (kernel_le_one hn false i _) (stateValue_nonneg _)
            _ ≤ 1 := by simpa using stateValue_le_one z.1)
      have hx : Integrable (fun z => (belief a z : ℝ) * g (belief a z)) (μ : Measure Outcome) :=
        integrable_unit ((continuous_belief_real a).measurable.mul
            ((kernel_measurable false i).comp (continuous_belief a).measurable))
          (fun z => mul_nonneg (belief a z).2.1 (kernel_nonneg _ _ _))
          (fun z => calc
            (belief a z : ℝ) * g (belief a z) ≤ (belief a z : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (kernel_le_one hn false i _) (belief a z).2.1
            _ ≤ 1 := by simpa using (belief a z).2.2)
      have he : ∀ z : Outcome, (if z.1 = false then g (belief a z) else 0) =
          g (belief a z) - stateValue z.1 * g (belief a z) := by
        intro ⟨t, x, y⟩
        cases t <;> simp [stateValue]
      simp_rw [he, show ∀ z : Outcome, likelihood false (belief a z) * g (belief a z) =
        g (belief a z) - (belief a z : ℝ) * g (belief a z) from fun z => by
          simp [likelihood, sub_mul]]
      rw [integral_sub hg hs, integral_sub hg hx, ht]
    · have he : ∀ z : Outcome, (if z.1 = true then g (belief a z) else 0) =
          stateValue z.1 * g (belief a z) := by
        intro ⟨t, x, y⟩
        cases t <;> simp [stateValue]
      simpa only [he, likelihood, if_true] using ht
  change (∫ z, if z.1 = t then g (belief a z) else 0 ∂(μ : Measure Outcome)) = _
  rw [hswitch]
  simp_rw [g, kernel_times_likelihood hn, integral_const_mul]

private theorem rounded_feasible {n : ℕ} (hn : 0 < n) {p : ℝ}
    {μ : ProbabilityMeasure Outcome} (hμ : Feasible p μ) :
    GridFeasible p (roundedWeights n μ) := by
  refine grid_feasible_of_conditions hn (fun q => integral_nonneg (jointKernel_nonneg q))
    ?_ ?_ ?_
  · have h := rounded_sum hn μ (fun _ => 1)
    simpa [jointKernel_sum hn, integral_const] using h
  · rw [rounded_sum hn μ (fun q => stateValue q.1)]
    simp_rw [kernel_marginal hn _ false (fun t _ => stateValue t), ← Finset.mul_sum,
      kernel_sum hn, mul_one]
    exact hμ.1
  · intro a i
    let f : Bool → GridIndex n → ℝ :=
      fun t j => if j = i then stateValue t - (gridPoint i : ℝ) else 0
    have hf (q : Atom n) : (if index a q = i then
        (stateValue q.1 - (gridPoint i : ℝ)) * roundedWeights n μ q else 0) =
        f q.1 (index a q) * roundedWeights n μ q := by
      simp only [f, ite_mul, zero_mul]
    simp_rw [hf]
    rw [rounded_sum hn μ (fun q => f q.1 (index a q))]
    simp_rw [kernel_marginal hn _ a f]
    have hsum (z : Outcome) : ∑ j, f z.1 j * kernel z.1 j (belief a z) =
        (stateValue z.1 - (gridPoint i : ℝ)) * kernel z.1 i (belief a z) := by
      simp [f, ite_mul]
    simp_rw [hsum]
    let C := (gridPoint i : ℝ)
    let H (t : Bool) (z : Outcome) := if z.1 = t then kernel t i (belief a z) else 0
    have hsplit (z : Outcome) : (stateValue z.1 - C) * kernel z.1 i (belief a z) =
        (1 - C) * H true z - C * H false z := by
      rcases z with ⟨t, x, y⟩
      cases t <;> simp [H, stateValue]
    have hH (t : Bool) : Integrable (H t) (μ : Measure Outcome) := by
      apply integrable_unit
      · exact ((kernel_measurable t i).comp (continuous_belief a).measurable).ite
          (measurable_fst (measurableSet_singleton t)) measurable_const
      · intro z
        unfold H
        split_ifs
        · exact kernel_nonneg _ _ _
        · exact le_rfl
      · intro z
        unfold H
        split_ifs
        · exact kernel_le_one hn _ _ _
        · norm_num
    have hcal (t : Bool) : (∫ z, H t z ∂(μ : Measure Outcome)) =
        likelihood t (gridPoint i) * ∫ z, hat i (belief a z) ∂(μ : Measure Outcome) :=
      kernel_calibrated (hμ.2 a) hn t i
    calc
      _ = ∫ z, (1 - C) * H true z - C * H false z ∂(μ : Measure Outcome) :=
        integral_congr_ae (ae_of_all _ hsplit)
      _ = 0 := by
        rw [integral_sub (f := fun z => (1 - C) * H true z)
          (g := fun z => C * H false z) ((hH true).const_mul _) ((hH false).const_mul _),
          integral_const_mul, integral_const_mul, hcal true, hcal false]
        change (1 - C) * (C * _) - C * ((1 - C) * _) = 0
        ring

private def roundedPayoff (n : ℕ) (α : ℝ) (z : Outcome) : ℝ :=
  ∑ q : Atom n, polarization α (gridPoint q.2.1) (gridPoint q.2.2) * jointKernel q z

private theorem roundedPayoff_integrable {n : ℕ} (hn : 0 < n)
    (μ : ProbabilityMeasure Outcome) (α : ℝ) :
    Integrable (roundedPayoff n α) (μ : Measure Outcome) :=
  integrable_finsetSum Finset.univ fun q _ =>
    (jointKernel_integrable (μ := μ) hn q).const_mul _

private theorem roundedPayoff_error {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 2 < α) (z : Outcome) :
    polarization α z.2.1 z.2.2 ≤ roundedPayoff n α z + 2 * α / n := by
  have hα₀ : 0 ≤ α := by linarith
  have hpos (q : Atom n) (hq : jointKernel q z ≠ 0) :
      kernel q.1 q.2.1 z.2.1 ≠ 0 ∧ kernel q.1 q.2.2 z.2.2 ≠ 0 := by
    by_cases he : z.1 = q.1
    · rw [jointKernel, if_pos he] at hq
      exact ⟨fun h => hq (by simp [h]), fun h => hq (by simp [h])⟩
    · exact (hq (by simp [jointKernel, he])).elim
  have hterm (q : Atom n) :
      polarization α z.2.1 z.2.2 * jointKernel q z ≤
        (polarization α (gridPoint q.2.1) (gridPoint q.2.2) + 2 * α / n) * jointKernel q z := by
    by_cases hq : jointKernel q z = 0
    · simp [hq]
    apply mul_le_mul_of_nonneg_right _ (jointKernel_nonneg q z)
    have hx := (hat_close hn _ _ (hat_ne_zero_of_kernel (hpos q hq).1)).le
    have hy := (hat_close hn _ _ (hat_ne_zero_of_kernel (hpos q hq).2)).le
    rw [abs_sub_comm] at hx hy
    have h := (le_abs_self _).trans (polarization_error α hα
      z.2.1 z.2.2 (gridPoint q.2.1) (gridPoint q.2.2))
    have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add hx hy) hα₀)
    rw [← add_div] at h'
    have hid : α * ((1 + 1) / (n : ℝ)) = 2 * α / n := by ring
    linarith [h'.trans_eq hid]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Atom n))) (fun q _ => hterm q)
  simpa only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, jointKernel_sum hn,
    mul_one, roundedPayoff] using h

set_option maxHeartbeats 800000 in
private theorem grid_approximation {n : ℕ} (hn : 0 < n) {p α : ℝ} (hα : 2 < α)
    {μ : ProbabilityMeasure Outcome} (hμ : Feasible p μ) :
    value μ α ≤ L n p α + 2 * α / n := by
  let error : ℝ := 2 * α / n
  let payoff : Outcome → ℝ := fun z => polarization α (belief false z) (belief true z)
  have hα₀ : 0 < α := by linarith
  have hPayoff : Continuous payoff := payoff_continuous α hα₀
  have hInt : Integrable payoff (μ : Measure Outcome) :=
    hPayoff.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRounded : Integrable (roundedPayoff n α) (μ : Measure Outcome) :=
    roundedPayoff_integrable hn μ α
  have hConst : Integrable (fun _ : Outcome => error) (μ : Measure Outcome) :=
    integrable_const error
  have hw : GridFeasible p (roundedWeights n μ) := rounded_feasible hn hμ
  have hgrid : gridPayoff α (roundedWeights n μ) ≤ L n p α := grid_le_L hw
  have he : gridPayoff α (roundedWeights n μ) =
      ∫ z, roundedPayoff n α z ∂(μ : Measure Outcome) := rounded_sum hn μ _
  calc
    value μ α = ∫ z, payoff z ∂(μ : Measure Outcome) := rfl
    _ ≤ ∫ z, roundedPayoff n α z + error ∂(μ : Measure Outcome) :=
      integral_mono (f := payoff) (g := fun z => roundedPayoff n α z + error)
        hInt (hRounded.add hConst) (fun z => roundedPayoff_error hn hα z)
    _ = (∫ z, roundedPayoff n α z ∂(μ : Measure Outcome)) + error := by
      rw [integral_add (f := roundedPayoff n α) (g := fun _ => error) hRounded hConst]
      simp
    _ ≤ L n p α + error := by rw [← he]; exact add_le_add hgrid le_rfl

private theorem roundedPayoff_at_nodes {n : ℕ} (hn : 0 < n)
    (α : ℝ) (t : Bool) (i j : GridIndex n) :
    roundedPayoff n α (gridOutcome (t, i, j)) =
      polarization α (gridPoint i) (gridPoint j) := by
  let z := gridOutcome (t, i, j)
  let x := polarization α (gridPoint i) (gridPoint j)
  have hx (q : Atom n) : polarization α (gridPoint q.2.1) (gridPoint q.2.2) *
      jointKernel q z = x * jointKernel q z := by
    by_cases hq : jointKernel q z = 0
    · simp [hq]
    have ht : z.1 = q.1 := by by_contra h; exact hq (if_neg h)
    have he : jointKernel q z =
        kernel q.1 q.2.1 (gridPoint i) * kernel q.1 q.2.2 (gridPoint j) := if_pos ht
    rw [he] at hq
    have hi : q.2.1 = i := hat_at_node hn _ _ (hat_ne_zero_of_kernel (left_ne_zero_of_mul hq))
    have hj : q.2.2 = j := hat_at_node hn _ _ (hat_ne_zero_of_kernel (right_ne_zero_of_mul hq))
    simp [hi, hj, x]
  change roundedPayoff n α z = x
  simp only [roundedPayoff, hx, ← Finset.mul_sum, jointKernel_sum hn, mul_one]

private def doubleIndex {n : ℕ} (i : GridIndex n) : GridIndex (2 * n) :=
  ⟨2 * i.val, by omega⟩

private theorem gridPoint_double {n : ℕ} (hn : 0 < n) (i : GridIndex n) :
    gridPoint (doubleIndex i) = gridPoint i := by
  apply Subtype.ext
  change ((2 * i.val : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = (i.val : ℝ) / (n : ℝ)
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

private theorem L_double {n : ℕ} (hn : 0 < n) {p α : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hα : 0 < α) : L n p α ≤ L (2 * n) p α := by
  obtain ⟨w, hw, hv⟩ := grid_maximizer hn hp₀ hp₁ hα
  let μ := gridLaw w hw
  have hm := gridLaw_feasible hn hw
  have hd : 0 < 2 * n := by omega
  have hR := grid_le_L (α := α) (rounded_feasible hd hm)
  have hs : gridPayoff α (roundedWeights (2 * n) μ) = value μ α := by
    rw [show gridPayoff α (roundedWeights (2 * n) μ) =
      (∫ z, roundedPayoff (2 * n) α z ∂(μ : Measure Outcome)) from rounded_sum hd μ _]
    rw [show μ = gridLaw w hw from rfl, gridLaw_value, gridLaw_integral]
    unfold gridPayoff
    apply Finset.sum_congr rfl
    intro q _
    have hh := roundedPayoff_at_nodes hd α q.1 (doubleIndex q.2.1) (doubleIndex q.2.2)
    unfold gridOutcome at hh
    simp only [gridPoint_double hn] at hh
    exact congrArg (· * w q) hh
  rw [hs, show μ = gridLaw w hw from rfl, gridLaw_value, hv] at hR
  exact hR

end
end FE233

namespace FE233

noncomputable section

private theorem gridPoint_one_cases (i : GridIndex 1) :
    (gridPoint i : ℝ) = 0 ∨ (gridPoint i : ℝ) = 1 := by
  have hi : i.val = 0 ∨ i.val = 1 := by omega
  simpa [gridPoint] using hi

private theorem binary_grid_value {p α : ℝ} (hα : 0 < α)
    {w : Atom 1 → ℝ} (hw : GridFeasible p w) : gridPayoff α w = 0 := by
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq : w q = 0
  · simp [hq]
  have hcoord (a : Bool) : stateValue q.1 = (gridPoint (index a q) : ℝ) := by
    let i := index a q
    let x := (gridPoint i : ℝ)
    let f : Atom 1 → ℝ := fun r => if index a r = i then (stateValue r.1 - x) * w r else 0
    have hsum : ∑ r, f r = 0 := grid_agent (by decide) hw a i
    have he : f q = (stateValue q.1 - x) * w q := if_pos rfl
    have hz : f q = 0 := by
      rcases gridPoint_one_cases i with h₀ | h₁
      · have hf (r : Atom 1) : 0 ≤ f r := by
          unfold f
          split_ifs
          · exact mul_nonneg (by rw [show x = 0 from h₀, sub_zero]; exact stateValue_nonneg _) (hw.1 r)
          · exact le_rfl
        exact le_antisymm ((Finset.single_le_sum (fun r (_ : r ∈ Finset.univ) => hf r)
          (Finset.mem_univ q)).trans_eq hsum) (hf q)
      · have hf (r : Atom 1) : f r ≤ 0 := by
          unfold f
          split_ifs
          · exact mul_nonpos_of_nonpos_of_nonneg
              (by rw [show x = 1 from h₁]; exact sub_nonpos.mpr (stateValue_le_one _)) (hw.1 r)
          · exact le_rfl
        have hh := Finset.single_le_sum (f := fun r => -f r)
          (fun r (_ : r ∈ Finset.univ) => neg_nonneg.mpr (hf r)) (Finset.mem_univ q)
        rw [Finset.sum_neg_distrib, hsum, neg_zero] at hh
        exact le_antisymm (hf q) (neg_nonpos.mp hh)
    rw [he] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hq)
  have hxy : (gridPoint q.2.1 : ℝ) = (gridPoint q.2.2 : ℝ) :=
    (hcoord false).symm.trans (hcoord true)
  simp [polarization, hxy, Real.zero_rpow hα.ne']

private theorem L_one {p α : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hα : 0 < α) :
    L 1 p α = 0 := by
  obtain ⟨w, hw, he⟩ := grid_maximizer Nat.one_pos hp₀ hp₁ hα
  rw [← he, binary_grid_value hα hw]

def dyadicTerm (p α : ℝ) (m : ℕ) : ℝ :=
  L (2 ^ (m + 1)) p α - L (2 ^ m) p α

def seriesValue (p α : ℝ) : ℝ :=
  ∑' m : ℕ, dyadicTerm p α m

private theorem dyadic_nonneg {p α : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hα : 0 < α) (m : ℕ) :
    0 ≤ dyadicTerm p α m := by
  unfold dyadicTerm
  rw [sub_nonneg, pow_succ']
  exact L_double (by positivity) hp₀ hp₁ hα

private theorem dyadic_partial {p α : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hα : 0 < α)
    (M : ℕ) : ∑ m ∈ Finset.range M, dyadicTerm p α m = L (2 ^ M) p α := by
  induction M with
  | zero => simp [L_one hp₀ hp₁ hα]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    unfold dyadicTerm
    ring

private theorem error_tendsto (α : ℝ) :
    Tendsto (fun M : ℕ => 2 * α / ((2 ^ M : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul (2 * α)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, inv_pow, mul_zero] using h

/-- The explicit dyadic series gives the sharp value and its certified truncation error.
A weak cluster point of the finite maximizing laws gives an attaining experiment. -/
theorem resolution (p α : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) (_hp : p ≠ 1 / 2) (hα : 2 < α) :
    ∃ μs : ℕ → ProbabilityMeasure Outcome,
      (∀ m : ℕ, ∃ w : Atom (2 ^ m) → ℝ, ∃ hw : GridFeasible p w,
        μs m = gridLaw w hw ∧ gridPayoff α w = L (2 ^ m) p α) ∧
      ∃ μ : ProbabilityMeasure Outcome,
        MapClusterPt μ atTop μs ∧
        HasPrior (μ : Measure Outcome) Prod.fst p ∧
        (∀ a : Bool, IsPosterior (μ : Measure Outcome) Prod.fst (belief a) (belief a)) ∧
        value μ α = seriesValue p α ∧
        HasSum (dyadicTerm p α) (seriesValue p α) ∧
        (∀ m : ℕ, 0 ≤ dyadicTerm p α m) ∧
        (∀ M : ℕ, let truncation := ∑ m ∈ Finset.range M, dyadicTerm p α m
          truncation = L (2 ^ M) p α ∧
            0 ≤ seriesValue p α - truncation ∧
              seriesValue p α - truncation ≤ 2 * α / ((2 ^ M : ℕ) : ℝ)) ∧
        (∀ (Ω : Type*) (S₁ : Type*) (S₂ : Type*)
          [MeasurableSpace Ω] [MeasurableSpace S₁] [MeasurableSpace S₂]
          (ρ : ProbabilityMeasure Ω) (θ : Ω → Bool) (s₁ : Ω → S₁) (s₂ : Ω → S₂)
          (X₁ X₂ : Ω → UnitInterval), Measurable θ → Measurable s₁ → Measurable s₂ →
          HasPrior (ρ : Measure Ω) θ p →
          IsPosterior (ρ : Measure Ω) θ s₁ X₁ → IsPosterior (ρ : Measure Ω) θ s₂ X₂ →
          expectedPolarization (ρ : Measure Ω) X₁ X₂ α ≤ seriesValue p α) := by
  have hα₀ : 0 < α := by linarith
  have hn (m : ℕ) : 0 < (2 : ℕ) ^ m := by positivity
  choose w hw hval using fun m => grid_maximizer (hn m) hp₀.le hp₁.le hα₀
  let μs (m : ℕ) : ProbabilityMeasure Outcome := gridLaw (w m) (hw m)
  have hμs (m : ℕ) : Feasible p (μs m) := gridLaw_feasible (hn m) (hw m)
  have hμv (m : ℕ) : value (μs m) α = L (2 ^ m) p α := (gridLaw_value (hw m)).trans (hval m)
  let F := {μ : ProbabilityMeasure Outcome | Feasible p μ}
  have hF : IsCompact F := (feasible_closed p).isCompact
  obtain ⟨μmax, hmaxF, hmax⟩ := hF.exists_isMaxOn ⟨μs 0, hμs 0⟩ (continuous_value α hα₀).continuousOn
  have hub (m : ℕ) : L (2 ^ m) p α ≤ value μmax α := by
    rw [← hμv]
    exact hmax (hμs m)
  have hlb (m : ℕ) :
      value μmax α - 2 * α / ((2 ^ m : ℕ) : ℝ) ≤ L (2 ^ m) p α := by
    have h := grid_approximation (hn m) hα hmaxF
    linarith
  have hlim : Tendsto (fun m : ℕ => L (2 ^ m) p α) atTop (𝓝 (value μmax α)) := by
    have hlow : Tendsto (fun m : ℕ => value μmax α - 2 * α / ((2 ^ m : ℕ) : ℝ))
        atTop (𝓝 (value μmax α)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (error_tendsto α)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hlb hub
  have hOften : ∀ᶠ m : ℕ in atTop, μs m ∈ F := Eventually.of_forall hμs
  obtain ⟨μ, hμ, hcl⟩ := hF.exists_mapClusterPt_of_frequently
    (l := (atTop : Filter ℕ)) (f := μs) hOften.frequently
  have hvμ : value μ α = value μmax α := by
    have hc := hcl.continuousAt_comp (continuous_value α hα₀).continuousAt
    have ht : Tendsto ((fun ν : ProbabilityMeasure Outcome => value ν α) ∘ μs)
        atTop (𝓝 (value μmax α)) := by
      change Tendsto (fun m : ℕ => value (μs m) α) atTop (𝓝 (value μmax α))
      rw [show (fun m : ℕ => value (μs m) α) = (fun m : ℕ => L (2 ^ m) p α) from funext hμv]
      exact hlim
    exact eq_of_nhds_neBot (hc.clusterPt.mono ht).neBot
  have hsum : HasSum (dyadicTerm p α) (value μmax α) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (dyadic_nonneg hp₀.le hp₁.le hα₀)
      (value μmax α)).mpr
    have he : (fun M : ℕ => ∑ m ∈ Finset.range M, dyadicTerm p α m) =
        (fun M : ℕ => L (2 ^ M) p α) := funext (dyadic_partial hp₀.le hp₁.le hα₀)
    rw [he]
    exact hlim
  have hseries : seriesValue p α = value μmax α := hsum.tsum_eq
  have hfeas : Feasible p μ := hμ
  refine ⟨μs, fun m => ⟨w m, hw m, rfl, hval m⟩, μ, hcl, hfeas.1,
    (fun a => coordinate_posterior (hfeas.2 a)), hvμ.trans hseries.symm, hseries.symm ▸ hsum,
    dyadic_nonneg hp₀.le hp₁.le hα₀, ?_, ?_⟩
  · intro M
    dsimp
    rw [dyadic_partial hp₀.le hp₁.le hα₀, hseries]
    exact ⟨rfl, sub_nonneg.mpr (hub M), by linarith [hlb M]⟩
  · intro Ω S₁ S₂ _ _ _ ρ θ s₁ s₂ X₁ X₂ hθ hs₁ hs₂ hp h₁ h₂
    obtain ⟨ν, hν, hv⟩ := actual_law ρ θ s₁ s₂ X₁ X₂ hθ hs₁ hs₂ h₁ h₂ hp hα₀
    rw [← hv, hseries]
    exact hmax hν

end
end FE233

#print axioms FE233.resolution
