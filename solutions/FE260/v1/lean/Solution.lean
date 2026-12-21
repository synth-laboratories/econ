
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

-- Elaborate the analytic proofs sequentially to limit peak memory use.
set_option Elab.async false
-- Avoid retaining unused-variable and simplifier diagnostics across the long file.
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open MeasureTheory

namespace FE260

/-- The two estimates needed for the distant atom argument. Here `U θ z`
represents the initial functional evaluated on `(1-θ)m + θδ_z`, `M` is the
second moment of `m`, and `K` bounds its first absolute moment. -/
theorem zero_of_atom_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (he : ‖e‖ = 1) (U : ℝ → E → ℝ)
    {u M R C K : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hcut : ∀ (θ : ℝ) (z : E), 0 < θ → θ ≤ 1 →
      R ^ 2 < (1 - θ) * M + θ * ‖z‖ ^ 2 → U θ z = 0)
    (hvar : ∀ (θ : ℝ) (z : E), 0 < θ → θ ≤ 1 →
      |U θ z - u| ≤ θ * (C * (‖z‖ + K))) :
    u = 0 := by
  by_contra hu
  have hu' : 0 < |u| := abs_pos.mpr hu
  let A : ℝ := |R| + 1
  have hA : 0 < A := by
    dsimp [A]
    linarith [abs_nonneg R]
  have hR : R ^ 2 < A ^ 2 := by
    dsimp [A]
    nlinarith [sq_abs R, abs_nonneg R]
  let a : ℝ := max 1 (C * (A + K) / |u| + 1)
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha2 : C * (A + K) / |u| + 1 ≤ a := le_max_right _ _
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have haK : C * (A + K) < a * |u| := by
    apply (div_lt_iff₀ hu').mp
    linarith only [ha2]
  have hsq : 0 < a ^ 2 := pow_pos ha 2
  have hsq1 : 1 ≤ a ^ 2 := by
    nlinarith only [ha1, sq_nonneg (a - 1)]
  let θ : ℝ := 1 / a ^ 2
  have hθ : 0 < θ := div_pos zero_lt_one hsq
  have hθ1 : θ ≤ 1 := by
    apply (div_le_iff₀ hsq).mpr
    rw [one_mul]
    exact hsq1
  have hθeq : θ * a ^ 2 = 1 := div_mul_cancel₀ _ hsq.ne'
  let z : E := (a * A) • e
  have hz : ‖z‖ = a * A := by
    change ‖(a * A) • e‖ = a * A
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos ha hA), he, mul_one]
  have hmass : θ * ‖z‖ ^ 2 = A ^ 2 := by
    rw [hz, mul_pow, ← mul_assoc, hθeq, one_mul]
  have hout : R ^ 2 < (1 - θ) * M + θ * ‖z‖ ^ 2 := by
    rw [hmass]
    exact hR.trans_le (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hθ1) hM))
  have hb := hvar θ z hθ hθ1
  rw [hcut θ z hθ hθ1 hout, zero_sub, abs_neg, hz] at hb
  change |u| ≤ 1 / a ^ 2 * (C * (a * A + K)) at hb
  rw [div_mul_eq_mul_div, one_mul] at hb
  have hscaled : |u| * a ^ 2 ≤ C * (a * A + K) := (le_div_iff₀ hsq).mp hb
  have hK' : K ≤ a * K := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right ha1 hK)
  have hupper : |u| * a ^ 2 ≤ a * (C * (A + K)) := by
    calc
      |u| * a ^ 2 ≤ C * (a * A + K) := hscaled
      _ ≤ C * (a * A + a * K) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hK') hC
      _ = a * (C * (A + K)) := by ring
  have hlower : a * (C * (A + K)) < |u| * a ^ 2 := by
    calc
      a * (C * (A + K)) < a * (a * |u|) := mul_lt_mul_of_pos_left haK ha
      _ = |u| * a ^ 2 := by ring
  exact (not_lt_of_ge hupper) hlower

/-- An integral estimate which also works without a separate integrability
hypothesis on the dominated function. -/
theorem abs_integral_of_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hg : Integrable g μ) (h : ∀ x, |f x| ≤ g x) :
    |∫ x, f x ∂μ| ≤ ∫ x, g x ∂μ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg ?_ hg ?_
  · exact Filter.Eventually.of_forall fun x => norm_nonneg (f x)
  · exact Filter.Eventually.of_forall fun x => by
      change ‖f x‖ ≤ g x
      rw [Real.norm_eq_abs]
      exact h x

/-- The spatial Lipschitz estimate on the linear functional derivative
controls its average along a segment of probability laws. The probability
measure `ν` parametrizes the segment. -/
theorem mean_atom_bound
    {E T : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace T] (μ : Measure E) [IsProbabilityMeasure μ]
    (ν : Measure T) [IsProbabilityMeasure ν]
    (hm : Integrable (fun y : E => ‖y‖) μ)
    {C : ℝ} (hC : 0 ≤ C) (G : T → E → ℝ)
    (hG : ∀ t x y, |G t x - G t y| ≤ C * ‖x - y‖) (z : E) :
    |∫ t, (∫ y, G t z - G t y ∂μ) ∂ν| ≤ C * (‖z‖ + ∫ y, ‖y‖ ∂μ) := by
  have hi : Integrable (fun y : E => C * (‖z‖ + ‖y‖)) μ :=
    ((integrable_const (μ := μ) ‖z‖).add hm).const_mul C
  have ht : ∀ t : T, |∫ y, G t z - G t y ∂μ| ≤ C * (‖z‖ + ∫ y, ‖y‖ ∂μ) := by
    intro t
    calc
      |∫ y, G t z - G t y ∂μ| ≤ ∫ y, C * (‖z‖ + ‖y‖) ∂μ := by
        refine abs_integral_of_bound (f := fun y => G t z - G t y) hi ?_
        intro y
        exact (hG t z y).trans (mul_le_mul_of_nonneg_left (norm_sub_le z y) hC)
      _ = C * (‖z‖ + ∫ y, ‖y‖ ∂μ) := by
        rw [integral_const_mul, integral_add (integrable_const _) hm]
        simp [integral_const]
  have hν : Integrable (fun _ : T => C * (‖z‖ + ∫ y, ‖y‖ ∂μ)) ν :=
    integrable_const _
  simpa [integral_const] using
    (abs_integral_of_bound (f := fun t => ∫ y, G t z - G t y ∂μ) hν ht)

/-- The distant atom conclusion from the segment formula for a linear
functional derivative, specialized to mixtures with a Dirac mass. -/
theorem zero_of_atom_formula
    {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace T]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (ν : Measure T) [IsProbabilityMeasure ν]
    (hm : Integrable (fun y : E => ‖y‖) μ)
    (e : E) (he : ‖e‖ = 1) (U : ℝ → E → ℝ)
    {u R C : ℝ} (hC : 0 ≤ C)
    (hcut : ∀ (θ : ℝ) (z : E), 0 < θ → θ ≤ 1 →
      R ^ 2 < (1 - θ) * (∫ y, ‖y‖ ^ 2 ∂μ) + θ * ‖z‖ ^ 2 → U θ z = 0)
    (hformula : ∀ (θ : ℝ) (z : E), 0 < θ → θ ≤ 1 →
      ∃ G : T → E → ℝ,
        (∀ t x y, |G t x - G t y| ≤ C * ‖x - y‖) ∧
        U θ z - u = θ * (∫ t, (∫ y, G t z - G t y ∂μ) ∂ν)) :
    u = 0 := by
  refine zero_of_atom_bounds (u := u) (R := R) (M := ∫ y, ‖y‖ ^ 2 ∂μ)
    (K := ∫ y, ‖y‖ ∂μ) e he U ?_ hC ?_ hcut ?_
  · exact integral_nonneg fun y => sq_nonneg ‖y‖
  · exact integral_nonneg fun y => norm_nonneg y
  · intro θ z hθ hθ1
    obtain ⟨G, hG, hid⟩ := hformula θ z hθ hθ1
    rw [hid, abs_mul, abs_of_pos hθ]
    exact mul_le_mul_of_nonneg_left (mean_atom_bound μ ν hm hC G hG z) hθ.le




open scoped ENNReal Classical

noncomputable section

/-- Probability laws with finite second moment. The arguments below work
without imposing any additional topological regularity on the functional. -/
structure Law (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] where
  toMeasure : Measure E
  prob : IsProbabilityMeasure toMeasure
  second : Integrable (fun y : E => ‖y‖ ^ 2) toMeasure

namespace Law

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

instance (m : Law E) : IsProbabilityMeasure m.toMeasure := m.prob

def moment (m : Law E) : ℝ := ∫ y, ‖y‖ ^ 2 ∂m.toMeasure

theorem moment_nonneg (m : Law E) : 0 ≤ m.moment :=
  integral_nonneg fun y => sq_nonneg ‖y‖

/-- Outside the unit interval we use the first law, so this is a total
function of the real segment parameter. -/
def mix (m n : Law E) (a : ℝ) : Law E :=
  if ha : a ∈ Set.Icc (0 : ℝ) 1 then
    { toMeasure := ENNReal.ofReal (1 - a) • m.toMeasure +
        ENNReal.ofReal a • n.toMeasure
      prob := by
        constructor
        simp only [add_apply, smul_apply, measure_univ,
          smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr ha.2) ha.1,
          sub_add_cancel, ENNReal.ofReal_one]
      second := by
        apply Integrable.add_measure
        · exact m.second.smul_measure ENNReal.ofReal_ne_top
        · exact n.second.smul_measure ENNReal.ofReal_ne_top }
  else m

theorem integral_mix (m n : Law E) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (f : E → ℝ) (hm : Integrable f m.toMeasure) (hn : Integrable f n.toMeasure) :
    (∫ y, f y ∂(m.mix n a).toMeasure) =
      (1 - a) * (∫ y, f y ∂m.toMeasure) + a * (∫ y, f y ∂n.toMeasure) := by
  have he : (m.mix n a).toMeasure = ENNReal.ofReal (1 - a) • m.toMeasure +
      ENNReal.ofReal a • n.toMeasure := by
    simp only [mix, dite_eq_left ha]
  have hm' : Integrable f (ENNReal.ofReal (1 - a) • m.toMeasure) :=
    hm.smul_measure ENNReal.ofReal_ne_top
  have hn' : Integrable f (ENNReal.ofReal a • n.toMeasure) :=
    hn.smul_measure ENNReal.ofReal_ne_top
  rw [he, integral_add_measure hm' hn']
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2),
    ENNReal.toReal_ofReal ha.1, smul_eq_mul]

theorem moment_mix (m n : Law E) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (m.mix n a).moment = (1 - a) * m.moment + a * n.moment := by
  exact integral_mix m n a ha (fun y => ‖y‖ ^ 2) m.second n.second

variable [BorelSpace E]

theorem norm_integrable (m : Law E) : Integrable (fun y : E => ‖y‖) m.toMeasure := by
  have hi : Integrable (fun y : E => 1 + ‖y‖ ^ 2) m.toMeasure :=
    (integrable_const (μ := m.toMeasure) (1 : ℝ)).add m.second
  refine hi.mono' continuous_norm.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y => ?_
  change ‖‖y‖‖ ≤ 1 + ‖y‖ ^ 2
  rw [norm_norm]
  nlinarith only [sq_nonneg (‖y‖ - 1), sq_nonneg ‖y‖]

private theorem integrable_at_atom (z : E) (f : E → ℝ) :
    Integrable f (Measure.dirac z) := by
  have hc : Integrable (fun _ : E => f z) (Measure.dirac z) := integrable_const _
  refine hc.congr ?_
  change ∀ᵐ y ∂Measure.dirac z, f z = f y
  have hatom : ∀ᵐ y ∂Measure.dirac z, y = z := by
    rw [ae_dirac_iff]
    exact measurableSet_singleton z
  exact hatom.mono fun y hy => congrArg f hy.symm

def point (z : E) : Law E where
  toMeasure := Measure.dirac z
  prob := by infer_instance
  second := integrable_at_atom z (fun y => ‖y‖ ^ 2)

theorem integral_point (z : E) (f : E → ℝ) :
    (∫ y, f y ∂(point z).toMeasure) = f z := by
  simp [point]

theorem moment_mix_point (m : Law E) (z : E) (a : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (m.mix (point z) a).moment = (1 - a) * m.moment + a * ‖z‖ ^ 2 := by
  rw [moment_mix m (point z) a ha]
  have hz : (point z).moment = ‖z‖ ^ 2 := integral_point z (fun y => ‖y‖ ^ 2)
  rw [hz]

/-- Pairing a function against the difference of a mixture and its base law
cancels the additive normalization of a linear functional derivative. -/
theorem integral_mix_point_sub (m : Law E) (z : E) (a : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (f : E → ℝ) (hm : Integrable f m.toMeasure) :
    (∫ y, f y ∂(m.mix (point z) a).toMeasure) - (∫ y, f y ∂m.toMeasure) =
      a * (∫ y, f z - f y ∂m.toMeasure) := by
  have hp : Integrable f (point z).toMeasure := integrable_at_atom z f
  have hc : (∫ _ : E, f z ∂m.toMeasure) = f z := by simp [integral_const]
  rw [integral_mix m (point z) a ha f hm hp, integral_point z f,
    integral_sub (integrable_const (μ := m.toMeasure) (f z)) hm, hc]
  ring

private theorem sum_dirac_mass {ι : Type*} (X : ι → E) (s : Finset ι) :
    (∑ i ∈ s, Measure.dirac (X i)) Set.univ = (s.card : ℝ≥0∞) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_apply, ih]
    simp [hi, add_comm]

private theorem sum_dirac_integrable {ι : Type*} (X : ι → E) (f : E → ℝ)
    (s : Finset ι) : Integrable f (∑ i ∈ s, Measure.dirac (X i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (integrable_at_atom (X i) f).add_measure ih

private theorem integral_sum_dirac {ι : Type*} (X : ι → E) (f : E → ℝ)
    (s : Finset ι) :
    (∫ y, f y ∂(∑ i ∈ s, Measure.dirac (X i))) = ∑ i ∈ s, f (X i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add_measure (integrable_at_atom (X i) f)
      (sum_dirac_integrable X f s), ih]
    simp

/-- The empirical probability law with exactly `N` equally weighted atoms.
Repeated particle positions retain their multiplicities. -/
def empirical {N : ℕ} [NeZero N] (X : Fin N → E) : Law E where
  toMeasure := (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (X i)
  prob := by
    constructor
    have hn : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [smul_apply, smul_eq_mul, sum_dirac_mass,
      Finset.card_univ, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel hn (by simp)
  second := by
    have hn : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    exact (sum_dirac_integrable X (fun y => ‖y‖ ^ 2) Finset.univ).smul_measure
      (ENNReal.inv_ne_top.mpr hn)

theorem integral_empirical {N : ℕ} [NeZero N] (X : Fin N → E) (f : E → ℝ) :
    (∫ y, f y ∂(empirical X).toMeasure) = (N : ℝ)⁻¹ * ∑ i, f (X i) := by
  change (∫ y, f y ∂((N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (X i))) = _
  rw [integral_smul_measure, integral_sum_dirac X f Finset.univ]
  simp [smul_eq_mul]

theorem moment_empirical {N : ℕ} [NeZero N] (X : Fin N → E) :
    (empirical X).moment = (N : ℝ)⁻¹ * ∑ i, ‖X i‖ ^ 2 :=
  integral_empirical X (fun y => ‖y‖ ^ 2)

end Law

section FunctionalDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The linear derivative paired against `n - m` at the intermediate law. -/
def segmentPairing (G : Law E → E → ℝ) (m n : Law E) (a : ℝ) : ℝ :=
  (∫ y, G (m.mix n a) y ∂n.toMeasure) - (∫ y, G (m.mix n a) y ∂m.toMeasure)

/-- The segment-integral definition of a linear functional derivative.
It quantifies over all pairs of probability laws with finite second moment. -/
def HasLinearFunctionalDerivative (s : Law E → ℝ) (G : Law E → E → ℝ) : Prop :=
  ∀ m n : Law E, IntegrableOn (segmentPairing G m n) (Set.Icc (0 : ℝ) 1) ∧
    s n - s m = ∫ a in Set.Icc (0 : ℝ) 1, segmentPairing G m n a

/-- Pointwise boundedness of the spatial derivative in dual norm.
On Euclidean space this is the norm of the intrinsic gradient. -/
structure IntrinsicBound (G : Law E → E → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  spatial : ∀ m, Differentiable ℝ (G m)
  bound : ∀ m y, ‖fderiv ℝ (G m) y‖ ≤ C

variable {s : Law E → ℝ} {G : Law E → E → ℝ} {C R : ℝ}

theorem IntrinsicBound.lipschitz (hG : IntrinsicBound G C) (m : Law E) (x y : E) :
    |G m x - G m y| ≤ C * ‖x - y‖ := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hG.spatial m z) (fun z _ => hG.bound m z)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] using h

theorem IntrinsicBound.integrable (hG : IntrinsicBound G C) (m n : Law E) :
    Integrable (G m) n.toMeasure := by
  have hi : Integrable (fun y : E => C * ‖y‖ + |G m 0|) n.toMeasure :=
    (n.norm_integrable.const_mul C).add (integrable_const _)
  refine hi.mono' (hG.spatial m).continuous.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y => ?_
  change ‖G m y‖ ≤ C * ‖y‖ + |G m 0|
  rw [Real.norm_eq_abs]
  have hs := hG.lipschitz m y 0
  rw [sub_zero] at hs
  have ht := abs_add_le (G m y - G m 0) (G m 0)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add hs le_rfl)

/-- Derive the atom formula from the full two-law segment identity. -/
theorem HasLinearFunctionalDerivative.atom_formula
    (hs : HasLinearFunctionalDerivative s G) (hG : IntrinsicBound G C)
    (m : Law E) (z : E) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    s (m.mix (Law.point z) a) - s m =
      a * (∫ t in Set.Icc (0 : ℝ) 1, ∫ y,
        G (m.mix (m.mix (Law.point z) a) t) z -
        G (m.mix (m.mix (Law.point z) a) t) y ∂m.toMeasure) := by
  rw [(hs m (m.mix (Law.point z) a)).2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  exact Law.integral_mix_point_sub m z a ha
    (G (m.mix (m.mix (Law.point z) a) t)) (hG.integrable _ m)

/-- The all-law cutoff forces the entire initial functional to vanish under
uniform pointwise boundedness of its intrinsic derivative. -/
theorem zero_of_pointwise_intrinsic_bound [Nontrivial E]
    (hs : HasLinearFunctionalDerivative s G) (hG : IntrinsicBound G C)
    (hcut : ∀ m : Law E, R ^ 2 < m.moment → s m = 0) (m : Law E) :
    s m = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let e : E := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx'),
      inv_mul_cancel₀ hx'.ne']
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let _ : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Real.volume_Icc]
  refine zero_of_atom_formula (u := s m) (R := R) (C := C)
    m.toMeasure ν m.norm_integrable e he
    (fun a z => s (m.mix (Law.point z) a)) hG.nonneg ?_ ?_
  · intro a z ha h1 hout
    apply hcut (m.mix (Law.point z) a)
    rw [Law.moment_mix_point m z a ⟨ha.le, h1⟩]
    exact hout
  · intro a z ha h1
    refine ⟨fun t => G (m.mix (m.mix (Law.point z) a) t), ?_, ?_⟩
    · exact fun t u v => hG.lipschitz _ u v
    · exact hs.atom_formula hG m z a ⟨ha.le, h1⟩

theorem empirical_data_zero [Nontrivial E]
    (hs : HasLinearFunctionalDerivative s G) (hG : IntrinsicBound G C)
    (hcut : ∀ m : Law E, R ^ 2 < m.moment → s m = 0)
    {N : ℕ} [NeZero N] (X : Fin N → E) : s (Law.empirical X) = 0 :=
  zero_of_pointwise_intrinsic_bound hs hG hcut (Law.empirical X)

/-- Paths are indexed by the frozen trial state, time, and particle.
The differential equation uses the same trial at every intermediate time. -/
structure FrozenFamily {N : ℕ} (I : Set ℝ) (b : ℝ → ℝ → E → E)
    (T : ℝ) (X : Fin N → E) where
  path : ℝ → ℝ → Fin N → E
  terminal : ∀ r ∈ I, path r T = X
  ode : ∀ r ∈ I, ∀ τ ∈ Set.Icc 0 T, ∀ i : Fin N,
    HasDerivWithinAt (fun a => path r a i) (b τ r (path r τ i))
      (Set.Icc 0 T) τ

def IsNash {N : ℕ} [NeZero N] {I : Set ℝ} {b : ℝ → ℝ → E → E}
    {T : ℝ} {X : Fin N → E} (s₀ : Law E → ℝ) (F : FrozenFamily I b T X)
    (r : ℝ) : Prop :=
  r ∈ I ∧ r = s₀ (Law.empirical (F.path r 0))

/-- Once the initial functional vanishes, every feasible trial has response
zero, for every family of paths satisfying the frozen ODE. -/
theorem nash_iff_zero [Nontrivial E]
    (hs : HasLinearFunctionalDerivative s G) (hG : IntrinsicBound G C)
    (hcut : ∀ m : Law E, R ^ 2 < m.moment → s m = 0)
    {N : ℕ} [NeZero N] {I : Set ℝ} (hI : 0 ∈ I) {b : ℝ → ℝ → E → E}
    {T : ℝ} {X : Fin N → E} (F : FrozenFamily I b T X) (r : ℝ) :
    IsNash s F r ↔ r = 0 := by
  unfold IsNash
  rw [empirical_data_zero hs hG hcut (F.path r 0)]
  constructor
  · exact fun h => h.2
  · intro hr
    subst r
    exact ⟨hI, rfl⟩

/-- The null set is allowed to depend on the terminal time. -/
theorem nash_on_slice_iff_zero [Nontrivial E]
    (hs : HasLinearFunctionalDerivative s G) (hG : IntrinsicBound G C)
    (hcut : ∀ m : Law E, R ^ 2 < m.moment → s m = 0)
    {N : ℕ} [NeZero N] {I : Set ℝ} (hI : 0 ∈ I) {b : ℝ → ℝ → E → E}
    (T : ℝ) (F : ∀ X : Fin N → E, FrozenFamily I b T X)
    (v : ℝ → (Fin N → E) → ℝ) (μ : Measure (Fin N → E)) :
    (∀ᵐ X ∂μ, IsNash s (F X) (v T X)) ↔ (∀ᵐ X ∂μ, v T X = 0) := by
  constructor
  · intro h
    exact h.mono fun X hx => (nash_iff_zero hs hG hcut hI (F X) (v T X)).mp hx
  · intro h
    exact h.mono fun X hx => (nash_iff_zero hs hG hcut hI (F X) (v T X)).mpr hx

end FunctionalDerivative

/-- Algebra for the entropy test `a * p` with `a = exp (-c*t)` and
`p` a nondecreasing cutoff evaluated at
`A - (1+t) * (((1+T)*K)^2 + radius^2)`.
The scalar `q` is the radial pairing of position and entropy flux. -/
theorem damped_radial_test_nonpos
    {T t K c w radius q source p dp a : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hw : 0 ≤ w)
    (hq : |q| ≤ radius * (K * w)) (hs : source ≤ c * w)
    (hp : 0 ≤ p) (hdp : 0 ≤ dp) (ha : 0 ≤ a) :
    w * (a * (-c * p + dp * (-(((1 + T) * K) ^ 2 + radius ^ 2)))) +
      (a * dp) * (-2 * (1 + t) * q) + source * (a * p) ≤ 0 := by
  have hrad : -2 * (1 + t) * q ≤ (((1 + T) * K) ^ 2 + radius ^ 2) * w := by
    calc
      -2 * (1 + t) * q = (2 * (1 + t)) * (-q) := by ring
      _ ≤ (2 * (1 + t)) * (radius * (K * w)) :=
        mul_le_mul_of_nonneg_left ((neg_le_abs q).trans hq) (by linarith only [ht])
      _ ≤ (2 * (1 + T)) * (radius * (K * w)) :=
        mul_le_mul_of_nonneg_right (by linarith only [htT]) ((abs_nonneg q).trans hq)
      _ = (2 * ((1 + T) * K) * radius) * w := by ring
      _ ≤ (((1 + T) * K) ^ 2 + radius ^ 2) * w := by
        apply mul_le_mul_of_nonneg_right _ hw
        nlinarith only [sq_nonneg ((1 + T) * K - radius)]
  have h1 := mul_le_mul_of_nonneg_left hrad (mul_nonneg ha hdp)
  have h2 := mul_le_mul_of_nonneg_right hs (mul_nonneg ha hp)
  linarith only [h1, h2]

/-- Endpoint consequence of tested entropy inequalities. The countable
family of terminal tests covers the entire spatial domain. The integrand
`D` contains the time derivative, entropy flux, and source terms. -/
theorem zero_slice_of_tests
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : ℝ} {v : ℝ → X → ℝ} (φ D : ℕ → ℝ → X → ℝ)
    (h0 : ∀ᵐ x ∂μ, v 0 x = 0)
    (hφ : ∀ n x, 0 ≤ φ n T x)
    (hcover : ∀ x, ∃ n, 0 < φ n T x)
    (hint : ∀ n, Integrable (fun x => |v T x| * φ n T x) μ)
    (hD : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ∀ᵐ x ∂μ, D n t x ≤ 0)
    (hineq : ∀ n, (∫ x, |v T x| * φ n T x ∂μ) ≤
      (∫ x, |v 0 x| * φ n 0 x ∂μ) +
        (∫ t in Set.Icc 0 T, ∫ x, D n t x ∂μ)) :
    ∀ᵐ x ∂μ, v T x = 0 := by
  have hz : ∀ n, ∀ᵐ x ∂μ, |v T x| * φ n T x = 0 := by
    intro n
    have hi : (∫ x, |v 0 x| * φ n 0 x ∂μ) = 0 := by
      calc
        _ = ∫ _ : X, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          exact h0.mono fun x hx => by simp [hx]
        _ = 0 := by simp
    have hd : (∫ t in Set.Icc 0 T, ∫ x, D n t x ∂μ) ≤ 0 := by
      apply integral_nonpos_of_ae
      exact (hD n).mono fun t ht => integral_nonpos_of_ae ht
    have hn : ∀ᵐ x ∂μ, 0 ≤ |v T x| * φ n T x :=
      Filter.Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (hφ n x)
    have hh := hineq n
    rw [hi, zero_add] at hh
    have he := le_antisymm (hh.trans hd) (integral_nonneg_of_ae hn)
    exact (integral_eq_zero_iff_of_nonneg_ae hn (hint n)).mp he
  have hall : ∀ᵐ x ∂μ, ∀ n, |v T x| * φ n T x = 0 := ae_all_iff.mpr hz
  refine hall.mono fun x hx => ?_
  obtain ⟨n, hn⟩ := hcover x
  exact abs_eq_zero.mp ((mul_eq_zero.mp (hx n)).resolve_right hn.ne')

end

end FE260





namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

/-- Time integration in the weak formulation, excluding the initial trace. -/
def positiveTime : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

private theorem ae_zero_of_nonpos_integral
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) (hs : ∀ᵐ x ∂μ, f x ≤ 0)
    (hi : 0 ≤ ∫ x, f x ∂μ) : ∀ᵐ x ∂μ, f x = 0 := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ -f x := hs.mono fun x hx => neg_nonneg.mpr hx
  have he : (∫ x, -f x ∂μ) = 0 := by
    rw [integral_neg, le_antisymm (integral_nonpos_of_ae hs) hi, neg_zero]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hf.neg).mp he
  exact hz.mono fun x hx => neg_eq_zero.mp hx

/-- A strictly dissipative family of weak tests forces vanishing in
spacetime. No entropy inequality at a prescribed terminal time is needed.
Both integrability requirements are explicit. -/
theorem spacetime_zero_of_dissipative_tests
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {v : ℝ → X → ℝ}
    (φ D : ℕ → ℝ → X → ℝ)
    (h0 : ∀ᵐ x ∂μ, v 0 x = 0)
    (hφ : ∀ n t x, 0 ≤ φ n t x)
    (hcover : ∀ t x, ∃ n, 0 < φ n t x)
    (hix : ∀ n, ∀ᵐ t ∂positiveTime, Integrable (D n t) μ)
    (hit : ∀ n, Integrable (fun t => ∫ x, D n t x ∂μ) positiveTime)
    (hD : ∀ n, ∀ᵐ t ∂positiveTime, ∀ᵐ x ∂μ,
      D n t x ≤ -(|v t x| * φ n t x))
    (hineq : ∀ n, 0 ≤ (∫ x, |v 0 x| * φ n 0 x ∂μ) +
      (∫ t, (∫ x, D n t x ∂μ) ∂positiveTime)) :
    ∀ᵐ t ∂positiveTime, ∀ᵐ x ∂μ, v t x = 0 := by
  have hz : ∀ n, ∀ᵐ t ∂positiveTime, ∀ᵐ x ∂μ, |v t x| * φ n t x = 0 := by
    intro n
    have hstart : (∫ x, |v 0 x| * φ n 0 x ∂μ) = 0 := by
      calc
        _ = ∫ _ : X, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          exact h0.mono fun x hx => by simp [hx]
        _ = 0 := by simp
    have htop := hineq n
    rw [hstart, zero_add] at htop
    have hn : ∀ᵐ t ∂positiveTime, ∀ᵐ x ∂μ, D n t x ≤ 0 :=
      (hD n).mono fun t ht => ht.mono fun x hx =>
        hx.trans (neg_nonpos.mpr (mul_nonneg (abs_nonneg _) (hφ n t x)))
    have hout : ∀ᵐ t ∂positiveTime, (∫ x, D n t x ∂μ) = 0 :=
      ae_zero_of_nonpos_integral (hit n)
        (hn.mono fun t ht => integral_nonpos_of_ae ht) htop
    refine (((hix n).and hout).and (hn.and (hD n))).mono fun t ht => ?_
    have hinner := ae_zero_of_nonpos_integral ht.1.1 ht.2.1 (le_of_eq ht.1.2.symm)
    refine (hinner.and ht.2.2).mono fun x hx => ?_
    have hp : 0 ≤ -(|v t x| * φ n t x) := (le_of_eq hx.1.symm).trans hx.2
    exact le_antisymm (neg_nonneg.mp hp) (mul_nonneg (abs_nonneg _) (hφ n t x))
  have hall : ∀ᵐ t ∂positiveTime, ∀ n, ∀ᵐ x ∂μ, |v t x| * φ n t x = 0 :=
    ae_all_iff.mpr hz
  refine hall.mono fun t ht => ?_
  have hall' : ∀ᵐ x ∂μ, ∀ n, |v t x| * φ n t x = 0 := ae_all_iff.mpr ht
  refine hall'.mono fun x hx => ?_
  obtain ⟨n, hn⟩ := hcover t x
  exact abs_eq_zero.mp ((mul_eq_zero.mp (hx n)).resolve_right hn.ne')

/-- Local L¹ continuity described by the integrals on an exhaustion by
closed balls. In finite-dimensional configuration space these balls are compact. -/
structure TimeContinuousLocalL1 {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] (μ : Measure X) (v : ℝ → X → ℝ) : Prop where
  integrable : ∀ t, 0 ≤ t → ∀ n : ℕ,
    IntegrableOn (v t) (Metric.closedBall (0 : X) (n : ℝ)) μ
  converges : ∀ t, 0 ≤ t → ∀ n : ℕ,
    Tendsto (fun r : ℝ => ∫ x in Metric.closedBall (0 : X) (n : ℝ),
      |v r x - v t x| ∂μ) (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 (0 : ℝ))

/-- Almost-everywhere constancy strictly before a positive terminal time
identifies any continuous trace there. -/
private theorem positiveTime_left_limit_of_ae_const {f : ℝ → ℝ} {a b T : ℝ}
    (hT : 0 < T) (ht : Tendsto f (𝓝[Set.Ici (0 : ℝ)] T) (𝓝 b))
    (ha : ∀ᵐ t ∂positiveTime, t < T → f t = a) : a = b := by
  by_contra hab
  rw [nhdsWithin_eq_nhds.2 (Ici_mem_nhds hT)] at ht
  have hclose : ∀ᶠ t in 𝓝 T, 0 < t ∧ dist (f t) b < dist a b := by
    filter_upwards [Ioi_mem_nhds hT,
      Metric.tendsto_nhds.mp ht _ (dist_pos.mpr hab)] with t ht₀ hnear
    exact ⟨ht₀, hnear⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hclose
  have hseg : Set.Ioo (T - δ) T ⊆ Metric.ball T δ := by
    intro t hmem
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hmem.1], by linarith only [hmem.2, hδ]⟩
  have hnull : positiveTime (Set.Ioo (T - δ) T) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp ha)
    intro t hmem
    change ¬ (t < T → f t = a)
    intro he
    have hlt : dist (f t) b < dist a b := (hball (hseg hmem)).2
    rw [he hmem.2] at hlt
    exact lt_irrefl _ hlt
  have hs : Set.Ioo (T - δ) T ⊆ Set.Ioi (0 : ℝ) :=
    fun _ h => (hball (hseg h)).1
  rw [positiveTime, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left hs, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
  linarith only [hnull, hδ]

/-- A function which is almost everywhere constant on positive times
has that same value as any ordinary limit at a positive time. -/
private theorem positive_trace_eq {f : ℝ → ℝ} {a b T : ℝ} (hT : 0 < T)
    (ht : Tendsto f (𝓝[Set.Ici (0 : ℝ)] T) (𝓝 b))
    (ha : ∀ᵐ t ∂positiveTime, f t = a) : a = b :=
  positiveTime_left_limit_of_ae_const hT ht (ha.mono fun _ h _ => h)

/-- Upgrade a spacetime conclusion to the required separate almost-everywhere
statement for every positive terminal time. -/
theorem TimeContinuousLocalL1.zero_slice
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {v : ℝ → X → ℝ} (hv : TimeContinuousLocalL1 μ v)
    (T : ℝ) (hT : 0 < T)
    (hz : ∀ᵐ t ∂positiveTime, ∀ᵐ x ∂μ, v t x = 0) :
    ∀ᵐ x ∂μ, v T x = 0 := by
  have hball : ∀ n : ℕ, ∀ᵐ x ∂μ,
      x ∈ Metric.closedBall (0 : X) (n : ℝ) → v T x = 0 := by
    intro n
    let K := Metric.closedBall (0 : X) (n : ℝ)
    have hm : MeasurableSet K := isClosed_closedBall.measurableSet
    have hi : Integrable (v T) (μ.restrict K) := hv.integrable T hT.le n
    have hia : Integrable (fun x => |v T x|) (μ.restrict K) := by
      simpa only [Real.norm_eq_abs] using hi.norm
    have he : (∫ x in K, |v T x| ∂μ) = 0 := by
      apply positive_trace_eq hT (hv.converges T hT.le n)
      refine hz.mono fun t ht => ?_
      have ht' : ∀ᵐ x ∂μ.restrict K, v t x = 0 := ae_restrict_of_ae ht
      exact integral_congr_ae (ht'.mono fun x hx => by simp [hx])
    have hp : ∀ᵐ x ∂μ.restrict K, 0 ≤ |v T x| :=
      Eventually.of_forall fun x => abs_nonneg _
    have hh := (integral_eq_zero_iff_of_nonneg_ae hp hia).mp he
    refine (ae_restrict_iff' hm).mp ?_
    exact hh.mono fun x hx => abs_eq_zero.mp hx
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ,
      x ∈ Metric.closedBall (0 : X) (n : ℝ) → v T x = 0 := ae_all_iff.mpr hball
  refine hall.mono fun x hx => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : X))
  exact hx n (Metric.mem_closedBall.mpr hn.le)

/-- The pointwise integrand in a distributional balance inequality.
The spatial differential acts on the entire flux vector by a line derivative. -/
def entropyIntegrand {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : ℝ → X → ℝ) (t : ℝ) (x : X) (w : ℝ) (q : X) (source : ℝ) : ℝ :=
  w * deriv (fun u => φ u x) t +
    deriv (fun r : ℝ => φ t (x + r • q)) 0 + source * φ t x

/-- Weak inequality with its initial trace and the integrability of the
iterated integrals. For the zero entropy level, `w` is `|v|`. -/
def TestedInequality {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] (μ : Measure X) (w : ℝ → X → ℝ)
    (q : ℝ → X → X) (source φ : ℝ → X → ℝ) : Prop :=
  let D := fun t x => entropyIntegrand φ t x (w t x) (q t x) (source t x)
  (∀ᵐ t ∂positiveTime, Integrable (D t) μ) ∧
  Integrable (fun t => ∫ x, D t x ∂μ) positiveTime ∧
  0 ≤ (∫ x, w 0 x * φ 0 x ∂μ) + (∫ t, (∫ x, D t x ∂μ) ∂positiveTime)

/-- The scalar profile used in the radial test. The regularity parameter
allows both continuously differentiable and smooth test functions. -/
structure EntropyCutoff (k : WithTop ENat) (p : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ k p
  one_le : 1 ≤ k
  nonneg : ∀ z, 0 ≤ p z
  zero : ∀ z, z ≤ 0 → p z = 0
  pos : ∀ z, 0 < z → 0 < p z
  slope : ∀ z, 0 ≤ deriv p z

section RadialTests

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}

variable {k : WithTop ENat}

/-- A nonnegative test of the specified regularity with bounded support in
the closed positive time half-space. Spatial boundedness is expressed
particle by particle. -/
def IsEntropyTest (order : WithTop ENat) (φ : ℝ → (Fin N → E) → ℝ) : Prop :=
  ContDiff ℝ order (fun z : ℝ × (Fin N → E) => φ z.1 z.2) ∧
  (∀ t, 0 ≤ t → ∀ X, 0 ≤ φ t X) ∧
  ∃ A : ℝ, 0 < A ∧ ∀ t, 0 ≤ t → ∀ X : Fin N → E,
    A ≤ t ∨ (∃ i, A ≤ ‖X i‖) → φ t X = 0

def radialEnergy (K : ℝ) (X : Fin N → E) : ℝ :=
  1 + (N : ℝ) * K ^ 2 + ∑ i, ‖X i‖ ^ 2

def radialPair (X Q : Fin N → E) : ℝ := ∑ i, inner ℝ (X i) (Q i)

def radialArgument (K : ℝ) (n : ℕ) (t : ℝ) (X : Fin N → E) : ℝ :=
  (n : ℝ) - Real.exp t * radialEnergy K X

def radialWeight (p : ℝ → ℝ) (K c : ℝ) (n : ℕ) (t : ℝ) (X : Fin N → E) : ℝ :=
  Real.exp (-(c + 1) * t) * p (radialArgument K n t X)

theorem radialWeight_cover {p : ℝ → ℝ} (hp : EntropyCutoff k p)
    (K c t : ℝ) (X : Fin N → E) : ∃ n, 0 < radialWeight p K c n t X := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp t * radialEnergy K X)
  exact ⟨n, mul_pos (Real.exp_pos _) (hp.pos _ (sub_pos.mpr hn))⟩

theorem radialWeight_isTest {p : ℝ → ℝ} (hp : EntropyCutoff k p)
    (K c : ℝ) (n : ℕ) :
    IsEntropyTest k (radialWeight p K c n : ℝ → (Fin N → E) → ℝ) := by
  refine ⟨?_, fun t _ X => mul_nonneg (Real.exp_pos _).le (hp.nonneg _), ?_⟩
  · have hsm := hp.smooth
    unfold radialWeight radialArgument radialEnergy
    simp only [← real_inner_self_eq_norm_sq]
    let L : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    change ContDiff ℝ k (fun z : ℝ × (Fin N → E) =>
      Real.exp (-(c + 1) * z.1) *
        p ((n : ℝ) - Real.exp z.1 * (1 + (N : ℝ) * K ^ 2 +
          ∑ i, L (z.2 i) (z.2 i))))
    fun_prop
  · refine ⟨(n : ℝ) + 1, add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one, ?_⟩
    intro t ht X hout
    have hK : 0 ≤ (N : ℝ) * K ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have he : 1 ≤ radialEnergy K X := by
      unfold radialEnergy
      exact (le_add_of_nonneg_right hK).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg ‖X i‖))
    have hexp : 1 ≤ Real.exp t := by linarith only [Real.add_one_le_exp t, ht]
    have hbound : (n : ℝ) ≤ Real.exp t * radialEnergy K X := by
      rcases hout with ht' | ⟨i, hi⟩
      · calc
          (n : ℝ) ≤ Real.exp t := by linarith only [ht', Real.add_one_le_exp t]
          _ ≤ Real.exp t * radialEnergy K X := le_mul_of_one_le_right (Real.exp_pos t).le he
      · have hi2 : (n : ℝ) ≤ ‖X i‖ ^ 2 := by
          nlinarith only [hi, sq_nonneg (‖X i‖ - 1), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hsum : ‖X i‖ ^ 2 ≤ ∑ j, ‖X j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ‖X j‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        calc
          (n : ℝ) ≤ ∑ j, ‖X j‖ ^ 2 := hi2.trans hsum
          _ ≤ radialEnergy K X := le_add_of_nonneg_left (add_nonneg zero_le_one hK)
          _ ≤ Real.exp t * radialEnergy K X := le_mul_of_one_le_left (zero_le_one.trans he) hexp
    have hr : radialArgument K n t X ≤ 0 := sub_nonpos.mpr hbound
    unfold radialWeight
    rw [hp.zero _ hr, mul_zero]

/-- Young's inequality summed over particles, without imposing a Hilbert
norm on the outer function space. -/
theorem radial_flux_bound {K w : ℝ} (X Q : Fin N → E)
    (hw : 0 ≤ w) (hQ : ∀ i, ‖Q i‖ ≤ K * w) :
    -2 * radialPair X Q ≤ radialEnergy K X * w := by
  have hi (i : Fin N) : -2 * inner ℝ (X i) (Q i) ≤ (K ^ 2 + ‖X i‖ ^ 2) * w := by
    have hb : |inner ℝ (X i) (Q i)| ≤ ‖X i‖ * (K * w) :=
      (abs_real_inner_le_norm (X i) (Q i)).trans
        (mul_le_mul_of_nonneg_left (hQ i) (norm_nonneg _))
    have hy : 2 * ‖X i‖ * K ≤ K ^ 2 + ‖X i‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖X i‖ - K)]
    linarith only [neg_le_abs (inner ℝ (X i) (Q i)), hb,
      mul_le_mul_of_nonneg_right hy hw]
  unfold radialPair
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, (K ^ 2 + ‖X i‖ ^ 2) * w := Finset.sum_le_sum fun i _ => hi i
    _ ≤ radialEnergy K X * w := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hw
      unfold radialEnergy
      linarith

private theorem radialEnergy_line (K : ℝ) (X Q : Fin N → E) :
    HasDerivAt (fun r : ℝ => radialEnergy K (X + r • Q)) (2 * radialPair X Q) 0 := by
  have hi (i : Fin N) : HasDerivAt (fun r : ℝ => ‖X i + r • Q i‖ ^ 2)
      (2 * inner ℝ (X i) (Q i)) 0 := by
    have hid := hasDerivAt_id' (0 : ℝ)
    have hlin := (hid.mul_const (inner ℝ (X i) (Q i))).const_mul (2 : ℝ)
    have hquad := (hid.mul hid).mul_const (‖Q i‖ ^ 2)
    have hh := (hlin.const_add (‖X i‖ ^ 2)).add hquad
    simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero] at hh
    have habs (r : ℝ) : |r| ^ 2 = r * r := by
      rw [sq_abs, pow_two]
    simp only [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, habs]
    exact hh
  have hs (s : Finset (Fin N)) :
      HasDerivAt (fun r : ℝ => ∑ i ∈ s, ‖X i + r • Q i‖ ^ 2)
        (∑ i ∈ s, 2 * inner ℝ (X i) (Q i)) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasDerivAt_const _ _
    | @insert i s hnot ih =>
      simp only [Finset.sum_insert hnot]
      exact (hi i).add ih
  have hh := (hs Finset.univ).const_add (1 + (N : ℝ) * K ^ 2)
  rw [← Finset.mul_sum] at hh
  exact hh

private theorem cutoff_comp_deriv {p f : ℝ → ℝ} (hp : EntropyCutoff k p)
    {u d : ℝ} (hf : HasDerivAt f d u) :
    HasDerivAt (fun r => p (f r)) (deriv p (f u) * d) u := by
  have hk : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp.one_le)
  have hd : Differentiable ℝ p := hp.smooth.differentiable hk
  have hh := (hd (f u)).hasDerivAt.comp u hf
  exact hh

private theorem radial_dissipation_scalar
    (a b c P dp w r q source : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 ≤ P) (hdp : 0 ≤ dp)
    (hrad : -2 * q ≤ r * w) (hs : source ≤ c * w) :
    w * (a * (-(c + 1)) * P + a * (dp * (-(b * r)))) +
      a * (dp * (-(b * (2 * q)))) + source * (a * P) ≤ -(w * (a * P)) := by
  have h1 := mul_le_mul_of_nonneg_left hrad (mul_nonneg (mul_nonneg ha hdp) hb)
  have h2 := mul_le_mul_of_nonneg_right hs (mul_nonneg ha hP)
  calc
    _ = -(w * (a * P)) +
        (a * dp * b * (-2 * q) - a * dp * b * (r * w)) +
        (source * (a * P) - c * w * (a * P)) := by ring
    _ ≤ -(w * (a * P)) := by
      apply le_trans (add_le_of_nonpos_right (sub_nonpos.mpr h2))
      exact add_le_of_nonpos_right (sub_nonpos.mpr h1)

/-- The extra unit of exponential damping gives strict dissipation wherever
both the test and the entropy density are positive. -/
theorem radial_entropy_dissipation {p : ℝ → ℝ} (hp : EntropyCutoff k p)
    {K c w source : ℝ} (n : ℕ) (t : ℝ) (X Q : Fin N → E)
    (hw : 0 ≤ w) (hQ : ∀ i, ‖Q i‖ ≤ K * w) (hs : source ≤ c * w) :
    entropyIntegrand (radialWeight p K c n) t X w Q source ≤
      -(w * radialWeight p K c n t X) := by
  let a := Real.exp (-(c + 1) * t)
  let b := Real.exp t
  let z := radialArgument K n t X
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have htime : HasDerivAt (fun u => radialWeight p K c n u X)
      ((a * (-(c + 1))) * p z + a * (deriv p z * (-(b * radialEnergy K X)))) t := by
    have hf : HasDerivAt (fun u : ℝ => Real.exp (-(c + 1) * u))
        (a * (-(c + 1))) t := by
      have hh := ((hasDerivAt_id' t).const_mul (-(c + 1))).exp
      simp only [mul_one] at hh
      exact hh
    have hg : HasDerivAt (fun u => radialArgument K n u X)
        (-(b * radialEnergy K X)) t :=
      ((Real.hasDerivAt_exp t).mul_const (radialEnergy K X)).const_sub (n : ℝ)
    have hc := cutoff_comp_deriv hp hg
    have hh := hf.mul hc
    exact hh
  have hspace : HasDerivAt (fun r : ℝ => radialWeight p K c n t (X + r • Q))
      (a * (deriv p z * (-(b * (2 * radialPair X Q))))) 0 := by
    have hg : HasDerivAt (fun r : ℝ => radialArgument K n t (X + r • Q))
        (-(b * (2 * radialPair X Q))) 0 :=
      ((radialEnergy_line K X Q).const_mul b).const_sub (n : ℝ)
    have hc := cutoff_comp_deriv hp hg
    have hh := hc.const_mul a
    simp only [zero_smul, add_zero] at hh
    exact hh
  have hval : radialWeight p K c n t X = a * p z := rfl
  unfold entropyIntegrand
  rw [htime.deriv, hspace.deriv, hval]
  exact radial_dissipation_scalar a b c (p z) (deriv p z) w
    (radialEnergy K X) (radialPair X Q) source ha hb (hp.nonneg z)
    (hp.slope z) (radial_flux_bound X Q hw hQ) hs

/-- The entropy argument gives every time slice before any frozen
trajectory is chosen. -/
theorem zero_slice_of_zero_level_balance
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {K c : ℝ} {μ : Measure (Fin N → E)} {v : ℝ → (Fin N → E) → ℝ}
    (hv : TimeContinuousLocalL1 μ v) (hz : ∀ᵐ X ∂μ, v 0 X = 0)
    (Q : ℝ → (Fin N → E) → Fin N → E) (S : ℝ → (Fin N → E) → ℝ)
    (hb : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ,
      (∀ i, ‖Q t X i‖ ≤ K * |v t X|) ∧ S t X ≤ c * |v t X|)
    (hw : ∀ φ : ℝ → (Fin N → E) → ℝ, IsEntropyTest k φ →
      TestedInequality μ (fun t X => |v t X|) Q S φ)
    {p : ℝ → ℝ} (hp : EntropyCutoff k p)
    (T : ℝ) (hT : 0 < T) : ∀ᵐ X ∂μ, v T X = 0 := by
  let φ : ℕ → ℝ → (Fin N → E) → ℝ := radialWeight p K c
  have htest : ∀ n, TestedInequality μ (fun t X => |v t X|) Q S (φ n) :=
    fun n => hw (φ n) (radialWeight_isTest hp K c n)
  apply hv.zero_slice T hT
  refine spacetime_zero_of_dissipative_tests (v := v) φ
    (fun n t X => entropyIntegrand (φ n) t X |v t X| (Q t X) (S t X)) hz
    (fun n t X => mul_nonneg (Real.exp_pos _).le (hp.nonneg _))
    (fun t X => radialWeight_cover hp K c t X)
    (fun n => (htest n).1) (fun n => (htest n).2.1) ?_ (fun n => (htest n).2.2)
  intro n
  exact hb.mono fun t ht => ht.mono fun X hx =>
    radial_entropy_dissipation hp n t X (Q t X) (abs_nonneg _) hx.1 hx.2

/-- An intermediate Nash theorem. Its remaining PDE inputs are the
zero-level weak entropy inequality and the two pointwise bounds on the
entropy flux and source. The arbitrary velocity field in `F` is still
subject to the frozen ODE in `FrozenFamily`. -/
theorem nash_of_zero_level_balance
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Nontrivial E] [NeZero N]
    {s : Law E → ℝ} {G : Law E → E → ℝ} {C R K c : ℝ}
    (hs : HasLinearFunctionalDerivative s G) (hG : IntrinsicBound G C)
    (hcut : ∀ m : Law E, R ^ 2 < m.moment → s m = 0)
    {I : Set ℝ} (hI : 0 ∈ I) {b : ℝ → ℝ → E → E}
    {μ : Measure (Fin N → E)} {v : ℝ → (Fin N → E) → ℝ}
    (hv : TimeContinuousLocalL1 μ v)
    (hinit : ∀ᵐ X ∂μ, v 0 X = s (Law.empirical X))
    (Q : ℝ → (Fin N → E) → Fin N → E) (S : ℝ → (Fin N → E) → ℝ)
    (hb : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ,
      (∀ i, ‖Q t X i‖ ≤ K * |v t X|) ∧ S t X ≤ c * |v t X|)
    (hw : ∀ φ : ℝ → (Fin N → E) → ℝ, IsEntropyTest k φ →
      TestedInequality μ (fun t X => |v t X|) Q S φ)
    {p : ℝ → ℝ} (hp : EntropyCutoff k p)
    (T : ℝ) (hT : 0 < T) (F : ∀ X : Fin N → E, FrozenFamily I b T X) :
    ∀ᵐ X ∂μ, IsNash s (F X) (v T X) := by
  have hz : ∀ᵐ X ∂μ, v 0 X = 0 :=
    hinit.mono fun X hx => hx.trans (empirical_data_zero hs hG hcut X)
  apply (nash_on_slice_iff_zero hs hG hcut hI T F v μ).mpr
  exact zero_slice_of_zero_level_balance hv hz Q S hb hw hp T hT

end RadialTests

/-- The square of the positive part, written as a product so that its
slope at zero simplifies directly. -/
def oneSidedSquare (z : ℝ) : ℝ := z * max z 0

theorem oneSidedSquare_hasDerivAt (z : ℝ) :
    HasDerivAt oneSidedSquare (2 * max z 0) z := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · rw [max_eq_right hz.le, mul_zero]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz] with y hy
    change y < 0 at hy
    rw [oneSidedSquare, max_eq_right hy.le, mul_zero]
  · subst z
    rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hc : Continuous (fun y : ℝ => max y 0) := continuous_id.max continuous_const
    have ht : Tendsto (fun y : ℝ => max y 0) (𝓝 (0 : ℝ)) (𝓝 (max (0 : ℝ) 0)) :=
      hc.continuousAt
    rw [max_self] at ht
    have ht' : Tendsto (fun y : ℝ => max y 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      ht.mono_left nhdsWithin_le_nhds
    refine ht'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    change y ≠ 0 at hy
    change max y 0 = (y - 0)⁻¹ • (oneSidedSquare y - oneSidedSquare 0)
    simp only [oneSidedSquare, smul_eq_mul, zero_mul, sub_zero, ← mul_assoc,
      inv_mul_cancel₀ hy, one_mul]
  · rw [max_eq_left hz.le]
    have hzz : HasDerivAt (fun y : ℝ => y * y) (2 * z) z := by
      have hh := (hasDerivAt_id' z).mul (hasDerivAt_id' z)
      simp only [one_mul, mul_one] at hh
      rw [two_mul]
      exact hh
    refine hzz.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with y hy
    change 0 < y at hy
    rw [oneSidedSquare, max_eq_left hy.le]

/-- An explicit profile for the compactly supported C¹ entropy test
formulation. The derivative matches continuously at the cutoff boundary. -/
theorem oneSidedSquare_cutoff : EntropyCutoff 1 oneSidedSquare := by
  have hd : deriv oneSidedSquare = fun y => 2 * max y 0 :=
    funext fun y => (oneSidedSquare_hasDerivAt y).deriv
  refine ⟨?_, le_rfl, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (oneSidedSquare_hasDerivAt y).differentiableAt, ?_⟩
    rw [hd]
    exact continuous_const.mul (continuous_id.max continuous_const)
  · intro z
    by_cases hz : z ≤ 0
    · simp [oneSidedSquare, max_eq_right hz]
    · exact mul_nonneg (lt_of_not_ge hz).le (le_max_right z 0)
  · intro z hz
    rw [oneSidedSquare, max_eq_right hz, mul_zero]
  · intro z hz
    exact mul_pos hz (hz.trans_le (le_max_left z 0))
  · intro z
    rw [hd]
    exact mul_nonneg zero_le_two (le_max_right z 0)

end

end FE260






namespace FE260

noncomputable section

open Filter
open scoped Topology

section FluxEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ} {I : Set ℝ} {b : ℝ → ℝ → E → E} {K L : ℝ}

/-- The signed state integral. This also covers negative states. -/
def velocityPrimitive (b : ℝ → ℝ → E → E) (t a : ℝ) (y : E) : E :=
  ∫ r in (0 : ℝ)..a, b t r y

/-- Only these velocity hypotheses are needed for the two growth estimates. -/
structure VelocityControl (I : Set ℝ) (b : ℝ → ℝ → E → E) (K L : ℝ) : Prop where
  speed_nonneg : 0 ≤ K
  lip_nonneg : 0 ≤ L
  levels : ∀ t : ℝ, 0 ≤ t → ∀ y : E, ContinuousOn (fun r => b t r y) I
  speed : ∀ t : ℝ, 0 ≤ t → ∀ r ∈ I, ∀ y, ‖b t r y‖ ≤ K
  space : ∀ t : ℝ, 0 ≤ t → ∀ r ∈ I, ∀ y z,
    ‖b t r y - b t r z‖ ≤ L * ‖y - z‖

theorem open_interval_segment {lo hi a : ℝ}
    (h0 : (0 : ℝ) ∈ Set.Ioo lo hi) (ha : a ∈ Set.Ioo lo hi) :
    Set.uIcc (0 : ℝ) a ⊆ Set.Ioo lo hi := by
  intro r hr
  change min (0 : ℝ) a ≤ r ∧ r ≤ max (0 : ℝ) a at hr
  rcases le_total (0 : ℝ) a with h | h
  · rw [min_eq_left h, max_eq_right h] at hr
    exact ⟨h0.1.trans_le hr.1, hr.2.trans_lt ha.2⟩
  · rw [min_eq_right h, max_eq_left h] at hr
    exact ⟨ha.1.trans_le hr.1, hr.2.trans_lt h0.2⟩

private theorem norm_interval_from_zero [CompleteSpace E] (f : ℝ → E) {a M : ℝ}
    (h : ∀ r ∈ Set.uIcc (0 : ℝ) a, ‖f r‖ ≤ M) :
    ‖∫ r in (0 : ℝ)..a, f r‖ ≤ M * |a| := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := (0 : ℝ)) (b := a)
    (fun r hr => h r ⟨by linarith only [hr.1], hr.2⟩)
  simpa only [sub_zero, mul_comm] using hb

theorem VelocityControl.primitive_bound [CompleteSpace E] (hb : VelocityControl I b K L)
    {t a : ℝ} (ht : 0 ≤ t) (ha : Set.uIcc 0 a ⊆ I) (y : E) :
    ‖velocityPrimitive b t a y‖ ≤ K * |a| := by
  unfold velocityPrimitive
  exact norm_interval_from_zero (fun r => b t r y)
    (fun r hr => hb.speed t ht r (ha hr) y)

theorem VelocityControl.primitive_space [CompleteSpace E] (hb : VelocityControl I b K L)
    {t a : ℝ} (ht : 0 ≤ t) (ha : Set.uIcc 0 a ⊆ I) (y z : E) :
    ‖velocityPrimitive b t a y - velocityPrimitive b t a z‖ ≤
      L * |a| * ‖y - z‖ := by
  have hi (x : E) : IntervalIntegrable (fun r => b t r x) volume (0 : ℝ) a := by
    apply ContinuousOn.intervalIntegrable
    exact (hb.levels t ht x).mono ha
  unfold velocityPrimitive
  rw [← intervalIntegral.integral_sub (hi y) (hi z)]
  calc
    _ ≤ L * ‖y - z‖ * |a| :=
      norm_interval_from_zero (fun r => b t r y - b t r z)
        (fun r hr => hb.space t ht r (ha hr) y z)
    _ = _ := by ring

private theorem abs_deriv_zero_bound (f : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ r : ℝ, |f r - f 0| ≤ M * |r|) : |deriv f 0| ≤ M := by
  by_cases hd : DifferentiableAt ℝ f 0
  · have ht := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
    apply le_of_tendsto ht.abs
    filter_upwards [self_mem_nhdsWithin] with r hr
    change r ≠ 0 at hr
    change |(r - 0)⁻¹ • (f r - f 0)| ≤ M
    rw [sub_zero, smul_eq_mul, abs_mul, abs_inv]
    calc
      _ ≤ |r|⁻¹ * (M * |r|) :=
        mul_le_mul_of_nonneg_left (hf r) (inv_nonneg.mpr (abs_nonneg _))
      _ = M := by
        rw [mul_comm M, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hr).ne', one_mul]
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
    exact hM

private theorem diagonal_deriv_bound (f : E → E) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ y z : E, ‖f y - f z‖ ≤ M * ‖y - z‖)
    (y u : E) (hu : ‖u‖ = 1) :
    |deriv (fun r : ℝ => inner ℝ u (f (y + r • u))) 0| ≤ M := by
  apply abs_deriv_zero_bound _ hM
  intro r
  rw [zero_smul, add_zero, ← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hu, one_mul]
  have h := hf (y + r • u) y
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu, mul_one] at h
  exact h

private theorem abs_sum_fin_bound {m : ℕ} (f : Fin m → ℝ) (A : ℝ)
    (h : ∀ i, |f i| ≤ A) : |∑ i, f i| ≤ (m : ℝ) * A := by
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, A := Finset.sum_le_sum fun i _ => h i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- In the derivative only the particle position moves. The scalar a stays fixed. -/
def fixedStateDiv (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (t a : ℝ) (y : E) : ℝ :=
  ∑ j : Fin d, deriv (fun h : ℝ =>
    inner ℝ (e j) (velocityPrimitive b t a (y + h • e j))) 0

def particleSource (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (t a : ℝ) (X : Fin N → E) : ℝ :=
  ∑ i, fixedStateDiv e b t a (X i)

theorem VelocityControl.source_bound [CompleteSpace E] (hb : VelocityControl I b K L)
    (e : OrthonormalBasis (Fin d) ℝ E) {t a : ℝ} (ht : 0 ≤ t)
    (ha : Set.uIcc 0 a ⊆ I) (X : Fin N → E) :
    |particleSource e b t a X| ≤ (N : ℝ) * (d : ℝ) * L * |a| := by
  calc
    |particleSource e b t a X| ≤ (N : ℝ) * ((d : ℝ) * (L * |a|)) := by
      unfold particleSource
      apply abs_sum_fin_bound
      intro i
      unfold fixedStateDiv
      apply abs_sum_fin_bound
      intro j
      exact diagonal_deriv_bound (velocityPrimitive b t a)
        (mul_nonneg hb.lip_nonneg (abs_nonneg a)) (hb.primitive_space ht ha)
        (X i) (e j) (e.orthonormal.1 j)
    _ = _ := by ring

def entropySign (a k : ℝ) : ℝ :=
  if k < a then 1 else if a < k then -1 else 0

theorem abs_entropySign_le (a k : ℝ) : |entropySign a k| ≤ 1 := by
  unfold entropySign
  split
  · simp
  · split <;> simp

def kruzhkovFlux (b : ℝ → ℝ → E → E) (v : ℝ → (Fin N → E) → ℝ)
    (k t : ℝ) (X : Fin N → E) (i : Fin N) : E :=
  entropySign (v t X) k •
    (velocityPrimitive b t (v t X) (X i) - velocityPrimitive b t k (X i))

def kruzhkovSource (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (v : ℝ → (Fin N → E) → ℝ) (k t : ℝ) (X : Fin N → E) : ℝ :=
  entropySign (v t X) k * (particleSource e b t (v t X) X - particleSource e b t k X)

theorem VelocityControl.level_zero_bounds [CompleteSpace E] (hb : VelocityControl I b K L)
    (e : OrthonormalBasis (Fin d) ℝ E) (v : ℝ → (Fin N → E) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (X : Fin N → E) (ha : Set.uIcc 0 (v t X) ⊆ I) :
    (∀ i, ‖kruzhkovFlux b v 0 t X i‖ ≤ K * |v t X|) ∧
      kruzhkovSource e b v 0 t X ≤ (N : ℝ) * (d : ℝ) * L * |v t X| := by
  have hB (y : E) : velocityPrimitive b t 0 y = 0 := by simp [velocityPrimitive]
  have hS : particleSource e b t 0 X = 0 := by
    have hc : deriv (fun _ : ℝ => (0 : ℝ)) 0 = 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv
    simp [particleSource, fixedStateDiv, hB, hc]
  have hsg := abs_entropySign_le (v t X) 0
  constructor
  · intro i
    rw [kruzhkovFlux, hB, sub_zero, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hsg).trans (hb.primitive_bound ht ha (X i))
  · rw [kruzhkovSource, hS, sub_zero]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hsg).trans (hb.source_bound e ht ha X)

end FluxEstimates

section BalanceLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ}

/-- Signed tests for the weak balance equation, with support bounded on
the closed half-space including the initial trace. -/
def IsBalanceTest (φ : ℝ → (Fin N → E) → ℝ) : Prop :=
  ContDiff ℝ 1 (fun z : ℝ × (Fin N → E) => φ z.1 z.2) ∧
  ∃ A : ℝ, 0 < A ∧ ∀ t, 0 ≤ t → ∀ X : Fin N → E,
    A ≤ t ∨ (∃ i, A ≤ ‖X i‖) → φ t X = 0

/-- The weak equation differentiates the test against the flux evaluated
at the solution. Its source uses only the fixed-state divergence. -/
def TestedBalance [MeasurableSpace E] (μ : Measure (Fin N → E))
    (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (v φ : ℝ → (Fin N → E) → ℝ) : Prop :=
  let D := fun (t : ℝ) (X : Fin N → E) => entropyIntegrand φ t X (v t X)
    (fun i => velocityPrimitive b t (v t X) (X i)) (particleSource e b t (v t X) X)
  (∀ᵐ t ∂positiveTime, Integrable (D t) μ) ∧
  Integrable (fun t => ∫ X, D t X ∂μ) positiveTime ∧
  (∫ X, v 0 X * φ 0 X ∂μ) + (∫ t, (∫ X, D t X ∂μ) ∂positiveTime) = 0

/-- The entropy solution is specified through its weak equation and all
constant-level inequalities with nonnegative C¹ tests. -/
structure KruzhkovSolution [MeasurableSpace E] [BorelSpace E] [NeZero N]
    (μ : Measure (Fin N → E)) (I : Set ℝ) (e : OrthonormalBasis (Fin d) ℝ E)
    (s₀ : Law E → ℝ) (b : ℝ → ℝ → E → E) (v : ℝ → (Fin N → E) → ℝ) : Prop where
  measurable : AEStronglyMeasurable (fun z : ℝ × (Fin N → E) => v z.1 z.2)
    (positiveTime.prod μ)
  time : TimeContinuousLocalL1 μ v
  values : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, v t X ∈ I
  initial : ∀ᵐ X ∂μ, v 0 X = s₀ (Law.empirical X)
  weak : ∀ φ : ℝ → (Fin N → E) → ℝ, IsBalanceTest φ → TestedBalance μ e b v φ
  entropy : ∀ k ∈ I, ∀ φ : ℝ → (Fin N → E) → ℝ, IsEntropyTest 1 φ →
    TestedInequality μ (fun t X => |v t X - k|) (kruzhkovFlux b v k)
      (kruzhkovSource e b v k) φ

/-- Zero initial data force the zero solution at every positive time.
The growth estimates and the cutoff are now consequences of proved lemmas. -/
theorem KruzhkovSolution.zero_slice_of_zero_data
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] [NeZero N] {μ : Measure (Fin N → E)}
    {e : OrthonormalBasis (Fin d) ℝ E} {s₀ : Law E → ℝ} {b : ℝ → ℝ → E → E}
    {v : ℝ → (Fin N → E) → ℝ} {lo hi K L : ℝ}
    (hv : KruzhkovSolution μ (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (hdata : ∀ᵐ X ∂μ, s₀ (Law.empirical X) = 0) (T : ℝ) (hT : 0 < T) :
    ∀ᵐ X ∂μ, v T X = 0 := by
  have hinit : ∀ᵐ X ∂μ, v 0 X = 0 :=
    (hv.initial.and hdata).mono fun X hx => hx.1.trans hx.2
  refine zero_slice_of_zero_level_balance (K := K) (c := (N : ℝ) * (d : ℝ) * L)
    (k := 1) hv.time hinit (kruzhkovFlux b v 0) (kruzhkovSource e b v 0)
    ?_ ?_ oneSidedSquare_cutoff T hT
  · have hpos : ∀ᵐ t ∂positiveTime, 0 < t := by
      unfold positiveTime
      exact ae_restrict_mem measurableSet_Ioi
    refine (hpos.and hv.values).mono fun t ht => ht.2.mono fun X hX => ?_
    exact hb.level_zero_bounds e v ht.1.le X (open_interval_segment hI hX)
  · intro φ hφ
    simpa only [sub_zero] using hv.entropy 0 hI φ hφ

/-- A single trial is frozen throughout the terminal-value problem. -/
def IsFrozenTrajectory (b : ℝ → ℝ → E → E) (T : ℝ) (X : Fin N → E) (r : ℝ)
    (Y : ℝ → Fin N → E) : Prop :=
  Y T = X ∧ ∀ τ ∈ Set.Icc 0 T, ∀ i : Fin N,
    HasDerivWithinAt (fun u => Y u i) (b τ r (Y τ i)) (Set.Icc 0 T) τ

theorem FrozenFamily.trajectory {I : Set ℝ} {b : ℝ → ℝ → E → E}
    {T : ℝ} {X : Fin N → E} (F : FrozenFamily I b T X) {r : ℝ} (hr : r ∈ I) :
    IsFrozenTrajectory b T X r (F.path r) :=
  ⟨F.terminal r hr, F.ode r hr⟩

end BalanceLaw

section Pilot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

/-- A strict W₂ ball described without choosing an optimal coupling.
A coupling of cost strictly below δ² exists exactly when the infimum
of costs is strictly below δ². -/
def Law.wassersteinBall (m : Law E) (δ : ℝ) : Set (Law E) :=
  {n | 0 < δ ∧ ∃ π : Measure (E × E), IsProbabilityMeasure π ∧
    Measure.map Prod.fst π = m.toMeasure ∧ Measure.map Prod.snd π = n.toMeasure ∧
    Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ 2) π ∧
    (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) < δ ^ 2}

def HasHolderHessian {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ α H : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ H ∧
    ∀ x y : X, ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
      H * ‖x - y‖ ^ α

/-- The norm bound on the intrinsic derivative is kept separate so that
the meaning of boundedness is explicit in each theorem. -/
structure PilotInitial (I : Set ℝ) (s₀ : Law E → ℝ) (G : Law E → E → ℝ)
    (R : ℝ) : Prop where
  range : ∀ m, s₀ m ∈ I
  bounded : ∃ A : ℝ, ∀ m, |s₀ m| ≤ A
  cutoff : ∀ m : Law E, R ^ 2 < m.moment → s₀ m = 0
  linear : HasLinearFunctionalDerivative s₀ G
  spatial : ∀ m, Differentiable ℝ (G m)
  continuous : ∀ m : Law E, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ n ∈ m.wassersteinBall δ, |s₀ n - s₀ m| < ε
  intrinsic_continuous : ∀ (m : Law E) (y : E) (ε : ℝ), 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ∈ m.wassersteinBall δ, ∀ z : E, ‖z - y‖ < δ →
      ‖fderiv ℝ (G n) z - fderiv ℝ (G m) y‖ < ε
  empirical : ∀ (n : ℕ) [NeZero n],
    HasHolderHessian (fun X : Fin n → E => s₀ (Law.empirical X))

/-- Components in the orthonormal coordinate system e. The time strip
and the state interval enter the regularity hypotheses explicitly. -/
structure PilotVelocity (I : Set ℝ) (e : OrthonormalBasis (Fin d) ℝ E)
    (b : ℝ → ℝ → E → E) (K L : ℝ) : Prop where
  control : VelocityControl I b K L
  continuous : ContinuousOn (fun z : ℝ × ℝ × E => b z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ I}
  regular : ∀ t : ℝ, 0 ≤ t →
    ContDiffOn ℝ 1 (fun z : ℝ × E => b t z.1 z.2) {z | z.1 ∈ I}
  holder_time : ∀ T : ℝ, 0 < T → ∃ α H : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ H ∧
    ∀ t ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 T, ∀ r ∈ I, ∀ y : E,
      ‖b t r y - b u r y‖ ≤ H * |t - u| ^ α
  diagonal : ∀ t : ℝ, 0 ≤ t → ∀ r ∈ I, ∀ j : Fin d, ∀ y z : E,
    inner ℝ (e j) y = inner ℝ (e j) z →
      inner ℝ (e j) (b t r y) = inner ℝ (e j) (b t r z)
  increasing : ∀ t : ℝ, 0 ≤ t → ∀ r ∈ I, ∀ y : E, ∀ j : Fin d,
    0 < deriv (fun a => inner ℝ (e j) (b t a y)) r
  primitive_second : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 ≤ t → ∀ r ∈ I,
    Differentiable ℝ (velocityPrimitive b t r) ∧
    Differentiable ℝ (fderiv ℝ (velocityPrimitive b t r)) ∧
    ∀ y : E, ‖fderiv ℝ (fderiv ℝ (velocityPrimitive b t r)) y‖ ≤ A

/-- Assemble particle blocks in the given orthonormal basis. -/
def assemble (e : OrthonormalBasis (Fin d) ℝ E)
    (z : (Fin N × Fin d) → ℝ) : Fin N → E :=
  fun i => ∑ j : Fin d, z (i,j) • e j

theorem assemble_measurable [SecondCountableTopology E] (N : ℕ)
    (e : OrthonormalBasis (Fin d) ℝ E) : Measurable (assemble (N := N) e) := by
  apply Continuous.measurable
  unfold assemble
  fun_prop

/-- Lebesgue measure in the dN scalar coordinates of the configuration. -/
def configurationLebesgue (N : ℕ) (e : OrthonormalBasis (Fin d) ℝ E) :
    Measure (Fin N → E) :=
  Measure.map (assemble (N := N) e) (volume : Measure ((Fin N × Fin d) → ℝ))

/-- The pointwise interpretation of bounded intrinsic derivative. The
exceptional set may depend on T but is independent of the chosen path.
The last clause also gives uniqueness of the scalar fixed point. -/
theorem empirical_nash_pointwise
    [SecondCountableTopology E] [CompleteSpace E] [Nontrivial E]
    [NeZero d] [NeZero N] {lo hi C R K L : ℝ}
    (e : OrthonormalBasis (Fin d) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    {s₀ : Law E → ℝ} {G : Law E → E → ℝ} {b : ℝ → ℝ → E → E}
    {v : ℝ → (Fin N → E) → ℝ}
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R) (hG : IntrinsicBound G C)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v) :
    ∀ T : ℝ, 0 < T → ∀ᵐ X ∂(configurationLebesgue N e),
      v T X = 0 ∧ v T X ∈ Set.Ioo lo hi ∧
      (∀ Y, IsFrozenTrajectory b T X (v T X) Y →
        v T X = s₀ (Law.empirical (Y 0))) ∧
      ∀ F : FrozenFamily (Set.Ioo lo hi) b T X,
        IsNash s₀ F (v T X) ∧ ∀ r : ℝ, IsNash s₀ F r → r = v T X := by
  intro T hT
  have hdata : ∀ᵐ X ∂(configurationLebesgue N e), s₀ (Law.empirical X) = 0 :=
    Eventually.of_forall fun X => empirical_data_zero hs.linear hG hs.cutoff X
  have hz := hv.zero_slice_of_zero_data hI hb.control hdata T hT
  refine hz.mono fun X hx => ⟨hx, ?_, ?_, ?_⟩
  · rw [hx]
    exact hI
  · intro Y _
    exact hx.trans (empirical_data_zero hs.linear hG hs.cutoff (Y 0)).symm
  · intro F
    refine ⟨(nash_iff_zero hs.linear hG hs.cutoff hI F _).mpr hx, ?_⟩
    intro r hr
    exact ((nash_iff_zero hs.linear hG hs.cutoff hI F r).mp hr).trans hx.symm

end Pilot

end

end FE260


namespace FE260

noncomputable section

open Filter Metric
open scoped NNReal Topology

section FrozenFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ} {I : Set ℝ} {e : OrthonormalBasis (Fin d) ℝ E}
  {b : ℝ → ℝ → E → E} {K L T r s : ℝ}
  {X X' : Fin N → E} {Y Z : ℝ → Fin N → E}

/-- Differentiate the squared norm using the polarization identity and
convergence of the difference quotient of the curve. -/
private theorem curve_norm_sq_deriv {U : ℝ → E} {w : E} {u : ℝ}
    (hu : HasDerivAt U w u) :
    HasDerivAt (fun a : ℝ => ‖U a‖ ^ 2) (2 * inner ℝ (U u) w) u := by
  have hp (x y : E) : inner ℝ (x + y) (x - y) = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]
    ring
  have hc : Continuous (fun z : E × E => inner ℝ z.1 z.2) := by
    let A : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    change Continuous (fun z : E × E => A z.1 z.2)
    fun_prop
  have ht : Tendsto U (𝓝[≠] u) (𝓝 (U u)) :=
    hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hadd : Tendsto (fun a => U a + U u) (𝓝[≠] u) (𝓝 (U u + U u)) :=
    ht.add tendsto_const_nhds
  have hsl : Tendsto (fun a : ℝ => (a - u)⁻¹ • (U a - U u))
      (𝓝[≠] u) (𝓝 w) := hasDerivAt_iff_tendsto_slope.mp hu
  have hlim : Tendsto (fun a : ℝ => inner ℝ (U a + U u) ((a - u)⁻¹ • (U a - U u)))
      (𝓝[≠] u) (𝓝 (inner ℝ (U u + U u) w)) :=
    (hc.tendsto (U u + U u, w)).comp (hadd.prodMk_nhds hsl)
  have he : inner ℝ (U u + U u) w = 2 * inner ℝ (U u) w := by
    rw [inner_add_left, two_mul]
  rw [he] at hlim
  rw [hasDerivAt_iff_tendsto_slope]
  refine hlim.congr' (Eventually.of_forall fun a => ?_)
  change inner ℝ (U a + U u) ((a - u)⁻¹ • (U a - U u)) =
    (a - u)⁻¹ • (‖U a‖ ^ 2 - ‖U u‖ ^ 2)
  rw [inner_smul_right, hp, smul_eq_mul]

/-- A backward stability estimate allowing an additive error in the
velocity. The exponential weight makes the squared distance plus the
squared error nondecreasing in forward time. -/
private theorem terminal_exp_stability (U W : ℝ → E) {ε : ℝ}
    (hL : 0 ≤ L)
    (hd : ∀ u ∈ Set.Icc 0 T, HasDerivWithinAt U (W u) (Set.Icc 0 T) u)
    (hw : ∀ u ∈ Set.Icc 0 T, ‖W u‖ ≤ L * ‖U u‖ + ε)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    Real.exp ((2 * L + 1) * t) * (‖U t‖ ^ 2 + ε ^ 2) ≤
      Real.exp ((2 * L + 1) * T) * (‖U T‖ ^ 2 + ε ^ 2) := by
  let c : ℝ := 2 * L + 1
  let f : ℝ → ℝ := fun u => Real.exp (c * u) * (‖U u‖ ^ 2 + ε ^ 2)
  have hc : ContinuousOn U (Set.Icc 0 T) :=
    fun u hu => (hd u hu).continuousWithinAt
  have hfc : ContinuousOn f (Set.Icc 0 T) := by
    have he : Continuous (fun u : ℝ => Real.exp (c * u)) := by fun_prop
    exact he.continuousOn.mul ((hc.norm.pow 2).add continuousOn_const)
  have hdiff (u : ℝ) (hu : u ∈ interior (Set.Icc 0 T)) :
      HasDerivAt f (Real.exp (c * u) * c * (‖U u‖ ^ 2 + ε ^ 2) +
        Real.exp (c * u) * (2 * inner ℝ (U u) (W u))) u := by
    have hU : HasDerivAt U (W u) u :=
      (hd u (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)
    have hn : HasDerivAt (fun a => ‖U a‖ ^ 2)
        (2 * inner ℝ (U u) (W u)) u := by
      exact curve_norm_sq_deriv hU
    have he := ((hasDerivAt_id' u).const_mul c).exp
    simp only [mul_one] at he
    exact he.mul (hn.add_const (ε ^ 2))
  have hm : MonotoneOn f (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hfc ?_ ?_
    · intro u hu
      exact (hdiff u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      have ha : -inner ℝ (U u) (W u) ≤ ‖U u‖ * (L * ‖U u‖ + ε) :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hw u (interior_subset hu)) (norm_nonneg _)))
      rw [(hdiff u hu).deriv, mul_assoc (Real.exp _) c, ← mul_add]
      apply mul_nonneg (Real.exp_pos _).le
      dsimp only [c]
      nlinarith only [ha, sq_nonneg (‖U u‖ - ε), mul_nonneg hL (sq_nonneg ε)]
  exact hm ht (show T ∈ Set.Icc (0 : ℝ) T from ⟨ht.1.trans ht.2, le_rfl⟩) ht.2

/-- Stability of two frozen trajectories, including perturbations in the
trial state. The trial-dependent error only needs to be controlled along
the reference trajectory Z. -/
theorem IsFrozenTrajectory.stability
    (hY : IsFrozenTrajectory b T X r Y) (hZ : IsFrozenTrajectory b T X' s Z)
    (hb : VelocityControl I b K L) (hr : r ∈ I) (i : Fin N)
    {ε : ℝ} (hε : ∀ u ∈ Set.Icc 0 T,
      ‖b u r (Z u i) - b u s (Z u i)‖ ≤ ε)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    Real.exp ((2 * L + 1) * t) * (‖Y t i - Z t i‖ ^ 2 + ε ^ 2) ≤
      Real.exp ((2 * L + 1) * T) * (‖X i - X' i‖ ^ 2 + ε ^ 2) := by
  have hw (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      ‖b u r (Y u i) - b u s (Z u i)‖ ≤ L * ‖Y u i - Z u i‖ + ε := by
    have htri := dist_triangle (b u r (Y u i)) (b u r (Z u i)) (b u s (Z u i))
    simp only [dist_eq_norm] at htri
    exact htri.trans (add_le_add (hb.space u hu.1 r hr (Y u i) (Z u i)) (hε u hu))
  have hh := terminal_exp_stability (T := T) (ε := ε)
    (fun u => Y u i - Z u i) (fun u => b u r (Y u i) - b u s (Z u i))
    hb.lip_nonneg (fun u hu => (hY.2 u hu i).sub (hZ.2 u hu i)) hw t ht
  simpa only [hY.1, hZ.1] using hh

/-- Uniqueness is asserted precisely on the time interval of the ODE. -/
theorem IsFrozenTrajectory.unique_on
    (hY : IsFrozenTrajectory b T X r Y) (hZ : IsFrozenTrajectory b T X r Z)
    (hb : VelocityControl I b K L) (hr : r ∈ I) :
    Set.EqOn Y Z (Set.Icc 0 T) := by
  intro t ht
  funext i
  have hh := hY.stability hZ hb hr i (ε := 0) (fun _ _ => by simp) t ht
  have hn : Real.exp ((2 * L + 1) * t) * ‖Y t i - Z t i‖ ^ 2 ≤ 0 := by
    simpa using hh
  by_contra hne
  have hp : 0 < ‖Y t i - Z t i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_lt_of_ge hn) (mul_pos (Real.exp_pos _) (pow_pos hp 2))

/-- Every particle stays in a ball determined by the velocity bound and
the remaining travel time, uniformly over feasible trial states. -/
theorem IsFrozenTrajectory.travel_bound
    (hY : IsFrozenTrajectory b T X r Y) (hb : VelocityControl I b K L)
    (hr : r ∈ I) (i : Fin N) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    ‖Y t i - X i‖ ≤ K * (T - t) := by
  let P : ℝ → E := fun u => Y u i
  let Q : ℝ → E := fun u => b u r (Y u i)
  have hd : ∀ u ∈ Set.Icc 0 T, HasDerivWithinAt P (Q u) (Set.Icc 0 T) u :=
    fun u hu => hY.2 u hu i
  have hnorm : ∀ u ∈ Set.Icc 0 T, ‖Q u‖ ≤ K :=
    fun u hu => hb.speed u hu.1 r hr (Y u i)
  have hT : T ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.trans ht.2, le_rfl⟩
  have hh := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hnorm hT ht
  calc
    ‖Y t i - X i‖ ≤ K * ‖t - T‖ := by
      simpa only [P, hY.1, norm_sub_rev] using hh
    _ = K * (T - t) := by
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]

/-- The fundamental theorem of calculus for the continuous vector-valued
integrand in the Picard operator. -/
private theorem picard_integral_deriv [CompleteSpace E]
    {g : ℝ → E} (hg : Continuous g) (a u : ℝ) :
    HasDerivAt (fun v : ℝ => ∫ r in a..v, g r) (g u) u :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a u)
    (hg.stronglyMeasurableAtFilter volume (𝓝 u)) hg.continuousAt

/-- A terminal estimate with exponential weights. Projecting onto the
value at the observation time reduces the estimate to scalar monotonicity. -/
private theorem weighted_terminal_bound {c D : ℝ} (hD : 0 ≤ D)
    (U W : ℝ → E) (hend : U T = 0)
    (hd : ∀ u, HasDerivAt U (W u) u)
    (hW : ∀ u ∈ Set.Icc 0 T, ‖W u‖ ≤ c * D * Real.exp (-c * u))
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ‖U t‖ ≤ D * Real.exp (-c * t) := by
  let w := U t
  let ℓ : E →L[ℝ] ℝ := innerSL ℝ w
  let f : ℝ → ℝ := fun u => ℓ (U u) - ‖w‖ * D * Real.exp (-c * u)
  have hder (u : ℝ) : HasDerivAt f
      (ℓ (W u) - ‖w‖ * D * (Real.exp (-c * u) * (-c))) u := by
    have hp : HasDerivAt (fun v => ℓ (U v)) (ℓ (W u)) u := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hlim := (ℓ.continuous.tendsto (W u)).comp
        (hasDerivAt_iff_tendsto_slope.mp (hd u))
      refine hlim.congr' (Eventually.of_forall fun v => ?_)
      change ℓ ((v - u)⁻¹ • (U v - U u)) = (v - u)⁻¹ • (ℓ (U v) - ℓ (U u))
      rw [map_smul, map_sub]
    have he := ((hasDerivAt_id' u).const_mul (-c)).exp
    simp only [mul_one] at he
    exact hp.sub (he.const_mul (‖w‖ * D))
  have hm : MonotoneOn f (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun u _ => (hder u).continuousAt.continuousWithinAt
    · exact fun u _ => (hder u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hder u).deriv]
      have hb : -ℓ (W u) ≤ ‖w‖ * (c * D * Real.exp (-c * u)) :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm w (W u)).trans
          (mul_le_mul_of_nonneg_left (hW u (interior_subset hu)) (norm_nonneg _)))
      linarith only [hb]
  have hh := hm ht (show T ∈ Set.Icc (0 : ℝ) T from ⟨ht.1.trans ht.2, le_rfl⟩) ht.2
  have hft : f T ≤ 0 := by
    dsimp only [f]
    rw [hend, map_zero]
    exact sub_nonpos.mpr (mul_nonneg (mul_nonneg (norm_nonneg _) hD) (Real.exp_pos _).le)
  have ha : ‖U t‖ ^ 2 ≤ ‖U t‖ * D * Real.exp (-c * t) := by
    rw [← real_inner_self_eq_norm_sq]
    exact sub_nonpos.mp (hh.trans hft)
  rw [pow_two, mul_assoc] at ha
  by_cases h : 0 < ‖U t‖
  · exact le_of_mul_le_mul_left ha h
  · exact (le_of_not_gt h).trans (mul_nonneg hD (Real.exp_pos _).le)

/-- Picard iteration with a halving estimate in an exponentially weighted
norm. The resulting continuous curve agrees with its Picard image on the
whole closed time interval. -/
private theorem backward_picard_limit [CompleteSpace E]
    (hT : 0 ≤ T) (x : E) (P : (ℝ → E) → ℝ → E)
    (hP : ∀ γ, Continuous γ → Continuous (P γ))
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hbase : ∀ γ, Continuous γ → ∀ u ∈ Set.Icc 0 T,
      dist (P γ u) x ≤ A * Real.exp (-c * u))
    (hstep : ∀ γ η : ℝ → E, Continuous γ → Continuous η → ∀ D : ℝ, 0 ≤ D →
      (∀ u ∈ Set.Icc 0 T, dist (γ u) (η u) ≤ D * Real.exp (-c * u)) →
      ∀ u ∈ Set.Icc 0 T, dist (P γ u) (P η u) ≤ D / 2 * Real.exp (-c * u)) :
    ∃ γ : ℝ → E, Continuous γ ∧ Set.EqOn γ (P γ) (Set.Icc 0 T) := by
  let Z : ℕ → ℝ → E := Nat.rec (motive := fun _ => ℝ → E)
    (fun _ => x) (fun _ y => P y)
  have hz (u : ℝ) : Z 0 u = x := rfl
  have hZ (n : ℕ) : Continuous (Z n) := by
    induction n with
    | zero =>
      change Continuous (fun _ : ℝ => x)
      exact continuous_const
    | succ n ih => exact hP (Z n) ih
  let B (n : ℕ) : ℝ := A * (1 / 2 : ℝ) ^ n
  have hB (n : ℕ) : 0 ≤ B n :=
    mul_nonneg hA (pow_nonneg (half_pos zero_lt_one).le n)
  have hBz : B 0 = A := by simp [B]
  have hBs (n : ℕ) : B (n + 1) = B n / 2 := by
    unfold B
    rw [pow_succ]
    ring
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (half_pos zero_lt_one).le
        (half_lt_self zero_lt_one)
    simpa only [B, mul_zero] using hp.const_mul A
  have hbound (n m : ℕ) : ∀ u ∈ Set.Icc 0 T,
      dist (Z (n + m) u) (Z n u) ≤ B n * Real.exp (-c * u) := by
    induction n with
    | zero =>
      intro u hu
      rw [zero_add, hz, hBz]
      cases m with
      | zero =>
        rw [hz, dist_self]
        exact mul_nonneg hA (Real.exp_pos _).le
      | succ m => exact hbase (Z m) (hZ m) u hu
    | succ n ih =>
      intro u hu
      rw [Nat.succ_add]
      have he : B n.succ = B n / 2 := hBs n
      rw [he]
      exact hstep (Z (n + m)) (Z n) (hZ _) (hZ _) (B n) (hB n) ih u hu
  have hpair (u : ℝ) (hu : u ∈ Set.Icc 0 T) {n m : ℕ} (hm : n ≤ m) :
      dist (Z m u) (Z n u) ≤ B n * Real.exp (-c * u) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hbound n k u hu
  have hexp (u : ℝ) (hu : u ∈ Set.Icc 0 T) : Real.exp (-c * u) ≤ 1 := by
    have hh := Real.exp_le_exp.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hu.1)
    rwa [Real.exp_zero] at hh
  have hconv (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      ∃ y : E, Tendsto (fun n => Z n u) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hsmall : ∀ᶠ n in atTop, B n < ε / 2 :=
      hB0.eventually (Iio_mem_nhds (half_pos hε))
    obtain ⟨n, hn⟩ := hsmall.exists
    have hshort (m : ℕ) (hm : n ≤ m) : dist (Z m u) (Z n u) ≤ B n :=
      (hpair u hu hm).trans (mul_le_of_le_one_right (hB n) (hexp u hu))
    refine ⟨n, fun i hi j hj => ?_⟩
    have hj' := hshort j hj
    rw [dist_comm] at hj'
    linarith only [hshort i hi, hj', hn, dist_triangle (Z i u) (Z n u) (Z j u)]
  let τ : ℝ → ℝ := fun u => min (max u 0) T
  have hτ (u : ℝ) : τ u ∈ Set.Icc 0 T :=
    ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩
  have hτc : Continuous τ := (continuous_id.max continuous_const).min continuous_const
  let γ : ℝ → E := fun u => (hconv (τ u) (hτ u)).choose
  have hlim (u : ℝ) : Tendsto (fun n => Z n (τ u)) atTop (𝓝 (γ u)) :=
    (hconv (τ u) (hτ u)).choose_spec
  have hclose (n : ℕ) (u : ℝ) : dist (γ u) (Z n (τ u)) ≤
      B n * Real.exp (-c * τ u) := by
    have hd : Tendsto (fun m => dist (Z m (τ u)) (Z n (τ u))) atTop
        (𝓝 (dist (γ u) (Z n (τ u)))) := (hlim u).dist tendsto_const_nhds
    apply le_of_tendsto hd
    exact (eventually_ge_atTop n).mono fun m hm => hpair _ (hτ u) hm
  have hγ : Continuous γ := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    change Tendsto γ (𝓝 u) (𝓝 (γ u))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he3 : 0 < ε / 3 := by linarith only [hε]
    have hsmall : ∀ᶠ n in atTop, B n < ε / 3 :=
      hB0.eventually (Iio_mem_nhds he3)
    obtain ⟨n, hn⟩ := hsmall.exists
    have hdist (v : ℝ) : dist (γ v) (Z n (τ v)) ≤ B n :=
      (hclose n v).trans (mul_le_of_le_one_right (hB n) (hexp _ (hτ v)))
    have hco : Tendsto (fun v => Z n (τ v)) (𝓝 u) (𝓝 (Z n (τ u))) :=
      ((hZ n).comp hτc).tendsto u
    filter_upwards [Metric.tendsto_nhds.mp hco _ he3] with v hv
    have huu := hdist u
    rw [dist_comm] at huu
    change dist (γ v) (γ u) < ε
    linarith only [hdist v, huu, hn, hv,
      dist_triangle (γ v) (Z n (τ v)) (γ u),
      dist_triangle (Z n (τ v)) (Z n (τ u)) (γ u)]
  refine ⟨γ, hγ, ?_⟩
  have happrox (n : ℕ) (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      dist (γ u) (Z n u) ≤ B n * Real.exp (-c * u) := by
    have hi : τ u = u := by simp only [τ, max_eq_left hu.1, min_eq_left hu.2]
    simpa only [hi] using hclose n u
  intro u hu
  have hlim' : Tendsto (fun n => B n * Real.exp (-c * u)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hB0.mul_const (Real.exp (-c * u))
  have hd : dist (γ u) (P γ u) ≤ 0 := by
    apply ge_of_tendsto hlim'
    refine Eventually.of_forall fun n => ?_
    have hh : dist (P γ u) (Z (n + 1) u) ≤ B n / 2 * Real.exp (-c * u) :=
      hstep γ (Z n) hγ (hZ n) (B n) (hB n) (happrox n) u hu
    have ha := happrox (n + 1) u hu
    rw [hBs] at ha
    have htri := dist_triangle (γ u) (Z (n + 1) u) (P γ u)
    rw [dist_comm (Z (n + 1) u) (P γ u)] at htri
    linarith only [ha, hh, htri]
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

/-- The frozen terminal problem has a solution for any finite horizon.
The velocity is extended constantly in the time argument below zero when
constructing the integral curves. On the prescribed interval it is unchanged. -/
theorem PilotVelocity.exists_frozen_particle [CompleteSpace E]
    (hb : PilotVelocity I e b K L) (hr : r ∈ I) (hT : 0 ≤ T) (x : E) :
    ∃ γ : ℝ → E, γ T = x ∧ ∀ u ∈ Set.Icc 0 T,
      HasDerivWithinAt γ (b u r (γ u)) (Set.Icc 0 T) u := by
  let f : ℝ → E → E := fun u y => b (max u 0) r y
  let P : (ℝ → E) → ℝ → E := fun γ t => x + ∫ u in T..t, f u (γ u)
  have hend (γ : ℝ → E) : P γ T = x := by simp [P]
  have hd (γ : ℝ → E) (hγ : Continuous γ) (u : ℝ) :
      HasDerivAt (P γ) (f u (γ u)) u := by
    have hfc : Continuous (fun t => f t (γ t)) := by
      have hq : Continuous (fun t : ℝ => (max t 0, r, γ t)) :=
        (continuous_id.max continuous_const).prodMk (continuous_const.prodMk hγ)
      apply continuousOn_univ.mp
      exact hb.continuous.comp hq.continuousOn (fun t _ => ⟨le_max_right t 0, hr⟩)
    exact (picard_integral_deriv hfc T u).const_add x
  have hP (γ : ℝ → E) (hγ : Continuous γ) : Continuous (P γ) :=
    continuous_iff_continuousAt.mpr fun u => (hd γ hγ u).continuousAt
  let c := 2 * L + 1
  have hc1 : 1 ≤ c := by dsimp only [c]; linarith only [hb.control.lip_nonneg]
  have hc : 0 ≤ c := zero_le_one.trans hc1
  let A := K * Real.exp (c * T)
  have hA : 0 ≤ A := mul_nonneg hb.control.speed_nonneg (Real.exp_pos _).le
  have hfixed : ∃ γ : ℝ → E, Continuous γ ∧ Set.EqOn γ (P γ) (Set.Icc 0 T) := by
    refine backward_picard_limit hT x P hP hA hc ?_ ?_
    · intro γ hγ u hu
      rw [dist_eq_norm]
      refine weighted_terminal_bound (T := T) (c := c) hA
        (fun a => P γ a - x) (fun a => f a (γ a)) ?_ ?_ ?_ u hu
      · simp only [hend, sub_self]
      · exact fun a => (hd γ hγ a).sub_const x
      · intro a ha
        have he : 1 ≤ Real.exp (c * T) * Real.exp (-c * a) := by
          rw [← Real.exp_add]
          linarith only [Real.add_one_le_exp (c * T + -c * a),
            mul_le_mul_of_nonneg_left ha.2 hc]
        calc
          ‖f a (γ a)‖ ≤ K := hb.control.speed (max a 0) (le_max_right _ _) r hr _
          _ ≤ K * (Real.exp (c * T) * Real.exp (-c * a)) :=
            le_mul_of_one_le_right hb.control.speed_nonneg he
          _ = A * Real.exp (-c * a) := by unfold A; ring
          _ ≤ c * A * Real.exp (-c * a) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA hc1) (Real.exp_pos _).le
    · intro γ η hγ hη D hD hclose u hu
      rw [dist_eq_norm]
      refine weighted_terminal_bound (T := T) (c := c) (D := D / 2)
        (div_nonneg hD zero_le_two) (fun a => P γ a - P η a)
        (fun a => f a (γ a) - f a (η a)) ?_ ?_ ?_ u hu
      · simp only [hend, sub_self]
      · exact fun a => (hd γ hγ a).sub (hd η hη a)
      · intro a ha
        have hdist := hclose a ha
        rw [dist_eq_norm] at hdist
        have hvel : ‖f a (γ a) - f a (η a)‖ ≤ L * ‖γ a - η a‖ :=
          hb.control.space (max a 0) (le_max_right _ _) r hr _ _
        refine hvel.trans ((mul_le_mul_of_nonneg_left hdist hb.control.lip_nonneg).trans ?_)
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        dsimp only [c]
        linarith only [hD]
  obtain ⟨γ, hγ, heq⟩ := hfixed
  refine ⟨P γ, hend γ, ?_⟩
  intro u hu
  have hh : f u (γ u) = b u r (P γ u) := by
    dsimp only [f]
    rw [max_eq_left hu.1, heq hu]
  rw [← hh]
  exact (hd γ hγ u).hasDerivWithinAt

/-- Assemble independently solved particle trajectories for a common
frozen scalar. -/
theorem PilotVelocity.exists_frozen_trajectory [CompleteSpace E]
    (hb : PilotVelocity I e b K L) (hr : r ∈ I) (hT : 0 ≤ T) (X : Fin N → E) :
    ∃ Y : ℝ → Fin N → E, IsFrozenTrajectory b T X r Y := by
  have h := fun i : Fin N => hb.exists_frozen_particle hr hT (X i)
  refine ⟨fun u i => (h i).choose u, ?_, ?_⟩
  · exact funext fun i => (h i).choose_spec.1
  · exact fun u hu i => (h i).choose_spec.2 u hu

/-- A family available for every terminal configuration and every feasible
trial. Values outside I are immaterial to the definition of IsNash. -/
def PilotVelocity.frozenFamily [CompleteSpace E]
    (hb : PilotVelocity I e b K L) (hT : 0 ≤ T) (X : Fin N → E) :
    FrozenFamily I b T X := by
  classical
  have h : ∀ a : ℝ, ∃ P : ℝ → Fin N → E, a ∈ I → IsFrozenTrajectory b T X a P := by
    intro a
    by_cases ha : a ∈ I
    · obtain ⟨P, hP⟩ := hb.exists_frozen_trajectory ha hT X
      exact ⟨P, fun _ => hP⟩
    · exact ⟨fun _ => X, fun ha' => (ha ha').elim⟩
  exact ⟨fun a => (h a).choose,
    fun a ha => ((h a).choose_spec ha).1,
    fun a ha => ((h a).choose_spec ha).2⟩

/-- Realization of the pointwise-bound Nash theorem. The selected level
has an actual trajectory. Any other feasible equilibrium has the same
level and agrees with that trajectory throughout the prescribed interval. -/
theorem empirical_nash_pointwise_realized
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] [Nontrivial E] [NeZero d] [NeZero N]
    {lo hi C R : ℝ} (e : OrthonormalBasis (Fin d) ℝ E)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    {s₀ : Law E → ℝ} {G : Law E → E → ℝ}
    {v : ℝ → (Fin N → E) → ℝ}
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R) (hG : IntrinsicBound G C)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v) :
    ∀ T : ℝ, 0 < T → ∀ᵐ X ∂(configurationLebesgue N e),
      v T X = 0 ∧ v T X ∈ Set.Ioo lo hi ∧
      ∃ Y : ℝ → Fin N → E, IsFrozenTrajectory b T X (v T X) Y ∧
        v T X = s₀ (Law.empirical (Y 0)) ∧
        ∀ a ∈ Set.Ioo lo hi, ∀ Z : ℝ → Fin N → E,
          IsFrozenTrajectory b T X a Z → a = s₀ (Law.empirical (Z 0)) →
          a = v T X ∧ Set.EqOn Z Y (Set.Icc 0 T) := by
  intro T hT
  have h := empirical_nash_pointwise e hI hs hG hb hv T hT
  refine h.mono fun X hx => ?_
  let F := hb.frozenFamily hT.le X
  have hsel := (hx.2.2.2 F).1
  have hY := F.trajectory hsel.1
  refine ⟨hx.1, hsel.1, F.path (v T X), hY, hsel.2, ?_⟩
  intro a ha Z hZ he
  have heq : a = v T X := he.trans
    ((empirical_data_zero hs.linear hG hs.cutoff (Z 0)).trans hx.1.symm)
  refine ⟨heq, ?_⟩
  rw [heq] at hZ
  exact hZ.unique_on hY hb.control hsel.1

/-- Joint continuity of the velocity gives uniform continuity in the
trial near one feasible level along a fixed continuous path. -/
private theorem PilotVelocity.uniform_levels_on_path {lo hi : ℝ}
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {γ : ℝ → E} (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hs : s ∈ Set.Ioo lo hi) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 s, ∀ u ∈ Set.Icc 0 T,
      ‖b u a (γ u) - b u s (γ u)‖ < ε := by
  let l := (lo + s) / 2
  let h := (s + hi) / 2
  have hls : l < s := by dsimp [l]; linarith only [hs.1]
  have hsh : s < h := by dsimp [h]; linarith only [hs.2]
  have hsub : Set.Icc l h ⊆ Set.Ioo lo hi := by
    intro a ha
    have hl : lo < l := by dsimp [l]; linarith only [hs.1]
    have hh : h < hi := by dsimp [h]; linarith only [hs.2]
    exact ⟨hl.trans_le ha.1, ha.2.trans_lt hh⟩
  let D : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc l h
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have h1 : ContinuousOn (fun z : ℝ × ℝ => z.1) D := continuous_fst.continuousOn
  have h2 : ContinuousOn (fun z : ℝ × ℝ => z.2) D := continuous_snd.continuousOn
  have h3 : ContinuousOn (fun z : ℝ × ℝ => γ z.1) D :=
    hγ.comp h1 (fun _ hz => hz.1)
  have hf : ContinuousOn (fun z : ℝ × ℝ => b z.1 z.2 (γ z.1)) D :=
    hb.continuous.comp (h1.prodMk (h2.prodMk h3)) (fun _ hz => ⟨hz.1.1, hsub hz.2⟩)
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp (hD.uniformContinuousOn_of_continuous hf) ε hε
  filter_upwards [Icc_mem_nhds hls hsh, ball_mem_nhds s hδ] with a ha haδ
  intro u hu
  have hd : dist (u, a) (u, s) < δ := by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hδ (mem_ball.mp haδ)
  have hh := hclose (u, a) (show (u, a) ∈ D from ⟨hu, ha⟩)
    (u, s) (show (u, s) ∈ D from ⟨hu, hls.le, hsh.le⟩) hd
  rw [← dist_eq_norm]
  exact hh

/-- The input to the empirical response is continuous in the trial state.
This conclusion holds for every family satisfying the frozen ODE. -/
theorem FrozenFamily.initial_continuousOn {lo hi : ℝ}
    (F : FrozenFamily (Set.Ioo lo hi) b T X)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) (hT : 0 ≤ T) :
    ContinuousOn (fun a => F.path a 0) (Set.Ioo lo hi) := by
  intro s hs
  change Tendsto (fun a => F.path a 0) (𝓝[Set.Ioo lo hi] s) (𝓝 (F.path s 0))
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := Real.exp ((2 * L + 1) * T)
  have hA : 0 < A := Real.exp_pos _
  have hAp : 0 < A + 1 := add_pos hA zero_lt_one
  let δ := ε / (A + 1)
  have hδ : 0 < δ := div_pos hε hAp
  have hscale : A * δ ^ 2 < ε ^ 2 := by
    have hlarge : A < (A + 1) ^ 2 := by nlinarith only [hA, sq_nonneg A]
    have he : (A + 1) * δ = ε := by
      rw [mul_comm]
      exact div_mul_cancel₀ ε hAp.ne'
    calc
      A * δ ^ 2 < (A + 1) ^ 2 * δ ^ 2 :=
        mul_lt_mul_of_pos_right hlarge (pow_pos hδ 2)
      _ = ε ^ 2 := by rw [← mul_pow, he]
  have hc : ContinuousOn (fun u => F.path s u i) (Set.Icc 0 T) :=
    fun u hu => (F.ode s hs u hu i).continuousWithinAt
  have hnear := hb.uniform_levels_on_path hc hs hδ
  filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds]
    with a ha hclose
  have hh := (F.trajectory ha).stability (F.trajectory hs) hb.control ha i
    (ε := δ) (fun u hu => (hclose u hu).le) 0 ⟨le_rfl, hT⟩
  have hnorm : ‖F.path a 0 i - F.path s 0 i‖ ^ 2 + δ ^ 2 ≤ A * δ ^ 2 := by
    simpa [A] using hh
  change dist (F.path a 0 i) (F.path s 0 i) < ε
  rw [dist_eq_norm]
  by_contra hn
  have hge : ε ≤ ‖F.path a 0 i - F.path s 0 i‖ := le_of_not_gt hn
  exact (not_le_of_gt (hnorm.trans_lt hscale))
    ((pow_le_pow_left₀ hε.le hge 2).trans (le_add_of_nonneg_right (sq_nonneg δ)))

/-- Existence of a scalar fixed point uses the continuous empirical lift,
compactness of the reachable ball and the intermediate value theorem.
No intrinsic derivative bound or entropy selection is required here. -/
theorem FrozenFamily.exists_nash [ProperSpace E] [MeasurableSpace E]
    [BorelSpace E] [NeZero N] {lo hi R : ℝ}
    {s₀ : Law E → ℝ} {G : Law E → E → ℝ}
    (F : FrozenFamily (Set.Ioo lo hi) b T X) (hT : 0 ≤ T)
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) :
    ∃ a : ℝ, IsNash s₀ F a := by
  let u : (Fin N → E) → ℝ := fun P => s₀ (Law.empirical P)
  have hu : Continuous u := (hs.empirical N).1.continuous
  have hI (P : Fin N → E) : u P ∈ Set.Ioo lo hi := hs.range _
  let C := closedBall X (K * T)
  have hKT : 0 ≤ K * T := mul_nonneg hb.control.speed_nonneg hT
  have hc : IsCompact C := isCompact_closedBall _ _
  have hne : C.Nonempty := ⟨X, mem_closedBall_self hKT⟩
  have hrange (a : ℝ) (ha : a ∈ Set.Ioo lo hi) : F.path a 0 ∈ C := by
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg hKT).mpr
    intro i
    simpa only [Pi.sub_apply, sub_zero] using
      (F.trajectory ha).travel_bound hb.control ha i 0 ⟨le_rfl, hT⟩
  obtain ⟨P, hP, hmin⟩ := hc.exists_isMinOn hne hu.continuousOn
  obtain ⟨Q, hQ, hmax⟩ := hc.exists_isMaxOn hne hu.continuousOn
  have hle : u P ≤ u Q := hmin hQ
  have hsub : Set.Icc (u P) (u Q) ⊆ Set.Ioo lo hi :=
    fun _ ha => ⟨(hI P).1.trans_le ha.1, ha.2.trans_lt (hI Q).2⟩
  let g : ℝ → ℝ := fun a => a - u (F.path a 0)
  have hg : ContinuousOn g (Set.Icc (u P) (u Q)) := by
    have hcomp : ContinuousOn (fun a => u (F.path a 0)) (Set.Ioo lo hi) :=
      hu.comp_continuousOn (F.initial_continuousOn hb hT)
    exact continuousOn_id.sub (hcomp.mono hsub)
  have hleft : g (u P) ≤ 0 := sub_nonpos.mpr (hmin (hrange _ (hI P)))
  have hright : 0 ≤ g (u Q) := sub_nonneg.mpr (hmax (hrange _ (hI Q)))
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hle hg
    (show (0 : ℝ) ∈ Set.Icc (g (u P)) (g (u Q)) from ⟨hleft, hright⟩)
  exact ⟨a, hsub ha, sub_eq_zero.mp he⟩

/-- A fixed point and its actual terminal-value trajectory exist for
every terminal configuration, independently of the entropy solution. -/
theorem exists_frozen_fixed_point [ProperSpace E] [MeasurableSpace E]
    [BorelSpace E] [NeZero N] {lo hi R : ℝ}
    {s₀ : Law E → ℝ} {G : Law E → E → ℝ}
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hT : 0 ≤ T) (X : Fin N → E) :
    ∃ a ∈ Set.Ioo lo hi, ∃ Y : ℝ → Fin N → E,
      IsFrozenTrajectory b T X a Y ∧ a = s₀ (Law.empirical (Y 0)) := by
  let F := hb.frozenFamily hT X
  obtain ⟨a, ha, he⟩ := F.exists_nash hT hs hb
  exact ⟨a, ha, F.path a, F.trajectory ha, he⟩

end FrozenFlow

end

end FE260





namespace FE260

noncomputable section

open Filter
open scoped ENNReal Topology

section AtomicPerturbations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

namespace Law

/-- The measure of an atomic perturbation, with both weights explicit. -/
theorem mix_point_toMeasure (m : Law E) (z : E) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (m.mix (point z) a).toMeasure = ENNReal.ofReal (1 - a) • m.toMeasure +
      ENNReal.ofReal a • Measure.dirac z := by
  simp only [mix, dite_eq_left ha, point]

/-- An almost everywhere property of a law holds at every atom of
positive mass, including an atom added to a preexisting law. -/
theorem of_ae_mix_point (m : Law E) (z : E) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {P : E → Prop} (h : ∀ᵐ y ∂(m.mix (point z) a).toMeasure, P y) : P z := by
  by_contra hnot
  have hh : (m.mix (point z) a).toMeasure {z} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp h)
    intro y hy
    have he : y = z := Set.mem_singleton_iff.mp hy
    subst y
    exact hnot
  have hdir : Measure.dirac z ({z} : Set E) = 1 := by simp
  simp only [mix_point_toMeasure m z ⟨ha.le, ha1⟩, add_apply,
    smul_apply, smul_eq_mul, hdir, mul_one] at hh
  have hle : ENNReal.ofReal a ≤ (0 : ℝ≥0∞) := by
    calc
      ENNReal.ofReal a ≤ ENNReal.ofReal (1 - a) * m.toMeasure {z} + ENNReal.ofReal a :=
        le_add_of_nonneg_left bot_le
      _ = 0 := hh
  exact (not_lt_of_ge hle) (ENNReal.ofReal_pos.mpr ha)

private theorem squared_dist_integrable (m : Law E) (z : E) :
    Integrable (fun x : E => ‖x - z‖ ^ 2) m.toMeasure := by
  have hi : Integrable (fun x : E => 2 * ‖x‖ ^ 2 + 2 * ‖z‖ ^ 2) m.toMeasure :=
    (m.second.const_mul (2 : ℝ)).add (integrable_const _)
  have hc : Continuous (fun x : E => ‖x - z‖ ^ 2) := by fun_prop
  refine hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  change ‖‖x - z‖ ^ 2‖ ≤ 2 * ‖x‖ ^ 2 + 2 * ‖z‖ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x z) 2
  nlinarith only [hb, sq_nonneg (‖x‖ - ‖z‖)]

/-- Couple the unchanged mass along the diagonal and send the remaining
mass to z. This gives an explicit upper bound for the squared W₂ cost. -/
theorem mix_point_mem_ball (m : Law E) (z : E) {a δ : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (hsmall : a * (∫ x, ‖x - z‖ ^ 2 ∂m.toMeasure) < δ ^ 2) :
    m.mix (point z) a ∈ m.wassersteinBall δ := by
  let f : E → E × E := fun x => (x, x)
  let g : E → E × E := fun x => (x, z)
  have hfc : Continuous f := by
    unfold f
    fun_prop
  have hgc : Continuous g := by
    unfold g
    fun_prop
  have hf := hfc.measurable
  have hg := hgc.measurable
  let π : Measure (E × E) := ENNReal.ofReal (1 - a) • Measure.map f m.toMeasure +
    ENNReal.ofReal a • Measure.map g m.toMeasure
  have hfst : Measure.map Prod.fst π = m.toMeasure := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA]
    simp only [π, add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply hf (measurable_fst hA), Measure.map_apply hg (measurable_fst hA)]
    change ENNReal.ofReal (1 - a) * m.toMeasure A +
      ENNReal.ofReal a * m.toMeasure A = m.toMeasure A
    rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr ha.2) ha.1,
      sub_add_cancel, ENNReal.ofReal_one, one_mul]
  have hsnd : Measure.map Prod.snd π = (m.mix (point z) a).toMeasure := by
    ext A hA
    have hconst : m.toMeasure ((fun _ : E => z) ⁻¹' A) = Measure.dirac z A := by
      by_cases hz : z ∈ A
      · have hu : (fun _ : E => z) ⁻¹' A = Set.univ := by
          ext x
          simp [hz]
        rw [hu]
        simp [hz]
      · have hu : (fun _ : E => z) ⁻¹' A = ∅ := by
          ext x
          simp [hz]
        rw [hu]
        simp [Measure.dirac_apply, hz]
    rw [Measure.map_apply measurable_snd hA, mix_point_toMeasure m z ha]
    simp only [π, add_apply, smul_eq_mul, smul_apply,
      Measure.map_apply hf (measurable_snd hA), Measure.map_apply hg (measurable_snd hA)]
    exact congrArg (fun u : ℝ≥0∞ => ENNReal.ofReal (1 - a) * m.toMeasure A +
      ENNReal.ofReal a * u) hconst
  have hπ : IsProbabilityMeasure π := by
    constructor
    calc
      π Set.univ = (Measure.map Prod.fst π) Set.univ := by
        simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
      _ = 1 := by rw [hfst, measure_univ]
  let cost : E × E → ℝ := fun p => ‖p.1 - p.2‖ ^ 2
  have hcc : Continuous cost := by
    unfold cost
    fun_prop
  have hC (ν : Measure (E × E)) : AEStronglyMeasurable cost ν :=
    hcc.aestronglyMeasurable
  have hi : Integrable cost (Measure.map f m.toMeasure) := by
    refine (integrable_map_measure (hC _) hf.aemeasurable).mpr ?_
    simp [Function.comp_def, cost, f]
  have hj : Integrable cost (Measure.map g m.toMeasure) := by
    refine (integrable_map_measure (hC _) hg.aemeasurable).mpr ?_
    exact m.squared_dist_integrable z
  have hii : Integrable cost (ENNReal.ofReal (1 - a) • Measure.map f m.toMeasure) :=
    hi.smul_measure ENNReal.ofReal_ne_top
  have hjj : Integrable cost (ENNReal.ofReal a • Measure.map g m.toMeasure) :=
    hj.smul_measure ENNReal.ofReal_ne_top
  have hdiag : (∫ p, cost p ∂Measure.map f m.toMeasure) = 0 := by
    rw [integral_map hf.aemeasurable (hC _)]
    simp [cost, f]
  have hjump : (∫ p, cost p ∂Measure.map g m.toMeasure) =
      ∫ x, ‖x - z‖ ^ 2 ∂m.toMeasure := by
    exact integral_map hg.aemeasurable (hC (Measure.map g m.toMeasure))
  refine ⟨hδ, π, hπ, hfst, hsnd, hii.add_measure hjj, ?_⟩
  change (∫ p, cost p ∂π) < δ ^ 2
  unfold π
  rw [integral_add_measure hii hjj]
  simp only [integral_smul_measure, hdiag, hjump, ENNReal.toReal_ofReal ha.1,
    smul_eq_mul, mul_zero, zero_add]
  exact hsmall

/-- A prescribed point can be made an atom in any strict W₂ neighborhood. -/
theorem exists_mix_point_mem_ball (m : Law E) (z : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ m.mix (point z) a ∈ m.wassersteinBall δ := by
  let D := ∫ x, ‖x - z‖ ^ 2 ∂m.toMeasure
  have hD : 0 ≤ D := integral_nonneg fun x => sq_nonneg _
  have hd : 0 < D + 1 := add_pos_of_nonneg_of_pos hD zero_lt_one
  let a := min 1 (δ ^ 2 / (D + 1))
  have ha : 0 < a := lt_min zero_lt_one (div_pos (pow_pos hδ 2) hd)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hb : a * (D + 1) ≤ δ ^ 2 := (le_div_iff₀ hd).mp (min_le_right _ _)
  have hcost : a * D < δ ^ 2 := by linarith only [ha, hb]
  exact ⟨a, ha, ha1, m.mix_point_mem_ball z ⟨ha.le, ha1⟩ hδ hcost⟩

/-- The contribution of the added atom to a nonnegative integral. -/
theorem mix_point_integral_lower (m : Law E) (z : E) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (f : E → ℝ)
    (hi : Integrable f (m.mix (point z) a).toMeasure) (hp : ∀ x, 0 ≤ f x) :
    a * f z ≤ ∫ x, f x ∂(m.mix (point z) a).toMeasure := by
  rw [mix_point_toMeasure m z ha] at hi ⊢
  obtain ⟨h₁, h₂⟩ := integrable_add_measure.mp hi
  rw [integral_add_measure h₁ h₂]
  have he : (∫ x, f x ∂(ENNReal.ofReal a • Measure.dirac z)) = a * f z := by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ha.1, smul_eq_mul]
  rw [he]
  exact le_add_of_nonneg_left (integral_nonneg hp)

private theorem scaled_sq_difference (x y : E) {δ : ℝ} (hδ : 0 ≤ δ) :
    δ * |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ δ ^ 2 * ‖x‖ ^ 2 + (1 + δ) * ‖x - y‖ ^ 2 := by
  have h₁ := norm_add_le (y - x) x
  rw [sub_add_cancel, norm_sub_rev] at h₁
  have h₂ := norm_add_le (x - y) y
  rw [sub_add_cancel] at h₂
  have hd : |‖y‖ - ‖x‖| ≤ ‖x - y‖ :=
    abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
  have hsum : ‖y‖ + ‖x‖ ≤ 2 * ‖x‖ + ‖x - y‖ := by linarith only [h₁]
  have hprod : |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ ‖x - y‖ * (2 * ‖x‖ + ‖x - y‖) := by
    have he : ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) := by ring
    rw [he, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))]
    exact mul_le_mul hd hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hscaled := mul_le_mul_of_nonneg_left hprod hδ
  nlinarith only [hscaled, sq_nonneg (δ * ‖x‖ - ‖x - y‖)]

/-- A coupling estimate for the moment, using a free positive scale.
The estimate requires only integrability of the squared transport cost. -/
theorem moment_coupling_bound (m n : Law E) (π : Measure (E × E))
    (hfst : Measure.map Prod.fst π = m.toMeasure)
    (hsnd : Measure.map Prod.snd π = n.toMeasure)
    (hc : Integrable (fun p : E × E => ‖p.1 - p.2‖ ^ 2) π)
    {δ : ℝ} (hδ : 0 < δ) :
    δ * |n.moment - m.moment| ≤
      δ ^ 2 * m.moment + (1 + δ) * (∫ p, ‖p.1 - p.2‖ ^ 2 ∂π) := by
  let q : E → ℝ := fun y => ‖y‖ ^ 2
  have hqc : Continuous q := by
    unfold q
    fun_prop
  have hq (ν : Measure E) : AEStronglyMeasurable q ν := hqc.aestronglyMeasurable
  have hq₁ := hq (Measure.map Prod.fst π)
  have hq₂ := hq (Measure.map Prod.snd π)
  have hm : Integrable q (Measure.map Prod.fst π) := by
    rw [hfst]
    exact m.second
  have hn : Integrable q (Measure.map Prod.snd π) := by
    rw [hsnd]
    exact n.second
  have h₁ : Integrable (fun p : E × E => q p.1) π :=
    (integrable_map_measure hq₁ measurable_fst.aemeasurable).mp hm
  have h₂ : Integrable (fun p : E × E => q p.2) π :=
    (integrable_map_measure hq₂ measurable_snd.aemeasurable).mp hn
  have hmi : (∫ p, q p.1 ∂π) = m.moment := by
    have he := integral_map measurable_fst.aemeasurable hq₁
    rw [hfst] at he
    exact he.symm
  have hni : (∫ p, q p.2 ∂π) = n.moment := by
    have he := integral_map measurable_snd.aemeasurable hq₂
    rw [hsnd] at he
    exact he.symm
  have hi₁ := h₁.const_mul (δ ^ 2)
  have hi₂ := hc.const_mul (1 + δ)
  have hl : |∫ p, δ * (q p.2 - q p.1) ∂π| ≤
      ∫ p, δ ^ 2 * q p.1 + (1 + δ) * ‖p.1 - p.2‖ ^ 2 ∂π := by
    refine abs_integral_of_bound (f := fun p : E × E => δ * (q p.2 - q p.1))
      (g := fun p : E × E => δ ^ 2 * q p.1 + (1 + δ) * ‖p.1 - p.2‖ ^ 2)
      (hi₁.add hi₂) ?_
    intro p
    rw [abs_mul, abs_of_pos hδ]
    exact scaled_sq_difference p.1 p.2 hδ.le
  rw [integral_const_mul, integral_sub h₂ h₁, integral_add hi₁ hi₂] at hl
  simpa only [integral_const_mul, hmi, hni, abs_mul, abs_of_pos hδ] using hl

/-- Continuity of the second moment for the coupling-based W₂ balls
used in PilotInitial. -/
theorem moment_continuous (m : Law E) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ∈ m.wassersteinBall δ, |n.moment - m.moment| < ε := by
  have hp : 0 < m.moment + 2 := by linarith only [m.moment_nonneg]
  let δ := min 1 (ε / (m.moment + 2))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hp)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (m.moment + 2) ≤ ε := (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  rintro n ⟨_, π, _, hf, hg, hc, hcost⟩
  have hb := m.moment_coupling_bound n π hf hg hc hδ
  have hstrict := mul_lt_mul_of_pos_left hcost (add_pos zero_lt_one hδ)
  have hlim := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg δ)
  have hchoice := mul_le_mul_of_nonneg_left hδ2 hδ.le
  have hmain : δ * |n.moment - m.moment| < δ * ε := by
    linarith only [hb, hstrict, hlim, hchoice]
  by_contra h
  exact (not_le_of_gt hmain) (mul_le_mul_of_nonneg_left (le_of_not_gt h) hδ.le)

end Law

/-- The alternative uniform L²(m) interpretation of the derivative bound. -/
structure IntrinsicL2Bound (G : Law E → E → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  spatial : ∀ m, Differentiable ℝ (G m)
  integrable : ∀ m : Law E, Integrable (fun y => ‖fderiv ℝ (G m) y‖ ^ 2) m.toMeasure
  bound : ∀ m : Law E, (∫ y, ‖fderiv ℝ (G m) y‖ ^ 2 ∂m.toMeasure) ≤ C ^ 2

variable {I : Set ℝ} {s : Law E → ℝ} {G : Law E → E → ℝ} {C R : ℝ}

/-- The L² estimate at an atom loses the factor equal to its mass.
This is the obstruction to a uniform pointwise estimate from L² alone. -/
theorem IntrinsicL2Bound.at_atom (hG : IntrinsicL2Bound G C)
    (m : Law E) (z : E) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    a * ‖fderiv ℝ (G (m.mix (Law.point z) a)) z‖ ^ 2 ≤ C ^ 2 := by
  let n := m.mix (Law.point z) a
  exact (m.mix_point_integral_lower z ha (fun y => ‖fderiv ℝ (G n) y‖ ^ 2)
    (hG.integrable n) (fun y => sq_nonneg _)).trans (hG.bound n)

/-- Joint continuity extends a uniform essential bound to every spatial
point. The approximating laws have an atom at the requested point. -/
theorem PilotInitial.intrinsicBound_of_ae (hs : PilotInitial I s G R)
    (hess : ∀ m : Law E, ∀ᵐ y ∂m.toMeasure, ‖fderiv ℝ (G m) y‖ ≤ C) :
    IntrinsicBound G C := by
  have hbound (m : Law E) (y : E) : ‖fderiv ℝ (G m) y‖ ≤ C := by
    by_contra h
    have hlt := lt_of_not_ge h
    obtain ⟨δ, hδ, hnear⟩ := hs.intrinsic_continuous m y
      (‖fderiv ℝ (G m) y‖ - C) (sub_pos.mpr hlt)
    obtain ⟨a, ha, ha1, hn⟩ := m.exists_mix_point_mem_ball y hδ
    let n := m.mix (Law.point y) a
    have he : ‖fderiv ℝ (G n) y‖ ≤ C :=
      m.of_ae_mix_point y ha ha1 (P := fun w => ‖fderiv ℝ (G n) w‖ ≤ C) (hess n)
    have hclose : ‖fderiv ℝ (G n) y - fderiv ℝ (G m) y‖ <
        ‖fderiv ℝ (G m) y‖ - C :=
      hnear n hn y (by simpa only [sub_self, norm_zero] using hδ)
    have htri := norm_add_le (fderiv ℝ (G m) y - fderiv ℝ (G n) y)
      (fderiv ℝ (G n) y)
    rw [sub_add_cancel, norm_sub_rev] at htri
    linarith only [htri, hclose, he]
  exact ⟨(norm_nonneg _).trans (hbound (Law.point (0 : E)) 0), hs.spatial, hbound⟩

/-- At radius zero, continuity and the cutoff suffice for vanishing,
independently of any derivative norm assumption. -/
theorem PilotInitial.zero_of_radius_zero [Nontrivial E]
    (hs : PilotInitial I s G 0) (m : Law E) : s m = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, hnear⟩ := hs.continuous m |s m| (abs_pos.mpr hne)
  obtain ⟨z, hz⟩ := exists_ne (0 : E)
  obtain ⟨a, ha, ha1, hn⟩ := m.exists_mix_point_mem_ball z hδ
  have hmass : 0 < (m.mix (Law.point z) a).moment := by
    rw [Law.moment_mix_point m z a ⟨ha.le, ha1⟩]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha1) m.moment_nonneg)
      (mul_pos ha (pow_pos (norm_pos_iff.mpr hz) 2))
  have hcut := hs.cutoff (m.mix (Law.point z) a) (by simpa using hmass)
  have hh := hnear _ hn
  rw [hcut, zero_sub, abs_neg] at hh
  exact lt_irrefl _ hh

/-- The realized equilibrium conclusion also holds for the uniform
essential supremum convention, and for arbitrary derivative bounds when
the cutoff radius is zero. -/
theorem empirical_nash_essential_or_zero_radius
    [CompleteSpace E] [Nontrivial E] {d N : ℕ} [NeZero d] [NeZero N]
    {lo hi K L : ℝ} (e : OrthonormalBasis (Fin d) ℝ E)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    {b : ℝ → ℝ → E → E} {v : ℝ → (Fin N → E) → ℝ}
    (hs : PilotInitial (Set.Ioo lo hi) s G R)
    (h : R = 0 ∨ ∃ C : ℝ, ∀ m : Law E, ∀ᵐ y ∂m.toMeasure,
      ‖fderiv ℝ (G m) y‖ ≤ C)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s b v) :
    (∀ m : Law E, s m = 0) ∧
    ∀ T : ℝ, 0 < T → ∀ᵐ X ∂(configurationLebesgue N e),
      v T X = 0 ∧ v T X ∈ Set.Ioo lo hi ∧
      ∃ Y : ℝ → Fin N → E, IsFrozenTrajectory b T X (v T X) Y ∧
        v T X = s (Law.empirical (Y 0)) ∧
        ∀ a ∈ Set.Ioo lo hi, ∀ Z : ℝ → Fin N → E,
          IsFrozenTrajectory b T X a Z → a = s (Law.empirical (Z 0)) →
          a = v T X ∧ Set.EqOn Z Y (Set.Icc 0 T) := by
  have hz : ∀ m : Law E, s m = 0 := by
    rcases h with hR | ⟨A, hess⟩
    · subst R
      exact hs.zero_of_radius_zero
    · exact zero_of_pointwise_intrinsic_bound hs.linear
        (hs.intrinsicBound_of_ae hess) hs.cutoff
  refine ⟨hz, ?_⟩
  intro T hT
  have hdata : ∀ᵐ X ∂(configurationLebesgue N e), s (Law.empirical X) = 0 :=
    Eventually.of_forall fun X => hz (Law.empirical X)
  have hsol := hv.zero_slice_of_zero_data hI hb.control hdata T hT
  refine hsol.mono fun X hx => ?_
  have hvI : v T X ∈ Set.Ioo lo hi := by
    rw [hx]
    exact hI
  obtain ⟨Y, hY⟩ := hb.exists_frozen_trajectory hvI hT.le X
  refine ⟨hx, hvI, Y, hY, hx.trans (hz (Law.empirical (Y 0))).symm, ?_⟩
  intro a ha Z hZ heq
  have haa : a = v T X := heq.trans ((hz (Law.empirical (Z 0))).trans hx.symm)
  rw [haa] at hZ
  exact ⟨haa, hZ.unique_on hY hb.control hvI⟩

end AtomicPerturbations

section MomentFunctionals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- A scalar function of the second moment and its linear functional
derivative, defined on all finite-second-moment laws. -/
def momentDatum (f : ℝ → ℝ) (m : Law E) : ℝ := f m.moment

def momentLinearDerivative (f : ℝ → ℝ) (m : Law E) (y : E) : ℝ :=
  deriv f m.moment * ‖y‖ ^ 2

theorem momentDatum_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (m : Law E) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ∈ m.wassersteinBall δ,
      |momentDatum f n - momentDatum f m| < ε := by
  have hnear := (Metric.tendsto_nhds.mp (hf.tendsto m.moment)) ε hε
  obtain ⟨η, hη, hclose⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨δ, hδ, hδm⟩ := m.moment_continuous η hη
  refine ⟨δ, hδ, ?_⟩
  intro n hn
  have hmem : n.moment ∈ Metric.ball m.moment η := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hδm n hn
  have hh : dist (f n.moment) (f m.moment) < ε := hclose hmem
  rw [Real.dist_eq] at hh
  exact hh

/-- The full segment identity follows by scalar integration along the
affine second moment of the mixture. -/
theorem momentDatum_hasLinearFunctionalDerivative {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) :
    HasLinearFunctionalDerivative (momentDatum (E := E) f) (momentLinearDerivative f) := by
  rw [contDiff_one_iff_deriv] at hf
  intro m n
  let l : ℝ → ℝ := fun a => (1 - a) * m.moment + a * n.moment
  let d := n.moment - m.moment
  let g : ℝ → ℝ := fun a => deriv f (l a) * d
  have hl (a : ℝ) : HasDerivAt l d a := by
    have hh := (((hasDerivAt_id' a).const_sub (1 : ℝ)).mul_const m.moment).add
      ((hasDerivAt_id' a).mul_const n.moment)
    have hd : -(1 : ℝ) * m.moment + 1 * n.moment = d := by
      unfold d
      ring
    rw [hd] at hh
    exact hh
  have hfl (a : ℝ) : HasDerivAt (fun u => f (l u)) (g a) a :=
    (hf.1 (l a)).hasDerivAt.comp a (hl a)
  have hlc : Continuous l := continuous_iff_continuousAt.mpr fun a => (hl a).continuousAt
  have hgc : Continuous g := (hf.2.comp hlc).mul continuous_const
  have heq : ∀ᵐ a ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      g a = segmentPairing (momentLinearDerivative f) m n a := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    unfold segmentPairing momentLinearDerivative
    rw [integral_const_mul, integral_const_mul, Law.moment_mix m n a ha]
    change deriv f (l a) * (n.moment - m.moment) =
      deriv f (l a) * n.moment - deriv f (l a) * m.moment
    exact mul_sub _ _ _
  refine ⟨?_, ?_⟩
  · have hi : Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)) := hgc.integrableOn_Icc
    exact hi.congr heq
  · have hFTC : (∫ a in (0 : ℝ)..1, g a) = f (l 1) - f (l 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun a _ => hfl a) (hgc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one] at hFTC
    rw [← integral_congr_ae heq, integral_Icc_eq_integral_Ioc, hFTC]
    simp [momentDatum, l]

theorem momentLinearDerivative_spatial (f : ℝ → ℝ) (m : Law E) :
    Differentiable ℝ (momentLinearDerivative f m) := by
  unfold momentLinearDerivative
  simp only [← real_inner_self_eq_norm_sq]
  let A : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  change Differentiable ℝ (fun y : E => deriv f m.moment * A y y)
  fun_prop

/-- The spatial differential is represented by twice the position times
the scalar derivative. -/
theorem momentLinearDerivative_fderiv (f : ℝ → ℝ) (m : Law E) (y : E) :
    fderiv ℝ (momentLinearDerivative f m) y =
      (deriv f m.moment * 2) • innerSL ℝ y := by
  apply ContinuousLinearMap.ext
  intro z
  let γ : ℝ → E := fun a => y + a • z
  have hp : HasDerivAt γ z 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hh : Tendsto (fun _ : ℝ => z) (𝓝[≠] (0 : ℝ)) (𝓝 z) := tendsto_const_nhds
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    change a ≠ 0 at ha
    change z = (a - 0)⁻¹ • (y + a • z - (y + (0 : ℝ) • z))
    rw [zero_smul, add_zero, add_sub_cancel_left, sub_zero, smul_smul,
      inv_mul_cancel₀ ha, one_smul]
  have hcomp := ((momentLinearDerivative_spatial f m) (γ 0)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hp
  have hcurve := (curve_norm_sq_deriv hp).const_mul (deriv f m.moment)
  have he : fderiv ℝ (momentLinearDerivative f m) (γ 0) z =
      deriv f m.moment * (2 * inner ℝ (γ 0) z) := hcomp.unique hcurve
  have hg : γ 0 = y := by simp [γ]
  rw [hg] at he
  change fderiv ℝ (momentLinearDerivative f m) y z =
    (deriv f m.moment * 2) * inner ℝ y z
  rw [mul_assoc]
  exact he

/-- Joint continuity of the intrinsic derivative in the W₂ and spatial
variables for moment data. -/
theorem momentLinearDerivative_continuous {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (m : Law E) (y : E) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ∈ m.wassersteinBall δ, ∀ z : E, ‖z - y‖ < δ →
      ‖fderiv ℝ (momentLinearDerivative f n) z -
        fderiv ℝ (momentLinearDerivative f m) y‖ < ε := by
  let A : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let H : ℝ × E → E →L[ℝ] ℝ := fun p => (deriv f p.1 * 2) • A p.2
  have hd : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  have hH : Continuous H :=
    ((hd.comp continuous_fst).mul continuous_const).smul (A.continuous.comp continuous_snd)
  have hnear := Metric.tendsto_nhds.mp (hH.tendsto (m.moment, y)) ε hε
  obtain ⟨η, hη, hclose⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨δ, hδ, hm⟩ := m.moment_continuous η hη
  let r := min δ η
  have hr : 0 < r := lt_min hδ hη
  refine ⟨r, hr, ?_⟩
  intro n hn z hz
  obtain ⟨_, π, hp, hfst, hsnd, hc, hcost⟩ := hn
  have hnd : n ∈ m.wassersteinBall δ := by
    refine ⟨hδ, π, hp, hfst, hsnd, hc, hcost.trans_le ?_⟩
    exact pow_le_pow_left₀ hr.le (min_le_left δ η) 2
  have hmem : (n.moment, z) ∈ Metric.ball (m.moment, y) η := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact max_lt (hm n hnd) (hz.trans_le (min_le_right δ η))
  have hh : dist (H (n.moment, z)) (H (m.moment, y)) < ε := hclose hmem
  rw [momentLinearDerivative_fderiv, momentLinearDerivative_fderiv, ← dist_eq_norm]
  exact hh

private theorem realInnerSL_norm (y : E) : ‖innerSL ℝ y‖ = ‖y‖ := by
  let A : E →L[ℝ] ℝ := innerSL ℝ y
  change ‖A‖ = ‖y‖
  apply le_antisymm
  · refine A.opNorm_le_bound (norm_nonneg _) ?_
    intro z
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm y z
  · by_cases hy : y = 0
    · rw [hy, norm_zero]
      exact norm_nonneg _
    · have h := A.le_opNorm y
      change ‖inner ℝ y y‖ ≤ ‖A‖ * ‖y‖ at h
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        pow_two] at h
      exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hy)

/-- The exact squared L² norm is four times the second moment times
the squared scalar derivative. -/
theorem momentLinearDerivative_norm_sq_integral (f : ℝ → ℝ) (m : Law E) :
    Integrable (fun y => ‖fderiv ℝ (momentLinearDerivative f m) y‖ ^ 2) m.toMeasure ∧
    (∫ y, ‖fderiv ℝ (momentLinearDerivative f m) y‖ ^ 2 ∂m.toMeasure) =
      (deriv f m.moment * 2) ^ 2 * m.moment := by
  have he : (fun y => ‖fderiv ℝ (momentLinearDerivative f m) y‖ ^ 2) =
      (fun y : E => (deriv f m.moment * 2) ^ 2 * ‖y‖ ^ 2) := by
    funext y
    rw [momentLinearDerivative_fderiv, norm_smul, Real.norm_eq_abs,
      realInnerSL_norm, mul_pow, sq_abs]
  constructor
  · rw [he]
    exact m.second.const_mul _
  · rw [he]
    simp only [integral_const_mul, Law.moment]

theorem momentLinearDerivative_L2 {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, 0 ≤ u → (deriv f u * 2) ^ 2 * u ≤ C ^ 2) :
    IntrinsicL2Bound (momentLinearDerivative (E := E) f) C := by
  refine ⟨hC, momentLinearDerivative_spatial f,
    fun m => (momentLinearDerivative_norm_sq_integral f m).1, ?_⟩
  intro m
  rw [(momentLinearDerivative_norm_sq_integral f m).2]
  exact hb m.moment m.moment_nonneg

/-- A concrete profile for distinguishing the derivative norms. -/
def momentProfile (u : ℝ) : ℝ := oneSidedSquare (1 - u) * oneSidedSquare (1 - u)

theorem momentProfile_contDiff : ContDiff ℝ 1 momentProfile := by
  have h : ContDiff ℝ 1 (fun x : ℝ => 1 - x) := by fun_prop
  have hh : ContDiff ℝ 1 (fun x : ℝ => oneSidedSquare (1 - x)) :=
    oneSidedSquare_cutoff.smooth.comp h
  exact hh.mul hh

theorem momentProfile_hasDerivAt (u : ℝ) :
    HasDerivAt momentProfile (-4 * (max (1 - u) 0) ^ 3) u := by
  have h : HasDerivAt (fun x : ℝ => oneSidedSquare (1 - x))
      (2 * max (1 - u) 0 * (-1)) u :=
    (oneSidedSquare_hasDerivAt (1 - u)).comp u ((hasDerivAt_id' u).const_sub 1)
  have hh := h.mul h
  have he : 2 * max (1 - u) 0 * (-1) * oneSidedSquare (1 - u) +
      oneSidedSquare (1 - u) * (2 * max (1 - u) 0 * (-1)) =
      -4 * (max (1 - u) 0) ^ 3 := by
    unfold oneSidedSquare
    rcases le_total (1 - u) 0 with hl | hr
    · rw [max_eq_right hl]
      ring
    · rw [max_eq_left hr]
      ring
  rw [he] at hh
  exact hh

theorem momentProfile_L2 :
    IntrinsicL2Bound (momentLinearDerivative (E := E) momentProfile) 8 := by
  refine momentLinearDerivative_L2 (by linarith) ?_
  intro u hu
  rw [(momentProfile_hasDerivAt u).deriv]
  by_cases h : 1 ≤ u
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have hz : (-4 * (0 : ℝ) ^ 3 * 2) ^ 2 * u = 0 := by ring
    rw [hz]
    exact sq_nonneg _
  have hu1 : u ≤ 1 := (lt_of_not_ge h).le
  have hle : max (1 - u) 0 ≤ 1 := max_le (by linarith only [hu]) zero_le_one
  have h₁ := pow_le_pow_left₀ (le_max_right (1 - u) 0) hle 3
  have hn := pow_nonneg (le_max_right (1 - u) 0) 3
  have h₂ : ((max (1 - u) 0) ^ 3) ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hn h₁ 2
  calc
    _ ≤ (-4 * (max (1 - u) 0) ^ 3 * 2) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hu1
    _ = (8 : ℝ) ^ 2 * ((max (1 - u) 0) ^ 3) ^ 2 := by ring
    _ ≤ (8 : ℝ) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) h₂

theorem momentProfile_cutoff (m : Law E) (hm : (1 : ℝ) ^ 2 < m.moment) :
    momentDatum momentProfile m = 0 := by
  have h : 1 - m.moment ≤ 0 := by linarith only [hm]
  simp [momentDatum, momentProfile, oneSidedSquare, max_eq_right h]

theorem momentProfile_at_origin :
    momentDatum momentProfile (Law.point (0 : E)) = 1 := by
  have hm : (Law.point (0 : E)).moment = 0 := by
    unfold Law.moment
    rw [Law.integral_point (0 : E) (fun y => ‖y‖ ^ 2)]
    simp
  simp [momentDatum, momentProfile, hm, oneSidedSquare]

/-- The moment profile has a genuine linear functional derivative, a
uniform L² bound and a second-moment cutoff. Its derivative admits no
uniform pointwise bound. This isolates the norm distinction independently
of the still separate entropy-selection question for L² data. -/
theorem momentProfile_norm_separation [Nontrivial E] :
    HasLinearFunctionalDerivative (momentDatum (E := E) momentProfile)
      (momentLinearDerivative momentProfile) ∧
    IntrinsicL2Bound (momentLinearDerivative (E := E) momentProfile) 8 ∧
    (∀ m : Law E, (1 : ℝ) ^ 2 < m.moment → momentDatum momentProfile m = 0) ∧
    momentDatum momentProfile (Law.point (0 : E)) = 1 ∧
    ¬ ∃ C : ℝ, IntrinsicBound (momentLinearDerivative (E := E) momentProfile) C := by
  have hlin := momentDatum_hasLinearFunctionalDerivative (E := E) momentProfile_contDiff
  refine ⟨hlin, momentProfile_L2, momentProfile_cutoff, momentProfile_at_origin, ?_⟩
  rintro ⟨C, hG⟩
  have hz := zero_of_pointwise_intrinsic_bound (R := 1) hlin hG
    momentProfile_cutoff (Law.point (0 : E))
  rw [momentProfile_at_origin] at hz
  exact one_ne_zero hz

end MomentFunctionals

end

end FE260



namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

section EmpiricalRegularity

/-- Differentiation preserves vanishing on the exterior of a closed ball. -/
private theorem fderiv_zero_outside
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {A : ℝ} (hg : ∀ x, A < ‖x‖ → g x = 0) :
    ∀ x, A < ‖x‖ → fderiv ℝ g x = 0 := by
  intro x hx
  have hu : ∀ᶠ y in 𝓝 x, A < ‖y‖ :=
    (continuous_norm.tendsto x).eventually (Ioi_mem_nhds hx)
  have he : g =ᶠ[𝓝 x] (fun _ : X => (0 : Y)) := hu.mono fun y hy => hg y hy
  rw [he.fderiv_eq]
  simp

/-- A continuously differentiable map supported in a bounded ball has
an explicit global Lipschitz bound. The target space can itself be a
space of continuous linear maps. -/
private theorem supported_c1_lipschitz_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : X → Y} {A : ℝ} (h₁ : ContDiff ℝ 1 H) (hA : 0 ≤ A)
    (hzero : ∀ x, A < ‖x‖ → H x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : X, ‖H x - H y‖ ≤ B * ‖x - y‖ := by
  have hd : Differentiable ℝ H := h₁.differentiable one_ne_zero
  have hc : Continuous (fderiv ℝ H) := (contDiff_one_iff_fderiv.mp h₁).2
  have hthird : ∀ x, A < ‖x‖ → fderiv ℝ H x = 0 :=
    fderiv_zero_outside hzero
  let D := closedBall (0 : X) A
  have hcompact : IsCompact D := isCompact_closedBall _ _
  have hne : D.Nonempty := ⟨0, mem_closedBall_self hA⟩
  have hcn : Continuous (fun x : X => ‖fderiv ℝ H x‖) := by
    apply Continuous.norm
    exact hc
  obtain ⟨z, _, hmax⟩ := hcompact.exists_isMaxOn hne hcn.continuousOn
  have hb (x : X) : ‖fderiv ℝ H x‖ ≤ ‖fderiv ℝ H z‖ := by
    rcases le_or_gt ‖x‖ A with hx | hx
    · have hx' : x ∈ D := by
        rw [show D = closedBall (0 : X) A from rfl, mem_closedBall, dist_zero_right]
        exact hx
      exact hmax hx'
    · rw [hthird x hx, norm_zero]
      exact norm_nonneg _
  refine ⟨‖fderiv ℝ H z‖, norm_nonneg _, ?_⟩
  intro x y
  have hh := (convex_univ : Convex ℝ (Set.univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hd u) (fun u _ => hb u) (Set.mem_univ y) (Set.mem_univ x)
  simpa only [norm_sub_rev] using hh

/-- A C³ function supported in a bounded ball has a globally Lipschitz
Hessian on a proper normed space. This applies to the particle product
with its ordinary finite-product norm. -/
theorem holderHessian_of_contDiff_three
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {f : X → ℝ} {A : ℝ} (hf : ContDiff ℝ 3 f) (hA : 0 ≤ A)
    (hzero : ∀ x, A < ‖x‖ → f x = 0) : HasHolderHessian f := by
  have h₂ : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right le_rfl
  have h₁ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := h₂.fderiv_right le_rfl
  have hout : ∀ x, A < ‖x‖ → fderiv ℝ (fderiv ℝ f) x = 0 :=
    fderiv_zero_outside (fderiv_zero_outside hzero)
  obtain ⟨B, hB, hbound⟩ := supported_c1_lipschitz_bound h₁ hA hout
  have h23 : (2 : WithTop ENat) ≤ 3 :=
    show (2 : WithTop ENat) ≤ 2 + 1 from le_add_of_nonneg_right zero_le_one
  refine ⟨hf.of_le h23, 1, B, zero_lt_one, le_rfl, hB, ?_⟩
  intro x y
  rw [Real.rpow_one]
  exact hbound x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- A second-moment bound on an empirical law bounds every particle.
The deliberately coarse radius avoids any dependence on a square root. -/
theorem empirical_norm_bound {n : ℕ} [NeZero n] (X : Fin n → E) {R : ℝ}
    (hm : (Law.empirical X).moment ≤ R ^ 2) :
    ‖X‖ ≤ (n : ℝ) * R ^ 2 + 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have ha : 0 ≤ (n : ℝ) * R ^ 2 + 1 :=
    add_nonneg (mul_nonneg hn.le (sq_nonneg _)) zero_le_one
  rw [Law.moment_empirical, ← div_eq_inv_mul] at hm
  have hs := (div_le_iff₀ hn).mp hm
  apply (pi_norm_le_iff_of_nonneg ha).mpr
  intro i
  have hi : ‖X i‖ ^ 2 ≤ ∑ j, ‖X j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖X j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [hi, hs, sq_nonneg (‖X i‖ - 1), sq_nonneg ‖X i‖]

/-- For data with the pilot cutoff, C³ regularity of an empirical lift
suffices for the entire Hölder Hessian condition. -/
theorem empirical_holder_of_three [ProperSpace E]
    {s : Law E → ℝ} {R : ℝ} (hcut : ∀ m : Law E, R ^ 2 < m.moment → s m = 0)
    (n : ℕ) [NeZero n]
    (hf : ContDiff ℝ 3 (fun X : Fin n → E => s (Law.empirical X))) :
    HasHolderHessian (fun X : Fin n → E => s (Law.empirical X)) := by
  refine holderHessian_of_contDiff_three (A := (n : ℝ) * R ^ 2 + 1) hf
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) zero_le_one) ?_
  intro X hx
  apply hcut
  by_contra h
  exact (not_lt_of_ge (empirical_norm_bound X (le_of_not_gt h))) hx

/-- The empirical second moment is a quadratic polynomial in particle
coordinates. -/
theorem empirical_moment_contDiff (n : ℕ) [NeZero n] (k : WithTop ENat) :
    ContDiff ℝ k (fun X : Fin n → E => (Law.empirical X).moment) := by
  simp only [Law.moment_empirical, ← real_inner_self_eq_norm_sq]
  let A : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  change ContDiff ℝ k (fun X : Fin n → E => (n : ℝ)⁻¹ * ∑ i, A (X i) (X i))
  fun_prop

private theorem scalar_contDiff_successor {k : WithTop ENat} (hk : k ≠ ⊤)
    {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (hg : ContDiff ℝ k g) :
    ContDiff ℝ (k + 1) f := by
  have hf : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have he : deriv f = g := funext fun x => (hd x).deriv
  rw [contDiff_succ_iff_deriv]
  simp [hf, he, hg, hk]

private def oneSidedCube (z : ℝ) : ℝ := z * oneSidedSquare z

private theorem oneSidedCube_eq (z : ℝ) : oneSidedCube z = max z 0 ^ 3 := by
  unfold oneSidedCube oneSidedSquare
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz]
    ring
  · rw [max_eq_left hz]
    ring

private theorem oneSidedCube_hasDerivAt (z : ℝ) :
    HasDerivAt oneSidedCube (3 * oneSidedSquare z) z := by
  have hh := (hasDerivAt_id' z).mul (oneSidedSquare_hasDerivAt z)
  have he : 1 * oneSidedSquare z + z * (2 * max z 0) = 3 * oneSidedSquare z := by
    unfold oneSidedSquare
    ring
  rw [he] at hh
  exact hh

private theorem oneSidedCube_smooth : ContDiff ℝ 2 oneSidedCube := by
  have hk : (1 : WithTop ENat) ≠ ⊤ := by intro h; cases h
  exact scalar_contDiff_successor (k := 1) hk oneSidedCube_hasDerivAt
    (contDiff_const.mul oneSidedSquare_cutoff.smooth)

/-- The fourth power of the positive part has three continuous derivatives,
including at the edge of its support. -/
theorem momentProfile_contDiff_three : ContDiff ℝ 3 momentProfile := by
  have hk : (2 : WithTop ENat) ≠ ⊤ := by intro h; cases h
  have hd (u : ℝ) : HasDerivAt momentProfile (-4 * oneSidedCube (1 - u)) u := by
    rw [oneSidedCube_eq]
    exact momentProfile_hasDerivAt u
  have hlin : ContDiff ℝ 2 (fun u : ℝ => 1 - u) := by fun_prop
  exact scalar_contDiff_successor (k := 2) hk hd
    (contDiff_const.mul (oneSidedCube_smooth.comp hlin))

theorem momentProfile_range (u : ℝ) (hu : 0 ≤ u) :
    momentProfile u ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := oneSidedSquare_cutoff.nonneg (1 - u)
  have h1 : oneSidedSquare (1 - u) ≤ 1 := by
    have h : 1 - u ≤ 1 := sub_le_self _ hu
    exact (mul_le_of_le_one_left (le_max_right (1 - u) 0) h).trans
      (max_le h zero_le_one)
  exact ⟨mul_nonneg h0 h0, (mul_le_of_le_one_right h0 h1).trans h1⟩

def scaledMomentProfile (a u : ℝ) : ℝ := a * momentProfile u

/-- Multiplying the profile by a positive amplitude places it inside any
prescribed pilot interval. The derivative estimate scales by the same
factor, with no change in cutoff radius. -/
theorem scaledMomentProfile_pilot [ProperSpace E] {lo hi a : ℝ}
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (ha : 0 < a) (hahi : a < hi) :
    PilotInitial (Set.Ioo lo hi) (momentDatum (E := E) (scaledMomentProfile a))
      (momentLinearDerivative (scaledMomentProfile a)) 1 ∧
    IntrinsicL2Bound (momentLinearDerivative (E := E) (scaledMomentProfile a)) (a * 8) := by
  let f := scaledMomentProfile a
  have hf : ContDiff ℝ 3 f := contDiff_const.mul momentProfile_contDiff_three
  have hf1 : ContDiff ℝ 1 f := contDiff_const.mul momentProfile_contDiff
  have hcut (m : Law E) (hm : (1 : ℝ) ^ 2 < m.moment) : momentDatum f m = 0 := by
    change a * momentDatum momentProfile m = 0
    rw [momentProfile_cutoff m hm, mul_zero]
  have hr (m : Law E) : momentDatum f m ∈ Set.Icc (0 : ℝ) a := by
    have h := momentProfile_range m.moment m.moment_nonneg
    exact ⟨mul_nonneg ha.le h.1, mul_le_of_le_one_right ha.le h.2⟩
  constructor
  · refine ⟨fun m => ⟨hI.1.trans_le (hr m).1, (hr m).2.trans_lt hahi⟩,
      ⟨a, ?_⟩, hcut, momentDatum_hasLinearFunctionalDerivative hf1,
      momentLinearDerivative_spatial f, momentDatum_continuous hf1.continuous,
      momentLinearDerivative_continuous hf1, ?_⟩
    · intro m
      change |momentDatum f m| ≤ a
      rw [abs_of_nonneg (hr m).1]
      exact (hr m).2
    · intro n hn
      exact empirical_holder_of_three hcut n (hf.comp (empirical_moment_contDiff n 3))
  · refine ⟨mul_nonneg ha.le (by linarith), momentLinearDerivative_spatial f,
      fun m => (momentLinearDerivative_norm_sq_integral f m).1, ?_⟩
    intro m
    have hb := (momentProfile_L2 (E := E)).bound m
    rw [(momentLinearDerivative_norm_sq_integral momentProfile m).2] at hb
    have hd : deriv f m.moment = a * deriv momentProfile m.moment :=
      (((contDiff_one_iff_deriv.mp momentProfile_contDiff).1 m.moment).hasDerivAt.const_mul a).deriv
    change (∫ y, ‖fderiv ℝ (momentLinearDerivative f m) y‖ ^ 2 ∂m.toMeasure) ≤ _
    rw [(momentLinearDerivative_norm_sq_integral f m).2, hd]
    calc
      _ = a ^ 2 * ((deriv momentProfile m.moment * 2) ^ 2 * m.moment) := by ring
      _ ≤ a ^ 2 * 8 ^ 2 := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
      _ = (a * 8) ^ 2 := by rw [mul_pow]

/-- The two interpretations of boundedness differ even after imposing all
pilot initial-data assumptions, simultaneously at every empirical size.
No alternative linear derivative of these data can have a uniform
pointwise intrinsic bound. -/
theorem exists_nonzero_pilot_L2 [ProperSpace E] [Nontrivial E]
    {lo hi : ℝ} (hI : (0 : ℝ) ∈ Set.Ioo lo hi) :
    ∃ s : Law E → ℝ, ∃ G : Law E → E → ℝ, ∃ C : ℝ,
      PilotInitial (Set.Ioo lo hi) s G 1 ∧ IntrinsicL2Bound G C ∧
      0 < s (Law.point (0 : E)) ∧
      (∀ (n : ℕ) [NeZero n], 0 < s (Law.empirical (0 : Fin n → E))) ∧
      (¬ ∃ B : ℝ, ∀ m : Law E, ∀ᵐ y ∂m.toMeasure, ‖fderiv ℝ (G m) y‖ ≤ B) ∧
      ∀ G' : Law E → E → ℝ, HasLinearFunctionalDerivative s G' →
        ∀ B : ℝ, ¬ IntrinsicBound G' B := by
  let a := hi / 2
  have ha : 0 < a := half_pos hI.2
  have hahi : a < hi := half_lt_self hI.2
  let s : Law E → ℝ := momentDatum (scaledMomentProfile a)
  let G : Law E → E → ℝ := momentLinearDerivative (scaledMomentProfile a)
  obtain ⟨hs, hG⟩ := scaledMomentProfile_pilot (E := E) hI ha hahi
  have hp : 0 < s (Law.point (0 : E)) := by
    change 0 < a * momentDatum momentProfile (Law.point (0 : E))
    rw [momentProfile_at_origin, mul_one]
    exact ha
  have hno (G' : Law E → E → ℝ) (hlin : HasLinearFunctionalDerivative s G')
      (B : ℝ) (hb : IntrinsicBound G' B) : False := by
    have hh := zero_of_pointwise_intrinsic_bound hlin hb hs.cutoff (Law.point (0 : E))
    exact hp.ne' hh
  refine ⟨s, G, a * 8, hs, hG, hp, ?_, ?_, hno⟩
  · intro n hn
    simpa [s, momentDatum, scaledMomentProfile, Law.moment_empirical,
      momentProfile, oneSidedSquare] using ha
  · rintro ⟨B, hb⟩
    exact hno G hs.linear B (hs.intrinsicBound_of_ae hb)

end EmpiricalRegularity

section ExtremeLevels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Twice the gap from an extreme a after clipping at a nearby level k.
The orientation is +1 for an upper extreme and -1 for a lower extreme. -/
def extremeGap (σ a k r : ℝ) : ℝ := σ * (2 * a - k - r) - |r - k|

/-- The corresponding flux formed from the weak flux and one Kružkov flux. -/
def extremeGapFlux (F : ℝ → E) (σ a k r : ℝ) : E :=
  σ • ((2 : ℝ) • F a - F k - F r) - entropySign r k • (F r - F k)

private theorem oriented_entropy_sign {σ r k : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : 0 ≤ σ * (r - k)) :
    |r - k| = σ * (r - k) ∧ ∀ F : ℝ → E,
      entropySign r k • (F r - F k) = σ • (F r - F k) := by
  rcases hσ with rfl | rfl
  · have hk : k ≤ r := by linarith only [h]
    refine ⟨by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hk)], ?_⟩
    intro F
    rcases hk.eq_or_lt with he | hl
    · subst r
      simp
    · rw [entropySign, ite_eq_left hl]
  · have hk : r ≤ k := by linarith only [h]
    refine ⟨by rw [neg_one_mul, abs_of_nonpos (sub_nonpos.mpr hk)], ?_⟩
    intro F
    rcases hk.eq_or_lt with he | hl
    · subst r
      simp
    · rw [entropySign, ite_eq_right (not_lt.mpr hk), ite_eq_left hl]

/-- Both truncations reduce to a difference with a level on the short
segment between k and a. The original state r may be far from a. -/
theorem extremeGap_representation {σ a k r : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hk : 0 < σ * (a - k)) (hr : 0 ≤ σ * (a - r)) :
    ∃ z ∈ Set.uIcc k a, |a - z| = σ * (a - z) ∧
      extremeGap σ a k r = 2 * |a - z| ∧ (z = a ↔ r = a) ∧
      ∀ F : ℝ → E, extremeGapFlux F σ a k r = (σ * 2) • (F a - F z) := by
  by_cases h : 0 ≤ σ * (r - k)
  · obtain ⟨habs, he⟩ := oriented_entropy_sign (E := E) hσ h
    have har := (oriented_entropy_sign (E := E) hσ hr).1
    refine ⟨r, ?_, har, ?_, Iff.rfl, ?_⟩
    · change min k a ≤ r ∧ r ≤ max k a
      rcases hσ with hσ | hσ
      · rw [hσ] at h hr
        exact ⟨(min_le_left _ _).trans (by linarith only [h]),
          (show r ≤ a by linarith only [hr]).trans (le_max_right _ _)⟩
      · rw [hσ] at h hr
        exact ⟨(min_le_right _ _).trans (by linarith only [hr]),
          (show r ≤ k by linarith only [h]).trans (le_max_left _ _)⟩
    · rw [extremeGap, habs, har]
      ring
    · intro F
      rw [extremeGapFlux, he F, ← smul_sub, mul_smul]
      congr 1
      simp only [two_smul ℝ]
      abel
  · have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    have h' : 0 ≤ -σ * (r - k) := by linarith only [h]
    obtain ⟨habs, he⟩ := oriented_entropy_sign (E := E) hσ' h'
    have hak := (oriented_entropy_sign (E := E) hσ hk.le).1
    have hne : k ≠ a := by
      intro heq
      rw [heq, sub_self, mul_zero] at hk
      exact lt_irrefl _ hk
    have hrne : r ≠ a := by
      intro heq
      rw [heq] at h
      exact h hk.le
    refine ⟨k, ⟨min_le_left _ _, le_max_left _ _⟩, hak, ?_,
      ⟨fun hka => (hne hka).elim, fun hra => (hrne hra).elim⟩, ?_⟩
    · rw [extremeGap, habs, hak]
      ring
    · intro F
      rw [extremeGapFlux, he F, neg_smul, sub_neg_eq_add, ← smul_add, mul_smul]
      congr 1
      simp only [two_smul ℝ]
      abel

/-- The flux of the clipped gap travels within ε of the velocity W when
all velocities between the two clipping levels are within ε of W.
The estimate covers either orientation and nonhomogeneous velocities. -/
theorem extremeGap_velocity_bound [CompleteSpace E]
    {b : ℝ → ℝ → E → E} {lo hi K L t σ a k r ε : ℝ}
    (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (ht : 0 ≤ t)
    (haI : a ∈ Set.Ioo lo hi) (hkI : k ∈ Set.Ioo lo hi)
    (hσ : σ = 1 ∨ σ = -1) (hk : 0 < σ * (a - k)) (hr : 0 ≤ σ * (a - r))
    (y W : E) (hclose : ∀ u ∈ Set.uIcc k a, ‖b t u y - W‖ ≤ ε) :
    0 ≤ extremeGap σ a k r ∧ (extremeGap σ a k r = 0 ↔ r = a) ∧
    ‖extremeGapFlux (fun u => velocityPrimitive b t u y) σ a k r -
      extremeGap σ a k r • W‖ ≤ ε * extremeGap σ a k r := by
  obtain ⟨z, hz, hd, hg, he, hF⟩ := extremeGap_representation (E := E) hσ hk hr
  have hsub : Set.uIcc k a ⊆ Set.Ioo lo hi := by
    intro u hu
    change min k a ≤ u ∧ u ≤ max k a at hu
    exact ⟨(lt_min hkI.1 haI.1).trans_le hu.1, hu.2.trans_lt (max_lt hkI.2 haI.2)⟩
  have hzsub : Set.uIcc z a ⊆ Set.uIcc k a := by
    intro u hu
    change min k a ≤ z ∧ z ≤ max k a at hz
    change min z a ≤ u ∧ u ≤ max z a at hu
    exact ⟨(le_min hz.1 (min_le_right _ _)).trans hu.1,
      hu.2.trans (max_le hz.2 (le_max_right _ _))⟩
  have hi₁ : IntervalIntegrable (fun u => b t u y) volume (0 : ℝ) z :=
    ((hb.levels t ht y).mono (open_interval_segment hI (hsub hz))).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun u => b t u y) volume z a :=
    ((hb.levels t ht y).mono (fun _ hu => hsub (hzsub hu))).intervalIntegrable
  have hW : IntervalIntegrable (fun _ : ℝ => W) volume z a :=
    continuous_const.intervalIntegrable _ _
  have hest : ‖velocityPrimitive b t a y - velocityPrimitive b t z y -
      (a - z) • W‖ ≤ ε * |a - z| := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u => b t u y - W) (a := z) (b := a)
      (fun u hu => hclose u (hzsub ⟨by linarith only [hu.1], hu.2⟩))
    rw [intervalIntegral.integral_sub hi₂ hW, intervalIntegral.integral_const] at hh
    unfold velocityPrimitive
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, add_sub_cancel_left]
    simpa only [mul_comm] using hh
  rw [hg, hF]
  refine ⟨mul_nonneg zero_le_two (abs_nonneg _), ?_, ?_⟩
  · constructor
    · intro hzero
      apply he.mp
      have hh : |a - z| = 0 := by linarith only [hzero]
      exact (sub_eq_zero.mp (abs_eq_zero.mp hh)).symm
    · intro hr'
      rw [he.mpr hr', sub_self, abs_zero, mul_zero]
  · have hscale : (2 * |a - z|) • W = (σ * 2) • ((a - z) • W) := by
      have hh : 2 * |a - z| = σ * 2 * (a - z) := by rw [hd]; ring
      rw [hh, mul_smul]
    have hσ₂ : |σ * 2| = 2 := by rcases hσ with rfl | rfl <;> norm_num
    rw [hscale, ← smul_sub, norm_smul, Real.norm_eq_abs, hσ₂]
    calc
      _ ≤ 2 * (ε * |a - z|) := mul_le_mul_of_nonneg_left hest zero_le_two
      _ = _ := by ring

end ExtremeLevels

section MovingTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}

/-- A time factor increasing on (0,1) and vanishing from time 2 onwards. -/
def tubeTime (t : ℝ) : ℝ := t * t * oneSidedSquare (2 - t)

def tubeSlope (t : ℝ) : ℝ :=
  2 * t * oneSidedSquare (2 - t) + t * t * (2 * max (2 - t) 0 * (-1))

def tubeArgument (A : ℝ) (γ : ℝ → Fin N → E) (t : ℝ) (X : Fin N → E) : ℝ :=
  A * (1 + t) - ∑ i, ‖X i - γ t i‖ ^ 2

def tubeWeight (A : ℝ) (γ : ℝ → Fin N → E) (t : ℝ) (X : Fin N → E) : ℝ :=
  tubeTime t * oneSidedSquare (tubeArgument A γ t X)

private theorem tubeTime_deriv (t : ℝ) : HasDerivAt tubeTime (tubeSlope t) t := by
  have hsq : HasDerivAt (fun u : ℝ => u * u) (2 * t) t := by
    have hh := (hasDerivAt_id' t).mul (hasDerivAt_id' t)
    simp only [one_mul, mul_one] at hh
    rw [two_mul]
    exact hh
  have hp : HasDerivAt (fun u : ℝ => oneSidedSquare (2 - u))
      (2 * max (2 - t) 0 * (-1)) t :=
    (oneSidedSquare_hasDerivAt (2 - t)).comp t ((hasDerivAt_id' t).const_sub 2)
  exact hsq.mul hp

private theorem tubeSlope_pos {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    0 < tubeSlope t := by
  have h : 0 < 2 - t := by linarith only [ht1]
  have he : tubeSlope t = 4 * t * (2 - t) * (1 - t) := by
    unfold tubeSlope oneSidedSquare
    rw [max_eq_left h.le]
    ring
  rw [he]
  exact mul_pos (mul_pos (mul_pos (by linarith) ht) h) (sub_pos.mpr ht1)

theorem tubeWeight_isTest {A : ℝ} (hA : 0 ≤ A) {γ : ℝ → Fin N → E}
    (hγ : ContDiff ℝ 1 γ) : IsEntropyTest 1 (tubeWeight A γ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hp := oneSidedSquare_cutoff.smooth
    unfold tubeWeight tubeTime tubeArgument
    simp only [← real_inner_self_eq_norm_sq]
    let L : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    change ContDiff ℝ 1 (fun z : ℝ × (Fin N → E) =>
      z.1 * z.1 * oneSidedSquare (2 - z.1) * oneSidedSquare
        (A * (1 + z.1) - ∑ i, L (z.2 i - γ z.1 i) (z.2 i - γ z.1 i)))
    fun_prop
  · intro t ht X
    exact mul_nonneg (mul_nonneg (mul_nonneg ht ht) (oneSidedSquare_cutoff.nonneg _))
      (oneSidedSquare_cutoff.nonneg _)
  · have hne : (Set.Icc (0 : ℝ) 2).Nonempty := ⟨0, le_rfl, zero_le_two⟩
    obtain ⟨u, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hγ.continuous.norm.continuousOn
    let R := ‖γ u‖ + 3 * A + 3
    have hR : 2 < R := by unfold R; linarith only [hA, norm_nonneg (γ u)]
    refine ⟨R, by linarith only [hR], ?_⟩
    intro t ht X hout
    by_cases ht2 : t < 2
    · have hm : ‖γ t‖ ≤ ‖γ u‖ := hmax (show t ∈ Set.Icc (0 : ℝ) 2 from ⟨ht, ht2.le⟩)
      rcases hout with hr | ⟨i, hi⟩
      · exact (not_lt_of_ge hr (ht2.trans hR)).elim
      · have hiγ : ‖γ t i‖ ≤ ‖γ t‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg (γ t))).mp le_rfl i
        have htri := norm_add_le (X i - γ t i) (γ t i)
        rw [sub_add_cancel] at htri
        have hd : 3 * A + 3 ≤ ‖X i - γ t i‖ := by
          unfold R at hi
          linarith only [hi, htri, hiγ, hm]
        have hd2 : 3 * A ≤ ‖X i - γ t i‖ ^ 2 := by
          nlinarith only [hd, hA, sq_nonneg (‖X i - γ t i‖ - 1)]
        have hs : ‖X i - γ t i‖ ^ 2 ≤ ∑ j, ‖X j - γ t j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ‖X j - γ t j‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have hz : tubeArgument A γ t X ≤ 0 := by
          unfold tubeArgument
          linarith only [hd2, hs, mul_le_mul_of_nonneg_left ht2.le hA]
        rw [tubeWeight, oneSidedSquare_cutoff.zero _ hz, mul_zero]
    · have h : 2 - t ≤ 0 := sub_nonpos.mpr (le_of_not_gt ht2)
      simp [tubeWeight, tubeTime, oneSidedSquare_cutoff.zero _ h]

private theorem tubeArgument_time (A : ℝ) (γ : ℝ → Fin N → E)
    (t : ℝ) (X V : Fin N → E) (hd : ∀ i, HasDerivAt (fun u => γ u i) (V i) t) :
    HasDerivAt (fun u => tubeArgument A γ u X)
      (A - -2 * radialPair (X - γ t) V) t := by
  have hi (i : Fin N) : HasDerivAt (fun u => ‖X i - γ u i‖ ^ 2)
      (-2 * inner ℝ (X i - γ t i) (V i)) t := by
    have hh := curve_norm_sq_deriv ((hd i).const_sub (X i))
    simpa only [inner_neg_right, mul_neg, neg_mul] using hh
  have hs (s : Finset (Fin N)) : HasDerivAt (fun u => ∑ i ∈ s, ‖X i - γ u i‖ ^ 2)
      (∑ i ∈ s, -2 * inner ℝ (X i - γ t i) (V i)) t := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasDerivAt_const _ _
    | @insert i s hnot ih =>
      simp only [Finset.sum_insert hnot]
      exact (hi i).add ih
  have hc : HasDerivAt (fun u : ℝ => A * (1 + u)) A t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_add (1 : ℝ)).const_mul A
  have hh := hs Finset.univ
  rw [← Finset.mul_sum] at hh
  exact hc.sub hh

private theorem tubeArgument_space (A : ℝ) (γ : ℝ → Fin N → E)
    (t : ℝ) (X Q : Fin N → E) :
    HasDerivAt (fun r : ℝ => tubeArgument A γ t (X + r • Q))
      (-(2 * radialPair (X - γ t) Q)) 0 := by
  have hh := (radialEnergy_line 0 (X - γ t) Q).sub_const
    (1 + (N : ℝ) * (0 : ℝ) ^ 2)
  simp only [radialEnergy, add_sub_cancel_left] at hh
  have he : (fun r : ℝ => tubeArgument A γ t (X + r • Q)) =
      (fun r : ℝ => A * (1 + t) - ∑ i, ‖(X - γ t + r • Q) i‖ ^ 2) := by
    funext r
    simp only [tubeArgument, Pi.add_apply, Pi.sub_apply, add_sub_right_comm]
  rw [he]
  exact hh.const_sub _

/-- In a moving ball, the spatial contribution depends on the flux relative
 to the center velocity. The density and flux in the tested inequality are
 the negatives of the nonnegative gap and its associated flux. -/
theorem tube_signed_integrand (A : ℝ) (γ : ℝ → Fin N → E) (t : ℝ)
    (X V Q : Fin N → E) (w S : ℝ)
    (hd : ∀ i, HasDerivAt (fun u => γ u i) (V i) t) :
    entropyIntegrand (tubeWeight A γ) t X (-w) (-Q) S =
      -(tubeSlope t * oneSidedSquare (tubeArgument A γ t X) * w) -
        tubeTime t * (2 * max (tubeArgument A γ t X) 0) *
          (A * w - 2 * radialPair (X - γ t) (Q - w • V)) +
        S * (tubeTime t * oneSidedSquare (tubeArgument A γ t X)) := by
  have ht : HasDerivAt (fun u => tubeWeight A γ u X)
      (tubeSlope t * oneSidedSquare (tubeArgument A γ t X) + tubeTime t *
        (2 * max (tubeArgument A γ t X) 0 * (A - -2 * radialPair (X - γ t) V))) t := by
    have harg := tubeArgument_time A γ t X V hd
    have hp := cutoff_comp_deriv oneSidedSquare_cutoff harg
    rw [(oneSidedSquare_hasDerivAt _).deriv] at hp
    have hh := (tubeTime_deriv t).mul hp
    exact hh
  have hs : HasDerivAt (fun r : ℝ => tubeWeight A γ t (X + r • (-Q)))
      (tubeTime t * (2 * max (tubeArgument A γ t X) 0 *
        (-(2 * radialPair (X - γ t) (-Q))))) 0 := by
    have harg := tubeArgument_space A γ t X (-Q)
    have hp := cutoff_comp_deriv oneSidedSquare_cutoff harg
    rw [(oneSidedSquare_hasDerivAt _).deriv] at hp
    have hh := hp.const_mul (tubeTime t)
    simp only [zero_smul, add_zero] at hh
    exact hh
  have hn : radialPair (X - γ t) (-Q) = -radialPair (X - γ t) Q := by
    simp only [radialPair, Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib]
  have hsub : radialPair (X - γ t) (Q - w • V) =
      radialPair (X - γ t) Q - w * radialPair (X - γ t) V := by
    simp only [radialPair, Pi.sub_apply, Pi.smul_apply, inner_sub_right,
      inner_smul_right, Finset.sum_sub_distrib, Finset.mul_sum]
  unfold entropyIntegrand
  rw [ht.deriv, hs.deriv, hn, hsub]
  unfold tubeWeight
  have scalar (u du p dp q r : ℝ) :
      -w * (du * p + u * (dp * (A - -2 * r))) +
        u * (dp * (-(2 * (-q)))) + S * (u * p) =
      -(du * p * w) - u * dp * (A * w - 2 * (q - w * r)) +
        S * (u * p) := by ring
  exact scalar (tubeTime t) (tubeSlope t) (oneSidedSquare (tubeArgument A γ t X))
    (2 * max (tubeArgument A γ t X) 0) (radialPair (X - γ t) Q)
    (radialPair (X - γ t) V)

/-- The expanding ball absorbs a small error in the transport velocity.
This is a finite sum of scalar Young inequalities. -/
private theorem tube_speed_bound {A ε w : ℝ} (W P : Fin N → E)
    (hw : 0 ≤ w) (hq : ∀ i, ‖P i‖ ≤ ε * w)
    (hm : (∑ i, ‖W i‖ ^ 2) ≤ 3 * A) (hA : 16 * (N : ℝ) * ε ^ 2 ≤ A) :
    2 * radialPair W P ≤ A * w := by
  have hi (i : Fin N) : 2 * inner ℝ (W i) (P i) ≤
      (4 * ε ^ 2 + ‖W i‖ ^ 2 * (1 / 4)) * w := by
    have hb : inner ℝ (W i) (P i) ≤ ‖W i‖ * (ε * w) :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)))
    have hy : 2 * ‖W i‖ * ε ≤ 4 * ε ^ 2 + ‖W i‖ ^ 2 * (1 / 4) := by
      nlinarith only [sq_nonneg (‖W i‖ - 4 * ε)]
    linarith only [hb, mul_le_mul_of_nonneg_right hy hw]
  unfold radialPair
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, (4 * ε ^ 2 + ‖W i‖ ^ 2 * (1 / 4)) * w :=
      Finset.sum_le_sum fun i _ => hi i
    _ ≤ A * w := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hw
      linarith only [hm, hA]

private theorem tube_integrand_sign {A ε w S t : ℝ}
    (γ : ℝ → Fin N → E) (X V Q : Fin N → E)
    (hA : 16 * (N : ℝ) * ε ^ 2 ≤ A) (ht : 0 < t)
    (hd : ∀ i, HasDerivAt (fun u => γ u i) (V i) t)
    (hlocal : t < 2 → 0 < tubeArgument A γ t X →
      0 ≤ w ∧ (∀ i, ‖Q i - w • V i‖ ≤ ε * w) ∧ S ≤ 0 ∧ (1 ≤ t → w = 0)) :
    entropyIntegrand (tubeWeight A γ) t X (-w) (-Q) S ≤ 0 ∧
    (t < 1 → 0 < tubeArgument A γ t X →
      entropyIntegrand (tubeWeight A γ) t X (-w) (-Q) S = 0 → w = 0) := by
  rw [tube_signed_integrand A γ t X V Q w S hd]
  have hA0 : 0 ≤ A := (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 16)
    (Nat.cast_nonneg N)) (sq_nonneg ε)).trans hA
  by_cases ht2 : t < 2
  · by_cases hz : 0 < tubeArgument A γ t X
    · obtain ⟨hw, hq, hs, hlate⟩ := hlocal ht2 hz
      have hm : (∑ i, ‖(X - γ t) i‖ ^ 2) ≤ 3 * A := by
        unfold tubeArgument at hz
        simp only [Pi.sub_apply]
        linarith only [hz, mul_le_mul_of_nonneg_left ht2.le hA0]
      have hb : 0 ≤ A * w - 2 * radialPair (X - γ t) (Q - w • V) :=
        sub_nonneg.mpr (tube_speed_bound (X - γ t) (Q - w • V) hw hq hm hA)
      have htime : 0 ≤ tubeTime t :=
        mul_nonneg (mul_nonneg ht.le ht.le) (oneSidedSquare_cutoff.nonneg _)
      have h₁ := mul_nonneg (mul_nonneg htime
        (mul_nonneg zero_le_two (le_max_right (tubeArgument A γ t X) 0))) hb
      have h₂ := mul_nonpos_of_nonpos_of_nonneg hs
        (mul_nonneg htime (oneSidedSquare_cutoff.nonneg (tubeArgument A γ t X)))
      by_cases ht1 : t < 1
      · have h₃ := mul_pos (tubeSlope_pos ht ht1) (oneSidedSquare_cutoff.pos _ hz)
        constructor
        · linarith only [h₁, h₂, mul_nonneg h₃.le hw]
        · intro _ _ heq
          by_contra hne
          have hp := mul_pos h₃ (lt_of_le_of_ne hw (Ne.symm hne))
          linarith only [h₁, h₂, hp, heq]
      · have h₃ : tubeSlope t * oneSidedSquare (tubeArgument A γ t X) * w = 0 := by
          rw [hlate (le_of_not_gt ht1), mul_zero]
        exact ⟨by linarith only [h₁, h₂, h₃], fun hlt => (ht1 hlt).elim⟩
    · have hle := le_of_not_gt hz
      simp [oneSidedSquare, max_eq_right hle, hz]
  · have hle : 2 - t ≤ 0 := sub_nonpos.mpr (le_of_not_gt ht2)
    have hn : ¬t < 1 := by linarith only [ht2]
    simp [tubeTime, tubeSlope, oneSidedSquare, max_eq_right hle, hn]

/-- Backward propagation of a zero gap in a moving ball. The center is
arbitrary, and only the relative flux inside the ball is controlled.
The late-time hypothesis concerns the open tube during [1,2), while the
conclusion concerns almost every point of the earlier tube. -/
theorem backward_zero_in_tube_single [MeasurableSpace E]
    {μ : Measure (Fin N → E)} {A ε : ℝ}
    (γ V : ℝ → Fin N → E) (w : ℝ → (Fin N → E) → ℝ)
    (Q : ℝ → (Fin N → E) → Fin N → E) (S : ℝ → (Fin N → E) → ℝ)
    (hA : 16 * (N : ℝ) * ε ^ 2 ≤ A) (hγ : ContDiff ℝ 1 γ)
    (hd : ∀ t : ℝ, 0 < t → ∀ i, HasDerivAt (fun u => γ u i) (V t i) t)
    (hlocal : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, t < 2 → 0 < tubeArgument A γ t X →
      0 ≤ w t X ∧ (∀ i, ‖Q t X i - w t X • V t i‖ ≤ ε * w t X) ∧
      S t X ≤ 0 ∧ (1 ≤ t → w t X = 0))
    (hw : IsEntropyTest 1 (tubeWeight A γ) → (∀ X, tubeWeight A γ 0 X = 0) →
      TestedInequality μ (fun t X => -w t X) (fun t X => -Q t X) S (tubeWeight A γ)) :
    ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, t < 1 → 0 < tubeArgument A γ t X → w t X = 0 := by
  have hA0 : 0 ≤ A := (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 16)
    (Nat.cast_nonneg N)) (sq_nonneg ε)).trans hA
  let φ := tubeWeight A γ
  let D : ℝ → (Fin N → E) → ℝ := fun t X =>
    entropyIntegrand φ t X (-w t X) (-Q t X) (S t X)
  have hφ0 (X : Fin N → E) : φ 0 X = 0 := by simp [φ, tubeWeight, tubeTime]
  have htest : TestedInequality μ (fun t X => -w t X) (fun t X => -Q t X) S φ :=
    hw (tubeWeight_isTest hA0 hγ) hφ0
  have hpos : ∀ᵐ t ∂positiveTime, 0 < t := by
    unfold positiveTime
    exact ae_restrict_mem measurableSet_Ioi
  have hD : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, D t X ≤ 0 ∧
      (t < 1 → 0 < tubeArgument A γ t X → D t X = 0 → w t X = 0) := by
    refine (hpos.and hlocal).mono fun t ht => ht.2.mono fun X hx => ?_
    exact tube_integrand_sign γ X (V t) (Q t X) hA ht.1 (hd t ht.1) hx
  have htop : 0 ≤ ∫ t, (∫ X, D t X ∂μ) ∂positiveTime := by
    have hh := htest.2.2
    have hzero : (∫ X, -w 0 X * φ 0 X ∂μ) = 0 := by simp [hφ0]
    rw [hzero, zero_add] at hh
    exact hh
  have hnonpos : ∀ᵐ t ∂positiveTime, (∫ X, D t X ∂μ) ≤ 0 :=
    hD.mono fun t ht => integral_nonpos_of_ae (ht.mono fun X hx => hx.1)
  have hout : ∀ᵐ t ∂positiveTime, (∫ X, D t X ∂μ) = 0 :=
    ae_zero_of_nonpos_integral htest.2.1 hnonpos htop
  refine ((hD.and htest.1).and hout).mono fun t ht => ?_
  have hinner : ∀ᵐ X ∂μ, D t X = 0 :=
    ae_zero_of_nonpos_integral ht.1.2 (ht.1.1.mono fun X hx => hx.1) (le_of_eq ht.2.symm)
  exact (ht.1.1.and hinner).mono fun X hx htime hball => hx.1.2 htime hball hx.2

end MovingTube

end

end FE260





namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

section ClippedBalance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ}

/-- The original moving-tube lemma follows from the version that only
requires the particular moving test used in its proof. -/
theorem backward_zero_in_tube [MeasurableSpace E]
    {μ : Measure (Fin N → E)} {A ε : ℝ}
    (γ V : ℝ → Fin N → E) (w : ℝ → (Fin N → E) → ℝ)
    (Q : ℝ → (Fin N → E) → Fin N → E) (S : ℝ → (Fin N → E) → ℝ)
    (hA : 16 * (N : ℝ) * ε ^ 2 ≤ A) (hγ : ContDiff ℝ 1 γ)
    (hd : ∀ t : ℝ, 0 < t → ∀ i, HasDerivAt (fun u => γ u i) (V t i) t)
    (hlocal : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, t < 2 → 0 < tubeArgument A γ t X →
      0 ≤ w t X ∧ (∀ i, ‖Q t X i - w t X • V t i‖ ≤ ε * w t X) ∧
      S t X ≤ 0 ∧ (1 ≤ t → w t X = 0))
    (hw : ∀ φ : ℝ → (Fin N → E) → ℝ, IsEntropyTest 1 φ → (∀ X, φ 0 X = 0) →
      TestedInequality μ (fun t X => -w t X) (fun t X => -Q t X) S φ) :
    ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, t < 1 → 0 < tubeArgument A γ t X → w t X = 0 := by
  exact backward_zero_in_tube_single γ V w Q S hA hγ hd hlocal
    (fun hφ hφ0 => hw _ hφ hφ0)

/-- An iterated integral with its two integrability conditions. Keeping
these conditions permits signed linear combinations of weak equations. -/
structure HasIteratedIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D : ℝ → X → ℝ) (J : ℝ) : Prop where
  space : ∀ᵐ t ∂positiveTime, Integrable (D t) μ
  time : Integrable (fun t => ∫ x, D t x ∂μ) positiveTime
  value : (∫ t, (∫ x, D t x ∂μ) ∂positiveTime) = J

namespace HasIteratedIntegral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f g : ℝ → X → ℝ} {a b : ℝ}

theorem add (hf : HasIteratedIntegral μ f a) (hg : HasIteratedIntegral μ g b) :
    HasIteratedIntegral μ (fun t x => f t x + g t x) (a + b) := by
  have he : (fun t => ∫ x, f t x + g t x ∂μ) =ᵐ[positiveTime]
      (fun t => (∫ x, f t x ∂μ) + (∫ x, g t x ∂μ)) :=
    (hf.space.and hg.space).mono fun t ht => integral_add ht.1 ht.2
  refine ⟨(hf.space.and hg.space).mono fun t ht => ht.1.add ht.2,
    (hf.time.add hg.time).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hf.time hg.time, hf.value, hg.value]

theorem const_mul (hf : HasIteratedIntegral μ f a) (c : ℝ) :
    HasIteratedIntegral μ (fun t x => c * f t x) (c * a) := by
  refine ⟨hf.space.mono fun t ht => ht.const_mul c, ?_, ?_⟩
  · simp only [integral_const_mul]
    exact hf.time.const_mul c
  · simp only [integral_const_mul, hf.value]

end HasIteratedIntegral

/-- Line derivatives of a differentiable function are evaluations of its
Fréchet differential. In particular the flux enters the weak test linearly. -/
private theorem line_deriv_eq_fderiv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : X → ℝ) (hg : Differentiable ℝ g) (x q : X) :
    deriv (fun u : ℝ => g (x + u • q)) 0 = fderiv ℝ g x q := by
  let γ : ℝ → X := fun u => x + u • q
  have hd : HasDerivAt γ q 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hh : Tendsto (fun _ : ℝ => q) (𝓝[≠] (0 : ℝ)) (𝓝 q) := tendsto_const_nhds
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    change u ≠ 0 at hu
    change q = (u - 0)⁻¹ • (x + u • q - (x + (0 : ℝ) • q))
    rw [zero_smul, add_zero, add_sub_cancel_left, sub_zero, smul_smul,
      inv_mul_cancel₀ hu, one_smul]
  have hh := (hg (γ 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  simpa only [Function.comp_def, γ, zero_smul, add_zero] using hh.deriv

def balanceTerm (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (u φ : ℝ → (Fin N → E) → ℝ) (t : ℝ) (X : Fin N → E) : ℝ :=
  entropyIntegrand φ t X (u t X) (fun i => velocityPrimitive b t (u t X) (X i))
    (particleSource e b t (u t X) X)

private theorem balanceTerm_integral [MeasurableSpace E]
    {μ : Measure (Fin N → E)} {e : OrthonormalBasis (Fin d) ℝ E}
    {b : ℝ → ℝ → E → E} {u φ : ℝ → (Fin N → E) → ℝ}
    (hu : TestedBalance μ e b u φ) (hφ0 : ∀ X, φ 0 X = 0) :
    HasIteratedIntegral μ (balanceTerm e b u φ) 0 := by
  refine ⟨hu.1, hu.2.1, ?_⟩
  have hh := hu.2.2
  have hz : (∫ X, u 0 X * φ 0 X ∂μ) = 0 := by simp [hφ0]
  rw [hz, zero_add] at hh
  exact hh

/-- The clipped flux is formed particle by particle. -/
def clippedFlux (b : ℝ → ℝ → E → E) (v : ℝ → (Fin N → E) → ℝ)
    (σ a k t : ℝ) (X : Fin N → E) (i : Fin N) : E :=
  extremeGapFlux (fun u => velocityPrimitive b t u (X i)) σ a k (v t X)

/-- The source for the negative of the nonnegative clipped gap. -/
def clippedSource (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (v : ℝ → (Fin N → E) → ℝ) (σ a k t : ℝ) (X : Fin N → E) : ℝ :=
  kruzhkovSource e b v k t X + σ * (particleSource e b t (v t X) X +
    (-2) * particleSource e b t a X + particleSource e b t k X)

private theorem clipped_integrand_identity
    (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (v φ : ℝ → (Fin N → E) → ℝ) (hφ : IsEntropyTest 1 φ)
    (σ a k t : ℝ) (X : Fin N → E) :
    entropyIntegrand φ t X (-extremeGap σ a k (v t X))
        (-clippedFlux b v σ a k t X) (clippedSource e b v σ a k t X) =
      entropyIntegrand φ t X |v t X - k| (kruzhkovFlux b v k t X)
        (kruzhkovSource e b v k t X) +
      σ * (balanceTerm e b v φ t X +
        (-2) * balanceTerm e b (fun _ _ => a) φ t X +
        balanceTerm e b (fun _ _ => k) φ t X) := by
  have hslice : ContDiff ℝ 1 (fun Z : Fin N → E => (t, Z)) := by fun_prop
  have hd : Differentiable ℝ (φ t) := (hφ.1.comp hslice).differentiable one_ne_zero
  have hf : -clippedFlux b v σ a k t X =
      kruzhkovFlux b v k t X + σ •
        ((fun i => velocityPrimitive b t (v t X) (X i)) +
          (-2 : ℝ) • (fun i => velocityPrimitive b t a (X i)) +
          (fun i => velocityPrimitive b t k (X i))) := by
    funext i
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, clippedFlux,
      extremeGapFlux, kruzhkovFlux, smul_sub, smul_add, neg_smul, smul_neg]
    abel
  rw [hf]
  unfold balanceTerm clippedSource entropyIntegrand extremeGap
  simp only [line_deriv_eq_fderiv (φ t) hd, map_add, map_smul, smul_eq_mul]
  ring

/-- The negative clipped gap is a subsolution. The two constant-state
balances are needed only for the particular test under consideration.
The inequality follows by adding three signed weak equalities to one
Kružkov inequality, without subtracting an entropy inequality. -/
theorem KruzhkovSolution.clipped_inequality
    [MeasurableSpace E] [BorelSpace E] [NeZero N]
    {μ : Measure (Fin N → E)} {I : Set ℝ} {e : OrthonormalBasis (Fin d) ℝ E}
    {s₀ : Law E → ℝ} {b : ℝ → ℝ → E → E} {v φ : ℝ → (Fin N → E) → ℝ}
    (hv : KruzhkovSolution μ I e s₀ b v)
    {σ a k : ℝ} (hk : k ∈ I) (hφ : IsEntropyTest 1 φ) (hφ0 : ∀ X, φ 0 X = 0)
    (ha : TestedBalance μ e b (fun _ _ => a) φ)
    (hc : TestedBalance μ e b (fun _ _ => k) φ) :
    TestedInequality μ (fun t X => -extremeGap σ a k (v t X))
      (fun t X => -clippedFlux b v σ a k t X) (clippedSource e b v σ a k) φ := by
  let H : ℝ → (Fin N → E) → ℝ := fun t X =>
    entropyIntegrand φ t X |v t X - k| (kruzhkovFlux b v k t X)
      (kruzhkovSource e b v k t X)
  let J := ∫ t, (∫ X, H t X ∂μ) ∂positiveTime
  have hent := hv.entropy k hk φ hφ
  have hH : HasIteratedIntegral μ H J := ⟨hent.1, hent.2.1, rfl⟩
  have hJ : 0 ≤ J := by
    have hh := hent.2.2
    have hz : (∫ X, |v 0 X - k| * φ 0 X ∂μ) = 0 := by simp [hφ0]
    rw [hz, zero_add] at hh
    exact hh
  have hv' := balanceTerm_integral (hv.weak φ ⟨hφ.1, hφ.2.2⟩) hφ0
  have ha' := balanceTerm_integral ha hφ0
  have hc' := balanceTerm_integral hc hφ0
  have hsum := hH.add (((hv'.add (ha'.const_mul (-2))).add hc').const_mul σ)
  let D : ℝ → (Fin N → E) → ℝ := fun t X =>
    entropyIntegrand φ t X (-extremeGap σ a k (v t X))
      (-clippedFlux b v σ a k t X) (clippedSource e b v σ a k t X)
  have hD : HasIteratedIntegral μ D J := by
    have he : D = (fun t X => H t X + σ * (balanceTerm e b v φ t X +
        (-2) * balanceTerm e b (fun _ _ => a) φ t X +
        balanceTerm e b (fun _ _ => k) φ t X)) := by
      funext t X
      exact clipped_integrand_identity e b v φ hφ σ a k t X
    rw [he]
    simpa only [mul_zero, add_zero] using hsum
  refine ⟨hD.space, hD.time, ?_⟩
  have hz : (∫ X, -extremeGap σ a k (v 0 X) * φ 0 X ∂μ) = 0 := by simp [hφ0]
  rw [hz, zero_add]
  exact hJ.trans (le_of_eq hD.value.symm)

end ClippedBalance

section FlatTubes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ} {lo hi A t : ℝ} {γ : ℝ → Fin N → E} {b : ℝ → ℝ → E → E}

/-- At a fixed time the velocity on each particle's part of the tube
agrees with its value at that particle's center, at every feasible level.
Different particles may see different spatially constant velocities. -/
def FlatOnTube (I : Set ℝ) (b : ℝ → ℝ → E → E) (A : ℝ)
    (γ : ℝ → Fin N → E) (t : ℝ) : Prop :=
  ∀ X, 0 < tubeArgument A γ t X → ∀ i, ∀ r ∈ I, b t r (X i) = b t r (γ t i)

theorem FlatOnTube.primitive_eq [CompleteSpace E]
    (hf : FlatOnTube (Set.Ioo lo hi) b A γ t)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) {a : ℝ} (ha : a ∈ Set.Ioo lo hi)
    {X : Fin N → E} (hX : 0 < tubeArgument A γ t X) (i : Fin N) :
    velocityPrimitive b t a (X i) = velocityPrimitive b t a (γ t i) := by
  unfold velocityPrimitive
  apply intervalIntegral.integral_congr
  exact fun u hu => hf X hX i u (open_interval_segment hI ha hu)

/-- Spatial flatness on the open tube makes the fixed-state divergence
vanish there. Only the spatial variable is perturbed in this proof. -/
theorem FlatOnTube.source_zero [CompleteSpace E]
    (hf : FlatOnTube (Set.Ioo lo hi) b A γ t)
    (e : OrthonormalBasis (Fin d) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    {a : ℝ} (ha : a ∈ Set.Ioo lo hi) {X : Fin N → E}
    (hX : 0 < tubeArgument A γ t X) : particleSource e b t a X = 0 := by
  unfold particleSource
  apply Finset.sum_eq_zero
  intro i _
  unfold fixedStateDiv
  apply Finset.sum_eq_zero
  intro j _
  let Z : Fin N → E := fun l => if l = i then e j else 0
  have hZi : Z i = e j := by simp [Z]
  have hc : Continuous (fun r : ℝ => tubeArgument A γ t (X + r • Z)) := by
    unfold tubeArgument
    fun_prop
  have hpos : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < tubeArgument A γ t (X + r • Z) := by
    have h0 : 0 < tubeArgument A γ t (X + (0 : ℝ) • Z) := by simpa using hX
    exact (hc.tendsto 0).eventually (Ioi_mem_nhds h0)
  have he : (fun r : ℝ => inner ℝ (e j) (velocityPrimitive b t a (X i + r • e j)))
      =ᶠ[𝓝 (0 : ℝ)] (fun _ => inner ℝ (e j) (velocityPrimitive b t a (γ t i))) := by
    filter_upwards [hpos] with r hr
    have hh := hf.primitive_eq hI ha hr i
    simp only [Pi.add_apply, Pi.smul_apply, hZi] at hh
    exact congrArg (fun y => inner ℝ (e j) y) hh
  exact ((hasDerivAt_const (0 : ℝ)
    (inner ℝ (e j) (velocityPrimitive b t a (γ t i)))).congr_of_eventuallyEq he).deriv

/-- Coordinates used to define configuration Lebesgue measure. -/
abbrev ScalarConfiguration (N d : ℕ) := (Fin N × Fin d) → ℝ

private theorem assemble_surjective (N : ℕ) (e : OrthonormalBasis (Fin d) ℝ E) :
    Function.Surjective (assemble (N := N) e) := by
  intro X
  refine ⟨fun p => e.repr (X p.1) p.2, ?_⟩
  funext i
  exact e.sum_repr (X i)

private theorem assemble_sub (e : OrthonormalBasis (Fin d) ℝ E)
    (x y : ScalarConfiguration N d) :
    assemble e (x - y) = assemble e x - assemble e y := by
  funext i
  simp only [assemble, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private theorem assemble_neg (e : OrthonormalBasis (Fin d) ℝ E)
    (x : ScalarConfiguration N d) : assemble e (-x) = -assemble e x := by
  funext i
  simp only [assemble, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

private theorem assemble_entry_le (e : OrthonormalBasis (Fin d) ℝ E)
    (x : ScalarConfiguration N d) (i : Fin N) (j : Fin d) :
    ‖x (i,j)‖ ≤ ‖assemble e x i‖ := by
  have he : inner ℝ (e j) (assemble e x i) = x (i,j) := by
    unfold assemble
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j,
        one_pow, mul_one]
    · intro l _ hl
      rw [inner_smul_right, e.orthonormal.2 hl.symm, mul_zero]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  have hh := abs_real_inner_le_norm (e j) (assemble e x i)
  rw [he, e.orthonormal.1 j, one_mul] at hh
  rw [Real.norm_eq_abs]
  exact hh

theorem configurationLebesgue_open [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (e : OrthonormalBasis (Fin d) ℝ E)
    (U : Set (Fin N → E)) (hU : IsOpen U) (hne : U.Nonempty) :
    configurationLebesgue N e U ≠ 0 := by
  have hc : Continuous (assemble (N := N) e) := by
    unfold assemble
    fun_prop
  obtain ⟨X, hX⟩ := hne
  obtain ⟨z, hz⟩ := assemble_surjective N e X
  have hm : z ∈ assemble (N := N) e ⁻¹' U := by
    change assemble e z ∈ U
    rw [hz]
    exact hX
  rw [configurationLebesgue, Measure.map_apply hc.measurable hU.measurableSet]
  exact (hU.preimage hc).measure_ne_zero volume ⟨z, hm⟩

/-- Centering the tube separates its change of radius from translation
of its center. -/
def centeredArgument (A t : ℝ) (W : Fin N → E) : ℝ :=
  A * (1 + t) - ∑ i, ‖W i‖ ^ 2

def centeredTimeTerm (A t : ℝ) (W : Fin N → E) : ℝ :=
  tubeSlope t * oneSidedSquare (centeredArgument A t W) +
    tubeTime t * (2 * max (centeredArgument A t W) 0 * A)

def centeredStateTerm (A t a : ℝ) (P W : Fin N → E) : ℝ :=
  a * centeredTimeTerm A t W - tubeTime t * (2 * max (centeredArgument A t W) 0) *
    (2 * radialPair W P)

private theorem centered_terms_zero (A t : ℝ) (W : Fin N → E)
    (h : 2 ≤ t ∨ centeredArgument A t W ≤ 0) :
    centeredTimeTerm A t W = 0 ∧ ∀ a P, centeredStateTerm A t a P W = 0 := by
  rcases h with ht | hz
  · have hn : 2 - t ≤ 0 := sub_nonpos.mpr ht
    simp [centeredStateTerm, centeredTimeTerm, tubeTime, tubeSlope,
      oneSidedSquare, max_eq_right hn]
  · simp [centeredStateTerm, centeredTimeTerm, oneSidedSquare, max_eq_right hz]

private theorem centered_argument_bounds (e : OrthonormalBasis (Fin d) ℝ E)
    (hA : 0 ≤ A) (x : ScalarConfiguration N d) (ht : t < 2)
    (hx : 0 < centeredArgument A t (assemble e x)) :
    -1 < t ∧ ‖x‖ ≤ 3 * A + 3 := by
  have hs : 0 ≤ ∑ i, ‖assemble e x i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : (∑ i, ‖assemble e x i‖ ^ 2) < A * (1 + t) := sub_pos.mp hx
  constructor
  · by_contra h
    have hn : A * (1 + t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA (by linarith only [h])
    exact (not_lt_of_ge hn) (hs.trans_lt hr)
  · apply (pi_norm_le_iff_of_nonneg (by linarith only [hA] : 0 ≤ 3 * A + 3)).mpr
    intro p
    have hi : ‖assemble e x p.1‖ ^ 2 ≤ ∑ i, ‖assemble e x i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖assemble e x i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ p.1)
    refine (assemble_entry_le e x p.1 p.2).trans ?_
    nlinarith only [hA, hi.trans_lt hr, mul_le_mul_of_nonneg_left ht.le hA,
      sq_nonneg (‖assemble e x p.1‖ - 1)]

private theorem integrable_of_compact_vanishing
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) {g : X → ℝ} (hg : Continuous g)
    (hout : ∀ x, x ∉ K → g x = 0) : Integrable g μ := by
  apply hg.integrable_of_hasCompactSupport
  change IsCompact (closure (Function.support g))
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  intro x hx
  by_contra hn
  exact hx (hout x hn)

private theorem centeredTimeTerm_deriv (A t : ℝ) (W : Fin N → E) :
    HasDerivAt (fun u => tubeTime u * oneSidedSquare (centeredArgument A u W))
      (centeredTimeTerm A t W) t := by
  have hd : HasDerivAt (fun u => centeredArgument A u W) A t := by
    have hh := (((hasDerivAt_id' t).const_add (1 : ℝ)).const_mul A).sub_const
      (∑ i, ‖W i‖ ^ 2)
    simp only [mul_one] at hh
    exact hh
  have hp : HasDerivAt (fun u => oneSidedSquare (centeredArgument A u W))
      (2 * max (centeredArgument A t W) 0 * A) t :=
    (oneSidedSquare_hasDerivAt _).comp t hd
  exact (tubeTime_deriv t).mul hp

/-- At a fixed spatial offset, integrate the time derivative between the
 two zero endpoints of the time cutoff. -/
private theorem centered_time_section (A : ℝ) (W : Fin N → E) :
    (∫ t, centeredTimeTerm A t W ∂positiveTime) = 0 := by
  let f : ℝ → ℝ := fun t => centeredTimeTerm A t W
  let g : ℝ → ℝ := fun t => tubeTime t * oneSidedSquare (centeredArgument A t W)
  have hd (u : ℝ) : HasDerivAt g (f u) u := centeredTimeTerm_deriv A u W
  have hfc : Continuous f := by
    unfold f centeredTimeTerm centeredArgument tubeSlope tubeTime oneSidedSquare
    fun_prop
  have hftc : (∫ u in (0 : ℝ)..2, f u) = g 2 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (hfc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_two] at hftc
  have hpos : ∀ᵐ u ∂positiveTime, 0 < u := by
    unfold positiveTime
    exact ae_restrict_mem measurableSet_Ioi
  have he : f =ᵐ[positiveTime] (Set.Ioc (0 : ℝ) 2).indicator f := by
    refine hpos.mono fun u hu => ?_
    by_cases hu2 : u ≤ 2
    · exact (Set.indicator_of_mem (show u ∈ Set.Ioc (0 : ℝ) 2 from ⟨hu, hu2⟩) f).symm
    · have hn : u ∉ Set.Ioc (0 : ℝ) 2 := fun h => hu2 h.2
      rw [Set.indicator_of_notMem hn]
      exact (centered_terms_zero A u W (Or.inl (lt_of_not_ge hu2).le)).1
  have hsub : Set.Ioc (0 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun _ h => h.1
  change (∫ t, f t ∂positiveTime) = 0
  rw [integral_congr_ae he, integral_indicator measurableSet_Ioc, positiveTime,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_self_of_subset_left hsub, hftc]
  simp [g, tubeTime, oneSidedSquare]

set_option maxHeartbeats 600000 in
/-- After centering, the time part of the constant-state test has zero
integral. The support and integrability checks precede the Fubini step. -/
private theorem centered_time_integral (N : ℕ) (e : OrthonormalBasis (Fin d) ℝ E)
    (hA : 0 ≤ A) :
    Integrable (fun t => ∫ z : ScalarConfiguration N d,
      centeredTimeTerm A t (assemble e z)) positiveTime ∧
    (∫ t, (∫ z : ScalarConfiguration N d,
      centeredTimeTerm A t (assemble e z)) ∂positiveTime) = 0 := by
  let f : ℝ → ScalarConfiguration N d → ℝ :=
    fun u z => centeredTimeTerm A u (assemble e z)
  have hc : Continuous (Function.uncurry f) := by
    change Continuous (fun p : ℝ × ScalarConfiguration N d =>
      centeredTimeTerm A p.1 (assemble e p.2))
    unfold centeredTimeTerm centeredArgument tubeSlope tubeTime oneSidedSquare assemble
    fun_prop
  let _ : IsLocallyFiniteMeasure positiveTime := by
    unfold positiveTime
    infer_instance
  let _ : SigmaFinite positiveTime := by
    unfold positiveTime
    infer_instance
  let K := Set.Icc (-1 : ℝ) 2 ×ˢ closedBall (0 : ScalarConfiguration N d) (3 * A + 3)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hi : Integrable (Function.uncurry f) (positiveTime.prod volume) := by
    refine integrable_of_compact_vanishing _ hK hc ?_
    intro p hp
    by_cases ht : p.1 < 2
    · have hz : centeredArgument A p.1 (assemble e p.2) ≤ 0 := by
        by_contra hn
        obtain ⟨hl, hr⟩ := centered_argument_bounds e hA p.2 ht (lt_of_not_ge hn)
        apply hp
        refine ⟨⟨hl.le, ht.le⟩, ?_⟩
        rw [mem_closedBall, dist_zero_right]
        exact hr
      exact (centered_terms_zero A p.1 (assemble e p.2) (Or.inr hz)).1
    · exact (centered_terms_zero A p.1 (assemble e p.2) (Or.inl (le_of_not_gt ht))).1
  have hzero (z : ScalarConfiguration N d) : (∫ u, f u z ∂positiveTime) = 0 :=
    centered_time_section A (assemble e z)
  change Integrable (fun u => ∫ z, f u z) positiveTime ∧
    (∫ u, (∫ z, f u z) ∂positiveTime) = 0
  constructor
  · exact hi.integral_prod_left
  · rw [integral_integral_swap hi]
    simp only [hzero, integral_zero]

private theorem centeredStateTerm_continuous (A t a : ℝ) (P : Fin N → E) :
    Continuous (centeredStateTerm A t a P) := by
  have hr : Continuous (fun W : Fin N → E => radialPair W P) := by
    let L : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    change Continuous (fun W : Fin N → E => ∑ i, L (W i) (P i))
    fun_prop
  have hz : Continuous (fun W : Fin N → E => centeredArgument A t W) := by
    unfold centeredArgument
    fun_prop
  have hp := oneSidedSquare_cutoff.smooth.continuous
  unfold centeredStateTerm centeredTimeTerm
  fun_prop

private theorem centered_term_integrable (e : OrthonormalBasis (Fin d) ℝ E)
    (hA : 0 ≤ A) (t a : ℝ) (P : Fin N → E) (z₀ : ScalarConfiguration N d)
    (Z : ScalarConfiguration N d → ScalarConfiguration N d) (hZ : Continuous Z)
    (hZn : ∀ z, ‖Z z‖ = ‖z - z₀‖) :
    Integrable (fun z => centeredStateTerm A t a P (assemble e (Z z))) volume := by
  have hc : Continuous (assemble (N := N) e) := by unfold assemble; fun_prop
  refine integrable_of_compact_vanishing volume (isCompact_closedBall z₀ (3 * A + 3))
    ((centeredStateTerm_continuous A t a P).comp (hc.comp hZ)) ?_
  intro z hz
  by_cases ht : t < 2
  · have hn : centeredArgument A t (assemble e (Z z)) ≤ 0 := by
      by_contra h
      have hb := (centered_argument_bounds e hA (Z z) ht (lt_of_not_ge h)).2
      rw [hZn] at hb
      apply hz
      rw [mem_closedBall, dist_eq_norm]
      exact hb
    exact (centered_terms_zero A t (assemble e (Z z)) (Or.inr hn)).2 a P
  · exact (centered_terms_zero A t (assemble e (Z z)) (Or.inl (le_of_not_gt ht))).2 a P

private theorem centeredStateTerm_reflect (A t a : ℝ) (P W : Fin N → E) :
    centeredStateTerm A t a P W + centeredStateTerm A t a P (-W) =
      2 * (a * centeredTimeTerm A t W) := by
  have hz : centeredArgument A t (-W) = centeredArgument A t W := by
    simp only [centeredArgument, Pi.neg_apply, norm_neg]
  have hr : radialPair (-W) P = -radialPair W P := by
    simp only [radialPair, Pi.neg_apply, inner_neg_left, Finset.sum_neg_distrib]
  unfold centeredStateTerm centeredTimeTerm
  rw [hz, hr]
  ring

/-- Integrate a translated product in both orders. The norm-preserving
map is used only to control the support of the product. -/
private theorem translated_product_integral
    {f : ScalarConfiguration N d → ℝ} {R : ℝ}
    (hf : Continuous f) (hz : ∀ x, R < ‖x‖ → f x = 0)
    (σ : ScalarConfiguration N d → ScalarConfiguration N d)
    (hc : Continuous σ) (hn : ∀ x, ‖σ x‖ = ‖x‖) :
    (∫ x, f (σ x)) * (∫ y, f y) =
      ∫ y, ∫ x, f (σ x) * f (y - σ x) := by
  let H : ScalarConfiguration N d → ScalarConfiguration N d → ℝ :=
    fun x y => f (σ x) * f (y - σ x)
  have hcont : Continuous (Function.uncurry H) := by
    change Continuous (fun z : ScalarConfiguration N d × ScalarConfiguration N d =>
      f (σ z.1) * f (z.2 - σ z.1))
    exact (hf.comp (hc.comp continuous_fst)).mul
      (hf.comp (continuous_snd.sub (hc.comp continuous_fst)))
  let K := closedBall (0 : ScalarConfiguration N d) R ×ˢ
    closedBall (0 : ScalarConfiguration N d) (R + R)
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine integrable_of_compact_vanishing _ hK hcont ?_
    intro z hnot
    change f (σ z.1) * f (z.2 - σ z.1) = 0
    by_cases hx : R < ‖σ z.1‖
    · rw [hz _ hx, zero_mul]
    by_cases hy : R < ‖z.2 - σ z.1‖
    · rw [hz _ hy, mul_zero]
    have h₁ : ‖σ z.1‖ ≤ R := le_of_not_gt hx
    have h₂ : ‖z.2 - σ z.1‖ ≤ R := le_of_not_gt hy
    have htri := norm_add_le (z.2 - σ z.1) (σ z.1)
    rw [sub_add_cancel] at htri
    have hleft : z.1 ∈ closedBall (0 : ScalarConfiguration N d) R := by
      rw [mem_closedBall, dist_zero_right, ← hn z.1]
      exact h₁
    have hright : z.2 ∈ closedBall (0 : ScalarConfiguration N d) (R + R) := by
      rw [mem_closedBall, dist_zero_right]
      exact htri.trans (add_le_add h₂ h₁)
    exact (hnot ⟨hleft, hright⟩).elim
  have hsec (x : ScalarConfiguration N d) :
      (∫ y, H x y) = f (σ x) * (∫ y, f y) := by
    have htr : (∫ y, f (y + -(σ x))) = ∫ y, f y :=
      integral_add_right_eq_self f (-(σ x))
    simp only [H, sub_eq_add_neg, integral_const_mul, htr]
  calc
    _ = ∫ x, ∫ y, H x y := by simp only [hsec, integral_mul_const]
    _ = ∫ y, ∫ x, H x y := integral_integral_swap hi

/-- Translation in the inner integral gives the reflection identity
multiplied by the original integral. -/
private theorem scalar_reflection_product
    {f : ScalarConfiguration N d → ℝ} {R : ℝ}
    (hf : Continuous f) (hz : ∀ x, R < ‖x‖ → f x = 0) :
    (∫ x, f x) * (∫ x, f x) = (∫ x, f (-x)) * (∫ x, f x) := by
  have h₁ := translated_product_integral hf hz (fun x => x)
    continuous_id (fun _ => rfl)
  have h₂ := translated_product_integral hf hz (fun x => -x)
    continuous_id.neg (fun x => norm_neg x)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let g : ScalarConfiguration N d → ℝ := fun x => f x * f (y - x)
  have htr : (∫ x, g (x + y)) = ∫ x, g x := integral_add_right_eq_self g y
  refine htr.symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change f (x + y) * f (y - (x + y)) = f (-x) * f (y - -x)
  have he₁ : y - (x + y) = -x := by abel
  have he₂ : y - -x = x + y := by abel
  rw [he₁, he₂, mul_comm]

/-- Reflection preserves the integral of a continuous function vanishing
outside a ball. Applying the product identity in both directions also
covers a zero integral, without dividing by either integral. -/
private theorem scalar_reflection_integral
    {f : ScalarConfiguration N d → ℝ} {R : ℝ}
    (hf : Continuous f) (hz : ∀ x, R < ‖x‖ → f x = 0) :
    (∫ x, f (-x)) = ∫ x, f x := by
  have hp := scalar_reflection_product hf hz
  have hc : Continuous (fun x => f (-x)) := hf.comp continuous_id.neg
  have hz' (x : ScalarConfiguration N d) (hx : R < ‖x‖) : f (-x) = 0 :=
    hz (-x) (by simpa only [norm_neg] using hx)
  have hn := scalar_reflection_product hc hz'
  simp only [neg_neg] at hn
  have hmul : ((∫ x, f (-x)) - (∫ x, f x)) *
      ((∫ x, f (-x)) - (∫ x, f x)) = 0 := by
    rw [sub_mul, mul_sub, mul_sub, hp, hn, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).elim id id)

/-- Reflection in the center cancels the spatial contribution, including
any discrepancy between the center velocity and the flux velocity. -/
private theorem centered_state_integral (e : OrthonormalBasis (Fin d) ℝ E)
    (hA : 0 ≤ A) (t a : ℝ) (P : Fin N → E) :
    (∫ z : ScalarConfiguration N d, centeredStateTerm A t a P (assemble e z)) =
      a * ∫ z : ScalarConfiguration N d, centeredTimeTerm A t (assemble e z) := by
  let f := fun z : ScalarConfiguration N d => centeredStateTerm A t a P (assemble e z)
  have hi : Integrable f volume :=
    centered_term_integrable e hA t a P 0 (fun z => z) continuous_id (fun z => by simp)
  have hj : Integrable (fun z => f (-z)) volume :=
    centered_term_integrable e hA t a P 0 (fun z => -z) continuous_id.neg (fun z => by simp)
  have he : (fun z => f z + f (-z)) = (fun z : ScalarConfiguration N d =>
      2 * (a * centeredTimeTerm A t (assemble e z))) := by
    funext z
    unfold f
    rw [assemble_neg]
    exact centeredStateTerm_reflect A t a P _
  have hh := integral_add hi hj
  have hf : Continuous f := by
    have hc : Continuous (assemble (N := N) e) := by unfold assemble; fun_prop
    exact (centeredStateTerm_continuous A t a P).comp hc
  have hout (z : ScalarConfiguration N d) (hz : 3 * A + 3 < ‖z‖) : f z = 0 := by
    by_cases ht : t < 2
    · have hle : centeredArgument A t (assemble e z) ≤ 0 := by
        apply le_of_not_gt
        intro hpos
        exact (not_lt_of_ge (centered_argument_bounds e hA z ht hpos).2) hz
      exact (centered_terms_zero A t (assemble e z) (Or.inr hle)).2 a P
    · exact (centered_terms_zero A t (assemble e z) (Or.inl (le_of_not_gt ht))).2 a P
  have hn : (∫ z, f (-z)) = ∫ z, f z := scalar_reflection_integral hf hout
  rw [he, hn, integral_const_mul, integral_const_mul] at hh
  change (∫ z, f z) = a * ∫ z : ScalarConfiguration N d, centeredTimeTerm A t (assemble e z)
  linarith only [hh]

private theorem translated_centered_integral [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (e : OrthonormalBasis (Fin d) ℝ E)
    (hA : 0 ≤ A) (t a : ℝ) (P Y : Fin N → E) :
    Integrable (fun X => centeredStateTerm A t a P (X - Y))
      (configurationLebesgue N e) ∧
    (∫ X, centeredStateTerm A t a P (X - Y) ∂configurationLebesgue N e) =
      a * ∫ z : ScalarConfiguration N d, centeredTimeTerm A t (assemble e z) := by
  obtain ⟨z₀, hz₀⟩ := assemble_surjective N e Y
  let f := fun X => centeredStateTerm A t a P (X - Y)
  let g := fun z : ScalarConfiguration N d => centeredStateTerm A t a P (assemble e z)
  have hc : Continuous f :=
    (centeredStateTerm_continuous A t a P).comp (continuous_id.sub continuous_const)
  have hm : AEStronglyMeasurable f (Measure.map (assemble (N := N) e) volume) :=
    hc.aestronglyMeasurable
  have hmap := (assemble_measurable N e).aemeasurable (μ := volume)
  have he (z : ScalarConfiguration N d) : f (assemble e z) = g (z - z₀) := by
    unfold f g
    rw [assemble_sub, hz₀]
  have hi : Integrable (fun z => g (z - z₀)) volume :=
    centered_term_integrable e hA t a P z₀ (fun z => z - z₀)
      (continuous_id.sub continuous_const) (fun _ => rfl)
  constructor
  · refine (integrable_map_measure hm hmap).mpr ?_
    exact hi.congr (Eventually.of_forall fun z => (he z).symm)
  · change (∫ X, f X ∂Measure.map (assemble (N := N) e) volume) = _
    rw [integral_map hmap hm]
    have hh : (∫ z, f (assemble e z)) = ∫ z, g (z + -z₀) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simpa only [sub_eq_add_neg] using he z
    rw [hh]
    have htrans : (∫ z, g (z + -z₀)) = ∫ z, g z := integral_add_right_eq_self g (-z₀)
    exact htrans.trans (centered_state_integral e hA t a P)

/-- Pointwise decomposition of the constant-state weak integrand on a
spatially flat tube. Outside the tube both test derivatives vanish. -/
private theorem flat_constant_integrand [CompleteSpace E]
    (e : OrthonormalBasis (Fin d) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    {a : ℝ} (ha : a ∈ Set.Ioo lo hi) (V X : Fin N → E)
    (hd : ∀ i, HasDerivAt (fun u => γ u i) (V i) t)
    (hf : t < 2 → FlatOnTube (Set.Ioo lo hi) b A γ t) :
    balanceTerm e b (fun _ _ => a) (tubeWeight A γ) t X =
      centeredStateTerm A t a ((fun i => velocityPrimitive b t a (γ t i)) - a • V)
        (X - γ t) := by
  let F : Fin N → E := fun i => velocityPrimitive b t a (X i)
  let S := particleSource e b t a X
  have hh := tube_signed_integrand A γ t X V (-F) (-a) S hd
  simp only [neg_neg] at hh
  change entropyIntegrand (tubeWeight A γ) t X a F S = _
  rw [hh]
  have harg : tubeArgument A γ t X = centeredArgument A t (X - γ t) := rfl
  by_cases ht : t < 2
  · by_cases hx : 0 < tubeArgument A γ t X
    · have he : F = (fun i => velocityPrimitive b t a (γ t i)) :=
        funext fun i => (hf ht).primitive_eq hI ha hx i
      have hs : S = 0 := (hf ht).source_zero e hI ha hx
      have hn : -F - (-a) • V = -(F - a • V) := by rw [neg_smul]; abel
      have hr : radialPair (X - γ t) (-(F - a • V)) =
          -radialPair (X - γ t) (F - a • V) := by
        simp only [radialPair, Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib]
      rw [hn, hr, he, hs, harg]
      unfold centeredStateTerm centeredTimeTerm
      ring
    · have hn := le_of_not_gt hx
      have hz : centeredArgument A t (X - γ t) ≤ 0 := hn
      rw [(centered_terms_zero A t (X - γ t) (Or.inr hz)).2 a _]
      simp [oneSidedSquare, max_eq_right hn]
  · have ht2 := le_of_not_gt ht
    have hn : 2 - t ≤ 0 := sub_nonpos.mpr ht2
    rw [(centered_terms_zero A t (X - γ t) (Or.inl ht2)).2 a _]
    simp [tubeTime, tubeSlope, oneSidedSquare, max_eq_right hn]

/-- The constant-state weak identity for the actual moving test. This
requires spatial flatness only during the portion of the tube where the
test can be nonzero. No additional weak equation is postulated. -/
theorem constant_balance_on_flat_tube [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (e : OrthonormalBasis (Fin d) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    {a : ℝ} (ha : a ∈ Set.Ioo lo hi) (hA : 0 ≤ A) (V : ℝ → Fin N → E)
    (hd : ∀ t : ℝ, 0 < t → ∀ i, HasDerivAt (fun u => γ u i) (V t i) t)
    (hf : ∀ t : ℝ, 0 < t → t < 2 → FlatOnTube (Set.Ioo lo hi) b A γ t) :
    TestedBalance (configurationLebesgue N e) e b (fun _ _ => a) (tubeWeight A γ) := by
  let μ := configurationLebesgue N e
  let D := balanceTerm e b (fun _ _ => a) (tubeWeight A γ)
  let g := fun t => ∫ z : ScalarConfiguration N d, centeredTimeTerm A t (assemble e z)
  have hg : Integrable g positiveTime ∧ (∫ t, g t ∂positiveTime) = 0 :=
    centered_time_integral N e hA
  have hD (t : ℝ) (ht : 0 < t) : Integrable (D t) μ ∧ (∫ X, D t X ∂μ) = a * g t := by
    let P := (fun i => velocityPrimitive b t a (γ t i)) - a • V t
    have he : D t = (fun X => centeredStateTerm A t a P (X - γ t)) := by
      funext X
      exact flat_constant_integrand e hI ha (V t) X (hd t ht) (hf t ht)
    rw [he]
    exact translated_centered_integral e hA t a P (γ t)
  have hpos : ∀ᵐ t ∂positiveTime, 0 < t := by
    unfold positiveTime
    exact ae_restrict_mem measurableSet_Ioi
  have he : (fun t => ∫ X, D t X ∂μ) =ᵐ[positiveTime] (fun t => a * g t) :=
    hpos.mono fun t ht => (hD t ht).2
  refine ⟨hpos.mono fun t ht => (hD t ht).1, (hg.1.const_mul a).congr he.symm, ?_⟩
  change (∫ X, a * tubeWeight A γ 0 X ∂μ) +
    (∫ t, (∫ X, D t X ∂μ) ∂positiveTime) = 0
  have hstart : (∫ X, a * tubeWeight A γ 0 X ∂μ) = 0 := by
    simp [tubeWeight, tubeTime]
  rw [hstart, zero_add, integral_congr_ae he, integral_const_mul, hg.2, mul_zero]

end FlatTubes

section IntersectingTubes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {d N : ℕ} [NeZero N]
  {lo hi K L : ℝ} {s₀ : Law E → ℝ} {b : ℝ → ℝ → E → E}
  {v : ℝ → (Fin N → E) → ℝ} {e : OrthonormalBasis (Fin d) ℝ E}

/-- Geometric and initial-data conditions for one extreme value. The
late response is a condition on the actual frozen ODE for trials in the
range of the initial functional. No entropy solution occurs in these data. -/
structure ExtremeTube (N : ℕ) [NeZero N] (I : Set ℝ) (s₀ : Law E → ℝ)
    (b : ℝ → ℝ → E → E) where
  level : ℝ
  clip : ℝ
  orientation : ℝ
  A : ℝ
  ε : ℝ
  center : ℝ → Fin N → E
  velocity : ℝ → Fin N → E
  level_mem : level ∈ I
  clip_mem : clip ∈ I
  sign : orientation = 1 ∨ orientation = -1
  strict : 0 < orientation * (level - clip)
  extreme : ∀ m, 0 ≤ orientation * (level - s₀ m)
  expansion : 16 * (N : ℝ) * ε ^ 2 ≤ A
  smooth : ContDiff ℝ 1 center
  moves : ∀ t : ℝ, 0 < t → ∀ i, HasDerivAt (fun u => center u i) (velocity t i) t
  flat : ∀ t : ℝ, 0 < t → t < 2 → FlatOnTube I b A center t
  close : ∀ t : ℝ, 0 < t → t < 2 → ∀ X, 0 < tubeArgument A center t X →
    ∀ i, ∀ r ∈ Set.uIcc clip level, ‖b t r (X i) - velocity t i‖ ≤ ε
  late : ∀ t : ℝ, 1 ≤ t → t < 2 → ∀ X, 0 < tubeArgument A center t X →
    ∀ r ∈ Set.range s₀, ∀ Y, IsFrozenTrajectory b t X r Y →
      s₀ (Law.empirical (Y 0)) = level

namespace ExtremeTube

variable {I : Set ℝ}

theorem nonneg (D : ExtremeTube N I s₀ b) : 0 ≤ D.A :=
  (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 16) (Nat.cast_nonneg N))
    (sq_nonneg D.ε)).trans D.expansion

theorem argument_continuous_time (D : ExtremeTube N I s₀ b) (X : Fin N → E) :
    Continuous (fun t => tubeArgument D.A D.center t X) := by
  have hc := D.smooth.continuous
  unfold tubeArgument
  fun_prop

theorem argument_continuous_space (D : ExtremeTube N I s₀ b) (t : ℝ) :
    Continuous (fun X => tubeArgument D.A D.center t X) := by
  unfold tubeArgument
  fun_prop

end ExtremeTube

/-- A failure at a feasible level, with existence of an actual trajectory
and a mismatch for every trajectory solving the frozen terminal problem. -/
def FrozenMismatch (I : Set ℝ) (s₀ : Law E → ℝ) (b : ℝ → ℝ → E → E)
    (t : ℝ) (X : Fin N → E) (r : ℝ) : Prop :=
  r ∈ I ∧ (∃ Y, IsFrozenTrajectory b t X r Y) ∧
    ∀ Y, IsFrozenTrajectory b t X r Y → r ≠ s₀ (Law.empirical (Y 0))

/-- The almost-everywhere fixed-point hypothesis restricted to the time
interval used by the tube argument. -/
def SelectedBeforeTwo (μ : Measure (Fin N → E)) (s₀ : Law E → ℝ)
    (b : ℝ → ℝ → E → E) (v : ℝ → (Fin N → E) → ℝ) : Prop :=
  ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, t < 2 → ∃ Y,
    IsFrozenTrajectory b t X (v t X) Y ∧ v t X = s₀ (Law.empirical (Y 0))

/-- Backward propagation needs only the extremal bound in the tube and
agreement with its level during the late part of the tube. -/
theorem KruzhkovSolution.extreme_in_tube_of_range_and_late [CompleteSpace E]
    {μ : Measure (Fin N → E)}
    (hv : KruzhkovSolution μ (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (D : ExtremeTube N (Set.Ioo lo hi) s₀ b)
    (ha : TestedBalance μ e b (fun _ _ => D.level) (tubeWeight D.A D.center))
    (hk : TestedBalance μ e b (fun _ _ => D.clip) (tubeWeight D.A D.center))
    (hregion : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, t < 2 →
      0 < tubeArgument D.A D.center t X →
      0 ≤ D.orientation * (D.level - v t X) ∧ (1 ≤ t → v t X = D.level)) :
    ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, t < 1 → 0 < tubeArgument D.A D.center t X →
      v t X = D.level := by
  let w := fun t X => extremeGap D.orientation D.level D.clip (v t X)
  let Q := clippedFlux b v D.orientation D.level D.clip
  let S := clippedSource e b v D.orientation D.level D.clip
  have hpos : ∀ᵐ t ∂positiveTime, 0 < t := by
    unfold positiveTime
    exact ae_restrict_mem measurableSet_Ioi
  have hinfo : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, t < 2 →
      0 < tubeArgument D.A D.center t X →
      (0 ≤ w t X ∧ (∀ i, ‖Q t X i - w t X • D.velocity t i‖ ≤ D.ε * w t X) ∧
        S t X ≤ 0 ∧ (1 ≤ t → w t X = 0)) ∧ (w t X = 0 ↔ v t X = D.level) := by
    refine ((hpos.and hv.values).and hregion).mono fun t ht =>
      (ht.1.2.and ht.2).mono fun X hx ht2 hinside => ?_
    obtain ⟨hr, hlate⟩ := hx.2 ht2 hinside
    have hq (i : Fin N) := extremeGap_velocity_bound hb hI ht.1.1.le
      D.level_mem D.clip_mem D.sign D.strict hr (X i) (D.velocity t i)
      (D.close t ht.1.1 ht2 X hinside i)
    have hj := hq (0 : Fin N)
    refine ⟨⟨hj.1, fun i => (hq i).2.2, ?_, ?_⟩, hj.2.1⟩
    · have hs (u : ℝ) (hu : u ∈ Set.Ioo lo hi) : particleSource e b t u X = 0 :=
        (D.flat t ht.1.1 ht2).source_zero e hI hu hinside
      unfold S clippedSource kruzhkovSource
      rw [hs _ hx.1, hs _ D.level_mem, hs _ D.clip_mem]
      simp
    · exact fun ht1 => hj.2.1.mpr (hlate ht1)
  have hlocal : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, t < 2 →
      0 < tubeArgument D.A D.center t X →
      0 ≤ w t X ∧ (∀ i, ‖Q t X i - w t X • D.velocity t i‖ ≤ D.ε * w t X) ∧
      S t X ≤ 0 ∧ (1 ≤ t → w t X = 0) :=
    hinfo.mono fun t ht => ht.mono fun X hx ht2 hX => (hx ht2 hX).1
  have hz : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, t < 1 →
      0 < tubeArgument D.A D.center t X → w t X = 0 := by
    refine backward_zero_in_tube_single D.center D.velocity w Q S D.expansion
      D.smooth D.moves hlocal ?_
    intro hφ hφ0
    exact hv.clipped_inequality (σ := D.orientation) D.clip_mem hφ hφ0 ha hk
  refine (hinfo.and hz).mono fun t ht => (ht.1.and ht.2).mono fun X hx ht1 hX => ?_
  exact (hx.1 (by linarith only [ht1]) hX).2.mp (hx.2 ht1 hX)

/-- Almost-everywhere selection supplies both hypotheses of backward
propagation, since every selected trial belongs to the range of the datum. -/
theorem KruzhkovSolution.extreme_in_tube_of_balances [CompleteSpace E]
    {μ : Measure (Fin N → E)}
    (hv : KruzhkovSolution μ (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (D : ExtremeTube N (Set.Ioo lo hi) s₀ b)
    (ha : TestedBalance μ e b (fun _ _ => D.level) (tubeWeight D.A D.center))
    (hk : TestedBalance μ e b (fun _ _ => D.clip) (tubeWeight D.A D.center))
    (hsel : SelectedBeforeTwo μ s₀ b v) :
    ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, t < 1 → 0 < tubeArgument D.A D.center t X →
      v t X = D.level := by
  refine hv.extreme_in_tube_of_range_and_late hI hb D ha hk ?_
  refine hsel.mono fun t ht => ht.mono fun X hx ht2 hinside => ?_
  obtain ⟨Y, hY, hresponse⟩ := hx ht2
  have hm : v t X ∈ Set.range s₀ := ⟨Law.empirical (Y 0), hresponse.symm⟩
  constructor
  · rw [hresponse]
    exact D.extreme _
  · intro ht1
    exact hresponse.trans (D.late t ht1 ht2 X hinside (v t X) hm Y hY)

/-- For configuration Lebesgue measure the two constant-state tests have
already been proved using the geometry of the tube. -/
theorem KruzhkovSolution.extreme_in_tube [CompleteSpace E] [SecondCountableTopology E]
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (D : ExtremeTube N (Set.Ioo lo hi) s₀ b)
    (hsel : SelectedBeforeTwo (configurationLebesgue N e) s₀ b v) :
    ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂configurationLebesgue N e, t < 1 →
      0 < tubeArgument D.A D.center t X → v t X = D.level := by
  exact hv.extreme_in_tube_of_balances hI hb D
    (constant_balance_on_flat_tube e hI D.level_mem D.nonneg D.velocity D.moves D.flat)
    (constant_balance_on_flat_tube e hI D.clip_mem D.nonneg D.velocity D.moves D.flat)
    hsel

private theorem exists_mem_of_ae_property {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {U : Set X} {P : X → Prop} (hU : μ U ≠ 0)
    (hp : ∀ᵐ x ∂μ, P x) : ∃ x ∈ U, P x := by
  by_contra hn
  apply hU
  refine measure_mono_null ?_ (ae_iff.mp hp)
  intro x hx
  change ¬P x
  exact fun h => hn ⟨x, hx, h⟩

/-- Two early tubes with a common interior point cannot carry distinct
almost-everywhere constant levels. The argument uses openness in time
and in the dN scalar spatial coordinates separately. -/
theorem ExtremeTube.level_eq_of_intersection [SecondCountableTopology E]
    {I : Set ℝ} (e : OrthonormalBasis (Fin d) ℝ E)
    (D₀ D₁ : ExtremeTube N I s₀ b)
    (h₀ : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂configurationLebesgue N e, t < 1 →
      0 < tubeArgument D₀.A D₀.center t X → v t X = D₀.level)
    (h₁ : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂configurationLebesgue N e, t < 1 →
      0 < tubeArgument D₁.A D₁.center t X → v t X = D₁.level)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (X : Fin N → E)
    (hx₀ : 0 < tubeArgument D₀.A D₀.center t X)
    (hx₁ : 0 < tubeArgument D₁.A D₁.center t X) : D₀.level = D₁.level := by
  let U : Set ℝ := Set.Ioo 0 1 ∩
    ({u | 0 < tubeArgument D₀.A D₀.center u X} ∩
     {u | 0 < tubeArgument D₁.A D₁.center u X})
  have hU : IsOpen U := isOpen_Ioo.inter
    ((isOpen_lt continuous_const (D₀.argument_continuous_time X)).inter
      (isOpen_lt continuous_const (D₁.argument_continuous_time X)))
  have hsub : U ⊆ Set.Ioi (0 : ℝ) := fun _ hu => hu.1.1
  have hpos : positiveTime U ≠ 0 := by
    rw [positiveTime, Measure.restrict_apply hU.measurableSet,
      Set.inter_eq_self_of_subset_left hsub]
    exact hU.measure_ne_zero volume ⟨t, ht, hx₀, hx₁⟩
  obtain ⟨u, hu, hgood⟩ := exists_mem_of_ae_property hpos (h₀.and h₁)
  let V : Set (Fin N → E) := {Y | 0 < tubeArgument D₀.A D₀.center u Y} ∩
    {Y | 0 < tubeArgument D₁.A D₁.center u Y}
  have hV : IsOpen V := (isOpen_lt continuous_const (D₀.argument_continuous_space u)).inter
    (isOpen_lt continuous_const (D₁.argument_continuous_space u))
  have hVpos : configurationLebesgue N e V ≠ 0 :=
    configurationLebesgue_open e V hV ⟨X, hu.2⟩
  obtain ⟨Y, hy, he⟩ := exists_mem_of_ae_property hVpos (hgood.1.and hgood.2)
  exact (he.1 hu.1.2 hy.1).symm.trans (he.2 hu.1.2 hy.2)

/-- The absence of a positive-measure mismatch on every early slice
would supply almost-everywhere selection. Feasibility comes from the
entropy solution and existence from the proved terminal ODE theorem. -/
private theorem selectedBeforeTwo_of_no_mismatch [CompleteSpace E]
    {μ : Measure (Fin N → E)}
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hv : KruzhkovSolution μ (Set.Ioo lo hi) e s₀ b v)
    (hno : ¬∃ T ∈ Set.Ioo (0 : ℝ) 2,
      0 < μ {X | FrozenMismatch (Set.Ioo lo hi) s₀ b T X (v T X)}) :
    SelectedBeforeTwo μ s₀ b v := by
  have hpos : ∀ᵐ t ∂positiveTime, 0 < t := by
    unfold positiveTime
    exact ae_restrict_mem measurableSet_Ioi
  refine (hpos.and hv.values).mono fun t ht => ?_
  by_cases ht2 : t < 2
  · have hz : μ {X | FrozenMismatch (Set.Ioo lo hi) s₀ b t X (v t X)} = 0 := by
      by_contra hn
      exact hno ⟨t, ⟨ht.1, ht2⟩, pos_iff_ne_zero.mpr hn⟩
    have hg : ∀ᵐ X ∂μ, ¬FrozenMismatch (Set.Ioo lo hi) s₀ b t X (v t X) := by
      apply ae_iff.mpr
      refine measure_mono_null ?_ hz
      intro X hx
      exact Classical.byContradiction hx
    refine (ht.2.and hg).mono fun X hx _ => ?_
    by_contra hn
    apply hx.2
    refine ⟨hx.1, hb.exists_frozen_trajectory hx.1 ht.1.le X, ?_⟩
    intro Y hY he
    exact hn ⟨Y, hY, he⟩
  · exact Eventually.of_forall fun X h => (ht2 h).elim

/-- A sufficient geometric criterion for failure of entropy selection.
The conclusion is a positive-measure set at a single positive time,
with a feasible trial and a mismatch for every frozen trajectory. The
hypotheses concerning the two tubes involve only the economic primitives. -/
theorem KruzhkovSolution.failure_of_intersecting_tubes
    [CompleteSpace E] [SecondCountableTopology E]
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (D₀ D₁ : ExtremeTube N (Set.Ioo lo hi) s₀ b)
    (hne : D₀.level ≠ D₁.level)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (X : Fin N → E)
    (hx₀ : 0 < tubeArgument D₀.A D₀.center t X)
    (hx₁ : 0 < tubeArgument D₁.A D₁.center t X) :
    ∃ T ∈ Set.Ioo (0 : ℝ) 2,
      0 < configurationLebesgue N e
        {Z | FrozenMismatch (Set.Ioo lo hi) s₀ b T Z (v T Z)} := by
  by_contra hno
  have hsel := selectedBeforeTwo_of_no_mismatch hb hv hno
  have h₀ := hv.extreme_in_tube hI hb.control D₀ hsel
  have h₁ := hv.extreme_in_tube hI hb.control D₁ hsel
  exact hne (ExtremeTube.level_eq_of_intersection e D₀ D₁ h₀ h₁ ht X hx₀ hx₁)

end IntersectingTubes

end

end FE260





namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

section PlateauProfiles

private theorem order_one_le_three : (1 : WithTop ENat) ≤ 3 := by
  have h : (1 : WithTop ENat) ≤ 2 :=
    show (1 : WithTop ENat) ≤ 1 + 1 from le_add_of_nonneg_right zero_le_one
  exact h.trans (show (2 : WithTop ENat) ≤ 2 + 1 from le_add_of_nonneg_right zero_le_one)

/-- A C³ positive-part fourth power. -/
def fourthPart (x : ℝ) : ℝ := oneSidedSquare x * oneSidedSquare x

theorem fourthPart_smooth : ContDiff ℝ 3 fourthPart := by
  have he : fourthPart = fun x => momentProfile (1 - x) := by
    funext x
    simp only [fourthPart, momentProfile, sub_sub_cancel]
  have hl : ContDiff ℝ 3 (fun x : ℝ => 1 - x) := by fun_prop
  rw [he]
  exact momentProfile_contDiff_three.comp hl

theorem fourthPart_nonneg (x : ℝ) : 0 ≤ fourthPart x :=
  mul_nonneg (oneSidedSquare_cutoff.nonneg x) (oneSidedSquare_cutoff.nonneg x)

theorem fourthPart_zero {x : ℝ} (hx : x ≤ 0) : fourthPart x = 0 := by
  rw [fourthPart, oneSidedSquare_cutoff.zero x hx, zero_mul]

theorem fourthPart_pos {x : ℝ} (hx : 0 < x) : 0 < fourthPart x :=
  mul_pos (oneSidedSquare_cutoff.pos x hx) (oneSidedSquare_cutoff.pos x hx)

/-- A smooth decreasing switch with two exact plateaus. -/
def fallingSwitch (p q x : ℝ) : ℝ :=
  fourthPart (q - x) / (fourthPart (q - x) + fourthPart (x - p))

private theorem fallingSwitch_den_pos {p q : ℝ} (hpq : p < q) (x : ℝ) :
    0 < fourthPart (q - x) + fourthPart (x - p) := by
  rcases lt_or_ge x q with h | h
  · exact add_pos_of_pos_of_nonneg (fourthPart_pos (sub_pos.mpr h)) (fourthPart_nonneg _)
  · exact add_pos_of_nonneg_of_pos (fourthPart_nonneg _)
      (fourthPart_pos (sub_pos.mpr (hpq.trans_le h)))

theorem fallingSwitch_smooth {p q : ℝ} (hpq : p < q) :
    ContDiff ℝ 3 (fallingSwitch p q) := by
  have h₁ : ContDiff ℝ 3 (fun x : ℝ => fourthPart (q - x)) :=
    fourthPart_smooth.comp (show ContDiff ℝ 3 (fun x : ℝ => q - x) by fun_prop)
  have h₂ : ContDiff ℝ 3 (fun x : ℝ => fourthPart (x - p)) :=
    fourthPart_smooth.comp (show ContDiff ℝ 3 (fun x : ℝ => x - p) by fun_prop)
  exact h₁.div (h₁.add h₂) (fun x => (fallingSwitch_den_pos hpq x).ne')

theorem fallingSwitch_mem {p q : ℝ} (hpq : p < q) (x : ℝ) :
    fallingSwitch p q x ∈ Set.Icc (0 : ℝ) 1 := by
  have hd := fallingSwitch_den_pos hpq x
  refine ⟨div_nonneg (fourthPart_nonneg _) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  rw [one_mul]
  exact le_add_of_nonneg_right (fourthPart_nonneg _)

theorem fallingSwitch_left {p q x : ℝ} (hpq : p < q) (hx : x ≤ p) :
    fallingSwitch p q x = 1 := by
  have hh := fourthPart_pos (sub_pos.mpr (hx.trans_lt hpq))
  rw [fallingSwitch, fourthPart_zero (sub_nonpos.mpr hx), add_zero, div_self hh.ne']

theorem fallingSwitch_right {p q x : ℝ} (hx : q ≤ x) :
    fallingSwitch p q x = 0 := by
  rw [fallingSwitch, fourthPart_zero (sub_nonpos.mpr hx), zero_div]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The L² bound for a scalar moment profile follows from compactness
of the interval of relevant moments and vanishing of its derivative
above the cutoff. -/
private theorem moment_L2_of_cutoff {f : ℝ → ℝ} {R : ℝ}
    (hf : ContDiff ℝ 1 f) (hcut : ∀ x : ℝ, R ^ 2 < x → f x = 0) :
    ∃ B : ℝ, IntrinsicL2Bound (momentLinearDerivative (E := E) f) B := by
  let H : ℝ → ℝ := fun x => (deriv f x * 2) ^ 2 * x
  have hd : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  have hc : Continuous H := by unfold H; fun_prop
  have hne : (Set.Icc (0 : ℝ) (R ^ 2)).Nonempty := ⟨0, le_rfl, sq_nonneg _⟩
  obtain ⟨z, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
  have hB : 0 ≤ |H z| + 1 := add_nonneg (abs_nonneg _) zero_le_one
  have hlarge : H z ≤ (|H z| + 1) ^ 2 := by
    nlinarith only [le_abs_self (H z), abs_nonneg (H z), sq_nonneg |H z|]
  refine ⟨|H z| + 1, momentLinearDerivative_L2 hB ?_⟩
  intro x hx
  rcases le_or_gt x (R ^ 2) with h | h
  · exact (show H x ≤ H z from hmax ⟨hx, h⟩).trans hlarge
  · have he : f =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact hcut y hy
    have hz : deriv f x = 0 :=
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he).deriv
    rw [hz]
    simpa only [zero_mul, pow_two] using sq_nonneg (|H z| + 1)

/-- The amplitude a is attained on the inner moment ball. The outer
plateau is zero on all laws with moment at least q. -/
def momentPlateau (a p q : ℝ) (m : Law E) : ℝ :=
  a * fallingSwitch p q m.moment

omit [SecondCountableTopology E] in
theorem momentPlateau_mem {a p q : ℝ} (ha : 0 ≤ a) (hpq : p < q) (m : Law E) :
    momentPlateau a p q m ∈ Set.Icc (0 : ℝ) a := by
  have h := fallingSwitch_mem hpq m.moment
  exact ⟨mul_nonneg ha h.1, mul_le_of_le_one_right ha h.2⟩

omit [SecondCountableTopology E] in
theorem momentPlateau_inner {a p q : ℝ} {m : Law E} (hpq : p < q)
    (hm : m.moment ≤ p) : momentPlateau a p q m = a := by
  rw [momentPlateau, fallingSwitch_left hpq hm, mul_one]

omit [SecondCountableTopology E] in
theorem momentPlateau_outer {a p q : ℝ} {m : Law E} (hm : q ≤ m.moment) :
    momentPlateau a p q m = 0 := by
  rw [momentPlateau, fallingSwitch_right hm, mul_zero]

/-- Both plateau thresholds can be chosen independently of the empirical
size. The proof verifies the all-law cutoff, the functional derivative,
its joint continuity, its uniform L² bound and every empirical Hessian. -/
theorem momentPlateau_pilot [ProperSpace E] {lo hi a p q : ℝ}
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (ha : 0 < a) (hahi : a < hi) (hpq : p < q) :
    ∃ G : Law E → E → ℝ, ∃ B : ℝ,
      PilotInitial (Set.Ioo lo hi) (momentPlateau a p q) G (|q| + 1) ∧
      IntrinsicL2Bound G B := by
  let f : ℝ → ℝ := fun x => a * fallingSwitch p q x
  have hf : ContDiff ℝ 3 f := contDiff_const.mul (fallingSwitch_smooth hpq)
  have hf1 : ContDiff ℝ 1 f := hf.of_le order_one_le_three
  have hcut (x : ℝ) (hx : (|q| + 1) ^ 2 < x) : f x = 0 := by
    have hqx : q ≤ x := by
      nlinarith only [hx, le_abs_self q, abs_nonneg q, sq_nonneg |q|]
    simp only [f, fallingSwitch_right hqx, mul_zero]
  have hdata (m : Law E) (hm : (|q| + 1) ^ 2 < m.moment) : momentDatum f m = 0 :=
    hcut m.moment hm
  have hr (m : Law E) : momentPlateau a p q m ∈ Set.Icc (0 : ℝ) a :=
    momentPlateau_mem ha.le hpq m
  obtain ⟨B, hB⟩ := moment_L2_of_cutoff (E := E) hf1 hcut
  refine ⟨momentLinearDerivative f, B, ?_, hB⟩
  refine ⟨fun m => ⟨hI.1.trans_le (hr m).1, (hr m).2.trans_lt hahi⟩,
    ⟨a, ?_⟩, hdata, momentDatum_hasLinearFunctionalDerivative hf1,
    momentLinearDerivative_spatial f, momentDatum_continuous hf1.continuous,
    momentLinearDerivative_continuous hf1, ?_⟩
  · intro m
    rw [abs_of_nonneg (hr m).1]
    exact (hr m).2
  · intro n hn
    exact empirical_holder_of_three hdata n (hf.comp (empirical_moment_contDiff n 3))

end PlateauProfiles

section ExcursionClock

/-- The displacement pulse starts and ends at zero and equals one at
time one half. Its derivative will perturb an otherwise constant drift. -/
def excursionPulse (t : ℝ) : ℝ := fourthPart (2 * t) * fourthPart (2 - 2 * t)

theorem excursionPulse_three : ContDiff ℝ 3 excursionPulse := by
  have h₁ : ContDiff ℝ 3 (fun t : ℝ => 2 * t) := by fun_prop
  have h₂ : ContDiff ℝ 3 (fun t : ℝ => 2 - 2 * t) := by fun_prop
  exact (fourthPart_smooth.comp h₁).mul (fourthPart_smooth.comp h₂)

theorem excursionPulse_zero {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) : excursionPulse t = 0 := by
  rcases ht with h | h
  · rw [excursionPulse, fourthPart_zero (show 2 * t ≤ 0 by linarith only [h]), zero_mul]
  · rw [excursionPulse, fourthPart_zero (show 2 - 2 * t ≤ 0 by linarith only [h]), mul_zero]

theorem excursionPulse_peak : excursionPulse (1 / 2) = 1 := by
  norm_num [excursionPulse, fourthPart, oneSidedSquare, max_def]

theorem excursionPulse_deriv_c1 : ContDiff ℝ 1 (deriv excursionPulse) := by
  have h₂ : ContDiff ℝ 2 (fderiv ℝ excursionPulse) :=
    excursionPulse_three.fderiv_right le_rfl
  have h12 : (1 : WithTop ENat) ≤ 2 :=
    show (1 : WithTop ENat) ≤ 1 + 1 from le_add_of_nonneg_right zero_le_one
  have h₁ := h₂.of_le h12
  change ContDiff ℝ 1 (fun t => fderiv ℝ excursionPulse t 1)
  fun_prop

/-- Uniform speed and time-Lipschitz bounds for the pulse. These bounds
are obtained before choosing any particle or state dimension. -/
theorem excursionPulse_velocity_bounds :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ t, |deriv excursionPulse t| ≤ M) ∧
      ∀ t u, |deriv excursionPulse t - deriv excursionPulse u| ≤ L * |t - u| := by
  have hout (t : ℝ) (ht : 1 < ‖t‖) : excursionPulse t = 0 := by
    apply excursionPulse_zero
    rw [Real.norm_eq_abs] at ht
    rcases le_total t 0 with h | h
    · exact Or.inl h
    · rw [abs_of_nonneg h] at ht
      exact Or.inr ht.le
  have hdout (t : ℝ) (ht : 1 < ‖t‖) : deriv excursionPulse t = 0 := by
    change fderiv ℝ excursionPulse t 1 = 0
    rw [fderiv_zero_outside hout t ht]
    rfl
  obtain ⟨L, hL, hLip⟩ := supported_c1_lipschitz_bound excursionPulse_deriv_c1
    zero_le_one hdout
  have hM : 0 ≤ |deriv excursionPulse 0| + L := add_nonneg (abs_nonneg _) hL
  refine ⟨|deriv excursionPulse 0| + L, L, hM, hL, ?_, ?_⟩
  · intro t
    rcases le_or_gt ‖t‖ 1 with h | h
    · have hh : |deriv excursionPulse t - deriv excursionPulse 0| ≤ L * ‖t‖ := by
        simpa only [sub_zero, Real.norm_eq_abs] using hLip t 0
      have ht := abs_add_le (deriv excursionPulse t - deriv excursionPulse 0)
        (deriv excursionPulse 0)
      rw [sub_add_cancel] at ht
      linarith only [ht, hh, mul_le_of_le_one_right hL h]
    · rw [hdout t h, abs_zero]
      exact hM
  · intro t u
    simpa only [Real.norm_eq_abs] using hLip t u

end ExcursionClock

section ExcursionGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : ℕ} {Z P D : Fin N → E} {C : ℝ}

/-- Z is the crossing configuration, P the common drift and D the
transient displacement. The linear change in squared radius due to P
vanishes. The displacement D has a definite outward component at Z. -/
structure ExcursionGeometry (Z P D : Fin N → E) (C : ℝ) : Prop where
  positive : 0 < C
  radius : ∀ i, ‖Z i‖ ≤ 2 * C
  offset : ∀ i, ‖D i‖ ≤ 1
  drift : ∀ i, (2 + 2 * ‖P i‖) ^ 2 ≤ C / 8
  transverse : radialPair Z P = 0
  outward : (N : ℝ) * C / 4 ≤ radialPair Z D

/-- Replicating one two-direction configuration produces the required
geometry at every empirical size, with the same scale C. -/
theorem orthogonal_excursion_geometry (u v p : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hvu : inner ℝ v u = 0)
    (hp : inner ℝ u p = inner ℝ v p) (hC : 0 < C)
    (hlarge : (2 + 2 * ‖p‖) ^ 2 ≤ C / 8) (N : ℕ) :
    ExcursionGeometry (fun _ : Fin N => C • (u - v)) (fun _ => p) (fun _ => u) C := by
  have hinner (w : E) : inner ℝ (C • (u - v)) w =
      C * (inner ℝ u w - inner ℝ v w) := by
    rw [real_inner_comm, inner_smul_right, real_inner_comm, inner_sub_left]
  have hperp : inner ℝ (C • (u - v)) p = 0 := by
    rw [hinner, hp, sub_self, mul_zero]
  have hrad : inner ℝ (C • (u - v)) u = C := by
    rw [hinner, hvu, real_inner_self_eq_norm_sq, hu, one_pow, sub_zero, mul_one]
  refine ⟨hC, ?_, fun _ => hu.le, fun _ => hlarge, ?_, ?_⟩
  · intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hC]
    have h := norm_sub_le u v
    rw [hu, hv] at h
    linarith only [mul_le_mul_of_nonneg_left h hC.le]
  · simp [radialPair, hperp]
  · simp only [radialPair, hrad, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hC.le]

variable [MeasurableSpace E] [BorelSpace E] [NeZero N]

/-- The thresholds are separated by C/8. -/
def excursionDatum (a C : ℝ) (Z : Fin N → E) : Law E → ℝ :=
  momentPlateau a ((Law.empirical Z).moment - C / 4)
    ((Law.empirical Z).moment - C / 8)

theorem excursionDatum_mem {a : ℝ} (ha : 0 ≤ a) (hC : 0 < C)
    (Z : Fin N → E) (m : Law E) : excursionDatum a C Z m ∈ Set.Icc (0 : ℝ) a := by
  exact momentPlateau_mem ha (by linarith only [hC]) m

private theorem empirical_displacement_identity (Z H : Fin N → E) :
    ((Law.empirical (Z + H)).moment - (Law.empirical Z).moment) * (N : ℝ) =
      2 * radialPair Z H + ∑ i, ‖H i‖ ^ 2 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have he : (Law.empirical (Z + H)).moment = (Law.empirical Z).moment +
      (N : ℝ)⁻¹ * (2 * radialPair Z H + ∑ i, ‖H i‖ ^ 2) := by
    simp only [Law.moment_empirical, Pi.add_apply, norm_add_sq_real,
      Finset.sum_add_distrib, radialPair, ← Finset.mul_sum]
    ring
  rw [he, add_sub_cancel_left, ← div_eq_inv_mul, div_mul_cancel₀ _ hn.ne']

/-- Uniform plateau separation under every admissible amount of common
translation and every small spatial error. In particular this is an
estimate on an open region, rather than just on the two center curves. -/
theorem ExcursionGeometry.plateau_response (hg : ExcursionGeometry Z P D C)
    (a : ℝ) {c κ : ℝ} (hc : c = 0 ∨ c = 1) (hκ : |κ| ≤ 2)
    (W : Fin N → E) (hW : ∀ i, ‖W i‖ ≤ 1 / 64) :
    excursionDatum a C Z (Law.empirical (Z + (W - c • D + κ • P))) = c * a := by
  let H := W - c • D + κ • P
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hc' : |c| ≤ 1 := by rcases hc with h | h <;> rw [h] <;> norm_num
  have hpair : radialPair Z H = radialPair Z W - c * radialPair Z D := by
    have he : radialPair Z H = radialPair Z W - c * radialPair Z D +
        κ * radialPair Z P := by
      simp only [H, radialPair, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        inner_add_right, inner_sub_right, inner_smul_right, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.mul_sum]
    rw [he, hg.transverse, mul_zero, add_zero]
  have hsmall : |radialPair Z W| ≤ (N : ℝ) * (C / 32) := by
    unfold radialPair
    apply abs_sum_fin_bound
    intro i
    calc
      _ ≤ ‖Z i‖ * ‖W i‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * C) * (1 / 64) :=
        mul_le_mul (hg.radius i) (hW i) (norm_nonneg _) (mul_nonneg zero_le_two hg.positive.le)
      _ = C / 32 := by ring
  have hi (i : Fin N) : ‖H i‖ ^ 2 ≤ C / 8 := by
    have hd : ‖c • D i‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc').trans (hg.offset i)
    have hp : ‖κ • P i‖ ≤ 2 * ‖P i‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hκ (norm_nonneg _)
    have hh : ‖H i‖ ≤ 2 + 2 * ‖P i‖ := by
      change ‖W i - c • D i + κ • P i‖ ≤ _
      refine (norm_add_le _ _).trans (add_le_add ?_ hp)
      exact (norm_sub_le _ _).trans (by linarith only [hW i, hd])
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (hg.drift i)
  have hupper : (∑ i, ‖H i‖ ^ 2) ≤ (N : ℝ) * (C / 8) := by
    calc
      _ ≤ ∑ _i : Fin N, C / 8 := Finset.sum_le_sum fun i _ => hi i
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnonneg : 0 ≤ ∑ i, ‖H i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := empirical_displacement_identity Z H
  rw [hpair] at he
  have hgap : (Law.empirical Z).moment - C / 4 < (Law.empirical Z).moment - C / 8 := by
    linarith only [hg.positive]
  change momentPlateau a ((Law.empirical Z).moment - C / 4)
    ((Law.empirical Z).moment - C / 8) (Law.empirical (Z + H)) = c * a
  rcases hc with h | h
  · have hout : (Law.empirical Z).moment - C / 8 ≤ (Law.empirical (Z + H)).moment := by
      rw [h, zero_mul, sub_zero] at he
      apply le_of_mul_le_mul_right _ hn
      linarith only [he, (abs_le.mp hsmall).1, hnonneg, mul_pos hn hg.positive]
    rw [momentPlateau_outer hout, h, zero_mul]
  · have hin : (Law.empirical (Z + H)).moment ≤ (Law.empirical Z).moment - C / 4 := by
      rw [h, one_mul] at he
      apply le_of_mul_le_mul_right _ hn
      linarith only [he, (abs_le.mp hsmall).2, hupper, hg.outward, mul_pos hn hg.positive]
    rw [momentPlateau_inner hgap hin, h, one_mul]

end ExcursionGeometry

section ExcursionTrajectories

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : ℕ} {Z P D X : Fin N → E} {K L a C c t r : ℝ}
  {I : Set ℝ} {b : ℝ → ℝ → E → E} {Y : ℝ → Fin N → E}

def excursionPath (P D : Fin N → E) (t : ℝ) : Fin N → E :=
  t • P + excursionPulse t • D

def excursionVector (P D : Fin N → E) (t : ℝ) : Fin N → E :=
  P + deriv excursionPulse t • D

def excursionCenter (Z P D : Fin N → E) (c t : ℝ) : Fin N → E :=
  Z + c • (excursionPath P D t - excursionPath P D (1 / 2))

def excursionArea : ℝ := 1 / 16384

theorem excursionArea_pos : 0 < excursionArea := by norm_num [excursionArea]

private theorem excursionPath_zero (P D : Fin N → E) : excursionPath P D 0 = 0 := by
  simp [excursionPath, excursionPulse_zero (t := 0) (Or.inl le_rfl)]

private theorem excursionPath_peak (P D : Fin N → E) :
    excursionPath P D (1 / 2) = (1 / 2 : ℝ) • P + D := by
  rw [excursionPath, excursionPulse_peak, one_smul]

private theorem excursionPath_late (P D : Fin N → E) (ht : 1 ≤ t) :
    excursionPath P D t = t • P := by
  rw [excursionPath, excursionPulse_zero (Or.inr ht), zero_smul, add_zero]

private theorem scalar_times_vector_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → ℝ} {s u : ℝ}
    (h : HasDerivAt f s u) (x : F) : HasDerivAt (fun z => f z • x) (s • x) u := by
  have hc : Continuous (fun z : ℝ => z • x) := by fun_prop
  have hh := (hc.tendsto s).comp (hasDerivAt_iff_tendsto_slope.mp h)
  rw [hasDerivAt_iff_tendsto_slope]
  refine hh.congr' (Eventually.of_forall fun z => ?_)
  change ((z - u)⁻¹ • (f z - f u)) • x = (z - u)⁻¹ • (f z • x - f u • x)
  rw [smul_eq_mul, mul_smul, sub_smul]

private theorem constant_times_curve_deriv {f : ℝ → E} {w : E} {u : ℝ}
    (h : HasDerivAt f w u) (c : ℝ) : HasDerivAt (fun z => c • f z) (c • w) u := by
  have hc : Continuous (fun z : E => c • z) := by fun_prop
  have hh := (hc.tendsto w).comp (hasDerivAt_iff_tendsto_slope.mp h)
  rw [hasDerivAt_iff_tendsto_slope]
  refine hh.congr' (Eventually.of_forall fun z => ?_)
  change c • ((z - u)⁻¹ • (f z - f u)) = (z - u)⁻¹ • (c • f z - c • f u)
  rw [← smul_sub, smul_smul, smul_smul, mul_comm c]

private theorem excursionPath_deriv (P D : Fin N → E) (t : ℝ) (i : Fin N) :
    HasDerivAt (fun u => excursionPath P D u i) (excursionVector P D t i) t := by
  have hd := (excursionPulse_three.of_le order_one_le_three).differentiable one_ne_zero
  have hh := (scalar_times_vector_deriv (hasDerivAt_id' t) (P i)).add
    (scalar_times_vector_deriv (hd t).hasDerivAt (D i))
  simp only [one_smul] at hh
  change HasDerivAt ((fun z : ℝ => z • P i) + (fun z : ℝ => excursionPulse z • D i))
    (P i + deriv excursionPulse t • D i) t
  exact hh

private theorem excursionCenter_smooth (Z P D : Fin N → E) (c : ℝ) :
    ContDiff ℝ 1 (excursionCenter Z P D c) := by
  have hp := excursionPulse_three.of_le order_one_le_three
  unfold excursionCenter excursionPath
  fun_prop

private theorem excursionCenter_deriv (Z P D : Fin N → E) (c t : ℝ) (i : Fin N) :
    HasDerivAt (fun u => excursionCenter Z P D c u i) (c • excursionVector P D t i) t := by
  exact (constant_times_curve_deriv
    ((excursionPath_deriv P D t i).sub_const (excursionPath P D (1 / 2) i)) c).const_add (Z i)

/-- The velocity has a linear dependence on the frozen level on the
neighborhood of each particle used by the excursion. This permits
spatially distinct velocity rules for different particles. -/
def ExcursionField (I : Set ℝ) (b : ℝ → ℝ → E → E) (K a : ℝ)
    (Z P D : Fin N → E) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 2, ∀ i, ∀ r ∈ I, ∀ y : E, ‖y - Z i‖ ≤ 4 * K + 1 →
    b t r y = (r / a) • excursionVector P D t i

private theorem ExcursionField.speed (hf : ExcursionField I b K a Z P D)
    (hb : VelocityControl I b K L) (ha : 0 < a) (haI : a ∈ I)
    (ht : t ∈ Set.Icc (0 : ℝ) 2) (i : Fin N) : ‖excursionVector P D t i‖ ≤ K := by
  have hh := hb.speed t ht.1 a haI (Z i)
  have hz : ‖Z i - Z i‖ ≤ 4 * K + 1 := by
    rw [sub_self, norm_zero]
    linarith only [hb.speed_nonneg]
  rw [hf t ht i a haI (Z i) hz, div_self ha.ne', one_smul] at hh
  exact hh

private theorem ExcursionField.center_bound (hf : ExcursionField I b K a Z P D)
    (hb : VelocityControl I b K L) (ha : 0 < a) (haI : a ∈ I)
    (hc : |c| ≤ 1) (ht : t ∈ Set.Icc (0 : ℝ) 2) (i : Fin N) :
    ‖excursionCenter Z P D c t i - Z i‖ ≤ 2 * K := by
  have hd (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) 2) :
      HasDerivWithinAt (fun s => excursionPath P D s i) (excursionVector P D u i)
        (Set.Icc 0 2) u := (excursionPath_deriv P D u i).hasDerivWithinAt
  have hn (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 2) : ‖excursionVector P D u i‖ ≤ K :=
    hf.speed hb ha haI hu i
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by constructor <;> norm_num
  have hh := (convex_Icc (0 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hn hmid ht
  have hdiff : ‖excursionPath P D t i - excursionPath P D (1 / 2) i‖ ≤
      K * ‖t - (1 / 2 : ℝ)‖ := by simpa only [norm_sub_rev] using hh
  have htime : ‖t - (1 / 2 : ℝ)‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [ht.1, ht.2]
  simp only [excursionCenter, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hdiff.trans ?_)
  rw [mul_comm (2 : ℝ) K]
  exact mul_le_mul_of_nonneg_left htime hb.speed_nonneg

private theorem excursion_tube_error {γ : ℝ → Fin N → E}
    (ht : t ≤ 2) (hX : 0 < tubeArgument excursionArea γ t X) (i : Fin N) :
    ‖X i - γ t i‖ ≤ 1 / 64 := by
  have hs : ‖X i - γ t i‖ ^ 2 ≤ ∑ j, ‖X j - γ t j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖X j - γ t j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hh : (∑ j, ‖X j - γ t j‖ ^ 2) < excursionArea * (1 + t) := sub_pos.mp hX
  unfold excursionArea at hh
  nlinarith only [hs, hh, ht, sq_nonneg (‖X i - γ t i‖ - 1 / 64)]

private theorem ExcursionField.tube_bound (hf : ExcursionField I b K a Z P D)
    (hb : VelocityControl I b K L) (ha : 0 < a) (haI : a ∈ I)
    (hc : |c| ≤ 1) (ht : t ∈ Set.Icc (0 : ℝ) 2)
    (hX : 0 < tubeArgument excursionArea (excursionCenter Z P D c) t X) (i : Fin N) :
    ‖X i - Z i‖ ≤ 2 * K + 1 := by
  have htri := dist_triangle (X i) (excursionCenter Z P D c t i) (Z i)
  simp only [dist_eq_norm] at htri
  linarith only [htri, excursion_tube_error ht.2 hX i, hf.center_bound hb ha haI hc ht i]

/-- Integrating the actual frozen ODE through the locally homogeneous
region gives the initial configuration explicitly. The travel estimate
keeps the entire path in that region. -/
theorem ExcursionField.frozen_formula (hf : ExcursionField I b K a Z P D)
    (hb : VelocityControl I b K L) (hr : r ∈ I) (ht : t ∈ Set.Icc (0 : ℝ) 2)
    (hX : ∀ i, ‖X i - Z i‖ ≤ 2 * K + 1) (hY : IsFrozenTrajectory b t X r Y) :
    Y 0 = X - (r / a) • excursionPath P D t := by
  funext i
  have hstay (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖Y u i - Z i‖ ≤ 4 * K + 1 := by
    have htri := dist_triangle (Y u i) (X i) (Z i)
    simp only [dist_eq_norm] at htri
    have htime : K * (t - u) ≤ K * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [ht.2, hu.1]) hb.speed_nonneg
    linarith only [htri, hX i, hY.travel_bound hb hr i u hu, htime]
  let U : ℝ → E := fun u => Y u i - (r / a) • excursionPath P D u i
  have hd (u : ℝ) (hu : u ∈ Set.Icc 0 t) :
      HasDerivWithinAt U (0 : E) (Set.Icc 0 t) u := by
    have hy := hY.2 u hu i
    rw [hf u ⟨hu.1, hu.2.trans ht.2⟩ i r hr (Y u i) (hstay u hu)] at hy
    have hg : HasDerivWithinAt (fun s => (r / a) • excursionPath P D s i)
        ((r / a) • excursionVector P D u i) (Set.Icc 0 t) u :=
      (constant_times_curve_deriv (excursionPath_deriv P D u i) (r / a)).hasDerivWithinAt
    have hh := hy.sub hg
    rw [sub_self] at hh
    exact hh
  have hn (u : ℝ) (_ : u ∈ Set.Icc 0 t) : ‖(0 : E)‖ ≤ (0 : ℝ) := by simp
  have hzero : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht.1⟩
  have hend : t ∈ Set.Icc 0 t := ⟨ht.1, le_rfl⟩
  have hh := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hn hend hzero
  have he : ‖U 0 - U t‖ ≤ 0 := by simpa only [zero_mul, norm_sub_rev] using hh
  have heq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  simpa only [U, excursionPath_zero, Pi.zero_apply, smul_zero, sub_zero,
    hY.1, Pi.sub_apply, Pi.smul_apply] using heq

variable [MeasurableSpace E] [BorelSpace E] [NeZero N] {lo hi : ℝ}

/-- For late times every trial in the initial range returns the same
plateau on its tube. The common drift cancels in the linear moment term,
even though the frozen trial need not equal the tube's level. -/
theorem ExcursionField.late_return
    (hf : ExcursionField (Set.Ioo lo hi) b K a Z P D)
    (hb : VelocityControl (Set.Ioo lo hi) b K L) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (ha : 0 < a) (haI : a ∈ Set.Ioo lo hi) (hg : ExcursionGeometry Z P D C)
    (hc : c = 0 ∨ c = 1) (ht₁ : 1 ≤ t) (ht₂ : t < 2)
    (hX : 0 < tubeArgument excursionArea (excursionCenter Z P D c) t X)
    (hr : r ∈ Set.range (excursionDatum a C Z)) (hY : IsFrozenTrajectory b t X r Y) :
    excursionDatum a C Z (Law.empirical (Y 0)) = c * a := by
  obtain ⟨m, hm⟩ := hr
  have hrange := excursionDatum_mem ha.le hg.positive Z m
  rw [hm] at hrange
  have hrI : r ∈ Set.Ioo lo hi := ⟨hI.1.trans_le hrange.1, hrange.2.trans_lt haI.2⟩
  have hrat : 0 ≤ r / a ∧ r / a ≤ 1 :=
    ⟨div_nonneg hrange.1 ha.le, (div_le_iff₀ ha).mpr (by rw [one_mul]; exact hrange.2)⟩
  have hcabs : |c| ≤ 1 := by rcases hc with h | h <;> rw [h] <;> norm_num
  have hc01 : 0 ≤ c ∧ c ≤ 1 := by rcases hc with h | h <;> rw [h] <;> norm_num
  have ht : t ∈ Set.Icc (0 : ℝ) 2 := ⟨zero_le_one.trans ht₁, ht₂.le⟩
  let W := X - excursionCenter Z P D c t
  let κ := c * (t - 1 / 2) - (r / a) * t
  have hW (i : Fin N) : ‖W i‖ ≤ 1 / 64 := excursion_tube_error ht₂.le hX i
  have hκ : |κ| ≤ 2 := by
    have hhalf : 0 ≤ t - 1 / 2 := by linarith only [ht₁]
    have h₁ := mul_nonneg hc01.1 hhalf
    have h₂ := mul_le_of_le_one_left hhalf hc01.2
    have h₃ := mul_nonneg hrat.1 ht.1
    have h₄ := mul_le_of_le_one_left ht.1 hrat.2
    unfold κ
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂, h₃, h₄, ht₂]
  have he : Y 0 = Z + (W - c • D + κ • P) := by
    rw [hf.frozen_formula hb hrI ht (hf.tube_bound hb ha haI hcabs ht hX) hY]
    unfold W excursionCenter κ
    rw [excursionPath_late P D ht₁, excursionPath_peak P D]
    simp only [sub_smul, smul_sub, smul_add, mul_smul]
    abel
  rw [he]
  exact hg.plateau_response a hc hκ W hW

end ExcursionTrajectories

section ExcursionTubes

/-- Choose a clipping level close enough to the indicated endpoint.
The width is uniform over every velocity with norm bounded by K. -/
private theorem excursion_clip {a c K ε : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    (hε : 0 < ε) (hc : c = 0 ∨ c = 1) :
    ∃ k σ : ℝ, k ∈ Set.Icc 0 a ∧ (σ = 1 ∨ σ = -1) ∧
      0 < σ * (c * a - k) ∧ (∀ r ∈ Set.Icc 0 a, 0 ≤ σ * (c * a - r)) ∧
      ∀ r ∈ Set.uIcc k (c * a), |r / a - c| * K ≤ ε := by
  let δ := min 1 (ε / (K + 1))
  have hk1 : 0 < K + 1 := add_pos_of_nonneg_of_pos hK zero_lt_one
  have hd : 0 < δ := lt_min zero_lt_one (div_pos hε hk1)
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hdK : δ * K ≤ ε := by
    have hh : δ * (K + 1) ≤ ε := (le_div_iff₀ hk1).mp (min_le_right _ _)
    linarith only [hh, hd]
  have hdap := mul_pos hd ha
  have hda : δ * a ≤ a := mul_le_of_le_one_left ha.le hd1
  rcases hc with h | h
  · rw [h, zero_mul]
    refine ⟨δ * a, -1, ⟨hdap.le, hda⟩, Or.inr rfl, by linarith only [hdap], ?_, ?_⟩
    · intro r hr
      linarith only [hr.1]
    · intro r hr
      change min (δ * a) 0 ≤ r ∧ r ≤ max (δ * a) 0 at hr
      rw [min_eq_right hdap.le, max_eq_left hdap.le] at hr
      rw [sub_zero, abs_of_nonneg (div_nonneg hr.1 ha.le)]
      exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mpr hr.2) hK).trans hdK
  · rw [h, one_mul]
    have hka : a - δ * a ≤ a := sub_le_self _ hdap.le
    refine ⟨a - δ * a, 1, ⟨sub_nonneg.mpr hda, hka⟩, Or.inl rfl,
      by linarith only [hdap], ?_, ?_⟩
    · intro r hr
      linarith only [hr.2]
    · intro r hr
      change min (a - δ * a) a ≤ r ∧ r ≤ max (a - δ * a) a at hr
      rw [min_eq_left hka, max_eq_right hka] at hr
      have hlo : 1 - δ ≤ r / a := (le_div_iff₀ ha).mpr (by linarith only [hr.1])
      have hhi : r / a ≤ 1 := (div_le_iff₀ ha).mpr (by rw [one_mul]; exact hr.2)
      have hab : |r / a - 1| ≤ δ := abs_le.mpr
        ⟨by linarith only [hlo], by linarith only [hhi, hd]⟩
      exact (mul_le_mul_of_nonneg_right hab hK).trans hdK

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {N d : ℕ} [NeZero N]
  {Z P D : Fin N → E} {K L a C lo hi : ℝ} {b : ℝ → ℝ → E → E}

/-- Construct a genuine extreme tube from the excursion geometry. This
construction contains no assumptions about the entropy solution. -/
theorem ExcursionField.extreme_tube
    (hf : ExcursionField (Set.Ioo lo hi) b K a Z P D)
    (hb : VelocityControl (Set.Ioo lo hi) b K L) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (ha : 0 < a) (haI : a ∈ Set.Ioo lo hi) (hg : ExcursionGeometry Z P D C)
    (c : ℝ) (hc : c = 0 ∨ c = 1) :
    ∃ U : ExtremeTube N (Set.Ioo lo hi) (excursionDatum a C Z) b,
      U.level = c * a ∧ 0 < tubeArgument U.A U.center (1 / 2) Z := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN : 0 < 16 * (N : ℝ) := mul_pos (by norm_num) hn
  let ε := min 1 (excursionArea / (16 * (N : ℝ)))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos excursionArea_pos hN)
  have he1 : ε ≤ 1 := min_le_left _ _
  have he2 : ε * (16 * (N : ℝ)) ≤ excursionArea :=
    (le_div_iff₀ hN).mp (min_le_right _ _)
  have hexp : 16 * (N : ℝ) * ε ^ 2 ≤ excursionArea := by
    have hsq : ε ^ 2 ≤ ε := by rw [pow_two]; exact mul_le_of_le_one_right hε.le he1
    exact (mul_le_mul_of_nonneg_left hsq hN.le).trans (by simpa only [mul_comm] using he2)
  obtain ⟨k, σ, hk, hσ, hstrict, hext, hnear⟩ :=
    excursion_clip ha hb.speed_nonneg hε hc
  have hkI : k ∈ Set.Ioo lo hi := ⟨hI.1.trans_le hk.1, hk.2.trans_lt haI.2⟩
  have hlevel : c * a ∈ Set.Ioo lo hi := by
    rcases hc with h | h
    · rw [h, zero_mul]; exact hI
    · rw [h, one_mul]; exact haI
  have hcabs : |c| ≤ 1 := by rcases hc with h | h <;> rw [h] <;> norm_num
  let γ := excursionCenter Z P D c
  let V : ℝ → Fin N → E := fun t => c • excursionVector P D t
  have hinside (t : ℝ) (ht : 0 < t) : 0 < tubeArgument excursionArea γ t (γ t) := by
    simpa [tubeArgument] using mul_pos excursionArea_pos (add_pos zero_lt_one ht)
  have hfield (t : ℝ) (ht : 0 < t) (ht2 : t < 2) (X : Fin N → E)
      (hx : 0 < tubeArgument excursionArea γ t X) (i : Fin N) (r : ℝ)
      (hr : r ∈ Set.Ioo lo hi) : b t r (X i) = (r / a) • excursionVector P D t i := by
    have hh := hf.tube_bound hb ha haI hcabs ⟨ht.le, ht2.le⟩ hx i
    exact hf t ⟨ht.le, ht2.le⟩ i r hr (X i) (by linarith only [hh, hb.speed_nonneg])
  have hflat : ∀ t : ℝ, 0 < t → t < 2 →
      FlatOnTube (Set.Ioo lo hi) b excursionArea γ t := by
    intro t ht ht2 X hx i r hr
    exact (hfield t ht ht2 X hx i r hr).trans
      (hfield t ht ht2 (γ t) (hinside t ht) i r hr).symm
  have hclose : ∀ t : ℝ, 0 < t → t < 2 → ∀ X, 0 < tubeArgument excursionArea γ t X →
      ∀ i, ∀ r ∈ Set.uIcc k (c * a), ‖b t r (X i) - V t i‖ ≤ ε := by
    intro t ht ht2 X hx i r hr
    have hrI : r ∈ Set.Ioo lo hi := by
      change min k (c * a) ≤ r ∧ r ≤ max k (c * a) at hr
      exact ⟨(lt_min hkI.1 hlevel.1).trans_le hr.1,
        hr.2.trans_lt (max_lt hkI.2 hlevel.2)⟩
    rw [hfield t ht ht2 X hx i r hrI]
    change ‖(r / a) • excursionVector P D t i - c • excursionVector P D t i‖ ≤ ε
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hf.speed hb ha haI ⟨ht.le, ht2.le⟩ i)
      (abs_nonneg _)).trans (hnear r hr)
  let U : ExtremeTube N (Set.Ioo lo hi) (excursionDatum a C Z) b :=
    { level := c * a
      clip := k
      orientation := σ
      A := excursionArea
      ε := ε
      center := γ
      velocity := V
      level_mem := hlevel
      clip_mem := hkI
      sign := hσ
      strict := hstrict
      extreme := fun m => hext _ (excursionDatum_mem ha.le hg.positive Z m)
      expansion := hexp
      smooth := excursionCenter_smooth Z P D c
      moves := fun t _ i => excursionCenter_deriv Z P D c t i
      flat := hflat
      close := hclose
      late := fun _ ht₁ ht₂ _ hX _ hr _ hY =>
        hf.late_return hb hI ha haI hg hc ht₁ ht₂ hX hr hY }
  have hpeak : γ (1 / 2) = Z := by simp [γ, excursionCenter]
  have hx := hinside (1 / 2) (by norm_num)
  rw [hpeak] at hx
  exact ⟨U, rfl, hx⟩

/-- A crossing described entirely by the datum, the velocity field,
and the frozen trajectories. -/
def HasExtremeCrossing (N : ℕ) [NeZero N] (I : Set ℝ) (s₀ : Law E → ℝ)
    (b : ℝ → ℝ → E → E) : Prop :=
  ∃ U₀ U₁ : ExtremeTube N I s₀ b, U₀.level ≠ U₁.level ∧
    ∃ W : Fin N → E, 0 < tubeArgument U₀.A U₀.center (1 / 2) W ∧
      0 < tubeArgument U₁.A U₁.center (1 / 2) W

theorem ExcursionField.crossing
    (hf : ExcursionField (Set.Ioo lo hi) b K a Z P D)
    (hb : VelocityControl (Set.Ioo lo hi) b K L) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (ha : 0 < a) (haI : a ∈ Set.Ioo lo hi) (hg : ExcursionGeometry Z P D C) :
    HasExtremeCrossing N (Set.Ioo lo hi) (excursionDatum a C Z) b := by
  obtain ⟨U₀, h₀, hx₀⟩ := hf.extreme_tube hb hI ha haI hg 0 (Or.inl rfl)
  obtain ⟨U₁, h₁, hx₁⟩ := hf.extreme_tube hb hI ha haI hg 1 (Or.inr rfl)
  have hne : U₀.level ≠ U₁.level := by
    rw [h₀, h₁, zero_mul, one_mul]
    exact ha.ne
  exact ⟨U₀, U₁, hne, Z, hx₀, hx₁⟩

theorem HasExtremeCrossing.failure [CompleteSpace E] [SecondCountableTopology E]
    {s : Law E → ℝ} {e : OrthonormalBasis (Fin d) ℝ E}
    {v : ℝ → (Fin N → E) → ℝ}
    (hc : HasExtremeCrossing N (Set.Ioo lo hi) s b)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s b v) :
    ∃ T ∈ Set.Ioo (0 : ℝ) 2, 0 < configurationLebesgue N e
      {X | FrozenMismatch (Set.Ioo lo hi) s b T X (v T X)} := by
  obtain ⟨U₀, U₁, hne, W, hx₀, hx₁⟩ := hc
  have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  exact hv.failure_of_intersecting_tubes hI hb U₀ U₁ hne ht W hx₀ hx₁

/-- The two explicitly constructed tubes meet at the prescribed
configuration at time one half. They have distinct response levels. -/
theorem ExcursionField.selection_failure [CompleteSpace E] [SecondCountableTopology E]
    {e : OrthonormalBasis (Fin d) ℝ E} {v : ℝ → (Fin N → E) → ℝ}
    (hf : ExcursionField (Set.Ioo lo hi) b K a Z P D)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (ha : 0 < a) (haI : a ∈ Set.Ioo lo hi) (hg : ExcursionGeometry Z P D C)
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e
      (excursionDatum a C Z) b v) :
    ∃ T ∈ Set.Ioo (0 : ℝ) 2, 0 < configurationLebesgue N e
      {X | FrozenMismatch (Set.Ioo lo hi) (excursionDatum a C Z) b T X (v T X)} := by
  exact (hf.crossing hb.control hI ha haI hg).failure hb hI hv

end ExcursionTubes

end

end FE260




namespace FE260

noncomputable section

open Metric

section ModulatedFields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ E} {U : E → E}
  {L B M J a lo hi : ℝ}

/-- The spatial modulation of the temporary displacement. Its size is
bounded independently of its spatial derivatives. -/
structure PulseShape (e : OrthonormalBasis (Fin d) ℝ E) (U : E → E)
    (L B : ℝ) : Prop where
  lip_nonneg : 0 ≤ L
  second_nonneg : 0 ≤ B
  smooth : ContDiff ℝ 3 U
  size : ∀ y, ‖U y‖ ≤ 1
  space : ∀ y z, ‖U y - U z‖ ≤ L * ‖y - z‖
  second : ∀ y, ‖fderiv ℝ (fderiv ℝ U) y‖ ≤ B
  diagonal : ∀ j : Fin d, ∀ y z : E, inner ℝ (e j) y = inner ℝ (e j) z →
    inner ℝ (e j) (U y) = inner ℝ (e j) (U z)

private theorem pulse_norm_zero (F : Type*) [NormedAddCommGroup F] :
    ‖(0 : F)‖ ≤ (0 : ℝ) := by simp

/-- A generic norm estimate avoids choosing operator-norm instances while
proving the compactness bound for the second spatial derivative. -/
private theorem pulse_supported_norm_bound {X F : Type*}
    [NormedAddCommGroup X] [ProperSpace X] [NormedAddCommGroup F]
    {H : X → F} {R : ℝ} (hR : 0 ≤ R) (hc : Continuous H)
    (hz : ∀ x, R < ‖x‖ → H x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖H x‖ ≤ B := by
  have hne : (closedBall (0 : X) R).Nonempty := ⟨0, mem_closedBall_self hR⟩
  obtain ⟨z, _, hmax⟩ := (isCompact_closedBall (0 : X) R).exists_isMaxOn
    hne hc.norm.continuousOn
  refine ⟨‖H z‖, norm_nonneg _, ?_⟩
  intro x
  rcases le_or_gt ‖x‖ R with hx | hx
  · have hm : x ∈ closedBall (0 : X) R := by
      rw [mem_closedBall, dist_zero_right]
      exact hx
    exact hmax hm
  · rw [hz x hx, norm_zero]
    exact norm_nonneg _

private theorem pulse_scaled_norm_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : ℝ} (c z : ℝ) (w : F) (hw : ‖w‖ ≤ A) :
    ‖c • (z • w)‖ ≤ |c| * |z| * A := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem PulseShape.constant (e : OrthonormalBasis (Fin d) ℝ E)
    (u : E) (hu : ‖u‖ ≤ 1) : PulseShape e (fun _ => u) 0 0 := by
  refine ⟨le_rfl, le_rfl, contDiff_const, fun _ => hu, ?_, ?_, ?_⟩
  · intro y z
    simp
  · intro y
    have he : fderiv ℝ (fun _ : E => u) = (fun _ : E => (0 : E →L[ℝ] E)) := by
      funext x
      simp
    have hz : fderiv ℝ (fun _ : E => (0 : E →L[ℝ] E)) y = 0 := by simp
    rw [he, hz]
    exact pulse_norm_zero (E →L[ℝ] E →L[ℝ] E)
  · intro j y z _
    rfl

/-- A compactly supported smooth modulation has the required uniform
spatial bounds. This allows the modulation to distinguish particle regions. -/
theorem PulseShape.of_supported [ProperSpace E]
    (e : OrthonormalBasis (Fin d) ℝ E) {R : ℝ} (hR : 0 ≤ R)
    (hs : ContDiff ℝ 3 U) (hsize : ∀ y, ‖U y‖ ≤ 1)
    (hout : ∀ y, R < ‖y‖ → U y = 0)
    (hdiag : ∀ j : Fin d, ∀ y z : E, inner ℝ (e j) y = inner ℝ (e j) z →
      inner ℝ (e j) (U y) = inner ℝ (e j) (U z)) :
    ∃ L B : ℝ, PulseShape e U L B := by
  obtain ⟨L, hL, hlip⟩ := supported_c1_lipschitz_bound
    (hs.of_le order_one_le_three) hR hout
  have hd : ContDiff ℝ 2 (fderiv ℝ U) := hs.fderiv_right le_rfl
  have hdd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ U)) := hd.fderiv_right le_rfl
  have hz : ∀ y, R < ‖y‖ → fderiv ℝ (fderiv ℝ U) y = 0 :=
    fderiv_zero_outside (fderiv_zero_outside hout)
  obtain ⟨B, hB, hbound⟩ := pulse_supported_norm_bound
    (F := E →L[ℝ] E →L[ℝ] E) (H := fderiv ℝ (fderiv ℝ U)) hR hdd.continuous hz
  exact ⟨L, B, hL, hB, hs, hsize, hlip, hbound, hdiag⟩

/-- Uniform second derivative control under the affine transformations
used in the primitive of the velocity. -/
private theorem PulseShape.affine_derivatives (hU : PulseShape e U L B)
    (p : E) (c z : ℝ) :
    Differentiable ℝ (fun y => c • (p + z • U y)) ∧
    Differentiable ℝ (fderiv ℝ (fun y => c • (p + z • U y))) ∧
    ∀ y, ‖fderiv ℝ (fderiv ℝ (fun x => c • (p + z • U x))) y‖ ≤ |c| * |z| * B := by
  have h₁ : Differentiable ℝ U :=
    (hU.smooth.of_le order_one_le_three).differentiable one_ne_zero
  have h₂ : ContDiff ℝ 2 (fderiv ℝ U) := hU.smooth.fderiv_right le_rfl
  have h12 : (1 : WithTop ENat) ≤ 2 :=
    show (1 : WithTop ENat) ≤ 1 + 1 from le_add_of_nonneg_right zero_le_one
  have h₃ : Differentiable ℝ (fderiv ℝ U) := (h₂.of_le h12).differentiable one_ne_zero
  have hd (y : E) : HasFDerivAt (fun x => c • (p + z • U x))
      (c • (z • fderiv ℝ U y)) y :=
    (((h₁ y).hasFDerivAt.const_smul z).const_add p).const_smul c
  have he : fderiv ℝ (fun x => c • (p + z • U x)) =
      (fun y => c • (z • fderiv ℝ U y)) := funext fun y => (hd y).fderiv
  have hdd (y : E) : HasFDerivAt (fun x => c • (z • fderiv ℝ U x))
      (c • (z • fderiv ℝ (fderiv ℝ U) y)) y :=
    ((h₃ y).hasFDerivAt.const_smul z).const_smul c
  rw [he]
  refine ⟨fun y => (hd y).differentiableAt, fun y => (hdd y).differentiableAt, ?_⟩
  intro y
  rw [(hdd y).fderiv]
  exact pulse_scaled_norm_bound (F := E →L[ℝ] E →L[ℝ] E) c z
    (fderiv ℝ (fderiv ℝ U) y) (hU.second y)

/-- A common drift with strictly positive and equal coordinates. -/
def pulseDrift (e : OrthonormalBasis (Fin d) ℝ E) (M : ℝ) : E :=
  (M + 1) • ∑ j : Fin d, e j

theorem pulseDrift_coordinate (e : OrthonormalBasis (Fin d) ℝ E)
    (M : ℝ) (j : Fin d) : inner ℝ (e j) (pulseDrift e M) = M + 1 := by
  rw [pulseDrift, inner_smul_right, inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one]
  · intro i _ hi
    exact e.orthonormal.2 hi.symm
  · intro h
    exact (h (Finset.mem_univ j)).elim

/-- Linear dependence on the trial state with a temporary velocity pulse.
The spatial shape is independent of the empirical size. -/
def pulseVelocity (a : ℝ) (p : E) (U : E → E) (t r : ℝ) (y : E) : E :=
  (r / a) • (p + deriv excursionPulse t • U y)

/-- The speed bound is independent of the spatial Lipschitz constant and
of the radius of the regions on which the modulation is constant. -/
def pulseSpeed (lo hi a M : ℝ) (p : E) : ℝ :=
  ((|lo| + |hi|) / a) * (‖p‖ + M)

private theorem pulse_level_bound {r : ℝ} (hr : r ∈ Set.Ioo lo hi) :
    |r| ≤ |lo| + |hi| := by
  rw [abs_le]
  constructor
  · linarith only [hr.1, neg_le_abs lo, abs_nonneg hi]
  · linarith only [hr.2, le_abs_self hi, abs_nonneg lo]

private theorem pulse_ratio_bound {r : ℝ} (ha : 0 < a) (hr : r ∈ Set.Ioo lo hi) :
    |r / a| ≤ (|lo| + |hi|) / a := by
  rw [abs_div, abs_of_pos ha]
  exact div_le_div_of_nonneg_right (pulse_level_bound hr) ha.le

private def pulseCoefficient (a r : ℝ) : ℝ := ∫ u in (0 : ℝ)..r, u / a

private theorem pulseCoefficient_bound {r : ℝ} (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (ha : 0 < a) (hr : r ∈ Set.Ioo lo hi) :
    |pulseCoefficient a r| ≤ ((|lo| + |hi|) / a) * (|lo| + |hi|) := by
  have hh : ‖∫ u in (0 : ℝ)..r, u / a‖ ≤ ((|lo| + |hi|) / a) * |r| := by
    apply norm_interval_from_zero
    intro u hu
    rw [Real.norm_eq_abs]
    exact pulse_ratio_bound ha (open_interval_segment hI hr hu)
  rw [Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (pulse_level_bound hr)
    (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) ha.le))

/-- Compute the spatial dependence of the signed state integral by the
fundamental theorem of calculus, including negative trial states. -/
private theorem pulseVelocity_primitive [CompleteSpace E] (a t r : ℝ)
    (p : E) (U : E → E) :
    velocityPrimitive (pulseVelocity a p U) t r =
      (fun y => pulseCoefficient a r • (p + deriv excursionPulse t • U y)) := by
  funext y
  let q := p + deriv excursionPulse t • U y
  let g : ℝ → ℝ := fun u => u / a
  have hc : Continuous g := by
    simp only [g, div_eq_mul_inv]
    fun_prop
  have hd (x : ℝ) : HasDerivAt (fun u => pulseCoefficient a u • q) (g x • q) x :=
    scalar_times_vector_deriv (picard_integral_deriv hc 0 x) q
  have hq : Continuous (fun x => g x • q) := hc.smul continuous_const
  have hh : (∫ x in (0 : ℝ)..r, g x • q) =
      pulseCoefficient a r • q - pulseCoefficient a 0 • q :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hq.intervalIntegrable _ _)
  have hz : pulseCoefficient a 0 = 0 := by simp [pulseCoefficient]
  rw [hz, zero_smul, sub_zero] at hh
  exact hh

/-- The common drift dominates the pulse in each coordinate, giving
strict positivity of every state derivative, even off the flat regions. -/
private theorem PulseShape.increasing (hU : PulseShape e U L B)
    {t : ℝ} (ha : 0 < a) (hm : |deriv excursionPulse t| ≤ M)
    (r : ℝ) (y : E) (j : Fin d) :
    0 < deriv (fun s => inner ℝ (e j) (pulseVelocity a (pulseDrift e M) U t s y)) r := by
  let q := pulseDrift e M + deriv excursionPulse t • U y
  have hcoord : |inner ℝ (e j) (U y)| ≤ 1 := by
    have hh := abs_real_inner_le_norm (e j) (U y)
    rw [e.orthonormal.1 j, one_mul] at hh
    exact hh.trans (hU.size y)
  have hpulse : |deriv excursionPulse t * inner ℝ (e j) (U y)| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hcoord).trans hm
  have hq : 0 < inner ℝ (e j) q := by
    unfold q
    rw [inner_add_right, pulseDrift_coordinate, inner_smul_right]
    linarith only [(abs_le.mp hpulse).1]
  have he : (fun s => inner ℝ (e j) (pulseVelocity a (pulseDrift e M) U t s y)) =
      (fun s : ℝ => s * a⁻¹ * inner ℝ (e j) q) := by
    funext s
    change inner ℝ (e j) ((s / a) • q) = _
    rw [inner_smul_right, div_eq_mul_inv]
  have hd := ((hasDerivAt_id' r).mul_const a⁻¹).mul_const (inner ℝ (e j) q)
  rw [he, hd.deriv]
  exact mul_pos (mul_pos zero_lt_one (inv_pos.mpr ha)) hq

set_option maxHeartbeats 800000 in
/-- Verify every pilot velocity assumption for the modulated field. The
state interval is arbitrary and the time Lipschitz estimate holds globally. -/
theorem pulseVelocity_pilot [CompleteSpace E]
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (ha : 0 < a) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hm : ∀ t, |deriv excursionPulse t| ≤ M)
    (htime : ∀ t u, |deriv excursionPulse t - deriv excursionPulse u| ≤ J * |t - u|)
    (hU : PulseShape e U L B) :
    PilotVelocity (Set.Ioo lo hi) e (pulseVelocity a (pulseDrift e M) U)
      (pulseSpeed lo hi a M (pulseDrift e M)) (((|lo| + |hi|) / a) * M * L) := by
  let H := (|lo| + |hi|) / a
  let p := pulseDrift e M
  have hspan : 0 ≤ |lo| + |hi| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hH : 0 ≤ H := div_nonneg hspan ha.le
  have hU₁ : ContDiff ℝ 1 U := hU.smooth.of_le order_one_le_three
  have hUc := hU₁.continuous
  have hdc := excursionPulse_deriv_c1.continuous
  have hc : Continuous (fun z : ℝ × ℝ × E => pulseVelocity a p U z.1 z.2.1 z.2.2) := by
    simp only [pulseVelocity, div_eq_mul_inv]
    fun_prop
  have hreg (t : ℝ) : ContDiff ℝ 1 (fun z : ℝ × E => pulseVelocity a p U t z.1 z.2) := by
    simp only [pulseVelocity, div_eq_mul_inv]
    fun_prop
  change PilotVelocity (Set.Ioo lo hi) e (pulseVelocity a p U)
    (H * (‖p‖ + M)) (H * M * L)
  refine ⟨?_, hc.continuousOn, fun t _ => (hreg t).contDiffOn, ?_, ?_, ?_, ?_⟩
  · refine ⟨mul_nonneg hH (add_nonneg (norm_nonneg _) hM),
      mul_nonneg (mul_nonneg hH hM) hU.lip_nonneg, ?_, ?_, ?_⟩
    · intro t _ y
      have hf : Continuous (fun r => pulseVelocity a p U t r y) := by
        simp only [pulseVelocity, div_eq_mul_inv]
        fun_prop
      exact hf.continuousOn
    · intro t _ r hr y
      have h₁ : ‖deriv excursionPulse t • U y‖ ≤ M := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hU.size y)).trans (hm t)
      rw [pulseVelocity, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (pulse_ratio_bound ha hr)
        ((norm_add_le p _).trans (add_le_add le_rfl h₁)) (norm_nonneg _) hH
    · intro t _ r hr y z
      have he : p + deriv excursionPulse t • U y - (p + deriv excursionPulse t • U z) =
          deriv excursionPulse t • (U y - U z) := by
        rw [smul_sub]
        abel
      unfold pulseVelocity
      rw [← smul_sub, he, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc
        _ ≤ H * (M * (L * ‖y - z‖)) :=
          mul_le_mul (pulse_ratio_bound ha hr)
            (mul_le_mul (hm t) (hU.space y z) (norm_nonneg _) hM)
            (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hH
        _ = _ := by ring
  · intro T _
    refine ⟨1, H * J, zero_lt_one, le_rfl, mul_nonneg hH hJ, ?_⟩
    intro t _ u _ r hr y
    have he : p + deriv excursionPulse t • U y - (p + deriv excursionPulse u • U y) =
        (deriv excursionPulse t - deriv excursionPulse u) • U y := by
      rw [sub_smul]
      abel
    unfold pulseVelocity
    rw [← smul_sub, he, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.rpow_one]
    calc
      _ ≤ H * (J * |t - u|) :=
        mul_le_mul (pulse_ratio_bound ha hr)
          ((mul_le_of_le_one_right (abs_nonneg _) (hU.size y)).trans (htime t u))
          (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hH
      _ = _ := by ring
  · intro t _ r _ j y z hyz
    simp only [pulseVelocity, inner_smul_right, inner_add_right, hU.diagonal j y z hyz]
  · intro t _ r _ y j
    exact hU.increasing ha (hm t) r y j
  · refine ⟨H * (|lo| + |hi|) * M * B,
      mul_nonneg (mul_nonneg (mul_nonneg hH hspan) hM) hU.second_nonneg, ?_⟩
    intro t _ r hr
    rw [pulseVelocity_primitive a t r p U]
    obtain ⟨hd, hdd, hb⟩ := hU.affine_derivatives p (pulseCoefficient a r)
      (deriv excursionPulse t)
    refine ⟨hd, hdd, fun y => (hb y).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pulseCoefficient_bound hI ha hr) (hm t) (abs_nonneg _)
        (mul_nonneg hH hspan)) hU.second_nonneg

/-- Flatness of the spatial modulation on the reachable balls suffices
for the excursion field condition at all times and trial levels. -/
theorem pulseVelocity_on_balls {N : ℕ} {Z D : Fin N → E} {p : E}
    {I : Set ℝ} {K : ℝ}
    (hU : ∀ i, ∀ y : E, ‖y - Z i‖ ≤ 4 * K + 1 → U y = D i) :
    ExcursionField I (pulseVelocity a p U) K a Z (fun _ => p) D := by
  intro t _ i r _ y hy
  change (r / a) • (p + deriv excursionPulse t • U y) =
    (r / a) • (p + deriv excursionPulse t • D i)
  rw [hU i y hy]

end ModulatedFields

section TwoDirections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [ProperSpace E] {d : ℕ} {lo hi : ℝ}

/-- In dimension at least two, a single pair of admissible primitives
gives a crossing simultaneously at every empirical size. -/
theorem multidimensional_L2_crossings
    (e : OrthonormalBasis (Fin d) ℝ E) (hd : 2 ≤ d)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) :
    ∃ s₀ : Law E → ℝ, ∃ G : Law E → E → ℝ, ∃ b : ℝ → ℝ → E → E,
      ∃ R B K L : ℝ,
      PilotInitial (Set.Ioo lo hi) s₀ G R ∧ IntrinsicL2Bound G B ∧
      PilotVelocity (Set.Ioo lo hi) e b K L ∧
      ∀ (N : ℕ) [NeZero N], HasExtremeCrossing N (Set.Ioo lo hi) s₀ b := by
  obtain ⟨M, J, hM, hJ, hm, htime⟩ := excursionPulse_velocity_bounds
  let a := hi / 2
  have ha : 0 < a := half_pos hI.2
  have haI : a ∈ Set.Ioo lo hi := ⟨hI.1.trans ha, half_lt_self hI.2⟩
  let j₀ : Fin d := ⟨0, lt_of_lt_of_le (by norm_num : 0 < 2) hd⟩
  let j₁ : Fin d := ⟨1, hd⟩
  have hne : j₁ ≠ j₀ := by
    intro he
    have hh : (1 : ℕ) = 0 := congrArg Fin.val he
    exact one_ne_zero hh
  let u := e j₀
  let w := e j₁
  let p := pulseDrift e M
  have hu : ‖u‖ = 1 := e.orthonormal.1 j₀
  have hw : ‖w‖ = 1 := e.orthonormal.1 j₁
  have hwu : inner ℝ w u = 0 := e.orthonormal.2 hne
  have hp : inner ℝ u p = inner ℝ w p :=
    (pulseDrift_coordinate e M j₀).trans (pulseDrift_coordinate e M j₁).symm
  let C := 8 * ((2 + 2 * ‖p‖) ^ 2 + 1)
  have hC : 0 < C := by
    unfold C
    linarith only [sq_nonneg (2 + 2 * ‖p‖)]
  have hlarge : (2 + 2 * ‖p‖) ^ 2 ≤ C / 8 := by
    unfold C
    linarith
  let z := C • (u - w)
  let b := pulseVelocity a p (fun _ : E => u)
  let K := pulseSpeed lo hi a M p
  have hb : PilotVelocity (Set.Ioo lo hi) e b K 0 := by
    have hh := pulseVelocity_pilot hI ha hM hJ hm htime (PulseShape.constant e u hu.le)
    rw [mul_zero] at hh
    exact hh
  let s₀ : Law E → ℝ := momentPlateau a (‖z‖ ^ 2 - C / 4) (‖z‖ ^ 2 - C / 8)
  have hgap : ‖z‖ ^ 2 - C / 4 < ‖z‖ ^ 2 - C / 8 := by linarith only [hC]
  obtain ⟨G, B, hs, hB⟩ := momentPlateau_pilot (E := E) hI ha haI.2 hgap
  refine ⟨s₀, G, b, |‖z‖ ^ 2 - C / 8| + 1, B, K, 0, hs, hB, hb, ?_⟩
  intro N hN
  let Z : Fin N → E := fun _ => z
  let P : Fin N → E := fun _ => p
  let D : Fin N → E := fun _ => u
  have hg : ExcursionGeometry Z P D C :=
    orthogonal_excursion_geometry u w p hu hw hwu hp hC hlarge N
  have hf : ExcursionField (Set.Ioo lo hi) b K a Z P D := by
    apply pulseVelocity_on_balls (U := fun _ : E => u) (p := p)
    exact fun _ _ _ => rfl
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmom : (Law.empirical Z).moment = ‖z‖ ^ 2 := by
    unfold Z
    rw [Law.moment_empirical, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hdata : excursionDatum a C Z = s₀ := by
    unfold excursionDatum
    rw [hmom]
  rw [← hdata]
  exact hf.crossing hb.control hI ha haI hg

/-- Every entropy solution for the multidimensional construction has a
positive-measure mismatch on some positive time slice. -/
theorem multidimensional_L2_obstruction
    (e : OrthonormalBasis (Fin d) ℝ E) (hd : 2 ≤ d)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) :
    ∃ s₀ : Law E → ℝ, ∃ G : Law E → E → ℝ, ∃ b : ℝ → ℝ → E → E,
      ∃ R B K L : ℝ,
      PilotInitial (Set.Ioo lo hi) s₀ G R ∧ IntrinsicL2Bound G B ∧
      PilotVelocity (Set.Ioo lo hi) e b K L ∧
      ∀ (N : ℕ) [NeZero N], ∀ v : ℝ → (Fin N → E) → ℝ,
        KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v →
        ∃ T ∈ Set.Ioo (0 : ℝ) 2, 0 < configurationLebesgue N e
          {X | FrozenMismatch (Set.Ioo lo hi) s₀ b T X (v T X)} := by
  obtain ⟨s₀, G, b, R, B, K, L, hs, hG, hb, hc⟩ := multidimensional_L2_crossings e hd hI
  refine ⟨s₀, G, b, R, B, K, L, hs, hG, hb, ?_⟩
  intro N hN v hv
  exact (hc N).failure hb hI hv

end TwoDirections

end

end FE260


namespace FE260

noncomputable section

section BalancedParticles

/-- A partition into two nonempty groups whose sizes differ by at most
one. The weaker displayed inequalities suffice for the geometric bounds. -/
private theorem balanced_particle_split (N : ℕ) (hN : 2 ≤ N) :
    ∃ S : Finset (Fin N), 0 < (S.card : ℝ) ∧
      2 * (S.card : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ 3 * (S.card : ℝ) := by
  let j : Fin (N / 2) → Fin N := fun i =>
    ⟨i.val, lt_of_lt_of_le i.isLt (Nat.div_le_self N 2)⟩
  have hj : Function.Injective j := by
    intro i k h
    have hv : (j i).val = (j k).val := congrArg (fun x : Fin N => x.val) h
    exact Fin.ext hv
  let S := Finset.univ.image j
  have hcard : S.card = N / 2 := by
    unfold S
    rw [Finset.card_image_of_injective _ hj, Finset.card_univ, Fintype.card_fin]
  refine ⟨S, ?_, ?_, ?_⟩
  · exact Nat.cast_pos.mpr (by omega)
  · have hh : 2 * S.card ≤ N := by omega
    exact_mod_cast hh
  · have hh : N ≤ 3 * S.card := by omega
    exact_mod_cast hh

/-- Sum a particle observable that is constant on each of two groups. -/
private theorem sum_two_regions {N : ℕ} (S : Finset (Fin N))
    (f : Fin N → ℝ) (a b : ℝ)
    (ha : ∀ i ∈ S, f i = a) (hb : ∀ i, i ∉ S → f i = b) :
    (∑ i, f i) = (S.card : ℝ) * a + ((N : ℝ) - (S.card : ℝ)) * b := by
  have hfilter : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by
    ext i
    simp
  have hs : (∑ i : Fin N, if i ∈ S then a - b else 0) = (S.card : ℝ) * (a - b) := by
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul]
  calc
    _ = ∑ i : Fin N, ((if i ∈ S then a - b else 0) + b) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp [hi, ha i hi]
      · simp [hi, hb i hi]
    _ = _ := by
      rw [Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Rescale the two locations to impose both zero mean and unit second
moment. The two constraints hold for unequal group sizes as well. -/
private theorem balanced_amplitudes {m n : ℝ} (hm : 0 < m)
    (hmn : m ≤ n) (hnm : n ≤ 2 * m) :
    ∃ x y : ℝ, 1 ≤ x ∧ x ≤ 3 / 2 ∧ 1 / 2 ≤ y ∧ y ≤ 1 ∧
      m * x = n * y ∧ m * x ^ 2 + n * y ^ 2 = m + n := by
  let x := Real.sqrt (n / m)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx : x ^ 2 = n / m := Real.sq_sqrt (div_nonneg (hm.le.trans hmn) hm.le)
  have hl : 1 ≤ x ^ 2 := by
    rw [hx]
    exact (le_div_iff₀ hm).mpr (by simpa only [one_mul] using hmn)
  have hu : x ^ 2 ≤ 2 := by
    rw [hx]
    exact (div_le_iff₀ hm).mpr hnm
  have hx1 : 1 ≤ x := by
    by_contra h
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge h))
      (add_pos_of_pos_of_nonneg zero_lt_one hx0)
    nlinarith only [hl, hp]
  have hx2 : x ≤ 3 / 2 := by
    nlinarith only [hu, sq_nonneg (x - 3 / 2)]
  have hxp : 0 < x := zero_lt_one.trans_le hx1
  let y := 1 / x
  have hy1 : 1 / 2 ≤ y := (le_div_iff₀ hxp).mpr (by linarith only [hx2])
  have hy2 : y ≤ 1 := (div_le_iff₀ hxp).mpr (by linarith only [hx1])
  have hxy : x * y = 1 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hxp.ne'
  have hmx : m * x ^ 2 = n := by
    rw [hx, mul_comm, div_mul_cancel₀ _ hm.ne']
  have hbalance : m * x = n * y := by
    calc
      m * x = m * x * (x * y) := by rw [hxy, mul_one]
      _ = m * x ^ 2 * y := by ring
      _ = n * y := by rw [hmx]
  have hny : n * y ^ 2 = m := by
    calc
      n * y ^ 2 = n * y * y := by ring
      _ = m * x * y := by rw [hbalance]
      _ = m := by rw [mul_assoc, hxy, mul_one]
  exact ⟨x, y, hx1, hx2, hy1, hy2, hbalance, by rw [hmx, hny, add_comm]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two site conditions leave a spatial margin for transporting the
particles while the pulse is active. -/
def PulseSite (C : ℝ) (u z w : E) : Prop :=
  (‖z - C • u‖ ≤ C / 2 ∧ w = u) ∨ (3 * C / 2 ≤ ‖z - C • u‖ ∧ w = 0)

set_option maxHeartbeats 800000 in
/-- Two groups of particles replace the two coordinate directions. Their
common empirical second moment is independent of the number of particles. -/
theorem balanced_excursion_geometry [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (u p : E) (hu : ‖u‖ = 1)
    {C : ℝ} (hC : 0 < C) (hlarge : (2 + 2 * ‖p‖) ^ 2 ≤ C / 8) :
    ∃ Z D : Fin N → E, ExcursionGeometry Z (fun _ => p) D C ∧
      (Law.empirical Z).moment = C ^ 2 ∧ ∀ i, PulseSite C u (Z i) (D i) := by
  obtain ⟨S, hm, htwo, hthree⟩ := balanced_particle_split N hN
  let m := (S.card : ℝ)
  let n := (N : ℝ) - m
  change 0 < m at hm
  change 2 * m ≤ (N : ℝ) at htwo
  change (N : ℝ) ≤ 3 * m at hthree
  have hmn : m ≤ n := by unfold n; linarith only [htwo]
  have hnm : n ≤ 2 * m := by unfold n; linarith only [hthree]
  have htotal : m + n = (N : ℝ) := by unfold n; ring
  obtain ⟨x, y, hx1, hx2, hy1, hy2, hbal, henergy⟩ :=
    balanced_amplitudes hm hmn hnm
  let Z : Fin N → E := fun i => if i ∈ S then (C * x) • u else (-(C * y)) • u
  let D : Fin N → E := fun i => if i ∈ S then u else 0
  have hpos (i : Fin N) (hi : i ∈ S) : Z i = (C * x) • u ∧ D i = u := by
    simp [Z, D, hi]
  have hneg (i : Fin N) (hi : i ∉ S) : Z i = (-(C * y)) • u ∧ D i = 0 := by
    simp [Z, D, hi]
  have hxC : C ≤ C * x := le_mul_of_one_le_right hC.le hx1
  have hyC : 0 ≤ C * y := mul_nonneg hC.le (by linarith only [hy1])
  have hnorm₁ : ‖(C * x) • u‖ = C * x := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hC.le.trans hxC), hu, mul_one]
  have hnorm₂ : ‖(-(C * y)) • u‖ = C * y := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hyC, hu, mul_one]
  have hsum (f : Fin N → ℝ) (a b : ℝ) (ha : ∀ i ∈ S, f i = a)
      (hb : ∀ i, i ∉ S → f i = b) : (∑ i, f i) = m * a + n * b :=
    sum_two_regions S f a b ha hb
  have hinner (c : ℝ) (w : E) : inner ℝ (c • u) w = c * inner ℝ u w := by
    rw [real_inner_comm, inner_smul_right, real_inner_comm]
  have hradius (i : Fin N) : ‖Z i‖ ≤ 2 * C := by
    by_cases hi : i ∈ S
    · rw [(hpos i hi).1, hnorm₁]
      linarith only [mul_le_mul_of_nonneg_left hx2 hC.le, hC]
    · rw [(hneg i hi).1, hnorm₂]
      linarith only [mul_le_mul_of_nonneg_left hy2 hC.le, hC]
  have hoffset (i : Fin N) : ‖D i‖ ≤ 1 := by
    by_cases hi : i ∈ S
    · simp [D, hi, hu]
    · simp [D, hi]
  have htrans : radialPair Z (fun _ => p) = 0 := by
    calc
      radialPair Z (fun _ => p) = m * (C * x * inner ℝ u p) +
          n * (-(C * y) * inner ℝ u p) := by
        unfold radialPair
        apply hsum
        · intro i hi
          rw [(hpos i hi).1, hinner]
        · intro i hi
          rw [(hneg i hi).1, hinner]
      _ = (m * x - n * y) * (C * inner ℝ u p) := by ring
      _ = 0 := by rw [hbal, sub_self, zero_mul]
  have hout : (N : ℝ) * C / 4 ≤ radialPair Z D := by
    have he : radialPair Z D = m * (C * x) + n * 0 := by
      unfold radialPair
      apply hsum
      · intro i hi
        rw [(hpos i hi).1, (hpos i hi).2, hinner, real_inner_self_eq_norm_sq,
          hu, one_pow, mul_one]
      · intro i hi
        simp [(hneg i hi).2]
    rw [he]
    have hh := mul_le_mul_of_nonneg_left hxC hm.le
    linarith only [hh, mul_le_mul_of_nonneg_right hthree hC.le, mul_nonneg hm.le hC.le]
  have hmom : (Law.empirical Z).moment = C ^ 2 := by
    have he : (∑ i, ‖Z i‖ ^ 2) = m * (C * x) ^ 2 + n * (C * y) ^ 2 := by
      apply hsum
      · intro i hi
        rw [(hpos i hi).1, hnorm₁]
      · intro i hi
        rw [(hneg i hi).1, hnorm₂]
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [Law.moment_empirical, he]
    calc
      _ = (N : ℝ)⁻¹ * ((m * x ^ 2 + n * y ^ 2) * C ^ 2) := by ring
      _ = C ^ 2 := by rw [henergy, htotal, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  refine ⟨Z, D, ⟨hC, hradius, hoffset, fun _ => hlarge, htrans, hout⟩, hmom, ?_⟩
  intro i
  by_cases hi : i ∈ S
  · refine Or.inl ⟨?_, (hpos i hi).2⟩
    rw [(hpos i hi).1, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hxC), hu, mul_one]
    linarith only [mul_le_mul_of_nonneg_left hx2 hC.le]
  · refine Or.inr ⟨?_, (hneg i hi).2⟩
    have hsign : -(C * y) - C ≤ 0 := by linarith only [hyC, hC]
    rw [(hneg i hi).1, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos hsign, hu, mul_one]
    linarith only [mul_le_mul_of_nonneg_left hy1 hC.le]

end BalancedParticles

section ScalarModulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One coordinate determines the entire vector in dimension one. -/
theorem one_axis_representation (e : OrthonormalBasis (Fin 1) ℝ E)
    (j : Fin 1) (x : E) : x = inner ℝ (e j) x • e j := by
  have hx : e.repr x j • e j = x := by
    have he := e.sum_repr x
    rw [Finset.sum_eq_single j] at he
    · exact he
    · intro i _ hi
      exact (hi (Subsingleton.elim i j)).elim
    · intro h
      exact (h (Finset.mem_univ j)).elim
  have hh := congrArg (fun w => inner ℝ (e j) w) hx
  change inner ℝ (e j) (e.repr x j • e j) = inner ℝ (e j) x at hh
  rw [inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j,
    one_pow, mul_one] at hh
  rw [← hh]
  exact hx.symm

/-- A spatial cutoff with flat inner and outer regions. -/
def scalarPulseShape (C : ℝ) (u : E) (y : E) : E :=
  fallingSwitch (C ^ 2) ((5 * C / 4) ^ 2) (‖y - C • u‖ ^ 2) • u

private theorem scalarPulse_gap {C : ℝ} (hC : 0 < C) :
    C ^ 2 < (5 * C / 4) ^ 2 := by
  nlinarith only [pow_pos hC 2]

/-- In scalar space this radial cutoff is diagonal. Its support and
regularity give uniform first and second spatial derivative bounds. -/
theorem scalarPulseShape_pilot [ProperSpace E]
    (e : OrthonormalBasis (Fin 1) ℝ E) {u : E} (hu : ‖u‖ = 1)
    {C : ℝ} (hC : 0 < C) :
    ∃ L B : ℝ, PulseShape e (scalarPulseShape C u) L B := by
  have hgap := scalarPulse_gap hC
  refine PulseShape.of_supported (U := scalarPulseShape C u) e
    (R := 3 * C) (by linarith only [hC]) ?_ ?_ ?_ ?_
  · have hs : ContDiff ℝ 3 (fun y : E => ‖y - C • u‖ ^ 2) := by
      simp only [← real_inner_self_eq_norm_sq]
      let A : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
      change ContDiff ℝ 3 (fun y : E => A (y - C • u) (y - C • u))
      fun_prop
    have hf := (fallingSwitch_smooth hgap).comp hs
    exact hf.smul (show ContDiff ℝ 3 (fun _ : E => u) from contDiff_const)
  · intro y
    have hh := fallingSwitch_mem hgap (‖y - C • u‖ ^ 2)
    rw [scalarPulseShape, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.1, hu, mul_one]
    exact hh.2
  · intro y hy
    have hc : ‖C • u‖ = C := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hC, hu, mul_one]
    have ht := norm_add_le (y - C • u) (C • u)
    rw [sub_add_cancel, hc] at ht
    have hb : 5 * C / 4 ≤ ‖y - C • u‖ := by linarith only [ht, hy, hC]
    have hs := pow_le_pow_left₀ (by linarith only [hC] : 0 ≤ 5 * C / 4) hb 2
    rw [scalarPulseShape, fallingSwitch_right hs, zero_smul]
  · intro j y z hyz
    have he : y = z := by
      calc
        y = inner ℝ (e j) y • e j := one_axis_representation e j y
        _ = inner ℝ (e j) z • e j := by rw [hyz]
        _ = z := (one_axis_representation e j z).symm
    rw [he]

/-- The cutoff remains exactly constant on the whole reachable ball of
any site in the balanced construction. -/
theorem scalarPulseShape_on_site {C K : ℝ} {u z w y : E}
    (hC : 0 < C) (hsep : 4 * K + 1 ≤ C / 8)
    (hs : PulseSite C u z w) (hy : ‖y - z‖ ≤ 4 * K + 1) :
    scalarPulseShape C u y = w := by
  rcases hs with ⟨hz, hw⟩ | ⟨hz, hw⟩
  · have ht := dist_triangle y z (C • u)
    simp only [dist_eq_norm] at ht
    have hb : ‖y - C • u‖ ≤ C := by linarith only [ht, hy, hz, hsep, hC]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [scalarPulseShape, fallingSwitch_left (scalarPulse_gap hC) hsq, one_smul, hw]
  · have ht := dist_triangle z y (C • u)
    rw [dist_comm z y] at ht
    simp only [dist_eq_norm] at ht
    have hb : 5 * C / 4 ≤ ‖y - C • u‖ := by linarith only [ht, hy, hz, hsep, hC]
    have hsq := pow_le_pow_left₀ (by linarith only [hC] : 0 ≤ 5 * C / 4) hb 2
    rw [scalarPulseShape, fallingSwitch_right hsq, zero_smul, hw]

end ScalarModulation

section ScalarMultipleParticles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [ProperSpace E] {d : ℕ} {lo hi : ℝ}

/-- In one spatial dimension the velocity distinguishes two particle
regions. The crossing holds for the same primitives at all sizes N ≥ 2. -/
theorem scalar_multiple_particles_L2_crossings
    (e : OrthonormalBasis (Fin 1) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi) :
    ∃ s₀ : Law E → ℝ, ∃ G : Law E → E → ℝ, ∃ b : ℝ → ℝ → E → E,
      ∃ R B K L : ℝ,
      PilotInitial (Set.Ioo lo hi) s₀ G R ∧ IntrinsicL2Bound G B ∧
      PilotVelocity (Set.Ioo lo hi) e b K L ∧
      ∀ (N : ℕ) [NeZero N], 2 ≤ N → HasExtremeCrossing N (Set.Ioo lo hi) s₀ b := by
  obtain ⟨M, J, hM, hJ, hm, htime⟩ := excursionPulse_velocity_bounds
  let a := hi / 2
  have ha : 0 < a := half_pos hI.2
  have haI : a ∈ Set.Ioo lo hi := ⟨hI.1.trans ha, half_lt_self hI.2⟩
  let u := e 0
  have hu : ‖u‖ = 1 := e.orthonormal.1 0
  let p := pulseDrift e M
  let K := pulseSpeed lo hi a M p
  have hK : 0 ≤ K := by
    unfold K pulseSpeed
    exact mul_nonneg (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) ha.le)
      (add_nonneg (norm_nonneg _) hM)
  let C := 8 * ((2 + 2 * ‖p‖) ^ 2 + (4 * K + 1) + 1)
  have hC : 0 < C := by
    unfold C
    linarith only [sq_nonneg (2 + 2 * ‖p‖), hK]
  have hlarge : (2 + 2 * ‖p‖) ^ 2 ≤ C / 8 := by
    unfold C
    linarith only [hK]
  have hsep : 4 * K + 1 ≤ C / 8 := by
    unfold C
    linarith only [sq_nonneg (2 + 2 * ‖p‖)]
  obtain ⟨L, A, hU⟩ := scalarPulseShape_pilot e hu hC
  let b := pulseVelocity a p (scalarPulseShape C u)
  let Lb := ((|lo| + |hi|) / a) * M * L
  have hb : PilotVelocity (Set.Ioo lo hi) e b K Lb :=
    pulseVelocity_pilot hI ha hM hJ hm htime hU
  let s₀ : Law E → ℝ := momentPlateau a (C ^ 2 - C / 4) (C ^ 2 - C / 8)
  have hgap : C ^ 2 - C / 4 < C ^ 2 - C / 8 := by linarith only [hC]
  obtain ⟨G, B, hs, hB⟩ := momentPlateau_pilot (E := E) hI ha haI.2 hgap
  refine ⟨s₀, G, b, |C ^ 2 - C / 8| + 1, B, K, Lb, hs, hB, hb, ?_⟩
  intro N hN hsize
  obtain ⟨Z, D, hg, hmom, hsites⟩ := balanced_excursion_geometry hsize u p hu hC hlarge
  have hf : ExcursionField (Set.Ioo lo hi) b K a Z (fun _ => p) D := by
    apply pulseVelocity_on_balls (U := scalarPulseShape C u) (p := p)
    intro i y hy
    exact scalarPulseShape_on_site hC hsep (hsites i) hy
  have hdata : excursionDatum a C Z = s₀ := by
    unfold excursionDatum
    rw [hmom]
  rw [← hdata]
  exact hf.crossing hb.control hI ha haI hg

/-- Every entropy solution in the scalar multiple-particle construction
has a positive-measure mismatch on a positive time slice. -/
theorem scalar_multiple_particles_L2_obstruction
    (e : OrthonormalBasis (Fin 1) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi) :
    ∃ s₀ : Law E → ℝ, ∃ G : Law E → E → ℝ, ∃ b : ℝ → ℝ → E → E,
      ∃ R B K L : ℝ,
      PilotInitial (Set.Ioo lo hi) s₀ G R ∧ IntrinsicL2Bound G B ∧
      PilotVelocity (Set.Ioo lo hi) e b K L ∧
      ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ v : ℝ → (Fin N → E) → ℝ,
        KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v →
        ∃ T ∈ Set.Ioo (0 : ℝ) 2, 0 < configurationLebesgue N e
          {X | FrozenMismatch (Set.Ioo lo hi) s₀ b T X (v T X)} := by
  obtain ⟨s₀, G, b, R, B, K, L, hs, hG, hb, hc⟩ := scalar_multiple_particles_L2_crossings e hI
  refine ⟨s₀, G, b, R, B, K, L, hs, hG, hb, ?_⟩
  intro N hN hsize v hv
  exact (hc N hsize).failure hb hI hv

/-- The conditional obstruction in every configuration dimension greater
than one. At fixed dimension and interval all primitives are chosen before
the empirical size. Entropy-solution existence remains a separate question. -/
theorem higher_dimension_L2_obstruction [NeZero d]
    (e : OrthonormalBasis (Fin d) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi) :
    ∃ s₀ : Law E → ℝ, ∃ G : Law E → E → ℝ, ∃ b : ℝ → ℝ → E → E,
      ∃ R B K L : ℝ,
      PilotInitial (Set.Ioo lo hi) s₀ G R ∧ IntrinsicL2Bound G B ∧
      PilotVelocity (Set.Ioo lo hi) e b K L ∧
      ∀ (N : ℕ) [NeZero N], 1 < d * N → ∀ v : ℝ → (Fin N → E) → ℝ,
        KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v →
        ∃ T ∈ Set.Ioo (0 : ℝ) 2, 0 < configurationLebesgue N e
          {X | FrozenMismatch (Set.Ioo lo hi) s₀ b T X (v T X)} := by
  by_cases hd : 2 ≤ d
  · obtain ⟨s₀, G, b, R, B, K, L, hs, hG, hb, hobs⟩ :=
      multidimensional_L2_obstruction e hd hI
    refine ⟨s₀, G, b, R, B, K, L, hs, hG, hb, ?_⟩
    intro N hN _
    exact hobs N
  · have hd0 : d ≠ 0 := NeZero.ne d
    have hd1 : d = 1 := by omega
    subst d
    obtain ⟨s₀, G, b, R, B, K, L, hs, hG, hb, hobs⟩ :=
      scalar_multiple_particles_L2_obstruction e hI
    refine ⟨s₀, G, b, R, B, K, L, hs, hG, hb, ?_⟩
    intro N hN hsize
    rw [one_mul] at hsize
    exact hobs N hsize

end ScalarMultipleParticles

end

end FE260



namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

section TraceApproximation

private def traceRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem traceRadius_pos (n : ℕ) : 0 < traceRadius n :=
  div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)

private theorem eventually_traceRadius_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, traceRadius n < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  filter_upwards [eventually_ge_atTop k] with n hn
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hh := mul_lt_mul_of_pos_left (hk.trans_le hkn) hε
  rw [mul_inv_cancel₀ hε.ne'] at hh
  apply (div_lt_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)).mpr
  linarith only [hh, hε]

/-- A nonnegative sequence whose integrals tend to zero has an arbitrarily
small term on every tail almost everywhere. Measurable representatives
are used in the countable intersection defining the exceptional set. -/
private theorem ae_small_on_tail {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : ℕ → X → ℝ)
    (hf : ∀ n, Integrable (f n) μ) (h0 : ∀ n x, 0 ≤ f n x)
    (ht : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0))
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ n : ℕ, m ≤ n ∧ f n x < ε := by
  let g : ℕ → X → ℝ := fun n => (hf n).aestronglyMeasurable.mk (f n)
  have hmeas (n : ℕ) : Measurable (g n) :=
    (hf n).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq (n : ℕ) : ∀ᵐ x ∂μ, f n x = g n x :=
    (hf n).aestronglyMeasurable.ae_eq_mk
  let A : Set X := ⋂ k : ℕ, {x | ε ≤ g (m + k) x}
  have hA : MeasurableSet A := MeasurableSet.iInter fun k =>
    measurableSet_le measurable_const (hmeas (m + k))
  let u : X → ℝ := A.indicator (fun _ => ε)
  have hum : Measurable u :=
    (measurable_const : Measurable (fun _ : X => ε)).indicator hA
  have hu (x : X) : 0 ≤ u x := by
    by_cases hx : x ∈ A
    · simpa only [u, Set.indicator_of_mem hx] using hε.le
    · simp [u, hx]
  have hdom (k : ℕ) : ∀ᵐ x ∂μ, u x ≤ f (m + k) x := by
    refine (heq (m + k)).mono fun x hx => ?_
    by_cases hxA : x ∈ A
    · have hh : ε ≤ g (m + k) x := Set.mem_iInter.mp hxA k
      rw [hx]
      simpa only [u, Set.indicator_of_mem hxA] using hh
    · simpa only [u, Set.indicator_of_notMem hxA] using h0 (m + k) x
  have hi : Integrable u μ := by
    refine (hf (m + 0)).mono' hum.aestronglyMeasurable ?_
    refine (hdom 0).mono fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hu x)]
    exact hx
  have hnonpos : (∫ x, u x ∂μ) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact integral_mono_ae hi (hf (m + k)) (hdom k)
  have hzero : (∫ x, u x ∂μ) = 0 :=
    le_antisymm hnonpos (integral_nonneg hu)
  have hvan : ∀ᵐ x ∂μ, u x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hu) hi).mp hzero
  have hall : ∀ᵐ x ∂μ, ∀ n, f n x = g n x := ae_all_iff.mpr heq
  refine (hvan.and hall).mono fun x hx => ?_
  by_contra h
  have hxA : x ∈ A := by
    refine Set.mem_iInter.mpr fun k => ?_
    change ε ≤ g (m + k) x
    rw [← hx.2 (m + k)]
    exact le_of_not_gt fun hlt => h ⟨m + k, Nat.le_add_right m k, hlt⟩
  have he : u x = ε := Set.indicator_of_mem hxA (fun _ : X => ε)
  exact hε.ne' (he.symm.trans hx.1)

/-- From any sequence of nonnegative times approaching T one can
extract a convergent sequence of values at almost every spatial point.
The extraction can depend on the point. -/
theorem TimeContinuousLocalL1.pointwise_nonnegative_subsequence
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {v : ℝ → X → ℝ} (hv : TimeContinuousLocalL1 μ v)
    {T : ℝ} (hT : 0 ≤ T) {τ : ℕ → ℝ}
    (hge : ∀ n, 0 ≤ τ n) (hτ : Tendsto τ atTop (𝓝 T)) :
    ∀ᵐ x ∂μ, ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
      Tendsto (fun n => v (τ (σ n)) x) atTop (𝓝 (v T x)) := by
  have ht : Tendsto τ atTop (𝓝[Set.Ici (0 : ℝ)] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hτ, ?_⟩
    exact Eventually.of_forall hge
  let f : ℕ → X → ℝ := fun n x => |v (τ n) x - v T x|
  have hball (k : ℕ) : ∀ᵐ x ∂μ, x ∈ closedBall (0 : X) (k : ℝ) →
      ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ f n x < traceRadius m := by
    let ν := μ.restrict (closedBall (0 : X) (k : ℝ))
    have hi (n : ℕ) : Integrable (f n) ν := by
      have h₁ : Integrable (v (τ n)) ν := hv.integrable _ (hge n) k
      have h₂ : Integrable (v T) ν := hv.integrable T hT k
      simpa only [f, Pi.sub_apply, Real.norm_eq_abs] using (h₁.sub h₂).norm
    have hlim : Tendsto (fun n => ∫ x, f n x ∂ν) atTop (𝓝 0) :=
      (hv.converges T hT k).comp ht
    have hloc : ∀ᵐ x ∂ν, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ f n x < traceRadius m :=
      ae_all_iff.mpr fun m => ae_small_on_tail f hi (fun _ _ => abs_nonneg _)
        hlim m (traceRadius_pos m)
    exact (ae_restrict_iff' isClosed_closedBall.measurableSet).mp hloc
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, x ∈ closedBall (0 : X) (k : ℝ) →
      ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ f n x < traceRadius m := ae_all_iff.mpr hball
  refine hall.mono fun x hx => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (dist x (0 : X))
  have h := hx k (mem_closedBall.mpr hk.le)
  let σ : ℕ → ℕ := fun m => (h m).choose
  refine ⟨σ, ?_, ?_⟩
  · refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hn.trans (h n).choose_spec.1
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_traceRadius_lt hε] with n hn
    rw [Real.dist_eq]
    exact (h n).choose_spec.2.trans hn

/-- From any sequence of times approaching T from the right one can
extract a convergent sequence of values at almost every spatial point.
The extraction can depend on the point. -/
theorem TimeContinuousLocalL1.pointwise_right_subsequence
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {v : ℝ → X → ℝ} (hv : TimeContinuousLocalL1 μ v)
    {T : ℝ} (hT : 0 ≤ T) {τ : ℕ → ℝ}
    (hge : ∀ n, T ≤ τ n) (hτ : Tendsto τ atTop (𝓝 T)) :
    ∀ᵐ x ∂μ, ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
      Tendsto (fun n => v (τ (σ n)) x) atTop (𝓝 (v T x)) := by
  exact hv.pointwise_nonnegative_subsequence hT (fun n => hT.trans (hge n)) hτ

private theorem exists_right_trace_sequence {T : ℝ} (P : ℝ → Prop)
    (h : ∀ δ : ℝ, 0 < δ → ∃ t ∈ Set.Ioo T (T + δ), P t) :
    ∃ τ : ℕ → ℝ, (∀ n, T ≤ τ n) ∧ Tendsto τ atTop (𝓝 T) ∧ ∀ n, P (τ n) := by
  have hseq (n : ℕ) := h (traceRadius n) (traceRadius_pos n)
  let τ : ℕ → ℝ := fun n => (hseq n).choose
  have hm (n : ℕ) : τ n ∈ Set.Ioo T (T + traceRadius n) := (hseq n).choose_spec.1
  refine ⟨τ, fun n => (hm n).1.le, ?_, fun n => (hseq n).choose_spec.2⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_traceRadius_lt hε] with n hn
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hm n).1)]
  linarith only [hn, (hm n).2]

end TraceApproximation

section FrozenTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ} {e : OrthonormalBasis (Fin d) ℝ E}
  {lo hi K L T r : ℝ} {b : ℝ → ℝ → E → E} {X : Fin N → E}

/-- Joint stability when both the terminal time and frozen level vary.
Restricting the longer path to the shorter interval creates a terminal
error bounded by the speed times the change of horizon. -/
private theorem frozen_initial_right_convergence
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {τ q : ℕ → ℝ} {Y : ℕ → ℝ → Fin N → E} {Z : ℝ → Fin N → E}
    (hT : 0 ≤ T) (hr : r ∈ Set.Ioo lo hi) (hZ : IsFrozenTrajectory b T X r Z)
    (hge : ∀ n, T ≤ τ n) (hτ : Tendsto τ atTop (𝓝 T))
    (hfeas : ∀ n, q n ∈ Set.Ioo lo hi) (hq : Tendsto q atTop (𝓝 r))
    (hY : ∀ n, IsFrozenTrajectory b (τ n) X (q n) (Y n)) :
    Tendsto (fun n => Y n 0) atTop (𝓝 (Z 0)) := by
  have hY' (n : ℕ) : IsFrozenTrajectory b T (Y n T) (q n) (Y n) := by
    have hs : Set.Icc (0 : ℝ) T ⊆ Set.Icc 0 (τ n) :=
      fun _ h => ⟨h.1, h.2.trans (hge n)⟩
    refine ⟨rfl, fun u hu i => ?_⟩
    exact ((hY n).2 u (hs hu) i).mono hs
  have htend : Tendsto (fun n => K * (τ n - T)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => K * (τ n - T)) atTop (𝓝 (K * (T - T))) :=
      (hτ.sub tendsto_const_nhds).const_mul K
    simpa only [sub_self, mul_zero] using hh
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := Real.exp ((2 * L + 1) * T)
  have hA : 0 < A := Real.exp_pos _
  have hAp : 0 < 2 * A + 1 := by linarith only [hA]
  let δ := ε / (2 * A + 1)
  have hδ : 0 < δ := div_pos hε hAp
  have hscale : A * (δ ^ 2 + δ ^ 2) < ε ^ 2 := by
    have hlt : 2 * A < (2 * A + 1) ^ 2 := by
      nlinarith only [hA, sq_nonneg A]
    have he : (2 * A + 1) * δ = ε := by
      rw [mul_comm]
      exact div_mul_cancel₀ ε hAp.ne'
    calc
      _ = (2 * A) * δ ^ 2 := by ring
      _ < (2 * A + 1) ^ 2 * δ ^ 2 := mul_lt_mul_of_pos_right hlt (pow_pos hδ 2)
      _ = ε ^ 2 := by rw [← mul_pow, he]
  have hc : ContinuousOn (fun u => Z u i) (Set.Icc 0 T) :=
    fun u hu => (hZ.2 u hu i).continuousWithinAt
  have hnear := hq.eventually (hb.uniform_levels_on_path hc hr hδ)
  have hshort : ∀ᶠ n in atTop, K * (τ n - T) < δ :=
    htend.eventually (Iio_mem_nhds hδ)
  filter_upwards [hnear, hshort] with n hn hsmall
  have hbound : ‖Y n T i - X i‖ ≤ δ :=
    ((hY n).travel_bound hb.control (hfeas n) i T ⟨hT, hge n⟩).trans hsmall.le
  have hh := (hY' n).stability hZ hb.control (hfeas n) i
    (ε := δ) (fun u hu => (hn u hu).le) 0 ⟨le_rfl, hT⟩
  have hu : ‖Y n 0 i - Z 0 i‖ ^ 2 + δ ^ 2 ≤
      A * (‖Y n T i - X i‖ ^ 2 + δ ^ 2) := by
    simpa only [mul_zero, Real.exp_zero, one_mul, A] using hh
  have hd : ‖Y n 0 i - Z 0 i‖ ^ 2 ≤ A * (δ ^ 2 + δ ^ 2) :=
    (le_add_of_nonneg_right (sq_nonneg δ)).trans (hu.trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hbound 2) le_rfl) hA.le))
  change dist (Y n 0 i) (Z 0 i) < ε
  rw [dist_eq_norm]
  exact lt_of_not_ge fun hle => (not_le_of_gt (hd.trans_lt hscale))
    (pow_le_pow_left₀ hε.le hle 2)

variable [MeasurableSpace E] [BorelSpace E] [NeZero N]
  {s₀ : Law E → ℝ} {G : Law E → E → ℝ} {R : ℝ}

/-- The frozen fixed-point condition with a realized trajectory. The
range hypothesis on the datum implies feasibility of any such level. -/
def FrozenFixed (s₀ : Law E → ℝ) (b : ℝ → ℝ → E → E) (T : ℝ)
    (X : Fin N → E) (r : ℝ) : Prop :=
  ∃ Y : ℝ → Fin N → E, IsFrozenTrajectory b T X r Y ∧
    r = s₀ (Law.empirical (Y 0))

/-- Closedness under right limits of terminal times. Compactness of the
reachable initial configurations also prevents a limiting level from
escaping through an endpoint of the open state interval. -/
theorem frozenFixed_right_limit [ProperSpace E]
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hT : 0 ≤ T) {τ q : ℕ → ℝ} (hge : ∀ n, T ≤ τ n)
    (hτ : Tendsto τ atTop (𝓝 T)) (hq : Tendsto q atTop (𝓝 r))
    (hsel : ∀ n, FrozenFixed s₀ b (τ n) X (q n)) :
    FrozenFixed s₀ b T X r := by
  unfold FrozenFixed at hsel ⊢
  let u : (Fin N → E) → ℝ := fun W => s₀ (Law.empirical W)
  have hu : Continuous u := (hs.empirical N).1.continuous
  let Y : ℕ → ℝ → Fin N → E := fun n => (hsel n).choose
  have hY (n : ℕ) : IsFrozenTrajectory b (τ n) X (q n) (Y n) :=
    (hsel n).choose_spec.1
  have he (n : ℕ) : q n = u (Y n 0) := (hsel n).choose_spec.2
  have hlevels (n : ℕ) : q n ∈ Set.Ioo lo hi := by
    rw [he n]
    exact hs.range _
  have hcompact : IsCompact (u '' closedBall X (K * (T + 1))) :=
    (isCompact_closedBall _ _).image hu
  have hmem : r ∈ u '' closedBall X (K * (T + 1)) := by
    apply hcompact.isClosed.mem_of_tendsto hq
    have htop : T < T + 1 := by linarith
    filter_upwards [hτ.eventually (Iio_mem_nhds htop)] with n hn
    refine ⟨Y n 0, mem_closedBall.mpr ?_, (he n).symm⟩
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hb.control.speed_nonneg
      (add_nonneg hT zero_le_one))).mpr
    intro i
    have htravel := (hY n).travel_bound hb.control (hlevels n) i 0
      ⟨le_rfl, hT.trans (hge n)⟩
    rw [sub_zero] at htravel
    exact htravel.trans (mul_le_mul_of_nonneg_left (le_of_lt hn) hb.control.speed_nonneg)
  obtain ⟨W, _, hW⟩ := hmem
  have hr : r ∈ Set.Ioo lo hi := by
    rw [← hW]
    exact hs.range _
  obtain ⟨Z, hZ⟩ := hb.exists_frozen_trajectory hr hT X
  have hlim := frozen_initial_right_convergence hb hT hr hZ hge hτ hlevels hq hY
  have hq' : Tendsto q atTop (𝓝 (u (Z 0))) := by
    refine ((hu.tendsto (Z 0)).comp hlim).congr' ?_
    exact Eventually.of_forall fun n => (he n).symm
  exact ⟨Z, hZ, tendsto_nhds_unique hq hq'⟩

variable [ProperSpace E] [SecondCountableTopology E]
    {μ : Measure (Fin N → E)} {v : ℝ → (Fin N → E) → ℝ}

/-- Selection on a set of times accumulating immediately to the right
of T implies selection on the time-continuous representative at T. -/
theorem frozenFixed_of_right_dense
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hv : TimeContinuousLocalL1 μ v) (hT : 0 ≤ T)
    (hright : ∀ δ : ℝ, 0 < δ → ∃ t ∈ Set.Ioo T (T + δ),
      ∀ᵐ X ∂μ, FrozenFixed s₀ b t X (v t X)) :
    ∀ᵐ X ∂μ, FrozenFixed s₀ b T X (v T X) := by
  obtain ⟨τ, hge, hτ, hsel⟩ := exists_right_trace_sequence (T := T)
    (fun t => ∀ᵐ X ∂μ, FrozenFixed s₀ b t X (v t X)) hright
  have hsub := hv.pointwise_right_subsequence hT hge hτ
  have hall : ∀ᵐ X ∂μ, ∀ n, FrozenFixed s₀ b (τ n) X (v (τ n) X) :=
    ae_all_iff.mpr hsel
  refine (hsub.and hall).mono fun X hx => ?_
  obtain ⟨σ, hσ, hq⟩ := hx.1
  exact frozenFixed_right_limit hs hb hT (τ := τ ∘ σ)
    (q := fun n => v (τ (σ n)) X) (fun n => hge (σ n))
    (hτ.comp hσ) hq (fun n => hx.2 (σ n))

private theorem positiveTime_right_interval {δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) :
    positiveTime (Set.Ioo T (T + δ)) ≠ 0 := by
  have hsub : Set.Ioo T (T + δ) ⊆ Set.Ioi (0 : ℝ) := fun _ h => hT.trans_lt h.1
  rw [positiveTime, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left hsub, Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.mpr (by linarith only [hδ])).ne'

/-- Upgrade spacetime selection to the required conclusion for every
terminal time, including feasibility and independence of the path chosen.
This argument imposes no bound on the intrinsic derivative. -/
theorem frozenFixed_of_ae_time
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hv : TimeContinuousLocalL1 μ v)
    (hsel : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, FrozenFixed s₀ b t X (v t X))
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ X ∂μ, v T X ∈ Set.Ioo lo hi ∧
      (∃ Y, IsFrozenTrajectory b T X (v T X) Y) ∧
      ∀ Y, IsFrozenTrajectory b T X (v T X) Y →
        v T X = s₀ (Law.empirical (Y 0)) := by
  have hh : ∀ᵐ X ∂μ, FrozenFixed s₀ b T X (v T X) := by
    apply frozenFixed_of_right_dense hs hb hv hT
    intro δ hδ
    exact exists_mem_of_ae_property (positiveTime_right_interval hT hδ) hsel
  refine hh.mono fun X hx => ?_
  obtain ⟨Y, hY, he⟩ := hx
  have hr : v T X ∈ Set.Ioo lo hi := by
    rw [he]
    exact hs.range _
  refine ⟨hr, ⟨Y, hY⟩, fun Z hZ => ?_⟩
  have h0 : Z 0 = Y 0 := hZ.unique_on hY hb.control hr ⟨le_rfl, hT⟩
  rw [h0]
  exact he

/-- A positive-measure mismatch prevents almost-everywhere selection
throughout a right neighborhood of T. At almost every time in this
neighborhood the mismatch involves feasible entropy values and actual
solutions of the terminal ODE. -/
theorem KruzhkovSolution.mismatch_interval
    (hv : KruzhkovSolution μ (Set.Ioo lo hi) e s₀ b v)
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {H : ℝ} (ht : T ∈ Set.Ioo (0 : ℝ) H)
    (hm : 0 < μ {X | FrozenMismatch (Set.Ioo lo hi) s₀ b T X (v T X)}) :
    ∃ U : ℝ, T < U ∧ U ≤ H ∧
      (∀ t ∈ Set.Ioo T U, ¬(∀ᵐ X ∂μ, FrozenFixed s₀ b t X (v t X))) ∧
      ∀ᵐ t ∂positiveTime, t ∈ Set.Ioo T U →
        0 < μ {X | FrozenMismatch (Set.Ioo lo hi) s₀ b t X (v t X)} := by
  have hbad : ¬(∀ᵐ X ∂μ, FrozenFixed s₀ b T X (v T X)) := by
    intro hgood
    apply hm.ne'
    refine measure_mono_null ?_ (ae_iff.mp hgood)
    intro X hx
    change FrozenMismatch (Set.Ioo lo hi) s₀ b T X (v T X) at hx
    change ¬FrozenFixed s₀ b T X (v T X)
    rintro ⟨Y, hY, he⟩
    exact hx.2.2 Y hY he
  have hn : ¬(∀ δ : ℝ, 0 < δ → ∃ t ∈ Set.Ioo T (T + δ),
      ∀ᵐ X ∂μ, FrozenFixed s₀ b t X (v t X)) :=
    fun h => hbad (frozenFixed_of_right_dense hs hb hv.time ht.1.le h)
  obtain ⟨δ, hd⟩ := not_forall.mp hn
  have hδ : 0 < δ := by
    by_contra h
    exact hd fun h' => (h h').elim
  let η := min δ (H - T)
  have hη : 0 < η := lt_min hδ (sub_pos.mpr ht.2)
  have hηδ : η ≤ δ := min_le_left _ _
  have hηH : η ≤ H - T := min_le_right _ _
  have hnone (t : ℝ) (ht' : t ∈ Set.Ioo T (T + η)) :
      ¬(∀ᵐ X ∂μ, FrozenFixed s₀ b t X (v t X)) := by
    intro hgood
    exact hd fun _ => ⟨t, ⟨ht'.1, by linarith only [ht'.2, hηδ]⟩, hgood⟩
  refine ⟨T + η, by linarith only [hη], by linarith only [hηH], hnone, ?_⟩
  refine hv.values.mono fun t hvI ht' => ?_
  by_contra h
  have hz : μ {X | FrozenMismatch (Set.Ioo lo hi) s₀ b t X (v t X)} = 0 := by
    by_contra hne
    exact h (pos_iff_ne_zero.mpr hne)
  have hgood : ∀ᵐ X ∂μ, ¬FrozenMismatch (Set.Ioo lo hi) s₀ b t X (v t X) := by
    apply ae_iff.mpr
    refine measure_mono_null ?_ hz
    intro X hx
    exact Classical.byContradiction hx
  apply hnone t ht'
  refine (hvI.and hgood).mono fun X hx => ?_
  by_contra hnot
  apply hx.2
  refine ⟨hx.1, hb.exists_frozen_trajectory hx.1 (ht.1.trans ht'.1).le X, ?_⟩
  intro Y hY he
  exact hnot ⟨Y, hY, he⟩

end FrozenTrace

section ScalarInteraction

/-- The state derivative of the signed primitive is the actual velocity.
A continuous extension from a smaller closed interval suffices for the
fundamental theorem at each feasible state. -/
theorem VelocityControl.primitive_state_deriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {lo hi K L t r : ℝ} {b : ℝ → ℝ → E → E}
    (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (ht : 0 ≤ t) (hr : r ∈ Set.Ioo lo hi)
    (y : E) : HasDerivAt (fun s => velocityPrimitive b t s y) (b t r y) r := by
  obtain ⟨l, hlo, hl⟩ := exists_between (lt_min hI.1 hr.1)
  obtain ⟨u, hu, hhi⟩ := exists_between (max_lt hI.2 hr.2)
  have hzero : (0 : ℝ) ∈ Set.Ioo l u :=
    ⟨hl.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hu⟩
  have hrr : r ∈ Set.Ioo l u :=
    ⟨hl.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hu⟩
  let p : ℝ → ℝ := fun z => max l (min z u)
  have hp : Continuous p := continuous_const.max (continuous_id.min continuous_const)
  have hmem (z : ℝ) : p z ∈ Set.Ioo lo hi := by
    refine ⟨hlo.trans_le (le_max_left _ _), ?_⟩
    exact max_lt (hzero.1.trans hI.2) ((min_le_right _ _).trans_lt hhi)
  have heq {z : ℝ} (hz : z ∈ Set.Ioo l u) : p z = z := by
    simp only [p, min_eq_left hz.2.le, max_eq_right hz.1.le]
  let g : ℝ → E := fun z => b t (p z) y
  have hg : Continuous g := by
    apply continuousOn_univ.mp
    exact (hb.levels t ht y).comp hp.continuousOn (fun z _ => hmem z)
  have hh := picard_integral_deriv hg 0 r
  have he : g r = b t r y := by unfold g; rw [heq hrr]
  rw [he] at hh
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hrr.1 hrr.2] with z hz
  unfold velocityPrimitive
  apply intervalIntegral.integral_congr
  intro s hs
  unfold g
  rw [heq (open_interval_segment hzero hz hs)]

/-- A derivative increasing on the state interval bounds every secant
between its two endpoint derivatives. -/
private theorem monotone_derivative_chord {lo hi r s : ℝ} (F V : ℝ → ℝ)
    (hd : ∀ u ∈ Set.Ioo lo hi, HasDerivAt F (V u) u)
    (hV : MonotoneOn V (Set.Ioo lo hi))
    (hr : r ∈ Set.Ioo lo hi) (hs : s ∈ Set.Ioo lo hi) (hrs : r ≤ s) :
    V r * (s - r) ≤ F s - F r ∧ F s - F r ≤ V s * (s - r) := by
  have hsub : Set.Icc r s ⊆ Set.Ioo lo hi :=
    fun _ h => ⟨hr.1.trans_le h.1, h.2.trans_lt hs.2⟩
  have hlin (c x : ℝ) : HasDerivAt (fun u : ℝ => c * u) c x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
  let g : ℝ → ℝ := fun u => F u - V r * u
  let h : ℝ → ℝ := fun u => V s * u - F u
  have hdg (u : ℝ) (hu : u ∈ Set.Icc r s) : HasDerivAt g (V u - V r) u :=
    (hd u (hsub hu)).sub (hlin (V r) u)
  have hdh (u : ℝ) (hu : u ∈ Set.Icc r s) : HasDerivAt h (V s - V u) u :=
    (hlin (V s) u).sub (hd u (hsub hu))
  have hg : MonotoneOn g (Set.Icc r s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun u hu => (hdg u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hdg u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc r s := interior_subset hu
      rw [(hdg u hu').deriv]
      exact sub_nonneg.mpr (hV hr (hsub hu') hu'.1)
  have hh : MonotoneOn h (Set.Icc r s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun u hu => (hdh u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hdh u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc r s := interior_subset hu
      rw [(hdh u hu').deriv]
      exact sub_nonneg.mpr (hV (hsub hu') hs hu'.2)
  have h₁ := hg (show r ∈ Set.Icc r s from ⟨le_rfl, hrs⟩)
    (show s ∈ Set.Icc r s from ⟨hrs, le_rfl⟩) hrs
  have h₂ := hh (show r ∈ Set.Icc r s from ⟨le_rfl, hrs⟩)
    (show s ∈ Set.Icc r s from ⟨hrs, le_rfl⟩) hrs
  dsimp only [g, h] at h₁ h₂
  constructor <;> linarith only [h₁, h₂]

/-- Twice the lower and upper one-sided entropy densities. -/
def lowerDensity (q r : ℝ) : ℝ := |r - q| - (r - q)

def upperDensity (p r : ℝ) : ℝ := |r - p| + (r - p)

/-- The currents use exactly the Kružkov flux and the flux difference
from the signed weak equation. -/
def lowerCurrent (F : ℝ → ℝ) (q r : ℝ) : ℝ :=
  entropySign r q * (F r - F q) - (F r - F q)

def upperCurrent (F : ℝ → ℝ) (p r : ℝ) : ℝ :=
  entropySign r p * (F r - F p) + (F r - F p)

theorem interaction_density_pos {p q r : ℝ} (hp : p < r) (hq : r < q) :
    0 < lowerDensity q r * upperDensity p r := by
  unfold lowerDensity upperDensity
  rw [abs_of_neg (sub_neg.mpr hq), abs_of_pos (sub_pos.mpr hp)]
  exact mul_pos (by linarith only [hq]) (by linarith only [hp])

/-- The three flux signs for an ordered pair of spatial points. The
first two control moving outer boundaries at speeds V(q) and V(p).
The last controls the common diagonal, where both states equal r. -/
private theorem ordered_pair_flux_signs {lo hi p q r : ℝ} (F V : ℝ → ℝ)
    (hd : ∀ u ∈ Set.Ioo lo hi, HasDerivAt F (V u) u)
    (hV : MonotoneOn V (Set.Ioo lo hi))
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi) (hr : r ∈ Set.Ioo lo hi) :
    0 ≤ lowerDensity q r ∧ 0 ≤ upperDensity p r ∧
    lowerCurrent F q r ≤ V q * lowerDensity q r ∧
    V p * upperDensity p r ≤ upperCurrent F p r ∧
    lowerDensity q r * upperCurrent F p r - lowerCurrent F q r * upperDensity p r ≤ 0 := by
  have hl0 : 0 ≤ lowerDensity q r := sub_nonneg.mpr (le_abs_self _)
  have hu0 : 0 ≤ upperDensity p r := by
    unfold upperDensity
    linarith only [neg_le_abs (r - p)]
  have hl : V r * lowerDensity q r ≤ lowerCurrent F q r ∧
      lowerCurrent F q r ≤ V q * lowerDensity q r := by
    rcases lt_trichotomy r q with h | h | h
    · have hc := monotone_derivative_chord F V hd hV hr hq h.le
      have he : entropySign r q = -1 := by
        rw [entropySign, ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
      unfold lowerDensity lowerCurrent
      rw [he, abs_of_neg (sub_neg.mpr h)]
      constructor <;> linarith only [hc.1, hc.2]
    · rw [h]
      simp [lowerCurrent, lowerDensity]
    · have hd₀ : lowerDensity q r = 0 := by
        rw [lowerDensity, abs_of_pos (sub_pos.mpr h), sub_self]
      have hc₀ : lowerCurrent F q r = 0 := by
        rw [lowerCurrent, entropySign, ite_eq_left h, one_mul, sub_self]
      rw [hd₀, hc₀, mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
  have hu : V p * upperDensity p r ≤ upperCurrent F p r ∧
      upperCurrent F p r ≤ V r * upperDensity p r := by
    rcases lt_trichotomy r p with h | h | h
    · have hd₀ : upperDensity p r = 0 := by
        rw [upperDensity, abs_of_neg (sub_neg.mpr h), neg_add_cancel]
      have hc₀ : upperCurrent F p r = 0 := by
        rw [upperCurrent, entropySign, ite_eq_right (not_lt.mpr h.le),
          ite_eq_left h, neg_one_mul, neg_add_cancel]
      rw [hd₀, hc₀, mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
    · rw [h]
      simp [upperCurrent, upperDensity]
    · have hc := monotone_derivative_chord F V hd hV hp hr h.le
      have he : entropySign r p = 1 := by rw [entropySign, ite_eq_left h]
      unfold upperDensity upperCurrent
      rw [he, abs_of_pos (sub_pos.mpr h)]
      constructor <;> linarith only [hc.1, hc.2]
  refine ⟨hl0, hu0, hl.2, hu.1, sub_nonpos.mpr ?_⟩
  calc
    _ ≤ lowerDensity q r * (V r * upperDensity p r) :=
      mul_le_mul_of_nonneg_left hu.2 hl0
    _ = (V r * lowerDensity q r) * upperDensity p r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl.1 hu0

/-- Apply the ordered-pair calculation to the actual velocity primitive
in any fixed coordinate. In one configuration dimension this coordinate
is the entire spatial flux. -/
theorem PilotVelocity.coordinate_interaction_signs
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ E}
    {b : ℝ → ℝ → E → E} {lo hi K L t p q r : ℝ}
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (ht : 0 ≤ t)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi) (hr : r ∈ Set.Ioo lo hi)
    (y : E) (j : Fin d) :
    let F := fun u => inner ℝ (e j) (velocityPrimitive b t u y)
    let V := fun u => inner ℝ (e j) (b t u y)
    0 ≤ lowerDensity q r ∧ 0 ≤ upperDensity p r ∧
    lowerCurrent F q r ≤ V q * lowerDensity q r ∧
    V p * upperDensity p r ≤ upperCurrent F p r ∧
    lowerDensity q r * upperCurrent F p r - lowerCurrent F q r * upperDensity p r ≤ 0 := by
  let F : ℝ → ℝ := fun u => inner ℝ (e j) (velocityPrimitive b t u y)
  let V : ℝ → ℝ := fun u => inner ℝ (e j) (b t u y)
  have hd (u : ℝ) (hu : u ∈ Set.Ioo lo hi) : HasDerivAt F (V u) u := by
    let A : E →L[ℝ] ℝ := innerSL ℝ (e j)
    have hcurve := hb.control.primitive_state_deriv hI ht hu y
    have hlim := (A.continuous.tendsto (b t u y)).comp
      (hasDerivAt_iff_tendsto_slope.mp hcurve)
    rw [hasDerivAt_iff_tendsto_slope]
    refine hlim.congr' (Eventually.of_forall fun z => ?_)
    change A ((z - u)⁻¹ • (velocityPrimitive b t z y - velocityPrimitive b t u y)) =
      (z - u)⁻¹ • (A (velocityPrimitive b t z y) - A (velocityPrimitive b t u y))
    rw [map_smul, map_sub]
  have hdiff (u : ℝ) (hu : u ∈ Set.Ioo lo hi) : DifferentiableAt ℝ V u := by
    by_contra hn
    have hpos : 0 < deriv V u := hb.increasing t ht u hu y j
    rw [deriv_zero_of_not_differentiableAt hn] at hpos
    exact lt_irrefl _ hpos
  have hmono : MonotoneOn V (Set.Ioo lo hi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun u hu => (hdiff u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hdiff u (interior_subset hu)).differentiableWithinAt
    · exact fun u hu => (hb.increasing t ht u (interior_subset hu) y j).le
  exact ordered_pair_flux_signs F V hd hmono hp hq hr

end ScalarInteraction

end

end FE260




namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

section SpatialIntegration

variable {N d : ℕ}

/-- Integrate a continuous derivative supported on the closed unit interval. -/
private theorem unit_interval_deriv_integral {g h : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt g (h t) t) (hc : Continuous h)
    (hz : ∀ t, t ∉ Set.Icc (0 : ℝ) 1 → h t = 0) :
    (∫ t, h t) = g 1 - g 0 := by
  have he : (Set.Icc (0 : ℝ) 1).indicator h = h := by
    funext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact Set.indicator_of_mem ht h
    · rw [Set.indicator_of_notMem ht, hz t ht]
  have hi : (∫ t, h t) = ∫ t in Set.Icc (0 : ℝ) 1, h t := by
    rw [← integral_indicator measurableSet_Icc, he]
  have hf : (∫ t in (0 : ℝ)..1, h t) = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at hf
  rw [hi, integral_Icc_eq_integral_Ioc]
  exact hf

private theorem descending_switch_deriv_zero (t : ℝ)
    (ht : t ∉ Set.Icc (0 : ℝ) 1) : deriv (fallingSwitch 0 1) t = 0 := by
  rcases lt_or_ge t 0 with h | h
  · have he : fallingSwitch 0 1 =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
      filter_upwards [Iio_mem_nhds h] with u hu
      exact fallingSwitch_left zero_lt_one (show u < 0 from hu).le
    exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq he).deriv
  · have hh : 1 < t := lt_of_not_ge fun h' => ht ⟨h, h'⟩
    have he : fallingSwitch 0 1 =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hh] with u hu
      exact fallingSwitch_right (show 1 < u from hu).le
    exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he).deriv

set_option maxHeartbeats 2000000 in
/-- The integral of a directional derivative vanishes in scalar configuration
coordinates. A compactly parametrized translation permits an application
of Fubini with explicit compact support for the joint integrand. -/
private theorem scalar_direction_integral (v : ScalarConfiguration N d)
    (f H : ScalarConfiguration N d → ℝ) {R : ℝ}
    (hf : Continuous f) (hH : Continuous H)
    (hz : ∀ x, R < ‖x‖ → f x = 0)
    (hd : ∀ x, ∀ t : ℝ, HasDerivAt (fun r : ℝ => f (x + r • v))
      (H (x + t • v)) t) :
    Integrable H volume ∧ (∫ x, H x) = 0 := by
  have hHz (x : ScalarConfiguration N d) (hx : R < ‖x‖) : H x = 0 := by
    have hc : Continuous (fun t : ℝ => ‖x + t • v‖) := by fun_prop
    have h0 : R < ‖x + (0 : ℝ) • v‖ := by simpa using hx
    have he : (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) :=
      ((hc.tendsto 0).eventually (Ioi_mem_nhds h0)).mono fun t ht => hz _ ht
    have hh : HasDerivAt (fun t : ℝ => f (x + t • v)) (H x) 0 := by
      simpa only [zero_smul, add_zero] using hd x 0
    exact hh.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)
  have hiH : Integrable H volume := by
    refine integrable_of_compact_vanishing volume (isCompact_closedBall 0 R) hH ?_
    intro x hx
    apply hHz
    apply lt_of_not_ge
    intro h
    apply hx
    rwa [mem_closedBall, dist_zero_right]
  have hif : Integrable f volume := by
    refine integrable_of_compact_vanishing volume (isCompact_closedBall 0 R) hf ?_
    intro x hx
    apply hz
    apply lt_of_not_ge
    intro h
    apply hx
    rwa [mem_closedBall, dist_zero_right]
  have hfar (x : ScalarConfiguration N d)
      (hx : x ∉ closedBall (0 : ScalarConfiguration N d) (R + ‖v‖))
      (a : ℝ) (ha : |a| ≤ 1) : R < ‖x + a • v‖ := by
    have hlarge : R + ‖v‖ < ‖x‖ := by
      apply lt_of_not_ge
      intro h
      apply hx
      rwa [mem_closedBall, dist_zero_right]
    have hh := norm_sub_le (x + a • v) (a • v)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at hh
    linarith only [hlarge, hh, mul_le_of_le_one_left (norm_nonneg v) ha]
  have hiv : Integrable (fun x => f (x + v)) volume := by
    refine integrable_of_compact_vanishing volume
      (isCompact_closedBall 0 (R + ‖v‖)) (hf.comp (continuous_id.add continuous_const)) ?_
    intro x hx
    have hh := hfar x hx 1 (by simp)
    rw [one_smul] at hh
    exact hz _ hh
  let p : ℝ → ℝ := fallingSwitch 0 1
  have hp : ContDiff ℝ 1 p :=
    (fallingSwitch_smooth zero_lt_one).of_le order_one_le_three
  have hp' := contDiff_one_iff_deriv.mp hp
  have hp0 : p 0 = 1 := fallingSwitch_left zero_lt_one le_rfl
  have hp1 : p 1 = 0 := fallingSwitch_right le_rfl
  have hpz (t : ℝ) (ht : t ∉ Set.Icc (0 : ℝ) 1) : deriv p t = 0 :=
    descending_switch_deriv_zero t ht
  have hpm (t : ℝ) : |p t| ≤ 1 := by
    have hh : p t ∈ Set.Icc (0 : ℝ) 1 := fallingSwitch_mem zero_lt_one t
    rw [abs_of_nonneg hh.1]
    exact hh.2
  have hmass : (∫ t, deriv p t) = -1 := by
    have hh := unit_interval_deriv_integral (g := p) (h := deriv p)
      (fun t => (hp'.1 t).hasDerivAt) hp'.2 hpz
    rw [hh, hp1, hp0, zero_sub]
  let F : ℝ → ScalarConfiguration N d → ℝ :=
    fun t x => deriv p t * H (x + p t • v)
  have hFc : Continuous (Function.uncurry F) := by
    change Continuous (fun z : ℝ × ScalarConfiguration N d =>
      deriv p z.1 * H (z.2 + p z.1 • v))
    exact (hp'.2.comp continuous_fst).mul (hH.comp
      (continuous_snd.add ((hp.continuous.comp continuous_fst).smul continuous_const)))
  let K := Set.Icc (0 : ℝ) 1 ×ˢ
    closedBall (0 : ScalarConfiguration N d) (R + ‖v‖)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine integrable_of_compact_vanishing _ hK hFc ?_
    intro z hz'
    change deriv p z.1 * H (z.2 + p z.1 • v) = 0
    by_cases ht : z.1 ∈ Set.Icc (0 : ℝ) 1
    · have hx : z.2 ∉ closedBall (0 : ScalarConfiguration N d) (R + ‖v‖) :=
        fun h => hz' ⟨ht, h⟩
      rw [hHz _ (hfar z.2 hx (p z.1) (hpm _)), mul_zero]
    · rw [hpz _ ht, zero_mul]
  have hspace (t : ℝ) : (∫ x, F t x) = deriv p t * (∫ x, H x) := by
    unfold F
    rw [integral_const_mul, integral_add_right_eq_self H (p t • v)]
  have htime (x : ScalarConfiguration N d) :
      (∫ t, F t x) = f x - f (x + v) := by
    have hder (t : ℝ) : HasDerivAt (fun u => f (x + p u • v)) (F t x) t := by
      have hh := (hd x (p t)).comp t (hp'.1 t).hasDerivAt
      unfold F
      rw [mul_comm (deriv p t)]
      exact hh
    have hpath : Continuous (fun t : ℝ => x + p t • v) :=
      continuous_const.add (hp.continuous.smul continuous_const)
    have hc : Continuous (fun t => F t x) := by
      change Continuous (fun t : ℝ => deriv p t * H (x + p t • v))
      exact hp'.2.mul (hH.comp hpath)
    have hout (t : ℝ) (ht : t ∉ Set.Icc (0 : ℝ) 1) : F t x = 0 := by
      unfold F
      rw [hpz t ht, zero_mul]
    have hh := unit_interval_deriv_integral (g := fun u => f (x + p u • v))
      (h := fun t => F t x) hder hc hout
    simpa only [hp1, hp0, zero_smul, add_zero, one_smul] using hh
  have hswap : (∫ t, ∫ x, F t x) = ∫ x, ∫ t, F t x := integral_integral_swap hi
  simp only [hspace, htime] at hswap
  rw [integral_mul_const, hmass, neg_one_mul, integral_sub hif hiv,
    integral_add_right_eq_self f v, sub_self] at hswap
  exact ⟨hiH, neg_eq_zero.mp hswap⟩

private theorem line_fderiv_hasDerivAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → ℝ} (hf : Differentiable ℝ f)
    (x V : X) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • V)) (fderiv ℝ f (x + t • V) V) t := by
  have hl : HasDerivAt (fun r : ℝ => x + r • V) V t := by
    have hh := (scalar_times_vector_deriv (hasDerivAt_id' t) V).const_add x
    rw [one_smul] at hh
    exact hh
  exact (hf (x + t • V)).hasFDerivAt.comp_hasDerivAt t hl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integration of a spatial differential against the configuration
Lebesgue measure defined by the given orthonormal coordinates. -/
theorem configuration_direction_integral_zero [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (e : OrthonormalBasis (Fin d) ℝ E)
    (V : Fin N → E) {g : (Fin N → E) → ℝ} {R : ℝ}
    (hg : ContDiff ℝ 1 g) (hR : 0 ≤ R)
    (hz : ∀ X, (∃ i, R < ‖X i‖) → g X = 0) :
    Integrable (fun X => fderiv ℝ g X V) (configurationLebesgue N e) ∧
    (∫ X, fderiv ℝ g X V ∂configurationLebesgue N e) = 0 := by
  obtain ⟨v, hv⟩ := assemble_surjective N e V
  have hc : Continuous (assemble (N := N) e) := by unfold assemble; fun_prop
  let H : (Fin N → E) → ℝ := fun X => fderiv ℝ g X V
  have hH : Continuous H := by
    have hd := (contDiff_one_iff_fderiv.mp hg).2
    unfold H
    fun_prop
  let f := fun z : ScalarConfiguration N d => g (assemble e z)
  let h := fun z : ScalarConfiguration N d => H (assemble e z)
  have htr (z : ScalarConfiguration N d) (t : ℝ) :
      assemble e (z + t • v) = assemble e z + t • V := by
    rw [← hv]
    funext i
    simp only [assemble, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
      mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  have hzero (z : ScalarConfiguration N d) (hbig : R < ‖z‖) : f z = 0 := by
    apply hz
    by_contra hn
    apply (not_le_of_gt hbig)
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro p
    exact (assemble_entry_le e z p.1 p.2).trans
      (le_of_not_gt fun h' => hn ⟨p.1, h'⟩)
  have hd (z : ScalarConfiguration N d) (t : ℝ) :
      HasDerivAt (fun r : ℝ => f (z + r • v)) (h (z + t • v)) t := by
    simp only [f, h, htr]
    exact line_fderiv_hasDerivAt (hg.differentiable one_ne_zero) (assemble e z) V t
  obtain ⟨hi, he⟩ := scalar_direction_integral v f h (hg.continuous.comp hc)
    (hH.comp hc) hzero hd
  have hm : AEStronglyMeasurable H (Measure.map (assemble (N := N) e) volume) :=
    hH.aestronglyMeasurable
  have hmap := (assemble_measurable N e).aemeasurable (μ := volume)
  refine ⟨(integrable_map_measure hm hmap).mpr hi, ?_⟩
  change (∫ X, H X ∂Measure.map (assemble (N := N) e) volume) = 0
  rw [integral_map hmap hm]
  exact he

private theorem line_product_split {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {g f : X → ℝ} (hg : Differentiable ℝ g)
    (hf : Differentiable ℝ f) (x V : X) :
    fderiv ℝ (fun y => g y * f y) x V = fderiv ℝ g x (f x • V) +
      deriv (fun r : ℝ => f (x + r • V)) 0 * g x := by
  have hd (u : X → ℝ) (hu : Differentiable ℝ u) :
      HasDerivAt (fun r : ℝ => u (x + r • V)) (fderiv ℝ u x V) 0 := by
    simpa only [zero_smul, add_zero] using line_fderiv_hasDerivAt hu x V 0
  have hp : Differentiable ℝ (fun y => g y * f y) := hg.mul hf
  have he := (hd _ hp).unique ((hd g hg).mul (hd f hf))
  simp only [zero_smul, add_zero] at he
  rw [he, map_smul, smul_eq_mul, (hd f hf).deriv]
  ring

/-- A unit variation of the j-th coordinate of particle i. -/
def particleAxis (e : OrthonormalBasis (Fin d) ℝ E) (i : Fin N) (j : Fin d) :
    Fin N → E := fun l => if l = i then e j else 0

private theorem particleAxis_sum (e : OrthonormalBasis (Fin d) ℝ E)
    (W : Fin N → E) :
    (∑ i, ∑ j, inner ℝ (e j) (W i) • particleAxis e i j) = W := by
  have he (w : E) (j : Fin d) : inner ℝ (e j) w = e.repr w j := by
    calc
      inner ℝ (e j) w = inner ℝ (e j) (∑ l, e.repr w l • e l) := by
        rw [e.sum_repr w]
      _ = e.repr w j := by
        rw [inner_sum, Finset.sum_eq_single j]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j,
            one_pow, mul_one]
        · intro l _ hl
          rw [inner_smul_right, e.orthonormal.2 hl.symm, mul_zero]
        · intro h
          exact (h (Finset.mem_univ j)).elim
  funext l
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · have haxis (j : Fin d) : particleAxis e l j l = e j := by
      simp [particleAxis]
    simpa only [Finset.sum_apply, Pi.smul_apply, haxis, he] using e.sum_repr (W l)
  · intro i _ hi
    simp [Finset.sum_apply, particleAxis, hi.symm]
  · intro h
    exact (h (Finset.mem_univ l)).elim

private theorem sum_integrals_zero {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ι → X → ℝ) (hf : ∀ i, Integrable (f i) μ ∧ (∫ x, f i x ∂μ) = 0)
    (s : Finset ι) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ ∧ (∫ x, ∑ i ∈ s, f i x ∂μ) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hf i).1.add ih.1, ?_⟩
    rw [integral_add (hf i).1 ih.1, (hf i).2, ih.2, add_zero]

set_option maxHeartbeats 600000 in
/-- For every constant state the spatial contribution to the weak
balance integrates to zero at every nonnegative time. The product rule
recovers precisely the divergence with the state held fixed. No spatial
flatness or special choice of test is required. -/
theorem PilotVelocity.constant_spatial_integral [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {e : OrthonormalBasis (Fin d) ℝ E}
    {I : Set ℝ} {b : ℝ → ℝ → E → E} {K L t a : ℝ}
    {φ : ℝ → (Fin N → E) → ℝ} (hb : PilotVelocity I e b K L)
    (ht : 0 ≤ t) (ha : a ∈ I) (hφ : IsBalanceTest φ) :
    let D := fun X : Fin N → E =>
      deriv (fun r : ℝ => φ t (X + r • (fun i => velocityPrimitive b t a (X i)))) 0 +
        particleSource e b t a X * φ t X
    Integrable D (configurationLebesgue N e) ∧
      (∫ X, D X ∂configurationLebesgue N e) = 0 := by
  let B := velocityPrimitive b t a
  let F := fun X : Fin N → E => fun i => B (X i)
  let μ := configurationLebesgue N e
  obtain ⟨_, _, hreg⟩ := hb.primitive_second
  obtain ⟨h₁, h₂, _⟩ := hreg t ht a ha
  have hB : ContDiff ℝ 1 B := contDiff_one_iff_fderiv.mpr ⟨h₁, h₂.continuous⟩
  have hs : ContDiff ℝ 1 (fun X : Fin N → E => (t, X)) := by fun_prop
  have hφt : ContDiff ℝ 1 (φ t) := hφ.1.comp hs
  obtain ⟨R, hR, hout⟩ := hφ.2
  let g := fun (i : Fin N) (j : Fin d) (X : Fin N → E) => inner ℝ (e j) (B (X i))
  have hg (i : Fin N) (j : Fin d) : ContDiff ℝ 1 (g i j) := by
    let A : E →L[ℝ] ℝ := innerSL ℝ (e j)
    change ContDiff ℝ 1 (fun X : Fin N → E => A (B (X i)))
    fun_prop
  let part := fun (i : Fin N) (j : Fin d) (X : Fin N → E) =>
    fderiv ℝ (fun Y => φ t Y * g i j Y) X (particleAxis e i j)
  have hi (i : Fin N) (j : Fin d) : Integrable (part i j) μ ∧
      (∫ X, part i j X ∂μ) = 0 := by
    refine configuration_direction_integral_zero e (particleAxis e i j)
      (hφt.mul (hg i j)) hR.le ?_
    rintro X ⟨l, hl⟩
    rw [hout t ht X (Or.inr ⟨l, hl.le⟩), zero_mul]
  have hterm (X : Fin N → E) (i : Fin N) (j : Fin d) :
      part i j X = fderiv ℝ (φ t) X (g i j X • particleAxis e i j) +
        deriv (fun r : ℝ => inner ℝ (e j) (B (X i + r • e j))) 0 * φ t X := by
    have hp := line_product_split (hφt.differentiable one_ne_zero)
      ((hg i j).differentiable one_ne_zero) X (particleAxis e i j)
    have he : (fun r : ℝ => g i j (X + r • particleAxis e i j)) =
        (fun r : ℝ => inner ℝ (e j) (B (X i + r • e j))) := by
      funext r
      simp [g, particleAxis]
    rw [he] at hp
    exact hp
  have htotal (X : Fin N → E) : (∑ i, ∑ j, part i j X) =
      deriv (fun r : ℝ => φ t (X + r • F X)) 0 + particleSource e b t a X * φ t X := by
    have hsum : (∑ i, ∑ j, fderiv ℝ (φ t) X (g i j X • particleAxis e i j)) =
        fderiv ℝ (φ t) X (F X) := by
      have hh := congrArg (fun W : Fin N → E => fderiv ℝ (φ t) X W)
        (particleAxis_sum e (F X))
      simp only [map_sum] at hh
      exact hh
    rw [line_deriv_eq_fderiv (φ t) (hφt.differentiable one_ne_zero) X (F X)]
    simp only [hterm, Finset.sum_add_distrib, hsum, particleSource, fixedStateDiv,
      Finset.sum_mul, B]
  have hrow (i : Fin N) := sum_integrals_zero (part i) (hi i) Finset.univ
  have hall := sum_integrals_zero (fun i X => ∑ j, part i j X) hrow Finset.univ
  simp only [htotal] at hall
  exact hall

end SpatialIntegration

end

end FE260



namespace FE260

noncomputable section

open Filter Metric
open scoped ENNReal Topology

section TimeBoundary

private theorem ae_positiveTime : ∀ᵐ t ∂positiveTime, 0 < t := by
  unfold positiveTime
  exact ae_restrict_mem measurableSet_Ioi

/-- Integration of the time derivative on the open positive half-line
retains the initial trace, with its negative sign. -/
private theorem positive_deriv_integral {g h : ℝ → ℝ} {A : ℝ}
    (hA : 0 < A) (hd : ∀ t, HasDerivAt g (h t) t) (hc : Continuous h)
    (hA0 : g A = 0) (hout : ∀ t, A < t → h t = 0) :
    (∫ t, h t ∂positiveTime) = -g 0 := by
  have hft : (∫ t in (0 : ℝ)..A, h t) = g A - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hA.le, hA0, zero_sub] at hft
  have he : h =ᵐ[positiveTime] (Set.Ioc (0 : ℝ) A).indicator h := by
    refine ae_positiveTime.mono fun t ht => ?_
    by_cases htA : t ≤ A
    · exact (Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) A from ⟨ht, htA⟩) h).symm
    · have hn : t ∉ Set.Ioc (0 : ℝ) A := fun h' => htA h'.2
      rw [Set.indicator_of_notMem hn]
      exact hout t (lt_of_not_ge htA)
  have hsub : Set.Ioc (0 : ℝ) A ⊆ Set.Ioi (0 : ℝ) := fun _ ht => ht.1
  rw [integral_congr_ae he, integral_indicator measurableSet_Ioc, positiveTime,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_self_of_subset_left hsub]
  exact hft

/-- The partial derivative in time is a continuous function of both
variables for every admissible C¹ test. -/
private theorem test_partial_time {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : ℝ → X → ℝ}
    (hφ : ContDiff ℝ 1 (fun z : ℝ × X => φ z.1 z.2)) :
    Continuous (fun z : ℝ × X => deriv (fun u => φ u z.2) z.1) ∧
    ∀ t x, HasDerivAt (fun u => φ u x) (deriv (fun u => φ u x) t) t := by
  let f : ℝ × X → ℝ := fun z => φ z.1 z.2
  let V : ℝ × X := (1, 0)
  have hf : ContDiff ℝ 1 f := hφ
  have he (t : ℝ) (x : X) : ((0 : ℝ), x) + t • V = (t, x) := by
    apply Prod.ext
    · change (0 : ℝ) + t • (1 : ℝ) = t
      simp
    · change x + t • (0 : X) = x
      simp
  have hd (t : ℝ) (x : X) : HasDerivAt (fun u => φ u x)
      (fderiv ℝ f (t, x) V) t := by
    have hh := line_fderiv_hasDerivAt (hf.differentiable one_ne_zero)
      ((0 : ℝ), x) V t
    simp only [he] at hh
    exact hh
  constructor
  · have heq : (fun z : ℝ × X => deriv (fun u => φ u z.2) z.1) =
        (fun z => fderiv ℝ f z V) := funext fun z => (hd z.1 z.2).deriv
    have hc : Continuous (fderiv ℝ f) := (contDiff_one_iff_fderiv.mp hf).2
    rw [heq]
    fun_prop
  · exact fun t x => (hd t x).differentiableAt.hasDerivAt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N d : ℕ}

private theorem test_partial_time_zero {φ : ℝ → (Fin N → E) → ℝ} {R t : ℝ}
    (hout : ∀ u : ℝ, 0 ≤ u → ∀ X : Fin N → E,
      R ≤ u ∨ (∃ i, R ≤ ‖X i‖) → φ u X = 0)
    (ht : 0 < t) (X : Fin N → E) (h : R < t ∨ ∃ i, R < ‖X i‖) :
    deriv (fun u => φ u X) t = 0 := by
  have he : (fun u => φ u X) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    rcases h with hR | ⟨i, hi⟩
    · filter_upwards [Ioi_mem_nhds ht, Ioi_mem_nhds hR] with u hu hru
      exact hout u (show 0 < u from hu).le X (Or.inl (show R < u from hru).le)
    · filter_upwards [Ioi_mem_nhds ht] with u hu
      exact hout u (show 0 < u from hu).le X (Or.inr ⟨i, hi.le⟩)
  exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he).deriv

private theorem scalar_norm_of_particle_bounds (e : OrthonormalBasis (Fin d) ℝ E)
    (z : ScalarConfiguration N d) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i, ‖assemble e z i‖ ≤ R) : ‖z‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro p
  exact (assemble_entry_le e z p.1 p.2).trans (h p.1)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Bounded configuration balls have finite measure for the coordinate
pushforward used throughout the pilot formulation. -/
theorem configurationLebesgue_closedBall_lt_top (N : ℕ)
    (e : OrthonormalBasis (Fin d) ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    configurationLebesgue N e (closedBall (0 : Fin N → E) R) < ⊤ := by
  have hsub : assemble (N := N) e ⁻¹' closedBall (0 : Fin N → E) R ⊆
      closedBall (0 : ScalarConfiguration N d) R := by
    intro z hz
    change assemble e z ∈ closedBall (0 : Fin N → E) R at hz
    rw [mem_closedBall, dist_zero_right] at hz ⊢
    exact scalar_norm_of_particle_bounds e z hR ((pi_norm_le_iff_of_nonneg hR).mp hz)
  rw [configurationLebesgue, Measure.map_apply (assemble_measurable N e)
    isClosed_closedBall.measurableSet]
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  exact (isCompact_closedBall (0 : ScalarConfiguration N d) R).measure_lt_top

set_option maxHeartbeats 800000 in
/-- The time part of a balance test has total integral equal to the
negative initial trace. An auxiliary compact cutoff agrees with the
actual derivative for every positive time. This avoids imposing any
support condition on the extension of the test to negative times. -/
theorem balance_test_time_integral (e : OrthonormalBasis (Fin d) ℝ E)
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ) :
    HasIteratedIntegral (configurationLebesgue N e)
      (fun t X => deriv (fun u => φ u X) t)
      (-(∫ X, φ 0 X ∂configurationLebesgue N e)) := by
  obtain ⟨R, hR, hout⟩ := hφ.2
  let D : ℝ → (Fin N → E) → ℝ := fun t X => deriv (fun u => φ u X) t
  obtain ⟨hDc, hd⟩ := test_partial_time (φ := φ) hφ.1
  change Continuous (fun z : ℝ × (Fin N → E) => D z.1 z.2) at hDc
  let F : ℝ → ScalarConfiguration N d → ℝ := fun t z => D t (assemble e z)
  have hass : Continuous (assemble (N := N) e) := by unfold assemble; fun_prop
  have hFc : Continuous (fun z : ℝ × ScalarConfiguration N d => F z.1 z.2) := by
    have hm : Continuous (fun z : ℝ × ScalarConfiguration N d =>
        (z.1, assemble e z.2)) := continuous_fst.prodMk (hass.comp continuous_snd)
    exact hDc.comp hm
  have hFzero (t : ℝ) (ht : 0 < t) (z : ScalarConfiguration N d)
      (h : R < t ∨ R < ‖z‖) : F t z = 0 := by
    apply test_partial_time_zero hout ht (assemble e z)
    rcases h with htime | hspace
    · exact Or.inl htime
    · right
      by_contra hn
      apply (not_le_of_gt hspace)
      exact scalar_norm_of_particle_bounds e z hR.le
        (fun i => le_of_not_gt fun hi => hn ⟨i, hi⟩)
  have hFi (t : ℝ) (ht : 0 < t) : Integrable (F t) volume := by
    have hct : Continuous (F t) := hFc.comp
      (show Continuous (fun z : ScalarConfiguration N d => (t, z)) from
        continuous_const.prodMk continuous_id)
    refine integrable_of_compact_vanishing volume
      (isCompact_closedBall (0 : ScalarConfiguration N d) R) hct ?_
    intro z hz
    apply hFzero t ht z
    right
    apply lt_of_not_ge
    intro hh
    apply hz
    rwa [mem_closedBall, dist_zero_right]
  let A := R + 1
  have hRA : R < A := by unfold A; linarith
  let G : ℝ → ScalarConfiguration N d → ℝ :=
    fun t z => F t z * fallingSwitch R A (max |t| ‖z‖)
  have hGc : Continuous (Function.uncurry G) := by
    have hs := (fallingSwitch_smooth hRA).continuous
    have hm : Continuous (fun z : ℝ × ScalarConfiguration N d => max |z.1| ‖z.2‖) :=
      continuous_fst.abs.max continuous_snd.norm
    exact hFc.mul (hs.comp hm)
  have hagree (t : ℝ) (ht : 0 < t) (z : ScalarConfiguration N d) : G t z = F t z := by
    by_cases hz : max |t| ‖z‖ ≤ R
    · unfold G
      rw [fallingSwitch_left hRA hz, mul_one]
    · have hh : R < max t ‖z‖ := by
        rw [abs_of_pos ht] at hz
        exact lt_of_not_ge hz
      have he := hFzero t ht z (lt_max_iff.mp hh)
      simp only [G, he, zero_mul]
  let _ : IsLocallyFiniteMeasure positiveTime := by
    unfold positiveTime
    infer_instance
  let _ : SigmaFinite positiveTime := by
    unfold positiveTime
    infer_instance
  have hK : IsCompact (Set.Icc (-A) A ×ˢ closedBall (0 : ScalarConfiguration N d) A) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hfull : Integrable (Function.uncurry G) (positiveTime.prod volume) := by
    refine integrable_of_compact_vanishing _ hK hGc ?_
    rintro ⟨t, z⟩ hz
    have hh : A ≤ max |t| ‖z‖ := by
      apply le_of_not_gt
      intro h
      have h₁ : |t| ≤ A := (le_max_left _ _).trans h.le
      have h₂ : ‖z‖ ≤ A := (le_max_right _ _).trans h.le
      apply hz
      exact ⟨abs_le.mp h₁, mem_closedBall.mpr (by rw [dist_zero_right]; exact h₂)⟩
    change G t z = 0
    unfold G
    rw [fallingSwitch_right hh, mul_zero]
  have hsection (z : ScalarConfiguration N d) :
      (∫ t, G t z ∂positiveTime) = -φ 0 (assemble e z) := by
    have he : (fun t => G t z) =ᵐ[positiveTime] (fun t => F t z) :=
      ae_positiveTime.mono fun t ht => hagree t ht z
    have hc : Continuous (fun t => F t z) := hFc.comp
      (show Continuous (fun t : ℝ => (t, z)) from continuous_id.prodMk continuous_const)
    rw [integral_congr_ae he]
    exact positive_deriv_integral (g := fun t => φ t (assemble e z))
      (h := fun t => F t z) hR (fun t => hd t (assemble e z)) hc
      (hout R hR.le _ (Or.inl le_rfl))
      (fun t ht => hFzero t (hR.trans ht) z (Or.inl ht))
  have hmap := (assemble_measurable N e).aemeasurable (μ := volume)
  have hDm (t : ℝ) : AEStronglyMeasurable (D t)
      (Measure.map (assemble (N := N) e) volume) := by
    have hc : Continuous (fun X : Fin N → E => (t, X)) :=
      continuous_const.prodMk continuous_id
    exact (hDc.comp hc).aestronglyMeasurable
  have he : (fun t => ∫ X, D t X ∂configurationLebesgue N e) =ᵐ[positiveTime]
      (fun t => ∫ z, G t z) := by
    refine ae_positiveTime.mono fun t ht => ?_
    change (∫ X, D t X ∂configurationLebesgue N e) = ∫ z, G t z
    rw [configurationLebesgue, integral_map hmap (hDm t)]
    exact integral_congr_ae (Eventually.of_forall fun z => (hagree t ht z).symm)
  have hstart : AEStronglyMeasurable (φ 0)
      (Measure.map (assemble (N := N) e) volume) := by
    have hc : Continuous (fun X : Fin N → E => ((0 : ℝ), X)) :=
      continuous_const.prodMk continuous_id
    exact (hφ.1.continuous.comp hc).aestronglyMeasurable
  have hti : Integrable (fun t => ∫ z, G t z) positiveTime := hfull.integral_prod_left
  change HasIteratedIntegral (configurationLebesgue N e) D _
  refine ⟨?_, hti.congr he.symm, ?_⟩
  · exact ae_positiveTime.mono fun t ht =>
      (integrable_map_measure (hDm t) hmap).mpr (hFi t ht)
  · calc
      _ = ∫ t, (∫ z, G t z) ∂positiveTime := integral_congr_ae he
      _ = ∫ z, (∫ t, G t z ∂positiveTime) := integral_integral_swap hfull
      _ = -(∫ z : ScalarConfiguration N d, φ 0 (assemble e z)) := by
        simp only [hsection, integral_neg]
      _ = _ := by rw [configurationLebesgue, integral_map hmap hstart]

end TimeBoundary

section ConstantStates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ} {e : OrthonormalBasis (Fin d) ℝ E}
  {I : Set ℝ} {b : ℝ → ℝ → E → E} {K L a k : ℝ}

/-- Signed differences of iterated integrals retain both integrability
conditions. -/
theorem HasIteratedIntegral.sub {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : ℝ → X → ℝ} {u v : ℝ}
    (hf : HasIteratedIntegral μ f u) (hg : HasIteratedIntegral μ g v) :
    HasIteratedIntegral μ (fun t x => f t x - g t x) (u - v) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.const_mul (-1))

private theorem entropySign_mul_diff (r k : ℝ) :
    entropySign r k * (r - k) = |r - k| := by
  rcases lt_trichotomy r k with h | h | h
  · rw [entropySign, ite_eq_right (not_lt.mpr h.le), ite_eq_left h,
      neg_one_mul, abs_of_neg (sub_neg.mpr h)]
  · rw [h, sub_self, mul_zero, abs_zero]
  · rw [entropySign, ite_eq_left h, one_mul, abs_of_pos (sub_pos.mpr h)]

/-- Pointwise algebra for the entropy integrand. For constant states the
sign is independent of both integration variables, so it can be pulled
out of the weak identities. -/
theorem entropy_integrand_as_balance (e : OrthonormalBasis (Fin d) ℝ E)
    (b : ℝ → ℝ → E → E) (v : ℝ → (Fin N → E) → ℝ)
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ)
    (k t : ℝ) (X : Fin N → E) :
    entropyIntegrand φ t X |v t X - k| (kruzhkovFlux b v k t X)
      (kruzhkovSource e b v k t X) =
    entropySign (v t X) k * (balanceTerm e b v φ t X -
      balanceTerm e b (fun _ _ => k) φ t X) := by
  have hslice : ContDiff ℝ 1 (fun Z : Fin N → E => (t, Z)) := by fun_prop
  have hd : Differentiable ℝ (φ t) := (hφ.1.comp hslice).differentiable one_ne_zero
  have he : kruzhkovFlux b v k t X = entropySign (v t X) k •
      ((fun i => velocityPrimitive b t (v t X) (X i)) -
        (fun i => velocityPrimitive b t k (X i))) := by
    funext i
    rfl
  rw [he, ← entropySign_mul_diff (v t X) k]
  unfold balanceTerm entropyIntegrand kruzhkovSource
  simp only [line_deriv_eq_fderiv (φ t) hd, map_smul, map_sub, smul_eq_mul]
  ring

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The spacetime weak integral at a constant level, including its exact
initial trace. The spatial contribution has zero integral separately at
every positive time. -/
theorem PilotVelocity.constant_balance_integral
    (hb : PilotVelocity I e b K L) (ha : a ∈ I)
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ) :
    HasIteratedIntegral (configurationLebesgue N e)
      (balanceTerm e b (fun _ _ => a) φ)
      (-(a * (∫ X, φ 0 X ∂configurationLebesgue N e))) := by
  let μ := configurationLebesgue N e
  let D : ℝ → (Fin N → E) → ℝ := fun t X =>
    deriv (fun r : ℝ => φ t (X + r • (fun i => velocityPrimitive b t a (X i)))) 0 +
      particleSource e b t a X * φ t X
  have hd (t : ℝ) (ht : 0 < t) : Integrable (D t) μ ∧ (∫ X, D t X ∂μ) = 0 :=
    hb.constant_spatial_integral ht.le ha hφ
  have hspace : HasIteratedIntegral μ D 0 := by
    have he : (fun t => ∫ X, D t X ∂μ) =ᵐ[positiveTime] (fun _ => (0 : ℝ)) :=
      ae_positiveTime.mono fun t ht => (hd t ht).2
    have hzero : Integrable (fun _ : ℝ => (0 : ℝ)) positiveTime := by simp
    refine ⟨ae_positiveTime.mono fun t ht => (hd t ht).1, hzero.congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_zero]
  have htotal := ((balance_test_time_integral e hφ).const_mul a).add hspace
  have he : balanceTerm e b (fun _ _ => a) φ =
      (fun t X => a * deriv (fun u => φ u X) t + D t X) := by
    funext t X
    unfold balanceTerm entropyIntegrand D
    rw [add_assoc]
  rw [he]
  simpa only [add_zero, mul_neg] using htotal

/-- Every feasible constant satisfies the weak equation for arbitrary
signed C¹ tests, without spatial flatness. -/
theorem PilotVelocity.constant_balance
    (hb : PilotVelocity I e b K L) (ha : a ∈ I)
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ) :
    TestedBalance (configurationLebesgue N e) e b (fun _ _ => a) φ := by
  have hh := hb.constant_balance_integral ha hφ
  refine ⟨hh.space, hh.time, ?_⟩
  change (∫ X, a * φ 0 X ∂configurationLebesgue N e) +
    (∫ t, (∫ X, balanceTerm e b (fun _ _ => a) φ t X ∂configurationLebesgue N e)
      ∂positiveTime) = 0
  rw [integral_const_mul, hh.value, add_neg_cancel]

/-- The entropy inequalities of a feasible constant are equalities for
all feasible comparison levels. -/
theorem PilotVelocity.constant_entropy_test
    (hb : PilotVelocity I e b K L) (ha : a ∈ I) (hk : k ∈ I)
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsEntropyTest 1 φ) :
    TestedInequality (configurationLebesgue N e) (fun _ _ => |a - k|)
      (kruzhkovFlux b (fun _ _ => a) k) (kruzhkovSource e b (fun _ _ => a) k) φ := by
  let μ := configurationLebesgue N e
  let v : ℝ → (Fin N → E) → ℝ := fun _ _ => a
  let D : ℝ → (Fin N → E) → ℝ := fun t X =>
    entropyIntegrand φ t X |a - k| (kruzhkovFlux b v k t X) (kruzhkovSource e b v k t X)
  have htest : IsBalanceTest φ := ⟨hφ.1, hφ.2.2⟩
  have he : D = (fun t X => entropySign a k *
      (balanceTerm e b v φ t X - balanceTerm e b (fun _ _ => k) φ t X)) := by
    funext t X
    exact entropy_integrand_as_balance e b v htest k t X
  have hh := ((hb.constant_balance_integral ha htest).sub
    (hb.constant_balance_integral hk htest)).const_mul (entropySign a k)
  have hD : HasIteratedIntegral μ D (-(|a - k| * (∫ X, φ 0 X ∂μ))) := by
    have hval (x : ℝ) : -(|a - k| * x) =
        entropySign a k * (-(a * x) - -(k * x)) := by
      rw [← entropySign_mul_diff a k]
      ring
    rw [he, hval]
    exact hh
  refine ⟨hD.space, hD.time, ?_⟩
  change 0 ≤ (∫ X, |a - k| * φ 0 X ∂μ) +
    (∫ t, (∫ X, D t X ∂μ) ∂positiveTime)
  apply le_of_eq
  rw [integral_const_mul, hD.value, add_neg_cancel]

/-- A realized entropy solution whenever the empirical initial data are
constant almost everywhere. All integrability, time continuity, weak
balance and entropy conditions are verified here. -/
theorem PilotVelocity.constant_solution [NeZero N]
    {s₀ : Law E → ℝ} (hb : PilotVelocity I e b K L) (ha : a ∈ I)
    (hdata : ∀ᵐ X ∂configurationLebesgue N e, s₀ (Law.empirical X) = a) :
    KruzhkovSolution (configurationLebesgue N e) I e s₀ b (fun _ _ => a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (measurable_const : Measurable (fun _ : ℝ × (Fin N → E) => a)).aestronglyMeasurable
  · constructor
    · intro t _ n
      let B := closedBall (0 : Fin N → E) (n : ℝ)
      let _ : IsFiniteMeasure ((configurationLebesgue N e).restrict B) := by
        constructor
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact configurationLebesgue_closedBall_lt_top N e (Nat.cast_nonneg n)
      exact integrable_const (μ := (configurationLebesgue N e).restrict B) a
    · intro t _ n
      simp only [sub_self, abs_zero, integral_zero]
      exact tendsto_const_nhds
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => ha
  · exact hdata.mono fun X hx => hx.symm
  · exact fun φ hφ => hb.constant_balance ha hφ
  · exact fun k hk φ hφ => hb.constant_entropy_test ha hk hφ

/-- Under uniform pointwise boundedness, the pilot has an actual entropy
solution. Every entropy solution selects the same realized equilibrium
at almost every configuration separately for every terminal time. The
last clause gives uniqueness of the responding level and trajectory. -/
theorem pointwise_pilot_with_existence
    [CompleteSpace E] [Nontrivial E] [NeZero d] [NeZero N]
    {lo hi R : ℝ} {s₀ : Law E → ℝ} {G : Law E → E → ℝ}
    (e : OrthonormalBasis (Fin d) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hbound : ∃ C : ℝ, ∀ m : Law E, ∀ y : E, ‖fderiv ℝ (G m) y‖ ≤ C)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) :
    (∀ m : Law E, s₀ m = 0) ∧
    KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b (fun _ _ => 0) ∧
    ∀ v : ℝ → (Fin N → E) → ℝ,
      KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v →
      ∀ T : ℝ, 0 < T → ∀ᵐ X ∂configurationLebesgue N e,
        v T X = 0 ∧ v T X ∈ Set.Ioo lo hi ∧
        ∃ Y : ℝ → Fin N → E, IsFrozenTrajectory b T X (v T X) Y ∧
          v T X = s₀ (Law.empirical (Y 0)) ∧
          ∀ r ∈ Set.Ioo lo hi, ∀ Z : ℝ → Fin N → E,
            IsFrozenTrajectory b T X r Z → r = s₀ (Law.empirical (Z 0)) →
            r = v T X ∧ Set.EqOn Z Y (Set.Icc 0 T) := by
  obtain ⟨C, hC⟩ := hbound
  have hG : IntrinsicBound G C :=
    ⟨(norm_nonneg _).trans (hC (Law.point (0 : E)) 0), hs.spatial, hC⟩
  have hz : ∀ m : Law E, s₀ m = 0 :=
    zero_of_pointwise_intrinsic_bound hs.linear hG hs.cutoff
  have hdata : ∀ᵐ X ∂configurationLebesgue N e, s₀ (Law.empirical X) = 0 :=
    Eventually.of_forall fun X => hz (Law.empirical X)
  refine ⟨hz, hb.constant_solution hI hdata, ?_⟩
  intro v hv
  exact empirical_nash_pointwise_realized e hI hs hG hb hv

end ConstantStates

end

end FE260


namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

section TwoLevelEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ} {e : OrthonormalBasis (Fin d) ℝ E}
  {lo hi K L t a k : ℝ} {b : ℝ → ℝ → E → E}

private theorem segment_between_levels (hk : k ∈ Set.Ioo lo hi)
    (ha : a ∈ Set.Ioo lo hi) : Set.uIcc k a ⊆ Set.Ioo lo hi := by
  intro u hu
  change min k a ≤ u ∧ u ≤ max k a at hu
  exact ⟨(lt_min hk.1 ha.1).trans_le hu.1, hu.2.trans_lt (max_lt hk.2 ha.2)⟩

private theorem VelocityControl.primitive_sub_eq [CompleteSpace E]
    (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (ht : 0 ≤ t)
    (hk : k ∈ Set.Ioo lo hi) (ha : a ∈ Set.Ioo lo hi) (y : E) :
    velocityPrimitive b t a y - velocityPrimitive b t k y = ∫ u in k..a, b t u y := by
  have h₁ : IntervalIntegrable (fun u => b t u y) volume (0 : ℝ) k :=
    ((hb.levels t ht y).mono (open_interval_segment hI hk)).intervalIntegrable
  have h₂ : IntervalIntegrable (fun u => b t u y) volume k a :=
    ((hb.levels t ht y).mono (segment_between_levels hk ha)).intervalIntegrable
  unfold velocityPrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, add_sub_cancel_left]

/-- Both bounds use the length of the interval between the states.
The spatial bound applies to the difference of primitives as a function
of position, including when the two states have opposite signs. -/
theorem VelocityControl.primitive_two_levels [CompleteSpace E]
    (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (ht : 0 ≤ t)
    (hk : k ∈ Set.Ioo lo hi) (ha : a ∈ Set.Ioo lo hi) :
    (∀ y, ‖velocityPrimitive b t a y - velocityPrimitive b t k y‖ ≤ K * |a - k|) ∧
    ∀ y z, ‖(velocityPrimitive b t a y - velocityPrimitive b t k y) -
      (velocityPrimitive b t a z - velocityPrimitive b t k z)‖ ≤
        L * |a - k| * ‖y - z‖ := by
  have hsub := segment_between_levels hk ha
  have hi' (y : E) : IntervalIntegrable (fun u => b t u y) volume k a :=
    ((hb.levels t ht y).mono hsub).intervalIntegrable
  constructor
  · intro y
    rw [hb.primitive_sub_eq hI ht hk ha]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u => b t u y) (a := k) (b := a)
      (fun u hu => hb.speed t ht u (hsub ⟨by linarith only [hu.1], hu.2⟩) y)
    simpa only [mul_comm] using hh
  · intro y z
    rw [hb.primitive_sub_eq hI ht hk ha, hb.primitive_sub_eq hI ht hk ha,
      ← intervalIntegral.integral_sub (hi' y) (hi' z)]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u => b t u y - b t u z) (a := k) (b := a)
      (fun u hu => hb.space t ht u (hsub ⟨by linarith only [hu.1], hu.2⟩) y z)
    calc
      _ ≤ L * ‖y - z‖ * |a - k| := by simpa only [mul_comm] using hh
      _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- Control the actual fixed-state divergence difference by differentiating
the difference of primitives along each coordinate. -/
theorem PilotVelocity.source_two_levels [CompleteSpace E]
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (ht : 0 ≤ t)
    (hk : k ∈ Set.Ioo lo hi) (ha : a ∈ Set.Ioo lo hi) (X : Fin N → E) :
    |particleSource e b t a X - particleSource e b t k X| ≤
      (N : ℝ) * (d : ℝ) * L * |a - k| := by
  have hspace := (hb.control.primitive_two_levels hI ht hk ha).2
  obtain ⟨_, _, hreg⟩ := hb.primitive_second
  have hd (y : E) (j : Fin d) (r : ℝ) (hr : r ∈ Set.Ioo lo hi) :
      DifferentiableAt ℝ (fun u : ℝ =>
        inner ℝ (e j) (velocityPrimitive b t r (y + u • e j))) 0 := by
    let A : E →L[ℝ] ℝ := innerSL ℝ (e j)
    have hf : Differentiable ℝ (fun z => A (velocityPrimitive b t r z)) :=
      A.differentiable.comp (hreg t ht r hr).1
    exact (line_fderiv_hasDerivAt hf y (e j) 0).differentiableAt
  calc
    _ ≤ (N : ℝ) * ((d : ℝ) * (L * |a - k|)) := by
      unfold particleSource
      rw [← Finset.sum_sub_distrib]
      apply abs_sum_fin_bound
      intro i
      unfold fixedStateDiv
      rw [← Finset.sum_sub_distrib]
      apply abs_sum_fin_bound
      intro j
      have he := ((hd (X i) j a ha).hasDerivAt.sub (hd (X i) j k hk).hasDerivAt).deriv
      have hbound := diagonal_deriv_bound
        (fun y => velocityPrimitive b t a y - velocityPrimitive b t k y)
        (mul_nonneg hb.control.lip_nonneg (abs_nonneg (a - k))) hspace
        (X i) (e j) (e.orthonormal.1 j)
      rw [← he]
      simp only [inner_sub_right] at hbound
      exact hbound
    _ = _ := by ring

end TwoLevelEstimates

section OneSidedBalance

/-- With orientation +1 this is twice the excess over k. With orientation
-1 it is twice the shortfall below k. -/
def sideDensity (σ k r : ℝ) : ℝ := |r - k| + σ * (r - k)

theorem sideDensity_lower (k r : ℝ) : sideDensity (-1) k r = lowerDensity k r := by
  simp only [sideDensity, lowerDensity, neg_one_mul, sub_eq_add_neg]

theorem sideDensity_upper (k r : ℝ) : sideDensity 1 k r = upperDensity k r := by
  simp only [sideDensity, upperDensity, one_mul]

theorem sideDensity_nonneg {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k r : ℝ) :
    0 ≤ sideDensity σ k r := by
  unfold sideDensity
  rcases hσ with rfl | rfl <;> linarith only [neg_le_abs (r - k), le_abs_self (r - k)]

theorem sideDensity_zero_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k r : ℝ) :
    sideDensity σ k r = 0 ↔ σ * (r - k) ≤ 0 := by
  have habs : |σ * (r - k)| = |r - k| := by
    have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [abs_mul, hs, one_mul]
  rw [sideDensity, ← habs]
  constructor
  · intro he
    linarith only [he, abs_nonneg (σ * (r - k))]
  · intro h
    rw [abs_of_nonpos h, neg_add_cancel]

private theorem sideDensity_lip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k r s : ℝ) :
    |sideDensity σ k r - sideDensity σ k s| ≤ 2 * |r - s| := by
  have h₁ := abs_add_le (r - s) (s - k)
  have h₂ := abs_add_le (s - r) (r - k)
  rw [show r - s + (s - k) = r - k by ring] at h₁
  rw [show s - r + (r - k) = s - k by ring, abs_sub_comm s r] at h₂
  have hd : abs (|r - k| - |s - k|) ≤ |r - s| :=
    abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
  have he : sideDensity σ k r - sideDensity σ k s =
      (|r - k| - |s - k|) + σ * (r - s) := by unfold sideDensity; ring
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  rw [he, two_mul]
  refine (abs_add_le _ _).trans (add_le_add hd ?_)
  exact le_of_eq (by rw [abs_mul, hs, one_mul])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ} {e : OrthonormalBasis (Fin d) ℝ E}
  {lo hi K L σ k : ℝ} {b : ℝ → ℝ → E → E} {v : ℝ → (Fin N → E) → ℝ}

def sideFlux (b : ℝ → ℝ → E → E) (v : ℝ → (Fin N → E) → ℝ)
    (σ k t : ℝ) (X : Fin N → E) : Fin N → E :=
  (entropySign (v t X) k + σ) •
    ((fun i => velocityPrimitive b t (v t X) (X i)) -
      (fun i => velocityPrimitive b t k (X i)))

def sideSource (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (v : ℝ → (Fin N → E) → ℝ) (σ k t : ℝ) (X : Fin N → E) : ℝ :=
  (entropySign (v t X) k + σ) *
    (particleSource e b t (v t X) X - particleSource e b t k X)

theorem PilotVelocity.side_bounds [CompleteSpace E]
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hk : k ∈ Set.Ioo lo hi)
    (hσ : σ = 1 ∨ σ = -1) {t : ℝ} (ht : 0 ≤ t) (X : Fin N → E)
    (hr : v t X ∈ Set.Ioo lo hi) :
    (∀ i, ‖sideFlux b v σ k t X i‖ ≤ K * sideDensity σ k (v t X)) ∧
    |sideSource e b v σ k t X| ≤ (N : ℝ) * (d : ℝ) * L * sideDensity σ k (v t X) := by
  have hid : sideDensity σ k (v t X) =
      (entropySign (v t X) k + σ) * (v t X - k) := by
    rw [add_mul, entropySign_mul_diff, sideDensity]
  have he : sideDensity σ k (v t X) =
      |entropySign (v t X) k + σ| * |v t X - k| := by
    rw [← abs_mul, ← hid, abs_of_nonneg (sideDensity_nonneg hσ k _)]
  rw [he]
  constructor
  · intro i
    rw [sideFlux, Pi.smul_apply, Pi.sub_apply, norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left
      ((hb.control.primitive_two_levels hI ht hk hr).1 (X i)) (abs_nonneg _)).trans ?_
    exact le_of_eq (by ring)
  · rw [sideSource, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hb.source_two_levels hI ht hk hr X)
      (abs_nonneg _)).trans ?_
    exact le_of_eq (by ring)

private theorem side_integrand_eq (e : OrthonormalBasis (Fin d) ℝ E)
    (b : ℝ → ℝ → E → E) (v : ℝ → (Fin N → E) → ℝ)
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ) (σ k t : ℝ) (X : Fin N → E) :
    entropyIntegrand φ t X (sideDensity σ k (v t X)) (sideFlux b v σ k t X)
      (sideSource e b v σ k t X) =
      entropyIntegrand φ t X |v t X - k| (kruzhkovFlux b v k t X)
        (kruzhkovSource e b v k t X) +
      σ * (balanceTerm e b v φ t X - balanceTerm e b (fun _ _ => k) φ t X) := by
  have hslice : ContDiff ℝ 1 (fun Z : Fin N → E => (t, Z)) := by fun_prop
  have hd : Differentiable ℝ (φ t) := (hφ.1.comp hslice).differentiable one_ne_zero
  rw [entropy_integrand_as_balance e b v hφ k t X, sideDensity, ← entropySign_mul_diff (v t X) k]
  unfold sideFlux sideSource balanceTerm entropyIntegrand
  simp only [line_deriv_eq_fderiv (φ t) hd, map_smul, map_sub, smul_eq_mul]
  ring

/-- The two signed tests have the exact one-dimensional currents used
in the ordered-pair argument. All three inequalities here concern
the fluxes appearing in the one-sided entropy inequality. -/
theorem PilotVelocity.side_interaction_signs [CompleteSpace E]
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) {t p q : ℝ} (ht : 0 ≤ t)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi)
    (X : Fin N → E) (hr : v t X ∈ Set.Ioo lo hi) (i : Fin N) (j : Fin d) :
    let l := sideDensity (-1) q (v t X)
    let u := sideDensity 1 p (v t X)
    let fl := inner ℝ (e j) (sideFlux b v (-1) q t X i)
    let fu := inner ℝ (e j) (sideFlux b v 1 p t X i)
    fl ≤ inner ℝ (e j) (b t q (X i)) * l ∧
      inner ℝ (e j) (b t p (X i)) * u ≤ fu ∧ l * fu - fl * u ≤ 0 := by
  let F := fun s => inner ℝ (e j) (velocityPrimitive b t s (X i))
  have hl : inner ℝ (e j) (sideFlux b v (-1) q t X i) =
      lowerCurrent F q (v t X) := by
    simp only [sideFlux, Pi.smul_apply, Pi.sub_apply, inner_smul_right,
      inner_sub_right, lowerCurrent, F]
    ring
  have hu : inner ℝ (e j) (sideFlux b v 1 p t X i) =
      upperCurrent F p (v t X) := by
    simp only [sideFlux, Pi.smul_apply, Pi.sub_apply, inner_smul_right,
      inner_sub_right, upperCurrent, F]
    ring
  simp only [hl, hu, sideDensity_lower, sideDensity_upper]
  exact (hb.coordinate_interaction_signs hI ht hp hq hr (X i) j).2.2

private theorem upper_clip_identity (F : ℝ → E) (p r : ℝ) :
    upperDensity p r = 2 * (max r p - p) ∧
    (entropySign r p + 1) • (F r - F p) = (2 : ℝ) • (F (max r p) - F p) := by
  rcases lt_trichotomy r p with h | h | h
  · rw [upperDensity, abs_of_neg (sub_neg.mpr h), max_eq_right h.le,
      entropySign, ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
    simp
  · subst r
    simp [upperDensity]
  · rw [upperDensity, abs_of_pos (sub_pos.mpr h), max_eq_left h.le,
      entropySign, ite_eq_left h]
    constructor
    · ring
    · rw [show (1 : ℝ) + 1 = 2 by norm_num]

private theorem upper_clip_distance (p r s : ℝ) :
    |max s p - max r p| ≤ |s - r| := by
  have h₁ : max s p ≤ |s - r| + max r p := by
    apply max_le
    · linarith only [le_abs_self (s - r), le_max_left r p]
    · exact (le_max_right _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have h₂ : max r p ≤ |s - r| + max s p := by
    apply max_le
    · linarith only [neg_le_abs (s - r), le_max_left s p]
    · exact (le_max_right _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- The upper current has a modulus in both space and state. Only the
speed and spatial Lipschitz bounds enter, even at a clipping level. -/
theorem VelocityControl.upper_flux_difference [CompleteSpace E]
    (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) {t p : ℝ} (ht : 0 ≤ t)
    (hp : p ∈ Set.Ioo lo hi) (X Y : Fin N → E)
    (hx : v t X ∈ Set.Ioo lo hi) (hy : v t Y ∈ Set.Ioo lo hi) (i : Fin N) :
    ‖sideFlux b v 1 p t Y i - sideFlux b v 1 p t X i‖ ≤
      2 * K * |v t Y - v t X| + L * ‖Y i - X i‖ * sideDensity 1 p (v t X) := by
  let r := v t X
  let s := v t Y
  let B := velocityPrimitive b t
  have hm (u : ℝ) (hu : u ∈ Set.Ioo lo hi) : max u p ∈ Set.Ioo lo hi :=
    ⟨hu.1.trans_le (le_max_left _ _), max_lt hu.2 hp.2⟩
  have he (Z : Fin N → E) : sideFlux b v 1 p t Z i =
      (2 : ℝ) • (B (max (v t Z) p) (Z i) - B p (Z i)) :=
    (upper_clip_identity (fun u => B u (Z i)) p (v t Z)).2
  have h₁ : ‖B (max s p) (Y i) - B (max r p) (Y i)‖ ≤ K * |s - r| :=
    ((hb.primitive_two_levels hI ht (hm r hx) (hm s hy)).1 (Y i)).trans
      (mul_le_mul_of_nonneg_left (upper_clip_distance p r s) hb.speed_nonneg)
  have h₂ : ‖(B (max r p) (Y i) - B p (Y i)) -
      (B (max r p) (X i) - B p (X i))‖ ≤ L * |max r p - p| * ‖Y i - X i‖ :=
    (hb.primitive_two_levels hI ht hp (hm r hx)).2 (Y i) (X i)
  have hsum : (B (max s p) (Y i) - B p (Y i)) - (B (max r p) (X i) - B p (X i)) =
      (B (max s p) (Y i) - B (max r p) (Y i)) +
        ((B (max r p) (Y i) - B p (Y i)) - (B (max r p) (X i) - B p (X i))) := by abel
  rw [he Y, he X, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg zero_le_two]
  change 2 * ‖(B (max s p) (Y i) - B p (Y i)) - (B (max r p) (X i) - B p (X i))‖ ≤
    2 * K * |s - r| + L * ‖Y i - X i‖ * sideDensity 1 p r
  rw [hsum, sideDensity_upper, (upper_clip_identity (fun u => B u (X i)) p r).1]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    zero_le_two).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (le_max_right r p))]
  exact le_of_eq (by ring)

private theorem scalar_pair_perturbation
    {l u w fl fu fw K δ D : ℝ} (hl : 0 ≤ l) (hdiag : l * fu - fl * u ≤ 0)
    (hfl : |fl| ≤ K * l) (huw : |u - w| ≤ 2 * δ)
    (hfw : |fw - fu| ≤ 2 * K * δ + D) :
    l * fw - fl * w ≤ l * (4 * K * δ + D) := by
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hfw) hl
  have h₂ : fl * (u - w) ≤ K * l * (2 * δ) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hfl huw (abs_nonneg _) ((abs_nonneg _).trans hfl)
  linarith only [hdiag, h₁, h₂]

/-- Control the boundary term of the ordered-pair test away from the
diagonal. Its positive error is bounded by a state translation error
and a term proportional to the spatial separation. -/
theorem PilotVelocity.side_off_diagonal [CompleteSpace E]
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) {t p q : ℝ} (ht : 0 ≤ t)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi)
    (X Y : Fin N → E) (hx : v t X ∈ Set.Ioo lo hi) (hy : v t Y ∈ Set.Ioo lo hi)
    (i : Fin N) (j : Fin d) :
    sideDensity (-1) q (v t X) * inner ℝ (e j) (sideFlux b v 1 p t Y i) -
      inner ℝ (e j) (sideFlux b v (-1) q t X i) * sideDensity 1 p (v t Y) ≤
    sideDensity (-1) q (v t X) * (4 * K * |v t Y - v t X| +
      L * ‖Y i - X i‖ * sideDensity 1 p (v t X)) := by
  have hproj (z : E) : |inner ℝ (e j) z| ≤ ‖z‖ := by
    have hh := abs_real_inner_le_norm (e j) z
    rw [e.orthonormal.1 j, one_mul] at hh
    exact hh
  have hdiag := (hb.side_interaction_signs (v := v) hI ht hp hq X hx i j).2.2
  have hfl := (hb.side_bounds (v := v) hI hq (σ := -1) (Or.inr rfl) ht X hx).1 i
  refine scalar_pair_perturbation (sideDensity_nonneg (σ := -1) (Or.inr rfl) q (v t X))
    hdiag ((hproj _).trans hfl) ?_ ?_
  · rw [abs_sub_comm]
    exact sideDensity_lip (σ := 1) (Or.inl rfl) p (v t Y) (v t X)
  · rw [← inner_sub_right]
    exact (hproj _).trans (hb.control.upper_flux_difference (v := v) hI ht hp X Y hx hy i)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private theorem configuration_const_integrableOn (N : ℕ)
    (e : OrthonormalBasis (Fin d) ℝ E) (c : ℝ) (n : ℕ) :
    IntegrableOn (fun _ : Fin N → E => c) (closedBall 0 (n : ℝ))
      (configurationLebesgue N e) := by
  let B := closedBall (0 : Fin N → E) (n : ℝ)
  let _ : IsFiniteMeasure ((configurationLebesgue N e).restrict B) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact configurationLebesgue_closedBall_lt_top N e (Nat.cast_nonneg n)
  exact integrable_const (μ := (configurationLebesgue N e).restrict B) c

/-- Both positive and negative parts preserve local L¹ continuity, even
when the constant k is nonzero and the whole space has infinite volume. -/
theorem TimeContinuousLocalL1.side
    (hv : TimeContinuousLocalL1 (configurationLebesgue N e) v)
    (hσ : σ = 1 ∨ σ = -1) (k : ℝ) :
    TimeContinuousLocalL1 (configurationLebesgue N e)
      (fun t X => sideDensity σ k (v t X)) := by
  constructor
  · intro t ht n
    let ν := (configurationLebesgue N e).restrict (closedBall 0 (n : ℝ))
    have h₁ : Integrable (v t) ν := hv.integrable t ht n
    have h₂ : Integrable (fun _ => k) ν := configuration_const_integrableOn N e k n
    have hi : Integrable (fun X => v t X - k) ν := h₁.sub h₂
    have hab : Integrable (fun X => |v t X - k|) ν := by
      simpa only [Real.norm_eq_abs] using hi.norm
    exact hab.add (hi.const_mul σ)
  · intro t ht n
    let ν := (configurationLebesgue N e).restrict (closedBall 0 (n : ℝ))
    have hlim : Tendsto (fun u : ℝ => 2 * (∫ X, |v u X - v t X| ∂ν))
        (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 0) := by
      simpa only [mul_zero] using (hv.converges t ht n).const_mul (2 : ℝ)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (Iio_mem_nhds hε)] with u hu hsmall
    have h₁ : Integrable (v u) ν := hv.integrable u hu n
    have h₂ : Integrable (v t) ν := hv.integrable t ht n
    have hi : Integrable (fun X => |v u X - v t X|) ν := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (h₁.sub h₂).norm
    change 2 * (∫ X, |v u X - v t X| ∂ν) < ε at hsmall
    change dist (∫ X, |sideDensity σ k (v u X) - sideDensity σ k (v t X)| ∂ν) 0 < ε
    have hp : 0 ≤ ∫ X, |sideDensity σ k (v u X) - sideDensity σ k (v t X)| ∂ν :=
      integral_nonneg fun _ => abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
    rw [← integral_const_mul] at hsmall
    exact lt_of_le_of_lt (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (hi.const_mul (2 : ℝ))
      (Eventually.of_forall fun X => sideDensity_lip hσ k (v u X) (v t X))) hsmall

variable [ProperSpace E]

/-- Local integrability suffices for multiplying a time slice by a
balance test. The radius of the supporting ball comes from the test. -/
theorem balance_test_mul_integrable {μ : Measure (Fin N → E)}
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ)
    {t : ℝ} (ht : 0 ≤ t) {g : (Fin N → E) → ℝ}
    (hg : ∀ n : ℕ, IntegrableOn g (closedBall 0 (n : ℝ)) μ) :
    Integrable (fun X => g X * φ t X) μ := by
  obtain ⟨R, _, hout⟩ := hφ.2
  obtain ⟨n, hn⟩ := exists_nat_gt R
  let B := closedBall (0 : Fin N → E) (n : ℝ)
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hc : Continuous (φ t) := hφ.1.continuous.comp
    (show Continuous (fun X : Fin N → E => (t, X)) from continuous_const.prodMk continuous_id)
  have hne : B.Nonempty := ⟨0, mem_closedBall_self (Nat.cast_nonneg n)⟩
  have hcompact : IsCompact B := isCompact_closedBall _ _
  obtain ⟨z, _, hmax⟩ := hcompact.exists_isMaxOn hne hc.norm.continuousOn
  have hi : Integrable g (μ.restrict B) := hg n
  have hprod : IntegrableOn (fun X => g X * φ t X) B μ := by
    refine (hi.norm.const_mul ‖φ t z‖).mono'
      (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hB] with X hX
    change ‖g X * φ t X‖ ≤ ‖φ t z‖ * ‖g X‖
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hmax hX) (norm_nonneg _)
  have he : B.indicator (fun X => g X * φ t X) = (fun X => g X * φ t X) := by
    funext X
    by_cases hX : X ∈ B
    · exact Set.indicator_of_mem hX _
    have hex : ∃ i, R ≤ ‖X i‖ := by
      by_contra h
      apply hX
      rw [show B = closedBall (0 : Fin N → E) (n : ℝ) from rfl, mem_closedBall,
        dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr
      intro i
      have hlt : ‖X i‖ < R := lt_of_not_ge fun hi => h ⟨i, hi⟩
      exact hlt.le.trans hn.le
    rw [Set.indicator_of_notMem hX, hout t ht X (Or.inr hex), mul_zero]
  have hh := (integrable_indicator_iff hB).mpr hprod
  rw [he] at hh
  exact hh

private theorem side_trace_integral
    (hv : TimeContinuousLocalL1 (configurationLebesgue N e) v)
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ) (σ k : ℝ) :
    (∫ X, sideDensity σ k (v 0 X) * φ 0 X ∂configurationLebesgue N e) =
      (∫ X, |v 0 X - k| * φ 0 X ∂configurationLebesgue N e) +
      σ * ((∫ X, v 0 X * φ 0 X ∂configurationLebesgue N e) -
        k * (∫ X, φ 0 X ∂configurationLebesgue N e)) := by
  let μ := configurationLebesgue N e
  have hv₀ := hv.integrable 0 le_rfl
  have hk := configuration_const_integrableOn N e k
  have hab (n : ℕ) : IntegrableOn (fun X => |v 0 X - k|) (closedBall 0 (n : ℝ)) μ := by
    let ν := μ.restrict (closedBall 0 (n : ℝ))
    have h₁ : Integrable (v 0) ν := hv₀ n
    have h₂ : Integrable (fun _ => k) ν := hk n
    change Integrable _ ν
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (h₁.sub h₂).norm
  have h₁ := balance_test_mul_integrable hφ (t := 0) le_rfl hab
  have h₂ := balance_test_mul_integrable hφ (t := 0) le_rfl hv₀
  have h₃ := balance_test_mul_integrable hφ (t := 0) le_rfl hk
  have he : (fun X => sideDensity σ k (v 0 X) * φ 0 X) =
      (fun X => |v 0 X - k| * φ 0 X + σ * (v 0 X * φ 0 X - k * φ 0 X)) := by
    funext X
    unfold sideDensity
    ring
  have hi : Integrable (fun X => v 0 X * φ 0 X - k * φ 0 X) μ := h₂.sub h₃
  rw [he, integral_add h₁ (hi.const_mul σ), integral_const_mul,
    integral_sub h₂ h₃, integral_const_mul]

variable [NeZero N] {s₀ : Law E → ℝ}

set_option maxHeartbeats 600000 in
/-- The one-sided inequalities include the initial boundary term. Their
derivation uses the two signed balance identities with coefficients σ
and -σ and the original entropy inequality with coefficient one. -/
theorem KruzhkovSolution.side_inequality
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hk : k ∈ Set.Ioo lo hi) (σ : ℝ)
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsEntropyTest 1 φ) :
    TestedInequality (configurationLebesgue N e) (fun t X => sideDensity σ k (v t X))
      (sideFlux b v σ k) (sideSource e b v σ k) φ := by
  let μ := configurationLebesgue N e
  let H := fun t X => entropyIntegrand φ t X |v t X - k|
    (kruzhkovFlux b v k t X) (kruzhkovSource e b v k t X)
  let J := ∫ t, (∫ X, H t X ∂μ) ∂positiveTime
  let A := ∫ X, v 0 X * φ 0 X ∂μ
  let B := ∫ X, φ 0 X ∂μ
  let C := ∫ X, |v 0 X - k| * φ 0 X ∂μ
  have htest : IsBalanceTest φ := ⟨hφ.1, hφ.2.2⟩
  have hw := hv.weak φ htest
  have hbal : HasIteratedIntegral μ (balanceTerm e b v φ) (-A) := by
    refine ⟨hw.1, hw.2.1, ?_⟩
    have hh : A + (∫ t, (∫ X, balanceTerm e b v φ t X ∂μ) ∂positiveTime) = 0 := hw.2.2
    linarith only [hh]
  have hconst : HasIteratedIntegral μ (balanceTerm e b (fun _ _ => k) φ) (-(k * B)) :=
    hb.constant_balance_integral hk htest
  have he := hv.entropy k hk φ hφ
  have hH : HasIteratedIntegral μ H J := ⟨he.1, he.2.1, rfl⟩
  have hpos : 0 ≤ C + J := he.2.2
  let D := fun t X => entropyIntegrand φ t X (sideDensity σ k (v t X))
    (sideFlux b v σ k t X) (sideSource e b v σ k t X)
  have hD : HasIteratedIntegral μ D (J + σ * (-A - -(k * B))) := by
    have heq : D = (fun t X => H t X +
        σ * (balanceTerm e b v φ t X - balanceTerm e b (fun _ _ => k) φ t X)) := by
      funext t X
      exact side_integrand_eq e b v htest σ k t X
    rw [heq]
    exact hH.add ((hbal.sub hconst).const_mul σ)
  refine ⟨hD.space, hD.time, ?_⟩
  change 0 ≤ (∫ X, sideDensity σ k (v 0 X) * φ 0 X ∂configurationLebesgue N e) +
    (∫ t, (∫ X, D t X ∂μ) ∂positiveTime)
  rw [side_trace_integral hv.time htest σ k, hD.value]
  change 0 ≤ C + σ * (A - k * B) + (J + σ * (-A - -(k * B)))
  linarith only [hpos]

/-- Propagate either a lower or an upper bound through every time slice.
The only entropy level used is the proposed bound k. -/
theorem KruzhkovSolution.side_bound_slice
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hk : k ∈ Set.Ioo lo hi) (hσ : σ = 1 ∨ σ = -1)
    (hdata : ∀ᵐ X ∂configurationLebesgue N e, σ * (s₀ (Law.empirical X) - k) ≤ 0)
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ X ∂configurationLebesgue N e, σ * (v T X - k) ≤ 0 := by
  have hstart : ∀ᵐ X ∂configurationLebesgue N e, σ * (v 0 X - k) ≤ 0 := by
    refine (hv.initial.and hdata).mono fun X hx => ?_
    rw [hx.1]
    exact hx.2
  rcases hT.eq_or_lt with h | h
  · rw [← h]
    exact hstart
  let w := fun t X => sideDensity σ k (v t X)
  have hw : TimeContinuousLocalL1 (configurationLebesgue N e) w := hv.time.side hσ k
  have hzero : ∀ᵐ X ∂configurationLebesgue N e, w 0 X = 0 :=
    hstart.mono fun X hx => (sideDensity_zero_iff hσ k _).mpr hx
  have habs (t : ℝ) (X : Fin N → E) : |w t X| = w t X :=
    abs_of_nonneg (sideDensity_nonneg hσ k _)
  have hz : ∀ᵐ X ∂configurationLebesgue N e, w T X = 0 := by
    refine zero_slice_of_zero_level_balance (K := K) (c := (N : ℝ) * (d : ℝ) * L)
      (k := 1) hw hzero (sideFlux b v σ k) (sideSource e b v σ k)
      ?_ ?_ oneSidedSquare_cutoff T h
    · refine (ae_positiveTime.and hv.values).mono fun t ht => ht.2.mono fun X hX => ?_
      have hh := hb.side_bounds (v := v) hI hk hσ ht.1.le X hX
      rw [habs]
      exact ⟨hh.1, (le_abs_self _).trans hh.2⟩
    · intro φ hφ
      simp only [habs]
      exact hv.side_inequality hb hk σ hφ
  exact hz.mono fun X hx => (sideDensity_zero_iff hσ k _).mp hx

/-- The Kružkov solution preserves every feasible closed interval
containing the initial data almost everywhere. -/
theorem KruzhkovSolution.range_slice
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {p q : ℝ} (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi)
    (hdata : ∀ᵐ X ∂configurationLebesgue N e, s₀ (Law.empirical X) ∈ Set.Icc p q)
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ X ∂configurationLebesgue N e, v T X ∈ Set.Icc p q := by
  have h₁ := hv.side_bound_slice hI hb hp (σ := -1) (Or.inr rfl)
    (hdata.mono fun X hx => by linarith only [hx.1]) T hT
  have h₂ := hv.side_bound_slice hI hb hq (σ := 1) (Or.inl rfl)
    (hdata.mono fun X hx => by linarith only [hx.2]) T hT
  refine (h₁.and h₂).mono fun X hx => ?_
  exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

variable {G : Law E → E → ℝ} {R : ℝ}

/-- Compact support and continuity of a fixed empirical lift provide a
closed interval inside the open state interval. Its endpoints do not
depend on the time horizon. -/
theorem PilotInitial.empirical_interval
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (n : ℕ) [NeZero n] :
    ∃ p q : ℝ, p ∈ Set.Ioo lo hi ∧ q ∈ Set.Ioo lo hi ∧
      (0 : ℝ) ∈ Set.Icc p q ∧ ∀ X : Fin n → E, s₀ (Law.empirical X) ∈ Set.Icc p q := by
  let A := (n : ℝ) * R ^ 2 + 1
  let B := closedBall (0 : Fin n → E) A
  let f := fun X : Fin n → E => s₀ (Law.empirical X)
  have hc : Continuous f := (hs.empirical n).1.continuous
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) zero_le_one
  have hB : IsCompact B := isCompact_closedBall _ _
  have hne : B.Nonempty := ⟨0, mem_closedBall_self hA⟩
  obtain ⟨P, _, hmin⟩ := hB.exists_isMinOn hne hc.continuousOn
  obtain ⟨Q, _, hmax⟩ := hB.exists_isMaxOn hne hc.continuousOn
  have hP : f P ∈ Set.Ioo lo hi := hs.range _
  have hQ : f Q ∈ Set.Ioo lo hi := hs.range _
  have hz : (0 : ℝ) ∈ Set.Icc (min 0 (f P)) (max 0 (f Q)) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  refine ⟨min 0 (f P), max 0 (f Q), ⟨lt_min hI.1 hP.1, (min_le_left _ _).trans_lt hI.2⟩,
    ⟨hI.1.trans_le (le_max_left _ _), max_lt hI.2 hQ.2⟩, hz, ?_⟩
  intro X
  by_cases hX : X ∈ B
  · exact ⟨(min_le_right _ _).trans (hmin hX), (hmax hX).trans (le_max_right _ _)⟩
  · have hbig : R ^ 2 < (Law.empirical X).moment := by
      apply lt_of_not_ge
      intro hm
      apply hX
      exact mem_closedBall.mpr (by rw [dist_zero_right]; exact empirical_norm_bound X hm)
    rw [hs.cutoff _ hbig]
    exact hz

/-- One compact interval works for both the empirical lift and every
time slice. This does not use any bound on the intrinsic derivative. -/
theorem KruzhkovSolution.compact_range
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) :
    ∃ p q : ℝ, p ∈ Set.Ioo lo hi ∧ q ∈ Set.Ioo lo hi ∧
      (0 : ℝ) ∈ Set.Icc p q ∧
      (∀ X : Fin N → E, s₀ (Law.empirical X) ∈ Set.Icc p q) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ᵐ X ∂configurationLebesgue N e, v T X ∈ Set.Icc p q := by
  obtain ⟨p, q, hp, hq, hz, hdata⟩ := hs.empirical_interval hI N
  exact ⟨p, q, hp, hq, hz, hdata,
    hv.range_slice hI hb hp hq (Eventually.of_forall hdata)⟩

theorem KruzhkovSolution.feasible_slice
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ X ∂configurationLebesgue N e, v T X ∈ Set.Ioo lo hi := by
  obtain ⟨_, _, hp, hq, _, _, hall⟩ := hv.compact_range hI hs hb
  exact (hall T hT).mono fun _ hx => ⟨hp.1.trans_le hx.1, hx.2.trans_lt hq.2⟩

/-- Failure persists on each slice of a nonempty open interval. The
exceptional sets in configuration space are allowed to depend on time. -/
theorem KruzhkovSolution.mismatch_each_slice
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {T H : ℝ} (ht : T ∈ Set.Ioo (0 : ℝ) H)
    (hm : 0 < configurationLebesgue N e
      {X | FrozenMismatch (Set.Ioo lo hi) s₀ b T X (v T X)}) :
    ∃ U : ℝ, T < U ∧ U ≤ H ∧ ∀ t ∈ Set.Ico T U, 0 < configurationLebesgue N e
      {X | FrozenMismatch (Set.Ioo lo hi) s₀ b t X (v t X)} := by
  obtain ⟨U, hU, hUH, hnone, _⟩ := hv.mismatch_interval hs hb ht hm
  refine ⟨U, hU, hUH, ?_⟩
  intro t htu
  rcases htu.1.eq_or_lt with he | hlt
  · rw [← he]
    exact hm
  have ht0 := (ht.1.trans hlt).le
  apply pos_iff_ne_zero.mpr
  intro hz
  have hg : ∀ᵐ X ∂configurationLebesgue N e,
      ¬FrozenMismatch (Set.Ioo lo hi) s₀ b t X (v t X) := by
    apply ae_iff.mpr
    refine measure_mono_null ?_ hz
    intro X hx
    exact Classical.byContradiction hx
  apply hnone t ⟨hlt, htu.2⟩
  refine ((hv.feasible_slice hI hs hb t ht0).and hg).mono fun X hx => ?_
  by_contra hnot
  apply hx.2
  refine ⟨hx.1, hb.exists_frozen_trajectory hx.1 ht0 X, ?_⟩
  intro Y hY he
  exact hnot ⟨Y, hY, he⟩

end OneSidedBalance

/-- The same primitives work for every indicated empirical size. The
time interval may depend on the solution and empirical size. Each bad
slice has positive configuration measure, and the mismatch is evaluated
at feasible trials with actual frozen trajectories. -/
theorem higher_dimension_L2_interval_obstruction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [ProperSpace E] {d : ℕ} [NeZero d] {lo hi : ℝ}
    (e : OrthonormalBasis (Fin d) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi) :
    ∃ s₀ : Law E → ℝ, ∃ G : Law E → E → ℝ, ∃ b : ℝ → ℝ → E → E,
      ∃ R B K L : ℝ,
      PilotInitial (Set.Ioo lo hi) s₀ G R ∧ IntrinsicL2Bound G B ∧
      PilotVelocity (Set.Ioo lo hi) e b K L ∧
      ∀ (N : ℕ) [NeZero N], 1 < d * N → ∀ v : ℝ → (Fin N → E) → ℝ,
        KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v →
        ∃ T U : ℝ, 0 < T ∧ T < U ∧ U ≤ 2 ∧
          ∀ t ∈ Set.Ico T U, 0 < configurationLebesgue N e
            {X | FrozenMismatch (Set.Ioo lo hi) s₀ b t X (v t X)} := by
  obtain ⟨s₀, G, b, R, B, K, L, hs, hG, hb, hobs⟩ :=
    higher_dimension_L2_obstruction e hI
  refine ⟨s₀, G, b, R, B, K, L, hs, hG, hb, ?_⟩
  intro N hN hdim v hv
  obtain ⟨T, ht, hbad⟩ := hobs N hdim v hv
  obtain ⟨U, hu, hu₂, hall⟩ := hv.mismatch_each_slice hI hs hb ht hbad
  exact ⟨T, U, ht.1, hu, hu₂, hall⟩

end

end FE260



namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

section OrderedTrace

/-- Almost every observed pair of real values has positive measure in
each of its neighborhoods. The countable intersection uses rational
rectangles and works even for functions given only up to null sets. -/
private theorem ae_pair_neighborhood {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ) :
    ∀ᵐ x ∂μ, ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      0 < μ {y | |f y - f x| < δ ∧ |g y - g x| < ε} := by
  let A := fun a b c d : ℚ => {x : X |
    f x ∈ Set.Ioo (a : ℝ) b ∧ g x ∈ Set.Ioo (c : ℝ) d}
  have hall : ∀ᵐ x ∂μ, ∀ a b c d : ℚ, x ∈ A a b c d → 0 < μ (A a b c d) := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
      ae_all_iff.mpr fun c => ae_all_iff.mpr fun d => ?_
    by_cases h : μ (A a b c d) = 0
    · apply ae_iff.mpr
      refine measure_mono_null ?_ h
      intro x hx
      by_contra hn
      exact hx fun h' => (hn h').elim
    · exact Eventually.of_forall fun _ _ => pos_iff_ne_zero.mpr h
  refine hall.mono fun x hx δ ε hδ hε => ?_
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_self (f x) hδ)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (lt_add_of_pos_right (f x) hδ)
  obtain ⟨c, hc, hc'⟩ := exists_rat_btwn (sub_lt_self (g x) hε)
  obtain ⟨d, hd, hd'⟩ := exists_rat_btwn (lt_add_of_pos_right (g x) hε)
  refine (hx a b c d ⟨⟨ha', hb⟩, hc', hd⟩).trans_le (measure_mono ?_)
  intro y hy
  have hf : f y ∈ Set.Ioo (a : ℝ) b := hy.1
  have hg : g y ∈ Set.Ioo (c : ℝ) d := hy.2
  exact ⟨abs_lt.mpr ⟨by linarith only [ha, hf.1], by linarith only [hb', hf.2]⟩,
    abs_lt.mpr ⟨by linarith only [hc, hg.1], by linarith only [hd', hg.2]⟩⟩

private theorem left_trace_times {T : ℝ} (hT : 0 < T) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂positiveTime, t < T → P t) :
    ∃ τ : ℕ → ℝ, (∀ n, τ n ∈ Set.Ioo (0 : ℝ) T) ∧
      Tendsto τ atTop (𝓝 T) ∧ ∀ n, P (τ n) := by
  let a := fun n => max 0 (T - traceRadius n)
  have ha (n : ℕ) : a n < T := max_lt hT (sub_lt_self T (traceRadius_pos n))
  have hchoice (n : ℕ) : ∃ t ∈ Set.Ioo (a n) T, P t := by
    have hsub : Set.Ioo (a n) T ⊆ Set.Ioi (0 : ℝ) :=
      fun _ ht => (le_max_left _ _).trans_lt ht.1
    have hvol : positiveTime (Set.Ioo (a n) T) ≠ 0 := by
      rw [positiveTime, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left hsub, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (ha n))).ne'
    obtain ⟨t, ht, hp⟩ := exists_mem_of_ae_property hvol hP
    exact ⟨t, ht, hp ht.2⟩
  let τ : ℕ → ℝ := fun n => (hchoice n).choose
  have ht (n : ℕ) : τ n ∈ Set.Ioo (a n) T := (hchoice n).choose_spec.1
  refine ⟨τ, fun n => ⟨(le_max_left _ _).trans_lt (ht n).1, (ht n).2⟩, ?_,
    fun n => (hchoice n).choose_spec.2⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_traceRadius_lt hε] with n hn
  have hlow : T - traceRadius n < τ n := (le_max_right _ _).trans_lt (ht n).1
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (ht n).2)]
  linarith only [hlow, hn]

/-- An open set of values excluded for almost every earlier time stays
excluded on the terminal slice wherever the continuous weight is positive. -/
private theorem TimeContinuousLocalL1.avoid_open_at_end
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {v : ℝ → X → ℝ} (hv : TimeContinuousLocalL1 μ v)
    {T : ℝ} (hT : 0 < T) (W : ℝ → X → ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hc : ∀ x, ContinuousWithinAt (fun t => W t x) (Set.Icc 0 T) T)
    (h : ∀ᵐ t ∂positiveTime, t < T →
      ∀ᵐ x ∂μ, 0 < W t x → v t x ∉ U) :
    ∀ᵐ x ∂μ, 0 < W T x → v T x ∉ U := by
  obtain ⟨τ, ht, hlim, hgood⟩ := left_trace_times hT h
  have hsub := hv.pointwise_nonnegative_subsequence hT.le (fun n => (ht n).1.le) hlim
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < W (τ n) x → v (τ n) x ∉ U :=
    ae_all_iff.mpr hgood
  have hτ : Tendsto τ atTop (𝓝[Set.Icc (0 : ℝ) T] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩
    exact Eventually.of_forall fun n => ⟨(ht n).1.le, (ht n).2.le⟩
  refine (hsub.and hall).mono fun x hx hw hm => ?_
  obtain ⟨σ, hσ, hs⟩ := hx.1
  have hW : Tendsto (fun t => W t x) (𝓝[Set.Icc (0 : ℝ) T] T) (𝓝 (W T x)) := hc x
  have hpos : ∀ᶠ n in atTop, 0 < W (τ (σ n)) x :=
    (hW.comp (hτ.comp hσ)).eventually (Ioi_mem_nhds hw)
  have hmem : ∀ᶠ n in atTop, v (τ (σ n)) x ∈ U :=
    hs.eventually (hU.mem_nhds hm)
  obtain ⟨n, hn, hn'⟩ := (hpos.and hmem).exists
  exact hx.2 (σ n) hn hn'

end OrderedTrace

section OrderedIntegrals

/-- Integrability and a lower bound for the spacetime action of a test
in two spatial variables. -/
structure PairActionBound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D : ℝ → X → X → ℝ) (B : ℝ) : Prop where
  inner : ∀ᵐ t ∂positiveTime, ∀ᵐ x ∂μ, Integrable (D t x) μ
  outer : ∀ᵐ t ∂positiveTime, Integrable (fun x => ∫ y, D t x y ∂μ) μ
  time : Integrable (fun t => ∫ x, (∫ y, D t x y ∂μ) ∂μ) positiveTime
  bound : B ≤ ∫ t, (∫ x, (∫ y, D t x y ∂μ) ∂μ) ∂positiveTime

/-- Strict negativity on every pair of points of a set excludes that
set up to a null set. The two nested exceptional sets need no symmetry. -/
private theorem PairActionBound.exclude
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : ℝ → X → X → ℝ}
    (h : PairActionBound μ D 0) (P : ℝ → X → Prop)
    (hs : ∀ᵐ t ∂positiveTime, ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      D t x y ≤ 0 ∧ (P t x → P t y → D t x y < 0)) :
    ∀ᵐ t ∂positiveTime, ∀ᵐ x ∂μ, ¬P t x := by
  have ht : ∀ᵐ t ∂positiveTime, (∫ x, (∫ y, D t x y ∂μ) ∂μ) ≤ 0 := by
    refine hs.mono fun t hh => integral_nonpos_of_ae (hh.mono fun x hx => ?_)
    exact integral_nonpos_of_ae (hx.mono fun y hy => hy.1)
  have hz := ae_zero_of_nonpos_integral h.time ht h.bound
  filter_upwards [h.inner, h.outer, hs, hz] with t hi ho hd he
  have hn : ∀ᵐ x ∂μ, (∫ y, D t x y ∂μ) ≤ 0 :=
    hd.mono fun x hx => integral_nonpos_of_ae (hx.mono fun y hy => hy.1)
  have hx0 := ae_zero_of_nonpos_integral ho hn he.symm.le
  by_contra hbad
  apply hbad
  filter_upwards [hi, hd, hx0] with x hix hdx hex
  intro hp
  have hy0 := ae_zero_of_nonpos_integral hix (hdx.mono fun y hy => hy.1) hex.symm.le
  apply hbad
  exact (hdx.and hy0).mono fun y hy hpy => (hy.1.2 hp hpy).ne hy.2

/-- Spatial and temporal derivative terms of a squared positive part
with argument h + s z, where s' = L s and the moving boundary has
velocity V. The density and current are w and f. -/
def rampAction (L h s z V w f : ℝ) : ℝ :=
  2 * max (h + s * z) 0 * s * ((L * z - V) * w + f)

private theorem rampAction_bound {L h s z V w f : ℝ}
    (hL : 0 ≤ L) (hh : 0 ≤ h) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hf : f ≤ (V + L * |z|) * w) :
    rampAction L h s z V w f ≤ 4 * L * oneSidedSquare (h + s * z) * w := by
  let m := max (h + s * z) 0
  have hm : 0 ≤ m := le_max_right _ _
  have hm2 : oneSidedSquare (h + s * z) = m * m := by
    rcases le_total (h + s * z) 0 with ha | ha
    · simp [m, oneSidedSquare, max_eq_right ha]
    · simp [m, oneSidedSquare, max_eq_left ha]
  have hz : s * (L * z + L * |z|) ≤ 2 * L * m := by
    rcases le_total z 0 with hz | hz
    · rw [abs_of_nonpos hz, mul_neg, add_neg_cancel, mul_zero]
      exact mul_nonneg (mul_nonneg zero_le_two hL) hm
    · rw [abs_of_nonneg hz]
      have hle : s * z ≤ m := (le_add_of_nonneg_left hh).trans (le_max_left _ _)
      linarith only [mul_le_mul_of_nonneg_left hle hL]
  have hpre : (L * z - V) * w + f ≤ (L * z + L * |z|) * w := by
    linarith only [hf]
  calc
    _ ≤ 2 * m * s * ((L * z + L * |z|) * w) :=
      mul_le_mul_of_nonneg_left hpre (mul_nonneg (mul_nonneg zero_le_two hm) hs)
    _ = (2 * m * w) * (s * (L * z + L * |z|)) := by ring
    _ ≤ (2 * m * w) * (2 * L * m) :=
      mul_le_mul_of_nonneg_left hz (mul_nonneg (mul_nonneg zero_le_two hm) hw)
    _ = _ := by rw [hm2]; ring

private theorem ramp_nonneg (z : ℝ) : 0 ≤ oneSidedSquare z :=
  oneSidedSquare_cutoff.nonneg z

private theorem pair_damping {L l u a b f g : ℝ}
    (hl : 0 ≤ l) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : f ≤ 4 * L * a * l) (hg : g ≤ 4 * L * b * u) :
    (2 * L - (10 * L + 1)) * (a * b * (l * u)) + f * (b * u) + g * (a * l) ≤
      -(a * b * (l * u)) := by
  linarith only [mul_le_mul_of_nonneg_right hf (mul_nonneg hb hu),
    mul_le_mul_of_nonneg_right hg (mul_nonneg ha hl)]

end OrderedIntegrals

namespace OrderedScalar

abbrev Config (E : Type*) := Fin 1 → E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coord (e : OrthonormalBasis (Fin 1) ℝ E) (X : Config E) : ℝ :=
  inner ℝ (e 0) (X 0)

private theorem coord_distance (e : OrthonormalBasis (Fin 1) ℝ E) (X Y : Config E) :
    dist X Y = |coord e X - coord e Y| := by
  let Z := X - Y
  have hn : ‖Z‖ = ‖Z 0‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg Z)).mp le_rfl 0)
    intro i
    exact le_of_eq (congrArg (fun j => ‖Z j‖) (Subsingleton.elim i 0))
  have hh := congrArg (fun y : E => ‖y‖) (one_axis_representation e 0 (Z 0))
  change ‖Z 0‖ = ‖inner ℝ (e 0) (Z 0) • e 0‖ at hh
  rw [norm_smul, Real.norm_eq_abs, e.orthonormal.1 0, mul_one] at hh
  rw [dist_eq_norm]
  change ‖Z‖ = _
  rw [hn, hh]
  simp only [Z, coord, Pi.sub_apply, inner_sub_right]

def speed (e : OrthonormalBasis (Fin 1) ℝ E) (b : ℝ → ℝ → E → E)
    (t r : ℝ) (X : Config E) : ℝ := inner ℝ (e 0) (b t r (X 0))

def current (e : OrthonormalBasis (Fin 1) ℝ E) (b : ℝ → ℝ → E → E)
    (v : ℝ → Config E → ℝ) (σ k t : ℝ) (X : Config E) : ℝ :=
  inner ℝ (e 0) (sideFlux b v σ k t X 0)

/-- Evaluate the lower entropy at the left point and the upper entropy
at the right point, using also the reflected half of the square. -/
def sorted (e : OrthonormalBasis (Fin 1) ℝ E)
    (f : Config E → Config E → ℝ) (X Y : Config E) : ℝ :=
  if coord e X ≤ coord e Y then f X Y else f Y X

def pairStart (e : OrthonormalBasis (Fin 1) ℝ E) (f : Config E → ℝ)
    (p q h : ℝ) (A B : ℝ → Config E) (X Y : Config E) : ℝ :=
  oneSidedSquare (h + (coord e X - coord e (A 0))) *
    oneSidedSquare (h + (coord e (B 0) - coord e Y)) *
    (sideDensity (-1) q (f X) * sideDensity 1 p (f Y))

/-- The two factor derivatives of the test, with the two sources bounded
above by 2L times the density. The terminal cutoff is (T-t)². Its
nonpositive derivative has been discarded in this upper estimate. -/
def pairCore (e : OrthonormalBasis (Fin 1) ℝ E) (b : ℝ → ℝ → E → E)
    (v : ℝ → Config E → ℝ) (L c p q h : ℝ) (A B : ℝ → Config E)
    (t : ℝ) (X Y : Config E) : ℝ :=
  let s := Real.exp (L * t)
  let z := coord e X - coord e (A t)
  let w := coord e (B t) - coord e Y
  let a := oneSidedSquare (h + s * z)
  let d := oneSidedSquare (h + s * w)
  let l := sideDensity (-1) q (v t X)
  let u := sideDensity 1 p (v t Y)
  (2 * L - c) * (a * d * (l * u)) +
    rampAction L h s z (speed e b t q (A t)) l (current e b v (-1) q t X) * (d * u) +
    rampAction L h s w (-(speed e b t p (B t))) u (-(current e b v 1 p t Y)) * (a * l)

def pairAction (e : OrthonormalBasis (Fin 1) ℝ E) (b : ℝ → ℝ → E → E)
    (v : ℝ → Config E → ℝ) (L c p q h T : ℝ) (A B : ℝ → Config E)
    (t : ℝ) (X Y : Config E) : ℝ :=
  if t < T then
    Real.exp (-c * t) * (T - t) ^ 2 * sorted e (pairCore e b v L c p q h A B t) X Y
  else 0

/-- The remaining analytic estimate for the scalar problem. It concerns
two entropy levels and is stated entirely in terms of weak integrals.
The frozen paths terminate at a common point. On the ordered half-plane
the two ramp factors have jointly bounded spatial support for 0 ≤ t ≤ T. -/
def OrderedPairEstimate [MeasurableSpace E]
    (μ : Measure (Config E)) (I : Set ℝ) (e : OrthonormalBasis (Fin 1) ℝ E)
    (f : Config E → ℝ) (b : ℝ → ℝ → E → E) (v : ℝ → Config E → ℝ) (L : ℝ) : Prop :=
  ∀ p ∈ I, ∀ q ∈ I, p < q → ∀ T : ℝ, 0 < T → ∀ Z : Config E,
    ∀ A B : ℝ → Config E, IsFrozenTrajectory b T Z q A → IsFrozenTrajectory b T Z p B →
    ∀ h : ℝ, 0 < h → ∀ c : ℝ, 0 ≤ c →
    PairActionBound μ (pairAction e b v L c p q h T A B)
      (-(T ^ 2 * (∫ X, (∫ Y, sorted e (pairStart e f p q h A B) X Y ∂μ) ∂μ)))

variable {lo hi K L T p q h : ℝ} {b : ℝ → ℝ → E → E}
  {e : OrthonormalBasis (Fin 1) ℝ E} {v : ℝ → Config E → ℝ}
  {A B : ℝ → Config E} {Z : Config E}

private theorem speed_space (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (e : OrthonormalBasis (Fin 1) ℝ E) {t r : ℝ} (ht : 0 ≤ t) (hr : r ∈ Set.Ioo lo hi)
    (X Y : Config E) :
    speed e b t r X - speed e b t r Y ≤ L * |coord e X - coord e Y| := by
  have hn : ‖X 0 - Y 0‖ ≤ |coord e X - coord e Y| := by
    rw [← coord_distance, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg (X - Y))).mp le_rfl 0
  unfold speed
  rw [← inner_sub_right]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [e.orthonormal.1 0, one_mul]
  exact (hb.space t ht r hr (X 0) (Y 0)).trans
    (mul_le_mul_of_nonneg_left hn hb.lip_nonneg)

def window (e : OrthonormalBasis (Fin 1) ℝ E) (L h : ℝ) (A B : ℝ → Config E)
    (t : ℝ) (X : Config E) : ℝ :=
  min (h + Real.exp (L * t) * (coord e X - coord e (A t)))
    (h + Real.exp (L * t) * (coord e (B t) - coord e X))

def overlap (e : OrthonormalBasis (Fin 1) ℝ E) (L h p q : ℝ) (A B : ℝ → Config E)
    (v : ℝ → Config E → ℝ) (t : ℝ) (X : Config E) : Prop :=
  0 < window e L h A B t X ∧ v t X ∈ Set.Ioo p q

set_option maxHeartbeats 600000 in
private theorem core_sign [CompleteSpace E]
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi)
    (hh : 0 < h) (A B : ℝ → Config E) {t : ℝ} (ht : 0 ≤ t)
    (X Y : Config E) (hx : v t X ∈ Set.Ioo lo hi) (hy : v t Y ∈ Set.Ioo lo hi) :
    pairCore e b v L (10 * L + 1) p q h A B t X Y ≤ 0 ∧
    (overlap e L h p q A B v t X → overlap e L h p q A B v t Y →
      pairCore e b v L (10 * L + 1) p q h A B t X Y < 0) := by
  let l := sideDensity (-1) q (v t X)
  let u := sideDensity 1 p (v t Y)
  let z := coord e X - coord e (A t)
  let w := coord e (B t) - coord e Y
  let s := Real.exp (L * t)
  have hs : 0 ≤ s := (Real.exp_pos _).le
  have hl : 0 ≤ l := sideDensity_nonneg (σ := -1) (Or.inr rfl) q (v t X)
  have hu : 0 ≤ u := sideDensity_nonneg (σ := 1) (Or.inl rfl) p (v t Y)
  have hfl : current e b v (-1) q t X ≤ (speed e b t q (A t) + L * |z|) * l := by
    have hvel : speed e b t q X ≤ speed e b t q (A t) + L * |z| := by
      unfold z
      linarith only [speed_space hb.control e ht hq X (A t)]
    exact (hb.side_interaction_signs (v := v) hI ht hp hq X hx 0 0).1.trans
      (mul_le_mul_of_nonneg_right hvel hl)
  have hfu : -(current e b v 1 p t Y) ≤ (-(speed e b t p (B t)) + L * |w|) * u := by
    have hvel : -(speed e b t p Y) ≤ -(speed e b t p (B t)) + L * |w| := by
      unfold w
      linarith only [speed_space hb.control e ht hp (B t) Y]
    have ha : speed e b t p Y * u ≤ current e b v 1 p t Y :=
      (hb.side_interaction_signs (v := v) hI ht hp hq Y hy 0 0).2.1
    have hn := neg_le_neg ha
    rw [← neg_mul] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right hvel hu)
  have h₁ := rampAction_bound hb.control.lip_nonneg hh.le hs hl hfl
  have h₂ := rampAction_bound hb.control.lip_nonneg hh.le hs hu hfu
  have ha := ramp_nonneg (h + s * z)
  have hd := ramp_nonneg (h + s * w)
  have hneg : pairCore e b v L (10 * L + 1) p q h A B t X Y ≤
      -(oneSidedSquare (h + s * z) * oneSidedSquare (h + s * w) * (l * u)) :=
    pair_damping hl hu ha hd h₁ h₂
  refine ⟨hneg.trans (neg_nonpos.mpr (mul_nonneg (mul_nonneg ha hd) (mul_nonneg hl hu))),
    fun hX hY => hneg.trans_lt (neg_neg_of_pos ?_)⟩
  have hz : 0 < h + s * z := hX.1.trans_le (min_le_left _ _)
  have hw : 0 < h + s * w := hY.1.trans_le (min_le_right _ _)
  have hl' : 0 < l := by
    unfold l
    rw [sideDensity_lower, lowerDensity, abs_of_neg (sub_neg.mpr hX.2.2)]
    linarith only [hX.2.2]
  have hu' : 0 < u := by
    unfold u
    rw [sideDensity_upper, upperDensity, abs_of_pos (sub_pos.mpr hY.2.1)]
    linarith only [hY.2.1]
  exact mul_pos (mul_pos (oneSidedSquare_cutoff.pos _ hz)
    (oneSidedSquare_cutoff.pos _ hw)) (mul_pos hl' hu')

private theorem pairStart_zero {f : Config E → ℝ} {W : Config E} {R : ℝ}
    (hA : dist (A 0) W + h ≤ R) (hB : dist (B 0) W + h ≤ R)
    (hdata : (∀ X ∈ ball W R, q ≤ f X) ∨ (∀ X ∈ ball W R, f X ≤ p))
    {X Y : Config E} (hxy : coord e X ≤ coord e Y) :
    pairStart e f p q h A B X Y = 0 := by
  unfold pairStart
  by_cases ha : h + (coord e X - coord e (A 0)) ≤ 0
  · rw [oneSidedSquare_cutoff.zero _ ha, zero_mul, zero_mul]
  by_cases hb : h + (coord e (B 0) - coord e Y) ≤ 0
  · rw [oneSidedSquare_cutoff.zero _ hb, mul_zero, zero_mul]
  rw [coord_distance e] at hA hB
  have hlow : -R < coord e X - coord e W := by
    linarith only [lt_of_not_ge ha, hA, neg_le_abs (coord e (A 0) - coord e W)]
  have hhigh : coord e Y - coord e W < R := by
    linarith only [lt_of_not_ge hb, hB, le_abs_self (coord e (B 0) - coord e W)]
  rcases hdata with hdata | hdata
  · have hx : X ∈ ball W R := by
      rw [mem_ball, coord_distance e]
      exact abs_lt.mpr ⟨hlow, by linarith only [hxy, hhigh]⟩
    have hl : sideDensity (-1) q (f X) = 0 :=
      (sideDensity_zero_iff (σ := -1) (Or.inr rfl) q (f X)).mpr
        (by linarith only [hdata X hx])
    rw [hl, zero_mul, mul_zero]
  · have hy : Y ∈ ball W R := by
      rw [mem_ball, coord_distance e]
      exact abs_lt.mpr ⟨by linarith only [hlow, hxy], hhigh⟩
    have hu : sideDensity 1 p (f Y) = 0 :=
      (sideDensity_zero_iff (σ := 1) (Or.inl rfl) p (f Y)).mpr
        (by linarith only [hdata Y hy])
    rw [hu, mul_zero, mul_zero]

private theorem window_continuous (e : OrthonormalBasis (Fin 1) ℝ E)
    (L h : ℝ) (hT : 0 < T) (hA : IsFrozenTrajectory b T Z q A)
    (hB : IsFrozenTrajectory b T Z p B) (X : Config E) :
    ContinuousWithinAt (fun t => window e L h A B t X) (Set.Icc 0 T) T := by
  have ht : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  let F : E →L[ℝ] ℝ := innerSL ℝ (e 0)
  have hA' : Tendsto (fun t => A t 0) (𝓝[Set.Icc (0 : ℝ) T] T) (𝓝 (A T 0)) :=
    (hA.2 T ht 0).continuousWithinAt
  have hB' : Tendsto (fun t => B t 0) (𝓝[Set.Icc (0 : ℝ) T] T) (𝓝 (B T 0)) :=
    (hB.2 T ht 0).continuousWithinAt
  have ha : ContinuousWithinAt (fun t => coord e (A t)) (Set.Icc 0 T) T :=
    (F.continuous.tendsto (A T 0)).comp hA'
  have hb : ContinuousWithinAt (fun t => coord e (B t)) (Set.Icc 0 T) T :=
    (F.continuous.tendsto (B T 0)).comp hB'
  have he : Continuous (fun t : ℝ => Real.exp (L * t)) := by fun_prop
  exact (continuousWithinAt_const.add
      (he.continuousWithinAt.mul (continuousWithinAt_const.sub ha))).min
    (continuousWithinAt_const.add
      (he.continuousWithinAt.mul (hb.sub continuousWithinAt_const)))

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure (Config E)} {f : Config E → ℝ} {W : Config E} {R : ℝ}

set_option maxHeartbeats 800000 in
/-- A local consequence of the ordered weak estimate. If the two initial
feet are inside a region where all states are on one side of (p,q),
then (p,q) is excluded on an explicit terminal ball. -/
theorem OrderedPairEstimate.excludes_interval
    (hw : OrderedPairEstimate μ (Set.Ioo lo hi) e f b v L)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hv : TimeContinuousLocalL1 μ v)
    (hrange : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, v t X ∈ Set.Ioo lo hi)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi) (hpq : p < q)
    (hT : 0 < T) (hA : IsFrozenTrajectory b T Z q A) (hB : IsFrozenTrajectory b T Z p B)
    (hh : 0 < h) (ha : dist (A 0) W + h ≤ R) (hb' : dist (B 0) W + h ≤ R)
    (hdata : (∀ X ∈ ball W R, q ≤ f X) ∨ (∀ X ∈ ball W R, f X ≤ p)) :
    ∀ᵐ X ∂μ, dist X Z < h / Real.exp (L * T) → v T X ∉ Set.Ioo p q := by
  have hstart (X Y : Config E) : sorted e (pairStart e f p q h A B) X Y = 0 := by
    unfold sorted
    by_cases hxy : coord e X ≤ coord e Y
    · rw [ite_eq_left hxy]
      exact pairStart_zero ha hb' hdata hxy
    · rw [ite_eq_right hxy]
      exact pairStart_zero ha hb' hdata (lt_of_not_ge hxy).le
  let c := 10 * L + 1
  have hc : 0 ≤ c := by unfold c; linarith only [hb.control.lip_nonneg]
  let D := pairAction e b v L c p q h T A B
  have hd : PairActionBound μ D 0 := by
    have hh' := hw p hp q hq hpq T hT Z A B hA hB h hh c hc
    simpa only [hstart, integral_zero, mul_zero, neg_zero] using hh'
  let P := fun t X => t < T ∧ overlap e L h p q A B v t X
  have hnone : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, ¬P t X := by
    refine hd.exclude P ?_
    filter_upwards [ae_positiveTime, hrange] with t ht hval
    refine hval.mono fun X hx => hval.mono fun Y hy => ?_
    by_cases htT : t < T
    · have hpos : 0 < Real.exp (-c * t) * (T - t) ^ 2 :=
        mul_pos (Real.exp_pos _) (pow_pos (sub_pos.mpr htT) 2)
      unfold D pairAction
      rw [ite_eq_left htT]
      unfold sorted
      split
      · have hcore := core_sign (v := v) hI hb hp hq hh A B ht.le X Y hx hy
        exact ⟨mul_nonpos_of_nonneg_of_nonpos hpos.le hcore.1,
          fun hX hY => mul_neg_of_pos_of_neg hpos (hcore.2 hX.2 hY.2)⟩
      · have hcore := core_sign (v := v) hI hb hp hq hh A B ht.le Y X hy hx
        exact ⟨mul_nonpos_of_nonneg_of_nonpos hpos.le hcore.1,
          fun hX hY => mul_neg_of_pos_of_neg hpos (hcore.2 hY.2 hX.2)⟩
    · unfold D pairAction
      rw [ite_eq_right htT]
      exact ⟨le_rfl, fun hX _ => (htT hX.1).elim⟩
  have htrace : ∀ᵐ X ∂μ, 0 < window e L h A B T X → v T X ∉ Set.Ioo p q := by
    refine hv.avoid_open_at_end hT (window e L h A B) isOpen_Ioo
      (window_continuous e L h hT hA hB) ?_
    exact hnone.mono fun t ht htT => ht.mono fun X hx hx' hv' => hx ⟨htT, hx', hv'⟩
  refine htrace.mono fun X hx hdist => hx ?_
  rw [coord_distance e] at hdist
  have hlt := (lt_div_iff₀ (Real.exp_pos _)).mp hdist
  have hl := mul_le_mul_of_nonneg_right (neg_le_abs (coord e X - coord e Z))
    (Real.exp_pos (L * T)).le
  have hu := mul_le_mul_of_nonneg_right (le_abs_self (coord e X - coord e Z))
    (Real.exp_pos (L * T)).le
  rw [window, hA.1, hB.1]
  exact lt_min (by linarith only [hl, hlt]) (by linarith only [hu, hlt])

/-- If the trial r is not a fixed point, choose levels p < r < q
whose two backward endpoints have a common neighborhood on which
the response lies strictly on one side of the interval. -/
private theorem two_nearby_levels {X : Type*} [MetricSpace X] {r : ℝ}
    {f : X → ℝ} {g : ℝ → X} (hf : Continuous f)
    (hr : r ∈ Set.Ioo lo hi) (hg : ContinuousOn g (Set.Ioo lo hi))
    (hne : r ≠ f (g r)) :
    ∃ p q R h : ℝ, p ∈ Set.Ioo lo hi ∧ q ∈ Set.Ioo lo hi ∧ p < r ∧ r < q ∧
      0 < h ∧ dist (g q) (g r) + h ≤ R ∧ dist (g p) (g r) + h ≤ R ∧
      ((∀ X ∈ ball (g r) R, q ≤ f X) ∨ (∀ X ∈ ball (g r) R, f X ≤ p)) := by
  let ε := |r - f (g r)| / 3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have hf' : ∀ᶠ x in 𝓝 (g r), dist (f x) (f (g r)) < ε :=
    Metric.tendsto_nhds.mp (hf.tendsto (g r)) ε hε
  obtain ⟨R, hR, hnear⟩ := Metric.mem_nhds_iff.mp hf'
  have hfR (x : X) (hx : x ∈ ball (g r) R) : |f x - f (g r)| < ε := by
    rw [← Real.dist_eq]
    exact hnear hx
  have ht : Tendsto g (𝓝[Set.Ioo lo hi] r) (𝓝 (g r)) := hg r hr
  have hI : Set.Ioo lo hi ∈ 𝓝 r := Ioo_mem_nhds hr.1 hr.2
  rw [nhdsWithin_eq_nhds.2 hI] at ht
  have hg' : ∀ᶠ a in 𝓝 r, a ∈ Set.Ioo lo hi ∧ dist (g a) (g r) < R / 2 :=
    (show ∀ᶠ a in 𝓝 r, a ∈ Set.Ioo lo hi from hI).and
      (Metric.tendsto_nhds.mp ht _ (half_pos hR))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp hg'
  let d := min ε (δ / 2)
  have hd : 0 < d := lt_min hε (half_pos hδ)
  have hde : d ≤ ε := min_le_left _ _
  have hdd : d < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hm (a : ℝ) (ha : |a - r| = d) :
      a ∈ Set.Ioo lo hi ∧ dist (g a) (g r) + R / 2 ≤ R := by
    have hball : a ∈ ball r δ := by rw [mem_ball, Real.dist_eq, ha]; exact hdd
    have hh : a ∈ Set.Ioo lo hi ∧ dist (g a) (g r) < R / 2 := hsmall hball
    exact ⟨hh.1, by linarith only [hh.2]⟩
  have hp := hm (r - d) (by rw [show r - d - r = -d by ring, abs_neg, abs_of_pos hd])
  have hq := hm (r + d) (by rw [add_sub_cancel_left, abs_of_pos hd])
  refine ⟨r - d, r + d, R, R / 2, hp.1, hq.1, sub_lt_self r hd,
    lt_add_of_pos_right r hd, half_pos hR, hq.2, hp.2, ?_⟩
  have he : 3 * ε = |r - f (g r)| := by unfold ε; ring
  rcases lt_or_gt_of_ne hne with h | h
  · left
    rw [abs_of_neg (sub_neg.mpr h)] at he
    intro x hx
    linarith only [he, hε, hde, (abs_lt.mp (hfR x hx)).1]
  · right
    rw [abs_of_pos (sub_pos.mpr h)] at he
    intro x hx
    linarith only [he, hε, hde, (abs_lt.mp (hfR x hx)).2]

/-- Reduction of one-dimensional selection to the ordered weak estimate.
The proof chooses the two levels and the terminal ball separately at
each candidate failure point. A single full-measure set of graph points
works for all these choices. -/
theorem OrderedPairEstimate.selection
    (hw : OrderedPairEstimate μ (Set.Ioo lo hi) e f b v L)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hf : Continuous f) (hv : TimeContinuousLocalL1 μ v)
    (hrange : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, v t X ∈ Set.Ioo lo hi)
    (hT : 0 < T) (hfeas : ∀ᵐ X ∂μ, v T X ∈ Set.Ioo lo hi) :
    ∀ᵐ X ∂μ, ∀ F : FrozenFamily (Set.Ioo lo hi) b T X,
      v T X = f (F.path (v T X) 0) := by
  refine (hfeas.and (ae_pair_neighborhood μ (coord e) (v T))).mono fun X hx F => ?_
  by_contra hne
  obtain ⟨p, q, R, h, hp, hq, hpr, hrq, hh, ha, hb', hdata⟩ :=
    two_nearby_levels hf hx.1 (F.initial_continuousOn hb hT.le) hne
  have hex := hw.excludes_interval hI hb hv hrange hp hq (hpr.trans hrq) hT
    (F.trajectory hq) (F.trajectory hp) hh ha hb' hdata
  let ε := min (v T X - p) (q - v T X)
  have hε : 0 < ε := lt_min (sub_pos.mpr hpr) (sub_pos.mpr hrq)
  have hpos := hx.2 _ _ (div_pos hh (Real.exp_pos (L * T))) hε
  apply hpos.ne'
  refine measure_mono_null ?_ (ae_iff.mp hex)
  intro Y hY
  have hdist : dist Y X < h / Real.exp (L * T) := by
    rw [coord_distance e]
    exact hY.1
  have hnear : |v T Y - v T X| < ε := hY.2
  have hlow : ε ≤ v T X - p := min_le_left _ _
  have hhigh : ε ≤ q - v T X := min_le_right _ _
  intro hno
  exact hno hdist ⟨by linarith only [(abs_lt.mp hnear).1, hlow],
    by linarith only [(abs_lt.mp hnear).2, hhigh]⟩

end OrderedScalar

/-- The scalar pilot with one analytic obligation isolated. This
implication needs no boundedness assumption on the intrinsic derivative. -/
theorem scalar_nash_of_ordered_pair_estimate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
    {lo hi K L R : ℝ} {s₀ : Law E → ℝ} {G : Law E → E → ℝ}
    {b : ℝ → ℝ → E → E} {v : ℝ → (Fin 1 → E) → ℝ}
    (e : OrthonormalBasis (Fin 1) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hw : OrderedScalar.OrderedPairEstimate (configurationLebesgue 1 e)
      (Set.Ioo lo hi) e (fun X => s₀ (Law.empirical X)) b v L) :
    ∀ T : ℝ, 0 < T → ∀ᵐ X ∂configurationLebesgue 1 e,
      v T X ∈ Set.Ioo lo hi ∧ FrozenFixed s₀ b T X (v T X) ∧
      ∀ Y, IsFrozenTrajectory b T X (v T X) Y →
        v T X = s₀ (Law.empirical (Y 0)) := by
  intro T hT
  have hfeas := hv.feasible_slice hI hs hb T hT.le
  have he := hw.selection hI hb (hs.empirical 1).1.continuous hv.time hv.values hT hfeas
  refine (hfeas.and he).mono fun X hx => ?_
  let F := hb.frozenFamily hT.le X
  have hpath := F.trajectory hx.1
  refine ⟨hx.1, ⟨F.path (v T X), hpath, hx.2 F⟩, ?_⟩
  intro Y hY
  have heq : Y 0 = F.path (v T X) 0 := hY.unique_on hpath hb.control hx.1 ⟨le_rfl, hT.le⟩
  rw [heq]
  exact hx.2 F

end

end FE260

namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

section ExteriorTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}

/-- Extra factor testing the region of large second moments. -/
def exteriorFactor (K A t : ℝ) (X : Fin N → E) : ℝ :=
  oneSidedSquare (Real.exp (-t) * radialEnergy K X - A)

def shellTest (K c A : ℝ) (n : ℕ) (t : ℝ) (X : Fin N → E) : ℝ :=
  radialWeight oneSidedSquare K c n t X * exteriorFactor K A t X

private theorem exteriorFactor_smooth (K A : ℝ) :
    ContDiff ℝ 1 (fun z : ℝ × (Fin N → E) => exteriorFactor K A z.1 z.2) := by
  have hs : ContDiff ℝ 1 (fun z : ℝ × (Fin N → E) =>
      Real.exp (-z.1) * radialEnergy K z.2 - A) := by
    unfold radialEnergy
    simp only [← real_inner_self_eq_norm_sq]
    let F : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    change ContDiff ℝ 1 (fun z : ℝ × (Fin N → E) =>
      Real.exp (-z.1) * (1 + (N : ℝ) * K ^ 2 + ∑ i, F (z.2 i) (z.2 i)) - A)
    fun_prop
  exact oneSidedSquare_cutoff.smooth.comp hs

private theorem shellTest_admissible (K c A : ℝ) (n : ℕ) :
    IsEntropyTest 1 (shellTest K c A n : ℝ → (Fin N → E) → ℝ) := by
  have h := radialWeight_isTest (E := E) (N := N) oneSidedSquare_cutoff K c n
  refine ⟨h.1.mul (exteriorFactor_smooth K A), ?_, ?_⟩
  · intro t ht X
    exact mul_nonneg (h.2.1 t ht X) (oneSidedSquare_cutoff.nonneg _)
  · obtain ⟨R, hR, hout⟩ := h.2.2
    refine ⟨R, hR, fun t ht X hX => ?_⟩
    rw [shellTest, hout t ht X hX, zero_mul]

private theorem negative_time_exp_deriv (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
  have hd : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id' t).neg
  have he := hd.exp
  rw [mul_neg, mul_one] at he
  exact he

private theorem exteriorFactor_transport {K w : ℝ} (A t : ℝ) (X Q : Fin N → E)
    (hw : 0 ≤ w) (hQ : ∀ i, ‖Q i‖ ≤ K * w) :
    w * deriv (fun u => exteriorFactor K A u X) t +
      deriv (fun r : ℝ => exteriorFactor K A t (X + r • Q)) 0 ≤ 0 := by
  have hrev := radial_flux_bound (K := K) X (-Q) hw
    (fun i => by simpa only [Pi.neg_apply, norm_neg] using hQ i)
  have hp : radialPair X (-Q) = -radialPair X Q := by
    simp only [radialPair, Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib]
  rw [hp] at hrev
  have hd := cutoff_comp_deriv oneSidedSquare_cutoff
    (((negative_time_exp_deriv t).mul_const (radialEnergy K X)).sub_const A)
  have he := cutoff_comp_deriv oneSidedSquare_cutoff
    (((radialEnergy_line K X Q).const_mul (Real.exp (-t))).sub_const A)
  simp only [zero_smul, add_zero] at he
  have hm := mul_nonneg (oneSidedSquare_cutoff.slope (Real.exp (-t) * radialEnergy K X - A))
    (Real.exp_pos (-t)).le
  unfold exteriorFactor
  rw [hd.deriv, he.deriv]
  linarith only [mul_le_mul_of_nonneg_left hrev hm]

private theorem entropyIntegrand_product {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {φ ψ : ℝ → X → ℝ}
    (hφ : ContDiff ℝ 1 (fun z : ℝ × X => φ z.1 z.2))
    (hψ : ContDiff ℝ 1 (fun z : ℝ × X => ψ z.1 z.2))
    (t : ℝ) (x : X) (w : ℝ) (Q : X) (S : ℝ) :
    entropyIntegrand (fun u y => φ u y * ψ u y) t x w Q S =
      entropyIntegrand φ t x w Q S * ψ t x +
      φ t x * (w * deriv (fun u => ψ u x) t +
        deriv (fun r : ℝ => ψ t (x + r • Q)) 0) := by
  have hspace (f : ℝ → X → ℝ) (hf : ContDiff ℝ 1 (fun z : ℝ × X => f z.1 z.2)) :
      DifferentiableAt ℝ (fun r : ℝ => f t (x + r • Q)) 0 := by
    have ht : ContDiff ℝ 1 (fun y : X => (t, y)) := by fun_prop
    have hft : ContDiff ℝ 1 (f t) := hf.comp ht
    exact (line_fderiv_hasDerivAt (hft.differentiable one_ne_zero) x Q 0).differentiableAt
  have ht := ((test_partial_time (φ := φ) hφ).2 t x).mul ((test_partial_time (φ := ψ) hψ).2 t x)
  have hx := (hspace φ hφ).hasDerivAt.mul (hspace ψ hψ).hasDerivAt
  have htime : deriv (fun u => φ u x * ψ u x) t =
      deriv (fun u => φ u x) t * ψ t x + φ t x * deriv (fun u => ψ u x) t := ht.deriv
  have hline : deriv (fun r : ℝ => φ t (x + r • Q) * ψ t (x + r • Q)) 0 =
      deriv (fun r : ℝ => φ t (x + r • Q)) 0 * ψ t (x + (0 : ℝ) • Q) +
      φ t (x + (0 : ℝ) • Q) * deriv (fun r : ℝ => ψ t (x + r • Q)) 0 := hx.deriv
  simp only [entropyIntegrand, htime, hline, zero_smul, add_zero]
  ring

private theorem shellTest_dissipation {K c w S : ℝ} (A : ℝ) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (X Q : Fin N → E)
    (hw : 0 ≤ w) (hQ : ∀ i, ‖Q i‖ ≤ K * w) (hS : S ≤ c * w) :
    entropyIntegrand (shellTest K c A n) t X w Q S ≤ -(w * shellTest K c A n t X) := by
  have hφ := radialWeight_isTest (E := E) (N := N) oneSidedSquare_cutoff K c n
  have hψ : 0 ≤ exteriorFactor K A t X := oneSidedSquare_cutoff.nonneg _
  have hd := radial_entropy_dissipation oneSidedSquare_cutoff n t X Q hw hQ hS
  have he := exteriorFactor_transport A t X Q hw hQ
  unfold shellTest
  rw [entropyIntegrand_product (φ := radialWeight oneSidedSquare K c n)
    (ψ := exteriorFactor K A) hφ.1 (exteriorFactor_smooth K A)]
  have hb := mul_nonpos_of_nonneg_of_nonpos (hφ.2.1 t ht X) he
  linarith only [mul_le_mul_of_nonneg_right hd hψ, hb]

end ExteriorTest

section ExteriorRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {d N : ℕ} {μ : Measure (Fin N → E)} {v : ℝ → (Fin N → E) → ℝ}
  {K L A c T lo hi R : ℝ} {e : OrthonormalBasis (Fin d) ℝ E}
  {b : ℝ → ℝ → E → E}

private theorem zero_on_positive_test {φ S : ℝ → (Fin N → E) → ℝ}
    {Q : ℝ → (Fin N → E) → Fin N → E}
    (hv : TimeContinuousLocalL1 μ v) (hφ : IsEntropyTest 1 φ)
    (hw : TestedInequality μ (fun t X => |v t X|) Q S φ)
    (hz : ∀ᵐ X ∂μ, |v 0 X| * φ 0 X = 0)
    (hd : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ,
      entropyIntegrand φ t X |v t X| (Q t X) (S t X) ≤ -(|v t X| * φ t X))
    (hT : 0 < T) :
    ∀ᵐ X ∂μ, 0 < φ T X → v T X = 0 := by
  let D := fun t X => entropyIntegrand φ t X |v t X| (Q t X) (S t X)
  have hinit : (∫ X, |v 0 X| * φ 0 X ∂μ) = 0 := by
    have he : (fun X => |v 0 X| * φ 0 X) =ᵐ[μ] fun _ => (0 : ℝ) := hz
    rw [integral_congr_ae he, integral_zero]
  have hpos : 0 ≤ (∫ t, (∫ X, D t X ∂μ) ∂positiveTime) := by
    have hh : 0 ≤ (∫ X, |v 0 X| * φ 0 X ∂μ) +
        (∫ t, (∫ X, D t X ∂μ) ∂positiveTime) := hw.2.2
    rwa [hinit, zero_add] at hh
  have hn : ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂μ, D t X ≤ 0 := by
    refine (ae_positiveTime.and hd).mono fun t ht => ht.2.mono fun X hx => ?_
    exact hx.trans (neg_nonpos.mpr (mul_nonneg (abs_nonneg _) (hφ.2.1 t ht.1.le X)))
  have hzero : ∀ᵐ t ∂positiveTime, (∫ X, D t X ∂μ) = 0 :=
    ae_zero_of_nonpos_integral hw.2.1 (hn.mono fun _ ht => integral_nonpos_of_ae ht) hpos
  have hpre : ∀ᵐ t ∂positiveTime, t < T → ∀ᵐ X ∂μ, 0 < φ t X → v t X = 0 := by
    filter_upwards [hw.1, hn, hd, hzero] with t hi hneg hbound he
    intro _
    have hx0 := ae_zero_of_nonpos_integral hi hneg he.symm.le
    refine (hx0.and hbound).mono fun X hx htest => ?_
    have hh : 0 ≤ -(|v t X| * φ t X) := hx.1.symm.le.trans hx.2
    by_contra h
    exact (not_lt_of_ge hh) (neg_neg_of_pos (mul_pos (abs_pos.mpr h) htest))
  have he : ∀ᵐ X ∂μ, 0 < φ T X → v T X ∉ ({0} : Set ℝ)ᶜ := by
    refine hv.avoid_open_at_end hT φ isClosed_singleton.isOpen_compl ?_ ?_
    · intro X
      have hc : Continuous (fun t => φ t X) := hφ.1.continuous.comp
        (show Continuous (fun t : ℝ => (t, X)) from continuous_id.prodMk continuous_const)
      exact hc.continuousWithinAt
    · simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using hpre
  simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using he

variable [CompleteSpace E] [NeZero N] {s₀ : Law E → ℝ}

/-- Propagation of a second-moment support bound. No hypothesis on any
derivative of the functional enters this estimate. -/
theorem KruzhkovSolution.exterior_zero
    (hv : KruzhkovSolution μ (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (hdata : ∀ X : Fin N → E, A < radialEnergy K X → s₀ (Law.empirical X) = 0)
    (hT : 0 < T) :
    ∀ᵐ X ∂μ, A < Real.exp (-T) * radialEnergy K X → v T X = 0 := by
  let c := (N : ℝ) * (d : ℝ) * L
  have htest (n : ℕ) : IsEntropyTest 1 (shellTest K c A n : ℝ → (Fin N → E) → ℝ) :=
    shellTest_admissible K c A n
  have hzero (n : ℕ) : ∀ᵐ X ∂μ, 0 < shellTest K c A n T X → v T X = 0 := by
    refine zero_on_positive_test (Q := kruzhkovFlux b v 0) (S := kruzhkovSource e b v 0)
      hv.time (htest n) ?_ ?_ ?_ hT
    · simpa only [sub_zero] using hv.entropy 0 hI _ (htest n)
    · refine hv.initial.mono fun X hx => ?_
      rcases le_or_gt (radialEnergy K X) A with h | h
      · rw [shellTest, exteriorFactor, neg_zero, Real.exp_zero, one_mul,
          oneSidedSquare_cutoff.zero _ (sub_nonpos.mpr h), mul_zero, mul_zero]
      · rw [hx, hdata X h, abs_zero, zero_mul]
    · refine (ae_positiveTime.and hv.values).mono fun t ht => ht.2.mono fun X hx => ?_
      have hh := hb.level_zero_bounds e v ht.1.le X (open_interval_segment hI hx)
      exact shellTest_dissipation A n t ht.1.le X _ (abs_nonneg _) hh.1 hh.2
  have hall : ∀ᵐ X ∂μ, ∀ n : ℕ, 0 < shellTest K c A n T X → v T X = 0 :=
    ae_all_iff.mpr hzero
  refine hall.mono fun X hx hX => ?_
  obtain ⟨n, hn⟩ := radialWeight_cover oneSidedSquare_cutoff K c T X
  exact hx n (mul_pos hn (oneSidedSquare_cutoff.pos _ (sub_pos.mpr hX)))

def energyCutoff (N : ℕ) (K R : ℝ) : ℝ :=
  1 + (N : ℝ) * K ^ 2 + (N : ℝ) * R ^ 2

theorem energyCutoff_lt_iff (K R : ℝ) (X : Fin N → E) :
    energyCutoff N K R < radialEnergy K X ↔ R ^ 2 < (Law.empirical X).moment := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold energyCutoff radialEnergy
  rw [Law.moment_empirical]
  constructor
  · intro hh
    have hsum : (N : ℝ) * R ^ 2 < ∑ i, ‖X i‖ ^ 2 := by linarith only [hh]
    have h' := mul_lt_mul_of_pos_left hsum (inv_pos.mpr hn)
    rwa [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul] at h'
  · intro hh
    have h' := mul_lt_mul_of_pos_left hh hn
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h'
    linarith only [h']

end ExteriorRegion

section FrozenEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ} {K L T r : ℝ} {I : Set ℝ} {b : ℝ → ℝ → E → E}
  {X : Fin N → E} {Y : ℝ → Fin N → E}

set_option maxHeartbeats 600000 in
/-- The energy in the exterior entropy test is also a Lyapunov
function along every feasible frozen trajectory. -/
theorem IsFrozenTrajectory.energy_bound (hY : IsFrozenTrajectory b T X r Y)
    (hb : VelocityControl I b K L) (hr : r ∈ I) (hT : 0 ≤ T) :
    Real.exp (-T) * radialEnergy K X ≤ radialEnergy K (Y 0) := by
  have hpart (i : Fin N) : Real.exp (-T) * (K ^ 2 + ‖X i‖ ^ 2) ≤
      K ^ 2 + ‖Y 0 i‖ ^ 2 := by
    let F : ℝ → ℝ := fun t => -(Real.exp (-t) * (K ^ 2 + ‖Y t i‖ ^ 2))
    have hcont : ContinuousOn (fun t => Y t i) (Set.Icc 0 T) :=
      fun t ht => (hY.2 t ht i).continuousWithinAt
    have hc : ContinuousOn F (Set.Icc 0 T) := by
      have he : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
      exact (he.continuousOn.mul (continuousOn_const.add (hcont.norm.pow 2))).neg
    have hd (t : ℝ) (ht : t ∈ interior (Set.Icc 0 T)) :
        HasDerivAt F (-(-Real.exp (-t) * (K ^ 2 + ‖Y t i‖ ^ 2) +
          Real.exp (-t) * (2 * inner ℝ (Y t i) (b t r (Y t i))))) t := by
      have hy : HasDerivAt (fun u => Y u i) (b t r (Y t i)) t :=
        (hY.2 t (interior_subset ht) i).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
      exact ((negative_time_exp_deriv t).mul
        ((curve_norm_sq_deriv hy).const_add (K ^ 2))).neg
    have hm : MonotoneOn F (Set.Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc ?_ ?_
      · exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc 0 T := interior_subset ht
        have hle : inner ℝ (Y t i) (b t r (Y t i)) ≤ ‖Y t i‖ * K :=
          (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hb.speed t ht'.1 r hr _) (norm_nonneg _)))
        have hy : 2 * inner ℝ (Y t i) (b t r (Y t i)) ≤ K ^ 2 + ‖Y t i‖ ^ 2 := by
          nlinarith only [hle, sq_nonneg (K - ‖Y t i‖)]
        rw [(hd t ht).deriv]
        linarith only [mul_le_mul_of_nonneg_left hy (Real.exp_pos (-t)).le]
    have hh := hm (show (0 : ℝ) ∈ Set.Icc 0 T from ⟨le_rfl, hT⟩)
      (show T ∈ Set.Icc (0 : ℝ) T from ⟨hT, le_rfl⟩) hT
    simpa only [F, hY.1, neg_zero, Real.exp_zero, one_mul, neg_le_neg_iff] using hh
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpart i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have he : Real.exp (-T) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr hT)
  unfold radialEnergy
  linarith only [hsum, he]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] [NeZero N] {lo hi R : ℝ} {e : OrthonormalBasis (Fin d) ℝ E}
  {s₀ : Law E → ℝ} {v : ℝ → (Fin N → E) → ℝ}

/-- Beyond an explicit radius, entropy selects the unique fixed point
at every positive time. Every feasible frozen trial has response zero
there. This region result uses only the empirical cutoff and allows an
arbitrary intrinsic derivative. -/
theorem KruzhkovSolution.exterior_nash
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hcut : ∀ W : Fin N → E, R ^ 2 < (Law.empirical W).moment → s₀ (Law.empirical W) = 0)
    (T : ℝ) (hT : 0 < T) :
    ∀ᵐ X ∂configurationLebesgue N e,
      energyCutoff N K R < Real.exp (-T) * radialEnergy K X →
      v T X = 0 ∧ v T X ∈ Set.Ioo lo hi ∧
      (∀ a ∈ Set.Ioo lo hi, (∃ Z, IsFrozenTrajectory b T X a Z) ∧
        ∀ Z, IsFrozenTrajectory b T X a Z → s₀ (Law.empirical (Z 0)) = 0) ∧
      ∀ F : FrozenFamily (Set.Ioo lo hi) b T X, IsNash s₀ F (v T X) ∧
        ∀ a : ℝ, IsNash s₀ F a ↔ a = v T X := by
  have hdata (W : Fin N → E) (hW : energyCutoff N K R < radialEnergy K W) :
      s₀ (Law.empirical W) = 0 := hcut W ((energyCutoff_lt_iff K R W).mp hW)
  have hz := hv.exterior_zero hI hb.control hdata hT
  refine hz.mono fun X hx hX => ?_
  have hlevel := hx hX
  have hmem : v T X ∈ Set.Ioo lo hi := by rw [hlevel]; exact hI
  have hresponse (a : ℝ) (ha : a ∈ Set.Ioo lo hi) (Z : ℝ → Fin N → E)
      (hZ : IsFrozenTrajectory b T X a Z) : s₀ (Law.empirical (Z 0)) = 0 :=
    hdata (Z 0) (hX.trans_le (hZ.energy_bound hb.control ha hT.le))
  refine ⟨hlevel, hmem, fun a ha => ⟨hb.exists_frozen_trajectory ha hT.le X,
    hresponse a ha⟩, ?_⟩
  intro F
  have hsel : IsNash s₀ F (v T X) :=
    ⟨hmem, hlevel.trans (hresponse _ hmem _ (F.trajectory hmem)).symm⟩
  refine ⟨hsel, fun a => ⟨?_, ?_⟩⟩
  · intro ha
    exact ha.2.trans ((hresponse _ ha.1 _ (F.trajectory ha.1)).trans hlevel.symm)
  · intro he
    rw [he]
    exact hsel

end FrozenEnergy

end

end FE260

namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

section FiniteStrip

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] {d N : ℕ} [NeZero N]
  {e : OrthonormalBasis (Fin d) ℝ E} {K L R lo hi : ℝ}
  {s₀ : Law E → ℝ} {b : ℝ → ℝ → E → E} {v : ℝ → (Fin N → E) → ℝ}
  {μ : Measure (Fin N → E)}

/-- A single compact support bound on every finite time strip, with a
separate exceptional null set allowed on each slice. -/
theorem KruzhkovSolution.strip_support
    (hv : KruzhkovSolution μ (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (hcut : ∀ m : Law E, R ^ 2 < m.moment → s₀ m = 0)
    (H : ℝ) :
    ∃ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ᵐ X ∂μ,
      X ∉ closedBall (0 : Fin N → E) (n : ℝ) → v t X = 0 := by
  let A := energyCutoff N K R
  have hA : 0 ≤ A :=
    add_nonneg (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp H * A)
  have hdata (X : Fin N → E) (hx : A < radialEnergy K X) :
      s₀ (Law.empirical X) = 0 := hcut _ ((energyCutoff_lt_iff K R X).mp hx)
  refine ⟨n, ?_⟩
  intro t ht
  have hzero : ∀ᵐ X ∂μ, A < Real.exp (-t) * radialEnergy K X → v t X = 0 := by
    rcases ht.1.eq_or_lt with he | hp
    · rw [← he, neg_zero, Real.exp_zero]
      refine hv.initial.mono fun X hx h => hx.trans (hdata X ?_)
      simpa only [one_mul] using h
    · exact hv.exterior_zero hI hb hdata hp
  refine hzero.mono fun X hx hout => hx ?_
  have hbig : (n : ℝ) < radialEnergy K X := by
    apply lt_of_not_ge
    intro hle
    apply hout
    rw [mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr
    intro i
    have hs : ‖X i‖ ^ 2 ≤ ∑ j, ‖X j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖X j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    unfold radialEnergy at hle
    have hK : 0 ≤ (N : ℝ) * K ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    nlinarith only [hs, hle, hK, sq_nonneg (‖X i‖ - 1), sq_nonneg ‖X i‖]
  have htA : Real.exp t * A < radialEnergy K X :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) hA).trans_lt (hn.trans hbig)
  have he := mul_lt_mul_of_pos_left htA (Real.exp_pos (-t))
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at he

/-- The local representative is continuous in global L¹, including at
the initial time. Compact support follows from the entropy inequalities. -/
theorem KruzhkovSolution.global_L1
    (hv : KruzhkovSolution μ (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : VelocityControl (Set.Ioo lo hi) b K L)
    (hcut : ∀ m : Law E, R ^ 2 < m.moment → s₀ m = 0)
    (T : ℝ) (hT : 0 ≤ T) :
    Integrable (v T) μ ∧
      Tendsto (fun t => ∫ X, |v t X - v T X| ∂μ)
        (𝓝[Set.Ici (0 : ℝ)] T) (𝓝 0) := by
  obtain ⟨n, hn⟩ := hv.strip_support hI hb hcut (T + 1)
  let B := closedBall (0 : Fin N → E) (n : ℝ)
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hlt : T < T + 1 := lt_add_of_pos_right _ zero_lt_one
  have hbase : ∀ᵐ X ∂μ, X ∉ B → v T X = 0 := hn T ⟨hT, hlt.le⟩
  constructor
  · have hi : IntegrableOn (v T) B μ := hv.time.integrable T hT n
    refine ((integrable_indicator_iff hB).mpr hi).congr ?_
    refine hbase.mono fun X hx => ?_
    by_cases hX : X ∈ B
    · exact Set.indicator_of_mem hX _
    · rw [Set.indicator_of_notMem hX, hx hX]
  · refine (hv.time.converges T hT n).congr' ?_
    have hnear : ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] T, t < T + 1 :=
      (show ∀ᶠ t in 𝓝 T, t < T + 1 from Iio_mem_nhds hlt).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hnear] with t ht ht'
    change (∫ X in B, |v t X - v T X| ∂μ) = ∫ X, |v t X - v T X| ∂μ
    rw [← integral_indicator hB]
    apply integral_congr_ae
    refine ((hn t ⟨ht, ht'.le⟩).and hbase).mono fun X hx => ?_
    by_cases hX : X ∈ B
    · exact Set.indicator_of_mem hX _
    · rw [Set.indicator_of_notMem hX]
      change 0 = |v t X - v T X|
      rw [hx.1 hX, hx.2 hX, sub_self, abs_zero]

end FiniteStrip

end

end FE260

namespace FE260

noncomputable section

open Filter
open scoped ENNReal Topology

section FirstVariation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

namespace Law

private theorem same_measure {m n : Law E} (h : m.toMeasure = n.toMeasure) :
    m = n := by
  cases m with
  | mk μ hμ h₂ =>
    cases n with
    | mk ν hν h₃ =>
      change μ = ν at h
      cases h
      rfl

private theorem mix_measure (m n : Law E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (m.mix n t).toMeasure = ENNReal.ofReal (1 - t) • m.toMeasure +
      ENNReal.ofReal t • n.toMeasure := by
  simp only [mix, dite_eq_left ht]

theorem mix_start (m n : Law E) : m.mix n 0 = m := by
  apply same_measure
  rw [mix_measure m n ⟨le_rfl, zero_le_one⟩]
  simp

theorem mix_end (m n : Law E) : m.mix n 1 = n := by
  apply same_measure
  rw [mix_measure m n ⟨zero_le_one, le_rfl⟩]
  simp

/-- Interpolating two points on the same mixture segment. -/
theorem mix_affine (m n : Law E) {a b t : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (m.mix n a).mix (m.mix n b) t = m.mix n ((1 - t) * a + t * b) := by
  let u := (1 - t) * a + t * b
  have ht' := sub_nonneg.mpr ht.2
  have h₁ := mul_nonneg ht' ha.1
  have h₂ := mul_nonneg ht.1 hb.1
  have h₃ := mul_nonneg ht' (sub_nonneg.mpr ha.2)
  have h₄ := mul_nonneg ht.1 (sub_nonneg.mpr hb.2)
  have hv : 1 - u = (1 - t) * (1 - a) + t * (1 - b) := by unfold u; ring
  have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨add_nonneg h₁ h₂, sub_nonneg.mp (by rw [hv]; exact add_nonneg h₃ h₄)⟩
  have hc : ENNReal.ofReal (1 - u) =
      ENNReal.ofReal (1 - t) * ENNReal.ofReal (1 - a) +
      ENNReal.ofReal t * ENNReal.ofReal (1 - b) := by
    rw [hv, ENNReal.ofReal_add h₃ h₄, ENNReal.ofReal_mul ht', ENNReal.ofReal_mul ht.1]
  have hd : ENNReal.ofReal u =
      ENNReal.ofReal (1 - t) * ENNReal.ofReal a + ENNReal.ofReal t * ENNReal.ofReal b := by
    unfold u
    rw [ENNReal.ofReal_add h₁ h₂, ENNReal.ofReal_mul ht', ENNReal.ofReal_mul ht.1]
  apply same_measure
  rw [mix_measure _ _ ht, mix_measure m n ha, mix_measure m n hb,
    mix_measure m n hu, hc, hd]
  ext A hA
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem mix_toward_start (m n : Law E) {a t : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (m.mix n a).mix m t = m.mix n ((1 - t) * a) := by
  have hh := m.mix_affine n ha (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
    ⟨le_rfl, zero_le_one⟩) ht
  simpa only [mix_start, mul_zero, add_zero] using hh

theorem mix_toward_end (m n : Law E) {a t : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (m.mix n a).mix n t = m.mix n ((1 - t) * a + t) := by
  have hh := m.mix_affine n ha (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
    ⟨zero_le_one, le_rfl⟩) ht
  simpa only [mix_end, mul_one] using hh

end Law

/-- First variation at the base law. Only the right difference quotient
at zero is used. No integral identity along the segment is assumed. -/
def HasMixtureFirstVariation (s : Law E → ℝ) (G : Law E → E → ℝ) : Prop :=
  ∀ m n : Law E, Tendsto (fun h : ℝ => (s (m.mix n h) - s m) / h)
    (𝓝[Set.Ioi (0 : ℝ)] 0)
    (𝓝 ((∫ y, G m y ∂n.toMeasure) - (∫ y, G m y ∂m.toMeasure)))

variable {s : Law E → ℝ} {G : Law E → E → ℝ}

private theorem HasMixtureFirstVariation.at_start (hs : HasMixtureFirstVariation s G)
    (m n : Law E) :
    Tendsto (fun h => s (m.mix n h)) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (s m)) := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ((hs m n).mul hid).add_const (s m)
  simp only [mul_zero, zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh'
  rw [div_mul_cancel₀ _ (show 0 < h from hh').ne', sub_add_cancel]

/-- The one-sided definition at every base law gives continuity on
each closed mixture segment, including both endpoints. -/
theorem HasMixtureFirstVariation.segment_continuous (hs : HasMixtureFirstVariation s G)
    (m n : Law E) : ContinuousOn (fun t => s (m.mix n t)) (Set.Icc (0 : ℝ) 1) := by
  intro a ha
  change Tendsto (fun t => s (m.mix n t)) (𝓝[Set.Icc (0 : ℝ) 1] a) (𝓝 (s (m.mix n a)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hn (b : Law E) : ∀ᶠ h in 𝓝 (0 : ℝ), h ∈ Set.Ioi (0 : ℝ) →
      dist (s ((m.mix n a).mix b h)) (s (m.mix n a)) < ε :=
    eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (hs.at_start (m.mix n a) b) ε hε)
  let l : ℝ → ℝ := fun x => (a - x) / a
  let r : ℝ → ℝ := fun x => (x - a) / (1 - a)
  have hl : Tendsto l (𝓝[Set.Icc (0 : ℝ) 1] a) (𝓝 0) := by
    have hc : Continuous l := by simp only [l, div_eq_mul_inv]; fun_prop
    have hz : l a = 0 := by simp [l]
    have ht : Tendsto l (𝓝[Set.Icc (0 : ℝ) 1] a) (𝓝 (l a)) := hc.continuousWithinAt
    rwa [hz] at ht
  have hr : Tendsto r (𝓝[Set.Icc (0 : ℝ) 1] a) (𝓝 0) := by
    have hc : Continuous r := by simp only [r, div_eq_mul_inv]; fun_prop
    have hz : r a = 0 := by simp [r]
    have ht : Tendsto r (𝓝[Set.Icc (0 : ℝ) 1] a) (𝓝 (r a)) := hc.continuousWithinAt
    rwa [hz] at ht
  filter_upwards [self_mem_nhdsWithin, hl.eventually (hn m), hr.eventually (hn n)]
    with x hx hlx hrx
  rcases lt_trichotomy x a with h | h | h
  · have ha0 : 0 < a := hx.1.trans_lt h
    have hp : 0 < l x := div_pos (sub_pos.mpr h) ha0
    have hu : l x ≤ 1 := (div_le_iff₀ ha0).mpr (by linarith only [hx.1])
    have he : (1 - l x) * a = x := by
      unfold l
      rw [sub_mul, one_mul, div_mul_cancel₀ _ ha0.ne']
      ring
    have hh := hlx hp
    rw [Law.mix_toward_start m n ha ⟨hp.le, hu⟩, he] at hh
    exact hh
  · subst x
    simpa only [dist_self] using hε
  · have ha1 : 0 < 1 - a := sub_pos.mpr (h.trans_le hx.2)
    have hp : 0 < r x := div_pos (sub_pos.mpr h) ha1
    have hu : r x ≤ 1 := (div_le_iff₀ ha1).mpr (by linarith only [hx.2])
    have he : (1 - r x) * a + r x = x := by
      have hmul : r x * (1 - a) = x - a := div_mul_cancel₀ _ ha1.ne'
      linarith only [hmul]
    have hh := hrx hp
    rw [Law.mix_toward_end m n ha ⟨hp.le, hu⟩, he] at hh
    exact hh

variable [NormedSpace ℝ E] [BorelSpace E]

/-- A bound on the pairings gives a bound on the finite increment.
At a positive maximizer of a tilted increment, use the first variation
toward m. No continuity of the first variation in the law is needed. -/
theorem HasMixtureFirstVariation.increment_le
    (hs : HasMixtureFirstVariation s G) (m n : Law E) {B : ℝ}
    (hi : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      Integrable (G (m.mix n a)) m.toMeasure ∧ Integrable (G (m.mix n a)) n.toMeasure)
    (hb : ∀ a ∈ Set.Icc (0 : ℝ) 1, |segmentPairing G m n a| ≤ B) :
    |s n - s m| ≤ B := by
  let σ := entropySign (s n) (s m)
  by_contra hn
  have hlt : B < σ * (s n - s m) := by
    rw [show σ * (s n - s m) = |s n - s m| from entropySign_mul_diff _ _]
    exact lt_of_not_ge hn
  obtain ⟨c, hbc, hc⟩ := exists_between hlt
  let F : ℝ → ℝ := fun a => σ * s (m.mix n a) - c * a
  have hcont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul (hs.segment_continuous m n)).sub
      (continuousOn_const.mul continuousOn_id)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, h0⟩
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have h01 : F 0 < F 1 := by
    unfold F
    rw [Law.mix_start, Law.mix_end]
    linarith only [hc]
  have ha0 : 0 < a := by
    apply lt_of_le_of_ne ha.1
    intro h
    have hh : F 1 ≤ F a := hmax h1
    rw [← h] at hh
    exact (not_le_of_gt h01) hh
  let w := (∫ y, G (m.mix n a) y ∂m.toMeasure) -
    (∫ y, G (m.mix n a) y ∂(m.mix n a).toMeasure)
  have hw : w = -(a * segmentPairing G m n a) := by
    unfold w segmentPairing
    rw [Law.integral_mix m n a ha (G (m.mix n a)) (hi a ha).1 (hi a ha).2]
    ring
  have hw' : |σ * w| ≤ a * B := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_entropySign_le _ _)).trans ?_
    rw [hw, abs_neg, abs_mul, abs_of_pos ha0]
    exact mul_le_mul_of_nonneg_left (hb a ha) ha.1
  have hwc : -(c * a) < σ * w := by
    linarith only [(abs_le.mp hw').1, mul_lt_mul_of_pos_left hbc ha0]
  have hv : Tendsto
      (fun h : ℝ => σ * ((s ((m.mix n a).mix m h) - s (m.mix n a)) / h))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (σ * w)) :=
    (hs (m.mix n a) m).const_mul σ
  have hnear : ∀ᶠ h in 𝓝[Set.Ioi (0 : ℝ)] 0, -(c * a) <
      σ * ((s ((m.mix n a).mix m h) - s (m.mix n a)) / h) :=
    hv.eventually (Ioi_mem_nhds hwc)
  have hint : ∀ᶠ h in 𝓝[Set.Ioi (0 : ℝ)] 0, h ∈ Set.Ioc (0 : ℝ) 1 := by
    have hlt1 : ∀ᶠ h in 𝓝[Set.Ioi (0 : ℝ)] 0, h < 1 :=
      (show ∀ᶠ h in 𝓝 (0 : ℝ), h < 1 from Iio_mem_nhds zero_lt_one).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hlt1] with h hh hh'
    exact ⟨hh, hh'.le⟩
  obtain ⟨h, hmem, hstep⟩ := (hint.and hnear).exists
  rw [Law.mix_toward_start m n ha ⟨hmem.1.le, hmem.2⟩, ← mul_div_assoc,
    lt_div_iff₀ hmem.1] at hstep
  have hh : (1 - h) * a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr hmem.2) ha.1,
      (mul_le_of_le_one_left ha.1 (sub_le_self _ hmem.1.le)).trans ha.2⟩
  have hbest : F ((1 - h) * a) ≤ F a := hmax hh
  unfold F at hbest
  linarith only [hbest, hstep]

/-- A first variation in the direction of every probability law suffices
for vanishing with the all-law cutoff. This proof does not use an
integrated segment formula as a hypothesis. -/
theorem zero_of_mixture_first_variation [Nontrivial E]
    {C R : ℝ} (hs : HasMixtureFirstVariation s G) (hG : IntrinsicBound G C)
    (hcut : ∀ m : Law E, R ^ 2 < m.moment → s m = 0) (m : Law E) :
    s m = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let e : E := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx'),
      inv_mul_cancel₀ hx'.ne']
  refine zero_of_atom_bounds (u := s m) (R := R) (M := m.moment)
    (K := ∫ y, ‖y‖ ∂m.toMeasure) e he (fun a z => s (m.mix (Law.point z) a))
    m.moment_nonneg hG.nonneg (integral_nonneg fun y => norm_nonneg _) ?_ ?_
  · intro a z ha h1 hout
    apply hcut
    rw [Law.moment_mix_point m z a ⟨ha.le, h1⟩]
    exact hout
  · intro a z ha h1
    let n := m.mix (Law.point z) a
    refine hs.increment_le m n (fun t _ => ⟨hG.integrable _ m, hG.integrable _ n⟩) ?_
    intro t _
    let g := G (m.mix n t)
    have hp : segmentPairing G m n t = a * (∫ y, g z - g y ∂m.toMeasure) :=
      Law.integral_mix_point_sub m z a ⟨ha.le, h1⟩ g (hG.integrable _ _)
    rw [hp, abs_mul, abs_of_pos ha]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have hi : Integrable (fun y : E => C * (‖z‖ + ‖y‖)) m.toMeasure :=
      ((integrable_const (μ := m.toMeasure) ‖z‖).add m.norm_integrable).const_mul C
    calc
      _ ≤ ∫ y, C * (‖z‖ + ‖y‖) ∂m.toMeasure := by
        refine abs_integral_of_bound (f := fun y => g z - g y) hi ?_
        intro y
        exact (hG.lipschitz (m.mix n t) z y).trans
          (mul_le_mul_of_nonneg_left (norm_sub_le z y) hG.nonneg)
      _ = _ := by
        rw [integral_const_mul, integral_add (integrable_const _) m.norm_integrable]
        simp [integral_const]

end FirstVariation

section Interpretations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Nontrivial E]
  {s : Law E → ℝ} {G : Law E → E → ℝ} {I : Set ℝ} {R C : ℝ}

/-- For a bounded intrinsic field and an all-law cutoff, the right
first-variation definition suffices even for the full regularity package.
Once s vanishes, pairing with every point mass shows that G is constant
in its spatial variable at each law. -/
theorem HasMixtureFirstVariation.pilot [ProperSpace E]
    (hv : HasMixtureFirstVariation s G) (hI : 0 ∈ I) (hG : IntrinsicBound G C)
    (hcut : ∀ m : Law E, R ^ 2 < m.moment → s m = 0) :
    PilotInitial I s G R := by
  have hz := zero_of_mixture_first_variation hv hG hcut
  have he (m n : Law E) : (∫ y, G m y ∂n.toMeasure) = ∫ y, G m y ∂m.toMeasure := by
    have hh := hv m n
    simp only [hz, sub_self, zero_div] at hh
    have ht : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) :=
      tendsto_const_nhds
    exact sub_eq_zero.mp (tendsto_nhds_unique hh ht)
  have hg (m : Law E) : G m = fun _ => ∫ y, G m y ∂m.toMeasure := by
    funext y
    exact (Law.integral_point y (G m)).symm.trans (he m (Law.point y))
  have hd (m : Law E) (x : E) : fderiv ℝ (G m) x = 0 := by
    rw [hg m]
    simp
  refine ⟨fun m => by rw [hz]; exact hI, ⟨0, ?_⟩, hcut, ?_, hG.spatial, ?_, ?_, ?_⟩
  · intro m
    simp [hz]
  · intro m n
    have hseg : segmentPairing G m n = fun _ => 0 := by
      funext a
      exact sub_eq_zero.mpr ((he (m.mix n a) n).trans (he (m.mix n a) m).symm)
    rw [hseg, hz n, hz m]
    simp
  · intro m ε hε
    refine ⟨1, zero_lt_one, fun n _ => ?_⟩
    simpa only [hz, sub_self, abs_zero] using hε
  · intro m y ε hε
    refine ⟨1, zero_lt_one, fun n _ z _ => ?_⟩
    simpa only [hd, sub_self, norm_zero] using hε
  · intro n hN
    have hconst : (fun X : Fin n → E => s (Law.empirical X)) = fun _ => 0 :=
      funext fun _ => hz _
    rw [hconst]
    exact holderHessian_of_contDiff_three (A := 0) contDiff_const le_rfl
      (fun _ _ => rfl)

end Interpretations

end

end FE260



namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

section PersistentDeviation

/-- If a continuous-in-local-L¹ representative fails to equal a constant
on a region at T, then a single strictly positive error threshold works
throughout a right interval. The region can move continuously in time. -/
private theorem TimeContinuousLocalL1.persist_deviation
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {v : ℝ → X → ℝ} (hv : TimeContinuousLocalL1 μ v)
    {T a : ℝ} (hT : 0 ≤ T) (W : ℝ → X → ℝ)
    (hc : ∀ x, Continuous (fun t => W t x))
    (hbad : ¬(∀ᵐ x ∂μ, 0 < W T x → v T x = a)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ico T (T + δ),
      ¬(∀ᵐ x ∂μ, 0 < W t x → |v t x - a| ≤ δ) := by
  by_contra h
  have hchoose (n : ℕ) : ∃ t ∈ Set.Ico T (T + traceRadius n),
      ∀ᵐ x ∂μ, 0 < W t x → |v t x - a| ≤ traceRadius n := by
    by_contra hn
    exact h ⟨traceRadius n, traceRadius_pos n, fun t ht hh => hn ⟨t, ht, hh⟩⟩
  let τ : ℕ → ℝ := fun n => (hchoose n).choose
  have ht (n : ℕ) : τ n ∈ Set.Ico T (T + traceRadius n) := (hchoose n).choose_spec.1
  have hτ : Tendsto τ atTop (𝓝 T) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_traceRadius_lt hε] with n hn
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ht n).1)]
    linarith only [hn, (ht n).2]
  have hsub := hv.pointwise_right_subsequence hT (fun n => (ht n).1) hτ
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < W (τ n) x → |v (τ n) x - a| ≤ traceRadius n :=
    ae_all_iff.mpr fun n => (hchoose n).choose_spec.2
  apply hbad
  refine (hsub.and hall).mono fun x hx hw => ?_
  by_contra hne
  obtain ⟨σ, hσ, hlim⟩ := hx.1
  have hpos : 0 < |v T x - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hW : ∀ᶠ n in atTop, 0 < W (τ (σ n)) x :=
    ((hc x).tendsto T |>.comp (hτ.comp hσ)).eventually (Ioi_mem_nhds hw)
  have hcont : Continuous (fun r : ℝ => |r - a|) := by fun_prop
  have hlim' : Tendsto (fun n => |v (τ (σ n)) x - a|) atTop (𝓝 |v T x - a|) :=
    (hcont.tendsto (v T x)).comp hlim
  have hlarge : ∀ᶠ n in atTop, |v T x - a| / 2 < |v (τ (σ n)) x - a| :=
    hlim'.eventually (Ioi_mem_nhds (half_lt_self hpos))
  have hsmall : ∀ᶠ n in atTop, traceRadius (σ n) < |v T x - a| / 2 :=
    hσ.eventually (eventually_traceRadius_lt (half_pos hpos))
  obtain ⟨n, hn, hl, hs⟩ := (hW.and (hlarge.and hsmall)).exists
  exact (not_le_of_gt hl) ((hx.2 (σ n) hn).trans hs.le)

end PersistentDeviation

section UniqueResponse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {d N : ℕ} [NeZero N] {e : OrthonormalBasis (Fin d) ℝ E}
  {lo hi R K L : ℝ} {s₀ : Law E → ℝ} {G : Law E → E → ℝ}
  {b : ℝ → ℝ → E → E} {v : ℝ → (Fin N → E) → ℝ}

/-- The range theorem supplies the extremal inequality independently of
selection. Thus only late agreement with the extreme has to be assumed
in order to propagate it back to the crossing. -/
private theorem KruzhkovSolution.early_of_late_agreement
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (D : ExtremeTube N (Set.Ioo lo hi) s₀ b)
    (hlate : ∀ t ∈ Set.Ico (1 : ℝ) 2, ∀ᵐ X ∂configurationLebesgue N e,
      0 < tubeArgument D.A D.center t X → v t X = D.level) :
    ∀ᵐ t ∂positiveTime, ∀ᵐ X ∂configurationLebesgue N e, t < 1 →
      0 < tubeArgument D.A D.center t X → v t X = D.level := by
  refine hv.extreme_in_tube_of_range_and_late hI hb.control D
    (constant_balance_on_flat_tube e hI D.level_mem D.nonneg D.velocity D.moves D.flat)
    (constant_balance_on_flat_tube e hI D.clip_mem D.nonneg D.velocity D.moves D.flat) ?_
  refine ae_positiveTime.mono fun t ht => ?_
  have hd : ∀ᵐ X ∂configurationLebesgue N e,
      D.orientation * (s₀ (Law.empirical X) - D.level) ≤ 0 := by
    refine Eventually.of_forall fun X => ?_
    linarith only [D.extreme (Law.empirical X)]
  have hr := hv.side_bound_slice hI hb D.level_mem D.sign hd t ht.le
  have hl : ∀ᵐ X ∂configurationLebesgue N e, t < 2 →
      0 < tubeArgument D.A D.center t X → 1 ≤ t → v t X = D.level := by
    by_cases h : t ∈ Set.Ico (1 : ℝ) 2
    · exact (hlate t h).mono fun X hx _ hX _ => hx hX
    · exact Eventually.of_forall fun _ ht2 _ ht1 => (h ⟨ht1, ht2⟩).elim
  refine (hr.and hl).mono fun X hx ht2 hX => ?_
  exact ⟨by linarith only [hx.1], hx.2 ht2 hX⟩

/-- The open region has a unique fixed point. All trials in the range of
s₀ have that same response. On a positive-measure subset, the feasible
entropy value misses the fixed point by a uniform positive amount. -/
def UniqueResponseFailure (μ : Measure (Fin N → E)) (I : Set ℝ)
    (s₀ : Law E → ℝ) (b : ℝ → ℝ → E → E) (v : ℝ → (Fin N → E) → ℝ) : Prop :=
  ∃ a ∈ I, ∃ δ T U : ℝ, 0 < δ ∧ 1 ≤ T ∧ T < U ∧ U ≤ 2 ∧
    ∀ t ∈ Set.Ico T U, ∃ O : Set (Fin N → E), IsOpen O ∧
      (∀ X ∈ O, (∀ r : ℝ, FrozenFixed s₀ b t X r ↔ r = a) ∧
        ∀ r ∈ Set.range s₀, ∀ Y, IsFrozenTrajectory b t X r Y →
          s₀ (Law.empirical (Y 0)) = a) ∧
      0 < μ {X | X ∈ O ∧ δ < |v t X - a| ∧ FrozenMismatch I s₀ b t X (v t X)}

set_option maxHeartbeats 800000 in
/-- A crossing forces a mismatch after time one, where each tube has a
unique fixed point. Neither a comparison principle for two arbitrary
solutions nor a description of the shock is used. -/
theorem HasExtremeCrossing.unique_response_failure
    (hc : HasExtremeCrossing N (Set.Ioo lo hi) s₀ b)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v) :
    UniqueResponseFailure (configurationLebesgue N e) (Set.Ioo lo hi) s₀ b v := by
  let μ := configurationLebesgue N e
  have hbad : ∃ D : ExtremeTube N (Set.Ioo lo hi) s₀ b,
      ∃ T ∈ Set.Ico (1 : ℝ) 2, ¬(∀ᵐ X ∂μ,
        0 < tubeArgument D.A D.center T X → v T X = D.level) := by
    by_contra hnone
    have hlate (D : ExtremeTube N (Set.Ioo lo hi) s₀ b) (t : ℝ)
        (ht : t ∈ Set.Ico (1 : ℝ) 2) : ∀ᵐ X ∂μ,
        0 < tubeArgument D.A D.center t X → v t X = D.level := by
      by_contra hn
      exact hnone ⟨D, t, ht, hn⟩
    obtain ⟨D₀, D₁, hne, W, h₀, h₁⟩ := hc
    have ha := hv.early_of_late_agreement hI hb D₀ (hlate D₀)
    have hb' := hv.early_of_late_agreement hI hb D₁ (hlate D₁)
    have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    exact hne (ExtremeTube.level_eq_of_intersection e D₀ D₁ ha hb' ht W h₀ h₁)
  obtain ⟨D, T, ht, hdev⟩ := hbad
  obtain ⟨δ, hδ, haway⟩ := hv.time.persist_deviation (zero_le_one.trans ht.1)
    (tubeArgument D.A D.center) D.argument_continuous_time hdev
  let U := min (T + δ) 2
  have hTU : T < U := lt_min (lt_add_of_pos_right _ hδ) ht.2
  refine ⟨D.level, D.level_mem, δ, T, U, hδ, ht.1, hTU, min_le_right _ _, ?_⟩
  intro t htu
  have ht1 : 1 ≤ t := ht.1.trans htu.1
  have ht2 : t < 2 := htu.2.trans_le (min_le_right _ _)
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hgap := haway t ⟨htu.1, htu.2.trans_le (min_le_left _ _)⟩
  let O : Set (Fin N → E) := {X | 0 < tubeArgument D.A D.center t X}
  have ho : IsOpen O := isOpen_lt continuous_const (D.argument_continuous_space t)
  have hu (X : Fin N → E) (hx : X ∈ O) (r : ℝ) (hr : FrozenFixed s₀ b t X r) :
      r = D.level := by
    obtain ⟨Y, hY, he⟩ := hr
    have hm : r ∈ Set.range s₀ := ⟨Law.empirical (Y 0), he.symm⟩
    exact he.trans (D.late t ht1 ht2 X hx r hm Y hY)
  refine ⟨O, ho, ?_, ?_⟩
  · intro X hx
    refine ⟨?_, D.late t ht1 ht2 X hx⟩
    intro r
    refine ⟨hu X hx r, ?_⟩
    intro hr
    obtain ⟨a, _, Y, hY, he⟩ := exists_frozen_fixed_point hs hb ht0 X
    have hfix : FrozenFixed s₀ b t X a := ⟨Y, hY, he⟩
    rw [hr, ← hu X hx a hfix]
    exact hfix
  · apply pos_iff_ne_zero.mpr
    intro hz
    have hno : ∀ᵐ X ∂μ, ¬(X ∈ O ∧ δ < |v t X - D.level| ∧
        FrozenMismatch (Set.Ioo lo hi) s₀ b t X (v t X)) := by
      apply ae_iff.mpr
      refine measure_mono_null ?_ hz
      intro X hx
      exact Classical.byContradiction hx
    apply hgap
    refine ((hv.feasible_slice hI hs hb t ht0).and hno).mono fun X hx hX => ?_
    apply le_of_not_gt
    intro herr
    apply hx.2
    refine ⟨hX, herr, hx.1, hb.exists_frozen_trajectory hx.1 ht0 X, ?_⟩
    intro Y hY he
    have hh := hu X hX (v t X) ⟨Y, hY, he⟩
    rw [hh, sub_self, abs_zero] at herr
    exact (not_lt_of_ge hδ.le) herr

/-- In every dimension dN greater than one the construction supplies
admissible primitives independent of N. Any entropy solution has an
interval of failures with a uniform positive gap and a unique frozen
fixed point on the indicated open regions. -/
theorem higher_dimension_L2_unique_response_obstruction [NeZero d]
    (e : OrthonormalBasis (Fin d) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi) :
    ∃ s₀ : Law E → ℝ, ∃ G : Law E → E → ℝ, ∃ b : ℝ → ℝ → E → E,
      ∃ R B K L : ℝ,
      PilotInitial (Set.Ioo lo hi) s₀ G R ∧ IntrinsicL2Bound G B ∧
      PilotVelocity (Set.Ioo lo hi) e b K L ∧
      ∀ (n : ℕ) [NeZero n], 1 < d * n → ∀ v : ℝ → (Fin n → E) → ℝ,
        KruzhkovSolution (configurationLebesgue n e) (Set.Ioo lo hi) e s₀ b v →
        UniqueResponseFailure (configurationLebesgue n e) (Set.Ioo lo hi) s₀ b v := by
  by_cases hd : 2 ≤ d
  · obtain ⟨s, G', b', R', B, K', L', hs, hG, hb, hc⟩ :=
      multidimensional_L2_crossings e hd hI
    refine ⟨s, G', b', R', B, K', L', hs, hG, hb, ?_⟩
    intro n hn _ v' hv
    exact (hc n).unique_response_failure hI hs hb hv
  · have hd0 : d ≠ 0 := NeZero.ne d
    have hd1 : d = 1 := by omega
    subst d
    obtain ⟨s, G', b', R', B, K', L', hs, hG, hb, hc⟩ :=
      scalar_multiple_particles_L2_crossings e hI
    refine ⟨s, G', b', R', B, K', L', hs, hG, hb, ?_⟩
    intro n hn hsize v' hv
    rw [one_mul] at hsize
    exact (hc n hsize).unique_response_failure hI hs hb hv

end UniqueResponse

end

end FE260

namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

section TimeKernels

/-- The almost-everywhere form of the integral domination estimate. -/
private theorem abs_integral_of_ae_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, |f x| ≤ g x) :
    |∫ x, f x ∂μ| ≤ ∫ x, g x ∂μ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg (f x)) hg ?_
  exact h.mono fun x hx => by
    change ‖f x‖ ≤ g x
    rw [Real.norm_eq_abs]
    exact hx

private theorem integrable_mul_bounded_real
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {C : ℝ}
    (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ x ∂μ, |g x| ≤ C) : Integrable (fun x => f x * g x) μ := by
  refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hg) ?_
  refine hb.mono fun x hx => ?_
  change ‖f x * g x‖ ≤ C * ‖f x‖
  rw [norm_mul, mul_comm, Real.norm_eq_abs (g x)]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- A normalized C¹ kernel on [0,h]. Reflection about h/2 turns the
backward averaging operator into the same forward operator at a shifted
base point. -/
structure ForwardKernel (h : ℝ) where
  val : ℝ → ℝ
  smooth : ContDiff ℝ 1 val
  nonneg : ∀ x, 0 ≤ val x
  outside : ∀ x, x ≤ 0 ∨ h ≤ x → val x = 0
  reflect : ∀ x, val (h - x) = val x
  mass : (∫ x, val x) = 1
  bounds : ∃ M : ℝ, (∀ x, |val x| ≤ M) ∧ ∀ x, |deriv val x| ≤ M

/-- Construct the kernels using the two positive-part squares already
used for the entropy tests. -/
private theorem forwardKernel_nonempty {h : ℝ} (hh : 0 < h) : Nonempty (ForwardKernel h) := by
  let f : ℝ → ℝ := fun x => oneSidedSquare x * oneSidedSquare (h - x)
  have hlin : ContDiff ℝ 1 (fun x : ℝ => h - x) := by fun_prop
  have hfs : ContDiff ℝ 1 f := oneSidedSquare_cutoff.smooth.mul
    (oneSidedSquare_cutoff.smooth.comp hlin)
  have hfn (x : ℝ) : 0 ≤ f x :=
    mul_nonneg (oneSidedSquare_cutoff.nonneg _) (oneSidedSquare_cutoff.nonneg _)
  have hfo (x : ℝ) (hx : x ≤ 0 ∨ h ≤ x) : f x = 0 := by
    rcases hx with hl | hr
    · unfold f
      rw [oneSidedSquare_cutoff.zero x hl, zero_mul]
    · unfold f
      rw [oneSidedSquare_cutoff.zero _ (sub_nonpos.mpr hr), mul_zero]
  have hi : Integrable f volume := by
    refine integrable_of_compact_vanishing volume (K := Set.Icc (0 : ℝ) h)
      isCompact_Icc hfs.continuous ?_
    intro x hx
    apply hfo
    rcases le_total x 0 with hl | hl
    · exact Or.inl hl
    · exact Or.inr (le_of_not_gt fun hr => hx ⟨hl, hr.le⟩)
  let m := ∫ x, f x
  have hm : 0 ≤ m := integral_nonneg hfn
  have hm0 : m ≠ 0 := by
    intro hz
    have hzero : ∀ᵐ x ∂volume, f x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hfn) hi).mp hz
    have hvol : volume (Set.Ioo (0 : ℝ) h) ≠ 0 := by
      rw [Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr hh).ne'
    obtain ⟨x, hx, he⟩ := exists_mem_of_ae_property hvol hzero
    exact (mul_pos (oneSidedSquare_cutoff.pos _ hx.1)
      (oneSidedSquare_cutoff.pos _ (sub_pos.mpr hx.2))).ne' he
  let k : ℝ → ℝ := fun x => m⁻¹ * f x
  have hks : ContDiff ℝ 1 k := contDiff_const.mul hfs
  have hko (x : ℝ) (hx : x ≤ 0 ∨ h ≤ x) : k x = 0 := by
    unfold k
    rw [hfo x hx, mul_zero]
  have hfar (x : ℝ) (hx : h < ‖x‖) : k x = 0 := by
    apply hko
    rcases le_total x 0 with hl | hl
    · exact Or.inl hl
    · rw [Real.norm_eq_abs, abs_of_nonneg hl] at hx
      exact Or.inr hx.le
  have hdfar (x : ℝ) (hx : h < ‖x‖) : deriv k x = 0 := by
    change fderiv ℝ k x 1 = 0
    rw [fderiv_zero_outside hfar x hx]
    rfl
  obtain ⟨M, _, hM⟩ := pulse_supported_norm_bound hh.le hks.continuous hfar
  obtain ⟨B, _, hB⟩ := pulse_supported_norm_bound hh.le
    (contDiff_one_iff_deriv.mp hks).2 hdfar
  refine ⟨⟨k, hks, fun x => mul_nonneg (inv_nonneg.mpr hm) (hfn x), hko,
    ?_, ?_, max M B, ?_, ?_⟩⟩
  · intro x
    simp only [k, f, sub_sub_cancel]
    ring
  · unfold k
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm0
  · intro x
    rw [← Real.norm_eq_abs]
    exact (hM x).trans (le_max_left _ _)
  · intro x
    rw [← Real.norm_eq_abs]
    exact (hB x).trans (le_max_right _ _)

namespace ForwardKernel

variable {h : ℝ}

/-- The positive half-line contains the entire shifted kernel if its
left endpoint is nonnegative. Any shift has mass at most one there. -/
private theorem shifted_mass (κ : ForwardKernel h) (c : ℝ) :
    Integrable (fun s => κ.val (s - c)) positiveTime ∧
    (∫ s, κ.val (s - c) ∂positiveTime) ≤ 1 ∧
    (0 ≤ c → (∫ s, κ.val (s - c) ∂positiveTime) = 1) := by
  let g : ℝ → ℝ := fun s => κ.val (s - c)
  have hc : Continuous g := κ.smooth.continuous.comp (continuous_id.sub continuous_const)
  have hi : Integrable g volume := by
    refine integrable_of_compact_vanishing volume (K := Set.Icc c (c + h))
      isCompact_Icc hc ?_
    intro s hs
    apply κ.outside
    rcases le_total s c with hl | hl
    · exact Or.inl (sub_nonpos.mpr hl)
    · right
      by_contra hn
      exact hs ⟨hl, by linarith only [hn]⟩
  have htr : (∫ s, κ.val (s + -c)) = ∫ s, κ.val s := integral_add_right_eq_self κ.val (-c)
  have hm : (∫ s, g s) = 1 := by
    simpa only [g, sub_eq_add_neg] using htr.trans κ.mass
  have hi' : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := hi.integrableOn
  have he : (∫ s, g s ∂positiveTime) = ∫ s, (Set.Ioi (0 : ℝ)).indicator g s := by
    rw [integral_indicator measurableSet_Ioi]
    rfl
  refine ⟨hi', ?_, ?_⟩
  · change (∫ s, g s ∂positiveTime) ≤ 1
    rw [he, ← hm]
    refine integral_mono ((integrable_indicator_iff measurableSet_Ioi).mpr hi') hi ?_
    intro s
    by_cases hs : s ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      exact κ.nonneg _
  · intro hc0
    have hid : (Set.Ioi (0 : ℝ)).indicator g = g := by
      funext s
      by_cases hs : s ∈ Set.Ioi (0 : ℝ)
      · exact Set.indicator_of_mem hs _
      · rw [Set.indicator_of_notMem hs]
        exact (κ.outside (s - c) (Or.inl (sub_nonpos.mpr
          ((le_of_not_gt hs).trans hc0)))).symm
    change (∫ s, g s ∂positiveTime) = 1
    rw [he, hid, hm]

def average (κ : ForwardKernel h) (F : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ s, F s * κ.val (s - c) ∂positiveTime

private theorem average_bound (κ : ForwardKernel h) {F : ℝ → ℝ} {M : ℝ}
    (hF : ∀ t, 0 ≤ t → |F t| ≤ M) (c : ℝ) : |κ.average F c| ≤ M := by
  obtain ⟨hi, hm, _⟩ := κ.shifted_mass c
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF 0 le_rfl)
  calc
    _ ≤ ∫ s, M * κ.val (s - c) ∂positiveTime := by
      refine abs_integral_of_ae_bound (f := fun s => F s * κ.val (s - c))
        (hi.const_mul M) ?_
      refine ae_positiveTime.mono fun s hs => ?_
      rw [abs_mul, abs_of_nonneg (κ.nonneg _)]
      exact mul_le_mul_of_nonneg_right (hF s hs.le) (κ.nonneg _)
    _ ≤ M := by
      rw [integral_const_mul]
      exact mul_le_of_le_one_right hM hm

/-- Convergence at a nonnegative observation time. The averaging interval
may start either at the observation time or up to one width before it. -/
private theorem average_tendsto (κ : ∀ n : ℕ, ForwardKernel (traceRadius n))
    {F : ℝ → ℝ} (hc : ContinuousOn F (Set.Ici (0 : ℝ)))
    (hi : Integrable F positiveTime) {t : ℝ} (ht : 0 ≤ t) (a : ℕ → ℝ)
    (ha : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ t ∧ t ≤ a n + traceRadius n) :
    Tendsto (fun n => (κ n).average F (a n)) atTop (𝓝 (F t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hct : Tendsto F (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 (F t)) := hc t ht
  have hnear := eventually_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp hct (ε / 2) (half_pos hε))
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [ha, eventually_traceRadius_lt hδ] with n hn hδn
  let g : ℝ → ℝ := fun s => (κ n).val (s - a n)
  obtain ⟨hg, _, hmass⟩ := (κ n).shifted_mass (a n)
  have hgv : (∫ s, g s ∂positiveTime) = 1 := hmass hn.1
  have hgi : Integrable g positiveTime := hg
  have hgc : Continuous g := (κ n).smooth.continuous.comp
    (continuous_id.sub continuous_const)
  obtain ⟨M, hM, _⟩ := (κ n).bounds
  have hfg : Integrable (fun s => F s * g s) positiveTime :=
    integrable_mul_bounded_real hi hgc.aestronglyMeasurable
      (Eventually.of_forall fun s => hM (s - a n))
  have he : (∫ s, (F s - F t) * g s ∂positiveTime) =
      (∫ s, F s * g s ∂positiveTime) - F t := by
    simp only [sub_mul]
    rw [integral_sub hfg (hgi.const_mul (F t)), integral_const_mul, hgv, mul_one]
  have herr : |∫ s, (F s - F t) * g s ∂positiveTime| ≤
      ∫ s, ε / 2 * g s ∂positiveTime := by
    refine abs_integral_of_ae_bound (f := fun s => (F s - F t) * g s)
      (hgi.const_mul (ε / 2)) ?_
    refine ae_positiveTime.mono fun s hs => ?_
    have hnneg : 0 ≤ g s := (κ n).nonneg _
    by_cases hz : g s = 0
    · simp [hz]
    have hl : 0 < s - a n := lt_of_not_ge fun h => hz ((κ n).outside _ (Or.inl h))
    have hu : s - a n < traceRadius n :=
      lt_of_not_ge fun h => hz ((κ n).outside _ (Or.inr h))
    have hm : s ∈ ball t δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hl, hn.2.2, hδn],
        by linarith only [hu, hn.2.1, hδn]⟩
    have hdist : dist (F s) (F t) < ε / 2 := hclose hm hs.le
    rw [Real.dist_eq] at hdist
    rw [abs_mul, abs_of_nonneg hnneg]
    exact mul_le_mul_of_nonneg_right hdist.le hnneg
  rw [he, integral_const_mul, hgv, mul_one] at herr
  rw [Real.dist_eq]
  exact herr.trans_lt (half_lt_self hε)

end ForwardKernel

end TimeKernels

section SynchronizedTime

/-- Weak time inequality for a spatially tested nonnegative density.
D includes all derivatives of the spatial test and the source. Tests in
this definition may be unbounded at infinity because the original
spatial test has bounded support also in time. -/
structure TimeAction (F D : ℝ → ℝ) : Prop where
  continuous : ContinuousOn F (Set.Ici (0 : ℝ))
  nonneg : ∀ t, 0 ≤ t → 0 ≤ F t
  bounded : ∃ M : ℝ, ∀ t, 0 ≤ t → |F t| ≤ M
  mass : Integrable F positiveTime
  rate : Integrable D positiveTime
  test : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → (∀ t, 0 ≤ t → 0 ≤ η t) →
    0 ≤ F 0 * η 0 + (∫ t, D t * η t + F t * deriv η t ∂positiveTime)

private def clockTensor (F G k : ℝ → ℝ) (t s : ℝ) : ℝ := F t * G s * k (s - t)

/-- A bounded continuous kernel preserves integrability of a tensor
product, including its individual sections. -/
private theorem clockTensor_integrable {F G k : ℝ → ℝ} {M : ℝ}
    (hF : Integrable F positiveTime) (hG : Integrable G positiveTime)
    (hk : Continuous k) (hm : ∀ x, |k x| ≤ M) :
    (∀ s, Integrable (fun t => clockTensor F G k t s) positiveTime) ∧
    (∀ t, Integrable (clockTensor F G k t) positiveTime) ∧
    Integrable (Function.uncurry (clockTensor F G k)) (positiveTime.prod positiveTime) := by
  let _ : SigmaFinite positiveTime := by unfold positiveTime; infer_instance
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have hc : Continuous (fun t : ℝ => k (s - t)) :=
      hk.comp (continuous_const.sub continuous_id)
    exact integrable_mul_bounded_real (hF.mul_const (G s)) hc.aestronglyMeasurable
      (Eventually.of_forall fun t => hm (s - t))
  · intro t
    have hc : Continuous (fun s : ℝ => k (s - t)) :=
      hk.comp (continuous_id.sub continuous_const)
    exact integrable_mul_bounded_real (hG.const_mul (F t)) hc.aestronglyMeasurable
      (Eventually.of_forall fun s => hm (s - t))
  · have hi : Integrable (fun z : ℝ × ℝ => F z.1 * G z.2)
        (positiveTime.prod positiveTime) := hF.mul_prod hG
    have hc : Continuous (fun z : ℝ × ℝ => k (z.2 - z.1)) :=
      hk.comp (continuous_snd.sub continuous_fst)
    exact integrable_mul_bounded_real hi hc.aestronglyMeasurable
      (Eventually.of_forall fun z => hm (z.2 - z.1))

namespace TimeAction

variable {F G f g : ℝ → ℝ}

set_option maxHeartbeats 1200000 in
/-- Double the time variable at a fixed positive kernel width. The two
kernel derivative integrals cancel exactly by Fubini. The initial trace
of G is multiplied by the kernel on the negative half-line and vanishes.
The remaining initial term averages G immediately to the right of zero. -/
private theorem pair_at_scale (hF : TimeAction F f) (hG : TimeAction G g)
    {h : ℝ} (κ : ForwardKernel h) :
    Integrable (fun t => f t * κ.average G t) positiveTime ∧
    Integrable (fun s => g s * κ.average F (s - h)) positiveTime ∧
    0 ≤ F 0 * κ.average G 0 + (∫ t, f t * κ.average G t ∂positiveTime) +
      (∫ s, g s * κ.average F (s - h) ∂positiveTime) := by
  let _ : SigmaFinite positiveTime := by unfold positiveTime; infer_instance
  obtain ⟨M, hM, hdM⟩ := κ.bounds
  have hk := contDiff_one_iff_deriv.mp κ.smooth
  let P := clockTensor f G κ.val
  let Q := clockTensor F g κ.val
  let D := clockTensor F G (deriv κ.val)
  have hp := clockTensor_integrable hF.rate hG.mass κ.smooth.continuous hM
  have hq := clockTensor_integrable hF.mass hG.rate κ.smooth.continuous hM
  have hd := clockTensor_integrable hF.mass hG.mass hk.2 hdM
  have hP : Integrable (Function.uncurry P) (positiveTime.prod positiveTime) := hp.2.2
  have hQ : Integrable (Function.uncurry Q) (positiveTime.prod positiveTime) := hq.2.2
  have hD : Integrable (Function.uncurry D) (positiveTime.prod positiveTime) := hd.2.2
  have hleft : ∀ᵐ s ∂positiveTime, 0 ≤ F 0 * (G s * κ.val s) +
      (∫ t, P t s ∂positiveTime) - (∫ t, D t s ∂positiveTime) := by
    refine ae_positiveTime.mono fun s hs => ?_
    let η : ℝ → ℝ := fun t => κ.val (s - t)
    have hη : ContDiff ℝ 1 η := κ.smooth.comp
      (show ContDiff ℝ 1 (fun t : ℝ => s - t) by fun_prop)
    have hη0 : η 0 = κ.val s := by simp [η]
    have hηd (t : ℝ) : deriv η t = -(deriv κ.val (s - t)) := by
      have hh : HasDerivAt η (deriv κ.val (s - t) * (-1)) t :=
        (hk.1 (s - t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub s)
      rw [hh.deriv, mul_neg, mul_one]
    have hh := mul_nonneg (hF.test η hη (fun t _ => κ.nonneg _)) (hG.nonneg s hs.le)
    have hiP : Integrable (fun t => P t s) positiveTime := hp.1 s
    have hiD : Integrable (fun t => D t s) positiveTime := hd.1 s
    have he : (∫ t, f t * η t + F t * deriv η t ∂positiveTime) * G s =
        (∫ t, P t s ∂positiveTime) - (∫ t, D t s ∂positiveTime) := by
      rw [← integral_mul_const, ← integral_sub hiP hiD]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      change (f t * η t + F t * deriv η t) * G s =
        f t * G s * κ.val (s - t) - F t * G s * deriv κ.val (s - t)
      rw [hηd]
      unfold η
      ring
    rw [add_mul, hη0, he] at hh
    linarith only [hh]
  have hright : ∀ᵐ t ∂positiveTime,
      0 ≤ (∫ s, Q t s ∂positiveTime) + (∫ s, D t s ∂positiveTime) := by
    refine ae_positiveTime.mono fun t ht => ?_
    let η : ℝ → ℝ := fun s => κ.val (s - t)
    have hη : ContDiff ℝ 1 η := κ.smooth.comp
      (show ContDiff ℝ 1 (fun s : ℝ => s - t) by fun_prop)
    have hη0 : η 0 = 0 := κ.outside _ (Or.inl (sub_nonpos.mpr ht.le))
    have hηd (s : ℝ) : deriv η s = deriv κ.val (s - t) := by
      have hh : HasDerivAt η (deriv κ.val (s - t) * 1) s :=
        (hk.1 (s - t)).hasDerivAt.comp s ((hasDerivAt_id' s).sub_const t)
      rw [hh.deriv, mul_one]
    have hh := mul_nonneg (hF.nonneg t ht.le) (hG.test η hη (fun s _ => κ.nonneg _))
    rw [hη0, mul_zero, zero_add] at hh
    have hiQ : Integrable (Q t) positiveTime := hq.2.1 t
    have hiD : Integrable (D t) positiveTime := hd.2.1 t
    have he : F t * (∫ s, g s * η s + G s * deriv η s ∂positiveTime) =
        (∫ s, Q t s ∂positiveTime) + (∫ s, D t s ∂positiveTime) := by
      rw [← integral_const_mul, ← integral_add hiQ hiD]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      change F t * (g s * η s + G s * deriv η s) =
        F t * g s * κ.val (s - t) + F t * G s * deriv κ.val (s - t)
      rw [hηd]
      unfold η
      ring
    rwa [he] at hh
  have hPr : Integrable (fun t => ∫ s, P t s ∂positiveTime) positiveTime :=
    hP.integral_prod_left
  have hPc : Integrable (fun s => ∫ t, P t s ∂positiveTime) positiveTime :=
    hP.integral_prod_right
  have hQr : Integrable (fun t => ∫ s, Q t s ∂positiveTime) positiveTime :=
    hQ.integral_prod_left
  have hQc : Integrable (fun s => ∫ t, Q t s ∂positiveTime) positiveTime :=
    hQ.integral_prod_right
  have hDr : Integrable (fun t => ∫ s, D t s ∂positiveTime) positiveTime :=
    hD.integral_prod_left
  have hDc : Integrable (fun s => ∫ t, D t s ∂positiveTime) positiveTime :=
    hD.integral_prod_right
  have hGκ : Integrable (fun s => G s * κ.val s) positiveTime :=
    integrable_mul_bounded_real hG.mass κ.smooth.continuous.aestronglyMeasurable
      (Eventually.of_forall hM)
  have hstart : Integrable (fun s => F 0 * (G s * κ.val s)) positiveTime :=
    hGκ.const_mul _
  have hsum : Integrable (fun s => F 0 * (G s * κ.val s) +
      (∫ t, P t s ∂positiveTime)) positiveTime := hstart.add hPc
  have hl := integral_nonneg_of_ae hleft
  have hr := integral_nonneg_of_ae hright
  rw [integral_sub hsum hDc, integral_add hstart hPc, integral_const_mul] at hl
  rw [integral_add hQr hDr] at hr
  have hps : (∫ t, (∫ s, P t s ∂positiveTime) ∂positiveTime) =
      ∫ s, (∫ t, P t s ∂positiveTime) ∂positiveTime := integral_integral_swap hP
  have hqs : (∫ t, (∫ s, Q t s ∂positiveTime) ∂positiveTime) =
      ∫ s, (∫ t, Q t s ∂positiveTime) ∂positiveTime := integral_integral_swap hQ
  have hds : (∫ t, (∫ s, D t s ∂positiveTime) ∂positiveTime) =
      ∫ s, (∫ t, D t s ∂positiveTime) ∂positiveTime := integral_integral_swap hD
  have hrow : (fun t => ∫ s, P t s ∂positiveTime) =
      (fun t => f t * κ.average G t) := by
    funext t
    simp only [P, clockTensor, mul_assoc, integral_const_mul, ForwardKernel.average]
  have hcol : (fun s => ∫ t, Q t s ∂positiveTime) =
      (fun s => g s * κ.average F (s - h)) := by
    funext s
    unfold ForwardKernel.average
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change F t * g s * κ.val (s - t) = g s * (F t * κ.val (t - (s - h)))
    rw [← κ.reflect (s - t), show h - (s - t) = t - (s - h) by ring]
    ring
  have hzero : κ.average G 0 = ∫ s, G s * κ.val s ∂positiveTime := by
    simp only [ForwardKernel.average, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrow]
    exact hPr
  · rw [← hcol]
    exact hQc
  · rw [hzero, ← hrow, ← hcol]
    linarith only [hl, hr, hps, hqs, hds]

/-- Pass a one-sided average through an integrable rate. The possible
loss of kernel mass at the initial boundary is harmless for the rate
integral, since its time measure is restricted to positive times. -/
private theorem averaged_rate_tendsto (hF : TimeAction F f)
    (κ : ∀ n : ℕ, ForwardKernel (traceRadius n)) {g : ℝ → ℝ}
    (hg : Integrable g positiveTime) (a : ℕ → ℝ → ℝ)
    (ha : ∀ t, 0 < t → ∀ᶠ n in atTop,
      0 ≤ a n t ∧ a n t ≤ t ∧ t ≤ a n t + traceRadius n)
    (hi : ∀ n, Integrable (fun t => g t * (κ n).average F (a n t)) positiveTime) :
    Tendsto (fun n => ∫ t, g t * (κ n).average F (a n t) ∂positiveTime)
      atTop (𝓝 (∫ t, g t * F t ∂positiveTime)) := by
  obtain ⟨M, hM⟩ := hF.bounded
  refine tendsto_integral_of_dominated_convergence (fun t => M * ‖g t‖)
    (fun n => (hi n).aestronglyMeasurable) (hg.norm.const_mul M) ?_ ?_
  · intro n
    refine Eventually.of_forall fun t => ?_
    rw [norm_mul, mul_comm, Real.norm_eq_abs ((κ n).average F (a n t))]
    exact mul_le_mul_of_nonneg_right ((κ n).average_bound hM _) (norm_nonneg _)
  · refine ae_positiveTime.mono fun t ht => ?_
    exact (ForwardKernel.average_tendsto κ hF.continuous hF.mass ht.le
      (fun n => a n t) (ha t ht)).const_mul (g t)

/-- Product inequality at a common time. Each rate is paired with the
other density. The proof uses only the weak scalar inequalities and
continuity of the two masses, with no time derivative of either mass. -/
theorem synchronized (hF : TimeAction F f) (hG : TimeAction G g) :
    Integrable (fun t => f t * G t + g t * F t) positiveTime ∧
    0 ≤ F 0 * G 0 + (∫ t, f t * G t + g t * F t ∂positiveTime) := by
  let κ : ∀ n : ℕ, ForwardKernel (traceRadius n) :=
    fun n => Classical.choice (forwardKernel_nonempty (traceRadius_pos n))
  have hpair (n : ℕ) := hF.pair_at_scale hG (κ n)
  have hright (t : ℝ) (ht : 0 ≤ t) : ∀ᶠ n in atTop,
      0 ≤ t ∧ t ≤ t ∧ t ≤ t + traceRadius n :=
    Eventually.of_forall fun n => ⟨ht, le_rfl, le_add_of_nonneg_right (traceRadius_pos n).le⟩
  have hleft (t : ℝ) (ht : 0 < t) : ∀ᶠ n in atTop,
      0 ≤ t - traceRadius n ∧ t - traceRadius n ≤ t ∧
        t ≤ t - traceRadius n + traceRadius n := by
    filter_upwards [eventually_traceRadius_lt ht] with n hn
    exact ⟨sub_nonneg.mpr hn.le, sub_le_self _ (traceRadius_pos n).le,
      le_of_eq (sub_add_cancel _ _).symm⟩
  have hstart := ForwardKernel.average_tendsto κ hG.continuous hG.mass
    (t := 0) le_rfl (fun _ => 0) (hright 0 le_rfl)
  have hp := hG.averaged_rate_tendsto κ hF.rate (fun _ t => t)
    (fun t ht => hright t ht.le) (fun n => (hpair n).1)
  have hq := hF.averaged_rate_tendsto κ hG.rate (fun n t => t - traceRadius n)
    hleft (fun n => (hpair n).2.1)
  obtain ⟨M, hM⟩ := hG.bounded
  obtain ⟨B, hB⟩ := hF.bounded
  have hi : Integrable (fun t => f t * G t) positiveTime :=
    integrable_mul_bounded_real hF.rate hG.mass.aestronglyMeasurable
      (ae_positiveTime.mono fun t ht => hM t ht.le)
  have hj : Integrable (fun t => g t * F t) positiveTime :=
    integrable_mul_bounded_real hG.rate hF.mass.aestronglyMeasurable
      (ae_positiveTime.mono fun t ht => hB t ht.le)
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, ← add_assoc]
  apply ge_of_tendsto (((hstart.const_mul (F 0)).add hp).add hq)
  exact Eventually.of_forall fun n => (hpair n).2.2

end TimeAction

end SynchronizedTime

end

end FE260

namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

section TestedMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {N d : ℕ} {μ : Measure (Fin N → E)}
  {w φ : ℝ → (Fin N → E) → ℝ}

/-- The two scalar functions obtained by spatially integrating a density
against its test and by integrating the full weak integrand. -/
def testedMass (μ : Measure (Fin N → E)) (w φ : ℝ → (Fin N → E) → ℝ)
    (t : ℝ) : ℝ := ∫ X, w t X * φ t X ∂μ

def testedRate (μ : Measure (Fin N → E)) (w : ℝ → (Fin N → E) → ℝ)
    (Q : ℝ → (Fin N → E) → Fin N → E) (S φ : ℝ → (Fin N → E) → ℝ)
    (t : ℝ) : ℝ := ∫ X, entropyIntegrand φ t X (w t X) (Q t X) (S t X) ∂μ

private theorem test_zero_outside_ball {R : ℝ}
    (hout : ∀ u : ℝ, 0 ≤ u → ∀ X : Fin N → E,
      R ≤ u ∨ (∃ i, R ≤ ‖X i‖) → φ u X = 0)
    {n : ℕ} (hn : R < (n : ℝ)) {t : ℝ} (ht : 0 ≤ t)
    {X : Fin N → E} (hX : X ∉ closedBall (0 : Fin N → E) (n : ℝ)) : φ t X = 0 := by
  apply hout t ht X
  right
  by_contra h
  apply hX
  rw [mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr
  intro i
  exact (lt_of_not_ge fun hi => h ⟨i, hi⟩).le.trans hn.le

set_option maxHeartbeats 1000000 in
/-- Local L¹ continuity is sufficient for continuity of every spatially
tested mass. The estimate uses a single compact cylinder near the
observation time and does not require a global bound on the solution. -/
theorem TimeContinuousLocalL1.testedMass_continuous
    (hw : TimeContinuousLocalL1 μ w) (hφ : IsBalanceTest φ) :
    ContinuousOn (testedMass μ w φ) (Set.Ici (0 : ℝ)) := by
  obtain ⟨R, _, hout⟩ := hφ.2
  obtain ⟨n, hn⟩ := exists_nat_gt R
  let B := closedBall (0 : Fin N → E) (n : ℝ)
  let ν := μ.restrict B
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hmass (s : ℝ) (hs : 0 ≤ s) :
      testedMass μ w φ s = ∫ X, w s X * φ s X ∂ν := by
    change (∫ X, w s X * φ s X ∂μ) = ∫ X in B, w s X * φ s X ∂μ
    rw [← integral_indicator hB]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    by_cases hx : X ∈ B
    · exact (Set.indicator_of_mem hx (fun Y : Fin N → E => w s Y * φ s Y)).symm
    · rw [Set.indicator_of_notMem hx]
      change w s X * φ s X = 0
      rw [test_zero_outside_ball hout hn hs hx, mul_zero]
  have hmul (s : ℝ) (hs : 0 ≤ s) : Integrable (fun X => w s X * φ s X) ν :=
    (balance_test_mul_integrable hφ hs (hw.integrable s hs)).integrableOn (s := B)
  intro T hT
  change 0 ≤ T at hT
  let H : ℝ × (Fin N → E) → ℝ := fun z => φ z.1 z.2
  let D := Set.Icc (0 : ℝ) (T + 1) ×ˢ B
  have hc : Continuous H := hφ.1.continuous
  have hD : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hlt : T < T + 1 := lt_add_of_pos_right _ zero_lt_one
  have hne : D.Nonempty :=
    ⟨(T, 0), ⟨hT, hlt.le⟩, mem_closedBall_self (Nat.cast_nonneg n)⟩
  obtain ⟨z, _, hmax⟩ := hD.exists_isMaxOn hne hc.norm.continuousOn
  let M := ‖H z‖
  have hM : 0 ≤ M := norm_nonneg _
  have hwT : Integrable (w T) ν := hw.integrable T hT n
  have hwabs : Integrable (fun X => |w T X|) ν := by
    simpa only [Real.norm_eq_abs] using hwT.norm
  let I := ∫ X, |w T X| ∂ν
  have hI : 0 ≤ I := integral_nonneg fun X => abs_nonneg _
  have hlim : Tendsto (fun s => M * (∫ X, |w s X - w T X| ∂ν))
      (𝓝[Set.Ici (0 : ℝ)] T) (𝓝 0) := by
    simpa only [mul_zero] using (hw.converges T hT n).const_mul M
  change Tendsto (testedMass μ w φ) (𝓝[Set.Ici (0 : ℝ)] T) (𝓝 (testedMass μ w φ T))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := (ε / 2) / (I + 1)
  have hIp : 0 < I + 1 := add_pos_of_nonneg_of_pos hI zero_lt_one
  have hη : 0 < η := div_pos (half_pos hε) hIp
  have hηI : η * (I + 1) = ε / 2 := div_mul_cancel₀ _ hIp.ne'
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hD.uniformContinuousOn_of_continuous hc.continuousOn) η hη
  have htime : ∀ᶠ s in 𝓝[Set.Ici (0 : ℝ)] T, s < T + 1 :=
    (show ∀ᶠ s in 𝓝 T, s < T + 1 from Iio_mem_nhds hlt).filter_mono nhdsWithin_le_nhds
  have hball : ∀ᶠ s in 𝓝[Set.Ici (0 : ℝ)] T, s ∈ ball T δ :=
    (show ∀ᶠ s in 𝓝 T, s ∈ ball T δ from ball_mem_nhds T hδ).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, htime, hball,
    hlim.eventually (Iio_mem_nhds (half_pos hε))] with s hs hs' hsδ hsmall
  change 0 ≤ s at hs
  change M * (∫ X, |w s X - w T X| ∂ν) < ε / 2 at hsmall
  have hws : Integrable (w s) ν := hw.integrable s hs n
  have hdiff : Integrable (fun X => |w s X - w T X|) ν := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hws.sub hwT).norm
  have hdom : ∀ᵐ X ∂ν, |w s X * φ s X - w T X * φ T X| ≤
      M * |w s X - w T X| + η * |w T X| := by
    filter_upwards [ae_restrict_mem hB] with X hx
    have hsD : (s, X) ∈ D := ⟨⟨hs, hs'.le⟩, hx⟩
    have htD : (T, X) ∈ D := ⟨⟨hT, hlt.le⟩, hx⟩
    have hab : |φ s X| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact hmax hsD
    have hd : dist (s, X) (T, X) < δ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt (mem_ball.mp hsδ) hδ
    have hcl : dist (φ s X) (φ T X) < η := hnear (s, X) hsD (T, X) htD hd
    rw [Real.dist_eq] at hcl
    have he : w s X * φ s X - w T X * φ T X =
        φ s X * (w s X - w T X) + (φ s X - φ T X) * w T X := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hab (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hcl.le (abs_nonneg _))
  rw [Real.dist_eq, hmass s hs, hmass T hT, ← integral_sub (hmul s hs) (hmul T hT)]
  have h₁ := hdiff.const_mul M
  have h₂ := hwabs.const_mul η
  refine (abs_integral_of_ae_bound
    (f := fun X => w s X * φ s X - w T X * φ T X)
    (g := fun X => M * |w s X - w T X| + η * |w T X|)
    (h₁.add h₂) hdom).trans_lt ?_
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]
  change M * (∫ X, |w s X - w T X| ∂ν) + η * I < ε
  linarith only [hsmall, hηI, hη]

/-- A continuous mass with bounded support in positive time is both
bounded and integrable on the positive half-line. -/
private theorem halfline_compact_mass {F : ℝ → ℝ} {R : ℝ}
    (hc : ContinuousOn F (Set.Ici (0 : ℝ))) (hR : 0 < R)
    (hout : ∀ t, R ≤ t → F t = 0) :
    (∃ M : ℝ, ∀ t, 0 ≤ t → |F t| ≤ M) ∧ Integrable F positiveTime := by
  have hsub : Set.Icc (0 : ℝ) R ⊆ Set.Ici 0 := fun _ h => h.1
  have hC : ContinuousOn F (Set.Icc (0 : ℝ) R) := hc.mono hsub
  have hne : (Set.Icc (0 : ℝ) R).Nonempty := ⟨0, le_rfl, hR.le⟩
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn hne hC.norm
  constructor
  · refine ⟨‖F z‖, fun t ht => ?_⟩
    rw [← Real.norm_eq_abs]
    rcases le_or_gt t R with h | h
    · exact hz ⟨ht, h⟩
    · rw [hout t h.le, norm_zero]
      exact norm_nonneg _
  · have hi : IntegrableOn F (Set.Icc (0 : ℝ) R) volume := hC.integrableOn_Icc
    have hind := (integrable_indicator_iff measurableSet_Icc).mpr hi
    have hi' : Integrable ((Set.Icc (0 : ℝ) R).indicator F) positiveTime :=
      hind.integrableOn
    refine hi'.congr (ae_positiveTime.mono fun t ht => ?_)
    by_cases h : t ∈ Set.Icc (0 : ℝ) R
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_notMem h]
      exact (hout t (le_of_not_gt fun h' => h ⟨ht.le, h'.le⟩)).symm

set_option maxHeartbeats 800000 in
/-- Multiplication by an arbitrary nonnegative C¹ function of time gives
the scalar weak inequality for the spatially tested mass. The product
rule retains the original source and the full line derivative. -/
theorem TimeContinuousLocalL1.tested_action
    {Q : ℝ → (Fin N → E) → Fin N → E} {S : ℝ → (Fin N → E) → ℝ}
    (hw : TimeContinuousLocalL1 μ w) (hn : ∀ t X, 0 ≤ w t X)
    (he : ∀ ψ : ℝ → (Fin N → E) → ℝ, IsEntropyTest 1 ψ → TestedInequality μ w Q S ψ)
    (hφ : IsEntropyTest 1 φ) :
    TimeAction (testedMass μ w φ) (testedRate μ w Q S φ) := by
  have hbal : IsBalanceTest φ := ⟨hφ.1, hφ.2.2⟩
  have hc := hw.testedMass_continuous hbal
  obtain ⟨R, hR, hout⟩ := hφ.2.2
  have hz (t : ℝ) (ht : R ≤ t) : testedMass μ w φ t = 0 := by
    have hzero (X : Fin N → E) : φ t X = 0 := hout t (hR.le.trans ht) X (Or.inl ht)
    simp only [testedMass, hzero, mul_zero, integral_zero]
  obtain ⟨hb, hi⟩ := halfline_compact_mass hc hR hz
  have hbase := he φ hφ
  refine ⟨hc, ?_, hb, hi, hbase.2.1, ?_⟩
  · intro t ht
    exact integral_nonneg fun X => mul_nonneg (hn t X) (hφ.2.1 t ht X)
  · intro η hη hηp
    let ψ : ℝ → (Fin N → E) → ℝ := fun t X => φ t X * η t
    have hη' : ContDiff ℝ 1 (fun z : ℝ × (Fin N → E) => η z.1) :=
      hη.comp contDiff_fst
    have hψ : IsEntropyTest 1 ψ := by
      refine ⟨hφ.1.mul hη', fun t ht X => mul_nonneg (hφ.2.1 t ht X) (hηp t ht),
        R, hR, ?_⟩
      intro t ht X hX
      unfold ψ
      rw [hout t ht X hX, zero_mul]
    let d := fun t X => entropyIntegrand φ t X (w t X) (Q t X) (S t X)
    let d' := fun t X => entropyIntegrand ψ t X (w t X) (Q t X) (S t X)
    have hidentity (t : ℝ) : d' t = fun X => d t X * η t + w t X * φ t X * deriv η t := by
      funext X
      have h := entropyIntegrand_product (φ := φ) (ψ := fun u _ => η u)
        hφ.1 hη' t X (w t X) (Q t X) (S t X)
      have hconst : deriv (fun _ : ℝ => η t) 0 = 0 :=
        (hasDerivAt_const (0 : ℝ) (η t)).deriv
      change d' t X = d t X * η t + φ t X *
        (w t X * deriv η t + deriv (fun _ : ℝ => η t) 0) at h
      rw [hconst, add_zero] at h
      exact h.trans (by ring)
    have hstart : (∫ X, w 0 X * ψ 0 X ∂μ) = testedMass μ w φ 0 * η 0 := by
      simp only [ψ, ← mul_assoc, integral_mul_const, testedMass]
    have hrate : (fun t => ∫ X, d' t X ∂μ) =ᵐ[positiveTime]
        (fun t => testedRate μ w Q S φ t * η t + testedMass μ w φ t * deriv η t) := by
      refine (ae_positiveTime.and hbase.1).mono fun t ht => ?_
      have hd : Integrable (d t) μ := ht.2
      have hm := balance_test_mul_integrable hbal ht.1.le (hw.integrable t ht.1.le)
      change (∫ X, d' t X ∂μ) = (∫ X, d t X ∂μ) * η t +
        (∫ X, w t X * φ t X ∂μ) * deriv η t
      rw [hidentity t, integral_add (hd.mul_const (η t)) (hm.mul_const (deriv η t)),
        integral_mul_const, integral_mul_const]
    have htest : 0 ≤ (∫ X, w 0 X * ψ 0 X ∂μ) +
        (∫ t, (∫ X, d' t X ∂μ) ∂positiveTime) := (he ψ hψ).2.2
    rw [hstart, integral_congr_ae hrate] at htest
    exact htest

/-- Two one-sided entropy inequalities at a common time, derived from
the original initial-value formulation. The two spatial tests are
independent and can be localized on opposite sides of a moving point.
This is the separable spatial-test case of the ordered-pair argument. -/
theorem KruzhkovSolution.synchronized_sides [NeZero N]
    {lo hi K L p q : ℝ} {e : OrthonormalBasis (Fin d) ℝ E}
    {s₀ : Law E → ℝ} {b : ℝ → ℝ → E → E}
    {v ψ : ℝ → (Fin N → E) → ℝ}
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi)
    (hφ : IsEntropyTest 1 φ) (hψ : IsEntropyTest 1 ψ) :
    let ν := configurationLebesgue N e
    let l := fun t X => sideDensity (-1) q (v t X)
    let u := fun t X => sideDensity 1 p (v t X)
    let F := testedMass ν l φ
    let G := testedMass ν u ψ
    let f := testedRate ν l (sideFlux b v (-1) q) (sideSource e b v (-1) q) φ
    let g := testedRate ν u (sideFlux b v 1 p) (sideSource e b v 1 p) ψ
    Integrable (fun t => f t * G t + g t * F t) positiveTime ∧
      0 ≤ F 0 * G 0 + (∫ t, f t * G t + g t * F t ∂positiveTime) := by
  have hl := (hv.time.side (σ := -1) (Or.inr rfl) q).tested_action
    (Q := sideFlux b v (-1) q) (S := sideSource e b v (-1) q)
    (fun t X => sideDensity_nonneg (σ := -1) (Or.inr rfl) q (v t X))
    (fun _ h => hv.side_inequality hb hq (-1) h) hφ
  have hu := (hv.time.side (σ := 1) (Or.inl rfl) p).tested_action
    (Q := sideFlux b v 1 p) (S := sideSource e b v 1 p)
    (fun t X => sideDensity_nonneg (σ := 1) (Or.inl rfl) p (v t X))
    (fun _ h => hv.side_inequality hb hp 1 h) hψ
  exact hl.synchronized hu

end TestedMass

end

end FE260



namespace FE260

noncomputable section

open Filter Metric
open scoped Topology

namespace OrderedScalar

section GridCuts

/-- In orientation -1 the cutoff must vanish sufficiently far to the
right. In orientation 1 it must vanish sufficiently far to the left. -/
structure HalfCut (σ : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 χ
  nonneg : ∀ x, 0 ≤ χ x
  outside : ∃ R : ℝ, ∀ x, R ≤ -(σ * x) → χ x = 0

private theorem zero_halfCut (σ : ℝ) : HalfCut σ (fun _ => 0) :=
  ⟨contDiff_const, fun _ => le_rfl, 0, fun _ _ => rfl⟩

def unitPrefix (κ : ForwardKernel 1) (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, κ.val u

private theorem unitPrefix_deriv (κ : ForwardKernel 1) (x : ℝ) :
    HasDerivAt (unitPrefix κ) (κ.val x) x :=
  picard_integral_deriv κ.smooth.continuous 0 x

private theorem unitPrefix_smooth (κ : ForwardKernel 1) :
    ContDiff ℝ 1 (unitPrefix κ) := by
  have hd : deriv (unitPrefix κ) = κ.val := funext fun x => (unitPrefix_deriv κ x).deriv
  rw [contDiff_one_iff_deriv, hd]
  exact ⟨fun x => (unitPrefix_deriv κ x).differentiableAt, κ.smooth.continuous⟩

private theorem unitPrefix_left (κ : ForwardKernel 1) {x : ℝ} (hx : x ≤ 0) :
    unitPrefix κ x = 0 := by
  have he : (∫ u in (0 : ℝ)..x, κ.val u) = ∫ _u in (0 : ℝ)..x, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    change min (0 : ℝ) x ≤ u ∧ u ≤ max (0 : ℝ) x at hu
    rw [max_eq_left hx] at hu
    exact κ.outside u (Or.inl hu.2)
  unfold unitPrefix
  rw [he]
  simp

private theorem unitPrefix_one (κ : ForwardKernel 1) : unitPrefix κ 1 = 1 := by
  have he : (Set.Ioc (0 : ℝ) 1).indicator κ.val = κ.val := by
    funext x
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · exact Set.indicator_of_mem hx κ.val
    rw [Set.indicator_of_notMem hx]
    symm
    apply κ.outside
    rcases le_or_gt x 0 with hl | hl
    · exact Or.inl hl
    · exact Or.inr (le_of_not_gt fun hu => hx ⟨hl, hu.le⟩)
  unfold unitPrefix
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc,
    he, κ.mass]

private theorem unitPrefix_right (κ : ForwardKernel 1) {x : ℝ} (hx : 1 ≤ x) :
    unitPrefix κ x = 1 := by
  have he : (∫ u in (1 : ℝ)..x, κ.val u) = ∫ _u in (1 : ℝ)..x, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    change min (1 : ℝ) x ≤ u ∧ u ≤ max (1 : ℝ) x at hu
    rw [min_eq_left hx] at hu
    exact κ.outside u (Or.inr hu.1)
  have hh : unitPrefix κ 1 + (∫ u in (1 : ℝ)..x, κ.val u) = unitPrefix κ x :=
    intervalIntegral.integral_add_adjacent_intervals
      (κ.smooth.continuous.intervalIntegrable _ _) (κ.smooth.continuous.intervalIntegrable _ _)
  simpa [he, unitPrefix_one] using hh.symm

private theorem unitPrefix_range (κ : ForwardKernel 1) (x : ℝ) :
    unitPrefix κ x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_or_gt x 0 with hl | hl
  · rw [unitPrefix_left κ hl]
    exact ⟨le_rfl, zero_le_one⟩
  rcases le_or_gt 1 x with hu | hu
  · rw [unitPrefix_right κ hu]
    exact ⟨zero_le_one, le_rfl⟩
  have hm : MonotoneOn (unitPrefix κ) (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (unitPrefix_smooth κ).continuous.continuousOn ?_ ?_
    · exact fun y _ => (unitPrefix_deriv κ y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(unitPrefix_deriv κ y).deriv]
      exact κ.nonneg _
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hl.le, hu.le⟩
  have h₁ := hm (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩) hx hl.le
  have h₂ := hm hx (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) hu.le
  rw [unitPrefix_left κ le_rfl] at h₁
  rw [unitPrefix_one] at h₂
  exact ⟨h₁, h₂⟩

/-- A decreasing step, the negative of its derivative, and the
nonnegative difference of two adjacent steps. -/
def gridStep (κ : ForwardKernel 1) (δ s x : ℝ) : ℝ :=
  1 - unitPrefix κ ((x - s) * δ⁻¹)

def gridBump (κ : ForwardKernel 1) (δ s x : ℝ) : ℝ :=
  κ.val ((x - s) * δ⁻¹) * δ⁻¹

def gridCell (κ : ForwardKernel 1) (δ s x : ℝ) : ℝ :=
  gridStep κ δ (s + δ) x - gridStep κ δ s x

variable {δ : ℝ}

private theorem gridStep_smooth (κ : ForwardKernel 1) (δ s : ℝ) :
    ContDiff ℝ 1 (gridStep κ δ s) := by
  have hg : ContDiff ℝ 1 (fun x : ℝ => (x - s) * δ⁻¹) := by fun_prop
  exact contDiff_const.sub ((unitPrefix_smooth κ).comp hg)

private theorem compose_real_curves {f g : ℝ → ℝ} {x u w : ℝ}
    (hf : HasDerivAt f u x) (hg : HasDerivAt g w (f x)) :
    HasDerivAt (fun t => g (f t)) (w * u) x := by
  have hh := hg.comp x hf
  exact hh

private theorem gridStep_deriv (κ : ForwardKernel 1) (δ s x : ℝ) :
    HasDerivAt (gridStep κ δ s) (-gridBump κ δ s x) x := by
  let g : ℝ → ℝ := fun y => (y - s) * δ⁻¹
  have hl : HasDerivAt g δ⁻¹ x := by
    have hlin := ((hasDerivAt_id' x).sub_const s).mul_const δ⁻¹
    rw [one_mul] at hlin
    exact hlin
  have hc := compose_real_curves hl (unitPrefix_deriv κ (g x))
  exact hc.const_sub 1

private theorem gridCell_deriv (κ : ForwardKernel 1) (δ s x : ℝ) :
    deriv (gridCell κ δ s) x = gridBump κ δ s x - gridBump κ δ (s + δ) x := by
  have hd : HasDerivAt (gridCell κ δ s)
      (-gridBump κ δ (s + δ) x - -gridBump κ δ s x) x :=
    (gridStep_deriv κ δ (s + δ) x).sub (gridStep_deriv κ δ s x)
  rw [hd.deriv]
  ring

theorem gridStep_range (κ : ForwardKernel 1) (δ s x : ℝ) :
    gridStep κ δ s x ∈ Set.Icc (0 : ℝ) 1 := by
  have hh := unitPrefix_range κ ((x - s) * δ⁻¹)
  exact ⟨sub_nonneg.mpr hh.2, sub_le_self _ hh.1⟩

theorem gridStep_left (κ : ForwardKernel 1) (hδ : 0 < δ) {s x : ℝ} (hx : x ≤ s) :
    gridStep κ δ s x = 1 := by
  have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (inv_pos.mpr hδ).le
  rw [gridStep, unitPrefix_left κ hh, sub_zero]

theorem gridStep_right (κ : ForwardKernel 1) (hδ : 0 < δ) {s x : ℝ} (hx : s + δ ≤ x) :
    gridStep κ δ s x = 0 := by
  have hh : 1 ≤ (x - s) * δ⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hδ).mpr (by linarith only [hx])
  rw [gridStep, unitPrefix_right κ hh, sub_self]

theorem gridBump_zero (κ : ForwardKernel 1) (hδ : 0 < δ) {s x : ℝ}
    (hx : x ≤ s ∨ s + δ ≤ x) : gridBump κ δ s x = 0 := by
  have hh : (x - s) * δ⁻¹ ≤ 0 ∨ 1 ≤ (x - s) * δ⁻¹ := by
    rcases hx with h | h
    · exact Or.inl (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (inv_pos.mpr hδ).le)
    · right
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hδ).mpr (by linarith only [h])
  rw [gridBump, κ.outside _ hh, zero_mul]

theorem gridCell_zero (κ : ForwardKernel 1) (hδ : 0 < δ) {s x : ℝ}
    (hx : x ≤ s ∨ s + 2 * δ ≤ x) : gridCell κ δ s x = 0 := by
  unfold gridCell
  rcases hx with hl | hr
  · rw [gridStep_left κ hδ (show x ≤ s + δ by linarith only [hl, hδ]),
      gridStep_left κ hδ hl, sub_self]
  · rw [gridStep_right κ hδ (show s + δ + δ ≤ x by linarith only [hr]),
      gridStep_right κ hδ (show s + δ ≤ x by linarith only [hr, hδ]), sub_self]

private theorem gridStep_halfCut (κ : ForwardKernel 1) (hδ : 0 < δ) (s : ℝ) :
    HalfCut (-1) (gridStep κ δ s) := by
  refine ⟨gridStep_smooth κ δ s, fun x => (gridStep_range κ δ s x).1, s + δ, ?_⟩
  intro x hx
  exact gridStep_right κ hδ (by linarith only [hx])

private theorem gridBump_halfCut (κ : ForwardKernel 1) (hδ : 0 < δ) (s : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : HalfCut σ (gridBump κ δ s) := by
  have hg : ContDiff ℝ 1 (fun x : ℝ => (x - s) * δ⁻¹) := by fun_prop
  refine ⟨(κ.smooth.comp hg).mul contDiff_const,
    fun x => mul_nonneg (κ.nonneg _) (inv_pos.mpr hδ).le, ?_⟩
  rcases hσ with rfl | rfl
  · exact ⟨-s, fun x hx => gridBump_zero κ hδ (Or.inl (by linarith only [hx]))⟩
  · exact ⟨s + δ, fun x hx => gridBump_zero κ hδ (Or.inr (by linarith only [hx]))⟩

private theorem gridCell_halfCut (κ : ForwardKernel 1) (hδ : 0 < δ) (s : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : HalfCut σ (gridCell κ δ s) := by
  refine ⟨(gridStep_smooth κ δ (s + δ)).sub (gridStep_smooth κ δ s), ?_, ?_⟩
  · intro x
    unfold gridCell
    rcases le_total x (s + δ) with h | h
    · rw [gridStep_left κ hδ h]
      exact sub_nonneg.mpr (gridStep_range κ δ s x).2
    · rw [gridStep_right κ hδ h, sub_zero]
      exact (gridStep_range κ δ (s + δ) x).1
  · rcases hσ with rfl | rfl
    · exact ⟨-s, fun x hx => gridCell_zero κ hδ (Or.inl (by linarith only [hx]))⟩
    · exact ⟨s + 2 * δ, fun x hx => gridCell_zero κ hδ (Or.inr (by linarith only [hx]))⟩

end GridCuts

section MovingTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {lo hi T K L h σ k : ℝ} {e : OrthonormalBasis (Fin 1) ℝ E}
  {b : ℝ → ℝ → E → E} {v : ℝ → Config E → ℝ}
  {Z : Config E} {P : ℝ → Config E} {α χ : ℝ → ℝ}

private theorem coord_abs (e : OrthonormalBasis (Fin 1) ℝ E) (X : Config E)
    (i : Fin 1) : |coord e X| = ‖X i‖ := by
  rw [Subsingleton.elim i (0 : Fin 1)]
  have hh := congrArg (fun y : E => ‖y‖) (one_axis_representation e 0 (X 0))
  change ‖X 0‖ = ‖inner ℝ (e 0) (X 0) • e 0‖ at hh
  rw [norm_smul, Real.norm_eq_abs, e.orthonormal.1 0, mul_one] at hh
  exact hh.symm

private theorem coord_smooth (e : OrthonormalBasis (Fin 1) ℝ E) :
    ContDiff ℝ 1 (coord e) := by
  let ℓ : E →L[ℝ] ℝ := innerSL ℝ (e 0)
  change ContDiff ℝ 1 (fun X : Config E => ℓ (X 0))
  fun_prop

private theorem coord_line (e : OrthonormalBasis (Fin 1) ℝ E) (X Q : Config E) :
    HasDerivAt (fun r : ℝ => coord e (X + r • Q)) (coord e Q) 0 := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).mul_const (coord e Q)).const_add (coord e X)
  simp only [one_mul] at hd
  simp only [coord, Pi.add_apply, Pi.smul_apply, inner_add_right, inner_smul_right]
  exact hd

/-- A globally C¹ scalar extension of the coordinate of a frozen path.
Only the values and velocities on its prescribed time interval matter. -/
structure Follows (e : OrthonormalBasis (Fin 1) ℝ E) (b : ℝ → ℝ → E → E)
    (T k : ℝ) (P : ℝ → Config E) (α : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 α
  agree : ∀ t ∈ Set.Icc 0 T, α t = coord e (P t)
  moves : ∀ t ∈ Set.Icc 0 T, deriv α t = speed e b t k (P t)

theorem exists_follows [CompleteSpace E]
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hk : k ∈ Set.Ioo lo hi) (hT : 0 ≤ T) (hP : IsFrozenTrajectory b T Z k P) :
    ∃ α : ℝ → ℝ, Follows e b T k P α := by
  let τ : ℝ → ℝ := fun u => min (max u 0) T
  have hτ (u : ℝ) : τ u ∈ Set.Icc 0 T :=
    ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩
  have hτid (u : ℝ) (hu : u ∈ Set.Icc 0 T) : τ u = u := by
    simp only [τ, max_eq_left hu.1, min_eq_left hu.2]
  have hτc : Continuous τ := (continuous_id.max continuous_const).min continuous_const
  have hpc : ContinuousOn (fun t => P t 0) (Set.Icc 0 T) :=
    fun t ht => (hP.2 t ht 0).continuousWithinAt
  have hpτ : Continuous (fun u => P (τ u) 0) := by
    apply continuousOn_univ.mp
    exact hpc.comp hτc.continuousOn (fun u _ => hτ u)
  let g : ℝ → E := fun u => b (τ u) k (P (τ u) 0)
  have hg : Continuous g := by
    have hc : Continuous (fun u => (τ u, k, P (τ u) 0)) :=
      hτc.prodMk (continuous_const.prodMk hpτ)
    apply continuousOn_univ.mp
    exact hb.continuous.comp hc.continuousOn (fun u _ => ⟨(hτ u).1, hk⟩)
  let γ : ℝ → E := fun u => P 0 0 + ∫ a in (0 : ℝ)..u, g a
  have hd (u : ℝ) : HasDerivAt γ (g u) u :=
    (picard_integral_deriv hg 0 u).const_add (P 0 0)
  have he (u : ℝ) (hu : u ∈ Set.Icc 0 T) : g u = b u k (P u 0) := by
    unfold g
    rw [hτid u hu]
  have hagree (t : ℝ) (ht : t ∈ Set.Icc 0 T) : γ t = P t 0 := by
    let U := fun u => γ u - P u 0
    have hdu (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
        HasDerivWithinAt U (0 : E) (Set.Icc 0 T) u := by
      have hh := (hd u).hasDerivWithinAt.sub (hP.2 u hu 0)
      rw [he u hu, sub_self] at hh
      exact hh
    have h0 : U 0 = 0 := by simp [U, γ]
    have hbound (u : ℝ) (_ : u ∈ Set.Icc 0 T) : ‖(0 : E)‖ ≤ (0 : ℝ) := by simp
    have hh := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdu hbound (show (0 : ℝ) ∈ Set.Icc 0 T from ⟨le_rfl, hT⟩) ht
    have hn : ‖U t‖ ≤ 0 := by
      simpa only [h0, sub_zero, zero_sub, norm_neg, zero_mul] using hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  let ℓ : E →L[ℝ] ℝ := innerSL ℝ (e 0)
  let a : ℝ → ℝ := fun t => ℓ (γ t)
  have ha (u : ℝ) : HasDerivAt a (ℓ (g u)) u := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim := (ℓ.continuous.tendsto (g u)).comp
      (hasDerivAt_iff_tendsto_slope.mp (hd u))
    refine hlim.congr' (Eventually.of_forall fun w => ?_)
    change ℓ ((w - u)⁻¹ • (γ w - γ u)) = (w - u)⁻¹ • (ℓ (γ w) - ℓ (γ u))
    rw [map_smul, map_sub]
  refine ⟨a, ?_, ?_, ?_⟩
  · have heq : deriv a = fun t => ℓ (g t) := funext fun t => (ha t).deriv
    rw [contDiff_one_iff_deriv, heq]
    exact ⟨fun t => (ha t).differentiableAt, ℓ.continuous.comp hg⟩
  · exact fun t ht => congrArg ℓ (hagree t ht)
  · exact fun t ht => (ha t).deriv.trans (congrArg ℓ (he t ht))

def rampTime (L T t : ℝ) : ℝ :=
  Real.exp (-(5 * L + 1) * t) * oneSidedSquare (T - t)

def rampSlope (L T t : ℝ) : ℝ :=
  -(5 * L + 1) * rampTime L T t - Real.exp (-(5 * L + 1) * t) * (2 * max (T - t) 0)

def baseRamp (e : OrthonormalBasis (Fin 1) ℝ E) (L h T σ : ℝ) (α : ℝ → ℝ)
    (t : ℝ) (X : Config E) : ℝ :=
  rampTime L T t * oneSidedSquare
    (h + Real.exp (L * t) * (σ * (α t - coord e X)))

def edgeTest (e : OrthonormalBasis (Fin 1) ℝ E) (L h T σ : ℝ) (α χ : ℝ → ℝ)
    (t : ℝ) (X : Config E) : ℝ :=
  baseRamp e L h T σ α t X * χ (coord e X)

private theorem rampTime_nonneg (L T t : ℝ) : 0 ≤ rampTime L T t :=
  mul_nonneg (Real.exp_pos _).le (oneSidedSquare_cutoff.nonneg _)

private theorem rampTime_deriv (L T t : ℝ) :
    HasDerivAt (rampTime L T) (rampSlope L T t) t := by
  let c := -(5 * L + 1)
  have hf : HasDerivAt (fun u : ℝ => Real.exp (c * u)) (Real.exp (c * t) * c) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).exp
  have hg : HasDerivAt (fun u : ℝ => oneSidedSquare (T - u))
      (2 * max (T - t) 0 * (-1)) t :=
    (oneSidedSquare_hasDerivAt (T - t)).comp t ((hasDerivAt_id' t).const_sub T)
  have he : rampSlope L T t =
      Real.exp (c * t) * c * oneSidedSquare (T - t) +
        Real.exp (c * t) * (2 * max (T - t) 0 * (-1)) := by
    unfold rampSlope rampTime c
    ring
  rw [he]
  exact hf.mul hg

private theorem baseRamp_smooth (e : OrthonormalBasis (Fin 1) ℝ E)
    (L h T σ : ℝ) (ha : ContDiff ℝ 1 α) :
    ContDiff ℝ 1 (fun z : ℝ × Config E => baseRamp e L h T σ α z.1 z.2) := by
  have hg : ContDiff ℝ 1 (fun z : ℝ × Config E => Real.exp (-(5 * L + 1) * z.1)) := by
    fun_prop
  have ht : ContDiff ℝ 1 (fun z : ℝ × Config E => T - z.1) := by fun_prop
  have hc : ContDiff ℝ 1 (fun z : ℝ × Config E => coord e z.2) :=
    (coord_smooth e).comp contDiff_snd
  have he : ContDiff ℝ 1 (fun z : ℝ × Config E => Real.exp (L * z.1)) := by fun_prop
  have harg : ContDiff ℝ 1 (fun z : ℝ × Config E =>
      h + Real.exp (L * z.1) * (σ * (α z.1 - coord e z.2))) :=
    contDiff_const.add (he.mul (contDiff_const.mul ((ha.comp contDiff_fst).sub hc)))
  have hs := oneSidedSquare_cutoff.smooth
  exact (hg.mul (hs.comp ht)).mul (hs.comp harg)

private theorem baseRamp_nonneg (e : OrthonormalBasis (Fin 1) ℝ E) (L h T σ : ℝ)
    (α : ℝ → ℝ) (t : ℝ) (X : Config E) : 0 ≤ baseRamp e L h T σ α t X :=
  mul_nonneg (rampTime_nonneg _ _ _) (ramp_nonneg _)

/-- The half cutoff and the opposite moving ramp together have compact
support on the time half-space. -/
private theorem edgeTest_isTest (e : OrthonormalBasis (Fin 1) ℝ E)
    (hL : 0 ≤ L) (hh : 0 < h) (hT : 0 < T) (hσ : σ = 1 ∨ σ = -1)
    (ha : ContDiff ℝ 1 α) (hχ : HalfCut σ χ) :
    IsEntropyTest 1 (edgeTest e L h T σ α χ) := by
  have hc : ContDiff ℝ 1 (fun z : ℝ × Config E => χ (coord e z.2)) :=
    (hχ.smooth.comp (coord_smooth e)).comp contDiff_snd
  refine ⟨(baseRamp_smooth e L h T σ ha).mul hc,
    fun t _ X => mul_nonneg (baseRamp_nonneg e L h T σ α t X) (hχ.nonneg (coord e X)), ?_⟩
  obtain ⟨R, hout⟩ := hχ.outside
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT.le⟩
  obtain ⟨z, _, hm⟩ := isCompact_Icc.exists_isMaxOn hne ha.continuous.norm.continuousOn
  let M := T + |R| + |α z| + h + 1
  have hMT : T < M := by unfold M; linarith only [abs_nonneg R, abs_nonneg (α z), hh]
  refine ⟨M, hT.trans hMT, ?_⟩
  intro t ht X hx
  rcases le_or_gt T t with hlate | hearly
  · rw [edgeTest, baseRamp, rampTime,
      oneSidedSquare_cutoff.zero _ (sub_nonpos.mpr hlate), mul_zero, zero_mul, zero_mul]
  have hlarge : M ≤ |σ * coord e X| := by
    rcases hx with hmt | ⟨i, hi⟩
    · exact ((not_le_of_gt (hearly.trans hMT)) hmt).elim
    · have hab : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [abs_mul, hab, one_mul, coord_abs e X i]
      exact hi
  rcases le_total (σ * coord e X) 0 with hn | hp
  · rw [abs_of_nonpos hn] at hlarge
    have hz : R ≤ -(σ * coord e X) := by
      unfold M at hlarge
      linarith only [hlarge, hT, le_abs_self R, abs_nonneg (α z), hh]
    rw [edgeTest, hout _ hz, mul_zero]
  · rw [abs_of_nonneg hp] at hlarge
    have hu : |α t| ≤ |α z| := by
      simp only [← Real.norm_eq_abs]
      exact hm (show t ∈ Set.Icc (0 : ℝ) T from ⟨ht, hearly.le⟩)
    have hα : σ * α t ≤ |α z| := by
      rcases hσ with rfl | rfl
      · rw [one_mul]; exact (le_abs_self _).trans hu
      · rw [neg_one_mul]; exact (neg_le_abs _).trans hu
    have hz : σ * (α t - coord e X) ≤ -h := by
      unfold M at hlarge
      linarith only [hlarge, hα, hT, abs_nonneg R]
    have he : 1 ≤ Real.exp (L * t) := by
      linarith only [Real.add_one_le_exp (L * t), mul_nonneg hL ht]
    have hzero : h + Real.exp (L * t) * (σ * (α t - coord e X)) ≤ 0 := by
      have hb := mul_le_mul_of_nonneg_left hz (Real.exp_pos (L * t)).le
      linarith only [hb, mul_le_mul_of_nonneg_right he hh.le]
    rw [edgeTest, baseRamp, oneSidedSquare_cutoff.zero _ hzero, mul_zero, zero_mul]

set_option maxHeartbeats 650000 in
private theorem baseRamp_action (e : OrthonormalBasis (Fin 1) ℝ E)
    (L h T σ : ℝ) (ha : ContDiff ℝ 1 α) (t : ℝ) (X Q : Config E) (w S : ℝ) :
    let s := Real.exp (L * t)
    let z := σ * (α t - coord e X)
    let a := oneSidedSquare (h + s * z)
    entropyIntegrand (baseRamp e L h T σ α) t X w Q S =
      rampSlope L T t * a * w + rampTime L T t *
        (rampAction L h s z ((-σ) * deriv α t) w ((-σ) * coord e Q) + S * a) := by
  let s := Real.exp (L * t)
  let z := σ * (α t - coord e X)
  let a := oneSidedSquare (h + s * z)
  let m := 2 * max (h + s * z) 0
  have htime : HasDerivAt (fun u => baseRamp e L h T σ α u X)
      (rampSlope L T t * a + rampTime L T t *
        (m * (s * L * z + s * (σ * deriv α t)))) t := by
    have he : HasDerivAt (fun u : ℝ => Real.exp (L * u)) (s * L) t := by
      simpa only [s, mul_one] using ((hasDerivAt_id' t).const_mul L).exp
    have hα := (((ha.differentiable one_ne_zero) t).hasDerivAt.sub_const
      (coord e X)).const_mul σ
    have hg : HasDerivAt (fun u => h + Real.exp (L * u) * (σ * (α u - coord e X)))
        (s * L * z + s * (σ * deriv α t)) t := (he.mul hα).const_add h
    have hp := (oneSidedSquare_hasDerivAt (h + s * z)).comp t hg
    exact (rampTime_deriv L T t).mul hp
  have hspace : HasDerivAt (fun r : ℝ => baseRamp e L h T σ α t (X + r • Q))
      (rampTime L T t * (m * (s * (σ * (-coord e Q))))) 0 := by
    have hg := ((((coord_line e X Q).const_sub (α t)).const_mul σ).const_mul s).const_add h
    have hp := cutoff_comp_deriv oneSidedSquare_cutoff hg
    have hder : deriv oneSidedSquare = fun u => 2 * max u 0 :=
      funext fun u => (oneSidedSquare_hasDerivAt u).deriv
    simp only [zero_smul, add_zero, hder] at hp
    exact hp.const_mul (rampTime L T t)
  change entropyIntegrand (baseRamp e L h T σ α) t X w Q S =
    rampSlope L T t * a * w + rampTime L T t *
      (rampAction L h s z ((-σ) * deriv α t) w ((-σ) * coord e Q) + S * a)
  rw [entropyIntegrand, htime.deriv, hspace.deriv]
  change w * (rampSlope L T t * a + rampTime L T t *
      (m * (s * L * z + s * (σ * deriv α t)))) +
    rampTime L T t * (m * (s * (σ * (-coord e Q)))) + S * (rampTime L T t * a) = _
  unfold rampAction m
  ring

private theorem oriented_current [CompleteSpace E]
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hk : k ∈ Set.Ioo lo hi) (hσ : σ = 1 ∨ σ = -1)
    {t : ℝ} (ht : 0 ≤ t) (A X : Config E) (hx : v t X ∈ Set.Ioo lo hi) :
    (-σ) * current e b v σ k t X ≤
      ((-σ) * speed e b t k A + L * |σ * (coord e A - coord e X)|) *
        sideDensity σ k (v t X) := by
  have hw := sideDensity_nonneg hσ k (v t X)
  have hs := hb.side_interaction_signs (v := v) hI ht hk hk X hx 0 0
  rcases hσ with rfl | rfl
  · have hc : speed e b t k X * sideDensity 1 k (v t X) ≤ current e b v 1 k t X :=
      hs.2.1
    have hh := mul_le_mul_of_nonneg_right (speed_space hb.control e ht hk A X) hw
    simp only [one_mul, neg_one_mul]
    linarith only [hc, hh]
  · have hc : current e b v (-1) k t X ≤ speed e b t k X * sideDensity (-1) k (v t X) :=
      hs.1
    have hh := mul_le_mul_of_nonneg_right (speed_space hb.control e ht hk X A) hw
    simp only [neg_neg, one_mul, neg_one_mul, abs_neg]
    rw [abs_sub_comm (coord e A) (coord e X)]
    linarith only [hc, hh]

private theorem ramp_damping {t a w S J : ℝ}
    (ha : 0 ≤ a) (hw : 0 ≤ w) (hs : S ≤ L * w) (hj : J ≤ 4 * L * a * w) :
    rampSlope L T t * a * w + rampTime L T t * (J + S * a) ≤
      -(w * (rampTime L T t * a)) := by
  have hm := rampTime_nonneg L T t
  have hneg := mul_nonneg (mul_nonneg (Real.exp_pos (-(5 * L + 1) * t)).le
    (mul_nonneg zero_le_two (le_max_right (T - t) 0))) (mul_nonneg ha hw)
  unfold rampSlope
  linarith only [hneg, mul_le_mul_of_nonneg_left hj hm,
    mul_le_mul_of_nonneg_left hs (mul_nonneg hm ha)]

private theorem baseRamp_bound [CompleteSpace E]
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hk : k ∈ Set.Ioo lo hi) (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h)
    (ha : Follows e b T k P α) {t : ℝ} (ht : 0 ≤ t)
    (X : Config E) (hx : v t X ∈ Set.Ioo lo hi) :
    entropyIntegrand (baseRamp e L h T σ α) t X (sideDensity σ k (v t X))
        (sideFlux b v σ k t X) (sideSource e b v σ k t X) ≤
      -(sideDensity σ k (v t X) * baseRamp e L h T σ α t X) := by
  rw [baseRamp_action e L h T σ ha.smooth]
  rcases le_or_gt T t with hlate | hearly
  · simp [baseRamp, rampSlope, rampTime, oneSidedSquare, max_eq_right (sub_nonpos.mpr hlate)]
  have hw := sideDensity_nonneg hσ k (v t X)
  have hS : sideSource e b v σ k t X ≤ L * sideDensity σ k (v t X) := by
    refine (le_abs_self _).trans ?_
    simpa only [Nat.cast_one, one_mul] using
      (hb.side_bounds (v := v) hI hk hσ ht X hx).2
  refine ramp_damping (ramp_nonneg _) hw hS ?_
  refine rampAction_bound hb.control.lip_nonneg hh.le (Real.exp_pos _).le hw ?_
  have ht' : t ∈ Set.Icc (0 : ℝ) T := ⟨ht, hearly.le⟩
  rw [ha.moves t ht', ha.agree t ht']
  exact oriented_current hI hb hk hσ ht (P t) X hx

set_option maxHeartbeats 1000000 in
private theorem coord_product (e : OrthonormalBasis (Fin 1) ℝ E)
    {φ : ℝ → Config E → ℝ} (hφ : ContDiff ℝ 1 (fun z : ℝ × Config E => φ z.1 z.2))
    (hχ : ContDiff ℝ 1 χ) (t : ℝ) (X Q : Config E) (w S : ℝ) :
    entropyIntegrand (fun u Y => φ u Y * χ (coord e Y)) t X w Q S =
      entropyIntegrand φ t X w Q S * χ (coord e X) +
        φ t X * coord e Q * deriv χ (coord e X) := by
  have hc : ContDiff ℝ 1 (fun z : ℝ × Config E => χ (coord e z.2)) :=
    (hχ.comp (coord_smooth e)).comp contDiff_snd
  have hline : HasDerivAt (fun r : ℝ => χ (coord e (X + r • Q)))
      (deriv χ (coord e X) * coord e Q) 0 := by
    let g : ℝ → ℝ := fun r => coord e (X + r • Q)
    have hg : HasDerivAt g (coord e Q) 0 := coord_line e X Q
    have hd : HasDerivAt χ (deriv χ (g 0)) (g 0) :=
      ((hχ.differentiable one_ne_zero) (g 0)).hasDerivAt
    have hc := compose_real_curves hg hd
    have hzero : g 0 = coord e X := by simp only [g, zero_smul, add_zero]
    rw [hzero] at hc
    exact hc
  have hconst : deriv (fun _ : ℝ => χ (coord e X)) t = 0 :=
    (hasDerivAt_const t _).deriv
  rw [entropyIntegrand_product (φ := φ) (ψ := fun _ Y => χ (coord e Y)) hφ hc,
    hconst, hline.deriv]
  ring

/-- The derivative of the scalar spatial cutoff accounts for the entire
boundary current. The time and moving-ramp terms strictly damp the mass. -/
theorem edgeTest_bound [CompleteSpace E]
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hk : k ∈ Set.Ioo lo hi) (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h)
    (ha : Follows e b T k P α) (hχ : HalfCut σ χ)
    {t : ℝ} (ht : 0 ≤ t) (X : Config E) (hx : v t X ∈ Set.Ioo lo hi) :
    entropyIntegrand (edgeTest e L h T σ α χ) t X (sideDensity σ k (v t X))
        (sideFlux b v σ k t X) (sideSource e b v σ k t X) ≤
      -(sideDensity σ k (v t X) * edgeTest e L h T σ α χ t X) +
        baseRamp e L h T σ α t X * current e b v σ k t X * deriv χ (coord e X) := by
  unfold edgeTest
  rw [coord_product e (φ := baseRamp e L h T σ α)
    (baseRamp_smooth e L h T σ ha.smooth) hχ.smooth]
  refine add_le_add ?_ le_rfl
  have hb' := baseRamp_bound hI hb hk hσ hh ha ht X hx
  simpa only [neg_mul, mul_assoc] using mul_le_mul_of_nonneg_right hb' (hχ.nonneg (coord e X))

end MovingTest

section SpatialRates

/-- A bounded nonnegative C¹ multiplier with derivative one on the
entire spatial projection of a given compact support. -/
private theorem coordinate_multiplier {R : ℝ} (hR : 0 < R) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x, |χ x| ≤ 2 * R + 4) ∧ ∀ x, |x| ≤ R → deriv χ x = 1 := by
  obtain ⟨κ⟩ := forwardKernel_nonempty (h := 1) zero_lt_one
  let g := gridStep κ 1 (R + 1)
  let χ := fun x : ℝ => (R + 2 + x) * (g x * g (-x))
  have hg : ContDiff ℝ 1 g := gridStep_smooth κ 1 (R + 1)
  have hs : ContDiff ℝ 1 χ := by
    have hn : ContDiff ℝ 1 (fun x : ℝ => g (-x)) := hg.comp contDiff_id.neg
    exact (contDiff_const.add contDiff_id).mul (hg.mul hn)
  have hbound (x : ℝ) : 0 ≤ χ x ∧ χ x ≤ 2 * R + 4 := by
    by_cases h : R + 2 ≤ |x|
    · have hzero : χ x = 0 := by
        rcases le_total x 0 with hl | hr
        · rw [abs_of_nonpos hl] at h
          have he : g (-x) = 0 := gridStep_right κ zero_lt_one (by linarith only [h])
          simp [χ, he]
        · rw [abs_of_nonneg hr] at h
          have he : g x = 0 := gridStep_right κ zero_lt_one (by linarith only [h])
          simp [χ, he]
      rw [hzero]
      exact ⟨le_rfl, by linarith only [hR]⟩
    · have hx := abs_lt.mp (lt_of_not_ge h)
      have hx' : 0 ≤ R + 2 + x := by linarith only [hx.1]
      have ha : g x ∈ Set.Icc (0 : ℝ) 1 := gridStep_range κ 1 (R + 1) x
      have hb : g (-x) ∈ Set.Icc (0 : ℝ) 1 := gridStep_range κ 1 (R + 1) (-x)
      have hc : g x * g (-x) ≤ 1 := (mul_le_of_le_one_right ha.1 hb.2).trans ha.2
      exact ⟨mul_nonneg hx' (mul_nonneg ha.1 hb.1),
        (mul_le_of_le_one_right hx' hc).trans (by linarith only [hx.2])⟩
  refine ⟨χ, hs, fun x => (hbound x).1, ?_, ?_⟩
  · intro x
    rw [abs_of_nonneg (hbound x).1]
    exact (hbound x).2
  · intro x hx
    have hd : HasDerivAt χ 1 x := by
      refine ((hasDerivAt_id' x).const_add (R + 2)).congr_of_eventuallyEq ?_
      have h₁ : -(R + 1) < x := by linarith only [(abs_le.mp hx).1]
      have h₂ : x < R + 1 := by linarith only [(abs_le.mp hx).2]
      filter_upwards [Ioo_mem_nhds h₁ h₂] with y hy
      have hgy : g y = 1 := gridStep_left κ zero_lt_one hy.2.le
      have hgn : g (-y) = 1 := gridStep_left κ zero_lt_one (by linarith only [hy.1])
      simp only [χ, hgy, hgn, mul_one]
    exact hd.deriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {e : OrthonormalBasis (Fin 1) ℝ E} {lo hi K L h T σ k : ℝ}
  {s₀ : Law E → ℝ} {b : ℝ → ℝ → E → E} {v φ : ℝ → Config E → ℝ}
  {P : ℝ → Config E} {α χ χ₁ χ₀ : ℝ → ℝ}

/-- Two applications of the one-sided weak formulation give spatial
integrability of the tested current. This avoids any choice of a new
representative of the solution. -/
private theorem tested_current_integrable
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hk : k ∈ Set.Ioo lo hi) (σ : ℝ) (hφ : IsEntropyTest 1 φ) :
    ∀ᵐ t ∂positiveTime, Integrable (fun X => φ t X * current e b v σ k t X)
      (configurationLebesgue 1 e) := by
  let μ := configurationLebesgue 1 e
  obtain ⟨R, hR, hout⟩ := hφ.2.2
  obtain ⟨g, hg, hgn, hgb, hgd⟩ := coordinate_multiplier hR
  let ψ := fun t X => φ t X * g (coord e X)
  have hψ : IsEntropyTest 1 ψ := by
    have hc : ContDiff ℝ 1 (fun z : ℝ × Config E => g (coord e z.2)) :=
      (hg.comp (coord_smooth e)).comp contDiff_snd
    refine ⟨hφ.1.mul hc, fun t ht X => mul_nonneg (hφ.2.1 t ht X) (hgn _), R, hR, ?_⟩
    intro t ht X hx
    unfold ψ
    rw [hout t ht X hx, zero_mul]
  let D := fun (f : ℝ → Config E → ℝ) t X =>
    entropyIntegrand f t X (sideDensity σ k (v t X))
      (sideFlux b v σ k t X) (sideSource e b v σ k t X)
  have hi : ∀ᵐ t ∂positiveTime, Integrable (D φ t) μ := (hv.side_inequality hb hk σ hφ).1
  have hj : ∀ᵐ t ∂positiveTime, Integrable (D ψ t) μ := (hv.side_inequality hb hk σ hψ).1
  filter_upwards [ae_positiveTime, hi, hj] with t ht h₁ h₂
  have hc : Continuous (fun X => g (coord e X)) := hg.continuous.comp (coord_smooth e).continuous
  have hm : Integrable (fun X => D φ t X * g (coord e X)) μ :=
    integrable_mul_bounded_real h₁ hc.aestronglyMeasurable
      (Eventually.of_forall fun X => hgb (coord e X))
  refine (h₂.sub hm).congr (Eventually.of_forall fun X => ?_)
  have he : D ψ t X = D φ t X * g (coord e X) +
      φ t X * current e b v σ k t X * deriv g (coord e X) :=
    coord_product e (φ := φ) hφ.1 hg t X (sideFlux b v σ k t X)
      (sideDensity σ k (v t X)) (sideSource e b v σ k t X)
  change D ψ t X - D φ t X * g (coord e X) = φ t X * current e b v σ k t X
  rw [he, add_sub_cancel_left]
  rcases le_or_gt |coord e X| R with h | h
  · rw [hgd _ h, mul_one]
  · have hz : φ t X = 0 := hout t ht.le X (Or.inr
      ⟨0, h.le.trans (coord_abs e X 0).le⟩)
    rw [hz, zero_mul, zero_mul]

def rampMass (e : OrthonormalBasis (Fin 1) ℝ E) (v : ℝ → Config E → ℝ)
    (L h T σ k : ℝ) (α χ : ℝ → ℝ) : ℝ → ℝ :=
  testedMass (configurationLebesgue 1 e) (fun t X => sideDensity σ k (v t X))
    (edgeTest e L h T σ α χ)

def rampRate (e : OrthonormalBasis (Fin 1) ℝ E) (b : ℝ → ℝ → E → E)
    (v : ℝ → Config E → ℝ) (L h T σ k : ℝ) (α χ : ℝ → ℝ) : ℝ → ℝ :=
  testedRate (configurationLebesgue 1 e) (fun t X => sideDensity σ k (v t X))
    (sideFlux b v σ k) (sideSource e b v σ k) (edgeTest e L h T σ α χ)

def rampCurrent (e : OrthonormalBasis (Fin 1) ℝ E) (b : ℝ → ℝ → E → E)
    (v : ℝ → Config E → ℝ) (L h T σ k : ℝ) (α χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ X, edgeTest e L h T σ α χ t X * current e b v σ k t X ∂configurationLebesgue 1 e

private theorem rampMass_nonneg (e : OrthonormalBasis (Fin 1) ℝ E)
    (v : ℝ → Config E → ℝ) (L h T k : ℝ) (α : ℝ → ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hχ : HalfCut σ χ) (t : ℝ) :
    0 ≤ rampMass e v L h T σ k α χ t :=
  integral_nonneg fun X => mul_nonneg (sideDensity_nonneg hσ k (v t X))
    (mul_nonneg (baseRamp_nonneg e L h T σ α t X) (hχ.nonneg (coord e X)))

set_option maxHeartbeats 800000 in
/-- An arbitrary difference of two cutoff weights in the derivative
yields a difference of the corresponding spatial currents. -/
theorem rampRate_bound
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hk : k ∈ Set.Ioo lo hi) (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h) (hT : 0 < T)
    (ha : Follows e b T k P α) (hχ : HalfCut σ χ)
    (h₁ : HalfCut σ χ₁) (h₀ : HalfCut σ χ₀)
    (hd : ∀ x : ℝ, deriv χ x = χ₁ x - χ₀ x) :
    ∀ᵐ t ∂positiveTime, rampRate e b v L h T σ k α χ t ≤
      -rampMass e v L h T σ k α χ t +
        (rampCurrent e b v L h T σ k α χ₁ t - rampCurrent e b v L h T σ k α χ₀ t) := by
  let μ := configurationLebesgue 1 e
  let ψ := fun g => edgeTest e L h T σ α g
  let w := fun t X => sideDensity σ k (v t X)
  let D := fun t X => entropyIntegrand (ψ χ) t X (w t X)
    (sideFlux b v σ k t X) (sideSource e b v σ k t X)
  let J := fun g t X => ψ g t X * current e b v σ k t X
  have htest (g : ℝ → ℝ) (hg : HalfCut σ g) : IsEntropyTest 1 (ψ g) :=
    edgeTest_isTest e hb.control.lip_nonneg hh hT hσ ha.smooth hg
  have hi : ∀ᵐ t ∂positiveTime, Integrable (D t) μ :=
    (hv.side_inequality hb hk σ (htest χ hχ)).1
  have hj₁ : ∀ᵐ t ∂positiveTime, Integrable (J χ₁ t) μ :=
    tested_current_integrable hv hb hk σ (htest χ₁ h₁)
  have hj₀ : ∀ᵐ t ∂positiveTime, Integrable (J χ₀ t) μ :=
    tested_current_integrable hv hb hk σ (htest χ₀ h₀)
  filter_upwards [ae_positiveTime, hv.values, hi, hj₁, hj₀] with t ht hr hD hJ₁ hJ₀
  have hφ : IsBalanceTest (ψ χ) := ⟨(htest χ hχ).1, (htest χ hχ).2.2⟩
  have hm : Integrable (fun X => w t X * ψ χ t X) μ :=
    balance_test_mul_integrable hφ ht.le ((hv.time.side hσ k).integrable t ht.le)
  change (∫ X, D t X ∂μ) ≤ -(∫ X, w t X * ψ χ t X ∂μ) +
    ((∫ X, J χ₁ t X ∂μ) - (∫ X, J χ₀ t X ∂μ))
  have hn : Integrable (fun X => -(w t X * ψ χ t X)) μ := hm.neg
  have hj : Integrable (fun X => J χ₁ t X - J χ₀ t X) μ := hJ₁.sub hJ₀
  rw [← integral_neg, ← integral_sub hJ₁ hJ₀, ← integral_add hn hj]
  refine integral_mono_ae hD (hn.add hj) (hr.mono fun X hx => ?_)
  have he := edgeTest_bound hI hb hk hσ hh ha hχ ht.le X hx
  rw [hd] at he
  change D t X ≤ -(w t X * ψ χ t X) + (J χ₁ t X - J χ₀ t X)
  refine he.trans (le_of_eq ?_)
  unfold J ψ w edgeTest
  ring

end SpatialRates

section GridSummation

/-- At each separator s the left mass comes from the decreasing step
ending at s. The right mass comes from the cell starting at s. The two
currents use the derivative bumps immediately to the left and right. -/
structure PairGrid where
  width : ℝ
  left : ℝ → ℝ → ℝ
  right : ℝ → ℝ → ℝ
  lower : ℝ → ℝ → ℝ
  upper : ℝ → ℝ → ℝ

namespace PairGrid

def HasCellBound (C : PairGrid) : Prop :=
  ∀ s : ℝ, ∃ D : ℝ → ℝ, Integrable D positiveTime ∧
    0 ≤ (∫ t, D t ∂positiveTime) ∧ ∀ᵐ t ∂positiveTime,
      D t ≤ -2 * (C.left s t * C.right s t) +
        C.left s t * (C.upper s t - C.upper (s + C.width) t) - C.lower s t * C.right s t

def boundary (C : PairGrid) (s t : ℝ) : ℝ :=
  C.left (s - C.width) t * C.upper s t - C.lower s t * C.right s t

/-- The currents in this difference are evaluated with the same bump.
The respective densities use cells on opposite sides of that bump. -/
def diagonal (C : PairGrid) (s t : ℝ) : ℝ :=
  (C.left s t - C.left (s - C.width) t) * C.upper s t -
    C.lower (s + C.width) t * C.right (s + C.width) t

def node (C : PairGrid) (a : ℝ) (j : ℕ) : ℝ := a + (j : ℝ) * C.width

def interaction (C : PairGrid) (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, C.left (C.node a j) t * C.right (C.node a j) t

def diagonalSum (C : PairGrid) (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, C.diagonal (C.node a j) t

private theorem node_succ (C : PairGrid) (a : ℝ) (j : ℕ) :
    C.node a (j + 1) = C.node a j + C.width := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

/-- Sum at fixed mesh size. The integrable witness is the sum of the
synchronized rates. Only inequalities are used for the currents, so
there is no separate time measurability assumption on them. -/
theorem HasCellBound.sum {C : PairGrid} (hc : C.HasCellBound) (a : ℝ) (n : ℕ) :
    ∃ D : ℝ → ℝ, Integrable D positiveTime ∧ 0 ≤ (∫ t, D t ∂positiveTime) ∧
      ∀ᵐ t ∂positiveTime, D t ≤ -2 * C.interaction a n t + C.diagonalSum a n t +
        C.boundary a t - C.boundary (C.node a n) t := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, Eventually.of_forall fun t => ?_⟩
    simp [interaction, diagonalSum, node]
  | succ n ih =>
    obtain ⟨D, hi, hd, hb⟩ := ih
    obtain ⟨d, hj, he, hh⟩ := hc (C.node a n)
    refine ⟨fun t => D t + d t, hi.add hj, ?_, ?_⟩
    · rw [integral_add hi hj]
      exact add_nonneg hd he
    · filter_upwards [hb, hh] with t ht ht'
      refine (add_le_add ht ht').trans (le_of_eq ?_)
      simp only [interaction, diagonalSum, Finset.sum_range_succ, node_succ,
        diagonal, boundary, add_sub_cancel_right]
      ring

end PairGrid

end GridSummation

section OrderedCells

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {e : OrthonormalBasis (Fin 1) ℝ E} {lo hi K L h T p q δ R : ℝ}
  {s₀ : Law E → ℝ} {b : ℝ → ℝ → E → E} {v : ℝ → Config E → ℝ}
  {A B : ℝ → Config E} {α β : ℝ → ℝ} {W Z : Config E}

def entropyGrid (e : OrthonormalBasis (Fin 1) ℝ E) (b : ℝ → ℝ → E → E)
    (v : ℝ → Config E → ℝ) (L h T p q : ℝ) (α β : ℝ → ℝ)
    (κ : ForwardKernel 1) (δ : ℝ) : PairGrid where
  width := δ
  left := fun s => rampMass e v L h T (-1) q α (gridStep κ δ (s - δ))
  right := fun s => rampMass e v L h T 1 p β (gridCell κ δ s)
  lower := fun s => rampCurrent e b v L h T (-1) q α (gridBump κ δ (s - δ))
  upper := fun s => rampCurrent e b v L h T 1 p β (gridBump κ δ s)

private theorem grid_separated (κ : ForwardKernel 1) (hδ : 0 < δ)
    {s x y : ℝ} (hl : gridStep κ δ (s - δ) x ≠ 0)
    (hr : gridCell κ δ s y ≠ 0) : x < y := by
  have hx : x < s := lt_of_not_ge fun hn =>
    hl (gridStep_right κ hδ (by linarith only [hn]))
  have hy : s < y := lt_of_not_ge fun hn => hr (gridCell_zero κ hδ (Or.inl hn))
  exact hx.trans hy

set_option maxHeartbeats 700000 in
private theorem grid_start_zero
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (ha : Follows e b T q A α) (hb : Follows e b T p B β)
    (hT : 0 < T) (hA : dist (A 0) W + h ≤ R) (hB : dist (B 0) W + h ≤ R)
    (hdata : (∀ X ∈ ball W R, q ≤ s₀ (Law.empirical X)) ∨
      (∀ X ∈ ball W R, s₀ (Law.empirical X) ≤ p))
    (κ : ForwardKernel 1) (hδ : 0 < δ) (s L : ℝ) :
    rampMass e v L h T (-1) q α (gridStep κ δ (s - δ)) 0 *
      rampMass e v L h T 1 p β (gridCell κ δ s) 0 = 0 := by
  let μ := configurationLebesgue 1 e
  let f := fun X : Config E => s₀ (Law.empirical X)
  let l := fun X => sideDensity (-1) q (v 0 X) *
    edgeTest e L h T (-1) α (gridStep κ δ (s - δ)) 0 X
  let u := fun X => sideDensity 1 p (v 0 X) * edgeTest e L h T 1 β (gridCell κ δ s) 0 X
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hz : ∀ᵐ X ∂μ, ∀ᵐ Y ∂μ, l X * u Y = 0 := by
    refine hv.initial.mono fun X hx => hv.initial.mono fun Y hy => ?_
    by_cases h₁ : gridStep κ δ (s - δ) (coord e X) = 0
    · simp only [l, edgeTest, h₁, mul_zero, zero_mul]
    by_cases h₂ : gridCell κ δ s (coord e Y) = 0
    · simp only [u, edgeTest, h₂, mul_zero]
    have hxy := grid_separated κ hδ h₁ h₂
    have he : pairStart e f p q h A B X Y = 0 := pairStart_zero hA hB hdata hxy.le
    calc
      l X * u Y = pairStart e f p q h A B X Y *
          (rampTime L T 0 ^ 2 * (gridStep κ δ (s - δ) (coord e X) *
            gridCell κ δ s (coord e Y))) := by
        simp only [l, u, edgeTest, baseRamp, ha.agree 0 h0, hb.agree 0 h0,
          hx, hy, pairStart, f, mul_zero, Real.exp_zero, one_mul, neg_one_mul, neg_sub]
        ring
      _ = 0 := by rw [he, zero_mul]
  change (∫ X, l X ∂μ) * (∫ Y, u Y ∂μ) = 0
  rw [← integral_mul_const]
  have he : (fun X => l X * (∫ Y, u Y ∂μ)) =ᵐ[μ] fun _ => (0 : ℝ) := by
    refine hz.mono fun X hx => ?_
    change l X * (∫ Y, u Y ∂μ) = 0
    rw [← integral_const_mul]
    have hh : (fun Y => l X * u Y) =ᵐ[μ] fun _ => (0 : ℝ) := hx
    rw [integral_congr_ae hh, integral_zero]
  rw [integral_congr_ae he, integral_zero]

private theorem cell_rate_algebra {F G f g I J J' : ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hf : f ≤ -F + (0 - I))
    (hg : g ≤ -G + (J - J')) :
    f * G + g * F ≤ -2 * (F * G) + F * (J - J') - I * G := by
  linarith only [mul_le_mul_of_nonneg_right hf hG, mul_le_mul_of_nonneg_right hg hF]

set_option maxHeartbeats 900000 in
/-- A finite-grid inequality for a genuine Kružkov solution. The initial
term vanishes because the two spatial factors see only ordered pairs. -/
theorem entropyGrid_cell_bound
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi) (hh : 0 < h) (hT : 0 < T)
    (ha : Follows e b T q A α) (hb' : Follows e b T p B β)
    (hA : dist (A 0) W + h ≤ R) (hB : dist (B 0) W + h ≤ R)
    (hdata : (∀ X ∈ ball W R, q ≤ s₀ (Law.empirical X)) ∨
      (∀ X ∈ ball W R, s₀ (Law.empirical X) ≤ p))
    (κ : ForwardKernel 1) (hδ : 0 < δ) :
    (entropyGrid e b v L h T p q α β κ δ).HasCellBound := by
  intro s
  let χ := gridStep κ δ (s - δ)
  let ψ := gridCell κ δ s
  have hl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hu : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hχ : HalfCut (-1) χ := gridStep_halfCut κ hδ (s - δ)
  have hψ : HalfCut 1 ψ := gridCell_halfCut κ hδ s hu
  have hleft := edgeTest_isTest e hb.control.lip_nonneg hh hT hl ha.smooth hχ
  have hright := edgeTest_isTest e hb.control.lip_nonneg hh hT hu hb'.smooth hψ
  let F := rampMass e v L h T (-1) q α χ
  let G := rampMass e v L h T 1 p β ψ
  let f := rampRate e b v L h T (-1) q α χ
  let g := rampRate e b v L h T 1 p β ψ
  let D := fun t => f t * G t + g t * F t
  have hsync : Integrable D positiveTime ∧
      0 ≤ F 0 * G 0 + (∫ t, D t ∂positiveTime) :=
    hv.synchronized_sides hb hp hq hleft hright
  have hstart : F 0 * G 0 = 0 := grid_start_zero hv ha hb' hT hA hB hdata κ hδ s L
  rw [hstart, zero_add] at hsync
  refine ⟨D, hsync.1, hsync.2, ?_⟩
  have hf := rampRate_bound hv hI hb hq hl hh hT ha hχ
    (zero_halfCut (-1)) (gridBump_halfCut κ hδ (s - δ) hl)
    (fun x => by rw [zero_sub]; exact (gridStep_deriv κ δ (s - δ) x).deriv)
  have hg := rampRate_bound hv hI hb hp hu hh hT hb' hψ
    (gridBump_halfCut κ hδ s hu) (gridBump_halfCut κ hδ (s + δ) hu)
    (gridCell_deriv κ δ s)
  filter_upwards [hf, hg] with t hf' hg'
  have hz : rampCurrent e b v L h T (-1) q α (fun _ => 0) t = 0 := by
    simp only [rampCurrent, edgeTest, mul_zero, zero_mul, integral_zero]
  rw [hz] at hf'
  exact cell_rate_algebra (rampMass_nonneg e v L h T q α hl hχ t)
    (rampMass_nonneg e v L h T p β hu hψ t) hf' hg'

private theorem far_edge_zero (e : OrthonormalBasis (Fin 1) ℝ E) {σ M : ℝ}
    (hL : 0 ≤ L) (hh : 0 < h)
    (ha : ∀ t ∈ Set.Icc 0 T, σ * α t ≤ M) {χ : ℝ → ℝ}
    (hc : ∀ x, σ * x < M + h → χ x = 0) {t : ℝ} (ht : 0 ≤ t) (X : Config E) :
    edgeTest e L h T σ α χ t X = 0 := by
  rcases le_or_gt T t with hlate | hearly
  · rw [edgeTest, baseRamp, rampTime,
      oneSidedSquare_cutoff.zero _ (sub_nonpos.mpr hlate), mul_zero, zero_mul, zero_mul]
  rcases lt_or_ge (σ * coord e X) (M + h) with hnear | hfar
  · rw [edgeTest, hc _ hnear, mul_zero]
  · have hz : σ * (α t - coord e X) ≤ -h := by
      linarith only [hfar, ha t ⟨ht, hearly.le⟩]
    have he : 1 ≤ Real.exp (L * t) := by
      linarith only [Real.add_one_le_exp (L * t), mul_nonneg hL ht]
    have hzero : h + Real.exp (L * t) * (σ * (α t - coord e X)) ≤ 0 := by
      have hb := mul_le_mul_of_nonneg_left hz (Real.exp_pos (L * t)).le
      linarith only [hb, mul_le_mul_of_nonneg_right he hh.le]
    rw [edgeTest, baseRamp, oneSidedSquare_cutoff.zero _ hzero, mul_zero, zero_mul]

private theorem entropyGrid_boundary_zero
    (e : OrthonormalBasis (Fin 1) ℝ E) (b : ℝ → ℝ → E → E)
    (v : ℝ → Config E → ℝ) (p q : ℝ) (hL : 0 ≤ L) (hh : 0 < h)
    {M : ℝ} (ha : ∀ t ∈ Set.Icc 0 T, (-1) * α t ≤ M)
    (hb : ∀ t ∈ Set.Icc 0 T, 1 * β t ≤ M)
    (κ : ForwardKernel 1) (hδ : 0 < δ) {s t : ℝ} (ht : 0 ≤ t)
    (hs : s ≤ -(M + h) ∨ M + h ≤ s) :
    (entropyGrid e b v L h T p q α β κ δ).boundary s t = 0 := by
  rcases hs with hl | hr
  · have h₁ : ∀ X, edgeTest e L h T (-1) α (gridStep κ δ (s - δ - δ)) t X = 0 := by
      refine far_edge_zero e hL hh ha ?_ ht
      intro x hx
      exact gridStep_right κ hδ (by linarith only [hx, hl, hδ])
    have h₂ : ∀ X, edgeTest e L h T (-1) α (gridBump κ δ (s - δ)) t X = 0 := by
      refine far_edge_zero e hL hh ha ?_ ht
      intro x hx
      exact gridBump_zero κ hδ (Or.inr (by linarith only [hx, hl]))
    simp only [PairGrid.boundary, entropyGrid, rampMass, testedMass, rampCurrent,
      h₁, h₂, mul_zero, zero_mul, integral_zero, sub_zero]
  · have h₁ : ∀ X, edgeTest e L h T 1 β (gridBump κ δ s) t X = 0 := by
      refine far_edge_zero e hL hh hb ?_ ht
      intro x hx
      exact gridBump_zero κ hδ (Or.inl (by linarith only [hx, hr]))
    have h₂ : ∀ X, edgeTest e L h T 1 β (gridCell κ δ s) t X = 0 := by
      refine far_edge_zero e hL hh hb ?_ ht
      intro x hx
      exact gridCell_zero κ hδ (Or.inl (by linarith only [hx, hr]))
    simp only [PairGrid.boundary, entropyGrid, rampMass, testedMass, rampCurrent,
      h₁, h₂, mul_zero, zero_mul, integral_zero, sub_zero]

set_option maxHeartbeats 800000 in
/-- For any two frozen paths with a common terminal point, the initial
one-sided condition on a ball containing their feet gives a bound on
the ordered interaction. The support threshold is independent of the
grid. No boundary currents remain at the two outer separators. -/
theorem finite_grid_interaction
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi) (hh : 0 < h) (hT : 0 < T)
    (ha : IsFrozenTrajectory b T Z q A) (hb' : IsFrozenTrajectory b T Z p B)
    (hA : dist (A 0) W + h ≤ R) (hB : dist (B 0) W + h ≤ R)
    (hdata : (∀ X ∈ ball W R, q ≤ s₀ (Law.empirical X)) ∨
      (∀ X ∈ ball W R, s₀ (Law.empirical X) ≤ p)) :
    ∃ α β : ℝ → ℝ, Follows e b T q A α ∧ Follows e b T p B β ∧
      ∃ M : ℝ, 0 < M ∧ ∀ κ : ForwardKernel 1, ∀ δ : ℝ, 0 < δ →
        ∀ (a : ℝ) (n : ℕ), a ≤ -M → M ≤ a + (n : ℝ) * δ →
          let C := entropyGrid e b v L h T p q α β κ δ
          ∃ D : ℝ → ℝ, Integrable D positiveTime ∧ 0 ≤ (∫ t, D t ∂positiveTime) ∧
            ∀ᵐ t ∂positiveTime, D t ≤ -2 * C.interaction a n t + C.diagonalSum a n t := by
  obtain ⟨α, hα⟩ := exists_follows hb hq hT.le ha
  obtain ⟨β, hβ⟩ := exists_follows hb hp hT.le hb'
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT.le⟩
  have hc : Continuous (fun u => |α u| + |β u|) :=
    hα.smooth.continuous.abs.add hβ.smooth.continuous.abs
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
  let M := |α z| + |β z|
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hl (t : ℝ) (ht : t ∈ Set.Icc 0 T) : (-1) * α t ≤ M := by
    rw [neg_one_mul]
    exact (neg_le_abs _).trans ((le_add_of_nonneg_right (abs_nonneg (β t))).trans (hz ht))
  have hu (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 1 * β t ≤ M := by
    rw [one_mul]
    exact (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg (α t))).trans (hz ht))
  refine ⟨α, β, hα, hβ, M + h, add_pos_of_nonneg_of_pos hM hh, ?_⟩
  intro κ δ hδ a n hleft hright
  let C := entropyGrid e b v L h T p q α β κ δ
  have hcell : C.HasCellBound :=
    entropyGrid_cell_bound hv hI hb hp hq hh hT hα hβ hA hB hdata κ hδ
  obtain ⟨D, hi, hd, hbound⟩ := hcell.sum a n
  refine ⟨D, hi, hd, ?_⟩
  filter_upwards [hbound, ae_positiveTime] with t ht ht0
  have hz₁ : C.boundary a t = 0 :=
    entropyGrid_boundary_zero e b v p q hb.control.lip_nonneg hh hl hu κ hδ ht0.le
      (Or.inl hleft)
  have hz₂ : C.boundary (C.node a n) t = 0 :=
    entropyGrid_boundary_zero e b v p q hb.control.lip_nonneg hh hl hu κ hδ ht0.le
      (Or.inr hright)
  rw [hz₁, hz₂, add_zero, sub_zero] at ht
  exact ht

private theorem rampMass_step_difference
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hL : 0 ≤ L) (hh : 0 < h) (hT : 0 < T) (ha : ContDiff ℝ 1 α)
    (κ : ForwardKernel 1) (hδ : 0 < δ) (q s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    rampMass e v L h T (-1) q α (gridStep κ δ (s - δ)) t -
      rampMass e v L h T (-1) q α (gridStep κ δ (s - δ - δ)) t =
      rampMass e v L h T (-1) q α (gridCell κ δ (s - δ - δ)) t := by
  let μ := configurationLebesgue 1 e
  let w := fun X => sideDensity (-1) q (v t X)
  let φ := fun r => edgeTest e L h T (-1) α (gridStep κ δ r)
  have hi (r : ℝ) : Integrable (fun X => w X * φ r t X) μ := by
    have htest : IsEntropyTest 1 (φ r) :=
      edgeTest_isTest e hL hh hT (Or.inr rfl) ha (gridStep_halfCut κ hδ r)
    have hbal : IsBalanceTest (φ r) := ⟨htest.1, htest.2.2⟩
    exact balance_test_mul_integrable hbal ht
      ((hv.time.side (σ := -1) (Or.inr rfl) q).integrable t ht)
  change (∫ X, w X * φ (s - δ) t X ∂μ) - (∫ X, w X * φ (s - δ - δ) t X ∂μ) =
    ∫ X, w X * edgeTest e L h T (-1) α (gridCell κ δ (s - δ - δ)) t X ∂μ
  rw [← integral_sub (hi (s - δ)) (hi (s - δ - δ))]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [w, φ, edgeTest, gridCell, sub_add_cancel, mul_sub]

def weightedCurrent (e : OrthonormalBasis (Fin 1) ℝ E) (b : ℝ → ℝ → E → E)
    (v : ℝ → Config E → ℝ) (L h T σ k : ℝ) (α : ℝ → ℝ) (t : ℝ) (X : Config E) : ℝ :=
  baseRamp e L h T σ α t X * current e b v σ k t X

set_option maxHeartbeats 800000 in
/-- Both current terms have exactly the same bump after summation.
The two other factors are masses in nearby cells of equal width. -/
theorem entropyGrid_diagonal
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi) (hh : 0 < h) (hT : 0 < T)
    (ha : ContDiff ℝ 1 α) (hb' : ContDiff ℝ 1 β)
    (κ : ForwardKernel 1) (hδ : 0 < δ) (s : ℝ) :
    ∀ᵐ t ∂positiveTime,
      let l := rampMass e v L h T (-1) q α (gridCell κ δ (s - δ - δ)) t
      let u := rampMass e v L h T 1 p β (gridCell κ δ (s + δ)) t
      (entropyGrid e b v L h T p q α β κ δ).diagonal s t =
        ∫ X, gridBump κ δ s (coord e X) *
          (l * weightedCurrent e b v L h T 1 p β t X -
            weightedCurrent e b v L h T (-1) q α t X * u) ∂configurationLebesgue 1 e := by
  let μ := configurationLebesgue 1 e
  let χ := gridBump κ δ s
  let φ := edgeTest e L h T (-1) α χ
  let ψ := edgeTest e L h T 1 β χ
  have hφ : IsEntropyTest 1 φ := edgeTest_isTest e hb.control.lip_nonneg hh hT
    (Or.inr rfl) ha (gridBump_halfCut κ hδ s (Or.inr rfl))
  have hψ : IsEntropyTest 1 ψ := edgeTest_isTest e hb.control.lip_nonneg hh hT
    (Or.inl rfl) hb' (gridBump_halfCut κ hδ s (Or.inl rfl))
  have hj := tested_current_integrable hv hb hq (-1) hφ
  have hf := tested_current_integrable hv hb hp 1 hψ
  filter_upwards [ae_positiveTime, hj, hf] with t ht hi₁ hi₂
  let l := rampMass e v L h T (-1) q α (gridCell κ δ (s - δ - δ)) t
  let u := rampMass e v L h T 1 p β (gridCell κ δ (s + δ)) t
  let J := fun X => φ t X * current e b v (-1) q t X
  let F := fun X => ψ t X * current e b v 1 p t X
  have hiJ : Integrable J μ := hi₁
  have hiF : Integrable F μ := hi₂
  have hm := rampMass_step_difference hv hb.control.lip_nonneg hh hT ha κ hδ q s ht.le
  simp only [PairGrid.diagonal, entropyGrid, hm, add_sub_cancel_right]
  change l * (∫ X, F X ∂μ) - (∫ X, J X ∂μ) * u =
    ∫ X, χ (coord e X) * (l * weightedCurrent e b v L h T 1 p β t X -
      weightedCurrent e b v L h T (-1) q α t X * u) ∂μ
  rw [← integral_const_mul, ← integral_mul_const,
    ← integral_sub (hiF.const_mul l) (hiJ.mul_const u)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have hrow (x y a d i j w : ℝ) :
      x * (d * w * j) - (a * w * i) * y = w * (x * (d * j) - a * i * y) := by
    ring
  exact hrow l u (baseRamp e L h T (-1) α t X) (baseRamp e L h T 1 β t X)
    (current e b v (-1) q t X) (current e b v 1 p t X) (χ (coord e X))

/-- Comparison at the bump point with arbitrary local reference masses
r times l and r times u. A nonpositive interaction of the reference
densities and currents leaves only the two spatial oscillation errors. -/
theorem diagonal_oscillation_bound {A B l u i j r θ : ℝ}
    (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hsign : l * j ≤ i * u) :
    θ * (A * j - i * B) ≤ θ * (|A - r * l| * |j| + |i| * |B - r * u|) := by
  apply mul_le_mul_of_nonneg_left _ hθ
  have h₁ := le_abs_self ((A - r * l) * j)
  have h₂ := neg_le_abs (i * (B - r * u))
  rw [abs_mul] at h₁ h₂
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hsign hr]

end OrderedCells

end OrderedScalar

end

end FE260



namespace FE260

noncomputable section

open Filter Metric
open scoped ENNReal Topology

namespace OrderedScalar

section MeshEstimate

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {ν : Measure X}
  {f g i j A χ ψ θ : X → ℝ} {δ M C B ρ : ℝ}

/-- A nonnegative integrable error controlling the oscillations of two
spatial densities at distances at most ρ. The exceptional sets may depend
on the observation point. -/
structure SpatialError (ν : Measure X) (ρ : ℝ) (f g A : X → ℝ) : Prop where
  integrable : Integrable A ν
  nonneg : ∀ x, 0 ≤ A x
  close : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, dist x y ≤ ρ →
    |f y - f x| ≤ A x + A y ∧ |g y - g x| ≤ A x + A y

private theorem SpatialError.mono (h : SpatialError ν ρ f g A)
    {r : ℝ} (hr : r ≤ ρ) : SpatialError ν r f g A := by
  refine ⟨h.integrable, h.nonneg, ?_⟩
  exact h.close.mono fun x hx => hx.mono fun y hy hd => hy (hd.trans hr)

private theorem SpatialError.of_bound [IsFiniteMeasure ν]
    (hB : 0 ≤ B) (hb : ∀ᵐ x ∂ν, |f x| ≤ B ∧ |g x| ≤ B) (r : ℝ) :
    SpatialError ν r f g (fun _ => B) := by
  refine ⟨integrable_const _, fun _ => hB, ?_⟩
  refine hb.mono fun x hx => hb.mono fun y hy _ => ?_
  constructor
  · exact (abs_sub _ _).trans (add_le_add hy.1 hx.1)
  · exact (abs_sub _ _).trans (add_le_add hy.2 hx.2)

/-- A bounded, integrable and nonnegative spatial weight. -/
structure MeshWeight (ν : Measure X) (B : ℝ) (χ : X → ℝ) : Prop where
  integrable : Integrable χ ν
  range : ∀ x, χ x ∈ Set.Icc 0 B

private theorem MeshWeight.mul (hχ : MeshWeight ν B χ)
    (hf : Integrable f ν) : Integrable (fun x => f x * χ x) ν := by
  refine integrable_mul_bounded_real hf hχ.integrable.aestronglyMeasurable
    (C := B) (Eventually.of_forall fun x => ?_)
  rw [abs_of_nonneg (hχ.range x).1]
  exact (hχ.range x).2

private theorem MeshWeight.of_continuous [BorelSpace X] [IsFiniteMeasure ν]
    (hc : Continuous χ) (hb : ∀ x, χ x ∈ Set.Icc 0 B) : MeshWeight ν B χ := by
  refine ⟨?_, hb⟩
  refine (integrable_const (μ := ν) B).mono' hc.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  change ‖χ x‖ ≤ B
  rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
  exact (hb x).2

/-- The cell on the left and the cell on the right have equal mass.
Their common mass only needs an upper bound. The middle weight is the
bump used to evaluate both currents. -/
structure MeshRow (ν : Measure X) (δ M : ℝ) (χ ψ θ : X → ℝ) : Prop where
  left : MeshWeight ν 1 χ
  right : MeshWeight ν 1 ψ
  bump : MeshWeight ν (M / δ) θ
  equal : (∫ x, χ x ∂ν) = ∫ x, ψ x ∂ν
  cell_mass : (∫ x, χ x ∂ν) ≤ 2 * δ
  bump_mass : (∫ x, θ x ∂ν) ≤ M
  near : ∀ x y, θ x ≠ 0 → χ y ≠ 0 ∨ ψ y ≠ 0 → dist x y ≤ 3 * δ

def meshTerm (ν : Measure X) (f g i j χ ψ θ : X → ℝ) : ℝ :=
  ∫ x, θ x * ((∫ y, f y * χ y ∂ν) * j x - i x * (∫ y, g y * ψ y ∂ν)) ∂ν

/-- Replacing a neighboring cell integral by the cell mass times the
value at x costs the error averaged over the cell and the error at x. -/
private theorem cell_replacement_error
    (hχ : MeshWeight ν 1 χ) (hf : Integrable f ν) (hA : Integrable A ν)
    (x : X) (hx : 0 ≤ A x) (hm : (∫ y, χ y ∂ν) ≤ 2 * δ)
    (he : ∀ᵐ y ∂ν, χ y ≠ 0 → |f y - f x| ≤ A x + A y) :
    |(∫ y, f y * χ y ∂ν) - (∫ y, χ y ∂ν) * f x| ≤
      (∫ y, A y * χ y ∂ν) + 2 * δ * A x := by
  have hi := hχ.mul hf
  have hj := hχ.integrable.mul_const (f x)
  have ha := hχ.mul hA
  have hb := hχ.integrable.mul_const (A x)
  rw [← integral_mul_const, ← integral_sub hi hj]
  calc
    _ ≤ ∫ y, A y * χ y + χ y * A x ∂ν := by
      refine abs_integral_of_ae_bound
        (f := fun y => f y * χ y - χ y * f x)
        (g := fun y => A y * χ y + χ y * A x) (ha.add hb) ?_
      refine he.mono fun y hy => ?_
      by_cases hz : χ y = 0
      · simp [hz]
      have heq : f y * χ y - χ y * f x = (f y - f x) * χ y := by ring
      rw [heq, abs_mul, abs_of_nonneg (hχ.range y).1]
      calc
        _ ≤ (A x + A y) * χ y :=
          mul_le_mul_of_nonneg_right (hy hz) (hχ.range y).1
        _ = _ := by ring
    _ ≤ _ := by
      rw [integral_add ha hb, integral_mul_const]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm hx)

private theorem row_error_algebra {a b l u p q r w z m : ℝ}
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hC : 0 ≤ C) (_hz : 0 ≤ z)
    (hp : |p| ≤ C) (hq : |q| ≤ C) (hs : l * q ≤ p * u)
    (ha : |a - r * l| ≤ m + 2 * δ * z)
    {n : ℝ} (hb : |b - r * u| ≤ n + 2 * δ * z) :
    w * (a * q - p * b) ≤ w * (C * (m + n)) + z * w * (4 * δ * C) := by
  have h₁ := diagonal_oscillation_bound (A := a) (B := b) (θ := w) hr hw hs
  have h₂ : |a - r * l| * |q| ≤ (m + 2 * δ * z) * C :=
    mul_le_mul ha hq (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h₃ : |p| * |b - r * u| ≤ C * (n + 2 * δ * z) :=
    mul_le_mul hp hb (abs_nonneg _) hC
  refine h₁.trans ((mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hw).trans ?_)
  exact le_of_eq (by ring)

set_option maxHeartbeats 750000 in
/-- A signed current interaction has a one-sided bound even if the
currents are only specified almost everywhere. The common reference
mass cancels by the pointwise entropy sign. -/
theorem MeshRow.term_bound (hrow : MeshRow ν δ M χ ψ θ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hf : Integrable f ν) (hg : Integrable g ν)
    (hcurr : ∀ᵐ x ∂ν, |i x| ≤ C ∧ |j x| ≤ C ∧ f x * j x ≤ i x * g x)
    (ha : SpatialError ν (3 * δ) f g A) :
    meshTerm ν f g i j χ ψ θ ≤
      C * M * ((∫ y, A y * χ y ∂ν) + (∫ y, A y * ψ y ∂ν)) +
        4 * δ * C * (∫ x, A x * θ x ∂ν) := by
  let m := ∫ y, A y * χ y ∂ν
  let n := ∫ y, A y * ψ y ∂ν
  let r := ∫ y, χ y ∂ν
  let d := fun x => θ x * ((∫ y, f y * χ y ∂ν) * j x - i x * (∫ y, g y * ψ y ∂ν))
  let D := fun x => θ x * (C * (m + n)) + A x * θ x * (4 * δ * C)
  have hm : 0 ≤ m := integral_nonneg fun y => mul_nonneg (ha.nonneg y) (hrow.left.range y).1
  have hn : 0 ≤ n := integral_nonneg fun y => mul_nonneg (ha.nonneg y) (hrow.right.range y).1
  have hr : 0 ≤ r := integral_nonneg fun y => (hrow.left.range y).1
  have hc : 0 ≤ C * (m + n) := mul_nonneg hC (add_nonneg hm hn)
  have h4 : 0 ≤ 4 * δ * C := mul_nonneg (mul_nonneg (by norm_num) hδ.le) hC
  have hi := hrow.bump.integrable.mul_const (C * (m + n))
  have hj := (hrow.bump.mul ha.integrable).mul_const (4 * δ * C)
  have hD : Integrable D ν := hi.add hj
  have hnon (x : X) : 0 ≤ D x :=
    add_nonneg (mul_nonneg (hrow.bump.range x).1 hc)
      (mul_nonneg (mul_nonneg (ha.nonneg x) (hrow.bump.range x).1) h4)
  have hle : ∀ᵐ x ∂ν, d x ≤ D x := by
    refine (hcurr.and ha.close).mono fun x hx => ?_
    by_cases hz : θ x = 0
    · simp [d, D, hz]
    have hl : ∀ᵐ y ∂ν, χ y ≠ 0 → |f y - f x| ≤ A x + A y :=
      hx.2.mono fun y hy h => (hy (hrow.near x y hz (Or.inl h))).1
    have hu : ∀ᵐ y ∂ν, ψ y ≠ 0 → |g y - g x| ≤ A x + A y :=
      hx.2.mono fun y hy h => (hy (hrow.near x y hz (Or.inr h))).2
    have hl' := cell_replacement_error hrow.left hf ha.integrable x
      (ha.nonneg x) hrow.cell_mass hl
    have hm' : (∫ y, ψ y ∂ν) ≤ 2 * δ := hrow.equal.symm.le.trans hrow.cell_mass
    have hu' := cell_replacement_error hrow.right hg ha.integrable x
      (ha.nonneg x) hm' hu
    rw [← hrow.equal] at hu'
    exact row_error_algebra (hrow.bump.range x).1 hr hC (ha.nonneg x)
      hx.1.1 hx.1.2.1 hx.1.2.2 hl' hu'
  have hfirst : (∫ x, d x ∂ν) ≤ ∫ x, D x ∂ν := by
    by_cases hd : Integrable d ν
    · exact integral_mono_ae hd hD hle
    · rw [integral_undef hd]
      exact integral_nonneg hnon
  change (∫ x, d x ∂ν) ≤ C * M * (m + n) + 4 * δ * C * (∫ x, A x * θ x ∂ν)
  refine hfirst.trans ?_
  unfold D
  rw [integral_add hi hj, integral_mul_const, integral_mul_const]
  have hb := mul_le_mul_of_nonneg_right hrow.bump_mass hc
  linarith only [hb]

private theorem sum_weighted_integrals {w : ℕ → X → ℝ}
    (hA : Integrable A ν) (hpos : ∀ x, 0 ≤ A x)
    (hw : ∀ k, MeshWeight ν B (w k)) (S : Finset ℕ)
    {U : ℝ} (hs : ∀ x, (∑ k ∈ S, w k x) ≤ U) :
    (∑ k ∈ S, ∫ x, A x * w k x ∂ν) ≤ (∫ x, A x ∂ν) * U := by
  have aux (s : Finset ℕ) :
      Integrable (fun x => ∑ k ∈ s, A x * w k x) ν ∧
      (∫ x, ∑ k ∈ s, A x * w k x ∂ν) = ∑ k ∈ s, ∫ x, A x * w k x ∂ν := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      have hi := (hw k).mul hA
      refine ⟨hi.add ih.1, ?_⟩
      rw [integral_add hi ih.1, ih.2]
  rw [← (aux S).2, ← integral_mul_const]
  refine integral_mono (aux S).1 (hA.mul_const U) ?_
  intro x
  change (∑ k ∈ S, A x * w k x) ≤ A x * U
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs x) (hpos x)

set_option maxHeartbeats 850000 in
/-- The error of the entire array is bounded independently of its
number of cells and width. Each side uses a partition with sum at most
one, and the bumps have sum bounded by M divided by the width. -/
theorem sum_mesh_terms
    (hδ : 0 < δ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hcurr : ∀ᵐ x ∂ν, |i x| ≤ C ∧ |j x| ≤ C ∧ f x * j x ≤ i x * g x)
    (ha : SpatialError ν (3 * δ) f g A)
    (l u w : ℕ → X → ℝ) (S : Finset ℕ)
    (hl : ∀ k, MeshWeight ν 1 (l k)) (hu : ∀ k, MeshWeight ν 1 (u k))
    (hw : ∀ k, MeshWeight ν (M / δ) (w k))
    (hrow : ∀ k ∈ S, MeshRow ν δ M (l k) (u k) (w k))
    (hls : ∀ x, (∑ k ∈ S, l k x) ≤ 1)
    (hus : ∀ x, (∑ k ∈ S, u k x) ≤ 1)
    (hws : ∀ x, (∑ k ∈ S, w k x) ≤ M / δ) :
    (∑ k ∈ S, meshTerm ν f g i j (l k) (u k) (w k)) ≤
      6 * C * M * (∫ x, A x ∂ν) := by
  have hleft := sum_weighted_integrals ha.integrable ha.nonneg hl S hls
  have hright := sum_weighted_integrals ha.integrable ha.nonneg hu S hus
  have hmid := sum_weighted_integrals ha.integrable ha.nonneg hw S hws
  have hCM := mul_nonneg hC hM
  have h4 : 0 ≤ 4 * δ * C := mul_nonneg (mul_nonneg (by norm_num) hδ.le) hC
  refine (Finset.sum_le_sum (s := S) (fun k hk =>
    (hrow k hk).term_bound hδ hC hf hg hcurr ha)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hleft hright) hCM)
    (mul_le_mul_of_nonneg_left hmid h4)).trans (le_of_eq ?_)
  let I := ∫ x, A x ∂ν
  change C * M * (I * 1 + I * 1) + 4 * δ * C * (I * (M / δ)) = 6 * C * M * I
  calc
    _ = 2 * C * M * I + 4 * C * I * (M / δ * δ) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hδ.ne']; ring

end MeshEstimate

section SpatialApproximation

variable {X : Type*} [MetricSpace X]

/-- Compactness of a subset of a graph gives uniform control of the
values at nearby base points, without continuity away from that subset. -/
private theorem compact_graph_modulus {F : X → ℝ × ℝ}
    {K : Set (X × ℝ × ℝ)} (hK : IsCompact K)
    (hs : ∀ z ∈ K, z.2 = F z.1) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : X, (x, F x) ∈ K → (y, F y) ∈ K →
      dist x y ≤ ρ → dist (F y) (F x) < η := by
  let D : Set ((X × ℝ × ℝ) × (X × ℝ × ℝ)) :=
    (K ×ˢ K) ∩ {z | η ≤ dist z.2.2 z.1.2}
  have hc : IsClosed {z : (X × ℝ × ℝ) × (X × ℝ × ℝ) |
      η ≤ dist z.2.2 z.1.2} := by
    apply isClosed_le continuous_const
    fun_prop
  have hD : IsCompact D := (hK.prod hK).inter_right hc
  have hd : Continuous (fun z : (X × ℝ × ℝ) × (X × ℝ × ℝ) => dist z.1.1 z.2.1) := by
    fun_prop
  by_cases hne : D.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hD.exists_isMinOn hne hd.continuousOn
    have hp : 0 < dist z.1.1 z.2.1 := by
      apply dist_pos.mpr
      intro he
      have hh : η ≤ dist z.2.2 z.1.2 := hz.2
      rw [hs z.2 hz.1.2, hs z.1 hz.1.1, he, dist_self] at hh
      exact (not_le_of_gt hη) hh
    refine ⟨dist z.1.1 z.2.1 / 2, half_pos hp, ?_⟩
    intro x y hx hy hxy
    apply lt_of_not_ge
    intro hn
    have hm : ((x, F x), (y, F y)) ∈ D := ⟨⟨hx, hy⟩, hn⟩
    have hh : dist z.1.1 z.2.1 ≤ dist x y := hmin hm
    exact (not_le_of_gt (half_lt_self hp)) (hh.trans hxy)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x y hx hy _
    exact lt_of_not_ge fun hn => hne ⟨((x, F x), (y, F y)), ⟨hx, hy⟩, hn⟩

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [ProperSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  {f g : X → ℝ} {B ε : ℝ}

/-- Apply inner regularity to the joint graph measure. This provides a
single good set for both densities, with a common modulus at the chosen
tolerance and a complement of arbitrarily small measure. -/
private theorem measurable_pair_good_set (F : X → ℝ × ℝ) (hF : Measurable F)
    {η : ℝ} (hη : 0 < η) :
    ∃ S : Set X, MeasurableSet S ∧ (ν S).toReal < η ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : X, x ∉ S → y ∉ S →
        dist x y ≤ ρ → dist (F y) (F x) < η := by
  let G : X → X × ℝ × ℝ := fun x => (x, F x)
  have hG : Measurable G := measurable_id.prodMk hF
  let graph : Set (X × ℝ × ℝ) := {z | z.2 = F z.1}
  have hgraph : MeasurableSet graph :=
    measurableSet_eq_fun measurable_snd (hF.comp measurable_fst)
  have hfin : ν.map G graph ≠ ⊤ := measure_ne_top _ _
  obtain ⟨K, hsub, hK, hsmall⟩ := hgraph.exists_isCompact_sdiff_lt hfin
    (ENNReal.ofReal_pos.mpr hη).ne'
  let S := (G ⁻¹' K)ᶜ
  have hS : MeasurableSet S := (hG hK.measurableSet).compl
  have he : G ⁻¹' (graph \ K) = S := by
    ext x
    change (F x = F x ∧ G x ∉ K) ↔ G x ∉ K
    simp
  rw [Measure.map_apply hG (hgraph.diff hK.measurableSet), he] at hsmall
  have hm : (ν S).toReal < η := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top ν S) ENNReal.ofReal_ne_top).mpr hsmall
    rwa [ENNReal.toReal_ofReal hη.le] at hh
  obtain ⟨ρ, hρ, hclose⟩ := compact_graph_modulus (F := F) hK
    (fun z hz => hsub hz) hη
  refine ⟨S, hS, hm, ρ, hρ, ?_⟩
  intro x y hx hy hxy
  exact hclose x y (Classical.byContradiction hx) (Classical.byContradiction hy) hxy

set_option maxHeartbeats 900000 in
/-- Every bounded measurable pair has an integrable local oscillation
error of arbitrarily small integral. In particular this approximation
allows jump discontinuities. -/
theorem exists_small_spatial_error
    (hf : Integrable f ν) (hg : Integrable g ν) (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂ν, |f x| ≤ B ∧ |g x| ≤ B) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : X → ℝ, SpatialError ν ρ f g A ∧
      (∫ x, A x ∂ν) < ε := by
  let m := (ν Set.univ).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let η := ε / (m + 2 * B + 1)
  have hden : 0 < m + 2 * B + 1 := by linarith only [hm, hB]
  have hη : 0 < η := div_pos hε hden
  have hscale : η * (m + 2 * B + 1) = ε := div_mul_cancel₀ _ hden.ne'
  let F : X → ℝ × ℝ := fun x => (hf.aemeasurable.mk f x, hg.aemeasurable.mk g x)
  have hF : Measurable F := hf.aemeasurable.measurable_mk.prodMk hg.aemeasurable.measurable_mk
  have hv : ∀ᵐ x ∂ν, F x = (f x, g x) ∧ |f x| ≤ B ∧ |g x| ≤ B := by
    filter_upwards [hf.aemeasurable.ae_eq_mk, hg.aemeasurable.ae_eq_mk, hb]
      with x hx hy hxb
    exact ⟨Prod.ext hx.symm hy.symm, hxb⟩
  obtain ⟨S, hS, hs, ρ, hρ, hclose⟩ := measurable_pair_good_set (ν := ν) F hF hη
  let b := S.indicator (fun _ : X => 2 * B)
  let A := fun x => η + b x
  have hi : Integrable (fun _ : X => η) ν := integrable_const _
  have hj : Integrable b ν := (integrable_const (μ := ν) (2 * B)).indicator hS
  have hn (x : X) : 0 ≤ b x := by
    by_cases hx : x ∈ S
    · unfold b
      rw [Set.indicator_of_mem hx]
      exact mul_nonneg zero_le_two hB
    · unfold b
      rw [Set.indicator_of_notMem hx]
  have hp (x : X) : 0 ≤ A x := add_nonneg hη.le (hn x)
  have hbad (x : X) (hx : x ∈ S) : 2 * B ≤ A x := by
    unfold A b
    rw [Set.indicator_of_mem hx]
    exact le_add_of_nonneg_left hη.le
  refine ⟨ρ, hρ, A, ⟨hi.add hj, hp, ?_⟩, ?_⟩
  · refine hv.mono fun x hx => hv.mono fun y hy hxy => ?_
    have hlarge (h : 2 * B ≤ A x + A y) :
        |f y - f x| ≤ A x + A y ∧ |g y - g x| ≤ A x + A y := by
      have h₁ := (abs_sub (f y) (f x)).trans (add_le_add hy.2.1 hx.2.1)
      have h₂ := (abs_sub (g y) (g x)).trans (add_le_add hy.2.2 hx.2.2)
      exact ⟨by linarith only [h₁, h], by linarith only [h₂, h]⟩
    by_cases hxs : x ∈ S
    · exact hlarge ((hbad x hxs).trans (le_add_of_nonneg_right (hp y)))
    by_cases hys : y ∈ S
    · exact hlarge ((hbad y hys).trans (le_add_of_nonneg_left (hp x)))
    have hh := hclose x y hxs hys hxy
    rw [hy.1, hx.1, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hh
    have hbound : η ≤ A x + A y :=
      (le_add_of_nonneg_right (hn x)).trans (le_add_of_nonneg_right (hp y))
    exact ⟨((le_max_left _ _).trans hh.le).trans hbound,
      ((le_max_right _ _).trans hh.le).trans hbound⟩
  · change (∫ x, η + b x ∂ν) < ε
    rw [integral_add hi hj]
    have he : (∫ x, b x ∂ν) = (ν S).toReal * (2 * B) := by
      unfold b
      rw [integral_indicator hS, integral_const, smul_eq_mul]
      change (ν.restrict S Set.univ).toReal * (2 * B) = _
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [he, integral_const, smul_eq_mul]
    change m * η + (ν S).toReal * (2 * B) < ε
    have hmul := mul_le_mul_of_nonneg_right hs.le (mul_nonneg zero_le_two hB)
    linarith only [hscale, hη, hmul]

/-- A mesh-independent integral bound together with the small-error
approximation gives an upper limit of zero for the signed diagonal sum.
No pointwise spatial convergence of cell averages is required. -/
theorem mesh_upper_limit
    (hf : Integrable f ν) (hg : Integrable g ν) (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂ν, |f x| ≤ B ∧ |g x| ≤ B)
    (δ D : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hest : ∀ n, ∀ A : X → ℝ, SpatialError ν (3 * δ n) f g A →
      D n ≤ C * (∫ x, A x ∂ν)) :
    (∀ n, D n ≤ C * ((ν Set.univ).toReal * B)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, D n < ε := by
  constructor
  · intro n
    have hh := hest n (fun _ => B) (SpatialError.of_bound hB hb _)
    rw [integral_const, smul_eq_mul] at hh
    exact hh
  · intro ε hε
    have hp : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
    let η := ε / (C + 1)
    have hη : 0 < η := div_pos hε hp
    have he : η * (C + 1) = ε := div_mul_cancel₀ _ hp.ne'
    obtain ⟨ρ, hρ, A, hA, hsmall⟩ := exists_small_spatial_error hf hg hB hb hη
    have ht : Tendsto (fun n => 3 * δ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδ.const_mul (3 : ℝ)
    filter_upwards [ht.eventually (Iio_mem_nhds hρ)] with n hn
    have hle := hest n A (hA.mono (show 3 * δ n ≤ ρ from hn.le))
    exact (hle.trans (mul_le_mul_of_nonneg_left hsmall.le hC)).trans_lt
      (by linarith only [he, hη])

end SpatialApproximation

section GridGeometry

variable {δ M : ℝ}

private theorem gridCell_range (κ : ForwardKernel 1) (hδ : 0 < δ) (s x : ℝ) :
    gridCell κ δ s x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(gridCell_halfCut κ hδ s (σ := 1) (Or.inl rfl)).nonneg x, ?_⟩
  exact (sub_le_self _ (gridStep_range κ δ s x).1).trans
    (gridStep_range κ δ (s + δ) x).2

private theorem gridBump_range (κ : ForwardKernel 1) (hδ : 0 < δ)
    (hM : ∀ x, |κ.val x| ≤ M) (s x : ℝ) :
    gridBump κ δ s x ∈ Set.Icc (0 : ℝ) (M / δ) := by
  refine ⟨mul_nonneg (κ.nonneg _) (inv_pos.mpr hδ).le, ?_⟩
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM _)) (inv_pos.mpr hδ).le

/-- The finite sum of consecutive cells is an exact difference of the
two extreme steps. This also gives the partition bound without limits. -/
theorem gridCell_sum (κ : ForwardKernel 1) (δ a x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, gridCell κ δ (a + (k : ℝ) * δ) x) =
      gridStep κ δ (a + (n : ℝ) * δ) x - gridStep κ δ a x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : a + ((n + 1 : ℕ) : ℝ) * δ = a + (n : ℝ) * δ + δ := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_range_succ, ih, he, gridCell]
    ring

private theorem gridCell_sum_le (κ : ForwardKernel 1) (δ a x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, gridCell κ δ (a + (k : ℝ) * δ) x) ≤ 1 := by
  rw [gridCell_sum]
  exact (sub_le_self _ (gridStep_range κ δ a x).1).trans (gridStep_range κ δ _ x).2

private theorem bump_interior (κ : ForwardKernel 1) (hδ : 0 < δ) {s x : ℝ}
    (h : gridBump κ δ s x ≠ 0) : s < x ∧ x < s + δ :=
  ⟨lt_of_not_ge fun hx => h (gridBump_zero κ hδ (Or.inl hx)),
    lt_of_not_ge fun hx => h (gridBump_zero κ hδ (Or.inr hx))⟩

private theorem cell_interior (κ : ForwardKernel 1) (hδ : 0 < δ) {s x : ℝ}
    (h : gridCell κ δ s x ≠ 0) : s < x ∧ x < s + 2 * δ :=
  ⟨lt_of_not_ge fun hx => h (gridCell_zero κ hδ (Or.inl hx)),
    lt_of_not_ge fun hx => h (gridCell_zero κ hδ (Or.inr hx))⟩

/-- Distinct open bump intervals on the grid are disjoint. -/
private theorem gridBump_unique (κ : ForwardKernel 1) (hδ : 0 < δ)
    {a x : ℝ} {k m : ℕ}
    (hk : gridBump κ δ (a + (k : ℝ) * δ) x ≠ 0)
    (hm : gridBump κ δ (a + (m : ℝ) * δ) x ≠ 0) : k = m := by
  have h₁ := bump_interior κ hδ hk
  have h₂ := bump_interior κ hδ hm
  have hle (u v : ℕ) (huv : u < v) : (u : ℝ) * δ + δ ≤ (v : ℝ) * δ := by
    have hh : ((u + 1 : ℕ) : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr huv
    rw [Nat.cast_add, Nat.cast_one] at hh
    have hmul := mul_le_mul_of_nonneg_right hh hδ.le
    rwa [add_mul, one_mul] at hmul
  rcases lt_trichotomy k m with h | h | h
  · linarith only [hle k m h, h₁.2, h₂.1]
  · exact h
  · linarith only [hle m k h, h₂.2, h₁.1]

private theorem gridBump_sum_le (κ : ForwardKernel 1) (hδ : 0 < δ)
    (hM : ∀ x, |κ.val x| ≤ M) (a x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, gridBump κ δ (a + (k : ℝ) * δ) x) ≤ M / δ := by
  let w := fun k : ℕ => gridBump κ δ (a + (k : ℝ) * δ) x
  change (∑ k ∈ Finset.range n, w k) ≤ M / δ
  by_cases h : ∃ k ∈ Finset.range n, w k ≠ 0
  · obtain ⟨k, hk, hw⟩ := h
    have he : (∑ m ∈ Finset.range n, w m) = w k := by
      apply Finset.sum_eq_single k
      · intro m _ hmk
        by_contra hm
        exact hmk (gridBump_unique κ hδ hm hw)
      · intro hnk
        exact (hnk hk).elim
    rw [he]
    exact (gridBump_range κ hδ hM _ _).2
  · have hz : (∑ k ∈ Finset.range n, w k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      exact Classical.byContradiction fun hn => h ⟨k, hk, hn⟩
    rw [hz]
    exact div_nonneg ((abs_nonneg _).trans (hM 0)) hδ.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : OrthonormalBasis (Fin 1) ℝ E}

/-- The scalar coordinate is an isometry in the one-particle,
one-dimensional configuration space. -/
private theorem coord_dist_le (e : OrthonormalBasis (Fin 1) ℝ E)
    (X Y : Config E) {r : ℝ} (hr : |coord e X - coord e Y| ≤ r) : dist X Y ≤ r := by
  have hnon : 0 ≤ r := (abs_nonneg _).trans hr
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hnon).mpr
  intro i
  rw [← coord_abs e (X - Y) i]
  have he : coord e (X - Y) = coord e X - coord e Y := by
    simp only [coord, Pi.sub_apply, inner_sub_right]
  rw [he]
  exact hr

def cellProbe (e : OrthonormalBasis (Fin 1) ℝ E) (κ : ForwardKernel 1)
    (δ s : ℝ) (X : Config E) : ℝ := gridCell κ δ s (coord e X)

def bumpProbe (e : OrthonormalBasis (Fin 1) ℝ E) (κ : ForwardKernel 1)
    (δ s : ℝ) (X : Config E) : ℝ := gridBump κ δ s (coord e X)

private theorem neighboring_probes (e : OrthonormalBasis (Fin 1) ℝ E)
    (κ : ForwardKernel 1) (hδ : 0 < δ) (s : ℝ) (X Y : Config E)
    (hx : bumpProbe e κ δ s X ≠ 0)
    (hy : cellProbe e κ δ (s - δ - δ) Y ≠ 0 ∨ cellProbe e κ δ (s + δ) Y ≠ 0) :
    dist X Y ≤ 3 * δ := by
  have h₁ := bump_interior κ hδ hx
  apply coord_dist_le e X Y
  rw [abs_le]
  rcases hy with h | h
  · have h₂ := cell_interior κ hδ h
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hδ]
  · have h₂ := cell_interior κ hδ h
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hδ]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [ProperSpace E]

private theorem assemble_scalar_coordinate (e : OrthonormalBasis (Fin 1) ℝ E)
    (z : (Fin 1 × Fin 1) → ℝ) : coord e (assemble (N := 1) e z) = z (0, 0) := by
  have hs : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext j
    rw [Finset.mem_singleton]
    exact iff_of_true (Finset.mem_univ _) (Subsingleton.elim _ _)
  change inner ℝ (e 0) (∑ j : Fin 1, z (0, j) • e j) = z (0, 0)
  rw [hs, Finset.sum_singleton, inner_smul_right, real_inner_self_eq_norm_sq,
    e.orthonormal.1 0, one_pow, mul_one]

/-- The pushforward definition of configuration Lebesgue measure assigns
an interval in the scalar coordinate its ordinary length. -/
theorem scalar_interval_volume (e : OrthonormalBasis (Fin 1) ℝ E) (a b : ℝ) :
    configurationLebesgue 1 e ((coord e) ⁻¹' Set.Icc a b) = ENNReal.ofReal (b - a) := by
  have he : (assemble (N := 1) e) ⁻¹' ((coord e) ⁻¹' Set.Icc a b) =
      Set.univ.pi (fun _ : Fin 1 × Fin 1 => Set.Icc a b) := by
    apply Set.ext
    intro z
    change coord e (assemble (N := 1) e z) ∈ Set.Icc a b ↔
      ∀ i ∈ (Set.univ : Set (Fin 1 × Fin 1)), z i ∈ Set.Icc a b
    rw [assemble_scalar_coordinate]
    constructor
    · intro hz i _
      rw [Subsingleton.elim i ((0, 0) : Fin 1 × Fin 1)]
      exact hz
    · exact fun hz => hz (0, 0) (Set.mem_univ _)
  have hm : MeasurableSet ((coord e) ⁻¹' Set.Icc a b) :=
    (coord_smooth e).continuous.measurable measurableSet_Icc
  rw [configurationLebesgue, Measure.map_apply (assemble_measurable 1 e) hm, he]
  change (Measure.pi (fun _ : Fin 1 × Fin 1 => (volume : Measure ℝ)))
    (Set.univ.pi (fun _ : Fin 1 × Fin 1 => Set.Icc a b)) = _
  rw [Measure.pi_pi]
  have hone : (Finset.univ : Finset (Fin 1 × Fin 1)) = {(0, 0)} := by
    apply Finset.ext
    intro i
    rw [Finset.mem_singleton]
    exact iff_of_true (Finset.mem_univ _) (Subsingleton.elim _ _)
  rw [hone, Finset.prod_singleton, Real.volume_Icc]

private theorem integral_restrict_of_vanishing
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {S : Set Y}
    (hs : MeasurableSet S) (f : Y → ℝ) (hz : ∀ x, x ∉ S → f x = 0) :
    (∫ x, f x ∂μ.restrict S) = ∫ x, f x ∂μ := by
  rw [← integral_indicator hs]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ S
  · exact Set.indicator_of_mem hx f
  · rw [Set.indicator_of_notMem hx, hz x hx]

private theorem scalar_supported_integral_le
    (e : OrthonormalBasis (Fin 1) ℝ E) {u w B : ℝ} (huw : u ≤ w)
    (f : Config E → ℝ) (hf : ∀ X, f X ∈ Set.Icc 0 B)
    (hz : ∀ X, coord e X ≤ u ∨ w ≤ coord e X → f X = 0) :
    (∫ X, f X ∂configurationLebesgue 1 e) ≤ (w - u) * B := by
  let μ := configurationLebesgue 1 e
  let S := (coord e) ⁻¹' Set.Icc u w
  have hs : MeasurableSet S := (coord_smooth e).continuous.measurable measurableSet_Icc
  have hvol : μ S = ENNReal.ofReal (w - u) := scalar_interval_volume e u w
  let _ : IsFiniteMeasure (μ.restrict S) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hvol]
    exact ENNReal.ofReal_lt_top
  have hout (X : Config E) (hx : X ∉ S) : f X = 0 := by
    apply hz
    rcases le_or_gt (coord e X) u with h | h
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt fun h' => hx ⟨h.le, h'.le⟩)
  change (∫ X, f X ∂μ) ≤ _
  rw [← integral_restrict_of_vanishing (μ := μ) hs f hout]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun X => (hf X).1)
    (integrable_const (μ := μ.restrict S) B)
    (Eventually.of_forall fun X => (hf X).2)).trans ?_
  rw [integral_const, smul_eq_mul]
  change (μ.restrict S Set.univ).toReal * B ≤ (w - u) * B
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hvol,
    ENNReal.toReal_ofReal (sub_nonneg.mpr huw)]

private theorem cellProbe_mass_le (e : OrthonormalBasis (Fin 1) ℝ E)
    (κ : ForwardKernel 1) (hδ : 0 < δ) (s : ℝ) :
    (∫ X, cellProbe e κ δ s X ∂configurationLebesgue 1 e) ≤ 2 * δ := by
  have h := scalar_supported_integral_le e (u := s) (w := s + 2 * δ) (B := 1)
    (by linarith only [hδ]) (cellProbe e κ δ s)
    (fun X => gridCell_range κ hδ s (coord e X))
    (fun X hx => gridCell_zero κ hδ hx)
  linarith only [h]

private theorem bumpProbe_mass_le (e : OrthonormalBasis (Fin 1) ℝ E)
    (κ : ForwardKernel 1) (hδ : 0 < δ) (hM : ∀ x, |κ.val x| ≤ M) (s : ℝ) :
    (∫ X, bumpProbe e κ δ s X ∂configurationLebesgue 1 e) ≤ M := by
  have h := scalar_supported_integral_le e (u := s) (w := s + δ) (B := M / δ)
    (by linarith only [hδ]) (bumpProbe e κ δ s)
    (fun X => gridBump_range κ hδ hM s (coord e X))
    (fun X hx => gridBump_zero κ hδ hx)
  have he : δ * (M / δ) = M := by rw [mul_comm, div_mul_cancel₀ _ hδ.ne']
  rwa [add_sub_cancel_left, he] at h

/-- Translation invariance is enough to identify the masses of two
cells. No formula for the antiderivative of the bump is needed. -/
private theorem cellProbe_mass_eq (e : OrthonormalBasis (Fin 1) ℝ E)
    (κ : ForwardKernel 1) (hδ : 0 < δ) (s u : ℝ) :
    (∫ X, cellProbe e κ δ s X ∂configurationLebesgue 1 e) =
      ∫ X, cellProbe e κ δ u X ∂configurationLebesgue 1 e := by
  let F := fun (r : ℝ) (z : (Fin 1 × Fin 1) → ℝ) => gridCell κ δ r (z (0, 0))
  have he (r : ℝ) : (∫ X, cellProbe e κ δ r X ∂configurationLebesgue 1 e) =
      ∫ z, F r z := by
    have hc : Continuous (cellProbe e κ δ r) :=
      (gridCell_halfCut κ hδ r (σ := 1) (Or.inl rfl)).smooth.continuous.comp
        (coord_smooth e).continuous
    rw [configurationLebesgue, integral_map (assemble_measurable 1 e).aemeasurable
      hc.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change gridCell κ δ r (coord e (assemble (N := 1) e z)) = gridCell κ δ r (z (0, 0))
    rw [assemble_scalar_coordinate]
  let v : (Fin 1 × Fin 1) → ℝ := fun _ => u - s
  have htr : (∫ z, F u (z + v)) = ∫ z, F u z := integral_add_right_eq_self (F u) v
  rw [he s, he u, ← htr]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change gridCell κ δ s (z (0, 0)) = gridCell κ δ u (z (0, 0) + (u - s))
  unfold gridCell gridStep
  rw [show z (0, 0) + (u - s) - (u + δ) = z (0, 0) - (s + δ) by ring,
    show z (0, 0) + (u - s) - u = z (0, 0) - s by ring]

/-- A fixed bounded spatial interval containing all the probes of any
mesh of width at most one whose centers satisfy |s| ≤ R. -/
def diagonalStrip (e : OrthonormalBasis (Fin 1) ℝ E) (R : ℝ) : Set (Config E) :=
  (coord e) ⁻¹' Set.Icc (-(R + 4)) (R + 4)

def stripMeasure (e : OrthonormalBasis (Fin 1) ℝ E) (R : ℝ) : Measure (Config E) :=
  (configurationLebesgue 1 e).restrict (diagonalStrip e R)

private theorem diagonalStrip_measurable (e : OrthonormalBasis (Fin 1) ℝ E) (R : ℝ) :
    MeasurableSet (diagonalStrip e R) :=
  (coord_smooth e).continuous.measurable measurableSet_Icc

private theorem stripMeasure_finite (e : OrthonormalBasis (Fin 1) ℝ E) (R : ℝ) :
    IsFiniteMeasure (stripMeasure e R) := by
  constructor
  rw [stripMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    diagonalStrip, scalar_interval_volume]
  exact ENNReal.ofReal_lt_top

private theorem diagonalStrip_ball (e : OrthonormalBasis (Fin 1) ℝ E) (R : ℝ)
    {r : ℝ} (hr : R + 4 ≤ r) (hr0 : 0 ≤ r) :
    diagonalStrip e R ⊆ closedBall (0 : Config E) r := by
  intro X hx
  change -(R + 4) ≤ coord e X ∧ coord e X ≤ R + 4 at hx
  rw [mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg hr0).mpr
  intro i
  rw [← coord_abs e X i]
  exact (abs_le.mpr hx).trans hr

private theorem probes_vanish_outside (e : OrthonormalBasis (Fin 1) ℝ E)
    (κ : ForwardKernel 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {R s : ℝ} (hs : |s| ≤ R)
    (X : Config E) (hx : X ∉ diagonalStrip e R) :
    cellProbe e κ δ (s - δ - δ) X = 0 ∧ cellProbe e κ δ (s + δ) X = 0 ∧
      bumpProbe e κ δ s X = 0 := by
  have hlow := (abs_le.mp hs).1
  have hhigh := (abs_le.mp hs).2
  change ¬ (-(R + 4) ≤ coord e X ∧ coord e X ≤ R + 4) at hx
  unfold cellProbe bumpProbe
  rcases lt_or_ge (coord e X) (-(R + 4)) with h | h
  · refine ⟨gridCell_zero κ hδ (Or.inl ?_), gridCell_zero κ hδ (Or.inl ?_),
      gridBump_zero κ hδ (Or.inl ?_)⟩ <;> linarith only [h, hlow, hδ1, hδ]
  · have hh : R + 4 < coord e X := lt_of_not_ge fun h' => hx ⟨h, h'⟩
    refine ⟨gridCell_zero κ hδ (Or.inr ?_), gridCell_zero κ hδ (Or.inr ?_),
      gridBump_zero κ hδ (Or.inr ?_)⟩ <;> linarith only [hh, hhigh, hδ1, hδ]

private theorem strip_cell_weight (e : OrthonormalBasis (Fin 1) ℝ E)
    (κ : ForwardKernel 1) (hδ : 0 < δ) (R s : ℝ) :
    MeshWeight (stripMeasure e R) 1 (cellProbe e κ δ s) := by
  let _ : IsFiniteMeasure (stripMeasure e R) := stripMeasure_finite e R
  have hc : Continuous (cellProbe e κ δ s) :=
    (gridCell_halfCut κ hδ s (σ := 1) (Or.inl rfl)).smooth.continuous.comp
      (coord_smooth e).continuous
  exact MeshWeight.of_continuous hc (fun X => gridCell_range κ hδ s (coord e X))

private theorem strip_bump_weight (e : OrthonormalBasis (Fin 1) ℝ E)
    (κ : ForwardKernel 1) (hδ : 0 < δ) (hM : ∀ x, |κ.val x| ≤ M) (R s : ℝ) :
    MeshWeight (stripMeasure e R) (M / δ) (bumpProbe e κ δ s) := by
  let _ : IsFiniteMeasure (stripMeasure e R) := stripMeasure_finite e R
  have hc : Continuous (bumpProbe e κ δ s) :=
    (gridBump_halfCut κ hδ s (σ := 1) (Or.inl rfl)).smooth.continuous.comp
      (coord_smooth e).continuous
  exact MeshWeight.of_continuous hc (fun X => gridBump_range κ hδ hM s (coord e X))

/-- All normalization, overlap and distance conditions for the actual
three probes centered at a scalar grid separator. -/
theorem strip_mesh_row (e : OrthonormalBasis (Fin 1) ℝ E)
    (κ : ForwardKernel 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : ∀ x, |κ.val x| ≤ M) {R s : ℝ} (hs : |s| ≤ R) :
    MeshRow (stripMeasure e R) δ M (cellProbe e κ δ (s - δ - δ))
      (cellProbe e κ δ (s + δ)) (bumpProbe e κ δ s) := by
  have hm := diagonalStrip_measurable e R
  have hv := probes_vanish_outside e κ hδ hδ1 hs
  have hl := integral_restrict_of_vanishing (μ := configurationLebesgue 1 e) hm
    (cellProbe e κ δ (s - δ - δ)) (fun X hx => (hv X hx).1)
  have hu := integral_restrict_of_vanishing (μ := configurationLebesgue 1 e) hm
    (cellProbe e κ δ (s + δ)) (fun X hx => (hv X hx).2.1)
  have hw := integral_restrict_of_vanishing (μ := configurationLebesgue 1 e) hm
    (bumpProbe e κ δ s) (fun X hx => (hv X hx).2.2)
  refine ⟨strip_cell_weight e κ hδ R _, strip_cell_weight e κ hδ R _,
    strip_bump_weight e κ hδ hM R _, ?_, ?_, ?_, neighboring_probes e κ hδ s⟩
  · exact hl.trans ((cellProbe_mass_eq e κ hδ _ _).trans hu.symm)
  · exact hl.le.trans (cellProbe_mass_le e κ hδ _)
  · exact hw.le.trans (bumpProbe_mass_le e κ hδ hM s)

set_option maxHeartbeats 900000 in
/-- Apply the abstract estimate to the translated cells and bumps.
The left and right partitions have different offsets. -/
theorem strip_mesh_sum (e : OrthonormalBasis (Fin 1) ℝ E)
    (κ : ForwardKernel 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : ∀ x, |κ.val x| ≤ M) {R a C : ℝ} {n : ℕ}
    (hcenters : ∀ k ∈ Finset.range n, |a + (k : ℝ) * δ| ≤ R)
    {f g i j A : Config E → ℝ}
    (hC : 0 ≤ C) (hf : Integrable f (stripMeasure e R))
    (hg : Integrable g (stripMeasure e R))
    (hcurr : ∀ᵐ X ∂stripMeasure e R,
      |i X| ≤ C ∧ |j X| ≤ C ∧ f X * j X ≤ i X * g X)
    (ha : SpatialError (stripMeasure e R) (3 * δ) f g A) :
    (∑ k ∈ Finset.range n, meshTerm (stripMeasure e R) f g i j
      (cellProbe e κ δ (a + (k : ℝ) * δ - δ - δ))
      (cellProbe e κ δ (a + (k : ℝ) * δ + δ))
      (bumpProbe e κ δ (a + (k : ℝ) * δ))) ≤
      6 * C * M * (∫ X, A X ∂stripMeasure e R) := by
  let l := fun k : ℕ => cellProbe e κ δ (a + (k : ℝ) * δ - δ - δ)
  let u := fun k : ℕ => cellProbe e κ δ (a + (k : ℝ) * δ + δ)
  let w := fun k : ℕ => bumpProbe e κ δ (a + (k : ℝ) * δ)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine sum_mesh_terms hδ hM0 hC hf hg hcurr ha l u w (Finset.range n)
    (fun k => strip_cell_weight e κ hδ R _)
    (fun k => strip_cell_weight e κ hδ R _)
    (fun k => strip_bump_weight e κ hδ hM R _)
    (fun k hk => strip_mesh_row e κ hδ hδ1 hM (hcenters k hk)) ?_ ?_ ?_
  · intro X
    have he (k : ℕ) : l k X = gridCell κ δ (a - δ - δ + (k : ℝ) * δ) (coord e X) := by
      unfold l cellProbe
      rw [show a + (k : ℝ) * δ - δ - δ = a - δ - δ + (k : ℝ) * δ by ring]
    simp only [he]
    exact gridCell_sum_le κ δ _ _ n
  · intro X
    have he (k : ℕ) : u k X = gridCell κ δ (a + δ + (k : ℝ) * δ) (coord e X) := by
      unfold u cellProbe
      rw [show a + (k : ℝ) * δ + δ = a + δ + (k : ℝ) * δ by ring]
    simp only [he]
    exact gridCell_sum_le κ δ _ _ n
  · intro X
    exact gridBump_sum_le κ hδ hM a (coord e X) n

end GridGeometry

section ActualDiagonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {e : OrthonormalBasis (Fin 1) ℝ E} {lo hi K L h T p q δ R M : ℝ}
  {s₀ : Law E → ℝ} {b : ℝ → ℝ → E → E} {v : ℝ → Config E → ℝ}
  {α β : ℝ → ℝ}

/-- Density weighted only by its moving ramp. The cell weight is
applied later, so the same density works at every mesh size. -/
def edgeDensity (e : OrthonormalBasis (Fin 1) ℝ E) (v : ℝ → Config E → ℝ)
    (L h T σ k : ℝ) (α : ℝ → ℝ) (t : ℝ) (X : Config E) : ℝ :=
  sideDensity σ k (v t X) * baseRamp e L h T σ α t X

private theorem rampMass_cell_restrict
    (e : OrthonormalBasis (Fin 1) ℝ E) (v : ℝ → Config E → ℝ)
    (L h T σ k : ℝ) (α : ℝ → ℝ) (t : ℝ) (κ : ForwardKernel 1) (δ s R : ℝ)
    (hz : ∀ X, X ∉ diagonalStrip e R → cellProbe e κ δ s X = 0) :
    rampMass e v L h T σ k α (gridCell κ δ s) t =
      ∫ X, edgeDensity e v L h T σ k α t X * cellProbe e κ δ s X ∂stripMeasure e R := by
  let f := fun X => edgeDensity e v L h T σ k α t X * cellProbe e κ δ s X
  have he := integral_restrict_of_vanishing (μ := configurationLebesgue 1 e)
    (diagonalStrip_measurable e R) f (fun X hx => by unfold f; rw [hz X hx, mul_zero])
  change (∫ X, sideDensity σ k (v t X) *
    edgeTest e L h T σ α (gridCell κ δ s) t X ∂configurationLebesgue 1 e) =
    ∫ X, f X ∂stripMeasure e R
  rw [stripMeasure, he]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  change sideDensity σ k (v t X) * (baseRamp e L h T σ α t X * gridCell κ δ s (coord e X)) =
    sideDensity σ k (v t X) * baseRamp e L h T σ α t X * gridCell κ δ s (coord e X)
  rw [mul_assoc]

set_option maxHeartbeats 900000 in
/-- The diagonal term from the synchronized entropy inequalities is
exactly a row of the spatial estimate on a fixed finite measure space. -/
private theorem entropyGrid_diagonal_on_strip
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi) (hh : 0 < h) (hT : 0 < T)
    (ha : ContDiff ℝ 1 α) (hb' : ContDiff ℝ 1 β)
    (κ : ForwardKernel 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {s : ℝ} (hs : |s| ≤ R) :
    ∀ᵐ t ∂positiveTime,
      (entropyGrid e b v L h T p q α β κ δ).diagonal s t =
        meshTerm (stripMeasure e R)
          (edgeDensity e v L h T (-1) q α t) (edgeDensity e v L h T 1 p β t)
          (weightedCurrent e b v L h T (-1) q α t) (weightedCurrent e b v L h T 1 p β t)
          (cellProbe e κ δ (s - δ - δ)) (cellProbe e κ δ (s + δ)) (bumpProbe e κ δ s) := by
  have hz := probes_vanish_outside e κ hδ hδ1 hs
  refine (entropyGrid_diagonal hv hb hp hq hh hT ha hb' κ hδ s).mono fun t ht => ?_
  let l := rampMass e v L h T (-1) q α (gridCell κ δ (s - δ - δ)) t
  let u := rampMass e v L h T 1 p β (gridCell κ δ (s + δ)) t
  let i := weightedCurrent e b v L h T (-1) q α t
  let j := weightedCurrent e b v L h T 1 p β t
  let d := fun X => bumpProbe e κ δ s X * (l * j X - i X * u)
  have hdiag : (entropyGrid e b v L h T p q α β κ δ).diagonal s t =
      ∫ X, d X ∂configurationLebesgue 1 e := ht
  have hd := integral_restrict_of_vanishing (μ := configurationLebesgue 1 e)
    (diagonalStrip_measurable e R) d (fun X hx => by
      unfold d
      rw [(hz X hx).2.2, zero_mul])
  have hl : l = (∫ X, edgeDensity e v L h T (-1) q α t X *
      cellProbe e κ δ (s - δ - δ) X ∂stripMeasure e R) :=
    rampMass_cell_restrict e v L h T (-1) q α t κ δ (s - δ - δ) R
      (fun X hx => (hz X hx).1)
  have hu : u = (∫ X, edgeDensity e v L h T 1 p β t X *
      cellProbe e κ δ (s + δ) X ∂stripMeasure e R) :=
    rampMass_cell_restrict e v L h T 1 p β t κ δ (s + δ) R
      (fun X hx => (hz X hx).2.1)
  refine hdiag.trans (hd.symm.trans ?_)
  unfold meshTerm
  rw [← hl, ← hu] <;> rfl

set_option maxHeartbeats 1500000 in
private theorem edgeDensity_integrable
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (L h T k R : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha : ContDiff ℝ 1 α) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (edgeDensity e v L h T σ k α t) (stripMeasure e R) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (R + 4)
  let B := closedBall (0 : Config E) (n : ℝ)
  have hsub : diagonalStrip e R ⊆ B := diagonalStrip_ball e R hn.le (Nat.cast_nonneg n)
  let f := fun X => sideDensity σ k (v t X)
  let g := baseRamp e L h T σ α t
  have hi : IntegrableOn f B (configurationLebesgue 1 e) :=
    (hv.time.side hσ k).integrable t ht n
  have hi' : Integrable f (stripMeasure e R) := hi.mono_set hsub
  have hinc : Continuous (fun X : Config E => (t, X)) :=
    continuous_const.prodMk continuous_id
  have hc : Continuous g := (baseRamp_smooth e L h T σ ha).continuous.comp hinc
  have hB : IsCompact B := isCompact_closedBall _ _
  have hne : B.Nonempty := ⟨0, mem_closedBall_self (Nat.cast_nonneg n)⟩
  obtain ⟨z, _, hmax⟩ := hB.exists_isMaxOn hne hc.norm.continuousOn
  have hmem : ∀ᵐ X ∂stripMeasure e R, X ∈ diagonalStrip e R :=
    ae_restrict_mem (diagonalStrip_measurable e R)
  change Integrable (fun X => f X * g X) (stripMeasure e R)
  refine integrable_mul_bounded_real hi' hc.aestronglyMeasurable
    (C := ‖g z‖) (hmem.mono fun X hx => ?_)
  rw [← Real.norm_eq_abs]
  exact hmax (hsub hx)

private theorem weightedCurrent_le_density
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {k σ : ℝ} (hk : k ∈ Set.Ioo lo hi) (hσ : σ = 1 ∨ σ = -1)
    (h T : ℝ) (α : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (X : Config E)
    (hx : v t X ∈ Set.Ioo lo hi) :
    |weightedCurrent e b v L h T σ k α t X| ≤ K * |edgeDensity e v L h T σ k α t X| := by
  have hc : |current e b v σ k t X| ≤ K * sideDensity σ k (v t X) := by
    change |coord e (sideFlux b v σ k t X)| ≤ _
    rw [coord_abs e _ 0]
    exact (hb.side_bounds (v := v) hI hk hσ ht X hx).1 0
  have ha := baseRamp_nonneg e L h T σ α t X
  have hpos := sideDensity_nonneg hσ k (v t X)
  rw [weightedCurrent, edgeDensity, abs_mul, abs_of_nonneg ha,
    abs_of_nonneg (mul_nonneg hpos ha)]
  refine (mul_le_mul_of_nonneg_left hc ha).trans (le_of_eq ?_)
  exact (mul_comm _ _).trans (mul_assoc _ _ _)

/-- At the shared bump point the two weighted currents have the
favorable interaction sign. The factors from the two ramps are both
nonnegative and can therefore be inserted before integration. -/
private theorem weighted_current_sign
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi)
    (h T : ℝ) (α β : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (X : Config E)
    (hx : v t X ∈ Set.Ioo lo hi) :
    edgeDensity e v L h T (-1) q α t X * weightedCurrent e b v L h T 1 p β t X ≤
      weightedCurrent e b v L h T (-1) q α t X * edgeDensity e v L h T 1 p β t X := by
  have hraw : sideDensity (-1) q (v t X) * current e b v 1 p t X ≤
      current e b v (-1) q t X * sideDensity 1 p (v t X) := by
    exact sub_nonpos.mp (hb.side_interaction_signs (v := v) hI ht hp hq X hx 0 0).2.2
  have hscale {l u i j a c : ℝ} (hs : l * j ≤ i * u) (hn : 0 ≤ a * c) :
      l * a * (c * j) ≤ a * i * (u * c) := by
    rw [mul_comm l a, mul_comm u c, mul_mul_mul_comm a l c j,
      mul_mul_mul_comm a i c u]
    exact mul_le_mul_of_nonneg_left hs hn
  exact hscale hraw (mul_nonneg (baseRamp_nonneg e L h T (-1) α t X)
    (baseRamp_nonneg e L h T 1 β t X))

set_option maxHeartbeats 1100000 in
/-- Quantitative estimate for the complete signed diagonal sum of the
entropy grid. Its coefficient is independent of the mesh width, number
of separators and spatial oscillations of v. -/
theorem entropyGrid_diagonal_estimate
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi) (hh : 0 < h) (hT : 0 < T)
    (ha : ContDiff ℝ 1 α) (hb' : ContDiff ℝ 1 β)
    (κ : ForwardKernel 1) (hM : ∀ x, |κ.val x| ≤ M)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {a : ℝ} {n : ℕ}
    (hcenters : ∀ k ∈ Finset.range n, |a + (k : ℝ) * δ| ≤ R) :
    ∀ᵐ t ∂positiveTime, ∀ B : ℝ, 0 ≤ B →
      (∀ᵐ X ∂stripMeasure e R, |edgeDensity e v L h T (-1) q α t X| ≤ B ∧
        |edgeDensity e v L h T 1 p β t X| ≤ B) →
      ∀ A : Config E → ℝ, SpatialError (stripMeasure e R) (3 * δ)
        (edgeDensity e v L h T (-1) q α t) (edgeDensity e v L h T 1 p β t) A →
      (entropyGrid e b v L h T p q α β κ δ).diagonalSum a n t ≤
        6 * (K * B) * M * (∫ X, A X ∂stripMeasure e R) := by
  let μ := configurationLebesgue 1 e
  let ν := stripMeasure e R
  let C := entropyGrid e b v L h T p q α β κ δ
  let F := edgeDensity e v L h T (-1) q α
  let G := edgeDensity e v L h T 1 p β
  let I := weightedCurrent e b v L h T (-1) q α
  let J := weightedCurrent e b v L h T 1 p β
  let d := fun (s t : ℝ) => meshTerm ν (F t) (G t) (I t) (J t)
    (cellProbe e κ δ (s - δ - δ)) (cellProbe e κ δ (s + δ)) (bumpProbe e κ δ s)
  have hrows : ∀ᵐ t ∂positiveTime, ∀ k : ℕ, k ∈ Finset.range n →
      C.diagonal (a + (k : ℝ) * δ) t = d (a + (k : ℝ) * δ) t := by
    apply ae_all_iff.mpr
    intro k
    by_cases hk : k ∈ Finset.range n
    · have he := entropyGrid_diagonal_on_strip hv hb hp hq hh hT ha hb' κ hδ hδ1
        (hcenters k hk)
      exact he.mono fun t ht _ => ht
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [ae_positiveTime, hv.values, hrows] with t ht hvals hr
  intro B hB hbound A hA
  have hx : ∀ᵐ X ∂ν, v t X ∈ Set.Ioo lo hi := ae_restrict_of_ae hvals
  have hcurr : ∀ᵐ X ∂ν, |I t X| ≤ K * B ∧ |J t X| ≤ K * B ∧
      F t X * J t X ≤ I t X * G t X := by
    refine (hx.and hbound).mono fun X hX => ?_
    have hleft := weightedCurrent_le_density (v := v) hI hb hq (Or.inr rfl)
      h T α ht.le X hX.1
    have hright := weightedCurrent_le_density (v := v) hI hb hp (Or.inl rfl)
      h T β ht.le X hX.1
    exact ⟨hleft.trans (mul_le_mul_of_nonneg_left hX.2.1 hb.control.speed_nonneg),
      hright.trans (mul_le_mul_of_nonneg_left hX.2.2 hb.control.speed_nonneg),
      weighted_current_sign (v := v) hI hb hp hq h T α β ht.le X hX.1⟩
  have hf : Integrable (F t) ν :=
    edgeDensity_integrable hv L h T q R (Or.inr rfl) ha ht.le
  have hg : Integrable (G t) ν :=
    edgeDensity_integrable hv L h T p R (Or.inl rfl) hb' ht.le
  have he : C.diagonalSum a n t = ∑ k ∈ Finset.range n, d (a + (k : ℝ) * δ) t := by
    unfold PairGrid.diagonalSum
    exact Finset.sum_congr rfl fun k hk => hr k hk
  change C.diagonalSum a n t ≤ _
  rw [he]
  exact strip_mesh_sum e κ hδ hδ1 hM hcenters (mul_nonneg hb.control.speed_nonneg hB)
    hf hg hcurr hA

private theorem edgeDensity_zero_late
    (e : OrthonormalBasis (Fin 1) ℝ E) (v : ℝ → Config E → ℝ)
    (L h T σ k : ℝ) (α : ℝ → ℝ) {t : ℝ} (ht : T ≤ t) (X : Config E) :
    edgeDensity e v L h T σ k α t X = 0 := by
  rw [edgeDensity, baseRamp, rampTime, oneSidedSquare_cutoff.zero _ (sub_nonpos.mpr ht),
    mul_zero, zero_mul, mul_zero]

set_option maxHeartbeats 1500000 in
/-- A single bound for one ramp density over the whole fixed spatial
interval and nonnegative time axis. The time cutoff makes the density
identically zero at and after T. -/
private theorem edgeDensity_strip_bound
    (e : OrthonormalBasis (Fin 1) ℝ E) (v : ℝ → Config E → ℝ)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hT : 0 < T) (hR : 0 ≤ R)
    (L h σ k : ℝ) (ha : ContDiff ℝ 1 α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 ≤ t → ∀ X ∈ diagonalStrip e R,
      v t X ∈ Set.Ioo lo hi → |edgeDensity e v L h T σ k α t X| ≤ B := by
  let D := (Set.Icc (0 : ℝ) T ×ˢ closedBall (0 : Config E) (R + 4)) ×ˢ Set.Icc lo hi
  let H := fun z : (ℝ × Config E) × ℝ =>
    sideDensity σ k z.2 * baseRamp e L h T σ α z.1.1 z.1.2
  have hd : Continuous (fun r : ℝ => sideDensity σ k r) := by
    unfold sideDensity
    fun_prop
  have hc : Continuous H := (hd.comp continuous_snd).mul
    ((baseRamp_smooth e L h T σ ha).continuous.comp continuous_fst)
  have hD : IsCompact D := (isCompact_Icc.prod (isCompact_closedBall _ _)).prod isCompact_Icc
  have hR' : 0 ≤ R + 4 := by linarith only [hR]
  have hne : D.Nonempty := ⟨((0, 0), 0),
    ⟨⟨le_rfl, hT.le⟩, mem_closedBall_self hR'⟩, hI.1.le, hI.2.le⟩
  obtain ⟨z, _, hmax⟩ := hD.exists_isMaxOn hne hc.norm.continuousOn
  refine ⟨‖H z‖, norm_nonneg _, ?_⟩
  intro t ht X hx hval
  rcases le_or_gt T t with hlate | hearly
  · rw [edgeDensity_zero_late e v L h T σ k α hlate X, abs_zero]
    exact norm_nonneg _
  have hm : ((t, X), v t X) ∈ D :=
    ⟨⟨⟨ht, hearly.le⟩, diagonalStrip_ball e R le_rfl hR' hx⟩, hval.1.le, hval.2.le⟩
  rw [← Real.norm_eq_abs]
  exact hmax hm

/-- A sequence of signed diagonal sums is bounded above uniformly,
vanishes from above after the test horizon, and has nonpositive upper
limit almost everywhere in time. This statement does not require time
measurability of the individual currents. -/
def DiagonalControl (T : ℝ) (D : ℕ → ℝ → ℝ) : Prop :=
  ∃ U : ℝ, 0 ≤ U ∧ ∀ᵐ t ∂positiveTime,
    (∀ n, D n t ≤ U) ∧ (T ≤ t → ∀ n, D n t ≤ 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, D n t < ε

set_option maxHeartbeats 1300000 in
/-- The scalar entropy solution satisfies the diagonal control for
arbitrary shrinking meshes in a fixed bounded spatial interval. -/
theorem entropyGrid_diagonal_control
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi) (hh : 0 < h) (hT : 0 < T)
    (ha : ContDiff ℝ 1 α) (hb' : ContDiff ℝ 1 β) (hR : 0 ≤ R)
    (κ : ForwardKernel 1) (δ a : ℕ → ℝ) (n : ℕ → ℕ)
    (hδ : ∀ m, 0 < δ m) (hδ1 : ∀ m, δ m ≤ 1)
    (hlim : Tendsto δ atTop (𝓝 0))
    (hcenters : ∀ m, ∀ k ∈ Finset.range (n m), |a m + (k : ℝ) * δ m| ≤ R) :
    DiagonalControl T (fun m t =>
      (entropyGrid e b v L h T p q α β κ (δ m)).diagonalSum (a m) (n m) t) := by
  let ν := stripMeasure e R
  let _ : IsFiniteMeasure ν := stripMeasure_finite e R
  let F := edgeDensity e v L h T (-1) q α
  let G := edgeDensity e v L h T 1 p β
  let D := fun m t =>
    (entropyGrid e b v L h T p q α β κ (δ m)).diagonalSum (a m) (n m) t
  obtain ⟨M, hM, _⟩ := κ.bounds
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨B₁, hB₁, h₁⟩ := edgeDensity_strip_bound e v hI hT hR L h (-1) q ha
  obtain ⟨B₂, hB₂, h₂⟩ := edgeDensity_strip_bound e v hI hT hR L h 1 p hb'
  let B := max B₁ B₂
  have hB : 0 ≤ B := hB₁.trans (le_max_left _ _)
  let C := 6 * (K * B) * M
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (by norm_num) (mul_nonneg hb.control.speed_nonneg hB)) hM0
  let U := C * ((ν Set.univ).toReal * B)
  have hU : 0 ≤ U := mul_nonneg hC (mul_nonneg ENNReal.toReal_nonneg hB)
  have hest : ∀ᵐ t ∂positiveTime, ∀ m : ℕ, ∀ B' : ℝ, 0 ≤ B' →
      (∀ᵐ X ∂ν, |F t X| ≤ B' ∧ |G t X| ≤ B') →
      ∀ A : Config E → ℝ, SpatialError ν (3 * δ m) (F t) (G t) A →
        D m t ≤ 6 * (K * B') * M * (∫ X, A X ∂ν) := by
    apply ae_all_iff.mpr
    intro m
    exact entropyGrid_diagonal_estimate hv hI hb hp hq hh hT ha hb' κ hM
      (hδ m) (hδ1 m) (hcenters m)
  refine ⟨U, hU, ?_⟩
  filter_upwards [ae_positiveTime, hv.values, hest] with t ht hx he
  have hmem : ∀ᵐ X ∂ν, X ∈ diagonalStrip e R :=
    ae_restrict_mem (diagonalStrip_measurable e R)
  have hvals : ∀ᵐ X ∂ν, v t X ∈ Set.Ioo lo hi := ae_restrict_of_ae hx
  have hbound : ∀ᵐ X ∂ν, |F t X| ≤ B ∧ |G t X| ≤ B := by
    refine (hmem.and hvals).mono fun X hX => ?_
    exact ⟨(h₁ t ht.le X hX.1 hX.2).trans (le_max_left _ _),
      (h₂ t ht.le X hX.1 hX.2).trans (le_max_right _ _)⟩
  have hf : Integrable (F t) ν := edgeDensity_integrable hv L h T q R (Or.inr rfl) ha ht.le
  have hg : Integrable (G t) ν := edgeDensity_integrable hv L h T p R (Or.inl rfl) hb' ht.le
  have hl := mesh_upper_limit hf hg hB hbound δ (fun m => D m t) hlim hC
    (fun m => he m B hB hbound)
  refine ⟨hl.1, ?_, hl.2⟩
  intro hlate m
  have hz : ∀ᵐ X ∂ν, |F t X| ≤ 0 ∧ |G t X| ≤ 0 := by
    refine Eventually.of_forall fun X => ?_
    change |edgeDensity e v L h T (-1) q α t X| ≤ 0 ∧
      |edgeDensity e v L h T 1 p β t X| ≤ 0
    rw [edgeDensity_zero_late e v L h T (-1) q α hlate X,
      edgeDensity_zero_late e v L h T 1 p β hlate X, abs_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hh' := he m 0 le_rfl hz (fun _ => 0) (SpatialError.of_bound le_rfl hz _)
  simpa only [mul_zero, zero_mul] using hh'

end ActualDiagonal

section IntegratedLimit

/-- A nonnegative mass dominated by all the mesh interactions vanishes
when the signed diagonal terms have the stated upper control. Only the
integrable synchronized rates enter the dominated convergence argument.
In particular there is no integration of a nonmeasurable diagonal sum. -/
theorem DiagonalControl.zero_of_rate_bounds
    {T : ℝ} {D : ℕ → ℝ → ℝ} (hd : DiagonalControl T D)
    {F : ℝ → ℝ} (hi : Integrable F positiveTime)
    (hp : ∀ᵐ t ∂positiveTime, 0 ≤ F t)
    (hr : ∀ n : ℕ, ∃ r : ℝ → ℝ, Integrable r positiveTime ∧
      0 ≤ (∫ t, r t ∂positiveTime) ∧
        ∀ᵐ t ∂positiveTime, r t ≤ -2 * F t + D n t) :
    ∀ᵐ t ∂positiveTime, F t = 0 := by
  obtain ⟨U, hU, hc⟩ := hd
  let r := fun n : ℕ => (hr n).choose
  have hiR (n : ℕ) : Integrable (r n) positiveTime := (hr n).choose_spec.1
  have hR (n : ℕ) : 0 ≤ ∫ t, r n t ∂positiveTime := (hr n).choose_spec.2.1
  have hall : ∀ᵐ t ∂positiveTime, ∀ n : ℕ, r n t ≤ -2 * F t + D n t :=
    ae_all_iff.mpr fun n => (hr n).choose_spec.2.2
  let P := fun (n : ℕ) (t : ℝ) => max (r n t + 2 * F t) 0
  let W := (Set.Icc (0 : ℝ) T).indicator (fun _ : ℝ => U)
  have hW : Integrable W positiveTime := by
    have hbase : IntegrableOn (fun _ : ℝ => U) (Set.Icc (0 : ℝ) T) volume :=
      continuousOn_const.integrableOn_Icc
    have hwhole : Integrable W volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hbase
    exact hwhole.integrableOn
  have hPi (n : ℕ) : Integrable (P n) positiveTime := by
    have hsum : Integrable (fun t => r n t + 2 * F t) positiveTime :=
      (hiR n).add (hi.const_mul 2)
    refine ((hsum.add hsum.norm).const_mul (1 / 2 : ℝ)).congr
      (Eventually.of_forall fun t => ?_)
    change 1 / 2 * ((r n t + 2 * F t) + ‖r n t + 2 * F t‖) = max (r n t + 2 * F t) 0
    rw [Real.norm_eq_abs]
    rcases le_total (r n t + 2 * F t) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
  have hdom (n : ℕ) : ∀ᵐ t ∂positiveTime, ‖P n t‖ ≤ W t := by
    filter_upwards [ae_positiveTime, hc, hall] with t ht hct hrt
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ P n t from le_max_right _ _)]
    have hle : r n t + 2 * F t ≤ D n t := by linarith only [hrt n]
    by_cases hm : t ∈ Set.Icc (0 : ℝ) T
    · unfold W
      rw [Set.indicator_of_mem hm]
      exact max_le (hle.trans (hct.1 n)) hU
    · have hlate : T ≤ t := le_of_not_gt fun h => hm ⟨ht.le, h.le⟩
      unfold W
      rw [Set.indicator_of_notMem hm]
      exact max_le (hle.trans (hct.2.1 hlate n)) le_rfl
  have hconv : ∀ᵐ t ∂positiveTime, Tendsto (fun n => P n t) atTop (𝓝 (0 : ℝ)) := by
    refine (hc.and hall).mono fun t ht => ?_
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.1.2.2 ε hε] with n hn
    have hlt : r n t + 2 * F t < ε := by linarith only [ht.2 n, hn]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ P n t from le_max_right _ _)]
    exact max_lt hlt hε
  have hlim : Tendsto (fun n => ∫ t, P n t ∂positiveTime) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence W
      (fun n => (hPi n).aestronglyMeasurable) hW hdom hconv
    simpa only [integral_zero] using hh
  have hle : 2 * (∫ t, F t ∂positiveTime) ≤ 0 := by
    apply ge_of_tendsto hlim
    refine Eventually.of_forall fun n => ?_
    have hn : Integrable (fun t => 2 * F t) positiveTime := hi.const_mul _
    have hs : Integrable (fun t => r n t + 2 * F t) positiveTime := (hiR n).add hn
    have hh : (∫ t, r n t + 2 * F t ∂positiveTime) ≤ ∫ t, P n t ∂positiveTime :=
      integral_mono hs (hPi n) (fun t => le_max_left _ _)
    rw [integral_add (hiR n) hn, integral_const_mul] at hh
    linarith only [hh, hR n]
  have he : (∫ t, F t ∂positiveTime) = 0 :=
    le_antisymm (by linarith only [hle]) (integral_nonneg_of_ae hp)
  exact (integral_eq_zero_iff_of_nonneg_ae hp hi).mp he

end IntegratedLimit

end OrderedScalar

end

end FE260



namespace FE260

noncomputable section

open Filter Metric
open scoped Topology ENNReal

namespace OrderedScalar

section CenteredMeshes

/-- A mesh with a prescribed half-length. The central separator and
both outer separators are independent of the refinement index. -/
private theorem centered_widths {R w : ℝ} (hR : 0 < R) (hw : 0 < w) :
    ∃ (δ : ℕ → ℝ) (J : ℕ → ℕ),
      (∀ m, 0 < δ m ∧ δ m ≤ 1 ∧ δ m ≤ w ∧ (J m : ℝ) * δ m = R) ∧
      Tendsto δ atTop (𝓝 0) := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max R (R / w))
  have hjR : R < (j : ℝ) := (le_max_left _ _).trans_lt hj
  have hjw : R / w < (j : ℝ) := (le_max_right _ _).trans_lt hj
  let J := fun m : ℕ => j + m
  let δ := fun m : ℕ => R / (J m : ℝ)
  have hJ (m : ℕ) : (j : ℝ) ≤ (J m : ℝ) := by
    simp only [J, Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hJp (m : ℕ) : 0 < (J m : ℝ) := (hR.trans hjR).trans_le (hJ m)
  have hδ (m : ℕ) : 0 < δ m := div_pos hR (hJp m)
  refine ⟨δ, J, ?_, ?_⟩
  · intro m
    refine ⟨hδ m, ?_, ?_, ?_⟩
    · apply (div_le_iff₀ (hJp m)).mpr
      rw [one_mul]
      exact hjR.le.trans (hJ m)
    · apply (div_le_iff₀ (hJp m)).mpr
      rw [mul_comm]
      exact ((div_lt_iff₀ hw).mp (hjw.trans_le (hJ m))).le
    · unfold δ
      rw [mul_comm, div_mul_cancel₀ _ (hJp m).ne']
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (R / ε)
    filter_upwards [eventually_ge_atTop n] with m hm
    have hnm : (n : ℝ) ≤ (J m : ℝ) := by
      have hl : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      simp only [J, Nat.cast_add]
      exact hl.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ m)]
    apply (div_lt_iff₀ (hJp m)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (hn.trans_le hnm)

/-- The two spatial multipliers leave a positive gap about s. The
right multiplier has an upper support bound U as well. -/
structure CutGap (s w U : ℝ) (χ ψ : ℝ → ℝ) : Prop where
  left : HalfCut (-1) χ
  right : HalfCut 1 ψ
  left_le : ∀ x, χ x ≤ 1
  right_le : ∀ x, ψ x ≤ 1
  left_zero : ∀ x, s - w ≤ x → χ x = 0
  right_zero : ∀ x, x ≤ s + w ∨ U ≤ x → ψ x = 0

private theorem CutGap.step_majorant {s w U δ z : ℝ} {χ ψ : ℝ → ℝ}
    (hc : CutGap s w U χ ψ) (κ : ForwardKernel 1) (hδ : 0 < δ)
    (hw : δ ≤ w) (hz : s ≤ z) (x : ℝ) : χ x ≤ gridStep κ δ (z - δ) x := by
  rcases le_or_gt (s - w) x with h | h
  · rw [hc.left_zero x h]
    exact (gridStep_range κ δ (z - δ) x).1
  · rw [gridStep_left κ hδ (show x ≤ z - δ by linarith only [h, hw, hz])]
    exact hc.left_le x

private theorem CutGap.cells_majorant {s w U δ R : ℝ} {m : ℕ} {χ ψ : ℝ → ℝ}
    (hc : CutGap s w U χ ψ) (κ : ForwardKernel 1) (hδ : 0 < δ)
    (hw : δ ≤ w) (hU : U ≤ s + R) (hm : (m : ℝ) * δ = R) (x : ℝ) :
    ψ x ≤ ∑ j ∈ Finset.range m, gridCell κ δ (s + (j : ℝ) * δ) x := by
  by_cases hz : ψ x = 0
  · rw [hz]
    exact Finset.sum_nonneg fun j _ => (gridCell_range κ hδ _ x).1
  have hlo : s + w < x := lt_of_not_ge fun h => hz (hc.right_zero x (Or.inl h))
  have hhi : x < U := lt_of_not_ge fun h => hz (hc.right_zero x (Or.inr h))
  rw [gridCell_sum, hm, gridStep_left κ hδ (hhi.le.trans hU),
    gridStep_right κ hδ (show s + δ ≤ x by linarith only [hlo, hw]), sub_zero]
  exact hc.right_le x

/-- Smooth spatial multipliers that equal one on the desired parts of
two separated half-lines. No restriction is placed on the location of
those half-lines relative to the origin. -/
private theorem make_cut_gap (κ : ForwardKernel 1) {a b : ℝ} (hab : a < b) (U : ℝ) :
    ∃ (s w : ℝ) (χ ψ : ℝ → ℝ), 0 < w ∧ CutGap s w (U + 1) χ ψ ∧
      (∀ x, x ≤ a → χ x = 1) ∧ (∀ x, b ≤ x → x ≤ U → ψ x = 1) := by
  let s := (a + b) / 2
  let w := (b - a) / 4
  have hw : 0 < w := by unfold w; linarith only [hab]
  let χ := gridStep κ w a
  let g := gridStep κ w (s + w)
  let j := gridStep κ 1 U
  let ψ := fun x => (1 - g x) * j x
  have hg (x : ℝ) : g x ∈ Set.Icc (0 : ℝ) 1 := gridStep_range κ w (s + w) x
  have hj (x : ℝ) : j x ∈ Set.Icc (0 : ℝ) 1 := gridStep_range κ 1 U x
  have hz (x : ℝ) (hx : x ≤ s + w) : ψ x = 0 := by
    have hh : g x = 1 := gridStep_left κ hw hx
    simp only [ψ, hh, sub_self, zero_mul]
  have hψ : HalfCut 1 ψ := by
    have hgs : ContDiff ℝ 1 g := (gridStep_halfCut κ hw (s + w)).smooth
    have hjs : ContDiff ℝ 1 j := (gridStep_halfCut κ zero_lt_one U).smooth
    refine ⟨(contDiff_const.sub hgs).mul hjs,
      fun x => mul_nonneg (sub_nonneg.mpr (hg x).2) (hj x).1, -(s + w), ?_⟩
    intro x hx
    exact hz x (by linarith only [hx])
  refine ⟨s, w, χ, ψ, hw, ⟨gridStep_halfCut κ hw a, hψ, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun x => (gridStep_range κ w a x).2
  · intro x
    exact (mul_le_of_le_one_right (sub_nonneg.mpr (hg x).2) (hj x).2).trans
      (sub_le_self _ (hg x).1)
  · intro x hx
    have he : a + w = s - w := by unfold s w; ring
    exact gridStep_right κ hw (he.le.trans hx)
  · intro x hx
    rcases hx with hl | hu
    · exact hz x hl
    · have he : j x = 0 := gridStep_right κ zero_lt_one hu
      simp only [ψ, he, mul_zero]
  · exact fun x hx => gridStep_left κ hw hx
  · intro x hx hx'
    have he : s + w + w = b := by unfold s w; ring
    have h₁ : g x = 0 := gridStep_right κ hw (he.le.trans hx)
    have h₂ : j x = 1 := gridStep_left κ zero_lt_one hx'
    simp only [ψ, h₁, h₂, sub_zero, mul_one]

private theorem integral_le_finite_sum
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {g : ℕ → X → ℝ} (hf : Integrable f μ)
    (hg : ∀ j, Integrable (g j) μ) (n : ℕ)
    (hle : ∀ x, f x ≤ ∑ j ∈ Finset.range n, g j x) :
    (∫ x, f x ∂μ) ≤ ∑ j ∈ Finset.range n, ∫ x, g j x ∂μ := by
  have aux (m : ℕ) : Integrable (fun x => ∑ j ∈ Finset.range m, g j x) μ ∧
      (∫ x, ∑ j ∈ Finset.range m, g j x ∂μ) =
        ∑ j ∈ Finset.range m, ∫ x, g j x ∂μ := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      refine ⟨ih.1.add (hg m), ?_⟩
      rw [integral_add ih.1 (hg m), ih.2]
  rw [← (aux n).2]
  exact integral_mono hf (aux n).1 hle

end CenteredMeshes

section SeparatedMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {e : OrthonormalBasis (Fin 1) ℝ E} {lo hi K L h T p q σ k : ℝ}
  {s₀ : Law E → ℝ} {b : ℝ → ℝ → E → E} {v : ℝ → Config E → ℝ}
  {α β χ ψ : ℝ → ℝ}

private theorem rampMass_as_cut (e : OrthonormalBasis (Fin 1) ℝ E)
    (v : ℝ → Config E → ℝ) (L h T σ k : ℝ) (α χ : ℝ → ℝ) (t : ℝ) :
    rampMass e v L h T σ k α χ t =
      ∫ X, edgeDensity e v L h T σ k α t X * χ (coord e X) ∂configurationLebesgue 1 e := by
  simp only [rampMass, testedMass, edgeDensity, edgeTest, mul_assoc]

private theorem cut_density_nonneg (e : OrthonormalBasis (Fin 1) ℝ E)
    (v : ℝ → Config E → ℝ) (L h T k : ℝ) (α : ℝ → ℝ)
    (hσ : σ = 1 ∨ σ = -1) (t : ℝ) (X : Config E) :
    0 ≤ edgeDensity e v L h T σ k α t X :=
  mul_nonneg (sideDensity_nonneg hσ k (v t X)) (baseRamp_nonneg e L h T σ α t X)

set_option maxHeartbeats 900000 in
private theorem cut_density_integrable
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hL : 0 ≤ L) (hh : 0 < h) (hT : 0 < T) (hσ : σ = 1 ∨ σ = -1)
    (ha : ContDiff ℝ 1 α) (hχ : HalfCut σ χ) (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun X => edgeDensity e v L h T σ k α t X * χ (coord e X))
      (configurationLebesgue 1 e) := by
  have he := edgeTest_isTest e hL hh hT hσ ha hχ
  have hbal : IsBalanceTest (edgeTest e L h T σ α χ) := ⟨he.1, he.2.2⟩
  have hi := balance_test_mul_integrable hbal ht ((hv.time.side hσ k).integrable t ht)
  refine hi.congr (Eventually.of_forall fun X => ?_)
  exact (mul_assoc (sideDensity σ k (v t X)) (baseRamp e L h T σ α t X)
    (χ (coord e X))).symm

private theorem cut_mass_continuous
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hL : 0 ≤ L) (hh : 0 < h) (hT : 0 < T) (hσ : σ = 1 ∨ σ = -1)
    (ha : ContDiff ℝ 1 α) (hχ : HalfCut σ χ) (k : ℝ) :
    ContinuousOn (rampMass e v L h T σ k α χ) (Set.Ici (0 : ℝ)) := by
  have he := edgeTest_isTest e hL hh hT hσ ha hχ
  have hbal : IsBalanceTest (edgeTest e L h T σ α χ) := ⟨he.1, he.2.2⟩
  exact (hv.time.side hσ k).testedMass_continuous hbal

private theorem cut_mass_late (e : OrthonormalBasis (Fin 1) ℝ E)
    (v : ℝ → Config E → ℝ) (L h T σ k : ℝ) (α χ : ℝ → ℝ)
    {t : ℝ} (ht : T ≤ t) : rampMass e v L h T σ k α χ t = 0 := by
  rw [rampMass_as_cut]
  simp only [edgeDensity_zero_late e v L h T σ k α ht, zero_mul, integral_zero]

/-- A change of the time cutoff leaves the spatial factor unchanged.
This equality also holds when one of the time factors is zero. -/
private theorem cut_mass_swap_horizon (e : OrthonormalBasis (Fin 1) ℝ E)
    (v : ℝ → Config E → ℝ) (L h T U σ k : ℝ) (α χ : ℝ → ℝ) (t : ℝ) :
    rampMass e v L h U σ k α χ t * rampTime L T t =
      rampMass e v L h T σ k α χ t * rampTime L U t := by
  rw [rampMass_as_cut, rampMass_as_cut, ← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have hswap (d a b z w : ℝ) : d * (a * z) * w * b = d * (b * z) * w * a := by
    ring
  unfold edgeDensity baseRamp
  exact hswap (sideDensity σ k (v t X)) (rampTime L U t) (rampTime L T t)
    _ (χ (coord e X))

private theorem cut_mass_shift_zero (e : OrthonormalBasis (Fin 1) ℝ E)
    (v : ℝ → Config E → ℝ) (L h T U σ k : ℝ) (α χ : ℝ → ℝ) {t : ℝ}
    (ht : t < T) (hz : rampMass e v L h T σ k α χ t = 0) :
    rampMass e v L h U σ k α χ t = 0 := by
  have hp : 0 < rampTime L T t :=
    mul_pos (Real.exp_pos _) (oneSidedSquare_cutoff.pos _ (sub_pos.mpr ht))
  have he := cut_mass_swap_horizon e v L h T U σ k α χ t
  rw [hz, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right hp.ne'

/-- Pure finite-sum argument for a centered grid. Keeping the grid abstract
here avoids unfolding the entropy integrals during the index calculation. -/
private theorem PairGrid.centered_bound
    (C : PairGrid) (s R t F G : ℝ) (m : ℕ)
    (hm : (m : ℝ) * C.width = R) (hF : 0 ≤ F)
    (hleft : ∀ x, 0 ≤ C.left x t) (hright : ∀ x, 0 ≤ C.right x t)
    (hmajor : ∀ j : ℕ, F ≤ C.left (s + (j : ℝ) * C.width) t)
    (hcover : G ≤ ∑ j ∈ Finset.range m, C.right (s + (j : ℝ) * C.width) t) :
    F * G ≤ C.interaction (s - R) (m + m) t := by
  have hnode (j : ℕ) : C.node (s - R) (m + j) = s + (j : ℝ) * C.width := by
    rw [PairGrid.node, Nat.cast_add, add_mul, hm, ← add_assoc, sub_add_cancel]
  have hpre : 0 ≤ ∑ j ∈ Finset.range m,
      C.left (C.node (s - R) j) t * C.right (C.node (s - R) j) t :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hleft _) (hright _)
  have hsuffix : F * G ≤ ∑ j ∈ Finset.range m,
      C.left (s + (j : ℝ) * C.width) t * C.right (s + (j : ℝ) * C.width) t := by
    refine (mul_le_mul_of_nonneg_left hcover hF).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hmajor j) (hright _)
  rw [PairGrid.interaction, Finset.sum_range_add]
  simp only [hnode]
  exact hsuffix.trans (le_add_of_nonneg_left hpre)

set_option maxHeartbeats 1100000 in
/-- The right half of a centered mesh controls the product of any two
separated masses. The left steps dominate the first multiplier, and the
right cells telescope to a function dominating the second multiplier. -/
private theorem centered_grid_lower
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hL : 0 ≤ L) (hh : 0 < h) (hT : 0 < T)
    (ha : ContDiff ℝ 1 α) (hb : ContDiff ℝ 1 β) (κ : ForwardKernel 1)
    {s w U δ R : ℝ} {m : ℕ} (hc : CutGap s w U χ ψ)
    (hδ : 0 < δ) (hw : δ ≤ w) (hU : U ≤ s + R) (hm : (m : ℝ) * δ = R)
    (p q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    rampMass e v L h T (-1) q α χ t * rampMass e v L h T 1 p β ψ t ≤
      (entropyGrid e b v L h T p q α β κ δ).interaction (s - R) (m + m) t := by
  let C := entropyGrid e b v L h T p q α β κ δ
  let z := fun j : ℕ => s + (j : ℝ) * δ
  let F := rampMass e v L h T (-1) q α χ t
  let G := rampMass e v L h T 1 p β ψ t
  let g := edgeDensity e v L h T 1 p β t
  have hl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hu : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hF : 0 ≤ F := rampMass_nonneg e v L h T q α hl hc.left t
  have hright (x : ℝ) : 0 ≤ C.right x t :=
    rampMass_nonneg e v L h T p β hu (gridCell_halfCut κ hδ x hu) t
  have hleft (x : ℝ) : 0 ≤ C.left x t :=
    rampMass_nonneg e v L h T q α hl (gridStep_halfCut κ hδ (x - δ)) t
  have hmajor (j : ℕ) : F ≤ C.left (z j) t := by
    change rampMass e v L h T (-1) q α χ t ≤
      rampMass e v L h T (-1) q α (gridStep κ δ (z j - δ)) t
    rw [rampMass_as_cut, rampMass_as_cut]
    refine integral_mono (cut_density_integrable hv hL hh hT hl ha hc.left q ht)
      (cut_density_integrable hv hL hh hT hl ha (gridStep_halfCut κ hδ (z j - δ)) q ht) ?_
    intro X
    have hz : s ≤ z j := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le)
    exact mul_le_mul_of_nonneg_left (hc.step_majorant κ hδ hw hz (coord e X))
      (cut_density_nonneg e v L h T q α hl t X)
  have hcover : G ≤ ∑ j ∈ Finset.range m, C.right (z j) t := by
    change rampMass e v L h T 1 p β ψ t ≤
      ∑ j ∈ Finset.range m, rampMass e v L h T 1 p β (gridCell κ δ (z j)) t
    simp only [rampMass_as_cut]
    refine integral_le_finite_sum
      (g := fun j X => g X * gridCell κ δ (z j) (coord e X))
      (cut_density_integrable hv hL hh hT hu hb hc.right p ht)
      (fun j => cut_density_integrable hv hL hh hT hu hb (gridCell_halfCut κ hδ (z j) hu) p ht)
      m ?_
    intro X
    change g X * ψ (coord e X) ≤ ∑ j ∈ Finset.range m, g X * gridCell κ δ (z j) (coord e X)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hc.cells_majorant κ hδ hw hU hm (coord e X))
      (cut_density_nonneg e v L h T p β hu t X)
  exact PairGrid.centered_bound C s R t F G m hm hF hleft hright hmajor hcover

/-- A left-hand almost-everywhere equality identifies the value of a
continuous function at a strictly positive terminal time. -/
private theorem zero_at_left_trace {F : ℝ → ℝ} (hT : 0 < T)
    (hc : ContinuousOn F (Set.Ici (0 : ℝ)))
    (hz : ∀ᵐ t ∂positiveTime, t < T → F t = 0) : F T = 0 := by
  have hlim : Tendsto F (𝓝[Set.Ici (0 : ℝ)] T) (𝓝 (F T)) := hc T hT.le
  exact (positiveTime_left_limit_of_ae_const hT hlim hz).symm

variable {A B : ℝ → Config E} {Z W : Config E} {D : ℝ}

set_option maxHeartbeats 600000 in
/-- Choose all meshes in a single strip, with the prescribed separator
at the center and both endpoints beyond the boundary-current threshold. -/
private theorem centered_separators (s U : ℝ) {M w : ℝ} (hM : 0 < M) (hw : 0 < w) :
    ∃ (R : ℝ) (δ : ℕ → ℝ) (J : ℕ → ℕ),
      0 < R ∧ U ≤ s + R ∧ s - R ≤ -M ∧ M ≤ s + R ∧
      (∀ m, 0 < δ m ∧ δ m ≤ 1 ∧ δ m ≤ w ∧ (J m : ℝ) * δ m = R) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ m, s - R + ((J m + J m : ℕ) : ℝ) * δ m = s + R) ∧
      ∀ m, ∀ j ∈ Finset.range (J m + J m),
        |s - R + (j : ℝ) * δ m| ≤ R + |s| := by
  let R := M + |s| + |U| + 1
  have hR : 0 < R := by unfold R; linarith only [hM, abs_nonneg s, abs_nonneg U]
  have hU : U ≤ s + R := by
    unfold R
    linarith only [hM, neg_le_abs s, le_abs_self U]
  have hleft : s - R ≤ -M := by
    unfold R
    linarith only [le_abs_self s, abs_nonneg U]
  have hright : M ≤ s + R := by
    unfold R
    linarith only [neg_le_abs s, abs_nonneg U]
  obtain ⟨δ, J, hwidth, hlim⟩ := centered_widths hR hw
  have hend (m : ℕ) : s - R + ((J m + J m : ℕ) : ℝ) * δ m = s + R := by
    rw [Nat.cast_add, add_mul, (hwidth m).2.2.2, ← add_assoc, sub_add_cancel]
  refine ⟨R, δ, J, hR, hU, hleft, hright, hwidth, hlim, hend, ?_⟩
  intro m j hj
  have hjn : (j : ℝ) ≤ ((J m + J m : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Finset.mem_range.mp hj).le
  have hhigh := mul_le_mul_of_nonneg_right hjn (hwidth m).1.le
  have hlow := mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) (hwidth m).1.le
  rw [abs_le]
  exact ⟨by linarith only [hlow, neg_le_abs s],
    by linarith only [hhigh, hend m, le_abs_self s]⟩

set_option maxHeartbeats 1600000 in
/-- The finite grid, its signed diagonal estimate and the integrated
limit give a zero product for every pair of separated cutoffs. Changing
the time cutoff after this limit gives a nondegenerate test at T. -/
theorem separated_mass_at_terminal
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi) (hh : 0 < h) (hT : 0 < T)
    (ha : IsFrozenTrajectory b T Z q A) (hb' : IsFrozenTrajectory b T Z p B)
    (hA : dist (A 0) W + h ≤ D) (hB : dist (B 0) W + h ≤ D)
    (hdata : (∀ X ∈ ball W D, q ≤ s₀ (Law.empirical X)) ∨
      (∀ X ∈ ball W D, s₀ (Law.empirical X) ≤ p)) :
    ∃ α β : ℝ → ℝ, Follows e b T q A α ∧ Follows e b T p B β ∧
      ∀ s w U : ℝ, 0 < w → ∀ χ ψ : ℝ → ℝ, CutGap s w U χ ψ →
        rampMass e v L h (T + 1) (-1) q α χ T *
          rampMass e v L h (T + 1) 1 p β ψ T = 0 := by
  obtain ⟨α, β, hα, hβ, M, hM, hgrid⟩ := finite_grid_interaction hv hI hb hp hq hh hT
    ha hb' hA hB hdata
  obtain ⟨κ⟩ := forwardKernel_nonempty (h := 1) zero_lt_one
  refine ⟨α, β, hα, hβ, ?_⟩
  intro s w U hw χ ψ hc
  obtain ⟨R, δ, J, hR, hU, hleft, hright, hwidth, hlim, hend, hcenters⟩ :=
    centered_separators s U hM hw
  let n := fun m => J m + J m
  let a := fun _ : ℕ => s - R
  let C := fun m => entropyGrid e b v L h T p q α β κ (δ m)
  let H := fun m t => (C m).diagonalSum (a m) (n m) t
  have hdiag : DiagonalControl T H :=
    entropyGrid_diagonal_control hv hI hb hp hq hh hT hα.smooth hβ.smooth
      (add_nonneg hR.le (abs_nonneg s)) κ δ a n (fun m => (hwidth m).1)
      (fun m => (hwidth m).2.1) hlim hcenters
  let F := fun u t => rampMass e v L h u (-1) q α χ t * rampMass e v L h u 1 p β ψ t
  have hl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hu : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hcont (u : ℝ) (hup : 0 < u) : ContinuousOn (F u) (Set.Ici (0 : ℝ)) :=
    (cut_mass_continuous hv hb.control.lip_nonneg hh hup hl hα.smooth hc.left q).mul
      (cut_mass_continuous hv hb.control.lip_nonneg hh hup hu hβ.smooth hc.right p)
  have hlate (t : ℝ) (ht : T ≤ t) : F T t = 0 := by
    unfold F
    rw [cut_mass_late e v L h T (-1) q α χ ht, zero_mul]
  have hfi : Integrable (F T) positiveTime :=
    (halfline_compact_mass (hcont T hT) hT hlate).2
  have hfp : ∀ᵐ t ∂positiveTime, 0 ≤ F T t := Eventually.of_forall fun t =>
    mul_nonneg (rampMass_nonneg e v L h T q α hl hc.left t)
      (rampMass_nonneg e v L h T p β hu hc.right t)
  have hz : ∀ᵐ t ∂positiveTime, F T t = 0 := by
    refine hdiag.zero_of_rate_bounds hfi hfp ?_
    intro m
    have hm : M ≤ a m + (n m : ℝ) * δ m := hright.trans (hend m).symm.le
    obtain ⟨r, hi, hr, hbound⟩ := hgrid κ (δ m) (hwidth m).1 (a m) (n m) hleft hm
    refine ⟨r, hi, hr, ?_⟩
    filter_upwards [hbound, ae_positiveTime] with t ht ht0
    have hdom : F T t ≤ (C m).interaction (a m) (n m) t :=
      centered_grid_lower hv hb.control.lip_nonneg hh hT hα.smooth hβ.smooth κ hc
        (hwidth m).1 (hwidth m).2.2.1 hU (hwidth m).2.2.2 p q ht0.le
    exact ht.trans (add_le_add (mul_le_mul_of_nonpos_left hdom (by norm_num : (-2 : ℝ) ≤ 0)) le_rfl)
  change F (T + 1) T = 0
  refine zero_at_left_trace hT (hcont (T + 1) (add_pos hT zero_lt_one)) ?_
  refine hz.mono fun t ht hlt => ?_
  change rampMass e v L h T (-1) q α χ t * rampMass e v L h T 1 p β ψ t = 0 at ht
  unfold F
  rcases mul_eq_zero.mp ht with hzero | hzero
  · exact mul_eq_zero.mpr (Or.inl (cut_mass_shift_zero e v L h T (T + 1) (-1) q α χ hlt hzero))
  · exact mul_eq_zero.mpr (Or.inr (cut_mass_shift_zero e v L h T (T + 1) 1 p β ψ hlt hzero))

end SeparatedMass

section CountableSeparation

/-- At almost every point all true almost-everywhere assertions from
a fixed countable family hold simultaneously. -/
private theorem ae_respects_countable {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) (P : ι → X → Prop) :
    ∀ᵐ x ∂μ, ∀ i, (∀ᵐ y ∂μ, P i y) → P i x := by
  apply ae_all_iff.mpr
  intro i
  by_cases h : ∀ᵐ y ∂μ, P i y
  · exact h.mono fun x hx _ => hx
  · exact Eventually.of_forall fun _ hh => (h hh).elim

/-- A set cannot carry positive mass if it admits no separated ordered
pair and every fiber of its scalar coordinate is null. The null set is
formed using only rational separators and integer outer bounds. -/
private theorem null_of_separated_alternatives
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (c : X → ℝ) (P : X → Prop)
    (hf : ∀ x, ∀ᵐ y ∂μ, c y ≠ c x)
    (hs : ∀ a b U : ℝ, a < b →
      (∀ᵐ x ∂μ, P x → a < c x) ∨ (∀ᵐ x ∂μ, P x → b ≤ c x → U < c x)) :
    ∀ᵐ x ∂μ, ¬ P x := by
  let L := fun (a : ℚ) (x : X) => P x → (a : ℝ) < c x
  let H := fun (i : ℚ × ℕ) (x : X) => P x → (i.1 : ℝ) ≤ c x → (i.2 : ℝ) < c x
  let Good := fun x => (∀ a, (∀ᵐ y ∂μ, L a y) → L a x) ∧
    (∀ i, (∀ᵐ y ∂μ, H i y) → H i x)
  have hg : ∀ᵐ x ∂μ, Good x :=
    (ae_respects_countable μ L).and (ae_respects_countable μ H)
  have horder (x y : X) (hx : Good x) (hy : Good y) (hpx : P x) (hpy : P y) :
      ¬ c x < c y := by
    intro hxy
    obtain ⟨a, hxa, hay⟩ := exists_rat_btwn hxy
    obtain ⟨b, hab, hby⟩ := exists_rat_btwn hay
    obtain ⟨n, hn⟩ := exists_nat_gt (c y)
    rcases hs a b n hab with h | h
    · exact (not_lt_of_ge hxa.le) (hx.1 a h hpx)
    · exact (not_lt_of_ge hn.le) (hy.2 (b, n) h hpy hby.le)
  by_contra hn
  apply hn
  refine hg.mono fun x hx hpx => hn ?_
  refine (hg.and (hf x)).mono fun y hy hpy => ?_
  exact hy.2 (le_antisymm (le_of_not_gt (horder x y hx hy.1 hpx hpy))
    (le_of_not_gt (horder y x hy.1 hx hpy hpx)))

/-- The empirical graph at a typical point meets every open scalar
rectangle containing that point on a set of positive measure. The
formulation uses only the impossibility of almost-everywhere avoidance. -/
private theorem ae_graph_rectangles {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ) :
    ∀ᵐ x ∂μ, ∀ a b p q : ℝ, f x ∈ Set.Ioo a b → g x ∈ Set.Ioo p q →
      (∀ᵐ y ∂μ, f y ∈ Set.Ioo a b → g y ∉ Set.Ioo p q) → False := by
  let H := fun (i : ℚ × ℚ × ℚ × ℚ) (y : X) =>
    f y ∈ Set.Ioo (i.1 : ℝ) (i.2.1 : ℝ) → g y ∉ Set.Ioo (i.2.2.1 : ℝ) (i.2.2.2 : ℝ)
  refine (ae_respects_countable μ H).mono fun x hx a b p q hf hg havoid => ?_
  obtain ⟨a', ha, ha'⟩ := exists_rat_btwn hf.1
  obtain ⟨b', hb', hb⟩ := exists_rat_btwn hf.2
  obtain ⟨p', hp, hp'⟩ := exists_rat_btwn hg.1
  obtain ⟨q', hq', hq⟩ := exists_rat_btwn hg.2
  have hh : ∀ᵐ y ∂μ, H (a', b', p', q') y := by
    refine havoid.mono fun y hy hfy hgy => ?_
    exact hy ⟨ha.trans hfy.1, hfy.2.trans hb⟩ ⟨hp.trans hgy.1, hgy.2.trans hq⟩
  exact hx (a', b', p', q') hh ⟨ha', hb'⟩ ⟨hp', hq'⟩

end CountableSeparation

section ScalarExclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {e : OrthonormalBasis (Fin 1) ℝ E} {lo hi K L h T p q σ k : ℝ}
  {s₀ : Law E → ℝ} {b : ℝ → ℝ → E → E} {v : ℝ → Config E → ℝ}
  {α β χ : ℝ → ℝ} {A B : ℝ → Config E} {Z W : Config E} {D : ℝ}

private theorem ae_other_scalar_coord (e : OrthonormalBasis (Fin 1) ℝ E) (X : Config E) :
    ∀ᵐ Y ∂configurationLebesgue 1 e, coord e Y ≠ coord e X := by
  have h := scalar_interval_volume e (coord e X) (coord e X)
  rw [sub_self, ENNReal.ofReal_zero] at h
  apply ae_iff.mpr
  refine measure_mono_null ?_ h
  intro Y hy
  have he : coord e Y = coord e X := Classical.byContradiction hy
  exact ⟨he.ge, he.le⟩

private theorem zero_mass_forces_cut_zero
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hL : 0 ≤ L) (hh : 0 < h) (hT : 0 < T) (hσ : σ = 1 ∨ σ = -1)
    (ha : ContDiff ℝ 1 α) (hχ : HalfCut σ χ) {t : ℝ} (ht : 0 ≤ t)
    (hz : rampMass e v L h T σ k α χ t = 0) :
    ∀ᵐ X ∂configurationLebesgue 1 e,
      0 < edgeDensity e v L h T σ k α t X → χ (coord e X) = 0 := by
  have hi := cut_density_integrable hv hL hh hT hσ ha hχ k ht
  have hn : ∀ᵐ X ∂configurationLebesgue 1 e,
      0 ≤ edgeDensity e v L h T σ k α t X * χ (coord e X) :=
    Eventually.of_forall fun X => mul_nonneg (cut_density_nonneg e v L h T k α hσ t X)
      (hχ.nonneg (coord e X))
  rw [rampMass_as_cut] at hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  exact he.mono fun X hx hp => (mul_eq_zero.mp hx).resolve_left hp.ne'

set_option maxHeartbeats 1200000 in
/-- The two ramp-weighted densities cannot both be positive at a
positive-measure set of points in the terminal slice. -/
private theorem no_terminal_overlap
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hL : 0 ≤ L) (hh : 0 < h) (hT : 0 < T)
    (ha : ContDiff ℝ 1 α) (hb : ContDiff ℝ 1 β)
    (hsep : ∀ s w U : ℝ, 0 < w → ∀ χ ψ : ℝ → ℝ, CutGap s w U χ ψ →
      rampMass e v L h (T + 1) (-1) q α χ T * rampMass e v L h (T + 1) 1 p β ψ T = 0) :
    ∀ᵐ X ∂configurationLebesgue 1 e,
      ¬ (0 < edgeDensity e v L h (T + 1) (-1) q α T X ∧
        0 < edgeDensity e v L h (T + 1) 1 p β T X) := by
  let P := fun X => 0 < edgeDensity e v L h (T + 1) (-1) q α T X ∧
    0 < edgeDensity e v L h (T + 1) 1 p β T X
  obtain ⟨κ⟩ := forwardKernel_nonempty (h := 1) zero_lt_one
  have hT' := add_pos hT zero_lt_one
  refine null_of_separated_alternatives (configurationLebesgue 1 e) (coord e) P
    (ae_other_scalar_coord e) ?_
  intro a b U hab
  obtain ⟨s, w, χ, ψ, hw, hc, hχ, hψ⟩ := make_cut_gap κ hab U
  rcases mul_eq_zero.mp (hsep s w (U + 1) hw χ ψ hc) with hzero | hzero
  · left
    have hz := zero_mass_forces_cut_zero hv hL hh hT' (Or.inr rfl) ha hc.left hT.le hzero
    refine hz.mono fun X hx hp => lt_of_not_ge fun h => ?_
    have he := hx hp.1
    rw [hχ _ h] at he
    exact one_ne_zero he
  · right
    have hz := zero_mass_forces_cut_zero hv hL hh hT' (Or.inl rfl) hb hc.right hT.le hzero
    refine hz.mono fun X hx hp hl => lt_of_not_ge fun h => ?_
    have he := hx hp.2
    rw [hψ _ hl h] at he
    exact one_ne_zero he

/-- Adding the signed affine entropy to the absolute-value entropy gives
twice the corresponding one-sided part. -/
private theorem scalar_side_parts (k z : ℝ) :
    sideDensity (-1) k z = 2 * max (k - z) 0 ∧
      sideDensity 1 k z = 2 * max (z - k) 0 := by
  rcases le_total z k with h | h
  · have h₁ : z - k ≤ 0 := sub_nonpos.mpr h
    have h₂ : 0 ≤ k - z := sub_nonneg.mpr h
    constructor <;>
      simp [sideDensity, abs_of_nonpos h₁, abs_of_nonneg h₂, max_eq_left h₂,
        max_eq_right h₁, neg_sub] <;> ring
  · have h₁ : k - z ≤ 0 := sub_nonpos.mpr h
    have h₂ : 0 ≤ z - k := sub_nonneg.mpr h
    constructor <;>
      simp [sideDensity, abs_of_nonpos h₁, abs_of_nonneg h₂, max_eq_left h₂,
        max_eq_right h₁, neg_sub] <;> ring

private theorem terminal_ramps_positive
    (e : OrthonormalBasis (Fin 1) ℝ E) (v : ℝ → Config E → ℝ)
    (L h T p q : ℝ) (Z X : Config E) (α β : ℝ → ℝ)
    (ha : α T = coord e Z) (hb : β T = coord e Z)
    (hx : |coord e X - coord e Z| < h / Real.exp (L * T))
    (hv : v T X ∈ Set.Ioo p q) :
    0 < edgeDensity e v L h (T + 1) (-1) q α T X ∧
      0 < edgeDensity e v L h (T + 1) 1 p β T X := by
  have he := Real.exp_pos (L * T)
  have hsmall := (lt_div_iff₀ he).mp hx
  have hleft : 0 < h + Real.exp (L * T) * ((-1) * (α T - coord e X)) := by
    rw [ha]
    linarith only [hsmall, mul_le_mul_of_nonneg_right
      (neg_le_abs (coord e X - coord e Z)) he.le]
  have hright : 0 < h + Real.exp (L * T) * (1 * (β T - coord e X)) := by
    rw [hb]
    linarith only [hsmall, mul_le_mul_of_nonneg_right
      (le_abs_self (coord e X - coord e Z)) he.le]
  have htime : 0 < rampTime L (T + 1) T := by
    apply mul_pos (Real.exp_pos _)
    apply oneSidedSquare_cutoff.pos
    rw [add_sub_cancel_left]
    exact zero_lt_one
  have hq : 0 < sideDensity (-1) q (v T X) := by
    rw [(scalar_side_parts q (v T X)).1]
    exact mul_pos zero_lt_two ((sub_pos.mpr hv.2).trans_le (le_max_left _ _))
  have hp : 0 < sideDensity 1 p (v T X) := by
    rw [(scalar_side_parts p (v T X)).2]
    exact mul_pos zero_lt_two ((sub_pos.mpr hv.1).trans_le (le_max_left _ _))
  exact ⟨mul_pos hq (mul_pos htime (oneSidedSquare_cutoff.pos _ hleft)),
    mul_pos hp (mul_pos htime (oneSidedSquare_cutoff.pos _ hright))⟩

set_option maxHeartbeats 1300000 in
/-- A local exclusion principle for the one-dimensional balance law.
An initial neighborhood containing the two characteristic feet and
lying entirely on one side of the two levels prevents intermediate
terminal values throughout a smaller spatial neighborhood. -/
theorem exclude_intermediate_on_slice
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hp : p ∈ Set.Ioo lo hi) (hq : q ∈ Set.Ioo lo hi) (hh : 0 < h) (hT : 0 < T)
    (ha : IsFrozenTrajectory b T Z q A) (hb' : IsFrozenTrajectory b T Z p B)
    (hA : dist (A 0) W + h ≤ D) (hB : dist (B 0) W + h ≤ D)
    (hdata : (∀ X ∈ ball W D, q ≤ s₀ (Law.empirical X)) ∨
      (∀ X ∈ ball W D, s₀ (Law.empirical X) ≤ p)) :
    ∀ᵐ X ∂configurationLebesgue 1 e,
      |coord e X - coord e Z| < h / Real.exp (L * T) → v T X ∉ Set.Ioo p q := by
  obtain ⟨α, β, hα, hβ, hsep⟩ := separated_mass_at_terminal hv hI hb hp hq hh hT
    ha hb' hA hB hdata
  have hTmem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have haT : α T = coord e Z := by rw [hα.agree T hTmem, ha.1]
  have hbT : β T = coord e Z := by rw [hβ.agree T hTmem, hb'.1]
  have hno := no_terminal_overlap hv hb.control.lip_nonneg hh hT hα.smooth hβ.smooth hsep
  refine hno.mono fun X hx hnear hvalue => ?_
  exact hx (terminal_ramps_positive e v L h T p q Z X α β haT hbT hnear hvalue)

end ScalarExclusion

section ScalarFeasibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {e : OrthonormalBasis (Fin 1) ℝ E} {lo hi K L R T k σ : ℝ}
  {s₀ : Law E → ℝ} {G : Law E → E → ℝ} {b : ℝ → ℝ → E → E}
  {v : ℝ → Config E → ℝ}

/-- One-sided entropy and the radial tests propagate each scalar bound
from the initial condition to every fixed positive time. -/
private theorem scalar_side_zero_on_slice
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hk : k ∈ Set.Ioo lo hi) (hσ : σ = 1 ∨ σ = -1)
    (hdata : ∀ X : Config E, sideDensity σ k (s₀ (Law.empirical X)) = 0)
    (hT : 0 < T) :
    ∀ᵐ X ∂configurationLebesgue 1 e, sideDensity σ k (v T X) = 0 := by
  have hd := hv.side_bound_slice hI hb hk hσ
    (Eventually.of_forall fun X => (sideDensity_zero_iff hσ k _).mp (hdata X)) T hT.le
  exact hd.mono fun X hx => (sideDensity_zero_iff hσ k _).mpr hx

set_option maxHeartbeats 1000000 in
private theorem scalar_compact_data_range
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R) (hI : (0 : ℝ) ∈ Set.Ioo lo hi) :
    ∃ a b : ℝ, a ∈ Set.Ioo lo hi ∧ b ∈ Set.Ioo lo hi ∧
      ∀ X : Config E, s₀ (Law.empirical X) ∈ Set.Icc a b := by
  obtain ⟨a, c, ha, hc, _, hd⟩ := hs.empirical_interval hI 1
  exact ⟨a, c, ha, hc, hd⟩

/-- Feasibility is asserted on every positive slice, although the range
field of the entropy solution is given only almost everywhere in time. -/
theorem scalar_feasible_every_slice
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hT : 0 < T) : ∀ᵐ X ∂configurationLebesgue 1 e, v T X ∈ Set.Ioo lo hi := by
  exact hv.feasible_slice hI hs hb T hT.le

end ScalarFeasibility

section ScalarSelection

/-- A strict discrepancy at a trial persists when the trial is varied
slightly and the initial configuration is varied in a small ball. -/
private theorem levels_near_discrepancy
    {X : Type*} [MetricSpace X] {f : X → ℝ} {F : ℝ → X} {lo hi r : ℝ}
    (hf : Continuous f) (hF : ContinuousOn F (Set.Ioo lo hi))
    (hr : r ∈ Set.Ioo lo hi) (hne : r ≠ f (F r)) :
    ∃ p q h D : ℝ, p ∈ Set.Ioo lo hi ∧ q ∈ Set.Ioo lo hi ∧ r ∈ Set.Ioo p q ∧
      0 < h ∧ dist (F q) (F r) + h ≤ D ∧ dist (F p) (F r) + h ≤ D ∧
      ((∀ y ∈ ball (F r) D, q ≤ f y) ∨ (∀ y ∈ ball (F r) D, f y ≤ p)) := by
  obtain ⟨p, q, D, h, hp, hq, hpr, hrq, hh, hA, hB, hdis⟩ :=
    two_nearby_levels hf hr hF hne
  exact ⟨p, q, h, D, hp, hq, ⟨hpr, hrq⟩, hh, hA, hB, hdis⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {e : OrthonormalBasis (Fin 1) ℝ E} {lo hi K L R : ℝ}
  {s₀ : Law E → ℝ} {G : Law E → E → ℝ} {b : ℝ → ℝ → E → E}
  {v : ℝ → Config E → ℝ}

set_option maxHeartbeats 1800000 in
/-- In one scalar coordinate a genuine entropy solution selects the
frozen Nash fixed point on every positive time slice. The proof uses
continuity of the empirical lift and its compact support. No norm bound
on the intrinsic derivative is needed for this scalar conclusion. -/
theorem scalar_nash_without_gradient_bound
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hv : KruzhkovSolution (configurationLebesgue 1 e) (Set.Ioo lo hi) e s₀ b v) :
    ∀ T : ℝ, 0 < T → ∀ᵐ Z ∂configurationLebesgue 1 e,
      v T Z ∈ Set.Ioo lo hi ∧
      (∃ Y : ℝ → Config E, IsFrozenTrajectory b T Z (v T Z) Y) ∧
      ∀ Y : ℝ → Config E, IsFrozenTrajectory b T Z (v T Z) Y →
        v T Z = s₀ (Law.empirical (Y 0)) := by
  intro T hT
  have hfeas := scalar_feasible_every_slice hs hv hI hb hT
  have hgraph := ae_graph_rectangles (configurationLebesgue 1 e) (coord e) (v T)
  filter_upwards [hfeas, hgraph] with Z hr htyp
  let F := hb.frozenFamily hT.le Z
  let f := fun X : Config E => s₀ (Law.empirical X)
  let Q := fun a => F.path a 0
  have hf : Continuous f := (hs.empirical 1).1.continuous
  have hQ : ContinuousOn Q (Set.Ioo lo hi) := F.initial_continuousOn hb hT.le
  have hpath : IsFrozenTrajectory b T Z (v T Z) (F.path (v T Z)) := F.trajectory hr
  have heq : v T Z = f (Q (v T Z)) := by
    by_contra hn
    obtain ⟨p, q, h, D, hp, hq, hpq, hh, hA, hB, hdata⟩ :=
      levels_near_discrepancy hf hQ hr hn
    have hex := exclude_intermediate_on_slice hv hI hb hp hq hh hT
      (F.trajectory hq) (F.trajectory hp) hA hB hdata
    let ε := h / Real.exp (L * T)
    have hε : 0 < ε := div_pos hh (Real.exp_pos _)
    have hZ : coord e Z ∈ Set.Ioo (coord e Z - ε) (coord e Z + ε) :=
      ⟨by linarith only [hε], by linarith only [hε]⟩
    refine htyp (coord e Z - ε) (coord e Z + ε) p q hZ hpq ?_
    refine hex.mono fun X hx hX => hx ?_
    change |coord e X - coord e Z| < ε
    rw [abs_lt]
    exact ⟨by linarith only [hX.1], by linarith only [hX.2]⟩
  refine ⟨hr, ⟨F.path (v T Z), hpath⟩, ?_⟩
  intro Y hY
  have hsame := hY.unique_on hpath hb.control hr
  have hzero : Y 0 = F.path (v T Z) 0 :=
    hsame (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) T from ⟨le_rfl, hT.le⟩)
  rw [hzero]
  exact heq

end ScalarSelection

end OrderedScalar

end

end FE260




namespace FE260

noncomputable section

open Filter Metric
open scoped Topology ENNReal Classical

namespace FluxScheme

section Split

variable {X ι : Type*} [NormedAddCommGroup X] [Fintype ι]
  {I J : Set ℝ} {P : ι → X → ℝ → ℝ} {C : ℝ}

/-- Monotone pieces of a scalar state, evaluated at the receiving
position. The last estimate controls changes of their level differences. -/
structure IsSplit (I : Set ℝ) (P : ι → X → ℝ → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  origin : ∀ i x, P i x 0 = 0
  mass : ∀ x, ∀ a ∈ I, (∑ i, P i x a) = a
  ordered : ∀ i x, MonotoneOn (P i x) I
  mixed : ∀ i x y, ∀ a ∈ I, ∀ k ∈ I,
    |(P i x a - P i x k) - (P i y a - P i y k)| ≤ C * ‖x - y‖ * |a - k|

def advance (P : ι → X → ℝ → ℝ) (d : ι → X) (u : X → ℝ) (x : X) : ℝ :=
  ∑ i, P i x (u (x + d i))

theorem IsSplit.restrict (hP : IsSplit I P C) (h : J ⊆ I) : IsSplit J P C :=
  ⟨hP.nonneg, hP.origin, fun x a ha => hP.mass x a (h ha),
    fun i x _ ha _ hb hab => hP.ordered i x (h ha) (h hb) hab,
    fun i x y a ha k hk => hP.mixed i x y a (h ha) k (h hk)⟩

theorem IsSplit.abs_piece (hP : IsSplit I P C) (i : ι) (x : X)
    {a k : ℝ} (ha : a ∈ I) (hk : k ∈ I) :
    |P i x a - P i x k| = entropySign a k * (P i x a - P i x k) := by
  rcases lt_trichotomy k a with h | h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hP.ordered i x hk ha h.le))]
    simp only [entropySign, if_pos h, one_mul]
  · subst k
    simp
  · rw [abs_of_nonpos (sub_nonpos.mpr (hP.ordered i x ha hk h.le))]
    simp only [entropySign, if_neg (not_lt_of_ge h.le), if_pos h, neg_one_mul]

theorem IsSplit.abs_mass (hP : IsSplit I P C) (x : X)
    {a k : ℝ} (ha : a ∈ I) (hk : k ∈ I) :
    (∑ i, |P i x a - P i x k|) = |a - k| := by
  rw [Finset.sum_congr rfl (fun i _ => hP.abs_piece i x ha hk),
    ← Finset.mul_sum, Finset.sum_sub_distrib, hP.mass x a ha, hP.mass x k hk]
  rcases lt_trichotomy k a with h | h | h
  · simp only [entropySign, if_pos h, one_mul, abs_of_pos (sub_pos.mpr h)]
  · subst k
    simp
  · simp only [entropySign, if_neg (not_lt_of_ge h.le), if_pos h, neg_one_mul,
      abs_of_neg (sub_neg.mpr h)]

theorem IsSplit.piece_le (hP : IsSplit I P C) (i : ι) (x : X)
    {a k : ℝ} (ha : a ∈ I) (hk : k ∈ I) :
    |P i x a - P i x k| ≤ |a - k| := by
  rw [← hP.abs_mass x ha hk]
  exact Finset.single_le_sum (f := fun j => |P j x a - P j x k|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)

theorem IsSplit.continuous_piece (hP : IsSplit I P C) (h0 : (0 : ℝ) ∈ I)
    (i : ι) {u : X → ℝ} (hc : Continuous u) (hu : ∀ x, u x ∈ I) :
    Continuous (fun x => P i x (u x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let f := fun y => |u y - u x| + C * ‖y - x‖ * |u x|
  have hf : Continuous f := by unfold f; fun_prop
  have he : f x = 0 := by simp [f]
  change Tendsto (fun y => P i y (u y)) (𝓝 x) (𝓝 (P i x (u x)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(hf.tendsto x).eventually
    (Iio_mem_nhds (show f x < ε by rw [he]; exact hε))] with y hy
  have hm := hP.mixed i y x (u x) (hu x) 0 h0
  simp only [hP.origin, sub_zero] at hm
  refine lt_of_le_of_lt (dist_triangle _ (P i y (u x)) _) ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact (add_le_add (hP.piece_le i y (hu y) (hu x)) hm).trans_lt hy

/-- The entropy inequality is pointwise at a single update and applies
also to levels outside the range of the current slice, as long as they
are in the velocity's state interval. -/
theorem IsSplit.entropy (hP : IsSplit I P C) (d : ι → X)
    {u : X → ℝ} (hu : ∀ x, u x ∈ I) {k : ℝ} (hk : k ∈ I) (x : X) :
    |advance P d u x - k| ≤ ∑ i, |P i x (u (x + d i)) - P i x k| := by
  have he : advance P d u x - k = ∑ i, (P i x (u (x + d i)) - P i x k) := by
    unfold advance
    rw [Finset.sum_sub_distrib, hP.mass x k hk]
  rw [he]
  exact Finset.abs_sum_le_sum_abs _ _

theorem IsSplit.interval (hP : IsSplit I P C) (d : ι → X) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) {u : X → ℝ}
    (hu : ∀ x, u x ∈ I) (hr : ∀ x, u x ∈ Set.Icc a b) (x : X) :
    advance P d u x ∈ Set.Icc a b := by
  constructor
  · refine (hP.mass x a ha).symm.le.trans ?_
    exact Finset.sum_le_sum fun i _ => hP.ordered i x ha (hu (x + d i)) (hr (x + d i)).1
  · refine le_trans ?_ (hP.mass x b hb).le
    exact Finset.sum_le_sum fun i _ => hP.ordered i x (hu (x + d i)) hb (hr (x + d i)).2

end Split

section LaxFriedrichs

variable {X ι : Type*} [NormedAddCommGroup X] [Fintype ι]
  {I : Set ℝ} {K L : ℝ}

def scale (ι : Type*) [Fintype ι] (K : ℝ) : ℝ :=
  2 * (Fintype.card ι : ℝ) * (K + 1)

theorem scale_pos (ι : Type*) [Fintype ι] [Nonempty ι] (hK : 0 ≤ K) :
    0 < scale ι K :=
  mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr Fintype.card_pos))
    (add_pos_of_nonneg_of_pos hK zero_lt_one)

def polarity (o : Bool) : ℝ := if o then 1 else -1

theorem abs_polarity (o : Bool) : |polarity o| = 1 := by
  cases o <;> simp [polarity]

/-- Two incoming directions per coordinate. The constant extra unit
in the speed bound makes the normalization strictly positive. -/
def splitFlux (K : ℝ) (F : ι → X → ℝ → ℝ) (j : ι × Bool) (x : X) (a : ℝ) : ℝ :=
  ((K + 1) * a + polarity j.2 * F j.1 x a) / scale ι K

theorem splitFlux_difference (K : ℝ) (F : ι → X → ℝ → ℝ) (j : ι × Bool)
    (x : X) (a k : ℝ) :
    splitFlux K F j x a - splitFlux K F j x k =
      ((K + 1) * (a - k) + polarity j.2 * (F j.1 x a - F j.1 x k)) / scale ι K := by
  unfold splitFlux
  ring

theorem splitFlux_drift (K : ℝ) (F : ι → X → ℝ → ℝ) (i : ι) (x : X) (a : ℝ) :
    splitFlux K F (i, true) x a - splitFlux K F (i, false) x a =
      2 / scale ι K * F i x a := by
  simp [splitFlux, polarity]
  ring

private theorem splitFlux_total [Nonempty ι] (hK : 0 ≤ K)
    (F : ι → X → ℝ → ℝ) (x : X) (a : ℝ) :
    (∑ j, splitFlux K F j x a) = a := by
  have hpair (i : ι) : (∑ o : Bool, splitFlux K F (i, o) x a) =
      2 * (K + 1) * a / scale ι K := by
    have hu : (Finset.univ : Finset Bool) = {true, false} := by
      ext o
      cases o <;> simp
    rw [hu, Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [splitFlux, polarity]
    ring
  rw [Fintype.sum_prod_type]
  simp only [hpair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_div_assoc]
  apply (div_eq_iff (scale_pos ι hK).ne').mpr
  unfold scale
  ring

theorem isSplit_splitFlux [Nonempty ι] (hK : 0 ≤ K) (hL : 0 ≤ L)
    (F : ι → X → ℝ → ℝ) (hzero : ∀ i x, F i x 0 = 0)
    (hstate : ∀ i x, ∀ a ∈ I, ∀ k ∈ I, |F i x a - F i x k| ≤ K * |a - k|)
    (hspace : ∀ i x y, ∀ a ∈ I, ∀ k ∈ I,
      |(F i x a - F i x k) - (F i y a - F i y k)| ≤ L * ‖x - y‖ * |a - k|) :
    IsSplit I (splitFlux K F) (L / scale ι K) := by
  have hZ := scale_pos ι hK
  refine ⟨div_nonneg hL hZ.le, ?_, fun x a _ => splitFlux_total hK F x a, ?_, ?_⟩
  · intro j x
    simp [splitFlux, hzero]
  · intro j x a ha k hk h
    apply sub_nonneg.mp
    rw [splitFlux_difference]
    apply div_nonneg _ hZ.le
    have hs := hstate j.1 x k hk a ha
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs
    have hb := neg_le_abs (polarity j.2 * (F j.1 x k - F j.1 x a))
    rw [abs_mul, abs_polarity, one_mul] at hb
    linarith only [h, hs, hb]
  · intro j x y a ha k hk
    have he : (splitFlux K F j x a - splitFlux K F j x k) -
        (splitFlux K F j y a - splitFlux K F j y k) =
        polarity j.2 * ((F j.1 x a - F j.1 x k) - (F j.1 y a - F j.1 y k)) /
          scale ι K := by
      unfold splitFlux
      ring
    rw [he, abs_div, abs_of_pos hZ, abs_mul, abs_polarity, one_mul]
    refine (div_le_div_of_nonneg_right (hspace j.1 x y a ha k hk) hZ.le).trans ?_
    exact le_of_eq (by ring)

/-- The difference of the two absolute level increments recovers
the Kružkov current in the given coordinate, with the same scaling
as the ordinary flux. -/
theorem splitFlux_entropy_drift {F : ι → X → ℝ → ℝ} {C : ℝ}
    (hP : IsSplit I (splitFlux K F) C) (i : ι) (x : X)
    {a k : ℝ} (ha : a ∈ I) (hk : k ∈ I) :
    |splitFlux K F (i, true) x a - splitFlux K F (i, true) x k| -
      |splitFlux K F (i, false) x a - splitFlux K F (i, false) x k| =
      2 / scale ι K * (entropySign a k * (F i x a - F i x k)) := by
  rw [hP.abs_piece _ _ ha hk, hP.abs_piece _ _ ha hk, ← mul_sub,
    sub_sub_sub_comm, splitFlux_drift, splitFlux_drift]
  ring

end LaxFriedrichs

section ParticleSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {N d : ℕ} {lo hi K L : ℝ} {b : ℝ → ℝ → E → E}

private theorem oriented_segments {a k : ℝ}
    (ha : a ∈ Set.Ioo lo hi) (hk : k ∈ Set.Ioo lo hi) :
    Set.uIcc k a ⊆ Set.Ioo lo hi := by
  intro r hr
  change min k a ≤ r ∧ r ≤ max k a at hr
  exact ⟨(lt_min hk.1 ha.1).trans_le hr.1, hr.2.trans_lt (max_lt hk.2 ha.2)⟩

private theorem primitive_increment
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : VelocityControl (Set.Ioo lo hi) b K L)
    {t a k : ℝ} (ht : 0 ≤ t) (ha : a ∈ Set.Ioo lo hi) (hk : k ∈ Set.Ioo lo hi)
    (y : E) :
    velocityPrimitive b t a y - velocityPrimitive b t k y =
      ∫ r in k..a, b t r y := by
  have h₁ : IntervalIntegrable (fun r => b t r y) volume (0 : ℝ) k :=
    ((hb.levels t ht y).mono (open_interval_segment hI hk)).intervalIntegrable
  have h₂ : IntervalIntegrable (fun r => b t r y) volume k a :=
    ((hb.levels t ht y).mono (oriented_segments ha hk)).intervalIntegrable
  unfold velocityPrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, add_sub_cancel_left]

private theorem interval_norm {a k M : ℝ} (f : ℝ → E)
    (h : ∀ r ∈ Set.uIcc k a, ‖f r‖ ≤ M) :
    ‖∫ r in k..a, f r‖ ≤ M * |a - k| := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := k) (b := a) (fun r hr => h r ⟨by linarith only [hr.1], hr.2⟩)
  simpa only [mul_comm] using hh

/-- A signed flux entry in the scalar coordinates of the configuration. -/
def component (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (t : ℝ) (j : Fin N × Fin d) (X : Fin N → E) (a : ℝ) : ℝ :=
  inner ℝ (e j.2) (velocityPrimitive b t a (X j.1))

theorem component_state (e : OrthonormalBasis (Fin d) ℝ E)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : VelocityControl (Set.Ioo lo hi) b K L)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin N × Fin d) (X : Fin N → E)
    (a : ℝ) (ha : a ∈ Set.Ioo lo hi) (k : ℝ) (hk : k ∈ Set.Ioo lo hi) :
    |component e b t j X a - component e b t j X k| ≤ K * |a - k| := by
  unfold component
  rw [← inner_sub_right, primitive_increment hI hb ht ha hk]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [e.orthonormal.1, one_mul]
  exact interval_norm (fun r => b t r (X j.1)) fun r hr =>
    hb.speed t ht r (oriented_segments ha hk hr) _

/-- The spatial oscillation of a flux increment has a factor |a-k|.
This is essential for controlling translations through many updates. -/
theorem component_mixed (e : OrthonormalBasis (Fin d) ℝ E)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : VelocityControl (Set.Ioo lo hi) b K L)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin N × Fin d) (X Y : Fin N → E)
    (a : ℝ) (ha : a ∈ Set.Ioo lo hi) (k : ℝ) (hk : k ∈ Set.Ioo lo hi) :
    |(component e b t j X a - component e b t j X k) -
      (component e b t j Y a - component e b t j Y k)| ≤ L * ‖X - Y‖ * |a - k| := by
  have hi (y : E) : IntervalIntegrable (fun r => b t r y) volume k a :=
    ((hb.levels t ht y).mono (oriented_segments ha hk)).intervalIntegrable
  have hcoord : ‖X j.1 - Y j.1‖ ≤ ‖X - Y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg (X - Y))).mp
      (show ‖X - Y‖ ≤ ‖X - Y‖ from le_rfl) j.1
  unfold component
  rw [← inner_sub_right, ← inner_sub_right, ← inner_sub_right,
    primitive_increment hI hb ht ha hk, primitive_increment hI hb ht ha hk,
    ← intervalIntegral.integral_sub (hi (X j.1)) (hi (Y j.1))]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [e.orthonormal.1, one_mul]
  refine interval_norm (fun r => b t r (X j.1) - b t r (Y j.1)) ?_
  intro r hr
  exact (hb.space t ht r (oriented_segments ha hk hr) _ _).trans
    (mul_le_mul_of_nonneg_left hcoord hb.lip_nonneg)

theorem particle_split [NeZero N] [NeZero d] (e : OrthonormalBasis (Fin d) ℝ E)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : VelocityControl (Set.Ioo lo hi) b K L)
    {t : ℝ} (ht : 0 ≤ t) :
    IsSplit (Set.Ioo lo hi) (splitFlux K (component (N := N) e b t))
      (L / scale (Fin N × Fin d) K) := by
  exact isSplit_splitFlux hb.speed_nonneg hb.lip_nonneg _
    (fun i X => by simp [component, velocityPrimitive])
    (component_state e hI hb ht) (component_mixed e hI hb ht)

/-- An offset changes precisely one coordinate of one particle. A
positive transport direction reads its incoming state from the left. -/
def offset (e : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ)
    (j : (Fin N × Fin d) × Bool) (i : Fin N) : E :=
  if i = j.1.1 then (-polarity j.2 * δ) • e j.1.2 else 0

theorem offset_norm (e : OrthonormalBasis (Fin d) ℝ E) {δ : ℝ} (hδ : 0 ≤ δ)
    (j : (Fin N × Fin d) × Bool) : ‖offset e δ j‖ ≤ δ := by
  apply (pi_norm_le_iff_of_nonneg hδ).mpr
  intro i
  unfold offset
  split
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_polarity,
      abs_of_nonneg hδ, e.orthonormal.1, one_mul, mul_one]
  · rw [norm_zero]
    exact hδ

end ParticleSplitting

section SpatialMeasure

variable {X ι : Type*} [NormedAddCommGroup X]
  {I : Set ℝ} {u v : X → ℝ} {R S : ℝ}

/-- Continuous data with an explicit bound on the spatial support. -/
structure Slice (I : Set ℝ) (R : ℝ) (u : X → ℝ) : Prop where
  cont : Continuous u
  values : ∀ x, u x ∈ I
  zero : ∀ x, R ≤ ‖x‖ → u x = 0

def shift (z : X) (u : X → ℝ) (x : X) := u (x + z)

private theorem norm_add_lower (x z : X) : ‖x‖ ≤ ‖x + z‖ + ‖z‖ := by
  simpa only [add_sub_cancel_right] using norm_sub_le (x + z) z

theorem Slice.shifted (hu : Slice I R u) (z : X) : Slice I (R + ‖z‖) (shift z u) := by
  have hc : Continuous (fun x : X => x + z) := continuous_id.add continuous_const
  refine ⟨hu.cont.comp hc, fun x => hu.values (x + z), ?_⟩
  intro x hx
  exact hu.zero (x + z) (by linarith only [hx, norm_add_lower x z])

theorem Slice.restrict_values (hu : Slice I R u) {J : Set ℝ} (h : I ⊆ J) :
    Slice J R u := ⟨hu.cont, fun x => h (hu.values x), hu.zero⟩

theorem IsSplit.advance_slice [Fintype ι] {a b C δ : ℝ} {P : ι → X → ℝ → ℝ}
    (hP : IsSplit (Set.Icc a b) P C) (h0 : (0 : ℝ) ∈ Set.Icc a b)
    {d : ι → X} (hd : ∀ i, ‖d i‖ ≤ δ) (hu : Slice (Set.Icc a b) R u) :
    Slice (Set.Icc a b) (R + δ) (advance P d u) := by
  have hab := h0.1.trans h0.2
  refine ⟨?_, hP.interval d ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hu.values hu.values, ?_⟩
  · have hc (s : Finset ι) : Continuous (fun x => ∑ i ∈ s, P i x (u (x + d i))) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        have h := hu.shifted (d i)
        exact (hP.continuous_piece h0 i h.cont h.values).add ih
    exact hc Finset.univ
  · intro x hx
    unfold advance
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hu.zero (x + d i) (by linarith only [hx, hd i, norm_add_lower x (d i)]), hP.origin]

variable [MeasurableSpace X]

/-- The two facts about Lebesgue measure used in the update estimates. -/
structure SpatialVolume (μ : Measure X) : Prop where
  bounded : ∀ R : ℝ, μ (closedBall (0 : X) R) < ⊤
  translation : ∀ f : X → ℝ, Continuous f → ∀ z : X,
    (∫ x, f (x + z) ∂μ) = ∫ x, f x ∂μ

variable [BorelSpace X] [ProperSpace X] {μ : Measure X}

private theorem SpatialVolume.integrable (hm : SpatialVolume μ)
    (hc : Continuous u) (hz : ∀ x, R ≤ ‖x‖ → u x = 0) : Integrable u μ := by
  let r := max R 0
  let S := closedBall (0 : X) r
  have hs : MeasurableSet S := isClosed_closedBall.measurableSet
  let _ : IsFiniteMeasure (μ.restrict S) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hm.bounded r
  have hne : S.Nonempty := ⟨0, mem_closedBall_self (le_max_right _ _)⟩
  have hk : IsCompact S := isCompact_closedBall _ _
  obtain ⟨y, _, hy⟩ := hk.exists_isMaxOn hne hc.norm.continuousOn
  have hi : IntegrableOn u S μ := by
    refine (integrable_const (μ := μ.restrict S) ‖u y‖).mono'
      hc.aestronglyMeasurable ?_
    exact (ae_restrict_mem hs).mono fun x hx => hy hx
  have he : S.indicator u = u := by
    funext x
    by_cases hx : x ∈ S
    · exact Set.indicator_of_mem hx u
    · have h : r < ‖x‖ := by
        apply lt_of_not_ge
        intro hn
        apply hx
        change x ∈ closedBall (0 : X) r
        rw [mem_closedBall, dist_zero_right]
        exact hn
      rw [Set.indicator_of_notMem hx, hz x ((le_max_left R 0).trans h.le)]
  have h := (integrable_indicator_iff hs).mpr hi
  rwa [he] at h

def gap (μ : Measure X) (u v : X → ℝ) : ℝ := ∫ x, |u x - v x| ∂μ

def TranslationBound (μ : Measure X) (u : X → ℝ) (A : ℝ) : Prop :=
  ∀ z : X, ‖z‖ ≤ 1 → gap μ (shift z u) u ≤ A * ‖z‖

private theorem gap_integrable (hm : SpatialVolume μ) (hu : Slice I R u)
    (hv : Slice I S v) : Integrable (fun x => |u x - v x|) μ := by
  refine hm.integrable (R := max R S) (hu.cont.sub hv.cont).abs ?_
  intro x hx
  rw [hu.zero x ((le_max_left _ _).trans hx), hv.zero x ((le_max_right _ _).trans hx),
    sub_self, abs_zero]

theorem gap_triangle (hm : SpatialVolume μ) (hu : Slice I R u) (hv : Slice I S v)
    {w : X → ℝ} {T : ℝ} (hw : Slice I T w) :
    gap μ u w ≤ gap μ u v + gap μ v w := by
  unfold gap
  rw [← integral_add (gap_integrable hm hu hv) (gap_integrable hm hv hw)]
  refine integral_mono (gap_integrable hm hu hw)
    ((gap_integrable hm hu hv).add (gap_integrable hm hv hw)) ?_
  intro x
  simpa only [Real.dist_eq] using dist_triangle (u x) (v x) (w x)

/-- Simultaneous translation and summation. Each term may use its own
translation, and the right side is the sum before all translations. -/
private theorem SpatialVolume.sum_shift [Fintype ι] (hm : SpatialVolume μ)
    (g : ι → X → ℝ) (d : ι → X) (hg : ∀ i, Continuous (g i))
    (hz : ∀ i, ∃ r : ℝ, ∀ x, r ≤ ‖x‖ → g i x = 0) :
    Integrable (fun x => ∑ i, g i (x + d i)) μ ∧
      (∫ x, ∑ i, g i (x + d i) ∂μ) = ∑ i, ∫ x, g i x ∂μ := by
  have hf (i : ι) : Integrable (fun x => g i (x + d i)) μ := by
    obtain ⟨r, hr⟩ := hz i
    have hc : Continuous (fun x : X => x + d i) := continuous_id.add continuous_const
    refine hm.integrable (R := r + ‖d i‖) ((hg i).comp hc) ?_
    intro x hx
    exact hr _ (by linarith only [norm_add_lower x (d i), hx])
  have aux (s : Finset ι) : Integrable (fun x => ∑ i ∈ s, g i (x + d i)) μ ∧
      (∫ x, ∑ i ∈ s, g i (x + d i) ∂μ) = ∑ i ∈ s, ∫ x, g i x ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(hf i).add ih.1, ?_⟩
      rw [integral_add (hf i) ih.1, ih.2, hm.translation (g i) (hg i) (d i)]
  exact aux Finset.univ

end SpatialMeasure

section ConfigurationVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {d N : ℕ}

private theorem axis_assemble (e : OrthonormalBasis (Fin d) ℝ E)
    (z : Fin N × Fin d → ℝ) (j : Fin N × Fin d) :
    inner ℝ (e j.2) (assemble e z j.1) = z j := by
  let ℓ : E →L[ℝ] ℝ := innerSL ℝ (e j.2)
  change ℓ (∑ i : Fin d, z (j.1, i) • e i) = z j
  rw [map_sum, Finset.sum_eq_single j.2]
  · change inner ℝ (e j.2) (z (j.1, j.2) • e j.2) = z j
    rw [inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1, one_pow, mul_one]
  · intro i _ hi
    change inner ℝ (e j.2) (z (j.1, i) • e i) = 0
    rw [inner_smul_right, e.orthonormal.2 (Ne.symm hi), mul_zero]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

/-- Translation invariance and local finiteness for the original
coordinate pushforward, for any basis, dimension and population size. -/
theorem configuration_volume (N : ℕ) (e : OrthonormalBasis (Fin d) ℝ E) :
    SpatialVolume (configurationLebesgue N e) := by
  have hc : Continuous (assemble (N := N) e) := by unfold assemble; fun_prop
  constructor
  · intro r
    let B := closedBall (0 : Fin N → E) r
    let D := closedBall (0 : Fin N × Fin d → ℝ) r
    have hsub : (assemble (N := N) e) ⁻¹' B ⊆ D := by
      intro z hz
      have hz' : ‖assemble e z‖ ≤ r := by
        change assemble e z ∈ closedBall (0 : Fin N → E) r at hz
        rwa [mem_closedBall, dist_zero_right] at hz
      have hr := (norm_nonneg _).trans hz'
      change z ∈ closedBall (0 : Fin N × Fin d → ℝ) r
      rw [mem_closedBall, dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg hr).mpr
      intro j
      rw [Real.norm_eq_abs, ← axis_assemble e z j]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [e.orthonormal.1, one_mul]
      exact (pi_norm_le_iff_of_nonneg hr).mp hz' j.1
    have hD : IsCompact D := isCompact_closedBall _ _
    rw [configurationLebesgue, Measure.map_apply (assemble_measurable N e)
      isClosed_closedBall.measurableSet]
    exact lt_of_le_of_lt (measure_mono hsub) hD.measure_lt_top
  · intro f hf Y
    let v : Fin N × Fin d → ℝ := fun j => e.toBasis.repr (Y j.1) j.2
    have hv (i : Fin N) : assemble e v i = Y i := by
      unfold assemble
      refine Eq.trans ?_ (e.toBasis.sum_repr (Y i))
      refine Finset.sum_congr rfl fun j _ => ?_
      change e.toBasis.repr (Y i) j • e j = e.toBasis.repr (Y i) j • e.toBasis j
      first | rfl | simp
    have ha (z : Fin N × Fin d → ℝ) : assemble e (z + v) = assemble e z + Y := by
      funext i
      rw [Pi.add_apply, ← hv i]
      simp only [assemble, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have hfc : Continuous (fun X => f (X + Y)) := hf.comp (continuous_id.add continuous_const)
    rw [configurationLebesgue, integral_map hc.measurable.aemeasurable hfc.aestronglyMeasurable,
      integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable]
    have htr : (∫ z : Fin N × Fin d → ℝ, f (assemble e (z + v))) =
        ∫ z : Fin N × Fin d → ℝ, f (assemble e z) :=
      integral_add_right_eq_self (fun z => f (assemble e z)) v
    simpa only [ha] using htr

end ConfigurationVolume

section SpatialControl

variable {X ι : Type*} [NormedAddCommGroup X] [Fintype ι]
  {I : Set ℝ} {P : ι → X → ℝ → ℝ} {C δ R S A : ℝ}
  {u v : X → ℝ} {d : ι → X}

/-- Compare the two incoming contributions at their departure position.
This avoids losing a factor equal to the number of directions at each
time step. -/
private theorem IsSplit.departure (hP : IsSplit I P C)
    (hd : ∀ i, ‖d i‖ ≤ δ) (hu : ∀ x, u x ∈ I) (hv : ∀ x, v x ∈ I) (x : X) :
    |advance P d u x - advance P d v x| ≤
      ∑ i, (|P i (x + d i) (u (x + d i)) - P i (x + d i) (v (x + d i))| +
        C * δ * |u (x + d i) - v (x + d i)|) := by
  unfold advance
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let y := x + d i
  let f := fun z => P i z (u y) - P i z (v y)
  have hf : |f x - f y| ≤ C * δ * |u y - v y| := by
    refine (hP.mixed i x y (u y) (hu y) (v y) (hv y)).trans ?_
    have he : ‖x - y‖ = ‖d i‖ := by unfold y; rw [norm_sub_rev, add_sub_cancel_left]
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd i) hP.nonneg)
      (abs_nonneg _)
  have hh := abs_add_le (f y) (f x - f y)
  rw [add_comm (f y), sub_add_cancel] at hh
  exact hh.trans (add_le_add le_rfl hf)

/-- In the commutator of the spatial translation with one update a
constant reference state can be subtracted exactly. -/
private theorem IsSplit.commutator (hP : IsSplit I P C)
    (d : ι → X) (hu : ∀ x, u x ∈ I) (z x : X) :
    |advance P d u (x + z) - advance P d (shift z u) x| ≤
      ∑ i, C * ‖z‖ * |u (x + z + d i) - u (x + z)| := by
  let a := u (x + z)
  let f := fun i => u (x + z + d i)
  have ha : a ∈ I := hu _
  have he : advance P d u (x + z) - advance P d (shift z u) x =
      ∑ i, ((P i (x + z) (f i) - P i (x + z) a) - (P i x (f i) - P i x a)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hP.mass (x + z) a ha, hP.mass x a ha, sub_sub_sub_comm, sub_self, sub_zero]
    have hx (i : ι) : shift z u (x + d i) = f i := by
      unfold shift f
      rw [add_right_comm x (d i) z]
    simp only [advance, hx, f]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hh := hP.mixed i (x + z) x (f i) (hu (x + z + d i)) a ha
  rw [add_sub_cancel_left] at hh
  exact hh

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {μ : Measure X}

private theorem IsSplit.gap_bound (hP : IsSplit I P C) (hm : SpatialVolume μ)
    (h0 : (0 : ℝ) ∈ I) (hd : ∀ i, ‖d i‖ ≤ δ) (hu : Slice I R u) (hv : Slice I S v) :
    gap μ (advance P d u) (advance P d v) ≤
      (1 + (Fintype.card ι : ℝ) * C * δ) * gap μ u v := by
  let g := fun (i : ι) (x : X) =>
    |P i x (u x) - P i x (v x)| + C * δ * |u x - v x|
  have hc (i : ι) : Continuous (g i) :=
    ((hP.continuous_piece h0 i hu.cont hu.values).sub
      (hP.continuous_piece h0 i hv.cont hv.values)).abs.add
        (continuous_const.mul (hu.cont.sub hv.cont).abs)
  have hz (i : ι) : ∃ r, ∀ x, r ≤ ‖x‖ → g i x = 0 := by
    refine ⟨max R S, fun x hx => ?_⟩
    simp [g, hu.zero x ((le_max_left _ _).trans hx), hv.zero x ((le_max_right _ _).trans hx)]
  have h₁ := hm.sum_shift g d hc hz
  have h₂ := hm.sum_shift g (fun _ => 0) hc hz
  simp only [add_zero] at h₂
  have he (x : X) : (∑ i, g i x) = (1 + (Fintype.card ι : ℝ) * C * δ) * |u x - v x| := by
    unfold g
    rw [Finset.sum_add_distrib, hP.abs_mass x (hu.values x) (hv.values x),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  unfold gap
  have hp : ∀ᵐ x ∂μ, 0 ≤ |advance P d u x - advance P d v x| :=
    Eventually.of_forall fun x => abs_nonneg _
  refine (integral_mono_of_nonneg hp h₁.1
    (Eventually.of_forall fun x => hP.departure hd hu.values hv.values x)).trans ?_
  rw [h₁.2, ← h₂.2, ← integral_const_mul]
  exact le_of_eq (integral_congr_ae (Eventually.of_forall he))

private theorem IsSplit.gap_commutator (hP : IsSplit I P C) (hm : SpatialVolume μ)
    (d : ι → X) (hu : Slice I R u) (z : X) :
    gap μ (shift z (advance P d u)) (advance P d (shift z u)) ≤
      C * ‖z‖ * ∑ i, gap μ (shift (d i) u) u := by
  let g := fun (i : ι) (x : X) => C * ‖z‖ * |u (x + d i) - u x|
  have hc (i : ι) : Continuous (g i) :=
    continuous_const.mul ((hu.shifted (d i)).cont.sub hu.cont).abs
  have hz (i : ι) : ∃ r, ∀ x, r ≤ ‖x‖ → g i x = 0 := by
    refine ⟨R + ‖d i‖, fun x hx => ?_⟩
    have hx' : R ≤ ‖x‖ := (le_add_of_nonneg_right (norm_nonneg _)).trans hx
    have hy : R ≤ ‖x + d i‖ := by linarith only [norm_add_lower x (d i), hx]
    simp only [g, hu.zero x hx', hu.zero _ hy, sub_self, abs_zero, mul_zero]
  have h := hm.sum_shift g (fun _ => z) hc hz
  unfold gap
  have hp : ∀ᵐ x ∂μ, 0 ≤ |advance P d u (x + z) - advance P d (shift z u) x| :=
    Eventually.of_forall fun x => abs_nonneg _
  refine (integral_mono_of_nonneg hp h.1
    (Eventually.of_forall fun x => hP.commutator d hu.values z x)).trans ?_
  rw [h.2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold g shift
  apply le_of_eq
  rw [integral_const_mul]

theorem IsSplit.gap_change (hP : IsSplit I P C) (hm : SpatialVolume μ)
    (d : ι → X) (hu : Slice I R u) :
    gap μ (advance P d u) u ≤ ∑ i, gap μ (shift (d i) u) u := by
  let g := fun (i : ι) (x : X) => |u (x + d i) - u x|
  have hc (i : ι) : Continuous (g i) := ((hu.shifted (d i)).cont.sub hu.cont).abs
  have hz (i : ι) : ∃ r, ∀ x, r ≤ ‖x‖ → g i x = 0 := by
    refine ⟨R + ‖d i‖, fun x hx => ?_⟩
    have hx' : R ≤ ‖x‖ := (le_add_of_nonneg_right (norm_nonneg _)).trans hx
    have hy : R ≤ ‖x + d i‖ := by linarith only [norm_add_lower x (d i), hx]
    simp only [g, hu.zero x hx', hu.zero _ hy, sub_self, abs_zero]
  have h := hm.sum_shift g (fun _ => 0) hc hz
  simp only [add_zero] at h
  have hle (x : X) : |advance P d u x - u x| ≤ ∑ i, g i x :=
    (hP.entropy d hu.values (hu.values x) x).trans
      (Finset.sum_le_sum fun i _ => hP.piece_le i x (hu.values (x + d i)) (hu.values x))
  have hp : ∀ᵐ x ∂μ, 0 ≤ |advance P d u x - u x| :=
    Eventually.of_forall fun x => abs_nonneg _
  exact (integral_mono_of_nonneg hp h.1 (Eventually.of_forall hle)).trans h.2.le

private theorem TranslationBound.sum (h : TranslationBound μ u A)
    (hA : 0 ≤ A) (hδ : δ ≤ 1) (hd : ∀ i, ‖d i‖ ≤ δ) :
    (∑ i, gap μ (shift (d i) u) u) ≤ (Fintype.card ι : ℝ) * (A * δ) := by
  calc
    _ ≤ ∑ _i : ι, A * δ := Finset.sum_le_sum fun i _ =>
      (h (d i) ((hd i).trans hδ)).trans (mul_le_mul_of_nonneg_left (hd i) hA)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Propagation of the spatial translation estimate. Only the mixed
coefficient bound is used, so the multiplicative error is of order δ. -/
theorem IsSplit.translation_step {a b : ℝ} (hP : IsSplit (Set.Icc a b) P C)
    (hm : SpatialVolume μ) (h0 : (0 : ℝ) ∈ Set.Icc a b)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : ∀ i, ‖d i‖ ≤ δ)
    (hu : Slice (Set.Icc a b) R u) (hA : 0 ≤ A) (h : TranslationBound μ u A) :
    TranslationBound μ (advance P d u) ((1 + 2 * (Fintype.card ι : ℝ) * C * δ) * A) := by
  intro z hz
  have hv := hP.advance_slice h0 hd hu
  have hw := hP.advance_slice h0 hd (hu.shifted z)
  have htri := gap_triangle hm (hv.shifted z) hw hv
  have h₁ := (hP.gap_commutator hm d hu z).trans
    (mul_le_mul_of_nonneg_left (h.sum hA hδ1 hd) (mul_nonneg hP.nonneg (norm_nonneg _)))
  have hc : 0 ≤ 1 + (Fintype.card ι : ℝ) * C * δ :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP.nonneg) hδ.le)
  have h₂ := (hP.gap_bound hm h0 hd (hu.shifted z) hu).trans
    (mul_le_mul_of_nonneg_left (h z hz) hc)
  exact htri.trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

end SpatialControl

section Iteration

variable {X ι : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
  [BorelSpace X] [ProperSpace X] [Fintype ι]
  {μ : Measure X} {I : Set ℝ} {a b C δ A R : ℝ}
  {u : X → ℝ} {P : ℕ → ι → X → ℝ → ℝ} {d : ι → X}

/-- The state is updated with the flux of that time layer. -/
def layers (P : ℕ → ι → X → ℝ → ℝ) (d : ι → X) (u : X → ℝ) : ℕ → X → ℝ :=
  Nat.rec (motive := fun _ => X → ℝ) u (fun n v => advance (P n) d v)

theorem layers_succ (P : ℕ → ι → X → ℝ → ℝ) (d : ι → X) (u : X → ℝ) (n : ℕ) :
    layers P d u (n + 1) = advance (P n) d (layers P d u n) := by
  unfold layers
  rfl

def growth (ι : Type*) [Fintype ι] (C A r : ℝ) : ℝ :=
  Real.exp (2 * (Fintype.card ι : ℝ) * C * r) * A

private theorem growth_nonneg (ι : Type*) [Fintype ι] (C : ℝ) (hA : 0 ≤ A) (r : ℝ) :
    0 ≤ growth ι C A r := mul_nonneg (Real.exp_pos _).le hA

private theorem growth_step (ι : Type*) [Fintype ι] (C δ : ℝ) (hA : 0 ≤ A) (r : ℝ) :
    (1 + 2 * (Fintype.card ι : ℝ) * C * δ) * growth ι C A r ≤
      growth ι C A (r + δ) := by
  let D := 2 * (Fintype.card ι : ℝ) * C
  have he : 1 + D * δ ≤ Real.exp (D * δ) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_right he (growth_nonneg ι C hA r)).trans (le_of_eq ?_)
  change Real.exp (D * δ) * (Real.exp (D * r) * A) = Real.exp (D * (r + δ)) * A
  rw [← mul_assoc, ← Real.exp_add, mul_add, add_comm (D * δ)]

/-- The support, allowable state range and translation bound all hold at
each layer, including the initial layer. -/
theorem layers_invariant (hm : SpatialVolume μ) (h0 : (0 : ℝ) ∈ Set.Icc a b)
    (hP : ∀ n, IsSplit (Set.Icc a b) (P n) C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : ∀ i, ‖d i‖ ≤ δ)
    (hu : Slice (Set.Icc a b) R u) (hA : 0 ≤ A) (h : TranslationBound μ u A)
    (n : ℕ) :
    Slice (Set.Icc a b) (R + (n : ℝ) * δ) (layers P d u n) ∧
    TranslationBound μ (layers P d u n) (growth ι C A ((n : ℝ) * δ)) := by
  induction n with
  | zero =>
    change Slice (Set.Icc a b) (R + ((0 : ℕ) : ℝ) * δ) u ∧
      TranslationBound μ u (growth ι C A (((0 : ℕ) : ℝ) * δ))
    simpa [growth] using And.intro hu h
  | succ n ih =>
    have he : ((n + 1 : ℕ) : ℝ) * δ = (n : ℝ) * δ + δ := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [layers_succ, he, ← add_assoc R]
    refine ⟨(hP n).advance_slice h0 hd ih.1, ?_⟩
    have hstep := (hP n).translation_step hm h0 hδ hδ1 hd ih.1
      (growth_nonneg ι C hA _) ih.2
    intro z hz
    exact (hstep z hz).trans
      (mul_le_mul_of_nonneg_right (growth_step ι C δ hA _) (norm_nonneg z))

private theorem sum_increments {U : ℕ → X → ℝ} {r : ℕ → ℝ}
    (hm : SpatialVolume μ) (hs : ∀ n, Slice I (r n) (U n))
    {n m : ℕ} (hnm : n ≤ m) {B : ℝ}
    (hb : ∀ k, k < m → gap μ (U (k + 1)) (U k) ≤ B) :
    gap μ (U m) (U n) ≤ ((m : ℝ) - (n : ℝ)) * B := by
  have aux (j : ℕ) : n ≤ j → j ≤ m →
      gap μ (U j) (U n) ≤ ((j : ℝ) - (n : ℝ)) * B := by
    induction j with
    | zero =>
      intro hn _
      have he : n = 0 := Nat.eq_zero_of_le_zero hn
      rw [he]
      simp [gap]
    | succ j ih =>
      intro hn hj
      rcases eq_or_lt_of_le hn with he | hl
      · rw [he]
        simp [gap]
      have hn' : n ≤ j := Nat.lt_succ_iff.mp hl
      have hj' : j < m := hj
      refine (gap_triangle hm (hs (j + 1)) (hs j) (hs n)).trans ?_
      refine (add_le_add (hb j hj') (ih hn' hj'.le)).trans (le_of_eq ?_)
      rw [Nat.cast_succ]
      ring
  exact aux m hnm le_rfl

/-- The time modulus is independent of the number of layers as long as
their total mesh length is bounded. -/
theorem layers_gap (hm : SpatialVolume μ) (h0 : (0 : ℝ) ∈ Set.Icc a b)
    (hP : ∀ n, IsSplit (Set.Icc a b) (P n) C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : ∀ i, ‖d i‖ ≤ δ)
    (hu : Slice (Set.Icc a b) R u) (hA : 0 ≤ A) (h : TranslationBound μ u A)
    {n m : ℕ} (hnm : n ≤ m) {H : ℝ} (hH : (m : ℝ) * δ ≤ H) :
    gap μ (layers P d u m) (layers P d u n) ≤
      ((m : ℝ) - (n : ℝ)) * ((Fintype.card ι : ℝ) * (growth ι C A H * δ)) := by
  have hi := layers_invariant hm h0 hP hδ hδ1 hd hu hA h
  refine sum_increments (U := layers P d u) (r := fun k => R + (k : ℝ) * δ) hm
    (fun k => (hi k).1) hnm ?_
  intro k hk
  have hC := (hP k).nonneg
  have hle : (k : ℝ) * δ ≤ H :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) hδ.le).trans hH
  have hgr : growth ι C A ((k : ℝ) * δ) ≤ growth ι C A H := by
    apply mul_le_mul_of_nonneg_right _ hA
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hle
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hC)
  rw [layers_succ]
  refine ((hP k).gap_change hm d (hi k).1).trans ?_
  refine ((hi k).2.sum (growth_nonneg ι C hA _) hδ1 hd).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgr hδ.le) (Nat.cast_nonneg _)

end Iteration

section WeakUpdates

variable {X ι : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
  [BorelSpace X] [ProperSpace X] [Fintype ι]
  {μ : Measure X} {I : Set ℝ} {k R C : ℝ}
  {P : ι → X → ℝ → ℝ} {u : X → ℝ}

/-- With true this is the absolute entropy, with false it is the
signed difference for the weak equation. -/
def value (mode : Bool) (s : ℝ) : ℝ := if mode then |s| else s

private theorem value_continuous (mode : Bool) : Continuous (value mode) := by
  cases mode
  · exact continuous_id
  · exact continuous_id.abs

/-- The coefficient is evaluated at the translated receiving position.
Both level arguments and the multiplier undergo the same position shift.
The transported scalar state is evaluated at the departure position. -/
def pullback (mode : Bool) (k : ℝ) (P : ι → X → ℝ → ℝ) (d : ι → X)
    (u φ : X → ℝ) (x : X) : ℝ :=
  ∑ i, value mode (P i (x - d i) (u x) - P i (x - d i) k) * φ (x - d i)

def levelMass (μ : Measure X) (mode : Bool) (k : ℝ) (u φ : X → ℝ) : ℝ :=
  ∫ x, value mode (u x - k) * φ x ∂μ

set_option maxHeartbeats 650000 in
/-- Translation of the tested numerical update, including equality for
the weak equation. This uses the whole configuration space. -/
theorem IsSplit.test_update (hP : IsSplit I P C) (hm : SpatialVolume μ)
    (h0 : (0 : ℝ) ∈ I) (hk : k ∈ I) (d : ι → X) (hu : Slice I R u)
    (mode : Bool) {φ : X → ℝ} (hc : Continuous φ)
    (hz : ∃ r, ∀ x, r ≤ ‖x‖ → φ x = 0) (hn : mode = true → ∀ x, 0 ≤ φ x) :
    Integrable (pullback mode k P d u φ) μ ∧
      levelMass μ mode k (advance P d u) φ ≤ (∫ x, pullback mode k P d u φ x ∂μ) ∧
      (mode = false →
        levelMass μ mode k (advance P d u) φ = ∫ x, pullback mode k P d u φ x ∂μ) := by
  let g := fun i x => value mode (P i x (u (x + d i)) - P i x k) * φ x
  have hg (i : ι) : Continuous (g i) := by
    have h₁ := hP.continuous_piece h0 i (hu.shifted (d i)).cont (hu.shifted (d i)).values
    have h₂ := hP.continuous_piece h0 i (u := fun _ => k) continuous_const (fun _ => hk)
    exact ((value_continuous mode).comp (h₁.sub h₂)).mul hc
  have hg0 (i : ι) : ∃ r, ∀ x, r ≤ ‖x‖ → g i x = 0 := by
    obtain ⟨r, hr⟩ := hz
    exact ⟨r, fun x hx => by unfold g; rw [hr x hx, mul_zero]⟩
  have hi := hm.sum_shift g (fun i => -d i) hg hg0
  have hj := hm.sum_shift g (fun _ => 0) hg hg0
  simp only [add_zero] at hj
  have he : pullback mode k P d u φ = fun x => ∑ i, g i (x + -d i) := by
    funext x
    unfold pullback
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, ← sub_eq_add_neg, sub_add_cancel]
  rw [he, hi.2, ← hj.2]
  refine ⟨hi.1, ?_⟩
  have hsum (x : X) : (∑ i, g i x) =
      (∑ i, value mode (P i x (u (x + d i)) - P i x k)) * φ x := by
    unfold g
    rw [Finset.sum_mul]
  have heq (hf : mode = false) : levelMass μ mode k (advance P d u) φ =
      ∫ x, ∑ i, g i x ∂μ := by
    unfold levelMass
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change value mode (advance P d u x - k) * φ x = ∑ i, g i x
    rw [hsum x, hf]
    change (advance P d u x - k) * φ x =
      (∑ i, (P i x (u (x + d i)) - P i x k)) * φ x
    unfold advance
    rw [Finset.sum_sub_distrib, hP.mass x k hk]
  refine ⟨?_, heq⟩
  by_cases h : mode = false
  · exact (heq h).le
  have ht : mode = true := by
    cases mode with
    | false => exact (h rfl).elim
    | true => rfl
  unfold levelMass
  refine integral_mono_of_nonneg ?_ hj.1 ?_
  · refine Eventually.of_forall fun x => ?_
    rw [ht]
    exact mul_nonneg (abs_nonneg _) (hn ht x)
  · refine Eventually.of_forall fun x => ?_
    change value mode (advance P d u x - k) * φ x ≤ ∑ i, g i x
    rw [hsum, ht]
    exact mul_le_mul_of_nonneg_right (hP.entropy d hu.values hk x) (hn ht x)

def increment (mode : Bool) (k : ℝ) (P : ι → X → ℝ → ℝ) (d : ι → X)
    (u φ ψ : X → ℝ) (x : X) : ℝ :=
  pullback mode k P d u ψ x - value mode (u x - k) * φ x

set_option maxHeartbeats 650000 in
/-- Sum the tested updates in time with the multiplier at the end
of each step. The terminal mass vanishes when the test has ended. -/
theorem sum_updates (hm : SpatialVolume μ) (h0 : (0 : ℝ) ∈ I) (hk : k ∈ I)
    {W : ℕ → ι → X → ℝ → ℝ} (hW : ∀ n, IsSplit I (W n) C) (d : ι → X)
    {U : ℕ → X → ℝ} (hu : ∀ n, ∃ r, Slice I r (U n))
    (he : ∀ n, U (n + 1) = advance (W n) d (U n))
    (mode : Bool) (φ : ℕ → X → ℝ) (hc : ∀ n, Continuous (φ n))
    (hz : ∀ n, ∃ r, ∀ x, r ≤ ‖x‖ → φ n x = 0)
    (hn : mode = true → ∀ n x, 0 ≤ φ n x)
    (m : ℕ) (hend : ∀ x, φ m x = 0) :
    let D := fun n => increment mode k (W n) d (U n) (φ n) (φ (n + 1))
    (∀ n, Integrable (D n) μ) ∧
    0 ≤ levelMass μ mode k (U 0) (φ 0) + (∑ n ∈ Finset.range m, ∫ x, D n x ∂μ) ∧
    (mode = false →
      levelMass μ mode k (U 0) (φ 0) + (∑ n ∈ Finset.range m, ∫ x, D n x ∂μ) = 0) := by
  let D := fun n => increment mode k (W n) d (U n) (φ n) (φ (n + 1))
  let M := fun n => levelMass μ mode k (U n) (φ n)
  let G := fun n => ∫ x, D n x ∂μ
  have hstep (n : ℕ) : Integrable (D n) μ ∧ M (n + 1) ≤ M n + G n ∧
      (mode = false → M (n + 1) = M n + G n) := by
    obtain ⟨r, hr⟩ := hu n
    have ht := (hW n).test_update hm h0 hk d hr mode (hc (n + 1)) (hz (n + 1))
      (fun ht => hn ht (n + 1))
    let f := fun x => value mode (U n x - k) * φ n x
    have hf : Integrable f μ := by
      obtain ⟨s, hs⟩ := hz n
      have hcu : Continuous (fun x => U n x - k) := hr.cont.sub continuous_const
      refine hm.integrable (R := s) (((value_continuous mode).comp hcu).mul (hc n)) ?_
      intro x hx
      unfold f
      rw [hs x hx, mul_zero]
    have hG : M n + G n = ∫ x, pullback mode k (W n) d (U n) (φ (n + 1)) x ∂μ := by
      change (∫ x, f x ∂μ) + (∫ x,
        pullback mode k (W n) d (U n) (φ (n + 1)) x - f x ∂μ) = _
      rw [integral_sub ht.1 hf, add_comm, sub_add_cancel]
    refine ⟨ht.1.sub hf, ?_⟩
    rw [hG]
    unfold M
    rw [he n]
    exact ht.2
  have hsum (j : ℕ) :
      M j ≤ M 0 + (∑ n ∈ Finset.range j, G n) ∧
        (mode = false → M j = M 0 + (∑ n ∈ Finset.range j, G n)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      exact ⟨(hstep j).2.1.trans (add_le_add ih.1 le_rfl),
        fun h => ((hstep j).2.2 h).trans (congrArg (fun a => a + G j) (ih.2 h))⟩
  have hlast : M m = 0 := by simp only [M, levelMass, hend, mul_zero, integral_zero]
  have hh := hsum m
  rw [hlast] at hh
  exact ⟨fun n => (hstep n).1, hh.1, fun h => (hh.2 h).symm⟩

end WeakUpdates

section Data

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {μ : Measure X}
  {I : Set ℝ} {R : ℝ} {u : X → ℝ}

/-- The derivative bound is needed only on one compact enlargement of
the support. The estimate is for all translations of norm at most one. -/
theorem Slice.starting_bound (hu : Slice I R u) (hm : SpatialVolume μ)
    (hR : 0 ≤ R) (hd : Differentiable ℝ u) (hc : Continuous (fderiv ℝ u)) :
    ∃ A : ℝ, 0 ≤ A ∧ TranslationBound μ u A := by
  let B := closedBall (0 : X) (R + 1)
  let D := closedBall (0 : X) (R + 2)
  have hb : MeasurableSet B := isClosed_closedBall.measurableSet
  have hD : IsCompact D := isCompact_closedBall _ _
  have hne : D.Nonempty := ⟨0, mem_closedBall_self (add_nonneg hR zero_le_two)⟩
  obtain ⟨y, _, hmax⟩ := hD.exists_isMaxOn hne hc.norm.continuousOn
  let c := ‖fderiv ℝ u y‖
  let w := B.indicator (fun _ : X => c)
  have hw (x : X) : 0 ≤ w x := by
    by_cases hx : x ∈ B
    · unfold w
      rw [Set.indicator_of_mem hx]
      exact norm_nonneg _
    · unfold w
      rw [Set.indicator_of_notMem hx]
  let _ : IsFiniteMeasure (μ.restrict B) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hm.bounded _
  have hi : Integrable w μ :=
    (integrable_indicator_iff hb).mpr (integrable_const (μ := μ.restrict B) c)
  refine ⟨∫ x, w x ∂μ, integral_nonneg hw, ?_⟩
  intro z hz
  unfold gap
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
    (hi.mul_const ‖z‖) (Eventually.of_forall fun x => ?_)
  change |u (x + z) - u x| ≤ w x * ‖z‖
  by_cases hx : x ∈ B
  · have hxn : ‖x‖ ≤ R + 1 := by
      change x ∈ closedBall (0 : X) (R + 1) at hx
      rwa [mem_closedBall, dist_zero_right] at hx
    have hxD : x ∈ D := by
      change x ∈ closedBall (0 : X) (R + 2)
      rw [mem_closedBall, dist_zero_right]
      linarith only [hxn]
    have hzD : x + z ∈ D := by
      change x + z ∈ closedBall (0 : X) (R + 2)
      rw [mem_closedBall, dist_zero_right]
      linarith only [hxn, hz, norm_add_le x z]
    have hcv : Convex ℝ D := convex_closedBall _ _
    have hbound : ∀ a ∈ D, ‖fderiv ℝ u a‖ ≤ c := fun _ ha => hmax ha
    have hf := hcv.norm_image_sub_le_of_norm_fderiv_le (fun a _ => hd a) hbound hxD hzD
    have he : |u (x + z) - u x| ≤ c * ‖x + z - x‖ := by
      simpa only [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] using hf
    unfold w
    rw [Set.indicator_of_mem hx]
    rw [add_sub_cancel_left] at he
    exact he
  · have hfar : R + 1 < ‖x‖ := by
      apply lt_of_not_ge
      intro h
      apply hx
      change x ∈ closedBall (0 : X) (R + 1)
      rwa [mem_closedBall, dist_zero_right]
    have h1 : R ≤ ‖x‖ := by linarith only [hfar]
    have h2 : R ≤ ‖x + z‖ := by linarith only [hfar, hz, norm_add_lower x z]
    rw [hu.zero x h1, hu.zero _ h2, sub_self, abs_zero]
    exact mul_nonneg (hw x) (norm_nonneg _)

end Data

section EmpiricalScheme

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {d N : ℕ} [NeZero d] [NeZero N] {lo hi K L R : ℝ}
  {b : ℝ → ℝ → E → E} {s₀ : Law E → ℝ} {G : Law E → E → ℝ}

/-- The norm on configurations is the maximum of the particle norms.
The moment cutoff controls this norm even when a single particle is far
from the origin. -/
private theorem empirical_zero_outside
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R) (X : Fin N → E)
    (hx : (N : ℝ) * R ^ 2 + 1 ≤ ‖X‖) : s₀ (Law.empirical X) = 0 := by
  apply hs.cutoff
  rw [Law.moment_empirical]
  by_contra h
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hh := mul_le_mul_of_nonneg_left (le_of_not_gt h) hn.le
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at hh
  have hb : ‖X‖ ≤ (N : ℝ) * R ^ 2 + 1 / 2 := by
    have hp : 0 ≤ (N : ℝ) * R ^ 2 + 1 / 2 :=
      add_nonneg (mul_nonneg hn.le (sq_nonneg _)) (half_pos zero_lt_one).le
    apply (pi_norm_le_iff_of_nonneg hp).mpr
    intro i
    have hle : ‖X i‖ ^ 2 ≤ ∑ j, ‖X j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖X j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith only [hle, hh, sq_nonneg (‖X i‖ - 1 / 2)]
  linarith only [hb, hx]

theorem empirical_start (N : ℕ) [NeZero N] (e : OrthonormalBasis (Fin d) ℝ E)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hs : PilotInitial (Set.Ioo lo hi) s₀ G R) :
    ∃ a b A : ℝ, (0 : ℝ) ∈ Set.Icc a b ∧ Set.Icc a b ⊆ Set.Ioo lo hi ∧ 0 ≤ A ∧
      Slice (Set.Icc a b) ((N : ℝ) * R ^ 2 + 1)
        (fun X : Fin N → E => s₀ (Law.empirical X)) ∧
      TranslationBound (configurationLebesgue N e)
        (fun X : Fin N → E => s₀ (Law.empirical X)) A := by
  let u := fun X : Fin N → E => s₀ (Law.empirical X)
  obtain ⟨l, r, hl, hr, _, hvalues⟩ := hs.empirical_interval hI N
  let a := min l 0
  let c := max r 0
  have h0 : (0 : ℝ) ∈ Set.Icc a c := ⟨min_le_right _ _, le_max_right _ _⟩
  have hsub : Set.Icc a c ⊆ Set.Ioo lo hi := fun x hx =>
    ⟨(lt_min hl.1 hI.1).trans_le hx.1, hx.2.trans_lt (max_lt hr.2 hI.2)⟩
  have hv (X : Fin N → E) : u X ∈ Set.Icc a c :=
    ⟨(min_le_left _ _).trans (hvalues X).1, (hvalues X).2.trans (le_max_left _ _)⟩
  have hc : ContDiff ℝ 1 u := (hs.empirical N).1.of_le (by first | exact one_le_two | norm_num)
  have hu : Slice (Set.Icc a c) ((N : ℝ) * R ^ 2 + 1) u :=
    ⟨hc.continuous, hv, empirical_zero_outside hs⟩
  have hR : 0 ≤ (N : ℝ) * R ^ 2 + 1 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) zero_le_one
  have hder : Continuous (fderiv ℝ u) :=
    hc.continuous_fderiv (by first | exact le_rfl | exact one_ne_zero)
  obtain ⟨A, hA, hbound⟩ := hu.starting_bound (configuration_volume N e) hR
    (hc.differentiable one_ne_zero) hder
  exact ⟨a, c, A, h0, hsub, hA, hu, hbound⟩

/-- The physical time step equals the mesh width times the coefficient
of the ordinary and entropy fluxes in the signed drift. -/
def tick (N d : ℕ) (K δ : ℝ) : ℝ := 2 / scale (Fin N × Fin d) K * δ

theorem tick_pos (N d : ℕ) [NeZero N] [NeZero d] (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    0 < tick N d K δ :=
  mul_pos (div_pos zero_lt_two (scale_pos (Fin N × Fin d) hK)) hδ

def weights (N : ℕ) (e : OrthonormalBasis (Fin d) ℝ E)
    (b : ℝ → ℝ → E → E) (K δ : ℝ) (n : ℕ) :
    ((Fin N × Fin d) × Bool) → (Fin N → E) → ℝ → ℝ :=
  splitFlux K (component e b ((n : ℝ) * tick N d K δ))

def empiricalLayers (N : ℕ) [NeZero N] (e : OrthonormalBasis (Fin d) ℝ E)
    (s₀ : Law E → ℝ) (b : ℝ → ℝ → E → E) (K δ : ℝ) :
    ℕ → (Fin N → E) → ℝ :=
  layers (weights N e b K δ) (offset e δ) (fun X => s₀ (Law.empirical X))

theorem split_weights (N : ℕ) [NeZero N] (e : OrthonormalBasis (Fin d) ℝ E)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    IsSplit (Set.Ioo lo hi) (weights N e b K δ n) (L / scale (Fin N × Fin d) K) :=
  particle_split e hI hb.control
    (mul_nonneg (Nat.cast_nonneg n) (tick_pos N d hb.control.speed_nonneg hδ).le)

/-- A common spatial support bound and translation and time moduli on
each finite strip of layer indices. Physical time is a fixed positive
multiple of the mesh length nδ. -/
structure UniformBounds {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    (μ : Measure X) (J : Set ℝ) (R : ℝ) (U : ℝ → ℕ → X → ℝ) : Prop where
  slices : ∀ δ, 0 < δ → δ ≤ 1 → ∀ n : ℕ, Slice J (R + (n : ℝ) * δ) (U δ n)
  moduli : ∀ H : ℝ, 0 ≤ H → ∃ B : ℝ, 0 ≤ B ∧ ∀ δ, 0 < δ → δ ≤ 1 →
    ∀ m : ℕ, (m : ℝ) * δ ≤ H → TranslationBound μ (U δ m) B ∧
      ∀ n : ℕ, n ≤ m → gap μ (U δ m) (U δ n) ≤ B * (((m : ℝ) - (n : ℝ)) * δ)

set_option maxHeartbeats 950000 in
/-- Unconditional a priori estimates for the empirical approximations.
The same interval works for all layers, and no norm restriction on the
intrinsic derivative was used. -/
theorem empirical_bounds (N : ℕ) [NeZero N] (e : OrthonormalBasis (Fin d) ℝ E)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) :
    ∃ a c : ℝ, (0 : ℝ) ∈ Set.Icc a c ∧ Set.Icc a c ⊆ Set.Ioo lo hi ∧
      UniformBounds (configurationLebesgue N e) (Set.Icc a c) ((N : ℝ) * R ^ 2 + 1)
        (empiricalLayers N e s₀ b K) := by
  obtain ⟨a, c, A, h0, hsub, hA, hu, hv⟩ := empirical_start N e hI hs
  let ι := (Fin N × Fin d) × Bool
  let C := L / scale (Fin N × Fin d) K
  let q := (Fintype.card ι : ℝ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hm := configuration_volume N e
  have hp (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : IsSplit (Set.Icc a c) (weights N e b K δ n) C :=
    (split_weights N e hI hb hδ n).restrict hsub
  have hd (δ : ℝ) (hδ : 0 < δ) : ∀ i : ι, ‖offset e δ i‖ ≤ δ := offset_norm e hδ.le
  have hC : 0 ≤ C := (hp 1 zero_lt_one 0).nonneg
  refine ⟨a, c, h0, hsub, ⟨?_, ?_⟩⟩
  · intro δ hδ h1 n
    exact (layers_invariant hm h0 (hp δ hδ) hδ h1 (hd δ hδ) hu hA hv n).1
  · intro H _
    let D := growth ι C A H
    have hD : 0 ≤ D := growth_nonneg ι C hA H
    have hB : 0 ≤ D + q * D := add_nonneg hD (mul_nonneg hq hD)
    refine ⟨D + q * D, hB, ?_⟩
    intro δ hδ h1 m hH
    constructor
    · have hbound := (layers_invariant hm h0 (hp δ hδ) hδ h1 (hd δ hδ) hu hA hv m).2
      have hle : growth ι C A ((m : ℝ) * δ) ≤ D := by
        apply mul_le_mul_of_nonneg_right _ hA
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hH (mul_nonneg (mul_nonneg zero_le_two hq) hC)
      intro z hz
      exact (hbound z hz).trans (mul_le_mul_of_nonneg_right
        (hle.trans (le_add_of_nonneg_right (mul_nonneg hq hD))) (norm_nonneg _))
    · intro n hn
      have ht := layers_gap hm h0 (hp δ hδ) hδ h1 (hd δ hδ) hu hA hv hn hH
      refine ht.trans ?_
      have hp' : 0 ≤ ((m : ℝ) - (n : ℝ)) * δ :=
        mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hn)) hδ.le
      change ((m : ℝ) - (n : ℝ)) * (q * (D * δ)) ≤
        (D + q * D) * (((m : ℝ) - (n : ℝ)) * δ)
      linarith only [mul_nonneg hD hp']

/-- Every layer satisfies the numerical weak update and the numerical
Kružkov inequality for every feasible level, on the full configuration
space. -/
theorem empirical_update (N : ℕ) [NeZero N] (e : OrthonormalBasis (Fin d) ℝ E)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (n : ℕ) (X : Fin N → E) :
    let U := empiricalLayers N e s₀ b K δ
    let P := weights N e b K δ n
    U (n + 1) X = (∑ i, P i X (U n (X + offset e δ i))) ∧
      ∀ k ∈ Set.Ioo lo hi, |U (n + 1) X - k| ≤
        ∑ i, |P i X (U n (X + offset e δ i)) - P i X k| := by
  obtain ⟨a, c, _, hsub, hu⟩ := empirical_bounds N e hI hs hb
  have hvals := ((hu.slices δ hδ h1 n).restrict_values hsub).values
  exact ⟨rfl, fun k hk => (split_weights N e hI hb hδ n).entropy
    (offset e δ) hvals hk X⟩

set_option maxHeartbeats 800000 in
/-- Discrete balance with the actual initial trace and every allowed
compact test. At mode false, k = 0 this is a signed weak equality. At
mode true every feasible constant level has the entropy inequality. -/
theorem empirical_tested_sum (N : ℕ) [NeZero N] (e : OrthonormalBasis (Fin d) ℝ E)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    {k : ℝ} (hk : k ∈ Set.Ioo lo hi) (mode : Bool)
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ)
    (hn : mode = true → ∀ t, 0 ≤ t → ∀ X, 0 ≤ φ t X) :
    let μ := configurationLebesgue N e
    let U := empiricalLayers N e s₀ b K δ
    let ψ := fun n : ℕ => φ ((n : ℝ) * tick N d K δ)
    let D := fun n => increment mode k (weights N e b K δ n) (offset e δ) (U n)
      (ψ n) (ψ (n + 1))
    let M := levelMass μ mode k (fun X => s₀ (Law.empirical X)) (φ 0)
    ∃ m : ℕ, ∀ j : ℕ, m ≤ j → (∀ n, Integrable (D n) μ) ∧
      0 ≤ M + (∑ n ∈ Finset.range j, ∫ X, D n X ∂μ) ∧
      (mode = false → M + (∑ n ∈ Finset.range j, ∫ X, D n X ∂μ) = 0) := by
  let τ := tick N d K δ
  let U := empiricalLayers N e s₀ b K δ
  let ψ := fun n : ℕ => φ ((n : ℝ) * τ)
  have hτ : 0 < τ := tick_pos N d hb.control.speed_nonneg hδ
  have ht (n : ℕ) : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ.le
  obtain ⟨a, c, _, hsub, hbnd⟩ := empirical_bounds N e hI hs hb
  have hu (n : ℕ) : ∃ r, Slice (Set.Ioo lo hi) r (U n) :=
    ⟨_, (hbnd.slices δ hδ h1 n).restrict_values hsub⟩
  have he (n : ℕ) : U (n + 1) = advance (weights N e b K δ n) (offset e δ) (U n) := rfl
  have hc (n : ℕ) : Continuous (ψ n) := by
    have hinc : Continuous (fun X : Fin N → E => ((n : ℝ) * τ, X)) :=
      continuous_const.prodMk continuous_id
    exact hφ.1.continuous.comp hinc
  obtain ⟨r, hr, hout⟩ := hφ.2
  have hz (n : ℕ) : ∃ s, ∀ X, s ≤ ‖X‖ → ψ n X = 0 := by
    refine ⟨r + 1, fun X hx => hout _ (ht n) X (Or.inr ?_)⟩
    by_contra h
    have hsmall : ‖X‖ ≤ r := by
      apply (pi_norm_le_iff_of_nonneg hr.le).mpr
      exact fun i => le_of_not_gt fun hi => h ⟨i, hi.le⟩
    linarith only [hx, hsmall]
  obtain ⟨m, hm⟩ := exists_nat_gt (r / τ)
  refine ⟨m, ?_⟩
  intro j hj
  have hlate : r ≤ (j : ℝ) * τ :=
    ((div_lt_iff₀ hτ).mp (hm.trans_le (Nat.cast_le.mpr hj))).le
  have hj0 (X : Fin N → E) : ψ j X = 0 := hout _ (ht j) X (Or.inl hlate)
  have law := sum_updates (configuration_volume N e) hI hk (split_weights N e hI hb hδ)
    (offset e δ) hu he mode ψ hc hz (fun h n => hn h _ (ht n)) j hj0
  have hstart : ψ 0 = φ 0 := by simp only [ψ, Nat.cast_zero, zero_mul]
  have hU0 : U 0 = (fun X : Fin N → E => s₀ (Law.empirical X)) := by
    rfl
  rw [hstart, hU0] at law
  exact law

end EmpiricalScheme

end FluxScheme

end

end FE260


namespace FE260

noncomputable section

open Filter Metric
open scoped Topology ENNReal Classical

namespace FluxScheme

set_option maxHeartbeats 600000

section Averages

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
  [BorelSpace X] [ProperSpace X] [SecondCountableTopology X]
  {μ : Measure X} {a c R r B : ℝ} {u v : X → ℝ}

private theorem local_volume (hm : SpatialVolume μ) : IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  refine ⟨closedBall (0 : X) (‖x‖ + 1), ?_, hm.bounded _⟩
  refine mem_of_superset (ball_mem_nhds x zero_lt_one) fun y hy => ?_
  rw [mem_closedBall, dist_zero_right]
  have h := mem_ball.mp hy
  rw [dist_eq_norm] at h
  have h' := norm_add_le (y - x) x
  rw [sub_add_cancel] at h'
  linarith only [h, h']

private def window (R : ℝ) (x : X) : ℝ :=
  (closedBall (0 : X) R).indicator (fun _ : X => (1 : ℝ)) x

private theorem window_in {x : X} (hx : ‖x‖ ≤ R) : window R x = 1 := by
  unfold window
  apply Set.indicator_of_mem
  rwa [mem_closedBall, dist_zero_right]

private theorem window_out {x : X} (hx : R < ‖x‖) : window R x = 0 := by
  unfold window
  apply Set.indicator_of_notMem
  rw [mem_closedBall, dist_zero_right]
  exact not_le_of_gt hx

private theorem window_nonneg (R : ℝ) (x : X) : 0 ≤ window R x := by
  rcases le_or_gt ‖x‖ R with h | h
  · rw [window_in h]
    exact zero_le_one
  · rw [window_out h]

private theorem window_integrable (hm : SpatialVolume μ) (R : ℝ) :
    Integrable (window R) μ := by
  let S := closedBall (0 : X) R
  have hs : MeasurableSet S := isClosed_closedBall.measurableSet
  let _ : IsFiniteMeasure (μ.restrict S) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hm.bounded R
  exact (integrable_indicator_iff hs).mpr (integrable_const (μ := μ.restrict S) (1 : ℝ))

private def massBound (μ : Measure X) (a c R : ℝ) : ℝ :=
  (|a| + |c|) * ∫ x, window R x ∂μ

private theorem massBound_nonneg (μ : Measure X) (a c R : ℝ) :
    0 ≤ massBound μ a c R :=
  mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (integral_nonneg (window_nonneg R))

private theorem Slice.majorant (hu : Slice (Set.Icc a c) R u) (x : X) :
    |u x| ≤ (|a| + |c|) * window R x := by
  rcases le_or_gt ‖x‖ R with h | h
  · rw [window_in h, mul_one, abs_le]
    exact ⟨by linarith only [(hu.values x).1, neg_le_abs a, abs_nonneg c],
      by linarith only [(hu.values x).2, le_abs_self c, abs_nonneg a]⟩
  · rw [hu.zero x h.le, abs_zero, window_out h, mul_zero]

private theorem Slice.mass_le (hu : Slice (Set.Icc a c) R u) (hm : SpatialVolume μ) :
    (∫ x, |u x| ∂μ) ≤ massBound μ a c R := by
  unfold massBound
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
    ((window_integrable hm R).const_mul _) (Eventually.of_forall hu.majorant)

/-- A spatial average with a finite Lipschitz constant, compact support
and total weight one. -/
private structure Average (μ : Measure X) (r : ℝ) where
  w : X → ℝ
  A : ℝ
  pos : 0 ≤ A
  cont : Continuous w
  range : ∀ x, 0 ≤ w x ∧ w x ≤ A
  lip : ∀ x y, |w x - w y| ≤ A * ‖x - y‖
  zero : ∀ x, r ≤ ‖x‖ → w x = 0
  unit : (∫ x, w x ∂μ) = 1

private theorem average_exists (hm : SpatialVolume μ) (hr : 0 < r) (h1 : r ≤ 1)
    (hpos : μ (ball (0 : X) r) ≠ 0) : Nonempty (Average μ r) := by
  let f := fun x : X => max (r - ‖x‖) 0
  have hc : Continuous f := (continuous_const.sub continuous_norm).max continuous_const
  have hz (x : X) (hx : r ≤ ‖x‖) : f x = 0 := max_eq_right (sub_nonpos.mpr hx)
  have hf (x : X) : 0 ≤ f x := le_max_right _ _
  have hi := hm.integrable hc hz
  let m := ∫ x, f x ∂μ
  have hp : 0 < m := by
    refine lt_of_le_of_ne (integral_nonneg hf) fun he => hpos ?_
    have he' : ∀ᵐ x ∂μ, f x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf) hi).mp he.symm
    refine measure_mono_null ?_ (ae_iff.mp he')
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    exact ne_of_gt ((sub_pos.mpr hx).trans_le (le_max_left _ _))
  have hd (x y : X) : f x ≤ ‖x - y‖ + f y := by
    refine max_le ?_ (add_nonneg (norm_nonneg _) (hf y))
    have h : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le (y - x) x
    have hy : r - ‖y‖ ≤ f y := le_max_left _ _
    linarith only [h, hy]
  refine ⟨⟨fun x => m⁻¹ * f x, m⁻¹, (inv_pos.mpr hp).le,
    continuous_const.mul hc, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    refine ⟨mul_nonneg (inv_pos.mpr hp).le (hf x), ?_⟩
    exact mul_le_of_le_one_right (inv_pos.mpr hp).le
      (max_le ((sub_le_self r (norm_nonneg _)).trans h1) zero_le_one)
  · intro x y
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp)]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hp).le
    rw [abs_le]
    have h := hd y x
    rw [norm_sub_rev] at h
    exact ⟨by linarith only [h], by linarith only [hd x y]⟩
  · exact fun x hx => by rw [hz x hx, mul_zero]
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hp.ne'

private def Average.read (p : Average μ r) (u : X → ℝ) (x : X) : ℝ :=
  ∫ y, p.w (y - x) * u y ∂μ

private theorem Average.read_int (p : Average μ r) (hm : SpatialVolume μ)
    (hu : Slice (Set.Icc a c) R u) (x : X) :
    Integrable (fun y => p.w (y - x) * u y) μ := by
  refine hm.integrable (R := R)
    ((p.cont.comp (continuous_id.sub continuous_const)).mul hu.cont) ?_
  intro y hy
  change p.w (y - x) * u y = 0
  rw [hu.zero y hy, mul_zero]

private theorem Average.read_range (p : Average μ r) (hm : SpatialVolume μ)
    (hu : Slice (Set.Icc a c) R u) (x : X) : p.read u x ∈ Set.Icc a c := by
  let f := fun y => p.w (y - x)
  have hi : Integrable f μ := by
    refine hm.integrable (R := r + ‖x‖)
      (p.cont.comp (continuous_id.sub continuous_const)) ?_
    intro y hy
    apply p.zero
    have h := norm_add_le (y - x) x
    rw [sub_add_cancel] at h
    linarith only [hy, h]
  have he : (∫ y, f y ∂μ) = 1 := by
    simpa only [f, sub_eq_add_neg, p.unit] using hm.translation p.w p.cont (-x)
  have eq (k : ℝ) : (∫ y, f y * k ∂μ) = k := by rw [integral_mul_const, he, one_mul]
  have h := p.read_int hm hu x
  exact ⟨(eq a).symm.le.trans (integral_mono (hi.mul_const a) h fun y =>
    mul_le_mul_of_nonneg_left (hu.values y).1 (p.range _).1),
    (integral_mono h (hi.mul_const c) fun y =>
      mul_le_mul_of_nonneg_left (hu.values y).2 (p.range _).1).trans (eq c).le⟩

private theorem Average.read_move (p : Average μ r) (hm : SpatialVolume μ)
    (hu : Slice (Set.Icc a c) R u) (hv : Slice (Set.Icc a c) R v) (x y : X) :
    |p.read u x - p.read v y| ≤
      p.A * gap μ u v + p.A * dist x y * massBound μ a c R := by
  let g := fun z => p.A * |u z - v z| + p.A * dist x y * |v z|
  have hi := gap_integrable hm hu hv
  have hj := hm.integrable hv.cont.abs (R := R) (fun z hz => by rw [hv.zero z hz, abs_zero])
  have hg : Integrable g μ := (hi.const_mul p.A).add (hj.const_mul _)
  unfold Average.read
  rw [← integral_sub (p.read_int hm hu x) (p.read_int hm hv y)]
  refine (abs_integral_of_bound (f := fun z => p.w (z - x) * u z - p.w (z - y) * v z)
    hg ?_).trans ?_
  · intro z
    have h := p.lip (z - x) (z - y)
    rw [show z - x - (z - y) = y - x by abel, norm_sub_rev y x, ← dist_eq_norm] at h
    change |p.w (z - x) * u z - p.w (z - y) * v z| ≤ g z
    rw [show p.w (z - x) * u z - p.w (z - y) * v z =
      p.w (z - x) * (u z - v z) + (p.w (z - x) - p.w (z - y)) * v z by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (p.range _).1]
    exact add_le_add (mul_le_mul_of_nonneg_right (p.range _).2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h (abs_nonneg _))
  · unfold g gap
    rw [integral_add (hi.const_mul p.A) (hj.const_mul (p.A * dist x y)),
      integral_const_mul, integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv.mass_le hm)
      (mul_nonneg p.pos dist_nonneg))

set_option maxHeartbeats 800000 in
/-- A majorant for the error in replacing a slice by its average.
Integration first in the spatial point and then in the displacement
uses precisely the translation bound on the original slice. -/
private theorem Average.error (p : Average μ r) (hm : SpatialVolume μ) (h1 : r ≤ 1)
    (hu : Slice (Set.Icc a c) R u) (hB : 0 ≤ B) (ht : TranslationBound μ u B) :
    ∃ D : X → ℝ, Integrable D μ ∧ (∀ x, |p.read u x - u x| ≤ D x) ∧
      (∫ x, D x ∂μ) ≤ B * r := by
  let _ : IsLocallyFiniteMeasure μ := local_volume hm
  let f := fun x z : X => p.w z * |u (x + z) - u x|
  let S := closedBall (0 : X) (R + r) ×ˢ closedBall (0 : X) r
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hfc : Continuous (Function.uncurry f) :=
    (p.cont.comp continuous_snd).mul
      (((hu.cont.comp (continuous_fst.add continuous_snd)).sub
        (hu.cont.comp continuous_fst)).abs)
  have hf : Integrable (Function.uncurry f) (μ.prod μ) := by
    have hi : IntegrableOn (Function.uncurry f) S (μ.prod μ) :=
      hfc.continuousOn.integrableOn_compact hS
    have he : S.indicator (Function.uncurry f) = Function.uncurry f := by
      funext w
      rcases w with ⟨x,z⟩
      by_cases hx : (x,z) ∈ S
      · exact Set.indicator_of_mem hx _
      rw [Set.indicator_of_notMem hx]
      change 0 = p.w z * |u (x + z) - u x|
      rcases le_or_gt r ‖z‖ with hz | hz
      · rw [p.zero z hz, zero_mul]
      have hx' : R + r < ‖x‖ := by
        apply lt_of_not_ge
        intro h
        apply hx
        exact ⟨mem_closedBall.mpr (by rwa [dist_zero_right]),
          mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.le)⟩
      have hy : R ≤ ‖x + z‖ := by linarith only [hx', hz, norm_add_lower x z]
      have hy' : R ≤ ‖x‖ := by linarith only [hx', hz, norm_nonneg z]
      rw [hu.zero _ hy, hu.zero _ hy', sub_self, abs_zero, mul_zero]
    have hi' := (integrable_indicator_iff hS.measurableSet).mpr hi
    rwa [he] at hi'
  have hw := hm.integrable p.cont p.zero
  let D := fun x => ∫ z, f x z ∂μ
  have hD : Integrable D μ := by
    first | exact hf.integral_prod_left | exact hf.integral_prod_right
  refine ⟨D, hD, ?_, ?_⟩
  · intro x
    have he : p.read u x = ∫ z, p.w z * u (x + z) ∂μ := by
      have hc : Continuous (fun y => p.w (y - x) * u y) :=
        (p.cont.comp (continuous_id.sub continuous_const)).mul hu.cont
      unfold Average.read
      rw [← hm.translation _ hc x]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change p.w (z + x - x) * u (z + x) = p.w z * u (x + z)
      rw [add_sub_cancel_right, add_comm z x]
    have hi : Integrable (fun z => p.w z * u (x + z)) μ := by
      refine hm.integrable (R := r) (p.cont.mul (hu.cont.comp
        (continuous_const.add continuous_id))) ?_
      intro z hz
      change p.w z * u (x + z) = 0
      rw [p.zero z hz, zero_mul]
    have he' : p.read u x - u x = ∫ z, p.w z * u (x + z) - p.w z * u x ∂μ := by
      rw [integral_sub hi (hw.mul_const _), integral_mul_const, p.unit, one_mul, he]
    rw [he', ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change ‖p.w z * u (x + z) - p.w z * u x‖ = p.w z * |u (x + z) - u x|
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.range z).1]
  · unfold D
    rw [integral_integral_swap hf]
    have hn : ∀ᵐ z ∂μ, 0 ≤ ∫ x, f x z ∂μ := Eventually.of_forall fun z =>
      integral_nonneg fun x => mul_nonneg (p.range z).1 (abs_nonneg _)
    refine (integral_mono_of_nonneg hn (hw.mul_const (B * r)) ?_).trans ?_
    · refine Eventually.of_forall fun z => ?_
      change (∫ x, p.w z * |u (x + z) - u x| ∂μ) ≤ p.w z * (B * r)
      rw [integral_const_mul]
      rcases le_or_gt r ‖z‖ with hz | hz
      · rw [p.zero z hz, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left
        ((ht z (hz.le.trans h1)).trans (mul_le_mul_of_nonneg_left hz.le hB)) (p.range z).1
    · rw [integral_mul_const, p.unit, one_mul]

private theorem Average.detect (p : Average μ r) (hm : SpatialVolume μ) (h1 : r ≤ 1)
    (hu : Slice (Set.Icc a c) R u) (hv : Slice (Set.Icc a c) R v)
    (hB : 0 ≤ B) (htu : TranslationBound μ u B) (htv : TranslationBound μ v B)
    {η : ℝ} (hnear : ∀ x : X, ‖x‖ ≤ R → |p.read u x - p.read v x| ≤ η) :
    gap μ u v ≤ 2 * B * r + (∫ x, window R x ∂μ) * η := by
  obtain ⟨D, hi, hd, hD⟩ := p.error hm h1 hu hB htu
  obtain ⟨F, hj, hf, hF⟩ := p.error hm h1 hv hB htv
  have hw := (window_integrable hm R).mul_const η
  have hle (x : X) : |u x - v x| ≤ D x + F x + window R x * η := by
    rcases le_or_gt ‖x‖ R with hx | hx
    · rw [window_in hx, one_mul, abs_le]
      have h₁ := abs_le.mp (hd x)
      have h₂ := abs_le.mp (hf x)
      have h₃ := abs_le.mp (hnear x hx)
      constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
    · rw [window_out hx, zero_mul, add_zero, hu.zero x hx.le, hv.zero x hx.le,
        sub_self, abs_zero]
      exact add_nonneg ((abs_nonneg _).trans (hd x)) ((abs_nonneg _).trans (hf x))
  have h := integral_mono (gap_integrable hm hu hv) ((hi.add hj).add hw) hle
  change (∫ x, |u x - v x| ∂μ) ≤ ∫ x, D x + F x + window R x * η ∂μ at h
  have hDF : Integrable (fun x => D x + F x) μ := hi.add hj
  rw [integral_add hDF hw, integral_add hi hj, integral_mul_const] at h
  unfold gap
  linarith only [h, hD, hF]

end Averages

section Sampling

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
  {μ : Measure X} {a c R ρ : ℝ} {U : ℝ → ℕ → X → ℝ}

/-- Physical time is rounded down to the last completed update.
Clamping negative times keeps the extension measurable at zero. -/
def layerIndex (τ t : ℝ) : ℕ := ⌊max t 0 / τ⌋₊

def sampled (U : ℝ → ℕ → X → ℝ) (ρ δ t : ℝ) : X → ℝ :=
  U δ (layerIndex (ρ * δ) t)

theorem layerIndex_mem {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    (layerIndex τ t : ℝ) * τ ≤ max t 0 ∧
      max t 0 < ((layerIndex τ t : ℝ) + 1) * τ := by
  exact ⟨(le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg (le_max_right t 0) hτ.le)),
    (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)⟩

theorem layerIndex_zero (τ : ℝ) : layerIndex τ 0 = 0 := by simp [layerIndex]

private theorem layerIndex_iff {τ : ℝ} (hτ : 0 < τ) (t : ℝ) (n : ℕ) :
    layerIndex τ t = n ↔ max t 0 ∈ Set.Ico ((n : ℝ) * τ) (((n : ℝ) + 1) * τ) := by
  constructor
  · intro h
    rw [← h]
    exact layerIndex_mem hτ t
  · intro h
    have hg := layerIndex_mem hτ t
    rcases lt_trichotomy (layerIndex τ t) n with hn | hn | hn
    · have hl : (layerIndex τ t : ℝ) + 1 ≤ (n : ℝ) := by
        rw [← Nat.cast_succ]
        exact Nat.cast_le.mpr hn
      exact (not_le_of_gt hg.2 ((mul_le_mul_of_nonneg_right hl hτ.le).trans h.1)).elim
    · exact hn
    · have hl : (n : ℝ) + 1 ≤ (layerIndex τ t : ℝ) := by
        rw [← Nat.cast_succ]
        exact Nat.cast_le.mpr hn
      exact (not_le_of_gt h.2 ((mul_le_mul_of_nonneg_right hl hτ.le).trans hg.1)).elim

theorem sampled_measurable [BorelSpace X] {δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hc : ∀ n, Continuous (U δ n)) :
    Measurable (fun z : ℝ × X => sampled U ρ δ z.1 z.2) := by
  let τ := ρ * δ
  let A := fun n : ℕ => Set.Ico ((n : ℝ) * τ) (((n : ℝ) + 1) * τ)
  let f := fun z : ℝ × X => max z.1 0
  have hf : Measurable f := measurable_fst.max measurable_const
  intro s hs
  have he : (fun z : ℝ × X => sampled U ρ δ z.1 z.2) ⁻¹' s =
      ⋃ n : ℕ, (f ⁻¹' (A n)) ∩ ((fun z : ℝ × X => U δ n z.2) ⁻¹' s) := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · intro hz
      exact ⟨layerIndex τ z.1, (layerIndex_iff (mul_pos hρ hδ) z.1 _).mp rfl, hz⟩
    · rintro ⟨n,hn,hz⟩
      have hn' : layerIndex (ρ * δ) z.1 = n := (layerIndex_iff (mul_pos hρ hδ) z.1 n).mpr hn
      change U δ (layerIndex (ρ * δ) z.1) z.2 ∈ s
      rw [hn']
      exact hz
  rw [he]
  exact MeasurableSet.iUnion fun n => (hf (show MeasurableSet (A n) from measurableSet_Ico)).inter
    (((hc n).measurable.comp measurable_snd) hs)

/-- A common compact support on a time strip, and bounds for spatial
and temporal translations of the sampled states. -/
structure Strip (μ : Measure X) (a c R T B : ℝ) (δ : ℕ → ℝ)
    (V : ℕ → ℝ → X → ℝ) : Prop where
  radius : 0 ≤ R
  nonneg : 0 ≤ B
  slice : ∀ n, ∀ t ∈ Set.Icc 0 T, Slice (Set.Icc a c) R (V n t)
  translate : ∀ n, ∀ t ∈ Set.Icc 0 T, TranslationBound μ (V n t) B
  time : ∀ n, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
    gap μ (V n t) (V n s) ≤ B * (dist t s + δ n)

private theorem gap_comm (μ : Measure X) (u v : X → ℝ) : gap μ u v = gap μ v u := by
  unfold gap
  exact integral_congr_ae (Eventually.of_forall fun x => abs_sub_comm (u x) (v x))

private theorem idx_time_bounds {δ T t : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (ht : t ∈ Set.Icc 0 T) :
    (layerIndex (ρ * δ) t : ℝ) * δ ≤ t / ρ ∧
      t / ρ < (layerIndex (ρ * δ) t : ℝ) * δ + δ := by
  have h := layerIndex_mem (mul_pos hρ hδ) t
  rw [max_eq_left ht.1] at h
  exact ⟨(le_div_iff₀ hρ).mpr (by linarith only [h.1]),
    (div_lt_iff₀ hρ).mpr (by linarith only [h.2])⟩

set_option maxHeartbeats 800000 in
theorem UniformBounds.strip (hu : UniformBounds μ (Set.Icc a c) R U)
    (hρ : 0 < ρ) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n ∧ δ n ≤ 1)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ S B : ℝ, Strip μ a c S T B δ (fun n => sampled U ρ (δ n)) := by
  let S := max (R + T / ρ) 0
  obtain ⟨A, hA, ha⟩ := hu.moduli (T / ρ) (div_nonneg hT hρ.le)
  let B := A + A / ρ
  have hAB : A ≤ B := le_add_of_nonneg_right (div_nonneg hA hρ.le)
  let i := fun n => layerIndex (ρ * δ n)
  have hb (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      (i n t : ℝ) * δ n ≤ T / ρ :=
    (idx_time_bounds hρ (hδ n).1 ht).1.trans (div_le_div_of_nonneg_right ht.2 hρ.le)
  have hle (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (s : ℝ) (hs : s ∈ Set.Icc 0 T)
      (h : i n s ≤ i n t) :
      gap μ (sampled U ρ (δ n) t) (sampled U ρ (δ n) s) ≤ B * (dist t s + δ n) := by
    have ht' := (idx_time_bounds hρ (hδ n).1 ht).1
    have hs' := (idx_time_bounds hρ (hδ n).1 hs).2
    have hdiff : ((i n t : ℝ) - (i n s : ℝ)) * δ n ≤ dist t s / ρ + δ n := by
      have hd : t / ρ - s / ρ ≤ dist t s / ρ := by
        rw [← sub_div, Real.dist_eq]
        exact div_le_div_of_nonneg_right (le_abs_self _) hρ.le
      unfold i
      linarith only [ht', hs', hd]
    refine ((ha (δ n) (hδ n).1 (hδ n).2 (i n t) (hb n t ht)).2 (i n s) h).trans ?_
    refine (mul_le_mul_of_nonneg_left hdiff hA).trans ?_
    have hx := mul_nonneg hA (dist_nonneg : 0 ≤ dist t s)
    have hy := mul_nonneg (div_nonneg hA hρ.le) (hδ n).1.le
    have he : B * (dist t s + δ n) = A * (dist t s / ρ + δ n) +
        (A * dist t s + A / ρ * δ n) := by unfold B; ring
    rw [he]
    exact le_add_of_nonneg_right (add_nonneg hx hy)
  refine ⟨S, B, le_max_right _ _, hA.trans hAB, ?_, ?_, ?_⟩
  · intro n t ht
    have h := hu.slices (δ n) (hδ n).1 (hδ n).2 (i n t)
    exact ⟨h.cont, h.values, fun x hx => h.zero x
      (((add_le_add le_rfl (hb n t ht)).trans (le_max_left _ _)).trans hx)⟩
  · intro n t ht z hz
    exact ((ha (δ n) (hδ n).1 (hδ n).2 (i n t) (hb n t ht)).1 z hz).trans
      (mul_le_mul_of_nonneg_right hAB (norm_nonneg _))
  · intro n t ht s hs
    rcases le_total (i n s) (i n t) with h | h
    · exact hle n t ht s hs h
    · rw [gap_comm, dist_comm]
      exact hle n s hs t ht h

end Sampling

section FiniteObservations

private theorem small_width {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ C * r < ε := by
  have hp := add_pos_of_nonneg_of_pos hC zero_lt_one
  let r := min 1 (ε / (C + 1))
  have hr : 0 < r := lt_min zero_lt_one (div_pos hε hp)
  have he : r * (C + 1) ≤ ε := (le_div_iff₀ hp).mp (min_le_right _ _)
  exact ⟨r, hr, min_le_left _ _, by linarith only [he, hr]⟩

private theorem finite_net {Y : Type*} [MetricSpace Y] {S : Set Y} (hc : IsCompact S)
    {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (z : Fin m → Y), (∀ j, z j ∈ S) ∧
      ∀ x ∈ S, ∃ j, dist x (z j) < r := by
  let U := fun y : ↥S => ball (y : Y) r
  have hcover : S ⊆ ⋃ y, U y :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self hr⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨Fintype.card ↥s, fun j => (e j).1.1, fun j => (e j).1.2, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨j, hj⟩ := e.surjective ⟨y,hys⟩
  refine ⟨j, ?_⟩
  change dist x (e j).1.1 < r
  rw [hj]
  exact mem_ball.mp hxy

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X]
  {μ : Measure X} {a c R T B : ℝ} {δ : ℕ → ℝ} {V : ℕ → ℝ → X → ℝ}

private theorem Strip.read_bound (hs : Strip μ a c R T B δ V) (hm : SpatialVolume μ)
    {r : ℝ} (p : Average μ r) {n : ℕ} {η : ℝ} (hn : δ n ≤ η)
    {t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hu : s ∈ Set.Icc 0 T)
    {x y : X} (hd : dist (t,x) (s,y) < η) :
    |p.read (V n t) x - p.read (V n s) y| ≤
      (2 * p.A * B + p.A * massBound μ a c R) * η := by
  rw [Prod.dist_eq] at hd
  have ht' := (max_lt_iff.mp hd).1
  have hx := (max_lt_iff.mp hd).2
  have htime := (hs.time n t ht s hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add ht'.le hn) hs.nonneg)
  refine (p.read_move hm (hs.slice n t ht) (hs.slice n s hu) x y).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left htime p.pos)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.le p.pos)
      (massBound_nonneg μ a c R))).trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 800000 in
/-- Finitely many weighted observations suffice to control the entire
time strip at any prescribed accuracy. The observations are chosen
before selecting a subsequence. -/
private theorem Strip.observations (hs : Strip μ a c R T B δ V) (hm : SpatialVolume μ)
    (hpos : ∀ r : ℝ, 0 < r → μ (ball (0 : X) r) ≠ 0)
    (hδ : Tendsto δ atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (f : ℕ → Fin m → Set.Icc a c) (η : ℝ) (N : ℕ),
      0 < η ∧ ∀ i ≥ N, ∀ j ≥ N,
        (∀ l, dist (f i l) (f j l) < η) →
        ∀ t ∈ Set.Icc 0 T, gap μ (V i t) (V j t) < ε := by
  obtain ⟨r, hr, hr1, hsmall⟩ :=
    small_width (mul_nonneg zero_le_two hs.nonneg) (half_pos hε)
  obtain ⟨p⟩ := average_exists hm hr hr1 (hpos r hr)
  let D := 2 * p.A * B + p.A * massBound μ a c R
  have hD : 0 ≤ D := add_nonneg (mul_nonneg (mul_nonneg zero_le_two p.pos) hs.nonneg)
    (mul_nonneg p.pos (massBound_nonneg μ a c R))
  let W := ∫ x, window R x ∂μ
  have hW : 0 ≤ W := integral_nonneg (window_nonneg R)
  have hM : 0 ≤ W * (2 * D + 1) :=
    mul_nonneg hW (add_nonneg (mul_nonneg zero_le_two hD) zero_le_one)
  obtain ⟨η, hη, _, hη'⟩ := small_width hM (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ.eventually (Iio_mem_nhds hη))
  let S := Set.Icc (0 : ℝ) T ×ˢ closedBall (0 : X) R
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨m, z, hz, hnet⟩ := finite_net hS hη
  let f : ℕ → Fin m → Set.Icc a c := fun n l =>
    ⟨p.read (V n (z l).1) (z l).2, p.read_range hm (hs.slice n _ (hz l).1) _⟩
  refine ⟨m, f, η, N, hη, ?_⟩
  intro i hi j hj hnear t ht
  have hread (x : X) (hx : ‖x‖ ≤ R) :
      |p.read (V i t) x - p.read (V j t) x| ≤ (2 * D + 1) * η := by
    have hmem : (t,x) ∈ S := ⟨ht, mem_closedBall.mpr (by rwa [dist_zero_right])⟩
    obtain ⟨l, hl⟩ := hnet _ hmem
    have hstep (n : ℕ) (hn : N ≤ n) : |p.read (V n t) x - (f n l : ℝ)| ≤ D * η := by
      have hd : δ n < η := hN n hn
      exact hs.read_bound hm p hd.le ht (hz l).1 hl
    have he : dist (f i l : ℝ) (f j l : ℝ) < η := hnear l
    rw [Real.dist_eq] at he
    have h₁ := abs_le.mp (hstep i hi)
    have h₂ := abs_le.mp (hstep j hj)
    have h₃ := abs_lt.mp he
    rw [abs_le]
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  have h := p.detect hm hr1 (hs.slice i t ht) (hs.slice j t ht) hs.nonneg
    (hs.translate i t ht) (hs.translate j t ht) hread
  refine h.trans_lt ?_
  change 2 * B * r + W * ((2 * D + 1) * η) < ε
  rw [← mul_assoc W]
  linarith only [hsmall, hη']

/-- A single subsequence works for all compact time strips and all
precisions. The fast tail estimate also controls successive differences. -/
structure Rapid (μ : Measure X) (V : ℕ → ℝ → X → ℝ) : Prop where
  close : ∀ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Set.Icc (0 : ℝ) (k : ℝ),
    gap μ (V i t) (V j t) ≤ (1 / 2 : ℝ) ^ k

private theorem increasing_majorant (N : ℕ → ℕ) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ ∀ k, N k ≤ w k := by
  let w : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (N 0)
    (fun k a => max (a + 1) (N (k + 1)))
  refine ⟨w, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro k
    exact (show w k + 1 ≤ max (w k + 1) (N (k + 1)) from le_max_left _ _)
  · intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right (w k + 1) (N (k + 1))

private theorem eventually_finite {α : Type*} [Fintype α] (P : ℕ → α → Prop)
    (h : ∀ x, ∀ᶠ n in atTop, P n x) : ∀ᶠ n in atTop, ∀ x, P n x := by
  have aux (s : Finset α) : ∀ᶠ n in atTop, ∀ x ∈ s, P n x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      filter_upwards [h x, ih] with n hn hs
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact hn
      · exact hs y hys
  exact (aux Finset.univ).mono fun n hn x => hn x (Finset.mem_univ x)

set_option maxHeartbeats 900000 in
theorem rapid_subsequence (hm : SpatialVolume μ)
    (hpos : ∀ r : ℝ, 0 < r → μ (ball (0 : X) r) ≠ 0)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ T : ℝ, 0 ≤ T → ∃ R B : ℝ, Strip μ a c R T B δ V) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Rapid μ (fun n => V (σ n)) := by
  have obs (k : ℕ) : ∃ (m : ℕ) (f : ℕ → Fin m → Set.Icc a c) (η : ℝ) (N : ℕ),
      0 < η ∧ ∀ i ≥ N, ∀ j ≥ N, (∀ l, dist (f i l) (f j l) < η) →
        ∀ t ∈ Set.Icc (0 : ℝ) (k : ℝ), gap μ (V i t) (V j t) < (1 / 2 : ℝ) ^ k := by
    obtain ⟨R, B, hh⟩ := hs k (Nat.cast_nonneg k)
    exact hh.observations hm hpos hδ (pow_pos (half_pos zero_lt_one) k)
  choose m f η N h using obs
  let ι := Σ k : ℕ, Fin (m k)
  let F : ℕ → ι → Set.Icc a c := fun n i => f i.1 n i.2
  let _ : CompactSpace (Set.Icc a c) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨g, σ, hσ, hlim⟩ := CompactSpace.tendsto_subseq F
  have hl (k : ℕ) (l : Fin (m k)) :
      Tendsto (fun n => f k (σ n) l) atTop (𝓝 (g ⟨k,l⟩)) :=
    tendsto_pi_nhds.mp hlim ⟨k,l⟩
  have tail (k : ℕ) : ∃ M : ℕ, ∀ i ≥ M, ∀ j ≥ M, ∀ t ∈ Set.Icc (0 : ℝ) (k : ℝ),
      gap μ (V (σ i) t) (V (σ j) t) ≤ (1 / 2 : ℝ) ^ k := by
    let P := fun n l => dist (f k (σ n) l) (g ⟨k,l⟩) < η k / 2
    have he : ∀ᶠ n in atTop, ∀ l, P n l := eventually_finite P
      (fun l => Metric.tendsto_nhds.mp (hl k l) _ (half_pos (h k).1))
    have hn : ∀ᶠ n in atTop, N k ≤ σ n :=
      hσ.tendsto_atTop.eventually (eventually_ge_atTop (N k))
    obtain ⟨M, hM⟩ := eventually_atTop.1 (he.and hn)
    refine ⟨M, fun i hi j hj t ht => ((h k).2 _ (hM i hi).2 _ (hM j hj).2 ?_ t ht).le⟩
    intro l
    have h₁ := (hM i hi).1 l
    have h₂ := (hM j hj).1 l
    unfold P at h₁ h₂
    rw [dist_comm] at h₂
    linarith only [h₁, h₂, dist_triangle (f k (σ i) l) (g ⟨k,l⟩) (f k (σ j) l)]
  choose M hM using tail
  obtain ⟨w, hw, hbound⟩ := increasing_majorant M
  refine ⟨σ ∘ w, hσ.comp hw, ⟨?_⟩⟩
  intro k i hi j hj
  exact hM k (w i) ((hbound k).trans (hw.monotone hi))
    (w j) ((hbound k).trans (hw.monotone hj))

end FiniteObservations

section ScalarLimits

/-- A jointly measurable choice of representative will be obtained by
using this formula also at points where the sequence does not converge. -/
def upperValue (f : ℕ → ℝ) : ℝ := ⨅ n : ℕ, ⨆ j : ℕ, f (n + j)

private def fluctuation (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ⨆ j : ℕ, |f (n + j) - f n|

variable {Y : Type*} [MeasurableSpace Y] {a c : ℝ} {f : ℕ → ℝ}

private theorem natSup_measurable (F : ℕ → Y → ℝ) (h : ∀ n, Measurable (F n))
    (hb : ∀ x, BddAbove (Set.range (fun n => F n x))) :
    Measurable (fun x => ⨆ n, F n x) := by
  apply measurable_of_Ioi
  intro d
  have he : (fun x => ⨆ n, F n x) ⁻¹' Set.Ioi d = ⋃ n, F n ⁻¹' Set.Ioi d := by
    ext x
    rw [Set.mem_iUnion]
    change d < (⨆ n, F n x) ↔ ∃ n, d < F n x
    constructor
    · intro hd
      by_contra hn
      exact (not_le_of_gt hd) (ciSup_le fun i => le_of_not_gt fun hi => hn ⟨i,hi⟩)
    · rintro ⟨i,hi⟩
      exact hi.trans_le (le_ciSup (hb x) i)
  rw [he]
  exact MeasurableSet.iUnion fun n => h n measurableSet_Ioi

private theorem natInf_measurable (F : ℕ → Y → ℝ) (h : ∀ n, Measurable (F n))
    (hb : ∀ x, BddBelow (Set.range (fun n => F n x))) :
    Measurable (fun x => ⨅ n, F n x) := by
  apply measurable_of_Iio
  intro d
  have he : (fun x => ⨅ n, F n x) ⁻¹' Set.Iio d = ⋃ n, F n ⁻¹' Set.Iio d := by
    ext x
    rw [Set.mem_iUnion]
    change (⨅ n, F n x) < d ↔ ∃ n, F n x < d
    constructor
    · intro hd
      by_contra hn
      exact (not_le_of_gt hd) (le_ciInf fun i => le_of_not_gt fun hi => hn ⟨i,hi⟩)
    · rintro ⟨i,hi⟩
      exact (ciInf_le (hb x) i).trans_lt hi
  rw [he]
  exact MeasurableSet.iUnion fun n => h n measurableSet_Iio

private theorem tail_bdd (hf : ∀ n, f n ∈ Set.Icc a c) (n : ℕ) :
    BddAbove (Set.range fun j => f (n + j)) := by
  refine ⟨c, ?_⟩
  rintro _ ⟨j,rfl⟩
  exact (hf _).2

private theorem upper_bdd (hf : ∀ n, f n ∈ Set.Icc a c) :
    BddBelow (Set.range fun n : ℕ => ⨆ j : ℕ, f (n + j)) := by
  refine ⟨a, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (hf (n + 0)).1.trans (le_ciSup (tail_bdd hf n) 0)

theorem upperValue_mem (hf : ∀ n, f n ∈ Set.Icc a c) : upperValue f ∈ Set.Icc a c :=
  ⟨le_ciInf fun n => (hf (n + 0)).1.trans (le_ciSup (tail_bdd hf n) 0),
    (ciInf_le (upper_bdd hf) 0).trans (ciSup_le fun j => (hf (0 + j)).2)⟩

theorem upperValue_measurable (F : ℕ → Y → ℝ) (hm : ∀ n, Measurable (F n))
    (hf : ∀ x n, F n x ∈ Set.Icc a c) :
    Measurable (fun x => upperValue (fun n => F n x)) := by
  refine natInf_measurable (fun n x => ⨆ j, F (n + j) x) ?_ (fun x => upper_bdd (hf x))
  exact fun n => natSup_measurable (fun j x => F (n + j) x)
    (fun j => hm _) (fun x => tail_bdd (hf x) n)

private theorem fluctuation_bdd (hf : ∀ n, f n ∈ Set.Icc a c) (n : ℕ) :
    BddAbove (Set.range fun j => |f (n + j) - f n|) := by
  refine ⟨c - a, ?_⟩
  rintro _ ⟨j,rfl⟩
  rw [abs_le]
  exact ⟨by linarith only [(hf (n + j)).1, (hf n).2],
    by linarith only [(hf (n + j)).2, (hf n).1]⟩

private theorem fluctuation_least (hf : ∀ n, f n ∈ Set.Icc a c) (n j : ℕ) :
    |f (n + j) - f n| ≤ fluctuation f n :=
  le_ciSup (fluctuation_bdd hf n) j

private theorem upperValue_error (hf : ∀ n, f n ∈ Set.Icc a c) (n : ℕ) :
    |upperValue f - f n| ≤ fluctuation f n := by
  have hl : f n - fluctuation f n ≤ upperValue f := by
    refine le_ciInf fun m => ?_
    have h := (abs_le.mp (fluctuation_least hf n m)).1
    rw [Nat.add_comm n m] at h
    exact (show f n - fluctuation f n ≤ f (m + n) by linarith only [h]).trans
      (le_ciSup (tail_bdd hf m) n)
  have hu : upperValue f ≤ f n + fluctuation f n := by
    refine (ciInf_le (upper_bdd hf) n).trans (ciSup_le fun j => ?_)
    linarith only [(abs_le.mp (fluctuation_least hf n j)).2]
  rw [abs_le]
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

private theorem tendsto_upperValue (hf : ∀ n, f n ∈ Set.Icc a c)
    (hz : (⨅ n, fluctuation f n) = 0) :
    Tendsto f atTop (𝓝 (upperValue f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ : ∃ n, fluctuation f n < ε / 2 := by
    by_contra h
    have he : ε / 2 ≤ ⨅ n, fluctuation f n :=
      le_ciInf fun i => le_of_not_gt fun hi => h ⟨i,hi⟩
    rw [hz] at he
    exact (not_le_of_gt (half_pos hε)) he
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  have h₁ := fluctuation_least hf n j
  have h₂ := upperValue_error hf n
  have htri := dist_triangle (f (n + j)) (f n) (upperValue f)
  rw [dist_comm (f n) (upperValue f)] at htri
  simp only [Real.dist_eq] at htri
  rw [Real.dist_eq]
  linarith only [hn, h₁, h₂, htri]

end ScalarLimits

section SummableErrors

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a c : ℝ}
  {f : ℕ → X → ℝ}

private theorem fluctuation_integrable
    (hm : ∀ n, Measurable (f n)) (hv : ∀ x n, f n x ∈ Set.Icc a c)
    {w : X → ℝ} (hw : Integrable w μ) (hb : ∀ x n, |f n x| ≤ w x) (n : ℕ) :
    Integrable (fun x => fluctuation (fun j => f j x) n) μ := by
  have hc : Measurable (fun x => fluctuation (fun j => f j x) n) :=
    natSup_measurable (fun j x => |f (n + j) x - f n x|)
      (fun j => by
        have hd : Measurable (fun x => f (n + j) x - f n x) :=
          (hm (n + j)).sub (hm n)
        exact (show Continuous (fun z : ℝ => |z|) from continuous_id.abs).measurable.comp hd)
      (fun x => fluctuation_bdd (hv x) n)
  refine (hw.const_mul 2).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hp := (abs_nonneg _).trans (fluctuation_least (hv x) n 0)
  change ‖fluctuation (fun j => f j x) n‖ ≤ 2 * w x
  rw [Real.norm_eq_abs, abs_of_nonneg hp, two_mul]
  refine ciSup_le fun j => ?_
  have h := norm_sub_le (f (n + j) x) (f n x)
  simp only [Real.norm_eq_abs] at h
  exact h.trans (add_le_add (hb x _) (hb x _))

set_option maxHeartbeats 900000 in
/-- Bound the entire tail oscillation by the geometric sum of consecutive
L¹ errors. Truncating the finite variation sums by the oscillation itself
provides an integrable majorant for dominated convergence. -/
private theorem fluctuation_integral (hf : ∀ n, Integrable (f n) μ)
    (hv : ∀ x n, f n x ∈ Set.Icc a c) (n : ℕ)
    (ho : Integrable (fun x => fluctuation (fun j => f j x) n) μ)
    (hstep : ∀ i ≥ n, (∫ x, |f (i + 1) x - f i x| ∂μ) ≤ (1 / 2 : ℝ) ^ i) :
    (∫ x, fluctuation (fun j => f j x) n ∂μ) ≤ 2 * (1 / 2 : ℝ) ^ n := by
  let O := fun x => fluctuation (fun j => f j x) n
  let g := fun (j : ℕ) (x : X) => |f (n + j + 1) x - f (n + j) x|
  let S := fun (m : ℕ) (x : X) => ∑ j ∈ Finset.range m, g j x
  have hg (j : ℕ) : Integrable (g j) μ := by
    simpa only [g, Real.norm_eq_abs, Pi.sub_apply] using
      ((hf (n + j + 1)).sub (hf (n + j))).norm
  have hS (m : ℕ) : Integrable (S m) μ ∧
      (∫ x, S m x ∂μ) ≤ 2 * (1 / 2 : ℝ) ^ n - 2 * (1 / 2 : ℝ) ^ (n + m) := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have he : S (m + 1) = fun x => S m x + g m x := by
        funext x
        unfold S
        rw [Finset.sum_range_succ]
      rw [he]
      refine ⟨ih.1.add (hg m), ?_⟩
      change (∫ x, S m x + g m x ∂μ) ≤
        2 * (1 / 2 : ℝ) ^ n - 2 * (1 / 2 : ℝ) ^ (n + m.succ)
      rw [integral_add ih.1 (hg m), Nat.add_succ, pow_succ]
      have hh : (∫ x, g m x ∂μ) ≤ (1 / 2 : ℝ) ^ (n + m) :=
        hstep (n + m) (Nat.le_add_right _ _)
      linarith only [ih.2, hh]
  have htel (x : X) (m : ℕ) : |f (n + m) x - f n x| ≤ S m x := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have hh := dist_triangle (f (n + m + 1) x) (f (n + m) x) (f n x)
      simp only [Real.dist_eq] at hh
      rw [Nat.add_succ]
      unfold S
      rw [Finset.sum_range_succ, add_comm _ (g m x)]
      exact hh.trans (add_le_add le_rfl ih)
  have hmono (x : X) : Monotone (fun m => S m x) := by
    refine monotone_nat_of_le_succ fun m => ?_
    change S m x ≤ S (m + 1) x
    unfold S
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (abs_nonneg _)
  let P := fun m x => min (S m x) (O x)
  have hp (m : ℕ) (x : X) : 0 ≤ P m x :=
    le_min ((abs_nonneg _).trans (htel x m))
      ((abs_nonneg _).trans (fluctuation_least (hv x) n 0))
  have hd (m : ℕ) : ∀ᵐ x ∂μ, ‖P m x‖ ≤ O x := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hp m x)]
    exact min_le_right _ _
  have hi (m : ℕ) : Integrable (P m) μ := by
    have hsum := (hS m).1.add ho
    have hdiff := ((hS m).1.sub ho).norm
    refine ((hsum.sub hdiff).const_mul (1 / 2 : ℝ)).congr
      (Eventually.of_forall fun x => ?_)
    change 1 / 2 * (S m x + O x - ‖S m x - O x‖) = min (S m x) (O x)
    rw [Real.norm_eq_abs]
    rcases le_total (S m x) (O x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hlim (x : X) : Tendsto (fun m => P m x) atTop (𝓝 (O x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨j, hj⟩ : ∃ j : ℕ, O x - ε < |f (n + j) x - f n x| := by
      by_contra h
      have hh : O x ≤ O x - ε :=
        ciSup_le fun j => le_of_not_gt fun hj => h ⟨j,hj⟩
      linarith only [hh, hε]
    filter_upwards [eventually_ge_atTop j] with m hm
    have hl : O x - ε < P m x :=
      lt_min (hj.trans_le ((htel x j).trans (hmono x hm))) (sub_lt_self _ hε)
    have hu : P m x ≤ O x := min_le_right _ _
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hl], by linarith only [hu, hε]⟩
  have hl : Tendsto (fun m => ∫ x, P m x ∂μ) atTop (𝓝 (∫ x, O x ∂μ)) :=
    tendsto_integral_of_dominated_convergence O (fun m => (hi m).aestronglyMeasurable)
      ho hd (Eventually.of_forall hlim)
  apply le_of_tendsto hl
  refine Eventually.of_forall fun m => ?_
  refine (integral_mono (hi m) (hS m).1 (fun x => min_le_left _ _)).trans ?_
  exact (hS m).2.trans (sub_le_self _ (mul_nonneg zero_le_two
    (pow_nonneg (half_pos zero_lt_one).le _)))

private theorem geometric_zero :
    Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (half_pos zero_lt_one).le (half_lt_self zero_lt_one)
  simpa only [mul_zero] using h.const_mul (2 : ℝ)

set_option maxHeartbeats 700000 in
private theorem fast_limit (hf : ∀ n, Integrable (f n) μ) (hm : ∀ n, Measurable (f n))
    (hv : ∀ x n, f n x ∈ Set.Icc a c)
    {w : X → ℝ} (hw : Integrable w μ) (hb : ∀ x n, |f n x| ≤ w x)
    {m : ℕ} (hstep : ∀ i ≥ m, (∫ x, |f (i + 1) x - f i x| ∂μ) ≤ (1 / 2 : ℝ) ^ i) :
    let v := fun x => upperValue (fun n => f n x)
    Integrable v μ ∧ (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (v x))) ∧
      ∀ n ≥ m, (∫ x, |v x - f n x| ∂μ) ≤ 2 * (1 / 2 : ℝ) ^ n := by
  let v := fun x => upperValue (fun n => f n x)
  let O := fun n x => fluctuation (fun i => f i x) n
  have hi (n : ℕ) : Integrable (O n) μ := fluctuation_integrable hm hv hw hb n
  have hp (x : X) (n : ℕ) : 0 ≤ O n x :=
    (abs_nonneg _).trans (fluctuation_least (hv x) n 0)
  have hO (n : ℕ) (hn : m ≤ n) : (∫ x, O n x ∂μ) ≤ 2 * (1 / 2 : ℝ) ^ n :=
    fluctuation_integral hf hv n (hi n) (fun i h => hstep i (hn.trans h))
  let L := fun x => ⨅ n, O n x
  have hlow (x : X) : 0 ≤ L x := le_ciInf (hp x)
  have hle (n : ℕ) (x : X) : L x ≤ O n x := by
    refine ciInf_le ?_ n
    refine ⟨0, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact hp x i
  have hmeas (n : ℕ) : Measurable (O n) :=
    natSup_measurable (fun j x => |f (n + j) x - f n x|)
      (fun j => by
        have hd : Measurable (fun x => f (n + j) x - f n x) :=
          (hm (n + j)).sub (hm n)
        exact (show Continuous (fun z : ℝ => |z|) from continuous_id.abs).measurable.comp hd)
      (fun x => fluctuation_bdd (hv x) n)
  have hL : Integrable L μ := by
    have hl : Measurable L := by
      refine natInf_measurable O hmeas fun x => ?_
      refine ⟨0, ?_⟩
      rintro _ ⟨i,rfl⟩
      exact hp x i
    refine (hi 0).mono' hl.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hlow x)]
    exact hle 0 x
  have hz : (∫ x, L x ∂μ) = 0 := by
    refine le_antisymm (ge_of_tendsto geometric_zero ?_) (integral_nonneg hlow)
    exact (eventually_ge_atTop m).mono fun n hn =>
      (integral_mono hL (hi n) (hle n)).trans (hO n hn)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hlow) hL).mp hz
  refine ⟨?_, hzero.mono fun x hx => tendsto_upperValue (hv x) hx, ?_⟩
  · refine ((hi 0).add hw).mono' (upperValue_measurable f hm hv).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    change ‖v x‖ ≤ O 0 x + w x
    rw [Real.norm_eq_abs]
    have h := abs_add_le (v x - f 0 x) (f 0 x)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (upperValue_error (hv x) 0) (hb x 0))
  · intro n hn
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
      (hi n) ?_).trans (hO n hn)
    exact Eventually.of_forall fun x => upperValue_error (hv x) n

end SummableErrors

section StripLimit

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X]
  {μ : Measure X} {a c R B T : ℝ} {δ : ℕ → ℝ} {V : ℕ → ℝ → X → ℝ}
  {v : ℝ → X → ℝ}

private theorem l1_triangle {f g h : X → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) :
    gap μ f h ≤ gap μ f g + gap μ g h := by
  have hfg : Integrable (fun x => |f x - g x|) μ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hf.sub hg).norm
  have hgh : Integrable (fun x => |g x - h x|) μ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hg.sub hh).norm
  unfold gap
  rw [← integral_add hfg hgh]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
    (hfg.add hgh) (Eventually.of_forall fun x => ?_)
  simpa only [Real.dist_eq] using dist_triangle (f x) (g x) (h x)

private theorem gap_restrict_le {f g : X → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) {S : Set X} (hS : MeasurableSet S) :
    (∫ x in S, |f x - g x| ∂μ) ≤ gap μ f g := by
  have hi : Integrable (fun x => |f x - g x|) μ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hf.sub hg).norm
  rw [← integral_indicator hS]
  refine integral_mono (hi.indicator hS) hi fun x => ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    exact abs_nonneg _

private theorem Strip.limit_lipschitz (hs : Strip μ a c R T B δ V)
    (hm : SpatialVolume μ) (hδ : Tendsto δ atTop (𝓝 0))
    (hv : ∀ t, 0 ≤ t → Integrable (v t) μ)
    (herr : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (n : ℝ),
      gap μ (v t) (V n t) ≤ 2 * (1 / 2 : ℝ) ^ n)
    {t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hu : s ∈ Set.Icc 0 T) :
    gap μ (v t) (v s) ≤ B * dist t s := by
  let E := fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n
  have hlim : Tendsto (fun n => E n + (B * (dist t s + δ n) + E n)) atTop
      (𝓝 (B * dist t s)) := by
    have h := geometric_zero.add (((hδ.const_add (dist t s)).const_mul B).add geometric_zero)
    simpa only [E, add_zero, zero_add] using h
  apply ge_of_tendsto hlim
  obtain ⟨k, hk⟩ := exists_nat_gt T
  filter_upwards [eventually_ge_atTop k] with n hn
  have hT : T ≤ (n : ℝ) := hk.le.trans (Nat.cast_le.mpr hn)
  have hti := hm.integrable (hs.slice n t ht).cont (hs.slice n t ht).zero
  have hsi := hm.integrable (hs.slice n s hu).cont (hs.slice n s hu).zero
  have ht' := herr n t ⟨ht.1, ht.2.trans hT⟩
  have hu' := herr n s ⟨hu.1, hu.2.trans hT⟩
  rw [gap_comm] at hu'
  exact (l1_triangle (hv t ht.1) hti (hv s hu.1)).trans (add_le_add ht'
    ((l1_triangle hti hsi (hv s hu.1)).trans (add_le_add (hs.time n t ht s hu) hu')))

private theorem time_of_strip_lipschitz (hv : ∀ t, 0 ≤ t → Integrable (v t) μ)
    (hl : ∀ T : ℝ, 0 ≤ T → ∃ B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      gap μ (v t) (v s) ≤ B * dist t s) :
    TimeContinuousLocalL1 μ v := by
  refine ⟨fun t ht _ => (hv t ht).integrableOn, ?_⟩
  intro t ht n
  have ht' : t < t + 1 := by linarith
  obtain ⟨B, hB⟩ := hl (t + 1) (ht.trans ht'.le)
  have hc : Continuous (fun s : ℝ => B * dist s t) :=
    continuous_const.mul (continuous_id.dist continuous_const)
  have hlim : Tendsto (fun s : ℝ => B * dist s t) (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => B * dist s t) (𝓝 t) (𝓝 0) := by
      simpa only [dist_self, mul_zero] using hc.tendsto t
    exact h.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ s in 𝓝[Set.Ici (0 : ℝ)] t, s < t + 1 :=
    (show ∀ᶠ s in 𝓝 t, s < t + 1 from Iio_mem_nhds ht').filter_mono nhdsWithin_le_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hnear, hlim.eventually (Iio_mem_nhds hε)] with s hs hs' he
  let S := closedBall (0 : X) (n : ℝ)
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  have hp : 0 ≤ ∫ x in S, |v s x - v t x| ∂μ := integral_nonneg fun x => abs_nonneg _
  change dist (∫ x in S, |v s x - v t x| ∂μ) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact (gap_restrict_le (hv s hs) (hv t ht) hS).trans_lt
    ((hB s ⟨hs,hs'.le⟩ t ⟨ht,ht'.le⟩).trans_lt he)

/-- The same measurable representative has a spatial L¹ limit on every
slice, even though the exceptional spatial sets can depend on time. -/
structure SliceLimit (μ : Measure X) (a c : ℝ) (V : ℕ → ℝ → X → ℝ)
    (v : ℝ → X → ℝ) : Prop where
  measurable : Measurable (fun z : ℝ × X => v z.1 z.2)
  values : ∀ t x, v t x ∈ Set.Icc a c
  integrable : ∀ t, 0 ≤ t → Integrable (v t) μ
  time : TimeContinuousLocalL1 μ v
  pointwise : ∀ t, 0 ≤ t → ∀ᵐ x ∂μ, Tendsto (fun n => V n t x) atTop (𝓝 (v t x))
  error : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (n : ℝ),
    gap μ (v t) (V n t) ≤ 2 * (1 / 2 : ℝ) ^ n

set_option maxHeartbeats 850000 in
theorem Rapid.limit (hr : Rapid μ V) (hm : SpatialVolume μ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ T : ℝ, 0 ≤ T → ∃ R B : ℝ, Strip μ a c R T B δ V)
    (hmeas : ∀ n, Measurable (fun z : ℝ × X => V n z.1 z.2))
    (hval : ∀ t x n, V n t x ∈ Set.Icc a c) :
    ∃ v : ℝ → X → ℝ, SliceLimit μ a c V v := by
  let v := fun t x => upperValue (fun n => V n t x)
  have hf (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (m : ℝ)) :
      Integrable (v t) μ ∧ (∀ᵐ x ∂μ, Tendsto (fun n => V n t x) atTop (𝓝 (v t x))) ∧
        ∀ n ≥ m, gap μ (v t) (V n t) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    obtain ⟨R, B, h⟩ := hs m (Nat.cast_nonneg m)
    have hS (n : ℕ) := h.slice n t ht
    refine fast_limit (f := fun n => V n t)
      (fun n => hm.integrable (hS n).cont (hS n).zero)
      (fun n => (hS n).cont.measurable) (hval t)
      ((window_integrable hm R).const_mul (|a| + |c|)) (fun x n => (hS n).majorant x)
      (m := m) ?_
    intro i hi
    exact hr.close i (i + 1) (Nat.le_succ _) i le_rfl t
      ⟨ht.1, ht.2.trans (Nat.cast_le.mpr hi)⟩
  have hi (t : ℝ) (ht : 0 ≤ t) : Integrable (v t) μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => V n t x) atTop (𝓝 (v t x)) := by
    obtain ⟨m, h⟩ := exists_nat_gt t
    exact ⟨(hf m t ⟨ht,h.le⟩).1, (hf m t ⟨ht,h.le⟩).2.1⟩
  have herr (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (n : ℝ)) :
      gap μ (v t) (V n t) ≤ 2 * (1 / 2 : ℝ) ^ n := (hf n t ht).2.2 n le_rfl
  have hint := fun t ht => (hi t ht).1
  refine ⟨v, upperValue_measurable (fun n (z : ℝ × X) => V n z.1 z.2) hmeas
    (fun z => hval z.1 z.2), fun t x => upperValue_mem (hval t x), hint,
    time_of_strip_lipschitz hint ?_, fun t ht => (hi t ht).2, herr⟩
  intro T hT
  obtain ⟨R, B, h⟩ := hs T hT
  exact ⟨B, fun _ ht _ hu => h.limit_lipschitz hm hδ hint herr ht hu⟩

theorem UniformBounds.compactness {U : ℝ → ℕ → X → ℝ}
    (hu : UniformBounds μ (Set.Icc a c) R U) (hm : SpatialVolume μ)
    (hpos : ∀ r : ℝ, 0 < r → μ (ball (0 : X) r) ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (δ : ℕ → ℝ) (v : ℝ → X → ℝ),
      (∀ n, 0 < δ n ∧ δ n ≤ 1) ∧ Tendsto δ atTop (𝓝 0) ∧
      SliceLimit μ a c (fun n => sampled U ρ (δ n)) v := by
  let q := fun n : ℕ => (1 / 2 : ℝ) ^ n
  have hp : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  have hl : (1 / 2 : ℝ) < 1 := half_lt_self zero_lt_one
  have hq (n : ℕ) : 0 < q n ∧ q n ≤ 1 :=
    ⟨pow_pos hp n, pow_le_one₀ hp.le hl.le⟩
  have hlq : Tendsto q atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hl
  let W := fun n => sampled U ρ (q n)
  have hs : ∀ T : ℝ, 0 ≤ T → ∃ S B : ℝ, Strip μ a c S T B q W :=
    fun _ ht => hu.strip hρ hq ht
  obtain ⟨σ, hσ, hr⟩ := rapid_subsequence hm hpos hlq hs
  let δ := q ∘ σ
  have hδ : Tendsto δ atTop (𝓝 0) := hlq.comp hσ.tendsto_atTop
  have hb (n : ℕ) : 0 < δ n ∧ δ n ≤ 1 := hq (σ n)
  have hv (n i : ℕ) := hu.slices (δ n) (hb n).1 (hb n).2 i
  obtain ⟨v, hlim⟩ := hr.limit (a := a) (c := c) hm hδ (fun _ ht => hu.strip hρ hb ht)
    (fun n => sampled_measurable (U := U) hρ (hb n).1 (fun i => (hv n i).cont))
    (fun t x n => (hv n (layerIndex (ρ * δ n) t)).values x)
  exact ⟨δ, v, hb, hδ, hlim⟩

end StripLimit

section EmpiricalLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {d : ℕ} [NeZero d] {lo hi K L R : ℝ}
  {b : ℝ → ℝ → E → E} {s₀ : Law E → ℝ} {G : Law E → E → ℝ}

private theorem ball_volume_ne_zero (N : ℕ) (e : OrthonormalBasis (Fin d) ℝ E)
    (r : ℝ) (hr : 0 < r) :
    configurationLebesgue N e (ball (0 : Fin N → E) r) ≠ 0 := by
  have hc : Continuous (assemble (N := N) e) := by unfold assemble; fun_prop
  have hz : assemble (N := N) e 0 = 0 := by funext i; simp [assemble]
  let U := (assemble (N := N) e) ⁻¹' ball (0 : Fin N → E) r
  have hopen : IsOpen U := isOpen_ball.preimage hc
  have hne : U.Nonempty := by
    refine ⟨0, ?_⟩
    change assemble (N := N) e 0 ∈ ball (0 : Fin N → E) r
    rw [hz]
    exact mem_ball_self hr
  rw [configurationLebesgue, Measure.map_apply (assemble_measurable N e) measurableSet_ball]
  exact (hopen.measure_pos volume hne).ne'

set_option maxHeartbeats 850000 in
/-- For each empirical problem there is a single vanishing sequence of
meshes with a measurable, time-continuous limit and the original trace.
The coefficient in the sampling time is exactly the one in tick. -/
theorem empirical_compactness (N : ℕ) [NeZero N] (e : OrthonormalBasis (Fin d) ℝ E)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) :
    ∃ (a c : ℝ) (δ : ℕ → ℝ) (v : ℝ → (Fin N → E) → ℝ),
      (0 : ℝ) ∈ Set.Icc a c ∧ Set.Icc a c ⊆ Set.Ioo lo hi ∧
      (∀ n, 0 < δ n ∧ δ n ≤ 1) ∧ Tendsto δ atTop (𝓝 0) ∧
      SliceLimit (configurationLebesgue N e) a c
        (fun n => sampled (empiricalLayers N e s₀ b K)
          (2 / scale (Fin N × Fin d) K) (δ n)) v ∧
      ∀ᵐ X ∂configurationLebesgue N e, v 0 X = s₀ (Law.empirical X) := by
  obtain ⟨a, c, h0, hsub, h⟩ := empirical_bounds N e hI hs hb
  have hρ := div_pos zero_lt_two (scale_pos (Fin N × Fin d) hb.control.speed_nonneg)
  obtain ⟨δ, v, hd, hlim, hv⟩ := h.compactness (configuration_volume N e)
    (ball_volume_ne_zero N e) hρ
  refine ⟨a, c, δ, v, h0, hsub, hd, hlim, hv, ?_⟩
  refine (hv.pointwise 0 le_rfl).mono fun X hx => ?_
  simp only [sampled, layerIndex_zero] at hx
  have hc : Tendsto (fun _ : ℕ => s₀ (Law.empirical X)) atTop (𝓝 (v 0 X)) := hx
  exact tendsto_nhds_unique hc tendsto_const_nhds

end EmpiricalLimit

section TimeIntegral

private theorem step_integral {τ : ℝ} (hτ : 0 < τ) (f : ℕ → ℝ)
    (m : ℕ) (hz : ∀ j ≥ m, f j = 0) :
    Integrable (fun t => τ⁻¹ * f (layerIndex τ t)) positiveTime ∧
      (∫ t, τ⁻¹ * f (layerIndex τ t) ∂positiveTime) = ∑ j ∈ Finset.range m, f j := by
  let I := fun j : ℕ => Set.Ico ((j : ℝ) * τ) (((j : ℝ) + 1) * τ)
  let g := fun j => (I j).indicator (fun _ : ℝ => τ⁻¹ * f j)
  have hi (j : ℕ) : Integrable (g j) volume := by
    have hc : IntegrableOn (fun _ : ℝ => τ⁻¹ * f j)
        (Set.Icc ((j : ℝ) * τ) (((j : ℝ) + 1) * τ)) volume :=
      continuousOn_const.integrableOn_Icc
    have hi' : IntegrableOn (fun _ : ℝ => τ⁻¹ * f j) (I j) volume :=
      hc.mono_set (fun _ h => ⟨h.1,h.2.le⟩)
    exact (integrable_indicator_iff (show MeasurableSet (I j) from measurableSet_Ico)).mpr hi'
  have he (j : ℕ) : (∫ t, g j t) = f j := by
    unfold g I
    rw [integral_indicator measurableSet_Ico, setIntegral_const]
    change (volume (Set.Ico ((j : ℝ) * τ) (((j : ℝ) + 1) * τ))).toReal •
      (τ⁻¹ * f j) = f j
    rw [Real.volume_Ico, show ((j : ℝ) + 1) * τ - (j : ℝ) * τ = τ by ring,
      ENNReal.toReal_ofReal hτ.le, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
  have hs (k : ℕ) : Integrable (fun t => ∑ j ∈ Finset.range k, g j t) volume ∧
      (∫ t, ∑ j ∈ Finset.range k, g j t) = ∑ j ∈ Finset.range k, f j := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      refine ⟨ih.1.add (hi k), ?_⟩
      rw [integral_add ih.1 (hi k), ih.2, he]
  let F := fun t => τ⁻¹ * f (layerIndex τ t)
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [ae_iff]
    simp
  have hagree : (Set.Ioi (0 : ℝ)).indicator F =ᵐ[volume]
      (fun t => ∑ j ∈ Finset.range m, g j t) := by
    refine h0.mono fun t ht => ?_
    change (Set.Ioi (0 : ℝ)).indicator F t = ∑ j ∈ Finset.range m, g j t
    rcases lt_or_gt_of_ne ht with ht' | ht'
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from not_lt_of_ge ht'.le)]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnonneg := mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hτ.le
      exact Set.indicator_of_notMem (show t ∉ I j from fun h => not_le_of_gt ht'
        (hnonneg.trans h.1)) (fun _ : ℝ => τ⁻¹ * f j)
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht')]
      have hiff (j : ℕ) : layerIndex τ t = j ↔ t ∈ I j := by
        have h := layerIndex_iff hτ t j
        rw [max_eq_left ht'.le] at h
        exact h
      rw [Finset.sum_eq_single (layerIndex τ t)]
      · exact (Set.indicator_of_mem ((hiff _).mp rfl)
          (fun _ : ℝ => τ⁻¹ * f (layerIndex τ t))).symm
      · intro j _ hne
        exact Set.indicator_of_notMem (show t ∉ I j from fun h => hne ((hiff j).mpr h).symm)
          (fun _ : ℝ => τ⁻¹ * f j)
      · intro hn
        have hh : m ≤ layerIndex τ t := le_of_not_gt fun h => hn (Finset.mem_range.mpr h)
        unfold g
        rw [Set.indicator_of_mem ((hiff _).mp rfl), hz _ hh, mul_zero]
  have hi' := (hs m).1.congr hagree.symm
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp hi', ?_⟩
  change (∫ t in Set.Ioi (0 : ℝ), F t) = _
  rw [← integral_indicator measurableSet_Ioi, integral_congr_ae hagree, (hs m).2]

/-- The rates in both weak formulations, including the sign constraint
on their integrals and exact conservation in the signed mode. -/
structure TestedRate {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (mode : Bool) (M : ℝ) (D : ℝ → X → ℝ) : Prop where
  space : ∀ᵐ t ∂positiveTime, Integrable (D t) μ
  time : Integrable (fun t => ∫ x, D t x ∂μ) positiveTime
  inequality : 0 ≤ M + (∫ t, (∫ x, D t x ∂μ) ∂positiveTime)
  equality : mode = false → M + (∫ t, (∫ x, D t x ∂μ) ∂positiveTime) = 0

private theorem rate_of_sum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {τ M : ℝ} (hτ : 0 < τ) {mode : Bool} (D : ℕ → X → ℝ)
    (m : ℕ) (hz : ∀ n ≥ m, ∀ x, D n x = 0)
    (hi : ∀ n, Integrable (D n) μ)
    (hle : 0 ≤ M + (∑ n ∈ Finset.range m, ∫ x, D n x ∂μ))
    (heq : mode = false → M + (∑ n ∈ Finset.range m, ∫ x, D n x ∂μ) = 0) :
    TestedRate μ mode M (fun t x => τ⁻¹ * D (layerIndex τ t) x) := by
  let f := fun n => ∫ x, D n x ∂μ
  have hf (n : ℕ) (hn : m ≤ n) : f n = 0 := by simp only [f, hz n hn, integral_zero]
  obtain ⟨ht, he⟩ := step_integral hτ f m hf
  have he' : (∫ t, (∫ x, τ⁻¹ * D (layerIndex τ t) x ∂μ) ∂positiveTime) =
      ∑ j ∈ Finset.range m, f j := by
    simpa only [f, integral_const_mul] using he
  refine ⟨Eventually.of_forall fun t => (hi (layerIndex τ t)).const_mul τ⁻¹, ?_, ?_, ?_⟩
  · simpa only [integral_const_mul, f] using ht
  · change 0 ≤ M + (∫ t, (∫ x, τ⁻¹ * D (layerIndex τ t) x ∂μ) ∂positiveTime)
    rw [he']
    exact hle
  · change mode = false → M + (∫ t, (∫ x, τ⁻¹ * D (layerIndex τ t) x ∂μ) ∂positiveTime) = 0
    rw [he']
    exact heq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {d : ℕ} [NeZero d] {lo hi K L R δ k : ℝ}
  {b : ℝ → ℝ → E → E} {s₀ : Law E → ℝ} {G : Law E → E → ℝ}

/-- Piecewise constant in time. Each multiplier at the incoming end
of a layer is evaluated at the shifted receiving position. -/
def empiricalRate (N : ℕ) [NeZero N] (e : OrthonormalBasis (Fin d) ℝ E)
    (s₀ : Law E → ℝ) (b : ℝ → ℝ → E → E) (K δ k : ℝ) (mode : Bool)
    (φ : ℝ → (Fin N → E) → ℝ) (t : ℝ) (X : Fin N → E) : ℝ :=
  let τ := tick N d K δ
  let n := layerIndex τ t
  let u := empiricalLayers N e s₀ b K δ n
  τ⁻¹ * increment mode k (weights N e b K δ n) (offset e δ) u
    (φ ((n : ℝ) * τ)) (φ (((n + 1 : ℕ) : ℝ) * τ)) X

set_option maxHeartbeats 1000000 in
theorem empirical_rate_law (N : ℕ) [NeZero N] (e : OrthonormalBasis (Fin d) ℝ E)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hk : k ∈ Set.Ioo lo hi) (mode : Bool)
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ)
    (hn : mode = true → ∀ t, 0 ≤ t → ∀ X, 0 ≤ φ t X) :
    TestedRate (configurationLebesgue N e) mode
      (levelMass (configurationLebesgue N e) mode k (fun X => s₀ (Law.empirical X)) (φ 0))
      (empiricalRate N e s₀ b K δ k mode φ) := by
  let τ := tick N d K δ
  let ψ := fun n : ℕ => φ ((n : ℝ) * τ)
  let U := empiricalLayers N e s₀ b K δ
  let D := fun n => increment mode k (weights N e b K δ n) (offset e δ)
    (U n) (ψ n) (ψ (n + 1))
  have hτ : 0 < τ := tick_pos N d hb.control.speed_nonneg hδ
  obtain ⟨m, hm⟩ := empirical_tested_sum N e hI hs hb hδ h1 hk mode hφ hn
  obtain ⟨A, _, hout⟩ := hφ.2
  obtain ⟨j, hj⟩ := exists_nat_gt (A / τ)
  let l := max m j
  have hz (n : ℕ) (hn' : l ≤ n) (X : Fin N → E) : ψ n X = 0 := by
    have hjn : j ≤ n := (le_max_right _ _).trans hn'
    have hle : A ≤ (n : ℝ) * τ :=
      ((div_lt_iff₀ hτ).mp (hj.trans_le (Nat.cast_le.mpr hjn))).le
    exact hout _ (mul_nonneg (Nat.cast_nonneg _) hτ.le) X (Or.inl hle)
  have hzero (n : ℕ) (hn' : l ≤ n) (X : Fin N → E) : D n X = 0 := by
    simp [D, increment, pullback, hz n hn', hz (n + 1) (hn'.trans (Nat.le_succ n))]
  obtain ⟨hi, hle, heq⟩ := hm l (le_max_left _ _)
  exact rate_of_sum (configurationLebesgue N e) hτ D l hzero hi hle heq

end TimeIntegral

section RateLimit

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem dominated_rate_limit {D : ℕ → X → ℝ} {d W : X → ℝ}
    (hi : ∀ n, Integrable (D n) μ) (hw : Integrable W μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |D n x| ≤ W x)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun n => D n x) atTop (𝓝 (d x))) :
    Integrable d μ ∧
      Tendsto (fun n => ∫ x, D n x ∂μ) atTop (𝓝 (∫ x, d x ∂μ)) := by
  have hmeas (n : ℕ) := (hi n).aestronglyMeasurable
  have hm : AEStronglyMeasurable d μ := by
    first
    | exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) hmeas hc
    | exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
        (Eventually.of_forall hmeas) hc
    | exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) D hmeas hc
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖D n x‖ ≤ W x := by
    simpa only [Real.norm_eq_abs] using hb n
  refine ⟨hw.mono' hm ?_, tendsto_integral_of_dominated_convergence W hmeas hw hdom hc⟩
  filter_upwards [ae_all_iff.mpr hdom, hc] with x hx ht
  exact le_of_tendsto ht.norm (Eventually.of_forall hx)

/-- Nested dominated convergence preserves both the exact tested balance
and the tested entropy inequalities. A common majorant only needs to
have integrable spatial sections and an integrable spatial integral. -/
theorem TestedRate.of_limit {mode : Bool} {M : ℝ} {D : ℕ → ℝ → X → ℝ}
    {d : ℝ → X → ℝ} (h : ∀ n, TestedRate μ mode M (D n))
    (W : ℝ → X → ℝ)
    (hw : ∀ᵐ t ∂positiveTime, Integrable (W t) μ)
    (ht : Integrable (fun t => ∫ x, W t x ∂μ) positiveTime)
    (hb : ∀ n, ∀ᵐ t ∂positiveTime, ∀ x, |D n t x| ≤ W t x)
    (hc : ∀ᵐ t ∂positiveTime, ∀ᵐ x ∂μ,
      Tendsto (fun n => D n t x) atTop (𝓝 (d t x))) :
    TestedRate μ mode M d := by
  have hx : ∀ᵐ t ∂positiveTime, Integrable (d t) μ ∧
      Tendsto (fun n => ∫ x, D n t x ∂μ) atTop (𝓝 (∫ x, d t x ∂μ)) := by
    filter_upwards [hw, hc, ae_all_iff.mpr hb, ae_all_iff.mpr (fun n => (h n).space)]
      with t hwt hct hbt hit
    exact dominated_rate_limit (D := fun n => D n t) hit hwt
      (fun n => Eventually.of_forall (hbt n)) hct
  have hb' (n : ℕ) : ∀ᵐ t ∂positiveTime,
      |∫ x, D n t x ∂μ| ≤ ∫ x, W t x ∂μ :=
    (hw.and (hb n)).mono fun t h' => abs_integral_of_bound (f := D n t) h'.1 h'.2
  obtain ⟨hi, hl⟩ := dominated_rate_limit (D := fun n t => ∫ x, D n t x ∂μ)
    (d := fun t => ∫ x, d t x ∂μ) (fun n => (h n).time) ht hb' (hx.mono fun _ h' => h'.2)
  have htot := hl.const_add M
  have hp := ge_of_tendsto htot (Eventually.of_forall fun n => (h n).inequality)
  refine ⟨hx.mono (fun _ h' => h'.1), hi, hp, ?_⟩
  intro he
  exact le_antisymm (le_of_tendsto htot
    (Eventually.of_forall fun n => ((h n).equality he).le)) hp

end RateLimit

end FluxScheme

end

end FE260



namespace FE260

noncomputable section

open Filter Metric
open scoped Topology ENNReal Classical

namespace FluxScheme
namespace Consistency

set_option maxHeartbeats 850000

section Secants

/-- A real secant differs from a proposed derivative by at most the
uniform error in that derivative on the segment. -/
private theorem secant_error {f g : ℝ → ℝ} {h A M : ℝ} (hh : 0 < h)
    (hd : ∀ s, HasDerivAt f (g s) s)
    (hb : ∀ s ∈ Set.Icc 0 h, |g s - A| ≤ M) :
    |(f h - f 0) / h - A| ≤ M := by
  let F := fun s => f s - s * A
  have hF (s : ℝ) : HasDerivAt F (g s - A) s := by
    have hl := (hasDerivAt_id' s).mul_const A
    simp only [one_mul] at hl
    exact (hd s).sub hl
  have hd' : ∀ s ∈ Set.Icc 0 h,
      HasDerivWithinAt F (g s - A) (Set.Icc 0 h) s :=
    fun s _ => (hF s).hasDerivWithinAt
  have hb' : ∀ s ∈ Set.Icc 0 h, ‖g s - A‖ ≤ M := by
    simpa only [Real.norm_eq_abs] using hb
  have hm := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd' hb' (show (0 : ℝ) ∈ Set.Icc 0 h from ⟨le_rfl, hh.le⟩)
      (show h ∈ Set.Icc 0 h from ⟨hh.le, le_rfl⟩)
  have he : |F h - F 0| ≤ M * |h - 0| := by
    simpa only [Real.norm_eq_abs, abs_sub_comm] using hm
  simp only [F, zero_mul, sub_zero, abs_of_pos hh] at he
  have hid : ((f h - f 0) / h - A) * h = f h - h * A - f 0 := by
    rw [sub_mul, div_mul_cancel₀ _ hh.ne']
    ring
  apply le_of_mul_le_mul_right _ hh
  calc
    |(f h - f 0) / h - A| * h = |((f h - f 0) / h - A) * h| := by
      rw [abs_mul, abs_of_pos hh]
    _ ≤ M * h := by rw [hid]; exact he

/-- To pass to the limit in moving secants, compare them first with a
fixed short secant. This avoids differentiating in the time parameter. -/
private theorem varying_secants {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hlim : Tendsto δ atTop (𝓝 0))
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {D : ℕ → ℝ} {d M : ℝ}
    (hM : 0 ≤ M)
    (hF : ∀ n h, 0 < h → |F n h - D n| ≤ M * h)
    (hG : ∀ h, 0 < h → |G h - d| ≤ M * h)
    (hc : ∀ h, 0 < h → Tendsto (fun n => F n h) atTop (𝓝 (G h))) :
    Tendsto (fun n => F n (δ n)) atTop (𝓝 d) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h4 : 0 < ε / 4 := by linarith only [hε]
  obtain ⟨r, hr, _, hsmall⟩ := small_width hM h4
  filter_upwards [hlim.eventually (Iio_mem_nhds hr),
    Metric.tendsto_nhds.mp (hc r hr) _ h4] with n hn he
  have h₁ := (hF n (δ n) (hδ n)).trans (mul_le_mul_of_nonneg_left hn.le hM)
  have h₂ := hF n r hr
  have h₃ := hG r hr
  rw [Real.dist_eq] at he
  have h₁' := abs_le.mp h₁
  have h₂' := abs_le.mp h₂
  have h₃' := abs_le.mp h₃
  have he' := abs_lt.mp he
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hsmall, h₁'.1, h₁'.2, h₂'.1, h₂'.2,
    h₃'.1, h₃'.2, he'.1, he'.2]

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem affine_line_deriv {f : X → Y} (hf : Differentiable ℝ f)
    (x w : X) (s : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • w)) (fderiv ℝ f (x + s • w) w) s := by
  have hl : HasDerivAt (fun r : ℝ => x + r • w) w s := by
    rw [hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun _ : ℝ => w) (𝓝[≠] s) (𝓝 w) := tendsto_const_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change r ≠ s at hr
    change w = (r - s)⁻¹ • (x + r • w - (x + s • w))
    have he : x + r • w - (x + s • w) = r • w - s • w := by abel
    rw [he, ← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hr), one_smul]
  exact (hf (x + s • w)).hasFDerivAt.comp_hasDerivAt s hl

/-- Difference quotients of a C¹ test at moving base points. -/
private theorem test_secants {f : X → ℝ} (hf : ContDiff ℝ 1 f)
    {x : X} {z : ℕ → X} (hz : Tendsto z atTop (𝓝 x)) (w : X)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hl : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (f (z n + δ n • w) - f (z n)) / δ n) atTop
      (𝓝 (fderiv ℝ f x w)) := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hc : Continuous (fun y => fderiv ℝ f y w) := by fun_prop
  have hsmall : Tendsto (fun n => δ n * ‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hl.mul_const ‖w‖
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : ∀ᶠ y in 𝓝 x, dist (fderiv ℝ f y w) (fderiv ℝ f x w) < ε / 2 :=
    Metric.tendsto_nhds.mp (hc.tendsto x) _ (half_pos hε)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hh
  filter_upwards [Metric.tendsto_nhds.mp hz _ (half_pos hr),
    hsmall.eventually (Iio_mem_nhds (half_pos hr))] with n hn hn'
  have hnear (s : ℝ) (hs : s ∈ Set.Icc 0 (δ n)) :
      |fderiv ℝ f (z n + s • w) w - fderiv ℝ f x w| ≤ ε / 2 := by
    have hdist : dist (z n + s • w) (z n) ≤ δ n * ‖w‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
    have hmem : z n + s • w ∈ ball x r := by
      rw [mem_ball]
      linarith only [hdist, hn, hn', dist_triangle (z n + s • w) (z n) x]
    have hh' : dist (fderiv ℝ f (z n + s • w) w) (fderiv ℝ f x w) < ε / 2 := hb hmem
    rw [Real.dist_eq] at hh'
    exact hh'.le
  have he := secant_error (f := fun s => f (z n + s • w))
    (g := fun s => fderiv ℝ f (z n + s • w) w) (hδ n)
    (affine_line_deriv hd (z n) w) hnear
  simp only [zero_smul, add_zero] at he
  rw [Real.dist_eq]
  exact he.trans_lt (half_lt_self hε)

private def joint (φ : ℝ → X → ℝ) (z : ℝ × X) : ℝ := φ z.1 z.2

private theorem time_partial {φ : ℝ → X → ℝ} (hφ : ContDiff ℝ 1 (joint φ))
    (t : ℝ) (x : X) :
    deriv (fun s => φ s x) t = fderiv ℝ (joint φ) (t,x) (1,0) := by
  have h := affine_line_deriv (hφ.differentiable one_ne_zero)
    ((0 : ℝ),x) ((1 : ℝ),(0 : X)) t
  have he (s : ℝ) : ((0 : ℝ),x) + s • ((1 : ℝ),(0 : X)) = (s,x) := by
    apply Prod.ext
    · change 0 + s * 1 = s
      ring
    · change x + s • (0 : X) = x
      rw [smul_zero, add_zero]
  simp only [he] at h
  exact h.deriv

private theorem space_partial {φ : ℝ → X → ℝ} (hφ : ContDiff ℝ 1 (joint φ))
    (t : ℝ) (x q : X) :
    deriv (fun s : ℝ => φ t (x + s • q)) 0 = fderiv ℝ (joint φ) (t,x) (0,q) := by
  have h := affine_line_deriv (hφ.differentiable one_ne_zero) (t,x) ((0 : ℝ),q) 0
  have he (s : ℝ) : (t,x) + s • ((0 : ℝ),q) = (t,x + s • q) := by
    apply Prod.ext
    · change t + s * 0 = t
      ring
    · rfl
  simp only [he, zero_smul, add_zero] at h
  exact h.deriv

private theorem integrand_sub {φ : ℝ → X → ℝ} (hφ : ContDiff ℝ 1 (joint φ))
    (t : ℝ) (x : X) (a k : ℝ) (q p : X) (s r : ℝ) :
    entropyIntegrand φ t x a q s - entropyIntegrand φ t x k p r =
      entropyIntegrand φ t x (a - k) (q - p) (s - r) := by
  have he : ((0 : ℝ),q - p) = ((0 : ℝ),q) - ((0 : ℝ),p) := by
    apply Prod.ext
    · change (0 : ℝ) = 0 - 0
      ring
    · rfl
  unfold entropyIntegrand
  rw [space_partial hφ, space_partial hφ, space_partial hφ, he, map_sub]
  ring

end Secants

section PrimitiveSecants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {d N : ℕ} {lo hi K L : ℝ}
  {e : OrthonormalBasis (Fin d) ℝ E} {b : ℝ → ℝ → E → E}

private theorem projected_line {f : E → E} (hf : Differentiable ℝ f)
    (y v w : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => inner ℝ v (f (y + r • w)))
      (inner ℝ v (fderiv ℝ f (y + s • w) w)) s := by
  let P : E →L[ℝ] ℝ := innerSL ℝ v
  have hd := affine_line_deriv hf y w s
  rw [hasDerivAt_iff_tendsto_slope]
  have ht := (P.continuous.tendsto (fderiv ℝ f (y + s • w) w)).comp
    (hasDerivAt_iff_tendsto_slope.mp hd)
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  change P ((r - s)⁻¹ • (f (y + r • w) - f (y + s • w))) =
    (r - s)⁻¹ • (P (f (y + r • w)) - P (f (y + s • w)))
  rw [map_smul, map_sub]

/-- The Hessian of the primitive controls the linearization error in
each spatial coordinate, uniformly in time and the frozen level. -/
private theorem projected_error {f : E → E} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (fderiv ℝ f)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M)
    (y v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {h : ℝ} (hh : 0 < h) :
    |(inner ℝ v (f (y + h • w)) - inner ℝ v (f y)) / h -
      inner ℝ v (fderiv ℝ f y w)| ≤ M * h := by
  have he (s : ℝ) (hs : s ∈ Set.Icc 0 h) :
      |inner ℝ v (fderiv ℝ f (y + s • w) w) - inner ℝ v (fderiv ℝ f y w)| ≤ M * h := by
    have hm := (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) (fun z _ => hbound z)
      (Set.mem_univ y) (Set.mem_univ (y + s • w))
    have hl : ‖fderiv ℝ f (y + s • w) - fderiv ℝ f y‖ ≤ M * ‖y + s • w - y‖ := by
      simpa only [norm_sub_rev] using hm
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1,
      hw, mul_one] at hl
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, one_mul]
    change ‖(fderiv ℝ f (y + s • w) - fderiv ℝ f y) w‖ ≤ M * h
    refine ((fderiv ℝ f (y + s • w) - fderiv ℝ f y).le_opNorm w).trans ?_
    rw [hw, mul_one]
    exact hl.trans (mul_le_mul_of_nonneg_left hs.2 hM)
  have h := secant_error hh (projected_line hf y v w) he
  simpa only [zero_smul, add_zero] using h

/-- Only continuity of b is used for convergence in its time parameter.
The integration interval in the scalar argument is fixed here. -/
private theorem primitive_time (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {t a : ℝ} (ht : 0 ≤ t) (ha : a ∈ Set.Ioo lo hi) (y : E)
    {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) (htend : Tendsto l atTop (𝓝 t)) :
    Tendsto (fun n => velocityPrimitive b (l n) a y) atTop
      (𝓝 (velocityPrimitive b t a y)) := by
  let D := Set.Icc (0 : ℝ) (t + 1) ×ˢ Set.uIcc (0 : ℝ) a
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hf : ContinuousOn (fun z : ℝ × ℝ => b z.1 z.2 y) D := by
    have hc : Continuous (fun z : ℝ × ℝ => (z.1,z.2,y)) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    exact hb.continuous.comp hc.continuousOn
      (fun _ hz => ⟨hz.1.1, open_interval_segment hI ha hz.2⟩)
  have hi (s : ℝ) (hs : 0 ≤ s) :
      IntervalIntegrable (fun r => b s r y) volume (0 : ℝ) a :=
    ((hb.control.levels s hs y).mono (open_interval_segment hI ha)).intervalIntegrable
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η, hη, _, hsmall⟩ := small_width (abs_nonneg a) hε
  obtain ⟨r, hr, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp (hD.uniformContinuousOn_of_continuous hf) η hη
  have ht1 : t < t + 1 := by linarith
  filter_upwards [htend.eventually (Iio_mem_nhds ht1),
    Metric.tendsto_nhds.mp htend _ hr] with n hn hn'
  have he (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) a) : ‖b (l n) u y - b t u y‖ ≤ η := by
    have hd : dist (l n,u) (t,u) < r := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hn' hr
    have h := hclose (l n,u) (show (l n,u) ∈ D from ⟨⟨hl n,hn.le⟩,hu⟩)
      (t,u) (show (t,u) ∈ D from ⟨⟨ht,ht1.le⟩,hu⟩) hd
    rw [← dist_eq_norm]
    exact h.le
  rw [dist_eq_norm, velocityPrimitive, velocityPrimitive,
    ← intervalIntegral.integral_sub (hi (l n) (hl n)) (hi t ht)]
  have h := norm_interval_from_zero (fun u => b (l n) u y - b t u y) he
  exact h.trans_lt (by rwa [mul_comm])

private theorem component_limit (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {t a : ℝ} (ht : 0 ≤ t) (ha : a ∈ Set.Ioo lo hi)
    {l z : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) (hz : ∀ n, z n ∈ Set.Ioo lo hi)
    (htend : Tendsto l atTop (𝓝 t)) (hstate : Tendsto z atTop (𝓝 a))
    (j : Fin N × Fin d) (X : Fin N → E) :
    Tendsto (fun n => component e b (l n) j X (z n)) atTop
      (𝓝 (component e b t j X a)) := by
  have hfixed : Tendsto (fun n => component e b (l n) j X a) atTop
      (𝓝 (component e b t j X a)) := by
    let P : E →L[ℝ] ℝ := innerSL ℝ (e j.2)
    exact (P.continuous.tendsto _).comp (primitive_time hI hb ht ha (X j.1) hl htend)
  have hsmall : Tendsto (fun n => K * |z n - a|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero] using (hstate.sub_const a).abs.const_mul K
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hfixed _ (half_pos hε),
    hsmall.eventually (Iio_mem_nhds (half_pos hε))] with n hn hn'
  have hs : dist (component e b (l n) j X (z n)) (component e b (l n) j X a) ≤
      K * |z n - a| := by
    rw [Real.dist_eq]
    exact component_state e hI hb.control (hl n) j X _ (hz n) _ ha
  exact (dist_triangle _ (component e b (l n) j X a) _).trans_lt
    (by linarith only [hs, hn, hn'])

/-- A coordinate vector in the product of particle spaces. -/
private def axis (e : OrthonormalBasis (Fin d) ℝ E) (j : Fin N × Fin d)
    (i : Fin N) : E := if i = j.1 then e j.2 else 0

private def direction (e : OrthonormalBasis (Fin d) ℝ E)
    (j : (Fin N × Fin d) × Bool) : Fin N → E := polarity j.2 • axis e j.1

private theorem direction_norm (e : OrthonormalBasis (Fin d) ℝ E)
    (j : (Fin N × Fin d) × Bool) : ‖direction e j‖ ≤ 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_polarity, one_mul]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  unfold axis
  split
  · exact (e.orthonormal.1 _).le
  · rw [norm_zero]
    exact zero_le_one

private theorem offset_move (e : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ)
    (X : Fin N → E) (j : (Fin N × Fin d) × Bool) :
    X - offset e δ j = X + δ • direction e j := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, offset, direction, axis]
  by_cases h : i = j.1.1
  · simp only [ite_eq_left h, neg_mul, neg_smul, sub_neg_eq_add, smul_smul]
    rw [mul_comm δ]
  · simp only [ite_eq_right h, smul_zero, sub_zero, add_zero]

private def longitudinal (e : OrthonormalBasis (Fin d) ℝ E)
    (b : ℝ → ℝ → E → E) (t : ℝ) (j : Fin N × Fin d) (X : Fin N → E) (a : ℝ) : ℝ :=
  deriv (fun r : ℝ => inner ℝ (e j.2)
    (velocityPrimitive b t a (X j.1 + r • e j.2))) 0

private theorem longitudinal_sum (e : OrthonormalBasis (Fin d) ℝ E)
    (b : ℝ → ℝ → E → E) (t a : ℝ) (X : Fin N → E) :
    (∑ j, longitudinal e b t j X a) = particleSource e b t a X := by
  rw [Fintype.sum_prod_type]
  rfl

private theorem component_error {M : ℝ} (hM : 0 ≤ M)
    (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (t a : ℝ) (hd : Differentiable ℝ (velocityPrimitive b t a))
    (hdd : Differentiable ℝ (fderiv ℝ (velocityPrimitive b t a)))
    (hB : ∀ y, ‖fderiv ℝ (fderiv ℝ (velocityPrimitive b t a)) y‖ ≤ M)
    (X : Fin N → E) (j : (Fin N × Fin d) × Bool) {h : ℝ} (hh : 0 < h) :
    |(component e b t j.1 (X + h • direction e j) a - component e b t j.1 X a) / h -
      polarity j.2 * longitudinal e b t j.1 X a| ≤ M * h := by
  let v := e j.1.2
  let y := X j.1.1
  have hv : ‖v‖ = 1 := e.orthonormal.1 _
  have hw : ‖polarity j.2 • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_polarity, hv, one_mul]
  have hdir : direction e j j.1.1 = polarity j.2 • v := by
    simp [direction, axis, v]
  have he : longitudinal e b t j.1 X a =
      inner ℝ v (fderiv ℝ (velocityPrimitive b t a) y v) := by
    have hh' := (projected_line hd y v v 0).deriv
    simp only [zero_smul, add_zero] at hh'
    exact hh'
  have hest := projected_error hd hdd hM hB y v (polarity j.2 • v) hv hw hh
  rw [map_smul, inner_smul_right] at hest
  rw [he]
  unfold component
  rw [Pi.add_apply, Pi.smul_apply, hdir]
  exact hest

/-- The spatial derivative in the translated coefficient holds the
scalar state fixed, even when the approximating states depend on n. -/
private theorem component_secants (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {t a : ℝ} (ht : 0 ≤ t) (ha : a ∈ Set.Ioo lo hi)
    {l z δ : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) (hz : ∀ n, z n ∈ Set.Ioo lo hi)
    (htend : Tendsto l atTop (𝓝 t)) (hstate : Tendsto z atTop (𝓝 a))
    (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0))
    (X : Fin N → E) (j : (Fin N × Fin d) × Bool) :
    Tendsto (fun n => (component e b (l n) j.1 (X + δ n • direction e j) (z n) -
      component e b (l n) j.1 X (z n)) / δ n) atTop
      (𝓝 (polarity j.2 * longitudinal e b t j.1 X a)) := by
  obtain ⟨M, hM, hsecond⟩ := hb.primitive_second
  let F := fun n h => (component e b (l n) j.1 (X + h • direction e j) (z n) -
    component e b (l n) j.1 X (z n)) / h
  let G := fun h => (component e b t j.1 (X + h • direction e j) a -
    component e b t j.1 X a) / h
  let D := fun n => polarity j.2 * longitudinal e b (l n) j.1 X (z n)
  refine varying_secants hδ hlim (F := F) (G := G) (D := D) hM ?_ ?_ ?_
  · intro n h hh
    obtain ⟨hd,hdd,hbound⟩ := hsecond (l n) (hl n) (z n) (hz n)
    exact component_error hM e b (l n) (z n) hd hdd hbound X j hh
  · intro h hh
    obtain ⟨hd,hdd,hbound⟩ := hsecond t ht a ha
    exact component_error hM e b t a hd hdd hbound X j hh
  · intro h _
    have h₁ := component_limit hI hb ht ha hl hz htend hstate j.1 (X + h • direction e j)
    have h₂ := component_limit hI hb ht ha hl hz htend hstate j.1 X
    exact (h₁.sub h₂).div_const h

end PrimitiveSecants

section LevelAlgebra

/-- The two endpoints retain orientation for the signed balance and
are sorted for the absolute-value entropy. -/
private def upper (mode : Bool) (a k : ℝ) := if mode then max a k else a
private def lower (mode : Bool) (a k : ℝ) := if mode then min a k else k

private theorem endpoints_mem {I : Set ℝ} {a k : ℝ} (ha : a ∈ I) (hk : k ∈ I)
    (mode : Bool) : upper mode a k ∈ I ∧ lower mode a k ∈ I := by
  cases mode with
  | false => exact ⟨ha,hk⟩
  | true =>
    change max a k ∈ I ∧ min a k ∈ I
    rcases le_total a k with h | h
    · rw [max_eq_right h, min_eq_left h]
      exact ⟨hk,ha⟩
    · rw [max_eq_left h, min_eq_right h]
      exact ⟨ha,hk⟩

private theorem endpoints_limit {z : ℕ → ℝ} {a : ℝ} (hz : Tendsto z atTop (𝓝 a))
    (mode : Bool) (k : ℝ) :
    Tendsto (fun n => upper mode (z n) k) atTop (𝓝 (upper mode a k)) ∧
    Tendsto (fun n => lower mode (z n) k) atTop (𝓝 (lower mode a k)) := by
  cases mode with
  | false => exact ⟨hz, tendsto_const_nhds⟩
  | true => exact ⟨hz.max tendsto_const_nhds, hz.min tendsto_const_nhds⟩

private theorem value_ordered {I : Set ℝ} {a k : ℝ} (ha : a ∈ I) (hk : k ∈ I)
    (mode : Bool) (p : ℝ → ℝ) (hp : MonotoneOn p I) :
    value mode (p a - p k) = p (upper mode a k) - p (lower mode a k) := by
  cases mode with
  | false => rfl
  | true =>
    change |p a - p k| = p (max a k) - p (min a k)
    rcases le_total a k with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (hp ha hk h)),
        neg_sub]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (hp hk ha h))]

private theorem split_increment {X ι : Type*} [NormedAddCommGroup X] [Fintype ι]
    {I : Set ℝ} {P : ι → X → ℝ → ℝ} {C k : ℝ} (hP : IsSplit I P C)
    (d : ι → X) (u φ ψ : X → ℝ) (x : X) (hu : u x ∈ I) (hk : k ∈ I)
    (mode : Bool) (τ : ℝ) :
    τ⁻¹ * increment mode k P d u φ ψ x =
      τ⁻¹ * ((∑ i, P i (x - d i) (upper mode (u x) k) * ψ (x - d i)) -
        upper mode (u x) k * φ x) -
      τ⁻¹ * ((∑ i, P i (x - d i) (lower mode (u x) k) * ψ (x - d i)) -
        lower mode (u x) k * φ x) := by
  have hp (i : ι) : value mode (P i (x - d i) (u x) - P i (x - d i) k) =
      P i (x - d i) (upper mode (u x) k) - P i (x - d i) (lower mode (u x) k) := by
    apply value_ordered hu hk
    exact fun _ ha _ hb h => hP.ordered i (x - d i) ha hb h
  have he : value mode (u x - k) = upper mode (u x) k - lower mode (u x) k :=
    value_ordered hu hk mode (fun z => z) (fun _ _ _ _ h => h)
  unfold increment pullback
  simp only [hp, he, sub_mul, Finset.sum_sub_distrib]
  ring

end LevelAlgebra

section Rates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {d N : ℕ} [NeZero d] [NeZero N] {lo hi K L : ℝ}
  {e : OrthonormalBasis (Fin d) ℝ E} {b : ℝ → ℝ → E → E}

private def ratio (N d : ℕ) (K : ℝ) := 2 / scale (Fin N × Fin d) K

private theorem ratio_pos (N d : ℕ) [NeZero N] [NeZero d] (hK : 0 ≤ K) :
    0 < ratio N d K := div_pos zero_lt_two (scale_pos (Fin N × Fin d) hK)

/-- The tested rate for one scalar level, evaluated at a given layer.
In the shifted primitive the spatial argument changes and the level a
is held fixed. -/
private def discrete (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (K l δ a : ℝ) (φ : ℝ → (Fin N → E) → ℝ) (X : Fin N → E) : ℝ :=
  (ratio N d K * δ)⁻¹ *
    ((∑ j, splitFlux K (component (N := N) e b l) j (X - offset e δ j) a *
      φ (l + δ * ratio N d K) (X - offset e δ j)) - a * φ l X)

private def part (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (K l δ a : ℝ) (φ : ℝ → (Fin N → E) → ℝ) (X : Fin N → E)
    (j : (Fin N × Fin d) × Bool) : ℝ :=
  splitFlux K (component e b l) j X a *
    ((φ (l + δ * ratio N d K) (X + δ • direction e j) - φ l X) / δ) +
  polarity j.2 / scale (Fin N × Fin d) K *
    ((component e b l j.1 (X + δ • direction e j) a - component e b l j.1 X a) / δ) *
    φ (l + δ * ratio N d K) (X + δ • direction e j)

private def limitPart (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (K t a : ℝ) (φ : ℝ → (Fin N → E) → ℝ) (X : Fin N → E)
    (j : (Fin N × Fin d) × Bool) : ℝ :=
  splitFlux K (component e b t) j X a *
    fderiv ℝ (joint φ) (t,X) (ratio N d K,direction e j) +
  polarity j.2 / scale (Fin N × Fin d) K *
    (polarity j.2 * longitudinal e b t j.1 X a) * φ t X

private def body (e : OrthonormalBasis (Fin d) ℝ E) (b : ℝ → ℝ → E → E)
    (t a : ℝ) (φ : ℝ → (Fin N → E) → ℝ) (X : Fin N → E) : ℝ :=
  entropyIntegrand φ t X a (fun i => velocityPrimitive b t a (X i))
    (particleSource e b t a X)

private theorem discrete_parts (hK : 0 ≤ K) (e : OrthonormalBasis (Fin d) ℝ E)
    (b : ℝ → ℝ → E → E) (l δ a : ℝ) (φ : ℝ → (Fin N → E) → ℝ) (X : Fin N → E) :
    discrete e b K l δ a φ X = (ratio N d K)⁻¹ * ∑ j, part e b K l δ a φ X j := by
  have he (j : (Fin N × Fin d) × Bool) : part e b K l δ a φ X j =
      δ⁻¹ * (splitFlux K (component e b l) j (X - offset e δ j) a *
        φ (l + δ * ratio N d K) (X - offset e δ j) -
        splitFlux K (component e b l) j X a * φ l X) := by
    rw [offset_move]
    unfold part splitFlux
    ring
  have hm : (∑ j, splitFlux K (component e b l) j X a * φ l X) = a * φ l X := by
    rw [← Finset.sum_mul, splitFlux_total hK]
  unfold discrete
  simp only [he]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hm, mul_inv_rev]
  ring

/-- Each individual direction has a limit before any spatial or temporal
integration. -/
private theorem part_limit (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {t a : ℝ} (ht : 0 ≤ t) (ha : a ∈ Set.Ioo lo hi)
    {l z δ : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) (hz : ∀ n, z n ∈ Set.Ioo lo hi)
    (htend : Tendsto l atTop (𝓝 t)) (hstate : Tendsto z atTop (𝓝 a))
    (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0))
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ)
    (X : Fin N → E) (j : (Fin N × Fin d) × Bool) :
    Tendsto (fun n => part e b K (l n) (δ n) (z n) φ X j) atTop
      (𝓝 (limitPart e b K t a φ X j)) := by
  let w := (ratio N d K,direction e j)
  let Z := fun n => (l n,X)
  have hZ : Tendsto Z atTop (𝓝 (t,X)) := htend.prodMk_nhds tendsto_const_nhds
  have hc : ContDiff ℝ 1 (joint φ) := hφ.1
  have hs := test_secants hc hZ w hδ hlim
  have hw : Tendsto (fun _ : ℕ => w) atTop (𝓝 w) := tendsto_const_nhds
  have hnext : Tendsto (fun n => Z n + δ n • w) atTop (𝓝 (t,X)) := by
    simpa only [zero_smul, add_zero, Pi.add_apply, Pi.smul_apply] using
      hZ.add (hlim.smul hw)
  have hmove : Tendsto (fun n => φ (l n + δ n * ratio N d K) (X + δ n • direction e j))
      atTop (𝓝 (φ t X)) := (hc.continuous.tendsto (t,X)).comp hnext
  have hcomp := component_limit hI hb ht ha hl hz htend hstate j.1 X
  have hp : Tendsto (fun n => splitFlux K (component e b (l n)) j X (z n)) atTop
      (𝓝 (splitFlux K (component e b t) j X a)) :=
    ((hstate.const_mul (K + 1)).add (hcomp.const_mul (polarity j.2))).div_const _
  have hsp := component_secants hI hb ht ha hl hz htend hstate hδ hlim X j
  exact (hp.mul hs).add ((hsp.const_mul (polarity j.2 / scale (Fin N × Fin d) K)).mul hmove)

private theorem split_direction (e : OrthonormalBasis (Fin d) ℝ E)
    (A : (ℝ × (Fin N → E)) →L[ℝ] ℝ) (ρ : ℝ) (j : (Fin N × Fin d) × Bool) :
    A (ρ,direction e j) = ρ * A (1,0) + polarity j.2 * A (0,axis e j.1) := by
  have he : (ρ,direction e j) =
      ρ • ((1 : ℝ),(0 : Fin N → E)) + polarity j.2 • ((0 : ℝ),axis e j.1) := by
    apply Prod.ext
    · change ρ = ρ * 1 + polarity j.2 * 0
      ring
    · change direction e j = ρ • (0 : Fin N → E) + polarity j.2 • axis e j.1
      rw [smul_zero, zero_add]
      rfl
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem spatial_pairing {ι : Type*} [Fintype ι] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : (ℝ × Y) →L[ℝ] ℝ) (c : ι → ℝ) (w : ι → Y) :
    (∑ i, c i * A (0,w i)) = A (0,∑ i, c i • w i) := by
  have h (s : Finset ι) : (∑ i ∈ s, c i * A (0,w i)) = A (0,∑ i ∈ s, c i • w i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (map_zero A).symm
    | @insert i s hi ih =>
      have he : ((0 : ℝ),c i • w i + ∑ j ∈ s, c j • w j) =
          c i • ((0 : ℝ),w i) + ((0 : ℝ),∑ j ∈ s, c j • w j) := by
        apply Prod.ext
        · change (0 : ℝ) = c i * 0 + 0
          ring
        · rfl
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, he, map_add, map_smul,
        smul_eq_mul]
  exact h Finset.univ

/-- Reassemble the full vector flux from its scalar particle coordinates. -/
private theorem component_reassembly (e : OrthonormalBasis (Fin d) ℝ E)
    (b : ℝ → ℝ → E → E) (t a : ℝ) (X : Fin N → E) :
    (∑ j, component e b t j X a • axis e j) =
      (fun i => velocityPrimitive b t a (X i)) := by
  rw [Fintype.sum_prod_type]
  exact particleAxis_sum e (fun i => velocityPrimitive b t a (X i))

set_option maxHeartbeats 1500000 in
/-- Pairing opposite directions cancels the artificial diffusion. The
primitive derivative terms instead add, giving precisely the prescribed
fixed-state source. -/
private theorem limit_parts (hK : 0 ≤ K) (e : OrthonormalBasis (Fin d) ℝ E)
    (b : ℝ → ℝ → E → E) (t a : ℝ) {φ : ℝ → (Fin N → E) → ℝ}
    (hφ : IsBalanceTest φ) (X : Fin N → E) :
    (ratio N d K)⁻¹ * (∑ j, limitPart e b K t a φ X j) = body e b t a φ X := by
  have hp (j : Fin N × Fin d) :
      (∑ o : Bool, limitPart e b K t a φ X (j,o)) =
        (∑ o : Bool, splitFlux K (component e b t) (j,o) X a) *
          (ratio N d K * fderiv ℝ (joint φ) (t,X) (1,0)) +
        ratio N d K * (component e b t j X a *
          fderiv ℝ (joint φ) (t,X) (0,axis e j)) +
        longitudinal e b t j X a * (ratio N d K * φ t X) := by
    have hbool : (Finset.univ : Finset Bool) = {true,false} := by
      ext o
      cases o <;> simp
    have hne : true ∉ ({false} : Finset Bool) := by simp
    simp only [hbool, Finset.sum_insert hne, Finset.sum_singleton, limitPart,
      split_direction]
    simp [splitFlux, polarity, ratio]
    ring
  have hm : (∑ j : Fin N × Fin d, ∑ o : Bool,
      splitFlux K (component e b t) (j,o) X a) = a := by
    have h := splitFlux_total hK (component e b t) X a
    rw [Fintype.sum_prod_type] at h
    exact h
  have hc : ContDiff ℝ 1 (joint φ) := hφ.1
  have hs : (∑ j, limitPart e b K t a φ X j) = ratio N d K * body e b t a φ X := by
    rw [Fintype.sum_prod_type]
    simp only [hp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hm,
      ← Finset.mul_sum, spatial_pairing, component_reassembly,
      ← Finset.sum_mul, longitudinal_sum]
    unfold body entropyIntegrand
    rw [time_partial hc, space_partial hc]
    ring
  rw [hs, ← mul_assoc, inv_mul_cancel₀ (ratio_pos N d hK).ne', one_mul]

private theorem discrete_limit (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {t a : ℝ} (ht : 0 ≤ t) (ha : a ∈ Set.Ioo lo hi)
    {l z δ : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) (hz : ∀ n, z n ∈ Set.Ioo lo hi)
    (htend : Tendsto l atTop (𝓝 t)) (hstate : Tendsto z atTop (𝓝 a))
    (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0))
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ) (X : Fin N → E) :
    Tendsto (fun n => discrete e b K (l n) (δ n) (z n) φ X) atTop
      (𝓝 (body e b t a φ X)) := by
  have hsum (s : Finset ((Fin N × Fin d) × Bool)) :
      Tendsto (fun n => ∑ j ∈ s, part e b K (l n) (δ n) (z n) φ X j) atTop
        (𝓝 (∑ j ∈ s, limitPart e b K t a φ X j)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (part_limit hI hb ht ha hl hz htend hstate hδ hlim hφ X j).add ih
  rw [← limit_parts hb.control.speed_nonneg e b t a hφ X]
  refine ((hsum Finset.univ).const_mul (ratio N d K)⁻¹).congr' ?_
  exact Eventually.of_forall fun n =>
    (discrete_parts hb.control.speed_nonneg e b (l n) (δ n) (z n) φ X).symm

private theorem body_zero (e : OrthonormalBasis (Fin d) ℝ E)
    (b : ℝ → ℝ → E → E) (t : ℝ) (φ : ℝ → (Fin N → E) → ℝ) (X : Fin N → E) :
    body e b t 0 φ X = 0 := by
  have hp (y : E) : velocityPrimitive b t 0 y = 0 := by simp [velocityPrimitive]
  have hq : (fun i => velocityPrimitive b t 0 (X i)) = (0 : Fin N → E) :=
    funext fun i => hp _
  have hs : particleSource e b t 0 X = 0 := by
    have hc : deriv (fun _ : ℝ => (0 : ℝ)) 0 = 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv
    simp [particleSource, fixedStateDiv, hp, hc]
  have hd : deriv (fun _ : ℝ => φ t X) 0 = 0 :=
    (hasDerivAt_const (0 : ℝ) (φ t X)).deriv
  unfold body
  rw [hq, hs]
  simp only [entropyIntegrand, zero_mul, smul_zero, add_zero, hd, zero_add]

/-- Sorting the levels gives the actual entropy integrand, including
at the coincident level where the entropy flux and source both vanish. -/
private theorem body_entropy (e : OrthonormalBasis (Fin d) ℝ E)
    (b : ℝ → ℝ → E → E) (v : ℝ → (Fin N → E) → ℝ) (k t : ℝ)
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ) (X : Fin N → E) :
    body e b t (upper true (v t X) k) φ X - body e b t (lower true (v t X) k) φ X =
      entropyIntegrand φ t X |v t X - k| (kruzhkovFlux b v k t X)
        (kruzhkovSource e b v k t X) := by
  let F := fun a i => velocityPrimitive b t a (X i)
  let S := fun a => particleSource e b t a X
  have hc : ContDiff ℝ 1 (joint φ) := hφ.1
  change entropyIntegrand φ t X (max (v t X) k) (F (max (v t X) k)) (S (max (v t X) k)) -
      entropyIntegrand φ t X (min (v t X) k) (F (min (v t X) k)) (S (min (v t X) k)) = _
  rw [integrand_sub hc]
  rcases lt_trichotomy (v t X) k with h | h | h
  · have hQ : kruzhkovFlux b v k t X = F k - F (v t X) := by
      funext i
      simp [kruzhkovFlux, entropySign, F, h, not_lt_of_ge h.le, neg_sub]
    have hS : kruzhkovSource e b v k t X = S k - S (v t X) := by
      simp [kruzhkovSource, entropySign, S, h, not_lt_of_ge h.le, neg_sub]
    rw [max_eq_right h.le, min_eq_left h.le, abs_of_nonpos (sub_nonpos.mpr h.le),
      neg_sub, hQ, hS]
  · have hQ : kruzhkovFlux b v k t X = 0 := by
      funext i
      simp [kruzhkovFlux, h]
    have hS : kruzhkovSource e b v k t X = 0 := by simp [kruzhkovSource, h]
    rw [hQ, hS, h, max_self, min_self, sub_self, sub_self, sub_self, abs_zero]
  · have hQ : kruzhkovFlux b v k t X = F (v t X) - F k := by
      funext i
      simp [kruzhkovFlux, entropySign, F, h]
    have hS : kruzhkovSource e b v k t X = S (v t X) - S k := by
      simp [kruzhkovSource, entropySign, S, h]
    rw [max_eq_left h.le, min_eq_right h.le, abs_of_nonneg (sub_nonneg.mpr h.le), hQ, hS]

end Rates

section UniformControl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

private theorem pair_norm_bound {t R : ℝ} {x : X} (ht : 0 ≤ t) (htR : t ≤ R)
    (hx : ‖x‖ ≤ R) : ‖(t,x)‖ ≤ R := by
  rw [← dist_zero_right, Prod.dist_eq]
  change max (dist t (0 : ℝ)) (dist x (0 : X)) ≤ R
  rw [dist_zero_right, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht]
  exact max_le htR hx

/-- On a fixed bounded cylinder, all shifted test values and all test
secants are controlled by two extrema of the C¹ test on a larger ball. -/
private theorem test_control {φ : ℝ → X → ℝ} (hc : ContDiff ℝ 1 (joint φ))
    {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ l : ℝ, 0 ≤ l → l ≤ R → ∀ x : X, ‖x‖ ≤ R →
      ∀ w : X, ‖w‖ ≤ 1 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      |(φ (l + δ * ρ) (x + δ • w) - φ l x) / δ| ≤ H ∧
      |φ (l + δ * ρ) (x + δ • w)| ≤ H := by
  let S := closedBall (0 : ℝ × X) (R + (ρ + 1))
  have hρ1 : 0 ≤ ρ + 1 := add_nonneg hρ.le zero_le_one
  have hS : IsCompact S := isCompact_closedBall _ _
  have hne : S.Nonempty := ⟨0, mem_closedBall_self (add_nonneg hR hρ1)⟩
  have hd : Continuous (fderiv ℝ (joint φ)) := hc.continuous_fderiv one_ne_zero
  obtain ⟨y, _, hy⟩ := hS.exists_isMaxOn hne hc.continuous.norm.continuousOn
  obtain ⟨z, _, hz⟩ := hS.exists_isMaxOn hne hd.norm.continuousOn
  let A := ‖fderiv ℝ (joint φ) z‖
  let B := ‖joint φ y‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hD : 0 ≤ A * (ρ + 1) := mul_nonneg hA hρ1
  refine ⟨A * (ρ + 1) + B, add_nonneg hD hB, ?_⟩
  intro l hl hlR x hx w hw δ hδ hδ1
  let p := (l,x)
  let q := p + δ • (ρ,w)
  have hp : ‖p‖ ≤ R := pair_norm_bound hl hlR hx
  have hw' : ‖(ρ,w)‖ ≤ ρ + 1 := pair_norm_bound hρ.le
    (le_add_of_nonneg_right zero_le_one) (hw.trans (le_add_of_nonneg_left hρ.le))
  have hstep : ‖δ • (ρ,w)‖ ≤ δ * (ρ + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left hw' hδ.le
  have hpS : p ∈ S := by
    change p ∈ closedBall (0 : ℝ × X) (R + (ρ + 1))
    rw [mem_closedBall, dist_zero_right]
    exact hp.trans (le_add_of_nonneg_right hρ1)
  have hqS : q ∈ S := by
    change p + δ • (ρ,w) ∈ closedBall (0 : ℝ × X) (R + (ρ + 1))
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add hp
      (hstep.trans (mul_le_of_le_one_left hρ1 hδ1)))
  have hbound : ∀ u ∈ S, ‖fderiv ℝ (joint φ) u‖ ≤ A := fun _ hu => hz hu
  have hcv : Convex ℝ S := convex_closedBall _ _
  have he := hcv.norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hc.differentiable one_ne_zero u) hbound hpS hqS
  have hf : ‖joint φ q - joint φ p‖ ≤ A * ‖q - p‖ := by
    simpa only [norm_sub_rev] using he
  have hqp : ‖q - p‖ ≤ δ * (ρ + 1) := by
    unfold q
    rw [add_sub_cancel_left]
    exact hstep
  change |(joint φ q - joint φ p) / δ| ≤ A * (ρ + 1) + B ∧
    |joint φ q| ≤ A * (ρ + 1) + B
  constructor
  · rw [abs_div, abs_of_pos hδ, ← Real.norm_eq_abs]
    refine le_trans ?_ (le_add_of_nonneg_right hB)
    apply (div_le_iff₀ hδ).mpr
    exact (hf.trans (mul_le_mul_of_nonneg_left hqp hA)).trans (le_of_eq (by ring))
  · rw [← Real.norm_eq_abs]
    exact (show ‖joint φ q‖ ≤ B from hy hqS).trans (le_add_of_nonneg_left hD)

end UniformControl

section RateBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {d N : ℕ} [NeZero d] [NeZero N] {lo hi K L : ℝ}
  {e : OrthonormalBasis (Fin d) ℝ E} {b : ℝ → ℝ → E → E}

private theorem level_bound {a : ℝ} (ha : a ∈ Set.Ioo lo hi) : |a| ≤ |lo| + |hi| := by
  rw [abs_le]
  exact ⟨by linarith only [ha.1, neg_le_abs lo, abs_nonneg hi],
    by linarith only [ha.2, le_abs_self hi, abs_nonneg lo]⟩

private def cap (N d : ℕ) (K L A H : ℝ) :=
  (ratio N d K)⁻¹ * ((Fintype.card ((Fin N × Fin d) × Bool) : ℝ) *
    (A * H + 1 / scale (Fin N × Fin d) K * (L * A) * H))

set_option maxHeartbeats 1200000 in
private theorem discrete_bound (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : VelocityControl (Set.Ioo lo hi) b K L) (e : OrthonormalBasis (Fin d) ℝ E)
    {l δ a H : ℝ} (hl : 0 ≤ l) (hδ : 0 < δ) (ha : a ∈ Set.Ioo lo hi)
    {φ : ℝ → (Fin N → E) → ℝ} (X : Fin N → E) (hH : 0 ≤ H)
    (htest : ∀ w : Fin N → E, ‖w‖ ≤ 1 →
      |(φ (l + δ * ratio N d K) (X + δ • w) - φ l X) / δ| ≤ H ∧
      |φ (l + δ * ratio N d K) (X + δ • w)| ≤ H) :
    |discrete e b K l δ a φ X| ≤ cap N d K L (|lo| + |hi|) H := by
  let A := |lo| + |hi|
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have ha' : |a| ≤ A := level_bound ha
  have hP := particle_split (N := N) e hI hb hl
  have hscale := scale_pos (Fin N × Fin d) hb.speed_nonneg
  have hp (j : (Fin N × Fin d) × Bool) :
      |part e b K l δ a φ X j| ≤ A * H + 1 / scale (Fin N × Fin d) K * (L * A) * H := by
    have hpiece := hP.piece_le j X ha hI
    rw [hP.origin j X, sub_zero, sub_zero] at hpiece
    have hnorm := direction_norm e j
    have h₀ (Y : Fin N → E) : component e b l j.1 Y 0 = 0 := by
      simp [component, velocityPrimitive]
    have hmix := component_mixed e hI hb hl j.1 (X + δ • direction e j) X a ha 0 hI
    simp only [h₀, sub_zero, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ] at hmix
    have hsec : |(component e b l j.1 (X + δ • direction e j) a -
        component e b l j.1 X a) / δ| ≤ L * A := by
      rw [abs_div, abs_of_pos hδ]
      apply (div_le_iff₀ hδ).mpr
      refine hmix.trans ?_
      have hstep := mul_le_of_le_one_right hδ.le hnorm
      have hle := mul_le_mul (mul_le_mul_of_nonneg_left hstep hb.lip_nonneg)
        ha' (abs_nonneg _) (mul_nonneg hb.lip_nonneg hδ.le)
      exact hle.trans (le_of_eq (by ring))
    have ht := htest (direction e j) hnorm
    unfold part
    refine (abs_add_le _ _).trans ?_
    have hcoef_eq : |polarity j.2 / scale (Fin N × Fin d) K| =
        1 / scale (Fin N × Fin d) K := by
      rw [abs_div, abs_polarity, abs_of_pos hscale]
    rw [abs_mul, abs_mul, abs_mul, hcoef_eq]
    refine add_le_add (mul_le_mul (hpiece.trans ha') ht.1 (abs_nonneg _) hA) ?_
    have hcoef : 0 ≤ 1 / scale (Fin N × Fin d) K := div_nonneg zero_le_one hscale.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsec hcoef) ht.2 (abs_nonneg _)
      (mul_nonneg hcoef (mul_nonneg hb.lip_nonneg hA))
  rw [discrete_parts hb.speed_nonneg, abs_mul,
    abs_of_pos (inv_pos.mpr (ratio_pos N d hb.speed_nonneg))]
  unfold cap
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (ratio_pos N d hb.speed_nonneg)).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A] using hsum

private theorem discrete_outside (e : OrthonormalBasis (Fin d) ℝ E)
    (b : ℝ → ℝ → E → E) {K l δ A : ℝ} (hK : 0 ≤ K) (hl : 0 ≤ l)
    (hδ : 0 < δ) (h1 : δ ≤ 1) {φ : ℝ → (Fin N → E) → ℝ}
    (hout : ∀ s, 0 ≤ s → ∀ Y : Fin N → E, A ≤ s ∨ A + 1 ≤ ‖Y‖ → φ s Y = 0)
    (X : Fin N → E) (h : A ≤ l ∨ A + 2 ≤ ‖X‖) (a : ℝ) :
    discrete e b K l δ a φ X = 0 := by
  have hρ := ratio_pos N d hK
  have hstep := mul_nonneg hδ.le hρ.le
  have hstart : φ l X = 0 := by
    apply hout _ hl X
    rcases h with ht | hx
    · exact Or.inl ht
    · exact Or.inr (by linarith only [hx])
  have hend (j : (Fin N × Fin d) × Bool) :
      φ (l + δ * ratio N d K) (X - offset e δ j) = 0 := by
    apply hout _ (add_nonneg hl hstep) _
    rcases h with ht | hx
    · exact Or.inl (ht.trans (le_add_of_nonneg_right hstep))
    · have hnorm := norm_add_le (X - offset e δ j) (offset e δ j)
      rw [sub_add_cancel] at hnorm
      exact Or.inr (by linarith only [hx, hnorm, offset_norm e hδ.le j, h1])
  simp [discrete, hstart, hend]

private def clock (ρ δ t : ℝ) := (layerIndex (ρ * δ) t : ℝ) * (ρ * δ)

private theorem clock_bounds {ρ δ t : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (ht : 0 ≤ t) :
    0 ≤ clock ρ δ t ∧ clock ρ δ t ≤ t ∧ t < clock ρ δ t + ρ * δ := by
  have h := layerIndex_mem (mul_pos hρ hδ) t
  rw [max_eq_left ht, add_mul, one_mul] at h
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (mul_pos hρ hδ).le, h⟩

private theorem clock_tendsto {ρ t : ℝ} {δ : ℕ → ℝ} (hρ : 0 < ρ)
    (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) (ht : 0 ≤ t) :
    Tendsto (fun n => clock ρ (δ n) t) atTop (𝓝 t) := by
  have hh : Tendsto (fun n => ρ * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul ρ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hh.eventually (Iio_mem_nhds hε)] with n hn
  obtain ⟨_, h₁, h₂⟩ := clock_bounds hρ (hδ n) ht
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hn,h₂], by linarith only [h₁,hε]⟩

end RateBounds

section DominatedBox

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] {μ : Measure X}

/-- An explicit integrable cylinder majorant for the time-step rates. -/
private theorem limit_in_box (hm : SpatialVolume μ) {mode : Bool} {M : ℝ}
    {D : ℕ → ℝ → X → ℝ} {d : ℝ → X → ℝ} (h : ∀ n, TestedRate μ mode M (D n))
    (R H : ℝ)
    (hb : ∀ n t, 0 ≤ t → ∀ x,
      (t ≤ R → ‖x‖ ≤ R → |D n t x| ≤ H) ∧
      (R ≤ t ∨ R ≤ ‖x‖ → D n t x = 0))
    (hc : ∀ᵐ t ∂positiveTime, ∀ᵐ x ∂μ,
      Tendsto (fun n => D n t x) atTop (𝓝 (d t x))) :
    TestedRate μ mode M d := by
  let F := (Set.Icc (0 : ℝ) R).indicator (fun _ => H)
  have hF : Integrable F positiveTime := by
    have hi : IntegrableOn (fun _ : ℝ => H) (Set.Icc (0 : ℝ) R) volume :=
      continuousOn_const.integrableOn_Icc
    have hj : Integrable F volume := (integrable_indicator_iff measurableSet_Icc).mpr hi
    exact hj.integrableOn
  have hw := window_integrable hm R
  have hpos : ∀ᵐ t ∂positiveTime, 0 < t := by
    unfold positiveTime
    exact ae_restrict_mem measurableSet_Ioi
  refine TestedRate.of_limit h (fun t x => F t * window R x)
    (Eventually.of_forall fun t => hw.const_mul (F t)) ?_ ?_ hc
  · simp only [integral_const_mul]
    exact hF.mul_const _
  · intro n
    refine hpos.mono fun t ht x => ?_
    obtain ⟨hin,hout⟩ := hb n t ht.le x
    rcases le_or_gt t R with htr | htr
    · have he : F t = H := Set.indicator_of_mem
        (show t ∈ Set.Icc (0 : ℝ) R from ⟨ht.le,htr⟩) _
      rw [he]
      rcases le_or_gt ‖x‖ R with hx | hx
      · rw [window_in hx, mul_one]
        exact hin htr hx
      · rw [window_out hx, mul_zero, hout (Or.inr hx.le), abs_zero]
    · have he : F t = 0 := Set.indicator_of_notMem
        (show t ∉ Set.Icc (0 : ℝ) R from fun h => not_le_of_gt htr h.2) _
      rw [he, zero_mul, hout (Or.inl htr.le), abs_zero]

end DominatedBox

section EmpiricalConsistency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {d N : ℕ} [NeZero d] [NeZero N] {lo hi K L R : ℝ}
  {e : OrthonormalBasis (Fin d) ℝ E} {b : ℝ → ℝ → E → E}
  {s₀ : Law E → ℝ} {G : Law E → E → ℝ}

/-- The empirical rate is the difference of two one-level rates. This
identity also avoids taking a limit of a discontinuous sign function. -/
private theorem rate_decomposition (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) {δ k : ℝ} (hδ : 0 < δ)
    (hk : k ∈ Set.Ioo lo hi) (mode : Bool) (φ : ℝ → (Fin N → E) → ℝ)
    (t : ℝ) (X : Fin N → E)
    (ha : sampled (empiricalLayers N e s₀ b K) (ratio N d K) δ t X ∈ Set.Ioo lo hi) :
    let a := sampled (empiricalLayers N e s₀ b K) (ratio N d K) δ t X
    let l := clock (ratio N d K) δ t
    empiricalRate N e s₀ b K δ k mode φ t X =
      discrete e b K l δ (upper mode a k) φ X - discrete e b K l δ (lower mode a k) φ X := by
  let τ := tick N d K δ
  let n := layerIndex τ t
  let U := empiricalLayers N e s₀ b K δ
  have hP := split_weights N e hI hb hδ n
  have hu : U n X ∈ Set.Ioo lo hi := ha
  have h := split_increment hP (offset e δ) (U n) (φ ((n : ℝ) * τ))
    (φ (((n + 1 : ℕ) : ℝ) * τ)) X hu hk mode τ
  have he : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + δ * ratio N d K := by
    rw [Nat.cast_succ, add_mul, one_mul]
    change (n : ℝ) * τ + ratio N d K * δ = _
    rw [mul_comm (ratio N d K) δ]
  refine Eq.trans h ?_
  rw [he] <;> rfl

set_option maxHeartbeats 1700000 in
/-- Consistency and domination for the complete numerical entropy rate.
The limiting spatial derivative acts on the test and on the primitive
at fixed scalar level, as required by the balance law. -/
private theorem tested_limit (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n ∧ δ n ≤ 1) (hlim : Tendsto δ atTop (𝓝 0))
    {v : ℝ → (Fin N → E) → ℝ} (hv : ∀ t X, v t X ∈ Set.Ioo lo hi)
    (hpoint : ∀ t, 0 ≤ t → ∀ᵐ X ∂configurationLebesgue N e,
      Tendsto (fun n => sampled (empiricalLayers N e s₀ b K) (ratio N d K) (δ n) t X)
        atTop (𝓝 (v t X)))
    {k : ℝ} (hk : k ∈ Set.Ioo lo hi) (mode : Bool)
    {φ : ℝ → (Fin N → E) → ℝ} (hφ : IsBalanceTest φ)
    (hn : mode = true → ∀ t, 0 ≤ t → ∀ X, 0 ≤ φ t X) :
    TestedRate (configurationLebesgue N e) mode
      (levelMass (configurationLebesgue N e) mode k (fun X => s₀ (Law.empirical X)) (φ 0))
      (fun t X => body e b t (upper mode (v t X) k) φ X -
        body e b t (lower mode (v t X) k) φ X) := by
  let ρ := ratio N d K
  let U := empiricalLayers N e s₀ b K
  let V := fun n => sampled U ρ (δ n)
  let l := fun n t => clock ρ (δ n) t
  let D := fun n => empiricalRate N e s₀ b K (δ n) k mode φ
  have hρ : 0 < ρ := ratio_pos N d hb.control.speed_nonneg
  obtain ⟨a, c, _, hsub, hbounds⟩ := empirical_bounds N e hI hs hb
  have hm (n : ℕ) (t : ℝ) (X : Fin N → E) : V n t X ∈ Set.Ioo lo hi :=
    hsub ((hbounds.slices (δ n) (hδ n).1 (hδ n).2 (layerIndex (ρ * δ n) t)).values X)
  have he (n : ℕ) (t : ℝ) (X : Fin N → E) : D n t X =
      discrete e b K (l n t) (δ n) (upper mode (V n t X) k) φ X -
      discrete e b K (l n t) (δ n) (lower mode (V n t X) k) φ X :=
    rate_decomposition hI hb (hδ n).1 hk mode φ t X (hm n t X)
  have hlaw (n : ℕ) : TestedRate (configurationLebesgue N e) mode
      (levelMass (configurationLebesgue N e) mode k (fun X => s₀ (Law.empirical X)) (φ 0))
      (D n) := empirical_rate_law N e hI hs hb (hδ n).1 (hδ n).2 hk mode hφ hn
  obtain ⟨A,hA,hout⟩ := hφ.2
  let S := A + ρ + 2
  have hS : 0 ≤ S := by unfold S; linarith only [hA,hρ]
  have hc : ContDiff ℝ 1 (joint φ) := hφ.1
  obtain ⟨H,hH,hcontrol⟩ := test_control hc hS hρ
  let Z := cap N d K L (|lo| + |hi|) H
  have hvanish (s : ℝ) (hs' : 0 ≤ s) (Y : Fin N → E)
      (h : A ≤ s ∨ A + 1 ≤ ‖Y‖) : φ s Y = 0 := by
    apply hout s hs' Y
    rcases h with h | h
    · exact Or.inl h
    · right
      by_contra hnone
      have hnorm : ‖Y‖ ≤ A := by
        apply (pi_norm_le_iff_of_nonneg hA.le).mpr
        exact fun i => le_of_not_gt fun hi => hnone ⟨i,hi.le⟩
      linarith only [h,hnorm]
  refine limit_in_box (configuration_volume N e) hlaw S (Z + Z) ?_ ?_
  · intro n t ht X
    have htime := clock_bounds hρ (hδ n).1 ht
    have hl0 : 0 ≤ l n t := htime.1
    have hlt : l n t ≤ t := htime.2.1
    have hlate : t < l n t + ρ * δ n := htime.2.2
    have hmem := endpoints_mem (hm n t X) hk mode
    constructor
    · intro htS hxS
      have hbound (r : ℝ) (hr : r ∈ Set.Ioo lo hi) :
          |discrete e b K (l n t) (δ n) r φ X| ≤ Z := by
        apply discrete_bound hI hb.control e hl0 (hδ n).1 hr X hH
        exact fun w hw => hcontrol _ hl0 (hlt.trans htS) X hxS w hw _ (hδ n).1 (hδ n).2
      rw [he]
      have htri := norm_sub_le
        (discrete e b K (l n t) (δ n) (upper mode (V n t X) k) φ X)
        (discrete e b K (l n t) (δ n) (lower mode (V n t X) k) φ X)
      simp only [Real.norm_eq_abs] at htri
      exact htri.trans (add_le_add (hbound _ hmem.1) (hbound _ hmem.2))
    · intro hfar
      have hh : A ≤ l n t ∨ A + 2 ≤ ‖X‖ := by
        rcases hfar with h | h
        · left
          have hshort := mul_le_of_le_one_right hρ.le (hδ n).2
          unfold S at h
          linarith only [h,hshort,hlate]
        · right
          unfold S at h
          linarith only [h,hρ]
      have hz := discrete_outside e b hb.control.speed_nonneg hl0 (hδ n).1 (hδ n).2
        hvanish X hh
      rw [he, hz, hz, sub_zero]
  · have hpos : ∀ᵐ t ∂positiveTime, 0 < t := by
      unfold positiveTime
      exact ae_restrict_mem measurableSet_Ioi
    refine hpos.mono fun t ht => (hpoint t ht.le).mono fun X hX => ?_
    have hl0 (n : ℕ) : 0 ≤ l n t := (clock_bounds hρ (hδ n).1 ht.le).1
    have htend : Tendsto (fun n => l n t) atTop (𝓝 t) :=
      clock_tendsto hρ (fun n => (hδ n).1) hlim ht.le
    have hval := endpoints_mem (hv t X) hk mode
    have hmem (n : ℕ) := endpoints_mem (hm n t X) hk mode
    have hX' : Tendsto (fun n => V n t X) atTop (𝓝 (v t X)) := hX
    have hend := endpoints_limit hX' mode k
    have h₁ := discrete_limit hI hb ht.le hval.1 hl0 (fun n => (hmem n).1)
      htend hend.1 (fun n => (hδ n).1) hlim hφ X
    have h₂ := discrete_limit hI hb ht.le hval.2 hl0 (fun n => (hmem n).2)
      htend hend.2 (fun n => (hδ n).1) hlim hφ X
    exact (h₁.sub h₂).congr' (Eventually.of_forall fun n => (he n t X).symm)

set_option maxHeartbeats 1500000 in
/-- A limit of the empirical approximations satisfies the weak balance
and every Kružkov inequality, with the empirical trace at time zero. -/
private theorem solution_of_limit (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    {a c : ℝ} (hsub : Set.Icc a c ⊆ Set.Ioo lo hi)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n ∧ δ n ≤ 1) (hlim : Tendsto δ atTop (𝓝 0))
    {v : ℝ → (Fin N → E) → ℝ}
    (hv : SliceLimit (configurationLebesgue N e) a c
      (fun n => sampled (empiricalLayers N e s₀ b K) (ratio N d K) (δ n)) v)
    (hinit : ∀ᵐ X ∂configurationLebesgue N e, v 0 X = s₀ (Law.empirical X)) :
    KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v := by
  have hrange (t : ℝ) (X : Fin N → E) := hsub (hv.values t X)
  refine ⟨hv.measurable.aestronglyMeasurable, hv.time,
    Eventually.of_forall fun t => Eventually.of_forall (hrange t), hinit, ?_, ?_⟩
  · intro φ hφ
    have ht := tested_limit hI hs hb hδ hlim hrange hv.pointwise hI false hφ
      (fun h => Bool.noConfusion h)
    have hM : levelMass (configurationLebesgue N e) false 0
        (fun X => s₀ (Law.empirical X)) (φ 0) =
        ∫ X, v 0 X * φ 0 X ∂configurationLebesgue N e := by
      unfold levelMass
      refine integral_congr_ae (hinit.mono fun X hx => ?_)
      change (s₀ (Law.empirical X) - 0) * φ 0 X = v 0 X * φ 0 X
      rw [hx,sub_zero]
    have he : (fun t X => body e b t (upper false (v t X) 0) φ X -
        body e b t (lower false (v t X) 0) φ X) =
        (fun t X => body e b t (v t X) φ X) := by
      funext t X
      change body e b t (v t X) φ X - body e b t 0 φ X = _
      rw [body_zero, sub_zero]
    rw [hM,he] at ht
    exact ⟨ht.space,ht.time,ht.equality rfl⟩
  · intro k hk φ hφ
    have hbalance : IsBalanceTest φ := ⟨hφ.1,hφ.2.2⟩
    have ht := tested_limit hI hs hb hδ hlim hrange hv.pointwise hk true hbalance
      (fun _ => hφ.2.1)
    have hM : levelMass (configurationLebesgue N e) true k
        (fun X => s₀ (Law.empirical X)) (φ 0) =
        ∫ X, |v 0 X - k| * φ 0 X ∂configurationLebesgue N e := by
      unfold levelMass
      refine integral_congr_ae (hinit.mono fun X hx => ?_)
      change |s₀ (Law.empirical X) - k| * φ 0 X = |v 0 X - k| * φ 0 X
      rw [hx]
    have he : (fun t X => body e b t (upper true (v t X) k) φ X -
        body e b t (lower true (v t X) k) φ X) =
        (fun t X => entropyIntegrand φ t X |v t X - k| (kruzhkovFlux b v k t X)
          (kruzhkovSource e b v k t X)) := by
      funext t X
      exact body_entropy e b v k t hbalance X
    rw [hM,he] at ht
    exact ⟨ht.space,ht.time,ht.inequality⟩

end EmpiricalConsistency

end Consistency

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {d : ℕ} [NeZero d] {lo hi K L R : ℝ}
  {b : ℝ → ℝ → E → E} {s₀ : Law E → ℝ} {G : Law E → E → ℝ}

/-- Existence for the empirical pilot, with a common compact state
interval, a jointly measurable representative, and integrable time slices.
No choice of norm for the intrinsic derivative bound is needed. -/
theorem empirical_solution_with_range (N : ℕ) [NeZero N]
    (e : OrthonormalBasis (Fin d) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) :
    ∃ (a c : ℝ) (v : ℝ → (Fin N → E) → ℝ),
      (0 : ℝ) ∈ Set.Icc a c ∧ Set.Icc a c ⊆ Set.Ioo lo hi ∧
      Measurable (fun z : ℝ × (Fin N → E) => v z.1 z.2) ∧
      (∀ t X, v t X ∈ Set.Icc a c) ∧
      (∀ t, 0 ≤ t → Integrable (v t) (configurationLebesgue N e)) ∧
      KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v := by
  obtain ⟨a,c,δ,v,h0,hsub,hd,hl,hv,hi⟩ := empirical_compactness N e hI hs hb
  exact ⟨a,c,v,h0,hsub,hv.measurable,hv.values,hv.integrable,
    Consistency.solution_of_limit hI hs hb hsub hd hl hv hi⟩

/-- In particular, the hypotheses defining a solution in a proposed
counterexample can be realized by an actual entropy solution. -/
theorem empirical_solution_exists (N : ℕ) [NeZero N]
    (e : OrthonormalBasis (Fin d) ℝ E) (hI : (0 : ℝ) ∈ Set.Ioo lo hi)
    (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L) :
    ∃ v : ℝ → (Fin N → E) → ℝ,
      KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v := by
  obtain ⟨_,_,v,_,_,_,_,_,hv⟩ := empirical_solution_with_range N e hI hs hb
  exact ⟨v,hv⟩

end Existence

end FluxScheme

end

end FE260


namespace FE260.PilotVerdict

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
  {N : ℕ} [NeZero N]

/-- The null set is chosen separately at each terminal time. At every
remaining configuration the selected trial is feasible, admits a frozen
trajectory, and satisfies the response identity along every such trajectory. -/
def Selects (μ : Measure (Fin N → E)) (I : Set ℝ) (s₀ : Law E → ℝ)
    (b : ℝ → ℝ → E → E) (v : ℝ → (Fin N → E) → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ᵐ X ∂μ,
    v T X ∈ I ∧ (∃ Y, IsFrozenTrajectory b T X (v T X) Y) ∧
      ∀ Y, IsFrozenTrajectory b T X (v T X) Y →
        v T X = s₀ (Law.empirical (Y 0))

theorem obstruction_excludes_selection {μ : Measure (Fin N → E)} {I : Set ℝ}
    {s₀ : Law E → ℝ} {b : ℝ → ℝ → E → E} {v : ℝ → (Fin N → E) → ℝ}
    (hf : UniqueResponseFailure μ I s₀ b v) : ¬ Selects μ I s₀ b v := by
  intro hv
  obtain ⟨a, ha, δ, T, U, hδ, hT, hTU, hU, hbad⟩ := hf
  obtain ⟨O, hO, hresponse, hpos⟩ := hbad T ⟨le_rfl, hTU⟩
  have hsel := hv T (zero_lt_one.trans_le hT)
  apply hpos.ne'
  refine measure_mono_null ?_ (ae_iff.mp hsel)
  intro X hX hgood
  obtain ⟨Y, hY⟩ := hgood.2.1
  have hmis : FrozenMismatch I s₀ b T X (v T X) := hX.2.2
  exact hmis.2.2 Y hY (hgood.2.2 Y hY)

/-- A single scalar coordinate requires both one particle and one spatial
dimension. The scalar selection proof does not use a derivative bound. -/
theorem scalar [Nontrivial E] {d : ℕ} [NeZero d]
    {e : OrthonormalBasis (Fin d) ℝ E} {lo hi R K L : ℝ}
    {s₀ : Law E → ℝ} {G : Law E → E → ℝ} {b : ℝ → ℝ → E → E}
    {v : ℝ → (Fin N → E) → ℝ} (hdim : d * N = 1)
    (hI : (0 : ℝ) ∈ Set.Ioo lo hi) (hs : PilotInitial (Set.Ioo lo hi) s₀ G R)
    (hb : PilotVelocity (Set.Ioo lo hi) e b K L)
    (hv : KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v) :
    Selects (configurationLebesgue N e) (Set.Ioo lo hi) s₀ b v := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hn : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hd' := Nat.mul_le_mul_left d hn
  have hn' := Nat.mul_le_mul_right N hd
  rw [mul_one, hdim] at hd'
  rw [one_mul, hdim] at hn'
  have ed : d = 1 := le_antisymm hd' hd
  have en : N = 1 := le_antisymm hn' hn
  subst d
  subst N
  exact OrderedScalar.scalar_nash_without_gradient_bound hI hs hb hv

end FE260.PilotVerdict

open FE260

set_option maxHeartbeats 1800000 in
/-- The empirical Nash question with both interpretations of boundedness.
The first clause includes existence for all pilot data. The second classifies
universal selection under the uniform L² bound. The third gives one choice
of primitives for every particle count with more than one scalar coordinate. -/
theorem resolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
    {d : ℕ} [NeZero d] (e : OrthonormalBasis (Fin d) ℝ E)
    {lo hi : ℝ} (hI : (0 : ℝ) ∈ Set.Ioo lo hi) :
    (∀ (N : ℕ) [NeZero N] (s₀ : Law E → ℝ) (G : Law E → E → ℝ)
        (b : ℝ → ℝ → E → E) (R K L : ℝ),
      PilotInitial (Set.Ioo lo hi) s₀ G R → PilotVelocity (Set.Ioo lo hi) e b K L →
      (∃ v : ℝ → (Fin N → E) → ℝ,
        KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v) ∧
      ((∃ C : ℝ, ∀ m : Law E, ∀ y : E, ‖fderiv ℝ (G m) y‖ ≤ C) →
        (∀ m : Law E, s₀ m = 0) ∧
        ∀ v : ℝ → (Fin N → E) → ℝ,
          KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v →
          (∀ T : ℝ, 0 < T → ∀ᵐ X ∂configurationLebesgue N e, v T X = 0) ∧
          PilotVerdict.Selects (configurationLebesgue N e) (Set.Ioo lo hi) s₀ b v)) ∧
    (∀ (N : ℕ) [NeZero N],
      (∀ (s₀ : Law E → ℝ) (G : Law E → E → ℝ) (b : ℝ → ℝ → E → E) (R B K L : ℝ),
        PilotInitial (Set.Ioo lo hi) s₀ G R → IntrinsicL2Bound G B →
        PilotVelocity (Set.Ioo lo hi) e b K L → ∀ v : ℝ → (Fin N → E) → ℝ,
          KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v →
          PilotVerdict.Selects (configurationLebesgue N e) (Set.Ioo lo hi) s₀ b v) ↔
        d * N = 1) ∧
    (∃ (s₀ : Law E → ℝ) (G : Law E → E → ℝ) (b : ℝ → ℝ → E → E) (R B K L : ℝ),
      PilotInitial (Set.Ioo lo hi) s₀ G R ∧ IntrinsicL2Bound G B ∧
      PilotVelocity (Set.Ioo lo hi) e b K L ∧
      ∀ (N : ℕ) [NeZero N], 1 < d * N →
        (∃ v : ℝ → (Fin N → E) → ℝ,
          KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v) ∧
        ∀ v : ℝ → (Fin N → E) → ℝ,
          KruzhkovSolution (configurationLebesgue N e) (Set.Ioo lo hi) e s₀ b v →
          UniqueResponseFailure (configurationLebesgue N e) (Set.Ioo lo hi) s₀ b v ∧
          ¬ PilotVerdict.Selects (configurationLebesgue N e) (Set.Ioo lo hi) s₀ b v) := by
  have he : 0 < ‖e 0‖ := by
    rw [e.orthonormal.1 0]
    exact zero_lt_one
  letI : Nontrivial E := ⟨⟨e 0, 0, norm_pos_iff.mp he⟩⟩
  obtain ⟨s₁, G₁, b₁, R₁, B₁, K₁, L₁, hs₁, hG₁, hb₁, hbad⟩ :=
    higher_dimension_L2_unique_response_obstruction e hI
  refine ⟨?_, ?_, ?_⟩
  · intro N instN s₀ G b R K L hs hb
    refine ⟨FluxScheme.empirical_solution_exists N e hI hs hb, ?_⟩
    rintro ⟨C, hC⟩
    have hc : 0 ≤ C := (norm_nonneg _).trans (hC (Law.point (0 : E)) 0)
    have hG : IntrinsicBound G C := ⟨hc, hs.spatial, hC⟩
    refine ⟨zero_of_pointwise_intrinsic_bound hs.linear hG hs.cutoff, ?_⟩
    intro v hv
    have h := empirical_nash_pointwise e hI hs hG hb hv
    refine ⟨fun T ht => (h T ht).mono fun X hx => hx.1, ?_⟩
    intro T ht
    exact (h T ht).mono fun X hx =>
      ⟨hx.2.1, hb.exists_frozen_trajectory hx.2.1 ht.le X, hx.2.2.1⟩
  · intro N instN
    constructor
    · intro hall
      have hp : 1 ≤ d * N := Nat.pos_of_ne_zero (mul_ne_zero (NeZero.ne d) (NeZero.ne N))
      rcases lt_or_eq_of_le hp with hbig | hone
      · obtain ⟨v, hv⟩ := FluxScheme.empirical_solution_exists N e hI hs₁ hb₁
        have hsel := hall s₁ G₁ b₁ R₁ B₁ K₁ L₁ hs₁ hG₁ hb₁ v hv
        exact (PilotVerdict.obstruction_excludes_selection (hbad N hbig v hv) hsel).elim
      · exact hone.symm
    · intro hdim s₀ G b R B K L hs hG hb v hv
      exact PilotVerdict.scalar hdim hI hs hb hv
  · refine ⟨s₁, G₁, b₁, R₁, B₁, K₁, L₁, hs₁, hG₁, hb₁, ?_⟩
    intro N instN hbig
    refine ⟨FluxScheme.empirical_solution_exists N e hI hs₁ hb₁, ?_⟩
    intro v hv
    have hf := hbad N hbig v hv
    exact ⟨hf, PilotVerdict.obstruction_excludes_selection hf⟩

#print axioms resolution
