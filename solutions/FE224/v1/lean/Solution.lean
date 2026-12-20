
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace FE224

/-- Two bidders use the same rule with their own coordinate first. -/
def value (x y : ℝ) : ℝ := 9 * (x + y - x * y) + max x y

theorem value_symm (x y : ℝ) : value x y = value y x := by
  unfold value
  rw [max_comm x y]
  ring

theorem value_bounds (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ value x y ∧ value x y ≤ 10 := by
  unfold value
  constructor
  · nlinarith [le_max_left x y, mul_nonneg hx0 (sub_nonneg.mpr hy1)]
  · nlinarith [max_le hx1 hy1, mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]

theorem value_mono_left {x z y : ℝ} (hx : x ≤ z) (hy : y ≤ 1) :
    value x y ≤ value z y := by
  have hm : max x y ≤ max z y :=
    max_le (hx.trans (le_max_left z y)) (le_max_right z y)
  unfold value
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem value_mono_right {x y z : ℝ} (hy : y ≤ z) (hx : x ≤ 1) :
    value x y ≤ value x z := by
  rw [value_symm x y, value_symm x z]
  exact value_mono_left hy hx

theorem value_bottom (y : ℝ) (hy : 0 ≤ y) : value 0 y = 10 * y := by
  unfold value
  rw [max_eq_right hy]
  ring

theorem value_split (x y : ℝ) :
    value x y = 10 * y + 9 * x * (1 - y) + max (x - y) 0 := by
  unfold value
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    ring

inductive Tier where
  | low
  | mid
  | high

def tier (r : ℝ) : Tier :=
  if r < 1 / 3 then .low else if r < 2 / 3 then .mid else .high

def weight : Tier → Tier → ℝ
  | .low, .low => 1 / 2
  | .low, .mid => 3 / 5
  | .low, .high => 0
  | .mid, .low => 2 / 5
  | .mid, .mid => 1 / 2
  | .mid, .high => 1
  | .high, .low => 1
  | .high, .mid => 0
  | .high, .high => 1 / 2

def fee : Tier → ℝ
  | .low => 23 / 18
  | .mid => 139 / 36
  | .high => 107 / 45

def alloc (r s : ℝ) : ℝ := weight (tier r) (tier s)

def charge (r _s : ℝ) : ℝ := fee (tier r)

theorem allocation_feasible (r s : ℝ) :
    0 ≤ alloc r s ∧ alloc r s ≤ 1 ∧ alloc r s + alloc s r = 1 := by
  unfold alloc
  cases tier r <;> cases tier s <;> norm_num [weight]

theorem allocation_depends_on_own_report : alloc 0 0 ≠ alloc 1 0 := by
  norm_num [alloc, tier, weight]

/-- Closed form for the value integral on a band of opponent signals. -/
def band (x a b : ℝ) : ℝ :=
  5 * (b ^ 2 - a ^ 2) + 9 * x * ((b - a) - (b ^ 2 - a ^ 2) / 2) +
    ((max (x - a) 0) ^ 2 - (max (x - b) 0) ^ 2) / 2

/-- The proposed expression for a type's net payoff from a given row. -/
def net (x : ℝ) (j : Tier) : ℝ :=
  weight j .low * band x 0 (1 / 3) +
  weight j .mid * band x (1 / 3) (2 / 3) +
  weight j .high * band x (2 / 3) 1 - fee j

theorem gap_mid_low (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    net x .mid - net x .low =
      (x - 1 / 3) * (5 / 3 - x) / 20 + 11 / 20 * (max (x - 2 / 3) 0) ^ 2 := by
  simp only [net, band, weight, fee, sub_zero, max_eq_left h0,
    max_eq_right (sub_nonpos.mpr h1)]
  ring

theorem gap_high_mid (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    net x .high - net x .mid =
      -73 / 180 + x / 2 + 3 / 10 * x ^ 2 - 11 / 20 * (max (x - 1 / 3) 0) ^ 2 := by
  simp only [net, band, weight, fee, sub_zero, max_eq_left h0,
    max_eq_right (sub_nonpos.mpr h1)]
  ring

/-- All three available rows are compared at every true type, including ties. -/
theorem best_tier (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (j : Tier) :
    net x j ≤ net x (tier x) := by
  unfold tier
  by_cases hL : x < 1 / 3
  · rw [ite_eq_left hL]
    have hml : net x .mid ≤ net x .low := by
      apply sub_nonpos.mp
      rw [gap_mid_low x h0 h1, max_eq_right (show x - 2 / 3 ≤ 0 by linarith)]
      have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hL.le)
        (show 0 ≤ 5 / 3 - x by linarith)
      nlinarith
    have hhm : net x .high ≤ net x .mid := by
      apply sub_nonpos.mp
      rw [gap_high_mid x h0 h1]
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), sq_nonneg (max (x - 1 / 3) 0)]
    cases j with
    | low => exact le_rfl
    | mid => exact hml
    | high => exact hhm.trans hml
  · rw [ite_eq_right hL]
    have ha : 1 / 3 ≤ x := le_of_not_gt hL
    have hlm : net x .low ≤ net x .mid := by
      apply sub_nonneg.mp
      rw [gap_mid_low x h0 h1]
      have hp := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 5 / 3 - x by linarith)
      linarith [sq_nonneg (max (x - 2 / 3) 0)]
    have hg : net x .high - net x .mid = (x - 2 / 3) * (14 / 5 - x) / 4 := by
      rw [gap_high_mid x h0 h1, max_eq_left (sub_nonneg.mpr ha)]
      ring
    have hb : 0 ≤ 14 / 5 - x := by linarith
    by_cases hM : x < 2 / 3
    · rw [ite_eq_left hM]
      have hhm : net x .high ≤ net x .mid := by
        apply sub_nonpos.mp
        rw [hg]
        linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hM.le) hb]
      cases j with
      | low => exact hlm
      | mid => exact le_rfl
      | high => exact hhm
    · rw [ite_eq_right hM]
      have hmh : net x .mid ≤ net x .high := by
        apply sub_nonneg.mp
        rw [hg]
        linarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt hM)) hb]
      cases j with
      | low => exact hlm.trans hmh
      | mid => exact hmh
      | high => exact le_rfl

theorem net_truthful (x r : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    net x (tier r) ≤ net x (tier x) :=
  best_tier x h0 h1 (tier r)

theorem net_ir (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ net x (tier x) := by
  apply le_trans _ (best_tier x h0 h1 .low)
  have he : net x .low = 43 / 20 * x + x ^ 2 / 4 +
      (max (x - 1 / 3) 0) ^ 2 / 20 - 3 / 10 * (max (x - 2 / 3) 0) ^ 2 := by
    simp only [net, band, weight, fee, sub_zero, max_eq_left h0,
      max_eq_right (sub_nonpos.mpr h1)]
    ring
  rw [he]
  have hz : 0 ≤ max (x - 2 / 3) 0 := le_max_right _ _
  have hzx : max (x - 2 / 3) 0 ≤ x := max_le (by linarith) h0
  have hs := mul_nonneg hz (sub_nonneg.mpr (hzx.trans h1))
  nlinarith [sq_nonneg x, sq_nonneg (max (x - 1 / 3) 0)]

theorem revenue_arithmetic :
    2 * (fee .low / 3 + fee .mid / 3 + fee .high / 3) = 451 / 90 ∧
    (5 : ℝ) < 451 / 90 := by
  norm_num [fee]

end FE224


namespace FE224

open MeasureTheory Set
open scoped ENNReal Topology

/-- Each bidder's signal has Lebesgue law restricted to the closed unit interval. -/
def prior : Measure ℝ := volume.restrict (Icc 0 1)

instance prior_probability : IsProbabilityMeasure prior where
  measure_univ := by simp [prior, Real.volume_Icc]

/-- The product law implements independent draws from the same prior. -/
def joint : Measure (ℝ × ℝ) := prior.prod prior

theorem iid_rectangle (s t : Set ℝ) :
    joint (s ×ˢ t) = prior s * prior t := by
  rw [joint, Measure.prod_prod]

def density (_ : ℝ) : ℝ := 1

def cdf (x : ℝ) : ℝ := (prior (Iic x)).toReal

theorem prior_density (s : Set ℝ) (hs : MeasurableSet s) :
    prior s = ∫⁻ x in s ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (density x) := by
  rw [prior, Measure.restrict_apply hs]
  simp [density]

theorem density_regular : Continuous density ∧ ∀ x, 0 < density x ∧ density x ≤ 1 := by
  exact ⟨continuous_const, fun _ => ⟨zero_lt_one, le_rfl⟩⟩

theorem cdf_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cdf x = x := by
  have he : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x := by
    ext z
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hx.2⟩⟩
  rw [cdf, prior, Measure.restrict_apply measurableSet_Iic, he, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal hx.1]

theorem prior_mem : ∀ᵐ x ∂prior, x ∈ Icc (0 : ℝ) 1 := by
  unfold prior
  exact ae_restrict_mem measurableSet_Icc

theorem value_continuous : Continuous (fun p : ℝ × ℝ => value p.1 p.2) := by
  unfold value
  fun_prop

theorem value_continuous_right (x : ℝ) : Continuous (value x) := by
  unfold value
  fun_prop

/-- The two closed half-planes cover the domain, with globally C¹ extensions. -/
theorem value_piecewise :
    ∃ L H : ℝ × ℝ → ℝ, ContDiff ℝ 1 L ∧ ContDiff ℝ 1 H ∧
      (∀ x y : ℝ, x ≤ y → value x y = L (x, y)) ∧
      (∀ x y : ℝ, y ≤ x → value x y = H (x, y)) := by
  refine ⟨fun p => 9 * (p.1 + p.2 - p.1 * p.2) + p.2,
    fun p => 9 * (p.1 + p.2 - p.1 * p.2) + p.1, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro x y h
    simp [value, max_eq_right h]
  · intro x y h
    simp [value, max_eq_left h]

/-- Own coordinate is written first for each bidder. -/
def rent (x y : ℝ) : ℝ :=
  ((1 - cdf x) / density x) * deriv (fun z => value z y) x

theorem rent_gap {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (h : y < x) :
    rent x y - rent y x = 1 - x := by
  have ht : HasDerivAt (fun z => value z y) (9 * (1 - y) + 1) x := by
    have hi := hasDerivAt_id' x
    have hp : HasDerivAt (fun z : ℝ => 9 * (z + y - z * y) + z)
        (9 * (1 - y) + 1) x := by
      have hd := (((hi.add_const y).sub (hi.mul_const y)).const_mul 9).add hi
      simp only [one_mul] at hd
      exact hd
    apply hp.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with z hz
    rw [value, max_eq_left (le_of_lt hz)]
  have hb : HasDerivAt (fun z => value z x) (9 * (1 - x)) y := by
    have hi := hasDerivAt_id' y
    have hp : HasDerivAt (fun z : ℝ => 9 * (z + x - z * x) + x)
        (9 * (1 - x)) y := by
      have hd := (((hi.add_const x).sub (hi.mul_const x)).const_mul 9).add_const x
      simp only [one_mul] at hd
      exact hd
    apply hp.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with z hz
    rw [value, max_eq_right (le_of_lt hz)]
  unfold rent density
  rw [cdf_eq hx, cdf_eq hy, ht.deriv, hb.deriv]
  ring

theorem increasing_rents {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (h : y < x) : rent y x ≤ rent x y := by
  have hg := rent_gap hx hy h
  linarith [hx.2]

/-- Integration of an affine function using an explicit primitive. -/
theorem affine_integral (a b c d : ℝ) :
    (∫ z in a..b, c + d * z) =
      (c * b + d * (b * b) / 2) - (c * a + d * (a * a) / 2) := by
  let F : ℝ → ℝ := fun z => c * z + d * (z * z) / 2
  have hF (t : ℝ) : HasDerivAt F (c + d * t) t := by
    have hi := hasDerivAt_id' t
    have hp := (hi.const_mul c).add (((hi.mul hi).const_mul d).div_const 2)
    have he : c + d * (t + t) / 2 = c + d * t := by ring
    simp only [one_mul, mul_one, he] at hp
    exact hp
  have hc : Continuous (fun z : ℝ => c + d * z) := by fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hF t) (hc.intervalIntegrable a b)

theorem integral_band_left (x a b : ℝ) (hab : a ≤ b) (hbx : b ≤ x) :
    (∫ y in a..b, value x y) = band x a b := by
  calc
    _ = ∫ y in a..b, 10 * x + (9 - 9 * x) * y := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hab] at hy
      change value x y = 10 * x + (9 - 9 * x) * y
      rw [value, max_eq_left (hy.2.trans hbx)]
      ring
    _ = _ := by
      rw [affine_integral, band, max_eq_left (sub_nonneg.mpr (hab.trans hbx)),
        max_eq_left (sub_nonneg.mpr hbx)]
      ring

theorem integral_band_right (x a b : ℝ) (hab : a ≤ b) (hxa : x ≤ a) :
    (∫ y in a..b, value x y) = band x a b := by
  calc
    _ = ∫ y in a..b, 9 * x + (10 - 9 * x) * y := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hab] at hy
      change value x y = 9 * x + (10 - 9 * x) * y
      rw [value, max_eq_right (hxa.trans hy.1)]
      ring
    _ = _ := by
      rw [affine_integral, band, max_eq_right (sub_nonpos.mpr hxa),
        max_eq_right (sub_nonpos.mpr (hxa.trans hab))]
      ring

theorem integral_band (x a b : ℝ) (hab : a ≤ b) :
    (∫ y in a..b, value x y) = band x a b := by
  by_cases hl : b ≤ x
  · exact integral_band_left x a b hab hl
  by_cases hr : x ≤ a
  · exact integral_band_right x a b hab hr
  have hax : a ≤ x := (lt_of_not_ge hr).le
  have hxb : x ≤ b := (lt_of_not_ge hl).le
  have hv := value_continuous_right x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hv.intervalIntegrable a x) (hv.intervalIntegrable x b),
    integral_band_left x a x hax le_rfl, integral_band_right x x b hxb le_rfl]
  unfold band
  ring

theorem mean_value (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ y, value x y ∂prior) = 5 + 9 / 2 * x + x ^ 2 / 2 := by
  change (∫ y in Icc (0 : ℝ) 1, value x y) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show (0 : ℝ) ≤ 1 by norm_num), integral_band x 0 1 zero_le_one, band,
    sub_zero x, max_eq_left hx.1, max_eq_right (sub_nonpos.mpr hx.2)]
  ring

/-- Integrate all three report classes with their exact endpoint conventions. -/
theorem tier_expectation (g : Tier → ℝ → ℝ) (hc : ∀ j, Continuous (g j)) :
    Integrable (fun y => g (tier y) y) prior ∧
    (∫ y, g (tier y) y ∂prior) =
      (∫ y in (0 : ℝ)..(1 / 3), g .low y) +
      (∫ y in (1 / 3 : ℝ)..(2 / 3), g .mid y) +
      (∫ y in (2 / 3 : ℝ)..1, g .high y) := by
  let L : Set ℝ := Ico 0 (1 / 3)
  let M : Set ℝ := Ico (1 / 3) (2 / 3)
  let H : Set ℝ := Icc (2 / 3) 1
  let f : ℝ → ℝ := fun y => g (tier y) y
  have piece (j : Tier) (s : Set ℝ) (hs : MeasurableSet s)
      (hsub : s ⊆ Icc (0 : ℝ) 1) (hj : ∀ y ∈ s, tier y = j) :
      IntegrableOn f s volume ∧ (∫ y in s, f y) = ∫ y in s, g j y := by
    have he : f =ᵐ[volume.restrict s] g j := by
      filter_upwards [ae_restrict_mem hs] with y hy
      change g (tier y) y = g j y
      rw [hj y hy]
    have hi : IntegrableOn (g j) (Icc (0 : ℝ) 1) volume := (hc j).integrableOn_Icc
    have his : Integrable (g j) (volume.restrict s) := hi.mono_set hsub
    exact ⟨his.congr he.symm, integral_congr_ae he⟩
  have pl := piece .low L measurableSet_Ico
    (by intro y hy; exact ⟨hy.1, hy.2.le.trans (by norm_num)⟩)
    (by intro y hy; rw [tier, ite_eq_left hy.2])
  have pm := piece .mid M measurableSet_Ico
    (by intro y hy; exact ⟨le_trans (by norm_num) hy.1, hy.2.le.trans (by norm_num)⟩)
    (by intro y hy; rw [tier, ite_eq_right (not_lt.mpr hy.1), ite_eq_left hy.2])
  have ph := piece .high H measurableSet_Icc
    (by intro y hy; exact ⟨le_trans (by norm_num) hy.1, hy.2⟩)
    (by
      intro y hy
      have h : (1 : ℝ) / 3 ≤ y := (show (1 : ℝ) / 3 ≤ 2 / 3 by norm_num).trans hy.1
      rw [tier, ite_eq_right (not_lt.mpr h), ite_eq_right (not_lt.mpr hy.1)])
  have hd : Disjoint L M := by
    exact disjoint_left.mpr (fun _ hl hm => (not_lt.mpr hm.1) hl.2)
  have hd' : Disjoint (L ∪ M) H := by
    apply disjoint_left.mpr
    intro y hy hh
    rcases hy with hl | hm
    · have h : y < 2 / 3 := hl.2.trans (by norm_num)
      exact (not_lt.mpr hh.1) h
    · exact (not_lt.mpr hh.1) hm.2
  have he : Icc (0 : ℝ) 1 = (L ∪ M) ∪ H := by
    ext y
    constructor
    · intro hy
      by_cases h : y < 1 / 3
      · exact Or.inl (Or.inl ⟨hy.1, h⟩)
      by_cases h' : y < 2 / 3
      · exact Or.inl (Or.inr ⟨le_of_not_gt h, h'⟩)
      exact Or.inr ⟨le_of_not_gt h', hy.2⟩
    · rintro ((hl | hm) | hh)
      · exact ⟨hl.1, hl.2.le.trans (by norm_num)⟩
      · exact ⟨le_trans (by norm_num) hm.1, hm.2.le.trans (by norm_num)⟩
      · exact ⟨le_trans (by norm_num) hh.1, hh.2⟩
  change IntegrableOn f (Icc 0 1) volume ∧ (∫ y in Icc (0 : ℝ) 1, f y) = _
  rw [he]
  refine ⟨(pl.1.union pm.1).union ph.1, ?_⟩
  rw [setIntegral_union hd' (show MeasurableSet H from measurableSet_Icc)
      (pl.1.union pm.1) ph.1,
    setIntegral_union hd (show MeasurableSet M from measurableSet_Ico) pl.1 pm.1,
    pl.2, pm.2, ph.2,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num),
    intervalIntegral.integral_of_le (show (1 : ℝ) / 3 ≤ 2 / 3 by norm_num),
    intervalIntegral.integral_of_le (show (2 : ℝ) / 3 ≤ 1 by norm_num)]
  simp only [L, M, H, ← integral_Icc_eq_integral_Ico, ← integral_Icc_eq_integral_Ioc]

theorem fee_mean :
    Integrable (fun x => fee (tier x)) prior ∧
    (∫ x, fee (tier x) ∂prior) = fee .low / 3 + fee .mid / 3 + fee .high / 3 := by
  have h := tier_expectation (fun j _ => fee j) (fun _ => continuous_const)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem row_gross (x r : ℝ) :
    Integrable (fun y => alloc r y * value x y) prior ∧
    (∫ y, alloc r y * value x y ∂prior) = net x (tier r) + fee (tier r) := by
  have h := tier_expectation (fun j y => weight (tier r) j * value x y)
    (fun _ => continuous_const.mul (value_continuous_right x))
  refine ⟨h.1, ?_⟩
  unfold alloc
  rw [h.2]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_band x 0 (1 / 3) (by norm_num),
    integral_band x (1 / 3) (2 / 3) (by norm_num),
    integral_band x (2 / 3) 1 (by norm_num)]
  unfold net
  ring

/-- The opponent reports truthfully and is integrated with the independent prior. -/
def interim (q t : ℝ → ℝ → ℝ) (x r : ℝ) : ℝ :=
  ∫ y, q r y * value x y - t r y ∂prior

def BIC (q t : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, interim q t x r ≤ interim q t x x

def InterimIR (q t : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ interim q t x x

def TransferOK (t : ℝ → ℝ → ℝ) : Prop :=
  Integrable (fun p : ℝ × ℝ => t p.1 p.2) joint

/-- Each bidder's expected transfer uses own-coordinate-first notation. -/
def receipts (t : ℝ → ℝ → ℝ) : ℝ := ∫ p, t p.1 p.2 ∂joint

def revenue (t₁ t₂ : ℝ → ℝ → ℝ) : ℝ := receipts t₁ + receipts t₂

theorem interim_eq_net (x r : ℝ) : interim alloc charge x r = net x (tier r) := by
  have h := row_gross x r
  unfold interim charge
  rw [integral_sub h.1 (integrable_const (fee (tier r))), h.2]
  simp

theorem alloc_interim_integrable (x r : ℝ) :
    Integrable (fun y => alloc r y * value x y - charge r y) prior := by
  exact (row_gross x r).1.sub (integrable_const (fee (tier r)))

theorem alloc_bic : BIC alloc charge := by
  intro x hx r _
  rw [interim_eq_net, interim_eq_net]
  exact net_truthful x r hx.1 hx.2

theorem alloc_ir : InterimIR alloc charge := by
  intro x hx
  rw [interim_eq_net]
  exact net_ir x hx.1 hx.2

theorem charge_ok : TransferOK charge := by
  have hm : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (prior.prod prior) prior :=
    measurePreserving_fst
  exact hm.integrable_comp_of_integrable fee_mean.1

theorem charge_revenue : revenue charge charge = 451 / 90 := by
  have h : receipts charge = fee .low / 3 + fee .mid / 3 + fee .high / 3 := by
    have hi := charge_ok
    unfold TransferOK joint at hi
    unfold receipts joint
    rw [integral_prod _ hi]
    simpa [charge] using fee_mean.2
  unfold revenue
  rw [h, ← two_mul]
  exact revenue_arithmetic.1

/-- For a fixed allocation, interim payment is the only report-dependent term. -/
theorem fixed_payoff (q t : ℝ → ℝ → ℝ) {x r c : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hfix : ∀ y ∈ Icc (0 : ℝ) 1, q r y = c)
    (ht : Integrable (t r) prior) :
    interim q t x r = c * (5 + 9 / 2 * x + x ^ 2 / 2) - ∫ y, t r y ∂prior := by
  have hv : Integrable (value x) prior := (value_continuous_right x).integrableOn_Icc
  have he : (fun y => q r y * value x y - t r y) =ᵐ[prior]
      (fun y => c * value x y - t r y) := by
    filter_upwards [prior_mem] with y hy
    simp only [hfix y hy]
  unfold interim
  rw [integral_congr_ae he, integral_sub (hv.const_mul c) ht,
    integral_const_mul, mean_value x hx]

/-- No regularity of the payment section at the bottom report is needed.
    Fubini gives integrable sections almost everywhere. Any payment above the
    proposed bound would contradict IR on a positive-measure interval. -/
theorem fixed_upper (q t : ℝ → ℝ → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hfix : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, q r y = c)
    (ht : TransferOK t) (hb : BIC q t) (hi : InterimIR q t) :
    receipts t ≤ 5 * c := by
  unfold TransferOK joint at ht
  have hs : ∀ᵐ r ∂prior, Integrable (t r) prior :=
    ((integrable_prod_iff ht.aestronglyMeasurable).mp ht).1
  have pay_le (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (htr : Integrable (t r) prior)
      (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (htx : Integrable (t x) prior) :
      (∫ y, t r y ∂prior) ≤ c * (5 + 9 / 2 * x + x ^ 2 / 2) := by
    have hu := hb r hr x hx
    have hv := hi x hx
    rw [fixed_payoff q t hr (hfix x hx) htx, fixed_payoff q t hr (hfix r hr) htr] at hu
    rw [fixed_payoff q t hx (hfix x hx) htx] at hv
    linarith
  have hle : ∀ᵐ r ∂prior, (∫ y, t r y ∂prior) ≤ 5 * c := by
    filter_upwards [prior_mem, hs] with r hr htr
    by_contra hbad
    let p : ℝ := ∫ y, t r y ∂prior
    have hp : 0 < p - 5 * c := sub_pos.mpr (lt_of_not_ge hbad)
    let d : ℝ := min 1 ((p - 5 * c) / 10)
    have hd : 0 < d := lt_min zero_lt_one (div_pos hp (by norm_num))
    have hd1 : d ≤ 1 := min_le_left _ _
    have hd2 : d ≤ (p - 5 * c) / 10 := min_le_right _ _
    have hzero : prior (Icc 0 d) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hs)
      intro x hx
      change ¬Integrable (t x) prior
      intro htx
      have hx1 : x ≤ 1 := hx.2.trans hd1
      have hl : p ≤ c * (5 + 9 / 2 * x + x ^ 2 / 2) :=
        pay_le r hr htr x ⟨hx.1, hx1⟩ htx
      have hu : 5 + 9 / 2 * x + x ^ 2 / 2 ≤ 5 + 5 * x := by
        nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx1)]
      have hk := hl.trans (mul_le_mul_of_nonneg_left hu hc0)
      have hh := mul_le_mul_of_nonneg_right hc1 hx.1
      linarith [hx.2]
    have hsub : Icc (0 : ℝ) d ⊆ Icc 0 1 := fun _ hy => ⟨hy.1, hy.2.trans hd1⟩
    rw [prior, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
      Real.volume_Icc, sub_zero] at hzero
    exact (ENNReal.ofReal_pos.mpr hd).ne' hzero
  have hint : Integrable (fun r => ∫ y, t r y ∂prior) prior := ht.integral_prod_left
  unfold receipts joint
  rw [integral_prod _ ht]
  simpa using integral_mono_ae hint (integrable_const (5 * c)) hle

/-- A constant share or payment, independent of both reports. -/
def flat (c : ℝ) (_ _ : ℝ) : ℝ := c

theorem flat_payoff (c p x r : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    interim (flat c) (flat p) x r = c * (5 + 9 / 2 * x + x ^ 2 / 2) - p := by
  simpa [flat] using (fixed_payoff (flat c) (flat p) (x := x) (r := r) (c := c)
    hx (fun _ _ => rfl) (integrable_const p))

theorem flat_attains (c : ℝ) (hc : 0 ≤ c) :
    BIC (flat c) (flat (5 * c)) ∧ InterimIR (flat c) (flat (5 * c)) ∧
    TransferOK (flat (5 * c)) ∧ receipts (flat (5 * c)) = 5 * c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx r _
    exact le_of_eq ((flat_payoff c (5 * c) x r hx).trans
      (flat_payoff c (5 * c) x x hx).symm)
  · intro x hx
    rw [flat_payoff c (5 * c) x x hx]
    have hu : 5 ≤ 5 + 9 / 2 * x + x ^ 2 / 2 := by
      nlinarith [hx.1, sq_nonneg x]
    linarith [mul_le_mul_of_nonneg_left hu hc]
  · unfold TransferOK joint flat
    exact integrable_const _
  · simp [receipts, joint, flat]

end FE224



namespace FE224

open MeasureTheory Set
open scoped ENNReal

abbrev Rule := ℝ → ℝ → ℝ
abbrev signals : Set ℝ := Icc (0 : ℝ) 1

theorem zero_signal : (0 : ℝ) ∈ signals := ⟨le_rfl, zero_le_one⟩

/-- The primitives of the symmetric two-bidder counterexample. The two
    coordinate derivatives refer to the same common-value function. -/
structure UniformPrimitives (μ : Measure ℝ) (P : Measure (ℝ × ℝ))
    (f F : ℝ → ℝ) (v : Rule) : Prop where
  compact : IsCompact signals
  marginal : IsProbabilityMeasure μ
  pairProbability : IsProbabilityMeasure P
  supported : ∀ᵐ x ∂μ, x ∈ signals
  independent : P = μ.prod μ
  rectangles : ∀ s t : Set ℝ, P (s ×ˢ t) = μ s * μ t
  densityLaw : ∀ s : Set ℝ, MeasurableSet s →
    μ s = ∫⁻ x in s ∩ signals, ENNReal.ofReal (f x)
  densityRegular : Continuous f ∧ ∃ C : ℝ, ∀ x ∈ signals, 0 < f x ∧ f x ≤ C
  cdfLaw : ∀ x, F x = (μ (Iic x)).toReal
  uniformLaw : ∀ x ∈ signals, F x = x
  symmetric : ∀ x y, v x y = v y x
  valueBounds : ∃ B : ℝ, ∀ x ∈ signals, ∀ y ∈ signals, 0 ≤ v x y ∧ v x y ≤ B
  monotoneFirst : ∀ x ∈ signals, ∀ z ∈ signals, ∀ y ∈ signals,
    x ≤ z → v x y ≤ v z y
  monotoneSecond : ∀ x ∈ signals, ∀ y ∈ signals, ∀ z ∈ signals,
    y ≤ z → v x y ≤ v x z
  continuousValue : Continuous (fun p : ℝ × ℝ => v p.1 p.2)
  piecewiseC1 : ∃ L H : ℝ × ℝ → ℝ, ContDiff ℝ 1 L ∧ ContDiff ℝ 1 H ∧
    (∀ x y : ℝ, x ≤ y → v x y = L (x, y)) ∧
    (∀ x y : ℝ, y ≤ x → v x y = H (x, y))
  rentOrder : ∀ x ∈ signals, ∀ y ∈ signals,
    (y < x → ((1 - F y) / f y) * deriv (fun z => v x z) y ≤
      ((1 - F x) / f x) * deriv (fun z => v z y) x) ∧
    (x < y → ((1 - F x) / f x) * deriv (fun z => v z y) x ≤
      ((1 - F y) / f y) * deriv (fun z => v x z) y)

theorem uniform_primitives : UniformPrimitives prior joint density cdf value where
  compact := isCompact_Icc
  marginal := prior_probability
  pairProbability := by
    unfold joint
    infer_instance
  supported := prior_mem
  independent := rfl
  rectangles := iid_rectangle
  densityLaw := prior_density
  densityRegular := ⟨density_regular.1, 1, fun x _ => density_regular.2 x⟩
  cdfLaw := fun _ => rfl
  uniformLaw := fun _ hx => cdf_eq hx
  symmetric := value_symm
  valueBounds := ⟨10, fun x hx y hy => value_bounds x y hx.1 hx.2 hy.1 hy.2⟩
  monotoneFirst := fun _ _ _ _ _ hy h => value_mono_left h hy.2
  monotoneSecond := fun _ hx _ _ _ _ h => value_mono_right h hx.2
  continuousValue := value_continuous
  piecewiseC1 := value_piecewise
  rentOrder := by
    intro x hx y hy
    have he : (fun z => value x z) = (fun z => value z x) := funext (value_symm x)
    rw [he]
    exact ⟨increasing_rents hx hy, increasing_rents hy hx⟩

/-- In a common ordering of coordinates, bidder two's true signal occupies
    the second coordinate. Symmetry justifies the own-coordinate-first convention. -/
theorem interim_second (q t : Rule) (x r : ℝ) :
    interim q t x r = ∫ y, q r y * value y x - t r y ∂prior := by
  unfold interim
  apply integral_congr_ae
  filter_upwards [prior_mem] with y _
  rw [value_symm x y]

/-- Expected total transfers at the truthful profile in the original ordering. -/
def expectedTotal (t₁ t₂ : Rule) : ℝ :=
  ∫ p, t₁ p.1 p.2 + t₂ p.2 p.1 ∂joint

theorem expectedTotal_eq {t₁ t₂ : Rule} (h₁ : TransferOK t₁) (h₂ : TransferOK t₂) :
    expectedTotal t₁ t₂ = revenue t₁ t₂ := by
  unfold TransferOK joint at h₁ h₂
  have hi : Integrable (fun p : ℝ × ℝ => t₂ p.2 p.1) (prior.prod prior) :=
    h₂.swap
  have he : (∫ p, t₂ p.2 p.1 ∂(prior.prod prior)) =
      (∫ p, t₂ p.1 p.2 ∂(prior.prod prior)) := by
    rw [integral_prod_symm _ hi, integral_prod _ h₂]
  unfold expectedTotal revenue receipts joint
  rw [integral_add h₁ hi, he]

/-- Exactly one unit is awarded at every report profile. -/
def FullAllocation (q₁ q₂ : Rule) : Prop :=
  ∀ x ∈ signals, ∀ y ∈ signals,
    0 ≤ q₁ x y ∧ 0 ≤ q₂ y x ∧ q₁ x y + q₂ y x = 1

/-- Each bidder's rule and transfers may differ. Both use own report first. -/
structure Admissible (q₁ q₂ t₁ t₂ : Rule) : Prop where
  efficient : FullAllocation q₁ q₂
  transfer₁ : TransferOK t₁
  transfer₂ : TransferOK t₂
  bic₁ : BIC q₁ t₁
  bic₂ : BIC q₂ t₂
  ir₁ : InterimIR q₁ t₁
  ir₂ : InterimIR q₂ t₂

/-- Explicit existence of the interim expectations, including both endpoints. -/
def FiniteInterim (q t : Rule) : Prop :=
  ∀ x ∈ signals, ∀ r ∈ signals,
    Integrable (fun y => q r y * value x y - t r y) prior

/-- This allows dependence on the opponent's report. -/
def OwnIndependent (q : Rule) : Prop :=
  ∀ r ∈ signals, ∀ r' ∈ signals, ∀ y ∈ signals, q r y = q r' y

theorem flat_independent (c : ℝ) : OwnIndependent (flat c) := by
  intro _ _ _ _ _ _
  rfl

/-- With two bidders, feasibility turns own-report independence into
    constant shares. No symmetry of either rule is required. -/
theorem independent_is_fixed {q₁ q₂ : Rule} (hf : FullAllocation q₁ q₂)
    (h₁ : OwnIndependent q₁) (h₂ : OwnIndependent q₂) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ c + d = 1 ∧
      (∀ r ∈ signals, ∀ y ∈ signals, q₁ r y = c) ∧
      (∀ r ∈ signals, ∀ y ∈ signals, q₂ r y = d) := by
  obtain ⟨hc, hd, hs⟩ := hf 0 zero_signal 0 zero_signal
  refine ⟨q₁ 0 0, q₂ 0 0, hc, hd, hs, ?_, ?_⟩
  · intro x hx y hy
    have ha := (hf 0 zero_signal y hy).2.2
    have hb := h₂ y hy 0 zero_signal 0 zero_signal
    rw [h₁ x hx 0 zero_signal y hy]
    linarith
  · intro y hy x hx
    have ha := (hf x hx 0 zero_signal).2.2
    have hb := h₁ x hx 0 zero_signal 0 zero_signal
    rw [h₂ y hy 0 zero_signal x hx]
    linarith

/-- The upper bound allows arbitrary jointly integrable transfer rules.
    In particular, it does not impose constant payments. -/
theorem independent_bound {q₁ q₂ t₁ t₂ : Rule} (ha : Admissible q₁ q₂ t₁ t₂)
    (h₁ : OwnIndependent q₁) (h₂ : OwnIndependent q₂) :
    expectedTotal t₁ t₂ ≤ 5 := by
  obtain ⟨c, d, hc, hd, hs, hf₁, hf₂⟩ := independent_is_fixed ha.efficient h₁ h₂
  have hu := fixed_upper q₁ t₁ c hc (by linarith) hf₁ ha.transfer₁ ha.bic₁ ha.ir₁
  have hv := fixed_upper q₂ t₂ d hd (by linarith) hf₂ ha.transfer₂ ha.bic₂ ha.ir₂
  rw [expectedTotal_eq ha.transfer₁ ha.transfer₂, revenue]
  linarith

theorem flat_payoffs_finite (c p : ℝ) : FiniteInterim (flat c) (flat p) := by
  intro x _ r _
  have hv : Integrable (value x) prior := (value_continuous_right x).integrableOn_Icc
  exact (hv.const_mul c).sub (integrable_const p)

/-- The highest report-independent charge is exactly the bottom type's
    gross expected payoff. -/
theorem flat_ir_iff (c p : ℝ) (hc : 0 ≤ c) :
    InterimIR (flat c) (flat p) ↔ p ≤ 5 * c := by
  constructor
  · intro hi
    have h := hi 0 zero_signal
    rw [flat_payoff c p 0 0 zero_signal] at h
    linarith
  · intro hp x hx
    have h := (flat_attains c hc).2.1 x hx
    rw [flat_payoff c (5 * c) x x hx] at h
    rw [flat_payoff c p x x hx]
    linarith

theorem flat_pair_attains (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : c + d = 1) :
    Admissible (flat c) (flat d) (flat (5 * c)) (flat (5 * d)) ∧
    expectedTotal (flat (5 * c)) (flat (5 * d)) = 5 := by
  obtain ⟨bc, ic, tc, rc⟩ := flat_attains c hc
  obtain ⟨bd, id', td, rd⟩ := flat_attains d hd
  refine ⟨⟨?_, tc, td, bc, bd, ic, id'⟩, ?_⟩
  · intro _ _ _ _
    exact ⟨hc, hd, hs⟩
  · rw [expectedTotal_eq tc td, revenue, rc, rd]
    linarith

/-- Expected payment conditional on reports when only the winner pays p. -/
def winnerBill (q : Rule) (p : ℝ) : Rule := fun r y => p * q r y

theorem uniform_benchmark :
    Admissible (flat (1 / 2)) (flat (1 / 2)) (flat (5 / 2)) (flat (5 / 2)) ∧
    expectedTotal (flat (5 / 2)) (flat (5 / 2)) = 5 ∧
    (∀ p : ℝ, InterimIR (flat (1 / 2)) (flat p) ↔ p ≤ 5 / 2) ∧
    (∀ p : ℝ, InterimIR (flat (1 / 2)) (winnerBill (flat (1 / 2)) p) ↔ p ≤ 5) := by
  have h := flat_pair_attains (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have he : 5 * (1 / 2 : ℝ) = 5 / 2 := by ring
  rw [he] at h
  refine ⟨h.1, h.2, ?_, ?_⟩
  · intro p
    simpa only [he] using flat_ir_iff (1 / 2) p (by norm_num)
  · intro p
    change InterimIR (flat (1 / 2)) (flat (p * (1 / 2))) ↔ p ≤ 5
    rw [flat_ir_iff (1 / 2) (p * (1 / 2)) (by norm_num)]
    constructor <;> intro hp <;> linarith

private theorem measurable_tier_cases (u : ℝ × ℝ → ℝ) (hu : Measurable u)
    (g : Tier → ℝ × ℝ → ℝ) (hg : ∀ j, Measurable (g j)) :
    Measurable (fun p => g (tier (u p)) p) := by
  have hl : MeasurableSet {p | u p < 1 / 3} := measurableSet_lt hu measurable_const
  have hm : MeasurableSet {p | u p < 2 / 3} := measurableSet_lt hu measurable_const
  have he : (fun p => g (tier (u p)) p) = (fun p =>
      if u p < 1 / 3 then g .low p else
      if u p < 2 / 3 then g .mid p else g .high p) := by
    funext p
    by_cases ha : u p < 1 / 3
    · simp only [tier, ite_eq_left ha]
    · by_cases hb : u p < 2 / 3
      · simp only [tier, ite_eq_right ha, ite_eq_left hb]
      · simp only [tier, ite_eq_right ha, ite_eq_right hb]
  rw [he]
  exact Measurable.ite hl (hg .low) (Measurable.ite hm (hg .mid) (hg .high))

theorem alloc_measurable : Measurable (fun p : ℝ × ℝ => alloc p.1 p.2) := by
  refine measurable_tier_cases Prod.fst measurable_fst
    (fun j p => weight j (tier p.2)) ?_
  intro j
  exact measurable_tier_cases Prod.snd measurable_snd (fun k _ => weight j k)
    (fun _ => measurable_const)

theorem charge_measurable : Measurable (fun p : ℝ × ℝ => charge p.1 p.2) := by
  exact measurable_tier_cases Prod.fst measurable_fst (fun j _ => fee j)
    (fun _ => measurable_const)

theorem three_class_admissible : Admissible alloc alloc charge charge := by
  refine ⟨?_, charge_ok, charge_ok, alloc_bic, alloc_bic, alloc_ir, alloc_ir⟩
  intro x _ y _
  exact ⟨(allocation_feasible x y).1, (allocation_feasible y x).1,
    (allocation_feasible x y).2.2⟩

theorem alloc_uses_reports : ¬ OwnIndependent alloc := by
  intro h
  exact allocation_depends_on_own_report
    (h 0 zero_signal 1 ⟨zero_le_one, le_rfl⟩ 0 zero_signal)

/-- Interim winning probability of a row. -/
def rowProbability (j : Tier) : ℝ :=
  weight j .low / 3 + weight j .mid / 3 + weight j .high / 3

theorem allocation_mean (r : ℝ) :
    Integrable (alloc r) prior ∧ (∫ y, alloc r y ∂prior) = rowProbability (tier r) := by
  have h := tier_expectation (fun j _ => weight (tier r) j) (fun _ => continuous_const)
  refine ⟨h.1, ?_⟩
  unfold alloc
  rw [h.2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, rowProbability]
  ring

theorem winner_payoff (p x r : ℝ) :
    interim alloc (winnerBill alloc p) x r =
      net x (tier r) + fee (tier r) - p * rowProbability (tier r) := by
  have hg := row_gross x r
  have hw := allocation_mean r
  unfold interim winnerBill
  rw [integral_sub hg.1 (hw.1.const_mul p), hg.2, integral_const_mul, hw.2]

/-- IC at the two cutoffs alone gives incompatible restrictions on a
    common winner price, even with the proposed report-dependent rationing. -/
theorem no_single_winner_price (p : ℝ) : ¬ BIC alloc (winnerBill alloc p) := by
  intro h
  have ha : (1 / 3 : ℝ) ∈ signals := by constructor <;> norm_num
  have hb : (2 / 3 : ℝ) ∈ signals := by constructor <;> norm_num
  have h₁ := h (1 / 3) ha 0 zero_signal
  have h₂ := h (2 / 3) hb (1 / 3) ha
  have ga := gap_mid_low (1 / 3) ha.1 ha.2
  have gb := gap_high_mid (2 / 3) hb.1 hb.2
  rw [max_eq_right (show (1 : ℝ) / 3 - 2 / 3 ≤ 0 by norm_num)] at ga
  rw [max_eq_left (show (0 : ℝ) ≤ 2 / 3 - 1 / 3 by norm_num)] at gb
  norm_num at ga gb
  have ht₀ : tier 0 = .low := by norm_num [tier]
  have ht₁ : tier (1 / 3) = .mid := by norm_num [tier]
  have ht₂ : tier (2 / 3) = .high := by norm_num [tier]
  simp only [winner_payoff, ht₀, ht₁, ht₂, rowProbability, weight, fee] at h₁ h₂
  have hu : p ≤ 155 / 16 := by linarith only [h₁, ga]
  have hl : 89 / 8 ≤ p := by linarith only [h₂, gb]
  linarith only [hu, hl]

theorem three_class_revenue : expectedTotal charge charge = 451 / 90 :=
  (expectedTotal_eq charge_ok charge_ok).trans charge_revenue

end FE224

open FE224

/-- Disproof of universal revenue optimality by an iid symmetric instance
    with N = 2. The benchmark uses uniform rationing and the highest
    report-independent interim-IR payments. The final comparison covers
    asymmetric mechanisms whose allocations ignore each bidder's own report.

    Economic question attributed to Bergemann, Brooks and Morris (2020),
    Countering the winner's curse, introduction, Theorem 2 and section 5,
    DOI 10.3982/TE3797. The benchmark here is the stipulated interpretation. -/
theorem resolution :
    UniformPrimitives prior joint density cdf value ∧
    (∀ c p : ℝ, FiniteInterim (flat c) (flat p)) ∧
    (∀ c p : ℝ, 0 ≤ c → (InterimIR (flat c) (flat p) ↔ p ≤ 5 * c)) ∧
    (∀ c d : ℝ, 0 ≤ c → 0 ≤ d → c + d = 1 →
      Admissible (flat c) (flat d) (flat (5 * c)) (flat (5 * d)) ∧
      expectedTotal (flat (5 * c)) (flat (5 * d)) = 5) ∧
    Admissible (flat (1 / 2)) (flat (1 / 2)) (flat (5 / 2)) (flat (5 / 2)) ∧
    expectedTotal (flat (5 / 2)) (flat (5 / 2)) = 5 ∧
    (∀ p : ℝ, InterimIR (flat (1 / 2)) (flat p) ↔ p ≤ 5 / 2) ∧
    (∀ p : ℝ, InterimIR (flat (1 / 2)) (winnerBill (flat (1 / 2)) p) ↔ p ≤ 5) ∧
    (∃ q t : Rule,
      Admissible q q t t ∧
      Measurable (fun z : ℝ × ℝ => q z.1 z.2) ∧
      Measurable (fun z : ℝ × ℝ => t z.1 z.2) ∧
      FiniteInterim q t ∧
      ¬ OwnIndependent q ∧
      (∀ p : ℝ, ¬ BIC q (winnerBill q p)) ∧
      expectedTotal t t = 451 / 90 ∧
      expectedTotal (flat (5 / 2)) (flat (5 / 2)) < expectedTotal t t ∧
      ∀ q₁ q₂ t₁ t₂ : Rule, Admissible q₁ q₂ t₁ t₂ →
        OwnIndependent q₁ → OwnIndependent q₂ →
        expectedTotal t₁ t₂ ≤ 5 ∧ expectedTotal t₁ t₂ < expectedTotal t t) := by
  obtain ⟨hau, hru, hpu, hwu⟩ := uniform_benchmark
  refine ⟨uniform_primitives, flat_payoffs_finite, flat_ir_iff, flat_pair_attains,
    hau, hru, hpu, hwu, ?_⟩
  refine ⟨alloc, charge, three_class_admissible, alloc_measurable, charge_measurable,
    ?_, alloc_uses_reports, no_single_winner_price, three_class_revenue, ?_, ?_⟩
  · intro x _ r _
    exact alloc_interim_integrable x r
  · rw [hru, three_class_revenue]
    exact revenue_arithmetic.2
  · intro q₁ q₂ t₁ t₂ ha h₁ h₂
    have hb := independent_bound ha h₁ h₂
    rw [three_class_revenue]
    exact ⟨hb, lt_of_le_of_lt hb revenue_arithmetic.2⟩

#print axioms resolution

