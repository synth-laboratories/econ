import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


open Set MeasureTheory Filter intervalIntegral
open scoped Topology ENNReal NNReal

namespace FE278

noncomputable section

local notation "I" => Icc (0 : ℝ) 1
def square : Set (ℝ × ℝ) := I ×ˢ I
def interiorSquare : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
abbrev Point := ↥square

private abbrev edgeMeasure : Measure ℝ := volume.restrict I
private abbrev squareMeasure : Measure (ℝ × ℝ) := edgeMeasure.prod edgeMeasure

private theorem squareMeasure_eq : squareMeasure = volume.restrict square := by
  exact Measure.prod_restrict I I

private theorem ae_edge : ∀ᵐ s ∂edgeMeasure, s ∈ I :=
  ae_restrict_mem measurableSet_Icc

private theorem ae_square : ∀ᵐ z ∂squareMeasure, z ∈ square := by
  rw [squareMeasure_eq]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

private theorem ae_edge_inside : ∀ᵐ s ∂edgeMeasure, s ∈ Ioo (0 : ℝ) 1 := by
  have hn (a : ℝ) : ∀ᵐ s ∂edgeMeasure, s ≠ a :=
    ae_mono Measure.restrict_le_self (volume.ae_ne a)
  filter_upwards [ae_edge, hn 0, hn 1] with s hs h0 h1
  exact ⟨lt_of_le_of_ne hs.1 h0.symm, lt_of_le_of_ne hs.2 h1⟩

private theorem edge_integral (F : ℝ → ℝ) :
    (∫ s, F s ∂edgeMeasure) = ∫ s in (0 : ℝ)..1, F s := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_Icc_eq_integral_Ioc

private theorem intOn {F : ℝ → ℝ} (hF : Integrable F edgeMeasure)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : IntervalIntegrable F volume a b := by
  apply intervalIntegrable_iff.mpr
  have h : IntegrableOn F I := hF
  exact h.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb))

private theorem bochner_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℝ} (hF : Integrable F μ) (hG : Integrable G μ) :
    (∫ z, F z + G z ∂μ) = (∫ z, F z ∂μ) + ∫ z, G z ∂μ :=
  MeasureTheory.integral_add hF hG

private theorem bochner_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℝ} (hF : Integrable F μ) (hG : Integrable G μ) :
    (∫ z, F z - G z ∂μ) = (∫ z, F z ∂μ) - ∫ z, G z ∂μ :=
  MeasureTheory.integral_sub hF hG

private theorem edgeInt_of_cont {F : ℝ → ℝ} (h : ContinuousOn F I) :
    Integrable F edgeMeasure := h.integrableOn_compact isCompact_Icc

private theorem squareInt_of_cont {F : ℝ × ℝ → ℝ} (h : ContinuousOn F square) :
    Integrable F squareMeasure := by
  rw [squareMeasure_eq]
  exact h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem int_mul_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℝ} (hF : Integrable F μ) (hG : AEStronglyMeasurable G μ)
    {C : ℝ} (hC : ∀ᵐ z ∂μ, |G z| ≤ C) : Integrable (fun z => F z * G z) μ := by
  apply (hF.norm.mul_const C).mono' (hF.aestronglyMeasurable.mul hG)
  filter_upwards [hC] with z hz
  change |F z * G z| ≤ ‖F z‖ * C
  rw [abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

private theorem memI0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
private theorem memI1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
private theorem rectMap (y : ℝ) (hy : y ∈ I) :
    MapsTo (fun x : ℝ => (x, y)) I square :=
  fun _ hx => ⟨hx, hy⟩

private theorem interval_abs_bound {F : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable F volume a b)
    (hC : ∀ s ∈ Icc a b, |F s| ≤ C) :
    |∫ s in a..b, F s| ≤ C * (b - a) := by
  calc
    _ ≤ ∫ s in a..b, |F s| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _ in a..b, C := intervalIntegral.integral_mono_on hab hint.abs
      (intervalIntegrable_const) hC
    _ = _ := by simp [mul_comm]

private theorem integral_diff_bound {F G : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hC : ∀ s ∈ Icc a b, |F s - G s| ≤ C) :
    |(∫ s in a..b, F s) - ∫ s in a..b, G s| ≤ C * (b - a) := by
  rw [← intervalIntegral.integral_sub hF hG]
  exact interval_abs_bound hab (hF.sub hG) hC

/-- The partial fields record the continuous boundary extensions of the actual derivatives. -/
structure Density where
  val : ℝ × ℝ → ℝ
  dx : ℝ × ℝ → ℝ
  dy : ℝ × ℝ → ℝ
  cont : ContinuousOn val square
  cont_dx : ContinuousOn dx square
  cont_dy : ContinuousOn dy square
  smooth : ContDiffOn ℝ 1 val interiorSquare
  has_dx : ∀ z ∈ interiorSquare, HasDerivAt (fun s => val (s, z.2)) (dx z) z.1
  has_dy : ∀ z ∈ interiorSquare, HasDerivAt (fun s => val (z.1, s)) (dy z) z.2
  nonneg : ∀ z ∈ square, 0 ≤ val z
  mass : (∫ z, val z ∂squareMeasure) = 1

private def supAbs (F : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun z => |F z|) '' square)

def densityDist (g f : Density) : ℝ :=
  supAbs (fun z => g.val z - f.val z) +
    supAbs (fun z => g.dx z - f.dx z) +
    supAbs (fun z => g.dy z - f.dy z)

private theorem le_supAbs {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F square)
    {z : ℝ × ℝ} (hz : z ∈ square) : |F z| ≤ supAbs F :=
  le_csSup (((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    hF.abs).bddAbove) (mem_image_of_mem _ hz)

private theorem supAbs_nonneg {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F square) :
    0 ≤ supAbs F :=
  (abs_nonneg _).trans (le_supAbs hF (z := (0, 0)) ⟨memI0, memI0⟩)

def score (z : ℝ × ℝ) : ℝ := z.1 + z.2

def dot (z a : ℝ × ℝ) : ℝ := z.1 * a.1 + z.2 * a.2

structure Mechanism where
  alloc : Point → Point
  pay : Point → ℝ
  measurable_alloc : Measurable alloc
  measurable_pay : Measurable pay
  pay_nonneg : ∀ z, 0 ≤ pay z
  ic : ∀ z r : Point, dot z (alloc r) - pay r ≤ dot z (alloc z) - pay z
  ir : ∀ z : Point, 0 ≤ dot z (alloc z) - pay z

private def clamp (s : ℝ) : ℝ := max 0 (min 1 s)

private theorem clamp_mem (s : ℝ) : clamp s ∈ I := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clamp_eq {s : ℝ} (hs : s ∈ I) : clamp s = s := by
  rw [clamp, min_eq_right hs.2, max_eq_right hs.1]

private def retract (z : ℝ × ℝ) : Point :=
  ⟨(clamp z.1, clamp z.2), clamp_mem _, clamp_mem _⟩

private theorem retract_eq {z : ℝ × ℝ} (hz : z ∈ square) :
    (retract z : ℝ × ℝ) = z := by
  exact Prod.ext (clamp_eq hz.1) (clamp_eq hz.2)

private theorem measurable_retract : Measurable retract := by
  apply Measurable.subtype_mk
  unfold clamp
  fun_prop

private def allocation (M : Mechanism) (z : ℝ × ℝ) : ℝ × ℝ := M.alloc (retract z)
private def payment (M : Mechanism) (z : ℝ × ℝ) : ℝ := M.pay (retract z)
private def utility (M : Mechanism) (z : ℝ × ℝ) : ℝ :=
  dot z (allocation M z) - payment M z

private theorem allocation_mem (M : Mechanism) (z : ℝ × ℝ) :
    allocation M z ∈ square := (M.alloc (retract z)).property

private theorem alloc_meas (M : Mechanism) : Measurable (allocation M) :=
  measurable_subtype_coe.comp (M.measurable_alloc.comp measurable_retract)

private theorem pay_meas (M : Mechanism) : Measurable (payment M) :=
  M.measurable_pay.comp measurable_retract

private theorem utility_meas (M : Mechanism) : Measurable (utility M) := by
  have hm := alloc_meas M
  have hp := pay_meas M
  unfold utility dot
  fun_prop

private theorem util_nonneg (M : Mechanism) {z : ℝ × ℝ} (hz : z ∈ square) :
    0 ≤ utility M z := by
  have h := M.ir (retract z)
  rwa [retract_eq hz] at h

private theorem util_support (M : Mechanism) {z r : ℝ × ℝ}
    (hz : z ∈ square) (_hr : r ∈ square) :
    dot (z - r) (allocation M r) ≤ utility M z - utility M r := by
  have h := M.ic (retract z) (retract r)
  rw [retract_eq hz] at h
  change dot z (allocation M r) - payment M r ≤ utility M z at h
  unfold utility dot at *
  change (z.1 - r.1) * (allocation M r).1 + (z.2 - r.2) * (allocation M r).2 ≤ _
  linarith only [h]

private theorem dot_bound (M : Mechanism) {z : ℝ × ℝ} (hz : z ∈ square) :
    dot z (allocation M z) ≤ 2 := by
  have ha := allocation_mem M z
  have h1 := mul_le_mul hz.1.2 ha.1.2 ha.1.1 zero_le_one
  have h2 := mul_le_mul hz.2.2 ha.2.2 ha.2.1 zero_le_one
  unfold dot
  linarith

private theorem utility_bound (M : Mechanism) {z : ℝ × ℝ} (hz : z ∈ square) :
    |utility M z| ≤ 2 := by
  rw [abs_of_nonneg (util_nonneg M hz)]
  have ht := M.pay_nonneg (retract z)
  change 0 ≤ payment M z at ht
  unfold utility
  linarith [dot_bound M hz]

private theorem payment_bound (M : Mechanism) {z : ℝ × ℝ} (hz : z ∈ square) :
    |payment M z| ≤ 2 := by
  have ht := M.pay_nonneg (retract z)
  change 0 ≤ payment M z at ht
  rw [abs_of_nonneg ht]
  have h := util_nonneg M hz
  unfold utility at h
  linarith [dot_bound M hz]

def revenue (g : Density) (M : Mechanism) : ℝ :=
  ∫ z, payment M z * g.val z ∂squareMeasure

def menu (M : Mechanism) : Set ((ℝ × ℝ) × ℝ) :=
  insert ((0, 0), 0) (range fun z : Point => ((M.alloc z : ℝ × ℝ), M.pay z))

def menuSize (M : Mechanism) : ℕ∞ := (menu M).encard

def Maximizes (g : Density) (M : Mechanism) : Prop :=
  ∀ N : Mechanism, revenue g N ≤ revenue g M

def weight (g : Density) (z : ℝ × ℝ) : ℝ :=
  3 * g.val z + z.1 * g.dx z + z.2 * g.dy z

private theorem weight_cont (g : Density) : ContinuousOn (weight g) square := by
  unfold weight
  exact ((continuousOn_const.mul g.cont).add (continuous_fst.continuousOn.mul g.cont_dx)).add
    (continuous_snd.continuousOn.mul g.cont_dy)

private def sumRegion (p : ℝ) : Set (ℝ × ℝ) := {z | p ≤ score z}

private theorem sumRegion_meas (p : ℝ) : MeasurableSet (sumRegion p) :=
  measurableSet_le measurable_const (continuous_fst.add continuous_snd).measurable

private def zeroPoint : Point := ⟨(0, 0), ⟨memI0, memI0⟩⟩
private def onePoint : Point := ⟨(1, 1), ⟨memI1, memI1⟩⟩

/-- At a cutoff type the bundle is assigned, with zero utility. -/
def bundle (p : ℝ) (hp : 0 ≤ p) : Mechanism where
  alloc z := if p ≤ score z then onePoint else zeroPoint
  pay z := if p ≤ score z then p else 0
  measurable_alloc := measurable_const.piecewise ((sumRegion_meas p).preimage
    measurable_subtype_coe) measurable_const
  measurable_pay := measurable_const.piecewise ((sumRegion_meas p).preimage
    measurable_subtype_coe) measurable_const
  pay_nonneg := by intro z; split <;> simp_all
  ic := by
    intro z r
    by_cases hz : p ≤ score z <;> by_cases hr : p ≤ score r <;>
      simp [hz, hr, dot, onePoint, zeroPoint] <;> unfold score at hz <;> linarith
  ir := by
    intro z
    by_cases hz : p ≤ score z <;>
      simp [hz, dot, onePoint, zeroPoint] <;> unfold score at hz <;> linarith

private theorem bundle_utility {p : ℝ} (hp : 0 ≤ p) {z : ℝ × ℝ} (hz : z ∈ square) :
    utility (bundle p hp) z = max 0 (score z - p) := by
  by_cases h : p ≤ z.1 + z.2
  · simp [utility, allocation, payment, bundle, sumRegion, retract_eq hz,
      h, max_eq_right (sub_nonneg.mpr h), dot, score, onePoint]
  · simp [utility, allocation, payment, bundle, sumRegion, retract_eq hz,
      h, max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), dot, zeroPoint, score]

private theorem bundle_size {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) :
    menuSize (bundle p hp) = 2 := by
  have he : menu (bundle p hp) = {((0, 0), 0), ((1, 1), p)} := by
    ext a
    change (a = ((0, 0), 0) ∨ (∃ z : Point, _ = a)) ↔ _
    constructor
    · rintro (rfl | ⟨z, rfl⟩)
      · simp
      · by_cases hz : p ≤ score z
        <;> simp [bundle, hz, zeroPoint, onePoint]
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl)
      · exact Or.inl rfl
      · right
        refine ⟨onePoint, ?_⟩
        have h : p ≤ score (1, 1) := by
          change p ≤ (1 : ℝ) + 1
          linarith
        simp [bundle, h, onePoint]
  rw [menuSize, he]
  exact encard_pair (by norm_num)


private theorem lipschitz_of_ordered {F : ℝ → ℝ} {K : ℝ≥0}
    (h : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → |F b - F a| ≤ (K : ℝ) * (b - a)) :
    LipschitzOnWith K F I := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rcases le_total a b with hab | hba
  · simpa [Real.dist_eq, abs_sub_comm a b, abs_sub_comm (F a) (F b),
      abs_of_nonneg (sub_nonneg.mpr hab)] using h a ha b hb hab
  · simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hba)] using h b hb a ha hba

private theorem horizontal_support (M : Mechanism) {y a b : ℝ} (hy : y ∈ I)
    (ha : a ∈ I) (hb : b ∈ I) :
    (b - a) * (allocation M (a, y)).1 ≤ utility M (b, y) - utility M (a, y) := by
  simpa [dot] using util_support M (z := (b, y)) (r := (a, y)) ⟨hb, hy⟩ ⟨ha, hy⟩

private theorem vertical_support (M : Mechanism) {x a b : ℝ} (hx : x ∈ I)
    (ha : a ∈ I) (hb : b ∈ I) :
    (b - a) * (allocation M (x, a)).2 ≤ utility M (x, b) - utility M (x, a) := by
  simpa [dot] using util_support M (z := (x, b)) (r := (x, a)) ⟨hx, hb⟩ ⟨hx, ha⟩

private theorem support_bounds {u A : ℝ → ℝ}
    (hs : ∀ a ∈ I, ∀ b ∈ I, (b - a) * A a ≤ u b - u a)
    (hA : ∀ a ∈ I, A a ∈ I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    0 ≤ u b - u a ∧ u b - u a ≤ b - a := by
  have h₁ := hs a ha b hb
  have h₂ := hs b hb a ha
  have h₃ := mul_nonneg (sub_nonneg.mpr hab) (hA a ha).1
  have h₄ := mul_le_mul_of_nonneg_left (hA b hb).2 (sub_nonneg.mpr hab)
  constructor <;> linarith

private theorem support_derivative {u A : ℝ → ℝ}
    (hs : ∀ a ∈ I, ∀ b ∈ I, (b - a) * A a ≤ u b - u a)
    {s : ℝ} (hs0 : s ∈ Ioo (0 : ℝ) 1) (hd : DifferentiableAt ℝ u s) :
    deriv u s = A s := by
  have hmin : IsLocalMin (fun t => u t - t * A s) s := by
    filter_upwards [Ioo_mem_nhds hs0.1 hs0.2] with t ht
    have h := hs s (Ioo_subset_Icc_self hs0) t (Ioo_subset_Icc_self ht)
    change u s - s * A s ≤ u t - t * A s
    linarith
  have hlin : HasDerivAt (fun t : ℝ => t * A s) (A s) s := by
    simpa using (hasDerivAt_id s).mul_const (A s)
  have hzero := hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub hlin)
  linarith

private theorem smooth_slice_ac {F F' : ℝ → ℝ} (hc : ContinuousOn F I)
    (hc' : ContinuousOn F' I)
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' s) s) :
    AbsolutelyContinuousOnInterval F 0 1 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hc'.abs).bddAbove
  let K : ℝ≥0 := ⟨max 0 C, le_max_left _ _⟩
  suffices h : LipschitzOnWith K F I by
    exact (show LipschitzOnWith K F (uIcc 0 1) by
      simpa only [uIcc_of_le zero_le_one] using h).absolutelyContinuousOnInterval
  apply lipschitz_of_ordered
  intro a ha b hb hab
  have hs : Icc a b ⊆ I := Icc_subset_Icc ha.1 hb.2
  have hint := intOn (edgeInt_of_cont hc') ha hb
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hc.mono hs)
    (fun s hs => hd s ⟨ha.1.trans_lt hs.1, hs.2.trans_le hb.2⟩) hint
  rw [← hf]
  apply interval_abs_bound hab hint
  intro s hss
  exact (hC (mem_image_of_mem _ (hs hss))).trans (le_max_right _ _)

private theorem slice_parts {g d u A : ℝ → ℝ}
    (hg : ContinuousOn g I) (hd : ContinuousOn d I)
    (hder : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt g (d s) s)
    (hs : ∀ a ∈ I, ∀ b ∈ I, (b - a) * A a ≤ u b - u a)
    (hA : ∀ a ∈ I, A a ∈ I) (hAm : Measurable A) :
    (∫ s, s * g s * A s ∂edgeMeasure) +
        (∫ s, (g s + s * d s) * u s ∂edgeMeasure) = g 1 * u 1 := by
  have hL : LipschitzOnWith 1 u I := by
    apply lipschitz_of_ordered
    intro a ha b hb hab
    have h := support_bounds hs hA ha hb hab
    simpa [abs_of_nonneg h.1] using h.2
  have hU : AbsolutelyContinuousOnInterval u 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 1)
    simpa only [uIcc_of_le zero_le_one] using hL
  let P := fun s : ℝ => s * g s
  let P' := fun s : ℝ => g s + s * d s
  have hP : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt P (P' s) s := by
    intro s hss
    simpa [P, P', Pi.mul_def, add_comm] using (hasDerivAt_id s).mul (hder s hss)
  have hPac : AbsolutelyContinuousOnInterval P 0 1 := smooth_slice_ac
    (continuous_id.continuousOn.mul hg) (hg.add (continuous_id.continuousOn.mul hd)) hP
  have hInt := hPac.integral_deriv_mul_eq_sub hU
  rw [← edge_integral] at hInt
  have hae : ∀ᵐ s ∂edgeMeasure, DifferentiableAt ℝ u s := by
    have hh := ae_mono (Measure.restrict_le_self (s := I)) hU.ae_differentiableAt
    filter_upwards [hh, ae_edge] with s hs hy
    exact hs (by simpa only [uIcc_of_le zero_le_one] using hy)
  have hprod : (∫ s, deriv P s * u s + P s * deriv u s ∂edgeMeasure) =
      ∫ s, (g s + s * d s) * u s + s * g s * A s ∂edgeMeasure := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hae, ae_edge_inside] with s hs' hi
    rw [(hP s hi).deriv, support_derivative hs hi hs']
  have hI₁ : Integrable (fun s => (g s + s * d s) * u s) edgeMeasure :=
    edgeInt_of_cont ((hg.add (continuous_id.continuousOn.mul hd)).mul hL.continuousOn)
  have hI₂ : Integrable (fun s => s * g s * A s) edgeMeasure := by
    apply int_mul_bounded (F := P) (edgeInt_of_cont (continuous_id.continuousOn.mul hg))
      hAm.aestronglyMeasurable
    exact ae_edge.mono fun s hs' => by
      rw [abs_of_nonneg (hA s hs').1]
      exact (hA s hs').2
  rw [hprod, bochner_add hI₁ hI₂] at hInt
  simpa [P, add_comm] using hInt

private theorem square_times_u (M : Mechanism) {F : ℝ × ℝ → ℝ}
    (hF : Integrable F squareMeasure) :
    Integrable (fun z => F z * utility M z) squareMeasure :=
  int_mul_bounded hF (utility_meas M).aestronglyMeasurable
    (ae_square.mono fun _ hz => utility_bound M hz)

private theorem square_times_alloc (M : Mechanism) {F : ℝ × ℝ → ℝ}
    (hF : Integrable F squareMeasure) :
    Integrable (fun z => F z * (allocation M z).1) squareMeasure ∧
    Integrable (fun z => F z * (allocation M z).2) squareMeasure := by
  constructor
  · apply int_mul_bounded hF (alloc_meas M).fst.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [abs_of_nonneg (allocation_mem M z).1.1]
      exact (allocation_mem M z).1.2
  · apply int_mul_bounded hF (alloc_meas M).snd.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [abs_of_nonneg (allocation_mem M z).2.1]
      exact (allocation_mem M z).2.2

private def right (u : ℝ × ℝ → ℝ) (s : ℝ) : ℝ := u (1, s)
private def top (u : ℝ × ℝ → ℝ) (s : ℝ) : ℝ := u (s, 1)

private theorem right_cont {F : ℝ × ℝ → ℝ} (h : ContinuousOn F square) :
    ContinuousOn (right F) I :=
  h.comp (by fun_prop) (fun _ hs => ⟨memI1, hs⟩)

private theorem top_cont {F : ℝ × ℝ → ℝ} (h : ContinuousOn F square) :
    ContinuousOn (top F) I :=
  h.comp (by fun_prop) (rectMap 1 memI1)

private theorem right_u_meas (M : Mechanism) : Measurable (right (utility M)) :=
  (utility_meas M).comp (by fun_prop)

private theorem top_u_meas (M : Mechanism) : Measurable (top (utility M)) :=
  (utility_meas M).comp (by fun_prop)

private theorem revenue_parts (g : Density) (M : Mechanism) :
    revenue g M =
      (∫ s, right g.val s * right (utility M) s ∂edgeMeasure) +
      (∫ s, top g.val s * top (utility M) s ∂edgeMeasure) -
      ∫ z, weight g z * utility M z ∂squareMeasure := by
  let X : (ℝ × ℝ) → ℝ := fun z => z.1 * g.val z * (allocation M z).1
  let Y : (ℝ × ℝ) → ℝ := fun z => z.2 * g.val z * (allocation M z).2
  let D₁ : (ℝ × ℝ) → ℝ := fun z => (g.val z + z.1 * g.dx z) * utility M z
  let D₂ : (ℝ × ℝ) → ℝ := fun z => (g.val z + z.2 * g.dy z) * utility M z
  let U : (ℝ × ℝ) → ℝ := fun z => g.val z * utility M z
  have hX : Integrable X squareMeasure := (square_times_alloc M
    (squareInt_of_cont (continuous_fst.continuousOn.mul g.cont))).1
  have hY : Integrable Y squareMeasure := (square_times_alloc M
    (squareInt_of_cont (continuous_snd.continuousOn.mul g.cont))).2
  have hD₁ : Integrable D₁ squareMeasure := square_times_u M
    (squareInt_of_cont (g.cont.add (continuous_fst.continuousOn.mul g.cont_dx)))
  have hD₂ : Integrable D₂ squareMeasure := square_times_u M
    (squareInt_of_cont (g.cont.add (continuous_snd.continuousOn.mul g.cont_dy)))
  have hU : Integrable U squareMeasure := square_times_u M (squareInt_of_cont g.cont)
  have H₁ : (∫ z, X z ∂squareMeasure) + (∫ z, D₁ z ∂squareMeasure) =
      ∫ s, right g.val s * right (utility M) s ∂edgeMeasure := by
    rw [integral_prod_symm _ hX, integral_prod_symm _ hD₁,
      ← bochner_add hX.integral_prod_right hD₁.integral_prod_right]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_edge_inside] with y hy
    exact slice_parts (g.cont.comp (by fun_prop) (rectMap y (Ioo_subset_Icc_self hy)))
      (g.cont_dx.comp (by fun_prop) (rectMap y (Ioo_subset_Icc_self hy)))
      (fun s hs => g.has_dx (s, y) ⟨hs, hy⟩)
      (fun _ ha _ hb => horizontal_support M (Ioo_subset_Icc_self hy) ha hb)
      (fun s _ => (allocation_mem M (s, y)).1)
      ((alloc_meas M).fst.comp (by fun_prop))
  have H₂ : (∫ z, Y z ∂squareMeasure) + (∫ z, D₂ z ∂squareMeasure) =
      ∫ s, top g.val s * top (utility M) s ∂edgeMeasure := by
    rw [integral_prod _ hY, integral_prod _ hD₂,
      ← bochner_add hY.integral_prod_left hD₂.integral_prod_left]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_edge_inside] with x hx
    have hm : MapsTo (fun s : ℝ => (x, s)) I square :=
      fun _ hs => ⟨Ioo_subset_Icc_self hx, hs⟩
    exact slice_parts (g.cont.comp (by fun_prop) hm) (g.cont_dy.comp (by fun_prop) hm)
      (fun s hs => g.has_dy (x, s) ⟨hx, hs⟩)
      (fun _ ha _ hb => vertical_support M (Ioo_subset_Icc_self hx) ha hb)
      (fun s _ => (allocation_mem M (x, s)).2)
      ((alloc_meas M).snd.comp (by fun_prop))
  have H₃ : (fun z => payment M z * g.val z) = fun z => (X z + Y z) - U z := by
    funext z
    simp only [X, Y, U, utility, dot]
    ring
  have H₄ : (fun z => weight g z * utility M z) = fun z => (D₁ z + D₂ z) + U z := by
    funext z
    simp only [D₁, D₂, U, weight]
    ring
  have hxy := bochner_sub (hX.add hY) hU
  have hdu := bochner_add (hD₁.add hD₂) hU
  simp only [Pi.add_apply] at hxy hdu
  rw [revenue, H₃, H₄, hxy, bochner_add hX hY, hdu, bochner_add hD₁ hD₂]
  linarith only [H₁, H₂]

private theorem weight_mass (g : Density) :
    (∫ z, weight g z ∂squareMeasure) =
      1 + (∫ s, right g.val s ∂edgeMeasure) + ∫ s, top g.val s ∂edgeMeasure := by
  let D₁ : (ℝ × ℝ) → ℝ := fun z => g.val z + z.1 * g.dx z
  let D₂ : (ℝ × ℝ) → ℝ := fun z => g.val z + z.2 * g.dy z
  have hD₁ : Integrable D₁ squareMeasure :=
    squareInt_of_cont (g.cont.add (continuous_fst.continuousOn.mul g.cont_dx))
  have hD₂ : Integrable D₂ squareMeasure :=
    squareInt_of_cont (g.cont.add (continuous_snd.continuousOn.mul g.cont_dy))
  have h₁ : (∫ z, D₁ z ∂squareMeasure) = ∫ s, right g.val s ∂edgeMeasure := by
    rw [integral_prod_symm _ hD₁]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_edge_inside] with y hy
    rw [edge_integral]
    have hm := rectMap y (Ioo_subset_Icc_self hy)
    have hc := g.cont.comp (show ContinuousOn (fun s : ℝ => (s, y)) I by fun_prop) hm
    have hd := g.cont_dx.comp (show ContinuousOn (fun s : ℝ => (s, y)) I by fun_prop) hm
    simpa [D₁, right] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (continuous_id.continuousOn.mul hc)
        (fun s hs => by simpa [add_comm, Pi.mul_def, Function.comp_def] using
          (hasDerivAt_id s).mul (g.has_dx (s, y) ⟨hs, hy⟩))
        (intOn (edgeInt_of_cont (hc.add (continuous_id.continuousOn.mul hd))) memI0 memI1)
  have h₂ : (∫ z, D₂ z ∂squareMeasure) = ∫ s, top g.val s ∂edgeMeasure := by
    rw [integral_prod _ hD₂]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_edge_inside] with x hx
    rw [edge_integral]
    have hm : MapsTo (fun s : ℝ => (x, s)) I square :=
      fun _ hs => ⟨Ioo_subset_Icc_self hx, hs⟩
    have hc := g.cont.comp (show ContinuousOn (fun s : ℝ => (x, s)) I by fun_prop) hm
    have hd := g.cont_dy.comp (show ContinuousOn (fun s : ℝ => (x, s)) I by fun_prop) hm
    simpa [D₂, top] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (continuous_id.continuousOn.mul hc)
        (fun s hs => by simpa [add_comm, Pi.mul_def, Function.comp_def] using
          (hasDerivAt_id s).mul (g.has_dy (x, s) ⟨hx, hs⟩))
        (intOn (edgeInt_of_cont (hc.add (continuous_id.continuousOn.mul hd))) memI0 memI1)
  have he : weight g = fun z => (D₁ z + D₂ z) + g.val z := by
    funext z
    simp only [weight, D₁, D₂]
    ring
  have hh := bochner_add (hD₁.add hD₂) (squareInt_of_cont g.cont)
  simp only [Pi.add_apply] at hh
  rw [he, hh, bochner_add hD₁ hD₂, g.mass, h₁, h₂]
  ring


private theorem mass_test {e u A : ℝ → ℝ} (he : Integrable e edgeMeasure)
    (zeroMass : (∫ s, e s ∂edgeMeasure) = 0)
    (tail : ∀ s ∈ I, 0 ≤ ∫ t in s..1, e t)
    (hs : ∀ a ∈ I, ∀ b ∈ I, (b - a) * A a ≤ u b - u a)
    (hA : ∀ a ∈ I, A a ∈ I) (hm : Measurable A) (c : ℝ) :
    0 ≤ ∫ s, e s * (c + s - u s) ∂edgeMeasure := by
  let v : ℝ → ℝ := fun s => c + s - u s
  let P : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, e t
  have he' := intOn he memI0 memI1
  have hP : AbsolutelyContinuousOnInterval P 0 1 :=
    he'.absolutelyContinuousOnInterval_intervalIntegral (by simp [uIcc_of_le zero_le_one])
  have hUL : LipschitzOnWith 1 u I := by
    apply lipschitz_of_ordered
    intro a ha b hb hab
    have h := support_bounds hs hA ha hb hab
    simpa [abs_of_nonneg h.1] using h.2
  have hU : AbsolutelyContinuousOnInterval u 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 1)
    simpa only [uIcc_of_le zero_le_one] using hUL
  have hVL : LipschitzOnWith 1 v I := by
    apply lipschitz_of_ordered
    intro a ha b hb hab
    have h := support_bounds hs hA ha hb hab
    have h₀ : 0 ≤ v b - v a := by dsimp [v]; linarith [h.2]
    rw [abs_of_nonneg h₀]
    simp only [v, NNReal.coe_one, one_mul]
    linarith [h.1]
  have hV : AbsolutelyContinuousOnInterval v 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 1)
    simpa only [uIcc_of_le zero_le_one] using hVL
  have hPd : ∀ᵐ s ∂edgeMeasure, s ∈ uIcc (0 : ℝ) 1 → HasDerivAt P (e s) s := by
    have h := ae_mono (Measure.restrict_le_self (s := I)) he'.ae_hasDerivAt_integral
    filter_upwards [h] with s hs' hh
    exact hs' hh 0 (by simp [uIcc_of_le zero_le_one])
  have hUd := ae_mono (Measure.restrict_le_self (s := I)) hU.ae_differentiableAt
  have hP0 : P 0 = 0 := integral_same
  have hP1 : P 1 = 0 := by
    change (∫ t in (0 : ℝ)..1, e t) = 0
    rw [← edge_integral, zeroMass]
  have hPw {s : ℝ} (hi : s ∈ I) : P s ≤ 0 := by
    have h := integral_add_adjacent_intervals (intOn he memI0 hi) (intOn he hi memI1)
    change P s + (∫ t in s..1, e t) = P 1 at h
    linarith [tail s hi]
  have hPc : ContinuousOn P I := by
    simpa only [uIcc_of_le zero_le_one] using hP.continuousOn
  have hI₁ : Integrable (fun s => e s * v s) edgeMeasure := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hVL.continuousOn.abs).bddAbove
    exact int_mul_bounded he (edgeInt_of_cont hVL.continuousOn).aestronglyMeasurable
      (ae_edge.mono fun s hs' => hC (mem_image_of_mem _ hs'))
  have hI₂ : Integrable (fun s => P s * (1 - A s)) edgeMeasure := by
    have hme : Measurable (fun s => 1 - A s) := measurable_const.sub hm
    apply int_mul_bounded (edgeInt_of_cont hPc) hme.aestronglyMeasurable (C := 1)
    filter_upwards [ae_edge] with s hs'
    rw [abs_of_nonneg (sub_nonneg.mpr (hA s hs').2)]
    linarith [(hA s hs').1]
  have h := hP.integral_deriv_mul_eq_sub hV
  rw [← edge_integral, hP0, hP1, zero_mul, zero_mul, sub_zero] at h
  have hsub : (∫ s, deriv P s * v s + P s * deriv v s ∂edgeMeasure) =
      ∫ s, e s * v s + P s * (1 - A s) ∂edgeMeasure := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hPd, hUd, ae_edge_inside] with s hp hu hi
    have hmem : s ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]
      exact Ioo_subset_Icc_self hi
    have hd := ((hasDerivAt_id s).const_add c).sub (hu hmem).hasDerivAt
    have hv : deriv v s = 1 - A s := by
      rw [← support_derivative hs hi (hu hmem)]
      exact hd.deriv
    rw [(hp hmem).deriv, hv]
  rw [hsub, bochner_add hI₁ hI₂] at h
  have hn : (∫ s, P s * (1 - A s) ∂edgeMeasure) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_edge] with s hi
    exact mul_nonpos_of_nonpos_of_nonneg (hPw hi) (sub_nonneg.mpr (hA s hi).2)
  change 0 ≤ ∫ s, e s * v s ∂edgeMeasure
  linarith

private def rightMarginal (w : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x, w (x, s) ∂edgeMeasure
private def topMarginal (w : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ y, w (s, y) ∂edgeMeasure

private theorem bundling_certificate (g : Density) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hg : ∀ z ∈ square, 0 ≤ weight g z)
    {w₁ w₂ : ℝ × ℝ → ℝ} (hi₁ : Integrable w₁ squareMeasure)
    (hi₂ : Integrable w₂ squareMeasure)
    (hw : ∀ z ∈ square, 0 ≤ w₁ z ∧ 0 ≤ w₂ z ∧
      w₁ z + w₂ z = (sumRegion p).indicator (weight g) z)
    (hzero₁ : (∫ s, right g.val s - rightMarginal w₁ s ∂edgeMeasure) = 0)
    (hzero₂ : (∫ s, top g.val s - topMarginal w₂ s ∂edgeMeasure) = 0)
    (htail₁ : ∀ s ∈ I, 0 ≤ ∫ t in s..1, right g.val t - rightMarginal w₁ t)
    (htail₂ : ∀ s ∈ I, 0 ≤ ∫ t in s..1, top g.val t - topMarginal w₂ t) :
    Maximizes g (bundle p hp) := by
  intro M
  let B := bundle p hp
  let v : ℝ × ℝ → ℝ := fun z => utility B z - utility M z
  have hm : Measurable v := (utility_meas B).sub (utility_meas M)
  have hb {z : ℝ × ℝ} (hz : z ∈ square) : |v z| ≤ 4 := by
    change |utility B z - utility M z| ≤ 4
    linarith [abs_sub (utility B z) (utility M z), utility_bound B hz, utility_bound M hz]
  have he₁ := (edgeInt_of_cont (right_cont g.cont)).sub hi₁.integral_prod_right
  have he₂ := (edgeInt_of_cont (top_cont g.cont)).sub hi₂.integral_prod_left
  have hT₁ := mass_test he₁ hzero₁ htail₁
    (fun _ ha _ hb => vertical_support M memI1 ha hb)
    (fun s _ => (allocation_mem M (1, s)).2)
    ((alloc_meas M).snd.comp (show Measurable (fun s : ℝ => (1, s)) by fun_prop)) (1 - p)
  have hT₂ := mass_test he₂ hzero₂ htail₂
    (fun _ ha _ hb => horizontal_support M memI1 ha hb)
    (fun s _ => (allocation_mem M (s, 1)).1)
    ((alloc_meas M).fst.comp (show Measurable (fun s : ℝ => (s, 1)) by fun_prop)) (1 - p)
  have hv₁ {s : ℝ} (hs : s ∈ I) :
      right v s = 1 - p + s - right (utility M) s := by
    have q : 0 ≤ 1 + s - p := by linarith [hs.1]
    simp only [right, v, B, bundle_utility hp (show (1, s) ∈ square from ⟨memI1, hs⟩),
      max_eq_right q, score, Prod.fst, Prod.snd]
    ring
  have hv₂ {s : ℝ} (hs : s ∈ I) :
      top v s = 1 - p + s - top (utility M) s := by
    have q : 0 ≤ s + 1 - p := by linarith [hs.1]
    simp only [top, v, B, bundle_utility hp (show (s, 1) ∈ square from ⟨hs, memI1⟩),
      max_eq_right q, score, Prod.fst, Prod.snd]
    ring
  have hm₁ : Measurable (right v) := hm.comp (by fun_prop)
  have hm₂ : Measurable (top v) := hm.comp (by fun_prop)
  have hb₁ : ∀ᵐ s ∂edgeMeasure, |right v s| ≤ 4 := ae_edge.mono fun _ hs => hb ⟨memI1, hs⟩
  have hb₂ : ∀ᵐ s ∂edgeMeasure, |top v s| ≤ 4 := ae_edge.mono fun _ hs => hb ⟨hs, memI1⟩
  have hiB₁ := int_mul_bounded (edgeInt_of_cont (right_cont g.cont)) hm₁.aestronglyMeasurable hb₁
  have hiB₂ := int_mul_bounded (edgeInt_of_cont (top_cont g.cont)) hm₂.aestronglyMeasurable hb₂
  have hiW₁ : Integrable (fun s => rightMarginal w₁ s * right v s) edgeMeasure :=
    int_mul_bounded hi₁.integral_prod_right hm₁.aestronglyMeasurable hb₁
  have hiW₂ : Integrable (fun s => topMarginal w₂ s * top v s) edgeMeasure :=
    int_mul_bounded hi₂.integral_prod_left hm₂.aestronglyMeasurable hb₂
  have ht₁ : 0 ≤ (∫ s, right g.val s * right v s ∂edgeMeasure) -
      ∫ s, rightMarginal w₁ s * right v s ∂edgeMeasure := by
    rw [← bochner_sub hiB₁ hiW₁]
    convert hT₁ using 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_edge] with s hs
    change _ = (right g.val s - rightMarginal w₁ s) * (1 - p + s - right (utility M) s)
    rw [← hv₁ hs, sub_mul]
  have ht₂ : 0 ≤ (∫ s, top g.val s * top v s ∂edgeMeasure) -
      ∫ s, topMarginal w₂ s * top v s ∂edgeMeasure := by
    rw [← bochner_sub hiB₂ hiW₂]
    convert hT₂ using 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_edge] with s hs
    change _ = (top g.val s - topMarginal w₂ s) * (1 - p + s - top (utility M) s)
    rw [← hv₂ hs, sub_mul]
  have hright : Integrable (fun z => w₁ z * right v z.2) squareMeasure :=
    int_mul_bounded hi₁ (hm₁.comp measurable_snd).aestronglyMeasurable
      (ae_square.mono fun _ hz => hb ⟨memI1, hz.2⟩)
  have htop : Integrable (fun z => w₂ z * top v z.1) squareMeasure :=
    int_mul_bounded hi₂ (hm₂.comp measurable_fst).aestronglyMeasurable
      (ae_square.mono fun _ hz => hb ⟨hz.1, memI1⟩)
  have hle : (∫ z, weight g z * v z ∂squareMeasure) ≤
      (∫ s, rightMarginal w₁ s * right v s ∂edgeMeasure) +
      ∫ s, topMarginal w₂ s * top v s ∂edgeMeasure := by
    calc
      _ ≤ ∫ z, w₁ z * right v z.2 + w₂ z * top v z.1 ∂squareMeasure := by
        apply integral_mono_ae
          (int_mul_bounded (squareInt_of_cont (weight_cont g)) hm.aestronglyMeasurable
            (ae_square.mono fun _ hz => hb hz))
          (hright.add htop)
        filter_upwards [ae_square] with z hz
        obtain ⟨hn₁, hn₂, hw'⟩ := hw z hz
        by_cases h : p ≤ score z
        · rw [indicator_of_mem (show z ∈ sumRegion p from h)] at hw'
          have hr := (support_bounds (fun _ ha _ hb => horizontal_support M hz.2 ha hb)
            (fun s _ => (allocation_mem M (s, z.2)).1) hz.1 memI1 hz.1.2).2
          have ht := (support_bounds (fun _ ha _ hb => vertical_support M hz.1 ha hb)
            (fun s _ => (allocation_mem M (z.1, s)).2) hz.2 memI1 hz.2.2).2
          have h₁ : v z ≤ right v z.2 := by
            rw [hv₁ hz.2]
            change utility B z - utility M z ≤ _
            rw [bundle_utility hp hz, max_eq_right (sub_nonneg.mpr h)]
            simp only [score, right]
            linarith
          have h₂ : v z ≤ top v z.1 := by
            rw [hv₂ hz.1]
            change utility B z - utility M z ≤ _
            rw [bundle_utility hp hz, max_eq_right (sub_nonneg.mpr h)]
            simp only [score, top]
            linarith
          rw [← hw', add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left h₁ hn₁)
            (mul_le_mul_of_nonneg_left h₂ hn₂)
        · rw [indicator_of_notMem (show z ∉ sumRegion p from h)] at hw'
          have he₁' : w₁ z = 0 := by linarith
          have he₂' : w₂ z = 0 := by linarith
          have hv : v z ≤ 0 := by
            change utility B z - utility M z ≤ 0
            rw [bundle_utility hp hz, max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
            linarith [util_nonneg M hz]
          simpa [he₁', he₂'] using mul_nonpos_of_nonneg_of_nonpos (hg z hz) hv
      _ = _ := by
        rw [bochner_add hright htop, integral_prod_symm _ hright, integral_prod _ htop]
        simp only [MeasureTheory.integral_mul_const, rightMarginal, topMarginal]
  have hvB₁ : (∫ s, right g.val s * right v s ∂edgeMeasure) =
      (∫ s, right g.val s * right (utility B) s ∂edgeMeasure) -
      ∫ s, right g.val s * right (utility M) s ∂edgeMeasure := by
    have hi (N : Mechanism) := int_mul_bounded (edgeInt_of_cont (right_cont g.cont))
      (right_u_meas N).aestronglyMeasurable (ae_edge.mono fun _ hs => utility_bound N ⟨memI1, hs⟩)
    simp only [right, v, mul_sub]
    exact bochner_sub (hi B) (hi M)
  have hvB₂ : (∫ s, top g.val s * top v s ∂edgeMeasure) =
      (∫ s, top g.val s * top (utility B) s ∂edgeMeasure) -
      ∫ s, top g.val s * top (utility M) s ∂edgeMeasure := by
    have hi (N : Mechanism) := int_mul_bounded (edgeInt_of_cont (top_cont g.cont))
      (top_u_meas N).aestronglyMeasurable (ae_edge.mono fun _ hs => utility_bound N ⟨hs, memI1⟩)
    simp only [top, v, mul_sub]
    exact bochner_sub (hi B) (hi M)
  have hvW : (∫ z, weight g z * v z ∂squareMeasure) =
      (∫ z, weight g z * utility B z ∂squareMeasure) -
      ∫ z, weight g z * utility M z ∂squareMeasure := by
    simp only [v, mul_sub]
    exact bochner_sub (square_times_u B (squareInt_of_cont (weight_cont g)))
      (square_times_u M (squareInt_of_cont (weight_cont g)))
  change revenue g M ≤ revenue g B
  rw [revenue_parts g M, revenue_parts g B]
  linarith only [ht₁, ht₂, hle, hvB₁, hvB₂, hvW]


private theorem edge_ae_ne (a : ℝ) : ∀ᵐ s ∂edgeMeasure, s ≠ a :=
  ae_mono Measure.restrict_le_self (volume.ae_ne a)

private theorem slice_range {J : Set ℝ} (hJ : MeasurableSet J) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (h : ∀ᵐ x ∂edgeMeasure, x ∈ J ↔ x ∈ Icc a b) (F : ℝ → ℝ) :
    (∫ x, J.indicator F x ∂edgeMeasure) = ∫ x in a..b, F x := by
  rw [MeasureTheory.integral_indicator hJ, Measure.restrict_congr_set h]
  change (∫ x, F x ∂(volume.restrict I).restrict (Icc a b)) = _
  rw [Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha.1 hb.2),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

private def excludedMass (H : ℝ × ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ z, (sumRegion p)ᶜ.indicator H z ∂squareMeasure

private theorem excluded_slice (H : ℝ × ℝ → ℝ) {p s : ℝ} (hp : p ∈ I) (hs : s ∈ I) :
    (∫ x, (sumRegion p)ᶜ.indicator H (x, s) ∂edgeMeasure) =
      ∫ x in (0 : ℝ)..max 0 (p - s), H (x, s) := by
  let b : ℝ := max 0 (p - s)
  have hb : b ∈ I := ⟨le_max_left _ _, max_le zero_le_one (by linarith [hp.2, hs.1])⟩
  rw [← slice_range (J := Iio (p - s)) measurableSet_Iio memI0 hb hb.1]
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    have h : (x, s) ∈ (sumRegion p)ᶜ ↔ x ∈ Iio (p - s) := by
      change (¬ p ≤ x + s) ↔ x < p - s
      exact ⟨fun h => lt_sub_iff_add_lt.mpr (lt_of_not_ge h),
        fun h => not_le_of_gt (lt_sub_iff_add_lt.mp h)⟩
    by_cases hx : x ∈ Iio (p - s)
    · rw [indicator_of_mem (h.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (fun hx' => hx (h.mp hx')), indicator_of_notMem hx]
  · filter_upwards [ae_edge, edge_ae_ne b] with x hx hne
    change x < p - s ↔ 0 ≤ x ∧ x ≤ b
    by_cases hh : 0 ≤ p - s
    · rw [show b = p - s from max_eq_right hh] at hne ⊢
      exact ⟨fun h => ⟨hx.1, h.le⟩, fun h => lt_of_le_of_ne h.2 hne⟩
    · rw [show b = 0 from max_eq_left (le_of_not_ge hh)] at hne ⊢
      constructor
      · intro h
        exact False.elim (hh (hx.1.trans h.le))
      · intro h
        exact False.elim (hne (le_antisymm h.2 hx.1))

private theorem excluded_iterated {H : ℝ × ℝ → ℝ} (hH : Integrable H squareMeasure)
    {p : ℝ} (hp : p ∈ I) :
    excludedMass H p = ∫ s, (∫ x in (0 : ℝ)..max 0 (p - s), H (x, s)) ∂edgeMeasure := by
  rw [excludedMass, integral_prod_symm _ (hH.indicator (sumRegion_meas p).compl)]
  exact MeasureTheory.integral_congr_ae (ae_edge.mono fun _ hs => excluded_slice H hp hs)

private theorem excluded_cont {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H square)
    (hbound : ∀ z ∈ square, |H z| ≤ 136) : ContinuousOn (excludedMass H) I := by
  apply (lipschitz_of_ordered (K := 136) _).continuousOn
  intro a ha b hb hab
  let F (p s : ℝ) := ∫ x in (0 : ℝ)..max 0 (p - s), H (x, s)
  have hf (p : ℝ) (hp : p ∈ I) : Integrable (F p) edgeMeasure :=
    ((squareInt_of_cont hH).indicator (sumRegion_meas p).compl).integral_prod_right.congr
      (ae_edge.mono fun s hs => excluded_slice H hp hs)
  rw [excluded_iterated (squareInt_of_cont hH) hb, excluded_iterated (squareInt_of_cont hH) ha]
  change |(∫ s, F b s ∂edgeMeasure) - ∫ s, F a s ∂edgeMeasure| ≤ _
  rw [edge_integral (F b), edge_integral (F a)]
  apply (integral_diff_bound zero_le_one (intOn (hf b hb) memI0 memI1)
    (intOn (hf a ha) memI0 memI1) (C := 136 * (b - a)) ?_).trans_eq
  · norm_num
  · intro s hs
    let l := max 0 (a - s)
    let r := max 0 (b - s)
    have hl : l ∈ I := ⟨le_max_left _ _, max_le zero_le_one (by linarith [ha.2, hs.1])⟩
    have hr : r ∈ I := ⟨le_max_left _ _, max_le zero_le_one (by linarith [hb.2, hs.1])⟩
    have hlr : l ≤ r := max_le_max_left _ (by linarith)
    have hlen : r - l ≤ b - a := by
      apply sub_le_iff_le_add.mpr
      refine max_le ?_ ?_
      · linarith [hl.1]
      · linarith [le_max_right (0 : ℝ) (a - s)]
    have hi := edgeInt_of_cont (hH.comp (by fun_prop) (rectMap s hs))
    have hadj := integral_add_adjacent_intervals (intOn hi memI0 hl) (intOn hi hl hr)
    have heq : F b s - F a s = ∫ x in l..r, H (x, s) := by
      change F a s + (∫ x in l..r, H (x, s)) = F b s at hadj
      linarith
    rw [heq]
    exact (interval_abs_bound hlr (intOn hi hl hr) (fun x hx =>
      hbound (x, s) ⟨⟨hl.1.trans hx.1, hx.2.trans hr.2⟩, hs⟩)).trans (by linarith)

private def denom (z : ℝ × ℝ) : ℝ := 1 + 4 * z.1 + 4 * z.2
private def centerVal (z : ℝ × ℝ) : ℝ := 45 / denom z ^ 3
private def centerPartial (z : ℝ × ℝ) : ℝ := -540 / denom z ^ 4
private def centerWeight (z : ℝ × ℝ) : ℝ := 135 / denom z ^ 4

private theorem denom_bounds {z : ℝ × ℝ} (hz : z ∈ square) :
    1 ≤ denom z ∧ denom z ≤ 9 := by
  have hx := hz.1
  have hy := hz.2
  unfold denom
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem denom_pos {z : ℝ × ℝ} (hz : z ∈ square) : 0 < denom z :=
  zero_lt_one.trans_le (denom_bounds hz).1

private theorem affine_div_deriv (a C : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < a + 4 * s) :
    HasDerivAt (fun t : ℝ => C / (a + 4 * t) ^ (n + 1))
      (-(C * ((n : ℝ) + 1) * 4) / (a + 4 * s) ^ (n + 2)) s := by
  have ha : HasDerivAt (fun t : ℝ => a + 4 * t) 4 s := by
    simpa [Pi.mul_def] using ((hasDerivAt_id s).const_mul (4 : ℝ)).const_add a
  have h := (hasDerivAt_const s C).div (ha.pow (n + 1)) (pow_ne_zero _ hs.ne')
  convert h using 1
  push_cast
  simp only [Pi.pow_apply, Nat.add_sub_cancel, zero_mul, zero_sub,
    pow_succ _ (n + 1), pow_succ _ n]
  field_simp [hs.ne', pow_ne_zero n hs.ne'] <;> ring

private theorem integrate_cube {a l r : ℝ} (hlr : l ≤ r) (ha : 0 < a + 4 * l) :
    (∫ t in l..r, 1 / (a + 4 * t) ^ 3) =
      (1 / 8) * (1 / (a + 4 * l) ^ 2 - 1 / (a + 4 * r) ^ 2) := by
  have hp (s : ℝ) (h : s ∈ Icc l r) : 0 < a + 4 * s := by linarith [h.1]
  have hd (s : ℝ) (h : s ∈ Icc l r) :
      HasDerivAt (fun t : ℝ => (-1 / 8) / (a + 4 * t) ^ 2) (1 / (a + 4 * s) ^ 3) s := by
    convert affine_div_deriv a (-1 / 8) 1 (hp s h) using 1 <;> norm_num
  have hc : ContinuousOn (fun t : ℝ => 1 / (a + 4 * t) ^ 3) (Icc l r) :=
    (show ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc l r) from continuousOn_const).div
      (show ContinuousOn (fun t : ℝ => (a + 4 * t) ^ 3) (Icc l r) by fun_prop)
      (fun t ht => pow_ne_zero _ (hp t ht).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s (by simpa [uIcc_of_le hlr] using hs))
    (ContinuousOn.intervalIntegrable_of_Icc hlr hc)
  rw [h]
  ring

private theorem integrate_weight {a l r : ℝ} (hlr : l ≤ r) (ha : 0 < a + 4 * l) :
    (∫ t in l..r, 135 / (a + 4 * t) ^ 4) =
      (45 / 4) * (1 / (a + 4 * l) ^ 3 - 1 / (a + 4 * r) ^ 3) := by
  have hp (s : ℝ) (h : s ∈ Icc l r) : 0 < a + 4 * s := by linarith [h.1]
  have hd (s : ℝ) (h : s ∈ Icc l r) :
      HasDerivAt (fun t : ℝ => (-45 / 4) / (a + 4 * t) ^ 3)
        (135 / (a + 4 * s) ^ 4) s := by
    convert affine_div_deriv a (-45 / 4) 2 (hp s h) using 1 <;> norm_num
  have hc : ContinuousOn (fun t : ℝ => 135 / (a + 4 * t) ^ 4) (Icc l r) :=
    (show ContinuousOn (fun _ : ℝ => (135 : ℝ)) (Icc l r) from continuousOn_const).div
      (show ContinuousOn (fun t : ℝ => (a + 4 * t) ^ 4) (Icc l r) by fun_prop)
      (fun t ht => pow_ne_zero _ (hp t ht).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s (by simpa [uIcc_of_le hlr] using hs))
    (ContinuousOn.intervalIntegrable_of_Icc hlr hc)
  rw [h]
  ring

private theorem center_cont : ContinuousOn centerVal square := by
  unfold centerVal
  apply continuousOn_const.div ((show Continuous denom by unfold denom; fun_prop).pow 3).continuousOn
  exact fun _ hz => pow_ne_zero _ (denom_pos hz).ne'

private theorem partial_cont : ContinuousOn centerPartial square := by
  unfold centerPartial
  apply continuousOn_const.div ((show Continuous denom by unfold denom; fun_prop).pow 4).continuousOn
  exact fun _ hz => pow_ne_zero _ (denom_pos hz).ne'

private theorem centerWeight_cont : ContinuousOn centerWeight square := by
  unfold centerWeight
  apply continuousOn_const.div ((show Continuous denom by unfold denom; fun_prop).pow 4).continuousOn
  exact fun _ hz => pow_ne_zero _ (denom_pos hz).ne'

private theorem center_mass : (∫ z, centerVal z ∂squareMeasure) = 1 := by
  rw [integral_prod _ (squareInt_of_cont center_cont)]
  have h : (∫ x, (∫ y, centerVal (x, y) ∂edgeMeasure) ∂edgeMeasure) =
      ∫ x, (45 / 8) * (1 / (1 + 4 * x) ^ 2 - 1 / (5 + 4 * x) ^ 2) ∂edgeMeasure := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_edge] with x hx
    rw [edge_integral]
    have hh := integrate_cube (a := 1 + 4 * x) (l := 0) (r := 1) zero_le_one
      (by linarith [hx.1])
    calc
      _ = 45 * (∫ y in (0 : ℝ)..1, 1 / ((1 + 4 * x) + 4 * y) ^ 3) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro y _
        simp only [centerVal, denom, Prod.fst, Prod.snd]
        ring
      _ = _ := by rw [hh]; ring_nf
  rw [h, edge_integral, intervalIntegral.integral_const_mul]
  have hInt (a : ℝ) (ha : 0 < a) :
      IntervalIntegrable (fun x : ℝ => 1 / (a + 4 * x) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact (show ContinuousOn (fun _ : ℝ => (1 : ℝ)) I from continuousOn_const).div
      (show ContinuousOn (fun x : ℝ => (a + 4 * x) ^ 2) I by fun_prop)
      (fun x hx => pow_ne_zero _ (by linarith [hx.1]))
  have hEval (a : ℝ) (ha : 0 < a) :
      (∫ x in (0 : ℝ)..1, 1 / (a + 4 * x) ^ 2) = (1 / 4) * (1 / a - 1 / (a + 4)) := by
    have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun x : ℝ => (-1 / 4) / (a + 4 * x) ^ 1) (1 / (a + 4 * s) ^ 2) s := by
      convert affine_div_deriv a (-1 / 4) 0 (by linarith [hs.1] : 0 < a + 4 * s) using 1 <;> norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hd s (by simpa [uIcc_of_le zero_le_one] using hs)) (hInt a ha)]
    simp only [pow_one, mul_one, mul_zero, add_zero]
    ring
  rw [intervalIntegral.integral_sub (hInt 1 (by norm_num)) (hInt 5 (by norm_num)),
    hEval 1 (by norm_num), hEval 5 (by norm_num)]
  norm_num

/-- The center of the ball has equal partial fields and unit mass. -/
def center : Density where
  val := centerVal
  dx := centerPartial
  dy := centerPartial
  cont := center_cont
  cont_dx := partial_cont
  cont_dy := partial_cont
  smooth := by
    unfold centerVal
    have hC : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => (45 : ℝ)) interiorSquare := by fun_prop
    have hD : ContDiffOn ℝ 1 (fun z => denom z ^ 3) interiorSquare := by
      unfold denom
      fun_prop
    exact hC.div hD (fun z hz =>
      pow_ne_zero _ (denom_pos ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩).ne')
  has_dx := by
    intro z hz
    have hz' : z ∈ square := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    have h : 0 < (1 + 4 * z.2) + 4 * z.1 := by linarith [denom_pos hz', hz.1.1, hz.2.1]
    have he : (fun s => centerVal (s, z.2)) = fun s => 45 / (1 + 4 * z.2 + 4 * s) ^ 3 := by
      funext s
      unfold centerVal denom
      congr 2
      ring
    rw [he]
    convert affine_div_deriv (1 + 4 * z.2) 45 2 h using 1
    unfold centerPartial denom
    rw [show 1 + 4 * z.1 + 4 * z.2 = 1 + 4 * z.2 + 4 * z.1 by ring]
    norm_num
  has_dy := by
    intro z hz
    have h : 0 < (1 + 4 * z.1) + 4 * z.2 := by linarith [hz.1.1, hz.2.1]
    convert affine_div_deriv (1 + 4 * z.1) 45 2 h using 1 <;> norm_num [centerVal, centerPartial, denom]
  nonneg := fun z hz => div_nonneg (by norm_num) (pow_nonneg (denom_pos hz).le _)
  mass := center_mass

private theorem weight_center {z : ℝ × ℝ} (hz : z ∈ square) :
    weight center z = centerWeight z := by
  change 3 * centerVal z + z.1 * centerPartial z + z.2 * centerPartial z = centerWeight z
  unfold centerVal centerPartial centerWeight
  field_simp [(denom_pos hz).ne']
  unfold denom
  ring

private theorem centerW_bounds {z : ℝ × ℝ} (hz : z ∈ square) :
    5 / 243 ≤ centerWeight z ∧ centerWeight z ≤ 135 := by
  obtain ⟨hl, hu⟩ := denom_bounds hz
  have hp := denom_pos hz
  have hlo : (1 : ℝ) ≤ denom z ^ 4 := by simpa using pow_le_pow_left₀ zero_le_one hl 4
  have hhi := pow_le_pow_left₀ hp.le hu 4
  unfold centerWeight
  constructor
  · apply (le_div_iff₀ (pow_pos hp _)).mpr
    norm_num at hhi
    linarith
  · apply (div_le_iff₀ (pow_pos hp _)).mpr
    linarith

private theorem close_fields (g : Density) (h : densityDist g center < 1 / 2000)
    {z : ℝ × ℝ} (hz : z ∈ square) :
    |g.val z - centerVal z| ≤ 1 / 2000 ∧ |weight g z - centerWeight z| ≤ 3 / 2000 := by
  let a := supAbs (fun z => g.val z - center.val z)
  let b := supAbs (fun z => g.dx z - center.dx z)
  let c := supAbs (fun z => g.dy z - center.dy z)
  have ha := le_supAbs (g.cont.sub center.cont) hz
  have hb := le_supAbs (g.cont_dx.sub center.cont_dx) hz
  have hc := le_supAbs (g.cont_dy.sub center.cont_dy) hz
  have ha₀ := supAbs_nonneg (g.cont.sub center.cont)
  have hb₀ := supAbs_nonneg (g.cont_dx.sub center.cont_dx)
  have hc₀ := supAbs_nonneg (g.cont_dy.sub center.cont_dy)
  change a + b + c < 1 / 2000 at h
  change 0 ≤ b at hb₀
  change 0 ≤ c at hc₀
  change |g.val z - center.val z| ≤ a at ha
  change |g.dx z - center.dx z| ≤ b at hb
  change |g.dy z - center.dy z| ≤ c at hc
  constructor
  · change |g.val z - center.val z| ≤ _
    linarith
  · rw [← weight_center hz]
    have he : weight g z - weight center z =
        3 * (g.val z - center.val z) + z.1 * (g.dx z - center.dx z) +
        z.2 * (g.dy z - center.dy z) := by unfold weight; ring
    rw [he]
    have h₁ := abs_add_le (3 * (g.val z - center.val z)) (z.1 * (g.dx z - center.dx z))
    have h₂ := abs_add_le (3 * (g.val z - center.val z) + z.1 * (g.dx z - center.dx z))
      (z.2 * (g.dy z - center.dy z))
    have h₃ := mul_le_mul hz.1.2 hb (abs_nonneg _) zero_le_one
    have h₄ := mul_le_mul hz.2.2 hc (abs_nonneg _) zero_le_one
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_mul z.1, abs_of_nonneg hz.1.1] at h₁
    rw [abs_mul z.2, abs_of_nonneg hz.2.1] at h₂
    linarith

private theorem weight_positive (g : Density) (h : densityDist g center < 1 / 2000)
    {z : ℝ × ℝ} (hz : z ∈ square) : 0 ≤ weight g z := by
  linarith [(abs_le.mp (close_fields g h hz).2).1, (centerW_bounds hz).1]

private theorem weight_bounded (g : Density) (h : densityDist g center < 1 / 2000)
    {z : ℝ × ℝ} (hz : z ∈ square) : |weight g z| ≤ 136 := by
  rw [abs_of_nonneg (weight_positive g h hz)]
  linarith [(abs_le.mp (close_fields g h hz).2).2, (centerW_bounds hz).2]


private theorem excluded_center {p : ℝ} (hp : p ∈ I) :
    excludedMass centerWeight p =
      45 * p ^ 2 * (3 + 4 * p) / (2 * (1 + 4 * p) ^ 3) := by
  let L (s : ℝ) := ∫ x in (0 : ℝ)..max 0 (p - s), centerWeight (x, s)
  let K (s : ℝ) := 1 / (1 + 4 * s) ^ 3
  have hiL : Integrable L edgeMeasure :=
    ((squareInt_of_cont centerWeight_cont).indicator (sumRegion_meas p).compl).integral_prod_right.congr
      (ae_edge.mono fun s hs => excluded_slice centerWeight hp hs)
  have hl {s : ℝ} (hs : s ∈ Icc (0 : ℝ) p) :
      L s = (45 / 4) * (K s - K p) := by
    have hps : 0 ≤ p - s := sub_nonneg.mpr hs.2
    simp only [L, max_eq_right hps]
    have h := integrate_weight (a := 1 + 4 * s) hps (by linarith [hs.1])
    calc
      _ = ∫ x in (0 : ℝ)..p - s, 135 / ((1 + 4 * s) + 4 * x) ^ 4 := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [centerWeight, denom, Prod.fst, Prod.snd]
        ring
      _ = _ := by rw [h]; simp only [K]; ring_nf
  have hz : (∫ s in p..1, L s) = 0 := by
    calc
      _ = ∫ _ in p..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hp.2]
        intro s hs
        simp [L, max_eq_left (sub_nonpos.mpr hs.1)]
      _ = 0 := by simp
  have hcK : ContinuousOn K (Icc 0 p) := by
    apply ContinuousOn.div (show ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 p) from continuousOn_const)
      (show ContinuousOn (fun s : ℝ => (1 + 4 * s) ^ 3) (Icc 0 p) by fun_prop)
    intro s hs
    exact pow_ne_zero _ (by linarith [hs.1])
  have hiz := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hp.1 hcK
  have hadj := integral_add_adjacent_intervals (intOn hiL memI0 hp) (intOn hiL hp memI1)
  rw [hz, add_zero] at hadj
  rw [excluded_iterated (squareInt_of_cont centerWeight_cont) hp]
  change (∫ s, L s ∂edgeMeasure) = _
  rw [edge_integral, ← hadj]
  calc
    _ = ∫ s in (0 : ℝ)..p, (45 / 4) * (K s - K p) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hp.1]
      exact fun _ hs => hl hs
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hiz intervalIntegrable_const]
      have HK : (∫ s in (0 : ℝ)..p, K s) =
          (1 / 8) * (1 / (1 + 4 * 0) ^ 2 - 1 / (1 + 4 * p) ^ 2) :=
        integrate_cube hp.1 (by norm_num)
      rw [HK, intervalIntegral.integral_const]
      simp only [K, smul_eq_mul]
      have hden : 0 < 1 + 4 * p := by linarith [hp.1]
      field_simp [hden.ne'] <;> ring

private theorem square_const (c : ℝ) : (∫ _ : ℝ × ℝ, c ∂squareMeasure) = c := by
  rw [integral_prod _ (integrable_const c)]
  simp only [edge_integral, intervalIntegral.integral_const, sub_zero, one_smul]

private theorem excluded_close (g : Density) (h : densityDist g center < 1 / 2000) (p : ℝ) :
    |excludedMass (weight g) p - excludedMass centerWeight p| ≤ 3 / 2000 := by
  let E := (sumRegion p)ᶜ
  have hi := (squareInt_of_cont (weight_cont g)).indicator (sumRegion_meas p).compl
  have hj := (squareInt_of_cont centerWeight_cont).indicator (sumRegion_meas p).compl
  rw [excludedMass, excludedMass, ← bochner_sub hi hj]
  have hae : ∀ᵐ z ∂squareMeasure, |E.indicator (weight g) z - E.indicator centerWeight z| ≤ 3 / 2000 := by
    filter_upwards [ae_square] with z hz
    by_cases he : z ∈ E
    · simpa [indicator_of_mem he] using (close_fields g h hz).2
    · simp [indicator_of_notMem he]
      norm_num
  apply abs_le.mpr
  constructor
  · rw [← square_const (-(3 / 2000) : ℝ)]
    exact integral_mono_ae (integrable_const _) (hi.sub hj) (hae.mono fun _ hz => (abs_le.mp hz).1)
  · rw [← square_const (3 / 2000 : ℝ)]
    exact integral_mono_ae (hi.sub hj) (integrable_const _) (hae.mono fun _ hz => (abs_le.mp hz).2)

private theorem cutoff_exists (g : Density) (h : densityDist g center < 1 / 2000) :
    ∃ p ∈ Icc (9 / 20 : ℝ) (23 / 50), excludedMass (weight g) p = 1 := by
  have ha : (9 / 20 : ℝ) ∈ I := by norm_num
  have hb : (23 / 50 : ℝ) ∈ I := by norm_num
  have hL := (abs_le.mp (excluded_close g h (9 / 20))).2
  have hR := (abs_le.mp (excluded_close g h (23 / 50))).1
  rw [excluded_center ha] at hL
  rw [excluded_center hb] at hR
  norm_num at hL hR
  have hc := (excluded_cont (weight_cont g) (fun _ hz => weight_bounded g h hz)).mono
    (Icc_subset_Icc ha.1 hb.2)
  have hmem : (1 : ℝ) ∈ Icc (excludedMass (weight g) (9 / 20))
      (excludedMass (weight g) (23 / 50)) := ⟨by linarith, by linarith⟩
  exact intermediate_value_Icc (by norm_num : (9 / 20 : ℝ) ≤ 23 / 50) hc hmem

private def rightRegion (p : ℝ) : Set (ℝ × ℝ) :=
  sumRegion p ∩ {z | z.2 ≤ z.1}

private def topRegion (p : ℝ) : Set (ℝ × ℝ) :=
  sumRegion p ∩ {z | z.1 < z.2}

private theorem rightRegion_meas (p : ℝ) : MeasurableSet (rightRegion p) :=
  (sumRegion_meas p).inter (measurableSet_le measurable_snd measurable_fst)

private theorem topRegion_meas (p : ℝ) : MeasurableSet (topRegion p) :=
  (sumRegion_meas p).inter (measurableSet_lt measurable_fst measurable_snd)

private theorem diagonal_split (H : ℝ × ℝ → ℝ) (p : ℝ) (z : ℝ × ℝ) :
    (rightRegion p).indicator H z + (topRegion p).indicator H z =
    (sumRegion p).indicator H z := by
  by_cases hd : z.2 ≤ z.1
  · by_cases h : z ∈ sumRegion p <;>
      simp [rightRegion, topRegion, h, hd, not_lt_of_ge hd]
  · by_cases h : z ∈ sumRegion p <;>
      simp [rightRegion, topRegion, h, hd, lt_of_not_ge hd]

private def lower (p s : ℝ) : ℝ := max s (p - s)

private theorem lower_mem {p s : ℝ} (hp : p ∈ I) (hs : s ∈ I) : lower p s ∈ I :=
  ⟨hs.1.trans (le_max_left _ _), max_le hs.2 (by linarith [hp.2, hs.1])⟩

private theorem right_slice (H : ℝ × ℝ → ℝ) {p s : ℝ} (hp : p ∈ I) (hs : s ∈ I) :
    rightMarginal ((rightRegion p).indicator H) s =
      ∫ x in lower p s..1, H (x, s) := by
  let J := Icc (lower p s) 1
  have hi : ∀ᵐ x ∂edgeMeasure, x ∈ J ↔ x ∈ Icc (lower p s) 1 := ae_of_all _ fun _ => Iff.rfl
  rw [← slice_range measurableSet_Icc (lower_mem hp hs) memI1 (lower_mem hp hs).2 hi]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_edge] with x hx
  have h : (x, s) ∈ rightRegion p ↔ x ∈ J := by
    change (p ≤ x + s ∧ s ≤ x) ↔ max s (p - s) ≤ x ∧ x ≤ 1
    rw [max_le_iff]
    constructor
    · intro hh
      exact ⟨⟨hh.2, by linarith [hh.1]⟩, hx.2⟩
    · intro hh
      exact ⟨by linarith [hh.1.2], hh.1.1⟩
  by_cases hx' : x ∈ J
  · rw [indicator_of_mem (h.mpr hx'), indicator_of_mem hx']
  · rw [indicator_of_notMem (fun ht => hx' (h.mp ht)), indicator_of_notMem hx']

private theorem top_slice (H : ℝ × ℝ → ℝ) {p s : ℝ} (hp : p ∈ I) (hs : s ∈ I) :
    topMarginal ((topRegion p).indicator H) s =
      ∫ x in lower p s..1, H (s, x) := by
  let J := Icc (lower p s) 1
  have hi : ∀ᵐ x ∂edgeMeasure, x ∈ J ↔ x ∈ Icc (lower p s) 1 := ae_of_all _ fun _ => Iff.rfl
  rw [← slice_range measurableSet_Icc (lower_mem hp hs) memI1 (lower_mem hp hs).2 hi]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_edge, edge_ae_ne s] with x hx hne
  have h : (s, x) ∈ topRegion p ↔ x ∈ J := by
    change (p ≤ s + x ∧ s < x) ↔ max s (p - s) ≤ x ∧ x ≤ 1
    rw [max_le_iff]
    constructor
    · intro hh
      exact ⟨⟨hh.2.le, by linarith [hh.1]⟩, hx.2⟩
    · intro hh
      exact ⟨by linarith [hh.1.2], lt_of_le_of_ne hh.1.1 hne.symm⟩
  by_cases hx' : x ∈ J
  · rw [indicator_of_mem (h.mpr hx'), indicator_of_mem hx']
  · rw [indicator_of_notMem (fun ht => hx' (h.mp ht)), indicator_of_notMem hx']

private def surplusRight (g : Density) (p : ℝ) (s : ℝ) : ℝ :=
  right g.val s - rightMarginal ((rightRegion p).indicator (weight g)) s

private def surplusTop (g : Density) (p : ℝ) (s : ℝ) : ℝ :=
  top g.val s - topMarginal ((topRegion p).indicator (weight g)) s

private theorem surplusRight_int (g : Density) (p : ℝ) : Integrable (surplusRight g p) edgeMeasure :=
  (edgeInt_of_cont (right_cont g.cont)).sub
    ((squareInt_of_cont (weight_cont g)).indicator (rightRegion_meas p)).integral_prod_right

private theorem surplusTop_int (g : Density) (p : ℝ) : Integrable (surplusTop g p) edgeMeasure :=
  (edgeInt_of_cont (top_cont g.cont)).sub
    ((squareInt_of_cont (weight_cont g)).indicator (topRegion_meas p)).integral_prod_left

private theorem surplus_sum (g : Density) (p : ℝ) :
    (∫ s, surplusRight g p s ∂edgeMeasure) + (∫ s, surplusTop g p s ∂edgeMeasure) =
      excludedMass (weight g) p - 1 := by
  let H := weight g
  let R := (rightRegion p).indicator H
  let T := (topRegion p).indicator H
  have hi := squareInt_of_cont (weight_cont g)
  have hR : Integrable R squareMeasure := hi.indicator (rightRegion_meas p)
  have hT : Integrable T squareMeasure := hi.indicator (topRegion_meas p)
  have h₁ : (∫ s, surplusRight g p s ∂edgeMeasure) =
      (∫ s, right g.val s ∂edgeMeasure) - ∫ z, R z ∂squareMeasure := by
    rw [integral_prod_symm _ hR]
    exact bochner_sub (edgeInt_of_cont (right_cont g.cont)) hR.integral_prod_right
  have h₂ : (∫ s, surplusTop g p s ∂edgeMeasure) =
      (∫ s, top g.val s ∂edgeMeasure) - ∫ z, T z ∂squareMeasure := by
    rw [integral_prod _ hT]
    exact bochner_sub (edgeInt_of_cont (top_cont g.cont)) hT.integral_prod_left
  have h₃ : (∫ z, R z ∂squareMeasure) + (∫ z, T z ∂squareMeasure) =
      ∫ z, (sumRegion p).indicator H z ∂squareMeasure := by
    rw [← bochner_add hR hT]
    exact MeasureTheory.integral_congr_ae (ae_of_all _ (diagonal_split H p))
  have h₄ : (∫ z, (sumRegion p).indicator H z ∂squareMeasure) + excludedMass H p =
      ∫ z, H z ∂squareMeasure := by
    rw [excludedMass, ← bochner_add (hi.indicator (sumRegion_meas p))
      (hi.indicator (sumRegion_meas p).compl)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ sumRegion p
    · rw [indicator_of_mem hz, indicator_of_notMem (by simpa using hz), add_zero]
    · rw [indicator_of_notMem hz, indicator_of_mem (show z ∈ (sumRegion p)ᶜ from hz), zero_add]
  rw [h₁, h₂]
  linarith only [h₃, h₄, weight_mass g]

private def referenceEdge (p s : ℝ) : ℝ :=
  225 / (4 * (5 + 4 * s) ^ 3) - 45 / (4 * (1 + 4 * max p (2 * s)) ^ 3)

private theorem reference_cont {p : ℝ} (hp : p ∈ I) : ContinuousOn (referenceEdge p) I := by
  unfold referenceEdge
  apply ContinuousOn.sub
  · exact (show ContinuousOn (fun _ : ℝ => (225 : ℝ)) I from continuousOn_const).div
      (show ContinuousOn (fun s : ℝ => 4 * (5 + 4 * s) ^ 3) I by fun_prop)
      (fun s hs => by
        have h : 0 < (5 : ℝ) + 4 * s := by linarith [hs.1]
        exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 3 h.ne'))
  · exact (show ContinuousOn (fun _ : ℝ => (45 : ℝ)) I from continuousOn_const).div
      (show ContinuousOn (fun s : ℝ => 4 * (1 + 4 * max p (2 * s)) ^ 3) I by fun_prop)
      (fun s _ => by
        have h : 0 < (1 : ℝ) + 4 * max p (2 * s) := by
          linarith [le_max_left p (2 * s), hp.1]
        exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 3 h.ne'))

private theorem reference_formula {p s : ℝ} (hp : p ∈ I) (hs : s ∈ I) :
    referenceEdge p s = centerVal (1, s) -
      ∫ x in lower p s..1, centerWeight (x, s) := by
  have hl := lower_mem hp hs
  have he : 1 + 4 * s + 4 * lower p s = 1 + 4 * max p (2 * s) := by
    by_cases h : s ≤ p - s
    · rw [lower, max_eq_right h, max_eq_left (by linarith : 2 * s ≤ p)]
      ring
    · rw [lower, max_eq_left (le_of_not_ge h), max_eq_right (by linarith : p ≤ 2 * s)]
      ring
  have h : (∫ x in lower p s..1, centerWeight (x, s)) =
      (45 / 4) * (1 / (1 + 4 * max p (2 * s)) ^ 3 - 1 / (5 + 4 * s) ^ 3) := by
    calc
      _ = ∫ x in lower p s..1, 135 / ((1 + 4 * s) + 4 * x) ^ 4 := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [centerWeight, denom, Prod.fst, Prod.snd]
        ring
      _ = _ := by rw [integrate_weight hl.2 (by linarith [hs.1, hl.1]), he]; ring_nf
  rw [h]
  simp only [referenceEdge, centerVal, denom, Prod.fst, Prod.snd]
  norm_num
  have h1 : 0 < (5 : ℝ) + 4 * s := by linarith [hs.1]
  have h2 : 0 < (1 : ℝ) + 4 * max p (2 * s) := by linarith [hp.1, le_max_left p (2 * s)]
  field_simp [h1.ne', h2.ne'] <;> ring

private theorem reference_close_slice (g : Density) (h : densityDist g center < 1 / 2000)
    {p s : ℝ} (hp : p ∈ I) (hs : s ∈ I)
    {φ : ℝ → ℝ × ℝ} (hm : MapsTo φ I square) (hc : Continuous φ)
    (hv : ∀ x, centerVal (φ x) = centerVal (x, s))
    (hw : ∀ x, centerWeight (φ x) = centerWeight (x, s)) :
    |(g.val (φ 1) - ∫ x in lower p s..1, weight g (φ x)) - referenceEdge p s| ≤ 1 / 500 := by
  have hl := lower_mem hp hs
  have hi := edgeInt_of_cont ((weight_cont g).comp hc.continuousOn hm)
  have hj := edgeInt_of_cont (centerWeight_cont.comp (by fun_prop) (rectMap s hs))
  have hn := integral_diff_bound hl.2 (intOn hi hl memI1) (intOn hj hl memI1)
    (C := 3 / 2000) (fun x hx => by
      change |weight g (φ x) - centerWeight (x, s)| ≤ _
      rw [← hw x]
      exact (close_fields g h (hm ⟨hl.1.trans hx.1, hx.2⟩)).2)
  have h₀ := (close_fields g h (hm memI1)).1
  rw [hv 1] at h₀
  rw [reference_formula hp hs]
  let a := g.val (φ 1) - centerVal (1, s)
  let b := (∫ x in lower p s..1, weight g (φ x)) -
    ∫ x in lower p s..1, centerWeight (x, s)
  change |a| ≤ 1 / 2000 at h₀
  change |b| ≤ (3 / 2000) * (1 - lower p s) at hn
  have he : (g.val (φ 1) - ∫ x in lower p s..1, weight g (φ x)) -
      (centerVal (1, s) - ∫ x in lower p s..1, centerWeight (x, s)) = a - b := by
    dsimp [a, b]; ring
  rw [he]
  linarith [abs_sub a b, hl.1]

private theorem surplus_close (g : Density) (h : densityDist g center < 1 / 2000)
    {p s : ℝ} (hp : p ∈ I) (hs : s ∈ I) :
    |surplusRight g p s - referenceEdge p s| ≤ 1 / 500 ∧
    |surplusTop g p s - referenceEdge p s| ≤ 1 / 500 := by
  constructor
  · rw [surplusRight, right_slice _ hp hs]
    exact reference_close_slice g h hp hs (rectMap s hs) (by fun_prop) (fun _ => rfl) (fun _ => rfl)
  · rw [surplusTop, top_slice _ hp hs]
    exact reference_close_slice g h hp hs (φ := fun x => (s, x))
      (fun _ hx => ⟨hs, hx⟩) (by fun_prop)
      (fun x => by simp only [centerVal, denom, Prod.fst, Prod.snd]; ring)
      (fun x => by simp only [centerWeight, denom, Prod.fst, Prod.snd]; ring)


private def priceBand : Set ℝ := Icc (9 / 20) (23 / 50)

private theorem price_mem {p : ℝ} (hp : p ∈ priceBand) : p ∈ I :=
  ⟨by linarith [hp.1], by linarith [hp.2]⟩

private theorem reference_low {p s : ℝ} (hp : p ∈ priceBand) (hs : s ∈ I)
    (hl : 2 * s ≤ p) : referenceEdge p s ≤ -1 / 25 := by
  rw [referenceEdge, max_eq_left hl]
  have h1 : (5 : ℝ) ^ 3 ≤ (5 + 4 * s) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [hs.1]) _
  have h2 : (1 + 4 * p) ^ 3 ≤ (71 / 25 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith [hp.1]) (by linarith [hp.2]) _
  have hs0 : 0 < (5 : ℝ) + 4 * s := by linarith [hs.1]
  have ha : 225 / (4 * (5 + 4 * s) ^ 3) ≤ (9 / 20 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (5 + 4 * s) ^ 3)).mpr
    norm_num at h1
    linarith
  have hp0 : 0 < 1 + 4 * p := by linarith [hp.1]
  have hb : (703125 / 1431644 : ℝ) ≤ 45 / (4 * (1 + 4 * p) ^ 3) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * (1 + 4 * p) ^ 3)).mpr
    norm_num at h2
    linarith
  linarith

private def ratio (s : ℝ) : ℝ := (5 + 4 * s) / (1 + 8 * s)

private theorem ratio_nonneg {s : ℝ} (hs : s ∈ I) : 0 ≤ ratio s := by
  unfold ratio
  exact div_nonneg (by linarith [hs.1]) (by linarith [hs.1])

private theorem ratio_anti {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    ratio b ≤ ratio a := by
  unfold ratio
  apply (div_le_div_iff₀ (by linarith [hb.1]) (by linarith [ha.1])).mpr
  nlinarith only [hab]

private theorem reference_high_form {p s : ℝ} (hs : s ∈ I) (hp : p ≤ 2 * s) :
    referenceEdge p s = 45 / (4 * (5 + 4 * s) ^ 3) * (5 - ratio s ^ 3) := by
  rw [referenceEdge, max_eq_right hp, ratio]
  have ha : 0 < (5 : ℝ) + 4 * s := by linarith [hs.1]
  have hb : 0 < (1 : ℝ) + 8 * s := by linarith [hs.1]
  rw [show 1 + 4 * (2 * s) = 1 + 8 * s by ring]
  field_simp [ha.ne', hb.ne'] <;> ring

private theorem reference_high {p s : ℝ} (hp : p ∈ priceBand) (hs : s ∈ I)
    (hr : 4 / 5 ≤ s) : 1 / 18 ≤ referenceEdge p s := by
  rw [reference_high_form hs (by linarith [hp.2])]
  have hq := pow_le_pow_left₀ (ratio_nonneg hs) (ratio_anti
    (show (4 / 5 : ℝ) ∈ I by norm_num) hs hr) 3
  have hq' : ratio s ^ 3 ≤ 7 / 5 := by
    have hnum : ratio (4 / 5) ^ 3 ≤ (7 / 5 : ℝ) := by norm_num [ratio]
    exact hq.trans hnum
  have hd : (5 + 4 * s) ^ 3 ≤ (9 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) _
  have ha : 0 < (5 : ℝ) + 4 * s := by linarith [hs.1]
  have hf : (5 / 324 : ℝ) ≤ 45 / (4 * (5 + 4 * s) ^ 3) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * (5 + 4 * s) ^ 3)).mpr
    norm_num at hd
    linarith
  have hmul := mul_le_mul hf (show (18 / 5 : ℝ) ≤ 5 - ratio s ^ 3 by linarith)
    (by norm_num) (by positivity : 0 ≤ 45 / (4 * (5 + 4 * s) ^ 3))
  norm_num at hmul ⊢
  exact hmul

private theorem reference_sign {p s : ℝ} (hp : p ∈ priceBand) (hs : s ∈ I) :
    (∀ r ∈ Icc 0 s, referenceEdge p r ≤ 0) ∨
    (∀ r ∈ Icc s 1, 0 ≤ referenceEdge p r) := by
  by_cases hl : 2 * s ≤ p
  · left
    intro r hr
    exact (reference_low hp ⟨hr.1, hr.2.trans hs.2⟩ (by linarith [hr.2])).trans (by norm_num)
  · by_cases hq : ratio s ^ 3 ≤ 5
    · right
      intro r hr
      have hi : r ∈ I := ⟨hs.1.trans hr.1, hr.2⟩
      rw [reference_high_form hi (by linarith [hr.1])]
      have hpow := pow_le_pow_left₀ (ratio_nonneg hi) (ratio_anti hs hi hr.1) 3
      have ha : 0 < (5 : ℝ) + 4 * r := by linarith [hi.1]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hpow.trans hq))
    · left
      intro r hr
      have hi : r ∈ I := ⟨hr.1, hr.2.trans hs.2⟩
      by_cases hl' : 2 * r ≤ p
      · exact (reference_low hp hi hl').trans (by norm_num)
      · rw [reference_high_form hi (by linarith)]
        have hpow := pow_le_pow_left₀ (ratio_nonneg hs) (ratio_anti hi hs hr.2) 3
        have ha : 0 < (5 : ℝ) + 4 * r := by linarith [hi.1]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr ((le_of_not_ge hq).trans hpow))

private structure Band where
  lo : ℝ
  hi : ℝ
  lo_ge : 1 / 4 ≤ lo
  hi_le : hi ≤ 3 / 4
  length : hi - lo = 1 / 5

private def lowBand : Band := ⟨1 / 4, 9 / 20, by norm_num, by norm_num, by norm_num⟩
private def highBand : Band := ⟨11 / 20, 3 / 4, by norm_num, by norm_num, by norm_num⟩

private def Band.set (b : Band) : Set ℝ := Icc b.lo b.hi
private def Band.fn (b : Band) : ℝ → ℝ := b.set.indicator (fun _ => 1)

private theorem Band.lo_mem (b : Band) : b.lo ∈ I :=
  ⟨by linarith [b.lo_ge], by linarith [b.length, b.hi_le]⟩

private theorem Band.hi_mem (b : Band) : b.hi ∈ I :=
  ⟨by linarith [b.lo_ge, b.length], by linarith [b.hi_le]⟩

private theorem Band.meas (b : Band) : Measurable b.fn :=
  measurable_const.indicator measurableSet_Icc

private theorem Band.nonneg (b : Band) (s : ℝ) : 0 ≤ b.fn s := by
  by_cases h : s ∈ b.set <;> simp [Band.fn, h]

private theorem Band.le_one (b : Band) (s : ℝ) : b.fn s ≤ 1 := by
  by_cases h : s ∈ b.set <;> simp [Band.fn, h]

private theorem Band.integrable (b : Band) : Integrable b.fn edgeMeasure :=
  (integrable_const 1).indicator measurableSet_Icc

private theorem Band.integral (b : Band) : (∫ s, b.fn s ∂edgeMeasure) = 1 / 5 := by
  rw [Band.fn, Band.set, slice_range measurableSet_Icc b.lo_mem b.hi_mem (by linarith [b.length]) (ae_of_all _ fun _ => Iff.rfl)]
  simp [b.length]

private theorem Band.zero_low (b : Band) {s : ℝ} (hs : s ≤ 1 / 5) : b.fn s = 0 :=
  indicator_of_notMem (fun h : s ∈ b.set => by
    have h₀ : b.lo ≤ s := h.1
    linarith [b.lo_ge]) _

private theorem Band.zero_high (b : Band) {s : ℝ} (hs : 4 / 5 ≤ s) : b.fn s = 0 :=
  indicator_of_notMem (fun h : s ∈ b.set => by
    have h₀ : s ≤ b.hi := h.2
    linarith [b.hi_le]) _

private theorem interval_nonneg_of {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable F volume a b) (h : ∀ s ∈ Icc a b, 0 ≤ F s) :
    0 ≤ ∫ s in a..b, F s := by
  simpa only [intervalIntegral.integral_zero] using
    intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := (0 : ℝ))) hi h

private theorem interval_nonpos_of {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable F volume a b) (h : ∀ s ∈ Icc a b, F s ≤ 0) :
    (∫ s in a..b, F s) ≤ 0 := by
  simpa only [intervalIntegral.integral_zero] using
    intervalIntegral.integral_mono_on hab hi (intervalIntegrable_const (c := (0 : ℝ))) h

private theorem Band.small_int (b : Band) {a c : ℝ} (ha : a ∈ I) (hc : c ∈ I)
    (hac : a ≤ c) : 0 ≤ (∫ s in a..c, b.fn s) ∧ (∫ s in a..c, b.fn s) ≤ 1 / 5 := by
  have hi {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
      IntervalIntegrable b.fn volume x y := intOn b.integrable hx hy
  have hn {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) :
      0 ≤ ∫ s in x..y, b.fn s := interval_nonneg_of hxy (hi hx hy) (fun s _ => b.nonneg s)
  have h₁ := integral_add_adjacent_intervals (hi memI0 ha) (hi ha hc)
  have h₂ := integral_add_adjacent_intervals (hi memI0 hc) (hi hc memI1)
  have h₃ := b.integral
  rw [edge_integral] at h₃
  exact ⟨hn ha hc hac, by linarith only [h₁, h₂, h₃, hn memI0 ha ha.1, hn hc memI1 hc.2]⟩

private theorem corrected_tails {p : ℝ} (hp : p ∈ priceBand) {e : ℝ → ℝ}
    (he : Integrable e edgeMeasure) (hclose : ∀ s ∈ I, |e s - referenceEdge p s| ≤ 1 / 500)
    {d : ℝ} (hd : (∫ s, e s ∂edgeMeasure) = d) (hsmall : |d| ≤ 1 / 500) (b : Band) :
    let E := fun s => e s - 5 * d * b.fn s
    (∫ s, E s ∂edgeMeasure) = 0 ∧ ∀ s ∈ I, 0 ≤ ∫ t in s..1, E t := by
  dsimp only
  let E := fun s => e s - 5 * d * b.fn s
  let R := referenceEdge p
  have hR := edgeInt_of_cont (reference_cont (price_mem hp))
  have hB : Integrable (fun s => 5 * d * b.fn s) edgeMeasure := b.integrable.const_mul _
  have hE : Integrable E edgeMeasure := he.sub hB
  have hzero : (∫ s, E s ∂edgeMeasure) = 0 := by
    simp only [E]
    rw [bochner_sub he hB, MeasureTheory.integral_const_mul, b.integral, hd]
    ring
  have herr {a c : ℝ} (ha : a ∈ I) (hc : c ∈ I) (hac : a ≤ c) :
      |(∫ t in a..c, E t) - ∫ t in a..c, R t| ≤ 1 / 250 := by
    have h₁ := integral_diff_bound hac (intOn he ha hc) (intOn hR ha hc)
      (fun s hs => hclose s ⟨ha.1.trans hs.1, hs.2.trans hc.2⟩)
    have h₂ := b.small_int ha hc hac
    have h₃ : |5 * d * (∫ t in a..c, b.fn t)| ≤ 1 / 500 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), abs_of_nonneg h₂.1]
      have hmul := mul_le_mul hsmall h₂.2 h₂.1 (by norm_num : (0 : ℝ) ≤ 1 / 500)
      linarith
    have h₄ : (∫ t in a..c, E t) - (∫ t in a..c, R t) =
        ((∫ t in a..c, e t) - (∫ t in a..c, R t)) - 5 * d * (∫ t in a..c, b.fn t) := by
      simp only [E]
      rw [intervalIntegral.integral_sub (intOn he ha hc) (intOn hB ha hc),
        intervalIntegral.integral_const_mul]
      ring
    rw [h₄]
    linarith [abs_sub ((∫ t in a..c, e t) - ∫ t in a..c, R t) (5 * d * ∫ t in a..c, b.fn t),
      ha.1, hc.2]
  refine ⟨hzero, ?_⟩
  intro s hs
  have htotal := integral_add_adjacent_intervals (intOn hE memI0 hs) (intOn hE hs memI1)
  rw [← edge_integral, hzero] at htotal
  by_cases hlow : s ≤ 1 / 5
  · have h := interval_nonpos_of hs.1 (intOn hE memI0 hs) (fun t ht => by
      have ht' : t ∈ I := ⟨ht.1, ht.2.trans hs.2⟩
      have h1 := (abs_le.mp (hclose t ht')).2
      have h2 := reference_low hp ht' (by linarith [ht.2, hp.1])
      simp only [E, b.zero_low (ht.2.trans hlow), mul_zero, sub_zero]
      linarith)
    linarith
  by_cases hhigh : 4 / 5 ≤ s
  · apply interval_nonneg_of hs.2 (intOn hE hs memI1)
    intro t ht
    have ht' : t ∈ I := ⟨hs.1.trans ht.1, ht.2⟩
    have h1 := (abs_le.mp (hclose t ht')).1
    have h2 := reference_high hp ht' (hhigh.trans ht.1)
    simp only [E, b.zero_high (hhigh.trans ht.1), mul_zero, sub_zero]
    linarith
  have hL : (1 / 5 : ℝ) ∈ I := by norm_num
  have hH : (4 / 5 : ℝ) ∈ I := by norm_num
  rcases reference_sign hp hs with hbefore | hafter
  · have h₁ : (∫ t in (0 : ℝ)..1 / 5, R t) ≤ -1 / 125 := by
      calc
        _ ≤ ∫ _ in (0 : ℝ)..1 / 5, (-1 / 25 : ℝ) :=
          intervalIntegral.integral_mono_on hL.1 (intOn hR memI0 hL)
            intervalIntegrable_const (fun t ht =>
              reference_low hp ⟨ht.1, ht.2.trans hL.2⟩ (by linarith [ht.2, hp.1]))
        _ = _ := by norm_num [intervalIntegral.integral_const, smul_eq_mul]
    have h₂ := interval_nonpos_of (le_of_not_ge hlow) (intOn hR hL hs)
      (fun t ht => hbefore t ⟨hL.1.trans ht.1, ht.2⟩)
    have h₃ := integral_add_adjacent_intervals (intOn hR memI0 hL) (intOn hR hL hs)
    have h₄ := (abs_le.mp (herr memI0 hs hs.1)).2
    linarith only [h₁, h₂, h₃, h₄, htotal]
  · have h₁ : 1 / 90 ≤ (∫ t in (4 / 5 : ℝ)..1, R t) := by
      calc
        _ = ∫ _ in (4 / 5 : ℝ)..1, (1 / 18 : ℝ) := by norm_num [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ _ := intervalIntegral.integral_mono_on hH.2 intervalIntegrable_const
          (intOn hR hH memI1) (fun t ht => reference_high hp ⟨hH.1.trans ht.1, ht.2⟩ ht.1)
    have h₂ := interval_nonneg_of (le_of_not_ge hhigh) (intOn hR hs hH)
      (fun t ht => hafter t ⟨ht.1, ht.2.trans hH.2⟩)
    have h₃ := integral_add_adjacent_intervals (intOn hR hs hH) (intOn hR hH memI1)
    have h₄ := (abs_le.mp (herr hs memI1 hs.2)).1
    linarith only [h₁, h₂, h₃, h₄]


private def transferWeight (d : ℝ) (b c : Band) (z : ℝ × ℝ) : ℝ :=
  25 * d * (b.fn z.1 * c.fn z.2)

private theorem transfer_int (d : ℝ) (b c : Band) :
    Integrable (transferWeight d b c) squareMeasure :=
  (b.integrable.mul_prod c.integrable).const_mul _

private theorem transfer_right (d : ℝ) (b c : Band) (s : ℝ) :
    rightMarginal (transferWeight d b c) s = 5 * d * c.fn s := by
  simp only [rightMarginal, transferWeight, Prod.fst, Prod.snd,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const, b.integral]
  ring

private theorem transfer_top (d : ℝ) (b c : Band) (s : ℝ) :
    topMarginal (transferWeight d b c) s = 5 * d * b.fn s := by
  simp only [topMarginal, transferWeight, Prod.fst, Prod.snd,
    MeasureTheory.integral_const_mul, c.integral]
  ring

private theorem transfer_right_slice_int (d : ℝ) (b c : Band) (s : ℝ) :
    Integrable (fun x => transferWeight d b c (x, s)) edgeMeasure :=
  (b.integrable.mul_const (c.fn s)).const_mul _

private theorem transfer_top_slice_int (d : ℝ) (b c : Band) (s : ℝ) :
    Integrable (fun x => transferWeight d b c (s, x)) edgeMeasure :=
  (c.integrable.const_mul (b.fn s)).const_mul _

private theorem box_weight (g : Density) (h : densityDist g center < 1 / 2000)
    {z : ℝ × ℝ} (h₁ : z.1 ≤ 3 / 4) (h₂ : z.2 ≤ 9 / 20)
    (hz : z ∈ square) : 1 / 20 ≤ weight g z := by
  have hd : denom z ≤ 6 := by unfold denom; linarith
  have hpow := pow_le_pow_left₀ (denom_pos hz).le hd 4
  have hlow : (5 / 48 : ℝ) ≤ centerWeight z := by
    unfold centerWeight
    apply (le_div_iff₀ (pow_pos (denom_pos hz) _)).mpr
    norm_num at hpow
    linarith
  linarith [(abs_le.mp (close_fields g h hz).2).1]

private theorem box_weight_swap (g : Density) (h : densityDist g center < 1 / 2000)
    {z : ℝ × ℝ} (h₁ : z.1 ≤ 9 / 20) (h₂ : z.2 ≤ 3 / 4)
    (hz : z ∈ square) : 1 / 20 ≤ weight g z := by
  have hd : denom z ≤ 6 := by unfold denom; linarith
  have hpow := pow_le_pow_left₀ (denom_pos hz).le hd 4
  have hlow : (5 / 48 : ℝ) ≤ centerWeight z := by
    unfold centerWeight
    apply (le_div_iff₀ (pow_pos (denom_pos hz) _)).mpr
    norm_num at hpow
    linarith
  linarith [(abs_le.mp (close_fields g h hz).2).1]

private theorem box_top {p : ℝ} (hp : p ∈ priceBand) {z : ℝ × ℝ}
    (hx : z.1 ∈ lowBand.set) (hy : z.2 ∈ highBand.set) : z ∈ topRegion p := by
  change (1 / 4 : ℝ) ≤ z.1 ∧ z.1 ≤ 9 / 20 at hx
  change (11 / 20 : ℝ) ≤ z.2 ∧ z.2 ≤ 3 / 4 at hy
  change p ≤ z.1 + z.2 ∧ z.1 < z.2
  constructor <;> linarith [hp.2, hx.1, hx.2, hy.1]

private theorem box_right {p : ℝ} (hp : p ∈ priceBand) {z : ℝ × ℝ}
    (hx : z.1 ∈ highBand.set) (hy : z.2 ∈ lowBand.set) : z ∈ rightRegion p := by
  change (11 / 20 : ℝ) ≤ z.1 ∧ z.1 ≤ 3 / 4 at hx
  change (1 / 4 : ℝ) ≤ z.2 ∧ z.2 ≤ 9 / 20 at hy
  change p ≤ z.1 + z.2 ∧ z.2 ≤ z.1
  constructor <;> linarith [hp.2, hx.1, hy.1, hy.2]

private theorem transfer_split (g : Density) (hg : densityDist g center < 1 / 2000)
    {p d : ℝ} (hp : p ∈ priceBand) (hd : |d| ≤ 1 / 500) {z : ℝ × ℝ} (hz : z ∈ square) :
    let b := if 0 ≤ d then lowBand else highBand
    let c := if 0 ≤ d then highBand else lowBand
    let R := (rightRegion p).indicator (weight g) z
    let T := (topRegion p).indicator (weight g) z
    let Q := transferWeight d b c z
    0 ≤ R + Q ∧ 0 ≤ T - Q := by
  have hR : 0 ≤ (rightRegion p).indicator (weight g) z := by
    by_cases h : z ∈ rightRegion p
    · rw [indicator_of_mem h]
      exact weight_positive g hg hz
    · rw [indicator_of_notMem h]
  have hT : 0 ≤ (topRegion p).indicator (weight g) z := by
    by_cases h : z ∈ topRegion p
    · rw [indicator_of_mem h]
      exact weight_positive g hg hz
    · rw [indicator_of_notMem h]
  have dBound := abs_le.mp hd
  by_cases hs : 0 ≤ d
  · simp only [if_pos hs]
    by_cases hx : z.1 ∈ lowBand.set <;> by_cases hy : z.2 ∈ highBand.set
    · have hbox := box_top hp hx hy
      have hwt := box_weight_swap g hg (show z.1 ≤ 9 / 20 from hx.2)
        (show z.2 ≤ 3 / 4 from hy.2) hz
      rw [transferWeight, Band.fn, Band.fn, indicator_of_mem hx, indicator_of_mem hy,
        indicator_of_mem hbox]
      constructor <;> norm_num <;> linarith [dBound.2]
    · simpa [transferWeight, Band.fn, hx, hy] using And.intro hR hT
    · simpa [transferWeight, Band.fn, hx, hy] using And.intro hR hT
    · simpa [transferWeight, Band.fn, hx, hy] using And.intro hR hT
  · simp only [if_neg hs]
    by_cases hx : z.1 ∈ highBand.set <;> by_cases hy : z.2 ∈ lowBand.set
    · have hbox := box_right hp hx hy
      have hwt := box_weight g hg (show z.1 ≤ 3 / 4 from hx.2)
        (show z.2 ≤ 9 / 20 from hy.2) hz
      rw [transferWeight, Band.fn, Band.fn, indicator_of_mem hx, indicator_of_mem hy,
        indicator_of_mem hbox]
      constructor <;> norm_num <;> linarith [dBound.1]
    · simpa [transferWeight, Band.fn, hx, hy] using And.intro hR hT
    · simpa [transferWeight, Band.fn, hx, hy] using And.intro hR hT
    · simpa [transferWeight, Band.fn, hx, hy] using And.intro hR hT

private theorem bundle_at_cutoff (g : Density) (hg : densityDist g center < 1 / 2000)
    {p : ℝ} (hp : p ∈ priceBand) (hmass : excludedMass (weight g) p = 1) :
    Maximizes g (bundle p (price_mem hp).1) := by
  let e₁ := surplusRight g p
  let e₂ := surplusTop g p
  let d := ∫ s, e₁ s ∂edgeMeasure
  have he₁ := surplusRight_int g p
  have he₂ := surplusTop_int g p
  have hclose₁ (s : ℝ) (hs : s ∈ I) : |e₁ s - referenceEdge p s| ≤ 1 / 500 :=
    (surplus_close g hg (price_mem hp) hs).1
  have hclose₂ (s : ℝ) (hs : s ∈ I) : |e₂ s - referenceEdge p s| ≤ 1 / 500 :=
    (surplus_close g hg (price_mem hp) hs).2
  have hm := surplus_sum g p
  rw [hmass, sub_self] at hm
  change d + (∫ s, e₂ s ∂edgeMeasure) = 0 at hm
  have h₂ : (∫ s, e₂ s ∂edgeMeasure) = -d := by linarith
  have hd : |d| ≤ 1 / 500 := by
    have h := integral_diff_bound zero_le_one (intOn he₁ memI0 memI1)
      (intOn he₂ memI0 memI1) (C := 1 / 250) (fun s hs => by
        have htri := abs_sub (e₁ s - referenceEdge p s) (e₂ s - referenceEdge p s)
        have hq : (e₁ s - referenceEdge p s) - (e₂ s - referenceEdge p s) = e₁ s - e₂ s := by ring
        rw [hq] at htri
        linarith [hclose₁ s hs, hclose₂ s hs])
    rw [← edge_integral, ← edge_integral] at h
    change |d - (∫ s, e₂ s ∂edgeMeasure)| ≤ _ at h
    rw [h₂] at h
    have ha := abs_le.mp h
    exact abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  let b := if 0 ≤ d then lowBand else highBand
  let c := if 0 ≤ d then highBand else lowBand
  let Q := transferWeight d b c
  let R := (rightRegion p).indicator (weight g)
  let T := (topRegion p).indicator (weight g)
  let w₁ := fun z => R z + Q z
  let w₂ := fun z => T z - Q z
  have hQ : Integrable Q squareMeasure := transfer_int d b c
  have hR : Integrable R squareMeasure :=
    (squareInt_of_cont (weight_cont g)).indicator (rightRegion_meas p)
  have hT : Integrable T squareMeasure :=
    (squareInt_of_cont (weight_cont g)).indicator (topRegion_meas p)
  have hw₁ : Integrable w₁ squareMeasure := hR.add hQ
  have hw₂ : Integrable w₂ squareMeasure := hT.sub hQ
  have hsplit (z : ℝ × ℝ) (hz : z ∈ square) :
      0 ≤ w₁ z ∧ 0 ≤ w₂ z ∧ w₁ z + w₂ z = (sumRegion p).indicator (weight g) z := by
    obtain ⟨ha, hb⟩ := transfer_split g hg hp hd hz
    refine ⟨ha, hb, ?_⟩
    simp only [w₁, w₂]
    rw [show R z + Q z + (T z - Q z) = R z + T z by ring]
    exact diagonal_split (weight g) p z
  let E₁ := fun s => e₁ s - 5 * d * c.fn s
  let E₂ := fun s => e₂ s - 5 * (-d) * b.fn s
  obtain ⟨hz₁, ht₁⟩ := corrected_tails hp he₁ hclose₁ (rfl : (∫ s, e₁ s ∂edgeMeasure) = d) hd c
  obtain ⟨hz₂, ht₂⟩ := corrected_tails hp he₂ hclose₂ h₂ (by rwa [abs_neg]) b
  have hm₁ (s : ℝ) (hs : s ∈ I) : right g.val s - rightMarginal w₁ s = E₁ s := by
    have hG : Integrable (fun x => weight g (x, s)) edgeMeasure :=
      edgeInt_of_cont ((weight_cont g).comp (by fun_prop) (rectMap s hs))
    let J : Set ℝ := (fun x : ℝ => (x, s)) ⁻¹' rightRegion p
    have hJ : MeasurableSet J := (rightRegion_meas p).preimage (by fun_prop)
    have hRI : Integrable (fun x => R (x, s)) edgeMeasure := hG.indicator hJ
    have hh : rightMarginal w₁ s = rightMarginal R s + rightMarginal Q s :=
      bochner_add hRI (transfer_right_slice_int d b c s)
    rw [hh]
    change right g.val s - (rightMarginal R s + rightMarginal (transferWeight d b c) s) = _
    rw [transfer_right]
    simp only [E₁, e₁, surplusRight, R]
    ring
  have hm₂ (s : ℝ) (hs : s ∈ I) : top g.val s - topMarginal w₂ s = E₂ s := by
    have hG : Integrable (fun x => weight g (s, x)) edgeMeasure :=
      edgeInt_of_cont ((weight_cont g).comp (by fun_prop) (fun _ hx => ⟨hs, hx⟩))
    let J : Set ℝ := (fun x : ℝ => (s, x)) ⁻¹' topRegion p
    have hJ : MeasurableSet J := (topRegion_meas p).preimage (by fun_prop)
    have hTI : Integrable (fun x => T (s, x)) edgeMeasure := hG.indicator hJ
    have hh : topMarginal w₂ s = topMarginal T s - topMarginal Q s :=
      bochner_sub hTI (transfer_top_slice_int d b c s)
    rw [hh]
    change top g.val s - (topMarginal T s - topMarginal (transferWeight d b c) s) = _
    rw [transfer_top]
    simp only [E₂, e₂, surplusTop, T]
    ring
  have hi₁ : (∫ s, right g.val s - rightMarginal w₁ s ∂edgeMeasure) = 0 :=
    (MeasureTheory.integral_congr_ae (ae_edge.mono fun s hs => hm₁ s hs)).trans hz₁
  have hi₂ : (∫ s, top g.val s - topMarginal w₂ s ∂edgeMeasure) = 0 :=
    (MeasureTheory.integral_congr_ae (ae_edge.mono fun s hs => hm₂ s hs)).trans hz₂
  apply bundling_certificate g (price_mem hp).1 (price_mem hp).2
    (fun _ hz => weight_positive g hg hz) hw₁ hw₂ hsplit hi₁ hi₂
  · intro s hs
    have hh : (∫ t in s..1, right g.val t - rightMarginal w₁ t) = ∫ t in s..1, E₁ t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs.2]
      exact fun t ht => hm₁ t ⟨hs.1.trans ht.1, ht.2⟩
    rw [hh]
    exact ht₁ s hs
  · intro s hs
    have hh : (∫ t in s..1, top g.val t - topMarginal w₂ t) = ∫ t in s..1, E₂ t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs.2]
      exact fun t ht => hm₂ t ⟨hs.1.trans ht.1, ht.2⟩
    rw [hh]
    exact ht₂ s hs

/-- The stated ball contains an optimal two-entry bundle at every density. -/
theorem resolution :
    (∀ z ∈ square, center.val z = 45 / (1 + 4 * z.1 + 4 * z.2) ^ 3) ∧
    ∀ g : Density, densityDist g center < 1 / 2000 →
      ∃ (p : ℝ) (hp : 0 ≤ p), 9 / 20 ≤ p ∧ p ≤ 23 / 50 ∧
        Maximizes g (bundle p hp) ∧ menuSize (bundle p hp) = 2 := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro g hg
  obtain ⟨p, hp, hm⟩ := cutoff_exists g hg
  have hpos := (price_mem hp).1
  have hlt : p < 1 := by linarith [hp.2]
  exact ⟨p, hpos, hp.1, hp.2, bundle_at_cutoff g hg hp hm, bundle_size hpos hlt⟩

theorem negative_answer :
    ¬ (∀ k : ℕ, 0 < k → ∀ f : Density, ∀ ε : ℝ, 0 < ε →
      ∃ g : Density, densityDist g f < ε ∧
        ∀ M : Mechanism, Maximizes g M → (k : ℕ∞) < menuSize M) := by
  intro h
  obtain ⟨g, hg, hall⟩ := h 2 (by norm_num) center (1 / 2000) (by norm_num)
  obtain ⟨p, hp, _, _, hm, hs⟩ := resolution.2 g hg
  have hbad := hall (bundle p hp) hm
  rw [hs] at hbad
  norm_num at hbad

end

end FE278

#print axioms FE278.resolution
