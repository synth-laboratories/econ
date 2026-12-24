import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
FE-277: Global convergence of best-response dynamics to a unique coordination cycle

For fixed `s > 0`, `r > 0`, and `k ∈ (0, 1)`, every locally absolutely continuous trajectory
`(x, y) : [0, ∞) → ℝ × ℝ` starting in `[0, 1] × ℝ \ {(k, k)}` and satisfying almost everywhere
`y' = (r / s) * (x - k)` and the best-response differential inclusion
`x' = 1 - x` (`x > y`), `x' ∈ [-x, 1 - x]` (`x = y`), `x' = -x` (`x < y`)
has ω-limit set equal to the unique cycle `Γ` of the system.
-/

noncomputable section

namespace FE277

open Filter MeasureTheory Set Topology

/-! ### 1. Problem Definitions -/

/-- Best-response differential inclusion for `x'` given state `(x, y)`. -/
def BestResponseIncl (x y v : ℝ) : Prop :=
  if y < x then v = 1 - x
  else if x < y then v = -x
  else -x ≤ v ∧ v ≤ 1 - x

/-- A trajectory `sol : ℝ → ℝ × ℝ` is admissible for parameters `(s, r, k)` if it starts in
`[0, 1] × ℝ`, is locally absolutely continuous on `[0, ∞)` (represented as the indefinite integral
of locally integrable derivatives on every bounded `[0, T]`), and satisfies the threshold law and
best-response differential inclusion Lebesgue-almost everywhere on `[0, ∞)`. -/
def Admissible (s r k : ℝ) (sol : ℝ → ℝ × ℝ) : Prop :=
  (sol 0).1 ∈ Icc (0 : ℝ) 1 ∧
  ∃ x' y' : ℝ → ℝ,
    (∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable x' volume 0 T ∧
      IntervalIntegrable y' volume 0 T ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (sol t).1 = (sol 0).1 + ∫ u in (0 : ℝ)..t, x' u ∧
        (sol t).2 = (sol 0).2 + ∫ u in (0 : ℝ)..t, y' u) ∧
    (∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      y' t = (r / s) * ((sol t).1 - k) ∧ BestResponseIncl (sol t).1 (sol t).2 (x' t))

/-- A cycle is the image on `[0, ∞)` of a nonconstant periodic admissible solution. -/
def IsCycle (s r k : ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ sol : ℝ → ℝ × ℝ,
    Admissible s r k sol ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t → sol (t + T) = sol t) ∧
    (∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∃ t₂ : ℝ, 0 ≤ t₂ ∧ sol t₁ ≠ sol t₂) ∧
    Γ = sol '' Ici (0 : ℝ)

/-- The ω-limit set of a trajectory `sol : ℝ → ℝ × ℝ`. -/
def omegaLimit (sol : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun j => sol (t j)) atTop (nhds p)}

/-! ### 2. Parameters and Basic Inequalities -/

private structure Params where
  s : ℝ
  r : ℝ
  k : ℝ
  hs : 0 < s
  hr : 0 < r
  hk0 : 0 < k
  hk1 : k < 1

namespace Params

private def α (p : Params) : ℝ := p.r / p.s
private def xm (p : Params) : ℝ := p.α * p.k / (1 + p.α)
private def xp (p : Params) : ℝ := (1 + p.α * p.k) / (1 + p.α)

private lemma α_pos (p : Params) : 0 < p.α := div_pos p.hr p.hs
private lemma one_add_α_pos (p : Params) : 0 < 1 + p.α := by linarith [p.α_pos]
private lemma one_sub_k_pos (p : Params) : 0 < 1 - p.k := by linarith [p.hk1]

private lemma mul_xm (p : Params) : (1 + p.α) * p.xm = p.α * p.k := by
  unfold xm
  have h : 1 + p.α ≠ 0 := p.one_add_α_pos.ne'
  field_simp [h]

private lemma mul_xp (p : Params) : (1 + p.α) * p.xp = 1 + p.α * p.k := by
  unfold xp
  have h : 1 + p.α ≠ 0 := p.one_add_α_pos.ne'
  field_simp [h]

private lemma xm_pos (p : Params) : 0 < p.xm :=
  div_pos (mul_pos p.α_pos p.hk0) p.one_add_α_pos

private lemma xm_lt_k (p : Params) : p.xm < p.k := by
  have h1 : (1 + p.α) * p.xm < (1 + p.α) * p.k := by
    rw [p.mul_xm]; linarith [p.hk0]
  exact lt_of_mul_lt_mul_left h1 p.one_add_α_pos.le

private lemma k_lt_xp (p : Params) : p.k < p.xp := by
  have h1 : (1 + p.α) * p.k < (1 + p.α) * p.xp := by
    rw [p.mul_xp]; linarith [p.hk1]
  exact lt_of_mul_lt_mul_left h1 p.one_add_α_pos.le

private lemma xp_lt_one (p : Params) : p.xp < 1 := by
  have h1 : (1 + p.α) * p.xp < (1 + p.α) * 1 := by
    rw [p.mul_xp]; nlinarith [p.α_pos, p.hk1]
  exact lt_of_mul_lt_mul_left h1 p.one_add_α_pos.le

private lemma xm_lt_xp (p : Params) : p.xm < p.xp := p.xm_lt_k.trans p.k_lt_xp
private lemma xm_lt_one (p : Params) : p.xm < 1 := p.xm_lt_xp.trans p.xp_lt_one
private lemma xp_pos (p : Params) : 0 < p.xp := p.xm_pos.trans p.xm_lt_xp

end Params

/-! ### 3. Locally Absolutely Continuous Functions and Integrating Factors -/

private structure IsACOnIci (f f' : ℝ → ℝ) : Prop where
  integrable : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable f' volume 0 T
  eq_integral : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc (0 : ℝ) T, f t = f 0 + ∫ u in (0 : ℝ)..t, f' u

private theorem ac_ibp {a b : ℝ} (hab : a ≤ b) {f f' g g' : ℝ → ℝ}
    (hf' : IntegrableOn f' (Ioc a b) volume)
    (hg' : IntegrableOn g' (Ioc a b) volume)
    (hf : ∀ t ∈ Icc a b, f t = f a + ∫ u in a..t, f' u)
    (hg : ∀ t ∈ Icc a b, g t = g a + ∫ u in a..t, g' u) :
    ∫ s in a..b, (g' s * f s + g s * f' s) = g b * f b - g a * f a := by
  have hfc : ContinuousOn f (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
      (μ := volume) (f := f')
      (by rwa [Set.uIcc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioc])
    rw [Set.uIcc_of_le hab] at hprim
    exact (continuousOn_const.add hprim).congr (fun t ht => hf t ht)
  have hgc : ContinuousOn g (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
      (μ := volume) (f := g')
      (by rwa [Set.uIcc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioc])
    rw [Set.uIcc_of_le hab] at hprim
    exact (continuousOn_const.add hprim).congr (fun t ht => hg t ht)
  have hf'_ii : IntervalIntegrable f' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hf'
  have hg'_ii : IntervalIntegrable g' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hg'
  have h1 : IntervalIntegrable (fun s => g' s * f s) volume a b :=
    hg'_ii.mul_continuousOn (by rwa [Set.uIcc_of_le hab])
  have h2 : IntervalIntegrable (fun s => g s * f' s) volume a b :=
    hf'_ii.continuousOn_mul (by rwa [Set.uIcc_of_le hab])
  let μ := volume.restrict (Ioc a b)
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hprod : Integrable (fun p : ℝ × ℝ => g' p.1 * f' p.2) (μ.prod μ) :=
    hg'.integrable.mul_prod hf'.integrable
  have hind : Integrable
      (Function.uncurry fun s u : ℝ => S.indicator (fun p : ℝ × ℝ => g' p.1 * f' p.2) (s, u))
      (μ.prod μ) :=
    hprod.indicator hS
  have hswap := integral_integral_swap hind
  have hlhs : (∫ s, ∫ u, S.indicator (fun p : ℝ × ℝ => g' p.1 * f' p.2) (s, u) ∂μ ∂μ) =
      ∫ s in a..b, g' s * (f s - f a) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    have hsub : ∫ u, S.indicator (fun p : ℝ × ℝ => g' p.1 * f' p.2) (s, u) ∂μ =
        ∫ u in Ioc a s, g' s * f' u := by
      have : (fun u => S.indicator (fun p : ℝ × ℝ => g' p.1 * f' p.2) (s, u)) =
          (Iic s).indicator (fun u => g' s * f' u) := by
        ext u; simp [S, Set.indicator]
      rw [this, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          Iic_inter_Ioc_of_le hs.2]
    rw [hsub, integral_const_mul, ← intervalIntegral.integral_of_le hs.1.le,
        hf s ⟨hs.1.le, hs.2⟩]
    ring
  have hrhs : (∫ u, ∫ s, S.indicator (fun p : ℝ × ℝ => g' p.1 * f' p.2) (s, u) ∂μ ∂μ) =
      ∫ u in a..b, (g b - g u) * f' u := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    have hsub : ∫ s, S.indicator (fun p : ℝ × ℝ => g' p.1 * f' p.2) (s, u) ∂μ =
        ∫ s in Ioc u b, g' s * f' u := by
      have : (fun s => S.indicator (fun p : ℝ × ℝ => g' p.1 * f' p.2) (s, u)) =
          (Ici u).indicator (fun s => g' s * f' u) := by
        ext s; simp [S, Set.indicator]
      rw [this, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      have hI : Ici u ∩ Ioc a b = Icc u b := by
        ext s; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
        constructor
        · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, hu.1.trans_le h1, h2⟩
      rw [hI, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    rw [hsub, integral_mul_const, ← intervalIntegral.integral_of_le hu.2]
    have hgu : ∫ s in u..b, g' s = g b - g u := by
      rw [hg b ⟨hab, le_rfl⟩, hg u ⟨hu.1.le, hu.2⟩]
      have h_au : IntervalIntegrable g' volume a u :=
        hg'_ii.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hu.1.le]; exact Icc_subset_Icc le_rfl hu.2)
      have h_ub : IntervalIntegrable g' volume u b :=
        hg'_ii.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hu.2]; exact Icc_subset_Icc hu.1.le le_rfl)
      have hadj := intervalIntegral.integral_add_adjacent_intervals h_au h_ub
      linarith
    rw [hgu]
  rw [hlhs, hrhs] at hswap
  have hl : ∫ s in a..b, g' s * (f s - f a) = (∫ s in a..b, g' s * f s) - (g b - g a) * f a := by
    have : (fun s => g' s * (f s - f a)) = (fun s => g' s * f s - g' s * f a) := by
      ext s; ring
    rw [this, intervalIntegral.integral_sub h1 (hg'_ii.mul_const _), intervalIntegral.integral_mul_const]
    have hgb : ∫ s in a..b, g' s = g b - g a := by rw [hg b ⟨hab, le_rfl⟩]; ring
    rw [hgb]
  have hr : ∫ u in a..b, (g b - g u) * f' u = g b * (f b - f a) - ∫ u in a..b, g u * f' u := by
    have : (fun u => (g b - g u) * f' u) = (fun u => g b * f' u - g u * f' u) := by
      ext u; ring
    rw [this, intervalIntegral.integral_sub (hf'_ii.const_mul _) h2, intervalIntegral.integral_const_mul]
    have hfb : ∫ u in a..b, f' u = f b - f a := by rw [hf b ⟨hab, le_rfl⟩]; ring
    rw [hfb]
  rw [intervalIntegral.integral_add h1 h2]
  linarith

namespace IsACOnIci

private lemma intervalIntegrable_sub {f f' : ℝ → ℝ} (hf : IsACOnIci f f')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f' volume a b := by
  have h0b := hf.integrable b (ha.trans hab)
  exact h0b.mono_set (by rw [uIcc_of_le (ha.trans hab), uIcc_of_le hab]; exact Icc_subset_Icc ha le_rfl)

private lemma integrableOn_Ioc {f f' : ℝ → ℝ} (hf : IsACOnIci f f')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntegrableOn f' (Ioc a b) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hf.intervalIntegrable_sub ha hab)

private lemma eq_add_integral {f f' : ℝ → ℝ} (hf : IsACOnIci f f')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : f b = f a + ∫ u in a..b, f' u := by
  have hb := ha.trans hab
  have hfb := hf.eq_integral b hb b ⟨hb, le_rfl⟩
  have hfa := hf.eq_integral b hb a ⟨ha, hab⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf.integrable a ha) (hf.intervalIntegrable_sub ha hab)
  linarith

private lemma continuousOn_Icc {f f' : ℝ → ℝ} (hf : IsACOnIci f f')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ContinuousOn f (Icc a b) := by
  have h0b := ha.trans hab
  have hint : IntegrableOn f' (uIcc 0 b) volume := by
    rw [uIcc_of_le h0b, integrableOn_Icc_iff_integrableOn_Ioc]
    exact hf.integrableOn_Ioc le_rfl h0b
  have hprim := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := b)
    (μ := volume) (f := f') hint
  rw [uIcc_of_le h0b] at hprim
  have hc0b : ContinuousOn f (Icc 0 b) :=
    (continuousOn_const.add hprim).congr (fun t ht => hf.eq_integral b h0b t ht)
  exact hc0b.mono (Icc_subset_Icc ha le_rfl)

private lemma continuousOn_Ici {f f' : ℝ → ℝ} (hf : IsACOnIci f f') :
    ContinuousOn f (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hc : ContinuousOn f (Icc 0 (t + 1)) := hf.continuousOn_Icc le_rfl (by linarith)
  have hnhds : Icc (0 : ℝ) (t + 1) ∈ nhdsWithin t (Ici 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (t + 1), isOpen_Iio, show t < t + 1 by linarith, ?_⟩
    intro u ⟨hu1, hu2⟩
    exact ⟨hu2, le_of_lt hu1⟩
  exact (hc t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hnhds

private lemma sub {f f' g g' : ℝ → ℝ} (hf : IsACOnIci f f') (hg : IsACOnIci g g') :
    IsACOnIci (fun t => f t - g t) (fun t => f' t - g' t) where
  integrable T hT := (hf.integrable T hT).sub (hg.integrable T hT)
  eq_integral T hT t ht := by
    rw [hf.eq_integral T hT t ht, hg.eq_integral T hT t ht]
    rw [intervalIntegral.integral_sub (hf.integrable t ht.1) (hg.integrable t ht.1)]
    ring

private lemma const_sub {f f' : ℝ → ℝ} (hf : IsACOnIci f f') (c : ℝ) :
    IsACOnIci (fun t => c - f t) (fun t => -f' t) where
  integrable T hT := (hf.integrable T hT).neg
  eq_integral T hT t ht := by
    rw [hf.eq_integral T hT t ht, intervalIntegral.integral_neg]
    ring

private lemma sub_const {f f' : ℝ → ℝ} (hf : IsACOnIci f f') (c : ℝ) :
    IsACOnIci (fun t => f t - c) f' where
  integrable := hf.integrable
  eq_integral T hT t ht := by
    rw [hf.eq_integral T hT t ht]; ring

private lemma shift {f f' : ℝ → ℝ} (hf : IsACOnIci f f') {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsACOnIci (fun t => f (t + t₀)) (fun t => f' (t + t₀)) where
  integrable T hT := by
    have h := hf.intervalIntegrable_sub ht₀ (by linarith : t₀ ≤ T + t₀)
    have h' : IntervalIntegrable f' volume (0 + t₀) (T + t₀) := by simpa [zero_add] using h
    simpa using h'.comp_add_right t₀
  eq_integral T hT t ht := by
    rw [intervalIntegral.integral_comp_add_right f' t₀, zero_add]
    exact hf.eq_add_integral ht₀ (by linarith [ht.1])

private lemma exp_factor_integral {f f' : ℝ → ℝ} (hf : IsACOnIci f f')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (c : ℝ) :
    Real.exp (c * b) * f b - Real.exp (c * a) * f a =
      ∫ u in a..b, Real.exp (c * u) * (c * f u + f' u) := by
  let g : ℝ → ℝ := fun t => Real.exp (c * t)
  let g' : ℝ → ℝ := fun t => c * Real.exp (c * t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => c * u) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (c * u)) (Real.exp (c * t) * c) t := h1.exp
    exact h2.congr_deriv (mul_comm _ _)
  have hg'_cont : Continuous g' :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hg' : IntegrableOn g' (Ioc a b) volume := hg'_cont.integrableOn_Ioc
  have hg : ∀ t ∈ Icc a b, g t = g a + ∫ u in a..t, g' u := by
    intro t _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := t)
      (fun u _ => hg_deriv u) (hg'_cont.intervalIntegrable a t)
    linarith
  have hibp : ∫ s in a..b, (g' s * f s + g s * f' s) = g b * f b - g a * f a :=
    ac_ibp hab (hf.integrableOn_Ioc ha hab) hg' (fun t ht => hf.eq_add_integral ha ht.1) hg
  rw [show Real.exp (c * b) * f b - Real.exp (c * a) * f a = g b * f b - g a * f a from rfl, ← hibp]
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  dsimp only [g, g']
  ring

private lemma exp_factor_mono {f f' : ℝ → ℝ} (hf : IsACOnIci f f')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (c : ℝ)
    (h : ∀ᵐ u ∂(volume.restrict (Ioc a b)), 0 ≤ c * f u + f' u) :
    Real.exp (c * a) * f a ≤ Real.exp (c * b) * f b := by
  have heq := hf.exp_factor_integral ha hab c
  have hnonneg : 0 ≤ ∫ u in a..b, Real.exp (c * u) * (c * f u + f' u) := by
    rw [intervalIntegral.integral_of_le hab]
    refine integral_nonneg_of_ae ?_
    filter_upwards [h] with u hu
    exact mul_nonneg (Real.exp_pos _).le hu
  linarith

private lemma exp_factor_eq {f f' : ℝ → ℝ} (hf : IsACOnIci f f')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (c : ℝ)
    (h : ∀ᵐ u ∂(volume.restrict (Ioc a b)), c * f u + f' u = 0) :
    f b = f a * Real.exp (-c * (b - a)) := by
  have heq := hf.exp_factor_integral ha hab c
  have hzero : ∫ u in a..b, Real.exp (c * u) * (c * f u + f' u) = 0 := by
    rw [intervalIntegral.integral_of_le hab]
    have h0 : (fun u => Real.exp (c * u) * (c * f u + f' u)) =ᵐ[volume.restrict (Ioc a b)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [h] with u hu
      simp [hu]
    rw [integral_congr_ae h0, integral_zero]
  have hmul : Real.exp (c * b) * f b = Real.exp (c * a) * f a := by linarith
  calc
    f b = Real.exp (-(c * b)) * (Real.exp (c * b) * f b) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    _ = Real.exp (-(c * b)) * (Real.exp (c * a) * f a) := by rw [hmul]
    _ = f a * (Real.exp (-(c * b)) * Real.exp (c * a)) := by ring
    _ = f a * Real.exp (-c * (b - a)) := by
      rw [← Real.exp_add]; congr 2; ring

private lemma sub_le_const_mul {f f' : ℝ → ℝ} (hf : IsACOnIci f f')
    {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ᵐ u ∂(volume.restrict (Ioc a b)), f' u ≤ C) :
    f b - f a ≤ C * (b - a) := by
  have heq := hf.eq_add_integral ha hab
  have hle : ∫ u in a..b, f' u ≤ ∫ _ in a..b, C := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_mono_ae_restrict (hf.integrableOn_Ioc ha hab)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

private lemma const_mul_le_sub {f f' : ℝ → ℝ} (hf : IsACOnIci f f')
    {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ᵐ u ∂(volume.restrict (Ioc a b)), C ≤ f' u) :
    C * (b - a) ≤ f b - f a := by
  have heq := hf.eq_add_integral ha hab
  have hle : ∫ _ in a..b, C ≤ ∫ u in a..b, f' u := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_mono_ae_restrict
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hf.integrableOn_Ioc ha hab) h
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

end IsACOnIci

private lemma Ioc_subset_Ici_of_nonneg {a : ℝ} (b : ℝ) (ha : 0 ≤ a) : Ioc a b ⊆ Ici (0 : ℝ) :=
  fun _ hu => ha.trans (le_of_lt hu.1)

/-! ### 4. Lemma 1 (Bounds and Forward Invariance) and Lemma 3 (Diagonal Escape) -/

private lemma bestResponseIncl_bounds {x y v : ℝ} (h : BestResponseIncl x y v) :
    -x ≤ v ∧ v ≤ 1 - x := by
  unfold BestResponseIncl at h
  split_ifs at h
  · constructor <;> linarith
  · constructor <;> linarith
  · exact h

private lemma admissible_ac {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) :
    ∃ x' y' : ℝ → ℝ,
      IsACOnIci (fun t => (sol t).1) x' ∧
      IsACOnIci (fun t => (sol t).2) y' ∧
      (∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
        y' t = p.α * ((sol t).1 - p.k) ∧ BestResponseIncl (sol t).1 (sol t).2 (x' t)) := by
  rcases hadm with ⟨_, x', y', hac, hode⟩
  refine ⟨x', y', ?_, ?_, hode⟩
  · exact ⟨fun T hT => (hac T hT).1, fun T hT t ht => ((hac T hT).2.2 t ht).1⟩
  · exact ⟨fun T hT => (hac T hT).2.1, fun T hT t ht => ((hac T hT).2.2 t ht).2⟩

/-- Lemma 1(2): Every admissible trajectory stays in `x(t) ∈ [0, 1]` for all `t ≥ 0`. -/
private lemma admissible_x_mem_Icc {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) {t : ℝ} (ht : 0 ≤ t) :
    (sol t).1 ∈ Icc (0 : ℝ) 1 := by
  have hx0 := hadm.1
  rcases admissible_ac hadm with ⟨x', _, hx_ac, _, hode⟩
  have hIoc : ∀ᵐ u ∂(volume.restrict (Ioc 0 t)), -((sol u).1) ≤ x' u ∧ x' u ≤ 1 - (sol u).1 := by
    have hsub := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ici_of_nonneg t le_rfl) hode
    filter_upwards [hsub] with u hu
    exact bestResponseIncl_bounds hu.2
  have hge0 : 0 ≤ (sol t).1 := by
    have hm := hx_ac.exp_factor_mono le_rfl ht 1 (by
      filter_upwards [hIoc] with u hu; linarith)
    simp only [mul_zero, Real.exp_zero, one_mul] at hm
    have hexp : 0 < Real.exp t := Real.exp_pos t
    nlinarith [hx0.1]
  have hle1 : (sol t).1 ≤ 1 := by
    have h1x_ac := hx_ac.const_sub 1
    have hm := h1x_ac.exp_factor_mono le_rfl ht 1 (by
      filter_upwards [hIoc] with u hu; linarith)
    simp only [mul_zero, Real.exp_zero, one_mul] at hm
    have hexp : 0 < Real.exp t := Real.exp_pos t
    nlinarith [hx0.2]
  exact ⟨hge0, hle1⟩

/-- Lemma 1(3): Universal a.e. bounds on `z' = x' - y'`. -/
private lemma z_deriv_bounds {p : Params} {x y x' y' : ℝ}
    (hy' : y' = p.α * (x - p.k)) (hx' : BestResponseIncl x y x') :
    (1 + p.α) * (p.xm - x) ≤ x' - y' ∧ x' - y' ≤ (1 + p.α) * (p.xp - x) := by
  have hb := bestResponseIncl_bounds hx'
  have hxm := p.mul_xm
  have hxp := p.mul_xp
  constructor <;> nlinarith

/-- Lemma 3: Every admissible trajectory starting outside `(k, k)` leaves the diagonal `x = y`. -/
private lemma exists_ne_diag {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) (hne : sol 0 ≠ (p.k, p.k)) :
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧ (sol t₁).1 ≠ (sol t₁).2 := by
  by_contra hall
  push Not at hall
  have hx0_eq_y0 : (sol 0).1 = (sol 0).2 := hall 0 le_rfl
  have hx0_ne_k : (sol 0).1 ≠ p.k := by
    intro h
    apply hne
    exact Prod.ext h (hx0_eq_y0.symm.trans h)
  rcases admissible_ac hadm with ⟨_, y', _, hy_ac, hode⟩
  have hxk_ac : IsACOnIci (fun t => (sol t).1 - p.k) y' := by
    refine ⟨hy_ac.integrable, fun T hT t ht => ?_⟩
    rw [hall t ht.1, hall 0 le_rfl]
    exact (hy_ac.sub_const p.k).eq_integral T hT t ht
  have hexp : ∀ t : ℝ, 0 ≤ t → (sol t).1 - p.k = ((sol 0).1 - p.k) * Real.exp (p.α * t) := by
    intro t ht
    have hzero : ∀ᵐ u ∂(volume.restrict (Ioc 0 t)), (-p.α) * ((sol u).1 - p.k) + y' u = 0 := by
      have hsub := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ici_of_nonneg t le_rfl) hode
      filter_upwards [hsub] with u hu
      linarith [hu.1]
    have h := hxk_ac.exp_factor_eq le_rfl ht (-p.α) hzero
    simpa [sub_zero, neg_neg] using h
  have hpos : 0 < |(sol 0).1 - p.k| := abs_pos.mpr (sub_ne_zero.mpr hx0_ne_k)
  let t : ℝ := max 0 ((Real.log (2 / |(sol 0).1 - p.k|) + 1) / p.α)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht_ge : (Real.log (2 / |(sol 0).1 - p.k|) + 1) / p.α ≤ t := le_max_right _ _
  have hαt : Real.log (2 / |(sol 0).1 - p.k|) < p.α * t := by
    have hmul : Real.log (2 / |(sol 0).1 - p.k|) + 1 ≤ p.α * t := by
      have := mul_le_mul_of_nonneg_left ht_ge p.α_pos.le
      rwa [mul_div_cancel₀ _ p.α_pos.ne'] at this
    linarith
  have hexp_gt : 2 / |(sol 0).1 - p.k| < Real.exp (p.α * t) := by
    have := Real.exp_lt_exp.mpr hαt
    rwa [Real.exp_log (div_pos two_pos hpos)] at this
  have habs_gt : 2 < |(sol t).1 - p.k| := by
    rw [hexp t ht0, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := mul_lt_mul_of_pos_left hexp_gt hpos
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  have hxt := admissible_x_mem_Icc hadm ht0
  have habs_le : |(sol t).1 - p.k| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hxt.1, hxt.2, p.hk0, p.hk1]
  linarith

/-! ### 5. Lemma 2: First Integrals and Monotone Half-Return Maps `F`, `G`, `P` -/

private def HPlus (p : Params) (x y : ℝ) : ℝ :=
  y + p.α * x + p.α * (1 - p.k) * Real.log (1 - x)

private def HMinus (p : Params) (x y : ℝ) : ℝ :=
  y + p.α * x - p.α * p.k * Real.log x

private def gPlus (p : Params) (x : ℝ) : ℝ :=
  (1 + p.α) * x + p.α * (1 - p.k) * Real.log (1 - x)

private def gMinus (p : Params) (x : ℝ) : ℝ :=
  (1 + p.α) * x - p.α * p.k * Real.log x

private lemma gPlus_eq_HPlus (p : Params) (x : ℝ) : gPlus p x = HPlus p x x := by
  unfold gPlus HPlus; ring

private lemma gMinus_eq_HMinus (p : Params) (x : ℝ) : gMinus p x = HMinus p x x := by
  unfold gMinus HMinus; ring

private lemma gPlus_sub_HPlus (p : Params) (x y : ℝ) : gPlus p x - HPlus p x y = x - y := by
  unfold gPlus HPlus; ring

private lemma HMinus_sub_gMinus (p : Params) (x y : ℝ) : HMinus p x y - gMinus p x = y - x := by
  unfold gMinus HMinus; ring

private lemma hasDerivAt_gPlus (p : Params) {x : ℝ} (hx : x < 1) :
    HasDerivAt (gPlus p) ((1 + p.α) * (p.xp - x) / (1 - x)) x := by
  have h1x : 1 - x ≠ 0 := by linarith
  have hlin : HasDerivAt (fun t : ℝ => (1 + p.α) * t) (1 + p.α) x := by
    simpa using (hasDerivAt_id' x).const_mul (1 + p.α)
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have h := (hasDerivAt_id' x).const_sub (1 : ℝ)
    simpa using h
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - x)) x :=
    hsub.log h1x
  have hmul : HasDerivAt (fun t : ℝ => p.α * (1 - p.k) * Real.log (1 - t))
      (p.α * (1 - p.k) * ((-1) / (1 - x))) x :=
    hlog.const_mul (p.α * (1 - p.k))
  have hsum : HasDerivAt (gPlus p) (1 + p.α + p.α * (1 - p.k) * ((-1) / (1 - x))) x :=
    hlin.add hmul
  refine hsum.congr_deriv ?_
  have hxp := p.mul_xp
  field_simp [h1x]
  nlinarith

private lemma hasDerivAt_gMinus (p : Params) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gMinus p) ((1 + p.α) * (x - p.xm) / x) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hlin : HasDerivAt (fun t : ℝ => (1 + p.α) * t) (1 + p.α) x := by
    simpa using (hasDerivAt_id' x).const_mul (1 + p.α)
  have hlog : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx0
  have hmul : HasDerivAt (fun t : ℝ => p.α * p.k * Real.log t) (p.α * p.k * x⁻¹) x :=
    hlog.const_mul (p.α * p.k)
  have hsub : HasDerivAt (gMinus p) (1 + p.α - p.α * p.k * x⁻¹) x :=
    hlin.sub hmul
  refine hsub.congr_deriv ?_
  have hxm := p.mul_xm
  field_simp [hx0]
  nlinarith

private lemma continuousOn_gPlus (p : Params) : ContinuousOn (gPlus p) (Iio 1) := by
  intro x hx
  exact (hasDerivAt_gPlus p hx).continuousAt.continuousWithinAt

private lemma continuousOn_gMinus (p : Params) : ContinuousOn (gMinus p) (Ioi 0) := by
  intro x hx
  exact (hasDerivAt_gMinus p hx).continuousAt.continuousWithinAt

private lemma gPlus_strictMonoOn (p : Params) : StrictMonoOn (gPlus p) (Icc 0 p.xp) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 p.xp) ?_ ?_
  · exact (continuousOn_gPlus p).mono (fun x hx => lt_of_le_of_lt hx.2 p.xp_lt_one)
  · intro x hx
    rw [interior_Icc] at hx
    have hx1 : x < 1 := hx.2.trans p.xp_lt_one
    rw [(hasDerivAt_gPlus p hx1).deriv]
    exact div_pos (mul_pos p.one_add_α_pos (sub_pos.mpr hx.2)) (sub_pos.mpr hx1)

private lemma gPlus_strictAntiOn (p : Params) : StrictAntiOn (gPlus p) (Ico p.xp 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico p.xp 1) ?_ ?_
  · exact (continuousOn_gPlus p).mono (fun x hx => hx.2)
  · intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_gPlus p hx.2).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.one_add_α_pos (sub_neg.mpr hx.1))
      (sub_pos.mpr hx.2)

private lemma gMinus_strictAntiOn (p : Params) : StrictAntiOn (gMinus p) (Ioc 0 p.xm) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 p.xm) ?_ ?_
  · exact (continuousOn_gMinus p).mono (fun x hx => hx.1)
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_gMinus p hx.1).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.one_add_α_pos (sub_neg.mpr hx.2)) hx.1

private lemma gMinus_strictMonoOn (p : Params) : StrictMonoOn (gMinus p) (Icc p.xm 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc p.xm 1) ?_ ?_
  · exact (continuousOn_gMinus p).mono (fun x hx => p.xm_pos.trans_le hx.1)
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := p.xm_pos.trans hx.1
    rw [(hasDerivAt_gMinus p hx0).deriv]
    exact div_pos (mul_pos p.one_add_α_pos (sub_pos.mpr hx.1)) hx0

private lemma exists_gPlus_lt (p : Params) (v : ℝ) : ∃ c ∈ Ioo p.xp 1, gPlus p c < v := by
  have hc : 0 < p.α * (1 - p.k) := mul_pos p.α_pos p.one_sub_k_pos
  have h1xp : 0 < 1 - p.xp := sub_pos.mpr p.xp_lt_one
  let M : ℝ := max (-Real.log (1 - p.xp) + 1) (((1 + p.α) - v) / (p.α * (1 - p.k)) + 1)
  have hM1 : -Real.log (1 - p.xp) < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM2 : ((1 + p.α) - v) / (p.α * (1 - p.k)) < M :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let c : ℝ := 1 - Real.exp (-M)
  have hexp_lt : Real.exp (-M) < 1 - p.xp := by
    have : -M < Real.log (1 - p.xp) := by linarith
    simpa [Real.exp_log h1xp] using Real.exp_lt_exp.mpr this
  have hc_mem : c ∈ Ioo p.xp 1 := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith [Real.exp_pos (-M)]⟩
  refine ⟨c, hc_mem, ?_⟩
  unfold gPlus
  have h1c : 1 - c = Real.exp (-M) := by dsimp [c]; ring
  rw [h1c, Real.log_exp]
  have hmul : (1 + p.α) - v < p.α * (1 - p.k) * M := by
    have := mul_lt_mul_of_pos_left hM2 hc
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  nlinarith [hc_mem.2, p.one_add_α_pos]

private lemma exists_gMinus_gt (p : Params) (v : ℝ) : ∃ c ∈ Ioo 0 p.xm, v < gMinus p c := by
  have hc : 0 < p.α * p.k := mul_pos p.α_pos p.hk0
  let M : ℝ := max (-Real.log p.xm + 1) (v / (p.α * p.k) + 1)
  have hM1 : -Real.log p.xm < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM2 : v / (p.α * p.k) < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let c : ℝ := Real.exp (-M)
  have hexp_lt : c < p.xm := by
    have : -M < Real.log p.xm := by linarith
    simpa [c, Real.exp_log p.xm_pos] using Real.exp_lt_exp.mpr this
  have hc_mem : c ∈ Ioo 0 p.xm := ⟨Real.exp_pos _, hexp_lt⟩
  refine ⟨c, hc_mem, ?_⟩
  unfold gMinus
  rw [show Real.log c = -M from Real.log_exp (-M)]
  have hmul : v < p.α * p.k * M := by
    have := mul_lt_mul_of_pos_left hM2 hc
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  nlinarith [hc_mem.1, p.one_add_α_pos]

private lemma exists_F (p : Params) {a : ℝ} (ha : a ∈ Icc 0 p.xm) :
    ∃ b ∈ Ioo p.xp 1, gPlus p b = gPlus p a := by
  have ha_lt_xp : a < p.xp := lt_of_le_of_lt ha.2 p.xm_lt_xp
  have hga_lt : gPlus p a < gPlus p p.xp :=
    gPlus_strictMonoOn p ⟨ha.1, ha_lt_xp.le⟩ ⟨p.xp_pos.le, le_rfl⟩ ha_lt_xp
  rcases exists_gPlus_lt p (gPlus p a) with ⟨c, hc_mem, hgc_lt⟩
  have hcont : ContinuousOn (gPlus p) (Icc p.xp c) :=
    (continuousOn_gPlus p).mono (fun x hx => lt_of_le_of_lt hx.2 hc_mem.2)
  have hivt := intermediate_value_Icc' hc_mem.1.le hcont
  have hmem : gPlus p a ∈ Icc (gPlus p c) (gPlus p p.xp) := ⟨hgc_lt.le, hga_lt.le⟩
  rcases hivt hmem with ⟨b, hb_Icc, hgb⟩
  have hb_gt : p.xp < b := by
    refine lt_of_le_of_ne hb_Icc.1 ?_
    intro h; rw [← h] at hgb; linarith
  exact ⟨b, ⟨hb_gt, lt_of_le_of_lt hb_Icc.2 hc_mem.2⟩, hgb⟩

private lemma exists_G (p : Params) {b : ℝ} (hb : b ∈ Icc p.xp 1) :
    ∃ a ∈ Ioo 0 p.xm, gMinus p a = gMinus p b := by
  have hxm_lt_b : p.xm < b := lt_of_lt_of_le p.xm_lt_xp hb.1
  have hgb_gt : gMinus p p.xm < gMinus p b :=
    gMinus_strictMonoOn p ⟨le_rfl, p.xm_lt_one.le⟩ ⟨hxm_lt_b.le, hb.2⟩ hxm_lt_b
  rcases exists_gMinus_gt p (gMinus p b) with ⟨c, hc_mem, hgc_gt⟩
  have hcont : ContinuousOn (gMinus p) (Icc c p.xm) :=
    (continuousOn_gMinus p).mono (fun x hx => lt_of_lt_of_le hc_mem.1 hx.1)
  have hivt := intermediate_value_Icc' hc_mem.2.le hcont
  have hmem : gMinus p b ∈ Icc (gMinus p p.xm) (gMinus p c) := ⟨hgb_gt.le, hgc_gt.le⟩
  rcases hivt hmem with ⟨a, ha_Icc, hga⟩
  have ha_lt : a < p.xm := by
    refine lt_of_le_of_ne ha_Icc.2 ?_
    intro h; rw [h] at hga; linarith
  exact ⟨a, ⟨lt_of_lt_of_le hc_mem.1 ha_Icc.1, ha_lt⟩, hga⟩

private def F (p : Params) (a : ℝ) : ℝ :=
  if h : a ∈ Icc 0 p.xm then Classical.choose (exists_F p h) else 0

private def G (p : Params) (b : ℝ) : ℝ :=
  if h : b ∈ Icc p.xp 1 then Classical.choose (exists_G p h) else 0

private def P (p : Params) (a : ℝ) : ℝ := G p (F p a)

private lemma F_mem (p : Params) {a : ℝ} (ha : a ∈ Icc 0 p.xm) : F p a ∈ Ioo p.xp 1 := by
  simp only [F, ha, ↓reduceDIte]
  exact (Classical.choose_spec (exists_F p ha)).1

private lemma gPlus_F (p : Params) {a : ℝ} (ha : a ∈ Icc 0 p.xm) : gPlus p (F p a) = gPlus p a := by
  simp only [F, ha, ↓reduceDIte]
  exact (Classical.choose_spec (exists_F p ha)).2

private lemma F_unique (p : Params) {a b : ℝ} (ha : a ∈ Icc 0 p.xm) (hb : b ∈ Ico p.xp 1)
    (heq : gPlus p b = gPlus p a) : b = F p a := by
  have hFb := F_mem p ha
  exact (gPlus_strictAntiOn p).injOn hb ⟨hFb.1.le, hFb.2⟩ (heq.trans (gPlus_F p ha).symm)

private lemma G_mem (p : Params) {b : ℝ} (hb : b ∈ Icc p.xp 1) : G p b ∈ Ioo 0 p.xm := by
  simp only [G, hb, ↓reduceDIte]
  exact (Classical.choose_spec (exists_G p hb)).1

private lemma gMinus_G (p : Params) {b : ℝ} (hb : b ∈ Icc p.xp 1) : gMinus p (G p b) = gMinus p b := by
  simp only [G, hb, ↓reduceDIte]
  exact (Classical.choose_spec (exists_G p hb)).2

private lemma G_unique (p : Params) {b a : ℝ} (hb : b ∈ Icc p.xp 1) (ha : a ∈ Ioc 0 p.xm)
    (heq : gMinus p a = gMinus p b) : a = G p b := by
  have hGa := G_mem p hb
  exact (gMinus_strictAntiOn p).injOn ha ⟨hGa.1, hGa.2.le⟩ (heq.trans (gMinus_G p hb).symm)

private lemma F_strictAntiOn (p : Params) : StrictAntiOn (F p) (Icc 0 p.xm) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have h1 := F_mem p ha₁
  have h2 := F_mem p ha₂
  have hg : gPlus p (F p a₁) < gPlus p (F p a₂) := by
    rw [gPlus_F p ha₁, gPlus_F p ha₂]
    exact gPlus_strictMonoOn p ⟨ha₁.1, ha₁.2.trans p.xm_lt_xp.le⟩
      ⟨ha₂.1, ha₂.2.trans p.xm_lt_xp.le⟩ hlt
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hgt
  · rw [heq] at hg; exact lt_irrefl _ hg
  · have := gPlus_strictAntiOn p ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩ hgt
    linarith

private lemma G_strictAntiOn (p : Params) : StrictAntiOn (G p) (Icc p.xp 1) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  have h1 := G_mem p hb₁
  have h2 := G_mem p hb₂
  have hg : gMinus p (G p b₁) < gMinus p (G p b₂) := by
    rw [gMinus_G p hb₁, gMinus_G p hb₂]
    exact gMinus_strictMonoOn p ⟨p.xm_lt_xp.le.trans hb₁.1, hb₁.2⟩
      ⟨p.xm_lt_xp.le.trans hb₂.1, hb₂.2⟩ hlt
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hgt
  · rw [heq] at hg; exact lt_irrefl _ hg
  · have := gMinus_strictAntiOn p ⟨h1.1, h1.2.le⟩ ⟨h2.1, h2.2.le⟩ hgt
    linarith

private lemma F_continuousOn (p : Params) : ContinuousOn (F p) (Icc 0 p.xm) := by
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  set b := F p a
  have hb : b ∈ Ioo p.xp 1 := F_mem p ha
  let b₁ : ℝ := max p.xp (b - ε / 2)
  let b₂ : ℝ := min ((b + 1) / 2) (b + ε / 2)
  have hb₁_lt : b₁ < b := max_lt hb.1 (by linarith)
  have hb_lt₂ : b < b₂ := lt_min (by linarith [hb.2]) (by linarith)
  have hb₁_mem : b₁ ∈ Ico p.xp 1 := ⟨le_max_left _ _, hb₁_lt.trans hb.2⟩
  have hb₂_mem : b₂ ∈ Ico p.xp 1 := ⟨hb.1.le.trans hb_lt₂.le, lt_of_le_of_lt (min_le_left _ _) (by linarith [hb.2])⟩
  have hgb_gt : gPlus p b₂ < gPlus p a := by
    rw [← gPlus_F p ha]
    exact gPlus_strictAntiOn p ⟨hb.1.le, hb.2⟩ hb₂_mem hb_lt₂
  have hgb_lt : gPlus p a < gPlus p b₁ := by
    rw [← gPlus_F p ha]
    exact gPlus_strictAntiOn p hb₁_mem ⟨hb.1.le, hb.2⟩ hb₁_lt
  let η : ℝ := min (gPlus p a - gPlus p b₂) (gPlus p b₁ - gPlus p a)
  have hη : 0 < η := lt_min (sub_pos.mpr hgb_gt) (sub_pos.mpr hgb_lt)
  have hcont : ContinuousOn (gPlus p) (Icc 0 p.xm) :=
    (continuousOn_gPlus p).mono (fun x hx => lt_of_le_of_lt hx.2 p.xm_lt_one)
  rcases (Metric.continuousOn_iff.mp hcont) a ha η hη with ⟨δ, hδ, hdist⟩
  refine ⟨δ, hδ, fun a' ha' hda' => ?_⟩
  have hgdist := hdist a' ha' hda'
  rw [Real.dist_eq] at hgdist ⊢
  have hgb2' : gPlus p b₂ < gPlus p (F p a') := by
    rw [gPlus_F p ha']
    have h1 := (abs_lt.mp hgdist).1
    have h2 : η ≤ gPlus p a - gPlus p b₂ := min_le_left _ _
    linarith
  have hgb1' : gPlus p (F p a') < gPlus p b₁ := by
    rw [gPlus_F p ha']
    have h1 := (abs_lt.mp hgdist).2
    have h2 : η ≤ gPlus p b₁ - gPlus p a := min_le_right _ _
    linarith
  have hFa' := F_mem p ha'
  have hgt_b1 : b₁ < F p a' := by
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hgb1'; exact lt_irrefl _ hgb1'
    · have := gPlus_strictAntiOn p ⟨hFa'.1.le, hFa'.2⟩ hb₁_mem hlt; linarith
  have hlt_b2 : F p a' < b₂ := by
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hgb2'; exact lt_irrefl _ hgb2'
    · have := gPlus_strictAntiOn p hb₂_mem ⟨hFa'.1.le, hFa'.2⟩ hlt; linarith
  rw [abs_lt]
  have h1 : b - ε / 2 ≤ b₁ := le_max_right _ _
  have h2 : b₂ ≤ b + ε / 2 := min_le_right _ _
  constructor <;> linarith

private lemma G_continuousOn (p : Params) : ContinuousOn (G p) (Icc p.xp 1) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  set a := G p b
  have ha : a ∈ Ioo 0 p.xm := G_mem p hb
  let a₁ : ℝ := max (a / 2) (a - ε / 2)
  let a₂ : ℝ := min p.xm (a + ε / 2)
  have ha₁_lt : a₁ < a := max_lt (by linarith [ha.1]) (by linarith)
  have ha_lt₂ : a < a₂ := lt_min ha.2 (by linarith)
  have ha₁_mem : a₁ ∈ Ioc 0 p.xm := ⟨lt_of_lt_of_le (by linarith [ha.1]) (le_max_left _ _), ha₁_lt.le.trans ha.2.le⟩
  have ha₂_mem : a₂ ∈ Ioc 0 p.xm := ⟨ha.1.trans ha_lt₂, min_le_left _ _⟩
  have hga_gt : gMinus p a₂ < gMinus p b := by
    rw [← gMinus_G p hb]
    exact gMinus_strictAntiOn p ⟨ha.1, ha.2.le⟩ ha₂_mem ha_lt₂
  have hga_lt : gMinus p b < gMinus p a₁ := by
    rw [← gMinus_G p hb]
    exact gMinus_strictAntiOn p ha₁_mem ⟨ha.1, ha.2.le⟩ ha₁_lt
  let η : ℝ := min (gMinus p b - gMinus p a₂) (gMinus p a₁ - gMinus p b)
  have hη : 0 < η := lt_min (sub_pos.mpr hga_gt) (sub_pos.mpr hga_lt)
  have hcont : ContinuousOn (gMinus p) (Icc p.xp 1) :=
    (continuousOn_gMinus p).mono (fun x hx => lt_of_lt_of_le p.xp_pos hx.1)
  rcases (Metric.continuousOn_iff.mp hcont) b hb η hη with ⟨δ, hδ, hdist⟩
  refine ⟨δ, hδ, fun b' hb' hdb' => ?_⟩
  have hgdist := hdist b' hb' hdb'
  rw [Real.dist_eq] at hgdist ⊢
  have hga2' : gMinus p a₂ < gMinus p (G p b') := by
    rw [gMinus_G p hb']
    have h1 := (abs_lt.mp hgdist).1
    have h2 : η ≤ gMinus p b - gMinus p a₂ := min_le_left _ _
    linarith
  have hga1' : gMinus p (G p b') < gMinus p a₁ := by
    rw [gMinus_G p hb']
    have h1 := (abs_lt.mp hgdist).2
    have h2 : η ≤ gMinus p a₁ - gMinus p b := min_le_right _ _
    linarith
  have hGb' := G_mem p hb'
  have hgt_a1 : a₁ < G p b' := by
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hga1'; exact lt_irrefl _ hga1'
    · have := gMinus_strictAntiOn p ⟨hGb'.1, hGb'.2.le⟩ ha₁_mem hlt; linarith
  have hlt_a2 : G p b' < a₂ := by
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hga2'; exact lt_irrefl _ hga2'
    · have := gMinus_strictAntiOn p ha₂_mem ⟨hGb'.1, hGb'.2.le⟩ hlt; linarith
  rw [abs_lt]
  have h1 : a - ε / 2 ≤ a₁ := le_max_right _ _
  have h2 : a₂ ≤ a + ε / 2 := min_le_right _ _
  constructor <;> linarith

private lemma P_mem (p : Params) {a : ℝ} (ha : a ∈ Icc 0 p.xm) : P p a ∈ Ioo 0 p.xm := by
  have hF := F_mem p ha
  exact G_mem p ⟨hF.1.le, hF.2.le⟩

private lemma P_strictMonoOn (p : Params) : StrictMonoOn (P p) (Icc 0 p.xm) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have hF1 := F_mem p ha₁
  have hF2 := F_mem p ha₂
  have hFlt : F p a₂ < F p a₁ := F_strictAntiOn p ha₁ ha₂ hlt
  exact G_strictAntiOn p ⟨hF2.1.le, hF2.2.le⟩ ⟨hF1.1.le, hF1.2.le⟩ hFlt

private lemma P_continuousOn (p : Params) : ContinuousOn (P p) (Icc 0 p.xm) := by
  refine (G_continuousOn p).comp (F_continuousOn p) ?_
  intro a ha
  have hF := F_mem p ha
  exact ⟨hF.1.le, hF.2.le⟩

/-! ### 6. Lemma 4: Exact Half-Plane Evolution, Forced Crossings, and Crossing Sequence -/

private lemma ae_mem_Ioo_of_Ioc {a b c : ℝ} (hbc : b ≤ c) :
    ∀ᵐ u ∂(volume.restrict (Ioc a b)), u ∈ Ioo a c := by
  have hne : ∀ᵐ u ∂(volume.restrict (Ioc a b)), u ≠ c := by
    rw [ae_iff]
    have hsub : {u : ℝ | ¬ u ≠ c} ⊆ {c} := fun u hu => by simpa using hu
    exact measure_mono_null hsub (by simp)
  have hmem : ∀ᵐ u ∂(volume.restrict (Ioc a b)), u ∈ Ioc a b :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hmem, hne] with u hu huc
  exact ⟨hu.1, lt_of_le_of_ne (hu.2.trans hbc) huc⟩

private lemma hasDerivAt_exp_neg_sub (t₁ u : ℝ) :
    HasDerivAt (fun v : ℝ => Real.exp (-(v - t₁))) (-Real.exp (-(u - t₁))) u := by
  have h1 : HasDerivAt (fun v : ℝ => t₁ - v) (-1) u := by
    simpa using (hasDerivAt_id' u).const_sub t₁
  have h2 : HasDerivAt (fun v : ℝ => Real.exp (t₁ - v)) (Real.exp (t₁ - u) * (-1)) u := h1.exp
  have hfun : (fun v : ℝ => Real.exp (t₁ - v)) = (fun v : ℝ => Real.exp (-(v - t₁))) := by
    ext v; congr 1; ring
  rw [hfun] at h2
  exact h2.congr_deriv (by ring_nf)

private lemma upper_leg_on_Icc {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (_ht₁₂ : t₁ < t₂)
    (hpos : ∀ τ ∈ Ioo t₁ t₂, (sol τ).2 < (sol τ).1) :
    ∀ τ ∈ Icc t₁ t₂,
      1 - (sol τ).1 = (1 - (sol t₁).1) * Real.exp (-(τ - t₁)) ∧
      (sol τ).2 = (sol t₁).2 + p.α * (1 - p.k) * (τ - t₁) -
        p.α * (1 - (sol t₁).1) * (1 - Real.exp (-(τ - t₁))) := by
  rcases admissible_ac hadm with ⟨x', y', hx_ac, hy_ac, hode⟩
  have hx_eq : ∀ τ ∈ Icc t₁ t₂, 1 - (sol τ).1 = (1 - (sol t₁).1) * Real.exp (-(τ - t₁)) := by
    intro τ hτ
    have hsub := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ici_of_nonneg τ ht₁) hode
    have hIoo := ae_mem_Ioo_of_Ioc (a := t₁) hτ.2
    have hzero : ∀ᵐ u ∂(volume.restrict (Ioc t₁ τ)), 1 * (1 - (sol u).1) + (-x' u) = 0 := by
      filter_upwards [hsub, hIoo] with u hu hI
      have hbr := hu.2
      unfold BestResponseIncl at hbr
      rw [ite_eq_left (hpos u hI)] at hbr
      linarith
    have h := (hx_ac.const_sub 1).exp_factor_eq ht₁ hτ.1 1 hzero
    simpa [neg_one_mul] using h
  intro τ hτ
  refine ⟨hx_eq τ hτ, ?_⟩
  have hy_int := hy_ac.eq_add_integral ht₁ hτ.1
  let Y : ℝ → ℝ := fun u =>
    (sol t₁).2 + p.α * (1 - p.k) * (u - t₁) -
      p.α * (1 - (sol t₁).1) * (1 - Real.exp (-(u - t₁)))
  let Y' : ℝ → ℝ := fun u =>
    p.α * ((1 - p.k) - (1 - (sol t₁).1) * Real.exp (-(u - t₁)))
  have hY_deriv : ∀ u : ℝ, HasDerivAt Y (Y' u) u := by
    intro u
    have h1 : HasDerivAt (fun v : ℝ => p.α * (1 - p.k) * (v - t₁)) (p.α * (1 - p.k)) u := by
      have := ((hasDerivAt_id' u).sub_const t₁).const_mul (p.α * (1 - p.k))
      simpa using this
    have h3 : HasDerivAt (fun v : ℝ => 1 - Real.exp (-(v - t₁))) (Real.exp (-(u - t₁))) u := by
      simpa using (hasDerivAt_exp_neg_sub t₁ u).const_sub (1 : ℝ)
    have h4 : HasDerivAt (fun v : ℝ => p.α * (1 - (sol t₁).1) * (1 - Real.exp (-(v - t₁))))
        (p.α * (1 - (sol t₁).1) * Real.exp (-(u - t₁))) u :=
      h3.const_mul (p.α * (1 - (sol t₁).1))
    have h5 := (h1.const_add (sol t₁).2).sub h4
    exact h5.congr_deriv (by dsimp only [Y']; ring)
  have hY'_cont : Continuous Y' :=
    continuous_const.mul (continuous_const.sub
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg)))
  have hae : ∀ᵐ u ∂(volume.restrict (Ioc t₁ τ)), y' u = Y' u := by
    have hsub := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ici_of_nonneg τ ht₁) hode
    have hmem := ae_restrict_mem (μ := volume) (s := Ioc t₁ τ) measurableSet_Ioc
    filter_upwards [hsub, hmem] with u hu hI
    have hx_u := hx_eq u ⟨hI.1.le, hI.2.trans hτ.2⟩
    dsimp only [Y']
    rw [hu.1]; congr 1; linarith
  have hint_eq : ∫ u in t₁..τ, y' u = ∫ u in t₁..τ, Y' u := by
    rw [intervalIntegral.integral_of_le hτ.1, intervalIntegral.integral_of_le hτ.1]
    exact integral_congr_ae hae
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₁) (b := τ)
    (fun u _ => hY_deriv u) (hY'_cont.intervalIntegrable t₁ τ)
  have hYt1 : Y t₁ = (sol t₁).2 := by dsimp [Y]; simp
  rw [hy_int, hint_eq, hftc, hYt1]
  ring

private lemma lower_leg_on_Icc {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (_ht₁₂ : t₁ < t₂)
    (hneg : ∀ τ ∈ Ioo t₁ t₂, (sol τ).1 < (sol τ).2) :
    ∀ τ ∈ Icc t₁ t₂,
      (sol τ).1 = (sol t₁).1 * Real.exp (-(τ - t₁)) ∧
      (sol τ).2 = (sol t₁).2 - p.α * p.k * (τ - t₁) +
        p.α * (sol t₁).1 * (1 - Real.exp (-(τ - t₁))) := by
  rcases admissible_ac hadm with ⟨x', y', hx_ac, hy_ac, hode⟩
  have hx_eq : ∀ τ ∈ Icc t₁ t₂, (sol τ).1 = (sol t₁).1 * Real.exp (-(τ - t₁)) := by
    intro τ hτ
    have hsub := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ici_of_nonneg τ ht₁) hode
    have hIoo := ae_mem_Ioo_of_Ioc (a := t₁) hτ.2
    have hzero : ∀ᵐ u ∂(volume.restrict (Ioc t₁ τ)), 1 * (sol u).1 + x' u = 0 := by
      filter_upwards [hsub, hIoo] with u hu hI
      have hbr := hu.2
      have hlt := hneg u hI
      unfold BestResponseIncl at hbr
      rw [ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt] at hbr
      linarith
    have h := hx_ac.exp_factor_eq ht₁ hτ.1 1 hzero
    simpa [neg_one_mul] using h
  intro τ hτ
  refine ⟨hx_eq τ hτ, ?_⟩
  have hy_int := hy_ac.eq_add_integral ht₁ hτ.1
  let Y : ℝ → ℝ := fun u =>
    (sol t₁).2 - p.α * p.k * (u - t₁) + p.α * (sol t₁).1 * (1 - Real.exp (-(u - t₁)))
  let Y' : ℝ → ℝ := fun u =>
    p.α * ((sol t₁).1 * Real.exp (-(u - t₁)) - p.k)
  have hY_deriv : ∀ u : ℝ, HasDerivAt Y (Y' u) u := by
    intro u
    have h1 : HasDerivAt (fun v : ℝ => p.α * p.k * (v - t₁)) (p.α * p.k) u := by
      have := ((hasDerivAt_id' u).sub_const t₁).const_mul (p.α * p.k)
      simpa using this
    have h3 : HasDerivAt (fun v : ℝ => 1 - Real.exp (-(v - t₁))) (Real.exp (-(u - t₁))) u := by
      simpa using (hasDerivAt_exp_neg_sub t₁ u).const_sub (1 : ℝ)
    have h4 : HasDerivAt (fun v : ℝ => p.α * (sol t₁).1 * (1 - Real.exp (-(v - t₁))))
        (p.α * (sol t₁).1 * Real.exp (-(u - t₁))) u :=
      h3.const_mul (p.α * (sol t₁).1)
    have h5 := (h1.const_sub (sol t₁).2).add h4
    exact h5.congr_deriv (by dsimp only [Y']; ring)
  have hY'_cont : Continuous Y' :=
    continuous_const.mul ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg)).sub continuous_const)
  have hae : ∀ᵐ u ∂(volume.restrict (Ioc t₁ τ)), y' u = Y' u := by
    have hsub := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ici_of_nonneg τ ht₁) hode
    have hmem := ae_restrict_mem (μ := volume) (s := Ioc t₁ τ) measurableSet_Ioc
    filter_upwards [hsub, hmem] with u hu hI
    have hx_u := hx_eq u ⟨hI.1.le, hI.2.trans hτ.2⟩
    dsimp only [Y']
    rw [hu.1]; congr 1; linarith
  have hint_eq : ∫ u in t₁..τ, y' u = ∫ u in t₁..τ, Y' u := by
    rw [intervalIntegral.integral_of_le hτ.1, intervalIntegral.integral_of_le hτ.1]
    exact integral_congr_ae hae
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₁) (b := τ)
    (fun u _ => hY_deriv u) (hY'_cont.intervalIntegrable t₁ τ)
  have hYt1 : Y t₁ = (sol t₁).2 := by dsimp [Y]; simp
  rw [hy_int, hint_eq, hftc, hYt1]
  ring

private lemma HPlus_const_of_upper {p : Params} {x₁ y₁ x y dt : ℝ}
    (hx₁ : x₁ < 1)
    (hx : 1 - x = (1 - x₁) * Real.exp (-dt))
    (hy : y = y₁ + p.α * (1 - p.k) * dt - p.α * (1 - x₁) * (1 - Real.exp (-dt))) :
    x < 1 ∧ HPlus p x y = HPlus p x₁ y₁ := by
  have h1x₁ : 0 < 1 - x₁ := sub_pos.mpr hx₁
  have h1x_pos : 0 < 1 - x := by rw [hx]; exact mul_pos h1x₁ (Real.exp_pos _)
  refine ⟨by linarith, ?_⟩
  unfold HPlus
  rw [hx, Real.log_mul h1x₁.ne' (Real.exp_pos _).ne', Real.log_exp, hy]
  have hxdiff : x = 1 - (1 - x₁) * Real.exp (-dt) := by linarith
  rw [hxdiff]
  ring

private lemma HMinus_const_of_lower {p : Params} {x₁ y₁ x y dt : ℝ}
    (hx₁ : 0 < x₁)
    (hx : x = x₁ * Real.exp (-dt))
    (hy : y = y₁ - p.α * p.k * dt + p.α * x₁ * (1 - Real.exp (-dt))) :
    0 < x ∧ HMinus p x y = HMinus p x₁ y₁ := by
  have hx_pos : 0 < x := by rw [hx]; exact mul_pos hx₁ (Real.exp_pos _)
  refine ⟨hx_pos, ?_⟩
  unfold HMinus
  rw [hx, Real.log_mul hx₁.ne' (Real.exp_pos _).ne', Real.log_exp, hy]
  ring

/-- Lemma 4(1): Upper leg from `z(t₁) > 0` hits the diagonal in finite time with `x(t*) ∈ (xp, 1]`. -/
private lemma upper_hit {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hz₁ : (sol t₁).2 < (sol t₁).1) :
    ∃ t₂ : ℝ, t₁ < t₂ ∧ (sol t₂).1 = (sol t₂).2 ∧
      (∀ τ ∈ Ico t₁ t₂, (sol τ).2 < (sol τ).1) ∧
      (sol t₂).1 ∈ Ioc p.xp 1 := by
  rcases admissible_ac hadm with ⟨x', y', hx_ac, hy_ac, _⟩
  let z : ℝ → ℝ := fun t => (sol t).1 - (sol t).2
  have hz_cont : ContinuousOn z (Ici 0) := (hx_ac.sub hy_ac).continuousOn_Ici
  let S : Set ℝ := {t | t₁ < t ∧ z t = 0}
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall_pos : ∀ τ : ℝ, t₁ ≤ τ → 0 < z τ := by
      intro τ hτ
      rcases hτ.eq_or_lt with rfl | hlt
      · exact sub_pos.mpr hz₁
      · by_contra hle; push Not at hle
        have hivt := intermediate_value_Icc' hlt.le
          (hz_cont.mono (fun u hu => ht₁.trans hu.1))
        rcases hivt ⟨hle, (sub_pos.mpr hz₁).le⟩ with ⟨u, hu_Icc, hzu⟩
        have hu_gt : t₁ < u := by
          refine lt_of_le_of_ne hu_Icc.1 ?_
          intro h; rw [← h] at hzu; linarith [sub_pos.mpr hz₁]
        have : u ∈ S := ⟨hu_gt, hzu⟩
        rw [hemp] at this
        exact this
    have h1x₁ : 0 ≤ 1 - (sol t₁).1 := sub_nonneg.mpr (admissible_x_mem_Icc hadm ht₁).2
    have hα1k : 0 < p.α * (1 - p.k) := mul_pos p.α_pos p.one_sub_k_pos
    let dt : ℝ := (max 0 (1 - (sol t₁).2 + p.α * (1 - (sol t₁).1)) + 1) / (p.α * (1 - p.k))
    have hdt_pos : 0 < dt := div_pos
      (by linarith [le_max_left (0 : ℝ) (1 - (sol t₁).2 + p.α * (1 - (sol t₁).1))]) hα1k
    let T : ℝ := t₁ + dt
    have hleg := upper_leg_on_Icc hadm ht₁ (by linarith : t₁ < T)
      (fun τ hτ => sub_pos.mp (hall_pos τ hτ.1.le)) T ⟨by linarith, le_rfl⟩
    have hyT := hleg.2
    have hmul : p.α * (1 - p.k) * (T - t₁) = max 0 (1 - (sol t₁).2 + p.α * (1 - (sol t₁).1)) + 1 := by
      have hTsub : T - t₁ = dt := by dsimp [T]; ring
      rw [hTsub]; dsimp [dt]; exact mul_div_cancel₀ _ hα1k.ne'
    have hexp_pos : 0 < Real.exp (-(T - t₁)) := Real.exp_pos _
    have hcoeff_nonneg : 0 ≤ p.α * (1 - (sol t₁).1) := mul_nonneg p.α_pos.le h1x₁
    have hge : p.α * (1 - (sol t₁).1) * (1 - Real.exp (-(T - t₁))) ≤ p.α * (1 - (sol t₁).1) := by
      nlinarith
    have hyT_gt : 1 < (sol T).2 := by
      have hmax : 1 - (sol t₁).2 + p.α * (1 - (sol t₁).1) ≤
          max 0 (1 - (sol t₁).2 + p.α * (1 - (sol t₁).1)) := le_max_right _ _
      linarith
    have hxT_le : (sol T).1 ≤ 1 := (admissible_x_mem_Icc hadm (by linarith)).2
    have hzT_pos : 0 < z T := hall_pos T (by linarith)
    dsimp [z] at hzT_pos
    linarith
  have hS_bdd : BddBelow S := ⟨t₁, fun t ht => ht.1.le⟩
  let t₂ : ℝ := sInf S
  have ht₁_lt_t₂ : t₁ < t₂ := by
    have hz1_pos : 0 < z t₁ := sub_pos.mpr hz₁
    rcases (Metric.continuousOn_iff.mp hz_cont) t₁ ht₁ (z t₁) hz1_pos with ⟨δ, hδ, hdist⟩
    have hle : t₁ + δ / 2 ≤ t₂ := by
      refine le_csInf hS_ne fun u hu => ?_
      by_contra hlt; push Not at hlt
      have hdu : dist u t₁ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith
      have hzd := hdist u (ht₁.trans hu.1.le) hdu
      rw [Real.dist_eq, hu.2, zero_sub, abs_neg, abs_of_pos hz1_pos] at hzd
      exact lt_irrefl _ hzd
    linarith
  have ht₂_nonneg : 0 ≤ t₂ := ht₁.trans ht₁_lt_t₂.le
  have hz_t₂ : z t₂ = 0 := by
    by_contra hne
    have hpos_abs : 0 < |z t₂| := abs_pos.mpr hne
    rcases (Metric.continuousOn_iff.mp hz_cont) t₂ ht₂_nonneg |z t₂| hpos_abs with ⟨δ, hδ, hdist⟩
    have hlt : ∃ u ∈ S, u < t₂ + δ := exists_lt_of_csInf_lt hS_ne (by linarith)
    rcases hlt with ⟨u, huS, hu_lt⟩
    have hu_ge : t₂ ≤ u := csInf_le hS_bdd huS
    have hdu : dist u t₂ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu_ge)]; linarith
    have hzd := hdist u (ht₁.trans huS.1.le) hdu
    rw [Real.dist_eq, huS.2, zero_sub, abs_neg] at hzd
    exact lt_irrefl _ hzd
  have hpos_Ico : ∀ τ ∈ Ico t₁ t₂, (sol τ).2 < (sol τ).1 := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with rfl | hgt
    · exact hz₁
    · by_contra hle; push Not at hle
      have hzle : z τ ≤ 0 := by dsimp [z]; linarith
      have hivt := intermediate_value_Icc' hgt.le
        (hz_cont.mono (fun u hu => ht₁.trans hu.1))
      rcases hivt ⟨hzle, (sub_pos.mpr hz₁).le⟩ with ⟨u, hu_Icc, hzu⟩
      have hu_gt : t₁ < u := by
        refine lt_of_le_of_ne hu_Icc.1 ?_
        intro h; rw [← h] at hzu; linarith [sub_pos.mpr hz₁]
      have hu_ge_t2 : t₂ ≤ u := csInf_le hS_bdd ⟨hu_gt, hzu⟩
      linarith [hu_Icc.2, hτ.2]
  have hleg := upper_leg_on_Icc hadm ht₁ ht₁_lt_t₂ (fun τ hτ => hpos_Ico τ ⟨hτ.1.le, hτ.2⟩)
    t₂ ⟨ht₁_lt_t₂.le, le_rfl⟩
  have hx2_le1 : (sol t₂).1 ≤ 1 := (admissible_x_mem_Icc hadm ht₂_nonneg).2
  have hx2_gt_xp : p.xp < (sol t₂).1 := by
    have hx1_Icc := admissible_x_mem_Icc hadm ht₁
    rcases hx1_Icc.2.eq_or_lt with hx1_eq | hx1_lt
    · have : 1 - (sol t₂).1 = 0 := by rw [hleg.1, hx1_eq]; simp
      have hx2_eq1 : (sol t₂).1 = 1 := by linarith
      rw [hx2_eq1]; exact p.xp_lt_one
    · have hH := HPlus_const_of_upper hx1_lt hleg.1 hleg.2
      have hx1_lt_x2 : (sol t₁).1 < (sol t₂).1 := by
        have h1x₁ : 0 < 1 - (sol t₁).1 := sub_pos.mpr hx1_lt
        have hexp_lt : Real.exp (-(t₂ - t₁)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        nlinarith [hleg.1]
      have hg_lt : gPlus p (sol t₂).1 < gPlus p (sol t₁).1 := by
        have h2eq : (sol t₂).1 = (sol t₂).2 := sub_eq_zero.mp hz_t₂
        have hg2 : gPlus p (sol t₂).1 = HPlus p (sol t₁).1 (sol t₁).2 := by
          calc gPlus p (sol t₂).1 = HPlus p (sol t₂).1 (sol t₂).1 := gPlus_eq_HPlus p _
            _ = HPlus p (sol t₂).1 (sol t₂).2 := by rw [h2eq]
            _ = HPlus p (sol t₁).1 (sol t₁).2 := hH.2
        have hsub := gPlus_sub_HPlus p (sol t₁).1 (sol t₁).2
        linarith
      by_contra hle; push Not at hle
      have hmono := gPlus_strictMonoOn p ⟨hx1_Icc.1, hx1_lt_x2.le.trans hle⟩
        ⟨(admissible_x_mem_Icc hadm ht₂_nonneg).1, hle⟩ hx1_lt_x2
      linarith
  exact ⟨t₂, ht₁_lt_t₂, sub_eq_zero.mp hz_t₂, hpos_Ico, ⟨hx2_gt_xp, hx2_le1⟩⟩

/-- Lemma 4(2): Lower leg from `z(t₁) < 0` hits the diagonal in finite time with `x(t*) ∈ [0, xm)`. -/
private lemma lower_hit {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hz₁ : (sol t₁).1 < (sol t₁).2) :
    ∃ t₂ : ℝ, t₁ < t₂ ∧ (sol t₂).1 = (sol t₂).2 ∧
      (∀ τ ∈ Ico t₁ t₂, (sol τ).1 < (sol τ).2) ∧
      (sol t₂).1 ∈ Ico 0 p.xm := by
  rcases admissible_ac hadm with ⟨x', y', hx_ac, hy_ac, _⟩
  let z : ℝ → ℝ := fun t => (sol t).1 - (sol t).2
  have hz_cont : ContinuousOn z (Ici 0) := (hx_ac.sub hy_ac).continuousOn_Ici
  let S : Set ℝ := {t | t₁ < t ∧ z t = 0}
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall_neg : ∀ τ : ℝ, t₁ ≤ τ → z τ < 0 := by
      intro τ hτ
      rcases hτ.eq_or_lt with rfl | hlt
      · exact sub_neg.mpr hz₁
      · by_contra hge; push Not at hge
        have hivt := intermediate_value_Icc hlt.le
          (hz_cont.mono (fun u hu => ht₁.trans hu.1))
        rcases hivt ⟨(sub_neg.mpr hz₁).le, hge⟩ with ⟨u, hu_Icc, hzu⟩
        have hu_gt : t₁ < u := by
          refine lt_of_le_of_ne hu_Icc.1 ?_
          intro h; rw [← h] at hzu; linarith [sub_neg.mpr hz₁]
        have : u ∈ S := ⟨hu_gt, hzu⟩
        rw [hemp] at this
        exact this
    have hx₁_ge : 0 ≤ (sol t₁).1 := (admissible_x_mem_Icc hadm ht₁).1
    have hαk : 0 < p.α * p.k := mul_pos p.α_pos p.hk0
    let dt : ℝ := (max 0 ((sol t₁).2 + p.α * (sol t₁).1) + 1) / (p.α * p.k)
    have hdt_pos : 0 < dt := div_pos
      (by linarith [le_max_left (0 : ℝ) ((sol t₁).2 + p.α * (sol t₁).1)]) hαk
    let T : ℝ := t₁ + dt
    have hleg := lower_leg_on_Icc hadm ht₁ (by linarith : t₁ < T)
      (fun τ hτ => sub_neg.mp (hall_neg τ hτ.1.le)) T ⟨by linarith, le_rfl⟩
    have hyT := hleg.2
    have hmul : p.α * p.k * (T - t₁) = max 0 ((sol t₁).2 + p.α * (sol t₁).1) + 1 := by
      have hTsub : T - t₁ = dt := by dsimp [T]; ring
      rw [hTsub]; dsimp [dt]; exact mul_div_cancel₀ _ hαk.ne'
    have hexp_pos : 0 < Real.exp (-(T - t₁)) := Real.exp_pos _
    have hcoeff_nonneg : 0 ≤ p.α * (sol t₁).1 := mul_nonneg p.α_pos.le hx₁_ge
    have hle : p.α * (sol t₁).1 * (1 - Real.exp (-(T - t₁))) ≤ p.α * (sol t₁).1 := by
      nlinarith
    have hyT_lt : (sol T).2 < 0 := by
      have hmax : (sol t₁).2 + p.α * (sol t₁).1 ≤ max 0 ((sol t₁).2 + p.α * (sol t₁).1) :=
        le_max_right _ _
      linarith
    have hxT_ge : 0 ≤ (sol T).1 := (admissible_x_mem_Icc hadm (by linarith)).1
    have hzT_neg : z T < 0 := hall_neg T (by linarith)
    dsimp [z] at hzT_neg
    linarith
  have hS_bdd : BddBelow S := ⟨t₁, fun t ht => ht.1.le⟩
  let t₂ : ℝ := sInf S
  have ht₁_lt_t₂ : t₁ < t₂ := by
    have hz1_neg : z t₁ < 0 := sub_neg.mpr hz₁
    rcases (Metric.continuousOn_iff.mp hz_cont) t₁ ht₁ (-z t₁) (neg_pos.mpr hz1_neg) with ⟨δ, hδ, hdist⟩
    have hle : t₁ + δ / 2 ≤ t₂ := by
      refine le_csInf hS_ne fun u hu => ?_
      by_contra hlt; push Not at hlt
      have hdu : dist u t₁ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith
      have hzd := hdist u (ht₁.trans hu.1.le) hdu
      rw [Real.dist_eq, hu.2, zero_sub, abs_neg, abs_of_neg hz1_neg] at hzd
      exact lt_irrefl _ hzd
    linarith
  have ht₂_nonneg : 0 ≤ t₂ := ht₁.trans ht₁_lt_t₂.le
  have hz_t₂ : z t₂ = 0 := by
    by_contra hne
    have hpos_abs : 0 < |z t₂| := abs_pos.mpr hne
    rcases (Metric.continuousOn_iff.mp hz_cont) t₂ ht₂_nonneg |z t₂| hpos_abs with ⟨δ, hδ, hdist⟩
    have hlt : ∃ u ∈ S, u < t₂ + δ := exists_lt_of_csInf_lt hS_ne (by linarith)
    rcases hlt with ⟨u, huS, hu_lt⟩
    have hu_ge : t₂ ≤ u := csInf_le hS_bdd huS
    have hdu : dist u t₂ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu_ge)]; linarith
    have hzd := hdist u (ht₁.trans huS.1.le) hdu
    rw [Real.dist_eq, huS.2, zero_sub, abs_neg] at hzd
    exact lt_irrefl _ hzd
  have hneg_Ico : ∀ τ ∈ Ico t₁ t₂, (sol τ).1 < (sol τ).2 := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with rfl | hgt
    · exact hz₁
    · by_contra hge; push Not at hge
      have hzge : 0 ≤ z τ := by dsimp [z]; linarith
      have hivt := intermediate_value_Icc hgt.le
        (hz_cont.mono (fun u hu => ht₁.trans hu.1))
      rcases hivt ⟨(sub_neg.mpr hz₁).le, hzge⟩ with ⟨u, hu_Icc, hzu⟩
      have hu_gt : t₁ < u := by
        refine lt_of_le_of_ne hu_Icc.1 ?_
        intro h; rw [← h] at hzu; linarith [sub_neg.mpr hz₁]
      have hu_ge_t2 : t₂ ≤ u := csInf_le hS_bdd ⟨hu_gt, hzu⟩
      linarith [hu_Icc.2, hτ.2]
  have hleg := lower_leg_on_Icc hadm ht₁ ht₁_lt_t₂ (fun τ hτ => hneg_Ico τ ⟨hτ.1.le, hτ.2⟩)
    t₂ ⟨ht₁_lt_t₂.le, le_rfl⟩
  have hx2_ge0 : 0 ≤ (sol t₂).1 := (admissible_x_mem_Icc hadm ht₂_nonneg).1
  have hx2_lt_xm : (sol t₂).1 < p.xm := by
    have hx1_Icc := admissible_x_mem_Icc hadm ht₁
    rcases hx1_Icc.1.eq_or_lt with hx1_eq | hx1_pos
    · have hx2_eq0 : (sol t₂).1 = 0 := by rw [hleg.1, ← hx1_eq]; simp
      rw [hx2_eq0]; exact p.xm_pos
    · have hH := HMinus_const_of_lower hx1_pos hleg.1 hleg.2
      have hx2_lt_x1 : (sol t₂).1 < (sol t₁).1 := by
        have hexp_lt : Real.exp (-(t₂ - t₁)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        nlinarith [hleg.1]
      have hg_gt : gMinus p (sol t₁).1 < gMinus p (sol t₂).1 := by
        have h2eq : (sol t₂).1 = (sol t₂).2 := sub_eq_zero.mp hz_t₂
        have hg2 : gMinus p (sol t₂).1 = HMinus p (sol t₁).1 (sol t₁).2 := by
          calc gMinus p (sol t₂).1 = HMinus p (sol t₂).1 (sol t₂).1 := gMinus_eq_HMinus p _
            _ = HMinus p (sol t₂).1 (sol t₂).2 := by rw [h2eq]
            _ = HMinus p (sol t₁).1 (sol t₁).2 := hH.2
        have hsub := HMinus_sub_gMinus p (sol t₁).1 (sol t₁).2
        linarith
      by_contra hge; push Not at hge
      have hmono := gMinus_strictMonoOn p ⟨hge, (admissible_x_mem_Icc hadm ht₂_nonneg).2⟩
        ⟨hge.trans hx2_lt_x1.le, hx1_Icc.2⟩ hx2_lt_x1
      linarith
  exact ⟨t₂, ht₁_lt_t₂, sub_eq_zero.mp hz_t₂, hneg_Ico, ⟨hx2_ge0, hx2_lt_xm⟩⟩

/-- Lemma 4(3): Forced transversal crossing from `(b, b)` with `b ∈ (xp, 1]` to `(G(b), G(b))`. -/
private lemma forced_lower_crossing {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) {s : ℝ} (hs : 0 ≤ s)
    (hzs : (sol s).1 = (sol s).2) (hb : (sol s).1 ∈ Ioc p.xp 1) :
    ∃ t' : ℝ, s < t' ∧ (sol t').1 = (sol t').2 ∧
      (sol t').1 = G p (sol s).1 ∧
      t' - s = Real.log ((sol s).1 / G p (sol s).1) ∧
      ∀ τ ∈ Icc s t',
        (sol τ).1 ∈ Icc (G p (sol s).1) (sol s).1 ∧
        HMinus p (sol τ).1 (sol τ).2 = gMinus p (sol s).1 := by
  set b := (sol s).1
  rcases admissible_ac hadm with ⟨x', y', hx_ac, hy_ac, hode⟩
  have hgap : 0 < (b - p.xp) / 2 := by linarith [hb.1]
  rcases (Metric.continuousOn_iff.mp hx_ac.continuousOn_Ici) s hs ((b - p.xp) / 2) hgap with ⟨δ, hδ, hdist⟩
  have hneg_init : ∀ τ ∈ Ioc s (s + δ / 2), (sol τ).1 < (sol τ).2 := by
    intro τ hτ
    have hz_ac := hx_ac.sub hy_ac
    have hbound : ∀ᵐ u ∂(volume.restrict (Ioc s τ)),
        x' u - y' u ≤ -((1 + p.α) * ((b - p.xp) / 2)) := by
      have hsub := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ici_of_nonneg τ hs) hode
      have hmem := ae_restrict_mem (μ := volume) (s := Ioc s τ) measurableSet_Ioc
      filter_upwards [hsub, hmem] with u hu hI
      have hdu : dist u s < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hI.1)]; linarith [hI.2, hτ.2]
      have hxd := hdist u (hs.trans hI.1.le) hdu
      rw [Real.dist_eq, abs_lt] at hxd
      have hxu : (b + p.xp) / 2 ≤ (sol u).1 := by linarith [hxd.1]
      have hzb := (z_deriv_bounds hu.1 hu.2).2
      nlinarith [p.one_add_α_pos]
    have hle := hz_ac.sub_le_const_mul hs hτ.1.le hbound
    have hdiff_pos : 0 < τ - s := sub_pos.mpr hτ.1
    have hneg_rate : -((1 + p.α) * ((b - p.xp) / 2)) < 0 := by nlinarith [p.one_add_α_pos, hgap]
    have hprod_neg : -((1 + p.α) * ((b - p.xp) / 2)) * (τ - s) < 0 :=
      mul_neg_of_neg_of_pos hneg_rate hdiff_pos
    linarith [hzs]
  have ht1_neg : (sol (s + δ / 2)).1 < (sol (s + δ / 2)).2 :=
    hneg_init (s + δ / 2) ⟨by linarith, le_rfl⟩
  rcases lower_hit hadm (by linarith : 0 ≤ s + δ / 2) ht1_neg with ⟨t', ht1_lt, hzt', hneg_rest, _⟩
  have hs_lt_t' : s < t' := by linarith
  have hneg_all : ∀ τ ∈ Ioo s t', (sol τ).1 < (sol τ).2 := by
    intro τ hτ
    by_cases hle : τ ≤ s + δ / 2
    · exact hneg_init τ ⟨hτ.1, hle⟩
    · push Not at hle
      exact hneg_rest τ ⟨hle.le, hτ.2⟩
  have hleg := lower_leg_on_Icc hadm hs hs_lt_t' hneg_all
  have hb_pos : 0 < b := p.xp_pos.trans hb.1
  have hleg_t' := hleg t' ⟨hs_lt_t'.le, le_rfl⟩
  have hH_t' := HMinus_const_of_lower hb_pos hleg_t'.1 hleg_t'.2
  have hxt'_lt_b : (sol t').1 < b := by
    have hexp_lt : Real.exp (-(t' - s)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith [hleg_t'.1]
  have hg_eq : gMinus p (sol t').1 = gMinus p b := by
    calc gMinus p (sol t').1 = HMinus p (sol t').1 (sol t').1 := gMinus_eq_HMinus p _
      _ = HMinus p (sol t').1 (sol t').2 := by rw [hzt']
      _ = HMinus p b (sol s).2 := hH_t'.2
      _ = HMinus p b b := by rw [← hzs]
      _ = gMinus p b := (gMinus_eq_HMinus p b).symm
  have hxt'_lt_xm : (sol t').1 < p.xm := by
    by_contra hge; push Not at hge
    have hmono := gMinus_strictMonoOn p ⟨hge, (admissible_x_mem_Icc hadm (hs.trans hs_lt_t'.le)).2⟩
      ⟨hge.trans hxt'_lt_b.le, hb.2⟩ hxt'_lt_b
    linarith
  have hxt'_eq : (sol t').1 = G p b :=
    G_unique p ⟨hb.1.le, hb.2⟩ ⟨hH_t'.1, hxt'_lt_xm.le⟩ hg_eq
  have hdt : t' - s = Real.log (b / G p b) := by
    have hGb_pos : 0 < G p b := (G_mem p ⟨hb.1.le, hb.2⟩).1
    have hdiv : b / G p b = Real.exp (t' - s) := by
      have h1 : G p b = b * Real.exp (-(t' - s)) := by rw [← hxt'_eq]; exact hleg_t'.1
      rw [h1, Real.exp_neg]
      field_simp [hb_pos.ne', (Real.exp_pos (t' - s)).ne']
    rw [hdiv, Real.log_exp]
  refine ⟨t', hs_lt_t', hzt', hxt'_eq, hdt, fun τ hτ => ?_⟩
  have hleg_τ := hleg τ hτ
  have hH_τ := HMinus_const_of_lower hb_pos hleg_τ.1 hleg_τ.2
  have hexp_le1 : Real.exp (-(τ - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
  have hexp_ge : Real.exp (-(t' - s)) ≤ Real.exp (-(τ - s)) := Real.exp_le_exp.mpr (by linarith [hτ.2])
  have hx_ge : G p b ≤ (sol τ).1 := by
    rw [← hxt'_eq, hleg_t'.1, hleg_τ.1]
    exact mul_le_mul_of_nonneg_left hexp_ge hb_pos.le
  have hx_le : (sol τ).1 ≤ b := by
    rw [hleg_τ.1]; nlinarith
  refine ⟨⟨hx_ge, hx_le⟩, ?_⟩
  rw [hH_τ.2, ← hzs, ← gMinus_eq_HMinus]

/-- Lemma 4(4): Forced transversal crossing from `(a, a)` with `a ∈ [0, xm)` to `(F(a), F(a))`. -/
private lemma forced_upper_crossing {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) {t : ℝ} (ht : 0 ≤ t)
    (hzt : (sol t).1 = (sol t).2) (ha : (sol t).1 ∈ Ico 0 p.xm) :
    ∃ s : ℝ, t < s ∧ (sol s).1 = (sol s).2 ∧
      (sol s).1 = F p (sol t).1 ∧
      s - t = Real.log ((1 - (sol t).1) / (1 - F p (sol t).1)) ∧
      ∀ τ ∈ Icc t s,
        (sol τ).1 ∈ Icc (sol t).1 (F p (sol t).1) ∧
        HPlus p (sol τ).1 (sol τ).2 = gPlus p (sol t).1 := by
  set a := (sol t).1
  rcases admissible_ac hadm with ⟨x', y', hx_ac, hy_ac, hode⟩
  have hgap : 0 < (p.xm - a) / 2 := by linarith [ha.2]
  rcases (Metric.continuousOn_iff.mp hx_ac.continuousOn_Ici) t ht ((p.xm - a) / 2) hgap with ⟨δ, hδ, hdist⟩
  have hpos_init : ∀ τ ∈ Ioc t (t + δ / 2), (sol τ).2 < (sol τ).1 := by
    intro τ hτ
    have hz_ac := hx_ac.sub hy_ac
    have hbound : ∀ᵐ u ∂(volume.restrict (Ioc t τ)),
        (1 + p.α) * ((p.xm - a) / 2) ≤ x' u - y' u := by
      have hsub := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ici_of_nonneg τ ht) hode
      have hmem := ae_restrict_mem (μ := volume) (s := Ioc t τ) measurableSet_Ioc
      filter_upwards [hsub, hmem] with u hu hI
      have hdu : dist u t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hI.1)]; linarith [hI.2, hτ.2]
      have hxd := hdist u (ht.trans hI.1.le) hdu
      rw [Real.dist_eq, abs_lt] at hxd
      have hxu : (sol u).1 ≤ (a + p.xm) / 2 := by linarith [hxd.2]
      have hzb := (z_deriv_bounds hu.1 hu.2).1
      nlinarith [p.one_add_α_pos]
    have hge := hz_ac.const_mul_le_sub ht hτ.1.le hbound
    have hdiff_pos : 0 < τ - t := sub_pos.mpr hτ.1
    have hpos_rate : 0 < (1 + p.α) * ((p.xm - a) / 2) := mul_pos p.one_add_α_pos hgap
    have hprod_pos : 0 < (1 + p.α) * ((p.xm - a) / 2) * (τ - t) := mul_pos hpos_rate hdiff_pos
    linarith [hzt]
  have ht1_pos : (sol (t + δ / 2)).2 < (sol (t + δ / 2)).1 :=
    hpos_init (t + δ / 2) ⟨by linarith, le_rfl⟩
  rcases upper_hit hadm (by linarith : 0 ≤ t + δ / 2) ht1_pos with ⟨s, ht1_lt, hzs, hpos_rest, _⟩
  have ht_lt_s : t < s := by linarith
  have hpos_all : ∀ τ ∈ Ioo t s, (sol τ).2 < (sol τ).1 := by
    intro τ hτ
    by_cases hle : τ ≤ t + δ / 2
    · exact hpos_init τ ⟨hτ.1, hle⟩
    · push Not at hle
      exact hpos_rest τ ⟨hle.le, hτ.2⟩
  have hleg := upper_leg_on_Icc hadm ht ht_lt_s hpos_all
  have ha_lt1 : a < 1 := ha.2.trans p.xm_lt_one
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
  have hleg_s := hleg s ⟨ht_lt_s.le, le_rfl⟩
  have hH_s := HPlus_const_of_upper ha_lt1 hleg_s.1 hleg_s.2
  have ha_lt_xs : a < (sol s).1 := by
    have hexp_lt : Real.exp (-(s - t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith [hleg_s.1]
  have hg_eq : gPlus p (sol s).1 = gPlus p a := by
    calc gPlus p (sol s).1 = HPlus p (sol s).1 (sol s).1 := gPlus_eq_HPlus p _
      _ = HPlus p (sol s).1 (sol s).2 := by rw [hzs]
      _ = HPlus p a (sol t).2 := hH_s.2
      _ = HPlus p a a := by rw [← hzt]
      _ = gPlus p a := (gPlus_eq_HPlus p a).symm
  have hxs_gt_xp : p.xp < (sol s).1 := by
    by_contra hle; push Not at hle
    have hmono := gPlus_strictMonoOn p ⟨ha.1, ha_lt_xs.le.trans hle⟩
      ⟨(admissible_x_mem_Icc hadm (ht.trans ht_lt_s.le)).1, hle⟩ ha_lt_xs
    linarith
  have hxs_eq : (sol s).1 = F p a :=
    F_unique p ⟨ha.1, ha.2.le⟩ ⟨hxs_gt_xp.le, hH_s.1⟩ hg_eq
  have hdt : s - t = Real.log ((1 - a) / (1 - F p a)) := by
    have h1Fa_pos : 0 < 1 - F p a := sub_pos.mpr (F_mem p ⟨ha.1, ha.2.le⟩).2
    have hdiv : (1 - a) / (1 - F p a) = Real.exp (s - t) := by
      have h1 : 1 - F p a = (1 - a) * Real.exp (-(s - t)) := by rw [← hxs_eq]; exact hleg_s.1
      rw [h1, Real.exp_neg]
      field_simp [h1a_pos.ne', (Real.exp_pos (s - t)).ne']
    rw [hdiv, Real.log_exp]
  refine ⟨s, ht_lt_s, hzs, hxs_eq, hdt, fun τ hτ => ?_⟩
  have hleg_τ := hleg τ hτ
  have hH_τ := HPlus_const_of_upper ha_lt1 hleg_τ.1 hleg_τ.2
  have hexp_le1 : Real.exp (-(τ - t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
  have hexp_ge : Real.exp (-(s - t)) ≤ Real.exp (-(τ - t)) := Real.exp_le_exp.mpr (by linarith [hτ.2])
  have hx_ge : a ≤ (sol τ).1 := by nlinarith [hleg_τ.1]
  have hx_le : (sol τ).1 ≤ F p a := by
    have h1 : 1 - F p a ≤ 1 - (sol τ).1 := by
      rw [← hxs_eq, hleg_s.1, hleg_τ.1]
      exact mul_le_mul_of_nonneg_left hexp_ge h1a_pos.le
    linarith
  refine ⟨⟨hx_ge, hx_le⟩, ?_⟩
  rw [hH_τ.2, ← hzt, ← gPlus_eq_HPlus]

private structure CrossingNode (p : Params) (sol : ℝ → ℝ × ℝ) where
  t : ℝ
  ht : 0 ≤ t
  hz : (sol t).1 = (sol t).2
  ha : (sol t).1 ∈ Ico 0 p.xm

private lemma exists_initial_node {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) (hne : sol 0 ≠ (p.k, p.k)) :
    Nonempty (CrossingNode p sol) := by
  rcases exists_ne_diag hadm hne with ⟨t₁, ht₁, hneq⟩
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · rcases lower_hit hadm ht₁ hlt with ⟨t₀, ht₁₀, hzt₀, _, ha₀⟩
    exact ⟨⟨t₀, ht₁.trans ht₁₀.le, hzt₀, ha₀⟩⟩
  · rcases upper_hit hadm ht₁ hgt with ⟨t_s, ht₁s, hzs, _, hb⟩
    rcases forced_lower_crossing hadm (ht₁.trans ht₁s.le) hzs hb with ⟨t₀, hst₀, hzt₀, hxt₀, _, _⟩
    have hG := G_mem p ⟨hb.1.le, hb.2⟩
    rw [← hxt₀] at hG
    exact ⟨⟨t₀, (ht₁.trans ht₁s.le).trans hst₀.le, hzt₀, ⟨hG.1.le, hG.2⟩⟩⟩

private structure CrossingSeq (p : Params) (sol : ℝ → ℝ × ℝ) where
  a₀ : ℝ
  ha₀ : a₀ ∈ Ico 0 p.xm
  t : ℕ → ℝ
  s : ℕ → ℝ
  ht₀ : 0 ≤ t 0
  t_lt_s : ∀ n, t n < s n
  s_lt_t : ∀ n, s n < t (n + 1)
  sol_t : ∀ n, sol (t n) = ((P p)^[n] a₀, (P p)^[n] a₀)
  sol_s : ∀ n, sol (s n) = (F p ((P p)^[n] a₀), F p ((P p)^[n] a₀))
  dt_upper : ∀ n, s n - t n = Real.log ((1 - (P p)^[n] a₀) / (1 - F p ((P p)^[n] a₀)))
  dt_lower : ∀ n, t (n + 1) - s n = Real.log (F p ((P p)^[n] a₀) / (P p)^[n + 1] a₀)
  upper_leg : ∀ n, ∀ τ ∈ Icc (t n) (s n),
    (sol τ).1 ∈ Icc ((P p)^[n] a₀) (F p ((P p)^[n] a₀)) ∧
    HPlus p (sol τ).1 (sol τ).2 = gPlus p ((P p)^[n] a₀)
  lower_leg : ∀ n, ∀ τ ∈ Icc (s n) (t (n + 1)),
    (sol τ).1 ∈ Icc ((P p)^[n + 1] a₀) (F p ((P p)^[n] a₀)) ∧
    HMinus p (sol τ).1 (sol τ).2 = gMinus p (F p ((P p)^[n] a₀))

private lemma exists_crossing_seq {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) (hne : sol 0 ≠ (p.k, p.k)) :
    Nonempty (CrossingSeq p sol) := by
  rcases exists_initial_node hadm hne with ⟨node0⟩
  let nextStep : ∀ (nd : CrossingNode p sol),
      {q : ℝ × CrossingNode p sol //
        nd.t < q.1 ∧ q.1 < q.2.t ∧
        (sol q.1).1 = (sol q.1).2 ∧
        (sol q.1).1 = F p (sol nd.t).1 ∧
        (sol q.2.t).1 = P p (sol nd.t).1 ∧
        q.1 - nd.t = Real.log ((1 - (sol nd.t).1) / (1 - F p (sol nd.t).1)) ∧
        q.2.t - q.1 = Real.log (F p (sol nd.t).1 / P p (sol nd.t).1) ∧
        (∀ τ ∈ Icc nd.t q.1,
          (sol τ).1 ∈ Icc (sol nd.t).1 (F p (sol nd.t).1) ∧
          HPlus p (sol τ).1 (sol τ).2 = gPlus p (sol nd.t).1) ∧
        (∀ τ ∈ Icc q.1 q.2.t,
          (sol τ).1 ∈ Icc (P p (sol nd.t).1) (F p (sol nd.t).1) ∧
          HMinus p (sol τ).1 (sol τ).2 = gMinus p (F p (sol nd.t).1))} := by
    intro nd
    have hup := forced_upper_crossing hadm nd.ht nd.hz nd.ha
    let s := Classical.choose hup
    have hs := Classical.choose_spec hup
    have hFs : (sol s).1 ∈ Ioc p.xp 1 := by
      have hF := F_mem p ⟨nd.ha.1, nd.ha.2.le⟩
      rw [hs.2.2.1]; exact ⟨hF.1, hF.2.le⟩
    have hlo := forced_lower_crossing hadm (nd.ht.trans hs.1.le) hs.2.1 hFs
    let t' := Classical.choose hlo
    have ht' := Classical.choose_spec hlo
    have hGt' : (sol t').1 ∈ Ico 0 p.xm := by
      have hG := G_mem p ⟨hFs.1.le, hFs.2⟩
      rw [ht'.2.2.1]; exact ⟨hG.1.le, hG.2⟩
    let nd' : CrossingNode p sol := ⟨t', (nd.ht.trans hs.1.le).trans ht'.1.le, ht'.2.1, hGt'⟩
    have hPeq : (sol nd'.t).1 = P p (sol nd.t).1 := by
      dsimp only [nd', P]; rw [ht'.2.2.1, hs.2.2.1]
    refine ⟨(s, nd'), hs.1, ht'.1, hs.2.1, hs.2.2.1, hPeq, hs.2.2.2.1, ?_, hs.2.2.2.2, ?_⟩
    · dsimp only [nd', P]; rw [ht'.2.2.2.1, hs.2.2.1]
    · intro τ hτ
      have h := ht'.2.2.2.2 τ hτ
      rw [hs.2.2.1] at h
      exact h
  let nodes : ℕ → CrossingNode p sol := Nat.rec node0 (fun _ nd => (nextStep nd).val.2)
  let sSeq : ℕ → ℝ := fun n => (nextStep (nodes n)).val.1
  let tSeq : ℕ → ℝ := fun n => (nodes n).t
  have hiter : ∀ n, (sol (tSeq n)).1 = (P p)^[n] (sol node0.t).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hspec := (nextStep (nodes n)).property
      have heq : (sol (tSeq (n + 1))).1 = P p (sol (tSeq n)).1 := hspec.2.2.2.2.1
      rw [heq, ih, Function.iterate_succ_apply']
  refine ⟨{
    a₀ := (sol node0.t).1
    ha₀ := node0.ha
    t := tSeq
    s := sSeq
    ht₀ := node0.ht
    t_lt_s := fun n => (nextStep (nodes n)).property.1
    s_lt_t := fun n => (nextStep (nodes n)).property.2.1
    sol_t := fun n => Prod.ext (hiter n) ((nodes n).hz.symm.trans (hiter n))
    sol_s := fun n => by
      have hspec := (nextStep (nodes n)).property
      have h1 : (sol (sSeq n)).1 = F p ((P p)^[n] (sol node0.t).1) := by
        rw [hspec.2.2.2.1, hiter n]
      exact Prod.ext h1 (hspec.2.2.1.symm.trans h1)
    dt_upper := fun n => by
      calc sSeq n - tSeq n
          = Real.log ((1 - (sol (tSeq n)).1) / (1 - F p (sol (tSeq n)).1)) :=
            (nextStep (nodes n)).property.2.2.2.2.2.1
        _ = Real.log ((1 - (P p)^[n] (sol node0.t).1) / (1 - F p ((P p)^[n] (sol node0.t).1))) := by
            rw [hiter n]
    dt_lower := fun n => by
      calc tSeq (n + 1) - sSeq n
          = Real.log (F p (sol (tSeq n)).1 / P p (sol (tSeq n)).1) :=
            (nextStep (nodes n)).property.2.2.2.2.2.2.1
        _ = Real.log (F p ((P p)^[n] (sol node0.t).1) / (P p)^[n + 1] (sol node0.t).1) := by
            rw [hiter n, ← Function.iterate_succ_apply' (P p) n (sol node0.t).1]
    upper_leg := fun n τ hτ => by
      have h := (nextStep (nodes n)).property.2.2.2.2.2.2.2.1 τ hτ
      have h1 : (sol (tSeq n)).1 = (P p)^[n] (sol node0.t).1 := hiter n
      exact ⟨by rw [← h1]; exact h.1, by rw [← h1]; exact h.2⟩
    lower_leg := fun n τ hτ => by
      have h := (nextStep (nodes n)).property.2.2.2.2.2.2.2.2 τ hτ
      have h1 : P p (sol (tSeq n)).1 = (P p)^[n + 1] (sol node0.t).1 := by
        rw [hiter n, ← Function.iterate_succ_apply' (P p) n (sol node0.t).1]
      exact ⟨by rw [← h1, ← hiter n]; exact h.1, by rw [← hiter n]; exact h.2⟩
  }⟩

/-! ### 7. Lemma 5: Unique Fixed Point of `P` and Global Monotone Convergence -/

private def hAux (u : ℝ) : ℝ := u * (Real.exp (2 * u) + 1) / (Real.exp (2 * u) - 1)

private def Psi (k Δ : ℝ) : ℝ :=
  (1 - k) * hAux (Δ / (2 * (1 - k))) + k * hAux (Δ / (2 * k))

private lemma q_pos {w : ℝ} (hw : 0 < w) : 0 < Real.exp w - Real.exp (-w) - 2 * w := by
  let q : ℝ → ℝ := fun t => Real.exp t - Real.exp (-t) - 2 * t
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (Real.exp t + Real.exp (-t) - 2) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    have h3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hmono : StrictMonoOn q (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hq_deriv t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hq_deriv t).deriv]
    have hsq : Real.exp t + Real.exp (-t) - 2 = (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := by
      have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    rw [hsq]
    have hlt : Real.exp (-(t / 2)) < Real.exp (t / 2) :=
      Real.exp_lt_exp.mpr (by linarith [mem_Ioi.mp ht])
    exact sq_pos_of_pos (sub_pos.mpr hlt)
  have h0 : q 0 = 0 := by dsimp [q]; simp
  rw [← h0]
  exact hmono (mem_Ici.mpr le_rfl) hw.le hw

private lemma hAux_strictMonoOn : StrictMonoOn hAux (Ioi 0) := by
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt hAux
        (((Real.exp (2 * u) + 1) * (Real.exp (2 * u) - 1) - 4 * u * Real.exp (2 * u)) /
          (Real.exp (2 * u) - 1) ^ 2) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hexp_gt1 : 1 < Real.exp (2 * u) := Real.one_lt_exp_iff.mpr (by linarith)
    have hden_ne : Real.exp (2 * u) - 1 ≠ 0 := by linarith
    have he : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (2 * Real.exp (2 * u)) u := by
      have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
        simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
      exact h2t.exp.congr_deriv (mul_comm _ _)
    have hnum : HasDerivAt (fun t : ℝ => t * (Real.exp (2 * t) + 1))
        (1 * (Real.exp (2 * u) + 1) + u * (2 * Real.exp (2 * u))) u :=
      (hasDerivAt_id' u).mul (he.add_const 1)
    have hden : HasDerivAt (fun t : ℝ => Real.exp (2 * t) - 1) (2 * Real.exp (2 * u)) u :=
      he.sub_const 1
    have hq := hnum.div hden hden_ne
    exact hq.congr_deriv (by ring)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Ioi] at hu
  have hu_pos : 0 < u := hu
  rw [(hderiv u hu).deriv]
  have hexp_pos : 0 < Real.exp (2 * u) := Real.exp_pos _
  have hden_pos : 0 < (Real.exp (2 * u) - 1) ^ 2 := by
    have : 1 < Real.exp (2 * u) := Real.one_lt_exp_iff.mpr (by linarith)
    exact sq_pos_of_pos (sub_pos.mpr this)
  have hnum_eq :
      (Real.exp (2 * u) + 1) * (Real.exp (2 * u) - 1) - 4 * u * Real.exp (2 * u) =
        Real.exp (2 * u) * (Real.exp (2 * u) - Real.exp (-(2 * u)) - 2 * (2 * u)) := by
    have h1 : Real.exp (2 * u) * Real.exp (-(2 * u)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  rw [hnum_eq]
  exact div_pos (mul_pos hexp_pos (q_pos (by linarith))) hden_pos

private lemma Psi_strictMonoOn {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    StrictMonoOn (Psi k) (Ioi 0) := by
  intro Δ₁ hΔ₁ Δ₂ hΔ₂ hlt
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have h21k : 0 < 2 * (1 - k) := by linarith
  have h2k : 0 < 2 * k := by linarith
  have h1 : hAux (Δ₁ / (2 * (1 - k))) < hAux (Δ₂ / (2 * (1 - k))) :=
    hAux_strictMonoOn (div_pos hΔ₁ h21k) (div_pos hΔ₂ h21k)
      (div_lt_div_of_pos_right hlt h21k)
  have h2 : hAux (Δ₁ / (2 * k)) < hAux (Δ₂ / (2 * k)) :=
    hAux_strictMonoOn (div_pos hΔ₁ h2k) (div_pos hΔ₂ h2k)
      (div_lt_div_of_pos_right hlt h2k)
  unfold Psi
  nlinarith

private lemma exists_fixed_point (p : Params) : ∃ a ∈ Ioo 0 p.xm, P p a = a := by
  let f : ℝ → ℝ := fun a => P p a - a
  have hf_cont : ContinuousOn f (Icc 0 p.xm) := (P_continuousOn p).sub continuousOn_id
  have hf0 : 0 < f 0 := by
    dsimp [f]
    have h := (P_mem p ⟨le_rfl, p.xm_pos.le⟩).1
    linarith
  have hfxm : f p.xm < 0 := by
    dsimp [f]
    have h := (P_mem p ⟨p.xm_pos.le, le_rfl⟩).2
    linarith
  have hivt := intermediate_value_Icc' p.xm_pos.le hf_cont
  rcases hivt ⟨hfxm.le, hf0.le⟩ with ⟨a, ha_Icc, hfa⟩
  have hPa : P p a = a := by dsimp [f] at hfa; linarith
  have ha_mem : a ∈ Ioo 0 p.xm := by rw [← hPa]; exact P_mem p ha_Icc
  exact ⟨a, ha_mem, hPa⟩

private lemma fixed_point_psi_eq (p : Params) {a : ℝ} (ha : a ∈ Icc 0 p.xm) (hfix : P p a = a) :
    let b := F p a
    let Δ := (1 + p.α) / p.α * (b - a)
    0 < Δ ∧ Psi p.k Δ = 1 + 1 / p.α ∧
      a = (Real.exp (Δ / (1 - p.k)) - 1) /
        (Real.exp (Δ / (1 - p.k)) * Real.exp (Δ / p.k) - 1) := by
  set b := F p a
  set Δ := (1 + p.α) / p.α * (b - a)
  have ha_Ioo : a ∈ Ioo 0 p.xm := by rw [← hfix]; exact P_mem p ha
  have hb_Ioo : b ∈ Ioo p.xp 1 := F_mem p ha
  have hba_pos : 0 < b - a := by linarith [ha_Ioo.2, p.xm_lt_xp, hb_Ioo.1]
  have hΔ_pos : 0 < Δ := mul_pos (div_pos p.one_add_α_pos p.α_pos) hba_pos
  have h1a_pos : 0 < 1 - a := by linarith [ha_Ioo.2, p.xm_lt_one]
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb_Ioo.2
  have hg_plus : gPlus p b = gPlus p a := gPlus_F p ha
  have hg_minus : gMinus p a = gMinus p b := by
    have hGb : G p b = a := hfix
    rw [← hGb]
    exact gMinus_G p ⟨hb_Ioo.1.le, hb_Ioo.2.le⟩
  have hlog1 : Real.log ((1 - a) / (1 - b)) = Δ / (1 - p.k) := by
    rw [Real.log_div h1a_pos.ne' h1b_pos.ne']
    unfold gPlus at hg_plus
    have hα : p.α ≠ 0 := p.α_pos.ne'
    have h1k : 1 - p.k ≠ 0 := p.one_sub_k_pos.ne'
    dsimp only [Δ]
    field_simp [hα, h1k]
    linarith
  have hlog2 : Real.log (b / a) = Δ / p.k := by
    rw [Real.log_div (p.xp_pos.trans hb_Ioo.1).ne' ha_Ioo.1.ne']
    unfold gMinus at hg_minus
    have hα : p.α ≠ 0 := p.α_pos.ne'
    have hk : p.k ≠ 0 := p.hk0.ne'
    dsimp only [Δ]
    field_simp [hα, hk]
    linarith
  set E₁ := Real.exp (Δ / (1 - p.k))
  set E₂ := Real.exp (Δ / p.k)
  have hE₁ : (1 - a) / (1 - b) = E₁ := by
    dsimp only [E₁]; rw [← hlog1, Real.exp_log (div_pos h1a_pos h1b_pos)]
  have hE₂ : b / a = E₂ := by
    dsimp only [E₂]; rw [← hlog2, Real.exp_log (div_pos (p.xp_pos.trans hb_Ioo.1) ha_Ioo.1)]
  have hE₁_gt1 : 1 < E₁ := Real.one_lt_exp_iff.mpr (div_pos hΔ_pos p.one_sub_k_pos)
  have hE₂_gt1 : 1 < E₂ := Real.one_lt_exp_iff.mpr (div_pos hΔ_pos p.hk0)
  have hE12_gt1 : 1 < E₁ * E₂ := by nlinarith
  have h1a_eq : 1 - a = E₁ * (1 - b) := by
    have := (div_eq_iff h1b_pos.ne').mp hE₁; linarith
  have hb_eq : b = E₂ * a := (div_eq_iff ha_Ioo.1.ne').mp hE₂
  have ha_eq : a = (E₁ - 1) / (E₁ * E₂ - 1) := by
    have hden : E₁ * E₂ - 1 ≠ 0 := by linarith
    rw [eq_div_iff hden]
    nlinarith [h1a_eq, hb_eq]
  have hba_eq : b - a = (E₁ - 1) * (E₂ - 1) / (E₁ * E₂ - 1) := by
    rw [hb_eq, ha_eq]
    have hden : E₁ * E₂ - 1 ≠ 0 := by linarith
    field_simp [hden]
  have hpsi : Psi p.k Δ = 1 + 1 / p.α := by
    unfold Psi hAux
    have h2u1 : 2 * (Δ / (2 * (1 - p.k))) = Δ / (1 - p.k) := by
      have h1k : 1 - p.k ≠ 0 := p.one_sub_k_pos.ne'
      field_simp [h1k]
    have h2u2 : 2 * (Δ / (2 * p.k)) = Δ / p.k := by
      have hk : p.k ≠ 0 := p.hk0.ne'
      field_simp [hk]
    rw [h2u1, h2u2]
    change (1 - p.k) * (Δ / (2 * (1 - p.k)) * (E₁ + 1) / (E₁ - 1)) +
      p.k * (Δ / (2 * p.k) * (E₂ + 1) / (E₂ - 1)) = 1 + 1 / p.α
    have h1 : (1 - p.k) * (Δ / (2 * (1 - p.k)) * (E₁ + 1) / (E₁ - 1)) +
        p.k * (Δ / (2 * p.k) * (E₂ + 1) / (E₂ - 1)) =
        Δ * ((E₁ * E₂ - 1) / ((E₁ - 1) * (E₂ - 1))) := by
      have h1k : 1 - p.k ≠ 0 := p.one_sub_k_pos.ne'
      have hk : p.k ≠ 0 := p.hk0.ne'
      have hE1 : E₁ - 1 ≠ 0 := by linarith
      have hE2 : E₂ - 1 ≠ 0 := by linarith
      field_simp [h1k, hk, hE1, hE2]
      ring
    rw [h1]
    have hE1 : E₁ - 1 ≠ 0 := by linarith
    have hE2 : E₂ - 1 ≠ 0 := by linarith
    have hE12 : E₁ * E₂ - 1 ≠ 0 := by linarith
    have hα : p.α ≠ 0 := p.α_pos.ne'
    have hΔ_eq : Δ = (1 + p.α) / p.α * ((E₁ - 1) * (E₂ - 1) / (E₁ * E₂ - 1)) := by
      dsimp only [Δ]; rw [hba_eq]
    rw [hΔ_eq]
    field_simp [hE1, hE2, hE12, hα]
    ring
  exact ⟨hΔ_pos, hpsi, ha_eq⟩

private def aStar (p : Params) : ℝ := Classical.choose (exists_fixed_point p)
private def bStar (p : Params) : ℝ := F p (aStar p)

private lemma aStar_mem (p : Params) : aStar p ∈ Ioo 0 p.xm :=
  (Classical.choose_spec (exists_fixed_point p)).1

private lemma P_aStar (p : Params) : P p (aStar p) = aStar p :=
  (Classical.choose_spec (exists_fixed_point p)).2

private lemma bStar_mem (p : Params) : bStar p ∈ Ioo p.xp 1 :=
  F_mem p ⟨(aStar_mem p).1.le, (aStar_mem p).2.le⟩

private lemma G_bStar (p : Params) : G p (bStar p) = aStar p := P_aStar p

private lemma gPlus_bStar (p : Params) : gPlus p (bStar p) = gPlus p (aStar p) :=
  gPlus_F p ⟨(aStar_mem p).1.le, (aStar_mem p).2.le⟩

private lemma gMinus_aStar (p : Params) : gMinus p (aStar p) = gMinus p (bStar p) := by
  have hb := bStar_mem p
  rw [← G_bStar p]
  exact gMinus_G p ⟨hb.1.le, hb.2.le⟩

private lemma aStar_lt_bStar (p : Params) : aStar p < bStar p :=
  (aStar_mem p).2.trans (p.xm_lt_xp.trans (bStar_mem p).1)

private lemma fixed_point_unique (p : Params) {a : ℝ} (ha : a ∈ Icc 0 p.xm) (hfix : P p a = a) :
    a = aStar p := by
  have h1 := fixed_point_psi_eq p ha hfix
  have haS := aStar_mem p
  have h2 := fixed_point_psi_eq p ⟨haS.1.le, haS.2.le⟩ (P_aStar p)
  have hΔeq : (1 + p.α) / p.α * (F p a - a) = (1 + p.α) / p.α * (F p (aStar p) - aStar p) :=
    (Psi_strictMonoOn p.hk0 p.hk1).injOn h1.1 h2.1 (h1.2.1.trans h2.2.1.symm)
  rw [h1.2.2, h2.2.2, hΔeq]

private lemma lt_P_of_lt_aStar (p : Params) {a : ℝ} (ha : a ∈ Ico 0 (aStar p)) : a < P p a := by
  by_contra hle; push Not at hle
  let f : ℝ → ℝ := fun x => P p x - x
  have ha_xm : a ≤ p.xm := ha.2.le.trans (aStar_mem p).2.le
  have hf_cont : ContinuousOn f (Icc 0 a) :=
    ((P_continuousOn p).sub continuousOn_id).mono (Icc_subset_Icc le_rfl ha_xm)
  have hf0 : 0 < f 0 := by dsimp [f]; linarith [(P_mem p ⟨le_rfl, p.xm_pos.le⟩).1]
  have hfa : f a ≤ 0 := by dsimp [f]; linarith
  rcases intermediate_value_Icc' ha.1 hf_cont ⟨hfa, hf0.le⟩ with ⟨c, hc_Icc, hfc⟩
  have hc_fix : P p c = c := by dsimp [f] at hfc; linarith
  have hc_eq : c = aStar p := fixed_point_unique p ⟨hc_Icc.1, hc_Icc.2.trans ha_xm⟩ hc_fix
  linarith [hc_Icc.2, ha.2]

private lemma P_lt_of_aStar_lt (p : Params) {a : ℝ} (ha : a ∈ Ioc (aStar p) p.xm) : P p a < a := by
  by_contra hge; push Not at hge
  let f : ℝ → ℝ := fun x => P p x - x
  have ha_0 : 0 ≤ a := (aStar_mem p).1.le.trans ha.1.le
  have hf_cont : ContinuousOn f (Icc a p.xm) :=
    ((P_continuousOn p).sub continuousOn_id).mono (Icc_subset_Icc ha_0 le_rfl)
  have hfxm : f p.xm < 0 := by dsimp [f]; linarith [(P_mem p ⟨p.xm_pos.le, le_rfl⟩).2]
  have hfa : 0 ≤ f a := by dsimp [f]; linarith
  rcases intermediate_value_Icc' ha.2 hf_cont ⟨hfxm.le, hfa⟩ with ⟨c, hc_Icc, hfc⟩
  have hc_fix : P p c = c := by dsimp [f] at hfc; linarith
  have hc_eq : c = aStar p := fixed_point_unique p ⟨ha_0.trans hc_Icc.1, hc_Icc.2⟩ hc_fix
  linarith [hc_Icc.1, ha.1]

/-- Lemma 5: Global monotone convergence of iterates `P^[n](a₀) → a*`. -/
private lemma iterate_P_tendsto (p : Params) {a₀ : ℝ} (ha₀ : a₀ ∈ Icc 0 p.xm) :
    Tendsto (fun n => (P p)^[n] a₀) atTop (nhds (aStar p)) := by
  have hmem : ∀ n, (P p)^[n] a₀ ∈ Icc 0 p.xm := by
    intro n
    induction n with
    | zero => exact ha₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := P_mem p ih
      exact ⟨h.1.le, h.2.le⟩
  rcases lt_trichotomy a₀ (aStar p) with hlt | rfl | hgt
  · have hlt_all : ∀ n, (P p)^[n] a₀ < aStar p := by
      intro n
      induction n with
      | zero => exact hlt
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← P_aStar p]
        exact P_strictMonoOn p (hmem n) ⟨(aStar_mem p).1.le, (aStar_mem p).2.le⟩ ih
    have hmono : Monotone (fun n => (P p)^[n] a₀) :=
      monotone_nat_of_le_succ fun n => by
        rw [Function.iterate_succ_apply']
        exact (lt_P_of_lt_aStar p ⟨(hmem n).1, hlt_all n⟩).le
    have hbdd : BddAbove (range fun n => (P p)^[n] a₀) :=
      ⟨aStar p, by rintro _ ⟨n, rfl⟩; exact (hlt_all n).le⟩
    have htend : Tendsto (fun n => (P p)^[n] a₀) atTop (nhds (⨆ n, (P p)^[n] a₀)) :=
      tendsto_atTop_ciSup hmono hbdd
    set L := ⨆ n, (P p)^[n] a₀
    have hL_mem : L ∈ Icc 0 p.xm := by
      refine ⟨(hmem 0).1.trans (le_ciSup hbdd 0), ?_⟩
      exact (ciSup_le fun n => (hlt_all n).le).trans (aStar_mem p).2.le
    have hP_tend : Tendsto (fun n => P p ((P p)^[n] a₀)) atTop (nhds (P p L)) :=
      ((P_continuousOn p).continuousWithinAt hL_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hmem))
    have hshift : Tendsto (fun n => P p ((P p)^[n] a₀)) atTop (nhds L) := by
      have h := htend.comp (tendsto_add_atTop_nat 1)
      have heq : ((fun n => (P p)^[n] a₀) ∘ fun n => n + 1) = fun n => P p ((P p)^[n] a₀) := by
        ext n; exact Function.iterate_succ_apply' (P p) n a₀
      rwa [heq] at h
    have hPL : P p L = L := tendsto_nhds_unique hP_tend hshift
    rw [fixed_point_unique p hL_mem hPL] at htend
    exact htend
  · have hconst : (fun n => (P p)^[n] (aStar p)) = fun _ => aStar p := by
      ext n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, P_aStar p]
    rw [hconst]
    exact tendsto_const_nhds
  · have hgt_all : ∀ n, aStar p < (P p)^[n] a₀ := by
      intro n
      induction n with
      | zero => exact hgt
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← P_aStar p]
        exact P_strictMonoOn p ⟨(aStar_mem p).1.le, (aStar_mem p).2.le⟩ (hmem n) ih
    have hanti : Antitone (fun n => (P p)^[n] a₀) :=
      antitone_nat_of_succ_le fun n => by
        rw [Function.iterate_succ_apply']
        exact (P_lt_of_aStar_lt p ⟨hgt_all n, (hmem n).2⟩).le
    have hbdd : BddBelow (range fun n => (P p)^[n] a₀) :=
      ⟨aStar p, by rintro _ ⟨n, rfl⟩; exact (hgt_all n).le⟩
    have htend : Tendsto (fun n => (P p)^[n] a₀) atTop (nhds (⨅ n, (P p)^[n] a₀)) :=
      tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ n, (P p)^[n] a₀
    have hL_mem : L ∈ Icc 0 p.xm := by
      refine ⟨(aStar_mem p).1.le.trans (le_ciInf fun n => (hgt_all n).le), ?_⟩
      exact (ciInf_le hbdd 0).trans (hmem 0).2
    have hP_tend : Tendsto (fun n => P p ((P p)^[n] a₀)) atTop (nhds (P p L)) :=
      ((P_continuousOn p).continuousWithinAt hL_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hmem))
    have hshift : Tendsto (fun n => P p ((P p)^[n] a₀)) atTop (nhds L) := by
      have h := htend.comp (tendsto_add_atTop_nat 1)
      have heq : ((fun n => (P p)^[n] a₀) ∘ fun n => n + 1) = fun n => P p ((P p)^[n] a₀) := by
        ext n; exact Function.iterate_succ_apply' (P p) n a₀
      rwa [heq] at h
    have hPL : P p L = L := tendsto_nhds_unique hP_tend hshift
    rw [fixed_point_unique p hL_mem hPL] at htend
    exact htend

private lemma iterate_F_tendsto (p : Params) {a₀ : ℝ} (ha₀ : a₀ ∈ Icc 0 p.xm) :
    Tendsto (fun n => F p ((P p)^[n] a₀)) atTop (nhds (bStar p)) := by
  have hmem : ∀ n, (P p)^[n] a₀ ∈ Icc 0 p.xm := by
    intro n
    induction n with
    | zero => exact ha₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := P_mem p ih
      exact ⟨h.1.le, h.2.le⟩
  have haS := aStar_mem p
  exact ((F_continuousOn p).continuousWithinAt ⟨haS.1.le, haS.2.le⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (iterate_P_tendsto p ha₀)
      (Eventually.of_forall hmem))

/-! ### 8. Lemma 6: Explicit Periodic Solution `solStar`, Cycle Set `Gamma`, and `omegaLimit = Gamma` -/

private def modT (T t : ℝ) : ℝ := Int.fract (t / T) * T

private lemma modT_nonneg {T : ℝ} (hT : 0 < T) (t : ℝ) : 0 ≤ modT T t :=
  mul_nonneg (Int.fract_nonneg _) hT.le

private lemma modT_lt {T : ℝ} (hT : 0 < T) (t : ℝ) : modT T t < T := by
  unfold modT
  calc Int.fract (t / T) * T < 1 * T := mul_lt_mul_of_pos_right (Int.fract_lt_one _) hT
    _ = T := one_mul T

private lemma modT_add {T : ℝ} (hT : 0 < T) (t : ℝ) : modT T (t + T) = modT T t := by
  unfold modT
  rw [add_div, div_self hT.ne', Int.fract_add_one]

private lemma modT_eq_self {T t : ℝ} (hT : 0 < T) (h0 : 0 ≤ t) (ht : t < T) : modT T t = t := by
  unfold modT
  have hfr : Int.fract (t / T) = t / T :=
    Int.fract_eq_self.mpr ⟨div_nonneg h0 hT.le, (div_lt_one hT).mpr ht⟩
  rw [hfr, div_mul_cancel₀ _ hT.ne']

private lemma modT_nat_mul_add {T : ℝ} (hT : 0 < T) (n : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ < T) :
    modT T ((n : ℝ) * T + τ) = τ := by
  unfold modT
  have hdiv : ((n : ℝ) * T + τ) / T = τ / T + (n : ℤ) := by
    push_cast; field_simp [hT.ne']; ring
  rw [hdiv, Int.fract_add_intCast]
  have hfr : Int.fract (τ / T) = τ / T :=
    Int.fract_eq_self.mpr ⟨div_nonneg h0 hT.le, (div_lt_one hT).mpr hτ⟩
  rw [hfr, div_mul_cancel₀ _ hT.ne']

private lemma modT_nat_mul {T : ℝ} (hT : 0 < T) (n : ℕ) : modT T ((n : ℝ) * T) = 0 := by
  simpa using modT_nat_mul_add hT n le_rfl hT

private lemma periodic_piecewise_isAC {T₁ T : ℝ} (hT₁ : 0 < T₁) (hT₁T : T₁ < T)
    {fa fa' fb fb' : ℝ → ℝ}
    (hfa : ∀ τ, HasDerivAt fa (fa' τ) τ)
    (hfb : ∀ τ, HasDerivAt fb (fb' τ) τ)
    (hfa'_cont : Continuous fa')
    (hfb'_cont : Continuous fb')
    (hmid : fa T₁ = fb T₁)
    (hend : fb T = fa 0) :
    IsACOnIci
      (fun t => if modT T t ≤ T₁ then fa (modT T t) else fb (modT T t))
      (fun t => if modT T t ≤ T₁ then fa' (modT T t) else fb' (modT T t)) := by
  have hT : 0 < T := hT₁.trans hT₁T
  let f : ℝ → ℝ := fun t => if modT T t ≤ T₁ then fa (modT T t) else fb (modT T t)
  let f' : ℝ → ℝ := fun t => if modT T t ≤ T₁ then fa' (modT T t) else fb' (modT T t)
  have hf_nat : ∀ n : ℕ, f ((n : ℝ) * T) = fa 0 := by
    intro n; dsimp only [f]; rw [modT_nat_mul hT n, ite_eq_left hT₁.le]
  have hf_mid : ∀ n : ℕ, f ((n : ℝ) * T + T₁) = fa T₁ := by
    intro n; dsimp only [f]; rw [modT_nat_mul_add hT n hT₁.le hT₁T, ite_eq_left le_rfl]
  have hseg1 : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc ((n : ℝ) * T) ((n : ℝ) * T + T₁) →
      IntervalIntegrable f' volume ((n : ℝ) * T) t ∧
      ∫ u in ((n : ℝ) * T)..t, f' u = f t - f ((n : ℝ) * T) := by
    intro n t ht
    have hshift_cont : Continuous (fun u : ℝ => fa' (u - (n : ℝ) * T)) :=
      hfa'_cont.comp (continuous_id.sub continuous_const)
    have hcongr : ∀ u ∈ Ioc ((n : ℝ) * T) t, f' u = fa' (u - (n : ℝ) * T) := by
      intro u hu
      have h0 : 0 ≤ u - (n : ℝ) * T := by linarith [hu.1]
      have hle : u - (n : ℝ) * T ≤ T₁ := by linarith [hu.2, ht.2]
      have hmod : modT T u = u - (n : ℝ) * T := by
        have hu_eq : u = (n : ℝ) * T + (u - (n : ℝ) * T) := by ring
        conv_lhs => rw [hu_eq]
        exact modT_nat_mul_add hT n h0 (hle.trans_lt hT₁T)
      dsimp only [f']
      rw [hmod, ite_eq_left hle]
    have hii : IntervalIntegrable f' volume ((n : ℝ) * T) t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact hshift_cont.integrableOn_Ioc.congr_fun (fun u hu => (hcongr u hu).symm) measurableSet_Ioc
    refine ⟨hii, ?_⟩
    have hint_eq : ∫ u in ((n : ℝ) * T)..t, f' u = ∫ u in ((n : ℝ) * T)..t, fa' (u - (n : ℝ) * T) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_congr_fun measurableSet_Ioc hcongr
    have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ => fa (v - (n : ℝ) * T)) (fa' (u - (n : ℝ) * T)) u := by
      intro u
      simpa [Function.comp_def] using
        (hfa (u - (n : ℝ) * T)).comp u ((hasDerivAt_id' u).sub_const ((n : ℝ) * T))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (n : ℝ) * T) (b := t)
      (fun u _ => hderiv u) (hshift_cont.intervalIntegrable _ _)
    have hft : f t = fa (t - (n : ℝ) * T) := by
      have h0 : 0 ≤ t - (n : ℝ) * T := by linarith [ht.1]
      have hle : t - (n : ℝ) * T ≤ T₁ := by linarith [ht.2]
      have hmod : modT T t = t - (n : ℝ) * T := by
        have ht_eq : t = (n : ℝ) * T + (t - (n : ℝ) * T) := by ring
        conv_lhs => rw [ht_eq]
        exact modT_nat_mul_add hT n h0 (hle.trans_lt hT₁T)
      dsimp only [f]; rw [hmod, ite_eq_left hle]
    rw [hint_eq, hftc, sub_self, hft, hf_nat n]
  have hseg2 : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc ((n : ℝ) * T + T₁) (((n + 1 : ℕ) : ℝ) * T) →
      IntervalIntegrable f' volume ((n : ℝ) * T + T₁) t ∧
      ∫ u in ((n : ℝ) * T + T₁)..t, f' u = f t - f ((n : ℝ) * T + T₁) := by
    intro n t ht
    have hn1 : (((n + 1 : ℕ) : ℝ) * T) = (n : ℝ) * T + T := by push_cast; ring
    have hshift_cont : Continuous (fun u : ℝ => fb' (u - (n : ℝ) * T)) :=
      hfb'_cont.comp (continuous_id.sub continuous_const)
    have hae : ∀ᵐ u ∂(volume.restrict (Ioc ((n : ℝ) * T + T₁) t)), f' u = fb' (u - (n : ℝ) * T) := by
      have hIoo := ae_mem_Ioo_of_Ioc (a := (n : ℝ) * T + T₁) (b := t) (c := ((n + 1 : ℕ) : ℝ) * T) ht.2
      filter_upwards [hIoo] with u hu
      have hgt : T₁ < u - (n : ℝ) * T := by linarith [hu.1]
      have hlt : u - (n : ℝ) * T < T := by linarith [hu.2, hn1]
      have hmod : modT T u = u - (n : ℝ) * T := by
        have hu_eq : u = (n : ℝ) * T + (u - (n : ℝ) * T) := by ring
        conv_lhs => rw [hu_eq]
        exact modT_nat_mul_add hT n (hT₁.le.trans hgt.le) hlt
      dsimp only [f']
      rw [hmod, ite_eq_right (not_le_of_gt hgt)]
    have hii : IntervalIntegrable f' volume ((n : ℝ) * T + T₁) t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact hshift_cont.integrableOn_Ioc.congr (EventuallyEq.symm hae)
    refine ⟨hii, ?_⟩
    have hint_eq : ∫ u in ((n : ℝ) * T + T₁)..t, f' u =
        ∫ u in ((n : ℝ) * T + T₁)..t, fb' (u - (n : ℝ) * T) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact integral_congr_ae hae
    have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ => fb (v - (n : ℝ) * T)) (fb' (u - (n : ℝ) * T)) u := by
      intro u
      simpa [Function.comp_def] using
        (hfb (u - (n : ℝ) * T)).comp u ((hasDerivAt_id' u).sub_const ((n : ℝ) * T))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (n : ℝ) * T + T₁) (b := t)
      (fun u _ => hderiv u) (hshift_cont.intervalIntegrable _ _)
    have hft : f t = fb (t - (n : ℝ) * T) := by
      rcases ht.2.eq_or_lt with rfl | hlt
      · rw [hf_nat (n + 1), hn1, add_sub_cancel_left, hend]
      · rcases ht.1.eq_or_lt with rfl | hgt
        · rw [hf_mid n, add_sub_cancel_left, hmid]
        · have hgt' : T₁ < t - (n : ℝ) * T := by linarith
          have hlt' : t - (n : ℝ) * T < T := by linarith [hn1]
          have hmod : modT T t = t - (n : ℝ) * T := by
            have ht_eq : t = (n : ℝ) * T + (t - (n : ℝ) * T) := by ring
            conv_lhs => rw [ht_eq]
            exact modT_nat_mul_add hT n (hT₁.le.trans hgt'.le) hlt'
          dsimp only [f]; rw [hmod, ite_eq_right (not_le_of_gt hgt')]
    rw [hint_eq, hftc, add_sub_cancel_left, hft, hf_mid n, hmid]
  have hfull : ∀ n : ℕ,
      IntervalIntegrable f' volume 0 ((n : ℝ) * T) ∧
      ∫ u in (0 : ℝ)..((n : ℝ) * T), f' u = 0 := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have h1 := hseg1 n (t := (n : ℝ) * T + T₁) ⟨by linarith, le_rfl⟩
      have hn1 : (((n + 1 : ℕ) : ℝ) * T) = (n : ℝ) * T + T := by push_cast; ring
      have h2 := hseg2 n (t := ((n + 1 : ℕ) : ℝ) * T) ⟨by linarith [hn1], le_rfl⟩
      have hii_step : IntervalIntegrable f' volume ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T) :=
        h1.1.trans h2.1
      have hii_tot : IntervalIntegrable f' volume 0 (((n + 1 : ℕ) : ℝ) * T) :=
        ih.1.trans hii_step
      refine ⟨hii_tot, ?_⟩
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals ih.1 hii_step
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1
      rw [← hadj1, ih.2, zero_add, ← hadj2, h1.2, h2.2, hf_nat n, hf_nat (n + 1)]
      ring
  have hall_t : ∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable f' volume 0 t ∧ f t = f 0 + ∫ u in (0 : ℝ)..t, f' u := by
    intro t ht
    let n : ℕ := ⌊t / T⌋₊
    have hn_le : (n : ℝ) * T ≤ t := by
      have := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht hT.le)) hT.le
      rwa [div_mul_cancel₀ _ hT.ne'] at this
    have ht_lt : t < ((n + 1 : ℕ) : ℝ) * T := by
      have hlt : t / T < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
      have := mul_lt_mul_of_pos_right hlt hT
      rw [div_mul_cancel₀ _ hT.ne'] at this
      push_cast; linarith
    have hf0 : f 0 = fa 0 := by simpa using hf_nat 0
    by_cases hle : t ≤ (n : ℝ) * T + T₁
    · have h1 := hseg1 n (t := t) ⟨hn_le, hle⟩
      have hii := (hfull n).1.trans h1.1
      refine ⟨hii, ?_⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals (hfull n).1 h1.1
      rw [← hadj, (hfull n).2, zero_add, h1.2, hf0, hf_nat n]
      ring
    · push Not at hle
      have h1 := hseg1 n (t := (n : ℝ) * T + T₁) ⟨by linarith, le_rfl⟩
      have h2 := hseg2 n (t := t) ⟨hle.le, ht_lt.le⟩
      have hii := ((hfull n).1.trans h1.1).trans h2.1
      refine ⟨hii, ?_⟩
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals (hfull n).1 h1.1
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals ((hfull n).1.trans h1.1) h2.1
      rw [← hadj2, ← hadj1, (hfull n).2, zero_add, h1.2, h2.2, hf0, hf_nat n]
      ring
  exact ⟨fun T_b hTb => (hall_t T_b hTb).1, fun _ _ t ht => (hall_t t ht.1).2⟩

private def T₁ (p : Params) : ℝ := Real.log ((1 - aStar p) / (1 - bStar p))
private def T₂ (p : Params) : ℝ := Real.log (bStar p / aStar p)
private def TStar (p : Params) : ℝ := T₁ p + T₂ p

private lemma T₁_pos (p : Params) : 0 < T₁ p := by
  unfold T₁
  have h1b : 0 < 1 - bStar p := sub_pos.mpr (bStar_mem p).2
  have hgt : 1 < (1 - aStar p) / (1 - bStar p) := by
    rw [one_lt_div h1b]; linarith [aStar_lt_bStar p]
  exact Real.log_pos hgt

private lemma T₂_pos (p : Params) : 0 < T₂ p := by
  unfold T₂
  have ha : 0 < aStar p := (aStar_mem p).1
  have hgt : 1 < bStar p / aStar p := by
    rw [one_lt_div ha]; exact aStar_lt_bStar p
  exact Real.log_pos hgt

private lemma TStar_pos (p : Params) : 0 < TStar p := add_pos (T₁_pos p) (T₂_pos p)
private lemma T₁_lt_TStar (p : Params) : T₁ p < TStar p := by unfold TStar; linarith [T₂_pos p]

private def xStarFa (p : Params) (τ : ℝ) : ℝ := 1 - (1 - aStar p) * Real.exp (-τ)
private def xStarFb (p : Params) (τ : ℝ) : ℝ := bStar p * Real.exp (-(τ - T₁ p))
private def yStarFa (p : Params) (τ : ℝ) : ℝ :=
  aStar p + p.α * (1 - p.k) * τ - p.α * (1 - aStar p) * (1 - Real.exp (-τ))
private def yStarFb (p : Params) (τ : ℝ) : ℝ :=
  bStar p - p.α * p.k * (τ - T₁ p) + p.α * bStar p * (1 - Real.exp (-(τ - T₁ p)))

private def xStar (p : Params) (t : ℝ) : ℝ :=
  if modT (TStar p) t ≤ T₁ p then xStarFa p (modT (TStar p) t) else xStarFb p (modT (TStar p) t)

private def yStar (p : Params) (t : ℝ) : ℝ :=
  if modT (TStar p) t ≤ T₁ p then yStarFa p (modT (TStar p) t) else yStarFb p (modT (TStar p) t)

private def xStar' (p : Params) (t : ℝ) : ℝ :=
  if modT (TStar p) t ≤ T₁ p then 1 - xStarFa p (modT (TStar p) t) else -xStarFb p (modT (TStar p) t)

private def solStar (p : Params) (t : ℝ) : ℝ × ℝ := (xStar p t, yStar p t)

private lemma xStarFa_zero (p : Params) : xStarFa p 0 = aStar p := by
  unfold xStarFa; simp

private lemma xStarFa_T₁ (p : Params) : xStarFa p (T₁ p) = bStar p := by
  unfold xStarFa T₁
  have h1a : 0 < 1 - aStar p := by linarith [(aStar_mem p).2, p.xm_lt_one]
  have h1b : 0 < 1 - bStar p := sub_pos.mpr (bStar_mem p).2
  rw [Real.exp_neg, Real.exp_log (div_pos h1a h1b)]
  field_simp [h1a.ne']
  ring

private lemma xStarFb_T₁ (p : Params) : xStarFb p (T₁ p) = bStar p := by
  unfold xStarFb; simp

private lemma xStarFb_TStar (p : Params) : xStarFb p (TStar p) = aStar p := by
  unfold xStarFb TStar T₂
  rw [add_sub_cancel_left]
  have ha : 0 < aStar p := (aStar_mem p).1
  have hb : 0 < bStar p := p.xp_pos.trans (bStar_mem p).1
  rw [Real.exp_neg, Real.exp_log (div_pos hb ha)]
  field_simp [hb.ne']

private lemma yStarFa_zero (p : Params) : yStarFa p 0 = aStar p := by
  unfold yStarFa; simp

private lemma yStarFa_T₁ (p : Params) : yStarFa p (T₁ p) = bStar p := by
  unfold yStarFa T₁
  have h1a : 0 < 1 - aStar p := by linarith [(aStar_mem p).2, p.xm_lt_one]
  have h1b : 0 < 1 - bStar p := sub_pos.mpr (bStar_mem p).2
  rw [Real.exp_neg, Real.exp_log (div_pos h1a h1b), Real.log_div h1a.ne' h1b.ne']
  have hg := gPlus_bStar p
  unfold gPlus at hg
  have h1 : p.α * (1 - aStar p) * (1 - ((1 - aStar p) / (1 - bStar p))⁻¹) = p.α * (bStar p - aStar p) := by
    field_simp [h1a.ne']; ring
  rw [h1]
  linarith

private lemma yStarFb_T₁ (p : Params) : yStarFb p (T₁ p) = bStar p := by
  unfold yStarFb; simp

private lemma yStarFb_TStar (p : Params) : yStarFb p (TStar p) = aStar p := by
  unfold yStarFb TStar T₂
  rw [add_sub_cancel_left]
  have ha : 0 < aStar p := (aStar_mem p).1
  have hb : 0 < bStar p := p.xp_pos.trans (bStar_mem p).1
  rw [Real.exp_neg, Real.exp_log (div_pos hb ha), Real.log_div hb.ne' ha.ne']
  have hg := gMinus_aStar p
  unfold gMinus at hg
  have h1 : p.α * bStar p * (1 - (bStar p / aStar p)⁻¹) = p.α * (bStar p - aStar p) := by
    field_simp [hb.ne']
  rw [h1]
  linarith

private lemma solStar_admissible (p : Params) : Admissible p.s p.r p.k (solStar p) := by
  have hx0_eq : (solStar p 0).1 = aStar p := by
    dsimp only [solStar, xStar]
    rw [modT_eq_self (TStar_pos p) le_rfl (TStar_pos p), ite_eq_left (T₁_pos p).le, xStarFa_zero]
  have hx0_mem : (solStar p 0).1 ∈ Icc (0 : ℝ) 1 := by
    rw [hx0_eq]
    exact ⟨(aStar_mem p).1.le, (aStar_mem p).2.le.trans p.xm_lt_one.le⟩
  have hx_ac : IsACOnIci (xStar p) (xStar' p) := by
    refine periodic_piecewise_isAC (T₁_pos p) (T₁_lt_TStar p)
      (fa := xStarFa p) (fa' := fun τ => 1 - xStarFa p τ)
      (fb := xStarFb p) (fb' := fun τ => -xStarFb p τ) ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ
      have h1 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-τ)) τ := by
        simpa using (hasDerivAt_id' τ).neg.exp
      have h2 := (h1.const_mul (1 - aStar p)).const_sub (1 : ℝ)
      exact h2.congr_deriv (by unfold xStarFa; ring)
    · intro τ
      have h2 := (hasDerivAt_exp_neg_sub (T₁ p) τ).const_mul (bStar p)
      exact h2.congr_deriv (by unfold xStarFb; ring)
    · exact continuous_const.sub
        (continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp continuous_neg)))
    · exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg)).neg
    · rw [xStarFa_T₁, xStarFb_T₁]
    · rw [xStarFb_TStar, xStarFa_zero]
  have hy_ac : IsACOnIci (yStar p) (fun t => p.α * (xStar p t - p.k)) := by
    have hac := periodic_piecewise_isAC (T₁_pos p) (T₁_lt_TStar p)
      (fa := yStarFa p) (fa' := fun τ => p.α * (xStarFa p τ - p.k))
      (fb := yStarFb p) (fb' := fun τ => p.α * (xStarFb p τ - p.k)) ?_ ?_ ?_ ?_ ?_ ?_
    · have hfeq : (fun t => if modT (TStar p) t ≤ T₁ p then p.α * (xStarFa p (modT (TStar p) t) - p.k)
          else p.α * (xStarFb p (modT (TStar p) t) - p.k)) =
          fun t => p.α * (xStar p t - p.k) := by
        ext t; unfold xStar; split_ifs <;> rfl
      rw [hfeq] at hac
      exact hac
    · intro τ
      have h1 : HasDerivAt (fun v : ℝ => p.α * (1 - p.k) * v) (p.α * (1 - p.k)) τ := by
        simpa using (hasDerivAt_id' τ).const_mul (p.α * (1 - p.k))
      have h2 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-τ)) τ := by
        simpa using (hasDerivAt_id' τ).neg.exp
      have h3 : HasDerivAt (fun v : ℝ => 1 - Real.exp (-v)) (Real.exp (-τ)) τ := by
        simpa using h2.const_sub (1 : ℝ)
      have h4 := (h1.const_add (aStar p)).sub (h3.const_mul (p.α * (1 - aStar p)))
      exact h4.congr_deriv (by unfold xStarFa; ring)
    · intro τ
      have h1 : HasDerivAt (fun v : ℝ => p.α * p.k * (v - T₁ p)) (p.α * p.k) τ := by
        simpa using ((hasDerivAt_id' τ).sub_const (T₁ p)).const_mul (p.α * p.k)
      have h3 : HasDerivAt (fun v : ℝ => 1 - Real.exp (-(v - T₁ p))) (Real.exp (-(τ - T₁ p))) τ := by
        simpa using (hasDerivAt_exp_neg_sub (T₁ p) τ).const_sub (1 : ℝ)
      have h4 := (h1.const_sub (bStar p)).add (h3.const_mul (p.α * bStar p))
      exact h4.congr_deriv (by unfold xStarFb; ring)
    · exact continuous_const.mul
        ((continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).sub
          continuous_const)
    · exact continuous_const.mul
        ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg)).sub continuous_const)
    · rw [yStarFa_T₁, yStarFb_T₁]
    · rw [yStarFb_TStar, yStarFa_zero]
  refine ⟨hx0_mem, xStar' p, fun t => p.α * (xStar p t - p.k), ?_, ?_⟩
  · intro T hT
    exact ⟨hx_ac.integrable T hT, hy_ac.integrable T hT,
      fun t ht => ⟨hx_ac.eq_integral T hT t ht, hy_ac.eq_integral T hT t ht⟩⟩
  · refine Eventually.of_forall fun t => ⟨rfl, ?_⟩
    set τ := modT (TStar p) t
    have hτ0 : 0 ≤ τ := modT_nonneg (TStar_pos p) t
    have hτT : τ < TStar p := modT_lt (TStar_pos p) t
    dsimp only [solStar, xStar, yStar, xStar']
    change BestResponseIncl
      (if τ ≤ T₁ p then xStarFa p τ else xStarFb p τ)
      (if τ ≤ T₁ p then yStarFa p τ else yStarFb p τ)
      (if τ ≤ T₁ p then 1 - xStarFa p τ else -xStarFb p τ)
    by_cases hle : τ ≤ T₁ p
    · rw [ite_eq_left hle, ite_eq_left hle, ite_eq_left hle]
      rcases hτ0.eq_or_lt with h0 | hgt0
      · rw [← h0, xStarFa_zero, yStarFa_zero]
        unfold BestResponseIncl
        rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
        constructor <;> linarith
      · rcases hle.eq_or_lt with hτ1 | hltT1
        · rw [hτ1, xStarFa_T₁, yStarFa_T₁]
          unfold BestResponseIncl
          rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
          constructor <;> linarith
        · have h1a : 0 < 1 - aStar p := by linarith [(aStar_mem p).2, p.xm_lt_one]
          have h1b : 0 < 1 - bStar p := sub_pos.mpr (bStar_mem p).2
          have hH := HPlus_const_of_upper (p := p) (x₁ := aStar p) (y₁ := aStar p)
            (x := xStarFa p τ) (y := yStarFa p τ) (dt := τ)
            (by linarith) (by unfold xStarFa; ring) (by unfold yStarFa; ring)
          have hgt_a : aStar p < xStarFa p τ := by
            have : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
            unfold xStarFa; nlinarith
          have hlt_b : xStarFa p τ < bStar p := by
            have : Real.exp (-T₁ p) < Real.exp (-τ) := Real.exp_lt_exp.mpr (by linarith)
            have hT1 := xStarFa_T₁ p
            unfold xStarFa at hT1 ⊢
            nlinarith
          have hgp_gt : gPlus p (aStar p) < gPlus p (xStarFa p τ) := by
            by_cases hxp : xStarFa p τ ≤ p.xp
            · exact gPlus_strictMonoOn p ⟨(aStar_mem p).1.le, (aStar_mem p).2.le.trans p.xm_lt_xp.le⟩
                ⟨(aStar_mem p).1.le.trans hgt_a.le, hxp⟩ hgt_a
            · push Not at hxp
              rw [← gPlus_bStar p]
              exact gPlus_strictAntiOn p ⟨hxp.le, hH.1⟩ ⟨(bStar_mem p).1.le, (bStar_mem p).2⟩ hlt_b
          have hy_lt_x : yStarFa p τ < xStarFa p τ := by
            have h1 := gPlus_sub_HPlus p (xStarFa p τ) (yStarFa p τ)
            rw [hH.2, ← gPlus_eq_HPlus] at h1
            linarith
          unfold BestResponseIncl
          rw [ite_eq_left hy_lt_x]
    · push Not at hle
      rw [ite_eq_right (not_le_of_gt hle), ite_eq_right (not_le_of_gt hle),
          ite_eq_right (not_le_of_gt hle)]
      have hb_pos : 0 < bStar p := p.xp_pos.trans (bStar_mem p).1
      have hH := HMinus_const_of_lower (p := p) (x₁ := bStar p) (y₁ := bStar p)
        (x := xStarFb p τ) (y := yStarFb p τ) (dt := τ - T₁ p)
        hb_pos rfl rfl
      have hlt_b : xStarFb p τ < bStar p := by
        have : Real.exp (-(τ - T₁ p)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        unfold xStarFb; nlinarith
      have hgt_a : aStar p < xStarFb p τ := by
        have : Real.exp (-(TStar p - T₁ p)) < Real.exp (-(τ - T₁ p)) :=
          Real.exp_lt_exp.mpr (by linarith)
        have hTS := xStarFb_TStar p
        unfold xStarFb at hTS ⊢
        nlinarith
      have hgm_lt : gMinus p (xStarFb p τ) < gMinus p (bStar p) := by
        by_cases hxm : xStarFb p τ ≤ p.xm
        · rw [← gMinus_aStar p]
          exact gMinus_strictAntiOn p ⟨(aStar_mem p).1, (aStar_mem p).2.le⟩ ⟨hH.1, hxm⟩ hgt_a
        · push Not at hxm
          exact gMinus_strictMonoOn p ⟨hxm.le, hlt_b.le.trans (bStar_mem p).2.le⟩
            ⟨p.xm_lt_xp.le.trans (bStar_mem p).1.le, (bStar_mem p).2.le⟩ hlt_b
      have hx_lt_y : xStarFb p τ < yStarFb p τ := by
        have h1 := HMinus_sub_gMinus p (xStarFb p τ) (yStarFb p τ)
        rw [hH.2, ← gMinus_eq_HMinus] at h1
        linarith
      unfold BestResponseIncl
      rw [ite_eq_right (not_lt_of_gt hx_lt_y), ite_eq_left hx_lt_y]

private def GammaPlus (p : Params) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (aStar p) (bStar p) ∧ HPlus p q.1 q.2 = gPlus p (aStar p)}

private def GammaMinus (p : Params) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (aStar p) (bStar p) ∧ HMinus p q.1 q.2 = gMinus p (bStar p)}

private def Gamma (p : Params) : Set (ℝ × ℝ) := GammaPlus p ∪ GammaMinus p

private lemma solStar_image_eq_Gamma (p : Params) : solStar p '' Ici (0 : ℝ) = Gamma p := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨t, _, heq⟩
    have hx : x = xStar p t := congrArg Prod.fst heq.symm
    have hy : y = yStar p t := congrArg Prod.snd heq.symm
    rw [hx, hy]
    set τ := modT (TStar p) t
    have hτ0 : 0 ≤ τ := modT_nonneg (TStar_pos p) t
    have hτT : τ < TStar p := modT_lt (TStar_pos p) t
    dsimp only [xStar, yStar]
    change (if τ ≤ T₁ p then xStarFa p τ else xStarFb p τ,
      if τ ≤ T₁ p then yStarFa p τ else yStarFb p τ) ∈ Gamma p
    by_cases hle : τ ≤ T₁ p
    · rw [ite_eq_left hle, ite_eq_left hle]
      left
      have h1a : 0 < 1 - aStar p := by linarith [(aStar_mem p).2, p.xm_lt_one]
      have hH := HPlus_const_of_upper (p := p) (x₁ := aStar p) (y₁ := aStar p)
        (x := xStarFa p τ) (y := yStarFa p τ) (dt := τ)
        (by linarith) (by unfold xStarFa; ring) (by unfold yStarFa; ring)
      have hge_a : aStar p ≤ xStarFa p τ := by
        have : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        unfold xStarFa; nlinarith
      have hle_b : xStarFa p τ ≤ bStar p := by
        have : Real.exp (-T₁ p) ≤ Real.exp (-τ) := Real.exp_le_exp.mpr (by linarith)
        have hT1 := xStarFa_T₁ p
        unfold xStarFa at hT1 ⊢; nlinarith
      exact ⟨⟨hge_a, hle_b⟩, by rw [hH.2, ← gPlus_eq_HPlus]⟩
    · push Not at hle
      rw [ite_eq_right (not_le_of_gt hle), ite_eq_right (not_le_of_gt hle)]
      right
      have hb_pos : 0 < bStar p := p.xp_pos.trans (bStar_mem p).1
      have hH := HMinus_const_of_lower (p := p) (x₁ := bStar p) (y₁ := bStar p)
        (x := xStarFb p τ) (y := yStarFb p τ) (dt := τ - T₁ p)
        hb_pos rfl rfl
      have hle_b : xStarFb p τ ≤ bStar p := by
        have : Real.exp (-(τ - T₁ p)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        unfold xStarFb; nlinarith
      have hge_a : aStar p ≤ xStarFb p τ := by
        have : Real.exp (-(TStar p - T₁ p)) ≤ Real.exp (-(τ - T₁ p)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hTS := xStarFb_TStar p
        unfold xStarFb at hTS ⊢; nlinarith
      exact ⟨⟨hge_a, hle_b⟩, by rw [hH.2, ← gMinus_eq_HMinus]⟩
  · rintro (⟨hx_Icc, hH⟩ | ⟨hx_Icc, hH⟩)
    · have h1a : 0 < 1 - aStar p := by linarith [(aStar_mem p).2, p.xm_lt_one]
      have h1b : 0 < 1 - bStar p := sub_pos.mpr (bStar_mem p).2
      have h1x : 0 < 1 - x := by linarith [hx_Icc.2, (bStar_mem p).2]
      let τ : ℝ := Real.log ((1 - aStar p) / (1 - x))
      have hτ0 : 0 ≤ τ := Real.log_nonneg (by rw [one_le_div h1x]; linarith [hx_Icc.1])
      have hτ1 : τ ≤ T₁ p := Real.log_le_log (div_pos h1a h1x)
        (div_le_div_of_nonneg_left h1a.le h1b (by linarith [hx_Icc.2]))
      have hmod : modT (TStar p) τ = τ := modT_eq_self (TStar_pos p) hτ0 (hτ1.trans_lt (T₁_lt_TStar p))
      refine ⟨τ, hτ0, ?_⟩
      have hx_eq : xStar p τ = x := by
        dsimp only [xStar]; rw [hmod, ite_eq_left hτ1]; unfold xStarFa
        dsimp only [τ]
        rw [Real.exp_neg, Real.exp_log (div_pos h1a h1x)]
        field_simp [h1a.ne']
        ring
      have hH_star : HPlus p x (yStar p τ) = gPlus p (aStar p) := by
        have hH' := HPlus_const_of_upper (p := p) (x₁ := aStar p) (y₁ := aStar p)
          (x := xStarFa p τ) (y := yStarFa p τ) (dt := τ)
          (by linarith) (by unfold xStarFa; ring) (by unfold yStarFa; ring)
        have hxeq' : xStarFa p τ = x := by
          have := hx_eq; dsimp only [xStar] at this; rwa [hmod, ite_eq_left hτ1] at this
        have hyeq' : yStar p τ = yStarFa p τ := by dsimp only [yStar]; rw [hmod, ite_eq_left hτ1]
        rw [hyeq', ← hxeq', hH'.2, ← gPlus_eq_HPlus]
      have hy_eq : yStar p τ = y := by
        have hdiff : HPlus p x (yStar p τ) = HPlus p x y := hH_star.trans hH.symm
        unfold HPlus at hdiff; linarith
      exact Prod.ext hx_eq hy_eq
    · rcases hx_Icc.1.eq_or_lt with rfl | hx_gt
      · refine ⟨0, mem_Ici.mpr le_rfl, ?_⟩
        have hmod0 : modT (TStar p) 0 = 0 := modT_eq_self (TStar_pos p) le_rfl (TStar_pos p)
        have hx0 : xStar p 0 = aStar p := by
          dsimp only [xStar]; rw [hmod0, ite_eq_left (T₁_pos p).le, xStarFa_zero]
        have hy0 : yStar p 0 = aStar p := by
          dsimp only [yStar]; rw [hmod0, ite_eq_left (T₁_pos p).le, yStarFa_zero]
        have hy_eq : aStar p = y := by
          have h1 : HMinus p (aStar p) y = HMinus p (aStar p) (aStar p) := by
            rw [hH, ← gMinus_aStar p, gMinus_eq_HMinus]
          unfold HMinus at h1; linarith
        exact Prod.ext hx0 (hy0.trans hy_eq)
      · rcases hx_Icc.2.eq_or_lt with rfl | hx_lt
        · refine ⟨T₁ p, (T₁_pos p).le, ?_⟩
          have hmod1 : modT (TStar p) (T₁ p) = T₁ p :=
            modT_eq_self (TStar_pos p) (T₁_pos p).le (T₁_lt_TStar p)
          have hx1 : xStar p (T₁ p) = bStar p := by
            dsimp only [xStar]; rw [hmod1, ite_eq_left le_rfl, xStarFa_T₁]
          have hy1 : yStar p (T₁ p) = bStar p := by
            dsimp only [yStar]; rw [hmod1, ite_eq_left le_rfl, yStarFa_T₁]
          have hy_eq : bStar p = y := by
            have h1 : HMinus p (bStar p) y = HMinus p (bStar p) (bStar p) := by
              rw [hH, gMinus_eq_HMinus]
            unfold HMinus at h1; linarith
          exact Prod.ext hx1 (hy1.trans hy_eq)
        · have ha : 0 < aStar p := (aStar_mem p).1
          have hb : 0 < bStar p := p.xp_pos.trans (bStar_mem p).1
          have hx_pos : 0 < x := ha.trans hx_gt
          let τ : ℝ := T₁ p + Real.log (bStar p / x)
          have hlog_pos : 0 < Real.log (bStar p / x) :=
            Real.log_pos (by rw [one_lt_div hx_pos]; exact hx_lt)
          have hlog_lt : Real.log (bStar p / x) < T₂ p :=
            Real.log_lt_log (div_pos hb hx_pos) (div_lt_div_of_pos_left hb ha hx_gt)
          have hτ_gt : T₁ p < τ := by dsimp only [τ]; linarith
          have hτ_lt : τ < TStar p := by unfold TStar; dsimp only [τ]; linarith
          have hmod : modT (TStar p) τ = τ :=
            modT_eq_self (TStar_pos p) ((T₁_pos p).le.trans hτ_gt.le) hτ_lt
          refine ⟨τ, (T₁_pos p).le.trans hτ_gt.le, ?_⟩
          have hx_eq : xStar p τ = x := by
            dsimp only [xStar]; rw [hmod, ite_eq_right (not_le_of_gt hτ_gt)]; unfold xStarFb
            dsimp only [τ]; rw [add_sub_cancel_left, Real.exp_neg, Real.exp_log (div_pos hb hx_pos)]
            field_simp [hb.ne']
          have hH_star : HMinus p x (yStar p τ) = gMinus p (bStar p) := by
            have hH' := HMinus_const_of_lower (p := p) (x₁ := bStar p) (y₁ := bStar p)
              (x := xStarFb p τ) (y := yStarFb p τ) (dt := τ - T₁ p) hb rfl rfl
            have hxeq' : xStarFb p τ = x := by
              have := hx_eq; dsimp only [xStar] at this; rwa [hmod, ite_eq_right (not_le_of_gt hτ_gt)] at this
            have hyeq' : yStar p τ = yStarFb p τ := by
              dsimp only [yStar]; rw [hmod, ite_eq_right (not_le_of_gt hτ_gt)]
            rw [hyeq', ← hxeq', hH'.2, ← gMinus_eq_HMinus]
          have hy_eq : yStar p τ = y := by
            have hdiff : HMinus p x (yStar p τ) = HMinus p x y := hH_star.trans hH.symm
            unfold HMinus at hdiff; linarith
          exact Prod.ext hx_eq hy_eq

private lemma Gamma_isCycle (p : Params) : IsCycle p.s p.r p.k (Gamma p) := by
  refine ⟨solStar p, solStar_admissible p,
    ⟨TStar p, TStar_pos p, fun t _ => by
      dsimp only [solStar, xStar, yStar]; rw [modT_add (TStar_pos p) t]⟩,
    ⟨0, le_rfl, T₁ p, (T₁_pos p).le, fun h => ?_⟩,
    (solStar_image_eq_Gamma p).symm⟩
  have h1 := congrArg Prod.fst h
  dsimp only [solStar, xStar] at h1
  rw [modT_eq_self (TStar_pos p) le_rfl (TStar_pos p), ite_eq_left (T₁_pos p).le, xStarFa_zero,
      modT_eq_self (TStar_pos p) (T₁_pos p).le (T₁_lt_TStar p), ite_eq_left le_rfl, xStarFa_T₁] at h1
  exact (aStar_lt_bStar p).ne h1

private lemma tendsto_atTop_of_diff_tendsto {t : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hdiff : Tendsto (fun n => t (n + 1) - t n) atTop (nhds L)) :
    Tendsto t atTop atTop := by
  have hev : ∀ᶠ n in atTop, L / 2 < t (n + 1) - t n :=
    hdiff.eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  have hbound : ∀ k : ℕ, t N + (k : ℝ) * (L / 2) ≤ t (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hN (N + k) (Nat.le_add_right N k)
      rw [← Nat.add_assoc]
      push_cast
      linarith
  rw [tendsto_atTop_atTop]
  intro M
  let K : ℕ := ⌈max 0 ((M - t N) / (L / 2))⌉₊
  refine ⟨N + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hk_ge : (K : ℝ) ≤ ((K + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K k
  have hK_ge : (M - t N) / (L / 2) ≤ (K : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  have hmul : M - t N ≤ ((K + k : ℕ) : ℝ) * (L / 2) := by
    have := mul_le_mul_of_nonneg_right (hK_ge.trans hk_ge) (by linarith : 0 ≤ L / 2)
    rwa [div_mul_cancel₀ _ (by linarith : L / 2 ≠ 0)] at this
  have hb := hbound (K + k)
  rw [← Nat.add_assoc] at hb
  linarith

private lemma continuousAt_HPlus (p : Params) {x y : ℝ} (hx : x < 1) :
    ContinuousAt (fun q : ℝ × ℝ => HPlus p q.1 q.2) (x, y) := by
  unfold HPlus
  refine ((continuous_snd.continuousAt).add
    (continuous_const.mul continuous_fst).continuousAt).add ?_
  refine ContinuousAt.mul continuousAt_const ?_
  have h1x : 1 - x ≠ 0 := by linarith
  have hlog : ContinuousAt Real.log (1 - (x, y).1) := Real.continuousAt_log h1x
  exact hlog.comp (f := fun q : ℝ × ℝ => 1 - q.1)
    ((continuous_const.sub continuous_fst).continuousAt)

private lemma continuousAt_HMinus (p : Params) {x y : ℝ} (hx : 0 < x) :
    ContinuousAt (fun q : ℝ × ℝ => HMinus p q.1 q.2) (x, y) := by
  unfold HMinus
  refine ((continuous_snd.continuousAt).add
    (continuous_const.mul continuous_fst).continuousAt).sub ?_
  refine ContinuousAt.mul continuousAt_const ?_
  have hlog : ContinuousAt Real.log (x, y).1 := Real.continuousAt_log hx.ne'
  exact hlog.comp (f := fun q : ℝ × ℝ => q.1) continuous_fst.continuousAt

private lemma extract_subseq {P : ℕ → Prop} (hinf : ∀ M : ℕ, ∃ j ≥ M, P j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P (φ m) := by
  let step : ℕ → ℕ := fun n => Classical.choose (hinf n)
  have hstep_ge : ∀ n, n ≤ step n := fun n => (Classical.choose_spec (hinf n)).1
  have hstep_P : ∀ n, P (step n) := fun n => (Classical.choose_spec (hinf n)).2
  let φ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev => step (prev + 1))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun m =>
    Nat.lt_of_succ_le (hstep_ge (φ m + 1))
  have hP : ∀ m, P (φ m) := by
    intro m
    cases m with
    | zero => exact hstep_P 0
    | succ m => exact hstep_P (φ m + 1)
  exact ⟨φ, hmono, hP⟩

/-- Lemma 6(2): Every admissible trajectory starting outside `(k, k)` has `omegaLimit sol = Gamma p`. -/
private lemma omegaLimit_eq_Gamma {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) (hne : sol 0 ≠ (p.k, p.k)) :
    omegaLimit sol = Gamma p := by
  rcases exists_crossing_seq hadm hne with ⟨cs⟩
  rcases admissible_ac hadm with ⟨x', y', hx_ac, _, _⟩
  let a : ℕ → ℝ := fun n => (P p)^[n] cs.a₀
  let b : ℕ → ℝ := fun n => F p (a n)
  have ha_tend : Tendsto a atTop (nhds (aStar p)) :=
    iterate_P_tendsto p ⟨cs.ha₀.1, cs.ha₀.2.le⟩
  have hb_tend : Tendsto b atTop (nhds (bStar p)) :=
    iterate_F_tendsto p ⟨cs.ha₀.1, cs.ha₀.2.le⟩
  have hdt1_tend : Tendsto (fun n => cs.s n - cs.t n) atTop (nhds (T₁ p)) := by
    have hfun : (fun n => cs.s n - cs.t n) = fun n => Real.log ((1 - a n) / (1 - b n)) :=
      funext cs.dt_upper
    rw [hfun]
    unfold T₁
    have h1a : 1 - aStar p ≠ 0 := by linarith [(aStar_mem p).2, p.xm_lt_one]
    have h1b : 1 - bStar p ≠ 0 := by linarith [(bStar_mem p).2]
    have hdiv : Tendsto (fun n => (1 - a n) / (1 - b n)) atTop
        (nhds ((1 - aStar p) / (1 - bStar p))) :=
      (tendsto_const_nhds.sub ha_tend).div (tendsto_const_nhds.sub hb_tend) h1b
    exact (Real.continuousAt_log (div_ne_zero h1a h1b)).tendsto.comp hdiv
  have hdt2_tend : Tendsto (fun n => cs.t (n + 1) - cs.s n) atTop (nhds (T₂ p)) := by
    have hfun : (fun n => cs.t (n + 1) - cs.s n) = fun n => Real.log (b n / a (n + 1)) :=
      funext cs.dt_lower
    rw [hfun]
    unfold T₂
    have haS : aStar p ≠ 0 := (aStar_mem p).1.ne'
    have hbS : bStar p ≠ 0 := (p.xp_pos.trans (bStar_mem p).1).ne'
    have ha_shift : Tendsto (fun n => a (n + 1)) atTop (nhds (aStar p)) :=
      ha_tend.comp (tendsto_add_atTop_nat 1)
    have hdiv : Tendsto (fun n => b n / a (n + 1)) atTop (nhds (bStar p / aStar p)) :=
      hb_tend.div ha_shift haS
    exact (Real.continuousAt_log (div_ne_zero hbS haS)).tendsto.comp hdiv
  have hdt_tend : Tendsto (fun n => cs.t (n + 1) - cs.t n) atTop (nhds (TStar p)) := by
    have hsum : (fun n => cs.t (n + 1) - cs.t n) =
        fun n => (cs.s n - cs.t n) + (cs.t (n + 1) - cs.s n) := by
      ext n; ring
    rw [hsum]
    exact hdt1_tend.add hdt2_tend
  have ht_top : Tendsto cs.t atTop atTop := tendsto_atTop_of_diff_tendsto (TStar_pos p) hdt_tend
  have hs_top : Tendsto cs.s atTop atTop :=
    tendsto_atTop_mono (fun n => (cs.t_lt_s n).le) ht_top
  have ht_mono : StrictMono cs.t :=
    strictMono_nat_of_lt_succ fun n => (cs.t_lt_s n).trans (cs.s_lt_t n)
  ext ⟨xb, yb⟩
  constructor
  · -- Inclusion `omegaLimit sol ⊆ Gamma p`
    rintro ⟨u, hu_top, hu_conv⟩
    have hJ0_ex : ∃ J₀ : ℕ, ∀ j ≥ J₀, cs.t 0 ≤ u j := by
      rw [tendsto_atTop_atTop] at hu_top
      exact hu_top (cs.t 0)
    rcases hJ0_ex with ⟨J₀, hJ₀⟩
    have hex_n : ∀ j : ℕ, ∃ n : ℕ, j ≥ J₀ → cs.t n ≤ u j ∧ u j < cs.t (n + 1) := by
      intro j
      by_cases hj : j ≥ J₀
      · have hex : ∃ m : ℕ, u j < cs.t m := (tendsto_atTop_atTop.mp ht_top) (u j + 1) |>
          fun ⟨m, hm⟩ => ⟨m, by linarith [hm m le_rfl]⟩
        classical
        let m := Nat.find hex
        have hm_gt : u j < cs.t m := Nat.find_spec hex
        have hm_pos : 0 < m := by
          by_contra hm0
          have : m = 0 := Nat.eq_zero_of_not_pos hm0
          rw [this] at hm_gt
          linarith [hJ₀ j hj]
        refine ⟨m - 1, fun _ => ?_⟩
        have hm_pred : m - 1 < m := Nat.sub_lt hm_pos Nat.zero_lt_one
        have hnot := Nat.find_min hex hm_pred
        push Not at hnot
        have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
        rw [hm_eq]
        exact ⟨hnot, hm_gt⟩
      · exact ⟨0, fun h => absurd h hj⟩
    let idx : ℕ → ℕ := fun j => Classical.choose (hex_n j)
    have hidx : ∀ j ≥ J₀, cs.t (idx j) ≤ u j ∧ u j < cs.t (idx j + 1) :=
      fun j hj => Classical.choose_spec (hex_n j) hj
    have hidx_top : Tendsto idx atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      rcases (tendsto_atTop_atTop.mp hu_top) (cs.t N) with ⟨J₁, hJ₁⟩
      refine ⟨max J₀ J₁, fun j hj => ?_⟩
      have h1 : cs.t N ≤ u j := hJ₁ j (le_of_max_le_right hj)
      have h2 : u j < cs.t (idx j + 1) := (hidx j (le_of_max_le_left hj)).2
      have hlt : cs.t N < cs.t (idx j + 1) := h1.trans_lt h2
      have hNlt : N < idx j + 1 := ht_mono.lt_iff_lt.mp hlt
      omega
    by_cases hinf : ∀ M : ℕ, ∃ j ≥ M, j ≥ J₀ ∧ u j ≤ cs.s (idx j)
    · rcases extract_subseq hinf with ⟨φ, hφ_mono, hφP⟩
      have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
      have hsub_conv : Tendsto (fun m => sol (u (φ m))) atTop (nhds (xb, yb)) :=
        hu_conv.comp hφ_top
      have hidx_sub : Tendsto (fun m => idx (φ m)) atTop atTop := hidx_top.comp hφ_top
      have ha_sub : Tendsto (fun m => a (idx (φ m))) atTop (nhds (aStar p)) :=
        ha_tend.comp hidx_sub
      have hb_sub : Tendsto (fun m => b (idx (φ m))) atTop (nhds (bStar p)) :=
        hb_tend.comp hidx_sub
      have hx_sub : Tendsto (fun m => (sol (u (φ m))).1) atTop (nhds xb) :=
        continuous_fst.continuousAt.tendsto.comp hsub_conv
      have hleg_m : ∀ m, (sol (u (φ m))).1 ∈ Icc (a (idx (φ m))) (b (idx (φ m))) ∧
          HPlus p (sol (u (φ m))).1 (sol (u (φ m))).2 = gPlus p (a (idx (φ m))) := by
        intro m
        have h1 := (hidx (φ m) (hφP m).1).1
        have h2 := (hφP m).2
        exact cs.upper_leg (idx (φ m)) (u (φ m)) ⟨h1, h2⟩
      have hxb_ge : aStar p ≤ xb := le_of_tendsto_of_tendsto ha_sub hx_sub
        (Eventually.of_forall fun m => (hleg_m m).1.1)
      have hxb_le : xb ≤ bStar p := le_of_tendsto_of_tendsto hx_sub hb_sub
        (Eventually.of_forall fun m => (hleg_m m).1.2)
      have hxb_lt1 : xb < 1 := hxb_le.trans_lt (bStar_mem p).2
      have hH_tend : Tendsto (fun m => HPlus p (sol (u (φ m))).1 (sol (u (φ m))).2) atTop
          (nhds (HPlus p xb yb)) :=
        (continuousAt_HPlus p hxb_lt1).tendsto.comp hsub_conv
      have hg_tend : Tendsto (fun m => gPlus p (a (idx (φ m)))) atTop (nhds (gPlus p (aStar p))) :=
        ((hasDerivAt_gPlus p ((aStar_mem p).2.trans p.xm_lt_one)).continuousAt.tendsto).comp ha_sub
      have hH_eq : HPlus p xb yb = gPlus p (aStar p) := by
        have heq : (fun m => HPlus p (sol (u (φ m))).1 (sol (u (φ m))).2) =
            fun m => gPlus p (a (idx (φ m))) := funext fun m => (hleg_m m).2
        rw [heq] at hH_tend
        exact tendsto_nhds_unique hH_tend hg_tend
      exact Or.inl ⟨⟨hxb_ge, hxb_le⟩, hH_eq⟩
    · push Not at hinf
      rcases hinf with ⟨M, hM⟩
      have hge_ev : ∀ j ≥ max M J₀,
          (sol (u j)).1 ∈ Icc (a (idx j + 1)) (b (idx j)) ∧
          HMinus p (sol (u j)).1 (sol (u j)).2 = gMinus p (b (idx j)) := by
        intro j hj
        have hjJ0 : j ≥ J₀ := le_of_max_le_right hj
        have hjM : j ≥ M := le_of_max_le_left hj
        have hgt_s : cs.s (idx j) < u j := hM j hjM hjJ0
        have hlt_t : u j < cs.t (idx j + 1) := (hidx j hjJ0).2
        exact cs.lower_leg (idx j) (u j) ⟨hgt_s.le, hlt_t.le⟩
      have hx_tend : Tendsto (fun j => (sol (u j)).1) atTop (nhds xb) :=
        continuous_fst.continuousAt.tendsto.comp hu_conv
      have ha1_tend : Tendsto (fun j => a (idx j + 1)) atTop (nhds (aStar p)) :=
        (ha_tend.comp (tendsto_add_atTop_nat 1)).comp hidx_top
      have hb_idx : Tendsto (fun j => b (idx j)) atTop (nhds (bStar p)) :=
        hb_tend.comp hidx_top
      have hxb_ge : aStar p ≤ xb := le_of_tendsto_of_tendsto ha1_tend hx_tend
        (eventually_atTop.mpr ⟨max M J₀, fun j hj => (hge_ev j hj).1.1⟩)
      have hxb_le : xb ≤ bStar p := le_of_tendsto_of_tendsto hx_tend hb_idx
        (eventually_atTop.mpr ⟨max M J₀, fun j hj => (hge_ev j hj).1.2⟩)
      have hxb_pos : 0 < xb := (aStar_mem p).1.trans_le hxb_ge
      have hH_tend : Tendsto (fun j => HMinus p (sol (u j)).1 (sol (u j)).2) atTop
          (nhds (HMinus p xb yb)) :=
        (continuousAt_HMinus p hxb_pos).tendsto.comp hu_conv
      have hg_tend : Tendsto (fun j => gMinus p (b (idx j))) atTop (nhds (gMinus p (bStar p))) :=
        ((hasDerivAt_gMinus p (p.xp_pos.trans (bStar_mem p).1)).continuousAt.tendsto).comp hb_idx
      have hH_eq : HMinus p xb yb = gMinus p (bStar p) := by
        have hev_eq : (fun j => HMinus p (sol (u j)).1 (sol (u j)).2) =ᶠ[atTop]
            fun j => gMinus p (b (idx j)) :=
          eventually_atTop.mpr ⟨max M J₀, fun j hj => (hge_ev j hj).2⟩
        exact tendsto_nhds_unique (hH_tend.congr' hev_eq) hg_tend
      exact Or.inr ⟨⟨hxb_ge, hxb_le⟩, hH_eq⟩
  · -- Inclusion `Gamma p ⊆ omegaLimit sol`
    have ha_in : (aStar p, aStar p) ∈ omegaLimit sol := by
      refine ⟨cs.t, ht_top, ?_⟩
      have hfun : (fun n => sol (cs.t n)) = fun n => (a n, a n) := funext cs.sol_t
      rw [hfun]
      exact ha_tend.prodMk_nhds ha_tend
    have hb_in : (bStar p, bStar p) ∈ omegaLimit sol := by
      refine ⟨cs.s, hs_top, ?_⟩
      have hfun : (fun n => sol (cs.s n)) = fun n => (b n, b n) := funext cs.sol_s
      rw [hfun]
      exact hb_tend.prodMk_nhds hb_tend
    rintro (⟨hx_Icc, hH⟩ | ⟨hx_Icc, hH⟩)
    · rcases hx_Icc.1.eq_or_lt with rfl | hgt_a
      · have hy_eq : yb = aStar p := by
          have : HPlus p (aStar p) yb = HPlus p (aStar p) (aStar p) := by
            rw [hH, gPlus_eq_HPlus]
          unfold HPlus at this; linarith
        rw [hy_eq]; exact ha_in
      · rcases hx_Icc.2.eq_or_lt with rfl | hlt_b
        · have hy_eq : yb = bStar p := by
            have : HPlus p (bStar p) yb = HPlus p (bStar p) (bStar p) := by
              rw [hH, ← gPlus_bStar p, gPlus_eq_HPlus]
            unfold HPlus at this; linarith
          rw [hy_eq]; exact hb_in
        · have hev_a : ∀ᶠ n in atTop, a n < xb := ha_tend.eventually (Iio_mem_nhds hgt_a)
          have hev_b : ∀ᶠ n in atTop, xb < b n := hb_tend.eventually (Ioi_mem_nhds hlt_b)
          rw [eventually_atTop] at hev_a hev_b
          rcases hev_a with ⟨N₁, hN₁⟩
          rcases hev_b with ⟨N₂, hN₂⟩
          let N := max N₁ N₂
          have hex_u : ∀ k : ℕ, ∃ u ∈ Icc (cs.t (k + N)) (cs.s (k + N)), (sol u).1 = xb := by
            intro k
            have hkN : k + N ≥ N := Nat.le_add_left N k
            have ha_lt : a (k + N) < xb := hN₁ (k + N) ((le_max_left _ _).trans hkN)
            have hlt_b' : xb < b (k + N) := hN₂ (k + N) ((le_max_right _ _).trans hkN)
            have ht_ge0 : 0 ≤ cs.t (k + N) := cs.ht₀.trans (ht_mono.monotone (Nat.zero_le _))
            have hcont : ContinuousOn (fun τ => (sol τ).1) (Icc (cs.t (k + N)) (cs.s (k + N))) :=
              hx_ac.continuousOn_Icc ht_ge0 (cs.t_lt_s (k + N)).le
            have hivt := intermediate_value_Icc (cs.t_lt_s (k + N)).le hcont
            have hx_t : (sol (cs.t (k + N))).1 = a (k + N) := congrArg Prod.fst (cs.sol_t (k + N))
            have hx_s : (sol (cs.s (k + N))).1 = b (k + N) := congrArg Prod.fst (cs.sol_s (k + N))
            rw [hx_t, hx_s] at hivt
            exact hivt ⟨ha_lt.le, hlt_b'.le⟩
          let u : ℕ → ℝ := fun k => Classical.choose (hex_u k)
          have hu_mem : ∀ k, u k ∈ Icc (cs.t (k + N)) (cs.s (k + N)) :=
            fun k => (Classical.choose_spec (hex_u k)).1
          have hu_x : ∀ k, (sol (u k)).1 = xb :=
            fun k => (Classical.choose_spec (hex_u k)).2
          have hu_top : Tendsto u atTop atTop :=
            tendsto_atTop_mono (fun k => (hu_mem k).1) (ht_top.comp (tendsto_add_atTop_nat N))
          have hy_eq : ∀ k, (sol (u k)).2 = yb + (gPlus p (a (k + N)) - gPlus p (aStar p)) := by
            intro k
            have hleg := (cs.upper_leg (k + N) (u k) (hu_mem k)).2
            rw [hu_x k] at hleg
            unfold HPlus at hleg hH
            linarith
          have hy_tend : Tendsto (fun k => (sol (u k)).2) atTop (nhds yb) := by
            rw [show (fun k => (sol (u k)).2) = fun k => yb + (gPlus p (a (k + N)) - gPlus p (aStar p))
              from funext hy_eq]
            have hg_tend : Tendsto (fun k => gPlus p (a (k + N))) atTop (nhds (gPlus p (aStar p))) :=
              ((hasDerivAt_gPlus p ((aStar_mem p).2.trans p.xm_lt_one)).continuousAt.tendsto).comp
                (ha_tend.comp (tendsto_add_atTop_nat N))
            have hlim := (tendsto_const_nhds (x := yb)).add
              (hg_tend.sub (tendsto_const_nhds (x := gPlus p (aStar p))))
            simpa using hlim
          have hx_tend : Tendsto (fun k => (sol (u k)).1) atTop (nhds xb) := by
            rw [show (fun k => (sol (u k)).1) = fun _ => xb from funext hu_x]
            exact tendsto_const_nhds
          exact ⟨u, hu_top, hx_tend.prodMk_nhds hy_tend⟩
    · rcases hx_Icc.1.eq_or_lt with rfl | hgt_a
      · have hy_eq : yb = aStar p := by
          have : HMinus p (aStar p) yb = HMinus p (aStar p) (aStar p) := by
            rw [hH, ← gMinus_aStar p, gMinus_eq_HMinus]
          unfold HMinus at this; linarith
        rw [hy_eq]; exact ha_in
      · rcases hx_Icc.2.eq_or_lt with rfl | hlt_b
        · have hy_eq : yb = bStar p := by
            have : HMinus p (bStar p) yb = HMinus p (bStar p) (bStar p) := by
              rw [hH, gMinus_eq_HMinus]
            unfold HMinus at this; linarith
          rw [hy_eq]; exact hb_in
        · have hev_a : ∀ᶠ n in atTop, a (n + 1) < xb :=
            (ha_tend.comp (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds hgt_a)
          have hev_b : ∀ᶠ n in atTop, xb < b n := hb_tend.eventually (Ioi_mem_nhds hlt_b)
          rw [eventually_atTop] at hev_a hev_b
          rcases hev_a with ⟨N₁, hN₁⟩
          rcases hev_b with ⟨N₂, hN₂⟩
          let N := max N₁ N₂
          have hex_v : ∀ k : ℕ, ∃ v ∈ Icc (cs.s (k + N)) (cs.t (k + N + 1)), (sol v).1 = xb := by
            intro k
            have hkN : k + N ≥ N := Nat.le_add_left N k
            have ha_lt : a (k + N + 1) < xb := hN₁ (k + N) ((le_max_left _ _).trans hkN)
            have hlt_b' : xb < b (k + N) := hN₂ (k + N) ((le_max_right _ _).trans hkN)
            have hs_ge0 : 0 ≤ cs.s (k + N) :=
              (cs.ht₀.trans (ht_mono.monotone (Nat.zero_le _))).trans (cs.t_lt_s (k + N)).le
            have hcont : ContinuousOn (fun τ => (sol τ).1) (Icc (cs.s (k + N)) (cs.t (k + N + 1))) :=
              hx_ac.continuousOn_Icc hs_ge0 (cs.s_lt_t (k + N)).le
            have hivt := intermediate_value_Icc' (cs.s_lt_t (k + N)).le hcont
            have hx_s : (sol (cs.s (k + N))).1 = b (k + N) := congrArg Prod.fst (cs.sol_s (k + N))
            have hx_t : (sol (cs.t (k + N + 1))).1 = a (k + N + 1) :=
              congrArg Prod.fst (cs.sol_t (k + N + 1))
            rw [hx_s, hx_t] at hivt
            exact hivt ⟨ha_lt.le, hlt_b'.le⟩
          let v : ℕ → ℝ := fun k => Classical.choose (hex_v k)
          have hv_mem : ∀ k, v k ∈ Icc (cs.s (k + N)) (cs.t (k + N + 1)) :=
            fun k => (Classical.choose_spec (hex_v k)).1
          have hv_x : ∀ k, (sol (v k)).1 = xb :=
            fun k => (Classical.choose_spec (hex_v k)).2
          have hv_top : Tendsto v atTop atTop :=
            tendsto_atTop_mono (fun k => (hv_mem k).1) (hs_top.comp (tendsto_add_atTop_nat N))
          have hy_eq : ∀ k, (sol (v k)).2 = yb + (gMinus p (b (k + N)) - gMinus p (bStar p)) := by
            intro k
            have hleg := (cs.lower_leg (k + N) (v k) (hv_mem k)).2
            rw [hv_x k] at hleg
            unfold HMinus at hleg hH
            linarith
          have hy_tend : Tendsto (fun k => (sol (v k)).2) atTop (nhds yb) := by
            rw [show (fun k => (sol (v k)).2) = fun k => yb + (gMinus p (b (k + N)) - gMinus p (bStar p))
              from funext hy_eq]
            have hg_tend : Tendsto (fun k => gMinus p (b (k + N))) atTop (nhds (gMinus p (bStar p))) :=
              ((hasDerivAt_gMinus p (p.xp_pos.trans (bStar_mem p).1)).continuousAt.tendsto).comp
                (hb_tend.comp (tendsto_add_atTop_nat N))
            have hlim := (tendsto_const_nhds (x := yb)).add
              (hg_tend.sub (tendsto_const_nhds (x := gMinus p (bStar p))))
            simpa using hlim
          have hx_tend : Tendsto (fun k => (sol (v k)).1) atTop (nhds xb) := by
            rw [show (fun k => (sol (v k)).1) = fun _ => xb from funext hv_x]
            exact tendsto_const_nhds
          exact ⟨v, hv_top, hx_tend.prodMk_nhds hy_tend⟩

/-! ### 9. Time-Shift Invariance, Periodic Orbit Limit Set, and Main Theorem -/

private lemma admissible_shift {p : Params} {sol : ℝ → ℝ × ℝ}
    (hadm : Admissible p.s p.r p.k sol) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Admissible p.s p.r p.k (fun t => sol (t + t₀)) := by
  have hx0 : (sol (0 + t₀)).1 ∈ Icc (0 : ℝ) 1 := by
    rw [zero_add]; exact admissible_x_mem_Icc hadm ht₀
  rcases admissible_ac hadm with ⟨x', y', hx_ac, hy_ac, hode⟩
  have hx_s := hx_ac.shift ht₀
  have hy_s := hy_ac.shift ht₀
  refine ⟨hx0, fun t => x' (t + t₀), fun t => y' (t + t₀), ?_, ?_⟩
  · intro T hT
    exact ⟨hx_s.integrable T hT, hy_s.integrable T hT,
      fun t ht => ⟨hx_s.eq_integral T hT t ht, hy_s.eq_integral T hT t ht⟩⟩
  · rw [ae_restrict_iff' measurableSet_Ici] at hode ⊢
    rw [ae_iff] at hode ⊢
    let E : Set ℝ := {t : ℝ | ¬ (t ∈ Ici (0 : ℝ) →
      y' t = p.α * ((sol t).1 - p.k) ∧ BestResponseIncl (sol t).1 (sol t).2 (x' t))}
    have hE : volume E = 0 := hode
    have hsub : {t : ℝ | ¬ (t ∈ Ici (0 : ℝ) →
        y' (t + t₀) = p.α * ((sol (t + t₀)).1 - p.k) ∧
        BestResponseIncl (sol (t + t₀)).1 (sol (t + t₀)).2 (x' (t + t₀)))} ⊆
        (fun t : ℝ => t + t₀) ⁻¹' E := by
      intro t ht
      simp only [mem_ofPred_eq, not_imp] at ht
      simp only [mem_preimage, E, mem_ofPred_eq, not_imp]
      exact ⟨add_nonneg ht.1 ht₀, ht.2⟩
    refine measure_mono_null hsub ?_
    rw [measure_preimage_add_right, hE]

private lemma periodic_add_nat_mul {α : Type*} {f : ℝ → α} {T : ℝ} (hT : 0 < T)
    (hper : ∀ t : ℝ, 0 ≤ t → f (t + T) = f t) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → f (t + (n : ℝ) * T) = f t := by
  intro n
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    have h1 : t + ((n + 1 : ℕ) : ℝ) * T = (t + (n : ℝ) * T) + T := by push_cast; ring
    rw [h1, hper _ (add_nonneg ht (mul_nonneg (Nat.cast_nonneg n) hT.le)), ih ht]

private lemma omegaLimit_of_periodic {sol : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hcont : ContinuousOn sol (Ici 0))
    (hper : ∀ t : ℝ, 0 ≤ t → sol (t + T) = sol t) :
    omegaLimit sol = sol '' Ici (0 : ℝ) := by
  have himg_eq : sol '' Ici (0 : ℝ) = sol '' Icc (0 : ℝ) T := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      let n : ℕ := ⌊t / T⌋₊
      let τ : ℝ := t - (n : ℝ) * T
      have hτ0 : 0 ≤ τ := by
        have := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht hT.le)) hT.le
        rw [div_mul_cancel₀ _ hT.ne'] at this
        dsimp only [τ]; linarith
      have hτT : τ ≤ T := by
        have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t / T)) hT
        rw [div_mul_cancel₀ _ hT.ne'] at this
        dsimp only [τ]; linarith
      refine ⟨τ, ⟨hτ0, hτT⟩, ?_⟩
      have hteq : t = τ + (n : ℝ) * T := by dsimp only [τ]; ring
      rw [hteq, periodic_add_nat_mul hT hper n hτ0]
    · exact image_mono (fun _ hx => hx.1)
  have hclosed : IsClosed (sol '' Ici (0 : ℝ)) := by
    rw [himg_eq]
    exact (isCompact_Icc.image_of_continuousOn (hcont.mono (fun _ hx => hx.1))).isClosed
  ext q
  constructor
  · rintro ⟨u, hu_top, hu_conv⟩
    have hev : ∀ᶠ j in atTop, sol (u j) ∈ sol '' Ici (0 : ℝ) := by
      have hev0 : ∀ᶠ j in atTop, (0 : ℝ) ≤ u j := hu_top.eventually (Ici_mem_atTop 0)
      filter_upwards [hev0] with j hj
      exact ⟨u j, hj, rfl⟩
    exact hclosed.mem_of_tendsto hu_conv hev
  · rintro ⟨t, ht, rfl⟩
    let u : ℕ → ℝ := fun n => t + (n : ℝ) * T
    have hu_top : Tendsto u atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) * T) atTop atTop :=
        Tendsto.atTop_mul_const hT tendsto_natCast_atTop_atTop
      simpa [u] using tendsto_const_nhds.add_atTop h1
    have hu_eq : (fun n => sol (u n)) = fun _ => sol t :=
      funext fun n => periodic_add_nat_mul hT hper n ht
    refine ⟨u, hu_top, ?_⟩
    rw [hu_eq]
    exact tendsto_const_nhds

private lemma shift_image_of_periodic {α : Type*} {f : ℝ → α} {T t₀ : ℝ}
    (hT : 0 < T) (ht₀ : 0 ≤ t₀) (hper : ∀ t : ℝ, 0 ≤ t → f (t + T) = f t) :
    (fun t => f (t + t₀)) '' Ici (0 : ℝ) = f '' Ici (0 : ℝ) := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + t₀, add_nonneg ht ht₀, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hu0 : 0 ≤ u := hu
    let m : ℕ := ⌈t₀ / T⌉₊
    have hm : t₀ ≤ (m : ℝ) * T := by
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil (t₀ / T)) hT.le
      rwa [div_mul_cancel₀ _ hT.ne'] at this
    refine ⟨u + (m : ℝ) * T - t₀, mem_Ici.mpr (by linarith), ?_⟩
    dsimp only
    have heq : u + (m : ℝ) * T - t₀ + t₀ = u + (m : ℝ) * T := by ring
    rw [heq, periodic_add_nat_mul hT hper m hu0]

/-- **FE-277 Main Theorem.** For every `s > 0`, `r > 0`, and `0 < k < 1`, there exists a unique
cycle `Γ` of the best-response differential inclusion, and `Γ` equals the ω-limit set of every
locally absolutely continuous admissible trajectory starting outside `(k, k)`. -/
theorem fe277_main {s r k : ℝ} (hs : 0 < s) (hr : 0 < r) (hk0 : 0 < k) (hk1 : k < 1) :
    ∃! Γ : Set (ℝ × ℝ),
      IsCycle s r k Γ ∧
      ∀ sol : ℝ → ℝ × ℝ, Admissible s r k sol → sol 0 ≠ (k, k) → omegaLimit sol = Γ := by
  let p : Params := ⟨s, r, k, hs, hr, hk0, hk1⟩
  refine ⟨Gamma p, ⟨Gamma_isCycle p, fun sol hadm hne => omegaLimit_eq_Gamma hadm hne⟩, ?_⟩
  rintro Γ' ⟨⟨sol', hadm', ⟨T', hT', hper'⟩, ⟨t₁, ht₁, t₂, ht₂, hneq⟩, rfl⟩, _⟩
  have hex_ne : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ sol' t₀ ≠ (k, k) := by
    by_cases h1 : sol' t₁ = (k, k)
    · exact ⟨t₂, ht₂, fun h2 => hneq (h1.trans h2.symm)⟩
    · exact ⟨t₁, ht₁, h1⟩
  rcases hex_ne with ⟨t₀, ht₀, hne0⟩
  let sol_s : ℝ → ℝ × ℝ := fun t => sol' (t + t₀)
  have hadm_s : Admissible p.s p.r p.k sol_s := admissible_shift hadm' ht₀
  have hne_s : sol_s 0 ≠ (p.k, p.k) := by simpa [sol_s] using hne0
  have hper_s : ∀ t : ℝ, 0 ≤ t → sol_s (t + T') = sol_s t := by
    intro t ht
    dsimp only [sol_s]
    have heq : t + T' + t₀ = (t + t₀) + T' := by ring
    rw [heq, hper' _ (add_nonneg ht ht₀)]
  have hcont_s : ContinuousOn sol_s (Ici 0) := by
    rcases admissible_ac hadm_s with ⟨_, _, hx_ac, hy_ac, _⟩
    exact hx_ac.continuousOn_Ici.prodMk hy_ac.continuousOn_Ici
  calc sol' '' Ici (0 : ℝ)
      = sol_s '' Ici (0 : ℝ) := (shift_image_of_periodic hT' ht₀ hper').symm
    _ = omegaLimit sol_s := (omegaLimit_of_periodic hT' hcont_s hper_s).symm
    _ = Gamma p := omegaLimit_eq_Gamma hadm_s hne_s

end FE277

#print axioms FE277.fe277_main
