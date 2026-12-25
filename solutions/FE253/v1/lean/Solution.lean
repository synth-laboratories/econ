import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal NNReal

namespace FE253

set_option Elab.async false
set_option linter.all false

private lemma tendsto_one_div_succ :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
  (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-! ## Section 1: Elementary Real Calculus and Alternating Taylor Bounds -/

noncomputable def alternatingExpPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-x) ^ k / (k.factorial : ℝ)

private lemma hasDerivAt_alternatingExpPoly_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (alternatingExpPoly (n + 1)) (-alternatingExpPoly n x) x := by
  have heq : alternatingExpPoly (n + 1) =
      fun y => (∑ k ∈ Finset.range n, (-y) ^ (k + 1) / ((k + 1).factorial : ℝ)) + 1 := by
    ext y
    unfold alternatingExpPoly
    rw [Finset.sum_range_succ']
    simp
  rw [heq]
  have hsum : HasDerivAt
      (fun y => ∑ k ∈ Finset.range n, (-y) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (∑ k ∈ Finset.range n, -((-x) ^ k / (k.factorial : ℝ))) x := by
    apply HasDerivAt.fun_sum
    intro k _
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun y : ℝ => (-y) ^ (k + 1))
        ((k + 1 : ℕ) * (-x) ^ k * (-1)) x := h1.pow (k + 1)
    have h3 := h2.div_const ((k + 1).factorial : ℝ)
    refine h3.congr_deriv (Eq.symm ?_)
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [mul_neg_one, neg_div, mul_div_mul_left _ _ hpos]
  have hconst := hsum.add_const (1 : ℝ)
  simpa [alternatingExpPoly, Finset.sum_neg_distrib] using hconst

private lemma alternatingExpPoly_succ_zero (n : ℕ) :
    alternatingExpPoly (n + 1) 0 = 1 := by
  unfold alternatingExpPoly
  rw [Finset.sum_range_succ']
  simp

private lemma altRem_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1 : ℝ) ^ n * (Real.exp (-x) - alternatingExpPoly n x) := by
  induction n generalizing x with
  | zero =>
    simp [alternatingExpPoly]
    positivity
  | succ n ih =>
    let g : ℝ → ℝ := fun y => (-1 : ℝ) ^ (n + 1) * (Real.exp (-y) - alternatingExpPoly (n + 1) y)
    have hg0 : g 0 = 0 := by
      simp [g, alternatingExpPoly_succ_zero]
    have hg_deriv : ∀ y : ℝ, HasDerivAt g
        ((-1 : ℝ) ^ n * (Real.exp (-y) - alternatingExpPoly n y)) y := by
      intro y
      have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-y) * (-1)) y :=
        (hasDerivAt_id y).neg.exp
      have hp := hasDerivAt_alternatingExpPoly_succ n y
      have hsub := he.sub hp
      have hmul := hsub.const_mul ((-1 : ℝ) ^ (n + 1))
      refine hmul.congr_deriv (Eq.symm ?_)
      rw [pow_succ, mul_assoc, mul_neg_one, sub_neg_eq_add, neg_one_mul, neg_add, neg_neg, sub_eq_add_neg]
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun y _ => (hg_deriv y).continuousAt.continuousWithinAt
      · exact fun y _ => (hg_deriv y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hg_deriv y).deriv]
        exact ih (le_of_lt hy)
    have hle := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    rw [hg0] at hle
    exact hle

lemma alternatingExpPoly_even_le_exp_neg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    alternatingExpPoly (2 * m) x ≤ Real.exp (-x) := by
  have h := altRem_nonneg (2 * m) hx
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at h
  exact sub_nonneg.mp h

lemma exp_neg_le_alternatingExpPoly_odd (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ alternatingExpPoly (2 * m + 1) x := by
  have h := altRem_nonneg (2 * m + 1) hx
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_sub] at h
  exact sub_nonneg.mp h

lemma one_sub_le_exp_neg {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ Real.exp (-x) := by
  have h := alternatingExpPoly_even_le_exp_neg 1 hx
  simp only [alternatingExpPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
  assumption

lemma exp_neg_le_one_sub_add_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := exp_neg_le_alternatingExpPoly_odd 1 hx
  simp only [alternatingExpPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
  norm_num [Nat.factorial] at h
  assumption




/-! ## Section 2: 1D and d-Dimensional Gaussian Integrals and Fourier Transform -/

private lemma integrableOn_exp_mul_Ioi {a : ℝ} (ha : a < 0) (c : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Set.Ioi c) volume := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (-Real.exp (a * c) / a) c
    (fun _ => (Real.continuous_exp.comp (continuous_const.mul continuous_id)).integrableOn_Ioc)
    tendsto_id ?_
  have hval : ∀ b : ℝ, ∫ x in c..b, ‖Real.exp (a * x)‖ = (Real.exp (a * b) - Real.exp (a * c)) / a := fun b => by
    have hnorm : (fun x : ℝ => ‖Real.exp (a * x)‖) = fun x => Real.exp (a * x) :=
      funext fun x => Real.norm_of_nonneg (Real.exp_pos _).le
    rw [hnorm]
    have hd : ∀ x ∈ Set.uIcc c b, HasDerivAt (fun t : ℝ => Real.exp (a * t) / a) (Real.exp (a * x)) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => a * t) a x := by simpa using (hasDerivAt_id x).const_mul a
      exact (h1.exp.div_const a).congr_deriv (by rw [mul_div_cancel_right₀ _ ha.ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable c b), sub_div]
  simp_rw [hval]
  have h1 : Tendsto (fun b : ℝ => a * b) atTop atBot := Tendsto.const_mul_atTop_of_neg ha tendsto_id
  simpa using ((Real.tendsto_exp_atBot.comp h1).sub tendsto_const_nhds).div_const a

private lemma neg_div_eq_neg_inv_mul (u c : ℝ) : -(u ^ 2) / c = -c⁻¹ * u ^ 2 := by
  rw [neg_div, div_eq_inv_mul, neg_mul]

lemma integrable_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) volume :=
  _root_.integrable_exp_neg_mul_sq ha

private lemma integral_exp_neg_mul_sq_mul_cos_and_sin {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.cos (b * x) =
      Real.sqrt (Real.pi / a) * Real.exp (-b ^ 2 / (4 * a))) ∧
    (∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.sin (b * x) = 0) := by
  have hq := _root_.integral_cexp_quadratic (b := -(a : ℂ)) (by simpa using ha) ((b : ℂ) * Complex.I) 0
  have hint : Integrable (fun x : ℝ => Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + ((b : ℂ) * Complex.I) * (x : ℂ) + 0)) volume :=
    integrable_cexp_quadratic (by simpa using ha) _ _
  have hfun : ∀ x : ℝ,
      Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + ((b : ℂ) * Complex.I) * (x : ℂ) + 0) =
        ↑(Real.exp (-a * x ^ 2) * Real.cos (b * x)) +
        ↑(Real.exp (-a * x ^ 2) * Real.sin (b * x)) * Complex.I := fun x => by
    rw [add_zero, Complex.exp_add, show -(a : ℂ) * (x : ℂ) ^ 2 = ↑(-a * x ^ 2) by push_cast; rfl,
      ← Complex.ofReal_exp, show ((b : ℂ) * Complex.I) * (x : ℂ) = ↑(b * x) * Complex.I by
        push_cast; rw [mul_right_comm], Complex.exp_mul_I, mul_add, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have hrhs : (↑Real.pi / -(-(a : ℂ))) ^ ((1 : ℂ) / 2) *
      Complex.exp (0 - ((b : ℂ) * Complex.I) ^ 2 / (4 * -(a : ℂ))) =
      ↑(Real.sqrt (Real.pi / a) * Real.exp (-b ^ 2 / (4 * a))) := by
    rw [neg_neg, ← Complex.ofReal_div,
      show (1 : ℂ) / 2 = ↑((1 / 2 : ℝ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ha.le), ← Real.sqrt_eq_rpow,
      zero_sub, mul_pow, Complex.I_sq, mul_neg_one, neg_div, neg_neg, mul_neg, div_neg,
      show -((b : ℂ) ^ 2 / (4 * (a : ℂ))) = ↑((-b ^ 2 / (4 * a) : ℝ)) by push_cast; rw [neg_div],
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [hrhs] at hq
  constructor
  · have hre := congrArg Complex.re hq
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint, Complex.ofReal_re] at hre
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).symm.trans hre
    rw [Complex.reCLM_apply, hfun x, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
  · have him := congrArg Complex.im hq
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint, Complex.ofReal_im] at him
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).symm.trans him
    rw [Complex.imCLM_apply, hfun x, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]

lemma integral_exp_neg_mul_sq_mul_cos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.cos (b * x) =
      Real.sqrt (Real.pi / a) * Real.exp (-b ^ 2 / (4 * a)) :=
  (integral_exp_neg_mul_sq_mul_cos_and_sin ha b).1

lemma integrable_pi_exp_neg_mul_sq {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : Fin d → ℝ => Real.exp (-a * ∑ j, (y j) ^ 2)) volume := by
  have h1 := (GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := Fin d) (b := (a : ℂ)) (by simpa using ha) 0).norm
  refine h1.congr (ae_of_all _ fun y => ?_)
  dsimp only
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    show -(a : ℂ) * ∑ j, (y j : ℂ) ^ 2 = ↑(-a * ∑ j, (y j) ^ 2) by push_cast; rfl,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma integral_pi_exp_neg_mul_sq_mul_cos_and_sin {d : ℕ} {a : ℝ} (ha : 0 < a) (b : Fin d → ℝ) :
    (∫ x : Fin d → ℝ, Real.exp (-a * ∑ i, (x i) ^ 2) * Real.cos (∑ i, b i * x i) =
      (Real.sqrt (Real.pi / a)) ^ d * Real.exp (-(∑ i, (b i) ^ 2) / (4 * a))) ∧
    (∫ x : Fin d → ℝ, Real.exp (-a * ∑ i, (x i) ^ 2) * Real.sin (∑ i, b i * x i) = 0) := by
  have hq := GaussianFourier.integral_cexp_neg_mul_sum_add (b := (a : ℂ)) (by simpa using ha)
    (fun i : Fin d => (b i : ℂ) * Complex.I)
  have hint : Integrable (fun v : Fin d → ℝ =>
      Complex.exp (-(a : ℂ) * ∑ i, (v i : ℂ) ^ 2 + ∑ i, ((b i : ℂ) * Complex.I) * (v i : ℂ))) volume :=
    GaussianFourier.integrable_cexp_neg_mul_sum_add (by simpa using ha) _
  have hfun : ∀ x : Fin d → ℝ,
      Complex.exp (-(a : ℂ) * ∑ i, (x i : ℂ) ^ 2 + ∑ i, ((b i : ℂ) * Complex.I) * (x i : ℂ)) =
        ↑(Real.exp (-a * ∑ i, (x i) ^ 2) * Real.cos (∑ i, b i * x i)) +
        ↑(Real.exp (-a * ∑ i, (x i) ^ 2) * Real.sin (∑ i, b i * x i)) * Complex.I := fun x => by
    rw [Complex.exp_add,
      show -(a : ℂ) * ∑ i, (x i : ℂ) ^ 2 = ↑(-a * ∑ i, (x i) ^ 2) by push_cast; rfl,
      ← Complex.ofReal_exp,
      show ∑ i : Fin d, ((b i : ℂ) * Complex.I) * (x i : ℂ) = ↑(∑ i, b i * x i) * Complex.I by
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.ofReal_mul, mul_right_comm],
      Complex.exp_mul_I, mul_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have hrhs : (↑Real.pi / (a : ℂ)) ^ ((Fintype.card (Fin d) : ℂ) / 2) *
      Complex.exp ((∑ i : Fin d, ((b i : ℂ) * Complex.I) ^ 2) / (4 * (a : ℂ))) =
      ↑((Real.sqrt (Real.pi / a)) ^ d * Real.exp (-(∑ i, (b i) ^ 2) / (4 * a))) := by
    rw [Fintype.card_fin, ← Complex.ofReal_div,
      show (d : ℂ) / 2 = ↑((d : ℝ) / 2) by push_cast; rfl,
      ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ha.le),
      show (d : ℝ) / 2 = (1 / 2 : ℝ) * (d : ℝ) by rw [one_div_mul_eq_div],
      Real.rpow_mul (div_nonneg Real.pi_pos.le ha.le), ← Real.sqrt_eq_rpow, Real.rpow_natCast,
      show ∑ i : Fin d, ((b i : ℂ) * Complex.I) ^ 2 = -↑(∑ i : Fin d, (b i) ^ 2) by
        rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, Complex.I_sq, mul_neg_one, Complex.ofReal_pow],
      show -↑(∑ i : Fin d, (b i) ^ 2) / (4 * (a : ℂ)) = ↑((-(∑ i : Fin d, (b i) ^ 2) / (4 * a) : ℝ)) by
        push_cast; rfl,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [hrhs] at hq
  constructor
  · have hre := congrArg Complex.re hq
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint, Complex.ofReal_re] at hre
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).symm.trans hre
    rw [Complex.reCLM_apply, hfun x, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
  · have him := congrArg Complex.im hq
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint, Complex.ofReal_im] at him
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).symm.trans him
    rw [Complex.imCLM_apply, hfun x, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]

lemma integral_pi_exp_neg_mul_sq {d : ℕ} {a : ℝ} (ha : 0 < a) :
    ∫ x : Fin d → ℝ, Real.exp (-a * ∑ i, (x i) ^ 2) = (Real.sqrt (Real.pi / a)) ^ d := by
  have h := (integral_pi_exp_neg_mul_sq_mul_cos_and_sin (d := d) ha (fun _ => 0)).1
  simpa using h

/-! ### Standard Normal PDF/CDF and 1D Gaussian Measure -/

noncomputable def stdNormalPDF (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)

noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  ∫ t in Set.Iic z, stdNormalPDF t

noncomputable def gaussianPDF (m v t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-((t - m) ^ 2) / (2 * v))

noncomputable def gaussianMeasure (m v : ℝ) : Measure ℝ :=
  if 0 < v then
    volume.withDensity (fun t => ENNReal.ofReal (gaussianPDF m v t))
  else
    Measure.dirac m

@[fun_prop]
lemma continuous_stdNormalPDF : Continuous stdNormalPDF := by
  unfold stdNormalPDF; fun_prop

@[fun_prop]
lemma continuous_gaussianPDF (m v : ℝ) : Continuous (gaussianPDF m v) := by
  unfold gaussianPDF; fun_prop

lemma stdNormalPDF_pos (t : ℝ) : 0 < stdNormalPDF t := by
  unfold stdNormalPDF; positivity

lemma integrable_stdNormalPDF : Integrable stdNormalPDF volume := by
  have h : stdNormalPDF = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; unfold stdNormalPDF; rw [neg_div_eq_neg_inv_mul, one_div]
  rw [h]; exact (_root_.integrable_exp_neg_mul_sq (by norm_num)).const_mul _

lemma integral_stdNormalPDF : ∫ t : ℝ, stdNormalPDF t = 1 := by
  have h : stdNormalPDF = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; unfold stdNormalPDF; rw [neg_div_eq_neg_inv_mul, one_div]
  rw [h, integral_const_mul, _root_.integral_gaussian,
    show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by rw [one_div, div_inv_eq_mul, mul_comm],
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

lemma stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  intro a b hab
  unfold stdNormalCDF
  rw [← Set.Iic_union_Ioc_eq_Iic hab.le, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn]
  have hpos : 0 < ∫ t in Set.Ioc a b, stdNormalPDF t := by
    rw [← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_pos hab continuous_stdNormalPDF.continuousOn
      (fun t _ => (stdNormalPDF_pos t).le) ⟨a, Set.left_mem_Icc.mpr hab.le, stdNormalPDF_pos a⟩
  exact lt_add_of_pos_right _ hpos

lemma stdNormalCDF_continuous : Continuous stdNormalCDF := by
  have h : ∀ z : ℝ, stdNormalCDF z = stdNormalCDF 0 + ∫ t in (0 : ℝ)..z, stdNormalPDF t := by
    intro z; unfold stdNormalCDF
    by_cases hz : 0 ≤ z
    · rw [intervalIntegral.integral_of_le hz,
        ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn,
        Set.Iic_union_Ioc_eq_Iic hz]
    · push Not at hz
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hz.le]
      have hu : ∫ t in Set.Iic z ∪ Set.Ioc z 0, stdNormalPDF t =
          (∫ t in Set.Iic z, stdNormalPDF t) + ∫ t in Set.Ioc z 0, stdNormalPDF t :=
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn
      rw [Set.Iic_union_Ioc_eq_Iic hz.le] at hu
      rw [hu, add_neg_cancel_right]
  rw [show stdNormalCDF = fun z => stdNormalCDF 0 + ∫ t in (0 : ℝ)..z, stdNormalPDF t from funext h]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => integrable_stdNormalPDF.intervalIntegrable) 0)

lemma one_sub_stdNormalCDF_div_strictMono {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictMonoOn (fun s : ℝ => 1 - stdNormalCDF (Δ / s)) (Set.Ioi 0) :=
  fun _ hs₁ _ _ hlt => sub_lt_sub_left (stdNormalCDF_strictMono (div_lt_div_of_pos_left hΔ (Set.mem_Ioi.mp hs₁) hlt)) 1

lemma gaussianPDF_pos {m v : ℝ} (hv : 0 < v) (t : ℝ) : 0 < gaussianPDF m v t := by
  unfold gaussianPDF; positivity

lemma integrable_gaussianPDF {m v : ℝ} (hv : 0 < v) : Integrable (gaussianPDF m v) volume := by
  have h := (_root_.integrable_exp_neg_mul_sq (b := (2 * v)⁻¹) (by positivity)).comp_sub_right m
  have heq : gaussianPDF m v = fun t => (Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(2 * v)⁻¹ * (t - m) ^ 2) := by
    ext t; unfold gaussianPDF; rw [neg_div_eq_neg_inv_mul]
  rw [heq]; exact h.const_mul _

lemma integral_gaussianPDF {m v : ℝ} (hv : 0 < v) : ∫ t : ℝ, gaussianPDF m v t = 1 := by
  have heq : gaussianPDF m v = fun t => (Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(2 * v)⁻¹ * (t - m) ^ 2) := by
    ext t; unfold gaussianPDF; rw [neg_div_eq_neg_inv_mul]
  rw [heq, integral_const_mul, integral_sub_right_eq_self (fun t => Real.exp (-(2 * v)⁻¹ * t ^ 2)) m,
    _root_.integral_gaussian,
    show Real.pi / (2 * v)⁻¹ = 2 * Real.pi * v by rw [div_inv_eq_mul]; ac_rfl,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

instance isProbabilityMeasure_gaussianMeasure (m v : ℝ) :
    IsProbabilityMeasure (gaussianMeasure m v) := by
  unfold gaussianMeasure
  split_ifs with hv
  · constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDF hv)
        (ae_of_all _ fun t => (gaussianPDF_pos hv t).le), integral_gaussianPDF hv, ENNReal.ofReal_one]
  · infer_instance

lemma gaussianMeasure_Iic_pos {m v : ℝ} (hv : 0 < v) (a : ℝ) :
    gaussianMeasure m v (Set.Iic a) = ENNReal.ofReal (stdNormalCDF ((a - m) / Real.sqrt v)) := by
  unfold gaussianMeasure
  simp only [hv, ↓reduceIte]
  rw [withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDF hv).integrableOn
      (ae_of_all _ fun t => (gaussianPDF_pos hv t).le)]
  congr 1; unfold stdNormalCDF
  have hshift : ∫ t in Set.Iic a, gaussianPDF m v t =
      ∫ u in Set.Iic (a - m), (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(u ^ 2) / (2 * v)) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_sub_right_eq_self (μ := volume)
        (Set.indicator (Set.Iic (a - m))
          (fun u : ℝ => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(u ^ 2) / (2 * v)))) m]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hiff : t ≤ a ↔ t - m ≤ a - m := (sub_le_sub_iff_right m).symm
    by_cases ht : t ≤ a
    · simp [Set.indicator_of_mem, Set.mem_Iic, ht, hiff.mp ht, gaussianPDF]
    · simp [Set.indicator_of_notMem, Set.mem_Iic, ht, mt hiff.mpr ht]
  have hsr : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hcomp : (Real.sqrt v)⁻¹ * ∫ u in Set.Iic (a - m), stdNormalPDF ((Real.sqrt v)⁻¹ * u) =
      ∫ t in Set.Iic ((a - m) / Real.sqrt v), stdNormalPDF t := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
    have hmul := Measure.integral_comp_mul_left
      (Set.indicator (Set.Iic ((a - m) / Real.sqrt v)) stdNormalPDF) ((Real.sqrt v)⁻¹)
    have hfun : (fun u : ℝ => Set.indicator (Set.Iic (a - m)) (fun u => stdNormalPDF ((Real.sqrt v)⁻¹ * u)) u) =
        fun u => Set.indicator (Set.Iic ((a - m) / Real.sqrt v)) stdNormalPDF ((Real.sqrt v)⁻¹ * u) := by
      ext u
      have hiff : u ≤ a - m ↔ (Real.sqrt v)⁻¹ * u ≤ (a - m) / Real.sqrt v := by
        rw [div_eq_inv_mul]; exact (mul_le_mul_iff_right₀ (inv_pos.mpr hsr)).symm
      by_cases hu : u ≤ a - m
      · simp [Set.indicator_of_mem, Set.mem_Iic, hu, hiff.mp hu]
      · simp [Set.indicator_of_notMem, Set.mem_Iic, hu, mt hiff.mpr hu]
    rw [hfun, hmul, smul_eq_mul, inv_inv, abs_of_pos hsr,
      ← mul_assoc, inv_mul_cancel₀ hsr.ne', one_mul]
  have hpdf : ∀ u : ℝ, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(u ^ 2) / (2 * v)) =
      (Real.sqrt v)⁻¹ * stdNormalPDF ((Real.sqrt v)⁻¹ * u) := fun u => by
    unfold stdNormalPDF
    rw [← mul_assoc, ← mul_inv,
      show Real.sqrt v * Real.sqrt (2 * Real.pi) = Real.sqrt (2 * Real.pi * v) by
        rw [← Real.sqrt_mul hv.le, mul_comm]]
    congr 2
    rw [mul_pow, inv_pow, Real.sq_sqrt hv.le, ← div_eq_inv_mul, neg_div, neg_div, div_div, mul_comm v 2]
  rw [hshift, setIntegral_congr_fun measurableSet_Iic (fun u _ => hpdf u), integral_const_mul, hcomp]

lemma gaussianMeasure_Ici_pos {m v : ℝ} (hv : 0 < v) (a : ℝ) :
    gaussianMeasure m v (Set.Ici a) = ENNReal.ofReal (1 - stdNormalCDF ((a - m) / Real.sqrt v)) := by
  have hnull : gaussianMeasure m v {a} = 0 := by
    unfold gaussianMeasure; simp only [hv, ↓reduceIte]
    rw [withDensity_apply _ (measurableSet_singleton a), Measure.restrict_singleton,
      Real.volume_singleton, zero_smul, lintegral_zero_measure]
  have hIoi : gaussianMeasure m v (Set.Ioi a) = ENNReal.ofReal (1 - stdNormalCDF ((a - m) / Real.sqrt v)) := by
    have h1 : gaussianMeasure m v (Set.Iic a)ᶜ =
        gaussianMeasure m v Set.univ - gaussianMeasure m v (Set.Iic a) :=
      measure_compl measurableSet_Iic (measure_ne_top (gaussianMeasure m v) (Set.Iic a))
    rw [Set.compl_Iic, measure_univ, gaussianMeasure_Iic_pos hv a] at h1
    have h0 : 0 ≤ stdNormalCDF ((a - m) / Real.sqrt v) :=
      setIntegral_nonneg measurableSet_Iic (fun t _ => (stdNormalPDF_pos t).le)
    rw [h1, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ h0]
  have hunion : Set.Ici a = {a} ∪ Set.Ioi a := by ext x; simp [le_iff_eq_or_lt]
  rw [hunion, measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioi,
    hnull, zero_add, hIoi]

private lemma integral_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => u ^ 2 * Real.exp (-a * u ^ 2)) volume ∧
    ∫ u : ℝ, u ^ 2 * Real.exp (-a * u ^ 2) = (1 / (2 * a)) * Real.sqrt (Real.pi / a) := by
  have hint_u2 : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-a * u ^ 2)) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq ha (s := 2) (by norm_num)).congr
      (ae_of_all _ fun u => by dsimp only; rw [Real.rpow_two])
  refine ⟨hint_u2, ?_⟩
  let g : ℝ → ℝ := fun u => -(1 / (2 * a)) * u * Real.exp (-a * u ^ 2)
  let f' : ℝ → ℝ := fun u => u ^ 2 * Real.exp (-a * u ^ 2) - (1 / (2 * a)) * Real.exp (-a * u ^ 2)
  have hf'_int : Integrable f' volume := hint_u2.sub ((_root_.integrable_exp_neg_mul_sq ha).const_mul _)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (f' u) u := fun u => by
    have h1d : HasDerivAt (fun y : ℝ => -(1 / (2 * a)) * y) (-(1 / (2 * a))) u := by
      simpa using (hasDerivAt_id u).const_mul (-(1 / (2 * a)))
    have h2d : HasDerivAt (fun y : ℝ => Real.exp (-a * y ^ 2)) (Real.exp (-a * u ^ 2) * (-a * (2 * u))) u := by
      have h0 : HasDerivAt (fun y : ℝ => -a * y ^ 2) (-a * (2 * u)) u := by
        refine ((hasDerivAt_pow 2 u).const_mul (-a)).congr_deriv (Eq.symm ?_); norm_num
      exact h0.exp
    refine (h1d.mul h2d).congr_deriv ?_
    dsimp only [f']
    have hc : -(1 / (2 * a)) * (-a * 2) = 1 := by
      rw [neg_mul a 2, neg_mul_neg, mul_comm a 2, one_div_mul_cancel (mul_ne_zero two_ne_zero ha.ne')]
    have ht1 : -(1 / (2 * a)) * u * (Real.exp (-a * u ^ 2) * (-a * (2 * u))) = u ^ 2 * Real.exp (-a * u ^ 2) := by
      calc -(1 / (2 * a)) * u * (Real.exp (-a * u ^ 2) * (-a * (2 * u)))
          = (-(1 / (2 * a)) * (-a * 2)) * (u * u) * Real.exp (-a * u ^ 2) := by ac_rfl
        _ = u ^ 2 * Real.exp (-a * u ^ 2) := by rw [hc, one_mul, sq]
    rw [ht1, neg_mul, add_comm, ← sub_eq_add_neg]
  have hftc : ∀ R : ℝ, ∫ u in (-R)..R, f' u = g R - g (-R) := fun R =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg_deriv u) hf'_int.intervalIntegrable
  have hLHS := intervalIntegral_tendsto_integral hf'_int tendsto_neg_atTop_atBot tendsto_id
  have hRHS : Tendsto (fun R : ℝ => g R - g (-R)) atTop (nhds 0) := by
    have h_u_exp : Tendsto (fun R : ℝ => R * Real.exp (-a * R ^ 2)) atTop (nhds 0) := by
      have h0 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := a) ha (s := 1)).trans_tendsto
        (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) tendsto_id))
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
      rw [Real.rpow_one]
    have hdiff : (fun R : ℝ => g R - g (-R)) = fun R => -(1 / a) * (R * Real.exp (-a * R ^ 2)) := by
      ext R; simp only [g, neg_sq, mul_neg, neg_mul, sub_neg_eq_add]
      rw [← neg_add, ← two_mul, ← mul_assoc, ← mul_assoc,
        show 2 * (1 / (2 * a)) = 1 / a by rw [mul_one_div, div_mul_eq_div_div, div_self two_ne_zero],
        mul_assoc]
    rw [hdiff]; simpa using h_u_exp.const_mul (-(1 / a))
  have hint_zero : ∫ u : ℝ, f' u = 0 :=
    tendsto_nhds_unique (by simpa [hftc] using hLHS) hRHS
  rw [integral_sub hint_u2 ((_root_.integrable_exp_neg_mul_sq ha).const_mul _),
    integral_const_mul, _root_.integral_gaussian a] at hint_zero
  exact sub_eq_zero.mp hint_zero

lemma gaussianMeasure_mean_and_var {m v : ℝ} (hv : 0 ≤ v) :
    (Integrable (fun x : ℝ => x) (gaussianMeasure m v)) ∧
    (Integrable (fun x : ℝ => x ^ 2) (gaussianMeasure m v)) ∧
    (∫ x : ℝ, x ∂(gaussianMeasure m v) = m) ∧
    (∫ x : ℝ, (x - m) ^ 2 ∂(gaussianMeasure m v) = v) := by
  unfold gaussianMeasure
  by_cases hvp : 0 < v
  · simp only [hvp, ↓reduceIte]
    have ha : 0 < (2 * v)⁻¹ := by positivity
    have hwd : Measurable (fun t => ENNReal.ofReal (gaussianPDF m v t)) :=
      (continuous_gaussianPDF m v).measurable.ennreal_ofReal
    have h1 : Integrable (fun x : ℝ => (x - m) * gaussianPDF m v x) volume := by
      have hb := (_root_.integrable_mul_exp_neg_mul_sq ha).comp_sub_right m
      have hrew : (fun x : ℝ => (x - m) * gaussianPDF m v x) =
          fun x => (Real.sqrt (2 * Real.pi * v))⁻¹ * ((x - m) * Real.exp (-(2 * v)⁻¹ * (x - m) ^ 2)) := by
        ext x; unfold gaussianPDF; rw [neg_div_eq_neg_inv_mul, mul_left_comm]
      rw [hrew]; exact hb.const_mul _
    have h2 : Integrable (fun x : ℝ => (x - m) ^ 2 * gaussianPDF m v x) volume := by
      have hb := (integral_sq_mul_exp_neg_mul_sq ha).1.comp_sub_right m
      have hrew : (fun x : ℝ => (x - m) ^ 2 * gaussianPDF m v x) =
          fun x => (Real.sqrt (2 * Real.pi * v))⁻¹ * ((x - m) ^ 2 * Real.exp (-(2 * v)⁻¹ * (x - m) ^ 2)) := by
        ext x; unfold gaussianPDF; rw [neg_div_eq_neg_inv_mul, mul_left_comm]
      rw [hrew]; exact hb.const_mul _
    have hint_x : Integrable (fun x : ℝ => x)
        (volume.withDensity (fun t => ENNReal.ofReal (gaussianPDF m v t))) := by
      rw [integrable_withDensity_iff hwd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have heq : (fun x : ℝ => x * (ENNReal.ofReal (gaussianPDF m v x)).toReal) =
          fun x => (x - m) * gaussianPDF m v x + m * gaussianPDF m v x := by
        ext x; rw [ENNReal.toReal_ofReal (gaussianPDF_pos hvp x).le, ← add_mul, sub_add_cancel]
      rw [heq]; exact h1.add ((integrable_gaussianPDF hvp).const_mul m)
    have hint_x2 : Integrable (fun x : ℝ => x ^ 2)
        (volume.withDensity (fun t => ENNReal.ofReal (gaussianPDF m v t))) := by
      rw [integrable_withDensity_iff hwd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have heq : (fun x : ℝ => x ^ 2 * (ENNReal.ofReal (gaussianPDF m v x)).toReal) =
          fun x => (x - m) ^ 2 * gaussianPDF m v x +
            (2 * m) * ((x - m) * gaussianPDF m v x) + m ^ 2 * gaussianPDF m v x := by
        ext x
        have hx2 : x ^ 2 = (x - m) ^ 2 + (2 * m) * (x - m) + m ^ 2 := by
          have := add_sq (x - m) m
          rw [sub_add_cancel, mul_right_comm 2 (x - m) m] at this; exact this
        rw [ENNReal.toReal_ofReal (gaussianPDF_pos hvp x).le, hx2, add_mul, add_mul, mul_assoc]
      rw [heq]; exact (h2.add (h1.const_mul (2 * m))).add ((integrable_gaussianPDF hvp).const_mul (m ^ 2))
    have hmean0 : ∫ x : ℝ, (x - m) * gaussianPDF m v x = 0 := by
      change ∫ x : ℝ, (x - m) * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-((x - m) ^ 2) / (2 * v))) = 0
      rw [integral_sub_right_eq_self (μ := volume) (fun u : ℝ =>
        u * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(u ^ 2) / (2 * v)))) m]
      have hneg := integral_neg_eq_self (fun u : ℝ =>
        u * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(u ^ 2) / (2 * v)))) volume
      have hodd : (fun u : ℝ => (-u) * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-((-u) ^ 2) / (2 * v)))) =
          fun u => -(u * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(u ^ 2) / (2 * v)))) := by
        ext u; rw [neg_sq, neg_mul]
      rw [hodd, integral_neg] at hneg
      exact eq_zero_of_neg_eq hneg
    have hmean : ∫ x : ℝ, x ∂(volume.withDensity (fun t => ENNReal.ofReal (gaussianPDF m v t))) = m := by
      rw [integral_withDensity_eq_integral_toReal_smul hwd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have heq : (fun x : ℝ => (ENNReal.ofReal (gaussianPDF m v x)).toReal • x) =
          fun x => (x - m) * gaussianPDF m v x + m * gaussianPDF m v x := by
        ext x; rw [ENNReal.toReal_ofReal (gaussianPDF_pos hvp x).le, smul_eq_mul, mul_comm, ← add_mul, sub_add_cancel]
      rw [heq, integral_add h1 ((integrable_gaussianPDF hvp).const_mul m), hmean0, zero_add,
        integral_const_mul, integral_gaussianPDF hvp, mul_one]
    have hvar : ∫ x : ℝ, (x - m) ^ 2 ∂(volume.withDensity (fun t => ENNReal.ofReal (gaussianPDF m v t))) = v := by
      rw [integral_withDensity_eq_integral_toReal_smul hwd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have heq : (fun x : ℝ => (ENNReal.ofReal (gaussianPDF m v x)).toReal • (x - m) ^ 2) =
          fun x => (x - m) ^ 2 * gaussianPDF m v x := by
        ext x; rw [ENNReal.toReal_ofReal (gaussianPDF_pos hvp x).le, smul_eq_mul, mul_comm]
      rw [heq]
      have h2' : ∫ x : ℝ, (x - m) ^ 2 * gaussianPDF m v x =
          (Real.sqrt (2 * Real.pi * v))⁻¹ * ∫ u : ℝ, u ^ 2 * Real.exp (-(2 * v)⁻¹ * u ^ 2) := by
        change ∫ x : ℝ, (x - m) ^ 2 * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-((x - m) ^ 2) / (2 * v))) = _
        rw [integral_sub_right_eq_self (μ := volume) (fun u : ℝ =>
          u ^ 2 * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(u ^ 2) / (2 * v)))) m, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        dsimp only; rw [neg_div_eq_neg_inv_mul, mul_left_comm]
      rw [h2', (integral_sq_mul_exp_neg_mul_sq ha).2,
        show Real.pi / (2 * v)⁻¹ = 2 * Real.pi * v by rw [div_inv_eq_mul]; ac_rfl,
        show 1 / (2 * (2 * v)⁻¹) = v by rw [one_div, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul],
        mul_left_comm, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_one]
    exact ⟨hint_x, hint_x2, hmean, hvar⟩
  · simp only [hvp, ↓reduceIte]
    have hv0 : v = 0 := le_antisymm (not_lt.mp hvp) hv
    subst hv0
    exact ⟨integrable_dirac (by norm_num), integrable_dirac (by norm_num), by simp, by simp⟩

lemma gaussianMeasure_cos_and_sin {m v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    (∫ x : ℝ, Real.cos (t * x) ∂(gaussianMeasure m v) = Real.exp (-(t ^ 2 * v) / 2) * Real.cos (t * m)) ∧
    (∫ x : ℝ, Real.sin (t * x) ∂(gaussianMeasure m v) = Real.exp (-(t ^ 2 * v) / 2) * Real.sin (t * m)) := by
  unfold gaussianMeasure
  by_cases hvp : 0 < v
  · simp only [hvp, ↓reduceIte]
    have hwd : Measurable (fun x => ENNReal.ofReal (gaussianPDF m v x)) :=
      (continuous_gaussianPDF m v).measurable.ennreal_ofReal
    have ha : 0 < (2 * v)⁻¹ := by positivity
    have hinv_sr : (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.sqrt (Real.pi / (2 * v)⁻¹) = 1 := by
      rw [show Real.pi / (2 * v)⁻¹ = 2 * Real.pi * v by rw [div_inv_eq_mul]; ac_rfl,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
    have hexp_eq : -t ^ 2 / (4 * (2 * v)⁻¹) = -(t ^ 2 * v) / 2 := by
      rw [neg_div, neg_div, div_eq_mul_inv, mul_inv, inv_inv, mul_comm (4 : ℝ)⁻¹, ← mul_assoc,
        mul_assoc (t ^ 2), show (2 : ℝ) * v * 4⁻¹ = v / 2 by
          rw [mul_right_comm, show (2 : ℝ) * 4⁻¹ = 2⁻¹ by norm_num, mul_comm, div_eq_mul_inv],
        mul_div_assoc]
    have hcs := integral_exp_neg_mul_sq_mul_cos_and_sin ha t
    have hc_int : Integrable (fun u : ℝ => Real.exp (-(2 * v)⁻¹ * u ^ 2) * Real.cos (t * u)) volume :=
      (_root_.integrable_exp_neg_mul_sq ha).mono' (by fun_prop) (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
    have hs_int : Integrable (fun u : ℝ => Real.exp (-(2 * v)⁻¹ * u ^ 2) * Real.sin (t * u)) volume :=
      (_root_.integrable_exp_neg_mul_sq ha).mono' (by fun_prop) (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _))
    have hshift : ∀ g : ℝ → ℝ, ∫ x : ℝ, g x ∂(volume.withDensity fun x => ENNReal.ofReal (gaussianPDF m v x)) =
        (Real.sqrt (2 * Real.pi * v))⁻¹ * ∫ u : ℝ, Real.exp (-(2 * v)⁻¹ * u ^ 2) * g (u + m) := fun g => by
      rw [integral_withDensity_eq_integral_toReal_smul hwd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        ← integral_add_right_eq_self (μ := volume) _ m, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussianPDF_pos hvp _).le, smul_eq_mul, gaussianPDF,
        add_sub_cancel_right, neg_div_eq_neg_inv_mul, mul_assoc]
    have hcancel : ∀ a b : ℝ, (Real.sqrt (2 * Real.pi * v))⁻¹ * (a * (Real.sqrt (Real.pi / (2 * v)⁻¹) * b)) = b * a := fun a b => by
      rw [mul_left_comm a, ← mul_assoc, hinv_sr, one_mul, mul_comm]
    constructor
    · rw [hshift]
      have hadd : (fun u : ℝ => Real.exp (-(2 * v)⁻¹ * u ^ 2) * Real.cos (t * (u + m))) =
          fun u => Real.cos (t * m) * (Real.exp (-(2 * v)⁻¹ * u ^ 2) * Real.cos (t * u)) -
            Real.sin (t * m) * (Real.exp (-(2 * v)⁻¹ * u ^ 2) * Real.sin (t * u)) := by
        ext u; rw [mul_add, Real.cos_add, mul_sub, mul_left_comm (Real.cos _), mul_left_comm (Real.sin _),
          mul_comm (Real.cos (t * u)), mul_comm (Real.sin (t * u))]
      rw [hadd, integral_sub (hc_int.const_mul _) (hs_int.const_mul _),
        integral_const_mul, integral_const_mul, hcs.1, hcs.2, mul_zero, sub_zero, hexp_eq, hcancel]
    · rw [hshift]
      have hadd : (fun u : ℝ => Real.exp (-(2 * v)⁻¹ * u ^ 2) * Real.sin (t * (u + m))) =
          fun u => Real.cos (t * m) * (Real.exp (-(2 * v)⁻¹ * u ^ 2) * Real.sin (t * u)) +
            Real.sin (t * m) * (Real.exp (-(2 * v)⁻¹ * u ^ 2) * Real.cos (t * u)) := by
        ext u; rw [mul_add, Real.sin_add, mul_add, mul_left_comm (Real.cos _), mul_left_comm (Real.sin _),
          mul_comm (Real.sin (t * u)), mul_comm (Real.cos (t * u))]
      rw [hadd, integral_add (hs_int.const_mul _) (hc_int.const_mul _),
        integral_const_mul, integral_const_mul, hcs.1, hcs.2, mul_zero, zero_add, hexp_eq, hcancel]
  · simp only [hvp, ↓reduceIte]
    have hv0 : v = 0 := le_antisymm (not_lt.mp hvp) hv
    subst hv0; simp

lemma stdNormalCDF_nonneg (z : ℝ) : 0 ≤ stdNormalCDF z :=
  setIntegral_nonneg measurableSet_Iic (fun t _ => (stdNormalPDF_pos t).le)

lemma stdNormalCDF_le_one (z : ℝ) : stdNormalCDF z ≤ 1 := by
  rw [← integral_stdNormalPDF]
  exact setIntegral_le_integral integrable_stdNormalPDF (ae_of_all _ fun t => (stdNormalPDF_pos t).le)

lemma stdNormalCDF_tendsto_atTop : Tendsto stdNormalCDF atTop (nhds 1) := by
  rw [← integral_stdNormalPDF]
  have heq : stdNormalCDF = fun z => ∫ t : ℝ, Set.indicator (Set.Iic z) stdNormalPDF t := by
    ext z; unfold stdNormalCDF; rw [integral_indicator measurableSet_Iic]
  rw [heq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence stdNormalPDF ?_ ?_
    integrable_stdNormalPDF ?_
  · exact Eventually.of_forall fun z => (continuous_stdNormalPDF.aestronglyMeasurable.indicator measurableSet_Iic)
  · exact Eventually.of_forall fun z => ae_of_all _ fun t => by
      by_cases ht : t ≤ z
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht), Real.norm_of_nonneg (stdNormalPDF_pos t).le]
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_Iic] using ht), norm_zero]
        exact (stdNormalPDF_pos t).le
  · filter_upwards with t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t] with z hz
    simp [Set.indicator_of_mem, Set.mem_Iic, hz]

lemma stdNormalCDF_tendsto_atBot : Tendsto stdNormalCDF atBot (nhds 0) := by
  have heq : stdNormalCDF = fun z => ∫ t : ℝ, Set.indicator (Set.Iic z) stdNormalPDF t := by
    ext z; unfold stdNormalCDF; rw [integral_indicator measurableSet_Iic]
  rw [heq, ← integral_zero (μ := volume) (α := ℝ) (G := ℝ)]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence stdNormalPDF ?_ ?_
    integrable_stdNormalPDF ?_
  · exact Eventually.of_forall fun z => (continuous_stdNormalPDF.aestronglyMeasurable.indicator measurableSet_Iic)
  · exact Eventually.of_forall fun z => ae_of_all _ fun t => by
      by_cases ht : t ≤ z
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht), Real.norm_of_nonneg (stdNormalPDF_pos t).le]
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_Iic] using ht), norm_zero]
        exact (stdNormalPDF_pos t).le
  · filter_upwards with t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot t] with z hz
    simp [Set.indicator_of_notMem, Set.mem_Iic, not_le.mpr hz]

lemma gaussianMeasure_map_add_const (m v c : ℝ) (hv : 0 ≤ v) :
    (gaussianMeasure m v).map (fun x => x + c) = gaussianMeasure (m + c) v := by
  apply MeasureTheory.Measure.ext_of_Iic
  intro a
  have hadd : Measurable (fun x : ℝ => x + c) := measurable_id.add_const c
  rw [Measure.map_apply hadd measurableSet_Iic]
  have hpre : (fun x : ℝ => x + c) ⁻¹' Set.Iic a = Set.Iic (a - c) := by
    ext x; simp [le_sub_iff_add_le]
  rw [hpre]
  by_cases hvp : 0 < v
  · rw [gaussianMeasure_Iic_pos hvp, gaussianMeasure_Iic_pos hvp]
    congr 3; rw [sub_sub, add_comm c m]
  · have hv0 : v = 0 := le_antisymm (not_lt.mp hvp) hv
    subst hv0
    unfold gaussianMeasure
    simp only [lt_irrefl, ↓reduceIte, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator, Set.mem_Iic, Pi.one_apply, le_sub_iff_add_le]

/-! ## Section 3: Problem Primitives, Gaussian Process Model, and Proposition 1.2 -/

def Cube (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)

noncomputable def cubeCenter (k : ℕ) : Fin k → ℝ :=
  fun _ => (1 / 2 : ℝ)

def euclidNormSq {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (x i) ^ 2

noncomputable def euclidDist {k : ℕ} (x y : Fin k → ℝ) : ℝ :=
  Real.sqrt (euclidNormSq (x - y))

lemma measurableSet_cube (k : ℕ) : MeasurableSet (Cube k) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

lemma isCompact_cube (k : ℕ) : IsCompact (Cube k) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

lemma volume_cube (k : ℕ) : (volume : Measure (Fin k → ℝ)) (Cube k) = 1 := by
  unfold Cube
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

instance isProbabilityMeasure_volume_cube (k : ℕ) :
    IsProbabilityMeasure ((volume : Measure (Fin k → ℝ)).restrict (Cube k)) := by
  constructor
  rw [Measure.restrict_apply_univ, volume_cube]

lemma cubeCenter_mem (k : ℕ) : cubeCenter k ∈ Cube k := by
  intro i _
  simp only [cubeCenter, Set.mem_Icc]
  norm_num


lemma euclidNormSq_nonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ euclidNormSq x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma euclidDist_nonneg {k : ℕ} (x y : Fin k → ℝ) : 0 ≤ euclidDist x y :=
  Real.sqrt_nonneg _

lemma euclidDist_self {k : ℕ} (x : Fin k → ℝ) : euclidDist x x = 0 := by
  simp [euclidDist, euclidNormSq]

lemma euclidDist_symm {k : ℕ} (x y : Fin k → ℝ) : euclidDist x y = euclidDist y x := by
  unfold euclidDist euclidNormSq
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.sub_apply]
  rw [← neg_sq, neg_sub]

lemma euclidDist_sq {k : ℕ} (x y : Fin k → ℝ) :
    (euclidDist x y) ^ 2 = euclidNormSq (x - y) :=
  Real.sq_sqrt (euclidNormSq_nonneg _)

@[fun_prop]
lemma continuous_euclidNormSq (k : ℕ) : Continuous (euclidNormSq (k := k)) := by
  unfold euclidNormSq
  fun_prop

@[fun_prop]
lemma continuous_euclidNormSq_sub (k : ℕ) :
    Continuous (fun p : (Fin k → ℝ) × (Fin k → ℝ) => euclidNormSq (p.1 - p.2)) := by
  have h : (fun p : (Fin k → ℝ) × (Fin k → ℝ) => euclidNormSq (p.1 - p.2)) =
      fun p => ∑ i : Fin k, (p.1 i - p.2 i) ^ 2 := by
    ext p; rfl
  rw [h]; fun_prop

@[fun_prop]
lemma continuous_euclidDist (k : ℕ) : Continuous (fun p : (Fin k → ℝ) × (Fin k → ℝ) => euclidDist p.1 p.2) := by
  unfold euclidDist
  exact Real.continuous_sqrt.comp (continuous_euclidNormSq_sub k)

lemma euclidNormSq_sub_center_le {k : ℕ} {x : Fin k → ℝ} (hx : x ∈ Cube k) :
    euclidNormSq (x - cubeCenter k) ≤ (k : ℝ) / 4 := by
  unfold euclidNormSq
  calc ∑ i : Fin k, (x i - cubeCenter k i) ^ 2
      ≤ ∑ _i : Fin k, (1 / 4 : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hi := hx i (Set.mem_univ i)
        simp only [cubeCenter, Set.mem_Icc] at hi ⊢
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_le]
        exact ⟨by have := sub_le_sub_right hi.1 (1 / 2 : ℝ); rwa [zero_sub] at this,
          (sub_le_sub_right hi.2 (1 / 2 : ℝ)).trans_eq (by norm_num)⟩
    _ = (k : ℝ) / 4 := by simp [div_eq_mul_inv]

lemma euclidDist_sub_center_le {k : ℕ} {x : Fin k → ℝ} (hx : x ∈ Cube k) :
    euclidDist x (cubeCenter k) ≤ Real.sqrt k / 2 := by
  unfold euclidDist
  calc Real.sqrt (euclidNormSq (x - cubeCenter k))
      ≤ Real.sqrt ((k : ℝ) / 4) := Real.sqrt_le_sqrt (euclidNormSq_sub_center_le hx)
    _ = Real.sqrt k / 2 := by
        rw [Real.sqrt_div (Nat.cast_nonneg k), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by exact zero_le_two)]]

def IsPosSemidefOnCube (k : ℕ) (τ : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → (Fin k → ℝ)), (∀ j, x j ∈ Cube k) →
    ∀ (a : Fin n → ℝ), 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * τ (euclidDist (x i) (x j))

structure AdmissiblePrimitives (μ v₀ : ℝ) (τ : ℝ → ℝ) : Prop where
  statusQuo_gt_mean : μ < v₀
  contDiff : ContDiffOn ℝ 2 τ (Set.Ici 0)
  pos : ∀ d ≥ 0, 0 < τ d
  convex : ConvexOn ℝ (Set.Ici 0) τ
  at_zero : τ 0 = 1
  deriv_neg : ∀ d ≥ 0, derivWithin τ (Set.Ici 0) d < 0
  tendsto_zero : Tendsto τ atTop (nhds 0)
  valid_kernel : ∀ k : ℕ, IsPosSemidefOnCube k τ

lemma AdmissiblePrimitives.continuousOn {μ v₀ : ℝ} {τ : ℝ → ℝ} (h : AdmissiblePrimitives μ v₀ τ) :
    ContinuousOn τ (Set.Ici 0) :=
  h.contDiff.continuousOn

lemma AdmissiblePrimitives.strictAntiOn {μ v₀ : ℝ} {τ : ℝ → ℝ} (h : AdmissiblePrimitives μ v₀ τ) :
    StrictAntiOn τ (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) h.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 x := Filter.mem_of_superset (Ioi_mem_nhds hx) Set.Ioi_subset_Ici_self
  have hd_eq : deriv τ x = derivWithin τ (Set.Ici 0) x :=
    (derivWithin_of_mem_nhds hnhds).symm
  rw [hd_eq]
  exact h.deriv_neg x (le_of_lt hx)

lemma AdmissiblePrimitives.le_one {μ v₀ : ℝ} {τ : ℝ → ℝ} (h : AdmissiblePrimitives μ v₀ τ)
    {d : ℝ} (hd : 0 ≤ d) : τ d ≤ 1 := by
  rw [← h.at_zero]
  exact h.strictAntiOn.antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hd) hd

structure IsGaussianProcessOnCube {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℕ) (μ : ℝ) (τ : ℝ → ℝ) (f : Ω → (Fin k → ℝ) → ℝ) : Prop where
  jointly_measurable : Measurable (Function.uncurry f)
  integrable_paths : ∀ ω, IntegrableOn (f ω) (Cube k) volume
  finite_dim_gaussian : ∀ (n : ℕ) (x : Fin n → (Fin k → ℝ)), (∀ j, x j ∈ Cube k) →
    ∀ (a : Fin n → ℝ),
      P.map (fun ω => ∑ j : Fin n, a j * f ω (x j)) =
        gaussianMeasure (μ * ∑ j : Fin n, a j)
          (∑ i : Fin n, ∑ j : Fin n, a i * a j * τ (euclidDist (x i) (x j)))

noncomputable def statIntegral {Ω : Type*} (k : ℕ) (f : Ω → (Fin k → ℝ) → ℝ) (ω : Ω) : ℝ :=
  ∫ y in Cube k, f ω y

def IsCondExpVersion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (k : ℕ) (f : Ω → (Fin k → ℝ) → ℝ) (E : Ω → ℝ) (m : Ω → (Fin k → ℝ) → ℝ) : Prop :=
  Measurable (Function.uncurry m) ∧
    ∀ x ∈ Cube k,
      StronglyMeasurable[MeasurableSpace.comap E inferInstance] (fun ω => m ω x) ∧
      Integrable (fun ω => m ω x) P ∧
      ∀ s : Set Ω, MeasurableSet[MeasurableSpace.comap E inferInstance] s →
        ∫ ω in s, m ω x ∂P = ∫ ω in s, f ω x ∂P

noncomputable def passageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (k : ℕ) (v₀ q : ℝ) (m : Ω → (Fin k → ℝ) → ℝ) : ℝ :=
  (P {ω : Ω | ENNReal.ofReal q ≤ volume {x ∈ Cube k | v₀ ≤ m ω x}}).toReal

noncomputable def covStat (k : ℕ) (τ : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  ∫ y in Cube k, τ (euclidDist x y)

noncomputable def varStat (k : ℕ) (τ : ℝ → ℝ) : ℝ :=
  ∫ x in Cube k, covStat k τ x

noncomputable def statQuantile (k : ℕ) (τ : ℝ → ℝ) (q : ℝ) : ℝ :=
  sSup {t : ℝ | ENNReal.ofReal q ≤ volume {x ∈ Cube k | t ≤ covStat k τ x}}


noncomputable def anecRadius (k : ℕ) (x₀ : Fin k → ℝ) (q : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal q ≤ volume {x ∈ Cube k | euclidDist x x₀ ≤ r}}

lemma covStat_continuous {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ) (k : ℕ) :
    Continuous (covStat k τ) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  unfold covStat
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
    (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)) ?_
  · exact Eventually.of_forall fun x =>
      (hτ.continuousOn.comp_continuous (by fun_prop) (fun y => euclidDist_nonneg x y)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hτ.pos _ (euclidDist_nonneg x y)).le]
      exact hτ.le_one (euclidDist_nonneg x y)
  · filter_upwards with y
    have hcont : Continuous (fun x : Fin k → ℝ => τ (euclidDist x y)) :=
      hτ.continuousOn.comp_continuous (by fun_prop) (fun x => euclidDist_nonneg x y)
    exact hcont.continuousAt

lemma covStat_pos {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ) (k : ℕ) (x : Fin k → ℝ) :
    0 < covStat k τ x := by
  unfold covStat
  have hcont : Continuous (fun y : Fin k → ℝ => τ (euclidDist x y)) :=
    hτ.continuousOn.comp_continuous (by fun_prop) (fun y => euclidDist_nonneg x y)
  have hmin : ∃ y₀ ∈ Cube k, ∀ y ∈ Cube k, τ (euclidDist x y₀) ≤ τ (euclidDist x y) :=
    (isCompact_cube k).exists_isMinOn ⟨cubeCenter k, cubeCenter_mem k⟩ hcont.continuousOn
  rcases hmin with ⟨y₀, _, hy₀⟩
  have hpos : 0 < τ (euclidDist x y₀) := hτ.pos _ (euclidDist_nonneg _ _)
  have hint : IntegrableOn (fun y : Fin k → ℝ => τ (euclidDist x y)) (Cube k) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_cube k)
  have hconst : IntegrableOn (fun _ : Fin k → ℝ => τ (euclidDist x y₀)) (Cube k) volume :=
    integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)
  have hle : ∫ _y in Cube k, τ (euclidDist x y₀) ≤ ∫ y in Cube k, τ (euclidDist x y) :=
    setIntegral_mono_on hconst hint (measurableSet_cube k) hy₀
  rw [setIntegral_const, Measure.real, volume_cube, ENNReal.toReal_one, one_smul] at hle
  exact lt_of_lt_of_le hpos hle

lemma varStat_pos {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ) (k : ℕ) :
    0 < varStat k τ := by
  unfold varStat
  have hcont := covStat_continuous hτ k
  have hmin : ∃ x₀ ∈ Cube k, ∀ x ∈ Cube k, covStat k τ x₀ ≤ covStat k τ x :=
    (isCompact_cube k).exists_isMinOn ⟨cubeCenter k, cubeCenter_mem k⟩ hcont.continuousOn
  rcases hmin with ⟨x₀, _, hx₀⟩
  have hpos : 0 < covStat k τ x₀ := covStat_pos hτ k x₀
  have hint : IntegrableOn (covStat k τ) (Cube k) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_cube k)
  have hconst : IntegrableOn (fun _ : Fin k → ℝ => covStat k τ x₀) (Cube k) volume :=
    integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)
  have hle : ∫ _x in Cube k, covStat k τ x₀ ≤ ∫ x in Cube k, covStat k τ x :=
    setIntegral_mono_on hconst hint (measurableSet_cube k) hx₀
  rw [setIntegral_const, Measure.real, volume_cube, ENNReal.toReal_one, one_smul] at hle
  exact lt_of_lt_of_le hpos hle

lemma covStat_le_one {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ) (k : ℕ) (x : Fin k → ℝ) :
    covStat k τ x ≤ 1 := by
  unfold covStat
  have hcont : Continuous (fun y : Fin k → ℝ => τ (euclidDist x y)) :=
    hτ.continuousOn.comp_continuous (by fun_prop) (fun y => euclidDist_nonneg x y)
  have hint : IntegrableOn (fun y : Fin k → ℝ => τ (euclidDist x y)) (Cube k) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_cube k)
  have hconst : IntegrableOn (fun _ : Fin k → ℝ => (1 : ℝ)) (Cube k) volume :=
    integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)
  have hle : ∫ y in Cube k, τ (euclidDist x y) ≤ ∫ _y in Cube k, (1 : ℝ) :=
    setIntegral_mono_on hint hconst (measurableSet_cube k) (fun y _ => hτ.le_one (euclidDist_nonneg x y))
  rw [setIntegral_const, Measure.real, volume_cube, ENNReal.toReal_one, one_smul] at hle
  exact hle

lemma statQuantile_spec {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 < statQuantile k τ q ∧
    ∀ t : ℝ, ENNReal.ofReal q ≤ volume {x ∈ Cube k | t ≤ covStat k τ x} ↔ t ≤ statQuantile k τ q := by
  let S : Set ℝ := {t : ℝ | ENNReal.ofReal q ≤ volume {x ∈ Cube k | t ≤ covStat k τ x}}
  have hcont := covStat_continuous hτ k
  have hmin : ∃ x₀ ∈ Cube k, ∀ x ∈ Cube k, covStat k τ x₀ ≤ covStat k τ x :=
    (isCompact_cube k).exists_isMinOn ⟨cubeCenter k, cubeCenter_mem k⟩ hcont.continuousOn
  rcases hmin with ⟨x₀, _, hx₀⟩
  have hmin_pos : 0 < covStat k τ x₀ := covStat_pos hτ k x₀
  have hmin_mem : covStat k τ x₀ ∈ S := by
    change ENNReal.ofReal q ≤ volume {x ∈ Cube k | covStat k τ x₀ ≤ covStat k τ x}
    have heq : {x ∈ Cube k | covStat k τ x₀ ≤ covStat k τ x} = Cube k := by
      ext x; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; exact hx₀ x
    rw [heq, volume_cube]
    exact ENNReal.ofReal_le_one.mpr hq1
  have hbdd : BddAbove S := by
    refine ⟨1, fun t ht => ?_⟩
    by_contra hgt
    push Not at hgt
    have hempty : {x ∈ Cube k | t ≤ covStat k τ x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _; exact lt_of_le_of_lt (covStat_le_one hτ k x) hgt
    change ENNReal.ofReal q ≤ volume {x ∈ Cube k | t ≤ covStat k τ x} at ht
    rw [hempty, measure_empty, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at ht
    exact not_le.mpr hq0 ht
  have hq_pos : 0 < statQuantile k τ q := lt_of_lt_of_le hmin_pos (le_csSup hbdd hmin_mem)
  have hmem_sSup : statQuantile k τ q ∈ S := by
    let c := statQuantile k τ q
    have hc_eq : c = sSup S := rfl
    have hseq : ∀ n : ℕ, ∃ t ∈ S, c - 1 / ((n : ℝ) + 1) < t := by
      intro n
      have hlt : c - 1 / ((n : ℝ) + 1) < sSup S := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        (refine sub_lt_self _ ?_; positivity)
      exact exists_lt_of_lt_csSup ⟨covStat k τ x₀, hmin_mem⟩ hlt
    choose t htS htc using hseq
    let A : ℕ → Set (Fin k → ℝ) := fun n => {x ∈ Cube k | c - 1 / ((n : ℝ) + 1) ≤ covStat k τ x}
    have hanti : Antitone A := by
      intro i j hij x hx
      refine ⟨hx.1, le_trans ?_ hx.2⟩
      have h1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
        (refine add_le_add ?_ le_rfl; assumption)
      (refine sub_le_sub le_rfl ?_; assumption)
    have hmeas : ∀ n, NullMeasurableSet (A n) volume := fun n =>
      ((measurableSet_cube k).inter (measurableSet_le measurable_const hcont.measurable)).nullMeasurableSet
    have hfin : volume (A 0) ≠ ⊤ := ne_top_of_le_ne_top (by rw [volume_cube]; exact ENNReal.one_ne_top)
      (measure_mono (fun _ hx => hx.1))
    have hinter : (⋂ n, A n) = {x ∈ Cube k | c ≤ covStat k τ x} := by
      ext x
      simp only [Set.mem_iInter, A, Set.mem_ofPred_eq]
      constructor
      · intro hx
        refine ⟨(hx 0).1, ?_⟩
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        exact le_trans (sub_le_iff_le_add.mp (hx N).2) (add_le_add le_rfl hN.le)
      · intro hx n
        exact ⟨hx.1, le_trans (sub_le_self c (by positivity)) hx.2⟩
    have hlim : Tendsto (fun n => volume (A n)) atTop (nhds (volume (⋂ n, A n))) :=
      MeasureTheory.tendsto_measure_iInter_atTop hmeas hanti ⟨0, hfin⟩
    rw [hinter] at hlim
    change ENNReal.ofReal q ≤ volume {x ∈ Cube k | c ≤ covStat k τ x}
    refine ge_of_tendsto' hlim fun n => ?_
    exact le_trans (htS n) (measure_mono fun x hx => ⟨hx.1, le_trans (le_of_lt (htc n)) hx.2⟩)
  refine ⟨hq_pos, fun t => ⟨fun ht => le_csSup hbdd ht, fun hle => ?_⟩⟩
  exact le_trans hmem_sSup (measure_mono fun x hx => ⟨hx.1, le_trans hle hx.2⟩)

lemma volume_sphere_eq_zero {k : ℕ} (hk : 0 < k) (x₀ : Fin k → ℝ) (r : ℝ) :
    (volume : Measure (Fin k → ℝ)) {x | euclidDist x x₀ = r} = 0 := by
  have hsub : {x : Fin k → ℝ | euclidDist x x₀ = r} ⊆ {x | euclidNormSq (x - x₀) = r ^ 2} := by
    intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢; rw [← euclidDist_sq, hx]
  refine measure_mono_null hsub ?_
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k' + 1) => ℝ) 0
  let E : Set (Fin (k' + 1) → ℝ) := {x | euclidNormSq (x - x₀) = r ^ 2}
  have hmeasE : MeasurableSet E :=
    measurableSet_eq_fun ((continuous_euclidNormSq_sub (k' + 1)).comp (continuous_id.prodMk continuous_const)).measurable
      measurable_const
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) => ℝ) 0
  have hvol : volume E = volume (e ⁻¹' (e '' E)) := by
    congr 1; exact (e.toEquiv.preimage_image E).symm
  rw [hvol, hmp.measure_preimage (e.measurableSet_image.mpr hmeasE).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (e.measurableSet_image.mpr hmeasE)]
  have hzero : ∀ y : Fin k' → ℝ,
      (volume : Measure ℝ) ((fun t => (t, y)) ⁻¹' (e '' E)) = 0 := by
    intro y
    let c : ℝ := r ^ 2 - ∑ j : Fin k', (y j - x₀ j.succ) ^ 2
    have hsub1 : ((fun t => (t, y)) ⁻¹' (e '' E)) ⊆ {x₀ 0 + Real.sqrt c, x₀ 0 - Real.sqrt c} := by
      intro t ht
      simp only [Set.mem_preimage, Set.mem_image] at ht
      rcases ht with ⟨x, hxE, hxe⟩
      have hx0 : x 0 = t := by
        have := congrArg Prod.fst hxe
        simpa [e, MeasurableEquiv.piFinSuccAbove_apply] using this
      have hxy : ∀ j : Fin k', x j.succ = y j := by
        intro j
        have := congrArg (fun p => p.2 j) hxe
        simpa [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth, Fin.succAbove_zero, Fin.tail] using this
      have hsq : (t - x₀ 0) ^ 2 = c := by
        simp only [E, Set.mem_ofPred_eq, euclidNormSq, Fin.sum_univ_succ, Pi.sub_apply] at hxE
        rw [hx0] at hxE
        have hsum : ∑ j : Fin k', (x j.succ - x₀ j.succ) ^ 2 = ∑ j : Fin k', (y j - x₀ j.succ) ^ 2 :=
          Finset.sum_congr rfl (fun j _ => by rw [hxy j])
        rw [hsum] at hxE
        exact eq_sub_of_add_eq hxE
      have habs : |t - x₀ 0| = Real.sqrt c := by rw [← hsq, Real.sqrt_sq_eq_abs]
      rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
      · exact Or.inl (by rw [← hpos, add_sub_cancel])
      · exact Or.inr (show t = x₀ 0 - Real.sqrt c by rw [sub_eq_add_neg, ← hneg, add_sub_cancel])
    refine measure_mono_null hsub1 ?_
    rw [show ({x₀ 0 + Real.sqrt c, x₀ 0 - Real.sqrt c} : Set ℝ) =
        {x₀ 0 + Real.sqrt c} ∪ {x₀ 0 - Real.sqrt c} by ext z; simp [or_comm],
      measure_union_null_iff]
    exact ⟨Real.volume_singleton, Real.volume_singleton⟩
  simp [hzero]

lemma ballVolCube_continuous {k : ℕ} (hk : 0 < k) (x₀ : Fin k → ℝ) :
    Continuous (fun r : ℝ => (volume {x ∈ Cube k | euclidDist x x₀ ≤ r}).toReal) := by
  refine continuous_iff_continuousAt.mpr fun r₀ => ?_
  have heq : (fun r : ℝ => (volume {x ∈ Cube k | euclidDist x x₀ ≤ r}).toReal) =
      fun r => ∫ x in Cube k, Set.indicator {y | euclidDist y x₀ ≤ r} (fun _ => (1 : ℝ)) x := by
    ext r
    have hms : MeasurableSet {y : Fin k → ℝ | euclidDist y x₀ ≤ r} :=
      measurableSet_le ((continuous_euclidDist k).comp (continuous_id.prodMk continuous_const)).measurable
        measurable_const
    rw [setIntegral_indicator hms, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rfl
  rw [heq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
    (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)) ?_
  · refine Eventually.of_forall fun r => ?_
    have hms : MeasurableSet {y : Fin k → ℝ | euclidDist y x₀ ≤ r} :=
      measurableSet_le ((continuous_euclidDist k).comp (continuous_id.prodMk continuous_const)).measurable
        measurable_const
    exact (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)).aestronglyMeasurable.indicator hms
  · refine Eventually.of_forall fun r => ae_of_all _ fun x => ?_
    by_cases hx : euclidDist x x₀ ≤ r
    · rw [Set.indicator_of_mem hx, norm_one]
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact zero_le_one
  · have hae : ∀ᵐ x ∂((volume : Measure (Fin k → ℝ)).restrict (Cube k)), euclidDist x x₀ ≠ r₀ := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      have hms : MeasurableSet {a : Fin k → ℝ | euclidDist a x₀ = r₀} :=
        measurableSet_eq_fun ((continuous_euclidDist k).comp (continuous_id.prodMk continuous_const)).measurable
          measurable_const
      rw [Measure.restrict_apply hms]
      exact measure_mono_null Set.inter_subset_left (volume_sphere_eq_zero hk x₀ r₀)
    filter_upwards [hae] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [Set.indicator_of_mem (le_of_lt hlt)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_nhds hlt] with r hr
      rw [Set.indicator_of_mem (le_of_lt (Set.mem_Ioi.mp hr))]
    · rw [Set.indicator_of_notMem (not_le.mpr hgt)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds hgt] with r hr
      rw [Set.indicator_of_notMem (not_le.mpr (Set.mem_Iio.mp hr))]


lemma anecRadius_spec {k : ℕ} (hk : 0 < k) {x₀ : Fin k → ℝ} (hx₀ : x₀ ∈ Cube k)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 < anecRadius k x₀ q ∧
    volume {x ∈ Cube k | euclidDist x x₀ ≤ anecRadius k x₀ q} = ENNReal.ofReal q ∧
    ∀ r : ℝ, 0 ≤ r → (ENNReal.ofReal q ≤ volume {x ∈ Cube k | euclidDist x x₀ ≤ r} ↔
      anecRadius k x₀ q ≤ r) := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal q ≤ volume {x ∈ Cube k | euclidDist x x₀ ≤ r}}
  have hfull : Real.sqrt k ∈ S := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have heq : {x ∈ Cube k | euclidDist x x₀ ≤ Real.sqrt k} = Cube k := by
      ext x; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hx
      unfold euclidDist euclidNormSq
      apply Real.sqrt_le_sqrt
      calc ∑ i : Fin k, (x i - x₀ i) ^ 2
          ≤ ∑ _i : Fin k, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := hx i (Set.mem_univ i)
            have h2 := hx₀ i (Set.mem_univ i)
            rw [show (1 : ℝ) = 1 ^ 2 by norm_num, sq_le_sq, abs_one, abs_le]
            exact ⟨by have := sub_le_sub h1.1 h2.2; rwa [zero_sub] at this,
              (sub_le_sub h1.2 h2.1).trans_eq (sub_zero 1)⟩
        _ = (k : ℝ) := by simp
    rw [heq, volume_cube]
    exact ENNReal.ofReal_le_one.mpr hq1
  have hbdd : BddBelow S := ⟨0, fun _ hr => hr.1⟩
  let r₀ := anecRadius k x₀ q
  have hr₀_nonneg : 0 ≤ r₀ := le_csInf ⟨Real.sqrt k, hfull⟩ (fun _ hr => hr.1)
  have hcont := ballVolCube_continuous hk x₀
  have hvol_le : ∀ r : ℝ, volume {x ∈ Cube k | euclidDist x x₀ ≤ r} ≤ 1 := fun r => by
    rw [← volume_cube]; exact measure_mono (fun _ hx => hx.1)
  have hvol_ne_top : ∀ r : ℝ, volume {x ∈ Cube k | euclidDist x x₀ ≤ r} ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hvol_le r)
  have hvol_zero : (volume {x ∈ Cube k | euclidDist x x₀ ≤ 0}).toReal = 0 := by
    have hsub : {x ∈ Cube k | euclidDist x x₀ ≤ 0} ⊆ {x | euclidDist x x₀ = 0} := fun x hx =>
      le_antisymm hx.2 (euclidDist_nonneg _ _)
    rw [measure_mono_null hsub (volume_sphere_eq_zero hk x₀ 0), ENNReal.toReal_zero]
  have hvol_r₀_ge : ENNReal.ofReal q ≤ volume {x ∈ Cube k | euclidDist x x₀ ≤ r₀} := by
    have hge_real : q ≤ (volume {x ∈ Cube k | euclidDist x x₀ ≤ r₀}).toReal := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hnhds := (hcont.continuousAt (x := r₀)).tendsto
      rw [Metric.tendsto_nhds] at hnhds
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hnhds ε hε)
      obtain ⟨r, hrS, hrr⟩ := exists_lt_of_csInf_lt ⟨Real.sqrt k, hfull⟩ (show r₀ < r₀ + δ by (refine lt_add_of_pos_right _ ?_; positivity))
      have hr_ge : r₀ ≤ r := csInf_le hbdd hrS
      have hdist : dist r r₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_ge)]
        exact sub_lt_iff_lt_add'.mpr hrr
      have hdiff := hδ_prop hdist
      rw [Real.dist_eq] at hdiff
      have hrq : q ≤ (volume {x ∈ Cube k | euclidDist x x₀ ≤ r}).toReal := by
        have := ENNReal.toReal_mono (hvol_ne_top r) hrS.2
        rwa [ENNReal.toReal_ofReal hq0.le] at this
      exact le_trans hrq (sub_le_iff_le_add'.mp (abs_lt.mp hdiff).2.le)
    rw [← ENNReal.ofReal_toReal (hvol_ne_top r₀)]
    exact ENNReal.ofReal_le_ofReal hge_real
  have hr₀_pos : 0 < r₀ := by
    by_contra hle
    have hr0 : r₀ = 0 := le_antisymm (not_lt.mp hle) hr₀_nonneg
    have hq_le := ENNReal.toReal_mono (hvol_ne_top r₀) hvol_r₀_ge
    rw [ENNReal.toReal_ofReal hq0.le, hr0, hvol_zero] at hq_le
    exact not_le.mpr hq0 hq_le
  have hvol_r₀_le : (volume {x ∈ Cube k | euclidDist x x₀ ≤ r₀}).toReal ≤ q := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hnhds := (hcont.continuousAt (x := r₀)).tendsto
    rw [Metric.tendsto_nhds] at hnhds
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hnhds ε hε)
    let r' := max 0 (r₀ - δ / 2)
    have hr'_lt : r' < r₀ := max_lt hr₀_pos (by (refine sub_lt_self _ ?_; positivity))
    have hr'_nonneg : 0 ≤ r' := le_max_left _ _
    have hr'_notS : r' ∉ S := fun h => not_le.mpr hr'_lt (csInf_le hbdd h)
    have hlt_vol : volume {x ∈ Cube k | euclidDist x x₀ ≤ r'} < ENNReal.ofReal q := by
      by_contra hge
      exact hr'_notS ⟨hr'_nonneg, not_lt.mp hge⟩
    have hlt_real : (volume {x ∈ Cube k | euclidDist x x₀ ≤ r'}).toReal < q := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt_vol
      rwa [ENNReal.toReal_ofReal hq0.le] at this
    have hdist : dist r' r₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr'_lt), neg_sub]
      exact lt_of_le_of_lt (sub_le_comm.mp (le_max_right _ _)) (half_lt_self hδ)
    have hdiff := hδ_prop hdist
    rw [Real.dist_eq, abs_sub_comm] at hdiff
    exact (sub_le_iff_le_add'.mp (abs_lt.mp hdiff).2.le).trans (add_le_add hlt_real.le le_rfl)
  have hvol_eq : volume {x ∈ Cube k | euclidDist x x₀ ≤ r₀} = ENNReal.ofReal q := by
    refine le_antisymm ?_ hvol_r₀_ge
    rw [← ENNReal.ofReal_toReal (hvol_ne_top r₀)]
    exact ENNReal.ofReal_le_ofReal hvol_r₀_le
  refine ⟨hr₀_pos, hvol_eq, fun r hr => ⟨fun hge => csInf_le hbdd ⟨hr, hge⟩, fun hle => ?_⟩⟩
  exact le_trans hvol_r₀_ge (measure_mono fun x hx => ⟨hx.1, le_trans hx.2 hle⟩)

lemma anecRadius_center_one {k : ℕ} (hk : 0 < k) :
    anecRadius k (cubeCenter k) 1 = Real.sqrt k / 2 := by
  have hspec := anecRadius_spec hk (cubeCenter_mem k) one_pos le_rfl
  apply le_antisymm
  · rw [← hspec.2.2 (Real.sqrt k / 2) (by positivity)]
    have heq : {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ Real.sqrt k / 2} = Cube k := by
      ext x; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; exact euclidDist_sub_center_le
    rw [heq, volume_cube, ENNReal.ofReal_one]
  · by_contra hlt; push Not at hlt
    let r := anecRadius k (cubeCenter k) 1
    let ε := Real.sqrt k / 2 - r
    have hε : 0 < ε := sub_pos.mpr hlt
    let δ : ℝ := min (1 / 2) (ε / Real.sqrt k)
    have hδ : 0 < δ := by positivity
    let B2 : Set (Fin k → ℝ) := Set.univ.pi (fun _ : Fin k => Set.Icc (0 : ℝ) (δ / 2))
    have hB2_disj : Disjoint B2 {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ r} := by
      rw [Set.disjoint_left]; intro x hxB hxball
      have h12δ : 0 ≤ (1 / 2 : ℝ) - δ / 2 :=
        sub_nonneg.mpr ((div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two).trans (by norm_num))
      have hns_ge : (Real.sqrt k * (1 / 2 - δ / 2)) ^ 2 ≤ euclidNormSq (x - cubeCenter k) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
        calc (k : ℝ) * (1 / 2 - δ / 2) ^ 2 = ∑ _i : Fin k, (1 / 2 - δ / 2) ^ 2 := by simp
          _ ≤ ∑ i : Fin k, (x i - cubeCenter k i) ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [← neg_sq (x i - cubeCenter k i), neg_sub]
              exact pow_le_pow_left₀ h12δ (sub_le_sub_left (hxB i (Set.mem_univ i)).2 (1 / 2 : ℝ)) 2
      have hrad_lt : r < Real.sqrt k * (1 / 2 - δ / 2) := by
        have hδe : Real.sqrt k * (δ / 2) ≤ ε / 2 := by
          rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ zero_le_two
          exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg k)).trans_eq
            (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne')
        rw [mul_sub, mul_one_div]
        exact (lt_sub_iff_add_lt.mpr (lt_sub_iff_add_lt'.mp (half_lt_self hε))).trans_le (sub_le_sub_left hδe _)
      exact not_lt_of_ge ((euclidDist_sq x (cubeCenter k)).symm.trans_le
        (pow_le_pow_left₀ (euclidDist_nonneg _ _) hxball.2 2))
        ((pow_lt_pow_left₀ hrad_lt hspec.1.le two_ne_zero).trans_le hns_ge)
    have hB2_sub : B2 ⊆ Cube k := fun x hx i _ =>
      ⟨(hx i (Set.mem_univ i)).1, (hx i (Set.mem_univ i)).2.trans
        ((div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two).trans (by norm_num))⟩
    have hB2_pos : 0 < volume B2 := by
      dsimp only [B2]; rw [MeasureTheory.volume_pi_pi]
      simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) k
    have hmeas_ball : MeasurableSet {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ r} :=
      (measurableSet_cube k).inter (measurableSet_le
        ((continuous_euclidDist k).comp (continuous_id.prodMk continuous_const)).measurable measurable_const)
    have hunion_le : volume B2 + 1 ≤ 1 := calc
      volume B2 + 1 = volume B2 + volume {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ r} := by
        rw [hspec.2.1, ENNReal.ofReal_one]
      _ = volume (B2 ∪ {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ r}) := (measure_union hB2_disj hmeas_ball).symm
      _ ≤ volume (Cube k) := measure_mono (Set.union_subset hB2_sub fun _ hx => hx.1)
      _ = 1 := volume_cube k
    exact hB2_pos.ne' ((ENNReal.add_left_inj ENNReal.one_ne_top).mp
      (le_antisymm hunion_le le_add_self |>.trans (zero_add (1 : ℝ≥0∞)).symm))

/-! ### Lemma 1.1: Joint Gaussianity of (f(x), fbar) and Gaussian Conditional Expectation -/

private lemma integral_sub_mean_sq_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → ℝ} (hh : Integrable h μ) (hh2 : Integrable (fun x => (h x) ^ 2) μ) :
    ∫ x, (h x - ∫ y, h y ∂μ) ^ 2 ∂μ = (∫ x, (h x) ^ 2 ∂μ) - (∫ y, h y ∂μ) ^ 2 := by
  let m : ℝ := ∫ y, h y ∂μ
  change ∫ x, (h x - m) ^ 2 ∂μ = (∫ x, (h x) ^ 2 ∂μ) - m ^ 2
  have hrew : ∀ x, (h x - m) ^ 2 = ((h x) ^ 2 - 2 * m * h x) + m ^ 2 := fun x => by
    rw [sub_sq, mul_right_comm 2 (h x) m]
  simp_rw [hrew]
  have h12 : Integrable (fun x => (h x) ^ 2 - 2 * m * h x) μ := hh2.sub (hh.const_mul _)
  rw [integral_add h12 (integrable_const _), integral_sub hh2 (hh.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul, mul_assoc, ← sq, two_mul, ← sub_sub, sub_add_cancel]

lemma lintegral_sq_ge_sq_integral_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → ℝ} (hh : Integrable h μ) :
    ENNReal.ofReal ((∫ x, h x ∂μ) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal ((h x) ^ 2) ∂μ := by
  by_cases htop : ∫⁻ x, ENNReal.ofReal ((h x) ^ 2) ∂μ = ⊤
  · rw [htop]; exact le_top
  · have h2_int : Integrable (fun x => (h x) ^ 2) μ :=
      ⟨hh.aestronglyMeasurable.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr
        (lt_top_iff_ne_top.mpr htop)⟩
    have hle : (∫ x, h x ∂μ) ^ 2 ≤ ∫ x, (h x) ^ 2 ∂μ :=
      sub_nonneg.mp (integral_sub_mean_sq_prob hh h2_int ▸ integral_nonneg fun _ => sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal h2_int (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hle

lemma gaussian_law_of_L2_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {Xn : ℕ → Ω → ℝ} {m v : ℝ} {vn : ℕ → ℝ}
    (hX_meas : Measurable X) (hXn_meas : ∀ n, Measurable (Xn n))
    (hv : 0 ≤ v) (hvn : ∀ n, 0 ≤ vn n)
    (hlaw : ∀ n, P.map (Xn n) = gaussianMeasure m (vn n))
    (hvn_lim : Tendsto vn atTop (nhds v))
    (hL2 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((Xn n ω - X ω) ^ 2) ∂P) atTop (nhds 0)) :
    P.map X = gaussianMeasure m v := by
  have hprob : ∀ ε > 0, Tendsto (fun n => P {ω | ε < |Xn n ω - X ω|}) atTop (nhds 0) := by
    intro ε hε
    have hbound : ∀ n, P {ω | ε < |Xn n ω - X ω|} ≤
        (ENNReal.ofReal (ε ^ 2))⁻¹ * ∫⁻ ω, ENNReal.ofReal ((Xn n ω - X ω) ^ 2) ∂P := by
      intro n
      have hsub : {ω | ε < |Xn n ω - X ω|} ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((Xn n ω - X ω) ^ 2)} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        apply ENNReal.ofReal_le_ofReal
        have hlt := pow_lt_pow_left₀ hω hε.le two_ne_zero
        rw [sq_abs] at hlt
        exact le_of_lt hlt
      calc P {ω | ε < |Xn n ω - X ω|}
          ≤ P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((Xn n ω - X ω) ^ 2)} := measure_mono hsub
        _ ≤ (∫⁻ ω, ENNReal.ofReal ((Xn n ω - X ω) ^ 2) ∂P) / ENNReal.ofReal (ε ^ 2) :=
            MeasureTheory.meas_ge_le_lintegral_div
              (by exact (((hXn_meas n).sub hX_meas).pow_const 2).aemeasurable.ennreal_ofReal)
              (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))) ENNReal.ofReal_ne_top
        _ = (ENNReal.ofReal (ε ^ 2))⁻¹ * ∫⁻ ω, ENNReal.ofReal ((Xn n ω - X ω) ^ 2) ∂P := by
            rw [div_eq_mul_inv, mul_comm]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hbound
    have hmul := ENNReal.Tendsto.const_mul hL2 (a := (ENNReal.ofReal (ε ^ 2))⁻¹)
      (Or.inr (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)))))
    simpa using hmul
  by_cases hvp : 0 < v
  · apply MeasureTheory.Measure.ext_of_Iic
    intro a
    rw [Measure.map_apply hX_meas measurableSet_Iic, gaussianMeasure_Iic_pos hvp a]
    have hupper : ∀ ε > 0, (P (X ⁻¹' Set.Iic a)).toReal ≤ stdNormalCDF ((a + ε - m) / Real.sqrt v) := by
      intro ε hε
      have hev : ∀ᶠ n in atTop, 0 < vn n := hvn_lim.eventually (Ioi_mem_nhds hvp)
      have hle_n : ∀ᶠ n in atTop,
          (P (X ⁻¹' Set.Iic a)).toReal ≤
            stdNormalCDF ((a + ε - m) / Real.sqrt (vn n)) + (P {ω | ε < |Xn n ω - X ω|}).toReal := by
        filter_upwards [hev] with n hvn_pos
        have hsub : X ⁻¹' Set.Iic a ⊆ Xn n ⁻¹' Set.Iic (a + ε) ∪ {ω | ε < |Xn n ω - X ω|} := by
          intro ω hω
          by_cases h : ε < |Xn n ω - X ω|
          · exact Or.inr h
          · left
            simp only [Set.mem_preimage, Set.mem_Iic] at hω ⊢
            exact (sub_le_iff_le_add'.mp (abs_le.mp (not_lt.mp h)).2).trans (add_le_add hω le_rfl)
        have h1 : P (X ⁻¹' Set.Iic a) ≤ P (Xn n ⁻¹' Set.Iic (a + ε)) + P {ω | ε < |Xn n ω - X ω|} :=
          le_trans (measure_mono hsub) (measure_union_le _ _)
        have h2 : P (Xn n ⁻¹' Set.Iic (a + ε)) = ENNReal.ofReal (stdNormalCDF ((a + ε - m) / Real.sqrt (vn n))) := by
          rw [← Measure.map_apply (hXn_meas n) measurableSet_Iic, hlaw n, gaussianMeasure_Iic_pos hvn_pos]
        rw [h2] at h1
        have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩) h1
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
          ENNReal.toReal_ofReal (stdNormalCDF_nonneg _)] at h3
        exact h3
      have hlim_rhs : Tendsto (fun n => stdNormalCDF ((a + ε - m) / Real.sqrt (vn n)) +
          (P {ω | ε < |Xn n ω - X ω|}).toReal) atTop (nhds (stdNormalCDF ((a + ε - m) / Real.sqrt v) + 0)) := by
        apply Tendsto.add
        · refine stdNormalCDF_continuous.continuousAt.tendsto.comp ?_
          exact tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hvn_lim)
            (ne_of_gt (Real.sqrt_pos.mpr hvp))
        · have htr : Tendsto (fun n => (P {ω | ε < |Xn n ω - X ω|}).toReal) atTop (nhds (0 : ℝ≥0∞).toReal) :=
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hprob ε hε)
          rwa [ENNReal.toReal_zero] at htr
      rw [add_zero] at hlim_rhs
      exact ge_of_tendsto hlim_rhs hle_n
    have hlower : ∀ ε > 0, stdNormalCDF ((a - ε - m) / Real.sqrt v) ≤ (P (X ⁻¹' Set.Iic a)).toReal := by
      intro ε hε
      have hev : ∀ᶠ n in atTop, 0 < vn n := hvn_lim.eventually (Ioi_mem_nhds hvp)
      have hle_n : ∀ᶠ n in atTop,
          stdNormalCDF ((a - ε - m) / Real.sqrt (vn n)) ≤
            (P (X ⁻¹' Set.Iic a)).toReal + (P {ω | ε < |Xn n ω - X ω|}).toReal := by
        filter_upwards [hev] with n hvn_pos
        have hsub : Xn n ⁻¹' Set.Iic (a - ε) ⊆ X ⁻¹' Set.Iic a ∪ {ω | ε < |Xn n ω - X ω|} := by
          intro ω hω
          by_cases h : ε < |Xn n ω - X ω|
          · exact Or.inr h
          · left
            simp only [Set.mem_preimage, Set.mem_Iic] at hω ⊢
            rw [abs_sub_comm] at h
            exact (sub_le_iff_le_add'.mp (abs_le.mp (not_lt.mp h)).2).trans
              ((add_le_add hω le_rfl).trans_eq (sub_add_cancel a ε))
        have h1 : P (Xn n ⁻¹' Set.Iic (a - ε)) ≤ P (X ⁻¹' Set.Iic a) + P {ω | ε < |Xn n ω - X ω|} :=
          le_trans (measure_mono hsub) (measure_union_le _ _)
        have h2 : P (Xn n ⁻¹' Set.Iic (a - ε)) = ENNReal.ofReal (stdNormalCDF ((a - ε - m) / Real.sqrt (vn n))) := by
          rw [← Measure.map_apply (hXn_meas n) measurableSet_Iic, hlaw n, gaussianMeasure_Iic_pos hvn_pos]
        rw [h2] at h1
        have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ENNReal.toReal_ofReal (stdNormalCDF_nonneg _)] at h3
        exact h3
      have hlim_lhs : Tendsto (fun n => stdNormalCDF ((a - ε - m) / Real.sqrt (vn n)))
          atTop (nhds (stdNormalCDF ((a - ε - m) / Real.sqrt v))) := by
        refine stdNormalCDF_continuous.continuousAt.tendsto.comp ?_
        exact tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hvn_lim)
          (ne_of_gt (Real.sqrt_pos.mpr hvp))
      have hlim_rhs : Tendsto (fun n => (P (X ⁻¹' Set.Iic a)).toReal + (P {ω | ε < |Xn n ω - X ω|}).toReal)
          atTop (nhds ((P (X ⁻¹' Set.Iic a)).toReal + 0)) := by
        refine tendsto_const_nhds.add ?_
        have htr : Tendsto (fun n => (P {ω | ε < |Xn n ω - X ω|}).toReal) atTop (nhds (0 : ℝ≥0∞).toReal) :=
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hprob ε hε)
        rwa [ENNReal.toReal_zero] at htr
      rw [add_zero] at hlim_rhs
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_n
    have hreal_eq : (P (X ⁻¹' Set.Iic a)).toReal = stdNormalCDF ((a - m) / Real.sqrt v) := by
      apply le_antisymm
      · have hlim : Tendsto (fun ε : ℝ => stdNormalCDF ((a + ε - m) / Real.sqrt v)) (𝓝[>] 0)
            (nhds (stdNormalCDF ((a - m) / Real.sqrt v))) := by
          have hc : Continuous (fun ε : ℝ => stdNormalCDF ((a + ε - m) / Real.sqrt v)) :=
            stdNormalCDF_continuous.comp (((continuous_const.add continuous_id).sub continuous_const).div_const _)
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hupper ε hε)
      · have hlim : Tendsto (fun ε : ℝ => stdNormalCDF ((a - ε - m) / Real.sqrt v)) (𝓝[>] 0)
            (nhds (stdNormalCDF ((a - m) / Real.sqrt v))) := by
          have hc : Continuous (fun ε : ℝ => stdNormalCDF ((a - ε - m) / Real.sqrt v)) :=
            stdNormalCDF_continuous.comp (((continuous_const.sub continuous_id).sub continuous_const).div_const _)
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hlower ε hε)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), hreal_eq]
  · have hv0 : v = 0 := le_antisymm (not_lt.mp hvp) hv
    subst hv0
    have hX_ae : X =ᵐ[P] fun _ => m := by
      have hL2_m : ∫⁻ ω, ENNReal.ofReal ((X ω - m) ^ 2) ∂P = 0 := by
        refine le_antisymm ?_ zero_le
        have hbound : ∀ n, ∫⁻ ω, ENNReal.ofReal ((X ω - m) ^ 2) ∂P ≤
            2 * ∫⁻ ω, ENNReal.ofReal ((Xn n ω - X ω) ^ 2) ∂P +
            2 * ENNReal.ofReal (vn n) := by
          intro n
          have hpt : ∀ ω, ENNReal.ofReal ((X ω - m) ^ 2) ≤
              2 * ENNReal.ofReal ((Xn n ω - X ω) ^ 2) + 2 * ENNReal.ofReal ((Xn n ω - m) ^ 2) := by
            intro ω
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by exact zero_le_two),
              ← ENNReal.ofReal_mul (by exact zero_le_two), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hsq : 0 ≤ (Xn n ω - X ω + (Xn n ω - m)) ^ 2 := sq_nonneg _
            have hid : (X ω - m) ^ 2 + (Xn n ω - X ω + (Xn n ω - m)) ^ 2 =
                2 * (Xn n ω - X ω) ^ 2 + 2 * (Xn n ω - m) ^ 2 := by
              rw [show X ω - m = (Xn n ω - m) - (Xn n ω - X ω) by rw [sub_sub_sub_cancel_left],
                sub_sq, add_sq, mul_right_comm 2 (Xn n ω - m), two_mul ((Xn n ω - X ω) ^ 2),
                two_mul ((Xn n ω - m) ^ 2)]
              have halg : ∀ a b c : ℝ, a - c + b + (b + c + a) = b + b + (a + a) := fun a b c => by
                rw [add_comm b c, add_assoc (a - c), add_comm b (c + b + a), add_assoc c b a,
                  ← add_assoc (a - c), ← add_assoc (a - c), sub_add_cancel]
                simp only [add_left_comm, add_comm]
              exact halg _ _ _
            exact le_of_add_le_of_nonneg_left hid.le hsq
          have hvar_n : ∫⁻ ω, ENNReal.ofReal ((Xn n ω - m) ^ 2) ∂P = ENNReal.ofReal (vn n) := by
            have hmap : ∫⁻ ω, ENNReal.ofReal ((Xn n ω - m) ^ 2) ∂P =
                ∫⁻ x, ENNReal.ofReal ((x - m) ^ 2) ∂(P.map (Xn n)) := by
              rw [lintegral_map (by fun_prop) (hXn_meas n)]
            rw [hmap, hlaw n]
            have hm := gaussianMeasure_mean_and_var (m := m) (hvn n)
            have hint : Integrable (fun x : ℝ => (x - m) ^ 2) (gaussianMeasure m (vn n)) := by
              have : (fun x : ℝ => (x - m) ^ 2) = fun x => x ^ 2 - 2 * m * x + m ^ 2 := by
                ext x; rw [sub_sq, mul_right_comm 2 x m]
              rw [this]
              exact (hm.2.1.sub (hm.1.const_mul (2 * m))).add (integrable_const _)
            rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _), hm.2.2.2]
          have hm1 : Measurable (fun ω => ENNReal.ofReal ((Xn n ω - X ω) ^ 2)) :=
            (((hXn_meas n).sub hX_meas).pow_const 2).ennreal_ofReal
          have hm2 : Measurable (fun ω => ENNReal.ofReal ((Xn n ω - m) ^ 2)) :=
            (((hXn_meas n).sub_const m).pow_const 2).ennreal_ofReal
          calc ∫⁻ ω, ENNReal.ofReal ((X ω - m) ^ 2) ∂P
              ≤ ∫⁻ ω, (2 * ENNReal.ofReal ((Xn n ω - X ω) ^ 2) + 2 * ENNReal.ofReal ((Xn n ω - m) ^ 2)) ∂P :=
                lintegral_mono hpt
            _ = 2 * ∫⁻ ω, ENNReal.ofReal ((Xn n ω - X ω) ^ 2) ∂P +
                2 * ∫⁻ ω, ENNReal.ofReal ((Xn n ω - m) ^ 2) ∂P := by
                rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]
            _ = 2 * ∫⁻ ω, ENNReal.ofReal ((Xn n ω - X ω) ^ 2) ∂P + 2 * ENNReal.ofReal (vn n) := by
                rw [hvar_n]
        have hlim : Tendsto (fun n => 2 * ∫⁻ ω, ENNReal.ofReal ((Xn n ω - X ω) ^ 2) ∂P +
            2 * ENNReal.ofReal (vn n)) atTop (nhds (0 + 0)) := by
          apply Tendsto.add
          · simpa using ENNReal.Tendsto.const_mul hL2 (a := 2) (Or.inr ENNReal.ofNat_ne_top)
          · have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hvn_lim
            rw [ENNReal.ofReal_zero] at h1
            simpa using ENNReal.Tendsto.const_mul h1 (a := 2) (Or.inr ENNReal.ofNat_ne_top)
        rw [add_zero] at hlim
        exact ge_of_tendsto' hlim hbound
      have hae0 := (lintegral_eq_zero_iff (((hX_meas.sub_const m).pow_const 2).ennreal_ofReal)).mp hL2_m
      filter_upwards [hae0] with ω hω
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hω
      have hsq0 : (X ω - m) ^ 2 = 0 := le_antisymm hω (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rw [Measure.map_congr hX_ae, Measure.map_const, measure_univ, one_smul]
    unfold gaussianMeasure
    simp

noncomputable def snap1 (n : ℕ) (u : ℝ) : ℝ :=
  ((min (n - 1) ⌊(n : ℝ) * u⌋₊ : ℕ) : ℝ) / (n : ℝ)

noncomputable def snap {k : ℕ} (n : ℕ) (y : Fin k → ℝ) : Fin k → ℝ :=
  fun i => snap1 n (y i)

lemma measurable_natFloor : Measurable (fun u : ℝ => ⌊u⌋₊) := by
  refine measurable_to_countable' fun k => ?_
  by_cases hk : k = 0
  · subst hk
    have h : (fun u : ℝ => ⌊u⌋₊) ⁻¹' {0} = Set.Iio 1 := by
      ext u; simp
    rw [h]; exact measurableSet_Iio
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have h : (fun u : ℝ => ⌊u⌋₊) ⁻¹' {k} = Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      constructor
      · intro hu
        have hu_nn : 0 ≤ u := by
          by_contra hlt; push Not at hlt
          exact hk (hu.symm.trans (Nat.floor_of_nonpos hlt.le))
        exact (Nat.floor_eq_iff hu_nn).mp hu
      · rintro ⟨h1, h2⟩
        exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) h1)).mpr ⟨h1, h2⟩
    rw [h]; exact measurableSet_Ico

lemma measurable_snap {k : ℕ} (n : ℕ) : Measurable (snap (k := k) n) := by
  refine Measurable.of_eval fun i => ?_
  unfold snap snap1
  have h1 : Measurable (fun y : Fin k → ℝ => ⌊(n : ℝ) * y i⌋₊) :=
    measurable_natFloor.comp (measurable_const.mul (measurable_pi_apply i))
  have h2 : Measurable (fun y : Fin k → ℝ => min (n - 1) ⌊(n : ℝ) * y i⌋₊) :=
    Measurable.min measurable_const h1
  exact (measurable_from_top.comp h2).div_const _

lemma snap_mem_cube {k : ℕ} {n : ℕ} (hn : 0 < n) {y : Fin k → ℝ} (_hy : y ∈ Cube k) :
    snap n y ∈ Cube k := by
  intro i _
  simp only [snap, snap1, Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (Nat.cast_pos.mpr hn)]
  have hle : min (n - 1) ⌊(n : ℝ) * y i⌋₊ ≤ n := le_trans (min_le_left _ _) (Nat.sub_le n 1)
  exact_mod_cast hle

lemma snap1_dist_le {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |u - snap1 n u| ≤ 1 / (n : ℝ) := by
  unfold snap1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases h : ⌊(n : ℝ) * u⌋₊ ≤ n - 1
  · rw [min_eq_right h]
    have hfl1 : (⌊(n : ℝ) * u⌋₊ : ℝ) ≤ (n : ℝ) * u := Nat.floor_le (mul_nonneg hn'.le hu.1)
    have hfl2 : (n : ℝ) * u < (⌊(n : ℝ) * u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hnn : 0 ≤ u - (⌊(n : ℝ) * u⌋₊ : ℝ) / n :=
      sub_nonneg.mpr ((div_le_iff₀ hn').mpr (hfl1.trans_eq (mul_comm _ _)))
    have hle : u - (⌊(n : ℝ) * u⌋₊ : ℝ) / n ≤ 1 / n :=
      sub_le_iff_le_add.mpr (by rw [← add_div, le_div_iff₀ hn', mul_comm u]; exact (add_comm (1 : ℝ) _ ▸ hfl2.le))
    rwa [abs_of_nonneg hnn]
  · push Not at h
    rw [min_eq_left (le_of_lt h)]
    have hge : n ≤ ⌊(n : ℝ) * u⌋₊ := Nat.le_of_pred_lt h
    have hge' : (n : ℝ) ≤ (n : ℝ) * u :=
      le_trans (Nat.cast_le.mpr hge) (Nat.floor_le (mul_nonneg hn'.le hu.1))
    have hu1 : u = 1 := le_antisymm hu.2 ((le_mul_iff_one_le_right hn').mp hge')
    rw [hu1, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one,
      show (1 : ℝ) - ((n : ℝ) - 1) / (n : ℝ) = 1 / (n : ℝ) by rw [sub_div, div_self hn'.ne', sub_sub_cancel],
      abs_of_pos (by positivity)]

lemma euclidDist_snap_le {k n : ℕ} (hn : 0 < n) {y : Fin k → ℝ} (hy : y ∈ Cube k) :
    euclidDist y (snap n y) ≤ Real.sqrt k / n := by
  unfold euclidDist euclidNormSq
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ i : Fin k, (y i - snap n y i) ^ 2
      ≤ ∑ _i : Fin k, (1 / (n : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (snap1_dist_le hn (hy i (Set.mem_univ i))) 2
    _ = (k : ℝ) * (1 / (n : ℝ)) ^ 2 := by simp
    _ = (Real.sqrt k / n) ^ 2 := by
        rw [div_pow, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg k), mul_one_div]

private lemma snap_cube_integrable_and_integral {k m : ℕ} (hm : 0 < m) (φ : (Fin k → ℝ) → ℝ) :
    IntegrableOn (fun y => φ (snap m y)) (Cube k) volume ∧
    ∫ y in Cube k, φ (snap m y) =
      ((m : ℝ) ^ k)⁻¹ * ∑ j : Fin k → Fin m, φ (fun i => (j i : ℝ) / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let cell : (Fin k → Fin m) → Set (Fin k → ℝ) := fun j =>
    Set.univ.pi (fun i => Set.Ico ((j i : ℝ) / m) (((j i : ℕ) + 1 : ℝ) / m))
  have hcell_meas : ∀ j, MeasurableSet (cell j) := fun j =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hcell_sub : ∀ j, cell j ⊆ Cube k := fun j y hy i _ => by
    have hi := hy i (Set.mem_univ i)
    refine ⟨le_trans (by positivity) hi.1, le_trans hi.2.le ?_⟩
    rw [div_le_one hm']
    exact_mod_cast Nat.succ_le_of_lt (j i).isLt
  have hcell_vol : ∀ j, volume (cell j) = ENNReal.ofReal (((m : ℝ) ^ k)⁻¹) := by
    intro j; unfold cell; rw [MeasureTheory.volume_pi_pi]
    have h1 : ∀ i : Fin k, volume (Set.Ico ((j i : ℝ) / m) (((j i : ℕ) + 1 : ℝ) / m)) =
        ENNReal.ofReal ((m : ℝ)⁻¹) := fun i => by
      rw [Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div]
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), inv_pow]
  have hcell_disj : Pairwise (Function.onFun Disjoint cell) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Set.disjoint_left]; intro y hy1 hy2; apply hne; ext i
    have h1 := hy1 i (Set.mem_univ i); have h2 := hy2 i (Set.mem_univ i)
    have h1' : (j₁ i : ℝ) ≤ m * y i ∧ m * y i < (j₁ i : ℕ) + 1 :=
      ⟨((div_le_iff₀ hm').mp h1.1).trans_eq (mul_comm _ _), ((lt_div_iff₀ hm').mp h1.2).trans_eq' (mul_comm _ _)⟩
    have h2' : (j₂ i : ℝ) ≤ m * y i ∧ m * y i < (j₂ i : ℕ) + 1 :=
      ⟨((div_le_iff₀ hm').mp h2.1).trans_eq (mul_comm _ _), ((lt_div_iff₀ hm').mp h2.2).trans_eq' (mul_comm _ _)⟩
    have hlt1 : (j₁ i : ℕ) < (j₂ i : ℕ) + 1 := by exact_mod_cast (lt_of_le_of_lt h1'.1 h2'.2)
    have hlt2 : (j₂ i : ℕ) < (j₁ i : ℕ) + 1 := by exact_mod_cast (lt_of_le_of_lt h2'.1 h1'.2)
    exact Nat.le_antisymm (Nat.le_of_lt_succ hlt1) (Nat.le_of_lt_succ hlt2)
  have hunion_vol : volume (⋃ j : Fin k → Fin m, cell j) = 1 := by
    rw [measure_iUnion hcell_disj hcell_meas]
    simp only [hcell_vol, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg m),
      ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (pow_ne_zero k (ne_of_gt hm')), ENNReal.ofReal_one]
  have hcube_ae : (Cube k : Set (Fin k → ℝ)) =ᵐ[volume] ⋃ j : Fin k → Fin m, cell j := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [measure_sdiff (Set.iUnion_subset hcell_sub) (MeasurableSet.iUnion hcell_meas).nullMeasurableSet
        (by rw [hunion_vol]; exact ENNReal.one_ne_top), volume_cube, hunion_vol, tsub_self]
    · rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset hcell_sub), measure_empty]
  have hsnap_const : ∀ j, ∀ y ∈ cell j, snap m y = fun i => (j i : ℝ) / m := by
    intro j y hy; ext i; have hi := hy i (Set.mem_univ i); simp only [snap, snap1]
    have hfl : ⌊(m : ℝ) * y i⌋₊ = j i := by
      rw [Nat.floor_eq_iff (mul_nonneg hm'.le (le_trans (by positivity) hi.1))]
      exact ⟨((div_le_iff₀ hm').mp hi.1).trans_eq (mul_comm _ _), ((lt_div_iff₀ hm').mp hi.2).trans_eq' (mul_comm _ _)⟩
    rw [hfl, min_eq_right (Nat.le_sub_one_of_lt (j i).isLt)]
  have hint_j : ∀ j, IntegrableOn (fun y => φ (snap m y)) (cell j) volume := fun j =>
    (integrableOn_const (C := φ (fun i => (j i : ℝ) / m)) (by rw [hcell_vol]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun y hy => by rw [hsnap_const j y hy]) (hcell_meas j)
  refine ⟨?_, ?_⟩
  · rw [integrableOn_congr_set_ae hcube_ae,
      show (⋃ j : Fin k → Fin m, cell j) = ⋃ j ∈ (Finset.univ : Finset (Fin k → Fin m)), cell j by simp]
    exact integrableOn_finset_iUnion.mpr fun j _ => hint_j j
  · rw [setIntegral_congr_set hcube_ae, integral_iUnion_fintype hcell_meas hcell_disj hint_j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [setIntegral_congr_fun (hcell_meas j) (fun y hy => by rw [hsnap_const j y hy]),
      setIntegral_const, Measure.real, hcell_vol, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma integral_cube_snap_eq_avg {k m : ℕ} (hm : 0 < m) (φ : (Fin k → ℝ) → ℝ) :
    ∫ y in Cube k, φ (snap m y) =
      ((m : ℝ) ^ k)⁻¹ * ∑ j : Fin k → Fin m, φ (fun i => (j i : ℝ) / m) :=
  (snap_cube_integrable_and_integral hm φ).2

lemma integrableOn_snap_comp {k m : ℕ} (hm : 0 < m) (φ : (Fin k → ℝ) → ℝ) :
    IntegrableOn (fun y => φ (snap m y)) (Cube k) volume :=
  (snap_cube_integrable_and_integral hm φ).1

lemma snap_tendsto_id {k : ℕ} {y : Fin k → ℝ} (hy : y ∈ Cube k) :
    Tendsto (fun n : ℕ => snap (n + 1) y) atTop (nhds y) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq, abs_sub_comm]
  have hle := snap1_dist_le (Nat.succ_pos n) (hy i (Set.mem_univ i))
  have hmono : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    push_cast; (refine add_le_add ?_ le_rfl; assumption)
  exact lt_of_le_of_lt (le_trans hle (by simpa using hmono)) hN

lemma tendsto_snap_covStat_and_varStat {k : ℕ} {μ v₀ : ℝ} {τ : ℝ → ℝ}
    (hτ : AdmissiblePrimitives μ v₀ τ) (x : Fin k → ℝ) :
    Tendsto (fun n : ℕ => ∫ y in Cube k, τ (euclidDist x (snap (n + 1) y))) atTop (nhds (covStat k τ x)) ∧
    Tendsto (fun n : ℕ => ∫ y in Cube k, ∫ z in Cube k, τ (euclidDist (snap (n + 1) y) (snap (n + 1) z)))
      atTop (nhds (varStat k τ)) := by
  constructor
  · unfold covStat
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
      (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)) ?_
    · exact Eventually.of_forall fun n =>
        (integrableOn_snap_comp (Nat.succ_pos n) (fun u => τ (euclidDist x u))).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (hτ.pos _ (euclidDist_nonneg _ _)).le]
        exact hτ.le_one (euclidDist_nonneg _ _)
    · filter_upwards [ae_restrict_mem (measurableSet_cube k)] with y hy
      have hdist : Tendsto (fun n => euclidDist x (snap (n + 1) y)) atTop (nhds (euclidDist x y)) :=
        ((continuous_euclidDist k).comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp
          (snap_tendsto_id hy)
      exact (hτ.continuousOn.continuousWithinAt (Set.mem_Ici.mpr (euclidDist_nonneg x y))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdist
          (Eventually.of_forall fun _ => Set.mem_Ici.mpr (euclidDist_nonneg _ _)))
  · unfold varStat covStat
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
      (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)) ?_
    · exact Eventually.of_forall fun n =>
        (integrableOn_snap_comp (Nat.succ_pos n) (fun u => ∫ z in Cube k, τ (euclidDist u (snap (n + 1) z)))).aestronglyMeasurable
    · refine Eventually.of_forall fun n => ae_of_all _ fun y => ?_
      have hnn : 0 ≤ ∫ z in Cube k, τ (euclidDist (snap (n + 1) y) (snap (n + 1) z)) :=
        setIntegral_nonneg (measurableSet_cube k) (fun _ _ => (hτ.pos _ (euclidDist_nonneg _ _)).le)
      rw [Real.norm_of_nonneg hnn]
      have hle := setIntegral_mono_on (integrableOn_snap_comp (Nat.succ_pos n) (fun w => τ (euclidDist (snap (n + 1) y) w)))
        (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)) (measurableSet_cube k)
        (fun _ _ => hτ.le_one (euclidDist_nonneg _ _))
      simpa [setIntegral_const, Measure.real, volume_cube] using hle
    · filter_upwards [ae_restrict_mem (measurableSet_cube k)] with y hy
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
        (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)) ?_
      · exact Eventually.of_forall fun n =>
          (integrableOn_snap_comp (Nat.succ_pos n) (fun w => τ (euclidDist (snap (n + 1) y) w))).aestronglyMeasurable
      · exact Eventually.of_forall fun n => ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (hτ.pos _ (euclidDist_nonneg _ _)).le]
          exact hτ.le_one (euclidDist_nonneg _ _)
      · filter_upwards [ae_restrict_mem (measurableSet_cube k)] with z hz
        have hdist : Tendsto (fun n => euclidDist (snap (n + 1) y) (snap (n + 1) z)) atTop (nhds (euclidDist y z)) := by
          change Tendsto (fun n => (fun p : (Fin k → ℝ) × (Fin k → ℝ) => euclidDist p.1 p.2) (snap (n + 1) y, snap (n + 1) z))
            atTop (nhds ((fun p : (Fin k → ℝ) × (Fin k → ℝ) => euclidDist p.1 p.2) (y, z)))
          exact ((continuous_euclidDist k).continuousAt (x := (y, z))).tendsto.comp
            ((snap_tendsto_id hy).prodMk_nhds (snap_tendsto_id hz))
        exact (hτ.continuousOn.continuousWithinAt (Set.mem_Ici.mpr (euclidDist_nonneg y z))).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdist
            (Eventually.of_forall fun _ => Set.mem_Ici.mpr (euclidDist_nonneg _ _)))

private lemma gaussianProcess_snap_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {μ v₀ : ℝ} {τ : ℝ → ℝ}
    (hτ : AdmissiblePrimitives μ v₀ τ) {f : Ω → (Fin k → ℝ) → ℝ}
    (hf : IsGaussianProcessOnCube P k μ τ f) {x : Fin k → ℝ} (hx : x ∈ Cube k) (α β : ℝ) (n : ℕ) :
    let m : ℕ := n + 1
    let gn : Ω → ℝ := fun ω => ((m : ℝ) ^ k)⁻¹ * ∑ j : Fin k → Fin m, f ω (fun i => (j i : ℝ) / (m : ℝ))
    let vn : ℝ := α ^ 2 + 2 * α * β * (∫ y in Cube k, τ (euclidDist x (snap m y))) +
      β ^ 2 * (∫ y in Cube k, ∫ z in Cube k, τ (euclidDist (snap m y) (snap m z)))
    P.map (fun ω => α * f ω x + β * gn ω) = gaussianMeasure (μ * (α + β)) vn ∧ 0 ≤ vn := by
  intro m gn vn
  let N := Fintype.card (Option (Fin k → Fin m))
  let e : Fin N ≃ Option (Fin k → Fin m) := (Fintype.equivFin (Option (Fin k → Fin m))).symm
  let pts : Fin N → (Fin k → ℝ) := fun idx =>
    match e idx with
    | none => x
    | some j => fun i => (j i : ℝ) / (m : ℝ)
  let coeff : Fin N → ℝ := fun idx =>
    match e idx with
    | none => α
    | some _ => β * ((m : ℝ) ^ k)⁻¹
  have hpts_mem : ∀ idx, pts idx ∈ Cube k := fun idx => by
    simp only [pts]
    cases h : e idx with
    | none => exact hx
    | some j =>
      intro i _
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (Nat.cast_pos.mpr (Nat.succ_pos n))]
      exact_mod_cast (j i).isLt.le
  have hlin : (fun ω => α * f ω x + β * gn ω) = fun ω => ∑ idx : Fin N, coeff idx * f ω (pts idx) := by
    ext ω
    have hsum : ∑ idx : Fin N, coeff idx * f ω (pts idx) =
        ∑ o : Option (Fin k → Fin m),
          (match o with | none => α | some _ => β * ((m : ℝ) ^ k)⁻¹) *
            f ω (match o with | none => x | some j => fun i => (j i : ℝ) / (m : ℝ)) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum, Fintype.sum_option]
    simp only [gn, m, mul_assoc, ← Finset.mul_sum]
  have hsum_coeff : ∑ idx : Fin N, coeff idx = α + β := by
    have hsum : ∑ idx : Fin N, coeff idx =
        ∑ o : Option (Fin k → Fin m),
          (match o with | none => α | some _ => β * ((m : ℝ) ^ k)⁻¹) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum, Fintype.sum_option]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
    have hm0 : (m : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    rw [mul_left_comm, mul_inv_cancel₀ hm0, mul_one]
  have hvar_eq : ∑ idx₁ : Fin N, ∑ idx₂ : Fin N, coeff idx₁ * coeff idx₂ * τ (euclidDist (pts idx₁) (pts idx₂)) = vn := by
    let c' : Option (Fin k → Fin m) → ℝ := fun o => match o with | none => α | some _ => β * ((m : ℝ) ^ k)⁻¹
    let p' : Option (Fin k → Fin m) → (Fin k → ℝ) := fun o => match o with | none => x | some j => fun i => (j i : ℝ) / (m : ℝ)
    have h1 : ∑ idx₁ : Fin N, ∑ idx₂ : Fin N, coeff idx₁ * coeff idx₂ * τ (euclidDist (pts idx₁) (pts idx₂)) =
        ∑ o₁ : Option (Fin k → Fin m), ∑ o₂ : Option (Fin k → Fin m), c' o₁ * c' o₂ * τ (euclidDist (p' o₁) (p' o₂)) := by
      refine Fintype.sum_equiv e _ _ fun idx₁ => ?_
      exact Fintype.sum_equiv e _ _ fun idx₂ => rfl
    rw [h1, Fintype.sum_option]
    simp only [Fintype.sum_option, c', p', euclidDist_self, hτ.at_zero, mul_one]
    have hcross1 : ∑ j : Fin k → Fin m, α * (β * ((m : ℝ) ^ k)⁻¹) * τ (euclidDist x (fun i => (j i : ℝ) / (m : ℝ))) =
        α * β * ∫ y in Cube k, τ (euclidDist x (snap m y)) := by
      rw [integral_cube_snap_eq_avg (Nat.succ_pos n) (fun u => τ (euclidDist x u))]
      have hrhs : α * β * (((m : ℝ) ^ k)⁻¹ * ∑ j : Fin k → Fin m, τ (euclidDist x (fun i => (j i : ℝ) / (m : ℝ)))) =
          ∑ j : Fin k → Fin m, (α * β * ((m : ℝ) ^ k)⁻¹) * τ (euclidDist x (fun i => (j i : ℝ) / (m : ℝ))) := by
        rw [← mul_assoc, Finset.mul_sum]
      rw [hrhs]
      refine Finset.sum_congr rfl fun j _ => by ac_rfl
    have hcross2 : ∑ j : Fin k → Fin m, β * ((m : ℝ) ^ k)⁻¹ * α * τ (euclidDist (fun i => (j i : ℝ) / (m : ℝ)) x) =
        α * β * ∫ y in Cube k, τ (euclidDist x (snap m y)) := by
      rw [← hcross1]
      exact Finset.sum_congr rfl fun j _ => by rw [euclidDist_symm]; ac_rfl
    have hdouble : ∑ j₁ : Fin k → Fin m, ∑ j₂ : Fin k → Fin m,
        β * ((m : ℝ) ^ k)⁻¹ * (β * ((m : ℝ) ^ k)⁻¹) *
          τ (euclidDist (fun i => (j₁ i : ℝ) / (m : ℝ)) (fun i => (j₂ i : ℝ) / (m : ℝ))) =
        β ^ 2 * ∫ y in Cube k, ∫ z in Cube k, τ (euclidDist (snap m y) (snap m z)) := by
      have hinner : ∀ u : Fin k → ℝ,
          ∫ z in Cube k, τ (euclidDist u (snap m z)) =
            ((m : ℝ) ^ k)⁻¹ * ∑ j₂ : Fin k → Fin m, τ (euclidDist u (fun i => (j₂ i : ℝ) / (m : ℝ))) :=
        fun u => integral_cube_snap_eq_avg (Nat.succ_pos n) (fun w => τ (euclidDist u w))
      rw [integral_cube_snap_eq_avg (Nat.succ_pos n) (fun u => ∫ z in Cube k, τ (euclidDist u (snap m z)))]
      simp_rw [hinner]
      have hrhs : β ^ 2 * (((m : ℝ) ^ k)⁻¹ * ∑ j₁ : Fin k → Fin m,
          ((m : ℝ) ^ k)⁻¹ * ∑ j₂ : Fin k → Fin m,
            τ (euclidDist (fun i => (j₁ i : ℝ) / (m : ℝ)) (fun i => (j₂ i : ℝ) / (m : ℝ)))) =
          ∑ j₁ : Fin k → Fin m, ∑ j₂ : Fin k → Fin m,
            (β ^ 2 * ((m : ℝ) ^ k)⁻¹ * ((m : ℝ) ^ k)⁻¹) *
              τ (euclidDist (fun i => (j₁ i : ℝ) / (m : ℝ)) (fun i => (j₂ i : ℝ) / (m : ℝ))) := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
      rw [hrhs]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by (rw [sq]; ac_rfl)
    rw [Finset.sum_add_distrib, hcross1, hcross2, hdouble]
    simp only [vn, m]
    rw [← sq α, add_assoc (α ^ 2), ← add_assoc (α * β * _), ← two_mul (α * β * _),
      ← add_assoc, ← mul_assoc 2, ← mul_assoc 2]
  exact ⟨by rw [hlin, hf.finite_dim_gaussian N pts hpts_mem coeff, hsum_coeff, hvar_eq],
    hvar_eq ▸ hτ.valid_kernel k N pts hpts_mem coeff⟩

private lemma gaussianProcess_snap_L2_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {μ v₀ : ℝ} {τ : ℝ → ℝ}
    (hτ : AdmissiblePrimitives μ v₀ τ) {f : Ω → (Fin k → ℝ) → ℝ}
    (hf : IsGaussianProcessOnCube P k μ τ f) (x : Fin k → ℝ) (α β : ℝ) :
    let gn : ℕ → Ω → ℝ := fun n ω =>
      (((n + 1 : ℕ) : ℝ) ^ k)⁻¹ * ∑ j : Fin k → Fin (n + 1), f ω (fun i => (j i : ℝ) / ((n + 1 : ℕ) : ℝ))
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal
      (((α * f ω x + β * gn n ω) - (α * f ω x + β * statIntegral k f ω)) ^ 2) ∂P) atTop (nhds 0) := by
  intro gn
  have hmeas_fx : ∀ y : Fin k → ℝ, Measurable (fun ω => f ω y) := fun y =>
    hf.jointly_measurable.comp (measurable_id.prodMk measurable_const)
  have hgn_eq_int : ∀ n ω, gn n ω = ∫ y in Cube k, f ω (snap (n + 1) y) := fun n ω =>
    (integral_cube_snap_eq_avg (Nat.succ_pos n) (f ω)).symm
  have hbound : ∀ n, ∫⁻ ω, ENNReal.ofReal
      (((α * f ω x + β * gn n ω) - (α * f ω x + β * statIntegral k f ω)) ^ 2) ∂P ≤
      ENNReal.ofReal (β ^ 2 * (2 * (1 - τ (Real.sqrt k / ((n : ℝ) + 1))))) := by
    intro n
    have hdiff_eq : ∀ ω, ((α * f ω x + β * gn n ω) - (α * f ω x + β * statIntegral k f ω)) ^ 2 =
        β ^ 2 * (∫ y in Cube k, (f ω (snap (n + 1) y) - f ω y)) ^ 2 := by
      intro ω
      have hsub : gn n ω - statIntegral k f ω = ∫ y in Cube k, (f ω (snap (n + 1) y) - f ω y) := by
        rw [hgn_eq_int n ω, statIntegral,
          integral_sub (integrableOn_snap_comp (Nat.succ_pos n) (f ω)) (hf.integrable_paths ω)]
      have : (α * f ω x + β * gn n ω) - (α * f ω x + β * statIntegral k f ω) = β * (gn n ω - statIntegral k f ω) := by
        rw [add_sub_add_left_eq_sub, mul_sub]
      rw [this, mul_pow, hsub]
    have hcs : ∀ ω, ENNReal.ofReal (((α * f ω x + β * gn n ω) - (α * f ω x + β * statIntegral k f ω)) ^ 2) ≤
        ENNReal.ofReal (β ^ 2) * ∫⁻ y in Cube k, ENNReal.ofReal ((f ω (snap (n + 1) y) - f ω y) ^ 2) := by
      intro ω
      rw [hdiff_eq ω, ENNReal.ofReal_mul (sq_nonneg β)]
      exact mul_le_mul_of_nonneg_left (lintegral_sq_ge_sq_integral_of_prob
        ((integrableOn_snap_comp (Nat.succ_pos n) (f ω)).sub (hf.integrable_paths ω))) bot_le
    have hmeas_2 : Measurable (fun p : Ω × (Fin k → ℝ) =>
        ENNReal.ofReal ((f p.1 (snap (n + 1) p.2) - f p.1 p.2) ^ 2)) := by
      have hm1 : Measurable (fun p : Ω × (Fin k → ℝ) => f p.1 (snap (n + 1) p.2)) :=
        hf.jointly_measurable.comp (measurable_fst.prodMk ((measurable_snap (n + 1)).comp measurable_snd))
      exact ((hm1.sub hf.jointly_measurable).pow_const 2).ennreal_ofReal
    have hpt_y : ∀ y ∈ Cube k,
        ∫⁻ ω, ENNReal.ofReal ((f ω (snap (n + 1) y) - f ω y) ^ 2) ∂P ≤
          ENNReal.ofReal (2 * (1 - τ (Real.sqrt k / ((n : ℝ) + 1)))) := by
      intro y hy
      let pts2 : Fin 2 → (Fin k → ℝ) := ![snap (n + 1) y, y]
      let coeff2 : Fin 2 → ℝ := ![1, -1]
      have hpts2_mem : ∀ j : Fin 2, pts2 j ∈ Cube k := fun j => by
        fin_cases j
        · exact snap_mem_cube (Nat.succ_pos n) hy
        · exact hy
      have hlaw2 := hf.finite_dim_gaussian 2 pts2 hpts2_mem coeff2
      have hlin2 : (fun ω => ∑ j : Fin 2, coeff2 j * f ω (pts2 j)) = fun ω => f ω (snap (n + 1) y) - f ω y := by
        ext ω; simp [Fin.sum_univ_two, coeff2, pts2]; rfl
      have hmean2 : μ * ∑ j : Fin 2, coeff2 j = 0 := by simp [Fin.sum_univ_two, coeff2]
      have hvar2 : ∑ i : Fin 2, ∑ j : Fin 2, coeff2 i * coeff2 j * τ (euclidDist (pts2 i) (pts2 j)) =
          2 * (1 - τ (euclidDist (snap (n + 1) y) y)) := by
        simp only [Fin.sum_univ_two, coeff2, pts2, Matrix.cons_val_zero, Matrix.cons_val_one,
          euclidDist_self, hτ.at_zero]
        rw [euclidDist_symm y (snap (n + 1) y), mul_sub, two_mul, two_mul]
        simp only [mul_one, one_mul, neg_one_mul, neg_neg, sub_eq_add_neg, neg_add]; ac_rfl
      rw [hlin2, hmean2, hvar2] at hlaw2
      have hvar2_nn : 0 ≤ 2 * (1 - τ (euclidDist (snap (n + 1) y) y)) := by
        have := hτ.le_one (euclidDist_nonneg (snap (n + 1) y) y); positivity
      have hsub_meas : Measurable (fun ω => f ω (snap (n + 1) y) - f ω y) :=
        (hmeas_fx (snap (n + 1) y)).sub (hmeas_fx y)
      have hmap : ∫⁻ ω, ENNReal.ofReal ((f ω (snap (n + 1) y) - f ω y) ^ 2) ∂P =
          ∫⁻ u, ENNReal.ofReal (u ^ 2) ∂(P.map (fun ω => f ω (snap (n + 1) y) - f ω y)) := by
        rw [lintegral_map (by fun_prop) hsub_meas]
      rw [hmap, hlaw2]
      have hmv := gaussianMeasure_mean_and_var (m := 0) hvar2_nn
      rw [← ofReal_integral_eq_lintegral_ofReal hmv.2.1 (ae_of_all _ fun _ => sq_nonneg _)]
      have hsq_eq : (fun u : ℝ => u ^ 2) = fun u => (u - 0) ^ 2 := by ext u; rw [sub_zero]
      rw [hsq_eq, hmv.2.2.2]
      apply ENNReal.ofReal_le_ofReal
      have hdist : euclidDist (snap (n + 1) y) y ≤ Real.sqrt k / ((n : ℝ) + 1) := by
        rw [euclidDist_symm]; exact_mod_cast euclidDist_snap_le (Nat.succ_pos n) hy
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (hτ.strictAntiOn.antitoneOn (Set.mem_Ici.mpr (euclidDist_nonneg _ _))
          (Set.mem_Ici.mpr (by positivity)) hdist) 1) zero_le_two
    calc ∫⁻ ω, ENNReal.ofReal (((α * f ω x + β * gn n ω) - (α * f ω x + β * statIntegral k f ω)) ^ 2) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (β ^ 2) * ∫⁻ y in Cube k, ENNReal.ofReal ((f ω (snap (n + 1) y) - f ω y) ^ 2) ∂volume) ∂P :=
          lintegral_mono hcs
      _ = ENNReal.ofReal (β ^ 2) * ∫⁻ ω, (∫⁻ y in Cube k, ENNReal.ofReal ((f ω (snap (n + 1) y) - f ω y) ^ 2) ∂volume) ∂P :=
          lintegral_const_mul _ (hmeas_2.lintegral_prod_right')
      _ = ENNReal.ofReal (β ^ 2) * ∫⁻ y in Cube k, (∫⁻ ω, ENNReal.ofReal ((f ω (snap (n + 1) y) - f ω y) ^ 2) ∂P) ∂volume := by
          rw [lintegral_lintegral_swap hmeas_2.aemeasurable]
      _ ≤ ENNReal.ofReal (β ^ 2) * ∫⁻ _y in Cube k, ENNReal.ofReal (2 * (1 - τ (Real.sqrt k / ((n : ℝ) + 1)))) ∂volume :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono' (measurableSet_cube k) hpt_y) bot_le
      _ = ENNReal.ofReal (β ^ 2 * (2 * (1 - τ (Real.sqrt k / ((n : ℝ) + 1))))) := by
          rw [setLIntegral_const, volume_cube, mul_one, ← ENNReal.ofReal_mul (sq_nonneg β)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hbound
  have harg : Tendsto (fun n : ℕ => Real.sqrt k / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hτ_lim : Tendsto (fun n : ℕ => τ (Real.sqrt k / ((n : ℝ) + 1))) atTop (nhds 1) := by
    have hlim0 : Tendsto (fun n : ℕ => τ (Real.sqrt k / ((n : ℝ) + 1))) atTop (nhds (τ 0)) :=
      (hτ.continuousOn.continuousWithinAt (Set.mem_Ici.mpr le_rfl)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
          (Eventually.of_forall fun _ => Set.mem_Ici.mpr (by positivity)))
    rwa [hτ.at_zero] at hlim0
  have hreal_lim : Tendsto (fun n : ℕ => β ^ 2 * (2 * (1 - τ (Real.sqrt k / ((n : ℝ) + 1))))) atTop (nhds 0) := by
    simpa [sub_self, mul_zero] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hτ_lim).const_mul 2).const_mul (β ^ 2)
  simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal_lim

lemma gaussianProcess_joint_stat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {μ v₀ : ℝ} {τ : ℝ → ℝ}
    (hτ : AdmissiblePrimitives μ v₀ τ) {f : Ω → (Fin k → ℝ) → ℝ}
    (hf : IsGaussianProcessOnCube P k μ τ f) {x : Fin k → ℝ} (hx : x ∈ Cube k) (α β : ℝ) :
    Measurable (statIntegral k f) ∧
    0 ≤ α ^ 2 + 2 * α * β * covStat k τ x + β ^ 2 * varStat k τ ∧
    P.map (fun ω => α * f ω x + β * statIntegral k f ω) =
      gaussianMeasure (μ * (α + β))
        (α ^ 2 + 2 * α * β * covStat k τ x + β ^ 2 * varStat k τ) := by
  have hmeas_fbar : Measurable (statIntegral k f) :=
    (hf.jointly_measurable.stronglyMeasurable.integral_prod_right).measurable
  have hmeas_fx : ∀ y : Fin k → ℝ, Measurable (fun ω => f ω y) := fun y =>
    hf.jointly_measurable.comp (measurable_id.prodMk measurable_const)
  let gn : ℕ → Ω → ℝ := fun n ω =>
    (((n + 1 : ℕ) : ℝ) ^ k)⁻¹ * ∑ j : Fin k → Fin (n + 1), f ω (fun i => (j i : ℝ) / ((n + 1 : ℕ) : ℝ))
  have hgn_meas : ∀ n, Measurable (gn n) := fun n =>
    (Finset.measurable_sum _ fun j _ => hmeas_fx _).const_mul _
  let vn : ℕ → ℝ := fun n =>
    α ^ 2 + 2 * α * β * (∫ y in Cube k, τ (euclidDist x (snap (n + 1) y))) +
      β ^ 2 * (∫ y in Cube k, ∫ z in Cube k, τ (euclidDist (snap (n + 1) y) (snap (n + 1) z)))
  have hlaw_and_nn : ∀ n, P.map (fun ω => α * f ω x + β * gn n ω) = gaussianMeasure (μ * (α + β)) (vn n) ∧ 0 ≤ vn n :=
    fun n => gaussianProcess_snap_law hτ hf hx α β n
  have ⟨hlim1, hlim2⟩ := tendsto_snap_covStat_and_varStat hτ x
  have hvn_lim : Tendsto vn atTop (nhds (α ^ 2 + 2 * α * β * covStat k τ x + β ^ 2 * varStat k τ)) :=
    (tendsto_const_nhds.add (hlim1.const_mul (2 * α * β))).add (hlim2.const_mul (β ^ 2))
  have hv_nonneg : 0 ≤ α ^ 2 + 2 * α * β * covStat k τ x + β ^ 2 * varStat k τ :=
    ge_of_tendsto' hvn_lim (fun n => (hlaw_and_nn n).2)
  exact ⟨hmeas_fbar, hv_nonneg, gaussian_law_of_L2_tendsto
    ((hmeas_fx x).const_mul α |>.add (hmeas_fbar.const_mul β))
    (fun n => (hmeas_fx x).const_mul α |>.add ((hgn_meas n).const_mul β))
    hv_nonneg (fun n => (hlaw_and_nn n).2) (fun n => (hlaw_and_nn n).1) hvn_lim
    (gaussianProcess_snap_L2_tendsto hτ hf x α β)⟩

/-! ### Gaussian Conditional Expectation and Version Invariance -/

private lemma bivariate_gaussian_R_cos_sin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R V : Ω → ℝ} (hR_meas : Measurable R) (hV : Measurable V)
    (hR_int : Integrable R P) {m₂ vR v₂ : ℝ} (hvR : 0 ≤ vR) (hv₂ : 0 < v₂)
    (hRV_law : ∀ s t : ℝ, P.map (fun ω => s * R ω + t * V ω) =
      gaussianMeasure (t * m₂) (s ^ 2 * vR + t ^ 2 * v₂))
    (t : ℝ) :
    (∫ ω, R ω * Real.cos (t * V ω) ∂P = 0) ∧ (∫ ω, R ω * Real.sin (t * V ω) ∂P = 0) := by
  have hcos_eq : ∀ s : ℝ, ∫ ω, Real.cos (s * R ω + t * V ω) ∂P =
      Real.exp (-(s ^ 2 * vR + t ^ 2 * v₂) / 2) * Real.cos (t * m₂) := by
    intro s
    have hlin_m : Measurable (fun ω => s * R ω + t * V ω) := (hR_meas.const_mul s).add (hV.const_mul t)
    have hm := (gaussianMeasure_cos_and_sin (m := t * m₂) (v := s ^ 2 * vR + t ^ 2 * v₂)
      (by positivity) 1).1
    simp only [one_mul, one_pow] at hm
    rw [← hRV_law s t, integral_map hlin_m.aemeasurable Real.continuous_cos.aestronglyMeasurable] at hm
    exact hm
  have hsin_eq : ∀ s : ℝ, ∫ ω, Real.sin (s * R ω + t * V ω) ∂P =
      Real.exp (-(s ^ 2 * vR + t ^ 2 * v₂) / 2) * Real.sin (t * m₂) := by
    intro s
    have hlin_m : Measurable (fun ω => s * R ω + t * V ω) := (hR_meas.const_mul s).add (hV.const_mul t)
    have hm := (gaussianMeasure_cos_and_sin (m := t * m₂) (v := s ^ 2 * vR + t ^ 2 * v₂)
      (by positivity) 1).2
    simp only [one_mul, one_pow] at hm
    rw [← hRV_law s t, integral_map hlin_m.aemeasurable Real.continuous_sin.aestronglyMeasurable] at hm
    exact hm
  have hderiv_rhs_zero : ∀ C : ℝ,
      HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 * vR + t ^ 2 * v₂) / 2) * C) 0 0 := by
    intro C
    have h0 : HasDerivAt (fun s : ℝ => -(s ^ 2 * vR + t ^ 2 * v₂) / 2) 0 0 := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      have h1 := ((hp.mul_const vR).add_const (t ^ 2 * v₂)).neg.div_const 2
      simpa using h1
    simpa using h0.exp.mul_const C
  have hderiv_trig : ∀ (φ φ' : ℝ → ℝ), Continuous φ → (∀ u, |φ u| ≤ 1) →
      LipschitzWith 1 φ →
      (∀ (g : ℝ → ℝ) (g' x : ℝ), HasDerivAt g g' x → HasDerivAt (fun s => φ (g s)) (φ' (g x) * g') x) →
      HasDerivAt (fun s : ℝ => ∫ ω, φ (s * R ω + t * V ω) ∂P)
        (∫ ω, R ω * φ' (t * V ω) ∂P) 0 := by
    intro φ φ' hφ_cont hφ_bd hφ_lip hφ_comp
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : ∀ s : ℝ, s ≠ 0 →
        s⁻¹ • ((∫ ω, φ ((0 + s) * R ω + t * V ω) ∂P) - ∫ ω, φ (0 * R ω + t * V ω) ∂P) =
        ∫ ω, s⁻¹ * (φ (s * R ω + t * V ω) - φ (t * V ω)) ∂P := by
      intro s _
      have hi : ∀ c : ℝ, Integrable (fun ω => φ (c * R ω + t * V ω)) P := fun c =>
        (integrable_const (1 : ℝ)).mono' (hφ_cont.measurable.comp
          ((hR_meas.const_mul c).add (hV.const_mul t))).aestronglyMeasurable
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hφ_bd _)
      rw [smul_eq_mul, ← integral_sub (hi (0 + s)) (hi 0), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [zero_add, zero_mul]
    have heq : (fun s : ℝ => s⁻¹ • ((∫ ω, φ ((0 + s) * R ω + t * V ω) ∂P) -
        ∫ ω, φ (0 * R ω + t * V ω) ∂P)) =ᶠ[𝓝[≠] 0]
        fun s => ∫ ω, s⁻¹ * (φ (s * R ω + t * V ω) - φ (t * V ω)) ∂P := by
      filter_upwards [self_mem_nhdsWithin] with s hs; exact hslope s hs
    rw [tendsto_congr' heq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun ω => |R ω|) ?_ ?_
      hR_int.abs ?_
    · exact Eventually.of_forall fun s =>
        (((hφ_cont.measurable.comp ((hR_meas.const_mul s).add (hV.const_mul t))).sub
          (hφ_cont.measurable.comp (hV.const_mul t))).const_mul s⁻¹).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      have hlip : |φ (s * R ω + t * V ω) - φ (t * V ω)| ≤ |s| * |R ω| := by
        have h1 := hφ_lip.dist_le_mul (s * R ω + t * V ω) (t * V ω)
        simp only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_cancel_right, abs_mul] at h1
        exact h1
      calc |s|⁻¹ * |φ (s * R ω + t * V ω) - φ (t * V ω)|
          ≤ |s|⁻¹ * (|s| * |R ω|) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg s))
        _ = |R ω| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hs), one_mul]
    · filter_upwards with ω
      have h0 : HasDerivAt (fun s : ℝ => s * R ω + t * V ω) (R ω) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (R ω)).add_const (t * V ω)
        rw [one_mul] at h1; exact h1
      have hd : HasDerivAt (fun s : ℝ => φ (s * R ω + t * V ω)) (R ω * φ' (t * V ω)) 0 := by
        have h1 := hφ_comp _ _ _ h0
        rw [zero_mul, zero_add, mul_comm (φ' (t * V ω)) (R ω)] at h1
        exact h1
      have htend := hasDerivAt_iff_tendsto_slope_zero.mp hd
      have hfun : (fun s : ℝ => s⁻¹ • (φ ((0 + s) * R ω + t * V ω) - φ (0 * R ω + t * V ω))) =
          fun s => s⁻¹ * (φ (s * R ω + t * V ω) - φ (t * V ω)) := by
        ext s; simp only [zero_add, zero_mul, smul_eq_mul]
      rw [← hfun]; exact htend
  have hd_sin : HasDerivAt (fun s : ℝ => ∫ ω, Real.sin (s * R ω + t * V ω) ∂P)
      (∫ ω, R ω * Real.cos (t * V ω) ∂P) 0 :=
    hderiv_trig Real.sin Real.cos Real.continuous_sin Real.abs_sin_le_one
      Real.lipschitzWith_sin (fun _ _ _ h => h.sin)
  have hd_cos : HasDerivAt (fun s : ℝ => ∫ ω, Real.cos (s * R ω + t * V ω) ∂P)
      (-(∫ ω, R ω * Real.sin (t * V ω) ∂P)) 0 := by
    have h := hderiv_trig Real.cos (fun u => -Real.sin u) Real.continuous_cos Real.abs_cos_le_one
      Real.lipschitzWith_cos (fun _ _ _ h => h.cos)
    simpa only [mul_neg, integral_neg] using h
  have h1 : ∫ ω, R ω * Real.cos (t * V ω) ∂P = 0 := by
    have hfun : (fun s : ℝ => ∫ ω, Real.sin (s * R ω + t * V ω) ∂P) =
        fun s => Real.exp (-(s ^ 2 * vR + t ^ 2 * v₂) / 2) * Real.sin (t * m₂) := funext hsin_eq
    rw [hfun] at hd_sin
    exact hd_sin.unique (hderiv_rhs_zero (Real.sin (t * m₂)))
  have h2 : ∫ ω, R ω * Real.sin (t * V ω) ∂P = 0 := by
    have hfun : (fun s : ℝ => ∫ ω, Real.cos (s * R ω + t * V ω) ∂P) =
        fun s => Real.exp (-(s ^ 2 * vR + t ^ 2 * v₂) / 2) * Real.cos (t * m₂) := funext hcos_eq
    rw [hfun] at hd_cos
    exact neg_eq_zero.mp (hd_cos.unique (hderiv_rhs_zero (Real.cos (t * m₂))))
  exact ⟨h1, h2⟩

private lemma bivariate_gaussian_R_gauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R V : Ω → ℝ} (hR_meas : Measurable R) (hV : Measurable V)
    (hR_int : Integrable R P)
    (hR_cos_sin : ∀ t : ℝ, (∫ ω, R ω * Real.cos (t * V ω) ∂P = 0) ∧ (∫ ω, R ω * Real.sin (t * V ω) ∂P = 0))
    {η : ℝ} (hη : 0 < η) (y : ℝ) :
    ∫ ω, R ω * gaussianPDF (V ω) (2 * η) y ∂P = 0 := by
  have h1 : ∀ ω, gaussianPDF (V ω) (2 * η) y =
      (2 * Real.pi)⁻¹ * ∫ t : ℝ, Real.exp (-η * t ^ 2) * Real.cos ((V ω - y) * t) := by
    intro ω
    rw [integral_exp_neg_mul_sq_mul_cos hη (V ω - y)]
    unfold gaussianPDF
    have hsr : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / η) = (Real.sqrt (2 * Real.pi * (2 * η)))⁻¹ := by
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [← Real.sqrt_inv, ← Real.sqrt_sq (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)),
        ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      rw [sq, div_eq_mul_inv, mul_inv, mul_inv, mul_inv, mul_inv,
        show (2 : ℝ)⁻¹ * Real.pi⁻¹ * ((2 : ℝ)⁻¹ * Real.pi⁻¹) * (Real.pi * η⁻¹) =
          (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ * Real.pi⁻¹ * η⁻¹ * (Real.pi⁻¹ * Real.pi) by ac_rfl,
        inv_mul_cancel₀ hpi.ne', mul_one]
      ac_rfl
    calc (Real.sqrt (2 * Real.pi * (2 * η)))⁻¹ * Real.exp (-((y - V ω) ^ 2) / (2 * (2 * η)))
        = ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / η)) * Real.exp (-((V ω - y) ^ 2) / (4 * η)) := by
          rw [← hsr, show (y - V ω) ^ 2 = (V ω - y) ^ 2 by rw [← neg_sq, neg_sub],
            show 2 * (2 * η) = 4 * η by rw [← mul_assoc]; norm_num]
      _ = (2 * Real.pi)⁻¹ * (Real.sqrt (Real.pi / η) * Real.exp (-(V ω - y) ^ 2 / (4 * η))) := by
          rw [mul_assoc]
  have hint_prod : Integrable (fun p : Ω × ℝ => R p.1 * (Real.exp (-η * p.2 ^ 2) * Real.cos ((V p.1 - y) * p.2)))
      (P.prod volume) := by
    have hdom : Integrable (fun p : Ω × ℝ => |R p.1| * Real.exp (-η * p.2 ^ 2)) (P.prod volume) :=
      hR_int.abs.mul_prod (integrable_exp_neg_mul_sq hη)
    refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((hR_meas.comp measurable_fst).mul
        ((Real.continuous_exp.measurable.comp ((measurable_snd.pow_const 2).const_mul (-η))).mul
          (Real.continuous_cos.measurable.comp (((hV.comp measurable_fst).sub_const y).mul measurable_snd)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |R p.1| * (Real.exp (-η * p.2 ^ 2) * |Real.cos ((V p.1 - y) * p.2)|)
          ≤ |R p.1| * (Real.exp (-η * p.2 ^ 2) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le) (abs_nonneg _)
        _ = |R p.1| * Real.exp (-η * p.2 ^ 2) := by rw [mul_one]
  have hinner0 : ∀ t : ℝ, ∫ ω, R ω * (Real.exp (-η * t ^ 2) * Real.cos ((V ω - y) * t)) ∂P = 0 := by
    intro t
    have hexp : (fun ω => R ω * (Real.exp (-η * t ^ 2) * Real.cos ((V ω - y) * t))) =
        fun ω => (Real.exp (-η * t ^ 2) * Real.cos (t * y)) * (R ω * Real.cos (t * V ω)) +
          (Real.exp (-η * t ^ 2) * Real.sin (t * y)) * (R ω * Real.sin (t * V ω)) := by
      ext ω
      have : (V ω - y) * t = t * V ω - t * y := by rw [mul_comm, mul_sub]
      rw [this, Real.cos_sub, mul_add, mul_add]; congr 1 <;> ac_rfl
    have hc : Integrable (fun ω => R ω * Real.cos (t * V ω)) P :=
      hR_int.abs.mono' (hR_meas.mul (Real.continuous_cos.measurable.comp (hV.const_mul t))).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have hs : Integrable (fun ω => R ω * Real.sin (t * V ω)) P :=
      hR_int.abs.mono' (hR_meas.mul (Real.continuous_sin.measurable.comp (hV.const_mul t))).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    rw [hexp, integral_add (hc.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul,
      (hR_cos_sin t).1, (hR_cos_sin t).2, mul_zero, mul_zero, add_zero]
  have hrewrite : (fun ω => R ω * gaussianPDF (V ω) (2 * η) y) =
      fun ω => (2 * Real.pi)⁻¹ * ∫ t : ℝ, R ω * (Real.exp (-η * t ^ 2) * Real.cos ((V ω - y) * t)) := by
    ext ω; rw [h1 ω, integral_const_mul]; ac_rfl
  rw [hrewrite, integral_const_mul, integral_integral_swap hint_prod,
    show (fun t : ℝ => ∫ ω, R ω * (Real.exp (-η * t ^ 2) * Real.cos ((V ω - y) * t)) ∂P) = fun _ => 0 from funext hinner0,
    integral_zero, mul_zero]

private lemma bivariate_gaussian_R_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R V : Ω → ℝ} (hR_meas : Measurable R) (hV : Measurable V)
    (hR_int : Integrable R P) {m₂ v₂ : ℝ} (hv₂ : 0 < v₂) (hV_law : P.map V = gaussianMeasure m₂ v₂)
    (hR_gauss : ∀ (η : ℝ), 0 < η → ∀ y : ℝ, ∫ ω, R ω * gaussianPDF (V ω) (2 * η) y ∂P = 0) (a : ℝ) :
    ∫ ω in V ⁻¹' Set.Iic a, R ω ∂P = 0 := by
  have hCDF_zero : ∀ η : ℝ, 0 < η →
      ∫ ω, R ω * stdNormalCDF ((a - V ω) / Real.sqrt (2 * η)) ∂P = 0 := by
    intro η hη
    have h2η : 0 < 2 * η := by positivity
    have hinner_y : ∀ ω, ∫ y in Set.Iic a, gaussianPDF (V ω) (2 * η) y =
        stdNormalCDF ((a - V ω) / Real.sqrt (2 * η)) := by
      intro ω
      have hgm := gaussianMeasure_Iic_pos (m := V ω) h2η a
      unfold gaussianMeasure at hgm
      simp only [h2η, ↓reduceIte, withDensity_apply _ measurableSet_Iic] at hgm
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDF h2η).integrableOn
        (ae_of_all _ fun y => (gaussianPDF_pos h2η y).le)] at hgm
      have hnn : 0 ≤ ∫ y in Set.Iic a, gaussianPDF (V ω) (2 * η) y :=
        setIntegral_nonneg measurableSet_Iic (fun y _ => (gaussianPDF_pos h2η y).le)
      exact (ENNReal.ofReal_eq_ofReal_iff hnn (stdNormalCDF_nonneg _)).mp hgm
    let F : Ω × ℝ → ℝ := fun p => R p.1 * gaussianPDF (V p.1) (2 * η) p.2
    have hmeas_prod : Measurable F := by
      change Measurable (fun p : Ω × ℝ => R p.1 * ((Real.sqrt (2 * Real.pi * (2 * η)))⁻¹ *
        Real.exp (-((p.2 - V p.1) ^ 2) / (2 * (2 * η)))))
      exact (hR_meas.comp measurable_fst).mul
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          ((((measurable_snd.sub (hV.comp measurable_fst)).pow_const 2).neg).div_const _)))
    have hint_prod : Integrable F (P.prod (volume.restrict (Set.Iic a))) := by
      refine (integrable_prod_iff hmeas_prod.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun ω => ((integrable_gaussianPDF (m := V ω) h2η).integrableOn).const_mul (R ω), ?_⟩
      have hnorm_eq : (fun ω => ∫ y in Set.Iic a, ‖F (ω, y)‖) =
          fun ω => |R ω| * stdNormalCDF ((a - V ω) / Real.sqrt (2 * η)) := by
        ext ω
        change ∫ y in Set.Iic a, ‖R ω * gaussianPDF (V ω) (2 * η) y‖ = _
        have heq : ∫ y in Set.Iic a, ‖R ω * gaussianPDF (V ω) (2 * η) y‖ =
            |R ω| * ∫ y in Set.Iic a, gaussianPDF (V ω) (2 * η) y := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Iic (fun y _ => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianPDF_pos h2η y)]
        rw [heq, hinner_y ω]
      rw [hnorm_eq]
      refine hR_int.abs.mono'
        ((continuous_abs.measurable.comp hR_meas).mul (stdNormalCDF_continuous.measurable.comp
          ((measurable_const.sub hV).div_const _))).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (stdNormalCDF_nonneg _))]
      exact mul_le_of_le_one_right (abs_nonneg _) (stdNormalCDF_le_one _)
    have hrew : (fun ω => R ω * stdNormalCDF ((a - V ω) / Real.sqrt (2 * η))) =
        fun ω => ∫ y in Set.Iic a, F (ω, y) := funext fun ω => by
      change R ω * stdNormalCDF ((a - V ω) / Real.sqrt (2 * η)) = ∫ y in Set.Iic a, R ω * gaussianPDF (V ω) (2 * η) y
      rw [integral_const_mul, hinner_y ω]
    rw [hrew, integral_integral_swap hint_prod,
      show (fun y : ℝ => ∫ ω, F (ω, y) ∂P) = fun _ => 0 from funext (hR_gauss η hη), integral_zero]
  have hV_ne_a : ∀ᵐ ω ∂P, V ω ≠ a := by
    rw [ae_iff]; simp only [ne_eq, not_not]
    have hmap_a : P (V ⁻¹' {a}) = gaussianMeasure m₂ v₂ {a} := by
      rw [← Measure.map_apply hV (measurableSet_singleton a), hV_law]
    have hnull : gaussianMeasure m₂ v₂ {a} = 0 := by
      unfold gaussianMeasure
      simp only [hv₂, ↓reduceIte, withDensity_apply _ (measurableSet_singleton a),
        Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
    simpa [Set.preimage] using hmap_a.trans hnull
  have hlim : Tendsto (fun n : ℕ => ∫ ω, R ω * stdNormalCDF ((a - V ω) / Real.sqrt (2 * (1 / ((n : ℝ) + 1)))) ∂P)
      atTop (nhds (∫ ω, Set.indicator (V ⁻¹' Set.Iic a) R ω ∂P)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun ω => |R ω|) ?_ ?_ hR_int.abs ?_
    · exact Eventually.of_forall fun n =>
        (hR_meas.mul (stdNormalCDF_continuous.measurable.comp
          ((measurable_const.sub hV).div_const _))).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdNormalCDF_nonneg _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (stdNormalCDF_le_one _)
    · filter_upwards [hV_ne_a] with ω hω
      have hsr_pos : Tendsto (fun n : ℕ => Real.sqrt (2 * (1 / ((n : ℝ) + 1)))) atTop (nhds 0) := by
        rw [← Real.sqrt_zero]
        exact (Real.continuous_sqrt.tendsto 0).comp (by simpa [mul_zero] using tendsto_one_div_succ.const_mul 2)
      have hsr_nhds : Tendsto (fun n : ℕ => Real.sqrt (2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsr_pos
          (Eventually.of_forall fun n => Real.sqrt_pos.mpr (by positivity))
      have hinv := tendsto_inv_nhdsGT_zero.comp hsr_nhds
      rcases lt_or_gt_of_ne hω with hlt | hgt
      · have hdiv : Tendsto (fun n : ℕ => (a - V ω) / Real.sqrt (2 * (1 / ((n : ℝ) + 1)))) atTop atTop := by
          simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop (sub_pos.mpr hlt) hinv
        simpa [Set.indicator_of_mem, Set.mem_preimage, Set.mem_Iic, le_of_lt hlt] using
          (stdNormalCDF_tendsto_atTop.comp hdiv).const_mul (R ω)
      · have hdiv : Tendsto (fun n : ℕ => (a - V ω) / Real.sqrt (2 * (1 / ((n : ℝ) + 1)))) atTop atBot := by
          simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hgt) hinv
        simpa [Set.indicator_of_notMem, Set.mem_preimage, Set.mem_Iic, not_le.mpr hgt] using
          (stdNormalCDF_tendsto_atBot.comp hdiv).const_mul (R ω)
  rw [show (fun n : ℕ => ∫ ω, R ω * stdNormalCDF ((a - V ω) / Real.sqrt (2 * (1 / ((n : ℝ) + 1)))) ∂P) = fun _ => 0 from
    funext fun n => hCDF_zero (1 / ((n : ℝ) + 1)) (by positivity)] at hlim
  have heq0 := tendsto_nhds_unique hlim tendsto_const_nhds
  rwa [integral_indicator (hV measurableSet_Iic)] at heq0

lemma bivariate_gaussian_condExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V)
    {m₁ m₂ v₁ v₂ c : ℝ} (hv₂ : 0 < v₂)
    (hlaw : ∀ a b : ℝ, P.map (fun ω => a * U ω + b * V ω) =
      gaussianMeasure (a * m₁ + b * m₂) (a ^ 2 * v₁ + 2 * a * b * c + b ^ 2 * v₂))
    (hvr_nn : 0 ≤ v₁ - c ^ 2 / v₂) :
    StronglyMeasurable[MeasurableSpace.comap V inferInstance] (fun ω => m₁ + (c / v₂) * (V ω - m₂)) ∧
    Integrable (fun ω => m₁ + (c / v₂) * (V ω - m₂)) P ∧
    ∀ s : Set Ω, MeasurableSet[MeasurableSpace.comap V inferInstance] s →
      ∫ ω in s, (m₁ + (c / v₂) * (V ω - m₂)) ∂P = ∫ ω in s, U ω ∂P := by
  let R : Ω → ℝ := fun ω => (U ω - m₁) - (c / v₂) * (V ω - m₂)
  have hR_meas : Measurable R := (hU.sub_const m₁).sub ((hV.sub_const m₂).const_mul _)
  have hU_law : P.map U = gaussianMeasure m₁ v₁ := by have h := hlaw 1 0; simpa using h
  have hV_law : P.map V = gaussianMeasure m₂ v₂ := by have h := hlaw 0 1; simpa using h
  have hv₁_nn : 0 ≤ v₁ := le_trans (by positivity : 0 ≤ c ^ 2 / v₂) (sub_nonneg.mp hvr_nn)
  have hint_of_map : ∀ {W : Ω → ℝ} {m v : ℝ}, Measurable W → 0 ≤ v →
      P.map W = gaussianMeasure m v → Integrable W P := fun {_ m _} hW hv hmap => by
    have h := hmap ▸ (gaussianMeasure_mean_and_var (m := m) hv).1
    exact (integrable_map_measure h.aestronglyMeasurable hW.aemeasurable).mp h
  have hU_int : Integrable U P := hint_of_map hU hv₁_nn hU_law
  have hV_int : Integrable V P := hint_of_map hV hv₂.le hV_law
  have hR_int : Integrable R P :=
    (hU_int.sub (integrable_const m₁)).sub ((hV_int.sub (integrable_const m₂)).const_mul _)
  let vR : ℝ := v₁ - c ^ 2 / v₂
  have hRV_law : ∀ s t : ℝ, P.map (fun ω => s * R ω + t * V ω) =
      gaussianMeasure (t * m₂) (s ^ 2 * vR + t ^ 2 * v₂) := by
    intro s t
    let d : ℝ := s * ((c / v₂) * m₂ - m₁)
    have hadd_m : Measurable (fun x : ℝ => x + d) := measurable_id.add_const d
    have hlin_m : Measurable (fun ω => s * U ω + (t - s * (c / v₂)) * V ω) :=
      (hU.const_mul s).add (hV.const_mul _)
    have heq : (fun ω => s * R ω + t * V ω) = (fun x => x + d) ∘ (fun ω => s * U ω + (t - s * (c / v₂)) * V ω) := by
      ext ω; simp only [Function.comp_apply, R, d, mul_sub, sub_mul]
      rw [show s * (c / v₂ * V ω) = s * (c / v₂) * V ω by ac_rfl,
        show s * (c / v₂ * m₂) = s * (c / v₂) * m₂ by ac_rfl]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_left_comm, add_comm]
    have hv_eq : s ^ 2 * v₁ + 2 * s * (t - s * (c / v₂)) * c + (t - s * (c / v₂)) ^ 2 * v₂ =
        s ^ 2 * vR + t ^ 2 * v₂ := by
      simp only [vR, sub_sq, mul_sub, sub_mul, add_mul]
      have h1 : (s * (c / v₂)) ^ 2 * v₂ = s ^ 2 * (c ^ 2 / v₂) := by
        rw [mul_pow, div_pow, mul_assoc, div_mul_eq_mul_div, sq v₂, mul_div_mul_right _ _ hv₂.ne']
      have h2 : 2 * t * (s * (c / v₂)) * v₂ = 2 * s * t * c := by
        rw [show 2 * t * (s * (c / v₂)) * v₂ = (2 * s * t) * (c / v₂ * v₂) by ac_rfl, div_mul_cancel₀ _ hv₂.ne']
      have h3 : 2 * s * (s * (c / v₂)) * c = 2 * (s ^ 2 * (c ^ 2 / v₂)) := by
        rw [sq s, sq c, div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
      rw [h1, h2, h3, show 2 * (s ^ 2 * (c ^ 2 / v₂)) = s ^ 2 * (c ^ 2 / v₂) + s ^ 2 * (c ^ 2 / v₂) by rw [two_mul]]
      have hcancel : ∀ a b x y : ℝ, a + (b - (x + x)) + (y - b + x) = a - x + y := fun a b x y => by
        rw [add_assoc a, add_comm (b - (x + x)), add_assoc (y - b) x, add_comm x (b - (x + x)),
          ← add_assoc (y - b), sub_add_sub_cancel y b (x + x), sub_add_eq_add_sub y (x + x) x,
          add_sub_assoc y x (x + x), sub_add_eq_sub_sub x x x, sub_self, zero_sub, ← sub_eq_add_neg,
          ← add_sub_assoc a y x, add_sub_right_comm a y x]
      exact hcancel _ _ _ _
    have hv_nn : 0 ≤ s ^ 2 * vR + t ^ 2 * v₂ := by positivity
    have hm_eq : (s * m₁ + (t - s * (c / v₂)) * m₂) + d = t * m₂ := by
      simp only [d, sub_mul, mul_sub]
      rw [show s * (c / v₂ * m₂) = s * (c / v₂) * m₂ by ac_rfl,
        add_assoc (s * m₁), sub_add_sub_cancel, add_sub_cancel]
    rw [heq, ← Measure.map_map hadd_m hlin_m,
      hlaw s (t - s * (c / v₂)), hv_eq, gaussianMeasure_map_add_const _ _ _ hv_nn, hm_eq]
  have hR_cos_sin := bivariate_gaussian_R_cos_sin hR_meas hV hR_int hvr_nn hv₂ hRV_law
  have hR_gauss : ∀ (η : ℝ), 0 < η → ∀ y : ℝ, ∫ ω, R ω * gaussianPDF (V ω) (2 * η) y ∂P = 0 :=
    fun _ hη y => bivariate_gaussian_R_gauss hR_meas hV hR_int hR_cos_sin hη y
  have hR_Iic : ∀ a : ℝ, ∫ ω in V ⁻¹' Set.Iic a, R ω ∂P = 0 :=
    fun a => bivariate_gaussian_R_Iic hR_meas hV hR_int hv₂ hV_law hR_gauss a
  have hR_all : ∀ s : Set ℝ, MeasurableSet s → ∫ ω in V ⁻¹' s, R ω ∂P = 0 := by
    have hIic_gen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (Set.range Set.Iic) :=
      borel_eq_generateFrom_Iic ℝ
    have hpi : IsPiSystem (Set.range (Set.Iic : ℝ → Set ℝ)) := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact ⟨min a b, Set.Iic_inter_Iic.symm⟩
    intro s hs
    refine MeasurableSpace.induction_on_inter hIic_gen hpi ?_ ?_ ?_ ?_ s hs
    · simp
    · rintro _ ⟨a, rfl⟩; exact hR_Iic a
    · intro t ht ht0
      have htot : ∫ ω, R ω ∂P = 0 := by have h := (hR_cos_sin 0).1; simpa using h
      have hadd := integral_add_compl (hV ht) hR_int
      rw [ht0, zero_add, htot] at hadd; simpa [Set.preimage_compl] using hadd
    · intro f hdisj hmeas hf0
      rw [Set.preimage_iUnion,
        integral_iUnion (fun i => hV (hmeas i)) (fun i j hij => (hdisj hij).preimage V) hR_int.integrableOn]
      simp [hf0]
  let g : Ω → ℝ := fun ω => m₁ + (c / v₂) * (V ω - m₂)
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap V inferInstance] g := by
    have hV_self : Measurable[MeasurableSpace.comap V inferInstance] V := fun s hs => ⟨s, hs, rfl⟩
    exact (((hV_self.sub_const m₂).const_mul (c / v₂)).const_add m₁).stronglyMeasurable
  have hg_int : Integrable g P :=
    (integrable_const m₁).add ((hV_int.sub (integrable_const m₂)).const_mul _)
  refine ⟨hg_meas, hg_int, fun s hs => ?_⟩
  rcases hs with ⟨t, ht, rfl⟩
  have hsub : ∫ ω in V ⁻¹' t, (U ω - g ω) ∂P = 0 := by
    rw [show (fun ω => U ω - g ω) = R from funext fun ω => by simp only [g, R]; rw [sub_add_eq_sub_sub]]
    exact hR_all t ht
  rw [integral_sub hU_int.integrableOn hg_int.integrableOn] at hsub
  exact (sub_eq_zero.mp hsub).symm

lemma passageProb_congr_condExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {f : Ω → (Fin k → ℝ) → ℝ} {E : Ω → ℝ} (hE : Measurable E)
    {m₁ m₂ : Ω → (Fin k → ℝ) → ℝ} (v₀ q : ℝ)
    (hm₁ : IsCondExpVersion P k f E m₁) (hm₂ : IsCondExpVersion P k f E m₂) :
    passageProb P k v₀ q m₁ = passageProb P k v₀ q m₂ := by
  let D : Set (Ω × (Fin k → ℝ)) := {p | m₁ p.1 p.2 ≠ m₂ p.1 p.2}
  have hD_meas : MeasurableSet D :=
    (measurableSet_eq_fun hm₁.1 hm₂.1).compl
  have hm_le : MeasurableSpace.comap E inferInstance ≤ ‹MeasurableSpace Ω› := hE.comap_le
  have : SigmaFinite (P.trim hm_le) := inferInstance
  have hD_null : (P.prod (volume.restrict (Cube k))) D = 0 := by
    rw [Measure.prod_apply_symm hD_meas]
    have hzero : ∀ x ∈ Cube k, P ((fun ω => (ω, x)) ⁻¹' D) = 0 := by
      intro x hx
      have h1 := hm₁.2 x hx
      have h2 := hm₂.2 x hx
      have hae : (fun ω => m₁ ω x) =ᵐ[P] (fun ω => m₂ ω x) := by
        let d : Ω → ℝ := fun ω => m₁ ω x - m₂ ω x
        have hd_m : Measurable[MeasurableSpace.comap E inferInstance] d := (h1.1.sub h2.1).measurable
        have hd_i : Integrable d P := h1.2.1.sub h2.2.1
        have hd_zero : ∀ s, MeasurableSet[MeasurableSpace.comap E inferInstance] s → ∫ ω in s, d ω ∂P = 0 := fun s hs => by
          rw [integral_sub h1.2.1.integrableOn h2.2.1.integrableOn, h1.2.2 s hs, h2.2.2 s hs, sub_self]
        have hle : ∀ᵐ ω ∂P, d ω ≤ 0 := by
          let s : Set Ω := {ω | 0 < d ω}
          have hs_c : MeasurableSet[MeasurableSpace.comap E inferInstance] s := measurableSet_lt measurable_const hd_m
          have hs : MeasurableSet s := hm_le s hs_c
          have hnn : 0 ≤ᵐ[P.restrict s] d := by
            filter_upwards [ae_restrict_mem hs] with ω hω; exact le_of_lt hω
          have h0 : ∀ᵐ ω ∂(P.restrict s), d ω = 0 :=
            (integral_eq_zero_iff_of_nonneg_ae hnn hd_i.integrableOn).mp (hd_zero s hs_c)
          rw [ae_restrict_iff' hs] at h0
          filter_upwards [h0] with ω hω
          exact le_of_not_gt fun hlt => hlt.ne' (hω hlt)
        have hge : ∀ᵐ ω ∂P, 0 ≤ d ω := by
          let s : Set Ω := {ω | d ω < 0}
          have hs_c : MeasurableSet[MeasurableSpace.comap E inferInstance] s := measurableSet_lt hd_m measurable_const
          have hs : MeasurableSet s := hm_le s hs_c
          have hnn : 0 ≤ᵐ[P.restrict s] (fun ω => -d ω) := by
            filter_upwards [ae_restrict_mem hs] with ω hω; exact neg_nonneg.mpr (le_of_lt hω)
          have h0 : ∀ᵐ ω ∂(P.restrict s), -d ω = 0 :=
            (integral_eq_zero_iff_of_nonneg_ae hnn hd_i.neg.integrableOn).mp (by rw [integral_neg, hd_zero s hs_c, neg_zero])
          rw [ae_restrict_iff' hs] at h0
          filter_upwards [h0] with ω hω
          exact le_of_not_gt fun hlt => (neg_pos.mpr hlt).ne' (hω hlt)
        filter_upwards [hle, hge] with ω h1' h2'
        exact sub_eq_zero.mp (le_antisymm h1' h2')
      exact ae_iff.mp hae
    have hae_x : ∀ᵐ x ∂(volume.restrict (Cube k)), P ((fun ω => (ω, x)) ⁻¹' D) = 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_cube k)] with x hx
      exact hzero x hx
    rw [lintegral_congr_ae hae_x, lintegral_zero]
  rw [Measure.prod_apply hD_meas] at hD_null
  have hae_ω : ∀ᵐ ω ∂P, (volume.restrict (Cube k)) ((fun x => (ω, x)) ⁻¹' D) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hD_meas)).mp hD_null
  have hset_ae : {ω : Ω | ENNReal.ofReal q ≤ volume {x ∈ Cube k | v₀ ≤ m₁ ω x}} =ᵐ[P]
      {ω : Ω | ENNReal.ofReal q ≤ volume {x ∈ Cube k | v₀ ≤ m₂ ω x}} := by
    filter_upwards [hae_ω] with ω hω
    have hvol_eq : volume {x ∈ Cube k | v₀ ≤ m₁ ω x} = volume {x ∈ Cube k | v₀ ≤ m₂ ω x} := by
      have hae_m : ∀ᵐ x ∂(volume.restrict (Cube k)), m₁ ω x = m₂ ω x := ae_iff.mpr hω
      have hm1_ω : Measurable (fun x => m₁ ω x) := hm₁.1.comp (measurable_const.prodMk measurable_id)
      have hm2_ω : Measurable (fun x => m₂ ω x) := hm₂.1.comp (measurable_const.prodMk measurable_id)
      have h1 : volume {x ∈ Cube k | v₀ ≤ m₁ ω x} = (volume.restrict (Cube k)) {x | v₀ ≤ m₁ ω x} := by
        rw [Measure.restrict_apply (measurableSet_le measurable_const hm1_ω)]
        congr 1; ext x; simp [and_comm]
      have h2 : volume {x ∈ Cube k | v₀ ≤ m₂ ω x} = (volume.restrict (Cube k)) {x | v₀ ≤ m₂ ω x} := by
        rw [Measure.restrict_apply (measurableSet_le measurable_const hm2_ω)]
        congr 1; ext x; simp [and_comm]
      rw [h1, h2]
      refine measure_congr ?_
      filter_upwards [hae_m] with x hx
      simp [hx]
    simp [hvol_eq]
  unfold passageProb
  rw [measure_congr hset_ae]

/-! ### Proposition 1.2: Exact Passage Probabilities for Statistic and Single Anecdote -/

lemma passageProb_stat_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {μ v₀ q : ℝ} {τ : ℝ → ℝ}
    (hτ : AdmissiblePrimitives μ v₀ τ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {f : Ω → (Fin k → ℝ) → ℝ} (hf : IsGaussianProcessOnCube P k μ τ f)
    {m : Ω → (Fin k → ℝ) → ℝ} (hm : IsCondExpVersion P k f (statIntegral k f) m) :
    passageProb P k v₀ q m =
      1 - stdNormalCDF ((v₀ - μ) * Real.sqrt (varStat k τ) / statQuantile k τ q) := by
  have hσ2 : 0 < varStat k τ := varStat_pos hτ k
  have hΔ : 0 < v₀ - μ := sub_pos.mpr hτ.statusQuo_gt_mean
  let mcan : Ω → (Fin k → ℝ) → ℝ := fun ω x =>
    μ + (covStat k τ x / varStat k τ) * (statIntegral k f ω - μ)
  have hfbar_meas : Measurable (statIntegral k f) :=
    (gaussianProcess_joint_stat hτ hf (cubeCenter_mem k) 0 1).1
  have hmcan_meas : Measurable (Function.uncurry mcan) :=
    measurable_const.add (((((covStat_continuous hτ k).measurable.comp measurable_snd).div_const _).mul
      ((hfbar_meas.comp measurable_fst).sub_const μ)))
  have hmcan_ver : IsCondExpVersion P k f (statIntegral k f) mcan := by
    refine ⟨hmcan_meas, fun x hx => ?_⟩
    have hfx_meas : Measurable (fun ω => f ω x) :=
      hf.jointly_measurable.comp (measurable_id.prodMk measurable_const)
    have hlaw : ∀ a b : ℝ, P.map (fun ω => a * f ω x + b * statIntegral k f ω) =
        gaussianMeasure (a * μ + b * μ) (a ^ 2 * 1 + 2 * a * b * covStat k τ x + b ^ 2 * varStat k τ) := by
      intro a b
      have h := (gaussianProcess_joint_stat hτ hf hx a b).2.2
      rw [show μ * (a + b) = a * μ + b * μ by rw [mul_add, mul_comm μ a, mul_comm μ b],
        show a ^ 2 + 2 * a * b * covStat k τ x + b ^ 2 * varStat k τ =
          a ^ 2 * 1 + 2 * a * b * covStat k τ x + b ^ 2 * varStat k τ by rw [mul_one]] at h
      exact h
    have hvr_nn : 0 ≤ 1 - (covStat k τ x) ^ 2 / varStat k τ := by
      have hnn := (gaussianProcess_joint_stat hτ hf hx 1 (-(covStat k τ x / varStat k τ))).2.1
      have hsimp : (1 : ℝ) ^ 2 + 2 * 1 * (-(covStat k τ x / varStat k τ)) * covStat k τ x +
          (-(covStat k τ x / varStat k τ)) ^ 2 * varStat k τ = 1 - (covStat k τ x) ^ 2 / varStat k τ := by
        rw [one_pow, mul_one, neg_sq, div_pow, sq (varStat k τ), div_mul_eq_mul_div,
          mul_div_mul_right _ _ hσ2.ne', mul_neg, neg_mul, ← sub_eq_add_neg,
          show 2 * (covStat k τ x / varStat k τ) * covStat k τ x =
            2 * ((covStat k τ x) ^ 2 / varStat k τ) by rw [mul_assoc, div_mul_eq_mul_div, ← sq],
          two_mul, sub_add_eq_sub_sub, sub_add_cancel]
      exact hsimp ▸ hnn
    exact bivariate_gaussian_condExp hfx_meas hfbar_meas hσ2 hlaw hvr_nn
  rw [passageProb_congr_condExp hfbar_meas v₀ q hm hmcan_ver]
  unfold passageProb
  have hqspec := statQuantile_spec hτ k hq0 hq1
  have hcq_pos : 0 < statQuantile k τ q := hqspec.1
  let thresh : ℝ := μ + (v₀ - μ) * varStat k τ / statQuantile k τ q
  have hevent : {ω : Ω | ENNReal.ofReal q ≤ volume {x ∈ Cube k | v₀ ≤ mcan ω x}} =
      statIntegral k f ⁻¹' Set.Ici thresh := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, mcan, thresh]
    by_cases hpos : 0 < statIntegral k f ω - μ
    · have hset_eq : {x ∈ Cube k | v₀ ≤ μ + covStat k τ x / varStat k τ * (statIntegral k f ω - μ)} =
          {x ∈ Cube k | (v₀ - μ) * varStat k τ / (statIntegral k f ω - μ) ≤ covStat k τ x} := by
        ext x; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
        rw [div_le_iff₀ hpos, div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hσ2]
      rw [hset_eq, hqspec.2, div_le_iff₀ hpos, ← le_sub_iff_add_le', div_le_iff₀ hcq_pos,
        mul_comm (statIntegral k f ω - μ)]
    · push Not at hpos
      have hempty : {x ∈ Cube k | v₀ ≤ μ + covStat k τ x / varStat k τ * (statIntegral k f ω - μ)} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro _
        have hmul : covStat k τ x / varStat k τ * (statIntegral k f ω - μ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg (covStat_pos hτ k x).le hσ2.le) hpos
        exact lt_of_le_of_lt ((add_le_add le_rfl hmul).trans_eq (add_zero μ)) hτ.statusQuo_gt_mean
      rw [hempty, measure_empty]
      have hfalse1 : ¬(ENNReal.ofReal q ≤ 0) := by
        rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]; exact not_le.mpr hq0
      have hfalse2 : ¬(μ + (v₀ - μ) * varStat k τ / statQuantile k τ q ≤ statIntegral k f ω) :=
        not_le.mpr (lt_of_le_of_lt (sub_nonpos.mp hpos) (lt_add_of_pos_right μ (by positivity)))
      simp [hfalse1, hfalse2]
  rw [hevent, ← Measure.map_apply hfbar_meas measurableSet_Ici]
  have hfbar_law : P.map (statIntegral k f) = gaussianMeasure μ (varStat k τ) := by
    have h := (gaussianProcess_joint_stat hτ hf (cubeCenter_mem k) 0 1).2.2
    simpa using h
  rw [hfbar_law, gaussianMeasure_Ici_pos hσ2 thresh]
  have harg : (thresh - μ) / Real.sqrt (varStat k τ) =
      (v₀ - μ) * Real.sqrt (varStat k τ) / statQuantile k τ q := by
    simp only [thresh, add_sub_cancel_left]
    have hsr_ne : Real.sqrt (varStat k τ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hσ2)
    calc (v₀ - μ) * varStat k τ / statQuantile k τ q / Real.sqrt (varStat k τ)
        = (v₀ - μ) * (Real.sqrt (varStat k τ) * Real.sqrt (varStat k τ)) / statQuantile k τ q / Real.sqrt (varStat k τ) := by
          rw [Real.mul_self_sqrt hσ2.le]
      _ = (v₀ - μ) * Real.sqrt (varStat k τ) / statQuantile k τ q := by
          rw [div_right_comm, ← mul_assoc (v₀ - μ), mul_div_cancel_right₀ _ hsr_ne]
  rw [harg, ENNReal.toReal_ofReal (sub_nonneg.mpr (stdNormalCDF_le_one _))]

lemma passageProb_anec_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k) {μ v₀ q : ℝ} {τ : ℝ → ℝ}
    (hτ : AdmissiblePrimitives μ v₀ τ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {f : Ω → (Fin k → ℝ) → ℝ} (hf : IsGaussianProcessOnCube P k μ τ f)
    {x₀ : Fin k → ℝ} (hx₀ : x₀ ∈ Cube k)
    {m : Ω → (Fin k → ℝ) → ℝ} (hm : IsCondExpVersion P k f (fun ω => f ω x₀) m) :
    passageProb P k v₀ q m =
      1 - stdNormalCDF ((v₀ - μ) / τ (anecRadius k x₀ q)) := by
  have hΔ : 0 < v₀ - μ := sub_pos.mpr hτ.statusQuo_gt_mean
  have hfx0_meas : Measurable (fun ω => f ω x₀) :=
    hf.jointly_measurable.comp (measurable_id.prodMk measurable_const)
  let mcan : Ω → (Fin k → ℝ) → ℝ := fun ω x =>
    μ + τ (euclidDist x x₀) * (f ω x₀ - μ)
  have hmcan_meas : Measurable (Function.uncurry mcan) := by
    have hτ_cont : Continuous (fun x : Fin k → ℝ => τ (euclidDist x x₀)) :=
      hτ.continuousOn.comp_continuous (by fun_prop) (fun x => euclidDist_nonneg x x₀)
    exact measurable_const.add ((hτ_cont.measurable.comp measurable_snd).mul
      ((hfx0_meas.comp measurable_fst).sub_const μ))
  have hmcan_ver : IsCondExpVersion P k f (fun ω => f ω x₀) mcan := by
    refine ⟨hmcan_meas, fun x hx => ?_⟩
    have hfx_meas : Measurable (fun ω => f ω x) :=
      hf.jointly_measurable.comp (measurable_id.prodMk measurable_const)
    have hlaw : ∀ a b : ℝ, P.map (fun ω => a * f ω x + b * f ω x₀) =
        gaussianMeasure (a * μ + b * μ)
          (a ^ 2 * 1 + 2 * a * b * τ (euclidDist x x₀) + b ^ 2 * 1) := by
      intro a b
      have h := hf.finite_dim_gaussian 2 ![x, x₀] (fun j => by fin_cases j <;> assumption) ![a, b]
      have hlin : (fun ω => ∑ j : Fin 2, (![a, b] : Fin 2 → ℝ) j * f ω (![x, x₀] j)) =
          fun ω => a * f ω x + b * f ω x₀ := by ext ω; simp [Fin.sum_univ_two]
      have hmean : μ * ∑ j : Fin 2, (![a, b] : Fin 2 → ℝ) j = a * μ + b * μ := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_add, mul_comm μ a, mul_comm μ b]
      have hvar : ∑ i : Fin 2, ∑ j : Fin 2,
          (![a, b] : Fin 2 → ℝ) i * (![a, b] : Fin 2 → ℝ) j * τ (euclidDist (![x, x₀] i) (![x, x₀] j)) =
          a ^ 2 * 1 + 2 * a * b * τ (euclidDist x x₀) + b ^ 2 * 1 := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, euclidDist_self, hτ.at_zero, mul_one]
        rw [euclidDist_symm x₀ x, sq, sq,
          show 2 * a * b * τ (euclidDist x x₀) = a * b * τ (euclidDist x x₀) + b * a * τ (euclidDist x x₀) by
            rw [two_mul, add_mul, add_mul, mul_comm b a]]
        simp only [add_assoc, add_left_comm, add_comm]
      rwa [hlin, hmean, hvar] at h
    have hvr_nn : 0 ≤ 1 - (τ (euclidDist x x₀)) ^ 2 / 1 := by
      rw [div_one]
      have h1 := hτ.le_one (euclidDist_nonneg x x₀)
      have h0 := (hτ.pos _ (euclidDist_nonneg x x₀)).le
      exact sub_nonneg.mpr (by simpa [sq] using mul_le_mul h1 h1 h0 zero_le_one)
    have hce := bivariate_gaussian_condExp hfx_meas hfx0_meas one_pos hlaw hvr_nn
    simpa [mcan] using hce
  rw [passageProb_congr_condExp hfx0_meas v₀ q hm hmcan_ver]
  unfold passageProb
  have hrspec := anecRadius_spec hk hx₀ hq0 hq1
  have hr_pos : 0 < anecRadius k x₀ q := hrspec.1
  have hτr_pos : 0 < τ (anecRadius k x₀ q) := hτ.pos _ hr_pos.le
  let thresh : ℝ := μ + (v₀ - μ) / τ (anecRadius k x₀ q)
  have hevent : {ω : Ω | ENNReal.ofReal q ≤ volume {x ∈ Cube k | v₀ ≤ mcan ω x}} =
      (fun ω => f ω x₀) ⁻¹' Set.Ici thresh := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, mcan, thresh]
    constructor
    · intro hvol
      by_contra hlt
      push Not at hlt
      by_cases hpos : 0 < f ω x₀ - μ
      · have hτ_lt : τ (anecRadius k x₀ q) < (v₀ - μ) / (f ω x₀ - μ) := by
          rw [lt_div_iff₀ hpos]
          have h1 : f ω x₀ - μ < (v₀ - μ) / τ (anecRadius k x₀ q) := sub_lt_iff_lt_add'.mpr hlt
          rwa [lt_div_iff₀ hτr_pos, mul_comm] at h1
        by_cases hgt1 : 1 < (v₀ - μ) / (f ω x₀ - μ)
        · have hempty : {x ∈ Cube k | v₀ ≤ μ + τ (euclidDist x x₀) * (f ω x₀ - μ)} = ∅ := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
            intro _
            have hle1 : τ (euclidDist x x₀) ≤ 1 := hτ.le_one (euclidDist_nonneg _ _)
            have hlt' : f ω x₀ - μ < v₀ - μ := (one_lt_div hpos).mp hgt1
            have hmul : τ (euclidDist x x₀) * (f ω x₀ - μ) ≤ f ω x₀ - μ := mul_le_of_le_one_left hpos.le hle1
            exact lt_of_le_of_lt (add_le_add le_rfl hmul) ((add_lt_add_of_le_of_lt le_rfl hlt').trans_eq (add_sub_cancel μ v₀))
          rw [hempty, measure_empty] at hvol
          have : ¬(ENNReal.ofReal q ≤ 0) := by rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]; exact not_le.mpr hq0
          exact this hvol
        · push Not at hgt1
          have hIVT := intermediate_value_Icc' hr_pos.le (hτ.continuousOn.mono (fun u hu => Set.mem_Ici.mpr hu.1))
          have hmem : (v₀ - μ) / (f ω x₀ - μ) ∈ Set.Icc (τ (anecRadius k x₀ q)) (τ 0) := by
            rw [hτ.at_zero]; exact ⟨hτ_lt.le, hgt1⟩
          obtain ⟨r', hr'_mem, hr'_eq⟩ := hIVT hmem
          have hr'_lt : r' < anecRadius k x₀ q := by
            rcases lt_or_eq_of_le hr'_mem.2 with h | h
            · exact h
            · rw [h] at hr'_eq; exact absurd hr'_eq (ne_of_lt hτ_lt)
          have hsub : {x ∈ Cube k | v₀ ≤ μ + τ (euclidDist x x₀) * (f ω x₀ - μ)} ⊆
              {x ∈ Cube k | euclidDist x x₀ ≤ r'} := by
            intro x hx
            refine ⟨hx.1, ?_⟩
            by_contra hgt_r'
            push Not at hgt_r'
            have hτ_strict : τ (euclidDist x x₀) < τ r' :=
              hτ.strictAntiOn (Set.mem_Ici.mpr hr'_mem.1) (Set.mem_Ici.mpr (euclidDist_nonneg _ _)) hgt_r'
            rw [hr'_eq] at hτ_strict
            have hlt_v : τ (euclidDist x x₀) * (f ω x₀ - μ) < v₀ - μ := by
              rwa [lt_div_iff₀ hpos] at hτ_strict
            exact not_lt.mpr (sub_le_iff_le_add'.mpr hx.2) hlt_v
          have hvol_le := le_trans hvol (measure_mono hsub)
          have hr_le := (hrspec.2.2 r' hr'_mem.1).mp hvol_le
          exact not_lt.mpr hr_le hr'_lt
      · push Not at hpos
        have hempty : {x ∈ Cube k | v₀ ≤ μ + τ (euclidDist x x₀) * (f ω x₀ - μ)} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
          intro _
          have hmul : τ (euclidDist x x₀) * (f ω x₀ - μ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (hτ.pos _ (euclidDist_nonneg _ _)).le hpos
          exact lt_of_le_of_lt ((add_le_add le_rfl hmul).trans_eq (add_zero μ)) hτ.statusQuo_gt_mean
        rw [hempty, measure_empty] at hvol
        have : ¬(ENNReal.ofReal q ≤ 0) := by rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]; exact not_le.mpr hq0
        exact this hvol
    · intro hge
      have hpos : 0 < f ω x₀ - μ :=
        lt_of_lt_of_le (div_pos hΔ hτr_pos) (le_sub_iff_add_le'.mpr hge)
      have hsub : {x ∈ Cube k | euclidDist x x₀ ≤ anecRadius k x₀ q} ⊆
          {x ∈ Cube k | v₀ ≤ μ + τ (euclidDist x x₀) * (f ω x₀ - μ)} := by
        intro x hx
        refine ⟨hx.1, ?_⟩
        have hτ_ge : τ (anecRadius k x₀ q) ≤ τ (euclidDist x x₀) :=
          hτ.strictAntiOn.antitoneOn (Set.mem_Ici.mpr (euclidDist_nonneg _ _))
            (Set.mem_Ici.mpr hr_pos.le) hx.2
        have h1 : v₀ - μ ≤ τ (anecRadius k x₀ q) * (f ω x₀ - μ) := by
          have : (v₀ - μ) / τ (anecRadius k x₀ q) ≤ f ω x₀ - μ := le_sub_iff_add_le'.mpr hge
          rwa [div_le_iff₀ hτr_pos, mul_comm] at this
        have h2 := le_trans h1 (mul_le_mul_of_nonneg_right hτ_ge hpos.le)
        exact (add_sub_cancel μ v₀) ▸ add_le_add le_rfl h2
      exact le_trans (le_of_eq hrspec.2.1.symm) (measure_mono hsub)
  rw [hevent, ← Measure.map_apply hfx0_meas measurableSet_Ici]
  have hfx0_law : P.map (fun ω => f ω x₀) = gaussianMeasure μ 1 := by
    have h := hf.finite_dim_gaussian 1 ![x₀] (fun j => by fin_cases j; exact hx₀) ![1]
    simpa [euclidDist_self, hτ.at_zero] using h
  rw [hfx0_law, gaussianMeasure_Ici_pos one_pos thresh]
  have harg : (thresh - μ) / Real.sqrt 1 = (v₀ - μ) / τ (anecRadius k x₀ q) := by
    simp [thresh]
  rw [harg, ENNReal.toReal_ofReal (sub_nonneg.mpr (stdNormalCDF_le_one _))]

/-! ## Section 4: Center Optimality for Single Anecdotes (Lemma 2.1) -/

lemma volume_Icc_inter_sq_le_half (u ρ : ℝ) :
    (volume : Measure ℝ) {t ∈ Set.Icc (0 : ℝ) 1 | (t - u) ^ 2 ≤ ρ} ≤
      volume {t ∈ Set.Icc (0 : ℝ) 1 | (t - 1 / 2) ^ 2 ≤ ρ} := by
  by_cases hρ : ρ < 0
  · have hempty : {t ∈ Set.Icc (0 : ℝ) 1 | (t - u) ^ 2 ≤ ρ} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _; exact lt_of_lt_of_le hρ (sq_nonneg _)
    rw [hempty, measure_empty]; exact zero_le
  · push Not at hρ
    let s : ℝ := Real.sqrt ρ
    have hs : 0 ≤ s := Real.sqrt_nonneg ρ
    have hset_eq : ∀ a : ℝ, {t ∈ Set.Icc (0 : ℝ) 1 | (t - a) ^ 2 ≤ ρ} =
        Set.Icc (max 0 (a - s)) (min 1 (a + s)) := by
      intro a; ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff, le_min_iff]
      have hsq : (t - a) ^ 2 ≤ ρ ↔ a - s ≤ t ∧ t ≤ a + s := by
        rw [← Real.sq_sqrt hρ, sq_le_sq, abs_of_nonneg hs, abs_le]
        exact ⟨fun ⟨h1, h2⟩ => ⟨by rwa [← neg_add_eq_sub, ← le_sub_iff_add_le], sub_le_iff_le_add'.mp h2⟩,
          fun ⟨h1, h2⟩ => ⟨by rwa [le_sub_iff_add_le, neg_add_eq_sub], sub_le_iff_le_add'.mpr h2⟩⟩
      rw [hsq]; tauto
    rw [hset_eq u, hset_eq (1 / 2), Real.volume_Icc, Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    by_cases hs_half : 1 / 2 ≤ s
    · have hmax : max (0 : ℝ) (1 / 2 - s) = 0 := max_eq_left (sub_nonpos.mpr hs_half)
      have hmin : min (1 : ℝ) (1 / 2 + s) = 1 :=
        min_eq_left (le_trans (by norm_num : (1 : ℝ) ≤ 1 / 2 + 1 / 2) (add_le_add le_rfl hs_half))
      rw [hmax, hmin]
      have h1 : min (1 : ℝ) (u + s) ≤ 1 := min_le_left _ _
      have h2 : (0 : ℝ) ≤ max 0 (u - s) := le_max_left _ _
      exact sub_le_sub h1 h2
    · push Not at hs_half
      have hmax : max (0 : ℝ) (1 / 2 - s) = 1 / 2 - s := max_eq_right (by positivity)
      have hmin : min (1 : ℝ) (1 / 2 + s) = 1 / 2 + s :=
        min_eq_right (le_trans (add_le_add le_rfl hs_half.le) (by norm_num))
      rw [hmax, hmin]
      have h1 : min (1 : ℝ) (u + s) ≤ u + s := min_le_right _ _
      have h2 : u - s ≤ max (0 : ℝ) (u - s) := le_max_right _ _
      exact (sub_le_sub h1 h2).trans_eq (by
        rw [sub_sub_eq_add_sub, add_assoc u s s, add_sub_cancel_left,
          sub_sub_eq_add_sub, add_assoc (1 / 2 : ℝ) s s, add_sub_cancel_left])

lemma volume_ball_inter_cube_le_update_half {k : ℕ} (x₀ : Fin k → ℝ) (i : Fin k) (r : ℝ) :
    (volume : Measure (Fin k → ℝ)) {x ∈ Cube k | euclidNormSq (x - x₀) ≤ r} ≤
      volume {x ∈ Cube k | euclidNormSq (x - Function.update x₀ i (1 / 2)) ≤ r} := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k' =>
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k' + 1) => ℝ) i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) => ℝ) i
    let E : (Fin (k' + 1) → ℝ) → Set (Fin (k' + 1) → ℝ) := fun c =>
      {x ∈ Cube (k' + 1) | euclidNormSq (x - c) ≤ r}
    have hmeasE : ∀ c, MeasurableSet (E c) := fun c =>
      (measurableSet_cube (k' + 1)).inter
        (measurableSet_le ((continuous_euclidNormSq_sub (k' + 1)).comp (continuous_id.prodMk continuous_const)).measurable
          measurable_const)
    have hvol_eq : ∀ c, volume (E c) =
        ∫⁻ y : Fin k' → ℝ, (volume : Measure ℝ) ((fun t => (t, y)) ⁻¹' (e '' E c)) := by
      intro c
      have h1 : volume (E c) = volume (e ⁻¹' (e '' E c)) := by
        congr 1; exact (e.toEquiv.preimage_image (E c)).symm
      rw [h1, hmp.measure_preimage (e.measurableSet_image.mpr (hmeasE c)).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_apply_symm (e.measurableSet_image.mpr (hmeasE c))]
    rw [hvol_eq x₀, hvol_eq (Function.update x₀ i (1 / 2))]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Cube k'
    · let rem : ℝ := r - ∑ j : Fin k', (y j - x₀ (i.succAbove j)) ^ 2
      have hslice : ∀ (u : ℝ) (c : Fin (k' + 1) → ℝ),
          c i = u → (∀ j : Fin k', c (i.succAbove j) = x₀ (i.succAbove j)) →
          ((fun t => (t, y)) ⁻¹' (e '' E c)) = {t ∈ Set.Icc (0 : ℝ) 1 | (t - u) ^ 2 ≤ rem} := by
        intro u c hci hcrest
        ext t
        simp only [Set.mem_preimage, Set.mem_image, E, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, ⟨hxC, hxR⟩, hxe⟩
          have hxi : x i = t := by
            have := congrArg Prod.fst hxe; simpa [e, MeasurableEquiv.piFinSuccAbove_apply] using this
          have hxy : ∀ j : Fin k', x (i.succAbove j) = y j := by
            intro j; have := congrArg (fun p => p.2 j) hxe
            simpa [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth] using this
          refine ⟨by rw [← hxi]; exact hxC i (Set.mem_univ i), ?_⟩
          unfold euclidNormSq at hxR
          rw [Fin.sum_univ_succAbove _ i] at hxR
          simp only [Pi.sub_apply] at hxR
          rw [hxi, hci] at hxR
          have hsum : ∑ j : Fin k', (x (i.succAbove j) - c (i.succAbove j)) ^ 2 =
              ∑ j : Fin k', (y j - x₀ (i.succAbove j)) ^ 2 :=
            Finset.sum_congr rfl fun j _ => by rw [hxy j, hcrest j]
          rw [hsum] at hxR
          exact le_sub_iff_add_le.mpr hxR
        · rintro ⟨ht, htsq⟩
          refine ⟨e.symm (t, y), ⟨?_, ?_⟩, e.apply_symm_apply (t, y)⟩
          · intro idx _
            by_cases hidx : idx = i
            · subst hidx
              have : e.symm (t, y) idx = t := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
              rw [this]; exact ht
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hidx
              have : e.symm (t, y) (i.succAbove j) = y j := by
                simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
              rw [this]; exact hy j (Set.mem_univ j)
          · unfold euclidNormSq
            rw [Fin.sum_univ_succAbove _ i]
            simp only [Pi.sub_apply]
            have h1 : e.symm (t, y) i = t := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            have h2 : ∀ j : Fin k', e.symm (t, y) (i.succAbove j) = y j := fun j => by
              simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
            rw [h1, hci]
            have hsum : ∑ j : Fin k', (e.symm (t, y) (i.succAbove j) - c (i.succAbove j)) ^ 2 =
                ∑ j : Fin k', (y j - x₀ (i.succAbove j)) ^ 2 :=
              Finset.sum_congr rfl fun j _ => by rw [h2 j, hcrest j]
            rw [hsum]; exact le_sub_iff_add_le.mp htsq
      rw [hslice (x₀ i) x₀ rfl (fun _ => rfl),
        hslice (1 / 2) (Function.update x₀ i (1 / 2)) (Function.update_self i _ x₀)
          (fun j => Function.update_of_ne (Fin.succAbove_ne i j) _ x₀)]
      exact volume_Icc_inter_sq_le_half (x₀ i) rem
    · have hempty : (fun t => (t, y)) ⁻¹' (e '' E x₀) = ∅ := by
        ext t; simp only [Set.mem_preimage, Set.mem_image, E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨x, ⟨hxC, _⟩, hxe⟩
        apply hy
        intro j _
        have hxy : x (i.succAbove j) = y j := by
          have := congrArg (fun p => p.2 j) hxe
          simpa [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth] using this
        rw [← hxy]; exact hxC (i.succAbove j) (Set.mem_univ _)
      rw [hempty, measure_empty]; exact zero_le

lemma volume_ball_inter_cube_le_center {k : ℕ} (x₀ : Fin k → ℝ) (r : ℝ) :
    (volume : Measure (Fin k → ℝ)) {x ∈ Cube k | euclidDist x x₀ ≤ r} ≤
      volume {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ r} := by
  by_cases hr : r < 0
  · have hempty : {x ∈ Cube k | euclidDist x x₀ ≤ r} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _; exact lt_of_lt_of_le hr (euclidDist_nonneg _ _)
    rw [hempty, measure_empty]; exact zero_le
  · push Not at hr
    have hsq_set : ∀ c : Fin k → ℝ,
        {x ∈ Cube k | euclidDist x c ≤ r} = {x ∈ Cube k | euclidNormSq (x - c) ≤ r ^ 2} := by
      intro c; ext x; simp only [Set.mem_ofPred_eq, euclidDist, Real.sqrt_le_left hr]
    rw [hsq_set x₀, hsq_set (cubeCenter k)]
    let prefixC : ℕ → Fin k → ℝ := fun m i => if (i : ℕ) < m then (1 / 2 : ℝ) else x₀ i
    have hstep : ∀ m : ℕ, m ≤ k →
        volume {x ∈ Cube k | euclidNormSq (x - x₀) ≤ r ^ 2} ≤
          volume {x ∈ Cube k | euclidNormSq (x - prefixC m) ≤ r ^ 2} := by
      intro m
      induction m with
      | zero =>
        intro _; have : prefixC 0 = x₀ := by ext i; simp [prefixC]
        rw [this]
      | succ m ih =>
        intro hm
        have hmk : m < k := Nat.lt_of_succ_le hm
        have hupd : prefixC (m + 1) = Function.update (prefixC m) ⟨m, hmk⟩ (1 / 2) := by
          ext i
          by_cases hi : i = ⟨m, hmk⟩
          · subst hi; simp [prefixC]
          · have hne : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
            rw [Function.update_of_ne hi]
            simp only [prefixC]
            by_cases hlt : (i : ℕ) < m
            · have hlt' : (i : ℕ) < m + 1 := Nat.lt_succ_of_lt hlt
              simp [hlt, hlt']
            · have hlt' : ¬((i : ℕ) < m + 1) :=
                not_lt.mpr (Nat.succ_le_of_lt (lt_of_le_of_ne (not_lt.mp hlt) hne.symm))
              simp [hlt, hlt']
        rw [hupd]
        exact le_trans (ih (Nat.le_of_succ_le hm))
          (volume_ball_inter_cube_le_update_half (prefixC m) ⟨m, hmk⟩ (r ^ 2))
    have hfinal : prefixC k = cubeCenter k := by
      ext i; simp [prefixC, cubeCenter, i.isLt]
    rw [← hfinal]
    exact hstep k le_rfl

lemma anecRadius_center_le {k : ℕ} (hk : 0 < k) {x₀ : Fin k → ℝ} (hx₀ : x₀ ∈ Cube k)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    anecRadius k (cubeCenter k) q ≤ anecRadius k x₀ q := by
  have h1 := anecRadius_spec hk (cubeCenter_mem k) hq0 hq1
  have h2 := anecRadius_spec hk hx₀ hq0 hq1
  rw [← h1.2.2 (anecRadius k x₀ q) h2.1.le]
  rw [← h2.2.1]
  exact volume_ball_inter_cube_le_center x₀ (anecRadius k x₀ q)

lemma anec_prob_le_center {k : ℕ} (hk : 0 < k) {μ v₀ q : ℝ} {τ : ℝ → ℝ}
    (hτ : AdmissiblePrimitives μ v₀ τ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {x₀ : Fin k → ℝ} (hx₀ : x₀ ∈ Cube k) :
    1 - stdNormalCDF ((v₀ - μ) / τ (anecRadius k x₀ q)) ≤
      1 - stdNormalCDF ((v₀ - μ) / τ (anecRadius k (cubeCenter k) q)) := by
  have hr_le := anecRadius_center_le hk hx₀ hq0 hq1
  have hr1_pos := (anecRadius_spec hk (cubeCenter_mem k) hq0 hq1).1
  have hr2_pos := (anecRadius_spec hk hx₀ hq0 hq1).1
  have hτ_le : τ (anecRadius k x₀ q) ≤ τ (anecRadius k (cubeCenter k) q) :=
    hτ.strictAntiOn.antitoneOn (Set.mem_Ici.mpr hr1_pos.le) (Set.mem_Ici.mpr hr2_pos.le) hr_le
  have hmono := one_sub_stdNormalCDF_div_strictMono (sub_pos.mpr hτ.statusQuo_gt_mean)
  exact hmono.monotoneOn (Set.mem_Ioi.mpr (hτ.pos _ hr2_pos.le))
    (Set.mem_Ioi.mpr (hτ.pos _ hr1_pos.le)) hτ_le

/-! ## Section 5: Schoenberg Representation via Isometric Cube Embedding (Lemma 3.1) -/

lemma psd_on_Rn {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    (d m : ℕ) (y : Fin m → (Fin d → ℝ)) (a : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, a i * a j * τ (euclidDist (y i) (y j)) := by
  by_cases hm : m = 0
  · subst hm; simp
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
  let lo : Fin d → ℝ := fun c => Finset.univ.inf' hm_ne (fun j => y j c)
  let hi : Fin d → ℝ := fun c => Finset.univ.sup' hm_ne (fun j => y j c)
  have hlo : ∀ j c, lo c ≤ y j c := fun j c => Finset.inf'_le (fun j => y j c) (Finset.mem_univ j)
  have hhi : ∀ j c, y j c ≤ hi c := fun j c => Finset.le_sup' (fun j => y j c) (Finset.mem_univ j)
  let M : ℝ := ∑ c : Fin d, (hi c - lo c)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun c _ =>
    sub_nonneg.mpr (le_trans (hlo ⟨0, Nat.pos_of_ne_zero hm⟩ c) (hhi ⟨0, Nat.pos_of_ne_zero hm⟩ c))
  have hspan_le : ∀ c : Fin d, hi c - lo c ≤ M := fun c =>
    Finset.single_le_sum (f := fun c' => hi c' - lo c') (fun c' _ =>
      sub_nonneg.mpr (le_trans (hlo ⟨0, Nat.pos_of_ne_zero hm⟩ c') (hhi ⟨0, Nat.pos_of_ne_zero hm⟩ c')))
      (Finset.mem_univ c)
  let R : ℕ := 1 + ⌈M⌉₊
  have hR_pos : 0 < R := Nat.add_pos_left Nat.one_pos _
  have hR_real : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
  have hM_le_R : M ≤ R :=
    le_trans (Nat.le_ceil M) (by exact_mod_cast Nat.le_add_left ⌈M⌉₊ 1)
  let e : Fin (d * R ^ 2) ≃ Fin d × Fin (R ^ 2) := finProdFinEquiv.symm
  let x : Fin m → (Fin (d * R ^ 2) → ℝ) := fun j idx =>
    (y j (e idx).1 - lo (e idx).1) / (R : ℝ)
  have hx_mem : ∀ j, x j ∈ Cube (d * R ^ 2) := fun j idx _ => by
    simp only [x, Set.mem_Icc]
    refine ⟨div_nonneg (sub_nonneg.mpr (hlo j _)) hR_real.le, ?_⟩
    rw [div_le_one hR_real]
    exact le_trans (sub_le_sub_right (hhi j (e idx).1) _) (le_trans (hspan_le (e idx).1) hM_le_R)
  have hdist_eq : ∀ i j : Fin m, euclidDist (x i) (x j) = euclidDist (y i) (y j) := by
    intro i j
    unfold euclidDist euclidNormSq
    congr 1
    have h1 : ∑ idx : Fin (d * R ^ 2), (x i idx - x j idx) ^ 2 =
        ∑ p : Fin d × Fin (R ^ 2), ((y i p.1 - y j p.1) / (R : ℝ)) ^ 2 := by
      refine Fintype.sum_equiv e _ _ fun idx => ?_
      simp only [x]
      rw [← sub_div, sub_sub_sub_cancel_right]
    simp only [Pi.sub_apply]
    rw [h1, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [div_pow]
    exact mul_div_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hR_real))
  have hpsd := hτ.valid_kernel (d * R ^ 2) m x hx_mem a
  refine le_trans hpsd (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hdist_eq i j]

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add hfa hfs, Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integral_Icc_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ _ in Set.Icc a b, c = (b - a) * c := by
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private lemma integral_Icc_zero_one_const (c : ℝ) :
    ∫ _u in Set.Icc (0 : ℝ) 1, c = c := by
  rw [integral_Icc_const zero_le_one, sub_zero, one_mul]

private lemma integral_Icc_zero_one_symm {h : ℝ → ℝ} (hh : Continuous h) (hsym : ∀ u, h (1 - u) = h u) :
    ∫ u in Set.Icc (0 : ℝ) 1, h u = 2 * ∫ u in Set.Icc (0 : ℝ) (1 / 2), h u := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable 0 (1 / 2)) (hh.intervalIntegrable (1 / 2) 1)]
  have h1 : ∫ u in (1 / 2 : ℝ)..1, h u = ∫ u in (0 : ℝ)..(1 / 2), h u := by
    have hc := intervalIntegral.integral_comp_sub_left h (1 : ℝ) (a := 0) (b := 1 / 2)
    simp only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hc
    rw [← hc]; exact intervalIntegral.integral_congr fun u _ => hsym u
  rw [h1, two_mul]

private lemma integral_Icc_zero_one_symm_shift {h : ℝ → ℝ} (hh : Continuous h) (hsym : ∀ u, h (1 - u) = h u) :
    ∫ u in Set.Icc (0 : ℝ) 1, h u = 2 * ∫ w in Set.Icc (0 : ℝ) (1 / 2), h (1 / 2 + w) := by
  rw [integral_Icc_zero_one_symm hh hsym,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  have h1 := intervalIntegral.integral_comp_sub_left h (1 / 2 : ℝ) (a := 0) (b := 1 / 2)
  simp only [sub_zero, sub_self] at h1
  exact h1.symm.trans (intervalIntegral.integral_congr fun w _ => by
    rw [← hsym (1 / 2 - w), show (1 : ℝ) - (1 / 2 - w) = 1 / 2 + w by rw [sub_sub_eq_add_sub, add_comm, add_sub_assoc]; norm_num; rw [add_comm]])

private lemma integral_Icc_pos_of_cont {a b c : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : Continuous g)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ g x) (hc : c ∈ Set.Icc a b) (hpos : 0 < g c) :
    0 < ∫ x in Set.Icc a b, g x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg.continuousAt (g c / 2) (half_pos hpos)
  let l : ℝ := max a (c - δ / 2)
  let r : ℝ := min b (c + δ / 2)
  have hlr : l < r := lt_min
    (max_lt hab (lt_of_lt_of_le (sub_lt_self c (half_pos hδ)) hc.2))
    (max_lt (lt_of_le_of_lt hc.1 (lt_add_of_pos_right c (half_pos hδ)))
      ((sub_lt_self c (half_pos hδ)).trans (lt_add_of_pos_right c (half_pos hδ))))
  have hsub : Set.Icc l r ⊆ Set.Icc a b := fun x hx => ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
  have hlb : ∀ x ∈ Set.Icc l r, g c / 2 ≤ g x := fun x hx => by
    have hdist : dist x c < δ := by
      rw [Real.dist_eq, abs_lt]
      refine ⟨lt_of_lt_of_le (neg_lt_neg (half_lt_self hδ)) ?_,
        lt_of_le_of_lt (sub_le_iff_le_add'.mpr (hx.2.trans (min_le_right _ _))) (half_lt_self hδ)⟩
      have h2 := sub_le_sub_right ((le_max_right _ _).trans hx.1) c
      rwa [sub_right_comm, sub_self, zero_sub] at h2
    have h2 := add_lt_add_right (abs_lt.mp (Real.dist_eq _ _ ▸ hball hdist)).1 (g c)
    rw [add_sub_cancel, ← sub_eq_add_neg, show g c - g c / 2 = g c / 2 by rw [sub_eq_iff_eq_add, add_halves]] at h2
    exact h2.le
  have h1 : (r - l) * (g c / 2) ≤ ∫ x in Set.Icc l r, g x := by
    rw [← integral_Icc_const hlr.le]
    exact setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      (hg.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hlb
  have h2 : ∫ x in Set.Icc l r, g x ≤ ∫ x in Set.Icc a b, g x :=
    setIntegral_mono_set (hg.continuousOn.integrableOn_compact isCompact_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono hnn) (Eventually.of_forall hsub)
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hlr) (half_pos hpos)) (h1.trans h2)

private lemma integral_pi_prod_sum_sq {μ : Measure ℝ} [SigmaFinite μ] (d : ℕ) {p z : ℝ → ℝ}
    (hp : Integrable p μ) (hp1 : ∫ t, p t ∂μ = 1)
    (hpz : Integrable (fun t => p t * z t) μ) (hpz0 : ∫ t, p t * z t ∂μ = 0)
    (hpz2 : Integrable (fun t => p t * (z t) ^ 2) μ) :
    Integrable (fun x : Fin d → ℝ => (∏ i, p (x i)) * (∑ i, z (x i)) ^ 2) (Measure.pi fun _ => μ) ∧
    ∫ x : Fin d → ℝ, (∏ i, p (x i)) * (∑ i, z (x i)) ^ 2 ∂(Measure.pi fun _ => μ) =
      (d : ℝ) * ∫ t, p t * (z t) ^ 2 ∂μ := by
  have hexp : ∀ x : Fin d → ℝ, (∏ i, p (x i)) * (∑ i, z (x i)) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, (∏ k : Fin d, p (x k)) * (z (x i) * z (x j)) := fun x => by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  let g : Fin d → Fin d → Fin d → ℝ → ℝ := fun i j k t =>
    p t * (if k = i then z t else 1) * (if k = j then z t else 1)
  have hfac : ∀ (i j : Fin d) (x : Fin d → ℝ),
      (∏ k : Fin d, p (x k)) * (z (x i) * z (x j)) = ∏ k : Fin d, g i j k (x k) := fun i j x => by
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]; ac_rfl
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun x : Fin d → ℝ => (∏ k : Fin d, p (x k)) * (z (x i) * z (x j))) (Measure.pi fun _ => μ) := fun i j => by
    simp_rw [hfac i j]
    refine Integrable.fintype_prod (μ := fun _ : Fin d => μ) (f := g i j) fun k => ?_
    by_cases hki : k = i
    · subst hki; by_cases hkj : k = j
      · subst hkj
        have : g k k k = fun t => p t * (z t) ^ 2 := funext fun t => by simp [g, mul_assoc, sq]
        rw [this]; exact hpz2
      · have : g k j k = fun t => p t * z t := funext fun t => by simp [g, hkj]
        rw [this]; exact hpz
    · by_cases hkj : k = j
      · subst hkj
        have : g i k k = fun t => p t * z t := funext fun t => by simp [g, hki]
        rw [this]; exact hpz
      · have : g i j k = p := funext fun t => by simp [g, hki, hkj]
        rw [this]; exact hp
  have hint_tot : Integrable (fun x : Fin d → ℝ => (∏ i, p (x i)) * (∑ i, z (x i)) ^ 2) (Measure.pi fun _ => μ) := by
    simp_rw [hexp]; exact integrable_finset_sum' _ fun i _ => integrable_finset_sum' _ fun j _ => hint_ij i j
  refine ⟨hint_tot, ?_⟩
  simp_rw [hexp]
  rw [integral_finset_sum' _ fun i _ => integrable_finset_sum' _ fun j _ => hint_ij i j]
  have hterm : ∀ i j : Fin d,
      ∫ x : Fin d → ℝ, (∏ k : Fin d, p (x k)) * (z (x i) * z (x j)) ∂(Measure.pi fun _ => μ) =
        if i = j then ∫ t, p t * (z t) ^ 2 ∂μ else 0 := fun i j => by
    simp_rw [hfac i j, MeasureTheory.integral_fintype_prod_eq_prod (f := g i j)]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have h1 : ∀ k : Fin d, (∫ t, g i i k t ∂μ) = if k = i then ∫ t, p t * (z t) ^ 2 ∂μ else 1 := fun k => by
        by_cases hki : k = i
        · subst hki
          have : g k k k = fun t => p t * (z t) ^ 2 := funext fun t => by simp [g, mul_assoc, sq]
          simp [this]
        · have : g i i k = p := funext fun t => by simp [g, hki]
          simp [hki, this, hp1]
      simp [h1]
    · simp only [hij, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        have : g i j i = fun t => p t * z t := funext fun t => by simp [g, hij]
        rw [this, hpz0])
  have hinner : ∀ i : Fin d, ∫ x : Fin d → ℝ, ∑ j : Fin d, (∏ k : Fin d, p (x k)) * (z (x i) * z (x j)) ∂(Measure.pi fun _ => μ) =
      ∫ t, p t * (z t) ^ 2 ∂μ := fun i => by
    rw [integral_finset_sum' _ fun j _ => hint_ij i j]
    simp_rw [hterm i]; simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma tendsto_exp_neg_div_succ (c : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (-(1 / ((n : ℝ) + 1)) * c)) atTop (nhds 1) := by
  simpa [Function.comp_def, Real.exp_zero] using
    (Real.continuous_exp.tendsto 0).comp (by simpa [neg_zero, zero_mul] using tendsto_one_div_succ.neg.mul_const c)

private lemma one_le_cosh' (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq, one_le_div zero_lt_two]
  have h1 := add_le_add (Real.add_one_le_exp x) (Real.add_one_le_exp (-x))
  rw [add_add_add_comm, add_neg_cancel, zero_add, show (1 : ℝ) + 1 = 2 by norm_num] at h1
  exact h1

private lemma prod_restrict_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {s : Set α} {t : Set β} (_hs : MeasurableSet s) (_ht : MeasurableSet t) :
    (μ.prod ν).restrict (s ×ˢ t) = (μ.restrict s).prod (ν.restrict t) := by
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  rw [Measure.restrict_apply (hA.prod hB), Set.prod_inter_prod, Measure.prod_prod,
    Measure.restrict_apply hA, Measure.restrict_apply hB]

private lemma f_reg_psd {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {d : ℕ} {ε : ℝ} (hε : 0 < ε) (m : ℕ) (x : Fin m → (Fin d → ℝ)) (a : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      a i * a j * (τ (euclidDist (x i) (x j)) * Real.exp (-ε * euclidNormSq (x i - x j))) := by
  let α : ℝ := (4 * ε)⁻¹
  have hα : 0 < α := by positivity
  let C : ℝ := (Real.sqrt (Real.pi / α))⁻¹ ^ d
  have hC : 0 < C := by positivity
  have hexp_rep : ∀ i j : Fin m,
      Real.exp (-ε * euclidNormSq (x i - x j)) =
        C * ∫ ξ : Fin d → ℝ, Real.exp (-α * euclidNormSq ξ) * Real.cos (∑ c, (x i c - x j c) * ξ c) := by
    intro i j
    have h := (integral_pi_exp_neg_mul_sq_mul_cos_and_sin (d := d) hα (fun c => x i c - x j c)).1
    have h4α : 4 * α = ε⁻¹ := by
      simp only [α]; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_mul]
    have hexp_eq : -(∑ c : Fin d, (x i c - x j c) ^ 2) / (4 * α) = -ε * euclidNormSq (x i - x j) := by
      rw [h4α, div_inv_eq_mul]; unfold euclidNormSq; simp only [Pi.sub_apply]; rw [neg_mul, neg_mul, mul_comm]
    change Real.exp (-ε * euclidNormSq (x i - x j)) =
      C * ∫ ξ : Fin d → ℝ, Real.exp (-α * ∑ c, (ξ c) ^ 2) * Real.cos (∑ c, (x i c - x j c) * ξ c)
    rw [h, hexp_eq, ← mul_assoc]
    have hinv : C * (Real.sqrt (Real.pi / α)) ^ d = 1 := by
      dsimp only [C]
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity))), one_pow]
    rw [hinv, one_mul]
  have hint_ij : ∀ i j : Fin m,
      Integrable (fun ξ : Fin d → ℝ =>
        (a i * a j * τ (euclidDist (x i) (x j))) *
          (Real.exp (-α * euclidNormSq ξ) * Real.cos (∑ c, (x i c - x j c) * ξ c))) volume := by
    intro i j
    have h1 : Integrable (fun ξ : Fin d → ℝ =>
        Real.exp (-α * euclidNormSq ξ) * Real.cos (∑ c, (x i c - x j c) * ξ c)) volume := by
      refine (integrable_pi_exp_neg_mul_sq hα).mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    exact h1.const_mul _
  have hsum_eq' : ∑ i : Fin m, ∑ j : Fin m,
      a i * a j * (τ (euclidDist (x i) (x j)) * Real.exp (-ε * euclidNormSq (x i - x j))) =
      C * ∫ ξ : Fin d → ℝ, Real.exp (-α * euclidNormSq ξ) *
        (∑ i : Fin m, ∑ j : Fin m, a i * a j * τ (euclidDist (x i) (x j)) *
          Real.cos (∑ c, (x i c - x j c) * ξ c)) := by
    have h1 : ∑ i : Fin m, ∑ j : Fin m,
        a i * a j * (τ (euclidDist (x i) (x j)) * Real.exp (-ε * euclidNormSq (x i - x j))) =
        C * ∑ i : Fin m, ∫ ξ : Fin d → ℝ, ∑ j : Fin m,
          (a i * a j * τ (euclidDist (x i) (x j))) *
            (Real.exp (-α * euclidNormSq ξ) * Real.cos (∑ c, (x i c - x j c) * ξ c)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum' _ fun j _ => hint_ij i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hexp_rep i j, integral_const_mul]; ac_rfl
    rw [h1, ← integral_finset_sum' _ fun i _ => integrable_finset_sum' _ fun j _ => hint_ij i j]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ac_rfl
  rw [hsum_eq']
  refine mul_nonneg hC.le (integral_nonneg fun ξ => mul_nonneg (Real.exp_pos _).le ?_)
  have hsplit : ∑ i : Fin m, ∑ j : Fin m, a i * a j * τ (euclidDist (x i) (x j)) *
        Real.cos (∑ c, (x i c - x j c) * ξ c) =
      (∑ i : Fin m, ∑ j : Fin m,
        (a i * Real.cos (∑ c, x i c * ξ c)) * (a j * Real.cos (∑ c, x j c * ξ c)) * τ (euclidDist (x i) (x j))) +
      (∑ i : Fin m, ∑ j : Fin m,
        (a i * Real.sin (∑ c, x i c * ξ c)) * (a j * Real.sin (∑ c, x j c * ξ c)) * τ (euclidDist (x i) (x j))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : ∑ c : Fin d, (x i c - x j c) * ξ c = (∑ c, x i c * ξ c) - (∑ c, x j c * ξ c) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun c _ => by exact sub_mul _ _ _
    rw [hsub, Real.cos_sub, mul_add]; congr 1 <;> ac_rfl
  rw [hsplit]
  exact add_nonneg
    (psd_on_Rn hτ d m x (fun i => a i * Real.cos (∑ c, x i c * ξ c)))
    (psd_on_Rn hτ d m x (fun i => a i * Real.sin (∑ c, x i c * ξ c)))

private lemma integral_pi_smul {c : ℝ} (hc : 0 < c) :
    ∀ (n : ℕ) (h : (Fin n → ℝ) → ℝ) (_a _M : ℝ),
      0 < _a → Continuous h → (∀ u, |h u| ≤ _M * Real.exp (-_a * euclidNormSq u)) →
      ∫ u : Fin n → ℝ, h u = c ^ n * ∫ z : Fin n → ℝ, h (c • z) := fun n h _ _ _ _ _ => by
  have h1 := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Fin n → ℝ)) h c
  rw [Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hc n)), smul_eq_mul] at h1
  rw [h1, ← mul_assoc, mul_inv_cancel₀ (pow_pos hc n).ne', one_mul]

private lemma integral_box_eq_cube (L : ℕ) (hL : 0 < L)
    (n : ℕ) (h : (Fin n → ℝ) → ℝ) (_hh : Continuous h) :
      ∫ x in Set.univ.pi (fun _ : Fin n => Set.Icc (-(L : ℝ)) (L : ℝ)), h x =
        (2 * (L : ℝ)) ^ n *
          ∫ u in Cube n, h (fun i => -(L : ℝ) + (2 * (L : ℝ)) * u i) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h2L : (0 : ℝ) < 2 * (L : ℝ) := by positivity
  let Box : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Icc (-(L : ℝ)) (L : ℝ))
  have hmeas_box : MeasurableSet Box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [← integral_indicator hmeas_box, ← integral_indicator (measurableSet_cube n),
    ← integral_add_left_eq_self (μ := (volume : Measure (Fin n → ℝ))) (Set.indicator Box h) (fun _ => -(L : ℝ))]
  have hscale := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Fin n → ℝ))
    (fun y => Set.indicator Box h ((fun _ => -(L : ℝ)) + y)) (2 * (L : ℝ))
  rw [Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos h2L n)), smul_eq_mul] at hscale
  have hrew : ∫ y : Fin n → ℝ, Set.indicator Box h ((fun _ => -(L : ℝ)) + y) =
      (2 * (L : ℝ)) ^ n * ∫ u : Fin n → ℝ, Set.indicator Box h ((fun _ => -(L : ℝ)) + (2 * (L : ℝ)) • u) := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_pos h2L n).ne', one_mul]
  rw [hrew]; congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hmem_iff : ((fun _ : Fin n => -(L : ℝ)) + (2 * (L : ℝ)) • u) ∈ Box ↔ u ∈ Cube n := by
    simp only [Box, Cube, Set.mem_univ_pi, Set.mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · refine ⟨nonneg_of_mul_nonneg_right ((le_add_iff_nonneg_right _).mp h1) h2L, ?_⟩
      have h2' : 2 * (L : ℝ) * u i ≤ 2 * (L : ℝ) := by
        have := add_le_add_right h2 (L : ℝ)
        rw [← add_assoc, add_neg_cancel, zero_add, ← two_mul] at this; exact this
      exact le_of_mul_le_mul_left (h2'.trans_eq (mul_one _).symm) h2L
    · refine ⟨le_add_of_nonneg_right (mul_nonneg h2L.le h1), ?_⟩
      have h2' : 2 * (L : ℝ) * u i ≤ 2 * (L : ℝ) := by simpa using mul_le_mul_of_nonneg_left h2 h2L.le
      exact (add_le_add_right h2' (-(L : ℝ))).trans_eq (by rw [two_mul, neg_add_cancel_left])
  dsimp only
  by_cases hu : u ∈ Cube n
  · rw [Set.indicator_of_mem (hmem_iff.mpr hu), Set.indicator_of_mem hu]; rfl
  · rw [Set.indicator_of_notMem (mt hmem_iff.mp hu), Set.indicator_of_notMem hu]

private lemma integrable_exp_shear {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      Real.exp (-(2 * δ) * euclidNormSq (p.1 + (1 / 2 : ℝ) • p.2)) *
      Real.exp (-(δ / 2) * euclidNormSq p.2)) (volume.prod volume) := by
  have hmeas : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      Real.exp (-(2 * δ) * euclidNormSq (p.1 + (1 / 2 : ℝ) • p.2)) *
      Real.exp (-(δ / 2) * euclidNormSq p.2)) := by
    have h_sum : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        ∑ i : Fin d, (p.1 i + (1 / 2 : ℝ) * p.2 i) ^ 2) := by fun_prop
    have heq : ∀ p : (Fin d → ℝ) × (Fin d → ℝ),
        euclidNormSq (p.1 + (1 / 2 : ℝ) • p.2) = ∑ i : Fin d, (p.1 i + (1 / 2 : ℝ) * p.2 i) ^ 2 := fun p => by
      unfold euclidNormSq; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [heq]
    exact ((Real.continuous_exp.comp (continuous_const.mul h_sum)).mul
      (Real.continuous_exp.comp (continuous_const.mul ((continuous_euclidNormSq d).comp continuous_snd)))).measurable
  refine (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun u => ?_, ?_⟩
  · have hshift : Integrable (fun y : Fin d → ℝ => Real.exp (-(2 * δ) * ∑ i, (y + (1 / 2 : ℝ) • u) i ^ 2)) volume :=
      (integrable_pi_exp_neg_mul_sq (d := d) (a := 2 * δ) (by positivity)).comp_add_right ((1 / 2 : ℝ) • u)
    change Integrable (fun y : Fin d → ℝ =>
      Real.exp (-(2 * δ) * ∑ i, (y + (1 / 2 : ℝ) • u) i ^ 2) * Real.exp (-(δ / 2) * euclidNormSq u)) volume
    exact hshift.mul_const _
  · have heq : (fun u : Fin d → ℝ => ∫ y : Fin d → ℝ,
        ‖Real.exp (-(2 * δ) * euclidNormSq (y + (1 / 2 : ℝ) • u)) * Real.exp (-(δ / 2) * euclidNormSq u)‖) =
        fun u => (Real.sqrt (Real.pi / (2 * δ))) ^ d * Real.exp (-(δ / 2) * euclidNormSq u) := by
      ext u
      have hnn : ∀ y : Fin d → ℝ,
          ‖Real.exp (-(2 * δ) * euclidNormSq (y + (1 / 2 : ℝ) • u)) * Real.exp (-(δ / 2) * euclidNormSq u)‖ =
          Real.exp (-(2 * δ) * euclidNormSq (y + (1 / 2 : ℝ) • u)) * Real.exp (-(δ / 2) * euclidNormSq u) :=
        fun y => Real.norm_of_nonneg (by positivity)
      simp_rw [hnn]
      rw [integral_mul_const, integral_add_right_eq_self (μ := volume)
        (fun v : Fin d → ℝ => Real.exp (-(2 * δ) * euclidNormSq v)) ((1 / 2 : ℝ) • u)]
      have hgi : ∫ v : Fin d → ℝ, Real.exp (-(2 * δ) * euclidNormSq v) = (Real.sqrt (Real.pi / (2 * δ))) ^ d := by
        change ∫ v : Fin d → ℝ, Real.exp (-(2 * δ) * ∑ i, v i ^ 2) = _
        exact integral_pi_exp_neg_mul_sq (d := d) (a := 2 * δ) (by positivity)
      rw [hgi]
    rw [heq]
    change Integrable (fun u : Fin d → ℝ => (Real.sqrt (Real.pi / (2 * δ))) ^ d * Real.exp (-(δ / 2) * ∑ i, u i ^ 2)) volume
    exact (integrable_pi_exp_neg_mul_sq (d := d) (a := δ / 2) (by positivity)).const_mul _

private lemma euclidNormSq_shear_ident {d : ℕ} (u y : Fin d → ℝ) :
    euclidNormSq (u + y) + euclidNormSq y =
      2 * euclidNormSq (y + (1 / 2 : ℝ) • u) + (1 / 2) * euclidNormSq u := by
  unfold euclidNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_sq, add_sq, mul_add, mul_add, mul_pow, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
      show 2 * (2 * y i * (1 / 2 * u i)) = 2 * u i * y i by
        rw [show 2 * (2 * y i * (1 / 2 * u i)) = (2 * 2 * (1 / 2)) * u i * y i by ac_rfl]; norm_num,
      add_assoc (2 * y i ^ 2 + 2 * u i * y i),
      show 2 * (1 / 4 * u i ^ 2) + 1 / 2 * u i ^ 2 = u i ^ 2 by rw [← mul_assoc, ← add_mul]; norm_num,
      show 2 * y i ^ 2 = y i ^ 2 + y i ^ 2 by rw [two_mul]]
    simp only [add_assoc, add_left_comm, add_comm]

private lemma exp_shear_split {d : ℕ} (δ : ℝ) (u y : Fin d → ℝ) :
    Real.exp (-δ * (euclidNormSq (u + y) + euclidNormSq y)) =
      Real.exp (-(2 * δ) * euclidNormSq (y + (1 / 2 : ℝ) • u)) * Real.exp (-(δ / 2) * euclidNormSq u) := by
  rw [euclidNormSq_shear_ident, ← Real.exp_add]; congr 1
  rw [mul_add,
    show -δ * (2 * euclidNormSq (y + (1 / 2 : ℝ) • u)) = -(2 * δ) * euclidNormSq (y + (1 / 2 : ℝ) • u) by
      simp only [neg_mul]; ac_rfl,
    show -δ * (1 / 2 * euclidNormSq u) = -(δ / 2) * euclidNormSq u by
      simp only [neg_mul, div_eq_mul_inv]; ac_rfl]

private lemma f_reg_cont_and_le {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {d : ℕ} {ε : ℝ} :
    Continuous (fun u : Fin d → ℝ => τ (Real.sqrt (euclidNormSq u)) * Real.exp (-ε * euclidNormSq u)) ∧
    ∀ u : Fin d → ℝ, |τ (Real.sqrt (euclidNormSq u)) * Real.exp (-ε * euclidNormSq u)| ≤ Real.exp (-ε * euclidNormSq u) :=
  ⟨(hτ.continuousOn.comp_continuous (Real.continuous_sqrt.comp (continuous_euclidNormSq d))
      (fun _ => Real.sqrt_nonneg _)).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_euclidNormSq d))),
   fun u => by
    rw [abs_mul, abs_of_pos (hτ.pos _ (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hτ.le_one (Real.sqrt_nonneg _))⟩

private lemma integral_f_reg_box_nonneg {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {d : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ξ : Fin d → ℝ)
    (hK_cont : Continuous (Function.uncurry fun x y : Fin d → ℝ =>
      (τ (Real.sqrt (euclidNormSq (x - y))) * Real.exp (-ε * euclidNormSq (x - y))) *
        Real.cos (∑ i, (x i - y i) * ξ i) * Real.exp (-δ * (euclidNormSq x + euclidNormSq y))))
    (hK_int : Integrable (Function.uncurry fun x y : Fin d → ℝ =>
      (τ (Real.sqrt (euclidNormSq (x - y))) * Real.exp (-ε * euclidNormSq (x - y))) *
        Real.cos (∑ i, (x i - y i) * ξ i) * Real.exp (-δ * (euclidNormSq x + euclidNormSq y))) (volume.prod volume)) :
    0 ≤ ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
      (τ (Real.sqrt (euclidNormSq (x - y))) * Real.exp (-ε * euclidNormSq (x - y))) *
        Real.cos (∑ i, (x i - y i) * ξ i) * Real.exp (-δ * (euclidNormSq x + euclidNormSq y)) := by
  let f : (Fin d → ℝ) → ℝ := fun u => τ (Real.sqrt (euclidNormSq u)) * Real.exp (-ε * euclidNormSq u)
  let K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y =>
    f (x - y) * Real.cos (∑ i, (x i - y i) * ξ i) * Real.exp (-δ * (euclidNormSq x + euclidNormSq y))
  change 0 ≤ ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, K x y
  have hf_le := (f_reg_cont_and_le hτ (d := d) (ε := ε)).2
  have hK_le1 : ∀ x y, |K x y| ≤ 1 := fun x y => by
    have hfcos : |f (x - y)| * |Real.cos (∑ i, (x i - y i) * ξ i)| ≤ 1 :=
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        ((hf_le (x - y)).trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (euclidNormSq_nonneg _))))
    have hexp_le : Real.exp (-δ * (euclidNormSq x + euclidNormSq y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le)
        (add_nonneg (euclidNormSq_nonneg x) (euclidNormSq_nonneg y)))
    simp only [K]; rw [abs_mul (f (x - y) * _), abs_mul (f (x - y)), abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hfcos).trans hexp_le
  let Box : ℕ → Set (Fin d → ℝ) := fun L => Set.univ.pi (fun _ => Set.Icc (-(L : ℝ)) (L : ℝ))
  have hbox_meas : ∀ L, MeasurableSet (Box L) := fun L => MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hbox_nn : ∀ L : ℕ, 0 < L → 0 ≤ ∫ x in Box L, ∫ y in Box L, K x y := by
    intro L hL
    let T : (Fin d → ℝ) → (Fin d → ℝ) := fun u i => -(L : ℝ) + (2 * (L : ℝ)) * u i
    have hrescale : ∀ g : (Fin d → ℝ) → ℝ, Continuous g →
        ∫ x in Box L, g x = (2 * (L : ℝ)) ^ d * ∫ u in Cube d, g (T u) :=
      fun g hg => integral_box_eq_cube L hL d g hg
    have hcont_inner : ∀ x, Continuous (K x) := fun x => by
      change Continuous (fun y => Function.uncurry K (x, y))
      exact hK_cont.comp (continuous_const.prodMk continuous_id)
    have hbox_fin : volume (Box L) ≠ ⊤ :=
      (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := -(L : ℝ)) (b := (L : ℝ))).measure_lt_top.ne
    have hcont_outer : Continuous (fun x => ∫ y in Box L, K x y) :=
      continuous_iff_continuousAt.mpr fun _ =>
        MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
          (Eventually.of_forall fun x => (hcont_inner x).aestronglyMeasurable)
          (Eventually.of_forall fun x => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hK_le1 x y)
          (integrableOn_const hbox_fin)
          (Eventually.of_forall fun y => by
            have hc : Continuous (fun x => Function.uncurry K (x, y)) :=
              hK_cont.comp (continuous_id.prodMk continuous_const)
            exact hc.continuousAt)
    rw [hrescale (fun x => ∫ y in Box L, K x y) hcont_outer]
    refine mul_nonneg (by positivity) ?_
    simp_rw [fun u => hrescale (K (T u)) (hcont_inner (T u))]
    rw [integral_const_mul]
    refine mul_nonneg (by positivity) ?_
    have hgrid_nn : ∀ n : ℕ, 0 ≤ ∫ u in Cube d, ∫ v in Cube d, K (T (snap (n + 1) u)) (T (snap (n + 1) v)) := by
      intro n
      let m := n + 1
      change 0 ≤ ∫ u in Cube d, ∫ v in Cube d, K (T (snap m u)) (T (snap m v))
      have hinner_g : ∀ u, ∫ v in Cube d, K (T (snap m u)) (T (snap m v)) =
          ((m : ℝ) ^ d)⁻¹ * ∑ j₂ : Fin d → Fin m, K (T (snap m u)) (T (fun i => (j₂ i : ℝ) / m)) :=
        fun u => integral_cube_snap_eq_avg (Nat.succ_pos n) (fun w => K (T (snap m u)) (T w))
      simp_rw [hinner_g]
      rw [integral_cube_snap_eq_avg (Nat.succ_pos n)
        (fun w => ((m : ℝ) ^ d)⁻¹ * ∑ j₂ : Fin d → Fin m, K (T w) (T (fun i => (j₂ i : ℝ) / m))),
        ← Finset.mul_sum, ← mul_assoc, ← sq]
      refine mul_nonneg (sq_nonneg _) ?_
      let N := Fintype.card (Fin d → Fin m)
      let eN : Fin N ≃ (Fin d → Fin m) := (Fintype.equivFin (Fin d → Fin m)).symm
      let pts : Fin N → (Fin d → ℝ) := fun idx => T (fun i => (eN idx i : ℝ) / m)
      have hsum_eq : ∑ j₁ : Fin d → Fin m, ∑ j₂ : Fin d → Fin m,
          K (T (fun i => (j₁ i : ℝ) / m)) (T (fun i => (j₂ i : ℝ) / m)) =
          (∑ i₁ : Fin N, ∑ i₂ : Fin N,
            (Real.exp (-δ * euclidNormSq (pts i₁)) * Real.cos (∑ c, pts i₁ c * ξ c)) *
            (Real.exp (-δ * euclidNormSq (pts i₂)) * Real.cos (∑ c, pts i₂ c * ξ c)) *
            (τ (euclidDist (pts i₁) (pts i₂)) * Real.exp (-ε * euclidNormSq (pts i₁ - pts i₂)))) +
          (∑ i₁ : Fin N, ∑ i₂ : Fin N,
            (Real.exp (-δ * euclidNormSq (pts i₁)) * Real.sin (∑ c, pts i₁ c * ξ c)) *
            (Real.exp (-δ * euclidNormSq (pts i₂)) * Real.sin (∑ c, pts i₂ c * ξ c)) *
            (τ (euclidDist (pts i₁) (pts i₂)) * Real.exp (-ε * euclidNormSq (pts i₁ - pts i₂)))) := by
        rw [← Finset.sum_add_distrib]
        refine (Fintype.sum_equiv eN _ _ fun i₁ => ?_).symm
        rw [← Finset.sum_add_distrib]
        refine Fintype.sum_equiv eN _ _ fun i₂ => ?_
        simp only [K, f, euclidDist, pts, mul_add, Real.exp_add]
        have hsub : ∑ c : Fin d, (pts i₁ c - pts i₂ c) * ξ c = (∑ c, pts i₁ c * ξ c) - (∑ c, pts i₂ c * ξ c) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ => sub_mul _ _ _
        have hident : ∀ A E1 E2 c1 c2 s1 s2 : ℝ,
            A * (c1 * c2 + s1 * s2) * (E1 * E2) = (E1 * c1) * (E2 * c2) * A + (E1 * s1) * (E2 * s2) * A :=
          fun _ _ _ _ _ _ _ => by rw [mul_add, add_mul]; congr 1 <;> ac_rfl
        rw [hsub, Real.cos_sub]; exact (hident _ _ _ _ _ _ _).symm
      rw [hsum_eq]
      exact add_nonneg (f_reg_psd hτ hε N pts _) (f_reg_psd hτ hε N pts _)
    have hT_cont : Continuous T := continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_apply i))
    have hgrid_lim : Tendsto (fun n : ℕ => ∫ u in Cube d, ∫ v in Cube d, K (T (snap (n + 1) u)) (T (snap (n + 1) v)))
        atTop (nhds (∫ u in Cube d, ∫ v in Cube d, K (T u) (T v))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
        (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)) ?_
      · exact Eventually.of_forall fun n =>
          (integrableOn_snap_comp (Nat.succ_pos n) (fun w => ∫ v in Cube d, K (T w) (T (snap (n + 1) v)))).aestronglyMeasurable
      · refine Eventually.of_forall fun n => ae_of_all _ fun u => ?_
        have hle : ‖∫ v in Cube d, K (T (snap (n + 1) u)) (T (snap (n + 1) v))‖ ≤
            ∫ v in Cube d, ‖K (T (snap (n + 1) u)) (T (snap (n + 1) v))‖ := norm_integral_le_integral_norm _
        have hle2 : ∫ v in Cube d, ‖K (T (snap (n + 1) u)) (T (snap (n + 1) v))‖ ≤ ∫ _v in Cube d, (1 : ℝ) :=
          setIntegral_mono_on (integrableOn_snap_comp (Nat.succ_pos n) (fun w => ‖K (T (snap (n + 1) u)) (T w)‖))
            (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)) (measurableSet_cube d)
            (fun v _ => by rw [Real.norm_eq_abs]; exact hK_le1 _ _)
        simpa [setIntegral_const, Measure.real, volume_cube] using hle.trans hle2
      · filter_upwards [ae_restrict_mem (measurableSet_cube d)] with u hu
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
          (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)) ?_
        · exact Eventually.of_forall fun n =>
            (integrableOn_snap_comp (Nat.succ_pos n) (fun w => K (T (snap (n + 1) u)) (T w))).aestronglyMeasurable
        · exact Eventually.of_forall fun n => ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hK_le1 _ _
        · filter_upwards [ae_restrict_mem (measurableSet_cube d)] with v hv
          change Tendsto (fun n => Function.uncurry K (T (snap (n + 1) u), T (snap (n + 1) v)))
            atTop (nhds (Function.uncurry K (T u, T v)))
          exact hK_cont.continuousAt.tendsto.comp
            ((hT_cont.continuousAt.tendsto.comp (snap_tendsto_id hu)).prodMk_nhds
              (hT_cont.continuousAt.tendsto.comp (snap_tendsto_id hv)))
    exact ge_of_tendsto' hgrid_lim hgrid_nn
  have hbox_lim : Tendsto (fun L : ℕ => ∫ x in Box (L + 1), ∫ y in Box (L + 1), K x y)
      atTop (nhds (∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, K x y)) := by
    have hrew : ∀ L : ℕ, ∫ x in Box (L + 1), ∫ y in Box (L + 1), K x y =
        ∫ p : (Fin d → ℝ) × (Fin d → ℝ), Set.indicator (Box (L + 1) ×ˢ Box (L + 1)) (Function.uncurry K) p ∂(volume.prod volume) := fun L => by
      have hint_box : Integrable (Function.uncurry K)
          ((volume.restrict (Box (L + 1))).prod (volume.restrict (Box (L + 1)))) := by
        rw [← prod_restrict_eq volume volume (hbox_meas _) (hbox_meas _)]
        exact hK_int.integrableOn
      rw [integral_indicator ((hbox_meas _).prod (hbox_meas _)),
        prod_restrict_eq volume volume (hbox_meas _) (hbox_meas _), integral_prod _ hint_box]
      rfl
    simp_rw [hrew]
    have htot : ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, K x y =
        ∫ p : (Fin d → ℝ) × (Fin d → ℝ), Function.uncurry K p ∂(volume.prod volume) :=
      (integral_prod _ hK_int).symm
    rw [htot]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun p => ‖Function.uncurry K p‖)
      (Eventually.of_forall fun L => hK_cont.aestronglyMeasurable.indicator ((hbox_meas _).prod (hbox_meas _)))
      (Eventually.of_forall fun L => ae_of_all _ fun p => by
        by_cases hp : p ∈ Box (L + 1) ×ˢ Box (L + 1)
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _)
      hK_int.norm ?_
    filter_upwards with p
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt (∑ i : Fin d, (|p.1 i| + |p.2 i|))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop L₀] with L hL
    have hLgt : ∑ i : Fin d, (|p.1 i| + |p.2 i|) < ((L + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hL₀ (by exact_mod_cast le_trans hL (Nat.le_succ L))
    have hcoord : ∀ v : Fin d → ℝ, (∀ i, |v i| ≤ ∑ j : Fin d, (|p.1 j| + |p.2 j|)) → v ∈ Box (L + 1) := fun v hv i _ =>
      abs_le.mp (le_of_lt (lt_of_le_of_lt (hv i) hLgt))
    have hmem : p ∈ Box (L + 1) ×ˢ Box (L + 1) :=
      ⟨hcoord p.1 fun i => le_trans (le_add_of_nonneg_right (abs_nonneg _))
          (Finset.single_le_sum (f := fun j => |p.1 j| + |p.2 j|) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)),
       hcoord p.2 fun i => le_trans (le_add_of_nonneg_left (abs_nonneg _))
          (Finset.single_le_sum (f := fun j => |p.1 j| + |p.2 j|) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))⟩
    rw [Set.indicator_of_mem hmem]
  exact ge_of_tendsto' hbox_lim (fun L => hbox_nn (L + 1) (Nat.succ_pos L))

private lemma integral_f_reg_cos_nonneg {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {d : ℕ} {ε : ℝ} (hε : 0 < ε) (ξ : Fin d → ℝ) :
    0 ≤ ∫ u : Fin d → ℝ,
      τ (Real.sqrt (euclidNormSq u)) * Real.exp (-ε * euclidNormSq u) * Real.cos (∑ i, u i * ξ i) := by
  let f : (Fin d → ℝ) → ℝ := fun u => τ (Real.sqrt (euclidNormSq u)) * Real.exp (-ε * euclidNormSq u)
  have ⟨hf_cont, hf_le⟩ := f_reg_cont_and_le hτ (d := d) (ε := ε)
  have hfcos_le1 : ∀ u, |f u| * |Real.cos (∑ i, u i * ξ i)| ≤ 1 := fun u =>
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      ((hf_le u).trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (euclidNormSq_nonneg u))))
  have hstep_delta : ∀ δ : ℝ, 0 < δ →
      0 ≤ ∫ u : Fin d → ℝ, f u * Real.cos (∑ i, u i * ξ i) * Real.exp (-(δ / 2) * euclidNormSq u) := by
    intro δ hδ
    let K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y =>
      f (x - y) * Real.cos (∑ i, (x i - y i) * ξ i) * Real.exp (-δ * (euclidNormSq x + euclidNormSq y))
    have hK_cont : Continuous (Function.uncurry K) :=
      (((hτ.continuousOn.comp_continuous (continuous_euclidDist d) (fun p => euclidDist_nonneg p.1 p.2)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_euclidNormSq_sub d)))).mul
        (by fun_prop : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => Real.cos (∑ i, (p.1 i - p.2 i) * ξ i))).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (((continuous_euclidNormSq d).comp continuous_fst).add ((continuous_euclidNormSq d).comp continuous_snd))))
    have hK_int : Integrable (Function.uncurry K) (volume.prod volume) :=
      ((integrable_pi_exp_neg_mul_sq hδ).mul_prod (integrable_pi_exp_neg_mul_sq hδ)).mono'
        hK_cont.aestronglyMeasurable (ae_of_all _ fun p => by
          simp only [Function.uncurry, K]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_add, Real.exp_add]
          exact mul_le_of_le_one_left (by positivity) (hfcos_le1 (p.1 - p.2)))
    have hI_nonneg : 0 ≤ ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, K x y :=
      integral_f_reg_box_nonneg hτ hε hδ ξ hK_cont hK_int
    have hshear : ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, K x y =
        (∫ v : Fin d → ℝ, Real.exp (-(2 * δ) * euclidNormSq v)) *
        (∫ u : Fin d → ℝ, f u * Real.cos (∑ i, u i * ξ i) * Real.exp (-(δ / 2) * euclidNormSq u)) := by
      have hK_shift_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => K (p.2 + p.1) p.1) (volume.prod volume) := by
        refine (integrable_exp_shear hδ).mono' ?_ (ae_of_all _ fun p => ?_)
        · have hadd : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.2 + p.1) :=
            continuous_pi fun i => ((continuous_apply i).comp continuous_snd).add ((continuous_apply i).comp continuous_fst)
          have hc : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => Function.uncurry K (p.2 + p.1, p.1)) :=
            hK_cont.comp (hadd.prodMk continuous_fst)
          exact hc.aestronglyMeasurable
        · simp only [K]
          rw [add_sub_cancel_right, Real.norm_eq_abs, abs_mul (f p.2 * _), abs_mul (f p.2),
            abs_of_pos (Real.exp_pos _), exp_shear_split δ p.2 p.1,
            Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_sub_cancel_right]]
          exact mul_le_of_le_one_left (by positivity) (hfcos_le1 p.2)
      rw [integral_integral_swap hK_int]
      simp_rw [fun y => (integral_add_right_eq_self (μ := volume) (fun x => K x y) y).symm]
      rw [integral_integral_swap hK_shift_int]
      have hinner_u : ∀ u : Fin d → ℝ,
          ∫ y : Fin d → ℝ, K (u + y) y =
            (∫ v : Fin d → ℝ, Real.exp (-(2 * δ) * euclidNormSq v)) *
            (f u * Real.cos (∑ i, u i * ξ i) * Real.exp (-(δ / 2) * euclidNormSq u)) := fun u => by
        rw [show (fun y : Fin d → ℝ => K (u + y) y) =
            fun y => Real.exp (-(2 * δ) * euclidNormSq (y + (1 / 2 : ℝ) • u)) *
              (f u * Real.cos (∑ i, u i * ξ i) * Real.exp (-(δ / 2) * euclidNormSq u)) from funext fun y => by
            simp only [K, add_sub_cancel_right, Pi.add_apply]; rw [exp_shear_split δ u y]; ac_rfl,
          integral_mul_const, integral_add_right_eq_self (μ := volume)
            (fun v : Fin d → ℝ => Real.exp (-(2 * δ) * euclidNormSq v)) ((1 / 2 : ℝ) • u)]
      simp_rw [hinner_u]; rw [integral_const_mul]
    rw [hshear] at hI_nonneg
    have hpos : 0 < ∫ v : Fin d → ℝ, Real.exp (-(2 * δ) * euclidNormSq v) := by
      change 0 < ∫ v : Fin d → ℝ, Real.exp (-(2 * δ) * ∑ i, v i ^ 2)
      rw [integral_pi_exp_neg_mul_sq (by positivity)]; positivity
    exact nonneg_of_mul_nonneg_right hI_nonneg hpos
  have hlim : Tendsto (fun n : ℕ => ∫ u : Fin d → ℝ,
      f u * Real.cos (∑ i, u i * ξ i) * Real.exp (-((1 / ((n : ℝ) + 1)) / 2) * euclidNormSq u))
      atTop (nhds (∫ u : Fin d → ℝ, f u * Real.cos (∑ i, u i * ξ i))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => Real.exp (-ε * euclidNormSq u))
      (Eventually.of_forall fun n => ((hf_cont.mul (by fun_prop)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_euclidNormSq d)))).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul (f u * _), abs_mul (f u), abs_of_pos (Real.exp_pos _)]
        have h1 : |f u| * |Real.cos (∑ i, u i * ξ i)| ≤ Real.exp (-ε * euclidNormSq u) :=
          le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (hf_le u)
        exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (euclidNormSq_nonneg u)))))
      (integrable_pi_exp_neg_mul_sq hε) ?_
    filter_upwards with u
    have he : Tendsto (fun n : ℕ => Real.exp (-((1 / ((n : ℝ) + 1)) / 2) * euclidNormSq u)) atTop (nhds 1) := by
      simpa [div_eq_mul_inv, neg_mul, mul_assoc] using tendsto_exp_neg_div_succ ((2 : ℝ)⁻¹ * euclidNormSq u)
    simpa using he.const_mul (f u * Real.cos (∑ i, u i * ξ i))
  exact ge_of_tendsto' hlim (fun n => hstep_delta (1 / ((n : ℝ) + 1)) (by positivity))

private lemma fourier_mollified_inner_xi {d : ℕ} {η : ℝ} (hη : 0 < η) (x y : Fin d → ℝ) :
    (2 * Real.pi)⁻¹ ^ d * ∫ ξ : Fin d → ℝ, Real.exp (-η * euclidNormSq ξ) *
        (Real.cos (∑ i, y i * ξ i) * Real.cos (∑ i, x i * ξ i)) =
    (1 / 2 : ℝ) * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq (y - x) / (4 * η))) +
    (1 / 2 : ℝ) * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq (y + x) / (4 * η))) := by
  have hsqrt4 : Real.sqrt (4 * Real.pi * η) = 2 * Real.sqrt Real.pi * Real.sqrt η := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hprod_cos : ∀ ξ : Fin d → ℝ,
      Real.exp (-η * euclidNormSq ξ) * (Real.cos (∑ i, y i * ξ i) * Real.cos (∑ i, x i * ξ i)) =
      (1 / 2 : ℝ) * (Real.exp (-η * euclidNormSq ξ) * Real.cos (∑ i, (y i - x i) * ξ i)) +
      (1 / 2 : ℝ) * (Real.exp (-η * euclidNormSq ξ) * Real.cos (∑ i, (y i + x i) * ξ i)) := fun ξ => by
    have hsub : ∑ i : Fin d, (y i - x i) * ξ i = (∑ i, y i * ξ i) - (∑ i, x i * ξ i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
    have hadd : ∑ i : Fin d, (y i + x i) * ξ i = (∑ i, y i * ξ i) + (∑ i, x i * ξ i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
    rw [hsub, hadd, Real.cos_sub, Real.cos_add, ← mul_add, ← mul_add, add_add_sub_cancel,
      ← two_mul, mul_left_comm (1 / 2 : ℝ) (Real.exp _), ← mul_assoc (1 / 2 : ℝ) 2]; norm_num
  have hi_cos : ∀ v : Fin d → ℝ, Integrable (fun ξ : Fin d → ℝ => Real.exp (-η * euclidNormSq ξ) * Real.cos (∑ i, v i * ξ i)) volume :=
    fun v => (integrable_pi_exp_neg_mul_sq hη).mono' (by fun_prop) (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
  simp_rw [hprod_cos]
  rw [integral_add ((hi_cos (fun i => y i - x i)).const_mul _) ((hi_cos (fun i => y i + x i)).const_mul _),
    integral_const_mul, integral_const_mul]
  have hgi1 : ∫ ξ : Fin d → ℝ, Real.exp (-η * euclidNormSq ξ) * Real.cos (∑ i, (y i - x i) * ξ i) =
      (Real.sqrt (Real.pi / η)) ^ d * Real.exp (-euclidNormSq (y - x) / (4 * η)) := by
    simpa [euclidNormSq] using (integral_pi_exp_neg_mul_sq_mul_cos_and_sin hη (fun i => y i - x i)).1
  have hgi2 : ∫ ξ : Fin d → ℝ, Real.exp (-η * euclidNormSq ξ) * Real.cos (∑ i, (y i + x i) * ξ i) =
      (Real.sqrt (Real.pi / η)) ^ d * Real.exp (-euclidNormSq (y + x) / (4 * η)) := by
    simpa [euclidNormSq] using (integral_pi_exp_neg_mul_sq_mul_cos_and_sin hη (fun i => y i + x i)).1
  rw [hgi1, hgi2]
  have hsr : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / η) = (Real.sqrt (4 * Real.pi * η))⁻¹ := by
    rw [hsqrt4, Real.sqrt_div Real.pi_pos.le η, div_eq_mul_inv]
    nth_rw 1 [(Real.mul_self_sqrt Real.pi_pos.le).symm]
    rw [mul_inv, mul_inv, mul_inv, mul_inv,
      show (2 : ℝ)⁻¹ * ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹) * (Real.sqrt Real.pi * (Real.sqrt η)⁻¹) =
        (2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹ * (Real.sqrt η)⁻¹ * ((Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi) by ac_rfl,
      inv_mul_cancel₀ hspi, mul_one]
  have hpow : (2 * Real.pi)⁻¹ ^ d * Real.sqrt (Real.pi / η) ^ d = (Real.sqrt (4 * Real.pi * η))⁻¹ ^ d := by
    rw [← mul_pow, hsr]
  rw [mul_add]; congr 1 <;> (rw [mul_left_comm _ (1 / 2 : ℝ), ← mul_assoc _ (Real.sqrt _ ^ d), hpow])

private lemma fourier_mollified_gauss_scale {d : ℕ} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_le : ∀ u, |f u| ≤ Real.exp (-ε * euclidNormSq u))
    (w : Fin d → ℝ) :
    ∫ y : Fin d → ℝ, f y * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq (y - w) / (4 * η))) =
    ∫ z : Fin d → ℝ, f (w + (2 * Real.sqrt η) • z) * ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z)) := by
  have hsqrt4 : Real.sqrt (4 * Real.pi * η) = 2 * Real.sqrt Real.pi * Real.sqrt η := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hsη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  rw [← integral_add_left_eq_self (μ := volume) (fun y =>
    f y * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq (y - w) / (4 * η)))) w]
  have hrew : (fun u : Fin d → ℝ =>
      f (w + u) * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq (w + u - w) / (4 * η)))) =
      fun u => f (w + u) * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq u / (4 * η))) := by
    ext u; rw [add_sub_cancel_left]
  rw [hrew]
  let c : ℝ := 2 * Real.sqrt η
  have hcont_h : Continuous (fun u : Fin d → ℝ =>
      f (w + u) * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq u / (4 * η)))) :=
    (hf_cont.comp (continuous_const.add continuous_id)).mul
      (continuous_const.mul (Real.continuous_exp.comp (((continuous_euclidNormSq d).neg).div_const (4 * η))))
  have hbound_h : ∀ u : Fin d → ℝ,
      |f (w + u) * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq u / (4 * η)))| ≤
      ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d) * Real.exp (-(4 * η)⁻¹ * euclidNormSq u) := fun u => by
    have hpos_g : 0 ≤ (Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq u / (4 * η)) := by positivity
    rw [abs_mul (f (w + u)), abs_of_nonneg hpos_g,
      show -euclidNormSq u / (4 * η) = -(4 * η)⁻¹ * euclidNormSq u by rw [div_eq_mul_inv, neg_mul, neg_mul, mul_comm]]
    exact mul_le_of_le_one_left (by positivity) (le_trans (hf_le _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (euclidNormSq_nonneg _))))
  rw [integral_pi_smul (by positivity : 0 < c) d _ (4 * η)⁻¹ ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d) (by positivity) hcont_h hbound_h,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  have hns : euclidNormSq (c • z) = (4 * η) * euclidNormSq z := by
    unfold euclidNormSq; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply, smul_eq_mul, c]; rw [mul_pow, mul_pow, Real.sq_sqrt hη.le]; norm_num
  have hcoeff : c * (Real.sqrt (4 * Real.pi * η))⁻¹ = (Real.sqrt Real.pi)⁻¹ := by
    simp only [c, hsqrt4, mul_inv]
    rw [show 2 * Real.sqrt η * ((2 : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹ * (Real.sqrt η)⁻¹) =
      (Real.sqrt Real.pi)⁻¹ * (2 * (2 : ℝ)⁻¹) * (Real.sqrt η * (Real.sqrt η)⁻¹) by ac_rfl,
      mul_inv_cancel₀ two_ne_zero, mul_inv_cancel₀ hsη, mul_one, mul_one]
  rw [show -euclidNormSq (c • z) / (4 * η) = -euclidNormSq z by
      rw [hns, neg_div, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hη.ne')],
    ← mul_left_comm, ← mul_assoc ((c : ℝ) ^ d), ← mul_pow, hcoeff]

private lemma fourier_mollified_inversion {d : ℕ} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_le : ∀ u, |f u| ≤ Real.exp (-ε * euclidNormSq u))
    (x : Fin d → ℝ) :
    let ρ : (Fin d → ℝ) → ℝ := fun ξ => (2 * Real.pi)⁻¹ ^ d * ∫ u : Fin d → ℝ, f u * Real.cos (∑ i, u i * ξ i)
    ∫ ξ : Fin d → ℝ, ρ ξ * Real.cos (∑ i, x i * ξ i) * Real.exp (-η * euclidNormSq ξ) =
      (1 / 2 : ℝ) * (∫ z : Fin d → ℝ, f (x + (2 * Real.sqrt η) • z) * ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z))) +
      (1 / 2 : ℝ) * (∫ z : Fin d → ℝ, f (-x + (2 * Real.sqrt η) • z) * ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z))) := by
  intro ρ
  have hint_prod : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      f p.2 * Real.cos (∑ i, p.2 i * p.1 i) * Real.cos (∑ i, x i * p.1 i) * Real.exp (-η * euclidNormSq p.1))
      (volume.prod volume) := by
    have hdom : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        Real.exp (-η * euclidNormSq p.1) * Real.exp (-ε * euclidNormSq p.2)) (volume.prod volume) :=
      (integrable_pi_exp_neg_mul_sq hη).mul_prod (integrable_pi_exp_neg_mul_sq hε)
    refine hdom.mono'
      ((((hf_cont.comp continuous_snd).mul (by fun_prop)).mul (by fun_prop)).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_euclidNormSq d).comp continuous_fst)))).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |f p.2| * |Real.cos (∑ i, p.2 i * p.1 i)| * |Real.cos (∑ i, x i * p.1 i)| ≤
            Real.exp (-ε * euclidNormSq p.2) :=
          le_trans (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
            (le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (hf_le p.2))
        simpa [mul_comm] using mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-η * euclidNormSq p.1)).le)
  have hstep1 : ∫ ξ : Fin d → ℝ, ρ ξ * Real.cos (∑ i, x i * ξ i) * Real.exp (-η * euclidNormSq ξ) =
      (2 * Real.pi)⁻¹ ^ d * ∫ y : Fin d → ℝ, f y *
        (∫ ξ : Fin d → ℝ, Real.exp (-η * euclidNormSq ξ) * (Real.cos (∑ i, y i * ξ i) * Real.cos (∑ i, x i * ξ i))) := by
    rw [show (fun ξ : Fin d → ℝ => ρ ξ * Real.cos (∑ i, x i * ξ i) * Real.exp (-η * euclidNormSq ξ)) =
        fun ξ => (2 * Real.pi)⁻¹ ^ d * ∫ y : Fin d → ℝ,
          f y * Real.cos (∑ i, y i * ξ i) * Real.cos (∑ i, x i * ξ i) * Real.exp (-η * euclidNormSq ξ) from
        funext fun ξ => by simp only [ρ]; rw [integral_mul_const, integral_mul_const]; ac_rfl,
      integral_const_mul, integral_integral_swap hint_prod]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun y => by
      dsimp only; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ξ => by ac_rfl)))
  rw [hstep1, ← integral_const_mul]
  have hsub_rew : ∀ y : Fin d → ℝ,
      (2 * Real.pi)⁻¹ ^ d * (f y * ∫ ξ : Fin d → ℝ, Real.exp (-η * euclidNormSq ξ) *
          (Real.cos (∑ i, y i * ξ i) * Real.cos (∑ i, x i * ξ i))) =
      (1 / 2 : ℝ) * (f y * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq (y - x) / (4 * η)))) +
      (1 / 2 : ℝ) * (f y * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq (y - (-x)) / (4 * η)))) := fun y => by
    rw [sub_neg_eq_add, mul_left_comm _ (f y), fourier_mollified_inner_xi hη x y, mul_add,
      mul_left_comm (f y) (1 / 2 : ℝ), mul_left_comm (f y) (1 / 2 : ℝ)]
  simp_rw [hsub_rew]
  have hint_piece : ∀ w : Fin d → ℝ,
      Integrable (fun y : Fin d → ℝ =>
        (1 / 2 : ℝ) * (f y * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq (y - w) / (4 * η))))) volume := fun w =>
    ((integrable_pi_exp_neg_mul_sq hε).const_mul ((1 / 2 : ℝ) * (Real.sqrt (4 * Real.pi * η))⁻¹ ^ d)).mono'
      (continuous_const.mul (hf_cont.mul (continuous_const.mul
        (Real.continuous_exp.comp (((continuous_euclidNormSq d).comp (continuous_id.sub continuous_const)).neg.div_const (4 * η)))))).aestronglyMeasurable
      (ae_of_all _ fun y => by
        have hpos_g : 0 ≤ (Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq (y - w) / (4 * η)) := by positivity
        rw [Real.norm_eq_abs, abs_mul (1 / 2 : ℝ), abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_mul (f y), abs_of_nonneg hpos_g]
        have hexp_le : Real.exp (-euclidNormSq (y - w) / (4 * η)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (euclidNormSq_nonneg _)) (by positivity))
        have hmul1 : |f y| * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * Real.exp (-euclidNormSq (y - w) / (4 * η))) ≤
            Real.exp (-ε * euclidNormSq y) * ((Real.sqrt (4 * Real.pi * η))⁻¹ ^ d * 1) :=
          mul_le_mul (hf_le y) (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity) (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_left hmul1 (by positivity)).trans_eq (by unfold euclidNormSq; rw [mul_one]; ac_rfl))
  rw [integral_add (hint_piece x) (hint_piece (-x)), integral_const_mul, integral_const_mul,
    fourier_mollified_gauss_scale hε hη hf_cont hf_le x, fourier_mollified_gauss_scale hε hη hf_cont hf_le (-x)]

private lemma fourier_mollified_rhs_tendsto {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_le : ∀ u, |f u| ≤ Real.exp (-ε * euclidNormSq u))
    (w : Fin d → ℝ) :
    Tendsto (fun n : ℕ => ∫ z : Fin d → ℝ,
      f (w + (2 * Real.sqrt (1 / ((n : ℝ) + 1))) • z) * ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z)))
    atTop (nhds (f w)) := by
  have hnorm_one : ∫ z : Fin d → ℝ, f w * ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z)) = f w := by
    rw [integral_const_mul, integral_const_mul]
    have h1 : ∫ z : Fin d → ℝ, Real.exp (-euclidNormSq z) = (Real.sqrt Real.pi) ^ d := by
      have h := integral_pi_exp_neg_mul_sq (d := d) (a := (1 : ℝ)) zero_lt_one
      have heq : (fun z : Fin d → ℝ => Real.exp (-euclidNormSq z)) =
          fun z => Real.exp (-(1 : ℝ) * ∑ i, z i ^ 2) := by ext z; unfold euclidNormSq; simp
      rw [heq, h, div_one]
    rw [h1, ← mul_pow, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', one_pow, mul_one]
  rw [← hnorm_one]
  have hdom : Integrable (fun z : Fin d → ℝ => (Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z)) volume := by
    have h := (integrable_pi_exp_neg_mul_sq (d := d) (a := (1 : ℝ)) zero_lt_one).const_mul ((Real.sqrt Real.pi)⁻¹ ^ d)
    have heq : (fun z : Fin d → ℝ => (Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z)) =
        fun z => (Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-(1 : ℝ) * ∑ i, z i ^ 2) := by
      ext z; unfold euclidNormSq; simp
    rwa [heq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun z => (Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z)) ?_ ?_ hdom ?_
  · exact Eventually.of_forall fun n =>
      ((hf_cont.comp (continuous_const.add (continuous_id.const_smul (2 * Real.sqrt (1 / ((n : ℝ) + 1)))))).mul
        (continuous_const.mul (Real.continuous_exp.comp (continuous_euclidNormSq d).neg))).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ae_of_all _ fun z => ?_
    have hpos_g : 0 ≤ (Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z) := by positivity
    rw [Real.norm_eq_abs, abs_mul (f _), abs_of_nonneg hpos_g]
    exact mul_le_of_le_one_left hpos_g (le_trans (hf_le _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (euclidNormSq_nonneg _))))
  · filter_upwards with z
    have h0 : Tendsto (fun n : ℕ => 2 * Real.sqrt (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
      simpa [Real.sqrt_zero, mul_zero] using ((Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_succ).const_mul 2
    have hwz : Tendsto (fun n : ℕ => w + (2 * Real.sqrt (1 / ((n : ℝ) + 1))) • z) atTop (nhds w) := by
      simpa [zero_smul, add_zero] using tendsto_const_nhds.add (h0.smul_const z)
    exact (hf_cont.continuousAt.tendsto.comp hwz).mul_const _

private lemma regularized_fourier_inversion {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    let f : (Fin d → ℝ) → ℝ := fun x => τ (Real.sqrt (euclidNormSq x)) * Real.exp (-ε * euclidNormSq x)
    let ρ : (Fin d → ℝ) → ℝ := fun ξ => (2 * Real.pi)⁻¹ ^ d * ∫ x : Fin d → ℝ, f x * Real.cos (∑ i, x i * ξ i)
    (∀ ξ, 0 ≤ ρ ξ) ∧
    Continuous ρ ∧
    Integrable ρ volume ∧
    (∫ ξ : Fin d → ℝ, ρ ξ = 1) ∧
    ∀ x : Fin d → ℝ, ∫ ξ : Fin d → ℝ, ρ ξ * Real.cos (∑ i, x i * ξ i) = f x := by
  intro f ρ
  have ⟨hf_cont, hf_le⟩ := f_reg_cont_and_le hτ (d := d) (ε := ε)
  have hf_even : ∀ x, f (-x) = f x := fun x => by
    simp only [f, euclidNormSq, Pi.neg_apply, neg_sq]
  have hρ_nn : ∀ ξ, 0 ≤ ρ ξ := fun ξ =>
    mul_nonneg (by positivity) (integral_f_reg_cos_nonneg hτ hε ξ)
  have hρ_cont : Continuous ρ := by
    refine continuous_iff_continuousAt.mpr fun ξ₀ => (Tendsto.const_mul ((2 * Real.pi)⁻¹ ^ d) ?_)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x => Real.exp (-ε * euclidNormSq x)) ?_ ?_ (integrable_pi_exp_neg_mul_sq hε) ?_
    · exact Eventually.of_forall fun ξ => (hf_cont.mul (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (hf_le x)
    · filter_upwards with x
      have hc : Continuous (fun ξ : Fin d → ℝ => f x * Real.cos (∑ i, x i * ξ i)) := by fun_prop
      exact hc.continuousAt
  have hmoll : ∀ (η : ℝ), 0 < η → ∀ x : Fin d → ℝ,
      ∫ ξ : Fin d → ℝ, ρ ξ * Real.cos (∑ i, x i * ξ i) * Real.exp (-η * euclidNormSq ξ) =
      (1 / 2 : ℝ) * (∫ z : Fin d → ℝ, f (x + (2 * Real.sqrt η) • z) * ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z))) +
      (1 / 2 : ℝ) * (∫ z : Fin d → ℝ, f (-x + (2 * Real.sqrt η) • z) * ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z))) :=
    fun η hη x => fourier_mollified_inversion hε hη hf_cont hf_le x
  have hρ_le_const : ∀ ξ : Fin d → ℝ, ρ ξ ≤ (2 * Real.pi)⁻¹ ^ d * (Real.sqrt (Real.pi / ε)) ^ d := fun ξ => by
    simp only [ρ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_pi_exp_neg_mul_sq hε]
    refine integral_mono ?_ (integrable_pi_exp_neg_mul_sq hε) (fun x => le_trans (le_abs_self _) (by
      rw [abs_mul]; exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (hf_le x)))
    exact (integrable_pi_exp_neg_mul_sq hε).mono' (hf_cont.mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (hf_le x))
  have hrhs_lim : ∀ w : Fin d → ℝ,
      Tendsto (fun n : ℕ => ∫ z : Fin d → ℝ,
        f (w + (2 * Real.sqrt (1 / ((n : ℝ) + 1))) • z) * ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z)))
      atTop (nhds (f w)) := fun w => fourier_mollified_rhs_tendsto hε hf_cont hf_le w
  have hlint_ρ : ∫⁻ ξ : Fin d → ℝ, ENNReal.ofReal (ρ ξ) = 1 := by
    let g : ℕ → (Fin d → ℝ) → ℝ≥0∞ := fun n ξ =>
      ENNReal.ofReal (ρ ξ * Real.exp (-(1 / ((n : ℝ) + 1)) * euclidNormSq ξ))
    have hg_meas : ∀ n, Measurable (g n) := fun n =>
      (hρ_cont.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_euclidNormSq d)))).measurable.ennreal_ofReal
    have hg_mono : Monotone g := fun n m hnm ξ => by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hρ_nn ξ))
      have hle : (1 / ((m : ℝ) + 1)) ≤ (1 / ((n : ℝ) + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
      exact mul_le_mul_of_nonneg_right (neg_le_neg hle) (euclidNormSq_nonneg ξ)
    have hg_sup : ∀ ξ : Fin d → ℝ, ⨆ n : ℕ, g n ξ = ENNReal.ofReal (ρ ξ) := fun ξ => by
      have he : Tendsto (fun n : ℕ => ρ ξ * Real.exp (-(1 / ((n : ℝ) + 1)) * euclidNormSq ξ)) atTop (nhds (ρ ξ)) := by
        simpa using (tendsto_exp_neg_div_succ (euclidNormSq ξ)).const_mul (ρ ξ)
      exact tendsto_nhds_unique (tendsto_atTop_iSup (fun n m hnm => hg_mono hnm ξ))
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp he)
    have heq_lint : ∫⁻ ξ : Fin d → ℝ, ENNReal.ofReal (ρ ξ) = ⨆ n : ℕ, ∫⁻ ξ : Fin d → ℝ, g n ξ := by
      have : (fun ξ => ENNReal.ofReal (ρ ξ)) = fun ξ => ⨆ n, g n ξ := funext fun ξ => (hg_sup ξ).symm
      rw [this, lintegral_iSup hg_meas hg_mono]
    rw [heq_lint]
    have hstep_n : ∀ n : ℕ, ∫⁻ ξ : Fin d → ℝ, g n ξ =
        ENNReal.ofReal (∫ z : Fin d → ℝ,
          f ((0 : Fin d → ℝ) + (2 * Real.sqrt (1 / ((n : ℝ) + 1))) • z) *
            ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z))) := fun n => by
      have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hint_g : Integrable (fun ξ : Fin d → ℝ => ρ ξ * Real.exp (-(1 / ((n : ℝ) + 1)) * euclidNormSq ξ)) volume :=
        ((integrable_pi_exp_neg_mul_sq hη).const_mul ((2 * Real.pi)⁻¹ ^ d * (Real.sqrt (Real.pi / ε)) ^ d)).mono'
          (hρ_cont.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_euclidNormSq d)))).aestronglyMeasurable
          (ae_of_all _ fun ξ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn ξ), abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (hρ_le_const ξ) (Real.exp_pos _).le)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun ξ => mul_nonneg (hρ_nn ξ) (Real.exp_pos _).le)]
      have hm0 := hmoll (1 / ((n : ℝ) + 1)) hη 0
      have hcos0 : ∀ ξ : Fin d → ℝ, Real.cos (∑ i : Fin d, (0 : Fin d → ℝ) i * ξ i) = 1 := fun ξ => by simp [Real.cos_zero]
      simp_rw [hcos0, mul_one, neg_zero] at hm0
      rw [hm0]; congr 1; rw [← add_mul]; norm_num
    have hlim_int : Tendsto (fun n : ℕ => ∫⁻ ξ : Fin d → ℝ, g n ξ) atTop (nhds 1) := by
      simp_rw [hstep_n]
      have hf0 : f 0 = 1 := by
        simp only [f, euclidNormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one, hτ.at_zero]
      simpa [Function.comp_def, hf0] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hrhs_lim 0)
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun n m hnm => lintegral_mono (hg_mono hnm)) hlim_int
  have hρ_int : Integrable ρ volume := by
    refine ⟨hρ_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun ξ : Fin d → ℝ => ‖ρ ξ‖ₑ) = fun ξ => ENNReal.ofReal (ρ ξ) := by
      ext ξ; rw [Real.eNorm_eq_ofReal (hρ_nn ξ)]
    rw [heq, hlint_ρ]; exact ENNReal.one_lt_top
  have hρ_one : ∫ ξ : Fin d → ℝ, ρ ξ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hρ_nn) hρ_cont.aestronglyMeasurable, hlint_ρ, ENNReal.toReal_one]
  refine ⟨hρ_nn, hρ_cont, hρ_int, hρ_one, fun x => ?_⟩
  have hlhs : Tendsto (fun n : ℕ => ∫ ξ : Fin d → ℝ,
      ρ ξ * Real.cos (∑ i, x i * ξ i) * Real.exp (-(1 / ((n : ℝ) + 1)) * euclidNormSq ξ))
      atTop (nhds (∫ ξ : Fin d → ℝ, ρ ξ * Real.cos (∑ i, x i * ξ i))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence ρ ?_ ?_ hρ_int ?_
    · exact Eventually.of_forall fun n =>
        ((hρ_cont.mul (by fun_prop)).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_euclidNormSq d)))).aestronglyMeasurable
    · refine Eventually.of_forall fun n => ae_of_all _ fun ξ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hρ_nn ξ), abs_of_pos (Real.exp_pos _)]
      have h1 : ρ ξ * |Real.cos (∑ i, x i * ξ i)| ≤ ρ ξ :=
        mul_le_of_le_one_right (hρ_nn ξ) (Real.abs_cos_le_one _)
      have h2 : Real.exp (-(1 / ((n : ℝ) + 1)) * euclidNormSq ξ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (euclidNormSq_nonneg ξ))
      exact le_trans (mul_le_of_le_one_right (mul_nonneg (hρ_nn ξ) (abs_nonneg _)) h2) h1
    · filter_upwards with ξ
      simpa using (tendsto_exp_neg_div_succ (euclidNormSq ξ)).const_mul (ρ ξ * Real.cos (∑ i, x i * ξ i))
  have hrhs : Tendsto (fun n : ℕ =>
      (1 / 2 : ℝ) * (∫ z : Fin d → ℝ, f (x + (2 * Real.sqrt (1 / ((n : ℝ) + 1))) • z) *
        ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z))) +
      (1 / 2 : ℝ) * (∫ z : Fin d → ℝ, f (-x + (2 * Real.sqrt (1 / ((n : ℝ) + 1))) • z) *
        ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z))))
      atTop (nhds (f x)) := by
    have hsum := ((hrhs_lim x).const_mul (1 / 2 : ℝ)).add ((hrhs_lim (-x)).const_mul (1 / 2 : ℝ))
    have heq : (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f (-x) = f x := by rw [hf_even x, ← add_mul]; norm_num
    rwa [heq] at hsum
  have hcongr : (fun n : ℕ => ∫ ξ : Fin d → ℝ,
      ρ ξ * Real.cos (∑ i, x i * ξ i) * Real.exp (-(1 / ((n : ℝ) + 1)) * euclidNormSq ξ)) =
      fun n : ℕ =>
        (1 / 2 : ℝ) * (∫ z : Fin d → ℝ, f (x + (2 * Real.sqrt (1 / ((n : ℝ) + 1))) • z) *
          ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z))) +
        (1 / 2 : ℝ) * (∫ z : Fin d → ℝ, f (-x + (2 * Real.sqrt (1 / ((n : ℝ) + 1))) • z) *
          ((Real.sqrt Real.pi)⁻¹ ^ d * Real.exp (-euclidNormSq z))) :=
    funext fun n => hmoll (1 / ((n : ℝ) + 1)) (by positivity) x
  rw [hcongr] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

private lemma prod_stdNormalPDF_eq (d : ℕ) (z : Fin d → ℝ) :
    ∏ i : Fin d, stdNormalPDF (z i) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(1 / 2 : ℝ) * euclidNormSq z) := by
  unfold stdNormalPDF euclidNormSq
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, neg_mul, neg_mul, one_div, mul_comm]

private lemma continuous_prod_stdNormalPDF (d : ℕ) :
    Continuous (fun z : Fin d → ℝ => ∏ i : Fin d, stdNormalPDF (z i)) := by
  have heq : (fun z : Fin d → ℝ => ∏ i : Fin d, stdNormalPDF (z i)) =
      fun z => (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(1 / 2 : ℝ) * euclidNormSq z) :=
    funext (prod_stdNormalPDF_eq d)
  rw [heq]
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_euclidNormSq d)))

private lemma integrable_prod_stdNormalPDF (d : ℕ) :
    Integrable (fun z : Fin d → ℝ => ∏ i : Fin d, stdNormalPDF (z i)) volume := by
  have heq : (fun z : Fin d → ℝ => ∏ i : Fin d, stdNormalPDF (z i)) =
      fun z => (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(1 / 2 : ℝ) * euclidNormSq z) :=
    funext (prod_stdNormalPDF_eq d)
  rw [heq]
  exact (integrable_pi_exp_neg_mul_sq (a := (1 / 2 : ℝ)) (by positivity)).const_mul _

private lemma integrable_stdNormalPDF_mul_sq_sub_one_sq :
    Integrable (fun t : ℝ => stdNormalPDF t * (t ^ 2 - 1) ^ 2) volume := by
  refine ((integrable_exp_neg_mul_sq (a := (1 / 4 : ℝ)) (by positivity)).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹ * 33)).mono'
    (continuous_stdNormalPDF.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPDF_pos t), abs_of_nonneg (sq_nonneg _)]
  unfold stdNormalPDF
  have hexp_split : Real.exp (-t ^ 2 / 2) = Real.exp (-(1 / 4 : ℝ) * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; rw [← add_mul, div_eq_mul_inv, neg_mul, mul_comm]; norm_num
  have h2 : ((1 / 4 : ℝ) * t ^ 2) ^ 2 / 2 ≤ Real.exp ((1 / 4 : ℝ) * t ^ 2) := by
    have h3 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) * t ^ 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, zero_add] at h3
    norm_num [Nat.factorial] at h3
    exact le_trans (le_add_of_nonneg_left (by positivity)) h3
  have hpoly : (t ^ 2 - 1) ^ 2 ≤ 33 * Real.exp ((1 / 4 : ℝ) * t ^ 2) :=
    calc (t ^ 2 - 1) ^ 2 = (t ^ 2) ^ 2 - 2 * t ^ 2 + 1 := by rw [sub_sq, mul_one, one_pow]
      _ ≤ 32 * (((1 / 4 : ℝ) * t ^ 2) ^ 2 / 2) + 1 := by
          refine add_le_add (le_trans (sub_le_self _ (by positivity)) ?_) le_rfl
          rw [mul_pow, ← mul_div_assoc, ← mul_assoc]; norm_num
      _ ≤ 32 * Real.exp ((1 / 4 : ℝ) * t ^ 2) + 1 * Real.exp ((1 / 4 : ℝ) * t ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num))
            (by rw [one_mul]; exact Real.one_le_exp (by positivity))
      _ = 33 * Real.exp ((1 / 4 : ℝ) * t ^ 2) := by rw [← add_mul]; norm_num
  have hmul : Real.exp (-(1 / 4 : ℝ) * t ^ 2) * (t ^ 2 - 1) ^ 2 ≤ 33 := by
    refine (mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; simp
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) * (t ^ 2 - 1) ^ 2
      = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * t ^ 2) *
          (Real.exp (-(1 / 4 : ℝ) * t ^ 2) * (t ^ 2 - 1) ^ 2) := by rw [hexp_split]; ac_rfl
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 33 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
        exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq (by ac_rfl)

private lemma integral_stdNormalPDF_mul_sq_sub_one :
    ∫ t : ℝ, stdNormalPDF t * (t ^ 2 - 1) = 0 := by
  have hgm := gaussianMeasure_mean_and_var (m := 0) (v := 1) zero_le_one
  have hpdf : ∀ t : ℝ, gaussianPDF 0 1 t = stdNormalPDF t := fun t => by simp [gaussianPDF, stdNormalPDF]
  have hwd : Measurable (fun t : ℝ => ENNReal.ofReal (gaussianPDF 0 1 t)) :=
    (continuous_gaussianPDF 0 1).measurable.ennreal_ofReal
  have hsq : ∫ t : ℝ, stdNormalPDF t * t ^ 2 = 1 := by
    have h1 : ∫ t : ℝ, t ^ 2 ∂gaussianMeasure 0 1 = 1 := by simpa [sub_zero] using hgm.2.2.2
    unfold gaussianMeasure at h1; simp only [zero_lt_one, ↓reduceIte] at h1
    rw [integral_withDensity_eq_integral_toReal_smul hwd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    exact (integral_congr_ae (ae_of_all _ fun t => by
      rw [ENNReal.toReal_ofReal (gaussianPDF_pos zero_lt_one t).le, smul_eq_mul, hpdf t])).symm.trans h1
  have hint_sq : Integrable (fun t : ℝ => stdNormalPDF t * t ^ 2) volume := by
    have h2 := hgm.2.1; unfold gaussianMeasure at h2; simp only [zero_lt_one, ↓reduceIte] at h2
    rw [integrable_withDensity_iff hwd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h2
    exact h2.congr (ae_of_all _ fun t => by dsimp only; rw [ENNReal.toReal_ofReal (gaussianPDF_pos zero_lt_one t).le, hpdf t, mul_comm])
  have hrew : (fun t : ℝ => stdNormalPDF t * (t ^ 2 - 1)) = fun t => stdNormalPDF t * t ^ 2 - stdNormalPDF t :=
    funext fun t => by rw [mul_sub, mul_one]
  rw [hrew, integral_sub hint_sq integrable_stdNormalPDF, hsq, integral_stdNormalPDF, sub_self]

private lemma integrable_stdNormalPDF_mul_sq_sub_one :
    Integrable (fun t : ℝ => stdNormalPDF t * (t ^ 2 - 1)) volume := by
  refine (integrable_stdNormalPDF_mul_sq_sub_one_sq.add integrable_stdNormalPDF).mono'
    (continuous_stdNormalPDF.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPDF_pos t)]
  have h1 : |t ^ 2 - 1| ≤ (t ^ 2 - 1) ^ 2 + 1 := by
    rcases le_or_gt 1 |t ^ 2 - 1| with h | h
    · exact le_add_of_le_of_nonneg (by rw [← sq_abs (t ^ 2 - 1)]; exact le_self_pow₀ h two_ne_zero) zero_le_one
    · exact le_add_of_nonneg_of_le (sq_nonneg _) h.le
  exact (mul_le_mul_of_nonneg_left h1 (stdNormalPDF_pos t).le).trans_eq (by rw [mul_add, mul_one]; rfl)

private lemma integral_prod_stdNormalPDF_avg_sq (n : ℕ) :
    Integrable (fun z : Fin (n + 1) → ℝ =>
      (∏ i, stdNormalPDF (z i)) * (euclidNormSq z / ((n : ℝ) + 1) - 1) ^ 2) volume ∧
    ∫ z : Fin (n + 1) → ℝ, (∏ i, stdNormalPDF (z i)) * (euclidNormSq z / ((n : ℝ) + 1) - 1) ^ 2 =
      (∫ t : ℝ, stdNormalPDF t * (t ^ 2 - 1) ^ 2) / ((n : ℝ) + 1) := by
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrew : (fun z : Fin (n + 1) → ℝ => (∏ i, stdNormalPDF (z i)) * (euclidNormSq z / ((n : ℝ) + 1) - 1) ^ 2) =
      fun z => (((n : ℝ) + 1) ^ 2)⁻¹ * ((∏ i, stdNormalPDF (z i)) * (∑ i : Fin (n + 1), (z i ^ 2 - 1)) ^ 2) := by
    ext z
    have hsub : euclidNormSq z / ((n : ℝ) + 1) - 1 = ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), (z i ^ 2 - 1) := by
      unfold euclidNormSq
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one, mul_sub, inv_mul_cancel₀ hd.ne', div_eq_inv_mul]
    rw [hsub, mul_pow, inv_pow, mul_left_comm]
  have hpi := integral_pi_prod_sum_sq (μ := volume) (n + 1) (p := stdNormalPDF) (z := fun t => t ^ 2 - 1)
    integrable_stdNormalPDF integral_stdNormalPDF integrable_stdNormalPDF_mul_sq_sub_one
    integral_stdNormalPDF_mul_sq_sub_one integrable_stdNormalPDF_mul_sq_sub_one_sq
  rw [hrew]
  refine ⟨hpi.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  change (((n : ℝ) + 1) ^ 2)⁻¹ * ∫ z : Fin (n + 1) → ℝ, _ ∂(Measure.pi fun _ => volume) = _
  rw [hpi.2, Nat.cast_add, Nat.cast_one, sq, mul_inv, ← mul_assoc, mul_assoc _ _ ((n : ℝ) + 1),
    inv_mul_cancel₀ hd.ne', mul_one, div_eq_inv_mul]

private lemma schoenberg_approx_gauss_id {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    let d := n + 1
    let ρ : (Fin d → ℝ) → ℝ := fun ξ =>
      (2 * Real.pi)⁻¹ ^ d * ∫ x : Fin d → ℝ,
        (τ (Real.sqrt (euclidNormSq x)) * Real.exp (-(1 / ((n : ℝ) + 1)) * euclidNormSq x)) *
          Real.cos (∑ i, x i * ξ i)
    let g : (Fin d → ℝ) → ℝ := fun ξ => euclidNormSq ξ / (2 * ((n : ℝ) + 1))
    ∫ s, Real.exp (-s * r ^ 2) ∂((volume.withDensity (fun ξ => ENNReal.ofReal (ρ ξ))).map g) =
      ∫ z : Fin d → ℝ, (∏ i, stdNormalPDF (z i)) *
        (τ (r * Real.sqrt (euclidNormSq z / ((n : ℝ) + 1))) *
          Real.exp (-(r ^ 2 / ((n : ℝ) + 1)) * (euclidNormSq z / ((n : ℝ) + 1)))) := by
  intro d ρ g
  have hinv := regularized_fourier_inversion hτ (d := d) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let σ : ℝ := r / Real.sqrt ((n : ℝ) + 1)
  have hσ_sq : σ ^ 2 = r ^ 2 / ((n : ℝ) + 1) := by simp only [σ, div_pow, Real.sq_sqrt hd.le]
  have hg_cont : Continuous g := (continuous_euclidNormSq d).div_const _
  have hstep1 : ∫ s, Real.exp (-s * r ^ 2) ∂((volume.withDensity (fun ξ => ENNReal.ofReal (ρ ξ))).map g) =
      ∫ ξ : Fin d → ℝ, ρ ξ * Real.exp (-g ξ * r ^ 2) := by
    have hcont_exp : Continuous (fun s : ℝ => Real.exp (-s * r ^ 2)) := by fun_prop
    rw [integral_map hg_cont.measurable.aemeasurable hcont_exp.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hinv.2.1.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; rw [ENNReal.toReal_ofReal (hinv.1 ξ), smul_eq_mul])
  have hchar : ∀ ξ : Fin d → ℝ,
      Real.exp (-g ξ * r ^ 2) =
        ∫ z : Fin d → ℝ, (∏ i, stdNormalPDF (z i)) * Real.cos (∑ i, (σ * z i) * ξ i) := fun ξ => by
    have hrew : (fun z : Fin d → ℝ => (∏ i, stdNormalPDF (z i)) * Real.cos (∑ i, (σ * z i) * ξ i)) =
        fun z => (Real.sqrt (2 * Real.pi))⁻¹ ^ d *
          (Real.exp (-(1 / 2 : ℝ) * ∑ i, z i ^ 2) * Real.cos (∑ i, (σ * ξ i) * z i)) := by
      ext z; rw [prod_stdNormalPDF_eq d z]
      have hdot : ∑ i : Fin d, (σ * z i) * ξ i = ∑ i, (σ * ξ i) * z i :=
        Finset.sum_congr rfl fun i _ => by ac_rfl
      rw [hdot, mul_assoc]; rfl
    rw [hrew, integral_const_mul,
      (integral_pi_exp_neg_mul_sq_mul_cos_and_sin (d := d) (a := (1 / 2 : ℝ)) (by positivity) (fun i => σ * ξ i)).1]
    have hsr : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by rw [one_div, div_inv_eq_mul, mul_comm]
    rw [hsr, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_pow, one_mul]
    congr 1
    have hsum : ∑ i : Fin d, (σ * ξ i) ^ 2 = σ ^ 2 * euclidNormSq ξ := by
      unfold euclidNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by exact mul_pow _ _ _
    rw [hsum, hσ_sq]; simp only [g]
    rw [show (4 : ℝ) * (1 / 2) = 2 by norm_num, neg_div, neg_mul]
    congr 1
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ac_rfl
  have hfub_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      ρ p.1 * ((∏ i, stdNormalPDF (p.2 i)) * Real.cos (∑ i, (σ * p.2 i) * p.1 i)))
      (volume.prod volume) := by
    have hdom := hinv.2.2.1.mul_prod (integrable_prod_stdNormalPDF d)
    have hc : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        ρ p.1 * ((∏ i, stdNormalPDF (p.2 i)) * Real.cos (∑ i, (σ * p.2 i) * p.1 i))) :=
      (hinv.2.1.comp continuous_fst).mul (((continuous_prod_stdNormalPDF d).comp continuous_snd).mul (by fun_prop))
    refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul (ρ p.1), abs_mul (∏ i, stdNormalPDF (p.2 i)),
      abs_of_nonneg (hinv.1 p.1), abs_of_nonneg (Finset.prod_nonneg fun i _ => (stdNormalPDF_pos _).le)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => (stdNormalPDF_pos _).le)
      (Real.abs_cos_le_one _)) (hinv.1 p.1)
  rw [hstep1]
  simp_rw [hchar, ← integral_const_mul]
  rw [integral_integral_swap hfub_int]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  have hpull : ∫ ξ : Fin d → ℝ, ρ ξ * ((∏ i, stdNormalPDF (z i)) * Real.cos (∑ i, (σ * z i) * ξ i)) =
      (∏ i, stdNormalPDF (z i)) * ∫ ξ : Fin d → ℝ, ρ ξ * Real.cos (∑ i, (σ * z i) * ξ i) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ξ => by ac_rfl)
  rw [hpull, hinv.2.2.2.2 (fun i => σ * z i)]
  dsimp only
  congr 1
  have hns : euclidNormSq (fun i => σ * z i) = r ^ 2 * (euclidNormSq z / ((n : ℝ) + 1)) := by
    unfold euclidNormSq
    have : ∑ i : Fin d, (σ * z i) ^ 2 = σ ^ 2 * ∑ i : Fin d, (z i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by exact mul_pow _ _ _
    rw [this, hσ_sq, div_mul_eq_mul_div, mul_div_assoc]
  have hsqrt : Real.sqrt (euclidNormSq (fun i => σ * z i)) = r * Real.sqrt (euclidNormSq z / ((n : ℝ) + 1)) := by
    rw [hns, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hexp : -(1 / ((n : ℝ) + 1)) * euclidNormSq (fun i => σ * z i) =
      -(r ^ 2 / ((n : ℝ) + 1)) * (euclidNormSq z / ((n : ℝ) + 1)) := by
    rw [hns, neg_mul, neg_mul, ← mul_assoc, one_div_mul_eq_div]
  rw [hsqrt, hexp]

private lemma schoenberg_approx_measures {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ) :
    ∃ ν_seq : ℕ → Measure ℝ,
      (∀ n, IsProbabilityMeasure (ν_seq n)) ∧
      (∀ n, ν_seq n (Set.Iio 0) = 0) ∧
      ∀ r : ℝ, 0 < r → Tendsto (fun n => ∫ s, Real.exp (-s * r ^ 2) ∂(ν_seq n)) atTop (nhds (τ r)) := by
  let ρ_seq : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ := fun n ξ =>
    (2 * Real.pi)⁻¹ ^ (n + 1) * ∫ x : Fin (n + 1) → ℝ,
      (τ (Real.sqrt (euclidNormSq x)) * Real.exp (-(1 / ((n : ℝ) + 1)) * euclidNormSq x)) *
        Real.cos (∑ i, x i * ξ i)
  let μ_seq : ∀ n : ℕ, Measure (Fin (n + 1) → ℝ) := fun n =>
    volume.withDensity (fun ξ => ENNReal.ofReal (ρ_seq n ξ))
  let g_seq : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ := fun n ξ => euclidNormSq ξ / (2 * ((n : ℝ) + 1))
  let ν_seq : ℕ → Measure ℝ := fun n => (μ_seq n).map (g_seq n)
  have hinv : ∀ n : ℕ,
      (∀ ξ, 0 ≤ ρ_seq n ξ) ∧ Continuous (ρ_seq n) ∧ Integrable (ρ_seq n) volume ∧
      (∫ ξ, ρ_seq n ξ = 1) ∧
      ∀ x : Fin (n + 1) → ℝ, ∫ ξ, ρ_seq n ξ * Real.cos (∑ i, x i * ξ i) =
        τ (Real.sqrt (euclidNormSq x)) * Real.exp (-(1 / ((n : ℝ) + 1)) * euclidNormSq x) :=
    fun n => regularized_fourier_inversion hτ (d := n + 1) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hμ_prob : ∀ n, IsProbabilityMeasure (μ_seq n) := fun n => ⟨by
    simp only [μ_seq]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hinv n).2.2.1 (ae_of_all _ (hinv n).1),
      (hinv n).2.2.2.1, ENNReal.ofReal_one]⟩
  have hg_cont : ∀ n, Continuous (g_seq n) := fun n => (continuous_euclidNormSq (n + 1)).div_const _
  have hν_prob : ∀ n, IsProbabilityMeasure (ν_seq n) := fun n => ⟨by
    have := hμ_prob n; simp only [ν_seq]
    rw [Measure.map_apply (hg_cont n).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_neg : ∀ n, ν_seq n (Set.Iio 0) = 0 := fun n => by
    simp only [ν_seq]
    rw [Measure.map_apply (hg_cont n).measurable measurableSet_Iio]
    have hemp : g_seq n ⁻¹' Set.Iio 0 = ∅ := by
      ext ξ; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt, g_seq]
      exact div_nonneg (euclidNormSq_nonneg ξ) (by positivity)
    rw [hemp, measure_empty]
  refine ⟨ν_seq, hν_prob, hν_neg, fun r hr => ?_⟩
  have hgauss_id : ∀ n : ℕ,
      ∫ s, Real.exp (-s * r ^ 2) ∂(ν_seq n) =
        ∫ z : Fin (n + 1) → ℝ, (∏ i, stdNormalPDF (z i)) *
          (τ (r * Real.sqrt (euclidNormSq z / ((n : ℝ) + 1))) *
            Real.exp (-(r ^ 2 / ((n : ℝ) + 1)) * (euclidNormSq z / ((n : ℝ) + 1)))) :=
    fun n => schoenberg_approx_gauss_id hτ n hr
  simp_rw [hgauss_id]
  let M4 : ℝ := ∫ t : ℝ, stdNormalPDF t * (t ^ 2 - 1) ^ 2
  have hM4_nn : 0 ≤ M4 := integral_nonneg fun t => mul_nonneg (stdNormalPDF_pos t).le (sq_nonneg _)
  have hvar_avg : ∀ n : ℕ,
      ∫ z : Fin (n + 1) → ℝ, (∏ i, stdNormalPDF (z i)) * (euclidNormSq z / ((n : ℝ) + 1) - 1) ^ 2 =
        M4 / ((n : ℝ) + 1) := fun n => (integral_prod_stdNormalPDF_avg_sq n).2
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcont_t : ContinuousAt (fun t : ℝ => τ (r * Real.sqrt t)) 1 := by
    have hcont_at : ContinuousAt τ (r * Real.sqrt 1) :=
      hτ.continuousOn.continuousAt (Ici_mem_nhds (by simpa using hr))
    exact ContinuousAt.comp (g := τ) (f := fun t : ℝ => r * Real.sqrt t) hcont_at
      (Continuous.continuousAt (continuous_const.mul Real.continuous_sqrt))
  rw [Metric.continuousAt_iff] at hcont_t
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont_t (η / 3) (by positivity)
  let δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by (refine half_lt_self ?_; assumption))
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (9 * r ^ 2 / (2 * η))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (6 * M4 / (η * δ ^ 2))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  let d := n + 1
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : 9 * r ^ 2 / (2 * η) < (n : ℝ) + 1 := lt_of_lt_of_le hN₁ (by
    exact_mod_cast le_trans (le_max_left N₁ N₂) (le_trans hn (Nat.le_succ n)))
  have hn2 : 6 * M4 / (η * δ ^ 2) < (n : ℝ) + 1 := lt_of_lt_of_le hN₂ (by
    exact_mod_cast le_trans (le_max_right N₁ N₂) (le_trans hn (Nat.le_succ n)))
  have hprod_one : ∫ z : Fin d → ℝ, (∏ i : Fin d, stdNormalPDF (z i)) = 1 := by
    change ∫ z : Fin d → ℝ, ∏ i : Fin d, stdNormalPDF (z i) ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) = 1
    rw [MeasureTheory.integral_fintype_prod_eq_prod]; simp [integral_stdNormalPDF]
  have hprod_int : Integrable (fun z : Fin d → ℝ => ∏ i : Fin d, stdNormalPDF (z i)) volume :=
    integrable_prod_stdNormalPDF d
  let φ : (Fin d → ℝ) → ℝ := fun z =>
    τ (r * Real.sqrt (euclidNormSq z / ((n : ℝ) + 1))) *
      Real.exp (-(r ^ 2 / ((n : ℝ) + 1)) * (euclidNormSq z / ((n : ℝ) + 1)))
  have hφ_le1 : ∀ z : Fin d → ℝ, |φ z| ≤ 1 := fun z => by
    have hexp_le : Real.exp (-(r ^ 2 / ((n : ℝ) + 1)) * (euclidNormSq z / ((n : ℝ) + 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (div_nonneg (euclidNormSq_nonneg z) hd.le))
    simp only [φ]
    rw [abs_mul, abs_of_pos (hτ.pos _ (by positivity)), abs_of_pos (Real.exp_pos _)]
    exact le_trans (mul_le_mul (hτ.le_one (by positivity)) hexp_le (Real.exp_pos _).le zero_le_one) (one_mul 1).le
  have hφ_int : Integrable (fun z : Fin d → ℝ => (∏ i, stdNormalPDF (z i)) * φ z) volume := by
    refine hprod_int.mono' ?_ (ae_of_all _ fun z => ?_)
    · have hcφ : Continuous φ :=
        (hτ.continuousOn.comp_continuous (continuous_const.mul (Real.continuous_sqrt.comp
          ((continuous_euclidNormSq d).div_const _)))
          (fun z => Set.mem_Ici.mpr (mul_nonneg hr.le (Real.sqrt_nonneg _)))).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_euclidNormSq d).div_const _)))
      exact ((continuous_prod_stdNormalPDF d).mul hcφ).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => (stdNormalPDF_pos _).le)]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => (stdNormalPDF_pos _).le) (hφ_le1 z)
  have hpt : ∀ z : Fin d → ℝ,
      |φ z - τ r| ≤ 2 * η / 3 + (2 / δ ^ 2) * (euclidNormSq z / ((n : ℝ) + 1) - 1) ^ 2 := fun z => by
    let s := euclidNormSq z / ((n : ℝ) + 1)
    by_cases hs : |s - 1| ≤ δ
    · have hdist : dist s 1 < δ₀ := lt_of_le_of_lt (by simpa [Real.dist_eq] using hs) hδ_lt
      have hτ_close : |τ (r * Real.sqrt s) - τ r| < η / 3 := by
        simpa [Real.dist_eq, Real.sqrt_one, mul_one] using hδ₀ hdist
      have hs_le : s ≤ 3 / 2 := by
        have h1 := add_le_add (abs_le.mp hs).2 (le_rfl : (1 : ℝ) ≤ 1)
        rw [sub_add_cancel] at h1
        exact le_trans h1 ((add_le_add hδ_half (le_rfl : (1 : ℝ) ≤ 1)).trans_eq (by norm_num))
      have hs_nn : 0 ≤ s := div_nonneg (euclidNormSq_nonneg z) hd.le
      have hexp_gap : 1 - Real.exp (-(r ^ 2 / ((n : ℝ) + 1)) * s) < η / 3 := by
        have h1 := one_sub_le_exp_neg (x := (r ^ 2 / ((n : ℝ) + 1)) * s) (by positivity)
        rw [show -((r ^ 2 / ((n : ℝ) + 1)) * s) = -(r ^ 2 / ((n : ℝ) + 1)) * s by rw [neg_mul]] at h1
        have h2 : (r ^ 2 / ((n : ℝ) + 1)) * s ≤ (r ^ 2 / ((n : ℝ) + 1)) * (3 / 2) :=
          mul_le_mul_of_nonneg_left hs_le (by positivity)
        have h3 : (r ^ 2 / ((n : ℝ) + 1)) * (3 / 2) < η / 3 := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * η)] at hn1
          rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
          have hl : r ^ 2 * 3 * 3 = 9 * r ^ 2 := by rw [mul_assoc, mul_comm (r ^ 2)]; norm_num
          have hr' : η * (((n : ℝ) + 1) * 2) = ((n : ℝ) + 1) * (2 * η) := by ac_rfl
          rwa [hl, hr']
        exact lt_of_le_of_lt (le_trans (sub_le_comm.mp h1) h2) h3
      have htri : |φ z - τ r| ≤ |τ (r * Real.sqrt s) - τ r| +
          τ (r * Real.sqrt s) * (1 - Real.exp (-(r ^ 2 / ((n : ℝ) + 1)) * s)) := by
        have heq : φ z - τ r = (τ (r * Real.sqrt s) - τ r) -
            τ (r * Real.sqrt s) * (1 - Real.exp (-(r ^ 2 / ((n : ℝ) + 1)) * s)) := by
          simp only [φ, s]; rw [mul_sub, mul_one, sub_sub_sub_cancel_left]
        rw [heq]
        have hnn : 0 ≤ τ (r * Real.sqrt s) * (1 - Real.exp (-(r ^ 2 / ((n : ℝ) + 1)) * s)) :=
          mul_nonneg (hτ.pos _ (by positivity)).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs_nn)))
        exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg hnn])
      have hmul_le : τ (r * Real.sqrt s) * (1 - Real.exp (-(r ^ 2 / ((n : ℝ) + 1)) * s)) ≤
          1 - Real.exp (-(r ^ 2 / ((n : ℝ) + 1)) * s) :=
        mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs_nn))) (hτ.le_one (by positivity))
      have hsq_nn : 0 ≤ (2 / δ ^ 2) * (s - 1) ^ 2 := by positivity
      have hsum := add_lt_add hτ_close (lt_of_le_of_lt hmul_le hexp_gap)
      rw [show η / 3 + η / 3 = 2 * η / 3 by rw [← two_mul, mul_div_assoc]] at hsum
      exact le_trans (le_trans htri hsum.le) (le_add_of_nonneg_right hsq_nn)
    · push Not at hs
      have hsq_gt : 1 ≤ (s - 1) ^ 2 / δ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hδ_pos), ← sq_abs (s - 1)]
        exact pow_le_pow_left₀ hδ_pos.le hs.le 2
      have hφ_bd : |φ z - τ r| ≤ 2 := by
        have h1 : |φ z| ≤ 1 := hφ_le1 z
        have h2 : |τ r| ≤ 1 := by rw [abs_of_pos (hτ.pos r hr.le)]; exact hτ.le_one hr.le
        exact (abs_sub (φ z) (τ r)).trans ((add_le_add h1 h2).trans_eq (by norm_num))
      have h2ge : 2 ≤ (2 / δ ^ 2) * (s - 1) ^ 2 := by
        calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
          _ ≤ 2 * ((s - 1) ^ 2 / δ ^ 2) := mul_le_mul_of_nonneg_left hsq_gt zero_le_two
          _ = (2 / δ ^ 2) * (s - 1) ^ 2 := by rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
      exact le_trans (le_trans hφ_bd h2ge) (le_add_of_nonneg_left (by positivity))
  have hvar_int := (integral_prod_stdNormalPDF_avg_sq n).1
  rw [Real.dist_eq]
  have hdiff_eq : (∫ z : Fin d → ℝ, (∏ i, stdNormalPDF (z i)) * φ z) - τ r =
      ∫ z : Fin d → ℝ, (∏ i, stdNormalPDF (z i)) * (φ z - τ r) := by
    have h1 : τ r = ∫ z : Fin d → ℝ, (∏ i, stdNormalPDF (z i)) * τ r := by
      rw [integral_mul_const, hprod_one, one_mul]
    conv_lhs => rw [h1]
    rw [← integral_sub hφ_int (hprod_int.mul_const _)]
    exact integral_congr_ae (ae_of_all _ fun z => (mul_sub _ _ _).symm)
  rw [hdiff_eq]
  have hrew_rhs : (fun z : Fin d → ℝ => (∏ i, stdNormalPDF (z i)) * (2 * η / 3 + (2 / δ ^ 2) * (euclidNormSq z / ((n : ℝ) + 1) - 1) ^ 2)) =
      fun z => (2 * η / 3) * (∏ i, stdNormalPDF (z i)) + (2 / δ ^ 2) * ((∏ i, stdNormalPDF (z i)) * (euclidNormSq z / ((n : ℝ) + 1) - 1) ^ 2) := by
    ext z; rw [mul_add, mul_comm (∏ i, stdNormalPDF (z i)) (2 * η / 3), mul_left_comm]
  have hnorm_le : |∫ z : Fin d → ℝ, (∏ i, stdNormalPDF (z i)) * (φ z - τ r)| ≤
      ∫ z : Fin d → ℝ, (∏ i, stdNormalPDF (z i)) * (2 * η / 3 + (2 / δ ^ 2) * (euclidNormSq z / ((n : ℝ) + 1) - 1) ^ 2) := by
    calc |∫ z : Fin d → ℝ, (∏ i, stdNormalPDF (z i)) * (φ z - τ r)|
        ≤ ∫ z : Fin d → ℝ, |(∏ i, stdNormalPDF (z i)) * (φ z - τ r)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun z : Fin d → ℝ => (∏ i, stdNormalPDF (z i)) * (φ z - τ r))
      _ ≤ ∫ z : Fin d → ℝ, (∏ i, stdNormalPDF (z i)) * (2 * η / 3 + (2 / δ ^ 2) * (euclidNormSq z / ((n : ℝ) + 1) - 1) ^ 2) := by
          refine integral_mono ?_ (hrew_rhs ▸ (hprod_int.const_mul _).add (hvar_int.const_mul _)) (fun z => ?_)
          · exact (hφ_int.sub (hprod_int.mul_const (τ r))).norm.congr (ae_of_all _ fun z => by
              dsimp only; rw [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub])
          · rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => (stdNormalPDF_pos _).le)]
            exact mul_le_mul_of_nonneg_left (hpt z) (Finset.prod_nonneg fun i _ => (stdNormalPDF_pos _).le)
  have hrhs_eval : ∫ z : Fin d → ℝ, (∏ i, stdNormalPDF (z i)) * (2 * η / 3 + (2 / δ ^ 2) * (euclidNormSq z / ((n : ℝ) + 1) - 1) ^ 2) =
      2 * η / 3 + (2 / δ ^ 2) * (M4 / ((n : ℝ) + 1)) := by
    rw [hrew_rhs, integral_add (hprod_int.const_mul _) (hvar_int.const_mul _), integral_const_mul, integral_const_mul,
      hprod_one, mul_one, hvar_avg n]
  have htail_lt : (2 / δ ^ 2) * (M4 / ((n : ℝ) + 1)) < η / 3 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < η * δ ^ 2)] at hn2
    rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hl : 2 * M4 * 3 = 6 * M4 := by rw [mul_right_comm]; norm_num
    have hr' : η * (δ ^ 2 * ((n : ℝ) + 1)) = ((n : ℝ) + 1) * (η * δ ^ 2) := by ac_rfl
    rwa [hl, hr']
  calc |∫ z : Fin d → ℝ, (∏ i, stdNormalPDF (z i)) * (φ z - τ r)|
      ≤ 2 * η / 3 + (2 / δ ^ 2) * (M4 / ((n : ℝ) + 1)) := hrhs_eval ▸ hnorm_le
    _ < 2 * η / 3 + η / 3 := add_lt_add_of_le_of_lt le_rfl htail_lt
    _ = η := by rw [← add_div, show 2 * η + η = 3 * η by rw [← add_one_mul]; norm_num, mul_div_cancel_left₀ _ (by norm_num)]

private lemma exists_strictMono_tendsto_Icc (g : ℕ → ℕ → ℝ) (hg : ∀ n k, g n k ∈ Set.Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ L ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n => g (φ n) k) atTop (nhds L) := by
  have hstep : ∀ (seq : ℕ → ℕ) (k : ℕ),
      ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ L ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun n => g (seq (sub n)) k) atTop (nhds L) := fun seq k => by
    obtain ⟨L, hL, sub, hsub_mono, hsub_lim⟩ := isCompact_Icc.tendsto_subseq (fun n => hg (seq n) k)
    exact ⟨sub, hsub_mono, L, hL, hsub_lim⟩
  let nextSub : (ℕ → ℕ) → ℕ → (ℕ → ℕ) := fun seq k => Classical.choose (hstep seq k)
  have hnext_spec : ∀ (seq : ℕ → ℕ) (k : ℕ),
      StrictMono (nextSub seq k) ∧ ∃ L ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun n => g (seq (nextSub seq k n)) k) atTop (nhds L) :=
    fun seq k => Classical.choose_spec (hstep seq k)
  let ψ : ℕ → (ℕ → ℕ) := Nat.rec (nextSub id 0) (fun k prev => prev ∘ nextSub prev (k + 1))
  have hψ_mono : ∀ k, StrictMono (ψ k) := by
    intro k
    induction k with
    | zero => exact (hnext_spec id 0).1
    | succ k ih => exact ih.comp (hnext_spec (ψ k) (k + 1)).1
  have hψ_lim : ∀ k, ∃ L ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => g (ψ k n) k) atTop (nhds L) := by
    intro k
    cases k with
    | zero => exact (hnext_spec id 0).2
    | succ k => exact (hnext_spec (ψ k) (k + 1)).2
  have hψ_comp : ∀ k m, k ≤ m → ∃ s : ℕ → ℕ, StrictMono s ∧ ψ m = ψ k ∘ s := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ m _ ih =>
      obtain ⟨s, hs_mono, hs_eq⟩ := ih
      refine ⟨s ∘ nextSub (ψ m) (m + 1), hs_mono.comp (hnext_spec (ψ m) (m + 1)).1, ?_⟩
      change ψ m ∘ nextSub (ψ m) (m + 1) = ψ k ∘ (s ∘ nextSub (ψ m) (m + 1))
      rw [hs_eq]; rfl
  let φ : ℕ → ℕ := fun n => ψ n n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    change ψ n n < ψ n (nextSub (ψ n) (n + 1) (n + 1))
    exact hψ_mono n (lt_of_lt_of_le (Nat.lt_succ_self n) ((hnext_spec (ψ n) (n + 1)).1.id_le (n + 1)))
  refine ⟨φ, hφ_mono, fun k => ?_⟩
  obtain ⟨L, hL, hlim⟩ := hψ_lim k
  refine ⟨L, hL, ?_⟩
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max k N, fun n hn => ?_⟩
  obtain ⟨s, hs_mono, hs_eq⟩ := hψ_comp k n (le_trans (le_max_left k N) hn)
  have hφn : φ n = ψ k (s n) := congrFun hs_eq n
  rw [hφn]
  exact hN (s n) (le_trans (le_trans (le_max_right k N) hn) (hs_mono.id_le n))

private lemma integral_exp_neg_eq_stieltjes {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_neg : μ (Set.Iio 0) = 0) {a : ℝ} (ha : 0 < a) :
    ∫ s : ℝ, Real.exp (-a * s) ∂μ =
      ∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-a * t) * (μ (Set.Iic t)).toReal := by
  have hexp_rep : ∀ s : ℝ, 0 ≤ s →
      Real.exp (-a * s) = ∫ t in Set.Ioi (0 : ℝ),
        Set.indicator (Set.Iic t) (fun _ => a * Real.exp (-a * t)) s := by
    intro s hs
    have hftc : ∫ t in Set.Ioi s, a * Real.exp (-a * t) = Real.exp (-a * s) := by
      have hderiv : ∀ t ∈ Set.Ioi s, HasDerivAt (fun x : ℝ => -Real.exp (-a * x)) (a * Real.exp (-a * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) t := by
          simpa using (hasDerivAt_id t).const_mul (-a)
        exact h1.exp.neg.congr_deriv (by rw [mul_neg, neg_neg, mul_comm])
      have hlim : Tendsto (fun x : ℝ => -Real.exp (-a * x)) atTop (nhds 0) := by
        have h1 : Tendsto (fun x : ℝ => -a * x) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).neg
      have hint_a : IntegrableOn (fun t : ℝ => a * Real.exp (-a * t)) (Set.Ioi s) volume :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) s).const_mul a
      have hcont : ContinuousWithinAt (fun x : ℝ => -Real.exp (-a * x)) (Set.Ici s) s :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousWithinAt
      have hres := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_a hlim
      simpa using hres
    rw [← hftc]
    have hset : ∫ t in Set.Ioi s, a * Real.exp (-a * t) =
        ∫ t in Set.Ici s, a * Real.exp (-a * t) := (integral_Ici_eq_integral_Ioi).symm
    rw [hset]
    have hsub : Set.Ici s ⊆ Set.Ioi (0 : ℝ) ∪ {0} := fun t ht => by
      rcases eq_or_lt_of_le (le_trans hs ht) with h0 | hpos
      · exact Or.inr h0.symm
      · exact Or.inl hpos
    have hrew : ∀ t ∈ Set.Ioi (0 : ℝ),
        Set.indicator (Set.Iic t) (fun _ => a * Real.exp (-a * t)) s =
          Set.indicator (Set.Ici s) (fun t => a * Real.exp (-a * t)) t := fun t _ => by
      by_cases hst : s ≤ t
      · simp [Set.indicator_of_mem, hst]
      · simp [Set.indicator_of_notMem, hst]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, setIntegral_indicator measurableSet_Ici]
    have hae_set : Set.Ioi (0 : ℝ) ∩ Set.Ici s =ᵐ[volume] Set.Ici s := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun t ht => by simp [ht.1.2] at ht) measure_empty, ?_⟩
      refine measure_mono_null (fun t ht => ?_) (Real.volume_singleton (a := (0 : ℝ)))
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici, not_and] at ht
      have hts : s ≤ t := ht.1
      have ht0 : t ≤ 0 := by
        by_contra hgt; push Not at hgt; exact ht.2 hgt hts
      exact Set.mem_singleton_iff.mpr (le_antisymm ht0 (le_trans hs hts))
    exact (setIntegral_congr_set hae_set).symm
  have hae_nn : ∀ᵐ s ∂μ, 0 ≤ s := by
    rw [ae_iff]; exact measure_mono_null (fun s hs => by simpa using hs) hμ_neg
  have hstep1 : ∫ s : ℝ, Real.exp (-a * s) ∂μ =
      ∫ s : ℝ, (∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Iic t) (fun _ => a * Real.exp (-a * t)) s) ∂μ :=
    integral_congr_ae (hae_nn.mono fun s hs => hexp_rep s hs)
  rw [hstep1]
  have hfub_int : Integrable (fun p : ℝ × ℝ =>
      Set.indicator (Set.Iic p.2) (fun _ => a * Real.exp (-a * p.2)) p.1)
      (μ.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * (a * Real.exp (-a * p.2)))
        (μ.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      (integrable_const (1 : ℝ)).mul_prod ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul a)
    have hmeas : Measurable (fun p : ℝ × ℝ =>
        Set.indicator (Set.Iic p.2) (fun _ => a * Real.exp (-a * p.2)) p.1) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
      have heq : (fun p : ℝ × ℝ => Set.indicator (Set.Iic p.2) (fun _ => a * Real.exp (-a * p.2)) p.1) =
          Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p => a * Real.exp (-a * p.2)) := by
        ext ⟨s, t⟩
        by_cases hst : s ≤ t <;> simp [Set.indicator, hst]
      rw [heq]
      exact (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))).indicator hset
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ⟨s, t⟩ => ?_)
    rw [one_mul, Real.norm_eq_abs]
    by_cases hst : s ≤ t
    · rw [Set.indicator_of_mem hst, abs_of_pos (by positivity)]
    · rw [Set.indicator_of_notMem hst, abs_zero]; positivity
  rw [integral_integral_swap hfub_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm, Measure.real]

/-- Lemma 3.1 (Schoenberg representation): every admissible isotropic kernel `τ` is a
scale mixture of Gaussian kernels against a Borel probability measure `ν` on `(0, ∞)`. -/
private noncomputable def dyadicEnum (k : ℕ) : ℝ :=
  ((Nat.unpair k).1 : ℝ) / (2 : ℝ) ^ (Nat.unpair k).2

private lemma dyadicEnum_dense {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ k : ℕ, a < dyadicEnum k ∧ dyadicEnum k < b := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (b - a))
  have h2m : 1 / (b - a) < (2 : ℝ) ^ m := lt_trans hm (by exact_mod_cast Nat.lt_two_pow_self (n := m))
  have hmul : 1 < (b - a) * (2 : ℝ) ^ m := by
    rw [div_lt_iff₀ (sub_pos.mpr hab)] at h2m; rwa [mul_comm] at h2m
  let j : ℕ := ⌊a * (2 : ℝ) ^ m⌋₊ + 1
  refine ⟨Nat.pair j m, ?_, ?_⟩
  · simp only [dyadicEnum, Nat.unpair_pair, j]
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    exact_mod_cast Nat.lt_floor_add_one (a * (2 : ℝ) ^ m)
  · simp only [dyadicEnum, Nat.unpair_pair, j]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    have hfl : (⌊a * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ a * (2 : ℝ) ^ m := Nat.floor_le (by positivity)
    rw [Nat.cast_add, Nat.cast_one]
    have hadd := add_lt_add_of_le_of_lt hfl hmul
    rwa [← add_mul, add_sub_cancel] at hadd

private lemma schoenberg_tail_bound {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_neg : ν (Set.Iio 0) = 0)
    {r c : ℝ} (hr_pos : 0 < r) (hc : 1 / r ^ 2 < c) :
    (1 - Real.exp (-1)) * (1 - (ν (Set.Iic c)).toReal) ≤ 1 - ∫ s, Real.exp (-s * r ^ 2) ∂ν := by
  have hae : ∀ᵐ s ∂ν, 0 ≤ s := by
    rw [ae_iff]; exact measure_mono_null (fun s hs => by simpa using hs) hν_neg
  have hint_e : Integrable (fun s : ℝ => Real.exp (-s * r ^ 2)) ν :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).aestronglyMeasurable
      (hae.mono fun s hs => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg r)))
  rw [show 1 - ∫ s, Real.exp (-s * r ^ 2) ∂ν = ∫ s, (1 - Real.exp (-s * r ^ 2)) ∂ν by
    rw [integral_sub (integrable_const 1) hint_e, integral_const, probReal_univ, one_smul]]
  have hlow : (1 - Real.exp (-1)) * (1 - (ν (Set.Iic c)).toReal) =
      ∫ s, Set.indicator (Set.Ioi c) (fun _ => 1 - Real.exp (-1)) s ∂ν := by
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    congr 1
    rw [show Set.Ioi c = (Set.Iic c)ᶜ from Set.compl_Iic.symm,
      prob_compl_eq_one_sub measurableSet_Iic, ENNReal.toReal_sub_of_le
      (by simpa [measure_univ] using measure_mono (μ := ν) (Set.subset_univ (Set.Iic c)))
      ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hlow]
  refine integral_mono_ae ((integrable_const _).indicator measurableSet_Ioi) ((integrable_const 1).sub hint_e)
    (hae.mono fun s hs => by
      by_cases hsd : s ∈ Set.Ioi c
      · rw [Set.indicator_of_mem hsd]
        have hsr : 1 ≤ s * r ^ 2 := le_of_lt ((div_lt_iff₀ (sq_pos_of_pos hr_pos)).mp (lt_trans hc hsd))
        have hneg := neg_le_neg hsr; rw [← neg_mul] at hneg
        exact sub_le_sub le_rfl (Real.exp_le_exp.mpr hneg)
      · rw [Set.indicator_of_notMem hsd]
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg r))))

private lemma schoenberg_stieltjes_conv_cont {F_seq : ℕ → ℝ → ℝ} {L : ℕ → ℝ}
    (hF_mono : ∀ n, Monotone (F_seq n))
    (hL_mem : ∀ k, L k ∈ Set.Icc (0 : ℝ) 1)
    (hL_lim : ∀ k, Tendsto (fun n => F_seq n (dyadicEnum k)) atTop (nhds (L k)))
    {x : ℝ} (hx : 0 < x)
    (hcont : ContinuousAt (fun y => if y < 0 then 0 else sInf {z : ℝ | ∃ k, y < dyadicEnum k ∧ z = L k}) x) :
    Tendsto (fun n => F_seq n x) atTop
      (nhds (if x < 0 then 0 else sInf {z : ℝ | ∃ k, x < dyadicEnum k ∧ z = L k})) := by
  let F_fun : ℝ → ℝ := fun y => if y < 0 then 0 else sInf {z : ℝ | ∃ k, y < dyadicEnum k ∧ z = L k}
  change Tendsto (fun n => F_seq n x) atTop (nhds (F_fun x))
  have hS_ne : ∀ y : ℝ, 0 ≤ y → ({z : ℝ | ∃ k, y < dyadicEnum k ∧ z = L k}).Nonempty := fun y hy => by
    obtain ⟨k, hk1, _⟩ := dyadicEnum_dense hy (lt_add_one _)
    exact ⟨L k, k, hk1, rfl⟩
  have hS_bdd : ∀ y : ℝ, BddBelow {z : ℝ | ∃ k, y < dyadicEnum k ∧ z = L k} := fun _ =>
    ⟨0, by rintro _ ⟨k, _, rfl⟩; exact (hL_mem k).1⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hFx : F_fun x = sInf {z : ℝ | ∃ k, x < dyadicEnum k ∧ z = L k} := by simp [F_fun, not_lt.mpr hx.le]
  obtain ⟨y₂, ⟨k₂, hk₂_gt, rfl⟩, hk₂_lt⟩ :=
    exists_lt_of_csInf_lt (hS_ne x hx.le) (b := F_fun x + ε / 2) (by rw [← hFx]; exact lt_add_of_pos_right _ (half_pos hε))
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (ε / 2) (by positivity)
  let x' : ℝ := x - min (δ / 2) (x / 2)
  have hx'_pos : 0 < x' := sub_pos.mpr (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hx))
  have hx'_lt : x' < x := sub_lt_self x (lt_min (half_pos hδ_pos) (half_pos hx))
  have hFx'_gt : F_fun x - ε / 2 < F_fun x' := by
    have hdist : dist x' x < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx'_lt)]
      dsimp only [x']; rw [sub_sub_cancel]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have h := hδ hdist
    rw [Real.dist_eq, abs_lt] at h
    have := add_lt_add_of_lt_of_le h.1 (le_rfl : F_fun x ≤ F_fun x); rwa [sub_add_cancel, neg_add_eq_sub] at this
  obtain ⟨k₁, hk₁_gt, hk₁_lt⟩ := dyadicEnum_dense hx'_pos.le hx'_lt
  have hLk₁_ge : F_fun x' ≤ L k₁ := by
    simp only [F_fun, not_lt.mpr hx'_pos.le, ↓reduceIte]
    exact csInf_le (hS_bdd x') ⟨k₁, hk₁_gt, rfl⟩
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hL_lim k₁)) (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hL_lim k₂)) (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have h2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  constructor
  · have hL1 : F_fun x - ε / 2 < L k₁ := lt_of_lt_of_le hFx'_gt hLk₁_ge
    have hF1 : L k₁ - ε / 2 < F_seq n (dyadicEnum k₁) := by
      have := add_lt_add_of_lt_of_le h1.1 (le_rfl : L k₁ ≤ L k₁); rwa [sub_add_cancel, neg_add_eq_sub] at this
    have hF2 : F_fun x - ε < F_seq n x := calc
      F_fun x - ε = (F_fun x - ε / 2) - ε / 2 := by rw [sub_sub, add_halves]
      _ < L k₁ - ε / 2 := sub_lt_sub_right hL1 _
      _ < F_seq n (dyadicEnum k₁) := hF1
      _ ≤ F_seq n x := hF_mono n hk₁_lt.le
    have := sub_lt_sub_right hF2 (F_fun x); rwa [sub_right_comm, sub_self, zero_sub] at this
  · have hF3 : F_seq n x < F_fun x + ε := calc
      F_seq n x ≤ F_seq n (dyadicEnum k₂) := hF_mono n hk₂_gt.le
      _ < L k₂ + ε / 2 := sub_lt_iff_lt_add'.mp h2.2
      _ < (F_fun x + ε / 2) + ε / 2 := add_lt_add_of_lt_of_le hk₂_lt le_rfl
      _ = F_fun x + ε := by rw [add_assoc, add_halves]
    exact sub_lt_iff_lt_add'.mpr hF3

theorem schoenberg_representation {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ) :
    ∃ ν : Measure ℝ,
      IsProbabilityMeasure ν ∧
      ν (Set.Iic 0) = 0 ∧
      ∀ d : ℝ, 0 ≤ d → τ d = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * d ^ 2) ∂ν := by
  obtain ⟨ν_seq, hν_prob, hν_neg, hν_lim⟩ := schoenberg_approx_measures hτ
  let F_seq : ℕ → ℝ → ℝ := fun n x => (ν_seq n (Set.Iic x)).toReal
  have hF_mem : ∀ n x, F_seq n x ∈ Set.Icc (0 : ℝ) 1 := fun n x => by
    have := hν_prob n
    refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      simpa [measure_univ] using measure_mono (μ := ν_seq n) (Set.subset_univ (Set.Iic x)))⟩
  have hF_mono : ∀ n, Monotone (F_seq n) := fun n x y hxy => by
    have := hν_prob n
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.mpr hxy))
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_Icc (fun n k => F_seq n (dyadicEnum k)) (fun n k => hF_mem n (dyadicEnum k))
  let L : ℕ → ℝ := fun k => Classical.choose (hφ_lim k)
  have hL_spec : ∀ k, L k ∈ Set.Icc (0 : ℝ) 1 ∧ Tendsto (fun n => F_seq (φ n) (dyadicEnum k)) atTop (nhds (L k)) :=
    fun k => Classical.choose_spec (hφ_lim k)
  let F_fun : ℝ → ℝ := fun x => if x < 0 then 0 else sInf {y : ℝ | ∃ k, x < dyadicEnum k ∧ y = L k}
  have hS_ne : ∀ x : ℝ, 0 ≤ x → ({y : ℝ | ∃ k, x < dyadicEnum k ∧ y = L k}).Nonempty := fun x hx => by
    obtain ⟨k, hk1, _⟩ := dyadicEnum_dense hx (lt_add_one _)
    exact ⟨L k, k, hk1, rfl⟩
  have hS_bdd : ∀ x : ℝ, BddBelow {y : ℝ | ∃ k, x < dyadicEnum k ∧ y = L k} := fun _ =>
    ⟨0, by rintro y ⟨k, _, rfl⟩; exact (hL_spec k).1.1⟩
  have hF_fun_mem : ∀ x, F_fun x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : x < 0
    · simp [F_fun, hx]
    · push Not at hx
      simp only [F_fun, not_lt.mpr hx, ↓reduceIte]
      refine ⟨le_csInf (hS_ne x hx) (by rintro y ⟨k, _, rfl⟩; exact (hL_spec k).1.1), ?_⟩
      obtain ⟨k, hk1, _⟩ := dyadicEnum_dense hx (lt_add_one _)
      exact le_trans (csInf_le (hS_bdd x) ⟨k, hk1, rfl⟩) (hL_spec k).1.2
  have hF_fun_mono : Monotone F_fun := fun x y hxy => by
    by_cases hx : x < 0
    · simp only [F_fun, hx, ↓reduceIte]; exact (hF_fun_mem y).1
    · push Not at hx
      simp only [F_fun, not_lt.mpr hx, not_lt.mpr (le_trans hx hxy), ↓reduceIte]
      refine csInf_le_csInf (hS_bdd x) (hS_ne y (le_trans hx hxy)) ?_
      rintro z ⟨k, hk, rfl⟩; exact ⟨k, lt_of_le_of_lt hxy hk, rfl⟩
  have hF_fun_rc : ∀ x, ContinuousWithinAt F_fun (Set.Ici x) x := fun x => by
    by_cases hx : x < 0
    · have hev : F_fun =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        simp [F_fun, Set.mem_Iio.mp hy]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · push Not at hx
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      have hFx : F_fun x = sInf {y : ℝ | ∃ k, x < dyadicEnum k ∧ y = L k} := by simp [F_fun, not_lt.mpr hx]
      obtain ⟨y₀, ⟨k, hk_gt, rfl⟩, hy₀_lt⟩ :=
        exists_lt_of_csInf_lt (hS_ne x hx) (b := F_fun x + ε) (by rw [← hFx]; exact lt_add_of_pos_right _ hε)
      refine ⟨dyadicEnum k - x, sub_pos.mpr hk_gt, fun y hy hdist => ?_⟩
      rw [Set.mem_Ici] at hy; rw [Real.dist_eq, abs_lt] at hdist ⊢
      have hy_lt : y < dyadicEnum k := by
        have := add_lt_add_of_lt_of_le hdist.2 (le_rfl : x ≤ x); rwa [sub_add_cancel, sub_add_cancel] at this
      have hFy_le : F_fun y ≤ L k := by
        simp only [F_fun, not_lt.mpr (le_trans hx hy), ↓reduceIte]
        exact csInf_le (hS_bdd y) ⟨k, hy_lt, rfl⟩
      exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hε) (sub_nonneg.mpr (hF_fun_mono hy)),
        sub_lt_iff_lt_add'.mpr (lt_of_le_of_lt hFy_le hy₀_lt)⟩
  let F : StieltjesFunction ℝ := ⟨F_fun, hF_fun_mono, hF_fun_rc⟩
  have hF_bot : Tendsto F atBot (nhds 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx; simp [F, F_fun, hx])
  have hF_top : Tendsto F atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have h1me : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr neg_one_lt_zero)
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousWithinAt_iff.mp (hτ.continuousOn 0 (Set.mem_Ici.mpr le_rfl)))
      ((1 - Real.exp (-1)) * (ε / 2)) (by positivity)
    let r : ℝ := δ / 2
    have hr_pos : 0 < r := by positivity
    have hτr_close : 1 - τ r < (1 - Real.exp (-1)) * (ε / 2) := by
      have h := hδ (Set.mem_Ici.mpr hr_pos.le) (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact half_lt_self hδ_pos)
      rw [hτ.at_zero, Real.dist_eq, abs_lt] at h
      have h' := neg_lt_neg h.1; rwa [neg_neg, neg_sub] at h'
    have htail_k : ∀ k : ℕ, 1 / r ^ 2 < dyadicEnum k → 1 - ε / 2 ≤ L k := fun k hk => by
      have hlim_le := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (hL_spec k).2).const_mul (1 - Real.exp (-1)))
        (tendsto_const_nhds.sub ((hν_lim r hr_pos).comp hφ_mono.tendsto_atTop))
        (Eventually.of_forall fun n => schoenberg_tail_bound (hν_neg (φ n)) hr_pos hk)
      exact le_of_lt (sub_lt_comm.mp ((mul_lt_mul_iff_right₀ h1me).mp (lt_of_le_of_lt hlim_le hτr_close)))
    refine ⟨1 / r ^ 2 + 1, fun x hx => ?_⟩
    have hx_pos : 0 ≤ x := le_trans (by positivity) hx
    have hFx_ge : 1 - ε / 2 ≤ F x := by
      change 1 - ε / 2 ≤ F_fun x; simp only [F_fun, not_lt.mpr hx_pos, ↓reduceIte]
      refine le_csInf (hS_ne x hx_pos) ?_
      rintro y ⟨k, hk, rfl⟩; exact htail_k k (lt_of_lt_of_le (lt_add_one _) (le_trans hx hk.le))
    rw [Real.dist_eq, abs_lt]
    exact ⟨lt_of_lt_of_le (neg_lt_neg (half_lt_self hε)) (by
      have := sub_le_sub_right hFx_ge 1; rwa [sub_right_comm, sub_self, zero_sub] at this),
      lt_of_le_of_lt (sub_nonpos.mpr (hF_fun_mem x).2) hε⟩
  let ν : Measure ℝ := F.measure
  have hν_Iic : ∀ x : ℝ, ν (Set.Iic x) = ENNReal.ofReal (F x) := fun x => by
    simpa [sub_zero] using F.measure_Iic hF_bot x
  have hν_prob' : IsProbabilityMeasure ν := ⟨by simpa [sub_zero] using F.measure_univ hF_bot hF_top⟩
  have hν_Iio0 : ν (Set.Iio 0) = 0 := by
    have hunion : Set.Iio (0 : ℝ) = ⋃ n : ℕ, Set.Iic (-(1 / ((n : ℝ) + 1))) := by
      ext x; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      refine ⟨fun hx => ?_, fun ⟨_, hn⟩ => lt_of_le_of_lt hn (neg_lt_zero.mpr (by positivity))⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-x))
      have h1 : 1 / (-x) < (n : ℝ) + 1 := lt_of_lt_of_le hn (le_add_of_nonneg_right zero_le_one)
      rw [div_lt_iff₀ (neg_pos.mpr hx), mul_comm] at h1
      exact ⟨n, le_of_lt (lt_neg.mp ((div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr h1))⟩
    rw [hunion]
    refine measure_iUnion_null fun n => by
      rw [hν_Iic, ENNReal.ofReal_eq_zero]; change F_fun (-(1 / ((n : ℝ) + 1))) ≤ 0
      simp only [F_fun, neg_lt_zero.mpr (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)), ↓reduceIte, le_refl]
  have hlaplace : ∀ r : ℝ, 0 < r → τ r = ∫ s : ℝ, Real.exp (-s * r ^ 2) ∂ν := by
    intro r hr
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hlim_sub : Tendsto (fun n => ∫ s, Real.exp (-s * r ^ 2) ∂(ν_seq (φ n))) atTop (nhds (τ r)) :=
      (hν_lim r hr).comp hφ_mono.tendsto_atTop
    have hlim_dct : Tendsto (fun n => ∫ s, Real.exp (-s * r ^ 2) ∂(ν_seq (φ n))) atTop
        (nhds (∫ s, Real.exp (-s * r ^ 2) ∂ν)) := by
      have hcomm : (fun s : ℝ => Real.exp (-s * r ^ 2)) = fun s => Real.exp (-r ^ 2 * s) :=
        funext fun s => congrArg Real.exp (by rw [neg_mul, neg_mul, mul_comm])
      simp_rw [hcomm, fun n => @integral_exp_neg_eq_stieltjes (ν_seq (φ n)) (hν_prob (φ n)) (hν_neg (φ n)) (r ^ 2) hr2]
      rw [integral_exp_neg_eq_stieltjes (μ := ν) hν_Iio0 hr2]
      rw [setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [hν_Iic t, ENNReal.toReal_ofReal (hF_fun_mem t).1]]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t => r ^ 2 * Real.exp (-r ^ 2 * t))
        (Eventually.of_forall fun n => ((measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id))).mul (hF_mono (φ n)).measurable).aestronglyMeasurable)
        (Eventually.of_forall fun n => ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2 * Real.exp (-r ^ 2 * t)),
            abs_of_nonneg (hF_mem (φ n) t).1]
          exact mul_le_of_le_one_right (by positivity) (hF_mem (φ n) t).2)
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr2) 0).const_mul (r ^ 2)) ?_
      have hae_cont : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ContinuousAt F_fun t := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact (ae_iff.mpr (hF_fun_mono.countable_not_continuousAt.measure_zero volume)).mono fun _ ht _ => ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_cont] with t ht hct
      exact (schoenberg_stieltjes_conv_cont (fun n => hF_mono (φ n)) (fun k => (hL_spec k).1)
        (fun k => (hL_spec k).2) ht hct).const_mul (r ^ 2 * Real.exp (-r ^ 2 * t))
    exact tendsto_nhds_unique hlim_sub hlim_dct
  have hν_zero : ν {0} = 0 := by
    have hae : ∀ᵐ s ∂ν, 0 ≤ s := by
      rw [ae_iff]; exact measure_mono_null (fun s hs => by simpa using hs) hν_Iio0
    have hlim_τ : Tendsto (fun n : ℕ => ∫ s : ℝ, Real.exp (-s * ((n : ℝ) + 1) ^ 2) ∂ν) atTop (nhds 0) := by
      rw [show (fun n : ℕ => ∫ s : ℝ, Real.exp (-s * ((n : ℝ) + 1) ^ 2) ∂ν) = fun n : ℕ => τ ((n : ℝ) + 1) from
        funext fun n => (hlaplace ((n : ℝ) + 1) (by positivity)).symm]
      exact hτ.tendsto_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_int : Tendsto (fun n : ℕ => ∫ s : ℝ, Real.exp (-s * ((n : ℝ) + 1) ^ 2) ∂ν) atTop
        (nhds (∫ s : ℝ, Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ)) s ∂ν)) :=
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
        (Eventually.of_forall fun n => (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).aestronglyMeasurable)
        (Eventually.of_forall fun n => hae.mono fun s hs => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg _)))
        (integrable_const 1) (hae.mono fun s hs => by
          rcases eq_or_lt_of_le hs with rfl | hs_pos
          · simp [Set.indicator_of_mem]
          · rw [Set.indicator_of_notMem (ne_of_gt hs_pos)]
            exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hs_pos)
              ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))))
    have heq := tendsto_nhds_unique hlim_int hlim_τ
    rw [integral_indicator (measurableSet_singleton 0), setIntegral_const, smul_eq_mul, mul_one, Measure.real] at heq
    exact ((ENNReal.toReal_eq_zero_iff _).mp heq).resolve_right (measure_ne_top ν _)
  have hν_Iic0 : ν (Set.Iic 0) = 0 := by
    rw [← Set.Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton 0),
      hν_Iio0, hν_zero, add_zero]
  refine ⟨ν, hν_prob', hν_Iic0, fun d hd => ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp only [sq, mul_zero, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one, Measure.real, hτ.at_zero]
    rw [show Set.Ioi (0 : ℝ) = (Set.Iic 0)ᶜ from Set.compl_Iic.symm,
      prob_compl_eq_one_sub measurableSet_Iic, hν_Iic0, tsub_zero, ENNReal.toReal_one]
  · rw [hlaplace d hd_pos]
    exact (setIntegral_eq_integral_of_ae_compl_eq_zero (by
      rw [ae_iff]; exact measure_mono_null (fun s hs => Set.mem_Iic.mpr (not_lt.mp (not_imp.mp hs).1)) hν_Iic0)).symm

/-! ## Section 6: Spectral Primitives, Unanimous Quota (q = 1), Universal Inequalities, and Association -/

noncomputable def psi (s u : ℝ) : ℝ :=
  ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (-s * (u - y) ^ 2)

noncomputable def M (s : ℝ) : ℝ :=
  ∫ u in Set.Icc (0 : ℝ) 1, psi s u

noncomputable def phi (s w : ℝ) : ℝ :=
  Real.exp (s * w ^ 2) * psi s (1 / 2 + w)

noncomputable def logPhi (s : ℝ) : ℝ :=
  s / 12 + ∫ u in Set.Icc (0 : ℝ) 1, Real.log (psi s u)

noncomputable def h0Num (s : ℝ) : ℝ :=
  2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * t ^ 2 * Real.exp (-s * t ^ 2)

noncomputable def h0 (s : ℝ) : ℝ :=
  h0Num s / M s

private lemma integrableOn_Icc_const (a b c : ℝ) :
    IntegrableOn (fun _ : ℝ => c) (Set.Icc a b) volume :=
  integrableOn_const isCompact_Icc.measure_lt_top.ne

private lemma integrableOn_Icc_cont {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Set.Icc a b) volume :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

private lemma setIntegral_Icc_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ y in Set.Icc a b, f y = ∫ y in a..b, f y := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma psi_eq_interval (s u : ℝ) :
    psi s u = ∫ z in (u - 1)..u, Real.exp (-s * z ^ 2) := by
  unfold psi
  rw [setIntegral_Icc_eq_interval zero_le_one]
  have h := intervalIntegral.integral_comp_sub_left (fun z => Real.exp (-s * z ^ 2)) u (a := 0) (b := 1)
  rw [sub_zero] at h
  exact h

private lemma psi_zero_eq (s : ℝ) :
    psi s 0 = ∫ t in Set.Icc (0 : ℝ) 1, Real.exp (-s * t ^ 2) := by
  unfold psi
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  norm_num

private lemma psi_pos (s u : ℝ) : 0 < psi s u := by
  unfold psi
  have hcont : Continuous (fun y : ℝ => Real.exp (-s * (u - y) ^ 2)) := by fun_prop
  have hle : ∫ _y in Set.Icc (0 : ℝ) 1, Real.exp (-|s| * (|u| + 1) ^ 2) ≤
      ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (-s * (u - y) ^ 2) := by
    refine setIntegral_mono_on (integrableOn_Icc_const 0 1 _) (integrableOn_Icc_cont hcont)
      measurableSet_Icc fun y hy => Real.exp_le_exp.mpr ?_
    have hy1 : |y| ≤ 1 := abs_le.mpr ⟨le_trans (by norm_num) hy.1, hy.2⟩
    have h2 : |u - y| ≤ |u| + 1 := (abs_sub u y).trans (add_le_add le_rfl hy1)
    have hsq : (u - y) ^ 2 ≤ (|u| + 1) ^ 2 := by
      rw [← sq_abs (u - y)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h1 : -|s| ≤ -s := neg_le_neg (le_abs_self s)
    calc -|s| * (|u| + 1) ^ 2 ≤ -|s| * (u - y) ^ 2 :=
          mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr (abs_nonneg s))
      _ ≤ -s * (u - y) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hval : ∫ _y in Set.Icc (0 : ℝ) 1, Real.exp (-|s| * (|u| + 1) ^ 2) = Real.exp (-|s| * (|u| + 1) ^ 2) := by
    simp [Measure.real, Real.volume_Icc]
  exact lt_of_lt_of_le (Real.exp_pos _) (hval ▸ hle)

private lemma psi_le_one {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : psi s u ≤ 1 := by
  unfold psi
  have hcont : Continuous (fun y : ℝ => Real.exp (-s * (u - y) ^ 2)) := by fun_prop
  have hle : ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (-s * (u - y) ^ 2) ≤
      ∫ _y in Set.Icc (0 : ℝ) 1, (1 : ℝ) :=
    setIntegral_mono_on (integrableOn_Icc_cont hcont)
      (integrableOn_Icc_const 0 1 1) measurableSet_Icc fun y _ =>
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg _))
  simpa [Measure.real, Real.volume_Icc] using hle

private lemma psi_symm (s u : ℝ) : psi s (1 - u) = psi s u := by
  unfold psi
  rw [setIntegral_Icc_eq_interval zero_le_one, setIntegral_Icc_eq_interval zero_le_one]
  have h := intervalIntegral.integral_comp_sub_left (fun y => Real.exp (-s * (u - y) ^ 2)) 1 (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun y _ => ?_
  congr 2; rw [← neg_sq (1 - u - y)]; congr 1; rw [neg_sub, sub_sub_eq_add_sub, sub_sub_eq_add_sub, add_comm]

private lemma hasDerivAt_psi (s u : ℝ) :
    HasDerivAt (psi s) (Real.exp (-s * u ^ 2) - Real.exp (-s * (u - 1) ^ 2)) u := by
  have hcont : Continuous (fun z : ℝ => Real.exp (-s * z ^ 2)) := by fun_prop
  have hrew : psi s = fun x =>
      (∫ z in (0 : ℝ)..x, Real.exp (-s * z ^ 2)) - (∫ z in (0 : ℝ)..(x - 1), Real.exp (-s * z ^ 2)) := by
    ext x
    rw [psi_eq_interval]
    have hi1 := hcont.intervalIntegrable (μ := volume) 0 (x - 1)
    have hi2 := hcont.intervalIntegrable (μ := volume) (x - 1) x
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals hi1 hi2)
  rw [hrew]
  have hd1 : HasDerivAt (fun x => ∫ z in (0 : ℝ)..x, Real.exp (-s * z ^ 2)) (Real.exp (-s * u ^ 2)) u :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hd2_base : HasDerivAt (fun x => ∫ z in (0 : ℝ)..x, Real.exp (-s * z ^ 2))
      (Real.exp (-s * (u - 1) ^ 2)) (u - 1) :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (u - 1))
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hd2 : HasDerivAt (fun x => ∫ z in (0 : ℝ)..(x - 1), Real.exp (-s * z ^ 2))
      (Real.exp (-s * (u - 1) ^ 2)) u := by
    simpa [Function.comp_def] using hd2_base.comp u ((hasDerivAt_id u).sub_const 1)
  exact hd1.sub hd2

private lemma continuous_psi (s : ℝ) : Continuous (psi s) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_psi s u).continuousAt

private lemma psi_strictMonoOn {s : ℝ} (hs : 0 < s) : StrictMonoOn (psi s) (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) (continuous_psi s).continuousOn fun u hu => ?_
  rw [interior_Icc] at hu
  rw [(hasDerivAt_psi s u).deriv]
  refine sub_pos.mpr (Real.exp_lt_exp.mpr ?_)
  have hsq : u ^ 2 < (u - 1) ^ 2 := by
    rw [sub_sq, one_pow, mul_one, sub_add_eq_add_sub, add_sub_assoc, lt_add_iff_pos_right, sub_pos,
      show 2 * u = u + u from two_mul u]
    exact (add_lt_add hu.2 hu.2).trans_eq (add_halves 1)
  exact mul_lt_mul_of_neg_left hsq (neg_lt_zero.mpr hs)

private lemma psi_zero_le_psi {s : ℝ} (hs : 0 < s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    psi s 0 ≤ psi s u := by
  by_cases hhalf : u ≤ 1 / 2
  · exact (psi_strictMonoOn hs).monotoneOn (left_mem_Icc.mpr (by positivity)) ⟨hu.1, hhalf⟩ hu.1
  · push Not at hhalf
    rw [← psi_symm s u]
    have h1u : 1 - u ≤ 1 / 2 := sub_le_comm.mp ((by norm_num : (1 : ℝ) - 1 / 2 ≤ 1 / 2).trans hhalf.le)
    exact (psi_strictMonoOn hs).monotoneOn (left_mem_Icc.mpr (by positivity))
      ⟨sub_nonneg.mpr hu.2, h1u⟩ (sub_nonneg.mpr hu.2)

private lemma psi_le_psi_half {s : ℝ} (hs : 0 < s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    psi s u ≤ psi s (1 / 2) := by
  by_cases hhalf : u ≤ 1 / 2
  · exact (psi_strictMonoOn hs).monotoneOn ⟨hu.1, hhalf⟩ (right_mem_Icc.mpr (by positivity)) hhalf
  · push Not at hhalf
    rw [← psi_symm s u]
    have h1u : 1 - u ≤ 1 / 2 := sub_le_comm.mp ((by norm_num : (1 : ℝ) - 1 / 2 ≤ 1 / 2).trans hhalf.le)
    exact (psi_strictMonoOn hs).monotoneOn ⟨sub_nonneg.mpr hu.2, h1u⟩
      (right_mem_Icc.mpr (by positivity)) h1u

private lemma psi_half_lt_two_psi_zero {s : ℝ} (_hs : 0 < s) : psi s (1 / 2) < 2 * psi s 0 := by
  have h1 : psi s (1 / 2) = 2 * ∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * t ^ 2) := by
    rw [psi_eq_interval]
    have hcont : Continuous (fun z : ℝ => Real.exp (-s * z ^ 2)) := by fun_prop
    rw [show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num,
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have heven : ∫ z in (-1 / 2 : ℝ)..0, Real.exp (-s * z ^ 2) = ∫ z in (0 : ℝ)..(1 / 2), Real.exp (-s * z ^ 2) := by
      have h := intervalIntegral.integral_comp_neg (f := fun z : ℝ => Real.exp (-s * z ^ 2)) (a := 0) (b := 1 / 2)
      simp only [neg_sq, neg_zero, show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at h; exact h.symm
    rw [heven, setIntegral_Icc_eq_interval (by positivity), two_mul]
  rw [h1, psi_zero_eq]
  have hsplit2 : ∫ t in Set.Icc (0 : ℝ) 1, Real.exp (-s * t ^ 2) =
      (∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * t ^ 2)) +
      ∫ t in Set.Icc (1 / 2 : ℝ) 1, Real.exp (-s * t ^ 2) := by
    rw [setIntegral_Icc_eq_interval zero_le_one, setIntegral_Icc_eq_interval (by positivity),
      setIntegral_Icc_eq_interval (by norm_num)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-s * t ^ 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-s * t ^ 2)).intervalIntegrable _ _)).symm
  have hpos2 : 0 < ∫ t in Set.Icc (1 / 2 : ℝ) 1, Real.exp (-s * t ^ 2) :=
    integral_Icc_pos_of_cont (by norm_num) (by fun_prop) (fun _ _ => (Real.exp_pos _).le) ⟨by norm_num, le_rfl⟩ (Real.exp_pos _)
  rw [hsplit2]; exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hpos2) zero_lt_two

private lemma M_pos (s : ℝ) : 0 < M s :=
  integral_Icc_pos_of_cont zero_lt_one (continuous_psi s) (fun u _ => (psi_pos s u).le) ⟨le_rfl, zero_le_one⟩ (psi_pos s 0)

private lemma M_le_one {s : ℝ} (hs : 0 ≤ s) : M s ≤ 1 := by
  unfold M
  have hle : ∫ u in Set.Icc (0 : ℝ) 1, psi s u ≤ ∫ _u in Set.Icc (0 : ℝ) 1, (1 : ℝ) :=
    setIntegral_mono_on (integrableOn_Icc_cont (continuous_psi s))
      (integrableOn_Icc_const 0 1 1) measurableSet_Icc fun u _ => psi_le_one hs u
  simpa [Measure.real, Real.volume_Icc] using hle

private lemma M_eq_integral_linear (s : ℝ) :
    M s = 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * Real.exp (-s * t ^ 2) := by
  let g : ℝ → ℝ := fun t => Real.exp (-s * t ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hsplit_u : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      psi s u = (∫ t in (0 : ℝ)..u, g t) + ∫ t in (0 : ℝ)..(1 - u), g t := by
    intro u _
    rw [psi_eq_interval]
    have h1 : ∫ z in (u - 1)..u, g z = (∫ z in (u - 1)..0, g z) + ∫ z in (0 : ℝ)..u, g z :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have h2 : ∫ z in (u - 1)..0, g z = ∫ t in (0 : ℝ)..(1 - u), g t := by
      have h := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := 1 - u)
      have heven : ∀ z, g (-z) = g z := fun z => by simp only [g, neg_sq]
      simp_rw [heven] at h
      have heq1 : -(1 - u) = u - 1 := neg_sub 1 u
      rw [heq1, neg_zero] at h
      exact h.symm
    rw [h1, h2, add_comm]
  have hM_sym : M s = 2 * ∫ u in Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..u, g t := by
    unfold M
    rw [setIntegral_congr_fun measurableSet_Icc hsplit_u]
    have hc1 : Continuous (fun u : ℝ => ∫ t in (0 : ℝ)..u, g t) :=
      intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0
    have hc2 : Continuous (fun u : ℝ => ∫ t in (0 : ℝ)..(1 - u), g t) :=
      hc1.comp (continuous_const.sub continuous_id)
    rw [integral_add (integrableOn_Icc_cont hc1) (integrableOn_Icc_cont hc2)]
    have hswap : ∫ u in Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..(1 - u), g t =
        ∫ u in Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..u, g t := by
      rw [setIntegral_Icc_eq_interval zero_le_one, setIntegral_Icc_eq_interval zero_le_one]
      simpa using intervalIntegral.integral_comp_sub_left (fun u => ∫ t in (0 : ℝ)..u, g t) 1 (a := 0) (b := 1)
    rw [hswap, two_mul]
  rw [hM_sym]; congr 1
  have hrew_in : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..u, g t = ∫ t in Set.Icc (0 : ℝ) 1, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => g p.2) (u, t) := by
    intro u hu
    rw [← setIntegral_Icc_eq_interval hu.1]
    have hset : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => g p.2) (u, t) = Set.indicator (Set.Iic u) g t := fun t _ => by
      by_cases htu : t ≤ u <;> simp [Set.indicator, htu]
    rw [setIntegral_congr_fun measurableSet_Icc hset, setIntegral_indicator measurableSet_Iic]
    have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic u = Set.Icc 0 u := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_trans h.2 hu.2⟩, h.2⟩⟩
    rw [hinter]
  rw [setIntegral_congr_fun measurableSet_Icc hrew_in]
  have hfub_int : Integrable (Function.uncurry fun u t : ℝ =>
      Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => g p.2) (u, t))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hi : IntegrableOn (fun p : ℝ × ℝ => g p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
      (hg_cont.comp continuous_snd).continuousOn.integrableOn_compact hcomp
    rw [IntegrableOn, Measure.volume_eq_prod, prod_restrict_eq volume volume measurableSet_Icc measurableSet_Icc] at hi
    exact hi.indicator hmeas
  rw [integral_integral_swap hfub_int]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hset : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => g p.2) (u, t) = Set.indicator (Set.Ici t) (fun _ => g t) u :=
    fun u _ => by by_cases htu : t ≤ u <;> simp [Set.indicator, htu]
  rw [setIntegral_congr_fun measurableSet_Icc hset, setIntegral_indicator measurableSet_Ici]
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ici t = Set.Icc t 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨le_trans ht.1 h.1, h.2⟩, h.1⟩⟩
  rw [hinter, setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), smul_eq_mul]

private lemma finset_prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma finset_prod_le_one_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using finset_prod_le_prod_nonneg s hf hf1

private lemma volume_restrict_cube_eq_pi (k : ℕ) :
    (volume.restrict (Cube k) : Measure (Fin k → ℝ)) =
      Measure.pi (fun _ : Fin k => (volume.restrict (Set.Icc (0 : ℝ) 1) : Measure ℝ)) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have hinter : Set.univ.pi s ∩ Cube k = Set.univ.pi (fun i => s i ∩ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_inter_iff, Cube, Set.mem_univ_pi]
    exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [hinter, MeasureTheory.volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply (hs i)]

private lemma covStat_eq_spectral {k : ℕ} {τ : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hrep : ∀ d : ℝ, 0 ≤ d → τ d = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * d ^ 2) ∂ν)
    (x : Fin k → ℝ) :
    covStat k τ x = ∫ s in Set.Ioi (0 : ℝ), (∏ i : Fin k, psi s (x i)) ∂ν := by
  unfold covStat
  have hrew : ∀ y : Fin k → ℝ,
      τ (euclidDist x y) = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * euclidNormSq (x - y)) ∂ν := fun y => by
    rw [hrep (euclidDist x y) (euclidDist_nonneg x y)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    unfold euclidDist
    rw [Real.sq_sqrt (euclidNormSq_nonneg _)]
  simp_rw [hrew]
  have hfub : Integrable (fun p : (Fin k → ℝ) × ℝ => Real.exp (-p.2 * euclidNormSq (x - p.1)))
      ((volume.restrict (Cube k)).prod (ν.restrict (Set.Ioi 0))) := by
    have hcont : Continuous (fun p : (Fin k → ℝ) × ℝ => Real.exp (-p.2 * euclidNormSq (x - p.1))) :=
      Real.continuous_exp.comp (continuous_snd.neg.mul
        ((continuous_euclidNormSq k).comp (continuous_const.sub continuous_fst)))
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    have hae : ∀ᵐ p ∂((volume.restrict (Cube k)).prod (ν.restrict (Set.Ioi 0))), 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    exact hae.mono fun p hp => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (euclidNormSq_nonneg _))
  rw [integral_integral_swap hfub]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have hprod : ∀ y : Fin k → ℝ,
      Real.exp (-s * euclidNormSq (x - y)) = ∏ i : Fin k, Real.exp (-s * (x i - y i) ^ 2) := fun y => by
    unfold euclidNormSq
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
  simp_rw [hprod]
  rw [volume_restrict_cube_eq_pi k]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin k => (volume.restrict (Set.Icc (0 : ℝ) 1) : Measure ℝ))
    (f := fun i yi => Real.exp (-s * (x i - yi) ^ 2))

private lemma continuous_finset_prod' {α ι : Type*} [TopologicalSpace α] [DecidableEq ι] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hrew : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma varStat_eq_spectral {k : ℕ} {τ : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hrep : ∀ d : ℝ, 0 ≤ d → τ d = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * d ^ 2) ∂ν) :
    varStat k τ = ∫ s in Set.Ioi (0 : ℝ), (M s) ^ k ∂ν := by
  unfold varStat
  simp_rw [covStat_eq_spectral hrep]
  have hpsi_c : Continuous (fun q : ℝ × ℝ => psi q.1 q.2) := by
    refine continuous_iff_continuousAt.mpr fun q₀ => ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.exp ((|q₀.1| + 1) * (|q₀.2| + 2) ^ 2))
      (Eventually.of_forall fun q => (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))).aestronglyMeasurable)
      ?_ (integrableOn_Icc_const 0 1 _)
      (Eventually.of_forall fun y => (Real.continuous_exp.comp (continuous_fst.neg.mul ((continuous_snd.sub continuous_const).pow 2))).continuousAt)
    filter_upwards [Metric.ball_mem_nhds q₀ zero_lt_one] with q hq
    refine (ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : |q.1| ≤ |q₀.1| + 1 := by
      have hd : |q.1 - q₀.1| ≤ 1 := by
        simpa [Real.dist_eq] using le_trans (le_max_left _ _) (le_of_lt (Metric.mem_ball.mp hq))
      exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub q.1 q₀.1).trans hd)
    have h2 : |q.2 - y| ≤ |q₀.2| + 2 := by
      have hd : |q.2 - q₀.2| ≤ 1 := by
        simpa [Real.dist_eq] using le_trans (le_max_right _ _) (le_of_lt (Metric.mem_ball.mp hq))
      have h4 : |y| ≤ 1 := abs_le.mpr ⟨le_trans (by norm_num) hy.1, hy.2⟩
      calc |q.2 - y| ≤ |q.2 - q₀.2| + |q₀.2 - y| := abs_sub_le q.2 q₀.2 y
        _ ≤ 1 + (|q₀.2| + |y|) := add_le_add hd (abs_sub q₀.2 y)
        _ ≤ 1 + (|q₀.2| + 1) := add_le_add le_rfl (add_le_add le_rfl h4)
        _ = |q₀.2| + 2 := by rw [add_comm 1, add_assoc]; norm_num
    have hsq : (q.2 - y) ^ 2 ≤ (|q₀.2| + 2) ^ 2 := by
      rw [← sq_abs (q.2 - y)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    exact Real.exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_right (neg_le_abs q.1) (sq_nonneg _))
      (mul_le_mul h1 hsq (sq_nonneg _) (by positivity)))
  have hcont : Continuous (fun p : (Fin k → ℝ) × ℝ => ∏ i : Fin k, psi p.2 (p.1 i)) := by
    have hprod_c : ∀ s : Finset (Fin k), Continuous (fun p : (Fin k → ℝ) × ℝ => ∏ i ∈ s, psi p.2 (p.1 i)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hrew : (fun p : (Fin k → ℝ) × ℝ => ∏ i ∈ insert a s, psi p.2 (p.1 i)) =
            fun p => psi p.2 (p.1 a) * ∏ i ∈ s, psi p.2 (p.1 i) := by ext p; exact Finset.prod_insert ha
        rw [hrew]
        exact (hpsi_c.comp (continuous_snd.prodMk ((continuous_apply a).comp continuous_fst))).mul ih
    exact hprod_c Finset.univ
  have hfub : Integrable (fun p : (Fin k → ℝ) × ℝ => ∏ i : Fin k, psi p.2 (p.1 i))
      ((volume.restrict (Cube k)).prod (ν.restrict (Set.Ioi 0))) := by
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    exact (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)).mono fun p hp => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (psi_pos _ _).le)]
      exact finset_prod_le_one_nonneg Finset.univ (fun i _ => (psi_pos _ _).le) (fun i _ => psi_le_one hp.le _)
  rw [integral_integral_swap hfub]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [volume_restrict_cube_eq_pi k]
  have hp := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin k => (volume.restrict (Set.Icc (0 : ℝ) 1) : Measure ℝ))
    (f := fun (_ : Fin k) (u : ℝ) => psi s u)
  simpa [M, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hp

/-! ### Lemma 4.1 and Theorem 4.2 (q = 1, all k ≥ 1) -/


private lemma setIntegral_lt_of_forall_lt {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0) ν) (hg : IntegrableOn g (Set.Ioi 0) ν)
    (hfg : ∀ s > 0, f s < g s) :
    ∫ s in Set.Ioi (0 : ℝ), f s ∂ν < ∫ s in Set.Ioi (0 : ℝ), g s ∂ν := by
  have hdiff_nn : 0 ≤ᵐ[ν.restrict (Set.Ioi 0)] fun s => g s - f s :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs => sub_nonneg.mpr (hfg s hs).le
  have hdiff_int : Integrable (fun s => g s - f s) (ν.restrict (Set.Ioi 0)) := hg.sub hf
  have hge : 0 ≤ ∫ s in Set.Ioi (0 : ℝ), (g s - f s) ∂ν := integral_nonneg_of_ae hdiff_nn
  have hne : ∫ s in Set.Ioi (0 : ℝ), (g s - f s) ∂ν ≠ 0 := by
    intro hzero
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hzero
    have hae_pos : ∀ᵐ s ∂(ν.restrict (Set.Ioi 0)), 0 < g s - f s :=
      (ae_restrict_mem measurableSet_Ioi).mono fun s hs => sub_pos.mpr (hfg s hs)
    have hae_false : ∀ᵐ s ∂(ν.restrict (Set.Ioi 0)), False :=
      (hae0.and hae_pos).mono fun s ⟨h1, h2⟩ => (ne_of_gt h2) h1
    have hmeas0 : ν (Set.Ioi 0) = 0 := by
      have := ae_iff.mp hae_false
      simpa [Measure.restrict_apply_univ] using this
    have h1 : ν (Set.Ioi 0) = 1 := by
      have hc : Set.Ioi (0 : ℝ) = (Set.Iic 0)ᶜ := Set.compl_Iic.symm
      rw [hc, prob_compl_eq_one_sub measurableSet_Iic, hν0, tsub_zero]
    rw [h1] at hmeas0; exact one_ne_zero hmeas0
  have hpos : 0 < ∫ s in Set.Ioi (0 : ℝ), (g s - f s) ∂ν := lt_of_le_of_ne hge (Ne.symm hne)
  rw [integral_sub hg hf] at hpos
  exact sub_pos.mp hpos

private lemma continuous_setIntegral_Icc_exp_neg_mul {a b : ℝ}
    {w q : ℝ → ℝ} (hw : Continuous w) (hq : Continuous q) :
    Continuous (fun u : ℝ => ∫ t in Set.Icc a b, w t * Real.exp (-u * q t)) := by
  refine continuous_iff_continuousAt.mpr fun u₀ => ?_
  obtain ⟨Cw, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨Cq, hCq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq.continuousOn
  have hCw' : 0 ≤ max Cw 0 := le_max_right _ _
  have hCq' : 0 ≤ max Cq 0 := le_max_right _ _
  let B : ℝ := max Cw 0 * Real.exp ((|u₀| + 1) * max Cq 0)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrableOn_Icc_const a b B) ?_
  · exact Eventually.of_forall fun u =>
      (hw.mul (Real.continuous_exp.comp (continuous_const.mul hq))).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    have hu1 : |u| ≤ |u₀| + 1 := by
      have hd : |u - u₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hu
      exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub u u₀).trans hd.le)
    have hwt : |w t| ≤ max Cw 0 := le_trans (by simpa [Real.norm_eq_abs] using hCw t ht) (le_max_left _ _)
    have hqt : |q t| ≤ max Cq 0 := le_trans (by simpa [Real.norm_eq_abs] using hCq t ht) (le_max_left _ _)
    have hexp : Real.exp (-u * q t) ≤ Real.exp ((|u₀| + 1) * max Cq 0) :=
      Real.exp_le_exp.mpr (calc -u * q t ≤ |-u * q t| := le_abs_self _
        _ = |u| * |q t| := by rw [abs_mul, abs_neg]
        _ ≤ (|u₀| + 1) * max Cq 0 := mul_le_mul hu1 hqt (abs_nonneg _) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hwt hexp (Real.exp_pos _).le hCw'
  · filter_upwards with t
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).continuousAt

private lemma continuous_psi_left (u : ℝ) : Continuous (fun s : ℝ => psi s u) := by
  have h : (fun s : ℝ => psi s u) = fun s => ∫ y in Set.Icc (0 : ℝ) 1, (1 : ℝ) * Real.exp (-s * (u - y) ^ 2) := by
    ext s; unfold psi; exact setIntegral_congr_fun measurableSet_Icc fun y _ => (one_mul _).symm
  rw [h]
  exact continuous_setIntegral_Icc_exp_neg_mul continuous_const (by fun_prop)

private lemma continuous_M : Continuous M := by
  have h : M = fun s => 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * Real.exp (-s * t ^ 2) :=
    funext M_eq_integral_linear
  rw [h]
  exact continuous_const.mul (continuous_setIntegral_Icc_exp_neg_mul (by fun_prop) (continuous_pow 2))

/-! ### Universal 1D Spectral Inequalities (Lemma 5.1: U1–U5) and Association (Lemma 5.2) -/

private lemma integral_Icc_zero_one_pow (n : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ n = 1 / ((n : ℝ) + 1) := by
  rw [setIntegral_Icc_eq_interval zero_le_one]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1)) (t ^ n) t := fun t _ => by
    have h1 := (hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)
    refine h1.congr_deriv (Eq.symm ?_)
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hne]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_pow n).intervalIntegrable 0 1)
  rw [h]; simp [zero_pow (Nat.succ_ne_zero n)]

private lemma integral_linear_pow (n : ℕ) :
    2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * t ^ n = 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hrew : (fun t : ℝ => (1 - t) * t ^ n) = fun t => t ^ n - t ^ (n + 1) := by
    ext t; rw [sub_mul, one_mul, pow_succ']
  rw [hrew, integral_sub (integrableOn_Icc_cont (continuous_pow n))
    (integrableOn_Icc_cont (continuous_pow (n + 1))),
    integral_Icc_zero_one_pow n, integral_Icc_zero_one_pow (n + 1), Nat.cast_add, Nat.cast_one]
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, div_sub_div _ _ h1 h2, one_mul, mul_one,
    add_sub_add_left_eq_sub, show (2 : ℝ) - 1 = 1 by norm_num, mul_one_div]

private lemma integral_linear_poly (c0 c2 c4 : ℝ) :
    2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * (c0 + c2 * t ^ 2 + c4 * t ^ 4) =
      c0 + c2 / 6 + c4 / 15 := by
  have hrew : (fun t : ℝ => (1 - t) * (c0 + c2 * t ^ 2 + c4 * t ^ 4)) =
      fun t => (c0 * (1 - t) + c2 * ((1 - t) * t ^ 2)) + c4 * ((1 - t) * t ^ 4) := funext fun t => by
    rw [mul_add, mul_add, mul_comm (1 - t) c0, mul_left_comm (1 - t) c2, mul_left_comm (1 - t) c4]
  rw [hrew, integral_add (integrableOn_Icc_cont (by fun_prop)) (integrableOn_Icc_cont (by fun_prop)),
    integral_add (integrableOn_Icc_cont (by fun_prop)) (integrableOn_Icc_cont (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul, mul_add, mul_add,
    mul_left_comm 2 c0, mul_left_comm 2 c2, mul_left_comm 2 c4]
  have h0 : 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) = 1 := by
    have h := integral_linear_pow 0; norm_num at h; exact h
  have h2 : 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * t ^ 2 = 1 / 6 := by
    have h := integral_linear_pow 2; norm_num at h; exact h
  have h4 : 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * t ^ 4 = 1 / 15 := by
    have h := integral_linear_pow 4; norm_num at h; exact h
  rw [h0, h2, h4, mul_one, mul_one_div, mul_one_div]

private lemma hasDerivAt_integral_exp_neg_mul {a b : ℝ} (_hab : a ≤ b)
    {w q : ℝ → ℝ} (hw : Continuous w) (hq : Continuous q) (s : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ t in Set.Icc a b, w t * Real.exp (-u * q t))
      (-(∫ t in Set.Icc a b, w t * q t * Real.exp (-s * q t))) s := by
  let F : ℝ → ℝ := fun u => ∫ t in Set.Icc a b, w t * Real.exp (-u * q t)
  let G : ℝ → ℝ := fun u => ∫ t in Set.Icc a b, w t * q t * Real.exp (-u * q t)
  have hG_cont : Continuous G := continuous_setIntegral_Icc_exp_neg_mul (hw.mul hq) hq
  have hF_eq : ∀ u : ℝ, s - 1 < u → F u = F (s - 1) - ∫ v in (s - 1)..u, G v := by
    intro u hu
    have hsu : s - 1 ≤ u := hu.le
    have hdiff : F u - F (s - 1) =
        ∫ t in Set.Icc a b, ∫ v in Set.Icc (s - 1) u, -(w t * q t * Real.exp (-v * q t)) := by
      dsimp only [F]
      have hi_u : IntegrableOn (fun t : ℝ => w t * Real.exp (-u * q t)) (Set.Icc a b) volume :=
        integrableOn_Icc_cont (hw.mul (Real.continuous_exp.comp (continuous_const.mul hq)))
      have hi_s : IntegrableOn (fun t : ℝ => w t * Real.exp (-(s - 1) * q t)) (Set.Icc a b) volume :=
        integrableOn_Icc_cont (hw.mul (Real.continuous_exp.comp (continuous_const.mul hq)))
      rw [← integral_sub hi_u hi_s]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [setIntegral_Icc_eq_interval hsu]
      have hd : ∀ v ∈ Set.uIcc (s - 1) u,
          HasDerivAt (fun x : ℝ => w t * Real.exp (-x * q t)) (-(w t * q t * Real.exp (-v * q t))) v := fun v _ => by
        have hid : HasDerivAt (fun x : ℝ => x) 1 v := hasDerivAt_id v
        have h1 : HasDerivAt (fun x : ℝ => -x * q t) (-q t) v :=
          (hid.neg.mul_const (q t)).congr_deriv (Eq.symm (by norm_num))
        have h2 := (h1.exp).const_mul (w t)
        refine h2.congr_deriv (Eq.symm ?_)
        rw [mul_neg, mul_neg]; congr 1; ac_rfl
      have hc : Continuous (fun v : ℝ => -(w t * q t * Real.exp (-v * q t))) := by fun_prop
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (s - 1) u)).symm
    have hcont2 : Continuous (fun p : ℝ × ℝ => -(w p.1 * q p.1 * Real.exp (-p.2 * q p.1))) :=
      (((hw.comp continuous_fst).mul (hq.comp continuous_fst)).mul
        (Real.continuous_exp.comp (continuous_snd.neg.mul (hq.comp continuous_fst)))).neg
    have hfub : Integrable (Function.uncurry fun t v : ℝ => -(w t * q t * Real.exp (-v * q t)))
        ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc (s - 1) u))) := by
      have hi : IntegrableOn (fun p : ℝ × ℝ => -(w p.1 * q p.1 * Real.exp (-p.2 * q p.1)))
          (Set.Icc a b ×ˢ Set.Icc (s - 1) u) volume :=
        hcont2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [IntegrableOn, Measure.volume_eq_prod,
        prod_restrict_eq volume volume measurableSet_Icc measurableSet_Icc] at hi
      exact hi
    rw [integral_integral_swap hfub] at hdiff
    have hneg : ∫ v in Set.Icc (s - 1) u, ∫ t in Set.Icc a b, -(w t * q t * Real.exp (-v * q t)) =
        -(∫ v in (s - 1)..u, G v) := by
      simp_rw [integral_neg]
      rw [setIntegral_Icc_eq_interval hsu]
    rw [hneg] at hdiff
    exact (sub_eq_iff_eq_add'.mp hdiff).trans (sub_eq_add_neg _ _).symm
  have hd_rhs : HasDerivAt (fun u : ℝ => F (s - 1) - ∫ v in (s - 1)..u, G v) (-G s) s := by
    have hd1 := intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable (s - 1) s)
      (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt
    refine ((hasDerivAt_const s (F (s - 1))).sub hd1).congr_deriv (Eq.symm ?_)
    rw [zero_sub]
  refine hd_rhs.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (sub_one_lt s)] with u hu
  exact hF_eq u hu

noncomputable def h0Num2 (s : ℝ) : ℝ :=
  2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * t ^ 4 * Real.exp (-s * t ^ 2)

private lemma M_hasDerivAt (s : ℝ) : HasDerivAt M (-h0Num s) s := by
  have hrew : M = fun u => 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * Real.exp (-u * t ^ 2) :=
    funext M_eq_integral_linear
  rw [hrew]
  have hd := (hasDerivAt_integral_exp_neg_mul zero_le_one
    (by fun_prop : Continuous fun t : ℝ => 1 - t)
    (by fun_prop : Continuous fun t : ℝ => t ^ 2) s).const_mul 2
  refine hd.congr_deriv (Eq.symm ?_)
  unfold h0Num; rw [mul_neg]

private lemma h0Num_hasDerivAt (s : ℝ) : HasDerivAt h0Num (-h0Num2 s) s := by
  have hrew : h0Num = fun u => 2 * ∫ t in Set.Icc (0 : ℝ) 1, ((1 - t) * t ^ 2) * Real.exp (-u * t ^ 2) := rfl
  rw [hrew]
  have hd := (hasDerivAt_integral_exp_neg_mul zero_le_one
    (by fun_prop : Continuous fun t : ℝ => (1 - t) * t ^ 2)
    (by fun_prop : Continuous fun t : ℝ => t ^ 2) s).const_mul 2
  refine hd.congr_deriv (Eq.symm ?_)
  unfold h0Num2
  have hcongr : ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * t ^ 2 * t ^ 2 * Real.exp (-s * t ^ 2) =
      ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * t ^ 4 * Real.exp (-s * t ^ 2) :=
    setIntegral_congr_fun measurableSet_Icc fun t _ => by rw [mul_assoc (1 - t), ← pow_add]
  rw [hcongr, mul_neg]

private lemma continuous_h0Num : Continuous h0Num :=
  continuous_iff_continuousAt.mpr fun s => (h0Num_hasDerivAt s).continuousAt

private lemma continuous_h0Num2 : Continuous h0Num2 := by
  unfold h0Num2
  exact continuous_const.mul (continuous_setIntegral_Icc_exp_neg_mul
    ((continuous_const.sub continuous_id).mul (continuous_pow 4)) (continuous_pow 2))

private lemma exp_neg_div_six_le_M (s : ℝ) : Real.exp (-s / 6) ≤ M s := by
  rw [M_eq_integral_linear]
  have hlin : 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * (1 - s * (t ^ 2 - 1 / 6)) = 1 := by
    have hrew : (fun t : ℝ => (1 - t) * (1 - s * (t ^ 2 - 1 / 6))) =
        fun t => (1 - t) * ((1 + s / 6) + (-s) * t ^ 2 + 0 * t ^ 4) := funext fun t =>
      congrArg ((1 - t) * ·) (by rw [zero_mul, add_zero, neg_mul, mul_sub, mul_one_div, sub_sub_eq_add_sub, sub_eq_add_neg])
    rw [hrew, integral_linear_poly, zero_div, add_zero, neg_div, ← sub_eq_add_neg, add_sub_cancel_right]
  have hge : 1 ≤ 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * Real.exp (-s * (t ^ 2 - 1 / 6)) := by
    have hcA : Continuous (fun t : ℝ => (1 - t) * (1 - s * (t ^ 2 - 1 / 6))) :=
      (continuous_const.sub continuous_id).mul (continuous_const.sub (continuous_const.mul ((continuous_pow 2).sub continuous_const)))
    have hcB : Continuous (fun t : ℝ => (1 - t) * Real.exp (-s * (t ^ 2 - 1 / 6))) :=
      (continuous_const.sub continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul ((continuous_pow 2).sub continuous_const)))
    calc (1 : ℝ) = 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * (1 - s * (t ^ 2 - 1 / 6)) := hlin.symm
      _ ≤ 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * Real.exp (-s * (t ^ 2 - 1 / 6)) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_Icc_cont hcA) (integrableOn_Icc_cont hcB)
            measurableSet_Icc fun t ht => mul_le_mul_of_nonneg_left
              ((Real.add_one_le_exp (-s * (t ^ 2 - 1 / 6))).trans_eq'
                (by rw [neg_mul, add_comm, ← sub_eq_add_neg])) (sub_nonneg.mpr ht.2)) zero_le_two
  have hmul := mul_le_mul_of_nonneg_left hge (Real.exp_pos (-s / 6)).le
  rw [mul_one, ← mul_assoc, mul_comm (Real.exp (-s / 6)) 2, mul_assoc, ← integral_const_mul] at hmul
  refine hmul.trans_eq (congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Icc fun t _ => ?_))
  rw [← mul_left_comm (1 - t), ← Real.exp_add]
  exact congrArg ((1 - t) * Real.exp ·) (by rw [mul_sub, mul_one_div, ← add_sub_assoc, add_sub_cancel_left])

private lemma M_zero_eq : M 0 = 1 := by
  rw [M_eq_integral_linear]
  have h0 := integral_linear_pow 0
  simpa using h0

/-- Lemma 5.1 (U5): -s/12 ≤ (1/2) log M_s ≤ -s/12 + s^2/60 for all s ≥ 0. -/
lemma spectral_U5 {s : ℝ} (hs : 0 ≤ s) :
    -s / 12 ≤ (1 / 2) * Real.log (M s) ∧ (1 / 2) * Real.log (M s) ≤ -s / 12 + s ^ 2 / 60 := by
  constructor
  · have hlog := Real.log_le_log (Real.exp_pos _) (exp_neg_div_six_le_M s)
    rw [Real.log_exp] at hlog
    refine (mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / 2)).trans_eq' ?_
    rw [one_div_mul_eq_div, div_div, show (6 : ℝ) * 2 = 12 by norm_num]
  · have hle : M s ≤ 1 - s / 6 + s ^ 2 / 30 := by
      rw [M_eq_integral_linear]
      have hm : ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * Real.exp (-s * t ^ 2) ≤
          ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * (1 + (-s) * t ^ 2 + (s ^ 2 / 2) * t ^ 4) :=
        setIntegral_mono_on (integrableOn_Icc_cont (by fun_prop)) (integrableOn_Icc_cont (by fun_prop))
          measurableSet_Icc fun t ht => by
            refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
            rw [show -s * t ^ 2 = -(s * t ^ 2) by rw [neg_mul]]
            refine (exp_neg_le_one_sub_add_sq (mul_nonneg hs (sq_nonneg t))).trans_eq ?_
            rw [sub_eq_add_neg, mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num, div_mul_eq_mul_div]
      refine (mul_le_mul_of_nonneg_left hm zero_le_two).trans_eq ?_
      rw [integral_linear_poly, neg_div, ← sub_eq_add_neg, div_div, show (2 : ℝ) * 15 = 30 by norm_num]
    have hexp : M s ≤ Real.exp (-s / 6 + s ^ 2 / 30) :=
      le_trans hle (by
        have h := Real.add_one_le_exp (-s / 6 + s ^ 2 / 30)
        rwa [show -s / 6 + s ^ 2 / 30 + 1 = 1 - s / 6 + s ^ 2 / 30 by
          rw [neg_div, sub_eq_add_neg (1 : ℝ)]; ac_rfl] at h)
    have hlog := Real.log_le_log (M_pos s) hexp
    rw [Real.log_exp] at hlog
    refine (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [mul_add, one_div_mul_eq_div, div_div, one_div_mul_eq_div, div_div,
      show (6 : ℝ) * 2 = 12 by norm_num, show (30 : ℝ) * 2 = 60 by norm_num]

noncomputable def c4 : ℝ := 7 / (180 * Real.exp 1)

noncomputable def tiltedVar (s : ℝ) : ℝ :=
  (h0Num2 s * M s - (h0Num s) ^ 2) / (M s) ^ 2

private lemma hasDerivAt_h0 (s : ℝ) : HasDerivAt h0 (-tiltedVar s) s := by
  unfold h0 tiltedVar
  have hd := (h0Num_hasDerivAt s).div (M_hasDerivAt s) (ne_of_gt (M_pos s))
  refine hd.congr_deriv (Eq.symm ?_)
  rw [← neg_div, neg_mul, mul_neg, neg_sub, sub_neg_eq_add, sq]; congr 1; rw [sub_eq_add_neg, add_comm]

private lemma continuous_tiltedVar : Continuous tiltedVar := by
  unfold tiltedVar
  exact ((continuous_h0Num2.mul continuous_M).sub (continuous_h0Num.pow 2)).div
    (continuous_M.pow 2) fun s => ne_of_gt (sq_pos_of_pos (M_pos s))

private lemma tiltedVar_ge {s : ℝ} (hs : 0 ≤ s) :
    (7 / 180 : ℝ) * Real.exp (-s) ≤ tiltedVar s := by
  let a : ℝ := h0 s
  have hM_pos : 0 < M s := M_pos s
  have hM_le : M s ≤ 1 := M_le_one hs
  have hident : M s * tiltedVar s =
      2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * (t ^ 2 - a) ^ 2 * Real.exp (-s * t ^ 2) := by
    have hrew : (fun t : ℝ => (1 - t) * (t ^ 2 - a) ^ 2 * Real.exp (-s * t ^ 2)) =
        fun t => ((1 - t) * t ^ 4 * Real.exp (-s * t ^ 2) - 2 * a * ((1 - t) * t ^ 2 * Real.exp (-s * t ^ 2))) +
          a ^ 2 * ((1 - t) * Real.exp (-s * t ^ 2)) := by
      ext t
      rw [sub_sq, ← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num, mul_add, mul_sub, add_mul, sub_mul,
        show (1 - t) * (2 * t ^ 2 * a) * Real.exp (-s * t ^ 2) = 2 * a * ((1 - t) * t ^ 2 * Real.exp (-s * t ^ 2)) by ac_rfl,
        show (1 - t) * a ^ 2 * Real.exp (-s * t ^ 2) = a ^ 2 * ((1 - t) * Real.exp (-s * t ^ 2)) by ac_rfl]
    rw [hrew, integral_add
      (integrableOn_Icc_cont (by fun_prop : Continuous fun t : ℝ => (1 - t) * t ^ 4 * Real.exp (-s * t ^ 2) - 2 * a * ((1 - t) * t ^ 2 * Real.exp (-s * t ^ 2))))
      (integrableOn_Icc_cont (by fun_prop : Continuous fun t : ℝ => a ^ 2 * ((1 - t) * Real.exp (-s * t ^ 2)))),
      integral_sub
        (integrableOn_Icc_cont (by fun_prop : Continuous fun t : ℝ => (1 - t) * t ^ 4 * Real.exp (-s * t ^ 2)))
        (integrableOn_Icc_cont (by fun_prop : Continuous fun t : ℝ => 2 * a * ((1 - t) * t ^ 2 * Real.exp (-s * t ^ 2)))),
      integral_const_mul, integral_const_mul]
    have hM := M_eq_integral_linear s
    have hne : M s ≠ 0 := ne_of_gt hM_pos
    have hrhs : 2 * ((∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * t ^ 4 * Real.exp (-s * t ^ 2)) -
        2 * a * (∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * t ^ 2 * Real.exp (-s * t ^ 2)) +
        a ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * Real.exp (-s * t ^ 2))) =
        h0Num2 s - 2 * a * h0Num s + a ^ 2 * M s := by
      rw [hM]; unfold h0Num h0Num2
      rw [mul_add, mul_sub, mul_left_comm 2 (2 * a), mul_left_comm 2 (a ^ 2)]
    rw [hrhs]; unfold tiltedVar a h0
    rw [← mul_div_assoc, sq (M s), mul_div_mul_left _ _ hne, sub_div, mul_div_cancel_right₀ _ hne,
      div_pow, sq (M s), div_mul_eq_mul_div, mul_div_mul_right _ _ hne,
      show 2 * (h0Num s / M s) * h0Num s = h0Num s ^ 2 / M s + h0Num s ^ 2 / M s by
        rw [two_mul, add_mul, div_mul_eq_mul_div, sq],
      sub_add_eq_sub_sub, sub_add_cancel]
  have hlb_int : Real.exp (-s) * (2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * (t ^ 2 - a) ^ 2) ≤
      2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * (t ^ 2 - a) ^ 2 * Real.exp (-s * t ^ 2) := by
    rw [← mul_assoc, mul_comm (Real.exp (-s)) 2, mul_assoc, ← integral_const_mul]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (integrableOn_Icc_cont (by fun_prop : Continuous fun t : ℝ => Real.exp (-s) * ((1 - t) * (t ^ 2 - a) ^ 2)))
      (integrableOn_Icc_cont (by fun_prop : Continuous fun t : ℝ => (1 - t) * (t ^ 2 - a) ^ 2 * Real.exp (-s * t ^ 2)))
      measurableSet_Icc fun t ht => ?_) zero_le_two
    have ht2 : t ^ 2 ≤ 1 := by simpa [sq] using mul_le_mul ht.2 ht.2 ht.1 zero_le_one
    have hexp : Real.exp (-s) ≤ Real.exp (-s * t ^ 2) :=
      Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (by simpa using mul_le_mul_of_nonneg_left ht2 hs))
    have hnn : 0 ≤ (1 - t) * (t ^ 2 - a) ^ 2 := mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hexp hnn
  have hvar0 : 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * (t ^ 2 - a) ^ 2 = (a - 1 / 6) ^ 2 + 7 / 180 := by
    have hrew : (fun t : ℝ => (1 - t) * (t ^ 2 - a) ^ 2) =
        fun t => (1 - t) * (a ^ 2 + (-2 * a) * t ^ 2 + 1 * t ^ 4) := funext fun t =>
      congrArg ((1 - t) * ·) (by
        rw [sub_sq, ← pow_mul, show (2 : ℕ) * 2 = 4 by rfl, one_mul, neg_mul, neg_mul,
          show 2 * t ^ 2 * a = 2 * a * t ^ 2 by ac_rfl, sub_eq_add_neg, add_right_comm, add_comm (t ^ 4), add_right_comm])
    rw [hrew, integral_linear_poly, sub_sq, neg_mul, neg_div, ← sub_eq_add_neg,
      show (2 * a) / 6 = 2 * a * (1 / 6) by rw [mul_one_div],
      show (1 / 15 : ℝ) = (1 / 6) ^ 2 + 7 / 180 by norm_num, add_assoc]
  have hge_M : (7 / 180 : ℝ) * Real.exp (-s) ≤ M s * tiltedVar s := by
    rw [hident]; rw [hvar0] at hlb_int
    exact le_trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg (a - 1 / 6))) (Real.exp_pos (-s)).le) hlb_int
  have htv_nn : 0 ≤ tiltedVar s :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) hge_M) hM_pos
  exact le_trans hge_M (mul_le_of_le_one_left htv_nn hM_le)

private lemma h0_zero : h0 0 = 1 / 6 := by
  unfold h0 h0Num
  rw [M_zero_eq, div_one]
  have h2 := integral_linear_pow 2
  norm_num at h2
  simpa using h2

private lemma one_sixth_sub_h0_eq (s : ℝ) :
    1 / 6 - h0 s = ∫ u in (0 : ℝ)..s, tiltedVar u := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => -h0 u) (f' := tiltedVar) (a := 0) (b := s)
    (fun u _ => by
      have hd := (hasDerivAt_h0 u).neg
      rw [neg_neg] at hd; exact hd)
    (continuous_tiltedVar.intervalIntegrable 0 s)
  rw [h0_zero] at h
  rw [h, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

private lemma one_sixth_sub_h0_ge_exp {s : ℝ} (hs : 0 ≤ s) :
    (7 / 180 : ℝ) * (1 - Real.exp (-s)) ≤ 1 / 6 - h0 s := by
  rw [one_sixth_sub_h0_eq]
  have hm : ∫ u in (0 : ℝ)..s, (7 / 180 : ℝ) * Real.exp (-u) ≤ ∫ u in (0 : ℝ)..s, tiltedVar u :=
    intervalIntegral.integral_mono_on hs
      ((by fun_prop : Continuous fun u : ℝ => (7 / 180 : ℝ) * Real.exp (-u)).intervalIntegrable 0 s)
      (continuous_tiltedVar.intervalIntegrable 0 s)
      fun u hu => tiltedVar_ge hu.1
  have heval : ∫ u in (0 : ℝ)..s, (7 / 180 : ℝ) * Real.exp (-u) = (7 / 180 : ℝ) * (1 - Real.exp (-s)) := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt (fun x : ℝ => -(7 / 180 : ℝ) * Real.exp (-x)) ((7 / 180 : ℝ) * Real.exp (-u)) u := fun u _ => by
      have hid : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
      have h1 := (hid.neg.exp).const_mul (-(7 / 180 : ℝ))
      refine h1.congr_deriv (Eq.symm ?_); simp only [Pi.neg_apply]; norm_num
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ => (7 / 180 : ℝ) * Real.exp (-u)).intervalIntegrable 0 s)
    rw [h, neg_zero, Real.exp_zero, mul_one, mul_sub, mul_one, neg_mul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  exact heval ▸ hm

/-- Lemma 5.1 (U4): 1/6 - h_0(s) ≥ c4 * min(s, 1) for all s > 0. -/
lemma spectral_U4 {s : ℝ} (hs : 0 < s) : c4 * min s 1 ≤ 1 / 6 - h0 s := by
  rw [one_sixth_sub_h0_eq]
  have h1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c4 * t ≤ ∫ u in (0 : ℝ)..t, tiltedVar u := fun t ht0 ht1 => by
    have hm : ∫ _u in (0 : ℝ)..t, c4 ≤ ∫ u in (0 : ℝ)..t, tiltedVar u :=
      intervalIntegral.integral_mono_on ht0 intervalIntegrable_const
        (continuous_tiltedVar.intervalIntegrable 0 t) fun u hu => by
          have hc4 : c4 = (7 / 180 : ℝ) * Real.exp (-1) := by
            unfold c4; rw [Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
          rw [hc4]
          exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (le_trans hu.2 ht1))) (by positivity))
            (tiltedVar_ge hu.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hm
  by_cases hs1 : s ≤ 1
  · rw [min_eq_left hs1]; exact h1 s hs.le hs1
  · push Not at hs1
    rw [min_eq_right hs1.le, mul_one]
    have hsplit : ∫ u in (0 : ℝ)..s, tiltedVar u =
        (∫ u in (0 : ℝ)..1, tiltedVar u) + ∫ u in (1 : ℝ)..s, tiltedVar u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (continuous_tiltedVar.intervalIntegrable 0 1) (continuous_tiltedVar.intervalIntegrable 1 s)).symm
    have htail : 0 ≤ ∫ u in (1 : ℝ)..s, tiltedVar u :=
      intervalIntegral.integral_nonneg hs1.le fun u hu =>
        le_trans (by positivity) (tiltedVar_ge (by have := hu.1; positivity))
    have h01 := h1 1 zero_le_one le_rfl
    rw [hsplit]; exact le_add_of_le_of_nonneg (by simpa using h01) htail

noncomputable def T1 (s : ℝ) : ℝ := s / 12 + (1 / 2) * Real.log (M s)

private lemma T1_hasDerivAt (s : ℝ) : HasDerivAt T1 (1 / 12 - h0 s / 2) s := by
  unfold T1 h0
  have h1 : HasDerivAt (fun x : ℝ => x / 12) (1 / 12) s := (hasDerivAt_id s).div_const 12
  have h2 := ((M_hasDerivAt s).log (ne_of_gt (M_pos s))).const_mul (1 / 2 : ℝ)
  refine (h1.add h2).congr_deriv (Eq.symm ?_)
  rw [neg_div, mul_neg, one_div_mul_eq_div, ← sub_eq_add_neg]

private lemma T1_monotoneOn : MonotoneOn T1 (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ => (T1_hasDerivAt s).continuousAt.continuousWithinAt)
    (fun s _ => (T1_hasDerivAt s).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [interior_Ici] at hs
  rw [(T1_hasDerivAt s).deriv]
  have hge0 : 0 ≤ 1 / 6 - h0 s := le_trans
    (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Set.mem_Ioi.mp hs).le))))
    (one_sixth_sub_h0_ge_exp (le_of_lt (Set.mem_Ioi.mp hs)))
  rw [show (1 / 12 : ℝ) - h0 s / 2 = (1 / 6 - h0 s) / 2 by rw [sub_div]; norm_num]
  exact div_nonneg hge0 zero_le_two

private lemma phi_eq_cosh (s w : ℝ) :
    phi s w = 2 * ∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * t ^ 2) * Real.cosh (2 * s * w * t) := by
  unfold phi psi
  rw [setIntegral_Icc_eq_interval zero_le_one]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun y => Real.exp (-s * (1 / 2 + w - y) ^ 2)) (1 / 2 : ℝ) (a := -1 / 2) (b := 1 / 2)
  have h1 : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
  have h2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [h1, h2] at hshift
  rw [← hshift, ← intervalIntegral.integral_const_mul]
  have hmerge : ∀ t : ℝ, Real.exp (s * w ^ 2) * Real.exp (-s * (1 / 2 + w - (t + 1 / 2)) ^ 2) =
      Real.exp (-s * t ^ 2) * Real.exp (2 * s * w * t) := fun t => by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [show (1 / 2 : ℝ) + w - (t + 1 / 2) = w - t by rw [add_comm t (1 / 2), add_sub_add_left_eq_sub],
      sub_sq, mul_add, mul_sub, neg_mul, neg_mul, neg_mul,
      show s * (2 * w * t) = 2 * s * w * t by ac_rfl,
      sub_neg_eq_add, ← add_assoc (s * w ^ 2), ← add_assoc (s * w ^ 2), add_neg_cancel, zero_add, add_comm]
  simp_rw [hmerge]
  have hcont : Continuous (fun t : ℝ => Real.exp (-s * t ^ 2) * Real.exp (2 * s * w * t)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1 / 2) 0) (hcont.intervalIntegrable 0 (1 / 2))]
  have hneg : ∫ t in (-1 / 2 : ℝ)..0, Real.exp (-s * t ^ 2) * Real.exp (2 * s * w * t) =
      ∫ t in (0 : ℝ)..(1 / 2), Real.exp (-s * t ^ 2) * Real.exp (-(2 * s * w * t)) := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => Real.exp (-s * t ^ 2) * Real.exp (2 * s * w * t)) (a := 0) (b := 1 / 2)
    rw [neg_zero, show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => by rw [neg_sq, mul_neg]
  rw [hneg, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-s * t ^ 2) * Real.exp (-(2 * s * w * t))).intervalIntegrable 0 (1 / 2))
    (hcont.intervalIntegrable 0 (1 / 2)),
    setIntegral_Icc_eq_interval (by positivity), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Real.cosh_eq, ← mul_add, mul_left_comm 2, mul_div_cancel₀ _ two_ne_zero, add_comm]

private lemma phi_pos (s w : ℝ) : 0 < phi s w := mul_pos (Real.exp_pos _) (psi_pos _ _)

private lemma phi_zero_eq (s : ℝ) : phi s 0 = psi s (1 / 2) := by simp [phi]

private lemma phi_half_eq (s : ℝ) : phi s (1 / 2) = Real.exp (s / 4) * psi s 0 := by
  unfold phi
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h2 : s * (1 / 2 : ℝ) ^ 2 = s / 4 := by rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, mul_one_div]
  rw [h1, h2, ← psi_symm s 0, sub_zero]

private lemma phi_hasDerivAt (s w : ℝ) :
    HasDerivAt (phi s)
      (4 * s * ∫ t in Set.Icc (0 : ℝ) (1 / 2), t * Real.exp (-s * t ^ 2) * Real.sinh (2 * s * w * t)) w := by
  have hrew : phi s = fun u =>
      (∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * t ^ 2) * Real.exp (-u * (-2 * s * t))) +
      (∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * t ^ 2) * Real.exp (-u * (2 * s * t))) := by
    ext u
    rw [phi_eq_cosh, ← integral_add
      (integrableOn_Icc_cont (by fun_prop : Continuous fun t : ℝ => Real.exp (-s * t ^ 2) * Real.exp (-u * (-2 * s * t))))
      (integrableOn_Icc_cont (by fun_prop : Continuous fun t : ℝ => Real.exp (-s * t ^ 2) * Real.exp (-u * (2 * s * t)))),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [Real.cosh_eq, mul_left_comm 2, mul_div_cancel₀ _ two_ne_zero, mul_add,
      show -u * (-2 * s * t) = 2 * s * u * t by rw [neg_mul, neg_mul, neg_mul, mul_neg, neg_neg]; ac_rfl,
      show -u * (2 * s * t) = -(2 * s * u * t) by rw [neg_mul]; ac_rfl]
  rw [hrew]
  have hd1 := hasDerivAt_integral_exp_neg_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-s * t ^ 2))
    (by fun_prop : Continuous fun t : ℝ => -2 * s * t) w
  have hd2 := hasDerivAt_integral_exp_neg_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-s * t ^ 2))
    (by fun_prop : Continuous fun t : ℝ => 2 * s * t) w
  refine (hd1.add hd2).congr_deriv (Eq.symm ?_)
  rw [← integral_neg, ← integral_neg, ← integral_add
    (integrableOn_Icc_cont (by fun_prop : Continuous fun t : ℝ => -(Real.exp (-s * t ^ 2) * (-2 * s * t) * Real.exp (-w * (-2 * s * t)))))
    (integrableOn_Icc_cont (by fun_prop : Continuous fun t : ℝ => -(Real.exp (-s * t ^ 2) * (2 * s * t) * Real.exp (-w * (2 * s * t))))),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  rw [Real.sinh_eq,
    show -w * (-2 * s * t) = 2 * s * w * t by rw [neg_mul, neg_mul, neg_mul, mul_neg, neg_neg]; ac_rfl,
    show -w * (2 * s * t) = -(2 * s * w * t) by rw [neg_mul]; ac_rfl,
    show 4 * s * (t * Real.exp (-s * t ^ 2) * ((Real.exp (2 * s * w * t) - Real.exp (-(2 * s * w * t))) / 2)) =
      (2 * s * t * Real.exp (-s * t ^ 2)) * (Real.exp (2 * s * w * t) - Real.exp (-(2 * s * w * t))) by
      rw [← mul_div_assoc, ← mul_div_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc 2 2, mul_assoc 2,
        mul_div_cancel_left₀ _ two_ne_zero]; ac_rfl,
    neg_mul (2 : ℝ), neg_mul (2 * s), mul_neg (Real.exp _), neg_mul, neg_mul, neg_neg, ← sub_eq_add_neg,
    mul_sub]
  congr 1 <;> ac_rfl

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (le_trans (neg_nonpos.mpr hx) hx))) zero_le_two

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (lt_trans (neg_lt_zero.mpr hx) hx))) zero_lt_two

private lemma hasDerivAt_cosh' (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have heq : Real.cosh = fun u => (Real.exp u + Real.exp (-u)) / 2 := funext Real.cosh_eq
  rw [heq, Real.sinh_eq]
  refine (((Real.hasDerivAt_exp x).add (hasDerivAt_id x).neg.exp).div_const 2).congr_deriv (Eq.symm ?_)
  simp only [Pi.neg_apply]; rw [mul_neg]; ac_rfl

private lemma hasDerivAt_sinh' (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have heq : Real.sinh = fun u => (Real.exp u - Real.exp (-u)) / 2 := funext Real.sinh_eq
  rw [heq, Real.cosh_eq]
  refine (((Real.hasDerivAt_exp x).sub (hasDerivAt_id x).neg.exp).div_const 2).congr_deriv (Eq.symm ?_)
  simp only [Pi.neg_apply]; norm_num

private lemma phi_deriv_nonneg {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) :
    0 ≤ 4 * s * ∫ t in Set.Icc (0 : ℝ) (1 / 2), t * Real.exp (-s * t ^ 2) * Real.sinh (2 * s * w * t) :=
  mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun t ht =>
    mul_nonneg (mul_nonneg ht.1 (Real.exp_pos _).le) (sinh_nonneg_of_nonneg (by positivity [ht.1])))

private lemma phi_strictMonoOn {s : ℝ} (hs : 0 < s) : StrictMonoOn (phi s) (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (fun w _ => (phi_hasDerivAt s w).continuousAt.continuousWithinAt) fun w hw => ?_
  rw [interior_Icc] at hw; rw [(phi_hasDerivAt s w).deriv]
  refine mul_pos (by positivity) (integral_Icc_pos_of_cont (c := 1 / 4) (by norm_num) (by fun_prop)
    (fun t ht => mul_nonneg (mul_nonneg ht.1 (Real.exp_pos _).le)
      (sinh_nonneg_of_nonneg (by positivity [ht.1, hw.1.le])))
    ⟨by norm_num, by norm_num⟩ (mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
      (sinh_pos_of_pos (by positivity [hw.1]))))

private lemma cosh_le_exp_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ t * Real.cosh t - Real.sinh t := fun t ht => by
    let p : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
    have hd : ∀ u : ℝ, HasDerivAt p (u * Real.sinh u) u := fun u => by
      have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
      have h1 := (hid.mul (hasDerivAt_cosh' u)).sub (hasDerivAt_sinh' u)
      refine h1.congr_deriv (Eq.symm ?_); norm_num
    have hmono : MonotoneOn p (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u hu => by
          rw [interior_Ici] at hu; rw [(hd u).deriv]
          exact mul_nonneg (le_of_lt (Set.mem_Ioi.mp hu)) (sinh_nonneg_of_nonneg (le_of_lt (Set.mem_Ioi.mp hu)))
    have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simpa [p] using hge
  let q : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
  have hdq : ∀ u : ℝ, HasDerivAt q (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := fun u => by
    have h1 : HasDerivAt (fun v : ℝ => -(v ^ 2 / 2)) (-u) u :=
      (((hasDerivAt_pow 2 u).div_const 2).neg).congr_deriv (Eq.symm (by norm_num))
    have h2 := (h1.exp).mul (hasDerivAt_cosh' u)
    refine h2.congr_deriv (Eq.symm ?_)
    rw [mul_sub, mul_neg, neg_mul, sub_eq_add_neg, add_comm, mul_assoc]
  have hanti : AntitoneOn q (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ => (hdq u).continuousAt.continuousWithinAt)
      (fun u _ => (hdq u).differentiableAt.differentiableWithinAt) fun u hu => by
        rw [interior_Ici] at hu; rw [(hdq u).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (sub_nonneg.mp (hp u (le_of_lt (Set.mem_Ioi.mp hu)))))
  have hle := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [q, sq, mul_zero, zero_div, neg_zero, Real.exp_zero, Real.cosh_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (x ^ 2 / 2)).le
  rw [← mul_assoc, ← Real.exp_add, show x ^ 2 / 2 + -(x * x / 2) = 0 by rw [sq, add_neg_cancel], Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- Lemma 5.1 (U3): 0 < log φ_s(1/2) - log φ_s(0) ≤ (1/4) min(s^2, s) for all s > 0. -/
lemma spectral_U3 {s : ℝ} (hs : 0 < s) :
    0 < Real.log (phi s (1 / 2)) - Real.log (phi s 0) ∧
    Real.log (phi s (1 / 2)) - Real.log (phi s 0) ≤ (1 / 4) * min (s ^ 2) s := by
  constructor
  · exact sub_pos.mpr (Real.log_lt_log (phi_pos s 0)
      (phi_strictMonoOn hs (left_mem_Icc.mpr (by positivity)) (right_mem_Icc.mpr (by positivity)) (by positivity)))
  · have h1 : Real.log (phi s (1 / 2)) - Real.log (phi s 0) ≤ s ^ 2 / 8 := by
      have hle : phi s (1 / 2) ≤ Real.exp (s ^ 2 / 8) * phi s 0 := by
        rw [phi_eq_cosh, phi_eq_cosh]
        have hm : ∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * t ^ 2) * Real.cosh (2 * s * (1 / 2) * t) ≤
            ∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (s ^ 2 / 8) * (Real.exp (-s * t ^ 2) * Real.cosh (2 * s * 0 * t)) :=
          setIntegral_mono_on
            (integrableOn_Icc_cont (by fun_prop : Continuous fun t : ℝ => Real.exp (-s * t ^ 2) * Real.cosh (2 * s * (1 / 2) * t)))
            (integrableOn_Icc_cont (by fun_prop : Continuous fun t : ℝ => Real.exp (s ^ 2 / 8) * (Real.exp (-s * t ^ 2) * Real.cosh (2 * s * 0 * t))))
            measurableSet_Icc fun t ht => by
              rw [show 2 * s * (1 / 2) * t = s * t by
                  rw [mul_right_comm 2 s (1 / 2), show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul],
                show 2 * s * 0 * t = 0 by norm_num, Real.cosh_zero, mul_one]
              have hch : Real.cosh (s * t) ≤ Real.exp (s ^ 2 / 8) :=
                le_trans (cosh_le_exp_sq_div_two (mul_nonneg hs.le ht.1))
                  (Real.exp_le_exp.mpr (by
                    have ht2 : t ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ ht.1 ht.2 2).trans_eq (by norm_num)
                    rw [mul_pow]
                    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 (sq_nonneg s)) zero_le_two
                    exact hmul.trans_eq (by rw [mul_one_div, div_div, show (4 : ℝ) * 2 = 8 by norm_num])))
              rw [mul_comm (Real.exp (s ^ 2 / 8))]
              exact mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le
        rw [integral_const_mul] at hm
        exact (mul_le_mul_of_nonneg_left hm zero_le_two).trans_eq (mul_left_comm 2 _ _)
      have hlog := Real.log_le_log (phi_pos s (1 / 2)) hle
      rw [Real.log_mul (Real.exp_pos _).ne' (phi_pos s 0).ne', Real.log_exp] at hlog
      exact sub_le_iff_le_add.mpr hlog
    have h2 : Real.log (phi s (1 / 2)) - Real.log (phi s 0) ≤ s / 4 := by
      have hle : phi s (1 / 2) ≤ Real.exp (s / 4) * phi s 0 := by
        rw [phi_half_eq, phi_zero_eq]
        exact mul_le_mul_of_nonneg_left (psi_zero_le_psi hs ⟨by positivity, by norm_num⟩) (Real.exp_pos _).le
      have hlog := Real.log_le_log (phi_pos s (1 / 2)) hle
      rw [Real.log_mul (Real.exp_pos _).ne' (phi_pos s 0).ne', Real.log_exp] at hlog
      exact sub_le_iff_le_add.mpr hlog
    rcases le_total (s ^ 2) s with h | h
    · rw [min_eq_left h]
      exact le_trans h1 ((div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num) (by norm_num : (4 : ℝ) ≤ 8)).trans_eq (one_div_mul_eq_div _ _).symm)
    · rw [min_eq_right h]
      exact h2.trans_eq (one_div_mul_eq_div _ _).symm

private lemma logPhi_eq_two_integral_phi (s : ℝ) :
    logPhi s = 2 * ∫ w in Set.Icc (0 : ℝ) (1 / 2), Real.log (phi s w) := by
  unfold logPhi
  have hlog_phi : ∀ w : ℝ, Real.log (phi s w) = s * w ^ 2 + Real.log (psi s (1 / 2 + w)) := fun w => by
    unfold phi; rw [Real.log_mul (Real.exp_pos _).ne' (psi_pos _ _).ne', Real.log_exp]
  simp_rw [hlog_phi]
  have hcont_l : Continuous (fun w : ℝ => Real.log (psi s (1 / 2 + w))) :=
    ((continuous_psi s).comp (continuous_const.add continuous_id)).log fun w => (psi_pos _ _).ne'
  rw [integral_add (integrableOn_Icc_cont (by fun_prop : Continuous fun w : ℝ => s * w ^ 2))
    (integrableOn_Icc_cont hcont_l)]
  have hw2 : 2 * ∫ w in Set.Icc (0 : ℝ) (1 / 2), s * w ^ 2 = s / 12 := by
    rw [setIntegral_Icc_eq_interval (by positivity)]
    have hd : ∀ w ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun x : ℝ => s * x ^ 3 / 3) (s * w ^ 2) w := fun w _ =>
      (((hasDerivAt_pow 3 w).const_mul s).div_const 3).congr_deriv (Eq.symm (by
        rw [show (3 : ℕ) - 1 = 2 by rfl, Nat.cast_ofNat, mul_left_comm s 3, mul_div_cancel_left₀ _ (by norm_num)]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun w : ℝ => s * w ^ 2).intervalIntegrable 0 (1 / 2)),
      zero_pow (by norm_num), mul_zero, zero_div, sub_zero, show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num,
      mul_one_div, div_div, show (8 : ℝ) * 3 = 24 by norm_num, ← mul_div_assoc, mul_comm 2 s, mul_div_assoc,
      show (2 : ℝ) / 24 = 1 / 12 by norm_num, mul_one_div]
  have hsym : ∫ u in Set.Icc (0 : ℝ) 1, Real.log (psi s u) =
      2 * ∫ w in Set.Icc (0 : ℝ) (1 / 2), Real.log (psi s (1 / 2 + w)) :=
    integral_Icc_zero_one_symm_shift ((continuous_psi s).log fun u => (psi_pos _ _).ne') (fun u => by rw [psi_symm])
  rw [mul_add, hw2, hsym]

noncomputable def G1 (s : ℝ) : ℝ :=
  Real.log (M s) - ∫ u in Set.Icc (0 : ℝ) 1, Real.log (psi s u)

private lemma logPhi_sub_half_log_M_eq (s : ℝ) :
    logPhi s - (1 / 2) * Real.log (M s) = T1 s - G1 s := by
  unfold logPhi T1 G1
  rw [show Real.log (M s) - ∫ u in Set.Icc (0 : ℝ) 1, Real.log (psi s u) =
      ((1 / 2) * Real.log (M s) + (1 / 2) * Real.log (M s)) - ∫ u in Set.Icc (0 : ℝ) 1, Real.log (psi s u) by
        rw [← add_mul, add_halves, one_mul],
    sub_sub_eq_add_sub, add_right_comm (s / 12) ((1 / 2) * Real.log (M s)),
    sub_add_eq_sub_sub, add_sub_cancel_right]

private lemma M_antitone {a b : ℝ} (hab : a ≤ b) : M b ≤ M a := by
  rw [M_eq_integral_linear, M_eq_integral_linear]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_Icc_cont (by fun_prop)) (integrableOn_Icc_cont (by fun_prop))
    measurableSet_Icc fun t ht =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) (sq_nonneg t))) (sub_nonneg.mpr ht.2)) zero_le_two

private lemma psi_half_eq_two_integral (s : ℝ) :
    psi s (1 / 2) = 2 * ∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * t ^ 2) := by
  rw [← phi_zero_eq, phi_eq_cosh]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun t _ => by simp

private lemma integral_centered_sq :
    ∫ u in Set.Icc (0 : ℝ) 1, (u - 1 / 2) ^ 2 = 1 / 12 := by
  rw [setIntegral_Icc_eq_interval zero_le_one]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => (x - 1 / 2) ^ 3 / 3) ((u - 1 / 2) ^ 2) u := fun u _ => by
    have hid : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
    refine (((hid.sub_const (1 / 2 : ℝ)).pow 3).div_const 3).congr_deriv (Eq.symm ?_); norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun u : ℝ => (u - 1 / 2) ^ 2).intervalIntegrable 0 1)]
  norm_num

private lemma integral_centered_sq_var :
    ∫ u in Set.Icc (0 : ℝ) 1, ((u - 1 / 2) ^ 2 - 1 / 12) ^ 2 = 1 / 180 := by
  rw [setIntegral_Icc_eq_interval zero_le_one]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (x - 1 / 2) ^ 5 / 5 - (x - 1 / 2) ^ 3 / 18 + (x - 1 / 2) / 144)
        (((u - 1 / 2) ^ 2 - 1 / 12) ^ 2) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := by simpa using (hasDerivAt_id u).sub_const (1 / 2 : ℝ)
    have h5 := (h1.pow 5).div_const 5
    have h3 := (h1.pow 3).div_const 18
    have h0 := h1.div_const 144
    refine ((h5.sub h3).add h0).congr_deriv (Eq.symm ?_)
    simp only [Nat.cast_ofNat, mul_one, show (5 : ℕ) - 1 = 4 from rfl, show (3 : ℕ) - 1 = 2 from rfl]
    rw [mul_div_cancel_left₀ _ (by norm_num : (5 : ℝ) ≠ 0), sub_sq, ← pow_mul, show (2 : ℕ) * 2 = 4 by rfl,
      mul_div_right_comm 3, mul_right_comm 2 _ (1 / 12 : ℝ), show (2 : ℝ) * (1 / 12) = 3 / 18 by norm_num,
      show (1 / 12 : ℝ) ^ 2 = 1 / 144 by norm_num]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun u : ℝ => ((u - 1 / 2) ^ 2 - 1 / 12) ^ 2).intervalIntegrable 0 1)]
  norm_num

private lemma var_eq_half_double_integral_Icc {h : ℝ → ℝ} (hh : Continuous h) :
    (∀ u : ℝ, ∫ v in Set.Icc (0 : ℝ) 1, (h u - h v) ^ 2 =
      (h u - ∫ v in Set.Icc (0 : ℝ) 1, h v) ^ 2 + ∫ v in Set.Icc (0 : ℝ) 1, (h v - ∫ w in Set.Icc (0 : ℝ) 1, h w) ^ 2) ∧
    2 * ∫ u in Set.Icc (0 : ℝ) 1, (h u - ∫ v in Set.Icc (0 : ℝ) 1, h v) ^ 2 =
      ∫ u in Set.Icc (0 : ℝ) 1, ∫ v in Set.Icc (0 : ℝ) 1, (h u - h v) ^ 2 := by
  let m : ℝ := ∫ v in Set.Icc (0 : ℝ) 1, h v
  have h1 : ∀ u : ℝ, ∫ v in Set.Icc (0 : ℝ) 1, (h u - h v) ^ 2 =
      (h u - m) ^ 2 + ∫ v in Set.Icc (0 : ℝ) 1, (h v - m) ^ 2 := fun u => by
    have hrew : ∀ v : ℝ, (h u - h v) ^ 2 = ((h u - m) ^ 2 - 2 * (h u - m) * (h v - m)) + (h v - m) ^ 2 := fun v => by
      rw [show h u - h v = (h u - m) - (h v - m) from (sub_sub_sub_cancel_right _ _ _).symm, sub_sq, mul_assoc 2]
    simp_rw [hrew]
    have hi1 : IntegrableOn (fun _v : ℝ => (h u - m) ^ 2) (Set.Icc 0 1) volume := integrableOn_Icc_const 0 1 _
    have hi2 : IntegrableOn (fun v : ℝ => 2 * (h u - m) * (h v - m)) (Set.Icc 0 1) volume :=
      (integrableOn_Icc_cont (hh.sub continuous_const)).const_mul _
    have hi12 : IntegrableOn (fun v : ℝ => (h u - m) ^ 2 - 2 * (h u - m) * (h v - m)) (Set.Icc 0 1) volume := hi1.sub hi2
    have hi3 : IntegrableOn (fun v : ℝ => (h v - m) ^ 2) (Set.Icc 0 1) volume :=
      integrableOn_Icc_cont ((hh.sub continuous_const).pow 2)
    have hzero : ∫ v in Set.Icc (0 : ℝ) 1, (h v - m) = 0 := by
      rw [integral_sub (integrableOn_Icc_cont hh) (integrableOn_Icc_const 0 1 m), integral_Icc_zero_one_const, sub_self]
    rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul, hzero, mul_zero, sub_zero, integral_Icc_zero_one_const]
  refine ⟨h1, ?_⟩
  simp_rw [h1]
  have hi_u : IntegrableOn (fun u : ℝ => (h u - m) ^ 2) (Set.Icc 0 1) volume :=
    integrableOn_Icc_cont ((hh.sub continuous_const).pow 2)
  rw [integral_add hi_u (integrableOn_Icc_const 0 1 _), integral_Icc_zero_one_const, two_mul]

private noncomputable def MpolySum (n : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-s) ^ k / ((k.factorial : ℝ) * (2 * (k : ℝ) + 1) * ((k : ℝ) + 1))

private lemma continuous_altPoly_sq (n : ℕ) (s : ℝ) :
    Continuous (fun t : ℝ => alternatingExpPoly n (s * t ^ 2)) := by
  unfold alternatingExpPoly; fun_prop

private lemma alternatingExpPoly_mul_sq (n : ℕ) (s t : ℝ) :
    alternatingExpPoly n (s * t ^ 2) =
      ∑ k ∈ Finset.range n, ((-s) ^ k / (k.factorial : ℝ)) * t ^ (2 * k) := by
  unfold alternatingExpPoly
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← neg_mul, mul_pow, ← pow_mul, mul_comm 2 k, mul_div_right_comm]

private lemma M_ge_MpolySum (m : ℕ) {s : ℝ} (hs : 0 ≤ s) : MpolySum (2 * m) s ≤ M s := by
  rw [M_eq_integral_linear]
  have hpw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * alternatingExpPoly (2 * m) (s * t ^ 2) ≤ (1 - t) * Real.exp (-s * t ^ 2) := fun t ht => by
    rw [show -s * t ^ 2 = -(s * t ^ 2) by norm_num]
    exact mul_le_mul_of_nonneg_left (alternatingExpPoly_even_le_exp_neg m (by positivity)) (sub_nonneg.mpr ht.2)
  have hmono : 2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * alternatingExpPoly (2 * m) (s * t ^ 2) ≤
      2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * Real.exp (-s * t ^ 2) :=
    mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (integrableOn_Icc_cont ((continuous_const.sub continuous_id).mul (continuous_altPoly_sq (2 * m) s)))
      (integrableOn_Icc_cont (by fun_prop)) measurableSet_Icc hpw) zero_le_two
  refine le_trans ?_ hmono
  have hrew : ∀ t : ℝ, (1 - t) * alternatingExpPoly (2 * m) (s * t ^ 2) =
      ∑ k ∈ Finset.range (2 * m), ((-s) ^ k / (k.factorial : ℝ)) * ((1 - t) * t ^ (2 * k)) := fun t => by
    rw [alternatingExpPoly_mul_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  simp_rw [hrew]
  rw [integral_finset_sum' _ fun k _ => integrableOn_Icc_cont (by fun_prop), Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [integral_const_mul,
    show 2 * ((-s) ^ k / (k.factorial : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * t ^ (2 * k)) =
      ((-s) ^ k / (k.factorial : ℝ)) * (2 * ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * t ^ (2 * k)) by ac_rfl,
    integral_linear_pow (2 * k), Nat.cast_mul, Nat.cast_ofNat]
  have heq : 2 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) = 1 / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) := by
    rw [show 2 * (k : ℝ) + 2 = 2 * ((k : ℝ) + 1) by rw [mul_add, mul_one], ← mul_assoc,
      mul_comm (2 * (k : ℝ) + 1) 2, mul_assoc, div_mul_eq_div_div, div_self two_ne_zero]
  rw [heq, mul_one_div, div_div, mul_assoc]

private def altNum : ℕ → ℤ → ℕ → ℤ
  | 0, _, _ => 1
  | k + 1, a, b => altNum k a b * ((b : ℤ) * (k + 1)) + (-a) ^ (k + 1)

private def altDen (k b : ℕ) : ℕ := b ^ k * k.factorial

private lemma altNum_div_eq (k : ℕ) (a : ℤ) {b : ℕ} (hb : b ≠ 0) :
    (altNum k a b : ℝ) / (altDen k b : ℝ) = alternatingExpPoly (k + 1) ((a : ℝ) / (b : ℝ)) := by
  induction k with
  | zero => simp [altNum, altDen, alternatingExpPoly]
  | succ k ih =>
    have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    have hstep_ne : (b : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
    have hden_succ : (altDen (k + 1) b : ℝ) = (altDen k b : ℝ) * ((b : ℝ) * ((k : ℝ) + 1)) := by
      simp only [altDen, pow_succ, Nat.factorial_succ]; push_cast; ac_rfl
    unfold alternatingExpPoly at ih ⊢
    rw [Finset.sum_range_succ, ← ih, altNum]
    push_cast
    rw [add_div, hden_succ, mul_div_mul_right _ _ hstep_ne]
    congr 1
    rw [← neg_div, div_pow, div_div, mul_comm ((b : ℝ) ^ (k + 1))]
    simp only [altDen, pow_succ, Nat.factorial_succ]; push_cast; congr 1; ac_rfl

private def mProd : ℕ → ℕ
  | 0 => 1
  | k + 1 => mProd k * ((2 * k + 3) * (k + 2))

private def mNum : ℕ → ℤ → ℕ → ℤ
  | 0, _, _ => 1
  | k + 1, a, b => mNum k a b * ((b : ℤ) * (k + 1) * ((2 * k + 3) * (k + 2))) + (-a) ^ (k + 1) * (mProd k : ℤ)

private def mDen (k b : ℕ) : ℕ := b ^ k * k.factorial * mProd k

private lemma mProd_pos (k : ℕ) : 0 < mProd k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos ih (by positivity)

private lemma mNum_div_eq (k : ℕ) (a : ℤ) {b : ℕ} (hb : b ≠ 0) :
    (mNum k a b : ℝ) / (mDen k b : ℝ) = MpolySum (k + 1) ((a : ℝ) / (b : ℝ)) := by
  induction k with
  | zero => simp [mNum, mDen, mProd, MpolySum]
  | succ k ih =>
    have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    have hmp_pos : (0 : ℝ) < (mProd k : ℝ) := Nat.cast_pos.mpr (mProd_pos k)
    have hstep_ne : (b : ℝ) * ((k : ℝ) + 1) * ((2 * (k : ℝ) + 3) * ((k : ℝ) + 2)) ≠ 0 := by positivity
    have hden_nat : mDen (k + 1) b = mDen k b * (b * (k + 1) * ((2 * k + 3) * (k + 2))) := by
      simp only [mDen, mProd, pow_succ, Nat.factorial_succ]; ac_rfl
    have hden_succ : (mDen (k + 1) b : ℝ) =
        (mDen k b : ℝ) * ((b : ℝ) * ((k : ℝ) + 1) * ((2 * (k : ℝ) + 3) * ((k : ℝ) + 2))) := by
      exact_mod_cast hden_nat
    unfold MpolySum at ih ⊢
    rw [Finset.sum_range_succ, ← ih, mNum]
    push_cast
    rw [add_div, hden_succ, mul_div_mul_right _ _ hstep_ne]
    congr 1
    have hden2 : mDen k b * (b * (k + 1) * ((2 * k + 3) * (k + 2))) =
        (b ^ (k + 1) * ((k + 1).factorial * (2 * (k + 1) + 1) * (k + 1 + 1))) * mProd k := by
      have h1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      have h2 : k + 1 + 1 = k + 2 := by omega
      rw [h1, h2]; simp only [mDen, pow_succ, Nat.factorial_succ]; ac_rfl
    have hden2R : (mDen k b : ℝ) * ((b : ℝ) * ((k : ℝ) + 1) * ((2 * (k : ℝ) + 3) * ((k : ℝ) + 2))) =
        ((b : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1))) *
          (mProd k : ℝ) := by
      exact_mod_cast hden2
    rw [hden2R, mul_div_mul_right _ _ hmp_pos.ne', ← neg_div, div_pow, div_div]
    push_cast; rfl

private lemma rat_le_alt {p q a b k : ℕ} (hq : 0 < q) (hb : b ≠ 0)
    (h : (p : ℤ) * (altDen k b : ℤ) ≤ altNum k (a : ℤ) b * (q : ℤ)) :
    (p : ℝ) / (q : ℝ) ≤ alternatingExpPoly (k + 1) ((a : ℝ) / (b : ℝ)) := by
  have h1 := altNum_div_eq k (a : ℤ) hb
  rw [Int.cast_natCast] at h1
  rw [← h1, div_le_div_iff₀ (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr (by unfold altDen; positivity))]
  exact_mod_cast h

private lemma alt_le_rat {p q a b k : ℕ} (hq : 0 < q) (hb : b ≠ 0)
    (h : altNum k (a : ℤ) b * (q : ℤ) ≤ (p : ℤ) * (altDen k b : ℤ)) :
    alternatingExpPoly (k + 1) ((a : ℝ) / (b : ℝ)) ≤ (p : ℝ) / (q : ℝ) := by
  have h1 := altNum_div_eq k (a : ℤ) hb
  rw [Int.cast_natCast] at h1
  rw [← h1, div_le_div_iff₀ (Nat.cast_pos.mpr (by unfold altDen; positivity)) (Nat.cast_pos.mpr hq)]
  exact_mod_cast h

private lemma alt_le_mpoly {a1 b1 k1 a2 b2 k2 : ℕ} (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (h : altNum k1 (a1 : ℤ) b1 * (mDen k2 b2 : ℤ) ≤ mNum k2 (a2 : ℤ) b2 * (altDen k1 b1 : ℤ)) :
    alternatingExpPoly (k1 + 1) ((a1 : ℝ) / (b1 : ℝ)) ≤ MpolySum (k2 + 1) ((a2 : ℝ) / (b2 : ℝ)) := by
  have h1 := altNum_div_eq k1 (a1 : ℤ) hb1
  have h2 := mNum_div_eq k2 (a2 : ℤ) hb2
  rw [Int.cast_natCast] at h1 h2
  rw [← h1, ← h2, div_le_div_iff₀ (Nat.cast_pos.mpr (by unfold altDen; positivity))
      (Nat.cast_pos.mpr (Nat.mul_pos (by positivity) (mProd_pos k2)))]
  exact_mod_cast h

private lemma T1_ge_exp {s : ℝ} (hs : 0 ≤ s) :
    (7 / 360 : ℝ) * (s - 1 + Real.exp (-s)) ≤ T1 s := by
  let g : ℝ → ℝ := fun u => T1 u - (7 / 360 : ℝ) * (u - 1 + Real.exp (-u))
  have hd : ∀ u : ℝ, HasDerivAt g ((1 / 12 - h0 u / 2) - (7 / 360 : ℝ) * (1 - Real.exp (-u))) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => x - 1 + Real.exp (-x)) (1 - Real.exp (-u)) u := by
      have ha : HasDerivAt (fun x : ℝ => x - 1) 1 u := (hasDerivAt_id u).sub_const 1
      have hb : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
        simpa [mul_neg_one] using (hasDerivAt_id u).neg.exp
      exact (ha.add hb).congr_deriv (by rw [sub_eq_add_neg])
    exact (T1_hasDerivAt u).sub (h1.const_mul (7 / 360 : ℝ))
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u hu => by
        rw [interior_Ici] at hu; rw [(hd u).deriv]
        have h1 := one_sixth_sub_h0_ge_exp (Set.mem_Ioi.mp hu).le
        have h2 : (7 / 360 : ℝ) * (1 - Real.exp (-u)) ≤ (1 / 6 - h0 u) / 2 := by
          have := div_le_div_of_nonneg_right h1 zero_le_two
          rwa [mul_div_right_comm, show (7 / 180 : ℝ) / 2 = 7 / 360 by norm_num] at this
        rw [show (1 / 12 : ℝ) - h0 u / 2 = (1 / 6 - h0 u) / 2 by rw [sub_div]; norm_num]
        exact sub_nonneg.mpr h2
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  have hg0 : g 0 = 0 := by simp [g, T1, M_zero_eq]
  rw [hg0] at h0; exact sub_nonneg.mp h0

private lemma neg_log_le_sub_add_sq {c x : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hcx : c ≤ x) :
    -Real.log x ≤ (1 - x) + (1 - x) ^ 2 / (2 * c) := by
  let g : ℝ → ℝ := fun y => (1 - y) + (1 - y) ^ 2 / (2 * c) + Real.log y
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt g ((1 - y) * (c - y) / (c * y)) y := fun y hy => by
    have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
    have h2 : HasDerivAt (fun z : ℝ => (1 - z) ^ 2 / (2 * c)) (-(1 - y) / c) y := by
      have hsq : HasDerivAt (fun z : ℝ => (1 - z) ^ 2) (2 * (1 - y) * (-1)) y := by
        simpa [pow_one] using ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)).fun_pow 2
      refine (hsq.div_const (2 * c)).congr_deriv (Eq.symm ?_)
      rw [mul_neg_one, neg_div, neg_div, mul_div_mul_left _ _ two_ne_zero]
    refine ((h1.fun_add h2).fun_add (Real.hasDerivAt_log hy.ne')).congr_deriv (Eq.symm ?_)
    have hden : c * y ≠ 0 := mul_ne_zero hc0.ne' hy.ne'
    refine mul_right_cancel₀ hden ?_
    rw [div_mul_cancel₀ _ hden, add_mul, add_mul, neg_one_mul, neg_div, neg_mul,
      div_mul_eq_mul_div, mul_comm c y, ← mul_assoc (1 - y) y c, mul_div_cancel_right₀ _ hc0.ne',
      inv_mul_eq_div, mul_div_cancel_left₀ _ hy.ne',
      mul_sub (1 - y), sub_mul 1 y c, one_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      add_assoc c, add_comm c]
  have hg1 : g 1 = 0 := by simp [g]
  have hnn : 0 ≤ g x := by
    rcases le_total x 1 with hle | hge
    · exact hg1 ▸ (antitoneOn_of_deriv_nonpos (convex_Icc c 1)
        (fun y hy => (hd y (lt_of_lt_of_le hc0 hy.1)).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (lt_of_lt_of_le hc0 (interior_subset hy).1)).differentiableAt.differentiableWithinAt) fun y hy => by
          rw [interior_Icc] at hy; rw [(hd y (lt_trans hc0 hy.1)).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.2.le) (sub_nonpos.mpr hy.1.le))
            (by positivity [lt_trans hc0 hy.1])) ⟨hcx, hle⟩ ⟨hc1, le_rfl⟩ hle
    · exact hg1 ▸ (monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun y hy => (hd y (lt_of_lt_of_le zero_lt_one hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (lt_of_lt_of_le zero_lt_one (interior_subset hy))).differentiableAt.differentiableWithinAt) fun y hy => by
          rw [interior_Ici] at hy; have hy1 : 1 < y := Set.mem_Ioi.mp hy
          rw [(hd y (lt_trans zero_lt_one hy1)).deriv]
          exact div_nonneg
            (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy1.le) (sub_nonpos.mpr (hc1.trans hy1.le)))
            (by positivity [lt_trans zero_lt_one hy1])) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hge) hge
  exact neg_le_iff_add_nonneg.mpr hnn

private lemma log_sub_log_le {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    Real.log a - Real.log b ≤ (a - b) / a + (a - b) ^ 2 / (2 * a * m) := by
  have ha0 : 0 < a := lt_of_lt_of_le hm ha
  have h1 := neg_log_le_sub_add_sq (div_pos hm ha0) ((div_le_one ha0).mpr ha) (div_le_div_of_nonneg_right hb ha0.le)
  rw [Real.log_div (lt_of_lt_of_le hm hb).ne' ha0.ne', neg_sub] at h1
  refine h1.trans_eq ?_
  rw [one_sub_div ha0.ne', div_pow, ← mul_div_assoc 2 m a, div_div_div_eq, sq a,
    show a * a * (2 * m) = (2 * a * m) * a by ac_rfl, mul_div_mul_right _ _ ha0.ne']

private lemma psi_sub_abs_le {s : ℝ} (hs : 0 ≤ s) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |psi s u - psi s v| ≤ s * |(u - 1 / 2) ^ 2 - (v - 1 / 2) ^ 2| := by
  have hhalf : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
      0 ≤ psi s b - psi s a ∧ psi s b - psi s a ≤ s * ((1 / 2 - a) ^ 2 - (1 / 2 - b) ^ 2) := fun a b ha0 hab hb12 => by
    have hftc : psi s b - psi s a = ∫ w in a..b, (Real.exp (-s * w ^ 2) - Real.exp (-s * (w - 1) ^ 2)) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hasDerivAt_psi s w)
        ((by fun_prop : Continuous fun w : ℝ => Real.exp (-s * w ^ 2) - Real.exp (-s * (w - 1) ^ 2)).intervalIntegrable a b)).symm
    have hquad : ∫ w in a..b, s * (1 - 2 * w) = s * ((1 / 2 - a) ^ 2 - (1 / 2 - b) ^ 2) := by
      have hd : ∀ w ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -s * (1 / 2 - x) ^ 2) (s * (1 - 2 * w)) w := fun w _ => by
        have h1 : HasDerivAt (fun x : ℝ => (1 / 2 - x) ^ 2) (2 * (1 / 2 - w) * (-1)) w := by
          simpa [pow_one] using ((hasDerivAt_const w (1 / 2 : ℝ)).fun_sub (hasDerivAt_id w)).fun_pow 2
        refine (h1.const_mul (-s)).congr_deriv (Eq.symm ?_)
        rw [mul_neg_one, mul_neg, neg_mul, neg_neg, mul_sub 2, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun w : ℝ => s * (1 - 2 * w)).intervalIntegrable a b),
        neg_mul, neg_mul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← mul_sub]
    rw [hftc, ← hquad]
    constructor
    · exact intervalIntegral.integral_nonneg hab fun w hw => by
        refine sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hs)))
        have hw12 : w ≤ 1 / 2 := hw.2.trans hb12
        rw [sub_sq, one_pow, mul_one, ← sub_nonneg, sub_add_eq_add_sub, add_sub_assoc, add_sub_cancel_left]
        exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hw12 zero_le_two).trans_eq (by norm_num))
    · refine intervalIntegral.integral_mono_on hab
        ((by fun_prop : Continuous fun w : ℝ => Real.exp (-s * w ^ 2) - Real.exp (-s * (w - 1) ^ 2)).intervalIntegrable a b)
        ((by fun_prop : Continuous fun w : ℝ => s * (1 - 2 * w)).intervalIntegrable a b) fun w hw => ?_
      have hdiff : (w - 1) ^ 2 - w ^ 2 = 1 - 2 * w := by
        rw [sub_sq, one_pow, mul_one, sub_add_eq_add_sub, add_sub_assoc, add_sub_cancel_left]
      have h1 : 1 - Real.exp (-s * (1 - 2 * w)) ≤ s * (1 - 2 * w) := by
        have h := Real.add_one_le_exp (-(s * (1 - 2 * w)))
        rw [← neg_mul] at h
        exact sub_le_iff_le_add.mpr ((add_le_add_right h (s * (1 - 2 * w))).trans_eq'
          (by rw [← add_assoc, neg_mul, add_neg_cancel, zero_add]))
      have hfac : Real.exp (-s * w ^ 2) - Real.exp (-s * (w - 1) ^ 2) =
          Real.exp (-s * w ^ 2) * (1 - Real.exp (-s * (1 - 2 * w))) := by
        rw [mul_sub, mul_one, ← Real.exp_add, ← mul_add, ← hdiff, add_sub_cancel]
      rw [hfac]
      have hexp1 : Real.exp (-s * w ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg w))
      have hw12 : w ≤ 1 / 2 := hw.2.trans hb12
      have hnn1 : 0 ≤ 1 - Real.exp (-s * (1 - 2 * w)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
          (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hw12 zero_le_two).trans_eq (by norm_num)))))
      exact (mul_le_of_le_one_left hnn1 hexp1).trans h1
  let u' : ℝ := 1 / 2 - |u - 1 / 2|
  let v' : ℝ := 1 / 2 - |v - 1 / 2|
  have hfold : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ 1 / 2 - |x - 1 / 2| ∧ 1 / 2 - |x - 1 / 2| ≤ 1 / 2 ∧
      psi s x = psi s (1 / 2 - |x - 1 / 2|) ∧ (1 / 2 - (1 / 2 - |x - 1 / 2|)) ^ 2 = (x - 1 / 2) ^ 2 := fun x hx => by
    have habs : |x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨le_sub_iff_add_le.mpr (by rw [neg_add_cancel]; exact hx.1),
      sub_le_iff_le_add.mpr (hx.2.trans_eq (by norm_num : (1 : ℝ) = 1 / 2 + 1 / 2))⟩
    refine ⟨sub_nonneg.mpr habs, sub_le_self _ (abs_nonneg _), ?_, by rw [sub_sub_cancel, sq_abs]⟩
    rcases le_total x (1 / 2) with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), sub_neg_eq_add, add_sub_cancel]
    · rw [abs_of_nonneg (sub_nonneg.mpr hge), show 1 / 2 - (x - 1 / 2) = 1 - x by
        rw [sub_sub_eq_add_sub, add_halves], psi_symm]
  obtain ⟨hu0, hu12, hpu, hqu⟩ := hfold u hu
  obtain ⟨hv0, hv12, hpv, hqv⟩ := hfold v hv
  rw [hpu, hpv, ← hqu, ← hqv]
  rcases le_total u' v' with huv | hvu
  · obtain ⟨hnn, hub⟩ := hhalf u' v' hu0 huv hv12
    rw [abs_sub_comm, abs_of_nonneg hnn]
    exact hub.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hs)
  · obtain ⟨hnn, hub⟩ := hhalf v' u' hv0 hvu hu12
    rw [abs_of_nonneg hnn, abs_sub_comm]
    exact hub.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hs)

private lemma G1_le_var_exp {s : ℝ} (hs : 0 < s) :
    G1 s ≤ s ^ 2 * Real.exp (s / 2) / 360 := by
  have hp0_pos : 0 < psi s 0 := psi_pos s 0
  have hM_pos : 0 < M s := M_pos s
  have hp0_le_M : psi s 0 ≤ M s :=
    (integral_Icc_zero_one_const _).symm.trans_le (setIntegral_mono_on (integrableOn_Icc_const 0 1 _)
      (integrableOn_Icc_cont (continuous_psi s)) measurableSet_Icc fun _ hu => psi_zero_le_psi hs hu)
  have hlin_int : IntegrableOn (fun u : ℝ => (M s - psi s u) / M s) (Set.Icc 0 1) volume :=
    integrableOn_Icc_cont ((continuous_const.sub (continuous_psi s)).div_const _)
  have hsq_int : IntegrableOn (fun u : ℝ => (M s - psi s u) ^ 2 / (2 * M s * psi s 0)) (Set.Icc 0 1) volume :=
    integrableOn_Icc_cont (((continuous_const.sub (continuous_psi s)).pow 2).div_const _)
  have hlin0 : ∫ u in Set.Icc (0 : ℝ) 1, (M s - psi s u) / M s = 0 := by
    rw [integral_div, integral_sub (integrableOn_Icc_const 0 1 _) (integrableOn_Icc_cont (continuous_psi s)),
      integral_Icc_zero_one_const]; change (M s - M s) / M s = 0; rw [sub_self, zero_div]
  have hG1_var : G1 s ≤ (∫ u in Set.Icc (0 : ℝ) 1, (psi s u - M s) ^ 2) / (2 * M s * psi s 0) := by
    have hlog_int : IntegrableOn (fun u : ℝ => Real.log (M s) - Real.log (psi s u)) (Set.Icc 0 1) volume :=
      integrableOn_Icc_cont (continuous_const.sub ((continuous_psi s).log fun u => (psi_pos s u).ne'))
    have h1 := setIntegral_mono_on hlog_int (hlin_int.add hsq_int) measurableSet_Icc
      fun u hu => log_sub_log_le hp0_pos hp0_le_M (psi_zero_le_psi hs hu)
    dsimp only [Pi.add_apply] at h1
    rw [integral_sub (integrableOn_Icc_const 0 1 _) (integrableOn_Icc_cont ((continuous_psi s).log fun u => (psi_pos s u).ne')),
      integral_Icc_zero_one_const, integral_add hlin_int hsq_int, hlin0, zero_add, integral_div] at h1
    exact h1.trans_eq (congrArg (· / (2 * M s * psi s 0)) (setIntegral_congr_fun measurableSet_Icc fun u _ => by
      rw [← neg_sub (psi s u) (M s), neg_sq]))
  have hvar_le : ∫ u in Set.Icc (0 : ℝ) 1, (psi s u - M s) ^ 2 ≤ s ^ 2 / 180 := by
    have hv1 := var_eq_half_double_integral_Icc (continuous_psi s)
    have hv2 := var_eq_half_double_integral_Icc (by fun_prop : Continuous fun u : ℝ => (u - 1 / 2) ^ 2)
    have hcont_in : ∀ {h : ℝ → ℝ} (hh : Continuous h),
        IntegrableOn (fun u : ℝ => ∫ v in Set.Icc (0 : ℝ) 1, (h u - h v) ^ 2) (Set.Icc 0 1) volume := fun {h} hh => by
      simp_rw [(var_eq_half_double_integral_Icc hh).1]
      exact integrableOn_Icc_cont (((hh.sub continuous_const).pow 2).add continuous_const)
    have h2 : 2 * ∫ u in Set.Icc (0 : ℝ) 1, (psi s u - M s) ^ 2 ≤
        s ^ 2 * (2 * ∫ u in Set.Icc (0 : ℝ) 1, ((u - 1 / 2) ^ 2 - 1 / 12) ^ 2) := by
      rw [integral_centered_sq] at hv2
      change 2 * ∫ u in Set.Icc (0 : ℝ) 1, (psi s u - ∫ v in Set.Icc (0 : ℝ) 1, psi s v) ^ 2 ≤ _
      rw [hv1.2, hv2.2, ← integral_const_mul]
      refine setIntegral_mono_on (hcont_in (continuous_psi s))
        ((hcont_in (by fun_prop : Continuous fun u : ℝ => (u - 1 / 2) ^ 2)).const_mul (s ^ 2))
        measurableSet_Icc fun u hu => ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_Icc_cont ((continuous_const.sub (continuous_psi s)).pow 2))
        (integrableOn_Icc_cont (by fun_prop)) measurableSet_Icc fun v hv => ?_
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (psi_sub_abs_le hs.le hu hv) 2
      rwa [sq_abs, mul_pow, sq_abs] at hsq
    rw [integral_centered_sq_var] at h2
    have hmul := div_le_div_of_nonneg_right h2 zero_le_two
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hmul
    exact hmul.trans_eq (by rw [mul_left_comm (s ^ 2) 2, mul_div_cancel_left₀ _ two_ne_zero, mul_one_div])
  have hp0_ge : Real.exp (-s / 3) ≤ psi s 0 := by
    rw [psi_zero_eq]
    have hint : ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (-s / 3) * (1 + (-s * y ^ 2 + s / 3)) = Real.exp (-s / 3) := by
      have hi2 : IntegrableOn (fun y : ℝ => -s * y ^ 2) (Set.Icc 0 1) volume := integrableOn_Icc_cont (by fun_prop)
      have hi23 : IntegrableOn (fun y : ℝ => -s * y ^ 2 + s / 3) (Set.Icc 0 1) volume := hi2.add (integrableOn_Icc_const 0 1 _)
      rw [integral_const_mul, integral_add (integrableOn_Icc_const 0 1 1) hi23,
        integral_add hi2 (integrableOn_Icc_const 0 1 _), integral_const_mul,
        show ∫ y in Set.Icc (0 : ℝ) 1, y ^ 2 = 1 / 3 by rw [integral_Icc_zero_one_pow 2]; norm_num,
        integral_Icc_zero_one_const, integral_Icc_zero_one_const, neg_mul, mul_one_div, neg_add_cancel, add_zero, mul_one]
    refine hint ▸ setIntegral_mono_on (integrableOn_Icc_cont (by fun_prop))
      (integrableOn_Icc_cont (by fun_prop)) measurableSet_Icc fun y _ => ?_
    refine (mul_le_mul_of_nonneg_left ((Real.add_one_le_exp (-s * y ^ 2 + s / 3)).trans_eq' (add_comm _ _)) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, neg_div, add_comm (-s * y ^ 2), ← add_assoc, neg_add_cancel, zero_add]
  have hprod_ge : Real.exp (-(s / 2)) ≤ M s * psi s 0 :=
    (le_of_eq (by rw [← Real.exp_add, show -s / 6 + -s / 3 = -(s / 2) by
      rw [neg_div, neg_div, ← neg_add, div_eq_inv_mul s 6, div_eq_inv_mul s 3, ← add_mul]; norm_num; rw [one_div_mul_eq_div]])).trans
      (mul_le_mul (exp_neg_div_six_le_M s) hp0_ge (Real.exp_pos _).le hM_pos.le)
  calc G1 s ≤ (∫ u in Set.Icc (0 : ℝ) 1, (psi s u - M s) ^ 2) / (2 * M s * psi s 0) := hG1_var
    _ ≤ (s ^ 2 / 180) / (2 * Real.exp (-(s / 2))) := by
        rw [mul_assoc 2]
        exact div_le_div₀ (by positivity) hvar_le (by positivity) (mul_le_mul_of_nonneg_left hprod_ge zero_le_two)
    _ = s ^ 2 * Real.exp (s / 2) / 360 := by
        rw [div_div, Real.exp_neg, ← div_eq_mul_inv 2, mul_div_assoc', div_div_eq_mul_div,
          show (180 : ℝ) * 2 = 360 by norm_num]

private lemma psi_zero_div_half_ge {s : ℝ} (hs : 0 ≤ s) :
    ((1 + Real.exp (-(3 / 4 : ℝ) * s)) / 2) * psi s (1 / 2) ≤ psi s 0 := by
  rw [psi_half_eq_two_integral, psi_zero_eq, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
  have hsplit : ∫ t in Set.Icc (0 : ℝ) 1, Real.exp (-s * t ^ 2) =
      (∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * t ^ 2)) +
      ∫ t in Set.Icc (1 / 2 : ℝ) 1, Real.exp (-s * t ^ 2) := by
    rw [setIntegral_Icc_eq_interval zero_le_one,
      setIntegral_Icc_eq_interval (by norm_num : (0 : ℝ) ≤ 1 / 2),
      setIntegral_Icc_eq_interval (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-s * t ^ 2)).intervalIntegrable 0 (1 / 2))
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-s * t ^ 2)).intervalIntegrable (1 / 2) 1)).symm
  have hshift : ∫ t in Set.Icc (1 / 2 : ℝ) 1, Real.exp (-s * t ^ 2) =
      ∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * (t + 1 / 2) ^ 2) := by
    rw [setIntegral_Icc_eq_interval (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_Icc_eq_interval (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := intervalIntegral.integral_comp_add_right (f := fun t : ℝ => Real.exp (-s * t ^ 2)) (a := 0) (b := 1 / 2) (1 / 2 : ℝ)
    simpa only [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using h.symm
  have htail : Real.exp (-(3 / 4 : ℝ) * s) * ∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * t ^ 2) ≤
      ∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * (t + 1 / 2) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_Icc_cont (by fun_prop))
      (integrableOn_Icc_cont (by fun_prop)) measurableSet_Icc fun t ht => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (t + 1 / 2) ^ 2 ≤ t ^ 2 + 3 / 4 := by
      rw [add_sq, show 2 * t * (1 / 2) = t by rw [mul_assoc, mul_comm t, ← mul_assoc]; norm_num,
        show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, add_assoc]
      exact add_le_add le_rfl ((add_le_add ht.2 le_rfl).trans_eq (by norm_num))
    calc -(3 / 4 : ℝ) * s + -s * t ^ 2 = -s * (t ^ 2 + 3 / 4) := by
          rw [mul_add, neg_mul, mul_comm (3 / 4 : ℝ) s, add_comm, ← neg_mul]
      _ ≤ -s * (t + 1 / 2) ^ 2 := mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hs)
  rw [hsplit, hshift, add_mul, one_mul]
  exact add_le_add le_rfl htail

private lemma psi_div_half_ge_secant {s r : ℝ} (hs : 0 < s)
    (hpsi : r * psi s (1 / 2) ≤ psi s 0) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    r + (1 - r) * (2 * u) ≤ psi s u / psi s (1 / 2) := by
  have hp5_pos : 0 < psi s (1 / 2) := psi_pos s (1 / 2)
  let dpsi : ℝ → ℝ := fun w => Real.exp (-s * w ^ 2) - Real.exp (-s * (w - 1) ^ 2)
  have hd_cont : Continuous dpsi := by fun_prop
  have hd_anti : AntitoneOn dpsi (Set.Icc 0 (1 / 2)) := fun w1 hw1 w2 hw2 hw =>
    sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hw1.1 hw 2) (neg_nonpos.mpr hs.le)))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by
        rw [← neg_sq (w1 - 1), ← neg_sq (w2 - 1), neg_sub, neg_sub]
        exact pow_le_pow_left₀ (sub_nonneg.mpr (hw2.2.trans (by norm_num))) (sub_le_sub_left hw 1) 2) (neg_nonpos.mpr hs.le)))
  have hftc : ∀ a b : ℝ, psi s b - psi s a = ∫ w in a..b, dpsi w := fun a b =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hasDerivAt_psi s w) (hd_cont.intervalIntegrable a b)).symm
  have hlb : u * dpsi u ≤ psi s u - psi s 0 := by
    rw [hftc]
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hu.1 (intervalIntegrable_const (μ := volume))
      (hd_cont.intervalIntegrable 0 u) fun w hw => hd_anti ⟨hw.1, hw.2.trans hu.2⟩ hu hw.2
  have hub : psi s (1 / 2) - psi s u ≤ (1 / 2 - u) * dpsi u := by
    rw [hftc]
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hu.2 (hd_cont.intervalIntegrable u (1 / 2))
      (intervalIntegrable_const (μ := volume)) fun w hw => hd_anti hu ⟨hu.1.trans hw.1, hw.2⟩ hw.1
  have havg : u * (psi s (1 / 2) - psi s u) ≤ (1 / 2 - u) * (psi s u - psi s 0) :=
    (mul_le_mul_of_nonneg_left hub hu.1).trans ((show u * ((1 / 2 - u) * dpsi u) = (1 / 2 - u) * (u * dpsi u) by ac_rfl) ▸
      mul_le_mul_of_nonneg_left hlb (sub_nonneg.mpr hu.2))
  have hlin : (1 - 2 * u) * psi s 0 + (2 * u) * psi s (1 / 2) ≤ psi s u := by
    have h2 := mul_le_mul_of_nonneg_left havg zero_le_two
    have hL : 2 * (u * (psi s (1 / 2) - psi s u)) = (2 * u) * psi s (1 / 2) - (2 * u) * psi s u := by rw [← mul_assoc, mul_sub]
    have hR : 2 * ((1 / 2 - u) * (psi s u - psi s 0)) = (1 - 2 * u) * psi s u - (1 - 2 * u) * psi s 0 := by
      rw [← mul_assoc, mul_sub 2, show (2 : ℝ) * (1 / 2) = 1 by norm_num, mul_sub]
    rw [hL, hR] at h2
    have h3 := add_le_add (add_le_add h2 (le_rfl : (1 - 2 * u) * psi s 0 ≤ _)) (le_rfl : (2 * u) * psi s u ≤ _)
    rwa [show (2 * u) * psi s (1 / 2) - (2 * u) * psi s u + (1 - 2 * u) * psi s 0 + (2 * u) * psi s u =
        (1 - 2 * u) * psi s 0 + (2 * u) * psi s (1 / 2) by rw [add_right_comm (_ - _), sub_add_cancel, add_comm],
      show (1 - 2 * u) * psi s u - (1 - 2 * u) * psi s 0 + (1 - 2 * u) * psi s 0 + (2 * u) * psi s u = psi s u by
        rw [sub_add_cancel, ← add_mul, sub_add_cancel, one_mul]] at h3
  have h12u : 0 ≤ 1 - 2 * u := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hu.2 zero_le_two).trans_eq (by norm_num))
  refine (le_div_iff₀ hp5_pos).mpr ((le_of_eq ?_).trans ((add_le_add (mul_le_mul_of_nonneg_left hpsi h12u) (le_rfl : (2 * u) * psi s (1 / 2) ≤ _)).trans hlin))
  rw [← mul_assoc (1 - 2 * u) r, ← add_mul]
  exact congrArg (· * psi s (1 / 2)) (by
    rw [sub_mul 1 (2 * u) r, one_mul, sub_mul 1 r (2 * u), one_mul, mul_comm r (2 * u), ← add_sub_assoc, add_sub_right_comm])

private lemma G1_secant_constants :
    let Lc : ℝ := -Real.log (3 / 4 : ℝ)
    (899 / 3125 : ℝ) ≤ Lc ∧ Lc ≤ 28769 / 100000 ∧ (1403 / 10000 : ℝ) ≤ Real.log (4 * Lc) := by
  intro Lc
  have hLc_lo : (899 / 3125 : ℝ) ≤ Lc := by
    have h1 : (3 / 4 : ℝ) ≤ alternatingExpPoly 6 (899 / 3125) := by
      simpa only [Nat.cast_ofNat] using rat_le_alt (p := 3) (q := 4) (a := 899) (b := 3125) (k := 5) (by decide) (by decide) (by decide)
    have h3 := Real.log_le_log (by positivity) (h1.trans (alternatingExpPoly_even_le_exp_neg 3 (by norm_num)))
    rw [Real.log_exp] at h3; exact neg_le_neg_iff.mp (by rwa [neg_neg])
  have hLc_hi : Lc ≤ 28769 / 100000 := by
    have h1 : alternatingExpPoly 7 (28769 / 100000) ≤ 3 / 4 := by
      simpa only [Nat.cast_ofNat] using alt_le_rat (p := 3) (q := 4) (a := 28769) (b := 100000) (k := 6) (by decide) (by decide) (by decide)
    have h3 := Real.log_le_log (Real.exp_pos _) ((exp_neg_le_alternatingExpPoly_odd 3 (by norm_num)).trans h1)
    rw [Real.log_exp] at h3; exact neg_le.mp h3
  have hloglam_lo : (1403 / 10000 : ℝ) ≤ Real.log (4 * Lc) := by
    have hlam_ge : (3596 / 3125 : ℝ) ≤ 4 * Lc := by
      rw [show (3596 / 3125 : ℝ) = 4 * (899 / 3125) by norm_num]
      exact mul_le_mul_of_nonneg_left hLc_lo (by norm_num)
    have h0 : (3125 / 3596 : ℝ) ≤ alternatingExpPoly 6 (1403 / 10000) := by
      simpa only [Nat.cast_ofNat] using rat_le_alt (p := 3125) (q := 3596) (a := 1403) (b := 10000) (k := 5) (by decide) (by decide) (by decide)
    have h1 : (3596 / 3125 : ℝ)⁻¹ ≤ alternatingExpPoly 6 (1403 / 10000) := by rwa [inv_div]
    have h3 := Real.log_le_log (by positivity) (h1.trans (alternatingExpPoly_even_le_exp_neg 3 (by norm_num)))
    rw [Real.log_inv, Real.log_exp] at h3
    exact (neg_le_neg_iff.mp h3).trans (Real.log_le_log (by positivity) hlam_ge)
  exact ⟨hLc_lo, hLc_hi, hloglam_lo⟩

private lemma G1_le_secant_three_quarters {s r Lr : ℝ} (hs : 0 < s) (hr0 : 0 < r) (hr34 : r < 3 / 4)
    (hpsi : r * psi s (1 / 2) ≤ psi s 0) (hLr : Lr ≤ -Real.log r) :
    G1 s ≤ ((28769 / 100000 : ℝ) * (23 / 8 - 2 * r ^ 2) - r * Lr + (3 / 4 - r)) / (1 - r) -
      1403 / 10000 - 1 := by
  have hp5_pos : 0 < psi s (1 / 2) := psi_pos s (1 / 2)
  have h1mr : 0 < 1 - r := sub_pos.mpr (hr34.trans (by norm_num))
  let f : ℝ → ℝ := fun u => psi s u / psi s (1 / 2)
  have hf_cont : Continuous f := (continuous_psi s).div_const _
  have hf_pos : ∀ u, 0 < f u := fun u => div_pos (psi_pos s u) hp5_pos
  have hf_le1 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), f u ≤ 1 := fun u hu =>
    (div_le_one hp5_pos).mpr (psi_le_psi_half hs ⟨hu.1, hu.2.trans (by norm_num)⟩)
  have hf_secant : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), r + (1 - r) * (2 * u) ≤ f u :=
    fun _ hu => psi_div_half_ge_secant hs hpsi hu
  let Lc : ℝ := -Real.log (3 / 4 : ℝ)
  have ⟨hLc_lo, hLc_hi, hloglam_lo⟩ := G1_secant_constants
  let lam : ℝ := 4 * Lc
  have hlam_pos : 0 < lam := mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) hLc_lo)
  have hlam_ge1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 4 * (899 / 3125)).trans (mul_le_mul_of_nonneg_left hLc_lo (by norm_num))
  have hlam_34 : lam * (3 / 4) ≤ 1 := by
    dsimp only [lam]; rw [mul_comm 4, mul_assoc, show (4 : ℝ) * (3 / 4) = 3 by norm_num]
    exact (mul_le_mul_of_nonneg_right hLc_hi (by norm_num)).trans (by norm_num)
  let g : ℝ → ℝ := fun y => lam * y - Real.log y
  have hg_conv : ∀ y : ℝ, 0 < y → HasDerivAt g (lam - 1 / y) y := fun y hy =>
    ((by simpa using (hasDerivAt_id y).const_mul lam) : HasDerivAt (fun t : ℝ => lam * t) lam y).sub
      (by simpa [one_div] using Real.hasDerivAt_log hy.ne')
  have hg_34 : g (3 / 4) = lam := by
    dsimp only [g, lam, Lc]
    rw [mul_assoc 4, mul_comm (-Real.log _), ← mul_assoc, show (4 : ℝ) * (3 / 4) = 3 by norm_num,
      sub_eq_add_neg, ← add_one_mul 3 (-Real.log _)]; norm_num
  have hg_1 : g 1 = lam := by simp [g]
  have h34_le_inv : (3 / 4 : ℝ) ≤ lam⁻¹ := by rw [← one_div, le_div_iff₀ hlam_pos, mul_comm]; exact hlam_34
  have hinv_le1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam_ge1
  have hg_anti : AntitoneOn g (Set.Ioc 0 lam⁻¹) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 lam⁻¹)
      (fun t ht => (hg_conv t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hg_conv t (interior_subset ht).1).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [interior_Ioc] at ht; rw [(hg_conv t ht.1).deriv]
        exact sub_nonpos.mpr ((le_div_iff₀ ht.1).mpr ((mul_le_mul_of_nonneg_left ht.2.le hlam_pos.le).trans_eq (mul_inv_cancel₀ hlam_pos.ne')))
  have hg_mono : MonotoneOn g (Set.Icc lam⁻¹ 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc lam⁻¹ 1)
      (fun t ht => (hg_conv t (lt_of_lt_of_le (inv_pos.mpr hlam_pos) ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hg_conv t (lt_of_lt_of_le (inv_pos.mpr hlam_pos) (interior_subset ht).1)).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [interior_Icc] at ht; rw [(hg_conv t (lt_trans (inv_pos.mpr hlam_pos) ht.1)).deriv]
        exact sub_nonneg.mpr ((div_le_iff₀ (lt_trans (inv_pos.mpr hlam_pos) ht.1)).mpr
          ((mul_inv_cancel₀ hlam_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left ht.1.le hlam_pos.le)))
  have hg_le_lam_hi : ∀ y ∈ Set.Icc (3 / 4 : ℝ) 1, g y ≤ lam := fun y hy => by
    rcases le_total y lam⁻¹ with hle | hge
    · exact (hg_anti ⟨by norm_num, h34_le_inv⟩ ⟨lt_of_lt_of_le (by norm_num) hy.1, hle⟩ hy.1).trans_eq hg_34
    · exact (hg_mono ⟨hge, hy.2⟩ ⟨hinv_le1, le_rfl⟩ hy.2).trans_eq hg_1
  have hM_symm : M s / psi s (1 / 2) = 2 * ∫ u in Set.Icc (0 : ℝ) (1 / 2), f u := by
    rw [show M s = 2 * ∫ u in Set.Icc (0 : ℝ) (1 / 2), psi s u from integral_Icc_zero_one_symm (continuous_psi s) (psi_symm s),
      mul_div_assoc, ← integral_div]
  have hG1_eq : G1 s = Real.log (M s / psi s (1 / 2)) - 2 * ∫ u in Set.Icc (0 : ℝ) (1 / 2), Real.log (f u) := by
    unfold G1
    rw [Real.log_div (M_pos s).ne' hp5_pos.ne',
      ← integral_Icc_zero_one_symm (hf_cont.log fun u => (hf_pos u).ne') (fun u => by dsimp only [f]; rw [psi_symm]),
      setIntegral_congr_fun measurableSet_Icc (fun u _ => Real.log_div (psi_pos s u).ne' hp5_pos.ne'),
      integral_sub (integrableOn_Icc_cont ((continuous_psi s).log fun u => (psi_pos s u).ne')) (integrableOn_Icc_const 0 1 _),
      integral_Icc_zero_one_const, sub_sub_sub_cancel_right]
  have hG1_int : G1 s ≤ (2 * ∫ u in Set.Icc (0 : ℝ) (1 / 2), g (f u)) - Real.log lam - 1 := by
    have hlog_m : Real.log (M s / psi s (1 / 2)) ≤ lam * (M s / psi s (1 / 2)) - Real.log lam - 1 := by
      have h := Real.log_le_sub_one_of_pos (mul_pos hlam_pos (div_pos (M_pos s) hp5_pos))
      rw [Real.log_mul hlam_pos.ne' (div_pos (M_pos s) hp5_pos).ne'] at h
      have h2 := sub_le_sub_right h (Real.log lam); rwa [add_sub_cancel_left, sub_right_comm] at h2
    have h1 := sub_le_sub_right hlog_m (2 * ∫ u in Set.Icc (0 : ℝ) (1 / 2), Real.log (f u))
    rw [← hG1_eq, hM_symm] at h1
    refine h1.trans_eq ?_
    have hsub : 2 * ∫ u in Set.Icc (0 : ℝ) (1 / 2), g (f u) =
        lam * (2 * ∫ u in Set.Icc (0 : ℝ) (1 / 2), f u) - 2 * ∫ u in Set.Icc (0 : ℝ) (1 / 2), Real.log (f u) := by
      dsimp only [g]
      rw [integral_sub ((integrableOn_Icc_cont hf_cont).const_mul lam)
        (integrableOn_Icc_cont (hf_cont.log fun u => (hf_pos u).ne')), integral_const_mul, mul_sub, mul_left_comm 2 lam]
    rw [hsub, sub_right_comm _ 1, sub_right_comm _ (Real.log lam)]
  have hint_g : 2 * ∫ u in Set.Icc (0 : ℝ) (1 / 2), g (f u) ≤
      (Lc * (23 / 8 - 2 * r ^ 2) - r * (-Real.log r) + (3 / 4 - r)) / (1 - r) := by
    let u0 : ℝ := (3 / 4 - r) / (2 * (1 - r))
    have hu0_pos : 0 < u0 := div_pos (sub_pos.mpr hr34) (by positivity)
    have hu0_lt : u0 < 1 / 2 := by
      dsimp only [u0]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two, one_mul, mul_comm 2 (1 - r),
        mul_lt_mul_iff_left₀ zero_lt_two]; exact sub_lt_sub_right (by norm_num) r
    have hgf_cont : Continuous (fun u : ℝ => g (f u)) := (hf_cont.const_mul lam).sub (hf_cont.log fun u => (hf_pos u).ne')
    let A : ℝ → ℝ := fun u => r + (1 - r) * (2 * u)
    have hA_pos : ∀ u ∈ Set.Icc (0 : ℝ) u0, 0 < A u := fun u hu => add_pos_of_pos_of_nonneg hr0 (by positivity [hu.1])
    have ha_cont : ContinuousOn (fun u : ℝ => g (A u)) (Set.Icc 0 u0) :=
      (((by fun_prop : Continuous fun u => lam * A u).continuousOn).sub
        ((by fun_prop : Continuous A).continuousOn.log fun u hu => (hA_pos u hu).ne'))
    have h2u0_eq : 2 * u0 = (3 / 4 - r) / (1 - r) := by dsimp only [u0]; rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
    rw [setIntegral_Icc_eq_interval (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← intervalIntegral.integral_add_adjacent_intervals (hgf_cont.intervalIntegrable 0 u0) (hgf_cont.intervalIntegrable u0 (1 / 2))]
    have hpart1 : ∫ u in (0 : ℝ)..u0, g (f u) ≤ ∫ u in (0 : ℝ)..u0, g (A u) := by
      refine intervalIntegral.integral_mono_on hu0_pos.le (hgf_cont.intervalIntegrable 0 u0)
        (ha_cont.intervalIntegrable_of_Icc hu0_pos.le) fun u hu => ?_
      have hAu34 : A u ≤ 3 / 4 := by
        have h1 : 2 * u ≤ (3 / 4 - r) / (1 - r) := h2u0_eq ▸ mul_le_mul_of_nonneg_left hu.2 zero_le_two
        exact (add_le_add le_rfl ((mul_le_mul_of_nonneg_left h1 h1mr.le).trans_eq (mul_div_cancel₀ _ h1mr.ne'))).trans_eq (add_sub_cancel r _)
      have hfu := hf_secant u ⟨hu.1, hu.2.trans hu0_lt.le⟩
      rcases le_total (f u) (3 / 4) with hf34 | hf34
      · exact hg_anti ⟨hA_pos u hu, hAu34.trans h34_le_inv⟩ ⟨hf_pos u, hf34.trans h34_le_inv⟩ hfu
      · exact (hg_le_lam_hi (f u) ⟨hf34, hf_le1 u ⟨hu.1, hu.2.trans hu0_lt.le⟩⟩).trans
          (hg_34 ▸ hg_anti ⟨hA_pos u hu, hAu34.trans h34_le_inv⟩ ⟨by norm_num, h34_le_inv⟩ hAu34)
    have hpart2 : ∫ u in u0..(1 / 2), g (f u) ≤ (1 / 2 - u0) * lam := by
      simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hu0_lt.le (hgf_cont.intervalIntegrable u0 (1 / 2))
        (intervalIntegrable_const (μ := volume)) fun u hu => by
          have hAu34 : 3 / 4 ≤ A u := by
            have h1 : (3 / 4 - r) / (1 - r) ≤ 2 * u := h2u0_eq ▸ mul_le_mul_of_nonneg_left hu.1 zero_le_two
            exact le_of_eq_of_le (add_sub_cancel r (3 / 4 : ℝ)).symm
              (add_le_add le_rfl ((mul_div_cancel₀ _ h1mr.ne').symm.trans_le (mul_le_mul_of_nonneg_left h1 h1mr.le)))
          exact hg_le_lam_hi (f u) ⟨hAu34.trans (hf_secant u ⟨hu0_pos.le.trans hu.1, hu.2⟩), hf_le1 u ⟨hu0_pos.le.trans hu.1, hu.2⟩⟩
    have heval1 : 2 * ∫ u in (0 : ℝ)..u0, g (A u) =
        ((lam * (3 / 4 : ℝ) ^ 2 / 2 - ((3 / 4 : ℝ) * Real.log (3 / 4) - 3 / 4)) -
          (lam * r ^ 2 / 2 - (r * Real.log r - r))) / (1 - r) := by
      let G : ℝ → ℝ := fun a => lam * a ^ 2 / 2 - (a * Real.log a - a)
      have hGd : ∀ a : ℝ, 0 < a → HasDerivAt G (g a) a := fun a ha =>
        (((hasDerivAt_pow 2 a).const_mul lam).div_const 2 |>.congr_deriv (Eq.symm (by
          rw [pow_one, Nat.cast_ofNat, mul_left_comm lam 2 a, mul_div_cancel_left₀ _ two_ne_zero]))).sub
        (((hasDerivAt_id a).mul (Real.hasDerivAt_log ha.ne') |>.sub (hasDerivAt_id a)).congr_deriv (Eq.symm (by
          simp only [id, one_mul, mul_inv_cancel₀ ha.ne', add_sub_cancel_right])))
      have hAd : ∀ u : ℝ, HasDerivAt A (2 * (1 - r)) u := fun u =>
        ((((hasDerivAt_id u).const_mul 2).const_mul (1 - r)).const_add r).congr_deriv (by rw [mul_one, mul_comm])
      have hcompd : ∀ u ∈ Set.uIcc (0 : ℝ) u0, HasDerivAt (fun x : ℝ => G (A x) / (2 * (1 - r))) (g (A u)) u := fun u hu => by
        rw [Set.uIcc_of_le hu0_pos.le] at hu
        exact (((hGd (A u) (hA_pos u hu)).comp u (hAd u)).div_const (2 * (1 - r))).congr_deriv (mul_div_cancel_right₀ _ (by positivity))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcompd (ha_cont.intervalIntegrable_of_Icc hu0_pos.le),
        ← sub_div, mul_div_assoc', mul_div_mul_left _ _ two_ne_zero,
        show A 0 = r by simp [A],
        show A u0 = 3 / 4 by dsimp only [A]; rw [h2u0_eq, mul_div_cancel₀ _ h1mr.ne', add_sub_cancel]]
    have h2u0 : 2 * (1 / 2 - u0) = (1 / 4) / (1 - r) := by
      rw [mul_sub, show (2 : ℝ) * (1 / 2) = 1 by norm_num, h2u0_eq, one_sub_div h1mr.ne',
        sub_sub_sub_cancel_right, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]
    calc 2 * ((∫ u in (0 : ℝ)..u0, g (f u)) + ∫ u in u0..(1 / 2), g (f u))
        ≤ (2 * ∫ u in (0 : ℝ)..u0, g (A u)) + 2 * ((1 / 2 - u0) * lam) := by
          rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_left hpart1 zero_le_two) (mul_le_mul_of_nonneg_left hpart2 zero_le_two)
      _ = (Lc * (23 / 8 - 2 * r ^ 2) - r * (-Real.log r) + (3 / 4 - r)) / (1 - r) := by
          rw [heval1, ← mul_assoc, h2u0, div_mul_eq_mul_div (1 / 4 : ℝ), ← add_div]
          refine congrArg (· / (1 - r)) ?_; dsimp only [lam, Lc]
          have halg : ∀ L R : ℝ, (4 * L * (3 / 4) ^ 2 / 2 - ((3 / 4) * (-L) - 3 / 4)) -
              (4 * L * r ^ 2 / 2 - (r * (-R) - r)) + 1 / 4 * (4 * L) = L * (23 / 8 - 2 * r ^ 2) - r * R + (3 / 4 - r) := fun L R => by
            rw [show 4 * L * (3 / 4 : ℝ) ^ 2 / 2 = L * (9 / 8) by rw [mul_comm 4 L, mul_assoc, mul_div_assoc]; exact congrArg (L * ·) (by norm_num),
              show 4 * L * r ^ 2 / 2 = L * (2 * r ^ 2) by rw [mul_comm 4 L, mul_assoc, mul_div_assoc, mul_div_right_comm]; exact congrArg (L * ·) (by norm_num),
              show (1 / 4 : ℝ) * (4 * L) = L * 1 by rw [← mul_assoc]; norm_num,
              show (3 / 4 : ℝ) * (-L) = -(L * (3 / 4)) by rw [mul_neg, mul_comm],
              mul_neg r R, mul_sub L (23 / 8) (2 * r ^ 2),
              show L * (23 / 8 : ℝ) = L * (9 / 8) + L * (3 / 4) + L * 1 by rw [← mul_add, ← mul_add]; exact congrArg (L * ·) (by norm_num)]
            have hlin : ∀ a b c d e f g : ℝ, (a - (-b - d)) - (c - (-e - f)) + g = (a + b + g - c) - e + (d - f) := fun a b c d e f g => by
              simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_left_comm, add_comm]
            exact hlin _ _ _ _ _ _ _
          have h := halg (-Real.log (3 / 4)) (-Real.log r)
          rwa [neg_neg, neg_neg] at h
  have hcoef_nn : 0 ≤ (23 / 8 : ℝ) - 2 * r ^ 2 := by
    have : r ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hr0.le hr34.le 2
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left this zero_le_two).trans (by norm_num))
  have hnum_le : Lc * (23 / 8 - 2 * r ^ 2) - r * (-Real.log r) + (3 / 4 - r) ≤
      (28769 / 100000 : ℝ) * (23 / 8 - 2 * r ^ 2) - r * Lr + (3 / 4 - r) :=
    add_le_add (sub_le_sub (mul_le_mul_of_nonneg_right hLc_hi hcoef_nn) (mul_le_mul_of_nonneg_left hLr hr0.le)) le_rfl
  exact hG1_int.trans (sub_le_sub_right (sub_le_sub (hint_g.trans (div_le_div_of_nonneg_right hnum_le h1mr.le)) hloglam_lo) 1)

private lemma cubic_ge_right {c d1 d2 d3 s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b)
    (hd2 : 0 < d2) (hd3 : 0 < d3) (hcond : 2 * b / d2 ≤ 1 / d1) :
    c - b / d1 + b ^ 2 / d2 - b ^ 3 / d3 ≤ c - s / d1 + s ^ 2 / d2 - s ^ 3 / d3 := by
  have hsq : b ^ 2 - s ^ 2 ≤ (2 * b) * (b - s) := by
    rw [sq_sub_sq, two_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hsb) (sub_nonneg.mpr hsb)
  have h12 : (b ^ 2 - s ^ 2) / d2 ≤ (b - s) / d1 := by
    calc (b ^ 2 - s ^ 2) / d2 ≤ (2 * b) * (b - s) / d2 := div_le_div_of_nonneg_right hsq hd2.le
      _ = (2 * b / d2) * (b - s) := mul_div_right_comm _ _ _
      _ ≤ (1 / d1) * (b - s) := mul_le_mul_of_nonneg_right hcond (sub_nonneg.mpr hsb)
      _ = (b - s) / d1 := one_div_mul_eq_div _ _
  have hquad : c - b / d1 + b ^ 2 / d2 ≤ c - s / d1 + s ^ 2 / d2 := by
    have h1 := add_le_add (le_rfl : c - b / d1 + s ^ 2 / d2 ≤ _) h12
    rw [sub_div, sub_div] at h1
    have hL : c - b / d1 + s ^ 2 / d2 + (b ^ 2 / d2 - s ^ 2 / d2) = c - b / d1 + b ^ 2 / d2 := by
      rw [← add_sub_assoc, add_assoc (c - b / d1), add_comm (s ^ 2 / d2), ← add_assoc, add_sub_cancel_right]
    have hR : c - b / d1 + s ^ 2 / d2 + (b / d1 - s / d1) = c - s / d1 + s ^ 2 / d2 := by
      rw [add_right_comm (c - b / d1), ← add_sub_assoc, sub_add_cancel]
    rwa [hL, hR] at h1
  exact sub_le_sub hquad (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hsb 3) hd3.le)

private lemma spectral_U1_mid {s a b r Lr D : ℝ} {m n_r : ℕ}
    (hsa : a ≤ s) (hsb : s ≤ b) (ha0 : 0 < a) (hr0 : 0 < r) (hr34 : r < 3 / 4)
    (hLr_cert : r ≤ alternatingExpPoly 6 Lr) (hLr_nn : 0 ≤ Lr)
    (hr_cert : 2 * r - 1 ≤ alternatingExpPoly (2 * n_r) ((3 / 4 : ℝ) * b))
    (hM_cert : alternatingExpPoly 7 D ≤ MpolySum (2 * m) a) (hD_nn : 0 ≤ D)
    (hgap : b / 3000 + (((28769 / 100000 : ℝ) * (23 / 8 - 2 * r ^ 2) - r * Lr + (3 / 4 - r)) / (1 - r) -
      1403 / 10000 - 1) ≤ a / 12 - D / 2) :
    (1 / 3000 : ℝ) * min (s ^ 2) s ≤ logPhi s - (1 / 2) * Real.log (M s) := by
  have hs0 : 0 < s := lt_of_lt_of_le ha0 hsa
  have hb0 : 0 ≤ b := hs0.le.trans hsb
  have hLr : Lr ≤ -Real.log r := by
    have h1 : r ≤ Real.exp (-Lr) := hLr_cert.trans (alternatingExpPoly_even_le_exp_neg 3 hLr_nn)
    have h2 := Real.log_le_log hr0 h1
    rw [Real.log_exp] at h2; exact neg_le_neg_iff.mp (by rwa [neg_neg])
  have hpsi : r * psi s (1 / 2) ≤ psi s 0 := by
    have hexp : 2 * r - 1 ≤ Real.exp (-(3 / 4 : ℝ) * s) := by
      have h1 : 2 * r - 1 ≤ Real.exp (-((3 / 4 : ℝ) * b)) :=
        hr_cert.trans (alternatingExpPoly_even_le_exp_neg n_r (by positivity))
      exact h1.trans (Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left hsb (by norm_num))))
    have hr_le : r ≤ (1 + Real.exp (-(3 / 4 : ℝ) * s)) / 2 := by
      rw [le_div_iff₀ zero_lt_two, mul_comm]
      exact (sub_le_iff_le_add'.mp hexp)
    exact (mul_le_mul_of_nonneg_right hr_le (psi_pos s (1 / 2)).le).trans (psi_zero_div_half_ge hs0.le)
  have hG1 := G1_le_secant_three_quarters hs0 hr0 hr34 hpsi hLr
  have hT1 : a / 12 - D / 2 ≤ T1 s := by
    have hMa : Real.exp (-D) ≤ M a :=
      (exp_neg_le_alternatingExpPoly_odd 3 hD_nn).trans (hM_cert.trans (M_ge_MpolySum m ha0.le))
    have hlog := Real.log_le_log (Real.exp_pos _) hMa
    rw [Real.log_exp] at hlog
    have hTa : a / 12 - D / 2 ≤ T1 a := by
      unfold T1
      rw [show a / 12 - D / 2 = a / 12 + (1 / 2) * (-D) by rw [mul_neg, one_div_mul_eq_div, sub_eq_add_neg]]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (by positivity))
    exact hTa.trans (T1_monotoneOn (Set.mem_Ici.mpr ha0.le) (Set.mem_Ici.mpr hs0.le) hsa)
  have hmin : (1 / 3000 : ℝ) * min (s ^ 2) s ≤ b / 3000 := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right ((min_le_right _ _).trans hsb) (by positivity)
  rw [logPhi_sub_half_log_M_eq]
  exact hmin.trans (le_sub_iff_add_le.mpr (le_trans (add_le_add le_rfl hG1) (hgap.trans hT1)))

/-- Lemma 5.1 (U1): log Φ(s) - (1/2) log M_s ≥ (1/3000) min(s^2, s) for all s > 0. -/
lemma spectral_U1 {s : ℝ} (hs : 0 < s) :
    (1 / 3000 : ℝ) * min (s ^ 2) s ≤ logPhi s - (1 / 2) * Real.log (M s) := by
  by_cases h1 : s ≤ 7 / 5
  · rw [logPhi_sub_half_log_M_eq]
    have hmin : min (s ^ 2) s ≤ s ^ 2 := min_le_left _ _
    have hT1_lb : (7 / 360 : ℝ) * (1 / 2 - (7 / 5 : ℝ) / 6 + (7 / 5 : ℝ) ^ 2 / 24 - (7 / 5 : ℝ) ^ 3 / 120) * s ^ 2 ≤ T1 s := by
      have hexp : s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120 ≤ s - 1 + Real.exp (-s) := by
        have h := alternatingExpPoly_even_le_exp_neg 3 hs.le
        simp only [alternatingExpPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one, zero_add] at h
        have h4 : (-s) ^ 4 = s ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, neg_sq, ← pow_mul]
        have h5 : (-s) ^ 5 = -(s ^ 5) := by rw [pow_succ, h4, mul_neg, ← pow_succ]
        have h3 : (-s) ^ 3 = -(s ^ 3) := by rw [pow_succ, neg_sq, mul_neg, ← pow_succ]
        have h2 : (-s) ^ 2 = s ^ 2 := neg_sq s
        rw [h2, h3, h4, h5] at h
        refine (add_le_add (le_rfl : s - 1 ≤ _) h).trans_eq' ?_
        norm_num
        rw [neg_div 6 (s ^ 3), neg_div 120 (s ^ 5), ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg,
          ← add_sub_assoc, ← add_assoc, ← add_sub_assoc, ← add_assoc, ← add_sub_assoc,
          show s - 1 + 1 - s = 0 by rw [sub_add_cancel, sub_self], zero_add]
      have hp_ge : (1 / 2 : ℝ) - (7 / 5) / 6 + (7 / 5) ^ 2 / 24 - (7 / 5) ^ 3 / 120 ≤
          1 / 2 - s / 6 + s ^ 2 / 24 - s ^ 3 / 120 :=
        cubic_ge_right hs.le h1 (by norm_num) (by norm_num) (by norm_num)
      have hfac : s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120 =
          (1 / 2 - s / 6 + s ^ 2 / 24 - s ^ 3 / 120) * s ^ 2 := by
        rw [sub_mul, add_mul, sub_mul, one_div_mul_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_mul_eq_mul_div, ← pow_succ' s 2, ← pow_add s 2 2, ← pow_add s 3 2]
      calc (7 / 360 : ℝ) * (1 / 2 - (7 / 5) / 6 + (7 / 5) ^ 2 / 24 - (7 / 5) ^ 3 / 120) * s ^ 2
          ≤ (7 / 360 : ℝ) * ((1 / 2 - s / 6 + s ^ 2 / 24 - s ^ 3 / 120) * s ^ 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_ge (sq_nonneg s)) (by positivity)
        _ ≤ (7 / 360 : ℝ) * (s - 1 + Real.exp (-s)) := mul_le_mul_of_nonneg_left (hfac ▸ hexp) (by positivity)
        _ ≤ T1 s := T1_ge_exp hs.le
    have hG1_ub : G1 s ≤ s ^ 2 / (360 * (1 - (7 / 5 : ℝ) / 2 + (7 / 5 : ℝ) ^ 2 / 8 - (7 / 5 : ℝ) ^ 3 / 48)) := by
      let q : ℝ → ℝ := fun t => 1 - t / 2 + t ^ 2 / 8 - t ^ 3 / 48
      have hq_ge : q (7 / 5) ≤ q s :=
        cubic_ge_right hs.le h1 (by norm_num) (by norm_num) (by norm_num)
      have hqs_ge : q (7 / 5) ≤ Real.exp (-(s / 2)) := by
        have h := alternatingExpPoly_even_le_exp_neg 2 (half_pos hs).le
        have hqs_eq : q s = alternatingExpPoly 4 (s / 2) := by
          dsimp only [q]; unfold alternatingExpPoly
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
            Nat.cast_one, pow_zero, pow_one, zero_add]
          rw [neg_sq, show (-(s / 2)) ^ 3 = -((s / 2) ^ 3) by rw [pow_succ, neg_sq, mul_neg, ← pow_succ],
            div_pow, div_pow, neg_div, neg_div, div_div, div_div, ← sub_eq_add_neg, ← sub_eq_add_neg]
          norm_num; rw [div_div]; norm_num
        exact hq_ge.trans (hqs_eq ▸ h)
      have hexp_ub : Real.exp (s / 2) ≤ (q (7 / 5))⁻¹ := by
        rw [show s / 2 = -(-(s / 2)) from (neg_neg _).symm, Real.exp_neg]
        exact inv_anti₀ (by dsimp only [q]; norm_num) hqs_ge
      refine (G1_le_var_exp hs).trans ?_
      calc s ^ 2 * Real.exp (s / 2) / 360
          ≤ s ^ 2 * (q (7 / 5))⁻¹ / 360 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ub (sq_nonneg s)) (by norm_num)
        _ = s ^ 2 / (360 * q (7 / 5)) := by
            rw [div_eq_mul_inv (s ^ 2 * _), div_eq_mul_inv (s ^ 2), mul_inv, mul_assoc, mul_comm (q (7 / 5))⁻¹]
    have hnum : (1 / 3000 : ℝ) + 1 / (360 * (1 - (7 / 5 : ℝ) / 2 + (7 / 5 : ℝ) ^ 2 / 8 - (7 / 5 : ℝ) ^ 3 / 48)) ≤
        (7 / 360 : ℝ) * (1 / 2 - (7 / 5 : ℝ) / 6 + (7 / 5 : ℝ) ^ 2 / 24 - (7 / 5 : ℝ) ^ 3 / 120) := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hnum (sq_nonneg s)
    rw [add_mul, one_div_mul_eq_div (360 * _)] at hmul
    exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans
      (le_sub_iff_add_le.mpr ((add_le_add le_rfl hG1_ub).trans (hmul.trans hT1_lb)))
  by_cases h2 : s ≤ 33 / 20
  · exact spectral_U1_mid (a := 7 / 5) (b := 33 / 20) (r := 16 / 25) (Lr := 223 / 500) (D := 201 / 1000) (m := 3) (n_r := 4)
      (le_of_not_ge h1) h2 (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [Nat.cast_ofNat] using rat_le_alt (p := 16) (q := 25) (a := 223) (b := 500) (k := 5) (by decide) (by decide) (by decide)) (by norm_num)
      (by
        rw [show (2 : ℝ) * (16 / 25) - 1 = (7 : ℕ) / (25 : ℕ) by norm_num, show (3 / 4 : ℝ) * (33 / 20) = (99 : ℕ) / (80 : ℕ) by norm_num]
        exact rat_le_alt (p := 7) (q := 25) (a := 99) (b := 80) (k := 7) (by decide) (by decide) (by decide))
      (by simpa only [Nat.cast_ofNat] using alt_le_mpoly (a1 := 201) (b1 := 1000) (k1 := 6) (a2 := 7) (b2 := 5) (k2 := 5) (by decide) (by decide) (by decide)) (by norm_num) (by norm_num)
  by_cases h3 : s ≤ 2
  · exact spectral_U1_mid (a := 33 / 20) (b := 2) (r := 61 / 100) (Lr := 247 / 500) (D := 231 / 1000) (m := 3) (n_r := 4)
      (le_of_not_ge h2) h3 (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [Nat.cast_ofNat] using rat_le_alt (p := 61) (q := 100) (a := 247) (b := 500) (k := 5) (by decide) (by decide) (by decide)) (by norm_num)
      (by
        rw [show (2 : ℝ) * (61 / 100) - 1 = (11 : ℕ) / (50 : ℕ) by norm_num, show (3 / 4 : ℝ) * 2 = (3 : ℕ) / (2 : ℕ) by norm_num]
        exact rat_le_alt (p := 11) (q := 50) (a := 3) (b := 2) (k := 7) (by decide) (by decide) (by decide))
      (by simpa only [Nat.cast_ofNat] using alt_le_mpoly (a1 := 231) (b1 := 1000) (k1 := 6) (a2 := 33) (b2 := 20) (k2 := 5) (by decide) (by decide) (by decide)) (by norm_num) (by norm_num)
  by_cases h4 : s ≤ 3
  · exact spectral_U1_mid (a := 2) (b := 3) (r := 27 / 50) (Lr := 77 / 125) (D := 27 / 100) (m := 4) (n_r := 5)
      (le_of_not_ge h3) h4 (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [Nat.cast_ofNat] using rat_le_alt (p := 27) (q := 50) (a := 77) (b := 125) (k := 5) (by decide) (by decide) (by decide)) (by norm_num)
      (by
        rw [show (2 : ℝ) * (27 / 50) - 1 = (2 : ℕ) / (25 : ℕ) by norm_num, show (3 / 4 : ℝ) * 3 = (9 : ℕ) / (4 : ℕ) by norm_num]
        exact rat_le_alt (p := 2) (q := 25) (a := 9) (b := 4) (k := 9) (by decide) (by decide) (by decide))
      (by simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using alt_le_mpoly (a1 := 27) (b1 := 100) (k1 := 6) (a2 := 2) (b2 := 1) (k2 := 7) (by decide) (by decide) (by decide)) (by norm_num) (by norm_num)
  · have hs3 : (3 : ℝ) ≤ s := le_of_not_ge h4
    have hpsi : (1 / 2 : ℝ) * psi s (1 / 2) ≤ psi s 0 := by
      have h := (psi_half_lt_two_psi_zero hs).le
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
        (by rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul])
    have hLr : (173 / 250 : ℝ) ≤ -Real.log (1 / 2) := by
      have h1 : (1 / 2 : ℝ) ≤ alternatingExpPoly 6 (173 / 250) := by
        simpa only [Nat.cast_one, Nat.cast_ofNat] using rat_le_alt (p := 1) (q := 2) (a := 173) (b := 250) (k := 5) (by decide) (by decide) (by decide)
      have h2 := Real.log_le_log (by positivity) (h1.trans (alternatingExpPoly_even_le_exp_neg 3 (by norm_num)))
      rw [Real.log_exp] at h2; exact neg_le_neg_iff.mp (by rwa [neg_neg])
    have hG1 := G1_le_secant_three_quarters hs (by norm_num) (by norm_num) hpsi hLr
    have hT1 : (7 / 360 : ℝ) * (s - 1) ≤ T1 s :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)).trans (T1_ge_exp hs.le)
    have hmin : (1 / 3000 : ℝ) * min (s ^ 2) s ≤ (1 / 3000 : ℝ) * s :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have hlin : (1 / 3000 : ℝ) * s +
        (((28769 / 100000 : ℝ) * (23 / 8 - 2 * (1 / 2 : ℝ) ^ 2) -
          (1 / 2) * (173 / 250) + (3 / 4 - 1 / 2)) / (1 - 1 / 2) - 1403 / 10000 - 1) ≤
        (7 / 360 : ℝ) * (s - 1) := by
      have h1 : (3 : ℝ) * (7 / 360 - 1 / 3000) ≤ s * (7 / 360 - 1 / 3000) :=
        mul_le_mul_of_nonneg_right hs3 (by norm_num)
      have h2 : (7 / 360 : ℝ) +
          (((28769 / 100000 : ℝ) * (23 / 8 - 2 * (1 / 2 : ℝ) ^ 2) -
            (1 / 2) * (173 / 250) + (3 / 4 - 1 / 2)) / (1 - 1 / 2) - 1403 / 10000 - 1) ≤
          (3 : ℝ) * (7 / 360 - 1 / 3000) := by norm_num
      have h3 := h2.trans h1
      rw [mul_sub s (7 / 360 : ℝ) (1 / 3000), mul_comm s (7 / 360 : ℝ), mul_comm s (1 / 3000 : ℝ)] at h3
      have h4 := add_le_add h3 (le_rfl : (1 / 3000 : ℝ) * s - 7 / 360 ≤ _)
      rw [show (7 / 360 : ℝ) * s - (1 / 3000) * s + ((1 / 3000) * s - 7 / 360) =
            (7 / 360) * (s - 1) by
          rw [mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel]] at h4
      exact h4.trans_eq' (by
        rw [← add_sub_assoc, add_comm ((1 / 3000 : ℝ) * s), add_assoc (7 / 360 : ℝ),
          add_sub_assoc, add_comm (7 / 360 : ℝ), ← add_sub_assoc, sub_add_cancel])
    rw [logPhi_sub_half_log_M_eq]
    exact hmin.trans (le_sub_iff_add_le.mpr ((add_le_add le_rfl hG1).trans (hlin.trans hT1)))

/-- Lemma 5.1 (U2): s/12 + log Φ(s) > log Φ(s) - (1/2) log M_s ≥ (1/3000) min(s^2, s) for s > 0. -/
lemma spectral_U2 {s : ℝ} (hs : 0 < s) :
    (1 / 3000 : ℝ) * min (s ^ 2) s ≤ s / 12 + logPhi s := by
  have h1 := spectral_U1 hs
  have h2 := (spectral_U5 hs.le).1
  have h2' : -(1 / 2 * Real.log (M s)) ≤ s / 12 := by
    rw [← neg_neg (s / 12), ← neg_div]; exact neg_le_neg h2
  calc (1 / 3000 : ℝ) * min (s ^ 2) s ≤ logPhi s - (1 / 2) * Real.log (M s) := h1
    _ = -(1 / 2 * Real.log (M s)) + logPhi s := by rw [sub_eq_add_neg, add_comm]
    _ ≤ s / 12 + logPhi s := add_le_add h2' le_rfl

/-- Lemma 5.2 (Decreasing-Ratio Association Lemma): if μ is a probability measure supported on S,
and f, g are bounded positive measurable functions with both g and f / g nonincreasing on S, then
(∫ f dμ) * √(∫ g^2 dμ) ≤ ∫ (f * g) dμ. -/
private lemma sq_le_mul_of_quad_nonneg {A B C : ℝ} (hA : 0 ≤ A)
    (hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C) : B ^ 2 ≤ A * C := by
  rcases hA.eq_or_lt with rfl | hpos
  · have hB0 : B = 0 := by
      by_contra hne
      have hq := hquad ((C + 1) / (2 * B))
      rw [mul_zero, zero_sub,
        show 2 * ((C + 1) / (2 * B)) * B = C + 1 by rw [mul_right_comm, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)],
        neg_add, add_right_comm, neg_add_cancel, zero_add] at hq
      exact not_lt.mpr hq neg_one_lt_zero
    rw [hB0, zero_pow two_ne_zero, zero_mul]
  · have hq := hquad (B / A)
    have hmul := mul_nonneg hpos.le hq
    have halg : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      rw [mul_add, mul_sub, div_pow, mul_comm (B ^ 2 / A ^ 2) A, ← mul_assoc A A, ← sq A,
        mul_div_cancel₀ _ (pow_ne_zero 2 hpos.ne'), mul_assoc 2, mul_left_comm A 2, ← mul_assoc A,
        mul_div_cancel₀ _ hpos.ne', ← sq B, two_mul, sub_add_eq_sub_sub, sub_self, zero_sub, neg_add_eq_sub]
    rw [halg] at hmul; exact sub_nonneg.mp hmul

lemma decreasing_ratio_association {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
    (hS : ∀ᵐ x ∂μ, x ∈ S) {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_pos : ∀ x ∈ S, 0 < f x) (hg_pos : ∀ x ∈ S, 0 < g x)
    {C : ℝ} (hf_bd : ∀ x ∈ S, f x ≤ C) (hg_bd : ∀ x ∈ S, g x ≤ C)
    (hh_bd : ∀ x ∈ S, f x / g x ≤ C)
    (hg_anti : AntitoneOn g S) (hh_anti : AntitoneOn (fun x => f x / g x) S) :
    (∫ x, f x ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  let h : ℝ → ℝ := fun x => f x / g x
  have hC_nn : 0 ≤ C := by
    have hne : (S : Set ℝ).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hS
      have h0 : μ Set.univ = 0 := by rw [ae_iff] at hS; simp at hS
      rw [measure_univ] at h0; exact one_ne_zero h0
    obtain ⟨x₀, hx₀⟩ := hne
    exact le_trans (hf_pos x₀ hx₀).le (hf_bd x₀ hx₀)
  have hint_f : Integrable f μ := (integrable_const C).mono' hf_meas.aestronglyMeasurable
    (hS.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_pos (hf_pos x hx)]; exact hf_bd x hx)
  have hint_g2 : Integrable (fun x => (g x) ^ 2) μ := (integrable_const (C ^ 2)).mono'
    (hg_meas.pow_const 2).aestronglyMeasurable
    (hS.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hg_pos x hx).le (hg_bd x hx) 2)
  have hint_h : Integrable h μ := (integrable_const C).mono'
    (hf_meas.div hg_meas).aestronglyMeasurable
    (hS.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (hf_pos x hx) (hg_pos x hx))]
      exact hh_bd x hx)
  have hint_fg : Integrable (fun x => f x * g x) μ := (integrable_const (C * C)).mono'
    (hf_meas.mul hg_meas).aestronglyMeasurable
    (hS.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (hf_pos x hx) (hg_pos x hx))]
      exact mul_le_mul (hf_bd x hx) (hg_bd x hx) (hg_pos x hx).le hC_nn)
  have hg2h_ae : (fun x => (g x) ^ 2 * h x) =ᵐ[μ] (fun x => f x * g x) :=
    hS.mono fun x hx => by dsimp only [h]; rw [sq, mul_assoc, mul_div_cancel₀ _ (hg_pos x hx).ne', mul_comm]
  -- Step 1: Chebyshev's association inequality: (∫ g^2) * (∫ h) ≤ ∫ (f * g)
  have hcheb : (∫ x, (g x) ^ 2 ∂μ) * (∫ x, h x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
    let F : ℝ × ℝ → ℝ := fun p => ((g p.1) ^ 2 - (g p.2) ^ 2) * (h p.1 - h p.2)
    have hS2 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ S ∧ p.2 ∈ S :=
      (Measure.quasiMeasurePreserving_fst.ae hS).and (Measure.quasiMeasurePreserving_snd.ae hS)
    have hF_nn : ∀ᵐ p ∂(μ.prod μ), 0 ≤ F p := hS2.mono fun p ⟨hp1, hp2⟩ => by
      dsimp only [F]
      rcases le_total p.1 p.2 with hle | hle
      · have h1 : (g p.2) ^ 2 ≤ (g p.1) ^ 2 := pow_le_pow_left₀ (hg_pos p.2 hp2).le (hg_anti hp1 hp2 hle) 2
        have h2 : h p.2 ≤ h p.1 := hh_anti hp1 hp2 hle
        exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
      · have h1 : (g p.1) ^ 2 ≤ (g p.2) ^ 2 := pow_le_pow_left₀ (hg_pos p.1 hp1).le (hg_anti hp2 hp1 hle) 2
        have h2 : h p.1 ≤ h p.2 := hh_anti hp2 hp1 hle
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr h2)
    have hF_int : Integrable F (μ.prod μ) := by
      have hmeas : Measurable F :=
        (((hg_meas.comp measurable_fst).pow_const 2).sub ((hg_meas.comp measurable_snd).pow_const 2)).mul
          (((hf_meas.div hg_meas).comp measurable_fst).sub ((hf_meas.div hg_meas).comp measurable_snd))
      refine (integrable_const (C ^ 2 * C)).mono' hmeas.aestronglyMeasurable (hS2.mono fun p ⟨hp1, hp2⟩ => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hg12 : (g p.1) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (hg_pos p.1 hp1).le (hg_bd p.1 hp1) 2
      have hg22 : (g p.2) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (hg_pos p.2 hp2).le (hg_bd p.2 hp2) 2
      have ha1 : |(g p.1) ^ 2 - (g p.2) ^ 2| ≤ C ^ 2 := abs_le.mpr
        ⟨by rw [← zero_sub]; exact sub_le_sub (sq_nonneg _) hg22, le_trans (sub_le_self _ (sq_nonneg _)) hg12⟩
      have ha2 : |h p.1 - h p.2| ≤ C := abs_le.mpr
        ⟨by rw [← zero_sub]; exact sub_le_sub (div_pos (hf_pos p.1 hp1) (hg_pos p.1 hp1)).le (hh_bd p.2 hp2),
          le_trans (sub_le_self _ (div_pos (hf_pos p.2 hp2) (hg_pos p.2 hp2)).le) (hh_bd p.1 hp1)⟩
      exact mul_le_mul ha1 ha2 (abs_nonneg _) (sq_nonneg C)
    have h0 : 0 ≤ ∫ p, F p ∂(μ.prod μ) := integral_nonneg_of_ae hF_nn
    rw [integral_prod _ hF_int] at h0
    have hinner : ∀ x : ℝ, ∫ y, F (x, y) ∂μ =
        ((g x) ^ 2 * h x - (g x) ^ 2 * (∫ y, h y ∂μ)) -
        ((∫ y, (g y) ^ 2 ∂μ) * h x - ∫ y, (g y) ^ 2 * h y ∂μ) := fun x => by
      simp_rw [show ∀ y : ℝ, F (x, y) = ((g x) ^ 2 * h x - (g x) ^ 2 * h y) - ((g y) ^ 2 * h x - (g y) ^ 2 * h y) from
        fun y => by dsimp only [F]; rw [sub_mul, mul_sub, mul_sub]]
      have hint_g2h : Integrable (fun y => (g y) ^ 2 * h y) μ := hint_fg.congr hg2h_ae.symm
      have hi12 : Integrable (fun y => (g x) ^ 2 * h x - (g x) ^ 2 * h y) μ := (integrable_const _).sub (hint_h.const_mul _)
      have hi34 : Integrable (fun y => (g y) ^ 2 * h x - (g y) ^ 2 * h y) μ := (hint_g2.mul_const _).sub hint_g2h
      rw [integral_sub hi12 hi34,
        integral_sub (integrable_const _) (hint_h.const_mul _), integral_sub (hint_g2.mul_const _) hint_g2h,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_mul_const]
    simp_rw [hinner] at h0
    have hint_g2h : Integrable (fun y => (g y) ^ 2 * h y) μ := hint_fg.congr hg2h_ae.symm
    have ho12 : Integrable (fun x => (g x) ^ 2 * h x - (g x) ^ 2 * ∫ y, h y ∂μ) μ := hint_g2h.sub (hint_g2.mul_const _)
    have ho34 : Integrable (fun x => (∫ y, (g y) ^ 2 ∂μ) * h x - ∫ y, (g y) ^ 2 * h y ∂μ) μ := (hint_h.const_mul _).sub (integrable_const _)
    rw [integral_sub ho12 ho34,
      integral_sub hint_g2h (hint_g2.mul_const _), integral_sub (hint_h.const_mul _) (integrable_const _),
      integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_congr_ae hg2h_ae] at h0
    have h2 : 0 ≤ 2 * (∫ x, f x * g x ∂μ - (∫ x, (g x) ^ 2 ∂μ) * (∫ x, h x ∂μ)) :=
      h0.trans_eq (by
        have halg : ∀ a b : ℝ, a - b - (b - a) = 2 * (a - b) := fun a b => by
          rw [two_mul, sub_sub_eq_add_sub, add_sub_assoc]
        exact halg _ _)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h2 zero_lt_two)
  -- Step 2: Cauchy-Schwarz: (∫ f)^2 ≤ (∫ f*g) * (∫ h)
  have hcs : (∫ x, f x ∂μ) ^ 2 ≤ (∫ x, f x * g x ∂μ) * (∫ x, h x ∂μ) := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, f x * g x ∂μ) - 2 * t * (∫ x, f x ∂μ) + (∫ x, h x ∂μ) := fun t => by
      have hnn : 0 ≤ ∫ x, (t * g x * Real.sqrt (h x) - Real.sqrt (h x)) ^ 2 ∂μ :=
        integral_nonneg fun _ => sq_nonneg _
      have hae : (fun x => (t * g x * Real.sqrt (h x) - Real.sqrt (h x)) ^ 2) =ᵐ[μ]
          fun x => (t ^ 2 * (f x * g x) - 2 * t * f x) + h x := hS.mono fun x hx => by
        have hh_pos : 0 < h x := div_pos (hf_pos x hx) (hg_pos x hx)
        have hsq : (Real.sqrt (h x)) ^ 2 = h x := Real.sq_sqrt hh_pos.le
        have hgh : g x * h x = f x := mul_div_cancel₀ _ (ne_of_gt (hg_pos x hx))
        have hg2h : (g x) ^ 2 * h x = f x * g x := by rw [sq, mul_assoc, hgh, mul_comm]
        calc (t * g x * Real.sqrt (h x) - Real.sqrt (h x)) ^ 2
            = ((t * g x - 1) * Real.sqrt (h x)) ^ 2 := by rw [sub_mul, one_mul]
          _ = (t * g x - 1) ^ 2 * (Real.sqrt (h x)) ^ 2 := mul_pow _ _ 2
          _ = (t ^ 2 * (g x) ^ 2 - 2 * t * g x + 1) * h x := by
                rw [hsq, sub_sq, mul_pow, mul_one, one_pow, mul_assoc 2]
          _ = t ^ 2 * ((g x) ^ 2 * h x) - 2 * t * (g x * h x) + h x := by
                rw [add_mul, sub_mul, one_mul, mul_assoc, mul_assoc]
          _ = (t ^ 2 * (f x * g x) - 2 * t * f x) + h x := by rw [hg2h, hgh]
      have hc1 : Integrable (fun x => t ^ 2 * (f x * g x)) μ := hint_fg.const_mul _
      have hc2 : Integrable (fun x => 2 * t * f x) μ := hint_f.const_mul _
      have hc12 : Integrable (fun x => t ^ 2 * (f x * g x) - 2 * t * f x) μ := hc1.sub hc2
      rw [integral_congr_ae hae, integral_add hc12 hint_h, integral_sub hc1 hc2,
        integral_const_mul, integral_const_mul] at hnn
      exact hnn
    exact sq_le_mul_of_quad_nonneg
      (integral_nonneg_of_ae (hS.mono fun x hx => mul_nonneg (hf_pos x hx).le (hg_pos x hx).le)) hquad
  -- Step 3: Combine and take square root
  have hg2_nn : 0 ≤ ∫ x, (g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hfg_nn : 0 ≤ ∫ x, f x * g x ∂μ := integral_nonneg_of_ae (hS.mono fun x hx => mul_nonneg (hf_pos x hx).le (hg_pos x hx).le)
  have hf_nn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg_of_ae (hS.mono fun x hx => (hf_pos x hx).le)
  have hsq : ((∫ x, f x ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ)) ^ 2 ≤ (∫ x, f x * g x ∂μ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hg2_nn]
    calc (∫ x, f x ∂μ) ^ 2 * (∫ x, (g x) ^ 2 ∂μ)
        ≤ ((∫ x, f x * g x ∂μ) * (∫ x, h x ∂μ)) * (∫ x, (g x) ^ 2 ∂μ) := mul_le_mul_of_nonneg_right hcs hg2_nn
      _ = (∫ x, f x * g x ∂μ) * ((∫ x, (g x) ^ 2 ∂μ) * (∫ x, h x ∂μ)) := by ac_rfl
      _ ≤ (∫ x, f x * g x ∂μ) * (∫ x, f x * g x ∂μ) := mul_le_mul_of_nonneg_left hcheb hfg_nn
      _ = (∫ x, f x * g x ∂μ) ^ 2 := (sq _).symm
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (mul_nonneg hf_nn (Real.sqrt_nonneg _)), Real.sqrt_sq hfg_nn] at hrt


private lemma sqrt_M_mul_exp_lt_psi_zero {s : ℝ} (hs : 0 < s) :
    Real.sqrt (M s) * Real.exp (-s / 4) < psi s 0 := by
  have hM_half : M s = 2 * ∫ w in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * w ^ 2) * phi s w := by
    rw [show M s = 2 * ∫ w in Set.Icc (0 : ℝ) (1 / 2), psi s (1 / 2 + w) from
      integral_Icc_zero_one_symm_shift (continuous_psi s) (psi_symm s)]
    exact congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Icc fun w _ => by
      unfold phi; rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul])
  have hcont_phi : Continuous (phi s) :=
    continuous_iff_continuousAt.mpr fun w => (phi_hasDerivAt s w).continuousAt
  have hM_lt : M s < phi s (1 / 2) * (2 * ∫ w in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * w ^ 2)) := by
    let g : ℝ → ℝ := fun w => Real.exp (-s * w ^ 2) * (phi s (1 / 2) - phi s w)
    have hg_pos : 0 < ∫ w in Set.Icc (0 : ℝ) (1 / 2), g w :=
      integral_Icc_pos_of_cont (c := 0) (by norm_num) ((by fun_prop : Continuous fun w : ℝ => Real.exp (-s * w ^ 2)).mul (continuous_const.sub hcont_phi))
        (fun w hw => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ((phi_strictMonoOn hs).monotoneOn hw ⟨by norm_num, le_rfl⟩ hw.2)))
        ⟨le_rfl, by norm_num⟩ (mul_pos (Real.exp_pos _) (sub_pos.mpr (phi_strictMonoOn hs ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num))))
    have hdiff : ∫ w in Set.Icc (0 : ℝ) (1 / 2), g w =
        phi s (1 / 2) * (∫ w in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * w ^ 2)) -
        ∫ w in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * w ^ 2) * phi s w := by
      have hrew : ∀ w : ℝ, g w = phi s (1 / 2) * Real.exp (-s * w ^ 2) - Real.exp (-s * w ^ 2) * phi s w := fun w => by
        dsimp only [g]; rw [mul_sub, mul_comm (Real.exp _) (phi s (1 / 2))]
      simp_rw [hrew]
      have hi1 : IntegrableOn (fun w : ℝ => phi s (1 / 2) * Real.exp (-s * w ^ 2)) (Set.Icc 0 (1 / 2)) volume :=
        integrableOn_Icc_cont (by fun_prop)
      have hi2 : IntegrableOn (fun w : ℝ => Real.exp (-s * w ^ 2) * phi s w) (Set.Icc 0 (1 / 2)) volume :=
        integrableOn_Icc_cont ((by fun_prop : Continuous fun w : ℝ => Real.exp (-s * w ^ 2)).mul hcont_phi)
      rw [integral_sub hi1 hi2, integral_const_mul]
    rw [hdiff, sub_pos] at hg_pos; rw [hM_half, mul_left_comm]; exact mul_lt_mul_of_pos_left hg_pos zero_lt_two
  have hphi_ge : 2 * ∫ t in Set.Icc (0 : ℝ) (1 / 2), Real.exp (-s * t ^ 2) ≤ phi s (1 / 2) := by
    rw [phi_eq_cosh]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_Icc_cont (by fun_prop))
      (integrableOn_Icc_cont (by fun_prop)) measurableSet_Icc fun t _ =>
        le_mul_of_one_le_right (Real.exp_pos _).le (one_le_cosh' _)) zero_le_two
  have hsqrt_lt : Real.sqrt (M s) < phi s (1 / 2) := by
    rw [← Real.sqrt_sq (phi_pos s (1 / 2)).le]
    exact Real.sqrt_lt_sqrt (M_pos s).le (lt_of_lt_of_le hM_lt
      ((mul_le_mul_of_nonneg_left hphi_ge (phi_pos s (1 / 2)).le).trans_eq (sq _).symm))
  refine (mul_lt_mul_of_pos_right hsqrt_lt (Real.exp_pos (-s / 4))).trans_eq ?_
  rw [phi_half_eq, mul_right_comm, ← Real.exp_add, show s / 4 + -s / 4 = 0 by rw [neg_div, add_neg_cancel],
    Real.exp_zero, one_mul]

/-- Theorem 4.2: For unanimous quota q = 1, the statistic strictly dominates every single
anecdote in every dimension k ≥ 1. -/
theorem stat_strictly_dominates_q_one {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {k : ℕ} (hk : 0 < k) :
    Real.sqrt (varStat k τ) * τ (anecRadius k (cubeCenter k) 1) < statQuantile k τ 1 := by
  obtain ⟨ν, hν_prob, hν0, hrep⟩ := schoenberg_representation hτ
  have hν_Ioi : ν (Set.Ioi 0) = 1 := by
    have hc : Set.Ioi (0 : ℝ) = (Set.Iic 0)ᶜ := Set.compl_Iic.symm
    rw [hc, prob_compl_eq_one_sub measurableSet_Iic, hν0, tsub_zero]
  let μ0 : Measure ℝ := ν.restrict (Set.Ioi 0)
  have hμ0_prob : IsProbabilityMeasure μ0 := ⟨by rw [Measure.restrict_apply_univ, hν_Ioi]⟩
  have hμ0_S : ∀ᵐ s ∂μ0, s ∈ Set.Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  let f : ℝ → ℝ := fun s => Real.exp (-s * (k : ℝ) / 4)
  let g : ℝ → ℝ := fun s => (M s) ^ ((k : ℝ) / 2)
  have hratio_anti : AntitoneOn (fun s : ℝ => f s / g s) (Set.Ici 0) := by
    let L : ℝ → ℝ := fun s => -s * (k : ℝ) / 4 - ((k : ℝ) / 2) * Real.log (M s)
    have hdL : ∀ s : ℝ, HasDerivAt L (-(k : ℝ) / 4 + ((k : ℝ) / 2) * h0 s) s := fun s => by
      dsimp only [L]; unfold h0
      have h1 : HasDerivAt (fun x : ℝ => -x * (k : ℝ) / 4) (-(k : ℝ) / 4) s := by
        have hid : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
        refine ((hid.neg.mul_const (k : ℝ)).div_const 4).congr_deriv (Eq.symm ?_)
        rw [neg_mul, one_mul]
      have h2 := ((M_hasDerivAt s).log (M_pos s).ne').const_mul ((k : ℝ) / 2)
      refine (h1.sub h2).congr_deriv (Eq.symm ?_)
      rw [neg_div (M s), mul_neg, sub_neg_eq_add]
    have hL_anti : AntitoneOn L (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => (hdL s).continuousAt.continuousWithinAt)
        (fun s _ => (hdL s).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs; rw [(hdL s).deriv]
      have hU4 := spectral_U4 (Set.mem_Ioi.mp hs)
      have hc4_nn : 0 ≤ c4 * min s 1 := mul_nonneg (by unfold c4; positivity) (le_min (Set.mem_Ioi.mp hs).le zero_le_one)
      have hh0_le : h0 s ≤ 1 / 6 := sub_nonneg.mp (le_trans hc4_nn hU4)
      have hmul : ((k : ℝ) / 2) * h0 s ≤ (k : ℝ) / 12 :=
        (mul_le_mul_of_nonneg_left hh0_le (by positivity)).trans_eq
          (by rw [div_mul_div_comm, mul_one, show (2 : ℝ) * 6 = 12 by norm_num])
      have hle4 : (k : ℝ) / 12 ≤ (k : ℝ) / 4 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) (by norm_num)
      have hadd := add_le_add (le_rfl : -(k : ℝ) / 4 ≤ _) (le_trans hmul hle4)
      exact hadd.trans_eq (by rw [neg_div, neg_add_cancel])
    intro s₁ hs₁ s₂ hs₂ h12
    have heq : ∀ s : ℝ, f s / g s = Real.exp (L s) := fun s => by
      dsimp only [f, g, L]; rw [Real.rpow_def_of_pos (M_pos s), ← Real.exp_sub]; congr 1; ac_rfl
    dsimp only; rw [heq s₁, heq s₂]
    exact Real.exp_le_exp.mpr (hL_anti hs₁ hs₂ h12)
  have hassoc := @decreasing_ratio_association μ0 hμ0_prob (Set.Ioi 0) hμ0_S f g
    (by fun_prop : Measurable f) (continuous_M.rpow_const fun s => Or.inl (M_pos s).ne').measurable
    (fun _ _ => Real.exp_pos _) (fun s _ => Real.rpow_pos_of_pos (M_pos s) _) 1
    (fun s hs => Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (Nat.cast_nonneg k)) (by norm_num)))
    (fun s hs => Real.rpow_le_one (M_pos s).le (M_le_one hs.le) (by positivity))
    (fun s hs => by
      have h0 : f 0 / g 0 = 1 := by dsimp only [f, g]; simp [M_zero_eq]
      exact h0 ▸ hratio_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs.le)
    (fun s₁ _ s₂ _ h12 => Real.rpow_le_rpow (M_pos s₂).le (M_antitone h12) (by positivity))
    (hratio_anti.mono Set.Ioi_subset_Ici_self)
  have hg2 : ∀ s : ℝ, (g s) ^ 2 = (M s) ^ k := fun s => by
    dsimp only [g]
    rw [← Real.rpow_natCast ((M s) ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul (M_pos s).le,
      show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by push_cast; exact div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  simp_rw [hg2] at hassoc
  have hLHS : Real.sqrt (varStat k τ) * τ (anecRadius k (cubeCenter k) 1) =
      (∫ s, f s ∂μ0) * Real.sqrt (∫ s, (M s) ^ k ∂μ0) := by
    rw [varStat_eq_spectral hrep, anecRadius_center_one hk, hrep _ (by positivity), mul_comm]
    refine congrArg (· * Real.sqrt (∫ s, (M s) ^ k ∂μ0)) (setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_)
    dsimp only [f]; congr 1
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k), show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_div_assoc]
  have hint_fg : IntegrableOn (fun s => f s * g s) (Set.Ioi 0) ν := by
    refine (integrable_const (1 : ℝ)).mono'
      ((by fun_prop : Continuous f).mul (continuous_M.rpow_const fun s => Or.inl (M_pos s).ne')).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (M_pos s) _))]
    have h1 : f s ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (Nat.cast_nonneg k)) (by norm_num))
    have h2 : g s ≤ 1 := Real.rpow_le_one (M_pos s).le (M_le_one hs.le) (by positivity)
    calc f s * g s ≤ 1 * 1 := mul_le_mul h1 h2 (Real.rpow_pos_of_pos (M_pos s) _).le zero_le_one
      _ = 1 := one_mul 1
  have hint_prod : ∀ u : Fin k → ℝ, IntegrableOn (fun s : ℝ => ∏ i : Fin k, psi s (u i)) (Set.Ioi 0) ν := fun u => by
    have hcont : Continuous (fun s : ℝ => ∏ i : Fin k, psi s (u i)) :=
      continuous_finset_prod' Finset.univ (fun i s => psi s (u i)) fun i _ => continuous_psi_left (u i)
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (psi_pos _ _).le)]
      exact finset_prod_le_one_nonneg Finset.univ (fun i _ => (psi_pos _ _).le) (fun i _ => psi_le_one hs.le _)
  have hint_psi0k : IntegrableOn (fun s : ℝ => (psi s 0) ^ k) (Set.Ioi 0) ν := by
    have heq : (fun s : ℝ => (psi s 0) ^ k) = fun s => ∏ i : Fin k, psi s ((0 : Fin k → ℝ) i) := by
      ext s; simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [heq]; exact hint_prod 0
  have hstrict : ∫ s in Set.Ioi (0 : ℝ), f s * g s ∂ν < ∫ s in Set.Ioi (0 : ℝ), (psi s 0) ^ k ∂ν :=
    setIntegral_lt_of_forall_lt hν0 hint_fg hint_psi0k fun s hs => by
      have hfg_eq : f s * g s = (Real.sqrt (M s) * Real.exp (-s / 4)) ^ k := by
        dsimp only [f, g]
        rw [mul_pow, ← Real.exp_nat_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((M s) ^ (1 / 2 : ℝ)) k,
          ← Real.rpow_mul (M_pos s).le, mul_comm]
        congr 1
        · congr 1; rw [one_div_mul_eq_div]
        · congr 1; rw [← mul_div_assoc, mul_comm (k : ℝ)]
      rw [hfg_eq]
      exact pow_lt_pow_left₀ (sqrt_M_mul_exp_lt_psi_zero hs) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hk.ne'
  have hc1_ge : ∫ s in Set.Ioi (0 : ℝ), (psi s 0) ^ k ∂ν ≤ statQuantile k τ 1 := by
    have hspec := statQuantile_spec hτ k zero_lt_one le_rfl
    have hzero_eq : covStat k τ 0 = ∫ s in Set.Ioi (0 : ℝ), (psi s 0) ^ k ∂ν := by
      rw [covStat_eq_spectral hrep 0]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hzero_eq, ← hspec.2]
    have hset_eq : {x ∈ Cube k | covStat k τ 0 ≤ covStat k τ x} = Cube k := by
      ext x; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hx
      rw [covStat_eq_spectral hrep 0, covStat_eq_spectral hrep x]
      refine setIntegral_mono_on (hint_prod 0) (hint_prod x) measurableSet_Ioi fun s hs => ?_
      exact finset_prod_le_prod_nonneg Finset.univ (fun i _ => (psi_pos s 0).le)
        (fun i _ => psi_zero_le_psi hs (Set.mem_univ_pi.mp hx i))
    rw [hset_eq, volume_cube, ENNReal.ofReal_one]
  rw [hLHS]
  exact lt_of_le_of_lt hassoc (lt_of_lt_of_le hstrict hc1_ge)

/-! ## Section 7: Empirical Lower Bound, Chebyshev Radius Bound, and Prékopa–Leindler Log-Concavity -/

noncomputable def empEps (_ : ℕ) : ℝ := (1 / 1500 : ℝ)

noncomputable def empGrid (_ : ℕ) : ℕ := 3000

noncomputable def empDelta (k : ℕ) : ℝ := (27000000000 : ℝ) / (k : ℝ)

noncomputable def empCDF (k : ℕ) (t : ℝ) (x : Fin k → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i : Fin k, if |x i - 1 / 2| ≤ t then (1 : ℝ) else 0

def goodEmpSet (k : ℕ) : Set (Fin k → ℝ) :=
  {x ∈ Cube k | ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), |empCDF k t x - 2 * t| ≤ empEps k}

noncomputable def logPhiEps (k : ℕ) (s : ℝ) : ℝ :=
  logPhi s - empEps k * (Real.log (phi s (1 / 2)) - Real.log (phi s 0))

noncomputable def Fk (k : ℕ) (rTilde : ℝ) (s : ℝ) : ℝ :=
  Real.exp (-s * rTilde ^ 2) * Real.exp ((k : ℝ) * logPhiEps k s)

private lemma integral_cube_sum_sq_eq (k : ℕ) {z : ℝ → ℝ} (hz_meas : Measurable z)
    {B : ℝ} (hz_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |z u| ≤ B)
    (hz_mean : ∫ u in Set.Icc (0 : ℝ) 1, z u = 0) :
    ∫ x in Cube k, (∑ i : Fin k, z (x i)) ^ 2 = (k : ℝ) * ∫ u in Set.Icc (0 : ℝ) 1, (z u) ^ 2 := by
  have hz_int : IntegrableOn z (Set.Icc 0 1) volume :=
    (integrableOn_Icc_const 0 1 B).mono' hz_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => by rw [Real.norm_eq_abs]; exact hz_bd u hu)
  have hz2_int : IntegrableOn (fun u => (z u) ^ 2) (Set.Icc 0 1) volume :=
    (integrableOn_Icc_const 0 1 (B ^ 2)).mono' (hz_meas.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hz_bd u hu) 2)
  have hpi := integral_pi_prod_sum_sq (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) k
    (p := fun _ => (1 : ℝ)) (z := z) (integrableOn_Icc_const 0 1 1) (integral_Icc_zero_one_const 1)
    (by simp only [one_mul]; exact hz_int) (by simpa using hz_mean) (by simp only [one_mul]; exact hz2_int)
  simpa [← volume_restrict_cube_eq_pi k] using hpi.2

private lemma cube_markov_sq {k : ℕ} {g : (Fin k → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun x => (g x) ^ 2) (Cube k) volume) {ε B : ℝ} (hε : 0 < ε)
    (hvar : ∫ x in Cube k, (g x) ^ 2 ≤ B) :
    volume {x ∈ Cube k | ε ≤ |g x|} ≤ ENNReal.ofReal (B / ε ^ 2) := by
  let E : Set (Fin k → ℝ) := {x ∈ Cube k | ε ≤ |g x|}
  have hE_meas : MeasurableSet E := (measurableSet_cube k).inter (measurableSet_le measurable_const (continuous_abs.measurable.comp hg_meas))
  have hE_sub : E ⊆ Cube k := fun _ hx => hx.1
  have hfin : volume E ≠ ⊤ := ne_top_of_le_ne_top (by rw [volume_cube]; exact ENNReal.one_ne_top) (measure_mono hE_sub)
  have h1 : ε ^ 2 * volume.real E ≤ ∫ x in Cube k, (g x) ^ 2 := by
    have ha : ∫ _x in E, ε ^ 2 ≤ ∫ x in E, (g x) ^ 2 :=
      setIntegral_mono_on (integrableOn_const hfin) (hg_int.mono_set hE_sub) hE_meas fun x hx => by
        rw [← sq_abs (g x)]; exact pow_le_pow_left₀ hε.le hx.2 2
    rw [setIntegral_const, smul_eq_mul, mul_comm] at ha
    exact ha.trans (setIntegral_mono_set hg_int (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hE_sub))
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sq_pos_of_pos hε)).mpr ((mul_comm (volume.real E) (ε ^ 2) ▸ h1).trans hvar))

private lemma cube_chebyshev_two_sided {k : ℕ} (hk : 0 < k) {t ε : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hε : 0 < ε) :
    volume {x ∈ Cube k | ε < |empCDF k t x - 2 * t|} ≤
      ENNReal.ofReal (1 / ((k : ℝ) * ε ^ 2)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let A : Set ℝ := Set.Icc (1 / 2 - t) (1 / 2 + t)
  let z : ℝ → ℝ := fun u => (if |u - 1 / 2| ≤ t then (1 : ℝ) else 0) - 2 * t
  have hmemA : ∀ u : ℝ, |u - 1 / 2| ≤ t ↔ u ∈ A := fun u => by
    dsimp only [A]; rw [abs_sub_le_iff, Set.mem_Icc]
    exact ⟨fun h => ⟨sub_le_comm.mp h.2, sub_le_iff_le_add'.mp h.1⟩,
      fun h => ⟨sub_le_iff_le_add'.mpr h.2, sub_le_comm.mpr h.1⟩⟩
  have hz_meas : Measurable z :=
    (Measurable.ite (measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const)
      measurable_const measurable_const).sub measurable_const
  have h2t_le1 : 2 * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left ht1 zero_le_two
    rwa [mul_one_div_cancel two_ne_zero] at h
  have hz_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |z u| ≤ 1 := fun u _ => by
    dsimp only [z]; split_ifs
    · rw [abs_of_nonneg (sub_nonneg.mpr h2t_le1)]; exact sub_le_self 1 (by positivity)
    · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]; exact h2t_le1
  have hz_ind : ∀ u : ℝ, (if |u - 1 / 2| ≤ t then (1 : ℝ) else 0) = A.indicator (fun _ => (1 : ℝ)) u := fun u => by
    by_cases h : |u - 1 / 2| ≤ t
    · simp only [Set.indicator, h, (hmemA u).mp h, ↓reduceIte]
    · simp only [Set.indicator, h, mt (hmemA u).mpr h, ↓reduceIte]
  have hA_sub : A ⊆ Set.Icc (0 : ℝ) 1 := fun u hu => by
    have hlo : (0 : ℝ) ≤ 1 / 2 - t := sub_nonneg.mpr ht1
    have hhi : 1 / 2 + t ≤ 1 := (add_le_add le_rfl ht1).trans_eq (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    exact ⟨hlo.trans hu.1, hu.2.trans hhi⟩
  have hz_mean : ∫ u in Set.Icc (0 : ℝ) 1, z u = 0 := by
    dsimp only [z]
    have hint_ind : IntegrableOn (fun u : ℝ => if |u - 1 / 2| ≤ t then (1 : ℝ) else 0) (Set.Icc (0 : ℝ) 1) volume := by
      simp_rw [hz_ind]; exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).indicator measurableSet_Icc
    rw [integral_sub hint_ind (integrableOn_Icc_const 0 1 _)]
    simp_rw [hz_ind]
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hA_sub,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
      show (1 / 2 + t) - (1 / 2 - t) = 2 * t by rw [sub_sub_eq_add_sub, add_sub_right_comm, add_sub_cancel_left, two_mul],
      ENNReal.toReal_ofReal (by positivity), setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul, sub_self]
  have hz_sq_le : ∫ u in Set.Icc (0 : ℝ) 1, (z u) ^ 2 ≤ 1 := by
    have hi_sq : IntegrableOn (fun u : ℝ => (z u) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
      (integrableOn_Icc_const 0 1 (1 : ℝ)).mono' (hz_meas.pow_const 2).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hz_bd u hu) 2).trans_eq (one_pow 2))
    refine (setIntegral_mono_on hi_sq (integrableOn_Icc_const 0 1 1) measurableSet_Icc fun u hu => ?_).trans_eq
      (by simp [Measure.real, Real.volume_Icc])
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hz_bd u hu) 2).trans_eq (one_pow 2)
  have hcdf_eq : ∀ x : Fin k → ℝ, empCDF k t x - 2 * t = (k : ℝ)⁻¹ * ∑ i : Fin k, z (x i) := fun x => by
    unfold empCDF; dsimp only [z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
  have hvar : ∫ x in Cube k, (empCDF k t x - 2 * t) ^ 2 ≤ 1 / (k : ℝ) := by
    simp_rw [hcdf_eq, mul_pow]
    rw [integral_const_mul, integral_cube_sum_sq_eq k hz_meas hz_bd hz_mean]
    calc ((k : ℝ)⁻¹) ^ 2 * ((k : ℝ) * ∫ u in Set.Icc (0 : ℝ) 1, (z u) ^ 2)
        ≤ ((k : ℝ)⁻¹) ^ 2 * ((k : ℝ) * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_sq_le hk_pos.le) (sq_nonneg _)
      _ = 1 / (k : ℝ) := by rw [mul_one, sq, mul_assoc, inv_mul_cancel₀ hk_pos.ne', mul_one, one_div]
  have hcdf_meas : Measurable (fun x : Fin k → ℝ => empCDF k t x - 2 * t) := by
    rw [show (fun x : Fin k → ℝ => empCDF k t x - 2 * t) = fun x => (k : ℝ)⁻¹ * ∑ i : Fin k, z (x i) from funext hcdf_eq]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => hz_meas.comp (continuous_apply i).measurable)
  have hf_int : IntegrableOn (fun x : Fin k → ℝ => (empCDF k t x - 2 * t) ^ 2) (Cube k) volume :=
    (integrableOn_const (C := (1 : ℝ)) (by rw [volume_cube]; exact ENNReal.one_ne_top)).mono'
      (hcdf_meas.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_cube k) fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, hcdf_eq x, abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
        have hsum_le : |∑ i : Fin k, z (x i)| ≤ (k : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hz_bd _ (Set.mem_univ_pi.mp hx i)).trans_eq (by simp))
        exact (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hk_pos).le).trans_eq (inv_mul_cancel₀ hk_pos.ne')) 2).trans_eq (one_pow 2))
  refine (measure_mono (s := {x ∈ Cube k | ε < |empCDF k t x - 2 * t|})
    (t := {x ∈ Cube k | ε ≤ |empCDF k t x - 2 * t|}) fun x hx => ⟨hx.1, hx.2.le⟩).trans ((cube_markov_sq hcdf_meas hf_int hε hvar).trans_eq ?_)
  rw [div_div]

private lemma volume_cube_sdiff_goodEmpSet_le {k : ℕ} (hk : 0 < k) :
    volume (Cube k \ goodEmpSet k) ≤ ENNReal.ofReal (empDelta k) := by
  let m : ℕ := empGrid k
  let ε : ℝ := empEps k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hε_pos : 0 < ε := by dsimp only [ε]; unfold empEps; norm_num
  have hm_pos : 0 < m := by dsimp only [m]; unfold empGrid; decide
  have hinv_m : (1 : ℝ) / (m : ℝ) ≤ ε / 2 := by dsimp only [m, ε]; unfold empGrid empEps; norm_num
  let badGrid : Finset ℕ := Finset.Ioo 0 m
  let E_j : ℕ → Set (Fin k → ℝ) := fun j =>
    {x ∈ Cube k | ε / 2 < |empCDF k ((j : ℝ) / (2 * (m : ℝ))) x - 2 * ((j : ℝ) / (2 * (m : ℝ)))|}
  let E_half : Set (Fin k → ℝ) := ⋃ i : Fin k, {x : Fin k → ℝ | x i = 1 / 2}
  have hvol_half : volume E_half = 0 := by
    refine measure_iUnion_null fun i => ?_
    have hrew : {x : Fin k → ℝ | x i = 1 / 2} = Set.univ.pi (Function.update (fun _ : Fin k => Set.univ) i {1 / 2}) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h j; by_cases hj : j = i
        · subst hj; simp [h]
        · simp [Function.update_of_ne hj]
      · intro h; simpa using h i
    rw [hrew, MeasureTheory.volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hsub : Cube k \ goodEmpSet k ⊆ E_half ∪ (⋃ j ∈ badGrid, E_j j) := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨hnhalf, hngrid⟩ := hnot
    apply hx.2
    refine ⟨hx.1, fun t ht => ?_⟩
    have hmono_cdf : ∀ a b : ℝ, a ≤ b → empCDF k a x ≤ empCDF k b x := fun a b hab => by
      unfold empCDF
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (le_trans h1 hab) h2
      · exact zero_le_one
      · exact le_rfl
    have hgrid_ok : ∀ j : ℕ, j ≤ m →
        |empCDF k ((j : ℝ) / (2 * (m : ℝ))) x - 2 * ((j : ℝ) / (2 * (m : ℝ)))| ≤ ε / 2 := fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have h0 : empCDF k 0 x = 0 := by
          unfold empCDF
          have hsum0 : ∑ i : Fin k, (if |x i - 1 / 2| ≤ (0 : ℝ) then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : x i ≠ 1 / 2 := fun heq => hnhalf (Set.mem_iUnion.mpr ⟨i, heq⟩)
            rw [ite_eq_right_iff]
            exact fun hle => absurd hle (not_le.mpr (abs_pos.mpr (sub_ne_zero.mpr hne)))
          rw [hsum0, mul_zero]
        have hzero : ((0 : ℕ) : ℝ) / (2 * (m : ℝ)) = 0 := by simp
        rw [hzero, h0, mul_zero, sub_zero, abs_zero]; positivity
      · rcases hj.eq_or_lt with rfl | hj_lt
        · have h1 : (m : ℝ) / (2 * (m : ℝ)) = 1 / 2 := by
            have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
            rw [mul_comm 2, div_mul_eq_div_div, div_self hm_ne]
          rw [h1]
          have hcdf1 : empCDF k (1 / 2) x = 1 := by
            unfold empCDF
            have hsum1 : ∑ i : Fin k, (if |x i - 1 / 2| ≤ (1 / 2 : ℝ) then (1 : ℝ) else 0) = (k : ℝ) := by
              have hall : ∀ i : Fin k, |x i - 1 / 2| ≤ (1 / 2 : ℝ) := fun i => by
                have hxi := Set.mem_univ_pi.mp hx.1 i
                exact abs_le.mpr ⟨le_sub_iff_add_le.mpr (by rw [neg_add_cancel]; exact hxi.1),
                  sub_le_iff_le_add.mpr (hxi.2.trans_eq (by norm_num))⟩
              simp only [hall, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            rw [hsum1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hk))]
          rw [hcdf1]; norm_num; positivity
        · have hj_mem : j ∈ badGrid := Finset.mem_Ioo.mpr ⟨hj_pos, hj_lt⟩
          have hne := hngrid j hj_mem
          simp only [E_j, Set.mem_ofPred_eq, not_and, not_lt] at hne
          exact hne hx.1
    rcases ht.2.eq_or_lt with rfl | ht_lt
    · have h1 := hgrid_ok m le_rfl
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
      rw [show (m : ℝ) / (2 * (m : ℝ)) = 1 / 2 by rw [mul_comm 2, div_mul_eq_div_div, div_self hm_ne]] at h1
      exact le_trans h1 (half_le_self hε_pos.le)
    · let j : ℕ := ⌊2 * (m : ℝ) * t⌋₊
      have hj_le : (j : ℝ) ≤ 2 * (m : ℝ) * t := Nat.floor_le (by positivity [ht.1])
      have hj_lt_succ : 2 * (m : ℝ) * t < ((j + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one (2 * (m : ℝ) * t)
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hj_lt_m : j < m := by
        have hlt2 : 2 * (m : ℝ) * t < (m : ℝ) :=
          (mul_lt_mul_of_pos_left ht_lt (mul_pos zero_lt_two hm_r)).trans_eq
            (by rw [mul_comm 2, mul_assoc, mul_one_div_cancel two_ne_zero, mul_one])
        exact Nat.cast_lt.mp (lt_of_le_of_lt hj_le hlt2)
      let tj : ℝ := (j : ℝ) / (2 * (m : ℝ))
      let tj1 : ℝ := ((j + 1 : ℕ) : ℝ) / (2 * (m : ℝ))
      have htj_le : tj ≤ t := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mpr (by rw [mul_comm]; exact hj_le)
      have ht_le_tj1 : t ≤ tj1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mpr (le_of_lt (by rw [mul_comm]; exact hj_lt_succ))
      have hgap : 2 * (tj1 - tj) = 1 / (m : ℝ) := by
        dsimp only [tj, tj1]; push_cast
        rw [← sub_div, add_sub_cancel_left, mul_one_div, div_mul_eq_div_div, div_self two_ne_zero]
      have hok1 := abs_le.mp (hgrid_ok j (le_of_lt hj_lt_m))
      have hok2 := abs_le.mp (hgrid_ok (j + 1) hj_lt_m)
      have hc1 := hmono_cdf tj t htj_le
      have hc2 := hmono_cdf t tj1 ht_le_tj1
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hdt : 2 * (t - tj) ≤ ε / 2 :=
          le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht_le_tj1 tj) zero_le_two) (hgap ▸ hinv_m)
        calc -ε = -(ε / 2) - ε / 2 := by rw [sub_eq_add_neg, ← neg_add, add_halves]
          _ ≤ (empCDF k tj x - 2 * tj) - 2 * (t - tj) := sub_le_sub hok1.1 hdt
          _ = empCDF k tj x - 2 * t := by rw [mul_sub, sub_sub_sub_cancel_right]
          _ ≤ empCDF k t x - 2 * t := sub_le_sub_right hc1 _
      · have hdt : 2 * (tj1 - t) ≤ ε / 2 :=
          le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left htj_le tj1) zero_le_two) (hgap ▸ hinv_m)
        calc empCDF k t x - 2 * t ≤ empCDF k tj1 x - 2 * t := sub_le_sub_right hc2 _
          _ = (empCDF k tj1 x - 2 * tj1) + 2 * (tj1 - t) := by rw [mul_sub, sub_add_sub_cancel]
          _ ≤ ε / 2 + ε / 2 := add_le_add hok2.2 hdt
          _ = ε := add_halves ε
  calc volume (Cube k \ goodEmpSet k)
      ≤ volume (E_half ∪ (⋃ j ∈ badGrid, E_j j)) := measure_mono hsub
    _ ≤ volume E_half + volume (⋃ j ∈ badGrid, E_j j) := measure_union_le _ _
    _ = volume (⋃ j ∈ badGrid, E_j j) := by rw [hvol_half, zero_add]
    _ ≤ ∑ j ∈ badGrid, volume (E_j j) := measure_biUnion_finset_le badGrid E_j
    _ ≤ ∑ _j ∈ badGrid, ENNReal.ofReal (1 / ((k : ℝ) * (ε / 2) ^ 2)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_lt : j < m := (Finset.mem_Ioo.mp hj).2
        have ht0 : 0 ≤ (j : ℝ) / (2 * (m : ℝ)) := by positivity
        have ht1 : (j : ℝ) / (2 * (m : ℝ)) ≤ 1 / 2 := by
          have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ)) (by positivity), one_mul, mul_comm 2]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_lt.le) zero_le_two
        exact cube_chebyshev_two_sided hk ht0 ht1 (half_pos hε_pos)
    _ = (badGrid.card : ℝ≥0∞) * ENNReal.ofReal (1 / ((k : ℝ) * (ε / 2) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ≥0∞) * ENNReal.ofReal (1 / ((k : ℝ) * (ε / 2) ^ 2)) := by
        have hcard : badGrid.card ≤ m := by dsimp only [badGrid]; rw [Nat.card_Ioo]; exact Nat.sub_le _ _
        have hcard' : (badGrid.card : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcard' zero_le
    _ = ENNReal.ofReal (empDelta k) := by
        unfold empDelta
        rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        congr 1; dsimp only [m, ε]; unfold empGrid empEps
        rw [mul_one_div, div_mul_eq_div_div, div_div, mul_comm (k : ℝ), ← div_div]; congr 1; norm_num

private lemma emp_ibp_identity {k : ℕ} (hk : 0 < k) {g g' : ℝ → ℝ} (hg' : Continuous g')
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t)
    {x : Fin k → ℝ} (hx : x ∈ Cube k) :
    (k : ℝ)⁻¹ * ∑ i : Fin k, g |x i - 1 / 2| - 2 * ∫ w in Set.Icc (0 : ℝ) (1 / 2), g w =
      ∫ t in Set.Icc (0 : ℝ) (1 / 2), g' t * (2 * t - empCDF k t x) := by
  have hw_mem : ∀ i : Fin k, |x i - 1 / 2| ∈ Set.Icc (0 : ℝ) (1 / 2) := fun i => by
    have hxi := Set.mem_univ_pi.mp hx i
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by have := hxi.1; (refine le_add_of_nonneg_left ?_; positivity),
      sub_le_iff_le_add.mpr (hxi.2.trans_eq (by norm_num))⟩⟩
  have hftc_w : ∀ w ∈ Set.Icc (0 : ℝ) (1 / 2),
      g w - g 0 = ∫ t in Set.Icc (0 : ℝ) (1 / 2), (Set.Iic w).indicator g' t := fun w hw => by
    rw [setIntegral_indicator measurableSet_Iic]
    have hinter : Set.Icc (0 : ℝ) (1 / 2) ∩ Set.Iic w = Set.Icc 0 w := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_trans h.2 hw.2⟩, h.2⟩⟩
    rw [hinter, setIntegral_Icc_eq_interval hw.1]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd t ⟨(Set.uIcc_of_le hw.1 ▸ ht).1, le_trans (Set.uIcc_of_le hw.1 ▸ ht).2 hw.2⟩)
      (hg'.intervalIntegrable 0 w)).symm
  have havg_g : 2 * (∫ w in Set.Icc (0 : ℝ) (1 / 2), g w) - g 0 =
      ∫ t in Set.Icc (0 : ℝ) (1 / 2), g' t * (1 - 2 * t) := by
    have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) := fun w hw => (hd w hw).continuousAt.continuousWithinAt
    have hsub0 : 2 * (∫ w in Set.Icc (0 : ℝ) (1 / 2), (g w - g 0)) =
        2 * (∫ w in Set.Icc (0 : ℝ) (1 / 2), g w) - g 0 := by
      rw [integral_sub (hg_cont.integrableOn_compact isCompact_Icc) (integrableOn_Icc_const 0 (1 / 2) _)]
      have hc : ∫ _w in Set.Icc (0 : ℝ) (1 / 2), g 0 = (1 / 2 : ℝ) * g 0 := by
        simp [Measure.real, Real.volume_Icc]
      rw [hc, mul_sub, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    rw [← hsub0, setIntegral_congr_fun measurableSet_Icc hftc_w]
    let Tset : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
    have hfub : Integrable (Function.uncurry fun w t : ℝ => Tset.indicator (fun p => g' p.2) (w, t))
        ((volume.restrict (Set.Icc (0 : ℝ) (1 / 2))).prod (volume.restrict (Set.Icc (0 : ℝ) (1 / 2)))) := by
      have hi : IntegrableOn (fun p : ℝ × ℝ => g' p.2) (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)) volume :=
        (hg'.comp continuous_snd).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [IntegrableOn, Measure.volume_eq_prod,
        prod_restrict_eq volume volume measurableSet_Icc measurableSet_Icc] at hi
      exact hi.indicator (measurableSet_le measurable_snd measurable_fst)
    have hrew1 : ∀ w ∈ Set.Icc (0 : ℝ) (1 / 2),
        ∫ t in Set.Icc (0 : ℝ) (1 / 2), (Set.Iic w).indicator g' t =
        ∫ t in Set.Icc (0 : ℝ) (1 / 2), Tset.indicator (fun p => g' p.2) (w, t) := fun w _ =>
      setIntegral_congr_fun measurableSet_Icc fun t _ => by by_cases h : t ≤ w <;> simp [Tset, Set.indicator, h]
    rw [setIntegral_congr_fun measurableSet_Icc hrew1, integral_integral_swap hfub, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hrew2 : ∀ w ∈ Set.Icc (0 : ℝ) (1 / 2),
        Tset.indicator (fun p => g' p.2) (w, t) = (Set.Ici t).indicator (fun _ => g' t) w := fun w _ => by
      by_cases h : t ≤ w <;> simp [Tset, Set.indicator, h]
    rw [setIntegral_congr_fun measurableSet_Icc hrew2, setIntegral_indicator measurableSet_Ici]
    have hinter : Set.Icc (0 : ℝ) (1 / 2) ∩ Set.Ici t = Set.Icc t (1 / 2) := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨le_trans ht.1 h.1, h.2⟩, h.1⟩⟩
    rw [hinter, setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),
      smul_eq_mul, mul_comm _ (g' t), mul_left_comm 2, mul_sub, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  have hemp_sum : (k : ℝ)⁻¹ * ∑ i : Fin k, (g |x i - 1 / 2| - g 0) =
      ∫ t in Set.Icc (0 : ℝ) (1 / 2), (k : ℝ)⁻¹ * ∑ i : Fin k, (Set.Iic |x i - 1 / 2|).indicator g' t := by
    have h1 : ∑ i : Fin k, (g |x i - 1 / 2| - g 0) =
        ∑ i : Fin k, ∫ t in Set.Icc (0 : ℝ) (1 / 2), (Set.Iic |x i - 1 / 2|).indicator g' t :=
      Finset.sum_congr rfl fun i _ => hftc_w _ (hw_mem i)
    rw [h1, ← integral_finset_sum' _ fun i _ => (integrableOn_Icc_cont hg').indicator measurableSet_Iic,
      ← integral_const_mul]
  have hlhs_rew : (k : ℝ)⁻¹ * ∑ i : Fin k, g |x i - 1 / 2| - 2 * ∫ w in Set.Icc (0 : ℝ) (1 / 2), g w =
      ((k : ℝ)⁻¹ * ∑ i : Fin k, (g |x i - 1 / 2| - g 0)) - (2 * (∫ w in Set.Icc (0 : ℝ) (1 / 2), g w) - g 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    have hkk : (k : ℝ)⁻¹ * ((k : ℝ) * g 0) = g 0 := by
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hk)), one_mul]
    rw [hkk, sub_sub_sub_cancel_right]
  rw [hlhs_rew, hemp_sum, havg_g]
  have hi_emp : IntegrableOn (fun t : ℝ => (k : ℝ)⁻¹ * ∑ i : Fin k, (Set.Iic |x i - 1 / 2|).indicator g' t)
      (Set.Icc 0 (1 / 2)) volume :=
    (integrable_finset_sum' _ fun i _ => (integrableOn_Icc_cont hg').indicator measurableSet_Iic).const_mul _
  have hi_pop : IntegrableOn (fun t : ℝ => g' t * (1 - 2 * t)) (Set.Icc 0 (1 / 2)) volume :=
    integrableOn_Icc_cont (hg'.mul (by fun_prop))
  rw [← integral_sub hi_emp hi_pop]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  have hfin_zero : volume (⋃ i : Fin k, ({|x i - 1 / 2|} : Set ℝ)) = 0 :=
    measure_iUnion_null fun _ => Real.volume_singleton
  have hae : ∀ᵐ t ∂volume, t ∉ ⋃ i : Fin k, ({|x i - 1 / 2|} : Set ℝ) := by
    have hset : {t : ℝ | ¬ t ∉ ⋃ i : Fin k, ({|x i - 1 / 2|} : Set ℝ)} = ⋃ i : Fin k, ({|x i - 1 / 2|} : Set ℝ) := by
      ext t; simp
    rw [ae_iff, hset]; exact hfin_zero
  refine hae.mono fun t ht _ => ?_
  have hne : ∀ i : Fin k, t ≠ |x i - 1 / 2| := fun i heq => ht (Set.mem_iUnion.mpr ⟨i, heq⟩)
  have hsum_eq : ∑ i : Fin k, (Set.Iic |x i - 1 / 2|).indicator g' t =
      g' t * ((k : ℝ) - ∑ i : Fin k, if |x i - 1 / 2| ≤ t then (1 : ℝ) else 0) := by
    have hterm : ∀ i : Fin k, (Set.Iic |x i - 1 / 2|).indicator g' t =
        g' t * (1 - if |x i - 1 / 2| ≤ t then (1 : ℝ) else 0) := fun i => by
      by_cases hlt : t ≤ |x i - 1 / 2|
      · have hnot : ¬ |x i - 1 / 2| ≤ t := fun hle => hne i (le_antisymm hlt hle)
        rw [Set.indicator_of_mem hlt]; simp only [hnot, ↓reduceIte]; norm_num
      · have hle : |x i - 1 / 2| ≤ t := le_of_not_ge hlt
        rw [Set.indicator_of_notMem hlt]; simp only [hle, ↓reduceIte]; norm_num
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum_eq]; unfold empCDF
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  rw [mul_left_comm (k : ℝ)⁻¹, mul_sub (k : ℝ)⁻¹, inv_mul_cancel₀ hk_ne, ← mul_sub (g' t)]
  congr 1; rw [sub_sub_sub_cancel_left]

private lemma continuous_dphi (s : ℝ) (hs : 0 < s) :
    Continuous (fun w : ℝ => 4 * s * ∫ t in Set.Icc (0 : ℝ) (1 / 2), t * Real.exp (-s * t ^ 2) * Real.sinh (2 * s * w * t)) := by
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun w₀ => ?_)
  let B : ℝ := (1 / 2 : ℝ) * Real.exp (2 * s * (|w₀| + 1))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrableOn_Icc_const 0 (1 / 2) B) ?_
  · exact Eventually.of_forall fun w => (by fun_prop : Continuous fun t : ℝ => t * Real.exp (-s * t ^ 2) * Real.sinh (2 * s * w * t)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds w₀ zero_lt_one] with w hw
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    have hw1 : |w| ≤ |w₀| + 1 := by
      have hd : |w - w₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hw
      exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub w w₀).trans hd.le)
    have hsh : |Real.sinh (2 * s * w * t)| ≤ Real.exp (2 * s * (|w₀| + 1)) := by
      rw [Real.sinh_eq]
      have ha : |2 * s * w * t| ≤ 2 * s * (|w₀| + 1) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hs, abs_of_nonneg ht.1]
        have h1 : |w| * t ≤ (|w₀| + 1) * 1 := mul_le_mul hw1 (ht.2.trans (by norm_num)) ht.1 (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * s)
        rwa [mul_one, ← mul_assoc (2 * s)] at h2
      have h1 : Real.exp (2 * s * w * t) ≤ Real.exp (2 * s * (|w₀| + 1)) := Real.exp_le_exp.mpr (le_trans (le_abs_self _) ha)
      have h2 : Real.exp (-(2 * s * w * t)) ≤ Real.exp (2 * s * (|w₀| + 1)) := Real.exp_le_exp.mpr (le_trans (neg_le_abs _) ha)
      have hE : 0 ≤ Real.exp (2 * s * (|w₀| + 1)) := (Real.exp_pos _).le
      rw [abs_le]
      refine ⟨(le_div_iff₀ zero_lt_two).mpr ?_,
        (div_le_iff₀ zero_lt_two).mpr (le_trans (sub_le_self _ (Real.exp_pos _).le)
          (le_trans h1 (le_mul_of_one_le_right hE one_le_two)))⟩
      rw [neg_mul, sub_eq_add_neg]
      exact (neg_le_neg (le_trans h2 (le_mul_of_one_le_right hE one_le_two))).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
    have he1 : Real.exp (-s * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (sq_nonneg t))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos (Real.exp_pos _)]
    have h12 : t * Real.exp (-s * t ^ 2) ≤ 1 / 2 := le_trans (mul_le_of_le_one_right ht.1 he1) ht.2
    exact mul_le_mul h12 hsh (abs_nonneg _) (by positivity)
  · filter_upwards with t
    exact (by fun_prop : Continuous fun w : ℝ => t * Real.exp (-s * t ^ 2) * Real.sinh (2 * s * w * t)).continuousAt

private lemma continuous_logPhi : Continuous logPhi := by
  unfold logPhi
  refine (continuous_id.div_const 12).add (continuous_iff_continuousAt.mpr fun s₀ => ?_)
  let B : ℝ := |s₀| + 1
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrableOn_Icc_const 0 1 B) ?_
  · exact Eventually.of_forall fun s => ((continuous_psi s).log fun u => (psi_pos s u).ne').aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds s₀ zero_lt_one] with s hs
    refine (ae_restrict_mem measurableSet_Icc).mono fun u hu => ?_
    have hs1 : |s| ≤ |s₀| + 1 := by
      have hd : |s - s₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
      exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub s s₀).trans hd.le)
    have hsq1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, (u - y) ^ 2 ≤ 1 := fun y hy => by
      have hab : |u - y| ≤ 1 := abs_le.mpr
        ⟨(zero_sub (1 : ℝ)).symm ▸ sub_le_sub hu.1 hy.2, (sub_zero (1 : ℝ)) ▸ sub_le_sub hu.2 hy.1⟩
      simpa [sq_abs, sq] using mul_le_mul hab hab (abs_nonneg _) zero_le_one
    have hlo : Real.exp (-|s|) ≤ psi s u := by
      unfold psi
      have hm : ∫ _y in Set.Icc (0 : ℝ) 1, Real.exp (-|s|) ≤ ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (-s * (u - y) ^ 2) :=
        setIntegral_mono_on (integrableOn_Icc_const 0 1 _) (integrableOn_Icc_cont (by fun_prop))
          measurableSet_Icc fun y hy => Real.exp_le_exp.mpr (by
            have h1 := neg_le_neg (mul_le_of_le_one_right (abs_nonneg s) (hsq1 y hy))
            have h2 := mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self s)) (sq_nonneg (u - y))
            rw [← neg_mul] at h1; exact le_trans h1 h2)
      simpa [Measure.real, Real.volume_Icc] using hm
    have hhi : psi s u ≤ Real.exp |s| := by
      unfold psi
      have hm : ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (-s * (u - y) ^ 2) ≤ ∫ _y in Set.Icc (0 : ℝ) 1, Real.exp |s| :=
        setIntegral_mono_on (integrableOn_Icc_cont (by fun_prop)) (integrableOn_Icc_const 0 1 _)
          measurableSet_Icc fun y hy => Real.exp_le_exp.mpr (by
            have h1 := mul_le_mul_of_nonneg_right (neg_le_abs s) (sq_nonneg (u - y))
            exact le_trans h1 (mul_le_of_le_one_right (abs_nonneg s) (hsq1 y hy)))
      simpa [Measure.real, Real.volume_Icc] using hm
    have h1 := Real.log_le_log (Real.exp_pos _) hlo
    have h2 := Real.log_le_log (psi_pos s u) hhi
    rw [Real.log_exp] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (neg_le_neg hs1) h1, le_trans h2 hs1⟩
  · filter_upwards with u
    exact ((continuous_psi_left u).log fun s => (psi_pos s u).ne').continuousAt

private lemma Fk_le_prod_psi {k : ℕ} (hk : 0 < k) {rTilde : ℝ} {x : Fin k → ℝ}
    (hxC : x ∈ Cube k) (hxR : euclidDist x (cubeCenter k) ≤ rTilde) (hxB : x ∈ goodEmpSet k)
    {s : ℝ} (hs : 0 < s) : Fk k rTilde s ≤ ∏ i : Fin k, psi s (x i) := by
  have hfact : ∏ i : Fin k, psi s (x i) =
      Real.exp (-s * euclidNormSq (x - cubeCenter k)) * ∏ i : Fin k, phi s |x i - 1 / 2| := by
    unfold euclidNormSq
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold phi cubeCenter; simp only [Pi.sub_apply]
    rw [← mul_assoc, ← Real.exp_add, show -s * (x i - 1 / 2) ^ 2 + s * |x i - 1 / 2| ^ 2 = 0 by rw [sq_abs]; norm_num,
      Real.exp_zero, one_mul]
    rcases le_total (1 / 2 : ℝ) (x i) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), add_sub_cancel]
    · rw [abs_of_nonpos (sub_nonpos.mpr h),
        show (1 / 2 : ℝ) + -(x i - 1 / 2) = 1 - x i by rw [neg_sub, ← add_sub_assoc, add_halves], psi_symm]
  rw [hfact]
  have hdist : Real.exp (-s * rTilde ^ 2) ≤ Real.exp (-s * euclidNormSq (x - cubeCenter k)) := by
    apply Real.exp_le_exp.mpr
    have hle : euclidNormSq (x - cubeCenter k) ≤ rTilde ^ 2 := by
      rw [← euclidDist_sq]; exact pow_le_pow_left₀ (euclidDist_nonneg _ _) hxR 2
    simpa [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hle hs.le)
  have hlog_ge : (k : ℝ) * logPhiEps k s ≤ ∑ i : Fin k, Real.log (phi s |x i - 1 / 2|) := by
    let dphi : ℝ → ℝ := fun w => 4 * s * ∫ t in Set.Icc (0 : ℝ) (1 / 2), t * Real.exp (-s * t ^ 2) * Real.sinh (2 * s * w * t)
    have hdphi_cont : Continuous dphi := continuous_dphi s hs
    have hdlog : ∀ w ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt (fun u => Real.log (phi s u)) (dphi w / phi s w) w :=
      fun w _ => (phi_hasDerivAt s w).log (phi_pos s w).ne'
    have hcont_dl : Continuous (fun w => dphi w / phi s w) :=
      hdphi_cont.div (continuous_iff_continuousAt.mpr fun w => (phi_hasDerivAt s w).continuousAt) fun w => (phi_pos s w).ne'
    have hibp := emp_ibp_identity hk hcont_dl hdlog hxC
    rw [← logPhi_eq_two_integral_phi s] at hibp
    have hlb : ∫ t in Set.Icc (0 : ℝ) (1 / 2), (-empEps k) * (dphi t / phi s t) ≤
        ∫ t in Set.Icc (0 : ℝ) (1 / 2), (dphi t / phi s t) * (2 * t - empCDF k t x) := by
      refine setIntegral_mono_on (integrableOn_Icc_cont (continuous_const.mul hcont_dl)) ?_ measurableSet_Icc fun t ht => ?_
      · have hms : Measurable (fun t : ℝ => empCDF k t x) := by
          unfold empCDF
          refine measurable_const.mul (Finset.measurable_sum (f := fun (i : Fin k) (t : ℝ) =>
            if |x i - 1 / 2| ≤ t then (1 : ℝ) else 0) Finset.univ fun i _ => ?_)
          exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
        refine (integrableOn_Icc_cont (hcont_dl.abs.mul (continuous_const : Continuous fun _ : ℝ => (2 : ℝ)))).mono'
          (hcont_dl.measurable.mul ((measurable_const.mul measurable_id).sub hms)).aestronglyMeasurable ?_
        refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : 0 ≤ empCDF k t x := by
          unfold empCDF; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        have h2 : empCDF k t x ≤ 1 := by
          unfold empCDF
          have hle : ∑ i : Fin k, (if |x i - 1 / 2| ≤ t then (1 : ℝ) else 0) ≤ (k : ℝ) := by
            calc ∑ i : Fin k, (if |x i - 1 / 2| ≤ t then (1 : ℝ) else 0)
                ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact zero_le_one]
              _ = (k : ℝ) := by simp
          have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
          rwa [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hk))] at hmul
        have h2t1 : 2 * t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 zero_le_two).trans_eq (by norm_num)
        have hcdf_bd : |2 * t - empCDF k t x| ≤ 2 := by
          rw [abs_le]
          exact ⟨le_trans (by norm_num : (-2 : ℝ) ≤ -1)
              ((zero_sub (1 : ℝ)).symm ▸ sub_le_sub (mul_nonneg zero_le_two ht.1) h2),
            le_trans ((sub_zero (1 : ℝ)) ▸ sub_le_sub h2t1 h1) one_le_two⟩
        exact mul_le_mul_of_nonneg_left hcdf_bd (abs_nonneg _)
      · have hdp_nn : 0 ≤ dphi t / phi s t := div_nonneg (phi_deriv_nonneg hs.le ht.1) (phi_pos s t).le
        have hgap : -empEps k ≤ 2 * t - empCDF k t x := by
          rw [← neg_sub]; exact neg_le_neg (abs_le.mp (hxB.2 t ht)).2
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hgap hdp_nn
    have heval : ∫ t in Set.Icc (0 : ℝ) (1 / 2), (-empEps k) * (dphi t / phi s t) =
        -empEps k * (Real.log (phi s (1 / 2)) - Real.log (phi s 0)) := by
      rw [integral_const_mul, setIntegral_Icc_eq_interval (by positivity : (0 : ℝ) ≤ 1 / 2)]
      exact congrArg (-empEps k * ·) (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun w hw => hdlog w (by rwa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 1 / 2)] at hw))
        (hcont_dl.intervalIntegrable 0 (1 / 2)))
    have hge1 : logPhiEps k s ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, Real.log (phi s |x i - 1 / 2|) := by
      unfold logPhiEps
      rw [heval, ← hibp, neg_mul] at hlb
      rw [sub_eq_add_neg, add_comm]
      exact le_sub_iff_add_le.mp hlb
    have hmul := mul_le_mul_of_nonneg_left hge1 (Nat.cast_nonneg k)
    rwa [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hk)), one_mul] at hmul
  have hexp_ge : Real.exp ((k : ℝ) * logPhiEps k s) ≤ ∏ i : Fin k, phi s |x i - 1 / 2| := by
    have hprod_eq : ∏ i : Fin k, phi s |x i - 1 / 2| = Real.exp (∑ i : Fin k, Real.log (phi s |x i - 1 / 2|)) := by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ => (Real.exp_log (phi_pos _ _)).symm
    rw [hprod_eq]; exact Real.exp_le_exp.mpr hlog_ge
  exact mul_le_mul hdist hexp_ge (Real.exp_pos _).le (Real.exp_pos _).le

private lemma statQuantile_ge_integral_Fk {μ v₀ q : ℝ} {τ : ℝ → ℝ}
    (hτ : AdmissiblePrimitives μ v₀ τ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hrep : ∀ d : ℝ, 0 ≤ d → τ d = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * d ^ 2) ∂ν)
    {k : ℕ} (hk : 0 < k) (hq0 : 0 < q) (hqδ : q + empDelta k < 1) :
    let rTilde := anecRadius k (cubeCenter k) (q + empDelta k)
    IntegrableOn (Fk k rTilde) (Set.Ioi 0) ν ∧
    ∫ s in Set.Ioi (0 : ℝ), Fk k rTilde s ∂ν ≤ statQuantile k τ q := by
  intro rTilde
  have hδ_pos : 0 < empDelta k := by
    unfold empDelta
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity
  have hspec_r := anecRadius_spec hk (cubeCenter_mem k) (add_pos hq0 hδ_pos) hqδ.le
  let A : Set (Fin k → ℝ) := {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ rTilde}
  have hvol_AB : ENNReal.ofReal q ≤ volume (A ∩ goodEmpSet k) := by
    have h1 : A ⊆ (A ∩ goodEmpSet k) ∪ (Cube k \ goodEmpSet k) := fun x hx => by
      by_cases h : x ∈ goodEmpSet k
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx.1, h⟩
    have h3 : ENNReal.ofReal (q + empDelta k) ≤ volume (A ∩ goodEmpSet k) + ENNReal.ofReal (empDelta k) := by
      rw [← hspec_r.2.1]
      exact le_trans (le_trans (measure_mono h1) (measure_union_le _ _)) (add_le_add le_rfl (volume_cube_sdiff_goodEmpSet_le hk))
    rw [ENNReal.ofReal_add hq0.le hδ_pos.le] at h3
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h3
  have hFk_int : IntegrableOn (Fk k rTilde) (Set.Ioi 0) ν := by
    have hcont_Fk : Continuous (Fk k rTilde) := by
      unfold Fk logPhiEps phi
      have hc0 : Continuous (fun s : ℝ => Real.log (Real.exp (s * (0 : ℝ) ^ 2) * psi s (1 / 2 + 0))) :=
        ((by fun_prop : Continuous fun s : ℝ => Real.exp (s * (0 : ℝ) ^ 2)).mul (continuous_psi_left _)).log
          fun s => mul_pos (Real.exp_pos _) (psi_pos _ _) |>.ne'
      have hc1 : Continuous (fun s : ℝ => Real.log (Real.exp (s * (1 / 2 : ℝ) ^ 2) * psi s (1 / 2 + 1 / 2))) :=
        ((by fun_prop : Continuous fun s : ℝ => Real.exp (s * (1 / 2 : ℝ) ^ 2)).mul (continuous_psi_left _)).log
          fun s => mul_pos (Real.exp_pos _) (psi_pos _ _) |>.ne'
      exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * rTilde ^ 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_logPhi.sub (continuous_const.mul (hc1.sub hc0)))))
    have hne_AB : (A ∩ goodEmpSet k).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measure_empty, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hvol_AB
      exact not_le.mpr hq0 hvol_AB
    obtain ⟨x₀, hx₀⟩ := hne_AB
    refine (integrable_const (1 : ℝ)).mono' hcont_Fk.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    rw [Real.norm_eq_abs, abs_of_pos (by unfold Fk; positivity)]
    exact le_trans (Fk_le_prod_psi hk hx₀.1.1 hx₀.1.2 hx₀.2 hs)
      (finset_prod_le_one_nonneg Finset.univ (fun i _ => (psi_pos _ _).le) (fun i _ => psi_le_one (Set.mem_Ioi.mp hs).le _))
  refine ⟨hFk_int, ?_⟩
  rw [← (statQuantile_spec hτ k hq0 (le_trans (le_add_of_nonneg_right hδ_pos.le) hqδ.le)).2]
  refine le_trans hvol_AB (measure_mono fun x hx => ⟨hx.1.1, ?_⟩)
  rw [covStat_eq_spectral hrep x]
  have hint_prod : IntegrableOn (fun s : ℝ => ∏ i : Fin k, psi s (x i)) (Set.Ioi 0) ν := by
    have hcont : Continuous (fun s : ℝ => ∏ i : Fin k, psi s (x i)) :=
      continuous_finset_prod' Finset.univ (fun i s => psi s (x i)) fun i _ => continuous_psi_left (x i)
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (psi_pos _ _).le)]
      exact finset_prod_le_one_nonneg Finset.univ (fun i _ => (psi_pos _ _).le) (fun i _ => psi_le_one (Set.mem_Ioi.mp hs).le _)
  exact setIntegral_mono_on hFk_int hint_prod measurableSet_Ioi fun s hs => Fk_le_prod_psi hk hx.1.1 hx.1.2 hx.2 hs

/-! ### Step 2A: Chebyshev Bound on r_k^2 -/

private lemma integral_euclidNormSq_centered_var (k : ℕ) :
    ∫ x in Cube k, (euclidNormSq (x - cubeCenter k) - (k : ℝ) / 12) ^ 2 = (k : ℝ) / 180 := by
  let z : ℝ → ℝ := fun u => (u - 1 / 2) ^ 2 - 1 / 12
  have hz_mean : ∫ u in Set.Icc (0 : ℝ) 1, z u = 0 := by
    dsimp only [z]
    rw [integral_sub (integrableOn_Icc_cont (by fun_prop)) (integrableOn_Icc_const 0 1 _), integral_centered_sq]
    have hc : ∫ _u in Set.Icc (0 : ℝ) 1, (1 / 12 : ℝ) = 1 / 12 := by simp [Measure.real, Real.volume_Icc]
    norm_num
  have hsum : ∀ x : Fin k → ℝ, euclidNormSq (x - cubeCenter k) - (k : ℝ) / 12 = ∑ i : Fin k, z (x i) := fun x => by
    unfold euclidNormSq cubeCenter; dsimp only [z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Pi.sub_apply, mul_one_div]
  simp_rw [hsum]
  rw [integral_cube_sum_sq_eq k (by fun_prop) (B := 1) (fun u hu => by
      dsimp only [z]; rw [abs_le]
      have hu2 : (u - 1 / 2) ^ 2 ≤ 1 / 4 := by
        have habs : |u - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨le_sub_iff_add_le.mpr (by rw [neg_add_cancel]; exact hu.1),
          sub_le_iff_le_add.mpr (hu.2.trans_eq (by norm_num : (1 : ℝ) = 1 / 2 + 1 / 2))⟩
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rwa [sq_abs, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hsq
      constructor
      · exact (by norm_num : (-1 : ℝ) ≤ 0 - 1 / 12).trans (sub_le_sub_right (sq_nonneg _) _)
      · exact (sub_le_sub_right hu2 _).trans (by norm_num)) hz_mean]
  dsimp only [z]; rw [integral_centered_sq_var, mul_one_div]

private lemma anecRadius_sq_chebyshev {k : ℕ} (hk : 0 < k) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let Kq := max (Real.sqrt (1 / (90 * q))) (Real.sqrt (1 / (90 * (1 - q))))
    |(anecRadius k (cubeCenter k) q) ^ 2 - (k : ℝ) / 12| ≤ Kq * Real.sqrt k := by
  intro Kq
  have hKq_pos : 0 < Kq := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (le_max_left _ _)
  have hKq_bound : ∀ {a : ℝ}, 0 < a → Real.sqrt (1 / (90 * a)) ≤ Kq → 1 / (180 * Kq ^ 2) ≤ a / 2 := fun {a} ha h1 => by
    have h2 : 1 / (90 * a) ≤ Kq ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2; rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 90 * a)
    rw [mul_one_div_cancel (by positivity)] at hmul
    exact (mul_le_mul_of_nonneg_right hmul zero_le_two).trans_eq
      (by rw [show (90 : ℝ) * a * Kq ^ 2 * 2 = a * ((90 * 2) * Kq ^ 2) by ac_rfl]; norm_num)
  have hKq_ge1 : 1 / (180 * Kq ^ 2) ≤ q / 2 := hKq_bound hq0 (le_max_left _ _)
  have hKq_ge2 : 1 / (180 * Kq ^ 2) ≤ (1 - q) / 2 := hKq_bound (sub_pos.mpr hq1) (le_max_right _ _)
  have hcheb : volume {x ∈ Cube k | Kq * Real.sqrt k ≤ |euclidNormSq (x - cubeCenter k) - (k : ℝ) / 12|} ≤
      ENNReal.ofReal (1 / (180 * Kq ^ 2)) := by
    have hcont : Continuous (fun x : Fin k → ℝ => euclidNormSq (x - cubeCenter k) - (k : ℝ) / 12) :=
      ((continuous_euclidNormSq_sub k).comp (continuous_id.prodMk continuous_const)).sub continuous_const
    refine (cube_markov_sq hcont.measurable ((hcont.pow 2).continuousOn.integrableOn_compact (isCompact_cube k))
      (mul_pos hKq_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk))) (integral_euclidNormSq_centered_var k).le).trans_eq ?_
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), div_div,
      show (180 : ℝ) * (Kq ^ 2 * (k : ℝ)) = (k : ℝ) * (180 * Kq ^ 2) by ac_rfl,
      div_mul_eq_div_div, div_self hk_ne]
  have hspec := anecRadius_spec hk (cubeCenter_mem k) hq0 hq1.le
  let r := anecRadius k (cubeCenter k) q
  rw [abs_le]; constructor
  · -- Lower bound: k/12 - Kq √k ≤ r^2
    by_cases hneg : (k : ℝ) / 12 - Kq * Real.sqrt k ≤ 0
    · exact le_trans (neg_le_neg (sub_nonpos.mp hneg)) (by rw [← zero_sub]; exact sub_le_sub_right (sq_nonneg r) _)
    · push Not at hneg
      let t : ℝ := Real.sqrt ((k : ℝ) / 12 - Kq * Real.sqrt k)
      have ht_sq : t ^ 2 = (k : ℝ) / 12 - Kq * Real.sqrt k := Real.sq_sqrt hneg.le
      have hsub : {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ t} ⊆
          {x ∈ Cube k | Kq * Real.sqrt k ≤ |euclidNormSq (x - cubeCenter k) - (k : ℝ) / 12|} := fun x hx => by
        refine ⟨hx.1, ?_⟩
        have hsq : euclidNormSq (x - cubeCenter k) ≤ (k : ℝ) / 12 - Kq * Real.sqrt k := by
          rw [← euclidDist_sq, ← ht_sq]; exact pow_le_pow_left₀ (euclidDist_nonneg _ _) hx.2 2
        have h1 := sub_le_sub_right hsq ((k : ℝ) / 12)
        rw [sub_right_comm, sub_self, zero_sub] at h1
        have h2 := neg_le_neg h1; rw [neg_neg] at h2
        exact le_trans h2 (neg_le_abs _)
      have hvol_lt : volume {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ t} < ENNReal.ofReal q :=
        lt_of_le_of_lt (le_trans (measure_mono hsub) hcheb)
          (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hKq_ge1) ((ENNReal.ofReal_lt_ofReal_iff hq0).mpr (half_lt_self hq0)))
      have ht_lt_r : t < r := by
        by_contra hge; push Not at hge
        have := (hspec.2.2 t (Real.sqrt_nonneg _)).mpr hge
        exact not_lt_of_ge this hvol_lt
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht_lt_r.le 2
      rw [ht_sq] at hsq
      have h1 := sub_le_sub_right hsq ((k : ℝ) / 12)
      rwa [sub_right_comm, sub_self, zero_sub] at h1
  · -- Upper bound: r^2 ≤ k/12 + Kq √k
    let t : ℝ := Real.sqrt ((k : ℝ) / 12 + Kq * Real.sqrt k)
    have ht_sq : t ^ 2 = (k : ℝ) / 12 + Kq * Real.sqrt k := Real.sq_sqrt (by positivity)
    have hcomp : Cube k ⊆ {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ t} ∪
        {x ∈ Cube k | Kq * Real.sqrt k ≤ |euclidNormSq (x - cubeCenter k) - (k : ℝ) / 12|} := fun x hx => by
      by_cases hle : euclidDist x (cubeCenter k) ≤ t
      · exact Or.inl ⟨hx, hle⟩
      · push Not at hle; refine Or.inr ⟨hx, ?_⟩
        have hsq : (k : ℝ) / 12 + Kq * Real.sqrt k < euclidNormSq (x - cubeCenter k) := by
          rw [← euclidDist_sq, ← ht_sq]; exact pow_lt_pow_left₀ hle (Real.sqrt_nonneg _) two_ne_zero
        have h1 := sub_lt_sub_right hsq ((k : ℝ) / 12)
        rw [add_sub_cancel_left] at h1
        exact le_trans h1.le (le_abs_self _)
    have h1 : (1 : ℝ≥0∞) ≤ volume {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ t} + ENNReal.ofReal ((1 - q) / 2) := by
      rw [← volume_cube k]
      exact le_trans (measure_mono hcomp) (le_trans (measure_union_le _ _)
        (add_le_add le_rfl (le_trans hcheb (ENNReal.ofReal_le_ofReal hKq_ge2))))
    have hq_le : ENNReal.ofReal q ≤ volume {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ t} := by
      have hsum : ENNReal.ofReal q + ENNReal.ofReal ((1 - q) / 2) ≤ (1 : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add hq0.le (by positivity), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((add_le_add le_rfl (half_le_self (sub_nonneg.mpr hq1.le))).trans_eq (add_sub_cancel q 1))
      exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (le_trans hsum h1)
    have hr_le : r ≤ t := (hspec.2.2 t (Real.sqrt_nonneg _)).mp hq_le
    have hsq := pow_le_pow_left₀ hspec.1.le hr_le 2
    rw [ht_sq] at hsq
    exact sub_le_iff_le_add'.mpr hsq

/-! ### Step 2B: Efron–Stein Poincaré Inequality on the Cube and Quantile Continuity -/

private lemma integral_cube_succ {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : IntegrableOn f (Cube (k + 1)) volume) :
    ∫ z in Cube (k + 1), f z =
      ∫ u in Set.Icc (0 : ℝ) 1, ∫ x in Cube k,
        f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (u, x)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  let μ1 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ1 : IsProbabilityMeasure μ1 := ⟨by simp [μ1, Real.volume_Icc]⟩
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ1) 0
  have hpi : volume.restrict (Cube (k + 1)) = Measure.pi (fun _ : Fin (k + 1) => μ1) :=
    volume_restrict_cube_eq_pi (k + 1)
  have hpi_k : volume.restrict (Cube k) = Measure.pi (fun _ : Fin k => μ1) :=
    volume_restrict_cube_eq_pi k
  have hf' : Integrable f (Measure.pi fun _ : Fin (k + 1) => μ1) := hpi ▸ hf
  have hmp_symm := hmp.symm
  have hf_prod : Integrable (fun p : ℝ × (Fin k → ℝ) => f (e.symm p))
      (μ1.prod (Measure.pi fun _ : Fin k => μ1)) :=
    (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf'
  have h1 := hmp_symm.integral_comp e.symm.measurableEmbedding f
  rw [hpi, ← h1, integral_prod _ hf_prod, ← hpi_k]

private lemma integral_sub_mean_sq_Icc {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ u in Set.Icc (0 : ℝ) 1, (h u - ∫ v in Set.Icc (0 : ℝ) 1, h v) ^ 2 =
      (∫ u in Set.Icc (0 : ℝ) 1, (h u) ^ 2) - (∫ v in Set.Icc (0 : ℝ) 1, h v) ^ 2 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩
  exact integral_sub_mean_sq_prob (integrableOn_Icc_cont hh) (integrableOn_Icc_cont (hh.pow 2))

private lemma sq_integral_le_integral_sq_Icc {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ u in Set.Icc (0 : ℝ) 1, h u) ^ 2 ≤ ∫ u in Set.Icc (0 : ℝ) 1, (h u) ^ 2 := by
  have hnn : 0 ≤ ∫ u in Set.Icc (0 : ℝ) 1, (h u - ∫ v in Set.Icc (0 : ℝ) 1, h v) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  rw [integral_sub_mean_sq_Icc hh] at hnn; exact sub_nonneg.mp hnn

private lemma integral_sub_mean_sq_cube {k : ℕ} {φ : (Fin k → ℝ) → ℝ} (hφ : Continuous φ) :
    ∫ x in Cube k, (φ x - ∫ y in Cube k, φ y) ^ 2 =
      (∫ x in Cube k, (φ x) ^ 2) - (∫ y in Cube k, φ y) ^ 2 :=
  integral_sub_mean_sq_prob (hφ.continuousOn.integrableOn_compact (isCompact_cube k))
    ((hφ.pow 2).continuousOn.integrableOn_compact (isCompact_cube k))

private lemma efron_stein_cube : ∀ (k : ℕ) {φ : (Fin k → ℝ) → ℝ}, Continuous φ →
    (∀ x, |φ x| ≤ 1) → ∀ {E : Set (Fin k → ℝ)}, MeasurableSet E → ∀ {C : ℝ}, 0 ≤ C →
    (∀ (i : Fin k) (x : Fin k → ℝ), x ∈ Cube k →
      (∫ u in Set.Icc (0 : ℝ) 1, (φ (Function.update x i u) - ∫ v in Set.Icc (0 : ℝ) 1, φ (Function.update x i v)) ^ 2) ≤
        C * ∫ u in Set.Icc (0 : ℝ) 1, E.indicator (fun _ => (1 : ℝ)) (Function.update x i u)) →
    ∫ x in Cube k, (φ x - ∫ y in Cube k, φ y) ^ 2 ≤ (k : ℝ) * C * volume.real (Cube k ∩ E) := by
  intro k
  induction k with
  | zero =>
    intro φ _ _ _ _ _ _ _
    have hconst : ∀ x : Fin 0 → ℝ, x = 0 := fun x => funext fun i => Fin.elim0 i
    have hm : ∫ y in Cube 0, φ y = φ 0 := by
      have : (fun y : Fin 0 → ℝ => φ y) = fun _ => φ 0 := funext fun y => by rw [hconst y]
      rw [this, setIntegral_const, Measure.real, volume_cube, ENNReal.toReal_one, one_smul]
    have hz : (fun x : Fin 0 → ℝ => (φ x - ∫ y in Cube 0, φ y) ^ 2) = fun _ => 0 :=
      funext fun x => by rw [hm, hconst x, sub_self, zero_pow two_ne_zero]
    rw [hz, integral_zero, Nat.cast_zero, zero_mul, zero_mul]
  | succ k ih =>
    intro φ hφ hφ_bd E hE C hC h1d
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have he_cont : Continuous (fun p : ℝ × (Fin k → ℝ) => e.symm p) :=
      continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
    have hφ_e : Continuous (fun p : ℝ × (Fin k → ℝ) => φ (e.symm p)) := hφ.comp he_cont
    have hφ_int : IntegrableOn φ (Cube (k + 1)) volume := hφ.continuousOn.integrableOn_compact (isCompact_cube _)
    let m : ℝ := ∫ z in Cube (k + 1), φ z
    let g : (Fin k → ℝ) → ℝ := fun x => ∫ u in Set.Icc (0 : ℝ) 1, φ (e.symm (u, x))
    have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x₀ =>
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
        (Eventually.of_forall fun x => (hφ_e.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        (Eventually.of_forall fun x => ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hφ_bd _)
        (integrableOn_Icc_const 0 1 1)
        (Eventually.of_forall fun u => (hφ_e.comp (continuous_const.prodMk continuous_id)).continuousAt)
    have hprod_int : ∀ F : ℝ × (Fin k → ℝ) → ℝ, Continuous F →
        Integrable F ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Cube k))) := fun F hF => by
      have hi : IntegrableOn F (Set.Icc (0 : ℝ) 1 ×ˢ Cube k) volume :=
        hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_cube k))
      rwa [IntegrableOn, Measure.volume_eq_prod, prod_restrict_eq volume volume measurableSet_Icc (measurableSet_cube k)] at hi
    have hφ2_prod : Integrable (Function.uncurry fun u x => (φ (e.symm (u, x))) ^ 2)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Cube k))) :=
      hprod_int (fun p => (φ (e.symm p)) ^ 2) (hφ_e.pow 2)
    have hφ2_x_int : IntegrableOn (fun x : Fin k → ℝ => ∫ u in Set.Icc (0 : ℝ) 1, (φ (e.symm (u, x))) ^ 2) (Cube k) volume :=
      hφ2_prod.swap.integral_prod_left
    have hg2_int : IntegrableOn (fun x => (g x) ^ 2) (Cube k) volume :=
      (hg_cont.pow 2).continuousOn.integrableOn_compact (isCompact_cube k)
    have hterm1_eq : (fun x : Fin k → ℝ => ∫ u in Set.Icc (0 : ℝ) 1, (φ (e.symm (u, x)) - g x) ^ 2) =
        fun x => (∫ u in Set.Icc (0 : ℝ) 1, (φ (e.symm (u, x))) ^ 2) - (g x) ^ 2 :=
      funext fun x => integral_sub_mean_sq_Icc (hφ_e.comp (continuous_id.prodMk continuous_const))
    have hterm1_int : IntegrableOn (fun x : Fin k → ℝ => ∫ u in Set.Icc (0 : ℝ) 1, (φ (e.symm (u, x)) - g x) ^ 2) (Cube k) volume := by
      rw [hterm1_eq]; exact hφ2_x_int.sub hg2_int
    have hgm_eq : ∫ x in Cube k, g x = m := by
      dsimp only [g, m]
      rw [integral_cube_succ hφ_int,
        integral_integral_swap (f := fun u x => φ (e.symm (u, x))) (hprod_int _ hφ_e)]
    have hvar_split : ∫ z in Cube (k + 1), (φ z - m) ^ 2 =
        (∫ x in Cube k, ∫ u in Set.Icc (0 : ℝ) 1, (φ (e.symm (u, x)) - g x) ^ 2) +
        (∫ x in Cube k, (g x - m) ^ 2) := by
      have hφ2_c : IntegrableOn (fun z => (φ z) ^ 2) (Cube (k + 1)) volume :=
        (hφ.pow 2).continuousOn.integrableOn_compact (isCompact_cube _)
      rw [integral_sub_mean_sq_cube hφ, hterm1_eq, integral_sub hφ2_x_int hg2_int,
        ← hgm_eq, integral_sub_mean_sq_cube hg_cont, hgm_eq,
        integral_cube_succ hφ2_c, integral_integral_swap hφ2_prod]
      exact (sub_add_sub_cancel _ _ _).symm
    have hE_int : IntegrableOn (E.indicator (fun _ => (1 : ℝ))) (Cube (k + 1)) volume :=
      (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top)).indicator hE
    have hE_vol : ∫ z in Cube (k + 1), E.indicator (fun _ => (1 : ℝ)) z = volume.real (Cube (k + 1) ∩ E) := by
      rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    have hE_prod : Integrable (fun p : ℝ × (Fin k → ℝ) => E.indicator (fun _ => (1 : ℝ)) (e.symm p))
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Cube k))) := by
      have h1 := (integrableOn_const (C := (1 : ℝ)) (s := Set.Icc (0 : ℝ) 1 ×ˢ Cube k)
        ((isCompact_Icc.prod (isCompact_cube k)).measure_lt_top (μ := volume)).ne).indicator (hE.preimage he_cont.measurable)
      rw [IntegrableOn, Measure.volume_eq_prod, prod_restrict_eq volume volume measurableSet_Icc (measurableSet_cube k)] at h1
      exact h1.congr (ae_of_all _ fun p => by by_cases hp : e.symm p ∈ E <;> simp [Set.indicator, hp])
    have hterm1 : ∫ x in Cube k, ∫ u in Set.Icc (0 : ℝ) 1, (φ (e.symm (u, x)) - g x) ^ 2 ≤
        C * volume.real (Cube (k + 1) ∩ E) := by
      have hpt : ∀ x ∈ Cube k, ∫ u in Set.Icc (0 : ℝ) 1, (φ (e.symm (u, x)) - g x) ^ 2 ≤
          C * ∫ u in Set.Icc (0 : ℝ) 1, E.indicator (fun _ => (1 : ℝ)) (e.symm (u, x)) := fun x hx => by
        have hmem : e.symm (0, x) ∈ Cube (k + 1) := fun i _ => Fin.cases ⟨le_rfl, zero_le_one⟩ (fun j => hx j (Set.mem_univ j)) i
        have hupd : ∀ u : ℝ, Function.update (e.symm (0, x)) 0 u = e.symm (u, x) := fun u => by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [e]
        have h1 := h1d 0 (e.symm (0, x)) hmem
        simp_rw [hupd] at h1; exact h1
      refine (setIntegral_mono_on hterm1_int (hE_prod.swap.integral_prod_left.const_mul C) (measurableSet_cube k) hpt).trans_eq ?_
      rw [integral_const_mul]
      dsimp only [Function.comp_def, Prod.swap]
      rw [(integral_integral_swap hE_prod).symm, ← integral_cube_succ hE_int, hE_vol]
    have hterm2 : ∫ x in Cube k, (g x - m) ^ 2 ≤ (k : ℝ) * C * volume.real (Cube (k + 1) ∩ E) := by
      let mu : ℝ → ℝ := fun u => ∫ y in Cube k, φ (e.symm (u, y))
      have hmu_cont : Continuous mu := continuous_iff_continuousAt.mpr fun u₀ =>
        MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
          (Eventually.of_forall fun u => (hφ_e.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun u => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hφ_bd _)
          (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top))
          (Eventually.of_forall fun y => (hφ_e.comp (continuous_id.prodMk continuous_const)).continuousAt)
      have hm_u : ∫ u in Set.Icc (0 : ℝ) 1, mu u = m := (integral_cube_succ hφ_int).symm
      have hi_sub : Integrable (fun p : ℝ × (Fin k → ℝ) => (φ (e.symm p) - mu p.1) ^ 2)
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Cube k))) :=
        hprod_int (fun p => (φ (e.symm p) - mu p.1) ^ 2) ((hφ_e.sub (hmu_cont.comp continuous_fst)).pow 2)
      have h1 : ∫ x in Cube k, (g x - m) ^ 2 ≤
          ∫ u in Set.Icc (0 : ℝ) 1, ∫ x in Cube k, (φ (e.symm (u, x)) - mu u) ^ 2 := by
        calc ∫ x in Cube k, (g x - m) ^ 2
            ≤ ∫ x in Cube k, ∫ u in Set.Icc (0 : ℝ) 1, (φ (e.symm (u, x)) - mu u) ^ 2 :=
              setIntegral_mono_on (show IntegrableOn (fun x => (g x - m) ^ 2) (Cube k) volume from ((hg_cont.sub continuous_const).pow 2).continuousOn.integrableOn_compact (isCompact_cube k))
                hi_sub.swap.integral_prod_left (measurableSet_cube k) fun x _ => by
                  have hcs : Continuous (fun u : ℝ => φ (e.symm (u, x))) :=
                    hφ_e.comp (continuous_id.prodMk continuous_const)
                  have hdiff : g x - m = ∫ u in Set.Icc (0 : ℝ) 1, (φ (e.symm (u, x)) - mu u) := by
                    dsimp only [g]; rw [← hm_u, integral_sub (integrableOn_Icc_cont hcs) (integrableOn_Icc_cont hmu_cont)]
                  rw [hdiff]; exact sq_integral_le_integral_sq_Icc (hcs.sub hmu_cont)
          _ = ∫ u in Set.Icc (0 : ℝ) 1, ∫ x in Cube k, (φ (e.symm (u, x)) - mu u) ^ 2 :=
              (integral_integral_swap hi_sub).symm
      have hih_u : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∫ x in Cube k, (φ (e.symm (u, x)) - mu u) ^ 2 ≤
            (k : ℝ) * C * ∫ x in Cube k, E.indicator (fun _ => (1 : ℝ)) (e.symm (u, x)) := fun u hu => by
        let Eu : Set (Fin k → ℝ) := {x | e.symm (u, x) ∈ E}
        have hEu : MeasurableSet Eu := hE.preimage (he_cont.comp (continuous_const.prodMk continuous_id)).measurable
        have hres := ih (hφ_e.comp (continuous_const.prodMk continuous_id)) (fun x => hφ_bd _) hEu hC
          fun j x hx => by
            have hmem : e.symm (u, x) ∈ Cube (k + 1) := fun i _ => Fin.cases hu (fun l => hx l (Set.mem_univ l)) i
            have hupd : ∀ w : ℝ, Function.update (e.symm (u, x)) j.succ w = e.symm (u, Function.update x j w) := fun w => by
              ext i; refine Fin.cases ?_ (fun l => ?_) i
              · simp [e, (Fin.succ_ne_zero j).symm]
              · by_cases hlj : l = j
                · subst hlj; simp [e]
                · rw [Function.update_of_ne (fun h => hlj (Fin.succ_inj.mp h))]; simp [e, Function.update_of_ne hlj]
            have hstep := h1d j.succ (e.symm (u, x)) hmem
            simp_rw [hupd] at hstep
            exact hstep.trans_eq (congrArg (C * ·) (setIntegral_congr_fun measurableSet_Icc fun w _ => by
              by_cases hw : e.symm (u, Function.update x j w) ∈ E <;> simp [Eu, Set.indicator, hw]))
        dsimp only [mu]
        refine hres.trans_eq (congrArg ((k : ℝ) * C * ·) ?_)
        have heq_ind : ∫ x in Cube k, E.indicator (fun _ => (1 : ℝ)) (e.symm (u, x)) =
            ∫ x in Cube k, Eu.indicator (fun _ => (1 : ℝ)) x :=
          setIntegral_congr_fun (measurableSet_cube k) fun x _ => by
            by_cases hx : e.symm (u, x) ∈ E <;> simp [Eu, Set.indicator, hx]
        rw [heq_ind, setIntegral_indicator hEu, setIntegral_const, smul_eq_mul, mul_one]
      refine h1.trans ((setIntegral_mono_on hi_sub.integral_prod_left (hE_prod.integral_prod_left.const_mul _)
        measurableSet_Icc hih_u).trans_eq ?_)
      rw [integral_const_mul, ← integral_cube_succ hE_int, hE_vol]
    rw [hvar_split]
    exact (add_le_add hterm1 hterm2).trans_eq (by rw [Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, add_comm])

private lemma ramp_1d_diff_sq_le {r2 h c : ℝ} (hh : 0 < h) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (min 1 (max 0 ((c + (u - 1 / 2) ^ 2 - r2) / h)) - min 1 (max 0 ((c + (v - 1 / 2) ^ 2 - r2) / h))) ^ 2 ≤
      (1 / (2 * h ^ 2)) * ∫ t in Set.Icc (0 : ℝ) 1,
        ({t : ℝ | r2 < c + (t - 1 / 2) ^ 2 ∧ c + (t - 1 / 2) ^ 2 ≤ r2 + h}).indicator (fun _ => (1 : ℝ)) t := by
  let ψ : ℝ → ℝ := fun z => min 1 (max 0 ((z - r2) / h))
  let t1 : ℝ := min (1 / 2) (Real.sqrt (max 0 (r2 - c)))
  let t2 : ℝ := min (1 / 2) (Real.sqrt (max 0 (r2 + h - c)))
  have ht1_nn : 0 ≤ t1 := le_min (by norm_num) (Real.sqrt_nonneg _)
  have ht2_le : t2 ≤ 1 / 2 := min_le_left _ _
  have ht12 : t1 ≤ t2 := min_le_min_left _ (Real.sqrt_le_sqrt (max_le_max_left _ (sub_le_sub_right (le_add_of_nonneg_right hh.le) c)))
  have hclamp : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 → ψ (c + s ^ 2) = ψ (c + (min t2 (max t1 s)) ^ 2) := fun s hs0 hs1 => by
    by_cases h1 : s ≤ t1
    · rw [max_eq_left h1, min_eq_right ht12]
      by_cases hrc : r2 - c ≤ 0
      · have ht10 : t1 = 0 := by simp [t1, max_eq_left hrc]
        have hs_eq : s = 0 := le_antisymm (ht10 ▸ h1) hs0
        rw [hs_eq, ht10]
      · push Not at hrc
        have ht1_le : t1 ^ 2 ≤ r2 - c := by
          have := pow_le_pow_left₀ ht1_nn (min_le_right _ _) 2
          rwa [Real.sq_sqrt (le_max_left _ _), max_eq_right hrc.le] at this
        have hs_le : s ^ 2 ≤ r2 - c := (pow_le_pow_left₀ hs0 h1 2).trans ht1_le
        have hzero : ∀ x : ℝ, x ≤ r2 - c → ψ (c + x) = 0 := fun x hx => by
          dsimp only [ψ]
          have hle0 : (c + x - r2) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
            (by have := add_le_add_right hx c; rwa [add_sub_cancel] at this)) hh.le
          rw [max_eq_left hle0, min_eq_right zero_le_one]
        rw [hzero (s ^ 2) hs_le, hzero (t1 ^ 2) ht1_le]
    · push Not at h1
      rw [max_eq_right h1.le]
      by_cases h2 : s ≤ t2
      · rw [min_eq_right h2]
      · push Not at h2
        rw [min_eq_left h2.le]
        have ht2_lt : t2 < 1 / 2 := lt_of_lt_of_le h2 hs1
        have ht2_eq : t2 = Real.sqrt (max 0 (r2 + h - c)) := by
          by_cases hlt : Real.sqrt (max 0 (r2 + h - c)) < 1 / 2
          · exact min_eq_right hlt.le
          · exfalso; push Not at hlt; dsimp only [t2] at ht2_lt; rw [min_eq_left hlt] at ht2_lt; exact lt_irrefl _ ht2_lt
        have ht2_ge : r2 + h - c ≤ t2 ^ 2 := by
          rw [ht2_eq, Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
        have hs_ge : r2 + h - c ≤ s ^ 2 := ht2_ge.trans (pow_le_pow_left₀ (le_trans ht1_nn ht12) h2.le 2)
        have hone : ∀ x : ℝ, r2 + h - c ≤ x → ψ (c + x) = 1 := fun x hx => by
          dsimp only [ψ]
          have hge1 : 1 ≤ (c + x - r2) / h := (one_le_div hh).mpr (by
            have := add_le_add_right hx c; rw [add_sub_cancel] at this; exact le_sub_iff_add_le'.mpr this)
          rw [max_eq_right (le_trans zero_le_one hge1), min_eq_left hge1]
        rw [hone (s ^ 2) hs_ge, hone (t2 ^ 2) ht2_ge]
  have habs_le : ∀ w : ℝ, w ∈ Set.Icc (0 : ℝ) 1 → |w - 1 / 2| ≤ 1 / 2 := fun w hw =>
    abs_le.mpr ⟨by have := hw.1; exact le_sub_iff_add_le.mpr (by rw [neg_add_cancel]; exact this),
      sub_le_iff_le_add.mpr (hw.2.trans_eq (by norm_num))⟩
  let a : ℝ := min t2 (max t1 |u - 1 / 2|)
  let b : ℝ := min t2 (max t1 |v - 1 / 2|)
  have ha_mem : a ∈ Set.Icc t1 t2 := ⟨le_min ht12 (le_max_left _ _), min_le_left _ _⟩
  have hb_mem : b ∈ Set.Icc t1 t2 := ⟨le_min ht12 (le_max_left _ _), min_le_left _ _⟩
  have hlip : ∀ x y : ℝ, |ψ x - ψ y| ≤ |x - y| / h := fun x y => by
    have h1 : |min (1 : ℝ) (max 0 ((x - r2) / h)) - min 1 (max 0 ((y - r2) / h))| ≤
        |max (0 : ℝ) ((x - r2) / h) - max 0 ((y - r2) / h)| := abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
    have h2 : |max (0 : ℝ) ((x - r2) / h) - max 0 ((y - r2) / h)| ≤ |(x - r2) / h - (y - r2) / h| :=
      abs_max_sub_max_le_max _ _ _ _ |>.trans (by simp)
    refine (h1.trans h2).trans_eq ?_
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hh]
  have hdiff : |ψ (c + (u - 1 / 2) ^ 2) - ψ (c + (v - 1 / 2) ^ 2)| ≤ (t2 - t1) / h := by
    rw [← sq_abs (u - 1 / 2), ← sq_abs (v - 1 / 2),
      hclamp |u - 1 / 2| (abs_nonneg _) (habs_le u hu), hclamp |v - 1 / 2| (abs_nonneg _) (habs_le v hv)]
    refine (hlip _ _).trans ?_
    rw [add_sub_add_left_eq_sub, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (le_trans ht1_nn ha_mem.1) (le_trans ht1_nn hb_mem.1))]
    refine div_le_div_of_nonneg_right ?_ hh.le
    have hsum1 : a + b ≤ 1 := (add_le_add (ha_mem.2.trans ht2_le) (hb_mem.2.trans ht2_le)).trans_eq (by norm_num)
    have hsub : |a - b| ≤ t2 - t1 := abs_le.mpr ⟨by have := sub_le_sub ha_mem.1 hb_mem.2; rwa [← neg_sub] at this, sub_le_sub ha_mem.2 hb_mem.1⟩
    exact (mul_le_mul_of_nonneg_right hsum1 (abs_nonneg _)).trans (by rw [one_mul]; exact hsub)
  have hsq : (ψ (c + (u - 1 / 2) ^ 2) - ψ (c + (v - 1 / 2) ^ 2)) ^ 2 ≤ (t2 - t1) / (2 * h ^ 2) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs, div_pow, sq (t2 - t1)] at h1
    have hle_half : t2 - t1 ≤ 1 / 2 := (sub_le_self t2 ht1_nn).trans ht2_le
    refine h1.trans ?_
    have h2 : (t2 - t1) * (t2 - t1) ≤ (t2 - t1) * (1 / 2) := mul_le_mul_of_nonneg_left hle_half (sub_nonneg.mpr ht12)
    exact (div_le_div_of_nonneg_right h2 (sq_nonneg h)).trans_eq (by rw [mul_one_div, div_div, mul_comm (2 : ℝ)])
  have hmeas : t2 - t1 ≤ ∫ t in Set.Icc (0 : ℝ) 1,
      ({t : ℝ | r2 < c + (t - 1 / 2) ^ 2 ∧ c + (t - 1 / 2) ^ 2 ≤ r2 + h}).indicator (fun _ => (1 : ℝ)) t := by
    let E1 : Set ℝ := {t : ℝ | r2 < c + (t - 1 / 2) ^ 2 ∧ c + (t - 1 / 2) ^ 2 ≤ r2 + h}
    have hE1 : MeasurableSet E1 :=
      (measurableSet_lt measurable_const (measurable_const.add ((measurable_id.sub_const _).pow_const 2))).inter
        (measurableSet_le (measurable_const.add ((measurable_id.sub_const _).pow_const 2)) measurable_const)
    rw [setIntegral_indicator hE1, setIntegral_const, smul_eq_mul, mul_one]
    have hsub : Set.Ioc (1 / 2 + t1) (1 / 2 + t2) ⊆ Set.Icc (0 : ℝ) 1 ∩ E1 := by
      intro t ht
      have ht_lo : t1 < t - 1 / 2 := lt_sub_iff_add_lt'.mpr ht.1
      have ht_hi : t - 1 / 2 ≤ t2 := sub_le_iff_le_add'.mpr ht.2
      have ht_pos : 0 < t - 1 / 2 := lt_of_le_of_lt ht1_nn ht_lo
      refine ⟨⟨by have := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 1 / 2 + t1) ht.1; exact this.le,
        ht.2.trans ((add_le_add_right ht2_le (1 / 2 : ℝ)).trans_eq (by norm_num))⟩, ?_, ?_⟩
      · have ht1_lt : t1 < 1 / 2 := lt_of_lt_of_le ht_lo (ht_hi.trans ht2_le)
        have ht1_eq : t1 = Real.sqrt (max 0 (r2 - c)) := by
          by_cases hlt : Real.sqrt (max 0 (r2 - c)) < 1 / 2
          · exact min_eq_right hlt.le
          · exfalso; push Not at hlt; dsimp only [t1] at ht1_lt; rw [min_eq_left hlt] at ht1_lt; exact lt_irrefl _ ht1_lt
        have hsq_gt : r2 - c < (t - 1 / 2) ^ 2 := by
          have := pow_lt_pow_left₀ ht_lo ht1_nn two_ne_zero
          rw [ht1_eq, Real.sq_sqrt (le_max_left _ _)] at this
          exact lt_of_le_of_lt (le_max_right _ _) this
        have := add_lt_add_right hsq_gt c; rwa [add_sub_cancel] at this
      · have hsq_le : (t - 1 / 2) ^ 2 ≤ max 0 (r2 + h - c) := by
          have := pow_le_pow_left₀ ht_pos.le (ht_hi.trans (min_le_right _ _)) 2
          rwa [Real.sq_sqrt (le_max_left _ _)] at this
        have hpos_rhs : 0 < r2 + h - c := by
          by_contra hle; push Not at hle
          rw [max_eq_left hle] at hsq_le
          exact not_lt.mpr hsq_le (sq_pos_of_pos ht_pos)
        rw [max_eq_right hpos_rhs.le] at hsq_le
        have := add_le_add_right hsq_le c; rwa [add_sub_cancel] at this
    have hvol := ENNReal.toReal_mono (ne_top_of_le_ne_top (isCompact_Icc.measure_lt_top (μ := volume)).ne (measure_mono Set.inter_subset_left)) (measure_mono hsub)
    rw [Real.volume_Ioc, add_sub_add_left_eq_sub, ENNReal.toReal_ofReal (sub_nonneg.mpr ht12)] at hvol
    exact hvol
  exact hsq.trans ((mul_le_mul_of_nonneg_left hmeas (by positivity : (0 : ℝ) ≤ 1 / (2 * h ^ 2))).trans_eq' (by rw [one_div_mul_eq_div]))

private lemma anecRadius_tilde_sq_sub_le {k : ℕ} (hk : 0 < k) {q δ : ℝ}
    (hq0 : 0 < q) (hδ0 : 0 ≤ δ) (hqδ1 : q + δ < 1) :
    0 ≤ (anecRadius k (cubeCenter k) (q + δ)) ^ 2 - (anecRadius k (cubeCenter k) q) ^ 2 ∧
    (anecRadius k (cubeCenter k) (q + δ)) ^ 2 - (anecRadius k (cubeCenter k) q) ^ 2 ≤
      Real.sqrt (2 * (k : ℝ) * δ / (q * (1 - q - δ))) := by
  let r := anecRadius k (cubeCenter k) q
  let rT := anecRadius k (cubeCenter k) (q + δ)
  have hq1 : q < 1 := lt_of_le_of_lt (le_add_of_nonneg_right hδ0) hqδ1
  have hspec_r := anecRadius_spec hk (cubeCenter_mem k) hq0 hq1.le
  have hspec_rT := anecRadius_spec hk (cubeCenter_mem k) (by positivity) hqδ1.le
  have hr_le_rT : r ≤ rT := (hspec_r.2.2 rT hspec_rT.1.le).mp
    (by rw [hspec_rT.2.1]; exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hδ0))
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ hspec_r.1.le hr_le_rT 2), ?_⟩
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · change rT ^ 2 - r ^ 2 ≤ _
    have : rT = r := by simp [rT, r]
    rw [this, sub_self]; exact Real.sqrt_nonneg _
  · have h1mqδ : 0 < 1 - q - δ := by rw [sub_sub]; exact sub_pos.mpr hqδ1
    let h : ℝ := Real.sqrt (2 * (k : ℝ) * δ / (q * (1 - q - δ)))
    have hh_pos : 0 < h := Real.sqrt_pos.mpr (by positivity)
    have hh_sq : h ^ 2 = 2 * (k : ℝ) * δ / (q * (1 - q - δ)) := Real.sq_sqrt (by positivity)
    let r2 : ℝ := r ^ 2
    let rh : ℝ := Real.sqrt (r2 + h)
    have hrh_sq : rh ^ 2 = r2 + h := Real.sq_sqrt (by positivity)
    have hfin_sub : ∀ s : Set (Fin k → ℝ), s ⊆ Cube k → volume s ≠ ⊤ := fun s hs =>
      ne_top_of_le_ne_top (by rw [volume_cube]; exact ENNReal.one_ne_top) (measure_mono hs)
    have hvol_ge : ENNReal.ofReal (q + δ) ≤ volume {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ rh} := by
      by_contra hlt; push Not at hlt
      let A : Set (Fin k → ℝ) := {x ∈ Cube k | euclidNormSq (x - cubeCenter k) ≤ r2}
      let B : Set (Fin k → ℝ) := {x ∈ Cube k | r2 + h < euclidNormSq (x - cubeCenter k)}
      let E : Set (Fin k → ℝ) := {x : Fin k → ℝ | r2 < euclidNormSq (x - cubeCenter k) ∧ euclidNormSq (x - cubeCenter k) ≤ r2 + h}
      have hns_cont : Continuous (fun x : Fin k → ℝ => euclidNormSq (x - cubeCenter k)) :=
        (continuous_euclidNormSq_sub k).comp (continuous_id.prodMk continuous_const)
      have hA_meas : MeasurableSet A := (measurableSet_cube k).inter (measurableSet_le hns_cont.measurable measurable_const)
      have hB_meas : MeasurableSet B := (measurableSet_cube k).inter (measurableSet_lt measurable_const hns_cont.measurable)
      have hE_meas : MeasurableSet E := (measurableSet_lt measurable_const hns_cont.measurable).inter (measurableSet_le hns_cont.measurable measurable_const)
      have hball_eq : ∀ {R : ℝ}, 0 ≤ R →
          {x ∈ Cube k | euclidNormSq (x - cubeCenter k) ≤ R ^ 2} = {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ R} := fun hR => by
        ext x; simp only [Set.mem_ofPred_eq, ← euclidDist_sq]
        exact and_congr_right fun _ => ⟨fun h1 => le_of_sq_le_sq h1 hR, fun h1 => pow_le_pow_left₀ (euclidDist_nonneg _ _) h1 2⟩
      have hA_eq : A = {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ r} := hball_eq hspec_r.1.le
      have hAh_eq : {x ∈ Cube k | euclidNormSq (x - cubeCenter k) ≤ r2 + h} = {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ rh} := by
        rw [← hrh_sq]; exact hball_eq (Real.sqrt_nonneg _)
      have hA_vol : volume.real A = q := by rw [hA_eq, Measure.real, hspec_r.2.1, ENNReal.toReal_ofReal hq0.le]
      let qh : ℝ := volume.real {x ∈ Cube k | euclidDist x (cubeCenter k) ≤ rh}
      have hqh_lt : qh < q + δ :=
        (ENNReal.toReal_lt_toReal (hfin_sub _ (Set.sep_subset _ _)) ENNReal.ofReal_ne_top).mpr hlt |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
      have hAE_vol : volume.real (Cube k ∩ E) = qh - q := by
        have hunion : A ∪ (Cube k ∩ E) = {x ∈ Cube k | euclidNormSq (x - cubeCenter k) ≤ r2 + h} := by
          ext x; simp only [Set.mem_union, Set.mem_inter_iff, A, E, Set.mem_ofPred_eq]
          exact ⟨fun h1 => h1.elim (fun a => ⟨a.1, a.2.trans (le_add_of_nonneg_right hh_pos.le)⟩) (fun b => ⟨b.1, b.2.2⟩),
            fun ⟨hx, hle⟩ => (le_or_gt (euclidNormSq (x - cubeCenter k)) r2).elim (fun h1 => Or.inl ⟨hx, h1⟩) (fun h1 => Or.inr ⟨hx, h1, hle⟩)⟩
        have hdisj : Disjoint A (Cube k ∩ E) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.2.1
        have hadd := congrArg ENNReal.toReal (measure_union (μ := volume) hdisj ((measurableSet_cube k).inter hE_meas))
        rw [hunion, hAh_eq, ENNReal.toReal_add (hfin_sub A fun _ hx => hx.1) (hfin_sub (Cube k ∩ E) Set.inter_subset_left)] at hadd
        change qh = volume.real A + volume.real (Cube k ∩ E) at hadd
        rw [hA_vol] at hadd; exact eq_sub_of_add_eq' hadd.symm
      have hB_vol : volume.real B = 1 - qh := by
        have hunion : {x ∈ Cube k | euclidNormSq (x - cubeCenter k) ≤ r2 + h} ∪ B = Cube k := by
          ext x; simp only [Set.mem_union, B, Set.mem_ofPred_eq]
          exact ⟨fun h1 => h1.elim (fun a => a.1) (fun b => b.1),
            fun hx => (le_or_gt (euclidNormSq (x - cubeCenter k)) (r2 + h)).elim (fun h1 => Or.inl ⟨hx, h1⟩) (fun h1 => Or.inr ⟨hx, h1⟩)⟩
        have hdisj : Disjoint {x ∈ Cube k | euclidNormSq (x - cubeCenter k) ≤ r2 + h} B :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.2
        have hadd := congrArg ENNReal.toReal (measure_union (μ := volume) hdisj hB_meas)
        rw [hunion, volume_cube, hAh_eq, ENNReal.toReal_one,
          ENNReal.toReal_add (hfin_sub _ (Set.sep_subset _ _)) (hfin_sub B fun _ hx => hx.1)] at hadd
        exact eq_sub_of_add_eq' hadd.symm
      let φ : (Fin k → ℝ) → ℝ := fun x => min 1 (max 0 ((euclidNormSq (x - cubeCenter k) - r2) / h))
      have hφ_cont : Continuous φ := continuous_const.min (continuous_const.max ((hns_cont.sub continuous_const).div_const h))
      have hφ_bd : ∀ x, |φ x| ≤ 1 := fun x => abs_le.mpr ⟨le_trans (by norm_num) (le_min zero_le_one (le_max_left _ _)), min_le_left _ _⟩
      have hes : ∫ x in Cube k, (φ x - ∫ y in Cube k, φ y) ^ 2 ≤ (k : ℝ) * (1 / (2 * h ^ 2)) * volume.real (Cube k ∩ E) := by
        refine efron_stein_cube k hφ_cont hφ_bd hE_meas (by positivity) fun i x _ => ?_
        let c : ℝ := ∑ j ∈ Finset.univ.erase i, (x j - 1 / 2) ^ 2
        have hns_upd : ∀ u : ℝ, euclidNormSq (Function.update x i u - cubeCenter k) = c + (u - 1 / 2) ^ 2 := fun u => by
          unfold euclidNormSq cubeCenter
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Pi.sub_apply, Function.update_self, add_comm]
          congr 1; exact Finset.sum_congr rfl fun j hj => by rw [Pi.sub_apply, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hcs : Continuous (fun u : ℝ => φ (Function.update x i u)) := by
          have : (fun u : ℝ => φ (Function.update x i u)) = fun u => min 1 (max 0 ((c + (u - 1 / 2) ^ 2 - r2) / h)) :=
            funext fun u => by dsimp only [φ]; rw [hns_upd u]
          rw [this]; exact continuous_const.min (continuous_const.max (by fun_prop))
        have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            (φ (Function.update x i u) - ∫ v in Set.Icc (0 : ℝ) 1, φ (Function.update x i v)) ^ 2 ≤
              (1 / (2 * h ^ 2)) * ∫ t in Set.Icc (0 : ℝ) 1, E.indicator (fun _ => (1 : ℝ)) (Function.update x i t) := fun u hu => by
          have hsub_eq : φ (Function.update x i u) - ∫ v in Set.Icc (0 : ℝ) 1, φ (Function.update x i v) =
              ∫ v in Set.Icc (0 : ℝ) 1, (φ (Function.update x i u) - φ (Function.update x i v)) := by
            rw [integral_sub (integrableOn_Icc_const 0 1 _) (integrableOn_Icc_cont hcs), integral_Icc_zero_one_const]
          rw [hsub_eq]
          have hcs_sub : Continuous (fun v : ℝ => φ (Function.update x i u) - φ (Function.update x i v)) :=
            continuous_const.sub hcs
          refine (sq_integral_le_integral_sq_Icc hcs_sub).trans ?_
          rw [← integral_Icc_zero_one_const ((1 / (2 * h ^ 2)) * ∫ t in Set.Icc (0 : ℝ) 1, E.indicator (fun _ => (1 : ℝ)) (Function.update x i t))]
          refine setIntegral_mono_on (integrableOn_Icc_cont (hcs_sub.pow 2))
            (integrableOn_Icc_const 0 1 _) measurableSet_Icc fun v hv => ?_
          dsimp only [φ]; rw [hns_upd u, hns_upd v]
          refine (ramp_1d_diff_sq_le hh_pos hu hv).trans_eq (congrArg ((1 / (2 * h ^ 2)) * ·)
            (setIntegral_congr_fun measurableSet_Icc fun t _ => by simp only [E, Set.indicator, Set.mem_ofPred_eq, hns_upd t]))
        rw [← integral_Icc_zero_one_const ((1 / (2 * h ^ 2)) * ∫ t in Set.Icc (0 : ℝ) 1, E.indicator (fun _ => (1 : ℝ)) (Function.update x i t))]
        exact setIntegral_mono_on (integrableOn_Icc_cont ((hcs.sub continuous_const).pow 2))
          (integrableOn_Icc_const 0 1 _) measurableSet_Icc hpt
      let m := ∫ y in Cube k, φ y
      have hvar_lb : q * (1 - qh) / 4 ≤ ∫ x in Cube k, (φ x - m) ^ 2 := by
        have hint_sq : IntegrableOn (fun x => (φ x - m) ^ 2) (Cube k) volume :=
          ((hφ_cont.sub continuous_const).pow 2).continuousOn.integrableOn_compact (isCompact_cube k)
        have h1 : (∫ x in A, (φ x - m) ^ 2) + (∫ x in B, (φ x - m) ^ 2) ≤ ∫ x in Cube k, (φ x - m) ^ 2 := by
          have hdisjAB : Disjoint A B :=
            Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (h1.2.trans (le_add_of_nonneg_right hh_pos.le)) h2.2
          rw [← setIntegral_union hdisjAB hB_meas (hint_sq.mono_set (s := A) fun _ h1 => h1.1) (hint_sq.mono_set (s := B) fun _ h2 => h2.1)]
          exact setIntegral_mono_set hint_sq (ae_of_all _ fun _ => sq_nonneg _)
            (Eventually.of_forall (Set.union_subset (fun _ h1 => h1.1) (fun _ h2 => h2.1)))
        have hA_eq_int : ∫ x in A, (φ x - m) ^ 2 = q * m ^ 2 := by
          rw [setIntegral_congr_fun hA_meas fun x hx => by
            have h0 : φ x = 0 := by dsimp only [φ]; rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) hh_pos.le), min_eq_right zero_le_one]
            rw [h0, zero_sub, neg_sq], setIntegral_const, smul_eq_mul, hA_vol]
        have hB_eq_int : ∫ x in B, (φ x - m) ^ 2 = (1 - qh) * (1 - m) ^ 2 := by
          rw [setIntegral_congr_fun hB_meas fun x hx => by
            have h1' : φ x = 1 := by
              dsimp only [φ]
              have hge1 : 1 ≤ (euclidNormSq (x - cubeCenter k) - r2) / h := (one_le_div hh_pos).mpr (le_sub_iff_add_le'.mpr hx.2.le)
              rw [max_eq_right (le_trans zero_le_one hge1), min_eq_left hge1]
            rw [h1'], setIntegral_const, smul_eq_mul, hB_vol]
        rw [hA_eq_int, hB_eq_int] at h1
        have hqh_nn : 0 ≤ 1 - qh := sub_nonneg.mpr (le_trans hqh_lt.le hqδ1.le)
        have hqh_le1 : 1 - qh ≤ 1 := sub_le_self 1 ENNReal.toReal_nonneg
        have halg : q * (1 - qh) / 4 ≤ q * m ^ 2 + (1 - qh) * (1 - m) ^ 2 := by
          rcases le_total m (1 / 2) with hm | hm
          · have h1m : (1 / 4 : ℝ) ≤ (1 - m) ^ 2 :=
              (show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num) ▸ pow_le_pow_left₀ (by norm_num) (by
                have := sub_le_sub_left hm 1; rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this) 2
            calc q * (1 - qh) / 4 ≤ 1 * (1 - qh) / 4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq1.le hqh_nn) (by norm_num)
              _ = (1 - qh) * (1 / 4) := by rw [one_mul, mul_one_div]
              _ ≤ (1 - qh) * (1 - m) ^ 2 := mul_le_mul_of_nonneg_left h1m hqh_nn
              _ ≤ q * m ^ 2 + (1 - qh) * (1 - m) ^ 2 := le_add_of_nonneg_left (by positivity)
          · have hm2 : (1 / 4 : ℝ) ≤ m ^ 2 :=
              (show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num) ▸ pow_le_pow_left₀ (by norm_num) hm 2
            calc q * (1 - qh) / 4 ≤ q * 1 / 4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqh_le1 hq0.le) (by norm_num)
              _ = q * (1 / 4) := by rw [mul_one, mul_one_div]
              _ ≤ q * m ^ 2 := mul_le_mul_of_nonneg_left hm2 hq0.le
              _ ≤ q * m ^ 2 + (1 - qh) * (1 - m) ^ 2 := le_add_of_nonneg_right (by positivity)
        exact halg.trans h1
      have hcomb := hvar_lb.trans hes
      rw [hAE_vol] at hcomb
      have hlt_lhs : q * (1 - q - δ) / 4 < q * (1 - qh) / 4 :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by have := sub_lt_sub_left hqh_lt 1; rwa [sub_add_eq_sub_sub] at this) hq0) (by norm_num)
      have hlt_rhs : (k : ℝ) * (1 / (2 * h ^ 2)) * (qh - q) < (k : ℝ) * (1 / (2 * h ^ 2)) * δ :=
        mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.mpr hqh_lt) (by positivity)
      have hfin_lt := lt_trans hlt_lhs (hcomb.trans_lt hlt_rhs)
      have hrhs_eq : (k : ℝ) * (1 / (2 * h ^ 2)) * δ = q * (1 - q - δ) / 4 := by
        have hkd : (k : ℝ) * δ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') hδ_pos.ne'
        rw [hh_sq, mul_one_div, mul_comm _ δ, ← mul_div_assoc, mul_comm δ (k : ℝ),
          show 2 * (2 * (k : ℝ) * δ / (q * (1 - q - δ))) = ((k : ℝ) * δ) * (4 / (q * (1 - q - δ))) by
            rw [mul_div_assoc', mul_div_assoc', show 2 * (2 * (k : ℝ) * δ) = (k : ℝ) * δ * 4 by
              rw [show (4 : ℝ) = 2 * 2 by norm_num]; ac_rfl],
          div_mul_cancel_left₀ hkd, inv_div]
      rw [hrhs_eq] at hfin_lt; exact lt_irrefl _ hfin_lt
    have hsq := pow_le_pow_left₀ hspec_rT.1.le ((hspec_rT.2.2 rh (Real.sqrt_nonneg _)).mp hvol_ge) 2
    rw [hrh_sq] at hsq; exact sub_le_iff_le_add'.mpr hsq

private lemma tendsto_empDelta :
    Tendsto empDelta atTop (nhds 0) := by
  have heq : empDelta = fun k : ℕ => (27000000000 : ℝ) * (k : ℝ)⁻¹ :=
    funext fun k => div_eq_mul_inv _ _
  rw [heq]
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (27000000000 : ℝ)

/-! ## Section 8: Three-Region Spectral Assembly for Interior Quotas q ∈ (0, 1) -/

private lemma logPhiEps_margins {k : ℕ} (heps : empEps k ≤ 1 / 1500) {s : ℝ} (hs : 0 < s) :
    (1 / 6000 : ℝ) * min (s ^ 2) s ≤ logPhiEps k s - (1 / 2) * Real.log (M s) ∧
    (1 / 6000 : ℝ) * min (s ^ 2) s ≤ s / 12 + logPhiEps k s := by
  have hU1 := spectral_U1 hs
  have hU2 := spectral_U2 hs
  have hU3 := spectral_U3 hs
  have hprod : empEps k * (Real.log (phi s (1 / 2)) - Real.log (phi s 0)) ≤ (1 / 6000 : ℝ) * min (s ^ 2) s := by
    have h1 : empEps k * (Real.log (phi s (1 / 2)) - Real.log (phi s 0)) ≤
        (1 / 1500 : ℝ) * ((1 / 4 : ℝ) * min (s ^ 2) s) :=
      mul_le_mul heps hU3.2 hU3.1.le (by positivity)
    exact h1.trans_eq (by rw [← mul_assoc]; norm_num)
  unfold logPhiEps
  have hhalf : (1 / 3000 : ℝ) * min (s ^ 2) s - (1 / 6000 : ℝ) * min (s ^ 2) s = (1 / 6000 : ℝ) * min (s ^ 2) s := by
    rw [← sub_mul]; norm_num
  exact ⟨(hhalf ▸ sub_le_sub hU1 hprod).trans_eq (by rw [sub_right_comm]),
    (hhalf ▸ sub_le_sub hU2 hprod).trans_eq (by rw [add_sub_assoc])⟩

private lemma exists_small_Ioc_measure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Set.Ioc (0 : ℝ) 1, (ν (Set.Ioc 0 η)).toReal ≤ ε := by
  let A : ℕ → Set ℝ := fun n => Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))
  have hanti : Antitone A := fun i j hij x hx =>
    ⟨hx.1, le_trans hx.2 (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))⟩
  have hmeas : ∀ n, NullMeasurableSet (A n) ν := fun _ => measurableSet_Ioc.nullMeasurableSet
  have hinter : (⋂ n, A n) = ∅ := by
    ext x; simp only [Set.mem_iInter, A, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_forall, not_and, not_le]
    by_cases hx0 : 0 < x
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx0
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hx0⟩
  have hlim : Tendsto (fun n => ν (A n)) atTop (nhds 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top ν _⟩
    rwa [hinter, measure_empty] at h
  have hlim_r : Tendsto (fun n => (ν (A n)).toReal) atTop (nhds 0) := by
    rw [show (0 : ℝ) = (0 : ℝ≥0∞).toReal by simp]
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_r ε hε)
  refine ⟨1 / ((N : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀ (by have := Nat.cast_nonneg (α := ℝ) N; norm_num) (by positivity)⟩, ?_⟩
  have hd := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hd
  exact hd.le

private lemma cauchy_schwarz_setIntegral {ν : Measure ℝ} [IsFiniteMeasure ν] {E : Set ℝ}
    (hE : MeasurableSet E) {f : ℝ → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_nn : ∀ s ∈ E, 0 ≤ f s) (hf_bd : ∀ s ∈ E, f s ≤ C) :
    ∫ s in E, f s ∂ν ≤ Real.sqrt ((ν E).toReal) * Real.sqrt (∫ s in E, (f s) ^ 2 ∂ν) := by
  let μE : Measure ℝ := ν.restrict E
  have hC_nn : 0 ≤ max C 0 := le_max_right _ _
  have hf_int : Integrable f μE := (integrable_const (max C 0)).mono' hf_meas.aestronglyMeasurable
    ((ae_restrict_mem hE).mono fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn s hs)]
      exact le_trans (hf_bd s hs) (le_max_left _ _))
  have hf2_int : Integrable (fun s => (f s) ^ 2) μE := (integrable_const ((max C 0) ^ 2)).mono'
    (hf_meas.pow_const 2).aestronglyMeasurable
    ((ae_restrict_mem hE).mono fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hf_nn s hs) (le_trans (hf_bd s hs) (le_max_left _ _)) 2)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ s in E, (f s) ^ 2 ∂ν) - 2 * t * (∫ s in E, f s ∂ν) + (ν E).toReal := fun t => by
    have hnn : 0 ≤ ∫ s in E, (t * f s - 1) ^ 2 ∂ν := setIntegral_nonneg hE fun _ _ => sq_nonneg _
    have hrew : ∀ s : ℝ, (t * f s - 1) ^ 2 = (t ^ 2 * (f s) ^ 2 - 2 * t * f s) + 1 := fun s => by
      rw [sub_sq, mul_pow, mul_one, one_pow, mul_assoc 2]
    simp_rw [hrew] at hnn
    have hi1 : Integrable (fun s => t ^ 2 * (f s) ^ 2) μE := hf2_int.const_mul _
    have hi2 : Integrable (fun s => 2 * t * f s) μE := hf_int.const_mul _
    have hi12 : Integrable (fun s => t ^ 2 * (f s) ^ 2 - 2 * t * f s) μE := hi1.sub hi2
    rw [integral_add hi12 (integrable_const 1), integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const, Measure.real,
      Measure.restrict_apply_univ, smul_eq_mul, mul_one] at hnn
    exact hnn
  have hI2_nn : 0 ≤ ∫ s in E, (f s) ^ 2 ∂ν := setIntegral_nonneg hE fun _ _ => sq_nonneg _
  have hI1_nn : 0 ≤ ∫ s in E, f s ∂ν := setIntegral_nonneg hE hf_nn
  have hsq : (∫ s in E, f s ∂ν) ^ 2 ≤ (ν E).toReal * (∫ s in E, (f s) ^ 2 ∂ν) :=
    (sq_le_mul_of_quad_nonneg hI2_nn hquad).trans_eq (mul_comm _ _)
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hI1_nn, Real.sqrt_mul ENNReal.toReal_nonneg] at hrt

private lemma min_sq_self_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : min (s ^ 2) s = s ^ 2 :=
  min_eq_left (by simpa [sq] using mul_le_mul_of_nonneg_left hs1 hs0)

private lemma min_sq_self_ge {s : ℝ} (hs1 : 1 ≤ s) : min (s ^ 2) s = s :=
  min_eq_right (by simpa [sq] using mul_le_mul_of_nonneg_left hs1 (le_trans zero_le_one hs1))

private lemma pointwise_P1 {k : ℕ} {r rT Kq η : ℝ}
    (hKq_nn : 0 ≤ Kq) (heps : empEps k ≤ 1 / 1500)
    (hr_bd : |r ^ 2 - (k : ℝ) / 12| ≤ Kq * Real.sqrt k)
    (hγ1 : rT ^ 2 - r ^ 2 ≤ Real.sqrt k)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hk_big : 2 * (Kq + 1) / ((1 / 6000 : ℝ) * η) ≤ Real.sqrt k) :
    let Cq := (Kq + 1) ^ 2 / (4 * (1 / 6000 : ℝ))
    (∀ s > 0, Real.exp (-2 * s * r ^ 2) ≤ Real.exp Cq * Fk k rT s) ∧
    (∀ s > η, Real.exp (-2 * s * r ^ 2) ≤ Real.exp (-(1 / 2) * (1 / 6000 : ℝ) * η ^ 2 * (k : ℝ)) * Fk k rT s) := by
  have hc0 : (0 : ℝ) < 1 / 6000 := by positivity
  have hm_all : ∀ s > 0, (1 / 6000 : ℝ) * min (s ^ 2) s ≤ s / 12 + logPhiEps k s := fun _ hs => (logPhiEps_margins heps hs).2
  revert hk_big hc0 hm_all; generalize (1 / 6000 : ℝ) = c0; intro hk_big hc0 hm_all Cq
  have hexp_of_log_ge : ∀ (s A : ℝ), -A ≤ (k : ℝ) * logPhiEps k s - s * rT ^ 2 + 2 * s * r ^ 2 →
      Real.exp (-2 * s * r ^ 2) ≤ Real.exp A * Fk k rT s := fun s A hA => by
    unfold Fk; rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h := add_le_add (add_le_add hA (le_rfl : A ≤ A)) (le_rfl : -2 * s * r ^ 2 ≤ _)
    rw [neg_add_cancel, zero_add] at h
    exact h.trans_eq (by
      rw [show (-2 : ℝ) * s * r ^ 2 = -(2 * s * r ^ 2) by rw [neg_mul, neg_mul], neg_mul s (rT ^ 2),
        add_right_comm (_ + 2 * s * r ^ 2) A, add_assoc (_ - _), add_neg_cancel, add_zero,
        sub_eq_add_neg, add_comm A, add_comm (-(s * rT ^ 2))])
  have hlog_ge : ∀ s > 0,
      c0 * (k : ℝ) * min (s ^ 2) s - (Kq + 1) * s * Real.sqrt k ≤
      (k : ℝ) * logPhiEps k s - s * rT ^ 2 + 2 * s * r ^ 2 := fun s hs => by
    have hm := hm_all s hs
    have h1 := (abs_le.mp hr_bd).1
    have hrew : (k : ℝ) * logPhiEps k s - s * rT ^ 2 + 2 * s * r ^ 2 =
        (k : ℝ) * (s / 12 + logPhiEps k s) + s * (r ^ 2 - (k : ℝ) / 12) - s * (rT ^ 2 - r ^ 2) := by
      rw [mul_add, mul_sub, mul_sub,
        show (k : ℝ) * (s / 12) = s * ((k : ℝ) / 12) by rw [← mul_div_assoc, ← mul_div_assoc, mul_comm]]
      have h2r : 2 * s * r ^ 2 = s * r ^ 2 + s * r ^ 2 := by rw [two_mul, add_mul]
      rw [h2r]
      have halg : ∀ a b c d : ℝ, (a + b) + (c - a) - (d - c) = b - d + (c + c) := fun a b c d => by
        rw [add_assoc a, add_comm b (c - a), ← add_assoc a, add_sub_cancel,
          sub_sub_eq_add_sub, add_comm c b, add_assoc b c c, add_sub_right_comm]
      exact (halg _ _ _ _).symm
    rw [hrew]
    have ht1 : c0 * (k : ℝ) * min (s ^ 2) s ≤ (k : ℝ) * (s / 12 + logPhiEps k s) := by
      have h := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg k)
      rwa [← mul_assoc, mul_comm (k : ℝ) c0] at h
    have ht2 : -(Kq * Real.sqrt k) * s ≤ s * (r ^ 2 - (k : ℝ) / 12) := by
      have h := mul_le_mul_of_nonneg_left h1 hs.le
      rwa [mul_comm s (-(Kq * Real.sqrt k))] at h
    have ht3 : s * (rT ^ 2 - r ^ 2) ≤ s * Real.sqrt k := mul_le_mul_of_nonneg_left hγ1 hs.le
    have hcomb := sub_le_sub (add_le_add ht1 ht2) ht3
    have hlhs : c0 * (k : ℝ) * min (s ^ 2) s - (Kq + 1) * s * Real.sqrt k =
        c0 * (k : ℝ) * min (s ^ 2) s + -(Kq * Real.sqrt k) * s - s * Real.sqrt k := by
      rw [add_mul, one_mul, add_mul, neg_mul, show Kq * Real.sqrt k * s = Kq * s * Real.sqrt k by ac_rfl,
        sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc]
    exact hlhs ▸ hcomb
  have hsqrt_ge : 2 * (Kq + 1) / c0 ≤ Real.sqrt k :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by simpa [mul_one] using mul_le_mul_of_nonneg_left hη1 hc0.le)) hk_big
  have hksq : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  constructor
  · intro s hs
    have hexp_ge : -Cq ≤ (k : ℝ) * logPhiEps k s - s * rT ^ 2 + 2 * s * r ^ 2 := by
      refine le_trans ?_ (hlog_ge s hs)
      by_cases hs1 : s ≤ 1
      · rw [min_sq_self_le hs.le hs1]
        have hsq_nn : 0 ≤ (2 * c0 * Real.sqrt k * s - (Kq + 1)) ^ 2 := sq_nonneg _
        have hmul : (2 * c0 * Real.sqrt k * s - (Kq + 1)) ^ 2 =
            4 * c0 * (c0 * (k : ℝ) * s ^ 2 - (Kq + 1) * s * Real.sqrt k) + (Kq + 1) ^ 2 := by
          have h1 : (2 * c0 * Real.sqrt k * s - (Kq + 1)) ^ 2 =
              4 * c0 ^ 2 * (Real.sqrt k) ^ 2 * s ^ 2 - 4 * c0 * (Kq + 1) * s * Real.sqrt k + (Kq + 1) ^ 2 := by
            rw [sub_sq, mul_pow, mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
            have ht2 : 2 * (2 * c0 * Real.sqrt k * s) * (Kq + 1) = 4 * c0 * (Kq + 1) * s * Real.sqrt k := by
              rw [show 2 * (2 * c0 * Real.sqrt k * s) * (Kq + 1) = (2 * 2) * c0 * (Kq + 1) * s * Real.sqrt k by ac_rfl]; norm_num
            rw [ht2]
          rw [h1, hksq, mul_sub, sq,
            show 4 * c0 * (c0 * (k : ℝ) * s ^ 2) = 4 * (c0 * c0) * (k : ℝ) * s ^ 2 by ac_rfl,
            show 4 * c0 * ((Kq + 1) * s * Real.sqrt k) = 4 * c0 * (Kq + 1) * s * Real.sqrt k by ac_rfl]
        have hsub : -(Kq + 1) ^ 2 ≤ 4 * c0 * (c0 * (k : ℝ) * s ^ 2 - (Kq + 1) * s * Real.sqrt k) := by
          have h := sub_le_sub_right hsq_nn ((Kq + 1) ^ 2)
          rwa [zero_sub, hmul, add_sub_cancel_right] at h
        have hdiv := div_le_div_of_nonneg_right hsub (by positivity : (0 : ℝ) ≤ 4 * c0)
        rw [neg_div, mul_div_cancel_left₀ _ (by positivity : (4 : ℝ) * c0 ≠ 0)] at hdiv
        exact hdiv
      · push Not at hs1
        rw [min_sq_self_ge hs1.le]
        have hCq_nn : 0 ≤ Cq := by dsimp only [Cq]; positivity
        have h1 : Kq + 1 ≤ c0 * Real.sqrt k :=
          le_trans (le_mul_of_one_le_left (by positivity) one_le_two)
            (((div_le_iff₀ hc0).mp hsqrt_ge).trans_eq (mul_comm _ _))
        have h2 : (Kq + 1) * Real.sqrt k ≤ c0 * (k : ℝ) := by
          have h := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg k)
          rw [mul_assoc, ← sq, hksq] at h; exact h
        have h3 := mul_le_mul_of_nonneg_right h2 hs.le
        rw [mul_right_comm (Kq + 1) (Real.sqrt k) s] at h3
        exact le_trans (neg_nonpos.mpr hCq_nn) (sub_nonneg.mpr h3)
    exact hexp_of_log_ge s Cq hexp_ge
  · intro s hsη
    have hs : 0 < s := lt_trans hη0 hsη
    have h1_eta : 2 * (Kq + 1) ≤ c0 * η * Real.sqrt k :=
      ((div_le_iff₀ (by positivity : (0 : ℝ) < c0 * η)).mp hk_big).trans_eq (by ac_rfl)
    have hexp_ge : (1 / 2) * c0 * η ^ 2 * (k : ℝ) ≤
        (k : ℝ) * logPhiEps k s - s * rT ^ 2 + 2 * s * r ^ 2 := by
      refine le_trans ?_ (hlog_ge s hs)
      by_cases hs1 : s ≤ 1
      · rw [min_sq_self_le hs.le hs1]
        have hstep : (Kq + 1) * s * Real.sqrt k ≤ (1 / 2) * c0 * (k : ℝ) * s ^ 2 := by
          have h1 : 2 * (Kq + 1) ≤ c0 * s * Real.sqrt k :=
            le_trans h1_eta (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsη.le hc0.le) (Real.sqrt_nonneg k))
          have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hs.le (Real.sqrt_nonneg k))
          have h3 : c0 * s * Real.sqrt k * (s * Real.sqrt k) = c0 * (Real.sqrt k) ^ 2 * s ^ 2 := by rw [sq, sq]; ac_rfl
          rw [h3, hksq] at h2
          have h4 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [show (1 / 2 : ℝ) * (2 * (Kq + 1) * (s * Real.sqrt k)) = (1 / 2 * 2) * ((Kq + 1) * s * Real.sqrt k) by ac_rfl,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] at h4
          exact h4.trans_eq (by ac_rfl)
        have hηs : η ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hη0.le hsη.le 2
        have hbase : (1 / 2) * c0 * η ^ 2 * (k : ℝ) ≤ (1 / 2) * c0 * (k : ℝ) * s ^ 2 := by
          have h := mul_le_mul_of_nonneg_left hηs (by positivity : (0 : ℝ) ≤ (1 / 2) * c0 * (k : ℝ))
          rwa [show (1 / 2 : ℝ) * c0 * (k : ℝ) * η ^ 2 = (1 / 2) * c0 * η ^ 2 * (k : ℝ) by ac_rfl] at h
        have hsub := sub_le_sub_left hstep (c0 * (k : ℝ) * s ^ 2)
        have hhalf : c0 * (k : ℝ) * s ^ 2 - (1 / 2) * c0 * (k : ℝ) * s ^ 2 = (1 / 2) * c0 * (k : ℝ) * s ^ 2 := by
          rw [show (1 / 2 : ℝ) * c0 * (k : ℝ) * s ^ 2 = (1 / 2) * (c0 * (k : ℝ) * s ^ 2) by ac_rfl,
            ← one_sub_mul]; norm_num
        exact le_trans hbase (hhalf ▸ hsub)
      · push Not at hs1
        rw [min_sq_self_ge hs1.le]
        have h1 : 2 * (Kq + 1) ≤ c0 * Real.sqrt k :=
          ((div_le_iff₀ hc0).mp hsqrt_ge).trans_eq (mul_comm _ _)
        have hstep1 : (Kq + 1) * Real.sqrt k ≤ (1 / 2) * c0 * (k : ℝ) := by
          have h := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg k)
          rw [mul_assoc c0, ← sq, hksq] at h
          have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [show (1 / 2 : ℝ) * (2 * (Kq + 1) * Real.sqrt k) = (1 / 2 * 2) * ((Kq + 1) * Real.sqrt k) by ac_rfl,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] at h2
          exact h2.trans_eq (by ac_rfl)
        have hstep1s : (Kq + 1) * s * Real.sqrt k ≤ (1 / 2) * c0 * (k : ℝ) * s := by
          have h := mul_le_mul_of_nonneg_right hstep1 hs.le
          rwa [mul_right_comm (Kq + 1) (Real.sqrt k) s] at h
        have hη2 : η ^ 2 ≤ 1 := by simpa [sq] using mul_le_mul hη1 hη1 hη0.le zero_le_one
        have hstep2 : (1 / 2) * c0 * η ^ 2 * (k : ℝ) ≤ (1 / 2) * c0 * (k : ℝ) * s := by
          have h := mul_le_mul_of_nonneg_left (le_trans hη2 hs1.le) (by positivity : (0 : ℝ) ≤ (1 / 2) * c0 * (k : ℝ))
          rwa [show (1 / 2 : ℝ) * c0 * (k : ℝ) * η ^ 2 = (1 / 2) * c0 * η ^ 2 * (k : ℝ) by ac_rfl] at h
        have hsub := sub_le_sub_left hstep1s (c0 * (k : ℝ) * s)
        have hhalf : c0 * (k : ℝ) * s - (1 / 2) * c0 * (k : ℝ) * s = (1 / 2) * c0 * (k : ℝ) * s := by
          rw [show (1 / 2 : ℝ) * c0 * (k : ℝ) * s = (1 / 2) * (c0 * (k : ℝ) * s) by ac_rfl,
            ← one_sub_mul]; norm_num
        exact le_trans hstep2 (hhalf ▸ hsub)
    refine hexp_of_log_ge s (-(1 / 2) * c0 * η ^ 2 * (k : ℝ)) ?_
    rwa [show -(-(1 / 2) * c0 * η ^ 2 * (k : ℝ)) = (1 / 2) * c0 * η ^ 2 * (k : ℝ) by
      simp only [neg_mul, neg_neg]]

private lemma pointwise_P2_I1 {k : ℕ} (hk : 0 < k) {r rT Kq M0 : ℝ}
    (hM0 : 0 < M0) (heps : empEps k ≤ 1 / 1500)
    (hr_bd : |r ^ 2 - (k : ℝ) / 12| ≤ Kq * Real.sqrt k)
    (hγM : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ 1 / M0)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ M0 / Real.sqrt k) :
    (M s) ^ k ≤ Real.exp (1 + Kq * M0 + M0 ^ 2 / 60) * Fk k rT s := by
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hs_sqrt : s * Real.sqrt k ≤ M0 := (le_div_iff₀ hsqrt_pos).mp hs1
  have hks2 : (k : ℝ) * s ^ 2 ≤ M0 ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hs0.le hsqrt_pos.le) hs_sqrt 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), mul_comm] at hsq
  have hm1 := (logPhiEps_margins heps hs0).1
  have hU5 := (spectral_U5 hs0.le).2
  have hmin_nn : 0 ≤ min (s ^ 2) s := le_min (sq_nonneg s) hs0.le
  have hγ_term : s * (rT ^ 2 - r ^ 2) ≤ 1 := by
    have h1 : (rT ^ 2 - r ^ 2) ≤ Real.sqrt k / M0 := by
      have h := (div_le_div_iff₀ hsqrt_pos hM0).mp hγM
      rw [one_mul] at h; exact (le_div_iff₀ hM0).mpr h
    calc s * (rT ^ 2 - r ^ 2) ≤ s * (Real.sqrt k / M0) := mul_le_mul_of_nonneg_left h1 hs0.le
      _ = (s * Real.sqrt k) / M0 := (mul_div_assoc s _ M0).symm
      _ ≤ M0 / M0 := div_le_div_of_nonneg_right hs_sqrt hM0.le
      _ = 1 := div_self hM0.ne'
  have hr_up : r ^ 2 - (k : ℝ) / 12 ≤ Kq * Real.sqrt k := (abs_le.mp hr_bd).2
  have hlog_ineq : (k : ℝ) * Real.log (M s) ≤
      (1 + Kq * M0 + M0 ^ 2 / 60) + (-s * rT ^ 2 + (k : ℝ) * logPhiEps k s) := by
    have ht1 : 0 ≤ (k : ℝ) * (logPhiEps k s - (1 / 2) * Real.log (M s)) :=
      mul_nonneg (Nat.cast_nonneg k) (le_trans (by positivity) hm1)
    have ht2 : (k : ℝ) * ((1 / 2) * Real.log (M s)) ≤ (k : ℝ) * (-s / 12 + s ^ 2 / 60) :=
      mul_le_mul_of_nonneg_left hU5 (Nat.cast_nonneg k)
    have hKq_nn : 0 ≤ Kq :=
      nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) hr_bd) hsqrt_pos
    have ht3 : s * (r ^ 2 - (k : ℝ) / 12) ≤ Kq * M0 := by
      calc s * (r ^ 2 - (k : ℝ) / 12) ≤ s * (Kq * Real.sqrt k) := mul_le_mul_of_nonneg_left hr_up hs0.le
        _ = Kq * (s * Real.sqrt k) := by ac_rfl
        _ ≤ Kq * M0 := mul_le_mul_of_nonneg_left hs_sqrt hKq_nn
    have hks2_60 : (k : ℝ) * (s ^ 2 / 60) ≤ M0 ^ 2 / 60 := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hks2 (by norm_num)
    have hlog_half : (k : ℝ) * ((1 / 2) * Real.log (M s)) ≤ (k : ℝ) * logPhiEps k s := by
      rw [mul_sub] at ht1; exact sub_nonneg.mp ht1
    have hsum2 : (k : ℝ) * Real.log (M s) = (k : ℝ) * ((1 / 2) * Real.log (M s)) + (k : ℝ) * ((1 / 2) * Real.log (M s)) := by
      rw [← mul_add, ← add_mul, add_halves, one_mul]
    have hbound : (k : ℝ) * ((1 / 2) * Real.log (M s)) + s * rT ^ 2 ≤ 1 + Kq * M0 + M0 ^ 2 / 60 := by
      have ha := add_le_add (add_le_add ht2 hγ_term) ht3
      have h1 : (k : ℝ) * ((1 / 2) * Real.log (M s)) + s * (rT ^ 2 - r ^ 2) + s * (r ^ 2 - (k : ℝ) / 12) =
          (k : ℝ) * ((1 / 2) * Real.log (M s)) + s * rT ^ 2 - s * ((k : ℝ) / 12) := by
        rw [mul_sub, mul_sub, add_assoc, sub_add_sub_cancel, add_sub_assoc]
      have h2 : (k : ℝ) * (-s / 12 + s ^ 2 / 60) + 1 + Kq * M0 =
          1 + Kq * M0 + (k : ℝ) * (s ^ 2 / 60) - s * ((k : ℝ) / 12) := by
        rw [mul_add, show (k : ℝ) * (-s / 12) = -(s * ((k : ℝ) / 12)) by
          rw [neg_div, mul_neg, ← mul_div_assoc, ← mul_div_assoc, mul_comm], sub_eq_add_neg]; ac_rfl
      rw [h1, h2] at ha
      have ha' := add_le_add ha (le_rfl : s * ((k : ℝ) / 12) ≤ _)
      rw [sub_add_cancel, sub_add_cancel] at ha'
      exact le_trans ha' (add_le_add le_rfl hks2_60)
    rw [hsum2]
    have hfin := add_le_add hbound hlog_half
    have hfin2 := add_le_add hfin (le_rfl : -s * rT ^ 2 ≤ _)
    rw [show (k : ℝ) * ((1 / 2) * Real.log (M s)) + s * rT ^ 2 + (k : ℝ) * ((1 / 2) * Real.log (M s)) + -s * rT ^ 2 =
        (k : ℝ) * ((1 / 2) * Real.log (M s)) + (k : ℝ) * ((1 / 2) * Real.log (M s)) by
      rw [neg_mul, add_assoc ((k : ℝ) * ((1 / 2) * Real.log (M s)) + s * rT ^ 2),
        add_comm ((k : ℝ) * ((1 / 2) * Real.log (M s))) (-(s * rT ^ 2)),
        ← add_assoc ((k : ℝ) * ((1 / 2) * Real.log (M s)) + s * rT ^ 2),
        add_assoc ((k : ℝ) * ((1 / 2) * Real.log (M s))), add_neg_cancel, add_zero]] at hfin2
    exact hfin2.trans_eq (by ac_rfl)
  have hpow_eq : (M s) ^ k = Real.exp ((k : ℝ) * Real.log (M s)) := by
    rw [← Real.rpow_natCast (M s) k, Real.rpow_def_of_pos (M_pos s), mul_comm]
  rw [hpow_eq]; unfold Fk
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by assumption)

private lemma pointwise_P3_I2 {k : ℕ} (hk : 0 < k) {r rT M0 : ℝ}
    (hM0 : 0 < M0) (hMk : M0 ≤ Real.sqrt k) (heps : empEps k ≤ 1 / 1500)
    (hγ : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ (1 / 6000 : ℝ) * M0 / 8)
    {s : ℝ} (hs : M0 / Real.sqrt k < s) :
    Real.exp (-s * r ^ 2) * (M s) ^ ((k : ℝ) / 2) ≤
      Real.exp (-((1 / 6000 : ℝ) / 2) * M0 ^ 2) * Fk k rT s := by
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hs0 : 0 < s := lt_trans (div_pos hM0 hsqrt_pos) hs
  have hc0 : (0 : ℝ) < 1 / 6000 := by positivity
  have hm1 : (1 / 6000 : ℝ) * min (s ^ 2) s ≤ logPhiEps k s - (1 / 2) * Real.log (M s) := (logPhiEps_margins heps hs0).1
  revert hγ hc0 hm1; generalize (1 / 6000 : ℝ) = c0; intro hγ hc0 hm1
  have hksq : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  have hs_sqrt : M0 < s * Real.sqrt k := (div_lt_iff₀ hsqrt_pos).mp hs
  have hγ_bd : rT ^ 2 - r ^ 2 ≤ (c0 * M0 / 8) * Real.sqrt k := (div_le_iff₀ hsqrt_pos).mp hγ
  have hmargin : (c0 / 2) * M0 ^ 2 ≤
      (k : ℝ) * (logPhiEps k s - (1 / 2) * Real.log (M s)) - s * (rT ^ 2 - r ^ 2) := by
    have ht1 : c0 * (k : ℝ) * min (s ^ 2) s ≤ (k : ℝ) * (logPhiEps k s - (1 / 2) * Real.log (M s)) := by
      have h := mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg k)
      rwa [← mul_assoc, mul_comm (k : ℝ) c0] at h
    have ht2 : s * (rT ^ 2 - r ^ 2) ≤ (c0 * M0 / 8) * (s * Real.sqrt k) := by
      have h := mul_le_mul_of_nonneg_left hγ_bd hs0.le
      exact h.trans_eq (by ac_rfl)
    by_cases hs1 : s ≤ 1
    · rw [min_sq_self_le hs0.le hs1] at ht1
      have hks2 : M0 ^ 2 ≤ (k : ℝ) * s ^ 2 := by
        have hsq := pow_le_pow_left₀ hM0.le hs_sqrt.le 2
        rwa [mul_pow, hksq, mul_comm] at hsq
      have h1 : M0 * (s * Real.sqrt k) ≤ (k : ℝ) * s ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hs_sqrt.le (mul_nonneg hs0.le hsqrt_pos.le)
        rwa [← sq, mul_pow, hksq, mul_comm (s ^ 2) (k : ℝ)] at h
      have hstep : (c0 * M0 / 8) * (s * Real.sqrt k) ≤ (c0 / 2) * ((k : ℝ) * s ^ 2) := by
        have h := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ c0 / 8)
        rw [show (c0 / 8) * (M0 * (s * Real.sqrt k)) = (c0 * M0 / 8) * (s * Real.sqrt k) by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; ac_rfl] at h
        exact le_trans h (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hc0.le zero_lt_two (by norm_num)) (by positivity))
      have hbase := mul_le_mul_of_nonneg_left hks2 (by positivity : (0 : ℝ) ≤ c0 / 2)
      have hhalf : c0 * (k : ℝ) * s ^ 2 - (c0 / 2) * ((k : ℝ) * s ^ 2) = (c0 / 2) * ((k : ℝ) * s ^ 2) := by
        rw [mul_assoc c0, ← sub_mul, show c0 - c0 / 2 = c0 / 2 by rw [sub_eq_iff_eq_add, add_halves]]
      exact le_trans hbase (hhalf ▸ sub_le_sub ht1 (le_trans ht2 hstep))
    · push Not at hs1
      rw [min_sq_self_ge hs1.le] at ht1
      have hM2_k : M0 ^ 2 ≤ (k : ℝ) := by
        have hsq := pow_le_pow_left₀ hM0.le hMk 2; rwa [hksq] at hsq
      have h1 : M0 * Real.sqrt k ≤ (k : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hMk hsqrt_pos.le
        rwa [← sq, hksq] at h
      have hstep : (c0 * M0 / 8) * (s * Real.sqrt k) ≤ (c0 / 2) * ((k : ℝ) * s) := by
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hs0.le) (by positivity : (0 : ℝ) ≤ c0 / 8)
        rw [show (c0 / 8) * (M0 * Real.sqrt k * s) = (c0 * M0 / 8) * (s * Real.sqrt k) by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; ac_rfl] at h
        exact le_trans h (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hc0.le zero_lt_two (by norm_num)) (by positivity))
      have hbase := mul_le_mul_of_nonneg_left (le_trans hM2_k (by simpa using mul_le_mul_of_nonneg_left hs1.le (Nat.cast_nonneg k))) (by positivity : (0 : ℝ) ≤ c0 / 2)
      have hhalf : c0 * (k : ℝ) * s - (c0 / 2) * ((k : ℝ) * s) = (c0 / 2) * ((k : ℝ) * s) := by
        rw [mul_assoc c0, ← sub_mul, show c0 - c0 / 2 = c0 / 2 by rw [sub_eq_iff_eq_add, add_halves]]
      exact le_trans hbase (hhalf ▸ sub_le_sub ht1 (le_trans ht2 hstep))
  have hMpow : (M s) ^ ((k : ℝ) / 2) = Real.exp (((k : ℝ) / 2) * Real.log (M s)) := by
    rw [Real.rpow_def_of_pos (M_pos s), mul_comm]
  rw [hMpow]; unfold Fk; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h := add_le_add (add_le_add hmargin (le_rfl : -(c0 / 2) * M0 ^ 2 ≤ _)) (le_rfl : -s * r ^ 2 + ((k : ℝ) / 2) * Real.log (M s) ≤ _)
  rw [show (c0 / 2) * M0 ^ 2 + -(c0 / 2) * M0 ^ 2 = 0 by rw [neg_mul]; exact add_neg_cancel _, zero_add] at h
  refine h.trans_eq ?_
  rw [mul_sub, mul_sub, show (k : ℝ) * ((1 / 2) * Real.log (M s)) = ((k : ℝ) / 2) * Real.log (M s) by
    rw [one_div, div_eq_mul_inv]; ac_rfl, neg_mul s (r ^ 2), neg_mul s (rT ^ 2)]
  have halg : ∀ a b c d e : ℝ, a - b - (c - d) + e + (-d + b) = e + (-c + a) := fun a b c d e => by
    rw [add_right_comm _ e, sub_sub_eq_add_sub (a - b), sub_add_eq_add_sub (a - b + d) c,
      add_assoc (a - b) d, add_comm (-d) b, add_comm b (-d), ← add_assoc d (-d), add_neg_cancel,
      zero_add, sub_add_cancel, add_comm (a - c), sub_eq_add_neg, add_comm a (-c)]
  exact halg _ _ _ _ _

private lemma pointwise_P4_anti {k : ℕ} (hk : 0 < k) {r Kq M0 : ℝ}
    (hr_bd : |r ^ 2 - (k : ℝ) / 12| ≤ Kq * Real.sqrt k)
    (hM_gt : 2 * Kq / c4 < M0) (hk_gt : 2 * Kq / c4 < Real.sqrt k) :
    AntitoneOn (fun s : ℝ => Real.exp (-s * r ^ 2) / (M s) ^ ((k : ℝ) / 2)) (Set.Ici (M0 / Real.sqrt k)) := by
  have hc4_pos : 0 < c4 := by unfold c4; positivity
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hksq : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  let L : ℝ → ℝ := fun s => -s * r ^ 2 - ((k : ℝ) / 2) * Real.log (M s)
  have hdL : ∀ s : ℝ, HasDerivAt L (-r ^ 2 + ((k : ℝ) / 2) * h0 s) s := fun s => by
    dsimp only [L]; unfold h0
    have h1 : HasDerivAt (fun x : ℝ => -x * r ^ 2) (-r ^ 2) s := by
      have hid : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
      refine (hid.neg.mul_const (r ^ 2)).congr_deriv (Eq.symm ?_); norm_num
    have h2 := ((M_hasDerivAt s).log (M_pos s).ne').const_mul ((k : ℝ) / 2)
    refine (h1.sub h2).congr_deriv (Eq.symm ?_)
    rw [neg_div, mul_neg, sub_neg_eq_add]
  have hL_anti : AntitoneOn L (Set.Ici (M0 / Real.sqrt k)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s _ => (hdL s).continuousAt.continuousWithinAt)
      (fun s _ => (hdL s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hdL s).deriv]
    have hs_mem : M0 / Real.sqrt k < s := Set.mem_Ioi.mp hs
    have hKq_nn : 0 ≤ Kq := nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) hr_bd) hsqrt_pos
    have hM0_pos : 0 < M0 := lt_of_le_of_lt (by positivity) hM_gt
    have hs0 : 0 < s := lt_trans (div_pos hM0_pos hsqrt_pos) hs_mem
    have hU4 := spectral_U4 hs0
    have hr_lo : (k : ℝ) / 12 - r ^ 2 ≤ Kq * Real.sqrt k := by
      have h := neg_le_neg (abs_le.mp hr_bd).1; rwa [neg_neg, neg_sub] at h
    have hmin_gt : 2 * Kq / c4 < Real.sqrt k * min s 1 := by
      by_cases hs1 : s ≤ 1
      · rw [min_eq_left hs1]
        exact lt_trans hM_gt (by rw [mul_comm]; exact (div_lt_iff₀ hsqrt_pos).mp hs_mem)
      · push Not at hs1
        rw [min_eq_right hs1.le, mul_one]; exact hk_gt
    have h2 : Kq * Real.sqrt k < (c4 / 2) * (k : ℝ) * min s 1 := by
      have h1 : 2 * Kq < c4 * (Real.sqrt k * min s 1) :=
        ((div_lt_iff₀ hc4_pos).mp hmin_gt).trans_eq (mul_comm _ _)
      have hmul := mul_lt_mul_of_pos_right h1 hsqrt_pos
      have h2' : 2 * Kq * Real.sqrt k < c4 * (k : ℝ) * min s 1 := calc
        2 * Kq * Real.sqrt k < c4 * (Real.sqrt k * min s 1) * Real.sqrt k := hmul
        _ = c4 * (Real.sqrt k) ^ 2 * min s 1 := by rw [sq]; ac_rfl
        _ = c4 * (k : ℝ) * min s 1 := by rw [hksq]
      have h3 := mul_lt_mul_of_pos_left h2' (by norm_num : (0 : ℝ) < 1 / 2)
      rw [show (1 / 2 : ℝ) * (2 * Kq * Real.sqrt k) = (1 / 2 * 2) * (Kq * Real.sqrt k) by ac_rfl,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] at h3
      exact h3.trans_eq (by rw [one_div, div_eq_mul_inv]; ac_rfl)
    have hrew : -r ^ 2 + ((k : ℝ) / 2) * h0 s = ((k : ℝ) / 12 - r ^ 2) - ((k : ℝ) / 2) * (1 / 6 - h0 s) := by
      rw [mul_sub, div_mul_div_comm, mul_one, show (2 : ℝ) * 6 = 12 by norm_num,
        sub_sub_eq_add_sub, add_sub_right_comm ((k : ℝ) / 12 - r ^ 2), sub_sub_cancel_left]
    rw [hrew]
    have hterm : (c4 / 2) * (k : ℝ) * min s 1 ≤ ((k : ℝ) / 2) * (1 / 6 - h0 s) := by
      have h := mul_le_mul_of_nonneg_left hU4 (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
      rwa [show (k : ℝ) / 2 * (c4 * min s 1) = (c4 / 2) * (k : ℝ) * min s 1 by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl] at h
    exact sub_nonpos.mpr (le_trans hr_lo (le_trans h2.le hterm))
  intro s₁ hs₁ s₂ hs₂ h12
  have heq : ∀ s : ℝ, Real.exp (-s * r ^ 2) / (M s) ^ ((k : ℝ) / 2) = Real.exp (L s) := fun s => by
    rw [Real.rpow_def_of_pos (M_pos s), ← Real.exp_sub]; dsimp only [L]; congr 1; ac_rfl
  dsimp only
  rw [heq s₁, heq s₂]
  exact Real.exp_le_exp.mpr (hL_anti hs₁ hs₂ h12)

private lemma pointwise_P5_I1 {k : ℕ} (hk : 0 < k) {r rT M0 : ℝ}
    (hM0 : 0 < M0) (hsk_le1 : M0 / Real.sqrt k ≤ 1) (heps : empEps k ≤ 1 / 1500)
    (hγ1 : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ 1 / M0)
    (hγ2 : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ (1 / 6000 : ℝ) * M0 / 8)
    (hk_neg : -M0 * Real.sqrt k / 24 + M0 ^ 2 / 60 + 1 ≤ -((1 / 6000 : ℝ) / 8) * M0 ^ 2)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ M0 / Real.sqrt k) :
    (M (M0 / Real.sqrt k)) ^ ((k : ℝ) / 2) * Real.exp (-s * r ^ 2) ≤
      Real.exp (-((1 / 6000 : ℝ) / 8) * M0 ^ 2) * Fk k rT s := by
  have hc0 : (0 : ℝ) < 1 / 6000 := by positivity
  have hm1 : (1 / 6000 : ℝ) * min (s ^ 2) s ≤ logPhiEps k s - (1 / 2) * Real.log (M s) := (logPhiEps_margins heps hs0).1
  revert hγ2 hk_neg hc0 hm1; generalize (1 / 6000 : ℝ) = c0; intro hγ2 hk_neg hc0 hm1
  let sk : ℝ := M0 / Real.sqrt k
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hksq : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  have hs_le1 : s ≤ 1 := le_trans hs1 hsk_le1
  rw [min_sq_self_le hs0.le hs_le1] at hm1
  have hs_sqrt : s * Real.sqrt k ≤ M0 := (le_div_iff₀ hsqrt_pos).mp hs1
  have hγ_le1 : s * (rT ^ 2 - r ^ 2) ≤ 1 := by
    have h1 : rT ^ 2 - r ^ 2 ≤ Real.sqrt k / M0 := by
      have h := (div_le_div_iff₀ hsqrt_pos hM0).mp hγ1
      rw [one_mul] at h; exact (le_div_iff₀ hM0).mpr h
    calc s * (rT ^ 2 - r ^ 2) ≤ s * (Real.sqrt k / M0) := mul_le_mul_of_nonneg_left h1 hs0.le
      _ = (s * Real.sqrt k) / M0 := (mul_div_assoc s _ M0).symm
      _ ≤ M0 / M0 := div_le_div_of_nonneg_right hs_sqrt hM0.le
      _ = 1 := div_self hM0.ne'
  have hγ_le2 : s * (rT ^ 2 - r ^ 2) ≤ (c0 / 8) * M0 ^ 2 := by
    have h1 : rT ^ 2 - r ^ 2 ≤ (c0 * M0 / 8) * Real.sqrt k := (div_le_iff₀ hsqrt_pos).mp hγ2
    calc s * (rT ^ 2 - r ^ 2) ≤ s * ((c0 * M0 / 8) * Real.sqrt k) := mul_le_mul_of_nonneg_left h1 hs0.le
      _ = (c0 * M0 / 8) * (s * Real.sqrt k) := by ac_rfl
      _ ≤ (c0 * M0 / 8) * M0 := mul_le_mul_of_nonneg_left hs_sqrt (by positivity)
      _ = (c0 / 8) * M0 ^ 2 := by rw [sq, div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
  have hlog_bd : ((k : ℝ) / 2) * (Real.log (M sk) - Real.log (M s)) -
      (k : ℝ) * (logPhiEps k s - (1 / 2) * Real.log (M s)) + s * (rT ^ 2 - r ^ 2) ≤
      -(c0 / 8) * M0 ^ 2 := by
    have ht2 : c0 * (k : ℝ) * s ^ 2 ≤ (k : ℝ) * (logPhiEps k s - (1 / 2) * Real.log (M s)) := by
      have h := mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg k)
      rwa [← mul_assoc, mul_comm (k : ℝ) c0] at h
    by_cases hmid : sk / 2 ≤ s
    · have hlog_neg : Real.log (M sk) ≤ Real.log (M s) := Real.log_le_log (M_pos sk) (M_antitone hs1)
      have hterm1 : ((k : ℝ) / 2) * (Real.log (M sk) - Real.log (M s)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hlog_neg)
      have hks2 : M0 ^ 2 / 4 ≤ (k : ℝ) * s ^ 2 := by
        have h1 : M0 / 2 ≤ s * Real.sqrt k := by
          have := mul_le_mul_of_nonneg_right hmid hsqrt_pos.le
          dsimp only [sk] at this
          rwa [div_div, mul_comm (Real.sqrt k) 2, ← div_div, div_mul_cancel₀ _ hsqrt_pos.ne'] at this
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        rw [div_pow, mul_pow, hksq, mul_comm (s ^ 2)] at hsq; norm_num at hsq; exact hsq
      have hbase : (c0 / 4) * M0 ^ 2 ≤ (k : ℝ) * (logPhiEps k s - (1 / 2) * Real.log (M s)) := by
        have h := mul_le_mul_of_nonneg_left hks2 hc0.le
        rw [← mul_div_assoc, mul_div_right_comm, ← mul_assoc] at h
        exact le_trans h ht2
      have hcomb := add_le_add (sub_le_sub hterm1 hbase) hγ_le2
      exact hcomb.trans_eq (by
        rw [zero_sub, ← neg_mul, ← add_mul, show -(c0 / 4) + c0 / 8 = -(c0 / 8) by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_neg, ← mul_add,
            show -(4 : ℝ)⁻¹ + (8 : ℝ)⁻¹ = -(8 : ℝ)⁻¹ by norm_num, mul_neg]])
    · push Not at hmid
      have hU5_sk := (spectral_U5 (div_pos hM0 hsqrt_pos).le).2
      have hU5_s := (spectral_U5 hs0.le).1
      have hdiff_M : ((k : ℝ) / 2) * (Real.log (M sk) - Real.log (M s)) ≤
          -M0 * Real.sqrt k / 24 + M0 ^ 2 / 60 := by
        have h1 : (1 / 2) * Real.log (M sk) - (1 / 2) * Real.log (M s) ≤ -(sk - s) / 12 + sk ^ 2 / 60 := by
          have h := sub_le_sub hU5_sk hU5_s
          exact h.trans_eq (by
            rw [neg_div, neg_div, sub_neg_eq_add, add_right_comm (-(sk / 12)),
              neg_div, sub_div, neg_sub, sub_eq_add_neg (s / 12), add_comm (s / 12)])
        have h2 : M0 * Real.sqrt k / 2 ≤ (k : ℝ) * (sk - s) := by
          have hsub : sk / 2 ≤ sk - s := by
            have h := sub_le_sub_left hmid.le sk
            rwa [show sk - sk / 2 = sk / 2 by rw [sub_eq_iff_eq_add, add_halves]] at h
          have hmul := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg k)
          have heq : (k : ℝ) * (sk / 2) = M0 * Real.sqrt k / 2 := by
            dsimp only [sk]
            have h1 : (k : ℝ) * (M0 / Real.sqrt k / 2) = Real.sqrt k * (Real.sqrt k * (M0 / Real.sqrt k)) / 2 := by
              calc (k : ℝ) * (M0 / Real.sqrt k / 2)
                  = (Real.sqrt k) ^ 2 * (M0 / Real.sqrt k / 2) := by rw [hksq]
                _ = Real.sqrt k * (Real.sqrt k * (M0 / Real.sqrt k)) / 2 := by rw [sq, ← mul_div_assoc, mul_assoc]
            rw [h1, mul_div_cancel₀ _ hsqrt_pos.ne', mul_comm]
          rwa [heq] at hmul
        have h3 : (k : ℝ) * sk ^ 2 = M0 ^ 2 := by
          dsimp only [sk]; rw [div_pow, hksq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
        have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
        rw [show (k : ℝ) * ((1 / 2) * Real.log (M sk) - (1 / 2) * Real.log (M s)) =
            ((k : ℝ) / 2) * (Real.log (M sk) - Real.log (M s)) by
              rw [← mul_sub, ← mul_assoc, mul_one_div]] at hmul
        have hrhs : (k : ℝ) * (-(sk - s) / 12 + sk ^ 2 / 60) ≤ -M0 * Real.sqrt k / 24 + M0 ^ 2 / 60 := by
          rw [mul_add, ← mul_div_assoc (k : ℝ) (sk ^ 2) 60, h3, neg_div, mul_neg, ← mul_div_assoc]
          refine add_le_add ?_ le_rfl
          have hdiv := div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 12)
          rw [div_div, show (2 : ℝ) * 12 = 24 by norm_num] at hdiv
          have hneg := neg_le_neg hdiv
          exact hneg.trans_eq (by rw [← neg_div, ← neg_mul])
        exact le_trans hmul hrhs
      have hks2_nn : 0 ≤ (k : ℝ) * (logPhiEps k s - (1 / 2) * Real.log (M s)) :=
        le_trans (by positivity) ht2
      have hcomb := add_le_add (sub_le_sub hdiff_M hks2_nn) hγ_le1
      rw [sub_zero] at hcomb
      exact le_trans hcomb hk_neg
  have hMpow : (M sk) ^ ((k : ℝ) / 2) = Real.exp (((k : ℝ) / 2) * Real.log (M sk)) := by
    rw [Real.rpow_def_of_pos (M_pos sk), mul_comm]
  change (M sk) ^ ((k : ℝ) / 2) * Real.exp (-s * r ^ 2) ≤ _
  rw [hMpow]; unfold Fk; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h := add_le_add hlog_bd (le_rfl : (k : ℝ) * logPhiEps k s - s * rT ^ 2 ≤ _)
  have hlhs : ((k : ℝ) / 2) * (Real.log (M sk) - Real.log (M s)) -
      (k : ℝ) * (logPhiEps k s - (1 / 2) * Real.log (M s)) + s * (rT ^ 2 - r ^ 2) +
      ((k : ℝ) * logPhiEps k s - s * rT ^ 2) =
      ((k : ℝ) / 2) * Real.log (M sk) + -s * r ^ 2 := by
    rw [mul_sub, mul_sub, mul_sub, neg_mul,
      show (k : ℝ) * ((1 / 2) * Real.log (M s)) = ((k : ℝ) / 2) * Real.log (M s) by
        rw [one_div, div_eq_mul_inv]; ac_rfl]
    have halg : ∀ a b c d e : ℝ, (a - b) - (c - b) + (d - e) + (c - d) = a - e := fun a b c d e => by
      rw [sub_sub_sub_cancel_right, add_assoc (a - c), add_comm (d - e) (c - d),
        sub_add_sub_cancel c d e, sub_add_sub_cancel]
    exact halg _ _ _ _ _
  rw [hlhs] at h
  exact h.trans_eq (by rw [neg_mul s (rT ^ 2), sub_eq_add_neg, add_comm (-(s * rT ^ 2))])

private lemma two_mul_sqrt_mul_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * (Real.sqrt a * Real.sqrt b) ≤ a + b := by
  have h1 : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc 2, sub_add_eq_add_sub] at h1
  exact sub_nonneg.mp h1

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : (Real.sqrt (a + b)) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_assoc 2, add_right_comm]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)))
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt

private lemma combine_five_cross_terms {S1 S2 A1 A2 AJ2 AJ3 C1 C2 CJ2 CJ3 : ℝ}
    (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (_hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hCpos : 0 < C1 + C2)
    (hA2s : A2 = AJ2 + AJ3) (hC2s : C2 = CJ2 + CJ3)
    (hT1 : Real.sqrt S1 * A1 ≤ (1 / 10 : ℝ) * C1)
    (hT2 : Real.sqrt S2 * A2 ≤ (1 / 10 : ℝ) * C2)
    (hT3 : Real.sqrt S1 * AJ2 ≤ (1 / 10 : ℝ) * (C1 + CJ2))
    (hT4 : Real.sqrt S1 * AJ3 ≤ (1 / 10 : ℝ) * (C1 + CJ3))
    (hT5 : Real.sqrt S2 * A1 ≤ (1 / 10 : ℝ) * C1) :
    Real.sqrt (S1 + S2) * (A1 + A2) < C1 + C2 := by
  have hsqrt_add := sqrt_add_le_sqrt_add_sqrt hS1 hS2
  have hprod_le : Real.sqrt (S1 + S2) * (A1 + A2) ≤ (4 / 10 : ℝ) * C1 + (2 / 10 : ℝ) * C2 :=
    calc Real.sqrt (S1 + S2) * (A1 + A2)
        ≤ (Real.sqrt S1 + Real.sqrt S2) * (A1 + A2) := mul_le_mul_of_nonneg_right hsqrt_add (add_nonneg hA1 hA2)
      _ = Real.sqrt S1 * A1 + Real.sqrt S2 * A2 + Real.sqrt S1 * AJ2 + Real.sqrt S1 * AJ3 + Real.sqrt S2 * A1 := by
          rw [add_mul, mul_add (Real.sqrt S1), hA2s, mul_add (Real.sqrt S1) AJ2 AJ3, mul_add (Real.sqrt S2)]
          ac_rfl
      _ ≤ (1 / 10 : ℝ) * C1 + (1 / 10 : ℝ) * C2 + (1 / 10 : ℝ) * (C1 + CJ2) + (1 / 10 : ℝ) * (C1 + CJ3) + (1 / 10 : ℝ) * C1 :=
          add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5
      _ = (4 / 10 : ℝ) * C1 + (2 / 10 : ℝ) * C2 := by
          rw [hC2s, mul_add, mul_add, mul_add, mul_add,
            show (4 / 10 : ℝ) * C1 = (1 / 10) * C1 + (1 / 10) * C1 + (1 / 10) * C1 + (1 / 10) * C1 by
              rw [← add_mul, ← add_mul, ← add_mul]; norm_num,
            show (2 / 10 : ℝ) * CJ2 = (1 / 10) * CJ2 + (1 / 10) * CJ2 by rw [← add_mul]; norm_num,
            show (2 / 10 : ℝ) * CJ3 = (1 / 10) * CJ3 + (1 / 10) * CJ3 by rw [← add_mul]; norm_num]
          ac_rfl
  exact lt_of_le_of_lt hprod_le (lt_of_le_of_lt
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2 / 10 : ℝ) ≤ 4 / 10) hC2))
    (by rw [← mul_add]; exact mul_lt_of_lt_one_left hCpos (by norm_num)))

private lemma exp_setIntegral_le_of_sq_bound {ν : Measure ℝ} [IsFiniteMeasure ν]
    {E : Set ℝ} (hE : MeasurableSet E) {r C : ℝ} (hC : 0 ≤ C) {g : ℝ → ℝ}
    (hE_pos : ∀ s ∈ E, 0 ≤ s)
    (hint_A2 : IntegrableOn (fun s : ℝ => Real.exp (-2 * s * r ^ 2)) E ν)
    (hg_int : IntegrableOn g E ν)
    (hbound : ∀ s ∈ E, Real.exp (-2 * s * r ^ 2) ≤ C * g s) :
    ∫ s in E, Real.exp (-s * r ^ 2) ∂ν ≤
      Real.sqrt ((ν E).toReal) * (Real.sqrt C * Real.sqrt (∫ s in E, g s ∂ν)) := by
  have hcs := cauchy_schwarz_setIntegral (ν := ν) hE
    (by fun_prop : Measurable fun s : ℝ => Real.exp (-s * r ^ 2)) (C := 1)
    (fun _ _ => (Real.exp_pos _).le)
    (fun s hs => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hE_pos s hs)) (sq_nonneg r)))
  have hsq : ∫ s in E, (Real.exp (-s * r ^ 2)) ^ 2 ∂ν ≤ C * ∫ s in E, g s ∂ν := by
    have hrew : ∀ s : ℝ, (Real.exp (-s * r ^ 2)) ^ 2 = Real.exp (-2 * s * r ^ 2) := fun s => by
      rw [sq, ← Real.exp_add]; congr 1
      rw [← two_mul, neg_mul, mul_neg, ← mul_assoc, neg_mul (2 : ℝ), neg_mul (2 * s)]
    simp_rw [hrew]; rw [← integral_const_mul]
    exact setIntegral_mono_on hint_A2 (hg_int.const_mul C) hE hbound
  refine le_trans hcs (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul hC] at h

private lemma assembly_T1 {ν : Measure ℝ} [IsProbabilityMeasure ν] {k : ℕ}
    {r rT sk κ δs Cq : ℝ} (hκ_pos : 0 < κ) (hsk_le_δs : sk ≤ δs)
    (hκ_le1 : κ ≤ Real.exp (-Cq)) (hδs_meas : (ν (Set.Ioc 0 δs)).toReal ≤ (κ / 10) ^ 2)
    (hP1 : ∀ s > 0, Real.exp (-2 * s * r ^ 2) ≤ Real.exp Cq * Fk k rT s)
    (hint_A2 : IntegrableOn (fun s : ℝ => Real.exp (-2 * s * r ^ 2)) (Set.Ioc 0 sk) ν)
    (hFk_int : IntegrableOn (Fk k rT) (Set.Ioc 0 sk) ν)
    (hsqrt_S1 : Real.sqrt (∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν) ≤
      (Real.sqrt κ)⁻¹ * Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν)) :
    Real.sqrt (∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν) * (∫ s in Set.Ioc 0 sk, Real.exp (-s * r ^ 2) ∂ν) ≤
      (1 / 10 : ℝ) * ∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν := by
  have hA1_nn : 0 ≤ ∫ s in Set.Ioc 0 sk, Real.exp (-s * r ^ 2) ∂ν :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => (Real.exp_pos _).le
  have hC1_nn : 0 ≤ ∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hA1_le : ∫ s in Set.Ioc 0 sk, Real.exp (-s * r ^ 2) ∂ν ≤
      Real.sqrt ((ν (Set.Ioc 0 sk)).toReal) * ((Real.sqrt κ)⁻¹ * Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν)) := by
    rw [← Real.sqrt_inv]
    refine exp_setIntegral_le_of_sq_bound measurableSet_Ioc (inv_nonneg.mpr hκ_pos.le)
      (fun _ hs => hs.1.le) hint_A2 hFk_int fun s hs => ?_
    have h2 : Real.exp Cq ≤ κ⁻¹ := by
      have := inv_anti₀ hκ_pos hκ_le1; rwa [← Real.exp_neg, neg_neg] at this
    exact (hP1 s hs.1).trans (mul_le_mul_of_nonneg_right h2 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
  have hp1 : Real.sqrt ((ν (Set.Ioc 0 sk)).toReal) ≤ κ / 10 := by
    have hmono : (ν (Set.Ioc 0 sk)).toReal ≤ (ν (Set.Ioc 0 δs)).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Set.Ioc_subset_Ioc_right hsk_le_δs))
    have hrt := Real.sqrt_le_sqrt (le_trans hmono hδs_meas)
    rwa [Real.sqrt_sq (by positivity)] at hrt
  calc Real.sqrt (∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν) * (∫ s in Set.Ioc 0 sk, Real.exp (-s * r ^ 2) ∂ν)
      ≤ ((Real.sqrt κ)⁻¹ * Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν)) *
          (Real.sqrt ((ν (Set.Ioc 0 sk)).toReal) * ((Real.sqrt κ)⁻¹ * Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν))) :=
          mul_le_mul hsqrt_S1 hA1_le hA1_nn (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    _ = (Real.sqrt ((ν (Set.Ioc 0 sk)).toReal) / κ) * ∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν := by
          have hsk2 : (Real.sqrt κ) ^ 2 = κ := Real.sq_sqrt hκ_pos.le
          have hC1_2 : (Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν)) ^ 2 = ∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν :=
            Real.sq_sqrt hC1_nn
          calc ((Real.sqrt κ)⁻¹ * Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν)) *
                (Real.sqrt ((ν (Set.Ioc 0 sk)).toReal) * ((Real.sqrt κ)⁻¹ * Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν)))
              = Real.sqrt ((ν (Set.Ioc 0 sk)).toReal) * ((Real.sqrt κ) ^ 2)⁻¹ *
                  (Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν)) ^ 2 := by rw [sq, sq, mul_inv]; ac_rfl
            _ = (Real.sqrt ((ν (Set.Ioc 0 sk)).toReal) / κ) * ∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν := by
                  rw [hsk2, hC1_2]; rfl
    _ ≤ (1 / 10 : ℝ) * ∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ_pos).mpr
            (hp1.trans_eq (by rw [div_eq_mul_inv, one_div, mul_comm]))) hC1_nn

private lemma assembly_T2 {ν : Measure ℝ} [IsProbabilityMeasure ν] {k : ℕ} (hk : 0 < k)
    {r rT Kq M0 : ℝ} (hM0_pos : 0 < M0) (hM0_gt_c4 : 2 * Kq / c4 < M0)
    (hk_gt_c4 : 2 * Kq / c4 < Real.sqrt k)
    (hM0_exp : Real.exp (-((1 / 6000 : ℝ) / 8) * M0 ^ 2) ≤ 1 / 10)
    (heps : empEps k ≤ 1 / 1500) (hMk : M0 ≤ Real.sqrt k)
    (hr_bd : |r ^ 2 - (k : ℝ) / 12| ≤ Kq * Real.sqrt k)
    (hγc : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ (1 / 6000 : ℝ) * M0 / 8)
    (hFk_int : IntegrableOn (Fk k rT) (Set.Ioi (M0 / Real.sqrt k)) ν) :
    Real.sqrt (∫ s in Set.Ioi (M0 / Real.sqrt k), (M s) ^ k ∂ν) *
      (∫ s in Set.Ioi (M0 / Real.sqrt k), Real.exp (-s * r ^ 2) ∂ν) ≤
      (1 / 10 : ℝ) * ∫ s in Set.Ioi (M0 / Real.sqrt k), Fk k rT s ∂ν := by
  let sk : ℝ := M0 / Real.sqrt k
  let I2 : Set ℝ := Set.Ioi sk
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hsk_pos : 0 < sk := div_pos hM0_pos hsqrt_pos
  by_cases hp2 : ν I2 = 0
  · have hS2_0 : ∫ s in I2, (M s) ^ k ∂ν = 0 := by
      rw [Measure.restrict_eq_zero.mpr hp2, integral_zero_measure]
    change Real.sqrt (∫ s in I2, (M s) ^ k ∂ν) * _ ≤ _
    rw [hS2_0, Real.sqrt_zero, zero_mul]
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun _ _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
  · have hp2_pos : 0 < (ν I2).toReal := ENNReal.toReal_pos hp2 (measure_ne_top ν _)
    let p2 : ℝ := (ν I2).toReal
    let μ2 : Measure ℝ := (ν I2)⁻¹ • ν.restrict I2
    have hμ2_prob : IsProbabilityMeasure μ2 :=
      ⟨by simp [μ2, ENNReal.inv_mul_cancel hp2 (measure_ne_top ν _)]⟩
    have hμ2_S : ∀ᵐ s ∂μ2, s ∈ I2 := by
      rw [ae_iff]; simp only [μ2, smul_apply, smul_eq_mul, mul_eq_zero]
      right
      have hset : {a : ℝ | a ∉ I2} = I2ᶜ := rfl
      rw [hset, Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty]
    let f2 : ℝ → ℝ := fun s => Real.exp (-s * r ^ 2)
    let g2 : ℝ → ℝ := fun s => (M s) ^ ((k : ℝ) / 2)
    have hg2_sq : ∀ s : ℝ, (g2 s) ^ 2 = (M s) ^ k := fun s => by
      dsimp only [g2]
      rw [← Real.rpow_natCast ((M s) ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul (M_pos s).le,
        show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by push_cast; norm_num, Real.rpow_natCast]
    have hP4 := pointwise_P4_anti hk hr_bd hM0_gt_c4 hk_gt_c4
    let Cbd : ℝ := max 1 (1 / (M sk) ^ ((k : ℝ) / 2))
    have hassoc := @decreasing_ratio_association μ2 hμ2_prob I2 hμ2_S f2 g2
      (by fun_prop : Measurable f2) (continuous_M.rpow_const (fun s => Or.inl (M_pos s).ne')).measurable
      (fun _ _ => Real.exp_pos _) (fun s _ => Real.rpow_pos_of_pos (M_pos s) _) Cbd
      (fun s hs => le_trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (lt_trans hsk_pos hs).le) (sq_nonneg r))) (le_max_left _ _))
      (fun s hs => le_trans (Real.rpow_le_one (M_pos s).le (M_le_one (lt_trans hsk_pos hs).le) (by positivity)) (le_max_left _ _))
      (fun s hs => by
        have hanti_s : f2 s / g2 s ≤ f2 sk / g2 sk := hP4 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs.le
        have hnum : Real.exp (-sk * r ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsk_pos.le) (sq_nonneg r))
        exact le_trans hanti_s (le_trans (div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos (M_pos sk) _).le) (le_max_right _ _)))
      (fun s₁ _ s₂ _ h12 => Real.rpow_le_rpow (M_pos s₂).le (M_antitone h12) (by positivity))
      (hP4.mono Set.Ioi_subset_Ici_self)
    have hsmul_int : ∀ u : ℝ → ℝ, ∫ s, u s ∂μ2 = p2⁻¹ * ∫ s in I2, u s ∂ν := fun u => by
      simp only [μ2, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, p2]
    rw [hsmul_int f2, hsmul_int (fun s => (g2 s) ^ 2), hsmul_int (fun s => f2 s * g2 s)] at hassoc
    simp_rw [hg2_sq] at hassoc
    have hscaled : Real.sqrt (∫ s in I2, (M s) ^ k ∂ν) * (∫ s in I2, f2 s ∂ν) ≤
        Real.sqrt p2 * ∫ s in I2, f2 s * g2 s ∂ν := by
      rw [Real.sqrt_mul (inv_nonneg.mpr hp2_pos.le), Real.sqrt_inv] at hassoc
      have hmul := mul_le_mul_of_nonneg_left hassoc (mul_nonneg hp2_pos.le (Real.sqrt_nonneg p2))
      have h1 : p2 * p2⁻¹ = 1 := mul_inv_cancel₀ hp2_pos.ne'
      have h2 : Real.sqrt p2 * (Real.sqrt p2)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hp2_pos).ne'
      have hL : (p2 * Real.sqrt p2) * (p2⁻¹ * (∫ s in I2, f2 s ∂ν) * ((Real.sqrt p2)⁻¹ * Real.sqrt (∫ s in I2, (M s) ^ k ∂ν))) =
          Real.sqrt (∫ s in I2, (M s) ^ k ∂ν) * (∫ s in I2, f2 s ∂ν) := by
        calc (p2 * Real.sqrt p2) * (p2⁻¹ * (∫ s in I2, f2 s ∂ν) * ((Real.sqrt p2)⁻¹ * Real.sqrt (∫ s in I2, (M s) ^ k ∂ν)))
            = (p2 * p2⁻¹) * (Real.sqrt p2 * (Real.sqrt p2)⁻¹) * (Real.sqrt (∫ s in I2, (M s) ^ k ∂ν) * (∫ s in I2, f2 s ∂ν)) := by ac_rfl
          _ = Real.sqrt (∫ s in I2, (M s) ^ k ∂ν) * (∫ s in I2, f2 s ∂ν) := by rw [h1, h2, one_mul, one_mul]
      have hR : (p2 * Real.sqrt p2) * (p2⁻¹ * ∫ s in I2, f2 s * g2 s ∂ν) =
          Real.sqrt p2 * ∫ s in I2, f2 s * g2 s ∂ν := by
        calc (p2 * Real.sqrt p2) * (p2⁻¹ * ∫ s in I2, f2 s * g2 s ∂ν)
            = (p2 * p2⁻¹) * (Real.sqrt p2 * ∫ s in I2, f2 s * g2 s ∂ν) := by ac_rfl
          _ = Real.sqrt p2 * ∫ s in I2, f2 s * g2 s ∂ν := by rw [h1, one_mul]
      rwa [hL, hR] at hmul
    have hp2_le1 : Real.sqrt p2 ≤ 1 := by
      have hle1 : p2 ≤ 1 := by
        have h1 : ν I2 ≤ 1 := le_trans (measure_mono (Set.subset_univ _)) (by rw [measure_univ])
        have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
        simpa [p2] using h2
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle1
    have hfg_int : IntegrableOn (fun s => f2 s * g2 s) I2 ν := by
      refine (integrable_const (1 : ℝ)).mono'
        ((by fun_prop : Continuous f2).mul (continuous_M.rpow_const fun s => Or.inl (M_pos s).ne')).aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
      have hs0 : 0 < s := lt_trans hsk_pos hs
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (M_pos s) _))]
      have h1 : Real.exp (-s * r ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0.le) (sq_nonneg r))
      have h2 : (M s) ^ ((k : ℝ) / 2) ≤ 1 := Real.rpow_le_one (M_pos s).le (M_le_one hs0.le) (by positivity)
      calc Real.exp (-s * r ^ 2) * (M s) ^ ((k : ℝ) / 2) ≤ 1 * 1 :=
            mul_le_mul h1 h2 (Real.rpow_pos_of_pos (M_pos s) _).le zero_le_one
        _ = 1 := one_mul 1
    have hfg_le : ∫ s in I2, f2 s * g2 s ∂ν ≤ (1 / 10 : ℝ) * ∫ s in I2, Fk k rT s ∂ν := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hfg_int (hFk_int.const_mul (1 / 10 : ℝ)) measurableSet_Ioi fun s hs => ?_
      have h1 := pointwise_P3_I2 hk hM0_pos hMk heps hγc hs
      have h2 : Real.exp (-((1 / 6000 : ℝ) / 2) * M0 ^ 2) ≤ 1 / 10 :=
        le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg M0))) hM0_exp
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
    have hfg_nn : 0 ≤ ∫ s in I2, f2 s * g2 s ∂ν :=
      setIntegral_nonneg measurableSet_Ioi fun s _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (M_pos s) _).le
    calc Real.sqrt (∫ s in I2, (M s) ^ k ∂ν) * (∫ s in I2, f2 s ∂ν)
        ≤ Real.sqrt p2 * ∫ s in I2, f2 s * g2 s ∂ν := hscaled
      _ ≤ 1 * ∫ s in I2, f2 s * g2 s ∂ν := mul_le_mul_of_nonneg_right hp2_le1 hfg_nn
      _ = ∫ s in I2, f2 s * g2 s ∂ν := one_mul _
      _ ≤ (1 / 10 : ℝ) * ∫ s in I2, Fk k rT s ∂ν := hfg_le

private lemma assembly_cross {ν : Measure ℝ} [IsProbabilityMeasure ν] {k : ℕ}
    {E : Set ℝ} (hE : MeasurableSet E) {r rT sk κ C : ℝ} (_hκ_pos : 0 < κ) (hC : 0 ≤ C)
    (hE_pos : ∀ s ∈ E, 0 ≤ s)
    (hcoef : Real.sqrt ((ν E).toReal) * Real.sqrt C / (2 * Real.sqrt κ) ≤ 1 / 10)
    (hbound : ∀ s ∈ E, Real.exp (-2 * s * r ^ 2) ≤ C * Fk k rT s)
    (hint_A2 : IntegrableOn (fun s : ℝ => Real.exp (-2 * s * r ^ 2)) E ν)
    (hFk_int : IntegrableOn (Fk k rT) E ν)
    (hsqrt_S1 : Real.sqrt (∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν) ≤
      (Real.sqrt κ)⁻¹ * Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν)) :
    Real.sqrt (∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν) * (∫ s in E, Real.exp (-s * r ^ 2) ∂ν) ≤
      (1 / 10 : ℝ) * ((∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν) + (∫ s in E, Fk k rT s ∂ν)) := by
  have hC1_nn : 0 ≤ ∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hCE_nn : 0 ≤ ∫ s in E, Fk k rT s ∂ν :=
    setIntegral_nonneg hE fun _ _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hAE_nn : 0 ≤ ∫ s in E, Real.exp (-s * r ^ 2) ∂ν :=
    setIntegral_nonneg hE fun _ _ => (Real.exp_pos _).le
  have hAE_le := exp_setIntegral_le_of_sq_bound hE hC hE_pos hint_A2 hFk_int hbound
  have hamgm := two_mul_sqrt_mul_sqrt_le hC1_nn hCE_nn
  have h1 := mul_le_mul hsqrt_S1 hAE_le hAE_nn (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have h2 := mul_le_mul hcoef hamgm (mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by norm_num)
  refine h1.trans (le_trans (le_of_eq ?_) h2)
  rw [div_eq_mul_inv _ (2 * Real.sqrt κ), mul_inv,
    show (Real.sqrt ((ν E).toReal) * Real.sqrt C * ((2 : ℝ)⁻¹ * (Real.sqrt κ)⁻¹)) *
        (2 * (Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν) * Real.sqrt (∫ s in E, Fk k rT s ∂ν))) =
      ((2 : ℝ)⁻¹ * 2) * (((Real.sqrt κ)⁻¹ * Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν)) *
        (Real.sqrt ((ν E).toReal) * (Real.sqrt C * Real.sqrt (∫ s in E, Fk k rT s ∂ν)))) by ac_rfl,
    inv_mul_cancel₀ two_ne_zero, one_mul]

private lemma assembly_T3 {ν : Measure ℝ} [IsProbabilityMeasure ν] {k : ℕ}
    {r rT sk η κ Cq : ℝ} (hsk_pos : 0 < sk) (hκ_pos : 0 < κ)
    (hη_meas : (ν (Set.Ioc 0 η)).toReal ≤ (2 * Real.sqrt κ / (10 * Real.exp (Cq / 2))) ^ 2)
    (hP1 : ∀ s > 0, Real.exp (-2 * s * r ^ 2) ≤ Real.exp Cq * Fk k rT s)
    (hint_A2 : IntegrableOn (fun s : ℝ => Real.exp (-2 * s * r ^ 2)) (Set.Ioc sk η) ν)
    (hFk_int : IntegrableOn (Fk k rT) (Set.Ioc sk η) ν)
    (hsqrt_S1 : Real.sqrt (∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν) ≤
      (Real.sqrt κ)⁻¹ * Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν)) :
    Real.sqrt (∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν) * (∫ s in Set.Ioc sk η, Real.exp (-s * r ^ 2) ∂ν) ≤
      (1 / 10 : ℝ) * ((∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν) + (∫ s in Set.Ioc sk η, Fk k rT s ∂ν)) := by
  refine assembly_cross measurableSet_Ioc hκ_pos (Real.exp_pos Cq).le
    (fun _ hs => (lt_trans hsk_pos hs.1).le) ?_ (fun s hs => hP1 s (lt_trans hsk_pos hs.1)) hint_A2 hFk_int hsqrt_S1
  have he : Real.sqrt (Real.exp Cq) = Real.exp (Cq / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq (Real.exp _), ← Real.exp_add, add_halves]
  have hmono : (ν (Set.Ioc sk η)).toReal ≤ (ν (Set.Ioc 0 η)).toReal :=
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono fun _ hs => ⟨lt_trans hsk_pos hs.1, hs.2⟩)
  have hJ2_m : Real.sqrt ((ν (Set.Ioc sk η)).toReal) ≤ 2 * Real.sqrt κ / (10 * Real.exp (Cq / 2)) := by
    have hrt := Real.sqrt_le_sqrt (le_trans hmono hη_meas); rwa [Real.sqrt_sq (by positivity)] at hrt
  rw [he, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hden_pos : 0 < 10 * Real.exp (Cq / 2) := mul_pos (by norm_num) (Real.exp_pos _)
  have hmul := mul_le_mul_of_nonneg_right hJ2_m hden_pos.le
  rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
  calc Real.sqrt ((ν (Set.Ioc sk η)).toReal) * Real.exp (Cq / 2) * 10
      = Real.sqrt ((ν (Set.Ioc sk η)).toReal) * (10 * Real.exp (Cq / 2)) := by ac_rfl
    _ ≤ 2 * Real.sqrt κ := hmul
    _ = 1 * (2 * Real.sqrt κ) := (one_mul _).symm

private lemma assembly_T4 {ν : Measure ℝ} [IsProbabilityMeasure ν] {k : ℕ}
    {r rT sk η κ : ℝ} (hη0 : 0 < η) (hκ_pos : 0 < κ)
    (hJ3_exp : Real.exp (-(1 / 4) * (1 / 6000 : ℝ) * η ^ 2 * (k : ℝ)) / (2 * Real.sqrt κ) ≤ 1 / 10)
    (hP1_tail : ∀ s > η, Real.exp (-2 * s * r ^ 2) ≤ Real.exp (-(1 / 2) * (1 / 6000 : ℝ) * η ^ 2 * (k : ℝ)) * Fk k rT s)
    (hint_A2 : IntegrableOn (fun s : ℝ => Real.exp (-2 * s * r ^ 2)) (Set.Ioi η) ν)
    (hFk_int : IntegrableOn (Fk k rT) (Set.Ioi η) ν)
    (hsqrt_S1 : Real.sqrt (∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν) ≤
      (Real.sqrt κ)⁻¹ * Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν)) :
    Real.sqrt (∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν) * (∫ s in Set.Ioi η, Real.exp (-s * r ^ 2) ∂ν) ≤
      (1 / 10 : ℝ) * ((∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν) + (∫ s in Set.Ioi η, Fk k rT s ∂ν)) := by
  refine assembly_cross measurableSet_Ioi hκ_pos (Real.exp_pos _).le
    (fun _ hs => (lt_trans hη0 hs).le) ?_ (fun s hs => hP1_tail s hs) hint_A2 hFk_int hsqrt_S1
  have he : Real.sqrt (Real.exp (-(1 / 2) * (1 / 6000 : ℝ) * η ^ 2 * (k : ℝ))) =
      Real.exp (-(1 / 4) * (1 / 6000 : ℝ) * η ^ 2 * (k : ℝ)) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq (Real.exp _), ← Real.exp_add]
    congr 1; rw [← add_mul, ← add_mul, ← add_mul]; norm_num
  have hJ3_m : Real.sqrt ((ν (Set.Ioi η)).toReal) ≤ 1 := by
    rw [← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (le_trans (measure_mono (Set.subset_univ _)) (measure_univ (μ := ν)).le)
  rw [he]
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left (Real.exp_pos _).le hJ3_m) (by positivity)).trans hJ3_exp

private lemma assembly_T5 {ν : Measure ℝ} [IsProbabilityMeasure ν] {k : ℕ} (hk : 0 < k)
    {r rT M0 : ℝ} (hM0_pos : 0 < M0) (hsk_le1 : M0 / Real.sqrt k ≤ 1)
    (heps : empEps k ≤ 1 / 1500)
    (hγM : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ 1 / M0)
    (hγc : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ (1 / 6000 : ℝ) * M0 / 8)
    (hk_neg_P5 : -M0 * Real.sqrt k / 24 + M0 ^ 2 / 60 + 1 ≤ -((1 / 6000 : ℝ) / 8) * M0 ^ 2)
    (hM0_exp : Real.exp (-((1 / 6000 : ℝ) / 8) * M0 ^ 2) ≤ 1 / 10)
    (hint_Mk : IntegrableOn (fun s : ℝ => (M s) ^ k) (Set.Ioi (M0 / Real.sqrt k)) ν)
    (hint_A : IntegrableOn (fun s : ℝ => Real.exp (-s * r ^ 2)) (Set.Ioc 0 (M0 / Real.sqrt k)) ν)
    (hFk_int : IntegrableOn (Fk k rT) (Set.Ioc 0 (M0 / Real.sqrt k)) ν) :
    Real.sqrt (∫ s in Set.Ioi (M0 / Real.sqrt k), (M s) ^ k ∂ν) *
      (∫ s in Set.Ioc 0 (M0 / Real.sqrt k), Real.exp (-s * r ^ 2) ∂ν) ≤
      (1 / 10 : ℝ) * ∫ s in Set.Ioc 0 (M0 / Real.sqrt k), Fk k rT s ∂ν := by
  let sk : ℝ := M0 / Real.sqrt k
  have hA1_nn : 0 ≤ ∫ s in Set.Ioc 0 sk, Real.exp (-s * r ^ 2) ∂ν :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => (Real.exp_pos _).le
  have hS2_le : ∫ s in Set.Ioi sk, (M s) ^ k ∂ν ≤ (M sk) ^ k := by
    have hm := setIntegral_mono_on hint_Mk (integrableOn_const (measure_ne_top ν _))
      measurableSet_Ioi fun s hs => pow_le_pow_left₀ (M_pos s).le (M_antitone (le_of_lt hs)) k
    rw [setIntegral_const, Measure.real, smul_eq_mul] at hm
    have hle1 : (ν (Set.Ioi sk)).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (le_trans (measure_mono (Set.subset_univ (Set.Ioi sk))) (measure_univ (μ := ν)).le)
      simpa using this
    exact le_trans hm (mul_le_of_le_one_left (pow_nonneg (M_pos sk).le k) hle1)
  have hsqrt_S2 : Real.sqrt (∫ s in Set.Ioi sk, (M s) ^ k ∂ν) ≤ (M sk) ^ ((k : ℝ) / 2) := by
    have h := Real.sqrt_le_sqrt hS2_le
    have hrt : Real.sqrt ((M sk) ^ k) = (M sk) ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (M sk) k, ← Real.rpow_mul (M_pos sk).le, mul_one_div]
    rwa [hrt] at h
  have hmul_le : Real.sqrt (∫ s in Set.Ioi sk, (M s) ^ k ∂ν) * (∫ s in Set.Ioc 0 sk, Real.exp (-s * r ^ 2) ∂ν) ≤
      ∫ s in Set.Ioc 0 sk, (M sk) ^ ((k : ℝ) / 2) * Real.exp (-s * r ^ 2) ∂ν := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_right hsqrt_S2 hA1_nn
  refine le_trans hmul_le ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hint_A.const_mul _) (hFk_int.const_mul _) measurableSet_Ioc fun s hs => ?_
  have h1 := pointwise_P5_I1 hk hM0_pos hsk_le1 heps hγM hγc hk_neg_P5 hs.1 hs.2
  exact le_trans h1 (mul_le_mul_of_nonneg_right hM0_exp (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)

private lemma stat_spectral_assembly {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_Ioi : ν (Set.Ioi 0) = 1)
    {k : ℕ} (hk : 0 < k)
    {r rT Kq M0 κ η δs : ℝ}
    (hKq_pos : 0 < Kq) (hM0_pos : 0 < M0) (hκ_pos : 0 < κ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hM0_gt_c4 : 2 * Kq / c4 < M0) (hk_gt_c4 : 2 * Kq / c4 < Real.sqrt k)
    (hM0_exp : Real.exp (-((1 / 6000 : ℝ) / 8) * M0 ^ 2) ≤ 1 / 10)
    (hκ_le1 : κ ≤ Real.exp (-((Kq + 1) ^ 2 / (4 * (1 / 6000 : ℝ)))))
    (hκ_le2 : κ ≤ Real.exp (-1 - Kq * M0 - M0 ^ 2 / 60))
    (hη_meas : (ν (Set.Ioc 0 η)).toReal ≤ (2 * Real.sqrt κ / (10 * Real.exp (((Kq + 1) ^ 2 / (4 * (1 / 6000 : ℝ))) / 2))) ^ 2)
    (hδs_meas : (ν (Set.Ioc 0 δs)).toReal ≤ (κ / 10) ^ 2)
    (heps : empEps k ≤ 1 / 1500)
    (hsk_lt_η : M0 / Real.sqrt k < η) (hsk_le_δs : M0 / Real.sqrt k ≤ δs)
    (hMk : M0 ≤ Real.sqrt k)
    (hr_bd : |r ^ 2 - (k : ℝ) / 12| ≤ Kq * Real.sqrt k)
    (hγ1 : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ 1)
    (hγM : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ 1 / M0)
    (hγc : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ (1 / 6000 : ℝ) * M0 / 8)
    (hk_big_P1 : 2 * (Kq + 1) / ((1 / 6000 : ℝ) * η) ≤ Real.sqrt k)
    (hk_neg_P5 : -M0 * Real.sqrt k / 24 + M0 ^ 2 / 60 + 1 ≤ -((1 / 6000 : ℝ) / 8) * M0 ^ 2)
    (hJ3_exp : Real.exp (-(1 / 4) * (1 / 6000 : ℝ) * η ^ 2 * (k : ℝ)) / (2 * Real.sqrt κ) ≤ 1 / 10)
    (hFk_int : IntegrableOn (Fk k rT) (Set.Ioi 0) ν) :
    Real.sqrt (∫ s in Set.Ioi (0 : ℝ), (M s) ^ k ∂ν) *
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * r ^ 2) ∂ν) <
      ∫ s in Set.Ioi (0 : ℝ), Fk k rT s ∂ν := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  let sk : ℝ := M0 / Real.sqrt k
  have hsk_pos : 0 < sk := div_pos hM0_pos hsqrt_pos
  have hP1 := pointwise_P1 (r := r) (rT := rT) (Kq := Kq) (η := η) hKq_pos.le heps hr_bd
    ((div_le_iff₀ hsqrt_pos).mp hγ1 |>.trans (by norm_num)) hη0 hη1 hk_big_P1
  have hint_Mk : IntegrableOn (fun s : ℝ => (M s) ^ k) (Set.Ioi 0) ν := by
    refine (integrable_const (1 : ℝ)).mono' (continuous_M.pow k).aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (M_pos s).le k)]
      exact pow_le_one₀ (M_pos s).le (M_le_one (Set.mem_Ioi.mp hs).le)
  have hint_A : IntegrableOn (fun s : ℝ => Real.exp (-s * r ^ 2)) (Set.Ioi 0) ν := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * r ^ 2)).aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Set.mem_Ioi.mp hs).le) (sq_nonneg r))
  have hint_A2 : IntegrableOn (fun s : ℝ => Real.exp (-2 * s * r ^ 2)) (Set.Ioi 0) ν := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun s : ℝ => Real.exp (-2 * s * r ^ 2)).aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Set.mem_Ioi.mp hs).le) (sq_nonneg r))
  have hI1_sub : Set.Ioc 0 sk ⊆ Set.Ioi 0 := fun _ h => h.1
  have hI2_sub : Set.Ioi sk ⊆ Set.Ioi 0 := fun _ h => lt_trans hsk_pos h
  have hJ2_sub : Set.Ioc sk η ⊆ Set.Ioi 0 := fun _ h => lt_trans hsk_pos h.1
  have hJ3_sub : Set.Ioi η ⊆ Set.Ioi 0 := fun _ h => lt_trans hη0 h
  have hI12_union : Set.Ioc 0 sk ∪ Set.Ioi sk = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hsk_pos.le
  have hI12_disj : Disjoint (Set.Ioc 0 sk) (Set.Ioi sk) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hJ23_union : Set.Ioc sk η ∪ Set.Ioi η = Set.Ioi sk := Set.Ioc_union_Ioi_eq_Ioi hsk_lt_η.le
  have hJ23_disj : Disjoint (Set.Ioc sk η) (Set.Ioi η) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hS1_nn : 0 ≤ ∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν := setIntegral_nonneg measurableSet_Ioc fun s _ => pow_nonneg (M_pos s).le k
  have hS2_nn : 0 ≤ ∫ s in Set.Ioi sk, (M s) ^ k ∂ν := setIntegral_nonneg measurableSet_Ioi fun s _ => pow_nonneg (M_pos s).le k
  have hA1_nn : 0 ≤ ∫ s in Set.Ioc 0 sk, Real.exp (-s * r ^ 2) ∂ν := setIntegral_nonneg measurableSet_Ioc fun _ _ => (Real.exp_pos _).le
  have hA2_nn : 0 ≤ ∫ s in Set.Ioi sk, Real.exp (-s * r ^ 2) ∂ν := setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  have hC1_nn : 0 ≤ ∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν := setIntegral_nonneg measurableSet_Ioc fun _ _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hC2_nn : 0 ≤ ∫ s in Set.Ioi sk, Fk k rT s ∂ν := setIntegral_nonneg measurableSet_Ioi fun _ _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hS_split : ∫ s in Set.Ioi (0 : ℝ), (M s) ^ k ∂ν =
      (∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν) + (∫ s in Set.Ioi sk, (M s) ^ k ∂ν) := by
    rw [← hI12_union, setIntegral_union hI12_disj measurableSet_Ioi (hint_Mk.mono_set hI1_sub) (hint_Mk.mono_set hI2_sub)]
  have hA_split : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * r ^ 2) ∂ν =
      (∫ s in Set.Ioc 0 sk, Real.exp (-s * r ^ 2) ∂ν) + (∫ s in Set.Ioi sk, Real.exp (-s * r ^ 2) ∂ν) := by
    rw [← hI12_union, setIntegral_union hI12_disj measurableSet_Ioi (hint_A.mono_set hI1_sub) (hint_A.mono_set hI2_sub)]
  have hA2_split : ∫ s in Set.Ioi sk, Real.exp (-s * r ^ 2) ∂ν =
      (∫ s in Set.Ioc sk η, Real.exp (-s * r ^ 2) ∂ν) + (∫ s in Set.Ioi η, Real.exp (-s * r ^ 2) ∂ν) := by
    rw [← hJ23_union, setIntegral_union hJ23_disj measurableSet_Ioi (hint_A.mono_set hJ2_sub) (hint_A.mono_set hJ3_sub)]
  have hC_split : ∫ s in Set.Ioi (0 : ℝ), Fk k rT s ∂ν =
      (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν) + (∫ s in Set.Ioi sk, Fk k rT s ∂ν) := by
    rw [← hI12_union, setIntegral_union hI12_disj measurableSet_Ioi (hFk_int.mono_set hI1_sub) (hFk_int.mono_set hI2_sub)]
  have hC2_split : ∫ s in Set.Ioi sk, Fk k rT s ∂ν =
      (∫ s in Set.Ioc sk η, Fk k rT s ∂ν) + (∫ s in Set.Ioi η, Fk k rT s ∂ν) := by
    rw [← hJ23_union, setIntegral_union hJ23_disj measurableSet_Ioi (hFk_int.mono_set hJ2_sub) (hFk_int.mono_set hJ3_sub)]
  have hS1_le : ∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν ≤ κ⁻¹ * ∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_Mk.mono_set hI1_sub) ((hFk_int.mono_set hI1_sub).const_mul κ⁻¹)
      measurableSet_Ioc fun s hs => ?_
    have h1 := pointwise_P2_I1 hk hM0_pos heps hr_bd hγM hs.1 hs.2
    have h2 : Real.exp (1 + Kq * M0 + M0 ^ 2 / 60) ≤ κ⁻¹ := by
      have := inv_anti₀ hκ_pos hκ_le2
      rwa [← Real.exp_neg, show -(-1 - Kq * M0 - M0 ^ 2 / 60) = 1 + Kq * M0 + M0 ^ 2 / 60 by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg, neg_neg, neg_neg]] at this
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
  have hsqrt_S1 : Real.sqrt (∫ s in Set.Ioc 0 sk, (M s) ^ k ∂ν) ≤
      (Real.sqrt κ)⁻¹ * Real.sqrt (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν) := by
    have h := Real.sqrt_le_sqrt hS1_le
    rwa [Real.sqrt_mul (inv_nonneg.mpr hκ_pos.le), Real.sqrt_inv] at h
  have hT1 := assembly_T1 hκ_pos hsk_le_δs hκ_le1 hδs_meas hP1.1 (hint_A2.mono_set hI1_sub) (hFk_int.mono_set hI1_sub) hsqrt_S1
  have hT2 := assembly_T2 hk hM0_pos hM0_gt_c4 hk_gt_c4 hM0_exp heps hMk hr_bd hγc (hFk_int.mono_set hI2_sub)
  have hT3 := assembly_T3 hsk_pos hκ_pos hη_meas hP1.1 (hint_A2.mono_set hJ2_sub) (hFk_int.mono_set hJ2_sub) hsqrt_S1
  have hT4 := assembly_T4 hη0 hκ_pos hJ3_exp hP1.2 (hint_A2.mono_set hJ3_sub) (hFk_int.mono_set hJ3_sub) hsqrt_S1
  have hT5 := assembly_T5 hk hM0_pos (le_trans hsk_lt_η.le hη1) heps hγM hγc hk_neg_P5 hM0_exp
    (hint_Mk.mono_set hI2_sub) (hint_A.mono_set hI1_sub) (hFk_int.mono_set hI1_sub)
  have hC_pos : 0 < (∫ s in Set.Ioc 0 sk, Fk k rT s ∂ν) + (∫ s in Set.Ioi sk, Fk k rT s ∂ν) := by
    rw [← hC_split]
    by_contra hle; push Not at hle
    have hnn : (0 : ℝ → ℝ) ≤ᵐ[ν.restrict (Set.Ioi 0)] Fk k rT :=
      ae_of_all _ fun s => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have h0 : ∫ s in Set.Ioi (0 : ℝ), Fk k rT s ∂ν = 0 :=
      le_antisymm hle (setIntegral_nonneg measurableSet_Ioi fun s _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hFk_int).mp h0
    have hmeas0 : (ν.restrict (Set.Ioi (0 : ℝ))) Set.univ = 0 := by
      have hsub : (Set.univ : Set ℝ) ⊆ {s : ℝ | ¬ Fk k rT s = 0} :=
        fun s _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
      exact measure_mono_null hsub (ae_iff.mp hae0)
    rw [Measure.restrict_apply_univ, hν_Ioi] at hmeas0
    exact one_ne_zero hmeas0
  rw [hS_split, hA_split, hC_split]
  exact combine_five_cross_terms hS1_nn hS2_nn hA1_nn hA2_nn hC1_nn hC2_nn hC_pos
    hA2_split hC2_split hT1 hT2 hT3 hT4 hT5

/-- Theorem (High-dimensional dominance for interior quotas q ∈ (0, 1)):
For any admissible primitives and any fixed q ∈ (0, 1), there exists k₀ ≥ 1 such that for all
k ≥ k₀, √(varStat k τ) * τ(anecRadius k (cubeCenter k) q) < statQuantile k τ q. -/
theorem stat_strictly_dominates_q_lt_one {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      Real.sqrt (varStat k τ) * τ (anecRadius k (cubeCenter k) q) < statQuantile k τ q := by
  obtain ⟨ν, hν_prob, hν0, hrep⟩ := schoenberg_representation hτ
  have hν_Ioi : ν (Set.Ioi 0) = 1 := by
    have hc : Set.Ioi (0 : ℝ) = (Set.Iic 0)ᶜ := Set.compl_Iic.symm
    rw [hc, prob_compl_eq_one_sub measurableSet_Iic, hν0, tsub_zero]
  let c0 : ℝ := 1 / 6000
  have hc0_pos : 0 < c0 := by norm_num [c0]
  have hc4_pos : 0 < c4 := by unfold c4; positivity
  let Kq : ℝ := max (Real.sqrt (1 / (90 * q))) (Real.sqrt (1 / (90 * (1 - q))))
  have hKq_pos : 0 < Kq := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (le_max_left _ _)
  let M0 : ℝ := max 1 (max (2 * Kq / c4 + 1) (Real.sqrt (8 * Real.log 10 / c0) + 1))
  have hM0_ge1 : 1 ≤ M0 := le_max_left _ _
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one hM0_ge1
  have hM0_gt_c4 : 2 * Kq / c4 < M0 := lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hM0_exp : Real.exp (-(c0 / 8) * M0 ^ 2) ≤ 1 / 10 := by
    have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have h1 : Real.sqrt (8 * Real.log 10 / c0) ≤ M0 :=
      le_trans (le_add_of_nonneg_right zero_le_one) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : 8 * Real.log 10 / c0 ≤ M0 ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h3 : Real.log 10 ≤ (c0 / 8) * M0 ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ c0 / 8)
      have hlhs : (c0 / 8) * (8 * Real.log 10 / c0) = Real.log 10 := by
        have hnum : c0 * (8 * Real.log 10) = 8 * c0 * Real.log 10 := by ac_rfl
        rw [div_mul_div_comm, hnum, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hc0_pos.ne')]
      rwa [hlhs] at hmul
    calc Real.exp (-(c0 / 8) * M0 ^ 2) ≤ Real.exp (-Real.log 10) :=
          Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg h3)
      _ = 1 / 10 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  let Cq : ℝ := (Kq + 1) ^ 2 / (4 * c0)
  let κ : ℝ := min (Real.exp (-Cq)) (Real.exp (-1 - Kq * M0 - M0 ^ 2 / 60))
  have hκ_pos : 0 < κ := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hκ_le1 : κ ≤ Real.exp (-Cq) := min_le_left _ _
  have hκ_le2 : κ ≤ Real.exp (-1 - Kq * M0 - M0 ^ 2 / 60) := min_le_right _ _
  obtain ⟨η, ⟨hη0, hη1⟩, hη_meas⟩ := exists_small_Ioc_measure (ν := ν)
    (ε := (2 * Real.sqrt κ / (10 * Real.exp (Cq / 2))) ^ 2) (by positivity)
  obtain ⟨δs, ⟨hδs0, _⟩, hδs_meas⟩ := exists_small_Ioc_measure (ν := ν)
    (ε := (κ / 10) ^ 2) (by positivity)
  let γ_target : ℝ := min 1 (min (1 / M0) (c0 * M0 / 8))
  have hγt_pos : 0 < γ_target := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  let δ_target : ℝ := min ((1 - q) / 2) (γ_target ^ 2 * (q * (1 - q)) / 4)
  have hδt_pos : 0 < δ_target := lt_min (by positivity) (by positivity)
  obtain ⟨N_δ, hN_δ⟩ := Metric.tendsto_atTop.mp tendsto_empDelta δ_target hδt_pos
  let S_req : ℝ := max (max M0 (2 * Kq / c4 + 1))
    (max (2 * (Kq + 1) / (c0 * η)) (max (M0 / η + 1) (max (M0 / δs + 1)
      (24 * (M0 ^ 2 / 60 + 1 + (c0 / 8) * M0 ^ 2) / M0 + 1))))
  let K_exp : ℝ := 4 * max 0 (Real.log (5 / Real.sqrt κ)) / (c0 * η ^ 2)
  let k₀ : ℕ := max 1 (max N_δ (max (⌈S_req ^ 2⌉₊ + 1) (⌈K_exp⌉₊ + 1)))
  refine ⟨k₀, le_max_left _ _, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos_nat : 0 < k := hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hksq : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  have hS_req_nn : 0 ≤ S_req := le_trans hM0_pos.le (le_trans (le_max_left _ _) (le_max_left _ _))
  have hsqrt_ge_S : S_req ≤ Real.sqrt k := by
    have h1 : S_req ^ 2 ≤ (k : ℝ) := by
      have hc : S_req ^ 2 ≤ (⌈S_req ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have hk' : ⌈S_req ^ 2⌉₊ ≤ k :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
      exact le_trans hc (by exact_mod_cast hk')
    rw [← Real.sqrt_sq hS_req_nn]; exact Real.sqrt_le_sqrt h1
  have heps : empEps k ≤ 1 / 1500 := le_rfl
  have hδ_small : empDelta k < δ_target := by
    have hd := hN_δ k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
    have hnn : 0 ≤ empDelta k := by unfold empDelta; positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
  have hqδ : q + empDelta k < 1 := by
    have h3 : empDelta k < (1 - q) / 2 := lt_of_lt_of_le hδ_small (min_le_left _ _)
    have h4 : (1 - q) / 2 < 1 - q := half_lt_self (sub_pos.mpr hq1)
    exact (add_lt_add_of_le_of_lt le_rfl (lt_trans h3 h4)).trans_eq (add_sub_cancel q 1)
  let r : ℝ := anecRadius k (cubeCenter k) q
  let rT : ℝ := anecRadius k (cubeCenter k) (q + empDelta k)
  have hsk_lt_η : M0 / Real.sqrt k < η := by
    have h1 : M0 / η < Real.sqrt k := lt_of_lt_of_le (lt_add_one _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hsqrt_ge_S)))
    exact (div_lt_iff₀ hsqrt_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hη0).mp h1)
  have hsk_le_δs : M0 / Real.sqrt k ≤ δs := by
    have h1 : M0 / δs ≤ Real.sqrt k := le_trans (le_add_of_nonneg_right zero_le_one)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hsqrt_ge_S))))
    exact (div_le_iff₀ hsqrt_pos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hδs0).mp h1)
  have hr_bd : |r ^ 2 - (k : ℝ) / 12| ≤ Kq * Real.sqrt k := anecRadius_sq_chebyshev hk_pos_nat hq0 hq1
  have hδ_nn : 0 ≤ empDelta k := by unfold empDelta; positivity
  have hrT_diff := anecRadius_tilde_sq_sub_le hk_pos_nat hq0 hδ_nn hqδ
  have hγ_le : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ γ_target := by
    have hδ_le_t : empDelta k ≤ δ_target := hδ_small.le
    have h1mq : (1 - q) / 2 ≤ 1 - q - empDelta k := by
      have h := sub_le_sub_left (hδ_le_t.trans (min_le_left _ _)) (1 - q)
      rwa [show (1 - q) - (1 - q) / 2 = (1 - q) / 2 by rw [sub_eq_iff_eq_add, add_halves]] at h
    have hden_ge : q * (1 - q) / 2 ≤ q * (1 - q - empDelta k) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1mq hq0.le
    have hrat_le : 2 * empDelta k / (q * (1 - q - empDelta k)) ≤ γ_target ^ 2 := by
      have h1 : 2 * empDelta k / (q * (1 - q - empDelta k)) ≤ 2 * empDelta k / (q * (1 - q) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      refine h1.trans ?_
      rw [div_div_eq_mul_div, show (2 : ℝ) * empDelta k * 2 = 4 * empDelta k by rw [mul_comm _ 2, ← mul_assoc]; norm_num,
        div_le_iff₀ (mul_pos hq0 (sub_pos.mpr hq1))]
      have h2 := mul_le_mul_of_nonneg_left (hδ_le_t.trans (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 4)
      rwa [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at h2
    have hsqrt_le : Real.sqrt (2 * (k : ℝ) * empDelta k / (q * (1 - q - empDelta k))) ≤ Real.sqrt k * γ_target := by
      rw [show 2 * (k : ℝ) * empDelta k / (q * (1 - q - empDelta k)) =
          (k : ℝ) * (2 * empDelta k / (q * (1 - q - empDelta k))) by rw [mul_comm 2 (k : ℝ), mul_assoc, mul_div_assoc],
        Real.sqrt_mul hk_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le
      have h := Real.sqrt_le_sqrt hrat_le; rwa [Real.sqrt_sq hγt_pos.le] at h
    exact (div_le_iff₀ hsqrt_pos).mpr (hrT_diff.2.trans (hsqrt_le.trans_eq (mul_comm _ _)))
  have hγ1 : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ 1 := le_trans hγ_le (min_le_left _ _)
  have hγM : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ 1 / M0 := le_trans hγ_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hγc : (rT ^ 2 - r ^ 2) / Real.sqrt k ≤ c0 * M0 / 8 := le_trans hγ_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hk_big_P1 : 2 * (Kq + 1) / (c0 * η) ≤ Real.sqrt k :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hsqrt_ge_S)
  have hMk : M0 ≤ Real.sqrt k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hsqrt_ge_S)
  have hk_gt_c4 : 2 * Kq / c4 < Real.sqrt k :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hsqrt_ge_S))
  have hk_neg_P5 : -M0 * Real.sqrt k / 24 + M0 ^ 2 / 60 + 1 ≤ -(c0 / 8) * M0 ^ 2 := by
    have h1 : 24 * (M0 ^ 2 / 60 + 1 + (c0 / 8) * M0 ^ 2) / M0 ≤ Real.sqrt k :=
      le_trans (le_add_of_nonneg_right zero_le_one) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hsqrt_ge_S))))
    have h2 : M0 ^ 2 / 60 + 1 + (c0 / 8) * M0 ^ 2 ≤ M0 * Real.sqrt k / 24 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 24), mul_comm _ 24]
      exact ((div_le_iff₀ hM0_pos).mp h1).trans_eq (mul_comm _ _)
    have h3 := add_le_add (neg_le_neg h2) (le_rfl : M0 ^ 2 / 60 + 1 ≤ _)
    have hlhs : -(M0 * Real.sqrt k / 24) + (M0 ^ 2 / 60 + 1) = -M0 * Real.sqrt k / 24 + M0 ^ 2 / 60 + 1 := by
      rw [← neg_div, ← neg_mul, ← add_assoc]
    have hrhs : -(M0 ^ 2 / 60 + 1 + (c0 / 8) * M0 ^ 2) + (M0 ^ 2 / 60 + 1) = -(c0 / 8) * M0 ^ 2 := by
      rw [neg_mul, neg_add, add_comm (-(M0 ^ 2 / 60 + 1)), add_assoc, neg_add_cancel, add_zero]
    rwa [hlhs, hrhs] at h3
  have hJ3_exp : Real.exp (-(1 / 4) * c0 * η ^ 2 * (k : ℝ)) / (2 * Real.sqrt κ) ≤ 1 / 10 := by
    have hk_ge_exp : K_exp ≤ (k : ℝ) := by
      have hc : K_exp ≤ (⌈K_exp⌉₊ : ℝ) := Nat.le_ceil _
      have hk' : ⌈K_exp⌉₊ ≤ k :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
      exact le_trans hc (by exact_mod_cast hk')
    have hlog_le : Real.log (5 / Real.sqrt κ) ≤ (1 / 4) * c0 * η ^ 2 * (k : ℝ) := by
      have h1 : max 0 (Real.log (5 / Real.sqrt κ)) ≤ (1 / 4) * c0 * η ^ 2 * (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hk_ge_exp (by positivity : (0 : ℝ) ≤ c0 * η ^ 2 / 4)
        have hlhs : (c0 * η ^ 2 / 4) * K_exp = max 0 (Real.log (5 / Real.sqrt κ)) := by
          dsimp only [K_exp]
          have hnum : c0 * η ^ 2 * (4 * max 0 (Real.log (5 / Real.sqrt κ))) =
              (4 * (c0 * η ^ 2)) * max 0 (Real.log (5 / Real.sqrt κ)) := by ac_rfl
          rw [div_mul_div_comm, hnum, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) (by positivity))]
        rw [hlhs] at hmul
        exact hmul.trans_eq (by rw [div_eq_mul_inv, one_div]; ac_rfl)
      exact le_trans (le_max_right _ _) h1
    have hexp_le : Real.exp (-(1 / 4) * c0 * η ^ 2 * (k : ℝ)) ≤ Real.sqrt κ / 5 := by
      calc Real.exp (-(1 / 4) * c0 * η ^ 2 * (k : ℝ))
          ≤ Real.exp (-Real.log (5 / Real.sqrt κ)) := Real.exp_le_exp.mpr (by
              rw [show -(1 / 4) * c0 * η ^ 2 * (k : ℝ) = -((1 / 4) * c0 * η ^ 2 * (k : ℝ)) by
                simp only [neg_mul]]
              exact neg_le_neg hlog_le)
        _ = Real.sqrt κ / 5 := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc Real.exp (-(1 / 4) * c0 * η ^ 2 * (k : ℝ)) * 10
        ≤ (Real.sqrt κ / 5) * 10 := mul_le_mul_of_nonneg_right hexp_le (by norm_num)
      _ = 2 * Real.sqrt κ := by
          rw [div_mul_eq_mul_div, mul_div_assoc, show (10 : ℝ) / 5 = 2 by norm_num, mul_comm]
  have hStep1 := statQuantile_ge_integral_Fk hτ hrep hk_pos_nat hq0 hqδ
  rw [varStat_eq_spectral hrep, hrep r (anecRadius_spec hk_pos_nat (cubeCenter_mem k) hq0 hq1.le).1.le]
  exact lt_of_lt_of_le
    (stat_spectral_assembly hν_Ioi hk_pos_nat hKq_pos hM0_pos hκ_pos hη0 hη1 hM0_gt_c4 hk_gt_c4
      hM0_exp hκ_le1 hκ_le2 hη_meas hδs_meas heps hsk_lt_η hsk_le_δs hMk hr_bd hγ1 hγM hγc
      hk_big_P1 hk_neg_P5 hJ3_exp hStep1.1)
    hStep1.2

/-! ## Section 9: Main Resolution of FE253 -/

private lemma passageProb_dom_of_spectral_dom {μ v₀ q : ℝ} {τ : ℝ → ℝ}
    (hτ : AdmissiblePrimitives μ v₀ τ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {k : ℕ} (hk : 0 < k)
    (hdom : Real.sqrt (varStat k τ) * τ (anecRadius k (cubeCenter k) q) < statQuantile k τ q)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → (Fin k → ℝ) → ℝ) (hf : IsGaussianProcessOnCube P k μ τ f)
    (m_stat : Ω → (Fin k → ℝ) → ℝ) (hm_stat : IsCondExpVersion P k f (statIntegral k f) m_stat)
    (m_anec : (Fin k → ℝ) → Ω → (Fin k → ℝ) → ℝ)
    (hm_anec : ∀ x₀ ∈ Cube k, IsCondExpVersion P k f (fun ω => f ω x₀) (m_anec x₀)) :
    sSup ((fun x₀ => passageProb P k v₀ q (m_anec x₀)) '' Cube k) <
      passageProb P k v₀ q m_stat := by
  have hstat := passageProb_stat_eq hτ hq0 hq1 hf hm_stat
  have hne : ((fun x₀ => passageProb P k v₀ q (m_anec x₀)) '' Cube k).Nonempty :=
    ⟨passageProb P k v₀ q (m_anec (cubeCenter k)), cubeCenter k, cubeCenter_mem k, rfl⟩
  have hsup_le : sSup ((fun x₀ => passageProb P k v₀ q (m_anec x₀)) '' Cube k) ≤
      1 - stdNormalCDF ((v₀ - μ) / τ (anecRadius k (cubeCenter k) q)) :=
    csSup_le hne fun _ ⟨x₀, hx₀, hx_eq⟩ => hx_eq ▸ by
      dsimp only
      rw [passageProb_anec_eq hk hτ hq0 hq1 hf hx₀ (hm_anec x₀ hx₀)]
      exact anec_prob_le_center hk hτ hq0 hq1 hx₀
  have hσ_pos : 0 < Real.sqrt (varStat k τ) := Real.sqrt_pos.mpr (varStat_pos hτ k)
  have hτ_pos : 0 < τ (anecRadius k (cubeCenter k) q) :=
    hτ.pos _ (anecRadius_spec hk (cubeCenter_mem k) hq0 hq1).1.le
  have hlt : τ (anecRadius k (cubeCenter k) q) < statQuantile k τ q / Real.sqrt (varStat k τ) :=
    (lt_div_iff₀ hσ_pos).mpr (by rwa [mul_comm])
  have hstrict := one_sub_stdNormalCDF_div_strictMono (sub_pos.mpr hτ.statusQuo_gt_mean)
    hτ_pos (lt_trans hτ_pos hlt) hlt
  dsimp only at hstrict
  rw [div_div_eq_mul_div] at hstrict
  rw [hstat]; exact lt_of_le_of_lt hsup_le hstrict

/-- Exact resolution of FE253 for unanimous quota q = 1 (holds in every dimension k ≥ 1). -/
theorem fe253_q_eq_one {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {k : ℕ} (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → (Fin k → ℝ) → ℝ) (hf : IsGaussianProcessOnCube P k μ τ f)
    (m_stat : Ω → (Fin k → ℝ) → ℝ)
    (hm_stat : IsCondExpVersion P k f (statIntegral k f) m_stat)
    (m_anec : (Fin k → ℝ) → Ω → (Fin k → ℝ) → ℝ)
    (hm_anec : ∀ x₀ ∈ Cube k, IsCondExpVersion P k f (fun ω => f ω x₀) (m_anec x₀)) :
    sSup ((fun x₀ => passageProb P k v₀ 1 (m_anec x₀)) '' Cube k) <
      passageProb P k v₀ 1 m_stat :=
  passageProb_dom_of_spectral_dom hτ zero_lt_one le_rfl hk
    (stat_strictly_dominates_q_one hτ hk) P f hf m_stat hm_stat m_anec hm_anec

/-- Main Theorem (FE253): For every admissible choice of primitives (μ, v₀, τ) with v₀ > μ and
every fixed quota q ∈ (0, 1], there exists a finite dimension threshold k₀ ≥ 1 such that for all
k ≥ k₀, the statistic's ex ante passage probability strictly exceeds the supremum over all single
anecdote locations in [0, 1]^k. -/
theorem fe253_main {μ v₀ : ℝ} {τ : ℝ → ℝ} (hτ : AdmissiblePrimitives μ v₀ τ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (f : Ω → (Fin k → ℝ) → ℝ) (_hf : IsGaussianProcessOnCube P k μ τ f)
        (m_stat : Ω → (Fin k → ℝ) → ℝ)
        (_hm_stat : IsCondExpVersion P k f (statIntegral k f) m_stat)
        (m_anec : (Fin k → ℝ) → Ω → (Fin k → ℝ) → ℝ)
        (_hm_anec : ∀ x₀ ∈ Cube k, IsCondExpVersion P k f (fun ω => f ω x₀) (m_anec x₀)),
        sSup ((fun x₀ => passageProb P k v₀ q (m_anec x₀)) '' Cube k) <
          passageProb P k v₀ q m_stat := by
  rcases hq1.eq_or_lt with rfl | hq_lt1
  · exact ⟨1, le_rfl, fun k hk _ _ P _ f hf m_stat hm_stat m_anec hm_anec =>
      fe253_q_eq_one hτ hk P f hf m_stat hm_stat m_anec hm_anec⟩
  · obtain ⟨k₀, hk₀1, hdom⟩ := stat_strictly_dominates_q_lt_one hτ hq0 hq_lt1
    exact ⟨k₀, hk₀1, fun k hk _ _ P _ f hf m_stat hm_stat m_anec hm_anec =>
      passageProb_dom_of_spectral_dom hτ hq0 hq1 (le_trans hk₀1 hk) (hdom k hk) P f hf m_stat hm_stat m_anec hm_anec⟩

end FE253

#print axioms FE253.fe253_main


