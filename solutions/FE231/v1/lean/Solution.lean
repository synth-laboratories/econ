
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace FE231

/-- The two prescribed rank matching rules. -/
inductive Rule where
  | positive
  | negative

inductive ExAnte where
  | low
  | high

/-- Throughout, p is the low-type share, so the high-type share is 1 - p. -/
def share (p : ℝ) : ExAnte → ℝ
  | .low => p
  | .high => 1 - p

/-- Length of the intersection of the two low-rank intervals. -/
def lowLow : Rule → ℝ → ℝ
  | .positive, p => p
  | .negative, p => max (2 * p - 1) 0

/-- Joint type probabilities under the prescribed matching rule. -/
def pairMass (r : Rule) (p : ℝ) : ExAnte → ExAnte → ℝ
  | .low, .low => lowLow r p
  | .low, .high => p - lowLow r p
  | .high, .low => p - lowLow r p
  | .high, .high => 1 - 2 * p + lowLow r p

theorem lowLow_bounds (r : Rule) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 ≤ lowLow r p ∧ lowLow r p ≤ p ∧ 2 * p - 1 ≤ lowLow r p := by
  cases r with
  | positive =>
    change 0 ≤ p ∧ p ≤ p ∧ 2 * p - 1 ≤ p
    exact ⟨hp.le, le_rfl, by linarith⟩
  | negative =>
    change 0 ≤ max (2 * p - 1) 0 ∧ max (2 * p - 1) 0 ≤ p ∧
      2 * p - 1 ≤ max (2 * p - 1) 0
    exact ⟨le_max_right _ _, max_le (by linarith) hp.le, le_max_left _ _⟩

theorem pairMass_nonneg (r : Rule) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (i j : ExAnte) : 0 ≤ pairMass r p i j := by
  obtain ⟨hc, hcp, hcl⟩ := lowLow_bounds r hp hp1
  cases i <;> cases j <;> simp only [pairMass] <;> linarith

theorem pairMass_swap (r : Rule) (p : ℝ) (i j : ExAnte) :
    pairMass r p i j = pairMass r p j i := by
  cases i <;> cases j <;> rfl

theorem pairMass_marginal (r : Rule) (p : ℝ) (i : ExAnte) :
    pairMass r p i .low + pairMass r p i .high = share p i := by
  cases i <;> simp only [pairMass, share] <;> ring

/-- Mixture of two density values, event probabilities, or linear statistics. -/
def mix (q l h : ℝ) : ℝ := q * l + (1 - q) * h

theorem mix_pos {p l h : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hl : 0 < l) (hh : 0 < h) : 0 < mix p l h := by
  exact add_pos (mul_pos hp hl) (mul_pos (sub_pos.mpr hp1) hh)

/-- Joint density of the observation and a low-type partner. -/
def lowJoint (r : Rule) (p l h : ℝ) : ℝ :=
  lowLow r p * l + (p - lowLow r p) * h

/-- Posterior probability that the partner is low, given observed density values. -/
def posterior (r : Rule) (p l h : ℝ) : ℝ := lowJoint r p l h / mix p l h

theorem posterior_bounds (r : Rule) {p l h : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hz : 0 < mix p l h) :
    0 ≤ posterior r p l h ∧ posterior r p l h ≤ 1 := by
  obtain ⟨hc, hcp, hcl⟩ := lowLow_bounds r hp hp1
  have hn : 0 ≤ lowJoint r p l h :=
    add_nonneg (mul_nonneg hc hl) (mul_nonneg (sub_nonneg.mpr hcp) hh)
  have hr : 0 ≤ (p - lowLow r p) * l + (1 - 2 * p + lowLow r p) * h :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hcp) hl)
      (mul_nonneg (by linarith : 0 ≤ 1 - 2 * p + lowLow r p) hh)
  unfold posterior
  refine ⟨div_nonneg hn hz.le, (div_le_iff₀ hz).mpr ?_⟩
  rw [one_mul, ← sub_nonneg]
  rw [show mix p l h - lowJoint r p l h =
      (p - lowLow r p) * l + (1 - 2 * p + lowLow r p) * h by
    unfold mix lowJoint
    ring]
  exact hr

/-- The four conditional-independence terms of the matched joint density. -/
def jointValue (r : Rule) (p l h L H : ℝ) : ℝ :=
  pairMass r p .low .low * (l * L) +
  pairMass r p .low .high * (l * H) +
  pairMass r p .high .low * (h * L) +
  pairMass r p .high .high * (h * H)

theorem jointValue_swap (r : Rule) (p l h L H : ℝ) :
    jointValue r p l h L H = jointValue r p L H l h := by
  simp only [jointValue, pairMass]
  ring

/-- Pointwise Bayes factorization for arbitrary partner density values. -/
theorem joint_factor (r : Rule) {p l h : ℝ} (L H : ℝ) (hz : 0 < mix p l h) :
    mix p l h * mix (posterior r p l h) L H = jointValue r p l h L H := by
  have he : mix p l h * posterior r p l h = lowJoint r p l h := by
    unfold posterior
    rw [mul_comm, div_mul_cancel₀ _ hz.ne']
  calc
    mix p l h * mix (posterior r p l h) L H =
        (mix p l h * posterior r p l h) * L +
        (mix p l h - mix p l h * posterior r p l h) * H := by
          unfold mix
          ring
    _ = jointValue r p l h L H := by
          rw [he]
          simp only [mix, lowJoint, jointValue, pairMass]
          ring

theorem positive_cov {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < lowLow .positive p - p * p := by
  change 0 < p - p * p
  nlinarith [mul_pos hp (sub_pos.mpr hp1)]

theorem negative_cov {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < p * p - lowLow .negative p := by
  apply sub_pos.mpr
  change max (2 * p - 1) 0 < p * p
  have h : 0 < 1 - p := sub_pos.mpr hp1
  exact max_lt_iff.mpr ⟨by nlinarith [mul_pos h h], mul_pos hp hp⟩

theorem joint_difference (r : Rule) (p ls hs lm hm : ℝ) :
    lowJoint r p ls hs * mix p lm hm - lowJoint r p lm hm * mix p ls hs =
      (lowLow r p - p * p) * (ls * hm - lm * hs) := by
  unfold lowJoint mix
  ring

/-- The requested orientation for a statistic increasing with risk. -/
def directed : Rule → ℝ → ℝ → Prop
  | .positive, s, m => m ≤ s
  | .negative, s, m => s ≤ m

theorem pos_factor_iff {a b : ℝ} (ha : 0 < a) : 0 ≤ a * b ↔ 0 ≤ b := by
  constructor
  · intro h
    exact le_of_not_gt (fun hb => (not_lt_of_ge h) (mul_neg_of_pos_of_neg ha hb))
  · intro hb
    exact mul_nonneg ha.le hb

/-- Under either rule the requested posterior comparison reduces to the same
cross-product comparison of observed-side type densities. -/
theorem posterior_comparison (r : Rule) {p ls hs lm hm : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hs0 : 0 < mix p ls hs) (hm0 : 0 < mix p lm hm) :
    directed r (posterior r p ls hs) (posterior r p lm hm) ↔ lm * hs ≤ ls * hm := by
  cases r with
  | positive =>
    change lowJoint .positive p lm hm / mix p lm hm ≤
      lowJoint .positive p ls hs / mix p ls hs ↔ lm * hs ≤ ls * hm
    rw [div_le_div_iff₀ hm0 hs0, ← sub_nonneg, joint_difference,
      pos_factor_iff (positive_cov hp hp1), sub_nonneg]
  | negative =>
    change lowJoint .negative p ls hs / mix p ls hs ≤
      lowJoint .negative p lm hm / mix p lm hm ↔ lm * hs ≤ ls * hm
    rw [div_le_div_iff₀ hs0 hm0, ← sub_nonneg, joint_difference]
    rw [show (lowLow .negative p - p * p) * (lm * hs - ls * hm) =
        (p * p - lowLow .negative p) * (ls * hm - lm * hs) by ring]
    rw [pos_factor_iff (negative_cov hp hp1), sub_nonneg]

theorem mix_le_mix_iff {l h : ℝ} (hgap : h < l) (q₁ q₂ : ℝ) :
    mix q₁ l h ≤ mix q₂ l h ↔ q₁ ≤ q₂ := by
  rw [← sub_nonneg]
  rw [show mix q₂ l h - mix q₁ l h = (l - h) * (q₂ - q₁) by
    unfold mix
    ring]
  rw [pos_factor_iff (sub_pos.mpr hgap), sub_nonneg]

/-- In particular this applies to an integrated CDF at any threshold where
there is a strict primitive gap between the partner's type laws. -/
theorem statistic_comparison (r : Rule) {p ls hs lm hm L H : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hs0 : 0 < mix p ls hs) (hm0 : 0 < mix p lm hm) (hgap : H < L) :
    directed r (mix (posterior r p ls hs) L H) (mix (posterior r p lm hm) L H) ↔
      lm * hs ≤ ls * hm := by
  refine Iff.trans ?_ (posterior_comparison r hp hp1 hs0 hm0)
  cases r <;> exact mix_le_mix_iff hgap _ _

end FE231

end


noncomputable section

namespace FE231

open MeasureTheory

/-- A density is used on the unit interval, irrespective of its extension outside. -/
def cdf (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, f x

def integratedCDF (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, cdf f x

def traitMean (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x * f x

def IsDensity (f : ℝ → ℝ) : Prop :=
  IntegrableOn f (Set.Icc (0 : ℝ) 1) volume ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧ cdf f 1 = 1

/-- The weak increase-in-risk order in the question. -/
def Riskier (f g : ℝ → ℝ) : Prop :=
  traitMean f = traitMean g ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, integratedCDF g t ≤ integratedCDF f t

def tailOrder : Rule → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | .positive, s, m => Riskier s m
  | .negative, s, m => Riskier m s

/-- The polynomial perturbation from the proposed example. -/
def shape (z : ℝ) : ℝ := z * (1 - z)

def twist (z : ℝ) : ℝ := shape z * (1 - 2 * z)

def bump (z : ℝ) : ℝ := twist z ^ 3 * (1 - 81 * twist z ^ 2)

def delta (z : ℝ) : ℝ := 3 * twist z ^ 2 * (1 - 6 * shape z) * (1 - 135 * twist z ^ 2)

/-- An explicit primitive of the CDF gap, written as a polynomial in z(1-z). -/
def areaPoly (x : ℝ) : ℝ :=
  1 / 4 * x ^ 4 - 4 / 5 * x ^ 5 - 27 / 2 * x ^ 6 + 648 / 7 * x ^ 7 - 162 * x ^ 8

def area (z : ℝ) : ℝ := areaPoly (shape z)

/-- Parameter zero is the high type. Positive parameters give the low type
and also describe all the conditional mixtures in the example. -/
def typeDens (e z : ℝ) : ℝ := 5 / 6 + shape z + e * delta z

def cdfPoly (e z : ℝ) : ℝ :=
  5 / 6 * z + 1 / 2 * z ^ 2 - 1 / 3 * z ^ 3 + e * bump z

def riskPoly (e z : ℝ) : ℝ :=
  5 / 12 * z ^ 2 + 1 / 6 * z ^ 3 - 1 / 12 * z ^ 4 + e * area z

theorem shape_bounds {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ shape z ∧ shape z ≤ 1 / 4 := by
  unfold shape
  exact ⟨mul_nonneg hz.1 (sub_nonneg.mpr hz.2), by nlinarith [sq_nonneg (1 - 2 * z)]⟩

theorem twist_bound {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    twist z ^ 2 ≤ 1 / 108 := by
  have hu := (shape_bounds hz).1
  have h : 0 ≤ (shape z - 1 / 6) ^ 2 * (4 * shape z + 1 / 3) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hid : 1 / 108 - twist z ^ 2 =
      (shape z - 1 / 6) ^ 2 * (4 * shape z + 1 / 3) := by
    unfold twist shape
    ring
  linarith

theorem delta_bound {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |delta z| ≤ 1 / 36 := by
  obtain ⟨hu, hu1⟩ := shape_bounds hz
  have hv := twist_bound hz
  have hv0 := sq_nonneg (twist z)
  have h₁ : |1 - 6 * shape z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |1 - 135 * twist z ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₃ : |3 * twist z ^ 2| ≤ 1 / 36 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  unfold delta
  rw [abs_mul, abs_mul]
  calc
    _ ≤ 1 / 36 * 1 * 1 :=
      mul_le_mul (mul_le_mul h₃ h₁ (abs_nonneg _) (by norm_num)) h₂
        (abs_nonneg _) (by norm_num)
    _ = 1 / 36 := by ring

theorem typeDens_lower {e z : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : 1 / 3 < typeDens e z := by
  have hu := (shape_bounds hz).1
  have hd := mul_le_mul_of_nonneg_left (abs_le.mp (delta_bound hz)).1 he
  unfold typeDens
  linarith

theorem typeDens_pos {e z : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < typeDens e z :=
  lt_trans (by norm_num) (typeDens_lower he he1 hz)

theorem base_pos {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < typeDens 0 z :=
  typeDens_pos le_rfl (by norm_num) hz

/-- A nonnegative polynomial certificate for the integrated gap. -/
theorem areaPoly_certificate (x : ℝ) :
    areaPoly x = x ^ 4 *
      (1120 * (1 - 4 * x) ^ 4 + 14336 * x * (1 - 4 * x) ^ 3 +
       4032 * x ^ 2 * (1 - 4 * x) ^ 2 + 45568 * x ^ 3 * (1 - 4 * x) +
       22784 * x ^ 4) / 4480 := by
  unfold areaPoly
  ring

theorem area_nonneg {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ area z := by
  obtain ⟨hu, hu1⟩ := shape_bounds hz
  have hw : 0 ≤ 1 - 4 * shape z := by linarith
  unfold area
  rw [areaPoly_certificate]
  positivity

theorem area_pos {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : 0 < area z := by
  have hu : 0 < shape z := mul_pos hz.1 (sub_pos.mpr hz.2)
  have hu1 := (shape_bounds (z := z) ⟨hz.1.le, hz.2.le⟩).2
  have hw : 0 ≤ 1 - 4 * shape z := by linarith
  unfold area
  rw [areaPoly_certificate]
  positivity

theorem shape_deriv (z : ℝ) : HasDerivAt shape (1 - 2 * z) z := by
  have h := hasDerivAt_id' z
  unfold shape
  convert h.mul ((hasDerivAt_const z (1 : ℝ)).sub h) using 1
  simp only [Pi.sub_apply]
  ring

theorem twist_deriv (z : ℝ) : HasDerivAt twist (1 - 6 * shape z) z := by
  have h := hasDerivAt_id' z
  unfold twist
  convert (shape_deriv z).mul ((hasDerivAt_const z (1 : ℝ)).sub
    (h.const_mul (2 : ℝ))) using 1
  simp only [Pi.sub_apply]
  unfold shape
  ring

theorem bump_deriv (z : ℝ) : HasDerivAt bump (delta z) z := by
  have h := twist_deriv z
  unfold bump delta
  convert (h.pow 3).mul ((hasDerivAt_const z (1 : ℝ)).sub
    ((h.pow 2).const_mul (81 : ℝ))) using 1
  simp only [Pi.sub_apply, Pi.pow_apply]
  ring

theorem areaPoly_deriv (x : ℝ) : HasDerivAt areaPoly
    (x ^ 3 * (1 - 4 * x) * (1 - 81 * x ^ 2 * (1 - 4 * x))) x := by
  have h := hasDerivAt_id' x
  have h₄ := (h.pow 4).const_mul (1 / 4 : ℝ)
  have h₅ := (h.pow 5).const_mul (4 / 5 : ℝ)
  have h₆ := (h.pow 6).const_mul (27 / 2 : ℝ)
  have h₇ := (h.pow 7).const_mul (648 / 7 : ℝ)
  have h₈ := (h.pow 8).const_mul (162 : ℝ)
  unfold areaPoly
  convert (((h₄.sub h₅).sub h₆).add h₇).sub h₈ using 1 <;> ring

theorem area_deriv (z : ℝ) : HasDerivAt area (bump z) z := by
  have hid : bump z =
      (shape z ^ 3 * (1 - 4 * shape z) * (1 - 81 * shape z ^ 2 * (1 - 4 * shape z))) *
        (1 - 2 * z) := by
    unfold bump twist shape
    ring
  rw [hid]
  exact (areaPoly_deriv (shape z)).comp z (shape_deriv z)

theorem cdfPoly_deriv (e z : ℝ) : HasDerivAt (cdfPoly e) (typeDens e z) z := by
  have h := hasDerivAt_id' z
  have h₁ := h.const_mul (5 / 6 : ℝ)
  have h₂ := (h.pow 2).const_mul (1 / 2 : ℝ)
  have h₃ := (h.pow 3).const_mul (1 / 3 : ℝ)
  unfold cdfPoly typeDens shape
  convert ((h₁.add h₂).sub h₃).add ((bump_deriv z).const_mul e) using 1 <;> ring

theorem riskPoly_deriv (e z : ℝ) : HasDerivAt (riskPoly e) (cdfPoly e z) z := by
  have h := hasDerivAt_id' z
  have h₂ := (h.pow 2).const_mul (5 / 12 : ℝ)
  have h₃ := (h.pow 3).const_mul (1 / 6 : ℝ)
  have h₄ := (h.pow 4).const_mul (1 / 12 : ℝ)
  unfold riskPoly cdfPoly
  convert ((h₂.add h₃).sub h₄).add ((area_deriv z).const_mul e) using 1 <;> ring

theorem continuous_typeDens (e : ℝ) : Continuous (typeDens e) := by
  unfold typeDens delta twist shape
  fun_prop

theorem continuous_cdfPoly (e : ℝ) : Continuous (cdfPoly e) :=
  continuous_iff_continuousAt.mpr fun z => (cdfPoly_deriv e z).continuousAt

theorem cdf_model (e : ℝ) : cdf (typeDens e) = cdfPoly e := by
  funext t
  have h : (∫ x in (0 : ℝ)..t, typeDens e x) = cdfPoly e t - cdfPoly e 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => cdfPoly_deriv e x)
      ((continuous_typeDens e).intervalIntegrable 0 t)
  have h₀ : cdfPoly e 0 = 0 := by norm_num [cdfPoly, bump, twist, shape]
  unfold cdf
  rw [h, h₀, sub_zero]

theorem integrated_model (e : ℝ) : integratedCDF (typeDens e) = riskPoly e := by
  funext t
  have h : (∫ x in (0 : ℝ)..t, cdfPoly e x) = riskPoly e t - riskPoly e 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => riskPoly_deriv e x)
      ((continuous_cdfPoly e).intervalIntegrable 0 t)
  have h₀ : riskPoly e 0 = 0 := by norm_num [riskPoly, area, areaPoly, shape]
  unfold integratedCDF
  rw [cdf_model, h, h₀, sub_zero]

theorem model_mean (e : ℝ) : traitMean (typeDens e) = 1 / 2 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t => t * cdfPoly e t - riskPoly e t)
      (x * typeDens e x) x := by
    intro x
    convert ((hasDerivAt_id' x).mul (cdfPoly_deriv e x)).sub
      (riskPoly_deriv e x) using 1 <;> ring
  have hc : Continuous (fun x => x * typeDens e x) :=
    continuous_id.mul (continuous_typeDens e)
  have h : (∫ x in (0 : ℝ)..1, x * typeDens e x) =
      (1 * cdfPoly e 1 - riskPoly e 1) - (0 * cdfPoly e 0 - riskPoly e 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable 0 1)
  unfold traitMean
  rw [h]
  norm_num [cdfPoly, riskPoly, bump, twist, area, areaPoly, shape]

theorem typeDens_valid {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) :
    IsDensity (typeDens e) := by
  refine ⟨(continuous_typeDens e).integrableOn_Icc, ?_, ?_⟩
  · intro z hz
    exact (typeDens_pos he he1 hz).le
  · rw [cdf_model]
    norm_num [cdfPoly, bump, twist, shape]

theorem model_strict_gap {e t : ℝ} (he : 0 < e) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    integratedCDF (typeDens 0) t < integratedCDF (typeDens e) t := by
  rw [integrated_model, integrated_model]
  unfold riskPoly
  linarith [mul_pos he (area_pos ht)]

/-- The risk order on this entire family is exactly the parameter order. -/
theorem model_risk_iff (e d : ℝ) : Riskier (typeDens e) (typeDens d) ↔ d ≤ e := by
  constructor
  · rintro ⟨_, h⟩
    have ht := h (1 / 2) (by constructor <;> norm_num)
    rw [integrated_model, integrated_model] at ht
    unfold riskPoly at ht
    have ha : 0 < area (1 / 2) := area_pos (by constructor <;> norm_num)
    exact le_of_not_gt (fun hn => by linarith [mul_lt_mul_of_pos_right hn ha])
  · intro h
    refine ⟨by rw [model_mean, model_mean], ?_⟩
    intro t ht
    rw [integrated_model, integrated_model]
    unfold riskPoly
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (area_nonneg ht))

/-- A side of the market specifies one trait density for each ex-ante type. -/
abbrev Side := ExAnte → ℝ → ℝ

def family (e : ℝ) : Side
  | .low => typeDens e
  | .high => typeDens 0

def obsDens (p : ℝ) (g : Side) (z : ℝ) : ℝ := mix p (g .low z) (g .high z)

def postLow (r : Rule) (p : ℝ) (g : Side) (z : ℝ) : ℝ :=
  posterior r p (g .low z) (g .high z)

/-- The observed individual's side is g and the partner's side is f. -/
def condDens (r : Rule) (p : ℝ) (g f : Side) (z w : ℝ) : ℝ :=
  mix (postLow r p g z) (f .low w) (f .high w)

def jointDens (r : Rule) (p : ℝ) (g f : Side) (z w : ℝ) : ℝ :=
  jointValue r p (g .low z) (g .high z) (f .low w) (f .high w)

theorem jointDens_swap (r : Rule) (p : ℝ) (g f : Side) (z w : ℝ) :
    jointDens r p g f z w = jointDens r p f g w z :=
  jointValue_swap r p _ _ _ _

theorem condDens_factor (r : Rule) {p : ℝ} (g f : Side) {z : ℝ}
    (hz : 0 < obsDens p g z) (w : ℝ) :
    obsDens p g z * condDens r p g f z w = jointDens r p g f z w :=
  joint_factor r (f .low w) (f .high w) hz

theorem obsDens_model_pos {p e z : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < obsDens p (family e) z :=
  mix_pos hp hp1 (typeDens_pos he he1 hz) (base_pos hz)

theorem condDens_model (r : Rule) (p e z : ℝ) :
    condDens r p (family e) (family e) z = typeDens (postLow r p (family e) z * e) := by
  funext w
  change mix (postLow r p (family e) z) (typeDens e w) (typeDens 0 w) = _
  unfold mix typeDens
  ring

theorem condDens_model_valid (r : Rule) {p e z : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    IsDensity (condDens r p (family e) (family e) z) := by
  have hq : 0 ≤ postLow r p (family e) z ∧ postLow r p (family e) z ≤ 1 :=
    posterior_bounds r hp hp1 (typeDens_pos he he1 hz).le (base_pos hz).le
      (obsDens_model_pos hp hp1 he he1 hz)
  rw [condDens_model]
  refine typeDens_valid (mul_nonneg hq.1 he) ?_
  exact (mul_le_mul_of_nonneg_right hq.2 he).trans (by simpa only [one_mul] using he1)

def score (e z : ℝ) : ℝ := typeDens e z / typeDens 0 z

theorem scale_iff {e : ℝ} (he : 0 < e) (x y : ℝ) : x * e ≤ y * e ↔ x ≤ y := by
  rw [← sub_nonneg, ← sub_mul, mul_comm (y - x), pos_factor_iff he, sub_nonneg]

/-- This reduction uses the full integrated-CDF order on the conditional
laws, including equal means and every threshold. -/
theorem conditional_comparison (r : Rule) {p e s m : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (he : 0 < e) (he1 : e ≤ 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    tailOrder r (condDens r p (family e) (family e) s)
      (condDens r p (family e) (family e) m) ↔ score e m ≤ score e s := by
  have ht : directed r (postLow r p (family e) s) (postLow r p (family e) m) ↔
      typeDens e m * typeDens 0 s ≤ typeDens e s * typeDens 0 m :=
    posterior_comparison r hp hp1
      (mix_pos hp hp1 (typeDens_pos he.le he1 hs) (base_pos hs))
      (mix_pos hp hp1 (typeDens_pos he.le he1 hm) (base_pos hm))
  rw [condDens_model, condDens_model]
  unfold score
  rw [div_le_div_iff₀ (base_pos hm) (base_pos hs)]
  refine Iff.trans ?_ ht
  cases r <;> simp only [tailOrder, directed, model_risk_iff, scale_iff he]

theorem score_reflect (e z : ℝ) : score e (1 - z) = score e z := by
  have hu : shape (1 - z) = shape z := by unfold shape; ring
  have hv : twist (1 - z) = -twist z := by unfold twist; rw [hu]; ring
  unfold score typeDens delta
  rw [hv, hu, show (-twist z) ^ 2 = twist z ^ 2 by ring]

theorem score_samples {e : ℝ} (he : 0 < e) :
    score e 0 = 1 ∧ score e (1 / 2) = 1 ∧
    score e (1 / 5) < 1 ∧ 1 < score e (1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [score, typeDens, delta, twist, shape]
  · norm_num [score, typeDens, delta, twist, shape]
  · unfold score
    rw [div_lt_iff₀ (base_pos (by constructor <;> norm_num)), one_mul]
    norm_num [typeDens, delta, twist, shape] <;> linarith
  · unfold score
    rw [lt_div_iff₀ (base_pos (by constructor <;> norm_num)), one_mul]
    norm_num [typeDens, delta, twist, shape] <;> linarith

end FE231

end


noncomputable section

namespace FE231

open MeasureTheory

/-- The CDFs cross exactly once in the interior, despite the likelihood-ratio
reversals used below. -/
theorem model_cdf_crossing {e : ℝ} (he : 0 < e) :
    (∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), cdf (typeDens 0) z < cdf (typeDens e) z) ∧
    cdf (typeDens e) (1 / 2) = cdf (typeDens 0) (1 / 2) ∧
    (∀ z ∈ Set.Ioo (1 / 2 : ℝ) 1, cdf (typeDens e) z < cdf (typeDens 0) z) := by
  have hd (z : ℝ) : cdf (typeDens e) z - cdf (typeDens 0) z =
      e * twist z ^ 3 * (1 - 81 * twist z ^ 2) := by
    rw [cdf_model, cdf_model]
    unfold cdfPoly bump
    ring
  have hf (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - 81 * twist z ^ 2 := by
    linarith [twist_bound hz]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hz1 : z < 1 := by linarith [hz.2]
    have hu : 0 < shape z := mul_pos hz.1 (sub_pos.mpr hz1)
    have hv : 0 < twist z := mul_pos hu (by linarith [hz.2])
    apply sub_pos.mp
    rw [hd]
    exact mul_pos (mul_pos he (pow_pos hv 3)) (hf z ⟨hz.1.le, hz1.le⟩)
  · rw [cdf_model, cdf_model]
    norm_num [cdfPoly, bump, twist, shape]
  · intro z hz
    have hz0 : 0 < z := by linarith [hz.1]
    have hu : 0 < shape z := mul_pos hz0 (sub_pos.mpr hz.2)
    have hv : twist z < 0 := mul_neg_of_pos_of_neg hu (by linarith [hz.1])
    have hv3 : twist z ^ 3 < 0 := by
      have hn := pow_pos (neg_pos.mpr hv) 3
      linarith
    apply sub_neg.mp
    rw [hd]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he hv3) (hf z ⟨hz0.le, hz.2.le⟩)

def tails (a b : ℝ) : Set ℝ := Set.Ioo 0 a ∪ Set.Ioo b 1

def closedTails (a b : ℝ) : Set ℝ := Set.Icc 0 a ∪ Set.Icc b 1

theorem middle_subset {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  exact ⟨ha.trans hx.1, hx.2.trans hb⟩

theorem tails_subset {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    tails a b ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  rcases hx with hx | hx
  · exact ⟨hx.1, hx.2.trans (hab.trans hb)⟩
  · exact ⟨(ha.trans hab).trans hx.1, hx.2⟩

theorem unit_closed {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩

open Polynomial in
/-- Constancy on any nonempty interior interval would give infinitely many
roots of the polynomial obtained by clearing the positive denominator. -/
theorem score_nonconstant {e a b : ℝ} (he : 0 < e)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (k : ℝ) :
    ¬ ∀ z ∈ Set.Ioo a b, score e z = k := by
  classical
  intro hc
  let u : Polynomial ℝ := X * (1 - X)
  let v : Polynomial ℝ := u * (1 - C 2 * X)
  let d : Polynomial ℝ := C 3 * v ^ 2 * (1 - C 6 * u) * (1 - C 135 * v ^ 2)
  let g : Polynomial ℝ := C (5 / 6) + u
  let P : Polynomial ℝ := g + C e * d - C k * g
  have hP (z : ℝ) : P.eval z = typeDens e z - k * typeDens 0 z := by
    simp only [P, g, d, v, u, eval_add, eval_sub, eval_mul, eval_pow, eval_C,
      eval_X, eval_one, typeDens, delta, twist, shape, zero_mul, add_zero]
  have hzero : P = 0 := by
    by_contra hne
    let S := P.roots.toFinset.filter (fun z => z ∈ Set.Ioo a b)
    have hmem (z : ℝ) (hz : z ∈ Set.Ioo a b) : z ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_), hz⟩
      change P.eval z = 0
      rw [hP]
      apply sub_eq_zero.mpr
      exact (div_eq_iff (base_pos (unit_closed (middle_subset ha hb hz))).ne').mp (hc z hz)
    obtain ⟨x, hax, hxb⟩ := exists_between hab
    have hS : S.Nonempty := ⟨x, hmem x ⟨hax, hxb⟩⟩
    have hmax : S.max' hS ∈ Set.Ioo a b := (Finset.mem_filter.mp (S.max'_mem hS)).2
    obtain ⟨y, hy, hyb⟩ := exists_between hmax.2
    exact (not_lt_of_ge (S.le_max' y (hmem y ⟨hmax.1.trans hy, hyb⟩))) hy
  have hall (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) : score e z = k := by
    unfold score
    apply (div_eq_iff (base_pos hz).ne').mpr
    apply sub_eq_zero.mp
    rw [← hP z, hzero, eval_zero]
  obtain ⟨h0, _, h5, _⟩ := score_samples he
  have h0k := hall 0 (by constructor <;> norm_num)
  have h5k := hall (1 / 5) (by constructor <;> norm_num)
  exact h5.ne (h5k.trans (h0k.symm.trans h0))

/-- No pair of interior cutoffs separates all the likelihood ratios on the
closed intervals. The two cases allow asymmetric cutoffs. -/
theorem no_closed_separation {e a b : ℝ} (he : 0 < e)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ¬ ∀ s ∈ closedTails a b, ∀ m ∈ Set.Icc a b, score e m ≤ score e s := by
  intro h
  by_cases hmid : (1 / 2 : ℝ) ∈ Set.Icc a b
  · obtain ⟨h0, hc, h5, h4⟩ := score_samples he
    have ha5 : a < 1 / 5 := by
      apply lt_of_not_ge
      intro h5a
      have ht := h (1 / 5) (Or.inl ⟨by norm_num, h5a⟩) (1 / 2) hmid
      rw [hc] at ht
      exact h5.not_ge ht
    have hm4 : (1 / 4 : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith, by linarith [hmid.2]⟩
    have ht := h 0 (Or.inl ⟨le_rfl, ha.le⟩) (1 / 4) hm4
    rw [h0] at ht
    exact h4.not_ge ht
  · have hrefl (x : ℝ) (hx : x ∈ Set.Ioo a b) : 1 - x ∈ closedTails a b := by
      rcases lt_or_ge b (1 / 2) with hleft | hright
      · exact Or.inr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      · have ha2 : 1 / 2 < a := lt_of_not_ge (fun hle => hmid ⟨hle, hright⟩)
        exact Or.inl ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have cmp (x : ℝ) (hx : x ∈ Set.Ioo a b) (y : ℝ) (hy : y ∈ Set.Ioo a b) :
        score e x ≤ score e y := by
      have ht := h (1 - y) (hrefl y hy) x ⟨hx.1.le, hx.2.le⟩
      rw [score_reflect] at ht
      exact ht
    obtain ⟨c, hac, hcb⟩ := exists_between hab
    have hc : c ∈ Set.Ioo a b := ⟨hac, hcb⟩
    exact score_nonconstant he ha hab hb (score e c)
      (fun x hx => le_antisymm (cmp x hx c hc) (cmp c hc x hx))

/-- A strict inequality at an endpoint persists somewhere in the open interval. -/
theorem interval_inter_nonempty {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b)
    {S : Set ℝ} (hS : IsOpen S) (hxs : x ∈ S) : (Set.Ioo a b ∩ S).Nonempty := by
  by_contra hn
  have hsub : Set.Ioo a b ⊆ Sᶜ := by
    intro z hz hzs
    exact hn ⟨z, hz, hzs⟩
  have hcl := closure_minimal hsub hS.isClosed_compl
  rw [closure_Ioo hab.ne] at hcl
  exact hcl hx hxs

/-- A whole open rectangle violates the score comparison. The open sets use
cross multiplication, so no continuity of a quotient outside the support is needed. -/
theorem score_violation_rectangle {e a b : ℝ} (he : 0 < e)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      U ⊆ tails a b ∧ V ⊆ Set.Ioo a b ∧
      ∀ s ∈ U, ∀ m ∈ V, score e s < score e m := by
  by_contra hn
  apply no_closed_separation he ha hab hb
  intro s hs m hm
  apply le_of_not_gt
  intro hsm
  obtain ⟨k, hsk, hkm⟩ := exists_between hsm
  have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hs with hx | hx
    · exact ⟨hx.1, hx.2.trans (hab.trans hb).le⟩
    · exact ⟨(ha.trans hab).le.trans hx.1, hx.2⟩
  have hm1 : m ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le.trans hm.1, hm.2.trans hb.le⟩
  let L : Set ℝ := {z | typeDens e z < k * typeDens 0 z}
  let H : Set ℝ := {z | k * typeDens 0 z < typeDens e z}
  have hL : IsOpen L :=
    isOpen_lt (continuous_typeDens e) (continuous_const.mul (continuous_typeDens 0))
  have hH : IsOpen H :=
    isOpen_lt (continuous_const.mul (continuous_typeDens 0)) (continuous_typeDens e)
  have hsL : s ∈ L := (div_lt_iff₀ (base_pos hs1)).mp hsk
  have hmH : m ∈ H := (lt_div_iff₀ (base_pos hm1)).mp hkm
  have hU : (tails a b ∩ L).Nonempty := by
    rcases hs with hx | hx
    · obtain ⟨z, hz, hzL⟩ := interval_inter_nonempty ha hx hL hsL
      exact ⟨z, Or.inl hz, hzL⟩
    · obtain ⟨z, hz, hzL⟩ := interval_inter_nonempty hb hx hL hsL
      exact ⟨z, Or.inr hz, hzL⟩
  have hT : IsOpen (tails a b) := isOpen_Ioo.union isOpen_Ioo
  refine hn ⟨tails a b ∩ L, Set.Ioo a b ∩ H, hT.inter hL, isOpen_Ioo.inter hH,
    hU, interval_inter_nonempty hab hm hH hmH, fun _ hx => hx.1,
    fun _ hx => hx.1, ?_⟩
  intro z hz w hw
  have hz1 := unit_closed (tails_subset ha hab hb hz.1)
  have hw1 := unit_closed (middle_subset ha hb hw.1)
  have hzk : score e z < k := (div_lt_iff₀ (base_pos hz1)).mpr hz.2
  have hkw : k < score e w := (lt_div_iff₀ (base_pos hw1)).mpr hw.2
  exact hzk.trans hkw

/-- Lebesgue measure on the unit interval. Omitting the left endpoint agrees
with the interval-integral convention used in the CDF. -/
def unitVol : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

def law (f : ℝ → ℝ) : Measure ℝ :=
  unitVol.withDensity (fun z => ENNReal.ofReal (f z))

def marginal (p : ℝ) (g : Side) : Measure ℝ := law (obsDens p g)

theorem ae_unit_mem : ∀ᵐ z ∂unitVol, z ∈ Set.Icc (0 : ℝ) 1 := by
  have h : ∀ᵐ z ∂unitVol, z ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  exact h.mono (fun _ hz => ⟨hz.1.le, hz.2⟩)

theorem density_integrable {f : ℝ → ℝ} (hf : IsDensity f) : Integrable f unitVol := by
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := fun _ h => ⟨h.1.le, h.2⟩
  exact hf.1.mono_set hsub

theorem law_event {f : ℝ → ℝ} (hf : IsDensity f) {S : Set ℝ} (hS : MeasurableSet S) :
    law f S = ENNReal.ofReal (∫ z in S, f z ∂unitVol) := by
  have hi : Integrable f (unitVol.restrict S) := (density_integrable hf).integrableOn
  have hn : ∀ᵐ z ∂unitVol, 0 ≤ f z := ae_unit_mem.mono (fun z hz => hf.2.1 z hz)
  have hnS : ∀ᵐ z ∂(unitVol.restrict S), 0 ≤ f z := ae_restrict_of_ae hn
  rw [law, withDensity_apply _ hS]
  exact (ofReal_integral_eq_lintegral_ofReal hi hnS).symm

theorem law_probability {f : ℝ → ℝ} (hf : IsDensity f) : IsProbabilityMeasure (law f) := by
  refine ⟨?_⟩
  rw [law_event hf MeasurableSet.univ, Measure.restrict_univ]
  have heq : (∫ z, f z ∂unitVol) = cdf f 1 := by
    unfold cdf unitVol
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [heq, hf.2.2, ENNReal.ofReal_one]

theorem law_open_positive {f : ℝ → ℝ}
    (hl : ∀ z ∈ Set.Icc (0 : ℝ) 1, 1 / 3 < f z)
    {S : Set ℝ} (ho : IsOpen S) (hn : S.Nonempty) (hu : S ⊆ Set.Ioo (0 : ℝ) 1) :
    0 < law f S := by
  have hsub : S ⊆ Set.Ioc (0 : ℝ) 1 := fun _ hx => ⟨(hu hx).1, (hu hx).2.le⟩
  have hvol : 0 < unitVol S := by
    rw [unitVol, Measure.restrict_apply ho.measurableSet, Set.inter_eq_self_of_subset_left hsub]
    exact ho.measure_pos volume hn
  have hc : 0 < ENNReal.ofReal (1 / 3 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
  have hmem : ∀ᵐ z ∂(unitVol.restrict S), z ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_of_ae ae_unit_mem
  rw [law, withDensity_apply _ ho.measurableSet]
  calc
    0 < ∫⁻ _z in S, ENNReal.ofReal (1 / 3 : ℝ) ∂unitVol := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact pos_iff_ne_zero.mpr (mul_ne_zero hc.ne' hvol.ne')
    _ ≤ _ := lintegral_mono_ae
      (hmem.mono (fun z hz => ENNReal.ofReal_le_ofReal (hl z hz).le))

theorem obsDens_model (p e : ℝ) : obsDens p (family e) = typeDens (p * e) := by
  funext z
  change mix p (typeDens e z) (typeDens 0 z) = _
  unfold mix typeDens
  ring

theorem model_scale {p e : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ e) (he1 : e ≤ 1) : 0 ≤ p * e ∧ p * e ≤ 1 := by
  refine ⟨mul_nonneg hp.le he, ?_⟩
  exact (mul_le_mul_of_nonneg_left he1 hp.le).trans (by simpa only [mul_one] using hp1.le)

theorem obsDens_model_valid {p e : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ e) (he1 : e ≤ 1) : IsDensity (obsDens p (family e)) := by
  obtain ⟨h0, h1⟩ := model_scale hp hp1 he he1
  rw [obsDens_model]
  exact typeDens_valid h0 h1

theorem marginal_model_probability {p e : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ e) (he1 : e ≤ 1) : IsProbabilityMeasure (marginal p (family e)) :=
  law_probability (obsDens_model_valid hp hp1 he he1)

theorem marginal_open_positive {p e : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ e) (he1 : e ≤ 1) {S : Set ℝ}
    (ho : IsOpen S) (hn : S.Nonempty) (hu : S ⊆ Set.Ioo (0 : ℝ) 1) :
    0 < marginal p (family e) S := by
  obtain ⟨h0, h1⟩ := model_scale hp hp1 he he1
  rw [marginal, obsDens_model]
  exact law_open_positive (fun _ hz => typeDens_lower h0 h1 hz) ho hn hu

/-- The three observation regions must each have positive marginal probability. -/
def Admissible (μ : Measure ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ a < b ∧ b < 1 ∧ 0 < μ (Set.Ioo 0 a) ∧
  0 < μ (Set.Ioo a b) ∧ 0 < μ (Set.Ioo b 1)

theorem model_admissible {p e a b : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ e) (he1 : e ≤ 1) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Admissible (marginal p (family e)) a b := by
  have hm (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
      0 < marginal p (family e) (Set.Ioo u v) := by
    obtain ⟨x, hux, hxv⟩ := exists_between huv
    exact marginal_open_positive hp hp1 he he1 isOpen_Ioo ⟨x, hux, hxv⟩
      (fun _ hz => ⟨hu.trans_lt hz.1, hz.2.trans_le hv⟩)
  exact ⟨ha, hab, hb, hm 0 a le_rfl ha (hab.trans hb).le,
    hm a b ha.le hab hb.le, hm b 1 (ha.trans hab).le hb le_rfl⟩

/-- Observations are compared pairwise under the product of the marginal with
itself, without pooling the observations within either region. -/
def AEComparison (μ : Measure ℝ) (r : Rule) (K : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ᵐ x ∂(μ.prod μ), x.1 ∈ tails a b → x.2 ∈ Set.Ioo a b →
    tailOrder r (K x.1) (K x.2)

def violations (r : Rule) (K : ℝ → ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ tails a b ∧ x.2 ∈ Set.Ioo a b ∧ ¬ tailOrder r (K x.1) (K x.2)}

def HasCutoffs (r : Rule) (p : ℝ) (g f : Side) : Prop :=
  ∃ a b : ℝ, Admissible (marginal p g) a b ∧
    AEComparison (marginal p g) r (condDens r p g f) a b

theorem violations_positive (r : Rule) {p e a b : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (he : 0 < e) (he1 : e ≤ 1)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    0 < ((marginal p (family e)).prod (marginal p (family e)))
      (violations r (condDens r p (family e) (family e)) a b) := by
  let μ := marginal p (family e)
  have hμ : IsProbabilityMeasure μ := marginal_model_probability hp hp1 he.le he1
  obtain ⟨U, V, hU, hV, hUn, hVn, hUT, hVM, hscore⟩ :=
    score_violation_rectangle he ha hab hb
  have hμU : 0 < μ U := marginal_open_positive hp hp1 he.le he1 hU hUn
    (hUT.trans (tails_subset ha hab hb))
  have hμV : 0 < μ V := marginal_open_positive hp hp1 he.le he1 hV hVn
    (hVM.trans (middle_subset ha hb))
  have hprod : 0 < (μ.prod μ) (U ×ˢ V) := by
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hμU.ne' hμV.ne')
  refine lt_of_lt_of_le hprod (measure_mono ?_)
  rintro ⟨s, m⟩ ⟨hs, hm⟩
  refine ⟨hUT hs, hVM hm, fun ht => ?_⟩
  have hs1 := unit_closed (tails_subset ha hab hb (hUT hs))
  have hm1 := unit_closed (middle_subset ha hb (hVM hm))
  exact (hscore s hs m hm).not_ge
    ((conditional_comparison r hp hp1 he he1 hs1 hm1).mp ht)

theorem model_no_cutoffs (r : Rule) {p e : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (he : 0 < e) (he1 : e ≤ 1) : ¬ HasCutoffs r p (family e) (family e) := by
  rintro ⟨a, b, ⟨ha, hab, hb, _, _, _⟩, hae⟩
  have hpos := violations_positive r hp hp1 he he1 ha hab hb
  unfold AEComparison at hae
  refine hpos.ne' (measure_mono_null ?_ (ae_iff.mp hae))
  intro x hx h
  exact hx.2.2 (h hx.1 hx.2.1)

end FE231

end



noncomputable section

namespace FE231

open MeasureTheory

/-- A uniform rank is drawn before either payoff-relevant trait is realized. -/
def rankLaw : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

instance rankLaw_probability : IsProbabilityMeasure rankLaw := by
  refine ⟨?_⟩
  rw [rankLaw, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- Equal ranks under positive matching and opposite ranks under negative matching. -/
def mateRank : Rule → ℝ → ℝ
  | .positive, u => u
  | .negative, u => 1 - u

def typeRanks (p : ℝ) : ExAnte → Set ℝ
  | .low => Set.Iio p
  | .high => Set.Ici p

def rankSet (r : Rule) (p : ℝ) (i : ExAnte) : Set ℝ :=
  (mateRank r) ⁻¹' typeRanks p i

def rankCell (r : Rule) (p : ℝ) (i j : ExAnte) : Set ℝ :=
  rankSet .positive p i ∩ rankSet r p j

theorem measurable_mateRank (r : Rule) : Measurable (mateRank r) := by
  cases r with
  | positive => exact measurable_id
  | negative => exact measurable_const.sub measurable_id

theorem measurable_typeRanks (p : ℝ) (i : ExAnte) : MeasurableSet (typeRanks p i) := by
  cases i with
  | low => exact measurableSet_Iio
  | high => exact measurableSet_Ici

theorem measurable_rankSet (r : Rule) (p : ℝ) (i : ExAnte) :
    MeasurableSet (rankSet r p i) :=
  (measurable_mateRank r) (measurable_typeRanks p i)

theorem measurable_rankCell (r : Rule) (p : ℝ) (i j : ExAnte) :
    MeasurableSet (rankCell r p i j) :=
  (measurable_rankSet .positive p i).inter (measurable_rankSet r p j)

/-- Both rank transformations have the uniform lower-interval probabilities. -/
theorem rank_cdf (r : Rule) {t : ℝ} (ht : t ≤ 1) :
    rankLaw (rankSet r t .low) = ENNReal.ofReal t := by
  rw [rankLaw, Measure.restrict_apply (measurable_rankSet r t .low)]
  cases r with
  | positive =>
    have he : rankSet .positive t .low ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 t := by
      ext u
      change (u < t ∧ 0 < u ∧ u < 1) ↔ 0 < u ∧ u < t
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le ht⟩⟩
    rw [he, Real.volume_Ioo, sub_zero]
  | negative =>
    have he : rankSet .negative t .low ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (1 - t) 1 := by
      ext u
      change (1 - u < t ∧ 0 < u ∧ u < 1) ↔ 1 - t < u ∧ u < 1
      constructor
      · rintro ⟨hx, _, hu⟩
        exact ⟨by linarith, hu⟩
      · rintro ⟨hx, hu⟩
        exact ⟨by linarith, by linarith, hu⟩
    rw [he, Real.volume_Ioo, show 1 - (1 - t) = t by ring]

/-- Partition any rank event by one participant's binary type. -/
theorem rank_split (S : Set ℝ) (hS : MeasurableSet S) (r : Rule) (p : ℝ) :
    (rankLaw (S ∩ rankSet r p .low)).toReal +
      (rankLaw (S ∩ rankSet r p .high)).toReal = (rankLaw S).toReal := by
  have hd : Disjoint (S ∩ rankSet r p .low) (S ∩ rankSet r p .high) := by
    apply Set.disjoint_left.mpr
    intro u hl hh
    have hlt : mateRank r u < p := hl.2
    have hge : p ≤ mateRank r u := hh.2
    exact hlt.not_ge hge
  have hu : (S ∩ rankSet r p .low) ∪ (S ∩ rankSet r p .high) = S := by
    ext u
    change ((u ∈ S ∧ mateRank r u < p) ∨ (u ∈ S ∧ p ≤ mateRank r u)) ↔ u ∈ S
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      rcases lt_or_ge (mateRank r u) p with hl | hh
      · exact Or.inl ⟨h, hl⟩
      · exact Or.inr ⟨h, hh⟩
  have hm := hS.inter (measurable_rankSet r p .high)
  rw [← ENNReal.toReal_add (measure_ne_top rankLaw _) (measure_ne_top rankLaw _),
    ← measure_union hd hm, hu]

theorem rank_marginal (r : Rule) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (i : ExAnte) :
    (rankLaw (rankSet r p i)).toReal = share p i := by
  have hl : (rankLaw (rankSet r p .low)).toReal = p := by
    rw [rank_cdf r hp1.le, ENNReal.toReal_ofReal hp.le]
  cases i with
  | low => exact hl
  | high =>
    have ht := rank_split Set.univ MeasurableSet.univ r p
    rw [Set.univ_inter, Set.univ_inter, measure_univ, ENNReal.toReal_one, hl] at ht
    change _ = 1 - p
    linarith

/-- Under opposite ranks both types are low precisely on the overlap
between the upper cutoff 1-p for the reflected rank and the cutoff p. -/
theorem rank_low_low (r : Rule) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (rankLaw (rankCell r p .low .low)).toReal = lowLow r p := by
  cases r with
  | positive =>
    rw [rankCell, Set.inter_self]
    exact rank_marginal .positive hp hp1 .low
  | negative =>
    have he : rankCell .negative p .low .low ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioo (1 - p) p := by
      ext u
      change ((u < p ∧ 1 - u < p) ∧ 0 < u ∧ u < 1) ↔ 1 - p < u ∧ u < p
      constructor
      · rintro ⟨⟨hu, hx⟩, _, _⟩
        exact ⟨by linarith, hu⟩
      · rintro ⟨hx, hu⟩
        exact ⟨⟨hu, by linarith⟩, by linarith, hu.trans hp1⟩
    rw [rankLaw, Measure.restrict_apply (measurable_rankCell .negative p .low .low),
      he, Real.volume_Ioo, show p - (1 - p) = 2 * p - 1 by ring]
    change (ENNReal.ofReal (2 * p - 1)).toReal = max (2 * p - 1) 0
    rcases le_total 0 (2 * p - 1) with h | h
    · rw [max_eq_left h, ENNReal.toReal_ofReal h]
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero]

/-- The complete type table follows from uniform rank matching, including
same-type matches that remain under negative matching with unequal shares. -/
theorem rankCell_real (r : Rule) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (i j : ExAnte) : (rankLaw (rankCell r p i j)).toReal = pairMass r p i j := by
  have hrow (k : ExAnte) : (rankLaw (rankCell r p k .low)).toReal +
      (rankLaw (rankCell r p k .high)).toReal = share p k :=
    (rank_split (rankSet .positive p k) (measurable_rankSet .positive p k) r p).trans
      (rank_marginal .positive hp hp1 k)
  have hcol : (rankLaw (rankCell r p .low .low)).toReal +
      (rankLaw (rankCell r p .high .low)).toReal = p := by
    unfold rankCell
    rw [Set.inter_comm (rankSet .positive p .low) (rankSet r p .low),
      Set.inter_comm (rankSet .positive p .high) (rankSet r p .low)]
    exact (rank_split (rankSet r p .low) (measurable_rankSet r p .low) .positive p).trans
      (rank_marginal r hp hp1 .low)
  have hl := hrow .low
  have hh := hrow .high
  have hll := rank_low_low r hp hp1
  simp only [share] at hl hh
  cases i <;> cases j <;> simp only [pairMass] <;> linarith only [hl, hh, hcol, hll]

theorem rankCell_weight (r : Rule) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (i j : ExAnte) : rankLaw (rankCell r p i j) = ENNReal.ofReal (pairMass r p i j) := by
  rw [← rankCell_real r hp hp1 i j, ENNReal.ofReal_toReal (measure_ne_top rankLaw _)]

/-- Real-valued probability of an event under a density on the unit interval. -/
def eventMass (d : ℝ → ℝ) (S : Set ℝ) : ℝ := ∫ z in S, d z ∂unitVol

theorem eventMass_nonneg {d : ℝ → ℝ} (hd : IsDensity d) (S : Set ℝ) :
    0 ≤ eventMass d S := by
  have hm : ∀ᵐ z ∂(unitVol.restrict S), z ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_of_ae ae_unit_mem
  unfold eventMass
  exact integral_nonneg_of_ae (hm.mono (fun z hz => hd.2.1 z hz))

theorem eventMass_univ {d : ℝ → ℝ} (hd : IsDensity d) : eventMass d Set.univ = 1 := by
  rw [eventMass, Measure.restrict_univ]
  have h := hd.2.2
  rw [cdf, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
  exact h

theorem law_eventMass {d : ℝ → ℝ} (hd : IsDensity d) {S : Set ℝ} (hS : MeasurableSet S) :
    law d S = ENNReal.ofReal (eventMass d S) := law_event hd hS

/-- The interval-integral CDF is the actual lower-interval probability. -/
theorem law_cdf {d : ℝ → ℝ} (hd : IsDensity d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (law d (Set.Iic t)).toReal = cdf d t := by
  have he : Set.Iic t ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 t := by
    ext z
    change (z ≤ t ∧ 0 < z ∧ z ≤ 1) ↔ 0 < z ∧ z ≤ t
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
  rw [law_eventMass hd measurableSet_Iic, ENNReal.toReal_ofReal (eventMass_nonneg hd _),
    eventMass, unitVol, Measure.restrict_restrict measurableSet_Iic, he, cdf,
    intervalIntegral.integral_of_le ht.1]

def lawIntegratedCDF (P : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..t, (P (Set.Iic v)).toReal

theorem law_integratedCDF {d : ℝ → ℝ} (hd : IsDensity d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : lawIntegratedCDF (law d) t = integratedCDF d t := by
  have hm : ∀ᵐ v ∂(volume.restrict (Set.Ioc (0 : ℝ) t)), v ∈ Set.Ioc (0 : ℝ) t :=
    ae_restrict_mem measurableSet_Ioc
  rw [lawIntegratedCDF, integratedCDF, intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  exact hm.mono (fun v hv => law_cdf hd ⟨hv.1.le, hv.2.trans ht.2⟩)

theorem eventMass_mix (q : ℝ) {l h : ℝ → ℝ} (hl : IsDensity l) (hh : IsDensity h)
    (S : Set ℝ) : eventMass (fun z => mix q (l z) (h z)) S =
      mix q (eventMass l S) (eventMass h S) := by
  have hil : Integrable l (unitVol.restrict S) := (density_integrable hl).integrableOn
  have hih : Integrable h (unitVol.restrict S) := (density_integrable hh).integrableOn
  unfold eventMass mix
  rw [integral_add (hil.const_mul q) (hih.const_mul (1 - q)),
    integral_const_mul, integral_const_mul]

theorem density_mix {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {l h : ℝ → ℝ}
    (hl : IsDensity l) (hh : IsDensity h) :
    IsDensity (fun z => mix q (l z) (h z)) := by
  have hil : Integrable l (volume.restrict (Set.Icc (0 : ℝ) 1)) := hl.1
  have hih : Integrable h (volume.restrict (Set.Icc (0 : ℝ) 1)) := hh.1
  refine ⟨(hil.const_mul q).add (hih.const_mul (1 - q)), ?_, ?_⟩
  · intro z hz
    exact add_nonneg (mul_nonneg hq (hl.2.1 z hz))
      (mul_nonneg (sub_nonneg.mpr hq1) (hh.2.1 z hz))
  · have hm := eventMass_mix q hl hh Set.univ
    rw [eventMass_univ hl, eventMass_univ hh, eventMass, Measure.restrict_univ] at hm
    rw [cdf, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hm.trans (by unfold mix; ring)

/-- Extra regularity of the exhibited sides used to verify Bayes' rule everywhere
on the support. Positive density is proved for the example. -/
structure PositiveSide (g : Side) : Prop where
  density : ∀ i : ExAnte, IsDensity (g i)
  meas : ∀ i : ExAnte, Measurable (g i)
  pos : ∀ i : ExAnte, ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < g i z

theorem family_positiveSide {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) :
    PositiveSide (family e) := by
  constructor
  · intro i
    cases i with
    | low => exact typeDens_valid he he1
    | high => exact typeDens_valid (e := 0) le_rfl (by norm_num)
  · intro i
    cases i with
    | low => exact (continuous_typeDens e).measurable
    | high => exact (continuous_typeDens 0).measurable
  · intro i z hz
    cases i with
    | low => exact typeDens_pos he he1 hz
    | high => exact base_pos hz

theorem obsDens_valid {p : ℝ} {g : Side} (hp : 0 < p) (hp1 : p < 1)
    (hg : PositiveSide g) : IsDensity (obsDens p g) :=
  density_mix hp.le hp1.le (hg.density .low) (hg.density .high)

theorem obsDens_measurable (p : ℝ) {g : Side} (hg : PositiveSide g) :
    Measurable (obsDens p g) := by
  unfold obsDens mix
  exact (measurable_const.mul (hg.meas .low)).add (measurable_const.mul (hg.meas .high))

theorem obsDens_positive {p z : ℝ} {g : Side} (hp : 0 < p) (hp1 : p < 1)
    (hg : PositiveSide g) (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < obsDens p g z :=
  mix_pos hp hp1 (hg.pos .low z hz) (hg.pos .high z hz)

theorem condDens_valid (r : Rule) {p z : ℝ} {g f : Side} (hp : 0 < p) (hp1 : p < 1)
    (hg : PositiveSide g) (hf : PositiveSide f) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    IsDensity (condDens r p g f z) := by
  obtain ⟨hlo, hhi⟩ := posterior_bounds r hp hp1 (hg.pos .low z hz).le
    (hg.pos .high z hz).le (obsDens_positive hp hp1 hg hz)
  exact density_mix hlo hhi (hf.density .low) (hf.density .high)

/-- First draw the matched types from the rank cells. Within each cell the
realized traits are drawn independently from their respective type laws. -/
def jointLaw (r : Rule) (p : ℝ) (g f : Side) : Measure (ℝ × ℝ) :=
  rankLaw (rankCell r p .low .low) • ((law (g .low)).prod (law (f .low))) +
  rankLaw (rankCell r p .low .high) • ((law (g .low)).prod (law (f .high))) +
  rankLaw (rankCell r p .high .low) • ((law (g .high)).prod (law (f .low))) +
  rankLaw (rankCell r p .high .high) • ((law (g .high)).prod (law (f .high)))

theorem jointValue_nonneg (r : Rule) {p l h L H : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hL : 0 ≤ L) (hH : 0 ≤ H) :
    0 ≤ jointValue r p l h L H := by
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (pairMass_nonneg r hp hp1 .low .low) (mul_nonneg hl hL))
    (mul_nonneg (pairMass_nonneg r hp hp1 .low .high) (mul_nonneg hl hH)))
    (mul_nonneg (pairMass_nonneg r hp hp1 .high .low) (mul_nonneg hh hL)))
    (mul_nonneg (pairMass_nonneg r hp hp1 .high .high) (mul_nonneg hh hH))

theorem jointValue_ofReal (r : Rule) {p l h L H : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hL : 0 ≤ L) (hH : 0 ≤ H) :
    ENNReal.ofReal (jointValue r p l h L H) =
      ENNReal.ofReal (pairMass r p .low .low) * (ENNReal.ofReal l * ENNReal.ofReal L) +
      ENNReal.ofReal (pairMass r p .low .high) * (ENNReal.ofReal l * ENNReal.ofReal H) +
      ENNReal.ofReal (pairMass r p .high .low) * (ENNReal.ofReal h * ENNReal.ofReal L) +
      ENNReal.ofReal (pairMass r p .high .high) * (ENNReal.ofReal h * ENNReal.ofReal H) := by
  have hLL := pairMass_nonneg r hp hp1 .low .low
  have hLH := pairMass_nonneg r hp hp1 .low .high
  have hHL := pairMass_nonneg r hp hp1 .high .low
  have hHH := pairMass_nonneg r hp hp1 .high .high
  have h₁ := mul_nonneg hLL (mul_nonneg hl hL)
  have h₂ := mul_nonneg hLH (mul_nonneg hl hH)
  have h₃ := mul_nonneg hHL (mul_nonneg hh hL)
  have h₄ := mul_nonneg hHH (mul_nonneg hh hH)
  unfold jointValue
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg h₁ h₂) h₃) h₄,
    ENNReal.ofReal_add (add_nonneg h₁ h₂) h₃, ENNReal.ofReal_add h₁ h₂]
  simp only [ENNReal.ofReal_mul hLL, ENNReal.ofReal_mul hLH, ENNReal.ofReal_mul hHL,
    ENNReal.ofReal_mul hHH, ENNReal.ofReal_mul hl, ENNReal.ofReal_mul hh]

/-- Event probabilities for the independent draws within the four rank cells. -/
theorem jointLaw_rectangle (r : Rule) {p : ℝ} {g f : Side} (hp : 0 < p) (hp1 : p < 1)
    (hg : PositiveSide g) (hf : PositiveSide f) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    jointLaw r p g f (S ×ˢ T) = ENNReal.ofReal (jointValue r p
      (eventMass (g .low) S) (eventMass (g .high) S)
      (eventMass (f .low) T) (eventMass (f .high) T)) := by
  have hgL : IsProbabilityMeasure (law (g .low)) := law_probability (hg.density .low)
  have hgH : IsProbabilityMeasure (law (g .high)) := law_probability (hg.density .high)
  have hfL : IsProbabilityMeasure (law (f .low)) := law_probability (hf.density .low)
  have hfH : IsProbabilityMeasure (law (f .high)) := law_probability (hf.density .high)
  simp only [jointLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.prod_prod, rankCell_weight r hp hp1,
    law_eventMass (hg.density .low) hS, law_eventMass (hg.density .high) hS,
    law_eventMass (hf.density .low) hT, law_eventMass (hf.density .high) hT]
  exact (jointValue_ofReal r hp hp1 (eventMass_nonneg (hg.density .low) S)
    (eventMass_nonneg (hg.density .high) S) (eventMass_nonneg (hf.density .low) T)
    (eventMass_nonneg (hf.density .high) T)).symm

theorem jointLaw_probability (r : Rule) {p : ℝ} {g f : Side} (hp : 0 < p) (hp1 : p < 1)
    (hg : PositiveSide g) (hf : PositiveSide f) : IsProbabilityMeasure (jointLaw r p g f) := by
  have hu : (Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ) = Set.univ := by
    ext x
    simp
  have hone : jointValue r p 1 1 1 1 = 1 := by
    simp only [jointValue, pairMass]
    ring
  have h := jointLaw_rectangle r hp hp1 hg hf MeasurableSet.univ MeasurableSet.univ
  rw [hu, eventMass_univ (hg.density .low), eventMass_univ (hg.density .high),
    eventMass_univ (hf.density .low), eventMass_univ (hf.density .high),
    hone, ENNReal.ofReal_one] at h
  exact ⟨h⟩

theorem jointLaw_rectangle_swap (r : Rule) {p : ℝ} {g f : Side}
    (hp : 0 < p) (hp1 : p < 1) (hg : PositiveSide g) (hf : PositiveSide f)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    jointLaw r p g f (S ×ˢ T) = jointLaw r p f g (T ×ˢ S) := by
  rw [jointLaw_rectangle r hp hp1 hg hf hS hT,
    jointLaw_rectangle r hp hp1 hf hg hT hS, jointValue_swap]

theorem jointLaw_marginal (r : Rule) {p : ℝ} {g f : Side}
    (hp : 0 < p) (hp1 : p < 1) (hg : PositiveSide g) (hf : PositiveSide f)
    {S : Set ℝ} (hS : MeasurableSet S) :
    jointLaw r p g f (S ×ˢ Set.univ) = marginal p g S := by
  have hm : eventMass (obsDens p g) S = mix p (eventMass (g .low) S)
      (eventMass (g .high) S) := eventMass_mix p (hg.density .low) (hg.density .high) S
  rw [jointLaw_rectangle r hp hp1 hg hf hS MeasurableSet.univ,
    eventMass_univ (hf.density .low), eventMass_univ (hf.density .high),
    marginal, law_eventMass (obsDens_valid hp hp1 hg) hS, hm]
  apply congrArg ENNReal.ofReal
  simp only [jointValue, pairMass, mix]
  ring

/-- Integrating the observed density in each of the four type-pair terms. -/
theorem eventMass_jointValue (r : Rule) (p L H : ℝ) {g : Side} (hg : PositiveSide g)
    (S : Set ℝ) :
    Integrable (fun z => jointValue r p (g .low z) (g .high z) L H) (unitVol.restrict S) ∧
    eventMass (fun z => jointValue r p (g .low z) (g .high z) L H) S =
      jointValue r p (eventMass (g .low) S) (eventMass (g .high) S) L H := by
  have hil : Integrable (g .low) (unitVol.restrict S) :=
    (density_integrable (hg.density .low)).integrableOn
  have hih : Integrable (g .high) (unitVol.restrict S) :=
    (density_integrable (hg.density .high)).integrableOn
  have hLL := (hil.mul_const L).const_mul (pairMass r p .low .low)
  have hLH := (hil.mul_const H).const_mul (pairMass r p .low .high)
  have hHL := (hih.mul_const L).const_mul (pairMass r p .high .low)
  have hHH := (hih.mul_const H).const_mul (pairMass r p .high .high)
  refine ⟨((hLL.add hLH).add hHL).add hHH, ?_⟩
  have hadd {u v : ℝ → ℝ} (hu : Integrable u (unitVol.restrict S))
      (hv : Integrable v (unitVol.restrict S)) :
      eventMass (u + v) S = eventMass u S + eventMass v S :=
    integral_add hu hv
  refine (hadd ((hLL.add hLH).add hHL) hHH).trans ?_
  rw [hadd (hLL.add hLH) hHL, hadd hLL hLH]
  simp only [eventMass, jointValue, integral_const_mul, integral_mul_const]

open scoped Classical

/-- The conditional law on the support, extended by a probability law off the support. -/
def condLaw (r : Rule) (p : ℝ) (g f : Side) (z : ℝ) : Measure ℝ :=
  if z ∈ Set.Icc (0 : ℝ) 1 then law (condDens r p g f z) else law (f .high)

theorem condLaw_probability (r : Rule) {p : ℝ} {g f : Side}
    (hp : 0 < p) (hp1 : p < 1) (hg : PositiveSide g) (hf : PositiveSide f) (z : ℝ) :
    IsProbabilityMeasure (condLaw r p g f z) := by
  by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
  · rw [condLaw, if_pos hz]
    exact law_probability (condDens_valid r hp hp1 hg hf hz)
  · rw [condLaw, if_neg hz]
    exact law_probability (hf.density .high)

theorem condLaw_apply (r : Rule) {p z : ℝ} {g f : Side}
    (hp : 0 < p) (hp1 : p < 1) (hg : PositiveSide g) (hf : PositiveSide f)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) {T : Set ℝ} (hT : MeasurableSet T) :
    condLaw r p g f z T = ENNReal.ofReal (mix (postLow r p g z)
      (eventMass (f .low) T) (eventMass (f .high) T)) := by
  rw [condLaw, if_pos hz, law_eventMass (condDens_valid r hp hp1 hg hf hz) hT]
  exact congrArg ENNReal.ofReal
    (eventMass_mix (postLow r p g z) (hf.density .low) (hf.density .high) T)

theorem postLow_measurable (r : Rule) (p : ℝ) {g : Side} (hg : PositiveSide g) :
    Measurable (postLow r p g) := by
  have hn : Measurable (fun z => lowJoint r p (g .low z) (g .high z)) := by
    unfold lowJoint
    exact (measurable_const.mul (hg.meas .low)).add (measurable_const.mul (hg.meas .high))
  exact hn.div (obsDens_measurable p hg)

theorem condLaw_measurable (r : Rule) {p : ℝ} {g f : Side}
    (hp : 0 < p) (hp1 : p < 1) (hg : PositiveSide g) (hf : PositiveSide f)
    {T : Set ℝ} (hT : MeasurableSet T) : Measurable (fun z => condLaw r p g f z T) := by
  let A : ℝ → ℝ := fun z => mix (postLow r p g z) (eventMass (f .low) T)
    (eventMass (f .high) T)
  have hq := postLow_measurable r p hg
  have hA : Measurable A := by
    unfold A mix
    exact (hq.mul measurable_const).add ((measurable_const.sub hq).mul measurable_const)
  let B : ℝ → ENNReal := fun z => ENNReal.ofReal (A z)
  have hB : Measurable B := hA.ennreal_ofReal
  have he : (fun z => condLaw r p g f z T) =
      (Set.Icc (0 : ℝ) 1).piecewise B (fun _ => law (f .high) T) := by
    funext z
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · simp only [Set.piecewise, if_pos hz]
      exact condLaw_apply r hp hp1 hg hf hz hT
    · simp only [condLaw, Set.piecewise, if_neg hz]
  rw [he]
  exact hB.piecewise measurableSet_Icc measurable_const

/-- Change of measure from the observation law to unit-interval Lebesgue measure. -/
theorem law_set_lintegral {d : ℝ → ℝ} (hd : Measurable d) {S : Set ℝ}
    (hS : MeasurableSet S) {F : ℝ → ENNReal} (hF : Measurable F) :
    (∫⁻ z in S, F z ∂law d) = ∫⁻ z in S, ENNReal.ofReal (d z) * F z ∂unitVol := by
  rw [← lintegral_indicator hS, law, lintegral_withDensity_eq_lintegral_mul]
  · rw [← lintegral_indicator hS]
    apply lintegral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro z
    by_cases hz : z ∈ S <;> simp [Set.indicator, hz]
  · exact hd.ennreal_ofReal
  · exact hF.indicator hS

/-- Bayes' formula is verified against the independently constructed joint law
on every measurable observation event and every measurable partner event. -/
theorem condLaw_rectangle (r : Rule) {p : ℝ} {g f : Side}
    (hp : 0 < p) (hp1 : p < 1) (hg : PositiveSide g) (hf : PositiveSide f)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (∫⁻ z in S, condLaw r p g f z T ∂marginal p g) = jointLaw r p g f (S ×ˢ T) := by
  let L := eventMass (f .low) T
  let H := eventMass (f .high) T
  let j : ℝ → ℝ := fun z => jointValue r p (g .low z) (g .high z) L H
  obtain ⟨hi, hev⟩ := eventMass_jointValue r p L H hg S
  have hmem : ∀ᵐ z ∂(unitVol.restrict S), z ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_of_ae ae_unit_mem
  have hn : ∀ᵐ z ∂(unitVol.restrict S), 0 ≤ j z := by
    refine hmem.mono ?_
    intro z hz
    exact jointValue_nonneg r hp hp1 (hg.pos .low z hz).le (hg.pos .high z hz).le
      (eventMass_nonneg (hf.density .low) T) (eventMass_nonneg (hf.density .high) T)
  calc
    _ = ∫⁻ z in S, ENNReal.ofReal (j z) ∂unitVol := by
      rw [marginal, law_set_lintegral (obsDens_measurable p hg) hS
        (condLaw_measurable r hp hp1 hg hf hT)]
      apply lintegral_congr_ae
      refine hmem.mono ?_
      intro z hz
      have hz0 := obsDens_positive hp hp1 hg hz
      change ENNReal.ofReal (obsDens p g z) * condLaw r p g f z T =
        ENNReal.ofReal (j z)
      rw [condLaw_apply r hp hp1 hg hf hz hT, ← ENNReal.ofReal_mul hz0.le]
      exact congrArg ENNReal.ofReal (joint_factor r L H hz0)
    _ = ENNReal.ofReal (eventMass j S) := (ofReal_integral_eq_lintegral_ofReal hi hn).symm
    _ = jointLaw r p g f (S ×ˢ T) := by
      rw [jointLaw_rectangle r hp hp1 hg hf hS hT]
      exact congrArg ENNReal.ofReal hev

/-- A conditional probability kernel relative to specified joint rectangle
probabilities, with the observed coordinate listed first in the arguments. -/
structure Disintegrates (μ : Measure ℝ) (rect : Set ℝ → Set ℝ → ENNReal)
    (K : ℝ → Measure ℝ) : Prop where
  marginal_probability : IsProbabilityMeasure μ
  observed : ∀ S : Set ℝ, MeasurableSet S → rect S Set.univ = μ S
  conditional_probability : ∀ z : ℝ, IsProbabilityMeasure (K z)
  conditional_measurable : ∀ T : Set ℝ, MeasurableSet T → Measurable (fun z => K z T)
  rectangle : ∀ S T : Set ℝ, MeasurableSet S → MeasurableSet T →
    (∫⁻ z in S, K z T ∂μ) = rect S T

theorem disintegrates_first (r : Rule) {p : ℝ} {g f : Side}
    (hp : 0 < p) (hp1 : p < 1) (hg : PositiveSide g) (hf : PositiveSide f) :
    Disintegrates (marginal p g) (fun S T => jointLaw r p g f (S ×ˢ T))
      (condLaw r p g f) := by
  refine ⟨law_probability (obsDens_valid hp hp1 hg), ?_,
    condLaw_probability r hp hp1 hg hf, ?_, ?_⟩
  · intro S hS
    exact jointLaw_marginal r hp hp1 hg hf hS
  · intro T hT
    exact condLaw_measurable r hp hp1 hg hf hT
  · intro S T hS hT
    exact condLaw_rectangle r hp hp1 hg hf hS hT

/-- Reversing the conditioning direction assesses the same matched joint law. -/
theorem disintegrates_second (r : Rule) {p : ℝ} {g f : Side}
    (hp : 0 < p) (hp1 : p < 1) (hg : PositiveSide g) (hf : PositiveSide f) :
    Disintegrates (marginal p f) (fun S T => jointLaw r p g f (T ×ˢ S))
      (condLaw r p f g) := by
  have h := disintegrates_first r hp hp1 hf hg
  refine ⟨h.marginal_probability, ?_, h.conditional_probability,
    h.conditional_measurable, ?_⟩
  · intro S hS
    exact (jointLaw_rectangle_swap r hp hp1 hg hf MeasurableSet.univ hS).trans
      (h.observed S hS)
  · intro S T hS hT
    exact (h.rectangle S T hS hT).trans (jointLaw_rectangle_swap r hp hp1 hf hg hS hT)

/-- Integrated CDF of the actual conditional probability measure in the example. -/
theorem conditional_law_statistic (r : Rule) {p e z t : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lawIntegratedCDF (condLaw r p (family e) (family e) z) t =
      mix (postLow r p (family e) z) (integratedCDF (typeDens e) t)
        (integratedCDF (typeDens 0) t) := by
  rw [condLaw, if_pos hz, law_integratedCDF (condDens_model_valid r hp hp1 he he1 hz) ht,
    condDens_model, integrated_model, integrated_model, integrated_model]
  unfold mix riskPoly
  ring

/-- A violation is already visible at the common interior threshold one half. -/
theorem conditional_half_iff (r : Rule) {p e s m : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (he : 0 < e) (he1 : e ≤ 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    directed r (lawIntegratedCDF (condLaw r p (family e) (family e) s) (1 / 2))
      (lawIntegratedCDF (condLaw r p (family e) (family e) m) (1 / 2)) ↔
      score e m ≤ score e s := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hg := model_strict_gap he (t := 1 / 2) (by constructor <;> norm_num)
  rw [conditional_law_statistic r hp hp1 he.le he1 hs ht,
    conditional_law_statistic r hp hp1 he.le he1 hm ht]
  unfold score
  rw [div_le_div_iff₀ (base_pos hm) (base_pos hs)]
  exact statistic_comparison r hp hp1
    (mix_pos hp hp1 (typeDens_pos he.le he1 hs) (base_pos hs))
    (mix_pos hp hp1 (typeDens_pos he.le he1 hm) (base_pos hm)) hg

end FE231

end



noncomputable section

namespace FE231

open MeasureTheory

instance unitVol_probability : IsProbabilityMeasure unitVol := by
  refine ⟨?_⟩
  rw [unitVol, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

/-- The mean calculated from a density is the ordinary expectation under its law. -/
theorem law_mean {d : ℝ → ℝ} (hd : IsDensity d) (hm : Measurable d) :
    (∫ z, z ∂law d) = traitMean d := by
  have hfin : ∀ᵐ z ∂unitVol, ENNReal.ofReal (d z) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [law, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal hfin,
    traitMean, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply integral_congr_ae
  refine ae_unit_mem.mono ?_
  intro z hz
  change (ENNReal.ofReal (d z)).toReal • z = z * d z
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hd.2.1 z hz), mul_comm]

/-- Increase in risk expressed directly for probability measures. -/
def LawRiskier (P Q : Measure ℝ) : Prop :=
  (∫ z, z ∂P) = (∫ z, z ∂Q) ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, lawIntegratedCDF Q t ≤ lawIntegratedCDF P t

theorem law_risk_iff {d f : ℝ → ℝ} (hd : IsDensity d) (hf : IsDensity f)
    (hdm : Measurable d) (hfm : Measurable f) :
    LawRiskier (law d) (law f) ↔ Riskier d f := by
  unfold LawRiskier Riskier
  rw [law_mean hd hdm, law_mean hf hfm]
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    intro t ht
    rw [← law_integratedCDF hd ht, ← law_integratedCDF hf ht]
    exact h t ht
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    intro t ht
    rw [law_integratedCDF hd ht, law_integratedCDF hf ht]
    exact h t ht

theorem family_law_risk {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) :
    LawRiskier (law (family e .low)) (law (family e .high)) := by
  have h := family_positiveSide he he1
  apply (law_risk_iff (h.density .low) (h.density .high) (h.meas .low) (h.meas .high)).mpr
  exact (model_risk_iff e 0).mpr he

/-- Two conditional kernels of the same matched law agree almost everywhere
on the probability of each fixed measurable partner event. -/
theorem Disintegrates.ae_on_event {μ : Measure ℝ}
    {rect : Set ℝ → Set ℝ → ENNReal} {K L : ℝ → Measure ℝ}
    (hK : Disintegrates μ rect K) (hL : Disintegrates μ rect L)
    {T : Set ℝ} (hT : MeasurableSet T) :
    ∀ᵐ z ∂μ, K z T = L z T := by
  have hμ : IsProbabilityMeasure μ := hK.marginal_probability
  have hle (A B : ℝ → Measure ℝ) (hA : Disintegrates μ rect A)
      (hB : Disintegrates μ rect B) : ∀ᵐ z ∂μ, A z T ≤ B z T := by
    let S : Set ℝ := {z | B z T ≤ A z T}
    let D : ℝ → ENNReal := fun z => A z T - B z T
    have hmA := hA.conditional_measurable T hT
    have hmB := hB.conditional_measurable T hT
    have hS : MeasurableSet S := measurableSet_le hmB hmA
    have hD : Measurable D := hmA.sub hmB
    have hmem : ∀ᵐ z ∂(μ.restrict S), z ∈ S := ae_restrict_mem hS
    have hfinB : (∫⁻ z in S, B z T ∂μ) ≠ ⊤ := by
      have hub : (∫⁻ z in S, B z T ∂μ) ≤ ∫⁻ z in S, B z Set.univ ∂μ :=
        lintegral_mono (fun z => show B z T ≤ B z Set.univ from
          measure_mono (Set.subset_univ T))
      rw [hB.rectangle S Set.univ hS MeasurableSet.univ, hB.observed S hS] at hub
      exact ne_top_of_le_ne_top (measure_ne_top μ S) hub
    have hadd : (∫⁻ z in S, B z T ∂μ) + (∫⁻ z in S, D z ∂μ) =
        ∫⁻ z in S, B z T ∂μ := by
      rw [← lintegral_add_left hmB]
      calc
        _ = ∫⁻ z in S, A z T ∂μ := by
          apply lintegral_congr_ae
          refine hmem.mono ?_
          intro z hz
          exact add_tsub_cancel_of_le (show B z T ≤ A z T from hz)
        _ = _ := (hA.rectangle S T hS hT).trans (hB.rectangle S T hS hT).symm
    have hfinD : (∫⁻ z in S, D z ∂μ) ≠ ⊤ := by
      intro ht
      exact hfinB (by simpa [ht] using hadd.symm)
    have hr := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hfinB hfinD] at hr
    have hr0 : (∫⁻ z in S, D z ∂μ).toReal = 0 := by linarith only [hr]
    have hzero : (∫⁻ z in S, D z ∂μ) = 0 := by
      rw [← ENNReal.ofReal_toReal hfinD, hr0, ENNReal.ofReal_zero]
    have hzS : ∀ᵐ z ∂(μ.restrict S), D z = 0 :=
      (lintegral_eq_zero_iff hD).mp hzero
    have hzμ : ∀ᵐ z ∂μ, z ∈ S → D z = 0 := (ae_restrict_iff' hS).mp hzS
    refine hzμ.mono ?_
    intro z hz
    rcases le_total (A z T) (B z T) with h | h
    · exact h
    · have hdiff : A z T - B z T = 0 := hz h
      exact tsub_eq_zero_iff_le.mp hdiff
  exact ((hle K L hK hL).and (hle L K hL hK)).mono
    (fun _ hz => le_antisymm hz.1 hz.2)

/-- The rational thresholds suffice to obtain a single set of full probability
on which all the threshold comparisons can be made. -/
theorem Disintegrates.ae_on_rational_thresholds {μ : Measure ℝ}
    {rect : Set ℝ → Set ℝ → ENNReal} {K L : ℝ → Measure ℝ}
    (hK : Disintegrates μ rect K) (hL : Disintegrates μ rect L) :
    ∀ᵐ z ∂μ, ∀ q : ℚ, K z (Set.Iic (q : ℝ)) = L z (Set.Iic (q : ℝ)) := by
  exact ae_all_iff.mpr (fun q => hK.ae_on_event hL measurableSet_Iic)

theorem interval_inter_rat {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b)
    {S : Set ℝ} (hS : IsOpen S) (hxs : x ∈ S) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo a b ∧ (q : ℝ) ∈ S := by
  obtain ⟨y, hy⟩ := interval_inter_nonempty hab hx hS hxs
  have ho : IsOpen (Set.Ioo a b ∩ S) := isOpen_Ioo.inter hS
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho y hy
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show y < y + ε by linarith)
  have hqb : (q : ℝ) ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
    linarith
  exact ⟨q, hball hqb⟩

/-- Monotonicity of the arbitrary version's CDF and continuity of the reference
CDF extend agreement from rational thresholds to every interior threshold. -/
theorem cdf_agree_of_rat {P : Measure ℝ} [IsProbabilityMeasure P]
    {d : ℝ → ℝ} (hd : IsDensity d) (hc : Continuous (cdf d))
    (heq : ∀ q : ℚ, P (Set.Iic (q : ℝ)) = law d (Set.Iic (q : ℝ)))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (P (Set.Iic t)).toReal = cdf d t := by
  let F : ℝ → ℝ := fun x => (P (Set.Iic x)).toReal
  have hmono : Monotone F := by
    intro x y hxy
    exact ENNReal.toReal_mono (measure_ne_top P (Set.Iic y))
      (measure_mono (Set.Iic_subset_Iic.mpr hxy))
  have hagree (q : ℚ) (hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
      F (q : ℝ) = cdf d q := by
    unfold F
    rw [heq q, law_cdf hd hq]
  change F t = cdf d t
  refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
  · intro hlt
    have ho : IsOpen {x | cdf d x < F t} := isOpen_lt hc continuous_const
    obtain ⟨q, hq, hu⟩ := interval_inter_rat ht.2 (x := t) ⟨le_rfl, ht.2.le⟩ ho hlt
    have hle := hmono hq.1.le
    rw [hagree q ⟨(ht.1.trans hq.1).le, hq.2.le⟩] at hle
    exact (not_lt_of_ge hle) hu
  · intro hlt
    have ho : IsOpen {x | F t < cdf d x} := isOpen_lt continuous_const hc
    obtain ⟨q, hq, hu⟩ := interval_inter_rat ht.1 (x := t) ⟨ht.1.le, le_rfl⟩ ho hlt
    have hle := hmono hq.2.le
    rw [hagree q ⟨hq.1.le, (hq.2.trans ht.2).le⟩] at hle
    exact (not_lt_of_ge hle) hu

theorem integrated_agree_of_rat {P : Measure ℝ} [IsProbabilityMeasure P]
    {d : ℝ → ℝ} (hd : IsDensity d) (hc : Continuous (cdf d))
    (heq : ∀ q : ℚ, P (Set.Iic (q : ℝ)) = law d (Set.Iic (q : ℝ)))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    lawIntegratedCDF P t = lawIntegratedCDF (law d) t := by
  rw [law_integratedCDF hd (unit_closed ht), lawIntegratedCDF, integratedCDF,
    intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
  have hm : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) t)), x ∈ Set.Ioc (0 : ℝ) t :=
    ae_restrict_mem measurableSet_Ioc
  apply integral_congr_ae
  exact hm.mono (fun x hx => cdf_agree_of_rat hd hc heq ⟨hx.1, hx.2.trans_lt ht.2⟩)

/-- Every version has the same conditional integrated CDF on one set of full
observation probability, simultaneously for all interior thresholds. -/
theorem conditional_version_ae (r : Rule) {p e : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ e) (he1 : e ≤ 1)
    {μ : Measure ℝ} {rect : Set ℝ → Set ℝ → ENNReal} {K : ℝ → Measure ℝ}
    (hK : Disintegrates μ rect K)
    (hC : Disintegrates μ rect (condLaw r p (family e) (family e))) :
    ∀ᵐ z ∂μ, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      lawIntegratedCDF (K z) t = lawIntegratedCDF (condLaw r p (family e) (family e) z) t := by
  refine (hK.ae_on_rational_thresholds hC).mono ?_
  intro z hz t ht
  have hprob : IsProbabilityMeasure (K z) := hK.conditional_probability z
  have hrepr : ∃ d : ℝ → ℝ, condLaw r p (family e) (family e) z = law d ∧
      IsDensity d ∧ Continuous (cdf d) := by
    by_cases h : z ∈ Set.Icc (0 : ℝ) 1
    · refine ⟨condDens r p (family e) (family e) z, ?_,
        condDens_model_valid r hp hp1 he he1 h, ?_⟩
      · rw [condLaw, ite_eq_left h]
      · rw [condDens_model, cdf_model]
        exact continuous_cdfPoly _
    · refine ⟨typeDens 0, ?_, typeDens_valid le_rfl (by norm_num), ?_⟩
      · simp only [condLaw, ite_eq_right h, family]
      · rw [cdf_model]
        exact continuous_cdfPoly _
  obtain ⟨d, hdz, hd, hc⟩ := hrepr
  rw [hdz]
  apply integrated_agree_of_rat hd hc _ ht
  simpa only [hdz] using hz

/-- The requested direction of the weak risk order for actual conditional laws. -/
def LawTailOrder : Rule → Measure ℝ → Measure ℝ → Prop
  | .positive, s, m => LawRiskier s m
  | .negative, s, m => LawRiskier m s

theorem lawTailOrder_half (r : Rule) {P Q : Measure ℝ} (h : LawTailOrder r P Q) :
    directed r (lawIntegratedCDF P (1 / 2)) (lawIntegratedCDF Q (1 / 2)) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  cases r with
  | positive => exact h.2 (1 / 2) ht
  | negative => exact h.2 (1 / 2) ht

/-- The observations are two independent draws from the marginal. The order
is imposed for almost every tail and middle pair, with no pooling. -/
def PairwiseLawComparison (μ : Measure ℝ) (r : Rule) (K : ℝ → Measure ℝ)
    (a b : ℝ) : Prop :=
  ∀ᵐ x ∂(μ.prod μ), x.1 ∈ tails a b → x.2 ∈ Set.Ioo a b →
    LawTailOrder r (K x.1) (K x.2)

def halfFailures (r : Rule) (K : ℝ → Measure ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ tails a b ∧ x.2 ∈ Set.Ioo a b ∧
    ¬ directed r (lawIntegratedCDF (K x.1) (1 / 2)) (lawIntegratedCDF (K x.2) (1 / 2))}

/-- Allow any version of the conditional law and any admissible cutoffs. -/
def HasLawCutoffs (r : Rule) (μ : Measure ℝ) (rect : Set ℝ → Set ℝ → ENNReal) : Prop :=
  ∃ K : ℝ → Measure ℝ, Disintegrates μ rect K ∧
    ∃ a b : ℝ, Admissible μ a b ∧ PairwiseLawComparison μ r K a b

theorem positive_inter_ae {μ : Measure ℝ} {U G : Set ℝ}
    (hU : 0 < μ U) (hG : ∀ᵐ z ∂μ, z ∈ G) : 0 < μ (U ∩ G) := by
  have he : (U ∩ G : Set ℝ) =ᵐ[μ] U := by
    refine hG.mono ?_
    intro z hz
    exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
  rw [measure_congr he]
  exact hU

/-- A positive product mass of strict failures persists for every version.
Intersect each side of the violating rectangle with the full-probability set
on which the conditional statistic agrees with the explicit Bayes formula. -/
theorem version_violations_positive (r : Rule) {p e a b : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (he : 0 < e) (he1 : e ≤ 1)
    {rect : Set ℝ → Set ℝ → ENNReal} {K : ℝ → Measure ℝ}
    (hC : Disintegrates (marginal p (family e)) rect (condLaw r p (family e) (family e)))
    (hK : Disintegrates (marginal p (family e)) rect K)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    0 < ((marginal p (family e)).prod (marginal p (family e))) (halfFailures r K a b) := by
  let μ := marginal p (family e)
  let C := condLaw r p (family e) (family e)
  let G := {z | lawIntegratedCDF (K z) (1 / 2) = lawIntegratedCDF (C z) (1 / 2)}
  have hμ : IsProbabilityMeasure μ := hK.marginal_probability
  have hG : ∀ᵐ z ∂μ, z ∈ G := by
    refine (conditional_version_ae r hp hp1 he.le he1 hK hC).mono ?_
    intro z hz
    exact hz (1 / 2) (by constructor <;> norm_num)
  have hgood (z : ℝ) (hz : z ∈ G) :
      lawIntegratedCDF (K z) (1 / 2) = lawIntegratedCDF (C z) (1 / 2) := hz
  obtain ⟨U, V, hU, hV, hUn, hVn, hUT, hVM, hscore⟩ :=
    score_violation_rectangle he ha hab hb
  have hμU : 0 < μ (U ∩ G) := positive_inter_ae
    (marginal_open_positive hp hp1 he.le he1 hU hUn (hUT.trans (tails_subset ha hab hb))) hG
  have hμV : 0 < μ (V ∩ G) := positive_inter_ae
    (marginal_open_positive hp hp1 he.le he1 hV hVn (hVM.trans (middle_subset ha hb))) hG
  have hprod : 0 < (μ.prod μ) ((U ∩ G) ×ˢ (V ∩ G)) := by
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hμU.ne' hμV.ne')
  refine lt_of_lt_of_le hprod (measure_mono ?_)
  rintro ⟨s, m⟩ ⟨⟨hs, hsG⟩, ⟨hm, hmG⟩⟩
  refine ⟨hUT hs, hVM hm, ?_⟩
  change ¬ directed r (lawIntegratedCDF (K s) (1 / 2)) (lawIntegratedCDF (K m) (1 / 2))
  rw [hgood s hsG, hgood m hmG]
  intro ht
  have hs1 := unit_closed (tails_subset ha hab hb (hUT hs))
  have hm1 := unit_closed (middle_subset ha hb (hVM hm))
  exact (hscore s hs m hm).not_ge ((conditional_half_iff r hp hp1 he he1 hs1 hm1).mp ht)

theorem no_pairwise_of_halfFailures {r : Rule} {μ : Measure ℝ}
    {K : ℝ → Measure ℝ} {a b : ℝ}
    (hpos : 0 < (μ.prod μ) (halfFailures r K a b)) :
    ¬ PairwiseLawComparison μ r K a b := by
  intro hae
  unfold PairwiseLawComparison at hae
  refine hpos.ne' (measure_mono_null ?_ (ae_iff.mp hae))
  intro x hx h
  exact hx.2.2 (lawTailOrder_half r (h hx.1 hx.2.1))

/-- Failure for a specified conditioning direction. Existence of a conditional
kernel and positivity of all three regions are included to exclude vacuity. -/
structure DirectionFailure (r : Rule) (μ : Measure ℝ)
    (rect : Set ℝ → Set ℝ → ENNReal) : Prop where
  witness : ∃ K : ℝ → Measure ℝ, Disintegrates μ rect K
  admissible : ∀ a b : ℝ, 0 < a → a < b → b < 1 → Admissible μ a b
  positive_violations : ∀ K : ℝ → Measure ℝ, Disintegrates μ rect K →
    ∀ a b : ℝ, Admissible μ a b → 0 < (μ.prod μ) (halfFailures r K a b)
  no_cutoffs : ¬ HasLawCutoffs r μ rect

theorem model_direction_failure (r : Rule) {p e : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (he : 0 < e) (he1 : e ≤ 1)
    {rect : Set ℝ → Set ℝ → ENNReal}
    (hC : Disintegrates (marginal p (family e)) rect (condLaw r p (family e) (family e))) :
    DirectionFailure r (marginal p (family e)) rect := by
  have hv (K : ℝ → Measure ℝ) (hK : Disintegrates (marginal p (family e)) rect K)
      (a b : ℝ) (hcut : Admissible (marginal p (family e)) a b) :
      0 < ((marginal p (family e)).prod (marginal p (family e))) (halfFailures r K a b) :=
    version_violations_positive r hp hp1 he he1 hC hK hcut.1 hcut.2.1 hcut.2.2.1
  refine ⟨⟨_, hC⟩, ?_, hv, ?_⟩
  · intro a b ha hab hb
    exact model_admissible hp hp1 he.le he1 ha hab hb
  · rintro ⟨K, hK, a, b, hcut, hae⟩
    exact no_pairwise_of_halfFailures (hv K hK a b hcut) hae

/-- The same joint measure gives the two conditioning directions. Each
conclusion independently quantifies over its conditional versions and cutoffs. -/
theorem model_both_directions (r : Rule) {p e : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (he : 0 < e) (he1 : e ≤ 1) :
    IsProbabilityMeasure (jointLaw r p (family e) (family e)) ∧
    DirectionFailure r (marginal p (family e))
      (fun S T => jointLaw r p (family e) (family e) (S ×ˢ T)) ∧
    DirectionFailure r (marginal p (family e))
      (fun S T => jointLaw r p (family e) (family e) (T ×ˢ S)) := by
  have hs := family_positiveSide he.le he1
  exact ⟨jointLaw_probability r hp hp1 hs hs,
    model_direction_failure r hp hp1 he he1 (disintegrates_first r hp hp1 hs hs),
    model_direction_failure r hp hp1 he he1 (disintegrates_second r hp hp1 hs hs)⟩

end FE231

end



noncomputable section

namespace FE231

open MeasureTheory

/-- Both primitive laws put their entire probability on the trait interval. -/
theorem law_on_unit {d : ℝ → ℝ} (hd : IsDensity d) :
    law d (Set.Icc (0 : ℝ) 1) = 1 := by
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ hz => ⟨hz.1.le, hz.2⟩
  have hu : eventMass d (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [eventMass, unitVol, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_self_of_subset_right hsub]
    have h := hd.2.2
    rw [cdf, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h
  rw [law_eventMass hd measurableSet_Icc, hu, ENNReal.ofReal_one]

open Polynomial in
theorem typeDens_polynomial (e : ℝ) :
    ∃ P : Polynomial ℝ, ∀ z : ℝ, P.eval z = typeDens e z := by
  let u : Polynomial ℝ := X * (1 - X)
  let v : Polynomial ℝ := u * (1 - C 2 * X)
  let d : Polynomial ℝ := C 3 * v ^ 2 * (1 - C 6 * u) * (1 - C 135 * v ^ 2)
  refine ⟨C (5 / 6) + u + C e * d, ?_⟩
  intro z
  simp only [d, v, u, eval_add, eval_sub, eval_mul, eval_pow, eval_C,
    eval_X, eval_one, typeDens, delta, twist, shape]

/-- An exact first-order expansion with a continuous quadratic remainder.
The remainder is bounded uniformly over pairs of points in the unit interval. -/
def HasExpansion (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ d : ℝ → ℝ, Continuous d ∧
    ∃ R : ℝ × ℝ → ℝ, Continuous R ∧
      ∀ x y : ℝ, f y = f x + (y - x) * (d x + (y - x) * R (x, y))

theorem HasExpansion.const (c : ℝ) : HasExpansion (fun _ => c) := by
  refine ⟨continuous_const, fun _ => 0, continuous_const,
    fun _ => 0, continuous_const, ?_⟩
  intro x y
  ring

theorem HasExpansion.identity : HasExpansion (fun x : ℝ => x) := by
  refine ⟨continuous_id, fun _ => 1, continuous_const,
    fun _ => 0, continuous_const, ?_⟩
  intro x y
  ring

theorem HasExpansion.sub {f g : ℝ → ℝ} (hf : HasExpansion f) (hg : HasExpansion g) :
    HasExpansion (fun x => f x - g x) := by
  obtain ⟨hfc, d, hd, A, hA, ef⟩ := hf
  obtain ⟨hgc, k, hk, B, hB, eg⟩ := hg
  refine ⟨hfc.sub hgc, fun x => d x - k x, hd.sub hk,
    fun p => A p - B p, hA.sub hB, ?_⟩
  intro x y
  dsimp only
  rw [ef x y, eg x y]
  ring

theorem HasExpansion.mul {f g : ℝ → ℝ} (hf : HasExpansion f) (hg : HasExpansion g) :
    HasExpansion (fun x => f x * g x) := by
  obtain ⟨hfc, d, hd, A, hA, ef⟩ := hf
  obtain ⟨hgc, k, hk, B, hB, eg⟩ := hg
  refine ⟨hfc.mul hgc, fun x => d x * g x + f x * k x,
    (hd.mul hgc).add (hfc.mul hk),
    fun p => A p * g p.1 + f p.1 * B p +
      (d p.1 + (p.2 - p.1) * A p) * (k p.1 + (p.2 - p.1) * B p),
    ?_, ?_⟩
  · fun_prop
  · intro x y
    dsimp only
    rw [ef x y, eg x y]
    ring

theorem HasExpansion.square {f : ℝ → ℝ} (hf : HasExpansion f) :
    HasExpansion (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem delta_expansion : HasExpansion delta := by
  have hi := HasExpansion.identity
  have h1 := HasExpansion.const (1 : ℝ)
  have hu : HasExpansion shape := hi.mul (h1.sub hi)
  have hv : HasExpansion twist := hu.mul (h1.sub ((HasExpansion.const 2).mul hi))
  have hv2 := hv.square
  exact (((HasExpansion.const 3).mul hv2).mul
    (h1.sub ((HasExpansion.const 6).mul hu))).mul
    (h1.sub ((HasExpansion.const 135).mul hv2))

/-- Choose a single positive perturbation small enough to preserve strict
concavity. The baseline density has quadratic remainder exactly minus one. -/
theorem concave_parameters :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧
      StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (typeDens e) ∧
      StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (typeDens 0) := by
  obtain ⟨_, d, _, R, hR, hδ⟩ := delta_expansion
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hcomp.image hR).bddAbove
  have hcon (e : ℝ) (he : 0 ≤ e) (heM : e * M < 1) :
      StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (typeDens e) := by
    have htan (z x : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1)
        (hx : x ∈ Set.Icc (0 : ℝ) 1) (hne : x ≠ z) :
        typeDens e x < typeDens e z + (1 - 2 * z + e * d z) * (x - z) := by
      have hb : R (z, x) ≤ M := hM ⟨(z, x), ⟨hz, hx⟩, rfl⟩
      have hlt : e * R (z, x) < 1 :=
        (mul_le_mul_of_nonneg_left hb he).trans_lt heM
      have hsq : 0 < (x - z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      apply sub_pos.mp
      rw [show typeDens e z + (1 - 2 * z + e * d z) * (x - z) - typeDens e x =
          (1 - e * R (z, x)) * (x - z) ^ 2 by
        unfold typeDens shape
        rw [hδ z x]
        ring]
      exact mul_pos (sub_pos.mpr hlt) hsq
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    change a * typeDens e x + b * typeDens e y < typeDens e (a * x + b * y)
    let z := a * x + b * y
    have hz : z ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1), ?_⟩
      change a * x + b * y ≤ 1
      linarith only [hab, mul_le_mul_of_nonneg_left hx.2 ha.le,
        mul_le_mul_of_nonneg_left hy.2 hb.le]
    have hxz : x ≠ z := by
      apply sub_ne_zero.mp
      rw [show x - z = b * (x - y) by
        dsimp [z]
        rw [show a = 1 - b by linarith only [hab]]
        ring]
      exact mul_ne_zero hb.ne' (sub_ne_zero.mpr hxy)
    have hyz : y ≠ z := by
      apply sub_ne_zero.mp
      rw [show y - z = a * (y - x) by
        dsimp [z]
        rw [show b = 1 - a by linarith only [hab]]
        ring]
      exact mul_ne_zero ha.ne' (sub_ne_zero.mpr hxy.symm)
    have hline (A D : ℝ) :
        a * (A + D * (x - z)) + b * (A + D * (y - z)) = A := by
      calc
        _ = (a + b) * A + D * ((a * x + b * y) - (a + b) * z) := by ring
        _ = A := by simp only [hab, one_mul, z, sub_self, mul_zero, add_zero]
    exact lt_of_lt_of_eq
      (add_lt_add (mul_lt_mul_of_pos_left (htan z x hz hx hxz) ha)
        (mul_lt_mul_of_pos_left (htan z y hz hy hyz) hb))
      (hline _ _)
  have hden : 0 < 1 + |M| := by positivity
  have he : 0 < 1 / (1 + |M|) := div_pos zero_lt_one hden
  have he1 : 1 / (1 + |M|) ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    linarith [abs_nonneg M]
  have heM : 1 / (1 + |M|) * M < 1 := by
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_lt_iff₀ hden).mpr
    linarith [le_abs_self M]
  exact ⟨_, he, he1, hcon _ he.le heM, hcon 0 le_rfl (by norm_num)⟩

/-- The primitive hypotheses on an arbitrary population. -/
def RiskOrderedSide (g : Side) : Prop :=
  (∀ i : ExAnte, IsDensity (g i)) ∧
  LawRiskier (law (g .low)) (law (g .high))

/-- The proposed guarantee at a specified high share and matching rule.
The two conditioning directions can choose versions and cutoffs independently. -/
def Guaranteed (γ : ℝ) (r : Rule) : Prop :=
  ∀ g f : Side, RiskOrderedSide g → RiskOrderedSide f →
    HasLawCutoffs r (marginal (1 - γ) g)
      (fun S T => jointLaw r (1 - γ) g f (S ×ˢ T)) ∧
    HasLawCutoffs r (marginal (1 - γ) f)
      (fun S T => jointLaw r (1 - γ) g f (T ×ˢ S))

def CrossesAtHalf (g : Side) : Prop :=
  (∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), cdf (g .high) z < cdf (g .low) z) ∧
  cdf (g .low) (1 / 2) = cdf (g .high) (1 / 2) ∧
  (∀ z ∈ Set.Ioo (1 / 2 : ℝ) 1, cdf (g .low) z < cdf (g .high) z)

end FE231

open FE231 MeasureTheory

/-- Disproof of the binary pairwise conjecture preceding Proposition 2 of
Chade and Eeckhout, Stochastic Sorting. A fixed pair of strictly positive,
strictly concave polynomial densities works on both sides for every high
share. Each direction of each matching rule fails for every conditional
version and every admissible partition, with positive product probability. -/
theorem resolution :
    ∃ g : Side, PositiveSide g ∧
      (∀ i : ExAnte, IsProbabilityMeasure (law (g i)) ∧
        law (g i) (Set.Icc (0 : ℝ) 1) = 1 ∧
        (∃ P : Polynomial ℝ, ∀ z : ℝ, P.eval z = g i z) ∧
        StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (g i)) ∧
      LawRiskier (law (g .low)) (law (g .high)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        lawIntegratedCDF (law (g .high)) t < lawIntegratedCDF (law (g .low)) t) ∧
      CrossesAtHalf g ∧
      ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ r : Rule,
        (rankLaw (rankSet .positive (1 - γ) .high)).toReal = γ ∧
        (rankLaw (rankSet r (1 - γ) .high)).toReal = γ ∧
        IsProbabilityMeasure (jointLaw r (1 - γ) g g) ∧
        DirectionFailure r (marginal (1 - γ) g)
          (fun S T => jointLaw r (1 - γ) g g (S ×ˢ T)) ∧
        DirectionFailure r (marginal (1 - γ) g)
          (fun S T => jointLaw r (1 - γ) g g (T ×ˢ S)) ∧
        ¬ Guaranteed γ r := by
  obtain ⟨e, he, he1, hL, hH⟩ := concave_parameters
  have hs := family_positiveSide he.le he1
  have hr := family_law_risk he.le he1
  refine ⟨family e, hs, ?_, hr, ?_, model_cdf_crossing he, ?_⟩
  · intro i
    refine ⟨law_probability (hs.density i), law_on_unit (hs.density i), ?_⟩
    cases i with
    | low => exact ⟨typeDens_polynomial e, hL⟩
    | high => exact ⟨typeDens_polynomial 0, hH⟩
  · intro t ht
    rw [law_integratedCDF (hs.density .high) (unit_closed ht),
      law_integratedCDF (hs.density .low) (unit_closed ht)]
    exact model_strict_gap he ht
  · intro γ hγ hγ1 r
    have hp : 0 < 1 - γ := sub_pos.mpr hγ1
    have hp1 : 1 - γ < 1 := by linarith
    have hshare (u : Rule) : (rankLaw (rankSet u (1 - γ) .high)).toReal = γ := by
      rw [rank_marginal u hp hp1 .high]
      change 1 - (1 - γ) = γ
      ring
    obtain ⟨hj, hfirst, hsecond⟩ := model_both_directions r hp hp1 he he1
    refine ⟨hshare .positive, hshare r, hj, hfirst, hsecond, ?_⟩
    intro h
    have hok : RiskOrderedSide (family e) := ⟨hs.density, hr⟩
    exact hfirst.no_cutoffs (h (family e) (family e) hok hok).1

#print axioms resolution

end

