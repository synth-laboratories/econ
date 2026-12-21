
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace FE266

open Set MeasureTheory

/-!
The equilibrium law is the one stipulated in the question, attributed to
Nutz and Zhang, Reward Design in Risk-Taking Contests, equations (3.1)–(3.4).
Prize coordinates use zero-based indices. The economic ranks k and cutoff
sizes j use one-based indices.
-/

abbrev Prize (n : ℕ) := Fin n → ℝ

def Admissible (n k : ℕ) (x₀ σ μ : ℝ) : Prop :=
  2 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 1 ∧ 0 < x₀ ∧ 0 < σ ∧ 0 < μ ∧
    μ < σ ^ 2 / (2 * x₀) * Real.log ((n : ℝ) / ((n : ℝ) - 1))

def Feasible {n : ℕ} (R : Prize n) : Prop :=
  Antitone R ∧ (∀ i : Fin n, i.val + 1 = n → R i = 0) ∧
    (∑ i : Fin n, R i) = 1

def cutoff (n j : ℕ) : Prize n :=
  fun i => if i.val < j then (1 : ℝ) / j else 0

def g {n : ℕ} (R : Prize n) (y : ℝ) : ℝ :=
  ∑ i : Fin n, R i * (Nat.choose (n - 1) i.val : ℝ) *
    y ^ (n - 1 - i.val) * (1 - y) ^ i.val

def negLog (z : ℝ) : ℝ := -Real.log (1 - z)

def exposure (n : ℕ) (x₀ σ μ : ℝ) : ℝ :=
  (n : ℝ) * (1 - Real.exp (-2 * μ * x₀ / σ ^ 2))

def performance {n : ℕ} (x₀ σ μ : ℝ) (R : Prize n) (u : ℝ) : ℝ :=
  σ ^ 2 / (2 * μ) * negLog (exposure n x₀ σ μ * g R u)

theorem performance_formula {n : ℕ} (x₀ σ μ : ℝ) (R : Prize n) (u : ℝ) :
    performance x₀ σ μ R u =
      -(σ ^ 2) / (2 * μ) * Real.log
        (1 + (n : ℝ) * (Real.exp (-2 * μ * x₀ / σ ^ 2) - 1) * g R u) := by
  unfold performance negLog exposure
  rw [show 1 - (n : ℝ) * (1 - Real.exp (-2 * μ * x₀ / σ ^ 2)) * g R u =
      1 + (n : ℝ) * (Real.exp (-2 * μ * x₀ / σ ^ 2) - 1) * g R u by ring]
  ring

/-- The zero-based descending order statistic, by inserting the head into
    the ranked tail. At the last rank the insertion takes the minimum. -/
def orderValue : List ℝ → ℕ → ℝ
  | [], _ => 0
  | [x], _ => x
  | x :: y :: ys, 0 => max x (orderValue (y :: ys) 0)
  | x :: y :: ys, r + 1 =>
      if r = ys.length then min x (orderValue (y :: ys) r)
      else max (min x (orderValue (y :: ys) r)) (orderValue (y :: ys) (r + 1))

/-- Iterated expectation over n independent uniform draws on [0,1].
    Each integral has unit mass. -/
def iidMean : ℕ → (List ℝ → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F => iidMean n (fun xs => ∫ u in (0 : ℝ)..1, F (u :: xs))

def objective {n : ℕ} (k : ℕ) (x₀ σ μ : ℝ) (R : Prize n) : ℝ :=
  iidMean n (fun us => orderValue (us.map (performance x₀ σ μ R)) (k - 1))

/-- The existence reading permits ties between optimal prize vectors. -/
def LowerCutoffConjecture : Prop :=
  ∀ (n k : ℕ) (x₀ σ μ : ℝ), Admissible n k x₀ σ μ →
    ∃ j : ℕ, k ≤ j ∧ j ≤ n - 1 ∧ Feasible (cutoff n j) ∧
      ∀ R : Prize n, Feasible R →
        objective k x₀ σ μ R ≤ objective k x₀ σ μ (cutoff n j)

/-! The four-player parameter tuple and the feasible challenger. -/

def wealth : ℝ := Real.log (400 / 301)

theorem wealth_pos : 0 < wealth := by
  exact Real.log_pos (by norm_num)

theorem example_admissible : Admissible 4 2 wealth 1 (1 / 2) := by
  have h : wealth < Real.log (4 / 3) := by
    exact Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨by decide, by decide, by decide, wealth_pos, by norm_num,
    by norm_num, ?_⟩
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ (mul_pos (by norm_num) wealth_pos)).2
  norm_num
  linarith

theorem example_exposure : exposure 4 wealth 1 (1 / 2) = 99 / 100 := by
  unfold exposure wealth
  rw [show -2 * (1 / 2 : ℝ) * Real.log (400 / 301) / 1 ^ 2 =
        -Real.log (400 / 301) by ring,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 400 / 301)]
  norm_num

theorem example_performance (R : Prize 4) (u : ℝ) :
    performance wealth 1 (1 / 2) R u = negLog (99 / 100 * g R u) := by
  unfold performance
  rw [example_exposure]
  norm_num

theorem first_feasible : Feasible (cutoff 4 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    change i.val ≤ j.val at hij
    simp only [cutoff]
    split_ifs <;> norm_num
    omega
  · intro i hi
    simp [cutoff, show ¬i.val < 1 by omega]
  · norm_num [cutoff, Fin.sum_univ_succ]

def gTwo (y : ℝ) : ℝ := 3 / 2 * y ^ 2 - y ^ 3

def gThree (y : ℝ) : ℝ := y - y ^ 2 + y ^ 3 / 3

theorem g_first (y : ℝ) : g (cutoff 4 1) y = y ^ 3 := by
  norm_num [g, cutoff, Fin.sum_univ_succ, Nat.choose]

theorem g_second (y : ℝ) : g (cutoff 4 2) y = gTwo y := by
  norm_num [g, cutoff, Fin.sum_univ_succ, Nat.choose, gTwo]
  ring

theorem g_third (y : ℝ) : g (cutoff 4 3) y = gThree y := by
  norm_num [g, cutoff, Fin.sum_univ_succ, Nat.choose, gThree]
  ring

/-! Polynomial certificates for the logarithm. Their derivative errors
    factor into products of elementary nonnegative quantities. -/

def lowerPoly (z : ℝ) : ℝ := z + z ^ 2 / 2 + z ^ 4

def upperPoly (z : ℝ) : ℝ := (26 * z + 6 * z ^ 2 + 24 * z ^ 3) / 25

theorem negLog_deriv (x : ℝ) (hx : x < 1) :
    HasDerivAt negLog (1 / (1 - x)) x := by
  unfold negLog
  convert (((hasDerivAt_id' x).const_sub (1 : ℝ)).log
    (sub_ne_zero.mpr hx.ne')).neg using 1
  ring

theorem lowerPoly_deriv (x : ℝ) :
    HasDerivAt lowerPoly (1 + x + 4 * x ^ 3) x := by
  have d := hasDerivAt_id' x
  unfold lowerPoly
  convert (d.add ((d.pow 2).div_const 2)).add (d.pow 4) using 1
  norm_num

theorem upperPoly_deriv (x : ℝ) :
    HasDerivAt upperPoly ((26 + 12 * x + 72 * x ^ 2) / 25) x := by
  have d := hasDerivAt_id' x
  unfold upperPoly
  convert (((d.const_mul 26).add ((d.pow 2).const_mul 6)).add
    ((d.pow 3).const_mul 24)).div_const 25 using 1
  norm_num
  ring

theorem monotoneOn_of_certificate {f d : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (hn : ∀ x ∈ Icc a b, 0 ≤ d x) : MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hn x (interior_subset hx)

theorem lowerPoly_le_negLog {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    lowerPoly z ≤ negLog z := by
  have hm : MonotoneOn (fun x => negLog x - lowerPoly x) (Icc 0 z) := by
    refine monotoneOn_of_certificate
      (d := fun x => 1 / (1 - x) - (1 + x + 4 * x ^ 3)) ?_ ?_
    · intro x hx
      exact (negLog_deriv x (lt_of_le_of_lt hx.2 hz')).sub (lowerPoly_deriv x)
    · intro x hx
      have hp : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx.2 hz')
      rw [sub_nonneg, le_div_iff₀ hp]
      nlinarith only [sq_nonneg (x * (1 - 2 * x))]
  have h : negLog 0 - lowerPoly 0 ≤ negLog z - lowerPoly z :=
    hm ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
  rw [show negLog 0 - lowerPoly 0 = 0 by norm_num [negLog, lowerPoly]] at h
  exact sub_nonneg.mp h

theorem negLog_le_upperPoly {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) :
    negLog z ≤ upperPoly z := by
  have hm : MonotoneOn (fun x => upperPoly x - negLog x) (Icc 0 z) := by
    refine monotoneOn_of_certificate
      (d := fun x => (26 + 12 * x + 72 * x ^ 2) / 25 - 1 / (1 - x)) ?_ ?_
    · intro x hx
      have h : x < 1 := by linarith [hx.2]
      exact (upperPoly_deriv x).sub (negLog_deriv x h)
    · intro x hx
      have hp : 0 < 1 - x := by linarith [hx.2]
      have ha : 0 ≤ 1 - 2 * x := by linarith [hx.2]
      rw [sub_nonneg, div_le_iff₀ hp]
      nlinarith only [mul_nonneg ha (sq_nonneg (1 - 6 * x))]
  have h : upperPoly 0 - negLog 0 ≤ upperPoly z - negLog z :=
    hm ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
  rw [show upperPoly 0 - negLog 0 = 0 by norm_num [negLog, upperPoly]] at h
  exact sub_nonneg.mp h




/-! The second-largest rank density and exact polynomial integration. -/

def density4 (x : ℝ) : ℝ := 12 * x ^ 2 * (1 - x)

def rankMean (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, density4 x * f x

theorem density4_cont : Continuous density4 := by
  unfold density4
  fun_prop

theorem intOfCont {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable a b

theorem unit_congr {f g : ℝ → ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..1, g x := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  exact h x hx

theorem rankMean_mono {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x) :
    rankMean f ≤ rankMean g := by
  have hi (p : ℝ → ℝ) (hp : ContinuousOn p (Icc 0 1)) :
      IntervalIntegrable (fun x => density4 x * p x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact density4_cont.continuousOn.mul hp
  unfold rankMean
  apply intervalIntegral.integral_mono_on zero_le_one (hi f hf) (hi g hg)
  intro x hx
  exact mul_le_mul_of_nonneg_left (h x hx)
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg x)) (sub_nonneg.mpr hx.2))

theorem pow_succ_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := by
  have hd := (hasDerivAt_id' x).pow (n + 1)
  simp at hd
  exact hd

theorem unit_pow (n : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ n) = 1 / ((n : ℝ) + 1) := by
  have hc : Continuous (fun x : ℝ => ((n : ℝ) + 1) * x ^ n) := by fun_prop
  have h : (∫ x in (0 : ℝ)..1, ((n : ℝ) + 1) * x ^ n) =
      (1 : ℝ) ^ (n + 1) - (0 : ℝ) ^ (n + 1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x ^ (n + 1))
      (fun x _ => pow_succ_deriv n x) (intOfCont hc 0 1)
  rw [intervalIntegral.integral_const_mul, one_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero] at h
  apply (eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)).2
  rw [mul_comm]
  exact h

def moment (n : ℕ) : ℝ :=
  12 * (1 / (((n + 2 : ℕ) : ℝ) + 1) - 1 / (((n + 3 : ℕ) : ℝ) + 1))

structure Certified (p : ℝ → ℝ) (a : ℝ) : Prop where
  cont : Continuous p
  value : rankMean p = a

theorem monomial_cert (n : ℕ) : Certified (fun x => x ^ n) (moment n) := by
  refine ⟨by fun_prop, ?_⟩
  have he : (fun x : ℝ => density4 x * x ^ n) =
      (fun x : ℝ => 12 * (x ^ (n + 2) - x ^ (n + 3))) := by
    funext x
    unfold density4
    rw [pow_add x n 2, pow_add x n 3]
    ring
  have hc₂ : Continuous (fun x : ℝ => x ^ (n + 2)) := by fun_prop
  have hc₃ : Continuous (fun x : ℝ => x ^ (n + 3)) := by fun_prop
  unfold rankMean moment
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intOfCont hc₂ 0 1) (intOfCont hc₃ 0 1),
    unit_pow, unit_pow]

theorem Certified.add {p q : ℝ → ℝ} {a b : ℝ}
    (hp : Certified p a) (hq : Certified q b) :
    Certified (fun x => p x + q x) (a + b) := by
  refine ⟨hp.cont.add hq.cont, ?_⟩
  rw [← hp.value, ← hq.value]
  unfold rankMean
  have hp' : Continuous (fun x => density4 x * p x) := density4_cont.mul hp.cont
  have hq' : Continuous (fun x => density4 x * q x) := density4_cont.mul hq.cont
  rw [← intervalIntegral.integral_add (intOfCont hp' 0 1) (intOfCont hq' 0 1)]
  apply unit_congr
  intro x _
  exact mul_add _ _ _

theorem Certified.scale {p : ℝ → ℝ} {a : ℝ}
    (hp : Certified p a) (c : ℝ) :
    Certified (fun x => c * p x) (c * a) := by
  refine ⟨continuous_const.mul hp.cont, ?_⟩
  rw [← hp.value]
  unfold rankMean
  rw [← intervalIntegral.integral_const_mul]
  apply unit_congr
  intro x _
  ring

theorem Certified.transfer {p q : ℝ → ℝ} {a b : ℝ}
    (hp : Certified p a) (he : ∀ x, q x = p x) (hv : a = b) :
    Certified q b := by
  rw [funext he, ← hv]
  exact hp

theorem term_cert (c : ℝ) (n : ℕ) :
    Certified (fun x => c * x ^ n) (c * moment n) :=
  (monomial_cert n).scale c

theorem lower_first_cert :
    Certified (fun x => lowerPoly (99 / 100 * x ^ 3))
      (5547177207 / 14000000000) := by
  have h := ((term_cert (99 / 100) 3).add
    (term_cert ((99 / 100) ^ 2 / 2) 6)).add (term_cert ((99 / 100) ^ 4) 12)
  refine h.transfer ?_ ?_
  · intro x
    unfold lowerPoly
    ring
  · norm_num [moment]

theorem upper_certificate {p : ℝ → ℝ} {a b c : ℝ}
    (h₁ : Certified p a) (h₂ : Certified (fun x => p x ^ 2) b)
    (h₃ : Certified (fun x => p x ^ 3) c) :
    Certified (fun x => upperPoly (99 / 100 * p x))
      ((26 * (99 / 100) * a + 6 * (99 / 100) ^ 2 * b +
        24 * (99 / 100) ^ 3 * c) / 25) := by
  have h := (((h₁.scale (26 * (99 / 100))).add
    (h₂.scale (6 * (99 / 100) ^ 2))).add
    (h₃.scale (24 * (99 / 100) ^ 3))).scale (1 / 25)
  refine h.transfer ?_ ?_
  · intro x
    unfold upperPoly
    ring
  · ring

set_option maxHeartbeats 800000 in
theorem upper_two_cert :
    Certified (fun x => upperPoly (99 / 100 * gTwo x))
      (4475122443 / 11375000000) := by
  have h₁ : Certified gTwo (11 / 35) := by
    refine ((term_cert (3 / 2) 2).add (term_cert (-1) 3)).transfer ?_ ?_
    · intro x
      unfold gTwo
      ring
    · norm_num [moment]
  have h₂ : Certified (fun x => gTwo x ^ 2) (97 / 840) := by
    have h := ((term_cert (9 / 4) 4).add (term_cert (-3) 5)).add (term_cert 1 6)
    refine h.transfer ?_ ?_
    · intro x
      unfold gTwo
      ring
    · norm_num [moment]
  have h₃ : Certified (fun x => gTwo x ^ 3) (131 / 2860) := by
    have a := (term_cert (27 / 8) 6).add (term_cert (-27 / 4) 7)
    have b := (term_cert (9 / 2) 8).add (term_cert (-1) 9)
    refine (a.add b).transfer ?_ ?_
    · intro x
      unfold gTwo
      ring
    · norm_num [moment]
  exact (upper_certificate h₁ h₂ h₃).transfer (fun _ => rfl) (by norm_num)

set_option maxHeartbeats 800000 in
theorem upper_three_cert :
    Certified (fun x => upperPoly (99 / 100 * gThree x))
      (249289491 / 710937500) := by
  have h₁ : Certified gThree (31 / 105) := by
    have h := ((term_cert 1 1).add (term_cert (-1) 2)).add (term_cert (1 / 3) 3)
    refine h.transfer ?_ ?_
    · intro x
      unfold gThree
      ring
    · norm_num [moment]
  have h₂ : Certified (fun x => gThree x ^ 2) (169 / 1890) := by
    have a := ((term_cert 1 2).add (term_cert (-2) 3)).add (term_cert (5 / 3) 4)
    have b := (term_cert (-2 / 3) 5).add (term_cert (1 / 9) 6)
    refine (a.add b).transfer ?_ ?_
    · intro x
      unfold gThree
      ring
    · norm_num [moment]
  have h₃ : Certified (fun x => gThree x ^ 3) (7439 / 270270) := by
    have a := ((term_cert 1 3).add (term_cert (-3) 4)).add (term_cert 4 5)
    have b := ((term_cert (-3) 6).add (term_cert (4 / 3) 7)).add
      (term_cert (-1 / 3) 8)
    refine ((a.add b).add (term_cert (1 / 27) 9)).transfer ?_ ?_
    · intro x
      unfold gThree
      ring
    · norm_num [moment]
  exact (upper_certificate h₁ h₂ h₃).transfer (fun _ => rfl) (by norm_num)

/-! Monotonicity and the logarithm domain for the three prize choices. -/

structure Curve (p : ℝ → ℝ) : Prop where
  cont : Continuous p
  mono : MonotoneOn p (Icc 0 1)
  origin : p 0 = 0
  cap : p 1 ≤ 1

theorem curve_one : Curve (fun x => x ^ 3) := by
  refine ⟨by fun_prop, ?_, by norm_num, by norm_num⟩
  intro x hx y _ hxy
  exact pow_le_pow_left₀ hx.1 hxy 3

theorem curve_two : Curve gTwo := by
  refine ⟨by unfold gTwo; fun_prop, ?_, by norm_num [gTwo], by norm_num [gTwo]⟩
  refine monotoneOn_of_certificate (d := fun x => 3 * x * (1 - x)) ?_ ?_
  · intro x _
    have d := hasDerivAt_id' x
    unfold gTwo
    convert ((d.pow 2).const_mul (3 / 2)).sub (d.pow 3) using 1
    norm_num
    ring
  · intro x hx
    exact mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2)

theorem curve_three : Curve gThree := by
  refine ⟨by unfold gThree; fun_prop, ?_, by norm_num [gThree], by norm_num [gThree]⟩
  refine monotoneOn_of_certificate (d := fun x => (1 - x) ^ 2) ?_ ?_
  · intro x _
    have d := hasDerivAt_id' x
    unfold gThree
    convert (d.sub (d.pow 2)).add ((d.pow 3).div_const 3) using 1
    norm_num
    ring
  · intro x _
    exact sq_nonneg _

def pay (p : ℝ → ℝ) (x : ℝ) : ℝ := negLog (99 / 100 * p x)

theorem Curve.bounds {p : ℝ → ℝ} (hp : Curve p) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ 99 / 100 * p x ∧ 99 / 100 * p x ≤ p 1 := by
  have h₀ : p 0 ≤ p x := hp.mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have h₁ : p x ≤ p 1 := hp.mono hx ⟨zero_le_one, le_rfl⟩ hx.2
  rw [hp.origin] at h₀
  constructor <;> linarith

theorem Curve.lt_one {p : ℝ → ℝ} (hp : Curve p) {x : ℝ} (hx : x ∈ Icc 0 1) :
    99 / 100 * p x < 1 := by
  have h₁ : p x ≤ p 1 := hp.mono hx ⟨zero_le_one, le_rfl⟩ hx.2
  linarith [hp.cap]

theorem Curve.pay_cont {p : ℝ → ℝ} (hp : Curve p) :
    ContinuousOn (pay p) (Icc 0 1) := by
  let q : ℝ → ℝ := fun y => 99 / 100 * p y
  have hc : Continuous q := by
    unfold q
    exact continuous_const.mul hp.cont
  intro x hx
  have hn : ContinuousAt negLog (q x) := (negLog_deriv _ (hp.lt_one hx)).continuousAt
  have hcomp : ContinuousAt (negLog ∘ q) x := hn.comp hc.continuousAt
  exact hcomp.continuousWithinAt

theorem Curve.pay_mono {p : ℝ → ℝ} (hp : Curve p) :
    MonotoneOn (pay p) (Icc 0 1) := by
  intro x hx y hy hxy
  have he : 99 / 100 * p x ≤ 99 / 100 * p y :=
    mul_le_mul_of_nonneg_left (hp.mono hx hy hxy) (by norm_num)
  exact neg_le_neg (Real.log_le_log (sub_pos.mpr (hp.lt_one hy))
    (sub_le_sub_left he 1))

theorem rank_first_gt : 79 / 200 < rankMean (pay (fun x => x ^ 3)) := by
  refine lt_of_lt_of_le ?_ (rankMean_mono lower_first_cert.cont.continuousOn
    curve_one.pay_cont ?_)
  · rw [lower_first_cert.value]
    norm_num
  · intro x hx
    exact lowerPoly_le_negLog (curve_one.bounds hx).1 (curve_one.lt_one hx)

theorem rank_upper {p : ℝ → ℝ} (hp : Curve p) (hcap : p 1 ≤ 1 / 2)
    {a : ℝ} (hc : Certified (fun x => upperPoly (99 / 100 * p x)) a) :
    rankMean (pay p) ≤ a := by
  rw [← hc.value]
  apply rankMean_mono hp.pay_cont hc.cont.continuousOn
  intro x hx
  exact negLog_le_upperPoly (hp.bounds hx).1 ((hp.bounds hx).2.trans hcap)

theorem rank_two_lt : rankMean (pay gTwo) < 79 / 200 := by
  exact lt_of_le_of_lt (rank_upper curve_two (by norm_num [gTwo]) upper_two_cert)
    (by norm_num)

theorem rank_three_lt : rankMean (pay gThree) < 79 / 200 := by
  exact lt_of_le_of_lt (rank_upper curve_three (by norm_num [gThree]) upper_three_cert)
    (by norm_num)

/-! Derivation of the rank law from the stipulated independent draws.

For a fixed existing maximum t, integrating one new uniform draw gives
boost f t. The paired calculation also keeps the second largest value.
All identities include equality cases between observations.
-/

def primitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, f u

def boost (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * f t + (primitive f 1 - primitive f t)

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x := by
  unfold primitive
  apply intervalIntegral.integral_hasDerivAt_right (intOfCont hf 0 x)
  · apply hf.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact hf.continuousAt

theorem primitive_cont {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (primitive f) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (primitive_deriv hf x).continuousAt

theorem boost_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (boost f) := by
  exact (continuous_id.mul hf).add (continuous_const.sub (primitive_cont hf))

theorem boost_zero (f : ℝ → ℝ) :
    boost f 0 = ∫ x in (0 : ℝ)..1, f x := by
  simp [boost, primitive]

theorem mean_max {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    (∫ x in (0 : ℝ)..1, f (max x t)) = boost f t := by
  have hc : Continuous (fun x => f (max x t)) :=
    hf.comp (continuous_id.max continuous_const)
  have ha : (∫ x in (0 : ℝ)..t, f (max x t)) =
      ∫ _x in (0 : ℝ)..t, f t := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    exact congrArg f (max_eq_right hx.2)
  have hb : (∫ x in t..1, f (max x t)) = ∫ x in t..1, f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.2] at hx
    exact congrArg f (max_eq_left hx.1)
  have h := intervalIntegral.integral_add_adjacent_intervals
    (intOfCont hf 0 t) (intOfCont hf t 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intOfCont hc 0 t) (intOfCont hc t 1), ha, hb, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  unfold boost primitive
  linarith

theorem mean_clamped {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a ≤ b) :
    (∫ x in (0 : ℝ)..1, f (max (min x b) a)) =
      boost f a + (f b - boost f b) := by
  have hc₁ : Continuous (fun x => f (max x a)) :=
    hf.comp (continuous_id.max continuous_const)
  have hc₂ : Continuous (fun x => f (max x b)) :=
    hf.comp (continuous_id.max continuous_const)
  have hc₃ : Continuous (fun _ : ℝ => f b) := continuous_const
  calc
    _ = ∫ x in (0 : ℝ)..1, f (max x a) + (f b - f (max x b)) := by
      apply unit_congr
      intro x _
      rcases le_total x b with h | h
      · rw [min_eq_left h, max_eq_right h, sub_self, add_zero]
      · rw [min_eq_right h, max_eq_left hab, max_eq_left (hab.trans h), max_eq_left h]
        ring
    _ = _ := by
      have hd : Continuous (fun x => f b - f (max x b)) := hc₃.sub hc₂
      rw [intervalIntegral.integral_add (intOfCont hc₁ 0 1)
        (intOfCont hd 0 1),
        intervalIntegral.integral_sub (intOfCont hc₃ 0 1) (intOfCont hc₂ 0 1),
        mean_max hf ha, mean_max hf hb, intervalIntegral.integral_const]
      simp

theorem mean_pair {f : ℝ → ℝ} (hf : Continuous f) (d : ℝ) {a b : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a ≤ b) :
    (∫ x in (0 : ℝ)..1, boost f (max (min x b) a) +
      d * (f (max x b) - boost f (max x b))) =
      boost (boost f) a + (d + 1) * (boost f b - boost (boost f) b) := by
  have hg := boost_cont hf
  have hl : Continuous (fun x => boost f (max (min x b) a)) :=
    hg.comp ((continuous_id.min continuous_const).max continuous_const)
  have hm : Continuous (fun x => f (max x b)) :=
    hf.comp (continuous_id.max continuous_const)
  have hn : Continuous (fun x => boost f (max x b)) :=
    hg.comp (continuous_id.max continuous_const)
  have hr : Continuous (fun x => d * (f (max x b) - boost f (max x b))) :=
    continuous_const.mul (hm.sub hn)
  rw [intervalIntegral.integral_add (intOfCont hl 0 1) (intOfCont hr 0 1),
    mean_clamped hg ha hb hab, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intOfCont hm 0 1) (intOfCont hn 0 1),
    mean_max hf hb, mean_max hg hb]
  ring

theorem min_unit {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    min x y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩

theorem max_unit {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    max x y ∈ Icc (0 : ℝ) 1 :=
  ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩

theorem order_four_map {f : ℝ → ℝ} (hf : Monotone f) (x y z w : ℝ) :
    orderValue [f x, f y, f z, f w] 1 =
      f (max (min x (max y (max z w))) (max (min y (max z w)) (min z w))) := by
  have hmax (a b : ℝ) : f (max a b) = max (f a) (f b) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (hf h)]
    · rw [max_eq_left h, max_eq_left (hf h)]
  have hmin (a b : ℝ) : f (min a b) = min (f a) (f b) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (hf h)]
    · rw [min_eq_right h, min_eq_right (hf h)]
  simp [orderValue, hmax, hmin]

def fourDraw (f : ℝ → ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      orderValue [f x, f y, f z, f w] 1

theorem condition_three {f : ℝ → ℝ} (hc : Continuous f) (hm : Monotone f)
    {y z w : ℝ} (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) (hw : w ∈ Icc 0 1) :
    (∫ x in (0 : ℝ)..1, orderValue [f x, f y, f z, f w] 1) =
      boost f (max (min y (max z w)) (min z w)) +
      1 * (f (max y (max z w)) - boost f (max y (max z w))) := by
  have hzw : min z w ≤ max z w := (min_le_left _ _).trans (le_max_left _ _)
  have hl := max_unit (min_unit hy (max_unit hz hw)) (min_unit hz hw)
  have hh := max_unit hy (max_unit hz hw)
  have hle : max (min y (max z w)) (min z w) ≤ max y (max z w) :=
    max_le ((min_le_left _ _).trans (le_max_left _ _))
      (hzw.trans (le_max_right _ _))
  simp only [order_four_map hm, one_mul]
  exact mean_clamped hc hl hh hle

theorem condition_two {f : ℝ → ℝ} (hc : Continuous f) (hm : Monotone f)
    {z w : ℝ} (hz : z ∈ Icc 0 1) (hw : w ∈ Icc 0 1) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      orderValue [f x, f y, f z, f w] 1) =
      boost (boost f) (max (min z w) 0) +
      2 * (boost f (max z w) - boost (boost f) (max z w)) := by
  have hle : min z w ≤ max z w := (min_le_left _ _).trans (le_max_left _ _)
  have h := mean_pair hc 1 (min_unit hz hw) (max_unit hz hw) hle
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
  rw [max_eq_left (le_min hz.1 hw.1)]
  refine Eq.trans ?_ h
  apply unit_congr
  intro y hy
  exact condition_three hc hm hy hz hw

theorem condition_one {f : ℝ → ℝ} (hc : Continuous f) (hm : Monotone f)
    {w : ℝ} (hw : w ∈ Icc 0 1) :
    (∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      orderValue [f x, f y, f z, f w] 1) =
      boost (boost (boost f)) 0 +
      3 * (boost (boost f) w - boost (boost (boost f)) w) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h := mean_pair (boost_cont hc) 2 h₀ hw hw.1
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at h
  refine Eq.trans ?_ h
  apply unit_congr
  intro z hz
  exact condition_two hc hm hz hw

theorem fourDraw_boost {f : ℝ → ℝ} (hc : Continuous f) (hm : Monotone f) :
    fourDraw f = 4 * boost (boost (boost f)) 0 -
      3 * boost (boost (boost (boost f))) 0 := by
  let B := boost (boost f)
  let C := boost B
  have hb : Continuous B := boost_cont (boost_cont hc)
  have hd : Continuous C := boost_cont hb
  have hl : Continuous (fun _ : ℝ => C 0) := continuous_const
  have hr : Continuous (fun x => (3 : ℝ) * (B x - C x)) :=
    continuous_const.mul (hb.sub hd)
  calc
    fourDraw f = ∫ w in (0 : ℝ)..1, C 0 + 3 * (B w - C w) := by
      unfold fourDraw
      apply unit_congr
      intro w hw
      exact condition_one hc hm hw
    _ = _ := by
      rw [intervalIntegral.integral_add (intOfCont hl 0 1) (intOfCont hr 0 1),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (intOfCont hb 0 1) (intOfCont hd 0 1),
        ← boost_zero B, ← boost_zero C]
      simp only [sub_zero, smul_eq_mul, one_mul]
      change C 0 + 3 * (C 0 - boost C 0) = 4 * C 0 - 3 * boost C 0
      ring

/-! A one-dimensional integration identity converts the maximum operation
    to its power density. The derivative below has zero boundary integral. -/

def maxMean (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ((n : ℝ) + 1) * x ^ n * f x

theorem maxMean_zero (f : ℝ → ℝ) : boost f 0 = maxMean 0 f := by
  simp [boost_zero, maxMean]

theorem maxMean_boost (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    maxMean n (boost f) = maxMean (n + 1) f := by
  let L : ℝ → ℝ := fun x => ((n : ℝ) + 1) * x ^ n * boost f x
  let R : ℝ → ℝ := fun x => (((n + 1 : ℕ) : ℝ) + 1) * x ^ (n + 1) * f x
  let F : ℝ → ℝ := fun x => x ^ (n + 1) * (primitive f 1 - primitive f x)
  have hd (x : ℝ) : HasDerivAt F (L x - R x) x := by
    convert (pow_succ_deriv n x).mul
      ((primitive_deriv hf x).const_sub (primitive f 1)) using 1
    simp [L, R, boost, pow_succ]
    ring
  have hl : Continuous L := by
    have hp : Continuous (fun x : ℝ => ((n : ℝ) + 1) * x ^ n) := by fun_prop
    exact hp.mul (boost_cont hf)
  have hr : Continuous R := by
    have hp : Continuous (fun x : ℝ => (((n + 1 : ℕ) : ℝ) + 1) * x ^ (n + 1)) := by
      fun_prop
    exact hp.mul hf
  have h : (∫ x in (0 : ℝ)..1, L x - R x) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (fun x _ => hd x) (intOfCont (hl.sub hr) 0 1)
  rw [intervalIntegral.integral_sub (intOfCont hl 0 1) (intOfCont hr 0 1)] at h
  have hz : F 1 - F 0 = 0 := by simp [F, zero_pow (Nat.succ_ne_zero n)]
  rw [hz] at h
  exact sub_eq_zero.mp h

theorem fourDraw_density {f : ℝ → ℝ} (hc : Continuous f) (hm : Monotone f) :
    fourDraw f = rankMean f := by
  have hc₁ := boost_cont hc
  have hc₂ := boost_cont hc₁
  have h₃ : boost (boost (boost f)) 0 = maxMean 2 f := by
    rw [maxMean_zero, maxMean_boost 0 hc₁, maxMean_boost 1 hc]
  have h₄ : boost (boost (boost (boost f))) 0 = maxMean 3 f := by
    rw [maxMean_zero, maxMean_boost 0 hc₂, maxMean_boost 1 hc₁,
      maxMean_boost 2 hc]
  have hi (c : ℝ) (n : ℕ) :
      IntervalIntegrable (fun x => c * (((n : ℝ) + 1) * x ^ n * f x)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [fourDraw_boost hc hm, h₃, h₄]
  unfold maxMean rankMean
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi 4 2) (hi 3 3)]
  apply unit_congr
  intro x _
  unfold density4
  norm_num
  ring

/-- Extend the payoff constantly beyond the support of the uniforms.
    This avoids any assumption on the logarithm outside its economic domain. -/
theorem fourDraw_density_on {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hm : MonotoneOn f (Icc 0 1)) : fourDraw f = rankMean f := by
  let c : ℝ → ℝ := fun x => max 0 (min x 1)
  have hcc : Continuous c := by unfold c; fun_prop
  have hcm : Monotone c := by
    intro x y hxy
    exact max_le_max le_rfl (min_le_min hxy le_rfl)
  have hmem (x : ℝ) : c x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have he (x : ℝ) (hx : x ∈ Icc 0 1) : (f ∘ c) x = f x := by
    simp only [Function.comp_apply, c, min_eq_left hx.2, max_eq_right hx.1]
  have hc' : Continuous (f ∘ c) := hc.comp_continuous hcc hmem
  have hm' : Monotone (f ∘ c) := by
    intro x y hxy
    exact hm (hmem x) (hmem y) (hcm hxy)
  calc
    fourDraw f = fourDraw (f ∘ c) := by
      unfold fourDraw
      apply unit_congr
      intro w hw
      apply unit_congr
      intro z hz
      apply unit_congr
      intro y hy
      apply unit_congr
      intro x hx
      rw [he x hx, he y hy, he z hz, he w hw]
    _ = rankMean (f ∘ c) := fourDraw_density hc' hm'
    _ = rankMean f := by
      unfold rankMean
      apply unit_congr
      intro x hx
      rw [he x hx]

/-! Return to the original objective with the stipulated equilibrium law. -/

theorem example_objective (j : ℕ) {p : ℝ → ℝ} (hp : Curve p)
    (hg : ∀ x, g (cutoff 4 j) x = p x) :
    objective 2 wealth 1 (1 / 2) (cutoff 4 j) = rankMean (pay p) := by
  have he : performance wealth 1 (1 / 2) (cutoff 4 j) = pay p := by
    funext x
    simp only [example_performance, hg, pay]
  change fourDraw (performance wealth 1 (1 / 2) (cutoff 4 j)) = _
  rw [he]
  exact fourDraw_density_on hp.pay_cont hp.pay_mono

theorem first_value :
    79 / 200 < objective 2 wealth 1 (1 / 2) (cutoff 4 1) := by
  rw [example_objective 1 curve_one g_first]
  exact rank_first_gt

theorem second_value :
    objective 2 wealth 1 (1 / 2) (cutoff 4 2) < 79 / 200 := by
  rw [example_objective 2 curve_two g_second]
  exact rank_two_lt

theorem third_value :
    objective 2 wealth 1 (1 / 2) (cutoff 4 3) < 79 / 200 := by
  rw [example_objective 3 curve_three g_third]
  exact rank_three_lt

/-- Even allowing ties, every eligible cutoff loses strictly to a feasible
    prize vector at this admissible parameter tuple. -/
theorem resolution : ¬ LowerCutoffConjecture := by
  intro hc
  obtain ⟨j, hj, hj', _, hmax⟩ := hc 4 2 wealth 1 (1 / 2) example_admissible
  have h := hmax (cutoff 4 1) first_feasible
  have hjcases : j = 2 ∨ j = 3 := by omega
  rcases hjcases with rfl | rfl
  · exact (not_le_of_gt (lt_trans second_value first_value)) h
  · exact (not_le_of_gt (lt_trans third_value first_value)) h

#print axioms resolution

end FE266

end

