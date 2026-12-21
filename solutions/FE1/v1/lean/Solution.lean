
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FE001

/-- An elementary alternative to taking a limit as the dilution rate tends to zero. -/
theorem nonpos_of_le_small_mul {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → x ≤ t * y) : x ≤ 0 := by
  by_contra hn
  have hx : 0 < x := lt_of_not_ge hn
  have hxy : 0 < x + y := add_pos_of_pos_of_nonneg hx hy
  let t := x / (x + y)
  have ht : 0 < t := div_pos hx hxy
  have ht1 : t ≤ 1 := (div_le_one hxy).2 (le_add_of_nonneg_right hy)
  have he : t * (x + y) = x := div_mul_cancel₀ x hxy.ne'
  rw [mul_add] at he
  have htx := mul_pos ht hx
  have hty := h t ht ht1
  linarith only [he, htx, hty]

/-- The two cost comparisons force equality, without any regularity of the cost. -/
theorem eq_of_dilution_bounds {m a b : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (t - t * t) * m ≤ t * a ∧ t * a ≤ t * m + t * t * b) :
    m = a := by
  apply le_antisymm
  · apply sub_nonpos.mp
    apply nonpos_of_le_small_mul hm
    intro t ht ht1
    have hl := (h t ht ht1).1
    rw [sub_mul, mul_assoc] at hl
    have he : t * (m - a) ≤ t * (t * m) := by
      rw [mul_sub]
      linarith only [hl]
    exact le_of_mul_le_mul_left he ht
  · apply sub_nonpos.mp
    apply nonpos_of_le_small_mul hb
    intro t ht ht1
    have hu := (h t ht ht1).2
    rw [mul_assoc] at hu
    have he : t * (a - m) ≤ t * (t * b) := by
      rw [mul_sub]
      linarith only [hu]
    exact le_of_mul_le_mul_left he ht

/-- Bounds on the gain in a decision problem from independently revealing two
signals with probabilities a and b. The gain z comes from observing both.
The auxiliary experiment in the upper bound has gain w when its extra branch
is revealed. -/
theorem independent_reveal_bounds {a b t x y z w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hat : a ≤ t) (hbt : b ≤ t) (ht : t ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hzw : z ≤ w) :
    (1 - t) * (a * x + b * y) ≤
        a * (b * z + (1 - b) * x) + (1 - a) * (b * y) ∧
    a * (b * z + (1 - b) * x) + (1 - a) * (b * y) ≤
        a * b * w + (1 - a * b) * (a * x + b * y) := by
  have hab := mul_nonneg ha hb
  constructor
  · apply sub_nonneg.mp
    calc
      0 ≤ a * ((t - b) * x) + b * ((t - a) * y) + a * b * z :=
        add_nonneg
          (add_nonneg (mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hbt) hx))
            (mul_nonneg hb (mul_nonneg (sub_nonneg.mpr hat) hy)))
          (mul_nonneg hab hz)
      _ = _ := by ring
  · apply sub_nonneg.mp
    have ha1 := hat.trans ht
    have hb1 := hbt.trans ht
    calc
      0 ≤ a * b * (w - z) + (1 - a) * (a * b * x) +
          (1 - b) * (a * b * y) :=
        add_nonneg
          (add_nonneg (mul_nonneg hab (sub_nonneg.mpr hzw))
            (mul_nonneg (sub_nonneg.mpr ha1) (mul_nonneg hab hx)))
          (mul_nonneg (sub_nonneg.mpr hb1) (mul_nonneg hab hy))
      _ = _ := by ring

/-- A reusable affinity theorem for experiments. V X d is the optimal value
in decision problem d minus the value of the null experiment. The hypotheses
on V describe independent revelation and the option to ignore an observation.
M has the decision values of a tagged mixture of P and Q. No mixture identity
for C is assumed. -/
theorem cost_affine_of_decision_values {E D : Type*}
    (C : E → ℝ) (V : E → D → ℝ)
    (prod : E → E → E) (dil : ℝ → E → E)
    (hC : ∀ X, 0 ≤ C X)
    (hmono : ∀ X Y, (∀ d, V X d ≤ V Y d) → C X ≤ C Y)
    (hadd : ∀ X Y, C (prod X Y) = C X + C Y)
    (hcd : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ X, C (dil t X) = t * C X)
    (hV : ∀ X d, 0 ≤ V X d)
    (hignore : ∀ X Y d, V Y d ≤ V (prod X Y) d)
    (hvd : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ X d,
      V (dil t X) d = t * V X d)
    (hvl : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ X Y d,
      V (prod (dil t X) Y) d = t * V (prod X Y) d + (1 - t) * V Y d)
    (hvr : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ X Y d,
      V (prod X (dil t Y)) d = t * V (prod X Y) d + (1 - t) * V X d)
    (P Q M : E) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hM : ∀ d, V M d = p * V P d + q * V Q d) :
    C M = p * C P + q * C Q := by
  refine eq_of_dilution_bounds (m := C M) (a := p * C P + q * C Q)
    (b := p * q * C (prod P Q)) (hC M)
    (mul_nonneg (mul_nonneg hp hq) (hC (prod P Q))) ?_
  intro t ht ht1
  have hp1 : p ≤ 1 := by linarith only [hpq, hq]
  have hq1 : q ≤ 1 := by linarith only [hpq, hp]
  have ha : 0 ≤ p * t := mul_nonneg hp ht.le
  have hb : 0 ≤ q * t := mul_nonneg hq ht.le
  have hat : p * t ≤ t := mul_le_of_le_one_left ht.le hp1
  have hbt : q * t ≤ t := mul_le_of_le_one_left ht.le hq1
  have ha1 := hat.trans ht1
  have hb1 := hbt.trans ht1
  have hr : 0 ≤ p * t * (q * t) := mul_nonneg ha hb
  have hr1 : p * t * (q * t) ≤ 1 :=
    (mul_le_of_le_one_left hb ha1).trans hb1
  have hs : 0 ≤ t - t * t :=
    sub_nonneg.mpr (mul_le_of_le_one_left ht.le ht1)
  have hs1 : t - t * t ≤ 1 :=
    (sub_le_self t (mul_nonneg ht.le ht.le)).trans ht1
  have hcomp (d : D) :
      V (dil (t - t * t) M) d ≤
        V (prod (dil (p * t) P) (dil (q * t) Q)) d ∧
      V (prod (dil (p * t) P) (dil (q * t) Q)) d ≤
        V (prod (dil t M) (dil (p * t * (q * t)) (prod P Q))) d := by
    rw [hvd _ hs hs1 M d,
      hvl _ ha ha1 P (dil (q * t) Q) d,
      hvr _ hb hb1 P Q d,
      hvd _ hb hb1 Q d,
      hvr _ hr hr1 (dil t M) (prod P Q) d,
      hvd _ ht.le ht1 M d, hM d]
    rw [show (t - t * t) * (p * V P d + q * V Q d) =
          (1 - t) * (p * t * V P d + q * t * V Q d) by ring,
        show t * (p * V P d + q * V Q d) =
          p * t * V P d + q * t * V Q d by ring]
    exact independent_reveal_bounds ha hb hat hbt ht1
      (hV P d) (hV Q d) (hV (prod P Q) d)
      (hignore (dil t M) (prod P Q) d)
  have hlo := hmono _ _ (fun d => (hcomp d).1)
  have hhi := hmono _ _ (fun d => (hcomp d).2)
  rw [hcd _ hs hs1 M, hadd, hcd _ ha ha1 P, hcd _ hb hb1 Q] at hlo
  rw [hadd (dil (p * t) P) (dil (q * t) Q),
    hadd (dil t M) (dil (p * t * (q * t)) (prod P Q)),
    hcd _ ha ha1 P, hcd _ hb hb1 Q,
    hcd _ ht.le ht1 M, hcd _ hr hr1 (prod P Q)] at hhi
  have hscale : p * t * C P + q * t * C Q = t * (p * C P + q * C Q) := by
    ring
  rw [hscale] at hlo hhi
  rw [show p * t * (q * t) * C (prod P Q) =
      t * t * (p * q * C (prod P Q)) by ring] at hhi
  exact ⟨hlo, hhi⟩

end FE001


namespace FE001

noncomputable section

open MeasureTheory
open scoped Classical

universe u v

variable {ι : Type v} [Fintype ι]

/-- The entire matrix of log likelihood ratios, with the first index
selecting the numerator. Values on common null sets are immaterial. -/
def logVector {S : Type*} [MeasurableSpace S] (μ : ι → Measure S)
    (s : S) (i k : ι) : ℝ :=
  Real.log ((μ i).rnDeriv (μ k) s).toReal

omit [Fintype ι] in
theorem measurable_logVector {S : Type*} [MeasurableSpace S]
    (μ : ι → Measure S) : Measurable (logVector μ) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => ?_
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    (Measure.measurable_rnDeriv (μ i) (μ k)))

/-- The convention for exponent zero is the usual power convention. -/
def rowMonomial (x : ι → ℝ) (a : ι → ℕ) : ℝ :=
  ∏ k, x k ^ a k

/-- Experiments have arbitrary measurable signal spaces. Integrability of a
real monomial requires finiteness of its absolute integral. The moment field
ranges over all orders, all pairs of states and every sampling state. -/
structure Experiment (ι : Type v) [Fintype ι] where
  Signal : Type u
  [space : MeasurableSpace Signal]
  law : ι → Measure Signal
  probability : ∀ i, IsProbabilityMeasure (law i)
  ac : ∀ i k, law i ≪ law k
  moments : ∀ (i : ι) (a : ι → ι → ℕ),
    Integrable (fun s => ∏ j, rowMonomial (logVector law s j) (a j)) (law i)

attribute [instance] Experiment.space Experiment.probability

/-- Its distribution under sampling state i. -/
def logLaw (X : Experiment ι) (i : ι) : Measure (ι → ι → ℝ) :=
  (X.law i).map (logVector X.law)

instance logLaw_probability (X : Experiment ι) (i : ι) :
    IsProbabilityMeasure (logLaw X i) := by
  constructor
  unfold logLaw
  rw [Measure.map_apply (measurable_logVector X.law) MeasurableSet.univ]
  simp

theorem integrable_row (X : Experiment ι) (i j : ι) (a : ι → ℕ) :
    Integrable (fun s => rowMonomial (logVector X.law s j) a) (X.law i) := by
  let b : ι → ι → ℕ := fun r => if r = j then a else fun _ => 0
  have he : (fun s => ∏ r, rowMonomial (logVector X.law s r) (b r)) =
      (fun s => rowMonomial (logVector X.law s j) a) := by
    funext s
    rw [Finset.prod_eq_single j]
    · simp [b]
    · intro r _ hr
      simp [b, hr, rowMonomial]
    · simp
  have hm := X.moments i b
  rw [he] at hm
  exact hm

/-- A multi-index selecting one first moment. -/
def oneAt (k j : ι) : ℕ := if j = k then 1 else 0

theorem rowMonomial_oneAt (x : ι → ℝ) (k : ι) :
    rowMonomial x (oneAt k) = x k := by
  unfold rowMonomial
  rw [Finset.prod_eq_single k]
  · simp [oneAt]
  · intro j _ hj
    simp [oneAt, hj]
  · simp

theorem integrable_logRatio (X : Experiment ι) (i j k : ι) :
    Integrable (fun s => logVector X.law s j k) (X.law i) := by
  simpa only [rowMonomial_oneAt] using integrable_row X i j (oneAt k)

/-- A raw mixed moment in row i, evaluated under state i. -/
def rawMoment (X : Experiment ι) (i : ι) (a : ι → ℕ) : ℝ :=
  ∫ s, rowMonomial (logVector X.law s i) a ∂(X.law i)

/-- Directed relative entropy, which is finite by integrable_logRatio. -/
def kl (X : Experiment ι) (i k : ι) : ℝ :=
  ∫ s, logVector X.law s i k ∂(X.law i)

theorem rawMoment_oneAt (X : Experiment ι) (i k : ι) :
    rawMoment X i (oneAt k) = kl X i k := by
  simp only [rawMoment, kl, rowMonomial_oneAt]

/-- Actions are identified with their real state-contingent payoff vectors.
Menus may be infinite and need not have maximizers. -/
structure DecisionProblem (ι : Type v) [Fintype ι] where
  prior : ι → ℝ
  nonneg : ∀ i, 0 ≤ prior i
  total : ∑ i, prior i = 1
  menu : Set (ι → ℝ)
  available : menu.Nonempty

/-- Measurable payoff-vector rules with finite statewise expectations. -/
def Admissible (X : Experiment ι) (d : DecisionProblem ι)
    (r : X.Signal → ι → ℝ) : Prop :=
  Measurable r ∧ (∀ s, r s ∈ d.menu) ∧
    ∀ i, Integrable (fun s => r s i) (X.law i)

def expectedPayoff (X : Experiment ι) (d : DecisionProblem ι)
    (r : X.Signal → ι → ℝ) : ℝ :=
  ∑ i, d.prior i * ∫ s, r s i ∂(X.law i)

/-- Upper bounds on attainable payoffs also encode an unbounded optimal
value, by absence of any real upper bound. -/
def PayoffBound (X : Experiment ι) (d : DecisionProblem ι) (b : ℝ) : Prop :=
  ∀ r, Admissible X d r → expectedPayoff X d r ≤ b

/-- X dominates Y when its optimal value is weakly greater in every
problem. Comparing upper bounds avoids assuming attainment of a supremum. -/
def Blackwell (X Y : Experiment ι) : Prop :=
  ∀ d b, PayoffBound X d b → PayoffBound Y d b

theorem PayoffBound.constant_action {X : Experiment ι} {d : DecisionProblem ι}
    {b : ℝ} (hb : PayoffBound X d b) {a : ι → ℝ} (ha : a ∈ d.menu) :
    (∑ i, d.prior i * a i) ≤ b := by
  have hr : Admissible X d (fun _ => a) :=
    ⟨measurable_const, fun _ => ha, fun i => integrable_const (a i)⟩
  simpa [expectedPayoff, integral_const] using hb (fun _ => a) hr

/-- A deterministic measurable transformation can be implemented by a
rule of the observing decision maker. -/
theorem Blackwell.of_map {X Y : Experiment ι} (f : X.Signal → Y.Signal)
    (hf : Measurable f) (he : ∀ i, (X.law i).map f = Y.law i) :
    Blackwell X Y := by
  intro d b hb r hr
  have hm (i : ι) : Measurable (fun s => r s i) :=
    (measurable_pi_apply i).comp hr.1
  have hi (i : ι) : Integrable (fun s => r (f s) i) (X.law i) := by
    have h : Integrable (fun s => r s i) ((X.law i).map f) := by
      rw [he i]
      exact hr.2.2 i
    exact h.comp_measurable hf
  have h := hb (r ∘ f) ⟨hr.1.comp hf, fun s => hr.2.1 (f s), hi⟩
  refine le_of_eq_of_le ?_ h
  unfold expectedPayoff
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he i]
  exact congrArg (fun z : ℝ => d.prior i * z)
    (integral_map hf.aemeasurable (hm i).aestronglyMeasurable)

/-- Every experiment dominates any signal whose law is independent of
state. This proof uses every admissible rule and permits arbitrary menus. -/
theorem Blackwell.of_state_independent {X Y : Experiment ι} (j : ι)
    (hY : ∀ i, Y.law i = Y.law j) : Blackwell X Y := by
  intro d b hb r hr
  have hpoint (s : Y.Signal) : (∑ i, d.prior i * r s i) ≤ b :=
    hb.constant_action (hr.2.1 s)
  have hi (i : ι) : Integrable (fun s => d.prior i * r s i) (Y.law j) := by
    have h := hr.2.2 i
    rw [hY i] at h
    exact h.const_mul (d.prior i)
  have hsum : Integrable (fun s => ∑ i, d.prior i * r s i) (Y.law j) := by
    apply integrable_finsetSum
    intro i _
    exact hi i
  unfold expectedPayoff
  calc
    (∑ i, d.prior i * ∫ s, r s i ∂(Y.law i)) =
        ∑ i, ∫ s, d.prior i * r s i ∂(Y.law j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hY i, integral_const_mul]
    _ = ∫ s, (∑ i, d.prior i * r s i) ∂(Y.law j) := by
      symm
      apply integral_finsetSum
      intro i _
      exact hi i
    _ ≤ ∫ _s, b ∂(Y.law j) := integral_mono hsum (integrable_const b) hpoint
    _ = b := by simp

/-- The product signal reports both observations. Its statewise joint law
is the product of the two statewise probability laws. -/
def IsProduct (X Y Z : Experiment ι) : Prop :=
  ∃ e : Z.Signal ≃ᵐ (X.Signal × Y.Signal),
    ∀ i, (Z.law i).map e = (X.law i).prod (Y.law i)

/-- A state-independent reveal coin with a distinguished null signal. -/
def IsDilution (a : ℝ) (X Z : Experiment ι) : Prop :=
  ∃ e : Z.Signal ≃ᵐ (X.Signal ⊕ Unit),
    ∀ i, (Z.law i).map e =
      ENNReal.ofReal a • (X.law i).map (Sum.inl : X.Signal → X.Signal ⊕ Unit) +
      ENNReal.ofReal (1 - a) • Measure.dirac (Sum.inr ())

/-- The cost axioms, with no topological or regularity hypothesis. -/
structure CostAxioms (C : Experiment ι → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ C X
  mono : ∀ X Y, Blackwell X Y → C Y ≤ C X
  additive : ∀ X Y Z, IsProduct X Y Z → C Z = C X + C Y
  dilution : ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ X Z,
    IsDilution a X Z → C Z = a * C X

theorem Blackwell.product_right {X Y Z : Experiment ι}
    (hZ : IsProduct X Y Z) : Blackwell Z Y := by
  obtain ⟨e, he⟩ := hZ
  refine Blackwell.of_map (Prod.snd ∘ e) (measurable_snd.comp e.measurable) ?_
  intro i
  rw [← Measure.map_map measurable_snd e.measurable, he i]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_snd hs]
  have heq : (Prod.snd : X.Signal × Y.Signal → Y.Signal) ⁻¹' s =
      Set.univ ×ˢ s := by
    ext x
    simp
  rw [heq, Measure.prod_prod, measure_univ, one_mul]

theorem CostAxioms.eq_of_blackwell {C : Experiment ι → ℝ} (hC : CostAxioms C)
    {X Y : Experiment ι} (hXY : Blackwell X Y) (hYX : Blackwell Y X) :
    C X = C Y :=
  le_antisymm (hC.mono Y X hYX) (hC.mono X Y hXY)

/-- Total variation in the supremum-over-events normalization. -/
def totalVariation {S : Type*} [MeasurableSpace S] (μ ν : Measure S) : ℝ :=
  sSup {t : ℝ | ∃ s : Set S, MeasurableSet s ∧
    t = |(μ s).toReal - (ν s).toReal|}

theorem totalVariation_nonneg {S : Type*} [MeasurableSpace S]
    (μ ν : Measure S) : 0 ≤ totalVariation μ ν := by
  unfold totalVariation
  apply Real.sSup_nonneg
  rintro _ ⟨s, _, rfl⟩
  exact abs_nonneg _

def finiteMax {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty g

theorem le_finiteMax {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (i : α) : g i ≤ finiteMax g :=
  Finset.le_sup' g (Finset.mem_univ i)

variable [Nonempty ι]

/-- The two maxima in the distance are taken separately. Each exponent
ranges independently through 0,...,N. -/
def dN (N : ℕ) (X Y : Experiment ι) : ℝ :=
  finiteMax (fun i : ι => totalVariation (logLaw X i) (logLaw Y i)) +
    finiteMax (fun i : ι => finiteMax (fun a : ι → Fin (N + 1) =>
      |rawMoment X i (fun k => (a k).val) - rawMoment Y i (fun k => (a k).val)|))

theorem rawMoment_diff_le_dN (N : ℕ) (X Y : Experiment ι) (i : ι)
    (a : ι → ℕ) (ha : ∀ k, a k ≤ N) :
    |rawMoment X i a - rawMoment Y i a| ≤ dN N X Y := by
  let b : ι → Fin (N + 1) := fun k => ⟨a k, Nat.lt_succ_of_le (ha k)⟩
  let g (j : ι) (c : ι → Fin (N + 1)) :=
    |rawMoment X j (fun k => (c k).val) - rawMoment Y j (fun k => (c k).val)|
  have hm : g i b ≤ finiteMax (fun j => finiteMax (g j)) :=
    (le_finiteMax (g i) b).trans (le_finiteMax (fun j => finiteMax (g j)) i)
  have ht : 0 ≤ finiteMax (fun j => totalVariation (logLaw X j) (logLaw Y j)) :=
    (totalVariation_nonneg (logLaw X i) (logLaw Y i)).trans
      (le_finiteMax (fun j => totalVariation (logLaw X j) (logLaw Y j)) i)
  exact hm.trans (le_add_of_nonneg_left ht)

theorem dN_nonneg (N : ℕ) (X Y : Experiment ι) : 0 ≤ dN N X Y := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (abs_nonneg _).trans
    (rawMoment_diff_le_dN N X Y i (fun _ => 0) (fun _ => Nat.zero_le N))

theorem kl_diff_le_dN (N : ℕ) (hN : 0 < N) (X Y : Experiment ι) (i k : ι) :
    |kl X i k - kl Y i k| ≤ dN N X Y := by
  have ha : ∀ j, oneAt k j ≤ N := by
    intro j
    unfold oneAt
    split
    · exact hN
    · exact Nat.zero_le N
  simpa only [rawMoment_oneAt] using rawMoment_diff_le_dN N X Y i (oneAt k) ha

/-- Explicit uniform continuity for the stated distance, including pairs
of distinct experiments at distance zero. -/
def UniformFor (N : ℕ) (C : Experiment ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ X Y, dN N X Y < δ → |C X - C Y| < ε

/-- The one-state case follows from the decision order alone. -/
theorem uniform_singleton [Subsingleton ι] {C : Experiment ι → ℝ}
    (hC : CostAxioms C) (N : ℕ) : UniformFor N C := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  intro ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro X Y _
  have hXY : Blackwell X Y := Blackwell.of_state_independent j
    (fun i => congrArg Y.law (Subsingleton.elim i j))
  have hYX : Blackwell Y X := Blackwell.of_state_independent j
    (fun i => congrArg X.law (Subsingleton.elim i j))
  rw [hC.eq_of_blackwell hXY hYX, sub_self, abs_zero]
  exact hε

/-- The diagonal coefficients play no role. -/
def klCost (β : ι → ι → ℝ) (X : Experiment ι) : ℝ :=
  ∑ i, ∑ k ∈ Finset.univ.erase i, β i k * kl X i k

def betaMass (β : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ k ∈ Finset.univ.erase i, β i k

omit [Nonempty ι] in
theorem betaMass_nonneg {β : ι → ι → ℝ}
    (hβ : ∀ i k, i ≠ k → 0 ≤ β i k) : 0 ≤ betaMass β := by
  unfold betaMass
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k hk => ?_
  exact hβ i k (Ne.symm (Finset.mem_erase.mp hk).1)

/-- A represented cost is globally Lipschitz for every positive order.
The estimate needs no uniform moment bound on the experiment domain. -/
theorem klCost_lipschitz {β : ι → ι → ℝ}
    (hβ : ∀ i k, i ≠ k → 0 ≤ β i k) (N : ℕ) (hN : 0 < N)
    (X Y : Experiment ι) :
    |klCost β X - klCost β Y| ≤ betaMass β * dN N X Y := by
  unfold klCost betaMass
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun k hk => ?_
  have hb := hβ i k (Ne.symm (Finset.mem_erase.mp hk).1)
  rw [← mul_sub, abs_mul, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (kl_diff_le_dN N hN X Y i k) hb

theorem uniformFor_of_kl {C : Experiment ι → ℝ} {β : ι → ι → ℝ}
    (hβ : ∀ i k, i ≠ k → 0 ≤ β i k)
    (hrep : ∀ X, C X = klCost β X) (N : ℕ) (hN : 0 < N) :
    UniformFor N C := by
  intro ε hε
  have hp : 0 < betaMass β + 1 :=
    add_pos_of_nonneg_of_pos (betaMass_nonneg hβ) zero_lt_one
  refine ⟨ε / (betaMass β + 1), div_pos hε hp, ?_⟩
  intro X Y hd
  have hsmall := (lt_div_iff₀ hp).mp hd
  have hd0 := dN_nonneg N X Y
  rw [hrep X, hrep Y]
  refine lt_of_le_of_lt (klCost_lipschitz hβ N hN X Y) ?_
  linarith only [hsmall, hd0]

end

end FE001





namespace FE001

noncomputable section

open MeasureTheory Filter
open scoped Classical Topology

universe u v

variable {ι : Type v} [Fintype ι]

/-- Bounded menus will suffice to test the original Blackwell order. -/
structure BoundedProblem (ι : Type v) [Fintype ι] extends DecisionProblem ι where
  bound : ℝ
  bounded : ∀ a ∈ menu, ∀ i, |a i| ≤ bound

theorem BoundedProblem.integrable_rule (D : BoundedProblem ι)
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    (r : S → ι → ℝ) (hr : Measurable r) (hmem : ∀ s, r s ∈ D.menu)
    (i : ι) : Integrable (fun s => r s i) μ := by
  refine (integrable_const (μ := μ) D.bound).mono' ?_ ?_
  · exact ((measurable_pi_apply i).comp hr).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs]
    exact D.bounded _ (hmem s) i

theorem BoundedProblem.admissible (D : BoundedProblem ι) (X : Experiment ι)
    (r : X.Signal → ι → ℝ) (hr : Measurable r) (hmem : ∀ s, r s ∈ D.menu) :
    Admissible X D.toDecisionProblem r :=
  ⟨hr, hmem, fun i => D.integrable_rule (X.law i) r hr hmem i⟩

/-- The attainable payoffs of a bounded decision problem. -/
def payoffs (X : Experiment ι) (D : BoundedProblem ι) : Set ℝ :=
  {z | ∃ r, Admissible X D.toDecisionProblem r ∧
    z = expectedPayoff X D.toDecisionProblem r}

theorem payoffs_nonempty (X : Experiment ι) (D : BoundedProblem ι) :
    (payoffs X D).Nonempty := by
  obtain ⟨a, ha⟩ := D.available
  exact ⟨_, (fun _ => a), D.admissible X _ measurable_const (fun _ => ha), rfl⟩

theorem payoffs_bddAbove (X : Experiment ι) (D : BoundedProblem ι) :
    BddAbove (payoffs X D) := by
  refine ⟨∑ i, D.prior i * D.bound, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  unfold expectedPayoff
  refine Finset.sum_le_sum fun i _ => ?_
  apply mul_le_mul_of_nonneg_left _ (D.nonneg i)
  have h : (∫ s, r s i ∂(X.law i)) ≤ ∫ _s, D.bound ∂(X.law i) :=
    integral_mono (hr.2.2 i) (integrable_const D.bound) (fun s =>
      (le_abs_self _).trans (D.bounded _ (hr.2.1 s) i))
  simpa using h

def decisionValue (X : Experiment ι) (D : BoundedProblem ι) : ℝ :=
  sSup (payoffs X D)

theorem decisionValue_bound (X : Experiment ι) (D : BoundedProblem ι) :
    PayoffBound X D.toDecisionProblem (decisionValue X D) := by
  intro r hr
  exact le_csSup (payoffs_bddAbove X D) ⟨r, hr, rfl⟩

theorem decisionValue_le {X : Experiment ι} {D : BoundedProblem ι} {b : ℝ}
    (h : PayoffBound X D.toDecisionProblem b) : decisionValue X D ≤ b := by
  refine csSup_le (payoffs_nonempty X D) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

/-- A bound for every bounded submenu bounds every admissible rule in the
original problem. Truncation retains a fixed available fallback action. -/
theorem PayoffBound.of_bounded_submenus [Nonempty ι]
    {X : Experiment ι} {d : DecisionProblem ι} {b : ℝ}
    (h : ∀ D : BoundedProblem ι, D.prior = d.prior → D.menu ⊆ d.menu →
      PayoffBound X D.toDecisionProblem b) : PayoffBound X d b := by
  intro r hr
  obtain ⟨a, ha⟩ := d.available
  let B (n : ℕ) := finiteMax (fun i => |a i|) + (n : ℝ)
  have haB (n : ℕ) (i : ι) : |a i| ≤ B n :=
    (le_finiteMax (fun j => |a j|) i).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg n))
  let D (n : ℕ) : BoundedProblem ι :=
    { prior := d.prior
      nonneg := d.nonneg
      total := d.total
      menu := {z | z ∈ d.menu ∧ ∀ i, |z i| ≤ B n}
      available := ⟨a, ha, haB n⟩
      bound := B n
      bounded := fun _ hz => hz.2 }
  let keep (n : ℕ) : Set X.Signal := {s | ∀ i, |r s i| ≤ B n}
  have hk (n : ℕ) : MeasurableSet (keep n) := by
    have he : keep n = ⋂ i : ι, {s | |r s i| ≤ B n} := by
      ext s
      simp [keep]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (continuous_abs.measurable.comp
        ((measurable_pi_apply i).comp hr.1)) measurable_const
  let t (n : ℕ) := (keep n).piecewise r (fun _ => a)
  have hm (n : ℕ) : Measurable (t n) :=
    hr.1.piecewise (hk n) measurable_const
  have hyes (n : ℕ) (s : X.Signal) (hs : s ∈ keep n) : t n s = r s := by
    simp [t, hs]
  have hno (n : ℕ) (s : X.Signal) (hs : s ∉ keep n) : t n s = a := by
    simp [t, hs]
  have hadm (n : ℕ) : Admissible X (D n).toDecisionProblem (t n) := by
    apply (D n).admissible X (t n) (hm n)
    intro s
    by_cases hs : s ∈ keep n
    · rw [hyes n s hs]
      exact ⟨hr.2.1 s, hs⟩
    · rw [hno n s hs]
      exact ⟨ha, haB n⟩
  have hb (n : ℕ) : expectedPayoff X d (t n) ≤ b :=
    h (D n) rfl (fun _ hz => hz.1) (t n) (hadm n)
  have hev (s : X.Signal) : ∀ᶠ n : ℕ in atTop, t n s = r s := by
    obtain ⟨m, hm'⟩ := exists_nat_gt
      (finiteMax (fun i => |r s i|) - finiteMax (fun i => |a i|))
    filter_upwards [eventually_ge_atTop m] with n hn
    apply hyes
    change ∀ i, |r s i| ≤ B n
    intro i
    refine (le_finiteMax (fun j => |r s j|) i).trans ?_
    have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr hn
    unfold B
    linarith only [hm', hmn]
  have hcoord (i : ι) :
      Tendsto (fun n => ∫ s, t n s i ∂(X.law i)) atTop
        (𝓝 (∫ s, r s i ∂(X.law i))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun s => |r s i| + |a i|) ?_ ?_ ?_ ?_
    · exact fun n => ((hadm n).2.2 i).aestronglyMeasurable
    · exact (hr.2.2 i).abs.add (integrable_const _)
    · intro n
      refine Filter.Eventually.of_forall fun s => ?_
      rw [Real.norm_eq_abs]
      by_cases hs : s ∈ keep n
      · rw [hyes n s hs]
        exact le_add_of_nonneg_right (abs_nonneg _)
      · rw [hno n s hs]
        exact le_add_of_nonneg_left (abs_nonneg _)
    · refine Filter.Eventually.of_forall fun s => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev s] with n hn
      exact congrFun hn.symm i
  have hlim : Tendsto (fun n => expectedPayoff X d (t n)) atTop
      (𝓝 (expectedPayoff X d r)) := by
    unfold expectedPayoff
    exact tendsto_finsetSum _ fun i _ => (hcoord i).const_mul (d.prior i)
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hb)

/-- The bounded tests characterize the original order, even when the
original menus are unbounded and optimal payoffs need not be attained. -/
theorem blackwell_iff_decisionValue [Nonempty ι] (X Y : Experiment ι) :
    Blackwell X Y ↔ ∀ D : BoundedProblem ι, decisionValue Y D ≤ decisionValue X D := by
  constructor
  · intro h D
    exact decisionValue_le (h _ _ (decisionValue_bound X D))
  · intro hv d b hb
    apply PayoffBound.of_bounded_submenus
    intro D hprior hmenu
    have hX : PayoffBound X D.toDecisionProblem b := by
      intro r hr
      have h := hb r ⟨hr.1, fun s => hmenu (hr.2.1 s), hr.2.2⟩
      unfold expectedPayoff at h ⊢
      rw [hprior]
      exact h
    intro r hr
    exact (decisionValue_bound Y D r hr).trans ((hv D).trans (decisionValue_le hX))

/-- Passing a linear payoff bound to the supremum also works when the
coefficient of the payoff is zero. -/
theorem scaled_decisionValue_le (X : Experiment ι) (D : BoundedProblem ι)
    {p c b : ℝ} (hp : 0 ≤ p)
    (h : ∀ r, Admissible X D.toDecisionProblem r →
      p * expectedPayoff X D.toDecisionProblem r + c ≤ b) :
    p * decisionValue X D + c ≤ b := by
  rcases hp.eq_or_lt with he | hpos
  · subst p
    obtain ⟨a, ha⟩ := D.available
    simpa only [zero_mul, zero_add] using
      h (fun _ => a) (D.admissible X _ measurable_const (fun _ => ha))
  · have hv : decisionValue X D ≤ (b - c) / p := by
      apply decisionValue_le
      intro r hr
      rw [le_div_iff₀ hpos, mul_comm, le_sub_iff_add_le]
      exact h r hr
    rw [le_div_iff₀ hpos, mul_comm, le_sub_iff_add_le] at hv
    exact hv

/-- Statewise law of a mixture whose tag is observed. -/
def taggedMeasure {S : Type*} {T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (p q : ℝ) (μ : Measure S) (ν : Measure T) : Measure (S ⊕ T) :=
  ENNReal.ofReal p • μ.map (Sum.inl : S → S ⊕ T) +
    ENNReal.ofReal q • ν.map (Sum.inr : T → S ⊕ T)

/-- An experiment implementing an observed mixture, up to measurable
relabeling of the signal. The two branches may have different signal spaces. -/
def IsTaggedMixture (p q : ℝ) (X : Experiment ι) (Y : Experiment ι)
    (M : Experiment ι) : Prop :=
  ∃ e : M.Signal ≃ᵐ (X.Signal ⊕ Y.Signal),
    ∀ i, (M.law i).map e = taggedMeasure p q (X.law i) (Y.law i)

theorem integral_taggedMeasure {S : Type*} {T : Type*}
    [MeasurableSpace S] [MeasurableSpace T]
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (μ : Measure S) (ν : Measure T)
    (f : S ⊕ T → ℝ) (hf : Measurable f)
    (hl : Integrable f (μ.map (Sum.inl : S → S ⊕ T)))
    (hr : Integrable f (ν.map (Sum.inr : T → S ⊕ T))) :
    (∫ z, f z ∂(taggedMeasure p q μ ν)) =
      p * (∫ x, f (Sum.inl x) ∂μ) + q * (∫ y, f (Sum.inr y) ∂ν) := by
  have hl' : Integrable f (ENNReal.ofReal p • μ.map (Sum.inl : S → S ⊕ T)) :=
    hl.smul_measure ENNReal.ofReal_ne_top
  have hr' : Integrable f (ENNReal.ofReal q • ν.map (Sum.inr : T → S ⊕ T)) :=
    hr.smul_measure ENNReal.ofReal_ne_top
  unfold taggedMeasure
  rw [integral_add_measure hl' hr', integral_smul_measure, integral_smul_measure,
    integral_map measurable_inl.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, smul_eq_mul]

/-- The statewise integral computation for an arbitrary bounded rule on
the observed disjoint union. -/
theorem expectedPayoff_tagged {X : Experiment ι} {Y : Experiment ι}
    {M : Experiment ι} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (e : M.Signal ≃ᵐ (X.Signal ⊕ Y.Signal))
    (he : ∀ i, (M.law i).map e = taggedMeasure p q (X.law i) (Y.law i))
    (D : BoundedProblem ι) (r : X.Signal ⊕ Y.Signal → ι → ℝ)
    (hr : Measurable r) (hmem : ∀ z, r z ∈ D.menu) :
    expectedPayoff M D.toDecisionProblem (r ∘ e) =
      p * expectedPayoff X D.toDecisionProblem (r ∘ Sum.inl) +
      q * expectedPayoff Y D.toDecisionProblem (r ∘ Sum.inr) := by
  unfold expectedPayoff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hri : Measurable (fun z => r z i) := (measurable_pi_apply i).comp hr
  have hi : (∫ m, r (e m) i ∂(M.law i)) =
      p * (∫ x, r (Sum.inl x) i ∂(X.law i)) +
      q * (∫ y, r (Sum.inr y) i ∂(Y.law i)) := by
    calc
      _ = ∫ z, r z i ∂((M.law i).map e) :=
        (integral_map e.measurable.aemeasurable hri.aestronglyMeasurable).symm
      _ = _ := by
        rw [he i]
        exact integral_taggedMeasure hp hq (X.law i) (Y.law i) (fun z => r z i) hri
          (D.integrable_rule _ r hr hmem i) (D.integrable_rule _ r hr hmem i)
  change D.prior i * (∫ m, r (e m) i ∂(M.law i)) =
    p * (D.prior i * (∫ x, r (Sum.inl x) i ∂(X.law i))) +
    q * (D.prior i * (∫ y, r (Sum.inr y) i ∂(Y.law i)))
  rw [hi]
  ring

/-- Observing the tag allows the two rules to be selected independently.
The proof uses upper bounds on payoffs and never selects a maximizing rule. -/
theorem decisionValue_tagged {X : Experiment ι} {Y : Experiment ι}
    {M : Experiment ι} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hM : IsTaggedMixture p q X Y M) (D : BoundedProblem ι) :
    decisionValue M D = p * decisionValue X D + q * decisionValue Y D := by
  obtain ⟨e, he⟩ := hM
  apply le_antisymm
  · apply decisionValue_le
    intro r hr
    let s : X.Signal ⊕ Y.Signal → ι → ℝ := r ∘ e.symm
    have hs : Measurable s := hr.1.comp e.symm.measurable
    have hsm : ∀ z, s z ∈ D.menu := fun z => hr.2.1 (e.symm z)
    have hE := expectedPayoff_tagged (X := X) (Y := Y) (M := M)
      hp hq e he D s hs hsm
    have hsr : s ∘ e = r := by
      funext m
      simp [s]
    rw [hsr] at hE
    rw [hE]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hp
      exact decisionValue_bound X D _
        (D.admissible X (s ∘ Sum.inl) (hs.comp measurable_inl)
          (fun x => hsm (Sum.inl x)))
    · apply mul_le_mul_of_nonneg_left _ hq
      exact decisionValue_bound Y D _
        (D.admissible Y (s ∘ Sum.inr) (hs.comp measurable_inr)
          (fun y => hsm (Sum.inr y)))
  · apply scaled_decisionValue_le X D hp
    intro r hr
    rw [add_comm]
    apply scaled_decisionValue_le Y D hq
    intro s hs
    rw [add_comm]
    let t : X.Signal ⊕ Y.Signal → ι → ℝ := Sum.elim r s
    have ht : Measurable t := by
      intro A hA
      exact ⟨hr.1 hA, hs.1 hA⟩
    have htm : ∀ z, t z ∈ D.menu := by
      rintro (x | y)
      · exact hr.2.1 x
      · exact hs.2.1 y
    have hE := expectedPayoff_tagged (X := X) (Y := Y) (M := M)
      hp hq e he D t ht htm
    have h := decisionValue_bound M D (t ∘ e)
      (D.admissible M _ (ht.comp e.measurable) (fun m => htm (e m)))
    rw [hE] at h
    exact h

theorem integrable_unit_dirac (f : Unit → ℝ) :
    Integrable f (Measure.dirac ()) := by
  have he : f = fun _ => f () := by
    funext x
    cases x
    rfl
  rw [he]
  exact integrable_const _

/-- The one-point signal experiment used as the decision-value baseline. -/
def nullExperiment (ι : Type v) [Fintype ι] : Experiment.{0,v} ι where
  Signal := Unit
  law := fun _ => Measure.dirac ()
  probability := fun _ => inferInstance
  ac := by
    intro i k s hs
    exact hs
  moments := fun _ _ => integrable_unit_dirac _

theorem decisionValue_null_le (X : Experiment ι) (D : BoundedProblem ι) :
    decisionValue (nullExperiment ι) D ≤ decisionValue X D := by
  apply decisionValue_le
  intro r hr
  have hb := (decisionValue_bound X D).constant_action (hr.2.1 ())
  change (∑ i, D.prior i * ∫ u : Unit, r u i ∂(Measure.dirac ())) ≤ decisionValue X D
  simp only [integral_dirac]
  exact hb

/-- Value of the observation relative to having no information. -/
def decisionGain (X : Experiment ι) (D : BoundedProblem ι) : ℝ :=
  decisionValue X D - decisionValue (nullExperiment ι) D

theorem decisionGain_nonneg (X : Experiment ι) (D : BoundedProblem ι) :
    0 ≤ decisionGain X D :=
  sub_nonneg.mpr (decisionValue_null_le X D)

theorem blackwell_iff_gain [Nonempty ι] (X Y : Experiment ι) :
    Blackwell X Y ↔ ∀ D : BoundedProblem ι, decisionGain Y D ≤ decisionGain X D := by
  rw [blackwell_iff_decisionValue]
  constructor
  · intro h D
    exact sub_le_sub (h D) le_rfl
  · intro h D
    have hg := h D
    unfold decisionGain at hg
    linarith only [hg]

theorem decisionGain_tagged {X : Experiment ι} {Y : Experiment ι}
    {M : Experiment ι} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hM : IsTaggedMixture p q X Y M) (D : BoundedProblem ι) :
    decisionGain M D = p * decisionGain X D + q * decisionGain Y D := by
  unfold decisionGain
  rw [decisionValue_tagged hp hq hM D]
  calc
    _ = p * decisionValue X D + q * decisionValue Y D -
        (p + q) * decisionValue (nullExperiment ι) D := by rw [hpq, one_mul]
    _ = _ := by ring

/-- Mapping the null signal needs no assumptions about measurable
singletons in the other branch. -/
theorem map_null_inr (S : Type*) [MeasurableSpace S] :
    (Measure.dirac ()).map (Sum.inr : Unit → S ⊕ Unit) =
      Measure.dirac (Sum.inr ()) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_inr hs,
    Measure.dirac_apply' _ (measurable_inr hs), Measure.dirac_apply' _ hs] <;>
    simp [Set.indicator]

theorem IsDilution.tagged {X Z : Experiment ι} {a : ℝ} (h : IsDilution a X Z) :
    IsTaggedMixture a (1 - a) X (nullExperiment ι) Z := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, ?_⟩
  intro i
  change (Z.law i).map e =
    ENNReal.ofReal a • (X.law i).map (Sum.inl : X.Signal → X.Signal ⊕ Unit) +
    ENNReal.ofReal (1 - a) • (Measure.dirac ()).map (Sum.inr : Unit → X.Signal ⊕ Unit)
  rw [map_null_inr]
  exact he i

theorem decisionGain_dilution {X Z : Experiment ι} {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hZ : IsDilution a X Z) (D : BoundedProblem ι) :
    decisionGain Z D = a * decisionGain X D := by
  rw [decisionGain_tagged ha (sub_nonneg.mpr ha1) (by ring) hZ.tagged D]
  simp [decisionGain]

/-- Reduction of cost affinity to the construction of actual products and
dilutions and their two elementary signal-space decompositions. No extra
assumption about optimal decision values or cost regularity is used. -/
theorem CostAxioms.affine_of_product_splits [Nonempty ι]
    {C : Experiment.{u,v} ι → ℝ} (hC : CostAxioms C)
    (prod : Experiment.{u,v} ι → Experiment.{u,v} ι → Experiment.{u,v} ι)
    (dil : ℝ → Experiment.{u,v} ι → Experiment.{u,v} ι)
    (hprod : ∀ X Y, IsProduct X Y (prod X Y))
    (hdil : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ X, IsDilution t X (dil t X))
    (hl : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ X Y,
      IsTaggedMixture t (1 - t) (prod X Y) Y (prod (dil t X) Y))
    (hr : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ X Y,
      IsTaggedMixture t (1 - t) (prod X Y) X (prod X (dil t Y)))
    {X Y M : Experiment.{u,v} ι} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hM : IsTaggedMixture p q X Y M) : C M = p * C X + q * C Y := by
  refine cost_affine_of_decision_values C decisionGain prod dil hC.nonneg
    ?_ ?_ ?_ decisionGain_nonneg ?_ ?_ ?_ ?_ X Y M p q hp hq hpq ?_
  · intro A B h
    exact hC.mono B A ((blackwell_iff_gain B A).mpr h)
  · exact fun A B => hC.additive A B _ (hprod A B)
  · exact fun t ht ht1 A => hC.dilution t ht ht1 A _ (hdil t ht ht1 A)
  · intro A B D
    exact (blackwell_iff_gain _ _).mp (Blackwell.product_right (hprod A B)) D
  · intro t ht ht1 A D
    exact decisionGain_dilution ht ht1 (hdil t ht ht1 A) D
  · intro t ht ht1 A B D
    exact decisionGain_tagged ht (sub_nonneg.mpr ht1) (by ring) (hl t ht ht1 A B) D
  · intro t ht ht1 A B D
    exact decisionGain_tagged ht (sub_nonneg.mpr ht1) (by ring) (hr t ht ht1 A B) D
  · exact decisionGain_tagged hp hq hpq hM

end

end FE001





namespace FE001

noncomputable section

open MeasureTheory Filter
open scoped Classical ENNReal

universe u v w

variable {ι : Type v} [Fintype ι]

/-- Construct an experiment using explicit versions of all pairwise
likelihood ratios. The moment condition is transferred to the library's
Radon–Nikodym derivatives under every sampling state. -/
def experimentOfDensities {S : Type u} [MeasurableSpace S]
    (μ : ι → Measure S) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (ρ : ι → ι → S → ℝ≥0∞)
    (hmeas : ∀ j k, Measurable (ρ j k))
    (hd : ∀ j k, (μ k).withDensity (ρ j k) = μ j)
    (hm : ∀ (i : ι) (a : ι → ι → ℕ),
      Integrable (fun s => ∏ j,
        rowMonomial (fun k => Real.log ((ρ j k s).toReal)) (a j)) (μ i)) :
    Experiment.{u,v} ι := by
  have hac : ∀ i k, μ i ≪ μ k := by
    intro i k
    rw [← hd i k]
    apply withDensity_absolutelyContinuous
  refine { Signal := S, law := μ, probability := hμ, ac := hac, moments := ?_ }
  intro i a
  have hderiv (j k : ι) : (μ j).rnDeriv (μ k) =ᵐ[μ i] ρ j k := by
    letI : IsProbabilityMeasure (μ k) := hμ k
    have he : (μ j).rnDeriv (μ k) =ᵐ[μ k] ρ j k := by
      rw [← hd j k]
      exact Measure.rnDeriv_withDensity _ (hmeas j k)
    exact he.filter_mono (hac i k).ae_le
  have hall : ∀ᵐ s ∂(μ i), ∀ j k, (μ j).rnDeriv (μ k) s = ρ j k s :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => hderiv j k
  apply (hm i a).congr
  filter_upwards [hall] with s hs
  have he : logVector μ s = fun j k => Real.log ((ρ j k s).toReal) := by
    funext j k
    rw [logVector, hs j k]
  rw [he]

/-- The two branch probabilities sum to one even when one branch has
probability zero. -/
theorem taggedMeasure_probability {S : Type u} {T : Type w}
    [MeasurableSpace S] [MeasurableSpace T]
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (μ : Measure S) (ν : Measure T)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (taggedMeasure p q μ ν) := by
  constructor
  unfold taggedMeasure
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply measurable_inl MeasurableSet.univ,
    Measure.map_apply measurable_inr MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one]

/-- A branchwise density changes the two component measures while
preserving their common state-independent mixing weights. -/
theorem taggedMeasure_withDensity {S : Type u} {T : Type w}
    [MeasurableSpace S] [MeasurableSpace T]
    (p q : ℝ) (μ : Measure S) (ν : Measure T)
    {f : S → ℝ≥0∞} {g : T → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (taggedMeasure p q μ ν).withDensity (Sum.elim f g) =
      taggedMeasure p q (μ.withDensity f) (ν.withDensity g) := by
  have hm : Measurable (Sum.elim f g) := by
    intro A hA
    exact ⟨hf hA, hg hA⟩
  apply Measure.ext
  intro s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  unfold taggedMeasure
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map (hm.indicator hs) measurable_inl,
    lintegral_map (hm.indicator hs) measurable_inr,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply measurable_inl hs, Measure.map_apply measurable_inr hs,
    withDensity_apply _ (measurable_inl hs),
    withDensity_apply _ (measurable_inr hs),
    ← lintegral_indicator (measurable_inl hs),
    ← lintegral_indicator (measurable_inr hs)] <;>
    simp [Set.indicator]

/-- Integrability on the disjoint union follows from integrability on
both original signal spaces. -/
theorem integrable_taggedMeasure_of_branches {S : Type u} {T : Type w}
    [MeasurableSpace S] [MeasurableSpace T]
    {p q : ℝ} {μ : Measure S} {ν : Measure T} {f : S ⊕ T → ℝ}
    (hf : Measurable f)
    (hl : Integrable (fun s => f (Sum.inl s)) μ)
    (hr : Integrable (fun t => f (Sum.inr t)) ν) :
    Integrable f (taggedMeasure p q μ ν) := by
  have hl' : Integrable f (μ.map (Sum.inl : S → S ⊕ T)) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_inl.aemeasurable).mpr hl
  have hr' : Integrable f (ν.map (Sum.inr : T → S ⊕ T)) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_inr.aemeasurable).mpr hr
  unfold taggedMeasure
  exact (hl'.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hr'.smul_measure ENNReal.ofReal_ne_top)

/-- Absolute continuity eliminates the singular summand in the Lebesgue
 decomposition. This gives the density reconstruction used below. -/
theorem density_reconstruction {S : Type*} [MeasurableSpace S]
    {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ ≪ ν) : ν.withDensity (μ.rnDeriv ν) = μ := by
  have hd : μ = μ.singularPart ν + ν.withDensity (μ.rnDeriv ν) :=
    μ.haveLebesgueDecomposition_add ν
  obtain ⟨s, _, hs, hsc⟩ := μ.mutuallySingular_singularPart ν
  have hc : μ.singularPart ν sᶜ = 0 := by
    have ht := congrArg (fun m : Measure S => m sᶜ) hd
    change μ sᶜ = (μ.singularPart ν + ν.withDensity (μ.rnDeriv ν)) sᶜ at ht
    rw [Measure.add_apply, h hsc] at ht
    exact (add_eq_zero.mp ht.symm).1
  have hu : μ.singularPart ν Set.univ = 0 := by
    rw [← Set.union_compl_self s]
    exact measure_union_null hs hc
  have hz : μ.singularPart ν = 0 := by
    apply Measure.ext
    intro t _
    change μ.singularPart ν t = 0
    exact measure_mono_null (Set.subset_univ t) hu
  rw [hz, zero_add] at hd
  exact hd.symm

/-- An observed mixture belongs to the full experiment domain. The
likelihood ratio on either branch is the corresponding original ratio,
including for a branch that has zero probability in every state. -/
def Experiment.tagged (X : Experiment.{u,v} ι) (Y : Experiment.{w,v} ι)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    Experiment.{max u w,v} ι := by
  let ρ (j k : ι) : X.Signal ⊕ Y.Signal → ℝ≥0∞ :=
    Sum.elim ((X.law j).rnDeriv (X.law k)) ((Y.law j).rnDeriv (Y.law k))
  have hρ (j k : ι) : Measurable (ρ j k) := by
    intro A hA
    exact ⟨Measure.measurable_rnDeriv (X.law j) (X.law k) hA,
      Measure.measurable_rnDeriv (Y.law j) (Y.law k) hA⟩
  refine experimentOfDensities (fun i => taggedMeasure p q (X.law i) (Y.law i))
    (fun i => taggedMeasure_probability hp hq hpq (X.law i) (Y.law i))
    ρ hρ ?_ ?_
  · intro j k
    unfold ρ
    rw [taggedMeasure_withDensity p q (X.law k) (Y.law k)
      (Measure.measurable_rnDeriv (X.law j) (X.law k))
      (Measure.measurable_rnDeriv (Y.law j) (Y.law k)),
      density_reconstruction (X.ac j k),
      density_reconstruction (Y.ac j k)]
  · intro i a
    apply integrable_taggedMeasure_of_branches
    · have hlog (j k : ι) : Measurable (fun z => Real.log ((ρ j k z).toReal)) :=
        Real.measurable_log.comp (ENNReal.measurable_toReal.comp (hρ j k))
      unfold rowMonomial
      fun_prop
    · exact X.moments i a
    · exact Y.moments i a

theorem Experiment.isTagged (X : Experiment.{u,v} ι) (Y : Experiment.{w,v} ι)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    IsTaggedMixture p q X Y (X.tagged Y p q hp hq hpq) := by
  refine ⟨MeasurableEquiv.refl (X.Signal ⊕ Y.Signal), ?_⟩
  intro i
  change (taggedMeasure p q (X.law i) (Y.law i)).map id = _
  rw [Measure.map_id]

/-- A total choice of the dilution operation. Outside the probability
interval its values are immaterial to the cost conditions. -/
def dilute (a : ℝ) (X : Experiment.{u,v} ι) : Experiment.{u,v} ι :=
  if h : 0 ≤ a ∧ a ≤ 1 then
    X.tagged (nullExperiment ι) a (1 - a) h.1 (sub_nonneg.mpr h.2) (by ring)
  else X

theorem isDilution_dilute (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (X : Experiment.{u,v} ι) : IsDilution a X (dilute a X) := by
  have h : 0 ≤ a ∧ a ≤ 1 := ⟨ha, ha1⟩
  rw [dilute, dif_pos h]
  refine ⟨MeasurableEquiv.refl (X.Signal ⊕ Unit), ?_⟩
  intro i
  change (taggedMeasure a (1 - a) (X.law i) (Measure.dirac ())).map id = _
  rw [Measure.map_id, taggedMeasure, map_null_inr]

/-- A state-independent experiment has zero cost, on any admissible
signal space and for any nonempty set of states. -/
theorem CostAxioms.zero_of_state_independent {C : Experiment.{u,v} ι → ℝ}
    (hC : CostAxioms C) {X : Experiment.{u,v} ι} (j : ι)
    (hX : ∀ i, X.law i = X.law j) : C X = 0 := by
  have hb : Blackwell (dilute 0 X) X := Blackwell.of_state_independent j hX
  have h := hC.mono _ _ hb
  rw [hC.dilution 0 le_rfl zero_le_one X _
    (isDilution_dilute 0 le_rfl zero_le_one X), zero_mul] at h
  exact le_antisymm h (hC.nonneg X)

end

end FE001




namespace FE001

noncomputable section

open MeasureTheory Filter
open scoped Classical ENNReal

universe u v w

variable {ι : Type v} [Fintype ι]

/-- A full matrix of powers, as in the experiment domain. -/
def matrixMonomial (x : ι → ι → ℝ) (a : ι → ι → ℕ) : ℝ :=
  ∏ j, rowMonomial (x j) (a j)

/-- Increase a single exponent, leaving all the other exponents unchanged. -/
def raiseAt (a : ι → ι → ℕ) (j k : ι) (r l : ι) : ℕ :=
  a r l + if r = j then oneAt k l else 0

theorem matrixMonomial_raiseAt (x : ι → ι → ℝ) (a : ι → ι → ℕ)
    (j k : ι) : matrixMonomial x (raiseAt a j k) = matrixMonomial x a * x j k := by
  have hr (r : ι) : rowMonomial (x r) (raiseAt a j k r) =
      rowMonomial (x r) (a r) * (if r = j then x r k else 1) := by
    by_cases h : r = j
    · rw [if_pos h, ← rowMonomial_oneAt (x r) k]
      simp only [rowMonomial, raiseAt, if_pos h, pow_add, Finset.prod_mul_distrib]
    · simp [raiseAt, h, rowMonomial]
  have hs : (∏ r, if r = j then x r k else (1 : ℝ)) = x j k := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro r _ h
      simp [h]
    · simp
  simp only [matrixMonomial, hr, Finset.prod_mul_distrib, hs]

/-- A property stable under multiplication by each factor is stable
under their finite product. -/
theorem stable_mul_finset_product {Ω A : Type*} (P : (Ω → ℝ) → Prop)
    (s : Finset A) (f : A → Ω → ℝ)
    (h : ∀ i, ∀ g, P g → P (fun z => g z * f i z)) :
    ∀ g, P g → P (fun z => g z * ∏ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    simpa only [Finset.prod_empty, mul_one] using hg
  | @insert i s hi ih =>
    intro g hg
    simp only [Finset.prod_insert hi, ← mul_assoc]
    exact ih _ (h i g hg)

/-- Under a product law, coordinatewise sums of two log likelihood
matrices retain every absolute mixed moment. The induction keeps arbitrary
additional monomial factors in both observations, so it does not require
any bound common to the two experiments. -/
theorem integrable_sum_matrixMonomial {S : Type u} {T : Type w}
    [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure S) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : S → ι → ι → ℝ) (R : T → ι → ι → ℝ)
    (hL : ∀ b, Integrable (fun x => matrixMonomial (L x) b) μ)
    (hR : ∀ c, Integrable (fun y => matrixMonomial (R y) c) ν)
    (a : ι → ι → ℕ) :
    Integrable (fun z : S × T => matrixMonomial
      (fun j k => L z.1 j k + R z.2 j k) a) (μ.prod ν) := by
  let P (g : S × T → ℝ) : Prop := ∀ b c : ι → ι → ℕ,
    Integrable (fun z => g z *
      (matrixMonomial (L z.1) b * matrixMonomial (R z.2) c)) (μ.prod ν)
  have hbase : P (fun _ => 1) := by
    intro b c
    simp only [one_mul]
    exact (hL b).mul_prod (hR c)
  have hpow (j k : ι) (n : ℕ) : ∀ g, P g → P (fun z =>
      g z * (L z.1 j k + R z.2 j k) ^ n) := by
    induction n with
    | zero =>
      intro g hg
      simpa only [pow_zero, mul_one] using hg
    | succ n ih =>
      intro g hg b c
      have hl := ih g hg (raiseAt b j k) c
      have hr := ih g hg b (raiseAt c j k)
      refine (hl.add hr).congr ?_
      refine Filter.Eventually.of_forall fun z => ?_
      simp only [Pi.add_apply, matrixMonomial_raiseAt, pow_succ]
      ring
  have hrow (j : ι) : ∀ g, P g → P (fun z =>
      g z * rowMonomial (fun k => L z.1 j k + R z.2 j k) (a j)) := by
    exact stable_mul_finset_product P Finset.univ
      (fun k z => (L z.1 j k + R z.2 j k) ^ a j k)
      (fun k => hpow j k (a j k))
  have hall := stable_mul_finset_product P Finset.univ
    (fun j z => rowMonomial (fun k => L z.1 j k + R z.2 j k) (a j))
    hrow (fun _ => 1) hbase
  simpa [matrixMonomial, rowMonomial] using
    hall (fun _ _ => 0) (fun _ _ => 0)

/-- A density is nonzero almost everywhere under the law it defines. -/
theorem ae_density_ne_zero {S : Type*} [MeasurableSpace S]
    {μ ν : Measure S} {f : S → ℝ≥0∞} (hf : Measurable f)
    (he : ν.withDensity f = μ) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  have hs : MeasurableSet {x | f x = 0} :=
    measurableSet_eq_fun hf measurable_const
  have hi : {x | f x = 0}.indicator f = fun _ => 0 := by
    funext x
    by_cases hx : f x = 0 <;> simp [Set.indicator, hx]
  rw [← he, ae_iff]
  simp only [ne_eq, not_not]
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, hi, lintegral_zero]

theorem Experiment.measurableLog (X : Experiment ι) (j k : ι) :
    Measurable (fun s => logVector X.law s j k) :=
  (measurable_pi_apply k).comp
    ((measurable_pi_apply j).comp (measurable_logVector X.law))

/-- An everywhere positive finite version of the likelihood ratio.
Exponentiating the real log also fixes the value on exceptional sets. -/
def Experiment.likelihood (X : Experiment ι) (j k : ι) (s : X.Signal) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (logVector X.law s j k))

theorem Experiment.measurable_likelihood (X : Experiment ι) (j k : ι) :
    Measurable (X.likelihood j k) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (X.measurableLog j k))

theorem Experiment.withDensity_likelihood (X : Experiment ι) (j k : ι) :
    (X.law k).withDensity (X.likelihood j k) = X.law j := by
  have hd := density_reconstruction (X.ac j k)
  have hn := ae_density_ne_zero (Measure.measurable_rnDeriv (X.law j) (X.law k)) hd
  refine (withDensity_congr_ae ?_).trans hd
  filter_upwards [hn.filter_mono (X.ac k j).ae_le,
    Measure.rnDeriv_lt_top (X.law j) (X.law k)] with s hs ht
  rw [Experiment.likelihood, logVector,
    Real.exp_log (ENNReal.toReal_pos hs ht.ne), ENNReal.ofReal_toReal ht.ne]

/-- Integration against a law specified by a density. -/
theorem lintegral_changed_density {S : Type*} [MeasurableSpace S]
    {μ μ' : Measure S} {f : S → ℝ≥0∞} (hf : Measurable f)
    (he : μ.withDensity f = μ') (K : S → ℝ≥0∞) (hK : Measurable K) :
    (∫⁻ x, K x ∂μ') = ∫⁻ x, f x * K x ∂μ := by
  rw [← he]
  apply lintegral_withDensity_eq_lintegral_mul <;> assumption

/-- Changing the two independent laws by densities changes their joint law
by the product density. The proof uses Tonelli for nonnegative integrands. -/
theorem product_density {S : Type u} {T : Type w}
    [MeasurableSpace S] [MeasurableSpace T]
    {μ μ' : Measure S} {ν ν' : Measure T}
    [IsFiniteMeasure μ] [IsProbabilityMeasure μ']
    [IsFiniteMeasure ν] [IsProbabilityMeasure ν']
    {f : S → ℝ≥0∞} {g : T → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hμ : μ.withDensity f = μ') (hν : ν.withDensity g = ν') :
    (μ.prod ν).withDensity (fun z => f z.1 * g z.2) = μ'.prod ν' := by
  have hi (K : S × T → ℝ≥0∞) (hK : Measurable K) :
      (∫⁻ z, K z ∂(μ'.prod ν')) =
        ∫⁻ z, f z.1 * g z.2 * K z ∂(μ.prod ν) := by
    have hm : Measurable (fun z : S × T => f z.1 * g z.2 * K z) :=
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul hK
    have hcur : Measurable (Function.uncurry (fun (x : S) (y : T) => K (x, y))) := hK
    have hinner : Measurable (fun x => ∫⁻ y, K (x, y) ∂ν') :=
      hcur.lintegral_prod_right
    rw [lintegral_prod _ hK.aemeasurable, lintegral_prod _ hm.aemeasurable,
      lintegral_changed_density hf hμ _ hinner]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hk : Measurable (fun y => K (x, y)) :=
      hK.comp (measurable_const.prodMk measurable_id)
    change f x * (∫⁻ y, K (x, y) ∂ν') = ∫⁻ y, f x * g y * K (x, y) ∂ν
    have hgh : Measurable (fun y => g y * K (x, y)) := hg.mul hk
    rw [lintegral_changed_density hg hν (fun y => K (x, y)) hk,
      ← lintegral_const_mul (f x) hgh]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact (mul_assoc _ _ _).symm
  apply Measure.ext
  intro s hs
  have h1 : Measurable (1 : S × T → ℝ≥0∞) :=
    (measurable_const : Measurable (fun _ : S × T => (1 : ℝ≥0∞)))
  have he := hi (s.indicator (1 : S × T → ℝ≥0∞)) (h1.indicator hs)
  rw [lintegral_indicator_one hs] at he
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, he]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ s <;> simp [Set.indicator, hz]

/-- The independent product belongs to the original full domain. -/
def Experiment.independent (X : Experiment.{u,v} ι) (Y : Experiment.{w,v} ι) :
    Experiment.{max u w,v} ι := by
  let ρ (j k : ι) (z : X.Signal × Y.Signal) := ENNReal.ofReal
    (Real.exp (logVector X.law z.1 j k + logVector Y.law z.2 j k))
  have hρ (j k : ι) : Measurable (ρ j k) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((X.measurableLog j k).comp measurable_fst).add
        ((Y.measurableLog j k).comp measurable_snd)))
  refine experimentOfDensities (fun i => (X.law i).prod (Y.law i))
    (fun _ => inferInstance) ρ hρ ?_ ?_
  · intro j k
    have he : ρ j k = (fun z : X.Signal × Y.Signal =>
        X.likelihood j k z.1 * Y.likelihood j k z.2) := by
      funext z
      simp only [ρ, Experiment.likelihood, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [he]
    exact product_density (X.measurable_likelihood j k) (Y.measurable_likelihood j k)
      (X.withDensity_likelihood j k) (Y.withDensity_likelihood j k)
  · intro i a
    simp only [ρ, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    exact integrable_sum_matrixMonomial (X.law i) (Y.law i)
      (logVector X.law) (logVector Y.law) (X.moments i) (Y.moments i) a

theorem Experiment.isIndependent (X Y : Experiment.{u,v} ι) :
    IsProduct X Y (X.independent Y) := by
  refine ⟨MeasurableEquiv.refl (X.Signal × Y.Signal), ?_⟩
  intro i
  change ((X.law i).prod (Y.law i)).map id = _
  rw [Measure.map_id]

/-- Nonempty states provide a probability law and hence at least one
possible signal, even for a completely arbitrary measurable space. -/
theorem Experiment.signal_nonempty [Nonempty ι] (X : Experiment ι) :
    Nonempty X.Signal := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  by_contra hn
  have he : (Set.univ : Set X.Signal) = ∅ :=
    Set.eq_empty_of_forall_notMem (fun s _ => hn ⟨s⟩)
  have hm : X.law i Set.univ = 1 := measure_univ
  rw [he, measure_empty] at hm
  exact zero_ne_one hm

/-- Nonnegative integration over the two observed branches. -/
theorem lintegral_taggedMeasure {S : Type u} {T : Type w}
    [MeasurableSpace S] [MeasurableSpace T]
    (p q : ℝ) (μ : Measure S) (ν : Measure T)
    (F : S ⊕ T → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂(taggedMeasure p q μ ν)) =
      ENNReal.ofReal p * (∫⁻ x, F (Sum.inl x) ∂μ) +
      ENNReal.ofReal q * (∫⁻ y, F (Sum.inr y) ∂ν) := by
  rw [taggedMeasure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_map hF measurable_inl,
    lintegral_map hF measurable_inr] <;> simp only [smul_eq_mul]

/-- Equality of all measurable nonnegative integrals identifies a
pushforward measure without any regularity of the underlying space. -/
theorem map_eq_of_lintegrals {S : Type u} {T : Type w}
    [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure S} {ν : Measure T} {e : S → T} (he : Measurable e)
    (h : ∀ F : T → ℝ≥0∞, Measurable F →
      (∫⁻ z, F (e z) ∂μ) = ∫⁻ y, F y ∂ν) : μ.map e = ν := by
  apply Measure.ext
  intro s hs
  have h1 : Measurable (1 : T → ℝ≥0∞) :=
    (measurable_const : Measurable (fun _ : T => (1 : ℝ≥0∞)))
  have hF : Measurable (s.indicator (1 : T → ℝ≥0∞)) := h1.indicator hs
  have hi := h _ hF
  rw [← lintegral_map hF he] at hi
  simpa only [lintegral_indicator_one hs] using hi

/-- Relabel a product containing a diluted first observation. The fallback
signal is used only in the proof of measurability of the first projection. -/
def splitTagLeft {S : Type u} [MeasurableSpace S] (s₀ : S)
    (T : Type w) [MeasurableSpace T] :
    ((S ⊕ Unit) × T) ≃ᵐ ((S × T) ⊕ T) where
  toFun z := Sum.elim (fun s => Sum.inl (s, z.2)) (fun _ => Sum.inr z.2) z.1
  invFun := Sum.elim (fun z => (Sum.inl z.1, z.2)) (fun t => (Sum.inr (), t))
  left_inv := by
    rintro ⟨x, y⟩
    cases x with
    | inl s => rfl
    | inr a => cases a; rfl
  right_inv := by
    rintro (⟨s, t⟩ | t) <;> rfl
  measurable_toFun := by
    let A : Set (S ⊕ Unit) := {z | Sum.elim (fun _ => True) (fun _ => False) z}
    have hA : MeasurableSet A := by
      refine ⟨?_, ?_⟩
      · change MeasurableSet ((Sum.inl : S → S ⊕ Unit) ⁻¹' A)
        have he : (Sum.inl : S → S ⊕ Unit) ⁻¹' A = Set.univ := by
          ext s
          simp [A]
        rw [he]
        exact MeasurableSet.univ
      · change MeasurableSet ((Sum.inr : Unit → S ⊕ Unit) ⁻¹' A)
        have he : (Sum.inr : Unit → S ⊕ Unit) ⁻¹' A = ∅ := by
          ext a
          simp [A]
        rw [he]
        exact MeasurableSet.empty
    let g : S ⊕ Unit → S := Sum.elim id (fun _ => s₀)
    have hg : Measurable g := by
      have hc : Measurable (fun _ : Unit => s₀) := measurable_const
      intro B hB
      exact ⟨measurable_id hB, hc hB⟩
    let l : (S ⊕ Unit) × T → (S × T) ⊕ T := fun z => Sum.inl (g z.1, z.2)
    let r : (S ⊕ Unit) × T → (S × T) ⊕ T := fun z => Sum.inr z.2
    have hl : Measurable l :=
      measurable_inl.comp ((hg.comp measurable_fst).prodMk measurable_snd)
    have hr : Measurable r := measurable_inr.comp measurable_snd
    have he : (fun z : (S ⊕ Unit) × T => Sum.elim
        (fun s => (Sum.inl (s, z.2) : (S × T) ⊕ T)) (fun _ => Sum.inr z.2) z.1) =
        (Prod.fst ⁻¹' A).piecewise l r := by
      funext z
      rcases z with ⟨(s | a), t⟩ <;> simp [A, Set.piecewise, l, r, g]
    change Measurable (fun z : (S ⊕ Unit) × T => Sum.elim
      (fun s => (Sum.inl (s, z.2) : (S × T) ⊕ T)) (fun _ => Sum.inr z.2) z.1)
    rw [he]
    exact hl.piecewise (measurable_fst hA) hr
  measurable_invFun := by
    have hl : Measurable (fun z : S × T => ((Sum.inl z.1 : S ⊕ Unit), z.2)) :=
      (measurable_inl.comp measurable_fst).prodMk measurable_snd
    have hr : Measurable (fun t : T => ((Sum.inr () : S ⊕ Unit), t)) :=
      measurable_const.prodMk measurable_id
    intro A hA
    exact ⟨hl hA, hr hA⟩

/-- The second observation may instead be the one that is diluted. -/
def splitTagRight (S : Type u) [MeasurableSpace S]
    {T : Type w} [MeasurableSpace T] (t₀ : T) :
    (S × (T ⊕ Unit)) ≃ᵐ ((S × T) ⊕ S) :=
  let swap : ((T × S) ⊕ S) ≃ᵐ ((S × T) ⊕ S) :=
    { toFun := Sum.elim (fun z => Sum.inl (z.2, z.1)) Sum.inr
      invFun := Sum.elim (fun z => Sum.inl (z.2, z.1)) Sum.inr
      left_inv := by
        rintro (⟨t, s⟩ | s) <;> rfl
      right_inv := by
        rintro (⟨s, t⟩ | s) <;> rfl
      measurable_toFun := by
        have hl : Measurable (fun z : T × S =>
            (Sum.inl (z.2, z.1) : (S × T) ⊕ S)) :=
          measurable_inl.comp (measurable_snd.prodMk measurable_fst)
        have hr : Measurable (Sum.inr : S → (S × T) ⊕ S) := measurable_inr
        intro A hA
        exact ⟨hl hA, hr hA⟩
      measurable_invFun := by
        have hl : Measurable (fun z : S × T =>
            (Sum.inl (z.2, z.1) : (T × S) ⊕ S)) :=
          measurable_inl.comp (measurable_snd.prodMk measurable_fst)
        have hr : Measurable (Sum.inr : S → (T × S) ⊕ S) := measurable_inr
        intro A hA
        exact ⟨hl hA, hr hA⟩ }
  (MeasurableEquiv.prodComm : (S × (T ⊕ Unit)) ≃ᵐ ((T ⊕ Unit) × S)).trans
    ((splitTagLeft t₀ S).trans swap)

/-- The first diluted product reports the joint signal on its reveal
branch and the second observation on its null branch. -/
theorem map_product_diluted_left {S : Type u} {T : Type w}
    [MeasurableSpace S] [MeasurableSpace T]
    (s₀ : S) (p q : ℝ) (μ : Measure S) (ν : Measure T)
    [IsProbabilityMeasure ν] :
    ((taggedMeasure p q μ (Measure.dirac ())).prod ν).map (splitTagLeft s₀ T) =
      taggedMeasure p q (μ.prod ν) ν := by
  apply map_eq_of_lintegrals (splitTagLeft s₀ T).measurable
  intro F hF
  have hc : Measurable (fun z => F (splitTagLeft s₀ T z)) :=
    hF.comp (splitTagLeft s₀ T).measurable
  have hi : Measurable (fun x => ∫⁻ y, F (splitTagLeft s₀ T (x, y)) ∂ν) :=
    hc.lintegral_prod_right
  have hl : Measurable (fun z : S × T => F (Sum.inl z)) :=
    hF.comp measurable_inl
  rw [lintegral_prod _ hc.aemeasurable,
    lintegral_taggedMeasure p q μ (Measure.dirac ()) _ hi,
    lintegral_dirac, lintegral_taggedMeasure p q (μ.prod ν) ν F hF,
    lintegral_prod _ hl.aemeasurable] <;> rfl

/-- The analogous law for a diluted second observation, using Tonelli
in the opposite order. -/
theorem map_product_diluted_right {S : Type u} {T : Type w}
    [MeasurableSpace S] [MeasurableSpace T]
    (t₀ : T) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (μ : Measure S) (ν : Measure T)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.prod (taggedMeasure p q ν (Measure.dirac ()))).map (splitTagRight S t₀) =
      taggedMeasure p q (μ.prod ν) μ := by
  letI : IsProbabilityMeasure (taggedMeasure p q ν (Measure.dirac ())) :=
    taggedMeasure_probability hp hq hpq ν (Measure.dirac ())
  apply map_eq_of_lintegrals (splitTagRight S t₀).measurable
  intro F hF
  have hc : Measurable (fun z => F (splitTagRight S t₀ z)) :=
    hF.comp (splitTagRight S t₀).measurable
  have hi : Measurable (fun y => ∫⁻ x, F (splitTagRight S t₀ (x, y)) ∂μ) :=
    hc.lintegral_prod_left
  have hl : Measurable (fun z : S × T => F (Sum.inl z)) :=
    hF.comp measurable_inl
  rw [lintegral_prod_symm _ hc.aemeasurable,
    lintegral_taggedMeasure p q ν (Measure.dirac ()) _ hi,
    lintegral_dirac, lintegral_taggedMeasure p q (μ.prod ν) μ F hF,
    lintegral_prod_symm _ hl.aemeasurable] <;> rfl

variable [Nonempty ι]

theorem independent_dilute_left (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (X Y : Experiment.{u,v} ι) :
    IsTaggedMixture t (1 - t) (X.independent Y) Y ((dilute t X).independent Y) := by
  have h : 0 ≤ t ∧ t ≤ 1 := ⟨ht, ht1⟩
  rw [dilute, dif_pos h]
  obtain ⟨s₀⟩ := X.signal_nonempty
  refine ⟨splitTagLeft s₀ Y.Signal, ?_⟩
  intro i
  exact map_product_diluted_left s₀ t (1 - t) (X.law i) (Y.law i)

theorem independent_dilute_right (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (X Y : Experiment.{u,v} ι) :
    IsTaggedMixture t (1 - t) (X.independent Y) X (X.independent (dilute t Y)) := by
  have h : 0 ≤ t ∧ t ≤ 1 := ⟨ht, ht1⟩
  rw [dilute, dif_pos h]
  obtain ⟨t₀⟩ := Y.signal_nonempty
  refine ⟨splitTagRight X.Signal t₀, ?_⟩
  intro i
  exact map_product_diluted_right t₀ ht (sub_nonneg.mpr ht1) (by ring)
    (X.law i) (Y.law i)

/-- Affinity for every observed binary mixture follows from the three
cost axioms on the full domain, including the endpoint probabilities. -/
theorem CostAxioms.affine {C : Experiment.{u,v} ι → ℝ} (hC : CostAxioms C)
    {X Y M : Experiment.{u,v} ι} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hM : IsTaggedMixture p q X Y M) : C M = p * C X + q * C Y := by
  exact hC.affine_of_product_splits Experiment.independent dilute
    Experiment.isIndependent isDilution_dilute independent_dilute_left
    independent_dilute_right hp hq hpq hM

end

end FE001



namespace FE001

noncomputable section

open MeasureTheory Filter
open scoped Classical Topology ENNReal

universe u v

variable {ι : Type v} [Fintype ι] [Nonempty ι]

/-- A uniform comparison between decision gains transfers to costs.
The auxiliary experiment W can account for the loss of information from
X to Y at any nonnegative scale r. -/
theorem CostAxioms.scaled_gap {C : Experiment.{u,v} ι → ℝ}
    (hC : CostAxioms C) {X Y W : Experiment.{u,v} ι} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ D : BoundedProblem ι,
      r * (decisionGain X D - decisionGain Y D) ≤ decisionGain W D) :
    r * (C X - C Y) ≤ C W := by
  have hd : 0 < 1 + r := add_pos_of_pos_of_nonneg zero_lt_one hr
  let p := 1 / (1 + r)
  have hp : 0 < p := div_pos zero_lt_one hd
  have hq : 0 ≤ p * r := mul_nonneg hp.le hr
  have ht : p + p * r = 1 := by
    calc
      p + p * r = p * (1 + r) := by ring
      _ = 1 := div_mul_cancel₀ 1 hd.ne'
  have hq1 : p * r ≤ 1 := by linarith only [ht, hp]
  let M := W.tagged Y p (p * r) hp.le hq ht
  have hM : IsTaggedMixture p (p * r) W Y M := W.isTagged Y p (p * r) hp.le hq ht
  have hX := isDilution_dilute (p * r) hq hq1 X
  have hdom : Blackwell M (dilute (p * r) X) := by
    apply (blackwell_iff_gain _ _).mpr
    intro D
    rw [decisionGain_tagged hp.le hq ht hM D, decisionGain_dilution hq hq1 hX D,
      mul_assoc, mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hh := h D
    rw [mul_sub] at hh
    exact sub_le_iff_le_add.mp hh
  have hc := hC.mono _ _ hdom
  rw [hC.dilution _ hq hq1 X _ hX, hC.affine hp.le hq ht hM,
    mul_assoc, mul_assoc, ← mul_add] at hc
  rw [mul_sub, sub_le_iff_le_add]
  exact le_of_mul_le_mul_left hc hp

/-- A single finite-cost auxiliary experiment suffices to establish
convergence of costs along a sequence of information losses. -/
theorem CostAxioms.tendsto_of_gain_bounds {C : Experiment.{u,v} ι → ℝ}
    (hC : CostAxioms C) (X W : Experiment.{u,v} ι)
    (Y : ℕ → Experiment.{u,v} ι)
    (hlo : ∀ n D, decisionGain (Y n) D ≤ decisionGain X D)
    (hhi : ∀ (n : ℕ) D, (n : ℝ) * (decisionGain X D - decisionGain (Y n) D) ≤
      decisionGain W D) : Tendsto (fun n => C (Y n)) atTop (𝓝 (C X)) := by
  have hcost (n : ℕ) : C (Y n) ≤ C X :=
    hC.mono X (Y n) ((blackwell_iff_gain _ _).mpr (hlo n))
  have hgap (n : ℕ) : (n : ℝ) * (C X - C (Y n)) ≤ C W :=
    hC.scaled_gap (Nat.cast_nonneg n) (hhi n)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨m, hm⟩ := exists_nat_gt (C W / (C X - b))
    filter_upwards [eventually_ge_atTop m] with n hn
    have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hm' : C W < (n : ℝ) * (C X - b) :=
      (div_lt_iff₀ (sub_pos.mpr hb)).mp (hm.trans_le hmn)
    by_contra hnb
    have he : C (Y n) ≤ b := le_of_not_gt hnb
    have hle := mul_le_mul_of_nonneg_left (sub_le_sub_left he (C X))
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    exact hm'.not_ge (hle.trans (hgap n))
  · intro b hb
    exact Filter.Eventually.of_forall fun n => (hcost n).trans_lt hb

end

end FE001


namespace FE001

noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped Classical Topology ENNReal

universe u v

variable {ι : Type v} [Fintype ι]

namespace BoundedProblem

variable (D : BoundedProblem ι)

/-- The payoff contribution of a signal whose vector of state densities is x. -/
def score (x a : ι → ℝ) : ℝ := ∑ i, D.prior i * (x i * a i)

/-- An integrable pointwise bound when every coordinate of x is integrable. -/
def majorant (x : ι → ℝ) : ℝ := ∑ i, D.prior i * (|x i| * D.bound)

/-- The supremum of the available linear payoffs at a density vector. -/
def envelope (x : ι → ℝ) : ℝ := sSup ((D.score x) '' D.menu)

theorem continuous_score (x : ι → ℝ) : Continuous (D.score x) := by
  unfold score
  fun_prop

theorem measurable_score {S : Type*} [MeasurableSpace S]
    {x a : S → ι → ℝ} (hx : Measurable x) (ha : Measurable a) :
    Measurable (fun s => D.score (x s) (a s)) := by
  unfold score
  fun_prop

theorem abs_score_le (x : ι → ℝ) {a : ι → ℝ} (ha : a ∈ D.menu) :
    |D.score x a| ≤ D.majorant x := by
  unfold score majorant
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (D.nonneg i), abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (D.bounded _ ha i) (abs_nonneg _)) (D.nonneg i)

theorem score_le (x : ι → ℝ) {a : ι → ℝ} (ha : a ∈ D.menu) :
    D.score x a ≤ D.envelope x := by
  have hb : BddAbove ((D.score x) '' D.menu) := by
    refine ⟨D.majorant x, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact (le_abs_self _).trans (D.abs_score_le x hb)
  exact le_csSup hb ⟨a, ha, rfl⟩

theorem envelope_le {x : ι → ℝ} {b : ℝ}
    (h : ∀ a ∈ D.menu, D.score x a ≤ b) : D.envelope x ≤ b := by
  refine csSup_le (D.available.image (D.score x)) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

theorem mul_envelope_le {x : ι → ℝ} {m b : ℝ} (hm : 0 ≤ m)
    (h : ∀ a ∈ D.menu, m * D.score x a ≤ b) : m * D.envelope x ≤ b := by
  rcases hm.eq_or_lt with he | hp
  · subst m
    obtain ⟨a, ha⟩ := D.available
    simpa only [zero_mul] using h a ha
  · have hu : D.envelope x ≤ b / m := by
      apply D.envelope_le
      intro a ha
      rw [le_div_iff₀ hp, mul_comm]
      exact h a ha
    rw [le_div_iff₀ hp, mul_comm] at hu
    exact hu

theorem abs_envelope_le (x : ι → ℝ) : |D.envelope x| ≤ D.majorant x := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := D.available
    exact (abs_le.mp (D.abs_score_le x ha)).1.trans (D.score_le x ha)
  · apply D.envelope_le
    intro a ha
    exact (le_abs_self _).trans (D.abs_score_le x ha)

theorem envelope_sub_le (x y : ι → ℝ) :
    D.envelope x - D.envelope y ≤ D.majorant (x - y) := by
  apply sub_le_iff_le_add.mpr
  apply D.envelope_le
  intro a ha
  have he : D.score (x - y) a = D.score x a - D.score y a := by
    unfold score
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply]
    ring
  have h := (le_abs_self _).trans (D.abs_score_le (x - y) ha)
  rw [he] at h
  exact (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl (D.score_le y ha))

/-- Continuity follows directly from bounded action payoffs, including
when the menu is neither finite nor closed. -/
theorem continuous_envelope : Continuous D.envelope := by
  have hz : D.majorant 0 = 0 := by simp [majorant]
  apply continuous_iff_continuousAt.mpr
  intro x
  have hl : Continuous (fun y => D.envelope x - D.majorant (x - y)) := by
    unfold majorant
    fun_prop
  have hu : Continuous (fun y => D.majorant (y - x) + D.envelope x) := by
    unfold majorant
    fun_prop
  have hlo : Tendsto (fun y => D.envelope x - D.majorant (x - y)) (𝓝 x)
      (𝓝 (D.envelope x)) := by
    simpa only [sub_self, hz, sub_zero] using hl.tendsto x
  have hhi : Tendsto (fun y => D.majorant (y - x) + D.envelope x) (𝓝 x)
      (𝓝 (D.envelope x)) := by
    simpa only [sub_self, hz, zero_add] using hu.tendsto x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun y => sub_le_comm.mp (D.envelope_sub_le x y))
    (fun y => sub_le_iff_le_add.mp (D.envelope_sub_le y x))

theorem envelope_scale {m : ℝ} (hm : 0 ≤ m) (x : ι → ℝ) :
    D.envelope (fun i => m * x i) = m * D.envelope x := by
  have he (a : ι → ℝ) : D.score (fun i => m * x i) a = m * D.score x a := by
    unfold score
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  apply le_antisymm
  · apply D.envelope_le
    intro a ha
    rw [he]
    exact mul_le_mul_of_nonneg_left (D.score_le x ha) hm
  · apply D.mul_envelope_le hm
    intro a ha
    rw [← he]
    exact D.score_le _ ha

theorem integrable_majorant {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {x : S → ι → ℝ}
    (hi : ∀ i, Integrable (fun s => x s i) μ) :
    Integrable (fun s => D.majorant (x s)) μ := by
  unfold majorant
  apply integrable_finsetSum
  intro i _
  exact ((hi i).abs.mul_const D.bound).const_mul (D.prior i)

theorem integrable_envelope {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {x : S → ι → ℝ} (hx : Measurable x)
    (hi : ∀ i, Integrable (fun s => x s i) μ) :
    Integrable (fun s => D.envelope (x s)) μ := by
  refine (D.integrable_majorant hi).mono'
    (D.continuous_envelope.measurable.comp hx).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs]
  exact D.abs_envelope_le _

theorem integrable_score {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {x a : S → ι → ℝ} (hx : Measurable x)
    (hi : ∀ i, Integrable (fun s => x s i) μ)
    (ha : Measurable a) (hmem : ∀ s, a s ∈ D.menu) :
    Integrable (fun s => D.score (x s) (a s)) μ := by
  refine (D.integrable_majorant hi).mono'
    (D.measurable_score hx ha).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs]
  exact D.abs_score_le _ (hmem s)

/-- Replacing an arbitrary submeasure by its barycenter weakly decreases
its contribution to each decision problem. The assertion also permits
zero mass, with no division by the mass. -/
theorem barycenter_le {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {x : S → ι → ℝ} (hx : Measurable x)
    (hi : ∀ i, Integrable (fun s => x s i) μ)
    {m : ℝ} (hm : 0 ≤ m) (z : ι → ℝ)
    (hz : ∀ i, (∫ s, x s i ∂μ) = m * z i) :
    m * D.envelope z ≤ ∫ s, D.envelope (x s) ∂μ := by
  apply D.mul_envelope_le hm
  intro a ha
  have hs : (∫ s, D.score (x s) a ∂μ) =
      ∑ i, ∫ s, D.prior i * (x s i * a i) ∂μ := by
    unfold score
    apply integral_finsetSum
    intro i _
    exact ((hi i).mul_const (a i)).const_mul (D.prior i)
  calc
    m * D.score z a = ∫ s, D.score (x s) a ∂μ := by
      rw [hs]
      unfold score
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_mul_const, hz i]
      ring
    _ ≤ ∫ s, D.envelope (x s) ∂μ :=
      integral_mono (D.integrable_score hx hi measurable_const (fun _ => ha))
        (D.integrable_envelope hx hi) (fun s => D.score_le (x s) ha)

/-- A measurable maximizer for a finite prefix of available actions.
Ties may be resolved in favor of the latest action. -/
theorem exists_prefix_rule (a : ℕ → ι → ℝ) (ha : ∀ n, a n ∈ D.menu) (n : ℕ) :
    ∃ r : (ι → ℝ) → ι → ℝ, Measurable r ∧ (∀ x, r x ∈ D.menu) ∧
      ∀ x k, k ≤ n → D.score x (a k) ≤ D.score x (r x) := by
  induction n with
  | zero =>
    refine ⟨fun _ => a 0, measurable_const, fun _ => ha 0, ?_⟩
    intro x k hk
    have he : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [he]
  | succ n ih =>
    obtain ⟨r, hr, hm, hb⟩ := ih
    let A : Set (ι → ℝ) := {x | D.score x (r x) ≤ D.score x (a (n + 1))}
    have hA : MeasurableSet A := measurableSet_le
      (D.measurable_score measurable_id hr)
      (D.measurable_score measurable_id measurable_const)
    let t := A.piecewise (fun _ => a (n + 1)) r
    have ht : Measurable t := measurable_const.piecewise hA hr
    have hyes (x : ι → ℝ) (hx : x ∈ A) : t x = a (n + 1) := by simp [t, hx]
    have hno (x : ι → ℝ) (hx : x ∉ A) : t x = r x := by simp [t, hx]
    refine ⟨t, ht, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ A
      · rw [hyes x hx]
        exact ha _
      · rw [hno x hx]
        exact hm x
    · intro x k hk
      have hold : D.score x (r x) ≤ D.score x (t x) := by
        by_cases hx : x ∈ A
        · rw [hyes x hx]
          exact hx
        · rw [hno x hx]
      have hnew : D.score x (a (n + 1)) ≤ D.score x (t x) := by
        by_cases hx : x ∈ A
        · rw [hyes x hx]
        · rw [hno x hx]
          exact le_of_not_ge hx
      by_cases he : k = n + 1
      · rw [he]
        exact hnew
      · exact (hb x k (Nat.le_of_lt_succ (lt_of_le_of_ne hk he))).trans hold

/-- Approximation of the decision envelope by measurable available actions.
A countable dense subset exists because the state set is finite. -/
theorem exists_approximating_rules :
    ∃ r : ℕ → (ι → ℝ) → ι → ℝ,
      (∀ n, Measurable (r n)) ∧ (∀ n x, r n x ∈ D.menu) ∧
      ∀ x, Tendsto (fun n => D.score x (r n x)) atTop (𝓝 (D.envelope x)) := by
  obtain ⟨a₀, ha₀⟩ := D.available
  letI : Nonempty ↥D.menu := ⟨⟨a₀, ha₀⟩⟩
  let seq : ℕ → ↥D.menu := denseSeq _
  have hseq : DenseRange seq := denseRange_denseSeq _
  let a (n : ℕ) : ι → ℝ := (seq n).val
  have ha (n : ℕ) : a n ∈ D.menu := (seq n).property
  let r (n : ℕ) := Classical.choose (D.exists_prefix_rule a ha n)
  have hr (n : ℕ) : Measurable (r n) ∧ (∀ x, r n x ∈ D.menu) ∧
      ∀ x k, k ≤ n → D.score x (a k) ≤ D.score x (r n x) :=
    Classical.choose_spec (D.exists_prefix_rule a ha n)
  refine ⟨r, fun n => (hr n).1, fun n => (hr n).2.1, ?_⟩
  intro x
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hex : ∃ k, b < D.score x (a k) := by
      by_contra hn
      apply hb.not_ge
      apply D.envelope_le
      intro y hy
      let A : Set ↥D.menu := {z | D.score x z.val ≤ b}
      have hc : IsClosed A := isClosed_le
        ((D.continuous_score x).comp continuous_subtype_val) continuous_const
      have hsub : Set.range seq ⊆ A := by
        rintro _ ⟨k, rfl⟩
        exact le_of_not_gt (fun h => hn ⟨k, h⟩)
      exact closure_minimal hsub hc (hseq ⟨y, hy⟩)
    obtain ⟨k, hk⟩ := hex
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hk.trans_le ((hr n).2.2 x k hn)
  · intro b hb
    exact Filter.Eventually.of_forall fun n =>
      (D.score_le x ((hr n).2.1 x)).trans_lt hb

end BoundedProblem

/-- A common dominating measure with everywhere positive real state
densities. No restriction is placed on the original signal space. -/
structure Presentation (X : Experiment.{u,v} ι) where
  base : Measure X.Signal
  column : X.Signal → ι → ℝ
  measurable : Measurable column
  pos : ∀ s i, 0 < column s i
  density : ∀ i, base.withDensity (fun s => ENNReal.ofReal (column s i)) = X.law i

/-- Extract the positive likelihood coordinates relative to state j
from the entire log likelihood vector. -/
def logColumn (j : ι) (z : ι → ι → ℝ) (i : ι) : ℝ := Real.exp (z i j)

omit [Fintype ι] in
theorem measurable_logColumn (j : ι) : Measurable (logColumn j) := by
  apply measurable_pi_iff.mpr
  intro i
  exact Real.measurable_exp.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

/-- Every experiment has a presentation relative to any chosen state. -/
def Experiment.reference (X : Experiment.{u,v} ι) (j : ι) : Presentation X where
  base := X.law j
  column := logColumn j ∘ logVector X.law
  measurable := (measurable_logColumn j).comp (measurable_logVector X.law)
  pos := fun _ _ => Real.exp_pos _
  density := fun i => X.withDensity_likelihood i j

namespace Presentation

variable {X : Experiment.{u,v} ι} (P : Presentation X)

theorem measurable_coord (i : ι) : Measurable (fun s => P.column s i) :=
  (measurable_pi_apply i).comp P.measurable

/-- Integration with respect to a conditional law expressed in the
common dominating measure. -/
theorem integral_law (i : ι) (f : X.Signal → ℝ) :
    (∫ s, f s ∂(X.law i)) = ∫ s, P.column s i * f s ∂P.base := by
  have hm : Measurable (fun s => ENNReal.ofReal (P.column s i)) :=
    ENNReal.measurable_ofReal.comp (P.measurable_coord i)
  have hf : ∀ᵐ s ∂P.base, ENNReal.ofReal (P.column s i) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [← P.density i, integral_withDensity_eq_integral_toReal_smul hm hf]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun s => ?_
  change (ENNReal.ofReal (P.column s i)).toReal • f s = P.column s i * f s
  rw [ENNReal.toReal_ofReal (P.pos s i).le, smul_eq_mul]

theorem mean (i : ι) : (∫ s, P.column s i ∂P.base) = 1 := by
  have h := P.integral_law i (fun _ => 1)
  simpa using h.symm

theorem integrable (i : ι) : Integrable (fun s => P.column s i) P.base := by
  by_contra hn
  have h := P.mean i
  rw [integral_undef hn] at h
  exact zero_ne_one h

/-- The contribution of a bounded rule is an integral of its pointwise
linear payoff under the common measure. -/
theorem payoff (D : BoundedProblem ι) (r : X.Signal → ι → ℝ)
    (hr : Admissible X D.toDecisionProblem r) :
    expectedPayoff X D.toDecisionProblem r =
      ∫ s, D.score (P.column s) (r s) ∂P.base := by
  have hmul (i : ι) :
      Integrable (fun s => P.column s i * r s i) P.base := by
    refine ((P.integrable i).abs.mul_const D.bound).mono' ?_ ?_
    · exact ((P.measurable_coord i).mul
        ((measurable_pi_apply i).comp hr.1)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun s => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (D.bounded _ (hr.2.1 s) i) (abs_nonneg _)
  have hs : (∫ s, D.score (P.column s) (r s) ∂P.base) =
      ∑ i, ∫ s, D.prior i * (P.column s i * r s i) ∂P.base := by
    unfold BoundedProblem.score
    apply integral_finsetSum
    intro i _
    exact (hmul i).const_mul (D.prior i)
  rw [hs]
  unfold expectedPayoff
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, P.integral_law i (fun s => r s i)]

/-- Optimal decision value is the integral of the envelope for every
bounded menu, including those without maximizing actions. -/
theorem value (D : BoundedProblem ι) :
    decisionValue X D = ∫ s, D.envelope (P.column s) ∂P.base := by
  apply le_antisymm
  · apply decisionValue_le
    intro r hr
    rw [P.payoff D r hr]
    exact integral_mono (D.integrable_score P.measurable P.integrable hr.1 hr.2.1)
      (D.integrable_envelope P.measurable P.integrable)
      (fun s => D.score_le _ (hr.2.1 s))
  · obtain ⟨r, hr, hmem, hlim⟩ := D.exists_approximating_rules
    let a (n : ℕ) := r n ∘ P.column
    have hadm (n : ℕ) : Admissible X D.toDecisionProblem (a n) :=
      D.admissible X _ ((hr n).comp P.measurable) (fun s => hmem n (P.column s))
    have hconv : Tendsto
        (fun n => ∫ s, D.score (P.column s) (a n s) ∂P.base) atTop
        (𝓝 (∫ s, D.envelope (P.column s) ∂P.base)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun s => D.majorant (P.column s)) ?_ (D.integrable_majorant P.integrable) ?_ ?_
      · intro n
        exact (D.measurable_score P.measurable (hadm n).1).aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun s => ?_
        rw [Real.norm_eq_abs]
        exact D.abs_score_le _ ((hadm n).2.1 s)
      · exact Filter.Eventually.of_forall fun s => hlim (P.column s)
    apply le_of_tendsto hconv
    refine Filter.Eventually.of_forall fun n => ?_
    exact (P.payoff D (a n) (hadm n)).symm.le.trans
      (decisionValue_bound X D (a n) (hadm n))

/-- Only the pushforward distribution of the density vector is needed
for decision values. -/
theorem value_map (D : BoundedProblem ι) :
    decisionValue X D = ∫ x, D.envelope x ∂(P.base.map P.column) := by
  rw [P.value D]
  exact (integral_map P.measurable.aemeasurable
    D.continuous_envelope.measurable.aestronglyMeasurable).symm

end Presentation

/-- Equality of density-vector laws implies dominance in the original
order over all decision problems. -/
theorem Blackwell.of_columnLaw [Nonempty ι] {X Y : Experiment.{u,v} ι}
    (P : Presentation X) (Q : Presentation Y)
    (he : P.base.map P.column = Q.base.map Q.column) : Blackwell X Y := by
  apply (blackwell_iff_decisionValue X Y).mpr
  intro D
  exact le_of_eq (by rw [Q.value_map D, P.value_map D, he])

theorem Experiment.reference_map (X : Experiment.{u,v} ι) (j : ι) :
    (X.reference j).base.map (X.reference j).column =
      (logLaw X j).map (logColumn j) := by
  unfold logLaw
  rw [Measure.map_map (measurable_logColumn j) (measurable_logVector X.law)]
  <;> rfl

/-- In particular, a cost satisfying the axioms factors through the law
of the entire log likelihood vector under any one reference state.
This conclusion uses neither continuity nor an assumption on the signal
space beyond measurability. -/
theorem CostAxioms.eq_of_logLaw {C : Experiment.{u,v} ι → ℝ}
    (hC : CostAxioms C) {X Y : Experiment.{u,v} ι} (j : ι)
    (he : logLaw X j = logLaw Y j) : C X = C Y := by
  letI : Nonempty ι := ⟨j⟩
  have hm : (X.reference j).base.map (X.reference j).column =
      (Y.reference j).base.map (Y.reference j).column := by
    rw [X.reference_map j, Y.reference_map j, he]
  exact hC.eq_of_blackwell
    (Blackwell.of_columnLaw (X.reference j) (Y.reference j) hm)
    (Blackwell.of_columnLaw (Y.reference j) (X.reference j) hm.symm)

end

end FE001



namespace FE001

noncomputable section

open MeasureTheory Filter
open scoped Classical Topology ENNReal

universe u v w

variable {ι : Type v} [Fintype ι]

/-- A nonnegative real weight, viewed as a change of measure. -/
def tilt {S : Type*} [MeasurableSpace S] (μ : Measure S) (w : S → ℝ) : Measure S :=
  μ.withDensity (fun s => ENNReal.ofReal (w s))

theorem tilt_univ {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hi : Integrable w μ) :
    tilt μ w Set.univ = ENNReal.ofReal (∫ s, w s ∂μ) := by
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hw)).symm

theorem integral_tilt {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {w : S → ℝ} (hm : Measurable w) (hw : ∀ s, 0 ≤ w s) (f : S → ℝ) :
    (∫ s, f s ∂(tilt μ w)) = ∫ s, w s * f s ∂μ := by
  have htop : ∀ᵐ s ∂μ, ENNReal.ofReal (w s) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hm' : Measurable (fun s => ENNReal.ofReal (w s)) :=
    ENNReal.measurable_ofReal.comp hm
  rw [tilt, integral_withDensity_eq_integral_toReal_smul hm' htop]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  change (ENNReal.ofReal (w s)).toReal • f s = w s * f s
  rw [ENNReal.toReal_ofReal (hw s), smul_eq_mul]

theorem integrable_tilt_iff {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {w f : S → ℝ} (hm : Measurable w) (hw : ∀ s, 0 ≤ w s) (hf : Measurable f) :
    Integrable f (tilt μ w) ↔ Integrable (fun s => w s * f s) μ := by
  have he : (∫⁻ s, ‖f s‖ₑ ∂(tilt μ w)) = ∫⁻ s, ‖w s * f s‖ₑ ∂μ := by
    have hd : μ.withDensity (fun s => ENNReal.ofReal (w s)) = tilt μ w := rfl
    rw [lintegral_changed_density (ENNReal.measurable_ofReal.comp hm) hd _ hf.eNorm]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    change ENNReal.ofReal (w s) * ‖f s‖ₑ = ‖w s * f s‖ₑ
    rw [eNorm_mul, Real.enorm_of_nonneg (hw s)]
  constructor
  · intro h
    refine ⟨(hm.mul hf).aestronglyMeasurable, ?_⟩
    change (∫⁻ s, ‖w s * f s‖ₑ ∂μ) < ∞
    rw [← he]
    exact h.2
  · intro h
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    change (∫⁻ s, ‖f s‖ₑ ∂(tilt μ w)) < ∞
    rw [he]
    exact h.2

/-- Two successive real weights multiply. This is used both for the
retained signals and for the extra atom. -/
theorem tilt_mul {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {f g : S → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ s, 0 ≤ f s) :
    tilt (tilt μ f) g = tilt μ (fun s => f s * g s) := by
  have hd : μ.withDensity (fun s => ENNReal.ofReal (f s)) = tilt μ f := rfl
  have hm : Measurable (fun s => ENNReal.ofReal (g s)) :=
    ENNReal.measurable_ofReal.comp hg
  apply Measure.ext
  intro A hA
  change (tilt μ f).withDensity (fun s => ENNReal.ofReal (g s)) A =
    μ.withDensity (fun s => ENNReal.ofReal (f s * g s)) A
  rw [withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_changed_density (ENNReal.measurable_ofReal.comp hf) hd _ (hm.indicator hA),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ A <;> simp [Set.indicator, hs, ENNReal.ofReal_mul (hf0 s)]

theorem tilt_change {S : Type*} [MeasurableSpace S] {μ ν : Measure S}
    {f w : S → ℝ} (hw : Measurable w) (hw0 : ∀ s, 0 ≤ w s)
    (hf : Measurable f) (hf0 : ∀ s, 0 ≤ f s) (he : tilt μ f = ν) :
    tilt (tilt μ w) f = tilt ν w := by
  rw [← he, tilt_mul μ hw hf hw0, tilt_mul μ hf hw hf0]
  congr 1
  funext s
  exact mul_comm _ _

theorem integrable_tilt_dirac {b : ℝ} (hb : 0 ≤ b) (g : Unit → ℝ) :
    Integrable g (tilt (Measure.dirac ()) (fun _ => b)) := by
  have hg : Measurable g := by
    have he : g = fun _ => g () := by funext x; cases x; rfl
    rw [he]
    exact measurable_const
  exact (integrable_tilt_iff measurable_const (fun _ => hb) hg).mpr
    (integrable_unit_dirac _)

/-- The last atom carries its own mass. The disjoint union here is an
addition of finite measures, so the two outer multipliers are both one. -/
theorem integral_with_extra_atom {S : Type*} [MeasurableSpace S]
    (μ : Measure S) {b : ℝ} (hb : 0 ≤ b)
    (f : S ⊕ Unit → ℝ) (hf : Measurable f)
    (hi : Integrable (fun s => f (Sum.inl s)) μ) :
    (∫ z, f z ∂(taggedMeasure 1 1 μ (tilt (Measure.dirac ()) (fun _ => b)))) =
      (∫ s, f (Sum.inl s) ∂μ) + b * f (Sum.inr ()) := by
  have hl : Integrable f (μ.map (Sum.inl : S → S ⊕ Unit)) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_inl.aemeasurable).mpr hi
  have hr : Integrable f ((tilt (Measure.dirac ()) (fun _ => b)).map
      (Sum.inr : Unit → S ⊕ Unit)) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_inr.aemeasurable).mpr
      (integrable_tilt_dirac hb _)
  rw [integral_taggedMeasure zero_le_one zero_le_one _ _ f hf hl hr,
    one_mul, one_mul, integral_tilt _ measurable_const (fun _ => hb), integral_dirac]

/-- A retention weight may exceed one. Its average under each state must
be strictly below one. The missing mass becomes a single observed atom.
The weighted mixed moments ensure that this construction stays in the
original domain, even for unbounded weights. -/
structure Retention (X : Experiment.{u,v} ι) where
  weight : X.Signal → ℝ
  measurable : Measurable weight
  nonneg : ∀ s, 0 ≤ weight s
  integrable : ∀ i, Integrable weight (X.law i)
  small : ∀ i, (∫ s, weight s ∂(X.law i)) < 1
  moments : ∀ i a, Integrable (fun s => weight s *
    matrixMonomial (logVector X.law s) a) (X.law i)

namespace Retention

variable {X : Experiment.{u,v} ι} (W : Retention X)

def rest (i : ι) : ℝ := 1 - ∫ s, W.weight s ∂(X.law i)

theorem rest_pos (i : ι) : 0 < W.rest i := sub_pos.mpr (W.small i)

def law (i : ι) : Measure (X.Signal ⊕ Unit) :=
  taggedMeasure 1 1 (tilt (X.law i) W.weight)
    (tilt (Measure.dirac ()) (fun _ => W.rest i))

theorem probability (i : ι) : IsProbabilityMeasure (W.law i) := by
  have hμ : 0 ≤ ∫ s, W.weight s ∂(X.law i) := integral_nonneg W.nonneg
  have hu : tilt (Measure.dirac ()) (fun _ => W.rest i) Set.univ =
      ENNReal.ofReal (W.rest i) := by
    rw [tilt_univ (fun _ => (W.rest_pos i).le) (integrable_const _), integral_dirac]
  constructor
  unfold law taggedMeasure
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply measurable_inl MeasurableSet.univ,
    Measure.map_apply measurable_inr MeasurableSet.univ]
  simp only [Set.preimage_univ, ENNReal.ofReal_one, smul_eq_mul, one_mul,
    tilt_univ W.nonneg (W.integrable i), hu]
  rw [← ENNReal.ofReal_add hμ (W.rest_pos i).le, rest, add_sub_cancel, ENNReal.ofReal_one]

/-- The likelihood ratio on the retained branch is unchanged. On the
pooled branch it is the ratio of the two missing masses. -/
def ratio (j k : ι) : X.Signal ⊕ Unit → ℝ≥0∞ :=
  Sum.elim (X.likelihood j k) (fun _ => ENNReal.ofReal (W.rest j / W.rest k))

theorem measurable_ratio (j k : ι) : Measurable (W.ratio j k) := by
  have hc : Measurable (fun _ : Unit => ENNReal.ofReal (W.rest j / W.rest k)) :=
    measurable_const
  intro A hA
  exact ⟨X.measurable_likelihood j k hA, hc hA⟩

theorem density (j k : ι) : (W.law k).withDensity (W.ratio j k) = W.law j := by
  have hl : (tilt (X.law k) W.weight).withDensity (X.likelihood j k) =
      tilt (X.law j) W.weight := by
    exact tilt_change W.measurable W.nonneg
      (Real.measurable_exp.comp (X.measurableLog j k))
      (fun _ => (Real.exp_pos _).le) (X.withDensity_likelihood j k)
  have hr : (tilt (Measure.dirac ()) (fun _ => W.rest k)).withDensity
      (fun _ => ENNReal.ofReal (W.rest j / W.rest k)) =
      tilt (Measure.dirac ()) (fun _ => W.rest j) := by
    change tilt (tilt (Measure.dirac ()) (fun _ => W.rest k))
      (fun _ => W.rest j / W.rest k) = _
    rw [tilt_mul _ measurable_const measurable_const (fun _ => (W.rest_pos k).le)]
    have he : W.rest k * (W.rest j / W.rest k) = W.rest j := by
      rw [mul_comm, div_mul_cancel₀ _ (W.rest_pos k).ne']
    simp only [he]
  have hc : Measurable (fun _ : Unit => ENNReal.ofReal (W.rest j / W.rest k)) :=
    measurable_const
  unfold law ratio
  rw [taggedMeasure_withDensity 1 1 _ _ (X.measurable_likelihood j k) hc, hl, hr]

theorem integrable_retained_moment (i : ι) (a : ι → ι → ℕ) :
    Integrable (fun s => matrixMonomial (logVector X.law s) a)
      (tilt (X.law i) W.weight) := by
  have hm : Measurable (fun s => matrixMonomial (logVector X.law s) a) := by
    have hL := measurable_logVector X.law
    unfold matrixMonomial rowMonomial
    fun_prop
  exact (integrable_tilt_iff W.measurable W.nonneg hm).mpr (W.moments i a)

def pooled : Experiment.{u,v} ι := by
  refine experimentOfDensities W.law W.probability W.ratio W.measurable_ratio
    W.density ?_
  intro i a
  unfold law
  apply integrable_taggedMeasure_of_branches
  · have hlog (j k : ι) : Measurable (fun z => Real.log ((W.ratio j k z).toReal)) :=
      Real.measurable_log.comp (ENNReal.measurable_toReal.comp (W.measurable_ratio j k))
    unfold rowMonomial
    fun_prop
  · change Integrable (fun s => ∏ j, rowMonomial
      (fun k => Real.log ((X.likelihood j k s).toReal)) (a j))
      (tilt (X.law i) W.weight)
    simp only [Experiment.likelihood, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_exp]
    exact W.integrable_retained_moment i a
  · exact integrable_tilt_dirac (W.rest_pos i).le _

/-- A presentation of the pooled experiment retains the original column
on the first branch and puts the missing-mass vector on the new atom. -/
def presentation (P : Presentation X) : Presentation W.pooled where
  base := taggedMeasure 1 1 (tilt P.base W.weight) (Measure.dirac ())
  column := Sum.elim P.column (fun _ => W.rest)
  measurable := by
    have hc : Measurable (fun _ : Unit => W.rest) := measurable_const
    intro A hA
    exact ⟨P.measurable hA, hc hA⟩
  pos := by
    rintro (s | a) i
    · exact P.pos s i
    · exact W.rest_pos i
  density := by
    intro i
    have hl : (tilt P.base W.weight).withDensity
        (fun s => ENNReal.ofReal (P.column s i)) = tilt (X.law i) W.weight := by
      exact tilt_change W.measurable W.nonneg (P.measurable_coord i)
        (fun s => (P.pos s i).le) (P.density i)
    have hc : Measurable (fun _ : Unit => ENNReal.ofReal (W.rest i)) :=
      measurable_const
    have he : (fun z : X.Signal ⊕ Unit => ENNReal.ofReal
        (Sum.elim P.column (fun _ => W.rest) z i)) =
        Sum.elim (fun s => ENNReal.ofReal (P.column s i))
          (fun _ => ENNReal.ofReal (W.rest i)) := by
      funext z
      cases z <;> rfl
    change (taggedMeasure 1 1 (tilt P.base W.weight) (Measure.dirac ())).withDensity
      (fun z => ENNReal.ofReal (Sum.elim P.column (fun _ => W.rest) z i)) = W.law i
    have hm : Measurable (fun s => ENNReal.ofReal (P.column s i)) :=
      ENNReal.measurable_ofReal.comp (P.measurable_coord i)
    rw [he, taggedMeasure_withDensity 1 1 _ _ hm hc, hl]
    rfl

theorem integrable_column (P : Presentation X) (i : ι) :
    Integrable (fun s => P.column s i) (tilt P.base W.weight) := by
  have h := W.integrable i
  rw [← P.density i] at h
  have hi : Integrable (fun s => P.column s i * W.weight s) P.base :=
    (integrable_tilt_iff (P.measurable_coord i) (fun s => (P.pos s i).le)
      W.measurable).mp h
  apply (integrable_tilt_iff W.measurable W.nonneg (P.measurable_coord i)).mpr
  simpa only [mul_comm] using hi

/-- Relative entropy of the pooled experiment, including the contribution
of its new atom. -/
theorem kl_pooled (i k : ι) :
    kl W.pooled i k =
      (∫ s, W.weight s * logVector X.law s i k ∂(X.law i)) +
      W.rest i * Real.log (W.rest i / W.rest k) := by
  let f : X.Signal ⊕ Unit → ℝ := Sum.elim (fun s => logVector X.law s i k)
    (fun _ => Real.log (W.rest i / W.rest k))
  have hf : Measurable f := by
    have hc : Measurable (fun _ : Unit => Real.log (W.rest i / W.rest k)) :=
      measurable_const
    intro A hA
    exact ⟨X.measurableLog i k hA, hc hA⟩
  have hd : (W.law i).rnDeriv (W.law k) =ᵐ[W.law k] W.ratio i k := by
    letI : IsProbabilityMeasure (W.law k) := W.probability k
    rw [← W.density i k]
    exact Measure.rnDeriv_withDensity _ (W.measurable_ratio i k)
  have hac : W.law i ≪ W.law k := W.pooled.ac i k
  have he : (fun z => logVector W.law z i k) =ᵐ[W.law i] f := by
    filter_upwards [hd.filter_mono hac.ae_le] with z hz
    rw [logVector, hz]
    cases z with
    | inl s =>
      change Real.log ((X.likelihood i k s).toReal) = logVector X.law s i k
      rw [Experiment.likelihood, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    | inr a =>
      change Real.log ((ENNReal.ofReal (W.rest i / W.rest k)).toReal) =
        Real.log (W.rest i / W.rest k)
      rw [ENNReal.toReal_ofReal (div_pos (W.rest_pos i) (W.rest_pos k)).le]
  have hi : Integrable (fun s => f (Sum.inl s)) (tilt (X.law i) W.weight) := by
    have h := W.integrable_retained_moment i (raiseAt (fun _ _ => 0) i k)
    simp only [matrixMonomial_raiseAt] at h
    change Integrable (fun s => logVector X.law s i k) (tilt (X.law i) W.weight)
    simpa [matrixMonomial, rowMonomial] using h
  change (∫ z, logVector W.law z i k ∂(W.law i)) = _
  rw [integral_congr_ae he, law,
    integral_with_extra_atom _ (W.rest_pos i).le f hf hi,
    integral_tilt _ W.measurable W.nonneg]
  <;> rfl

end Retention

namespace BoundedProblem

variable (D : BoundedProblem ι)

/-- Loss from an available action relative to the pointwise supremum. -/
def loss (a x : ι → ℝ) : ℝ := D.envelope x - D.score x a

theorem loss_nonneg {a : ι → ℝ} (ha : a ∈ D.menu) (x : ι → ℝ) :
    0 ≤ D.loss a x := sub_nonneg.mpr (D.score_le x ha)

theorem measurable_loss (a : ι → ℝ) : Measurable (D.loss a) := by
  exact D.continuous_envelope.measurable.sub
    (D.measurable_score (x := id) (a := fun _ => a) measurable_id measurable_const)

theorem integrable_loss {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {x : S → ι → ℝ} (hx : Measurable x)
    (hi : ∀ i, Integrable (fun s => x s i) μ)
    {a : ι → ℝ} (ha : a ∈ D.menu) :
    Integrable (fun s => D.loss a (x s)) μ :=
  (D.integrable_envelope hx hi).sub
    (D.integrable_score hx hi measurable_const (fun _ => ha))

theorem null_value : decisionValue (nullExperiment ι) D = D.envelope 1 := by
  apply le_antisymm
  · apply decisionValue_le
    intro r hr
    change (∑ i, D.prior i * ∫ u : Unit, r u i ∂(Measure.dirac ())) ≤ D.envelope 1
    simp only [integral_dirac]
    simpa [score] using D.score_le 1 (hr.2.1 ())
  · apply D.envelope_le
    intro a ha
    simpa [score] using (decisionValue_bound (nullExperiment ι) D).constant_action ha

end BoundedProblem

/-- An available constant action can be subtracted before comparing the
information values. It need not attain the best uninformed payoff. -/
theorem Presentation.integral_loss {X : Experiment.{u,v} ι}
    (P : Presentation X) (D : BoundedProblem ι) {a : ι → ℝ} (ha : a ∈ D.menu) :
    (∫ s, D.loss a (P.column s) ∂P.base) = decisionValue X D - D.score 1 a := by
  have hp := P.payoff D (fun _ => a)
    (D.admissible X _ measurable_const (fun _ => ha))
  have hs : (∫ s, D.score (P.column s) a ∂P.base) = D.score 1 a := by
    rw [← hp]
    simp [expectedPayoff, BoundedProblem.score]
  unfold BoundedProblem.loss
  rw [integral_sub (D.integrable_envelope P.measurable P.integrable)
    (D.integrable_score P.measurable P.integrable measurable_const (fun _ => ha)),
    hs, P.value D]

namespace Retention

variable {X : Experiment.{u,v} ι} (W : Retention X)

theorem weighted_loss_integrable (P : Presentation X) (D : BoundedProblem ι)
    {a : ι → ℝ} (ha : a ∈ D.menu) :
    Integrable (fun s => W.weight s * D.loss a (P.column s)) P.base := by
  have hm : Measurable (fun s => D.loss a (P.column s)) :=
    (D.measurable_loss a).comp P.measurable
  exact (integrable_tilt_iff W.measurable W.nonneg hm).mp
    (D.integrable_loss P.measurable (W.integrable_column P) ha)

/-- Exact accounting of the retained and pooled contributions to loss. -/
theorem pooled_loss (P : Presentation X) (D : BoundedProblem ι)
    {a : ι → ℝ} (ha : a ∈ D.menu) :
    decisionValue W.pooled D - D.score 1 a =
      (∫ s, W.weight s * D.loss a (P.column s) ∂P.base) + D.loss a W.rest := by
  let g : X.Signal ⊕ Unit → ι → ℝ := Sum.elim P.column (fun _ => W.rest)
  let f : X.Signal ⊕ Unit → ℝ := D.loss a ∘ g
  have hg : Measurable g := (W.presentation P).measurable
  have hf : Measurable f := (D.measurable_loss a).comp hg
  have hl : Integrable f ((tilt P.base W.weight).map
      (Sum.inl : X.Signal → X.Signal ⊕ Unit)) := by
    apply (integrable_map_measure hf.aestronglyMeasurable measurable_inl.aemeasurable).mpr
    exact D.integrable_loss P.measurable (W.integrable_column P) ha
  have hr : Integrable f ((Measure.dirac ()).map
      (Sum.inr : Unit → X.Signal ⊕ Unit)) := by
    apply (integrable_map_measure hf.aestronglyMeasurable measurable_inr.aemeasurable).mpr
    exact integrable_unit_dirac _
  rw [← (W.presentation P).integral_loss D ha]
  change (∫ z, f z ∂(taggedMeasure 1 1 (tilt P.base W.weight) (Measure.dirac ()))) = _
  rw [integral_taggedMeasure zero_le_one zero_le_one _ _ f hf hl hr,
    one_mul, one_mul, integral_dirac, integral_tilt _ W.measurable W.nonneg]
  <;> rfl

theorem retained_loss_le (P : Presentation X) (D : BoundedProblem ι)
    {a : ι → ℝ} (ha : a ∈ D.menu) :
    (∫ s, W.weight s * D.loss a (P.column s) ∂P.base) ≤
      decisionValue W.pooled D - D.score 1 a := by
  rw [W.pooled_loss P D ha]
  exact le_add_of_nonneg_right (D.loss_nonneg ha _)

/-- Pooling some of the signals of a half-dilution cannot increase any
information gain. The same proof covers a zero-mass retained branch. -/
theorem gain_le_half (P : Presentation X) (hw : ∀ s, W.weight s ≤ 1 / 2)
    (D : BoundedProblem ι) : decisionGain W.pooled D ≤ (1 / 2) * decisionGain X D := by
  have hu : D.envelope W.rest ≤ D.envelope W.rest +
      (1 / 2) * (decisionValue X D + D.envelope 1) - decisionValue W.pooled D := by
    apply D.envelope_le
    intro a ha
    have hI : (∫ s, W.weight s * D.loss a (P.column s) ∂P.base) ≤
        (1 / 2) * (decisionValue X D - D.score 1 a) := by
      rw [← P.integral_loss D ha, ← integral_const_mul]
      exact integral_mono (W.weighted_loss_integrable P D ha)
        ((D.integrable_loss P.measurable P.integrable ha).const_mul (1 / 2 : ℝ))
        (fun s => mul_le_mul_of_nonneg_right (hw s) (D.loss_nonneg ha _))
    have he := W.pooled_loss P D ha
    unfold BoundedProblem.loss at he hI
    linarith only [he, hI, D.score_le 1 ha]
  unfold decisionGain
  rw [D.null_value]
  linarith only [hu]

/-- One auxiliary retention weight can pay for the information lost in
many different truncations. The pointwise comparison only concerns the
retained branches. The residual atoms are handled by nonnegativity of loss. -/
theorem gain_gap_le (A : Retention X) (P : Presentation X) {r : ℝ} (hr : 0 ≤ r)
    (hcover : ∀ s, r * (1 / 2) ≤ W.weight s + r * A.weight s)
    (D : BoundedProblem ι) :
    r * ((1 / 2) * decisionGain X D - decisionGain A.pooled D) ≤
      decisionGain W.pooled D := by
  have hc : 0 ≤ 1 + r * (1 / 2) :=
    add_nonneg zero_le_one (mul_nonneg hr (by norm_num))
  have hu : (1 + r * (1 / 2)) * D.envelope 1 ≤
      decisionValue W.pooled D + r * decisionValue A.pooled D -
        r * (1 / 2) * decisionValue X D := by
    apply D.mul_envelope_le hc
    intro a ha
    have hw := W.weighted_loss_integrable P D ha
    have hA := A.weighted_loss_integrable P D ha
    have hI : r * (1 / 2) * (decisionValue X D - D.score 1 a) ≤
        (∫ s, W.weight s * D.loss a (P.column s) ∂P.base) +
        r * (∫ s, A.weight s * D.loss a (P.column s) ∂P.base) := by
      rw [← P.integral_loss D ha, ← integral_const_mul, ← integral_const_mul,
        ← integral_add hw (hA.const_mul r)]
      apply integral_mono
        ((D.integrable_loss P.measurable P.integrable ha).const_mul (r * (1 / 2)))
        (hw.add (hA.const_mul r))
      intro s
      have h := mul_le_mul_of_nonneg_right (hcover s) (D.loss_nonneg ha (P.column s))
      rw [add_mul, mul_assoc r (A.weight s)] at h
      exact h
    have hW := W.retained_loss_le P D ha
    have hAr := mul_le_mul_of_nonneg_left (A.retained_loss_le P D ha) hr
    linarith only [hI, hW, hAr]
  unfold decisionGain
  rw [D.null_value]
  linarith only [hu]

/-- Keep half of the original signal law on a sublevel set of the
auxiliary weight. All remaining probability is sent to the new atom. -/
def cut (n : ℕ) : Set X.Signal := {s | W.weight s ≤ (n : ℝ)}

def kept (n : ℕ) : X.Signal → ℝ :=
  (W.cut n).piecewise (fun _ => 1 / 2) (fun _ => 0)

theorem measurable_kept (n : ℕ) : Measurable (W.kept n) := by
  have hs : MeasurableSet (W.cut n) := measurableSet_le W.measurable measurable_const
  exact measurable_const.piecewise hs measurable_const

theorem kept_bounds (n : ℕ) (s : X.Signal) :
    0 ≤ W.kept n s ∧ W.kept n s ≤ 1 / 2 := by
  by_cases hs : s ∈ W.cut n <;> simp [kept, hs] <;> norm_num

theorem kept_integrable (n : ℕ) (i : ι) : Integrable (W.kept n) (X.law i) := by
  refine (integrable_const (μ := X.law i) (1 / 2 : ℝ)).mono'
    (W.measurable_kept n).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (W.kept_bounds n s).1]
  exact (W.kept_bounds n s).2

theorem kept_mul_integrable (n : ℕ) {i : ι} {f : X.Signal → ℝ}
    (hf : Integrable f (X.law i)) :
    Integrable (fun s => W.kept n s * f s) (X.law i) := by
  refine (hf.abs.const_mul (1 / 2 : ℝ)).mono'
    ((W.measurable_kept n).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.kept_bounds n s).1]
  exact mul_le_mul_of_nonneg_right (W.kept_bounds n s).2 (abs_nonneg _)

def truncation (n : ℕ) : Retention X where
  weight := W.kept n
  measurable := W.measurable_kept n
  nonneg := fun s => (W.kept_bounds n s).1
  integrable := W.kept_integrable n
  small := by
    intro i
    have h : (∫ s, W.kept n s ∂(X.law i)) ≤ ∫ _s, (1 / 2 : ℝ) ∂(X.law i) :=
      integral_mono (W.kept_integrable n i) (integrable_const _)
        (fun s => (W.kept_bounds n s).2)
    have h' : (∫ s, W.kept n s ∂(X.law i)) ≤ 1 / 2 := by simpa using h
    exact h'.trans_lt (by norm_num)
  moments := fun i a => W.kept_mul_integrable n (X.moments i a)

theorem cover (n : ℕ) (s : X.Signal) :
    (n : ℝ) * (1 / 2) ≤ W.weight s + (n : ℝ) * (W.truncation n).weight s := by
  change (n : ℝ) * (1 / 2) ≤ W.weight s + (n : ℝ) * W.kept n s
  by_cases hs : s ∈ W.cut n
  · have he : W.kept n s = 1 / 2 := by simp [kept, hs]
    rw [he]
    exact le_add_of_nonneg_left (W.nonneg s)
  · have he : W.kept n s = 0 := by simp [kept, hs]
    have ht : (n : ℝ) < W.weight s := lt_of_not_ge hs
    rw [he, mul_zero, add_zero]
    linarith only [ht, Nat.cast_nonneg (α := ℝ) n]

/-- The sequence of truncations converges in cost to the half-diluted
experiment. This uses no continuity or countable affinity of the cost. -/
theorem tendsto_cost [Nonempty ι] {C : Experiment.{u,v} ι → ℝ}
    (hC : CostAxioms C) (P : Presentation X) :
    Tendsto (fun n => C (W.truncation n).pooled) atTop (𝓝 ((1 / 2) * C X)) := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hd := isDilution_dilute (1 / 2) h0 h1 X
  rw [← hC.dilution (1 / 2) h0 h1 X _ hd]
  apply hC.tendsto_of_gain_bounds (dilute (1 / 2) X) W.pooled
    (fun n => (W.truncation n).pooled)
  · intro n D
    rw [decisionGain_dilution h0 h1 hd D]
    exact (W.truncation n).gain_le_half P (fun s => (W.kept_bounds n s).2) D
  · intro n D
    rw [decisionGain_dilution h0 h1 hd D]
    exact W.gain_gap_le (W.truncation n) P (Nat.cast_nonneg n) (W.cover n) D

/-- The same truncations converge in every fixed retained integral.
This limit is ordinary dominated convergence of measurable functions. -/
theorem tendsto_kept_integral {i : ι} {f : X.Signal → ℝ}
    (hf : Integrable f (X.law i)) :
    Tendsto (fun n => ∫ s, W.kept n s * f s ∂(X.law i)) atTop
      (𝓝 ((1 / 2) * ∫ s, f s ∂(X.law i))) := by
  rw [← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence
    (fun s => (1 / 2 : ℝ) * |f s|) ?_ (hf.abs.const_mul _) ?_ ?_
  · exact fun n => (W.kept_mul_integrable n hf).aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.kept_bounds n s).1]
    exact mul_le_mul_of_nonneg_right (W.kept_bounds n s).2 (abs_nonneg _)
  · refine Filter.Eventually.of_forall fun s => ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (W.weight s)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hs : s ∈ W.cut n := hm.le.trans hmn
    simp [kept, hs]

theorem tendsto_rest (i : ι) :
    Tendsto (fun n => (W.truncation n).rest i) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := W.tendsto_kept_integral (i := i)
    (integrable_const (μ := X.law i) (1 : ℝ))
  have h' : Tendsto (fun n => ∫ s, W.kept n s ∂(X.law i)) atTop
      (𝓝 (1 / 2 : ℝ)) := by simpa using h
  have he : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub h'
  rw [he] at hl
  exact hl

theorem tendsto_kl (i k : ι) :
    Tendsto (fun n => kl (W.truncation n).pooled i k) atTop
      (𝓝 ((1 / 2) * kl X i k)) := by
  have hp : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hd := (W.tendsto_rest i).div (W.tendsto_rest k) hp
  have hn : (1 / 2 : ℝ) / (1 / 2) ≠ 0 := by norm_num
  have hlog : Tendsto (fun n => Real.log
      ((W.truncation n).rest i / (W.truncation n).rest k)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log hn).tendsto.comp hd
    simpa only [Function.comp_def, Pi.div_apply, div_self hp, Real.log_one] using h
  have hl := W.tendsto_kept_integral (integrable_logRatio X i i k)
  have h := hl.add ((W.tendsto_rest i).mul hlog)
  simp only [mul_zero, add_zero] at h
  simp only [kl_pooled]
  exact h

theorem tendsto_klCost (β : ι → ι → ℝ) :
    Tendsto (fun n => klCost β (W.truncation n).pooled) atTop
      (𝓝 ((1 / 2) * klCost β X)) := by
  unfold klCost
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun k _ => ?_
  rw [mul_left_comm (1 / 2 : ℝ) (β i k)]
  exact (W.tendsto_kl i k).const_mul (β i k)

end Retention

/-- The positive density coordinates lie almost surely in some closed
box contained in the positive orthant. The box may depend on the experiment.
The bound is stated in logarithmic coordinates. -/
def HasBoundedPresentation (X : Experiment.{u,v} ι) : Prop :=
  ∃ P : Presentation X, ∃ R : ℝ, ∀ᵐ s ∂P.base, ∀ i, |Real.log (P.column s i)| ≤ R

theorem ae_taggedMeasure {S : Type u} {T : Type w}
    [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure S} {ν : Measure T} {p q : ℝ} {F : S ⊕ T → Prop}
    (hm : MeasurableSet {z | F z})
    (hl : ∀ᵐ s ∂μ, F (Sum.inl s)) (hr : ∀ᵐ t ∂ν, F (Sum.inr t)) :
    ∀ᵐ z ∂(taggedMeasure p q μ ν), F z := by
  rw [ae_iff] at hl hr ⊢
  have hb : MeasurableSet {z | ¬ F z} := hm.compl
  unfold taggedMeasure
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply measurable_inl hb, Measure.map_apply measurable_inr hb]
  change ENNReal.ofReal p • μ {s | ¬ F (Sum.inl s)} +
    ENNReal.ofReal q • ν {t | ¬ F (Sum.inr t)} = 0
  rw [hl, hr, smul_zero, smul_zero, add_zero]

/-- A bound is needed only where the retained weight is nonzero. The
single residual atom always has a finite logarithmic bound. -/
theorem Retention.bounded_pooled [Nonempty ι] {X : Experiment.{u,v} ι}
    (W : Retention X) (P : Presentation X) (R : ℝ)
    (hR : ∀ s, W.weight s ≠ 0 → ∀ i, |Real.log (P.column s i)| ≤ R) :
    HasBoundedPresentation W.pooled := by
  let b := finiteMax (fun i => |Real.log (W.rest i)|)
  let M := max R b
  let Q := W.presentation P
  refine ⟨Q, M, ?_⟩
  let F : X.Signal ⊕ Unit → Prop := fun z => ∀ i, |Real.log (Q.column z i)| ≤ M
  have hm : MeasurableSet {z | F z} := by
    have he : {z | F z} = ⋂ i : ι, {z | |Real.log (Q.column z i)| ≤ M} := by
      ext z
      constructor
      · intro hz
        exact Set.mem_iInter.mpr fun i => hz i
      · intro hz i
        exact Set.mem_iInter.mp hz i
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (continuous_abs.measurable.comp (Real.measurable_log.comp (Q.measurable_coord i)))
      measurable_const
  have hd : P.base.withDensity (fun s => ENNReal.ofReal (W.weight s)) =
      tilt P.base W.weight := rfl
  have hn := ae_density_ne_zero (ENNReal.measurable_ofReal.comp W.measurable) hd
  change ∀ᵐ z ∂(taggedMeasure 1 1 (tilt P.base W.weight) (Measure.dirac ())), F z
  apply ae_taggedMeasure hm
  · filter_upwards [hn] with s hs
    have hw : W.weight s ≠ 0 := by
      intro he
      apply hs
      change ENNReal.ofReal (W.weight s) = 0
      rw [he, ENNReal.ofReal_zero]
    intro i
    exact (hR s hw i).trans (le_max_left R b)
  · refine Filter.Eventually.of_forall fun _ i => ?_
    exact (le_finiteMax (fun j => |Real.log (W.rest j)|) i).trans (le_max_right R b)

/-- A single integrable polynomial in the log likelihood ratios will
control all the tails. Multiplication by it only raises existing exponents. -/
def logMagnitude (X : Experiment.{u,v} ι) (j : ι) (s : X.Signal) : ℝ :=
  ∑ k, (logVector X.law s k j) ^ 2

theorem logMagnitude_nonneg (X : Experiment.{u,v} ι) (j : ι) (s : X.Signal) :
    0 ≤ logMagnitude X j s := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem measurable_logMagnitude (X : Experiment.{u,v} ι) (j : ι) :
    Measurable (logMagnitude X j) := by
  have hL := measurable_logVector X.law
  unfold logMagnitude
  fun_prop

theorem integrable_logMagnitude_mul (X : Experiment.{u,v} ι) (j i : ι)
    (a : ι → ι → ℕ) :
    Integrable (fun s => logMagnitude X j s * matrixMonomial (logVector X.law s) a)
      (X.law i) := by
  unfold logMagnitude
  simp only [Finset.sum_mul]
  apply integrable_finsetSum
  intro k _
  have h : Integrable (fun s => matrixMonomial (logVector X.law s)
      (raiseAt (raiseAt a k j) k j)) (X.law i) :=
    X.moments i (raiseAt (raiseAt a k j) k j)
  refine h.congr (Filter.Eventually.of_forall fun s => ?_)
  change matrixMonomial (logVector X.law s) (raiseAt (raiseAt a k j) k j) =
    (logVector X.law s k j) ^ 2 * matrixMonomial (logVector X.law s) a
  rw [matrixMonomial_raiseAt, matrixMonomial_raiseAt]
  ring

theorem integrable_logMagnitude (X : Experiment.{u,v} ι) (j i : ι) :
    Integrable (logMagnitude X j) (X.law i) := by
  simpa [matrixMonomial, rowMonomial] using
    integrable_logMagnitude_mul X j i (fun _ _ => 0)

/-- A common positive scaling keeps the weighted mass strictly below one
in every state. The construction uses only the finiteness of second moments
for this normalization and all mixed moments for the higher orders. -/
theorem exists_magnitude_retention (X : Experiment.{u,v} ι) (j : ι) :
    ∃ W : Retention X, ∃ c : ℝ, 0 < c ∧ ∀ s, W.weight s = c * logMagnitude X j s := by
  letI : Nonempty ι := ⟨j⟩
  let m (i : ι) := ∫ s, logMagnitude X j s ∂(X.law i)
  let b := finiteMax m
  have hb : 0 ≤ b :=
    (integral_nonneg (μ := X.law j) (logMagnitude_nonneg X j)).trans (le_finiteMax m j)
  have hd : 0 < b + 1 := add_pos_of_nonneg_of_pos hb zero_lt_one
  let c := 1 / (b + 1)
  have hc : 0 < c := div_pos zero_lt_one hd
  have hs (i : ι) : (∫ s, c * logMagnitude X j s ∂(X.law i)) < 1 := by
    rw [integral_const_mul]
    change (1 / (b + 1)) * m i < 1
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hd]
    exact (le_finiteMax m i).trans_lt (lt_add_one b)
  let W : Retention X :=
    { weight := fun s => c * logMagnitude X j s
      measurable := measurable_const.mul (measurable_logMagnitude X j)
      nonneg := fun s => mul_nonneg hc.le (logMagnitude_nonneg X j s)
      integrable := fun i => (integrable_logMagnitude X j i).const_mul c
      small := hs
      moments := by
        intro i a
        simp only [mul_assoc]
        exact (integrable_logMagnitude_mul X j i a).const_mul c }
  exact ⟨W, c, hc, fun _ => rfl⟩

/-- Sublevel sets of the polynomial weight bound each reference log
coordinate. No bound is imposed on the original experiment. -/
theorem exists_bounded_truncations (X : Experiment.{u,v} ι) (j : ι) :
    ∃ W : Retention X, ∀ n, HasBoundedPresentation (W.truncation n).pooled := by
  letI : Nonempty ι := ⟨j⟩
  obtain ⟨W, c, hc, he⟩ := exists_magnitude_retention X j
  refine ⟨W, ?_⟩
  intro n
  apply (W.truncation n).bounded_pooled (X.reference j) ((n : ℝ) / c + 1)
  intro s hs i
  have hcut : s ∈ W.cut n := by
    by_contra h
    apply hs
    change W.kept n s = 0
    simp [Retention.kept, h]
  have hweight : W.weight s ≤ (n : ℝ) := hcut
  rw [he] at hweight
  have hsq : (logVector X.law s i j) ^ 2 ≤ (n : ℝ) / c := by
    have hle : (logVector X.law s i j) ^ 2 ≤ logMagnitude X j s :=
      Finset.single_le_sum (f := fun k => (logVector X.law s k j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    apply hle.trans
    rw [le_div_iff₀ hc, mul_comm]
    exact hweight
  change |Real.log (Real.exp (logVector X.law s i j))| ≤ (n : ℝ) / c + 1
  rw [Real.log_exp]
  apply abs_le.mpr
  constructor
  · linarith only [hsq, sq_nonneg (logVector X.law s i j + 1),
      sq_nonneg (logVector X.law s i j)]
  · linarith only [hsq, sq_nonneg (logVector X.law s i j - 1),
      sq_nonneg (logVector X.law s i j)]

/-- Full-domain determination by bounded presentations. The auxiliary
experiment depends on X alone and therefore works for both costs. -/
theorem CostAxioms.eq_of_bounded [Nonempty ι]
    {C F : Experiment.{u,v} ι → ℝ} (hC : CostAxioms C) (hF : CostAxioms F)
    (h : ∀ X, HasBoundedPresentation X → C X = F X)
    (X : Experiment.{u,v} ι) : C X = F X := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨W, hw⟩ := exists_bounded_truncations X j
  have hc := W.tendsto_cost hC (X.reference j)
  have hf := W.tendsto_cost hF (X.reference j)
  have he : (fun n => C (W.truncation n).pooled) =
      (fun n => F (W.truncation n).pooled) := by
    funext n
    exact h _ (hw n)
  rw [he] at hc
  have hh := tendsto_nhds_unique hc hf
  linarith only [hh]

/-- For a KL formula the transfer needs no separate axiomatization of
relative entropy as a cost. Its convergence follows from the exact pooled
formula and dominated convergence on the original signal space. -/
theorem CostAxioms.kl_of_bounded [Nonempty ι]
    {C : Experiment.{u,v} ι → ℝ} (hC : CostAxioms C) (β : ι → ι → ℝ)
    (h : ∀ X, HasBoundedPresentation X → C X = klCost β X)
    (X : Experiment.{u,v} ι) : C X = klCost β X := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨W, hw⟩ := exists_bounded_truncations X j
  have hc := W.tendsto_cost hC (X.reference j)
  have hf := W.tendsto_klCost β
  have he : (fun n => C (W.truncation n).pooled) =
      (fun n => klCost β (W.truncation n).pooled) := by
    funext n
    exact h _ (hw n)
  rw [he] at hc
  have hh := tendsto_nhds_unique hc hf
  linarith only [hh]

/-- Reduction of the requested continuity conclusion to a single common
KL representation on the bounded presentations. -/
theorem CostAxioms.uniform_of_bounded_kl [Nonempty ι]
    {C : Experiment.{u,v} ι → ℝ} (hC : CostAxioms C) (β : ι → ι → ℝ)
    (hβ : ∀ i k, i ≠ k → 0 ≤ β i k)
    (h : ∀ X, HasBoundedPresentation X → C X = klCost β X) :
    UniformFor 1 C :=
  uniformFor_of_kl hβ (hC.kl_of_bounded β h) 1 Nat.one_pos

end

end FE001



namespace FE001

noncomputable section

open MeasureTheory Filter
open scoped Classical ENNReal

universe u v w

variable {ι : Type v} [Fintype ι]

namespace Presentation

variable {X : Experiment.{u,v} ι} (P : Presentation X)

/-- The ratios of the positive columns give versions of the original
pairwise Radon–Nikodym derivatives under every sampling state. -/
theorem logRatio_eq (i j k : ι) :
    (fun s => logVector X.law s j k) =ᵐ[X.law i]
      (fun s => Real.log (P.column s j / P.column s k)) := by
  let r (s : X.Signal) := P.column s j / P.column s k
  have hm : Measurable r := (P.measurable_coord j).div (P.measurable_coord k)
  have hr : Measurable (fun s => ENNReal.ofReal (r s)) :=
    ENNReal.measurable_ofReal.comp hm
  have hd : (X.law k).withDensity (fun s => ENNReal.ofReal (r s)) = X.law j := by
    change tilt (X.law k) r = X.law j
    rw [← P.density k]
    change tilt (tilt P.base (fun s => P.column s k)) r = X.law j
    rw [tilt_mul P.base (P.measurable_coord k) hm (fun s => (P.pos s k).le)]
    have he : (fun s => P.column s k * r s) = fun s => P.column s j := by
      funext s
      unfold r
      rw [mul_comm, div_mul_cancel₀ _ (P.pos s k).ne']
    rw [he]
    exact P.density j
  have hder : (X.law j).rnDeriv (X.law k) =ᵐ[X.law k]
      (fun s => ENNReal.ofReal (r s)) := by
    rw [← hd]
    exact Measure.rnDeriv_withDensity _ hr
  filter_upwards [hder.filter_mono (X.ac i k).ae_le] with s hs
  change Real.log (((X.law j).rnDeriv (X.law k) s).toReal) = Real.log (r s)
  change (X.law j).rnDeriv (X.law k) s = ENNReal.ofReal (r s) at hs
  have hp : 0 < r s := div_pos (P.pos s j) (P.pos s k)
  rw [hs, ENNReal.toReal_ofReal hp.le]

theorem kl_formula (i k : ι) :
    kl X i k = ∫ s, P.column s i * Real.log (P.column s i / P.column s k) ∂P.base := by
  unfold kl
  rw [integral_congr_ae (P.logRatio_eq i i k)]
  exact P.integral_law i (fun s => Real.log (P.column s i / P.column s k))

theorem integrable_kl (i k : ι) :
    Integrable (fun s => P.column s i * Real.log (P.column s i / P.column s k)) P.base := by
  have hm : Measurable (fun s => Real.log (P.column s i / P.column s k)) :=
    Real.measurable_log.comp ((P.measurable_coord i).div (P.measurable_coord k))
  have hi := (integrable_logRatio X i i k).congr (P.logRatio_eq i i k)
  rw [← P.density i] at hi
  exact (integrable_tilt_iff (P.measurable_coord i) (fun s => (P.pos s i).le) hm).mp hi

end Presentation

/-- Integration against a finite collection of atoms, allowing repetitions
of an atom. This also proves integrability for every real function. -/
theorem integral_atoms {α : Type*} {S : Type u} [MeasurableSpace S]
    [MeasurableSingletonClass S] (s : Finset α) (e : α → S) (f : S → ℝ) :
    Integrable f (∑ a ∈ s, Measure.dirac (e a)) ∧
      (∫ z, f z ∂(∑ a ∈ s, Measure.dirac (e a))) = ∑ a ∈ s, f (e a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h : Integrable f (Measure.dirac (e a)) := by
      apply integrable_dirac
      have hc : Integrable (fun _ : S => f (e a)) (Measure.dirac (e a)) :=
        integrable_const _
      have hi : (∫⁻ _z : S, ‖f (e a)‖ₑ ∂(Measure.dirac (e a))) < ∞ := hc.2
      rw [lintegral_dirac] at hi
      exact hi
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨h.add_measure ih.1, ?_⟩
    rw [integral_add_measure h ih.1, integral_dirac, ih.2]

/-- Realize a finite family of strictly positive columns with a common
state total t. The signal space is placed in the original experiment
universe, independently of the universe of the indexing type. -/
theorem exists_finite_presentation {α : Type w} [Fintype α]
    (x : α → ι → ℝ) (hx : ∀ a i, 0 < x a i)
    {t : ℝ} (ht : 0 < t) (hsum : ∀ i, (∑ a, x a i) = t) :
    ∃ X : Experiment.{u,v} ι, ∃ P : Presentation X,
      (∀ f : X.Signal → ℝ, Integrable f P.base) ∧
      ∀ F : (ι → ℝ) → ℝ, t * (∫ s, F (P.column s) ∂P.base) = ∑ a, F (x a) := by
  let S : Type u := ULift.{u} (Fin (Fintype.card α))
  let e : α ≃ S := (Fintype.equivFin α).trans Equiv.ulift.symm
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  let col (s : S) := x (e.symm s)
  have hc (s : S) (i : ι) : 0 < col s i := hx _ _
  have hm (f : S → ℝ) : Measurable f := by
    intro A hA
    exact trivial
  have hcol : Measurable col := by
    intro A hA
    exact trivial
  let b : Measure S := ∑ a, Measure.dirac (e a)
  let μ : Measure S := ENNReal.ofReal (1 / t) • b
  have hi (f : S → ℝ) : Integrable f μ :=
    (integral_atoms Finset.univ e f).1.smul_measure ENNReal.ofReal_ne_top
  have hF (F : (ι → ℝ) → ℝ) : t * (∫ s, F (col s) ∂μ) = ∑ a, F (x a) := by
    have hb : (∫ s, F (col s) ∂b) = ∑ a, F (col (e a)) :=
      (integral_atoms Finset.univ e (fun s => F (col s))).2
    have hcanc : t * (1 / t) = 1 := by
      rw [mul_comm, div_mul_cancel₀ _ ht.ne']
    unfold μ
    rw [integral_smul_measure, ENNReal.toReal_ofReal (div_pos zero_lt_one ht).le,
      smul_eq_mul, ← mul_assoc, hcanc, one_mul, hb]
    simp [col]
  let L (i : ι) := tilt μ (fun s => col s i)
  have hp (i : ι) : IsProbabilityMeasure (L i) := by
    have h : t * (∫ s, col s i ∂μ) = ∑ a, x a i := hF (fun z => z i)
    rw [hsum i] at h
    have he : (∫ s, col s i ∂μ) = 1 := by
      apply mul_left_cancel₀ ht.ne'
      rw [mul_one]
      exact h
    constructor
    unfold L
    rw [tilt_univ (fun s => (hc s i).le) (hi _), he, ENNReal.ofReal_one]
  let ρ (j k : ι) (s : S) := ENNReal.ofReal (col s j / col s k)
  have hρ (j k : ι) : Measurable (ρ j k) := by
    intro A hA
    exact trivial
  have hd (j k : ι) : (L k).withDensity (ρ j k) = L j := by
    change tilt (tilt μ (fun s => col s k)) (fun s => col s j / col s k) =
      tilt μ (fun s => col s j)
    rw [tilt_mul μ (hm _) (hm _) (fun s => (hc s k).le)]
    congr 1
    funext s
    rw [mul_comm, div_mul_cancel₀ _ (hc s k).ne']
  have hall (i : ι) (f : S → ℝ) : Integrable f (L i) :=
    (integrable_tilt_iff (μ := μ) (hm (fun s => col s i))
      (fun s => (hc s i).le) (hm f)).mpr (hi _)
  let X := experimentOfDensities L hp ρ hρ hd (fun i _ => hall i _)
  let P : Presentation X :=
    { base := μ
      column := col
      measurable := hcol
      pos := hc
      density := fun _ => rfl }
  exact ⟨X, P, hi, hF⟩

/-- The decision values of a finite family of columns are the sums of
its pointwise optimal linear payoffs, divided by the common state total. -/
theorem exists_finite_values {α : Type w} [Fintype α]
    (x : α → ι → ℝ) (hx : ∀ a i, 0 < x a i)
    {t : ℝ} (ht : 0 < t) (hsum : ∀ i, (∑ a, x a i) = t) :
    ∃ X : Experiment.{u,v} ι, ∀ D : BoundedProblem ι,
      t * decisionValue X D = ∑ a, D.envelope (x a) := by
  obtain ⟨X, P, _, hP⟩ := exists_finite_presentation.{u,v,w} x hx ht hsum
  refine ⟨X, ?_⟩
  intro D
  rw [P.value D]
  exact hP D.envelope

/-- A price for a function of decision problems is witnessed by an actual
pair of experiments at a common positive scale. The cost is evaluated
only on experiments in the original domain. -/
def HasPrice (C : Experiment.{u,v} ι → ℝ) (F : BoundedProblem ι → ℝ) (a : ℝ) : Prop :=
  ∃ (t : ℝ) (X Y : Experiment.{u,v} ι), 0 < t ∧
    (∀ D, F D = t * (decisionValue X D - decisionValue Y D)) ∧
    a = t * (C X - C Y)

namespace HasPrice

variable {C : Experiment.{u,v} ι → ℝ}
variable {F G : BoundedProblem ι → ℝ} {a b : ℝ}

theorem zero : HasPrice C (fun _ => 0) 0 := by
  obtain ⟨X, _⟩ := exists_finite_values.{u,v,0}
    (fun (_ : Unit) (_ : ι) => (1 : ℝ)) (fun _ _ => zero_lt_one)
    zero_lt_one (by intro i; simp)
  exact ⟨1, X, X, zero_lt_one, fun _ => by simp, by simp⟩

theorem neg (hf : HasPrice C F a) : HasPrice C (fun D => -F D) (-a) := by
  obtain ⟨t, X, Y, ht, he, ha⟩ := hf
  refine ⟨t, Y, X, ht, ?_, ?_⟩
  · intro D
    change -F D = _
    rw [he D]
    ring
  · rw [ha]
    ring

theorem scale (hf : HasPrice C F a) {r : ℝ} (hr : 0 ≤ r) :
    HasPrice C (fun D => r * F D) (r * a) := by
  rcases hr.eq_or_lt with hzero | hp
  · subst r
    simpa only [zero_mul] using (zero (C := C))
  obtain ⟨t, X, Y, ht, he, ha⟩ := hf
  refine ⟨r * t, X, Y, mul_pos hp ht, ?_, ?_⟩
  · intro D
    change r * F D = _
    rw [he D, mul_assoc]
  · rw [ha, mul_assoc]

variable [Nonempty ι]

/-- Adding two prices uses one tagged mixture on each side of the
comparison. Its mixing probabilities depend only on the two scales. -/
theorem add (hf : HasPrice C F a) (hg : HasPrice C G b) (hC : CostAxioms C) :
    HasPrice C (fun D => F D + G D) (a + b) := by
  obtain ⟨s, X, Y, hs, hX, ha⟩ := hf
  obtain ⟨t, U, V, ht, hU, hb⟩ := hg
  have hst := add_pos hs ht
  let p := s / (s + t)
  let q := t / (s + t)
  have hp : 0 ≤ p := (div_pos hs hst).le
  have hq : 0 ≤ q := (div_pos ht hst).le
  have hpq : p + q = 1 := by
    unfold p q
    rw [← add_div, div_self hst.ne']
  have hsp : (s + t) * p = s :=
    (mul_comm _ _).trans (div_mul_cancel₀ _ hst.ne')
  have htq : (s + t) * q = t :=
    (mul_comm _ _).trans (div_mul_cancel₀ _ hst.ne')
  have hlin (x y : ℝ) : (s + t) * (p * x + q * y) = s * x + t * y := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, hsp, htq]
  have he (x y z w : ℝ) : s * (x - y) + t * (z - w) =
      (s + t) * ((p * x + q * z) - (p * y + q * w)) := by
    rw [mul_sub (s + t), hlin, hlin]
    ring
  let A := X.tagged U p q hp hq hpq
  let B := Y.tagged V p q hp hq hpq
  have hA : IsTaggedMixture p q X U A := X.isTagged U p q hp hq hpq
  have hB : IsTaggedMixture p q Y V B := Y.isTagged V p q hp hq hpq
  refine ⟨s + t, A, B, hst, ?_, ?_⟩
  · intro D
    change F D + G D = _
    rw [hX D, hU D, decisionValue_tagged hp hq hA D,
      decisionValue_tagged hp hq hB D]
    exact he _ _ _ _
  · rw [ha, hb, hC.affine hp hq hpq hA, hC.affine hp hq hpq hB]
    exact he _ _ _ _

theorem sub (hf : HasPrice C F a) (hg : HasPrice C G b) (hC : CostAxioms C) :
    HasPrice C (fun D => F D - G D) (a - b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hC

theorem sum {α : Type*} (hC : CostAxioms C) (s : Finset α)
    (H : α → BoundedProblem ι → ℝ) (c : α → ℝ)
    (h : ∀ i, HasPrice C (H i) (c i)) :
    HasPrice C (fun D => ∑ i ∈ s, H i D) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (C := C))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih hC

theorem nonpos (hf : HasPrice C F a) (hC : CostAxioms C)
    (h : ∀ D, F D ≤ 0) : a ≤ 0 := by
  obtain ⟨t, X, Y, ht, he, ha⟩ := hf
  have hdom : Blackwell Y X := by
    apply (blackwell_iff_decisionValue Y X).mpr
    intro D
    have hd := h D
    rw [he D] at hd
    by_contra hn
    exact (not_lt_of_ge hd) (mul_pos ht (sub_pos.mpr (lt_of_not_ge hn)))
  rw [ha]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (hC.mono Y X hdom))

/-- Pointwise comparisons of priced decision functions imply the same
comparisons of prices. -/
theorem le (hf : HasPrice C F a) (hg : HasPrice C G b) (hC : CostAxioms C)
    (h : ∀ D, F D ≤ G D) : a ≤ b := by
  apply sub_nonpos.mp
  exact (hf.sub hg hC).nonpos hC (fun D => sub_nonpos.mpr (h D))

theorem unique (hf : HasPrice C F a) (hg : HasPrice C G b) (hC : CostAxioms C)
    (h : ∀ D, F D = G D) : a = b :=
  le_antisymm (hf.le hg hC (fun D => (h D).le))
    (hg.le hf hC (fun D => (h D).symm.le))

/-- Every original experiment prices its own vector of information gains.
A zero dilution supplies the uninformed baseline in the same universe. -/
theorem experiment (hC : CostAxioms C) (X : Experiment.{u,v} ι) :
    HasPrice C (decisionGain X) (C X) := by
  have h0 := isDilution_dilute 0 le_rfl zero_le_one X
  refine ⟨1, X, dilute 0 X, zero_lt_one, ?_, ?_⟩
  · intro D
    have hd := decisionGain_dilution le_rfl zero_le_one h0 D
    unfold decisionGain at hd ⊢
    linarith only [hd]
  · rw [hC.dilution 0 le_rfl zero_le_one X _ h0, zero_mul, sub_zero, one_mul]

end HasPrice

/-- The open positive orthant of state-density columns. -/
def positiveOrthant (ι : Type v) : Set (ι → ℝ) := {x | ∀ i, 0 < x i}

omit [Fintype ι] in
theorem convex_positiveOrthant (ι : Type v) : Convex ℝ (positiveOrthant ι) := by
  intro x hx y hy p q hp hq hpq i
  change 0 < p * x i + q * y i
  rcases hp.eq_or_lt with he | hp'
  · have hq' : 0 < q := by linarith only [he, hpq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hp (hx i).le) (mul_pos hq' (hy i))
  · exact add_pos_of_pos_of_nonneg (mul_pos hp' (hx i)) (mul_nonneg hq (hy i).le)

/-- A fixed positive basis. Its i-th column is one in every coordinate
except coordinate i, where it is two. -/
def frameColumn (i k : ι) : ℝ := (if i = k then 1 else 0) + 1

def frameSize (ι : Type v) [Fintype ι] : ℝ := 1 + (Fintype.card ι : ℝ)

theorem frameSize_pos (ι : Type v) [Fintype ι] : 0 < frameSize ι :=
  add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _)

theorem frameColumn_pos (i k : ι) : 0 < frameColumn i k := by
  unfold frameColumn
  split <;> norm_num

/-- Signed coordinates in this basis. Negative coordinates are allowed. -/
def frameCoord (x : ι → ℝ) (i : ι) : ℝ := x i - (∑ k, x k) / frameSize ι

theorem frame_sum (a : ι → ℝ) (k : ι) :
    (∑ i, a i * frameColumn i k) = a k + ∑ i, a i := by
  simp [frameColumn, mul_add, mul_ite, Finset.sum_add_distrib]

theorem frame_total (k : ι) : (∑ i, frameColumn i k) = frameSize ι := by
  simpa [frameSize] using frame_sum (fun _ : ι => (1 : ℝ)) k

theorem frame_reconstruct (x : ι → ℝ) (k : ι) :
    (∑ i, frameCoord x i * frameColumn i k) = x k := by
  have h : ((∑ i, x i) / frameSize ι) * (1 + (Fintype.card ι : ℝ)) = ∑ i, x i :=
    div_mul_cancel₀ _ (frameSize_pos ι).ne'
  rw [frame_sum]
  simp only [frameCoord, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  linarith only [h]

theorem frameCoord_swap (x y : ι → ℝ) :
    (∑ i, frameCoord x i * y i) = ∑ i, x i * frameCoord y i := by
  simp only [frameCoord, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The envelope contribution of a column after removing the unique
linear interpolation of the envelope on the fixed basis. -/
def baseProfile (x : ι → ℝ) (D : BoundedProblem ι) : ℝ :=
  D.envelope x - ∑ i, frameCoord x i * D.envelope (frameColumn i)

/-- The normalization at the uninformed column ensures that the profiles
of the signals of an experiment sum to its information gain. -/
def columnProfile (j : ι) (x : ι → ℝ) (D : BoundedProblem ι) : ℝ :=
  baseProfile x D - x j * baseProfile 1 D

def linearRate (j : ι) (D : BoundedProblem ι) (i : ι) : ℝ :=
  frameCoord (fun k => D.envelope (frameColumn k)) i +
    if i = j then baseProfile 1 D else 0

theorem columnProfile_eq (j : ι) (x : ι → ℝ) (D : BoundedProblem ι) :
    columnProfile j x D = D.envelope x - ∑ i, x i * linearRate j D i := by
  have he : (∑ i, x i * linearRate j D i) =
      (∑ i, frameCoord x i * D.envelope (frameColumn i)) + x j * baseProfile 1 D := by
    calc
      _ = (∑ i, x i * frameCoord (fun k => D.envelope (frameColumn k)) i) +
          x j * baseProfile 1 D := by
        simp [linearRate, mul_add, mul_ite, Finset.sum_add_distrib]
      _ = _ := congrArg (fun z : ℝ => z + x j * baseProfile 1 D)
        (frameCoord_swap x (fun k => D.envelope (frameColumn k))).symm
  rw [he]
  unfold columnProfile baseProfile
  ring

theorem linearRate_sum (j : ι) (D : BoundedProblem ι) :
    (∑ i, linearRate j D i) = D.envelope 1 := by
  have h := columnProfile_eq j 1 D
  have h0 : columnProfile j 1 D = 0 := by simp [columnProfile]
  rw [h0] at h
  simp only [Pi.one_apply, one_mul] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- Summing a profile over weighted columns cancels exactly the linear
part at the vector of state totals. -/
theorem weighted_columnProfile {α : Type w} [Fintype α] (j : ι)
    (w : α → ℝ) (x : α → ι → ℝ) (z : ι → ℝ)
    (hsum : ∀ i, (∑ a, w a * x a i) = z i) (D : BoundedProblem ι) :
    (∑ a, w a * columnProfile j (x a) D) =
      (∑ a, w a * D.envelope (x a)) - ∑ i, z i * linearRate j D i := by
  simp only [columnProfile_eq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hsum i, Finset.sum_mul]
  simp only [mul_assoc]

/-- Splitting off the extra column from the finite indexing type. -/
theorem sum_extra_column (f : Option ι → ℝ) :
    (∑ a, f a) = f none + ∑ i, f (some i) := by
  let e : ι ↪ Option ι := ⟨some, fun _ _ h => Option.some.inj h⟩
  have hu : (Finset.univ : Finset (Option ι)) = insert none (Finset.univ.map e) := by
    ext a
    cases a with
    | none => simp
    | some i =>
      have hi : some i ∈ Finset.univ.map e :=
        Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      exact iff_of_true (Finset.mem_univ _) (Finset.mem_insert.mpr (Or.inr hi))
  have hn : none ∉ Finset.univ.map e := by simp [e]
  rw [hu, Finset.sum_insert hn, Finset.sum_map]
  rfl

variable [Nonempty ι]

/-- Complete any positive column with strictly positive multiples of the
fixed basis columns. Both finite experiments have the same state total,
so their difference prices the desired interpolation residual. -/
theorem exists_baseProfile_price (C : Experiment.{u,v} ι → ℝ)
    (x : ι → ℝ) (hx : x ∈ positiveOrthant ι) :
    ∃ a : ℝ, HasPrice C (baseProfile x) a := by
  let m := max (finiteMax (frameCoord x)) 0 + 1
  have hm : 0 < m := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  have hmx (i : ι) : 0 < m - frameCoord x i := by
    apply sub_pos.mpr
    exact ((le_finiteMax (frameCoord x) i).trans (le_max_left _ _)).trans_lt
      (lt_add_one _)
  let t := m * frameSize ι
  have ht : 0 < t := mul_pos hm (frameSize_pos ι)
  let u : Option ι → ι → ℝ := fun a => match a with
    | none => x
    | some i => fun k => (m - frameCoord x i) * frameColumn i k
  let v : ι → ι → ℝ := fun i k => m * frameColumn i k
  have hu (a : Option ι) (k : ι) : 0 < u a k := by
    cases a with
    | none => exact hx k
    | some i => exact mul_pos (hmx i) (frameColumn_pos i k)
  have hv (i k : ι) : 0 < v i k := mul_pos hm (frameColumn_pos i k)
  have hsu (k : ι) : (∑ a, u a k) = t := by
    rw [sum_extra_column]
    change x k + (∑ i, (m - frameCoord x i) * frameColumn i k) = m * frameSize ι
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, frame_total,
      frame_reconstruct]
    ring
  have hsv (k : ι) : (∑ i, v i k) = t := by
    unfold v t
    rw [← Finset.mul_sum, frame_total]
  obtain ⟨X, hX⟩ := exists_finite_values.{u,v,v} u hu ht hsu
  obtain ⟨Y, hY⟩ := exists_finite_values.{u,v,v} v hv ht hsv
  refine ⟨t * (C X - C Y), t, X, Y, ht, ?_, rfl⟩
  intro D
  rw [mul_sub, hX D, hY D, sum_extra_column]
  have hleft (i : ι) : D.envelope (u (some i)) =
      (m - frameCoord x i) * D.envelope (frameColumn i) :=
    D.envelope_scale (hmx i).le (frameColumn i)
  have hright (i : ι) : D.envelope (v i) = m * D.envelope (frameColumn i) :=
    D.envelope_scale hm.le (frameColumn i)
  have hnone : u none = x := rfl
  simp only [baseProfile, hnone, hleft, hright, sub_mul, Finset.sum_sub_distrib]
  ring

/-- A column integrand is defined by the prices of the normalized
profiles throughout the positive orthant. -/
def PricesColumns (C : Experiment.{u,v} ι → ℝ) (j : ι)
    (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ x ∈ positiveOrthant ι, HasPrice C (columnProfile j x) (f x)

/-- Existence follows from the experiment construction and finite affinity.
No extension of the cost to signed measures is assumed. -/
theorem CostAxioms.exists_column_integrand {C : Experiment.{u,v} ι → ℝ}
    (hC : CostAxioms C) (j : ι) :
    ∃ f : (ι → ℝ) → ℝ, PricesColumns C j f := by
  have h1 : (1 : ι → ℝ) ∈ positiveOrthant ι := fun _ => zero_lt_one
  obtain ⟨b, hb⟩ := exists_baseProfile_price C 1 h1
  have hex (x : ι → ℝ) : ∃ a : ℝ,
      x ∈ positiveOrthant ι → HasPrice C (columnProfile j x) a := by
    by_cases hx : x ∈ positiveOrthant ι
    · obtain ⟨a, ha⟩ := exists_baseProfile_price C x hx
      refine ⟨a - x j * b, ?_⟩
      intro _
      exact ha.sub (hb.scale (hx j).le) hC
    · exact ⟨0, fun h => (hx h).elim⟩
  exact ⟨fun x => Classical.choose (hex x),
    fun x hx => Classical.choose_spec (hex x) hx⟩

namespace PricesColumns

variable {C : Experiment.{u,v} ι → ℝ} {j : ι} {f : (ι → ℝ) → ℝ}

theorem at_one (hf : PricesColumns C j f) (hC : CostAxioms C) : f 1 = 0 := by
  have h1 : (1 : ι → ℝ) ∈ positiveOrthant ι := fun _ => zero_lt_one
  apply (hf 1 h1).unique (HasPrice.zero (C := C)) hC
  intro D
  simp [columnProfile]

/-- The integrand is homogeneous of degree one on positive columns. -/
theorem homogeneous (hf : PricesColumns C j f) (hC : CostAxioms C)
    {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) {r : ℝ} (hr : 0 < r) :
    f (fun i => r * x i) = r * f x := by
  have hrx : (fun i => r * x i) ∈ positiveOrthant ι := fun i => mul_pos hr (hx i)
  apply (hf _ hrx).unique ((hf x hx).scale hr.le) hC
  intro D
  change columnProfile j (fun i => r * x i) D = r * columnProfile j x D
  rw [columnProfile_eq, columnProfile_eq, D.envelope_scale hr.le x]
  simp only [mul_sub, Finset.mul_sum, mul_assoc]

/-- Convexity is inherited from the comparison of envelope values in
every decision problem. The linear interpolation terms cancel. -/
theorem convexOn (hf : PricesColumns C j f) (hC : CostAxioms C) :
    ConvexOn ℝ (positiveOrthant ι) f := by
  refine ⟨convex_positiveOrthant ι, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hz := (convex_positiveOrthant ι) hx hy hp hq hpq
  change f (p • x + q • y) ≤ p * f x + q * f y
  apply (hf _ hz).le (((hf x hx).scale hp).add ((hf y hy).scale hq) hC) hC
  intro D
  change columnProfile j (p • x + q • y) D ≤
    p * columnProfile j x D + q * columnProfile j y D
  rw [columnProfile_eq, columnProfile_eq, columnProfile_eq]
  have hlin : (∑ i, (p • x + q • y) i * linearRate j D i) =
      p * (∑ i, x i * linearRate j D i) + q * (∑ i, y i * linearRate j D i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (p * x i + q * y i) * linearRate j D i = _
    ring
  have henv : D.envelope (p • x + q • y) ≤ p * D.envelope x + q * D.envelope y := by
    apply D.envelope_le
    intro a ha
    have hs : D.score (p • x + q • y) a = p * D.score x a + q * D.score y a := by
      unfold BoundedProblem.score
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change D.prior i * ((p * x i + q * y i) * a i) = _
      ring
    rw [hs]
    exact add_le_add (mul_le_mul_of_nonneg_left (D.score_le x ha) hp)
      (mul_le_mul_of_nonneg_left (D.score_le y ha) hq)
  rw [hlin]
  linarith only [henv]

/-- The cost of any experiment with a finite weighted decomposition of
its decision values is the corresponding finite integral of f. Zero
weights and repeated columns are permitted. -/
theorem finite_cost (hf : PricesColumns C j f) (hC : CostAxioms C)
    {α : Type w} [Fintype α] (X : Experiment.{u,v} ι)
    (w : α → ℝ) (x : α → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hx : ∀ a, x a ∈ positiveOrthant ι)
    (hsum : ∀ i, (∑ a, w a * x a i) = 1)
    (hval : ∀ D : BoundedProblem ι, decisionValue X D = ∑ a, w a * D.envelope (x a)) :
    C X = ∑ a, w a * f (x a) := by
  have hp := HasPrice.sum hC Finset.univ
    (fun a D => w a * columnProfile j (x a) D) (fun a => w a * f (x a))
    (fun a => (hf (x a) (hx a)).scale (hw a))
  apply (HasPrice.experiment hC X).unique hp hC
  intro D
  change decisionGain X D = ∑ a, w a * columnProfile j (x a) D
  rw [weighted_columnProfile j w x 1 hsum D, decisionGain, hval D, D.null_value]
  simp only [Pi.one_apply, one_mul, linearRate_sum]

/-- Each finite positive family with a common state total is realized
by an actual experiment, with the matching cost formula. This statement
also supplies the integrating presentation for subsequent product arguments. -/
theorem realize (hf : PricesColumns C j f) (hC : CostAxioms C)
    {α : Type w} [Fintype α] (x : α → ι → ℝ)
    (hx : ∀ a, x a ∈ positiveOrthant ι)
    {t : ℝ} (ht : 0 < t) (hsum : ∀ i, (∑ a, x a i) = t) :
    ∃ X : Experiment.{u,v} ι, ∃ P : Presentation X,
      (∀ g : X.Signal → ℝ, Integrable g P.base) ∧
      (∀ F : (ι → ℝ) → ℝ, t * (∫ s, F (P.column s) ∂P.base) = ∑ a, F (x a)) ∧
      t * C X = ∑ a, f (x a) := by
  obtain ⟨X, P, hi, hP⟩ := exists_finite_presentation.{u,v,w} x
    (fun a i => hx a i) ht hsum
  refine ⟨X, P, hi, hP, ?_⟩
  have hp := HasPrice.sum hC Finset.univ
    (fun a => columnProfile j (x a)) (fun a => f (x a))
    (fun a => hf (x a) (hx a))
  apply ((HasPrice.experiment hC X).scale ht.le).unique hp hC
  intro D
  change t * decisionGain X D = ∑ a, columnProfile j (x a) D
  have hsum' (i : ι) : (∑ a, (1 : ℝ) * x a i) = t := by
    simpa only [one_mul] using hsum i
  have he := weighted_columnProfile j (fun _ => 1) x (fun _ => t) hsum' D
  simp only [one_mul, ← Finset.mul_sum, linearRate_sum] at he
  rw [he, decisionGain, D.null_value, P.value D, mul_sub, hP D.envelope]

end PricesColumns

end

end FE001



namespace FE001

noncomputable section

open MeasureTheory Filter
open scoped Classical Topology ENNReal

universe u v w

variable {ι : Type v} [Fintype ι]

/-- Finite presentations obtained from the atomic construction have a
finite dominating measure. -/
theorem finite_base_of_integrable_const {S : Type*} [MeasurableSpace S]
    {μ : Measure S} (h : Integrable (fun _ : S => (1 : ℝ)) μ) :
    IsFiniteMeasure μ := by
  constructor
  have hi : (∫⁻ _s : S, ‖(1 : ℝ)‖ₑ ∂μ) < ∞ := h.2
  simpa using hi

namespace Presentation

variable {X Y : Experiment.{u,v} ι} (P : Presentation X) (Q : Presentation Y)

theorem measurable_joint_column :
    Measurable (fun z : X.Signal × Y.Signal => P.column z.1 * Q.column z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun z : X.Signal × Y.Signal => P.column z.1 i * Q.column z.2 i)
  have hl : Measurable (fun z : X.Signal × Y.Signal => P.column z.1 i) :=
    (P.measurable_coord i).comp measurable_fst
  have hr : Measurable (fun z : X.Signal × Y.Signal => Q.column z.2 i) :=
    (Q.measurable_coord i).comp measurable_snd
  exact hl.mul hr

set_option maxHeartbeats 1600000 in
/-- The joint density identity on the explicit product signal space. -/
theorem joint_density [IsFiniteMeasure P.base] [IsFiniteMeasure Q.base] (i : ι) :
    (P.base.prod Q.base).withDensity (fun z : X.Signal × Y.Signal =>
      ENNReal.ofReal ((P.column z.1 * Q.column z.2) i)) =
      (X.law i).prod (Y.law i) := by
  have hm : Measurable (fun s => ENNReal.ofReal (P.column s i)) :=
    ENNReal.measurable_ofReal.comp (P.measurable_coord i)
  have hn : Measurable (fun t => ENNReal.ofReal (Q.column t i)) :=
    ENNReal.measurable_ofReal.comp (Q.measurable_coord i)
  have hprod := product_density
    (μ := P.base) (μ' := X.law i) (ν := Q.base) (ν' := Y.law i)
    (f := fun s => ENNReal.ofReal (P.column s i))
    (g := fun t => ENNReal.ofReal (Q.column t i))
    hm hn (P.density i) (Q.density i)
  have he : (fun z : X.Signal × Y.Signal =>
      ENNReal.ofReal ((P.column z.1 * Q.column z.2) i)) =
      (fun z => ENNReal.ofReal (P.column z.1 i) * ENNReal.ofReal (Q.column z.2 i)) := by
    funext z
    rw [Pi.mul_apply, ENNReal.ofReal_mul (P.pos z.1 i).le]
  exact (congrArg (fun ρ : X.Signal × Y.Signal → ℝ≥0∞ =>
    (P.base.prod Q.base).withDensity ρ) he).trans hprod

set_option maxHeartbeats 2400000 in
/-- The column vector of a joint observation is the pointwise product
of the two column vectors. -/
def joint [IsFiniteMeasure P.base] [IsFiniteMeasure Q.base] :
    Presentation (X.independent Y) where
  base := P.base.prod Q.base
  column := fun z : X.Signal × Y.Signal => P.column z.1 * Q.column z.2
  measurable := P.measurable_joint_column Q
  pos := fun z i => mul_pos (P.pos z.1 i) (Q.pos z.2 i)
  density := fun i => P.joint_density Q i

set_option maxHeartbeats 2400000 in
theorem value_joint [IsFiniteMeasure P.base] [IsFiniteMeasure Q.base]
    (D : BoundedProblem ι) :
    decisionValue (X.independent Y) D =
      ∫ s, ∫ t, D.envelope (P.column s * Q.column t) ∂Q.base ∂P.base := by
  have hi : Integrable (fun z : X.Signal × Y.Signal =>
      D.envelope (P.column z.1 * Q.column z.2)) (P.base.prod Q.base) := by
    apply D.integrable_envelope (P.measurable_joint_column Q)
    intro i
    exact (P.integrable i).mul_prod (Q.integrable i)
  have he : decisionValue (X.independent Y) D =
      ∫ z : X.Signal × Y.Signal, D.envelope (P.column z.1 * Q.column z.2)
        ∂(P.base.prod Q.base) := (P.joint Q).value D
  exact he.trans (integral_prod _ hi)

end Presentation

/-- Positive columns are closed under the coordinatewise product used
by conditionally independent observations. -/
theorem positive_mul_columns {x y : ι → ℝ}
    (hx : x ∈ positiveOrthant ι) (hy : y ∈ positiveOrthant ι) :
    x * y ∈ positiveOrthant ι := fun i => mul_pos (hx i) (hy i)

theorem positive_one_column (ι : Type v) [Fintype ι] :
    (1 : ι → ℝ) ∈ positiveOrthant ι := fun _ => zero_lt_one

theorem positive_frame (i : ι) : frameColumn i ∈ positiveOrthant ι :=
  fun k => frameColumn_pos i k

/-- A bilinear pairing on the finite-dimensional space of columns. -/
def columnDot (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

theorem columnDot_sub (x y z : ι → ℝ) :
    columnDot x (y - z) = columnDot x y - columnDot x z := by
  simp only [columnDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem columnDot_frame_mul (i : ι) (x b : ι → ℝ) :
    columnDot (frameColumn i * x) b = columnDot x b + x i * b i := by
  simp [columnDot, frameColumn, add_mul, ite_mul, Finset.sum_add_distrib, add_comm]

theorem columnDot_frame (i : ι) (b : ι → ℝ) :
    columnDot (frameColumn i) b = columnDot 1 b + b i := by
  simpa only [mul_one, Pi.one_apply, one_mul] using columnDot_frame_mul i 1 b

/-- Linear functions can be recognized by their values on positive
families whose state totals are all equal. The proof uses the same
positive frame as the construction of column prices. -/
theorem linear_of_balanced_sums [Nonempty ι]
    (g : (ι → ℝ) → ℝ) (c : ℝ)
    (hscale : ∀ x ∈ positiveOrthant ι, ∀ r : ℝ, 0 < r →
      g (fun i => r * x i) = r * g x)
    (hbal : ∀ {α : Type v} [Fintype α] (z : α → ι → ℝ),
      (∀ a, z a ∈ positiveOrthant ι) → ∀ {t : ℝ}, 0 < t →
      (∀ i, (∑ a, z a i) = t) → (∑ a, g (z a)) = t * c)
    (x : ι → ℝ) (hx : x ∈ positiveOrthant ι) :
    g x = columnDot x (frameCoord (fun i => g (frameColumn i))) := by
  let m := max (finiteMax (frameCoord x)) 0 + 1
  have hm : 0 < m := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  have hmx (i : ι) : 0 < m - frameCoord x i := by
    apply sub_pos.mpr
    exact ((le_finiteMax (frameCoord x) i).trans (le_max_left _ _)).trans_lt
      (lt_add_one _)
  let t := m * frameSize ι
  have ht : 0 < t := mul_pos hm (frameSize_pos ι)
  let U : Option ι → ι → ℝ := fun a => match a with
    | none => x
    | some i => fun k => (m - frameCoord x i) * frameColumn i k
  let V : ι → ι → ℝ := fun i k => m * frameColumn i k
  have hu (a : Option ι) : U a ∈ positiveOrthant ι := by
    cases a with
    | none => exact hx
    | some i => exact fun k => mul_pos (hmx i) (frameColumn_pos i k)
  have hv (i : ι) : V i ∈ positiveOrthant ι :=
    fun k => mul_pos hm (frameColumn_pos i k)
  have hsu (k : ι) : (∑ a, U a k) = t := by
    rw [sum_extra_column]
    change x k + (∑ i, (m - frameCoord x i) * frameColumn i k) = m * frameSize ι
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, frame_total,
      frame_reconstruct]
    ring
  have hsv (k : ι) : (∑ i, V i k) = t := by
    unfold V t
    rw [← Finset.mul_sum, frame_total]
  have hU := hbal U hu ht hsu
  have hV := hbal V hv ht hsv
  have hleft (i : ι) : g (U (some i)) =
      (m - frameCoord x i) * g (frameColumn i) :=
    hscale _ (positive_frame i) _ (hmx i)
  have hright (i : ι) : g (V i) = m * g (frameColumn i) :=
    hscale _ (positive_frame i) _ hm
  have hnone : U none = x := rfl
  rw [sum_extra_column] at hU
  simp only [hnone, hleft, sub_mul, Finset.sum_sub_distrib] at hU
  simp only [hright] at hV
  unfold columnDot
  rw [← frameCoord_swap x (fun i => g (frameColumn i))]
  linarith only [hU, hV]

/-- An equivalent formula using the increment from the uninformed
column to each frame column. -/
theorem linear_frame_difference (g : (ι → ℝ) → ℝ) (b : ι → ℝ)
    (h : ∀ x ∈ positiveOrthant ι, g x = columnDot x b)
    (x : ι → ℝ) (hx : x ∈ positiveOrthant ι) :
    g x = ∑ i, x i * (g (frameColumn i) - g 1) := by
  rw [h x hx]
  unfold columnDot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h _ (positive_frame i), h _ (positive_one_column ι), columnDot_frame]
  ring

/-- A coordinate increment of the integrand. -/
def columnPart (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  f (frameColumn i * x) - f x

/-- The remainder after taking the linear combination of coordinate
increments with coefficients given by x. -/
def productRemainder (f : (ι → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  f (x * y) - ∑ i, x i * columnPart f i y

def productRate (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ι → ℝ :=
  frameCoord (fun i => productRemainder f x (frameColumn i))

def rateDifference (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ι → ℝ :=
  productRate f (frameColumn i * x) - productRate f x

/-- Dividing the diagonal rate difference by its positive coordinate
will give a homomorphism from the multiplicative orthant to the reals. -/
def logCharge (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  rateDifference f i x i / x i

namespace PricesColumns

variable [Nonempty ι]
variable {C : Experiment.{u,v} ι → ℝ} {j : ι} {f : (ι → ℝ) → ℝ}

/-- Product additivity translated into an identity involving only finite
families of positive columns. No assumption concerning infinite mixtures
or regularity of the cost occurs in this argument. -/
theorem independent_sum (hf : PricesColumns C j f) (hC : CostAxioms C)
    {α β : Type v} [Fintype α] [Fintype β]
    (x : α → ι → ℝ) (y : β → ι → ℝ)
    (hx : ∀ a, x a ∈ positiveOrthant ι) (hy : ∀ b, y b ∈ positiveOrthant ι)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hxs : ∀ i, (∑ a, x a i) = s) (hyt : ∀ i, (∑ b, y b i) = t) :
    (∑ a, ∑ b, f (x a * y b)) = t * (∑ a, f (x a)) + s * (∑ b, f (y b)) := by
  obtain ⟨X, P, hiP, hP, hcX⟩ := hf.realize hC x hx hs hxs
  obtain ⟨Y, Q, hiQ, hQ, hcY⟩ := hf.realize hC y hy ht hyt
  letI : IsFiniteMeasure P.base := finite_base_of_integrable_const (hiP _)
  letI : IsFiniteMeasure Q.base := finite_base_of_integrable_const (hiQ _)
  have hst := mul_pos hs ht
  let z (a : α × β) := x a.1 * y a.2
  have hz (a : α × β) : z a ∈ positiveOrthant ι :=
    positive_mul_columns (hx a.1) (hy a.2)
  have hzsum (i : ι) : (∑ a, z a i) = s * t := by
    rw [Fintype.sum_prod_type]
    simp only [z, Pi.mul_apply, ← Finset.mul_sum, hyt, ← Finset.sum_mul, hxs]
  have hval (D : BoundedProblem ι) :
      s * t * decisionValue (X.independent Y) D = ∑ a, D.envelope (z a) := by
    rw [P.value_joint Q D, Fintype.sum_prod_type, mul_comm s t, mul_assoc]
    have houter := hP (fun u => ∫ b, D.envelope (u * Q.column b) ∂Q.base)
    rw [houter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact hQ (fun v => D.envelope (x a * v))
  have hw : 0 ≤ 1 / (s * t) := (div_pos zero_lt_one hst).le
  have hnorm (i : ι) : (∑ a, 1 / (s * t) * z a i) = 1 := by
    rw [← Finset.mul_sum, hzsum i, div_mul_cancel₀ _ hst.ne']
  have hvalue (D : BoundedProblem ι) : decisionValue (X.independent Y) D =
      ∑ a, 1 / (s * t) * D.envelope (z a) := by
    rw [← Finset.mul_sum, ← hval D, ← mul_assoc, div_mul_cancel₀ _ hst.ne', one_mul]
  have hc := hf.finite_cost hC (X.independent Y) (fun _ : α × β => 1 / (s * t))
    z (fun _ => hw) hz hnorm hvalue
  rw [hC.additive X Y _ (X.isIndependent Y), ← Finset.mul_sum,
    Fintype.sum_prod_type] at hc
  have he : s * t * (C X + C Y) = ∑ a, ∑ b, f (x a * y b) := by
    rw [hc, ← mul_assoc, mul_comm (s * t) (1 / (s * t)),
      div_mul_cancel₀ _ hst.ne', one_mul]
  rw [← he, ← hcX, ← hcY]
  ring

theorem scaled_product_left (hf : PricesColumns C j f) (hC : CostAxioms C)
    {x y : ι → ℝ} (hx : x ∈ positiveOrthant ι) (hy : y ∈ positiveOrthant ι)
    {r : ℝ} (hr : 0 < r) :
    f ((fun i => r * x i) * y) = r * f (x * y) := by
  have he : (fun i => r * x i) * y = (fun i => r * (x * y) i) := by
    funext i
    exact mul_assoc _ _ _
  rw [he]
  exact hf.homogeneous hC (positive_mul_columns hx hy) hr

theorem scaled_product_right (hf : PricesColumns C j f) (hC : CostAxioms C)
    {x y : ι → ℝ} (hx : x ∈ positiveOrthant ι) (hy : y ∈ positiveOrthant ι)
    {r : ℝ} (hr : 0 < r) :
    f (x * (fun i => r * y i)) = r * f (x * y) := by
  rw [mul_comm x (fun i => r * y i), mul_comm x y]
  exact hf.scaled_product_left hC hy hx hr

/-- For a fixed finite experiment, its product defect is a linear
function of an arbitrary positive column. -/
theorem finite_defect_linear (hf : PricesColumns C j f) (hC : CostAxioms C)
    {α : Type v} [Fintype α] (y : α → ι → ℝ)
    (hy : ∀ a, y a ∈ positiveOrthant ι) {t : ℝ} (ht : 0 < t)
    (hsum : ∀ i, (∑ a, y a i) = t) :
    let H := fun x : ι → ℝ => (∑ a, f (x * y a)) - t * f x
    ∀ x ∈ positiveOrthant ι,
      H x = ∑ i, x i * (H (frameColumn i) - H 1) := by
  let H := fun x : ι → ℝ => (∑ a, f (x * y a)) - t * f x
  have hscale (x : ι → ℝ) (hx : x ∈ positiveOrthant ι) (r : ℝ) (hr : 0 < r) :
      H (fun i => r * x i) = r * H x := by
    have he (a : α) := hf.scaled_product_left hC hx (hy a) hr
    unfold H
    simp only [he, ← Finset.mul_sum, hf.homogeneous hC hx hr]
    ring
  have hbal : ∀ {β : Type v} [Fintype β] (x : β → ι → ℝ),
      (∀ b, x b ∈ positiveOrthant ι) → ∀ {s : ℝ}, 0 < s →
      (∀ i, (∑ b, x b i) = s) → (∑ b, H (x b)) = s * (∑ a, f (y a)) := by
    intro β _ x hx s hs hxs
    unfold H
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
      hf.independent_sum hC x y hx hy hs ht hxs hsum]
    ring
  exact linear_frame_difference H _
    (linear_of_balanced_sums H (∑ a, f (y a)) hscale hbal)

/-- The second application of the balanced-sums argument gives a
pointwise identity in two arbitrary positive columns. -/
theorem product_formula (hf : PricesColumns C j f) (hC : CostAxioms C)
    {x y : ι → ℝ} (hx : x ∈ positiveOrthant ι) (hy : y ∈ positiveOrthant ι) :
    f (x * y) = (∑ i, x i * columnPart f i y) + columnDot y (productRate f x) := by
  let c := f x - ∑ i, x i * (f (frameColumn i) - f 1)
  have hscale (z : ι → ℝ) (hz : z ∈ positiveOrthant ι) (r : ℝ) (hr : 0 < r) :
      productRemainder f x (fun i => r * z i) = r * productRemainder f x z := by
    unfold productRemainder
    rw [hf.scaled_product_right hC hx hz hr, mul_sub r, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold columnPart
    rw [hf.scaled_product_right hC (positive_frame i) hz hr, hf.homogeneous hC hz hr]
    ring
  have hbal : ∀ {α : Type v} [Fintype α] (z : α → ι → ℝ),
      (∀ a, z a ∈ positiveOrthant ι) → ∀ {t : ℝ}, 0 < t →
      (∀ i, (∑ a, z a i) = t) → (∑ a, productRemainder f x (z a)) = t * c := by
    intro α _ z hz t ht hsum
    let H := fun u : ι → ℝ => (∑ a, f (u * z a)) - t * f u
    have he : H x = ∑ i, x i * (H (frameColumn i) - H 1) :=
      hf.finite_defect_linear hC z hz ht hsum x hx
    have hparts : (∑ a, ∑ i, x i * columnPart f i (z a)) =
        (∑ i, x i * (H (frameColumn i) - H 1)) +
          t * ∑ i, x i * (f (frameColumn i) - f 1) := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold columnPart H
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, one_mul]
      ring
    unfold productRemainder
    rw [Finset.sum_sub_distrib, hparts, ← he]
    unfold H c
    ring
  have hh := linear_of_balanced_sums (productRemainder f x) c hscale hbal y hy
  change f (x * y) - (∑ i, x i * columnPart f i y) =
    columnDot y (productRate f x) at hh
  linarith only [hh]

/-- The coordinate increments transform under multiplication by a
single coordinate character, up to a linear function. -/
theorem part_product (hf : PricesColumns C j f) (hC : CostAxioms C) (i : ι)
    {x y : ι → ℝ} (hx : x ∈ positiveOrthant ι) (hy : y ∈ positiveOrthant ι) :
    columnPart f i (x * y) =
      x i * columnPart f i y + columnDot y (rateDifference f i x) := by
  have he := hf.product_formula hC (positive_mul_columns (positive_frame i) hx) hy
  rw [mul_assoc] at he
  have hsum : (∑ k, (frameColumn i * x) k * columnPart f k y) =
      (∑ k, x k * columnPart f k y) + x i * columnPart f i y :=
    columnDot_frame_mul i x (fun k => columnPart f k y)
  change f (frameColumn i * (x * y)) - f (x * y) = _
  rw [he, hsum, hf.product_formula hC hx hy, rateDifference, columnDot_sub]
  ring

/-- Associativity identifies the rate difference on every positive
column tested against an additional positive vector. -/
theorem rate_pairing_product (hf : PricesColumns C j f) (hC : CostAxioms C) (i : ι)
    {x y z : ι → ℝ} (hx : x ∈ positiveOrthant ι) (hy : y ∈ positiveOrthant ι)
    (hz : z ∈ positiveOrthant ι) :
    columnDot z (rateDifference f i (x * y)) =
      x i * columnDot z (rateDifference f i y) +
      columnDot (y * z) (rateDifference f i x) := by
  have h := hf.part_product hC i (positive_mul_columns hx hy) hz
  rw [mul_assoc, hf.part_product hC i hx (positive_mul_columns hy hz),
    hf.part_product hC i hy hz, Pi.mul_apply, mul_add, ← mul_assoc] at h
  linarith only [h]

/-- Testing at the uninformed column and at a frame column isolates
the corresponding diagonal coordinate. -/
theorem rate_diagonal_product (hf : PricesColumns C j f) (hC : CostAxioms C) (i : ι)
    {x y : ι → ℝ} (hx : x ∈ positiveOrthant ι) (hy : y ∈ positiveOrthant ι) :
    rateDifference f i (x * y) i =
      x i * rateDifference f i y i + y i * rateDifference f i x i := by
  have h1 := hf.rate_pairing_product hC i hx hy (positive_one_column ι)
  have hF := hf.rate_pairing_product hC i hx hy (positive_frame i)
  rw [mul_one] at h1
  rw [columnDot_frame, columnDot_frame, mul_comm y (frameColumn i),
    columnDot_frame_mul, mul_add] at hF
  linarith only [h1, hF]

/-- The normalized diagonal rate is additive under coordinatewise
multiplication everywhere on the positive orthant. -/
theorem logCharge_mul (hf : PricesColumns C j f) (hC : CostAxioms C) (i : ι)
    {x y : ι → ℝ} (hx : x ∈ positiveOrthant ι) (hy : y ∈ positiveOrthant ι) :
    logCharge f i (x * y) = logCharge f i x + logCharge f i y := by
  unfold logCharge
  rw [hf.rate_diagonal_product hC i hx hy, Pi.mul_apply]
  apply (div_eq_iff (mul_pos (hx i) (hy i)).ne').mpr
  calc
    _ = (rateDifference f i x i / x i * x i) * y i +
        (rateDifference f i y i / y i * y i) * x i := by
      rw [div_mul_cancel₀ _ (hx i).ne', div_mul_cancel₀ _ (hy i).ne']
      ring
    _ = _ := by ring

/-- Commutativity with a frame column recovers the diagonal rate from
the coordinate increment and an explicit linear correction. -/
theorem rate_diagonal_eq (hf : PricesColumns C j f) (hC : CostAxioms C) (i : ι)
    {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) :
    rateDifference f i x i = columnPart f i x -
      x i * (columnPart f i (frameColumn i) - columnPart f i 1) +
      columnDot x (rateDifference f i (frameColumn i)) := by
  have h := hf.part_product hC i (positive_frame i) hx
  have h1 := hf.part_product hC i hx (positive_one_column ι)
  have hi : frameColumn i i = 2 := by norm_num [frameColumn]
  rw [mul_one] at h1
  rw [mul_comm (frameColumn i) x, hf.part_product hC i hx (positive_frame i),
    columnDot_frame, hi] at h
  rw [mul_sub]
  linarith only [h, h1]

/-- A common rescaling of every state represents no information.
Homogeneity forces each logarithmic charge to vanish on that subgroup. -/
theorem logCharge_const (hf : PricesColumns C j f) (hC : CostAxioms C) (i : ι)
    {r : ℝ} (hr : 0 < r) : logCharge f i (fun _ => r) = 0 := by
  let x : ι → ℝ := fun _ => r
  have hx : x ∈ positiveOrthant ι := fun _ => hr
  have hz (y : ι → ℝ) (hy : y ∈ positiveOrthant ι) :
      columnDot y (rateDifference f i x) = 0 := by
    have h := hf.part_product hC i hx hy
    have he : columnPart f i (x * y) = r * columnPart f i y := by
      change f (frameColumn i * (fun k => r * y k)) - f (fun k => r * y k) =
        r * (f (frameColumn i * y) - f y)
      rw [hf.scaled_product_right hC (positive_frame i) hy hr,
        hf.homogeneous hC hy hr, mul_sub]
    rw [he] at h
    change r * columnPart f i y = r * columnPart f i y +
      columnDot y (rateDifference f i x) at h
    linarith only [h]
  have hF := hz _ (positive_frame i)
  rw [columnDot_frame, hz _ (positive_one_column ι), zero_add] at hF
  change rateDifference f i x i / x i = 0
  rw [hF, zero_div]

theorem logCharge_one (hf : PricesColumns C j f) (hC : CostAxioms C) (i : ι) :
    logCharge f i 1 = 0 := hf.logCharge_const hC i zero_lt_one

end PricesColumns

/-- The linear correction left after removing the logarithmic charges. -/
def columnOffset (f : (ι → ℝ) → ℝ) (i : ι) : ℝ :=
  columnPart f i (frameColumn i) - columnPart f i 1 + productRate f 1 i -
    ∑ k, rateDifference f k (frameColumn k) i

namespace PricesColumns

variable [Nonempty ι]
variable {C : Experiment.{u,v} ι → ℝ} {j : ι} {f : (ι → ℝ) → ℝ}

/-- Algebraic decomposition of the integrand into logarithmic charges
and a linear correction. -/
theorem expanded (hf : PricesColumns C j f) (hC : CostAxioms C)
    {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) :
    f x = ∑ i, x i * (logCharge f i x + columnOffset f i) := by
  have he := hf.product_formula hC (positive_one_column ι) hx
  simp only [one_mul, Pi.one_apply] at he
  have hp (i : ι) : columnPart f i x =
      x i * (logCharge f i x +
        (columnPart f i (frameColumn i) - columnPart f i 1)) -
        columnDot x (rateDifference f i (frameColumn i)) := by
    have hm : x i * logCharge f i x = rateDifference f i x i := by
      unfold logCharge
      rw [mul_comm, div_mul_cancel₀ _ (hx i).ne']
    rw [mul_add, hm, hf.rate_diagonal_eq hC i hx]
    ring
  have hd : (∑ i, columnDot x (rateDifference f i (frameColumn i))) =
      ∑ k, x k * ∑ i, rateDifference f i (frameColumn i) k := by
    unfold columnDot
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [he]
  simp only [hp, Finset.sum_sub_distrib]
  rw [hd]
  unfold columnDot
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold columnOffset
  ring

theorem offset_sum (hf : PricesColumns C j f) (hC : CostAxioms C) :
    (∑ i, columnOffset f i) = 0 := by
  have h := hf.expanded hC (positive_one_column ι)
  simp only [hf.at_one hC, Pi.one_apply, hf.logCharge_one hC, zero_add, one_mul] at h
  exact h.symm

end PricesColumns

/-- Continuity at one for a real function convex on the positive ray.
The bound uses just the two fixed endpoints one half and two. -/
theorem continuousAt_one_of_positive_convex (g : ℝ → ℝ)
    (hc : ∀ r s : ℝ, 0 < r → 0 < s → ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 →
      g (p * r + q * s) ≤ p * g r + q * g s) : ContinuousAt g 1 := by
  let M := max (g 2 - g 1) (2 * (g (1 / 2) - g 1))
  have hupper (r : ℝ) (hl : 1 / 2 < r) (hu : r < 3 / 2) :
      g r ≤ g 1 + |r - 1| * M := by
    rcases le_total 1 r with hr | hr
    · have h := hc 2 1 (by norm_num) zero_lt_one (r - 1) (2 - r)
        (sub_nonneg.mpr hr) (by linarith only [hu]) (by ring)
      rw [show (r - 1) * 2 + (2 - r) * 1 = r by ring] at h
      have hm := mul_le_mul_of_nonneg_left
        (show g 2 - g 1 ≤ M from le_max_left _ _) (sub_nonneg.mpr hr)
      rw [abs_of_nonneg (sub_nonneg.mpr hr)]
      linarith only [hm, h]
    · have h := hc (1 / 2) 1 (by norm_num) zero_lt_one (2 * (1 - r)) (2 * r - 1)
        (by linarith only [hr]) (by linarith only [hl]) (by ring)
      rw [show 2 * (1 - r) * (1 / 2) + (2 * r - 1) * 1 = r by ring] at h
      have hm := mul_le_mul_of_nonneg_left
        (show 2 * (g (1 / 2) - g 1) ≤ M from le_max_right _ _) (sub_nonneg.mpr hr)
      rw [abs_of_nonpos (sub_nonpos.mpr hr)]
      linarith only [hm, h]
  have hnear : ∀ᶠ r : ℝ in 𝓝 1, 1 / 2 < r ∧ r < 3 / 2 :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hl : Tendsto (fun r : ℝ => g 1 - |r - 1| * M) (𝓝 1) (𝓝 (g 1)) := by
    have h : Continuous (fun r : ℝ => g 1 - |r - 1| * M) := by fun_prop
    simpa using h.tendsto 1
  have hu : Tendsto (fun r : ℝ => g 1 + |r - 1| * M) (𝓝 1) (𝓝 (g 1)) := by
    have h : Continuous (fun r : ℝ => g 1 + |r - 1| * M) := by fun_prop
    simpa using h.tendsto 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hnear] with r hr
    have hm := hc r (2 - r) (by linarith only [hr.1]) (by linarith only [hr.2])
      (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2) * r + (1 / 2) * (2 - r) = 1 by ring] at hm
    have hb := hupper (2 - r) (by linarith only [hr.2]) (by linarith only [hr.1])
    rw [show 2 - r - 1 = -(r - 1) by ring, abs_neg] at hb
    linarith only [hm, hb]
  · filter_upwards [hnear] with r hr
    exact hupper r hr.1 hr.2

/-- A column with one variable coordinate and all other coordinates one. -/
def axisColumn (k : ι) (r : ℝ) (i : ι) : ℝ := if i = k then r else 1

theorem positive_axis (k : ι) {r : ℝ} (hr : 0 < r) :
    axisColumn k r ∈ positiveOrthant ι := by
  intro i
  unfold axisColumn
  split
  · exact hr
  · exact zero_lt_one

theorem axisColumn_mul (k : ι) (r s : ℝ) :
    axisColumn k (r * s) = axisColumn k r * axisColumn k s := by
  funext i
  by_cases hi : i = k <;> simp [axisColumn, hi]

theorem continuous_axisColumn (k : ι) : Continuous (axisColumn k) := by
  apply continuous_pi
  intro i
  by_cases h : i = k
  · simp only [axisColumn, if_pos h]
    exact continuous_id
  · simp only [axisColumn, if_neg h]
    exact continuous_const

/-- A real additive function continuous at zero is linear. The proof
uses integer multiples, rational multiples and density of the rationals. -/
theorem real_additive_linear (g : ℝ → ℝ)
    (hadd : ∀ x y, g (x + y) = g x + g y) (hc : ContinuousAt g 0) (x : ℝ) :
    g x = x * g 1 := by
  have h0 : g 0 = 0 := by
    have h := hadd 0 0
    rw [zero_add] at h
    linarith only [h]
  have hcont : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro a
    change Tendsto g (𝓝 a) (𝓝 (g a))
    have hs : Tendsto (fun t : ℝ => t - a) (𝓝 a) (𝓝 0) := by
      have hsub : Continuous (fun t : ℝ => t - a) := by fun_prop
      simpa only [sub_self] using hsub.tendsto a
    have h := (hc.tendsto.comp hs).add (tendsto_const_nhds (x := g a))
    change Tendsto (fun t : ℝ => g (t - a) + g a) (𝓝 a) (𝓝 (g 0 + g a)) at h
    simp only [← hadd, sub_add_cancel, zero_add] at h
    exact h
  let G : ℝ →+ ℝ := { toFun := g, map_zero' := h0, map_add' := hadd }
  have hz (n : ℤ) (z : ℝ) : g ((n : ℝ) * z) = (n : ℝ) * g z := by
    have h : g (n • z) = n • g z := map_zsmul G n z
    simpa only [zsmul_eq_mul] using h
  have hrat (q : ℚ) : g (q : ℝ) = (q : ℝ) * g 1 := by
    have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have hd' : ((q.den : ℤ) : ℝ) ≠ 0 := by simpa using hd
    have he : ((q.den : ℤ) : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Int.cast_natCast, Rat.cast_def, mul_comm, div_mul_cancel₀ _ hd]
    apply mul_left_cancel₀ hd'
    rw [← hz, ← mul_assoc, he]
    simpa only [mul_one] using hz q.num 1
  have hclosed : IsClosed {t : ℝ | g t = t * g 1} :=
    isClosed_eq hcont (continuous_id.mul continuous_const)
  have hsub : Set.range (fun q : ℚ => (q : ℝ)) ⊆ {t : ℝ | g t = t * g 1} := by
    rintro _ ⟨q, rfl⟩
    exact hrat q
  exact closure_minimal hsub hclosed (Rat.denseRange_cast x)

/-- The logarithmic coefficient is the charge of a unit displacement
in the corresponding log coordinate. -/
def logSlope (f : (ι → ℝ) → ℝ) (i k : ι) : ℝ :=
  logCharge f i (axisColumn k (Real.exp 1))

def klWeights (f : (ι → ℝ) → ℝ) (i k : ι) : ℝ := -logSlope f i k

namespace PricesColumns

variable [Nonempty ι]
variable {C : Experiment.{u,v} ι → ℝ} {j : ι} {f : (ι → ℝ) → ℝ}

/-- Convexity on the full orthant supplies continuity along every
coordinate ray through each positive vector. -/
theorem continuous_axis_at_one (hf : PricesColumns C j f) (hC : CostAxioms C)
    {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) (k : ι) :
    ContinuousAt (fun r => f (x * axisColumn k r)) 1 := by
  apply continuousAt_one_of_positive_convex
  intro r s hr hs p q hp hq hpq
  have h := (hf.convexOn hC).2
    (positive_mul_columns hx (positive_axis k hr))
    (positive_mul_columns hx (positive_axis k hs)) hp hq hpq
  have he : p • (x * axisColumn k r) + q • (x * axisColumn k s) =
      x * axisColumn k (p * r + q * s) := by
    funext i
    change p * (x i * axisColumn k r i) + q * (x i * axisColumn k s i) =
      x i * axisColumn k (p * r + q * s) i
    by_cases hi : i = k
    · simp only [axisColumn, if_pos hi]
      ring
    · simp only [axisColumn, if_neg hi, mul_one]
      rw [← add_mul, hpq, one_mul]
  rw [he] at h
  exact h

theorem continuous_exp_axis_at_zero (hf : PricesColumns C j f) (hC : CostAxioms C)
    {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) (k : ι) :
    ContinuousAt (fun t => f (x * axisColumn k (Real.exp t))) 0 := by
  have he : Tendsto Real.exp (𝓝 0) (𝓝 1) := by
    simpa only [Real.exp_zero] using Real.continuous_exp.tendsto 0
  change Tendsto (fun t => f (x * axisColumn k (Real.exp t))) (𝓝 0)
    (𝓝 (f (x * axisColumn k (Real.exp 0))))
  rw [Real.exp_zero]
  exact (hf.continuous_axis_at_one hC hx k).tendsto.comp he

/-- Continuity of a logarithmic charge at the identity follows from
convexity of f. No continuity of the original experiment cost is used. -/
theorem continuous_logCharge_axis (hf : PricesColumns C j f) (hC : CostAxioms C)
    (i k : ι) : ContinuousAt (fun t => logCharge f i (axisColumn k (Real.exp t))) 0 := by
  let A (t : ℝ) := axisColumn k (Real.exp t)
  have hA : Continuous A := (continuous_axisColumn k).comp Real.continuous_exp
  have hp (t : ℝ) : A t ∈ positiveOrthant ι := positive_axis k (Real.exp_pos t)
  have hi : Continuous (fun t => A t i) := (continuous_apply i).comp hA
  have hF : ContinuousAt (fun t => f (A t)) 0 := by
    simpa only [one_mul] using hf.continuous_exp_axis_at_zero hC (positive_one_column ι) k
  have hpart : ContinuousAt (fun t => columnPart f i (A t)) 0 :=
    (hf.continuous_exp_axis_at_zero hC (positive_frame i) k).sub hF
  have hdot : Continuous (fun t => columnDot (A t) (rateDifference f i (frameColumn i))) := by
    unfold columnDot
    fun_prop
  have he : (fun t => logCharge f i (A t)) =
      (fun t => (columnPart f i (A t) -
        A t i * (columnPart f i (frameColumn i) - columnPart f i 1) +
        columnDot (A t) (rateDifference f i (frameColumn i))) / A t i) := by
    funext t
    unfold logCharge
    rw [hf.rate_diagonal_eq hC i (hp t)]
  change ContinuousAt (fun t => logCharge f i (A t)) 0
  rw [he]
  exact ((hpart.sub (hi.continuousAt.mul continuousAt_const)).add
    hdot.continuousAt).div hi.continuousAt (hp 0 i).ne'

/-- The one-coordinate multiplicative equation has only the usual
logarithmic solutions because continuity at the identity was proved. -/
theorem logCharge_exp_axis (hf : PricesColumns C j f) (hC : CostAxioms C)
    (i k : ι) (t : ℝ) :
    logCharge f i (axisColumn k (Real.exp t)) = t * logSlope f i k := by
  let g (r : ℝ) := logCharge f i (axisColumn k (Real.exp r))
  have hadd (r s : ℝ) : g (r + s) = g r + g s := by
    unfold g
    rw [Real.exp_add, axisColumn_mul]
    exact hf.logCharge_mul hC i (positive_axis k (Real.exp_pos r))
      (positive_axis k (Real.exp_pos s))
  exact real_additive_linear g hadd (hf.continuous_logCharge_axis hC i k) t

theorem logCharge_axis (hf : PricesColumns C j f) (hC : CostAxioms C)
    (i k : ι) {r : ℝ} (hr : 0 < r) :
    logCharge f i (axisColumn k r) = Real.log r * logSlope f i k := by
  have h := hf.logCharge_exp_axis hC i k (Real.log r)
  rw [Real.exp_log hr] at h
  exact h

/-- Every positive vector is the product of its separate coordinate
changes. This identifies all its charges with fixed linear combinations
of the logarithms of its coordinates. -/
theorem logCharge_eq_sum (hf : PricesColumns C j f) (hC : CostAxioms C)
    (i : ι) {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) :
    logCharge f i x = ∑ k, Real.log (x k) * logSlope f i k := by
  let A (k : ι) := axisColumn k (x k)
  have hA (k : ι) : A k ∈ positiveOrthant ι := positive_axis k (hx k)
  have hp (s : Finset ι) : (∏ k ∈ s, A k) ∈ positiveOrthant ι ∧
      logCharge f i (∏ k ∈ s, A k) = ∑ k ∈ s, Real.log (x k) * logSlope f i k := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      exact ⟨positive_one_column ι, hf.logCharge_one hC i⟩
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk]
      refine ⟨positive_mul_columns (hA k) ih.1, ?_⟩
      rw [hf.logCharge_mul hC i (hA k) ih.1, ih.2]
      exact congrArg (fun z => z + ∑ l ∈ s, Real.log (x l) * logSlope f i l)
        (hf.logCharge_axis hC i k (hx k))
  have he : (∏ k, A k) = x := by
    funext l
    rw [Finset.prod_apply, Finset.prod_eq_single l]
    · simp [A, axisColumn]
    · intro k _ hk
      simp [A, axisColumn, Ne.symm hk]
    · simp
  have h := (hp Finset.univ).2
  rw [he] at h
  exact h

theorem slope_sum_zero (hf : PricesColumns C j f) (hC : CostAxioms C) (i : ι) :
    (∑ k, logSlope f i k) = 0 := by
  have h := hf.logCharge_eq_sum hC i
    (x := fun _ => Real.exp 1) (fun _ => Real.exp_pos _)
  rw [hf.logCharge_const hC i (Real.exp_pos 1)] at h
  simp only [Real.log_exp, one_mul] at h
  exact h.symm

end PricesColumns

/-- A linear functional nonnegative on the open positive orthant has
nonnegative coefficients. The test vectors never have zero coordinates. -/
theorem columnDot_nonneg_coeff (b : ι → ℝ)
    (h : ∀ x ∈ positiveOrthant ι, 0 ≤ columnDot x b) (i : ι) : 0 ≤ b i := by
  have h1 := h 1 (positive_one_column ι)
  apply neg_nonpos.mp
  apply nonpos_of_le_small_mul h1
  intro t ht _
  let x : ι → ℝ := fun k => (if i = k then 1 else 0) + t
  have hx : x ∈ positiveOrthant ι := by
    intro k
    unfold x
    split
    · exact add_pos zero_lt_one ht
    · exact add_pos_of_nonneg_of_pos le_rfl ht
  have he : columnDot x b = b i + t * columnDot 1 b := by
    simp [columnDot, x, add_mul, ite_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hh := h x hx
  rw [he] at hh
  linarith only [hh]

namespace PricesColumns

variable [Nonempty ι]
variable {C : Experiment.{u,v} ι → ℝ} {j : ι} {f : (ι → ℝ) → ℝ}

/-- A midpoint perturbation of the columns produces a linear inequality
in the original positive column. Its coefficients are separately
nonnegative, including when some states are observationally identical. -/
theorem midpoint_charge_nonneg (hf : PricesColumns C j f) (hC : CostAxioms C)
    {a b : ι → ℝ} (ha : a ∈ positiveOrthant ι) (hb : b ∈ positiveOrthant ι)
    (hs : ∀ i, a i + b i = 2) (i : ι) :
    0 ≤ a i * logCharge f i a + b i * logCharge f i b := by
  let d (k : ι) := a k * logCharge f k a + b k * logCharge f k b
  apply columnDot_nonneg_coeff d _ i
  intro x hx
  have hxa := positive_mul_columns hx ha
  have hxb := positive_mul_columns hx hb
  have hm : (1 / 2 : ℝ) • (x * a) + (1 / 2 : ℝ) • (x * b) = x := by
    funext k
    change (1 / 2 : ℝ) * (x k * a k) + (1 / 2 : ℝ) * (x k * b k) = x k
    calc
      _ = x k * (a k + b k) / 2 := by ring
      _ = _ := by rw [hs k]; ring
  have hc := (hf.convexOn hC).2 hxa hxb
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  rw [hm] at hc
  change f x ≤ (1 / 2 : ℝ) * f (x * a) + (1 / 2 : ℝ) * f (x * b) at hc
  have he : f (x * a) + f (x * b) = 2 * f x + columnDot x d := by
    rw [hf.expanded hC hxa, hf.expanded hC hxb, hf.expanded hC hx]
    unfold columnDot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.mul_apply, Pi.mul_apply, hf.logCharge_mul hC k hx ha,
      hf.logCharge_mul hC k hx hb]
    unfold d
    calc
      _ = x k * (a k + b k) * (logCharge f k x + columnOffset f k) +
          x k * (a k * logCharge f k a + b k * logCharge f k b) := by ring
      _ = _ := by rw [hs k]; ring
  linarith only [hc, he]

/-- The sign of an off-diagonal coefficient follows by changing just
one coordinate by factors one half and three halves. Their product is
strictly below one, so its logarithm is negative. -/
theorem klWeights_nonneg (hf : PricesColumns C j f) (hC : CostAxioms C)
    (i k : ι) (hik : i ≠ k) : 0 ≤ klWeights f i k := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : (0 : ℝ) < 3 / 2 := by norm_num
  have hs (l : ι) : axisColumn k (1 / 2) l + axisColumn k (3 / 2) l = 2 := by
    by_cases h : l = k <;> norm_num [axisColumn, h]
  have h := hf.midpoint_charge_nonneg hC (positive_axis k ha) (positive_axis k hb) hs i
  have hai : axisColumn k (1 / 2) i = 1 := by simp [axisColumn, hik]
  have hbi : axisColumn k (3 / 2) i = 1 := by simp [axisColumn, hik]
  rw [hai, hbi, one_mul, one_mul, hf.logCharge_axis hC i k ha,
    hf.logCharge_axis hC i k hb, ← add_mul, ← Real.log_mul ha.ne' hb.ne'] at h
  have hn : Real.log ((1 / 2 : ℝ) * (3 / 2)) < 0 :=
    Real.log_neg (mul_pos ha hb) (by norm_num)
  change 0 ≤ -logSlope f i k
  rw [neg_nonneg]
  by_contra hpos
  exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos hn (lt_of_not_ge hpos))

end PricesColumns

/-- A column's contribution to a fixed linear combination of directed
relative entropies. -/
def columnKL (β : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ k ∈ Finset.univ.erase i, β i k * (x i * Real.log (x i / x k))

namespace PricesColumns

variable [Nonempty ι]
variable {C : Experiment.{u,v} ι → ℝ} {j : ι} {f : (ι → ℝ) → ℝ}

/-- The zero sum of each row of logarithmic slopes converts the
coordinate logarithms into pairwise log likelihood ratios. -/
theorem kl_row (hf : PricesColumns C j f) (hC : CostAxioms C)
    {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) (i : ι) :
    (∑ k ∈ Finset.univ.erase i, klWeights f i k * (x i * Real.log (x i / x k))) =
      x i * logCharge f i x := by
  let B (k : ι) := klWeights f i k * (x i * Real.log (x i / x k))
  have hz : B i = 0 := by
    unfold B
    rw [div_self (hx i).ne', Real.log_one, mul_zero, mul_zero]
  have he : (∑ k ∈ Finset.univ.erase i, B k) = ∑ k, B k := by
    have h := Finset.sum_erase_add Finset.univ B (Finset.mem_univ i)
    rw [hz, add_zero] at h
    exact h
  change (∑ k ∈ Finset.univ.erase i, B k) = _
  rw [he, hf.logCharge_eq_sum hC i hx]
  calc
    (∑ k, B k) = ∑ k, (x i * (Real.log (x k) * logSlope f i k) -
        (x i * Real.log (x i)) * logSlope f i k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold B klWeights
      rw [Real.log_div (hx i).ne' (hx k).ne']
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hf.slope_sum_zero hC i, mul_zero, sub_zero]

/-- The pointwise integrand has the KL form up to a linear function
whose integral vanishes under every presentation. -/
theorem column_formula (hf : PricesColumns C j f) (hC : CostAxioms C)
    {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) :
    f x = columnKL (klWeights f) x + ∑ i, x i * columnOffset f i := by
  rw [hf.expanded hC hx]
  unfold columnKL
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf.kl_row hC hx i, mul_add]

/-- The integrand is continuous throughout the positive orthant.
The logarithm is only evaluated at a strictly positive ratio there. -/
theorem continuousAt_column (hf : PricesColumns C j f) (hC : CostAxioms C)
    {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) : ContinuousAt f x := by
  have hpos : ∀ᶠ y : ι → ℝ in 𝓝 x, y ∈ positiveOrthant ι := by
    have hcoord (i : ι) : ∀ᶠ y : ι → ℝ in 𝓝 x, 0 < y i :=
      (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hx i))
    exact eventually_all.mpr hcoord
  let g (y : ι → ℝ) := ∑ i, y i *
    ((∑ k, Real.log (y k) * logSlope f i k) + columnOffset f i)
  have hg : ContinuousAt g x := by
    have hs (i : ι) : Tendsto
        (fun y : ι → ℝ => ∑ k, Real.log (y k) * logSlope f i k) (𝓝 x)
        (𝓝 (∑ k, Real.log (x k) * logSlope f i k)) := by
      refine tendsto_finsetSum _ fun k _ => ?_
      exact ((Real.continuousAt_log (hx k).ne').tendsto.comp
        ((continuous_apply k).tendsto x)).mul_const (logSlope f i k)
    change Tendsto g (𝓝 x) (𝓝 (g x))
    unfold g
    refine tendsto_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).tendsto x).mul
      ((hs i).add (tendsto_const_nhds (x := columnOffset f i)))
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [hpos] with y hy
    rw [hf.expanded hC hy]
    unfold g
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hf.logCharge_eq_sum hC i hy]
  exact hg.congr he.symm

theorem continuousOn_columns (hf : PricesColumns C j f) (hC : CostAxioms C) :
    ContinuousOn f (positiveOrthant ι) :=
  fun _ hx => (hf.continuousAt_column hC hx).continuousWithinAt

/-- The integral of the priced column function is well-defined even for
unbounded presentations. The mixed-moment assumption supplies all the
required integrable log likelihood ratios. -/
theorem integral_formula (hf : PricesColumns C j f) (hC : CostAxioms C)
    {X : Experiment.{u,v} ι} (P : Presentation X) :
    Integrable (fun s => f (P.column s)) P.base ∧
    (∫ s, f (P.column s) ∂P.base) = klCost (klWeights f) X := by
  let H (i k : ι) (s : X.Signal) := klWeights f i k *
    (P.column s i * Real.log (P.column s i / P.column s k))
  let R (i : ι) (s : X.Signal) := ∑ k ∈ Finset.univ.erase i, H i k s
  let L (i : ι) (s : X.Signal) := P.column s i * columnOffset f i
  have hi (i k : ι) : Integrable (H i k) P.base :=
    (P.integrable_kl i k).const_mul (klWeights f i k)
  have hr (i : ι) : Integrable (R i) P.base := by
    unfold R
    apply integrable_finsetSum
    intro k _
    exact hi i k
  have hl (i : ι) : Integrable (L i) P.base :=
    (P.integrable i).mul_const (columnOffset f i)
  have hR : Integrable (fun s => ∑ i, R i s) P.base := by
    apply integrable_finsetSum
    intro i _
    exact hr i
  have hL : Integrable (fun s => ∑ i, L i s) P.base := by
    apply integrable_finsetSum
    intro i _
    exact hl i
  have he : (fun s => f (P.column s)) =
      (fun s => (∑ i, R i s) + ∑ i, L i s) := by
    funext s
    exact hf.column_formula hC (x := P.column s) (P.pos s)
  have hrow (i : ι) : (∫ s, R i s ∂P.base) =
      ∑ k ∈ Finset.univ.erase i, klWeights f i k * kl X i k := by
    unfold R
    rw [integral_finsetSum _ (fun k _ => hi i k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold H
    rw [integral_const_mul, P.kl_formula i k]
  have hlin (i : ι) : (∫ s, L i s ∂P.base) = columnOffset f i := by
    unfold L
    rw [integral_mul_const, P.mean i, one_mul]
  rw [he]
  refine ⟨hR.add hL, ?_⟩
  rw [integral_add hR hL, integral_finsetSum _ (fun i _ => hr i),
    integral_finsetSum _ (fun i _ => hl i)]
  simp only [hrow, hlin, hf.offset_sum hC, add_zero, klCost]

/-- Once the integral representation is established on bounded
presentations, the preceding product argument, sign test and full-domain
truncation give the required global continuity conclusion. -/
theorem uniform_of_bounded_integrals (hf : PricesColumns C j f) (hC : CostAxioms C)
    (h : ∀ (X : Experiment.{u,v} ι) (P : Presentation X),
      (∃ R : ℝ, ∀ᵐ s ∂P.base, ∀ i, |Real.log (P.column s i)| ≤ R) →
      C X = ∫ s, f (P.column s) ∂P.base) : UniformFor 1 C := by
  apply hC.uniform_of_bounded_kl (klWeights f) (hf.klWeights_nonneg hC)
  intro X hX
  obtain ⟨P, R, hR⟩ := hX
  exact (h X P ⟨R, hR⟩).trans (hf.integral_formula hC P).2

end PricesColumns

end

end FE001



namespace FE001

noncomputable section

open MeasureTheory Filter
open scoped Classical Topology ENNReal

universe u v w

/-- A finite measurable cover gives common quadrature weights for all
functions satisfying the indicated comparisons on its members. Overlaps
are resolved by assigning the first set its entire mass and continuing
on its complement. -/
theorem integral_comparison_weights {α : Type*} {S : Type*} [MeasurableSpace S]
    (U : α → Set S) (hu : ∀ a, MeasurableSet (U a)) (t : ℝ)
    (q : Finset α) (μ : Measure S) [IsFiniteMeasure μ]
    (hc : ∀ᵐ s ∂μ, ∃ a ∈ q, s ∈ U a) :
    ∃ w : α → ℝ, (∀ a, 0 ≤ w a) ∧
      ∀ (g : S → ℝ) (b : α → ℝ), Integrable g μ →
        (∀ a s, s ∈ U a → t * b a ≤ g s ∧ t * g s ≤ b a) →
        t * (∑ a ∈ q, w a * b a) ≤ (∫ s, g s ∂μ) ∧
        t * (∫ s, g s ∂μ) ≤ ∑ a ∈ q, w a * b a := by
  induction q using Finset.induction_on generalizing μ with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    intro g b _ _
    have hz : g =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hc] with s hs
      simp at hs
    rw [integral_congr_ae hz, integral_zero, Finset.sum_empty, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  | @insert a q ha ih =>
    have hcov : ∀ᵐ s ∂(μ.restrict (U a)ᶜ), ∃ i ∈ q, s ∈ U i := by
      filter_upwards [ae_restrict_mem (hu a).compl, ae_restrict_of_ae hc] with s hs h
      obtain ⟨i, hi, his⟩ := h
      rcases Finset.mem_insert.mp hi with he | hi
      · subst i
        exact (hs his).elim
      · exact ⟨i, hi, his⟩
    obtain ⟨w, hw, hq⟩ := ih (μ.restrict (U a)ᶜ) hcov
    let m := ((μ.restrict (U a)) Set.univ).toReal
    let v (i : α) := if i = a then m else w i
    have hv (i : α) : 0 ≤ v i := by
      unfold v
      split
      · exact ENNReal.toReal_nonneg
      · exact hw i
    refine ⟨v, hv, ?_⟩
    intro g b hg hlocal
    have hin : Integrable g (μ.restrict (U a)) := hg.restrict
    have hout : Integrable g (μ.restrict (U a)ᶜ) := hg.restrict
    have hrest := hq g b hout hlocal
    have hsum : (∑ i ∈ insert a q, v i * b i) = m * b a + ∑ i ∈ q, w i * b i := by
      rw [Finset.sum_insert ha, show v a = m by simp [v]]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := by
        intro h
        subst i
        exact ha hi
      simp only [v, if_neg hne]
    have hsplit : (∫ s, g s ∂(μ.restrict (U a))) +
        (∫ s, g s ∂(μ.restrict (U a)ᶜ)) = ∫ s, g s ∂μ := by
      rw [← integral_add_measure hin hout, Measure.restrict_add_restrict_compl (hu a)]
    have hlo : (∫ _s, t * b a ∂(μ.restrict (U a))) ≤
        ∫ s, g s ∂(μ.restrict (U a)) := by
      apply integral_mono_ae (integrable_const _) hin
      filter_upwards [ae_restrict_mem (hu a)] with s hs
      exact (hlocal a s hs).1
    have hhi : (∫ s, t * g s ∂(μ.restrict (U a))) ≤
        ∫ _s, b a ∂(μ.restrict (U a)) := by
      apply integral_mono_ae (hin.const_mul t) (integrable_const _)
      filter_upwards [ae_restrict_mem (hu a)] with s hs
      exact (hlocal a s hs).2
    rw [integral_const, smul_eq_mul] at hlo
    rw [integral_const_mul, integral_const, smul_eq_mul] at hhi
    change m * (t * b a) ≤ ∫ s, g s ∂(μ.restrict (U a)) at hlo
    change t * (∫ s, g s ∂(μ.restrict (U a))) ≤ m * b a at hhi
    rw [hsum, ← hsplit]
    constructor
    · linarith only [hlo, hrest.1]
    · linarith only [hhi, hrest.2]

/-- Two successive multiplicative comparisons imply the exact limiting
inequality. Only the two fixed real numbers enter this argument. -/
theorem le_of_double_scale {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → t < 1 → t * (t * a) ≤ b) : a ≤ b := by
  apply sub_nonpos.mp
  apply nonpos_of_le_small_mul (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (abs_nonneg a))
  intro u hu hu1
  have h0 := h (1 - u) (sub_nonneg.mpr hu1) (sub_lt_self 1 hu)
  have h1 : (2 - u) * a ≤ 2 * |a| := by
    have hn : 0 ≤ 2 - u := by linarith only [hu1]
    exact (mul_le_mul_of_nonneg_left (le_abs_self a) hn).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ hu.le) (abs_nonneg a))
  have h2 := mul_le_mul_of_nonneg_left h1 hu.le
  linarith only [h0, h2]

variable {ι : Type v} [Fintype ι]

/-- Transfer a common finite approximation of a family of decision
functions to the price of its integral. A separate comparison for the
scalar integrand follows from the same local price inequalities. -/
theorem HasPrice.integral_bounds [Nonempty ι]
    {C : Experiment.{u,v} ι → ℝ} (hC : CostAxioms C)
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    (F : S → BoundedProblem ι → ℝ) (g : S → ℝ)
    (hi : ∀ D, Integrable (fun s => F s D) μ) (hg : Integrable g μ)
    {A t : ℝ} (hA : HasPrice C (fun D => ∫ s, F s D ∂μ) A) (ht : 0 ≤ t)
    {α : Type*} (q : Finset α) (U : α → Set S)
    (hm : ∀ a, MeasurableSet (U a)) (hc : ∀ᵐ s ∂μ, ∃ a ∈ q, s ∈ U a)
    (H : α → BoundedProblem ι → ℝ) (b : α → ℝ)
    (hp : ∀ a, HasPrice C (H a) (b a))
    (hclose : ∀ a s, s ∈ U a → HasPrice C (F s) (g s) ∧
      ∀ D, t * H a D ≤ F s D ∧ t * F s D ≤ H a D) :
    t * (t * A) ≤ (∫ s, g s ∂μ) ∧ t * (t * (∫ s, g s ∂μ)) ≤ A := by
  obtain ⟨w, hw, hq⟩ := integral_comparison_weights U hm t q μ hc
  have hs := HasPrice.sum hC q (fun a D => w a * H a D)
    (fun a => w a * b a) (fun a => (hp a).scale (hw a))
  have hd (D : BoundedProblem ι) := hq (fun s => F s D) (fun a => H a D)
    (hi D) (fun a s h => (hclose a s h).2 D)
  have hleft := (hs.scale ht).le hA hC (fun D => (hd D).1)
  have hright := (hA.scale ht).le hs hC (fun D => (hd D).2)
  have hnum := hq g b hg (by
    intro a s h
    obtain ⟨hps, he⟩ := hclose a s h
    exact ⟨((hp a).scale ht).le hps hC (fun D => (he D).1),
      (hps.scale ht).le (hp a) hC (fun D => (he D).2)⟩)
  exact ⟨(mul_le_mul_of_nonneg_left hright ht).trans hnum.1,
    (mul_le_mul_of_nonneg_left hnum.2 ht).trans hleft⟩

/-- A positive basis close to the coordinate basis. Its parameter will
be chosen separately for each bounded presentation. -/
def basisRay (d : ℝ) (i k : ι) : ℝ := (if i = k then 1 else 0) + d

def basisWeight (d : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  x i - (∑ k, x k) * (d / (1 + (Fintype.card ι : ℝ) * d))

theorem basisRay_positive {d : ℝ} (hd : 0 < d) (i : ι) :
    basisRay d i ∈ positiveOrthant ι := by
  intro k
  unfold basisRay
  split
  · exact add_pos zero_lt_one hd
  · exact add_pos_of_nonneg_of_pos le_rfl hd

theorem basis_reconstruct {d : ℝ} (hd : 0 < d) (x : ι → ℝ) (k : ι) :
    (∑ i, basisWeight d x i * basisRay d i k) = x k := by
  let m := (∑ i, x i) * (d / (1 + (Fintype.card ι : ℝ) * d))
  have hp : 0 < 1 + (Fintype.card ι : ℝ) * d :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) hd.le)
  have he : m * (1 + (Fintype.card ι : ℝ) * d) = (∑ i, x i) * d := by
    unfold m
    rw [mul_assoc, div_mul_cancel₀ _ hp.ne']
  calc
    _ = basisWeight d x k + (∑ i, basisWeight d x i) * d := by
      simp [basisRay, mul_add, mul_ite, Finset.sum_add_distrib, Finset.sum_mul]
    _ = x k := by
      change x k - m + (∑ i, (x i - m)) * d = x k
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith only [he]

theorem continuous_basisWeight (d : ℝ) (i : ι) :
    Continuous (fun x : ι → ℝ => basisWeight d x i) := by
  unfold basisWeight
  fun_prop

/-- Interpolation reproduces every linear payoff exactly. -/
theorem basis_score {d : ℝ} (hd : 0 < d) (D : BoundedProblem ι)
    (x a : ι → ℝ) :
    (∑ i, basisWeight d x i * D.score (basisRay d i) a) = D.score x a := by
  unfold BoundedProblem.score
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    _ = D.prior k * ((∑ i, basisWeight d x i * basisRay d i k) * a k) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [basis_reconstruct hd]

/-- The gap between evaluation at a column and its linear interpolation
on the positive basis. -/
def interpolationGap (d : ℝ) (g : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, basisWeight d x i * g (basisRay d i)) - g x

/-- Every bounded decision problem obeys the same comparison whenever
its two columns satisfy the coordinate inequalities in the positive basis.
The bound is independent of the menu and its payoff bound. -/
theorem interpolationGap_le {d t : ℝ} (hd : 0 < d) (D : BoundedProblem ι)
    (ht : 0 ≤ t) {x y : ι → ℝ}
    (h : ∀ i, t * basisWeight d x i ≤ basisWeight d y i) :
    t * interpolationGap d D.envelope x ≤ interpolationGap d D.envelope y := by
  have he (a z : ι → ℝ) :
      (∑ i, basisWeight d z i * (D.envelope (basisRay d i) - D.score (basisRay d i) a)) =
        (∑ i, basisWeight d z i * D.envelope (basisRay d i)) - D.score z a := by
    simp only [mul_sub, Finset.sum_sub_distrib, basis_score hd D z a]
  unfold interpolationGap
  rw [le_sub_comm]
  apply D.envelope_le
  intro a ha
  rw [le_sub_comm]
  calc
    _ ≤ t * ((∑ i, basisWeight d x i * D.envelope (basisRay d i)) - D.score x a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (D.score_le x ha) _) ht
    _ = ∑ i, (t * basisWeight d x i) *
        (D.envelope (basisRay d i) - D.score (basisRay d i) a) := by
      rw [← he a x, Finset.mul_sum]
      simp only [mul_assoc]
    _ ≤ ∑ i, basisWeight d y i *
        (D.envelope (basisRay d i) - D.score (basisRay d i) a) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (h i) (sub_nonneg.mpr (D.score_le _ ha))
    _ = _ := he a y

/-- Strict inequalities in both directions give an open neighborhood of
each column with strictly positive basis coordinates. -/
def basisNeighborhood (d t : ℝ) (x : ι → ℝ) : Set (ι → ℝ) :=
  {y | ∀ i, t * basisWeight d x i < basisWeight d y i ∧
    t * basisWeight d y i < basisWeight d x i}

theorem isOpen_basisNeighborhood (d t : ℝ) (x : ι → ℝ) :
    IsOpen (basisNeighborhood d t x) := by
  have he : basisNeighborhood d t x = ⋂ i : ι,
      {y : ι → ℝ | t * basisWeight d x i < basisWeight d y i ∧
        t * basisWeight d y i < basisWeight d x i} := by
    ext y
    simp [basisNeighborhood]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  have hc := continuous_basisWeight d i
  have h₁ : IsOpen {y : ι → ℝ | t * basisWeight d x i < basisWeight d y i} :=
    isOpen_lt continuous_const hc
  have h₂ : IsOpen {y : ι → ℝ | t * basisWeight d y i < basisWeight d x i} :=
    isOpen_lt (continuous_const.mul hc) continuous_const
  exact h₁.inter h₂

theorem mem_basisNeighborhood {d t : ℝ} {x : ι → ℝ}
    (ht : t < 1) (hx : ∀ i, 0 < basisWeight d x i) :
    x ∈ basisNeighborhood d t x := by
  intro i
  have h : t * basisWeight d x i < basisWeight d x i := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right ht (hx i)
  exact ⟨h, h⟩

namespace Presentation

variable {X : Experiment.{u,v} ι} (P : Presentation X)

/-- Integrating the interpolation weights replaces the column by its
statewise mean. The dominating measure need not itself be a probability. -/
theorem integral_interpolationGap (d : ℝ) (g : (ι → ℝ) → ℝ)
    (hg : Integrable (fun s => g (P.column s)) P.base) :
    Integrable (fun s => interpolationGap d g (P.column s)) P.base ∧
    (∫ s, interpolationGap d g (P.column s) ∂P.base) =
      (∑ i, basisWeight d (1 : ι → ℝ) i * g (basisRay d i)) -
        ∫ s, g (P.column s) ∂P.base := by
  let r := d / (1 + (Fintype.card ι : ℝ) * d)
  have hs : Integrable (fun s => ∑ k, P.column s k) P.base := by
    apply integrable_finsetSum
    intro k _
    exact P.integrable k
  have hw (i : ι) : Integrable (fun s => basisWeight d (P.column s) i) P.base :=
    (P.integrable i).sub (hs.mul_const r)
  have hmean (i : ι) : (∫ s, basisWeight d (P.column s) i ∂P.base) =
      basisWeight d (1 : ι → ℝ) i := by
    change (∫ s, P.column s i - (∑ k, P.column s k) * r ∂P.base) =
      (1 : ι → ℝ) i - (∑ k, (1 : ι → ℝ) k) * r
    rw [integral_sub (P.integrable i) (hs.mul_const r), integral_mul_const,
      integral_finsetSum _ (fun k _ => P.integrable k)]
    simp only [P.mean, Pi.one_apply]
  have hi (i : ι) : Integrable (fun s => basisWeight d (P.column s) i *
      g (basisRay d i)) P.base := (hw i).mul_const _
  have hlin : Integrable (fun s => ∑ i, basisWeight d (P.column s) i *
      g (basisRay d i)) P.base := by
    apply integrable_finsetSum
    intro i _
    exact hi i
  unfold interpolationGap
  refine ⟨hlin.sub hg, ?_⟩
  rw [integral_sub hlin hg, integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_mul_const, hmean]

end Presentation

namespace PricesColumns

variable [Nonempty ι]
variable {C : Experiment.{u,v} ι → ℝ} {j : ι} {f : (ι → ℝ) → ℝ}

/-- The interpolation gap is priced by the corresponding gap of the
column integrand. All linear corrections cancel by reconstruction. -/
theorem gap_price (hf : PricesColumns C j f) (hC : CostAxioms C)
    {d : ℝ} (hd : 0 < d) {x : ι → ℝ} (hx : x ∈ positiveOrthant ι)
    (hw : ∀ i, 0 ≤ basisWeight d x i) :
    HasPrice C (fun D => interpolationGap d D.envelope x) (interpolationGap d f x) := by
  have hp := HasPrice.sum hC Finset.univ
    (fun i D => basisWeight d x i * columnProfile j (basisRay d i) D)
    (fun i => basisWeight d x i * f (basisRay d i))
    (fun i => (hf _ (basisRay_positive hd i)).scale (hw i))
  have he : (fun D => interpolationGap d D.envelope x) =
      (fun D => (∑ i, basisWeight d x i * columnProfile j (basisRay d i) D) -
        columnProfile j x D) := by
    funext D
    rw [weighted_columnProfile j (basisWeight d x) (basisRay d) x
      (basis_reconstruct hd x) D, columnProfile_eq]
    unfold interpolationGap
    ring
  rw [he]
  exact hp.sub (hf x hx) hC

/-- The price of the integrated decision gap is determined by the cost
of the original experiment and a fixed finite sum. -/
theorem integrated_gap_price (hf : PricesColumns C j f) (hC : CostAxioms C)
    {X : Experiment.{u,v} ι} (P : Presentation X)
    {d : ℝ} (hd : 0 < d) (hw : ∀ i, 0 ≤ basisWeight d (1 : ι → ℝ) i) :
    HasPrice C (fun D => ∫ s, interpolationGap d D.envelope (P.column s) ∂P.base)
      ((∑ i, basisWeight d (1 : ι → ℝ) i * f (basisRay d i)) - C X) := by
  have hp := HasPrice.sum hC Finset.univ
    (fun i D => basisWeight d (1 : ι → ℝ) i * columnProfile j (basisRay d i) D)
    (fun i => basisWeight d (1 : ι → ℝ) i * f (basisRay d i))
    (fun i => (hf _ (basisRay_positive hd i)).scale (hw i))
  have he : (fun D : BoundedProblem ι =>
      ∫ s, interpolationGap d D.envelope (P.column s) ∂P.base) =
      (fun D => (∑ i, basisWeight d (1 : ι → ℝ) i *
        columnProfile j (basisRay d i) D) - decisionGain X D) := by
    funext D
    rw [(P.integral_interpolationGap d D.envelope
        (D.integrable_envelope P.measurable P.integrable)).2,
      weighted_columnProfile j (basisWeight d (1 : ι → ℝ)) (basisRay d) 1
        (basis_reconstruct hd (1 : ι → ℝ)) D,
      decisionGain, P.value D, D.null_value]
    simp only [Pi.one_apply, one_mul, linearRate_sum]
    ring
  rw [he]
  exact hp.sub (HasPrice.experiment hC X) hC

set_option maxHeartbeats 800000 in
/-- A compact set of strictly positive basis coordinates admits a finite
cover giving simultaneous comparisons for every decision problem. Applying
the price order in both directions identifies the cost with the integral.
No continuity of the cost or infinite-mixture identity is assumed. -/
theorem integral_on_compact (hf : PricesColumns C j f) (hC : CostAxioms C)
    {X : Experiment.{u,v} ι} (P : Presentation X) [IsFiniteMeasure P.base]
    {K : Set (ι → ℝ)} (hK : IsCompact K) (hpos : K ⊆ positiveOrthant ι)
    (hone : (1 : ι → ℝ) ∈ K) (hcol : ∀ᵐ s ∂P.base, P.column s ∈ K)
    {d : ℝ} (hd : 0 < d) (hw : ∀ x ∈ K, ∀ i, 0 < basisWeight d x i) :
    C X = ∫ s, f (P.column s) ∂P.base := by
  let B := ∑ i, basisWeight d (1 : ι → ℝ) i * f (basisRay d i)
  let F (s : X.Signal) (D : BoundedProblem ι) :=
    interpolationGap d D.envelope (P.column s)
  let g (s : X.Signal) := interpolationGap d f (P.column s)
  have hi (D : BoundedProblem ι) : Integrable (fun s => F s D) P.base :=
    (P.integral_interpolationGap d D.envelope
      (D.integrable_envelope P.measurable P.integrable)).1
  have hg := P.integral_interpolationGap d f (hf.integral_formula hC P).1
  have hp : HasPrice C (fun D => ∫ s, F s D ∂P.base) (B - C X) :=
    hf.integrated_gap_price hC P hd (fun i => (hw 1 hone i).le)
  have happrox (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
      t * (t * (B - C X)) ≤ (∫ s, g s ∂P.base) ∧
      t * (t * (∫ s, g s ∂P.base)) ≤ B - C X := by
    let V (z : ↥K) := basisNeighborhood d t z.val
    have hopen (z : ↥K) : IsOpen (V z) := isOpen_basisNeighborhood d t z.val
    have hcover : K ⊆ ⋃ z : ↥K, V z := by
      intro y hy
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_basisNeighborhood ht1 (hw y hy)⟩
    obtain ⟨q, hq⟩ := hK.elim_finite_subcover V hopen hcover
    let U (z : ↥K) := P.column ⁻¹' (K ∩ V z)
    have hm (z : ↥K) : MeasurableSet (U z) :=
      P.measurable (hK.measurableSet.inter (hopen z).measurableSet)
    have hc : ∀ᵐ s ∂P.base, ∃ z ∈ q, s ∈ U z := by
      filter_upwards [hcol] with s hs
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hq hs)
      obtain ⟨hzq, hzv⟩ := Set.mem_iUnion.mp hz
      exact ⟨z, hzq, hs, hzv⟩
    refine HasPrice.integral_bounds hC P.base F g hi hg.1 hp ht q U hm hc
      (fun z D => interpolationGap d D.envelope z.val)
      (fun z => interpolationGap d f z.val) ?_ ?_
    · intro z
      exact hf.gap_price hC hd (hpos z.property)
        (fun i => (hw z.val z.property i).le)
    · intro z s hs
      have hy : P.column s ∈ K := hs.1
      have hn : P.column s ∈ basisNeighborhood d t z.val := hs.2
      refine ⟨hf.gap_price hC hd (hpos hy) (fun i => (hw _ hy i).le), ?_⟩
      intro D
      exact ⟨interpolationGap_le hd D ht (x := z.val) (y := P.column s)
          (fun i => (hn i).1.le),
        interpolationGap_le hd D ht (x := P.column s) (y := z.val)
          (fun i => (hn i).2.le)⟩
  have he : B - C X = ∫ s, g s ∂P.base :=
    le_antisymm (le_of_double_scale (fun t ht h1 => (happrox t ht h1).1))
      (le_of_double_scale (fun t ht h1 => (happrox t ht h1).2))
  have hval : (∫ s, g s ∂P.base) = B - ∫ s, f (P.column s) ∂P.base := hg.2
  rw [hval] at he
  linarith only [he]

set_option maxHeartbeats 800000 in
/-- For a bounded presentation, choose a positive basis sufficiently
close to the coordinate basis that all columns in the containing box
have strictly positive coordinates in this basis. -/
theorem bounded_integral (hf : PricesColumns C j f) (hC : CostAxioms C)
    {X : Experiment.{u,v} ι} (P : Presentation X)
    (hbound : ∃ R : ℝ, ∀ᵐ s ∂P.base, ∀ i, |Real.log (P.column s i)| ≤ R) :
    C X = ∫ s, f (P.column s) ∂P.base := by
  obtain ⟨R, hR⟩ := hbound
  let m := Real.exp (-|R|)
  let b := Real.exp |R|
  have hm : 0 < m := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  let K := Set.Icc (fun _ : ι => m) (fun _ : ι => b)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ positiveOrthant ι := by
    intro x hx i
    exact hm.trans_le (hx.1 i)
  have hlo : m ≤ 1 := by
    have h := Real.exp_le_exp.mpr (neg_nonpos.mpr (abs_nonneg R))
    simpa only [Real.exp_zero] using h
  have hhi : 1 ≤ b := by
    have h := Real.exp_le_exp.mpr (abs_nonneg R)
    simpa only [Real.exp_zero] using h
  have hone : (1 : ι → ℝ) ∈ K := ⟨fun _ => hlo, fun _ => hhi⟩
  have hcol : ∀ᵐ s ∂P.base, P.column s ∈ K := by
    filter_upwards [hR] with s hs
    have hlog (i : ι) : |Real.log (P.column s i)| ≤ |R| :=
      (hs i).trans (le_abs_self R)
    constructor
    · intro i
      change Real.exp (-|R|) ≤ P.column s i
      calc
        _ ≤ Real.exp (Real.log (P.column s i)) :=
          Real.exp_le_exp.mpr (abs_le.mp (hlog i)).1
        _ = _ := Real.exp_log (P.pos s i)
    · intro i
      change P.column s i ≤ Real.exp |R|
      calc
        _ = Real.exp (Real.log (P.column s i)) := (Real.exp_log (P.pos s i)).symm
        _ ≤ _ := Real.exp_le_exp.mpr (abs_le.mp (hlog i)).2
  letI : IsFiniteMeasure P.base := by
    apply finite_base_of_integrable_const
    refine ((P.integrable j).mul_const (1 / m)).mono'
      measurable_const.aestronglyMeasurable ?_
    filter_upwards [hcol] with s hs
    change ‖(1 : ℝ)‖ ≤ P.column s j * (1 / m)
    rw [norm_one, ← mul_div_assoc, mul_one, le_div_iff₀ hm, one_mul]
    exact hs.1 j
  let M := ∑ _i : ι, b
  have hM : 0 < M + 1 := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun _ _ => hb.le)) zero_lt_one
  let d := m / (M + 1)
  have hd : 0 < d := div_pos hm hM
  have hw (x : ι → ℝ) (hx : x ∈ K) (i : ι) : 0 < basisWeight d x i := by
    have hs : (∑ k, x k) ≤ M := Finset.sum_le_sum fun k _ => hx.2 k
    have hs0 : 0 ≤ ∑ k, x k := Finset.sum_nonneg fun k _ => (hpos hx k).le
    have hsmall : (∑ k, x k) * d < m := by
      calc
        _ < (M + 1) * d := mul_lt_mul_of_pos_right (hs.trans_lt (lt_add_one M)) hd
        _ = m := by
          unfold d
          rw [mul_comm, div_mul_cancel₀ _ hM.ne']
    have hden : 1 ≤ 1 + (Fintype.card ι : ℝ) * d :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)
    have hle := mul_le_mul_of_nonneg_left (div_le_self hd.le hden) hs0
    unfold basisWeight
    exact sub_pos.mpr ((hle.trans_lt hsmall).trans_le (hx.1 i))
  exact hf.integral_on_compact hC P hK hpos hone hcol hd hw

end PricesColumns

/-- Every admissible cost on the full domain is a single nonnegative
linear combination of directed relative entropies. The coefficients are
shared by all experiments on the given state set. -/
theorem CostAxioms.kl_representation [Nonempty ι]
    {C : Experiment.{u,v} ι → ℝ} (hC : CostAxioms C) :
    ∃ β : ι → ι → ℝ, (∀ i k, i ≠ k → 0 ≤ β i k) ∧
      ∀ X : Experiment.{u,v} ι, C X = klCost β X := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨f, hf⟩ := hC.exists_column_integrand j
  refine ⟨klWeights f, hf.klWeights_nonneg hC, ?_⟩
  apply hC.kl_of_bounded (klWeights f)
  intro X hX
  obtain ⟨P, R, hR⟩ := hX
  exact (hf.bounded_integral hC P ⟨R, hR⟩).trans (hf.integral_formula hC P).2

/-- A global Lipschitz estimate for the distance using first moments.
There is no common moment bound on the experiment domain. -/
theorem CostAxioms.lipschitz_one [Nonempty ι]
    {C : Experiment.{u,v} ι → ℝ} (hC : CostAxioms C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ X Y, |C X - C Y| ≤ L * dN 1 X Y := by
  obtain ⟨β, hβ, hrep⟩ := hC.kl_representation
  refine ⟨betaMass β, betaMass_nonneg hβ, ?_⟩
  intro X Y
  rw [hrep X, hrep Y]
  exact klCost_lipschitz hβ 1 Nat.one_pos X Y

/-- A single finite Lipschitz constant works simultaneously for every
positive moment order on the full experiment domain. -/
theorem CostAxioms.all_positive_orders [Nonempty ι]
    {C : Experiment.{u,v} ι → ℝ} (hC : CostAxioms C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ N : ℕ, 0 < N →
      (∀ X Y, |C X - C Y| ≤ L * dN N X Y) ∧ UniformFor N C := by
  obtain ⟨β, hβ, hrep⟩ := hC.kl_representation
  refine ⟨betaMass β, betaMass_nonneg hβ, ?_⟩
  intro N hN
  refine ⟨?_, uniformFor_of_kl hβ hrep N hN⟩
  intro X Y
  rw [hrep X, hrep Y]
  exact klCost_lipschitz hβ N hN X Y

theorem CostAxioms.uniform_one [Nonempty ι]
    {C : Experiment.{u,v} ι → ℝ} (hC : CostAxioms C) : UniformFor 1 C := by
  obtain ⟨β, hβ, hrep⟩ := hC.kl_representation
  exact uniformFor_of_kl hβ hrep 1 Nat.one_pos

end

end FE001

/-- Automatic uniform continuity on the full domain of experiments.
The question is attributed to Luciano Pomatto, Philipp Strack and Omer
Tamuz, The Cost of Information, appendix discussion of Theorem 5. -/
theorem resolution {ι : Type*} [Fintype ι] [Nonempty ι]
    (C : FE001.Experiment ι → ℝ) (hC : FE001.CostAxioms C) :
    ∃ N : ℕ, 0 < N ∧ FE001.UniformFor N C :=
  ⟨1, Nat.one_pos, hC.uniform_one⟩

#print axioms resolution


