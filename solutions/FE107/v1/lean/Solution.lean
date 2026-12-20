
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

noncomputable section
open Classical
open scoped BigOperators

namespace Persuasion

/-- A finite probability law. Zero-probability outcomes are permitted. -/
structure Law (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

def flag (p : Prop) : ℝ := if p then 1 else 0

theorem flag_yes {p : Prop} (h : p) : flag p = 1 := by simp [flag, h]

theorem flag_no {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag, h]

theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by
  unfold flag
  split <;> simp

theorem flag_le_one (p : Prop) : flag p ≤ 1 := by
  unfold flag
  split <;> simp

variable {X : Type*} {M : Type*} [Fintype X] [Fintype M]

namespace Law

def avg (μ : Law X) (h : X → ℝ) : ℝ := ∑ x, μ.mass x * h x

def prob (μ : Law X) (p : X → Prop) : ℝ := μ.avg (fun x => flag (p x))

theorem avg_const (μ : Law X) (c : ℝ) : μ.avg (fun _ => c) = c := by
  unfold avg
  rw [← Finset.sum_mul, μ.total, one_mul]

theorem avg_add (μ : Law X) (a b : X → ℝ) :
    μ.avg (fun x => a x + b x) = μ.avg a + μ.avg b := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (μ : Law X) (a b : X → ℝ) :
    μ.avg (fun x => a x - b x) = μ.avg a - μ.avg b := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_const_mul (μ : Law X) (c : ℝ) (a : X → ℝ) :
    μ.avg (fun x => c * a x) = c * μ.avg a := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => mul_left_comm _ _ _)

theorem avg_mul_const (μ : Law X) (a : X → ℝ) (c : ℝ) :
    μ.avg (fun x => a x * c) = μ.avg a * c := by
  unfold avg
  rw [Finset.sum_mul]
  simp only [mul_assoc]

theorem avg_sum (μ : Law X) (v : X → M → ℝ) :
    μ.avg (fun x => ∑ m, v x m) = ∑ m, μ.avg (fun x => v x m) := by
  unfold avg
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_mono (μ : Law X) {a b : X → ℝ} (h : ∀ x, a x ≤ b x) :
    μ.avg a ≤ μ.avg b := by
  unfold avg
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))

theorem avg_nonneg (μ : Law X) {a : X → ℝ} (h : ∀ x, 0 ≤ a x) :
    0 ≤ μ.avg a := by
  unfold avg
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (h x))

theorem prob_nonneg (μ : Law X) (p : X → Prop) : 0 ≤ μ.prob p :=
  μ.avg_nonneg (fun x => flag_nonneg (p x))

theorem prob_le_one (μ : Law X) (p : X → Prop) : μ.prob p ≤ 1 := by
  calc
    μ.prob p ≤ μ.avg (fun _ => 1) := μ.avg_mono (fun x => flag_le_one (p x))
    _ = 1 := μ.avg_const 1

theorem prob_mono (μ : Law X) {p r : X → Prop} (h : ∀ x, p x → r x) :
    μ.prob p ≤ μ.prob r := by
  apply μ.avg_mono
  intro x
  by_cases hx : p x
  · rw [flag_yes hx, flag_yes (h x hx)]
  · rw [flag_no hx]
    exact flag_nonneg _

/-- Equality in an expectation comparison forces equality on every positive atom. -/
theorem eq_on_support (μ : Law X) {a b : X → ℝ} (h : ∀ x, a x ≤ b x)
    (he : μ.avg b ≤ μ.avg a) (x : X) (hx : 0 < μ.mass x) : a x = b x := by
  by_contra hn
  have hlt : μ.avg a < μ.avg b := by
    unfold avg
    apply Finset.sum_lt_sum
    · exact fun y _ => mul_le_mul_of_nonneg_left (h y) (μ.nonneg y)
    · exact ⟨x, Finset.mem_univ x, mul_lt_mul_of_pos_left (lt_of_le_of_ne (h x) hn) hx⟩
  exact (not_lt_of_ge he) hlt

end Law

/-- A stochastic signal conditional on the realized state. -/
abbrev Kernel (S : Type*) (T : Type*) [Fintype T] := S → Law T

/-- `weak = true` means that the receiver accepts at indifference. -/
def willing (weak : Bool) (v : ℝ) : Prop :=
  if weak = true then 0 ≤ v else 0 < v

theorem willing_scale (weak : Bool) {c : ℝ} (hc : 0 < c) (v : ℝ) :
    willing weak (c * v) ↔ willing weak v := by
  cases weak
  · change 0 < c * v ↔ 0 < v
    constructor
    · intro h
      by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hn))) h
    · exact mul_pos hc
  · change 0 ≤ c * v ↔ 0 ≤ v
    constructor
    · intro h
      by_contra hn
      exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hc (lt_of_not_ge hn))
    · exact mul_nonneg hc.le

def messageMass (μ : Law X) (K : Kernel X M) (m : M) : ℝ :=
  μ.avg (fun x => (K x).mass m)

/-- Unnormalized posterior expectation of the realized payoff difference. -/
def payoffWeight (μ : Law X) (K : Kernel X M) (f : X → ℝ) (m : M) : ℝ :=
  μ.avg (fun x => (K x).mass m * f x)

def accepted (μ : Law X) (K : Kernel X M) (f : X → ℝ) (weak : Bool) (m : M) : Prop :=
  willing weak (payoffWeight μ K f m)

theorem accepted_iff_posterior (μ : Law X) (K : Kernel X M) (f : X → ℝ)
    (weak : Bool) (m : M) (hm : 0 < messageMass μ K m) :
    accepted μ K f weak m ↔ willing weak (payoffWeight μ K f m / messageMass μ K m) := by
  cases weak
  · change 0 < payoffWeight μ K f m ↔ 0 < payoffWeight μ K f m / messageMass μ K m
    rw [lt_div_iff₀ hm, zero_mul]
  · change 0 ≤ payoffWeight μ K f m ↔ 0 ≤ payoffWeight μ K f m / messageMass μ K m
    rw [le_div_iff₀ hm, zero_mul]

def success (μ : Law X) (K : Kernel X M) (f : X → ℝ) (weak : Bool) : ℝ :=
  ∑ m, messageMass μ K m * flag (accepted μ K f weak m)

def jointRule (μ : Law X) (K : Kernel X M) (f : X → ℝ) (weak : Bool) (x : X) : ℝ :=
  (K x).prob (accepted μ K f weak)

theorem avg_jointRule_mul (μ : Law X) (K : Kernel X M) (f : X → ℝ)
    (weak : Bool) (h : X → ℝ) :
    μ.avg (fun x => jointRule μ K f weak x * h x) =
      ∑ m, payoffWeight μ K h m * flag (accepted μ K f weak m) := by
  change μ.avg (fun x => (∑ m, (K x).mass m * flag (accepted μ K f weak m)) * h x) = _
  simp only [Finset.sum_mul]
  rw [μ.avg_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  unfold payoffWeight
  rw [← μ.avg_mul_const]
  apply congrArg μ.avg
  funext x
  exact mul_right_comm _ _ _

theorem avg_jointRule (μ : Law X) (K : Kernel X M) (f : X → ℝ) (weak : Bool) :
    μ.avg (jointRule μ K f weak) = success μ K f weak := by
  simpa only [payoffWeight, messageMass, success, mul_one] using
    avg_jointRule_mul μ K f weak (fun _ => 1)

structure Certificate (μ : Law X) (f g : X → ℝ) (weak : Bool) : Prop where
  lower : ∀ x, 0 ≤ g x
  upper : ∀ x, g x ≤ 1
  obedient : 0 ≤ μ.avg (fun x => g x * f x)
  strict_obedience : weak = false → 0 < μ.avg g → 0 < μ.avg (fun x => g x * f x)

theorem exists_positive_term {a : M → ℝ} (hs : 0 < ∑ m, a m) :
    ∃ m, 0 < a m := by
  by_contra hn
  have hu : (∑ m, a m) ≤ 0 := by
    apply Finset.sum_nonpos
    intro m _
    exact le_of_not_gt (fun hm => hn ⟨m, hm⟩)
  exact (not_lt_of_ge hu) hs

/-- The incentive certificate follows from the receiver's decisions at all messages. -/
theorem jointRule_certificate (μ : Law X) (K : Kernel X M) (f : X → ℝ) (weak : Bool) :
    Certificate μ f (jointRule μ K f weak) weak := by
  have hnon (m : M) : 0 ≤ payoffWeight μ K f m * flag (accepted μ K f weak m) := by
    by_cases ha : accepted μ K f weak m
    · rw [flag_yes ha, mul_one]
      unfold accepted willing at ha
      split at ha
      · exact ha
      · exact ha.le
    · rw [flag_no ha, mul_zero]
  refine ⟨fun x => (K x).prob_nonneg _, fun x => (K x).prob_le_one _, ?_, ?_⟩
  · rw [avg_jointRule_mul]
    exact Finset.sum_nonneg (fun m _ => hnon m)
  · intro hw hs
    rw [avg_jointRule] at hs
    unfold success at hs
    obtain ⟨m, hpos⟩ := exists_positive_term hs
    rw [avg_jointRule_mul]
    apply Finset.sum_pos' (fun j _ => hnon j)
    refine ⟨m, Finset.mem_univ m, ?_⟩
    by_cases ha : accepted μ K f weak m
    · rw [flag_yes ha, mul_one]
      simpa [accepted, willing, hw] using ha
    · rw [flag_no ha, mul_zero] at hpos
      exact (lt_irrefl _ hpos).elim

def reveal (S : Type*) [Fintype S] : Kernel S S := fun x =>
  { mass := fun y => if x = y then 1 else 0
    nonneg := by intro y; split <;> simp
    total := by simp }

theorem success_reveal (μ : Law X) (f : X → ℝ) (weak : Bool) :
    success μ (reveal X) f weak = μ.prob (fun x => willing weak (f x)) := by
  have hm (m : X) : messageMass μ (reveal X) m = μ.mass m := by
    simp [messageMass, Law.avg, reveal, mul_ite]
  have hp (m : X) : payoffWeight μ (reveal X) f m = μ.mass m * f m := by
    simp [payoffWeight, Law.avg, reveal, ite_mul, mul_ite]
  unfold success Law.prob Law.avg
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [hm x, accepted, hp x]
  rcases (μ.nonneg x).eq_or_lt with hz | hx
  · simp [← hz]
  · rw [propext (willing_scale weak hx (f x))]

def upside (f : X → ℝ) (x : X) : ℝ := max (f x) 0

namespace Certificate

variable {μ : Law X} {f g : X → ℝ} {weak : Bool}

theorem weighted_le_upside (c : Certificate μ f g weak) (x : X) :
    g x * f x ≤ upside f x := by
  by_cases h : 0 ≤ f x
  · exact (mul_le_of_le_one_left h (c.upper x)).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos (c.lower x) (lt_of_not_ge h).le).trans
      (le_max_right _ _)

/-- With zero expected upside a positive certificate requires acceptance at ties. -/
theorem no_upside (c : Certificate μ f g weak) (hm : 0 < μ.avg g)
    (hp : μ.avg (upside f) = 0) :
    weak = true ∧ μ.avg g ≤ μ.prob (fun x => 0 ≤ f x) := by
  have hle := μ.avg_mono c.weighted_le_upside
  rw [hp] at hle
  refine ⟨?_, ?_⟩
  · cases weak
    · exact ((not_lt_of_ge hle) (c.strict_obedience rfl hm)).elim
    · rfl
  · unfold Law.prob Law.avg
    refine Finset.sum_le_sum ?_
    intro x _
    change μ.mass x * g x ≤ μ.mass x * flag (0 ≤ f x)
    by_cases hx : 0 ≤ f x
    · rw [flag_yes hx]
      exact mul_le_mul_of_nonneg_left (c.upper x) (μ.nonneg x)
    · rw [flag_no hx, mul_zero]
      rcases (μ.nonneg x).eq_or_lt with hz | hpos
      · rw [← hz, zero_mul]
      · have he := μ.eq_on_support c.weighted_le_upside (hp.le.trans c.obedient) x hpos
        change g x * f x = max (f x) 0 at he
        rw [max_eq_right (lt_of_not_ge hx).le] at he
        have hg := (mul_eq_zero.mp he).resolve_right (ne_of_lt (lt_of_not_ge hx))
        rw [hg, mul_zero]

/-- The negative payoff budget bounds the accepted mass below a threshold. -/
theorem good_mass (c : Certificate μ f g weak) {d t : ℝ} (hd : 0 < d)
    (ht : 2 * t < μ.avg g) (hbudget : μ.avg (upside f) ≤ d * t) :
    t < μ.prob (fun x => -d ≤ f x) := by
  have hpoint : ∀ x, g x * f x + d * g x ≤ upside f x + d * flag (-d ≤ f x) := by
    intro x
    by_cases hx : -d ≤ f x
    · rw [flag_yes hx]
      exact add_le_add (c.weighted_le_upside x)
        (mul_le_mul_of_nonneg_left (c.upper x) hd.le)
    · rw [flag_no hx, mul_zero, add_zero]
      have hneg := mul_le_mul_of_nonneg_left (lt_of_not_ge hx).le (c.lower x)
      have hpos : 0 ≤ upside f x := le_max_right _ _
      linarith only [hneg, hpos]
  have hi := μ.avg_mono hpoint
  rw [μ.avg_add, μ.avg_add, μ.avg_const_mul d g,
    μ.avg_const_mul d (fun x => flag (-d ≤ f x))] at hi
  unfold Law.prob
  by_contra hn
  have hlo := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hd.le
  linarith only [hi, hlo, hbudget, c.obedient, mul_lt_mul_of_pos_left ht hd]

end Certificate

theorem reveal_of_no_upside (μ : Law X) (K : Kernel X M) (f : X → ℝ) (weak : Bool)
    (hs : 0 < success μ K f weak) (hp : μ.avg (upside f) = 0) :
    weak = true ∧ success μ K f weak ≤ success μ (reveal X) f weak := by
  rw [← avg_jointRule μ K f weak] at hs ⊢
  obtain ⟨hw, hr⟩ := (jointRule_certificate μ K f weak).no_upside hs hp
  refine ⟨hw, ?_⟩
  rw [success_reveal, hw]
  simpa [willing, hw] using hr

/-- The threshold is expressed in original payoff units, so no scaling of the
receiver's cutoff is required. -/
theorem common_region (μ : Law X) (K : Kernel X M) (f : X → ℝ) (weak : Bool)
    {q : ℝ} (hq : 0 < q) (hs : q / 2 < success μ K f weak)
    (hp : 0 < μ.avg (upside f)) :
    q / 4 < μ.prob (fun x => -(μ.avg (upside f) / (q / 4)) ≤ f x) := by
  have ht : 0 < q / 4 := by linarith
  apply (jointRule_certificate μ K f weak).good_mass (div_pos hp ht)
  · rw [avg_jointRule]
    linarith
  · exact (div_mul_cancel₀ _ ht.ne').ge

end Persuasion
end


noncomputable section
open Classical
open scoped BigOperators

namespace Persuasion

variable {X : Type*} {Y : Type*} [Fintype X] [Fintype Y]

theorem flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · rw [flag_yes hp, flag_yes (h hp)]
  · rw [flag_no hp]
    exact flag_nonneg q

theorem flag_mul (p q : Prop) : flag p * flag q = flag (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [flag, hp, hq]

namespace Law

theorem mass_ext {μ ν : Law X} (h : ∀ x, μ.mass x = ν.mass x) : μ = ν := by
  cases μ with
  | mk a ha ta =>
    cases ν with
    | mk b hb tb =>
      have hab : a = b := funext h
      subst b
      rfl

theorem exists_mass_pos (μ : Law X) : ∃ x, 0 < μ.mass x := by
  apply exists_positive_term
  rw [μ.total]
  exact zero_lt_one

theorem avg_comm (μ : Law X) (ν : Law Y) (f : X → Y → ℝ) :
    μ.avg (fun x => ν.avg (fun y => f x y)) =
      ν.avg (fun y => μ.avg (fun x => f x y)) := by
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro y _
  exact Finset.sum_congr rfl (fun x _ => mul_left_comm _ _ _)

/-- Average a symmetric comparison on two independent draws. -/
theorem symmetric_bound (μ : Law X) (r a b : X → ℝ)
    (h : ∀ x y, r y * a x + r x * a y ≤ b y + b x) :
    μ.avg r * μ.avg a ≤ μ.avg b := by
  have row (x : X) : μ.avg r * a x + r x * μ.avg a ≤ μ.avg b + b x := by
    have hh := μ.avg_mono (h x)
    rw [μ.avg_add, μ.avg_add, μ.avg_mul_const, μ.avg_const_mul, μ.avg_const] at hh
    exact hh
  have hh := μ.avg_mono row
  rw [μ.avg_add, μ.avg_add, μ.avg_const_mul, μ.avg_mul_const, μ.avg_const] at hh
  linarith only [hh]

theorem chain_association [LinearOrder X] (μ : Law X) (f g : X → ℝ)
    (hf : Monotone f) (hg : Monotone g) :
    μ.avg f * μ.avg g ≤ μ.avg (fun x => f x * g x) := by
  apply μ.symmetric_bound f g (fun x => f x * g x)
  intro x y
  rcases le_total x y with hxy | hyx
  · have hh := mul_nonneg (sub_nonneg.mpr (hf hxy)) (sub_nonneg.mpr (hg hxy))
    linarith only [hh]
  · have hh := mul_nonneg (sub_nonneg.mpr (hf hyx)) (sub_nonneg.mpr (hg hyx))
    linarith only [hh]

/-- A triangular array of inequalities suffices to bound the product of
means. The second function need not be monotone or nonnegative. -/
theorem ordered_cross [LinearOrder X] (μ : Law X) (r a b : X → ℝ)
    (hr : Monotone r) (hn : ∀ x, 0 ≤ r x)
    (h : ∀ x y, x ≤ y → r y * a x ≤ b y) :
    μ.avg r * μ.avg a ≤ μ.avg b := by
  have aux (x y : X) (hxy : x ≤ y) :
      r y * a x + r x * a y ≤ b y + b x := by
    rcases le_total (a x) (a y) with ha | ha
    · have hc := mul_nonneg (sub_nonneg.mpr (hr hxy)) (sub_nonneg.mpr ha)
      linarith only [hc, h x x le_rfl, h y y le_rfl]
    · exact add_le_add (h x y hxy)
        ((mul_le_mul_of_nonneg_left ha (hn x)).trans (h x x le_rfl))
  apply μ.symmetric_bound r a b
  intro x y
  rcases le_total x y with hxy | hyx
  · exact aux x y hxy
  · linarith only [aux y x hyx]

end Law

/-- Least-upper-bound formulation over all finite joint message alphabets. -/
def FiniteJointValue (μ : Law X) (f : X → ℝ) (weak : Bool) (J : ℝ) : Prop :=
  (∀ (T : Type) [Fintype T] (K : Kernel X T), success μ K f weak ≤ J) ∧
  ∀ b : ℝ, (∀ (T : Type) [Fintype T] (K : Kernel X T),
    success μ K f weak ≤ b) → J ≤ b

theorem certificate_of_finite_value (μ : Law X) (f : X → ℝ) (weak : Bool)
    {q J : ℝ} (hv : FiniteJointValue μ f weak J) (hq : 0 < q) (hJ : q ≤ J) :
    ∃ g : X → ℝ, Certificate μ f g weak ∧ q / 2 < μ.avg g := by
  by_contra hn
  have hu : J ≤ q / 2 := by
    apply hv.2
    intro T _ K
    apply le_of_not_gt
    intro hs
    apply hn
    refine ⟨jointRule μ K f weak, jointRule_certificate μ K f weak, ?_⟩
    rw [avg_jointRule]
    exact hs
  linarith

def tail (μ : Law X) (f : X → ℝ) (v : ℝ) : ℝ :=
  μ.prob (fun x => v < f x)

def baseMass (μ : Law X) (f : X → ℝ) (d : ℝ) : ℝ :=
  μ.prob (fun x => -d ≤ f x)

theorem tail_nonneg (μ : Law X) (f : X → ℝ) (v : ℝ) : 0 ≤ tail μ f v :=
  μ.prob_nonneg _

theorem tail_antitone (μ : Law X) (f : X → ℝ) : Antitone (tail μ f) := by
  intro v w hvw
  exact μ.prob_mono (fun x hx => lt_of_le_of_lt hvw hx)

theorem baseMass_nonneg (μ : Law X) (f : X → ℝ) (d : ℝ) : 0 ≤ baseMass μ f d :=
  μ.prob_nonneg _

theorem baseMass_le_one (μ : Law X) (f : X → ℝ) (d : ℝ) : baseMass μ f d ≤ 1 :=
  μ.prob_le_one _

section Products

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]
variable {B : I → Type*} [∀ i, Fintype (B i)]

/-- Independent sources with possibly different finite domains and laws. -/
def prior (μ : ∀ i, Law (A i)) : Law (∀ i, A i) where
  mass x := ∏ i, (μ i).mass (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (μ i).nonneg (x i))
  total := by
    calc
      (∑ x : (∀ i, A i), ∏ i, (μ i).mass (x i)) =
          ∏ i, ∑ z, (μ i).mass z := (Fintype.prod_sum (fun i => (μ i).mass)).symm
      _ = 1 := by simp [Law.total]

theorem avg_product (μ : ∀ i, Law (A i)) (h : ∀ i, A i → ℝ) :
    (prior μ).avg (fun x => ∏ i, h i (x i)) = ∏ i, (μ i).avg (h i) := by
  change (∑ x : (∀ i, A i), (∏ i, (μ i).mass (x i)) * ∏ i, h i (x i)) = _
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (z : A i) => (μ i).mass z * h i z)).symm

/-- Each local kernel sees only its own coordinate. Randomization is independent. -/
def productPolicy (K : ∀ i, Kernel (A i) (B i)) : Kernel (∀ i, A i) (∀ i, B i) :=
  fun x => prior (fun i => K i (x i))

theorem product_messageMass (μ : ∀ i, Law (A i)) (K : ∀ i, Kernel (A i) (B i))
    (m : ∀ i, B i) :
    messageMass (prior μ) (productPolicy K) m = ∏ i, messageMass (μ i) (K i) (m i) :=
  avg_product μ (fun i z => (K i z).mass (m i))

theorem product_reveal : productPolicy (fun i => reveal (A i)) = reveal (∀ i, A i) := by
  funext x
  apply Law.mass_ext
  intro y
  by_cases h : x = y
  · subst y
    simp [productPolicy, prior, reveal]
  · have hn : ∃ i, x i ≠ y i := by
      by_contra hc
      apply h
      funext i
      by_contra hi
      exact hc ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hn
    have hz : (reveal (A i) (x i)).mass (y i) = 0 := by simp [reveal, hi]
    have hp : (∏ j, (reveal (A j) (x j)).mass (y j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    change (∏ j, (reveal (A j) (x j)).mass (y j)) = _
    rw [hp]
    simp [reveal, h]

/-- The initial reduction uses a genuine product policy in the zero-upside case. -/
theorem finite_initial_reduction (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ)
    (weak : Bool) {q J : ℝ} (hv : FiniteJointValue (prior μ) f weak J)
    (hq : 0 < q) (hJ : q ≤ J) :
    q / 2 < success (prior μ) (productPolicy (fun i => reveal (A i))) f weak ∨
    (0 < (prior μ).avg (upside f) ∧
      q / 4 < baseMass (prior μ) f ((prior μ).avg (upside f) / (q / 4))) := by
  obtain ⟨g, hc, hg⟩ := certificate_of_finite_value (prior μ) f weak hv hq hJ
  have hn : 0 ≤ (prior μ).avg (upside f) :=
    (prior μ).avg_nonneg (fun x => le_max_right (f x) 0)
  rcases hn.eq_or_lt with hz | hp
  · left
    obtain ⟨hw, hle⟩ := hc.no_upside (by linarith) hz.symm
    rw [product_reveal, success_reveal, hw]
    simpa [willing] using hg.trans_le hle
  · right
    refine ⟨hp, ?_⟩
    have ht : 0 < q / 4 := by linarith
    apply hc.good_mass (div_pos hp ht)
    · linarith
    · exact (div_mul_cancel₀ _ ht.ne').ge

/-- Fix one input of a function while keeping the full product as its domain. -/
def pin (i : I) (z : A i) (f : (∀ j, A j) → ℝ) (x : ∀ j, A j) : ℝ :=
  f (Function.update x i z)

def smooth (μ : ∀ i, Law (A i)) (i : I) (f : (∀ j, A j) → ℝ)
    (x : ∀ j, A j) : ℝ :=
  (μ i).avg (fun z => pin i z f x)

def swapCoord (i : I) (p : (∀ j, A j) × A i) : (∀ j, A j) × A i :=
  (Function.update p.1 i p.2, p.1 i)

theorem swapCoord_twice (i : I) (p : (∀ j, A j) × A i) :
    swapCoord i (swapCoord i p) = p := by
  rcases p with ⟨x, z⟩
  apply Prod.ext
  · change Function.update (Function.update x i z) i (x i) = x
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hj]
  · change Function.update x i z i = z
    simp

def swapCoordEquiv (i : I) : ((∀ j, A j) × A i) ≃ ((∀ j, A j) × A i) where
  toFun := swapCoord i
  invFun := swapCoord i
  left_inv := swapCoord_twice i
  right_inv := swapCoord_twice i

theorem mass_swap (μ : ∀ i, Law (A i)) (i : I) (x : ∀ j, A j) (z : A i) :
    (prior μ).mass x * (μ i).mass z =
      (prior μ).mass (Function.update x i z) * (μ i).mass (x i) := by
  have splitMass (u : ∀ j, A j) :
      (prior μ).mass u = (∏ j ∈ Finset.univ.erase i, (μ j).mass (u j)) *
        (μ i).mass (u i) :=
    (Finset.prod_erase_mul _ (fun j => (μ j).mass (u j)) (Finset.mem_univ i)).symm
  have he : (∏ j ∈ Finset.univ.erase i, (μ j).mass (Function.update x i z j)) =
      ∏ j ∈ Finset.univ.erase i, (μ j).mass (x j) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [splitMass x, splitMass (Function.update x i z), he, Function.update_self]
  exact mul_right_comm _ _ _

/-- Replacing one coordinate by a fresh independent draw preserves the law. -/
theorem avg_smooth (μ : ∀ i, Law (A i)) (i : I) (f : (∀ j, A j) → ℝ) :
    (prior μ).avg (smooth μ i f) = (prior μ).avg f := by
  let W : ((∀ j, A j) × A i) → ℝ := fun p => (prior μ).mass p.1 * (μ i).mass p.2
  calc
    (prior μ).avg (smooth μ i f) =
        ∑ p : ((∀ j, A j) × A i), W p * f (swapCoord i p).1 := by
      rw [Fintype.sum_prod_type]
      simp only [W, swapCoord, Law.avg, smooth, pin, Finset.mul_sum, mul_assoc]
    _ = ∑ p : ((∀ j, A j) × A i), W p * f p.1 := by
      apply Fintype.sum_equiv (swapCoordEquiv (A := A) i)
      rintro ⟨x, z⟩
      exact congrArg (fun w => w * f (Function.update x i z)) (mass_swap μ i x z)
    _ = (prior μ).avg f := by
      rw [Fintype.sum_prod_type]
      unfold Law.avg
      refine Finset.sum_congr rfl ?_
      intro x _
      change (∑ z, (prior μ).mass x * (μ i).mass z * f x) = (prior μ).mass x * f x
      rw [← Finset.sum_mul, ← Finset.mul_sum, (μ i).total, mul_one]

theorem avg_pin (μ : ∀ i, Law (A i)) (i : I) (f : (∀ j, A j) → ℝ) :
    (μ i).avg (fun z => (prior μ).avg (pin i z f)) = (prior μ).avg f := by
  calc
    _ = (prior μ).avg (smooth μ i f) :=
      (μ i).avg_comm (prior μ) (fun z x => pin i z f x)
    _ = _ := avg_smooth μ i f

theorem avg_pin_tail (μ : ∀ i, Law (A i)) (i : I) (f : (∀ j, A j) → ℝ) (v : ℝ) :
    (μ i).avg (fun z => tail (prior μ) (pin i z f) v) = tail (prior μ) f v :=
  avg_pin μ i (fun x => flag (v < f x))

theorem avg_pin_base (μ : ∀ i, Law (A i)) (i : I) (f : (∀ j, A j) → ℝ) (d : ℝ) :
    (μ i).avg (fun z => baseMass (prior μ) (pin i z f) d) = baseMass (prior μ) f d :=
  avg_pin μ i (fun x => flag (-d ≤ f x))

/-- Coordinates outside `s` have no effect. -/
def Reads (s : Finset I) (f : (∀ i, A i) → ℝ) : Prop :=
  ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y

theorem reads_all (f : (∀ i, A i) → ℝ) : Reads Finset.univ f := by
  intro x y h
  exact congrArg f (funext (fun j => h j (Finset.mem_univ j)))

theorem Reads.pinned {s : Finset I} {i : I} {f : (∀ j, A j) → ℝ}
    (hf : Reads (insert i s) f) (z : A i) : Reads s (pin i z f) := by
  intro x y hxy
  apply hf
  intro j hj
  by_cases he : j = i
  · subst j
    simp
  · rw [Function.update_of_ne he, Function.update_of_ne he]
    exact hxy j ((Finset.mem_insert.mp hj).resolve_left he)

theorem Reads.smoothed {s : Finset I} {i : I} {f : (∀ j, A j) → ℝ}
    (hf : Reads (insert i s) f) (μ : ∀ j, Law (A j)) : Reads s (smooth μ i f) := by
  intro x y hxy
  unfold smooth
  apply congrArg (μ i).avg
  funext z
  exact hf.pinned z x y hxy

section TensorAssociation

variable [∀ i, Preorder (A i)]

theorem replace_le {i : I} {x y : ∀ j, A j} {a b : A i}
    (hxy : x ≤ y) (hab : a ≤ b) :
    Function.update x i a ≤ Function.update y i b := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self] using hab
  · simpa only [Function.update_of_ne hj] using hxy j

theorem monotone_pin (i : I) (z : A i) {f : (∀ j, A j) → ℝ} (hf : Monotone f) :
    Monotone (pin i z f) := by
  intro x y hxy
  exact hf (replace_le (i := i) hxy (le_refl z))

theorem monotone_smooth (μ : ∀ i, Law (A i)) (i : I)
    {f : (∀ j, A j) → ℝ} (hf : Monotone f) : Monotone (smooth μ i f) := by
  intro x y hxy
  exact (μ i).avg_mono (fun z => monotone_pin i z hf hxy)

theorem association_with_aux (μ : ∀ i, Law (A i))
    (ha : ∀ i, ∀ u w : A i → ℝ, Monotone u → Monotone w →
      (μ i).avg u * (μ i).avg w ≤ (μ i).avg (fun z => u z * w z))
    (s : Finset I) (f g : (∀ j, A j) → ℝ) (hf : Monotone f) (hg : Monotone g)
    (df : Reads s f) (dg : Reads s g) :
    (prior μ).avg f * (prior μ).avg g ≤ (prior μ).avg (fun x => f x * g x) := by
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    obtain ⟨x, _⟩ := (prior μ).exists_mass_pos
    have ef : f = fun _ => f x := funext (fun y => df y x (by simp))
    have eg : g = fun _ => g x := funext (fun y => dg y x (by simp))
    rw [ef, eg]
    simp only [Law.avg_const, le_refl]
  | @insert i s _ ih =>
    calc
      (prior μ).avg f * (prior μ).avg g =
          (prior μ).avg (smooth μ i f) * (prior μ).avg (smooth μ i g) := by
        rw [avg_smooth, avg_smooth]
      _ ≤ (prior μ).avg (fun x => smooth μ i f x * smooth μ i g x) :=
        ih (smooth μ i f) (smooth μ i g) (monotone_smooth μ i hf)
          (monotone_smooth μ i hg) (df.smoothed μ) (dg.smoothed μ)
      _ ≤ (prior μ).avg (smooth μ i (fun x => f x * g x)) := by
        apply Law.avg_mono
        intro x
        exact ha i (fun z => pin i z f x) (fun z => pin i z g x)
          (fun _ _ hz => hf (replace_le (i := i) (le_refl x) hz))
          (fun _ _ hz => hg (replace_le (i := i) (le_refl x) hz))
      _ = _ := avg_smooth μ i _

end TensorAssociation

variable [∀ i, LinearOrder (A i)]

theorem association_aux (μ : ∀ i, Law (A i)) (s : Finset I)
    (f g : (∀ j, A j) → ℝ) (hf : Monotone f) (hg : Monotone g)
    (df : Reads s f) (dg : Reads s g) :
    (prior μ).avg f * (prior μ).avg g ≤ (prior μ).avg (fun x => f x * g x) :=
  association_with_aux μ (fun i u w hu hw => (μ i).chain_association u w hu hw)
    s f g hf hg df dg

/-- Positive association for arbitrary independent finite ordered sources. -/
theorem association (μ : ∀ i, Law (A i)) (f g : (∀ j, A j) → ℝ)
    (hf : Monotone f) (hg : Monotone g) :
    (prior μ).avg f * (prior μ).avg g ≤ (prior μ).avg (fun x => f x * g x) :=
  association_aux μ Finset.univ f g hf hg (reads_all f) (reads_all g)

theorem event_association (μ : ∀ i, Law (A i)) (p q : (∀ j, A j) → Prop)
    (hp : ∀ x y, x ≤ y → p x → p y) (hq : ∀ x y, x ≤ y → q x → q y) :
    (prior μ).prob p * (prior μ).prob q ≤ (prior μ).prob (fun x => p x ∧ q x) := by
  have h₁ : Monotone (fun x => flag (p x)) := by
    intro x y hxy
    exact flag_mono (hp x y hxy)
  have h₂ : Monotone (fun x => flag (q x)) := by
    intro x y hxy
    exact flag_mono (hq x y hxy)
  simpa only [Law.prob, flag_mul] using
    association μ (fun x => flag (p x)) (fun x => flag (q x)) h₁ h₂

/-- Submodularity of the realized payoff difference on the product order. -/
def Diminishing (f : (∀ i, A i) → ℝ) : Prop :=
  ∀ x y, f (fun j => min (x j) (y j)) + f (fun j => max (x j) (y j)) ≤ f x + f y

/-- The gain from moving from the first payoff to the second decreases
when the remaining coordinates rise. -/
def DecreasingGap (f g : (∀ i, A i) → ℝ) : Prop :=
  ∀ x y, x ≤ y → f x + g y ≤ g x + f y

theorem Diminishing.pinned {f : (∀ i, A i) → ℝ} (hf : Diminishing f)
    (i : I) (z : A i) : Diminishing (pin i z f) := by
  intro x y
  have hmin : (fun j => min (Function.update x i z j) (Function.update y i z j)) =
      Function.update (fun j => min (x j) (y j)) i z := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hj]
  have hmax : (fun j => max (Function.update x i z j) (Function.update y i z j)) =
      Function.update (fun j => max (x j) (y j)) i z := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hj]
  have hh := hf (Function.update x i z) (Function.update y i z)
  rw [hmin, hmax] at hh
  exact hh

theorem DecreasingGap.pinned {f g : (∀ i, A i) → ℝ}
    (hfg : DecreasingGap f g) (hg : Diminishing g)
    {i : I} {a b : A i} (hab : a ≤ b) : DecreasingGap (pin i a f) (pin i b g) := by
  intro x y hxy
  have h₁ := hfg (Function.update x i a) (Function.update y i a)
    (replace_le (i := i) hxy (le_refl a))
  have h₂ := hg (Function.update x i b) (Function.update y i a)
  have hmin : (fun j => min (Function.update x i b j) (Function.update y i a j)) =
      Function.update x i a := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [min_eq_right hab]
    · simp only [Function.update_of_ne hj, min_eq_left (hxy j)]
  have hmax : (fun j => max (Function.update x i b j) (Function.update y i a j)) =
      Function.update y i b := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [max_eq_left hab]
    · simp only [Function.update_of_ne hj, max_eq_right (hxy j)]
  rw [hmin, hmax] at h₂
  unfold pin
  linarith only [h₁, h₂]

/-- The stopping case of the grid estimate. Taking the upward closure of
the exceptional event allows the use of association without a coupling. -/
theorem split_high (μ : ∀ i, Law (A i)) (f g : (∀ i, A i) → ℝ)
    (hg : Monotone g) (hgap : DecreasingGap f g) (v d : ℝ) :
    tail (prior μ) g (2 * v + d) * baseMass (prior μ) f d ≤
      tail (prior μ) g (2 * v + d) * tail (prior μ) g v + tail (prior μ) f v := by
  let u : (∀ j, A j) → Prop := fun y => ∃ x, x ≤ y ∧ -d ≤ f x ∧ g x ≤ v
  let a : (∀ j, A j) → Prop := fun y => 2 * v + d < g y
  have hau : (prior μ).prob a * (prior μ).prob u ≤
      (prior μ).prob (fun x => a x ∧ u x) := by
    apply event_association
    · intro x y hxy hx
      exact lt_of_lt_of_le hx (hg hxy)
    · intro x y hxy hx
      obtain ⟨z, hz, hfz, hgz⟩ := hx
      exact ⟨z, hz.trans hxy, hfz, hgz⟩
  have hcov : (prior μ).prob (fun x => a x ∧ u x) ≤ tail (prior μ) f v := by
    apply Law.prob_mono
    intro y hy
    obtain ⟨x, hxy, hfx, hgx⟩ := hy.2
    have hay : 2 * v + d < g y := hy.1
    change v < f y
    linarith only [hay, hfx, hgx, hgap x y hxy]
  have hb : baseMass (prior μ) f d ≤ tail (prior μ) g v + (prior μ).prob u := by
    unfold baseMass tail Law.prob
    rw [← Law.avg_add]
    apply Law.avg_mono
    intro x
    change flag (-d ≤ f x) ≤ flag (v < g x) + flag (u x)
    by_cases hx : -d ≤ f x
    · by_cases hxg : v < g x
      · rw [flag_yes hx, flag_yes hxg]
        exact le_add_of_nonneg_right (flag_nonneg _)
      · have hu : u x := ⟨x, le_rfl, hx, le_of_not_gt hxg⟩
        rw [flag_yes hx, flag_yes hu]
        exact le_add_of_nonneg_left (flag_nonneg _)
    · rw [flag_no hx]
      exact add_nonneg (flag_nonneg _) (flag_nonneg _)
  have hc : tail (prior μ) g (2 * v + d) * (prior μ).prob u ≤ tail (prior μ) f v :=
    hau.trans hcov
  have hm := mul_le_mul_of_nonneg_left hb (tail_nonneg (prior μ) g (2 * v + d))
  linarith only [hc, hm]

/-- This atom bound is used only on the auxiliary grid. -/
theorem pin_tail_bound (μ : ∀ i, Law (A i)) {m : ℝ} (hm : 0 ≤ m)
    (hmin : ∀ i, ∀ z : A i, 1 ≤ m * (μ i).mass z)
    (i : I) (z : A i) (f : (∀ j, A j) → ℝ) (v : ℝ) :
    tail (prior μ) (pin i z f) v ≤ m * tail (prior μ) f v := by
  have hs : (μ i).mass z * tail (prior μ) (pin i z f) v ≤
      (μ i).avg (fun y => tail (prior μ) (pin i y f) v) := by
    unfold Law.avg
    exact Finset.single_le_sum
      (f := fun y => (μ i).mass y * tail (prior μ) (pin i y f) v)
      (fun y _ => mul_nonneg ((μ i).nonneg y) (tail_nonneg _ _ _)) (Finset.mem_univ z)
  rw [avg_pin_tail] at hs
  have h₁ := mul_le_mul_of_nonneg_right (hmin i z)
    (tail_nonneg (prior μ) (pin i z f) v)
  have h₂ := mul_le_mul_of_nonneg_left hs hm
  linarith only [h₁, h₂]

theorem grid_algebra {r s p b m a : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcap : r ≤ m * a) (h : a * (r * s) ≤ a * (r * b) + r * p) :
    r * (a * s - p) ≤ m * a * (a * b) := by
  have hc := mul_le_mul_of_nonneg_right hcap (mul_nonneg ha hb)
  linarith only [h, hc]

/-- A deterministic induction over the remaining grid coordinates.
The two payoff functions represent the lower and upper fixed prefixes. -/
theorem grid_aux (μ : ∀ i, Law (A i)) {m a v d : ℝ}
    (hm : 0 ≤ m) (hmin : ∀ i, ∀ z : A i, 1 ≤ m * (μ i).mass z)
    (ha : 0 ≤ a) (hvd : v ≤ 2 * v + d)
    (s : Finset I) (f g : (∀ j, A j) → ℝ) (hg : Monotone g)
    (hsub : Diminishing g) (hgap : DecreasingGap f g) (hdep : Reads s g)
    (hcap : tail (prior μ) g (2 * v + d) ≤ m * a) :
    tail (prior μ) g (2 * v + d) * (a * baseMass (prior μ) f d - tail (prior μ) f v) ≤
      m * a * (a * tail (prior μ) g v) := by
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    apply grid_algebra ha (tail_nonneg _ _ _) hcap
    by_cases hex : ∃ x, 2 * v + d < g x
    · obtain ⟨x, hx⟩ := hex
      have hb : baseMass (prior μ) f d ≤ tail (prior μ) g v := by
        apply Law.prob_mono
        intro y _
        change v < g y
        rw [hdep y x (by simp)]
        exact lt_of_le_of_lt hvd hx
      have hr := tail_nonneg (prior μ) g (2 * v + d)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hr) ha).trans
        (le_add_of_nonneg_right (mul_nonneg hr (tail_nonneg _ _ _)))
    · have hz : tail (prior μ) g (2 * v + d) = 0 := by
        have he : (fun x => flag (2 * v + d < g x)) = (fun _ => (0 : ℝ)) := by
          funext x
          exact flag_no (fun hx => hex ⟨x, hx⟩)
        unfold tail Law.prob
        rw [he, Law.avg_const]
      simp [hz]
  | @insert i s _ ih =>
    by_cases hstop : a ≤ tail (prior μ) g (2 * v + d)
    · apply grid_algebra ha (tail_nonneg _ _ _) hcap
      have h₁ := mul_le_mul_of_nonneg_left (split_high μ f g hg hgap v d) ha
      have h₂ := mul_le_mul_of_nonneg_right hstop (tail_nonneg (prior μ) f v)
      linarith only [h₁, h₂]
    · let R : A i → ℝ := fun y => tail (prior μ) (pin i y g) (2 * v + d)
      let D : A i → ℝ := fun x =>
        a * baseMass (prior μ) (pin i x f) d - tail (prior μ) (pin i x f) v
      let C : A i → ℝ := fun y => m * a * (a * tail (prior μ) (pin i y g) v)
      have hR : Monotone R := by
        intro x y hxy
        apply Law.prob_mono
        intro z hz
        exact lt_of_lt_of_le hz (hg (replace_le (i := i) (le_refl z) hxy))
      have hn : ∀ y, 0 ≤ R y := fun y => tail_nonneg _ _ _
      have hcross : ∀ x y, x ≤ y → R y * D x ≤ C y := by
        intro x y hxy
        have hc : tail (prior μ) (pin i y g) (2 * v + d) ≤ m * a :=
          (pin_tail_bound μ hm hmin i y g (2 * v + d)).trans
            (mul_le_mul_of_nonneg_left (le_of_not_ge hstop) hm)
        exact ih (pin i x f) (pin i y g) (monotone_pin i y hg) (hsub.pinned i y)
          (hgap.pinned hsub hxy) (hdep.pinned y) hc
      have hh := (μ i).ordered_cross R D C hR hn hcross
      simpa only [R, D, C, Law.avg_sub, Law.avg_const_mul, avg_pin_tail, avg_pin_base]
        using hh

/-- Grid splitting with the dimension-free factor `4 * m`. Uniform index
laws satisfy the atom inequality even when their ordered values repeat. -/
theorem grid_splitting (μ : ∀ i, Law (A i)) {m v d : ℝ} (hm : 1 ≤ m)
    (hmin : ∀ i, ∀ z : A i, 1 ≤ m * (μ i).mass z)
    (f : (∀ j, A j) → ℝ) (hf : Monotone f) (hsub : Diminishing f)
    (hv : 0 ≤ v) (hd : 0 ≤ d) :
    tail (prior μ) f (2 * v + d) * baseMass (prior μ) f d ^ 2 ≤
      4 * m * tail (prior μ) f v ^ 2 := by
  let r := tail (prior μ) f (2 * v + d)
  let h := tail (prior μ) f v
  let s := baseMass (prior μ) f d
  change r * s ^ 2 ≤ 4 * m * h ^ 2
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  have hvd : v ≤ 2 * v + d := by linarith
  have hrh : r ≤ h := tail_antitone (prior μ) f hvd
  have hr0 : 0 ≤ r := tail_nonneg _ _ _
  have hs0 : 0 ≤ s := baseMass_nonneg _ _ _
  have hs1 : s ≤ 1 := baseMass_le_one _ _ _
  have hn : 0 ≤ 4 * m * h ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hm0) (sq_nonneg _)
  by_cases hs : 0 < s
  · by_cases hh : 0 < h
    · let a := 2 * h / s
      have ha : 0 ≤ a := div_nonneg (by linarith) hs.le
      have hae : a * s = 2 * h := div_mul_cancel₀ _ hs.ne'
      have hcap : r ≤ m * a := by
        calc
          r ≤ h := hrh
          _ ≤ a * s := by linarith only [hae, hh]
          _ ≤ m * a := by
            rw [mul_comm a s]
            exact mul_le_mul_of_nonneg_right (hs1.trans hm) ha
      have hb : r * (a * s - h) ≤ m * a * (a * h) :=
        grid_aux μ hm0 hmin ha hvd Finset.univ f f hf hsub
          (fun _ _ _ => le_rfl) (reads_all f) hcap
      rw [hae] at hb
      have hr : r ≤ m * a ^ 2 := by
        apply le_of_mul_le_mul_right _ hh
        linarith only [hb]
      calc
        r * s ^ 2 ≤ m * a ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hr (sq_nonneg _)
        _ = m * (a * s) ^ 2 := by ring
        _ = 4 * m * h ^ 2 := by rw [hae]; ring
    · have hz : r = 0 := le_antisymm (hrh.trans (le_of_not_gt hh)) hr0
      rw [hz, zero_mul]
      exact hn
  · have hz : s = 0 := le_antisymm (le_of_not_gt hs) hs0
    rw [hz]
    simpa using hn

/-- A shortfall in the gain from inserting a high coordinate is an
increasing event. This also handles ordinary draws above the inserted value. -/
theorem gain_shortfall_up (f : (∀ j, A j) → ℝ) (hf : Monotone f)
    (hsub : Diminishing f) (i : I) (y : A i) {w : ℝ} (hw : 0 < w)
    (x z : ∀ j, A j) (hxz : x ≤ z) (hx : pin i y f x - f x < w) :
    pin i y f z - f z < w := by
  by_cases hy : y ≤ z i
  · have hle : Function.update z i y ≤ z := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hy
      · rw [Function.update_of_ne hj]
    unfold pin
    linarith only [hf hle, hw]
  · have hiy : z i ≤ y := (lt_of_not_ge hy).le
    have hmin : x ≤ (fun j => min (Function.update x i y j) (z j)) := by
      intro j
      apply le_min
      · by_cases hj : j = i
        · subst j
          rw [Function.update_self]
          exact (hxz i).trans hiy
        · rw [Function.update_of_ne hj]
      · exact hxz j
    have hmax : (fun j => max (Function.update x i y j) (z j)) =
        Function.update z i y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [max_eq_left hiy]
      · simp only [Function.update_of_ne hj, max_eq_right (hxz j)]
    have hs := hsub (Function.update x i y) z
    rw [hmax] at hs
    unfold pin at hx ⊢
    linarith only [hs, hf hmin, hx]

/-- Conditional upper quantiles yield large gains on ordinary states.
No lower bound on individual atom masses occurs in this result. -/
theorem quantile_gain (μ : ∀ i, Law (A i)) (f : (∀ j, A j) → ℝ)
    (hf : Monotone f) (hsub : Diminishing f) (i : I) (y : A i)
    {w η t d : ℝ} (hw : 0 < w) (hη : 0 < η)
    (hrare : tail (prior μ) f 0 < η * η)
    (hhigh : η < (prior μ).prob (fun x => w ≤ pin i y f x))
    (hbase : t ≤ baseMass (prior μ) f d) :
    t - η < (prior μ).prob (fun x => -d ≤ f x ∧ w - d ≤ pin i y f x) := by
  let high : (∀ j, A j) → Prop := fun x => w ≤ pin i y f x
  let bad : (∀ j, A j) → Prop := fun x => pin i y f x - f x < w
  let good : (∀ j, A j) → Prop := fun x => -d ≤ f x ∧ w - d ≤ pin i y f x
  have hpos := event_association μ high bad
    (fun x z hxz hx => le_trans hx (monotone_pin i y hf hxz))
    (gain_shortfall_up f hf hsub i y hw)
  have hinc : (prior μ).prob (fun x => high x ∧ bad x) ≤ tail (prior μ) f 0 := by
    apply Law.prob_mono
    intro x hx
    have h₁ : w ≤ pin i y f x := hx.1
    have h₂ : pin i y f x - f x < w := hx.2
    change 0 < f x
    linarith only [h₁, h₂]
  have hbad : (prior μ).prob bad < η := by
    by_contra hn
    have hmul : η * η ≤ (prior μ).prob high * (prior μ).prob bad :=
      mul_le_mul hhigh.le (le_of_not_gt hn) hη.le ((prior μ).prob_nonneg high)
    exact (not_lt_of_ge (hmul.trans (hpos.trans hinc))) hrare
  have hcover : baseMass (prior μ) f d ≤ (prior μ).prob bad + (prior μ).prob good := by
    unfold baseMass Law.prob
    rw [← Law.avg_add]
    apply Law.avg_mono
    intro x
    change flag (-d ≤ f x) ≤ flag (bad x) + flag (good x)
    by_cases hx : -d ≤ f x
    · by_cases hb : bad x
      · rw [flag_yes hx, flag_yes hb]
        exact le_add_of_nonneg_right (flag_nonneg _)
      · have hgain : w ≤ pin i y f x - f x := le_of_not_gt hb
        have hgood : good x := ⟨hx, by linarith only [hgain, hx]⟩
        rw [flag_yes hx, flag_yes hgood]
        exact le_add_of_nonneg_left (flag_nonneg _)
    · rw [flag_no hx]
      exact add_nonneg (flag_nonneg _) (flag_nonneg _)
  change t - η < (prior μ).prob good
  linarith only [hbase, hcover, hbad]

end Products
end Persuasion
end



noncomputable section
open Classical
open scoped BigOperators

namespace Persuasion

variable {X : Type*} [Fintype X]

namespace Law

def moment (μ : Law X) (f : X → ℝ) : ℝ := μ.avg (fun x => f x ^ 2)

theorem moment_nonneg (μ : Law X) (f : X → ℝ) : 0 ≤ μ.moment f :=
  μ.avg_nonneg (fun x => sq_nonneg _)

theorem centered_moment (μ : Law X) (f : X → ℝ) :
    μ.avg (fun x => (f x - μ.avg f) ^ 2) = μ.moment f - (μ.avg f) ^ 2 := by
  calc
    _ = μ.avg (fun x => f x ^ 2 - (2 * μ.avg f) * f x + (μ.avg f) ^ 2) := by
      apply congrArg μ.avg
      funext x
      ring
    _ = _ := by
      rw [μ.avg_add, μ.avg_sub, μ.avg_const_mul, μ.avg_const]
      unfold moment
      ring

theorem sq_avg_le (μ : Law X) (f : X → ℝ) : (μ.avg f) ^ 2 ≤ μ.moment f := by
  have hn := μ.avg_nonneg (fun x => sq_nonneg (f x - μ.avg f))
  rw [μ.centered_moment] at hn
  exact sub_nonneg.mp hn

theorem total_moment (μ : Law X) (f : X → ℝ) :
    (μ.avg f) ^ 2 + μ.avg (fun x => (f x - μ.avg f) ^ 2) =
      μ.avg (fun x => f x ^ 2) := by
  rw [μ.centered_moment]
  unfold moment
  ring

theorem avg_eq_flag (μ : Law X) (j : X) :
    μ.avg (fun k => flag (k = j)) = μ.mass j := by
  simp [avg, flag, mul_ite]

theorem avg_le_one (μ : Law X) {f : X → ℝ} (hf : ∀ x, f x ≤ 1) : μ.avg f ≤ 1 :=
  (μ.avg_mono (b := fun _ => 1) hf).trans_eq (μ.avg_const 1)

theorem moment_flag (μ : Law X) (p : X → Prop) :
    μ.moment (fun x => flag (p x)) = μ.prob p := by
  unfold moment prob
  apply congrArg μ.avg
  funext x
  by_cases h : p x <;> simp [flag, h]

end Law

section CoordinateIntegration

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

theorem avg_coordinate (μ : ∀ i, Law (A i)) (i : I) (u : A i → ℝ) :
    (prior μ).avg (fun x => u (x i)) = (μ i).avg u := by
  rw [← avg_pin μ i (fun x => u (x i))]
  change (μ i).avg (fun z => (prior μ).avg (fun x => u (Function.update x i z i))) = _
  simp only [Function.update_self, Law.avg_const]

theorem avg_coordinate_mul (μ : ∀ i, Law (A i)) (i : I) (u : A i → ℝ)
    (g : (∀ j, A j) → ℝ) :
    (prior μ).avg (fun x => u (x i) * g x) =
      (μ i).avg (fun z => u z * (prior μ).avg (pin i z g)) := by
  rw [← avg_pin μ i (fun x => u (x i) * g x)]
  change (μ i).avg (fun z => (prior μ).avg (fun x =>
    u (Function.update x i z i) * pin i z g x)) = _
  simp only [Function.update_self, Law.avg_const_mul]

/-- Independence of a coordinate and a function of the other coordinates. -/
theorem avg_independent (μ : ∀ i, Law (A i)) (i : I) (u : A i → ℝ)
    (g : (∀ j, A j) → ℝ) {s : Finset I} (hi : i ∉ s) (hg : Reads s g) :
    (prior μ).avg (fun x => u (x i) * g x) = (μ i).avg u * (prior μ).avg g := by
  have he (z : A i) : pin i z g = g := by
    funext x
    apply hg
    intro j hj
    have hn : j ≠ i := by
      intro h
      subst j
      exact hi hj
    exact Function.update_of_ne hn _ _
  rw [avg_coordinate_mul]
  simp only [he, Law.avg_mul_const]

/-- The component left over after averaging coordinate `i`. -/
def rowPart (μ : ∀ i, Law (A i)) (i : I) (f : (∀ j, A j) → ℝ)
    (z : A i) (x : ∀ j, A j) : ℝ := pin i z f x - smooth μ i f x

/-- Squared norm of the centered conditional mean for a single source. -/
def firstEnergy (μ : ∀ i, Law (A i)) (i : I) (f : (∀ j, A j) → ℝ) : ℝ :=
  (μ i).avg (fun z => ((prior μ).avg (rowPart μ i f z)) ^ 2)

theorem firstEnergy_nonneg (μ : ∀ i, Law (A i)) (i : I) (f : (∀ j, A j) → ℝ) :
    0 ≤ firstEnergy μ i f := (μ i).avg_nonneg (fun z => sq_nonneg _)

theorem firstEnergy_eq (μ : ∀ i, Law (A i)) (i : I) (f : (∀ j, A j) → ℝ) :
    firstEnergy μ i f = (μ i).avg (fun z =>
      ((prior μ).avg (pin i z f) - (prior μ).avg f) ^ 2) := by
  unfold firstEnergy
  apply congrArg (μ i).avg
  funext z
  change ((prior μ).avg (fun x => pin i z f x - smooth μ i f x)) ^ 2 = _
  rw [Law.avg_sub, avg_smooth]

theorem Reads.row {s : Finset I} {i : I} {f : (∀ j, A j) → ℝ}
    (hf : Reads (insert i s) f) (μ : ∀ j, Law (A j)) (z : A i) :
    Reads s (rowPart μ i f z) := by
  intro x y hxy
  unfold rowPart
  rw [hf.pinned z x y hxy, hf.smoothed μ x y hxy]

theorem pin_smooth_comm (μ : ∀ i, Law (A i)) {i j : I} (hji : j ≠ i)
    (z : A j) (f : (∀ k, A k) → ℝ) :
    pin j z (smooth μ i f) = smooth μ i (pin j z f) := by
  funext x
  change (μ i).avg (fun y => f (Function.update (Function.update x j z) i y)) =
    (μ i).avg (fun y => f (Function.update (Function.update x i y) j z))
  apply congrArg (μ i).avg
  funext y
  apply congrArg f
  funext k
  by_cases hk : k = i
  · subst k
    simp [Function.update_of_ne (Ne.symm hji)]
  · by_cases hj : k = j
    · subst k
      simp [Function.update_of_ne hji]
    · simp only [Function.update_of_ne hk, Function.update_of_ne hj]

theorem firstEnergy_smooth (μ : ∀ i, Law (A i)) {i j : I} (hji : j ≠ i)
    (f : (∀ k, A k) → ℝ) :
    firstEnergy μ j (smooth μ i f) = firstEnergy μ j f := by
  rw [firstEnergy_eq, firstEnergy_eq]
  simp only [pin_smooth_comm μ hji, avg_smooth]

theorem moment_split (μ : ∀ i, Law (A i)) (i : I) (f : (∀ j, A j) → ℝ) :
    (prior μ).moment (smooth μ i f) +
      (μ i).avg (fun z => (prior μ).moment (rowPart μ i f z)) = (prior μ).moment f := by
  unfold Law.moment
  rw [(μ i).avg_comm (prior μ) (fun z x => rowPart μ i f z x ^ 2), ← Law.avg_add]
  calc
    _ = (prior μ).avg (smooth μ i (fun x => f x ^ 2)) := by
      apply congrArg (prior μ).avg
      funext x
      exact (μ i).total_moment (fun z => pin i z f x)
    _ = _ := avg_smooth μ i _

end CoordinateIntegration

section RepeatedDraws

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The candidate values are independent draws from the original law. -/
theorem iid_mean (μ : Law X) (ν : Law J) (u : X → ℝ) :
    (prior (fun _ : J => μ)).avg (fun c => ν.avg (fun j => u (c j))) = μ.avg u := by
  have he (j : J) : (prior (fun _ : J => μ)).avg (fun c => u (c j)) = μ.avg u :=
    avg_coordinate (fun _ : J => μ) j u
  rw [Law.avg_comm]
  simp only [he, Law.avg_const]

/-- Exact second moment of an empirical mean. The diagonal of the pair of
indices has mass `ρ`, irrespective of atoms in the draws. -/
theorem iid_square (μ : Law X) (ν : Law J) {ρ : ℝ} (hν : ∀ j, ν.mass j = ρ)
    (u : X → ℝ) :
    (prior (fun _ : J => μ)).avg (fun c => (ν.avg (fun j => u (c j))) ^ 2) =
      (μ.avg u) ^ 2 + ρ * μ.avg (fun z => (u z - μ.avg u) ^ 2) := by
  let P := prior (fun _ : J => μ)
  let V : (J → X) → ℝ := fun c => ν.avg (fun j => u (c j))
  have he (j : J) : P.avg (fun c => u (c j)) = μ.avg u :=
    avg_coordinate (fun _ : J => μ) j u
  have hcross (k j : J) : P.avg (fun c => u (c k) * u (c j)) =
      (μ.avg u) ^ 2 + flag (k = j) * (μ.moment u - (μ.avg u) ^ 2) := by
    by_cases h : k = j
    · subst k
      have hh : P.avg (fun c => u (c j) ^ 2) = μ.moment u :=
        avg_coordinate (fun _ : J => μ) j (fun z => u z ^ 2)
      rw [flag_yes (show j = j from rfl), one_mul]
      simp only [← pow_two]
      rw [hh]
      ring
    · have hg : Reads ({j} : Finset J) (fun c : J → X => u (c j)) := by
        intro c d hcd
        exact congrArg u (hcd j (Finset.mem_singleton_self j))
      have hh : P.avg (fun c => u (c k) * u (c j)) =
          μ.avg u * P.avg (fun c => u (c j)) :=
        avg_independent (fun _ : J => μ) k u (fun c => u (c j))
          (show k ∉ ({j} : Finset J) by simpa using h) hg
      rw [hh, he, flag_no h]
      ring
  have hrow (j : J) : P.avg (fun c => V c * u (c j)) =
      (μ.avg u) ^ 2 + ρ * (μ.moment u - (μ.avg u) ^ 2) := by
    calc
      _ = P.avg (fun c => ν.avg (fun k => u (c k) * u (c j))) := by
        simp only [V, Law.avg_mul_const]
      _ = _ := by
        rw [Law.avg_comm]
        simp only [hcross, Law.avg_add, Law.avg_mul_const, Law.avg_const,
          Law.avg_eq_flag, hν]
  change P.avg (fun c => V c ^ 2) = _
  calc
    _ = P.avg (fun c => ν.avg (fun j => V c * u (c j))) := by
      simp only [V, Law.avg_const_mul, pow_two]
    _ = _ := by
      rw [Law.avg_comm]
      simp only [hrow, Law.avg_const, Law.centered_moment]

end RepeatedDraws

section EmpiricalProducts

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Each row of the independent candidate array consists of iid draws. -/
abbrev repLaw (J : Type*) [Fintype J] [DecidableEq J] (μ : ∀ i, Law (A i))
    (i : I) : Law (J → A i) := prior (fun _ : J => μ i)

/-- Conditional average when the array is fixed and independent indices are drawn. -/
def gridMean (ν : Law J) (f : (∀ i, A i) → ℝ) (C : ∀ i, J → A i) : ℝ :=
  (prior (fun _ : I => ν)).avg (fun k => f (fun i => C i (k i)))

def gridSquare (μ : ∀ i, Law (A i)) (ν : Law J) (f : (∀ i, A i) → ℝ) : ℝ :=
  (prior (repLaw J μ)).moment (gridMean ν f)

theorem gridMean_update (ν : Law J) (i : I) (f : (∀ j, A j) → ℝ)
    (C : ∀ j, J → A j) (c : J → A i) :
    gridMean ν f (Function.update C i c) =
      ν.avg (fun j => gridMean ν (pin i (c j) f) C) := by
  let u : ∀ _ : I, Law J := fun _ => ν
  let F : (I → J) → ℝ := fun k => f (fun l => Function.update C i c l (k l))
  change (prior u).avg F = _
  rw [← avg_pin u i F]
  apply congrArg ν.avg
  funext j
  apply congrArg (prior u).avg
  funext k
  change f (fun l => Function.update C i c l (Function.update k i j l)) =
    f (Function.update (fun l => C l (k l)) i (c j))
  apply congrArg f
  funext l
  by_cases h : l = i
  · subst l
    simp
  · simp only [Function.update_of_ne h]

theorem gridMean_smooth (μ : ∀ i, Law (A i)) (ν : Law J) (i : I)
    (f : (∀ j, A j) → ℝ) (C : ∀ j, J → A j) :
    gridMean ν (smooth μ i f) C = (μ i).avg (fun z => gridMean ν (pin i z f) C) := by
  exact (prior (fun _ : I => ν)).avg_comm (μ i)
    (fun k z => pin i z f (fun j => C j (k j)))

theorem gridMean_rowPart (μ : ∀ i, Law (A i)) (ν : Law J) (i : I)
    (f : (∀ j, A j) → ℝ) (C : ∀ j, J → A j) (z : A i) :
    gridMean ν (rowPart μ i f z) C =
      gridMean ν (pin i z f) C - gridMean ν (smooth μ i f) C := by
  exact (prior (fun _ : I => ν)).avg_sub
    (fun k => pin i z f (fun j => C j (k j)))
    (fun k => smooth μ i f (fun j => C j (k j)))

theorem grid_average_step (μ : ∀ i, Law (A i)) (ν : Law J) (i : I)
    (f : (∀ j, A j) → ℝ) :
    (prior (repLaw J μ)).avg (gridMean ν f) =
      (prior (repLaw J μ)).avg (gridMean ν (smooth μ i f)) := by
  rw [← avg_smooth (repLaw J μ) i (gridMean ν f)]
  apply congrArg (prior (repLaw J μ)).avg
  funext C
  change (repLaw J μ i).avg (fun c => gridMean ν f (Function.update C i c)) = _
  simp only [gridMean_update, gridMean_smooth]
  exact iid_mean (μ i) ν (fun z => gridMean ν (pin i z f) C)

/-- Exact recursion equivalent to retaining a coordinate with probability `ρ`.
The centered part is averaged before the induction continues. -/
theorem grid_square_step (μ : ∀ i, Law (A i)) (ν : Law J) {ρ : ℝ}
    (hν : ∀ j, ν.mass j = ρ) (i : I) (f : (∀ j, A j) → ℝ) :
    gridSquare μ ν f = gridSquare μ ν (smooth μ i f) +
      ρ * (μ i).avg (fun z => gridSquare μ ν (rowPart μ i f z)) := by
  unfold gridSquare Law.moment
  rw [← avg_smooth (repLaw J μ) i (fun C => gridMean ν f C ^ 2)]
  rw [(μ i).avg_comm (prior (repLaw J μ))
    (fun z C => gridMean ν (rowPart μ i f z) C ^ 2)]
  rw [← Law.avg_const_mul, ← Law.avg_add]
  apply congrArg (prior (repLaw J μ)).avg
  funext C
  change (repLaw J μ i).avg (fun c => gridMean ν f (Function.update C i c) ^ 2) = _
  simp only [gridMean_update, gridMean_rowPart, gridMean_smooth]
  exact iid_square (μ i) ν hν (fun z => gridMean ν (pin i z f) C)

/-- The first estimate controls all nonconstant terms. The second separates
single-coordinate effects, leaving a factor `ρ²` on the remaining energy. -/
theorem grid_moments_aux (μ : ∀ i, Law (A i)) (ν : Law J) {ρ : ℝ}
    (hν : ∀ j, ν.mass j = ρ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (s : Finset I) (f : (∀ j, A j) → ℝ) (hf : Reads s f) :
    (prior (repLaw J μ)).avg (gridMean ν f) = (prior μ).avg f ∧
    gridSquare μ ν f ≤ ((prior μ).avg f) ^ 2 +
      ρ * ((prior μ).moment f - ((prior μ).avg f) ^ 2) ∧
    gridSquare μ ν f ≤ ((prior μ).avg f) ^ 2 +
      ρ * (∑ i ∈ s, firstEnergy μ i f) + ρ ^ 2 * (prior μ).moment f := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨x, _⟩ := (prior μ).exists_mass_pos
    have he : f = fun _ => f x := funext (fun y => hf y x (by simp))
    rw [he]
    refine ⟨?_, ?_, ?_⟩
    · change (prior (repLaw J μ)).avg
          (fun _ => (prior (fun _ : I => ν)).avg (fun _ => f x)) =
          (prior μ).avg (fun _ => f x)
      simp only [Law.avg_const]
    · simp only [gridSquare, Law.moment, gridMean, Law.avg_const, sub_self,
        mul_zero, add_zero, le_refl]
    · simp only [gridSquare, Law.moment, gridMean, Law.avg_const, Finset.sum_empty,
        mul_zero, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  | @insert i s hi ih =>
    obtain ⟨hmean, hweak, hsharp⟩ := ih (smooth μ i f) (hf.smoothed μ)
    rw [avg_smooth] at hmean hweak hsharp
    have hr (z : A i) := ih (rowPart μ i f z) (hf.row μ z)
    have hr0 : (μ i).avg (fun z => gridSquare μ ν (rowPart μ i f z)) ≤
        (μ i).avg (fun z => (prior μ).moment (rowPart μ i f z)) := by
      apply Law.avg_mono
      intro z
      have hn := (prior μ).sq_avg_le (rowPart μ i f z)
      have hb := mul_le_mul_of_nonneg_right hρ1 (sub_nonneg.mpr hn)
      exact (hr z).2.1.trans (by linarith only [hb])
    have hr1 : (μ i).avg (fun z => gridSquare μ ν (rowPart μ i f z)) ≤
        firstEnergy μ i f +
          ρ * (μ i).avg (fun z => (prior μ).moment (rowPart μ i f z)) := by
      have ht := (μ i).avg_mono (fun z => (hr z).2.1)
      rw [Law.avg_add, Law.avg_const_mul, Law.avg_sub] at ht
      have hz := firstEnergy_nonneg μ i f
      unfold firstEnergy at hz ⊢
      exact ht.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_self _ hz) hρ))
    have he : (∑ j ∈ s, firstEnergy μ j (smooth μ i f)) =
        ∑ j ∈ s, firstEnergy μ j f := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hji : j ≠ i := by
        intro h
        subst j
        exact hi hj
      exact firstEnergy_smooth μ hji f
    rw [he] at hsharp
    have hsplit := (moment_split μ i f).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [grid_average_step μ ν i f]
      exact hmean
    · rw [grid_square_step μ ν hν i f, hsplit]
      linarith only [add_le_add hweak (mul_le_mul_of_nonneg_left hr0 hρ)]
    · rw [grid_square_step μ ν hν i f, hsplit, Finset.sum_insert hi]
      linarith only [add_le_add hsharp (mul_le_mul_of_nonneg_left hr1 hρ)]

theorem grid_moments (μ : ∀ i, Law (A i)) (ν : Law J) {ρ : ℝ}
    (hν : ∀ j, ν.mass j = ρ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (∀ j, A j) → ℝ) :
    (prior (repLaw J μ)).avg (gridMean ν f) = (prior μ).avg f ∧
    gridSquare μ ν f ≤ ((prior μ).avg f) ^ 2 +
      ρ * (∑ i, firstEnergy μ i f) + ρ ^ 2 * (prior μ).moment f := by
  have h := grid_moments_aux μ ν hν hρ hρ1 Finset.univ f (reads_all f)
  exact ⟨h.1, h.2.2⟩

end EmpiricalProducts

section SingletonEstimate

/-- Keep the centered conditional mean on the low conditional probabilities. -/
def lowDev (a : X → ℝ) (b η : ℝ) (x : X) : ℝ :=
  if a x ≤ η then a x - b else 0

def demean (μ : Law X) (u : X → ℝ) (x : X) : ℝ := u x - μ.avg u

structure TruncationBounds (μ : Law X) (a U Z : X → ℝ) (b η : ℝ) : Prop where
  centered : μ.avg Z = 0
  variance : μ.moment Z ≤ μ.moment U
  score : μ.avg (fun x => a x * Z x) = μ.moment U
  diagonal : μ.avg (fun x => a x * Z x ^ 2) ≤ 2 * (η + b) * μ.moment U
  cost : μ.avg (fun x => (a x - b) ^ 2) ≤ μ.moment U + μ.prob (fun x => η < a x)

theorem truncation_bounds (μ : Law X) (a : X → ℝ) {b η : ℝ}
    (ha : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1) (hb : μ.avg a = b) :
    TruncationBounds μ a (lowDev a b η) (demean μ (lowDev a b η)) b η := by
  let U := lowDev a b η
  let Z := demean μ U
  have hb0 : 0 ≤ b := hb ▸ μ.avg_nonneg ha
  have hb1 : b ≤ 1 := hb ▸ μ.avg_le_one ha1
  change TruncationBounds μ a U Z b η
  constructor
  · change μ.avg (fun x => U x - μ.avg U) = 0
    rw [Law.avg_sub, Law.avg_const, sub_self]
  · change μ.avg (fun x => (U x - μ.avg U) ^ 2) ≤ μ.moment U
    rw [Law.centered_moment]
    exact sub_le_self _ (sq_nonneg _)
  · have he (x : X) : a x * Z x = U x ^ 2 + b * U x - a x * μ.avg U := by
      have hu : (a x - b) * U x = U x ^ 2 := by
        by_cases h : a x ≤ η <;> simp [U, lowDev, h, pow_two]
      change a x * (U x - μ.avg U) = _
      linarith only [hu]
    calc
      _ = μ.avg (fun x => U x ^ 2 + b * U x - a x * μ.avg U) :=
        congrArg μ.avg (funext he)
      _ = _ := by
        rw [Law.avg_sub, Law.avg_add, Law.avg_const_mul, Law.avg_mul_const, hb]
        unfold Law.moment
        ring
  · have hp (x : X) : a x * Z x ^ 2 ≤
        (2 * η) * U x ^ 2 + (2 * (μ.avg U) ^ 2) * a x := by
      have hu : a x * U x ^ 2 ≤ η * U x ^ 2 := by
        by_cases h : a x ≤ η
        · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
        · simp [U, lowDev, h]
      have hs := mul_nonneg (ha x) (sq_nonneg (U x + μ.avg U))
      change a x * (U x - μ.avg U) ^ 2 ≤ _
      linarith only [hu, hs]
    have h := μ.avg_mono hp
    rw [Law.avg_add, Law.avg_const_mul, Law.avg_const_mul, hb] at h
    have hj := mul_le_mul_of_nonneg_left (μ.sq_avg_le U) hb0
    unfold Law.moment at hj ⊢
    linarith only [h, hj]
  · unfold Law.moment Law.prob
    rw [← Law.avg_add]
    apply Law.avg_mono
    intro x
    by_cases h : a x ≤ η
    · simp [U, lowDev, h, flag, not_lt_of_ge h]
    · have h₁ : 0 ≤ 1 - (a x - b) := by linarith only [ha1 x, hb0]
      have h₂ : 0 ≤ 1 + (a x - b) := by linarith only [ha x, hb1]
      have hs := mul_nonneg h₁ h₂
      have hu : U x = 0 := by simp [U, lowDev, h]
      rw [hu, flag_yes (lt_of_not_ge h)]
      linarith only [hs]

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

def coordSum (s : Finset I) (Z : ∀ i, A i → ℝ) (x : ∀ i, A i) : ℝ :=
  ∑ i ∈ s, Z i (x i)

def diagSum (s : Finset I) (Z : ∀ i, A i → ℝ) (x : ∀ i, A i) : ℝ :=
  ∑ i ∈ s, Z i (x i) ^ 2

def crossSum (s : Finset I) (Z : ∀ i, A i → ℝ) (x : ∀ i, A i) : ℝ :=
  coordSum s Z x ^ 2 - diagSum s Z x

theorem reads_coordSum (s : Finset I) (Z : ∀ i, A i → ℝ) : Reads s (coordSum s Z) := by
  intro x y h
  exact Finset.sum_congr rfl (fun i hi => congrArg (Z i) (h i hi))

theorem reads_diagSum (s : Finset I) (Z : ∀ i, A i → ℝ) : Reads s (diagSum s Z) := by
  intro x y h
  unfold diagSum
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [h i hi]

theorem reads_crossSum (s : Finset I) (Z : ∀ i, A i → ℝ) : Reads s (crossSum s Z) := by
  intro x y h
  unfold crossSum
  rw [reads_coordSum s Z x y h, reads_diagSum s Z x y h]

/-- Orthogonality of distinct cross terms, proved by adjoining one independent
centered variable at a time. This avoids enumerating unordered pairs. -/
theorem centered_cross_moment (μ : ∀ i, Law (A i)) (Z : ∀ i, A i → ℝ)
    (hZ : ∀ i, (μ i).avg (Z i) = 0) (s : Finset I) :
    (prior μ).moment (coordSum s Z) = ∑ i ∈ s, (μ i).moment (Z i) ∧
    (prior μ).moment (crossSum s Z) ≤ 2 * (∑ i ∈ s, (μ i).moment (Z i)) ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Law.moment, coordSum, crossSum, diagSum, Law.avg_const]
  | @insert i s hi ih =>
    let P := prior μ
    let S := coordSum s Z
    let T := crossSum s Z
    have ds : Reads s S := reads_coordSum s Z
    have dt : Reads s T := reads_crossSum s Z
    have hS : P.avg (fun x => S x ^ 2) = ∑ j ∈ s, (μ j).moment (Z j) := ih.1
    have hT : P.avg (fun x => T x ^ 2) ≤ 2 * (∑ j ∈ s, (μ j).moment (Z j)) ^ 2 := ih.2
    have hv : P.avg (fun x => Z i (x i) ^ 2) = (μ i).moment (Z i) :=
      avg_coordinate μ i (fun z => Z i z ^ 2)
    have hz : P.avg (fun x => Z i (x i) * S x) = 0 := by
      rw [avg_independent μ i (Z i) S hi ds, hZ, zero_mul]
    have hz' : P.avg (fun x => Z i (x i) * (S x * T x)) = 0 := by
      have dh : Reads s (fun x => S x * T x) := by
        intro x y h
        change S x * T x = S y * T y
        rw [ds x y h, dt x y h]
      rw [avg_independent μ i (Z i) (fun x => S x * T x) hi dh, hZ, zero_mul]
    have hv' : P.avg (fun x => Z i (x i) ^ 2 * S x ^ 2) =
        (μ i).moment (Z i) * (∑ j ∈ s, (μ j).moment (Z j)) := by
      have dh : Reads s (fun x => S x ^ 2) := by
        intro x y h
        change S x ^ 2 = S y ^ 2
        rw [ds x y h]
      have h := avg_independent μ i (fun z => Z i z ^ 2) (fun x => S x ^ 2) hi dh
      rw [hS] at h
      exact h
    have es (x : ∀ i, A i) : coordSum (insert i s) Z x = Z i (x i) + S x := by
      unfold S coordSum
      rw [Finset.sum_insert hi]
    have ed (x : ∀ i, A i) : diagSum (insert i s) Z x = Z i (x i) ^ 2 + diagSum s Z x := by
      unfold diagSum
      rw [Finset.sum_insert hi]
    have et (x : ∀ i, A i) : crossSum (insert i s) Z x = 2 * Z i (x i) * S x + T x := by
      change coordSum (insert i s) Z x ^ 2 - diagSum (insert i s) Z x =
        2 * Z i (x i) * S x + (S x ^ 2 - diagSum s Z x)
      rw [es, ed]
      ring
    have es2 (x : ∀ i, A i) : coordSum (insert i s) Z x ^ 2 =
        Z i (x i) ^ 2 + S x ^ 2 + 2 * (Z i (x i) * S x) := by
      rw [es]
      ring
    have et2 (x : ∀ i, A i) : crossSum (insert i s) Z x ^ 2 =
        4 * (Z i (x i) ^ 2 * S x ^ 2) + T x ^ 2 +
          4 * (Z i (x i) * (S x * T x)) := by
      rw [et]
      ring
    rw [Finset.sum_insert hi]
    constructor
    · change P.avg (fun x => coordSum (insert i s) Z x ^ 2) = _
      simp only [es2, Law.avg_add, Law.avg_const_mul, hv, hS, hz, mul_zero, add_zero]
    · change P.avg (fun x => crossSum (insert i s) Z x ^ 2) ≤ _
      simp only [et2, Law.avg_add, Law.avg_const_mul, hv', hz', mul_zero, add_zero]
      linarith only [hT, sq_nonneg ((μ i).moment (Z i))]

/-- A weighted square inequality bounds the total variance retained by the
truncation. No factor depending on the number of sources appears. -/
theorem clipped_score_bound (P : Law X) (H S D : X → ℝ) {L η : ℝ}
    (hH : ∀ x, 0 ≤ H x) (hH1 : ∀ x, H x ≤ 1)
    (hη : 0 < η) (hη1 : 4 * η ≤ 1) (hrare : P.avg H ≤ η ^ 2)
    (hL : 0 ≤ L) (hscore : P.avg (fun x => H x * S x) = L)
    (hdiag : P.avg (fun x => H x * D x) ≤ 2 * (η + P.avg H) * L)
    (hcross : P.moment (fun x => S x ^ 2 - D x) ≤ 2 * L ^ 2) :
    L ≤ 4 * η * P.avg H := by
  rcases hL.eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (mul_nonneg (by linarith) hη.le) (P.avg_nonneg hH)
  have hHm : P.moment H ≤ η ^ 2 := by
    refine le_trans ?_ hrare
    apply P.avg_mono
    intro x
    rw [pow_two]
    exact mul_le_of_le_one_right (hH x) (hH1 x)
  have hpoint (x : X) :
      (2 * η * L) * (H x * (S x ^ 2 - D x)) ≤
        η ^ 2 * (S x ^ 2 - D x) ^ 2 + L ^ 2 * H x ^ 2 := by
    linarith only [sq_nonneg (η * (S x ^ 2 - D x) - L * H x)]
  have hc := P.avg_mono hpoint
  rw [Law.avg_add, Law.avg_const_mul, Law.avg_const_mul, Law.avg_const_mul] at hc
  have hm : P.avg (fun x => H x * (S x ^ 2 - D x)) ≤ 3 / 2 * η * L := by
    have hpos : 0 < 2 * η * L := mul_pos (mul_pos (by linarith) hη) hp
    apply le_of_mul_le_mul_left _ hpos
    have h₁ := mul_le_mul_of_nonneg_left hcross (sq_nonneg η)
    have h₂ := mul_le_mul_of_nonneg_left hHm (sq_nonneg L)
    unfold Law.moment at h₁ h₂
    linarith only [hc, h₁, h₂]
  have hb : 4 * P.avg H ≤ η := by
    linarith only [hrare, mul_le_mul_of_nonneg_left hη1 hη.le]
  have hs : P.avg (fun x => H x * S x ^ 2) ≤ 4 * η * L := by
    simp only [mul_sub, Law.avg_sub] at hm
    linarith only [hm, hdiag, mul_le_mul_of_nonneg_right hb hL]
  have hlast (x : X) : (8 * η) * (H x * S x) ≤
      H x * S x ^ 2 + (16 * η ^ 2) * H x := by
    linarith only [mul_nonneg (hH x) (sq_nonneg (S x - 4 * η))]
  have hw := P.avg_mono hlast
  rw [Law.avg_add, Law.avg_const_mul, Law.avg_const_mul, hscore] at hw
  apply le_of_mul_le_mul_left _ hη
  linarith only [hw, hs]

/-- The sum of the one-coordinate energies of a rare event is controlled by
its mass and the frequency of exceptional conditional probabilities. -/
theorem singleton_estimate (μ : ∀ i, Law (A i)) (H : (∀ j, A j) → ℝ) {η : ℝ}
    (hH : ∀ x, 0 ≤ H x) (hH1 : ∀ x, H x ≤ 1)
    (hη : 0 < η) (hη1 : 4 * η ≤ 1) (hrare : (prior μ).avg H ≤ η ^ 2) :
    (∑ i, firstEnergy μ i H) ≤ 4 * η * (prior μ).avg H +
      ∑ i, (μ i).prob (fun z => η < (prior μ).avg (pin i z H)) := by
  let P := prior μ
  let b := P.avg H
  let a : ∀ i, A i → ℝ := fun i z => P.avg (pin i z H)
  let U : ∀ i, A i → ℝ := fun i => lowDev (a i) b η
  let Z : ∀ i, A i → ℝ := fun i => demean (μ i) (U i)
  let L := ∑ i, (μ i).moment (U i)
  let S := coordSum Finset.univ Z
  let D := diagSum Finset.univ Z
  have ht (i : I) : TruncationBounds (μ i) (a i) (U i) (Z i) b η := by
    apply truncation_bounds
    · intro z
      exact P.avg_nonneg (fun x => hH (Function.update x i z))
    · intro z
      exact P.avg_le_one (fun x => hH1 (Function.update x i z))
    · exact avg_pin μ i H
  have hh (i : I) (u : A i → ℝ) : P.avg (fun x => H x * u (x i)) =
      (μ i).avg (fun z => a i z * u z) := by
    calc
      _ = P.avg (fun x => u (x i) * H x) := by
        apply congrArg P.avg
        funext x
        exact mul_comm _ _
      _ = (μ i).avg (fun z => u z * a i z) := avg_coordinate_mul μ i u H
      _ = _ := by
        apply congrArg (μ i).avg
        funext z
        exact mul_comm _ _
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => (μ i).moment_nonneg _)
  have hscore : P.avg (fun x => H x * S x) = L := by
    change P.avg (fun x => H x * ∑ i, Z i (x i)) = _
    simp only [Finset.mul_sum, Law.avg_sum]
    exact Finset.sum_congr rfl (fun i _ => (hh i (Z i)).trans (ht i).score)
  have hdiag : P.avg (fun x => H x * D x) ≤ 2 * (η + P.avg H) * L := by
    change P.avg (fun x => H x * ∑ i, Z i (x i) ^ 2) ≤
      2 * (η + P.avg H) * ∑ i, (μ i).moment (U i)
    simp only [Finset.mul_sum, Law.avg_sum]
    exact Finset.sum_le_sum (fun i _ =>
      (hh i (fun z => Z i z ^ 2)).le.trans (ht i).diagonal)
  have hv : (∑ i, (μ i).moment (Z i)) ≤ L :=
    Finset.sum_le_sum (fun i _ => (ht i).variance)
  have hv0 : 0 ≤ ∑ i, (μ i).moment (Z i) :=
    Finset.sum_nonneg (fun i _ => (μ i).moment_nonneg _)
  have hv2 : (∑ i, (μ i).moment (Z i)) ^ 2 ≤ L ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul hv hv hv0 hL
  have hcross : P.moment (fun x => S x ^ 2 - D x) ≤ 2 * L ^ 2 := by
    have h := centered_cross_moment μ Z (fun i => (ht i).centered) Finset.univ
    exact h.2.trans (mul_le_mul_of_nonneg_left hv2 (by linarith))
  have hbound := clipped_score_bound P H S D hH hH1 hη hη1 hrare hL hscore hdiag hcross
  calc
    _ ≤ ∑ i, ((μ i).moment (U i) + (μ i).prob (fun z => η < a i z)) := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [firstEnergy_eq]
      exact (ht i).cost
    _ = L + ∑ i, (μ i).prob (fun z => η < a i z) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add hbound le_rfl

end SingletonEstimate

section GridAveraging

/-- Order candidate indices by their selected values, breaking ties by the
original index. The uniform law on indices is unchanged. -/
def sampleOrderCore {J Y : Type*} [LinearOrder Y] (u : J → Y)
    (r : J → J → Prop) (hr : ∀ x, r x x)
    (ht : ∀ x y z, r x y → r y z → r x z)
    (ha : ∀ x y, r x y → r y x → x = y)
    (hc : ∀ x y, r x y ∨ r y x) : LinearOrder J where
  le x y := u x < u y ∨ (u x = u y ∧ r x y)
  le_refl x := Or.inr ⟨rfl, hr x⟩
  le_trans x y z h k := by
    rcases h with h | ⟨h, hx⟩ <;> rcases k with k | ⟨k, hy⟩
    · exact Or.inl (lt_trans h k)
    · exact Or.inl (lt_of_lt_of_le h k.le)
    · exact Or.inl (lt_of_le_of_lt h.le k)
    · exact Or.inr ⟨h.trans k, ht x y z hx hy⟩
  le_antisymm x y h k := by
    rcases h with h | ⟨h, hx⟩ <;> rcases k with k | ⟨k, hy⟩
    · exact (lt_asymm h k).elim
    · exact ((not_lt_of_ge k.le) h).elim
    · exact ((not_lt_of_ge h.le) k).elim
    · exact ha x y hx hy
  le_total x y := by
    rcases lt_trichotomy (u x) (u y) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases hc x y with hxy | hyx
      · exact Or.inl (Or.inr ⟨h, hxy⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hyx⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := fun _ _ => Classical.propDecidable _

def sampleOrder {J Y : Type*} [LinearOrder J] [LinearOrder Y] (u : J → Y) :
    LinearOrder J :=
  sampleOrderCore u (fun x y => x ≤ y) (fun _ => le_rfl)
    (fun _ _ _ h k => le_trans h k) (fun _ _ h k => le_antisymm h k)
    (fun x y => le_total x y)

theorem sampleOrder_mono {J Y : Type*} [LinearOrder J] [LinearOrder Y]
    (u : J → Y) {x y : J} (h : @LE.le J (sampleOrder u).toLE x y) : u x ≤ u y := by
  change u x < u y ∨ (u x = u y ∧ x ≤ y) at h
  rcases h with h | h
  · exact h.le
  · exact h.1.le

/-- Pull back the lattice inequality along an increasing list in each source. -/
theorem grid_image {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    {B : I → Type*} [∀ i, Fintype (B i)] [∀ i, LinearOrder (B i)]
    (ν : ∀ i, Law (B i)) {m v d : ℝ} (hm : 1 ≤ m)
    (hmin : ∀ i, ∀ z : B i, 1 ≤ m * (ν i).mass z)
    (f : (∀ i, A i) → ℝ) (hf : Monotone f) (hsub : Diminishing f)
    (C : ∀ i, B i → A i) (hC : ∀ i, Monotone (C i)) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    tail (prior ν) (fun k => f (fun i => C i (k i))) (2 * v + d) *
      baseMass (prior ν) (fun k => f (fun i => C i (k i))) d ^ 2 ≤
      4 * m * tail (prior ν) (fun k => f (fun i => C i (k i))) v ^ 2 := by
  let F : (∀ i, B i) → ∀ i, A i := fun k i => C i (k i)
  have hmono : Monotone (fun k => f (F k)) := by
    intro x y hxy
    exact hf (show F x ≤ F y from fun i => hC i (hxy i))
  have hs : Diminishing (fun k => f (F k)) := by
    intro x y
    have hl : F (fun i => min (x i) (y i)) = fun i => min (F x i) (F y i) := by
      funext i
      change C i (min (x i) (y i)) = min (C i (x i)) (C i (y i))
      rcases le_total (x i) (y i) with h | h
      · rw [min_eq_left h, min_eq_left (hC i h)]
      · rw [min_eq_right h, min_eq_right (hC i h)]
    have hu : F (fun i => max (x i) (y i)) = fun i => max (F x i) (F y i) := by
      funext i
      change C i (max (x i) (y i)) = max (C i (x i)) (C i (y i))
      rcases le_total (x i) (y i) with h | h
      · rw [max_eq_right h, max_eq_right (hC i h)]
      · rw [max_eq_left h, max_eq_left (hC i h)]
    change f (F (fun i => min (x i) (y i))) + f (F (fun i => max (x i) (y i))) ≤ _
    rw [hl, hu]
    exact hsub (F x) (F y)
  exact grid_splitting ν hm hmin (fun k => f (F k)) hmono hs hv hd

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
variable {J : Type*} [Fintype J] [LinearOrder J]

theorem gridMean_monotone (ν : Law J) {f : (∀ j, A j) → ℝ} (hf : Monotone f) :
    Monotone (gridMean ν f) := by
  intro C C' h
  apply Law.avg_mono
  intro k
  exact hf (show (fun i => C i (k i)) ≤ (fun i => C' i (k i)) from fun i => h i (k i))

/-- Sorting is only a proof device. In particular the functions averaged over
arrays remain increasing in the original, unsorted candidate values. -/
theorem grid_array_pointwise (ν : Law J) {m v d : ℝ} (hm : 1 ≤ m)
    (hmin : ∀ j, 1 ≤ m * ν.mass j) (f : (∀ i, A i) → ℝ)
    (hf : Monotone f) (hsub : Diminishing f) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (C : ∀ i, J → A i) :
    gridMean ν (fun x => flag (2 * v + d < f x)) C *
      gridMean ν (fun x => flag (-d ≤ f x)) C ^ 2 ≤
      4 * m * gridMean ν (fun x => flag (v < f x)) C ^ 2 := by
  exact @grid_image I _ _ A _ _ (fun _ => J) (fun _ => inferInstance)
    (fun i => sampleOrder (C i)) (fun _ => ν) m v d hm (fun _ j => hmin j)
    f hf hsub C (fun i _ _ h => sampleOrder_mono (C i) h) hv hd

/-- Positive association is used at two levels, first inside each iid row
and then across independent rows. -/
theorem array_association (μ : ∀ i, Law (A i))
    (f g : (∀ i, J → A i) → ℝ) (hf : Monotone f) (hg : Monotone g) :
    (prior (repLaw J μ)).avg f * (prior (repLaw J μ)).avg g ≤
      (prior (repLaw J μ)).avg (fun C => f C * g C) := by
  apply association_with_aux (repLaw J μ) _ Finset.univ f g hf hg (reads_all f) (reads_all g)
  intro i u w hu hw
  exact association (fun _ : J => μ i) u w hu hw

/-- Averaged grid splitting. The original marginals can have arbitrary
positive or zero atom masses. The atom bound here applies only to `ν`. -/
theorem averaged_grid (μ : ∀ i, Law (A i)) (ν : Law J) {m ρ v d : ℝ}
    (hm : 1 ≤ m) (hν : ∀ j, ν.mass j = ρ) (hmρ : m * ρ = 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (∀ i, A i) → ℝ)
    (hf : Monotone f) (hsub : Diminishing f) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    tail (prior μ) f (2 * v + d) * baseMass (prior μ) f d ^ 2 ≤
      4 * m * (tail (prior μ) f v ^ 2 +
        ρ * (∑ i, firstEnergy μ i (fun x => flag (v < f x))) +
        ρ ^ 2 * tail (prior μ) f v) := by
  let R : (∀ i, A i) → ℝ := fun x => flag (2 * v + d < f x)
  let S : (∀ i, A i) → ℝ := fun x => flag (-d ≤ f x)
  let H : (∀ i, A i) → ℝ := fun x => flag (v < f x)
  let Q := prior (repLaw J μ)
  let P := prior μ
  have hR : Monotone R := by
    intro x y hxy
    exact flag_mono (fun h => lt_of_lt_of_le h (hf hxy))
  have hS : Monotone S := by
    intro x y hxy
    exact flag_mono (fun h => le_trans h (hf hxy))
  have hs0 (C : ∀ i, J → A i) : 0 ≤ gridMean ν S C :=
    (prior (fun _ : I => ν)).avg_nonneg (fun k => flag_nonneg _)
  have hr0 : 0 ≤ Q.avg (gridMean ν R) :=
    Q.avg_nonneg (fun C => (prior (fun _ : I => ν)).avg_nonneg (fun k => flag_nonneg _))
  have hs2 : Monotone (fun C => gridMean ν S C ^ 2) := by
    intro C C' h
    have hle := gridMean_monotone ν hS h
    change gridMean ν S C ^ 2 ≤ gridMean ν S C' ^ 2
    rw [pow_two, pow_two]
    exact mul_le_mul hle hle (hs0 C) (hs0 C')
  have ha := array_association μ (gridMean ν R) (fun C => gridMean ν S C ^ 2)
    (gridMean_monotone ν hR) hs2
  have hmin (j : J) : 1 ≤ m * ν.mass j := by rw [hν, hmρ]
  have hp (C : ∀ i, J → A i) : gridMean ν R C * gridMean ν S C ^ 2 ≤
      4 * m * gridMean ν H C ^ 2 :=
    grid_array_pointwise ν hm hmin f hf hsub hv hd C
  have hmR : Q.avg (gridMean ν R) = P.avg R := (grid_moments μ ν hν hρ hρ1 R).1
  have hmS : Q.avg (gridMean ν S) = P.avg S := (grid_moments μ ν hν hρ hρ1 S).1
  have hmH : gridSquare μ ν H ≤ (P.avg H) ^ 2 +
      ρ * (∑ i, firstEnergy μ i H) + ρ ^ 2 * P.avg H := by
    have h := (grid_moments μ ν hν hρ hρ1 H).2
    have he : (prior μ).moment H = (prior μ).avg H :=
      (prior μ).moment_flag (fun x => v < f x)
    rw [he] at h
    exact h
  change P.avg R * (P.avg S) ^ 2 ≤
    4 * m * ((P.avg H) ^ 2 + ρ * (∑ i, firstEnergy μ i H) + ρ ^ 2 * P.avg H)
  calc
    _ = Q.avg (gridMean ν R) * (Q.avg (gridMean ν S)) ^ 2 := by rw [hmR, hmS]
    _ ≤ Q.avg (gridMean ν R) * Q.moment (gridMean ν S) :=
      mul_le_mul_of_nonneg_left (Q.sq_avg_le _) hr0
    _ ≤ Q.avg (fun C => gridMean ν R C * gridMean ν S C ^ 2) := ha
    _ ≤ Q.avg (fun C => 4 * m * gridMean ν H C ^ 2) := Q.avg_mono hp
    _ = 4 * m * gridSquare μ ν H := Q.avg_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmH
      (mul_nonneg (by linarith) (zero_le_one.trans hm))

end GridAveraging

section TailRecursion

/-- Existence of a grid size comparable to the inverse rarity threshold. -/
theorem exists_grid_size {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ 1 ≤ (n : ℝ) * η ∧ (n : ℝ) * η ≤ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hn : 1 ≤ (N : ℝ) * η := ((div_lt_iff₀ hη).mp hN).le
  have aux (k : ℕ) (hk : 1 ≤ (k : ℝ) * η) :
      ∃ n : ℕ, 0 < n ∧ 1 ≤ (n : ℝ) * η ∧ (n : ℝ) * η ≤ 2 := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul] at hk
      exact (not_le_of_gt zero_lt_one hk).elim
    | succ k ih =>
      by_cases h : 1 ≤ (k : ℝ) * η
      · exact ih h
      · refine ⟨k + 1, Nat.succ_pos _, hk, ?_⟩
        rw [Nat.cast_add, Nat.cast_one]
        linarith only [lt_of_not_ge h, hη1]
  exact aux N hn

def uniformGrid (n : ℕ) (hn : 0 < n) : Law (Fin n) where
  mass _ := 1 / (n : ℝ)
  nonneg _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  total := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [mul_comm]
    exact div_mul_cancel₀ _ h.ne'

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

/-- Sum of the probabilities of exceptional conditional tails. -/
def conditionalCount (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ) (v η : ℝ) : ℝ :=
  ∑ i, (μ i).prob (fun z => η < tail (prior μ) (pin i z f) v)

theorem conditionalCount_nonneg (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ)
    (v η : ℝ) : 0 ≤ conditionalCount μ f v η :=
  Finset.sum_nonneg (fun i _ => (μ i).prob_nonneg _)

theorem tail_singletons (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ) {v η : ℝ}
    (hη : 0 < η) (hη1 : 4 * η ≤ 1) (hb : tail (prior μ) f v ≤ η ^ 2) :
    (∑ i, firstEnergy μ i (fun x => flag (v < f x))) ≤
      4 * η * tail (prior μ) f v + conditionalCount μ f v η := by
  exact singleton_estimate μ (fun x => flag (v < f x))
    (fun x => flag_nonneg _) (fun x => flag_le_one _) hη hη1 hb

/-- Arithmetic combining the empirical variance and singleton estimates. -/
theorem grid_tail_arithmetic {m ρ η b C E : ℝ} (hm : 0 ≤ m) (hρ : 0 ≤ ρ)
    (hη : 0 ≤ η) (hb : 0 ≤ b) (hmρ : m * ρ = 1)
    (hρe : ρ ≤ η) (hme : m * η ≤ 2) (hb2 : b ≤ η ^ 2)
    (hE : E ≤ 4 * η * b + C) :
    4 * m * (b ^ 2 + ρ * E + ρ ^ 2 * b) ≤ 4 * (7 * η * b + C) := by
  have hmb : m * b ≤ 2 * η := by
    have h₁ := mul_le_mul_of_nonneg_left hb2 hm
    have h₂ := mul_le_mul_of_nonneg_right hme hη
    linarith only [h₁, h₂]
  calc
    _ ≤ 4 * m * (b ^ 2 + ρ * (4 * η * b + C) + ρ ^ 2 * b) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) hm)
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE hρ)) le_rfl
    _ = 4 * ((m * b) * b + (m * ρ) * (4 * η * b + C) + (m * ρ) * (ρ * b)) := by ring
    _ ≤ _ := by
      rw [hmρ]
      linarith only [mul_le_mul_of_nonneg_right hmb hb,
        mul_le_mul_of_nonneg_right hρe hb]

variable [∀ i, LinearOrder (A i)]

/-- A tail estimate for independent finite ordered sources with completely
arbitrary marginals. The auxiliary uniform grid has been eliminated. -/
theorem finite_tail_bound (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ)
    (hf : Monotone f) (hsub : Diminishing f) {v d η : ℝ}
    (hv : 0 ≤ v) (hd : 0 ≤ d) (hη : 0 < η) (hη1 : 4 * η ≤ 1)
    (hb : tail (prior μ) f v ≤ η ^ 2) :
    tail (prior μ) f (2 * v + d) * baseMass (prior μ) f d ^ 2 ≤
      4 * (7 * η * tail (prior μ) f v + conditionalCount μ f v η) := by
  obtain ⟨n, hn, hn1, hn2⟩ := exists_grid_size hη (by linarith)
  let ρ : ℝ := 1 / (n : ℝ)
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm : 1 ≤ (n : ℝ) := by
    have h : (1 : ℕ) ≤ n := hn
    simpa only [Nat.cast_one] using (Nat.cast_le.mpr h : ((1 : ℕ) : ℝ) ≤ (n : ℝ))
  have hρ : 0 ≤ ρ := div_nonneg zero_le_one hn0.le
  have hρe : ρ ≤ η := by
    apply (div_le_iff₀ hn0).mpr
    rw [mul_comm]
    exact hn1
  have hρ1 : ρ ≤ 1 := by linarith only [hρe, hη1]
  have hmρ : (n : ℝ) * ρ = 1 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hn0.ne'
  have hν : ∀ j, (uniformGrid n hn).mass j = ρ := fun _ => rfl
  have hg := averaged_grid μ (uniformGrid n hn) hm hν hmρ hρ hρ1 f hf hsub hv hd
  exact hg.trans (grid_tail_arithmetic hn0.le hρ hη.le (tail_nonneg _ _ _)
    hmρ hρe hn2 hb (tail_singletons μ f hη hη1 hb))

/-- The dimension-free contraction used before integrating the tail. It is
stated in the original payoff units, with `d` chosen by the certificate. -/
theorem finite_tail_recurrence (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ)
    (hf : Monotone f) (hsub : Diminishing f) {v d t : ℝ}
    (hv : 0 ≤ v) (hd : 0 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1)
    (hbase : t ≤ baseMass (prior μ) f d)
    (hrare : tail (prior μ) f 0 < (t ^ 2 / 128) ^ 2) :
    t ^ 2 * tail (prior μ) f (2 * v + d) ≤
      t ^ 2 * tail (prior μ) f v / 4 + 4 * conditionalCount μ f v (t ^ 2 / 128) := by
  let η := t ^ 2 / 128
  have hη : 0 < η := div_pos (pow_pos ht _) (by linarith)
  have ht2 : t ^ 2 ≤ 1 := by
    have h := mul_le_mul ht1 ht1 ht.le zero_le_one
    simpa only [pow_two, one_mul] using h
  have hη1 : 4 * η ≤ 1 := by
    unfold η
    linarith only [ht2]
  have hb : tail (prior μ) f v ≤ η ^ 2 :=
    (tail_antitone (prior μ) f hv).trans hrare.le
  have hbound := finite_tail_bound μ f hf hsub hv hd hη hη1 hb
  have hs : t ^ 2 ≤ baseMass (prior μ) f d ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul hbase hbase ht.le (baseMass_nonneg _ _ _)
  have hlow := mul_le_mul_of_nonneg_left hs (tail_nonneg (prior μ) f (2 * v + d))
  have hnon := mul_nonneg (sq_nonneg t) (tail_nonneg (prior μ) f v)
  unfold η at hbound
  linarith only [hlow, hbound, hnon]

end TailRecursion
end Persuasion
end




noncomputable section
open Classical
open scoped BigOperators

namespace Persuasion

section FiniteLevels

/-- A least value among a nonempty finite collection, with no assumption
that the underlying outcomes themselves are ordered. -/
theorem least_on {Y : Type*} (s : Finset Y) (f : Y → ℝ) (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s _ ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hne
      rcases le_total (f a) (f m) with h | h
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact le_rfl
        · exact h.trans (hmin y hy)
      · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact h
        · exact hmin y hy
    · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · exact (hne ⟨y, hy⟩).elim

variable {X : Type*} [Fintype X]

/-- A strict probability threshold and a weak payoff inequality give the
exact strict-tail representation even when the payoff has atoms. -/
theorem exists_upper_quantile (P : Law X) (f : X → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hη1 : η < 1) :
    ∃ w : ℝ, η < P.prob (fun x => w ≤ f x) ∧
      ∀ v : ℝ, η < tail P f v ↔ v < w := by
  let good : X → Prop := fun a => η < P.prob (fun x => f a ≤ f x)
  have extract (p : X → Prop) (hp : η < P.prob p) : ∃ a, p a ∧ good a := by
    let s := Finset.univ.filter p
    have hs : s.Nonempty := by
      by_contra hn
      have he : (fun x => flag (p x)) = (fun _ => (0 : ℝ)) := by
        funext x
        apply flag_no
        intro hx
        exact hn ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      unfold Law.prob at hp
      rw [he, Law.avg_const] at hp
      exact (not_lt_of_ge hη) hp
    obtain ⟨a, ha, hmin⟩ := least_on s f hs
    refine ⟨a, (Finset.mem_filter.mp ha).2, ?_⟩
    apply lt_of_lt_of_le hp
    apply Law.prob_mono
    intro y hy
    exact hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
  have hall : η < P.prob (fun _ => True) := by
    unfold Law.prob
    simp only [flag_yes True.intro, Law.avg_const]
    exact hη1
  obtain ⟨a, _, ha⟩ := extract (fun _ => True) hall
  let s := Finset.univ.filter good
  have hs : s.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  obtain ⟨m, hm, hmax⟩ := least_on s (fun x => -f x) hs
  have hgood : good m := (Finset.mem_filter.mp hm).2
  refine ⟨f m, hgood, ?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨x, hx, hxg⟩ := extract (fun x => v < f x) hv
    have hmx : -f m ≤ -f x :=
      hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxg⟩)
    linarith only [hx, hmx]
  · intro hv
    have hh : η < P.prob (fun x => f m ≤ f x) := hgood
    exact hh.trans_le (P.prob_mono (fun x hx => lt_of_lt_of_le hv hx))

/-- Positive part of the payoff above a specified threshold. -/
def excess (f : X → ℝ) (d : ℝ) (x : X) : ℝ := max (f x - d) 0

def halfShift (f : X → ℝ) (d : ℝ) (x : X) : ℝ := (f x - d) / 2

theorem tail_halfShift (P : Law X) (f : X → ℝ) (d v : ℝ) :
    tail P (halfShift f d) v = tail P f (2 * v + d) := by
  unfold tail
  apply congrArg P.prob
  funext x
  apply propext
  change v < (f x - d) / 2 ↔ 2 * v + d < f x
  constructor <;> intro h <;> linarith

theorem avg_excess_le_upside (P : Law X) (f : X → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    P.avg (excess f d) ≤ P.avg (upside f) := by
  apply Law.avg_mono
  intro x
  exact max_le ((sub_le_self (f x) hd).trans (le_max_left _ _)) (le_max_right _ _)

theorem upside_layer_bound (P : Law X) (f : X → ℝ) (d : ℝ) :
    P.avg (upside f) ≤ 3 * d * tail P f 0 + 2 * P.avg (excess (halfShift f d) d) := by
  have hp (x : X) : upside f x ≤
      (3 * d) * flag (0 < f x) + 2 * excess (halfShift f d) d x := by
    change max (f x) 0 ≤ (3 * d) * flag (0 < f x) + 2 * max ((f x - d) / 2 - d) 0
    by_cases hx : 0 < f x
    · rw [max_eq_left hx.le, flag_yes hx]
      linarith only [le_max_left ((f x - d) / 2 - d) (0 : ℝ)]
    · rw [max_eq_right (le_of_not_gt hx), flag_no hx, mul_zero, zero_add]
      exact mul_nonneg (by linarith) (le_max_right _ _)
  have hh := P.avg_mono hp
  rw [Law.avg_add, Law.avg_const_mul, Law.avg_const_mul] at hh
  exact hh

end FiniteLevels

/-- A finite positive linear sum on levels at or above `d`. Its construction
below chooses the breakpoints needed for the particular finite problem. -/
structure TailSum (d : ℝ) where
  eval : (ℝ → ℝ) → ℝ
  add : ∀ f g, eval (fun v => f v + g v) = eval f + eval g
  scale : ∀ c f, eval (fun v => c * f v) = c * eval f
  mono : ∀ {f g : ℝ → ℝ}, (∀ v, d ≤ v → f v ≤ g v) → eval f ≤ eval g

namespace TailSum

variable {d e : ℝ}

def empty (d : ℝ) : TailSum d where
  eval _ := 0
  add _ _ := (zero_add _).symm
  scale c _ := (mul_zero c).symm
  mono := by intro f g h; exact le_rfl

def prepend (Q : TailSum e) (h : d ≤ e) : TailSum d where
  eval f := Q.eval f + (e - d) * f d
  add f g := by
    change Q.eval (fun v => f v + g v) + (e - d) * (f d + g d) =
      (Q.eval f + (e - d) * f d) + (Q.eval g + (e - d) * g d)
    rw [Q.add]
    ring
  scale c f := by
    change Q.eval (fun v => c * f v) + (e - d) * (c * f d) =
      c * (Q.eval f + (e - d) * f d)
    rw [Q.scale]
    ring
  mono := by
    intro f g hfg
    exact add_le_add (Q.mono (fun v hv => hfg v (h.trans hv)))
      (mul_le_mul_of_nonneg_left (hfg d le_rfl) (sub_nonneg.mpr h))

theorem eval_zero (Q : TailSum d) : Q.eval (fun _ => 0) = 0 := by
  simpa only [zero_mul] using Q.scale 0 (fun _ => 1)

theorem eval_eq (Q : TailSum d) {f g : ℝ → ℝ} (h : ∀ v, d ≤ v → f v = g v) :
    Q.eval f = Q.eval g :=
  le_antisymm (Q.mono (fun v hv => (h v hv).le)) (Q.mono (fun v hv => (h v hv).ge))

/-- Exact finite layer summation, proved by removing the smallest breakpoint.
The strict inequality in the indicator selects left endpoints. -/
theorem exact_levels_aux (n : ℕ) : ∀ (s : Finset ℝ) (d : ℝ), s.card ≤ n →
    ∃ Q : TailSum d, ∀ u ∈ s, Q.eval (fun v => flag (v < u)) = max (u - d) 0 := by
  induction n with
  | zero =>
    intro s d hc
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    subst s
    exact ⟨empty d, by simp⟩
  | succ n ih =>
    intro s d hc
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := least_on s (fun x => x) hs
      have hsize : (s.erase a).card ≤ n := by
        rw [Finset.card_erase_of_mem ha]
        exact Nat.sub_le_sub_right hc 1
      obtain ⟨Q, hQ⟩ := ih (s.erase a) (max a d) hsize
      refine ⟨Q.prepend (le_max_right a d), ?_⟩
      intro u hu
      have hrest : Q.eval (fun v => flag (v < u)) = max (u - max a d) 0 := by
        by_cases he : u = a
        · subst u
          have hz : Q.eval (fun v => flag (v < a)) = Q.eval (fun _ => 0) := by
            apply Q.eval_eq
            intro v hv
            exact flag_no (not_lt_of_ge ((le_max_left a d).trans hv))
          rw [hz, Q.eval_zero, max_eq_right (sub_nonpos.mpr (le_max_left a d))]
        · exact hQ u (Finset.mem_erase.mpr ⟨he, hu⟩)
      change Q.eval (fun v => flag (v < u)) + (max a d - d) * flag (d < u) = _
      rw [hrest]
      have hau : a ≤ u := hmin u hu
      rcases lt_or_ge d a with hda | had
      · have hdu := lt_of_lt_of_le hda hau
        rw [max_eq_left hda.le, max_eq_left (sub_nonneg.mpr hau),
          max_eq_left (sub_nonneg.mpr hdu.le), flag_yes hdu]
        ring
      · rw [max_eq_right had, sub_self, zero_mul, add_zero]
    · refine ⟨empty d, ?_⟩
      intro u hu
      exact (hs ⟨u, hu⟩).elim

theorem exact_levels (s : Finset ℝ) (d : ℝ) :
    ∃ Q : TailSum d, ∀ u ∈ s, Q.eval (fun v => flag (v < u)) = max (u - d) 0 :=
  exact_levels_aux s.card s d le_rfl

theorem eval_sum {Y : Type*} (Q : TailSum d) (s : Finset Y) (u : Y → ℝ → ℝ) :
    Q.eval (fun v => ∑ y ∈ s, u y v) = ∑ y ∈ s, Q.eval (u y) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Q.eval_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Q.add, ih]

variable {X : Type*} [Fintype X]

theorem eval_avg (Q : TailSum d) (P : Law X) (h : X → ℝ → ℝ) :
    Q.eval (fun v => P.avg (fun x => h x v)) = P.avg (fun x => Q.eval (h x)) := by
  unfold Law.avg
  rw [Q.eval_sum Finset.univ (fun x v => P.mass x * h x v)]
  exact Finset.sum_congr rfl (fun x _ => Q.scale (P.mass x) (h x))

theorem eval_tail (Q : TailSum d) (P : Law X) (f : X → ℝ)
    (h : ∀ x, Q.eval (fun v => flag (v < f x)) = max (f x - d) 0) :
    Q.eval (tail P f) = P.avg (excess f d) := by
  calc
    Q.eval (tail P f) = P.avg (fun x => Q.eval (fun v => flag (v < f x))) :=
      Q.eval_avg P (fun x v => flag (v < f x))
    _ = P.avg (excess f d) := congrArg P.avg (funext h)

end TailSum

section QuantileVolume

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

/-- Conditional quantile information for every possible fixed source value,
including values which have zero prior probability. -/
structure Quantiles (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ)
    (η : ℝ) (w : ∀ i, A i → ℝ) : Prop where
  high : ∀ i z, η < (prior μ).prob (fun x => w i z ≤ pin i z f x)
  test : ∀ i z v, η < tail (prior μ) (pin i z f) v ↔ v < w i z

theorem exists_quantiles (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hη1 : η < 1) :
    ∃ w : (∀ i, A i → ℝ), Quantiles μ f η w := by
  let ex := fun (i : I) (z : A i) =>
    exists_upper_quantile (prior μ) (pin i z f) hη hη1
  refine ⟨fun i z => Classical.choose (ex i z), ?_, ?_⟩
  · intro i z
    exact (Classical.choose_spec (ex i z)).1
  · intro i z v
    exact (Classical.choose_spec (ex i z)).2 v

theorem Quantiles.count_eq {μ : ∀ i, Law (A i)} {f : (∀ i, A i) → ℝ}
    {η : ℝ} {w : ∀ i, A i → ℝ} (hw : Quantiles μ f η w) (v : ℝ) :
    conditionalCount μ f v η = ∑ i, tail (μ i) (w i) v := by
  unfold conditionalCount
  refine Finset.sum_congr rfl ?_
  intro i _
  change (μ i).prob (fun z => η < tail (prior μ) (pin i z f) v) =
    (μ i).prob (fun z => v < w i z)
  apply congrArg (μ i).prob
  funext z
  exact propext (hw.test i z v)

/-- Integrate the pointwise recurrence with a common finite set of levels.
All three terms use the same positive linear sum. -/
theorem integrate_recurrence (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ)
    {d t η : ℝ} {w : ∀ i, A i → ℝ} (hw : Quantiles μ f η w)
    (hrec : ∀ v, d ≤ v → t ^ 2 * tail (prior μ) f (2 * v + d) ≤
      t ^ 2 * tail (prior μ) f v / 4 + 4 * conditionalCount μ f v η) :
    t ^ 2 * (prior μ).avg (excess (halfShift f d) d) ≤
      (t ^ 2 / 4) * (prior μ).avg (excess f d) +
      4 * ∑ i, (μ i).avg (excess (w i) d) := by
  let U := Finset.univ.image (halfShift f d)
  let V := Finset.univ.image f
  let W : Finset ℝ := Finset.univ.biUnion (fun i => Finset.univ.image (w i))
  obtain ⟨Q, hQ⟩ := TailSum.exact_levels ((U ∪ V) ∪ W) d
  have hs : Q.eval (tail (prior μ) (halfShift f d)) =
      (prior μ).avg (excess (halfShift f d) d) := by
    apply Q.eval_tail
    intro x
    apply hQ
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩))))
  have hf : Q.eval (tail (prior μ) f) = (prior μ).avg (excess f d) := by
    apply Q.eval_tail
    intro x
    apply hQ
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩))))
  have hc : Q.eval (fun v => conditionalCount μ f v η) =
      ∑ i, (μ i).avg (excess (w i) d) := by
    have he : (fun v => conditionalCount μ f v η) =
        (fun v => ∑ i, tail (μ i) (w i) v) := funext hw.count_eq
    rw [he, Q.eval_sum Finset.univ (fun i => tail (μ i) (w i))]
    refine Finset.sum_congr rfl ?_
    intro i _
    apply Q.eval_tail
    intro z
    apply hQ
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩⟩
  calc
    _ = Q.eval (fun v => t ^ 2 * tail (prior μ) (halfShift f d) v) := by
      rw [Q.scale, hs]
    _ ≤ Q.eval (fun v => (t ^ 2 / 4) * tail (prior μ) f v +
        4 * conditionalCount μ f v η) := by
      apply Q.mono
      intro v hv
      change t ^ 2 * tail (prior μ) (halfShift f d) v ≤
        (t ^ 2 / 4) * tail (prior μ) f v + 4 * conditionalCount μ f v η
      rw [tail_halfShift]
      linarith only [hrec v hv]
    _ = _ := by
      rw [Q.add, Q.scale, Q.scale, hf, hc]

/-- In the original payoff units, `d * t` is expected positive payoff.
The quantiles above `d` have enough total excess to finance the policy. -/
theorem quantile_volume [∀ i, LinearOrder (A i)]
    (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ)
    (hf : Monotone f) (hsub : Diminishing f) {d t : ℝ}
    (hd : 0 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1)
    (hscale : (prior μ).avg (upside f) = d * t)
    (hbase : t ≤ baseMass (prior μ) f d)
    (hrare : tail (prior μ) f 0 < (t ^ 2 / 128) ^ 2)
    {w : ∀ i, A i → ℝ} (hw : Quantiles μ f (t ^ 2 / 128) w) :
    d * t ^ 3 / 32 ≤ ∑ i, (μ i).avg (excess (w i) d) := by
  have hrec (v : ℝ) (hv : d ≤ v) :=
    finite_tail_recurrence μ f hf hsub (hd.trans hv) hd ht ht1 hbase hrare
  have hi := integrate_recurrence μ f hw hrec
  have ht2 : t ^ 2 ≤ t := by
    rw [pow_two]
    exact mul_le_of_le_one_right ht.le ht1
  have ht4 : t ^ 2 * t ^ 2 ≤ t := by
    have hh := mul_le_mul ht2 ht2 (sq_nonneg t) ht.le
    linarith only [hh, ht2]
  have hsmall : 12 * tail (prior μ) f 0 ≤ t := by
    linarith only [hrare, ht4, ht]
  have h₁ := mul_le_mul_of_nonneg_left (upside_layer_bound (prior μ) f d) (sq_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left (avg_excess_le_upside (prior μ) f hd) (sq_nonneg t)
  have h₃ := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hd (sq_nonneg t))
  rw [hscale] at h₁ h₂
  linarith only [hi, h₁, h₂, h₃]

end QuantileVolume

section Offers

variable {X : Type*} [Fintype X]

/-- Local weights for a tagged pair. The high and ordinary weights are
allowed to be zero. The cap is the pointwise Bayes feasibility constraint. -/
structure Offer (P : Law X) where
  high : X → ℝ
  low : X → ℝ
  high_nonneg : ∀ y, 0 ≤ high y
  low_nonneg : ∀ y, 0 ≤ low y
  cap : ∀ z, high z + P.avg low ≤ 1

namespace Offer

variable {P : Law X}

def size (R : Offer P) (y : X) : ℝ := R.high y + R.low y

def used (R : Offer P) (z : X) : ℝ := R.high z + P.avg R.low

theorem size_nonneg (R : Offer P) (y : X) : 0 ≤ R.size y :=
  add_nonneg (R.high_nonneg y) (R.low_nonneg y)

theorem used_nonneg (R : Offer P) (z : X) : 0 ≤ R.used z :=
  add_nonneg (R.high_nonneg z) (P.avg_nonneg R.low_nonneg)

theorem residual_nonneg (R : Offer P) (z : X) : 0 ≤ 1 - R.used z :=
  sub_nonneg.mpr (R.cap z)

theorem avg_used (R : Offer P) : P.avg R.used = P.avg R.size := by
  change P.avg (fun z => R.high z + P.avg R.low) =
    P.avg (fun z => R.high z + R.low z)
  rw [Law.avg_add, Law.avg_const, Law.avg_add]

/-- The left tag reveals the state. The right tag announces the ordered
pair of an ordinary state and a high state. Both terms apply when they agree. -/
def send (R : Offer P) (z : X) : X ⊕ (X × X) → ℝ
  | Sum.inl x => (1 - R.used z) * flag (z = x)
  | Sum.inr (x, y) => P.mass x * (R.high y * flag (z = y)) +
      (P.mass y * R.low y) * flag (z = x)

theorem send_nonneg (R : Offer P) (z : X) (m : X ⊕ (X × X)) :
    0 ≤ R.send z m := by
  rcases m with x | ⟨x, y⟩
  · exact mul_nonneg (R.residual_nonneg z) (flag_nonneg _)
  · exact add_nonneg
      (mul_nonneg (P.nonneg x) (mul_nonneg (R.high_nonneg y) (flag_nonneg _)))
      (mul_nonneg (mul_nonneg (P.nonneg y) (R.low_nonneg y)) (flag_nonneg _))

theorem send_total (R : Offer P) (z : X) : ∑ m, R.send z m = 1 := by
  have hflag (c : ℝ) : (∑ x : X, c * flag (z = x)) = c := by
    simp [flag, mul_ite]
  have hrow (x : X) :
      (∑ y, (P.mass x * (R.high y * flag (z = y)) +
        (P.mass y * R.low y) * flag (z = x))) =
        P.mass x * R.high z + P.avg R.low * flag (z = x) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have he : (∑ y, R.high y * flag (z = y)) = R.high z := by
      simp [flag, mul_ite]
    rw [he]
    rfl
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ x, (1 - R.used z) * flag (z = x)) +
    (∑ x, ∑ y, (P.mass x * (R.high y * flag (z = y)) +
      (P.mass y * R.low y) * flag (z = x))) = 1
  simp only [hrow]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.total, hflag, hflag]
  unfold used
  ring

/-- A stochastic kernel on its own source, with no shared randomness. -/
def kernel (R : Offer P) : Kernel X (X ⊕ (X × X)) := fun z =>
  { mass := R.send z
    nonneg := R.send_nonneg z
    total := R.send_total z }

theorem reveal_atom (R : Offer P) (x z : X) :
    P.mass z * (R.kernel z).mass (Sum.inl x) =
      P.mass x * (1 - R.used x) * flag (z = x) := by
  change P.mass z * ((1 - R.used z) * flag (z = x)) = _
  by_cases h : z = x
  · subst z
    ring
  · rw [flag_no h]
    ring

theorem pair_atom (R : Offer P) (x y z : X) :
    P.mass z * (R.kernel z).mass (Sum.inr (x, y)) =
      P.mass x * P.mass y * (R.high y * flag (z = y) + R.low y * flag (z = x)) := by
  change P.mass z * (P.mass x * (R.high y * flag (z = y)) +
    (P.mass y * R.low y) * flag (z = x)) = _
  by_cases hy : z = y
  · subst y
    by_cases hx : z = x
    · subst x
      ring
    · rw [flag_no hx]
      ring
  · by_cases hx : z = x
    · subst x
      rw [flag_no hy]
      ring
    · rw [flag_no hx, flag_no hy]
      ring

/-- The local pair numerator is expressed directly in realized payoffs.
No posterior normalization or positive prior atom assumption is needed. -/
theorem pair_payoff (R : Offer P) (f : X → ℝ) (x y : X) :
    payoffWeight P R.kernel f (Sum.inr (x, y)) =
      P.mass x * P.mass y * (R.high y * f y + R.low y * f x) := by
  unfold payoffWeight Law.avg
  calc
    _ = ∑ z, (P.mass x * P.mass y *
        (R.high y * flag (z = y) + R.low y * flag (z = x))) * f z := by
      refine Finset.sum_congr rfl ?_
      intro z _
      rw [← mul_assoc, R.pair_atom]
    _ = _ := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
      simp [flag, mul_ite, ite_mul] <;> ring

end Offer

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

/-- Aggregate expenditure and the incentive condition for ordinary/high
pairs. The last field guarantees strict acceptance for every counted pair. -/
structure Ready (μ : ∀ i, Law (A i)) (w : ∀ i, A i → ℝ) (d δ : ℝ)
    (R : ∀ i, Offer (μ i)) : Prop where
  total : (∑ i, (μ i).avg (R i).size) = δ
  active : ∀ i y, 0 < (R i).size y → d < w i y
  profitable : ∀ i y u v, 0 < (R i).size y → -d ≤ u → w i y - d ≤ v →
    0 < (R i).high y * v + (R i).low y * u

/-- Construct all local weights from the aggregate quantile excess. The
quantile excess may be concentrated on arbitrarily rare source values. -/
theorem prepare_offers (μ : ∀ i, Law (A i)) (w : ∀ i, A i → ℝ) {d t : ℝ}
    (hd : 0 < d) (ht : 0 < t) (ht1 : t ≤ 1)
    (hmass : d * t ^ 3 / 32 ≤ ∑ i, (μ i).avg (excess (w i) d)) :
    ∃ R : (∀ i, Offer (μ i)), Ready μ w d (t ^ 3 / 256) R := by
  let δ := t ^ 3 / 256
  let c := 1 / (2 * d)
  let a : ∀ i, A i → ℝ := fun i y => flag (d < w i y)
  let b : ∀ i, A i → ℝ := fun i y => c * excess (w i) d y
  let D := ∑ i, (μ i).avg (fun y => a i y + b i y)
  have hd2 : 0 < 2 * d := by linarith
  have hc : 0 ≤ c := div_nonneg zero_le_one hd2.le
  have he : c * (2 * d) = 1 := div_mul_cancel₀ _ hd2.ne'
  have ha (i : I) (y : A i) : 0 ≤ a i y := flag_nonneg _
  have hb (i : I) (y : A i) : 0 ≤ b i y := mul_nonneg hc (le_max_right _ _)
  have hcost (i : I) : 0 ≤ (μ i).avg (fun y => a i y + b i y) :=
    (μ i).avg_nonneg (fun y => add_nonneg (ha i y) (hb i y))
  have hlow : c * (∑ i, (μ i).avg (excess (w i) d)) ≤ D := by
    rw [Finset.mul_sum]
    unfold D
    refine Finset.sum_le_sum ?_
    intro i _
    rw [← Law.avg_const_mul]
    apply Law.avg_mono
    intro y
    exact le_add_of_nonneg_left (ha i y)
  have hD : 4 * δ ≤ D := by
    have h₁ := mul_le_mul_of_nonneg_left hmass hc
    have h₂ : c * (2 * d) * t ^ 3 = 1 * t ^ 3 := by rw [he]
    unfold δ
    linarith only [h₁, h₂, hlow]
  have hδ : 0 < δ := div_pos (pow_pos ht _) (by linarith)
  have hδ1 : δ ≤ 1 / 256 := by
    have ht2 : t ^ 2 ≤ t := by
      rw [pow_two]
      exact mul_le_of_le_one_right ht.le ht1
    have ht3 := mul_le_mul_of_nonneg_right ht2 ht.le
    unfold δ
    linarith only [ht3, ht2, ht1]
  have hD0 : 0 < D := by linarith only [hD, hδ]
  let β := δ / D
  have hβ : 0 < β := div_pos hδ hD0
  have hβ1 : β ≤ 1 / 4 := by
    apply (div_le_iff₀ hD0).mpr
    linarith only [hD]
  have hβD : β * D = δ := div_mul_cancel₀ _ hD0.ne'
  have hbD (i : I) : (μ i).avg (b i) ≤ D := by
    calc
      _ ≤ (μ i).avg (fun y => a i y + b i y) :=
        (μ i).avg_mono (fun y => le_add_of_nonneg_left (ha i y))
      _ ≤ D := Finset.single_le_sum
        (f := fun j => (μ j).avg (fun y => a j y + b j y))
        (fun j _ => hcost j) (Finset.mem_univ i)
  let R : ∀ i, Offer (μ i) := fun i =>
    { high := fun y => β * a i y
      low := fun y => β * b i y
      high_nonneg := fun y => mul_nonneg hβ.le (ha i y)
      low_nonneg := fun y => mul_nonneg hβ.le (hb i y)
      cap := by
        intro z
        change β * a i z + (μ i).avg (fun y => β * b i y) ≤ 1
        rw [Law.avg_const_mul]
        have h₁ := mul_le_mul_of_nonneg_left (hbD i) hβ.le
        have h₂ : β * a i z ≤ β := mul_le_of_le_one_right hβ.le (flag_le_one _)
        linarith only [h₁, h₂, hβD, hβ1, hδ1] }
  have hactive (i : I) (y : A i) (hy : 0 < (R i).size y) : d < w i y := by
    by_contra hn
    change 0 < β * flag (d < w i y) + β * (c * max (w i y - d) 0) at hy
    rw [flag_no hn, max_eq_right (sub_nonpos.mpr (le_of_not_gt hn))] at hy
    simp at hy
  refine ⟨R, ?_, hactive, ?_⟩
  · calc
      (∑ i, (μ i).avg (R i).size) =
          ∑ i, β * (μ i).avg (fun y => a i y + b i y) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← Law.avg_const_mul]
        apply congrArg (μ i).avg
        funext y
        exact (mul_add β (a i y) (b i y)).symm
      _ = β * D := (Finset.mul_sum _ _ _).symm
      _ = t ^ 3 / 256 := hβD
  · intro i y u v hy hu hv
    have hw := hactive i y hy
    have hbd : b i y * (2 * d) = w i y - d := by
      change c * max (w i y - d) 0 * (2 * d) = _
      rw [max_eq_left (sub_nonneg.mpr hw.le), mul_right_comm, he, one_mul]
    have hlo := mul_le_mul_of_nonneg_left hu (hb i y)
    have hpos : 0 < v + b i y * u := by
      linarith only [hw, hbd, hlo, hv]
    change 0 < β * flag (d < w i y) * v + β * b i y * u
    rw [flag_yes hw, mul_one, mul_assoc β (b i y) u, ← mul_add]
    exact mul_pos hβ hpos

/-- Product of truthful residual fractions outside the single tagged source. -/
def residual (μ : ∀ i, Law (A i)) (R : ∀ i, Offer (μ i)) (i : I)
    (x : ∀ i, A i) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (1 - (R j).used (x j))

theorem residual_nonneg (μ : ∀ i, Law (A i)) (R : ∀ i, Offer (μ i))
    (i : I) (x : ∀ i, A i) : 0 ≤ residual μ R i x :=
  Finset.prod_nonneg (fun j _ => (R j).residual_nonneg (x j))

/-- A union bound on the mass spent at other sources. This holds for every
state event, without any independence between the event and the residuals. -/
theorem ordinary_survives (μ : ∀ i, Law (A i)) (R : ∀ i, Offer (μ i))
    (i : I) (p : (∀ j, A j) → Prop) :
    (prior μ).prob p - (∑ j, (μ j).avg (R j).size) ≤
      (prior μ).avg (fun x => residual μ R i x * flag (p x)) := by
  have hu (x : ∀ j, A j) (s : Finset I) :
      1 ≤ (∏ j ∈ s, (1 - (R j).used (x j))) + ∑ j ∈ s, (R j).used (x j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hs : 0 ≤ ∑ k ∈ s, (R k).used (x k) :=
        Finset.sum_nonneg (fun k _ => (R k).used_nonneg _)
      have h₁ := mul_le_mul_of_nonneg_left ih ((R j).residual_nonneg (x j))
      have h₂ := mul_nonneg ((R j).used_nonneg (x j)) hs
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      linarith only [h₁, h₂]
  have hp (x : ∀ j, A j) : flag (p x) ≤
      residual μ R i x * flag (p x) + ∑ j, (R j).used (x j) := by
    by_cases hx : p x
    · rw [flag_yes hx, mul_one]
      have h := hu x (Finset.univ.erase i)
      have he := Finset.sum_erase_add Finset.univ
        (fun j => (R j).used (x j)) (Finset.mem_univ i)
      unfold residual
      linarith only [h, he, (R i).used_nonneg (x i)]
    · rw [flag_no hx, mul_zero, zero_add]
      exact Finset.sum_nonneg (fun j _ => (R j).used_nonneg _)
  have hh := (prior μ).avg_mono hp
  rw [Law.avg_add, Law.avg_sum] at hh
  have he : (∑ j, (prior μ).avg (fun x => (R j).used (x j))) =
      ∑ j, (μ j).avg (R j).size := by
    refine Finset.sum_congr rfl ?_
    intro j _
    exact (avg_coordinate μ j (R j).used).trans (R j).avg_used
  rw [he] at hh
  unfold Law.prob
  linarith only [hh]

/-- For each active high value the residual mass of ordinary states with
strictly profitable pair numerator is bounded below uniformly. -/
theorem profitable_ordinary [∀ i, LinearOrder (A i)]
    (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ)
    (hf : Monotone f) (hsub : Diminishing f)
    {w : ∀ i, A i → ℝ} {R : ∀ i, Offer (μ i)} {d t η δ : ℝ}
    (hw : Quantiles μ f η w) (hR : Ready μ w d δ R)
    (hd : 0 ≤ d) (hη : 0 < η) (hrare : tail (prior μ) f 0 < η * η)
    (hbase : t ≤ baseMass (prior μ) f d)
    (i : I) (y : A i) (hy : 0 < (R i).size y) :
    t - η - δ < (prior μ).avg (fun x => residual μ R i x *
      flag (0 < (R i).high y * pin i y f x + (R i).low y * f x)) := by
  let p : (∀ j, A j) → Prop := fun x =>
    0 < (R i).high y * pin i y f x + (R i).low y * f x
  have hgain := quantile_gain μ f hf hsub i y
    (hd.trans_lt (hR.active i y hy)) hη hrare (hw.high i y) hbase
  have hinc : (prior μ).prob (fun x => -d ≤ f x ∧ w i y - d ≤ pin i y f x) ≤
      (prior μ).prob p := by
    apply Law.prob_mono
    intro x hx
    exact hR.profitable i y (f x) (pin i y f x) hy hx.1 hx.2
  have hs := ordinary_survives μ R i p
  rw [hR.total] at hs
  exact lt_of_lt_of_le (sub_lt_sub_right (hgain.trans_le hinc) δ) hs

end Offers
end Persuasion
end



noncomputable section
open Classical
open scoped BigOperators

namespace Persuasion

section Contributions

variable {X : Type*} {M : Type*} [Fintype X] [Fintype M]

/-- The ex ante success contribution of one message. -/
def contribution (P : Law X) (K : Kernel X M) (f : X → ℝ) (weak : Bool) (m : M) : ℝ :=
  messageMass P K m * flag (accepted P K f weak m)

theorem messageMass_nonneg (P : Law X) (K : Kernel X M) (m : M) :
    0 ≤ messageMass P K m := P.avg_nonneg (fun x => (K x).nonneg m)

theorem contribution_nonneg (P : Law X) (K : Kernel X M) (f : X → ℝ)
    (weak : Bool) (m : M) : 0 ≤ contribution P K f weak m :=
  mul_nonneg (messageMass_nonneg P K m) (flag_nonneg _)

theorem contribution_zero (P : Law X) (K : Kernel X M) (f : X → ℝ)
    (weak : Bool) (m : M) (h : ∀ x, (K x).mass m = 0) :
    contribution P K f weak m = 0 := by
  have he : (fun x => (K x).mass m) = (fun _ => (0 : ℝ)) := funext h
  unfold contribution messageMass
  rw [he, Law.avg_const, zero_mul]

theorem contribution_le_success (P : Law X) (K : Kernel X M) (f : X → ℝ)
    (weak : Bool) (m : M) : contribution P K f weak m ≤ success P K f weak :=
  Finset.single_le_sum (f := contribution P K f weak)
    (fun j _ => contribution_nonneg P K f weak j) (Finset.mem_univ m)

namespace Certificate

variable {P : Law X} {f g : X → ℝ} {weak : Bool}

/-- A joint recommendation policy implements the certified accepted mass.
The receiver remains free to accept the other message as well. -/
def recommend (c : Certificate P f g weak) : Kernel X Bool := fun x =>
  { mass := fun b => if b = true then g x else 1 - g x
    nonneg := by
      intro b
      split
      · exact c.lower x
      · exact sub_nonneg.mpr (c.upper x)
    total := by
      rw [Fintype.sum_bool]
      simp <;> ring }

theorem recommend_success (c : Certificate P f g weak) :
    P.avg g ≤ success P c.recommend f weak := by
  refine le_trans ?_ (contribution_le_success P c.recommend f weak true)
  by_cases hp : 0 < P.avg g
  · have hm : messageMass P c.recommend true = P.avg g := by
      simp [messageMass, recommend]
    have hv : payoffWeight P c.recommend f true = P.avg (fun x => g x * f x) := by
      simp [payoffWeight, recommend]
    have ha : accepted P c.recommend f weak true := by
      unfold accepted
      rw [hv]
      cases weak
      · exact c.strict_obedience rfl hp
      · exact c.obedient
    unfold contribution
    rw [hm, flag_yes ha, mul_one]
  · exact (le_of_not_gt hp).trans (contribution_nonneg _ _ _ _ _)

end Certificate

/-- The numerical joint value can be defined without fixing any particular
finite message alphabet. Both directions of the certificate reduction hold. -/
def finiteJointSup (P : Law X) (f : X → ℝ) (weak : Bool) : ℝ :=
  sSup {r : ℝ | ∃ g : X → ℝ, Certificate P f g weak ∧ P.avg g = r}

theorem finiteJointSup_value (P : Law X) (f : X → ℝ) (weak : Bool) :
    FiniteJointValue P f weak (finiteJointSup P f weak) := by
  let S : Set ℝ := {r | ∃ g : X → ℝ, Certificate P f g weak ∧ P.avg g = r}
  have hb : BddAbove S := by
    refine ⟨1, ?_⟩
    intro r hr
    obtain ⟨g, hc, rfl⟩ := hr
    exact P.avg_le_one hc.upper
  have hn : S.Nonempty := by
    let g := jointRule P (reveal X) f weak
    exact ⟨P.avg g, g, jointRule_certificate P (reveal X) f weak, rfl⟩
  change FiniteJointValue P f weak (sSup S)
  constructor
  · intro T _ K
    apply le_csSup hb
    exact ⟨jointRule P K f weak, jointRule_certificate P K f weak,
      avg_jointRule P K f weak⟩
  · intro b h
    apply csSup_le hn
    intro r hr
    obtain ⟨g, hc, rfl⟩ := hr
    exact hc.recommend_success.trans (h Bool hc.recommend)

end Contributions

section ProfileCounting

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

abbrev Tagged (Y : Type*) := Y ⊕ (Y × Y)

/-- Exactly one source announces a pair. All other messages reveal the
corresponding component of the ordinary state. -/
def announce (i : I) (y : A i) (x : ∀ j, A j) : ∀ j, Tagged (A j) :=
  Function.update (fun j => Sum.inl (x j) : ∀ j, Tagged (A j)) i (Sum.inr (x i, y))

theorem announce_self (i : I) (y : A i) (x : ∀ j, A j) :
    announce i y x i = Sum.inr (x i, y) := by
  unfold announce
  rw [Function.update_self]

theorem announce_other {i j : I} (h : j ≠ i) (y : A i) (x : ∀ j, A j) :
    announce i y x j = Sum.inl (x j) := by
  unfold announce
  rw [Function.update_of_ne h]

def ticketMap (p : Σ i, A i × (∀ j, A j)) : ∀ j, Tagged (A j) :=
  announce p.1 p.2.1 p.2.2

/-- The message profile determines the tagged source, the high value and
all entries of the ordinary vector, including its entry at the tagged source. -/
theorem ticketMap_injective : Function.Injective (ticketMap (A := A)) := by
  rintro ⟨i, y, x⟩ ⟨k, z, u⟩ h
  change announce i y x = announce k z u at h
  have hik : i = k := by
    by_contra hn
    have he := congrFun h i
    rw [announce_self, announce_other hn] at he
    cases he
  subst k
  have he := congrFun h i
  rw [announce_self, announce_self] at he
  have hp : (x i, y) = (u i, z) := Sum.inr.inj he
  have hy : y = z := congrArg Prod.snd hp
  have hx : x = u := by
    funext j
    by_cases hj : j = i
    · subst j
      exact congrArg Prod.fst hp
    · have he' := congrFun h j
      rw [announce_other hj, announce_other hj] at he'
      exact Sum.inl.inj he'
  subst z
  subst u
  rfl

theorem sum_embedded_le {Y Z : Type*} [Fintype Y] [Fintype Z]
    (e : Y → Z) (he : Function.Injective e) (F : Z → ℝ) (hF : ∀ z, 0 ≤ F z) :
    (∑ y, F (e y)) ≤ ∑ z, F z := by
  calc
    _ = ∑ z ∈ Finset.univ.image e, F z := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ z, F z := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun z _ _ => hF z)

theorem sum_announcements_le (F : (∀ j, Tagged (A j)) → ℝ) (hF : ∀ m, 0 ≤ F m) :
    (∑ i, ∑ y : A i, ∑ x : (∀ j, A j), F (announce i y x)) ≤ ∑ m, F m := by
  have h := sum_embedded_le (ticketMap (A := A)) ticketMap_injective F hF
  rw [Fintype.sum_sigma] at h
  simp only [Fintype.sum_prod_type, ticketMap] at h
  exact h

theorem all_equal_flags (z x : ∀ j, A j) :
    (∏ j, flag (z j = x j)) = flag (z = x) := by
  by_cases he : z = x
  · subst x
    simp [flag]
  · have hn : ∃ j, z j ≠ x j := by
      by_contra h
      apply he
      funext j
      by_contra hj
      exact h ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hn
    rw [flag_no he]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (flag_no hj)

theorem fixed_flags (x z : ∀ j, A j) (i : I) (y : A i) :
    (∏ j ∈ Finset.univ.erase i, flag (z j = x j)) * flag (z i = y) =
      flag (z = Function.update x i y) := by
  rw [← all_equal_flags z (Function.update x i y),
    ← Finset.prod_erase_mul Finset.univ
      (fun j => flag (z j = Function.update x i y j)) (Finset.mem_univ i),
    Function.update_self]
  apply congrArg (fun a : ℝ => a * flag (z i = y))
  refine Finset.prod_congr rfl ?_
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

abbrev offerPolicy (μ : ∀ i, Law (A i)) (R : ∀ i, Offer (μ i)) :
    Kernel (∀ i, A i) (∀ i, Tagged (A i)) :=
  productPolicy (fun i => (R i).kernel)

def pairFactor (μ : ∀ i, Law (A i)) (R : ∀ i, Offer (μ i)) (i : I)
    (y : A i) (x : ∀ j, A j) : ℝ :=
  (prior μ).mass x * (μ i).mass y * residual μ R i x

theorem pairFactor_nonneg (μ : ∀ i, Law (A i)) (R : ∀ i, Offer (μ i))
    (i : I) (y : A i) (x : ∀ j, A j) : 0 ≤ pairFactor μ R i y x :=
  mul_nonneg (mul_nonneg ((prior μ).nonneg x) ((μ i).nonneg y))
    (residual_nonneg μ R i x)

/-- Joint state and message mass for a single tagged profile. The two
terms are added even when the ordinary and high values coincide. -/
theorem announce_joint_atom (μ : ∀ i, Law (A i)) (R : ∀ i, Offer (μ i))
    (i : I) (y : A i) (x z : ∀ j, A j) :
    (prior μ).mass z * (offerPolicy μ R z).mass (announce i y x) =
      pairFactor μ R i y x * ((R i).high y * flag (z = Function.update x i y) +
        (R i).low y * flag (z = x)) := by
  let T : I → ℝ := fun j => (μ j).mass (z j) *
    ((R j).kernel (z j)).mass (announce i y x j)
  have hprod : (prior μ).mass z * (offerPolicy μ R z).mass (announce i y x) =
      ∏ j, T j := by
    change (∏ j, (μ j).mass (z j)) *
      (∏ j, ((R j).kernel (z j)).mass (announce i y x j)) = _
    rw [← Finset.prod_mul_distrib]
  have hi : T i = (μ i).mass (x i) * (μ i).mass y *
      ((R i).high y * flag (z i = y) + (R i).low y * flag (z i = x i)) := by
    unfold T
    rw [announce_self]
    exact (R i).pair_atom (x i) y (z i)
  have hr : (∏ j ∈ Finset.univ.erase i, T j) =
      ((∏ j ∈ Finset.univ.erase i, (μ j).mass (x j)) * residual μ R i x) *
        (∏ j ∈ Finset.univ.erase i, flag (z j = x j)) := by
    unfold residual
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j hj
    unfold T
    rw [announce_other (Finset.mem_erase.mp hj).1]
    exact (R j).reveal_atom (x j) (z j)
  have hx : (prior μ).mass x =
      (∏ j ∈ Finset.univ.erase i, (μ j).mass (x j)) * (μ i).mass (x i) :=
    (Finset.prod_erase_mul _ (fun j => (μ j).mass (x j)) (Finset.mem_univ i)).symm
  have hself : Function.update x i (x i) = x := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · rw [Function.update_of_ne hj]
  have he := fixed_flags x z i (x i)
  rw [hself] at he
  rw [hprod, ← Finset.prod_erase_mul Finset.univ T (Finset.mem_univ i),
    hr, hi, pairFactor, hx, ← fixed_flags x z i y, ← he]
  ring

/-- The receiver's payoff numerator at the entire product profile. -/
theorem announce_payoff (μ : ∀ i, Law (A i)) (R : ∀ i, Offer (μ i))
    (f : (∀ j, A j) → ℝ) (i : I) (y : A i) (x : ∀ j, A j) :
    payoffWeight (prior μ) (offerPolicy μ R) f (announce i y x) =
      pairFactor μ R i y x * ((R i).high y * pin i y f x + (R i).low y * f x) := by
  unfold payoffWeight Law.avg
  calc
    _ = ∑ z, (pairFactor μ R i y x *
        ((R i).high y * flag (z = Function.update x i y) +
          (R i).low y * flag (z = x))) * f z := by
      refine Finset.sum_congr rfl ?_
      intro z _
      rw [← mul_assoc, announce_joint_atom]
    _ = _ := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
      simp [flag, mul_ite, ite_mul, pin] <;> ring

theorem announce_mass (μ : ∀ i, Law (A i)) (R : ∀ i, Offer (μ i))
    (i : I) (y : A i) (x : ∀ j, A j) :
    messageMass (prior μ) (offerPolicy μ R) (announce i y x) =
      pairFactor μ R i y x * (R i).size y := by
  simpa only [payoffWeight, messageMass, pin, mul_one, Offer.size] using
    announce_payoff μ R (fun _ => 1) i y x

/-- A strictly profitable pair contributes its full message mass under
both acceptance conventions. Null messages need no posterior division. -/
theorem announce_contribution (μ : ∀ i, Law (A i)) (R : ∀ i, Offer (μ i))
    (f : (∀ j, A j) → ℝ) (weak : Bool) (i : I) (y : A i) (x : ∀ j, A j) :
    pairFactor μ R i y x * (R i).size y *
      flag (0 < (R i).high y * pin i y f x + (R i).low y * f x) ≤
      contribution (prior μ) (offerPolicy μ R) f weak (announce i y x) := by
  unfold contribution
  rw [announce_mass]
  rcases (pairFactor_nonneg μ R i y x).eq_or_lt with hz | hp
  · simp only [← hz, zero_mul, le_refl]
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp.le ((R i).size_nonneg y))
    apply flag_mono
    intro h
    unfold accepted
    rw [announce_payoff]
    cases weak
    · exact mul_pos hp h
    · exact (mul_pos hp h).le

/-- Summing over the ordinary state recovers its full prior law, weighted
by the truthful residual probabilities outside the tagged coordinate. -/
theorem announce_row_lower (μ : ∀ i, Law (A i)) (R : ∀ i, Offer (μ i))
    (f : (∀ j, A j) → ℝ) (weak : Bool) (i : I) (y : A i) {k : ℝ}
    (hs : 0 < (R i).size y → k ≤ (prior μ).avg (fun x => residual μ R i x *
      flag (0 < (R i).high y * pin i y f x + (R i).low y * f x))) :
    (μ i).mass y * (k * (R i).size y) ≤
      ∑ x, contribution (prior μ) (offerPolicy μ R) f weak (announce i y x) := by
  let u : (∀ j, A j) → ℝ := fun x => residual μ R i x *
    flag (0 < (R i).high y * pin i y f x + (R i).low y * f x)
  have h : (μ i).mass y * (k * (R i).size y) ≤
      ((μ i).mass y * (R i).size y) * (prior μ).avg u := by
    rw [mul_comm k, ← mul_assoc]
    rcases ((R i).size_nonneg y).eq_or_lt with hz | hp
    · simp only [← hz, mul_zero, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left (hs hp) (mul_nonneg ((μ i).nonneg y) hp.le)
  refine h.trans ?_
  unfold Law.avg
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro x _
  refine le_trans ?_ (announce_contribution μ R f weak i y x)
  apply le_of_eq
  unfold u pairFactor
  ring

theorem offers_success (μ : ∀ i, Law (A i)) (R : ∀ i, Offer (μ i))
    (f : (∀ j, A j) → ℝ) (weak : Bool) {k δ : ℝ}
    (htotal : (∑ i, (μ i).avg (R i).size) = δ)
    (hs : ∀ i y, 0 < (R i).size y → k ≤ (prior μ).avg (fun x =>
      residual μ R i x * flag (0 < (R i).high y * pin i y f x + (R i).low y * f x))) :
    k * δ ≤ success (prior μ) (offerPolicy μ R) f weak := by
  calc
    _ = ∑ i, ∑ y, (μ i).mass y * (k * (R i).size y) := by
      rw [← htotal, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      exact ((μ i).avg_const_mul k (R i).size).symm
    _ ≤ ∑ i, ∑ y, ∑ x, contribution (prior μ) (offerPolicy μ R) f weak
        (announce i y x) := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact Finset.sum_le_sum (fun y _ => announce_row_lower μ R f weak i y (hs i y))
    _ ≤ _ := sum_announcements_le (contribution (prior μ) (offerPolicy μ R) f weak)
      (contribution_nonneg (prior μ) (offerPolicy μ R) f weak)

end ProfileCounting

section FiniteGuarantee

universe u
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type u} [∀ i, Fintype (A i)]

/-- Finite local message alphabets may depend on the instance. -/
def ProductAtLeast (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ)
    (weak : Bool) (r : ℝ) : Prop :=
  ∃ (B : I → Type u) (b : ∀ i, Fintype (B i)),
    letI : ∀ i, Fintype (B i) := b
    ∃ K : ∀ i, Kernel (A i) (B i), r ≤ success (prior μ) (productPolicy K) f weak

theorem ProductAtLeast.of_kernel {B : I → Type u} [∀ i, Fintype (B i)]
    (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ) (weak : Bool) {r : ℝ}
    (K : ∀ i, Kernel (A i) (B i)) (h : r ≤ success (prior μ) (productPolicy K) f weak) :
    ProductAtLeast μ f weak r := by
  refine ⟨B, (fun i => inferInstance), ?_⟩
  exact ⟨K, h⟩

theorem guarantee_arithmetic {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (t ^ 2 / 128) ^ 2 ≤ (t - t ^ 2 / 128 - t ^ 3 / 256) * (t ^ 3 / 256) ∧
    (t ^ 2 / 128) ^ 2 ≤ 2 * t := by
  have ht2 : t ^ 2 ≤ t := by
    rw [pow_two]
    exact mul_le_of_le_one_right ht.le ht1
  have ht3 : t ^ 3 ≤ t := by
    have h := mul_le_mul_of_nonneg_right ht2 ht.le
    linarith only [h, ht2]
  have ht4 : t ^ 4 ≤ t := by
    have h := mul_le_mul_of_nonneg_right ht3 ht.le
    linarith only [h, ht2]
  have hhalf : t / 2 ≤ t - t ^ 2 / 128 - t ^ 3 / 256 := by
    linarith only [ht2, ht3, ht]
  have hprod := mul_le_mul_of_nonneg_right hhalf
    (div_nonneg (pow_nonneg ht.le 3) (show (0 : ℝ) ≤ 256 by linarith))
  constructor
  · linarith only [hprod, pow_pos ht 4]
  · linarith only [ht4, ht]

variable [∀ i, LinearOrder (A i)]

/-- The rare-positive-payoff case combines the integrated tail estimate
with feasible local experiments and a count of disjoint successful profiles. -/
theorem finite_rare_policy (μ : ∀ i, Law (A i)) (f : (∀ j, A j) → ℝ)
    (weak : Bool) (hf : Monotone f) (hsub : Diminishing f) {d t : ℝ}
    (hd : 0 < d) (ht : 0 < t) (ht1 : t ≤ 1)
    (hscale : (prior μ).avg (upside f) = d * t)
    (hbase : t ≤ baseMass (prior μ) f d)
    (hrare : tail (prior μ) f 0 < (t ^ 2 / 128) ^ 2) :
    ∃ R : (∀ i, Offer (μ i)),
      (t ^ 2 / 128) ^ 2 ≤ success (prior μ) (offerPolicy μ R) f weak := by
  have hη : 0 < t ^ 2 / 128 := div_pos (pow_pos ht _) (by linarith)
  have ht2 : t ^ 2 ≤ t := by
    rw [pow_two]
    exact mul_le_of_le_one_right ht.le ht1
  have hη1 : t ^ 2 / 128 < 1 := by linarith only [ht2, ht1]
  obtain ⟨w, hw⟩ := exists_quantiles μ f hη.le hη1
  have hvol := quantile_volume μ f hf hsub hd.le ht ht1 hscale hbase hrare hw
  obtain ⟨R, hR⟩ := prepare_offers μ w hd ht ht1 hvol
  have hr : tail (prior μ) f 0 < (t ^ 2 / 128) * (t ^ 2 / 128) := by
    rw [← pow_two]
    exact hrare
  refine ⟨R, (guarantee_arithmetic ht ht1).1.trans ?_⟩
  apply offers_success μ R f weak hR.total
  intro i y hy
  exact (profitable_ordinary μ f hf hsub hw hR hd.le hη hr hbase i y hy).le

/-- Finite ordered-source theorem from the obedience certificate. All
marginal laws, including those with null atoms, are allowed. -/
theorem finite_ordered_certificate (μ : ∀ i, Law (A i)) (f : (∀ j, A j) → ℝ)
    (weak : Bool) (hf : Monotone f) (hsub : Diminishing f) {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) {g : (∀ j, A j) → ℝ}
    (hc : Certificate (prior μ) f g weak) (hg : q / 2 < (prior μ).avg g) :
    ProductAtLeast μ f weak (q ^ 4 / 2 ^ 22) := by
  let t := q / 4
  have ht : 0 < t := by unfold t; linarith
  have ht1 : t ≤ 1 := by unfold t; linarith
  have hg' : 2 * t < (prior μ).avg g := by unfold t; linarith only [hg]
  have he : q ^ 4 / 2 ^ 22 = (t ^ 2 / 128) ^ 2 := by unfold t; ring
  rw [he]
  by_cases hr : (t ^ 2 / 128) ^ 2 ≤ success (prior μ) (reveal (∀ j, A j)) f weak
  · apply ProductAtLeast.of_kernel μ f weak (fun i => reveal (A i))
    rw [product_reveal]
    exact hr
  have htail : tail (prior μ) f 0 ≤ success (prior μ) (reveal (∀ j, A j)) f weak := by
    rw [success_reveal]
    apply Law.prob_mono
    intro x hx
    cases weak
    · exact hx
    · exact hx.le
  have hrare := lt_of_le_of_lt htail (lt_of_not_ge hr)
  have hp : 0 < (prior μ).avg (upside f) := by
    by_contra hn
    have hnon : 0 ≤ (prior μ).avg (upside f) :=
      (prior μ).avg_nonneg (fun x => le_max_right (f x) 0)
    have hz := le_antisymm (le_of_not_gt hn) hnon
    obtain ⟨hw, hle⟩ := hc.no_upside (by linarith only [ht, hg']) hz
    have hs : (prior μ).avg g ≤ success (prior μ) (reveal (∀ j, A j)) f weak := by
      rw [success_reveal, hw]
      exact hle
    exact hr (((guarantee_arithmetic ht ht1).2.trans hg'.le).trans hs)
  let d := (prior μ).avg (upside f) / t
  have hd : 0 < d := div_pos hp ht
  have hscale : (prior μ).avg (upside f) = d * t := (div_mul_cancel₀ _ ht.ne').symm
  have hbase : t ≤ baseMass (prior μ) f d := (hc.good_mass hd hg' hscale.le).le
  obtain ⟨R, hR⟩ := finite_rare_policy μ f weak hf hsub hd ht ht1 hscale hbase hrare
  exact ProductAtLeast.of_kernel μ f weak (fun i => (R i).kernel) hR

/-- The sender's joint benchmark is a supremum, which need not be attained. -/
theorem finite_ordered_value (μ : ∀ i, Law (A i)) (f : (∀ j, A j) → ℝ)
    (weak : Bool) (hf : Monotone f) (hsub : Diminishing f) {q J : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hv : FiniteJointValue (prior μ) f weak J)
    (hJ : q ≤ J) : ProductAtLeast μ f weak (q ^ 4 / 2 ^ 22) := by
  obtain ⟨g, hc, hg⟩ := certificate_of_finite_value (prior μ) f weak hv hq hJ
  exact finite_ordered_certificate μ f weak hf hsub hq hq1 hc hg

theorem finite_ordered_supremum (μ : ∀ i, Law (A i)) (f : (∀ j, A j) → ℝ)
    (weak : Bool) (hf : Monotone f) (hsub : Diminishing f) {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hJ : q ≤ finiteJointSup (prior μ) f weak) :
    ProductAtLeast μ f weak (q ^ 4 / 2 ^ 22) :=
  finite_ordered_value μ f weak hf hsub hq hq1
    (finiteJointSup_value (prior μ) f weak) hJ

end FiniteGuarantee

section ColumnReduction

variable {X : Type*} {M : Type*}

/-- A nontrivial dependence among more columns than rows. Elimination
uses multiplication by a nonzero pivot, avoiding division in the induction. -/
theorem column_relation (t : Finset X) (s : Finset M) (a : X → M → ℝ)
    (hc : t.card < s.card) :
    ∃ d : M → ℝ, (∀ x ∈ t, ∑ m ∈ s, d m * a x m = 0) ∧
      ∃ m ∈ s, d m ≠ 0 := by
  induction t using Finset.induction_on generalizing s a with
  | empty =>
    have hs : 0 < s.card := by simpa using hc
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hs
    exact ⟨fun _ => 1, by simp, j, hj, one_ne_zero⟩
  | @insert x t hx ih =>
    have hcs : t.card + 1 < s.card := by simpa [hx] using hc
    by_cases hp : ∃ j ∈ s, a x j ≠ 0
    · obtain ⟨j, hj, hp⟩ := hp
      have hsize : t.card < (s.erase j).card := by
        rw [Finset.card_erase_of_mem hj]
        exact Nat.sub_le_sub_right hcs 1
      let b : X → M → ℝ := fun y k => a x j * a y k - a x k * a y j
      obtain ⟨d, hd, k, hk, hdk⟩ := ih (s.erase j) b hsize
      let D : M → ℝ := fun m => if m = j then -(∑ l ∈ s.erase j, d l * a x l)
        else a x j * d m
      have hDj : D j = -(∑ l ∈ s.erase j, d l * a x l) := by simp [D]
      have hD (l : M) (hl : l ∈ s.erase j) : D l = a x j * d l := by
        simp [D, (Finset.mem_erase.mp hl).1]
      have he (y : X) : (∑ l ∈ s, D l * a y l) = ∑ l ∈ s.erase j, d l * b y l := by
        rw [← Finset.sum_erase_add s (fun l => D l * a y l) hj, hDj, neg_mul,
          Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro l hl
        rw [hD l hl]
        unfold b
        ring
      refine ⟨D, ?_, k, (Finset.mem_erase.mp hk).2, ?_⟩
      · intro y hy
        rw [he]
        rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          apply Finset.sum_eq_zero
          intro l _
          unfold b
          ring
        · exact hd y hy
      · rw [hD k hk]
        exact mul_ne_zero hp hdk
    · obtain ⟨d, hd, j, hj, hdj⟩ := ih s a ((Nat.lt_succ_self _).trans hcs)
      refine ⟨d, ?_, j, hj, hdj⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with hy | hy
      · subst y
        apply Finset.sum_eq_zero
        intro m hm
        have hz : a x m = 0 := by
          by_contra hn
          exact hp ⟨m, hm, hn⟩
        rw [hz, mul_zero]
      · exact hd y hy

variable [Fintype X]

/-- A profitable direction preserving all state probabilities can be
oriented to decrease some column. A column identically zero in all states
has zero objective contribution. -/
theorem improving_direction (a : X → M → ℝ) (c : M → ℝ)
    (ha : ∀ x m, 0 ≤ a x m) (hc : ∀ m, (∀ x, a x m = 0) → c m = 0)
    (s : Finset M) (hs : Fintype.card X < s.card) :
    ∃ d : M → ℝ, (∀ x, ∑ m ∈ s, d m * a x m = 0) ∧
      0 ≤ (∑ m ∈ s, d m * c m) ∧ ∃ j ∈ s, d j < 0 := by
  have ht : (Finset.univ : Finset X).card < s.card := by
    rw [Finset.card_univ]
    exact hs
  obtain ⟨v, hv, j, hj, hvj⟩ := column_relation Finset.univ s a ht
  have hv' (x : X) : ∑ m ∈ s, v m * a x m = 0 := hv x (Finset.mem_univ x)
  have horient : ∃ d : M → ℝ, (∀ x, ∑ m ∈ s, d m * a x m = 0) ∧
      0 ≤ (∑ m ∈ s, d m * c m) ∧ d j ≠ 0 := by
    rcases le_total 0 (∑ m ∈ s, v m * c m) with h | h
    · exact ⟨v, hv', h, hvj⟩
    · refine ⟨fun m => -v m, ?_, ?_, neg_ne_zero.mpr hvj⟩
      · intro x
        simp only [neg_mul, Finset.sum_neg_distrib, hv', neg_zero]
      · simp only [neg_mul, Finset.sum_neg_distrib]
        exact neg_nonneg.mpr h
  obtain ⟨d, hd, hgain, hdj⟩ := horient
  by_cases hn : ∃ k ∈ s, d k < 0
  · exact ⟨d, hd, hgain, hn⟩
  have hpos (m : M) (hm : m ∈ s) : 0 ≤ d m :=
    le_of_not_gt (fun h => hn ⟨m, hm, h⟩)
  have hz : (∑ m ∈ s, d m * c m) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    by_cases hm0 : d m = 0
    · rw [hm0, zero_mul]
    · have hcol (x : X) : a x m = 0 := by
        have hle := Finset.single_le_sum (f := fun k => d k * a x k)
          (fun k hk => mul_nonneg (hpos k hk) (ha x k)) hm
        rw [hd x] at hle
        have he := le_antisymm hle (mul_nonneg (hpos m hm) (ha x m))
        exact (mul_eq_zero.mp he).resolve_left hm0
      rw [hc m hcol, mul_zero]
  refine ⟨fun m => -d m, ?_, ?_, j, hj, ?_⟩
  · intro x
    simp only [neg_mul, Finset.sum_neg_distrib, hd, neg_zero]
  · simp only [neg_mul, Finset.sum_neg_distrib, hz, neg_zero, le_refl]
  · exact neg_neg_of_pos (lt_of_le_of_ne (hpos j hj) (Ne.symm hdj))

/-- Move to the first boundary along an improving dependence. At least
one message weight vanishes, every row sum is fixed, and value cannot fall. -/
theorem shrink_columns (a : X → M → ℝ) (c : M → ℝ)
    (ha : ∀ x m, 0 ≤ a x m) (hc : ∀ m, (∀ x, a x m = 0) → c m = 0)
    (s : Finset M) (hs : Fintype.card X < s.card)
    (w : M → ℝ) (hw : ∀ m ∈ s, 0 ≤ w m) :
    ∃ j ∈ s, ∃ r : M → ℝ, (∀ m ∈ s.erase j, 0 ≤ r m) ∧
      (∀ x, (∑ m ∈ s.erase j, r m * a x m) = ∑ m ∈ s, w m * a x m) ∧
      (∑ m ∈ s, w m * c m) ≤ ∑ m ∈ s.erase j, r m * c m := by
  obtain ⟨d, hd, hg, k, hk, hdk⟩ := improving_direction a c ha hc s hs
  let N := s.filter (fun m => d m < 0)
  let ratio : M → ℝ := fun m => w m / (-d m)
  have hN : N.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hdk⟩⟩
  obtain ⟨j, hjN, hmin⟩ := least_on N ratio hN
  have hj : j ∈ s := (Finset.mem_filter.mp hjN).1
  have hdj : d j < 0 := (Finset.mem_filter.mp hjN).2
  let α := ratio j
  have hα : 0 ≤ α := div_nonneg (hw j hj) (neg_nonneg.mpr hdj.le)
  let r : M → ℝ := fun m => w m + α * d m
  have hrj : r j = 0 := by
    have he : α * (-d j) = w j := div_mul_cancel₀ _ (neg_pos.mpr hdj).ne'
    unfold r
    linarith only [he]
  have hr (m : M) (hm : m ∈ s) : 0 ≤ r m := by
    rcases lt_or_ge (d m) 0 with h | h
    · have hle : α ≤ w m / (-d m) :=
        hmin m (Finset.mem_filter.mpr ⟨hm, h⟩)
      have he := (le_div_iff₀ (neg_pos.mpr h)).mp hle
      unfold r
      linarith only [he]
    · exact add_nonneg (hw m hm) (mul_nonneg hα h)
  have hstep (v : M → ℝ) : (∑ m ∈ s.erase j, r m * v m) =
      (∑ m ∈ s, w m * v m) + α * ∑ m ∈ s, d m * v m := by
    have he := Finset.sum_erase_add s (fun m => r m * v m) hj
    rw [hrj, zero_mul, add_zero] at he
    rw [he, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro m _
    unfold r
    ring
  refine ⟨j, hj, r, fun m hm => hr m (Finset.mem_erase.mp hm).2, ?_, ?_⟩
  · intro x
    rw [hstep (a x), hd x, mul_zero, add_zero]
  · rw [hstep c]
    exact le_add_of_nonneg_right (mul_nonneg hα hg)

theorem sparse_weights_aux (a : X → M → ℝ) (c : M → ℝ)
    (ha : ∀ x m, 0 ≤ a x m) (hc : ∀ m, (∀ x, a x m = 0) → c m = 0)
    (n : ℕ) : ∀ s : Finset M, s.card ≤ n → ∀ w : M → ℝ, (∀ m ∈ s, 0 ≤ w m) →
    ∃ u : Finset M, ∃ r : M → ℝ, u.card ≤ Fintype.card X ∧
      (∀ m ∈ u, 0 ≤ r m) ∧
      (∀ x, (∑ m ∈ u, r m * a x m) = ∑ m ∈ s, w m * a x m) ∧
      (∑ m ∈ s, w m * c m) ≤ ∑ m ∈ u, r m * c m := by
  induction n with
  | zero =>
    intro s hs w hw
    exact ⟨s, w, hs.trans (Nat.zero_le _), hw, fun _ => rfl, le_rfl⟩
  | succ n ih =>
    intro s hs w hw
    rcases le_or_gt s.card (Fintype.card X) with h | h
    · exact ⟨s, w, h, hw, fun _ => rfl, le_rfl⟩
    · obtain ⟨j, hj, r, hr, he, hg⟩ := shrink_columns a c ha hc s h w hw
      have hsize : (s.erase j).card ≤ n := by
        rw [Finset.card_erase_of_mem hj]
        exact Nat.sub_le_sub_right hs 1
      obtain ⟨u, v, hu, hv, he', hg'⟩ := ih (s.erase j) hsize r hr
      exact ⟨u, v, hu, hv, fun x => (he' x).trans (he x), hg.trans hg'⟩

variable [Fintype M]

/-- Reweighting a message multiplies its entire column by a constant.
The row constraints make the new experiment a stochastic kernel. -/
structure Tilt (K : Kernel X M) where
  weight : M → ℝ
  nonneg : ∀ m, 0 ≤ weight m
  total : ∀ x, ∑ m, weight m * (K x).mass m = 1

namespace Tilt

variable {K : Kernel X M}

def original (K : Kernel X M) : Tilt K where
  weight _ := 1
  nonneg _ := zero_le_one
  total x := by simp [(K x).total]

def kernel (T : Tilt K) : Kernel X M := fun x =>
  { mass := fun m => T.weight m * (K x).mass m
    nonneg := fun m => mul_nonneg (T.nonneg m) ((K x).nonneg m)
    total := T.total x }

def support (T : Tilt K) : Finset M := Finset.univ.filter (fun m => T.weight m ≠ 0)

theorem mass_outside (T : Tilt K) (m : M) (hm : m ∉ T.support) (x : X) :
    (T.kernel x).mass m = 0 := by
  have hz : T.weight m = 0 := by
    by_contra hn
    exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hn⟩)
  change T.weight m * (K x).mass m = 0
  rw [hz, zero_mul]

/-- Delete the zero-weight labels from the actual message type. -/
def restricted (T : Tilt K) : Kernel X ↥(T.support) := fun x =>
  { mass := fun m => (T.kernel x).mass m.val
    nonneg := fun m => (T.kernel x).nonneg m.val
    total := by
      calc
        (∑ m : ↥(T.support), (T.kernel x).mass m.val) =
            ∑ m ∈ T.support, (T.kernel x).mass m :=
          Finset.sum_attach T.support (T.kernel x).mass
        _ = ∑ m, (T.kernel x).mass m := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro m _ hm
          exact T.mass_outside m hm x
        _ = 1 := (T.kernel x).total }

end Tilt

/-- A single local experiment can be reweighted to have at most as many
active labels as states, maximizing against the specified linear objective
at least as well as the supplied starting weights. -/
theorem sparse_tilt (K : Kernel X M) (c : M → ℝ)
    (hc : ∀ m, (∀ x, (K x).mass m = 0) → c m = 0) (T : Tilt K) :
    ∃ U : Tilt K, U.support.card ≤ Fintype.card X ∧
      (∑ m, T.weight m * c m) ≤ ∑ m, U.weight m * c m := by
  let a : X → M → ℝ := fun x m => (K x).mass m
  obtain ⟨s, r, hs, hr, he, hg⟩ := sparse_weights_aux a c
    (fun x m => (K x).nonneg m) hc (Finset.univ : Finset M).card Finset.univ
    le_rfl T.weight (fun m _ => T.nonneg m)
  let w : M → ℝ := fun m => if m ∈ s then r m else 0
  have hw (v : M → ℝ) : (∑ m, w m * v m) = ∑ m ∈ s, r m * v m := by
    have hfilter : Finset.univ.filter (fun m => m ∈ s) = s := by
      ext m
      simp
    simp only [w, ite_mul, zero_mul, ← Finset.sum_filter, hfilter]
  let U : Tilt K :=
    { weight := w
      nonneg := by
        intro m
        by_cases hm : m ∈ s
        · simpa only [w, if_pos hm] using hr m hm
        · simp [w, hm]
      total := by
        intro x
        change (∑ m, w m * a x m) = 1
        rw [hw, he x]
        exact T.total x }
  refine ⟨U, ?_, ?_⟩
  · have hsub : U.support ⊆ s := by
      intro m hm
      have hn : w m ≠ 0 := (Finset.mem_filter.mp hm).2
      by_contra h
      exact hn (if_neg h)
    exact (Finset.card_le_card hsub).trans hs
  · change (∑ m, T.weight m * c m) ≤ ∑ m, w m * c m
    rw [hw]
    exact hg

end ColumnReduction

section ProductReduction

universe u v
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type u} [∀ i, Fintype (A i)]
variable {B : I → Type v} [∀ i, Fintype (B i)]

/-- Local column scalings multiply a whole profile's mass and payoff
numerator by the same factor. Its acceptance decision is therefore unchanged
whenever that factor is positive. -/
theorem scaled_contribution (μ : ∀ i, Law (A i)) (K : ∀ i, Kernel (A i) (B i))
    (f : (∀ j, A j) → ℝ) (weak : Bool) (T : ∀ i, Tilt (K i)) (m : ∀ i, B i) :
    contribution (prior μ) (productPolicy (fun i => (T i).kernel)) f weak m =
      (∏ i, (T i).weight (m i)) * contribution (prior μ) (productPolicy K) f weak m := by
  let w := ∏ i, (T i).weight (m i)
  let L := productPolicy (fun i => (T i).kernel)
  have hn : 0 ≤ w := Finset.prod_nonneg (fun i _ => (T i).nonneg _)
  have hmass (x : ∀ i, A i) : (L x).mass m = w * (productPolicy K x).mass m := by
    change (∏ i, (T i).weight (m i) * (K i (x i)).mass (m i)) =
      (∏ i, (T i).weight (m i)) * ∏ i, (K i (x i)).mass (m i)
    rw [Finset.prod_mul_distrib]
  have hm : messageMass (prior μ) L m = w * messageMass (prior μ) (productPolicy K) m := by
    unfold messageMass
    simp only [hmass, Law.avg_const_mul]
  have hp : payoffWeight (prior μ) L f m = w * payoffWeight (prior μ) (productPolicy K) f m := by
    unfold payoffWeight
    simp only [hmass, mul_assoc, Law.avg_const_mul]
  change contribution (prior μ) L f weak m = w * contribution (prior μ) (productPolicy K) f weak m
  unfold contribution
  rw [hm]
  rcases hn.eq_or_lt with hz | hpos
  · simp only [← hz, zero_mul]
  · unfold accepted
    rw [hp, willing_scale weak hpos, mul_assoc]

def tiltValue (K : ∀ i, Kernel (A i) (B i)) (c : (∀ i, B i) → ℝ)
    (T : ∀ i, Tilt (K i)) : ℝ :=
  ∑ m, (∏ i, (T i).weight (m i)) * c m

/-- With all other experiments fixed, the objective is linear in the
weights at one source. -/
theorem improve_coordinate (K : ∀ i, Kernel (A i) (B i)) (c : (∀ i, B i) → ℝ)
    (hc : ∀ m i, (∀ z, (K i z).mass (m i) = 0) → c m = 0)
    (T : ∀ i, Tilt (K i)) (i : I) :
    ∃ U : (∀ j, Tilt (K j)), (∀ j, j ≠ i → U j = T j) ∧
      (U i).support.card ≤ Fintype.card (A i) ∧ tiltValue K c T ≤ tiltValue K c U := by
  let C : B i → ℝ := fun b => ∑ m : (∀ j, B j),
    flag (b = m i) * ((∏ j ∈ Finset.univ.erase i, (T j).weight (m j)) * c m)
  have hC (b : B i) (hb : ∀ z, (K i z).mass b = 0) : C b = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    by_cases he : b = m i
    · have hz : c m = 0 := hc m i (fun z => by rw [← he]; exact hb z)
      rw [hz, mul_zero, mul_zero]
    · rw [flag_no he, zero_mul]
  have hlinear (U : ∀ j, Tilt (K j)) (hu : ∀ j, j ≠ i → U j = T j) :
      tiltValue K c U = ∑ b, (U i).weight b * C b := by
    unfold tiltValue C
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro m _
    have he : (∏ j ∈ Finset.univ.erase i, (U j).weight (m j)) =
        ∏ j ∈ Finset.univ.erase i, (T j).weight (m j) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      rw [hu j (Finset.mem_erase.mp hj).1]
    rw [← Finset.prod_erase_mul Finset.univ
      (fun j => (U j).weight (m j)) (Finset.mem_univ i), he]
    simp [flag, mul_ite, ite_mul] <;> ring
  obtain ⟨u, hu, hval⟩ := sparse_tilt (K i) C hC (T i)
  let U := Function.update T i u
  have hUi : U i = u := Function.update_self _ _ _
  have hsame (j : I) (hji : j ≠ i) : U j = T j := Function.update_of_ne hji _ _
  refine ⟨U, hsame, ?_, ?_⟩
  · rw [hUi]
    exact hu
  · rw [hlinear T (fun _ _ => rfl), hlinear U hsame, hUi]
    exact hval

theorem thin_multilinear (K : ∀ i, Kernel (A i) (B i)) (c : (∀ i, B i) → ℝ)
    (hc : ∀ m i, (∀ z, (K i z).mass (m i) = 0) → c m = 0) (s : Finset I) :
    ∃ T : (∀ i, Tilt (K i)), (∀ i ∈ s, (T i).support.card ≤ Fintype.card (A i)) ∧
      (∑ m, c m) ≤ tiltValue K c T := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i => Tilt.original (K i), by simp, ?_⟩
    simp [tiltValue, Tilt.original]
  | @insert i s hi ih =>
    obtain ⟨T, hT, hval⟩ := ih
    obtain ⟨U, hsame, hu, hnew⟩ := improve_coordinate K c hc T i
    refine ⟨U, ?_, hval.trans hnew⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with hj | hj
    · subst j
      exact hu
    · have hji : j ≠ i := by
        intro he
        subst j
        exact hi hj
      rw [hsame j hji]
      exact hT j hj

/-- Restricting every alphabet to its positive-weight labels leaves the
full success probability unchanged. Outside that image a local column is zero. -/
theorem restrict_success (μ : ∀ i, Law (A i)) (K : ∀ i, Kernel (A i) (B i))
    (f : (∀ j, A j) → ℝ) (weak : Bool) (T : ∀ i, Tilt (K i)) :
    success (prior μ) (productPolicy (fun i => (T i).restricted)) f weak =
      success (prior μ) (productPolicy (fun i => (T i).kernel)) f weak := by
  let e : (∀ i, ↥((T i).support)) → (∀ i, B i) := fun m i => (m i).val
  let F := contribution (prior μ) (productPolicy (fun i => (T i).kernel)) f weak
  have he : Function.Injective e := by
    intro m n h
    funext i
    exact Subtype.ext (congrFun h i)
  have hz (m : ∀ i, B i) (hm : m ∉ Finset.univ.image e) : F m = 0 := by
    have hn : ∃ i, m i ∉ (T i).support := by
      by_contra h
      have hall (i : I) : m i ∈ (T i).support := by
        by_contra hi
        exact h ⟨i, hi⟩
      let u : ∀ i, ↥((T i).support) := fun i => ⟨m i, hall i⟩
      exact hm (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
    obtain ⟨i, hi⟩ := hn
    apply contribution_zero
    intro x
    change (∏ j, ((T j).kernel (x j)).mass (m j)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((T i).mass_outside (m i) hi (x i))
  calc
    _ = ∑ m : (∀ i, ↥((T i).support)), F (e m) := by
      unfold success
      refine Finset.sum_congr rfl ?_
      intro m _
      rfl
    _ = ∑ m ∈ Finset.univ.image e, F m := (Finset.sum_image he.injOn).symm
    _ = ∑ m, F m := Finset.sum_subset (Finset.subset_univ _)
      (fun m _ hm => hz m hm)
    _ = _ := rfl

/-- Support reduction for an arbitrary product experiment, with no
restriction on the realized payoff or the marginal probabilities. -/
theorem product_support_reduction (μ : ∀ i, Law (A i))
    (K : ∀ i, Kernel (A i) (B i)) (f : (∀ j, A j) → ℝ) (weak : Bool) :
    ∃ T : (∀ i, Tilt (K i)), (∀ i, (T i).support.card ≤ Fintype.card (A i)) ∧
      success (prior μ) (productPolicy K) f weak ≤
        success (prior μ) (productPolicy (fun i => (T i).restricted)) f weak := by
  let c := contribution (prior μ) (productPolicy K) f weak
  have hc (m : ∀ i, B i) (i : I) (h : ∀ z, (K i z).mass (m i) = 0) : c m = 0 := by
    apply contribution_zero
    intro x
    change (∏ j, (K j (x j)).mass (m j)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i) (h (x i))
  obtain ⟨T, hT, hv⟩ := thin_multilinear K c hc Finset.univ
  refine ⟨T, fun i => hT i (Finset.mem_univ i), ?_⟩
  rw [restrict_success μ K f weak T]
  refine hv.trans ?_
  apply le_of_eq
  unfold tiltValue success
  refine Finset.sum_congr rfl ?_
  intro m _
  exact (scaled_contribution μ K f weak T m).symm

/-- A source with `s` states is allowed at most `s` messages. In particular
this gives a two-message policy whenever every source is binary. -/
def BoundedProductAtLeast (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ)
    (weak : Bool) (r : ℝ) : Prop :=
  ∃ (D : I → Type u) (b : ∀ i, Fintype (D i)),
    letI : ∀ i, Fintype (D i) := b
    (∀ i, Fintype.card (D i) ≤ Fintype.card (A i)) ∧
      ∃ L : ∀ i, Kernel (A i) (D i), r ≤ success (prior μ) (productPolicy L) f weak

theorem ProductAtLeast.bounded {μ : ∀ i, Law (A i)} {f : (∀ j, A j) → ℝ}
    {weak : Bool} {r : ℝ} (h : ProductAtLeast μ f weak r) :
    BoundedProductAtLeast μ f weak r := by
  obtain ⟨D, b, K, hK⟩ := h
  letI : ∀ i, Fintype (D i) := b
  obtain ⟨T, hT, hv⟩ := product_support_reduction μ K f weak
  refine ⟨(fun i => ↥((T i).support)), (fun i => inferInstance), ?_⟩
  constructor
  · intro i
    rw [Fintype.card_coe]
    exact hT i
  · exact ⟨fun i => (T i).restricted, hK.trans hv⟩

theorem finite_ordered_bounded [∀ i, LinearOrder (A i)]
    (μ : ∀ i, Law (A i)) (f : (∀ j, A j) → ℝ) (weak : Bool)
    (hf : Monotone f) (hsub : Diminishing f) {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hJ : q ≤ finiteJointSup (prior μ) f weak) :
    BoundedProductAtLeast μ f weak (q ^ 4 / 2 ^ 22) :=
  (finite_ordered_supremum μ f weak hf hsub hq hq1 hJ).bounded

end ProductReduction
end Persuasion
end



noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace Persuasion

section FiniteThresholds

universe u
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type u} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]

/-- Two sufficient statistics for the finite construction. The lower bound
on upside permits increasing the payoff scale before applying the tail bound. -/
theorem finite_ordered_thresholds (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ)
    (weak : Bool) (hf : Monotone f) (hsub : Diminishing f) {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1)
    (h : (weak = true ∧ q / 2 ≤ (prior μ).prob (fun x => 0 ≤ f x)) ∨
      ∃ d : ℝ, 0 < d ∧ q / 4 ≤ baseMass (prior μ) f d ∧
        d * (q / 4) ≤ (prior μ).avg (upside f)) :
    ProductAtLeast μ f weak (q ^ 4 / 2 ^ 22) := by
  let t := q / 4
  have ht : 0 < t := by unfold t; linarith
  have ht1 : t ≤ 1 := by unfold t; linarith
  have he : q ^ 4 / 2 ^ 22 = (t ^ 2 / 128) ^ 2 := by unfold t; ring
  rw [he]
  have hrev (hr : (t ^ 2 / 128) ^ 2 ≤ success (prior μ) (reveal (∀ i, A i)) f weak) :
      ProductAtLeast μ f weak ((t ^ 2 / 128) ^ 2) := by
    apply ProductAtLeast.of_kernel μ f weak (fun i => reveal (A i))
    rw [product_reveal]
    exact hr
  rcases h with ⟨hw, hb⟩ | ⟨d, hd, hb, hu⟩
  · apply hrev
    rw [success_reveal, hw]
    have hn : 2 * t ≤ (prior μ).prob (fun x => 0 ≤ f x) := by
      unfold t
      linarith only [hb]
    exact (guarantee_arithmetic ht ht1).2.trans hn
  · by_cases hr : (t ^ 2 / 128) ^ 2 ≤ tail (prior μ) f 0
    · apply hrev
      rw [success_reveal]
      refine hr.trans ?_
      apply Law.prob_mono
      intro x hx
      cases weak
      · exact hx
      · exact hx.le
    · let D := (prior μ).avg (upside f) / t
      have hdD : d ≤ D := (le_div_iff₀ ht).mpr hu
      have hD : 0 < D := hd.trans_le hdD
      have hscale : (prior μ).avg (upside f) = D * t :=
        (div_mul_cancel₀ _ ht.ne').symm
      have hbase : t ≤ baseMass (prior μ) f D := by
        refine hb.trans ?_
        apply Law.prob_mono
        intro x hx
        exact (neg_le_neg hdD).trans hx
      obtain ⟨R, hR⟩ := finite_rare_policy μ f weak hf hsub hD ht ht1 hscale hbase
        (lt_of_not_ge hr)
      exact ProductAtLeast.of_kernel μ f weak (fun i => (R i).kernel) hR

end FiniteThresholds

section MeasuredExperiments

variable {X : Type*} [MeasurableSpace X] {B M : Type*} [Fintype B] [Fintype M]

/-- A finite observation of a possibly infinite measurable state space. -/
structure Label (X : Type*) [MeasurableSpace X] (B : Type*) where
  get : X → B
  fibres : ∀ b, MeasurableSet {x | get x = b}

/-- Success of a finite-message experiment on a general prior. The posterior
numerator integrates the realized payoff against the likelihood of the message. -/
def measuredSuccess (P : Measure X) (K : Kernel X M) (f : X → ℝ) (weak : Bool) : ℝ :=
  ∑ m, (∫ x, (K x).mass m ∂P) *
    flag (willing weak (∫ x, (K x).mass m * f x ∂P))

theorem willing_mono (weak : Bool) {a b : ℝ} (h : a ≤ b) :
    willing weak a → willing weak b := by
  cases weak
  · exact fun ha => lt_of_lt_of_le ha h
  · exact fun ha => le_trans ha h

/-- Restricting a real integrable function to a measurable event preserves
integrability. This proof only requires the basic Bochner integral API. -/
theorem real_integrable_indicator {P : Measure X} {f : X → ℝ} {E : Set X}
    (hf : Integrable f P) (hE : MeasurableSet E) :
    Integrable (E.indicator f) P := by
  apply hf.mono (hf.aestronglyMeasurable.indicator hE)
  refine Filter.Eventually.of_forall ?_
  intro x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
  · have hz : E.indicator f x = 0 := by simp [Set.indicator, hx]
    rw [hz, norm_zero]
    exact norm_nonneg _

/-- Splitting the measure into its restrictions identifies the integral
of an indicator with the corresponding set integral. -/
theorem real_integral_indicator {P : Measure X} {f : X → ℝ} {E : Set X}
    (hE : MeasurableSet E) :
    (∫ x, E.indicator f x ∂P) = ∫ x in E, f x ∂P := by
  have hs : E.indicator f =ᵐ[P.restrict E] f := by
    refine Filter.Eventually.mono (ae_restrict_mem hE) ?_
    intro x hx
    exact Set.indicator_of_mem hx f
  have ht : E.indicator f =ᵐ[P.restrict Eᶜ] (fun _ => 0) := by
    refine Filter.Eventually.mono (ae_restrict_mem hE.compl) ?_
    intro x hx
    have hn : x ∉ E := hx
    simp [Set.indicator, hn]
  rw [← integral_congr_ae hs]
  by_cases hi : Integrable (E.indicator f) (P.restrict E)
  · have hj : Integrable (E.indicator f) (P.restrict Eᶜ) :=
      (integrable_congr ht).mpr (by simp)
    have he := integral_add_measure hi hj
    rw [Measure.restrict_add_restrict_compl hE, integral_congr_ae ht,
      integral_zero, add_zero] at he
    exact he
  · have hn : ¬Integrable (E.indicator f) P :=
      fun h => hi (h.mono_measure Measure.restrict_le_self)
    rw [integral_undef hn, integral_undef hi]

theorem real_setIntegral_const {P : Measure X} {E : Set X} (c : ℝ) :
    (∫ _ in E, c ∂P) = P.real E * c := by
  simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]

namespace Label

/-- A function of a measurable finite label is measurable. -/
theorem measurable (C : Label X B) (w : B → ℝ) :
    Measurable (fun x => w (C.get x)) := by
  intro s _
  have he : (fun x => w (C.get x)) ⁻¹' s =
      ⋃ b : B, ⋃ (_ : w b ∈ s), {x | C.get x = b} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion (fun b => MeasurableSet.iUnion (fun _ => C.fibres b))

/-- Integration over the fibres of a label, including all null fibres. -/
theorem weighted (C : Label X B) (P : Measure X) [IsProbabilityMeasure P]
    {f : X → ℝ} (hf : Integrable f P) (w : B → ℝ) :
    Integrable (fun x => w (C.get x) * f x) P ∧
    (∫ x, w (C.get x) * f x ∂P) =
      ∑ b, w b * ∫ x in {x | C.get x = b}, f x ∂P := by
  let v : B → X → ℝ := fun b x => w b * ({z | C.get z = b} : Set X).indicator f x
  have hi (b : B) : Integrable (v b) P :=
    (real_integrable_indicator hf (C.fibres b)).const_mul (w b)
  have hv (b : B) : (∫ x, v b x ∂P) =
      w b * ∫ x in {x | C.get x = b}, f x ∂P := by
    unfold v
    rw [integral_const_mul, real_integral_indicator (C.fibres b)]
  have hsum (s : Finset B) : Integrable (fun x => ∑ b ∈ s, v b x) P ∧
      (∫ x, ∑ b ∈ s, v b x ∂P) = ∑ b ∈ s, ∫ x, v b x ∂P := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_const _, by simp⟩
    | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      refine ⟨(hi b).add ih.1, ?_⟩
      rw [integral_add (hi b) ih.1, ih.2]
  have he : (fun x => w (C.get x) * f x) = (fun x => ∑ b, v b x) := by
    funext x
    rw [Finset.sum_eq_single (C.get x)]
    · simp [v, Set.indicator]
    · intro b _ hb
      simp [v, Set.indicator, Ne.symm hb]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [he]
  have h := hsum Finset.univ
  refine ⟨h.1, h.2.trans ?_⟩
  exact Finset.sum_congr rfl (fun b _ => hv b)

theorem linear (C : Label X B) (P : Measure X) [IsProbabilityMeasure P] (w : B → ℝ) :
    Integrable (fun x => w (C.get x)) P ∧
    (∫ x, w (C.get x) ∂P) = ∑ b, P.real {x | C.get x = b} * w b := by
  have h := C.weighted P (f := fun _ => (1 : ℝ)) (integrable_const _) w
  simp only [mul_one, real_setIntegral_const] at h
  refine ⟨h.1, h.2.trans ?_⟩
  exact Finset.sum_congr rfl (fun b _ => mul_comm _ _) 

def law (C : Label X B) (P : Measure X) [IsProbabilityMeasure P] : Law B where
  mass b := P.real {x | C.get x = b}
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    have h := (C.linear P (fun _ => 1)).2
    simpa using h.symm

theorem average (C : Label X B) (P : Measure X) [IsProbabilityMeasure P] (w : B → ℝ) :
    (C.law P).avg w = ∫ x, w (C.get x) ∂P :=
  (C.linear P w).2.symm

/-- A cellwise lower bound on the payoff integral suffices for lifting any
finite experiment. The induced message masses agree exactly. -/
theorem lift_success (C : Label X B) (P : Measure X) [IsProbabilityMeasure P]
    (f : X → ℝ) (hf : Integrable f P) (F : B → ℝ)
    (hF : ∀ b, (C.law P).mass b * F b ≤ ∫ x in {x | C.get x = b}, f x ∂P)
    (K : Kernel B M) (weak : Bool) :
    success (C.law P) K F weak ≤ measuredSuccess P (fun x => K (C.get x)) f weak := by
  unfold success measuredSuccess
  refine Finset.sum_le_sum ?_
  intro m _
  have hm : messageMass (C.law P) K m = ∫ x, (K (C.get x)).mass m ∂P :=
    C.average P (fun b => (K b).mass m)
  have hp : payoffWeight (C.law P) K F m ≤ ∫ x, (K (C.get x)).mass m * f x ∂P := by
    rw [(C.weighted P hf (fun b => (K b).mass m)).2]
    unfold payoffWeight Law.avg
    refine Finset.sum_le_sum ?_
    intro b _
    calc
      _ = (K b).mass m * ((C.law P).mass b * F b) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hF b) ((K b).nonneg m)
  rw [← hm]
  exact mul_le_mul_of_nonneg_left (flag_mono (willing_mono weak hp))
    (messageMass_nonneg _ _ _)

/-- A single finite penalty can cover the losses on all exceptional cells.
This permits integrable payoffs with no common lower bound. -/
theorem exists_penalty (C : Label X B) (P : Measure X) [IsProbabilityMeasure P]
    (f : X → ℝ) (hf : Integrable f P) (F N : B → ℝ)
    (hN : ∀ b, 0 ≤ N b) (hsafe : ∀ x, N (C.get x) = 0 → F (C.get x) ≤ f x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b, (C.law P).mass b * (F b - L * N b) ≤
      ∫ x in {x | C.get x = b}, f x ∂P := by
  let Q := C.law P
  let V : B → ℝ := fun b => ∫ x in {x | C.get x = b}, f x ∂P
  let r : B → ℝ := fun b => (Q.mass b * F b - V b) / (Q.mass b * N b)
  let L := ∑ b, max (r b) 0
  have hL : 0 ≤ L := Finset.sum_nonneg (fun b _ => le_max_right _ _)
  have hr (b : B) : r b ≤ L := by
    refine (le_max_left _ (0 : ℝ)).trans ?_
    exact Finset.single_le_sum (f := fun j => max (r j) 0)
      (fun j _ => le_max_right _ _) (Finset.mem_univ b)
  refine ⟨L, hL, ?_⟩
  intro b
  rcases (hN b).eq_or_lt with hz | hn
  · have hc : Integrable (fun _ : X => F b) P := integrable_const _
    calc
      _ = ∫ _ in {x | C.get x = b}, F b ∂P := by
        change P.real {x | C.get x = b} * (F b - L * N b) = _
        rw [← hz, mul_zero, sub_zero, real_setIntegral_const]
      _ ≤ _ := by
        apply integral_mono_ae (hc.mono_measure Measure.restrict_le_self)
          (hf.mono_measure Measure.restrict_le_self)
        refine Filter.Eventually.mono (ae_restrict_mem (C.fibres b)) ?_
        intro x hx
        have he : C.get x = b := hx
        have hs := hsafe x (by rw [he, ← hz])
        rw [he] at hs
        exact hs
  · rcases (Q.nonneg b).eq_or_lt with hz | hp
    · have hnull : P {x | C.get x = b} = 0 := by
        by_contra h
        have hpos : 0 < Q.mass b := ENNReal.toReal_pos h (measure_ne_top P _)
        exact (lt_irrefl _ (hpos.trans_le hz.ge))
      change Q.mass b * (F b - L * N b) ≤ _
      rw [← hz, zero_mul, Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
    · have hle : Q.mass b * F b - V b ≤ L * (Q.mass b * N b) :=
        (div_le_iff₀ (mul_pos hp hn)).mp (hr b)
      change Q.mass b * (F b - L * N b) ≤ V b
      linarith only [hle]

end Label
end MeasuredExperiments

section MeasuredProducts

universe u v
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type u} [∀ i, MeasurableSpace (A i)]
variable {B : I → Type v} [∀ i, Fintype (B i)]

/-- Every local likelihood is measurable in the local source. There is no
common random variable in the product kernel. -/
def MeasurableProductAtLeast (P : Measure (∀ i, A i)) (f : (∀ i, A i) → ℝ)
    (weak : Bool) (r : ℝ) : Prop :=
  ∃ (D : I → Type u) (b : ∀ i, Fintype (D i)),
    letI : ∀ i, Fintype (D i) := b
    ∃ K : ∀ i, Kernel (A i) (D i),
      (∀ i m, Measurable (fun x => (K i x).mass m)) ∧
      r ≤ measuredSuccess P (productPolicy K) f weak

namespace Label

def vector (C : ∀ i, Label (A i) (B i)) : Label (∀ i, A i) (∀ i, B i) where
  get x i := (C i).get (x i)
  fibres := by
    intro b
    have he : {x : (∀ i, A i) | (fun i => (C i).get (x i)) = b} =
        ⋂ i, (fun x : (∀ j, A j) => x i) ⁻¹' {z | (C i).get z = b i} := by
      ext x
      simp [funext_iff]
    rw [he]
    exact MeasurableSet.iInter (fun i => ((C i).fibres (b i)).preimage (measurable_pi_apply i))

/-- The pushforward of the independent prior by local finite observations
is exactly the finite product prior used in the grid argument. -/
theorem product_law (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    (C : ∀ i, Label (A i) (B i)) :
    (vector C).law (Measure.pi μ) = prior (fun i => (C i).law (μ i)) := by
  apply Law.mass_ext
  intro b
  let E : ∀ i, Set (A i) := fun i => {z | (C i).get z = b i}
  have he : {x | (vector C).get x = b} = Set.pi Set.univ E := by
    ext x
    simp [vector, E, funext_iff, Set.mem_pi]
  change ((Measure.pi μ) {x | (vector C).get x = b}).toReal =
    ∏ i, (μ i (E i)).toReal
  rw [he, Measure.pi_pi, ENNReal.toReal_prod]

end Label

/-- The finite policy lifts using only the local label. Extra accepted
messages caused by the cellwise payoff comparison are retained. -/
theorem product_from_labels {D : I → Type u} [∀ i, Fintype (D i)]
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    (C : ∀ i, Label (A i) (D i)) (f : (∀ i, A i) → ℝ)
    (hf : Integrable f (Measure.pi μ)) (F : (∀ i, D i) → ℝ)
    (hF : ∀ b, ((Label.vector C).law (Measure.pi μ)).mass b * F b ≤
      ∫ x in {x | (Label.vector C).get x = b}, f x ∂(Measure.pi μ))
    (weak : Bool) {r : ℝ}
    (h : ProductAtLeast (fun i => (C i).law (μ i)) F weak r) :
    MeasurableProductAtLeast (Measure.pi μ) f weak r := by
  obtain ⟨M, b, K, hK⟩ := h
  letI : ∀ i, Fintype (M i) := b
  refine ⟨M, b, ?_⟩
  refine ⟨fun i x => K i ((C i).get x), ?_, ?_⟩
  · intro i m
    exact (C i).measurable (fun z => (K i z).mass m)
  · rw [← Label.product_law μ C] at hK
    exact hK.trans ((Label.vector C).lift_success (Measure.pi μ) f hf F hF
      (productPolicy K) weak)

end MeasuredProducts

section Rounding

variable {X : Type*} [LinearOrder X]

/-- Choose a bottom grid point. It is either strictly below every reference
or is a genuine least element, in which case every input can be rounded down. -/
theorem exists_anchor (s : Finset X) (x₀ : X) :
    ∃ a : X, (∀ z ∈ s, a ≤ z) ∧ ((∀ z ∈ s, a < z) ∨ ∀ z, a ≤ z) := by
  by_cases h : ∃ a : X, ∀ z ∈ s, a < z
  · obtain ⟨a, ha⟩ := h
    exact ⟨a, fun z hz => (ha z hz).le, Or.inl ha⟩
  · let t := insert x₀ s
    have ht : t.Nonempty := ⟨x₀, Finset.mem_insert_self _ _⟩
    let a := t.min' ht
    have ha (z : X) (hz : z ∈ s) : a ≤ z :=
      Finset.min'_le t z (Finset.mem_insert_of_mem hz)
    refine ⟨a, ha, Or.inr ?_⟩
    intro z
    by_contra hn
    exact h ⟨z, fun y hy => lt_of_lt_of_le (lt_of_not_ge hn) (ha y hy)⟩

def anchor (s : Finset X) (x₀ : X) : X := Classical.choose (exists_anchor s x₀)

def frame (s : Finset X) (x₀ : X) : Finset X := insert (anchor s x₀) s

variable [MeasurableSpace X]

/-- Labels have ordered representatives. A missed input lies below the grid.
An ordinary input above a reference retains that reference as a lower bound. -/
structure Rounding (X : Type*) [LinearOrder X] [MeasurableSpace X]
    (B : Type*) [LinearOrder B] (s : Finset X) extends Label X B where
  node : B → X
  ordered : Monotone node
  miss : B → Prop
  down : ∀ a b, a ≤ b → miss b → miss a
  safe : ∀ x, ¬miss (get x) → node (get x) ≤ x
  keeps : ∀ z ∈ s, ∀ x, z ≤ x → ¬miss (get x) ∧ z ≤ node (get x)

/-- A finite measurable rounding scheme. It uses only finitely many upper
rays, so no separability of the source order is needed. -/
def makeRounding (s : Finset X) (x₀ : X)
    (hcut : ∀ z : X, MeasurableSet {x | z ≤ x}) :
    Rounding X ↥(frame s x₀) s := by
  let a := anchor s x₀
  let S := frame s x₀
  let o : ↥S := ⟨a, Finset.mem_insert_self _ _⟩
  have ha : (∀ z ∈ s, a ≤ z) ∧ ((∀ z ∈ s, a < z) ∨ ∀ z, a ≤ z) :=
    Classical.choose_spec (exists_anchor s x₀)
  have ho (b : ↥S) : o ≤ b := by
    change a ≤ b.val
    rcases Finset.mem_insert.mp b.property with h | h
    · exact h.ge
    · exact ha.1 _ h
  let allowed : X → Finset ↥S := fun x => Finset.univ.filter
    (fun b => b = o ∨ b.val ≤ x)
  have hallow (x : X) : (allowed x).Nonempty :=
    ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
  let c : X → ↥S := fun x => (allowed x).max' (hallow x)
  have hmem (x : X) : c x = o ∨ (c x).val ≤ x :=
    (Finset.mem_filter.mp (Finset.max'_mem (allowed x) (hallow x))).2
  have htest (b : ↥S) (x : X) : b ≤ c x ↔ b = o ∨ b.val ≤ x := by
    constructor
    · intro h
      rcases hmem x with he | he
      · left
        exact le_antisymm (h.trans he.le) (ho b)
      · right
        exact (show b.val ≤ (c x).val from h).trans he
    · intro h
      exact Finset.le_max' (allowed x) b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hupper (b : ↥S) : MeasurableSet {x | b ≤ c x} := by
    by_cases hb : b = o
    · have he : {x | b ≤ c x} = Set.univ := by
        ext x
        simp [htest, hb]
      rw [he]
      exact MeasurableSet.univ
    · have he : {x | b ≤ c x} = {x | b.val ≤ x} := by
        ext x
        simp [htest, hb]
      rw [he]
      exact hcut _
  have hfib (b : ↥S) : MeasurableSet {x | c x = b} := by
    have he : {x | c x = b} = {x | b ≤ c x} ∩ ⋂ j : ↥S, {x | j ≤ c x → j ≤ b} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro h
        exact ⟨h.ge, fun j hj => hj.trans h.le⟩
      · intro h
        exact le_antisymm (h.2 (c x) le_rfl) h.1
    rw [he]
    apply (hupper b).inter
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j ≤ b
    · simp [hj]
    · have he' : {x | j ≤ c x → j ≤ b} = {x | j ≤ c x}ᶜ := by
        ext x
        simp [hj]
      rw [he']
      exact (hupper j).compl
  let miss : ↥S → Prop := fun b => b = o ∧ ¬(∀ x : X, a ≤ x)
  have hdown (b d : ↥S) (hbd : b ≤ d) (hd : miss d) : miss b :=
    ⟨le_antisymm (hbd.trans hd.1.le) (ho b), hd.2⟩
  have hsafe (x : X) (hx : ¬miss (c x)) : (c x).val ≤ x := by
    rcases hmem x with he | he
    · have ha' : ∀ y : X, a ≤ y := by
        by_contra hn
        exact hx ⟨he, hn⟩
      rw [he]
      exact ha' x
    · exact he
  have hkeep (z : X) (hz : z ∈ s) (x : X) (hzx : z ≤ x) :
      ¬miss (c x) ∧ z ≤ (c x).val := by
    let b : ↥S := ⟨z, Finset.mem_insert_of_mem hz⟩
    have hb : b ≤ c x := (htest b x).mpr (Or.inr hzx)
    have hz' : z ≤ (c x).val := hb
    refine ⟨?_, hz'⟩
    intro hm
    rcases ha.2 with hlt | hleast
    · rw [hm.1] at hz'
      exact (not_lt_of_ge hz') (hlt z hz)
    · exact hm.2 hleast
  exact { toLabel := ⟨c, hfib⟩
          node := Subtype.val
          ordered := fun _ _ h => h
          miss := miss
          down := hdown
          safe := hsafe
          keeps := hkeep }

end Rounding

section RoundedPayoffs

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, LinearOrder (A i)] [∀ i, MeasurableSpace (A i)]
variable {B : I → Type*} [∀ i, LinearOrder (B i)] [∀ i, Fintype (B i)]
variable {s : ∀ i, Finset (A i)}

def gridLabel (C : ∀ i, Rounding (A i) (B i) (s i)) : Label (∀ i, A i) (∀ i, B i) :=
  Label.vector (fun i => (C i).toLabel)

def gridPoint (C : ∀ i, Rounding (A i) (B i) (s i)) (b : ∀ i, B i) : ∀ i, A i :=
  fun i => (C i).node (b i)

def misses (C : ∀ i, Rounding (A i) (B i) (s i)) (b : ∀ i, B i) : ℝ :=
  ∑ i, flag ((C i).miss (b i))

def roundedPayoff (C : ∀ i, Rounding (A i) (B i) (s i)) (f : (∀ i, A i) → ℝ)
    (L : ℝ) (b : ∀ i, B i) : ℝ := f (gridPoint C b) - L * misses C b

theorem misses_nonneg (C : ∀ i, Rounding (A i) (B i) (s i)) (b : ∀ i, B i) :
    0 ≤ misses C b := Finset.sum_nonneg (fun i _ => flag_nonneg _)

theorem gridPoint_mono (C : ∀ i, Rounding (A i) (B i) (s i)) :
    Monotone (gridPoint C) := by
  intro a b h
  exact fun i => (C i).ordered (h i)

theorem rounded_monotone (C : ∀ i, Rounding (A i) (B i) (s i))
    {f : (∀ i, A i) → ℝ} (hf : Monotone f) {L : ℝ} (hL : 0 ≤ L) :
    Monotone (roundedPayoff C f L) := by
  intro a b hab
  have hm : misses C b ≤ misses C a := by
    apply Finset.sum_le_sum
    intro i _
    exact flag_mono ((C i).down _ _ (hab i))
  exact sub_le_sub (hf (gridPoint_mono C hab)) (mul_le_mul_of_nonneg_left hm hL)

/-- The penalty is a sum of one-source functions, hence modular. It does
not disturb the lattice inequality even at cells with several missed inputs. -/
theorem rounded_diminishing (C : ∀ i, Rounding (A i) (B i) (s i))
    {f : (∀ i, A i) → ℝ} (hf : Diminishing f) (L : ℝ) :
    Diminishing (roundedPayoff C f L) := by
  intro a b
  let l : ∀ i, B i := fun i => min (a i) (b i)
  let u : ∀ i, B i := fun i => max (a i) (b i)
  have hl : gridPoint C l = fun i => min (gridPoint C a i) (gridPoint C b i) := by
    funext i
    change (C i).node (min (a i) (b i)) = min ((C i).node (a i)) ((C i).node (b i))
    rcases le_total (a i) (b i) with h | h
    · rw [min_eq_left h, min_eq_left ((C i).ordered h)]
    · rw [min_eq_right h, min_eq_right ((C i).ordered h)]
  have hu : gridPoint C u = fun i => max (gridPoint C a i) (gridPoint C b i) := by
    funext i
    change (C i).node (max (a i) (b i)) = max ((C i).node (a i)) ((C i).node (b i))
    rcases le_total (a i) (b i) with h | h
    · rw [max_eq_right h, max_eq_right ((C i).ordered h)]
    · rw [max_eq_left h, max_eq_left ((C i).ordered h)]
  have hs : f (gridPoint C l) + f (gridPoint C u) ≤
      f (gridPoint C a) + f (gridPoint C b) := by
    rw [hl, hu]
    exact hf _ _
  have hm : misses C l + misses C u = misses C a + misses C b := by
    unfold misses
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases le_total (a i) (b i) with h | h
    · simp only [l, u, min_eq_left h, max_eq_right h]
    · simp only [l, u, min_eq_right h, max_eq_left h, add_comm]
  have hp : L * (misses C l + misses C u) = L * (misses C a + misses C b) := by
    rw [hm]
  change roundedPayoff C f L l + roundedPayoff C f L u ≤ _
  unfold roundedPayoff
  linarith only [hs, hp]

theorem grid_safe (C : ∀ i, Rounding (A i) (B i) (s i)) (x : ∀ i, A i)
    (h : misses C ((gridLabel C).get x) = 0) :
    gridPoint C ((gridLabel C).get x) ≤ x := by
  intro i
  apply (C i).safe
  intro hi
  have he : flag ((C i).miss ((C i).get (x i))) ≤ misses C ((gridLabel C).get x) :=
    Finset.single_le_sum (f := fun j => flag ((C j).miss ((C j).get (x j))))
      (fun j _ => flag_nonneg _) (Finset.mem_univ i)
  rw [h, flag_yes hi] at he
  exact (not_le_of_gt zero_lt_one) he

/-- An upper orthant generated by a retained reference has no penalty.
Throughout it the rounded table is at least the payoff at the reference. -/
theorem rounded_keeps (C : ∀ i, Rounding (A i) (B i) (s i))
    {f : (∀ i, A i) → ℝ} (hf : Monotone f) (L : ℝ)
    (z x : ∀ i, A i) (hz : ∀ i, z i ∈ s i) (hzx : z ≤ x) :
    f z ≤ roundedPayoff C f L ((gridLabel C).get x) := by
  have h (i : I) := (C i).keeps (z i) (hz i) (x i) (hzx i)
  have hm : misses C ((gridLabel C).get x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact flag_no (h i).1
  unfold roundedPayoff
  rw [hm, mul_zero, sub_zero]
  exact hf (show z ≤ gridPoint C ((gridLabel C).get x) from fun i => (h i).2)

/-- The rounded table and the actual integrals refer to the same prior and
same payoff difference. No modification to the receiver's cutoff is made. -/
theorem rounded_lower_table (C : ∀ i, Rounding (A i) (B i) (s i))
    (P : Measure (∀ i, A i)) [IsProbabilityMeasure P]
    (f : (∀ i, A i) → ℝ) (hf : Monotone f) (hi : Integrable f P) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b,
      ((gridLabel C).law P).mass b * roundedPayoff C f L b ≤
        ∫ x in {x | (gridLabel C).get x = b}, f x ∂P := by
  apply (gridLabel C).exists_penalty P f hi (fun b => f (gridPoint C b))
    (misses C) (misses_nonneg C)
  intro x hx
  exact hf (grid_safe C x hx)

end RoundedPayoffs

section ReferenceEvidence

variable {X : Type*} [MeasurableSpace X] [Preorder X]

/-- A measurable set of sufficient mass whose members dominate one of the
listed reference profiles with payoff at least `v`. -/
def witnessedMass (P : Measure X) (s : Finset X) (f : X → ℝ) (v r : ℝ) : Prop :=
  ∃ E : Set X, MeasurableSet E ∧ r ≤ P.real E ∧
    ∀ x ∈ E, ∃ z ∈ s, z ≤ x ∧ v ≤ f z

/-- A finite list certifying a lower bound on the expected positive payoff.
The integrable lower function need not be constant on the eventual cells. -/
def witnessedUpside (P : Measure X) (s : Finset X) (f : X → ℝ) (r : ℝ) : Prop :=
  ∃ h : X → ℝ, Integrable h P ∧ r ≤ (∫ x, h x ∂P) ∧
    ∀ x, h x ≤ 0 ∨ ∃ z ∈ s, z ≤ x ∧ h x ≤ f z

def ReferenceEvidence (P : Measure X) (f : X → ℝ) (weak : Bool) (q : ℝ)
    (s : Finset X) : Prop :=
  (weak = true ∧ witnessedMass P s f 0 (q / 2)) ∨
    ∃ d : ℝ, 0 < d ∧ witnessedMass P s f (-d) (q / 4) ∧
      witnessedUpside P s f (d * (q / 4))

variable {B : Type*} [Fintype B]

theorem witnessedMass.transfer {P : Measure X} [IsProbabilityMeasure P]
    {s : Finset X} {f : X → ℝ} {v r : ℝ} (h : witnessedMass P s f v r)
    (C : Label X B) (F : B → ℝ)
    (hF : ∀ z ∈ s, ∀ x, z ≤ x → f z ≤ F (C.get x)) :
    r ≤ (C.law P).prob (fun b => v ≤ F b) := by
  obtain ⟨E, hE, hr, hcov⟩ := h
  unfold Law.prob
  rw [C.average]
  have hi : Integrable (E.indicator (fun _ => (1 : ℝ))) P :=
    real_integrable_indicator (integrable_const _) hE
  have hj := (C.linear P (fun b => flag (v ≤ F b))).1
  calc
    r ≤ P.real E := hr
    _ = ∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂P := by
      rw [real_integral_indicator hE, real_setIntegral_const, mul_one]
    _ ≤ _ := by
      apply integral_mono hi hj
      intro x
      by_cases hx : x ∈ E
      · obtain ⟨z, hz, hzx, hv⟩ := hcov x hx
        have he := hv.trans (hF z hz x hzx)
        simp [Set.indicator, hx, flag_yes he]
      · simpa [Set.indicator, hx] using flag_nonneg (v ≤ F (C.get x))

theorem witnessedUpside.transfer {P : Measure X} [IsProbabilityMeasure P]
    {s : Finset X} {f : X → ℝ} {r : ℝ} (h : witnessedUpside P s f r)
    (C : Label X B) (F : B → ℝ)
    (hF : ∀ z ∈ s, ∀ x, z ≤ x → f z ≤ F (C.get x)) :
    r ≤ (C.law P).avg (upside F) := by
  obtain ⟨g, hi, hr, hc⟩ := h
  rw [C.average]
  refine hr.trans (integral_mono hi (C.linear P (upside F)).1 ?_)
  intro x
  rcases hc x with hx | ⟨z, hz, hzx, hx⟩
  · exact hx.trans (le_max_right _ _)
  · exact (hx.trans (hF z hz x hzx)).trans (le_max_left _ _)

end ReferenceEvidence

section MeasurableGridReduction

universe u
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type u} [∀ i, LinearOrder (A i)] [∀ i, MeasurableSpace (A i)]

theorem probability_nonempty {Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    [IsProbabilityMeasure P] : Nonempty Y := by
  by_contra hn
  have he : (Set.univ : Set Y) = ∅ := by
    ext y
    exact (hn ⟨y⟩).elim
  have h : P Set.univ = 1 := measure_univ
  rw [he, measure_empty] at h
  exact zero_ne_one h

/-- Reduction for general ordered marginal laws. A finite collection of
upper orthants witnessing the two numerical thresholds suffices. The actual
policy uses only local measurable finite labels and independent local draws. -/
theorem measurable_ordered_of_references
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hcut : ∀ i, ∀ z : A i, MeasurableSet {x | z ≤ x})
    (f : (∀ i, A i) → ℝ) (weak : Bool) (hf : Monotone f)
    (hsub : Diminishing f) (hi : Integrable f (Measure.pi μ))
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (S : Finset (∀ i, A i)) (hS : ReferenceEvidence (Measure.pi μ) f weak q S) :
    MeasurableProductAtLeast (Measure.pi μ) f weak (q ^ 4 / 2 ^ 22) := by
  let x₀ : ∀ i, A i := fun i => Classical.choice (probability_nonempty (μ i))
  let s : ∀ i, Finset (A i) := fun i => S.image (fun x => x i)
  let B : I → Type u := fun i => ↥(frame (s i) (x₀ i))
  letI : ∀ i, Fintype (B i) := fun i => inferInstanceAs (Fintype ↥(frame (s i) (x₀ i)))
  letI : ∀ i, LinearOrder (B i) := fun i =>
    inferInstanceAs (LinearOrder ↥(frame (s i) (x₀ i)))
  let C : ∀ i, Rounding (A i) (B i) (s i) :=
    fun i => makeRounding (s i) (x₀ i) (hcut i)
  let c : ∀ i, Label (A i) (B i) := fun i => (C i).toLabel
  let ν : ∀ i, Law (B i) := fun i => (c i).law (μ i)
  obtain ⟨L, hL, hlow⟩ := rounded_lower_table C (Measure.pi μ) f hf hi
  let F := roundedPayoff C f L
  have hmono : Monotone F := rounded_monotone C hf hL
  have hdim : Diminishing F := rounded_diminishing C hsub L
  have hkeep (z : ∀ i, A i) (hz : z ∈ S) (x : ∀ i, A i) (hzx : z ≤ x) :
      f z ≤ F ((gridLabel C).get x) := by
    have hm (i : I) : z i ∈ s i := Finset.mem_image.mpr ⟨z, hz, rfl⟩
    exact rounded_keeps C hf L z x hm hzx
  have he : (gridLabel C).law (Measure.pi μ) = prior ν := Label.product_law μ c
  have hfinite : ProductAtLeast ν F weak (q ^ 4 / 2 ^ 22) := by
    apply finite_ordered_thresholds ν F weak hmono hdim hq hq1
    rw [← he]
    rcases hS with ⟨hw, hmass⟩ | ⟨d, hd, hmass, hup⟩
    · exact Or.inl ⟨hw, hmass.transfer (gridLabel C) F hkeep⟩
    · exact Or.inr ⟨d, hd, hmass.transfer (gridLabel C) F hkeep,
        hup.transfer (gridLabel C) F hkeep⟩
  exact product_from_labels μ c f hi F hlow weak hfinite

end MeasurableGridReduction
end Persuasion
end



noncomputable section
open Classical MeasureTheory Filter
open scoped BigOperators Topology

namespace Persuasion

section GeneralJoint

variable {X M : Type*} [MeasurableSpace X] [MeasurableSpace M]

def acceptanceRegion (weak : Bool) (u : M → ℝ) : Set M :=
  {m | willing weak (u m)}

theorem measurable_acceptanceRegion (weak : Bool) {u : M → ℝ} (hu : Measurable u) :
    MeasurableSet (acceptanceRegion weak u) := by
  cases weak
  · change MeasurableSet {m | (0 : ℝ) < u m}
    exact measurableSet_lt measurable_const hu
  · change MeasurableSet {m | (0 : ℝ) ≤ u m}
    exact measurableSet_le measurable_const hu

/-- A publicly committed stochastic experiment on an arbitrary measurable
message space. The posterior payoff is a conditional expectation of the
realized difference, specified by its integral identity on every message event. -/
structure JointExperiment (P : Measure X) (f : X → ℝ)
    (M : Type*) [MeasurableSpace M] where
  signal : X → Measure M
  probability : ∀ x, IsProbabilityMeasure (signal x)
  likelihood : ∀ E : Set M, MeasurableSet E → Measurable (fun x => (signal x).real E)
  marginal : Measure M
  marginal_probability : IsProbabilityMeasure marginal
  marginal_law : ∀ E : Set M, MeasurableSet E →
    marginal.real E = ∫ x, (signal x).real E ∂P
  posterior : M → ℝ
  posterior_measurable : Measurable posterior
  posterior_integrable : Integrable posterior marginal
  bayes : ∀ E : Set M, MeasurableSet E →
    (∫ x, (signal x).real E * f x ∂P) = ∫ m in E, posterior m ∂marginal

def JointExperiment.hit {P : Measure X} {f : X → ℝ}
    (K : JointExperiment P f M) (weak : Bool) : ℝ :=
  K.marginal.real (acceptanceRegion weak K.posterior)

theorem real_prob_le_one (P : Measure X) [IsProbabilityMeasure P] (E : Set X) :
    P.real E ≤ 1 := by
  have h := ENNReal.toReal_mono (measure_ne_top P Set.univ)
    (measure_mono (Set.subset_univ E) : P E ≤ P Set.univ)
  rw [measure_univ, ENNReal.toReal_one] at h
  exact h

theorem indicator_one_integral (P : Measure X) (E : Set X) (hE : MeasurableSet E) :
    (∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂P) = P.real E := by
  rw [real_integral_indicator hE, real_setIntegral_const, mul_one]

/-- Integrating the receiver's best response gives weak obedience. Under
strict acceptance a positive mass of successful messages gives strict obedience. -/
theorem posterior_incentive (ν : Measure M) (u : M → ℝ)
    (hu : Measurable u) (hi : Integrable u ν) (weak : Bool) :
    0 ≤ (∫ m in acceptanceRegion weak u, u m ∂ν) ∧
    (weak = false → 0 < ν.real (acceptanceRegion weak u) →
      0 < ∫ m in acceptanceRegion weak u, u m ∂ν) := by
  let E := acceptanceRegion weak u
  have hE : MeasurableSet E := measurable_acceptanceRegion weak hu
  have hv : Integrable (E.indicator u) ν := real_integrable_indicator hi hE
  have hn (m : M) : 0 ≤ E.indicator u m := by
    by_cases hm : m ∈ E
    · rw [Set.indicator_of_mem hm]
      have hw : willing weak (u m) := hm
      cases weak
      · exact (show 0 < u m from hw).le
      · exact hw
    · simp [Set.indicator, hm]
  have hnon : 0 ≤ ∫ m, E.indicator u m ∂ν := integral_nonneg hn
  change 0 ≤ (∫ m in E, u m ∂ν) ∧
    (weak = false → 0 < ν.real E → 0 < ∫ m in E, u m ∂ν)
  rw [← real_integral_indicator hE]
  refine ⟨hnon, ?_⟩
  intro hw hp
  by_contra h
  have hz := le_antisymm (le_of_not_gt h) hnon
  have he := (integral_eq_zero_iff_of_nonneg hn hv).mp hz
  have ha : E.indicator (fun _ => (1 : ℝ)) =ᵐ[ν] (fun _ => 0) := by
    refine Filter.Eventually.mono he ?_
    intro m hm
    change E.indicator u m = 0 at hm
    have hnot : m ∉ E := by
      intro hmem
      have hu' : willing weak (u m) := hmem
      rw [hw] at hu'
      rw [Set.indicator_of_mem hmem] at hm
      exact (ne_of_gt (show 0 < u m from hu')) hm
    simp [Set.indicator, hnot]
  have he' := integral_congr_ae ha
  rw [indicator_one_integral ν E hE, integral_zero] at he'
  exact hp.ne' he'

/-- The statewise success probability of an arbitrary joint experiment. -/
structure MeasuredCertificate (P : Measure X) (f g : X → ℝ) (weak : Bool) : Prop where
  measurable : Measurable g
  lower : ∀ x, 0 ≤ g x
  upper : ∀ x, g x ≤ 1
  obedient : 0 ≤ ∫ x, g x * f x ∂P
  strict_obedience : weak = false → 0 < (∫ x, g x ∂P) → 0 < ∫ x, g x * f x ∂P

theorem JointExperiment.certificate {P : Measure X} {f : X → ℝ}
    (K : JointExperiment P f M) (weak : Bool) :
    ∃ g : X → ℝ, MeasuredCertificate P f g weak ∧ (∫ x, g x ∂P) = K.hit weak := by
  let E := acceptanceRegion weak K.posterior
  let g : X → ℝ := fun x => (K.signal x).real E
  have hE : MeasurableSet E := measurable_acceptanceRegion weak K.posterior_measurable
  have hm : (∫ x, g x ∂P) = K.hit weak := (K.marginal_law E hE).symm
  have hp : (∫ x, g x * f x ∂P) = ∫ m in E, K.posterior m ∂K.marginal := K.bayes E hE
  have h := posterior_incentive K.marginal K.posterior K.posterior_measurable
    K.posterior_integrable weak
  refine ⟨g, ⟨K.likelihood E hE, fun _ => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩, hm⟩
  · intro x
    letI : IsProbabilityMeasure (K.signal x) := K.probability x
    exact real_prob_le_one (K.signal x) E
  · rw [hp]
    exact h.1
  · intro hw hs
    rw [hp]
    rw [hm] at hs
    exact h.2 hw hs

end GeneralJoint

/-- Joint success probabilities over all measurable message spaces in the
specified universe. The state space and message universe are independent. -/
def jointReturns.{w,u} {X : Type u} [MeasurableSpace X] (P : Measure X)
    (f : X → ℝ) (weak : Bool) : Set ℝ :=
  {r | ∃ (M : Type w) (m : MeasurableSpace M),
    letI : MeasurableSpace M := m
    ∃ K : JointExperiment P f M, K.hit weak = r}

section JointSupremum

universe w
variable {X : Type*} [MeasurableSpace X]

theorem jointReturns_bounded (P : Measure X) (f : X → ℝ) (weak : Bool) :
    BddAbove (jointReturns.{w} P f weak) := by
  refine ⟨1, ?_⟩
  intro r hr
  obtain ⟨M, m, hM⟩ := hr
  letI : MeasurableSpace M := m
  obtain ⟨K, rfl⟩ := hM
  letI : IsProbabilityMeasure K.marginal := K.marginal_probability
  exact real_prob_le_one K.marginal _

/-- A supremum lower bound needs no attainment or compactness assumption. -/
theorem certificate_of_joint_sup (P : Measure X) (f : X → ℝ) (weak : Bool)
    {q : ℝ} (hq : 0 < q) (hJ : q ≤ sSup (jointReturns.{w} P f weak)) :
    ∃ g : X → ℝ, MeasuredCertificate P f g weak ∧ q / 2 < ∫ x, g x ∂P := by
  let S := jointReturns.{w} P f weak
  have hn : S.Nonempty := by
    by_contra h
    have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    change q ≤ sSup S at hJ
    rw [he, Real.sSup_empty] at hJ
    exact (not_le_of_gt hq) hJ
  by_contra h
  have hu : sSup S ≤ q / 2 := by
    apply csSup_le hn
    intro r hr
    obtain ⟨M, m, hM⟩ := hr
    letI : MeasurableSpace M := m
    obtain ⟨K, rfl⟩ := hM
    obtain ⟨g, hc, he⟩ := K.certificate weak
    apply le_of_not_gt
    intro hp
    apply h
    exact ⟨g, hc, by rw [he]; exact hp⟩
  change q ≤ sSup S at hJ
  linarith only [hq, hu, hJ]

/-- Strict slack in both numerical tests allows a finite approximation.
The first alternative retains exact zero payoffs for weak acceptance. -/
def MeasuredThresholds (P : Measure X) (f : X → ℝ) (weak : Bool) (q : ℝ) : Prop :=
  (weak = true ∧ q / 2 < P.real {x | 0 ≤ f x}) ∨
    ∃ d : ℝ, 0 < d ∧ q / 4 < P.real {x | -d ≤ f x} ∧
      d * (q / 4) < ∫ x, max (f x) 0 ∂P

/-- The positive part of an integrable measurable payoff is integrable
by pointwise norm domination. -/
theorem integrable_positive_payoff {P : Measure X} {f : X → ℝ}
    (hm : Measurable f) (hi : Integrable f P) :
    Integrable (fun x => max (f x) 0) P := by
  have hM : Measurable (fun x => max (f x) 0) := hm.max measurable_const
  apply hi.mono hM.aestronglyMeasurable
  refine Filter.Eventually.of_forall ?_
  intro x
  change ‖max (f x) 0‖ ≤ ‖f x‖
  rcases le_total (f x) 0 with hx | hx
  · rw [max_eq_right hx, norm_zero]
    exact norm_nonneg _
  · simp only [max_eq_left hx, le_refl]

namespace MeasuredCertificate

variable {P : Measure X} [IsProbabilityMeasure P] {f g : X → ℝ} {weak : Bool}

theorem integrable (c : MeasuredCertificate P f g weak) : Integrable g P := by
  apply (integrable_const (1 : ℝ)).mono' c.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (c.lower x)]
    exact c.upper x)

theorem integrable_weight (c : MeasuredCertificate P f g weak)
    (hf : Measurable f) (hi : Integrable f P) : Integrable (fun x => g x * f x) P := by
  apply hi.mono (c.measurable.mul hf).aestronglyMeasurable
  refine Filter.Eventually.of_forall ?_
  intro x
  change ‖g x * f x‖ ≤ ‖f x‖
  rw [norm_mul, Real.norm_eq_abs (g x), abs_of_nonneg (c.lower x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (c.upper x)

theorem payoff_le (c : MeasuredCertificate P f g weak) (x : X) :
    g x * f x ≤ max (f x) 0 := by
  rcases le_total 0 (f x) with h | h
  · exact (mul_le_of_le_one_left h (c.upper x)).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos (c.lower x) h).trans (le_max_right _ _)

theorem thresholds (c : MeasuredCertificate P f g weak) (hf : Measurable f)
    (hi : Integrable f P) {q : ℝ} (hq : 0 < q) (hs : q / 2 < ∫ x, g x ∂P) :
    MeasuredThresholds P f weak q := by
  let G := ∫ x, g x ∂P
  let U := ∫ x, max (f x) 0 ∂P
  have hg : Integrable g P := c.integrable
  have hgf : Integrable (fun x => g x * f x) P := c.integrable_weight hf hi
  have hu : Integrable (fun x => max (f x) 0) P := integrable_positive_payoff hf hi
  have hU : 0 ≤ U := integral_nonneg (fun x => le_max_right (f x) 0)
  have hG : 0 < G := by change 0 < ∫ x, g x ∂P; linarith only [hq, hs]
  have hle : (∫ x, g x * f x ∂P) ≤ U := integral_mono hgf hu c.payoff_le
  rcases hU.eq_or_lt with hz | hpos
  · left
    have hw : weak = true := by
      cases weak
      · exact ((not_lt_of_ge (hle.trans hz.ge)) (c.strict_obedience rfl hG)).elim
      · rfl
    refine ⟨hw, ?_⟩
    have he : (fun x => max (f x) 0 - g x * f x) =ᵐ[P] (fun _ => 0) := by
      apply (integral_eq_zero_iff_of_nonneg
        (fun x => sub_nonneg.mpr (c.payoff_le x)) (hu.sub hgf)).mp
      rw [integral_sub hu hgf]
      exact sub_eq_zero.mpr (le_antisymm (hz.ge.trans c.obedient) hle)
    let E : Set X := {x | 0 ≤ f x}
    have hE : MeasurableSet E := measurableSet_le measurable_const hf
    have heI : Integrable (E.indicator (fun _ => (1 : ℝ))) P :=
      real_integrable_indicator (integrable_const _) hE
    have hdom : g ≤ᵐ[P] E.indicator (fun _ => (1 : ℝ)) := by
      refine Filter.Eventually.mono he ?_
      intro x hx
      change max (f x) 0 - g x * f x = 0 at hx
      change g x ≤ E.indicator (fun _ => (1 : ℝ)) x
      by_cases hm : x ∈ E
      · rw [Set.indicator_of_mem hm]
        exact c.upper x
      · have hneg : f x < 0 := lt_of_not_ge hm
        rw [max_eq_right hneg.le] at hx
        have hprod : g x * f x = 0 := by linarith only [hx]
        have hzero := (mul_eq_zero.mp hprod).resolve_right hneg.ne
        simp [Set.indicator, hm, hzero]
    have hb := integral_mono_ae hg heI hdom
    rw [indicator_one_integral P E hE] at hb
    exact hs.trans_le hb
  · right
    let d := U / (G / 2)
    have hg2 : 0 < G / 2 := by linarith only [hG]
    have hd : 0 < d := div_pos hpos hg2
    have he : d * (G / 2) = U := div_mul_cancel₀ _ hg2.ne'
    have hslack : d * (q / 4) < U := by
      have hqG : q / 4 < G / 2 := by unfold G; linarith only [hs]
      exact (mul_lt_mul_of_pos_left hqG hd).trans_eq he
    let E : Set X := {x | -d ≤ f x}
    have hE : MeasurableSet E := measurableSet_le measurable_const hf
    let a := E.indicator (fun _ => (1 : ℝ))
    have ha : Integrable a P := real_integrable_indicator (integrable_const _) hE
    have haa : (∫ x, a x ∂P) = P.real E := indicator_one_integral P E hE
    have hpoint (x : X) : g x * f x + d * g x ≤ max (f x) 0 + d * a x := by
      by_cases hx : x ∈ E
      · have hax : a x = 1 := Set.indicator_of_mem hx _
        rw [hax]
        exact add_le_add (c.payoff_le x) (mul_le_mul_of_nonneg_left (c.upper x) hd.le)
      · have hax : a x = 0 := by simp [a, Set.indicator, hx]
        have hneg : f x < -d := lt_of_not_ge hx
        have hmul := mul_le_mul_of_nonneg_left hneg.le (c.lower x)
        rw [hax]
        linarith only [hmul, le_max_right (f x) (0 : ℝ)]
    have hbudget : (∫ x, g x * f x + d * g x ∂P) ≤
        (∫ x, max (f x) 0 + d * a x ∂P) :=
      integral_mono (hgf.add (hg.const_mul d)) (hu.add (ha.const_mul d)) hpoint
    rw [integral_add hgf (hg.const_mul d), integral_add hu (ha.const_mul d),
      integral_const_mul, integral_const_mul, haa] at hbudget
    change (∫ x, g x * f x ∂P) + d * G ≤ U + d * P.real E at hbudget
    refine ⟨d, hd, ?_, hslack⟩
    change q / 4 < P.real E
    by_contra hn
    have hsmall := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hd.le
    linarith only [hbudget, he, hsmall, hslack, c.obedient]

end MeasuredCertificate

theorem thresholds_of_joint_sup (P : Measure X) [IsProbabilityMeasure P]
    (f : X → ℝ) (weak : Bool) (hf : Measurable f) (hi : Integrable f P)
    {q : ℝ} (hq : 0 < q) (hJ : q ≤ sSup (jointReturns.{w} P f weak)) :
    MeasuredThresholds P f weak q := by
  obtain ⟨g, hc, hs⟩ := certificate_of_joint_sup P f weak hq hJ
  exact hc.thresholds hf hi hq hs

end JointSupremum

section LowerApproximations

variable {X : Type*} [MeasurableSpace X] [Preorder X]

/-- The order property required of the prior in the approximation argument.
For each positive event, some member has a positive upper cone in that event. -/
def PositiveCones (P : Measure X) : Prop :=
  ∀ E : Set X, MeasurableSet E → P E ≠ 0 →
    ∃ z ∈ E, 0 < P.real (E ∩ {x | z ≤ x})

/-- Each strictly positive value is certified by a lower reference point.
The witness set is finite and can be shared by all points in the domain. -/
structure FiniteLower (H g : X → ℝ) : Prop where
  measurable : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  witnesses : ∃ s : Finset X, ∀ x, 0 < g x → ∃ z ∈ s, z ≤ x ∧ g x ≤ H z

namespace FiniteLower

variable {H g k : X → ℝ}

theorem zero (H : X → ℝ) : FiniteLower H (fun _ => 0) := by
  refine ⟨measurable_const, fun _ => le_rfl, ∅, ?_⟩
  intro x hx
  exact (lt_irrefl _ hx).elim

theorem le (h : FiniteLower H g) (hH : Monotone H) (hn : ∀ x, 0 ≤ H x) :
    ∀ x, g x ≤ H x := by
  obtain ⟨s, hs⟩ := h.witnesses
  intro x
  rcases (h.nonneg x).eq_or_lt with hz | hp
  · exact hz.ge.trans (hn x)
  · obtain ⟨z, _, hzx, hv⟩ := hs x hp
    exact hv.trans (hH hzx)

theorem integrable (h : FiniteLower H g) (P : Measure X)
    (hH : Monotone H) (hn : ∀ x, 0 ≤ H x) (hi : Integrable H P) : Integrable g P := by
  apply hi.mono' h.measurable.aestronglyMeasurable
  refine Filter.Eventually.of_forall ?_
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg x)]
  exact h.le hH hn x

theorem maximum (hg : FiniteLower H g) (hk : FiniteLower H k) :
    FiniteLower H (fun x => max (g x) (k x)) := by
  obtain ⟨s, hs⟩ := hg.witnesses
  obtain ⟨t, ht⟩ := hk.witnesses
  refine ⟨hg.measurable.max hk.measurable,
    fun x => (hg.nonneg x).trans (le_max_left _ _), s ∪ t, ?_⟩
  intro x hx
  rcases le_total (g x) (k x) with h | h
  · rw [max_eq_right h] at hx ⊢
    obtain ⟨z, hz, hzx, hv⟩ := ht x hx
    exact ⟨z, Finset.mem_union.mpr (Or.inr hz), hzx, hv⟩
  · rw [max_eq_left h] at hx ⊢
    obtain ⟨z, hz, hzx, hv⟩ := hs x hx
    exact ⟨z, Finset.mem_union.mpr (Or.inl hz), hzx, hv⟩

/-- Add the improvement available on an event lying above one new point. -/
theorem improve (hg : FiniteLower H g) (z : X) (a : ℝ) (ha : a < H z)
    (E : Set X) (hE : MeasurableSet E) (hlo : ∀ x ∈ E, z ≤ x)
    (hsmall : ∀ x ∈ E, g x ≤ a) :
    FiniteLower H (fun x => g x + E.indicator (fun _ => H z - a) x) := by
  obtain ⟨s, hs⟩ := hg.witnesses
  have hm : Measurable (E.indicator (fun _ => H z - a)) := measurable_const.indicator hE
  refine ⟨hg.measurable.add hm, ?_, insert z s, ?_⟩
  · intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact add_nonneg (hg.nonneg x) (sub_nonneg.mpr ha.le)
    · simpa [Set.indicator, hx] using hg.nonneg x
  · intro x hx
    by_cases h : x ∈ E
    · refine ⟨z, Finset.mem_insert_self _ _, hlo x h, ?_⟩
      rw [Set.indicator_of_mem h]
      linarith only [hsmall x h]
    · have he : E.indicator (fun _ => H z - a) x = 0 := by simp [Set.indicator, h]
      rw [he, add_zero] at hx ⊢
      obtain ⟨y, hy, hyx, hv⟩ := hs x hx
      exact ⟨y, Finset.mem_insert_of_mem hy, hyx, hv⟩

end FiniteLower

/-- Running maxima preserve finite witnesses at every finite stage. -/
def runningLower (g : ℕ → X → ℝ) : ℕ → X → ℝ
  | 0 => g 0
  | n + 1 => fun x => max (runningLower g n x) (g (n + 1) x)

theorem runningLower_valid {H : X → ℝ} (g : ℕ → X → ℝ)
    (hg : ∀ n, FiniteLower H (g n)) (n : ℕ) : FiniteLower H (runningLower g n) := by
  induction n with
  | zero => exact hg 0
  | succ n ih => exact ih.maximum (hg (n + 1))

theorem runningLower_ge (g : ℕ → X → ℝ) (x : X) {n m : ℕ} (h : n ≤ m) :
    g n x ≤ runningLower g m x := by
  have hmon : Monotone (fun j => runningLower g j x) := by
    apply monotone_nat_of_le_succ
    intro j
    exact le_max_left _ _
  refine le_trans ?_ (hmon h)
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

/-- A sequence approaching the best finite lower integral cannot leave a
positive event permanently below a fixed level strictly below the payoff. -/
theorem lower_sequence_covers (P : Measure X) [IsProbabilityMeasure P]
    (hcone : ∀ z : X, MeasurableSet {x | z ≤ x}) (hc : PositiveCones P)
    (H : X → ℝ) (hm : Measurable H) (hH : Monotone H) (hn : ∀ x, 0 ≤ H x)
    (hi : Integrable H P) (g : ℕ → X → ℝ) (hg : ∀ n, FiniteLower H (g n))
    (B : ℝ) (hb : ∀ k : X → ℝ, FiniteLower H k → (∫ x, k x ∂P) ≤ B)
    (hnear : ∀ n : ℕ, B - 1 / ((n : ℝ) + 1) < ∫ x, g n x ∂P) (a : ℝ) :
    ∀ᵐ x ∂P, a < H x → ∃ n, a < g n x := by
  let E : Set X := {x | a < H x ∧ ∀ n, g n x ≤ a}
  have hE : MeasurableSet E := by
    have he : E = {x | a < H x} ∩ ⋂ n : ℕ, {x | g n x ≤ a} := by
      ext x
      simp [E]
    rw [he]
    exact (measurableSet_lt measurable_const hm).inter
      (MeasurableSet.iInter (fun n => measurableSet_le (hg n).measurable measurable_const))
  have hnull : P E = 0 := by
    by_contra hne
    obtain ⟨z, hz, hpos⟩ := hc E hE hne
    let F : Set X := E ∩ {x | z ≤ x}
    have hF : MeasurableSet F := hE.inter (hcone z)
    have hza : a < H z := hz.1
    have hgain : 0 < P.real F * (H z - a) := mul_pos hpos (sub_pos.mpr hza)
    obtain ⟨n, hn'⟩ := exists_nat_gt (1 / (P.real F * (H z - a)))
    have hn0 : 0 < (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hstep : 1 / ((n : ℝ) + 1) < P.real F * (H z - a) := by
      apply (div_lt_iff₀ hn0).mpr
      have hh := (div_lt_iff₀ hgain).mp hn'
      linarith only [hh, hgain]
    have hk := (hg n).improve z a hza F hF (fun _ hx => hx.2)
      (fun _ hx => hx.1.2 n)
    have hupper := hb _ hk
    have hI : Integrable (F.indicator (fun _ => H z - a)) P :=
      real_integrable_indicator (integrable_const _) hF
    rw [integral_add ((hg n).integrable P hH hn hi) hI,
      real_integral_indicator hF, real_setIntegral_const] at hupper
    linarith only [hupper, hstep, hnear n]
  apply ae_iff.mpr
  have he : {x | ¬(a < H x → ∃ n, a < g n x)} = E := by
    ext x
    simp [E]
  rw [he, hnull]

/-- Finite lower approximation in integral for an arbitrary nonnegative
integrable increasing function. Positive cones replace the random reference
rank construction, and only countably many rational levels are used. -/
theorem finite_lower_integral (P : Measure X) [IsProbabilityMeasure P]
    (hcone : ∀ z : X, MeasurableSet {x | z ≤ x}) (hc : PositiveCones P)
    (H : X → ℝ) (hm : Measurable H) (hH : Monotone H) (hn : ∀ x, 0 ≤ H x)
    (hi : Integrable H P) {r : ℝ} (hr : r < ∫ x, H x ∂P) :
    ∃ k : X → ℝ, FiniteLower H k ∧ r < ∫ x, k x ∂P := by
  let S : Set ℝ := {b | ∃ k : X → ℝ, FiniteLower H k ∧ (∫ x, k x ∂P) = b}
  have hne : S.Nonempty := by
    exact ⟨_, fun _ => 0, FiniteLower.zero H, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨∫ x, H x ∂P, ?_⟩
    intro b h
    obtain ⟨k, hk, rfl⟩ := h
    exact integral_mono (hk.integrable P hH hn hi) hi (hk.le hH hn)
  let B := sSup S
  have hb (k : X → ℝ) (hk : FiniteLower H k) : (∫ x, k x ∂P) ≤ B :=
    le_csSup hbdd ⟨k, hk, rfl⟩
  have hex (n : ℕ) : ∃ k : X → ℝ, FiniteLower H k ∧
      B - 1 / ((n : ℝ) + 1) < ∫ x, k x ∂P := by
    by_contra h
    have hu : B ≤ B - 1 / ((n : ℝ) + 1) := by
      apply csSup_le hne
      intro b hmem
      obtain ⟨k, hk, rfl⟩ := hmem
      exact le_of_not_gt (fun ht => h ⟨k, hk, ht⟩)
    have hn0 : 0 < (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    linarith only [hu, div_pos (show (0 : ℝ) < 1 from zero_lt_one) hn0]
  let g : ℕ → X → ℝ := fun n => Classical.choose (hex n)
  have hg (n : ℕ) : FiniteLower H (g n) := (Classical.choose_spec (hex n)).1
  have hnear (n : ℕ) : B - 1 / ((n : ℝ) + 1) < ∫ x, g n x ∂P :=
    (Classical.choose_spec (hex n)).2
  have hall : ∀ᵐ x ∂P, ∀ a : ℚ, (a : ℝ) < H x → ∃ n, (a : ℝ) < g n x := by
    apply ae_all_iff.mpr
    intro a
    exact lower_sequence_covers P hcone hc H hm hH hn hi g hg B hb hnear a
  have hv (n : ℕ) : FiniteLower H (runningLower g n) := runningLower_valid g hg n
  have hlim : ∀ᵐ x ∂P, Tendsto (fun n => runningLower g n x) atTop (𝓝 (H x)) := by
    refine Filter.Eventually.mono hall ?_
    intro x hx
    apply tendsto_order.2
    constructor
    · intro b hbx
      obtain ⟨a, hba, hax⟩ := exists_rat_btwn hbx
      obtain ⟨n, hn'⟩ := hx a hax
      refine Filter.Eventually.mono (eventually_ge_atTop n) ?_
      intro m hnm
      exact (hba.trans hn').trans_le (runningLower_ge g x hnm)
    · intro b hxb
      exact Filter.Eventually.of_forall (fun n => ((hv n).le hH hn x).trans_lt hxb)
  let u : ℕ → X → ENNReal := fun n x => ENNReal.ofReal (runningLower g n x)
  have hu (n : ℕ) : Measurable (u n) := (hv n).measurable.ennreal_ofReal
  have hmono : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n x
    exact ENNReal.ofReal_le_ofReal
      (le_max_left (runningLower g n x) (g (n + 1) x))
  have hsup : (fun x => ENNReal.ofReal (H x)) ≤ᵐ[P] (fun x => ⨆ n, u n x) := by
    refine Filter.Eventually.mono hlim ?_
    intro x hx
    have hh : Tendsto (fun n => u n x) atTop (𝓝 (ENNReal.ofReal (H x))) :=
      (ENNReal.continuous_ofReal.tendsto (H x)).comp hx
    exact le_of_tendsto hh (Filter.Eventually.of_forall
      (fun n => le_iSup (fun j => u j x) n))
  have hle : (∫ x, H x ∂P) ≤ B := by
    have hB : 0 ≤ B := by simpa using hb _ (FiniteLower.zero H)
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
    refine (lintegral_mono_ae hsup).trans ?_
    rw [lintegral_iSup hu hmono]
    apply iSup_le
    intro n
    change (∫⁻ x, ENNReal.ofReal (runningLower g n x) ∂P) ≤ ENNReal.ofReal B
    rw [← ofReal_integral_eq_lintegral_ofReal ((hv n).integrable P hH hn hi)
      (Filter.Eventually.of_forall (hv n).nonneg)]
    exact ENNReal.ofReal_le_ofReal (hb _ (hv n))
  by_contra h
  have hu : B ≤ r := by
    apply csSup_le hne
    intro b hmem
    obtain ⟨k, hk, rfl⟩ := hmem
    exact le_of_not_gt (fun ht => h ⟨k, hk, ht⟩)
  exact (not_lt_of_ge (hle.trans hu)) hr

/-- Lower approximation of the indicator includes atoms exactly on the
payoff boundary, so a weakly acceptable tie remains usable. -/
theorem finite_mass_witness (P : Measure X) [IsProbabilityMeasure P]
    (hcone : ∀ z : X, MeasurableSet {x | z ≤ x}) (hc : PositiveCones P)
    (f : X → ℝ) (hm : Measurable f) (hf : Monotone f) {v r : ℝ}
    (hr : r < P.real {x | v ≤ f x}) :
    ∃ s : Finset X, witnessedMass P s f v r := by
  let E : Set X := {x | v ≤ f x}
  let H := E.indicator (fun _ => (1 : ℝ))
  have hE : MeasurableSet E := measurableSet_le measurable_const hm
  have hM : Measurable H := measurable_const.indicator hE
  have hi : Integrable H P := real_integrable_indicator (integrable_const _) hE
  have h0 (x : X) : 0 ≤ H x := by
    by_cases hx : x ∈ E <;> simp [H, Set.indicator, hx]
  have h1 (x : X) : H x ≤ 1 := by
    by_cases hx : x ∈ E <;> simp [H, Set.indicator, hx]
  have hmono : Monotone H := by
    intro x y hxy
    by_cases hx : x ∈ E
    · have hy : y ∈ E := le_trans (show v ≤ f x from hx) (hf hxy)
      simp [H, Set.indicator, hx, hy]
    · have hz : H x = 0 := by simp [H, Set.indicator, hx]
      rw [hz]
      exact h0 y
  have he : (∫ x, H x ∂P) = P.real E := indicator_one_integral P E hE
  have hlow : r < ∫ x, H x ∂P := by rw [he]; exact hr
  obtain ⟨g, hg, hmass⟩ := finite_lower_integral P hcone hc H hM hmono h0 hi hlow
  obtain ⟨s, hs⟩ := hg.witnesses
  let D : Set X := {x | 0 < g x}
  have hD : MeasurableSet D := measurableSet_lt measurable_const hg.measurable
  have hd : Integrable (D.indicator (fun _ => (1 : ℝ))) P :=
    real_integrable_indicator (integrable_const _) hD
  have hbound : (∫ x, g x ∂P) ≤ P.real D := by
    rw [← indicator_one_integral P D hD]
    apply integral_mono (hg.integrable P hmono h0 hi) hd
    intro x
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      exact (hg.le hmono h0 x).trans (h1 x)
    · have hnx : g x ≤ 0 := le_of_not_gt hx
      simpa [Set.indicator, hx] using hnx
  refine ⟨s, D, hD, hmass.le.trans hbound, ?_⟩
  intro x hx
  have hxg : 0 < g x := hx
  obtain ⟨z, hz, hzx, hv⟩ := hs x hxg
  refine ⟨z, hz, hzx, ?_⟩
  by_contra h
  have hnot : z ∉ E := h
  have hz0 : H z = 0 := by simp [H, Set.indicator, hnot]
  exact (not_lt_of_ge (hv.trans hz0.le)) hxg

theorem finite_upside_witness (P : Measure X) [IsProbabilityMeasure P]
    (hcone : ∀ z : X, MeasurableSet {x | z ≤ x}) (hc : PositiveCones P)
    (f : X → ℝ) (hm : Measurable f) (hf : Monotone f) (hi : Integrable f P)
    {r : ℝ} (hr : r < ∫ x, max (f x) 0 ∂P) :
    ∃ s : Finset X, witnessedUpside P s f r := by
  let H : X → ℝ := fun x => max (f x) 0
  have hM : Measurable H := hm.max measurable_const
  have hH : Monotone H := fun _ _ h => max_le_max (hf h) le_rfl
  have h0 (x : X) : 0 ≤ H x := le_max_right _ _
  have hI : Integrable H P := integrable_positive_payoff hm hi
  obtain ⟨g, hg, hmass⟩ := finite_lower_integral P hcone hc H hM hH h0 hI hr
  obtain ⟨s, hs⟩ := hg.witnesses
  refine ⟨s, g, hg.integrable P hH h0 hI, hmass.le, ?_⟩
  intro x
  rcases le_or_gt (g x) 0 with h | h
  · exact Or.inl h
  · obtain ⟨z, hz, hzx, hv⟩ := hs x h
    have hpos : 0 < f z := by
      by_contra hneg
      have he : H z = 0 := max_eq_right (le_of_not_gt hneg)
      exact (not_lt_of_ge (hv.trans he.le)) h
    have he : H z = f z := max_eq_left hpos.le
    exact Or.inr ⟨z, hz, hzx, hv.trans he.le⟩

/-- A common finite set suffices for both the ordinary-state mass and the
expected positive payoff, even with an unbounded integrable difference. -/
theorem reference_evidence_of_thresholds (P : Measure X) [IsProbabilityMeasure P]
    (hcone : ∀ z : X, MeasurableSet {x | z ≤ x}) (hc : PositiveCones P)
    (f : X → ℝ) (weak : Bool) (hm : Measurable f) (hf : Monotone f)
    (hi : Integrable f P) {q : ℝ} (h : MeasuredThresholds P f weak q) :
    ∃ s : Finset X, ReferenceEvidence P f weak q s := by
  rcases h with ⟨hw, hmass⟩ | ⟨d, hd, hmass, hup⟩
  · obtain ⟨s, hs⟩ := finite_mass_witness P hcone hc f hm hf hmass
    exact ⟨s, Or.inl ⟨hw, hs⟩⟩
  · obtain ⟨s, E, hE, hr, hs⟩ := finite_mass_witness P hcone hc f hm hf hmass
    obtain ⟨t, g, hI, hval, ht⟩ := finite_upside_witness P hcone hc f hm hf hi hup
    refine ⟨s ∪ t, Or.inr ⟨d, hd, ⟨E, hE, hr, ?_⟩, ⟨g, hI, hval, ?_⟩⟩⟩
    · intro x hx
      obtain ⟨z, hz, hzx, hv⟩ := hs x hx
      exact ⟨z, Finset.mem_union.mpr (Or.inl hz), hzx, hv⟩
    · intro x
      rcases ht x with hx | ⟨z, hz, hzx, hv⟩
      · exact Or.inl hx
      · exact Or.inr ⟨z, Finset.mem_union.mpr (Or.inr hz), hzx, hv⟩

end LowerApproximations

section ConditionalMeasuredGuarantee

universe w u
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type u} [∀ i, LinearOrder (A i)] [∀ i, MeasurableSpace (A i)]

theorem product_cone_measurable
    (hcut : ∀ i, ∀ z : A i, MeasurableSet {x | z ≤ x}) (z : ∀ i, A i) :
    MeasurableSet {x | z ≤ x} := by
  have he : {x | z ≤ x} =
      ⋂ i, (fun x : (∀ j, A j) => x i) ⁻¹' {a | z i ≤ a} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    exact Iff.rfl
  rw [he]
  exact MeasurableSet.iInter (fun i => (hcut i (z i)).preimage (measurable_pi_apply i))

/-- The remaining order-measure obligation is isolated in `PositiveCones`.
All economic assumptions and the original numerical guarantee are retained. -/
theorem measurable_ordered_of_positive_cones
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hcut : ∀ i, ∀ z : A i, MeasurableSet {x | z ≤ x})
    (hc : PositiveCones (Measure.pi μ))
    (f : (∀ i, A i) → ℝ) (weak : Bool) (hm : Measurable f) (hf : Monotone f)
    (hsub : Diminishing f) (hi : Integrable f (Measure.pi μ))
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hJ : q ≤ sSup (jointReturns.{w} (Measure.pi μ) f weak)) :
    MeasurableProductAtLeast (Measure.pi μ) f weak (q ^ 4 / 2 ^ 22) := by
  have ht := thresholds_of_joint_sup (Measure.pi μ) f weak hm hi hq hJ
  obtain ⟨s, hs⟩ := reference_evidence_of_thresholds (Measure.pi μ)
    (product_cone_measurable hcut) hc f weak hm hf hi ht
  exact measurable_ordered_of_references μ hcut f weak hf hsub hi hq hq1 s hs

end ConditionalMeasuredGuarantee
end Persuasion
end







noncomputable section
open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators

namespace Persuasion

section ConeProducts

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A relation has sufficiently many upward comparisons if every positive
measurable event contains a point with a positive upper section in that event.
The relation need not distinguish all coordinates yet. -/
def RichCones (P : Measure X) (R : X → X → Prop) : Prop :=
  ∀ E : Set X, MeasurableSet E → P E ≠ 0 →
    ∃ z ∈ E, P (E ∩ {x | R z x}) ≠ 0

theorem nonnull_point {P : Measure X} {E : Set X} (h : P E ≠ 0) : E.Nonempty := by
  by_contra hn
  have he := Set.not_nonempty_iff_eq_empty.mp hn
  rw [he, measure_empty] at h
  exact h rfl

theorem measurable_relation_ray {R : X → X → Prop}
    (h : MeasurableSet {p : X × X | R p.1 p.2}) (z : X) :
    MeasurableSet {x | R z x} := by
  have hm : Measurable (Prod.mk z : X → X × X) := measurable_const.prodMk measurable_id
  exact h.preimage hm

/-- A positive event has a positive set of eligible witnesses, whenever
that set is measurable. Removing a null set cannot exhaust the witnesses. -/
theorem RichCones.frequent {P : Measure X} {R : X → X → Prop}
    (hp : RichCones P R) {E D : Set X} (hE : MeasurableSet E)
    (hD : MeasurableSet D) (hne : P E ≠ 0)
    (hgood : ∀ z ∈ E, P (E ∩ {x | R z x}) ≠ 0 → z ∈ D) :
    P D ≠ 0 := by
  intro hd
  have hdiff : P (E \ D) ≠ 0 := by
    intro he
    apply hne
    refine measure_mono_null ?_ (measure_union_null he hd)
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inr hxD
    · exact Or.inl ⟨hx, hxD⟩
  obtain ⟨z, hz, hpos⟩ := hp (E \ D) (hE.diff hD) hdiff
  apply hz.2
  apply hgood z hz.1
  intro he
  apply hpos
  refine measure_mono_null ?_ he
  intro x hx
  exact ⟨hx.1.1, hx.2⟩

/-- The base points of the positive vertical sections of a measurable set. -/
def positiveSections (Q : Measure Y) (E : Set (X × Y)) : Set X :=
  {x | Q (Prod.mk x ⁻¹' E) ≠ 0}

theorem measurable_section_size (Q : Measure Y) [IsProbabilityMeasure Q]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    Measurable (fun x => Q (Prod.mk x ⁻¹' E)) := by
  apply measurable_measure_prodMk_left
  exact hE

theorem positiveSections_measurable (Q : Measure Y) [IsProbabilityMeasure Q]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    MeasurableSet (positiveSections Q E) := by
  exact ((measurableSet_singleton (0 : ENNReal)).preimage
    (measurable_section_size Q hE)).compl

/-- The null-set form of Tonelli's theorem is enough for the cone argument. -/
theorem sections_null_iff (P : Measure X) (Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    P.prod Q E = 0 ↔ P (positiveSections Q E) = 0 := by
  rw [Measure.prod_apply hE, lintegral_eq_zero_iff (measurable_section_size Q hE)]
  exact ae_iff

theorem swap_set_mass (P : Measure X) (Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    Q.prod P (Prod.swap ⁻¹' E) = P.prod Q E := by
  have hs : Measurable (Prod.swap : Y × X → X × Y) :=
    measurable_snd.prodMk measurable_fst
  calc
    _ = ∫⁻ y, P (Prod.mk y ⁻¹' (Prod.swap ⁻¹' E)) ∂Q :=
      Measure.prod_apply (hE.preimage hs)
    _ = _ := (Measure.prod_apply_symm hE).symm

/-- For two independent draws in a chain, one of the two orientations
always compares them. This applies to nonatomic laws and to ties alike. -/
theorem rich_chain [LinearOrder X] (P : Measure X) [IsProbabilityMeasure P]
    (hcmp : MeasurableSet {p : X × X | p.1 ≤ p.2}) :
    RichCones P (fun x y => x ≤ y) := by
  intro E hE hpos
  by_contra hn
  have hnull (z : X) (hz : z ∈ E) : P (E ∩ {x | z ≤ x}) = 0 := by
    by_contra h
    exact hn ⟨z, hz, h⟩
  let U : Set (X × X) := (E ×ˢ E) ∩ {p | p.1 ≤ p.2}
  have hU : MeasurableSet U := (hE.prod hE).inter hcmp
  have hsec (z : X) : P (Prod.mk z ⁻¹' U) = 0 := by
    by_cases hz : z ∈ E
    · refine measure_mono_null ?_ (hnull z hz)
      intro x hx
      exact ⟨hx.1.2, hx.2⟩
    · refine measure_mono_null ?_ (show P (∅ : Set X) = 0 from measure_empty)
      intro x hx
      exact (hz hx.1.1).elim
  have hzero : P.prod P U = 0 := by
    rw [Measure.prod_apply hU]
    simp only [hsec, lintegral_zero]
  have hswap : P.prod P (Prod.swap ⁻¹' U) = 0 := (swap_set_mass P P hU).trans hzero
  have hboth : P.prod P (E ×ˢ E) = 0 := by
    refine measure_mono_null ?_ (measure_union_null hzero hswap)
    intro p hp
    rcases le_total p.1 p.2 with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨⟨hp.2, hp.1⟩, h⟩
  rw [Measure.prod_prod] at hboth
  exact (mul_ne_zero hpos hpos) hboth

/-- The cone property tensorizes. First retain the points whose vertical
upper sections in the event have positive measure. Then find a horizontal
upper section of this retained set and integrate the vertical sections. -/
theorem RichCones.prod {P : Measure X} {Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : X → X → Prop} {S : Y → Y → Prop}
    (hp : RichCones P R) (hq : RichCones Q S)
    (hR : ∀ z, MeasurableSet {x | R z x})
    (hS : MeasurableSet {p : Y × Y | S p.1 p.2}) :
    RichCones (P.prod Q) (fun z x => R z.1 x.1 ∧ S z.2 x.2) := by
  intro E hE hpos
  let G : Set ((X × Y) × Y) := {p | (p.1.1, p.2) ∈ E ∧ S p.1.2 p.2}
  have hG : MeasurableSet G := by
    have h₁ : Measurable (fun p : (X × Y) × Y => (p.1.1, p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h₂ : Measurable (fun p : (X × Y) × Y => (p.1.2, p.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    exact (hE.preimage h₁).inter (hS.preimage h₂)
  let D := E ∩ positiveSections Q G
  have hD : MeasurableSet D := hE.inter (positiveSections_measurable Q hG)
  have hdpos : P.prod Q D ≠ 0 := by
    intro hd
    apply hpos
    apply (sections_null_iff P Q hE).mpr
    refine measure_mono_null ?_ ((sections_null_iff P Q hD).mp hd)
    intro x hx
    have hm : Measurable (Prod.mk x : Y → X × Y) := measurable_const.prodMk measurable_id
    apply hq.frequent (hE.preimage hm) (hD.preimage hm) hx
    intro y hy hsy
    exact ⟨hy, hsy⟩
  have hswap : Measurable (Prod.swap : Y × X → X × Y) :=
    measurable_snd.prodMk measurable_fst
  have hs : MeasurableSet (Prod.swap ⁻¹' D) := hD.preimage hswap
  have hhorizontal : Q (positiveSections P (Prod.swap ⁻¹' D)) ≠ 0 := by
    intro h
    apply hdpos
    rw [← swap_set_mass P Q hD]
    exact (sections_null_iff Q P hs).mpr h
  obtain ⟨y, hy⟩ := nonnull_point hhorizontal
  have hmy : Measurable (Prod.mk y : X → Y × X) := measurable_const.prodMk measurable_id
  obtain ⟨z, hz, hmany⟩ := hp _ (hs.preimage hmy) hy
  let U := E ∩ (({x | R z x} : Set X) ×ˢ ({u | S y u} : Set Y))
  have hU : MeasurableSet U := hE.inter
    ((hR z).prod (measurable_relation_ray (R := S) hS y))
  refine ⟨(z, y), hz.1, ?_⟩
  change P.prod Q U ≠ 0
  intro hnull
  apply hmany
  refine measure_mono_null ?_ ((sections_null_iff P Q hU).mp hnull)
  intro x hx
  have hv : Q (Prod.mk (x, y) ⁻¹' G) ≠ 0 := hx.1.2
  intro ht
  apply hv
  refine measure_mono_null ?_ ht
  intro u hu
  exact ⟨hu.1, hx.2, hu.2⟩

/-- A measurable order-preserving map carries the cone property to its
pushforward. The target relation only needs measurable individual rays. -/
theorem RichCones.push {P : Measure X} {Q : Measure Y}
    {R : X → X → Prop} {S : Y → Y → Prop} (hp : RichCones P R)
    (T : X → Y) (hm : Measurable T) (hmap : P.map T = Q)
    (hS : ∀ z, MeasurableSet {y | S z y})
    (horder : ∀ z x, R z x → S (T z) (T x)) : RichCones Q S := by
  have hpre (E : Set Y) (hE : MeasurableSet E) : P (T ⁻¹' E) = Q E := by
    rw [← Measure.map_apply hm hE, hmap]
  intro E hE he
  have hpos : P (T ⁻¹' E) ≠ 0 := by rw [hpre E hE]; exact he
  obtain ⟨z, hz, hh⟩ := hp _ (hE.preimage hm) hpos
  refine ⟨T z, hz, ?_⟩
  rw [← hpre _ (hE.inter (hS (T z)))]
  intro hnull
  apply hh
  refine measure_mono_null ?_ hnull
  intro x hx
  exact ⟨hx.1, horder z x hx.2⟩

end ConeProducts

section RefreshCoordinates

universe u w
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type u} [∀ i, MeasurableSpace (A i)]

/-- Replace one source by a new independent draw from that source's law. -/
def refreshOne (i : I) (p : (∀ j, A j) × A i) : ∀ j, A j :=
  Function.update p.1 i p.2

theorem measurable_refreshOne (i : I) : Measurable (refreshOne (A := A) i) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j = i
  · subst j
    simp only [refreshOne, Function.update_self]
    exact measurable_snd
  · simp only [refreshOne, Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Direct verification on measurable rectangles of independent replacement.
No assumption about atoms or the topology of the source spaces is used. -/
theorem refreshOne_rectangle (μ : ∀ i, Measure (A i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : I)
    (s : ∀ j, Set (A j)) (hs : ∀ j, MeasurableSet (s j)) :
    ((Measure.pi μ).prod (μ i)).map (refreshOne i) (Set.pi Set.univ s) =
      ∏ j, μ j (s j) := by
  have hrect : MeasurableSet (Set.pi Set.univ s) := by
    have he : Set.pi Set.univ s =
        ⋂ j, (fun x : (∀ k, A k) => x j) ⁻¹' s j := by
      ext x
      simp [Set.mem_pi]
    rw [he]
    exact MeasurableSet.iInter (fun j => (hs j).preimage (measurable_pi_apply j))
  let D : ∀ j, Set (A j) := Function.update s i Set.univ
  have he : (refreshOne (A := A) i) ⁻¹' Set.pi Set.univ s =
      (Set.pi Set.univ D) ×ˢ s i := by
    ext p
    change (∀ j ∈ (Set.univ : Set I), Function.update p.1 i p.2 j ∈ s j) ↔
      (∀ j ∈ (Set.univ : Set I), p.1 j ∈ D j) ∧ p.2 ∈ s i
    constructor
    · intro h
      constructor
      · intro j hj
        by_cases hji : j = i
        · subst j
          unfold D
          rw [Function.update_self]
          exact Set.mem_univ _
        · have hx := h j hj
          unfold D
          rw [Function.update_of_ne hji]
          rw [Function.update_of_ne hji] at hx
          exact hx
      · have hx := h i (Set.mem_univ i)
        rw [Function.update_self] at hx
        exact hx
    · intro h j hj
      by_cases hji : j = i
      · subst j
        rw [Function.update_self]
        exact h.2
      · have hx := h.1 j hj
        unfold D at hx
        rw [Function.update_of_ne hji] at hx ⊢
        exact hx
  have hprod : (∏ j, μ j (D j)) = ∏ j ∈ Finset.univ.erase i, μ j (s j) := by
    rw [← Finset.prod_erase_mul Finset.univ (fun j => μ j (D j)) (Finset.mem_univ i)]
    have hDi : D i = Set.univ := by unfold D; rw [Function.update_self]
    rw [hDi, measure_univ, mul_one]
    refine Finset.prod_congr rfl ?_
    intro j hj
    unfold D
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [Measure.map_apply (measurable_refreshOne i) hrect, he, Measure.prod_prod,
    Measure.pi_pi, hprod]
  exact Finset.prod_erase_mul _ (fun j => μ j (s j)) (Finset.mem_univ i)

theorem refreshOne_map (μ : ∀ i, Measure (A i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : I) :
    ((Measure.pi μ).prod (μ i)).map (refreshOne i) = Measure.pi μ := by
  symm
  apply Measure.pi_eq
  intro s hs
  exact refreshOne_rectangle μ i s hs

variable [∀ i, LinearOrder (A i)]

/-- Compare only the coordinates processed so far in the induction. -/
def onCoordinates (s : Finset I) (z x : ∀ i, A i) : Prop :=
  ∀ i ∈ s, z i ≤ x i

theorem comparison_cuts
    (hcmp : ∀ i, MeasurableSet {p : A i × A i | p.1 ≤ p.2})
    (i : I) (z : A i) : MeasurableSet {x | z ≤ x} :=
  measurable_relation_ray (R := fun x y : A i => x ≤ y) (hcmp i) z

theorem onCoordinates_measurable
    (hcmp : ∀ i, MeasurableSet {p : A i × A i | p.1 ≤ p.2})
    (s : Finset I) (z : ∀ i, A i) :
    MeasurableSet {x | onCoordinates s z x} := by
  have he : {x | onCoordinates s z x} =
      ⋂ i : I, ⋂ (_ : i ∈ s), (fun x : (∀ j, A j) => x i) ⁻¹' {a | z i ≤ a} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, onCoordinates]
  rw [he]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ =>
    (comparison_cuts hcmp i (z i)).preimage (measurable_pi_apply i)))

/-- Begin with no comparisons. To add a coordinate, tensor the old
relation with the order on a fresh independent source and push forward by
replacement. This leaves the prior unchanged and adds the new comparison. -/
theorem rich_coordinates (μ : ∀ i, Measure (A i))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hcmp : ∀ i, MeasurableSet {p : A i × A i | p.1 ≤ p.2}) (s : Finset I) :
    RichCones (Measure.pi μ) (onCoordinates s) := by
  induction s using Finset.induction_on with
  | empty =>
    intro E hE hpos
    obtain ⟨z, hz⟩ := nonnull_point hpos
    refine ⟨z, hz, ?_⟩
    have he : E ∩ {x | onCoordinates ∅ z x} = E := by
      ext x
      simp [onCoordinates]
    rw [he]
    exact hpos
  | @insert i s hi ih =>
    have hp := ih.prod (rich_chain (μ i) (hcmp i))
      (onCoordinates_measurable hcmp s) (hcmp i)
    refine hp.push (refreshOne (A := A) i) (measurable_refreshOne i)
      (refreshOne_map μ i) (onCoordinates_measurable hcmp (insert i s)) ?_
    intro z x h j hj
    rcases Finset.mem_insert.mp hj with hj | hj
    · subst j
      simp only [refreshOne, Function.update_self]
      exact h.2
    · have hji : j ≠ i := by
        intro he
        subst j
        exact hi hj
      simp only [refreshOne, Function.update_of_ne hji]
      exact h.1 j hj

/-- Every positive measurable event under a finite product of independent
ordered laws contains a point with a positive upper cone in that event. -/
theorem positive_cones_pi (μ : ∀ i, Measure (A i))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hcmp : ∀ i, MeasurableSet {p : A i × A i | p.1 ≤ p.2}) :
    PositiveCones (Measure.pi μ) := by
  intro E hE hpos
  obtain ⟨z, hz, hmany⟩ := rich_coordinates μ hcmp Finset.univ E hE hpos
  refine ⟨z, hz, ENNReal.toReal_pos ?_ (measure_ne_top _ _)⟩
  intro hnull
  apply hmany
  refine measure_mono_null ?_ hnull
  intro x hx
  exact ⟨hx.1, fun i => hx.2 i (Finset.mem_univ i)⟩

/-- Ordered-source guarantee for arbitrary independent marginal laws with
measurable comparison. The benchmark permits arbitrary measurable joint
message spaces. The constructed local alphabets are finite and the payoff
difference is evaluated under the original prior for either tie convention. -/
theorem measurable_ordered_guarantee
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hcmp : ∀ i, MeasurableSet {p : A i × A i | p.1 ≤ p.2})
    (f : (∀ i, A i) → ℝ) (weak : Bool) (hm : Measurable f) (hf : Monotone f)
    (hsub : Diminishing f) (hi : Integrable f (Measure.pi μ))
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hJ : q ≤ sSup (jointReturns.{w} (Measure.pi μ) f weak)) :
    MeasurableProductAtLeast (Measure.pi μ) f weak (q ^ 4 / 2 ^ 22) :=
  measurable_ordered_of_positive_cones μ (comparison_cuts hcmp)
    (positive_cones_pi μ hcmp) f weak hm hf hsub hi hq hq1 hJ

end RefreshCoordinates
end Persuasion
end





















noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace Persuasion

namespace Law

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Independent draws on two finite spaces. -/
def pair (P : Law X) (Q : Law Y) : Law (X × Y) where
  mass p := P.mass p.1 * Q.mass p.2
  nonneg p := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Q.total, mul_one, P.total]

theorem pair_avg (P : Law X) (Q : Law Y) (f : X × Y → ℝ) :
    (P.pair Q).avg f = P.avg (fun x => Q.avg (fun y => f (x, y))) := by
  simp only [avg, pair, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem mass_le_one (P : Law X) (x : X) : P.mass x ≤ 1 := by
  rw [← P.total]
  exact Finset.single_le_sum (f := P.mass) (fun y _ => P.nonneg y) (Finset.mem_univ x)

end Law

namespace Crossing

section Table

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The ordering of indices here is only used to specify the payoff table.
The realized bundles will be incomparable within each source. -/
def diagonal (p : I × I) : ℝ := flag (p.1 = p.2)

def above (p : I × I) : ℝ := flag (p.1 < p.2)

def wrong (p : I × I) : ℝ := flag (p.2 < p.1)

def table (r B : ℝ) (p : I × I) : ℝ := diagonal p - 2 * r - B * wrong p

theorem diagonal_avg (a b : Law I) :
    (a.pair b).avg diagonal = ∑ i, a.mass i * b.mass i := by
  rw [Law.pair_avg]
  simp [diagonal, Law.avg, flag, mul_ite]

theorem uniform_diagonal (P : Law I) {r : ℝ} (hu : ∀ i, P.mass i = r) :
    (P.pair P).avg diagonal = r := by
  rw [diagonal_avg]
  calc
    _ = ∑ i, P.mass i * r := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hu i]
    _ = r := by rw [← Finset.sum_mul, P.total, one_mul]

theorem uniform_above (P : Law I) {r : ℝ} (hu : ∀ i, P.mass i = r) :
    (P.pair P).avg above = (1 - r) / 2 := by
  have he : (fun p : I × I => diagonal p + above p + wrong p) =
      (fun _ => (1 : ℝ)) := by
    funext p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [diagonal, above, wrong, flag, h, h.ne, not_lt_of_ge h.le]
    · simp [diagonal, above, wrong, flag, h]
    · simp [diagonal, above, wrong, flag, h, h.ne', not_lt_of_ge h.le]
  have hs := congrArg (P.pair P).avg he
  have hw : (P.pair P).avg wrong = (P.pair P).avg above := by
    rw [Law.pair_avg, Law.pair_avg]
    exact P.avg_comm P (fun i j => flag (j < i))
  rw [Law.avg_add, Law.avg_add, uniform_diagonal P hu, hw, Law.avg_const] at hs
  linarith only [hs]

/-- Every obedient joint rule is bounded by the diagonal budget. A positive
scale is included so that the valuation can later be normalized. -/
theorem joint_ceiling (P : Law I) {r B c : ℝ} (hu : ∀ i, P.mass i = r)
    (hr : 0 < r) (hB : 0 ≤ B) (hc : 0 < c) {weak : Bool} {g : I × I → ℝ}
    (h : Certificate (P.pair P) (fun p => c * table r B p) g weak) :
    (P.pair P).avg g ≤ 1 / 2 := by
  have hp (p : I × I) : g p * (c * table r B p) + (c * (2 * r)) * g p ≤
      c * diagonal p := by
    have h₁ : g p * diagonal p ≤ diagonal p :=
      mul_le_of_le_one_left (flag_nonneg _) (h.upper p)
    have h₂ : 0 ≤ g p * (B * wrong p) :=
      mul_nonneg (h.lower p) (mul_nonneg hB (flag_nonneg _))
    unfold table
    linarith only [mul_le_mul_of_nonneg_left h₁ hc.le, mul_nonneg hc.le h₂]
  have hs := (P.pair P).avg_mono hp
  rw [Law.avg_add, Law.avg_const_mul, Law.avg_const_mul, uniform_diagonal P hu] at hs
  have hpos : 0 < c * (2 * r) := mul_pos hc (by linarith only [hr])
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hs, h.obedient]

/-- Accept the diagonal and randomize only on the upper triangle. Every
mass below one half and above the diagonal mass has strict obedience. -/
theorem joint_certificate_at (P : Law I) {r B c k : ℝ} (hu : ∀ i, P.mass i = r)
    (hr : 0 < r) (hr1 : r < 1 / 2) (hc : 0 < c) (weak : Bool)
    (hl : r ≤ k) (hk : k ≤ 1 / 2) (hstrict : weak = false → k < 1 / 2) :
    ∃ g : I × I → ℝ, Certificate (P.pair P) (fun p => c * table r B p) g weak ∧
      (P.pair P).avg g = k := by
  let α := (k - r) / ((1 - r) / 2)
  have hden : 0 < (1 - r) / 2 := by linarith only [hr1]
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hl) hden.le
  have hα1 : α ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    linarith only [hk, hr]
  have hαe : α * ((1 - r) / 2) = k - r := div_mul_cancel₀ _ hden.ne'
  let g : I × I → ℝ := fun p => diagonal p + α * above p
  have hloc (p : I × I) : 0 ≤ g p ∧ g p ≤ 1 ∧
      g p * (c * table r B p) + (c * (2 * r)) * g p = c * diagonal p := by
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [g, table, diagonal, above, wrong, flag, h, h.ne, not_lt_of_ge h.le,
        hα, hα1] <;> ring
    · simp [g, table, diagonal, above, wrong, flag, h] <;> ring
    · simp [g, table, diagonal, above, wrong, flag, h, h.ne', not_lt_of_ge h.le]
  have hg : (P.pair P).avg g = k := by
    unfold g
    rw [Law.avg_add, Law.avg_const_mul, uniform_diagonal P hu, uniform_above P hu, hαe]
    ring
  have hfun : (fun p => g p * (c * table r B p) + (c * (2 * r)) * g p) =
      (fun p => c * diagonal p) := funext (fun p => (hloc p).2.2)
  have hv := congrArg (P.pair P).avg hfun
  rw [Law.avg_add, Law.avg_const_mul, Law.avg_const_mul, hg, uniform_diagonal P hu] at hv
  have he : (P.pair P).avg (fun p => g p * (c * table r B p)) =
      c * (2 * r) * (1 / 2 - k) := by linarith only [hv]
  have hpos : 0 < c * (2 * r) := mul_pos hc (by linarith only [hr])
  refine ⟨g, ⟨fun p => (hloc p).1, fun p => (hloc p).2.1, ?_, ?_⟩, hg⟩
  · rw [he]
    exact mul_nonneg hpos.le (sub_nonneg.mpr hk)
  · intro hw _
    rw [he]
    exact mul_pos hpos (sub_pos.mpr (hstrict hw))

/-- The benchmark is exactly one half under either tie convention. -/
theorem joint_exact (P : Law I) {r B c : ℝ} (hu : ∀ i, P.mass i = r)
    (hr : 0 < r) (hr1 : r < 1 / 2) (hB : 0 ≤ B) (hc : 0 < c) (weak : Bool) :
    finiteJointSup (P.pair P) (fun p => c * table r B p) weak = 1 / 2 := by
  let f : I × I → ℝ := fun p => c * table r B p
  let J := finiteJointSup (P.pair P) f weak
  have hv : FiniteJointValue (P.pair P) f weak J := finiteJointSup_value _ _ _
  change J = 1 / 2
  apply le_antisymm
  · apply hv.2
    intro M _ K
    rw [← avg_jointRule]
    exact joint_ceiling P hu hr hB hc (jointRule_certificate (P.pair P) K f weak)
  · by_contra hn
    have hJ : J < 1 / 2 := lt_of_not_ge hn
    let a := max J r
    have ha : a < 1 / 2 := max_lt hJ hr1
    let k := (a + 1 / 2) / 2
    have hk : k < 1 / 2 := by unfold k; linarith only [ha]
    have hak : a < k := by unfold k; linarith only [ha]
    have hrk : r ≤ k := (le_max_right J r).trans hak.le
    obtain ⟨g, hg, he⟩ := joint_certificate_at (B := B) P hu hr hr1 hc weak hrk hk.le
      (fun _ => hk)
    have hle : (P.pair P).avg g ≤ J := hg.recommend_success.trans (hv.1 Bool hg.recommend)
    rw [he] at hle
    exact (not_lt_of_ge hle) ((le_max_left J r).trans_lt hak)

/-- At weak indifference the optimum itself is attained by two messages. -/
theorem joint_weak_attained (P : Law I) {r B c : ℝ} (hu : ∀ i, P.mass i = r)
    (hr : 0 < r) (hr1 : r < 1 / 2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ K : Kernel (I × I) Bool,
      success (P.pair P) K (fun p => c * table r B p) true = 1 / 2 := by
  obtain ⟨g, hg, he⟩ := joint_certificate_at (B := B) P hu hr hr1 hc true hr1.le
    le_rfl (by simp)
  refine ⟨hg.recommend, le_antisymm ?_ (he.ge.trans hg.recommend_success)⟩
  rw [← avg_jointRule]
  exact joint_ceiling P hu hr hB hc (jointRule_certificate _ _ _ _)

end Table

section PosteriorGeometry

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- A rightmost or leftmost sufficiently large posterior atom. The marker
is unique whenever it exists. -/
def rightMark (r : ℝ) (a : Law I) (i : I) : Prop :=
  r / 4 ≤ a.mass i ∧ ∀ j, i < j → a.mass j < r / 4

def leftMark (r : ℝ) (b : Law I) (i : I) : Prop :=
  r / 4 ≤ b.mass i ∧ ∀ j, j < i → b.mass j < r / 4

theorem right_unique {r : ℝ} {a : Law I} {i j : I}
    (hi : rightMark r a i) (hj : rightMark r a j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((not_lt_of_ge hj.1) (hi.2 j h)).elim
  · exact h
  · exact ((not_lt_of_ge hi.1) (hj.2 i h)).elim

theorem left_unique {r : ℝ} {b : Law I} {i j : I}
    (hi : leftMark r b i) (hj : leftMark r b j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((not_lt_of_ge hi.1) (hj.2 i h)).elim
  · exact h
  · exact ((not_lt_of_ge hj.1) (hi.2 j h)).elim

theorem unique_flags (p : I → Prop) (h : ∀ i j, p i → p j → i = j) :
    (∑ i, flag (p i)) ≤ 1 := by
  by_cases he : ∃ i, p i
  · obtain ⟨i, hi⟩ := he
    rw [Finset.sum_eq_single i]
    · exact flag_le_one _
    · intro j _ hji
      exact flag_no (fun hj => hji (h j i hj hi))
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  · have hz : (∑ i, flag (p i)) = 0 := Finset.sum_eq_zero
      (fun i _ => flag_no (fun hi => he ⟨i, hi⟩))
    rw [hz]
    exact zero_le_one

theorem wrong_atom (a b : Law I) {i j : I} (h : j < i) :
    a.mass i * b.mass j ≤ (a.pair b).avg wrong := by
  have hl := Finset.single_le_sum (f := fun p : I × I =>
    (a.pair b).mass p * wrong p)
    (fun p _ => mul_nonneg ((a.pair b).nonneg p) (show 0 ≤ wrong p from flag_nonneg _))
    (Finset.mem_univ (i, j))
  have he : wrong (i, j) = 1 := flag_yes h
  rw [he, mul_one] at hl
  exact hl

/-- The large penalty rules out any reversed pair of substantial atoms.
The diagonal reward must meanwhile be at least twice its prior mean. -/
theorem posterior_constraints (a b : Law I) {r B c : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hc : 0 < c) (hlarge : 1 < B * (r / 4) ^ 2)
    (weak : Bool) (hs : willing weak ((a.pair b).avg (fun p => c * table r B p))) :
    2 * r ≤ (∑ i, a.mass i * b.mass i) ∧
      ∀ i j, j < i → r / 4 ≤ a.mass i → r / 4 ≤ b.mass j → False := by
  have hv : willing weak (c * ((a.pair b).avg diagonal - 2 * r -
      B * (a.pair b).avg wrong)) := by
    simpa only [table, Law.avg_const_mul, Law.avg_sub, Law.avg_const] using hs
  have hprofit : 0 ≤ (a.pair b).avg diagonal - 2 * r - B * (a.pair b).avg wrong := by
    have h := (willing_scale weak hc _).mp hv
    cases weak
    · change 0 < (a.pair b).avg diagonal - 2 * r - B * (a.pair b).avg wrong at h
      exact h.le
    · exact h
  have hw : 0 ≤ (a.pair b).avg wrong := (a.pair b).avg_nonneg (fun _ => flag_nonneg _)
  have hd : (a.pair b).avg diagonal ≤ 1 := (a.pair b).avg_le_one (fun _ => flag_le_one _)
  constructor
  · rw [← diagonal_avg]
    linarith only [hprofit, mul_nonneg hB hw]
  · intro i j hji hai hbj
    have hl : (r / 4) ^ 2 ≤ (a.pair b).avg wrong := by
      rw [pow_two]
      exact (mul_le_mul hai hbj (by linarith only [hr]) (a.nonneg i)).trans
        (wrong_atom a b hji)
    linarith only [hlarge, hprofit, hd, hr, mul_le_mul_of_nonneg_left hl hB]

/-- Outside the rightmost substantial atom of the first posterior, every
diagonal term has a small factor. Consequently a successful profile has a
common marked index carrying at least `r` of the diagonal probability. -/
theorem common_mark (a b : Law I) {r : ℝ} (hr : 0 < r)
    (hd : 2 * r ≤ ∑ i, a.mass i * b.mass i)
    (hcross : ∀ i j, j < i → r / 4 ≤ a.mass i → r / 4 ≤ b.mass j → False) :
    ∃ i, rightMark r a i ∧ leftMark r b i ∧ r ≤ a.mass i * b.mass i := by
  by_contra hn
  have hr4 : 0 ≤ r / 4 := by linarith only [hr]
  have hpoint (i : I) : a.mass i * b.mass i ≤
      (r / 4) * a.mass i + (r / 4) * b.mass i + r * flag (rightMark r a i) := by
    have h₁ := mul_nonneg hr4 (a.nonneg i)
    have h₂ := mul_nonneg hr4 (b.nonneg i)
    have h₃ := mul_nonneg hr.le (flag_nonneg (rightMark r a i))
    by_cases ha : r / 4 ≤ a.mass i
    · by_cases hb : r / 4 ≤ b.mass i
      · have hR : rightMark r a i := ⟨ha, fun j hij =>
          lt_of_not_ge (fun hj => hcross j i hij hj hb)⟩
        have hL : leftMark r b i := ⟨hb, fun j hji =>
          lt_of_not_ge (fun hj => hcross i j hji ha hj)⟩
        have hsmall : a.mass i * b.mass i < r :=
          lt_of_not_ge (fun h => hn ⟨i, hR, hL, h⟩)
        rw [flag_yes hR]
        linarith only [h₁, h₂, hsmall]
      · have h := mul_le_mul_of_nonneg_left (lt_of_not_ge hb).le (a.nonneg i)
        linarith only [h, h₂, h₃]
    · have h := mul_le_mul_of_nonneg_right (lt_of_not_ge ha).le (b.nonneg i)
      linarith only [h, h₁, h₃]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, a.total, b.total] at hsum
  have hmark := unique_flags (rightMark r a) (fun _ _ hi hj => right_unique hi hj)
  linarith only [hd, hsum, mul_le_mul_of_nonneg_left hmark hr.le, hr]

/-- A successful product posterior forces one source to put an unusually
large mass at the index identified by the other source alone. -/
theorem posterior_witness (a b : Law I) {r B c s : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hc : 0 < c) (hlarge : 1 < B * (r / 4) ^ 2)
    (hs : 0 < s) (hsq : s ^ 2 ≤ r) (weak : Bool)
    (h : willing weak ((a.pair b).avg (fun p => c * table r B p))) :
    ∃ i, (s ≤ a.mass i ∧ leftMark r b i) ∨ (rightMark r a i ∧ s ≤ b.mass i) := by
  obtain ⟨hd, hcross⟩ := posterior_constraints a b hr hB hc hlarge weak h
  obtain ⟨i, hi, hj, hm⟩ := common_mark a b hr hd hcross
  refine ⟨i, ?_⟩
  by_cases ha : s ≤ a.mass i
  · exact Or.inl ⟨ha, hj⟩
  · right
    refine ⟨hi, ?_⟩
    by_contra hb
    have hlt : a.mass i * b.mass i < s * s :=
      (mul_le_mul_of_nonneg_right (lt_of_not_ge ha).le (b.nonneg i)).trans_lt
        (mul_lt_mul_of_pos_left (lt_of_not_ge hb) hs)
    rw [← pow_two] at hlt
    exact (not_lt_of_ge (hsq.trans hm)) hlt

end PosteriorGeometry

section MeasuredBounds

variable {M N I : Type*} [MeasurableSpace M] [MeasurableSpace N] [Fintype I]

theorem real_union_le (P : Measure M) [IsProbabilityMeasure P] (E F : Set M) :
    P.real (E ∪ F) ≤ P.real E + P.real F := by
  unfold Measure.real
  rw [← ENNReal.toReal_add (measure_ne_top P E) (measure_ne_top P F)]
  apply ENNReal.toReal_mono _ (measure_union_le E F)
  exact ENNReal.add_ne_top.mpr ⟨measure_ne_top P E, measure_ne_top P F⟩

theorem real_cover_le (P : Measure M) [IsProbabilityMeasure P] (E : Set M)
    (D : I → Set M) (h : ∀ m ∈ E, ∃ i, m ∈ D i) :
    P.real E ≤ ∑ i, P.real (D i) := by
  have hsub : E ⊆ ⋃ i, D i := fun m hm => Set.mem_iUnion.mpr (h m hm)
  have hle : P E ≤ ∑ i, P (D i) := by
    have hh := (measure_mono hsub : P E ≤ P (⋃ i, D i)).trans (measure_iUnion_le D)
    rw [tsum_fintype] at hh
    exact hh
  have hfin : (∑ i, P (D i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top P (D i))
  have hh := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top P (D i))] at hh
  exact hh

theorem real_disjoint_sum (P : Measure M) [IsProbabilityMeasure P] (D : I → Set M)
    (hm : ∀ i, MeasurableSet (D i)) (hu : ∀ i j m, m ∈ D i → m ∈ D j → i = j) :
    (∑ i, P.real (D i)) ≤ 1 := by
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun {m} hi hj => hij (hu i j m hi hj))
  have hh := real_prob_le_one P (⋃ i, D i)
  unfold Measure.real at hh
  rw [measure_iUnion hd hm, tsum_fintype,
    ENNReal.toReal_sum (fun i _ => measure_ne_top P (D i))] at hh
  exact hh

theorem real_rectangle (P : Measure M) (Q : Measure N)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (E : Set M) (F : Set N) :
    (P.prod Q).real (E ×ˢ F) = P.real E * Q.real F := by
  unfold Measure.real
  rw [Measure.prod_prod, ENNReal.toReal_mul]

/-- The posterior means equal the prior atom masses. The message space can
be arbitrary, including an atomless space. -/
structure PosteriorMeans (P : Measure M) (a : M → Law I) (r : ℝ) : Prop where
  measurable : ∀ i, Measurable (fun m => (a m).mass i)
  mean : ∀ i, (∫ m, (a m).mass i ∂P) = r

namespace PosteriorMeans

variable {P : Measure M} [IsProbabilityMeasure P] {a : M → Law I} {r : ℝ}

theorem atom_integrable (h : PosteriorMeans P a r) (i : I) :
    Integrable (fun m => (a m).mass i) P := by
  apply (integrable_const (1 : ℝ)).mono' (h.measurable i).aestronglyMeasurable
  refine Filter.Eventually.of_forall ?_
  intro m
  rw [Real.norm_eq_abs, abs_of_nonneg ((a m).nonneg i)]
  exact (a m).mass_le_one i

theorem atom_tail (h : PosteriorMeans P a r) (i : I) {s : ℝ} (hs : 0 < s) :
    P.real {m | s ≤ (a m).mass i} ≤ r / s := by
  let E : Set M := {m | s ≤ (a m).mass i}
  have hE : MeasurableSet E := measurableSet_le measurable_const (h.measurable i)
  have hi : Integrable (E.indicator (fun _ => s)) P :=
    real_integrable_indicator (integrable_const _) hE
  have hp (m : M) : E.indicator (fun _ => s) m ≤ (a m).mass i := by
    by_cases hm : m ∈ E
    · rw [Set.indicator_of_mem hm]
      exact hm
    · simpa [Set.indicator, hm] using (a m).nonneg i
  have hh := integral_mono hi (h.atom_integrable i) hp
  rw [real_integral_indicator hE, real_setIntegral_const, h.mean i] at hh
  exact (le_div_iff₀ hs).mpr hh

variable [LinearOrder I]

theorem right_measurable (h : PosteriorMeans P a r) (i : I) :
    MeasurableSet {m | rightMark r (a m) i} := by
  have he : {m | rightMark r (a m) i} = {m | r / 4 ≤ (a m).mass i} ∩
      ⋂ j : I, ⋂ (_ : i < j), {m | (a m).mass j < r / 4} := by
    ext m
    simp [rightMark]
  rw [he]
  exact (measurableSet_le measurable_const (h.measurable i)).inter
    (MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
      measurableSet_lt (h.measurable j) measurable_const)))

theorem left_measurable (h : PosteriorMeans P a r) (i : I) :
    MeasurableSet {m | leftMark r (a m) i} := by
  have he : {m | leftMark r (a m) i} = {m | r / 4 ≤ (a m).mass i} ∩
      ⋂ j : I, ⋂ (_ : j < i), {m | (a m).mass j < r / 4} := by
    ext m
    simp [leftMark]
  rw [he]
  exact (measurableSet_le measurable_const (h.measurable i)).inter
    (MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
      measurableSet_lt (h.measurable j) measurable_const)))

end PosteriorMeans

variable [LinearOrder I]

/-- Under independent local experiments the messages have product law and
the conditional state law is the product of the two local posteriors. -/
def productReturn (P : Measure M) (Q : Measure N) (a : M → Law I) (b : N → Law I)
    (f : I × I → ℝ) (weak : Bool) : ℝ :=
  (P.prod Q).real {p | willing weak (((a p.1).pair (b p.2)).avg f)}

/-- Uniform bound over independent Bayes-plausible posterior laws. The
threshold `s` may be any positive number with square at most the uniform
atom mass. This form avoids a square root when the number of states is a square. -/
theorem product_posterior_bound (P : Measure M) (Q : Measure N)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a : M → Law I) (b : N → Law I) {r B c s : ℝ}
    (ha : PosteriorMeans P a r) (hb : PosteriorMeans Q b r)
    (hr : 0 < r) (hB : 0 ≤ B) (hc : 0 < c) (hlarge : 1 < B * (r / 4) ^ 2)
    (hs : 0 < s) (hsq : s ^ 2 ≤ r) (weak : Bool) :
    productReturn P Q a b (fun p => c * table r B p) weak ≤ 2 * (r / s) := by
  let A : I → Set M := fun i => {m | s ≤ (a m).mass i}
  let D : I → Set N := fun i => {n | s ≤ (b n).mass i}
  let R : I → Set M := fun i => {m | rightMark r (a m) i}
  let L : I → Set N := fun i => {n | leftMark r (b n) i}
  let U : I → Set (M × N) := fun i => (A i ×ˢ L i) ∪ (R i ×ˢ D i)
  let E : Set (M × N) := {p | willing weak
    (((a p.1).pair (b p.2)).avg (fun z => c * table r B z))}
  have hcover (p : M × N) (hp : p ∈ E) : ∃ i, p ∈ U i :=
    posterior_witness (a p.1) (b p.2) hr hB hc hlarge hs hsq weak hp
  have hR : (∑ i, P.real (R i)) ≤ 1 := real_disjoint_sum P R ha.right_measurable
    (fun _ _ _ hi hj => right_unique hi hj)
  have hL : (∑ i, Q.real (L i)) ≤ 1 := real_disjoint_sum Q L hb.left_measurable
    (fun _ _ _ hi hj => left_unique hi hj)
  have hrow (i : I) : (P.prod Q).real (U i) ≤
      (r / s) * Q.real (L i) + (r / s) * P.real (R i) := by
    refine (real_union_le (P.prod Q) (A i ×ˢ L i) (R i ×ˢ D i)).trans ?_
    rw [real_rectangle, real_rectangle, mul_comm (P.real (R i))]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (ha.atom_tail i hs) ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_right (hb.atom_tail i hs) ENNReal.toReal_nonneg)
  have hsum := (real_cover_le (P.prod Q) E U hcover).trans
    (Finset.sum_le_sum (fun i _ => hrow i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hrs := div_nonneg hr.le hs.le
  change (P.prod Q).real E ≤ 2 * (r / s)
  linarith only [hsum, mul_le_mul_of_nonneg_left hL hrs,
    mul_le_mul_of_nonneg_left hR hrs]

end MeasuredBounds
end Crossing
end Persuasion
end



noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace Persuasion

section LatticeTables

variable {L J : Type*} [Lattice L] [Fintype J]

/-- Submodularity on a lattice, including lattices with incomparable outcomes. -/
def LatticeDiminishing (f : L → ℝ) : Prop :=
  ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y

/-- The indicator of a principal lower set is supermodular. -/
theorem principal_supermodular (t x y : L) :
    flag (x ≤ t) + flag (y ≤ t) ≤ flag (x ⊓ y ≤ t) + flag (x ⊔ y ≤ t) := by
  by_cases hx : x ≤ t
  · have hi : x ⊓ y ≤ t := inf_le_left.trans hx
    rw [flag_yes hx, flag_yes hi]
    by_cases hy : y ≤ t
    · rw [flag_yes hy, flag_yes (sup_le hx hy)]
    · rw [flag_no hy]
      exact add_le_add le_rfl (flag_nonneg _)
  · rw [flag_no hx, zero_add]
    by_cases hy : y ≤ t
    · have hi : x ⊓ y ≤ t := inf_le_right.trans hy
      rw [flag_yes hy, flag_yes hi]
      exact le_add_of_nonneg_right (flag_nonneg _)
    · rw [flag_no hy]
      exact add_nonneg (flag_nonneg _) (flag_nonneg _)

/-- Deduct nonnegative charges on principal lower sets from a constant. -/
def lowerTable (T : J → L) (a : J → ℝ) (M : ℝ) (x : L) : ℝ :=
  M - ∑ j, a j * flag (x ≤ T j)

theorem lowerTable_mono (T : J → L) (a : J → ℝ) (M : ℝ)
    (ha : ∀ j, 0 ≤ a j) : Monotone (lowerTable T a M) := by
  intro x y hxy
  unfold lowerTable
  apply sub_le_sub_left
  refine Finset.sum_le_sum ?_
  intro j _
  exact mul_le_mul_of_nonneg_left (flag_mono (fun h => hxy.trans h)) (ha j)

theorem lowerTable_diminishing (T : J → L) (a : J → ℝ) (M : ℝ)
    (ha : ∀ j, 0 ≤ a j) : LatticeDiminishing (lowerTable T a M) := by
  intro x y
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (principal_supermodular (T j) x y) (ha j))
  simp only [mul_add, Finset.sum_add_distrib] at h
  unfold lowerTable
  linarith only [h]

theorem lowerTable_le (T : J → L) (a : J → ℝ) (M : ℝ)
    (ha : ∀ j, 0 ≤ a j) (x : L) : lowerTable T a M x ≤ M := by
  unfold lowerTable
  exact sub_le_self _ (Finset.sum_nonneg (fun j _ => mul_nonneg (ha j) (flag_nonneg _)))

/-- An antichain of realized outcomes admits exact interpolation by lower
set charges. The actual charge signs are checked separately. -/
theorem lowerTable_interpolates (T : J → L) (z : J → ℝ) (M : ℝ)
    (hT : ∀ i j, T i ≤ T j → i = j) (i : J) :
    lowerTable T (fun j => M - z j) M (T i) = z i := by
  unfold lowerTable
  rw [Finset.sum_eq_single i]
  · rw [flag_yes (le_refl (T i))]
    ring
  · intro j _ hji
    have hn : ¬T i ≤ T j := fun h => hji (hT i j h).symm
    rw [flag_no hn, mul_zero]
  · intro hn
    exact (hn (Finset.mem_univ i)).elim

end LatticeTables

namespace Crossing

section Bundles

variable {I : Type*}

/-- The two independent sources supply singleton sets in disjoint blocks. -/
def leftBundle (i : I) : Set (I ⊕ I) := {Sum.inl i}

def rightBundle (i : I) : Set (I ⊕ I) := {Sum.inr i}

def bundle (p : I × I) : Set (I ⊕ I) := leftBundle p.1 ∪ rightBundle p.2

theorem left_antichain (i j : I) (h : leftBundle i ⊆ leftBundle j) : i = j := by
  have hi : Sum.inl i ∈ leftBundle j := h (show Sum.inl i ∈ leftBundle i from rfl)
  simpa [leftBundle] using hi

theorem right_antichain (i j : I) (h : rightBundle i ⊆ rightBundle j) : i = j := by
  have hi : Sum.inr i ∈ rightBundle j := h (show Sum.inr i ∈ rightBundle i from rfl)
  simpa [rightBundle] using hi

theorem bundle_antichain (p q : I × I) (h : bundle p ≤ bundle q) : p = q := by
  have hsub : bundle p ⊆ bundle q := h
  have h₁ : Sum.inl p.1 ∈ bundle q := hsub (Or.inl (show Sum.inl p.1 ∈ leftBundle p.1 from rfl))
  have h₂ : Sum.inr p.2 ∈ bundle q := hsub (Or.inr (show Sum.inr p.2 ∈ rightBundle p.2 from rfl))
  apply Prod.ext
  · simpa [bundle, leftBundle, rightBundle] using h₁
  · simpa [bundle, leftBundle, rightBundle] using h₂

/-- The receiver evaluates the valuation of the realized union against a
fixed cutoff of one half. -/
def bundlePayoff (V : Set (I ⊕ I) → ℝ) (p : I × I) : ℝ := V (bundle p) - 1 / 2

variable [Fintype I] [LinearOrder I]

/-- Extend the crossing table to the entire set lattice, then normalize by
its value at the empty set. The positive rescaling is common to all states. -/
theorem lattice_realization {r B : ℝ} (hr : 0 < r) (hr1 : r < 1 / 2)
    (hB : 2 < B) (hp : ∃ p : I × I, p.2 < p.1) :
    ∃ (V : Set (I ⊕ I) → ℝ) (c : ℝ), 0 < c ∧ Monotone V ∧
      LatticeDiminishing V ∧ (∀ S, 0 ≤ V S ∧ V S ≤ 1) ∧
      bundlePayoff V = (fun p => c * table r B p) := by
  let M := 1 - 2 * r
  let a : I × I → ℝ := fun p => M - table r B p
  let F : Set (I ⊕ I) → ℝ := lowerTable bundle a M
  have hM : 0 < M := by unfold M; linarith only [hr1]
  have hB0 : 0 ≤ B := by linarith only [hB]
  have hd (p : I × I) : diagonal p ≤ 1 := flag_le_one _
  have ha (p : I × I) : 0 ≤ a p := by
    have hw : 0 ≤ wrong p := flag_nonneg _
    unfold a M table
    linarith only [hd p, mul_nonneg hB0 hw]
  have hm : Monotone F := lowerTable_mono bundle a M ha
  have hs : LatticeDiminishing F := lowerTable_diminishing bundle a M ha
  have hu (S : Set (I ⊕ I)) : F S ≤ M := lowerTable_le bundle a M ha S
  have he (p : I × I) : F (bundle p) = table r B p :=
    lowerTable_interpolates bundle (table r B) M bundle_antichain p
  obtain ⟨p, hp⟩ := hp
  have hbottom : F ∅ < -M := by
    have hle : F ∅ ≤ F (bundle p) := hm (Set.empty_subset _)
    have hw : wrong p = 1 := flag_yes hp
    rw [he p, table, hw] at hle
    unfold M
    linarith only [hle, hd p, hB, hr]
  have hden : 0 < 2 * (-F ∅) := by linarith only [hbottom, hM]
  let c := 1 / (2 * (-F ∅))
  have hc : 0 < c := div_pos zero_lt_one hden
  have hscale : c * (2 * (-F ∅)) = 1 := div_mul_cancel₀ _ hden.ne'
  let V : Set (I ⊕ I) → ℝ := fun S => 1 / 2 + c * F S
  refine ⟨V, c, hc, ?_, ?_, ?_, ?_⟩
  · intro S T hST
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm hST) hc.le)
  · intro S T
    unfold V
    linarith only [mul_le_mul_of_nonneg_left (hs S T) hc.le]
  · intro S
    have hl : F ∅ ≤ F S := hm (Set.empty_subset _)
    have hh : F S ≤ -F ∅ := (hu S).trans (by linarith only [hbottom])
    have h₁ := mul_le_mul_of_nonneg_left hl hc.le
    have h₂ := mul_le_mul_of_nonneg_left hh hc.le
    unfold V
    constructor <;> linarith only [h₁, h₂, hscale]
  · funext z
    change 1 / 2 + c * F (bundle z) - 1 / 2 = c * table r B z
    rw [he z]
    ring

end Bundles

/-- The exact penalty in the proposed family is the fourth power of the
number of outcomes. -/
theorem uniform_parameters {n : ℕ} (hn : 4 < n) :
    0 < 1 / (n : ℝ) ∧ 1 / (n : ℝ) < 1 / 2 ∧ 2 < (n : ℝ) ^ 4 ∧
      1 < (n : ℝ) ^ 4 * ((1 / (n : ℝ)) / 4) ^ 2 := by
  have h4 : (4 : ℝ) < (n : ℝ) := by
    simpa using (Nat.cast_lt.mpr hn : ((4 : ℕ) : ℝ) < (n : ℝ))
  have h0 : 0 < (n : ℝ) := by linarith only [h4]
  have h2 : 16 < (n : ℝ) ^ 2 := by
    linarith only [h4, sq_nonneg ((n : ℝ) - 4)]
  have hB : 2 < (n : ℝ) ^ 4 := by
    linarith only [h2, sq_nonneg ((n : ℝ) ^ 2 - 1)]
  have hr : 1 / (n : ℝ) < 1 / 2 := by
    apply (div_lt_iff₀ h0).mpr
    linarith only [h4]
  have he : 1 / (n : ℝ) * (n : ℝ) = 1 := div_mul_cancel₀ _ h0.ne'
  refine ⟨div_pos zero_lt_one h0, hr, hB, ?_⟩
  calc
    (1 : ℝ) < (n : ℝ) ^ 2 / 16 := by linarith only [h2]
    _ = (n : ℝ) ^ 2 / 16 * (1 / (n : ℝ) * (n : ℝ)) ^ 2 := by rw [he]; ring
    _ = (n : ℝ) ^ 4 * ((1 / (n : ℝ)) / 4) ^ 2 := by ring

/-- Square numbers of outcomes suffice to make the bound arbitrarily small. -/
theorem small_square {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 4 < n ∧ ∃ s : ℝ, 0 < s ∧ s ^ 2 = 1 / (n : ℝ) ∧
      2 * ((1 / (n : ℝ)) / s) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (4 : ℝ) (2 / ε))
  have hk4 : (4 : ℝ) < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hkε : 2 / ε < (k : ℝ) := (le_max_right _ _).trans_lt hk
  have hk0 : 0 < (k : ℝ) := by linarith only [hk4]
  have hkk : ((4 : ℕ) : ℝ) < ((k * k : ℕ) : ℝ) := by
    have h : (4 : ℝ) < (k : ℝ) * (k : ℝ) := by
      linarith only [hk4, sq_nonneg ((k : ℝ) - 2)]
    simpa using h
  let s := 1 / (k : ℝ)
  have hs : 0 < s := div_pos zero_lt_one hk0
  have he : s ^ 2 = 1 / ((k * k : ℕ) : ℝ) := by
    unfold s
    rw [Nat.cast_mul, pow_two, div_mul_div_comm, one_mul]
  have hdiv : (1 / ((k * k : ℕ) : ℝ)) / s = s := by
    apply (div_eq_iff hs.ne').mpr
    rw [← he, pow_two]
  refine ⟨k * k, Nat.cast_lt.mp hkk, s, hs, he, ?_⟩
  rw [hdiv]
  unfold s
  rw [← mul_div_assoc, mul_one]
  apply (div_lt_iff₀ hk0).mpr
  linarith only [(div_lt_iff₀ hε).mp hkε]

end Crossing

section DiscreteMeasures

variable {X : Type*} [Fintype X] [MeasurableSpace X]

namespace Law

/-- Realize a finite law as a probability measure on its state space. -/
def asMeasure (P : Law X) : Measure X :=
  Measure.sum (fun x => ENNReal.ofReal (P.mass x) • Measure.dirac x)

theorem asMeasure_apply (P : Law X) {E : Set X} (hE : MeasurableSet E) :
    P.asMeasure E = ENNReal.ofReal (P.prob (fun x => x ∈ E)) := by
  rw [asMeasure, Measure.sum_apply _ hE, tsum_fintype]
  unfold prob avg
  rw [ENNReal.ofReal_sum_of_nonneg
    (fun x _ => mul_nonneg (P.nonneg x) (flag_nonneg (x ∈ E)))]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Measure.smul_apply, Measure.dirac_apply' x hE]
  by_cases hx : x ∈ E <;> simp [Set.indicator, flag, hx]

instance asMeasure_probability (P : Law X) : IsProbabilityMeasure P.asMeasure where
  measure_univ := by
    rw [P.asMeasure_apply MeasurableSet.univ]
    simp [prob, flag, avg_const]

theorem asMeasure_real (P : Law X) {E : Set X} (hE : MeasurableSet E) :
    P.asMeasure.real E = P.prob (fun x => x ∈ E) := by
  rw [Measure.real, P.asMeasure_apply hE, ENNReal.toReal_ofReal (P.prob_nonneg _)]

theorem asMeasure_singleton [MeasurableSingletonClass X] (P : Law X) (x : X) :
    P.asMeasure.real {x} = P.mass x := by
  rw [P.asMeasure_real (measurableSet_singleton x)]
  exact P.avg_eq_flag x

end Law

/-- The identity observation on a discrete finite space. -/
def atomLabel (X : Type*) [MeasurableSpace X] [MeasurableSingletonClass X] : Label X X where
  get x := x
  fibres x := measurableSet_singleton x

variable [MeasurableSingletonClass X]

theorem atomLabel_law (P : Law X) : (atomLabel X).law P.asMeasure = P := by
  apply Law.mass_ext
  intro x
  exact P.asMeasure_singleton x

theorem Law.asMeasure_integral (P : Law X) (f : X → ℝ) :
    (∫ x, f x ∂P.asMeasure) = P.avg f := by
  have h := (atomLabel X).average P.asMeasure f
  rw [atomLabel_law] at h
  exact h.symm

theorem atomLabel_prob (P : Measure X) [IsProbabilityMeasure P] (p : X → Prop) :
    ((atomLabel X).law P).prob p = P.real {x | p x} := by
  let E : Set X := {x | p x}
  have hm : Measurable (fun x => flag (p x)) :=
    (atomLabel X).measurable (fun x => flag (p x))
  have hE : MeasurableSet E := by
    have he : E = {x | (0 : ℝ) < flag (p x)} := by
      ext x
      by_cases h : p x <;> simp [E, flag, h]
    rw [he]
    exact measurableSet_lt measurable_const hm
  have he : (fun x => flag (p x)) = E.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases h : p x <;> simp [E, Set.indicator, flag, h]
  unfold Law.prob
  rw [Label.average]
  change (∫ x, flag (p x) ∂P) = P.real E
  rw [he, indicator_one_integral P E hE]

end DiscreteMeasures

section FiniteBayes

variable {X M : Type*} [Fintype X] [Fintype M]

/-- The ex ante message distribution of a stochastic experiment. -/
def messageLaw (P : Law X) (K : Kernel X M) : Law M where
  mass := messageMass P K
  nonneg := messageMass_nonneg P K
  total := by
    change (∑ m, P.avg (fun x => (K x).mass m)) = 1
    rw [← P.avg_sum (fun x m => (K x).mass m)]
    simp only [Law.total, Law.avg_const]

/-- Bayes' rule at positive-probability messages, with the prior used as a
version on null messages. -/
def posteriorLaw (P : Law X) (K : Kernel X M) (m : M) : Law X :=
  if h : 0 < (messageLaw P K).mass m then
    { mass := fun x => P.mass x * (K x).mass m / (messageLaw P K).mass m
      nonneg := fun x => div_nonneg (mul_nonneg (P.nonneg x) ((K x).nonneg m)) h.le
      total := by
        rw [← Finset.sum_div]
        exact div_self h.ne' }
  else P

theorem posterior_bayes (P : Law X) (K : Kernel X M) (m : M) (x : X) :
    (messageLaw P K).mass m * (posteriorLaw P K m).mass x =
      P.mass x * (K x).mass m := by
  by_cases hp : 0 < (messageLaw P K).mass m
  · unfold posteriorLaw
    rw [dif_pos hp]
    change (messageLaw P K).mass m *
      (P.mass x * (K x).mass m / (messageLaw P K).mass m) = _
    rw [mul_comm]
    exact div_mul_cancel₀ _ hp.ne'
  · have hz := le_antisymm (le_of_not_gt hp) ((messageLaw P K).nonneg m)
    have hle : P.mass x * (K x).mass m ≤ (messageLaw P K).mass m :=
      Finset.single_le_sum (f := fun z => P.mass z * (K z).mass m)
        (fun z _ => mul_nonneg (P.nonneg z) ((K z).nonneg m)) (Finset.mem_univ x)
    rw [hz, zero_mul]
    exact le_antisymm (mul_nonneg (P.nonneg x) ((K x).nonneg m)) (hle.trans hz.le)

theorem posterior_mean (P : Law X) (K : Kernel X M) (x : X) :
    (messageLaw P K).avg (fun m => (posteriorLaw P K m).mass x) = P.mass x := by
  unfold Law.avg
  simp only [posterior_bayes, ← Finset.mul_sum, (K x).total, mul_one]

theorem posterior_numerator (P : Law X) (K : Kernel X M) (f : X → ℝ) (m : M) :
    payoffWeight P K f m = (messageLaw P K).mass m * (posteriorLaw P K m).avg f := by
  unfold payoffWeight Law.avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [← mul_assoc, ← mul_assoc, posterior_bayes]

variable [MeasurableSpace X] [MeasurableSingletonClass X]
variable [MeasurableSpace M] [MeasurableSingletonClass M]

/-- Bayes' identity on every measurable message event, not only individual
positive-probability atoms. -/
theorem finite_bayes_event (P : Law X) (K : Kernel X M) (f : X → ℝ)
    (E : Set M) (hE : MeasurableSet E) :
    (∫ x, (K x).asMeasure.real E * f x ∂P.asMeasure) =
      ∫ m in E, (posteriorLaw P K m).avg f ∂(messageLaw P K).asMeasure := by
  rw [← real_integral_indicator hE, Law.asMeasure_integral, Law.asMeasure_integral]
  have he (x : X) : (K x).asMeasure.real E * f x =
      ∑ m, ((K x).mass m * flag (m ∈ E)) * f x := by
    rw [(K x).asMeasure_real hE, Law.prob, Law.avg, Finset.sum_mul]
  simp only [he]
  rw [Law.avg_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  by_cases hm : m ∈ E
  · rw [Set.indicator_of_mem hm]
    simp only [flag_yes hm, mul_one]
    exact posterior_numerator P K f m
  · simp [Set.indicator, hm, flag, Law.avg_const]

/-- Finite-message policies are genuine joint experiments in the measurable
model with exactly their original realized payoff. -/
def finiteExperiment (P : Law X) (K : Kernel X M) (f : X → ℝ) :
    JointExperiment P.asMeasure f M where
  signal x := (K x).asMeasure
  probability _ := inferInstance
  likelihood E _ := (atomLabel X).measurable (fun x => (K x).asMeasure.real E)
  marginal := (messageLaw P K).asMeasure
  marginal_probability := inferInstance
  marginal_law := by
    intro E hE
    have h := finite_bayes_event P K (fun _ => 1) E hE
    simpa only [Law.avg_const, real_setIntegral_const, mul_one] using h.symm
  posterior m := (posteriorLaw P K m).avg f
  posterior_measurable := (atomLabel M).measurable (fun m => (posteriorLaw P K m).avg f)
  posterior_integrable := ((atomLabel M).linear (messageLaw P K).asMeasure
    (fun m => (posteriorLaw P K m).avg f)).1
  bayes := finite_bayes_event P K f

theorem finiteExperiment_hit (P : Law X) (K : Kernel X M) (f : X → ℝ) (weak : Bool) :
    (finiteExperiment P K f).hit weak = success P K f weak := by
  let u : M → ℝ := fun m => (posteriorLaw P K m).avg f
  have hu : Measurable u := (atomLabel M).measurable u
  change (messageLaw P K).asMeasure.real (acceptanceRegion weak u) = _
  rw [Law.asMeasure_real _ (measurable_acceptanceRegion weak hu)]
  unfold Law.prob Law.avg success
  refine Finset.sum_congr rfl ?_
  intro m _
  change (messageLaw P K).mass m * flag (willing weak (u m)) =
    (messageLaw P K).mass m * flag (willing weak (payoffWeight P K f m))
  rcases ((messageLaw P K).nonneg m).eq_or_lt with hz | hp
  · simp only [← hz, zero_mul]
  · rw [posterior_numerator, willing_scale weak hp]

end FiniteBayes

section FiniteJointBridge

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- An arbitrary measurable joint experiment on a finite state space cannot
exceed the finite-message benchmark. -/
theorem general_joint_le_finite {M : Type*} [MeasurableSpace M]
    (P : Law X) (f : X → ℝ) (weak : Bool) (K : JointExperiment P.asMeasure f M) :
    K.hit weak ≤ finiteJointSup P f weak := by
  obtain ⟨g, hg, he⟩ := K.certificate weak
  have hc : Certificate P f g weak := by
    refine ⟨hg.lower, hg.upper, ?_, ?_⟩
    · have h := hg.obedient
      rw [Law.asMeasure_integral] at h
      exact h
    · intro hw hp
      have h := hg.strict_obedience hw
      rw [Law.asMeasure_integral, Law.asMeasure_integral] at h
      exact h hp
  rw [Law.asMeasure_integral] at he
  rw [← he]
  exact hc.recommend_success.trans ((finiteJointSup_value P f weak).1 Bool hc.recommend)

/-- Equality of the two joint suprema on a discrete finite prior. In
particular arbitrary measurable joint message spaces confer no extra value. -/
theorem discrete_joint_sup (P : Law X) (f : X → ℝ) (weak : Bool) :
    sSup (jointReturns.{0} P.asMeasure f weak) = finiteJointSup P f weak := by
  have hmem (M : Type) [Fintype M] (K : Kernel X M) :
      success P K f weak ∈ jointReturns.{0} P.asMeasure f weak := by
    letI : MeasurableSpace M := ⊤
    letI : MeasurableSingletonClass M := ⟨fun _ => trivial⟩
    refine ⟨M, (⊤ : MeasurableSpace M), ?_⟩
    exact ⟨finiteExperiment P K f, finiteExperiment_hit P K f weak⟩
  have hne : (jointReturns.{0} P.asMeasure f weak).Nonempty :=
    ⟨_, hmem Bool (fun _ => reveal Bool true)⟩
  apply le_antisymm
  · apply csSup_le hne
    intro r hr
    obtain ⟨M, m, hM⟩ := hr
    letI : MeasurableSpace M := m
    obtain ⟨K, rfl⟩ := hM
    exact general_joint_le_finite P f weak K
  · apply (finiteJointSup_value P f weak).2
    intro M _ K
    exact le_csSup (jointReturns_bounded _ _ _) (hmem M K)

end FiniteJointBridge

section TwoKernels

variable {X Y M N : Type*} [Fintype X] [Fintype Y] [Fintype M] [Fintype N]

/-- Independent randomization by two local experiments. -/
def pairPolicy (K : Kernel X M) (L : Kernel Y N) : Kernel (X × Y) (M × N) :=
  fun p => (K p.1).pair (L p.2)

/-- The posterior of the pair factors into the two local Bayes posteriors.
The identity of unnormalized numerators holds also on null profiles. -/
theorem pair_policy_numerator (P : Law X) (Q : Law Y) (K : Kernel X M) (L : Kernel Y N)
    (f : X × Y → ℝ) (m : M × N) :
    payoffWeight (P.pair Q) (pairPolicy K L) f m =
      ((messageLaw P K).pair (messageLaw Q L)).mass m *
        ((posteriorLaw P K m.1).pair (posteriorLaw Q L m.2)).avg f := by
  let R := messageLaw P K
  let S := messageLaw Q L
  let a := posteriorLaw P K m.1
  let b := posteriorLaw Q L m.2
  have hpoint (x : X × Y) : (P.pair Q).mass x * (pairPolicy K L x).mass m =
      (R.pair S).mass m * (a.pair b).mass x := by
    change P.mass x.1 * Q.mass x.2 * ((K x.1).mass m.1 * (L x.2).mass m.2) =
      R.mass m.1 * S.mass m.2 * (a.mass x.1 * b.mass x.2)
    have h₁ : R.mass m.1 * a.mass x.1 = P.mass x.1 * (K x.1).mass m.1 :=
      posterior_bayes P K m.1 x.1
    have h₂ : S.mass m.2 * b.mass x.2 = Q.mass x.2 * (L x.2).mass m.2 :=
      posterior_bayes Q L m.2 x.2
    calc
      _ = (P.mass x.1 * (K x.1).mass m.1) * (Q.mass x.2 * (L x.2).mass m.2) := by ring
      _ = _ := by rw [← h₁, ← h₂]; ring
  change payoffWeight (P.pair Q) (pairPolicy K L) f m =
    (R.pair S).mass m * (a.pair b).avg f
  unfold payoffWeight Law.avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [← mul_assoc, hpoint, mul_assoc]

theorem pair_policy_success (P : Law X) (Q : Law Y) (K : Kernel X M) (L : Kernel Y N)
    (f : X × Y → ℝ) (weak : Bool) :
    success (P.pair Q) (pairPolicy K L) f weak =
      ((messageLaw P K).pair (messageLaw Q L)).prob (fun m =>
        willing weak (((posteriorLaw P K m.1).pair (posteriorLaw Q L m.2)).avg f)) := by
  let R := (messageLaw P K).pair (messageLaw Q L)
  have hm (m : M × N) : messageMass (P.pair Q) (pairPolicy K L) m = R.mass m := by
    simpa only [payoffWeight, messageMass, mul_one, Law.avg_const] using
      pair_policy_numerator P Q K L (fun _ => 1) m
  unfold success Law.prob Law.avg
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [hm m, accepted, pair_policy_numerator]
  rcases (R.nonneg m).eq_or_lt with hz | hp
  · change R.mass m * _ = R.mass m * _
    rw [← hz, zero_mul, zero_mul]
  · rw [willing_scale weak hp]
    rfl

end TwoKernels

namespace Crossing

section KernelBounds

variable {I M N : Type*} [Fintype I] [Fintype M] [Fintype N]

theorem finite_posterior_means [MeasurableSpace M] [MeasurableSingletonClass M]
    (P : Law I) (K : Kernel I M) {r : ℝ} (hu : ∀ i, P.mass i = r) :
    PosteriorMeans (messageLaw P K).asMeasure (posteriorLaw P K) r := by
  constructor
  · intro i
    exact (atomLabel M).measurable (fun m => (posteriorLaw P K m).mass i)
  · intro i
    rw [Law.asMeasure_integral, posterior_mean, hu]

theorem atomLabel_pair_law [MeasurableSpace M] [MeasurableSpace N]
    [MeasurableSingletonClass M] [MeasurableSingletonClass N]
    (P : Law M) (Q : Law N) :
    (atomLabel (M × N)).law (P.asMeasure.prod Q.asMeasure) = P.pair Q := by
  apply Law.mass_ext
  intro p
  have he : ({p} : Set (M × N)) = ({p.1} : Set M) ×ˢ ({p.2} : Set N) := by
    ext z
    simp [Prod.ext_iff]
  change (P.asMeasure.prod Q.asMeasure).real {p} = P.mass p.1 * Q.mass p.2
  rw [he, real_rectangle, Law.asMeasure_singleton, Law.asMeasure_singleton]

/-- An explicit bound for arbitrary finite local stochastic kernels,
including kernels with zero columns or zero entries. -/
theorem finite_product_bound [LinearOrder I] (P : Law I)
    (K : Kernel I M) (L : Kernel I N) {r B c s : ℝ} (hu : ∀ i, P.mass i = r)
    (hr : 0 < r) (hB : 0 ≤ B) (hc : 0 < c) (hlarge : 1 < B * (r / 4) ^ 2)
    (hs : 0 < s) (hsq : s ^ 2 ≤ r) (weak : Bool) :
    success (P.pair P) (pairPolicy K L) (fun p => c * table r B p) weak ≤
      2 * (r / s) := by
  letI : MeasurableSpace M := ⊤
  letI : MeasurableSingletonClass M := ⟨fun _ => trivial⟩
  letI : MeasurableSpace N := ⊤
  letI : MeasurableSingletonClass N := ⟨fun _ => trivial⟩
  let R := messageLaw P K
  let S := messageLaw P L
  have hb := product_posterior_bound R.asMeasure S.asMeasure (posteriorLaw P K)
    (posteriorLaw P L) (finite_posterior_means P K hu) (finite_posterior_means P L hu)
    hr hB hc hlarge hs hsq weak
  refine le_trans ?_ hb
  apply le_of_eq
  rw [pair_policy_success]
  let p : M × N → Prop := fun m => willing weak
    (((posteriorLaw P K m.1).pair (posteriorLaw P L m.2)).avg (fun z => c * table r B z))
  change (R.pair S).prob p = (R.asMeasure.prod S.asMeasure).real {m | p m}
  rw [← atomLabel_pair_law R S]
  exact atomLabel_prob _ p

end KernelBounds

section NegativeFamily

universe v w

/-- The two-source instance records both the finite-kernel and the
measurable-posterior statements. Its fixed cutoff is built into `bundlePayoff`. -/
structure BundleFailure {I : Type} [Fintype I] (P : Law I) (r : ℝ)
    (V : Set (I ⊕ I) → ℝ) (ε : ℝ) : Prop where
  increasing : Monotone V
  diminishing : LatticeDiminishing V
  bounded : ∀ S, 0 ≤ V S ∧ V S ≤ 1
  uniform : ∀ i, P.mass i = r
  joint : ∀ weak, finiteJointSup (P.pair P) (bundlePayoff V) weak = 1 / 2
  attained : ∃ K : Kernel (I × I) Bool,
    success (P.pair P) K (bundlePayoff V) true = 1 / 2
  measuredJoint : ∀ [MeasurableSpace (I × I)] [MeasurableSingletonClass (I × I)]
    (weak : Bool), sSup (jointReturns.{0} (P.pair P).asMeasure (bundlePayoff V) weak) = 1 / 2
  kernels : ∀ (M : Type v) (N : Type w) [Fintype M] [Fintype N]
    (K : Kernel I M) (L : Kernel I N) (weak : Bool),
    success (P.pair P) (pairPolicy K L) (bundlePayoff V) weak < ε
  posteriors : ∀ (M : Type v) (N : Type w) [MeasurableSpace M] [MeasurableSpace N]
    (R : Measure M) (S : Measure N) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (a : M → Law I) (b : N → Law I), PosteriorMeans R a r → PosteriorMeans S b r →
    ∀ weak, productReturn R S a b (bundlePayoff V) weak < ε

/-- For each target probability there are two independent uniform sources
of incomparable bundles, a bounded monotone submodular valuation, and joint
value one half under either tie rule, with product success below the target. -/
theorem bundle_failure {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (hn : 0 < n) (V : Set (Fin n ⊕ Fin n) → ℝ),
      4 < n ∧ BundleFailure.{v,w} (uniformGrid n hn) (1 / (n : ℝ)) V ε := by
  obtain ⟨n, hn4, s, hs, hsq, hsmall⟩ := small_square hε
  have hn : 0 < n := (show 0 < 4 from by decide).trans hn4
  have hn1 : 1 < n := (show 1 < 4 from by decide).trans hn4
  let P := uniformGrid n hn
  let r := 1 / (n : ℝ)
  let B := (n : ℝ) ^ 4
  have hu (i : Fin n) : P.mass i = r := rfl
  obtain ⟨hr, hr1, hB, hlarge⟩ := uniform_parameters hn4
  have hB0 : 0 ≤ B := by unfold B; linarith only [hB]
  have hp : ∃ p : Fin n × Fin n, p.2 < p.1 := by
    refine ⟨(⟨1, hn1⟩, ⟨0, hn⟩), ?_⟩
    exact Nat.zero_lt_one
  obtain ⟨V, c, hc, hm, hsub, hval, he⟩ := lattice_realization hr hr1 hB hp
  have hj (weak : Bool) : finiteJointSup (P.pair P) (bundlePayoff V) weak = 1 / 2 := by
    rw [he]
    exact joint_exact P hu hr hr1 hB0 hc weak
  refine ⟨n, hn, V, hn4, hm, hsub, hval, hu, hj, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact joint_weak_attained P hu hr hr1 hB0 hc
  · intro _ _ weak
    rw [discrete_joint_sup]
    exact hj weak
  · intro M N _ _ K L weak
    rw [he]
    exact (finite_product_bound P K L hu hr hB0 hc hlarge hs hsq.le weak).trans_lt hsmall
  · intro M N _ _ R S _ _ a b ha hb weak
    rw [he]
    exact (product_posterior_bound R S a b ha hb hr hB0 hc hlarge hs hsq.le weak).trans_lt hsmall

end NegativeFamily
end Crossing
end Persuasion
end



noncomputable section
open Classical MeasureTheory Filter
open scoped BigOperators

namespace Persuasion
namespace Signal

section Integration

variable {X J : Type*} [MeasurableSpace X]

/-- Finite linearity with integrability recorded for use under restrictions. -/
theorem sum_integrals (P : Measure X) (s : Finset J) (g : J → X → ℝ)
    (hg : ∀ j, Integrable (g j) P) :
    Integrable (fun x => ∑ j ∈ s, g j x) P ∧
      (∫ x, ∑ j ∈ s, g j x ∂P) = ∑ j ∈ s, ∫ x, g j x ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hg i).add ih.1, ?_⟩
    rw [integral_add (hg i) ih.1, ih.2]

theorem measurable_sum (s : Finset J) (g : J → X → ℝ)
    (hg : ∀ j, Measurable (g j)) : Measurable (fun x => ∑ j ∈ s, g j x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i).add ih

/-- Comparison on every event determines the ordering almost everywhere. -/
theorem ae_le_from_events (P : Measure X) {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hi : Integrable f P) (hj : Integrable g P)
    (h : ∀ E : Set X, MeasurableSet E → (∫ x in E, f x ∂P) ≤ ∫ x in E, g x ∂P) :
    f ≤ᵐ[P] g := by
  let E := {x | g x < f x}
  have hE : MeasurableSet E := measurableSet_lt hg hf
  let u := E.indicator (fun x => f x - g x)
  have hu : Integrable u P := real_integrable_indicator (hi.sub hj) hE
  have hn (x : X) : 0 ≤ u x := by
    by_cases hx : x ∈ E
    · unfold u
      rw [Set.indicator_of_mem hx]
      exact sub_nonneg.mpr (show g x < f x from hx).le
    · simp [u, Set.indicator, hx]
  have hz : (∫ x, u x ∂P) = 0 := by
    apply le_antisymm _ (integral_nonneg hn)
    unfold u
    rw [real_integral_indicator hE, integral_sub
      (hi.mono_measure Measure.restrict_le_self) (hj.mono_measure Measure.restrict_le_self)]
    exact sub_nonpos.mpr (h E hE)
  have ha := (integral_eq_zero_iff_of_nonneg hn hu).mp hz
  refine Filter.Eventually.mono ha ?_
  intro x hx
  change u x = 0 at hx
  by_contra hne
  have hmem : x ∈ E := lt_of_not_ge hne
  unfold u at hx
  rw [Set.indicator_of_mem hmem] at hx
  exact (ne_of_gt (sub_pos.mpr (show g x < f x from hmem))) hx

theorem ae_eq_from_events (P : Measure X) {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hi : Integrable f P) (hj : Integrable g P)
    (h : ∀ E : Set X, MeasurableSet E → (∫ x in E, f x ∂P) = ∫ x in E, g x ∂P) :
    f =ᵐ[P] g := by
  have h₁ := ae_le_from_events P hf hg hi hj (fun E hE => (h E hE).le)
  have h₂ := ae_le_from_events P hg hf hj hi (fun E hE => (h E hE).ge)
  exact (h₁.and h₂).mono (fun _ hx => le_antisymm hx.1 hx.2)

end Integration

section Density

variable {M N : Type*} [MeasurableSpace M] [MeasurableSpace N]

/-- A state-specific posterior mass changes the ex ante message distribution
into the state-conditional signal law multiplied by the prior state mass. -/
def Change (R K : Measure M) (p : ℝ) (a : M → ℝ) : Prop :=
  ∀ u : M → ENNReal, Measurable u →
    (∫⁻ m, ENNReal.ofReal (a m) * u m ∂R) =
      ENNReal.ofReal p * ∫⁻ m, u m ∂K

/-- Radon–Nikodym derivatives supply the local likelihood ratios. -/
theorem change_rnDeriv (R K : Measure M) [IsProbabilityMeasure R]
    [IsProbabilityMeasure K] {p : ℝ} (hp : 0 ≤ p) (hac : K ≪ R) :
    Change R K p (fun m => p * (K.rnDeriv R m).toReal) := by
  intro u hu
  have hm : Measurable (K.rnDeriv R) := Measure.measurable_rnDeriv K R
  have hfin : ∀ᵐ m ∂R, K.rnDeriv R m < ⊤ := Measure.rnDeriv_lt_top K R
  have he : R.withDensity (K.rnDeriv R) = K := by
    have hd : K = K.singularPart R + R.withDensity (K.rnDeriv R) := by
      first
      | exact Measure.haveLebesgueDecomposition_add K R
      | exact (Measure.singularPart_add_rnDeriv K R).symm
    have hs : Measure.MutuallySingular (K.singularPart R) R := by
      first
      | exact Measure.mutuallySingular_singularPart K R
      | exact Measure.singularPart_mutuallySingular K R
    obtain ⟨E, _, hzero, hcomp⟩ := hs
    have hnull : K Eᶜ = 0 := hac hcomp
    rw [hd, Measure.add_apply] at hnull
    have hsc : K.singularPart R Eᶜ = 0 := by
      apply le_antisymm _ bot_le
      exact (le_add_of_nonneg_right (show 0 ≤ R.withDensity (K.rnDeriv R) Eᶜ from bot_le)).trans hnull.le
    have hz : K.singularPart R = 0 := by
      apply Measure.ext
      intro S _
      change K.singularPart R S = 0
      refine measure_mono_null ?_ (measure_union_null hzero hsc)
      intro x _
      exact Classical.em (x ∈ E)
    rw [hz, zero_add] at hd
    exact hd.symm
  have htest : (∫⁻ m, K.rnDeriv R m * u m ∂R) = ∫⁻ m, u m ∂K := by
    calc
      _ = ∫⁻ m, u m ∂(R.withDensity (K.rnDeriv R)) := by
        symm
        apply lintegral_withDensity_eq_lintegral_mul <;> first | exact hm | exact hu
      _ = _ := by rw [he]
  calc
    _ = ∫⁻ m, ENNReal.ofReal p * (K.rnDeriv R m * u m) ∂R := by
      apply lintegral_congr_ae
      refine Filter.Eventually.mono hfin ?_
      intro m hm'
      change ENNReal.ofReal (p * (K.rnDeriv R m).toReal) * u m =
        ENNReal.ofReal p * (K.rnDeriv R m * u m)
      rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal hm'.ne, mul_assoc]
    _ = _ := by
      have hmu : Measurable (fun m => K.rnDeriv R m * u m) := hm.mul hu
      rw [lintegral_const_mul _ hmu, htest]

/-- The change-of-measure identity on message events in real payoff units. -/
theorem Change.event {R K : Measure M} {p : ℝ} {a : M → ℝ}
    (h : Change R K p a) (hp : 0 ≤ p) (ha : ∀ m, 0 ≤ a m) (hm : Measurable a)
    (E : Set M) (hE : MeasurableSet E) :
    (∫ m in E, a m ∂R) = p * K.real E := by
  let u := E.indicator (fun _ => (1 : ENNReal))
  have hu : Measurable u := measurable_const.indicator hE
  have ht := h u hu
  have he : (fun m => ENNReal.ofReal (a m) * u m) =
      E.indicator (fun m => ENNReal.ofReal (a m)) := by
    funext m
    by_cases hx : m ∈ E <;> simp [u, Set.indicator, hx]
  rw [he, lintegral_indicator hE] at ht
  unfold u at ht
  rw [lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ, one_mul] at ht
  unfold Measure.real
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall ha)
    hm.aestronglyMeasurable, ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp]

/-- Independent local likelihoods give the change-of-measure formula for
the full message pair. The test may depend on both messages. -/
theorem Change.pair {R K : Measure M} {S L : Measure N}
    [IsProbabilityMeasure R] [IsProbabilityMeasure K]
    [IsProbabilityMeasure S] [IsProbabilityMeasure L]
    {p q : ℝ} {a : M → ℝ} {b : N → ℝ}
    (hA : Change R K p a) (hB : Change S L q b)
    (hp : 0 ≤ p) (ha : ∀ m, 0 ≤ a m) (hma : Measurable a) (hmb : Measurable b) :
    Change (R.prod S) (K.prod L) (p * q) (fun z => a z.1 * b z.2) := by
  intro u hu
  let F : M × N → ENNReal := fun z => ENNReal.ofReal (a z.1 * b z.2) * u z
  have hF : Measurable F :=
    ((hma.comp measurable_fst).mul (hmb.comp measurable_snd)).ennreal_ofReal.mul hu
  let v : M → ENNReal := fun m => ∫⁻ n, u (m, n) ∂L
  have hv : Measurable v := hu.lintegral_prod_right'
  have hrow (m : M) : (∫⁻ n, F (m, n) ∂S) =
      ENNReal.ofReal q * (ENNReal.ofReal (a m) * v m) := by
    have hm : Measurable (fun n => u (m, n)) :=
      hu.comp (measurable_const.prodMk measurable_id)
    calc
      _ = ∫⁻ n, ENNReal.ofReal (a m) *
          (ENNReal.ofReal (b n) * u (m, n)) ∂S := by
        apply lintegral_congr_ae
        refine Filter.Eventually.of_forall ?_
        intro n
        change ENNReal.ofReal (a m * b n) * u (m, n) = _
        rw [ENNReal.ofReal_mul (ha m), mul_assoc]
      _ = _ := by
        have hbu : Measurable (fun n => ENNReal.ofReal (b n) * u (m, n)) :=
          hmb.ennreal_ofReal.mul hm
        rw [lintegral_const_mul _ hbu, hB (fun n => u (m, n)) hm]
        exact mul_left_comm _ _ _
  change (∫⁻ z, F z ∂(R.prod S)) = _
  rw [lintegral_prod F hF.aemeasurable, lintegral_prod u hu.aemeasurable]
  simp only [hrow]
  have hav : Measurable (fun m => ENNReal.ofReal (a m) * v m) :=
    hma.ennreal_ofReal.mul hv
  rw [lintegral_const_mul _ hav, hA v hv, ENNReal.ofReal_mul hp]
  unfold v
  ac_rfl

end Density

section LocalKernels

variable {I M : Type*} [Fintype I] [MeasurableSpace M]

/-- A finite prior mixed with arbitrary state-conditional message laws. -/
def mixture (P : Law I) (K : I → Measure M) : Measure M :=
  Measure.sum (fun i => ENNReal.ofReal (P.mass i) • K i)

theorem mixture_apply (P : Law I) (K : I → Measure M) {E : Set M}
    (hE : MeasurableSet E) :
    mixture P K E = ∑ i, ENNReal.ofReal (P.mass i) * K i E := by
  rw [mixture, Measure.sum_apply _ hE, tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul]

variable (P : Law I) (K : I → Measure M) [∀ i, IsProbabilityMeasure (K i)]

theorem mixture_ofReal {E : Set M} (hE : MeasurableSet E) :
    mixture P K E = ENNReal.ofReal (P.avg (fun i => (K i).real E)) := by
  have hn (i : I) : 0 ≤ P.mass i * (K i).real E :=
    mul_nonneg (P.nonneg i) ENNReal.toReal_nonneg
  rw [mixture_apply P K hE, Law.avg, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => hn i)]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold Measure.real
  rw [ENNReal.ofReal_mul (P.nonneg i), ENNReal.ofReal_toReal (measure_ne_top _ _)]

instance mixture_probability : IsProbabilityMeasure (mixture P K) where
  measure_univ := by
    rw [mixture_ofReal P K MeasurableSet.univ]
    simp [Measure.real, Law.avg_const]

theorem mixture_real {E : Set M} (hE : MeasurableSet E) :
    (mixture P K).real E = P.avg (fun i => (K i).real E) := by
  rw [Measure.real, mixture_ofReal P K hE]
  have hn : 0 ≤ P.avg (fun i => (K i).real E) :=
    P.avg_nonneg (fun _ => ENNReal.toReal_nonneg)
  exact ENNReal.toReal_ofReal hn

/-- A signal conditional on a positive prior atom is dominated by the
unconditional message law, including on nonmeasurable null sets. -/
theorem dominated (i : I) (hi : 0 < P.mass i) : K i ≪ mixture P K := by
  intro E hE
  let T := toMeasurable (mixture P K) E
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hz : mixture P K T = 0 := by
    unfold T
    rw [measure_toMeasurable, hE]
  rw [mixture_apply P K hT] at hz
  have hle := Finset.single_le_sum (f := fun j => ENNReal.ofReal (P.mass j) * K j T)
    (fun j _ => bot_le) (Finset.mem_univ i)
  rw [hz] at hle
  have he := le_antisymm hle (show 0 ≤ ENNReal.ofReal (P.mass i) * K i T from bot_le)
  have hn : ENNReal.ofReal (P.mass i) ≠ 0 := (ENNReal.ofReal_pos.mpr hi).ne'
  exact measure_mono_null (subset_toMeasurable _ E) ((mul_eq_zero.mp he).resolve_left hn)

/-- A posterior law records the full Bayes identity, stronger than the
unconditional mean restrictions used by the crossing estimate. -/
structure Bayes (P : Law I) (K : I → Measure M) (R : Measure M) (a : M → Law I) : Prop where
  measurable : ∀ i, Measurable (fun m => (a m).mass i)
  test : ∀ i, Change R (K i) (P.mass i) (fun m => (a m).mass i)

/-- Construct local posterior vectors from the actual kernels. Zero prior
atoms carry zero weight. On the common exceptional null set use the prior. -/
theorem exists_bayes : ∃ a : M → Law I, Bayes P K (mixture P K) a := by
  let R := mixture P K
  let w : I → M → ℝ := fun i m => P.mass i * ((K i).rnDeriv R m).toReal
  have hm (i : I) : Measurable (w i) :=
    measurable_const.mul (Measure.measurable_rnDeriv (K i) R).ennreal_toReal
  have hn (i : I) (m : M) : 0 ≤ w i m :=
    mul_nonneg (P.nonneg i) ENNReal.toReal_nonneg
  have ht (i : I) : Change R (K i) (P.mass i) (w i) := by
    rcases (P.nonneg i).eq_or_lt with hz | hp
    · intro u hu
      simp [w, ← hz]
    · exact change_rnDeriv R (K i) hp.le (dominated P K i hp)
  have he (i : I) (E : Set M) (hE : MeasurableSet E) :
      (∫ m in E, w i m ∂R) = P.mass i * (K i).real E :=
    (ht i).event (P.nonneg i) (hn i) (hm i) E hE
  have hi (i : I) : Integrable (w i) R := by
    rcases (P.nonneg i).eq_or_lt with hz | hp
    · simp [w, ← hz]
    · by_contra h
      have hval := he i Set.univ MeasurableSet.univ
      have hu : (K i).real Set.univ = 1 := by simp [Measure.real]
      rw [Measure.restrict_univ, integral_undef h, hu, mul_one] at hval
      exact hp.ne hval
  let total : M → ℝ := fun m => ∑ i, w i m
  have htm : Measurable total := measurable_sum Finset.univ w hm
  have hti : Integrable total R := (sum_integrals R Finset.univ w hi).1
  have hnorm : total =ᵐ[R] (fun _ => (1 : ℝ)) := by
    apply ae_eq_from_events R htm measurable_const hti (integrable_const _)
    intro E hE
    have hsum := (sum_integrals (R.restrict E) Finset.univ w
      (fun i => (hi i).mono_measure Measure.restrict_le_self)).2
    unfold total
    rw [hsum, real_setIntegral_const, mul_one]
    have hreal : R.real E = P.avg (fun i => (K i).real E) := mixture_real P K hE
    rw [hreal, Law.avg]
    exact Finset.sum_congr rfl (fun i _ => he i E hE)
  let E : Set M := {m | total m = 1}
  have hE : MeasurableSet E := (measurableSet_singleton (1 : ℝ)).preimage htm
  let a : M → Law I := fun m => if h : total m = 1 then
    { mass := fun i => w i m
      nonneg := fun i => hn i m
      total := h }
    else P
  have hmass (i : I) (m : M) : (a m).mass i = if m ∈ E then w i m else P.mass i := by
    by_cases h : total m = 1 <;> simp [a, E, h]
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hfun : (fun m => (a m).mass i) = (fun m => if m ∈ E then w i m else P.mass i) :=
      funext (hmass i)
    rw [hfun]
    exact Measurable.ite hE (hm i) measurable_const
  · intro i u hu
    refine Eq.trans ?_ (ht i u hu)
    apply lintegral_congr_ae
    refine Filter.Eventually.mono hnorm ?_
    intro m h
    have hmem : m ∈ E := h
    change ENNReal.ofReal ((a m).mass i) * u m = ENNReal.ofReal (w i m) * u m
    rw [hmass i m, if_pos hmem]

end LocalKernels

section PosteriorIdentities

variable {I J M N : Type*} [Fintype I] [Fintype J]
variable [MeasurableSpace M] [MeasurableSpace N]
variable {P : Law I} {Q : Law J} {K : I → Measure M} {L : J → Measure N}
variable {R : Measure M} {S : Measure N} {a : M → Law I} {b : N → Law J}

namespace Bayes

theorem atom_event (h : Bayes P K R a) (i : I) (E : Set M) (hE : MeasurableSet E) :
    (∫ m in E, (a m).mass i ∂R) = P.mass i * (K i).real E :=
  (h.test i).event (P.nonneg i) (fun m => (a m).nonneg i) (h.measurable i) E hE

theorem atom_integrable [IsProbabilityMeasure R] (h : Bayes P K R a) (i : I) :
    Integrable (fun m => (a m).mass i) R := by
  apply (integrable_const (1 : ℝ)).mono' (h.measurable i).aestronglyMeasurable
  refine Filter.Eventually.of_forall ?_
  intro m
  rw [Real.norm_eq_abs, abs_of_nonneg ((a m).nonneg i)]
  exact (a m).mass_le_one i

theorem means [∀ i, IsProbabilityMeasure (K i)] (h : Bayes P K R a)
    {r : ℝ} (hu : ∀ i, P.mass i = r) : Crossing.PosteriorMeans R a r := by
  refine ⟨h.measurable, ?_⟩
  intro i
  have he := h.atom_event i Set.univ MeasurableSet.univ
  simpa [Measure.real, hu] using he

/-- Independent randomization and the product prior imply the product
posterior identity for arbitrary measurable local message spaces. -/
theorem pair [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    [∀ i, IsProbabilityMeasure (K i)] [∀ j, IsProbabilityMeasure (L j)]
    (h : Bayes P K R a) (k : Bayes Q L S b) :
    Bayes (P.pair Q) (fun p => (K p.1).prod (L p.2)) (R.prod S)
      (fun m => (a m.1).pair (b m.2)) := by
  constructor
  · intro p
    exact ((h.measurable p.1).comp measurable_fst).mul
      ((k.measurable p.2).comp measurable_snd)
  · rintro ⟨i, j⟩
    change Change (R.prod S) ((K i).prod (L j)) (P.mass i * Q.mass j)
      (fun z : M × N => (a z.1).mass i * (b z.2).mass j)
    exact Change.pair (R := R) (K := K i) (S := S) (L := L j)
      (p := P.mass i) (q := Q.mass j)
      (a := fun m => (a m).mass i) (b := fun n => (b n).mass j)
      (h.test i) (k.test j) (P.nonneg i) (fun m => (a m).nonneg i)
      (h.measurable i) (k.measurable j)

/-- The conditional expectation of the actual payoff, tested against every
message event. This also proves measurability and integrability. -/
theorem payoff [IsProbabilityMeasure R] (h : Bayes P K R a) (f : I → ℝ) :
    Measurable (fun m => (a m).avg f) ∧ Integrable (fun m => (a m).avg f) R ∧
      ∀ E : Set M, MeasurableSet E →
        (∫ m in E, (a m).avg f ∂R) = P.avg (fun i => (K i).real E * f i) := by
  let g : I → M → ℝ := fun i m => (a m).mass i * f i
  have hm (i : I) : Measurable (g i) := (h.measurable i).mul measurable_const
  have hi (i : I) : Integrable (g i) R := (h.atom_integrable i).mul_const (f i)
  refine ⟨measurable_sum Finset.univ g hm, (sum_integrals R Finset.univ g hi).1, ?_⟩
  intro E hE
  change (∫ m in E, ∑ i, g i m ∂R) = _
  rw [(sum_integrals (R.restrict E) Finset.univ g
    (fun i => (hi i).mono_measure Measure.restrict_le_self)).2]
  unfold Law.avg
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold g
  rw [integral_mul_const, h.atom_event i E hE, mul_assoc]

theorem marginal [IsProbabilityMeasure R] (h : Bayes P K R a)
    (E : Set M) (hE : MeasurableSet E) : R.real E = P.avg (fun i => (K i).real E) := by
  have he := (h.payoff (fun _ => 1)).2.2 E hE
  simpa only [Law.avg_const, real_setIntegral_const, mul_one] using he

variable [MeasurableSpace I] [MeasurableSingletonClass I] [IsProbabilityMeasure R]

/-- The derived posterior and marginal form a genuine joint experiment. -/
def experiment [∀ i, IsProbabilityMeasure (K i)] (h : Bayes P K R a) (f : I → ℝ) :
    JointExperiment P.asMeasure f M where
  signal := K
  probability := fun _ => inferInstance
  likelihood E _ := (atomLabel I).measurable (fun i => (K i).real E)
  marginal := R
  marginal_probability := inferInstance
  marginal_law := by
    intro E hE
    rw [Law.asMeasure_integral]
    exact h.marginal E hE
  posterior := fun m => (a m).avg f
  posterior_measurable := (h.payoff f).1
  posterior_integrable := (h.payoff f).2.1
  bayes := by
    intro E hE
    rw [Law.asMeasure_integral]
    exact ((h.payoff f).2.2 E hE).symm

/-- Any other version of the receiver's posterior for these signals yields
the same acceptance probability, including at ties. -/
theorem hit_eq (h : Bayes P K R a) (f : I → ℝ) (weak : Bool)
    (T : JointExperiment P.asMeasure f M) (hT : T.signal = K) :
    T.hit weak = R.real {m | willing weak ((a m).avg f)} := by
  letI : IsProbabilityMeasure T.marginal := T.marginal_probability
  have hm : T.marginal = R := by
    apply Measure.ext
    intro E hE
    have he := T.marginal_law E hE
    rw [hT, Law.asMeasure_integral, ← h.marginal E hE] at he
    have hh := congrArg ENNReal.ofReal he
    unfold Measure.real at hh
    rw [ENNReal.ofReal_toReal (measure_ne_top T.marginal E),
      ENNReal.ofReal_toReal (measure_ne_top R E)] at hh
    exact hh
  have hi := T.posterior_integrable
  rw [hm] at hi
  have ha : T.posterior =ᵐ[R] (fun m => (a m).avg f) := by
    apply ae_eq_from_events R T.posterior_measurable (h.payoff f).1 hi (h.payoff f).2.1
    intro E hE
    have he := T.bayes E hE
    rw [hT, hm, Law.asMeasure_integral] at he
    exact he.symm.trans ((h.payoff f).2.2 E hE).symm
  have he : acceptanceRegion weak T.posterior =ᵐ[R]
      {m | willing weak ((a m).avg f)} := by
    refine Filter.Eventually.mono ha ?_
    intro m hval
    change willing weak (T.posterior m) ↔ willing weak ((a m).avg f)
    have hpoint : T.posterior m = (a m).avg f := hval
    rw [hpoint]
  unfold JointExperiment.hit
  rw [hm]
  unfold Measure.real
  rw [measure_congr he]

end Bayes
end PosteriorIdentities
end Signal

namespace Crossing

section ArbitrarySignals

universe v w
variable {I : Type} [Fintype I] [MeasurableSpace (I × I)]
    [MeasurableSingletonClass (I × I)]
variable {M : Type v} {N : Type w} [MeasurableSpace M] [MeasurableSpace N]

/-- The two-source counterexample against actual independent local kernels
on arbitrary measurable message spaces. Existence of a Bayes experiment is
proved as well as the bound for every choice of its posterior version. -/
theorem BundleFailure.signals {P : Law I} {r ε : ℝ} {V : Set (I ⊕ I) → ℝ}
    (h : BundleFailure.{v,w} P r V ε)
    (K : I → Measure M) (L : I → Measure N)
    [∀ i, IsProbabilityMeasure (K i)] [∀ i, IsProbabilityMeasure (L i)] :
    (∃ T : JointExperiment (P.pair P).asMeasure (bundlePayoff V) (M × N),
      T.signal = (fun p => (K p.1).prod (L p.2))) ∧
    ∀ T : JointExperiment (P.pair P).asMeasure (bundlePayoff V) (M × N),
      T.signal = (fun p => (K p.1).prod (L p.2)) → ∀ weak, T.hit weak < ε := by
  obtain ⟨a, ha⟩ := Signal.exists_bayes P K
  obtain ⟨b, hb⟩ := Signal.exists_bayes P L
  have hp := ha.pair hb
  constructor
  · refine ⟨hp.experiment (bundlePayoff V), rfl⟩
  · intro T hT weak
    rw [hp.hit_eq (bundlePayoff V) weak T hT]
    exact h.posteriors M N (Signal.mixture P K) (Signal.mixture P L) a b
      (ha.means h.uniform) (hb.means h.uniform) weak

end ArbitrarySignals
end Crossing
end Persuasion
end








noncomputable section
open Classical
open scoped BigOperators

namespace Persuasion
namespace Capped

section ProductPosteriors

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
variable {X Y N : Type*} [Fintype X] [Fintype Y] [Fintype N]

theorem avg_on_positive (P : Law X) {f g : X → ℝ}
    (h : ∀ x, 0 < P.mass x → f x ≤ g x) : P.avg f ≤ P.avg g := by
  unfold Law.avg
  refine Finset.sum_le_sum ?_
  intro x _
  rcases (P.nonneg x).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hp) hp.le

theorem message_prior (μ : ∀ i, Law (A i)) (K : ∀ i, Kernel (A i) (B i)) :
    messageLaw (prior μ) (productPolicy K) = prior (fun i => messageLaw (μ i) (K i)) :=
  Law.mass_ext (product_messageMass μ K)

/-- Factorization of the conditional state law at every positive profile. -/
theorem posterior_prior (μ : ∀ i, Law (A i)) (K : ∀ i, Kernel (A i) (B i))
    (m : ∀ i, B i) (hm : 0 < (messageLaw (prior μ) (productPolicy K)).mass m) :
    posteriorLaw (prior μ) (productPolicy K) m =
      prior (fun i => posteriorLaw (μ i) (K i) (m i)) := by
  apply Law.mass_ext
  intro x
  apply mul_left_cancel₀ hm.ne'
  rw [posterior_bayes, message_prior]
  change (∏ i, (μ i).mass (x i)) * (∏ i, (K i (x i)).mass (m i)) =
    (∏ i, (messageLaw (μ i) (K i)).mass (m i)) *
      (∏ i, (posteriorLaw (μ i) (K i) (m i)).mass (x i))
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => (posterior_bayes (μ i) (K i) (m i) (x i)).symm)

/-- A necessary condition on the first block of messages bounds success
regardless of the independent extra source's signal alphabet. -/
theorem product_with_extra_le (μ : ∀ i, Law (A i)) (Q : Law Y)
    (K : ∀ i, Kernel (A i) (B i)) (L : Kernel Y N)
    (f : (∀ i, A i) × Y → ℝ) (weak : Bool) (p : (∀ i, B i) → Prop)
    (hp : ∀ (m : ∀ i, B i) (n : N), willing weak
      (((prior (fun i => posteriorLaw (μ i) (K i) (m i))).pair
        (posteriorLaw Q L n)).avg f) → p m) :
    success ((prior μ).pair Q) (pairPolicy (productPolicy K) L) f weak ≤
      (prior (fun i => messageLaw (μ i) (K i))).prob p := by
  rw [pair_policy_success, ← message_prior μ K]
  unfold Law.prob
  rw [Law.pair_avg]
  apply avg_on_positive
  intro m hm
  change (messageLaw Q L).avg (fun n => flag (willing weak
    (((posteriorLaw (prior μ) (productPolicy K) m).pair (posteriorLaw Q L n)).avg f))) ≤
    flag (p m)
  rw [posterior_prior μ K m hm]
  refine le_trans ?_ ((messageLaw Q L).avg_const (flag (p m))).le
  apply Law.avg_mono
  intro n
  exact flag_mono (hp m n)

end ProductPosteriors

section TernaryLevels

/-- The ternary marginal is exactly uniform. -/
def die : Law (Fin 3) := uniformGrid 3 (by decide)

theorem die_mass (i : Fin 3) : die.mass i = 1 / 3 := by
  change 1 / ((3 : ℕ) : ℝ) = 1 / 3
  simp

def points (z : Fin 3) : ℝ := (z.val : ℝ)

theorem points_zero : points 0 = 0 := by
  change ((0 : ℕ) : ℝ) = 0
  simp

theorem points_one : points 1 = 1 := by
  change ((1 : ℕ) : ℝ) = 1
  simp

theorem points_two : points 2 = 2 := by
  change ((2 : ℕ) : ℝ) = 2
  simp

theorem points_mono : Monotone points := by
  intro i j hij
  exact Nat.cast_le.mpr (show i.val ≤ j.val from hij)

theorem points_bounds (z : Fin 3) : 0 ≤ points z ∧ points z ≤ 2 := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  rw [← points_two]
  exact points_mono ((show ∀ j : Fin 3, j ≤ 2 by decide) z)

theorem ternary_sum (g : Fin 3 → ℝ) : (∑ i, g i) = g 0 + (g 1 + g 2) := by
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.sum_singleton]

theorem ternary_total (a : Law (Fin 3)) : a.mass 0 + (a.mass 1 + a.mass 2) = 1 :=
  (ternary_sum a.mass).symm.trans a.total

/-- First level whose cumulative posterior mass exceeds the threshold.
At threshold zero this is the minimum of the posterior support. -/
def level (τ : ℝ) (a : Law (Fin 3)) : Fin 3 :=
  if τ < a.mass 0 then 0 else if τ < a.mass 0 + a.mass 1 then 1 else 2

theorem below_level (a : Law (Fin 3)) {τ : ℝ} (hτ : τ < 1) :
    τ < a.prob (fun z => z ≤ level τ a) := by
  by_cases h₀ : τ < a.mass 0
  · rw [level, if_pos h₀, Law.prob, Law.avg, ternary_sum]
    simpa only [flag_yes (le_refl (0 : Fin 3)),
      flag_no (show ¬(1 : Fin 3) ≤ 0 by decide),
      flag_no (show ¬(2 : Fin 3) ≤ 0 by decide), mul_one, mul_zero, add_zero] using h₀
  · rw [level, if_neg h₀]
    by_cases h₁ : τ < a.mass 0 + a.mass 1
    · rw [if_pos h₁, Law.prob, Law.avg, ternary_sum]
      simpa only [flag_yes (show (0 : Fin 3) ≤ 1 by decide),
        flag_yes (le_refl (1 : Fin 3)), flag_no (show ¬(2 : Fin 3) ≤ 1 by decide),
        mul_one, mul_zero, add_zero] using h₁
    · rw [if_neg h₁, Law.prob, Law.avg, ternary_sum,
        flag_yes (show (0 : Fin 3) ≤ 2 by decide),
        flag_yes (show (1 : Fin 3) ≤ 2 by decide), flag_yes (le_refl (2 : Fin 3)),
        mul_one, mul_one, mul_one, ternary_total]
      exact hτ

variable {M : Type*} [Fintype M]

/-- Once one of at most two labels has score zero, a bound on each
individual weighted score is also a bound on the entire expectation. -/
theorem two_label_average (P : Law M) (u : M → ℝ) (hc : Fintype.card M ≤ 2)
    (z : M) (hz : u z = 0) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ m, P.mass m * u m ≤ b) : P.avg u ≤ b := by
  have hsize : (Finset.univ.erase z).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    exact Nat.sub_le_sub_right hc 1
  have hreal : ((Finset.univ.erase z).card : ℝ) ≤ 1 := by
    simpa using (Nat.cast_le.mpr hsize : ((Finset.univ.erase z).card : ℝ) ≤ ((1 : ℕ) : ℝ))
  unfold Law.avg
  rw [← Finset.sum_erase_add Finset.univ (fun m => P.mass m * u m)
    (Finset.mem_univ z), hz, mul_zero, add_zero]
  refine le_trans (Finset.sum_le_sum (fun m _ => hp m)) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left hb hreal

/-- The posterior mean restriction and the two-label cap yield the
uniform bound `2 / (3 * (1 - τ))` on expected level. -/
theorem level_mean_le (P : Law M) (a : M → Law (Fin 3))
    (hc : Fintype.card M ≤ 2)
    (hmean : ∀ i, P.avg (fun m => (a m).mass i) = 1 / 3)
    {τ b : ℝ} (hτ : τ < 1 / 3) (hb : 2 / 3 ≤ (1 - τ) * b) :
    P.avg (fun m => points (level τ (a m))) ≤ b := by
  have hex : ∃ m, τ < (a m).mass 0 := by
    by_contra hn
    have hle : P.avg (fun m => (a m).mass 0) ≤ P.avg (fun _ => τ) :=
      P.avg_mono (fun m => le_of_not_gt (fun h => hn ⟨m, h⟩))
    rw [hmean 0, Law.avg_const] at hle
    exact (not_lt_of_ge hle) hτ
  obtain ⟨z, hz⟩ := hex
  have hatom (m : M) (i : Fin 3) : P.mass m * (a m).mass i ≤ 1 / 3 := by
    rw [← hmean i]
    exact Finset.single_le_sum (f := fun y => P.mass y * (a y).mass i)
      (fun y _ => mul_nonneg (P.nonneg y) ((a y).nonneg i)) (Finset.mem_univ m)
  apply le_of_mul_le_mul_left _ (show 0 < 1 - τ by linarith only [hτ])
  refine le_trans ?_ hb
  rw [← Law.avg_const_mul]
  refine two_label_average P _ hc z ?_ (by linarith) ?_
  · rw [level, if_pos hz, points_zero, mul_zero]
  · intro m
    by_cases h₀ : τ < (a m).mass 0
    · rw [level, if_pos h₀, points_zero, mul_zero, mul_zero]
      linarith
    · rw [level, if_neg h₀]
      by_cases h₁ : τ < (a m).mass 0 + (a m).mass 1
      · rw [if_pos h₁, points_one]
        have he : 1 - τ ≤ (a m).mass 1 + (a m).mass 2 := by
          linarith only [ternary_total (a m), le_of_not_gt h₀]
        linarith only [mul_le_mul_of_nonneg_left he (P.nonneg m), hatom m 1, hatom m 2]
      · rw [if_neg h₁, points_two]
        have he : 1 - τ ≤ (a m).mass 2 := by
          linarith only [ternary_total (a m), le_of_not_gt h₁]
        linarith only [mul_le_mul_of_nonneg_left he (P.nonneg m), hatom m 2]

theorem kernel_level_mean (K : Kernel (Fin 3) M) (hc : Fintype.card M ≤ 2)
    {τ b : ℝ} (hτ : τ < 1 / 3) (hb : 2 / 3 ≤ (1 - τ) * b) :
    (messageLaw die K).avg (fun m => points (level τ (posteriorLaw die K m))) ≤ b := by
  apply level_mean_le (messageLaw die K) (posteriorLaw die K) hc _ hτ hb
  intro i
  exact (posterior_mean die K i).trans (die_mass i)

end TernaryLevels

section Concentration

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {B : I → Type*} [∀ i, Fintype (B i)]

/-- A second-moment estimate for independent scores in `[0,2]`.
Keeping the number of coordinates as a multiplier includes the empty case. -/
theorem sum_deviation (P : ∀ i, Law (B i)) (u : ∀ i, B i → ℝ)
    {d : ℝ} (hd : 0 < d) (hu : ∀ i y, 0 ≤ u i y ∧ u i y ≤ 2)
    (hm : ∀ i, (P i).avg (u i) ≤ 1 - d) :
    d ^ 2 * (Fintype.card I : ℝ) *
      (prior P).prob (fun x => (Fintype.card I : ℝ) ≤ coordSum Finset.univ u x) ≤ 4 := by
  let n : ℝ := Fintype.card I
  let Z : ∀ i, B i → ℝ := fun i y => u i y - (P i).avg (u i)
  let E : (∀ i, B i) → Prop := fun x => n ≤ coordSum Finset.univ u x
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hcenter (i : I) : (P i).avg (Z i) = 0 := by
    unfold Z
    rw [Law.avg_sub, Law.avg_const, sub_self]
  have hvar (i : I) : (P i).moment (Z i) ≤ 4 := by
    change (P i).avg (fun y => (u i y - (P i).avg (u i)) ^ 2) ≤ 4
    rw [Law.centered_moment]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    refine le_trans ?_ ((P i).avg_const 4).le
    apply Law.avg_mono
    intro y
    have hh := mul_le_mul (hu i y).2 (hu i y).2 (hu i y).1 (by linarith)
    linarith only [hh]
  have hsecond : (prior P).moment (coordSum Finset.univ Z) ≤ n * 4 := by
    rw [(centered_cross_moment P Z hcenter Finset.univ).1]
    refine (Finset.sum_le_sum (fun i _ => hvar i)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmean : (∑ i, (P i).avg (u i)) ≤ n * (1 - d) := by
    refine (Finset.sum_le_sum (fun i _ => hm i)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpoint (x : ∀ i, B i) : (d * n) ^ 2 * flag (E x) ≤ coordSum Finset.univ Z x ^ 2 := by
    by_cases hx : E x
    · have he : coordSum Finset.univ Z x =
          coordSum Finset.univ u x - ∑ i, (P i).avg (u i) := by
        unfold coordSum Z
        rw [Finset.sum_sub_distrib]
      have hx' : n ≤ coordSum Finset.univ u x := hx
      have hle : d * n ≤ coordSum Finset.univ Z x := by
        linarith only [he, hx', hmean]
      have hdn := mul_nonneg hd.le hn
      rw [flag_yes hx, mul_one, pow_two, pow_two]
      exact mul_le_mul hle hle hdn (hdn.trans hle)
    · rw [flag_no hx, mul_zero]
      exact sq_nonneg _
  have hprob : (d * n) ^ 2 * (prior P).prob E ≤ n * 4 := by
    have hh := (prior P).avg_mono hpoint
    rw [Law.avg_const_mul] at hh
    exact hh.trans hsecond
  change d ^ 2 * n * (prior P).prob E ≤ 4
  rcases hn.eq_or_lt with hz | hp
  · rw [← hz, mul_zero, zero_mul]
    linarith
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hprob]

/-- Simultaneous low outcomes under a product posterior. -/
def below (τ : ℝ) (a : I → Law (Fin 3)) (x : I → Fin 3) : Prop :=
  ∀ i, x i ≤ level τ (a i)

theorem simultaneous (a : I → Law (Fin 3)) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ < 1) :
    0 < (prior a).prob (below τ a) ∧
      τ ^ Fintype.card I ≤ (prior a).prob (below τ a) := by
  have he (x : I → Fin 3) : flag (below τ a x) = ∏ i, flag (x i ≤ level τ (a i)) := by
    by_cases h : below τ a x
    · rw [flag_yes h]
      exact (Finset.prod_eq_one (fun i _ => flag_yes (h i))).symm
    · have hn : ∃ i, ¬x i ≤ level τ (a i) := by
        by_contra hn
        apply h
        intro i
        by_contra hi
        exact hn ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hn
      rw [flag_no h]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (flag_no hi)).symm
  have heq : (prior a).prob (below τ a) =
      ∏ i, (a i).prob (fun z => z ≤ level τ (a i)) := by
    unfold Law.prob
    simp only [he]
    exact avg_product a (fun i z => flag (z ≤ level τ (a i)))
  rw [heq]
  constructor
  · exact Finset.prod_pos (fun i _ => hτ.trans_lt (below_level (a i) hτ1))
  · have hprod (s : Finset I) : (∏ _i ∈ s, τ) ≤
        ∏ i ∈ s, (a i).prob (fun z => z ≤ level τ (a i)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (below_level (a i) hτ1).le ih
          (Finset.prod_nonneg (fun _ _ => hτ)) ((a i).prob_nonneg _)
    simpa only [Finset.prod_const, Finset.card_univ] using hprod Finset.univ

def totalPoints (x : I → Fin 3) : ℝ := ∑ i, points (x i)

variable {Y N : Type*} [Fintype Y] [Fintype N]

/-- If the sum of posterior levels is below the threshold, the loss on
simultaneous low outcomes outweighs even a strictly positive bonus. -/
theorem necessary_level (a : I → Law (Fin 3)) (b : Law Y)
    (f : (I → Fin 3) × Y → ℝ) (weak : Bool) {τ γ : ℝ}
    (hτ : 0 ≤ τ) (hτ1 : τ < 1) (hγ : γ = 0 ∨ γ < τ ^ Fintype.card I)
    (htop : ∀ z, f z ≤ γ)
    (hbad : ∀ z, totalPoints z.1 < (Fintype.card I : ℝ) → f z ≤ γ - 1)
    (hw : willing weak (((prior a).pair b).avg f)) :
    (Fintype.card I : ℝ) ≤ ∑ i, points (level τ (a i)) := by
  by_contra hn
  have hsmall := lt_of_not_ge hn
  have hpoint (z : (I → Fin 3) × Y) : f z ≤ γ - flag (below τ a z.1) := by
    by_cases hz : below τ a z.1
    · rw [flag_yes hz]
      apply hbad
      exact lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => points_mono (hz i))) hsmall
    · rw [flag_no hz, sub_zero]
      exact htop z
  have hbelow : ((prior a).pair b).avg (fun z => flag (below τ a z.1)) =
      (prior a).prob (below τ a) := by
    rw [Law.pair_avg]
    simp only [Law.avg_const, Law.prob]
  have he := ((prior a).pair b).avg_mono hpoint
  rw [Law.avg_sub, Law.avg_const, hbelow] at he
  have hpos := simultaneous a hτ hτ1
  have hlt : γ < (prior a).prob (below τ a) := by
    rcases hγ with hz | h
    · rw [hz]
      exact hpos.1
    · exact h.trans_le hpos.2
  have hneg : ((prior a).pair b).avg f < 0 := by
    linarith only [he, hlt]
  cases weak
  · exact (not_lt_of_ge hneg.le) hw
  · exact (not_le_of_gt hneg) hw

/-- The cap obstruction for a general payoff with a unit loss below the
ternary threshold. The extra independent source need not be message capped. -/
theorem product_small (Q : Law Y) (K : ∀ i, Kernel (Fin 3) (B i)) (L : Kernel Y N)
    (hc : ∀ i, Fintype.card (B i) ≤ 2)
    (f : (I → Fin 3) × Y → ℝ) (weak : Bool) {τ γ d : ℝ}
    (hτ : 0 ≤ τ) (hτ1 : τ < 1 / 3) (hd : 0 < d)
    (hgap : 2 / 3 ≤ (1 - τ) * (1 - d))
    (hγ : γ = 0 ∨ γ < τ ^ Fintype.card I)
    (htop : ∀ z, f z ≤ γ)
    (hbad : ∀ z, totalPoints z.1 < (Fintype.card I : ℝ) → f z ≤ γ - 1) :
    d ^ 2 * (Fintype.card I : ℝ) *
      success ((prior (fun _ : I => die)).pair Q)
        (pairPolicy (productPolicy K) L) f weak ≤ 4 := by
  let R : ∀ i, Law (B i) := fun i => messageLaw die (K i)
  let u : ∀ i, B i → ℝ := fun i m => points (level τ (posteriorLaw die (K i) m))
  have hu (i : I) (y : B i) : 0 ≤ u i y ∧ u i y ≤ 2 := points_bounds _
  have hm (i : I) : (R i).avg (u i) ≤ 1 - d :=
    kernel_level_mean (K i) (hc i) hτ1 hgap
  have hp : success ((prior (fun _ : I => die)).pair Q)
      (pairPolicy (productPolicy K) L) f weak ≤
      (prior R).prob (fun x => (Fintype.card I : ℝ) ≤ coordSum Finset.univ u x) := by
    apply product_with_extra_le (fun _ : I => die) Q K L f weak
    intro m n hw
    exact necessary_level (fun i => posteriorLaw die (K i) (m i)) (posteriorLaw Q L n)
      f weak hτ (by linarith only [hτ1]) hγ htop hbad hw
  have hnon : 0 ≤ d ^ 2 * (Fintype.card I : ℝ) := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left hp hnon).trans (sum_deviation R u hd hu hm)

end Concentration
end Capped
end Persuasion
end



noncomputable section
open Classical
open scoped BigOperators

namespace Persuasion
namespace Capped

section Symmetry

/-- The last independent source supplies a fair bit. -/
def coin : Law (Fin 2) := uniformGrid 2 (by decide)

abbrev World (I : Type*) := (I → Fin 3) × Fin 2

def population (I : Type*) [Fintype I] [DecidableEq I] : Law (World I) :=
  (prior (fun _ : I => die)).pair coin

def reverseDie (z : Fin 3) : Fin 3 :=
  if z = 0 then 2 else if z = 1 then 1 else 0

def reverseBit (z : Fin 2) : Fin 2 := if z = 0 then 1 else 0

theorem reverseDie_twice : ∀ z : Fin 3, reverseDie (reverseDie z) = z := by decide

theorem reverseBit_twice : ∀ z : Fin 2, reverseBit (reverseBit z) = z := by decide

theorem reverseDie_sum : ∀ z : Fin 3, z.val + (reverseDie z).val = 2 := by decide

theorem reverseBit_sum : ∀ z : Fin 2, z.val + (reverseBit z).val = 1 := by decide

variable {I : Type*}

def mirror (x : World I) : World I :=
  (fun i => reverseDie (x.1 i), reverseBit x.2)

theorem mirror_twice (x : World I) : mirror (mirror x) = x := by
  apply Prod.ext
  · funext i
    exact reverseDie_twice (x.1 i)
  · exact reverseBit_twice x.2

def mirrorEquiv (I : Type*) : World I ≃ World I where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_twice
  right_inv := mirror_twice

variable [Fintype I]

/-- The score is integral. Reflection complements it to the odd number
`2 * card I + 1`, so there is no middle score fixed by reflection. -/
def score (x : World I) : ℕ := (∑ i, (x.1 i).val) + x.2.val

def win (x : World I) : Prop := Fintype.card I < score x

theorem score_mono : Monotone (score (I := I)) := by
  intro x y h
  have hs : (∑ i, (x.1 i).val) ≤ ∑ i, (y.1 i).val :=
    Finset.sum_le_sum (fun i _ => show (x.1 i).val ≤ (y.1 i).val from h.1 i)
  exact Nat.add_le_add hs (show x.2.val ≤ y.2.val from h.2)

theorem score_pair (x : World I) :
    score x + score (mirror x) = Fintype.card I * 2 + 1 := by
  have hs : (∑ i, (x.1 i).val) + (∑ i, (reverseDie (x.1 i)).val) =
      Fintype.card I * 2 := by
    rw [← Finset.sum_add_distrib]
    simp [reverseDie_sum, nsmul_eq_mul]
  change ((∑ i, (x.1 i).val) + x.2.val) +
    ((∑ i, (reverseDie (x.1 i)).val) + (reverseBit x.2).val) = _
  calc
    _ = ((∑ i, (x.1 i).val) + (∑ i, (reverseDie (x.1 i)).val)) +
        (x.2.val + (reverseBit x.2).val) := by ac_rfl
    _ = _ := by rw [hs, reverseBit_sum]

theorem mirror_win (x : World I) : win (mirror x) ↔ ¬win x := by
  have h := score_pair x
  unfold win
  omega

theorem loses_below (x : World I)
    (hx : totalPoints x.1 < (Fintype.card I : ℝ)) : ¬win x := by
  have hn : (∑ i, (x.1 i).val) < Fintype.card I := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_sum]
    exact hx
  have hb : x.2.val < 2 := x.2.isLt
  unfold win score
  omega

variable [DecidableEq I]

theorem mirror_mass (x : World I) :
    (population I).mass (mirror x) = (population I).mass x := by
  rfl

/-- The reflection preserves every atom of the independent prior. -/
theorem half_wins : (population I).prob win = 1 / 2 := by
  let P := population I
  let H : World I → ℝ := fun x => flag (win x)
  have he : P.avg (fun x => H (mirror x)) = P.avg H := by
    unfold Law.avg
    apply Fintype.sum_equiv (mirrorEquiv I)
    intro x
    change P.mass x * H (mirror x) = P.mass (mirror x) * H (mirror x)
    rw [mirror_mass]
  have hpoint : (fun x => H x + H (mirror x)) = (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : win x <;> simp [H, flag, mirror_win, hx]
  have h := congrArg P.avg hpoint
  rw [Law.avg_add, he, Law.avg_const] at h
  change P.avg H = 1 / 2
  linarith only [h]

end Symmetry

section Penalties

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Charge one unit for each losing profile above the realized profile.
The constant bonus is zero in the weak case. -/
def penalty (γ : ℝ) : World I → ℝ :=
  lowerTable (fun z : World I => z) (fun z => flag (¬win z)) γ

theorem penalty_mono (γ : ℝ) : Monotone (penalty (I := I) γ) :=
  lowerTable_mono (fun z : World I => z) (fun z => flag (¬win z)) γ
    (fun _ => flag_nonneg _)

theorem penalty_diminishing (γ : ℝ) : LatticeDiminishing (penalty (I := I) γ) :=
  lowerTable_diminishing (fun z : World I => z) (fun z => flag (¬win z)) γ
    (fun _ => flag_nonneg _)

theorem penalty_top (γ : ℝ) (x : World I) : penalty γ x ≤ γ :=
  lowerTable_le (fun z : World I => z) (fun z => flag (¬win z)) γ
    (fun _ => flag_nonneg _) x

theorem penalty_win (γ : ℝ) {x : World I} (hx : win x) : penalty γ x = γ := by
  have hz : (∑ z : World I, flag (¬win z) * flag (x ≤ z)) = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    by_cases h : x ≤ z
    · have hw : win z := lt_of_lt_of_le hx (score_mono h)
      rw [flag_no (show ¬¬win z from fun hn => hn hw), zero_mul]
    · rw [flag_no h, mul_zero]
  change γ - (∑ z : World I, flag (¬win z) * flag (x ≤ z)) = γ
  rw [hz, sub_zero]

theorem penalty_loss (γ : ℝ) {x : World I} (hx : ¬win x) : penalty γ x ≤ γ - 1 := by
  have h := Finset.single_le_sum
    (f := fun z : World I => flag (¬win z) * flag (x ≤ z))
    (fun _ _ => mul_nonneg (flag_nonneg _) (flag_nonneg _)) (Finset.mem_univ x)
  rw [flag_yes hx, flag_yes (le_refl x), mul_one] at h
  exact sub_le_sub_left h γ

theorem penalty_low (γ : ℝ) (x : World I)
    (hx : totalPoints x.1 < (Fintype.card I : ℝ)) : penalty γ x ≤ γ - 1 :=
  penalty_loss γ (loses_below x hx)

/-- The strict bonus is smaller than the posterior probability of the
simultaneous low event with conditional threshold one twelfth. -/
def bonus (n : ℕ) (weak : Bool) : ℝ :=
  if weak = true then 0 else (1 / 12 : ℝ) ^ (n + 1) / 2

theorem bonus_bounds (n : ℕ) :
    0 < bonus n false ∧ bonus n false < (1 / 12 : ℝ) ^ n := by
  have hp := pow_pos (show (0 : ℝ) < 1 / 12 by linarith) n
  change 0 < (1 / 12 : ℝ) ^ (n + 1) / 2 ∧
    (1 / 12 : ℝ) ^ (n + 1) / 2 < (1 / 12 : ℝ) ^ n
  rw [pow_succ]
  constructor <;> linarith only [hp]

def difference (I : Type*) [Fintype I] [DecidableEq I] (weak : Bool) : World I → ℝ :=
  penalty (bonus (Fintype.card I) weak)

theorem weak_reveal_exact :
    success (population I) (reveal (World I)) (difference I true) true = 1 / 2 := by
  rw [success_reveal, ← half_wins (I := I)]
  apply congrArg (population I).prob
  funext x
  apply propext
  change 0 ≤ penalty 0 x ↔ win x
  constructor
  · intro h
    by_contra hx
    linarith only [h, penalty_loss 0 hx]
  · intro hx
    exact (penalty_win 0 hx).ge

theorem reveal_half (weak : Bool) :
    1 / 2 ≤ success (population I) (reveal (World I)) (difference I weak) weak := by
  cases weak
  · rw [success_reveal, ← half_wins (I := I)]
    apply Law.prob_mono
    intro x hx
    change 0 < penalty (bonus (Fintype.card I) false) x
    rw [penalty_win _ hx]
    exact (bonus_bounds _).1
  · exact weak_reveal_exact.ge

/-- The same full-revelation benchmark is available in the joint supremum,
regardless of the universe of the finite index type. -/
theorem joint_lower (weak : Bool) :
    1 / 2 ≤ finiteJointSup (population I) (difference I weak) weak := by
  let P := population I
  let f := difference I weak
  let K := reveal (World I)
  have hc := jointRule_certificate P K f weak
  have hr : 1 / 2 ≤ success P K f weak := reveal_half weak
  rw [← avg_jointRule] at hr
  exact hr.trans (hc.recommend_success.trans
    ((finiteJointSup_value P f weak).1 Bool hc.recommend))

/-- The weak joint optimum is exactly one half. Every payoff is nonpositive
and all the winning states have payoff zero. -/
theorem weak_joint_exact :
    finiteJointSup (population I) (difference I true) true = 1 / 2 := by
  apply le_antisymm _ (joint_lower true)
  let P := population I
  let f := difference I true
  have hu : upside f = (fun _ => 0) := by
    funext x
    exact max_eq_right (penalty_top 0 x)
  have hz : P.avg (upside f) = 0 := by rw [hu, Law.avg_const]
  apply (finiteJointSup_value P f true).2
  intro M _ K
  rcases lt_or_ge 0 (success P K f true) with hp | hn
  · exact (reveal_of_no_upside P K f true hp hz).2.trans_eq
      (weak_reveal_exact (I := I))
  · exact hn.trans (by linarith)

end Penalties

section Rates

universe v w
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {B : I → Type v} [∀ i, Fintype (B i)]
variable {N : Type w} [Fintype N]

/-- At weak indifference the minimum posterior support level suffices. -/
theorem weak_rate (K : ∀ i, Kernel (Fin 3) (B i)) (L : Kernel (Fin 2) N)
    (hc : ∀ i, Fintype.card (B i) ≤ 2) :
    (Fintype.card I : ℝ) * success (population I) (pairPolicy (productPolicy K) L)
      (difference I true) true ≤ 36 := by
  have h := product_small coin K L hc (difference I true) true
    (τ := 0) (γ := 0) (d := 1 / 3)
    le_rfl (by linarith) (by linarith) (by linarith) (Or.inl rfl)
    (penalty_top 0) (penalty_low 0)
  change ((1 : ℝ) / 3) ^ 2 * (Fintype.card I : ℝ) *
    success (population I) (pairPolicy (productPolicy K) L) (difference I true) true ≤ 4 at h
  linarith only [h]

/-- With strict acceptance use the one-twelfth posterior quantile.
The expected level is at most eight elevenths per ternary source. -/
theorem strict_rate (K : ∀ i, Kernel (Fin 3) (B i)) (L : Kernel (Fin 2) N)
    (hc : ∀ i, Fintype.card (B i) ≤ 2) :
    (Fintype.card I : ℝ) * success (population I) (pairPolicy (productPolicy K) L)
      (difference I false) false ≤ 484 / 9 := by
  have h := product_small coin K L hc (difference I false) false
    (τ := 1 / 12) (γ := bonus (Fintype.card I) false) (d := 3 / 11)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (Or.inr (bonus_bounds _).2)
    (penalty_top _) (penalty_low _)
  change ((3 : ℝ) / 11) ^ 2 * (Fintype.card I : ℝ) *
    success (population I) (pairPolicy (productPolicy K) L) (difference I false) false ≤ 4 at h
  linarith only [h]

/-- A universal cap of two messages per ternary source prevents a positive
uniform guarantee. The bit is allowed an arbitrary finite alphabet. -/
structure Failure (n : ℕ) (ε : ℝ) : Prop where
  positive : 0 < n
  increasing : ∀ weak, Monotone (difference (Fin n) weak)
  diminishing : ∀ weak, LatticeDiminishing (difference (Fin n) weak)
  witness : ∀ weak, 1 / 2 ≤ success (population (Fin n)) (reveal (World (Fin n)))
    (difference (Fin n) weak) weak
  joint : ∀ weak, 1 / 2 ≤ finiteJointSup (population (Fin n)) (difference (Fin n) weak) weak
  weakValue : finiteJointSup (population (Fin n)) (difference (Fin n) true) true = 1 / 2
  products : ∀ (B : Fin n → Type v) (N : Type w) [∀ i, Fintype (B i)] [Fintype N]
    (K : ∀ i, Kernel (Fin 3) (B i)) (L : Kernel (Fin 2) N),
    (∀ i, Fintype.card (B i) ≤ 2) → ∀ weak,
    success (population (Fin n)) (pairPolicy (productPolicy K) L)
      (difference (Fin n) weak) weak < ε

/-- The dimension can be chosen before the sender selects the local
experiments. The same dimension works for both acceptance conventions. -/
theorem capped_failure {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, Failure.{v,w} n ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (54 / ε)
  have hn0 : 0 < (n : ℝ) := (div_pos (by linarith) hε).trans hn
  have hlarge : 54 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  refine ⟨n, Nat.cast_pos.mp hn0, ?_, ?_, ?_, ?_, weak_joint_exact, ?_⟩
  · intro weak
    exact penalty_mono _
  · intro weak
    exact penalty_diminishing _
  · intro weak
    exact reveal_half weak
  · intro weak
    exact joint_lower weak
  · intro D T _ _ K L hc weak
    by_contra h
    have hlo := mul_le_mul_of_nonneg_left (le_of_not_gt h) hn0.le
    cases weak
    · have hr := strict_rate K L hc
      rw [Fintype.card_fin] at hr
      linarith only [hr, hlo, hlarge]
    · have hr := weak_rate K L hc
      rw [Fintype.card_fin] at hr
      linarith only [hr, hlo, hlarge]

end Rates
end Capped
end Persuasion
end



noncomputable section
open Classical MeasureTheory

namespace Persuasion

section BinaryCutoff

variable {I : Type*}

/-- The set of sources whose realized binary outcome is high. -/
def highOutcomes (x : I → Fin 2) : Set I := {i | 1 ≤ x i}

/-- Acceptance pays the realized set valuation less the fixed cutoff. -/
def binaryDifference (V : Set I → ℝ) (c : ℝ) (x : I → Fin 2) : ℝ :=
  V (highOutcomes x) - c

theorem highOutcomes_mono : Monotone (highOutcomes (I := I)) := by
  intro x y hxy i hi
  exact le_trans (show (1 : Fin 2) ≤ x i from hi) (hxy i)

theorem highOutcomes_min (x y : I → Fin 2) :
    highOutcomes (fun i => min (x i) (y i)) = highOutcomes x ⊓ highOutcomes y := by
  apply Set.ext
  intro i
  change (1 : Fin 2) ≤ min (x i) (y i) ↔ (1 : Fin 2) ≤ x i ∧ (1 : Fin 2) ≤ y i
  exact ⟨fun h => ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩,
    fun h => le_min h.1 h.2⟩

theorem highOutcomes_max (x y : I → Fin 2) :
    highOutcomes (fun i => max (x i) (y i)) = highOutcomes x ⊔ highOutcomes y := by
  apply Set.ext
  intro i
  change (1 : Fin 2) ≤ max (x i) (y i) ↔ (1 : Fin 2) ≤ x i ∨ (1 : Fin 2) ≤ y i
  constructor
  · intro h
    rcases le_total (x i) (y i) with hxy | hyx
    · rw [max_eq_right hxy] at h
      exact Or.inr h
    · rw [max_eq_left hyx] at h
      exact Or.inl h
  · rintro (h | h)
    · exact h.trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)

theorem binaryDifference_properties (V : Set I → ℝ) (c : ℝ)
    (hm : Monotone V) (hs : LatticeDiminishing V) :
    Monotone (binaryDifference V c) ∧ Diminishing (binaryDifference V c) := by
  constructor
  · intro x y hxy
    exact sub_le_sub (hm (highOutcomes_mono hxy)) (le_refl c)
  · intro x y
    unfold binaryDifference
    rw [highOutcomes_min, highOutcomes_max]
    linarith only [hs (highOutcomes x) (highOutcomes y)]

variable [Fintype I] [DecidableEq I]

/-- Arbitrary independent binary marginal laws, a submodular set valuation,
and an unchanged cutoff. Each local alphabet has at most two labels. -/
theorem binary_set_guarantee (μ : I → Law (Fin 2)) (V : Set I → ℝ) (c : ℝ)
    (weak : Bool) (hm : Monotone V) (hs : LatticeDiminishing V)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hJ : q ≤ finiteJointSup (prior μ) (binaryDifference V c) weak) :
    ∃ (B : I → Type) (b : ∀ i, Fintype (B i)),
      letI : ∀ i, Fintype (B i) := b
      (∀ i, Fintype.card (B i) ≤ 2) ∧
        ∃ K : ∀ i, Kernel (Fin 2) (B i),
          q ^ 4 / 2 ^ 22 ≤ success (prior μ) (productPolicy K) (binaryDifference V c) weak := by
  obtain ⟨hf, hd⟩ := binaryDifference_properties V c hm hs
  obtain ⟨B, b, hB⟩ := finite_ordered_bounded μ (binaryDifference V c) weak
    hf hd hq hq1 hJ
  letI : ∀ i, Fintype (B i) := b
  refine ⟨B, b, ?_⟩
  refine ⟨?_, hB.2⟩
  intro i
  exact (hB.1 i).trans_eq (Fintype.card_fin 2)

end BinaryCutoff

namespace Crossing

/-- Quantification over actual local stochastic signals with arbitrary
measurable message spaces. The receiver uses a Bayes posterior of the
realized valuation difference. Every version gives the stated upper bound. -/
def SignalFailure.{v,w} {I : Type} [Fintype I] (P : Law I)
    (V : Set (I ⊕ I) → ℝ) (ε : ℝ) : Prop :=
  ∀ [MeasurableSpace (I × I)] [MeasurableSingletonClass (I × I)]
    (M : Type v) (N : Type w) [MeasurableSpace M] [MeasurableSpace N]
    (K : I → Measure M) (L : I → Measure N)
    [∀ i, IsProbabilityMeasure (K i)] [∀ i, IsProbabilityMeasure (L i)],
    (∃ T : JointExperiment (P.pair P).asMeasure (bundlePayoff V) (M × N),
      T.signal = (fun p => (K p.1).prod (L p.2))) ∧
    ∀ T : JointExperiment (P.pair P).asMeasure (bundlePayoff V) (M × N),
      T.signal = (fun p => (K p.1).prod (L p.2)) → ∀ weak, T.hit weak < ε

theorem BundleFailure.all_signals.{v,w} {I : Type} [Fintype I]
    {P : Law I} {r ε : ℝ} {V : Set (I ⊕ I) → ℝ}
    (h : BundleFailure.{v,w} P r V ε) : SignalFailure.{v,w} P V ε := by
  intro _ _ M N _ _ K L _ _
  exact h.signals K L

end Crossing
end Persuasion

open Persuasion

/-- Resolution of the working formulation attributed to Jia, Wang and Xu.
For independent chains the guarantee is positive and dimension free, with
finite local alphabets and either common tie convention. The finite version
bounds each alphabet by the corresponding state count. The binary version
uses a set valuation of the realized high outcomes and a fixed cutoff.

Two independent incomparable bundles give arbitrarily small product value
at joint value one half. A universal cap of two labels per source also
precludes a positive uniform guarantee on ordered ternary sources. -/
theorem resolution.{u,v,w,s,t} :
    (∀ q : ℝ, 0 < q → q ≤ 1 →
      0 < q ^ 4 / 2 ^ 22 ∧
      (∀ (I : Type u) [Fintype I] [DecidableEq I]
        (A : I → Type v) [∀ i, LinearOrder (A i)] [∀ i, MeasurableSpace (A i)]
        (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)],
        (∀ i, MeasurableSet {p : A i × A i | p.1 ≤ p.2}) →
        ∀ (f : (∀ i, A i) → ℝ) (weak : Bool),
        Measurable f → Monotone f → Diminishing f → Integrable f (Measure.pi μ) →
        q ≤ sSup (jointReturns.{w} (Measure.pi μ) f weak) →
        MeasurableProductAtLeast (Measure.pi μ) f weak (q ^ 4 / 2 ^ 22)) ∧
      (∀ (I : Type u) [Fintype I] [DecidableEq I]
        (A : I → Type v) [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
        (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ) (weak : Bool),
        Monotone f → Diminishing f → q ≤ finiteJointSup (prior μ) f weak →
        BoundedProductAtLeast μ f weak (q ^ 4 / 2 ^ 22)) ∧
      (∀ (I : Type u) [Fintype I] [DecidableEq I]
        (μ : I → Law (Fin 2)) (V : Set I → ℝ) (c : ℝ) (weak : Bool),
        Monotone V → LatticeDiminishing V →
        q ≤ finiteJointSup (prior μ) (binaryDifference V c) weak →
        ∃ (B : I → Type) (b : ∀ i, Fintype (B i)),
          letI : ∀ i, Fintype (B i) := b
          (∀ i, Fintype.card (B i) ≤ 2) ∧
            ∃ K : ∀ i, Kernel (Fin 2) (B i),
              q ^ 4 / 2 ^ 22 ≤ success (prior μ) (productPolicy K)
                (binaryDifference V c) weak)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (hn : 0 < n) (V : Set (Fin n ⊕ Fin n) → ℝ),
        4 < n ∧ Crossing.BundleFailure.{s,t} (uniformGrid n hn) (1 / (n : ℝ)) V ε ∧
          Crossing.SignalFailure.{s,t} (uniformGrid n hn) V ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, Capped.Failure.{s,t} n ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq hq1
    refine ⟨div_pos (pow_pos hq _) (pow_pos (show (0 : ℝ) < 2 by linarith) _),
      ?_, ?_, ?_⟩
    · intro I _ _ A _ _ μ _ hcmp f weak hm hf hs hi hJ
      exact measurable_ordered_guarantee μ hcmp f weak hm hf hs hi hq hq1 hJ
    · intro I _ _ A _ _ μ f weak hf hs hJ
      exact finite_ordered_bounded μ f weak hf hs hq hq1 hJ
    · intro I _ _ μ V c weak hm hs hJ
      exact binary_set_guarantee μ V c weak hm hs hq hq1 hJ
  · intro ε hε
    obtain ⟨n, hn, V, hn4, h⟩ := Crossing.bundle_failure.{s,t} hε
    exact ⟨n, hn, V, hn4, h, h.all_signals⟩
  · intro ε hε
    exact Capped.capped_failure.{s,t} hε

#print axioms resolution

end
