
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Bases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace FE171

abbrev Values (n : ℕ) := Fin n → ℝ
abbrev Offer (n : ℕ) := (Fin n → ℝ) × ℝ

variable {n : ℕ}

/-- The coordinates are marginal delivery probabilities. The second component
is the nonnegative payment for the entire option. -/
def Feasible (a : Offer n) : Prop :=
  0 ≤ a.2 ∧ ∀ i, 0 ≤ a.1 i ∧ a.1 i ≤ 1

def utility (v : Values n) (a : Offer n) : ℝ :=
  (∑ i, v i * a.1 i) - a.2

structure IsMenu (M : Set (Offer n)) : Prop where
  outside : (0 : Offer n) ∈ M
  feasible : ∀ a ∈ M, Feasible a

/-- A buyer selects one option. Among utility maximizers the highest
payment wins. Further ties need no prescribed allocation rule. -/
structure Best (M : Set (Offer n)) (v : Values n) (a : Offer n) : Prop where
  mem : a ∈ M
  optimal : ∀ b ∈ M, utility v b ≤ utility v a
  ties : ∀ b ∈ M, utility v b = utility v a → b.2 ≤ a.2

/-- Choices are required for all nonnegative types, including those outside
the support. Only the payment needs to be measurable. -/
structure Implements (M : Set (Offer n)) (f : Values n → Offer n) : Prop where
  menu : IsMenu M
  best : ∀ v : Values n, 0 ≤ v → Best M v (f v)
  payment_measurable : Measurable (fun v => (f v).2)

/-- Extended nonnegative integration permits unrestricted payment tails. -/
def revenue (μ : Measure (Values n)) (f : Values n → Offer n) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (f v).2 ∂μ

def opt (μ : Measure (Values n)) : ℝ≥0∞ :=
  ⨆ (M : Set (Offer n)) (f : Values n → Offer n) (_ : Implements M f),
    revenue μ f

/-- The economic target. Independence is imposed on the coordinate maps of
the joint law. The finite set counts distinct options, including zero. -/
def PolynomialMenus : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C d : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∀ μ : Measure (Values n), IsProbabilityMeasure μ →
        (∀ᵐ v ∂μ, 0 ≤ v) →
        iIndepFun (fun (i : Fin n) (v : Values n) => v i) μ →
        0 < opt μ → opt μ < ⊤ →
        ∃ (S : Finset (Offer n)) (f : Values n → Offer n),
          Implements (↑S) f ∧ S.card ≤ C * n ^ d ∧
          ENNReal.ofReal (1 - ε) * opt μ ≤ revenue μ f

@[simp] theorem utility_zero (v : Values n) :
    utility v (0 : Offer n) = 0 := by
  simp [utility]

theorem Best.payment_eq {M : Set (Offer n)} {v : Values n}
    {a b : Offer n} (ha : Best M v a) (hb : Best M v b) : a.2 = b.2 := by
  have hu : utility v a = utility v b :=
    le_antisymm (hb.optimal a ha.mem) (ha.optimal b hb.mem)
  exact le_antisymm (hb.ties a ha.mem hu) (ha.ties b hb.mem hu.symm)

theorem Implements.individually_rational {M : Set (Offer n)}
    {f : Values n → Offer n} (hf : Implements M f)
    (v : Values n) (hv : 0 ≤ v) : 0 ≤ utility v (f v) := by
  simpa only [utility_zero] using (hf.best v hv).optimal 0 hf.menu.outside

theorem Implements.truthful {M : Set (Offer n)}
    {f : Values n → Offer n} (hf : Implements M f)
    (v w : Values n) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    utility v (f w) ≤ utility v (f v) := by
  exact (hf.best v hv).optimal (f w) (hf.best w hw).mem

theorem Implements.revenue_le_opt {M : Set (Offer n)}
    {f : Values n → Offer n} (hf : Implements M f)
    (μ : Measure (Values n)) : revenue μ f ≤ opt μ := by
  unfold opt
  exact le_iSup_of_le M (le_iSup_of_le f (le_iSup_of_le hf le_rfl))

/-- First maximize utility, then maximize payment on the maximizing set. -/
theorem finite_best (S : Finset (Offer n)) (hS : S.Nonempty)
    (v : Values n) : ∃ a, Best (↑S) v a := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S (utility v) hS
  let T := S.filter (fun b => utility v b = utility v a)
  have hT : T.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨b, hb, hp⟩ := Finset.exists_max_image T (fun c => c.2) hT
  have hb' : b ∈ S ∧ utility v b = utility v a := Finset.mem_filter.mp hb
  refine ⟨b, hb'.1, ?_, ?_⟩
  · intro c hc
    exact (hmax c hc).trans (le_of_eq hb'.2.symm)
  · intro c hc heq
    exact hp c (Finset.mem_filter.mpr ⟨hc, heq.trans hb'.2⟩)

/-- Total coordinatewise perturbation of the buyer's values. -/
def drift (v w : Values n) : ℝ := ∑ i, |v i - w i|

theorem drift_nonneg (v w : Values n) : 0 ≤ drift v w := by
  exact Finset.sum_nonneg (fun i _ => abs_nonneg (v i - w i))

theorem drift_comm (v w : Values n) : drift v w = drift w v := by
  unfold drift
  exact Finset.sum_congr rfl (fun i _ => abs_sub_comm (v i) (w i))

@[simp] theorem drift_self (v : Values n) : drift v v = 0 := by
  simp [drift]

/-- Feasibility yields a uniform utility perturbation bound, with no bound
on values, prices, or the number of options. -/
theorem utility_shift {a : Offer n} (ha : Feasible a) (v w : Values n) :
    utility v a - utility w a ≤ drift v w := by
  unfold drift
  calc
    utility v a - utility w a =
        (∑ i, v i * a.1 i) - (∑ i, w i * a.1 i) := by
          unfold utility
          ring
    _ = ∑ i, (v i * a.1 i - w i * a.1 i) := by
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i, |v i - w i| := by
          apply Finset.sum_le_sum
          intro i _
          rw [← sub_mul]
          exact (mul_le_mul_of_nonneg_right (le_abs_self _) (ha.2 i).1).trans
            (mul_le_of_le_one_right (abs_nonneg _) (ha.2 i).2)

def discount (γ : ℝ) (a : Offer n) : Offer n :=
  (a.1, (1 - γ) * a.2)

@[simp] theorem discount_zero (γ : ℝ) :
    discount γ (0 : Offer n) = 0 := by
  change ((0 : Values n), (1 - γ) * 0) = ((0 : Values n), (0 : ℝ))
  rw [mul_zero]

theorem Feasible.discounted {a : Offer n} (ha : Feasible a)
    {γ : ℝ} (hγ : γ ≤ 1) : Feasible (discount γ a) := by
  exact ⟨mul_nonneg (sub_nonneg.mpr hγ) ha.1, ha.2⟩

theorem IsMenu.discount_image {M : Set (Offer n)} (hM : IsMenu M)
    {γ : ℝ} (hγ : γ ≤ 1) : IsMenu (discount γ '' M) := by
  refine ⟨⟨0, hM.outside, discount_zero γ⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (hM.feasible a ha).discounted hγ

theorem utility_discount (v : Values n) (γ : ℝ) (a : Offer n) :
    utility v (discount γ a) = utility v a + γ * a.2 := by
  unfold utility discount
  dsimp
  ring

/-- A near-optimal reference at y and a discounted winner at x. This form
compares the two original prices before applying the discount. -/
theorem discount_comparison {x y : Values n} {a b : Offer n} {γ e : ℝ}
    (ha : Feasible a) (hb : Feasible b)
    (href : utility y b ≤ utility y a + e)
    (hwin : utility x (discount γ a) ≤ utility x (discount γ b)) :
    γ * a.2 - e - 2 * drift x y ≤ γ * b.2 := by
  rw [utility_discount, utility_discount] at hwin
  have hshift := utility_shift ha y x
  rw [drift_comm y x] at hshift
  linarith only [href, hwin, hshift, utility_shift hb x y]

/-- The actual payment collected from the discounted menu is bounded below
by the reference payment, less the discount and the perturbation loss. -/
theorem discounted_payment_bound {M : Set (Offer n)} {x y : Values n}
    {a c : Offer n} {γ e : ℝ} (hM : IsMenu M)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (he : 0 ≤ e) (ha : a ∈ M)
    (hnear : ∀ b ∈ M, utility y b ≤ utility y a + e)
    (hchoice : Best (discount γ '' M) x c) :
    (1 - γ) * a.2 - (e + 2 * drift x y) / γ ≤ c.2 := by
  obtain ⟨b, hb, rfl⟩ := hchoice.mem
  have hcmp := discount_comparison (hM.feasible a ha) (hM.feasible b hb)
    (hnear b hb) (hchoice.optimal (discount γ a) ⟨a, ha, rfl⟩)
  have hloss : a.2 - b.2 ≤ (e + 2 * drift x y) / γ := by
    apply (le_div_iff₀ hγ).2
    linarith only [hcmp]
  have hpos : 0 ≤ (e + 2 * drift x y) / γ :=
    div_nonneg (add_nonneg he (mul_nonneg zero_le_two (drift_nonneg x y))) hγ.le
  change (1 - γ) * a.2 - (e + 2 * drift x y) / γ ≤ (1 - γ) * b.2
  linarith only [mul_le_mul_of_nonneg_left hloss (sub_nonneg.mpr hγ1),
    mul_nonneg hγ.le hpos]

open Filter TopologicalSpace



/-! Finite menus have measurable seller-favorable payments. -/

theorem continuous_utility (a : Offer n) :
    Continuous (fun v : Values n => utility v a) := by
  unfold utility
  fun_prop

theorem continuous_utility_offer (v : Values n) :
    Continuous (fun a : Offer n => utility v a) := by
  unfold utility
  fun_prop

theorem measurable_best_region (S : Finset (Offer n)) {a : Offer n}
    (ha : a ∈ S) : MeasurableSet {v : Values n | Best (↑S) v a} := by
  classical
  let R (b : Offer n) : Set (Values n) :=
    {v | utility v b ≤ utility v a ∧ (utility v b = utility v a → b.2 ≤ a.2)}
  have hR (b : Offer n) : MeasurableSet (R b) := by
    by_cases h : b.2 ≤ a.2
    · have heq : R b = {v : Values n | utility v b ≤ utility v a} := by
        ext v
        simp only [R, Set.mem_ofPred_eq]
        exact ⟨fun hv => hv.1, fun hv => ⟨hv, fun _ => h⟩⟩
      rw [heq]
      exact (isClosed_le (continuous_utility b) (continuous_utility a)).measurableSet
    · have heq : R b = {v : Values n | utility v b < utility v a} := by
        ext v
        simp only [R, Set.mem_ofPred_eq]
        exact ⟨fun hv => lt_of_le_of_ne hv.1 (fun he => h (hv.2 he)),
          fun hv => ⟨hv.le, fun he => (hv.ne he).elim⟩⟩
      rw [heq]
      exact (isOpen_lt (continuous_utility b) (continuous_utility a)).measurableSet
  have heq : {v : Values n | Best (↑S) v a} = ⋂ b : ↥S, R b.val := by
    ext v
    simp only [Set.mem_iInter, R, Set.mem_ofPred_eq]
    constructor
    · intro hv b
      exact ⟨hv.optimal b.val b.property, hv.ties b.val b.property⟩
    · intro hv
      exact ⟨ha, fun b hb => (hv ⟨b, hb⟩).1, fun b hb => (hv ⟨b, hb⟩).2⟩
  rw [heq]
  exact MeasurableSet.iInter (fun b => hR b.val)

/-- The allocation selected among residual ties may be arbitrary. Payment
uniqueness makes its measurability independent of that selection. -/
theorem measurable_payment_of_best {S : Finset (Offer n)}
    {f : Values n → Offer n} (h : ∀ v, Best (↑S) v (f v)) :
    Measurable (fun v => (f v).2) := by
  classical
  intro T _
  let A := S.filter (fun a => a.2 ∈ T)
  have heq : (fun v => (f v).2) ⁻¹' T =
      ⋃ a : ↥A, {v : Values n | Best (↑S) v a.val} := by
    ext v
    rw [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hv
      exact ⟨⟨f v, Finset.mem_filter.mpr ⟨(h v).mem, hv⟩⟩, h v⟩
    · rintro ⟨a, ha⟩
      have hb : Best (↑S) v a.val := ha
      rw [(h v).payment_eq hb]
      exact (Finset.mem_filter.mp a.property).2
  rw [heq]
  exact MeasurableSet.iUnion (fun a =>
    measurable_best_region S (Finset.mem_filter.mp a.property).1)

theorem finite_implementation (S : Finset (Offer n))
    (hS : IsMenu (↑S : Set (Offer n))) :
    ∃ f : Values n → Offer n, Implements (↑S) f := by
  classical
  have hne : S.Nonempty := ⟨0, hS.outside⟩
  let f (v : Values n) := Classical.choose (finite_best S hne v)
  have hf (v : Values n) : Best (↑S) v (f v) :=
    Classical.choose_spec (finite_best S hne v)
  exact ⟨f, hS, fun v _ => hf v, measurable_payment_of_best (S := S) hf⟩

/-! The direct benchmark allows a prescribed truthful outcome even when
another report gives equal utility and higher payment. -/

structure TruthfulIR (f : Values n → Offer n) : Prop where
  feasible : ∀ v, 0 ≤ v → Feasible (f v)
  ir : ∀ v, 0 ≤ v → 0 ≤ utility v (f v)
  ic : ∀ v w, 0 ≤ v → 0 ≤ w → utility v (f w) ≤ utility v (f v)
  payment_measurable : Measurable (fun v => (f v).2)

def directOpt (μ : Measure (Values n)) : ℝ≥0∞ :=
  ⨆ (f : Values n → Offer n) (_ : TruthfulIR f), revenue μ f

def finiteOpt (μ : Measure (Values n)) : ℝ≥0∞ :=
  ⨆ (S : Finset (Offer n)) (f : Values n → Offer n) (_ : Implements (↑S) f),
    revenue μ f

theorem Implements.direct {M : Set (Offer n)} {f : Values n → Offer n}
    (hf : Implements M f) : TruthfulIR f := by
  exact ⟨fun v hv => hf.menu.feasible _ (hf.best v hv).mem,
    hf.individually_rational, hf.truthful, hf.payment_measurable⟩

theorem Implements.revenue_le_finiteOpt {S : Finset (Offer n)}
    {f : Values n → Offer n} (hf : Implements (↑S) f)
    (μ : Measure (Values n)) : revenue μ f ≤ finiteOpt μ := by
  unfold finiteOpt
  exact le_iSup_of_le S (le_iSup_of_le f (le_iSup_of_le hf le_rfl))

theorem finiteOpt_le_opt (μ : Measure (Values n)) : finiteOpt μ ≤ opt μ := by
  unfold finiteOpt
  refine iSup_le fun S => iSup_le fun f => iSup_le fun hf => ?_
  exact hf.revenue_le_opt μ

theorem opt_le_directOpt (μ : Measure (Values n)) : opt μ ≤ directOpt μ := by
  unfold opt directOpt
  refine iSup_le fun M => iSup_le fun f => iSup_le fun hf => ?_
  exact le_iSup_of_le f (le_iSup_of_le hf.direct le_rfl)

def reports (f : Values n → Offer n) : Set (Offer n) :=
  insert 0 (f '' {v : Values n | 0 ≤ v})

theorem own_report (f : Values n → Offer n) (v : Values n) (hv : 0 ≤ v) :
    f v ∈ reports f := by
  unfold reports
  exact Set.mem_insert_iff.mpr (Or.inr ⟨v, hv, rfl⟩)

theorem TruthfulIR.reports_menu {f : Values n → Offer n} (hf : TruthfulIR f) :
    IsMenu (reports f) := by
  refine ⟨by simp [reports], ?_⟩
  intro a ha
  rw [reports, Set.mem_insert_iff] at ha
  rcases ha with rfl | ⟨v, hv, rfl⟩
  · simp [Feasible]
  · exact hf.feasible v hv

theorem TruthfulIR.reports_optimal {f : Values n → Offer n}
    (hf : TruthfulIR f) (v : Values n) (hv : 0 ≤ v) (a : Offer n)
    (ha : a ∈ reports f) : utility v a ≤ utility v (f v) := by
  rw [reports, Set.mem_insert_iff] at ha
  rcases ha with rfl | ⟨w, hw, rfl⟩
  · rw [utility_zero]
    exact hf.ir v hv
  · exact hf.ic v w hv hw

/-- A single sequence of finite menus simultaneously approximates the
utility of every available option at every nonnegative type. The original
menu need not be closed or bounded. -/
theorem IsMenu.finite_exhaustion {M : Set (Offer n)} (hM : IsMenu M) :
    ∃ (S : ℕ → Finset (Offer n)) (g : ℕ → Values n → Offer n),
      (∀ k, Implements (↑(S k)) (g k)) ∧
      (∀ k, (↑(S k) : Set (Offer n)) ⊆ M) ∧
      ∀ v : Values n, 0 ≤ v → ∀ a ∈ M, ∀ r : ℝ, r < utility v a →
        ∀ᶠ k in atTop, r < utility v (g k v) := by
  classical
  let _ : Nonempty ↥M := ⟨⟨0, hM.outside⟩⟩
  obtain ⟨d, hd⟩ := exists_dense_seq ↥M
  let S (k : ℕ) : Finset (Offer n) :=
    insert 0 ((Finset.range (k + 1)).image (fun j => (d j).val))
  have hsub (k : ℕ) : (↑(S k) : Set (Offer n)) ⊆ M := by
    intro a ha
    change a ∈ S k at ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hM.outside
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      exact (d j).property
  have hS (k : ℕ) : IsMenu (↑(S k) : Set (Offer n)) := by
    refine ⟨?_, fun a ha => hM.feasible a (hsub k ha)⟩
    exact Finset.mem_insert_self _ _
  let g (k : ℕ) := Classical.choose (finite_implementation (S k) (hS k))
  have hg (k : ℕ) : Implements (↑(S k)) (g k) :=
    Classical.choose_spec (finite_implementation (S k) (hS k))
  refine ⟨S, g, hg, hsub, ?_⟩
  intro v hv a ha r hr
  have hw : ∃ j : ℕ, r < utility v (d j).val := by
    by_contra h
    have hs : Set.range d ⊆ {b : ↥M | utility v b.val ≤ r} := by
      rintro _ ⟨j, rfl⟩
      exact le_of_not_gt (fun h' => h ⟨j, h'⟩)
    have hc : Continuous (fun b : ↥M => utility v b.val) :=
      (continuous_utility_offer v).comp continuous_subtype_val
    have hclosed : IsClosed {b : ↥M | utility v b.val ≤ r} :=
      isClosed_le hc continuous_const
    have hu := closure_minimal hs hclosed (hd ⟨a, ha⟩)
    exact (not_le_of_gt hr) hu
  obtain ⟨j, hj⟩ := hw
  refine (eventually_ge_atTop j).mono ?_
  intro k hk
  have hmem : (d j).val ∈ S k := by
    apply Finset.mem_insert.mpr
    exact Or.inr (Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
  exact hj.trans_le (((hg k).best v hv).optimal _ hmem)

/-- A real intermediate price can be chosen strictly above an extended
nonnegative lower bound whenever the upper endpoint is finite. -/
theorem real_gap {z : ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b)
    (hz : z < ENNReal.ofReal b) :
    ∃ p : ℝ, 0 < p ∧ z < ENNReal.ofReal p ∧ p < b := by
  have hzfin : z ≠ ⊤ := ne_of_lt (hz.trans_le le_top)
  have ht := (ENNReal.toReal_lt_toReal hzfin ENNReal.ofReal_ne_top).mpr hz
  rw [ENNReal.toReal_ofReal hb] at ht
  obtain ⟨p, hp, hpb⟩ := exists_between ht
  have hp0 : 0 < p := lt_of_le_of_lt ENNReal.toReal_nonneg hp
  refine ⟨p, hp0, ?_, hpb⟩
  apply (ENNReal.toReal_lt_toReal hzfin ENNReal.ofReal_ne_top).mp
  rwa [ENNReal.toReal_ofReal hp0.le]

/-- Every fixed strict discount of the revenue of a truthful direct
mechanism is bounded above by the finite-menu supremum. The proof uses
Fatou on nonnegative payments, including when welfare is nonintegrable. -/
theorem TruthfulIR.discounted_revenue_le_finiteOpt
    {f : Values n → Offer n} (hf : TruthfulIR f)
    {μ : Measure (Values n)} (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    ENNReal.ofReal (1 - γ) * revenue μ f ≤ finiteOpt μ := by
  obtain ⟨S, g, hg, hsub, happ⟩ :=
    (hf.reports_menu.discount_image hγ1.le).finite_exhaustion
  let pay (k : ℕ) (v : Values n) := ENNReal.ofReal (g k v).2
  have hpay (k : ℕ) : Measurable (pay k) :=
    (hg k).payment_measurable.ennreal_ofReal
  have hpoint (v : Values n) (hv : 0 ≤ v) :
      ENNReal.ofReal ((1 - γ) * (f v).2) ≤
        liminf (fun k => pay k v) atTop := by
    refine le_of_not_gt fun hlt => ?_
    obtain ⟨p, _, hgap, hp⟩ := real_gap
      (mul_nonneg (sub_nonneg.mpr hγ1.le) (hf.feasible v hv).1) hlt
    have hsmall : p / (1 - γ) < (f v).2 := by
      apply (div_lt_iff₀ (sub_pos.mpr hγ1)).mpr
      rwa [mul_comm (f v).2]
    have hr : utility v (f v) + γ * (p / (1 - γ)) <
        utility v (discount γ (f v)) := by
      rw [utility_discount]
      linarith only [mul_lt_mul_of_pos_left hsmall hγ]
    have happrox := happ v hv (discount γ (f v))
      ⟨f v, own_report f v hv, rfl⟩ _ hr
    have hev : ∀ᶠ k in atTop, ENNReal.ofReal p ≤ pay k v := by
      refine happrox.mono ?_
      intro k hk
      obtain ⟨b, hb, heq⟩ := hsub k ((hg k).best v hv).mem
      rw [← heq, utility_discount] at hk
      have hprice : p / (1 - γ) < b.2 := by
        refine lt_of_not_ge fun hle => ?_
        have hmul := mul_le_mul_of_nonneg_left hle hγ.le
        linarith only [hk, hmul, hf.reports_optimal v hv b hb]
      change ENNReal.ofReal p ≤ ENNReal.ofReal (g k v).2
      apply ENNReal.ofReal_le_ofReal
      rw [← heq]
      change p ≤ (1 - γ) * b.2
      rw [mul_comm]
      exact ((div_lt_iff₀ (sub_pos.mpr hγ1)).mp hprice).le
    have hlower : ENNReal.ofReal p ≤ liminf (fun k => pay k v) atTop := by
      change ENNReal.ofReal p ≤ sSup {q : ℝ≥0∞ | ∀ᶠ k in atTop, q ≤ pay k v}
      apply le_sSup
      exact hev
    exact (not_le_of_gt hgap) hlower
  calc
    ENNReal.ofReal (1 - γ) * revenue μ f =
        ∫⁻ v, ENNReal.ofReal ((1 - γ) * (f v).2) ∂μ := by
          unfold revenue
          simp only [ENNReal.ofReal_mul (sub_nonneg.mpr hγ1.le)]
          exact (lintegral_const_mul _ hf.payment_measurable.ennreal_ofReal).symm
    _ ≤ ∫⁻ v, liminf (fun k => pay k v) atTop ∂μ := by
          apply lintegral_mono_ae
          exact hμ.mono (fun v hv => hpoint v hv)
    _ ≤ liminf (fun k => ∫⁻ v, pay k v ∂μ) atTop :=
          lintegral_liminf_le hpay
    _ ≤ finiteOpt μ := by
          change sSup {q : ℝ≥0∞ | ∀ᶠ k in atTop, q ≤ ∫⁻ v, pay k v ∂μ} ≤
            finiteOpt μ
          apply sSup_le
          intro q hq
          change ∀ᶠ k in atTop, q ≤ ∫⁻ v, pay k v ∂μ at hq
          obtain ⟨k, hk⟩ := hq.exists
          exact hk.trans ((hg k).revenue_le_finiteOpt μ)

theorem TruthfulIR.revenue_le_finiteOpt {f : Values n → Offer n}
    (hf : TruthfulIR f) {μ : Measure (Values n)} (hμ : ∀ᵐ v ∂μ, 0 ≤ v) :
    revenue μ f ≤ finiteOpt μ := by
  have hone : (1 : ℝ≥0∞) ≤
      ⨆ r : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r.val := by
    refine le_of_not_gt fun h => ?_
    rw [← ENNReal.ofReal_one] at h
    obtain ⟨r, hr0, hr, hr1⟩ := real_gap zero_le_one h
    exact (not_le_of_gt hr) (le_iSup
      (fun x : Set.Ioo (0 : ℝ) 1 => ENNReal.ofReal x.val) ⟨r, hr0, hr1⟩)
  calc
    revenue μ f = 1 * revenue μ f := (one_mul _).symm
    _ ≤ (⨆ r : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r.val) * revenue μ f :=
      mul_le_mul_of_nonneg_right hone bot_le
    _ ≤ finiteOpt μ := by
      rw [ENNReal.iSup_mul]
      refine iSup_le fun r => ?_
      have h := hf.discounted_revenue_le_finiteOpt hμ
        (γ := 1 - r.val) (sub_pos.mpr r.property.2) (sub_lt_self _ r.property.1)
      rwa [sub_sub_cancel] at h

theorem directOpt_le_finiteOpt {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) : directOpt μ ≤ finiteOpt μ := by
  unfold directOpt
  refine iSup_le fun f => iSup_le fun hf => ?_
  exact hf.revenue_le_finiteOpt hμ

/-- Equality of the unrestricted seller-favorable menu benchmark and the
finite-menu benchmark. No independence or moment condition is needed. -/
theorem opt_eq_finiteOpt {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) : opt μ = finiteOpt μ := by
  exact le_antisymm ((opt_le_directOpt μ).trans (directOpt_le_finiteOpt hμ))
    (finiteOpt_le_opt μ)

theorem directOpt_eq_opt {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) : directOpt μ = opt μ := by
  exact le_antisymm ((directOpt_le_finiteOpt hμ).trans (finiteOpt_le_opt μ))
    (opt_le_directOpt μ)

theorem exists_finite_above {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {r : ℝ≥0∞} (hr : r < opt μ) :
    ∃ (S : Finset (Offer n)) (f : Values n → Offer n),
      Implements (↑S) f ∧ r < revenue μ f := by
  rw [opt_eq_finiteOpt hμ] at hr
  by_contra h
  apply (not_le_of_gt hr)
  unfold finiteOpt
  refine iSup_le fun S => iSup_le fun f => iSup_le fun hf => ?_
  exact le_of_not_gt (fun hlt => h ⟨S, f, hf, hlt⟩)

/-- This provides the finite starting menu for compression. Its cardinality
is deliberately left unrestricted at this stage. -/
theorem exists_near_optimal_finite {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) (hpos : 0 < opt μ) (hfin : opt μ < ⊤)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (S : Finset (Offer n)) (f : Values n → Offer n),
      Implements (↑S) f ∧ ENNReal.ofReal (1 - ε) * opt μ < revenue μ f := by
  apply exists_finite_above hμ
  apply (ENNReal.toReal_lt_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hfin.ne).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1.le)]
  have hp := ENNReal.toReal_pos hpos.ne' hfin.ne
  exact mul_lt_of_lt_one_left hp (sub_lt_self _ hε)

/-! One-dimensional payment decomposition. The induction subtracts the
lowest positive realized payment and its allocation. Only types with a
strictly positive residual payment enter the next induction step. -/

section OneGood

variable {Ω : Type*}

/-- The lowest positive payment is supported on a posted-price event.
The comparison works even if several reports have the same payment. -/
theorem min_price_threshold {v x p : Ω → ℝ} {u : Ω}
    (hu : 0 < p u)
    (hmin : ∀ w, 0 < p w → p u ≤ p w)
    (hval : ∀ w, 0 < p w → 0 ≤ v w)
    (hir : ∀ w, 0 < p w → p w ≤ v w * x w)
    (hic : ∀ w z, 0 < p w → 0 < p z →
      p w - p z ≤ v w * (x w - x z)) :
    0 < x u ∧ ∀ w, 0 < p w → p u / x u ≤ v w := by
  have hxu : 0 < x u := by
    refine lt_of_not_ge fun hx => ?_
    exact (not_le_of_gt hu) ((hir u hu).trans
      (mul_nonpos_of_nonneg_of_nonpos (hval u hu) hx))
  refine ⟨hxu, ?_⟩
  intro w hw
  apply (div_le_iff₀ hxu).mpr
  by_cases hle : x w ≤ x u
  · exact (hmin w hw).trans ((hir w hw).trans
      (mul_le_mul_of_nonneg_left hle (hval w hw)))
  · have hgt : x u < x w := lt_of_not_ge hle
    have hmono : v u ≤ v w := by
      refine le_of_not_gt fun hv => ?_
      have hm := mul_lt_mul_of_pos_right hv (sub_pos.mpr hgt)
      linarith only [hm, hic u w hu hw, hic w u hw hu]
    exact (hir u hu).trans (mul_le_mul_of_nonneg_right hmono hxu.le)

variable [MeasurableSpace Ω]

/-- A finite one-good incentive-compatible payment rule earns at most the
allocation cap times the posted-price revenue bound. Nonpositive payments
are ignored. Thus the lemma also applies to residual effective prices.
The threshold H can include an atom. -/
theorem single_good_payment_bound (μ : Measure Ω) {v : Ω → ℝ}
    (hv : Measurable v) {H : ℝ} {R : ℝ≥0∞}
    (hR : ∀ s : ℝ, H ≤ s → ENNReal.ofReal s * μ {w | s ≤ v w} ≤ R)
    (k : ℕ) (T : Finset ℝ) (x p : Ω → ℝ) (b : ℝ)
    (hcard : T.card ≤ k)
    (hmem : ∀ w, 0 < p w → p w ∈ T)
    (hpos : ∀ w, 0 < p w →
      0 ≤ v w ∧ H ≤ v w ∧ x w ≤ b ∧ p w ≤ v w * x w)
    (hic : ∀ w z, 0 < p w → 0 < p z →
      p w - p z ≤ v w * (x w - x z)) :
    (∫⁻ w, ENNReal.ofReal (p w) ∂μ) ≤ ENNReal.ofReal b * R := by
  classical
  have hzero (q : Ω → ℝ) (h : ¬ ∃ w, 0 < q w) :
      (∫⁻ w, ENNReal.ofReal (q w) ∂μ) = 0 := by
    have he (w : Ω) : ENNReal.ofReal (q w) = 0 :=
      ENNReal.ofReal_of_nonpos (le_of_not_gt (fun hw => h ⟨w, hw⟩))
    simp [he]
  induction k generalizing T x p b with
  | zero =>
    have hn : ¬ ∃ w, 0 < p w := by
      rintro ⟨w, hw⟩
      exact (not_lt_of_ge hcard) (Finset.card_pos.mpr ⟨p w, hmem w hw⟩)
    rw [hzero p hn]
    exact bot_le
  | succ k ih =>
    by_cases hex : ∃ w, 0 < p w
    · let U := T.filter (fun q => ∃ w, 0 < p w ∧ p w = q)
      have hU : U.Nonempty := by
        obtain ⟨w, hw⟩ := hex
        exact ⟨p w, Finset.mem_filter.mpr ⟨hmem w hw, w, hw, rfl⟩⟩
      obtain ⟨q, hq, hleast⟩ := Finset.exists_min_image U (fun r => r) hU
      obtain ⟨u, hu, rfl⟩ := (Finset.mem_filter.mp hq).2
      have hmin (w : Ω) (hw : 0 < p w) : p u ≤ p w :=
        hleast (p w) (Finset.mem_filter.mpr ⟨hmem w hw, w, hw, rfl⟩)
      obtain ⟨hxu, hthreshold⟩ := min_price_threshold hu hmin
        (fun w hw => (hpos w hw).1) (fun w hw => (hpos w hw).2.2.2) hic
      let s := max H (p u / x u)
      let D : Set Ω := {w | s ≤ v w}
      have hD : MeasurableSet D := by
        change MeasurableSet (v ⁻¹' Set.Ici s)
        exact hv measurableSet_Ici
      have hDmem (w : Ω) (hw : 0 < p w) : w ∈ D :=
        max_le (hpos w hw).2.1 (hthreshold w hw)
      have hcharge : ENNReal.ofReal (p u) * μ D ≤ ENNReal.ofReal (x u) * R := by
        have hbase : p u ≤ x u * s := by
          rw [mul_comm]
          exact (div_le_iff₀ hxu).mp (le_max_right _ _)
        calc
          ENNReal.ofReal (p u) * μ D ≤ ENNReal.ofReal (x u * s) * μ D :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hbase) bot_le
          _ = ENNReal.ofReal (x u) * (ENNReal.ofReal s * μ D) := by
            rw [ENNReal.ofReal_mul hxu.le, mul_assoc]
          _ ≤ ENNReal.ofReal (x u) * R :=
            mul_le_mul_of_nonneg_left (hR s (le_max_left _ _)) bot_le
      let T' := (T.erase (p u)).image (fun r => r - p u)
      have hcard' : T'.card ≤ k := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_erase_of_mem (hmem u hu)]
        exact Nat.sub_le_sub_right hcard 1
      have hrest : (∫⁻ w, ENNReal.ofReal (p w - p u) ∂μ) ≤
          ENNReal.ofReal (b - x u) * R := by
        refine ih T' (fun w => x w - x u) (fun w => p w - p u)
          (b - x u) hcard' ?_ ?_ ?_
        · intro w hw
          have hgt : p u < p w := sub_pos.mp hw
          exact Finset.mem_image.mpr ⟨p w, Finset.mem_erase.mpr
            ⟨hgt.ne', hmem w (hu.trans hgt)⟩, rfl⟩
        · intro w hw
          have hw' : 0 < p w := hu.trans (sub_pos.mp hw)
          obtain ⟨hn, hH, hb, _⟩ := hpos w hw'
          exact ⟨hn, hH, sub_le_sub hb le_rfl, hic w u hw' hu⟩
        · intro w z hw hz
          have hw' : 0 < p w := hu.trans (sub_pos.mp hw)
          have hz' : 0 < p z := hu.trans (sub_pos.mp hz)
          change (p w - p u) - (p z - p u) ≤
            v w * ((x w - x u) - (x z - x u))
          linarith only [hic w z hw' hz']
      have hm : Measurable (D.indicator (fun _ => ENNReal.ofReal (p u))) :=
        measurable_const.indicator hD
      calc
        (∫⁻ w, ENNReal.ofReal (p w) ∂μ) ≤
            ∫⁻ w, D.indicator (fun _ => ENNReal.ofReal (p u)) w +
              ENNReal.ofReal (p w - p u) ∂μ := by
          apply lintegral_mono
          intro w
          change ENNReal.ofReal (p w) ≤
            D.indicator (fun _ => ENNReal.ofReal (p u)) w +
              ENNReal.ofReal (p w - p u)
          by_cases hw : 0 < p w
          · simp only [Set.indicator_of_mem (hDmem w hw)]
            rw [← ENNReal.ofReal_add hu.le (sub_nonneg.mpr (hmin w hw))]
            have he : p u + (p w - p u) = p w := by ring
            rw [he]
          · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hw)]
            exact bot_le
        _ = ENNReal.ofReal (p u) * μ D +
            (∫⁻ w, ENNReal.ofReal (p w - p u) ∂μ) := by
          rw [lintegral_add_left hm, lintegral_indicator hD, lintegral_const,
            Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (x u) * R + ENNReal.ofReal (b - x u) * R :=
          add_le_add hcharge hrest
        _ = ENNReal.ofReal b * R := by
          have hb := (hpos u hu).2.2.1
          have he : x u + (b - x u) = b := by ring
          rw [← add_mul, ← ENNReal.ofReal_add hxu.le (sub_nonneg.mpr hb), he]
    · rw [hzero p hex]
      exact bot_le

/-- Shift an effective payment q by B and its allocation by c. The
baseline utility c*v-B comes from an available cheap option. This is the
one-coordinate inequality needed after fixing all other goods. -/
theorem shifted_single_good_tail (μ : Measure Ω) {v : Ω → ℝ}
    (hv : Measurable v) {H B c : ℝ} (hH : 0 ≤ H) {R : ℝ≥0∞}
    (hR : ∀ s : ℝ, H ≤ s → ENNReal.ofReal s * μ {w | s ≤ v w} ≤ R)
    (T : Finset ℝ) (x q : Ω → ℝ)
    (hmem : ∀ w, H ≤ v w → q w ∈ T)
    (hcap : ∀ w, H ≤ v w → x w ≤ 1)
    (hbase : ∀ w, H ≤ v w → v w * c - B ≤ v w * x w - q w)
    (hic : ∀ w z, H ≤ v w → H ≤ v z →
      v w * x z - q z ≤ v w * x w - q w) :
    (∫⁻ w in {w | H ≤ v w}, ENNReal.ofReal (q w - B) ∂μ) ≤
      ENNReal.ofReal (1 - c) * R := by
  classical
  let E : Set Ω := {w | H ≤ v w}
  let p : Ω → ℝ := E.indicator (fun w => q w - B)
  let U := T.image (fun r => r - B)
  have hE : MeasurableSet E := by
    change MeasurableSet (v ⁻¹' Set.Ici H)
    exact hv measurableSet_Ici
  have hp (w : Ω) (hw : 0 < p w) : H ≤ v w ∧ p w = q w - B := by
    by_cases he : w ∈ E
    · exact ⟨he, Set.indicator_of_mem he _⟩
    · have hz : p w = 0 := Set.indicator_of_notMem he _
      exact (hw.ne' hz).elim
  have heq : (∫⁻ w in E, ENNReal.ofReal (q w - B) ∂μ) =
      ∫⁻ w, ENNReal.ofReal (p w) ∂μ := by
    rw [← lintegral_indicator hE]
    apply lintegral_congr_ae
    apply Eventually.of_forall
    intro w
    by_cases hw : w ∈ E
    · simp only [p, Set.indicator_of_mem hw]
    · simp [p, hw]
  change (∫⁻ w in E, ENNReal.ofReal (q w - B) ∂μ) ≤ ENNReal.ofReal (1 - c) * R
  rw [heq]
  refine single_good_payment_bound μ hv hR U.card U
    (fun w => x w - c) p (1 - c) le_rfl ?_ ?_ ?_
  · intro w hw
    obtain ⟨he, heq'⟩ := hp w hw
    exact Finset.mem_image.mpr ⟨q w, hmem w he, heq'.symm⟩
  · intro w hw
    obtain ⟨he, heq'⟩ := hp w hw
    refine ⟨hH.trans he, he, sub_le_sub (hcap w he) le_rfl, ?_⟩
    rw [heq']
    linarith only [hbase w he]
  · intro w z hw hz
    obtain ⟨hew, hw'⟩ := hp w hw
    obtain ⟨hez, hz'⟩ := hp z hz
    rw [hw', hz']
    linarith only [hic w z hew hez]

end OneGood

end FE171


namespace FE171

open Filter

variable {n : ℕ}

/-! Separate prices and the sum of marginal tail revenues. -/

section FiniteSums

variable {ι Ω : Type*} [MeasurableSpace Ω]

theorem measurable_real_sum (t : Finset ι) (F : ι → Ω → ℝ)
    (hF : ∀ i, Measurable (F i)) :
    Measurable (fun w => ∑ i ∈ t, F i w) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i).add ih

/-- Integrate a finite list of nonnegative charges, each payable on a
measurable event. The events need not be disjoint. -/
theorem lintegral_charges (μ : Measure Ω) (t : Finset ι)
    (E : ι → Set Ω) (p : ι → ℝ)
    (hE : ∀ i, MeasurableSet (E i)) (hp : ∀ i, 0 ≤ p i) :
    (∫⁻ w, ENNReal.ofReal (∑ i ∈ t, (E i).indicator (fun _ => p i) w) ∂μ) =
      ∑ i ∈ t, ENNReal.ofReal (p i) * μ (E i) := by
  classical
  have hnn (s : Finset ι) (w : Ω) :
      0 ≤ ∑ i ∈ s, (E i).indicator (fun _ => p i) w := by
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hw : w ∈ E i
    · simpa only [Set.indicator_of_mem hw] using hp i
    · simp [hw]
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    have hm : Measurable ((E i).indicator (fun _ => ENNReal.ofReal (p i))) :=
      measurable_const.indicator (hE i)
    calc
      _ = ∫⁻ w, (E i).indicator (fun _ => ENNReal.ofReal (p i)) w +
          ENNReal.ofReal (∑ j ∈ t, (E j).indicator (fun _ => p j) w) ∂μ := by
        apply lintegral_congr_ae
        refine Eventually.of_forall fun w => ?_
        by_cases hw : w ∈ E i
        · simp only [Set.indicator_of_mem hw,
            ENNReal.ofReal_add (hp i) (hnn t w)]
        · simp [hw]
      _ = _ := by
        rw [lintegral_add_left hm, lintegral_indicator (hE i), lintegral_const,
          Measure.restrict_apply_univ, ih]

theorem lintegral_sum_pair (μ : Measure Ω) (t : Finset ι)
    (F G : ι → Ω → ℝ≥0∞) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) :
    (∫⁻ w, ∑ i ∈ t, (F i w + G i w) ∂μ) =
      ∑ i ∈ t, ((∫⁻ w, F i w ∂μ) + (∫⁻ w, G i w ∂μ)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    have hm : Measurable (fun w => F i w + G i w) := (hF i).add (hG i)
    rw [lintegral_add_left hm, lintegral_add_left (hF i), ih]

/-- Separate choices of an index for each summand can approximate the
sum of the suprema. This version also allows infinite suprema. -/
theorem sum_iSup_le_of_all {α : Type*} [Nonempty α]
    (s : Finset ι) (F : ι → α → ℝ≥0∞) (b : ℝ≥0∞)
    (h : ∀ p : ι → α, (∑ i ∈ s, F i (p i)) ≤ b) :
    (∑ i ∈ s, ⨆ a : α, F i a) ≤ b := by
  classical
  have aux (t : Finset ι) (c : ℝ≥0∞)
      (ht : ∀ p : ι → α, c + (∑ i ∈ t, F i (p i)) ≤ b) :
      c + (∑ i ∈ t, ⨆ a : α, F i a) ≤ b := by
    induction t using Finset.induction_on generalizing c with
    | empty =>
      obtain ⟨a⟩ := ‹Nonempty α›
      simpa only [Finset.sum_empty] using ht (fun _ => a)
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, add_left_comm c, ENNReal.iSup_add]
      refine iSup_le fun a => ?_
      rw [← add_assoc]
      apply ih
      intro p
      have h' := ht (Function.update p i a)
      have he : (∑ j ∈ t, F j (Function.update p i a j)) =
          ∑ j ∈ t, F j (p j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := by
          intro heq
          subst j
          exact hi hj
        rw [Function.update_of_ne hji]
      rw [Finset.sum_insert hi, Function.update_self, he, add_left_comm c,
        ← add_assoc] at h'
      exact h'
  simpa only [zero_add] using aux s 0 (by simpa only [zero_add] using h)

end FiniteSums

def postedEvent (i : Fin n) (s : ℝ) : Set (Values n) := {v | s ≤ v i}

theorem measurableSet_postedEvent (i : Fin n) (s : ℝ) :
    MeasurableSet (postedEvent i s) := by
  change MeasurableSet ((fun v : Values n => v i) ⁻¹' Set.Ici s)
  exact (measurable_pi_apply i) measurableSet_Ici

def postedRevenue (μ : Measure (Values n)) (i : Fin n) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal s * μ (postedEvent i s)

def tailRevenue (μ : Measure (Values n)) (i : Fin n) (H : ℝ) : ℝ≥0∞ :=
  ⨆ s : Set.Ici H, postedRevenue μ i s.val

theorem postedRevenue_le_tailRevenue (μ : Measure (Values n)) (i : Fin n)
    {H s : ℝ} (hs : H ≤ s) : postedRevenue μ i s ≤ tailRevenue μ i H := by
  exact le_iSup (fun r : Set.Ici H => postedRevenue μ i r.val) ⟨s, hs⟩

theorem tailRevenue_antitone (μ : Measure (Values n)) (i : Fin n) :
    Antitone (tailRevenue μ i) := by
  intro H K hHK
  unfold tailRevenue
  refine iSup_le fun s => ?_
  exact postedRevenue_le_tailRevenue μ i (hHK.trans s.property)

/-- Buying every good whose value meets its posted price is a single
truthful direct outcome. Equalities are included in the purchase events. -/
def separateSale (p : Values n) (v : Values n) : Offer n :=
  (fun i => (postedEvent i (p i)).indicator (fun _ => (1 : ℝ)) v,
    ∑ i, (postedEvent i (p i)).indicator (fun _ => p i) v)

theorem utility_separateSale (p v w : Values n) :
    utility v (separateSale p w) =
      ∑ i, (postedEvent i (p i)).indicator (fun _ => v i - p i) w := by
  change (∑ i, v i * (postedEvent i (p i)).indicator (fun _ => (1 : ℝ)) w) -
    (∑ i, (postedEvent i (p i)).indicator (fun _ => p i) w) = _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hw : w ∈ postedEvent i (p i) <;> simp [hw]

theorem separateSale_truthful {p : Values n} (hp : ∀ i, 0 ≤ p i) :
    TruthfulIR (separateSale p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v _
    constructor
    · change 0 ≤ ∑ i, (postedEvent i (p i)).indicator (fun _ => p i) v
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases hv : v ∈ postedEvent i (p i)
      · simpa only [Set.indicator_of_mem hv] using hp i
      · simp [hv]
    · intro i
      by_cases hv : v ∈ postedEvent i (p i) <;> simp [separateSale, hv]
  · intro v _
    rw [utility_separateSale]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hv : v ∈ postedEvent i (p i)
    · have he : 0 ≤ v i - p i := sub_nonneg.mpr hv
      simpa only [Set.indicator_of_mem hv] using he
    · simp [hv]
  · intro v w _ _
    rw [utility_separateSale, utility_separateSale]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hv : v ∈ postedEvent i (p i)
    · have he : 0 ≤ v i - p i := sub_nonneg.mpr hv
      by_cases hw : w ∈ postedEvent i (p i)
      · simp only [Set.indicator_of_mem hw, Set.indicator_of_mem hv, le_refl]
      · simpa only [Set.indicator_of_notMem hw, Set.indicator_of_mem hv] using he
    · have hlt : v i < p i := lt_of_not_ge hv
      have he : v i - p i ≤ 0 := sub_nonpos.mpr hlt.le
      by_cases hw : w ∈ postedEvent i (p i)
      · simpa only [Set.indicator_of_mem hw, Set.indicator_of_notMem hv] using he
      · simp only [Set.indicator_of_notMem hw, Set.indicator_of_notMem hv, le_refl]
  · exact measurable_real_sum Finset.univ
      (fun i => (postedEvent i (p i)).indicator (fun _ => p i))
      (fun i => measurable_const.indicator (measurableSet_postedEvent i (p i)))

theorem separateSale_revenue (μ : Measure (Values n)) (p : Values n)
    (hp : ∀ i, 0 ≤ p i) :
    revenue μ (separateSale p) = ∑ i, postedRevenue μ i (p i) := by
  exact lintegral_charges μ Finset.univ (fun i => postedEvent i (p i)) p
    (fun i => measurableSet_postedEvent i (p i)) hp

theorem sum_postedRevenue_le_opt {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) (p : Values n) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, postedRevenue μ i (p i)) ≤ opt μ := by
  rw [← separateSale_revenue μ p hp]
  exact ((separateSale_truthful hp).revenue_le_finiteOpt hμ).trans
    (finiteOpt_le_opt μ)

/-- No independence or finite first moment is needed for this inequality. -/
theorem sum_tailRevenue_le_opt {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {H : ℝ} (hH : 0 ≤ H) :
    (∑ i, tailRevenue μ i H) ≤ opt μ := by
  let _ : Nonempty (Set.Ici H) := ⟨⟨H, Set.mem_Ici.mpr (le_refl H)⟩⟩
  refine sum_iSup_le_of_all Finset.univ
    (fun (i : Fin n) (s : Set.Ici H) => postedRevenue μ i s.val) (opt μ) ?_
  intro p
  exact sum_postedRevenue_le_opt hμ (fun i => (p i).val)
    (fun i => hH.trans (p i).property)

theorem threshold_count_bound {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {H : ℝ} (hH : 0 ≤ H) :
    ENNReal.ofReal H * (∑ i : Fin n, μ (postedEvent i H)) ≤ opt μ := by
  rw [Finset.mul_sum]
  exact sum_postedRevenue_le_opt hμ (fun _ => H) (fun _ => hH)

def tailRegion (n : ℕ) (H : ℝ) : Set (Values n) := {v | ∃ i, H ≤ v i}

theorem tailRegion_eq_iUnion (n : ℕ) (H : ℝ) :
    tailRegion n H = ⋃ i : Fin n, postedEvent i H := by
  ext v
  simp [tailRegion, postedEvent]

theorem measurableSet_tailRegion (n : ℕ) (H : ℝ) :
    MeasurableSet (tailRegion n H) := by
  rw [tailRegion_eq_iUnion]
  exact MeasurableSet.iUnion (fun i => measurableSet_postedEvent i H)

theorem tailRegion_bound {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {H : ℝ} (hH : 0 ≤ H) :
    ENNReal.ofReal H * μ (tailRegion n H) ≤ opt μ := by
  rw [tailRegion_eq_iUnion]
  have hle : μ (⋃ i : Fin n, postedEvent i H) ≤
      ∑ i : Fin n, μ (postedEvent i H) := by
    simpa only [tsum_fintype] using
      (measure_iUnion_le (μ := μ) (fun i : Fin n => postedEvent i H))
  exact (mul_le_mul_of_nonneg_left hle bot_le).trans (threshold_count_bound hμ hH)

/-- The residual revenue is the one-dimensional tail benchmark left
available after reserving the allocation caps of the cheap menu. -/
def residualRevenue (μ : Measure (Values n)) (c : Values n) (H : ℝ) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (1 - c i) * tailRevenue μ i H

theorem residualRevenue_le_opt {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {H : ℝ} (hH : 0 ≤ H)
    {c : Values n} (hc : ∀ i, 0 ≤ c i) : residualRevenue μ c H ≤ opt μ := by
  unfold residualRevenue
  refine le_trans (Finset.sum_le_sum ?_) (sum_tailRevenue_le_opt hμ hH)
  intro i _
  have hle : ENNReal.ofReal (1 - c i) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (hc i))
  exact mul_le_of_le_one_left bot_le hle

theorem small_residual_bound {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {H τ : ℝ} (hH : 0 ≤ H)
    (c : Values n) (t : Finset (Fin n)) (ht : ∀ i ∈ t, 1 - c i ≤ τ) :
    (∑ i ∈ t, ENNReal.ofReal (1 - c i) * tailRevenue μ i H) ≤
      ENNReal.ofReal τ * opt μ := by
  calc
    _ ≤ ∑ i ∈ t, ENNReal.ofReal τ * tailRevenue μ i H := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (ht i hi)) bot_le
    _ = ENNReal.ofReal τ * (∑ i ∈ t, tailRevenue μ i H) := by
      rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal τ * opt μ := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      refine le_trans ?_ (sum_tailRevenue_le_opt hμ hH)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
        (fun _ _ _ => bot_le)

/-- Simultaneously approach all the weighted marginal suprema without
requiring optimal posted prices to exist. -/
theorem exists_residual_prices (μ : Measure (Values n)) (c : Values n)
    (H : ℝ) {r : ℝ≥0∞} (hr : r < residualRevenue μ c H) :
    ∃ s : Values n, (∀ i, H ≤ s i) ∧
      r < ∑ i, ENNReal.ofReal (1 - c i) * postedRevenue μ i (s i) := by
  let _ : Nonempty (Set.Ici H) := ⟨⟨H, Set.mem_Ici.mpr (le_refl H)⟩⟩
  by_contra hn
  apply not_le_of_gt hr
  unfold residualRevenue tailRevenue
  simp only [ENNReal.mul_iSup]
  refine sum_iSup_le_of_all Finset.univ
    (fun (i : Fin n) (s : Set.Ici H) =>
      ENNReal.ofReal (1 - c i) * postedRevenue μ i s.val) r ?_
  intro p
  exact le_of_not_gt (fun h => hn ⟨fun i => (p i).val,
    fun i => (p i).property, h⟩)

/-! Applying the one-dimensional bound to slices of an actual menu. -/

def otherTotal (i : Fin n) (v : Values n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, v j

theorem measurable_otherTotal (i : Fin n) : Measurable (otherTotal i) := by
  exact measurable_real_sum (Finset.univ.erase i)
    (fun j (v : Values n) => v j) (fun j => measurable_pi_apply j)

theorem otherTotal_update (i : Fin n) (w : Values n) (t : ℝ) :
    otherTotal i (Function.update w i t) = otherTotal i w := by
  unfold otherTotal
  refine Finset.sum_congr rfl fun j hj => ?_
  exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _

theorem le_otherTotal {v : Values n} (hv : 0 ≤ v) {i j : Fin n}
    (hji : j ≠ i) : v j ≤ otherTotal i v := by
  exact Finset.single_le_sum (f := v) (fun k _ => hv k)
    (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

def effectivePrice (i : Fin n) (w : Values n) (a : Offer n) : ℝ :=
  a.2 - otherTotal i (fun j => w j * a.1 j)

theorem effectivePrice_bounds (i : Fin n) {w : Values n} (hw : 0 ≤ w)
    {a : Offer n} (ha : Feasible a) :
    a.2 - otherTotal i w ≤ effectivePrice i w a ∧ effectivePrice i w a ≤ a.2 := by
  unfold effectivePrice otherTotal
  constructor
  · apply sub_le_sub le_rfl
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_of_le_one_right (hw j) (ha.2 j).2
  · apply sub_le_self
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (ha.2 j).1

theorem utility_split (v : Values n) (i : Fin n) (a : Offer n) :
    utility v a = v i * a.1 i - effectivePrice i v a := by
  unfold utility effectivePrice otherTotal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

theorem effectivePrice_update (i : Fin n) (w : Values n) (t : ℝ) (a : Offer n) :
    effectivePrice i (Function.update w i t) a = effectivePrice i w a := by
  unfold effectivePrice otherTotal
  apply congrArg (fun z => a.2 - z)
  refine Finset.sum_congr rfl fun j hj => ?_
  change Function.update w i t j * a.1 j = w j * a.1 j
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem utility_update (w : Values n) (i : Fin n) (t : ℝ) (a : Offer n) :
    utility (Function.update w i t) a = t * a.1 i - effectivePrice i w a := by
  rw [utility_split _ i, Function.update_self, effectivePrice_update]

theorem capped_utility {v : Values n} (hv : 0 ≤ v) {a : Offer n}
    (ha : Feasible a) {i : Fin n} {c : ℝ} (hc : a.1 i ≤ c) :
    utility v a ≤ v i * c + otherTotal i v := by
  rw [utility_split _ i]
  linarith only [(effectivePrice_bounds i hv ha).1, ha.1,
    mul_le_mul_of_nonneg_left hc (hv i)]

/-- This measurable excess charge uses only the payment of the chosen
option. Subtracting the full value of the other goods bounds it above
by the positive part of the shifted effective price. -/
def tailExcess (f : Values n → Offer n) (i : Fin n) (H B : ℝ) :
    Values n → ℝ≥0∞ :=
  (postedEvent i H).indicator
    (fun v => ENNReal.ofReal ((f v).2 - otherTotal i v - B))

def tailOverhead (i : Fin n) (H B : ℝ) : Values n → ℝ≥0∞ :=
  (postedEvent i H).indicator
    (fun v => ENNReal.ofReal (B + otherTotal i (fun j => min (v j) (v i))))

theorem Implements.measurable_tailExcess {M : Set (Offer n)}
    {f : Values n → Offer n} (hf : Implements M f) (i : Fin n) (H B : ℝ) :
    Measurable (tailExcess f i H B) := by
  exact ((hf.payment_measurable.sub (measurable_otherTotal i)).sub
    measurable_const).ennreal_ofReal.indicator (measurableSet_postedEvent i H)

theorem measurable_tailOverhead (i : Fin n) (H B : ℝ) :
    Measurable (tailOverhead i H B) := by
  have hm : Measurable (fun v : Values n =>
      otherTotal i (fun j => min (v j) (v i))) := by
    exact measurable_real_sum (Finset.univ.erase i)
      (fun j (v : Values n) => min (v j) (v i))
      (fun j => (measurable_pi_apply j).min (measurable_pi_apply i))
  exact (measurable_const.add hm).ennreal_ofReal.indicator
    (measurableSet_postedEvent i H)

/-- Fix the other values and vary coordinate i according to its marginal
law. A cheap option a reserves its allocation on this coordinate. -/
theorem Implements.slice_tailExcess {S : Finset (Offer n)}
    {f : Values n → Offer n} (hf : Implements (↑S) f)
    (μ : Measure (Values n)) (i : Fin n) {H B : ℝ} (hH : 0 ≤ H)
    {a : Offer n} (ha : a ∈ S) (haB : a.2 ≤ B)
    (w : Values n) (hw : 0 ≤ w) :
    (∫⁻ v, tailExcess f i H B (Function.update w i (v i)) ∂μ) ≤
      ENNReal.ofReal (1 - a.1 i) * tailRevenue μ i H := by
  classical
  let y (v : Values n) := Function.update w i (v i)
  let q (v : Values n) := effectivePrice i w (f (y v))
  let T := S.image (effectivePrice i w)
  have hb (v : Values n) (hv : H ≤ v i) : Best (↑S) (y v) (f (y v)) := by
    apply hf.best
    intro j
    change 0 ≤ Function.update w i (v i) j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact hH.trans hv
    · rw [Function.update_of_ne hj]
      exact hw j
  have hs : (∫⁻ v in postedEvent i H, ENNReal.ofReal (q v - B) ∂μ) ≤
      ENNReal.ofReal (1 - a.1 i) * tailRevenue μ i H := by
    refine shifted_single_good_tail μ (measurable_pi_apply i)
      (B := B) (c := a.1 i) hH (R := tailRevenue μ i H)
      (fun s hs => postedRevenue_le_tailRevenue μ i hs)
      T (fun v => (f (y v)).1 i) q ?_ ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_image.mpr ⟨f (y v), (hb v hv).mem, rfl⟩
    · intro v hv
      exact ((hf.menu.feasible _ (hb v hv).mem).2 i).2
    · intro v hv
      have hu : utility (Function.update w i (v i)) a ≤
          utility (Function.update w i (v i)) (f (y v)) :=
        (hb v hv).optimal a ha
      simp only [utility_update] at hu
      have hq : effectivePrice i w a ≤ B :=
        (effectivePrice_bounds i hw (hf.menu.feasible a ha)).2.trans haB
      exact (sub_le_sub le_rfl hq).trans hu
    · intro v z hv hz
      have hu : utility (Function.update w i (v i)) (f (y z)) ≤
          utility (Function.update w i (v i)) (f (y v)) :=
        (hb v hv).optimal _ (hb z hz).mem
      simp only [utility_update] at hu
      exact hu
  refine le_trans ?_ hs
  rw [← lintegral_indicator (measurableSet_postedEvent i H)]
  apply lintegral_mono
  intro v
  change tailExcess f i H B (y v) ≤
    (postedEvent i H).indicator (fun z => ENNReal.ofReal (q z - B)) v
  have hmem : y v ∈ postedEvent i H ↔ H ≤ v i := by
    simp [y, postedEvent]
  unfold tailExcess
  by_cases hv : H ≤ v i
  · simp only [Set.indicator_of_mem (hmem.mpr hv),
      Set.indicator_of_mem (show v ∈ postedEvent i H from hv)]
    have he : otherTotal i (y v) = otherTotal i w := otherTotal_update i w (v i)
    rw [he]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub
      (effectivePrice_bounds i hw (hf.menu.feasible _ (hb v hv).mem)).1 le_rfl)
  · rw [Set.indicator_of_notMem (mt hmem.mp hv)]
    exact bot_le

/-- It suffices to sum charges over every large coordinate. A largest
coordinate alone covers the payment, even in the presence of ties. -/
theorem tail_payment_split (f : Values n → Offer n) (H B : ℝ) (v : Values n) :
    (tailRegion n H).indicator (fun y => ENNReal.ofReal (f y).2) v ≤
      ∑ i, (tailExcess f i H B v + tailOverhead i H B v) := by
  classical
  by_cases hv : v ∈ tailRegion n H
  · rw [Set.indicator_of_mem hv]
    obtain ⟨j, hj⟩ := hv
    obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ v
      ⟨j, Finset.mem_univ j⟩
    have hi : v ∈ postedEvent i H := hj.trans (hmax j (Finset.mem_univ j))
    have he : (fun k => min (v k) (v i)) = v := by
      funext k
      exact min_eq_left (hmax k (Finset.mem_univ k))
    have hdom : ENNReal.ofReal (f v).2 ≤
        tailExcess f i H B v + tailOverhead i H B v := by
      simp only [tailExcess, tailOverhead, Set.indicator_of_mem hi, he]
      calc
        ENNReal.ofReal (f v).2 = ENNReal.ofReal
            (((f v).2 - otherTotal i v - B) + (B + otherTotal i v)) := by
          apply congrArg ENNReal.ofReal
          ring
        _ ≤ _ := by apply ENNReal.ofReal_add_le
    refine hdom.trans ?_
    exact Finset.single_le_sum
      (f := fun k => tailExcess f k H B v + tailOverhead k H B v)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  · rw [Set.indicator_of_notMem hv]
    exact bot_le

theorem Implements.tail_payment_le {M : Set (Offer n)} {f : Values n → Offer n}
    (hf : Implements M f) (μ : Measure (Values n)) (H B : ℝ) :
    (∫⁻ v in tailRegion n H, ENNReal.ofReal (f v).2 ∂μ) ≤
      ∑ i, ((∫⁻ v, tailExcess f i H B v ∂μ) +
        (∫⁻ v, tailOverhead i H B v ∂μ)) := by
  rw [← lintegral_indicator (measurableSet_tailRegion n H)]
  calc
    _ ≤ ∫⁻ v, ∑ i, (tailExcess f i H B v + tailOverhead i H B v) ∂μ :=
      lintegral_mono (tail_payment_split f H B)
    _ = _ := lintegral_sum_pair μ Finset.univ
      (fun i => tailExcess f i H B) (fun i => tailOverhead i H B)
      (fun i => hf.measurable_tailExcess i H B)
      (fun i => measurable_tailOverhead i H B)

/-! Recovering tail revenue by adding single-item offers. -/

def singleOffer (i : Fin n) (p : ℝ) : Offer n :=
  (fun j => if j = i then 1 else 0, p)

theorem feasible_singleOffer (i : Fin n) {p : ℝ} (hp : 0 ≤ p) :
    Feasible (singleOffer i p) := by
  refine ⟨hp, ?_⟩
  intro j
  by_cases hj : j = i <;> simp [singleOffer, hj]

@[simp] theorem utility_singleOffer (v : Values n) (i : Fin n) (p : ℝ) :
    utility v (singleOffer i p) = v i - p := by
  unfold utility
  rw [Finset.sum_eq_single i]
  · simp [singleOffer]
  · intro j _ hj
    simp [singleOffer, hj]
  · simp

open scoped Classical in
def withSingles (S : Finset (Offer n)) (t : Finset (Fin n)) (q : Values n) :
    Finset (Offer n) :=
  S ∪ t.image (fun i => singleOffer i (q i))

theorem mem_withSingles {S : Finset (Offer n)} {t : Finset (Fin n)}
    {q : Values n} {a : Offer n} :
    a ∈ withSingles S t q ↔ a ∈ S ∨ ∃ i ∈ t, singleOffer i (q i) = a := by
  classical
  unfold withSingles
  rw [Finset.mem_union, Finset.mem_image]

theorem card_withSingles (S : Finset (Offer n)) (t : Finset (Fin n))
    (q : Values n) : (withSingles S t q).card ≤ S.card + n := by
  classical
  unfold withSingles
  refine (Finset.card_union_le _ _).trans (add_le_add le_rfl ?_)
  refine Finset.card_image_le.trans ?_
  simpa using Finset.card_le_univ t

theorem withSingles_menu {S : Finset (Offer n)}
    (hS : IsMenu (↑S : Set (Offer n))) (t : Finset (Fin n))
    (q : Values n) (hq : ∀ i, 0 ≤ q i) :
    IsMenu (↑(withSingles S t q) : Set (Offer n)) := by
  refine ⟨mem_withSingles.mpr (Or.inl hS.outside), ?_⟩
  intro a ha
  rcases mem_withSingles.mp ha with ha | ⟨i, _, rfl⟩
  · exact hS.feasible a ha
  · exact feasible_singleOffer i (hq i)

/-- A type strictly below all added prices has exactly the same maximizing
payment as before. -/
theorem Best.low_type_withSingles {S : Finset (Offer n)}
    {v : Values n} {a : Offer n} (ha : Best (↑S) v a)
    (hS : IsMenu (↑S : Set (Offer n))) {t : Finset (Fin n)} {q : Values n}
    (hsmall : ∀ i ∈ t, v i < q i) : Best (↑(withSingles S t q)) v a := by
  have hir : 0 ≤ utility v a := by
    simpa only [utility_zero] using ha.optimal 0 hS.outside
  have hneg (i : Fin n) (hi : i ∈ t) :
      utility v (singleOffer i (q i)) < utility v a := by
    rw [utility_singleOffer]
    exact (sub_neg.mpr (hsmall i hi)).trans_le hir
  refine ⟨mem_withSingles.mpr (Or.inl ha.mem), ?_, ?_⟩
  · intro b hb
    rcases mem_withSingles.mp hb with hb | ⟨i, hi, rfl⟩
    · exact ha.optimal b hb
    · exact (hneg i hi).le
  · intro b hb he
    rcases mem_withSingles.mp hb with hb | ⟨i, hi, rfl⟩
    · exact ha.ties b hb he
    · exact ((hneg i hi).ne he).elim

/-- Strictly beating the allocation cap and the sum of all other values
forces a purchase of the designated single-item option. -/
theorem Best.eq_single_of_gap {S : Finset (Offer n)} {t : Finset (Fin n)}
    {q v : Values n} {a : Offer n} (ha : Best (↑(withSingles S t q)) v a)
    (hM : IsMenu (↑(withSingles S t q) : Set (Offer n))) (hv : 0 ≤ v)
    (i : Fin n) (hi : i ∈ t) {c : ℝ} (hc : 0 ≤ c)
    (hcap : ∀ b ∈ S, b.1 i ≤ c)
    (hgap : v i * c + otherTotal i v < v i - q i) :
    a = singleOffer i (q i) := by
  have hwin := ha.optimal (singleOffer i (q i))
    (mem_withSingles.mpr (Or.inr ⟨i, hi, rfl⟩))
  rw [utility_singleOffer] at hwin
  have hcx : ¬ a.1 i ≤ c := by
    intro hle
    exact (not_le_of_gt hgap) (hwin.trans
      (capped_utility hv (hM.feasible _ ha.mem) hle))
  rcases mem_withSingles.mp ha.mem with h | ⟨j, _, rfl⟩
  · exact (hcx (hcap _ h)).elim
  · by_cases he : i = j
    · subst j
      rfl
    · exact (hcx (by simpa [singleOffer, he] using hc)).elim

def isolatedSale (i : Fin n) (s D : ℝ) : Set (Values n) :=
  postedEvent i s ∩ {v | otherTotal i v < D}

theorem measurableSet_isolatedSale (i : Fin n) (s D : ℝ) :
    MeasurableSet (isolatedSale i s D) := by
  exact (measurableSet_postedEvent i s).inter
    (measurableSet_lt (measurable_otherTotal i) measurable_const)

theorem isolated_excludes {v : Values n} (hv : 0 ≤ v) {i j : Fin n}
    {s t D : ℝ} (hi : v ∈ isolatedSale i s D) (ht : D ≤ t) (hji : j ≠ i) :
    v ∉ isolatedSale j t D := by
  intro hj
  have hjv : t ≤ v j := hj.1
  exact (not_le_of_gt hi.2) (ht.trans (hjv.trans (le_otherTotal hv hji)))

/-- The core contribution and all the disjoint purchase events can be
credited simultaneously in the expected revenue of the enlarged menu. -/
theorem withSingles_lower_bound {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {S : Finset (Offer n)}
    {f g : Values n → Offer n} (hf : Implements (↑S) f)
    (t : Finset (Fin n)) (q c s : Values n) (L D : ℝ)
    (hg : Implements (↑(withSingles S t q)) g)
    (hq : ∀ i, 0 ≤ q i) (hc : ∀ i, 0 ≤ c i)
    (hcap : ∀ i ∈ t, ∀ a ∈ S, a.1 i ≤ c i)
    (hsep : ∀ i ∈ t, L ≤ s i) (hD : ∀ i ∈ t, D ≤ s i)
    (hprice : ∀ i ∈ t, L < q i)
    (hgap : ∀ i ∈ t, ∀ v : Values n, 0 ≤ v → v ∈ isolatedSale i (s i) D →
      v i * c i + otherTotal i v < v i - q i) :
    (∫⁻ v in (tailRegion n L)ᶜ, ENNReal.ofReal (f v).2 ∂μ) +
      (∑ i ∈ t, ENNReal.ofReal (q i) * μ (isolatedSale i (s i) D)) ≤
        revenue μ g := by
  classical
  let A := (tailRegion n L)ᶜ
  let E (i : Fin n) := isolatedSale i (s i) D
  have hA : MeasurableSet A := (measurableSet_tailRegion n L).compl
  have hE (i : Fin n) : MeasurableSet (E i) := measurableSet_isolatedSale i (s i) D
  have hm : Measurable (A.indicator (fun v => ENNReal.ofReal (f v).2)) :=
    hf.payment_measurable.ennreal_ofReal.indicator hA
  have hpoint (v : Values n) (hv : 0 ≤ v) :
      A.indicator (fun y => ENNReal.ofReal (f y).2) v +
        ENNReal.ofReal (∑ i ∈ t, (E i).indicator (fun _ => q i) v) ≤
          ENNReal.ofReal (g v).2 := by
    by_cases hex : ∃ i ∈ t, v ∈ E i
    · obtain ⟨i, hi, hvi⟩ := hex
      have he : v ∉ A := by
        intro h
        exact h (show v ∈ tailRegion n L from ⟨i, (hsep i hi).trans hvi.1⟩)
      have hsum : (∑ j ∈ t, (E j).indicator (fun _ => q j) v) = q i := by
        rw [Finset.sum_eq_single_of_mem i hi]
        · exact Set.indicator_of_mem hvi _
        · intro j hj hji
          have hn : v ∉ E j := isolated_excludes hv hvi (hD j hj) hji
          exact Set.indicator_of_notMem hn _
      have hw := (hg.best v hv).eq_single_of_gap hg.menu hv i hi (hc i)
        (hcap i hi) (hgap i hi v hv hvi)
      simp only [Set.indicator_of_notMem he, zero_add, hsum, hw, singleOffer, le_refl]
    · have hsum : (∑ j ∈ t, (E j).indicator (fun _ => q j) v) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hn : v ∉ E j := fun he => hex ⟨j, hj, he⟩
        exact Set.indicator_of_notMem hn _
      rw [hsum, ENNReal.ofReal_zero, add_zero]
      by_cases hlow : v ∈ A
      · have hsmall (i : Fin n) (hi : i ∈ t) : v i < q i := by
          have hlt : v i < L := lt_of_not_ge (fun h => hlow ⟨i, h⟩)
          exact hlt.trans (hprice i hi)
        have heq := ((hf.best v hv).low_type_withSingles hf.menu hsmall).payment_eq
          (hg.best v hv)
        simp only [Set.indicator_of_mem hlow, heq, le_refl]
      · rw [Set.indicator_of_notMem hlow]
        exact bot_le
  change (∫⁻ v in A, ENNReal.ofReal (f v).2 ∂μ) +
    (∑ i ∈ t, ENNReal.ofReal (q i) * μ (E i)) ≤ revenue μ g
  rw [← lintegral_indicator hA, ← lintegral_charges μ t E q hE hq,
    ← lintegral_add_left hm]
  exact lintegral_mono_ae (hμ.mono fun v hv => hpoint v hv)

def residualPrices (τ : ℝ) (c s : Values n) : Values n :=
  fun i => (1 - τ) * (1 - c i) * s i

/-- The candidate's actual tail prices satisfy the strict utility gap on
the prescribed isolated events. The number of added options is at most n. -/
theorem recover_tail_menu {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {S : Finset (Offer n)} {f : Values n → Offer n}
    (hf : Implements (↑S) f) (c s : Values n) (t : Finset (Fin n))
    {τ L H : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hL : 0 ≤ L) (hLH : L < H)
    (hprice : L < (1 - τ) * τ * H)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (hcap : ∀ a ∈ S, ∀ i, a.1 i ≤ c i)
    (hs : ∀ i, H ≤ s i) (ht : ∀ i ∈ t, τ ≤ 1 - c i) :
    ∃ (T : Finset (Offer n)) (g : Values n → Offer n),
      Implements (↑T) g ∧ T.card ≤ S.card + n ∧
      (∫⁻ v in (tailRegion n L)ᶜ, ENNReal.ofReal (f v).2 ∂μ) +
        (∑ i ∈ t, ENNReal.ofReal (residualPrices τ c s i) *
          μ (isolatedSale i (s i) (τ ^ 2 * H))) ≤ revenue μ g := by
  let q := residualPrices τ c s
  have hH : 0 ≤ H := hL.trans hLH.le
  have hq (i : Fin n) : 0 ≤ q i :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hτ1) (sub_nonneg.mpr (hc i).2))
      (hH.trans (hs i))
  have hτ2 : τ ^ 2 ≤ 1 := by
    rw [pow_two]
    exact (mul_le_of_le_one_right hτ.le hτ1).trans hτ1
  have hD : τ ^ 2 * H ≤ H := mul_le_of_le_one_left hH hτ2
  obtain ⟨g, hg⟩ := finite_implementation (withSingles S t q)
    (withSingles_menu hf.menu t q hq)
  refine ⟨withSingles S t q, g, hg, card_withSingles S t q, ?_⟩
  refine withSingles_lower_bound hμ hf t q c s L (τ ^ 2 * H) hg hq
    (fun i => (hc i).1) (fun i _ a ha => hcap a ha i)
    (fun i _ => hLH.le.trans (hs i)) (fun i _ => hD.trans (hs i)) ?_ ?_
  · intro i hi
    exact hprice.trans_le (mul_le_mul
      (mul_le_mul_of_nonneg_left (ht i hi) (sub_nonneg.mpr hτ1))
      (hs i) hH (mul_nonneg (sub_nonneg.mpr hτ1) (sub_nonneg.mpr (hc i).2)))
  · intro i hi v _ hvi
    have hm : τ ^ 2 * H ≤ τ * ((1 - c i) * s i) := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (ht i hi) (hs i) hH (sub_nonneg.mpr (hc i).2)) hτ.le
    have hn := mul_nonneg (sub_nonneg.mpr (hc i).2)
      (sub_nonneg.mpr (show s i ≤ v i from hvi.1))
    have hv' : otherTotal i v < τ ^ 2 * H := hvi.2
    change v i * c i + otherTotal i v < v i - (1 - τ) * (1 - c i) * s i
    linarith only [hm, hn, hv']

end FE171



namespace FE171

open Filter

variable {n : ℕ}

/-! Independent replacement of a coordinate. The replacement draw can be
integrated against the original joint law, so no conditional densities or
atomlessness assumptions are needed. -/

section Resampling

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β]

theorem lintegral_independent_pair {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y μ) (F : α × β → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F (X w, Y w) ∂μ) = ∫⁻ w, ∫⁻ v, F (X w, Y v) ∂μ ∂μ := by
  have hmap : μ.map (fun w => (X w, Y w)) = (μ.map X).prod (μ.map Y) := by
    exact hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  calc
    _ = ∫⁻ z, F z ∂(μ.map (fun w => (X w, Y w))) :=
      (lintegral_map hF (hX.prodMk hY)).symm
    _ = ∫⁻ x, ∫⁻ y, F (x, y) ∂(μ.map Y) ∂(μ.map X) := by
      rw [hmap]
      exact lintegral_prod F hF.aemeasurable
    _ = _ := by
      have hm : Measurable (fun x => ∫⁻ y, F (x, y) ∂(μ.map Y)) :=
        hF.lintegral_prod_right'
      rw [lintegral_map hm hX]
      apply lintegral_congr_ae
      refine Eventually.of_forall fun w => ?_
      have he : Measurable (fun y => F (X w, y)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      exact lintegral_map he hY

end Resampling

theorem lintegral_resample {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (i : Fin n) {F : Values n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, F v ∂μ) =
      ∫⁻ w, ∫⁻ v, F (Function.update w i (v i)) ∂μ ∂μ := by
  classical
  let s := Finset.univ.erase i
  let t : Finset (Fin n) := {i}
  let X (v : Values n) (j : ↥s) := v j.val
  let Y (v : Values n) (j : ↥t) := v j.val
  have hX : Measurable X := by
    apply Measurable.of_eval
    intro j
    exact measurable_pi_apply j.val
  have hY : Measurable Y := by
    apply Measurable.of_eval
    intro j
    exact measurable_pi_apply j.val
  have hd : Disjoint s t := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hji
    exact (Finset.mem_erase.mp hj).1 (Finset.mem_singleton.mp hji)
  have hcoord : ∀ j : Fin n, Measurable (fun v : Values n => v j) :=
    fun j => measurable_pi_apply j
  have hXY : IndepFun X Y μ := by
    unfold X Y
    apply hind.indepFun_finset <;> first | exact hd | exact hcoord
  have hi : i ∈ t := Finset.mem_singleton_self i
  let glue (z : (↥s → ℝ) × (↥t → ℝ)) (j : Fin n) : ℝ :=
    if hj : j = i then z.2 ⟨i, hi⟩
    else z.1 ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
  have hg : Measurable glue := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j = i
    · simp only [glue, dif_pos hj]
      exact (measurable_pi_apply (⟨i, hi⟩ : ↥t)).comp measurable_snd
    · simp only [glue, dif_neg hj]
      exact (measurable_pi_apply
        (⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩ : ↥s)).comp measurable_fst
  have hglue (w v : Values n) : glue (X w, Y v) = Function.update w i (v i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [glue, Y]
    · simp [glue, X, hj]
  have hdiag (v : Values n) : glue (X v, Y v) = v := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [glue, Y]
    · simp [glue, X, hj]
  calc
    _ = ∫⁻ v, F (glue (X v, Y v)) ∂μ := by simp only [hdiag]
    _ = ∫⁻ w, ∫⁻ v, F (glue (X w, Y v)) ∂μ ∂μ :=
      lintegral_independent_pair hX hY hXY (fun z => F (glue z)) (hF.comp hg)
    _ = _ := by simp only [hglue]

/-- An event unaffected by coordinate i is independent of every measurable
nonnegative charge that depends only on coordinate i. -/
theorem setLIntegral_off_coordinate {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (i : Fin n) {E : Set (Values n)} (hE : MeasurableSet E)
    (he : ∀ w : Values n, ∀ r : ℝ, Function.update w i r ∈ E ↔ w ∈ E)
    {F : Values n → ℝ≥0∞} (hF : Measurable F)
    (hf : ∀ w v : Values n, F (Function.update w i (v i)) = F v) :
    (∫⁻ v in E, F v ∂μ) = (∫⁻ v, F v ∂μ) * μ E := by
  have hpt (w v : Values n) :
      E.indicator F (Function.update w i (v i)) = E.indicator (fun _ => F v) w := by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem ((he w (v i)).mpr hw), Set.indicator_of_mem hw, hf]
    · rw [Set.indicator_of_notMem (mt (he w (v i)).mp hw),
        Set.indicator_of_notMem hw]
  rw [← lintegral_indicator hE, lintegral_resample hind i (hF.indicator hE)]
  calc
    _ = ∫⁻ w, E.indicator (fun _ => (∫⁻ v, F v ∂μ)) w ∂μ := by
      apply lintegral_congr_ae
      refine Eventually.of_forall fun w => ?_
      simp only [hpt]
      by_cases hw : w ∈ E <;> simp [hw]
    _ = _ := by rw [lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ]

/-- Integrating the effective-price inequality over the remaining goods
turns the one-dimensional bound into a bound for the original law. -/
theorem Implements.tailExcess_le {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    {S : Finset (Offer n)} {f : Values n → Offer n} (hf : Implements (↑S) f)
    (i : Fin n) {H B : ℝ} (hH : 0 ≤ H) {a : Offer n} (ha : a ∈ S)
    (haB : a.2 ≤ B) :
    (∫⁻ v, tailExcess f i H B v ∂μ) ≤
      ENNReal.ofReal (1 - a.1 i) * tailRevenue μ i H := by
  rw [lintegral_resample hind i (hf.measurable_tailExcess i H B)]
  calc
    _ ≤ ∫⁻ _w, ENNReal.ofReal (1 - a.1 i) * tailRevenue μ i H ∂μ := by
      apply lintegral_mono_ae
      exact hμ.mono fun w hw => hf.slice_tailExcess μ i hH ha haB w hw
    _ = _ := by simp

theorem Implements.tail_upper {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    {S : Finset (Offer n)} {f : Values n → Offer n} (hf : Implements (↑S) f)
    {H B : ℝ} (hH : 0 ≤ H) (c : Values n)
    (hbase : ∀ i, ∃ a ∈ S, a.2 ≤ B ∧ a.1 i = c i) :
    (∫⁻ v in tailRegion n H, ENNReal.ofReal (f v).2 ∂μ) ≤
      residualRevenue μ c H + ∑ i, ∫⁻ v, tailOverhead i H B v ∂μ := by
  refine (hf.tail_payment_le μ H B).trans ?_
  unfold residualRevenue
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => add_le_add ?_ le_rfl
  obtain ⟨a, ha, haB, heq⟩ := hbase i
  rw [← heq]
  exact hf.tailExcess_le hμ hind i hH ha haB

/-! A bundle price controls the sum of the other goods. This estimate also
works for laws with infinite expected welfare. -/

def bundleEvent (n : ℕ) (p : ℝ) : Set (Values n) :=
  {v | p ≤ ∑ i, v i}

theorem measurableSet_bundleEvent (n : ℕ) (p : ℝ) :
    MeasurableSet (bundleEvent n p) := by
  exact measurableSet_le measurable_const
    (measurable_real_sum Finset.univ (fun i (v : Values n) => v i)
      (fun i => measurable_pi_apply i))

def bundleDirect (p : ℝ) (v : Values n) : Offer n :=
  (bundleEvent n p).indicator (fun _ => ((fun _ => 1), p)) v

theorem utility_bundleDirect (p : ℝ) (v w : Values n) :
    utility v (bundleDirect p w) =
      (bundleEvent n p).indicator (fun _ => (∑ i, v i) - p) w := by
  by_cases hw : w ∈ bundleEvent n p
  · simp [bundleDirect, hw, utility]
  · simp [bundleDirect, hw]

theorem bundleDirect_truthful {p : ℝ} (hp : 0 ≤ p) :
    TruthfulIR (bundleDirect (n := n) p) := by
  have hwin (v : Values n) : 0 ≤ utility v (bundleDirect p v) ∧
      (∑ i, v i) - p ≤ utility v (bundleDirect p v) := by
    rw [utility_bundleDirect]
    by_cases hv : v ∈ bundleEvent n p
    · rw [Set.indicator_of_mem hv]
      exact ⟨sub_nonneg.mpr hv, le_rfl⟩
    · rw [Set.indicator_of_notMem hv]
      have hlt : (∑ i, v i) < p := lt_of_not_ge hv
      exact ⟨le_rfl, sub_nonpos.mpr hlt.le⟩
  refine ⟨?_, fun v _ => (hwin v).1, ?_, ?_⟩
  · intro v _
    unfold bundleDirect
    by_cases hv : v ∈ bundleEvent n p
    · rw [Set.indicator_of_mem hv]
      exact ⟨hp, fun _ => ⟨zero_le_one, le_rfl⟩⟩
    · rw [Set.indicator_of_notMem hv]
      simp [Feasible]
  · intro v w _ _
    rw [utility_bundleDirect p v w]
    by_cases hw : w ∈ bundleEvent n p
    · rw [Set.indicator_of_mem hw]
      exact (hwin v).2
    · rw [Set.indicator_of_notMem hw]
      exact (hwin v).1
  · have he : (fun v : Values n => (bundleDirect p v).2) =
        (bundleEvent n p).indicator (fun _ => p) := by
      funext v
      by_cases hv : v ∈ bundleEvent n p <;> simp [bundleDirect, hv]
    rw [he]
    exact measurable_const.indicator (measurableSet_bundleEvent n p)

theorem bundle_price_bound {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal p * μ (bundleEvent n p) ≤ opt μ := by
  have he : (fun v : Values n => ENNReal.ofReal (bundleDirect p v).2) =
      (bundleEvent n p).indicator (fun _ => ENNReal.ofReal p) := by
    funext v
    by_cases hv : v ∈ bundleEvent n p <;> simp [bundleDirect, hv]
  calc
    _ = revenue μ (bundleDirect p) := by
      unfold revenue
      rw [he, lintegral_indicator (measurableSet_bundleEvent n p),
        lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := ((bundleDirect_truthful hp).revenue_le_finiteOpt hμ).trans
      (finiteOpt_le_opt μ)

def othersLow (i : Fin n) (D : ℝ) : Set (Values n) :=
  {v | otherTotal i v < D}

theorem measurableSet_othersLow (i : Fin n) (D : ℝ) :
    MeasurableSet (othersLow i D) := by
  exact measurableSet_lt (measurable_otherTotal i) measurable_const

theorem othersLow_update (i : Fin n) (D : ℝ) (w : Values n) (r : ℝ) :
    Function.update w i r ∈ othersLow i D ↔ w ∈ othersLow i D := by
  change otherTotal i (Function.update w i r) < D ↔ otherTotal i w < D
  rw [otherTotal_update]

theorem otherTotal_le_sum {v : Values n} (hv : 0 ≤ v) (i : Fin n) :
    otherTotal i v ≤ ∑ j, v j := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => hv j)

theorem others_high_bound {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) (i : Fin n) {D : ℝ} (hD : 0 ≤ D) :
    ENNReal.ofReal D * μ (othersLow i D)ᶜ ≤ opt μ := by
  have hm : μ (othersLow i D)ᶜ ≤ μ (bundleEvent n D) := by
    apply measure_mono_ae
    refine hμ.mono fun v hv => ?_
    intro h
    have hlarge : D ≤ otherTotal i v := le_of_not_gt h
    exact hlarge.trans (otherTotal_le_sum hv i)
  exact (mul_le_mul_of_nonneg_left hm bot_le).trans (bundle_price_bound hμ hD)

theorem cancel_positive_real {a b : ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (h : ENNReal.ofReal r * a ≤ ENNReal.ofReal r * b) : a ≤ b := by
  have hn : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hm := mul_le_mul_of_nonneg_left h
    (show (0 : ℝ≥0∞) ≤ (ENNReal.ofReal r)⁻¹ from bot_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top,
    one_mul] using hm

theorem others_high_probability {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {D : ℝ} (hD : 0 < D) {a : ℝ≥0∞}
    (hbound : opt μ ≤ ENNReal.ofReal D * a) (i : Fin n) :
    μ (othersLow i D)ᶜ ≤ a := by
  exact cancel_positive_real hD ((others_high_bound hμ i hD.le).trans hbound)

theorem others_low_probability {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {D τ : ℝ} (hD : 0 < D) (hτ : 0 ≤ τ)
    (hbound : opt μ ≤ ENNReal.ofReal D * ENNReal.ofReal τ) (i : Fin n) :
    ENNReal.ofReal (1 - τ) ≤ μ (othersLow i D) := by
  rw [ENNReal.ofReal_sub (1 : ℝ) hτ, ENNReal.ofReal_one, tsub_le_iff_right]
  calc
    (1 : ℝ≥0∞) = μ (othersLow i D ∪ (othersLow i D)ᶜ) := by simp
    _ ≤ μ (othersLow i D) + μ (othersLow i D)ᶜ := measure_union_le _ _
    _ ≤ _ := add_le_add le_rfl (others_high_probability hμ hD hbound i)

/-- The isolated-purchase event factors exactly, including atoms at s.
The strict upper bound on the other coordinates is preserved. -/
theorem isolatedSale_probability {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (i : Fin n) (s D : ℝ) :
    μ (isolatedSale i s D) = μ (postedEvent i s) * μ (othersLow i D) := by
  let F := (postedEvent i s).indicator (fun _ => (1 : ℝ≥0∞))
  have hp := measurableSet_postedEvent i s
  have hm : Measurable F := measurable_const.indicator hp
  have hf (w v : Values n) : F (Function.update w i (v i)) = F v := by
    have he : Function.update w i (v i) ∈ postedEvent i s ↔ v ∈ postedEvent i s := by
      simp [postedEvent]
    by_cases hv : v ∈ postedEvent i s
    · simp only [F, Set.indicator_of_mem (he.mpr hv), Set.indicator_of_mem hv]
    · simp only [F, Set.indicator_of_notMem (mt he.mp hv), Set.indicator_of_notMem hv]
  have h := setLIntegral_off_coordinate hind i (measurableSet_othersLow i D)
    (othersLow_update i D) hm hf
  unfold F at h
  simp only [lintegral_indicator hp, lintegral_const, Measure.restrict_apply_univ,
    Measure.restrict_apply hp, one_mul] at h
  exact h

theorem isolatedSale_probability_lower {μ : Measure (Values n)}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    {D τ : ℝ} (hD : 0 < D) (hτ : 0 ≤ τ)
    (hbound : opt μ ≤ ENNReal.ofReal D * ENNReal.ofReal τ)
    (i : Fin n) (s : ℝ) :
    μ (postedEvent i s) * ENNReal.ofReal (1 - τ) ≤ μ (isolatedSale i s D) := by
  rw [isolatedSale_probability hind]
  exact mul_le_mul_of_nonneg_left (others_low_probability hμ hD hτ hbound i) bot_le

/-! The expected revenue guarantee for the tail menu. -/

theorem exists_residual_prices_add {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) (hfin : opt μ < ⊤)
    (c : Values n) (hc : ∀ i, 0 ≤ c i) {H δ : ℝ} (hH : 0 ≤ H) (hδ : 0 < δ) :
    ∃ s : Values n, (∀ i, H ≤ s i) ∧
      residualRevenue μ c H ≤
        (∑ i, ENNReal.ofReal (1 - c i) * postedRevenue μ i (s i)) + ENNReal.ofReal δ := by
  let x := residualRevenue μ c H
  have hx : x ≠ ⊤ := (lt_of_le_of_lt (residualRevenue_le_opt hμ hH hc) hfin).ne
  by_cases hsmall : x.toReal ≤ δ
  · refine ⟨fun _ => H, fun _ => le_rfl, ?_⟩
    have hle : x ≤ ENNReal.ofReal δ := by
      calc
        x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hsmall
    calc
      x = 0 + x := (zero_add _).symm
      _ ≤ _ := add_le_add bot_le hle
  · have hlt : δ < x.toReal := lt_of_not_ge hsmall
    have hr : ENNReal.ofReal (x.toReal - δ) < x := by
      apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hx).mp
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le)]
      exact sub_lt_self _ hδ
    obtain ⟨s, hs, hrev⟩ := exists_residual_prices μ c H hr
    refine ⟨s, hs, ?_⟩
    calc
      x = ENNReal.ofReal ((x.toReal - δ) + δ) := by
        rw [sub_add_cancel, ENNReal.ofReal_toReal hx]
      _ ≤ ENNReal.ofReal (x.toReal - δ) + ENNReal.ofReal δ :=
        ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add hrev.le le_rfl

/-- Both losses on a retained coordinate, from the price discount and
from interference, are together at most twice τ times its tail revenue.
A skipped coordinate already has residual allocation below τ. -/
theorem residual_isolated_sum {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (c s : Values n) {H D τ : ℝ} (hH : 0 ≤ H) (hD : 0 < D)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hbound : opt μ ≤ ENNReal.ofReal D * ENNReal.ofReal τ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hs : ∀ i, H ≤ s i) :
    (∑ i, ENNReal.ofReal (1 - c i) * postedRevenue μ i (s i)) ≤
      (∑ i ∈ Finset.univ.filter (fun i => τ ≤ 1 - c i),
        ENNReal.ofReal (residualPrices τ c s i) * μ (isolatedSale i (s i) D)) +
      ENNReal.ofReal (2 * τ) * opt μ := by
  classical
  let A (i : Fin n) := ENNReal.ofReal (1 - c i) * postedRevenue μ i (s i)
  let P (i : Fin n) :=
    ENNReal.ofReal (residualPrices τ c s i) * μ (isolatedSale i (s i) D)
  let R (i : Fin n) := tailRevenue μ i H
  let u := ENNReal.ofReal (1 - τ)
  have hu : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
  have hfac : (1 : ℝ≥0∞) ≤ u * u + ENNReal.ofReal (2 * τ) := by
    unfold u
    rw [← ENNReal.ofReal_mul hu,
      ← ENNReal.ofReal_add (mul_nonneg hu hu) (mul_nonneg zero_le_two hτ),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [sq_nonneg τ])
  have hA (i : Fin n) : A i ≤ R i := by
    have hle : ENNReal.ofReal (1 - c i) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (hc i).1)
    calc
      A i ≤ postedRevenue μ i (s i) := mul_le_of_le_one_left bot_le hle
      _ ≤ R i := postedRevenue_le_tailRevenue μ i (hs i)
  have hmain (i : Fin n) : u * u * A i ≤ P i := by
    have hi : 0 ≤ 1 - c i := sub_nonneg.mpr (hc i).2
    have hprob := isolatedSale_probability_lower hμ hind hD hτ hbound i (s i)
    unfold P residualPrices
    rw [ENNReal.ofReal_mul (mul_nonneg hu hi), ENNReal.ofReal_mul hu]
    calc
      u * u * A i =
          (ENNReal.ofReal (1 - τ) * ENNReal.ofReal (1 - c i) * ENNReal.ofReal (s i)) *
          (μ (postedEvent i (s i)) * ENNReal.ofReal (1 - τ)) := by
        unfold u A postedRevenue
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hprob bot_le
  have hpt (i : Fin n) : A i ≤
      (if τ ≤ 1 - c i then P i else 0) + ENNReal.ofReal (2 * τ) * R i := by
    by_cases hi : τ ≤ 1 - c i
    · rw [if_pos hi]
      calc
        A i = 1 * A i := (one_mul _).symm
        _ ≤ (u * u + ENNReal.ofReal (2 * τ)) * A i :=
          mul_le_mul_of_nonneg_right hfac bot_le
        _ = u * u * A i + ENNReal.ofReal (2 * τ) * A i := add_mul _ _ _
        _ ≤ _ := add_le_add (hmain i) (mul_le_mul_of_nonneg_left (hA i) bot_le)
    · rw [if_neg hi, zero_add]
      have hle : 1 - c i ≤ 2 * τ := by
        have hlt := lt_of_not_ge hi
        linarith only [hlt, hτ]
      exact mul_le_mul (ENNReal.ofReal_le_ofReal hle)
        (postedRevenue_le_tailRevenue μ i (hs i)) bot_le bot_le
  calc
    (∑ i, A i) ≤ ∑ i, ((if τ ≤ 1 - c i then P i else 0) +
        ENNReal.ofReal (2 * τ) * R i) := Finset.sum_le_sum fun i _ => hpt i
    _ = (∑ i ∈ Finset.univ.filter (fun i => τ ≤ 1 - c i), P i) +
        ENNReal.ofReal (2 * τ) * (∑ i, R i) := by
      rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sum_tailRevenue_le_opt hμ hH) bot_le)

def coreRevenue (μ : Measure (Values n)) (f : Values n → Offer n) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in (tailRegion n L)ᶜ, ENNReal.ofReal (f v).2 ∂μ

/-- The bounded menu is arbitrary except for its allocation caps. This
result combines price approximation, independent isolation, and the
simultaneous addition of the single-item options. -/
theorem recover_residual_revenue {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (hfin : opt μ < ⊤) {S : Finset (Offer n)} {f : Values n → Offer n}
    (hf : Implements (↑S) f) (c : Values n) {τ L H δ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hL : 0 ≤ L) (hLH : L < H)
    (hprice : L < (1 - τ) * τ * H) (hδ : 0 < δ)
    (hbound : opt μ ≤ ENNReal.ofReal (τ ^ 2 * H) * ENNReal.ofReal τ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (hcap : ∀ a ∈ S, ∀ i, a.1 i ≤ c i) :
    ∃ (T : Finset (Offer n)) (g : Values n → Offer n),
      Implements (↑T) g ∧ T.card ≤ S.card + n ∧
      coreRevenue μ f L + residualRevenue μ c H ≤
        revenue μ g + ENNReal.ofReal (2 * τ) * opt μ + ENNReal.ofReal δ := by
  classical
  have hH : 0 < H := lt_of_le_of_lt hL hLH
  have hD : 0 < τ ^ 2 * H := mul_pos (pow_pos hτ _) hH
  obtain ⟨s, hs, happ⟩ := exists_residual_prices_add hμ hfin c
    (fun i => (hc i).1) hH.le hδ
  let t := Finset.univ.filter (fun i => τ ≤ 1 - c i)
  have ht : ∀ i ∈ t, τ ≤ 1 - c i := fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨T, g, hg, hcard, hrev⟩ := recover_tail_menu hμ hf c s t hτ hτ1 hL hLH
    hprice hc hcap hs ht
  have hsum := residual_isolated_sum hμ hind c s hH.le hD hτ.le hτ1 hbound hc hs
  let P := ∑ i ∈ t, ENNReal.ofReal (residualPrices τ c s i) *
    μ (isolatedSale i (s i) (τ ^ 2 * H))
  have hP : coreRevenue μ f L + P ≤ revenue μ g := hrev
  have hres : residualRevenue μ c H ≤
      (P + ENNReal.ofReal (2 * τ) * opt μ) + ENNReal.ofReal δ :=
    happ.trans (add_le_add hsum le_rfl)
  refine ⟨T, g, hg, hcard, ?_⟩
  calc
    _ ≤ coreRevenue μ f L + ((P + ENNReal.ofReal (2 * τ) * opt μ) +
        ENNReal.ofReal δ) := add_le_add le_rfl hres
    _ = ((coreRevenue μ f L + P) + ENNReal.ofReal (2 * τ) * opt μ) +
        ENNReal.ofReal δ := by simp only [add_assoc]
    _ ≤ _ := add_le_add (add_le_add hP le_rfl) le_rfl

/-! Capped first moments from independence and bundle prices. We first
credit each capped coordinate only when the other goods have small total
value. If any coordinate is credited, the capped sum is at most D + L.
This gives a linear bound, improved to a square-root bound by splitting
at an intermediate threshold. -/

section SumHelpers

variable {ι Ω : Type*} [MeasurableSpace Ω]

theorem lintegral_finite_charges (μ : Measure Ω) (t : Finset ι)
    (F : ι → Ω → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ w, ∑ i ∈ t, F i w ∂μ) = ∑ i ∈ t, ∫⁻ w, F i w ∂μ := by
  simpa using lintegral_sum_pair μ t F (fun _ _ => 0) hF (fun _ => measurable_const)

theorem ofReal_finite_sum (t : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ENNReal.ofReal (∑ i ∈ t, x i) = ∑ i ∈ t, ENNReal.ofReal (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, ENNReal.ofReal_add (hx i)
      (Finset.sum_nonneg fun j _ => hx j), ih, Finset.sum_insert hi]

end SumHelpers

def clipped (i : Fin n) (L : ℝ) (v : Values n) : ℝ≥0∞ :=
  ENNReal.ofReal (min (v i) L)

theorem measurable_clipped (i : Fin n) (L : ℝ) : Measurable (clipped i L) := by
  exact ((measurable_pi_apply i).min measurable_const).ennreal_ofReal

theorem clipped_update (i : Fin n) (L : ℝ) (w v : Values n) :
    clipped i L (Function.update w i (v i)) = clipped i L v := by
  simp [clipped]

def clippedMean (μ : Measure (Values n)) (L : ℝ) : ℝ≥0∞ :=
  ∑ i, ∫⁻ v, clipped i L v ∂μ

theorem lintegral_clipped_sum (μ : Measure (Values n)) (L : ℝ) :
    (∫⁻ v, ∑ i, clipped i L v ∂μ) = clippedMean μ L := by
  exact lintegral_finite_charges μ Finset.univ (fun i => clipped i L)
    (fun i => measurable_clipped i L)

theorem clipped_sum_of_othersLow {v : Values n} (hv : 0 ≤ v)
    {i : Fin n} {D : ℝ} (hi : v ∈ othersLow i D) (L : ℝ) :
    (∑ j, clipped j L v) ≤ ENNReal.ofReal L + ENNReal.ofReal D := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine add_le_add (ENNReal.ofReal_le_ofReal (min_le_right (v i) L)) ?_
  have hD : otherTotal i v < D := hi
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (v j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact ENNReal.ofReal_le_ofReal (min_le_left (v j) L)
    _ = ENNReal.ofReal (otherTotal i v) :=
      (ofReal_finite_sum (Finset.univ.erase i) v (fun j => hv j)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hD.le

theorem clippedMean_mul_le {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (L D : ℝ) (a : ℝ≥0∞) (ha : ∀ i : Fin n, a ≤ μ (othersLow i D)) :
    clippedMean μ L * a ≤ ENNReal.ofReal L + ENNReal.ofReal D := by
  let F (i : Fin n) := (othersLow i D).indicator (clipped i L)
  have hm (i : Fin n) : Measurable (F i) :=
    (measurable_clipped i L).indicator (measurableSet_othersLow i D)
  have hcharge (i : Fin n) : (∫⁻ v, clipped i L v ∂μ) * a ≤ ∫⁻ v, F i v ∂μ := by
    unfold F
    rw [lintegral_indicator (measurableSet_othersLow i D),
      setLIntegral_off_coordinate hind i (measurableSet_othersLow i D)
        (othersLow_update i D) (measurable_clipped i L) (clipped_update i L)]
    exact mul_le_mul_of_nonneg_left (ha i) bot_le
  have hpoint (v : Values n) (hv : 0 ≤ v) :
      (∑ i, F i v) ≤ ENNReal.ofReal L + ENNReal.ofReal D := by
    by_cases hex : ∃ i : Fin n, v ∈ othersLow i D
    · obtain ⟨i, hi⟩ := hex
      refine le_trans ?_ (clipped_sum_of_othersLow hv hi L)
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : v ∈ othersLow j D
      · simp only [F, Set.indicator_of_mem hj, le_refl]
      · simp [F, hj]
    · have he : (∑ i, F i v) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        exact Set.indicator_of_notMem (fun hi => hex ⟨i, hi⟩) _
      rw [he]
      exact bot_le
  calc
    clippedMean μ L * a = ∑ i, (∫⁻ v, clipped i L v ∂μ) * a := by
      unfold clippedMean
      rw [Finset.sum_mul]
    _ ≤ ∑ i, ∫⁻ v, F i v ∂μ := Finset.sum_le_sum fun i _ => hcharge i
    _ = ∫⁻ v, ∑ i, F i v ∂μ := (lintegral_finite_charges μ Finset.univ F hm).symm
    _ ≤ ∫⁻ _v, ENNReal.ofReal L + ENNReal.ofReal D ∂μ := by
      exact lintegral_mono_ae (hμ.mono fun v hv => hpoint v hv)
    _ = _ := by simp

theorem clippedMean_linear {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (hopt : opt μ ≤ 1) {L : ℝ} (hL : 0 ≤ L) :
    clippedMean μ L ≤ ENNReal.ofReal (2 * (L + 2)) := by
  have he : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_mul zero_le_two]
    norm_num
  have hbound : opt μ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) :=
    hopt.trans he.ge
  have hprob := others_low_probability hμ (D := 2) (τ := 1 / 2)
    (by norm_num) (by norm_num) hbound
  have hhalf : (0 : ℝ) < 1 - 1 / 2 := by norm_num
  have hm := clippedMean_mul_le hμ hind L 2 (ENNReal.ofReal (1 - 1 / 2)) hprob
  apply cancel_positive_real hhalf
  rw [mul_comm (ENNReal.ofReal (1 - 1 / 2)) (clippedMean μ L)]
  refine hm.trans ?_
  rw [← ENNReal.ofReal_add hL zero_le_two, ← ENNReal.ofReal_mul hhalf.le]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- A sublinear bound sufficient for truncating the low-valued part of
the law. The threshold is parameterized by its square root. -/
theorem clippedMean_square {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (hopt : opt μ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    clippedMean μ (a * a) ≤ ENNReal.ofReal (3 * a + 4) := by
  have hi (i : Fin n) : (∫⁻ v, clipped i (a * a) v ∂μ) ≤
      (∫⁻ v, clipped i a v ∂μ) + ENNReal.ofReal (a * a) * μ (postedEvent i a) := by
    let G := (postedEvent i a).indicator (fun _ => ENNReal.ofReal (a * a))
    have hpt (v : Values n) : clipped i (a * a) v ≤ clipped i a v + G v := by
      by_cases hv : v ∈ postedEvent i a
      · unfold G
        rw [Set.indicator_of_mem hv]
        calc
          clipped i (a * a) v = 0 + clipped i (a * a) v := (zero_add _).symm
          _ ≤ _ := add_le_add bot_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      · have hlt : v i < a := lt_of_not_ge hv
        unfold G clipped
        rw [Set.indicator_of_notMem hv, add_zero, min_eq_left hlt.le]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    calc
      _ ≤ ∫⁻ v, clipped i a v + G v ∂μ := lintegral_mono hpt
      _ = _ := by
        unfold G
        rw [lintegral_add_left (measurable_clipped i a),
          lintegral_indicator (measurableSet_postedEvent i a), lintegral_const,
          Measure.restrict_apply_univ]
  have hcount : ENNReal.ofReal (a * a) * (∑ i : Fin n, μ (postedEvent i a)) ≤
      ENNReal.ofReal a := by
    rw [ENNReal.ofReal_mul ha, mul_assoc]
    exact mul_le_of_le_one_right bot_le ((threshold_count_bound hμ ha).trans hopt)
  calc
    clippedMean μ (a * a) ≤ ∑ i, ((∫⁻ v, clipped i a v ∂μ) +
        ENNReal.ofReal (a * a) * μ (postedEvent i a)) :=
      Finset.sum_le_sum fun i _ => hi i
    _ = clippedMean μ a + ENNReal.ofReal (a * a) *
        (∑ i : Fin n, μ (postedEvent i a)) := by
      unfold clippedMean
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (2 * (a + 2)) + ENNReal.ofReal a :=
      add_le_add (clippedMean_linear hμ hind hopt ha) hcount
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg zero_le_two (add_nonneg ha zero_le_two)) ha]
      congr 1
      ring

/-! Deleting expensive entries and controlling the bounded-law reduction. -/

theorem payment_le_total {M : Set (Offer n)} {f : Values n → Offer n}
    (hf : Implements M f) {v : Values n} (hv : 0 ≤ v) :
    (f v).2 ≤ ∑ i, v i := by
  have hir := hf.individually_rational v hv
  unfold utility at hir
  refine (sub_nonneg.mp hir).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_of_le_one_right (hv i) ((hf.menu.feasible _ (hf.best v hv).mem).2 i).2

def cheap (S : Finset (Offer n)) (B : ℝ) : Finset (Offer n) :=
  S.filter (fun a => a.2 ≤ B)

theorem cheap_menu {S : Finset (Offer n)} (hS : IsMenu (↑S : Set (Offer n)))
    {B : ℝ} (hB : 0 ≤ B) : IsMenu (↑(cheap S B) : Set (Offer n)) := by
  refine ⟨Finset.mem_filter.mpr ⟨hS.outside, hB⟩, ?_⟩
  intro a ha
  exact hS.feasible a (Finset.mem_filter.mp ha).1

theorem cheap_caps {S : Finset (Offer n)} (hS : IsMenu (↑S : Set (Offer n)))
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ c : Values n, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧
      (∀ a ∈ cheap S B, ∀ i, a.1 i ≤ c i) ∧
      (∀ i, ∃ a ∈ S, a.2 ≤ B ∧ a.1 i = c i) := by
  classical
  have hm := cheap_menu hS hB
  have hne : (cheap S B).Nonempty := ⟨0, hm.outside⟩
  have hex (i : Fin n) : ∃ a ∈ cheap S B, ∀ b ∈ cheap S B, b.1 i ≤ a.1 i :=
    Finset.exists_max_image (cheap S B) (fun a => a.1 i) hne
  let a (i : Fin n) := Classical.choose (hex i)
  have ha (i : Fin n) : a i ∈ cheap S B ∧ ∀ b ∈ cheap S B, b.1 i ≤ (a i).1 i :=
    Classical.choose_spec (hex i)
  refine ⟨fun i => (a i).1 i, ?_, ?_, ?_⟩
  · intro i
    exact (hm.feasible _ (ha i).1).2 i
  · intro b hb i
    exact (ha i).2 b hb
  · intro i
    obtain ⟨hmem, hprice⟩ := Finset.mem_filter.mp (ha i).1
    exact ⟨a i, hmem, hprice, rfl⟩

theorem Best.restrict_cheap {S : Finset (Offer n)} {v : Values n} {a : Offer n}
    (ha : Best (↑S) v a) {B : ℝ} (hprice : a.2 ≤ B) :
    Best (↑(cheap S B)) v a := by
  refine ⟨Finset.mem_filter.mpr ⟨ha.mem, hprice⟩, ?_, ?_⟩
  · intro b hb
    exact ha.optimal b (Finset.mem_filter.mp hb).1
  · intro b hb
    exact ha.ties b (Finset.mem_filter.mp hb).1

def badCharge (i : Fin n) (L D : ℝ) : Values n → ℝ≥0∞ :=
  (othersLow i D)ᶜ.indicator (clipped i L)

theorem measurable_badCharge (i : Fin n) (L D : ℝ) : Measurable (badCharge i L D) :=
  (measurable_clipped i L).indicator (measurableSet_othersLow i D).compl

/-- A useful bound for any loss paid only at coordinates whose other
values have sum at least D. The loss factorizes coordinate by coordinate. -/
theorem badCharge_sum_bound {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (L : ℝ) {D : ℝ} (hD : 0 < D) {a : ℝ≥0∞}
    (hbound : opt μ ≤ ENNReal.ofReal D * a) :
    (∫⁻ v, ∑ i, badCharge i L D v ∂μ) ≤ clippedMean μ L * a := by
  rw [lintegral_finite_charges μ Finset.univ (fun i => badCharge i L D)
    (fun i => measurable_badCharge i L D)]
  unfold clippedMean
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have he (w : Values n) (r : ℝ) :
      Function.update w i r ∈ (othersLow i D)ᶜ ↔ w ∈ (othersLow i D)ᶜ :=
    not_congr (othersLow_update i D w r)
  unfold badCharge
  rw [lintegral_indicator (measurableSet_othersLow i D).compl,
    setLIntegral_off_coordinate hind i (measurableSet_othersLow i D).compl he
      (measurable_clipped i L) (clipped_update i L)]
  exact mul_le_mul_of_nonneg_left (others_high_probability hμ hD hbound i) bot_le

theorem lintegral_le_add_badCharge {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (L : ℝ) {D : ℝ} (hD : 0 < D) {a : ℝ≥0∞}
    (hbound : opt μ ≤ ENNReal.ofReal D * a)
    (F G : Values n → ℝ≥0∞) (hG : Measurable G)
    (hpt : ∀ v : Values n, 0 ≤ v → F v ≤ G v + ∑ i, badCharge i L D v) :
    (∫⁻ v, F v ∂μ) ≤ (∫⁻ v, G v ∂μ) + clippedMean μ L * a := by
  calc
    _ ≤ ∫⁻ v, G v + ∑ i, badCharge i L D v ∂μ :=
      lintegral_mono_ae (hμ.mono fun v hv => hpt v hv)
    _ = (∫⁻ v, G v ∂μ) + (∫⁻ v, ∑ i, badCharge i L D v ∂μ) := by
      rw [lintegral_add_left hG]
    _ ≤ _ := add_le_add le_rfl (badCharge_sum_bound hμ hind L hD hbound)

theorem below_tail_iff (v : Values n) (L : ℝ) :
    v ∈ (tailRegion n L)ᶜ ↔ ∀ i, v i < L := by
  simp [tailRegion]

/-- An expensive choice on the core forces the sum of the other goods to
be large for every coordinate. This avoids a second-moment assumption. -/
theorem cheap_deletion_bound {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    {S : Finset (Offer n)} {f g : Values n → Offer n} (hf : Implements (↑S) f)
    {L B D : ℝ} (hg : Implements (↑(cheap S B)) g)
    (hD : 0 < D) (hDB : D + L ≤ B) {a : ℝ≥0∞}
    (hbound : opt μ ≤ ENNReal.ofReal D * a) :
    coreRevenue μ f L ≤ coreRevenue μ g L + clippedMean μ L * a := by
  let A := (tailRegion n L)ᶜ
  have hA : MeasurableSet A := (measurableSet_tailRegion n L).compl
  unfold coreRevenue
  rw [← lintegral_indicator hA, ← lintegral_indicator hA]
  refine lintegral_le_add_badCharge hμ hind L hD hbound _ _
    (hg.payment_measurable.ennreal_ofReal.indicator hA) ?_
  intro v hv
  by_cases hl : v ∈ A
  · rw [Set.indicator_of_mem hl, Set.indicator_of_mem hl]
    by_cases hp : (f v).2 ≤ B
    · have he := ((hf.best v hv).restrict_cheap hp).payment_eq (hg.best v hv)
      rw [he]
      calc
        _ = ENNReal.ofReal (g v).2 + 0 := (add_zero _).symm
        _ ≤ _ := add_le_add le_rfl bot_le
    · have hfull := payment_le_total hf hv
      have hsmall : ∀ i, v i < L := (below_tail_iff v L).mp hl
      have hbad (i : Fin n) : v ∈ (othersLow i D)ᶜ := by
        intro hi
        have hother : otherTotal i v < D := hi
        have he : (∑ j, v j) = v i + otherTotal i v :=
          (Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)).symm
        exact hp (by linarith only [hfull, hsmall i, hother, he, hDB])
      have he : (∑ i, badCharge i L D v) = ∑ i, ENNReal.ofReal (v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [badCharge, Set.indicator_of_mem (hbad i), clipped,
          min_eq_left (hsmall i).le]
      rw [he, ← ofReal_finite_sum Finset.univ v (fun i => hv i)]
      calc
        ENNReal.ofReal (f v).2 = 0 + ENNReal.ofReal (f v).2 := (zero_add _).symm
        _ ≤ _ := add_le_add bot_le (ENNReal.ofReal_le_ofReal hfull)
  · rw [Set.indicator_of_notMem hl]
    exact bot_le

/-! Coordinatewise erasure of the tail. On the core the type is unchanged.
On its complement, every nonzero erased coordinate has another coordinate
at least L. The preceding charge estimate thus also controls leakage of
bounded-law revenue onto profiles outside the core. -/

def eraseTail (L : ℝ) (v : Values n) : Values n :=
  fun i => (postedEvent i L)ᶜ.indicator (fun w => w i) v

theorem measurable_eraseTail (n : ℕ) (L : ℝ) :
    Measurable (eraseTail (n := n) L) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i).indicator (measurableSet_postedEvent i L).compl

theorem eraseTail_eq_of_low {v : Values n} {L : ℝ} (h : v ∈ (tailRegion n L)ᶜ) :
    eraseTail L v = v := by
  funext i
  have hi : v ∈ (postedEvent i L)ᶜ := fun he => h ⟨i, he⟩
  exact Set.indicator_of_mem hi _

theorem eraseTail_bounds {v : Values n} (hv : 0 ≤ v) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ eraseTail L v ∧ ∀ i, eraseTail L v i ≤ L := by
  have hb (i : Fin n) : 0 ≤ eraseTail L v i ∧ eraseTail L v i ≤ L := by
    by_cases hi : v ∈ (postedEvent i L)ᶜ
    · have hlt : v i < L := lt_of_not_ge hi
      simp only [eraseTail, Set.indicator_of_mem hi]
      exact ⟨hv i, hlt.le⟩
    · simp only [eraseTail, Set.indicator_of_notMem hi]
      exact ⟨le_rfl, hL⟩
  exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩

theorem erased_sum_le_clipped (v : Values n) (L : ℝ) :
    (∑ i, ENNReal.ofReal (eraseTail L v i)) ≤ ∑ i, clipped i L v := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : v ∈ (postedEvent i L)ᶜ
  · have hlt : v i < L := lt_of_not_ge hi
    simp only [eraseTail, Set.indicator_of_mem hi, clipped, min_eq_left hlt.le, le_refl]
  · rw [show eraseTail L v i = 0 from Set.indicator_of_notMem hi _, ENNReal.ofReal_zero]
    exact bot_le

theorem erased_mean_le {μ : Measure (Values n)} (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    {L : ℝ} (hL : 0 ≤ L) :
    (∫⁻ v, ENNReal.ofReal (∑ i, v i) ∂(μ.map (eraseTail L))) ≤ clippedMean μ L := by
  have hm : Measurable (fun v : Values n => ENNReal.ofReal (∑ i, v i)) :=
    (measurable_real_sum Finset.univ (fun i (v : Values n) => v i)
      (fun i => measurable_pi_apply i)).ennreal_ofReal
  rw [lintegral_map hm (measurable_eraseTail n L), ← lintegral_clipped_sum]
  apply lintegral_mono_ae
  refine hμ.mono fun v hv => ?_
  rw [ofReal_finite_sum Finset.univ (eraseTail L v)
    (fun i => (eraseTail_bounds hv hL).1 i)]
  exact erased_sum_le_clipped v L

theorem core_le_erased_revenue {μ : Measure (Values n)}
    {M : Set (Offer n)} {f : Values n → Offer n} (hf : Implements M f) (L : ℝ) :
    coreRevenue μ f L ≤ revenue (μ.map (eraseTail L)) f := by
  unfold coreRevenue revenue
  rw [lintegral_map hf.payment_measurable.ennreal_ofReal (measurable_eraseTail n L),
    ← lintegral_indicator (measurableSet_tailRegion n L).compl]
  apply lintegral_mono
  intro v
  by_cases hv : v ∈ (tailRegion n L)ᶜ
  · simp only [Set.indicator_of_mem hv, eraseTail_eq_of_low hv, le_refl]
  · rw [Set.indicator_of_notMem hv]
    exact bot_le

theorem erased_tail_charge {v : Values n} (hv : 0 ≤ v) {L : ℝ}
    (ht : v ∈ tailRegion n L) (i : Fin n) :
    ENNReal.ofReal (eraseTail L v i) ≤ badCharge i L L v := by
  by_cases hi : v ∈ (postedEvent i L)ᶜ
  · obtain ⟨j, hj⟩ := ht
    have hji : j ≠ i := by
      intro he
      subst j
      exact hi hj
    have hb : v ∈ (othersLow i L)ᶜ := by
      intro hlow
      have hlt : otherTotal i v < L := hlow
      exact (not_le_of_gt hlt) (hj.trans (le_otherTotal hv hji))
    have hlt : v i < L := lt_of_not_ge hi
    simp only [eraseTail, Set.indicator_of_mem hi, badCharge,
      Set.indicator_of_mem hb, clipped, min_eq_left hlt.le, le_refl]
  · rw [show eraseTail L v i = 0 from Set.indicator_of_notMem hi _, ENNReal.ofReal_zero]
    exact bot_le

/-- The same menu on the law with high coordinates erased earns at most
its core revenue plus an explicit leakage term. This holds for every
implemented menu, including the output of a bounded compression theorem. -/
theorem erased_revenue_le_core {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    {M : Set (Offer n)} {f : Values n → Offer n} (hf : Implements M f)
    {L : ℝ} (hL : 0 < L) {a : ℝ≥0∞} (hbound : opt μ ≤ ENNReal.ofReal L * a) :
    revenue (μ.map (eraseTail L)) f ≤ coreRevenue μ f L + clippedMean μ L * a := by
  let A := (tailRegion n L)ᶜ
  have hA : MeasurableSet A := (measurableSet_tailRegion n L).compl
  unfold revenue coreRevenue
  rw [lintegral_map hf.payment_measurable.ennreal_ofReal (measurable_eraseTail n L),
    ← lintegral_indicator hA]
  refine lintegral_le_add_badCharge hμ hind L hL hbound _ _
    (hf.payment_measurable.ennreal_ofReal.indicator hA) ?_
  intro v hv
  by_cases hl : v ∈ A
  · rw [Set.indicator_of_mem hl, eraseTail_eq_of_low hl]
    calc
      _ = ENNReal.ofReal (f v).2 + 0 := (add_zero _).symm
      _ ≤ _ := add_le_add le_rfl bot_le
  · have ht : v ∈ tailRegion n L := by
      by_contra h
      exact hl h
    rw [Set.indicator_of_notMem hl, zero_add]
    have hv' : 0 ≤ eraseTail L v := (eraseTail_bounds hv hL.le).1
    calc
      _ ≤ ENNReal.ofReal (∑ i, eraseTail L v i) :=
        ENNReal.ofReal_le_ofReal (payment_le_total hf hv')
      _ = ∑ i, ENNReal.ofReal (eraseTail L v i) :=
        ofReal_finite_sum Finset.univ (eraseTail L v) (fun i => hv' i)
      _ ≤ _ := Finset.sum_le_sum fun i _ => erased_tail_charge hv ht i

end FE171



namespace FE171

open Filter

variable {n : ℕ}

/-! Integrating the overhead on the tail. For two different goods, the
smaller value on the event that both are large can be charged to the
posted-price event for the larger value. This avoids integrating a
logarithmic envelope against the marginal laws. -/

def pairCharge (i j : Fin n) (H : ℝ) : Values n → ℝ≥0∞ :=
  if i = j then fun _ => 0 else
    (postedEvent i H).indicator (fun v => clipped j H v +
      {w : Values n | w i ≤ w j}.indicator (fun w => ENNReal.ofReal (w i)) v)

theorem measurable_pairCharge (i j : Fin n) (H : ℝ) :
    Measurable (pairCharge i j H) := by
  unfold pairCharge
  by_cases hij : i = j
  · rw [if_pos hij]
    exact measurable_const
  · rw [if_neg hij]
    exact ((measurable_clipped j H).add
      ((measurable_pi_apply i).ennreal_ofReal.indicator
        (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)))).indicator
      (measurableSet_postedEvent i H)

theorem pairCharge_clipped {v : Values n} {i j : Fin n} {H : ℝ}
    (hij : i ≠ j) (hi : v ∈ postedEvent i H) :
    clipped j H v ≤ pairCharge i j H v := by
  simp only [pairCharge, if_neg hij, Set.indicator_of_mem hi]
  exact le_add_of_nonneg_right bot_le

theorem pairCharge_large {v : Values n} {i j : Fin n} {H : ℝ}
    (hij : i ≠ j) (hi : v ∈ postedEvent i H) (hle : v i ≤ v j) :
    ENNReal.ofReal (v i) ≤ pairCharge i j H v := by
  have he : v ∈ {w : Values n | w i ≤ w j} := hle
  simp only [pairCharge, if_neg hij, Set.indicator_of_mem hi,
    Set.indicator_of_mem he]
  exact le_add_of_nonneg_left bot_le

theorem min_le_pairCharges {v : Values n} {i j : Fin n} {H : ℝ}
    (hji : j ≠ i) (hi : v ∈ postedEvent i H) :
    ENNReal.ofReal (min (v j) (v i)) ≤
      pairCharge i j H v + pairCharge j i H v := by
  by_cases hj : v ∈ postedEvent j H
  · rcases le_total (v i) (v j) with h | h
    · rw [min_eq_right h]
      exact (pairCharge_large hji.symm hi h).trans (le_add_of_nonneg_right bot_le)
    · rw [min_eq_left h]
      exact (pairCharge_large hji hj h).trans (le_add_of_nonneg_left bot_le)
  · have hlt : v j < H := lt_of_not_ge hj
    have he : clipped j H v = ENNReal.ofReal (v j) := by
      rw [clipped, min_eq_left hlt.le]
    refine (ENNReal.ofReal_le_ofReal (min_le_left (v j) (v i))).trans ?_
    rw [← he]
    exact (pairCharge_clipped hji.symm hi).trans (le_add_of_nonneg_right bot_le)

/-- Conditioning on every coordinate except j makes the second part of
this charge an ordinary posted-price revenue. -/
theorem pairCharge_resampled_le (μ : Measure (Values n)) (i j : Fin n)
    (H : ℝ) (w : Values n) :
    (∫⁻ v, pairCharge i j H (Function.update w j (v j)) ∂μ) ≤
      (postedEvent i H).indicator (fun y =>
        (∫⁻ v, clipped j H v ∂μ) + postedRevenue μ j (y i)) w := by
  by_cases hij : i = j
  · simp [pairCharge, hij]
  have hmem (v : Values n) :
      Function.update w j (v j) ∈ postedEvent i H ↔ w ∈ postedEvent i H := by
    change H ≤ Function.update w j (v j) i ↔ H ≤ w i
    rw [Function.update_of_ne hij]
  by_cases hw : w ∈ postedEvent i H
  · rw [Set.indicator_of_mem hw]
    have he (v : Values n) :
        pairCharge i j H (Function.update w j (v j)) =
          clipped j H v + (postedEvent j (w i)).indicator
            (fun _ => ENNReal.ofReal (w i)) v := by
      have hcmp : Function.update w j (v j) ∈ {y : Values n | y i ≤ y j} ↔
          v ∈ postedEvent j (w i) := by
        change Function.update w j (v j) i ≤ Function.update w j (v j) j ↔
          w i ≤ v j
        rw [Function.update_of_ne hij, Function.update_self]
      simp only [pairCharge, if_neg hij, Set.indicator_of_mem ((hmem v).mpr hw),
        clipped_update]
      by_cases hv : v ∈ postedEvent j (w i)
      · simp only [Set.indicator_of_mem (hcmp.mpr hv), Set.indicator_of_mem hv,
          Function.update_of_ne hij]
      · simp only [Set.indicator_of_notMem (mt hcmp.mp hv),
          Set.indicator_of_notMem hv]
    simp only [he]
    rw [lintegral_add_left (measurable_clipped j H),
      lintegral_indicator (measurableSet_postedEvent j (w i)), lintegral_const,
      Measure.restrict_apply_univ]
    exact le_rfl
  · have he (v : Values n) :
        pairCharge i j H (Function.update w j (v j)) = 0 := by
      simp only [pairCharge, if_neg hij,
        Set.indicator_of_notMem (mt (hmem v).mp hw)]
    simp only [he, lintegral_zero, Set.indicator_of_notMem hw, le_refl]

theorem measurable_update_pair (i : Fin n) :
    Measurable (fun z : Values n × Values n => Function.update z.1 i (z.2 i)) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    exact (measurable_pi_apply i).comp measurable_snd
  · simp only [Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_fst

theorem measurable_resampled_integral (μ : Measure (Values n))
    [IsProbabilityMeasure μ] (j : Fin n) {F : Values n → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable (fun w : Values n =>
      ∫⁻ v, F (Function.update w j (v j)) ∂μ) := by
  have hm : Measurable (fun z : Values n × Values n =>
      F (Function.update z.1 j (z.2 j))) := hF.comp (measurable_update_pair j)
  exact hm.lintegral_prod_right'

/-- The summed posted-price bound is used at the realized value of i.
No estimate of the mean of an uncapped coordinate is involved. -/
theorem pairCharge_row_le {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (i : Fin n) {H : ℝ} (hH : 0 ≤ H) :
    (∑ j, ∫⁻ v, pairCharge i j H v ∂μ) ≤
      (clippedMean μ H + opt μ) * μ (postedEvent i H) := by
  let R (j : Fin n) (w : Values n) :=
    ∫⁻ v, pairCharge i j H (Function.update w j (v j)) ∂μ
  have hm (j : Fin n) : Measurable (R j) :=
    measurable_resampled_integral μ j (measurable_pairCharge i j H)
  have hpt (w : Values n) : (∑ j, R j w) ≤
      (postedEvent i H).indicator (fun _ => clippedMean μ H + opt μ) w := by
    refine le_trans (Finset.sum_le_sum
      (fun j _ => pairCharge_resampled_le μ i j H w)) ?_
    by_cases hw : w ∈ postedEvent i H
    · simp only [Set.indicator_of_mem hw, Finset.sum_add_distrib]
      exact add_le_add le_rfl (sum_postedRevenue_le_opt hμ (fun _ => w i)
        (fun _ => hH.trans hw))
    · simp [hw]
  calc
    _ = ∑ j, ∫⁻ w, R j w ∂μ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact lintegral_resample hind j (measurable_pairCharge i j H)
    _ = ∫⁻ w, ∑ j, R j w ∂μ :=
      (lintegral_finite_charges μ Finset.univ R hm).symm
    _ ≤ ∫⁻ w, (postedEvent i H).indicator
        (fun _ => clippedMean μ H + opt μ) w ∂μ := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_indicator (measurableSet_postedEvent i H), lintegral_const,
        Measure.restrict_apply_univ]

theorem tailOverhead_pointwise {v : Values n} (hv : 0 ≤ v)
    (i : Fin n) {H : ℝ} (hH : 0 ≤ H) (B : ℝ) :
    tailOverhead i H B v ≤
      (postedEvent i H).indicator (fun _ => ENNReal.ofReal B) v +
      ∑ j, (pairCharge i j H v + pairCharge j i H v) := by
  by_cases hi : v ∈ postedEvent i H
  · simp only [tailOverhead, Set.indicator_of_mem hi]
    refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
    unfold otherTotal
    rw [ofReal_finite_sum (Finset.univ.erase i) (fun j => min (v j) (v i))
      (fun j => le_min (hv j) (hv i))]
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i,
          (pairCharge i j H v + pairCharge j i H v) := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact min_le_pairCharges (Finset.mem_erase.mp hj).1 hi
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => bot_le)
  · simp only [tailOverhead, Set.indicator_of_notMem hi]
    exact bot_le

theorem tailOverhead_integral_le {μ : Measure (Values n)}
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v) (i : Fin n) {H : ℝ} (hH : 0 ≤ H) (B : ℝ) :
    (∫⁻ v, tailOverhead i H B v ∂μ) ≤
      ENNReal.ofReal B * μ (postedEvent i H) +
      ∑ j, ((∫⁻ v, pairCharge i j H v ∂μ) +
        (∫⁻ v, pairCharge j i H v ∂μ)) := by
  let F := (postedEvent i H).indicator (fun _ => ENNReal.ofReal B)
  have hm : Measurable F := measurable_const.indicator (measurableSet_postedEvent i H)
  calc
    _ ≤ ∫⁻ v, F v + ∑ j, (pairCharge i j H v + pairCharge j i H v) ∂μ := by
      apply lintegral_mono_ae
      exact hμ.mono fun v hv => tailOverhead_pointwise hv i hH B
    _ = _ := by
      rw [lintegral_add_left hm, lintegral_sum_pair μ Finset.univ
        (fun j => pairCharge i j H) (fun j => pairCharge j i H)
        (fun j => measurable_pairCharge i j H) (fun j => measurable_pairCharge j i H)]
      unfold F
      rw [lintegral_indicator (measurableSet_postedEvent i H), lintegral_const,
        Measure.restrict_apply_univ]

/-- A bound uniform over the number of goods, with a separate factor
for the sum of the probabilities of crossing the threshold. -/
theorem tailOverhead_sum_le {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    {H : ℝ} (hH : 0 ≤ H) (B : ℝ) :
    (∑ i, ∫⁻ v, tailOverhead i H B v ∂μ) ≤
      (ENNReal.ofReal B + ((clippedMean μ H + opt μ) +
        (clippedMean μ H + opt μ))) * (∑ i : Fin n, μ (postedEvent i H)) := by
  let P (i j : Fin n) := ∫⁻ v, pairCharge i j H v ∂μ
  let M := clippedMean μ H + opt μ
  let A := ∑ i : Fin n, μ (postedEvent i H)
  have hrow : (∑ i, ∑ j, P i j) ≤ M * A := by
    unfold A
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => pairCharge_row_le hμ hind i hH
  have hswap : (∑ i, ∑ j, P j i) = ∑ i, ∑ j, P i j := Finset.sum_comm
  calc
    _ ≤ ∑ i, (ENNReal.ofReal B * μ (postedEvent i H) +
        ∑ j, (P i j + P j i)) :=
      Finset.sum_le_sum fun i _ => tailOverhead_integral_le hμ i hH B
    _ = ENNReal.ofReal B * A + ((∑ i, ∑ j, P i j) + (∑ i, ∑ j, P i j)) := by
      unfold A
      simp only [Finset.sum_add_distrib, hswap, Finset.mul_sum]
    _ ≤ ENNReal.ofReal B * A + (M * A + M * A) :=
      add_le_add le_rfl (add_le_add hrow hrow)
    _ = (ENNReal.ofReal B + (M + M)) * A := by
      rw [add_mul (ENNReal.ofReal B) (M + M) A, add_mul M M A]

/-! Uniform cutoffs for normalized laws. The square-root estimate already
proved suffices for both deletion and the tail overhead. -/

def GoodCut (τ L : ℝ) : Prop :=
  ∃ a : ℝ, 1 ≤ a ∧ 17 ≤ τ * a ∧ L = a * a

theorem GoodCut.one_le {τ L : ℝ} (h : GoodCut τ L) : 1 ≤ L := by
  obtain ⟨a, ha, _, rfl⟩ := h
  exact ha.trans (le_mul_of_one_le_right (zero_le_one.trans ha) ha)

theorem GoodCut.pos {τ L : ℝ} (h : GoodCut τ L) : 0 < L :=
  zero_lt_one.trans_le h.one_le

theorem exists_goodCut_gt {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    ∃ L : ℝ, GoodCut τ L ∧ r < L := by
  obtain ⟨a, ha⟩ := exists_gt (max (17 / τ) (max r 1))
  have h1 : 1 < a := (le_max_right r 1).trans_lt
    ((le_max_right _ _).trans_lt ha)
  have hr : r < a := (le_max_left r 1).trans_lt
    ((le_max_right _ _).trans_lt ha)
  have h17 : 17 / τ < a := (le_max_left _ _).trans_lt ha
  have hm : 17 ≤ τ * a := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hτ).mp h17).le
  exact ⟨a * a, ⟨a, h1.le, hm, rfl⟩,
    hr.trans_le (le_mul_of_one_le_right (zero_le_one.trans h1.le) h1.le)⟩

structure TailBand (τ L H : ℝ) : Prop where
  low : GoodCut τ L
  high : GoodCut τ H
  gap : L < H
  price : L < (1 - τ) * τ * H
  isolation : 1 ≤ (τ ^ 2 * H) * τ
  overhead : ∃ a : ℝ, 1 ≤ a ∧ 17 ≤ τ * a ∧ H = a * a ∧ 2 * L ≤ a

theorem exists_tailBand {τ L : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hL : GoodCut τ L) : ∃ H : ℝ, TailBand τ L H := by
  have hu : 0 < (1 - τ) * τ := mul_pos (sub_pos.mpr hτ1) hτ
  have hd : 0 < τ ^ 2 * τ := mul_pos (pow_pos hτ _) hτ
  let r := max (2 * L) (max (L / ((1 - τ) * τ)) (1 / (τ ^ 2 * τ)))
  obtain ⟨a, ha, hra⟩ := exists_goodCut_gt hτ r
  have h1 : 1 ≤ a := ha.one_le
  have hsq : a ≤ a * a := le_mul_of_one_le_right ha.pos.le h1
  have hr1 : 2 * L < a := (le_max_left _ _).trans_lt hra
  have hr2 : L / ((1 - τ) * τ) < a := (le_max_left _ _).trans_lt
    ((le_max_right _ _).trans_lt hra)
  have hr3 : 1 / (τ ^ 2 * τ) < a := (le_max_right _ _).trans_lt
    ((le_max_right _ _).trans_lt hra)
  have hm : 17 ≤ τ * a := by
    obtain ⟨b, hb, h17, hab⟩ := ha
    have hba : b ≤ a := by
      rw [hab]
      exact le_mul_of_one_le_right (zero_le_one.trans hb) hb
    exact h17.trans (mul_le_mul_of_nonneg_left hba hτ.le)
  refine ⟨a * a, hL, ⟨a, h1, hm, rfl⟩, ?_, ?_, ?_, ⟨a, h1, hm, rfl, hr1.le⟩⟩
  · exact (show L < a by linarith only [hr1, hL.pos]).trans_le hsq
  · have hx := (div_lt_iff₀ hu).mp (hr2.trans_le hsq)
    rwa [mul_comm (a * a)] at hx
  · have hx := (div_lt_iff₀ hd).mp (hr3.trans_le hsq)
    calc
      (1 : ℝ) ≤ (a * a) * (τ ^ 2 * τ) := hx.le
      _ = (τ ^ 2 * (a * a)) * τ := by ring

theorem normalized_product_le {τ a : ℝ} (hτ : 0 ≤ τ)
    (ha : 1 ≤ a) (h17 : 17 ≤ τ * a) {z p : ℝ≥0∞}
    (hz : z ≤ ENNReal.ofReal (17 * a))
    (hp : ENNReal.ofReal (a * a) * p ≤ 1) :
    z * p ≤ ENNReal.ofReal τ := by
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hle : 17 * a ≤ τ * (a * a) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h17 ha0
  calc
    z * p ≤ ENNReal.ofReal (τ * (a * a)) * p :=
      mul_le_mul_of_nonneg_right (hz.trans (ENNReal.ofReal_le_ofReal hle)) bot_le
    _ = ENNReal.ofReal τ * (ENNReal.ofReal (a * a) * p) := by
      rw [ENNReal.ofReal_mul hτ, mul_assoc]
    _ ≤ _ := mul_le_of_le_one_right bot_le hp

theorem GoodCut.clipped_loss {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (hopt : opt μ ≤ 1) {τ L : ℝ} (hτ : 0 ≤ τ) (hL : GoodCut τ L)
    {p : ℝ≥0∞} (hp : ENNReal.ofReal L * p ≤ 1) :
    clippedMean μ L * p ≤ ENNReal.ofReal τ := by
  obtain ⟨a, ha, h17, rfl⟩ := hL
  refine normalized_product_le hτ ha h17 ?_ hp
  refine (clippedMean_square hμ hind hopt (zero_le_one.trans ha)).trans ?_
  exact ENNReal.ofReal_le_ofReal (by linarith only [ha])

theorem TailBand.overhead_le {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (hopt : opt μ ≤ 1) {τ L H : ℝ} (hτ : 0 ≤ τ) (hband : TailBand τ L H) :
    (∑ i, ∫⁻ v, tailOverhead i H (2 * L) v ∂μ) ≤ ENNReal.ofReal τ := by
  obtain ⟨a, ha, h17, heq, hB⟩ := hband.overhead
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hH : 0 ≤ H := hband.high.pos.le
  refine (tailOverhead_sum_le hμ hind hH (2 * L)).trans ?_
  have hp := (threshold_count_bound hμ hH).trans hopt
  rw [heq] at hp ⊢
  refine normalized_product_le hτ ha h17 ?_ hp
  have hm := clippedMean_square hμ hind hopt ha0
  have hm0 : 0 ≤ 3 * a + 4 := by linarith only [ha]
  have hB0 : 0 ≤ 2 * L := mul_nonneg zero_le_two hband.low.pos.le
  have hx : clippedMean μ (a * a) + opt μ ≤ ENNReal.ofReal (3 * a + 4 + 1) := by
    rw [ENNReal.ofReal_add hm0 zero_le_one, ENNReal.ofReal_one]
    exact add_le_add hm hopt
  refine (add_le_add le_rfl (add_le_add hx hx)).trans ?_
  have hx0 : 0 ≤ 3 * a + 4 + 1 := add_nonneg hm0 zero_le_one
  rw [← ENNReal.ofReal_add hx0 hx0,
    ← ENNReal.ofReal_add hB0 (add_nonneg hx0 hx0)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [ha, hB])

theorem core_add_tail (μ : Measure (Values n)) {M : Set (Offer n)}
    {f : Values n → Offer n} (hf : Implements M f) (H : ℝ) :
    coreRevenue μ f H + (∫⁻ v in tailRegion n H, ENNReal.ofReal (f v).2 ∂μ) =
      revenue μ f := by
  let E := tailRegion n H
  have hE : MeasurableSet E := measurableSet_tailRegion n H
  let P (v : Values n) := ENNReal.ofReal (f v).2
  have hm : Measurable P := hf.payment_measurable.ennreal_ofReal
  change (∫⁻ v in Eᶜ, P v ∂μ) + (∫⁻ v in E, P v ∂μ) = ∫⁻ v, P v ∂μ
  rw [← lintegral_indicator hE.compl, ← lintegral_indicator hE,
    ← lintegral_add_left (hm.indicator hE.compl)]
  apply lintegral_congr_ae
  refine Eventually.of_forall fun v => ?_
  by_cases hv : v ∈ E <;> simp [hv]

theorem coreRevenue_le_revenue (μ : Measure (Values n)) {M : Set (Offer n)}
    {f : Values n → Offer n} (hf : Implements M f) (H : ℝ) :
    coreRevenue μ f H ≤ revenue μ f := by
  rw [← core_add_tail μ hf H]
  exact le_add_of_nonneg_right bot_le

/-! A finite list of bands is chosen before the law and the dimension.
The induction keeps track of the accumulated increase in core revenue. -/

theorem finite_band_induction {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (k : ℕ) (L : ℝ) (hL : GoodCut τ L) :
    ∃ A : Finset (ℝ × ℝ), (∀ p ∈ A, TailBand τ p.1 p.2) ∧
      ∀ F : ℝ → ℝ≥0∞, (∀ x, F x ≤ 1) →
        (∃ p ∈ A, F p.2 ≤ F p.1 + ENNReal.ofReal τ) ∨
          F L + ENNReal.ofReal ((k : ℝ) * τ) ≤ 1 := by
  classical
  induction k generalizing L with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    intro F hF
    right
    simpa using hF L
  | succ k ih =>
    obtain ⟨H, hband⟩ := exists_tailBand hτ hτ1 hL
    obtain ⟨A, hA, hchoice⟩ := ih H hband.high
    refine ⟨insert (L, H) A, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hband
      · exact hA p hp
    · intro F hF
      by_cases hs : F H ≤ F L + ENNReal.ofReal τ
      · exact Or.inl ⟨(L, H), Finset.mem_insert_self _ _, hs⟩
      rcases hchoice F hF with ⟨p, hp, hsmall⟩ | hlarge
      · exact Or.inl ⟨p, Finset.mem_insert_of_mem hp, hsmall⟩
      · right
        have hstep : F L + ENNReal.ofReal τ ≤ F H := (lt_of_not_ge hs).le
        have hk : 0 ≤ (k : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ.le
        have he : ((k + 1 : ℕ) : ℝ) * τ = τ + (k : ℝ) * τ := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        rw [he, ENNReal.ofReal_add hτ.le hk, ← add_assoc]
        exact (add_le_add hstep le_rfl).trans hlarge

theorem finite_tail_bands {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ A : Finset (ℝ × ℝ), (∀ p ∈ A, TailBand τ p.1 p.2) ∧
      ∀ F : ℝ → ℝ≥0∞, (∀ x, F x ≤ 1) →
        ∃ p ∈ A, F p.2 ≤ F p.1 + ENNReal.ofReal τ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / τ)
  obtain ⟨L, hL, _⟩ := exists_goodCut_gt hτ 0
  obtain ⟨A, hA, hchoice⟩ := finite_band_induction hτ hτ1 k L hL
  refine ⟨A, hA, ?_⟩
  intro F hF
  rcases hchoice F hF with h | h
  · exact h
  · have hgt : 1 < (k : ℝ) * τ := (div_lt_iff₀ hτ).mp hk
    have hgt' : (1 : ℝ≥0∞) < ENNReal.ofReal ((k : ℝ) * τ) := by
      apply (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (zero_le_one.trans hgt.le)]
      exact hgt
    exact ((not_le_of_gt hgt') ((le_add_of_nonneg_left bot_le).trans h)).elim

/-! The bounded draw lives on the original probability space. Thus all
coordinate transformations have a direct coupling to the original draw.
The menu is evaluated at its law via Measure.map. -/

structure BoundedDraw (μ : Measure (Values n)) (X : Values n → Values n)
    (L m : ℝ) : Prop where
  measurable : Measurable X
  bounds : ∀ᵐ v ∂μ, 0 ≤ X v ∧ ∀ i, X v i ≤ L
  independent : iIndepFun (fun (i : Fin n) (v : Values n) => X v i) μ
  mean : (∫⁻ v, ENNReal.ofReal (∑ i, v i) ∂(μ.map X)) ≤ ENNReal.ofReal m

theorem independent_eraseTail {μ : Measure (Values n)}
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ) (L : ℝ) :
    iIndepFun (fun (i : Fin n) (v : Values n) => eraseTail L v i) μ := by
  classical
  let g : ℝ → ℝ := (Set.Ici L)ᶜ.indicator id
  have hg : Measurable g := measurable_id.indicator measurableSet_Ici.compl
  have he : (fun (i : Fin n) (v : Values n) => eraseTail L v i) =
      (fun (i : Fin n) => g ∘ (fun v : Values n => v i)) := by
    funext i v
    change (postedEvent i L)ᶜ.indicator (fun w => w i) v =
      (Set.Ici L)ᶜ.indicator id (v i)
    by_cases h : L ≤ v i
    · have h₁ : v ∉ (postedEvent i L)ᶜ := fun hn => hn h
      have h₂ : v i ∉ (Set.Ici L)ᶜ := fun hn => hn h
      rw [Set.indicator_of_notMem h₁, Set.indicator_of_notMem h₂]
    · have h₁ : v ∈ (postedEvent i L)ᶜ := h
      have h₂ : v i ∈ (Set.Ici L)ᶜ := h
      rw [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂]
      rfl
  rw [he]
  exact hind.comp (fun _ => g) (fun _ => hg)

theorem boundedDraw_eraseTail {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (hopt : opt μ ≤ 1) {L : ℝ} (hL : 0 ≤ L) :
    BoundedDraw μ (eraseTail L) L (2 * (L + 2)) := by
  exact ⟨measurable_eraseTail n L, hμ.mono (fun _ hv => eraseTail_bounds hv hL),
    independent_eraseTail hind L,
    (erased_mean_le hμ hL).trans (clippedMean_linear hμ hind hopt hL)⟩

theorem reciprocal_real_product {L : ℝ} (hL : 0 < L) :
    ENNReal.ofReal L * ENNReal.ofReal (1 / L) = 1 := by
  rw [← ENNReal.ofReal_mul hL.le, one_div, mul_inv_cancel₀ hL.ne',
    ENNReal.ofReal_one]

/-- Only the bounded menu and its allocation caps enter this transfer.
Every replacement satisfying the displayed bounded-law revenue guarantee
can be extended by at most n single-item options. -/
structure CoreTransfer (μ : Measure (Values n)) (τ L : ℝ)
    (S : Finset (Offer n)) (f : Values n → Offer n) (c : Values n) : Prop where
  implementation : Implements (↑S) f
  priceBound : ∀ a ∈ S, a.2 ≤ 2 * L
  capBounds : ∀ i, 0 ≤ c i ∧ c i ≤ 1
  capped : ∀ a ∈ S, ∀ i, a.1 i ≤ c i
  restore : ∀ (U : Finset (Offer n)) (g : Values n → Offer n),
    Implements (↑U) g → (∀ a ∈ U, ∀ i, a.1 i ≤ c i) →
    revenue (μ.map (eraseTail L)) f ≤
      revenue (μ.map (eraseTail L)) g + ENNReal.ofReal τ →
    ∃ (T : Finset (Offer n)) (u : Values n → Offer n),
      Implements (↑T) u ∧ T.card ≤ U.card + n ∧
      ENNReal.ofReal (1 - 9 * τ) ≤ revenue μ u

theorem eight_error_units {τ : ℝ} (hτ : 0 ≤ τ) :
    ENNReal.ofReal (8 * τ) =
      ((ENNReal.ofReal τ + ENNReal.ofReal τ) + ENNReal.ofReal τ) +
        (ENNReal.ofReal τ + ENNReal.ofReal τ + ENNReal.ofReal τ +
          ENNReal.ofReal τ + ENNReal.ofReal τ) := by
  have h2 : 0 ≤ τ + τ := add_nonneg hτ hτ
  have h3 := add_nonneg h2 hτ
  have h4 := add_nonneg h3 hτ
  have h5 := add_nonneg h4 hτ
  rw [← ENNReal.ofReal_add hτ hτ, ← ENNReal.ofReal_add h2 hτ,
    ← ENNReal.ofReal_add h3 hτ, ← ENNReal.ofReal_add h4 hτ,
    ← ENNReal.ofReal_add h3 h5]
  congr 1
  ring

theorem core_transfer_of_band {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (hopt : opt μ = 1) {τ L H : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hband : TailBand τ L H) {S : Finset (Offer n)}
    {f : Values n → Offer n} (hf : Implements (↑S) f)
    (hnear : ENNReal.ofReal (1 - τ) ≤ revenue μ f)
    (hsmall : coreRevenue μ f H ≤ coreRevenue μ f L + ENNReal.ofReal τ) :
    ∃ (V : Finset (Offer n)) (g : Values n → Offer n) (c : Values n),
      CoreTransfer μ τ L V g c := by
  have hL := hband.low.pos
  have hH := hband.high.pos
  have hB : 0 ≤ 2 * L := mul_nonneg zero_le_two hL.le
  let V := cheap S (2 * L)
  obtain ⟨g, hg⟩ := finite_implementation V (cheap_menu hf.menu hB)
  obtain ⟨c, hc, hcap, hbase⟩ := cheap_caps hf.menu hB
  let t := ENNReal.ofReal τ
  let p := ENNReal.ofReal (1 / L)
  have hep : ENNReal.ofReal L * p = 1 := reciprocal_real_product hL
  have hop : opt μ ≤ ENNReal.ofReal L * p := hopt.le.trans hep.ge
  have hloss : clippedMean μ L * p ≤ t :=
    GoodCut.clipped_loss hμ hind hopt.le hτ.le hband.low hep.le
  have hdel : coreRevenue μ f L ≤ coreRevenue μ g L + t := by
    refine (cheap_deletion_bound hμ hind hf hg hL ?_ hop).trans
      (add_le_add le_rfl hloss)
    linarith
  have hupp : (∫⁻ v in tailRegion n H, ENNReal.ofReal (f v).2 ∂μ) ≤
      residualRevenue μ c H + t := by
    exact (hf.tail_upper hμ hind hH.le c hbase).trans
      (add_le_add le_rfl (TailBand.overhead_le hμ hind hopt.le hτ.le hband))
  have hiso : opt μ ≤ ENNReal.ofReal (τ ^ 2 * H) * ENNReal.ofReal τ := by
    rw [hopt, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg τ) hH.le),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hband.isolation
  refine ⟨V, g, c, hg, ?_, hc, hcap, ?_⟩
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro U u hu hucap happ
    have hleak : revenue (μ.map (eraseTail L)) u ≤ coreRevenue μ u L + t :=
      (erased_revenue_le_core hμ hind hu hL hop).trans (add_le_add le_rfl hloss)
    have hcore : coreRevenue μ f H ≤ coreRevenue μ u L + t + t + t + t := by
      calc
        _ ≤ coreRevenue μ f L + t := hsmall
        _ ≤ coreRevenue μ g L + t + t := add_le_add hdel le_rfl
        _ ≤ revenue (μ.map (eraseTail L)) g + t + t :=
          add_le_add (add_le_add (core_le_erased_revenue hg L) le_rfl) le_rfl
        _ ≤ revenue (μ.map (eraseTail L)) u + t + t + t :=
          add_le_add (add_le_add happ le_rfl) le_rfl
        _ ≤ _ := add_le_add (add_le_add (add_le_add hleak le_rfl) le_rfl) le_rfl
    obtain ⟨T, z, hz, hcard, hrev⟩ := recover_residual_revenue hμ hind
      (by simp [hopt]) hu c hτ hτ1.le hL.le hband.gap hband.price hτ hiso hc hucap
    have htwo : ENNReal.ofReal (2 * τ) = t + t := by
      rw [two_mul, ENNReal.ofReal_add hτ.le hτ.le]
    rw [hopt, mul_one, htwo] at hrev
    have htotal : ENNReal.ofReal (1 - τ) ≤ revenue μ z + ENNReal.ofReal (8 * τ) := by
      calc
        _ ≤ revenue μ f := hnear
        _ = coreRevenue μ f H +
            (∫⁻ v in tailRegion n H, ENNReal.ofReal (f v).2 ∂μ) :=
          (core_add_tail μ hf H).symm
        _ ≤ (coreRevenue μ u L + t + t + t + t) + (residualRevenue μ c H + t) :=
          add_le_add hcore hupp
        _ = (coreRevenue μ u L + residualRevenue μ c H) + (t + t + t + t + t) := by
          ac_rfl
        _ ≤ (revenue μ z + (t + t) + t) + (t + t + t + t + t) :=
          add_le_add hrev le_rfl
        _ = _ := by
          rw [eight_error_units hτ.le]
          unfold t
          ac_rfl
    refine ⟨T, z, hz, hcard, ?_⟩
    have h8 : 0 ≤ 8 * τ := mul_nonneg (by norm_num) hτ.le
    rw [show 1 - 9 * τ = (1 - τ) - 8 * τ by ring,
      ENNReal.ofReal_sub (1 - τ) h8, tsub_le_iff_right]
    exact htotal

/-- The choices of cutoffs are independent of both n and the distribution.
The input to the remaining bounded compression problem has bounded prices,
bounded values, a uniform total mean bound, and independent coordinates. -/
theorem normalized_bounded_reduction {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ A : Finset ℝ, (∀ L ∈ A, 1 ≤ L) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ μ : Measure (Values n), IsProbabilityMeasure μ →
        (∀ᵐ v ∂μ, 0 ≤ v) →
        iIndepFun (fun (i : Fin n) (v : Values n) => v i) μ → opt μ = 1 →
        ∃ L ∈ A, BoundedDraw μ (eraseTail L) L (2 * (L + 2)) ∧
          ∃ (S : Finset (Offer n)) (f : Values n → Offer n) (c : Values n),
            CoreTransfer μ τ L S f c := by
  classical
  obtain ⟨P, hP, hs⟩ := finite_tail_bands hτ hτ1
  refine ⟨P.image Prod.fst, ?_, ?_⟩
  · intro L hL
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL
    exact (hP p hp).low.one_le
  · intro n _ μ hprob hμ hind hopt
    letI : IsProbabilityMeasure μ := hprob
    obtain ⟨S, f, hf, hnear⟩ := exists_near_optimal_finite hμ
      (by simp [hopt]) (by simp [hopt]) hτ hτ1
    rw [hopt, mul_one] at hnear
    have hF (x : ℝ) : coreRevenue μ f x ≤ 1 :=
      (coreRevenue_le_revenue μ hf x).trans ((hf.revenue_le_opt μ).trans hopt.le)
    obtain ⟨p, hp, hsmall⟩ := hs (coreRevenue μ f) hF
    have hb := hP p hp
    exact ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
      boundedDraw_eraseTail hμ hind hopt.le hb.low.pos.le,
      core_transfer_of_band hμ hind hopt hτ hτ1 hb hf hnear.le hsmall⟩

/-! A measurable allocation selector is needed to integrate the allocations
of a finite menu when defining averaged offers. Payment measurability alone
would not suffice for those conditional expectations. -/

theorem finite_measurable_best (S : Finset (Offer n)) (hS : S.Nonempty) :
    ∃ f : Values n → Offer n, Measurable f ∧ ∀ v, Best (↑S) v (f v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert a S ha ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨g, hg, hgBest⟩ := ih hne
      let E := {v : Values n | Best (↑(insert a S)) v a}
      have hE : MeasurableSet E := measurable_best_region (insert a S)
        (Finset.mem_insert_self a S)
      let f := E.piecewise (fun _ => a) g
      refine ⟨f, measurable_const.piecewise hE hg, ?_⟩
      intro v
      by_cases hv : v ∈ E
      · have he : f v = a := Set.piecewise_eq_of_mem E _ _ hv
        rw [he]
        exact hv
      · have he : f v = g v := Set.piecewise_eq_of_notMem E _ _ hv
        rw [he]
        obtain ⟨b, hb⟩ := finite_best (insert a S) hS v
        have hbS : b ∈ S := by
          rcases Finset.mem_insert.mp hb.mem with h | h
          · subst b
            exact (hv hb).elim
          · exact h
        have hbg : Best (↑S) v b := by
          refine ⟨hbS, ?_, ?_⟩
          · intro c hc
            exact hb.optimal c (Finset.mem_insert_of_mem hc)
          · intro c hc
            exact hb.ties c (Finset.mem_insert_of_mem hc)
        have hpay := hbg.payment_eq (hgBest v)
        have hu : utility v b = utility v (g v) := le_antisymm
          ((hgBest v).optimal b hbS) (hbg.optimal _ (hgBest v).mem)
        refine ⟨Finset.mem_insert_of_mem (hgBest v).mem, ?_, ?_⟩
        · intro c hc
          exact (hb.optimal c hc).trans hu.le
        · intro c hc hcEq
          exact (hb.ties c hc (hcEq.trans hu.symm)).trans hpay.le
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst S
      refine ⟨fun _ => a, measurable_const, ?_⟩
      intro v
      refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro b hb
        have heq : b = a := by simpa using hb
        subst b
        exact le_rfl
      · intro b hb _
        have heq : b = a := by simpa using hb
        subst b
        exact le_rfl

theorem finite_measurable_implementation (S : Finset (Offer n))
    (hS : IsMenu (↑S : Set (Offer n))) :
    ∃ f : Values n → Offer n, Implements (↑S) f ∧ Measurable f ∧
      ∀ v, Best (↑S) v (f v) := by
  obtain ⟨f, hf, hb⟩ := finite_measurable_best S ⟨0, hS.outside⟩
  exact ⟨f, ⟨hS, fun v _ => hb v, hf.snd⟩, hf, hb⟩

theorem measurable_selected_utility {f : Values n → Offer n} (hf : Measurable f) :
    Measurable (fun v => utility v (f v)) := by
  unfold utility
  exact (measurable_real_sum Finset.univ
    (fun i (v : Values n) => v i * (f v).1 i)
    (fun i => (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hf.fst))).sub hf.snd

/-! Independent weights at overwritten coordinates. The factors are
removed only after the sampled coordinates have been overwritten. The
nonnegative function being integrated may depend on every other draw. -/

section WeightHelpers

variable {ι Ω : Type*} [MeasurableSpace Ω]

theorem measurable_ennreal_prod (s : Finset ι) (F : ι → Ω → ℝ≥0∞)
    (hF : ∀ i, Measurable (F i)) :
    Measurable (fun v => ∏ i ∈ s, F i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact measurable_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hF i).mul ih

end WeightHelpers

set_option maxHeartbeats 1600000 in
theorem lintegral_one_independent_weight {μ : Measure (Values n)}
    [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (i : Fin n) {U : Values n → ℝ≥0∞} (hU : Measurable U)
    (hu : ∀ v : Values n, ∀ r : ℝ, U (Function.update v i r) = U v)
    {W : ℝ → ℝ≥0∞} (hW : Measurable W) :
    (∫⁻ v, U v * W (v i) ∂μ) =
      (∫⁻ v, U v ∂μ) * (∫⁻ v, W (v i) ∂μ) := by
  have hm : Measurable (fun v : Values n => W (v i)) :=
    hW.comp (measurable_pi_apply i)
  have he (w : Values n) :
      (∫⁻ v, U (Function.update w i (v i)) *
        W (Function.update w i (v i) i) ∂μ) = (∫⁻ v, W (v i) ∂μ) * U w := by
    simp only [hu, Function.update_self]
    rw [lintegral_const_mul _ hm, mul_comm]
  calc
    _ = ∫⁻ w, ∫⁻ v, U (Function.update w i (v i)) *
          W (Function.update w i (v i) i) ∂μ ∂μ :=
      lintegral_resample hind i (F := fun v => U v * W (v i)) (hU.mul hm)
    _ = ∫⁻ w, (∫⁻ v, W (v i) ∂μ) * U w ∂μ := by
      apply lintegral_congr_ae
      exact Eventually.of_forall he
    _ = _ := by rw [lintegral_const_mul _ hU, mul_comm]

/-- The invariant function can include the maximization over all old
menu options. Each index occurs once in the product. -/
theorem lintegral_independent_weights {μ : Measure (Values n)}
    [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (I : Finset (Fin n)) {U : Values n → ℝ≥0∞} (hU : Measurable U)
    (hu : ∀ i ∈ I, ∀ v : Values n, ∀ r : ℝ, U (Function.update v i r) = U v)
    (W : Fin n → ℝ → ℝ≥0∞) (hW : ∀ i, Measurable (W i)) :
    (∫⁻ v, U v * ∏ i ∈ I, W i (v i) ∂μ) =
      (∫⁻ v, U v ∂μ) * ∏ i ∈ I, ∫⁻ v, W i (v i) ∂μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    let G (v : Values n) := U v * ∏ j ∈ I, W j (v j)
    have hG : Measurable G := hU.mul (measurable_ennreal_prod I
      (fun j (v : Values n) => W j (v j))
      (fun j => (hW j).comp (measurable_pi_apply j)))
    have hg (v : Values n) (r : ℝ) : G (Function.update v i r) = G v := by
      unfold G
      rw [hu i (Finset.mem_insert_self _ _) v r]
      apply congrArg (fun t => U v * t)
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := by
        intro he
        subst j
        exact hi hj
      rw [Function.update_of_ne hji]
    have he (v : Values n) :
        U v * (W i (v i) * ∏ j ∈ I, W j (v j)) = G v * W i (v i) := by
      unfold G
      ac_rfl
    have hrest : (∫⁻ v, G v ∂μ) =
        (∫⁻ v, U v ∂μ) * ∏ j ∈ I, ∫⁻ v, W j (v j) ∂μ := by
      exact ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi, he]
    rw [lintegral_one_independent_weight hind i hG hg (hW i), hrest]
    ac_rfl

def overwrite (J : Finset (Fin n)) (z v : Values n) : Values n :=
  fun i => if i ∈ J then z i else v i

theorem measurable_overwrite (J : Finset (Fin n)) (z : Values n) :
    Measurable (overwrite J z) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ J
  · simp only [overwrite, if_pos hi]
    exact measurable_const
  · simp only [overwrite, if_neg hi]
    exact measurable_pi_apply i

theorem overwrite_update {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J)
    (z v : Values n) (r : ℝ) :
    overwrite J z (Function.update v i r) = overwrite J z v := by
  funext j
  by_cases hj : j ∈ J
  · simp only [overwrite, if_pos hj]
  · have hji : j ≠ i := by
      intro he
      subst j
      exact hj hi
    simp only [overwrite, if_neg hj, Function.update_of_ne hji]

theorem lintegral_overwritten_weights {μ : Measure (Values n)}
    [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    {I J : Finset (Fin n)} (hIJ : I ⊆ J) (z : Values n)
    {U : Values n → ℝ≥0∞} (hU : Measurable U)
    (W : Fin n → ℝ → ℝ≥0∞) (hW : ∀ i, Measurable (W i)) :
    (∫⁻ v, U (overwrite J z v) * ∏ i ∈ I, W i (v i) ∂μ) =
      (∫⁻ v, U (overwrite J z v) ∂μ) * ∏ i ∈ I, ∫⁻ v, W i (v i) ∂μ := by
  refine lintegral_independent_weights hind I (hU.comp (measurable_overwrite J z))
    ?_ W hW
  intro i hi v r
  change U (overwrite J z (Function.update v i r)) = U (overwrite J z v)
  rw [overwrite_update (hIJ hi)]

/-- A successful tuple must use distinct actual coordinates. The sampling
probabilities may depend on all latent draws. Only their pointwise upper
bound by the corresponding coordinate weights is needed. -/
theorem sampled_overwrite_le {ι : Type*} {μ : Measure (Values n)}
    [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (slots : Finset ι) (σ : ι → Fin n) (hinj : Set.InjOn σ (↑slots))
    (J : Finset (Fin n)) (hJ : ∀ s ∈ slots, σ s ∈ J) (z : Values n)
    {U : Values n → ℝ≥0∞} (hU : Measurable U)
    (W : Fin n → ℝ → ℝ≥0∞) (hW : ∀ i, Measurable (W i))
    (p : ι → Values n → ℝ≥0∞)
    (hp : ∀ s ∈ slots, ∀ v, p s v ≤ W (σ s) (v (σ s))) :
    (∫⁻ v, U (overwrite J z v) * ∏ s ∈ slots, p s v ∂μ) ≤
      (∫⁻ v, U (overwrite J z v) ∂μ) *
        ∏ s ∈ slots, ∫⁻ v, W (σ s) (v (σ s)) ∂μ := by
  classical
  let I := slots.image σ
  have hIJ : I ⊆ J := by
    intro i hi
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
    exact hJ s hs
  have he (v : Values n) :
      (∏ i ∈ I, W i (v i)) = ∏ s ∈ slots, W (σ s) (v (σ s)) := by
    unfold I
    exact Finset.prod_image hinj
  have he' : (∏ i ∈ I, ∫⁻ v, W i (v i) ∂μ) =
      ∏ s ∈ slots, ∫⁻ v, W (σ s) (v (σ s)) ∂μ := by
    unfold I
    exact Finset.prod_image hinj
  calc
    _ ≤ ∫⁻ v, U (overwrite J z v) * ∏ i ∈ I, W i (v i) ∂μ := by
      apply lintegral_mono
      intro v
      change U (overwrite J z v) * (∏ s ∈ slots, p s v) ≤
        U (overwrite J z v) * (∏ i ∈ I, W i (v i))
      rw [he v]
      apply mul_le_mul_of_nonneg_left _ bot_le
      exact Finset.prod_le_prod' (fun s hs => hp s hs v)
    _ = (∫⁻ v, U (overwrite J z v) ∂μ) * ∏ i ∈ I, ∫⁻ v, W i (v i) ∂μ :=
      lintegral_overwritten_weights hind hIJ z hU W hW
    _ = _ := by rw [he']

/-- Specialization to the maximum utility of a finite menu. The chosen
allocation may depend on all the latent draws at the offer state. At the
true state the utility is evaluated after all true marks are installed. -/
theorem sampled_best_utility_le {ι : Type*} {μ : Measure (Values n)}
    [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun (j : Fin n) (v : Values n) => v j) μ)
    (S : Finset (Offer n)) (hS : IsMenu (↑S : Set (Offer n)))
    (slots : Finset ι) (σ : ι → Fin n) (hinj : Set.InjOn σ (↑slots))
    (J : Finset (Fin n)) (hJ : ∀ s ∈ slots, σ s ∈ J) (z : Values n)
    (W : Fin n → ℝ → ℝ≥0∞) (hW : ∀ i, Measurable (W i))
    (p : ι → Values n → ℝ≥0∞)
    (hp : ∀ s ∈ slots, ∀ v, p s v ≤ W (σ s) (v (σ s))) :
    ∃ f : Values n → Offer n, Implements (↑S) f ∧ Measurable f ∧
      (∀ v, Best (↑S) v (f v)) ∧
      (∫⁻ v, ENNReal.ofReal (utility (overwrite J z v) (f (overwrite J z v))) *
        ∏ s ∈ slots, p s v ∂μ) ≤
      (∫⁻ v, ENNReal.ofReal (utility (overwrite J z v) (f (overwrite J z v))) ∂μ) *
        ∏ s ∈ slots, ∫⁻ v, W (σ s) (v (σ s)) ∂μ := by
  obtain ⟨f, hf, hm, hb⟩ := finite_measurable_implementation S hS
  refine ⟨f, hf, hm, hb, ?_⟩
  exact sampled_overwrite_le hind slots σ hinj J hJ z
    (measurable_selected_utility hm).ennreal_ofReal W hW p hp

end FE171


namespace FE171

open Filter

variable {n : ℕ}

/-! Positive changes of monetary units. The allocation vector is unchanged.
Both utility comparisons and the payment tie rule are transported. -/

def scaleValues (r : ℝ) (v : Values n) : Values n := fun i => r * v i

def scalePayment (r : ℝ) (a : Offer n) : Offer n := (a.1, r * a.2)

def scaleChoice (r : ℝ) (f : Values n → Offer n) (v : Values n) : Offer n :=
  scalePayment r (f (scaleValues r⁻¹ v))

theorem measurable_scaleValues (r : ℝ) : Measurable (scaleValues (n := n) r) := by
  apply Measurable.of_eval
  intro i
  exact measurable_const.mul (measurable_pi_apply i)

theorem scaleValues_nonneg {r : ℝ} (hr : 0 ≤ r) {v : Values n} (hv : 0 ≤ v) :
    0 ≤ scaleValues r v := fun i => mul_nonneg hr (hv i)

theorem scaleValues_inv_mul {r : ℝ} (hr : r ≠ 0) (v : Values n) :
    scaleValues r⁻¹ (scaleValues r v) = v := by
  funext i
  change r⁻¹ * (r * v i) = v i
  rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]

theorem scaleValues_mul_inv {r : ℝ} (hr : r ≠ 0) (v : Values n) :
    scaleValues r (scaleValues r⁻¹ v) = v := by
  funext i
  change r * (r⁻¹ * v i) = v i
  rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]

theorem scaled_utility (r : ℝ) (v : Values n) (a : Offer n) :
    utility (scaleValues r v) (scalePayment r a) = r * utility v a := by
  change (∑ i, r * v i * a.1 i) - r * a.2 = r * ((∑ i, v i * a.1 i) - a.2)
  rw [mul_sub, Finset.mul_sum]
  simp only [mul_assoc]

theorem IsMenu.scale {M : Set (Offer n)} (hM : IsMenu M)
    {r : ℝ} (hr : 0 ≤ r) : IsMenu (scalePayment r '' M) := by
  refine ⟨⟨0, hM.outside, ?_⟩, ?_⟩
  · change ((0 : Values n), r * 0) = ((0 : Values n), (0 : ℝ))
    rw [mul_zero]
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨mul_nonneg hr (hM.feasible a ha).1, (hM.feasible a ha).2⟩

theorem Best.scale {M : Set (Offer n)} {v : Values n} {a : Offer n}
    (ha : Best M v a) {r : ℝ} (hr : 0 < r) :
    Best (scalePayment r '' M) (scaleValues r v) (scalePayment r a) := by
  refine ⟨⟨a, ha.mem, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    rw [scaled_utility, scaled_utility]
    exact mul_le_mul_of_nonneg_left (ha.optimal b hb) hr.le
  · rintro _ ⟨b, hb, rfl⟩ he
    rw [scaled_utility, scaled_utility] at he
    have hu : utility v b = utility v a := mul_left_cancel₀ hr.ne' he
    exact mul_le_mul_of_nonneg_left (ha.ties b hb hu) hr.le

theorem Implements.scale {M : Set (Offer n)} {f : Values n → Offer n}
    (hf : Implements M f) {r : ℝ} (hr : 0 < r) :
    Implements (scalePayment r '' M) (scaleChoice r f) := by
  refine ⟨hf.menu.scale hr.le, ?_, ?_⟩
  · intro v hv
    have h := (hf.best (scaleValues r⁻¹ v)
      (scaleValues_nonneg (inv_pos.mpr hr).le hv)).scale hr
    rw [scaleValues_mul_inv hr.ne'] at h
    exact h
  · exact measurable_const.mul
      (hf.payment_measurable.comp (measurable_scaleValues r⁻¹))

theorem Implements.scaled_revenue {M : Set (Offer n)} {f : Values n → Offer n}
    (hf : Implements M f) (μ : Measure (Values n)) {r : ℝ} (hr : 0 < r) :
    revenue (μ.map (scaleValues r)) (scaleChoice r f) =
      ENNReal.ofReal r * revenue μ f := by
  unfold revenue
  rw [lintegral_map (hf.scale hr).payment_measurable.ennreal_ofReal
    (measurable_scaleValues r)]
  simp only [scaleChoice, scaleValues_inv_mul hr.ne', scalePayment,
    ENNReal.ofReal_mul hr.le]
  exact lintegral_const_mul _ hf.payment_measurable.ennreal_ofReal

theorem scale_map_inverse (μ : Measure (Values n)) {r : ℝ} (hr : r ≠ 0) :
    (μ.map (scaleValues r)).map (scaleValues r⁻¹) = μ := by
  have he : (scaleValues (n := n) r⁻¹) ∘ scaleValues r = id := by
    funext v
    exact scaleValues_inv_mul hr v
  rw [Measure.map_map (measurable_scaleValues r⁻¹) (measurable_scaleValues r),
    he, Measure.map_id]

theorem scale_map_inverse' (μ : Measure (Values n)) {r : ℝ} (hr : r ≠ 0) :
    (μ.map (scaleValues r⁻¹)).map (scaleValues r) = μ := by
  have he : (scaleValues (n := n) r) ∘ scaleValues r⁻¹ = id := by
    funext v
    exact scaleValues_mul_inv hr v
  rw [Measure.map_map (measurable_scaleValues r) (measurable_scaleValues r⁻¹),
    he, Measure.map_id]

theorem scale_opt_lower (μ : Measure (Values n)) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * opt μ ≤ opt (μ.map (scaleValues r)) := by
  unfold opt
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun M => iSup_le fun f => iSup_le fun hf => ?_
  rw [← hf.scaled_revenue μ hr]
  exact (hf.scale hr).revenue_le_opt _

/-- Exact homogeneity of the unrestricted supremum. No integrability of
welfare, finiteness of the menu, or attainment of OPT is used. -/
theorem scale_opt (μ : Measure (Values n)) {r : ℝ} (hr : 0 < r) :
    opt (μ.map (scaleValues r)) = ENNReal.ofReal r * opt μ := by
  refine le_antisymm ?_ (scale_opt_lower μ hr)
  have h := scale_opt_lower (μ.map (scaleValues r)) (inv_pos.mpr hr)
  rw [scale_map_inverse μ hr.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h
    (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal r from bot_le)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
    ENNReal.ofReal_one, one_mul] at h'
  exact h'

/-! The product-law criterion is used both to transport independence and
to calculate the masses of individual profiles in a finite grid. -/

theorem coordinate_independence_criterion (μ : Measure (Values n))
    (X : Values n → Values n) :
    iIndepFun (fun (i : Fin n) (v : Values n) => X v i) μ ↔
      ∀ (s : Finset (Fin n)) (E : Fin n → Set ℝ),
        (∀ i ∈ s, MeasurableSet (E i)) →
        μ (⋂ i ∈ s, {v | X v i ∈ E i}) = ∏ i ∈ s, μ {v | X v i ∈ E i} := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul

theorem independent_coordinates_map {μ : Measure (Values n)}
    {X : Values n → Values n} (hX : Measurable X)
    (hind : iIndepFun (fun (i : Fin n) (v : Values n) => X v i) μ) :
    iIndepFun (fun (i : Fin n) (v : Values n) => v i) (μ.map X) := by
  classical
  apply (coordinate_independence_criterion (μ.map X) id).mpr
  intro s E hE
  have hc (i : Fin n) (hi : i ∈ s) : MeasurableSet {v : Values n | v i ∈ E i} :=
    (measurable_pi_apply i) (hE i hi)
  have hI : MeasurableSet (⋂ i ∈ s, {v : Values n | v i ∈ E i}) := by
    have he : (⋂ i ∈ s, {v : Values n | v i ∈ E i}) =
        ⋂ i : ↥s, {v : Values n | v i.val ∈ E i.val} := by
      ext v
      simp
    rw [he]
    exact MeasurableSet.iInter fun i => hc i.val i.property
  have he : X ⁻¹' (⋂ i ∈ s, {v : Values n | v i ∈ E i}) =
      ⋂ i ∈ s, {v | X v i ∈ E i} := by
    ext v
    simp
  change μ.map X (⋂ i ∈ s, {v : Values n | v i ∈ E i}) =
    ∏ i ∈ s, μ.map X {v : Values n | v i ∈ E i}
  rw [Measure.map_apply hX hI, he,
    (coordinate_independence_criterion μ X).mp hind s E hE]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Measure.map_apply hX (hc i hi)] <;> rfl

theorem measurableSet_nonnegative (n : ℕ) : MeasurableSet {v : Values n | 0 ≤ v} := by
  have he : {v : Values n | 0 ≤ v} = ⋂ i : Fin n, {v : Values n | 0 ≤ v i} := by
    ext v
    rw [Set.mem_iInter] <;> exact Iff.rfl
  rw [he]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le measurable_const (measurable_pi_apply i)

theorem map_nonnegative {μ : Measure (Values n)} {X : Values n → Values n}
    (hX : Measurable X) (hpos : ∀ᵐ v ∂μ, 0 ≤ X v) :
    ∀ᵐ v ∂(μ.map X), 0 ≤ v := by
  rw [ae_iff]
  change μ.map X {v : Values n | 0 ≤ v}ᶜ = 0
  rw [Measure.map_apply hX (measurableSet_nonnegative n).compl]
  exact ae_iff.mp hpos

/-- A normalized product law and a revenue-preserving restoration of any
finite menu, up to the original positive revenue scale. -/
theorem normalize_problem {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (hind : iIndepFun (fun (i : Fin n) (v : Values n) => v i) μ)
    (hpos : 0 < opt μ) (hfin : opt μ < ⊤) :
    ∃ ν : Measure (Values n), IsProbabilityMeasure ν ∧
      (∀ᵐ v ∂ν, 0 ≤ v) ∧
      iIndepFun (fun (i : Fin n) (v : Values n) => v i) ν ∧ opt ν = 1 ∧
      ∀ (S : Finset (Offer n)) (f : Values n → Offer n), Implements (↑S) f →
        ∃ (T : Finset (Offer n)) (g : Values n → Offer n),
          Implements (↑T) g ∧ T.card ≤ S.card ∧ revenue μ g = opt μ * revenue ν f := by
  classical
  let r := (opt μ).toReal
  have hr : 0 < r := ENNReal.toReal_pos hpos.ne' hfin.ne
  have he : ENNReal.ofReal r = opt μ := ENNReal.ofReal_toReal hfin.ne
  let ν := μ.map (scaleValues r⁻¹)
  have hνprob : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.map_apply (measurable_scaleValues r⁻¹) MeasurableSet.univ]
    simp
  have hνpos : ∀ᵐ v ∂ν, 0 ≤ v := by
    exact map_nonnegative (measurable_scaleValues r⁻¹)
      (hμ.mono fun _ hv => scaleValues_nonneg (inv_pos.mpr hr).le hv)
  have hνind : iIndepFun (fun (i : Fin n) (v : Values n) => v i) ν := by
    refine independent_coordinates_map (measurable_scaleValues r⁻¹) ?_
    exact hind.comp (fun _ (x : ℝ) => r⁻¹ * x)
      (fun _ => measurable_const.mul measurable_id)
  have hνopt : opt ν = 1 := by
    unfold ν
    rw [scale_opt μ (inv_pos.mpr hr), ← he,
      ← ENNReal.ofReal_mul (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne',
      ENNReal.ofReal_one]
  refine ⟨ν, hνprob, hνpos, hνind, hνopt, ?_⟩
  intro S f hf
  let T := S.image (scalePayment r)
  have hT : (↑T : Set (Offer n)) = scalePayment r '' (↑S : Set (Offer n)) := by
    ext a
    simp [T]
  refine ⟨T, scaleChoice r f, ?_, Finset.card_image_le, ?_⟩
  · rw [hT]
    exact hf.scale hr
  · have hback : ν.map (scaleValues r) = μ := scale_map_inverse' μ hr.ne'
    have h := hf.scaled_revenue ν hr
    rw [hback, he] at h
    exact h

/-! Coordinatewise allocation caps. A cap of zero forces every old
allocation on that good to vanish. The transformed value law need not have
positive revenue. -/

def capValues (c v : Values n) : Values n := fun i => c i * v i

def capOffer (c : Values n) (a : Offer n) : Offer n := (capValues c a.1, a.2)

def uncapOffer (c : Values n) (a : Offer n) : Offer n :=
  (fun i => a.1 i / c i, a.2)

theorem measurable_capValues (c : Values n) : Measurable (capValues c) := by
  apply Measurable.of_eval
  intro i
  exact measurable_const.mul (measurable_pi_apply i)

theorem capValues_nonneg {c v : Values n} (hc : ∀ i, 0 ≤ c i) (hv : 0 ≤ v) :
    0 ≤ capValues c v := fun i => mul_nonneg (hc i) (hv i)

theorem capValues_le {c v : Values n} (hc : ∀ i, c i ≤ 1) (hv : 0 ≤ v) :
    capValues c v ≤ v := fun i => mul_le_of_le_one_left (hv i) (hc i)

theorem utility_capOffer (c v : Values n) (a : Offer n) :
    utility v (capOffer c a) = utility (capValues c v) a := by
  change (∑ i, v i * (c i * a.1 i)) - a.2 = (∑ i, c i * v i * a.1 i) - a.2
  apply congrArg (fun x => x - a.2)
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem Feasible.cap {a : Offer n} (ha : Feasible a) {c : Values n}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    Feasible (capOffer c a) ∧ ∀ i, (capOffer c a).1 i ≤ c i := by
  have hle (i : Fin n) : c i * a.1 i ≤ c i :=
    mul_le_of_le_one_right (hc i).1 (ha.2 i).2
  exact ⟨⟨ha.1, fun i => ⟨mul_nonneg (hc i).1 (ha.2 i).1,
    (hle i).trans (hc i).2⟩⟩, hle⟩

theorem Feasible.uncap {a : Offer n} (ha : Feasible a) {c : Values n}
    (hc : ∀ i, 0 ≤ c i) (hcap : ∀ i, a.1 i ≤ c i) :
    Feasible (uncapOffer c a) := by
  refine ⟨ha.1, ?_⟩
  intro i
  change 0 ≤ a.1 i / c i ∧ a.1 i / c i ≤ 1
  by_cases hi : c i = 0
  · simp [hi]
  · have hp : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm hi)
    refine ⟨div_nonneg (ha.2 i).1 (hc i), (div_le_iff₀ hp).mpr ?_⟩
    rw [one_mul]
    exact hcap i

theorem cap_uncap {a : Offer n} (ha : Feasible a) {c : Values n}
    (hcap : ∀ i, a.1 i ≤ c i) : capOffer c (uncapOffer c a) = a := by
  refine Prod.ext ?_ rfl
  funext i
  change c i * (a.1 i / c i) = a.1 i
  by_cases hi : c i = 0
  · have hz := le_antisymm ((hcap i).trans hi.le) (ha.2 i).1
    rw [hi, zero_mul, hz]
  · rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hi, mul_one]

theorem utility_uncapOffer {a : Offer n} (ha : Feasible a) {c : Values n}
    (hcap : ∀ i, a.1 i ≤ c i) (v : Values n) :
    utility (capValues c v) (uncapOffer c a) = utility v a := by
  rw [← utility_capOffer, cap_uncap ha hcap]

theorem Best.image_same_payment {M : Set (Offer n)} {v : Values n} {a : Offer n}
    (ha : Best M v a) (w : Values n) (F : Offer n → Offer n)
    (hp : ∀ b, (F b).2 = b.2)
    (hu : ∀ b ∈ M, utility w (F b) = utility v b) :
    Best (F '' M) w (F a) := by
  refine ⟨⟨a, ha.mem, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    rw [hu b hb, hu a ha.mem]
    exact ha.optimal b hb
  · rintro _ ⟨b, hb, rfl⟩ he
    rw [hu b hb, hu a ha.mem] at he
    rw [hp b, hp a]
    exact ha.ties b hb he

theorem IsMenu.cap_image {M : Set (Offer n)} (hM : IsMenu M) {c : Values n}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) : IsMenu (capOffer c '' M) := by
  refine ⟨⟨0, hM.outside, ?_⟩, ?_⟩
  · refine Prod.ext ?_ rfl
    funext i
    exact mul_zero (c i)
  · rintro _ ⟨a, ha, rfl⟩
    exact ((hM.feasible a ha).cap hc).1

theorem IsMenu.uncap_image {M : Set (Offer n)} (hM : IsMenu M) {c : Values n}
    (hc : ∀ i, 0 ≤ c i) (hcap : ∀ a ∈ M, ∀ i, a.1 i ≤ c i) :
    IsMenu (uncapOffer c '' M) := by
  refine ⟨⟨0, hM.outside, ?_⟩, ?_⟩
  · refine Prod.ext ?_ rfl
    funext i
    exact zero_div (c i)
  · rintro _ ⟨a, ha, rfl⟩
    exact (hM.feasible a ha).uncap hc (hcap a ha)

theorem measurable_total_value (n : ℕ) : Measurable (fun v : Values n => ∑ i, v i) :=
  measurable_real_sum Finset.univ (fun i (v : Values n) => v i)
    (fun i => measurable_pi_apply i)

theorem BoundedDraw.enlarge {μ : Measure (Values n)} {X : Values n → Values n}
    {L m L' m' : ℝ} (hX : BoundedDraw μ X L m)
    (hL : L ≤ L') (hm : m ≤ m') : BoundedDraw μ X L' m' := by
  exact ⟨hX.measurable, hX.bounds.mono (fun _ hv =>
    ⟨hv.1, fun i => (hv.2 i).trans hL⟩), hX.independent,
    hX.mean.trans (ENNReal.ofReal_le_ofReal hm)⟩

theorem BoundedDraw.cap {μ : Measure (Values n)} {X : Values n → Values n}
    {L m : ℝ} (hX : BoundedDraw μ X L m) {c : Values n}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    BoundedDraw μ (fun v => capValues c (X v)) L m := by
  have hm : Measurable (fun v => capValues c (X v)) :=
    (measurable_capValues c).comp hX.measurable
  refine ⟨hm, ?_, ?_, ?_⟩
  · refine hX.bounds.mono fun v hv => ?_
    exact ⟨capValues_nonneg (fun i => (hc i).1) hv.1,
      fun i => (capValues_le (fun j => (hc j).2) hv.1 i).trans (hv.2 i)⟩
  · exact hX.independent.comp (fun i (x : ℝ) => c i * x)
      (fun _ => measurable_const.mul measurable_id)
  · have hmean := hX.mean
    rw [lintegral_map (measurable_total_value n).ennreal_ofReal hX.measurable] at hmean
    rw [lintegral_map (measurable_total_value n).ennreal_ofReal hm]
    refine le_trans ?_ hmean
    apply lintegral_mono_ae
    refine hX.bounds.mono fun v hv => ?_
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
      capValues_le (fun j => (hc j).2) hv.1 i)

theorem revenue_map_eq_of_ae {μ : Measure (Values n)}
    {X Y : Values n → Values n} (hX : Measurable X) (hY : Measurable Y)
    {M N : Set (Offer n)} {f g : Values n → Offer n}
    (hf : Implements M f) (hg : Implements N g)
    (he : ∀ᵐ v ∂μ, (f (X v)).2 = (g (Y v)).2) :
    revenue (μ.map X) f = revenue (μ.map Y) g := by
  unfold revenue
  rw [lintegral_map hf.payment_measurable.ennreal_ofReal hX,
    lintegral_map hg.payment_measurable.ennreal_ofReal hY]
  apply lintegral_congr_ae
  exact he.mono fun _ hv => congrArg ENNReal.ofReal hv

/-- A common bound R may be used for prices, values and total mean.
The constants C and d have to work for every dimension and every law. -/
def BoundedTask (R η : ℝ) (C d : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ μ : Measure (Values n), IsProbabilityMeasure μ →
    ∀ X : Values n → Values n, BoundedDraw μ X R R →
      ∀ (S : Finset (Offer n)) (f : Values n → Offer n),
        Implements (↑S) f → (∀ a ∈ S, a.2 ≤ R) →
        ∃ (T : Finset (Offer n)) (g : Values n → Offer n),
          Implements (↑T) g ∧ T.card ≤ C * n ^ d ∧ (∀ a ∈ T, a.2 ≤ R) ∧
          revenue (μ.map X) f ≤ revenue (μ.map X) g + ENNReal.ofReal η

/-- Applying uncapped compression to scaled values preserves arbitrary
coordinate caps and the entire expected revenue guarantee. -/
theorem BoundedTask.with_caps {R η : ℝ} {C d : ℕ} (h : BoundedTask R η C d)
    (hn : 1 ≤ n) {μ : Measure (Values n)} [hprob : IsProbabilityMeasure μ]
    {X : Values n → Values n} (hX : BoundedDraw μ X R R)
    {S : Finset (Offer n)} {f : Values n → Offer n} (hf : Implements (↑S) f)
    (hprice : ∀ a ∈ S, a.2 ≤ R) (c : Values n)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hcap : ∀ a ∈ S, ∀ i, a.1 i ≤ c i) :
    ∃ (T : Finset (Offer n)) (g : Values n → Offer n),
      Implements (↑T) g ∧ T.card ≤ C * n ^ d ∧ (∀ a ∈ T, a.2 ≤ R) ∧
      (∀ a ∈ T, ∀ i, a.1 i ≤ c i) ∧
      revenue (μ.map X) f ≤ revenue (μ.map X) g + ENNReal.ofReal η := by
  classical
  let Y (v : Values n) := capValues c (X v)
  have hY : BoundedDraw μ Y R R := hX.cap hc
  let V := S.image (uncapOffer c)
  have hV : (↑V : Set (Offer n)) = uncapOffer c '' (↑S : Set (Offer n)) := by
    ext a
    simp [V]
  have hVm : IsMenu (↑V : Set (Offer n)) := by
    rw [hV]
    exact hf.menu.uncap_image (fun i => (hc i).1) hcap
  obtain ⟨k, hk⟩ := finite_implementation V hVm
  have hVp : ∀ a ∈ V, a.2 ≤ R := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact hprice b hb
  have hold : revenue (μ.map X) f = revenue (μ.map Y) k := by
    refine revenue_map_eq_of_ae hX.measurable hY.measurable hf hk ?_
    refine hX.bounds.mono fun v hv => ?_
    have hb := (hf.best (X v) hv.1).image_same_payment (Y v) (uncapOffer c)
      (fun _ => rfl) (fun a ha => utility_uncapOffer (hf.menu.feasible a ha)
        (hcap a ha) (X v))
    rw [← hV] at hb
    exact hb.payment_eq (hk.best (Y v) (capValues_nonneg (fun i => (hc i).1) hv.1))
  obtain ⟨U, u, hu, hUcard, hUp, hrev⟩ := h n hn μ hprob Y hY V k hk hVp
  let T := U.image (capOffer c)
  have hT : (↑T : Set (Offer n)) = capOffer c '' (↑U : Set (Offer n)) := by
    ext a
    simp [T]
  have hTm : IsMenu (↑T : Set (Offer n)) := by
    rw [hT]
    exact hu.menu.cap_image hc
  obtain ⟨g, hg⟩ := finite_implementation T hTm
  have hnew : revenue (μ.map Y) u = revenue (μ.map X) g := by
    refine revenue_map_eq_of_ae hY.measurable hX.measurable hu hg ?_
    refine hX.bounds.mono fun v hv => ?_
    have hv' : 0 ≤ Y v := capValues_nonneg (fun i => (hc i).1) hv.1
    have hb := (hu.best (Y v) hv').image_same_payment (X v) (capOffer c)
      (fun _ => rfl) (fun a _ => utility_capOffer c (X v) a)
    rw [← hT] at hb
    exact hb.payment_eq (hg.best (X v) hv.1)
  refine ⟨T, g, hg, Finset.card_image_le.trans hUcard, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact hUp b hb
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ((hu.menu.feasible b hb).cap hc).2
  · rw [hold, ← hnew]
    exact hrev

/-! Combining the bounded reduction with changes of units. -/

theorem menu_polynomial_absorb (C d n : ℕ) (hn : 1 ≤ n) :
    C * n ^ d + n ≤ (C + 1) * n ^ (d + 1) := by
  have hpow : 1 ≤ n ^ d := one_le_pow₀ hn
  have h₁ : n ^ d ≤ n ^ (d + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (Nat.zero_le _) hn
  have h₂ : n ≤ n ^ (d + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (Nat.zero_le _) hpow
  rw [add_mul, one_mul]
  exact add_le_add (Nat.mul_le_mul_left C h₁) h₂

/-- The unbounded problem reduces to one uniform bounded task for each
accuracy. In particular the bound on the input law is fixed before n. -/
theorem reduction_to_bounded {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ R η : ℝ, 1 ≤ R ∧ 0 < η ∧ η < 1 ∧
      ∀ C d : ℕ, BoundedTask R η C d →
        ∀ n : ℕ, 1 ≤ n → ∀ μ : Measure (Values n), IsProbabilityMeasure μ →
          (∀ᵐ v ∂μ, 0 ≤ v) →
          iIndepFun (fun (i : Fin n) (v : Values n) => v i) μ →
          0 < opt μ → opt μ < ⊤ →
          ∃ (T : Finset (Offer n)) (g : Values n → Offer n),
            Implements (↑T) g ∧ T.card ≤ (C + 1) * n ^ (d + 1) ∧
            ENNReal.ofReal (1 - ε) * opt μ ≤ revenue μ g := by
  classical
  let τ := ε / 10
  have hτ : 0 < τ := by unfold τ; linarith
  have hτ1 : τ < 1 := by unfold τ; linarith
  obtain ⟨A, hA, hred⟩ := normalized_bounded_reduction hτ hτ1
  obtain ⟨P, _, hP⟩ := Finset.exists_max_image (insert (1 : ℝ) A) id
    ⟨1, Finset.mem_insert_self _ _⟩
  have hP1 : 1 ≤ P := hP 1 (Finset.mem_insert_self _ _)
  let R := 2 * (P + 2)
  have hR : 1 ≤ R := by unfold R; linarith
  refine ⟨R, τ, hR, hτ, hτ1, ?_⟩
  intro C d htask n hn μ hprob hμ hind hpos hfin
  letI : IsProbabilityMeasure μ := hprob
  obtain ⟨ν, hνprob, hνpos, hνind, hνopt, hrestore⟩ :=
    normalize_problem hμ hind hpos hfin
  letI : IsProbabilityMeasure ν := hνprob
  obtain ⟨L, hLA, hX, S, f, c, hcore⟩ := hred n hn ν hνprob hνpos hνind hνopt
  have hLP : L ≤ P := hP L (Finset.mem_insert_of_mem hLA)
  have hLR : L ≤ R := by unfold R; linarith
  have hmR : 2 * (L + 2) ≤ R := by unfold R; linarith
  have hBR : 2 * L ≤ R := by unfold R; linarith
  have hX' : BoundedDraw ν (eraseTail L) R R := hX.enlarge hLR hmR
  obtain ⟨U, u, hu, hcard, _, hcap, happ⟩ := htask.with_caps hn hX'
    hcore.implementation (fun a ha => (hcore.priceBound a ha).trans hBR)
    c hcore.capBounds hcore.capped
  obtain ⟨V, k, hk, hkcard, hkrev⟩ := hcore.restore U u hu hcap happ
  obtain ⟨T, g, hg, hgcard, hgrev⟩ := hrestore V k hk
  refine ⟨T, g, hg, ?_, ?_⟩
  · exact hgcard.trans (hkcard.trans ((add_le_add hcard le_rfl).trans
      (menu_polynomial_absorb C d n hn)))
  · have hacc : 1 - ε ≤ 1 - 9 * τ := by unfold τ; linarith
    rw [hgrev, mul_comm (opt μ)]
    exact mul_le_mul_of_nonneg_right
      ((ENNReal.ofReal_le_ofReal hacc).trans hkrev) bot_le

/-! Finite support reduction. The discretization may depend on n. Its
cardinality will never enter the menu-size estimate. -/

def roundDown (h x : ℝ) : ℝ := (⌊x / h⌋₊ : ℝ) * h

theorem roundDown_monotone {h : ℝ} (hh : 0 < h) : Monotone (roundDown h) := by
  intro x y hxy
  unfold roundDown
  refine mul_le_mul_of_nonneg_right ?_ hh.le
  exact Nat.cast_le.mpr (Nat.floor_mono (div_le_div_of_nonneg_right hxy hh.le))

theorem roundDown_bounds {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    0 ≤ roundDown h x ∧ roundDown h x ≤ x ∧ x - roundDown h x ≤ h := by
  have hlo : (⌊x / h⌋₊ : ℝ) ≤ x / h := Nat.floor_le (div_nonneg hx hh.le)
  have hhi : x / h < (⌊x / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₁ := (le_div_iff₀ hh).mp hlo
  have h₂ := (div_lt_iff₀ hh).mp hhi
  unfold roundDown
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hh.le, h₁, by linarith only [h₂]⟩

/-- Every bounded independent draw has a finite-valued independent
coupling with arbitrarily small uniform total drift. Rounding down also
preserves the total mean bound. -/
theorem BoundedDraw.finite_rounding {μ : Measure (Values n)}
    {X : Values n → Values n} {R ρ : ℝ} (hX : BoundedDraw μ X R R)
    (hn : 1 ≤ n) (hρ : 0 < ρ) :
    ∃ (Y : Values n → Values n) (s : Finset ℝ),
      BoundedDraw μ Y R R ∧ (∀ x ∈ s, 0 ≤ x ∧ x ≤ R) ∧
      (∀ᵐ v ∂μ, ∀ i, Y v i ∈ s) ∧ (∀ᵐ v ∂μ, drift (X v) (Y v) ≤ ρ) := by
  classical
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let h := ρ / (n : ℝ)
  have hh : 0 < h := div_pos hρ hn'
  let Y (v : Values n) (i : Fin n) := roundDown h (X v i)
  let s := ((Finset.range (⌊R / h⌋₊ + 1)).image (fun k : ℕ => (k : ℝ) * h)).filter
    (fun x => 0 ≤ x ∧ x ≤ R)
  have hround : Measurable (roundDown h) := (roundDown_monotone hh).measurable
  have hYm : Measurable Y := by
    apply Measurable.of_eval
    intro i
    exact hround.comp ((measurable_pi_apply i).comp hX.measurable)
  have hb (v : Values n) (hv : 0 ≤ X v ∧ ∀ i, X v i ≤ R) (i : Fin n) :
      0 ≤ Y v i ∧ Y v i ≤ X v i ∧ X v i - Y v i ≤ h :=
    roundDown_bounds hh (hv.1 i)
  have hY : BoundedDraw μ Y R R := by
    refine ⟨hYm, ?_, ?_, ?_⟩
    · refine hX.bounds.mono fun v hv => ?_
      exact ⟨fun i => (hb v hv i).1,
        fun i => (hb v hv i).2.1.trans (hv.2 i)⟩
    · exact hX.independent.comp (fun _ => roundDown h) (fun _ => hround)
    · have hmean := hX.mean
      rw [lintegral_map (measurable_total_value n).ennreal_ofReal hX.measurable] at hmean
      rw [lintegral_map (measurable_total_value n).ennreal_ofReal hYm]
      refine le_trans ?_ hmean
      apply lintegral_mono_ae
      refine hX.bounds.mono fun v hv => ?_
      exact ENNReal.ofReal_le_ofReal
        (Finset.sum_le_sum fun i _ => (hb v hv i).2.1)
  refine ⟨Y, s, hY, fun x hx => (Finset.mem_filter.mp hx).2, ?_, ?_⟩
  · refine hX.bounds.mono fun v hv i => ?_
    have hk : ⌊X v i / h⌋₊ ≤ ⌊R / h⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (hv.2 i) hh.le)
    refine Finset.mem_filter.mpr ⟨?_, (hb v hv i).1, (hb v hv i).2.1.trans (hv.2 i)⟩
    exact Finset.mem_image.mpr ⟨⌊X v i / h⌋₊,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  · refine hX.bounds.mono fun v hv => ?_
    unfold drift
    calc
      _ ≤ ∑ _i : Fin n, h := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_of_nonneg (sub_nonneg.mpr (hb v hv i).2.1)]
        exact (hb v hv i).2.2
      _ = (n : ℝ) * h := by simp
      _ = ρ := by
        unfold h
        rw [mul_comm, div_mul_cancel₀ _ hn'.ne']

/-- Uniform-drift transfer by a price discount. This statement uses
expected payments directly and does not require measurable allocations. -/
theorem discount_transfer {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    {X Y : Values n → Values n} (hX : Measurable X) (hY : Measurable Y)
    {R ρ γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hxy : ∀ᵐ v ∂μ, 0 ≤ X v ∧ 0 ≤ Y v ∧ drift (Y v) (X v) ≤ ρ)
    {S : Finset (Offer n)} {f : Values n → Offer n} (hf : Implements (↑S) f)
    (hprice : ∀ a ∈ S, a.2 ≤ R) :
    ∃ (T : Finset (Offer n)) (g : Values n → Offer n),
      Implements (↑T) g ∧ T.card ≤ S.card ∧ (∀ a ∈ T, a.2 ≤ R) ∧
      revenue (μ.map X) f ≤ revenue (μ.map Y) g + ENNReal.ofReal (γ * R + 2 * ρ / γ) := by
  classical
  let T := S.image (discount γ)
  have hT : (↑T : Set (Offer n)) = discount γ '' (↑S : Set (Offer n)) := by
    ext a
    simp [T]
  have hm : IsMenu (↑T : Set (Offer n)) := by
    rw [hT]
    exact hf.menu.discount_image hγ1
  obtain ⟨g, hg⟩ := finite_implementation T hm
  refine ⟨T, g, hg, Finset.card_image_le, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact (mul_le_of_le_one_left (hf.menu.feasible b hb).1
      (sub_le_self 1 hγ.le)).trans (hprice b hb)
  · let e := γ * R + 2 * ρ / γ
    have hpt : ∀ᵐ v ∂μ, ENNReal.ofReal (f (X v)).2 ≤
        ENNReal.ofReal (g (Y v)).2 + ENNReal.ofReal e := by
      refine hxy.mono fun v hv => ?_
      have hb := hf.best (X v) hv.1
      have hw := hg.best (Y v) hv.2.1
      rw [hT] at hw
      have hl := discounted_payment_bound (x := Y v) (y := X v)
        hf.menu hγ hγ1 (le_refl (0 : ℝ)) hb.mem
        (fun a ha => by rw [add_zero]; exact hb.optimal a ha) hw
      rw [zero_add] at hl
      have hdist := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv.2.2 zero_le_two) hγ.le
      have hp := mul_le_mul_of_nonneg_left (hprice _ hb.mem) hγ.le
      have he : (f (X v)).2 ≤ (g (Y v)).2 + e := by
        unfold e
        linarith only [hl, hdist, hp]
      exact (ENNReal.ofReal_le_ofReal he).trans ENNReal.ofReal_add_le
    unfold revenue
    rw [lintegral_map hf.payment_measurable.ennreal_ofReal hX,
      lintegral_map hg.payment_measurable.ennreal_ofReal hY]
    calc
      _ ≤ ∫⁻ v, ENNReal.ofReal (g (Y v)).2 + ENNReal.ofReal e ∂μ :=
        lintegral_mono_ae hpt
      _ = _ := by
        have hmY : Measurable (fun v => ENNReal.ofReal (g (Y v)).2) :=
          hg.payment_measurable.ennreal_ofReal.comp hY
        rw [lintegral_add_left hmY]
        simp [e]

/-! Finite product tables. Individual row probabilities are allowed to be
zero. A grid may have arbitrarily many distinct values. -/

abbrev GridProfile (n : ℕ) (s : Finset ℝ) := Fin n → ↥s

def gridValues {s : Finset ℝ} (w : GridProfile n s) : Values n := fun i => (w i).val

def tableWeight {s : Finset ℝ} (p : Fin n → ↥s → ℝ) (w : GridProfile n s) : ℝ :=
  ∏ i, p i (w i)

def tableAverage {s : Finset ℝ} (p : Fin n → ↥s → ℝ)
    (F : GridProfile n s → ℝ) : ℝ := ∑ w, F w * tableWeight p w

theorem gridValues_injective (n : ℕ) (s : Finset ℝ) :
    Function.Injective (gridValues (n := n) (s := s)) := by
  intro w z h
  funext i
  apply Subtype.ext
  exact congrFun h i

theorem gridValues_nonneg {s : Finset ℝ} {R : ℝ}
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ R) (w : GridProfile n s) : 0 ≤ gridValues w :=
  fun i => (hs _ (w i).property).1

theorem tableWeight_nonneg {s : Finset ℝ} {p : Fin n → ↥s → ℝ}
    (hp : ∀ i a, 0 ≤ p i a) (w : GridProfile n s) : 0 ≤ tableWeight p w := by
  exact Finset.prod_nonneg fun i _ => hp i (w i)

theorem tableAverage_nonneg {s : Finset ℝ} {p : Fin n → ↥s → ℝ}
    (hp : ∀ i a, 0 ≤ p i a) {F : GridProfile n s → ℝ} (hF : ∀ w, 0 ≤ F w) :
    0 ≤ tableAverage p F := by
  exact Finset.sum_nonneg fun w _ => mul_nonneg (hF w) (tableWeight_nonneg hp w)

section Cells

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Fintype ι]

/-- Partition an integral by a finite list of distinct realized values.
The coverage hypothesis is only almost everywhere. -/
theorem lintegral_finite_cells (μ : Measure Ω) {X : Ω → α} (hX : Measurable X)
    (a : ι → α) (ha : Function.Injective a)
    (hcover : ∀ᵐ v ∂μ, ∃ i, X v = a i) (F : α → ℝ≥0∞) :
    (∫⁻ v, F (X v) ∂μ) = ∑ i, F (a i) * μ {v | X v = a i} := by
  classical
  let E (i : ι) := {v | X v = a i}
  let I (i : ι) := (E i).indicator (fun _ => F (a i))
  have hE (i : ι) : MeasurableSet (E i) := hX (measurableSet_singleton (a i))
  have hI (i : ι) : Measurable (I i) := measurable_const.indicator (hE i)
  have hpt : ∀ᵐ v ∂μ, F (X v) = ∑ i, I i v := by
    refine hcover.mono fun v hv => ?_
    obtain ⟨i, hi⟩ := hv
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · have hei : v ∈ E i := hi
      simp only [I, Set.indicator_of_mem hei, hi]
    · intro j _ hji
      have hn : v ∉ E j := by
        intro hj
        have hj' : X v = a j := hj
        exact hji (ha (hj'.symm.trans hi))
      exact Set.indicator_of_notMem hn _
  calc
    _ = ∫⁻ v, ∑ i, I i v ∂μ := lintegral_congr_ae hpt
    _ = ∑ i, ∫⁻ v, I i v ∂μ := lintegral_finite_charges μ Finset.univ I hI
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold I
      rw [lintegral_indicator (hE i), lintegral_const, Measure.restrict_apply_univ] <;> rfl

end Cells

def marginalTable (μ : Measure (Values n)) (X : Values n → Values n)
    (s : Finset ℝ) (i : Fin n) (a : ↥s) : ℝ :=
  (μ {v | X v i = a.val}).toReal

theorem marginalTable_nonneg (μ : Measure (Values n)) (X : Values n → Values n)
    (s : Finset ℝ) (i : Fin n) (a : ↥s) : 0 ≤ marginalTable μ X s i a :=
  ENNReal.toReal_nonneg

theorem marginalTable_sum {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    {X : Values n → Values n} (hX : Measurable X) {s : Finset ℝ}
    (hs : ∀ᵐ v ∂μ, ∀ i, X v i ∈ s) (i : Fin n) :
    (∑ a, marginalTable μ X s i a) = 1 := by
  have hcover : ∀ᵐ v ∂μ, ∃ a : ↥s, X v i = a.val :=
    hs.mono fun v hv => ⟨⟨X v i, hv i⟩, rfl⟩
  have hcell := lintegral_finite_cells μ ((measurable_pi_apply i).comp hX)
    (fun a : ↥s => a.val) Subtype.val_injective hcover (fun _ => 1)
  have he : (∑ a : ↥s, μ {v | X v i = a.val}) = 1 := by
    simpa using hcell.symm
  have hnn : 0 ≤ ∑ a, marginalTable μ X s i a :=
    Finset.sum_nonneg fun a _ => marginalTable_nonneg μ X s i a
  have hreal : ENNReal.ofReal (∑ a, marginalTable μ X s i a) = 1 := by
    rw [ofReal_finite_sum Finset.univ (marginalTable μ X s i)
      (marginalTable_nonneg μ X s i)]
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl fun a _ => ?_
    exact ENNReal.ofReal_toReal (measure_ne_top μ _)
  have h := congrArg ENNReal.toReal hreal
  rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] at h

theorem ofReal_marginal_product {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    (X : Values n → Values n) {s : Finset ℝ} (w : GridProfile n s)
    (I : Finset (Fin n)) :
    ENNReal.ofReal (∏ i ∈ I, marginalTable μ X s i (w i)) =
      ∏ i ∈ I, μ {v | X v i = (w i).val} := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      ENNReal.ofReal_mul (marginalTable_nonneg μ X s i (w i)), ih]
    unfold marginalTable
    rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]

theorem grid_event_probability {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    {X : Values n → Values n}
    (hind : iIndepFun (fun (i : Fin n) (v : Values n) => X v i) μ)
    {s : Finset ℝ} (w : GridProfile n s) :
    μ {v | X v = gridValues w} = ENNReal.ofReal (tableWeight (marginalTable μ X s) w) := by
  have h := (coordinate_independence_criterion μ X).mp hind Finset.univ
    (fun i => {(w i).val}) (fun _ _ => measurableSet_singleton _)
  have he : {v | X v = gridValues w} =
      ⋂ i ∈ Finset.univ, {v | X v i ∈ ({(w i).val} : Set ℝ)} := by
    ext v
    simp [funext_iff, gridValues]
  rw [he, h]
  exact (ofReal_marginal_product X w Finset.univ).symm

/-- The expected value of any measurable statistic nonnegative on the
grid is the ordinary finite product-table average. -/
theorem grid_lintegral {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    {X : Values n → Values n} (hX : Measurable X)
    (hind : iIndepFun (fun (i : Fin n) (v : Values n) => X v i) μ)
    {s : Finset ℝ} (hs : ∀ᵐ v ∂μ, ∀ i, X v i ∈ s)
    {F : Values n → ℝ} (hF : Measurable F)
    (hpos : ∀ w : GridProfile n s, 0 ≤ F (gridValues w)) :
    (∫⁻ v, ENNReal.ofReal (F v) ∂(μ.map X)) =
      ENNReal.ofReal (tableAverage (marginalTable μ X s) (fun w => F (gridValues w))) := by
  classical
  have hcover : ∀ᵐ v ∂μ, ∃ w : GridProfile n s, X v = gridValues w := by
    refine hs.mono fun v hv => ?_
    exact ⟨fun i => ⟨X v i, hv i⟩, rfl⟩
  have hm := marginalTable_nonneg μ X s
  have hnn (w : GridProfile n s) :
      0 ≤ F (gridValues w) * tableWeight (marginalTable μ X s) w :=
    mul_nonneg (hpos w) (tableWeight_nonneg hm w)
  rw [lintegral_map hF.ennreal_ofReal hX,
    lintegral_finite_cells μ hX gridValues (gridValues_injective n s) hcover
      (fun v => ENNReal.ofReal (F v))]
  unfold tableAverage
  rw [ofReal_finite_sum Finset.univ
    (fun w => F (gridValues w) * tableWeight (marginalTable μ X s) w) hnn]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [grid_event_probability hind w, ENNReal.ofReal_mul (hpos w)]

theorem grid_revenue {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    {X : Values n → Values n} {R : ℝ} (hX : BoundedDraw μ X R R)
    {s : Finset ℝ} (hs : ∀ᵐ v ∂μ, ∀ i, X v i ∈ s)
    (hgrid : ∀ x ∈ s, 0 ≤ x ∧ x ≤ R)
    {M : Set (Offer n)} {f : Values n → Offer n} (hf : Implements M f) :
    revenue (μ.map X) f = ENNReal.ofReal
      (tableAverage (marginalTable μ X s) (fun w => (f (gridValues w)).2)) := by
  exact grid_lintegral hX.measurable hX.independent hs hf.payment_measurable
    (fun w => (hf.menu.feasible _ (hf.best _ (gridValues_nonneg hgrid w)).mem).1)

theorem grid_mean_bound {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    {X : Values n → Values n} {R : ℝ} (hR : 0 ≤ R) (hX : BoundedDraw μ X R R)
    {s : Finset ℝ} (hs : ∀ᵐ v ∂μ, ∀ i, X v i ∈ s)
    (hgrid : ∀ x ∈ s, 0 ≤ x ∧ x ≤ R) :
    tableAverage (marginalTable μ X s) (fun w => ∑ i, gridValues w i) ≤ R := by
  have hnn (w : GridProfile n s) : 0 ≤ ∑ i, gridValues w i :=
    Finset.sum_nonneg fun i _ => gridValues_nonneg hgrid w i
  have he := grid_lintegral hX.measurable hX.independent hs
    (measurable_total_value n) hnn
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.ge.trans hX.mean)
  have hp := tableAverage_nonneg (marginalTable_nonneg μ X s) hnn
  rwa [ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hR] at hle

/-- The finite mathematical obligation. Only finite sums, marginal
probabilities, feasible menu entries, and utility-maximizing choices on
finite profiles appear here. The bound C*n^d is uniform in the grid and
in all row probabilities. The original menu has unrestricted finite size. -/
def FiniteProductTask (R η : ℝ) (C d : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ s : Finset ℝ, (∀ x ∈ s, 0 ≤ x ∧ x ≤ R) →
    ∀ p : Fin n → ↥s → ℝ, (∀ i a, 0 ≤ p i a) → (∀ i, (∑ a, p i a) = 1) →
    tableAverage p (fun w => ∑ i, gridValues w i) ≤ R →
    ∀ S : Finset (Offer n), IsMenu (↑S : Set (Offer n)) →
      (∀ a ∈ S, a.2 ≤ R) →
      ∀ f : GridProfile n s → Offer n, (∀ w, Best (↑S) (gridValues w) (f w)) →
        ∃ T : Finset (Offer n), IsMenu (↑T : Set (Offer n)) ∧
          T.card ≤ C * n ^ d ∧ (∀ a ∈ T, a.2 ≤ R) ∧
          ∀ g : GridProfile n s → Offer n, (∀ w, Best (↑T) (gridValues w) (g w)) →
            tableAverage p (fun w => (f w).2) ≤ tableAverage p (fun w => (g w).2) + η

theorem FiniteProductTask.on_grid {R η : ℝ} {C d : ℕ}
    (h : FiniteProductTask R η C d) (hR : 0 ≤ R) (hn : 1 ≤ n)
    {μ : Measure (Values n)} [IsProbabilityMeasure μ]
    {X : Values n → Values n} (hX : BoundedDraw μ X R R)
    {s : Finset ℝ} (hs : ∀ᵐ v ∂μ, ∀ i, X v i ∈ s)
    (hgrid : ∀ x ∈ s, 0 ≤ x ∧ x ≤ R)
    {S : Finset (Offer n)} {f : Values n → Offer n} (hf : Implements (↑S) f)
    (hprice : ∀ a ∈ S, a.2 ≤ R) :
    ∃ (T : Finset (Offer n)) (g : Values n → Offer n),
      Implements (↑T) g ∧ T.card ≤ C * n ^ d ∧ (∀ a ∈ T, a.2 ≤ R) ∧
      revenue (μ.map X) f ≤ revenue (μ.map X) g + ENNReal.ofReal η := by
  let p := marginalTable μ X s
  have hrow : ∀ i, (∑ a, p i a) = 1 := marginalTable_sum hX.measurable hs
  have hmean := grid_mean_bound hR hX hs hgrid
  obtain ⟨T, hT, hcard, hp, havg⟩ := h n hn s hgrid p
    (marginalTable_nonneg μ X s) hrow hmean S hf.menu hprice
    (fun w => f (gridValues w)) (fun w => hf.best _ (gridValues_nonneg hgrid w))
  obtain ⟨g, hg⟩ := finite_implementation T hT
  have hcmp := havg (fun w => g (gridValues w))
    (fun w => hg.best _ (gridValues_nonneg hgrid w))
  refine ⟨T, g, hg, hcard, hp, ?_⟩
  rw [grid_revenue hX hs hgrid hf, grid_revenue hX hs hgrid hg]
  exact (ENNReal.ofReal_le_ofReal hcmp).trans ENNReal.ofReal_add_le

theorem discount_parameters {R η : ℝ} (hR : 1 ≤ R) (hη : 0 < η) (hη1 : η < 1) :
    ∃ γ ρ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < ρ ∧ γ * R + 2 * ρ / γ = η / 4 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let γ := (η / 8) / R
  let ρ := (η / 8) * γ / 2
  have hγ : 0 < γ := div_pos (by linarith) hR0
  have hγ1 : γ ≤ 1 := by
    apply (div_le_iff₀ hR0).mpr
    linarith
  have hρ : 0 < ρ := div_pos (mul_pos (by linarith) hγ) zero_lt_two
  have h₁ : γ * R = η / 8 := div_mul_cancel₀ _ hR0.ne'
  have h₂ : 2 * ρ / γ = η / 8 := by
    apply (div_eq_iff hγ.ne').mpr
    unfold ρ
    ring
  refine ⟨γ, ρ, hγ, hγ1, hρ, ?_⟩
  rw [h₁, h₂]
  ring

/-- Two applications of discount stability transfer a finite-product
compression bound to arbitrary bounded independent distributions. The
finite grid can depend on the law and on n. Neither discount increases
the number of menu entries. -/
theorem bounded_of_finite_products {R η : ℝ} {C d : ℕ}
    (hR : 1 ≤ R) (hη : 0 < η) (hη1 : η < 1)
    (h : FiniteProductTask R (η / 2) C d) : BoundedTask R η C d := by
  obtain ⟨γ, ρ, hγ, hγ1, hρ, he⟩ := discount_parameters hR hη hη1
  intro n hn μ hprob X hX S f hf hprice
  letI : IsProbabilityMeasure μ := hprob
  obtain ⟨Y, s, hY, hgrid, hs, hdrift⟩ := hX.finite_rounding hn hρ
  have hxy : ∀ᵐ v ∂μ, 0 ≤ X v ∧ 0 ≤ Y v ∧ drift (Y v) (X v) ≤ ρ := by
    filter_upwards [hX.bounds, hY.bounds, hdrift] with v hx hy hd
    exact ⟨hx.1, hy.1, by rw [drift_comm]; exact hd⟩
  have hyx : ∀ᵐ v ∂μ, 0 ≤ Y v ∧ 0 ≤ X v ∧ drift (X v) (Y v) ≤ ρ := by
    filter_upwards [hX.bounds, hY.bounds, hdrift] with v hx hy hd
    exact ⟨hy.1, hx.1, hd⟩
  obtain ⟨V, k, hk, _, hVp, hfirst⟩ := discount_transfer hX.measurable
    hY.measurable hγ hγ1 hxy hf hprice
  obtain ⟨U, u, hu, hUcard, hUp, hmiddle⟩ := h.on_grid
    (zero_le_one.trans hR) hn hY hs hgrid hk hVp
  obtain ⟨T, g, hg, hTcard, hTp, hlast⟩ := discount_transfer hY.measurable
    hX.measurable hγ hγ1 hyx hu hUp
  rw [he] at hfirst hlast
  have hq : 0 ≤ η / 4 := by linarith
  have hh : 0 ≤ η / 2 := by linarith
  have herr : ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 2) +
      ENNReal.ofReal (η / 4) = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add hq hh, ← ENNReal.ofReal_add (add_nonneg hq hh) hq]
    congr 1
    ring
  refine ⟨T, g, hg, hTcard.trans hUcard, hTp, ?_⟩
  calc
    _ ≤ revenue (μ.map Y) k + ENNReal.ofReal (η / 4) := hfirst
    _ ≤ revenue (μ.map Y) u + ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 4) :=
      add_le_add hmiddle le_rfl
    _ ≤ revenue (μ.map X) g + ENNReal.ofReal (η / 4) +
        ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 4) :=
      add_le_add (add_le_add hlast le_rfl) le_rfl
    _ = revenue (μ.map X) g + (ENNReal.ofReal (η / 4) +
        ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 4)) := by
      simp only [add_assoc]
    _ = _ := by rw [herr]

/-- This is a reduction theorem. Its explicit remaining premise is a
uniform compression theorem for finite independent probability tables. -/
theorem polynomial_menus_of_finite_products
    (hfinite : ∀ R η : ℝ, 1 ≤ R → 0 < η → η < 1 →
      ∃ C d : ℕ, FiniteProductTask R η C d) : PolynomialMenus := by
  intro ε hε hε1
  obtain ⟨R, η, hR, hη, hη1, hred⟩ := reduction_to_bounded hε hε1
  have hhalf : 0 < η / 2 := by linarith
  have hhalf1 : η / 2 < 1 := by linarith
  obtain ⟨C, d, hC⟩ := hfinite R (η / 2) hR hhalf hhalf1
  exact ⟨C + 1, d + 1, hred C d (bounded_of_finite_products hR hη hη1 hC)⟩

end FE171



namespace FE171

/-! Finite probability calculations for the bounded compression problem.
We use real weights throughout this section. All sums have finite index
sets, including the products of the latent small-value spaces. -/

structure FinLaw (α : Type) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : (∑ a, mass a) = 1

namespace FinLaw

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

def avg (P : FinLaw α) (F : α → ℝ) : ℝ := ∑ a, F a * P.mass a

theorem avg_mono (P : FinLaw α) {F G : α → ℝ} (h : ∀ a, F a ≤ G a) :
    P.avg F ≤ P.avg G := by
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a) (P.nonneg a)

theorem avg_nonneg (P : FinLaw α) {F : α → ℝ} (h : ∀ a, 0 ≤ F a) :
    0 ≤ P.avg F := by
  exact Finset.sum_nonneg fun a _ => mul_nonneg (h a) (P.nonneg a)

@[simp] theorem avg_const (P : FinLaw α) (c : ℝ) : P.avg (fun _ => c) = c := by
  unfold avg
  rw [← Finset.mul_sum, P.total, mul_one]

theorem avg_le_const (P : FinLaw α) {F : α → ℝ} {c : ℝ} (h : ∀ a, F a ≤ c) :
    P.avg F ≤ c := by
  exact (P.avg_mono (G := fun _ => c) h).trans (P.avg_const c).le

theorem avg_add (P : FinLaw α) (F G : α → ℝ) :
    P.avg (fun a => F a + G a) = P.avg F + P.avg G := by
  simp only [avg, add_mul, Finset.sum_add_distrib]

theorem avg_sub (P : FinLaw α) (F G : α → ℝ) :
    P.avg (fun a => F a - G a) = P.avg F - P.avg G := by
  simp only [avg, sub_mul, Finset.sum_sub_distrib]

theorem avg_neg (P : FinLaw α) (F : α → ℝ) :
    P.avg (fun a => -F a) = -P.avg F := by
  simp only [avg, neg_mul, Finset.sum_neg_distrib]

theorem avg_const_mul (P : FinLaw α) (c : ℝ) (F : α → ℝ) :
    P.avg (fun a => c * F a) = c * P.avg F := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem avg_mul_const (P : FinLaw α) (F : α → ℝ) (c : ℝ) :
    P.avg (fun a => F a * c) = P.avg F * c := by
  unfold avg
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem avg_div_const (P : FinLaw α) (F : α → ℝ) (c : ℝ) :
    P.avg (fun a => F a / c) = P.avg F / c := by
  simp only [div_eq_mul_inv, avg_mul_const]

theorem avg_sum (P : FinLaw α) (F : ι → α → ℝ) :
    P.avg (fun a => ∑ i, F i a) = ∑ i, P.avg (F i) := by
  unfold avg
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

omit [Fintype ι] in
theorem avg_finset_sum (P : FinLaw α) (I : Finset ι) (F : ι → α → ℝ) :
    P.avg (fun a => ∑ i ∈ I, F i a) = ∑ i ∈ I, P.avg (F i) := by
  unfold avg
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem avg_comm (P : FinLaw α) (Q : FinLaw β) (F : α → β → ℝ) :
    P.avg (fun a => Q.avg (F a)) = Q.avg (fun b => P.avg (fun a => F a b)) := by
  unfold avg
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem avg_congr (P : FinLaw α) {F G : α → ℝ} (h : ∀ a, F a = G a) :
    P.avg F = P.avg G := by
  rw [show F = G from funext h]

variable [DecidableEq ι]

/-- The full independent product of the row laws. -/
def rows (p : ι → FinLaw α) : FinLaw (ι → α) where
  mass w := ∏ i, (p i).mass (w i)
  nonneg w := Finset.prod_nonneg fun i _ => (p i).nonneg (w i)
  total := by
    have he : (∏ i, ∑ a, (p i).mass a) =
        ∑ w : ι → α, ∏ i, (p i).mass (w i) := by
      rw [Fintype.prod_sum]
    rw [← he]
    simp only [FinLaw.total, Finset.prod_const_one]

theorem update_reset (w : ι → α) (i : ι) (a : α) :
    Function.update (Function.update w i a) i (w i) = w := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp only [Function.update_of_ne hj]

/-- Exchanging one coordinate with a fresh row draw preserves the product
of the two point masses. No division by a point mass is required. -/
theorem rows_swap_mass (p : ι → FinLaw α) (i : ι) (w : ι → α) (a : α) :
    (p i).mass a * (rows p).mass w =
      (p i).mass (w i) * (rows p).mass (Function.update w i a) := by
  have he : (∏ j ∈ Finset.univ.erase i, (p j).mass (Function.update w i a j)) =
      ∏ j ∈ Finset.univ.erase i, (p j).mass (w j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change (p i).mass a * (∏ j, (p j).mass (w j)) =
    (p i).mass (w i) * (∏ j, (p j).mass (Function.update w i a j))
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (p j).mass (w j))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
      (fun j => (p j).mass (Function.update w i a j)) (Finset.mem_univ i),
    Function.update_self, he]
  ac_rfl

/-- An exact finite exchange identity, valid for arbitrary functions of
both draws. The operation on the sample space is an involution. -/
theorem rows_swap (p : ι → FinLaw α) (i : ι) (F : (ι → α) → α → ℝ) :
    (rows p).avg (fun w => (p i).avg (fun a =>
      F (Function.update w i a) (w i))) =
    (rows p).avg (fun w => (p i).avg (fun a => F w a)) := by
  let swap : ((ι → α) × α) → ((ι → α) × α) :=
    fun z => (Function.update z.1 i z.2, z.1 i)
  have hinv : Function.Involutive swap := by
    rintro ⟨w, a⟩
    change (Function.update (Function.update w i a) i (w i),
      Function.update w i a i) = (w, a)
    rw [update_reset, Function.update_self]
  let e : ((ι → α) × α) ≃ ((ι → α) × α) := ⟨swap, swap, hinv, hinv⟩
  let H (z : (ι → α) × α) := F z.1 z.2 * ((p i).mass z.2 * (rows p).mass z.1)
  calc
    _ = ∑ z, H (e z) := by
      rw [Fintype.sum_prod_type]
      unfold avg
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      change F (Function.update w i a) (w i) * (p i).mass a * (rows p).mass w =
        F (Function.update w i a) (w i) *
          ((p i).mass (w i) * (rows p).mass (Function.update w i a))
      rw [mul_assoc, rows_swap_mass p i w a]
    _ = ∑ z, H z := Equiv.sum_comp e H
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [H, avg, Finset.sum_mul, mul_assoc]

theorem rows_resample (p : ι → FinLaw α) (i : ι) (F : (ι → α) → ℝ) :
    (rows p).avg F = (p i).avg (fun a => (rows p).avg
      (fun w => F (Function.update w i a))) := by
  have he := rows_swap p i (fun w _ => F w)
  simp only [avg_const] at he
  exact he.symm.trans (avg_comm (rows p) (p i)
    (fun w a => F (Function.update w i a)))

theorem rows_marginal (p : ι → FinLaw α) (i : ι) (f : α → ℝ) :
    (rows p).avg (fun w => f (w i)) = (p i).avg f := by
  simpa only [Function.update_self, avg_const] using
    (rows_swap p i (fun w _ => f (w i))).symm

theorem rows_weight (p : ι → FinLaw α) (i : ι) (q : α → ℝ)
    (F : (ι → α) → ℝ) :
    (rows p).avg (fun w => q (w i) * F w) =
      (rows p).avg (fun w => (p i).avg (fun a => q a * F (Function.update w i a))) := by
  have he := rows_swap p i (fun w _ => q (w i) * F w)
  simp only [Function.update_self, avg_const] at he
  exact he.symm

/-- A weighted sum of coordinate-dependent statistics. The error D is a
bound on the change in the statistic when the weighted coordinate is
replaced. The weights are normalized in expectation, not pointwise. -/
theorem rows_bias_upper (p : ι → FinLaw α) (q : ι → α → ℝ)
    (hq : ∀ i a, 0 ≤ q i a) (hmass : (∑ i, (p i).avg (q i)) = 1)
    (F : ι → (ι → α) → ℝ) {D : ℝ}
    (hF : ∀ i w a, F i (Function.update w i a) ≤ F i w + D) :
    (rows p).avg (fun w => ∑ i, q i (w i) * F i w) ≤
      (∑ i, (p i).avg (q i) * (rows p).avg (F i)) + D := by
  calc
    _ = ∑ i, (rows p).avg (fun w => q i (w i) * F i w) :=
      avg_sum (rows p) (fun i w => q i (w i) * F i w)
    _ ≤ ∑ i, (p i).avg (q i) * ((rows p).avg (F i) + D) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [rows_weight p i (q i) (F i)]
      calc
        _ ≤ (rows p).avg (fun w => (p i).avg (fun a => q i a * (F i w + D))) := by
          apply avg_mono
          intro w
          apply avg_mono
          intro a
          exact mul_le_mul_of_nonneg_left (hF i w a) (hq i a)
        _ = _ := by
          simp only [avg_mul_const, avg_const_mul, avg_add, avg_const]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul]

def load (q : ι → α → ℝ) (w : ι → α) : ℝ := ∑ i, q i (w i)

theorem load_nonneg {q : ι → α → ℝ} (hq : ∀ i a, 0 ≤ q i a) (w : ι → α) :
    0 ≤ load q w := Finset.sum_nonneg fun i _ => hq i (w i)

theorem avg_load (p : ι → FinLaw α) (q : ι → α → ℝ) :
    (rows p).avg (load q) = ∑ i, (p i).avg (q i) := by
  unfold load
  rw [avg_sum (rows p) (fun i w => q i (w i))]
  exact Finset.sum_congr rfl fun i _ => rows_marginal p i (q i)

theorem load_update_le {q : ι → α → ℝ} {κ : ℝ}
    (hq : ∀ i a, 0 ≤ q i a) (hκ : ∀ i a, q i a ≤ κ)
    (i : ι) (w : ι → α) (a : α) :
    load q (Function.update w i a) ≤ load q w + κ := by
  calc
    _ ≤ ∑ j, (q j (w j) + if j = i then κ else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · subst j
        rw [Function.update_self, if_pos rfl]
        exact (hκ i a).trans (le_add_of_nonneg_left (hq i (w i)))
      · rw [Function.update_of_ne hj, if_neg hj, add_zero]
    _ = _ := by rw [Finset.sum_add_distrib]; simp [load]

theorem tilt_upper (p : ι → FinLaw α) (q : ι → α → ℝ)
    (hq : ∀ i a, 0 ≤ q i a) (hmass : (∑ i, (p i).avg (q i)) = 1)
    (F : (ι → α) → ℝ) {D : ℝ}
    (hF : ∀ i w a, F (Function.update w i a) ≤ F w + D) :
    (rows p).avg (fun w => load q w * F w) ≤ (rows p).avg F + D := by
  have h := rows_bias_upper p q hq hmass (fun _ => F) hF
  simp only [← Finset.sum_mul, hmass, one_mul] at h
  exact h

theorem tilt_lower (p : ι → FinLaw α) (q : ι → α → ℝ)
    (hq : ∀ i a, 0 ≤ q i a) (hmass : (∑ i, (p i).avg (q i)) = 1)
    (F : (ι → α) → ℝ) {D : ℝ}
    (hF : ∀ i w a, F (Function.update w i a) ≤ F w + D) :
    (rows p).avg F ≤ (rows p).avg (fun w => load q w * F w) + D := by
  have hneg (i : ι) (w : ι → α) (a : α) :
      -F (Function.update w i a) ≤ -F w + D := by
    have h := hF i (Function.update w i a) (w i)
    rw [update_reset] at h
    linarith only [h]
  have h := tilt_upper p q hq hmass (fun w => -F w) hneg
  simp only [mul_neg, avg_neg] at h
  linarith only [h]

/-- Variance of a sum of independent nonnegative weights of total mean
one. The bound is the maximum possible individual weight. -/
theorem load_variance (p : ι → FinLaw α) (q : ι → α → ℝ)
    (hq : ∀ i a, 0 ≤ q i a) (hmass : (∑ i, (p i).avg (q i)) = 1)
    {κ : ℝ} (hκ : ∀ i a, q i a ≤ κ) :
    (rows p).avg (fun w => (load q w - 1) ^ 2) ≤ κ := by
  have hm : (rows p).avg (load q) = 1 := (avg_load p q).trans hmass
  have h := tilt_upper p q hq hmass (load q) (load_update_le hq hκ)
  rw [hm] at h
  have he : (fun w => (load q w - 1) ^ 2) =
      (fun w => load q w * load q w - (load q w + load q w) + 1) := by
    funext w
    ring
  rw [he, avg_add, avg_sub, avg_add, avg_const, hm]
  linarith only [h]

end FinLaw

variable {n : ℕ}

theorem tableAverage_eq_rows {s : Finset ℝ} (p : Fin n → FinLaw (↥s))
    (F : GridProfile n s → ℝ) :
    tableAverage (fun i a => (p i).mass a) F = (FinLaw.rows p).avg F := rfl

theorem tableAverage_total {s : Finset ℝ} (p : Fin n → ↥s → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (ht : ∀ i, (∑ a, p i a) = 1) :
    tableAverage p (fun _ => 1) = 1 := by
  let P : Fin n → FinLaw (↥s) := fun i => ⟨p i, hp i, ht i⟩
  exact (FinLaw.rows P).avg_const 1

theorem tableAverage_coordinate {s : Finset ℝ} (p : Fin n → ↥s → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (ht : ∀ i, (∑ a, p i a) = 1)
    (i : Fin n) (F : ↥s → ℝ) :
    tableAverage p (fun w => F (w i)) = ∑ a, F a * p i a := by
  let P : Fin n → FinLaw (↥s) := fun i => ⟨p i, hp i, ht i⟩
  exact FinLaw.rows_marginal P i F

theorem tableAverage_total_value {s : Finset ℝ} (p : Fin n → ↥s → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (ht : ∀ i, (∑ a, p i a) = 1) :
    tableAverage p (fun w => ∑ i, gridValues w i) =
      ∑ i, ∑ a : ↥s, a.val * p i a := by
  let P : Fin n → FinLaw (↥s) := fun i => ⟨p i, hp i, ht i⟩
  change (FinLaw.rows P).avg (fun w => ∑ i, (w i).val) = _
  rw [FinLaw.avg_sum (FinLaw.rows P) (fun i w => (w i).val)]
  exact Finset.sum_congr rfl fun i _ => FinLaw.rows_marginal P i (fun a => a.val)

/-! A different way to perform the deviation comparison. Auxiliary marks
are added to latent values. Their identities are sampled independently
with replacement. An actual placement without repetitions differs from
the additive model by at most the sum of the overwritten small values.
The following estimates concern the auxiliary model. -/

def chosenUtility (f : Values n → Offer n) (v : Values n) : ℝ := utility v (f v)

theorem chosenUtility_shift {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v)) (v w : Values n) :
    chosenUtility f v - chosenUtility f w ≤ drift v w := by
  have hs := utility_shift (hM.feasible _ (hf v).mem) v w
  unfold chosenUtility
  linarith only [hs, (hf w).optimal _ (hf v).mem]

def addMark (v : Values n) (i : Fin n) (h : ℝ) : Values n :=
  fun j => v j + if j = i then h else 0

def spreadMark (v q : Values n) (h : ℝ) : Values n := fun i => v i + h * q i

theorem utility_addMark (v : Values n) (i : Fin n) (h : ℝ) (a : Offer n) :
    utility (addMark v i h) a = utility v a + h * a.1 i := by
  have he : (∑ j, (if j = i then h else 0) * a.1 j) = h * a.1 i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  unfold utility addMark
  simp only [add_mul, Finset.sum_add_distrib, he]
  ring

theorem utility_spreadMark (v q : Values n) (h : ℝ) (a : Offer n) :
    utility (spreadMark v q h) a = utility v a + h * (∑ i, q i * a.1 i) := by
  unfold utility spreadMark
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  ring

theorem drift_addMark (v w : Values n) (i : Fin n) (h : ℝ) :
    drift (addMark v i h) (addMark w i h) = drift v w := by
  unfold drift addMark
  refine Finset.sum_congr rfl fun j _ => ?_
  apply congrArg abs
  ring

theorem drift_spreadMark_update {α : Type} (q : Fin n → α → ℝ)
    {κ h : ℝ} (hq : ∀ i a, 0 ≤ q i a) (hκ : ∀ i a, q i a ≤ κ)
    (hh : 0 ≤ h) (x y : Values n) (w : Fin n → α) (i : Fin n) (a : α) :
    drift (spreadMark x (fun j => q j (Function.update w i a j)) h)
      (spreadMark y (fun j => q j (w j)) h) ≤ drift x y + h * κ := by
  calc
    _ ≤ ∑ j, (|x j - y j| + if j = i then h * κ else 0) := by
      simp only [drift, spreadMark]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · subst j
        rw [Function.update_self, if_pos rfl]
        have h₁ := mul_le_mul_of_nonneg_left (hκ i a) hh
        have h₂ := mul_le_mul_of_nonneg_left (hκ i (w i)) hh
        have h₃ := mul_nonneg hh (hq i a)
        have h₄ := mul_nonneg hh (hq i (w i))
        apply abs_le.mpr
        constructor
        · linarith only [neg_le_abs (x i - y i), h₂, h₃]
        · linarith only [le_abs_self (x i - y i), h₁, h₄]
      · rw [Function.update_of_ne hj, if_neg hj, add_zero]
        have he : x j + h * q j (w j) - (y j + h * q j (w j)) = x j - y j := by
          ring
        rw [he]
    _ = _ := by rw [Finset.sum_add_distrib]; simp [drift]

/-- A quadratic upper bound for the loss from using unnormalized
realized weights. The free parameter δ will be chosen before κ. -/
def slotPenalty (δ t : ℝ) : ℝ := δ + (t - 1) ^ 2 + (t - 1) ^ 2 / δ

theorem slotPenalty_bound {δ t x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hxt : x ≤ t) :
    (t - 1) * x ≤ slotPenalty δ t := by
  unfold slotPenalty
  by_cases ht : t ≤ 1
  · have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hx
    have h₂ := div_nonneg (sq_nonneg (t - 1)) hδ.le
    linarith only [h₁, h₂, hδ, sq_nonneg (t - 1)]
  · have ht' : 0 ≤ t - 1 := sub_nonneg.mpr (lt_of_not_ge ht).le
    have hlin : t - 1 - δ ≤ (t - 1) ^ 2 / δ := by
      apply (le_div_iff₀ hδ).mpr
      linarith only [sq_nonneg (t - 1 - δ), sq_nonneg (t - 1), sq_nonneg δ]
    linarith only [hlin, mul_le_mul_of_nonneg_left hxt ht']

/-- Test the same maximizing option against every possible placement of
one mark. This pointwise inequality permits arbitrary dependence of the
selected allocation on the latent values. -/
theorem mark_pointwise {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    (v q : Values n) (hq : ∀ i, 0 ≤ q i) {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 < δ) :
    (∑ i, q i) * chosenUtility f (spreadMark v q h) ≤
      (∑ i, q i * chosenUtility f (addMark v i h)) +
        h * slotPenalty δ (∑ i, q i) := by
  let a := f (spreadMark v q h)
  let X := ∑ i, q i * a.1 i
  have ha : a ∈ M := (hf _).mem
  have hx : 0 ≤ X := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hq i) ((hM.feasible a ha).2 i).1
  have hxt : X ≤ ∑ i, q i := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_of_le_one_right (hq i) ((hM.feasible a ha).2 i).2
  have htest (i : Fin n) : utility v a + h * a.1 i ≤ chosenUtility f (addMark v i h) := by
    rw [← utility_addMark]
    exact (hf _).optimal a ha
  have hlower : (∑ i, q i) * utility v a + h * X ≤
      ∑ i, q i * chosenUtility f (addMark v i h) := by
    calc
      _ = ∑ i, q i * (utility v a + h * a.1 i) := by
        unfold X
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htest i) (hq i)
  have he : chosenUtility f (spreadMark v q h) = utility v a + h * X :=
    utility_spreadMark v q h a
  have hp := mul_le_mul_of_nonneg_left (slotPenalty_bound hδ hx hxt) hh
  rw [he]
  linarith only [hlower, hp]

section MarkSampling

variable {α : Type} [Fintype α]

theorem avg_slotPenalty (p : Fin n → FinLaw α) (q : Fin n → α → ℝ)
    (hq : ∀ i a, 0 ≤ q i a) (hmass : (∑ i, (p i).avg (q i)) = 1)
    {κ δ : ℝ} (hκ : ∀ i a, q i a ≤ κ) (hδ : 0 < δ) :
    (FinLaw.rows p).avg (fun w => slotPenalty δ (FinLaw.load q w)) ≤
      δ + κ + κ / δ := by
  have hv := FinLaw.load_variance p q hq hmass hκ
  unfold slotPenalty
  rw [FinLaw.avg_add, FinLaw.avg_add, FinLaw.avg_const, FinLaw.avg_div_const]
  exact add_le_add (add_le_add le_rfl hv) (div_le_div_of_nonneg_right hv hδ.le)

def slotError (D h κ δ : ℝ) : ℝ :=
  D + (D + h * κ) + h * (δ + κ + κ / δ)

set_option maxHeartbeats 1200000 in
/-- One independent slot can be substituted for a bonus spread according
to the realized small values. Its placement probabilities are the means
of those realized weights. The background profile z may include other
spread bonuses, provided changing a single draw changes z by at most D. -/
theorem one_mark_comparison {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    (p : Fin n → FinLaw α) (q : Fin n → α → ℝ)
    (hq : ∀ i a, 0 ≤ q i a) (hmass : (∑ i, (p i).avg (q i)) = 1)
    {κ δ h D : ℝ} (hκ : ∀ i a, q i a ≤ κ) (hδ : 0 < δ) (hh : 0 ≤ h)
    (z : (Fin n → α) → Values n)
    (hz : ∀ i w a, drift (z (Function.update w i a)) (z w) ≤ D) :
    (FinLaw.rows p).avg (fun w => chosenUtility f
      (spreadMark (z w) (fun i => q i (w i)) h)) ≤
      (∑ i, (p i).avg (q i) * (FinLaw.rows p).avg
        (fun w => chosenUtility f (addMark (z w) i h))) + slotError D h κ δ := by
  let P := FinLaw.rows p
  let t := FinLaw.load q
  let u (w : Fin n → α) := spreadMark (z w) (fun i => q i (w i)) h
  let V (w : Fin n → α) := chosenUtility f (u w)
  let G (i : Fin n) (w : Fin n → α) := chosenUtility f (addMark (z w) i h)
  have hV (i : Fin n) (w : Fin n → α) (a : α) :
      V (Function.update w i a) ≤ V w + (D + h * κ) := by
    have hd : drift (u (Function.update w i a)) (u w) ≤ D + h * κ := by
      exact (drift_spreadMark_update q hq hκ hh (z (Function.update w i a))
        (z w) w i a).trans (add_le_add (hz i w a) le_rfl)
    have hle : V (Function.update w i a) - V w ≤ D + h * κ :=
      (chosenUtility_shift hM hf _ _).trans hd
    linarith only [hle]
  have hG (i : Fin n) (w : Fin n → α) (a : α) :
      G i (Function.update w i a) ≤ G i w + D := by
    have hd : drift (addMark (z (Function.update w i a)) i h) (addMark (z w) i h) ≤ D := by
      rw [drift_addMark]
      exact hz i w a
    have hle : G i (Function.update w i a) - G i w ≤ D :=
      (chosenUtility_shift hM hf _ _).trans hd
    linarith only [hle]
  have hl : P.avg V ≤ P.avg (fun w => t w * V w) + (D + h * κ) :=
    FinLaw.tilt_lower p q hq hmass V hV
  have hu : P.avg (fun w => ∑ i, q i (w i) * G i w) ≤
      (∑ i, (p i).avg (q i) * P.avg (G i)) + D :=
    FinLaw.rows_bias_upper p q hq hmass G hG
  have he : P.avg (fun w => slotPenalty δ (t w)) ≤ δ + κ + κ / δ :=
    avg_slotPenalty p q hq hmass hκ hδ
  have hm : P.avg (fun w => t w * V w) ≤
      P.avg (fun w => ∑ i, q i (w i) * G i w) +
        h * P.avg (fun w => slotPenalty δ (t w)) := by
    rw [← FinLaw.avg_const_mul, ← FinLaw.avg_add]
    apply FinLaw.avg_mono
    intro w
    exact mark_pointwise hM hf (z w) (fun i => q i (w i))
      (fun i => hq i (w i)) hh hδ
  change P.avg V ≤ (∑ i, (p i).avg (q i) * P.avg (G i)) + slotError D h κ δ
  unfold slotError
  linarith only [hl, hm, hu, mul_le_mul_of_nonneg_left he hh]

end MarkSampling

/-! Iteration over a finite set of labeled slots. The placement laws are
independent of the latent table and of one another. In particular, the
comparison is uniform over fixed identities of all matched slots, which
can be included in the background type. -/

section ManyMarks

variable {α ι : Type} [DecidableEq ι]

def spreadAll (v : Values n) (I : Finset ι) (h : ι → ℝ)
    (q : ι → Fin n → α → ℝ) (w : Fin n → α) : Values n :=
  fun i => v i + ∑ s ∈ I, h s * q s i (w i)

def placeAll (v : Values n) (I : Finset ι) (h : ι → ℝ) (σ : ι → Fin n) : Values n :=
  fun i => v i + ∑ s ∈ I, if i = σ s then h s else 0

@[simp] theorem spreadAll_empty (v : Values n) (h : ι → ℝ)
    (q : ι → Fin n → α → ℝ) (w : Fin n → α) : spreadAll v ∅ h q w = v := by
  funext i
  simp [spreadAll]

@[simp] theorem placeAll_empty (v : Values n) (h : ι → ℝ) (σ : ι → Fin n) :
    placeAll v ∅ h σ = v := by
  funext i
  simp [placeAll]

theorem spreadAll_insert {s : ι} {I : Finset ι} (hs : s ∉ I)
    (v : Values n) (h : ι → ℝ) (q : ι → Fin n → α → ℝ) (w : Fin n → α) :
    spreadAll v (insert s I) h q w =
      spreadMark (spreadAll v I h q w) (fun i => q s i (w i)) (h s) := by
  funext i
  simp only [spreadAll, spreadMark, Finset.sum_insert hs]
  ring

theorem addMark_spreadAll (v : Values n) (I : Finset ι) (h : ι → ℝ)
    (q : ι → Fin n → α → ℝ) (w : Fin n → α) (i : Fin n) (r : ℝ) :
    addMark (spreadAll v I h q w) i r = spreadAll (addMark v i r) I h q w := by
  funext j
  simp only [spreadAll, addMark]
  ring

theorem placeAll_insert_update {s : ι} {I : Finset ι} (hs : s ∉ I)
    (v : Values n) (h : ι → ℝ) (σ : ι → Fin n) (i : Fin n) :
    placeAll v (insert s I) h (Function.update σ s i) =
      placeAll (addMark v i (h s)) I h σ := by
  funext j
  have he : (∑ t ∈ I, if j = Function.update σ s i t then h t else 0) =
      ∑ t ∈ I, if j = σ t then h t else 0 := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have hts : t ≠ s := by
      intro h'
      subst t
      exact hs ht
    rw [Function.update_of_ne hts]
  simp only [placeAll, addMark, Finset.sum_insert hs, Function.update_self, he]
  ring

theorem drift_spreadAll_update (h : ι → ℝ) (q : ι → Fin n → α → ℝ)
    {κ : ℝ} (hh : ∀ s, 0 ≤ h s) (hq : ∀ s i a, 0 ≤ q s i a)
    (hκ : ∀ s i a, q s i a ≤ κ) (I : Finset ι)
    (x y : Values n) (w : Fin n → α) (i : Fin n) (a : α) :
    drift (spreadAll x I h q (Function.update w i a)) (spreadAll y I h q w) ≤
      drift x y + ∑ s ∈ I, h s * κ := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert s I hs ih =>
    rw [spreadAll_insert hs, spreadAll_insert hs, Finset.sum_insert hs]
    refine (drift_spreadMark_update (q s) (hq s) (hκ s) (hh s)
      (spreadAll x I h q (Function.update w i a)) (spreadAll y I h q w) w i a).trans ?_
    linarith only [ih]

theorem drift_placeAll (v w : Values n) (I : Finset ι) (h : ι → ℝ)
    (σ : ι → Fin n) : drift (placeAll v I h σ) (placeAll w I h σ) = drift v w := by
  unfold drift placeAll
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg abs
  ring

theorem placeAll_nonneg {v : Values n} (hv : 0 ≤ v) (I : Finset ι)
    {h : ι → ℝ} (hh : ∀ s, 0 ≤ h s) (σ : ι → Fin n) :
    0 ≤ placeAll v I h σ := by
  intro i
  change 0 ≤ v i + ∑ s ∈ I, if i = σ s then h s else 0
  refine add_nonneg (hv i) (Finset.sum_nonneg fun s _ => ?_)
  split
  · exact hh s
  · exact le_rfl

theorem utility_placeAll (v : Values n) (I : Finset ι) (h : ι → ℝ)
    (σ : ι → Fin n) (a : Offer n) :
    utility (placeAll v I h σ) a = utility v a + ∑ s ∈ I, h s * a.1 (σ s) := by
  have he : (∑ i, (∑ s ∈ I, if i = σ s then h s else 0) * a.1 i) =
      ∑ s ∈ I, h s * a.1 (σ s) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (σ s)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  unfold utility placeAll
  simp only [add_mul, Finset.sum_add_distrib, he]
  ring

theorem utility_spreadAll (v : Values n) (I : Finset ι) (h : ι → ℝ)
    (q : ι → Fin n → α → ℝ) (w : Fin n → α) (a : Offer n) :
    utility (spreadAll v I h q w) a = utility v a +
      ∑ s ∈ I, h s * (∑ i, q s i (w i) * a.1 i) := by
  have he : (∑ i, (∑ s ∈ I, h s * q s i (w i)) * a.1 i) =
      ∑ s ∈ I, h s * (∑ i, q s i (w i) * a.1 i) := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  unfold utility spreadAll
  simp only [add_mul, Finset.sum_add_distrib, he]
  ring

variable [Fintype α] [Fintype ι]

set_option maxHeartbeats 1800000 in
/-- Simultaneously substitute independent identities for all realized
small-value bonuses. The total error is additive in the number of slots.
The background includes the fixed matched marks of the true type. -/
theorem many_mark_comparison {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    (p : Fin n → FinLaw α) (l : ι → FinLaw (Fin n))
    (h : ι → ℝ) (q : ι → Fin n → α → ℝ)
    (hh : ∀ s, 0 ≤ h s) (hq : ∀ s i a, 0 ≤ q s i a)
    {κ δ D B : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ s i a, q s i a ≤ κ) (hδ : 0 < δ)
    (I : Finset ι) (hl : ∀ s ∈ I, ∀ i, (l s).mass i = (p i).avg (q s i))
    (hsize : D + (∑ s ∈ I, h s * κ) ≤ B)
    (z : (Fin n → α) → Values n)
    (hz : ∀ i w a, drift (z (Function.update w i a)) (z w) ≤ D) :
    (FinLaw.rows p).avg (fun w => chosenUtility f (spreadAll (z w) I h q w)) ≤
      (FinLaw.rows l).avg (fun σ => (FinLaw.rows p).avg
        (fun w => chosenUtility f (placeAll (z w) I h σ))) +
      ∑ s ∈ I, slotError B (h s) κ δ := by
  induction I using Finset.induction_on generalizing z with
  | empty => simp
  | @insert s I hs ih =>
    let P := FinLaw.rows p
    let base (w : Fin n → α) := spreadAll (z w) I h q w
    let W (i : Fin n) := P.avg (fun w => chosenUtility f (addMark (base w) i (h s)))
    let A (σ : ι → Fin n) := P.avg
      (fun w => chosenUtility f (placeAll (z w) (insert s I) h σ))
    let E := ∑ t ∈ I, slotError B (h t) κ δ
    have hsize' : D + (∑ t ∈ I, h t * κ) ≤ B := by
      rw [Finset.sum_insert hs] at hsize
      linarith only [hsize, mul_nonneg (hh s) hκ0]
    have hbase (i : Fin n) (w : Fin n → α) (a : α) :
        drift (base (Function.update w i a)) (base w) ≤ B := by
      refine (drift_spreadAll_update h q hh hq hκ I (z (Function.update w i a))
        (z w) w i a).trans ?_
      exact (add_le_add (hz i w a) le_rfl).trans hsize'
    have hmass : (∑ i, (p i).avg (q s i)) = 1 := by
      calc
        _ = ∑ i, (l s).mass i := Finset.sum_congr rfl fun i _ =>
          (hl s (Finset.mem_insert_self _ _) i).symm
        _ = 1 := (l s).total
    have hfirst : P.avg (fun w => chosenUtility f
        (spreadMark (base w) (fun i => q s i (w i)) (h s))) ≤
        (∑ i, (p i).avg (q s i) * W i) + slotError B (h s) κ δ :=
      one_mark_comparison hM hf p (q s) (hq s) hmass (hκ s) hδ (hh s) base hbase
    have hsum : (∑ i, (p i).avg (q s i) * W i) = (l s).avg W := by
      unfold FinLaw.avg
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hl s (Finset.mem_insert_self _ _) i]
      exact mul_comm _ _
    have hchoice (i : Fin n) : W i ≤
        (FinLaw.rows l).avg (fun σ => A (Function.update σ s i)) + E := by
      have hz' (j : Fin n) (w : Fin n → α) (a : α) :
          drift (addMark (z (Function.update w j a)) i (h s))
            (addMark (z w) i (h s)) ≤ D := by
        rw [drift_addMark]
        exact hz j w a
      unfold W base A E
      simp only [addMark_spreadAll, placeAll_insert_update hs]
      exact ih (z := fun w => addMark (z w) i (h s))
        (fun t ht => hl t (Finset.mem_insert_of_mem ht)) hsize' hz'
    have hmore : (l s).avg W ≤ (FinLaw.rows l).avg A + E := by
      have hle := (l s).avg_mono hchoice
      rw [FinLaw.avg_add, FinLaw.avg_const, ← FinLaw.rows_resample l s A] at hle
      exact hle
    simp only [spreadAll_insert hs, Finset.sum_insert hs]
    change P.avg (fun w => chosenUtility f
      (spreadMark (base w) (fun i => q s i (w i)) (h s))) ≤
        (FinLaw.rows l).avg A + (slotError B (h s) κ δ + E)
    rw [hsum] at hfirst
    linarith only [hfirst, hmore]

end ManyMarks

/-! The additive model and an actual distinct placement differ only at
marked positions. This comparison does not require distributional
assumptions. -/

section DistinctPlacement

variable {ι : Type}

theorem placeAll_coordinate_of_injective (v : Values n) (I : Finset ι)
    (h : ι → ℝ) (σ : ι → Fin n) (hinj : Set.InjOn σ (↑I)) {s : ι} (hs : s ∈ I) :
    placeAll v I h σ (σ s) = v (σ s) + h s := by
  unfold placeAll
  rw [Finset.sum_eq_single_of_mem s hs]
  · simp
  · intro t ht hts
    have hne : σ s ≠ σ t := fun he => hts (hinj ht hs he.symm)
    simp [hne]

theorem placeAll_coordinate_outside (v : Values n) (I : Finset ι)
    (h : ι → ℝ) (σ : ι → Fin n) {i : Fin n} (hi : i ∉ I.image σ) :
    placeAll v I h σ i = v i := by
  unfold placeAll
  have he : (∑ s ∈ I, if i = σ s then h s else 0) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hne : i ≠ σ s := fun he => hi (Finset.mem_image.mpr ⟨s, hs, he.symm⟩)
    simp [hne]
  rw [he, add_zero]

theorem drift_placeAll_overwrite (v : Values n) (I : Finset ι)
    (h : ι → ℝ) (σ : ι → Fin n) (hinj : Set.InjOn σ (↑I))
    (z : Values n) (hz : ∀ s ∈ I, z (σ s) = h s)
    {a : ℝ} (ha : 0 ≤ a) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ a) :
    drift (placeAll v I h σ) (overwrite (I.image σ) z v) ≤ (I.card : ℝ) * a := by
  classical
  let J := I.image σ
  have hpoint (i : Fin n) :
      |placeAll v I h σ i - overwrite J z v i| ≤ if i ∈ J then a else 0 := by
    by_cases hi : i ∈ J
    · rw [if_pos hi]
      have he : overwrite J z v i = z i := by simp [overwrite, hi]
      rw [he]
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
      rw [placeAll_coordinate_of_injective v I h σ hinj hs, hz s hs,
        add_sub_cancel_right, abs_of_nonneg (hv (σ s)).1]
      exact (hv (σ s)).2
    · rw [if_neg hi, placeAll_coordinate_outside v I h σ hi]
      simp [overwrite, hi]
  calc
    _ ≤ ∑ i, if i ∈ J then a else 0 := Finset.sum_le_sum fun i _ => hpoint i
    _ = (J.card : ℝ) * a := by
      rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun i : Fin n => i ∈ J) = J := by
        ext i
        simp
      rw [he]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show J.card ≤ I.card from Finset.card_image_le)) ha

end DistinctPlacement

end FE171



namespace FE171

/-! Independent refreshment of a subset of the placement coordinates.
All placements are indexed by the original goods. Sharing a placement
between two profiles implements the matching at their common indices. -/

namespace FinLaw

variable {ι α : Type} [DecidableEq ι]

def refresh (I : Finset ι) (σ τ : ι → α) : ι → α :=
  fun i => if i ∈ I then τ i else σ i

@[simp] theorem refresh_empty (σ τ : ι → α) : refresh ∅ σ τ = σ := by
  funext i
  simp [refresh]

theorem refresh_insert_update (I : Finset ι) (s : ι)
    (σ τ : ι → α) (b : α) :
    refresh (insert s I) σ (Function.update τ s b) =
      Function.update (refresh I σ τ) s b := by
  funext i
  by_cases hi : i = s
  · subst i
    simp [refresh]
  · simp [refresh, hi]

variable [Fintype α] [Fintype ι]

/-- A fresh independent sample can replace any fixed subset of the
coordinates without changing the product law. -/
theorem rows_refresh (p : ι → FinLaw α) (I : Finset ι) (F : (ι → α) → ℝ) :
    (rows p).avg (fun σ => (rows p).avg (fun τ => F (refresh I σ τ))) =
      (rows p).avg F := by
  induction I using Finset.induction_on generalizing F with
  | empty => simp
  | @insert s I hs ih =>
    let G (σ : ι → α) (b : α) := (rows p).avg
      (fun τ => F (Function.update (refresh I σ τ) s b))
    have he (σ : ι → α) :
        (rows p).avg (fun τ => F (refresh (insert s I) σ τ)) = (p s).avg (G σ) := by
      rw [rows_resample p s (fun τ => F (refresh (insert s I) σ τ))]
      unfold G
      simp only [refresh_insert_update]
    calc
      _ = (rows p).avg (fun σ => (p s).avg (G σ)) := (rows p).avg_congr he
      _ = (p s).avg (fun b => (rows p).avg (fun σ => G σ b)) :=
        avg_comm (rows p) (p s) G
      _ = (p s).avg (fun b => (rows p).avg (fun σ => F (Function.update σ s b))) := by
        refine (p s).avg_congr fun b => ?_
        exact ih (fun σ => F (Function.update σ s b))
      _ = _ := (rows_resample p s F).symm

/-- A dimension-free first absolute moment estimate from the second
moment, with a tunable positive parameter. -/
theorem avg_abs_le (P : FinLaw α) (F : α → ℝ) {δ κ : ℝ}
    (hδ : 0 < δ) (hκ : P.avg (fun x => (F x) ^ 2) ≤ κ) :
    P.avg (fun x => |F x|) ≤ δ + κ / δ := by
  have hpoint (x : α) : |F x| ≤ δ + (F x) ^ 2 / δ := by
    have hs := sq_nonneg (|F x| - δ)
    have he : |F x| ^ 2 = (F x) ^ 2 := sq_abs _
    have hle : |F x| - δ ≤ (F x) ^ 2 / δ := by
      apply (le_div_iff₀ hδ).mpr
      linarith only [hs, he, sq_nonneg (F x), sq_nonneg δ]
    linarith only [hle]
  refine (P.avg_mono hpoint).trans ?_
  rw [avg_add, avg_const, avg_div_const]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hκ hδ.le)

theorem load_abs_deviation (p : ι → FinLaw α) (q : ι → α → ℝ)
    (hq : ∀ i b, 0 ≤ q i b) (hmass : (∑ i, (p i).avg (q i)) = 1)
    {κ δ : ℝ} (hκ : ∀ i b, q i b ≤ κ) (hδ : 0 < δ) :
    (rows p).avg (fun w => |load q w - 1|) ≤ δ + κ / δ := by
  exact avg_abs_le (rows p) (fun w => load q w - 1) hδ
    (load_variance p q hq hmass hκ)

end FinLaw

section SplitSums

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_on_and_off (I : Finset ι) (F G : ι → ℝ) :
    (∑ i, if i ∈ I then F i else G i) =
      (∑ i ∈ Finset.univ \ I, G i) + ∑ i ∈ I, F i := by
  have he : Finset.univ \ I = Finset.univ.filter (fun i => i ∉ I) := by
    ext i
    simp
  have hi : (∑ i ∈ I, F i) = ∑ i, if i ∈ I then F i else 0 := by
    rw [← Finset.sum_filter]
    have he' : Finset.univ.filter (fun i => i ∈ I) = I := by ext i; simp
    rw [he']
  rw [he, Finset.sum_filter, hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem sum_le_card_budget (I : Finset ι) (F : ι → ℝ) {K : ℕ} {r : ℝ}
    (hcard : I.card ≤ K) (hr : 0 ≤ r) (hF : ∀ i ∈ I, F i ≤ r) :
    (∑ i ∈ I, F i) ≤ (K : ℝ) * r := by
  calc
    _ ≤ ∑ _i ∈ I, r := Finset.sum_le_sum hF
    _ = (I.card : ℝ) * r := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hr

end SplitSums

variable {n : ℕ}

theorem placeAll_refresh {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : Values n) (I : Finset ι) (h : ι → ℝ) (σ τ : ι → Fin n) :
    placeAll (placeAll v (Finset.univ \ I) h σ) I h τ =
      placeAll v Finset.univ h (FinLaw.refresh I σ τ) := by
  funext j
  have he : (∑ i, if j = FinLaw.refresh I σ τ i then h i else 0) =
      (∑ i ∈ Finset.univ \ I, if j = σ i then h i else 0) +
        ∑ i ∈ I, if j = τ i then h i else 0 := by
    rw [← sum_on_and_off I (fun i => if j = τ i then h i else 0)
      (fun i => if j = σ i then h i else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I <;> simp [FinLaw.refresh, hi]
  simp only [placeAll, he, add_assoc]

/-! A finite model for the averaged menu. Each marked coordinate has an
independent placement draw. A regular coordinate has a row of realized
weights q. In a group of total small mean m, its weights are the small
values in the group divided by m. Nonregular goods have zero latent value.
The balance identity below will control all reported offers at once. -/

structure MarkModel (n : ℕ) (α : Type) [Fintype α] (a κ : ℝ) where
  p : Fin n → FinLaw α
  W : Fin n → α → ℝ
  loc : Fin n → FinLaw (Fin n)
  q : Fin n → Fin n → α → ℝ
  regular : Finset (Fin n)
  a_nonneg : 0 ≤ a
  κ_nonneg : 0 ≤ κ
  small_nonneg : ∀ i b, 0 ≤ W i b
  small_le : ∀ i b, W i b ≤ a
  weight_nonneg : ∀ i j b, 0 ≤ q i j b
  weight_le : ∀ i j b, q i j b ≤ κ
  location_mean : ∀ i ∈ regular, ∀ j, (loc i).mass j = (p j).avg (q i j)
  outside_zero : ∀ i, i ∉ regular → ∀ b, W i b = 0
  balance : ∀ i j b c, W i b * q i j c = W j c * q j i b

def markedSet (A : Values n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => A i ≠ 0)

theorem mem_markedSet (A : Values n) (i : Fin n) : i ∈ markedSet A ↔ A i ≠ 0 := by
  simp [markedSet]

structure ShortPattern (R : ℝ) (K : ℕ) (A : Values n) : Prop where
  nonneg : 0 ≤ A
  upper : ∀ i, A i ≤ R
  count : (markedSet A).card ≤ K

def markSensitivity (a κ R : ℝ) (K : ℕ) : ℝ := a + (K : ℝ) * (R * κ)

def markError (a κ R δ : ℝ) (K : ℕ) : ℝ :=
  (K : ℝ) * slotError (markSensitivity a κ R K) R κ δ

namespace MarkModel

variable {α : Type} [Fintype α] {a κ R δ : ℝ} {K : ℕ}
  (D : MarkModel n α a κ)

abbrev Placement (n : ℕ) := Fin n → Fin n
abbrev Latent (n : ℕ) (α : Type) := Fin n → α

def joint (F : Placement n → Latent n α → ℝ) : ℝ :=
  (FinLaw.rows D.loc).avg (fun σ => (FinLaw.rows D.p).avg (F σ))

theorem joint_mono {F G : Placement n → Latent n α → ℝ}
    (h : ∀ σ w, F σ w ≤ G σ w) : D.joint F ≤ D.joint G := by
  exact FinLaw.avg_mono _ fun σ => FinLaw.avg_mono _ (h σ)

theorem joint_congr {F G : Placement n → Latent n α → ℝ}
    (h : ∀ σ w, F σ w = G σ w) : D.joint F = D.joint G := by
  rw [show F = G from funext fun σ => funext (h σ)]

@[simp] theorem joint_const (r : ℝ) : D.joint (fun _ _ => r) = r := by
  simp [joint]

theorem joint_nonneg {F : Placement n → Latent n α → ℝ}
    (h : ∀ σ w, 0 ≤ F σ w) : 0 ≤ D.joint F := by
  exact FinLaw.avg_nonneg _ fun σ => FinLaw.avg_nonneg _ (h σ)

theorem joint_le_const {F : Placement n → Latent n α → ℝ} {r : ℝ}
    (h : ∀ σ w, F σ w ≤ r) : D.joint F ≤ r := by
  exact FinLaw.avg_le_const _ fun σ => FinLaw.avg_le_const _ (h σ)

theorem joint_add (F G : Placement n → Latent n α → ℝ) :
    D.joint (fun σ w => F σ w + G σ w) = D.joint F + D.joint G := by
  simp only [joint, FinLaw.avg_add]

theorem joint_sub (F G : Placement n → Latent n α → ℝ) :
    D.joint (fun σ w => F σ w - G σ w) = D.joint F - D.joint G := by
  simp only [joint, FinLaw.avg_sub]

theorem joint_const_mul (r : ℝ) (F : Placement n → Latent n α → ℝ) :
    D.joint (fun σ w => r * F σ w) = r * D.joint F := by
  simp only [joint, FinLaw.avg_const_mul]

theorem joint_sum (F : Fin n → Placement n → Latent n α → ℝ) :
    D.joint (fun σ w => ∑ i, F i σ w) = ∑ i, D.joint (F i) := by
  unfold joint
  have he (σ : Placement n) :
      (FinLaw.rows D.p).avg (fun w => ∑ i, F i σ w) =
        ∑ i, (FinLaw.rows D.p).avg (F i σ) :=
    FinLaw.avg_sum _ (fun i => F i σ)
  simp only [he]
  exact FinLaw.avg_sum _ (fun i σ => (FinLaw.rows D.p).avg (F i σ))

def noise (w : Latent n α) : Values n := fun i => D.W i (w i)

def mean (i : Fin n) : ℝ := (D.p i).avg (D.W i)

def totalMean : ℝ := ∑ i, D.mean i

theorem mean_nonneg (i : Fin n) : 0 ≤ D.mean i :=
  (D.p i).avg_nonneg (D.small_nonneg i)

theorem totalMean_nonneg : 0 ≤ D.totalMean :=
  Finset.sum_nonneg fun i _ => D.mean_nonneg i

theorem mean_outside (i : Fin n) (hi : i ∉ D.regular) : D.mean i = 0 := by
  unfold mean
  rw [show D.W i = fun _ => 0 from funext (D.outside_zero i hi)]
  exact (D.p i).avg_const 0

theorem noise_nonneg (w : Latent n α) : 0 ≤ D.noise w := fun i => D.small_nonneg i _

theorem noise_avg (i : Fin n) : D.joint (fun _ w => D.noise w i) = D.mean i := by
  unfold joint noise mean
  rw [FinLaw.avg_const]
  exact FinLaw.rows_marginal D.p i (D.W i)

theorem noise_update (i : Fin n) (w : Latent n α) (b : α) :
    drift (D.noise (Function.update w i b)) (D.noise w) ≤ a := by
  unfold drift noise
  rw [Finset.sum_eq_single i]
  · rw [Function.update_self]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [D.small_nonneg i b, D.small_le i (w i)]
    · linarith only [D.small_le i b, D.small_nonneg i (w i)]
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · simp

theorem weight_total (i : Fin n) (hi : i ∈ D.regular) :
    (∑ j, (D.p j).avg (D.q i j)) = 1 := by
  calc
    _ = ∑ j, (D.loc i).mass j := Finset.sum_congr rfl fun j _ =>
      (D.location_mean i hi j).symm
    _ = 1 := (D.loc i).total

theorem load_avg (i : Fin n) (hi : i ∈ D.regular) :
    D.joint (fun _ w => FinLaw.load (D.q i) w) = 1 := by
  unfold joint
  rw [FinLaw.avg_const, FinLaw.avg_load]
  exact D.weight_total i hi

/-- A discrepancy that depends only on the true latent draw. No union
bound over the number of offers or the number of states is needed. -/
def fluctuation (w : Latent n α) : ℝ :=
  ∑ j, D.mean j * |FinLaw.load (D.q j) w - 1|

theorem fluctuation_nonneg (w : Latent n α) : 0 ≤ D.fluctuation w :=
  Finset.sum_nonneg fun j _ => mul_nonneg (D.mean_nonneg j) (abs_nonneg _)

theorem fluctuation_avg (hδ : 0 < δ) :
    (FinLaw.rows D.p).avg D.fluctuation ≤ D.totalMean * (δ + κ / δ) := by
  unfold fluctuation totalMean
  rw [FinLaw.avg_sum (FinLaw.rows D.p)
    (fun j w => D.mean j * |FinLaw.load (D.q j) w - 1|), Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [FinLaw.avg_const_mul]
  by_cases hj : j ∈ D.regular
  · exact mul_le_mul_of_nonneg_left
      (FinLaw.load_abs_deviation D.p (D.q j) (D.weight_nonneg j)
        (D.weight_total j hj) (D.weight_le j) hδ) (D.mean_nonneg j)
  · simp [D.mean_outside j hj]

/-- Active marks are added to the latent profile in the auxiliary model.
A collision is allowed in this definition. -/
def state (A : Values n) (σ : Placement n) (w : Latent n α) : Values n :=
  placeAll (D.noise w) Finset.univ A σ

theorem state_nonneg {A : Values n} (hA : 0 ≤ A) (σ : Placement n) (w : Latent n α) :
    0 ≤ D.state A σ w :=
  placeAll_nonneg (D.noise_nonneg w) _ (fun i => hA i) σ

def passive (Q : Values n) : Finset (Fin n) :=
  D.regular.filter (fun i => Q i = 0)

def switched (A Q : Values n) : Finset (Fin n) :=
  (markedSet A).filter (fun i => i ∈ D.passive Q)

theorem switched_subset (A Q : Values n) : D.switched A Q ⊆ markedSet A :=
  Finset.filter_subset _ _

theorem switched_regular {A Q : Values n} {i : Fin n} (hi : i ∈ D.switched A Q) :
    i ∈ D.regular :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).1

def bonus (w : Latent n α) (x : Values n) (i : Fin n) : ℝ :=
  ∑ j, D.q i j (w j) * x j

def rate (Q : Values n) (σ : Placement n) (w : Latent n α)
    (x : Values n) (i : Fin n) : ℝ :=
  if i ∈ D.passive Q then D.bonus w x i else x (σ i)

def picked (f : Values n → Offer n) (Q : Values n) (σ : Placement n)
    (w : Latent n α) : Offer n := f (D.state Q σ w)

def beta (f : Values n → Offer n) (Q : Values n) (i : Fin n) : ℝ :=
  D.joint (fun σ w => D.bonus w (D.picked f Q σ w).1 i)

def meanOffer (f : Values n → Offer n) (Q : Values n) : Offer n :=
  (fun i => D.joint (fun σ w => D.rate Q σ w (D.picked f Q σ w).1 i),
    D.joint (fun σ w => (D.picked f Q σ w).2))

def credit (f : Values n → Offer n) (Q : Values n) (j : Fin n) : ℝ :=
  D.joint (fun σ w => D.W j (w j) * (D.picked f Q σ w).1 j)

def payoff (A Q : Values n) (σ : Placement n) (w : Latent n α) (b : Offer n) : ℝ :=
  utility (D.noise w) b + ∑ i, A i * D.rate Q σ w b.1 i

def score (f : Values n → Offer n) (A Q : Values n) : ℝ :=
  D.joint (fun σ w => D.payoff A Q σ w (D.picked f Q σ w))

theorem picked_feasible {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    (Q : Values n) (σ : Placement n) (w : Latent n α) :
    Feasible (D.picked f Q σ w) := hM.feasible _ (hf _).mem

theorem bonus_bounds (w : Latent n α) {b : Offer n} (hb : Feasible b) (i : Fin n) :
    0 ≤ D.bonus w b.1 i ∧ D.bonus w b.1 i ≤ FinLaw.load (D.q i) w := by
  constructor
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (D.weight_nonneg i j (w j)) (hb.2 j).1
  · exact Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right (D.weight_nonneg i j (w j)) (hb.2 j).2

theorem beta_bounds {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    (Q : Values n) (i : Fin n) (hi : i ∈ D.regular) :
    0 ≤ D.beta f Q i ∧ D.beta f Q i ≤ 1 := by
  have hb (σ : Placement n) (w : Latent n α) :=
    D.bonus_bounds w (D.picked_feasible hM hf Q σ w) i
  constructor
  · exact D.joint_nonneg fun σ w => (hb σ w).1
  · exact (D.joint_mono (fun σ w => (hb σ w).2)).trans (D.load_avg i hi).le

theorem meanOffer_passive (f : Values n → Offer n) (Q : Values n) (i : Fin n)
    (hi : i ∈ D.passive Q) : (D.meanOffer f Q).1 i = D.beta f Q i := by
  simp only [meanOffer, rate, if_pos hi, beta]

theorem meanOffer_feasible {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v)) (Q : Values n) :
    Feasible (D.meanOffer f Q) := by
  refine ⟨D.joint_nonneg (fun σ w => (D.picked_feasible hM hf Q σ w).1), ?_⟩
  intro i
  by_cases hi : i ∈ D.passive Q
  · rw [D.meanOffer_passive f Q i hi]
    exact D.beta_bounds hM hf Q i (Finset.mem_filter.mp hi).1
  · simp only [meanOffer, rate, if_neg hi]
    exact ⟨D.joint_nonneg (fun σ w =>
      ((D.picked_feasible hM hf Q σ w).2 (σ i)).1),
      D.joint_le_const (fun σ w => ((D.picked_feasible hM hf Q σ w).2 (σ i)).2)⟩

theorem meanOffer_price {M : Set (Offer n)} {f : Values n → Offer n}
    (hf : ∀ v, Best M v (f v)) (hp : ∀ b ∈ M, b.2 ≤ R) (Q : Values n) :
    (D.meanOffer f Q).2 ≤ R := by
  exact D.joint_le_const fun σ w => hp _ (hf (D.state Q σ w)).mem

theorem credit_bounds {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v)) (Q : Values n) (j : Fin n) :
    0 ≤ D.credit f Q j ∧ D.credit f Q j ≤ D.mean j := by
  constructor
  · exact D.joint_nonneg fun σ w => mul_nonneg (D.small_nonneg j (w j))
      ((D.picked_feasible hM hf Q σ w).2 j).1
  · refine le_trans ?_ (D.noise_avg j).le
    exact D.joint_mono fun σ w => mul_le_of_le_one_right (D.small_nonneg j (w j))
      ((D.picked_feasible hM hf Q σ w).2 j).2

/-- Reversing the two small-value weights turns each averaged group
allocation into a sum of the original allocation-weighted credits. -/
theorem beta_times_small (f : Values n → Offer n) (Q : Values n) (i : Fin n) (b : α) :
    D.W i b * D.beta f Q i = ∑ j, D.q j i b * D.credit f Q j := by
  let F (j : Fin n) (σ : Placement n) (w : Latent n α) :=
    D.W j (w j) * (D.picked f Q σ w).1 j
  have he (σ : Placement n) (w : Latent n α) :
      D.W i b * D.bonus w (D.picked f Q σ w).1 i =
        ∑ j, D.q j i b * F j σ w := by
    unfold bonus
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold F
    rw [← mul_assoc, D.balance i j b (w j)]
    ring
  calc
    _ = D.joint (fun σ w => D.W i b * D.bonus w (D.picked f Q σ w).1 i) :=
      (D.joint_const_mul _ _).symm
    _ = D.joint (fun σ w => ∑ j, D.q j i b * F j σ w) := D.joint_congr he
    _ = ∑ j, D.joint (fun σ w => D.q j i b * F j σ w) :=
      D.joint_sum (fun j σ w => D.q j i b * F j σ w)
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact D.joint_const_mul _ (F j)

theorem beta_total (f : Values n → Offer n) (Q : Values n) (w : Latent n α) :
    (∑ i, D.W i (w i) * D.beta f Q i) =
      ∑ j, FinLaw.load (D.q j) w * D.credit f Q j := by
  calc
    _ = ∑ i, ∑ j, D.q j i (w i) * D.credit f Q j :=
      Finset.sum_congr rfl fun i _ => D.beta_times_small f Q i (w i)
    _ = ∑ j, ∑ i, D.q j i (w i) * D.credit f Q j := Finset.sum_comm
    _ = _ := by simp only [FinLaw.load, Finset.sum_mul]

theorem beta_discrepancy {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    (Q : Values n) (w : Latent n α) :
    |(∑ i, D.W i (w i) * D.beta f Q i) - (∑ j, D.credit f Q j)| ≤
      D.fluctuation w := by
  rw [D.beta_total, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨hn, hu⟩ := D.credit_bounds hM hf Q j
  have he : FinLaw.load (D.q j) w * D.credit f Q j - D.credit f Q j =
      D.credit f Q j * (FinLaw.load (D.q j) w - 1) := by ring
  rw [he, abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

/-- The allocation at a marked position may differ from the averaged
small allocation. At most K such differences can cost anything. -/
theorem meanOffer_beta_discrepancy {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    {Q : Values n} (hQ : ShortPattern R K Q) (w : Latent n α) :
    |(∑ i, D.W i (w i) * (D.meanOffer f Q).1 i) -
      (∑ i, D.W i (w i) * D.beta f Q i)| ≤ (K : ℝ) * a := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt (i : Fin n) :
      |D.W i (w i) * (D.meanOffer f Q).1 i - D.W i (w i) * D.beta f Q i| ≤
        if i ∈ markedSet Q then a else 0 := by
    by_cases hi : i ∈ D.regular
    · by_cases hmark : i ∈ markedSet Q
      · rw [if_pos hmark, ← mul_sub, abs_mul, abs_of_nonneg (D.small_nonneg i _)]
        have hb := D.beta_bounds hM hf Q i hi
        have hx := (D.meanOffer_feasible hM hf Q).2 i
        have hd : |(D.meanOffer f Q).1 i - D.beta f Q i| ≤ 1 := by
          apply abs_le.mpr
          constructor <;> linarith only [hb.1, hb.2, hx.1, hx.2]
        exact (mul_le_of_le_one_right (D.small_nonneg i _) hd).trans (D.small_le i _)
      · have hz : Q i = 0 := by
          by_contra hn
          exact hmark ((mem_markedSet Q i).mpr hn)
        have hp : i ∈ D.passive Q := Finset.mem_filter.mpr ⟨hi, hz⟩
        rw [if_neg hmark, D.meanOffer_passive f Q i hp, sub_self, abs_zero]
    · rw [D.outside_zero i hi, zero_mul, zero_mul, sub_self, abs_zero]
      split
      · exact D.a_nonneg
      · exact le_rfl
  refine (Finset.sum_le_sum (fun i _ => hpt i)).trans ?_
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun i => i ∈ markedSet Q) = markedSet Q := by
    ext i
    simp
  rw [he]
  exact sum_le_card_budget _ (fun _ => a) hQ.count D.a_nonneg (fun _ _ => le_rfl)

theorem score_formula (f : Values n → Offer n) (A Q : Values n) :
    D.score f A Q = (∑ j, D.credit f Q j) - (D.meanOffer f Q).2 +
      ∑ i, A i * (D.meanOffer f Q).1 i := by
  let F (j : Fin n) (σ : Placement n) (w : Latent n α) :=
    D.W j (w j) * (D.picked f Q σ w).1 j
  let G (i : Fin n) (σ : Placement n) (w : Latent n α) :=
    D.rate Q σ w (D.picked f Q σ w).1 i
  change D.joint (fun σ w => ((∑ j, F j σ w) - (D.picked f Q σ w).2) +
    ∑ i, A i * G i σ w) = _
  rw [D.joint_add, D.joint_sub, D.joint_sum F,
    D.joint_sum (fun i σ w => A i * G i σ w)]
  have he : (∑ i, D.joint (fun σ w => A i * G i σ w)) =
      ∑ i, A i * (D.meanOffer f Q).1 i := by
    exact Finset.sum_congr rfl fun i _ => D.joint_const_mul _ (G i)
  rw [he]
  rfl

/-- The same deterministic error term works for all reported profiles
at this realization of the true latent values. -/
theorem utility_score_discrepancy {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    (A : Values n) {Q : Values n} (hQ : ShortPattern R K Q) (w : Latent n α) :
    |utility (D.noise w + A) (D.meanOffer f Q) - D.score f A Q| ≤
      (K : ℝ) * a + D.fluctuation w := by
  have h₁ := abs_le.mp (D.meanOffer_beta_discrepancy hM hf hQ w)
  have h₂ := abs_le.mp (D.beta_discrepancy hM hf Q w)
  rw [D.score_formula]
  simp only [utility, Pi.add_apply, noise, add_mul, Finset.sum_add_distrib]
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-! A shared draw σ places all matched marks. Only the active marks of
A that are passive in Q require the weighted substitution estimate. -/

def mixed (A Q : Values n) (σ : Placement n) (w : Latent n α) : Values n :=
  spreadAll (placeAll (D.noise w) (Finset.univ \ D.switched A Q) A σ)
    (D.switched A Q) A D.q w

theorem payoff_mixed (A Q : Values n) (σ : Placement n) (w : Latent n α)
    (b : Offer n) : D.payoff A Q σ w b = utility (D.mixed A Q σ w) b := by
  let I := D.switched A Q
  have he (i : Fin n) : A i * D.rate Q σ w b.1 i =
      if i ∈ I then A i * D.bonus w b.1 i else A i * b.1 (σ i) := by
    by_cases hi : i ∈ D.passive Q
    · by_cases hz : A i = 0
      · simp [hz]
      · have hm : i ∈ I := Finset.mem_filter.mpr ⟨(mem_markedSet A i).mpr hz, hi⟩
        simp only [rate, if_pos hi, if_pos hm]
    · have hm : i ∉ I := fun h => hi (Finset.mem_filter.mp h).2
      simp only [rate, if_neg hi, if_neg hm]
  have hsum : (∑ i, A i * D.rate Q σ w b.1 i) =
      (∑ i ∈ Finset.univ \ I, A i * b.1 (σ i)) +
        ∑ i ∈ I, A i * D.bonus w b.1 i := by
    rw [← sum_on_and_off I (fun i => A i * D.bonus w b.1 i)
      (fun i => A i * b.1 (σ i))]
    exact Finset.sum_congr rfl fun i _ => he i
  unfold payoff mixed
  rw [hsum, utility_spreadAll, utility_placeAll, add_assoc]
  rfl

theorem payoff_self (A : Values n) (σ : Placement n) (w : Latent n α)
    (b : Offer n) : D.payoff A A σ w b = utility (D.state A σ w) b := by
  unfold payoff state
  rw [utility_placeAll]
  apply congrArg (fun x => utility (D.noise w) b + x)
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ D.passive A
  · have hz : A i = 0 := (Finset.mem_filter.mp hi).2
    simp [hz]
  · simp only [rate, if_neg hi]

theorem score_self (f : Values n → Offer n) (A : Values n) :
    D.score f A A = D.joint (fun σ w => chosenUtility f (D.state A σ w)) := by
  exact D.joint_congr fun σ w => D.payoff_self A σ w (D.picked f A σ w)

theorem score_self_nonneg {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v)) (A : Values n) :
    0 ≤ D.score f A A := by
  rw [D.score_self]
  refine D.joint_nonneg fun σ w => ?_
  simpa only [utility_zero, chosenUtility] using
    (hf (D.state A σ w)).optimal 0 hM.outside

theorem switched_count {A : Values n} (hA : ShortPattern R K A) (Q : Values n) :
    (D.switched A Q).card ≤ K :=
  (Finset.card_le_card (D.switched_subset A Q)).trans hA.count

theorem sensitivity_bound (hR : 0 ≤ R) {A : Values n} (hA : ShortPattern R K A)
    (Q : Values n) :
    a + (∑ i ∈ D.switched A Q, A i * κ) ≤ markSensitivity a κ R K := by
  refine add_le_add le_rfl (sum_le_card_budget _ _ (D.switched_count hA Q)
    (mul_nonneg hR D.κ_nonneg) ?_)
  exact fun i _ => mul_le_mul_of_nonneg_right (hA.upper i) D.κ_nonneg

theorem error_bound (hR : 0 ≤ R) (hδ : 0 < δ) {A : Values n}
    (hA : ShortPattern R K A) (Q : Values n) :
    (∑ i ∈ D.switched A Q, slotError (markSensitivity a κ R K) (A i) κ δ) ≤
      markError a κ R δ K := by
  let B := markSensitivity a κ R K
  have hb : 0 ≤ B := add_nonneg D.a_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hR D.κ_nonneg))
  have ht : 0 ≤ δ + κ + κ / δ := add_nonneg (add_nonneg hδ.le D.κ_nonneg)
    (div_nonneg D.κ_nonneg hδ.le)
  have he : 0 ≤ slotError B R κ δ := add_nonneg
    (add_nonneg hb (add_nonneg hb (mul_nonneg hR D.κ_nonneg))) (mul_nonneg hR ht)
  refine sum_le_card_budget _ _ (D.switched_count hA Q) he ?_
  intro i _
  unfold slotError
  exact add_le_add (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (hA.upper i) D.κ_nonneg)))
      (mul_le_mul_of_nonneg_right (hA.upper i) ht)

set_option maxHeartbeats 2000000 in
/-- Main comparison of the auxiliary model. The score of every deviation
is bounded by the truthful score plus an error uniform in both profiles.
In particular, there is no factor equal to the number of possible pairs
of profiles. -/
theorem score_le_self {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    (hR : 0 ≤ R) (hδ : 0 < δ) {A : Values n} (hA : ShortPattern R K A)
    (Q : Values n) :
    D.score f A Q ≤ D.score f A A + markError a κ R δ K := by
  let I := D.switched A Q
  let J := Finset.univ \ I
  let B := markSensitivity a κ R K
  let P := FinLaw.rows D.p
  let L := FinLaw.rows D.loc
  let F (σ : Placement n) := P.avg (fun w => chosenUtility f (D.state A σ w))
  let E := ∑ i ∈ I, slotError B (A i) κ δ
  have hloc : ∀ i ∈ I, ∀ j, (D.loc i).mass j = (D.p j).avg (D.q i j) := by
    intro i hi j
    exact D.location_mean i (D.switched_regular hi) j
  have hmix (σ : Placement n) :
      P.avg (fun w => chosenUtility f (D.mixed A Q σ w)) ≤
        L.avg (fun τ => F (FinLaw.refresh I σ τ)) + E := by
    let z (w : Latent n α) := placeAll (D.noise w) J A σ
    have hz (i : Fin n) (w : Latent n α) (b : α) :
        drift (z (Function.update w i b)) (z w) ≤ a := by
      unfold z
      rw [drift_placeAll]
      exact D.noise_update i w b
    have h := many_mark_comparison hM hf D.p D.loc A D.q
      (fun i => hA.nonneg i) D.weight_nonneg D.κ_nonneg D.weight_le hδ
      I hloc (D.sensitivity_bound hR hA Q) z hz
    have he (τ : Placement n) (w : Latent n α) :
        placeAll (z w) I A τ = D.state A (FinLaw.refresh I σ τ) w :=
      placeAll_refresh (D.noise w) I A σ τ
    simp only [he] at h
    exact h
  have hscore : D.score f A Q ≤ D.joint
      (fun σ w => chosenUtility f (D.mixed A Q σ w)) := by
    refine D.joint_mono fun σ w => ?_
    rw [D.payoff_mixed]
    exact (hf _).optimal _ (hf (D.state Q σ w)).mem
  have hle := L.avg_mono hmix
  have hrefresh : L.avg (fun σ => L.avg (fun τ => F (FinLaw.refresh I σ τ))) = L.avg F :=
    FinLaw.rows_refresh D.loc I F
  rw [FinLaw.avg_add, FinLaw.avg_const, hrefresh] at hle
  rw [D.score_self]
  exact hscore.trans (hle.trans (add_le_add le_rfl (D.error_bound hR hδ hA Q)))

/-- The true matching offer is an approximate utility maximizer against
all other averaged offers at the same realized profile. -/
theorem averaged_offer_comparison {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    (hR : 0 ≤ R) (hδ : 0 < δ) {A Q : Values n}
    (hA : ShortPattern R K A) (hQ : ShortPattern R K Q) (w : Latent n α) :
    utility (D.noise w + A) (D.meanOffer f Q) ≤
      utility (D.noise w + A) (D.meanOffer f A) +
        (markError a κ R δ K + 2 * ((K : ℝ) * a + D.fluctuation w)) := by
  have ht := (abs_le.mp (D.utility_score_discrepancy hM hf A hA w)).1
  have hd := (abs_le.mp (D.utility_score_discrepancy hM hf A hQ w)).2
  have he := D.score_le_self hM hf hR hδ hA Q
  linarith only [ht, hd, he]

/-- The outside option obeys the same approximate incentive bound. -/
theorem averaged_outside_comparison {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    (hR : 0 ≤ R) (hδ : 0 < δ) {A : Values n}
    (hA : ShortPattern R K A) (w : Latent n α) :
    utility (D.noise w + A) (0 : Offer n) ≤
      utility (D.noise w + A) (D.meanOffer f A) +
        (markError a κ R δ K + 2 * ((K : ℝ) * a + D.fluctuation w)) := by
  have ht := (abs_le.mp (D.utility_score_discrepancy hM hf A hA w)).1
  have hu := D.score_self_nonneg hM hf A
  have he := D.score_le_self hM hf hR hδ hA A
  have hn := add_nonneg (mul_nonneg (Nat.cast_nonneg K) D.a_nonneg)
    (D.fluctuation_nonneg w)
  rw [utility_zero]
  linarith only [ht, hu, he, hn]

/-! Constructing the actual finite averaged menu for any finite family
of marked profiles. The size bound is the number of profiles plus one.
The final discount gives an expected payment guarantee at every retained
profile, with expectation only over the true latent values. -/

open scoped Classical in
def averagedMenu (f : Values n → Offer n) (H : Finset (Values n)) : Finset (Offer n) :=
  insert 0 (H.image (D.meanOffer f))

theorem mem_averagedMenu {f : Values n → Offer n} {H : Finset (Values n)}
    {b : Offer n} : b ∈ D.averagedMenu f H ↔ b = 0 ∨ ∃ Q ∈ H, D.meanOffer f Q = b := by
  classical
  unfold averagedMenu
  rw [Finset.mem_insert, Finset.mem_image]

theorem averagedMenu_card (f : Values n → Offer n) (H : Finset (Values n)) :
    (D.averagedMenu f H).card ≤ H.card + 1 := by
  classical
  unfold averagedMenu
  exact (Finset.card_insert_le _ _).trans (add_le_add Finset.card_image_le le_rfl)

theorem averagedMenu_isMenu {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v)) (H : Finset (Values n)) :
    IsMenu (↑(D.averagedMenu f H) : Set (Offer n)) := by
  refine ⟨D.mem_averagedMenu.mpr (Or.inl rfl), ?_⟩
  intro b hb
  rcases D.mem_averagedMenu.mp hb with rfl | ⟨Q, _, rfl⟩
  · simp [Feasible]
  · exact D.meanOffer_feasible hM hf Q

theorem averagedMenu_price {M : Set (Offer n)} {f : Values n → Offer n}
    (hf : ∀ v, Best M v (f v)) (hR : 0 ≤ R) (hp : ∀ b ∈ M, b.2 ≤ R)
    (H : Finset (Values n)) (b : Offer n) (hb : b ∈ D.averagedMenu f H) : b.2 ≤ R := by
  rcases D.mem_averagedMenu.mp hb with rfl | ⟨Q, _, rfl⟩
  · exact hR
  · exact D.meanOffer_price hf hp Q

theorem averagedMenu_near {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    (hR : 0 ≤ R) (hδ : 0 < δ) {H : Finset (Values n)}
    (hH : ∀ A ∈ H, ShortPattern R K A) {A : Values n} (hA : A ∈ H)
    (w : Latent n α) (b : Offer n) (hb : b ∈ D.averagedMenu f H) :
    utility (D.noise w + A) b ≤ utility (D.noise w + A) (D.meanOffer f A) +
      (markError a κ R δ K + 2 * ((K : ℝ) * a + D.fluctuation w)) := by
  rcases D.mem_averagedMenu.mp hb with rfl | ⟨Q, hQ, rfl⟩
  · exact D.averaged_outside_comparison hM hf hR hδ (hH A hA) w
  · exact D.averaged_offer_comparison hM hf hR hδ (hH A hA) (hH Q hQ) w

def averageLoss (a κ R δ γ m : ℝ) (K : ℕ) : ℝ :=
  γ * R + (markError a κ R δ K + 2 * ((K : ℝ) * a + m * (δ + κ / δ))) / γ

set_option maxHeartbeats 1600000 in
/-- The discounted menu earns the expected price of the auxiliary
placement model up to an explicit additive error, separately at every
retained mark profile. This includes seller-favorable maximization over
all offers and the outside option. -/
theorem averagedMenu_revenue {M : Set (Offer n)} (hM : IsMenu M)
    {f : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    (hR : 0 ≤ R) (hp : ∀ b ∈ M, b.2 ≤ R) (hδ : 0 < δ)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (H : Finset (Values n)) (hH : ∀ A ∈ H, ShortPattern R K A) :
    ∃ T : Finset (Offer n), IsMenu (↑T : Set (Offer n)) ∧ T.card ≤ H.card + 1 ∧
      (∀ b ∈ T, b.2 ≤ R) ∧
      ∀ g : Values n → Offer n, (∀ v, Best (↑T) v (g v)) →
        ∀ A ∈ H, (D.meanOffer f A).2 ≤
          (FinLaw.rows D.p).avg (fun w => (g (D.noise w + A)).2) +
            averageLoss a κ R δ γ D.totalMean K := by
  classical
  let U := D.averagedMenu f H
  let T := U.image (discount γ)
  have hU : IsMenu (↑U : Set (Offer n)) := D.averagedMenu_isMenu hM hf H
  have he : (↑T : Set (Offer n)) = discount γ '' (↑U : Set (Offer n)) := by
    ext b
    simp [T]
  have hT : IsMenu (↑T : Set (Offer n)) := by
    rw [he]
    exact hU.discount_image hγ1
  refine ⟨T, hT, Finset.card_image_le.trans (D.averagedMenu_card f H), ?_, ?_⟩
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    exact (mul_le_of_le_one_left (hU.feasible c hc).1 (sub_le_self 1 hγ.le)).trans
      (D.averagedMenu_price hf hR hp H c hc)
  · intro g hg A hA
    let P := FinLaw.rows D.p
    let e (w : Latent n α) := markError a κ R δ K +
      2 * ((K : ℝ) * a + D.fluctuation w)
    let pay (w : Latent n α) := (g (D.noise w + A)).2
    have ha : D.meanOffer f A ∈ U :=
      D.mem_averagedMenu.mpr (Or.inr ⟨A, hA, rfl⟩)
    have hpoint (w : Latent n α) : (D.meanOffer f A).2 ≤
        pay w + (γ * R + e w / γ) := by
      have hnear : ∀ b ∈ (↑U : Set (Offer n)), utility (D.noise w + A) b ≤
          utility (D.noise w + A) (D.meanOffer f A) + e w :=
        fun b hb => D.averagedMenu_near hM hf hR hδ hH hA w b hb
      have henn : 0 ≤ e w := by
        have hh := hnear (D.meanOffer f A) ha
        linarith only [hh]
      have hwin := hg (D.noise w + A)
      rw [he] at hwin
      have hlow := discounted_payment_bound (x := D.noise w + A)
        (y := D.noise w + A) hU hγ hγ1 henn ha hnear hwin
      rw [drift_self, mul_zero, add_zero] at hlow
      have hprice := mul_le_mul_of_nonneg_left (D.meanOffer_price hf hp A) hγ.le
      unfold pay
      linarith only [hlow, hprice]
    have herr : P.avg e ≤ markError a κ R δ K +
        2 * ((K : ℝ) * a + D.totalMean * (δ + κ / δ)) := by
      unfold e
      rw [FinLaw.avg_add, FinLaw.avg_const, FinLaw.avg_const_mul,
        FinLaw.avg_add, FinLaw.avg_const]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (D.fluctuation_avg hδ)) zero_le_two)
    have havg := P.avg_mono (F := fun _ => (D.meanOffer f A).2) hpoint
    rw [FinLaw.avg_const, FinLaw.avg_add, FinLaw.avg_add, FinLaw.avg_const,
      FinLaw.avg_div_const] at havg
    exact havg.trans (add_le_add le_rfl (add_le_add le_rfl
      (div_le_div_of_nonneg_right herr hγ.le)))

end MarkModel

end FE171



namespace FE171

/-! A finite comparison principle for independently changing the rows of
an experiment. The sum of the one-row differences is tested at each
intermediate subset. A factorial weighting cancels all interior terms.
This will allow mark identities to be resampled without conditioning on
distinctness or dividing by probabilities of individual configurations. -/

namespace SwitchCube

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def factorialWeight (k l : ℕ) : ℝ := (k.factorial : ℝ) * (l.factorial : ℝ)

def edgeWeight (k l : ℕ) : ℝ :=
  factorialWeight k l + factorialWeight (k - 1) (l + 1)

def weight (s : Finset ι) : ℝ := factorialWeight s.card (Finset.univ \ s).card

def normalization (α : Type) [Fintype α] : ℝ :=
  ((Fintype.card α : ℝ) + 1) * ((Fintype.card α).factorial : ℝ)

theorem weight_nonneg (s : Finset ι) : 0 ≤ weight s :=
  mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem normalization_pos (α : Type) [Fintype α] : 0 < normalization α := by
  exact mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem factorialWeight_comm (k l : ℕ) : factorialWeight k l = factorialWeight l k :=
  mul_comm _ _

theorem edgeWeight_identity (k l : ℕ) :
    (k : ℝ) * edgeWeight k l =
      if k = 0 then 0 else ((k : ℝ) + (l : ℝ) + 1) * factorialWeight k l := by
  cases k with
  | zero => simp
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k)]
    change ((k + 1 : ℕ) : ℝ) * (factorialWeight (k + 1) l + factorialWeight k (l + 1)) =
      (((k + 1 : ℕ) : ℝ) + (l : ℝ) + 1) * factorialWeight (k + 1) l
    simp only [factorialWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_succ]
    ring

theorem weight_erase {s : Finset ι} {i : ι} (hi : i ∈ s) :
    weight s + weight (s.erase i) = edgeWeight s.card (Finset.univ \ s).card := by
  have he : Finset.univ \ s.erase i = insert i (Finset.univ \ s) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  have hn : i ∉ Finset.univ \ s := by simp [hi]
  unfold weight edgeWeight
  rw [he, Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem hi]

theorem weight_insert {s : Finset ι} {i : ι} (hi : i ∉ s) :
    weight s + weight (insert i s) = edgeWeight (Finset.univ \ s).card s.card := by
  have he : Finset.univ \ insert i s = (Finset.univ \ s).erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  have hm : i ∈ Finset.univ \ s := by simp [hi]
  unfold weight edgeWeight
  rw [he, Finset.card_erase_of_mem hm, Finset.card_insert_of_notMem hi]
  unfold factorialWeight
  ring

def toggle (i : ι) (s : Finset ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

theorem toggle_involutive (i : ι) : Function.Involutive (toggle i) := by
  intro s
  by_cases hi : i ∈ s
  · simp [toggle, hi, Finset.insert_erase hi]
  · simp [toggle, hi, Finset.erase_insert hi]

def coefficient (i : ι) (s : Finset ι) : ℝ :=
  if i ∈ s then edgeWeight s.card (Finset.univ \ s).card
  else -edgeWeight (Finset.univ \ s).card s.card

/-- Each coordinate gives a pair of oppositely oriented contributions
at the endpoints of every edge. -/
theorem sum_coordinate (F : Finset ι → ℝ) (i : ι) :
    (∑ s : Finset ι, weight s * (F (insert i s) - F (s.erase i))) =
      ∑ s : Finset ι, coefficient i s * F s := by
  let B (s : Finset ι) :=
    if i ∈ s then -(weight s * F (s.erase i)) else weight s * F (insert i s)
  let e : Finset ι ≃ Finset ι :=
    ⟨toggle i, toggle i, toggle_involutive i, toggle_involutive i⟩
  have he : (∑ s : Finset ι, B (toggle i s)) = ∑ s : Finset ι, B s :=
    Equiv.sum_comp e B
  have hpt (s : Finset ι) : weight s * (F (insert i s) - F (s.erase i)) =
      coefficient i s * F s + B s - B (toggle i s) := by
    by_cases hi : i ∈ s
    · have hn : i ∉ s.erase i := by simp
      simp only [coefficient, B, toggle, if_pos hi, if_neg hn,
        Finset.insert_erase hi, Finset.insert_eq_of_mem hi, ← weight_erase hi]
      ring
    · have hm : i ∈ insert i s := Finset.mem_insert_self _ _
      simp only [coefficient, B, toggle, if_neg hi, if_pos hm,
        Finset.erase_insert hi, Finset.erase_eq_of_notMem hi, ← weight_insert hi]
      ring
  calc
    _ = ∑ s : Finset ι, (coefficient i s * F s + B s - B (toggle i s)) :=
      Finset.sum_congr rfl fun s _ => hpt s
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, he, add_sub_cancel_right]

theorem sum_coefficient (hn : 0 < Fintype.card ι) (s : Finset ι) :
    (∑ i, coefficient i s) =
      (if s = Finset.univ then normalization ι else 0) -
      (if s = ∅ then normalization ι else 0) := by
  have hu : (Finset.univ : Finset ι) ≠ ∅ := by
    intro h
    have hc := congrArg Finset.card h
    rw [Finset.card_univ, Finset.card_empty] at hc
    exact hn.ne' hc
  have hs : (Finset.univ \ s).card = 0 ↔ s = Finset.univ := by
    rw [Finset.card_eq_zero]
    constructor
    · intro he
      ext i
      constructor
      · intro _
        exact Finset.mem_univ _
      · intro _
        by_contra h
        have hm : i ∈ Finset.univ \ s := by simp [h]
        rw [he] at hm
        exact Finset.notMem_empty _ hm
    · intro he
      rw [he]
      simp
  have hk : s.card = 0 ↔ s = ∅ := Finset.card_eq_zero
  have he : (∑ i, coefficient i s) =
      (s.card : ℝ) * edgeWeight s.card (Finset.univ \ s).card -
      ((Finset.univ \ s).card : ℝ) * edgeWeight (Finset.univ \ s).card s.card := by
    unfold coefficient
    rw [sum_on_and_off s (fun _ => edgeWeight s.card (Finset.univ \ s).card)
      (fun _ => -edgeWeight (Finset.univ \ s).card s.card)]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [he, edgeWeight_identity, edgeWeight_identity]
  simp only [hs, hk]
  by_cases h0 : s = ∅
  · subst s
    simp [hu.symm, normalization, factorialWeight]
  by_cases h1 : s = Finset.univ
  · subst s
    simp [hu, normalization, factorialWeight]
  simp only [if_neg h0, if_neg h1, sub_self]
  rw [factorialWeight_comm s.card (Finset.univ \ s).card,
    add_comm (s.card : ℝ) ((Finset.univ \ s).card : ℝ), sub_self]

theorem divergence (hn : 0 < Fintype.card ι) (F : Finset ι → ℝ) :
    (∑ s : Finset ι, weight s * (∑ i, (F (insert i s) - F (s.erase i)))) =
      normalization ι * (F Finset.univ - F ∅) := by
  calc
    _ = ∑ i, ∑ s : Finset ι, weight s * (F (insert i s) - F (s.erase i)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ i, ∑ s : Finset ι, coefficient i s * F s :=
      Finset.sum_congr rfl fun i _ => sum_coordinate F i
    _ = ∑ s : Finset ι, (∑ i, coefficient i s) * F s := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp [sum_coefficient hn, sub_mul, ite_mul, Finset.sum_sub_distrib, mul_sub]

theorem sum_weight (hn : 0 < Fintype.card ι) :
    (∑ s : Finset ι, weight s) = normalization ι := by
  have h := divergence hn (fun s => (s.card : ℝ))
  have hd (s : Finset ι) (i : ι) :
      ((insert i s).card : ℝ) - ((s.erase i).card : ℝ) = 1 := by
    by_cases hi : i ∈ s
    · have he : (s.erase i).card + 1 = s.card := by
        rw [← Finset.card_insert_of_notMem (show i ∉ s.erase i by simp),
          Finset.insert_erase hi]
      rw [Finset.insert_eq_of_mem hi, ← he, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Finset.erase_eq_of_notMem hi, Finset.card_insert_of_notMem hi,
        Nat.cast_add, Nat.cast_one]
      ring
  simp only [hd, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one,
    Finset.card_empty, Nat.cast_zero, sub_zero] at h
  rw [← Finset.sum_mul] at h
  exact mul_right_cancel₀ (Nat.cast_pos.mpr hn).ne' h

/-- The aggregate direction bound need not hold separately for any one
coordinate. It suffices that it holds after summing over all coordinates
at each common background subset. -/
theorem comparison (hn : 0 < Fintype.card ι) (F : Finset ι → ℝ) {E : ℝ}
    (h : ∀ s, (∑ i, (F (insert i s) - F (s.erase i))) ≤ E) :
    F Finset.univ ≤ F ∅ + E := by
  have hle : normalization ι * (F Finset.univ - F ∅) ≤ normalization ι * E := by
    calc
      _ = ∑ s : Finset ι, weight s * (∑ i, (F (insert i s) - F (s.erase i))) :=
        (divergence hn F).symm
      _ ≤ ∑ s : Finset ι, weight s * E :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (weight_nonneg s)
      _ = _ := by rw [← Finset.sum_mul, sum_weight hn]
  have hd := le_of_mul_le_mul_left hle (normalization_pos ι)
  linarith only [hd]

end SwitchCube

namespace FinLaw

variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]

theorem avg_mono_support (P : FinLaw α) {F G : α → ℝ}
    (h : ∀ x, P.mass x ≠ 0 → F x ≤ G x) : P.avg F ≤ P.avg G := by
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : P.mass x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_right (h x hx) (P.nonneg x)

theorem rows_redraw (p : ι → FinLaw α) (i : ι) (F : (ι → α) → ℝ) :
    (rows p).avg F = (rows p).avg (fun w =>
      (p i).avg (fun b => F (Function.update w i b))) := by
  have h := rows_swap p i (fun w _ => F w)
  simp only [avg_const] at h
  exact h.symm

/-- Exchange the ith coordinates of two independent samples of the same
product table. This also works when some row probabilities vanish. -/
theorem rows_swap_twins (p : ι → FinLaw α) (i : ι)
    (F : (ι → α) → (ι → α) → ℝ) :
    (rows p).avg (fun z => (rows p).avg (F z)) =
      (rows p).avg (fun z => (rows p).avg (fun w =>
        F (Function.update z i (w i)) (Function.update w i (z i)))) := by
  have hu (w : ι → α) (a b : α) :
      Function.update (Function.update w i a) i b = Function.update w i b := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hj]
  calc
    _ = (rows p).avg (fun z => (p i).avg (fun b =>
        (rows p).avg (fun w => F z (Function.update w i b)))) := by
      exact (rows p).avg_congr fun z => rows_resample p i (F z)
    _ = (rows p).avg (fun z => (p i).avg (fun b =>
        (rows p).avg (fun w => F (Function.update z i b) (Function.update w i (z i))))) :=
      (rows_swap p i (fun z b => (rows p).avg (fun w => F z (Function.update w i b)))).symm
    _ = _ := by
      refine (rows p).avg_congr fun z => ?_
      rw [rows_resample p i (fun w =>
        F (Function.update z i (w i)) (Function.update w i (z i)))]
      simp only [Function.update_self, hu]

/-- A stationary finite measure cancels the aggregate effect of a
transition kernel on any real-valued test. -/
theorem stationary_sum (l : ι → FinLaw ι) (r G : ι → ℝ)
    (h : ∀ j, (∑ i, r i * (l i).mass j) = r j) :
    (∑ i, r i * (G i - (l i).avg G)) = 0 := by
  have he : (∑ i, r i * (l i).avg G) = ∑ j, r j * G j := by
    calc
      _ = ∑ i, ∑ j, r i * (l i).mass j * G j := by
        unfold avg
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = ∑ j, ∑ i, r i * (l i).mass j * G j := Finset.sum_comm
      _ = _ := by simp only [← Finset.sum_mul, h]
  simp only [mul_sub, Finset.sum_sub_distrib, he, sub_self]

end FinLaw

variable {n : ℕ}

def activeMark (t : ℝ) : ℝ := if t = 0 then 0 else 1

theorem activeMark_nonneg (t : ℝ) : 0 ≤ activeMark t := by
  unfold activeMark
  split
  · exact le_rfl
  · exact zero_le_one

@[simp] theorem addMark_zero (v : Values n) (i : Fin n) : addMark v i 0 = v := by
  funext j
  simp [addMark]

theorem drift_add_same (x y z : Values n) : drift (x + z) (y + z) = drift x y := by
  unfold drift
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  rw [add_sub_add_right_eq_sub]

theorem placeAll_identity (v A : Values n) :
    placeAll v Finset.univ A id = v + A := by
  funext i
  change v i + (∑ j : Fin n, if i = j then A j else 0) = v i + A i
  simp

def markVector {α : Type} (M : Fin n → α → ℝ) (z : Fin n → α) : Values n :=
  fun i => M i (z i)

/-! Coordinatewise erasure and mark rounding can be followed by taking
an independent copy of the small draws. The following inequality controls
this decoupling by twice the small-value cap times the expected number of
marks, for any Lipschitz test. -/

namespace MarkModel

variable {α : Type} [Fintype α] {a κ : ℝ} (D : MarkModel n α a κ)

def visit (M : Fin n → α → ℝ) (i : Fin n) : ℝ :=
  (D.p i).avg (fun b => activeMark (M i b))

def visits (M : Fin n → α → ℝ) : ℝ := ∑ i, D.visit M i

theorem visit_nonneg (M : Fin n → α → ℝ) (i : Fin n) : 0 ≤ D.visit M i :=
  (D.p i).avg_nonneg fun _ => activeMark_nonneg _

theorem visits_nonneg (M : Fin n → α → ℝ) : 0 ≤ D.visits M :=
  Finset.sum_nonneg fun i _ => D.visit_nonneg M i

def smallMix (s : Finset (Fin n)) (z w : Latent n α) : Values n :=
  D.noise (FinLaw.refresh s w z)

theorem smallMix_drift (s : Finset (Fin n)) (i : Fin n) (z w : Latent n α) :
    drift (D.smallMix (insert i s) z w) (D.smallMix (s.erase i) z w) ≤ a := by
  have he : FinLaw.refresh (insert i s) w z =
      Function.update (FinLaw.refresh (s.erase i) w z) i (z i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [FinLaw.refresh]
    · simp [FinLaw.refresh, hj]
  unfold smallMix
  rw [he]
  exact D.noise_update _ _ _

theorem smallMix_swap (s : Finset (Fin n)) (i : Fin n) (z w : Latent n α) :
    D.smallMix (s.erase i) (Function.update z i (w i)) (Function.update w i (z i)) =
      D.smallMix (insert i s) z w := by
  apply congrArg D.noise
  funext j
  by_cases hj : j = i
  · subst j
    simp [FinLaw.refresh]
  · simp [FinLaw.refresh, hj]

theorem markVector_erase_swap (M : Fin n → α → ℝ) (i : Fin n)
    (z : Latent n α) (b : α) :
    Function.update (markVector M (Function.update z i b)) i 0 =
      Function.update (markVector M z) i 0 := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [markVector, hj]

/-- Without the ith mark the two experiments have exactly equal expected
tests. The swap preserves every other mark and latent coordinate. -/
theorem without_mark_equal (M : Fin n → α → ℝ) (F : Values n → ℝ)
    (s : Finset (Fin n)) (i : Fin n) :
    (FinLaw.rows D.p).avg (fun z => (FinLaw.rows D.p).avg (fun w =>
      F (D.smallMix (insert i s) z w + Function.update (markVector M z) i 0))) =
    (FinLaw.rows D.p).avg (fun z => (FinLaw.rows D.p).avg (fun w =>
      F (D.smallMix (s.erase i) z w + Function.update (markVector M z) i 0))) := by
  rw [FinLaw.rows_swap_twins D.p i (fun z w =>
    F (D.smallMix (s.erase i) z w + Function.update (markVector M z) i 0))]
  simp only [D.smallMix_swap, markVector_erase_swap]

set_option maxHeartbeats 1200000 in
theorem decouple_edge (M : Fin n → α → ℝ) (F : Values n → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x y, F x - F y ≤ L * drift x y)
    (s : Finset (Fin n)) (i : Fin n) :
    (FinLaw.rows D.p).avg (fun z => (FinLaw.rows D.p).avg (fun w =>
      F (D.smallMix (insert i s) z w + markVector M z))) -
    (FinLaw.rows D.p).avg (fun z => (FinLaw.rows D.p).avg (fun w =>
      F (D.smallMix (s.erase i) z w + markVector M z))) ≤
      2 * (L * a) * D.visit M i := by
  let P := FinLaw.rows D.p
  let U (z w : Latent n α) (B : Values n) :=
    F (D.smallMix (insert i s) z w + B) - F (D.smallMix (s.erase i) z w + B)
  let B (z : Latent n α) := Function.update (markVector M z) i 0
  have hbound (z w : Latent n α) (A : Values n) :
      -(L * a) ≤ U z w A ∧ U z w A ≤ L * a := by
    have hd := mul_le_mul_of_nonneg_left (D.smallMix_drift s i z w) hL
    have hu := hF (D.smallMix (insert i s) z w + A) (D.smallMix (s.erase i) z w + A)
    have hl := hF (D.smallMix (s.erase i) z w + A) (D.smallMix (insert i s) z w + A)
    rw [drift_add_same] at hu hl
    rw [drift_comm] at hl
    unfold U
    constructor <;> linarith only [hd, hu, hl]
  have hpt (z w : Latent n α) : U z w (markVector M z) ≤
      U z w (B z) + 2 * (L * a) * activeMark (M i (z i)) := by
    by_cases hz : M i (z i) = 0
    · have he : B z = markVector M z := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [B, markVector, hz]
        · simp [B, hj]
      simp [he, activeMark, hz]
    · rw [activeMark, if_neg hz, mul_one]
      linarith only [(hbound z w (markVector M z)).2, (hbound z w (B z)).1]
  have hz : P.avg (fun z => P.avg (fun w => U z w (B z))) = 0 := by
    unfold U B P
    simp only [FinLaw.avg_sub, D.without_mark_equal M F s i, sub_self]
  have he : P.avg (fun z => P.avg (fun w => U z w (markVector M z))) ≤
      P.avg (fun z => P.avg (fun w => U z w (B z) +
        2 * (L * a) * activeMark (M i (z i)))) := by
    exact P.avg_mono fun z => P.avg_mono (hpt z)
  have hc : P.avg (fun z => activeMark (M i (z i))) = D.visit M i :=
    FinLaw.rows_marginal D.p i (fun b => activeMark (M i b))
  simp only [FinLaw.avg_add, FinLaw.avg_const, FinLaw.avg_const_mul, hz, hc, zero_add] at he
  unfold U at he
  simp only [FinLaw.avg_sub] at he
  exact he

/-- The independent latent draws have the original unconditional row
laws. Hence very frequent marks, including deterministic marks, need no
conditional probability construction. -/
theorem decouple (hn : 1 ≤ n) (M : Fin n → α → ℝ) (F : Values n → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x y, F x - F y ≤ L * drift x y) :
    (FinLaw.rows D.p).avg (fun z => F (D.noise z + markVector M z)) ≤
      (FinLaw.rows D.p).avg (fun z => (FinLaw.rows D.p).avg (fun w =>
        F (D.noise w + markVector M z))) + 2 * (L * a) * D.visits M := by
  let P := FinLaw.rows D.p
  let G (s : Finset (Fin n)) := P.avg (fun z => P.avg (fun w =>
    F (D.smallMix s z w + markVector M z)))
  have hdir (s : Finset (Fin n)) :
      (∑ i, (G (insert i s) - G (s.erase i))) ≤ 2 * (L * a) * D.visits M := by
    unfold visits
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => D.decouple_edge M F hL hF s i
  have hcard : 0 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hn
  have h := SwitchCube.comparison hcard G hdir
  have he (z w : Latent n α) : FinLaw.refresh Finset.univ w z = z := by
    funext j
    simp [FinLaw.refresh]
  simpa only [G, smallMix, he, FinLaw.refresh_empty, FinLaw.avg_const, P] using h

theorem decouple_reverse (hn : 1 ≤ n) (M : Fin n → α → ℝ) (F : Values n → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x y, F x - F y ≤ L * drift x y) :
    (FinLaw.rows D.p).avg (fun z => (FinLaw.rows D.p).avg (fun w =>
      F (D.noise w + markVector M z))) ≤
      (FinLaw.rows D.p).avg (fun z => F (D.noise z + markVector M z)) +
        2 * (L * a) * D.visits M := by
  have hneg (x y : Values n) : -F x - -F y ≤ L * drift x y := by
    have h := hF y x
    rw [drift_comm] at h
    linarith only [h]
  have h := D.decouple hn M (fun x => -F x) hL hneg
  simp only [FinLaw.avg_neg] at h
  linarith only [h]

/-! The moving mark process. A mark belonging to an ungrouped good stays
at its original index. For grouped goods we compare independent placement
with the original identities by switching the placement rule one row at
a time. The other marks are left in a common background. -/

def movable (M : Fin n → α → ℝ) (i : Fin n) (b : α) : ℝ :=
  if i ∈ D.regular then activeMark (M i b) else 0

def moveProb (M : Fin n → α → ℝ) (i : Fin n) : ℝ := (D.p i).avg (D.movable M i)

theorem movable_nonneg (M : Fin n → α → ℝ) (i : Fin n) (b : α) :
    0 ≤ D.movable M i b := by
  unfold movable
  split
  · exact activeMark_nonneg _
  · exact le_rfl

theorem moveProb_nonneg (M : Fin n → α → ℝ) (i : Fin n) : 0 ≤ D.moveProb M i :=
  (D.p i).avg_nonneg (D.movable_nonneg M i)

theorem moveProb_le_visit (M : Fin n → α → ℝ) (i : Fin n) :
    D.moveProb M i ≤ D.visit M i := by
  apply FinLaw.avg_mono
  intro b
  unfold movable
  split
  · exact le_rfl
  · exact activeMark_nonneg _

def markMass (M : Fin n → α → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (D.p i).avg (fun b => if M i b = t then 1 else 0)

theorem markMass_nonneg (M : Fin n → α → ℝ) (i : Fin n) (t : ℝ) :
    0 ≤ D.markMass M i t := by
  apply FinLaw.avg_nonneg
  intro b
  split
  · exact zero_le_one
  · exact le_rfl

/-- Expand a row test over the finite set of possible nonzero mark
values. The zero value need not occur in the indexing set. -/
theorem avg_by_mark (M : Fin n → α → ℝ) (T : Finset ℝ)
    (hT : ∀ i b, M i b ≠ 0 → M i b ∈ T) (i : Fin n)
    (G : ℝ → ℝ) (hG : G 0 = 0) :
    (D.p i).avg (fun b => G (M i b)) = ∑ t ∈ T, D.markMass M i t * G t := by
  classical
  let H (t : ℝ) (b : α) := (if M i b = t then (1 : ℝ) else 0) * G t
  have he (b : α) : G (M i b) = ∑ t ∈ T, H t b := by
    by_cases hb : M i b ∈ T
    · rw [Finset.sum_eq_single_of_mem (M i b) hb]
      · simp [H]
      · intro t _ ht
        simp [H, Ne.symm ht]
    · have hz : M i b = 0 := by
        by_contra h
        exact hb (hT i b h)
      have hs : (∑ t ∈ T, H t b) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hne : M i b ≠ t := by
          intro h
          exact hb (h.symm ▸ ht)
        simp [H, hne]
      rw [hs, hz, hG]
  calc
    _ = (D.p i).avg (fun b => ∑ t ∈ T, H t b) := (D.p i).avg_congr he
    _ = ∑ t ∈ T, (D.p i).avg (H t) := FinLaw.avg_finset_sum _ T H
    _ = _ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      exact FinLaw.avg_mul_const _ (fun b => if M i b = t then 1 else 0) (G t)

def rowAvg (i : Fin n) (F : Fin n → α → ℝ) : ℝ :=
  (D.loc i).avg (fun j => (D.p i).avg (F j))

theorem rowAvg_add (i : Fin n) (F G : Fin n → α → ℝ) :
    D.rowAvg i (fun j b => F j b + G j b) = D.rowAvg i F + D.rowAvg i G := by
  simp only [rowAvg, FinLaw.avg_add]

theorem rowAvg_mono (i : Fin n) {F G : Fin n → α → ℝ}
    (h : ∀ j, (D.loc i).mass j ≠ 0 → ∀ b, F j b ≤ G j b) :
    D.rowAvg i F ≤ D.rowAvg i G := by
  exact (D.loc i).avg_mono_support fun j hj => (D.p i).avg_mono (h j hj)

theorem joint_redraw (i : Fin n) (F : Placement n → Latent n α → ℝ) :
    D.joint F = D.joint (fun σ z => D.rowAvg i (fun j b =>
      F (Function.update σ i j) (Function.update z i b))) := by
  let P := FinLaw.rows D.p
  let L := FinLaw.rows D.loc
  calc
    _ = L.avg (fun σ => (D.loc i).avg (fun j =>
        P.avg (F (Function.update σ i j)))) :=
      FinLaw.rows_redraw D.loc i (fun σ => P.avg (F σ))
    _ = _ := by
      refine L.avg_congr fun σ => ?_
      unfold rowAvg
      rw [FinLaw.avg_comm P (D.loc i) (fun z j => (D.p i).avg (fun b =>
        F (Function.update σ i j) (Function.update z i b)))]
      exact (D.loc i).avg_congr fun j =>
        FinLaw.rows_redraw D.p i (F (Function.update σ i j))

def displacement (M : Fin n → α → ℝ) (F : Values n → ℝ)
    (v : Values n) (i : Fin n) : ℝ :=
  D.rowAvg i (fun j b => F (addMark v i (M i b)) - F (addMark v j (M i b)))

/-- The first-order change in a bounded test can be evaluated separately
at every mark size. -/
theorem displacement_formula (M : Fin n → α → ℝ) (T : Finset ℝ)
    (hT : ∀ i b, M i b ≠ 0 → M i b ∈ T) (F : Values n → ℝ)
    (v : Values n) (i : Fin n) :
    D.displacement M F v i = ∑ t ∈ T, D.markMass M i t *
      (F (addMark v i t) - (D.loc i).avg (fun j => F (addMark v j t))) := by
  let G (t : ℝ) := F (addMark v i t) - (D.loc i).avg (fun j => F (addMark v j t))
  have hG : G 0 = 0 := by simp [G]
  calc
    _ = (D.p i).avg (fun b => (D.loc i).avg (fun j =>
        F (addMark v i (M i b)) - F (addMark v j (M i b)))) :=
      FinLaw.avg_comm (D.loc i) (D.p i) (fun j b =>
        F (addMark v i (M i b)) - F (addMark v j (M i b)))
    _ = (D.p i).avg (fun b => G (M i b)) := by
      simp only [G, FinLaw.avg_sub, FinLaw.avg_const]
    _ = _ := D.avg_by_mark M T hT i G hG

/-- A lower approximation to each mark intensity that is stationary for
the placement kernel. The discarded mass is counted in ζ. No invariance
of higher-order mark configurations is assumed. -/
structure Routing (M : Fin n → α → ℝ) (ζ θ N : ℝ) : Prop where
  fixed : ∀ i, i ∉ D.regular → ∀ j, (D.loc i).mass j ≠ 0 → j = i
  rare : ∀ i, D.moveProb M i ≤ θ
  frequency : D.visits M ≤ N
  stationary : ∃ (T : Finset ℝ) (r : Fin n → ℝ → ℝ),
    (∀ i b, M i b ≠ 0 → M i b ∈ T) ∧
    (∀ i, ∀ t ∈ T, 0 ≤ r i t ∧ r i t ≤ D.markMass M i t) ∧
    (∀ j, ∀ t ∈ T, (∑ i, r i t * (D.loc i).mass j) = r j t) ∧
    (∑ i, ∑ t ∈ T, (D.markMass M i t - r i t)) ≤ ζ

theorem displacement_sum_le {M : Fin n → α → ℝ} {ζ θ N R : ℝ}
    (hr : D.Routing M ζ θ N) (hR : 0 ≤ R)
    (F : Values n → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ R) (v : Values n) :
    (∑ i, D.displacement M F v i) ≤ R * ζ := by
  obtain ⟨T, r, hT, hlower, hstat, herr⟩ := hr.stationary
  let G (t : ℝ) (j : Fin n) := F (addMark v j t)
  let A (i : Fin n) (t : ℝ) := G t i - (D.loc i).avg (G t)
  have hA (i : Fin n) (t : ℝ) : A i t ≤ R := by
    have hn : 0 ≤ (D.loc i).avg (G t) := (D.loc i).avg_nonneg fun _ => (hF _).1
    exact (sub_le_self _ hn).trans (hF _).2
  have hcancel : (∑ i, ∑ t ∈ T, r i t * A i t) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t ht => ?_
    exact FinLaw.stationary_sum D.loc (fun i => r i t) (G t)
      (fun j => hstat j t ht)
  have hpt (i : Fin n) (t : ℝ) (ht : t ∈ T) :
      D.markMass M i t * A i t ≤ r i t * A i t + R * (D.markMass M i t - r i t) := by
    have h := mul_le_mul_of_nonneg_right (hA i t)
      (sub_nonneg.mpr (hlower i t ht).2)
    linarith only [h]
  calc
    _ = ∑ i, ∑ t ∈ T, D.markMass M i t * A i t :=
      Finset.sum_congr rfl fun i _ => D.displacement_formula M T hT F v i
    _ ≤ ∑ i, ∑ t ∈ T, (r i t * A i t + R * (D.markMass M i t - r i t)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t ht => hpt i t ht
    _ = (∑ i, ∑ t ∈ T, r i t * A i t) +
        R * (∑ i, ∑ t ∈ T, (D.markMass M i t - r i t)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      rw [hcancel, zero_add]
      exact mul_le_mul_of_nonneg_left herr hR

/-- The quadratic cost of a row replacement is bounded by the largest
moving probability times the expected number of marks. -/
theorem collision_sum_le {M : Fin n → α → ℝ} {ζ θ N R : ℝ}
    (hr : D.Routing M ζ θ N) (hR : 0 ≤ R) (hθ : 0 ≤ θ) :
    (∑ i, 2 * R * D.moveProb M i * D.moveProb M i) ≤ 2 * R * θ * N := by
  have h2 : 0 ≤ 2 * R := mul_nonneg zero_le_two hR
  calc
    _ ≤ ∑ i, 2 * R * θ * D.visit M i := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hr.rare i) h2)
        (D.moveProb_le_visit M i) (D.moveProb_nonneg M i) (mul_nonneg h2 hθ)
    _ = 2 * R * θ * D.visits M := by rw [visits, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hr.frequency (mul_nonneg h2 hθ)

end MarkModel

/-! The intermediate placement rule keeps the original identity for rows
in s and samples a fresh location for rows outside s. -/

section RoutingStates

variable {α : Type}

def routeState (v : Values n) (M : Fin n → α → ℝ) (s : Finset (Fin n))
    (σ : Fin n → Fin n) (z : Fin n → α) : Values n :=
  placeAll v Finset.univ (markVector M z) (FinLaw.refresh s σ id)

def routeRest (v : Values n) (M : Fin n → α → ℝ) (s : Finset (Fin n))
    (σ : Fin n → Fin n) (z : Fin n → α) (i : Fin n) : Values n :=
  placeAll v (Finset.univ.erase i) (markVector M z) (FinLaw.refresh s σ id)

theorem route_split (v : Values n) (M : Fin n → α → ℝ)
    (s : Finset (Fin n)) (σ : Fin n → Fin n) (z : Fin n → α) (i : Fin n)
    (s' : Finset (Fin n)) (σ' : Fin n → Fin n) (z' : Fin n → α)
    (hs : ∀ j, j ≠ i → (j ∈ s' ↔ j ∈ s))
    (hσ : ∀ j, j ≠ i → σ' j = σ j) (hz : ∀ j, j ≠ i → z' j = z j) :
    routeState v M s' σ' z' = addMark (routeRest v M s σ z i)
      (FinLaw.refresh s' σ' id i) (M i (z' i)) := by
  funext k
  have he : (∑ j ∈ Finset.univ.erase i,
      if k = FinLaw.refresh s' σ' id j then markVector M z' j else 0) =
      ∑ j ∈ Finset.univ.erase i,
        if k = FinLaw.refresh s σ id j then markVector M z j else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji := (Finset.mem_erase.mp hj).1
    have eloc : FinLaw.refresh s' σ' id j = FinLaw.refresh s σ id j := by
      by_cases h : j ∈ s
      · simp [FinLaw.refresh, h, (hs j hji).mpr h]
      · simp [FinLaw.refresh, h, mt (hs j hji).mp h, hσ j hji]
    have emark : markVector M z' j = markVector M z j := congrArg (M j) (hz j hji)
    rw [eloc, emark]
  unfold routeState routeRest placeAll addMark
  rw [← Finset.add_sum_erase Finset.univ
    (fun j => if k = FinLaw.refresh s' σ' id j then markVector M z' j else 0)
    (Finset.mem_univ i), he]
  change v k + ((if k = FinLaw.refresh s' σ' id i then M i (z' i) else 0) + _) = _
  ring

theorem routeRest_eq_of_zero (v : Values n) (M : Fin n → α → ℝ)
    (s : Finset (Fin n)) (σ : Fin n → Fin n) (z : Fin n → α) (i : Fin n)
    (hi : M i (z i) = 0) :
    routeRest v M s σ z i = routeState v M s σ z := by
  have h := route_split v M s σ z i s σ z (fun _ _ => Iff.rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hi, addMark_zero] at h
  exact h.symm

theorem route_insert_update (v : Values n) (M : Fin n → α → ℝ)
    (s : Finset (Fin n)) (σ : Fin n → Fin n) (z : Fin n → α) (i j : Fin n) (b : α) :
    routeState v M (insert i s) (Function.update σ i j) (Function.update z i b) =
      addMark (routeRest v M s σ z i) i (M i b) := by
  have h := route_split v M s σ z i (insert i s) (Function.update σ i j)
    (Function.update z i b) (fun k hk => by simp [hk])
    (fun k hk => Function.update_of_ne hk _ _)
    (fun k hk => Function.update_of_ne hk _ _)
  simpa [FinLaw.refresh] using h

theorem route_erase_update (v : Values n) (M : Fin n → α → ℝ)
    (s : Finset (Fin n)) (σ : Fin n → Fin n) (z : Fin n → α) (i j : Fin n) (b : α) :
    routeState v M (s.erase i) (Function.update σ i j) (Function.update z i b) =
      addMark (routeRest v M s σ z i) j (M i b) := by
  have h := route_split v M s σ z i (s.erase i) (Function.update σ i j)
    (Function.update z i b) (fun k hk => by simp [hk])
    (fun k hk => Function.update_of_ne hk _ _)
    (fun k hk => Function.update_of_ne hk _ _)
  simpa [FinLaw.refresh] using h

theorem routeState_univ (v : Values n) (M : Fin n → α → ℝ)
    (σ : Fin n → Fin n) (z : Fin n → α) :
    routeState v M Finset.univ σ z = v + markVector M z := by
  have he : FinLaw.refresh Finset.univ σ id = id := by
    funext j
    simp [FinLaw.refresh]
  unfold routeState
  rw [he, placeAll_identity]

theorem routeState_empty (v : Values n) (M : Fin n → α → ℝ)
    (σ : Fin n → Fin n) (z : Fin n → α) :
    routeState v M ∅ σ z = placeAll v Finset.univ (markVector M z) σ := by
  rw [routeState, FinLaw.refresh_empty]

end RoutingStates

namespace MarkModel

variable {α : Type} [Fintype α] {a κ : ℝ} (D : MarkModel n α a κ)
  {M : Fin n → α → ℝ} {ζ θ N R : ℝ}

/-- The two backgrounds agree unless the old row contains a mark. The
increment vanishes unless the fresh row contains a mark. Consequently
the discrepancy is charged only on a pair of active draws of this row. -/
theorem route_increment_le (hr : D.Routing M ζ θ N)
    (hR : 0 ≤ R) (F : Values n → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ R)
    (i j : Fin n) (hj : (D.loc i).mass j ≠ 0) (b c : α)
    (x y : Values n) (hxy : M i c = 0 → x = y) :
    F (addMark x i (M i b)) - F (addMark x j (M i b)) ≤
      (F (addMark y i (M i b)) - F (addMark y j (M i b))) +
        2 * R * D.movable M i c * D.movable M i b := by
  have hn : 0 ≤ 2 * R * D.movable M i c * D.movable M i b :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hR) (D.movable_nonneg M i c))
      (D.movable_nonneg M i b)
  by_cases hji : j = i
  · subst j
    simpa only [sub_self, zero_add] using hn
  have hi : i ∈ D.regular := by
    by_contra h
    exact hji (hr.fixed i h j hj)
  by_cases hb : M i b = 0
  · simp [hb, movable, activeMark]
  by_cases hc : M i c = 0
  · rw [hxy hc]
    exact le_add_of_nonneg_right hn
  simp only [movable, if_pos hi, activeMark, if_neg hc, if_neg hb, mul_one]
  linarith only [(hF (addMark x i (M i b))).2, (hF (addMark x j (M i b))).1,
    (hF (addMark y i (M i b))).1, (hF (addMark y j (M i b))).2]

theorem route_row_le (hr : D.Routing M ζ θ N) (hR : 0 ≤ R)
    (F : Values n → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ R)
    (v : Values n) (s : Finset (Fin n)) (σ : Placement n) (z : Latent n α)
    (i : Fin n) :
    D.rowAvg i (fun j b =>
      F (routeState v M (insert i s) (Function.update σ i j) (Function.update z i b)) -
      F (routeState v M (s.erase i) (Function.update σ i j) (Function.update z i b))) ≤
      D.displacement M F (routeState v M s σ z) i +
      2 * R * D.movable M i (z i) * D.moveProb M i := by
  let G (j : Fin n) (b : α) :=
    F (addMark (routeState v M s σ z) i (M i b)) -
      F (addMark (routeState v M s σ z) j (M i b))
  let H (_j : Fin n) (b : α) := 2 * R * D.movable M i (z i) * D.movable M i b
  have he : D.rowAvg i H = 2 * R * D.movable M i (z i) * D.moveProb M i := by
    simp only [rowAvg, H, FinLaw.avg_const_mul, FinLaw.avg_const, moveProb]
  calc
    _ ≤ D.rowAvg i (fun j b => G j b + H j b) := by
      refine D.rowAvg_mono i fun j hj b => ?_
      rw [route_insert_update, route_erase_update]
      exact D.route_increment_le hr hR F hF i j hj b (z i)
        (routeRest v M s σ z i) (routeState v M s σ z)
        (routeRest_eq_of_zero v M s σ z i)
    _ = _ := by rw [D.rowAvg_add, he]; rfl

set_option maxHeartbeats 1600000 in
theorem route_edge_le (hr : D.Routing M ζ θ N) (hR : 0 ≤ R)
    (F : Values n → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ R)
    (v : Values n) (s : Finset (Fin n)) (i : Fin n) :
    D.joint (fun σ z => F (routeState v M (insert i s) σ z)) -
      D.joint (fun σ z => F (routeState v M (s.erase i) σ z)) ≤
    D.joint (fun σ z => D.displacement M F (routeState v M s σ z) i) +
      2 * R * D.moveProb M i * D.moveProb M i := by
  let G (σ : Placement n) (z : Latent n α) :=
    F (routeState v M (insert i s) σ z) - F (routeState v M (s.erase i) σ z)
  let H (σ : Placement n) (z : Latent n α) :=
    D.displacement M F (routeState v M s σ z) i
  let C (_σ : Placement n) (z : Latent n α) :=
    2 * R * D.movable M i (z i) * D.moveProb M i
  have hc : D.joint C = 2 * R * D.moveProb M i * D.moveProb M i := by
    have hm : (FinLaw.rows D.p).avg (fun z => D.movable M i (z i)) = D.moveProb M i :=
      FinLaw.rows_marginal D.p i (D.movable M i)
    unfold joint C
    rw [FinLaw.avg_const, FinLaw.avg_mul_const, FinLaw.avg_const_mul, hm]
  rw [← D.joint_sub]
  change D.joint G ≤ D.joint H + _
  rw [D.joint_redraw i G, ← hc, ← D.joint_add]
  exact D.joint_mono fun σ z => D.route_row_le hr hR F hF v s σ z i

/-- Replace the identities of all marks in a single bounded test. The
error depends on the missing stationary mass and the row rarity bound.
The test may depend on which specific good receives every mark. -/
theorem reroute (hn : 1 ≤ n) (hr : D.Routing M ζ θ N)
    (hR : 0 ≤ R) (hθ : 0 ≤ θ) (F : Values n → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ R) (v : Values n) :
    (FinLaw.rows D.p).avg (fun z => F (v + markVector M z)) ≤
      D.joint (fun σ z => F (placeAll v Finset.univ (markVector M z) σ)) +
        (R * ζ + 2 * R * θ * N) := by
  let G (s : Finset (Fin n)) := D.joint (fun σ z => F (routeState v M s σ z))
  have hd (s : Finset (Fin n)) :
      (∑ i, (G (insert i s) - G (s.erase i))) ≤ R * ζ + 2 * R * θ * N := by
    let B (i : Fin n) (σ : Placement n) (z : Latent n α) :=
      D.displacement M F (routeState v M s σ z) i
    have hb : (∑ i, D.joint (B i)) ≤ R * ζ := by
      rw [← D.joint_sum B]
      exact D.joint_le_const fun σ z =>
        D.displacement_sum_le hr hR F hF (routeState v M s σ z)
    calc
      _ ≤ ∑ i, (D.joint (B i) + 2 * R * D.moveProb M i * D.moveProb M i) :=
        Finset.sum_le_sum fun i _ => D.route_edge_le hr hR F hF v s i
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add hb (D.collision_sum_le hr hR hθ)
  have hcard : 0 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hn
  have h := SwitchCube.comparison hcard G hd
  have hu : G Finset.univ = (FinLaw.rows D.p).avg (fun z => F (v + markVector M z)) := by
    simp only [G, joint, routeState_univ, FinLaw.avg_const]
  have he : G ∅ = D.joint (fun σ z => F (placeAll v Finset.univ (markVector M z) σ)) := by
    simp only [G, routeState_empty]
  rw [hu, he] at h
  exact h

/-- Exchange the order of the placement sample and the two independent
copies of the product table. -/
theorem joint_exchange (F : Placement n → Latent n α → Latent n α → ℝ) :
    (FinLaw.rows D.p).avg (fun w => D.joint (fun σ z => F σ z w)) =
      (FinLaw.rows D.p).avg (fun z => D.joint (fun σ w => F σ z w)) := by
  let P := FinLaw.rows D.p
  let L := FinLaw.rows D.loc
  calc
    _ = L.avg (fun σ => P.avg (fun w => P.avg (fun z => F σ z w))) :=
      FinLaw.avg_comm P L (fun w σ => P.avg (fun z => F σ z w))
    _ = L.avg (fun σ => P.avg (fun z => P.avg (fun w => F σ z w))) := by
      exact L.avg_congr fun σ => FinLaw.avg_comm P P (fun w z => F σ z w)
    _ = _ := FinLaw.avg_comm L P (fun σ z => P.avg (fun w => F σ z w))

/-- The independent-placement auxiliary model approximates the original
coupled finite table for bounded Lipschitz tests. The latent small-value
law is unconditional. Both approximation errors are dimension-free. -/
theorem auxiliary_test_bound (hn : 1 ≤ n) (hr : D.Routing M ζ θ N)
    (hR : 0 ≤ R) (hθ : 0 ≤ θ) {L : ℝ} (hL : 0 ≤ L)
    (F : Values n → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ R)
    (hlip : ∀ x y, F x - F y ≤ L * drift x y) :
    (FinLaw.rows D.p).avg (fun z => F (D.noise z + markVector M z)) ≤
      (FinLaw.rows D.p).avg (fun z => D.joint (fun σ w =>
        F (D.state (markVector M z) σ w))) +
        (R * ζ + 2 * R * θ * N) + 2 * (L * a) * N := by
  let P := FinLaw.rows D.p
  let U (w z : Latent n α) := F (D.noise w + markVector M z)
  let V (σ : Placement n) (z w : Latent n α) := F (D.state (markVector M z) σ w)
  let E := R * ζ + 2 * R * θ * N
  have hstep (w : Latent n α) :
      P.avg (U w) ≤ D.joint (fun σ z => V σ z w) + E :=
    D.reroute hn hr hR hθ F hF (D.noise w)
  have hmid : P.avg (fun z => P.avg (fun w => U w z)) ≤
      P.avg (fun z => D.joint (fun σ w => V σ z w)) + E := by
    rw [← FinLaw.avg_comm P P U]
    refine (P.avg_mono hstep).trans ?_
    rw [FinLaw.avg_add, FinLaw.avg_const]
    exact (add_le_add (D.joint_exchange V).le le_rfl)
  have herr := mul_le_mul_of_nonneg_left hr.frequency
    (mul_nonneg zero_le_two (mul_nonneg hL D.a_nonneg))
  exact (D.decouple hn M F hL hlip).trans (add_le_add hmid herr)

end MarkModel

/-! Bounded Lipschitz payment tests from the difference of maximum
utilities before and after a discount. This avoids any continuity
assumption on the maximizing allocation or the payment itself. -/

def paymentTest (γ : ℝ) (f g : Values n → Offer n) (v : Values n) : ℝ :=
  (chosenUtility g v - chosenUtility f v) / γ

theorem paymentTest_bounds {M : Set (Offer n)} (hM : IsMenu M)
    {f g : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    {γ R : ℝ} (hγ : 0 < γ) (hg : ∀ v, Best (discount γ '' M) v (g v))
    (hp : ∀ b ∈ M, b.2 ≤ R) (v : Values n) :
    (f v).2 ≤ paymentTest γ f g v ∧
      paymentTest γ f g v ≤ R ∧ paymentTest γ f g v ≤ (g v).2 + γ * R := by
  have h₁ := (hg v).optimal (discount γ (f v)) ⟨f v, (hf v).mem, rfl⟩
  rw [utility_discount] at h₁
  obtain ⟨b, hb, he⟩ := (hg v).mem
  have h₂ := (hf v).optimal b hb
  have hu : utility v (g v) = utility v b + γ * b.2 := by
    rw [← he, utility_discount]
  have hlow : (f v).2 ≤ paymentTest γ f g v := by
    apply (le_div_iff₀ hγ).mpr
    unfold chosenUtility
    linarith only [h₁]
  have hhigh : paymentTest γ f g v ≤ b.2 := by
    apply (div_le_iff₀ hγ).mpr
    unfold chosenUtility
    linarith only [h₂, hu]
  have hp' : (g v).2 = (1 - γ) * b.2 := by rw [← he]; rfl
  refine ⟨hlow, hhigh.trans (hp b hb), ?_⟩
  rw [hp']
  linarith only [hhigh, mul_le_mul_of_nonneg_left (hp b hb) hγ.le]

theorem paymentTest_lipschitz {M : Set (Offer n)} (hM : IsMenu M)
    {f g : Values n → Offer n} (hf : ∀ v, Best M v (f v))
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hg : ∀ v, Best (discount γ '' M) v (g v)) (x y : Values n) :
    paymentTest γ f g x - paymentTest γ f g y ≤ (2 / γ) * drift x y := by
  have hx := chosenUtility_shift (hM.discount_image hγ1) hg x y
  have hy := chosenUtility_shift hM hf y x
  rw [drift_comm] at hy
  unfold paymentTest
  rw [← sub_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hx, hy]) hγ.le

/-- A finite discount with a globally defined maximizing selector and a
payment test controlling both the original and discounted payments. -/
theorem finite_payment_test {S : Finset (Offer n)}
    (hS : IsMenu (↑S : Set (Offer n))) {γ R : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hp : ∀ b ∈ S, b.2 ≤ R) :
    ∃ (T : Finset (Offer n)) (g : Values n → Offer n) (F : Values n → ℝ),
      IsMenu (↑T : Set (Offer n)) ∧ T.card ≤ S.card ∧ (∀ b ∈ T, b.2 ≤ R) ∧
      (∀ v, Best (↑T) v (g v)) ∧ (∀ v, 0 ≤ F v ∧ F v ≤ R) ∧
      (∀ x y, F x - F y ≤ 2 / γ * drift x y) ∧
      (∀ v, ∀ b, Best (↑S) v b → b.2 ≤ F v) ∧
      (∀ v, F v ≤ (g v).2 + γ * R) := by
  classical
  let T := S.image (discount γ)
  have he : (↑T : Set (Offer n)) = discount γ '' (↑S : Set (Offer n)) := by
    ext b
    simp [T]
  have hT : IsMenu (↑T : Set (Offer n)) := by
    rw [he]
    exact hS.discount_image hγ1
  obtain ⟨f, _, hf⟩ := finite_measurable_best S ⟨0, hS.outside⟩
  obtain ⟨g, _, hg⟩ := finite_measurable_best T ⟨0, hT.outside⟩
  have hg' : ∀ v, Best (discount γ '' (↑S : Set (Offer n))) v (g v) := by
    rw [← he]
    exact hg
  have hb := paymentTest_bounds hS hf hγ hg' hp
  refine ⟨T, g, paymentTest γ f g, hT, Finset.card_image_le, ?_, hg, ?_,
    paymentTest_lipschitz hS hf hγ hγ1 hg', ?_, fun v => (hb v).2.2⟩
  · intro b hb'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb'
    exact (mul_le_of_le_one_left (hS.feasible c hc).1
      (sub_le_self 1 hγ.le)).trans (hp c hc)
  · intro v
    exact ⟨(hS.feasible _ (hf v).mem).1.trans (hb v).1, (hb v).2.1⟩
  · intro v b hbest
    rw [hbest.payment_eq (hf v)]
    exact (hb v).1

end FE171



namespace FE171

variable {n : ℕ}

/-! Counting sparse profiles by successive coordinate updates. The grid
of latent small values does not enter this cardinality bound. -/

theorem sparse_profile_cover (hn : 1 ≤ n) (T : Finset ℝ) (K : ℕ) :
    ∃ H : Finset (Values n), H.card ≤ (T.card + 1) ^ K * n ^ K ∧
      ∀ A : Values n, (markedSet A).card ≤ K →
        (∀ i, A i ≠ 0 → A i ∈ T) → A ∈ H := by
  classical
  induction K with
  | zero =>
    refine ⟨{0}, by simp, ?_⟩
    intro A hc _
    have hz : markedSet A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    apply Finset.mem_singleton.mpr
    funext i
    change A i = 0
    by_contra h
    have hi := (mem_markedSet A i).mpr h
    rw [hz] at hi
    exact Finset.notMem_empty _ hi
  | succ k ih =>
    obtain ⟨H, hcard, hcover⟩ := ih
    let U : Finset (Values n) :=
      (Finset.univ : Finset (Fin n × ↥T × ↥H)).image
        (fun x => Function.update x.2.2.val x.1 x.2.1.val)
    refine ⟨H ∪ U, ?_, ?_⟩
    · have hu : U.card ≤ n * (T.card * H.card) := by
        unfold U
        refine Finset.card_image_le.trans ?_
        simp
      calc
        _ ≤ H.card + U.card := Finset.card_union_le _ _
        _ ≤ n * H.card + n * (T.card * H.card) :=
          add_le_add (le_mul_of_one_le_left (Nat.zero_le _) hn) hu
        _ = (T.card + 1) * n * H.card := by ring
        _ ≤ (T.card + 1) * n * ((T.card + 1) ^ k * n ^ k) :=
          Nat.mul_le_mul_left _ hcard
        _ = _ := by rw [pow_succ, pow_succ]; ring
    · intro A hc hT
      by_cases hk : (markedSet A).card ≤ k
      · exact Finset.mem_union.mpr (Or.inl (hcover A hk hT))
      have hpos : 0 < (markedSet A).card :=
        lt_of_le_of_lt (Nat.zero_le k) (lt_of_not_ge hk)
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      let B := Function.update A i 0
      have he : markedSet B = (markedSet A).erase i := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [B, mem_markedSet]
        · simp [B, mem_markedSet, hj]
      have hb : (markedSet B).card ≤ k := by
        rw [he, Finset.card_erase_of_mem hi]
        exact Nat.sub_le_sub_right hc 1
      have hbt (j : Fin n) (hj : B j ≠ 0) : B j ∈ T := by
        by_cases hji : j = i
        · subst j
          simp [B] at hj
        · have he' : B j = A j := Function.update_of_ne hji _ _
          rw [he'] at hj ⊢
          exact hT j hj
      have hBH := hcover B hb hbt
      let x : Fin n × ↥T × ↥H :=
        (i, ⟨A i, hT i ((mem_markedSet A i).mp hi)⟩, ⟨B, hBH⟩)
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨x, Finset.mem_univ x, ?_⟩))
      change Function.update B i (A i) = A
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [B, hj]

theorem short_profile_cover (hn : 1 ≤ n) (T : Finset ℝ) (K : ℕ) (R : ℝ) :
    ∃ H : Finset (Values n), H.card ≤ (T.card + 1) ^ K * n ^ K ∧
      (∀ A ∈ H, ShortPattern R K A) ∧
      ∀ A : Values n, ShortPattern R K A → (∀ i, A i ≠ 0 → A i ∈ T) → A ∈ H := by
  classical
  obtain ⟨H, hc, hH⟩ := sparse_profile_cover hn T K
  refine ⟨H.filter (ShortPattern R K),
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hc, ?_, ?_⟩
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · exact fun A hA hT => Finset.mem_filter.mpr ⟨hH A hA.count hT, hA⟩

theorem sparse_menu_card {T : Finset ℝ} {K m : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ (T.card + 1) ^ K * n ^ K) :
    m + 1 ≤ ((T.card + 1) ^ K + 1) * n ^ K := by
  rw [add_mul, one_mul]
  exact add_le_add hm (one_le_pow₀ hn)

namespace FinLaw

variable {α : Type} [Fintype α]

/-- A common finite coupling transfers any Lipschitz test in either
orientation. The bound is on expected drift. -/
theorem avg_test_drift (P : FinLaw α) (X Y : α → Values n)
    {e L : ℝ} (he : P.avg (fun z => drift (X z) (Y z)) ≤ e)
    (hL : 0 ≤ L) (F : Values n → ℝ)
    (hlip : ∀ x y, F x - F y ≤ L * drift x y) :
    P.avg (fun z => F (X z)) ≤ P.avg (fun z => F (Y z)) + L * e := by
  have h := P.avg_mono (F := fun z => F (X z) - F (Y z))
    (G := fun z => L * drift (X z) (Y z)) (fun z => hlip (X z) (Y z))
  rw [avg_sub, avg_const_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_left he hL]

end FinLaw

namespace MarkModel

variable {α : Type} [Fintype α] {a κ R δ γ ζ θ N e u : ℝ} {K : ℕ}
  (D : MarkModel n α a κ) {M : Fin n → α → ℝ}

/-- Three experiments, respectively using a coupled small draw, an
independent small draw, and independent placement of the marks. -/
def coupled (M : Fin n → α → ℝ) (z : Latent n α) : Values n :=
  D.noise z + markVector M z

def independentAvg (M : Fin n → α → ℝ) (F : Values n → ℝ) : ℝ :=
  (FinLaw.rows D.p).avg (fun z => (FinLaw.rows D.p).avg
    (fun w => F (D.noise w + markVector M z)))

def placementAvg (M : Fin n → α → ℝ) (F : Values n → ℝ) : ℝ :=
  (FinLaw.rows D.p).avg (fun z => D.joint (fun σ w =>
    F (D.state (markVector M z) σ w)))

theorem placementAvg_mono (M : Fin n → α → ℝ) {F G : Values n → ℝ}
    (h : ∀ v, F v ≤ G v) : D.placementAvg M F ≤ D.placementAvg M G := by
  exact FinLaw.avg_mono _ fun _ => D.joint_mono fun _ _ => h _

theorem placementAvg_add_const (M : Fin n → α → ℝ) (F : Values n → ℝ) (r : ℝ) :
    D.placementAvg M (fun v => F v + r) = D.placementAvg M F + r := by
  simp only [placementAvg, D.joint_add, D.joint_const, FinLaw.avg_add, FinLaw.avg_const]

theorem independentAvg_mono (M : Fin n → α → ℝ) {F G : Values n → ℝ}
    (h : ∀ v, F v ≤ G v) : D.independentAvg M F ≤ D.independentAvg M G := by
  exact FinLaw.avg_mono _ fun _ => FinLaw.avg_mono _ fun _ => h _

theorem expected_mark_count (M : Fin n → α → ℝ) :
    (FinLaw.rows D.p).avg (fun z => ((markedSet (markVector M z)).card : ℝ)) =
      D.visits M := by
  have he (z : Latent n α) : ((markedSet (markVector M z)).card : ℝ) =
      ∑ i, activeMark (M i (z i)) := by
    calc
      _ = ∑ _i ∈ markedSet (markVector M z), (1 : ℝ) := by simp
      _ = _ := by
        rw [markedSet, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : M i (z i) = 0 <;> simp [activeMark, markVector, hi]
  simp only [he]
  rw [FinLaw.avg_sum (FinLaw.rows D.p) (fun i z => activeMark (M i (z i)))]
  exact Finset.sum_congr rfl fun i _ => FinLaw.rows_marginal D.p i
    (fun b => activeMark (M i b))

theorem averageLoss_bounds (hR : 0 ≤ R) (hδ : 0 < δ) (hγ : 0 < γ)
    (hm : D.totalMean ≤ R) (K : ℕ) :
    0 ≤ averageLoss a κ R δ γ R K ∧
      averageLoss a κ R δ γ D.totalMean K ≤ averageLoss a κ R δ γ R K := by
  have hk : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ δ + κ / δ := add_nonneg hδ.le (div_nonneg D.κ_nonneg hδ.le)
  have hs : 0 ≤ markSensitivity a κ R K := add_nonneg D.a_nonneg
    (mul_nonneg hk (mul_nonneg hR D.κ_nonneg))
  have hslot : 0 ≤ slotError (markSensitivity a κ R K) R κ δ :=
    add_nonneg (add_nonneg hs (add_nonneg hs (mul_nonneg hR D.κ_nonneg)))
      (mul_nonneg hR (add_nonneg (add_nonneg hδ.le D.κ_nonneg)
        (div_nonneg D.κ_nonneg hδ.le)))
  have hmark : 0 ≤ markError a κ R δ K := mul_nonneg hk hslot
  constructor
  · exact add_nonneg (mul_nonneg hγ.le hR) (div_nonneg
      (add_nonneg hmark (mul_nonneg zero_le_two
        (add_nonneg (mul_nonneg hk D.a_nonneg) (mul_nonneg hR ht)))) hγ.le)
  · unfold averageLoss
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm ht)) zero_le_two)) hγ.le)

set_option maxHeartbeats 1600000 in
/-- Forward transfer to the independently placed model. The original
selection is required only at the finite table profiles. -/
theorem forward_payment (hn : 1 ≤ n) (hr : D.Routing M ζ θ N)
    (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (X : Latent n α → Values n)
    (he : (FinLaw.rows D.p).avg (fun z => drift (X z) (D.coupled M z)) ≤ e)
    {S : Finset (Offer n)} (hS : IsMenu (↑S : Set (Offer n)))
    (hp : ∀ b ∈ S, b.2 ≤ R) (f : Latent n α → Offer n)
    (hf : ∀ z, Best (↑S) (X z) (f z)) :
    ∃ (V : Finset (Offer n)) (g : Values n → Offer n),
      IsMenu (↑V : Set (Offer n)) ∧ (∀ b ∈ V, b.2 ≤ R) ∧
      (∀ v, Best (↑V) v (g v)) ∧
      (FinLaw.rows D.p).avg (fun z => (f z).2) ≤
        D.placementAvg M (fun v => (g v).2) + γ * R +
          (R * ζ + 2 * R * θ * N) + 2 * (2 / γ * a) * N + 2 / γ * e := by
  obtain ⟨V, g, F, hV, _, hVp, hg, hF, hlip, hlow, hhigh⟩ :=
    finite_payment_test hS hγ hγ1 hp
  refine ⟨V, g, hV, hVp, hg, ?_⟩
  let P := FinLaw.rows D.p
  have hL : 0 ≤ 2 / γ := div_nonneg zero_le_two hγ.le
  have haux : P.avg (fun z => F (D.coupled M z)) ≤
      D.placementAvg M F + (R * ζ + 2 * R * θ * N) + 2 * (2 / γ * a) * N :=
    D.auxiliary_test_bound hn hr hR hθ hL F hF hlip
  have hpay : D.placementAvg M F ≤ D.placementAvg M (fun v => (g v).2) + γ * R := by
    rw [← D.placementAvg_add_const]
    exact D.placementAvg_mono M hhigh
  calc
    _ ≤ P.avg (fun z => F (X z)) := P.avg_mono fun z => hlow _ _ (hf z)
    _ ≤ P.avg (fun z => F (D.coupled M z)) + 2 / γ * e :=
      P.avg_test_drift X (D.coupled M) he hL F hlip
    _ ≤ D.placementAvg M F + (R * ζ + 2 * R * θ * N) +
        2 * (2 / γ * a) * N + 2 / γ * e := add_le_add haux le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add hpay le_rfl) le_rfl) le_rfl

set_option maxHeartbeats 1600000 in
/-- Return from independent small draws to the original finite table.
The mark identities have already been restored by the averaged menu. -/
theorem backward_payment (hn : 1 ≤ n) (hfreq : D.visits M ≤ N)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (X : Latent n α → Values n)
    (he : (FinLaw.rows D.p).avg (fun z => drift (X z) (D.coupled M z)) ≤ e)
    {S : Finset (Offer n)} (hS : IsMenu (↑S : Set (Offer n)))
    (hp : ∀ b ∈ S, b.2 ≤ R) (f : Values n → Offer n)
    (hf : ∀ v, Best (↑S) v (f v)) :
    ∃ (V : Finset (Offer n)) (g : Values n → Offer n),
      IsMenu (↑V : Set (Offer n)) ∧ V.card ≤ S.card ∧ (∀ b ∈ V, b.2 ≤ R) ∧
      (∀ v, Best (↑V) v (g v)) ∧
      D.independentAvg M (fun v => (f v).2) ≤
        (FinLaw.rows D.p).avg (fun z => (g (X z)).2) + γ * R +
          2 / γ * e + 2 * (2 / γ * a) * N := by
  obtain ⟨V, g, F, hV, hc, hVp, hg, _, hlip, hlow, hhigh⟩ :=
    finite_payment_test hS hγ hγ1 hp
  refine ⟨V, g, hV, hc, hVp, hg, ?_⟩
  let P := FinLaw.rows D.p
  have hL : 0 ≤ 2 / γ := div_nonneg zero_le_two hγ.le
  have he' : P.avg (fun z => drift (D.coupled M z) (X z)) ≤ e := by
    have heq : (fun z => drift (D.coupled M z) (X z)) =
        (fun z => drift (X z) (D.coupled M z)) := funext fun _ => drift_comm _ _
    rw [heq]
    exact he
  have hpay : P.avg (fun z => F (X z)) ≤
      P.avg (fun z => (g (X z)).2) + γ * R := by
    have h := P.avg_mono (F := fun z => F (X z))
      (G := fun z => (g (X z)).2 + γ * R) (fun z => hhigh (X z))
    rwa [FinLaw.avg_add, FinLaw.avg_const] at h
  have hdec : D.independentAvg M F ≤
      P.avg (fun z => F (D.coupled M z)) + 2 * (2 / γ * a) * N :=
    (D.decouple_reverse hn M F hL hlip).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hfreq (mul_nonneg zero_le_two
        (mul_nonneg hL D.a_nonneg))))
  calc
    _ ≤ D.independentAvg M F := D.independentAvg_mono M fun v => hlow v _ (hf v)
    _ ≤ P.avg (fun z => F (D.coupled M z)) + 2 * (2 / γ * a) * N := hdec
    _ ≤ P.avg (fun z => F (X z)) + 2 / γ * e + 2 * (2 / γ * a) * N :=
      add_le_add (P.avg_test_drift (D.coupled M) X he' hL F hlip) le_rfl
    _ ≤ _ := add_le_add (add_le_add hpay le_rfl) le_rfl

set_option maxHeartbeats 2200000 in
/-- Averaging on the short profiles loses at most R times the probability
of an omitted profile. The latter is bounded using its number of marks.
The chosen menu is common to all realizations. -/
theorem averaged_truncated (hn : 1 ≤ n) (hR : 0 ≤ R)
    (hδ : 0 < δ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hu : 0 ≤ u) (hK : 1 ≤ (K : ℝ) * u)
    (hmean : D.totalMean ≤ R) (hfreq : D.visits M ≤ N)
    (hM : ∀ i b, 0 ≤ M i b ∧ M i b ≤ R)
    (T : Finset ℝ) (hT : ∀ i b, M i b ≠ 0 → M i b ∈ T)
    {S : Finset (Offer n)} (hS : IsMenu (↑S : Set (Offer n)))
    (hp : ∀ b ∈ S, b.2 ≤ R) (f : Values n → Offer n)
    (hf : ∀ v, Best (↑S) v (f v)) :
    ∃ V : Finset (Offer n), IsMenu (↑V : Set (Offer n)) ∧
      V.card ≤ ((T.card + 1) ^ K + 1) * n ^ K ∧ (∀ b ∈ V, b.2 ≤ R) ∧
      ∀ g : Values n → Offer n, (∀ v, Best (↑V) v (g v)) →
        D.placementAvg M (fun v => (f v).2) ≤
          D.independentAvg M (fun v => (g v).2) +
            averageLoss a κ R δ γ R K + R * u * N := by
  obtain ⟨H, hHcard, hshort, hcover⟩ := short_profile_cover hn T K R
  obtain ⟨V, hV, hcard, hVp, hrev⟩ :=
    D.averagedMenu_revenue hS hf hR hp hδ hγ hγ1 H hshort
  refine ⟨V, hV, hcard.trans (sparse_menu_card hn hHcard), hVp, ?_⟩
  intro g hg
  let P := FinLaw.rows D.p
  let A (z : Latent n α) := markVector M z
  let c (z : Latent n α) := ((markedSet (A z)).card : ℝ)
  let U (z : Latent n α) := (D.meanOffer f (A z)).2
  let Vpay (z : Latent n α) := P.avg (fun w => (g (D.noise w + A z)).2)
  let loss := averageLoss a κ R δ γ R K
  have hloss := D.averageLoss_bounds hR hδ hγ hmean K
  have hc : P.avg c = D.visits M := D.expected_mark_count M
  have hru : 0 ≤ R * u := mul_nonneg hR hu
  have hpt (z : Latent n α) : U z ≤ Vpay z + loss + R * u * c z := by
    have hcn : 0 ≤ c z := Nat.cast_nonneg _
    by_cases hk : (markedSet (A z)).card ≤ K
    · have ha : ShortPattern R K (A z) :=
        ⟨fun i => (hM i (z i)).1, fun i => (hM i (z i)).2, hk⟩
      have ham : A z ∈ H := hcover _ ha (fun i => hT i (z i))
      have hs : U z ≤ Vpay z + loss :=
        (hrev g hg _ ham).trans (add_le_add le_rfl hloss.2)
      exact hs.trans (le_add_of_nonneg_right (mul_nonneg hru hcn))
    · have hkc : (K : ℝ) ≤ c z := Nat.cast_le.mpr (lt_of_not_ge hk).le
      have huc : 1 ≤ u * c z := by
        rw [mul_comm]
        exact hK.trans (mul_le_mul_of_nonneg_right hkc hu)
      have hl : R ≤ R * u * c z := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right hR huc
      have hv : 0 ≤ Vpay z := P.avg_nonneg fun w =>
        (hV.feasible _ (hg (D.noise w + A z)).mem).1
      have hU : U z ≤ R := D.meanOffer_price hf hp (A z)
      exact (hU.trans hl).trans (le_add_of_nonneg_left (add_nonneg hv hloss.1))
  have h := P.avg_mono hpt
  rw [FinLaw.avg_add, FinLaw.avg_add, FinLaw.avg_const, FinLaw.avg_const_mul, hc] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfreq hru))

/-- Explicit aggregate loss in the finite model. Two discounts transfer
between laws and the third discount implements the averaged offers. -/
def compressionLoss (a κ R δ γ ζ θ N e u : ℝ) (K : ℕ) : ℝ :=
  (γ * R + (R * ζ + 2 * R * θ * N) + 2 * (2 / γ * a) * N + 2 / γ * e) +
    (averageLoss a κ R δ γ R K + R * u * N) +
    (γ * R + 2 / γ * e + 2 * (2 / γ * a) * N)

set_option maxHeartbeats 2400000 in
/-- A sufficient finite-table certificate for an actual polynomial-size
menu. The certificate concerns only the distribution and the rounding
parameters. It is independent of the menu being compressed. -/
theorem compress (hn : 1 ≤ n) (hR : 0 ≤ R)
    (hδ : 0 < δ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hθ : 0 ≤ θ)
    (hu : 0 ≤ u) (hK : 1 ≤ (K : ℝ) * u)
    (hr : D.Routing M ζ θ N) (hmean : D.totalMean ≤ R)
    (hM : ∀ i b, 0 ≤ M i b ∧ M i b ≤ R)
    (T : Finset ℝ) (hT : ∀ i b, M i b ≠ 0 → M i b ∈ T)
    (X : Latent n α → Values n)
    (he : (FinLaw.rows D.p).avg (fun z => drift (X z) (D.coupled M z)) ≤ e)
    {η : ℝ} (hloss : compressionLoss a κ R δ γ ζ θ N e u K ≤ η)
    {S : Finset (Offer n)} (hS : IsMenu (↑S : Set (Offer n)))
    (hp : ∀ b ∈ S, b.2 ≤ R) (f : Latent n α → Offer n)
    (hf : ∀ z, Best (↑S) (X z) (f z)) :
    ∃ V : Finset (Offer n), IsMenu (↑V : Set (Offer n)) ∧
      V.card ≤ ((T.card + 1) ^ K + 1) * n ^ K ∧ (∀ b ∈ V, b.2 ≤ R) ∧
      ∀ g : Latent n α → Offer n, (∀ z, Best (↑V) (X z) (g z)) →
        (FinLaw.rows D.p).avg (fun z => (f z).2) ≤
          (FinLaw.rows D.p).avg (fun z => (g z).2) + η := by
  obtain ⟨S₁, f₁, hS₁, hp₁, hf₁, hfirst⟩ :=
    D.forward_payment hn hr hR hθ hγ hγ1 X he hS hp f hf
  obtain ⟨S₂, hS₂, hc₂, hp₂, hmiddle⟩ :=
    D.averaged_truncated hn hR hδ hγ hγ1 hu hK hmean hr.frequency hM T hT
      hS₁ hp₁ f₁ hf₁
  obtain ⟨f₂, _, hf₂⟩ := finite_measurable_best S₂ ⟨0, hS₂.outside⟩
  obtain ⟨V, f₃, hV, hc₃, hp₃, hf₃, hlast⟩ :=
    D.backward_payment hn hr.frequency hγ hγ1 X he hS₂ hp₂ f₂ hf₂
  refine ⟨V, hV, hc₃.trans hc₂, hp₃, ?_⟩
  intro g hg
  have hpay : (FinLaw.rows D.p).avg (fun z => (f₃ (X z)).2) =
      (FinLaw.rows D.p).avg (fun z => (g z).2) :=
    FinLaw.avg_congr _ fun z => (hf₃ (X z)).payment_eq (hg z)
  rw [hpay] at hlast
  have hmid := hmiddle f₂ hf₂
  unfold compressionLoss at hloss
  linarith only [hfirst, hmid, hlast, hloss]

end MarkModel

/-! Separating the remaining finite-table construction from the economic
argument. Parameters can be chosen from a finite list of bands. Only the
coefficient and exponent have to be common to the entire list. -/

structure CompressionPlan (R η : ℝ) where
  a : ℝ
  κ : ℝ
  δ : ℝ
  γ : ℝ
  ζ : ℝ
  θ : ℝ
  N : ℝ
  e : ℝ
  u : ℝ
  K : ℕ
  marks : Finset ℝ
  delta_pos : 0 < δ
  discount_pos : 0 < γ
  discount_le : γ ≤ 1
  rarity_nonneg : 0 ≤ θ
  truncation_nonneg : 0 ≤ u
  truncation : 1 ≤ (K : ℝ) * u
  loss : MarkModel.compressionLoss a κ R δ γ ζ θ N e u K ≤ η

def CompressionPlan.coefficient {R η : ℝ} (B : CompressionPlan R η) : ℕ :=
  (B.marks.card + 1) ^ B.K + 1

variable {α : Type} [Fintype α]

/-- This predicate has no auction or menu quantifiers. It asks for a
finite approximation of the input product table with explicit error and
stationarity bounds. -/
def PreparedTable (R η : ℝ) (C d : ℕ) (p : Fin n → FinLaw α)
    (X : (Fin n → α) → Values n) : Prop :=
  ∃ (B : CompressionPlan R η) (D : MarkModel n α B.a B.κ) (M : Fin n → α → ℝ),
    B.coefficient ≤ C ∧ B.K ≤ d ∧ D.p = p ∧
    D.Routing M B.ζ B.θ B.N ∧ D.totalMean ≤ R ∧
    (∀ i b, 0 ≤ M i b ∧ M i b ≤ R) ∧
    (∀ i b, M i b ≠ 0 → M i b ∈ B.marks) ∧
    (FinLaw.rows D.p).avg (fun z => drift (X z) (D.coupled M z)) ≤ B.e

theorem PreparedTable.compress {R η : ℝ} {C d : ℕ}
    {p : Fin n → FinLaw α} {X : (Fin n → α) → Values n}
    (h : PreparedTable R η C d p X) (hn : 1 ≤ n) (hR : 0 ≤ R)
    {S : Finset (Offer n)} (hS : IsMenu (↑S : Set (Offer n)))
    (hp : ∀ b ∈ S, b.2 ≤ R) (f : (Fin n → α) → Offer n)
    (hf : ∀ z, Best (↑S) (X z) (f z)) :
    ∃ V : Finset (Offer n), IsMenu (↑V : Set (Offer n)) ∧
      V.card ≤ C * n ^ d ∧ (∀ b ∈ V, b.2 ≤ R) ∧
      ∀ g : (Fin n → α) → Offer n, (∀ z, Best (↑V) (X z) (g z)) →
        (FinLaw.rows p).avg (fun z => (f z).2) ≤
          (FinLaw.rows p).avg (fun z => (g z).2) + η := by
  obtain ⟨B, D, M, hC, hd, hrows, hr, hm, hM, hT, he⟩ := h
  obtain ⟨V, hV, hc, hprice, hrev⟩ := D.compress hn hR B.delta_pos B.discount_pos
    B.discount_le B.rarity_nonneg B.truncation_nonneg B.truncation hr hm hM
    B.marks hT X he B.loss hS hp f hf
  refine ⟨V, hV, hc.trans ?_, hprice, ?_⟩
  · exact Nat.mul_le_mul hC (pow_le_pow_right₀ hn hd)
  · intro g hg
    have h' := hrev g hg
    rw [hrows] at h'
    exact h'

/-- Once the distributional preparation is established, there are no
further approximation losses before the finite-product task. -/
theorem finite_products_of_preparation {R η : ℝ} {C d : ℕ} (hR : 0 ≤ R)
    (hprep : ∀ n : ℕ, 1 ≤ n → ∀ s : Finset ℝ,
      (∀ x ∈ s, 0 ≤ x ∧ x ≤ R) → ∀ p : Fin n → FinLaw (↥s),
      (∑ i, (p i).avg (fun b => b.val)) ≤ R →
        PreparedTable R η C d p gridValues) : FiniteProductTask R η C d := by
  intro n hn s hs p hp ht hm S hS hprice f hf
  let P : Fin n → FinLaw (↥s) := fun i => ⟨p i, hp i, ht i⟩
  have hmean : (∑ i, (P i).avg (fun b => b.val)) ≤ R := by
    rw [tableAverage_total_value p hp ht] at hm
    exact hm
  exact (hprep n hn s hs P hmean).compress hn hR hS hprice f hf

/-! Constructing the balanced placement kernel from groups of goods.
The conditional small-value distributions are unnecessary. Every row
uses its original unconditional distribution throughout. -/

variable {β : Type} [DecidableEq β]

def groupMass (g : Fin n → β) (m : Fin n → ℝ) (t : β) : ℝ :=
  ∑ i, if g i = t then m i else 0

structure WeightedGroups (n : ℕ) (α β : Type) [Fintype α] [DecidableEq β]
    (a κ : ℝ) where
  p : Fin n → FinLaw α
  W : Fin n → α → ℝ
  label : Fin n → β
  regular : Finset (Fin n)
  a_nonneg : 0 ≤ a
  κ_nonneg : 0 ≤ κ
  small_nonneg : ∀ i b, 0 ≤ W i b
  small_le : ∀ i b, W i b ≤ a
  outside_zero : ∀ i, i ∉ regular → ∀ b, W i b = 0
  positive : ∀ i ∈ regular, 0 < groupMass label (fun j => (p j).avg (W j)) (label i)
  controlled : ∀ i ∈ regular,
    a ≤ κ * groupMass label (fun j => (p j).avg (W j)) (label i)

namespace WeightedGroups

variable {a κ : ℝ} (G : WeightedGroups n α β a κ)

def mean (i : Fin n) : ℝ := (G.p i).avg (G.W i)

def mass (t : β) : ℝ := groupMass G.label G.mean t

theorem mean_nonneg (i : Fin n) : 0 ≤ G.mean i :=
  (G.p i).avg_nonneg (G.small_nonneg i)

theorem mean_outside {i : Fin n} (hi : i ∉ G.regular) : G.mean i = 0 := by
  unfold mean
  rw [show G.W i = (fun _ => 0) from funext (G.outside_zero i hi)]
  exact FinLaw.avg_const _ _

def weight (i j : Fin n) (b : α) : ℝ :=
  if i ∈ G.regular ∧ j ∈ G.regular ∧ G.label j = G.label i then
    G.W j b / G.mass (G.label i) else 0

theorem weight_nonneg (i j : Fin n) (b : α) : 0 ≤ G.weight i j b := by
  unfold weight
  split
  · rename_i h
    exact div_nonneg (G.small_nonneg j b) (G.positive i h.1).le
  · exact le_rfl

theorem weight_le (i j : Fin n) (b : α) : G.weight i j b ≤ κ := by
  unfold weight
  split
  · rename_i h
    exact (div_le_iff₀ (G.positive i h.1)).mpr
      ((G.small_le j b).trans (G.controlled i h.1))
  · exact G.κ_nonneg

theorem weight_balance (i j : Fin n) (b c : α) :
    G.W i b * G.weight i j c = G.W j c * G.weight j i b := by
  by_cases h : i ∈ G.regular ∧ j ∈ G.regular ∧ G.label j = G.label i
  · have h' : j ∈ G.regular ∧ i ∈ G.regular ∧ G.label i = G.label j :=
      ⟨h.2.1, h.1, h.2.2.symm⟩
    unfold weight
    rw [if_pos h, if_pos h', h.2.2]
    ring
  · have h' : ¬ (j ∈ G.regular ∧ i ∈ G.regular ∧ G.label i = G.label j) :=
      fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩
    unfold weight
    rw [if_neg h, if_neg h', mul_zero, mul_zero]

theorem weight_mean (i : Fin n) (hi : i ∈ G.regular) (j : Fin n) :
    (G.p j).avg (G.weight i j) =
      (if G.label j = G.label i then G.mean j else 0) / G.mass (G.label i) := by
  by_cases hj : j ∈ G.regular
  · by_cases he : G.label j = G.label i
    · have h : G.weight i j = (fun b => G.W j b / G.mass (G.label i)) := by
        funext b
        exact if_pos ⟨hi, hj, he⟩
      rw [h, FinLaw.avg_div_const, if_pos he]
      rfl
    · have h : G.weight i j = (fun _ => 0) := by
        funext b
        simp [weight, he]
      rw [h, FinLaw.avg_const, if_neg he, zero_div]
  · have h : G.weight i j = (fun _ => 0) := by
      funext b
      simp [weight, hj]
    rw [h, FinLaw.avg_const, G.mean_outside hj]
    simp

theorem weight_total (i : Fin n) (hi : i ∈ G.regular) :
    (∑ j, (G.p j).avg (G.weight i j)) = 1 := by
  calc
    _ = ∑ j, (if G.label j = G.label i then G.mean j else 0) /
        G.mass (G.label i) := Finset.sum_congr rfl fun j _ => G.weight_mean i hi j
    _ = G.mass (G.label i) / G.mass (G.label i) := by
      rw [← Finset.sum_div]
      rfl
    _ = _ := div_self (G.positive i hi).ne'

/-- A regular index samples with probabilities proportional to the small
means within its group. Every other index stays fixed. -/
def location (i : Fin n) : FinLaw (Fin n) where
  mass j := if i ∈ G.regular then (G.p j).avg (G.weight i j)
    else if j = i then 1 else 0
  nonneg := by
    intro j
    by_cases hi : i ∈ G.regular
    · rw [if_pos hi]
      exact (G.p j).avg_nonneg (G.weight_nonneg i j)
    · rw [if_neg hi]
      split
      · exact zero_le_one
      · exact le_rfl
  total := by
    by_cases hi : i ∈ G.regular
    · simp only [if_pos hi]
      exact G.weight_total i hi
    · simp [hi]

theorem location_mean (i : Fin n) (hi : i ∈ G.regular) (j : Fin n) :
    (G.location i).mass j = (G.p j).avg (G.weight i j) := by
  simp only [location, if_pos hi]

theorem location_fixed (i : Fin n) (hi : i ∉ G.regular) (j : Fin n)
    (hj : (G.location i).mass j ≠ 0) : j = i := by
  by_contra h
  simp [location, hi, h] at hj

theorem location_zero {i j : Fin n} (hne : i ≠ j)
    (h : ¬ (i ∈ G.regular ∧ j ∈ G.regular ∧ G.label j = G.label i)) :
    (G.location i).mass j = 0 := by
  by_cases hi : i ∈ G.regular
  · rw [G.location_mean i hi]
    have hz : G.weight i j = (fun _ => 0) := by
      funext b
      exact if_neg h
    rw [hz, FinLaw.avg_const]
  · simp [location, hi, hne.symm]

/-- The balanced weights and normalized location laws satisfy all of the
hypotheses used by the averaged-menu incentive comparison. -/
def model : MarkModel n α a κ where
  p := G.p
  W := G.W
  loc := G.location
  q := G.weight
  regular := G.regular
  a_nonneg := G.a_nonneg
  κ_nonneg := G.κ_nonneg
  small_nonneg := G.small_nonneg
  small_le := G.small_le
  weight_nonneg := G.weight_nonneg
  weight_le := G.weight_le
  location_mean := G.location_mean
  outside_zero := G.outside_zero
  balance := G.weight_balance

/-- Any intensity proportional to small means within each regular group
satisfies detailed balance. Intensities on fixed indices are arbitrary. -/
theorem detailed_balance (r : Fin n → ℝ) (u : β → ℝ)
    (hr : ∀ i ∈ G.regular, r i = G.mean i * u (G.label i)) (i j : Fin n) :
    r i * (G.location i).mass j = r j * (G.location j).mass i := by
  by_cases he : i = j
  · subst j
    rfl
  by_cases h : i ∈ G.regular ∧ j ∈ G.regular ∧ G.label j = G.label i
  · rw [hr i h.1, hr j h.2.1, G.location_mean i h.1,
      G.location_mean j h.2.1, G.weight_mean i h.1, G.weight_mean j h.2.1,
      if_pos h.2.2, if_pos h.2.2.symm, h.2.2]
    ring
  · have h' : ¬ (j ∈ G.regular ∧ i ∈ G.regular ∧ G.label i = G.label j) :=
      fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩
    rw [G.location_zero he h, G.location_zero (Ne.symm he) h', mul_zero, mul_zero]

theorem stationary (r : Fin n → ℝ) (u : β → ℝ)
    (hr : ∀ i ∈ G.regular, r i = G.mean i * u (G.label i)) (j : Fin n) :
    (∑ i, r i * (G.location i).mass j) = r j := by
  calc
    _ = ∑ i, r j * (G.location j).mass i :=
      Finset.sum_congr rfl fun i _ => G.detailed_balance r u hr i j
    _ = _ := by rw [← Finset.mul_sum, FinLaw.total, mul_one]

set_option maxHeartbeats 1800000 in
/-- Rounded intensities are sufficient for routing. The per-mark
rounding error is charged according to the mean of the small draw. -/
theorem routing_of_rates (M : Fin n → α → ℝ) (T : Finset ℝ)
    (hT : ∀ i b, M i b ≠ 0 → M i b ∈ T)
    (u : β → ℝ → ℝ) {d ζ θ N : ℝ} (hd : 0 ≤ d) (hθ : 0 ≤ θ)
    (hfreq : G.model.visits M ≤ N)
    (hrare : ∀ i ∈ G.regular, G.model.visit M i ≤ θ)
    (happrox : ∀ i ∈ G.regular, ∀ t ∈ T,
      0 ≤ G.mean i * u (G.label i) t ∧
      G.mean i * u (G.label i) t ≤ G.model.markMass M i t ∧
      G.model.markMass M i t - G.mean i * u (G.label i) t ≤ d * G.mean i)
    (hbudget : (T.card : ℝ) * d * G.model.totalMean ≤ ζ) :
    G.model.Routing M ζ θ N := by
  classical
  let r (i : Fin n) (t : ℝ) := if i ∈ G.regular then G.mean i * u (G.label i) t
    else G.model.markMass M i t
  refine ⟨G.location_fixed, ?_, hfreq, T, r, hT, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ G.regular
    · exact (G.model.moveProb_le_visit M i).trans (hrare i hi)
    · have hi' : i ∉ G.model.regular := hi
      have hz : G.model.movable M i = (fun _ => 0) := by
        funext b
        exact if_neg hi'
      rw [MarkModel.moveProb, hz, FinLaw.avg_const]
      exact hθ
  · intro i t ht
    by_cases hi : i ∈ G.regular
    · rw [show r i t = G.mean i * u (G.label i) t from if_pos hi]
      exact ⟨(happrox i hi t ht).1, (happrox i hi t ht).2.1⟩
    · rw [show r i t = G.model.markMass M i t from if_neg hi]
      exact ⟨G.model.markMass_nonneg M i t, le_rfl⟩
  · intro j t _
    exact G.stationary (fun i => r i t) (fun b => u b t)
      (fun i hi => if_pos hi) j
  · have hpt (i : Fin n) (t : ℝ) (ht : t ∈ T) :
        G.model.markMass M i t - r i t ≤ d * G.mean i := by
      by_cases hi : i ∈ G.regular
      · rw [show r i t = G.mean i * u (G.label i) t from if_pos hi]
        exact (happrox i hi t ht).2.2
      · rw [show r i t = G.model.markMass M i t from if_neg hi, sub_self]
        exact mul_nonneg hd (G.mean_nonneg i)
    calc
      _ ≤ ∑ i, ∑ _t ∈ T, d * G.mean i :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t ht => hpt i t ht
      _ = (T.card : ℝ) * d * G.model.totalMean := by
        change (∑ i, ∑ _t ∈ T, d * G.mean i) = (T.card : ℝ) * d * ∑ i, G.mean i
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_assoc]
      _ ≤ _ := hbudget

end WeightedGroups

/-! Removing all groups of insufficient total mean. The loss depends on
the finite label space and the cutoff, independently of the number of
goods in those groups. -/

section GroupPruning

variable [Fintype β]

theorem groupMass_sum_test (g : Fin n → β) (m : Fin n → ℝ) (F : β → ℝ) :
    (∑ i, m i * F (g i)) = ∑ t, groupMass g m t * F t := by
  calc
    _ = ∑ i, ∑ t, (if g i = t then m i else 0) * F t := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (g i)]
      · simp
      · intro t _ ht
        simp [Ne.symm ht]
      · simp
    _ = ∑ t, ∑ i, (if g i = t then m i else 0) * F t := Finset.sum_comm
    _ = _ := by simp only [groupMass, Finset.sum_mul]

theorem light_groups_loss (g : Fin n → β) (m : Fin n → ℝ)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (∑ i, if ℓ ≤ groupMass g m (g i) then 0 else m i) ≤
      (Fintype.card β : ℝ) * ℓ := by
  let F (t : β) := if ℓ ≤ groupMass g m t then (0 : ℝ) else 1
  calc
    _ = ∑ i, m i * F (g i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : ℓ ≤ groupMass g m (g i) <;> simp [F, hi]
    _ = ∑ t, groupMass g m t * F t := groupMass_sum_test g m F
    _ ≤ ∑ _t : β, ℓ := by
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases ht : ℓ ≤ groupMass g m t
      · simpa [F, ht] using hℓ
      · simpa [F, ht] using (lt_of_not_ge ht).le
    _ = _ := by simp

set_option maxHeartbeats 1800000 in
/-- Construct groups after discarding light labels. The input may already
have some indices set aside. Their small draws must be zero, while their
mark laws remain unchanged. -/
theorem form_weighted_groups (p : Fin n → FinLaw α) (W : Fin n → α → ℝ)
    (g : Fin n → β) (I : Finset (Fin n))
    {a κ ℓ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hsmall : a ≤ κ * ℓ)
    (hnn : ∀ i b, 0 ≤ W i b) (hcap : ∀ i b, W i b ≤ a)
    (hout : ∀ i, i ∉ I → ∀ b, W i b = 0) :
    ∃ G : WeightedGroups n α β a κ, G.p = p ∧ G.label = g ∧ G.regular ⊆ I ∧
      (∀ i ∈ G.regular, G.W i = W i) ∧ (∀ i b, G.W i b ≤ W i b) ∧
      (∑ i, ((p i).avg (W i) - (p i).avg (G.W i))) ≤
        (Fintype.card β : ℝ) * ℓ := by
  classical
  let m (i : Fin n) := (p i).avg (W i)
  let J := I.filter (fun i => ℓ ≤ groupMass g m (g i))
  let V (i : Fin n) (b : α) := if i ∈ J then W i b else 0
  have hkeep (i : Fin n) (hi : i ∈ J) : V i = W i := by
    funext b
    exact if_pos hi
  have hzero (i : Fin n) (hi : i ∉ J) (b : α) : V i b = 0 := if_neg hi
  have hVn (i : Fin n) (b : α) : 0 ≤ V i b := by
    by_cases hi : i ∈ J
    · rw [hkeep i hi]
      exact hnn i b
    · rw [hzero i hi]
  have hVle (i : Fin n) (b : α) : V i b ≤ W i b := by
    by_cases hi : i ∈ J
    · rw [hkeep i hi]
    · rw [hzero i hi]
      exact hnn i b
  have hm (i : Fin n) : (p i).avg (V i) =
      if ℓ ≤ groupMass g m (g i) then m i else 0 := by
    by_cases hi : i ∈ I
    · by_cases ht : ℓ ≤ groupMass g m (g i)
      · have hj : i ∈ J := Finset.mem_filter.mpr ⟨hi, ht⟩
        rw [if_pos ht, hkeep i hj]
      · have hj : i ∉ J := fun h => ht (Finset.mem_filter.mp h).2
        rw [if_neg ht, show V i = (fun _ => 0) from funext (hzero i hj),
          FinLaw.avg_const]
    · have hj : i ∉ J := fun h => hi (Finset.mem_filter.mp h).1
      have hz : m i = 0 := by
        unfold m
        rw [show W i = (fun _ => 0) from funext (hout i hi), FinLaw.avg_const]
      rw [show V i = (fun _ => 0) from funext (hzero i hj), FinLaw.avg_const, hz]
      simp
  have hmass (i : Fin n) (hi : i ∈ J) :
      ℓ ≤ groupMass g (fun j => (p j).avg (V j)) (g i) := by
    have hgood : ℓ ≤ groupMass g m (g i) := (Finset.mem_filter.mp hi).2
    refine hgood.trans (le_of_eq ?_)
    unfold groupMass
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : g j = g i
    · have hkeep' : ℓ ≤ groupMass g m (g j) := by rw [hj]; exact hgood
      rw [ite_eq_left hj, ite_eq_left hj]
      exact ((hm j).trans (ite_eq_left hkeep')).symm
    · rw [if_neg hj, if_neg hj]
  let G : WeightedGroups n α β a κ :=
    { p := p
      W := V
      label := g
      regular := J
      a_nonneg := ha
      κ_nonneg := hκ
      small_nonneg := hVn
      small_le := fun i b => (hVle i b).trans (hcap i b)
      outside_zero := hzero
      positive := fun i hi => hℓ.trans_le (hmass i hi)
      controlled := fun i hi => hsmall.trans (mul_le_mul_of_nonneg_left (hmass i hi) hκ) }
  refine ⟨G, rfl, rfl, Finset.filter_subset _ _, hkeep, hVle, ?_⟩
  change (∑ i, (m i - (p i).avg (V i))) ≤ (Fintype.card β : ℝ) * ℓ
  refine le_trans (le_of_eq ?_) (light_groups_loss g m hℓ.le)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hm i]
  by_cases hi : ℓ ≤ groupMass g m (g i) <;> simp [hi]

end GroupPruning

end FE171



namespace FE171

variable {n : ℕ} {α : Type} [Fintype α]

/-! Finite coding of the mark intensities. A retained good has a strictly
positive small mean m and total mark probability at most m / ρ. Thus each
individual intensity divided by m belongs to the fixed interval [0,1/ρ].
The label space depends on the finite mark grid and the scalar parameters.
It is independent of the number of goods and the small-value grid. -/

def rowFrequency (p : Fin n → FinLaw α) (M : Fin n → α → ℝ) (i : Fin n) : ℝ :=
  (p i).avg (fun z => activeMark (M i z))

def rowAtom (p : Fin n → FinLaw α) (M : Fin n → α → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (p i).avg (fun z => if M i z = t then 1 else 0)

theorem rowFrequency_nonneg (p : Fin n → FinLaw α) (M : Fin n → α → ℝ)
    (i : Fin n) : 0 ≤ rowFrequency p M i :=
  (p i).avg_nonneg fun _ => activeMark_nonneg _

theorem rowAtom_nonneg (p : Fin n → FinLaw α) (M : Fin n → α → ℝ)
    (i : Fin n) (t : ℝ) : 0 ≤ rowAtom p M i t := by
  apply FinLaw.avg_nonneg
  intro z
  split
  · exact zero_le_one
  · exact le_rfl

theorem rowAtom_le_frequency (p : Fin n → FinLaw α) (M : Fin n → α → ℝ)
    (i : Fin n) {t : ℝ} (ht : t ≠ 0) : rowAtom p M i t ≤ rowFrequency p M i := by
  apply FinLaw.avg_mono
  intro z
  by_cases he : M i z = t
  · rw [if_pos he, he, activeMark, if_neg ht]
  · rw [if_neg he]
    exact activeMark_nonneg _

abbrev RateCode (T : Finset ℝ) (ρ d : ℝ) :=
  ↥T → Fin (⌊(1 / ρ) / d⌋₊ + 1)

def rateCodeOf (T : Finset ℝ) (ρ d : ℝ) (r : ℝ → ℝ) (m : ℝ) : RateCode T ρ d :=
  fun t => ⟨min ⌊(r t.val / m) / d⌋₊ ⌊(1 / ρ) / d⌋₊,
    Nat.lt_succ_of_le (min_le_right _ _)⟩

def readRate (T : Finset ℝ) (ρ d : ℝ) (c : RateCode T ρ d) (t : ℝ) : ℝ :=
  if ht : t ∈ T then ((c ⟨t, ht⟩).val : ℝ) * d else 0

theorem readRate_bounds (T : Finset ℝ) {ρ d m : ℝ} (hρ : 0 < ρ)
    (hd : 0 < d) (hm : 0 < m) (r : ℝ → ℝ) (t : ℝ) (ht : t ∈ T)
    (hr : 0 ≤ r t) (hupper : ρ * r t ≤ m) :
    0 ≤ m * readRate T ρ d (rateCodeOf T ρ d r m) t ∧
    m * readRate T ρ d (rateCodeOf T ρ d r m) t ≤ r t ∧
    r t - m * readRate T ρ d (rateCodeOf T ρ d r m) t ≤ d * m := by
  have hratio : r t / m ≤ 1 / ρ := by
    apply (div_le_iff₀ hm).mpr
    rw [div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ hρ).mpr
    rw [mul_comm]
    exact hupper
  have hi : ⌊(r t / m) / d⌋₊ ≤ ⌊(1 / ρ) / d⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right hratio hd.le)
  have he : readRate T ρ d (rateCodeOf T ρ d r m) t = roundDown d (r t / m) := by
    simp only [readRate, dif_pos ht, rateCodeOf, min_eq_left hi, roundDown]
  obtain ⟨h0, h1, h2⟩ := roundDown_bounds hd (div_nonneg hr hm.le)
  have hc : m * (r t / m) = r t := by
    rw [mul_comm, div_mul_cancel₀ _ hm.ne']
  have hle := mul_le_mul_of_nonneg_left h1 hm.le
  have herr := mul_le_mul_of_nonneg_left h2 hm.le
  rw [hc] at hle
  rw [mul_sub, hc] at herr
  rw [he]
  exact ⟨mul_nonneg hm.le h0, hle, by linarith only [herr]⟩

/-! First discard small draws of rows whose frequencies are too large
relative to their small means. Their marks remain available as fixed
single-coordinate marks. -/

set_option maxHeartbeats 1400000 in
theorem prune_ratios (p : Fin n → FinLaw α) (W : Fin n → α → ℝ)
    (v : Fin n → ℝ) {a ρ θ : ℝ} (hρ : 0 < ρ) (haθ : a ≤ θ * ρ)
    (hv : ∀ i, 0 ≤ v i) (hn : ∀ i z, 0 ≤ W i z) (ha : ∀ i z, W i z ≤ a) :
    ∃ (V : Fin n → α → ℝ) (I : Finset (Fin n)),
      (∀ i z, 0 ≤ V i z) ∧ (∀ i z, V i z ≤ W i z) ∧
      (∀ i, i ∉ I → ∀ z, V i z = 0) ∧
      (∀ i ∈ I, 0 < (p i).avg (V i) ∧ ρ * v i ≤ (p i).avg (V i) ∧ v i ≤ θ) ∧
      (∑ i, ((p i).avg (W i) - (p i).avg (V i))) ≤ ρ * (∑ i, v i) := by
  classical
  let m (i : Fin n) := (p i).avg (W i)
  let I := Finset.univ.filter (fun i => 0 < m i ∧ ρ * v i ≤ m i)
  let V (i : Fin n) (z : α) := if i ∈ I then W i z else 0
  have hkeep (i : Fin n) (hi : i ∈ I) : V i = W i := by
    funext z
    exact if_pos hi
  have hzero (i : Fin n) (hi : i ∉ I) : V i = (fun _ => 0) := by
    funext z
    exact if_neg hi
  refine ⟨V, I, ?_, ?_, ?_, ?_, ?_⟩
  · intro i z
    by_cases hi : i ∈ I
    · rw [hkeep i hi]
      exact hn i z
    · rw [hzero i hi]
  · intro i z
    by_cases hi : i ∈ I
    · rw [hkeep i hi]
    · rw [hzero i hi]
      exact hn i z
  · intro i hi z
    rw [hzero i hi]
  · intro i hi
    obtain ⟨hpos, hratio⟩ := (Finset.mem_filter.mp hi).2
    have hma : m i ≤ a := (p i).avg_le_const (ha i)
    have hvθ : v i ≤ θ := by
      have hr : v i * ρ ≤ θ * ρ := by
        rw [mul_comm (v i)]
        exact hratio.trans (hma.trans haθ)
      exact le_of_mul_le_mul_right hr hρ
    rw [hkeep i hi]
    exact ⟨hpos, hratio, hvθ⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [hkeep i hi, sub_self]
      exact mul_nonneg hρ.le (hv i)
    · rw [hzero i hi, FinLaw.avg_const, sub_zero]
      change m i ≤ ρ * v i
      refine le_of_not_gt fun h => ?_
      have hm : 0 < m i := (mul_nonneg hρ.le (hv i)).trans_lt h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm, h.le⟩)

set_option maxHeartbeats 3000000 in
/-- Construct the stationary routing certificate entirely from the
original row laws. There are two sources of lost small mean, pruning by
frequency and pruning by the total mass of a rate label. -/
theorem prepare_groups (p : Fin n → FinLaw α) (W M : Fin n → α → ℝ)
    (T : Finset ℝ) {a κ ρ d ℓ θ ζ N R : ℝ}
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hd : 0 < d) (hℓ : 0 < ℓ)
    (haθ : a ≤ θ * ρ) (haκ : a ≤ κ * ℓ) (hθ : 0 ≤ θ)
    (hWn : ∀ i z, 0 ≤ W i z) (hWa : ∀ i z, W i z ≤ a)
    (hT : ∀ i z, M i z ≠ 0 → M i z ∈ T) (hT0 : ∀ t ∈ T, t ≠ 0)
    (hfreq : (∑ i, rowFrequency p M i) ≤ N)
    (hm : (∑ i, (p i).avg (W i)) ≤ R)
    (hbudget : (T.card : ℝ) * d * R ≤ ζ) :
    ∃ D : MarkModel n α a κ, D.p = p ∧ D.Routing M ζ θ N ∧ D.totalMean ≤ R ∧
      (∀ i z, D.W i z ≤ W i z) ∧
      (∑ i, ((p i).avg (W i) - (p i).avg (D.W i))) ≤
        ρ * N + (Fintype.card (RateCode T ρ d) : ℝ) * ℓ := by
  classical
  let v := rowFrequency p M
  obtain ⟨V, I, hVn, hVle, hVo, hVI, hVloss⟩ :=
    prune_ratios p W v hρ haθ (rowFrequency_nonneg p M) hWn hWa
  let m (i : Fin n) := (p i).avg (V i)
  let r := rowAtom p M
  let g (i : Fin n) := rateCodeOf T ρ d (r i) (m i)
  obtain ⟨G, hGp, hGl, hGI, hkeep, hGle, hGloss⟩ :=
    form_weighted_groups p V g I ha hκ hℓ haκ hVn
      (fun i z => (hVle i z).trans (hWa i z)) hVo
  have hle (i : Fin n) (z : α) : G.W i z ≤ W i z :=
    (hGle i z).trans (hVle i z)
  have hmean : G.model.totalMean ≤ R := by
    change (∑ i, (G.p i).avg (G.W i)) ≤ R
    rw [hGp]
    exact (Finset.sum_le_sum (fun i _ => (p i).avg_mono (hle i))).trans hm
  have hvisit (i : Fin n) : G.model.visit M i = v i := by
    change (G.p i).avg (fun z => activeMark (M i z)) =
      (p i).avg (fun z => activeMark (M i z))
    rw [hGp]
  have hatom (i : Fin n) (t : ℝ) : G.model.markMass M i t = r i t := by
    change (G.p i).avg (fun z => if M i z = t then 1 else 0) =
      (p i).avg (fun z => if M i z = t then 1 else 0)
    rw [hGp]
  have hgm (i : Fin n) (hi : i ∈ G.regular) : G.mean i = m i := by
    unfold WeightedGroups.mean
    rw [hGp, hkeep i hi]
  have hfreq' : G.model.visits M ≤ N := by
    unfold MarkModel.visits
    simp only [hvisit]
    exact hfreq
  have hrare (i : Fin n) (hi : i ∈ G.regular) : G.model.visit M i ≤ θ := by
    rw [hvisit]
    exact (hVI i (hGI hi)).2.2
  have hb : (T.card : ℝ) * d * G.model.totalMean ≤ ζ :=
    (mul_le_mul_of_nonneg_left hmean (mul_nonneg (Nat.cast_nonneg _) hd.le)).trans hbudget
  have hrouting : G.model.Routing M ζ θ N := by
    refine G.routing_of_rates M T hT (readRate T ρ d) hd.le hθ hfreq' hrare ?_ hb
    intro i hi t ht
    obtain ⟨hmpos, hratio, _⟩ := hVI i (hGI hi)
    have hrt : ρ * r i t ≤ m i :=
      (mul_le_mul_of_nonneg_left (rowAtom_le_frequency p M i (hT0 t ht)) hρ.le).trans hratio
    rw [hgm i hi, hGl, hatom]
    exact readRate_bounds T hρ hd hmpos (r i) t ht (rowAtom_nonneg p M i t) hrt
  refine ⟨G.model, hGp, hrouting, hmean, hle, ?_⟩
  change (∑ i, ((p i).avg (W i) - (p i).avg (G.W i))) ≤ _
  calc
    _ = (∑ i, ((p i).avg (W i) - (p i).avg (V i))) +
        (∑ i, ((p i).avg (V i) - (p i).avg (G.W i))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ ≤ _ := add_le_add (hVloss.trans (mul_le_mul_of_nonneg_left hfreq hρ.le)) hGloss

/-! Splitting each row at an erasure band [a,b). The marks start at b
and are rounded down. All values strictly below a are initially retained.
The endpoint convention covers atomic distributions. -/

def smallPart (a x : ℝ) : ℝ := if x < a then x else 0

theorem smallPart_nonneg (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ smallPart a x := by
  unfold smallPart
  split
  · exact hx
  · exact le_rfl

theorem smallPart_le (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : smallPart a x ≤ x := by
  unfold smallPart
  split
  · exact le_rfl
  · exact hx

theorem smallPart_cap {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : smallPart a x ≤ a := by
  unfold smallPart
  split
  · rename_i h
    exact h.le
  · exact ha

theorem smallPart_mono {a b x : ℝ} (hx : 0 ≤ x) (hab : a ≤ b) :
    smallPart a x ≤ smallPart b x := by
  by_cases h : x < a
  · simp only [smallPart, if_pos h, if_pos (h.trans_le hab), le_refl]
  · have he : smallPart a x = 0 := if_neg h
    rw [he]
    exact smallPart_nonneg b hx

def cutMean (p : Fin n → FinLaw α) (x : α → ℝ) (b : ℝ) : ℝ :=
  ∑ i, (p i).avg (fun z => smallPart b (x z))

theorem cutMean_nonneg (p : Fin n → FinLaw α) (x : α → ℝ)
    (hx : ∀ z, 0 ≤ x z) (b : ℝ) : 0 ≤ cutMean p x b := by
  exact Finset.sum_nonneg fun i _ => (p i).avg_nonneg fun z => smallPart_nonneg b (hx z)

theorem cutMean_le (p : Fin n → FinLaw α) (x : α → ℝ)
    (hx : ∀ z, 0 ≤ x z) (b : ℝ) : cutMean p x b ≤ ∑ i, (p i).avg x := by
  exact Finset.sum_le_sum fun i _ => (p i).avg_mono fun z => smallPart_le b (hx z)

def gridMark (b ρ x : ℝ) : ℝ :=
  if b ≤ x then b + roundDown ρ (x - b) else 0

def markGrid (R b ρ : ℝ) : Finset ℝ :=
  (Finset.range (⌊R / ρ⌋₊ + 1)).image (fun k : ℕ => b + (k : ℝ) * ρ)

theorem markGrid_ne_zero {R b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (t : ℝ) (ht : t ∈ markGrid R b ρ) : t ≠ 0 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
  exact (add_pos_of_pos_of_nonneg hb (mul_nonneg (Nat.cast_nonneg _) hρ.le)).ne'

structure GridMarkSpec (R b ρ x : ℝ) : Prop where
  nonneg : 0 ≤ gridMark b ρ x
  upper : gridMark b ρ x ≤ R
  covered : gridMark b ρ x ≠ 0 → gridMark b ρ x ∈ markGrid R b ρ
  frequency : b * activeMark (gridMark b ρ x) ≤ x
  lower : smallPart b x + gridMark b ρ x ≤ x
  error : x ≤ smallPart b x + gridMark b ρ x + ρ * activeMark (gridMark b ρ x)

theorem gridMark_spec {R b ρ x : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (hx : 0 ≤ x) (hxR : x ≤ R) : GridMarkSpec R b ρ x := by
  by_cases h : b ≤ x
  · have he : gridMark b ρ x = b + roundDown ρ (x - b) := if_pos h
    obtain ⟨hn, hl, herr⟩ := roundDown_bounds hρ (sub_nonneg.mpr h)
    have hpos : 0 < gridMark b ρ x := by
      rw [he]
      exact add_pos_of_pos_of_nonneg hb hn
    have hle : gridMark b ρ x ≤ x := by
      rw [he]
      linarith only [hl]
    have hsmall : smallPart b x = 0 := if_neg (not_lt_of_ge h)
    have hact : activeMark (gridMark b ρ x) = 1 := if_neg hpos.ne'
    refine ⟨hpos.le, hle.trans hxR, ?_, ?_, ?_, ?_⟩
    · intro _
      have hk : ⌊(x - b) / ρ⌋₊ ≤ ⌊R / ρ⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right
          ((sub_le_self _ hb.le).trans hxR) hρ.le)
      rw [he]
      exact Finset.mem_image.mpr ⟨⌊(x - b) / ρ⌋₊,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
    · rw [hact, mul_one]
      exact h
    · rw [hsmall, zero_add]
      exact hle
    · rw [hsmall, zero_add, hact, mul_one, he]
      linarith only [herr]
  · have he : gridMark b ρ x = 0 := if_neg h
    have hs : smallPart b x = x := if_pos (lt_of_not_ge h)
    have hz : activeMark (gridMark b ρ x) = 0 := by simp [he, activeMark]
    refine ⟨he.ge, he.le.trans (hx.trans hxR), fun hn => (hn he).elim, ?_, ?_, ?_⟩
    · rw [hz, mul_zero]
      exact hx
    · rw [hs, he, add_zero]
    · rw [hs, hz, he, mul_zero, add_zero, add_zero]

theorem grid_frequency_bound (p : Fin n → FinLaw α) (x : α → ℝ)
    {R b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (hx : ∀ z, 0 ≤ x z ∧ x z ≤ R) (hm : (∑ i, (p i).avg x) ≤ R) :
    (∑ i, rowFrequency p (fun _ z => gridMark b ρ (x z)) i) ≤ R / b := by
  apply (le_div_iff₀ hb).mpr
  rw [mul_comm, Finset.mul_sum]
  refine le_trans ?_ hm
  refine Finset.sum_le_sum fun i _ => ?_
  unfold rowFrequency
  rw [← FinLaw.avg_const_mul]
  exact (p i).avg_mono fun z => (gridMark_spec hb hρ (hx z).1 (hx z).2).frequency

namespace MarkModel

variable {a κ : ℝ} (D : MarkModel n α a κ)

set_option maxHeartbeats 1600000 in
/-- The expected drift is the lost small mean plus at most one grid
step per mark. The loss estimate is for the actual coupled draw. -/
theorem grid_drift (x : α → ℝ) {R b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (hab : a ≤ b) (hx : ∀ z, 0 ≤ x z ∧ x z ≤ R)
    (hW : ∀ i z, D.W i z ≤ smallPart a (x z)) :
    (FinLaw.rows D.p).avg (fun z => drift (fun i => x (z i))
      (D.coupled (fun _ y => gridMark b ρ (x y)) z)) ≤
      cutMean D.p x b - D.totalMean +
        ρ * D.visits (fun _ y => gridMark b ρ (x y)) := by
  let M (_i : Fin n) (y : α) := gridMark b ρ (x y)
  let E (i : Fin n) (y : α) := |x y - (D.W i y + M i y)|
  have hpt (i : Fin n) (y : α) : E i y ≤
      smallPart b (x y) - D.W i y + ρ * activeMark (M i y) := by
    have hspec := gridMark_spec hb hρ (hx y).1 (hx y).2
    have hle := (hW i y).trans (smallPart_mono (hx y).1 hab)
    have hlow : D.W i y + M i y ≤ x y :=
      (add_le_add hle le_rfl).trans hspec.lower
    unfold E
    rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
    unfold M
    linarith only [hspec.error]
  calc
    _ = ∑ i, (D.p i).avg (E i) := FinLaw.avg_load D.p E
    _ ≤ ∑ i, ((D.p i).avg (fun y => smallPart b (x y)) - D.mean i +
        ρ * D.visit M i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold mean visit
      rw [← FinLaw.avg_const_mul, ← FinLaw.avg_sub, ← FinLaw.avg_add]
      exact (D.p i).avg_mono (hpt i)
    _ = _ := by
      unfold cutMean totalMean visits
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

end MarkModel

/-! A band plan consists only of numerical choices. The same tolerance E
will be used throughout the finite list of bands. The single parameter t
bounds the omitted stationary mass, the probability of a moving mark in
one row, and the reciprocal truncation threshold. -/

structure BandPlan (R η E b : ℝ) where
  a : ℝ
  κ : ℝ
  δ : ℝ
  γ : ℝ
  t : ℝ
  ρ : ℝ
  d : ℝ
  ℓ : ℝ
  K : ℕ
  a_pos : 0 < a
  gap : a < b
  kappa_pos : 0 < κ
  delta_pos : 0 < δ
  gamma_pos : 0 < γ
  gamma_le : γ ≤ 1
  t_pos : 0 < t
  rho_pos : 0 < ρ
  d_pos : 0 < d
  ell_pos : 0 < ℓ
  rare : a ≤ t * ρ
  controlled : a ≤ κ * ℓ
  truncation : 1 ≤ (K : ℝ) * t
  mark_budget : ρ * (R / b) ≤ E / 4
  rate_budget : ((markGrid R b ρ).card : ℝ) * d * R ≤ t
  group_budget : (Fintype.card (RateCode (markGrid R b ρ) ρ d) : ℝ) * ℓ ≤ E / 4
  loss : MarkModel.compressionLoss a κ R δ γ t t (R / b) E t K ≤ η

namespace BandPlan

variable {R η E b : ℝ} (B : BandPlan R η E b)

def plan : CompressionPlan R η where
  a := B.a
  κ := B.κ
  δ := B.δ
  γ := B.γ
  ζ := B.t
  θ := B.t
  N := R / b
  e := E
  u := B.t
  K := B.K
  marks := markGrid R b B.ρ
  delta_pos := B.delta_pos
  discount_pos := B.gamma_pos
  discount_le := B.gamma_le
  rarity_nonneg := B.t_pos.le
  truncation_nonneg := B.t_pos.le
  truncation := B.truncation
  loss := B.loss

set_option maxHeartbeats 3000000 in
/-- Instantiation for an arbitrary independent finite table once the
chosen band has small erasure cost. The old menu is not used in choosing
the groups or their placement distributions. -/
theorem prepare (hb : 0 < b) (p : Fin n → FinLaw α) (x : α → ℝ)
    (hx : ∀ z, 0 ≤ x z ∧ x z ≤ R) (hm : (∑ i, (p i).avg x) ≤ R)
    (herase : cutMean p x b ≤ cutMean p x B.a + E / 4) :
    PreparedTable R η B.plan.coefficient B.K p (fun z i => x (z i)) := by
  classical
  let W (_i : Fin n) (z : α) := smallPart B.a (x z)
  let M (_i : Fin n) (z : α) := gridMark b B.ρ (x z)
  let T := markGrid R b B.ρ
  let N := R / b
  let count := (Fintype.card (RateCode T B.ρ B.d) : ℝ)
  have hspec (z : α) : GridMarkSpec R b B.ρ (x z) :=
    gridMark_spec hb B.rho_pos (hx z).1 (hx z).2
  have hT : ∀ i z, M i z ≠ 0 → M i z ∈ T := fun _ z => (hspec z).covered
  have hT0 : ∀ t ∈ T, t ≠ 0 := markGrid_ne_zero hb B.rho_pos
  have hfreq : (∑ i, rowFrequency p M i) ≤ N :=
    grid_frequency_bound p x hb B.rho_pos hx hm
  have hWmean : (∑ i, (p i).avg (W i)) ≤ R :=
    (cutMean_le p x (fun z => (hx z).1) B.a).trans hm
  obtain ⟨D, hDp, hroute, hmean, hW, hdrop⟩ :=
    prepare_groups p W M T B.a_pos.le B.kappa_pos.le B.rho_pos B.d_pos B.ell_pos
      B.rare B.controlled B.t_pos.le
      (fun _ z => smallPart_nonneg B.a (hx z).1)
      (fun _ z => smallPart_cap B.a_pos.le (x z)) hT hT0 hfreq hWmean B.rate_budget
  have hdrop' : cutMean p x B.a - D.totalMean ≤ B.ρ * N + count * B.ℓ := by
    unfold cutMean MarkModel.totalMean MarkModel.mean
    rw [hDp, ← Finset.sum_sub_distrib]
    exact hdrop
  have hdrift : (FinLaw.rows D.p).avg (fun z => drift (fun i => x (z i))
      (D.coupled M z)) ≤ cutMean D.p x b - D.totalMean + B.ρ * D.visits M :=
    D.grid_drift x hb B.rho_pos B.gap.le hx hW
  have hcut : cutMean D.p x b = cutMean p x b := by rw [hDp]
  have hmark : B.ρ * N ≤ E / 4 := B.mark_budget
  have hgroup : count * B.ℓ ≤ E / 4 := B.group_budget
  have hvisit : B.ρ * D.visits M ≤ B.ρ * N :=
    mul_le_mul_of_nonneg_left hroute.frequency B.rho_pos.le
  have herror : (FinLaw.rows D.p).avg (fun z => drift (fun i => x (z i))
      (D.coupled M z)) ≤ E := by
    rw [hcut] at hdrift
    linarith only [hdrift, hdrop', hmark, hgroup, hvisit, herase]
  exact ⟨B.plan, D, M, le_rfl, le_rfl, hDp, hroute, hmean,
    fun _ z => ⟨(hspec z).nonneg, (hspec z).upper⟩, hT, herror⟩

end BandPlan

/-! Uniform numerical parameters. All uses of continuity are at zero in
a single real parameter. In particular the denominator γ is fixed before
choosing the drift tolerance, and δ is fixed before choosing κ. -/

theorem small_positive_parameter (F : ℝ → ℝ) (hF : Continuous F)
    {y B : ℝ} (h0 : F 0 < y) (hB : 0 < B) :
    ∃ x : ℝ, 0 < x ∧ x < B ∧ F x < y := by
  have ho : IsOpen {x : ℝ | F x < y} := isOpen_lt hF continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hB hr)
  have hxB : x < B := hx'.trans_le (min_le_left _ _)
  have hxr : x < r := hx'.trans_le (min_le_right _ _)
  have hxmem : x ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
    exact hxr
  exact ⟨x, hx, hxB, hball hxmem⟩

theorem small_positive_factor (c : ℝ) {y : ℝ} (hy : 0 < y) :
    ∃ x : ℝ, 0 < x ∧ c * x ≤ y := by
  obtain ⟨x, hx, _, hxy⟩ := small_positive_parameter (fun x => c * x)
    (by fun_prop) (y := y) (by simpa using hy) zero_lt_one
  exact ⟨x, hx, hxy.le⟩

def initialCost (R γ E : ℝ) : ℝ := 3 * (γ * R) + 2 * (2 / γ * E)

def routingCost (R γ E t N : ℝ) : ℝ :=
  initialCost R γ E + (R * t + 2 * R * t * N) + R * t * N

theorem initial_parameters (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ γ E : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < E ∧ initialCost R γ E < η := by
  obtain ⟨γ, hγ, hγ1, hcost⟩ := small_positive_parameter
    (fun g : ℝ => 3 * (g * R)) (by fun_prop) (y := η)
    (by simpa using hη) zero_lt_one
  have hzero : initialCost R γ 0 < η := by
    simpa [initialCost] using hcost
  have hc : Continuous (fun e => initialCost R γ e) := by
    unfold initialCost
    fun_prop
  obtain ⟨E, hE, _, hcost'⟩ := small_positive_parameter
    (fun e => initialCost R γ e) hc hzero zero_lt_one
  exact ⟨γ, E, hγ, hγ1.le, hE, hcost'⟩

theorem compressionLoss_zero (R δ γ t N E : ℝ) (K : ℕ) :
    MarkModel.compressionLoss 0 0 R δ γ t t N E t K =
      routingCost R γ E t N + ((K : ℝ) * (R * δ) + 2 * (R * δ)) / γ := by
  simp only [MarkModel.compressionLoss, MarkModel.averageLoss, markError,
    markSensitivity, slotError, routingCost, initialCost, mul_zero, zero_mul,
    zero_div, add_zero, zero_add]
  ring

theorem compressionLoss_continuous (R δ γ t N E ℓ : ℝ) (K : ℕ) :
    Continuous (fun k : ℝ =>
      MarkModel.compressionLoss (k * ℓ) k R δ γ t t N E t K) := by
  unfold MarkModel.compressionLoss MarkModel.averageLoss markError
    markSensitivity slotError
  simp only [div_eq_mul_inv]
  fun_prop

set_option maxHeartbeats 2400000 in
/-- Choose all per-band constants before observing the law. There is no
lower restriction on the new cutoff a. This permits iterating the
construction for any prescribed number of disjoint erasure bands. -/
theorem exists_bandPlan {R η E γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hE : 0 < E) (hstart : initialCost R γ E < η) (b : ℝ) (hb : 0 < b) :
    Nonempty (BandPlan R η E b) := by
  classical
  let N := R / b
  have hquarter : 0 < E / 4 := by linarith only [hE]
  have hc : Continuous (fun t => routingCost R γ E t N) := by
    unfold routingCost
    fun_prop
  have hzero : routingCost R γ E 0 N < η := by
    simpa [routingCost] using hstart
  obtain ⟨t, ht, _, htCost⟩ := small_positive_parameter
    (fun t => routingCost R γ E t N) hc hzero zero_lt_one
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / t)
  have hKt : 1 ≤ (K : ℝ) * t := ((div_lt_iff₀ ht).mp hK).le
  obtain ⟨ρ, hρ, hρN⟩ := small_positive_factor N hquarter
  let T := markGrid R b ρ
  obtain ⟨d, hd, hdb⟩ := small_positive_factor ((T.card : ℝ) * R) ht
  have hd' : (T.card : ℝ) * d * R ≤ t := by
    rw [mul_right_comm]
    exact hdb
  let c := (Fintype.card (RateCode T ρ d) : ℝ)
  obtain ⟨ℓ, hℓ, hℓb⟩ := small_positive_factor c hquarter
  let H (δ : ℝ) := routingCost R γ E t N +
    ((K : ℝ) * (R * δ) + 2 * (R * δ)) / γ
  have hH : Continuous H := by
    unfold H
    simp only [div_eq_mul_inv]
    fun_prop
  have hH0 : H 0 < η := by simpa [H] using htCost
  obtain ⟨δ, hδ, _, hδCost⟩ := small_positive_parameter H hH hH0 zero_lt_one
  let F (k : ℝ) := MarkModel.compressionLoss (k * ℓ) k R δ γ t t N E t K
  have hF : Continuous F := compressionLoss_continuous R δ γ t N E ℓ K
  have hF0 : F 0 < η := by
    unfold F
    rw [zero_mul, compressionLoss_zero]
    exact hδCost
  have hcap : 0 < min b (t * ρ) / ℓ := div_pos (lt_min hb (mul_pos ht hρ)) hℓ
  obtain ⟨κ, hκ, hκcap, hκCost⟩ := small_positive_parameter F hF hF0 hcap
  have hsmall : κ * ℓ < min b (t * ρ) := (lt_div_iff₀ hℓ).mp hκcap
  have hgap : κ * ℓ < b := hsmall.trans_le (min_le_left _ _)
  have hrare : κ * ℓ ≤ t * ρ := hsmall.le.trans (min_le_right _ _)
  have hmark : ρ * (R / b) ≤ E / 4 := by
    rw [mul_comm]
    exact hρN
  exact ⟨{
    a := κ * ℓ
    κ := κ
    δ := δ
    γ := γ
    t := t
    ρ := ρ
    d := d
    ℓ := ℓ
    K := K
    a_pos := mul_pos hκ hℓ
    gap := hgap
    kappa_pos := hκ
    delta_pos := hδ
    gamma_pos := hγ
    gamma_le := hγ1
    t_pos := ht
    rho_pos := hρ
    d_pos := hd
    ell_pos := hℓ
    rare := hrare
    controlled := le_rfl
    truncation := hKt
    mark_budget := hmark
    rate_budget := hd'
    group_budget := hℓb
    loss := hκCost.le
  }⟩

/-! Uniformity over the finite list of erasure bands. Induction carries
only the maximum coefficient and maximum exponent. The lower alternative
records the cumulative mass that would have to be erased if every band
examined so far were too expensive. -/

theorem PreparedTable.enlarge {R η : ℝ} {C d C' d' : ℕ}
    {p : Fin n → FinLaw α} {X : (Fin n → α) → Values n}
    (h : PreparedTable R η C d p X) (hC : C ≤ C') (hd : d ≤ d') :
    PreparedTable R η C' d' p X := by
  obtain ⟨B, D, M, hc, hk, hp, hr, hm, hM, hT, he⟩ := h
  exact ⟨B, D, M, hc.trans hC, hk.trans hd, hp, hr, hm, hM, hT, he⟩

set_option maxHeartbeats 1800000 in
theorem erasure_band_induction {R η E : ℝ}
    (hplans : ∀ b : ℝ, 0 < b → Nonempty (BandPlan R η E b))
    (k : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ C d : ℕ, ∀ n : ℕ, ∀ s : Finset ℝ, (∀ y ∈ s, 0 ≤ y ∧ y ≤ R) →
      ∀ p : Fin n → FinLaw (↥s), (∑ i, (p i).avg (fun z => z.val)) ≤ R →
        PreparedTable R η C d p gridValues ∨
          (k : ℝ) * (E / 4) ≤ cutMean p (fun z => z.val) b := by
  induction k generalizing b with
  | zero =>
    refine ⟨0, 0, ?_⟩
    intro n s hs p _
    right
    rw [Nat.cast_zero, zero_mul]
    exact cutMean_nonneg p (fun z => z.val) (fun z => (hs _ z.property).1) b
  | succ k ih =>
    obtain ⟨B⟩ := hplans b hb
    obtain ⟨C, d, hprev⟩ := ih B.a B.a_pos
    refine ⟨max B.plan.coefficient C, max B.K d, ?_⟩
    intro n s hs p hm
    let x (z : ↥s) := z.val
    have hx (z : ↥s) : 0 ≤ x z ∧ x z ≤ R := hs _ z.property
    by_cases he : cutMean p x b ≤ cutMean p x B.a + E / 4
    · left
      exact (B.prepare hb p x hx hm he).enlarge (le_max_left _ _) (le_max_left _ _)
    · rcases hprev n s hs p hm with hgood | hlarge
      · left
        exact hgood.enlarge (le_max_right _ _) (le_max_right _ _)
      · right
        have hstep : cutMean p x B.a + E / 4 < cutMean p x b := lt_of_not_ge he
        change (k : ℝ) * (E / 4) ≤ cutMean p x B.a at hlarge
        change ((k + 1 : ℕ) : ℝ) * (E / 4) ≤ cutMean p x b
        rw [Nat.cast_add, Nat.cast_one]
        linarith only [hlarge, hstep]

/-- The finite-table approximation constants are fixed before the
number of goods, the finite grid, and all marginal probabilities. -/
theorem uniform_preparation (R η : ℝ) (hη : 0 < η) :
    ∃ C d : ℕ, ∀ n : ℕ, ∀ s : Finset ℝ, (∀ y ∈ s, 0 ≤ y ∧ y ≤ R) →
      ∀ p : Fin n → FinLaw (↥s), (∑ i, (p i).avg (fun z => z.val)) ≤ R →
        PreparedTable R η C d p gridValues := by
  obtain ⟨γ, E, hγ, hγ1, hE, hstart⟩ := initial_parameters R hη
  have hplans : ∀ b : ℝ, 0 < b → Nonempty (BandPlan R η E b) :=
    exists_bandPlan hγ hγ1 hE hstart
  have hq : 0 < E / 4 := by linarith only [hE]
  obtain ⟨k, hk⟩ := exists_nat_gt (R / (E / 4))
  have hlarge : R < (k : ℝ) * (E / 4) := (div_lt_iff₀ hq).mp hk
  obtain ⟨C, d, hchoice⟩ := erasure_band_induction hplans k 1 zero_lt_one
  refine ⟨C, d, ?_⟩
  intro n s hs p hm
  rcases hchoice n s hs p hm with hgood | hbad
  · exact hgood
  · have hcut := cutMean_le p (fun z => z.val) (fun z => (hs _ z.property).1) 1
    exact ((not_le_of_gt hlarge) (hbad.trans (hcut.trans hm))).elim

/-- Uniform finite-product compression with arbitrary finite support and
arbitrary independent marginal probabilities. The price bound is retained. -/
theorem uniform_finite_products (R η : ℝ) (hR : 1 ≤ R) (hη : 0 < η)
    (_hη1 : η < 1) : ∃ C d : ℕ, FiniteProductTask R η C d := by
  obtain ⟨C, d, hprep⟩ := uniform_preparation R η hη
  refine ⟨C, d, finite_products_of_preparation (zero_le_one.trans hR) ?_⟩
  intro n _ s hs p hm
  exact hprep n s hs p hm

/-- Polynomial menu size for every fixed positive approximation error.
The benchmark permits unrestricted menus with defined maximizing choices
and measurable payments. The outside option is counted and the buyer
selects a single option with payment-favorable ties. -/
theorem resolution : PolynomialMenus :=
  polynomial_menus_of_finite_products uniform_finite_products

#print axioms resolution

end FE171

