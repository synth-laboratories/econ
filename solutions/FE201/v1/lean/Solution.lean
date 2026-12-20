
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section

namespace FE201

abbrev Menu (ι : Type*) := Finset (Finset ι)

variable {ι : Type*}

/-- A family is downward closed. Nonemptiness is a separate condition. -/
def Downward (F : Menu ι) : Prop :=
  ∀ ⦃T S : Finset ι⦄, S ∈ F → T ⊆ S → T ∈ F

/-- This is buyer utility when the second argument is the price vector,
    and social gain when it is the cost vector. -/
def surplus (b c : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, (b i - c i)

def Maximizes (F : Menu ι) (b c : ι → ℝ) (S : Finset ι) : Prop :=
  S ∈ F ∧ ∀ T ∈ F, surplus b c T ≤ surplus b c S

variable {F H : Menu ι} {S T C R : Finset ι} {i : ι}
variable {b p s : ι → ℝ}

theorem Downward.empty_of_nonempty (hF : Downward F) (hne : F.Nonempty) :
    ∅ ∈ F := by
  obtain ⟨S, hS⟩ := hne
  exact hF hS (Finset.empty_subset S)

theorem exists_maximizer (F : Menu ι) (hne : F.Nonempty) (b c : ι → ℝ) :
    ∃ S, Maximizes F b c S := by
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image F (surplus b c) hne
  exact ⟨S, hS, hmax⟩

theorem surplus_split (b p s : ι → ℝ) (S : Finset ι) :
    surplus b p S + surplus p s S = surplus b s S := by
  unfold surplus
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

/-- The seller can be bought from only upon acceptance. The Boolean
    `chosen` specifies what the buyer would do upon acceptance. -/
def sellerUtility (cost price : ℝ) (accept chosen : Bool) : ℝ :=
  if accept && chosen then price - cost else 0

theorem seller_cutoff_dominates (cost price : ℝ) (accept chosen : Bool) :
    sellerUtility cost price accept chosen ≤
      sellerUtility cost price (decide (cost ≤ price)) chosen := by
  cases accept <;> cases chosen <;> by_cases h : cost ≤ price <;>
    simp [sellerUtility, h] <;> linarith

variable [DecidableEq ι]

/-- Apply a preannounced restriction to the items in `C`. -/
def restrictTo (F : Menu ι) (C : Finset ι) : Menu ι :=
  F.filter (fun S => S ⊆ C)

@[simp] theorem mem_restrictTo : S ∈ restrictTo F C ↔ S ∈ F ∧ S ⊆ C := by
  simp only [restrictTo, Finset.mem_filter]

theorem restrictTo_subset (F : Menu ι) (C : Finset ι) : restrictTo F C ⊆ F :=
  Finset.filter_subset _ _

theorem Downward.restrictTo (hF : Downward F) (C : Finset ι) :
    Downward (FE201.restrictTo F C) := by
  intro T S hS hTS
  obtain ⟨hSF, hSC⟩ := mem_restrictTo.mp hS
  exact mem_restrictTo.mpr ⟨hF hSF hTS, Finset.Subset.trans hTS hSC⟩

theorem empty_mem_restrictTo (h : ∅ ∈ F) (C : Finset ι) :
    ∅ ∈ restrictTo F C :=
  mem_restrictTo.mpr ⟨h, Finset.empty_subset C⟩

theorem surplus_insert (b c : ι → ℝ) (hi : i ∉ S) :
    surplus b c (insert i S) = b i - c i + surplus b c S := by
  unfold surplus
  rw [Finset.sum_insert hi]

/-- Downward closure prevents any maximizer from retaining a loss. -/
theorem Maximizes.item_le (h : Maximizes F b s S) (hd : Downward F)
    (hi : i ∈ S) : s i ≤ b i := by
  have hdel := h.2 (S.erase i) (hd h.1 (Finset.erase_subset i S))
  have hi' : i ∉ S.erase i := by simp
  have heq := surplus_insert b s hi'
  rw [Finset.insert_erase hi] at heq
  linarith only [hdel, heq]

/-- Every maximizer takes a strictly profitable item if it can be added. -/
theorem Maximizes.must_include (h : Maximizes F b p S) (hp : p i < b i)
    (ha : insert i S ∈ F) : i ∈ S := by
  by_contra hi
  have hmax := h.2 (insert i S) ha
  rw [surplus_insert b p hi] at hmax
  linarith only [hmax, hp]

/-- A pointwise first-best allocation can discard all zero-gain trades. -/
theorem exists_strict_first_best (hd : Downward F) (hne : F.Nonempty)
    (b s : ι → ℝ) :
    ∃ S, Maximizes F b s S ∧ ∀ i ∈ S, s i < b i := by
  obtain ⟨S, hS⟩ := exists_maximizer F hne b s
  let T := S.filter (fun i => s i < b i)
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have heq : surplus b s T = surplus b s S := by
    unfold surplus
    refine Finset.sum_subset hsub ?_
    intro j hj hjT
    have hn : ¬ s j < b j := fun hp => hjT (Finset.mem_filter.mpr ⟨hj, hp⟩)
    exact sub_eq_zero.mpr (le_antisymm (le_of_not_gt hn) (hS.item_le hd hj))
  refine ⟨T, ⟨hd hS.1 hsub, ?_⟩, ?_⟩
  · intro R hR
    rw [heq]
    exact hS.2 R hR
  · intro j hj
    exact (Finset.mem_filter.mp hj).2

/-- The universal addability test in the selectability hypothesis. -/
def Addable (H : Menu ι) (R : Finset ι) (i : ι) : Prop :=
  ∀ T ∈ H, T ⊆ R → insert i T ∈ H

theorem Addable.shrink (h : Addable H R i) (hTR : T ⊆ R) : Addable H T i := by
  intro S hS hST
  exact h S hS (Finset.Subset.trans hST hTR)

/-- Testing the other items alone gives exactly the same predicate. -/
theorem addable_erase_iff (H : Menu ι) (R : Finset ι) (i : ι) :
    Addable H (R.erase i) i ↔ Addable H R i := by
  constructor
  · intro h T hT hTR
    by_cases hi : i ∈ T
    · rw [Finset.insert_eq_of_mem hi]
      exact hT
    · apply h T hT
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, hTR hj⟩
      intro he
      subst j
      exact hi hj
  · intro h
    exact h.shrink (Finset.erase_subset i R)

theorem empty_family_addable (R : Finset ι) (i : ι) :
    Addable (∅ : Menu ι) R i := by
  intro T hT
  simp at hT

theorem Addable.singleton (h : Addable H R i) (h0 : ∅ ∈ H) : {i} ∈ H := by
  simpa using h ∅ h0 (Finset.empty_subset R)

/-- Weak inequalities include individually indifferent items in the test. -/
def active (C : Finset ι) (p b s : ι → ℝ) : Finset ι :=
  C.filter (fun i => s i ≤ p i ∧ p i ≤ b i)

/-- Strict buyer preference is required only for the item being forced. -/
def forced (H : Menu ι) (C : Finset ι) (p b s : ι → ℝ) : Finset ι := by
  classical
  exact C.filter (fun i => s i ≤ p i ∧ p i < b i ∧
    Addable H ((active C p b s).erase i) i)

@[simp] theorem mem_forced : i ∈ forced H C p b s ↔
    i ∈ C ∧ s i ≤ p i ∧ p i < b i ∧ Addable H ((active C p b s).erase i) i := by
  classical
  simp only [forced, Finset.mem_filter]

variable [Fintype ι]

/-- The buyer observes the binary seller decisions. -/
def accepts (p s : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => s i ≤ p i)

@[simp] theorem mem_accepts : i ∈ accepts p s ↔ s i ≤ p i := by
  simp [accepts]

/-- This predicate permits every utility-maximizing choice. -/
def Posted (F : Menu ι) (p b s : ι → ℝ) (S : Finset ι) : Prop :=
  Maximizes (restrictTo F (accepts p s)) b p S

theorem exists_posted (h0 : ∅ ∈ F) (p b s : ι → ℝ) :
    ∃ S, Posted F p b s S := by
  exact exists_maximizer (restrictTo F (accepts p s))
    ⟨∅, empty_mem_restrictTo h0 _⟩ b p

def buyerPayment (p : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, p i

def sellerReceipt (p : ι → ℝ) (S : Finset ι) (i : ι) : ℝ :=
  if i ∈ S then p i else 0

/-- Transfers cancel for every outcome, independently of optimality. -/
theorem strong_budget_balance (p : ι → ℝ) (S : Finset ι) :
    buyerPayment p S = ∑ i, sellerReceipt p S i := by
  have hf : Finset.univ.filter (fun i => i ∈ S) = S := by
    ext i
    simp
  unfold buyerPayment sellerReceipt
  rw [← Finset.sum_filter, hf]

theorem Posted.item_bounds (h : Posted F p b s S) (hd : Downward F)
    (hi : i ∈ S) : s i ≤ p i ∧ p i ≤ b i := by
  have hm : Maximizes (restrictTo F (accepts p s)) b p S := h
  have ha := (mem_restrictTo.mp hm.1).2 hi
  exact ⟨mem_accepts.mp ha, hm.item_le (hd.restrictTo _) hi⟩

theorem Posted.individual_rationality (h : Posted F p b s S) (hd : Downward F) :
    0 ≤ surplus b p S ∧ ∀ i ∈ S, 0 ≤ p i - s i := by
  constructor
  · unfold surplus
    exact Finset.sum_nonneg (fun _ hj => sub_nonneg.mpr (h.item_bounds hd hj).2)
  · intro j hj
    exact sub_nonneg.mpr (h.item_bounds hd hj).1

/-- The forced set is independent of which maximizing bundle is chosen. -/
theorem Posted.forced_subset (h : Posted (restrictTo H C) p b s S)
    (hd : Downward H) : forced H C p b s ⊆ S := by
  have hm : Maximizes (restrictTo (restrictTo H C) (accepts p s)) b p S := h
  obtain ⟨hmenu, hSA⟩ := mem_restrictTo.mp hm.1
  obtain ⟨hSH, hSC⟩ := mem_restrictTo.mp hmenu
  have hact : S ⊆ active C p b s := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨hSC hj, h.item_bounds (hd.restrictTo C) hj⟩
  intro j hj
  obtain ⟨hkeep, hsp, hpb, hadd⟩ := mem_forced.mp hj
  by_contra hn
  have hother : S ⊆ (active C p b s).erase j := by
    intro k hk
    refine Finset.mem_erase.mpr ⟨?_, hact hk⟩
    intro he
    subst k
    exact hn hk
  apply hn
  apply hm.must_include hpb
  refine mem_restrictTo.mpr ⟨mem_restrictTo.mpr ⟨hadd S hSH hother, ?_⟩, ?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with he | hkS
    · subst k
      exact hkeep
    · exact hSC hkS
  · intro k hk
    rcases Finset.mem_insert.mp hk with he | hkS
    · subst k
      exact mem_accepts.mpr hsp
    · exact hSA hkS

theorem Posted.forced_gain_le (h : Posted (restrictTo H C) p b s S)
    (hd : Downward H) : surplus b s (forced H C p b s) ≤ surplus b s S := by
  unfold surplus
  apply Finset.sum_le_sum_of_subset_of_nonneg (h.forced_subset hd)
  intro j hj _
  obtain ⟨hsp, hpb⟩ := h.item_bounds (hd.restrictTo C) hj
  exact sub_nonneg.mpr (hsp.trans hpb)

namespace Pricing

/-- The dyadic band with index zero has endpoints 1/2 and 1. -/
def scale (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

def InBand (k : ℕ) (z : ℝ) : Prop :=
  scale (k + 1) ≤ z ∧ z ≤ 2 * scale (k + 1)

theorem scale_step (k : ℕ) : 2 * scale (k + 1) = scale k := by
  unfold scale
  rw [pow_succ]
  ring

theorem dyadic_cover (k : ℕ) {z : ℝ} (hz : z ≤ 1) :
    scale (k + 1) ≤ z → ∃ j : ℕ, j ≤ k ∧ InBand j z := by
  induction k with
  | zero =>
    intro h
    refine ⟨0, le_rfl, h, ?_⟩
    rw [scale_step]
    simpa [scale] using hz
  | succ k ih =>
    intro h
    by_cases h' : scale (k + 1) ≤ z
    · obtain ⟨j, hj, hb⟩ := ih h'
      exact ⟨j, hj.trans (Nat.le_succ k), hb⟩
    · refine ⟨k + 1, le_rfl, h, ?_⟩
      rw [scale_step]
      exact (lt_of_not_ge h').le

/-- With K = k+1 bands for each marginal, the trade probability supplies
    a cover even if the two marginal probabilities are very different. -/
theorem two_marginal_cover (k : ℕ) {f g r : ℝ}
    (hk : scale (k + 1) ≤ r / 2) (hr : r ≤ f + g)
    (hf : f ≤ 1) (hg : g ≤ 1) :
    (∃ j : ℕ, j ≤ k ∧ InBand j f) ∨ (∃ j : ℕ, j ≤ k ∧ InBand j g) := by
  by_cases h : scale (k + 1) ≤ f
  · exact Or.inl (dyadic_cover k hf h)
  · right
    apply dyadic_cover k hg
    linarith only [hk, hr, h]

/-- Retention before the types are drawn. The zero-probability case
    requires no division. -/
def thin (u q : ℝ) : ℝ := if q ≤ u then 1 else u / q

theorem thin_spec {u q : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) :
    0 ≤ thin u q ∧ thin u q ≤ 1 ∧ thin u q * q = min u q := by
  by_cases h : q ≤ u
  · simp [thin, h, min_eq_right h]
  · have hlt : u < q := lt_of_not_ge h
    have hpos : 0 < q := hu.trans_lt hlt
    rw [thin, if_neg h]
    refine ⟨div_nonneg hu hq, (div_le_one hpos).mpr hlt.le, ?_⟩
    rw [div_mul_cancel₀ _ hpos.ne', min_eq_left hlt.le]

theorem thin_capacity {u q : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) :
    thin u q * q ≤ u := by
  rw [(thin_spec hu hq).2.2]
  exact min_le_left _ _

/-- If the seller marginal stays in one band, the same side of the
    price works for all thresholds in the band. -/
theorem seller_band_comparison {u c p : ℝ} {B : Set ℝ} {F G : ℝ → ℝ}
    (hu : 0 ≤ u) (hF : ∀ t, 0 ≤ F t) (hG : ∀ t, 0 ≤ G t)
    (hp : p ∈ B) (hband : ∀ t ∈ B, c ≤ F t ∧ F t ≤ 2 * c) :
    (∀ t ∈ B, min u (F t * G t) ≤ 2 * (thin u (F p * G p) * (F t * G p))) ∨
    (∀ t ∈ B, min u (F t * G t) ≤ 2 * (thin u (F p * G p) * (F p * G t))) := by
  obtain ⟨hp₁, hp₂⟩ := hband p hp
  by_cases h : F p * G p ≤ u
  · right
    intro t ht
    have hft : F t ≤ 2 * F p := by linarith only [hp₁, (hband t ht).2]
    have hprod := mul_le_mul_of_nonneg_right hft (hG t)
    calc
      min u (F t * G t) ≤ F t * G t := min_le_right _ _
      _ ≤ 2 * F p * G t := hprod
      _ = 2 * (thin u (F p * G p) * (F p * G t)) := by
        rw [thin, if_pos h, one_mul, mul_assoc]
  · left
    have hs := thin_spec hu (mul_nonneg (hF p) (hG p))
    have he : thin u (F p * G p) * (F p * G p) = u :=
      hs.2.2.trans (min_eq_left (lt_of_not_ge h).le)
    intro t ht
    have hft : F p ≤ 2 * F t := by linarith only [hp₂, (hband t ht).1]
    calc
      min u (F t * G t) ≤ u := min_le_left _ _
      _ = thin u (F p * G p) * (F p * G p) := he.symm
      _ ≤ thin u (F p * G p) * (2 * F t * G p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hft (hG p)) hs.1
      _ = 2 * (thin u (F p * G p) * (F t * G p)) := by ring

/-- All four price comparisons, including the symmetric buyer marginal. -/
theorem band_comparison {u c p : ℝ} {B : Set ℝ} {F G : ℝ → ℝ}
    (hu : 0 ≤ u) (hF : ∀ t, 0 ≤ F t) (hG : ∀ t, 0 ≤ G t)
    (hp : p ∈ B)
    (hband : (∀ t ∈ B, c ≤ F t ∧ F t ≤ 2 * c) ∨
      (∀ t ∈ B, c ≤ G t ∧ G t ≤ 2 * c)) :
    (∀ t ∈ B, min u (F t * G t) ≤ 2 * (thin u (F p * G p) * (F t * G p))) ∨
    (∀ t ∈ B, min u (F t * G t) ≤ 2 * (thin u (F p * G p) * (F p * G t))) := by
  rcases hband with h | h
  · exact seller_band_comparison hu hF hG hp h
  · simpa only [mul_comm] using (seller_band_comparison hu hG hF hp h).symm

end Pricing

end FE201


namespace FE201.General

open MeasureTheory
open scoped ENNReal Topology

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {F : Menu ι} {i : ι}

/-- The true coordinate is the buyer value, the false coordinate the seller cost. -/
abbrev Profile (ι : Type*) := (Bool × ι) → ℝ

def value (x : Profile ι) (i : ι) : ℝ := x (true, i)
def cost (x : Profile ι) (i : ι) : ℝ := x (false, i)

/-- Independence of events on disjoint blocks of type coordinates. -/
def Uses (J : Set (Bool × ι)) (A : Set (Profile ι)) : Prop :=
  ∀ x y : Profile ι, (∀ a ∈ J, x a = y a) → (x ∈ A ↔ y ∈ A)

def ProductLaw (μ : Measure (Profile ι)) : Prop :=
  ∀ (J : Set (Bool × ι)) (A B : Set (Profile ι)),
    MeasurableSet A → MeasurableSet B → Uses J A → Uses Jᶜ B →
    μ (A ∩ B) = μ A * μ B

/-- Fix the tie rule on finite sets of maximizers, before observing types. -/
def pick (D : Menu ι) : Finset ι := by
  classical
  exact if h : D.Nonempty then Classical.choose h else ∅

def winners (D : Menu ι) (b c : ι → ℝ) : Menu ι := by
  classical
  exact D.filter (fun S => ∀ T ∈ D, surplus b c T ≤ surplus b c S)

@[simp] theorem mem_winners {D : Menu ι} {b c : ι → ℝ} {S : Finset ι} :
    S ∈ winners D b c ↔ Maximizes D b c S := by
  classical
  simp only [winners, Finset.mem_filter, Maximizes]

def best (D : Menu ι) (b c : ι → ℝ) := pick (winners D b c)

theorem best_spec (hne : F.Nonempty) (b c : ι → ℝ) :
    Maximizes F b c (best F b c) := by
  classical
  obtain ⟨S, hS⟩ := exists_maximizer F hne b c
  have h : (winners F b c).Nonempty := ⟨S, mem_winners.mpr hS⟩
  apply mem_winners.mp
  rw [best, pick, dif_pos h]
  exact Classical.choose_spec h

section Measurability
variable {Ω α : Type*} [MeasurableSpace Ω]

theorem finite_test [Fintype α] (D : Ω → Finset α)
    (hD : ∀ a, MeasurableSet {x | a ∈ D x}) (Q : Finset α → Prop) :
    MeasurableSet {x | Q (D x)} := by
  classical
  have he : ∀ T : Finset α, MeasurableSet {x | D x = T} := by
    intro T
    have heq : {x | D x = T} = ⋂ a : α, {x | a ∈ D x ↔ a ∈ T} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.ext_iff]
    rw [heq]
    apply MeasurableSet.iInter
    intro a
    by_cases ha : a ∈ T
    · simp only [ha, iff_true]
      exact hD a
    · simp only [ha, iff_false]
      exact (hD a).compl
  have heq : {x | Q (D x)} = ⋃ T : Finset α, {x | D x = T ∧ Q T} := by
    ext x
    simp
  rw [heq]
  apply MeasurableSet.iUnion
  intro T
  by_cases ht : Q T
  · simp only [ht, and_true]
    exact he T
  · simp [ht]

theorem measurable_surplus (b c : Ω → ι → ℝ)
    (hb : ∀ i, Measurable (fun x => b x i)) (hc : ∀ i, Measurable (fun x => c x i))
    (S : Finset ι) : Measurable (fun x => surplus (b x) (c x) S) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [surplus, Finset.sum_empty]
    exact measurable_const
  | @insert j S hj ih =>
    simp_rw [surplus_insert _ _ hj]
    exact ((hb j).sub (hc j)).add ih

theorem measurable_best_event (D : Ω → Menu ι) (b c : Ω → ι → ℝ)
    (hD : ∀ S, MeasurableSet {x | S ∈ D x})
    (hb : ∀ i, Measurable (fun x => b x i)) (hc : ∀ i, Measurable (fun x => c x i))
    (Q : Finset ι → Prop) : MeasurableSet {x | Q (best (D x) (b x) (c x))} := by
  refine finite_test (fun x => winners (D x) (b x) (c x)) ?_ (fun M => Q (pick M))
  intro S
  have he : {x | S ∈ winners (D x) (b x) (c x)} =
      {x | S ∈ D x} ∩ ⋂ T : Finset ι,
        ({x | T ∈ D x}ᶜ ∪ {x | surplus (b x) (c x) T ≤ surplus (b x) (c x) S}) := by
    ext x
    simp only [Set.mem_setOf_eq, mem_winners, Maximizes, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
  rw [he]
  exact (hD S).inter (MeasurableSet.iInter fun T => (hD T).compl.union
    (measurableSet_le (measurable_surplus b c hb hc T) (measurable_surplus b c hb hc S)))

end Measurability

def efficient (F : Menu ι) (x : Profile ι) := best F (value x) (cost x)

def firstBest (F : Menu ι) (x : Profile ι) : ℝ≥0∞ :=
  ENNReal.ofReal (surplus (value x) (cost x) (efficient F x))

def share (F : Menu ι) (i : ι) : Profile ι → ℝ≥0∞ :=
  {x : Profile ι | i ∈ efficient F x}.indicator
    (fun x => ENNReal.ofReal (value x i - cost x i))

def crosses (p : ι → ℝ) (i : ι) : Set (Profile ι) :=
  {x | cost x i ≤ p i ∧ p i ≤ value x i}

def captured (F : Menu ι) (p : ι → ℝ) (i : ι) : Profile ι → ℝ≥0∞ :=
  (crosses p i).indicator (share F i)

def benchmark (F : Menu ι) (p : ι → ℝ) (x : Profile ι) : ℝ≥0∞ :=
  ∑ i, captured F p i x

theorem firstBest_eq (hd : Downward F) (hne : F.Nonempty) (x : Profile ι) :
    firstBest F x = ∑ i, share F i x := by
  have hn : ∀ j ∈ efficient F x, 0 ≤ value x j - cost x j :=
    fun _ hj => sub_nonneg.mpr ((best_spec hne (value x) (cost x)).item_le hd hj)
  have hf : Finset.univ.filter (fun j => j ∈ efficient F x) = efficient F x := by
    ext j
    simp
  unfold firstBest surplus
  rw [ENNReal.ofReal_sum_of_nonneg hn, ← hf, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hj : j ∈ efficient F x <;> simp [share, Set.indicator, hj]

theorem measurable_value (i : ι) : Measurable (fun x : Profile ι => value x i) :=
  measurable_pi_apply (true, i)

theorem measurable_cost (i : ι) : Measurable (fun x : Profile ι => cost x i) :=
  measurable_pi_apply (false, i)

theorem measurable_share (F : Menu ι) (i : ι) : Measurable (share F i) := by
  have he : MeasurableSet {x : Profile ι | i ∈ efficient F x} := by
    refine measurable_best_event (fun _ => F) value cost ?_ measurable_value
      measurable_cost (fun S => i ∈ S)
    intro S
    by_cases h : S ∈ F <;> simp [h]
  exact ((measurable_value i).sub (measurable_cost i)).ennreal_ofReal.indicator he

theorem measurable_captured (F : Menu ι) (p : ι → ℝ) (i : ι) :
    Measurable (captured F p i) := by
  apply (measurable_share F i).indicator
  exact (measurableSet_le (measurable_cost i) measurable_const).inter
    (measurableSet_le measurable_const (measurable_value i))

/-- A strict improvement preserves membership even across arbitrary changes of tie rule. -/
theorem retained {b s b' s' : ι → ℝ} {S T : Finset ι}
    (hS : Maximizes F b s S) (hT : Maximizes F b' s' T) (hi : i ∈ S)
    (hoff : ∀ j, j ≠ i → b' j - s' j = b j - s j)
    (hup : b i - s i < b' i - s' i) : i ∈ T := by
  by_contra ht
  have he : ∀ U : Finset ι, i ∉ U → surplus b' s' U = surplus b s U := by
    intro U hu
    unfold surplus
    apply Finset.sum_congr rfl
    intro j hj
    apply hoff j
    intro h
    subst j
    exact hu hj
  have hm := hT.2 S hS.1
  rw [he T ht] at hm
  have hi' : i ∉ S.erase i := by simp
  have he₁ := surplus_insert b s hi'
  have he₂ := surplus_insert b' s' hi'
  rw [Finset.insert_erase hi] at he₁
  rw [Finset.insert_erase hi, he _ hi'] at he₂
  linarith only [hm, hS.2 T hT.1, he₁, he₂, hup]

/-- Smaller coordinates are more favorable on both sides. -/
def orient (d : Bool) (t : ℝ) := if d then -t else t

def score (d : Bool) (i : ι) (x : Profile ι) := orient d (x (d, i))

def good (d : Bool) (i : ι) (t : ℝ) : Set (Profile ι) :=
  {x | score d i x ≤ t}

def price (d : Bool) (q : ι → ℝ) (i : ι) := orient d (q i)

def pivot (d : Bool) (i : ι) (t : ℝ) (x : Profile ι) : Profile ι :=
  Function.update x (d, i) (orient d t)

theorem measurable_score (d : Bool) (i : ι) : Measurable (score d i) := by
  have hm : Measurable (fun x : Profile ι => x (d, i)) := measurable_pi_apply _
  cases d
  · exact hm
  · exact hm.neg

theorem measurable_good (d : Bool) (i : ι) (t : ℝ) : MeasurableSet (good d i t) :=
  measurableSet_le (measurable_score d i) measurable_const

theorem measurable_pivot (d : Bool) (i : ι) (t : ℝ) : Measurable (pivot d i t) := by
  apply measurable_pi_lambda
  intro a
  by_cases ha : a = (d, i)
  · subst a
    simp only [pivot, Function.update_self]
    exact measurable_const
  · simp only [pivot, Function.update_of_ne ha]
    exact measurable_pi_apply a

@[simp] theorem score_pivot (d : Bool) (i : ι) (t : ℝ) (x : Profile ι) :
    score d i (pivot d i t x) = t := by
  cases d <;> simp [score, pivot, orient]

theorem share_improves (hne : F.Nonempty) (d : Bool) {x y : Profile ι}
    (hoff : ∀ a, a ≠ (d, i) → x a = y a)
    (h : score d i y ≤ score d i x) : share F i x ≤ share F i y := by
  rcases h.eq_or_lt with he | hl
  · have hxy : x = y := by
      funext a
      by_cases ha : a = (d, i)
      · subst a
        cases d <;> simp [score, orient] at he ⊢ <;> exact he.symm
      · exact hoff a ha
    rw [hxy]
  have hg : value x i - cost x i < value y i - cost y i := by
    unfold value cost
    cases d
    · have hb := hoff (true, i) (by simp)
      change y (false, i) < x (false, i) at hl
      linarith only [hb, hl]
    · have hs := hoff (false, i) (by simp)
      change -y (true, i) < -x (true, i) at hl
      linarith only [hs, hl]
  by_cases hx : i ∈ efficient F x
  · have hy : i ∈ efficient F y := by
      refine retained (best_spec hne (value x) (cost x)) (best_spec hne (value y) (cost y))
        hx ?_ hg
      intro j hj
      unfold value cost
      rw [hoff (true, j) (by simp [hj]), hoff (false, j) (by simp [hj])]
    unfold share
    rw [Set.indicator_of_mem (show x ∈ {z | i ∈ efficient F z} from hx),
      Set.indicator_of_mem (show y ∈ {z | i ∈ efficient F z} from hy)]
    exact ENNReal.ofReal_le_ofReal hg.le
  · simp [share, Set.indicator, hx]

/-- From a less favorable type to the cutoff, and from the cutoff to a
    more favorable type. The latter comparison enforces a common price. -/
theorem pivot_comparisons (hd : Downward F) (hne : F.Nonempty)
    (d : Bool) (q : ι → ℝ) (i : ι) (x : Profile ι) :
    (x ∉ good d i (q i) → share F i x ≤ share F i (pivot d i (q i) x)) ∧
    (x ∈ good d i (q i) → share F i (pivot d i (q i) x) ≤ captured F (price d q) i x) := by
  have he : ∀ a, a ≠ (d, i) → pivot d i (q i) x a = x a := by
    intro a ha
    simp [pivot, ha]
  constructor
  · intro h
    change ¬ score d i x ≤ q i at h
    apply share_improves hne d (fun a ha => (he a ha).symm)
    rw [score_pivot]
    exact (lt_of_not_ge h).le
  · intro h
    change score d i x ≤ q i at h
    by_cases hi : i ∈ efficient F (pivot d i (q i) x)
    · have hb := (best_spec hne (value (pivot d i (q i) x))
        (cost (pivot d i (q i) x))).item_le hd hi
      have hc : x ∈ crosses (price d q) i := by
        cases d <;> simp [crosses, price, orient, value, cost, score, pivot] at hb h ⊢ <;>
          constructor <;> linarith
      rw [captured, Set.indicator_of_mem hc]
      apply share_improves hne d he
      rw [score_pivot]
      exact h
    · simp [share, Set.indicator, hi]

variable {μ : Measure (Profile ι)}

/-- Factor a gate against any nonnegative function of the complementary
    block. The identity holds also for infinite expectations. -/
theorem independent_gate (hp : ProductLaw μ) {J : Set (Bool × ι)} {A : Set (Profile ι)}
    (ha : MeasurableSet A) (hu : Uses J A) {f : Profile ι → ℝ≥0∞} (hf : Measurable f)
    (hv : ∀ x y : Profile ι, (∀ a ∈ Jᶜ, x a = y a) → f x = f y) :
    (∫⁻ x, A.indicator f x ∂μ) = μ A * ∫⁻ x, f x ∂μ := by
  have hm : (μ.restrict A).map f = μ A • μ.map f := by
    ext B hB
    have hB' : Uses Jᶜ (f ⁻¹' B) := by
      intro x y h
      simp only [Set.mem_preimage, hv x y h]
    rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB), Set.inter_comm,
      hp J A _ ha (hf hB) hu hB', Measure.smul_apply, Measure.map_apply hf hB, smul_eq_mul]
  rw [lintegral_indicator ha]
  calc
    _ = ∫⁻ t : ℝ≥0∞, id t ∂((μ.restrict A).map f) :=
      (lintegral_map measurable_id hf).symm
    _ = _ := by
      rw [hm, lintegral_smul_measure, lintegral_map measurable_id hf]
      simp only [smul_eq_mul, id_eq]

theorem uses_good (d : Bool) (i : ι) (t : ℝ) :
    Uses {(d, i)} (good d i t) := by
  intro x y h
  simp only [good, score, Set.mem_setOf_eq, h (d, i) (Set.mem_singleton _)]

theorem pivot_factor (hp : ProductLaw μ) (F : Menu ι) (d : Bool) (i : ι) (t : ℝ)
    {A : Set (Profile ι)} (ha : MeasurableSet A) (hu : Uses {(d, i)} A) :
    (∫⁻ x, A.indicator (share F i ∘ pivot d i t) x ∂μ) =
      μ A * ∫⁻ x, (share F i ∘ pivot d i t) x ∂μ := by
  refine independent_gate hp ha hu ((measurable_share F i).comp (measurable_pivot d i t)) ?_
  intro x y h
  have he : pivot d i t x = pivot d i t y := by
    funext a
    by_cases ha' : a = (d, i)
    · subst a
      simp [pivot]
    · simp [pivot, ha', h a (by simpa using ha')]
  simp only [Function.comp_apply, he]

/-- The initial favorable set contains every type. -/
def prev (d : Bool) (q : ℕ → ι → ℝ) (i : ι) : ℕ → Set (Profile ι)
  | 0 => Set.univ
  | j + 1 => good d i (q j i)

theorem measurable_prev (d : Bool) (q : ℕ → ι → ℝ) (i : ι) (j : ℕ) :
    MeasurableSet (prev d q i j) := by
  cases j
  · exact MeasurableSet.univ
  · exact measurable_good _ _ _

theorem uses_prev (d : Bool) (q : ℕ → ι → ℝ) (i : ι) (j : ℕ) :
    Uses {(d, i)} (prev d q i j) := by
  cases j
  · intro x y _
    simp [prev]
  · exact uses_good _ _ _

variable [IsProbabilityMeasure μ]

theorem band_mass (d : Bool) (q : ℕ → ι → ℝ)
    (hq : ∀ j i, μ (good d i (q j i)) = ENNReal.ofReal (Pricing.scale (j+1)))
    (i : ι) (j : ℕ) :
    μ (prev d q i j \ good d i (q j i)) ≤ μ (good d i (q j i)) := by
  have he : μ (prev d q i j) = ENNReal.ofReal (Pricing.scale j) := by
    cases j with
    | zero => simp [prev, Pricing.scale]
    | succ k => exact hq k i
  have ht : μ (prev d q i j) ≤ μ (good d i (q j i)) + μ (good d i (q j i)) := by
    have hnon : 0 ≤ Pricing.scale (j+1) := by
      unfold Pricing.scale
      positivity
    rw [he, hq j i, ← ENNReal.ofReal_add hnon hnon, ← two_mul, Pricing.scale_step]
  have hnest : good d i (q j i) ⊆ prev d q i j ∨ prev d q i j ⊆ good d i (q j i) := by
    cases j with
    | zero => exact Or.inl (Set.subset_univ _)
    | succ k =>
      rcases le_total (q (k+1) i) (q k i) with h | h
      · left
        intro x hx
        exact le_trans (show score d i x ≤ q (k+1) i from hx) h
      · right
        intro x hx
        exact le_trans (show score d i x ≤ q k i from hx) h
  rcases hnest with h | h
  · rw [measure_sdiff h (measurable_good d i (q j i)).nullMeasurableSet
        (measure_ne_top μ _)]
    exact tsub_le_iff_right.mpr ht
  · rw [Set.sdiff_eq_empty.mpr h, measure_empty]
    exact bot_le

/-- Only the cutoff evaluation is independent of the band. The actual
    efficient allocation may depend on every type. -/
theorem step_bound (hp : ProductLaw μ) (hd : Downward F) (hne : F.Nonempty)
    (d : Bool) (q : ℕ → ι → ℝ)
    (hq : ∀ j i, μ (good d i (q j i)) = ENNReal.ofReal (Pricing.scale (j+1)))
    (i : ι) (j : ℕ) :
    (∫⁻ x, (prev d q i (j+1))ᶜ.indicator (share F i) x ∂μ) ≤
    (∫⁻ x, (prev d q i j)ᶜ.indicator (share F i) x ∂μ) +
    (∫⁻ x, captured F (price d (q j)) i x ∂μ) := by
  let P := prev d q i j
  let G := good d i (q j i)
  let f := share F i ∘ pivot d i (q j i)
  have hP : MeasurableSet P := measurable_prev _ _ _ _
  have hG : MeasurableSet G := measurable_good _ _ _
  have hu : Uses {(d,i)} (P \ G) := by
    intro x y h
    simp only [P, G, Set.mem_diff, uses_prev d q i j x y h, uses_good d i (q j i) x y h]
  have hf : (∫⁻ x, (P \ G).indicator f x ∂μ) ≤ ∫⁻ x, G.indicator f x ∂μ := by
    unfold f
    rw [pivot_factor hp F d i _ (hP.diff hG) hu, pivot_factor hp F d i _ hG (uses_good _ _ _)]
    exact mul_le_mul_of_nonneg_right (band_mass d q hq i j) bot_le
  change (∫⁻ x, Gᶜ.indicator (share F i) x ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x, Pᶜ.indicator (share F i) x + (P \ G).indicator f x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hg : x ∈ G
      · simp [Set.indicator, hg]
      by_cases hp' : x ∈ P
      · have h := (pivot_comparisons hd hne d (q j) i x).1 hg
        simpa [Set.indicator, hg, hp', f] using h
      · simp [Set.indicator, hp', hg]
    _ = (∫⁻ x, Pᶜ.indicator (share F i) x ∂μ) + (∫⁻ x, (P \ G).indicator f x ∂μ) := by
      rw [lintegral_add_left ((measurable_share F i).indicator hP.compl)]
    _ ≤ _ := by
      refine add_le_add le_rfl (hf.trans ?_)
      apply lintegral_mono
      intro x
      change G.indicator f x ≤ captured F (price d (q j)) i x
      by_cases h : x ∈ G
      · rw [Set.indicator_of_mem h]
        exact (pivot_comparisons hd hne d (q j) i x).2 h
      · rw [Set.indicator_of_notMem h]
        exact bot_le

theorem missed_bound (hp : ProductLaw μ) (hd : Downward F) (hne : F.Nonempty)
    (d : Bool) (q : ℕ → ι → ℝ)
    (hq : ∀ j i, μ (good d i (q j i)) = ENNReal.ofReal (Pricing.scale (j+1)))
    (i : ι) (k : ℕ) :
    (∫⁻ x, (prev d q i k)ᶜ.indicator (share F i) x ∂μ) ≤
      ∑ j ∈ Finset.range k, ∫⁻ x, captured F (price d (q j)) i x ∂μ := by
  induction k with
  | zero => simp [prev]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    exact (step_bound hp hd hne d q hq i j).trans (add_le_add ih le_rfl)

/-- Continuity of each seller CDF and each reflected buyer CDF. -/
def ContinuousMarginals (μ : Measure (Profile ι)) : Prop :=
  ∀ d i, Continuous (fun t => (μ (good d i t)).toReal)

def NonnegativeTypes (μ : Measure (Profile ι)) : Prop :=
  ∀ᵐ x ∂μ, ∀ a, 0 ≤ x a

def TradeFloor (μ : Measure (Profile ι)) (r : ℝ) : Prop :=
  ∀ i, ENNReal.ofReal r ≤ μ {x | cost x i ≤ value x i}

theorem some_upper_cut {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (X : Ω → ℝ) {c : ℝ} (hc : c < 1) :
    ∃ t : ℝ, c < (ν {x | X x ≤ t}).toReal := by
  let A := fun n : ℕ => {x | X x ≤ (n : ℝ)}
  have hm : Monotone A := by
    intro m n h x hx
    exact le_trans (show X x ≤ (m : ℝ) from hx) (Nat.cast_le.mpr h)
  have hu : (⋃ n, A n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (X x)
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  have hl : Filter.Tendsto (fun n => ν (A n)) Filter.atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [hu, measure_univ, Function.comp_def] using
      (tendsto_measure_iUnion_atTop (μ := ν) hm)
  by_contra! h
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c := by
    apply le_of_tendsto' hl
    intro n
    have he := ENNReal.ofReal_le_ofReal (h (n : ℝ))
    rw [ENNReal.ofReal_toReal (measure_ne_top ν _)] at he
    exact he
  exact (not_le_of_gt (ENNReal.ofReal_lt_one.mpr hc)) hle

/-- The CDF thresholds are derived for arbitrary continuous marginals,
    including those having gaps in their supports. -/
theorem exists_cut {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (X : Ω → ℝ) (hm : Measurable X)
    (hc : Continuous (fun t => (ν {x | X x ≤ t}).toReal))
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∃ t : ℝ, ν {x | X x ≤ t} = ENNReal.ofReal c := by
  obtain ⟨a, ha⟩ := some_upper_cut ν (fun x => -X x) (show 1 - c < 1 by linarith)
  obtain ⟨b, hb⟩ := some_upper_cut ν X hc₁
  have hd : Disjoint {x | X x ≤ -a-1} {x | -X x ≤ a} := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    change X x ≤ -a-1 at hx
    change -X x ≤ a at hy
    linarith
  have hsum : ν {x | X x ≤ -a-1} + ν {x | -X x ≤ a} ≤ 1 := by
    rw [← measure_union hd (measurableSet_le hm.neg measurable_const)]
    exact (measure_mono (μ := ν) (Set.subset_univ _)).trans_eq measure_univ
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hsum
  rw [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
    ENNReal.toReal_one] at hreal
  have hlo : (ν {x | X x ≤ -a-1}).toReal ≤ c := by linarith
  have hab : -a-1 ≤ b := by
    by_contra! h
    have hs : {x | X x ≤ b} ⊆ {x | X x ≤ -a-1} :=
      fun _ hx => le_trans hx h.le
    exact (not_le_of_gt hb) ((ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hs)).trans hlo)
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hc.continuousOn
    (show c ∈ Set.Icc (ν {x | X x ≤ -a-1}).toReal (ν {x | X x ≤ b}).toReal from ⟨hlo, hb.le⟩)
  refine ⟨t, ?_⟩
  exact (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm.trans (congrArg ENNReal.ofReal ht)

theorem scale_bounds (j : ℕ) :
    0 < Pricing.scale (j+1) ∧ Pricing.scale (j+1) < 1 := by
  unfold Pricing.scale
  constructor
  · positivity
  · exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero j)

theorem quantile_grid (hc : ContinuousMarginals μ) (d : Bool) :
    ∃ q : ℕ → ι → ℝ, ∀ j i, μ (good d i (q j i)) =
      ENNReal.ofReal (Pricing.scale (j+1)) := by
  have h : ∀ j i, ∃ t, μ (good d i t) = ENNReal.ofReal (Pricing.scale (j+1)) :=
    fun j i => exists_cut μ (score d i) (measurable_score d i) (hc d i)
      (scale_bounds j).1 (scale_bounds j).2
  exact ⟨fun j i => (h j i).choose, fun j i => (h j i).choose_spec⟩

theorem grid_price_nonneg (hn : NonnegativeTypes μ) (d : Bool) (q : ℕ → ι → ℝ)
    (hq : ∀ j i, μ (good d i (q j i)) = ENNReal.ofReal (Pricing.scale (j+1)))
    (j : ℕ) (i : ι) : 0 ≤ price d (q j) i := by
  unfold NonnegativeTypes at hn
  have hm := hq j i
  obtain ⟨hpos, hlt⟩ := scale_bounds j
  by_contra! h
  cases d
  · have he : good false i (q j i) =ᵐ[μ] (∅ : Set (Profile ι)) := by
      filter_upwards [hn] with x hx
      have hxi := hx (false,i)
      change q j i < 0 at h
      exact iff_of_false (not_le_of_gt (h.trans_le hxi)) (Set.notMem_empty x)
    rw [measure_congr he, measure_empty] at hm
    exact (ENNReal.ofReal_pos.mpr hpos).ne hm
  · have he : good true i (q j i) =ᵐ[μ] (Set.univ : Set (Profile ι)) := by
      filter_upwards [hn] with x hx
      have hxi := hx (true,i)
      change -q j i < 0 at h
      have hg : -x (true,i) ≤ q j i := by linarith
      exact iff_of_true hg (Set.mem_univ x)
    rw [measure_congr he, measure_univ] at hm
    exact (ENNReal.ofReal_lt_one.mpr hlt).ne hm.symm

/-- The common separator follows from the trade probability alone. -/
theorem separator {r : ℝ} (hr : TradeFloor μ r) {k : ℕ}
    (hk : Pricing.scale (k+1) < r / 2)
    (u l : ℕ → ι → ℝ)
    (hu : ∀ j i, μ (good true i (u j i)) = ENNReal.ofReal (Pricing.scale (j+1)))
    (hl : ∀ j i, μ (good false i (l j i)) = ENNReal.ofReal (Pricing.scale (j+1)))
    (i : ι) : l k i ≤ -u k i := by
  by_contra! h
  have hs : {x | cost x i ≤ value x i} ⊆ good true i (u k i) ∪ good false i (l k i) := by
    intro x hx
    change x (false,i) ≤ x (true,i) at hx
    change -x (true,i) ≤ u k i ∨ x (false,i) ≤ l k i
    by_cases hb : -x (true,i) ≤ u k i
    · exact Or.inl hb
    · right
      linarith
  have ht := (hr i).trans ((measure_mono hs).trans (measure_union_le _ _))
  have hpos := (scale_bounds k).1.le
  rw [hu, hl, ← ENNReal.ofReal_add hpos hpos] at ht
  have hr' : 0 ≤ r := by linarith
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal hr', ENNReal.toReal_ofReal (add_nonneg hpos hpos)] at hreal
  linarith

theorem item_reduction (hp : ProductLaw μ) (hd : Downward F) (hne : F.Nonempty)
    {r : ℝ} (hr : TradeFloor μ r) {k : ℕ} (hk : Pricing.scale (k+1) < r / 2)
    (u l : ℕ → ι → ℝ)
    (hu : ∀ j i, μ (good true i (u j i)) = ENNReal.ofReal (Pricing.scale (j+1)))
    (hl : ∀ j i, μ (good false i (l j i)) = ENNReal.ofReal (Pricing.scale (j+1)))
    (i : ι) :
    (∫⁻ x, share F i x ∂μ) ≤
      (∑ j ∈ Finset.range (k+1), ∫⁻ x, captured F (price true (u j)) i x ∂μ) +
      ((∑ j ∈ Finset.range (k+1), ∫⁻ x, captured F (price false (l j)) i x ∂μ) +
        (∫⁻ x, captured F (price true (u k)) i x ∂μ)) := by
  let P := good true i (u k i)
  let Q := good false i (l k i)
  let C := captured F (price true (u k)) i
  have hP : MeasurableSet P := measurable_good _ _ _
  have hQ : MeasurableSet Q := measurable_good _ _ _
  calc
    _ ≤ ∫⁻ x, Pᶜ.indicator (share F i) x + (Qᶜ.indicator (share F i) x + C x) ∂μ := by
      apply lintegral_mono
      intro x
      change share F i x ≤ Pᶜ.indicator (share F i) x +
        (Qᶜ.indicator (share F i) x + C x)
      by_cases hb : x ∈ P
      · refine le_trans ?_ (le_add_of_nonneg_left bot_le)
        by_cases hs : x ∈ Q
        · have hcross : x ∈ crosses (price true (u k)) i := by
            change -x (true,i) ≤ u k i at hb
            change x (false,i) ≤ l k i at hs
            change x (false,i) ≤ -u k i ∧ -u k i ≤ x (true,i)
            exact ⟨hs.trans (separator hr hk u l hu hl i), by linarith⟩
          unfold C captured
          rw [Set.indicator_of_mem hcross]
          exact le_add_of_nonneg_left bot_le
        · rw [Set.indicator_of_mem (show x ∈ Qᶜ from hs)]
          exact le_add_of_nonneg_right bot_le
      · rw [Set.indicator_of_mem (show x ∈ Pᶜ from hb)]
        exact le_add_of_nonneg_right bot_le
    _ ≤ _ := by
      rw [lintegral_add_left ((measurable_share F i).indicator hP.compl),
        lintegral_add_left ((measurable_share F i).indicator hQ.compl)]
      exact add_le_add (missed_bound hp hd hne true u hu i (k+1))
        (add_le_add (missed_bound hp hd hne false l hl i (k+1)) le_rfl)

theorem sum_expectations {Ω α : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (f : α → Ω → ℝ≥0∞) (hf : ∀ a, Measurable (f a)) (D : Finset α) :
    (∫⁻ x, ∑ a ∈ D, f a x ∂ν) = ∑ a ∈ D, ∫⁻ x, f a x ∂ν := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a), ih]

def captureMean (μ : Measure (Profile ι)) (F : Menu ι) (p : ι → ℝ) :=
  ∫⁻ x, benchmark F p x ∂μ

theorem sum_captured (μ : Measure (Profile ι)) (F : Menu ι) (p : ι → ℝ) :
    (∑ i, ∫⁻ x, captured F p i x ∂μ) = captureMean μ F p :=
  (sum_expectations μ (captured F p) (measurable_captured F p) Finset.univ).symm

theorem sum_grid (μ : Measure (Profile ι)) (F : Menu ι) (p : ℕ → ι → ℝ) (m : ℕ) :
    (∑ i, ∑ j ∈ Finset.range m, ∫⁻ x, captured F (p j) i x ∂μ) =
      ∑ j ∈ Finset.range m, captureMean μ F (p j) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => sum_captured μ F (p j))

def ranks (r : ℝ) : ℕ := ⌈max 1 (Real.log (2/r) / Real.log 2)⌉₊

theorem ranks_weak {r : ℝ} (hr : 0 < r) : Pricing.scale (ranks r) ≤ r / 2 := by
  have hc : Real.log (2/r) / Real.log 2 ≤ (ranks r : ℝ) :=
    (le_max_right (1 : ℝ) _).trans (Nat.le_ceil _)
  have hx := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp hc
  have hp : 2 / r ≤ (2 : ℝ) ^ ranks r := by
    apply (Real.log_le_log_iff (by positivity : 0 < 2 / r)
      (by positivity : 0 < (2 : ℝ) ^ ranks r)).mp
    rw [Real.log_pow]
    exact hx
  have hs : Pricing.scale (ranks r) ≤ r / 2 := by
    rw [Pricing.scale, div_pow, one_pow,
      div_le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ ranks r) (by norm_num : (0 : ℝ) < 2),
      one_mul, mul_comm r]
    exact (div_le_iff₀ hr).mp hp
  exact hs

theorem ranks_bound {r : ℝ} (hr : 0 < r) : Pricing.scale (ranks r + 1) < r / 2 := by
  have hs := ranks_weak hr
  linarith only [hs, Pricing.scale_step (ranks r), (scale_bounds (ranks r)).1]

def reductionFactor (r : ℝ) : ℕ := 2 * (ranks r + 1) + 1

/-- Quantile reduction to one vector of fixed common prices. The benchmark
    still uses the efficient set and is not yet the posted allocation. -/
theorem quantile_reduction (hp : ProductLaw μ) (hc : ContinuousMarginals μ)
    (hn : NonnegativeTypes μ) (hd : Downward F) (hne : F.Nonempty)
    {r : ℝ} (hr : 0 < r) (ht : TradeFloor μ r) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧
      (∫⁻ x, firstBest F x ∂μ) ≤ (reductionFactor r : ℝ≥0∞) * captureMean μ F p := by
  classical
  obtain ⟨u, hu⟩ := quantile_grid hc true
  obtain ⟨l, hl⟩ := quantile_grid hc false
  let k := ranks r
  let B := fun j => price true (u j)
  let S := fun j => price false (l j)
  let D := Finset.range (k+1)
  let V := D.image B ∪ D.image S
  have hb : ∀ j ∈ D, B j ∈ V := fun j hj =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem B hj)
  have hs : ∀ j ∈ D, S j ∈ V := fun j hj =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem S hj)
  have hk : k ∈ D := Finset.mem_range.mpr (Nat.lt_succ_self k)
  obtain ⟨p, hv, hmax⟩ := Finset.exists_max_image V (captureMean μ F) ⟨B k, hb k hk⟩
  refine ⟨p, ?_, ?_⟩
  · rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact grid_price_nonneg hn true u hu j
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact grid_price_nonneg hn false l hl j
  have hgrid (g : ℕ → ι → ℝ) (hg : ∀ j ∈ D, g j ∈ V) :
      (∑ j ∈ D, captureMean μ F (g j)) ≤ ((k+1 : ℕ) : ℝ≥0∞) * captureMean μ F p := by
    calc
      _ ≤ ∑ _j ∈ D, captureMean μ F p := Finset.sum_le_sum (fun j hj => hmax _ (hg j hj))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, show D.card = k+1 from Finset.card_range _]
  have ht' :
      (∫⁻ x, firstBest F x ∂μ) ≤
        (∑ j ∈ D, captureMean μ F (B j)) +
        ((∑ j ∈ D, captureMean μ F (S j)) + captureMean μ F (B k)) := by
    simp_rw [firstBest_eq hd hne]
    rw [sum_expectations μ (share F) (measurable_share F)]
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => item_reduction hp hd hne ht (ranks_bound hr) u l hu hl i)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_grid μ F B (k+1),
      sum_grid μ F S (k+1), sum_captured μ F (B k)]
  refine ht'.trans ((add_le_add (hgrid B hb)
    (add_le_add (hgrid S hs) (hmax _ (hb k hk)))).trans ?_)
  change _ ≤ ((2 * (k+1) + 1 : ℕ) : ℝ≥0∞) * captureMean μ F p
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  exact le_of_eq (by ring)

end FE201.General



namespace FE201.General

open MeasureTheory
open scoped ENNReal Topology

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {F : Menu ι} {i : ι} {S : Finset ι}
variable {p q : ι → ℝ} {x y : Profile ι}
variable {μ : Measure (Profile ι)} [IsProbabilityMeasure μ]

/-! Ordinary continuous marginals and the actual minimum trade probability. -/

theorem prob_compl_sum {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {A : Set Ω} (ha : MeasurableSet A) :
    ν A + ν Aᶜ = 1 := by
  have hd : Disjoint A Aᶜ := Set.disjoint_left.mpr (fun _ hx hn => hn hx)
  rw [← measure_union hd ha.compl, Set.union_compl_self, measure_univ]

theorem cdf_no_atom {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (X : Ω → ℝ) (hm : Measurable X)
    (hc : Continuous (fun t => (ν {x | X x ≤ t}).toReal)) (t : ℝ) :
    ν {x | X x = t} = 0 := by
  let f := fun s : ℝ => (ν {x | X x ≤ s}).toReal
  let a := (ν {x | X x = t}).toReal
  have hsub : Set.Iio t ⊆ {s : ℝ | f s + a ≤ f t} := by
    intro s hs
    have hst : s < t := hs
    have hd : Disjoint {x | X x ≤ s} {x | X x = t} := by
      refine Set.disjoint_left.mpr ?_
      intro x hx he
      change X x ≤ s at hx
      change X x = t at he
      linarith
    have hsum : ν {x | X x ≤ s} + ν {x | X x = t} ≤ ν {x | X x ≤ t} := by
      rw [← measure_union hd (hm (measurableSet_singleton t))]
      apply measure_mono
      intro x hx
      rcases hx with hx | hx
      · exact le_trans hx hst.le
      · exact (show X x = t from hx).le
    have h := ENNReal.toReal_mono (measure_ne_top ν _) hsum
    rw [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at h
    exact h
  have hclosed : IsClosed {s : ℝ | f s + a ≤ f t} :=
    isClosed_le (hc.add continuous_const) continuous_const
  have ht : t ∈ closure (Set.Iio t) := by
    rw [closure_Iio]
    exact (le_refl t)
  have hle : f t + a ≤ f t := closure_minimal hsub hclosed ht
  have hz : a = 0 := le_antisymm (by linarith only [hle]) ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_toReal (measure_ne_top ν {x | X x = t})).symm.trans
    ((congrArg ENNReal.ofReal hz).trans ENNReal.ofReal_zero)

/-- Continuity is imposed on the ordinary, unreflected real CDFs. -/
def ContinuousCDF (μ : Measure (Profile ι)) : Prop :=
  ∀ a, Continuous (fun t => (μ {x | x a ≤ t}).toReal)

theorem oriented_continuity (hc : ContinuousCDF μ) : ContinuousMarginals μ := by
  intro d i
  cases d
  · exact hc (false, i)
  · have he : (fun t => (μ (good true i t)).toReal) =
        fun t => 1 - (μ {x | x (true, i) ≤ -t}).toReal := by
      funext t
      let A := {x : Profile ι | x (true, i) ≤ -t}
      have hz := cdf_no_atom μ (fun x => x (true, i)) (measurable_pi_apply _)
        (hc (true, i)) (-t)
      have hne : ∀ᵐ x ∂μ, x (true, i) ≠ -t := by
        rw [ae_iff]
        simpa only [ne_eq, not_not] using hz
      have hae : good true i t =ᵐ[μ] Aᶜ := by
        filter_upwards [hne] with x hx
        change -x (true, i) ≤ t ↔ ¬ x (true, i) ≤ -t
        constructor
        · intro h h'
          apply hx
          linarith
        · intro h
          linarith
      have ha : MeasurableSet A :=
        measurableSet_le (measurable_pi_apply (true, i)) measurable_const
      have hreal := congrArg ENNReal.toReal (prob_compl_sum (ν := μ) ha)
      rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
        ENNReal.toReal_one] at hreal
      rw [measure_congr hae]
      change (μ Aᶜ).toReal = 1 - (μ A).toReal
      linarith only [hreal]
    rw [he]
    exact continuous_const.sub ((hc (true, i)).comp continuous_id.neg)

def tradeRate (μ : Measure (Profile ι)) (i : ι) : ℝ :=
  (μ {x | cost x i ≤ value x i}).toReal

theorem minimum_item [Nonempty ι] (ν : Measure (Profile ι)) :
    ∃ i, ∀ j, tradeRate ν i ≤ tradeRate ν j := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (tradeRate ν)
    Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

def minimumRate [Nonempty ι] (ν : Measure (Profile ι)) : ℝ :=
  tradeRate ν (minimum_item ν).choose

theorem minimumRate_spec [Nonempty ι] (ν : Measure (Profile ι)) :
    (∃ i, tradeRate ν i = minimumRate ν) ∧ ∀ i, minimumRate ν ≤ tradeRate ν i :=
  ⟨⟨(minimum_item ν).choose, rfl⟩, (minimum_item ν).choose_spec⟩

theorem minimum_floor [Nonempty ι] : TradeFloor μ (minimumRate μ) := by
  intro i
  refine (ENNReal.ofReal_le_ofReal ((minimumRate_spec μ).2 i)).trans_eq ?_
  exact ENNReal.ofReal_toReal (measure_ne_top μ _)

/-! A fixed common price and the lower envelope over all buyer maximizers. -/

def response (F : Menu ι) (q b : ι → ℝ) (A : Finset ι) : Finset ι :=
  best (restrictTo F A) b q

theorem measurable_available (F : Menu ι) (q : ι → ℝ) (S : Finset ι) :
    MeasurableSet {x : Profile ι | S ∈ restrictTo F (accepts q (cost x))} := by
  refine finite_test (fun x : Profile ι => accepts q (cost x)) ?_
    (fun A => S ∈ restrictTo F A)
  intro i
  simp only [mem_accepts]
  exact measurableSet_le (measurable_cost i) measurable_const

theorem measurable_posted (F : Menu ι) (q : ι → ℝ) (S : Finset ι) :
    MeasurableSet {x : Profile ι | Posted F q (value x) (cost x) S} := by
  have he : {x : Profile ι | Posted F q (value x) (cost x) S} =
      {x | S ∈ restrictTo F (accepts q (cost x))} ∩ ⋂ T : Finset ι,
        ({x | T ∈ restrictTo F (accepts q (cost x))}ᶜ ∪
          {x | surplus (value x) q T ≤ surplus (value x) q S}) := by
    ext x
    simp only [Set.mem_setOf_eq, Posted, Maximizes, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
  rw [he]
  have hm := measurable_surplus value (fun _ : Profile ι => q) measurable_value
    (fun _ => measurable_const)
  exact (measurable_available F q S).inter (MeasurableSet.iInter fun T =>
    (measurable_available F q T).compl.union (measurableSet_le (hm T) (hm S)))

/-- A response is defined at every availability history. The buyer sees
    her own values and the set of accepting sellers. -/
def CommonPost (F : Menu ι) (q : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧
  (∀ S, buyerPayment q S = ∑ i, sellerReceipt q S i) ∧
  (∀ b A, Maximizes (restrictTo F A) b q (response F q b A)) ∧
  (∀ S, MeasurableSet {x : Profile ι |
    response F q (value x) (accepts q (cost x)) = S}) ∧
  (∀ b s S, Posted F q b s S → S ∈ F ∧ S ⊆ accepts q s ∧
    0 ≤ surplus b q S ∧ ∀ i ∈ S, 0 ≤ q i - s i)

theorem common_post (hd : Downward F) (hne : F.Nonempty) (hq : ∀ i, 0 ≤ q i) :
    CommonPost F q := by
  refine ⟨hq, strong_budget_balance q, ?_, ?_, ?_⟩
  · intro b A
    exact best_spec ⟨∅, empty_mem_restrictTo (hd.empty_of_nonempty hne) A⟩ b q
  · intro S
    exact measurable_best_event (fun x => restrictTo F (accepts q (cost x)))
      value (fun _ => q) (measurable_available F q) measurable_value
      (fun _ => measurable_const) (fun T => T = S)
  · intro b s S h
    have hm : Maximizes (restrictTo F (accepts q s)) b q S := h
    obtain ⟨h1, h2⟩ := mem_restrictTo.mp hm.1
    exact ⟨h1, h2, h.individual_rationality hd⟩

def realized (Y : Profile ι → Finset ι) (x : Profile ι) : ℝ≥0∞ :=
  ENNReal.ofReal (surplus (value x) (cost x) (Y x))

theorem measurable_realized {Y : Profile ι → Finset ι}
    (hY : ∀ S, MeasurableSet {x | Y x = S}) : Measurable (realized Y) := by
  intro A hA
  have he : realized Y ⁻¹' A = ⋃ S : Finset ι, {x | Y x = S} ∩
      ((fun x => ENNReal.ofReal (surplus (value x) (cost x) S)) ⁻¹' A) := by
    ext x
    simp [realized]
  rw [he]
  exact MeasurableSet.iUnion fun S => (hY S).inter
    ((measurable_surplus value cost measurable_value measurable_cost S).ennreal_ofReal hA)

/-- The pointwise guarantee lets a single deterministic price vector work
    simultaneously for all maximizing choices. -/
def guarantee (F : Menu ι) (q : ι → ℝ) (x : Profile ι) : ℝ≥0∞ := by
  classical
  exact ⨅ S : Finset ι, if Posted F q (value x) (cost x) S then
    ENNReal.ofReal (surplus (value x) (cost x) S) else ⊤

theorem measurable_guarantee (F : Menu ι) (q : ι → ℝ) :
    Measurable (guarantee F q) := by
  classical
  unfold guarantee
  refine Measurable.iInf fun S => ?_
  exact Measurable.ite (measurable_posted F q S)
    (measurable_surplus value cost measurable_value measurable_cost S).ennreal_ofReal
    measurable_const

theorem guarantee_le (h : Posted F q (value x) (cost x) S) :
    guarantee F q x ≤ ENNReal.ofReal (surplus (value x) (cost x) S) := by
  classical
  unfold guarantee
  refine iInf_le_of_le S ?_
  simp [h]

theorem le_guarantee {a : ℝ≥0∞}
    (h : ∀ S, Posted F q (value x) (cost x) S →
      a ≤ ENNReal.ofReal (surplus (value x) (cost x) S)) :
    a ≤ guarantee F q x := by
  classical
  unfold guarantee
  apply le_iInf
  intro S
  by_cases hS : Posted F q (value x) (cost x) S
  · simpa [hS] using h S hS
  · simp [hS]

theorem utility_le_guarantee (hd : Downward F)
    (hS : S ∈ restrictTo F (accepts q (cost x))) :
    ENNReal.ofReal (surplus (value x) q S) ≤ guarantee F q x := by
  apply le_guarantee
  intro T hT
  have hm : Maximizes (restrictTo F (accepts q (cost x))) (value x) q T := hT
  apply ENNReal.ofReal_le_ofReal
  rw [← surplus_split (value x) q (cost x) T]
  have hs : 0 ≤ surplus q (cost x) T :=
    Finset.sum_nonneg (hT.individual_rationality hd).2
  exact (hm.2 S hS).trans (le_add_of_nonneg_right hs)

def meanGain (ν : Measure (Profile ι)) (F : Menu ι) (q : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, guarantee F q x ∂ν

theorem meanGain_le (ν : Measure (Profile ι)) {Y : Profile ι → Finset ι}
    (hY : ∀ x, Posted F q (value x) (cost x) (Y x)) :
    meanGain ν F q ≤ ∫⁻ x, realized Y x ∂ν :=
  lintegral_mono (fun x => guarantee_le (hY x))

/-! Split the captured first-best set at the common price. -/

def matched (F : Menu ι) (p : ι → ℝ) (x : Profile ι) : Finset ι :=
  (efficient F x).filter fun i => cost x i ≤ p i ∧ p i ≤ value x i

@[simp] theorem mem_matched : i ∈ matched F p x ↔
    i ∈ efficient F x ∧ cost x i ≤ p i ∧ p i ≤ value x i := by
  simp only [matched, Finset.mem_filter]

theorem matched_feasible (hd : Downward F) (hne : F.Nonempty) :
    matched F p x ∈ F :=
  hd (best_spec hne (value x) (cost x)).1 (Finset.filter_subset _ _)

theorem matched_gain (F : Menu ι) (p : ι → ℝ) (x : Profile ι) :
    benchmark F p x = ENNReal.ofReal (surplus (value x) (cost x) (matched F p x)) := by
  have hn : ∀ i ∈ matched F p x, 0 ≤ value x i - cost x i := by
    intro i hi
    obtain ⟨_, h1, h2⟩ := mem_matched.mp hi
    exact sub_nonneg.mpr (h1.trans h2)
  have hf : Finset.univ.filter (fun i => i ∈ matched F p x) = matched F p x := by
    ext i
    simp
  unfold benchmark surplus
  rw [ENNReal.ofReal_sum_of_nonneg hn, ← hf, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h1 : cost x i ≤ p i <;> by_cases h2 : p i ≤ value x i <;>
    by_cases h3 : i ∈ efficient F x <;>
    simp [captured, crosses, share, Set.indicator, h1, h2, h3]

def sellerPortion (F : Menu ι) (p : ι → ℝ) (x : Profile ι) : ℝ≥0∞ :=
  ENNReal.ofReal (surplus p (cost x) (matched F p x))

def sellerMean (ν : Measure (Profile ι)) (F : Menu ι) (p : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, sellerPortion F p x ∂ν

theorem split_capture (hd : Downward F) (hne : F.Nonempty)
    (p : ι → ℝ) (x : Profile ι) :
    benchmark F p x ≤ guarantee F p x + sellerPortion F p x := by
  have hS : matched F p x ∈ restrictTo F (accepts p (cost x)) := by
    refine mem_restrictTo.mpr ⟨matched_feasible hd hne, ?_⟩
    intro i hi
    exact mem_accepts.mpr (mem_matched.mp hi).2.1
  have hb : 0 ≤ surplus (value x) p (matched F p x) :=
    Finset.sum_nonneg fun _ hi => sub_nonneg.mpr (mem_matched.mp hi).2.2
  have hs : 0 ≤ surplus p (cost x) (matched F p x) :=
    Finset.sum_nonneg fun _ hi => sub_nonneg.mpr (mem_matched.mp hi).2.1
  rw [matched_gain, ← surplus_split (value x) p (cost x) (matched F p x),
    ENNReal.ofReal_add hb hs]
  exact add_le_add (utility_le_guarantee hd hS) le_rfl

theorem capture_le (ν : Measure (Profile ι)) (hd : Downward F) (hne : F.Nonempty)
    (p : ι → ℝ) : captureMean ν F p ≤ meanGain ν F p + sellerMean ν F p := by
  unfold captureMean meanGain sellerMean
  rw [← lintegral_add_left (measurable_guarantee F p)]
  exact lintegral_mono (split_capture hd hne p)

theorem seller_finite (hn : NonnegativeTypes μ) (hp : ∀ i, 0 ≤ p i) (F : Menu ι) :
    sellerMean μ F p ≠ ⊤ := by
  have hc : sellerMean μ F p ≤
      ∫⁻ _x : Profile ι, ENNReal.ofReal (∑ i, p i) ∂μ := by
    unfold sellerMean
    apply lintegral_mono_ae
    unfold NonnegativeTypes at hn
    filter_upwards [hn] with x hx
    change ENNReal.ofReal (surplus p (cost x) (matched F p x)) ≤
      ENNReal.ofReal (∑ i, p i)
    apply ENNReal.ofReal_le_ofReal
    unfold surplus
    calc
      _ ≤ ∑ i ∈ matched F p x, p i :=
        Finset.sum_le_sum (fun i _ => sub_le_self _ (hx (false, i)))
      _ ≤ ∑ i, p i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => hp i)
  rw [lintegral_const, measure_univ, mul_one] at hc
  exact (hc.trans_lt ENNReal.ofReal_lt_top).ne

/-! A common discount recovers the seller contributions in one interval. -/

def discount (p : ι → ℝ) (t : ℝ) (i : ι) := max 0 (p i - t)

theorem discount_spec (hx : ∀ a, 0 ≤ x a) {t : ℝ}
    (hb : p i ≤ value x i) (ht : t ≤ p i - cost x i) :
    cost x i ≤ discount p t i ∧ t ≤ value x i - discount p t i := by
  have hs : cost x i ≤ p i - t := by linarith only [ht]
  have h0 : 0 ≤ p i - t := (hx (false, i)).trans hs
  rw [discount, max_eq_right h0]
  exact ⟨hs, by linarith only [hb]⟩

def lowerItems (p : ι → ℝ) (x : Profile ι) (t : ℝ) (D : Finset ι) :=
  D.filter fun i => p i - cost x i < t

def upperItems (p : ι → ℝ) (x : Profile ι) (t : ℝ) (D : Finset ι) :=
  D.filter fun i => t ≤ p i - cost x i

@[simp] theorem mem_lowerItems {t : ℝ} {D : Finset ι} :
    i ∈ lowerItems p x t D ↔ i ∈ D ∧ p i - cost x i < t := by
  simp only [lowerItems, Finset.mem_filter]

@[simp] theorem mem_upperItems {t : ℝ} {D : Finset ι} :
    i ∈ upperItems p x t D ↔ i ∈ D ∧ t ≤ p i - cost x i := by
  simp only [upperItems, Finset.mem_filter]

def belowAmount (F : Menu ι) (p : ι → ℝ) (t : ℝ) (x : Profile ι) : ℝ≥0∞ :=
  ENNReal.ofReal (surplus p (cost x) (lowerItems p x t (matched F p x)))

theorem seller_partition {D : Finset ι} (hD : D ⊆ matched F p x) (t : ℝ) :
    ENNReal.ofReal (surplus p (cost x) D) ≤ belowAmount F p t x +
      ENNReal.ofReal (surplus p (cost x) (upperItems p x t D)) := by
  have hpos : ∀ i ∈ D, 0 ≤ p i - cost x i :=
    fun _ hi => sub_nonneg.mpr (mem_matched.mp (hD hi)).2.1
  have hs : surplus p (cost x) D = surplus p (cost x) (lowerItems p x t D) +
      surplus p (cost x) (upperItems p x t D) := by
    unfold surplus lowerItems upperItems
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases lt_or_ge (p i - cost x i) t with h | h
    · simp [h, not_le_of_gt h]
    · simp [h, not_lt_of_ge h]
  have hl : 0 ≤ surplus p (cost x) (lowerItems p x t D) :=
    Finset.sum_nonneg fun i hi => hpos i (mem_lowerItems.mp hi).1
  have hu : 0 ≤ surplus p (cost x) (upperItems p x t D) :=
    Finset.sum_nonneg fun i hi => hpos i (mem_upperItems.mp hi).1
  rw [hs, ENNReal.ofReal_add hl hu]
  unfold belowAmount
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
  unfold surplus
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro i hi
    obtain ⟨hiD, ht⟩ := mem_lowerItems.mp hi
    exact mem_lowerItems.mpr ⟨hD hiD, ht⟩
  · intro i hi _
    exact sub_nonneg.mpr (mem_matched.mp (mem_lowerItems.mp hi).1).2.1

theorem below_small (F : Menu ι) (p : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : Profile ι) :
    belowAmount F p t x ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * t) := by
  unfold belowAmount surplus
  apply ENNReal.ofReal_le_ofReal
  let D := lowerItems p x t (matched F p x)
  calc
    _ ≤ ∑ _i ∈ D, t := Finset.sum_le_sum fun _ hi => (mem_lowerItems.mp hi).2.le
    _ ≤ ∑ _i : ι, t := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => ht)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem double_below (hd : Downward F) (hne : F.Nonempty) (hx : ∀ a, 0 ≤ x a)
    (p : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    belowAmount F p (2*t) x ≤ belowAmount F p t x +
      (guarantee F (discount p t) x + guarantee F (discount p t) x) := by
  let D := lowerItems p x (2*t) (matched F p x)
  let U := upperItems p x t D
  have hD : D ⊆ matched F p x := Finset.filter_subset _ _
  have hU : U ⊆ D := Finset.filter_subset _ _
  have hv (j : ι) (hj : j ∈ U) :
      cost x j ≤ discount p t j ∧ t ≤ value x j - discount p t j :=
    discount_spec hx (mem_matched.mp (hD (hU hj))).2.2 (mem_upperItems.mp hj).2
  have hfeas : U ∈ restrictTo F (accepts (discount p t) (cost x)) := by
    refine mem_restrictTo.mpr ⟨hd (matched_feasible hd hne)
      (Finset.Subset.trans hU hD), ?_⟩
    intro j hj
    exact mem_accepts.mpr (hv j hj).1
  have hutil : 0 ≤ surplus (value x) (discount p t) U :=
    Finset.sum_nonneg fun j hj => ht.trans (hv j hj).2
  have hw : surplus p (cost x) U ≤ surplus (value x) (discount p t) U +
      surplus (value x) (discount p t) U := by
    unfold surplus
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro j hj
    linarith only [(mem_lowerItems.mp (hU hj)).2, (hv j hj).2]
  refine (seller_partition hD t).trans (add_le_add le_rfl ?_)
  refine (ENNReal.ofReal_le_ofReal hw).trans ?_
  rw [ENNReal.ofReal_add hutil hutil]
  exact add_le_add (utility_le_guarantee hd hfeas) (utility_le_guarantee hd hfeas)

def amount (L : ℝ) (j : ℕ) := (2 : ℝ)^j * L

theorem below_grid (hd : Downward F) (hne : F.Nonempty) (hn : NonnegativeTypes μ)
    {L : ℝ} (hL : 0 ≤ L) (p : ι → ℝ) (M : ℝ≥0∞) (m : ℕ)
    (hm : ∀ j, j < m → meanGain μ F (discount p (amount L j)) ≤ M) :
    (∫⁻ x, belowAmount F p (amount L m) x ∂μ) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ)*L) + (m : ℝ≥0∞)*(M+M) := by
  induction m with
  | zero =>
    have he : amount L 0 = L := by simp [amount]
    rw [he, Nat.cast_zero, zero_mul, add_zero]
    calc
      _ ≤ ∫⁻ _x : Profile ι, ENNReal.ofReal ((Fintype.card ι : ℝ)*L) ∂μ :=
        lintegral_mono (below_small F p hL)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  | succ m ih =>
    let t := amount L m
    let q := discount p t
    have ht : 0 ≤ t := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m) hL
    have he : amount L (m+1) = 2*t := by
      dsimp only [t, amount]
      rw [pow_succ]
      ring
    have hq : meanGain μ F q ≤ M := hm m (Nat.lt_succ_self m)
    have hprev := ih (fun j hj => hm j (Nat.lt_succ_of_lt hj))
    rw [he]
    calc
      _ ≤ ∫⁻ x, guarantee F q x + (guarantee F q x + belowAmount F p t x) ∂μ := by
        apply lintegral_mono_ae
        unfold NonnegativeTypes at hn
        filter_upwards [hn] with x hx
        change belowAmount F p (2*t) x ≤
          guarantee F q x + (guarantee F q x + belowAmount F p t x)
        refine (double_below hd hne hx p ht).trans_eq ?_
        rw [add_comm (belowAmount F p t x), add_assoc]
      _ = meanGain μ F q + (meanGain μ F q + ∫⁻ x, belowAmount F p t x ∂μ) := by
        unfold meanGain
        rw [lintegral_add_left (measurable_guarantee F q),
          lintegral_add_left (measurable_guarantee F q)]
      _ ≤ M + (M + (ENNReal.ofReal ((Fintype.card ι : ℝ)*L) +
          (m : ℝ≥0∞)*(M+M))) := add_le_add hq (add_le_add hq hprev)
      _ = _ := by rw [Nat.cast_succ]; ring

/-! The large-contribution price. An excluding bundle depends only on
    the other items, even though the efficient allocation need not. -/

def itemBlock (i : ι) : Set (Bool × ι) := {a | a.2 = i}

def competitor (F : Menu ι) (q : ι → ℝ) (t : ℝ) (i : ι) : Set (Profile ι) :=
  ⋃ S : Finset ι, {x | S ∈ restrictTo F (accepts q (cost x)) ∧
    i ∉ S ∧ t ≤ surplus (value x) q S}

theorem measurable_competitor (F : Menu ι) (q : ι → ℝ) (t : ℝ) (i : ι) :
    MeasurableSet (competitor F q t i) := by
  unfold competitor
  apply MeasurableSet.iUnion
  intro S
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [hi, not_false_eq_true, true_and]
    exact (measurable_available F q S).inter (measurableSet_le measurable_const
      (measurable_surplus value (fun _ : Profile ι => q) measurable_value
        (fun _ => measurable_const) S))

theorem competitor_uses (F : Menu ι) (q : ι → ℝ) (t : ℝ) (i : ι) :
    Uses (itemBlock i)ᶜ (competitor F q t i) := by
  have h : ∀ x y : Profile ι, (∀ a ∈ (itemBlock i)ᶜ, x a = y a) →
      x ∈ competitor F q t i → y ∈ competitor F q t i := by
    intro x y hxy hx
    simp only [competitor, Set.mem_iUnion, Set.mem_setOf_eq] at hx ⊢
    obtain ⟨S, hS, hi, ht⟩ := hx
    have hoff (j : ι) (hj : j ∈ S) (d : Bool) : x (d, j) = y (d, j) := by
      apply hxy
      change j ≠ i
      intro he
      subst j
      exact hi hj
    have he : surplus (value x) q S = surplus (value y) q S := by
      unfold surplus
      refine Finset.sum_congr rfl ?_
      intro j hj
      unfold value
      rw [hoff j hj true]
    refine ⟨S, mem_restrictTo.mpr ⟨(mem_restrictTo.mp hS).1, ?_⟩, hi, ht.trans_eq he⟩
    intro j hj
    apply mem_accepts.mpr
    unfold cost
    rw [← hoff j hj false]
    exact mem_accepts.mp ((mem_restrictTo.mp hS).2 hj)
  intro x y hxy
  exact ⟨h x y hxy, h y x (fun a ha => (hxy a ha).symm)⟩

def qualifies (F : Menu ι) (p : ι → ℝ) (t : ℝ) (i : ι) : Set (Profile ι) :=
  {x | {i} ∈ F ∧ p i ≤ value x i ∧ t ≤ p i - cost x i}

def tailWeight (F : Menu ι) (p : ι → ℝ) (t : ℝ) (i : ι) : Profile ι → ℝ≥0∞ :=
  (qualifies F p t i).indicator (fun x => ENNReal.ofReal (p i - cost x i))

theorem measurable_tailWeight (F : Menu ι) (p : ι → ℝ) (t : ℝ) (i : ι) :
    Measurable (tailWeight F p t i) := by
  have hc : Measurable (fun x : Profile ι => p i - cost x i) :=
    measurable_const.sub (measurable_cost i)
  refine hc.ennreal_ofReal.indicator ?_
  by_cases h : {i} ∈ F
  · simp only [qualifies, h, true_and]
    exact (measurableSet_le measurable_const (measurable_value i)).inter
      (measurableSet_le measurable_const hc)
  · simp [qualifies, h]

theorem tailWeight_local (F : Menu ι) (p : ι → ℝ) (t : ℝ) (i : ι)
    (h : ∀ a ∈ itemBlock i, x a = y a) :
    tailWeight F p t i x = tailWeight F p t i y := by
  simp only [tailWeight, qualifies, Set.indicator, Set.mem_setOf_eq, value, cost,
    h (true, i) rfl, h (false, i) rfl]

/-- Efficient membership has been removed before factoring expectations. -/
theorem seller_tail (hd : Downward F) (hne : F.Nonempty) (p : ι → ℝ) (t : ℝ)
    (x : Profile ι) :
    sellerPortion F p x ≤ (∑ i, tailWeight F p t i x) + belowAmount F p t x := by
  let U := upperItems p x t (matched F p x)
  have hU : U ⊆ matched F p x := Finset.filter_subset _ _
  have hpos : ∀ i ∈ U, 0 ≤ p i - cost x i :=
    fun _ hi => sub_nonneg.mpr (mem_matched.mp (hU hi)).2.1
  have hrefl : matched F p x ⊆ matched F p x := fun _ hi => hi
  rw [add_comm]
  refine (seller_partition hrefl t).trans (add_le_add le_rfl ?_)
  change ENNReal.ofReal (surplus p (cost x) U) ≤ ∑ i, tailWeight F p t i x
  unfold surplus
  rw [ENNReal.ofReal_sum_of_nonneg hpos]
  calc
    _ = ∑ i ∈ U, tailWeight F p t i x := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hs : {i} ∈ F := hd (matched_feasible hd hne)
        (Finset.singleton_subset_iff.mpr (hU hi))
      have he : x ∈ qualifies F p t i :=
        ⟨hs, (mem_matched.mp (hU hi)).2.2, (mem_upperItems.mp hi).2⟩
      rw [tailWeight, Set.indicator_of_mem he]
    _ ≤ ∑ i, tailWeight F p t i x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => bot_le)

def guarded (F : Menu ι) (p : ι → ℝ) (t : ℝ) (i : ι) : Profile ι → ℝ≥0∞ :=
  (competitor F (discount p t) t i)ᶜ.indicator (tailWeight F p t i)

theorem measurable_guarded (F : Menu ι) (p : ι → ℝ) (t : ℝ) (i : ι) :
    Measurable (guarded F p t i) :=
  (measurable_tailWeight F p t i).indicator
    (measurable_competitor F (discount p t) t i).compl

theorem guarded_le (hd : Downward F) (hx : ∀ a, 0 ≤ x a) (p : ι → ℝ) (t : ℝ) :
    (∑ i, guarded F p t i x) ≤ guarantee F (discount p t) x := by
  apply le_guarantee
  intro S hS
  have hm : Maximizes (restrictTo F (accepts (discount p t) (cost x)))
      (value x) (discount p t) S := hS
  have hn : ∀ i ∈ S, 0 ≤ value x i - cost x i := by
    intro i hi
    obtain ⟨h1, h2⟩ := hS.item_bounds hd hi
    exact sub_nonneg.mpr (h1.trans h2)
  have hf : Finset.univ.filter (fun i => i ∈ S) = S := by
    ext i
    simp
  rw [surplus, ENNReal.ofReal_sum_of_nonneg hn, ← hf, Finset.sum_filter]
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases hc : x ∈ competitor F (discount p t) t i
  · simp [guarded, Set.indicator, hc]
  by_cases he : x ∈ qualifies F p t i
  · have he' : {i} ∈ F ∧ p i ≤ value x i ∧ t ≤ p i - cost x i := he
    have ha := discount_spec hx he'.2.1 he'.2.2
    have hi : i ∈ S := by
      by_contra hmiss
      apply hc
      have hk : {i} ∈ restrictTo F (accepts (discount p t) (cost x)) :=
        mem_restrictTo.mpr ⟨he'.1, Finset.singleton_subset_iff.mpr (mem_accepts.mpr ha.1)⟩
      have hmt := hm.2 _ hk
      rw [surplus, Finset.sum_singleton] at hmt
      simp only [competitor, Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨S, hm.1, hmiss, ha.2.trans hmt⟩
    rw [if_pos hi, guarded,
      Set.indicator_of_mem (show x ∈ (competitor F (discount p t) t i)ᶜ from hc),
      tailWeight, Set.indicator_of_mem he]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub he'.2.1 le_rfl)
  · simp [guarded, tailWeight, Set.indicator, he, hc]

theorem competitor_markov (ν : Measure (Profile ι)) (hd : Downward F)
    (q : ι → ℝ) (t : ℝ) (i : ι) :
    ν (competitor F q t i) * ENNReal.ofReal t ≤ meanGain ν F q := by
  let B := competitor F q t i
  have hb : MeasurableSet B := measurable_competitor F q t i
  calc
    _ = ∫⁻ x, B.indicator (fun _ => ENNReal.ofReal t) x ∂ν := by
      rw [lintegral_indicator hb, lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]
    _ ≤ meanGain ν F q := by
      unfold meanGain
      apply lintegral_mono
      intro x
      change B.indicator (fun _ => ENNReal.ofReal t) x ≤ guarantee F q x
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        simp only [B, competitor, Set.mem_iUnion, Set.mem_setOf_eq] at hx
        obtain ⟨S, hs, _, ht⟩ := hx
        exact (ENNReal.ofReal_le_ofReal ht).trans (utility_le_guarantee hd hs)
      · rw [Set.indicator_of_notMem hx]
        exact bot_le

/-- If the posted guarantee is below half the discount, the probability
    of having no excluding competitor is at least one half. -/
theorem tail_vs_guard (hp : ProductLaw μ) (hd : Downward F) (p : ι → ℝ) (t : ℝ)
    (hsmall : meanGain μ F (discount p t) + meanGain μ F (discount p t) <
      ENNReal.ofReal t) (i : ι) :
    (∫⁻ x, tailWeight F p t i x ∂μ) ≤
      (∫⁻ x, guarded F p t i x ∂μ) + (∫⁻ x, guarded F p t i x ∂μ) := by
  let B := competitor F (discount p t) t i
  have hb : MeasurableSet B := measurable_competitor F (discount p t) t i
  have hs := prob_compl_sum (ν := μ) hb
  have hm : μ B ≤ μ Bᶜ := by
    by_contra! hlt
    apply (not_le_of_gt hsmall)
    have hu := competitor_markov μ hd (discount p t) t i
    calc
      _ = (μ B + μ Bᶜ) * ENNReal.ofReal t := by rw [hs, one_mul]
      _ ≤ (μ B + μ B) * ENNReal.ofReal t :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl hlt.le) bot_le
      _ ≤ _ := by rw [add_mul]; exact add_le_add hu hu
  have hloc : Uses (itemBlock i)ᶜ Bᶜ := by
    intro x y hxy
    exact not_congr (competitor_uses F (discount p t) t i x y hxy)
  have hi : (∫⁻ x, guarded F p t i x ∂μ) =
      μ Bᶜ * ∫⁻ x, tailWeight F p t i x ∂μ := by
    refine independent_gate hp (J := (itemBlock i)ᶜ) hb.compl hloc
      (measurable_tailWeight F p t i) ?_
    intro x y hxy
    rw [compl_compl] at hxy
    exact tailWeight_local F p t i hxy
  rw [hi]
  calc
    _ = (μ B + μ Bᶜ) * ∫⁻ x, tailWeight F p t i x ∂μ := by rw [hs, one_mul]
    _ ≤ (μ Bᶜ + μ Bᶜ) * ∫⁻ x, tailWeight F p t i x ∂μ :=
      mul_le_mul_of_nonneg_right (add_le_add hm le_rfl) bot_le
    _ = _ := add_mul _ _ _

theorem tail_estimate (hp : ProductLaw μ) (hd : Downward F) (hn : NonnegativeTypes μ)
    (p : ι → ℝ) (t : ℝ)
    (hsmall : meanGain μ F (discount p t) + meanGain μ F (discount p t) <
      ENNReal.ofReal t) :
    (∫⁻ x, ∑ i, tailWeight F p t i x ∂μ) ≤
      meanGain μ F (discount p t) + meanGain μ F (discount p t) := by
  have ho : (∫⁻ x, ∑ i, guarded F p t i x ∂μ) ≤ meanGain μ F (discount p t) := by
    unfold meanGain
    apply lintegral_mono_ae
    unfold NonnegativeTypes at hn
    filter_upwards [hn] with x hx
    exact guarded_le hd hx p t
  rw [sum_expectations μ (guarded F p t) (measurable_guarded F p t)] at ho
  rw [sum_expectations μ (tailWeight F p t) (measurable_tailWeight F p t)]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => tail_vs_guard hp hd p t hsmall i)
  rw [Finset.sum_add_distrib] at h
  exact h.trans (add_le_add ho ho)

theorem sum_measurable {Ω α : Type*} [MeasurableSpace Ω]
    (f : α → Ω → ℝ≥0∞) (hf : ∀ a, Measurable (f a)) (D : Finset α) :
    Measurable (fun x => ∑ a ∈ D, f a x) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert a D ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a).add ih

/-! Deterministic selection among the discount levels. -/

def levels (n : ℕ) : ℕ := ⌈max 1 (Real.log (2 * (n : ℝ)) / Real.log 2)⌉₊

theorem levels_pow {n : ℕ} (hn : 0 < n) :
    2 * (n : ℝ) ≤ (2 : ℝ) ^ levels n := by
  have hc : Real.log (2 * (n : ℝ)) / Real.log 2 ≤ (levels n : ℝ) :=
    (le_max_right (1 : ℝ) _).trans (Nat.le_ceil _)
  have hx := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp hc
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (Real.log_le_log_iff (by positivity : 0 < 2 * (n : ℝ))
    (by positivity : 0 < (2 : ℝ) ^ levels n)).mp
  rw [Real.log_pow]
  exact hx

def sellerFactor (n : ℕ) : ℕ := 4 * (levels n + 1)

/-- Use the expected seller contribution of the captured efficient set
    itself to set the scale. This quantity is finite even for unbounded
    buyer values. The last discount is at least this expectation. -/
theorem seller_recovery [Nonempty ι] (hp : ProductLaw μ) (hn : NonnegativeTypes μ)
    (hd : Downward F) (hne : F.Nonempty) (hp₀ : ∀ i, 0 ≤ p i) :
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ sellerMean μ F p ≤
      (sellerFactor (Fintype.card ι) : ℝ≥0∞) * meanGain μ F q := by
  let n := Fintype.card ι
  let m := levels n
  let a := sellerMean μ F p
  have hfin : a ≠ ⊤ := seller_finite hn hp₀ F
  have hnp : 0 < n := Fintype.card_pos
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hnp
  let L := a.toReal / (2 * (n : ℝ))
  have hL : 0 ≤ L := div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hid : 2 * (n : ℝ) * L = a.toReal := by
    rw [mul_comm (2 * (n : ℝ)) L]
    exact div_mul_cancel₀ _ (by positivity)
  let Q := fun j => discount p (amount L j)
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image (Finset.range (m+1))
    (fun j => meanGain μ F (Q j)) ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m)⟩
  let M := meanGain μ F (Q j)
  have hbest : ∀ k, k ≤ m → meanGain μ F (Q k) ≤ M := by
    intro k hk
    exact hmax k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨Q j, fun _ => le_max_left _ _, ?_⟩
  change a ≤ ((4 * (m+1) : ℕ) : ℝ≥0∞) * M
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  by_cases hbig : a ≤ M + M
  · calc
      _ ≤ M + M := hbig
      _ ≤ M + M + (4 * (m : ℝ≥0∞) + 2) * M := le_add_of_nonneg_right bot_le
      _ = _ := by ring
  let T := amount L m
  have ht : a ≤ ENNReal.ofReal T := by
    calc
      a = ENNReal.ofReal (2 * (n : ℝ) * L) := by rw [hid, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (levels_pow hnp) hL)
  have hstrict : meanGain μ F (discount p T) + meanGain μ F (discount p T) <
      ENNReal.ofReal T :=
    (add_le_add (hbest m le_rfl) (hbest m le_rfl)).trans_lt
      ((lt_of_not_ge hbig).trans_le ht)
  have hlow := below_grid hd hne hn hL p M m (fun k hk => hbest k hk.le)
  have htail := (tail_estimate hp hd hn p T hstrict).trans
    (add_le_add (hbest m le_rfl) (hbest m le_rfl))
  let e := ENNReal.ofReal ((n : ℝ)*L)
  have he : e + e = a := by
    have hnl : 0 ≤ (n : ℝ)*L := mul_nonneg hnr.le hL
    unfold e
    rw [← ENNReal.ofReal_add hnl hnl, ← two_mul, ← mul_assoc, hid,
      ENNReal.ofReal_toReal hfin]
  have ha : e + e ≤ e + ((m : ℝ≥0∞)*(M+M) + (M+M)) := by
    calc
      e + e = a := he
      _ ≤ ∫⁻ x, (∑ i, tailWeight F p T i x) + belowAmount F p T x ∂μ :=
        lintegral_mono (seller_tail hd hne p T)
      _ = (∫⁻ x, ∑ i, tailWeight F p T i x ∂μ) +
          (∫⁻ x, belowAmount F p T x ∂μ) := by
        rw [lintegral_add_left (sum_measurable (tailWeight F p T)
          (measurable_tailWeight F p T) Finset.univ)]
      _ ≤ (M+M) + (e + (m : ℝ≥0∞)*(M+M)) := add_le_add htail hlow
      _ = _ := by ac_rfl
  have hh := (ENNReal.add_le_add_iff_left
    (show e ≠ ⊤ from ENNReal.ofReal_ne_top)).mp ha
  calc
    a = e + e := he.symm
    _ ≤ ((m : ℝ≥0∞)*(M+M) + (M+M)) +
        ((m : ℝ≥0∞)*(M+M) + (M+M)) := add_le_add hh hh
    _ = _ := by ring

/-- Explicit logarithmic factor for the full menu. Both logarithmic
    quantities are floored at one before taking their ceilings. -/
def generalFactor (r : ℝ) (n : ℕ) : ℕ := reductionFactor r * (1 + sellerFactor n)

theorem full_menu_bound [Nonempty ι] (hp : ProductLaw μ) (hc : ContinuousMarginals μ)
    (hn : NonnegativeTypes μ) (hd : Downward F) (hne : F.Nonempty)
    {r : ℝ} (hr : 0 < r) (ht : TradeFloor μ r) :
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧
      (∫⁻ x, firstBest F x ∂μ) ≤
        (generalFactor r (Fintype.card ι) : ℝ≥0∞) * meanGain μ F q := by
  obtain ⟨p, hp₀, hred⟩ := quantile_reduction hp hc hn hd hne hr ht
  obtain ⟨q, hq₀, hs⟩ := seller_recovery hp hn hd hne hp₀
  obtain ⟨w, hw, h1, h2⟩ : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      meanGain μ F p ≤ meanGain μ F w ∧ meanGain μ F q ≤ meanGain μ F w := by
    rcases le_total (meanGain μ F p) (meanGain μ F q) with h | h
    · exact ⟨q, hq₀, h, le_rfl⟩
    · exact ⟨p, hp₀, le_rfl, h⟩
  refine ⟨w, hw, ?_⟩
  calc
    _ ≤ (reductionFactor r : ℝ≥0∞) * captureMean μ F p := hred
    _ ≤ (reductionFactor r : ℝ≥0∞) * (meanGain μ F p + sellerMean μ F p) :=
      mul_le_mul_of_nonneg_left (capture_le μ hd hne p) bot_le
    _ ≤ (reductionFactor r : ℝ≥0∞) * (meanGain μ F w +
        (sellerFactor (Fintype.card ι) : ℝ≥0∞) * meanGain μ F w) :=
      mul_le_mul_of_nonneg_left
        (add_le_add h1 (hs.trans (mul_le_mul_of_nonneg_left h2 bot_le))) bot_le
    _ = _ := by
      unfold generalFactor
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- General downward-closed branch for the minimum trade probability.
    The full menu is retained. The same prices work for every maximizing
    purchase rule, including the measurable response in `CommonPost`. -/
theorem arbitrary_downward_closed [Nonempty ι] (hp : ProductLaw μ)
    (hc : ContinuousCDF μ) (hn : NonnegativeTypes μ) (hd : Downward F)
    (hne : F.Nonempty) (hr : 0 < minimumRate μ) :
    ∃ q : ι → ℝ, CommonPost F q ∧
      ∀ Y : Profile ι → Finset ι, (∀ x, Posted F q (value x) (cost x) (Y x)) →
        (∫⁻ x, firstBest F x ∂μ) ≤
          (generalFactor (minimumRate μ) (Fintype.card ι) : ℝ≥0∞) *
            ∫⁻ x, realized Y x ∂μ := by
  obtain ⟨q, hq, hbound⟩ := full_menu_bound hp (oriented_continuity hc) hn hd hne
    hr minimum_floor
  refine ⟨q, common_post hd hne hq, ?_⟩
  intro Y hY
  exact hbound.trans (mul_le_mul_of_nonneg_left (meanGain_le μ hY) bot_le)

end FE201.General



namespace FE201.General

open MeasureTheory
open scoped ENNReal Topology

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {F H : Menu ι} {i : ι} {x y : Profile ι}
variable {μ : Measure (Profile ι)} [IsProbabilityMeasure μ]

/-! Selectable families. First construct a price and an ex ante retention
    probability for each coordinate. All expectations below are nonnegative
    extended expectations, including those of unbounded buyer values. -/

def chosenSet (F : Menu ι) (i : ι) : Set (Profile ι) :=
  {x | i ∈ efficient F x}

def incidence (ν : Measure (Profile ι)) (F : Menu ι) (i : ι) : ℝ≥0∞ :=
  ν (chosenSet F i)

theorem measurable_chosenSet (F : Menu ι) (i : ι) : MeasurableSet (chosenSet F i) := by
  refine measurable_best_event (fun _ => F) value cost ?_ measurable_value
    measurable_cost (fun S => i ∈ S)
  intro S
  by_cases h : S ∈ F <;> simp [h]

theorem share_gate (F : Menu ι) (i : ι) :
    share F i = (chosenSet F i).indicator
      (fun x => ENNReal.ofReal (value x i - cost x i)) := rfl

def hit (i : ι) (p : ℝ) : Set (Profile ι) :=
  {x | cost x i ≤ p ∧ p ≤ value x i}

def hitValue (i : ι) (p : ℝ) : Profile ι → ℝ≥0∞ :=
  (hit i p).indicator (fun x => ENNReal.ofReal (value x i - cost x i))

def gross (ν : Measure (Profile ι)) (i : ι) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, hitValue i p x ∂ν

theorem measurable_hit (i : ι) (p : ℝ) : MeasurableSet (hit i p) :=
  (measurableSet_le (measurable_cost i) measurable_const).inter
    (measurableSet_le measurable_const (measurable_value i))

theorem measurable_hitValue (i : ι) (p : ℝ) : Measurable (hitValue i p) :=
  ((measurable_value i).sub (measurable_cost i)).ennreal_ofReal.indicator
    (measurable_hit i p)

theorem uses_hit (i : ι) (p : ℝ) : Uses (itemBlock i) (hit i p) := by
  intro x y h
  simp only [hit, Set.mem_setOf_eq, cost, value, h (false,i) rfl, h (true,i) rfl]

theorem hitValue_local (i : ι) (p : ℝ)
    (h : ∀ a ∈ itemBlock i, x a = y a) : hitValue i p x = hitValue i p y := by
  simp only [hitValue, hit, Set.indicator, Set.mem_setOf_eq, cost, value,
    h (false,i) rfl, h (true,i) rfl]

theorem positive_hit_price (hn : NonnegativeTypes μ) {p : ℝ}
    (h : 0 < μ (hit i p)) : 0 ≤ p := by
  by_contra! hneg
  have he : hit i p =ᵐ[μ] (∅ : Set (Profile ι)) := by
    unfold NonnegativeTypes at hn
    filter_upwards [hn] with x hx
    have hm : x ∉ hit i p := by
      intro ht
      have hs : cost x i ≤ p := ht.1
      exact (not_le_of_gt (hneg.trans_le (hx (false,i)))) hs
    exact iff_of_false hm (Set.notMem_empty x)
  rw [measure_congr he, measure_empty] at h
  exact (lt_irrefl _ h)

def oppositeValue (d : Bool) (i : ι) (x : Profile ι) : ℝ :=
  -score (!d) i x

theorem oriented_gain (d : Bool) (i : ι) (x : Profile ι) :
    oppositeValue d i x - score d i x = value x i - cost x i := by
  cases d <;> simp [oppositeValue, score, orient, value, cost] <;> ring

theorem hit_orient_iff (d : Bool) (i : ι) (t : ℝ) (x : Profile ι) :
    x ∈ hit i (orient d t) ↔ score d i x ≤ t ∧ t ≤ oppositeValue d i x := by
  cases d
  · simp [hit, score, orient, value, cost, oppositeValue]
  · change x (false,i) ≤ -t ∧ -t ≤ x (true,i) ↔
      -x (true,i) ≤ t ∧ t ≤ -x (false,i)
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem hit_rectangle (d : Bool) (i : ι) (t : ℝ) :
    hit i (orient d t) = good d i t ∩ good (!d) i (-t) := by
  ext x
  rw [hit_orient_iff]
  change score d i x ≤ t ∧ t ≤ -score (!d) i x ↔
    score d i x ≤ t ∧ score (!d) i x ≤ -t
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem other_coordinate (d : Bool) (i : ι) :
    (!d,i) ∈ ({(d,i)} : Set (Bool × ι))ᶜ := by
  cases d <;> simp

theorem other_good_uses (d : Bool) (i : ι) (t : ℝ) :
    Uses ({(d,i)} : Set (Bool × ι))ᶜ (good (!d) i t) := by
  intro x y h
  simp only [good, score, Set.mem_setOf_eq, h (!d,i) (other_coordinate d i)]

theorem rectangle_measure (hp : ProductLaw μ) (d : Bool) (i : ι) (L t : ℝ) :
    μ (good d i L ∩ good (!d) i (-t)) = μ (good d i L) * μ (good (!d) i (-t)) :=
  hp {(d,i)} _ _ (measurable_good _ _ _) (measurable_good _ _ _)
    (uses_good _ _ _) (other_good_uses _ _ _)

theorem hit_measure (hp : ProductLaw μ) (d : Bool) (i : ι) (t : ℝ) :
    μ (hit i (orient d t)) = μ (good d i t) * μ (good (!d) i (-t)) := by
  rw [hit_rectangle, rectangle_measure hp]

theorem continuous_hit (hp : ProductLaw μ) (hc : ContinuousMarginals μ)
    (d : Bool) (i : ι) : Continuous (fun t => (μ (hit i (orient d t))).toReal) := by
  have he : (fun t => (μ (hit i (orient d t))).toReal) =
      fun t => (μ (good d i t)).toReal * (μ (good (!d) i (-t))).toReal := by
    funext t
    rw [hit_measure hp, ENNReal.toReal_mul]
  rw [he]
  exact (hc d i).mul ((hc (!d) i).comp continuous_id.neg)

theorem good_mono (d : Bool) (i : ι) {L U : ℝ} (h : L ≤ U) :
    good d i L ⊆ good d i U := by
  intro x hx
  exact le_trans (show score d i x ≤ L from hx) h

/-- The part of the efficient gain above a cutoff in oriented coordinates.
    The two orientations cover the whole gain when their cutoffs overlap. -/
def residue (F : Menu ι) (d : Bool) (i : ι) (t : ℝ) : Profile ι → ℝ≥0∞ :=
  (chosenSet F i).indicator (fun x =>
    ENNReal.ofReal (oppositeValue d i x - max t (score d i x)))

def rowValue (d : Bool) (i : ι) (t : ℝ) (x : Profile ι) : ℝ≥0∞ :=
  ENNReal.ofReal (oppositeValue d i x - t)

theorem measurable_rowValue (d : Bool) (i : ι) (t : ℝ) :
    Measurable (rowValue d i t) :=
  ((measurable_score (!d) i).neg.sub measurable_const).ennreal_ofReal

theorem rowValue_local (d : Bool) (i : ι) (t : ℝ)
    (h : ∀ a ∈ ({(d,i)} : Set (Bool × ι))ᶜ, x a = y a) :
    rowValue d i t x = rowValue d i t y := by
  simp only [rowValue, oppositeValue, score, h (!d,i) (other_coordinate d i)]

theorem residue_le_share (F : Menu ι) (d : Bool) (i : ι) (t : ℝ) (x : Profile ι) :
    residue F d i t x ≤ share F i x := by
  rw [residue, share_gate]
  by_cases h : x ∈ chosenSet F i
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ← oriented_gain d i x]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (le_max_right _ _) _)
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

theorem residue_le_row (F : Menu ι) (d : Bool) (i : ι) (t : ℝ) (x : Profile ι) :
    residue F d i t x ≤ rowValue d i t x := by
  rw [residue]
  by_cases h : x ∈ chosenSet F i
  · rw [Set.indicator_of_mem h]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (le_max_left _ _) _)
  · rw [Set.indicator_of_notMem h]
    exact bot_le

theorem residue_full (F : Menu ι) (d : Bool) (i : ι) (t : ℝ) (x : Profile ι)
    (hx : x ∉ good d i t) : share F i x = residue F d i t x := by
  have ht : t ≤ score d i x := (lt_of_not_ge (show ¬ score d i x ≤ t from hx)).le
  rw [residue, share_gate]
  by_cases h : x ∈ chosenSet F i
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, max_eq_right ht,
      oriented_gain]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

theorem real_split {a b c : ℝ} (hb : 0 ≤ b) (h : a ≤ b + c) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal c := by
  rcases le_total 0 c with hc | hc
  · rw [← ENNReal.ofReal_add hb hc]
    exact ENNReal.ofReal_le_ofReal h
  · exact (ENNReal.ofReal_le_ofReal (h.trans (add_le_of_nonpos_right hc))).trans
      (le_add_of_nonneg_right bot_le)

/-- Moving a cutoff by a distance costs at most the efficient inclusion
    probability times that distance. This needs no independence of inclusion. -/
theorem residue_shift (ν : Measure (Profile ι)) (F : Menu ι) (d : Bool) (i : ι)
    {L t : ℝ} (hlt : L ≤ t) :
    (∫⁻ x, residue F d i L x ∂ν) ≤ incidence ν F i * ENNReal.ofReal (t-L) +
      ∫⁻ x, residue F d i t x ∂ν := by
  let A := chosenSet F i
  have ha : MeasurableSet A := measurable_chosenSet F i
  calc
    _ ≤ ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal (t-L)) x +
        residue F d i t x ∂ν := by
      apply lintegral_mono
      intro x
      change residue F d i L x ≤
        A.indicator (fun _ => ENNReal.ofReal (t-L)) x + residue F d i t x
      by_cases hx : x ∈ A
      · have hx' : x ∈ chosenSet F i := hx
        simp only [residue, Set.indicator_of_mem hx', Set.indicator_of_mem hx]
        have hm : max t (score d i x) ≤ t-L + max L (score d i x) := by
          apply max_le
          · linarith only [le_max_left L (score d i x)]
          · linarith only [hlt, le_max_right L (score d i x)]
        exact real_split (sub_nonneg.mpr hlt) (by linarith only [hm])
      · have hx' : x ∉ chosenSet F i := hx
        rw [residue, Set.indicator_of_notMem hx']
        exact bot_le
    _ = _ := by
      rw [lintegral_add_left (measurable_const.indicator ha), lintegral_indicator ha,
        lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        mul_comm]
      rfl

/-- The gain of the favorable rectangle covers the opposite marginal's
    surplus above the price. -/
theorem row_covered (hp : ProductLaw μ) (d : Bool) (i : ι) (t : ℝ) :
    μ (good d i t) * (∫⁻ x, rowValue d i t x ∂μ) ≤ gross μ i (orient d t) := by
  have he := independent_gate hp (measurable_good d i t) (uses_good d i t)
    (measurable_rowValue d i t) (fun x y h => rowValue_local d i t h)
  rw [← he]
  unfold gross
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ good d i t
  · rw [Set.indicator_of_mem hx]
    by_cases ho : t ≤ oppositeValue d i x
    · have hg := (hit_orient_iff d i t x).mpr ⟨hx,ho⟩
      rw [hitValue, Set.indicator_of_mem hg, ← oriented_gain d i x]
      exact ENNReal.ofReal_le_ofReal
        (sub_le_sub_left (show score d i x ≤ t from hx) _)
    · have hz : rowValue d i t x = 0 :=
        ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (lt_of_not_ge ho).le)
      rw [hz]
      exact bot_le
  · rw [Set.indicator_of_notMem hx]
    exact bot_le

/-- The price also recovers the displacement of the cutoff. The ratio of
    marginal probabilities, rather than the ratio of prices, is bounded. -/
theorem displacement_covered (hp : ProductLaw μ) (d : Bool) (i : ι) {L t : ℝ}
    (hlt : L ≤ t) (hm : μ (good d i t) ≤ μ (good d i L) + μ (good d i L)) :
    μ (hit i (orient d t)) * ENNReal.ofReal (t-L) ≤
      gross μ i (orient d t) + gross μ i (orient d t) := by
  let A := good d i L ∩ good (!d) i (-t)
  have ha : MeasurableSet A := (measurable_good _ _ _).inter (measurable_good _ _ _)
  have hlo : μ A * ENNReal.ofReal (t-L) ≤ gross μ i (orient d t) := by
    calc
      _ = ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal (t-L)) x ∂μ := by
        rw [lintegral_indicator ha, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter, mul_comm]
      _ ≤ _ := by
        unfold gross
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ A
        · have hs : score d i x ≤ L := hx.1
          have hb : score (!d) i x ≤ -t := hx.2
          have ho : t ≤ oppositeValue d i x := by
            unfold oppositeValue
            linarith only [hb]
          have hg := (hit_orient_iff d i t x).mpr ⟨hs.trans hlt,ho⟩
          rw [Set.indicator_of_mem hx, hitValue, Set.indicator_of_mem hg,
            ← oriented_gain d i x]
          exact ENNReal.ofReal_le_ofReal (sub_le_sub ho hs)
        · rw [Set.indicator_of_notMem hx]
          exact bot_le
  unfold A at hlo
  rw [rectangle_measure hp] at hlo
  rw [hit_measure hp]
  calc
    _ ≤ ((μ (good d i L) + μ (good d i L)) * μ (good (!d) i (-t))) *
        ENNReal.ofReal (t-L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm bot_le) bot_le
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact add_le_add hlo hlo

theorem residue_row_bound (hp : ProductLaw μ) (F : Menu ι) (d : Bool) (i : ι)
    (t : ℝ) {V : Set (Profile ι)} (hv : MeasurableSet V) (hu : Uses {(d,i)} V)
    (hm : μ V ≤ μ (good d i t) + μ (good d i t))
    (f : Profile ι → ℝ≥0∞) (hout : ∀ x, x ∉ V → share F i x ≤ f x) :
    (∫⁻ x, residue F d i t x ∂μ) ≤
      (gross μ i (orient d t) + gross μ i (orient d t)) + ∫⁻ x, f x ∂μ := by
  have he := independent_gate hp hv hu (measurable_rowValue d i t)
    (fun x y h => rowValue_local d i t h)
  calc
    _ ≤ ∫⁻ x, V.indicator (rowValue d i t) x + f x ∂μ := by
      apply lintegral_mono
      intro x
      change residue F d i t x ≤ V.indicator (rowValue d i t) x + f x
      by_cases hx : x ∈ V
      · rw [Set.indicator_of_mem hx]
        exact (residue_le_row F d i t x).trans (le_add_of_nonneg_right bot_le)
      · rw [Set.indicator_of_notMem hx, zero_add]
        exact (residue_le_share F d i t x).trans (hout x hx)
    _ = μ V * (∫⁻ x, rowValue d i t x ∂μ) + ∫⁻ x, f x ∂μ := by
      rw [lintegral_add_left ((measurable_rowValue d i t).indicator hv), he]
    _ ≤ _ := by
      refine add_le_add ((mul_le_mul_of_nonneg_right hm bot_le).trans ?_) le_rfl
      rw [add_mul]
      exact add_le_add (row_covered hp d i t) (row_covered hp d i t)

/-- Crossing probability need not be monotone in the price. The intermediate
    value theorem only uses continuity and the two endpoint comparisons. -/
theorem interpolate_hit (hp : ProductLaw μ) (hc : ContinuousMarginals μ)
    (d : Bool) (i : ι) {L U : ℝ} (hlu : L ≤ U) {m : ℝ≥0∞} (hm : m ≠ ⊤)
    (hu : μ (hit i (orient d U)) ≤ m) :
    ∃ t : ℝ, L ≤ t ∧ t ≤ U ∧ μ (hit i (orient d t)) ≤ m ∧
      (t = L ∨ μ (hit i (orient d t)) = m) := by
  by_cases hL : μ (hit i (orient d L)) ≤ m
  · exact ⟨L, le_rfl, hlu, hL, Or.inl rfl⟩
  have hl' := ENNReal.toReal_mono (measure_ne_top μ _) (lt_of_not_ge hL).le
  have hu' := ENNReal.toReal_mono hm hu
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hlu (continuous_hit hp hc d i).neg.continuousOn
    (show -m.toReal ∈ Set.Icc (-(μ (hit i (orient d L))).toReal)
      (-(μ (hit i (orient d U))).toReal) from ⟨neg_le_neg hl', neg_le_neg hu'⟩)
  have he' : (μ (hit i (orient d t))).toReal = m.toReal := by
    change -(μ (hit i (orient d t))).toReal = -m.toReal at he
    linarith only [he]
  have heq : μ (hit i (orient d t)) = m := by
    have he'' := congrArg ENNReal.ofReal he'
    rw [ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_toReal hm] at he''
    exact he''
  exact ⟨t, ht.1, ht.2, heq.le, Or.inr heq⟩

theorem capped_fraction {u v : ℝ≥0∞} (hv : v ≠ ⊤) (h : u ≤ v) :
    ∃ a : ℝ≥0∞, a ≤ 1 ∧ a * v = u := by
  have hu : u ≠ ⊤ := (h.trans_lt (lt_top_iff_ne_top.mpr hv)).ne
  have hr := ENNReal.toReal_mono hv h
  have hs := Pricing.thin_spec (u := u.toReal) (q := v.toReal)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨ENNReal.ofReal (Pricing.thin u.toReal v.toReal), ?_, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal hs.2.1).trans_eq ENNReal.ofReal_one
  · calc
      _ = ENNReal.ofReal (Pricing.thin u.toReal v.toReal * v.toReal) := by
        rw [ENNReal.ofReal_mul hs.1, ENNReal.ofReal_toReal hv]
      _ = u := by rw [hs.2.2, min_eq_left hr, ENNReal.ofReal_toReal hu]

def Admissible (ν : Measure (Profile ι)) (F : Menu ι) (i : ι) (p : ℝ)
    (a : ℝ≥0∞) : Prop :=
  0 ≤ p ∧ a ≤ 1 ∧ a * ν (hit i p) ≤ incidence ν F i

def Recoverable (ν : Measure (Profile ι)) (F : Menu ι) (i : ι)
    (c w : ℝ≥0∞) : Prop :=
  ∃ (p : ℝ) (a : ℝ≥0∞), Admissible ν F i p a ∧ w ≤ c * (a * gross ν i p)

theorem accumulate {c d w v : ℝ≥0∞} (h : Recoverable μ F i c w)
    (hs : ∃ (p : ℝ) (a : ℝ≥0∞), Admissible μ F i p a ∧
      v ≤ w + d * (a * gross μ i p)) : Recoverable μ F i (c+d) v := by
  obtain ⟨p,a,hpa,hp⟩ := h
  obtain ⟨q,b,hqb,hq⟩ := hs
  rcases le_total (a * gross μ i p) (b * gross μ i q) with hle | hle
  · refine ⟨q,b,hqb,?_⟩
    rw [add_mul]
    exact hq.trans (add_le_add (hp.trans (mul_le_mul_of_nonneg_left hle bot_le)) le_rfl)
  · refine ⟨p,a,hpa,?_⟩
    rw [add_mul]
    exact hq.trans (add_le_add hp (mul_le_mul_of_nonneg_left hle bot_le))

/-- A single dyadic interval. For an interior price the crossing probability
    equals efficient inclusion. At the right endpoint we thin independently
    if crossing is too common. At the left endpoint no displacement is due. -/
theorem slab_price (hp : ProductLaw μ) (hc : ContinuousMarginals μ)
    (hn : NonnegativeTypes μ) (F : Menu ι) (d : Bool) (i : ι)
    (hi : 0 < incidence μ F i) {L U : ℝ} (hlu : L ≤ U) (hprice : 0 ≤ orient d L)
    {V : Set (Profile ι)} (hv : MeasurableSet V) (huse : Uses {(d,i)} V)
    (hsub : good d i U ⊆ V) (hsize : μ V ≤ μ (good d i L) + μ (good d i L))
    (f : Profile ι → ℝ≥0∞) (hout : ∀ x, x ∉ V → share F i x ≤ f x)
    (hend : μ (hit i (orient d U)) ≤ incidence μ F i ∨
      ∀ x, residue F d i U x ≤ f x) :
    ∃ (p : ℝ) (a : ℝ≥0∞), Admissible μ F i p a ∧
      (∫⁻ x, residue F d i L x ∂μ) ≤ (∫⁻ x, f x ∂μ) + 4 * (a * gross μ i p) := by
  have hrebate (t : ℝ) (a : ℝ≥0∞) (hlt : L ≤ t) (htu : t ≤ U)
      (he : t = L ∨ a * μ (hit i (orient d t)) = incidence μ F i) :
      incidence μ F i * ENNReal.ofReal (t-L) ≤
        a * gross μ i (orient d t) + a * gross μ i (orient d t) := by
    rcases he with he | he
    · subst t
      simp
    · have hmass : μ (good d i t) ≤ μ (good d i L) + μ (good d i L) :=
        (measure_mono (Set.Subset.trans (good_mono d i htu) hsub)).trans hsize
      rw [← he, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (displacement_covered hp d i hlt hmass) bot_le
  by_cases hu : μ (hit i (orient d U)) ≤ incidence μ F i
  · obtain ⟨t,hlt,htu,ht,he⟩ := interpolate_hit hp hc d i hlu
      (show incidence μ F i ≠ ⊤ from measure_ne_top μ _) hu
    have hnon : 0 ≤ orient d t := by
      rcases he with h | h
      · rw [h]
        exact hprice
      · exact positive_hit_price hn (h.symm ▸ hi)
    have hreb := hrebate t 1 hlt htu (by simpa only [one_mul] using he)
    have hmon := measure_mono (μ := μ) (good_mono d i hlt)
    have htop := residue_row_bound hp F d i t hv huse
      (hsize.trans (add_le_add hmon hmon)) f hout
    refine ⟨orient d t, 1, ⟨hnon,le_rfl,by simpa only [one_mul] using ht⟩,?_⟩
    refine (residue_shift μ F d i hlt).trans ((add_le_add hreb htop).trans ?_)
    exact le_of_eq (by ring)
  · have hlt := lt_of_not_ge hu
    obtain ⟨a,ha,he⟩ := capped_fraction (measure_ne_top μ _) hlt.le
    have hnon := positive_hit_price hn (hi.trans hlt)
    have hreb := hrebate U a hlu le_rfl (Or.inr he)
    have htop := lintegral_mono (μ := μ) (hend.resolve_left hu)
    refine ⟨orient d U, a, ⟨hnon,ha,he.le⟩,?_⟩
    let R := a * gross μ i (orient d U)
    calc
      _ ≤ (R+R) + (∫⁻ x, f x ∂μ) :=
        (residue_shift μ F d i hlu).trans (add_le_add hreb htop)
      _ ≤ (R+R) + (∫⁻ x, f x ∂μ) + (R+R) := le_add_of_nonneg_right bot_le
      _ = _ := by unfold R; ring

/-- At the unbounded end use finiteness of each realized type to find a
    finite endpoint with small crossing probability. No moment bound is used. -/
theorem low_crossing_endpoint (d : Bool) (i : ι) (L : ℝ) {m : ℝ≥0∞}
    (hm : m ≠ ⊤) (hm0 : 0 < m) :
    ∃ U : ℝ, L ≤ U ∧ μ (hit i (orient d U)) ≤ m := by
  have hm' : 0 < m.toReal := ENNReal.toReal_pos hm0.ne' hm
  obtain ⟨a,ha⟩ := some_upper_cut μ (oppositeValue d i)
    (show 1-m.toReal < 1 by linarith)
  let U := max L (a+1)
  let A := {x : Profile ι | oppositeValue d i x ≤ a}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_score (!d) i).neg measurable_const
  have hau : a < U := (show a < a+1 by linarith).trans_le (le_max_right _ _)
  have hd : Disjoint (hit i (orient d U)) A := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact (not_le_of_gt hau) (((hit_orient_iff d i U x).mp hx).2.trans hy)
  have hsum : μ (hit i (orient d U)) + μ A ≤ 1 := by
    rw [← measure_union hd hA]
    exact (measure_mono (μ := μ) (Set.subset_univ _)).trans_eq measure_univ
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top hsum
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ENNReal.toReal_one] at hr
  have he : (μ (hit i (orient d U))).toReal ≤ m.toReal := by
    change 1-m.toReal < (μ A).toReal at ha
    linarith only [hr,ha]
  have he' := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_toReal hm] at he'
  exact ⟨U,le_max_left _ _,he'⟩

end FE201.General


namespace FE201.General

open MeasureTheory
open scoped ENNReal Topology

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {F H : Menu ι} {i : ι} {C D : Finset ι} {p : ι → ℝ}
variable {μ : Measure (Profile ι)} [IsProbabilityMeasure μ]

/-! Recovering the two portions of the efficient gain. -/

theorem measurable_residue (F : Menu ι) (d : Bool) (i : ι) (t : ℝ) :
    Measurable (residue F d i t) := by
  have hm : Measurable (fun x => max t (score d i x)) := by
    simp only [max_def]
    exact Measurable.ite (measurableSet_le measurable_const (measurable_score d i))
      (measurable_score d i) measurable_const
  exact ((measurable_score (!d) i).neg.sub hm).ennreal_ofReal.indicator
    (measurable_chosenSet F i)

theorem grid_recovery (hp : ProductLaw μ) (hc : ContinuousMarginals μ)
    (hn : NonnegativeTypes μ) (hi : 0 < incidence μ F i)
    (d : Bool) (q : ℕ → ι → ℝ)
    (hq : ∀ j i, μ (good d i (q j i)) = ENNReal.ofReal (Pricing.scale (j+1)))
    (k : ℕ) :
    Recoverable μ F i (((k+1 : ℕ) : ℝ≥0∞) * 4)
      (∫⁻ x, residue F d i (q k i) x ∂μ) := by
  have hmass (j : ℕ) : μ (good d i (q j i)) + μ (good d i (q j i)) =
      ENNReal.ofReal (Pricing.scale j) := by
    have h := (scale_bounds j).1.le
    rw [hq, ← ENNReal.ofReal_add h h, ← two_mul, Pricing.scale_step]
  induction k with
  | zero =>
    obtain ⟨U,hu,hm⟩ := low_crossing_endpoint (μ := μ) d i (q 0 i)
      (show incidence μ F i ≠ ⊤ from measure_ne_top μ _) hi
    have hv : Uses {(d,i)} (Set.univ : Set (Profile ι)) := by
      intro x y _
      simp
    have hs : μ Set.univ ≤ μ (good d i (q 0 i)) + μ (good d i (q 0 i)) := by
      rw [hmass, measure_univ]
      simp [Pricing.scale]
    obtain ⟨w,a,ha,hw⟩ := slab_price hp hc hn F d i hi hu
      (grid_price_nonneg hn d q hq 0 i) MeasurableSet.univ hv (Set.subset_univ _) hs
      (fun _ => 0) (fun x hx => (hx (Set.mem_univ x)).elim) (Or.inl hm)
    refine ⟨w,a,ha,?_⟩
    simpa using hw
  | succ k ih =>
    have hle : q (k+1) i ≤ q k i := by
      by_contra! h
      have hmon := measure_mono (μ := μ) (good_mono d i h.le)
      rw [hq, hq] at hmon
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmon
      rw [ENNReal.toReal_ofReal (scale_bounds k).1.le,
        ENNReal.toReal_ofReal (scale_bounds (k+1)).1.le] at hr
      linarith only [hr, Pricing.scale_step (k+1), (scale_bounds (k+1)).1]
    have hs : μ (good d i (q k i)) ≤
        μ (good d i (q (k+1) i)) + μ (good d i (q (k+1) i)) := by
      exact ((hq k i).trans (hmass (k+1)).symm).le
    have hstep := slab_price hp hc hn F d i hi hle
      (grid_price_nonneg hn d q hq (k+1) i) (measurable_good d i (q k i))
      (uses_good d i (q k i)) (Set.Subset.refl _) hs (residue F d i (q k i))
      (fun x hx => (residue_full F d i (q k i) x hx).le) (Or.inr (fun _ => le_rfl))
    have he : (((k+1+1 : ℕ) : ℝ≥0∞) * 4) = ((k+1 : ℕ) : ℝ≥0∞) * 4 + 4 := by
      rw [Nat.cast_succ]
      ring
    rw [he]
    exact accumulate ih hstep

theorem share_two_sides (F : Menu ι) (i : ι) {L U : ℝ} (h : L ≤ -U)
    (x : Profile ι) :
    share F i x ≤ residue F false i L x + residue F true i U x := by
  by_cases hs : x ∈ good false i L
  · by_cases hb : x ∈ good true i U
    · by_cases hi : x ∈ chosenSet F i
      · change cost x i ≤ L at hs
        change -value x i ≤ U at hb
        simp only [share_gate, residue, Set.indicator_of_mem hi]
        change ENNReal.ofReal (value x i - cost x i) ≤
          ENNReal.ofReal (-(-value x i) - max L (cost x i)) +
          ENNReal.ofReal (-cost x i - max U (-value x i))
        rw [max_eq_left hs, max_eq_left hb]
        have hpos : 0 ≤ -(-value x i) - L := by linarith only [h,hb]
        exact real_split hpos (by linarith only [h])
      · rw [share_gate, Set.indicator_of_notMem hi]
        exact bot_le
    · exact (residue_full F true i U x hb).le.trans (le_add_of_nonneg_left bot_le)
  · exact (residue_full F false i L x hs).le.trans (le_add_of_nonneg_right bot_le)

/-- At the exact dyadic boundary, independence makes the union strictly
    smaller than the sum of the two favorable probabilities. -/
theorem closed_separator (hp : ProductLaw μ) {r : ℝ} (hr : 0 < r)
    (ht : TradeFloor μ r) {k : ℕ} (hk : Pricing.scale (k+1) ≤ r/2)
    {L U : ℝ} (hL : μ (good false i L) = ENNReal.ofReal (Pricing.scale (k+1)))
    (hU : μ (good true i U) = ENNReal.ofReal (Pricing.scale (k+1))) :
    L ≤ -U := by
  by_contra! h
  let A := good true i U
  let B := good false i L
  have ha : MeasurableSet A := measurable_good _ _ _
  have hb : MeasurableSet B := measurable_good _ _ _
  have hs : {x | cost x i ≤ value x i} ⊆ A ∪ (Aᶜ ∩ B) := by
    intro x hx
    by_cases hA : x ∈ A
    · exact Or.inl hA
    · refine Or.inr ⟨hA,?_⟩
      change cost x i ≤ value x i at hx
      change ¬ -value x i ≤ U at hA
      change cost x i ≤ L
      linarith only [h,hx,hA]
  have huse : Uses {(true,i)} Aᶜ := by
    intro x y hxy
    exact not_congr (uses_good true i U x y hxy)
  have he : μ (Aᶜ ∩ B) = μ Aᶜ * μ B :=
    hp {(true,i)} _ _ ha.compl hb huse (other_good_uses true i L)
  have hd : Disjoint A (Aᶜ ∩ B) := Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx)
  have hm := ENNReal.toReal_mono (measure_ne_top μ _) ((ht i).trans (measure_mono hs))
  have ha' : (μ A).toReal = Pricing.scale (k+1) := by
    unfold A
    rw [hU, ENNReal.toReal_ofReal (scale_bounds k).1.le]
  have hb' : (μ B).toReal = Pricing.scale (k+1) := by
    unfold B
    rw [hL, ENNReal.toReal_ofReal (scale_bounds k).1.le]
  have hc := congrArg ENNReal.toReal (prob_compl_sum (ν := μ) ha)
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ha',
    ENNReal.toReal_one] at hc
  have hc' : (μ Aᶜ).toReal = 1 - Pricing.scale (k+1) := by linarith only [hc]
  rw [ENNReal.toReal_ofReal hr.le, measure_union hd (ha.compl.inter hb),
    ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), he,
    ENNReal.toReal_mul, ha', hb', hc', sub_mul, one_mul] at hm
  linarith only [hm,hk,mul_pos (scale_bounds k).1 (scale_bounds k).1]

theorem ranks_succ (r : ℝ) : ∃ k : ℕ, ranks r = k+1 := by
  have h : (1 : ℝ) ≤ (ranks r : ℝ) :=
    (le_max_left (1 : ℝ) (Real.log (2/r) / Real.log 2)).trans (Nat.le_ceil _)
  have hn : ranks r ≠ 0 := by
    intro he
    rw [he, Nat.cast_zero] at h
    norm_num at h
  cases he : ranks r with
  | zero => exact (hn he).elim
  | succ k => exact ⟨k,rfl⟩

def selectableFactor (r : ℝ) : ℕ := 8 * ranks r

/-- One price and one retention probability for each item. This result
    also includes zero inclusion probabilities and infinite expected gains. -/
theorem item_price (hp : ProductLaw μ) (hc : ContinuousMarginals μ)
    (hn : NonnegativeTypes μ) (F : Menu ι) {r : ℝ} (hr : 0 < r)
    (ht : TradeFloor μ r) (i : ι) :
    Recoverable μ F i (selectableFactor r : ℝ≥0∞) (∫⁻ x, share F i x ∂μ) := by
  by_cases hi : 0 < incidence μ F i
  · obtain ⟨u,hu⟩ := quantile_grid hc true
    obtain ⟨l,hl⟩ := quantile_grid hc false
    obtain ⟨k,hk⟩ := ranks_succ r
    have hcut := ranks_weak hr
    rw [hk] at hcut
    have hsep := closed_separator hp hr ht hcut (hl k i) (hu k i)
    have hsum : (∫⁻ x, share F i x ∂μ) ≤ (∫⁻ x, residue F false i (l k i) x ∂μ) +
        (∫⁻ x, residue F true i (u k i) x ∂μ) := by
      rw [← lintegral_add_left (measurable_residue F false i (l k i))]
      exact lintegral_mono (share_two_sides F i hsep)
    have ha := grid_recovery hp hc hn hi false l hl k
    obtain ⟨w,a,hw,hb⟩ := grid_recovery hp hc hn hi true u hu k
    have he : (selectableFactor r : ℝ≥0∞) =
        ((k+1 : ℕ) : ℝ≥0∞) * 4 + ((k+1 : ℕ) : ℝ≥0∞) * 4 := by
      rw [selectableFactor, hk, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [he]
    exact accumulate ha ⟨w,a,hw,hsum.trans (add_le_add le_rfl hb)⟩
  · have hz : μ (chosenSet F i) = 0 := le_antisymm (le_of_not_gt hi) bot_le
    have hae : ∀ᵐ x ∂μ, x ∉ chosenSet F i := by
      rw [ae_iff]
      have hbad : {x : Profile ι | ¬ (x ∉ chosenSet F i)} = chosenSet F i := by
        ext x
        simp
      rw [hbad, hz]
    have he : share F i =ᵐ[μ] (fun _ => (0 : ℝ≥0∞)) := by
      filter_upwards [hae] with x hx
      rw [share_gate, Set.indicator_of_notMem hx]
    refine ⟨0,0,⟨le_rfl,zero_le_one,by rw [zero_mul]; exact bot_le⟩,?_⟩
    rw [lintegral_congr_ae he]
    simp

/-! Convex combinations of feasible incidence vectors. -/

/-- Only coefficients indexed by feasible sets enter the combination.
    They are nonnegative and sum to one. -/
def InPolytope (F : Menu ι) (z : ι → ℝ≥0∞) : Prop :=
  ∃ w : Finset ι → ℝ≥0∞, (∑ S ∈ F, w S) = 1 ∧
    ∀ i, z i = ∑ S ∈ F, if i ∈ S then w S else 0

def outcome (F : Menu ι) (S : Finset ι) := {x : Profile ι | efficient F x = S}

theorem measurable_outcome (F : Menu ι) (S : Finset ι) : MeasurableSet (outcome F S) := by
  refine measurable_best_event (fun _ => F) value cost ?_ measurable_value
    measurable_cost (fun T => T = S)
  intro T
  by_cases h : T ∈ F <;> simp [h]

theorem efficient_average (ν : Measure (Profile ι)) (hne : F.Nonempty)
    (f : Finset ι → ℝ≥0∞) :
    (∫⁻ x, f (efficient F x) ∂ν) = ∑ S ∈ F, ν (outcome F S) * f S := by
  let g := fun S => (outcome F S).indicator (fun _ => f S)
  have hg : ∀ S, Measurable (g S) := fun S =>
    measurable_const.indicator (measurable_outcome F S)
  have he : (fun x => f (efficient F x)) = fun x => ∑ S ∈ F, g S x := by
    funext x
    have hx : efficient F x ∈ F := (best_spec hne (value x) (cost x)).1
    rw [Finset.sum_eq_single_of_mem (efficient F x) hx]
    · have ht : x ∈ outcome F (efficient F x) := rfl
      exact (Set.indicator_of_mem ht (fun _ => f (efficient F x))).symm
    · intro T _ ht
      have hn : x ∉ outcome F T := Ne.symm ht
      exact Set.indicator_of_notMem hn (fun _ => f T)
  rw [he, sum_expectations ν g hg F]
  refine Finset.sum_congr rfl ?_
  intro S _
  unfold g
  rw [lintegral_indicator (measurable_outcome F S), lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]

theorem incidence_feasible (hne : F.Nonempty) : InPolytope F (incidence μ F) := by
  refine ⟨fun S => μ (outcome F S), ?_, ?_⟩
  · simpa using (efficient_average μ hne (fun _ => 1)).symm
  · intro i
    have he := efficient_average μ hne (fun S => if i ∈ S then 1 else 0)
    have hfun : (fun x => if i ∈ efficient F x then (1 : ℝ≥0∞) else 0) =
        (chosenSet F i).indicator (fun _ => 1) := by
      funext x
      by_cases hx : i ∈ efficient F x <;> simp [chosenSet, Set.indicator, hx]
    change μ (chosenSet F i) = _
    change (∫⁻ x, if i ∈ efficient F x then (1 : ℝ≥0∞) else 0 ∂μ) = _ at he
    rw [hfun, lintegral_indicator (measurable_chosenSet F i), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul] at he
    refine he.trans (Finset.sum_congr rfl ?_)
    intro S _
    by_cases h : i ∈ S <;> simp [h]

/-! Exact expectations over independent Bernoulli inclusions. -/

def mass (z : ι → ℝ≥0∞) (D C : Finset ι) : ℝ≥0∞ :=
  ∏ j ∈ D, if j ∈ C then z j else 1 - z j

def lottery (z : ι → ℝ≥0∞) (D : Finset ι) (f : Finset ι → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ C ∈ D.powerset, mass z D C * f C

theorem lottery_insert (z : ι → ℝ≥0∞) (hi : i ∉ D) (f : Finset ι → ℝ≥0∞) :
    lottery z (insert i D) f =
      z i * lottery z D (fun C => f (insert i C)) + (1 - z i) * lottery z D f := by
  let g := fun C : Finset ι => insert i C
  have hmiss (C : Finset ι) (hC : C ∈ D.powerset) : i ∉ C :=
    fun h => hi (Finset.mem_powerset.mp hC h)
  have hinj : Set.InjOn g (↑D.powerset : Set (Finset ι)) := by
    intro A hA B hB he
    ext j
    by_cases hj : j = i
    · subst j
      exact iff_of_false (hmiss A hA) (hmiss B hB)
    · have hh : j ∈ g A ↔ j ∈ g B := by rw [he]
      simpa only [g, Finset.mem_insert, hj, false_or] using hh
  have hdis : Disjoint (D.powerset.image g) D.powerset := by
    refine Finset.disjoint_left.mpr ?_
    intro C ha hb
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp ha
    exact hmiss _ hb (Finset.mem_insert_self _ _)
  have hu : (insert i D).powerset = D.powerset.image g ∪ D.powerset := by
    ext C
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image, g]
    constructor
    · intro h
      by_cases hC : i ∈ C
      · refine Or.inl ⟨C.erase i, ?_, Finset.insert_erase hC⟩
        intro j hj
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
        exact (Finset.mem_insert.mp (h hm)).resolve_left hne
      · right
        intro j hj
        rcases Finset.mem_insert.mp (h hj) with he | he
        · subst j
          exact (hC hj).elim
        · exact he
    · rintro (⟨A,hA,rfl⟩ | h)
      · intro j hj
        rcases Finset.mem_insert.mp hj with he | hm
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert.mpr (Or.inr (hA hm))
      · exact Finset.Subset.trans h (Finset.subset_insert _ _)
  have hm (C : Finset ι) : mass z D (insert i C) = mass z D C := by
    unfold mass
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hne : j ≠ i := by
      intro he
      subst j
      exact hi hj
    simp only [Finset.mem_insert, hne, false_or]
  unfold lottery
  rw [hu, Finset.sum_union hdis, Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (fun a b : ℝ≥0∞ => a + b) ?_ ?_
  · refine Finset.sum_congr rfl ?_
    intro C _
    change mass z (insert i D) (g C) * f (g C) = z i * (mass z D C * f (g C))
    have he : mass z (insert i D) (g C) = z i * mass z D C := by
      unfold g
      rw [← hm C]
      unfold mass
      rw [Finset.prod_insert hi, if_pos (Finset.mem_insert_self i C)]
    rw [he, mul_assoc]
  · refine Finset.sum_congr rfl ?_
    intro C hC
    change mass z (insert i D) C * f C = (1 - z i) * (mass z D C * f C)
    have he : mass z (insert i D) C = (1 - z i) * mass z D C := by
      unfold mass
      rw [Finset.prod_insert hi, if_neg (hmiss C hC)]
    rw [he, mul_assoc]

theorem lottery_const {z : ι → ℝ≥0∞} (hz : ∀ i, z i ≤ 1) (D : Finset ι)
    (c : ℝ≥0∞) : lottery z D (fun _ => c) = c := by
  induction D using Finset.induction_on with
  | empty => simp [lottery, mass]
  | @insert i D hi ih =>
    rw [lottery_insert z hi]
    change z i * lottery z D (fun _ => c) + (1-z i) * lottery z D (fun _ => c) = c
    rw [ih, ← add_mul, add_comm (z i), tsub_add_cancel_of_le (hz i), one_mul]

theorem lottery_mono (z : ι → ℝ≥0∞) (D : Finset ι) {f g : Finset ι → ℝ≥0∞}
    (h : ∀ C ∈ D.powerset, f C ≤ g C) : lottery z D f ≤ lottery z D g := by
  unfold lottery
  exact Finset.sum_le_sum fun C hC => mul_le_mul_of_nonneg_left (h C hC) bot_le

theorem lottery_mul (z : ι → ℝ≥0∞) (D : Finset ι) (f : Finset ι → ℝ≥0∞)
    (c : ℝ≥0∞) :
    lottery z D (fun C => f C * c) = lottery z D f * c := by
  unfold lottery
  rw [Finset.sum_mul]
  simp only [mul_assoc]

theorem lottery_sum (z : ι → ℝ≥0∞) (D : Finset ι) (f : ι → Finset ι → ℝ≥0∞) :
    (∑ i, lottery z D (f i)) = lottery z D (fun C => ∑ i, f i C) := by
  unfold lottery
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem probability_product {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) : a*b ≤ 1 := by
  exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ a from bot_le)).trans
    (by rw [mul_one]; exact ha)

theorem probability_remainder {a b : ℝ≥0∞} (ha : a ≤ 1) (he : a + b = 1) :
    b = 1 - a := by
  have hn : a ≠ ⊤ := (ha.trans_lt (lt_top_iff_ne_top.mpr ENNReal.one_ne_top)).ne
  have hh : a + b = a + (1-a) := by
    rw [he, add_comm a, tsub_add_cancel_of_le ha]
  exact le_antisymm ((ENNReal.add_le_add_iff_left hn).mp hh.le)
    ((ENNReal.add_le_add_iff_left hn).mp hh.ge)

theorem mix_antitone {a b X Y : ℝ≥0∞} (hab : a ≤ b) (hb : b ≤ 1) (hxy : X ≤ Y) :
    b * X + (1-b) * Y ≤ a * X + (1-a) * Y := by
  have he : (1-b) + (b-a) = 1-a := by
    apply probability_remainder (hab.trans hb)
    calc
      _ = (1-b) + (b-a+a) := by ac_rfl
      _ = 1 := by rw [tsub_add_cancel_of_le hab, tsub_add_cancel_of_le hb]
  calc
    _ = a*X + ((1-b)*Y + (b-a)*X) := by
      rw [add_comm ((1-b)*Y) ((b-a)*X), ← add_assoc, ← add_mul, add_comm a (b-a),
        tsub_add_cancel_of_le hab]
    _ ≤ a*X + ((1-b)*Y + (b-a)*Y) :=
      add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy bot_le))
    _ = _ := by rw [← add_mul, he]

theorem lottery_antitone {z w : ι → ℝ≥0∞} (hzw : ∀ i, z i ≤ w i)
    (hw : ∀ i, w i ≤ 1) (D : Finset ι) (f : Finset ι → ℝ≥0∞) (hf : Antitone f) :
    lottery w D f ≤ lottery z D f := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp [lottery, mass]
  | @insert i D hi ih =>
    let g := fun C : Finset ι => f (insert i C)
    have hg : Antitone g := by
      intro A B h
      change A ⊆ B at h
      change f (insert i B) ≤ f (insert i A)
      apply hf
      intro j hj
      rcases Finset.mem_insert.mp hj with hji | hjA
      · exact Finset.mem_insert.mpr (Or.inl hji)
      · exact Finset.mem_insert.mpr (Or.inr (h hjA))
    have hle : lottery z D g ≤ lottery z D f :=
      lottery_mono z D (fun C _ => hf (Finset.subset_insert i C))
    rw [lottery_insert w hi, lottery_insert z hi]
    refine le_trans ?_ (mix_antitone (hzw i) (hw i) hle)
    exact add_le_add (mul_le_mul_of_nonneg_left (ih g hg) bot_le)
      (mul_le_mul_of_nonneg_left (ih f hf) bot_le)

theorem mix_thinning {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) (X Y : ℝ≥0∞) :
    a * (b * X + (1-b) * Y) + (1-a) * Y =
      a*b * X + (1-a*b) * Y := by
  have he : a*(1-b) + (1-a) = 1-a*b := by
    apply probability_remainder (probability_product ha hb)
    rw [← add_assoc, ← mul_add, add_comm b, tsub_add_cancel_of_le hb, mul_one,
      add_comm a, tsub_add_cancel_of_le ha]
  calc
    _ = a*b * X + (a*(1-b) + (1-a)) * Y := by ring
    _ = _ := by rw [he]

/-- An event insensitive to insertion of i is independent of i's coin. -/
theorem lottery_own {z : ι → ℝ≥0∞} (hz : z i ≤ 1) (hi : i ∈ D)
    (f : Finset ι → ℝ≥0∞) (hf : ∀ C, f (insert i C) = f C) :
    lottery z D (fun C => if i ∈ C then f C else 0) = z i * lottery z D f := by
  let g := fun C : Finset ι => if i ∈ C then f C else 0
  have he : (fun C => g (insert i C)) = f := by
    funext C
    simp [g, hf C]
  have hz' : lottery z (D.erase i) g = 0 := by
    unfold lottery
    refine Finset.sum_eq_zero ?_
    intro C hC
    have h : i ∉ C := fun hm => (Finset.mem_erase.mp (Finset.mem_powerset.mp hC hm)).1 rfl
    simp [g, h]
  have hni : i ∉ D.erase i := by simp
  change lottery z D g = _
  rw [← Finset.insert_erase hi, lottery_insert z hni g, lottery_insert z hni f,
    he, hz', (show (fun C => f (insert i C)) = f from funext hf),
    mul_zero, add_zero, ← add_mul, add_comm (z i), tsub_add_cancel_of_le hz, one_mul]

/-! A nonempty witness contains the empty purchase. The distribution over
    submenus is the same for all i and is independent of the item lottery. -/

def submenus (F : Menu ι) : Finset (Menu ι) := by
  classical
  exact Finset.univ.filter (fun H => H ⊆ F ∧ Downward H ∧ ∅ ∈ H)

@[simp] theorem mem_submenus : H ∈ submenus F ↔ H ⊆ F ∧ Downward H ∧ ∅ ∈ H := by
  classical
  simp [submenus]

def test (Q : Finset ι → Prop) (R : Finset ι) : ℝ≥0∞ := by
  classical
  exact if Q R then 1 else 0

def allows (H : Menu ι) (i : ι) (R : Finset ι) := Addable H R i

theorem test_allows (H : Menu ι) (i : ι) : Antitone (test (allows H i)) := by
  classical
  intro A B h
  by_cases hb : allows H i B
  · have ha : allows H i A := Addable.shrink hb h
    simp [test, ha, hb]
  · simp [test, hb]

def Selectable (F : Menu ι) (δ η : ℝ≥0∞) : Prop :=
  ∀ z : ι → ℝ≥0∞, InPolytope F z →
    ∃ w : Menu ι → ℝ≥0∞, (∑ H ∈ submenus F, w H) = 1 ∧
      ∀ i, η ≤ ∑ H ∈ submenus F, w H *
        lottery (fun j => δ * z j) Finset.univ (test (allows H i))

/-! Law of the active set under independent types and independent retention. -/

def live (p : ι → ℝ) (C : Finset ι) (x : Profile ι) :=
  active C p (value x) (cost x)

@[simp] theorem mem_live {x : Profile ι} :
    i ∈ live p C x ↔ i ∈ C ∧ x ∈ hit i (p i) := by
  simp only [live, active, Finset.mem_filter, hit, Set.mem_setOf_eq]

theorem live_insert (p : ι → ℝ) (C : Finset ι) (i : ι) (x : Profile ι) :
    (x ∈ hit i (p i) → live p (insert i C) x = insert i (live p C x)) ∧
    (x ∉ hit i (p i) → live p (insert i C) x = live p C x) := by
  constructor
  · intro h
    ext j
    by_cases hj : j = i
    · subst j
      simp [h]
    · simp [hj]
  · intro h
    ext j
    by_cases hj : j = i
    · subst j
      simp [h]
    · simp [hj]

theorem live_erase (p : ι → ℝ) (C : Finset ι) (i : ι) (x : Profile ι) :
    live p (C.erase i) x = (live p C x).erase i := by
  ext j
  simp only [mem_live, Finset.mem_erase, and_assoc]

def liveEvent (p : ι → ℝ) (Q : Finset ι → Prop) (C : Finset ι) :=
  {x : Profile ι | Q (live p C x)}

def liveProb (ν : Measure (Profile ι)) (p : ι → ℝ) (Q : Finset ι → Prop)
    (C : Finset ι) := ν (liveEvent p Q C)

theorem measurable_liveEvent (p : ι → ℝ) (Q : Finset ι → Prop) (C : Finset ι) :
    MeasurableSet (liveEvent p Q C) := by
  refine finite_test (live p C) ?_ Q
  intro j
  by_cases h : j ∈ C
  · simp only [mem_live, h, true_and]
    exact measurable_hit j (p j)
  · simp [h]

theorem uses_liveEvent (p : ι → ℝ) (Q : Finset ι → Prop) (hi : i ∉ C) :
    Uses (itemBlock i)ᶜ (liveEvent p Q C) := by
  intro x y hxy
  have he : live p C x = live p C y := by
    ext j
    by_cases hj : j ∈ C
    · have hji : j ≠ i := by
        intro h
        subst j
        exact hi hj
      have hh : x ∈ hit j (p j) ↔ y ∈ hit j (p j) := by
        apply uses_hit j (p j) x y
        intro a ha
        apply hxy
        change a.2 ≠ i
        exact fun he => hji ((show a.2 = j from ha).symm.trans he)
      simp only [mem_live, hh]
    · simp [hj]
  change Q (live p C x) ↔ Q (live p C y)
  rw [he]

theorem prob_at_most_one (ν : Measure (Profile ι)) [IsProbabilityMeasure ν]
    (A : Set (Profile ι)) : ν A ≤ 1 :=
  (measure_mono (μ := ν) (Set.subset_univ A)).trans_eq measure_univ

theorem liveProb_insert (hp : ProductLaw μ) (p : ι → ℝ) (Q : Finset ι → Prop)
    (hi : i ∉ C) :
    liveProb μ p Q (insert i C) =
      μ (hit i (p i)) * liveProb μ p (fun R => Q (insert i R)) C +
      (1 - μ (hit i (p i))) * liveProb μ p Q C := by
  let A := hit i (p i)
  let P := fun R : Finset ι => Q (insert i R)
  let B := liveEvent p P C
  let E := liveEvent p Q C
  have ha : MeasurableSet A := measurable_hit _ _
  have hna : Uses (itemBlock i) Aᶜ := by
    intro x y h
    exact not_congr (uses_hit i (p i) x y h)
  have hd : Disjoint (A ∩ B) (Aᶜ ∩ E) :=
    Set.disjoint_left.mpr (fun _ h h' => h'.1 h.1)
  have he : liveEvent p Q (insert i C) = (A ∩ B) ∪ (Aᶜ ∩ E) := by
    ext x
    change Q (live p (insert i C) x) ↔
      (x ∈ A ∧ Q (insert i (live p C x))) ∨ (x ∉ A ∧ Q (live p C x))
    by_cases hx : x ∈ A
    · rw [(live_insert p C i x).1 hx]
      simp [hx]
    · rw [(live_insert p C i x).2 hx]
      simp [hx]
  have hc : μ Aᶜ = 1 - μ A :=
    probability_remainder (prob_at_most_one μ A) (prob_compl_sum ha)
  have hB : MeasurableSet B := measurable_liveEvent _ _ _
  have hE : MeasurableSet E := measurable_liveEvent _ _ _
  change μ (liveEvent p Q (insert i C)) = μ A * μ B + (1 - μ A) * μ E
  rw [he, measure_union hd (ha.compl.inter hE),
    hp (itemBlock i) A B ha hB (uses_hit i (p i)) (uses_liveEvent p P hi),
    hp (itemBlock i) Aᶜ E ha.compl hE hna (uses_liveEvent p Q hi), hc]

/-- For any test of the final active set, retaining item i with probability
    t i before observing reports multiplies its crossing probability by t i. -/
theorem active_law (hp : ProductLaw μ) (p : ι → ℝ) {t : ι → ℝ≥0∞}
    (ht : ∀ i, t i ≤ 1) (D : Finset ι) (Q : Finset ι → Prop) :
    lottery t D (liveProb μ p Q) =
      lottery (fun j => t j * μ (hit j (p j))) D (test Q) := by
  classical
  induction D using Finset.induction_on generalizing Q with
  | empty =>
    have he (x : Profile ι) : live p ∅ x = ∅ := by simp [live, active]
    have hempty (z : ι → ℝ≥0∞) (f : Finset ι → ℝ≥0∞) :
        lottery z ∅ f = f ∅ := by
      simp [lottery, mass]
    simp only [hempty]
    by_cases h : Q ∅ <;> simp [liveProb, liveEvent, he, test, h]
  | @insert i D hi ih =>
    let P := fun R : Finset ι => Q (insert i R)
    let b := μ (hit i (p i))
    have he : lottery t D (fun C => liveProb μ p Q (insert i C)) =
        b * lottery t D (liveProb μ p P) + (1-b) * lottery t D (liveProb μ p Q) := by
      unfold lottery
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro C hC
      have hmiss : i ∉ C := fun hx => hi (Finset.mem_powerset.mp hC hx)
      change mass t D C * liveProb μ p Q (insert i C) =
        b * (mass t D C * liveProb μ p P C) + (1-b) * (mass t D C * liveProb μ p Q C)
      rw [liveProb_insert hp p Q hmiss]
      unfold b P
      ring
    have hb : b ≤ 1 := prob_at_most_one μ _
    rw [lottery_insert t hi, he, mix_thinning (ht i) hb, ih P, ih Q]
    exact (lottery_insert (fun j => t j * μ (hit j (p j))) hi (test Q)).symm

/-! Forcing a purchase without depending on the buyer's tie rule. -/

theorem erase_self_event (p : ι → ℝ) (H : Menu ι) (i : ι) (C : Finset ι) :
    liveEvent p (allows H i) C = liveEvent p (allows H i) (C.erase i) := by
  ext x
  change Addable H (live p C x) i ↔ Addable H (live p (C.erase i) x) i
  rw [live_erase, addable_erase_iff]

theorem insert_self_prob (ν : Measure (Profile ι)) (p : ι → ℝ) (H : Menu ι)
    (i : ι) (C : Finset ι) :
    liveProb ν p (allows H i) (insert i C) = liveProb ν p (allows H i) C := by
  have he : (insert i C).erase i = C.erase i := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  unfold liveProb
  rw [erase_self_event p H i (insert i C), he, ← erase_self_event p H i C]

def credit (H : Menu ι) (p : ι → ℝ) (C : Finset ι) (i : ι) : Profile ι → ℝ≥0∞ :=
  if i ∈ C then (liveEvent p (allows H i) C).indicator (hitValue i (p i)) else fun _ => 0

theorem measurable_credit (H : Menu ι) (p : ι → ℝ) (C : Finset ι) (i : ι) :
    Measurable (credit H p C i) := by
  by_cases hi : i ∈ C
  · rw [credit, if_pos hi]
    exact (measurable_hitValue i (p i)).indicator (measurable_liveEvent _ _ _)
  · rw [credit, if_neg hi]
    exact measurable_const

def creditMean (ν : Measure (Profile ι)) (H : Menu ι) (p : ι → ℝ) (i : ι)
    (C : Finset ι) : ℝ≥0∞ :=
  (if i ∈ C then liveProb ν p (allows H i) C else 0) * gross ν i (p i)

theorem credit_expectation (hp : ProductLaw μ) (H : Menu ι) (p : ι → ℝ)
    (C : Finset ι) (i : ι) :
    (∫⁻ x, credit H p C i x ∂μ) = creditMean μ H p i C := by
  by_cases hi : i ∈ C
  · have huse : Uses (itemBlock i)ᶜ (liveEvent p (allows H i) C) := by
      rw [erase_self_event p H i C]
      exact uses_liveEvent p (allows H i) (by simp)
    rw [credit, if_pos hi, creditMean, if_pos hi]
    refine independent_gate hp (measurable_liveEvent _ _ _) huse
      (measurable_hitValue i (p i)) ?_
    intro x y h
    rw [compl_compl] at h
    exact hitValue_local i (p i) h
  · simp [credit, creditMean, hi]

theorem credit_le (hd : Downward H) (p : ι → ℝ) (C : Finset ι) (x : Profile ι)
    (hs : ∀ i, value x i ≠ p i) :
    (∑ i, credit H p C i x) ≤ guarantee (restrictTo H C) p x := by
  apply le_guarantee
  intro S hS
  have hn : ∀ i ∈ S, 0 ≤ value x i - cost x i := by
    intro i hi
    obtain ⟨ha,hb⟩ := hS.item_bounds (hd.restrictTo C) hi
    exact sub_nonneg.mpr (ha.trans hb)
  have hf : Finset.univ.filter (fun i => i ∈ S) = S := by
    ext i
    simp
  rw [surplus, ENNReal.ofReal_sum_of_nonneg hn, ← hf, Finset.sum_filter]
  refine Finset.sum_le_sum ?_
  intro i _
  change credit H p C i x ≤ if i ∈ S then ENNReal.ofReal (value x i - cost x i) else 0
  by_cases hi : i ∈ C
  · rw [credit, if_pos hi]
    by_cases he : x ∈ liveEvent p (allows H i) C
    · rw [Set.indicator_of_mem he, hitValue]
      by_cases hh : x ∈ hit i (p i)
      · have hforce : i ∈ forced H C p (value x) (cost x) := by
          refine mem_forced.mpr ⟨hi,hh.1,lt_of_le_of_ne hh.2 (Ne.symm (hs i)),?_⟩
          exact (addable_erase_iff H (live p C x) i).mpr he
        rw [Set.indicator_of_mem hh, if_pos (hS.forced_subset hd hforce)]
      · rw [Set.indicator_of_notMem hh]
        exact bot_le
    · rw [Set.indicator_of_notMem he]
      exact bot_le
  · rw [credit, if_neg hi]
    exact bot_le

theorem credit_total (hp : ProductLaw μ) (hc : ContinuousCDF μ) (hd : Downward H)
    (p : ι → ℝ) (C : Finset ι) :
    (∑ i, creditMean μ H p i C) ≤ meanGain μ (restrictTo H C) p := by
  have hs : ∀ᵐ x ∂μ, ∀ i, value x i ≠ p i := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simpa only [ne_eq, not_not] using
      (cdf_no_atom μ (fun x => value x i) (measurable_value i) (hc (true,i)) (p i))
  have h : (∫⁻ x, ∑ i, credit H p C i x ∂μ) ≤ meanGain μ (restrictTo H C) p := by
    unfold meanGain
    apply lintegral_mono_ae
    filter_upwards [hs] with x hx
    exact credit_le hd p C x hx
  rw [sum_expectations μ (credit H p C) (measurable_credit H p C)] at h
  simpa only [credit_expectation hp] using h

theorem credit_average (hp : ProductLaw μ) (p : ι → ℝ) (H : Menu ι) (i : ι)
    {t : ι → ℝ≥0∞} (ht : ∀ i, t i ≤ 1) :
    lottery t Finset.univ (creditMean μ H p i) =
      (t i * gross μ i (p i)) *
      lottery (fun j => t j * μ (hit j (p j))) Finset.univ (test (allows H i)) := by
  let f := liveProb μ p (allows H i)
  change lottery t Finset.univ (fun C => (if i ∈ C then f C else 0) * gross μ i (p i)) = _
  rw [lottery_mul t Finset.univ (fun C => if i ∈ C then f C else 0) (gross μ i (p i)),
    lottery_own (ht i) (Finset.mem_univ i) f (insert_self_prob μ p H i)]
  unfold f
  rw [active_law hp p ht]
  ring

/-! First average over the retained sets, then over the witness. -/

theorem bound_one_witness (hp : ProductLaw μ) (hc : ContinuousCDF μ)
    (hd : Downward H) (p : ι → ℝ) {t z : ι → ℝ≥0∞}
    (ht : ∀ i, t i ≤ 1) (hz : ∀ i, z i ≤ 1)
    (hle : ∀ i, t i * μ (hit i (p i)) ≤ z i)
    (M : ℝ≥0∞) (hM : ∀ C, meanGain μ (restrictTo H C) p ≤ M) :
    (∑ i, (t i * gross μ i (p i)) * lottery z Finset.univ (test (allows H i))) ≤ M := by
  calc
    _ ≤ ∑ i, lottery t Finset.univ (creditMean μ H p i) := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [credit_average hp p H i ht]
      exact mul_le_mul_of_nonneg_left
        (lottery_antitone hle hz Finset.univ _ (test_allows H i)) bot_le
    _ = lottery t Finset.univ (fun C => ∑ i, creditMean μ H p i C) :=
      lottery_sum t Finset.univ (creditMean μ H p)
    _ ≤ lottery t Finset.univ (fun _ => M) :=
      lottery_mono t Finset.univ (fun C _ => (credit_total hp hc hd p C).trans (hM C))
    _ = M := lottery_const ht Finset.univ M

theorem menu_recovery (hp : ProductLaw μ) (hc : ContinuousCDF μ)
    (hd : Downward F) (hne : F.Nonempty) {δ η : ℝ≥0∞}
    (hδ : δ ≤ 1) (hsel : Selectable F δ η) (p : ι → ℝ) (a : ι → ℝ≥0∞)
    (ha : ∀ i, Admissible μ F i (p i) (a i)) :
    ∃ M ∈ submenus F, (δ*η) * (∑ i, a i * gross μ i (p i)) ≤ meanGain μ M p := by
  have hf : F ∈ submenus F :=
    mem_submenus.mpr ⟨fun _ h => h, hd, hd.empty_of_nonempty hne⟩
  obtain ⟨M,hm,hmax⟩ := Finset.exists_max_image (submenus F)
    (fun H => meanGain μ H p) ⟨F,hf⟩
  obtain ⟨w,hw,hwin⟩ := hsel (incidence μ F) (incidence_feasible hne)
  let t := fun i => δ * a i
  let z := fun i => δ * incidence μ F i
  let W := fun i => t i * gross μ i (p i)
  let A := fun (H : Menu ι) (i : ι) => lottery z Finset.univ (test (allows H i))
  have ht : ∀ i, t i ≤ 1 := fun i => probability_product hδ (ha i).2.1
  have hz : ∀ i, z i ≤ 1 := fun i => probability_product hδ
    (prob_at_most_one μ (chosenSet F i))
  have hle : ∀ i, t i * μ (hit i (p i)) ≤ z i := by
    intro i
    unfold t z
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha i).2.2 bot_le
  have hbound : ∀ H ∈ submenus F, (∑ i, W i * A H i) ≤ meanGain μ M p := by
    intro H hH
    obtain ⟨hsub,hdH,h0⟩ := mem_submenus.mp hH
    refine bound_one_witness hp hc hdH p ht hz hle _ ?_
    intro C
    apply hmax
    exact mem_submenus.mpr ⟨Finset.Subset.trans (restrictTo_subset H C) hsub,
      hdH.restrictTo C, empty_mem_restrictTo h0 C⟩
  refine ⟨M,hm,?_⟩
  calc
    _ = ∑ i, W i * η := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold W t
      ring
    _ ≤ ∑ i, W i * (∑ H ∈ submenus F, w H * A H i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hwin i) bot_le
    _ = ∑ H ∈ submenus F, w H * (∑ i, W i * A H i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro H _
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    _ ≤ ∑ H ∈ submenus F, w H * meanGain μ M p :=
      Finset.sum_le_sum fun H hH => mul_le_mul_of_nonneg_left (hbound H hH) bot_le
    _ = meanGain μ M p := by rw [← Finset.sum_mul, hw, one_mul]

theorem selectable_bound [Nonempty ι] (hp : ProductLaw μ) (hc : ContinuousCDF μ)
    (hn : NonnegativeTypes μ) (hd : Downward F) (hne : F.Nonempty)
    (hr : 0 < minimumRate μ) {δ η : ℝ≥0∞} (hδ : δ ≤ 1) (hsel : Selectable F δ η) :
    ∃ (M : Menu ι) (p : ι → ℝ), M ⊆ F ∧ Downward M ∧ ∅ ∈ M ∧ CommonPost M p ∧
      ∀ Y : Profile ι → Finset ι, (∀ x, Posted M p (value x) (cost x) (Y x)) →
        (δ*η) * (∫⁻ x, firstBest F x ∂μ) ≤
          (selectableFactor (minimumRate μ) : ℝ≥0∞) * ∫⁻ x, realized Y x ∂μ := by
  let K := (selectableFactor (minimumRate μ) : ℝ≥0∞)
  have hrec (i : ι) : ∃ (q : ℝ) (u : ℝ≥0∞), Admissible μ F i q u ∧
      (∫⁻ x, share F i x ∂μ) ≤ K * (u * gross μ i q) :=
    item_price hp (oriented_continuity hc) hn F hr minimum_floor i
  let p := fun i => (hrec i).choose
  let a := fun i => (hrec i).choose_spec.choose
  have ha : ∀ i, Admissible μ F i (p i) (a i) :=
    fun i => (hrec i).choose_spec.choose_spec.1
  have hprice : (∫⁻ x, firstBest F x ∂μ) ≤ K * (∑ i, a i * gross μ i (p i)) := by
    simp_rw [firstBest_eq hd hne]
    rw [sum_expectations μ (share F) (measurable_share F), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hrec i).choose_spec.choose_spec.2
  obtain ⟨M,hM,hgain⟩ := menu_recovery hp hc hd hne hδ hsel p a ha
  obtain ⟨hsub,hdM,h0⟩ := mem_submenus.mp hM
  refine ⟨M,p,hsub,hdM,h0,common_post hdM ⟨∅,h0⟩ (fun i => (ha i).1),?_⟩
  intro Y hY
  calc
    _ ≤ (δ*η) * (K * (∑ i, a i * gross μ i (p i))) :=
      mul_le_mul_of_nonneg_left hprice bot_le
    _ = K * ((δ*η) * (∑ i, a i * gross μ i (p i))) := by ac_rfl
    _ ≤ K * meanGain μ M p := mul_le_mul_of_nonneg_left hgain bot_le
    _ ≤ _ := mul_le_mul_of_nonneg_left (meanGain_le μ hY) bot_le

end FE201.General

open MeasureTheory FE201 FE201.General
open scoped ENNReal

/-- Fixed common prices for both branches of Result I of Cai, Goldner, Ma
    and Zhao (2021). The finite type indexes the sellers. ProductLaw is
    independence of disjoint blocks of the buyer and seller coordinates.
    All expectations are extended nonnegative integrals. In each branch
    the chosen deterministic mechanism precedes the choice of a maximizer. -/
theorem resolution {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (μ : Measure (Profile ι)) [IsProbabilityMeasure μ] (F : Menu ι)
    (hp : ProductLaw μ) (hc : ContinuousCDF μ) (hn : NonnegativeTypes μ)
    (hd : Downward F) (hne : F.Nonempty) (hr : 0 < minimumRate μ) :
    (∃ q : ι → ℝ, CommonPost F q ∧
      ∀ Y : Profile ι → Finset ι, (∀ x, Posted F q (value x) (cost x) (Y x)) →
        (∫⁻ x, firstBest F x ∂μ) ≤
          (generalFactor (minimumRate μ) (Fintype.card ι) : ℝ≥0∞) *
            ∫⁻ x, realized Y x ∂μ) ∧
    (∀ δ η : ℝ≥0∞, 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 → Selectable F δ η →
      ∃ (M : Menu ι) (p : ι → ℝ), M ⊆ F ∧ Downward M ∧ ∅ ∈ M ∧ CommonPost M p ∧
        ∀ Y : Profile ι → Finset ι, (∀ x, Posted M p (value x) (cost x) (Y x)) →
          (δ*η) * (∫⁻ x, firstBest F x ∂μ) ≤
            (selectableFactor (minimumRate μ) : ℝ≥0∞) * ∫⁻ x, realized Y x ∂μ) := by
  refine ⟨arbitrary_downward_closed hp hc hn hd hne hr, ?_⟩
  intro δ η _ hδ _ _ hsel
  exact selectable_bound hp hc hn hd hne hr hδ hsel

#print axioms resolution

