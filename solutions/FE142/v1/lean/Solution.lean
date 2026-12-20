
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option Elab.async false
set_option linter.all false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace FE142

noncomputable section

open scoped BigOperators Classical

variable {B S : Type*}

abbrev Allocation (B S : Type*) := Finset (B × S)

def IsMatching (m : Allocation B S) : Prop :=
  (∀ e ∈ m, ∀ f ∈ m, e.1 = f.1 → e = f) ∧
  (∀ e ∈ m, ∀ f ∈ m, e.2 = f.2 → e = f)

structure Family (B S : Type*) where
  feasible : Finset (Allocation B S)
  nonempty : feasible.Nonempty
  matching : ∀ m ∈ feasible, IsMatching m
  downward : ∀ {m n : Allocation B S}, m ∈ feasible → n ⊆ m → n ∈ feasible

def gain (v : B → ℝ) (c : S → ℝ) (m : Allocation B S) : ℝ :=
  ∑ e ∈ m, (v e.1 - c e.2)

def welfare [Fintype S] (v : B → ℝ) (c : S → ℝ) (m : Allocation B S) : ℝ :=
  (∑ j : S, c j) + gain v c m

def Ahead (p q : ℕ) (d : ℝ) : Prop :=
  0 < d ∨ (d = 0 ∧ q ≤ p)

theorem ahead_nonneg {p q : ℕ} {d : ℝ} (h : Ahead p q d) : 0 ≤ d := by
  rcases h with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h.symm

theorem ahead_mono {p q : ℕ} {d e : ℝ} (h : Ahead p q d) (hle : d ≤ e) :
    Ahead p q e := by
  rcases h with h | ⟨h, hp⟩
  · exact Or.inl (lt_of_lt_of_le h hle)
  · rcases lt_or_eq_of_le hle with hs | hs
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨hs.symm.trans h, hp⟩

def Optimal {α : Type*} (A : Finset α) (p : α → ℕ) (f : α → ℝ) (m : α) : Prop :=
  m ∈ A ∧ ∀ n ∈ A, Ahead (p m) (p n) (f m - f n)

theorem optimal_exists {α : Type*} (A : Finset α) (hA : A.Nonempty)
    (p : α → ℕ) (f : α → ℝ) : ∃ m, Optimal A p f m := by
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image f hA
  let T := A.filter (fun b => f b = f a)
  have hT : T.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨m, hm, hp⟩ := T.exists_max_image p hT
  obtain ⟨hmA, hmEq⟩ := Finset.mem_filter.mp hm
  refine ⟨m, hmA, ?_⟩
  intro n hn
  rcases lt_or_eq_of_le (hmax n hn) with hlt | heq
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨sub_eq_zero.mpr (hmEq.trans heq.symm),
      hp n (Finset.mem_filter.mpr ⟨hn, heq⟩)⟩

theorem optimal_unique {α : Type*} {A : Finset α} {p : α → ℕ} {f : α → ℝ}
    {m n : α} (hp : Function.Injective p) (hm : Optimal A p f m)
    (hn : Optimal A p f n) : m = n := by
  have h₁ := hm.2 n hn.1
  have h₂ := hn.2 m hm.1
  unfold Ahead at h₁ h₂
  rcases h₁ with h | ⟨h, hpm⟩ <;> rcases h₂ with k | ⟨k, hpn⟩
  · linarith
  · linarith
  · linarith
  · exact hp (le_antisymm hpn hpm)

abbrev Efficient (F : Family B S) (p : Allocation B S → ℕ)
    (v : B → ℝ) (c : S → ℝ) (m : Allocation B S) : Prop :=
  Optimal F.feasible p (gain v c) m

variable {F : Family B S} {p : Allocation B S → ℕ}
variable {v : B → ℝ} {c : S → ℝ} {m n : Allocation B S}
variable {i : B} {j : S}

theorem efficient_exists (F : Family B S) (p : Allocation B S → ℕ)
    (v : B → ℝ) (c : S → ℝ) : ∃ m, Efficient F p v c m :=
  optimal_exists F.feasible F.nonempty p (gain v c)

theorem efficient_max_welfare [Fintype S] (hm : Efficient F p v c m)
    (hn : n ∈ F.feasible) : welfare v c n ≤ welfare v c m := by
  have h := ahead_nonneg (hm.2 n hn)
  unfold welfare
  linarith

theorem retained_feasible (hm : Efficient F p v c m) (hsub : n ⊆ m) :
    n ∈ F.feasible := F.downward hm.1 hsub

variable [DecidableEq B] [DecidableEq S]

theorem gain_erase (v : B → ℝ) (c : S → ℝ) (he : (i, j) ∈ m) :
    gain v c (m.erase (i, j)) + (v i - c j) = gain v c m := by
  exact Finset.sum_erase_add m (fun e : B × S => v e.1 - c e.2) he

theorem efficient_edge_nonneg (hm : Efficient F p v c m) (he : (i, j) ∈ m) :
    0 ≤ v i - c j := by
  have hd : m.erase (i, j) ∈ F.feasible :=
    F.downward hm.1 (Finset.erase_subset _ _)
  have h := ahead_nonneg (hm.2 _ hd)
  have heq := gain_erase v c he
  linarith

def UsesBuyer (m : Allocation B S) (i : B) : Prop := ∃ j, (i, j) ∈ m

def UsesSeller (m : Allocation B S) (j : S) : Prop := ∃ i, (i, j) ∈ m

theorem gain_update_buyer (hm : IsMatching m) (v : B → ℝ) (c : S → ℝ)
    (i : B) (x : ℝ) :
    gain (Function.update v i x) c m =
      gain v c m + (if UsesBuyer m i then x - v i else 0) := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  unfold gain
  rw [← Finset.sum_sub_distrib]
  by_cases h : UsesBuyer m i
  · rw [if_pos h]
    obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single_of_mem (i, j) hj]
    · simp <;> ring
    · intro e he hne
      have hi : e.1 ≠ i := fun heq => hne (hm.1 e he (i, j) hj heq)
      rw [Function.update_of_ne hi]
      exact sub_self _
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro e he
    have hi : e.1 ≠ i := by
      intro heq
      apply h
      refine ⟨e.2, ?_⟩
      rw [← heq]
      exact he
    rw [Function.update_of_ne hi]
    exact sub_self _

theorem gain_update_seller (hm : IsMatching m) (v : B → ℝ) (c : S → ℝ)
    (j : S) (y : ℝ) :
    gain v (Function.update c j y) m =
      gain v c m + (if UsesSeller m j then c j - y else 0) := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  unfold gain
  rw [← Finset.sum_sub_distrib]
  by_cases h : UsesSeller m j
  · rw [if_pos h]
    obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem (i, j) hi]
    · simp <;> ring
    · intro e he hne
      have hj : e.2 ≠ j := fun heq => hne (hm.2 e he (i, j) hi heq)
      rw [Function.update_of_ne hj]
      exact sub_self _
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro e he
    have hj : e.2 ≠ j := by
      intro heq
      apply h
      refine ⟨e.1, ?_⟩
      rw [← heq]
      exact he
    rw [Function.update_of_ne hj]
    exact sub_self _

theorem efficient_raise_buyer (hm : Efficient F p v c m) (he : (i, j) ∈ m)
    {x : ℝ} (hx : v i ≤ x) : Efficient F p (Function.update v i x) c m := by
  refine ⟨hm.1, ?_⟩
  intro n hn
  apply ahead_mono (hm.2 n hn)
  rw [gain_update_buyer (F.matching m hm.1), gain_update_buyer (F.matching n hn),
    if_pos (show UsesBuyer m i from ⟨j, he⟩)]
  split <;> linarith

theorem efficient_lower_seller (hm : Efficient F p v c m) (he : (i, j) ∈ m)
    {y : ℝ} (hy : y ≤ c j) : Efficient F p v (Function.update c j y) m := by
  refine ⟨hm.1, ?_⟩
  intro n hn
  apply ahead_mono (hm.2 n hn)
  rw [gain_update_seller (F.matching m hm.1), gain_update_seller (F.matching n hn),
    if_pos (show UsesSeller m j from ⟨i, he⟩)]
  split <;> linarith

theorem zero_cost_cover (hp : Function.Injective p) (hm : Efficient F p v c m)
    (he : (i, j) ∈ m) (hc : 0 ≤ c j)
    (hn : Efficient F p v (Function.update c j 0) n) : (i, j) ∈ n := by
  have heq : m = n := optimal_unique hp (efficient_lower_seller hm he hc) hn
  rw [← heq]
  exact he

theorem zero_cost_allowance [Fintype B] [Fintype S]
    (z : S → Allocation B S)
    (hz : ∀ j, Efficient F p v (Function.update c j 0) (z j))
    (hc : ∀ j, 0 ≤ c j) :
    (∑ i : B, ∑ j : S, if (i, j) ∈ z j then c j else 0) ≤ ∑ j : S, c j := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : UsesSeller (z j) j
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact le_of_eq (if_pos hi)
    · intro k _ hk
      apply if_neg
      intro hkj
      have hpair := (F.matching _ (hz j).1).2 (k, j) hkj (i, j) hi rfl
      exact hk (congrArg Prod.fst hpair)
  · have hem : ∀ i : B, (i, j) ∉ z j := fun i hi => h ⟨i, hi⟩
    simpa [hem] using hc j




/-! Comparisons with a fixed public priority, including ties. -/

theorem ahead_add {a b d : ℕ} {x y : ℝ}
    (hx : Ahead a b x) (hy : Ahead b d y) : Ahead a d (x + y) := by
  rcases hx with hx | ⟨hx, hab⟩ <;> rcases hy with hy | ⟨hy, hbd⟩
  · exact Or.inl (add_pos hx hy)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, le_trans hbd hab⟩

theorem optimal_of_ahead {α : Type*} {A : Finset α} {π : α → ℕ}
    {f : α → ℝ} {a b : α} (hb : Optimal A π f b) (ha : a ∈ A)
    (hab : Ahead (π a) (π b) (f a - f b)) : Optimal A π f a := by
  refine ⟨ha, ?_⟩
  intro d hd
  apply ahead_mono (ahead_add hab (hb.2 d hd))
  exact le_of_eq (by ring)

def ThresholdAt (P : ℝ → Prop) (k : ℝ) : Prop :=
  (∀ x, P x ↔ k ≤ x) ∨ (∀ x, P x ↔ k < x)

def UpperTest (P : ℝ → Prop) : Prop :=
  (∀ x, P x) ∨ ∃ k, ThresholdAt P k

theorem threshold_mono {P : ℝ → Prop} {k x y : ℝ}
    (h : ThresholdAt P k) (hxy : x ≤ y) (hx : P x) : P y := by
  rcases h with h | h
  · exact (h y).mpr (le_trans ((h x).mp hx) hxy)
  · exact (h y).mpr (lt_of_lt_of_le ((h x).mp hx) hxy)

theorem upper_test_mono {P : ℝ → Prop} {x y : ℝ}
    (h : UpperTest P) (hxy : x ≤ y) (hx : P x) : P y := by
  rcases h with h | ⟨k, hk⟩
  · exact h y
  · exact threshold_mono hk hxy hx

def BeatsGroup {α : Type*} (A : Finset α) (π : α → ℕ)
    (f : α → ℝ) (a : α) (z : ℝ) : Prop :=
  ∀ b ∈ A, Ahead (π a) (π b) (f a - f b + z)

theorem beats_group_threshold {α : Type*} {A : Finset α} {π : α → ℕ}
    {f : α → ℝ} {b : α} (a : α) (hb : Optimal A π f b) :
    ThresholdAt (BeatsGroup A π f a) (f b - f a) := by
  have test (z : ℝ) : BeatsGroup A π f a z ↔
      Ahead (π a) (π b) (f a - f b + z) := by
    constructor
    · exact fun h => h b hb.1
    · intro h d hd
      apply ahead_mono (ahead_add h (hb.2 d hd))
      exact le_of_eq (by ring)
  by_cases hp : π b ≤ π a
  · left
    intro z
    rw [test]
    constructor
    · intro h
      have := ahead_nonneg h
      linarith
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hp⟩
  · right
    intro z
    rw [test]
    constructor
    · rintro (h | ⟨_, h⟩)
      · linarith
      · exact (hp h).elim
    · intro h
      exact Or.inl (by linarith)

theorem beats_group_upper {α : Type*} (A : Finset α) (π : α → ℕ)
    (f : α → ℝ) (a : α) : UpperTest (BeatsGroup A π f a) := by
  by_cases h : A.Nonempty
  · obtain ⟨b, hb⟩ := optimal_exists A h π f
    exact Or.inr ⟨_, beats_group_threshold a hb⟩
  · left
    intro z b hb
    exact (h ⟨b, hb⟩).elim

/-! The residual gain removes the two reports under consideration. -/

def residualGain (v : B → ℝ) (c : S → ℝ) (i : B) (j : S)
    (m : Allocation B S) : ℝ :=
  gain v c m - (if UsesBuyer m i then v i else 0) +
    (if UsesSeller m j then c j else 0)

theorem residual_is_zero_report_gain (hm : IsMatching m)
    (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) :
    residualGain v c i j m =
      gain (Function.update v i 0) (Function.update c j 0) m := by
  rw [gain_update_seller hm, gain_update_buyer hm]
  by_cases hb : UsesBuyer m i <;> by_cases hs : UsesSeller m j <;>
    simp [residualGain, hb, hs] <;> ring

theorem edge_margin (hm : IsMatching m) (he : (i, j) ∈ m)
    (hn : IsMatching n) (v : B → ℝ) (c : S → ℝ) (x y : ℝ) :
    gain (Function.update v i x) (Function.update c j y) m -
      gain (Function.update v i x) (Function.update c j y) n =
    residualGain v c i j m - residualGain v c i j n +
      ((if UsesBuyer n i then 0 else x) -
       (if UsesSeller n j then 0 else y)) := by
  have hmb : UsesBuyer m i := ⟨j, he⟩
  have hms : UsesSeller m j := ⟨i, he⟩
  rw [gain_update_seller hm, gain_update_buyer hm,
    gain_update_seller hn, gain_update_buyer hn]
  by_cases hb : UsesBuyer n i <;> by_cases hs : UsesSeller n j <;>
    simp [residualGain, hmb, hms, hb, hs] <;> ring

theorem erased_avoids_endpoints (hm : IsMatching m) (he : (i, j) ∈ m) :
    ¬ UsesBuyer (m.erase (i, j)) i ∧ ¬ UsesSeller (m.erase (i, j)) j := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨hne, hk'⟩ := Finset.mem_erase.mp hk
    exact hne (hm.1 (i, k) hk' (i, j) he rfl)
  · rintro ⟨k, hk⟩
    obtain ⟨hne, hk'⟩ := Finset.mem_erase.mp hk
    exact hne (hm.2 (k, j) hk' (i, j) he rfl)

theorem erased_residual (hm : IsMatching m) (he : (i, j) ∈ m)
    (v : B → ℝ) (c : S → ℝ) :
    residualGain v c i j (m.erase (i, j)) = residualGain v c i j m := by
  obtain ⟨hb, hs⟩ := erased_avoids_endpoints hm he
  have hmb : UsesBuyer m i := ⟨j, he⟩
  have hms : UsesSeller m j := ⟨i, he⟩
  unfold residualGain
  rw [if_neg hb, if_neg hs, if_pos hmb, if_pos hms]
  linarith [gain_erase v c he]

def EdgeAt (F : Family B S) (p : Allocation B S → ℕ)
    (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) (x y : ℝ) : Prop :=
  ∃ m, Efficient F p (Function.update v i x) (Function.update c j y) m ∧
    (i, j) ∈ m

/-! The three tests in (6). D is evaluated at the negative seller report.
The first disjunct covers missing edges and permanent losses to competitors
using both endpoints. The tests retain the strict or weak priority convention. -/

theorem efficient_edge_shape (F : Family B S) (p : Allocation B S → ℕ)
    (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) :
    (∀ x y, ¬ EdgeAt F p v c i j x y) ∨
    ∃ (k : ℝ) (K D L : ℝ → Prop),
      0 ≤ k ∧ ThresholdAt K k ∧ UpperTest D ∧ UpperTest L ∧
      ∀ x y, EdgeAt F p v c i j x y ↔ K (x - y) ∧ D (-y) ∧ L x := by
  by_cases hw : ∃ x y, EdgeAt F p v c i j x y
  · obtain ⟨x₀, y₀, m, hm, he⟩ := hw
    let f := residualGain v c i j
    let N := F.feasible.filter (fun q => ¬ UsesBuyer q i ∧ ¬ UsesSeller q j)
    let B₁ := F.feasible.filter (fun q => UsesBuyer q i ∧ ¬ UsesSeller q j)
    let S₁ := F.feasible.filter (fun q => ¬ UsesBuyer q i ∧ UsesSeller q j)
    have hmatch := F.matching m hm.1
    have herase : m.erase (i, j) ∈ N := by
      exact Finset.mem_filter.mpr
        ⟨F.downward hm.1 (Finset.erase_subset _ _),
          erased_avoids_endpoints hmatch he⟩
    obtain ⟨n, hn⟩ := optimal_exists N ⟨_, herase⟩ p f
    have hk : 0 ≤ f n - f m := by
      have h := ahead_nonneg (hn.2 _ herase)
      have heq : f (m.erase (i, j)) = f m := erased_residual hmatch he v c
      rw [heq] at h
      exact h
    have shift (x y : ℝ) (q : Allocation B S) (hq : q ∈ F.feasible) :=
      edge_margin hmatch he (F.matching q hq) v c x y
    have both (q : Allocation B S) (hq : q ∈ F.feasible)
        (hb : UsesBuyer q i) (hs : UsesSeller q j) (x y : ℝ) :
        Ahead (p m) (p q)
          (gain (Function.update v i x) (Function.update c j y) m -
           gain (Function.update v i x) (Function.update c j y) q) := by
      have h := hm.2 q hq
      rw [shift x₀ y₀ q hq, if_pos hb, if_pos hs] at h
      rw [shift x y q hq, if_pos hb, if_pos hs]
      exact h
    right
    refine ⟨f n - f m, BeatsGroup N p f m, BeatsGroup B₁ p f m,
      BeatsGroup S₁ p f m, hk, beats_group_threshold m hn,
      beats_group_upper B₁ p f m, beats_group_upper S₁ p f m, ?_⟩
    intro x y
    constructor
    · rintro ⟨r, hr, her⟩
      have hopt : Efficient F p (Function.update v i x) (Function.update c j y) m :=
        optimal_of_ahead hr hm.1 (both r hr.1 ⟨j, her⟩ ⟨i, her⟩ x y)
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        obtain ⟨hq', hb, hs⟩ := Finset.mem_filter.mp hq
        have h := hopt.2 q hq'
        rw [shift x y q hq', if_neg hb, if_neg hs] at h
        exact h
      · intro q hq
        obtain ⟨hq', hb, hs⟩ := Finset.mem_filter.mp hq
        have h := hopt.2 q hq'
        rw [shift x y q hq', if_pos hb, if_neg hs, zero_sub] at h
        exact h
      · intro q hq
        obtain ⟨hq', hb, hs⟩ := Finset.mem_filter.mp hq
        have h := hopt.2 q hq'
        rw [shift x y q hq', if_neg hb, if_pos hs, sub_zero] at h
        exact h
    · rintro ⟨hK, hD, hL⟩
      refine ⟨m, ⟨hm.1, ?_⟩, he⟩
      intro q hq
      by_cases hb : UsesBuyer q i
      · by_cases hs : UsesSeller q j
        · exact both q hq hb hs x y
        · rw [shift x y q hq, if_pos hb, if_neg hs, zero_sub]
          exact hD q (Finset.mem_filter.mpr ⟨hq, hb, hs⟩)
      · by_cases hs : UsesSeller q j
        · rw [shift x y q hq, if_neg hb, if_pos hs, sub_zero]
          exact hL q (Finset.mem_filter.mpr ⟨hq, hb, hs⟩)
        · rw [shift x y q hq, if_neg hb, if_neg hs]
          exact hK q (Finset.mem_filter.mpr ⟨hq, hb, hs⟩)
  · exact Or.inl (fun x y h => hw ⟨x, y, h⟩)

theorem zero_cost_factorization (F : Family B S) (p : Allocation B S → ℕ)
    (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) :
    ∃ (k : ℝ) (K D : ℝ → Prop),
      0 ≤ k ∧ ThresholdAt K k ∧ UpperTest D ∧
      ∀ x y, 0 ≤ y → (EdgeAt F p v c i j x y ↔
        EdgeAt F p v c i j x 0 ∧ K (x - y) ∧ D (-y)) := by
  rcases efficient_edge_shape F p v c i j with h | ⟨k, K, D, L, hk, hK, hD, _, hs⟩
  · refine ⟨0, fun z => 0 ≤ z, fun _ => True, le_rfl,
      Or.inl (fun _ => Iff.rfl), Or.inl (fun _ => trivial), ?_⟩
    intro x y _
    exact ⟨fun he => (h x y he).elim, fun he => (h x 0 he.1).elim⟩
  · refine ⟨k, K, D, hk, hK, hD, ?_⟩
    intro x y hy
    rw [hs x y, hs x 0]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨⟨threshold_mono hK (by linarith : x - y ≤ x - 0) h₁,
        upper_test_mono hD (by linarith : -y ≤ -(0 : ℝ)) h₂, h₃⟩, h₁, h₂⟩
    · rintro ⟨⟨_, _, h₃⟩, h₁, h₂⟩
      exact ⟨h₁, h₂, h₃⟩

theorem edge_at_buyer_mono {x x' y : ℝ} (h : EdgeAt F p v c i j x y)
    (hx : x ≤ x') : EdgeAt F p v c i j x' y := by
  rcases efficient_edge_shape F p v c i j with hn | ⟨k, K, D, L, _, hK, _, hL, hs⟩
  · exact (hn x y h).elim
  · obtain ⟨ha, hb, hd⟩ := (hs x y).mp h
    exact (hs x' y).mpr ⟨threshold_mono hK (by linarith : x - y ≤ x' - y) ha,
      hb, upper_test_mono hL hx hd⟩

/-! Unilateral changes and invariance of the efficient partner. -/

theorem report_overwrite {α : Type*} [DecidableEq α] (f : α → ℝ)
    (a : α) (x y : ℝ) :
    Function.update (Function.update f a x) a y = Function.update f a y := by
  funext b
  by_cases h : b = a
  · subst b
    simp
  · simp [Function.update_of_ne h]

theorem report_self {α : Type*} [DecidableEq α] (f : α → ℝ) (a : α) :
    Function.update f a (f a) = f := by
  funext b
  by_cases h : b = a
  · subst b
    simp
  · simp [Function.update_of_ne h]

theorem efficient_buyer_fixed {x : ℝ} {j' : S} (hp : Function.Injective p)
    (hm : Efficient F p v c m) (he : (i, j) ∈ m)
    (hn : Efficient F p (Function.update v i x) c n) (he' : (i, j') ∈ n) :
    m = n := by
  rcases le_total (v i) x with h | h
  · exact optimal_unique hp (efficient_raise_buyer hm he h) hn
  · have h' := efficient_raise_buyer hn he' (x := v i)
      (by rw [Function.update_self]; exact h)
    rw [report_overwrite, report_self] at h'
    exact optimal_unique hp hm h'

theorem efficient_seller_fixed {y : ℝ} {i' : B} (hp : Function.Injective p)
    (hm : Efficient F p v c m) (he : (i, j) ∈ m)
    (hn : Efficient F p v (Function.update c j y) n) (he' : (i', j) ∈ n) :
    m = n := by
  rcases le_total y (c j) with h | h
  · exact optimal_unique hp (efficient_lower_seller hm he h) hn
  · have h' := efficient_lower_seller hn he' (y := c j)
      (by rw [Function.update_self]; exact h)
    rw [report_overwrite, report_self] at h'
    exact optimal_unique hp hm h'

/-! A conditional rank plan evaluated with a common seed across deviations.
The two reports are removed before the plan is selected. -/

structure RankPlan where
  fraction : ℝ → ℝ
  quantile : ℝ → ℝ
  above : ℝ → ℝ
  atom : ℝ → ℝ
  fraction_mem : ∀ y, 0 ≤ y → 0 ≤ fraction y ∧ fraction y ≤ 1
  fraction_anti : ∀ y y', 0 ≤ y → y ≤ y' → fraction y' ≤ fraction y
  quantile_anti : ∀ s t, 0 < s → s ≤ t → t ≤ 1 → quantile t ≤ quantile s

def RankPlan.Passes (r : RankPlan) (u x y : ℝ) : Prop :=
  0 < r.fraction y ∧
  (r.quantile (r.fraction y) < x ∨
    (x = r.quantile (r.fraction y) ∧ r.above x + u * r.atom x ≤ r.fraction y))

theorem RankPlan.price_le {r : RankPlan} {u x y : ℝ}
    (h : r.Passes u x y) : r.quantile (r.fraction y) ≤ x := by
  rcases h.2 with h | ⟨h, _⟩
  · exact h.le
  · exact le_of_eq h.symm

theorem RankPlan.raise_value {r : RankPlan} {u x x' y : ℝ}
    (h : r.Passes u x y) (hx : x ≤ x') : r.Passes u x' y := by
  rcases lt_or_eq_of_le hx with hx | hx
  · exact ⟨h.1, Or.inl (lt_of_le_of_lt (RankPlan.price_le h) hx)⟩
  · rw [← hx]
    exact h

theorem RankPlan.lower_cost {r : RankPlan} {u x y y' : ℝ}
    (h : r.Passes u x y) (hy : 0 ≤ y') (hy' : y' ≤ y) : r.Passes u x y' := by
  have hz := r.fraction_anti y' y hy hy'
  have hb := r.quantile_anti _ _ h.1 hz (r.fraction_mem y' hy).2
  refine ⟨lt_of_lt_of_le h.1 hz, ?_⟩
  rcases h.2 with hx | ⟨hx, hu⟩
  · exact Or.inl (lt_of_le_of_lt hb hx)
  · rcases lt_or_eq_of_le hb with hb | hb
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨hx.trans hb.symm, le_trans hu hz⟩

abbrev Plans (B S : Type*) := (B → ℝ) → (S → ℝ) → B → S → RankPlan
abbrev TradeRule (B S : Type*) := (B → ℝ) → (S → ℝ) → Allocation B S

def planAt (R : Plans B S) (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) : RankPlan :=
  R (Function.update v i 0) (Function.update c j 0) i j

def chosen (F : Family B S) (p : Allocation B S → ℕ)
    (v : B → ℝ) (c : S → ℝ) : Allocation B S :=
  Classical.choose (efficient_exists F p v c)

theorem chosen_efficient (F : Family B S) (p : Allocation B S → ℕ)
    (v : B → ℝ) (c : S → ℝ) : Efficient F p v c (chosen F p v c) :=
  Classical.choose_spec (efficient_exists F p v c)

def trades (F : Family B S) (p : Allocation B S → ℕ)
    (R : Plans B S) (u : B → S → ℝ) : TradeRule B S := fun v c =>
  (chosen F p v c).filter (fun e =>
    (planAt R v c e.1 e.2).Passes (u e.1 e.2) (v e.1) (c e.2))

variable {R : Plans B S} {u : B → S → ℝ}

theorem mem_trades : (i, j) ∈ trades F p R u v c ↔
    (i, j) ∈ chosen F p v c ∧ (planAt R v c i j).Passes (u i j) (v i) (c j) := by
  simp only [trades, Finset.mem_filter]

theorem trades_feasible (F : Family B S) (p : Allocation B S → ℕ)
    (R : Plans B S) (u : B → S → ℝ) (v : B → ℝ) (c : S → ℝ) :
    trades F p R u v c ∈ F.feasible := by
  apply retained_feasible (chosen_efficient F p v c)
  exact Finset.filter_subset _ _

theorem trades_buyer_up (hp : Function.Injective p)
    (he : (i, j) ∈ trades F p R u v c) {x : ℝ} (hx : v i ≤ x) :
    (i, j) ∈ trades F p R u (Function.update v i x) c := by
  obtain ⟨he₁, he₂⟩ := mem_trades.mp he
  have ho := efficient_raise_buyer (chosen_efficient F p v c) he₁ hx
  have heq := optimal_unique hp ho (chosen_efficient F p (Function.update v i x) c)
  apply mem_trades.mpr
  constructor
  · rw [← heq]
    exact he₁
  · simp only [planAt, report_overwrite, Function.update_self]
    exact RankPlan.raise_value he₂ hx

theorem trades_seller_down (hp : Function.Injective p)
    (he : (i, j) ∈ trades F p R u v c) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ c j) :
    (i, j) ∈ trades F p R u v (Function.update c j y) := by
  obtain ⟨he₁, he₂⟩ := mem_trades.mp he
  have ho := efficient_lower_seller (chosen_efficient F p v c) he₁ hy'
  have heq := optimal_unique hp ho (chosen_efficient F p v (Function.update c j y))
  apply mem_trades.mpr
  constructor
  · rw [← heq]
    exact he₁
  · simp only [planAt, report_overwrite, Function.update_self]
    exact RankPlan.lower_cost he₂ hy hy'

/-! Critical payments use the full nonnegative report domain. -/

structure Direct (B S : Type*) where
  allocation : TradeRule B S
  charge : (B → ℝ) → (S → ℝ) → B → ℝ
  receipt : (B → ℝ) → (S → ℝ) → S → ℝ

def Direct.buyerUtility (M : Direct B S) (v : B → ℝ) (c : S → ℝ)
    (i : B) (value : ℝ) : ℝ :=
  (if UsesBuyer (M.allocation v c) i then value else 0) - M.charge v c i

def Direct.sellerUtility (M : Direct B S) (v : B → ℝ) (c : S → ℝ)
    (j : S) (cost : ℝ) : ℝ :=
  M.receipt v c j - (if UsesSeller (M.allocation v c) j then cost else 0)

def Direct.DominantIR (M : Direct B S) : Prop :=
  (∀ (v : B → ℝ) (c : S → ℝ) (i : B) (x : ℝ), 0 ≤ v i → 0 ≤ x →
    0 ≤ M.buyerUtility v c i (v i) ∧
    M.buyerUtility (Function.update v i x) c i (v i) ≤ M.buyerUtility v c i (v i)) ∧
  (∀ (v : B → ℝ) (c : S → ℝ) (j : S) (y : ℝ), 0 ≤ c j → 0 ≤ y →
    0 ≤ M.sellerUtility v c j (c j) ∧
    M.sellerUtility v (Function.update c j y) j (c j) ≤ M.sellerUtility v c j (c j))

def winningValues (A : TradeRule B S) (v : B → ℝ) (c : S → ℝ) (i : B) : Set ℝ :=
  {x | 0 ≤ x ∧ UsesBuyer (A (Function.update v i x) c) i}

def winningCosts (A : TradeRule B S) (v : B → ℝ) (c : S → ℝ) (j : S) : Set ℝ :=
  {y | 0 ≤ y ∧ UsesSeller (A v (Function.update c j y)) j}

theorem winning_values_update (A : TradeRule B S) (v : B → ℝ) (c : S → ℝ)
    (i : B) (x : ℝ) :
    winningValues A (Function.update v i x) c i = winningValues A v c i := by
  apply Set.ext
  intro y
  simp only [winningValues, Set.mem_setOf_eq, report_overwrite]

theorem winning_costs_update (A : TradeRule B S) (v : B → ℝ) (c : S → ℝ)
    (j : S) (y : ℝ) :
    winningCosts A v (Function.update c j y) j = winningCosts A v c j := by
  apply Set.ext
  intro x
  simp only [winningCosts, Set.mem_setOf_eq, report_overwrite]

def critical (A : TradeRule B S) : Direct B S where
  allocation := A
  charge := fun v c i => if UsesBuyer (A v c) i then sInf (winningValues A v c i) else 0
  receipt := fun v c j => if UsesSeller (A v c) j then sSup (winningCosts A v c j) else 0

theorem critical_buyer_utility (A : TradeRule B S) (v : B → ℝ) (c : S → ℝ)
    (i : B) (w : ℝ) :
    (critical A).buyerUtility v c i w =
      if UsesBuyer (A v c) i then w - sInf (winningValues A v c i) else 0 := by
  by_cases h : UsesBuyer (A v c) i <;> simp [Direct.buyerUtility, critical, h]

theorem critical_seller_utility (A : TradeRule B S) (v : B → ℝ) (c : S → ℝ)
    (j : S) (w : ℝ) :
    (critical A).sellerUtility v c j w =
      if UsesSeller (A v c) j then sSup (winningCosts A v c j) - w else 0 := by
  by_cases h : UsesSeller (A v c) j <;> simp [Direct.sellerUtility, critical, h]

structure MonotoneTrade (A : TradeRule B S) : Prop where
  buyer : ∀ (v : B → ℝ) (c : S → ℝ) (i : B) (x : ℝ), v i ≤ x →
    UsesBuyer (A v c) i → UsesBuyer (A (Function.update v i x) c) i
  seller : ∀ (v : B → ℝ) (c : S → ℝ) (j : S) (y : ℝ), 0 ≤ y → y ≤ c j →
    UsesSeller (A v c) j → UsesSeller (A v (Function.update c j y)) j
  bounded : ∀ v c j, BddAbove (winningCosts A v c j)

theorem critical_truthful {A : TradeRule B S} (h : MonotoneTrade A) :
    (critical A).DominantIR := by
  constructor
  · intro v c i x hv hx
    simp only [critical_buyer_utility, winning_values_update]
    by_cases hw : UsesBuyer (A v c) i
    · have hm : v i ∈ winningValues A v c i := by
        refine ⟨hv, ?_⟩
        rw [report_self]
        exact hw
      have hb : BddBelow (winningValues A v c i) := ⟨0, fun _ ha => ha.1⟩
      have hn := sub_nonneg.mpr (csInf_le hb hm)
      rw [if_pos hw]
      refine ⟨hn, ?_⟩
      split
      · exact le_rfl
      · exact hn
    · rw [if_neg hw]
      refine ⟨le_rfl, ?_⟩
      split
      · rename_i hwin
        apply sub_nonpos.mpr
        apply le_csInf (show (winningValues A v c i).Nonempty from ⟨x, hx, hwin⟩)
        intro y hy
        apply le_of_not_gt
        intro hlt
        have h' := h.buyer (Function.update v i y) c i (v i)
          (by rw [Function.update_self]; exact hlt.le) hy.2
        rw [report_overwrite, report_self] at h'
        exact hw h'
      · exact le_rfl
  · intro v c j y hc hy
    simp only [critical_seller_utility, winning_costs_update]
    by_cases hw : UsesSeller (A v c) j
    · have hm : c j ∈ winningCosts A v c j := by
        refine ⟨hc, ?_⟩
        rw [report_self]
        exact hw
      have hn := sub_nonneg.mpr (le_csSup (h.bounded v c j) hm)
      rw [if_pos hw]
      refine ⟨hn, ?_⟩
      split
      · exact le_rfl
      · exact hn
    · rw [if_neg hw]
      refine ⟨le_rfl, ?_⟩
      split
      · rename_i hwin
        apply sub_nonpos.mpr
        apply csSup_le (show (winningCosts A v c j).Nonempty from ⟨y, hy, hwin⟩)
        intro x hx
        apply le_of_not_gt
        intro hlt
        have h' := h.seller v (Function.update c j x) j (c j) hc
          (by rw [Function.update_self]; exact hlt.le) hx.2
        rw [report_overwrite, report_self] at h'
        exact hw h'
      · exact le_rfl

theorem winning_cost_le_partner (hp : Function.Injective p)
    (he : (i, j) ∈ trades F p R u v c) :
    ∀ y ∈ winningCosts (trades F p R u) v c j, y ≤ v i := by
  intro y hy
  obtain ⟨_, i', hi'⟩ := hy
  have h₁ := (mem_trades.mp he).1
  have h₂ := (mem_trades.mp hi').1
  have heq := efficient_seller_fixed hp (chosen_efficient F p v c) h₁
    (chosen_efficient F p v (Function.update c j y)) h₂
  rw [heq] at h₁
  have hn := efficient_edge_nonneg (chosen_efficient F p v (Function.update c j y)) h₁
  rw [Function.update_self] at hn
  exact sub_nonneg.mp hn

theorem trades_monotone (F : Family B S) (p : Allocation B S → ℕ)
    (hp : Function.Injective p) (R : Plans B S) (u : B → S → ℝ) :
    MonotoneTrade (trades F p R u) := by
  constructor
  · intro v c i x hx h
    obtain ⟨j, hj⟩ := h
    exact ⟨j, trades_buyer_up hp hj hx⟩
  · intro v c j y hy hy' h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, trades_seller_down hp hi hy hy'⟩
  · intro v c j
    by_cases h : (winningCosts (trades F p R u) v c j).Nonempty
    · obtain ⟨y, _, i, he⟩ := h
      have hb := winning_cost_le_partner hp he
      rw [winning_costs_update] at hb
      exact ⟨v i, fun x hx => hb x hx⟩
    · exact ⟨0, fun y hy => (h ⟨y, hy⟩).elim⟩

theorem rank_mechanism_truthful (F : Family B S) (p : Allocation B S → ℕ)
    (hp : Function.Injective p) (R : Plans B S) (u : B → S → ℝ) :
    (∀ v c, (critical (trades F p R u)).allocation v c ∈ F.feasible) ∧
    (critical (trades F p R u)).DominantIR := by
  exact ⟨trades_feasible F p R u, critical_truthful (trades_monotone F p hp R u)⟩

theorem seller_receipt_le_partner (hp : Function.Injective p)
    (he : (i, j) ∈ trades F p R u v c) (hc : 0 ≤ c j) :
    (critical (trades F p R u)).receipt v c j ≤ v i := by
  have hw : UsesSeller (trades F p R u v c) j := ⟨i, he⟩
  have hm : c j ∈ winningCosts (trades F p R u) v c j := by
    refine ⟨hc, ?_⟩
    rw [report_self]
    exact hw
  simp only [critical, if_pos hw]
  apply csSup_le ⟨_, hm⟩
  exact fun y hy => winning_cost_le_partner hp he y hy

/-! The price identification isolates the quantile eligibility condition.
No assumptions on reports below the quantile are needed. -/

def quote (R : Plans B S) (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) : ℝ :=
  (planAt R v c i j).quantile ((planAt R v c i j).fraction (c j))

theorem buyer_charge_eq_quote (hp : Function.Injective p)
    (he : (i, j) ∈ trades F p R u v c)
    (hq : 0 ≤ quote R v c i j)
    (hfull : ∀ x, quote R v c i j < x → EdgeAt F p v c i j x (c j)) :
    (critical (trades F p R u)).charge v c i = quote R v c i j := by
  obtain ⟨he₁, he₂⟩ := mem_trades.mp he
  have hw : UsesBuyer (trades F p R u v c) i := ⟨j, he⟩
  have hv : 0 ≤ v i := le_trans hq (RankPlan.price_le he₂)
  have hm : v i ∈ winningValues (trades F p R u) v c i := by
    refine ⟨hv, ?_⟩
    rw [report_self]
    exact hw
  have hb : BddBelow (winningValues (trades F p R u) v c i) :=
    ⟨0, fun _ ha => ha.1⟩
  simp only [critical, if_pos hw]
  apply le_antisymm
  · by_contra hnot
    have hlt := lt_of_not_ge hnot
    let x := (quote R v c i j + sInf (winningValues (trades F p R u) v c i)) / 2
    have hx : quote R v c i j < x := by unfold x; linarith
    have hx' : x < sInf (winningValues (trades F p R u) v c i) := by
      unfold x
      linarith
    obtain ⟨n, hn, hen⟩ := hfull x hx
    rw [report_self] at hn
    have heq := optimal_unique hp hn (chosen_efficient F p (Function.update v i x) c)
    rw [heq] at hen
    have hxmem : x ∈ winningValues (trades F p R u) v c i := by
      refine ⟨le_trans hq hx.le, j, mem_trades.mpr ⟨hen, ?_⟩⟩
      simp only [planAt, report_overwrite, Function.update_self]
      exact ⟨he₂.1, Or.inl hx⟩
    exact (not_lt_of_ge (csInf_le hb hxmem)) hx'
  · apply le_csInf ⟨_, hm⟩
    intro x hx
    obtain ⟨_, j', hj'⟩ := hx
    obtain ⟨he'₁, he'₂⟩ := mem_trades.mp hj'
    have heq := efficient_buyer_fixed hp (chosen_efficient F p v c) he₁
      (chosen_efficient F p (Function.update v i x) c) he'₁
    rw [← heq] at he'₁
    have hj : j = j' := congrArg Prod.snd
      ((F.matching _ (chosen_efficient F p v c).1).1 (i, j) he₁ (i, j') he'₁ rfl)
    subst j'
    simp only [planAt, report_overwrite, Function.update_self] at he'₂
    exact RankPlan.price_le he'₂

end

/-! A finite-difference version of the surplus cutoff argument.
The conditional excess bound follows from diminishing increments of the
concave exponential-coordinate value curve. -/

noncomputable section

open MeasureTheory

theorem diminishing_increment_on {g : ℝ → ℝ} {C : Set ℝ}
    (hg : ConcaveOn ℝ C g) {x y d : ℝ}
    (hxm : x ∈ C) (hym : y + d ∈ C) (hxy : x ≤ y) (hd : 0 ≤ d) :
    g (y + d) - g y ≤ g (x + d) - g x := by
  rcases lt_or_eq_of_le hxy with hxy | hxy
  · have hp : 0 < y + d - x := by linarith
    let r := d / (y + d - x)
    have hr : 0 ≤ r := div_nonneg hd hp.le
    have hr' : r ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    have h₀ : 0 ≤ 1 - r := sub_nonneg.mpr hr'
    have hid : r * (y + d - x) = d := div_mul_cancel₀ _ hp.ne'
    have h₁ := hg.2 hxm hym h₀ hr (by ring)
    have h₂ := hg.2 hxm hym hr h₀ (by ring)
    simp only [smul_eq_mul] at h₁ h₂
    have harg₁ : (1 - r) * x + r * (y + d) = x + d := by
      linear_combination hid
    have harg₂ : r * x + (1 - r) * (y + d) = y := by
      linear_combination -hid
    rw [harg₁] at h₁
    rw [harg₂] at h₂
    linear_combination h₁ + h₂
  · subst y
    exact le_rfl

theorem diminishing_increment {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Ici 0) g) {x y d : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hd : 0 ≤ d) :
    g (y + d) - g y ≤ g (x + d) - g x := by
  exact diminishing_increment_on hg (x := x) (y := y) (d := d)
    hx (add_nonneg (le_trans hx hxy) hd) hxy hd

def RankGapOrder (W R : ℝ → ℝ) : Prop :=
  ∀ s y, 0 < s → s ≤ y → y ≤ 1 →
    y * (W s - R s) ≤ s * (W y - R y)

def shiftedTailValue {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * ∫ ω, g (-Real.log s + X ω) ∂μ

def shiftedTailRevenue (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * g (-Real.log s)

theorem shifted_tail_gap_order {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {g : ℝ → ℝ}
    (hX : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hg : ConcaveOn ℝ (Set.Ici 0) g)
    (hi : ∀ s, 0 < s → s ≤ 1 → Integrable (fun ω => g (-Real.log s + X ω)) μ) :
    RankGapOrder (shiftedTailValue μ X g) (shiftedTailRevenue g) := by
  intro s y hs hsy hy
  have hy₀ : 0 < y := lt_of_lt_of_le hs hsy
  have hs₁ := le_trans hsy hy
  have hlog : -Real.log y ≤ -Real.log s := neg_le_neg (Real.log_le_log hs hsy)
  have hlog₀ : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy₀.le hy)
  have hcomp :
      (∫ ω, (g (-Real.log s + X ω) - g (-Real.log s)) ∂μ) ≤
      (∫ ω, (g (-Real.log y + X ω) - g (-Real.log y)) ∂μ) := by
    apply integral_mono_ae ((hi s hs hs₁).sub (integrable_const _))
      ((hi y hy₀ hy).sub (integrable_const _))
    exact hX.mono (fun ω hω => diminishing_increment hg hlog₀ hlog hω)
  have reduce (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) :
      (∫ ω, (g (-Real.log q + X ω) - g (-Real.log q)) ∂μ) =
      (∫ ω, g (-Real.log q + X ω) ∂μ) - g (-Real.log q) := by
    rw [integral_sub (hi q hq hq') (integrable_const _)]
    simp [integral_const, Measure.real]
  rw [reduce s hs hs₁, reduce y hy₀ hy] at hcomp
  have hmul := mul_le_mul_of_nonneg_left hcomp (mul_nonneg hs.le hy₀.le)
  unfold shiftedTailValue shiftedTailRevenue
  linear_combination hmul

def pointSlack (W R : ℝ → ℝ) (t a c y rent target : ℝ) : ℝ :=
  W y - c * y - t * (W y - R y) - t * rent +
    (1 - t) * (1 - a) * c - (1 - t) * a * target

/-! The two maximization bounds are precisely the top-rank excess inequalities
at costs c and c+k. The two rent hypotheses concern the original and clipped
rules, and can be supplied by integrating eligibility. -/

theorem surplus_cutoff (W R : ℝ → ℝ) (t a c k y s D L Lz : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hW : W 0 = 0) (hR : R 0 = 0)
    (hg : RankGapOrder W R)
    (hD : ∀ q, 0 ≤ q → q ≤ 1 → W q - c * q ≤ D)
    (hcut : ∀ q, 0 ≤ q → q ≤ 1 →
      W q - (c + k) * q ≤ W s - (c + k) * s)
    (hprice : 0 < s → s < 1 → R s = (c + k) * s)
    (hr : Lz ≤ L) (hr' : Lz ≤ W s - (c + k) * s)
    (hbase : 0 ≤ pointSlack W R t a c y L D) :
    0 ≤ pointSlack W R t a c (min y s) Lz (W s - c * s) := by
  have hb : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht') ha
  have hb' : 0 ≤ 1 - (1 - t) * a := by
    have h := mul_le_mul_of_nonneg_right (show 1 - t ≤ 1 by linarith) ha
    linarith
  have hγ := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ha')
  have hγc := mul_nonneg hγ hc
  have hrent := mul_le_mul_of_nonneg_left hr ht
  rcases le_or_gt y s with hys | hsy
  · rw [min_eq_left hys]
    have hd := mul_le_mul_of_nonneg_left (hD s hs hs') hb
    unfold pointSlack at hbase ⊢
    linear_combination hbase + hrent + hd
  · rw [min_eq_right hsy.le]
    rcases eq_or_lt_of_le hs with hs₀ | hs₀
    · subst s
      have hL : Lz ≤ 0 := by simpa [hW] using hr'
      have hn := mul_nonpos_of_nonneg_of_nonpos ht hL
      unfold pointSlack
      rw [hW, hR]
      linear_combination hn + hγc
    · have hp := hprice hs₀ (lt_of_lt_of_le hsy hy')
      have hgap : 0 ≤ W s - R s := by
        rw [hp]
        have h := hcut 0 le_rfl zero_le_one
        simpa [hW] using h
      let m := (W s - R s) / s
      have hm : s * m = W s - R s := by
        unfold m
        rw [mul_comm, div_mul_cancel₀ _ hs₀.ne']
      have hm' : y * m ≤ W y - R y := by
        apply le_of_mul_le_mul_left _ hs₀
        calc
          s * (y * m) = y * (W s - R s) := by rw [← hm]; ring
          _ ≤ s * (W y - R y) := hg s y hs₀ hsy.le hy'
      by_cases hlarge : (1 - (1 - t) * a) * k ≤ t * m
      · have hbound : W y - c * y - (W s - c * s) ≤ k * (y - s) := by
          linear_combination hcut y hy hy'
        have hloss : (1 - (1 - t) * a) * (W y - c * y - (W s - c * s)) ≤
            t * ((W y - R y) - (W s - R s)) := by
          calc
            _ ≤ (1 - (1 - t) * a) * (k * (y - s)) :=
              mul_le_mul_of_nonneg_left hbound hb'
            _ = (1 - (1 - t) * a) * k * (y - s) := by ring
            _ ≤ t * m * (y - s) :=
              mul_le_mul_of_nonneg_right hlarge (sub_nonneg.mpr hsy.le)
            _ = t * (y * m - s * m) := by ring
            _ ≤ t * ((W y - R y) - (W s - R s)) := by
              apply mul_le_mul_of_nonneg_left _ ht
              rw [hm]
              exact sub_le_sub hm' le_rfl
        have hd := mul_le_mul_of_nonneg_left (hD y hy hy') hb
        unfold pointSlack at hbase ⊢
        linear_combination hbase + hrent + hd + hloss
      · have hsmall : t * (W s - R s) ≤ (1 - (1 - t) * a) * k * s := by
          calc
            _ = t * m * s := by rw [← hm]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge hlarge) hs
        have hterm := mul_nonneg hγ hgap
        have hRz := mul_le_mul_of_nonneg_left hr' ht
        rw [hp] at hsmall hterm
        unfold pointSlack
        rw [hp]
        linear_combination hsmall + hterm + hRz + hγc

end

end FE142


namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Classical

/-! Restricted integrals from the basic Bochner integral identities. -/

theorem restricted_real_const {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {A : Set X} (r : ℝ) :
    (∫ _ in A, r ∂ν) = ν.real A • r := by
  simp only [integral_const, Measure.real, Measure.restrict_apply_univ]

theorem real_indicator_parts {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {A : Set X} {f : X → ℝ}
    (hA : MeasurableSet A) (hf : Integrable f (ν.restrict A)) :
    Integrable (A.indicator f) ν ∧
    (∫ x, A.indicator f x ∂ν) = ∫ x in A, f x ∂ν := by
  have hin : f =ᵐ[ν.restrict A] A.indicator f := by
    apply (ae_restrict_mem hA).mono
    intro x hx
    exact (Set.indicator_of_mem hx f).symm
  have hout : (fun _ : X => (0 : ℝ)) =ᵐ[ν.restrict Aᶜ] A.indicator f := by
    apply (ae_restrict_mem hA.compl).mono
    intro x hx
    exact (Set.indicator_of_notMem hx f).symm
  have hi : Integrable (A.indicator f) (ν.restrict A) := hf.congr hin
  have hz : Integrable (fun _ : X => (0 : ℝ)) (ν.restrict Aᶜ) := by simp
  have ho : Integrable (A.indicator f) (ν.restrict Aᶜ) := hz.congr hout
  have hsplit : ν.restrict A + ν.restrict Aᶜ = ν :=
    Measure.restrict_add_restrict_compl hA
  have hint := hi.add_measure ho
  have heq := integral_add_measure hi ho
  rw [hsplit] at hint heq
  rw [← integral_congr_ae hin, ← integral_congr_ae hout] at heq
  exact ⟨hint, by simpa using heq⟩

theorem real_indicator_integrable {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {A : Set X} {f : X → ℝ}
    (hA : MeasurableSet A) (hf : Integrable f ν) :
    Integrable (A.indicator f) ν := by
  exact (real_indicator_parts hA
    (hf.mono_measure Measure.restrict_le_self)).1

theorem real_indicator_integral_restrict {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {A : Set X} {f : X → ℝ}
    (hA : MeasurableSet A) (hf : Integrable f (ν.restrict A)) :
    (∫ x, A.indicator f x ∂ν) = ∫ x in A, f x ∂ν := by
  exact (real_indicator_parts hA hf).2

theorem real_indicator_integral {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {A : Set X} {f : X → ℝ}
    (hA : MeasurableSet A) (hf : Integrable f ν) :
    (∫ x, A.indicator f x ∂ν) = ∫ x in A, f x ∂ν := by
  exact real_indicator_integral_restrict hA (hf.mono_measure Measure.restrict_le_self)

/-! Seller payments and counterfactual winning intervals. -/

variable {B S : Type*} [DecidableEq B] [DecidableEq S]
variable {F : Family B S} {p : Allocation B S → ℕ}
variable {v : B → ℝ} {c : S → ℝ} {i : B} {j : S}
variable {R : Plans B S} {u : B → S → ℝ}

def onEdge (m : Allocation B S) (i : B) (j : S) (x : ℝ) : ℝ :=
  if (i, j) ∈ m then x else 0

def extraCosts (A : TradeRule B S) (v : B → ℝ) (c : S → ℝ)
    (i : B) (j : S) : Set ℝ :=
  {q | c j < q ∧ (i, j) ∈ A v (Function.update c j q)}

theorem retained_seller_partner (hp : Function.Injective p)
    (he : (i, j) ∈ trades F p R u v c) {q : ℝ}
    (hw : UsesSeller (trades F p R u v (Function.update c j q)) j) :
    (i, j) ∈ trades F p R u v (Function.update c j q) := by
  obtain ⟨i', hi'⟩ := hw
  have h₁ := (mem_trades.mp he).1
  have h₂ := (mem_trades.mp hi').1
  have hn := chosen_efficient F p v (Function.update c j q)
  have heq := efficient_seller_fixed hp (chosen_efficient F p v c) h₁ hn h₂
  rw [heq] at h₁
  have hpair := (F.matching _ hn.1).2 (i, j) h₁ (i', j) h₂ rfl
  rw [hpair]
  exact hi'

theorem extraCosts_empty (hp : Function.Injective p) (hc : 0 ≤ c j)
    (he : (i, j) ∉ trades F p R u v c) :
    extraCosts (trades F p R u) v c i j = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hd := trades_seller_down hp hq.2 (y := c j) hc
    (by rw [Function.update_self]; exact hq.1.le)
  rw [report_overwrite, report_self] at hd
  exact he hd

theorem extraCosts_interval (hp : Function.Injective p) (hc : 0 ≤ c j)
    (he : (i, j) ∈ trades F p R u v c) :
    c j ≤ (critical (trades F p R u)).receipt v c j ∧
    (extraCosts (trades F p R u) v c i j =
        Set.Ioo (c j) ((critical (trades F p R u)).receipt v c j) ∨
     extraCosts (trades F p R u) v c i j =
        Set.Ioc (c j) ((critical (trades F p R u)).receipt v c j)) := by
  let A := trades F p R u
  let W := winningCosts A v c j
  let E := extraCosts A v c i j
  have hw : UsesSeller (A v c) j := ⟨i, he⟩
  have hm : c j ∈ W := by
    refine ⟨hc, ?_⟩
    rw [report_self]
    exact hw
  have hb : BddAbove W := (trades_monotone F p hp R u).bounded v c j
  have hprice : (critical A).receipt v c j = sSup W := by
    exact if_pos hw
  change c j ≤ (critical A).receipt v c j ∧
    (E = Set.Ioo (c j) ((critical A).receipt v c j) ∨
     E = Set.Ioc (c j) ((critical A).receipt v c j))
  rw [hprice]
  refine ⟨le_csSup hb hm, ?_⟩
  have hu : E ⊆ Set.Ioc (c j) (sSup W) := by
    intro q hq
    refine ⟨hq.1, le_csSup hb ?_⟩
    exact ⟨le_trans hc hq.1.le, i, hq.2⟩
  have hl : Set.Ioo (c j) (sSup W) ⊆ E := by
    intro q hq
    by_contra hn
    apply (not_le_of_gt hq.2)
    apply csSup_le (show W.Nonempty from ⟨_, hm⟩)
    intro y hy
    apply le_of_not_gt
    intro hqy
    have he' := retained_seller_partner hp he (q := y) hy.2
    have hd := trades_seller_down hp he' (y := q) (le_trans hc hq.1.le)
      (by rw [Function.update_self]; exact hqy.le)
    rw [report_overwrite] at hd
    exact hn ⟨hq.1, hd⟩
  by_cases htop : sSup W ∈ E
  · right
    apply Set.Subset.antisymm hu
    intro q hq
    rcases lt_or_eq_of_le hq.2 with hlt | heq
    · exact hl ⟨hq.1, hlt⟩
    · rw [heq]
      exact htop
  · left
    apply Set.Subset.antisymm _ hl
    intro q hq
    obtain ⟨hlo, hhi⟩ := hu hq
    refine ⟨hlo, lt_of_le_of_ne hhi ?_⟩
    intro heq
    apply htop
    rw [← heq]
    exact hq

theorem critical_edge_rent (hp : Function.Injective p) (hc : 0 ≤ c j)
    (i : B) :
    MeasurableSet (extraCosts (trades F p R u) v c i j) ∧
    (∫ _ in extraCosts (trades F p R u) v c i j, (1 : ℝ)) =
      onEdge (trades F p R u v c) i j
        ((critical (trades F p R u)).receipt v c j - c j) := by
  by_cases he : (i, j) ∈ trades F p R u v c
  · obtain ⟨hle, h | h⟩ := extraCosts_interval hp hc he
    · rw [h]
      refine ⟨measurableSet_Ioo, ?_⟩
      rw [restricted_real_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
      simp [onEdge, he]
    · rw [h]
      refine ⟨measurableSet_Ioc, ?_⟩
      rw [restricted_real_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
      simp [onEdge, he]
  · rw [extraCosts_empty hp hc he]
    exact ⟨MeasurableSet.empty, by simp [onEdge, he]⟩

def edgeBalance (M : Direct B S) (v : B → ℝ) (c : S → ℝ)
    (i : B) (j : S) : ℝ :=
  onEdge (M.allocation v c) i j (M.charge v c i) -
    onEdge (M.allocation v c) i j (M.receipt v c j)

theorem critical_edge_balance (hp : Function.Injective p) (hc : 0 ≤ c j)
    (hprice : (i, j) ∈ trades F p R u v c →
      0 ≤ quote R v c i j ∧
      ∀ x, quote R v c i j < x → EdgeAt F p v c i j x (c j)) :
    edgeBalance (critical (trades F p R u)) v c i j =
      onEdge (trades F p R u v c) i j (quote R v c i j - c j) -
      ∫ _ in extraCosts (trades F p R u) v c i j, (1 : ℝ) := by
  rw [(critical_edge_rent (F := F) (R := R) (u := u) (v := v) hp hc i).2]
  unfold edgeBalance
  change onEdge (trades F p R u v c) i j
      ((critical (trades F p R u)).charge v c i) -
    onEdge (trades F p R u v c) i j
      ((critical (trades F p R u)).receipt v c j) = _
  by_cases he : (i, j) ∈ trades F p R u v c
  · obtain ⟨hq, hfull⟩ := hprice he
    rw [buyer_charge_eq_quote hp he hq hfull]
    have hw (x : ℝ) : onEdge (trades F p R u v c) i j x = x := if_pos he
    simp only [hw]
    ring
  · have hl (x : ℝ) : onEdge (trades F p R u v c) i j x = 0 := if_neg he
    simp only [hl, sub_zero]

/-! Market accounting for an arbitrary downward-closed matching family. -/

variable [Fintype B] [Fintype S]

def Direct.netReceipts (M : Direct B S) (v : B → ℝ) (c : S → ℝ) : ℝ :=
  (∑ i : B, M.charge v c i) - ∑ j : S, M.receipt v c j

theorem sum_onEdge_gain (m : Allocation B S) (v : B → ℝ) (c : S → ℝ) :
    (∑ i : B, ∑ j : S, onEdge m i j (v i - c j)) = gain v c m := by
  calc
    _ = ∑ e : B × S, if e ∈ m then v e.1 - c e.2 else 0 := by
      simp only [Fintype.sum_prod_type, onEdge]
    _ = _ := by
      have h : Finset.univ.filter (fun e : B × S => e ∈ m) = m := by
        ext e
        simp
      unfold gain
      rw [← Finset.sum_filter, h]

theorem sum_critical_balance (A : TradeRule B S) (v : B → ℝ) (c : S → ℝ)
    (hm : IsMatching (A v c)) :
    (∑ i : B, ∑ j : S, edgeBalance (critical A) v c i j) =
      (critical A).netReceipts v c := by
  unfold edgeBalance Direct.netReceipts
  simp only [Finset.sum_sub_distrib]
  refine congrArg₂ (fun x y : ℝ => x - y) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : UsesBuyer (A v c) i
    · obtain ⟨j, hj⟩ := h
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · exact if_pos hj
      · intro k _ hk
        apply if_neg
        intro he
        exact hk (congrArg Prod.snd (hm.1 (i, k) he (i, j) hj rfl))
    · have hem : ∀ j : S, (i, j) ∉ A v c := fun j hj => h ⟨j, hj⟩
      simp [critical, onEdge, hem, h]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : UsesSeller (A v c) j
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact if_pos hi
      · intro k _ hk
        apply if_neg
        intro he
        exact hk (congrArg Prod.fst (hm.2 (k, j) he (i, j) hi rfl))
    · have hem : ∀ i : B, (i, j) ∉ A v c := fun i hi => h ⟨i, hi⟩
      simp [critical, onEdge, hem, h]

def edgeScore (F : Family B S) (p : Allocation B S → ℕ)
    (A : TradeRule B S) (t a : ℝ) (v : B → ℝ) (c : S → ℝ)
    (i : B) (j : S) : ℝ :=
  (1 - t) * onEdge (A v c) i j (v i - c j) +
    t * edgeBalance (critical A) v c i j +
    (1 - t) * (1 - a) *
      onEdge (chosen F p v (Function.update c j 0)) i j (c j) -
    (1 - t) * a * onEdge (chosen F p v c) i j (v i - c j)

theorem sum_edgeScore_le (F : Family B S) (p : Allocation B S → ℕ)
    (A : TradeRule B S) (v : B → ℝ) (c : S → ℝ)
    (hm : IsMatching (A v c)) {t a : ℝ} (ht : t ≤ 1) (ha : a ≤ 1)
    (hc : ∀ j, 0 ≤ c j) :
    (∑ i : B, ∑ j : S, edgeScore F p A t a v c i j) ≤
      (1 - t) * (welfare v c (A v c) - a * welfare v c (chosen F p v c)) +
        t * (critical A).netReceipts v c := by
  have hz : (∑ i : B, ∑ j : S,
      onEdge (chosen F p v (Function.update c j 0)) i j (c j)) ≤ ∑ j : S, c j := by
    exact zero_cost_allowance (F := F) (p := p) (v := v) (c := c)
      (fun j => chosen F p v (Function.update c j 0))
      (fun j => chosen_efficient F p v (Function.update c j 0)) hc
  have hall := mul_le_mul_of_nonneg_left hz
    (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha))
  simp only [edgeScore, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [sum_onEdge_gain, sum_critical_balance A v c hm, sum_onEdge_gain]
  unfold welfare
  linear_combination hall

end

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Classical

/-! Integration of the accounting inequality. The sample space may include
all reports and all the independent random seeds. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem finite_integral_nonneg {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (h : ∀ i, Integrable (f i) μ ∧ 0 ≤ ∫ ω, f i ω ∂μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ ∧
      0 ≤ ∫ ω, ∑ i ∈ s, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(h i).1.add ih.1, ?_⟩
    rw [integral_add (h i).1 ih.1]
    exact add_nonneg (h i).2 ih.2

theorem integrate_weighted_bound {g w f r : Ω → ℝ} {t a : ℝ}
    (hg : Integrable g μ) (hg₀ : 0 ≤ ∫ ω, g ω ∂μ)
    (hw : Integrable w μ) (hf : Integrable f μ) (hr : Integrable r μ)
    (h : ∀ᵐ ω ∂μ, g ω ≤ (1 - t) * (w ω - a * f ω) + t * r ω) :
    0 ≤ (1 - t) * ((∫ ω, w ω ∂μ) - a * (∫ ω, f ω ∂μ)) +
      t * (∫ ω, r ω ∂μ) := by
  have h₁ : Integrable (fun ω => (1 - t) * (w ω - a * f ω)) μ :=
    (hw.sub (hf.const_mul a)).const_mul (1 - t)
  have h₂ : Integrable (fun ω => t * r ω) μ := hr.const_mul t
  have hi : Integrable (fun ω => (1 - t) * (w ω - a * f ω) + t * r ω) μ :=
    h₁.add h₂
  have hb : 0 ≤ ∫ ω, (1 - t) * (w ω - a * f ω) + t * r ω ∂μ :=
    le_trans hg₀ (integral_mono_ae hg hi h)
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    integral_sub hw (hf.const_mul a), integral_const_mul] at hb
  exact hb

theorem expected_edge_accounting {B S : Type*} [DecidableEq B] [DecidableEq S]
    [Fintype B] [Fintype S] (F : Family B S) (p : Allocation B S → ℕ)
    (A : Ω → TradeRule B S) (v : Ω → B → ℝ) (c : Ω → S → ℝ)
    {t a : ℝ} (ht : t ≤ 1) (ha : a ≤ 1)
    (hprof : ∀ᵐ ω ∂μ, A ω (v ω) (c ω) ∈ F.feasible ∧ ∀ j, 0 ≤ c ω j)
    (hw : Integrable (fun ω => welfare (v ω) (c ω) (A ω (v ω) (c ω))) μ)
    (hf : Integrable (fun ω => welfare (v ω) (c ω) (chosen F p (v ω) (c ω))) μ)
    (hr : Integrable (fun ω => (critical (A ω)).netReceipts (v ω) (c ω)) μ)
    (hedge : ∀ i j,
      Integrable (fun ω => edgeScore F p (A ω) t a (v ω) (c ω) i j) μ ∧
      0 ≤ ∫ ω, edgeScore F p (A ω) t a (v ω) (c ω) i j ∂μ) :
    0 ≤ (1 - t) *
      ((∫ ω, welfare (v ω) (c ω) (A ω (v ω) (c ω)) ∂μ) -
        a * (∫ ω, welfare (v ω) (c ω) (chosen F p (v ω) (c ω)) ∂μ)) +
      t * (∫ ω, (critical (A ω)).netReceipts (v ω) (c ω) ∂μ) := by
  let e : B → S → Ω → ℝ := fun i j ω =>
    edgeScore F p (A ω) t a (v ω) (c ω) i j
  have hs := finite_integral_nonneg (μ := μ) Finset.univ
    (fun (i : B) (ω : Ω) => ∑ j : S, e i j ω)
    (fun i => finite_integral_nonneg (μ := μ) Finset.univ (e i) (hedge i))
  refine integrate_weighted_bound hs.1 hs.2 hw hf hr ?_
  apply hprof.mono
  intro ω hω
  exact sum_edgeScore_le F p (A ω) (v ω) (c ω)
    (F.matching _ hω.1) ht ha hω.2

end

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Classical

/-! Integral convergence for integrands that eventually stabilize at
almost every sample point. We derive the required approximation directly
from monotone convergence for nonnegative integrals. -/

section

open scoped ENNReal

theorem integral_approx_on_cover {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {g : X → ℝ} (hg : Integrable g ν)
    (hgm : Measurable g) (hgn : ∀ x, 0 ≤ g x)
    (E : ℕ → Set X) (hm : ∀ n, MeasurableSet (E n))
    (hmono : Monotone E) (hcover : ∀ᵐ x ∂ν, ∃ n, x ∈ E n)
    {a : ℝ} (ha : a < ∫ x, g x ∂ν) :
    ∃ n, a < ∫ x, (E n).indicator g x ∂ν := by
  let F : ℕ → X → ℝ := fun n => (E n).indicator g
  have hi (n : ℕ) : Integrable (F n) ν := real_indicator_integrable (hm n) hg
  have hn (n : ℕ) (x : X) : 0 ≤ F n x := by
    by_cases hx : x ∈ E n
    · simpa only [F, Set.indicator_of_mem hx] using hgn x
    · simp [F, hx]
  let H : ℕ → X → ℝ≥0∞ := fun n x => ENNReal.ofReal (F n x)
  have hh (n : ℕ) : Measurable (H n) := (hgm.indicator (hm n)).ennreal_ofReal
  have hH : Monotone H := by
    intro n m hnm x
    change ENNReal.ofReal (F n x) ≤ ENNReal.ofReal (F m x)
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : x ∈ E n
    · have hx' : x ∈ E m := hmono hnm hx
      simp only [F, Set.indicator_of_mem hx, Set.indicator_of_mem hx', le_refl]
    · rw [show F n x = 0 from Set.indicator_of_notMem hx g]
      exact hn m x
  have heq : (fun x => ENNReal.ofReal (g x)) =ᵐ[ν] (fun x => ⨆ n, H n x) := by
    apply hcover.mono
    intro x hx
    obtain ⟨n, hn'⟩ := hx
    change ENNReal.ofReal (g x) = ⨆ k, H k x
    apply le_antisymm
    · apply le_iSup_of_le n
      simp only [H, F, Set.indicator_of_mem hn', le_refl]
    · refine iSup_le fun k => ?_
      by_cases hk : x ∈ E k
      · simp only [H, F, Set.indicator_of_mem hk, le_refl]
      · simp [H, F, hk]
  by_contra hbad
  have hupper (n : ℕ) : (∫ x, F n x ∂ν) ≤ a :=
    le_of_not_gt (fun h => hbad ⟨n, h⟩)
  have ha₀ : 0 ≤ a := le_trans (integral_nonneg (hn 0)) (hupper 0)
  have hbound : (∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≤ ENNReal.ofReal a := by
    rw [lintegral_congr_ae heq, lintegral_iSup hh hH]
    refine iSup_le fun n => ?_
    have hfin : (∫⁻ x, H n x ∂ν) < ⊤ := by
      have hf : (∫⁻ x, ‖F n x‖ₑ ∂ν) < ⊤ := (hi n).hasFiniteIntegral
      have hnorm (x : X) : ‖F n x‖ₑ = H n x := by
        change ‖F n x‖ₑ = ENNReal.ofReal (F n x)
        rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (hn n x)]
      simp only [hnorm] at hf
      exact hf
    have hreal : (∫ x, F n x ∂ν) = (∫⁻ x, H n x ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hn n))
        (hi n).aestronglyMeasurable
    rw [← ENNReal.ofReal_toReal hfin.ne, ← hreal]
    exact ENNReal.ofReal_le_ofReal (hupper n)
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal ha₀, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall hgn) hg.aestronglyMeasurable] at hl
  exact (not_le_of_gt ha) hl

theorem integral_limit_of_stabilization {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {f : ℕ → X → ℝ} {l : X → ℝ} (g : X → ℝ)
    (hi : ∀ n, Integrable (f n) ν) (hg : Integrable g ν) (hl : Integrable l ν)
    (hdom : ∀ n, ∀ᵐ x ∂ν, ‖f n x - l x‖ ≤ g x)
    (hstab : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, l x = f n x) :
    Tendsto (fun n => ∫ x, f n x ∂ν) atTop (𝓝 (∫ x, l x ∂ν)) := by
  have hgm : AEMeasurable g ν := hg.aestronglyMeasurable.aemeasurable
  let G : X → ℝ := fun x => ‖hgm.mk g x‖
  have hG : Measurable G := hgm.measurable_mk.norm
  have hgn (x : X) : 0 ≤ G x := norm_nonneg _
  have hGi : Integrable G ν := (hg.congr hgm.ae_eq_mk).norm
  have hge : ∀ᵐ x ∂ν, g x ≤ G x := by
    apply hgm.ae_eq_mk.mono
    intro x hx
    change g x = hgm.mk g x at hx
    change g x ≤ ‖hgm.mk g x‖
    rw [hx, Real.norm_eq_abs]
    exact le_abs_self _
  let e : ℕ → X → ℝ := fun n x => f n x - l x
  have hem (n : ℕ) : AEMeasurable (e n) ν :=
    ((hi n).sub hl).aestronglyMeasurable.aemeasurable
  let e' : ℕ → X → ℝ := fun n => (hem n).mk (e n)
  have heq : ∀ᵐ x ∂ν, ∀ n, e n x = e' n x :=
    ae_all_iff.mpr (fun n => (hem n).ae_eq_mk)
  let E : ℕ → Set X := fun n => {x | ∀ m : ℕ, n ≤ m → e' m x = 0}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    have he : E n = ⋂ m : ℕ, {x | n ≤ m → e' m x = 0} := by
      ext x
      simp [E]
    rw [he]
    apply MeasurableSet.iInter
    intro m
    by_cases hm : n ≤ m
    · simp only [hm, true_implies]
      exact (hem m).measurable_mk (measurableSet_singleton (0 : ℝ))
    · simp [hm]
  have hmono : Monotone E := by
    intro n m hnm x hx k hk
    exact hx k (le_trans hnm hk)
  have hcover : ∀ᵐ x ∂ν, ∃ n, x ∈ E n := by
    apply (hstab.and heq).mono
    intro x hx
    obtain ⟨n, hn⟩ := eventually_atTop.1 hx.1
    refine ⟨n, ?_⟩
    intro m hm
    rw [← hx.2 m]
    exact sub_eq_zero.mpr (hn m hm).symm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := integral_approx_on_cover hGi hG hgn E hE hmono hcover
    (sub_lt_self _ hε)
  have hI := real_indicator_integrable (hE N) hGi
  refine (eventually_ge_atTop N).mono ?_
  intro n hn
  have hcomp : (∫ x, ‖f n x - l x‖ ∂ν) ≤
      ∫ x, G x - (E N).indicator G x ∂ν := by
    apply integral_mono_ae ((hi n).sub hl).norm (hGi.sub hI)
    apply (heq.and ((hdom n).and hge)).mono
    intro x hx
    change ‖f n x - l x‖ ≤ G x - (E N).indicator G x
    by_cases hmem : x ∈ E N
    · have hz : f n x - l x = 0 := (hx.1 n).trans (hmem n hn)
      rw [Set.indicator_of_mem hmem, hz, norm_zero, sub_self]
    · rw [Set.indicator_of_notMem hmem, sub_zero]
      exact le_trans hx.2.1 hx.2.2
  rw [integral_sub hGi hI] at hcomp
  change dist (∫ x, f n x ∂ν) (∫ x, l x ∂ν) < ε
  rw [dist_eq_norm, ← integral_sub (hi n) hl]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  linarith only [hcomp, hN]

end

/-! A calculus-free bound on rents of allocations below eligibility.
The maximizers may be either endpoint of a flat maximizing interval. -/

structure EligibleRanks (W : ℝ → ℝ) (k : ℝ) (s : ℝ → ℝ) : Prop where
  mem : ∀ q, 0 ≤ q → 0 ≤ s q ∧ s q ≤ 1
  best : ∀ q, 0 ≤ q → ∀ x, 0 ≤ x → x ≤ 1 →
    W x - (q + k) * x ≤ W (s q) - (q + k) * s q

variable {W s z : ℝ → ℝ} {k c : ℝ}

theorem EligibleRanks.anti (h : EligibleRanks W k s) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : s y ≤ s x := by
  rcases lt_or_eq_of_le hxy with hxy | hxy
  · have hy := le_trans hx hxy.le
    have h₁ := h.best x hx (s y) (h.mem y hy).1 (h.mem y hy).2
    have h₂ := h.best y hy (s x) (h.mem x hx).1 (h.mem x hx).2
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hxy)
    linear_combination h₁ + h₂
  · rw [hxy]

theorem EligibleRanks.excess_nonneg (h : EligibleRanks W k s)
    (hW : W 0 = 0) (hc : 0 ≤ c) :
    0 ≤ W (s c) - (c + k) * s c := by
  simpa [hW] using h.best c hc 0 le_rfl zero_le_one

theorem rent_mesh_of_steps {H : ℝ → ℝ}
    (hmem : ∀ q, 0 ≤ q → 0 ≤ s q ∧ s q ≤ 1)
    (hanti : ∀ x y, 0 ≤ x → x ≤ y → s y ≤ s x)
    (hn : ∀ q, 0 ≤ q → 0 ≤ H q)
    (hsteps : ∀ x y, 0 ≤ x → x ≤ y → (y - x) * s y ≤ H x - H y)
    (hc : 0 ≤ c) (hz : ∀ q, c ≤ q → z q ≤ s q)
    (hi : ∀ x y : ℝ, c ≤ x → Integrable z (volume.restrict (Set.Ioc x y)))
    {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    (∫ q in Set.Ioc c (c + (n : ℝ) * d), z q) ≤ H c + d := by
  let b : ℕ → ℝ := fun l => c + (l : ℝ) * d
  have hcb (l : ℕ) : c ≤ b l :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg l) hd)
  have hmesh (l : ℕ) :
      (∫ q in Set.Ioc c (b l), z q) ≤
        H c - H (b l) + d * (s c - s (b l)) := by
    induction l with
    | zero => simp [b]
    | succ l ih =>
      have hlen : b (l + 1) - b l = d := by
        simp only [b, Nat.cast_succ]
        ring
      have hstep : b l ≤ b (l + 1) := by linarith
      have ha := le_trans hc (hcb l)
      have hdiff : d * s (b (l + 1)) ≤ H (b l) - H (b (l + 1)) := by
        rw [← hlen]
        exact hsteps _ _ ha hstep
      have hi₀ := hi c (b l) le_rfl
      have hi₁ := hi (b l) (b (l + 1)) (hcb l)
      have hbound : (∫ q in Set.Ioc (b l) (b (l + 1)), z q) ≤ d * s (b l) := by
        letI : IsFiniteMeasure (volume.restrict (Set.Ioc (b l) (b (l + 1)))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]
              exact ENNReal.ofReal_lt_top⟩
        have hct : Integrable (fun _ : ℝ => s (b l))
            (volume.restrict (Set.Ioc (b l) (b (l + 1)))) := integrable_const _
        have hm : (∫ q in Set.Ioc (b l) (b (l + 1)), z q) ≤
            (∫ _ in Set.Ioc (b l) (b (l + 1)), s (b l)) := by
          apply integral_mono_ae hi₁ hct
          apply (ae_restrict_mem measurableSet_Ioc).mono
          intro q hq
          exact le_trans (hz q (le_trans (hcb l) hq.1.le)) (hanti _ _ ha hq.1.le)
        rw [restricted_real_const, Measure.real, Real.volume_Ioc, hlen,
          ENNReal.toReal_ofReal hd, smul_eq_mul] at hm
        exact hm
      have hdis : Disjoint (Set.Ioc c (b l)) (Set.Ioc (b l) (b (l + 1))) := by
        exact Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy.1)
      have hunion : Set.Ioc c (b l) ∪ Set.Ioc (b l) (b (l + 1)) =
          Set.Ioc c (b (l + 1)) := by
        ext q
        constructor
        · rintro (hq | hq)
          · exact ⟨hq.1, le_trans hq.2 hstep⟩
          · exact ⟨lt_of_le_of_lt (hcb l) hq.1, hq.2⟩
        · intro hq
          rcases le_or_gt q (b l) with hq' | hq'
          · exact Or.inl ⟨hq.1, hq'⟩
          · exact Or.inr ⟨hq', hq.2⟩
      rw [← hunion, Measure.restrict_union hdis measurableSet_Ioc,
        integral_add_measure hi₀ hi₁]
      linear_combination ih + hbound + hdiff
  have hb := le_trans hc (hcb n)
  have hpos : 0 ≤ H (b n) := hn _ hb
  have hs₀ := mul_nonneg hd (hmem (b n) hb).1
  have hs₁ := mul_le_mul_of_nonneg_left (hmem c hc).2 hd
  change (∫ q in Set.Ioc c (b n), z q) ≤ H c + d
  linear_combination hmesh n + hpos + hs₀ + hs₁

theorem rent_mesh_le (h : EligibleRanks W k s) (hW : W 0 = 0)
    (hc : 0 ≤ c) (hz : ∀ q, c ≤ q → z q ≤ s q)
    (hi : Integrable z (volume.restrict (Set.Ioi c)))
    {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    (∫ q in Set.Ioc c (c + (n : ℝ) * d), z q) ≤
      W (s c) - (c + k) * s c + d := by
  refine rent_mesh_of_steps (s := s)
    (H := fun q => W (s q) - (q + k) * s q) h.mem
    (fun _ _ hx hxy => h.anti hx hxy)
    (fun _ hx => h.excess_nonneg hW hx) ?_ hc hz ?_ hd n
  · intro x y hx hxy
    have hy := le_trans hx hxy
    have ht := h.best x hx (s y) (h.mem y hy).1 (h.mem y hy).2
    linear_combination ht
  · intro x y hx
    have hsub : Set.Ioc x y ⊆ Set.Ioi c := by
      intro q hq
      exact lt_of_le_of_lt hx hq.1
    apply hi.mono_measure
    apply Measure.restrict_mono <;> first | exact hsub | exact le_rfl

theorem eligible_rent_bound (h : EligibleRanks W k s) (hW : W 0 = 0)
    (hc : 0 ≤ c) (hz : ∀ q, c ≤ q → 0 ≤ z q ∧ z q ≤ s q)
    (hi : Integrable z (volume.restrict (Set.Ioi c))) :
    (∫ q in Set.Ioi c, z q) ≤ W (s c) - (c + k) * s c := by
  by_contra hnot
  let d := ((∫ q in Set.Ioi c, z q) - (W (s c) - (c + k) * s c)) / 2
  have hd : 0 < d := by
    unfold d
    linarith
  let U : ℕ → Set ℝ := fun n => Set.Ioc c (c + (n : ℝ) * d)
  let f : ℕ → ℝ → ℝ := fun n => (U n).indicator z
  have hU (n : ℕ) : MeasurableSet (U n) := measurableSet_Ioc
  have hlim : Tendsto (fun n => ∫ q in Set.Ioi c, f n q) atTop
      (𝓝 (∫ q in Set.Ioi c, z q)) := by
    refine integral_limit_of_stabilization z ?_ hi hi ?_ ?_
    · intro n
      exact real_indicator_integrable (hU n) hi
    · intro n
      apply (ae_restrict_mem measurableSet_Ioi).mono
      intro q hq
      have hq₀ := (hz q (le_of_lt hq)).1
      by_cases hq' : q ∈ U n
      · simpa [f, hq'] using hq₀
      · simp [f, hq', Real.norm_eq_abs, abs_of_nonneg hq₀]
    · apply (ae_restrict_mem measurableSet_Ioi).mono
      intro q hq
      obtain ⟨N, hN⟩ := exists_nat_gt ((q - c) / d)
      refine (eventually_ge_atTop N).mono ?_
      intro n hn
      have h₁ : (q - c) / d < (n : ℝ) :=
        lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      have h₂ : q ∈ U n := by
        change c < q ∧ q ≤ c + (n : ℝ) * d
        exact ⟨hq, by linarith [(div_lt_iff₀ hd).mp h₁]⟩
      exact (Set.indicator_of_mem h₂ z).symm
  have hle : (∫ q in Set.Ioi c, z q) ≤ W (s c) - (c + k) * s c + d := by
    apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    have hinter : U n ∩ Set.Ioi c = U n := by
      apply Set.Subset.antisymm
      · exact fun _ hq => hq.1
      · exact fun _ hq => ⟨hq, hq.1⟩
    dsimp only [f]
    rw [real_indicator_integral (hU n) hi, Measure.restrict_restrict (hU n), hinter]
    exact rent_mesh_le h hW hc (fun q hq => (hz q hq).2) hi hd.le n
  unfold d at hle
  linarith

/-! A seller cutoff is an upper test in the negative of the cost.
The unrestricted rule and the eligibility curve are evaluated at every
nonnegative report, including reports missing from the seller support. -/

def costClip (y s : ℝ → ℝ) (P : ℝ → Prop) (q : ℝ) : ℝ :=
  if P (-q) then min (y q) (s q) else 0

theorem costClip_bounds {y : ℝ → ℝ} {P : ℝ → Prop}
    (h : EligibleRanks W k s) (hy : ∀ q, 0 ≤ q → 0 ≤ y q)
    {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ costClip y s P q ∧ costClip y s P q ≤ s q ∧ costClip y s P q ≤ y q := by
  unfold costClip
  split
  · exact ⟨le_min (hy q hq) (h.mem q hq).1, min_le_right _ _, min_le_left _ _⟩
  · exact ⟨le_rfl, (h.mem q hq).1, hy q hq⟩

theorem costClip_anti {y : ℝ → ℝ} {P : ℝ → Prop}
    (h : EligibleRanks W k s) (hy : ∀ q, 0 ≤ q → 0 ≤ y q)
    (hyanti : ∀ q r, 0 ≤ q → q ≤ r → y r ≤ y q)
    (hP : UpperTest P) {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) :
    costClip y s P r ≤ costClip y s P q := by
  by_cases hr : P (-r)
  · have hq' := upper_test_mono hP (neg_le_neg hqr) hr
    simp only [costClip, if_pos hr, if_pos hq']
    exact min_le_min (hyanti _ _ hq hqr) (h.anti hq hqr)
  · have h₀ : costClip y s P r = 0 := if_neg hr
    rw [h₀]
    exact (costClip_bounds (P := P) h hy hq).1

theorem costClip_integrable {y : ℝ → ℝ} {P : ℝ → Prop}
    (h : EligibleRanks W k s) (hy : ∀ q, 0 ≤ q → 0 ≤ y q)
    (hyanti : ∀ q r, 0 ≤ q → q ≤ r → y r ≤ y q)
    (hP : UpperTest P) (hc : 0 ≤ c)
    (hi : Integrable y (volume.restrict (Set.Ioi c))) :
    Integrable (costClip y s P) (volume.restrict (Set.Ioi c)) := by
  have hanti : Antitone (fun q : ℝ => costClip y s P (max q 0)) := by
    intro q r hqr
    exact costClip_anti h hy hyanti hP (le_max_right _ _) (max_le_max hqr le_rfl)
  have hm : AEStronglyMeasurable (costClip y s P) (volume.restrict (Set.Ioi c)) := by
    refine hanti.measurable.aestronglyMeasurable.congr ?_
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro q hq
    exact congrArg (costClip y s P) (max_eq_left (le_trans hc (le_of_lt hq)))
  refine Integrable.mono' hi hm ?_
  apply (ae_restrict_mem measurableSet_Ioi).mono
  intro q hq
  have hb := costClip_bounds (P := P) h hy (le_trans hc (le_of_lt hq))
  change ‖costClip y s P q‖ ≤ y q
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2.2

theorem surplus_cutoff_with_rent (W R y s : ℝ → ℝ) (P : ℝ → Prop)
    (t a c k D : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hy : ∀ q, 0 ≤ q → 0 ≤ y q ∧ y q ≤ 1)
    (hyanti : ∀ q r, 0 ≤ q → q ≤ r → y r ≤ y q)
    (hi : Integrable y (volume.restrict (Set.Ioi c)))
    (hs : EligibleRanks W k s) (hP : UpperTest P)
    (hW : W 0 = 0) (hR : R 0 = 0) (hg : RankGapOrder W R)
    (hD : ∀ q, 0 ≤ q → q ≤ 1 → W q - c * q ≤ D)
    (hprice : 0 < s c → s c < 1 → R (s c) = (c + k) * s c)
    (hbase : 0 ≤ pointSlack W R t a c (y c) (∫ q in Set.Ioi c, y q) D) :
    0 ≤ pointSlack W R t a c (costClip y s P c)
      (∫ q in Set.Ioi c, costClip y s P q)
      (if P (-c) then W (s c) - c * s c else 0) := by
  let z := costClip y s P
  have hy₀ : ∀ q, 0 ≤ q → 0 ≤ y q := fun q hq => (hy q hq).1
  have hz (q : ℝ) (hq : c ≤ q) : 0 ≤ z q ∧ z q ≤ s q ∧ z q ≤ y q :=
    costClip_bounds hs hy₀ (le_trans hc hq)
  have hzi : Integrable z (volume.restrict (Set.Ioi c)) :=
    costClip_integrable hs hy₀ hyanti hP hc hi
  have hr : (∫ q in Set.Ioi c, z q) ≤ ∫ q in Set.Ioi c, y q := by
    apply integral_mono_ae hzi hi
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro q hq
    exact (hz q (le_of_lt hq)).2.2
  have hr' : (∫ q in Set.Ioi c, z q) ≤ W (s c) - (c + k) * s c :=
    eligible_rent_bound hs hW hc
      (fun q hq => ⟨(hz q hq).1, (hz q hq).2.1⟩) hzi
  change 0 ≤ pointSlack W R t a c (z c) (∫ q in Set.Ioi c, z q)
    (if P (-c) then W (s c) - c * s c else 0)
  by_cases hp : P (-c)
  · have hzc : z c = min (y c) (s c) := if_pos hp
    rw [hzc, if_pos hp]
    exact surplus_cutoff W R t a c k (y c) (s c) D
      (∫ q in Set.Ioi c, y q) (∫ q in Set.Ioi c, z q)
      ht ht' ha ha' hc hk (hy c hc).1 (hy c hc).2
      (hs.mem c hc).1 (hs.mem c hc).2 hW hR hg hD (hs.best c hc)
      hprice hr hr' hbase
  · have hzc : z c = 0 := if_neg hp
    have hzero : (∫ q in Set.Ioi c, z q) = 0 := by
      have heq : z =ᵐ[volume.restrict (Set.Ioi c)] (fun _ => (0 : ℝ)) := by
        apply (ae_restrict_mem measurableSet_Ioi).mono
        intro q hq
        have hn : ¬ P (-q) := fun hq' =>
          hp (upper_test_mono hP (neg_le_neg (le_of_lt hq)) hq')
        exact if_neg hn
      rw [integral_congr_ae heq]
      simp
    rw [hzc, hzero, if_neg hp]
    have hγc := mul_nonneg
      (mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ha')) hc
    simpa [pointSlack, hW, hR] using hγc

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical

/-! Probability primitives for a single buyer. Survival uses weak inequality
on the entire real value domain, so a terminal atom is included. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℝ}

def valueTail (μ : Measure Ω) (V : Ω → ℝ) (p : ℝ) : ℝ :=
  μ.real {ω | p ≤ V ω}

def meanExcess (μ : Measure Ω) (V : Ω → ℝ) (p : ℝ) : ℝ :=
  ∫ ω, max (V ω - p) 0 ∂μ

def tailFlag (V : Ω → ℝ) (p : ℝ) (ω : Ω) : ℝ :=
  if p ≤ V ω then 1 else 0

structure ValueLaw (μ : Measure Ω) (V : Ω → ℝ) : Prop where
  measurable : Measurable V
  integrable : Integrable V μ
  nonneg : ∀ᵐ ω ∂μ, 0 ≤ V ω

def ValueMHR (μ : Measure Ω) (V : Ω → ℝ) : Prop :=
  ConcaveOn ℝ {x | 0 < valueTail μ V x}
    (fun x => Real.log (valueTail μ V x))

def UpperInverse (T b : ℝ → ℝ) : Prop :=
  ∀ u, 0 < u → u ≤ 1 → ∀ p, u ≤ T p ↔ p ≤ b u

def TailMass (T : ℝ → ℝ) (p s : ℝ) : Prop :=
  s ≤ T p ∧ ∀ q, p < q → T q ≤ s

theorem tailFlag_indicator (V : Ω → ℝ) (p : ℝ) :
    tailFlag V p = {ω | p ≤ V ω}.indicator (fun _ => (1 : ℝ)) := by
  funext ω
  by_cases h : p ≤ V ω
  · rw [Set.indicator_of_mem (show ω ∈ {a | p ≤ V a} from h)]
    exact if_pos h
  · rw [Set.indicator_of_notMem (show ω ∉ {a | p ≤ V a} from h)]
    exact if_neg h

theorem valueTail_nonneg (μ : Measure Ω) (V : Ω → ℝ) (p : ℝ) :
    0 ≤ valueTail μ V p := ENNReal.toReal_nonneg

theorem meanExcess_nonneg (μ : Measure Ω) (V : Ω → ℝ) (p : ℝ) :
    0 ≤ meanExcess μ V p := by
  exact integral_nonneg (fun ω => le_max_right (V ω - p) 0)

variable [IsProbabilityMeasure μ]

theorem probability_mass_mono {A B : Set Ω} (h : A ⊆ B) :
    μ.real A ≤ μ.real B := by
  exact ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono h)

theorem probability_mass_le_one (A : Set Ω) : μ.real A ≤ 1 := by
  have h : μ.real A ≤ μ.real Set.univ := probability_mass_mono (Set.subset_univ A)
  simpa [Measure.real] using h

theorem valueTail_anti : Antitone (valueTail μ V) := by
  intro x y hxy
  apply probability_mass_mono
  intro ω hω
  exact le_trans hxy hω

theorem valueTail_le_one (p : ℝ) : valueTail μ V p ≤ 1 :=
  probability_mass_le_one _

theorem ValueLaw.int_flag (h : ValueLaw μ V) (p : ℝ) :
    Integrable (tailFlag V p) μ := by
  rw [tailFlag_indicator]
  exact real_indicator_integrable (ν := μ)
    (measurableSet_le measurable_const h.measurable) (integrable_const (1 : ℝ))

theorem ValueLaw.integral_flag (h : ValueLaw μ V) (p : ℝ) :
    (∫ ω, tailFlag V p ω ∂μ) = valueTail μ V p := by
  unfold valueTail
  rw [tailFlag_indicator,
    real_indicator_integral (ν := μ) (A := {ω | p ≤ V ω})
      (measurableSet_le measurable_const h.measurable) (integrable_const (1 : ℝ)),
    restricted_real_const, smul_eq_mul, mul_one]

theorem ValueLaw.tail_zero (h : ValueLaw μ V) : valueTail μ V 0 = 1 := by
  have he : tailFlag V 0 =ᵐ[μ] (fun _ => (1 : ℝ)) := by
    apply h.nonneg.mono
    intro ω hω
    exact if_pos hω
  rw [← h.integral_flag, integral_congr_ae he]
  simp [integral_const, Measure.real]

theorem ValueLaw.int_excess (h : ValueLaw μ V) (p : ℝ) :
    Integrable (fun ω => max (V ω - p) 0) μ := by
  have hi : Integrable (fun ω => V ω - p) μ :=
    h.integrable.sub (integrable_const p)
  have ha := (hi.add hi.norm).const_mul (1 / 2 : ℝ)
  refine ha.congr (Eventually.of_forall ?_)
  intro ω
  change (1 / 2 : ℝ) * ((V ω - p) + ‖V ω - p‖) = max (V ω - p) 0
  rw [Real.norm_eq_abs]
  rcases le_total 0 (V ω - p) with h₀ | h₀
  · rw [abs_of_nonneg h₀, max_eq_left h₀]
    ring
  · rw [abs_of_nonpos h₀, max_eq_right h₀]
    ring

/-! A pair of finite-difference bounds replaces differentiation of the
survival function. Both bounds hold even when prices coincide with atoms. -/

theorem ValueLaw.excess_step (h : ValueLaw μ V) {p q : ℝ} (hpq : p ≤ q) :
    (q - p) * valueTail μ V q ≤ meanExcess μ V p - meanExcess μ V q ∧
    meanExcess μ V p - meanExcess μ V q ≤ (q - p) * valueTail μ V p := by
  have hpoint (ω : Ω) :
      (q - p) * tailFlag V q ω ≤ max (V ω - p) 0 - max (V ω - q) 0 ∧
      max (V ω - p) 0 - max (V ω - q) 0 ≤ (q - p) * tailFlag V p ω := by
    unfold tailFlag
    rcases le_or_gt q (V ω) with hv | hv
    · rw [if_pos hv, if_pos (le_trans hpq hv),
        max_eq_left (sub_nonneg.mpr (le_trans hpq hv)),
        max_eq_left (sub_nonneg.mpr hv)]
      constructor <;> linarith
    · rw [if_neg (not_le_of_gt hv), max_eq_right (sub_nonpos.mpr hv.le)]
      rcases le_or_gt p (V ω) with hw | hw
      · rw [if_pos hw, max_eq_left (sub_nonneg.mpr hw)]
        constructor <;> linarith
      · rw [if_neg (not_le_of_gt hw), max_eq_right (sub_nonpos.mpr hw.le)]
        constructor <;> linarith
  unfold meanExcess
  rw [← integral_sub (h.int_excess p) (h.int_excess q),
    ← h.integral_flag q, ← h.integral_flag p,
    ← integral_const_mul, ← integral_const_mul]
  constructor
  · exact integral_mono ((h.int_flag q).const_mul (q - p))
      ((h.int_excess p).sub (h.int_excess q)) (fun ω => (hpoint ω).1)
  · exact integral_mono ((h.int_excess p).sub (h.int_excess q))
      ((h.int_flag p).const_mul (q - p)) (fun ω => (hpoint ω).2)

theorem ValueLaw.excess_lipschitz (h : ValueLaw μ V) {p q : ℝ} (hpq : p ≤ q) :
    meanExcess μ V p - meanExcess μ V q ≤ q - p := by
  have ht := mul_le_mul_of_nonneg_left (valueTail_le_one (μ := μ) (V := V) p)
    (sub_nonneg.mpr hpq)
  simpa only [mul_one] using le_trans (h.excess_step hpq).2 ht

theorem ValueLaw.excess_vanish (h : ValueLaw μ V) (p : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => meanExcess μ V (p + (n : ℝ) * d)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => meanExcess μ V (p + (n : ℝ) * d)) atTop
      (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
    unfold meanExcess
    refine integral_limit_of_stabilization (fun ω => max (V ω - p) 0)
      ?_ (h.int_excess p) (integrable_const _) ?_ ?_
    · intro n
      exact h.int_excess _
    · intro n
      apply Eventually.of_forall
      intro ω
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le_max (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd.le])
        le_rfl
    · apply Eventually.of_forall
      intro ω
      obtain ⟨N, hN⟩ := exists_nat_gt ((V ω - p) / d)
      refine (eventually_ge_atTop N).mono ?_
      intro n hn
      have h₁ : (V ω - p) / d < (n : ℝ) :=
        lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      have h₂ : V ω - (p + (n : ℝ) * d) ≤ 0 := by
        linarith [(div_lt_iff₀ hd).mp h₁]
      exact (max_eq_right h₂).symm
  simpa using hlim

/-! The upper inverse exists for unbounded finite-mean buyers as well. -/

theorem ValueLaw.tail_left (h : ValueLaw μ V) {r : ℕ → ℝ} {x : ℝ}
    (hr : ∀ n, r n ≤ x) (hlim : Tendsto r atTop (𝓝 x)) :
    Tendsto (fun n => valueTail μ V (r n)) atTop (𝓝 (valueTail μ V x)) := by
  have hconv : Tendsto (fun n => ∫ ω, tailFlag V (r n) ω ∂μ) atTop
      (𝓝 (∫ ω, tailFlag V x ω ∂μ)) := by
    refine integral_limit_of_stabilization (fun _ => (1 : ℝ))
      (fun n => h.int_flag (r n)) (integrable_const _) (h.int_flag x) ?_ ?_
    · intro n
      apply Eventually.of_forall
      intro ω
      by_cases hv : x ≤ V ω
      · simp [tailFlag, hv, le_trans (hr n) hv]
      · by_cases hw : r n ≤ V ω <;> simp [tailFlag, hv, hw]
    · apply Eventually.of_forall
      intro ω
      by_cases hv : x ≤ V ω
      · apply Eventually.of_forall
        intro n
        simp [tailFlag, hv, le_trans (hr n) hv]
      · have he : ∀ᶠ n in atTop, V ω < r n :=
          hlim.eventually (Ioi_mem_nhds (lt_of_not_ge hv))
        refine he.mono ?_
        intro n hn
        simp [tailFlag, hv, not_le_of_gt hn]
  simpa only [h.integral_flag] using hconv

theorem ValueLaw.upper_inverse_exists (h : ValueLaw μ V) :
    ∃ b : ℝ → ℝ, UpperInverse (valueTail μ V) b := by
  let A : ℝ → Set ℝ := fun u => {p | u ≤ valueTail μ V p}
  let b : ℝ → ℝ := fun u => sSup (A u)
  refine ⟨b, ?_⟩
  intro u hu hu₁
  have hanti : Antitone (valueTail μ V) := valueTail_anti
  have hne : (A u).Nonempty := by
    refine ⟨0, ?_⟩
    change u ≤ valueTail μ V 0
    rw [h.tail_zero]
    exact hu₁
  have hbd : BddAbove (A u) := by
    refine ⟨meanExcess μ V 0 / u, ?_⟩
    intro p hp
    apply (le_div_iff₀ hu).mpr
    have ht : u ≤ valueTail μ V p := hp
    rcases le_or_gt 0 p with hp₀ | hp₀
    · have h₁ := (h.excess_step hp₀).1
      have h₂ := mul_le_mul_of_nonneg_left ht hp₀
      linarith [meanExcess_nonneg μ V p]
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hp₀.le hu.le)
        (meanExcess_nonneg μ V 0)
  let r : ℕ → ℝ := fun n => b u - 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : r n < b u := by
    exact sub_lt_self _ (one_div_pos.mpr
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
  have hr_lim : Tendsto r atTop (𝓝 (b u - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hr_lim
  have htop : u ≤ valueTail μ V (b u) := by
    apply ge_of_tendsto (h.tail_left (fun n => (hr n).le) hr_lim)
    apply Eventually.of_forall
    intro n
    by_contra hnot
    have hle : b u ≤ r n := by
      apply csSup_le hne
      intro p hp
      apply le_of_not_gt
      intro hlt
      exact hnot (le_trans (show u ≤ valueTail μ V p from hp) (hanti hlt.le))
    exact (not_le_of_gt (hr n)) hle
  intro p
  constructor
  · intro hp
    exact le_csSup hbd (show p ∈ A u from hp)
  · intro hp
    exact le_trans htop (hanti hp)

variable {T b : ℝ → ℝ}

theorem UpperInverse.mass (hb : UpperInverse T b) {s : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) : TailMass T (b s) s := by
  refine ⟨(hb s hs hs₁ (b s)).mpr le_rfl, ?_⟩
  intro q hq
  exact le_of_not_gt (fun h => (not_le_of_gt hq) ((hb s hs hs₁ q).mp h.le))

theorem UpperInverse.anti (hb : UpperInverse T b) {s y : ℝ}
    (hs : 0 < s) (hsy : s ≤ y) (hy : y ≤ 1) : b y ≤ b s := by
  have hy₀ := lt_of_lt_of_le hs hsy
  exact (hb s hs (le_trans hsy hy) (b y)).mp
    (le_trans hsy (hb.mass hy₀ hy).1)

theorem ValueLaw.quantile_nonneg (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    0 ≤ b s := by
  apply (hb s hs hs₁ 0).mp
  rw [h.tail_zero]
  exact hs₁

/-! The welfare of a top fraction is the mean excess plus its quantile
payment. The supporting inequalities apply to fractional ties. -/

def rankRevenue (b : ℝ → ℝ) (r : ℝ) : ℝ := r * b r

def rankWelfare (μ : Measure Ω) (V : Ω → ℝ) (b : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then 0 else meanExcess μ V (b r) + rankRevenue b r

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℝ}
variable {b : ℝ → ℝ}

theorem rankRevenue_zero (b : ℝ → ℝ) : rankRevenue b 0 = 0 := by
  simp [rankRevenue]

theorem rankWelfare_zero (μ : Measure Ω) (V : Ω → ℝ) (b : ℝ → ℝ) :
    rankWelfare μ V b 0 = 0 := by
  simp [rankWelfare]

variable [IsProbabilityMeasure μ]

/-! Supporting prices for top fractions, including partial allocation at a tie. -/

theorem ValueLaw.mass_support (h : ValueLaw μ V) {p s : ℝ}
    (hs : 0 ≤ s) (hm : TailMass (valueTail μ V) p s) (q : ℝ) :
    meanExcess μ V p + s * p ≤ meanExcess μ V q + s * q := by
  rcases le_or_gt q p with hqp | hpq
  · have h₁ := (h.excess_step hqp).1
    have h₂ := mul_le_mul_of_nonneg_left hm.1 (sub_nonneg.mpr hqp)
    linarith
  · by_contra hbad
    let d := (meanExcess μ V p - meanExcess μ V q - (q - p) * s) / 2
    have hd : 0 < d := by
      unfold d
      linarith
    have hdid : 2 * d = meanExcess μ V p - meanExcess μ V q - (q - p) * s := by
      unfold d
      ring
    have hdq : p + d ≤ q := by
      have h₁ := h.excess_lipschitz hpq.le
      have h₂ := mul_nonneg (sub_nonneg.mpr hpq.le) hs
      linarith
    have hpd : p < p + d := lt_add_of_pos_right _ hd
    have h₁ := h.excess_lipschitz hpd.le
    have h₂ := (h.excess_step hdq).2
    have h₃ := mul_le_mul_of_nonneg_left (hm.2 _ hpd) (sub_nonneg.mpr hdq)
    have h₄ := mul_nonneg hd.le hs
    linarith

theorem ValueLaw.rank_support (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (p : ℝ) :
    rankWelfare μ V b r ≤ meanExcess μ V p + r * p := by
  rcases eq_or_lt_of_le hr with hr | hr
  · subst r
    simpa [rankWelfare] using meanExcess_nonneg μ V p
  · rw [rankWelfare, if_neg hr.ne']
    exact h.mass_support hr.le (hb.mass hr hr₁) p

theorem ValueLaw.le_rank_iff (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) {r d : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    d ≤ rankWelfare μ V b r ↔ ∀ p, d ≤ meanExcess μ V p + r * p := by
  constructor
  · intro hd p
    exact le_trans hd (h.rank_support hb hr hr₁ p)
  · intro hd
    rcases eq_or_lt_of_le hr with hr | hr
    · subst r
      rw [rankWelfare_zero]
      apply ge_of_tendsto (h.excess_vanish 0 zero_lt_one)
      apply Eventually.of_forall
      intro n
      simpa only [zero_mul, add_zero] using hd (0 + (n : ℝ) * 1)
    · rw [rankWelfare, if_neg hr.ne']
      exact hd (b r)

theorem ValueLaw.rank_exact (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) {r p : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hm : TailMass (valueTail μ V) p r) :
    rankWelfare μ V b r - p * r = meanExcess μ V p := by
  have h₁ := h.rank_support hb hr hr₁ p
  have h₂ : meanExcess μ V p + r * p ≤ rankWelfare μ V b r :=
    (h.le_rank_iff hb hr hr₁).mpr (h.mass_support hr hm)
  linarith

theorem ValueLaw.rank_concave (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) :
    ConcaveOn ℝ (Set.Icc 0 1) (rankWelfare μ V b) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a d ha hd had
  have hw : 0 ≤ a * x + d * y :=
    add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hd hy.1)
  have hw₁ : a * x + d * y ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left hx.2 ha
    have h₂ := mul_le_mul_of_nonneg_left hy.2 hd
    linarith
  simp only [smul_eq_mul]
  apply (h.le_rank_iff hb hw hw₁).mpr
  intro p
  have h₁ := mul_le_mul_of_nonneg_left (h.rank_support hb hx.1 hx.2 p) ha
  have h₂ := mul_le_mul_of_nonneg_left (h.rank_support hb hy.1 hy.2 p) hd
  have he : (a + d) * meanExcess μ V p = meanExcess μ V p := by
    rw [had, one_mul]
  linear_combination h₁ + h₂ + he

/-! Log-concavity rules out a jump of the weak survival before the last
positive tail. The proof uses a strictly positive interpolation weight. -/

theorem ValueMHR.mass_eq_of_above (hM : ValueMHR μ V)
    {p q s : ℝ} (hm : TailMass (valueTail μ V) p s)
    (hs : 0 < s) (hpq : p < q) (hq : 0 < valueTail μ V q) :
    valueTail μ V p = s := by
  refine le_antisymm ?_ hm.1
  by_contra hn
  have hp := lt_of_not_ge hn
  have hlp := Real.log_lt_log hs hp
  have hlq := Real.log_le_log hq (hm.2 q hpq)
  let d := Real.log (valueTail μ V p) - Real.log (valueTail μ V q) + 1
  have hd : 0 < d := by unfold d; linarith
  let a := (Real.log (valueTail μ V p) - Real.log s) / d
  have ha : 0 < a := div_pos (sub_pos.mpr hlp) hd
  have ha₁ : a < 1 := by
    apply (div_lt_iff₀ hd).mpr
    unfold d
    linarith
  have hid : a * d = Real.log (valueTail μ V p) - Real.log s :=
    div_mul_cancel₀ _ hd.ne'
  have h₁ : p ∈ {x | 0 < valueTail μ V x} := lt_trans hs hp
  have h₂ : q ∈ {x | 0 < valueTail μ V x} := hq
  have h₀ := sub_nonneg.mpr ha₁.le
  have hdom := hM.1 h₁ h₂ h₀ ha.le (by ring)
  have hco := hM.2 h₁ h₂ h₀ ha.le (by ring)
  simp only [Set.mem_setOf_eq, smul_eq_mul] at hdom
  simp only [smul_eq_mul] at hco
  have hr : p < (1 - a) * p + a * q := by
    linarith [mul_pos ha (sub_pos.mpr hpq)]
  have hle := Real.log_le_log hdom (hm.2 _ hr)
  unfold d at hid
  linarith only [ha, hid, hco, hle]

theorem ValueLaw.interior_quantile (h : ValueLaw μ V)
    (hM : ValueMHR μ V) (hb : UpperInverse (valueTail μ V) b)
    {p s : ℝ} (hm : TailMass (valueTail μ V) p s)
    (hs : 0 < s) (hs₁ : s < 1) : b s = p := by
  have hpb := (hb s hs hs₁.le p).mp hm.1
  refine le_antisymm ?_ hpb
  by_contra hn
  have hlt := lt_of_not_ge hn
  have hp : 0 ≤ p := by
    apply le_of_not_gt
    intro hneg
    have ht := hm.2 0 hneg
    rw [h.tail_zero] at ht
    exact (not_le_of_gt hs₁) ht
  have htop := (hb.mass hs hs₁.le).1
  have hpos := lt_of_lt_of_le hs htop
  have heq := hM.mass_eq_of_above hm hs hlt hpos
  have hb₀ := lt_of_le_of_lt hp hlt
  let u := p / b s
  have hu : 0 ≤ u := div_nonneg hp hb₀.le
  have hu₁ : u < 1 := (div_lt_iff₀ hb₀).mpr (by linarith)
  have heval : u * b s = p := div_mul_cancel₀ _ hb₀.ne'
  have h₀ : (0 : ℝ) ∈ {x | 0 < valueTail μ V x} := by
    change 0 < valueTail μ V 0
    rw [h.tail_zero]
    exact zero_lt_one
  have h₁ : b s ∈ {x | 0 < valueTail μ V x} := hpos
  have hseg := hM.2 h₀ h₁ (sub_nonneg.mpr hu₁.le) hu (by ring)
  simp only [smul_eq_mul, h.tail_zero, Real.log_one, mul_zero, zero_add,
    heval, heq] at hseg
  have hmon := mul_le_mul_of_nonneg_left (Real.log_le_log hs htop) hu
  have hneg := Real.log_lt_log hs hs₁
  rw [Real.log_one] at hneg
  have hprod := mul_neg_of_pos_of_neg (sub_pos.mpr hu₁) hneg
  linarith

/-! A direct comparison of residual tails at two supporting prices. The
higher price may be a terminal atom, in which case its shifted tail is zero. -/

theorem ValueMHR.tail_ratio (hM : ValueMHR μ V)
    {p q s y d : ℝ} (hqp : q ≤ p)
    (hm : TailMass (valueTail μ V) p s) (hs : 0 < s)
    (hy : y ≤ valueTail μ V q) (hd : 0 < d) :
    y * valueTail μ V (p + d) ≤ s * valueTail μ V (q + d) := by
  rcases eq_or_lt_of_le (valueTail_nonneg μ V (p + d)) with hz | hpos
  · rw [← hz, mul_zero]
    exact mul_nonneg hs.le (valueTail_nonneg μ V _)
  · have heq := hM.mass_eq_of_above hm hs (lt_add_of_pos_right p hd) hpos
    have hanti : Antitone (valueTail μ V) := valueTail_anti
    have hp := lt_of_lt_of_le hs hm.1
    have hq := lt_of_lt_of_le hp (hanti hqp)
    have hqd := lt_of_lt_of_le hpos (hanti (show q + d ≤ p + d by linarith))
    have hinc := diminishing_increment_on hM
      (x := q) (y := p) (d := d) hq hpos hqp hd.le
    have hlog : Real.log (valueTail μ V q * valueTail μ V (p + d)) ≤
        Real.log (valueTail μ V p * valueTail μ V (q + d)) := by
      rw [Real.log_mul hq.ne' hpos.ne', Real.log_mul hp.ne' hqd.ne']
      linarith
    calc
      _ ≤ valueTail μ V q * valueTail μ V (p + d) :=
        mul_le_mul_of_nonneg_right hy hpos.le
      _ ≤ valueTail μ V p * valueTail μ V (q + d) := by
        apply le_of_not_gt
        intro hgt
        exact (not_lt_of_ge hlog) (Real.log_lt_log (mul_pos hp hqd) hgt)
      _ = _ := by rw [heq]

/-! A shifted mesh avoids a derivative or a density assumption. Upper
rectangles for the first price align with lower rectangles for the second. -/

theorem ValueLaw.scaled_excess (h : ValueLaw μ V) {p q s y : ℝ}
    (hs : 0 ≤ s) (hy : 0 ≤ y)
    (ht : ∀ d, 0 < d → y * valueTail μ V (p + d) ≤
      s * valueTail μ V (q + d)) :
    y * meanExcess μ V p ≤ s * meanExcess μ V q := by
  have shifted (d : ℝ) (hd : 0 < d) :
      y * meanExcess μ V (p + d) ≤ s * meanExcess μ V q := by
    have mesh (n : ℕ) :
        y * (meanExcess μ V (p + d) -
          meanExcess μ V (p + d + (n : ℝ) * d)) ≤
        s * (meanExcess μ V q - meanExcess μ V (q + (n : ℝ) * d)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [Nat.cast_succ]
        have hr := mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) n)
          zero_lt_one) hd
        have hpstep : p + d + (n : ℝ) * d ≤ p + d + ((n : ℝ) + 1) * d := by
          linarith
        have hqstep : q + (n : ℝ) * d ≤ q + ((n : ℝ) + 1) * d := by
          linarith
        have h₁ := mul_le_mul_of_nonneg_left (h.excess_step hpstep).2 hy
        have h₂ := mul_le_mul_of_nonneg_left (h.excess_step hqstep).1 hs
        have h₃ := mul_le_mul_of_nonneg_left (ht _ hr) hd.le
        have he : p + d + (n : ℝ) * d = p + ((n : ℝ) + 1) * d := by ring
        rw [he] at h₁ ih
        linear_combination ih + h₁ + h₂ + h₃
    have hl : Tendsto (fun n : ℕ => y * (meanExcess μ V (p + d) -
        meanExcess μ V (p + d + (n : ℝ) * d))) atTop
        (𝓝 (y * (meanExcess μ V (p + d) - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (h.excess_vanish (p + d) hd))
    have hr : Tendsto (fun n : ℕ => s * (meanExcess μ V q -
        meanExcess μ V (q + (n : ℝ) * d))) atTop
        (𝓝 (s * (meanExcess μ V q - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (h.excess_vanish q hd))
    have hlim := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall mesh)
    simpa only [sub_zero] using hlim
  by_contra hn
  have hgt := lt_of_not_ge hn
  let d := (y * meanExcess μ V p - s * meanExcess μ V q) / (y + 1)
  have hden := add_pos_of_nonneg_of_pos hy zero_lt_one
  have hd : 0 < d := div_pos (sub_pos.mpr hgt) hden
  have he : d * (y + 1) = y * meanExcess μ V p - s * meanExcess μ V q :=
    div_mul_cancel₀ _ hden.ne'
  have hexc := mul_le_mul_of_nonneg_left
    (h.excess_lipschitz (show p ≤ p + d from le_add_of_nonneg_right hd.le)) hy
  linarith [shifted d hd]

theorem ValueLaw.rank_gap (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b) :
    RankGapOrder (rankWelfare μ V b) (rankRevenue b) := by
  intro s y hs hsy hy
  have hy₀ := lt_of_lt_of_le hs hsy
  have hs₁ := le_trans hsy hy
  have hcomp : y * meanExcess μ V (b s) ≤ s * meanExcess μ V (b y) := by
    apply h.scaled_excess hs.le hy₀.le
    intro d hd
    exact hM.tail_ratio (hb.anti hs hsy hy) (hb.mass hs hs₁) hs
      (hb.mass hy₀ hy).1 hd
  simp only [rankWelfare, if_neg hs.ne', if_neg hy₀.ne', add_sub_cancel_right]
  exact hcomp

/-! Eligibility is an actual event of the buyer law. Both priority
conventions induce supporting masses at the same surplus threshold. -/

def eligibleFraction (μ : Measure Ω) (V : Ω → ℝ) (K : ℝ → Prop) (c : ℝ) : ℝ :=
  μ.real {ω | K (V ω - c)}

def eligibleGain (V : Ω → ℝ) (K : ℝ → Prop) (c : ℝ) (ω : Ω) : ℝ :=
  if K (V ω - c) then V ω - c else 0

theorem eligibleFraction_mem (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Ω → ℝ) (K : ℝ → Prop) (c : ℝ) :
    0 ≤ eligibleFraction μ V K c ∧ eligibleFraction μ V K c ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, probability_mass_le_one _⟩

theorem threshold_mass {K : ℝ → Prop} {k : ℝ} (hK : ThresholdAt K k) (c : ℝ) :
    TailMass (valueTail μ V) (c + k) (eligibleFraction μ V K c) := by
  constructor
  · unfold eligibleFraction valueTail
    apply probability_mass_mono
    intro ω hω
    change K (V ω - c) at hω
    change c + k ≤ V ω
    rcases hK with hk | hk
    · linarith [(hk _).mp hω]
    · linarith [(hk _).mp hω]
  · intro q hq
    unfold eligibleFraction valueTail
    apply probability_mass_mono
    intro ω hω
    change q ≤ V ω at hω
    change K (V ω - c)
    rcases hK with hk | hk
    · exact (hk _).mpr (by linarith)
    · exact (hk _).mpr (by linarith)

theorem ValueLaw.eligible_ranks (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) {K : ℝ → Prop} {k : ℝ}
    (hK : ThresholdAt K k) :
    EligibleRanks (rankWelfare μ V b) k (eligibleFraction μ V K) := by
  refine ⟨fun q _ => eligibleFraction_mem μ V K q, ?_⟩
  intro q _ x hx hx₁
  have hm := eligibleFraction_mem μ V K q
  have he := h.rank_exact hb hm.1 hm.2 (threshold_mass hK q)
  rw [he]
  have ht := h.rank_support hb hx hx₁ (q + k)
  linarith

theorem ValueLaw.eligible_gain (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) {K : ℝ → Prop} {k : ℝ}
    (hK : ThresholdAt K k) (c : ℝ) :
    Integrable (eligibleGain V K c) μ ∧
    (∫ ω, eligibleGain V K c ω ∂μ) =
      rankWelfare μ V b (eligibleFraction μ V K c) - c * eligibleFraction μ V K c := by
  let A := {ω | K (V ω - c)}
  have hA : MeasurableSet A := by
    change MeasurableSet {ω | K (V ω - c)}
    rcases hK with hk | hk
    · simp only [hk]
      exact measurableSet_le measurable_const (h.measurable.sub measurable_const)
    · simp only [hk]
      exact measurableSet_lt measurable_const (h.measurable.sub measurable_const)
  have hid : eligibleGain V K c = fun ω =>
      max (V ω - (c + k)) 0 + A.indicator (fun _ => k) ω := by
    funext ω
    by_cases hω : K (V ω - c)
    · have hk : k ≤ V ω - c := by
        rcases hK with hk | hk
        · exact (hk _).mp hω
        · exact ((hk _).mp hω).le
      have hpos : 0 ≤ V ω - (c + k) := by linarith
      rw [eligibleGain, if_pos hω, max_eq_left hpos,
        Set.indicator_of_mem (show ω ∈ A from hω)]
      ring
    · have hk : V ω - c ≤ k := by
        apply le_of_not_gt
        intro hlt
        apply hω
        rcases hK with hk | hk
        · exact (hk _).mpr hlt.le
        · exact (hk _).mpr hlt
      have hneg : V ω - (c + k) ≤ 0 := by linarith
      rw [eligibleGain, if_neg hω, max_eq_right hneg,
        Set.indicator_of_notMem (show ω ∉ A from hω), add_zero]
  have hi : Integrable (A.indicator (fun _ => k)) μ :=
    real_indicator_integrable hA (integrable_const k)
  rw [hid]
  refine ⟨(h.int_excess _).add hi, ?_⟩
  rw [integral_add (h.int_excess _) hi,
    real_indicator_integral (ν := μ) hA (integrable_const k),
    restricted_real_const, smul_eq_mul]
  have hm := eligibleFraction_mem μ V K c
  have he := h.rank_exact hb hm.1 hm.2 (threshold_mass hK c)
  change meanExcess μ V (c + k) + eligibleFraction μ V K c * k =
    rankWelfare μ V b (eligibleFraction μ V K c) - c * eligibleFraction μ V K c
  linarith

/-! The surplus cutoff theorem now uses the primitive MHR condition,
the buyer's true mean excess and the expected gain of the eligible event. -/

theorem ValueLaw.cutoff (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b)
    {K P : ℝ → Prop} {k t a c : ℝ} {y : ℝ → ℝ}
    (hK : ThresholdAt K k) (hP : UpperTest P) (hk : 0 ≤ k)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : 0 ≤ c)
    (hy : ∀ q, 0 ≤ q → 0 ≤ y q ∧ y q ≤ 1)
    (hyanti : ∀ q r, 0 ≤ q → q ≤ r → y r ≤ y q)
    (hi : Integrable y (volume.restrict (Set.Ioi c)))
    (hbase : 0 ≤ pointSlack (rankWelfare μ V b) (rankRevenue b) t a c (y c)
      (∫ q in Set.Ioi c, y q) (meanExcess μ V c)) :
    0 ≤ pointSlack (rankWelfare μ V b) (rankRevenue b) t a c
      (costClip y (eligibleFraction μ V K) P c)
      (∫ q in Set.Ioi c, costClip y (eligibleFraction μ V K) P q)
      (if P (-c) then (∫ ω, eligibleGain V K c ω ∂μ) else 0) := by
  rw [(h.eligible_gain hb hK c).2]
  refine surplus_cutoff_with_rent (rankWelfare μ V b) (rankRevenue b) y
    (eligibleFraction μ V K) P t a c k (meanExcess μ V c)
    ht ht' ha ha' hc hk hy hyanti hi (h.eligible_ranks hb hK) hP
    (rankWelfare_zero μ V b) (rankRevenue_zero b) (h.rank_gap hM hb)
    ?_ ?_ hbase
  · intro q hq hq₁
    have htq := h.rank_support hb hq hq₁ c
    linarith
  · intro hs hs₁
    have hprice := h.interior_quantile hM hb (threshold_mass hK c) hs hs₁
    rw [rankRevenue, hprice, mul_comm]

end

end FE142













namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! Concavity of posted-price revenue directly from log-concave survival.
The interpolation weights for prices are proportional to the two ranks. -/

theorem log_perspective_bound {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    x * (Real.log z - Real.log x) ≤ z - x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hz hx)
  rw [Real.log_div hz.ne' hx.ne'] at h
  calc
    _ ≤ x * (z / x - 1) := mul_le_mul_of_nonneg_left h hx.le
    _ = z - x := by
      rw [mul_sub, mul_one, mul_comm x (z / x), div_mul_cancel₀ _ hx.ne']

theorem UpperInverse.scale_revenue {T b : ℝ → ℝ} (hb : UpperInverse T b)
    {x a : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    a * rankRevenue b x ≤ rankRevenue b (a * x) := by
  unfold rankRevenue
  rw [← mul_assoc]
  rcases eq_or_lt_of_le (mul_nonneg ha hx) with h | h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (hb.anti h (mul_le_of_le_one_left hx ha₁) hx₁) h.le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℝ}
variable {b : ℝ → ℝ}

theorem ValueMHR.revenue_concave (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b) :
    ConcaveOn ℝ (Set.Icc 0 1) (rankRevenue b) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a d ha hd had
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hx.1 with hx₀ | hx₀
  · subst x
    simpa only [rankRevenue_zero, mul_zero, zero_add] using
      hb.scale_revenue hy.1 hy.2 hd (by linarith : d ≤ 1)
  rcases eq_or_lt_of_le hy.1 with hy₀ | hy₀
  · subst y
    simpa only [rankRevenue_zero, mul_zero, add_zero] using
      hb.scale_revenue hx.1 hx.2 ha (by linarith : a ≤ 1)
  let z := a * x + d * y
  have hzdef : z = a * x + d * y := rfl
  have hz : 0 < z := by
    rcases eq_or_lt_of_le ha with ha₀ | ha₀
    · have hd₀ : 0 < d := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.1) (mul_pos hd₀ hy₀)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha₀ hx₀) (mul_nonneg hd hy.1)
  have hz₁ : z ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left hx.2 ha
    have h₂ := mul_le_mul_of_nonneg_left hy.2 hd
    linarith
  let A := a * x / z
  let D := d * y / z
  have hA₀ : 0 ≤ A := div_nonneg (mul_nonneg ha hx.1) hz.le
  have hD₀ : 0 ≤ D := div_nonneg (mul_nonneg hd hy.1) hz.le
  have hA : z * A = a * x := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hz.ne'
  have hD : z * D = d * y := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hz.ne'
  have hAD : A + D = 1 := by
    unfold A D
    rw [← add_div]
    exact div_self hz.ne'
  have hl : z * Real.log z ≤ a * x * Real.log x + d * y * Real.log y := by
    have h₁ := mul_le_mul_of_nonneg_left (log_perspective_bound hx₀ hz) ha
    have h₂ := mul_le_mul_of_nonneg_left (log_perspective_bound hy₀ hz) hd
    have hsum : (a + d) * z = z := by rw [had, one_mul]
    linear_combination h₁ + h₂ + hsum + (Real.log z + 1) * hzdef
  have hl' : Real.log z ≤ A * Real.log x + D * Real.log y := by
    apply le_of_mul_le_mul_left _ hz
    rw [mul_add, ← mul_assoc z A, ← mul_assoc z D, hA, hD]
    exact hl
  have htx := (hb.mass hx₀ hx.2).1
  have hty := (hb.mass hy₀ hy.2).1
  have hmx : b x ∈ {q | 0 < valueTail μ V q} := lt_of_lt_of_le hx₀ htx
  have hmy : b y ∈ {q | 0 < valueTail μ V q} := lt_of_lt_of_le hy₀ hty
  have hdom := hM.1 hmx hmy hA₀ hD₀ hAD
  have hco := hM.2 hmx hmy hA₀ hD₀ hAD
  simp only [Set.mem_setOf_eq, smul_eq_mul] at hdom
  simp only [smul_eq_mul] at hco
  have hlog : Real.log z ≤ Real.log (valueTail μ V (A * b x + D * b y)) := by
    exact le_trans hl' (le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (Real.log_le_log hx₀ htx) hA₀)
      (mul_le_mul_of_nonneg_left (Real.log_le_log hy₀ hty) hD₀)) hco)
  have ht : z ≤ valueTail μ V (A * b x + D * b y) := by
    apply le_of_not_gt
    intro hgt
    exact (not_lt_of_ge hlog) (Real.log_lt_log hdom hgt)
  have hfinal := mul_le_mul_of_nonneg_left ((hb z hz hz₁ _).mp ht) hz.le
  rw [mul_add, ← mul_assoc z A, ← mul_assoc z D, hA, hD,
    mul_assoc a x, mul_assoc d y] at hfinal
  exact hfinal

variable [IsProbabilityMeasure μ]

/-! Continuity, including the zero-rank endpoint of an unbounded law. -/

theorem ValueLaw.excess_anti (h : ValueLaw μ V) : Antitone (meanExcess μ V) := by
  intro x y hxy
  have hn := mul_nonneg (sub_nonneg.mpr hxy) (valueTail_nonneg μ V y)
  exact sub_nonneg.mp (le_trans hn (h.excess_step hxy).1)

theorem ValueLaw.excess_tendsto (h : ValueLaw μ V) (x : ℝ) :
    Tendsto (meanExcess μ V) (𝓝 x) (𝓝 (meanExcess μ V x)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have hev : ∀ᶠ y in 𝓝 x, y < x + (meanExcess μ V x - a) :=
      Iio_mem_nhds (by linarith)
    refine hev.mono ?_
    intro y hy
    rcases le_total x y with hxy | hyx
    · linarith [h.excess_lipschitz hxy]
    · exact lt_of_lt_of_le ha (h.excess_anti hyx)
  · intro a ha
    have hev : ∀ᶠ y in 𝓝 x, x - (a - meanExcess μ V x) < y :=
      Ioi_mem_nhds (by linarith)
    refine hev.mono ?_
    intro y hy
    rcases le_total x y with hxy | hyx
    · exact lt_of_le_of_lt (h.excess_anti hxy) ha
    · linarith [h.excess_lipschitz hyx]

theorem ValueLaw.quantile_tendsto (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b) {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    Tendsto b (𝓝[Set.Icc 0 1] x) (𝓝 (b x)) := by
  have hmem : ∀ᶠ y in 𝓝[Set.Icc (0 : ℝ) 1] x, y ∈ Set.Icc (0 : ℝ) 1 :=
    self_mem_nhdsWithin
  have hpos : ∀ᶠ y in 𝓝[Set.Icc (0 : ℝ) 1] x, 0 < y :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)
  have hr : ∀ᶠ y in 𝓝[Set.Icc (0 : ℝ) 1] x, 0 < y ∧ y ≤ 1 :=
    (hpos.and hmem).mono (fun _ hy => ⟨hy.1, hy.2.2⟩)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro p hp
    rcases lt_or_eq_of_le hx₁ with hx' | hx'
    · obtain ⟨q, hpq, hqx⟩ := exists_between hp
      have ht := (hb x hx hx₁ q).mpr hqx.le
      have hstrict : x < valueTail μ V q := by
        refine lt_of_le_of_ne ht ?_
        intro heq
        have hanti : Antitone (valueTail μ V) := valueTail_anti
        have hm : TailMass (valueTail μ V) q x :=
          ⟨ht, fun r hrq => le_trans (hanti hrq.le) heq.ge⟩
        exact hqx.ne (h.interior_quantile hM hb hm hx hx').symm
      have hev : ∀ᶠ y in 𝓝[Set.Icc (0 : ℝ) 1] x, y < valueTail μ V q :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hstrict)
      refine (hr.and hev).mono ?_
      intro y hy
      exact lt_of_lt_of_le hpq ((hb y hy.1.1 hy.1.2 q).mp hy.2.le)
    · refine hr.mono ?_
      intro y hy
      exact lt_of_lt_of_le hp (hb.anti hy.1 (le_trans hy.2 hx'.ge) hx₁)
  · intro p hp
    have ht : valueTail μ V p < x := by
      apply lt_of_not_ge
      intro hle
      exact (not_le_of_gt hp) ((hb x hx hx₁ p).mp hle)
    have hev : ∀ᶠ y in 𝓝[Set.Icc (0 : ℝ) 1] x, valueTail μ V p < y :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
    refine (hr.and hev).mono ?_
    intro y hy
    apply lt_of_not_ge
    intro hle
    exact (not_le_of_gt hy.2) ((hb y hy.1.1 hy.1.2 p).mpr hle)

theorem ValueLaw.rank_bounds (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    0 ≤ rankRevenue b r ∧ rankRevenue b r ≤ rankWelfare μ V b r := by
  rcases eq_or_lt_of_le hr with hr | hr
  · subst r
    simp only [rankRevenue_zero, rankWelfare_zero, le_refl, and_self]
  · refine ⟨mul_nonneg hr.le (h.quantile_nonneg hb hr hr₁), ?_⟩
    rw [rankWelfare, if_neg hr.ne']
    exact le_add_of_nonneg_left (meanExcess_nonneg μ V _)

theorem ValueLaw.rank_tendsto_zero (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) {f : ℝ → ℝ}
    (hf : ∀ r, r ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ f r ∧ f r ≤ rankWelfare μ V b r) :
    Tendsto f (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
  have hmem : ∀ᶠ y in 𝓝[Set.Icc (0 : ℝ) 1] 0, y ∈ Set.Icc (0 : ℝ) 1 :=
    self_mem_nhdsWithin
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact hmem.mono (fun y hy => lt_of_lt_of_le ha (hf y hy).1)
  · intro a ha
    obtain ⟨n, hn⟩ :=
      ((h.excess_vanish 0 zero_lt_one).eventually (Iio_mem_nhds ha)).exists
    let p := 0 + (n : ℝ) * 1
    have hp : meanExcess μ V p < a := hn
    have hid : Tendsto (fun y : ℝ => y) (𝓝[Set.Icc 0 1] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun y : ℝ => meanExcess μ V p + y * p)
        (𝓝[Set.Icc 0 1] 0) (𝓝 (meanExcess μ V p + 0 * p)) :=
      tendsto_const_nhds.add (hid.mul tendsto_const_nhds)
    rw [zero_mul, add_zero] at hlim
    have hsmall : ∀ᶠ y in 𝓝[Set.Icc (0 : ℝ) 1] 0, meanExcess μ V p + y * p < a :=
      hlim.eventually (Iio_mem_nhds hp)
    refine (hmem.and hsmall).mono ?_
    intro y hy
    exact lt_of_le_of_lt (le_trans (hf y hy.1).2
      (h.rank_support hb hy.1.1 hy.1.2 p)) hy.2

theorem ValueLaw.rankRevenue_continuous (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b) :
    ContinuousOn (rankRevenue b) (Set.Icc 0 1) := by
  intro x hx
  change Tendsto (rankRevenue b) (𝓝[Set.Icc 0 1] x) (𝓝 (rankRevenue b x))
  rcases eq_or_lt_of_le hx.1 with hx₀ | hx₀
  · subst x
    rw [rankRevenue_zero]
    exact h.rank_tendsto_zero hb (fun r hr => h.rank_bounds hb hr.1 hr.2)
  · have hid : Tendsto (fun y : ℝ => y) (𝓝[Set.Icc 0 1] x) (𝓝 x) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact hid.mul (h.quantile_tendsto hM hb hx₀ hx.2)

theorem ValueLaw.rankWelfare_continuous (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b) :
    ContinuousOn (rankWelfare μ V b) (Set.Icc 0 1) := by
  intro x hx
  change Tendsto (rankWelfare μ V b) (𝓝[Set.Icc 0 1] x) (𝓝 (rankWelfare μ V b x))
  rcases eq_or_lt_of_le hx.1 with hx₀ | hx₀
  · subst x
    rw [rankWelfare_zero]
    apply h.rank_tendsto_zero hb
    intro r hr
    have hb' := h.rank_bounds hb hr.1 hr.2
    exact ⟨le_trans hb'.1 hb'.2, le_rfl⟩
  · have hq := h.quantile_tendsto hM hb hx₀ hx.2
    have he : Tendsto (fun r => meanExcess μ V (b r)) (𝓝[Set.Icc 0 1] x)
        (𝓝 (meanExcess μ V (b x))) := (h.excess_tendsto (b x)).comp hq
    have hr : Tendsto (rankRevenue b) (𝓝[Set.Icc 0 1] x) (𝓝 (rankRevenue b x)) :=
      h.rankRevenue_continuous hM hb x hx
    have heq : rankWelfare μ V b x = meanExcess μ V (b x) + rankRevenue b x :=
      if_neg hx₀.ne'
    rw [heq]
    refine (he.add hr).congr' ?_
    have hpos : ∀ᶠ y in 𝓝[Set.Icc (0 : ℝ) 1] x, 0 < y :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx₀)
    refine hpos.mono ?_
    intro y hy
    exact (show rankWelfare μ V b y = meanExcess μ V (b y) + rankRevenue b y
      from if_neg hy.ne').symm

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! Conditioning on an upper event of a buyer's value. Strict and weak
thresholds, the whole domain, and terminal atoms are treated uniformly. -/

def UpperEvent (U : ℝ → Prop) : Prop :=
  ∀ x y, x ≤ y → U x → U y

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℝ}
variable {U : ℝ → Prop} {b : ℝ → ℝ}

theorem UpperEvent.measurable (hU : UpperEvent U) (hV : Measurable V) :
    MeasurableSet {ω | U (V ω)} := by
  let e : ℝ → ℝ := fun x => if U x then 1 else 0
  have he : Monotone e := by
    intro x y hxy
    by_cases hx : U x
    · simp [e, hx, hU x y hxy hx]
    · by_cases hy : U y <;> simp [e, hx, hy]
  have hm : MeasurableSet {ω | 0 < e (V ω)} :=
    measurableSet_lt measurable_const (he.measurable.comp hV)
  have heq : {ω | 0 < e (V ω)} = {ω | U (V ω)} := by
    ext ω
    by_cases hω : U (V ω) <;> simp [e, hω]
  rw [← heq]
  exact hm

def givenEvent (μ : Measure Ω) (A : Set Ω) : Measure Ω :=
  (μ A)⁻¹ • μ.restrict A

theorem givenEvent_mass {A B : Set Ω} (hB : MeasurableSet B) :
    (givenEvent μ A).real B = μ.real (B ∩ A) / μ.real A := by
  unfold Measure.real givenEvent
  rw [Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

theorem givenEvent_average {A : Set Ω} (hp : 0 < μ.real A) (f : Ω → ℝ) :
    μ.real A * (∫ ω, f ω ∂givenEvent μ A) = ∫ ω in A, f ω ∂μ := by
  rw [givenEvent, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  change μ.real A * ((μ.real A)⁻¹ * (∫ ω in A, f ω ∂μ)) = _
  rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

theorem ValueLaw.given (h : ValueLaw μ V) {A : Set Ω} (hp : 0 < μ.real A) :
    ValueLaw (givenEvent μ A) V := by
  have hn : μ A ≠ 0 := by
    intro hz
    simp [Measure.real, hz] at hp
  have hi : Integrable V (μ.restrict A) := h.integrable.mono_measure Measure.restrict_le_self
  refine ⟨h.measurable, ?_, ?_⟩
  · have hf : (μ A)⁻¹ ≠ ⊤ := by simp [hn]
    exact hi.smul_measure hf
  · have hres : ∀ᵐ ω ∂μ.restrict A, 0 ≤ V ω := ae_restrict_of_ae h.nonneg
    rw [ae_iff, givenEvent, Measure.smul_apply, ae_iff.mp hres, smul_zero]

variable [IsProbabilityMeasure μ]

theorem givenEvent_probability {A : Set Ω} (hp : 0 < μ.real A) :
    IsProbabilityMeasure (givenEvent μ A) := by
  have hn : μ A ≠ 0 := by
    intro hz
    simp [Measure.real, hz] at hp
  refine ⟨?_⟩
  rw [givenEvent, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hn (measure_ne_top μ A)

theorem ValueLaw.upper_tail (h : ValueLaw μ V) (hU : UpperEvent U) (x : ℝ) :
    valueTail (givenEvent μ {ω | U (V ω)}) V x =
      min (valueTail μ V x) (μ.real {ω | U (V ω)}) / μ.real {ω | U (V ω)} := by
  let A := {ω | U (V ω)}
  let B := {ω | x ≤ V ω}
  have hmB : MeasurableSet B := measurableSet_le measurable_const h.measurable
  change (givenEvent μ A).real B = min (μ.real B) (μ.real A) / μ.real A
  rw [givenEvent_mass hmB]
  by_cases hx : U x
  · have hsub : B ⊆ A := fun ω hω => hU x (V ω) hω hx
    have he : B ∩ A = B := by
      exact Set.Subset.antisymm (fun _ hω => hω.1) (fun _ hω => ⟨hω, hsub hω⟩)
    rw [he, min_eq_left (probability_mass_mono (μ := μ) hsub)]
  · have hsub : A ⊆ B := by
      intro ω hω
      change x ≤ V ω
      apply le_of_not_gt
      intro hlt
      exact hx (hU (V ω) x hlt.le hω)
    have he : B ∩ A = A := by
      exact Set.Subset.antisymm (fun _ hω => hω.2) (fun _ hω => ⟨hsub hω, hω⟩)
    rw [he, min_eq_right (probability_mass_mono (μ := μ) hsub)]

/-! Truncating the log survival from above by a constant preserves
concavity. Normalizing the surviving mass subtracts a constant. -/

theorem ValueMHR.tail_truncation (hM : ValueMHR μ V) {ν : Measure Ω}
    {P : ℝ} (hp : 0 < P)
    (ht : ∀ x, valueTail ν V x = min (valueTail μ V x) P / P) :
    ValueMHR ν V := by
  have hdom : {x | 0 < valueTail ν V x} = {x | 0 < valueTail μ V x} := by
    ext x
    change 0 < valueTail ν V x ↔ 0 < valueTail μ V x
    rw [ht x, lt_div_iff₀ hp, zero_mul]
    exact ⟨fun hh => lt_of_lt_of_le hh (min_le_left _ _), fun hh => lt_min hh hp⟩
  have hlog (x : ℝ) (hx : 0 < valueTail μ V x) :
      Real.log (valueTail ν V x) =
        min (Real.log (valueTail μ V x)) (Real.log P) - Real.log P := by
    rw [ht x, Real.log_div (lt_min hx hp).ne' hp.ne']
    rcases le_total (valueTail μ V x) P with h | h
    · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
    · rw [min_eq_right h, min_eq_right (Real.log_le_log hp h)]
  unfold ValueMHR
  rw [hdom]
  refine ⟨hM.1, ?_⟩
  intro x hx y hy a d ha hd had
  have hz := hM.1 hx hy ha hd had
  have hco := hM.2 hx hy ha hd had
  simp only [Set.mem_setOf_eq, smul_eq_mul] at hz
  simp only [smul_eq_mul] at hco ⊢
  rw [hlog x hx, hlog y hy, hlog _ hz]
  have hid : (a + d) * Real.log P = Real.log P := by rw [had, one_mul]
  have hsum : a * min (Real.log (valueTail μ V x)) (Real.log P) +
      d * min (Real.log (valueTail μ V y)) (Real.log P) ≤
      min (Real.log (valueTail μ V (a * x + d * y))) (Real.log P) := by
    apply le_min
    · exact le_trans (add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hd)) hco
    · have h₁ := mul_le_mul_of_nonneg_left
        (min_le_right (Real.log (valueTail μ V x)) (Real.log P)) ha
      have h₂ := mul_le_mul_of_nonneg_left
        (min_le_right (Real.log (valueTail μ V y)) (Real.log P)) hd
      linarith only [h₁, h₂, hid]
  linarith only [hsum, hid]

theorem ValueLaw.upper_mhr (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hU : UpperEvent U) (hp : 0 < μ.real {ω | U (V ω)}) :
    ValueMHR (givenEvent μ {ω | U (V ω)}) V :=
  hM.tail_truncation hp (h.upper_tail hU)

theorem ValueLaw.upper_inverse (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) (hU : UpperEvent U)
    (hp : 0 < μ.real {ω | U (V ω)}) :
    UpperInverse (valueTail (givenEvent μ {ω | U (V ω)}) V)
      (fun r => b (r * μ.real {ω | U (V ω)})) := by
  intro r hr hr₁ x
  have hm : r * μ.real {ω | U (V ω)} ≤ μ.real {ω | U (V ω)} :=
    mul_le_of_le_one_left hp.le hr₁
  have h₁ := le_trans hm (probability_mass_le_one (μ := μ) _)
  rw [h.upper_tail hU, le_div_iff₀ hp, le_min_iff]
  exact ⟨fun hh => (hb _ (mul_pos hr hp) h₁ x).mp hh.1,
    fun hh => ⟨(hb _ (mul_pos hr hp) h₁ x).mpr hh, hm⟩⟩

/-! This statement is pointwise on the report domain, including values of
zero probability. It supplies the strict side of the critical price test. -/

theorem UpperEvent.above_quantile (hU : UpperEvent U)
    (hb : UpperInverse (valueTail μ V) b) (hp : 0 < μ.real {ω | U (V ω)})
    {r x : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hx : b (r * μ.real {ω | U (V ω)}) < x) : U x := by
  by_contra hn
  have hsub : {ω | U (V ω)} ⊆ {ω | x ≤ V ω} := by
    intro ω hω
    change x ≤ V ω
    apply le_of_not_gt
    intro hlt
    exact hn (hU (V ω) x hlt.le hω)
  have hm := mul_le_of_le_one_left hp.le hr₁
  have h₁ := le_trans hm (probability_mass_le_one (μ := μ) _)
  have ht : r * μ.real {ω | U (V ω)} ≤ valueTail μ V x :=
    le_trans hm (probability_mass_mono hsub)
  exact (not_le_of_gt hx) ((hb _ (mul_pos hr hp) h₁ x).mp ht)

/-! Multiplying conditional rank curves by the event probability recovers
the original curves at the scaled rank. -/

theorem ValueLaw.upper_ranks (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) (hU : UpperEvent U)
    (hp : 0 < μ.real {ω | U (V ω)}) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    μ.real {ω | U (V ω)} * rankRevenue (fun q => b (q * μ.real {ω | U (V ω)})) r =
      rankRevenue b (r * μ.real {ω | U (V ω)}) ∧
    μ.real {ω | U (V ω)} * rankWelfare (givenEvent μ {ω | U (V ω)}) V
      (fun q => b (q * μ.real {ω | U (V ω)})) r =
      rankWelfare μ V b (r * μ.real {ω | U (V ω)}) := by
  let A := {ω | U (V ω)}
  let P := μ.real A
  let b' := fun q : ℝ => b (q * P)
  have hrev : P * rankRevenue b' r = rankRevenue b (r * P) := by
    unfold rankRevenue b'
    ring
  refine ⟨hrev, ?_⟩
  change P * rankWelfare (givenEvent μ A) V b' r = rankWelfare μ V b (r * P)
  rcases eq_or_lt_of_le hr with hr₀ | hr₀
  · subst r
    simp only [zero_mul, rankWelfare_zero, mul_zero]
  have hprod : 0 < r * P := mul_pos hr₀ hp
  have hex : P * meanExcess (givenEvent μ A) V (b' r) = meanExcess μ V (b (r * P)) := by
    have hm : MeasurableSet A := hU.measurable h.measurable
    unfold meanExcess
    rw [givenEvent_average hp]
    rw [← real_indicator_integral hm (h.int_excess (b' r))]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    by_cases ha : ω ∈ A
    · exact Set.indicator_of_mem ha _
    · have hle : V ω ≤ b (r * P) := by
        apply le_of_not_gt
        intro hlt
        exact ha (hU.above_quantile hb hp hr₀ hr₁ hlt)
      rw [Set.indicator_of_notMem ha]
      exact (max_eq_right (sub_nonpos.mpr hle)).symm
  rw [rankWelfare, if_neg hr₀.ne', rankWelfare, if_neg hprod.ne', mul_add, hrev, hex]

/-! A positive retained fraction below surplus eligibility has a quote
whose strict upper interval lies in both the conditioning event and the
surplus event. This uses the conditional distribution itself. -/

theorem ValueLaw.eligible_quote (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) (hU : UpperEvent U)
    (hp : 0 < μ.real {ω | U (V ω)}) {K : ℝ → Prop} {k c r : ℝ}
    (hK : ThresholdAt K k) (hr : 0 < r)
    (hle : r ≤ eligibleFraction (givenEvent μ {ω | U (V ω)}) V K c) :
    0 ≤ b (r * μ.real {ω | U (V ω)}) ∧
    ∀ x, b (r * μ.real {ω | U (V ω)}) < x → U x ∧ K (x - c) := by
  let A := {ω | U (V ω)}
  let ν := givenEvent μ A
  letI : IsProbabilityMeasure ν := givenEvent_probability hp
  have hr₁ : r ≤ 1 := le_trans hle (eligibleFraction_mem ν V K c).2
  have hmass : TailMass (valueTail ν V) (c + k) (eligibleFraction ν V K c) :=
    threshold_mass hK c
  have hbi := h.upper_inverse hb hU hp
  have hprice : c + k ≤ b (r * μ.real A) :=
    (hbi r hr hr₁ (c + k)).mp (le_trans hle hmass.1)
  have hm := mul_le_of_le_one_left hp.le hr₁
  have h₁ := le_trans hm (probability_mass_le_one (μ := μ) _)
  refine ⟨h.quantile_nonneg hb (mul_pos hr hp) h₁, ?_⟩
  intro x hx
  refine ⟨hU.above_quantile hb hp hr hr₁ hx, ?_⟩
  have hlt : k < x - c := by
    change b (r * μ.real A) < x at hx
    linarith
  rcases hK with hK | hK
  · exact (hK _).mpr hlt.le
  · exact (hK _).mpr hlt

end

noncomputable section

open MeasureTheory
open scoped Classical

variable {B S : Type*} [DecidableEq B] [DecidableEq S]

theorem zero_cost_upper_event (F : Family B S) (p : Allocation B S → ℕ)
    (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) :
    UpperEvent (fun x => EdgeAt F p v c i j x 0) := by
  intro x y hxy hx
  exact edge_at_buyer_mono hx hxy

/-! Application to the actual matching event, with the reports of both
endpoints varied and all other reports fixed. -/

theorem matching_edge_quote {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → ℝ} {b : ℝ → ℝ}
    (F : Family B S) (p : Allocation B S → ℕ) (v : B → ℝ) (c : S → ℝ)
    (i : B) (j : S) (h : ValueLaw μ V) (hb : UpperInverse (valueTail μ V) b)
    (hp : 0 < μ.real {ω | EdgeAt F p v c i j (V ω) 0})
    {K D : ℝ → Prop} {k r : ℝ} (hK : ThresholdAt K k)
    (hshape : ∀ x, EdgeAt F p v c i j x (c j) ↔
      EdgeAt F p v c i j x 0 ∧ K (x - c j) ∧ D (-(c j)))
    (hD : D (-(c j))) (hr : 0 < r)
    (hle : r ≤ eligibleFraction
      (givenEvent μ {ω | EdgeAt F p v c i j (V ω) 0}) V K (c j)) :
    0 ≤ b (r * μ.real {ω | EdgeAt F p v c i j (V ω) 0}) ∧
    ∀ x, b (r * μ.real {ω | EdgeAt F p v c i j (V ω) 0}) < x →
      EdgeAt F p v c i j x (c j) := by
  have hq := h.eligible_quote hb (zero_cost_upper_event F p v c i j) hp hK hr hle
  refine ⟨hq.1, ?_⟩
  intro x hx
  obtain ⟨hzero, hsurplus⟩ := hq.2 x hx
  exact (hshape x).mpr ⟨hzero, hsurplus, hD⟩

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! Randomization at a quantile. The seed has Lebesgue law on (0,1].
All counterfactual reports can use the same draw. -/

def tieSeed : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance tieSeed_probability : IsProbabilityMeasure tieSeed := by
  refine ⟨?_⟩
  rw [tieSeed, Measure.restrict_apply_univ, Real.volume_Ioc]
  simp

def eventBit (P : Prop) : ℝ := if P then 1 else 0

theorem eventBit_average {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (P : X → Prop)
    (hm : MeasurableSet {x | P x}) :
    Integrable (fun x => eventBit (P x)) ν ∧
    (∫ x, eventBit (P x) ∂ν) = ν.real {x | P x} := by
  have he : (fun x => eventBit (P x)) =
      {x | P x}.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : P x
    · rw [Set.indicator_of_mem (show x ∈ {a | P a} from hx)]
      exact if_pos hx
    · rw [Set.indicator_of_notMem (show x ∉ {a | P a} from hx)]
      exact if_neg hx
  rw [he]
  refine ⟨real_indicator_integrable hm (integrable_const _), ?_⟩
  rw [real_indicator_integral (ν := ν) hm (integrable_const (1 : ℝ)),
    restricted_real_const, smul_eq_mul, mul_one]

theorem tieSeed_cdf {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) :
    (∫ u, eventBit (u ≤ d) ∂tieSeed) = d := by
  have hm : MeasurableSet {u : ℝ | u ≤ d} := measurableSet_Iic
  rw [(eventBit_average tieSeed (fun u => u ≤ d) hm).2]
  have he : Set.Iic d ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 d := by
    ext u
    change (u ≤ d ∧ 0 < u ∧ u ≤ 1) ↔ 0 < u ∧ u ≤ d
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, le_trans h.2 hd₁⟩⟩
  change (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (Set.Iic d) = d
  rw [Measure.real, Measure.restrict_apply measurableSet_Iic, he,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hd]

theorem tieSeed_fill {A M r : ℝ} (hm : 0 ≤ M)
    (hlo : A ≤ r) (hhi : r ≤ A + M) :
    A + M * (∫ u, eventBit (A + u * M ≤ r) ∂tieSeed) = r := by
  rcases eq_or_lt_of_le hm with hm | hm
  · subst M
    rw [zero_mul, add_zero]
    linarith
  · let d := (r - A) / M
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hlo) hm.le
    have hd₁ : d ≤ 1 := (div_le_iff₀ hm).mpr (by linarith)
    have test (u : ℝ) : A + u * M ≤ r ↔ u ≤ d := by
      rw [show d = (r - A) / M from rfl, le_div_iff₀ hm]
      constructor <;> intro h <;> linarith
    have hi : (∫ u, eventBit (A + u * M ≤ r) ∂tieSeed) = d := by
      simp only [test]
      exact tieSeed_cdf hd hd₁
    have hid : d * M = r - A := div_mul_cancel₀ _ hm.ne'
    rw [hi, mul_comm M d, hid]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℝ}
variable {b : ℝ → ℝ} {U : ℝ → Prop}

def strictTail (μ : Measure Ω) (V : Ω → ℝ) (p : ℝ) : ℝ :=
  μ.real {ω | p < V ω}

def atomValue (μ : Measure Ω) (V : Ω → ℝ) (p : ℝ) : ℝ :=
  μ.real {ω | V ω = p}

def rankWin (μ : Measure Ω) (V : Ω → ℝ) (b : ℝ → ℝ)
    (U : ℝ → Prop) (r x u : ℝ) : Prop :=
  U x ∧ 0 < r ∧ (b r < x ∨
    (x = b r ∧ strictTail μ V x + u * atomValue μ V x ≤ r))

def winChance (μ : Measure Ω) (V : Ω → ℝ) (b : ℝ → ℝ)
    (U : ℝ → Prop) (r x : ℝ) : ℝ :=
  ∫ u, eventBit (rankWin μ V b U r x u) ∂tieSeed

theorem rankWin_seed_measurable (μ : Measure Ω) (V : Ω → ℝ)
    (b : ℝ → ℝ) (U : ℝ → Prop) (r x : ℝ) :
    MeasurableSet {u | rankWin μ V b U r x u} := by
  by_cases hu : U x
  · by_cases hr : 0 < r
    · by_cases hx : b r < x
      · simp [rankWin, hu, hr, hx]
      · by_cases he : x = b r
        · have heq : {u | rankWin μ V b U r x u} =
              {u : ℝ | strictTail μ V x + u * atomValue μ V x ≤ r} := by
            ext u
            exact ⟨fun h => (h.2.2.resolve_left hx).2,
              fun h => ⟨hu, hr, Or.inr ⟨he, h⟩⟩⟩
          rw [heq]
          exact measurableSet_le
            (measurable_const.add (measurable_id.mul measurable_const))
            measurable_const
        · simp [rankWin, hu, hr, hx, he]
    · simp [rankWin, hr]
  · simp [rankWin, hu]

theorem rankWin_seed_integrable (μ : Measure Ω) (V : Ω → ℝ)
    (b : ℝ → ℝ) (U : ℝ → Prop) (r x : ℝ) :
    Integrable (fun u => eventBit (rankWin μ V b U r x u)) tieSeed := by
  exact (eventBit_average tieSeed (rankWin μ V b U r x)
    (rankWin_seed_measurable μ V b U r x)).1

theorem winChance_zero (μ : Measure Ω) (V : Ω → ℝ) (b : ℝ → ℝ)
    (U : ℝ → Prop) (x : ℝ) : winChance μ V b U 0 x = 0 := by
  simp [winChance, rankWin, eventBit]

theorem winChance_above {r x : ℝ} (hu : U x) (hr : 0 < r) (hx : b r < x) :
    winChance μ V b U r x = 1 := by
  simp [winChance, rankWin, hu, hr, hx, eventBit, integral_const, Measure.real]

theorem winChance_below {r x : ℝ} (hx : x < b r) :
    winChance μ V b U r x = 0 := by
  simp [winChance, rankWin, not_lt_of_ge hx.le, hx.ne, eventBit]

variable [IsProbabilityMeasure μ]

theorem ValueLaw.strict_add_atom (h : ValueLaw μ V) (p : ℝ) :
    strictTail μ V p + atomValue μ V p = valueTail μ V p := by
  let A := {ω | p < V ω}
  let C := {ω | V ω = p}
  have hc : MeasurableSet C := h.measurable (measurableSet_singleton p)
  have hd : Disjoint A C := by
    apply Set.disjoint_left.mpr
    intro ω ha he
    exact (show p < V ω from ha).ne (show V ω = p from he).symm
  have hu : A ∪ C = {ω | p ≤ V ω} := by
    ext ω
    change (p < V ω ∨ V ω = p) ↔ p ≤ V ω
    constructor
    · rintro (h₁ | h₁)
      · exact h₁.le
      · exact h₁.ge
    · intro h₁
      rcases lt_or_eq_of_le h₁ with h₁ | h₁
      · exact Or.inl h₁
      · exact Or.inr h₁.symm
  change (μ A).toReal + (μ C).toReal = (μ {ω | p ≤ V ω}).toReal
  rw [← hu, measure_union hd hc,
    ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ C)]

/-! Approximation from above in price recovers the strict tail. This is
needed even when the upper inverse lies at a terminal atom. -/

theorem ValueLaw.strict_le_mass (h : ValueLaw μ V) {p r : ℝ}
    (hm : TailMass (valueTail μ V) p r) : strictTail μ V p ≤ r := by
  let z : ℕ → ℝ := fun n => p + 1 / ((n : ℝ) + 1)
  have hz (n : ℕ) : p < z n := by
    exact lt_add_of_pos_right _ (one_div_pos.mpr
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
  have hl : Tendsto z atTop (𝓝 (p + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hl
  have hf := eventBit_average μ (fun ω => p < V ω)
    (measurableSet_lt measurable_const h.measurable)
  have hlim : Tendsto (fun n => ∫ ω, tailFlag V (z n) ω ∂μ) atTop
      (𝓝 (∫ ω, eventBit (p < V ω) ∂μ)) := by
    refine integral_limit_of_stabilization (fun _ => (1 : ℝ))
      (fun n => h.int_flag (z n)) (integrable_const _) hf.1 ?_ ?_
    · intro n
      apply Eventually.of_forall
      intro ω
      by_cases h₁ : z n ≤ V ω <;> by_cases h₂ : p < V ω <;>
        simp [tailFlag, eventBit, h₁, h₂]
    · apply Eventually.of_forall
      intro ω
      by_cases hv : p < V ω
      · have hev : ∀ᶠ n in atTop, z n < V ω :=
          hl.eventually (Iio_mem_nhds hv)
        refine hev.mono ?_
        intro n hn
        simp [tailFlag, eventBit, hv, hn.le]
      · apply Eventually.of_forall
        intro n
        have hn : ¬ z n ≤ V ω := fun hle => hv (lt_of_lt_of_le (hz n) hle)
        simp [tailFlag, eventBit, hv, hn]
  change μ.real {ω | p < V ω} ≤ r
  rw [← hf.2]
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  rw [h.integral_flag]
  exact hm.2 _ (hz n)

theorem UpperEvent.above_of_mass (hU : UpperEvent U)
    (hb : UpperInverse (valueTail μ V) b) {r x : ℝ}
    (hr : 0 < r) (hle : r ≤ μ.real {ω | U (V ω)})
    (hx : b r < x) : U x := by
  by_contra hn
  have hsub : {ω | U (V ω)} ⊆ {ω | x ≤ V ω} := by
    intro ω hω
    change x ≤ V ω
    exact le_of_not_gt (fun hlt => hn (hU (V ω) x hlt.le hω))
  have hr₁ := le_trans hle (probability_mass_le_one (μ := μ) _)
  have ht : r ≤ valueTail μ V x := le_trans hle (probability_mass_mono hsub)
  exact (not_le_of_gt hx) ((hb r hr hr₁ x).mp ht)

/-! If efficiency excludes the quantile itself, its strictly higher values
already have the entire requested mass. Otherwise the lottery fills the
remaining fraction of the quantile atom exactly. -/

theorem ValueLaw.winChance_mass (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) (hU : UpperEvent U)
    {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ μ.real {ω | U (V ω)}) :
    Integrable (fun ω => winChance μ V b U r (V ω)) μ ∧
    (∫ ω, winChance μ V b U r (V ω) ∂μ) = r := by
  rcases eq_or_lt_of_le hr with hr | hr
  · subst r
    simp only [winChance_zero]
    exact ⟨integrable_const _, by simp⟩
  have hr₁ := le_trans hle (probability_mass_le_one (μ := μ) _)
  have hm := hb.mass hr hr₁
  have hs := h.strict_le_mass hm
  let w := winChance μ V b U r (b r)
  have hfill : strictTail μ V (b r) + atomValue μ V (b r) * w = r := by
    by_cases hu : U (b r)
    · have hw : w = (∫ u, eventBit
          (strictTail μ V (b r) + u * atomValue μ V (b r) ≤ r) ∂tieSeed) := by
        simp [w, winChance, rankWin, hu, hr]
      rw [hw]
      refine tieSeed_fill (M := atomValue μ V (b r)) ENNReal.toReal_nonneg hs ?_
      rw [h.strict_add_atom]
      exact hm.1
    · have hsub : {ω | U (V ω)} ⊆ {ω | b r < V ω} := by
        intro ω hω
        change b r < V ω
        exact lt_of_not_ge (fun hle' => hu (hU (V ω) (b r) hle' hω))
      have hge : r ≤ strictTail μ V (b r) :=
        le_trans hle (probability_mass_mono hsub)
      have hw : w = 0 := by simp [w, winChance, rankWin, hu, eventBit]
      rw [hw, mul_zero, add_zero]
      exact le_antisymm hs hge
  have hdec : (fun ω => winChance μ V b U r (V ω)) =
      (fun ω => eventBit (b r < V ω) + w * eventBit (V ω = b r)) := by
    funext ω
    rcases lt_trichotomy (V ω) (b r) with hlt | he | hgt
    · rw [winChance_below hlt]
      simp [eventBit, not_lt_of_ge hlt.le, hlt.ne]
    · rw [he]
      simp [eventBit, w]
    · have hu := hU.above_of_mass hb hr hle hgt
      rw [winChance_above hu hr hgt]
      simp [eventBit, hgt, hgt.ne']
  have hi := eventBit_average μ (fun ω => b r < V ω)
    (measurableSet_lt measurable_const h.measurable)
  have hj := eventBit_average μ (fun ω => V ω = b r)
    (h.measurable (measurableSet_singleton (b r)))
  rw [hdec]
  refine ⟨hi.1.add (hj.1.const_mul w), ?_⟩
  rw [integral_add hi.1 (hj.1.const_mul w), integral_const_mul, hi.2, hj.2,
    mul_comm w]
  exact hfill

theorem ValueLaw.winChance_gain (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) (hU : UpperEvent U)
    {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ μ.real {ω | U (V ω)}) (c : ℝ) :
    Integrable (fun ω => (V ω - c) * winChance μ V b U r (V ω)) μ ∧
    (∫ ω, (V ω - c) * winChance μ V b U r (V ω) ∂μ) =
      rankWelfare μ V b r - c * r := by
  rcases eq_or_lt_of_le hr with hr | hr
  · subst r
    simp only [winChance_zero, mul_zero, rankWelfare_zero, sub_zero]
    exact ⟨integrable_const _, by simp⟩
  have hm := h.winChance_mass hb hU hr.le hle
  have hdec : (fun ω => (V ω - c) * winChance μ V b U r (V ω)) =
      (fun ω => max (V ω - b r) 0 +
        (b r - c) * winChance μ V b U r (V ω)) := by
    funext ω
    rcases lt_trichotomy (V ω) (b r) with hlt | he | hgt
    · rw [winChance_below hlt, max_eq_right (sub_nonpos.mpr hlt.le)]
      ring
    · rw [he]
      simp
    · have hu := hU.above_of_mass hb hr hle hgt
      rw [winChance_above hu hr hgt, max_eq_left (sub_nonneg.mpr hgt.le)]
      ring
  rw [hdec]
  refine ⟨(h.int_excess _).add (hm.1.const_mul (b r - c)), ?_⟩
  rw [integral_add (h.int_excess _) (hm.1.const_mul (b r - c)),
    integral_const_mul, hm.2, rankWelfare, if_neg hr.ne', rankRevenue]
  unfold meanExcess
  ring

theorem ValueLaw.winChance_charge (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) (hU : UpperEvent U)
    {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ μ.real {ω | U (V ω)}) (c : ℝ) :
    Integrable (fun ω => (b r - c) * winChance μ V b U r (V ω)) μ ∧
    (∫ ω, (b r - c) * winChance μ V b U r (V ω) ∂μ) =
      rankRevenue b r - c * r := by
  have hm := h.winChance_mass hb hU hr hle
  refine ⟨hm.1.const_mul (b r - c), ?_⟩
  rw [integral_const_mul, hm.2, rankRevenue]
  ring

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! The retention fraction can be expressed in unconditional ranks. This
allows one buyer quantile and one tie lottery across all conditioning events.
The fraction is identically zero for a null conditioning event. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℝ}
variable {b y z : ℝ → ℝ} {U K D : ℝ → Prop} {E : ℝ → ℝ → Prop}
variable {k t a c : ℝ}

def scaledClip (μ : Measure Ω) (V : Ω → ℝ) (U K D : ℝ → Prop)
    (y : ℝ → ℝ) (q : ℝ) : ℝ :=
  costClip y (eligibleFraction (givenEvent μ {ω | U (V ω)}) V K) D q *
    μ.real {ω | U (V ω)}

structure FeasibleRank (μ : Measure Ω) (V : Ω → ℝ)
    (E : ℝ → ℝ → Prop) (z : ℝ → ℝ) : Prop where
  bounded : ∀ q, 0 ≤ q → 0 ≤ z q ∧ z q ≤ μ.real {ω | E (V ω) q}
  anti : ∀ q r, 0 ≤ q → q ≤ r → z r ≤ z q

def eventGain (V : Ω → ℝ) (E : ℝ → ℝ → Prop) (c : ℝ) (ω : Ω) : ℝ :=
  if E (V ω) c then V ω - c else 0

def buyerSlack (μ : Measure Ω) (V : Ω → ℝ) (b y : ℝ → ℝ)
    (t a c : ℝ) : ℝ :=
  pointSlack (rankWelfare μ V b) (rankRevenue b) t a c (y c)
    (∫ q in Set.Ioi c, y q) (meanExcess μ V c)

def lotteryScore (μ : Measure Ω) (V : Ω → ℝ) (b : ℝ → ℝ)
    (U : ℝ → Prop) (E : ℝ → ℝ → Prop) (z : ℝ → ℝ) (t a c : ℝ) : ℝ :=
  (1 - t) * (∫ ω, (V ω - c) * winChance μ V b (fun x => E x c) (z c) (V ω) ∂μ) +
  t * ((∫ ω, (b (z c) - c) * winChance μ V b (fun x => E x c) (z c) (V ω) ∂μ) -
    (∫ q in Set.Ioi c, z q)) +
  (1 - t) * (1 - a) * c * μ.real {ω | U (V ω)} -
  (1 - t) * a * (∫ ω, eventGain V E c ω ∂μ)

variable [IsProbabilityMeasure μ]

theorem givenEvent_weight (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Set Ω) (f : Ω → ℝ) :
    μ.real A * (∫ ω, f ω ∂givenEvent μ A) = ∫ ω in A, f ω ∂μ := by
  by_cases ha : μ A = 0
  · have hz : μ.restrict A = 0 := by
      apply Measure.ext
      intro B hB
      rw [Measure.restrict_apply hB]
      change μ (B ∩ A) = 0
      exact le_antisymm (le_trans (measure_mono Set.inter_subset_right) ha.le) bot_le
    rw [Measure.real, ha, ENNReal.toReal_zero, zero_mul, hz]
    simp
  · exact givenEvent_average (ENNReal.toReal_pos ha (measure_ne_top μ A)) f

theorem ValueLaw.scaledClip_feasible (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) (hU : UpperEvent U)
    (hK : ThresholdAt K k) (hD : UpperTest D)
    (hshape : ∀ x q, 0 ≤ q → (E x q ↔ U x ∧ K (x - q) ∧ D (-q)))
    (hy : ∀ q, 0 ≤ q → 0 ≤ y q)
    (hanti : ∀ q r, 0 ≤ q → q ≤ r → y r ≤ y q) :
    FeasibleRank μ V E (scaledClip μ V U K D y) := by
  let A := {ω | U (V ω)}
  let ν := givenEvent μ A
  rcases eq_or_lt_of_le (show 0 ≤ μ.real A from ENNReal.toReal_nonneg) with hz | hp
  · have hzero (q : ℝ) : scaledClip μ V U K D y q = 0 :=
      mul_eq_zero.mpr (Or.inr hz.symm)
    constructor
    · intro q _
      rw [hzero]
      exact ⟨le_rfl, ENNReal.toReal_nonneg⟩
    · intro q r _ _
      rw [hzero, hzero]
  · letI : IsProbabilityMeasure ν := givenEvent_probability hp
    have hν : ValueLaw ν V := h.given hp
    have hb' : UpperInverse (valueTail ν V) (fun r => b (r * μ.real A)) :=
      h.upper_inverse hb hU hp
    have hs := hν.eligible_ranks hb' hK
    constructor
    · intro q hq
      have hbound := costClip_bounds (P := D) hs hy hq
      refine ⟨mul_nonneg hbound.1 hp.le, ?_⟩
      by_cases hd : D (-q)
      · have hm : MeasurableSet {ω | K (V ω - q)} := by
          have hu : UpperEvent (fun x => K (x - q)) := by
            intro x x' hxx' hx
            exact threshold_mono hK (sub_le_sub_right hxx' q) hx
          exact hu.measurable h.measurable
        have he : {ω | E (V ω) q} = {ω | K (V ω - q)} ∩ A := by
          ext ω
          change E (V ω) q ↔ K (V ω - q) ∧ U (V ω)
          rw [hshape _ _ hq]
          exact ⟨fun hw => ⟨hw.2.1, hw.1⟩, fun hw => ⟨hw.2, hw.1, hd⟩⟩
        have hmass : eligibleFraction ν V K q * μ.real A = μ.real {ω | E (V ω) q} := by
          rw [he]
          change (givenEvent μ A).real {ω | K (V ω - q)} * μ.real A = _
          rw [givenEvent_mass hm, div_mul_cancel₀ _ hp.ne']
        rw [← hmass]
        exact mul_le_mul_of_nonneg_right hbound.2.1 hp.le
      · have he : costClip y (eligibleFraction ν V K) D q = 0 := if_neg hd
        change costClip y (eligibleFraction ν V K) D q * μ.real A ≤ _
        rw [he, zero_mul]
        exact ENNReal.toReal_nonneg
    · intro q r hq hqr
      exact mul_le_mul_of_nonneg_right (costClip_anti hs hy hanti hD hq hqr) hp.le

theorem ValueLaw.eventGain_scale (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) (hU : UpperEvent U)
    (hK : ThresholdAt K k)
    (hshape : ∀ x, E x c ↔ U x ∧ K (x - c) ∧ D (-c)) :
    μ.real {ω | U (V ω)} *
      (if D (-c) then (∫ ω, eligibleGain V K c ω ∂givenEvent μ {ω | U (V ω)}) else 0) =
      ∫ ω, eventGain V E c ω ∂μ := by
  by_cases hd : D (-c)
  · have he : eventGain V E c = {ω | U (V ω)}.indicator (eligibleGain V K c) := by
      funext ω
      by_cases hu : U (V ω)
      · rw [Set.indicator_of_mem (show ω ∈ {a | U (V a)} from hu)]
        simp [eventGain, eligibleGain, hshape (V ω), hu, hd]
      · rw [Set.indicator_of_notMem (show ω ∉ {a | U (V a)} from hu)]
        simp [eventGain, hshape (V ω), hu]
    rw [if_pos hd, he, real_indicator_integral (ν := μ)
      (hU.measurable h.measurable) (h.eligible_gain hb hK c).1]
    exact givenEvent_weight μ _ _
  · have he : eventGain V E c = fun _ => 0 := by
      funext ω
      simp [eventGain, hshape (V ω), hd]
    rw [if_neg hd, he]
    simp

/-! The weighted edge inequality expressed with actual buyer values and
uniform tie lotteries. Its only bilateral input is the unrestricted
pointwise slack for the conditional buyer. -/

theorem ValueLaw.scaledClip_score (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b) (hU : UpperEvent U)
    (hK : ThresholdAt K k) (hD : UpperTest D) (hk : 0 ≤ k)
    (hshape : ∀ x q, 0 ≤ q → (E x q ↔ U x ∧ K (x - q) ∧ D (-q)))
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : 0 ≤ c)
    (hy : ∀ q, 0 ≤ q → 0 ≤ y q ∧ y q ≤ 1)
    (hanti : ∀ q r, 0 ≤ q → q ≤ r → y r ≤ y q)
    (hi : Integrable y (volume.restrict (Set.Ioi c)))
    (hbase : 0 < μ.real {ω | U (V ω)} →
      0 ≤ buyerSlack (givenEvent μ {ω | U (V ω)}) V
        (fun r => b (r * μ.real {ω | U (V ω)})) y t a c) :
    Integrable (scaledClip μ V U K D y) (volume.restrict (Set.Ioi c)) ∧
    0 ≤ lotteryScore μ V b U E (scaledClip μ V U K D y) t a c := by
  let A := {ω | U (V ω)}
  let P := μ.real A
  let ν := givenEvent μ A
  let b' := fun r : ℝ => b (r * P)
  let s := eligibleFraction ν V K
  let z' := costClip y s D
  have hy₀ : ∀ q, 0 ≤ q → 0 ≤ y q := fun q hq => (hy q hq).1
  have hfeas := h.scaledClip_feasible hb hU hK hD hshape hy₀ hanti
  have hbound := hfeas.bounded c hc
  have hEc : UpperEvent (fun x => E x c) := by
    intro x x' hxx' he
    obtain ⟨hu, hs, hd⟩ := (hshape x c hc).mp he
    exact (hshape x' c hc).mpr ⟨hU _ _ hxx' hu,
      threshold_mono hK (sub_le_sub_right hxx' c) hs, hd⟩
  have hgain := (h.winChance_gain hb hEc hbound.1 hbound.2 c).2
  have hcharge := (h.winChance_charge hb hEc hbound.1 hbound.2 c).2
  have htarget := h.eventGain_scale hb hU hK (fun x => hshape x c hc)
  unfold lotteryScore
  rw [hgain, hcharge, ← htarget]
  rcases eq_or_lt_of_le (show 0 ≤ P from ENNReal.toReal_nonneg) with hz | hp
  · have hzero : scaledClip μ V U K D y = fun _ => 0 := by
      funext q
      exact mul_eq_zero.mpr (Or.inr hz.symm)
    have hmass : μ.real {ω | U (V ω)} = 0 := hz.symm
    rw [hzero]
    constructor
    · simp
    · simp [hmass, rankWelfare_zero, rankRevenue_zero]
  · letI : IsProbabilityMeasure ν := givenEvent_probability hp
    have hν : ValueLaw ν V := h.given hp
    have hb' : UpperInverse (valueTail ν V) b' := h.upper_inverse hb hU hp
    have hM' : ValueMHR ν V := h.upper_mhr hM hU hp
    have hs : EligibleRanks (rankWelfare ν V b') k s := hν.eligible_ranks hb' hK
    have hzint : Integrable z' (volume.restrict (Set.Ioi c)) :=
      costClip_integrable hs hy₀ hanti hD hc hi
    refine ⟨hzint.mul_const P, ?_⟩
    have hzmem := costClip_bounds (P := D) hs hy₀ hc
    have hz₀ : 0 ≤ z' c := hzmem.1
    have hz₁ : z' c ≤ 1 := le_trans hzmem.2.1 (hs.mem c hc).2
    have hrank : P * rankRevenue b' (z' c) = rankRevenue b (z' c * P) ∧
        P * rankWelfare ν V b' (z' c) = rankWelfare μ V b (z' c * P) :=
      h.upper_ranks hb hU hp hz₀ hz₁
    have hrent : P * (∫ q in Set.Ioi c, z' q) =
        ∫ q in Set.Ioi c, scaledClip μ V U K D y q := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => mul_comm P (z' q))
    have hcut : 0 ≤ pointSlack (rankWelfare ν V b') (rankRevenue b') t a c
        (z' c) (∫ q in Set.Ioi c, z' q)
        (if D (-c) then (∫ ω, eligibleGain V K c ω ∂ν) else 0) :=
      hν.cutoff hM' hb' hK hD hk ht ht' ha ha' hc hy hanti hi (hbase hp)
    have hscaled := mul_nonneg hp.le hcut
    unfold pointSlack at hscaled
    change 0 ≤ (1 - t) * (rankWelfare μ V b (z' c * P) - c * (z' c * P)) +
      t * ((rankRevenue b (z' c * P) - c * (z' c * P)) -
        (∫ q in Set.Ioi c, scaledClip μ V U K D y q)) +
      (1 - t) * (1 - a) * c * P -
      (1 - t) * a * (P * (if D (-c) then
        (∫ ω, eligibleGain V K c ω ∂ν) else 0))
    rw [← hrank.1, ← hrank.2, ← hrent]
    linear_combination hscaled

/-! Implementation as a rank plan for the original, unconditional buyer.
No regularity of the seller distribution is used here. -/

def FeasibleRank.toPlan (hz : FeasibleRank μ V E z)
    (hb : UpperInverse (valueTail μ V) b) : RankPlan where
  fraction := z
  quantile := b
  above := strictTail μ V
  atom := atomValue μ V
  fraction_mem := by
    intro q hq
    have hm := hz.bounded q hq
    exact ⟨hm.1, le_trans hm.2 (probability_mass_le_one (μ := μ) _)⟩
  fraction_anti := hz.anti
  quantile_anti := fun _ _ hs hsy hy => hb.anti hs hsy hy

variable {B S : Type*} [DecidableEq B] [DecidableEq S]
variable {F : Family B S} {p : Allocation B S → ℕ}
variable {v : B → ℝ} {c₀ : S → ℝ} {i : B} {j : S}
variable {R : Plans B S} {u : B → S → ℝ}

theorem chosen_update_edge (hp : Function.Injective p)
    (F : Family B S) (v : B → ℝ) (c₀ : S → ℝ) (i : B) (j : S) (x q : ℝ) :
    (i, j) ∈ chosen F p (Function.update v i x) (Function.update c₀ j q) ↔
      EdgeAt F p v c₀ i j x q := by
  constructor
  · intro he
    exact ⟨_, chosen_efficient F p _ _, he⟩
  · rintro ⟨m, hm, he⟩
    have heq := optimal_unique hp hm (chosen_efficient F p
      (Function.update v i x) (Function.update c₀ j q))
    rw [← heq]
    exact he

theorem feasibleRank_trade_test (hp : Function.Injective p)
    (hb : UpperInverse (valueTail μ V) b)
    (hz : FeasibleRank μ V (EdgeAt F p v c₀ i j) z)
    (hplan : planAt R v c₀ i j = hz.toPlan hb) (x q : ℝ) :
    (i, j) ∈ trades F p R u (Function.update v i x) (Function.update c₀ j q) ↔
      rankWin μ V b (fun w => EdgeAt F p v c₀ i j w q) (z q) x (u i j) := by
  have hplan' : planAt R (Function.update v i x) (Function.update c₀ j q) i j =
      hz.toPlan hb := by
    simp only [planAt, report_overwrite]
    exact hplan
  rw [mem_trades, chosen_update_edge hp, hplan', Function.update_self,
    Function.update_self] <;> exact Iff.rfl

theorem feasibleRank_trade_probability (hp : Function.Injective p)
    (hb : UpperInverse (valueTail μ V) b)
    (hz : FeasibleRank μ V (EdgeAt F p v c₀ i j) z)
    (hplan : planAt R v c₀ i j = hz.toPlan hb)
    (seeds : ℝ → B → S → ℝ) (hseed : ∀ w, seeds w i j = w) (x q : ℝ) :
    (∫ w, eventBit ((i, j) ∈ trades F p R (seeds w)
      (Function.update v i x) (Function.update c₀ j q)) ∂tieSeed) =
      winChance μ V b (fun a => EdgeAt F p v c₀ i j a q) (z q) x := by
  unfold winChance
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  apply congrArg eventBit
  apply propext
  rw [feasibleRank_trade_test (u := seeds w) hp hb hz hplan, hseed]

theorem feasibleRank_buyer_charge (hp : Function.Injective p)
    (h : ValueLaw μ V) (hb : UpperInverse (valueTail μ V) b)
    (hz : FeasibleRank μ V (EdgeAt F p v c₀ i j) z)
    (hplan : planAt R v c₀ i j = hz.toPlan hb)
    (hc : 0 ≤ c₀ j) (he : (i, j) ∈ trades F p R u v c₀) :
    (critical (trades F p R u)).charge v c₀ i = b (z (c₀ j)) := by
  have hr := (mem_trades.mp he).2.1
  rw [hplan] at hr
  change 0 < z (c₀ j) at hr
  have hlim := (hz.bounded (c₀ j) hc).2
  have hr₁ := le_trans hlim (probability_mass_le_one (μ := μ) _)
  have hq : quote R v c₀ i j = b (z (c₀ j)) := by
    unfold quote
    rw [hplan] <;> rfl
  have hU : UpperEvent (fun x => EdgeAt F p v c₀ i j x (c₀ j)) := by
    intro x x' hxx' hw
    exact edge_at_buyer_mono hw hxx'
  have hnonneg : 0 ≤ quote R v c₀ i j := by
    rw [hq]
    exact h.quantile_nonneg hb hr hr₁
  have hfull : ∀ x, quote R v c₀ i j < x → EdgeAt F p v c₀ i j x (c₀ j) := by
    intro x hx
    rw [hq] at hx
    exact hU.above_of_mass hb hr hlim hx
  exact (buyer_charge_eq_quote hp he hnonneg hfull).trans hq

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! Measurability of the lottery on the product of buyer and seed spaces.
The value of the quantile at rank zero can be arbitrary. -/

theorem UpperInverse.measurable_comp_rank {X : Type*} [MeasurableSpace X]
    {T b : ℝ → ℝ} (hb : UpperInverse T b) {r : X → ℝ}
    (hr : Measurable r) (hmem : ∀ x, 0 ≤ r x ∧ r x ≤ 1) :
    Measurable (fun x => b (r x)) := by
  apply measurable_of_Iio
  intro p
  change MeasurableSet {x | b (r x) < p}
  have he : {x | b (r x) < p} =
      ({x | 0 < r x} ∩ {x | T p < r x}) ∪
      ({x | r x ≤ 0} ∩ {_x : X | b 0 < p}) := by
    ext x
    change b (r x) < p ↔
      (0 < r x ∧ T p < r x) ∨ (r x ≤ 0 ∧ b 0 < p)
    rcases eq_or_lt_of_le (hmem x).1 with hz | hp
    · rw [← hz]
      simp
    · have ht : b (r x) < p ↔ T p < r x := by
        rw [lt_iff_not_ge, ← hb (r x) hp (hmem x).2 p, not_le]
      simp [hp, not_le_of_gt hp, ht]
  have hc : MeasurableSet {_x : X | b 0 < p} := by
    by_cases h : b 0 < p <;> simp [h]
  have hpos : MeasurableSet {x | 0 < r x} := measurableSet_lt measurable_const hr
  have htail : MeasurableSet {x | T p < r x} := measurableSet_lt measurable_const hr
  have hzero : MeasurableSet {x | r x ≤ 0} := measurableSet_le hr measurable_const
  rw [he]
  exact (hpos.inter htail).union (hzero.inter hc)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℝ}
variable {b z : ℝ → ℝ} {E : ℝ → ℝ → Prop}

/-- Clamping the cost in the rank argument gives a measurable extension
outside the nonnegative report domain. -/
def lotteryBit (μ : Measure Ω) (V : Ω → ℝ) (b : ℝ → ℝ)
    (E : ℝ → ℝ → Prop) (z : ℝ → ℝ) (q : ℝ) (w : Ω × ℝ) : ℝ :=
  eventBit (rankWin μ V b (fun x => E x q) (z (max q 0)) (V w.1) w.2)

variable [IsProbabilityMeasure μ]

theorem ValueLaw.strict_measurable (h : ValueLaw μ V) :
    Measurable (strictTail μ V) := by
  have ha : Antitone (strictTail μ V) := by
    intro x y hxy
    apply probability_mass_mono
    intro ω hω
    exact lt_of_le_of_lt hxy hω
  exact ha.measurable

theorem ValueLaw.atom_measurable (h : ValueLaw μ V) :
    Measurable (atomValue μ V) := by
  have he : atomValue μ V = fun x => valueTail μ V x - strictTail μ V x := by
    funext x
    linarith [h.strict_add_atom x]
  have ha : Antitone (valueTail μ V) := valueTail_anti
  rw [he]
  exact ha.measurable.sub h.strict_measurable

theorem FeasibleRank.lottery_measurable (hz : FeasibleRank μ V E z)
    (h : ValueLaw μ V) (hb : UpperInverse (valueTail μ V) b)
    {X : Type*} [MeasurableSpace X] {q : X → ℝ} {w : X → Ω × ℝ}
    (hq : Measurable q) (hw : Measurable w)
    (he : MeasurableSet {a | E (V (w a).1) (q a)}) :
    Measurable (fun a => lotteryBit μ V b E z (q a) (w a)) := by
  let r := fun a => z (max (q a) 0)
  let x := fun a => V (w a).1
  have ha : Antitone (fun d : ℝ => z (max d 0)) := by
    intro d d' hdd'
    exact hz.anti _ _ (le_max_right _ _) (max_le_max hdd' le_rfl)
  have hr : Measurable r := ha.measurable.comp hq
  have hx : Measurable x := h.measurable.comp (measurable_fst.comp hw)
  have hmem (a : X) : 0 ≤ r a ∧ r a ≤ 1 := by
    have hbound := hz.bounded (max (q a) 0) (le_max_right _ _)
    exact ⟨hbound.1, le_trans hbound.2 (probability_mass_le_one (μ := μ) _)⟩
  have hbr := hb.measurable_comp_rank hr hmem
  have hpos : MeasurableSet {a | 0 < r a} := measurableSet_lt measurable_const hr
  have hhigh : MeasurableSet {a | b (r a) < x a} := measurableSet_lt hbr hx
  have heq : MeasurableSet {a | x a = b (r a)} := by
    have hzero := (hx.sub hbr) (measurableSet_singleton (0 : ℝ))
    change MeasurableSet {a | x a - b (r a) = 0} at hzero
    simpa only [sub_eq_zero] using hzero
  have ht : MeasurableSet {a | strictTail μ V (x a) +
      (w a).2 * atomValue μ V (x a) ≤ r a} := by
    exact measurableSet_le ((h.strict_measurable.comp hx).add
      ((measurable_snd.comp hw).mul (h.atom_measurable.comp hx))) hr
  have hwin : MeasurableSet {a | rankWin μ V b (fun d => E d (q a))
      (r a) (x a) (w a).2} :=
    he.inter (hpos.inter (hhigh.union (heq.inter ht)))
  unfold lotteryBit eventBit
  exact Measurable.ite hwin measurable_const measurable_const

/-! Real product integrals from Tonelli's theorem. The section lemmas
keep the integrability obligations explicit for signed payoffs. -/

section

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] {ρ : Measure X} {ν : Measure Y} {τ : Measure Z}
  [SFinite ρ] [SFinite ν]

theorem real_prod_integrable {f : X × Y → ℝ} (hm : Measurable f)
    (hsec : ∀ᵐ x ∂ρ, Integrable (fun y => f (x, y)) ν)
    (hi : Integrable (fun x => ∫ y, ‖f (x, y)‖ ∂ν) ρ) :
    Integrable f (ρ.prod ν) := by
  have hn : Measurable (fun w => ‖f w‖ₑ) := by
    simpa only [ofReal_norm_eq_enorm] using hm.norm.ennreal_ofReal
  have he : (fun x => ∫⁻ y, ‖f (x, y)‖ₑ ∂ν) =ᵐ[ρ]
      (fun x => ‖(∫ y, ‖f (x, y)‖ ∂ν)‖ₑ) := by
    apply hsec.mono
    intro x hx
    have hfin : (∫⁻ y, ‖f (x, y)‖ₑ ∂ν) < ⊤ := hx.hasFiniteIntegral
    have hnn : ∀ᵐ y ∂ν, 0 ≤ ‖f (x, y)‖ :=
      Eventually.of_forall (fun _ => norm_nonneg _)
    have hreal : (∫ y, ‖f (x, y)‖ ∂ν) = (∫⁻ y, ‖f (x, y)‖ₑ ∂ν).toReal := by
      have h := integral_eq_lintegral_of_nonneg_ae hnn hx.norm.aestronglyMeasurable
      simpa only [ofReal_norm_eq_enorm] using h
    have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r‖ₑ = ENNReal.ofReal r := by
      rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg hr]
    change (∫⁻ y, ‖f (x, y)‖ₑ ∂ν) = ‖(∫ y, ‖f (x, y)‖ ∂ν)‖ₑ
    rw [hnorm _ (integral_nonneg_of_ae hnn), hreal, ENNReal.ofReal_toReal hfin.ne]
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ w, ‖f w‖ₑ ∂(ρ.prod ν)) < ⊤
  rw [lintegral_prod _ hn.aemeasurable, lintegral_congr_ae he]
  exact hi.hasFiniteIntegral

theorem real_prod_sections {f : X × Y → ℝ} (hm : Measurable f)
    (hi : Integrable f (ρ.prod ν)) :
    ∀ᵐ x ∂ρ, Integrable (fun y => f (x, y)) ν := by
  have hn : Measurable (fun w => ‖f w‖ₑ) := by
    simpa only [ofReal_norm_eq_enorm] using hm.norm.ennreal_ofReal
  have hfin : (∫⁻ w, ‖f w‖ₑ ∂(ρ.prod ν)) < ⊤ := hi.hasFiniteIntegral
  rw [lintegral_prod _ hn.aemeasurable] at hfin
  have hmeas : Measurable (fun x => ∫⁻ y, ‖f (x, y)‖ₑ ∂ν) :=
    hn.lintegral_prod_right'
  apply (ae_lt_top hmeas hfin.ne).mono
  intro x hx
  have hmx : Measurable (fun y => f (x, y)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  exact ⟨hmx.aestronglyMeasurable, hx⟩

/-- Convert either order of nonnegative Tonelli integration into real
integrals. The ambient integrability ensures finite sections almost everywhere. -/
theorem real_nonneg_sections {F : Z → ℝ} {f : X × Y → ℝ}
    (hi : Integrable F τ) (hn : ∀ w, 0 ≤ F w)
    (hm : Measurable f) (hf : ∀ w, 0 ≤ f w)
    (he : (∫⁻ w, ENNReal.ofReal (F w) ∂τ) =
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν) ∂ρ) :
    Integrable (fun x => ∫ y, f (x, y) ∂ν) ρ ∧
    (∫ w, F w ∂τ) = ∫ x, (∫ y, f (x, y) ∂ν) ∂ρ := by
  let H : X → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν
  have hH : Measurable H := hm.ennreal_ofReal.lintegral_prod_right'
  have hfin : (∫⁻ x, H x ∂ρ) < ⊤ := by
    change (∫⁻ x, (∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν) ∂ρ) < ⊤
    rw [← he]
    have hnorm : (∫⁻ w, ‖F w‖ₑ ∂τ) < ⊤ := hi.hasFiniteIntegral
    refine lt_of_le_of_lt (lintegral_mono ?_) hnorm
    intro w
    change ENNReal.ofReal (F w) ≤ ‖F w‖ₑ
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (hn w)]
  have ha : ∀ᵐ x ∂ρ, ENNReal.ofReal ((H x).toReal) = H x := by
    apply (ae_lt_top hH hfin.ne).mono
    intro x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hreal : Integrable (fun x => (H x).toReal) ρ := by
    refine ⟨hH.ennreal_toReal.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖(H x).toReal‖ₑ ∂ρ) < ⊤
    simp only [← ofReal_norm_eq_enorm, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
    rw [lintegral_congr_ae ha]
    exact hfin
  have hsection : (fun x => ∫ y, f (x, y) ∂ν) = fun x => (H x).toReal := by
    funext x
    have hmx : Measurable (fun y => f (x, y)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun y => hf (x, y))) hmx.aestronglyMeasurable
  rw [hsection]
  refine ⟨hreal, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn)
    hi.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun x => ENNReal.toReal_nonneg (a := H x)))
      hreal.aestronglyMeasurable,
    lintegral_congr_ae ha]
  exact congrArg ENNReal.toReal he

/-- Signed integration from a common identity for nonnegative tests.
This also applies to resampling and to reassociation of independent draws. -/
theorem real_signed_sections {F : Z → ℝ} {f : X × Y → ℝ}
    (hi : Integrable F τ) (hm : Measurable f)
    (hs : ∀ᵐ x ∂ρ, Integrable (fun y => f (x, y)) ν)
    (he : ∀ k : ℝ → ℝ≥0∞, Measurable k →
      (∫⁻ w, k (F w) ∂τ) = ∫⁻ x, (∫⁻ y, k (f (x, y)) ∂ν) ∂ρ) :
    Integrable (fun x => ∫ y, f (x, y) ∂ν) ρ ∧
    (∫ w, F w ∂τ) = ∫ x, (∫ y, f (x, y) ∂ν) ∂ρ := by
  have hav (g : ℝ → ℝ) (hg : Measurable g) (hg₀ : ∀ r, 0 ≤ g r)
      (hgi : Integrable (fun w => g (F w)) τ) :
      Integrable (fun x => ∫ y, g (f (x, y)) ∂ν) ρ ∧
      (∫ w, g (F w) ∂τ) = ∫ x, (∫ y, g (f (x, y)) ∂ν) ∂ρ := by
    exact real_nonneg_sections (ρ := ρ) (ν := ν)
      (f := fun w => g (f w)) hgi (fun w => hg₀ (F w))
      (hg.comp hm) (fun w => hg₀ (f w))
      (he (fun r => ENNReal.ofReal (g r)) hg.ennreal_ofReal)
  let g : ℝ → ℝ := fun r => ‖r‖ + r
  have hg : Measurable g :=
    (measurable_id : Measurable (id : ℝ → ℝ)).norm.add measurable_id
  have hg₀ (r : ℝ) : 0 ≤ g r := by
    unfold g
    rw [Real.norm_eq_abs]
    linarith [neg_le_abs r]
  have h₁ := hav g hg hg₀ (hi.norm.add hi)
  have h₂ := hav (fun r => ‖r‖)
    (measurable_id : Measurable (id : ℝ → ℝ)).norm (fun r => norm_nonneg r) hi.norm
  have hd : (fun x => (∫ y, g (f (x, y)) ∂ν) - (∫ y, ‖f (x, y)‖ ∂ν)) =ᵐ[ρ]
      (fun x => ∫ y, f (x, y) ∂ν) := by
    apply hs.mono
    intro x hx
    change (∫ y, ‖f (x, y)‖ + f (x, y) ∂ν) - (∫ y, ‖f (x, y)‖ ∂ν) =
      ∫ y, f (x, y) ∂ν
    rw [integral_add hx.norm hx]
    ring
  refine ⟨(h₁.1.sub h₂.1).congr hd, ?_⟩
  calc
    _ = (∫ w, g (F w) ∂τ) - (∫ w, ‖F w‖ ∂τ) := by
      unfold g
      rw [integral_add hi.norm hi]
      ring
    _ = _ := by
      rw [h₁.2, h₂.2, ← integral_sub h₁.1 h₂.1]
      exact integral_congr_ae hd

theorem real_prod_integral {f : X × Y → ℝ} (hm : Measurable f)
    (hi : Integrable f (ρ.prod ν))
    (hsec : ∀ᵐ x ∂ρ, Integrable (fun y => f (x, y)) ν) :
    (∫ w, f w ∂(ρ.prod ν)) = ∫ x, (∫ y, f (x, y) ∂ν) ∂ρ := by
  exact (real_signed_sections (ρ := ρ) (ν := ν) (F := f) (f := f)
    hi hm hsec (fun k hk => lintegral_prod _ (hk.comp hm).aemeasurable)).2

end

/-! Integration against an independent uniform seed. -/

theorem lift_independent {Z : Type*} [MeasurableSpace Z]
    (η : Measure Z) [IsProbabilityMeasure η]
    {g : Ω → ℝ} (hg : Measurable g) (hi : Integrable g μ) :
    Integrable (fun w : Ω × Z => g w.1) (μ.prod η) ∧
    (∫ w, g w.1 ∂(μ.prod η)) = ∫ ω, g ω ∂μ := by
  have hm : Measurable (fun w : Ω × Z => g w.1) := hg.comp measurable_fst
  have hsec : ∀ᵐ x ∂μ, Integrable (fun _ : Z => g x) η :=
    Eventually.of_forall (fun _ => integrable_const _)
  have hf : Integrable (fun w : Ω × Z => g w.1) (μ.prod η) := by
    refine real_prod_integrable hm hsec ?_
    simpa [integral_const, Measure.real] using hi.norm
  refine ⟨hf, ?_⟩
  rw [real_prod_integral hm hf hsec]
  simp [integral_const, Measure.real]

theorem lift_buyer_seed {g : Ω → ℝ} (hg : Measurable g) (hi : Integrable g μ) :
    Integrable (fun w : Ω × ℝ => g w.1) (μ.prod tieSeed) ∧
    (∫ w, g w.1 ∂(μ.prod tieSeed)) = ∫ ω, g ω ∂μ :=
  lift_independent tieSeed hg hi

theorem lotteryBit_weight {q : ℝ} (hq : 0 ≤ q)
    (hm : Measurable (lotteryBit μ V b E z q))
    {g : Ω → ℝ} (hg : Measurable g) (hi : Integrable g μ) :
    Integrable (fun w : Ω × ℝ => g w.1 * lotteryBit μ V b E z q w)
      (μ.prod tieSeed) ∧
    (∫ w, g w.1 * lotteryBit μ V b E z q w ∂(μ.prod tieSeed)) =
      ∫ ω, g ω * winChance μ V b (fun x => E x q) (z q) (V ω) ∂μ := by
  have hf := (lift_buyer_seed hg hi).1
  have hm' : Measurable (fun w : Ω × ℝ => g w.1) := hg.comp measurable_fst
  have hi' : Integrable (fun w : Ω × ℝ => g w.1 * lotteryBit μ V b E z q w)
      (μ.prod tieSeed) := by
    refine Integrable.mono' hf.norm (hm'.mul hm).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro w
    change ‖g w.1 * lotteryBit μ V b E z q w‖ ≤ ‖g w.1‖
    unfold lotteryBit eventBit
    split
    · rw [mul_one]
    · rw [mul_zero, norm_zero]
      exact norm_nonneg _
  refine ⟨hi', ?_⟩
  have hsec : ∀ᵐ ω ∂μ, Integrable
      (fun u => g ω * lotteryBit μ V b E z q (ω, u)) tieSeed := by
    apply Eventually.of_forall
    intro ω
    exact (rankWin_seed_integrable μ V b (fun x => E x q)
      (z (max q 0)) (V ω)).const_mul (g ω)
  rw [real_prod_integral
    (f := fun w : Ω × ℝ => g w.1 * lotteryBit μ V b E z q w)
    (hm'.mul hm) hi' hsec]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  simp only [lotteryBit, max_eq_left hq, winChance, integral_const_mul]

theorem FeasibleRank.bit_mass (hz : FeasibleRank μ V E z)
    (h : ValueLaw μ V) (hb : UpperInverse (valueTail μ V) b)
    {q : ℝ} (hq : 0 ≤ q) (hU : UpperEvent (fun x => E x q)) :
    Integrable (lotteryBit μ V b E z q) (μ.prod tieSeed) ∧
    (∫ w, lotteryBit μ V b E z q w ∂(μ.prod tieSeed)) = z q := by
  have hm : Measurable (lotteryBit μ V b E z q) := by
    exact hz.lottery_measurable h hb (q := fun _ : Ω × ℝ => q) (w := id)
      measurable_const measurable_id
      (hU.measurable (h.measurable.comp measurable_fst))
  have hbound := hz.bounded q hq
  have hw := (h.winChance_mass hb hU hbound.1 hbound.2).2
  have hi := lotteryBit_weight hq hm (g := fun _ => 1)
    measurable_const (integrable_const _)
  simpa only [one_mul, hw] using hi

/-! The rent identity uses the Lebesgue measure on counterfactual costs,
independently of the actual distribution of seller costs. -/

theorem FeasibleRank.rent_average (hz : FeasibleRank μ V E z)
    (h : ValueLaw μ V) (hb : UpperInverse (valueTail μ V) b)
    (hU : ∀ q, UpperEvent (fun x => E x q))
    (he : MeasurableSet {a : ℝ × (Ω × ℝ) | E (V a.2.1) a.1})
    {c : ℝ} (hc : 0 ≤ c) (hi : Integrable z (volume.restrict (Set.Ioi c))) :
    Integrable (fun w => ∫ q in Set.Ioi c, lotteryBit μ V b E z q w)
      (μ.prod tieSeed) ∧
    (∫ w, (∫ q in Set.Ioi c, lotteryBit μ V b E z q w) ∂(μ.prod tieSeed)) =
      ∫ q in Set.Ioi c, z q := by
  let ρ : Measure ℝ := volume.restrict (Set.Ioi c)
  let P := μ.prod tieSeed
  let f := fun a : ℝ × (Ω × ℝ) => lotteryBit μ V b E z a.1 a.2
  have hm : Measurable f :=
    hz.lottery_measurable h hb measurable_fst measurable_snd he
  have hev : ∀ᵐ q ∂ρ, 0 ≤ q := by
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro q hq
    exact le_trans hc (le_of_lt hq)
  have hsec : ∀ᵐ q ∂ρ, Integrable (fun w => f (q, w)) P :=
    hev.mono (fun q hq => (hz.bit_mass h hb hq (hU q)).1)
  have hf : Integrable f (ρ.prod P) := by
    refine real_prod_integrable hm hsec ?_
    · refine hi.congr (hev.mono ?_)
      intro q hq
      have hn (w : Ω × ℝ) : ‖f (q, w)‖ = f (q, w) := by
        rw [Real.norm_eq_abs]
        apply abs_of_nonneg
        unfold f lotteryBit eventBit
        split <;> simp
      change z q = ∫ w, ‖f (q, w)‖ ∂P
      simp only [hn]
      exact (hz.bit_mass h hb hq (hU q)).2.symm
  change Integrable (fun w => ∫ q, f (q, w) ∂ρ) P ∧
    (∫ w, (∫ q, f (q, w) ∂ρ) ∂P) = ∫ q, z q ∂ρ
  have hn (a : ℝ × (Ω × ℝ)) : 0 ≤ f a := by
    unfold f lotteryBit eventBit
    split <;> simp
  have hswap : Measurable (fun a : (Ω × ℝ) × ℝ => f (a.2, a.1)) :=
    hm.comp (measurable_snd.prodMk measurable_fst)
  have hrev := real_nonneg_sections (ρ := P) (ν := ρ)
    (f := fun a : (Ω × ℝ) × ℝ => f (a.2, a.1)) hf hn hswap
    (fun a => hn (a.2, a.1))
    (lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable)
  refine ⟨hrev.1, ?_⟩
  rw [← hrev.2, real_prod_integral hm hf hsec]
  apply integral_congr_ae
  exact hev.mono (fun q hq => (hz.bit_mass h hb hq (hU q)).2)

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical

variable {B S : Type*} [DecidableEq B] [DecidableEq S]
variable {F : Family B S} {p : Allocation B S → ℕ}
variable {v : B → ℝ} {c₀ : S → ℝ} {i : B} {j : S}
variable {R : Plans B S}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {V : Ω → ℝ} {b z : ℝ → ℝ}

/-! The efficient edge test is jointly measurable in its two endpoint
reports, including all strict and weak tie conventions. -/

theorem edgeAt_measurable (F : Family B S) (p : Allocation B S → ℕ)
    (v : B → ℝ) (c₀ : S → ℝ) (i : B) (j : S)
    {X : Type*} [MeasurableSpace X] {x q : X → ℝ}
    (hx : Measurable x) (hq : Measurable q) :
    MeasurableSet {a | EdgeAt F p v c₀ i j (x a) (q a)} := by
  rcases efficient_edge_shape F p v c₀ i j with hn |
      ⟨k, K, D, L, _, hK, hD, hL, he⟩
  · have hem : {a | EdgeAt F p v c₀ i j (x a) (q a)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hn _ _ ha
    rw [hem]
    exact MeasurableSet.empty
  · have huK : UpperEvent K := fun _ _ hxy h => threshold_mono hK hxy h
    have huD : UpperEvent D := fun _ _ hxy h => upper_test_mono hD hxy h
    have huL : UpperEvent L := fun _ _ hxy h => upper_test_mono hL hxy h
    simp only [he]
    exact (huK.measurable (hx.sub hq)).inter
      ((huD.measurable hq.neg).inter (huL.measurable hx))

theorem edgeAt_upper (F : Family B S) (p : Allocation B S → ℕ)
    (v : B → ℝ) (c₀ : S → ℝ) (i : B) (j : S) (q : ℝ) :
    UpperEvent (fun x => EdgeAt F p v c₀ i j x q) := by
  intro x x' hxx' hx
  exact edge_at_buyer_mono hx hxx'

theorem feasibleRank_lotteryBit (hp : Function.Injective p)
    (hb : UpperInverse (valueTail μ V) b)
    (hz : FeasibleRank μ V (EdgeAt F p v c₀ i j) z)
    (hplan : planAt R v c₀ i j = hz.toPlan hb)
    (seeds : ℝ → B → S → ℝ) (hseed : ∀ u, seeds u i j = u)
    (w : Ω × ℝ) {q : ℝ} (hq : 0 ≤ q) :
    lotteryBit μ V b (EdgeAt F p v c₀ i j) z q w =
      eventBit ((i, j) ∈ trades F p R (seeds w.2)
        (Function.update v i (V w.1)) (Function.update c₀ j q)) := by
  rw [lotteryBit, max_eq_left hq,
    feasibleRank_trade_test (u := seeds w.2) hp hb hz hplan, hseed]

/-! The seller's realized rent on this edge is the integral of the same
lottery across higher reports, using the same seed throughout. -/

theorem feasibleRank_realized_rent (hp : Function.Injective p)
    (hb : UpperInverse (valueTail μ V) b)
    (hz : FeasibleRank μ V (EdgeAt F p v c₀ i j) z)
    (hplan : planAt R v c₀ i j = hz.toPlan hb)
    (seeds : ℝ → B → S → ℝ) (hseed : ∀ u, seeds u i j = u)
    (hc : 0 ≤ c₀ j) (w : Ω × ℝ) :
    (∫ q in Set.Ioi (c₀ j), lotteryBit μ V b (EdgeAt F p v c₀ i j) z q w) =
      onEdge (trades F p R (seeds w.2) (Function.update v i (V w.1)) c₀) i j
        ((critical (trades F p R (seeds w.2))).receipt
          (Function.update v i (V w.1)) c₀ j - c₀ j) := by
  let A := trades F p R (seeds w.2)
  let v' := Function.update v i (V w.1)
  let T := extraCosts A v' c₀ i j
  have hr := critical_edge_rent (F := F) (R := R) (u := seeds w.2)
    (v := v') hp hc i
  have hm : MeasurableSet T := hr.1
  have hsub : T ⊆ Set.Ioi (c₀ j) := fun _ hq => hq.1
  rw [← hr.2]
  change _ = ∫ _ in T, (1 : ℝ)
  calc
    _ = ∫ q in Set.Ioi (c₀ j), T.indicator (fun _ => (1 : ℝ)) q := by
      apply integral_congr_ae
      apply (ae_restrict_mem measurableSet_Ioi).mono
      intro q hq
      have hlt : c₀ j < q := hq
      change lotteryBit μ V b (EdgeAt F p v c₀ i j) z q w =
        T.indicator (fun _ => (1 : ℝ)) q
      rw [feasibleRank_lotteryBit hp hb hz hplan seeds hseed w
        (le_trans hc hlt.le)]
      change eventBit ((i, j) ∈ A v' (Function.update c₀ j q)) = _
      by_cases he : (i, j) ∈ A v' (Function.update c₀ j q)
      · rw [Set.indicator_of_mem (show q ∈ T from ⟨hlt, he⟩)]
        exact if_pos he
      · rw [Set.indicator_of_notMem (show q ∉ T from fun hh => he hh.2)]
        exact if_neg he
    _ = _ := by
      have hbound : T ⊆ Set.Ioc (c₀ j) (v' i) := by
        intro q hq
        have he : (i, j) ∈ trades F p R (seeds w.2) v' (Function.update c₀ j q) :=
          hq.2
        have hn := efficient_edge_nonneg
          (chosen_efficient F p v' (Function.update c₀ j q)) (mem_trades.mp he).1
        rw [Function.update_self] at hn
        exact ⟨hq.1, sub_nonneg.mp hn⟩
      letI : IsFiniteMeasure (volume.restrict T) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ]
        refine lt_of_le_of_lt (measure_mono hbound) ?_
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top
      have hres : (volume.restrict (Set.Ioi (c₀ j))).restrict T = volume.restrict T := by
        rw [Measure.restrict_restrict hm, Set.inter_eq_self_of_subset_left hsub]
      have hi : Integrable (fun _ : ℝ => (1 : ℝ))
          ((volume.restrict (Set.Ioi (c₀ j))).restrict T) := by
        rw [hres]
        exact integrable_const _
      rw [real_indicator_integral_restrict hm hi, hres]

theorem feasibleRank_expected_rent (hp : Function.Injective p)
    (h : ValueLaw μ V) (hb : UpperInverse (valueTail μ V) b)
    (hz : FeasibleRank μ V (EdgeAt F p v c₀ i j) z)
    (hplan : planAt R v c₀ i j = hz.toPlan hb)
    (seeds : ℝ → B → S → ℝ) (hseed : ∀ u, seeds u i j = u)
    (hc : 0 ≤ c₀ j) (hi : Integrable z (volume.restrict (Set.Ioi (c₀ j)))) :
    Integrable (fun w : Ω × ℝ =>
      onEdge (trades F p R (seeds w.2) (Function.update v i (V w.1)) c₀) i j
        ((critical (trades F p R (seeds w.2))).receipt
          (Function.update v i (V w.1)) c₀ j - c₀ j)) (μ.prod tieSeed) ∧
    (∫ w, onEdge (trades F p R (seeds w.2) (Function.update v i (V w.1)) c₀) i j
        ((critical (trades F p R (seeds w.2))).receipt
          (Function.update v i (V w.1)) c₀ j - c₀ j) ∂(μ.prod tieSeed)) =
      ∫ q in Set.Ioi (c₀ j), z q := by
  have he : MeasurableSet {a : ℝ × (Ω × ℝ) |
      EdgeAt F p v c₀ i j (V a.2.1) a.1} :=
    edgeAt_measurable F p v c₀ i j
      (h.measurable.comp (measurable_fst.comp measurable_snd)) measurable_fst
  have hav := hz.rent_average h hb (edgeAt_upper F p v c₀ i j) he hc hi
  simp only [feasibleRank_realized_rent hp hb hz hplan seeds hseed hc] at hav
  exact hav

/-! A draw-level expression for all four terms of the edge objective. -/

def lotteryDraw (μ : Measure Ω) (V : Ω → ℝ) (b : ℝ → ℝ)
    (E : ℝ → ℝ → Prop) (z : ℝ → ℝ) (t a c : ℝ) (w : Ω × ℝ) : ℝ :=
  (1 - t) * ((V w.1 - c) * lotteryBit μ V b E z c w) +
  t * ((b (z c) - c) * lotteryBit μ V b E z c w -
    (∫ q in Set.Ioi c, lotteryBit μ V b E z q w)) +
  (1 - t) * (1 - a) * c * eventBit (E (V w.1) 0) -
  (1 - t) * a * eventGain V E c w.1

theorem feasibleRank_edgeScore (hp : Function.Injective p)
    (h : ValueLaw μ V) (hb : UpperInverse (valueTail μ V) b)
    (hz : FeasibleRank μ V (EdgeAt F p v c₀ i j) z)
    (hplan : planAt R v c₀ i j = hz.toPlan hb)
    (seeds : ℝ → B → S → ℝ) (hseed : ∀ u, seeds u i j = u)
    (hc : 0 ≤ c₀ j) (t a : ℝ) (w : Ω × ℝ) :
    edgeScore F p (trades F p R (seeds w.2)) t a
      (Function.update v i (V w.1)) c₀ i j =
      lotteryDraw μ V b (EdgeAt F p v c₀ i j) z t a (c₀ j) w := by
  let A := trades F p R (seeds w.2)
  let v' := Function.update v i (V w.1)
  let E := EdgeAt F p v c₀ i j
  have hv : v' i = V w.1 := by simp [v']
  have hbit : lotteryBit μ V b E z (c₀ j) w = eventBit ((i, j) ∈ A v' c₀) := by
    have ht := feasibleRank_lotteryBit hp hb hz hplan seeds hseed w hc
    rw [report_self] at ht
    exact ht
  have hon (m : Allocation B S) (d : ℝ) :
      onEdge m i j d = d * eventBit ((i, j) ∈ m) := by
    by_cases he : (i, j) ∈ m <;> simp [onEdge, eventBit, he]
  have hcharge : onEdge (A v' c₀) i j ((critical A).charge v' c₀ i) =
      onEdge (A v' c₀) i j (b (z (c₀ j))) := by
    by_cases he : (i, j) ∈ A v' c₀
    · have heq : EdgeAt F p v' c₀ i j = EdgeAt F p v c₀ i j := by
        funext x q
        simp only [v', EdgeAt, report_overwrite]
      have hz' : FeasibleRank μ V (EdgeAt F p v' c₀ i j) z := by
        rw [heq]
        exact hz
      have hp' : planAt R v' c₀ i j = hz'.toPlan hb := by
        simp only [v', planAt, report_overwrite]
        exact hplan
      have hch : (critical A).charge v' c₀ i = b (z (c₀ j)) :=
        feasibleRank_buyer_charge (u := seeds w.2) hp h hb hz' hp' hc he
      rw [hch]
    · simp only [onEdge, if_neg he]
  have hr : (∫ q in Set.Ioi (c₀ j), lotteryBit μ V b E z q w) =
      onEdge (A v' c₀) i j ((critical A).receipt v' c₀ j - c₀ j) :=
    feasibleRank_realized_rent hp hb hz hplan seeds hseed hc w
  have hbal : edgeBalance (critical A) v' c₀ i j =
      (b (z (c₀ j)) - c₀ j) * lotteryBit μ V b E z (c₀ j) w -
        (∫ q in Set.Ioi (c₀ j), lotteryBit μ V b E z q w) := by
    change onEdge (A v' c₀) i j ((critical A).charge v' c₀ i) -
      onEdge (A v' c₀) i j ((critical A).receipt v' c₀ j) = _
    rw [hcharge, hr, hbit]
    simp only [hon]
    ring
  have hzero : (i, j) ∈ chosen F p v' (Function.update c₀ j 0) ↔ E (V w.1) 0 :=
    chosen_update_edge hp F v c₀ i j (V w.1) 0
  have hactual : (i, j) ∈ chosen F p v' c₀ ↔ E (V w.1) (c₀ j) := by
    have ht := chosen_update_edge hp F v c₀ i j (V w.1) (c₀ j)
    rw [report_self] at ht
    exact ht
  have heff : onEdge (chosen F p v' c₀) i j (V w.1 - c₀ j) =
      eventGain V E (c₀ j) w.1 := by
    simp only [onEdge, eventGain, hactual]
  change (1 - t) * onEdge (A v' c₀) i j (v' i - c₀ j) +
      t * edgeBalance (critical A) v' c₀ i j +
      (1 - t) * (1 - a) * onEdge (chosen F p v' (Function.update c₀ j 0)) i j (c₀ j) -
      (1 - t) * a * onEdge (chosen F p v' c₀) i j (v' i - c₀ j) =
    lotteryDraw μ V b E z t a (c₀ j) w
  rw [hv, hbal, heff, hon, hon, ← hbit, hzero, lotteryDraw]
  ring

theorem feasibleRank_draw_average (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b)
    (hz : FeasibleRank μ V (EdgeAt F p v c₀ i j) z)
    (hc : 0 ≤ c₀ j) (hi : Integrable z (volume.restrict (Set.Ioi (c₀ j))))
    (t a : ℝ) :
    Integrable (lotteryDraw μ V b (EdgeAt F p v c₀ i j) z t a (c₀ j))
      (μ.prod tieSeed) ∧
    (∫ w, lotteryDraw μ V b (EdgeAt F p v c₀ i j) z t a (c₀ j) w
      ∂(μ.prod tieSeed)) =
      lotteryScore μ V b (fun x => EdgeAt F p v c₀ i j x 0)
        (EdgeAt F p v c₀ i j) z t a (c₀ j) := by
  let E := EdgeAt F p v c₀ i j
  let d := c₀ j
  have hU (q : ℝ) : UpperEvent (fun x => E x q) := edgeAt_upper F p v c₀ i j q
  have hme : MeasurableSet {w : ℝ × (Ω × ℝ) | E (V w.2.1) w.1} :=
    edgeAt_measurable F p v c₀ i j
      (h.measurable.comp (measurable_fst.comp measurable_snd)) measurable_fst
  have hrent := hz.rent_average h hb hU hme hc hi
  have hm : Measurable (lotteryBit μ V b E z d) := by
    exact hz.lottery_measurable h hb (q := fun _ : Ω × ℝ => d) (w := id)
      measurable_const measurable_id
      ((hU d).measurable (h.measurable.comp measurable_fst))
  have hgi : Integrable (fun ω => V ω - d) μ :=
    h.integrable.sub (integrable_const d)
  have hg := lotteryBit_weight hc hm (g := fun ω => V ω - d)
    (h.measurable.sub measurable_const) hgi
  have hbpay := lotteryBit_weight hc hm (g := fun _ => b (z d) - d)
    measurable_const (integrable_const _)
  have hzero := (hU 0).measurable h.measurable
  have hzbit := eventBit_average μ (fun ω => E (V ω) 0) hzero
  have hzm : Measurable (fun ω => eventBit (E (V ω) 0)) := by
    unfold eventBit
    exact Measurable.ite hzero measurable_const measurable_const
  have hzlift := lift_buyer_seed hzm hzbit.1
  have hactual := (hU d).measurable h.measurable
  have hem : Measurable (eventGain V E d) := by
    unfold eventGain
    exact Measurable.ite hactual (h.measurable.sub measurable_const) measurable_const
  have hei : Integrable (eventGain V E d) μ := by
    have he : eventGain V E d = {ω | E (V ω) d}.indicator (fun ω => V ω - d) := by
      funext ω
      by_cases hw : E (V ω) d <;> simp [eventGain, hw]
    rw [he]
    exact real_indicator_integrable hactual hgi
  have helift := lift_buyer_seed hem hei
  have h₁ := hg.1.const_mul (1 - t)
  have h₂ := (hbpay.1.sub hrent.1).const_mul t
  have h₃ := hzlift.1.const_mul ((1 - t) * (1 - a) * d)
  have h₄ := helift.1.const_mul ((1 - t) * a)
  change Integrable (lotteryDraw μ V b E z t a d) (μ.prod tieSeed) ∧
    (∫ w, lotteryDraw μ V b E z t a d w ∂(μ.prod tieSeed)) =
      lotteryScore μ V b (fun x => E x 0) E z t a d
  unfold lotteryDraw lotteryScore
  refine ⟨((h₁.add h₂).add h₃).sub h₄, ?_⟩
  have hsum := integral_sub ((h₁.add h₂).add h₃) h₄
  have hfirst := integral_add (h₁.add h₂) h₃
  have hsecond := integral_add h₁ h₂
  simp only [Pi.add_apply, Pi.sub_apply] at hsum hfirst hsecond
  rw [hfirst, hsecond, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sub hbpay.1 hrent.1,
    hg.2, hbpay.2, hrent.2, hzlift.2, hzbit.2, helift.2] at hsum
  exact hsum

theorem feasibleRank_edge_average (hp : Function.Injective p)
    (h : ValueLaw μ V) (hb : UpperInverse (valueTail μ V) b)
    (hz : FeasibleRank μ V (EdgeAt F p v c₀ i j) z)
    (hplan : planAt R v c₀ i j = hz.toPlan hb)
    (seeds : ℝ → B → S → ℝ) (hseed : ∀ u, seeds u i j = u)
    (hc : 0 ≤ c₀ j) (hi : Integrable z (volume.restrict (Set.Ioi (c₀ j))))
    (t a : ℝ) :
    Integrable (fun w : Ω × ℝ => edgeScore F p (trades F p R (seeds w.2)) t a
      (Function.update v i (V w.1)) c₀ i j) (μ.prod tieSeed) ∧
    (∫ w, edgeScore F p (trades F p R (seeds w.2)) t a
      (Function.update v i (V w.1)) c₀ i j ∂(μ.prod tieSeed)) =
      lotteryScore μ V b (fun x => EdgeAt F p v c₀ i j x 0)
        (EdgeAt F p v c₀ i j) z t a (c₀ j) := by
  have he : (fun w : Ω × ℝ => edgeScore F p (trades F p R (seeds w.2)) t a
      (Function.update v i (V w.1)) c₀ i j) =
      lotteryDraw μ V b (EdgeAt F p v c₀ i j) z t a (c₀ j) := by
    funext w
    exact feasibleRank_edgeScore hp h hb hz hplan seeds hseed hc t a w
  rw [he]
  exact feasibleRank_draw_average h hb hz hc hi t a

/-! The outstanding bilateral construction is isolated as a cost rule.
Its constraints are required at every nonnegative cost. -/

structure CostRule (y : ℝ → ℝ) : Prop where
  bounds : ∀ q, 0 ≤ q → 0 ≤ y q ∧ y q ≤ 1
  decreasing : ∀ q r, 0 ≤ q → q ≤ r → y r ≤ y q
  integrable : ∀ q, 0 ≤ q → Integrable y (volume.restrict (Set.Ioi q))

def HasCostRule (μ : Measure Ω) (V : Ω → ℝ) (b : ℝ → ℝ) (t a : ℝ) : Prop :=
  ∃ y, CostRule y ∧ ∀ q, 0 ≤ q → 0 ≤ buyerSlack μ V b y t a q

theorem zero_cost_rule : CostRule (fun _ => 0) := by
  constructor
  · exact fun _ _ => ⟨le_rfl, zero_le_one⟩
  · exact fun _ _ _ _ => le_rfl
  · intro q _
    simp

/-- At fixed other reports, one plan works simultaneously for every seller
report. The conditional hypothesis is vacuous for a null zero-cost event. -/
theorem edge_plan_from_cost_rule (F : Family B S) (p : Allocation B S → ℕ)
    (hp : Function.Injective p) (v : B → ℝ) (c₀ : S → ℝ) (i : B) (j : S)
    (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b) {t a : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hbase : 0 < μ.real {ω | EdgeAt F p v c₀ i j (V ω) 0} →
      HasCostRule (givenEvent μ {ω | EdgeAt F p v c₀ i j (V ω) 0}) V
        (fun r => b (r * μ.real {ω | EdgeAt F p v c₀ i j (V ω) 0})) t a) :
    ∃ r : RankPlan, ∀ R : Plans B S, planAt R v c₀ i j = r →
      ∀ seeds : ℝ → B → S → ℝ, (∀ u, seeds u i j = u) →
      ∀ q : ℝ, 0 ≤ q →
        Integrable (fun w : Ω × ℝ => edgeScore F p (trades F p R (seeds w.2)) t a
          (Function.update v i (V w.1)) (Function.update c₀ j q) i j)
          (μ.prod tieSeed) ∧
        0 ≤ ∫ w, edgeScore F p (trades F p R (seeds w.2)) t a
          (Function.update v i (V w.1)) (Function.update c₀ j q) i j
          ∂(μ.prod tieSeed) := by
  let E := EdgeAt F p v c₀ i j
  let U := fun x => E x 0
  let A := {ω | U (V ω)}
  let ν := givenEvent μ A
  let b' := fun r => b (r * μ.real A)
  have hU : UpperEvent U := zero_cost_upper_event F p v c₀ i j
  obtain ⟨k, K, D, hk, hK, hD, hshape⟩ := zero_cost_factorization F p v c₀ i j
  obtain ⟨y, hy, hsl⟩ : ∃ y, CostRule y ∧
      (0 < μ.real A → ∀ q, 0 ≤ q → 0 ≤ buyerSlack ν V b' y t a q) := by
    by_cases hm : 0 < μ.real A
    · obtain ⟨y, hy, hs⟩ := hbase hm
      exact ⟨y, hy, fun _ => hs⟩
    · exact ⟨fun _ => 0, zero_cost_rule, fun hp' => (hm hp').elim⟩
  let z := scaledClip μ V U K D y
  have hz : FeasibleRank μ V E z :=
    h.scaledClip_feasible hb hU hK hD hshape
      (fun q hq => (hy.bounds q hq).1) hy.decreasing
  refine ⟨hz.toPlan hb, ?_⟩
  intro R hR seeds hseed q hq
  have hscore := h.scaledClip_score hM hb hU hK hD hk hshape
    ht ht' ha ha' hq hy.bounds hy.decreasing (hy.integrable q hq)
    (fun hm => hsl hm q hq)
  have he : EdgeAt F p v (Function.update c₀ j q) i j = E := by
    funext x d
    simp only [E, EdgeAt, report_overwrite]
  have hz' : FeasibleRank μ V (EdgeAt F p v (Function.update c₀ j q) i j) z := by
    rw [he]
    exact hz
  have hR' : planAt R v (Function.update c₀ j q) i j = hz'.toPlan hb := by
    simp only [planAt, report_overwrite]
    exact hR
  have hq' : 0 ≤ (Function.update c₀ j q) j := by
    rw [Function.update_self]
    exact hq
  have hi' : Integrable z (volume.restrict (Set.Ioi ((Function.update c₀ j q) j))) := by
    rw [Function.update_self]
    exact hscore.1
  have hav := feasibleRank_edge_average hp h hb hz' hR' seeds hseed hq' hi' t a
  refine ⟨hav.1, ?_⟩
  rw [hav.2, Function.update_self, he]
  exact hscore.2

end

end FE142






namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators

/-! Seller imitation inequalities on the whole report domain give an
integrable allocation tail. The rent bound is valid for unbounded costs. -/

theorem allocation_tail_of_rents {y L : ℝ → ℝ}
    (hy : ∀ q, 0 ≤ q → 0 ≤ y q ∧ y q ≤ 1)
    (ha : ∀ x q, 0 ≤ x → x ≤ q → y q ≤ y x)
    (hn : ∀ q, 0 ≤ q → 0 ≤ L q)
    (hs : ∀ x q, 0 ≤ x → x ≤ q → (q - x) * y q ≤ L x - L q)
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable y (volume.restrict (Set.Ioi c)) ∧
    (∫ q in Set.Ioi c, y q) ≤ L c := by
  let f : ℝ → ℝ := fun q => y (max q 0)
  have hfa : Antitone f := by
    intro x q hxq
    exact ha _ _ (le_max_right _ _) (max_le_max hxq le_rfl)
  have hfm : Measurable f := hfa.measurable
  have hf (q : ℝ) : 0 ≤ f q := (hy _ (le_max_right q 0)).1
  have hf₁ (q : ℝ) : f q ≤ 1 := (hy _ (le_max_right q 0)).2
  have he (q : ℝ) (hq : 0 ≤ q) : f q = y q := by
    simp only [f, max_eq_left hq]
  have hnorm (q : ℝ) : ‖f q‖ₑ = ENNReal.ofReal (f q) := by
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (hf q)]
  have hlocal (x q : ℝ) : Integrable f (volume.restrict (Set.Ioc x q)) := by
    letI : IsFiniteMeasure (volume.restrict (Set.Ioc x q)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    refine Integrable.mono' (integrable_const (1 : ℝ))
      hfm.aestronglyMeasurable (Eventually.of_forall ?_)
    intro r
    change ‖f r‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hf r)]
    exact hf₁ r
  have hbound (d : ℝ) (hd : 0 < d) :
      (∫⁻ q in Set.Ioi c, ENNReal.ofReal (f q)) ≤ ENNReal.ofReal (L c + d) := by
    let A : ℕ → Set ℝ := fun n => Set.Ioc c (c + (n : ℝ) * d)
    let g : ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (f q)
    let F : ℕ → ℝ → ℝ≥0∞ := fun n => (A n).indicator g
    have hm (n : ℕ) : Measurable (F n) :=
      hfm.ennreal_ofReal.indicator measurableSet_Ioc
    have hmono : Monotone F := by
      intro n m hnm q
      by_cases hq : q ∈ A n
      · have hq' : q ∈ A m := by
          exact ⟨hq.1, le_trans hq.2 (add_le_add_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) hd.le) _)⟩
        simp only [F, Set.indicator_of_mem hq, Set.indicator_of_mem hq', le_refl]
      · rw [show F n q = 0 from Set.indicator_of_notMem hq g]
        exact bot_le
    have heq : (Set.Ioi c).indicator g = fun q => ⨆ n, F n q := by
      funext q
      by_cases hq : q ∈ Set.Ioi c
      · rw [Set.indicator_of_mem hq]
        apply le_antisymm
        · obtain ⟨n, hn⟩ := exists_nat_gt ((q - c) / d)
          have hmem : q ∈ A n := by
            exact ⟨hq, by linarith [(div_lt_iff₀ hd).mp hn]⟩
          exact le_iSup_of_le n (le_of_eq (Set.indicator_of_mem hmem g).symm)
        · refine iSup_le fun n => ?_
          by_cases hn : q ∈ A n
          · exact le_of_eq (Set.indicator_of_mem hn g)
          · rw [show F n q = 0 from Set.indicator_of_notMem hn g]
            exact bot_le
      · rw [Set.indicator_of_notMem hq]
        apply le_antisymm bot_le
        refine iSup_le fun n => ?_
        have hn : q ∉ A n := fun h => hq h.1
        exact le_of_eq (Set.indicator_of_notMem hn g)
    change (∫⁻ q in Set.Ioi c, g q) ≤ _
    rw [← lintegral_indicator measurableSet_Ioi, heq, lintegral_iSup hm hmono]
    refine iSup_le fun n => ?_
    change (∫⁻ q, (A n).indicator g q) ≤ _
    rw [lintegral_indicator (show MeasurableSet (A n) from measurableSet_Ioc)]
    have hi : Integrable f (volume.restrict (A n)) := hlocal _ _
    have hfin : (∫⁻ q in A n, g q) < ⊤ := by
      have h' : (∫⁻ q in A n, ‖f q‖ₑ) < ⊤ := hi.hasFiniteIntegral
      simp only [hnorm] at h'
      exact h'
    have hreal : (∫ q in A n, f q) = (∫⁻ q in A n, g q).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf)
        hi.aestronglyMeasurable
    rw [← ENNReal.ofReal_toReal hfin.ne, ← hreal]
    apply ENNReal.ofReal_le_ofReal
    exact rent_mesh_of_steps hy ha hn hs hc
      (fun q hq => (he q (le_trans hc hq)).le)
      (fun x q _ => hlocal x q) hd.le n
  have hfin : (∫⁻ q in Set.Ioi c, ENNReal.ofReal (f q)) < ⊤ :=
    lt_of_le_of_lt (hbound 1 zero_lt_one) ENNReal.ofReal_lt_top
  have hi : Integrable f (volume.restrict (Set.Ioi c)) := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    change (∫⁻ q in Set.Ioi c, ‖f q‖ₑ) < ⊤
    simp only [hnorm]
    exact hfin
  have heq : f =ᵐ[volume.restrict (Set.Ioi c)] y := by
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro q hq
    exact he q (le_trans hc (le_of_lt hq))
  refine ⟨hi.congr heq, ?_⟩
  rw [← integral_congr_ae heq]
  have hle (d : ℝ) (hd : 0 < d) : (∫ q in Set.Ioi c, f q) ≤ L c + d := by
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound d hd)
    rw [ENNReal.toReal_ofReal (add_nonneg (hn c hc) hd.le)] at h'
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf)
      hi.aestronglyMeasurable]
    exact h'
  by_contra hbad
  let d := ((∫ q in Set.Ioi c, f q) - L c) / 2
  have hd : 0 < d := by unfold d; linarith
  have h' := hle d hd
  unfold d at h'
  linarith

end

noncomputable section

open Filter Topology
open scoped Classical BigOperators

/-! Finite separation of simultaneous slack constraints. The test uses
strictly positive probability vectors and permits approximation of a
supremum. The separating weights come from squared violations. -/

variable {ι X : Type*} [TopologicalSpace X]

def PositiveWeightTest (s : Finset ι) (K : Set X) (f : ι → X → ℝ) : Prop :=
  ∀ π : ι → ℝ, (∀ i ∈ s, 0 < π i) → (∑ i ∈ s, π i) = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ x ∈ K, -ε ≤ ∑ i ∈ s, π i * f i x

theorem continuous_grid_sum (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem PositiveWeightTest.nonnegative_weights {s : Finset ι} {K : Set X}
    {f : ι → X → ℝ} (htest : PositiveWeightTest s K f)
    (hs : s.Nonempty) (hk : IsCompact K) (hne : K.Nonempty)
    (hf : ∀ i, Continuous (f i)) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ K, -ε ≤ ∑ i ∈ s, w i * f i y := by
  obtain ⟨x, _, hmax⟩ := hk.exists_isMaxOn hne
    (continuous_grid_sum s f hf).continuousOn
  let B := ∑ i ∈ s, f i x
  let d := (ε / 2) / (|B| + 1)
  have hden : 0 < |B| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hd : 0 < d := div_pos (half_pos hε) hden
  have hid : d * (|B| + 1) = ε / 2 := div_mul_cancel₀ _ hden.ne'
  let N := ∑ i ∈ s, (w i + d)
  have hN : 0 < N := Finset.sum_pos
    (fun i hi => add_pos_of_nonneg_of_pos (hw i hi) hd) hs
  have hsum : (∑ i ∈ s, (w i + d) / N) = 1 := by
    rw [← Finset.sum_div]
    exact div_self hN.ne'
  obtain ⟨y, hy, hpay⟩ := htest (fun i => (w i + d) / N)
    (fun i hi => div_pos (add_pos_of_nonneg_of_pos (hw i hi) hd) hN)
    hsum ((ε / 2) / N) (div_pos (half_pos hε) hN)
  have htot : -(ε / 2) ≤ ∑ i ∈ s, (w i + d) * f i y := by
    have h' := mul_le_mul_of_nonneg_right hpay hN.le
    rw [neg_mul, div_mul_cancel₀ _ hN.ne', Finset.sum_mul] at h'
    refine le_trans h' (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_right_comm, div_mul_cancel₀ _ hN.ne']
  have hB : (∑ i ∈ s, f i y) ≤ B := hmax hy
  have herr : d * (∑ i ∈ s, f i y) ≤ ε / 2 := by
    rw [← hid]
    apply mul_le_mul_of_nonneg_left _ hd.le
    exact le_trans hB (le_trans (le_abs_self B) (le_add_of_nonneg_right zero_le_one))
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at htot
  exact ⟨y, hy, by linarith only [htot, herr]⟩

def shortfall (x : ℝ) : ℝ := max (-x) 0

theorem shortfall_nonneg (x : ℝ) : 0 ≤ shortfall x := le_max_right _ _

theorem shortfall_product (x : ℝ) :
    shortfall x * x = -(shortfall x * shortfall x) := by
  unfold shortfall
  rcases le_total 0 (-x) with h | h
  · rw [max_eq_left h]
    ring
  · rw [max_eq_right h]
    ring

theorem shortfall_segment {x y z d : ℝ} (hz : (1 - d) * x + d * y ≤ z) :
    shortfall z * shortfall z ≤ shortfall x * shortfall x -
      2 * d * (shortfall x * (y - x)) + d * d * ((y - x) * (y - x)) := by
  have hx : -x ≤ shortfall x := le_max_left _ _
  have h : shortfall z * shortfall z ≤
      (shortfall x - d * (y - x)) * (shortfall x - d * (y - x)) := by
    rcases le_total 0 (-z) with h₀ | h₀
    · have he : shortfall z = -z := max_eq_left h₀
      rw [he]
      exact mul_self_le_mul_self h₀ (by linarith)
    · have he : shortfall z = 0 := max_eq_right h₀
      rw [he, zero_mul]
      exact mul_self_nonneg _
  linear_combination h

theorem finite_slack_separation (s : Finset ι) (K : Set X) (f : ι → X → ℝ)
    (hk : IsCompact K) (hne : K.Nonempty) (hf : ∀ i, Continuous (f i))
    (hmix : ∀ x ∈ K, ∀ y ∈ K, ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
      ∃ z ∈ K, ∀ i ∈ s, (1 - d) * f i x + d * f i y ≤ f i z)
    (htest : PositiveWeightTest s K f) :
    ∃ x ∈ K, ∀ i ∈ s, 0 ≤ f i x := by
  let loss : X → ℝ := fun x => ∑ i ∈ s, shortfall (f i x) * shortfall (f i x)
  have hcont : Continuous loss := by
    apply continuous_grid_sum s (fun i x => shortfall (f i x) * shortfall (f i x))
    intro i
    have h : Continuous (fun x => shortfall (f i x)) :=
      (hf i).neg.max continuous_const
    exact h.mul h
  obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn hne hcont.continuousOn
  refine ⟨x, hx, ?_⟩
  intro j hj
  by_contra hbad
  let w := fun i => shortfall (f i x)
  let A := loss x
  have hw (i : ι) : 0 ≤ w i := shortfall_nonneg _
  have hwj : 0 < w j := lt_of_lt_of_le (neg_pos.mpr (lt_of_not_ge hbad))
    (le_max_left _ _)
  have hA : 0 < A := by
    change 0 < ∑ i ∈ s, w i * w i
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, hj, mul_pos hwj hwj⟩
  obtain ⟨y, hy, hyw⟩ := htest.nonnegative_weights ⟨j, hj⟩ hk hne hf w
    (fun i _ => hw i) (half_pos hA)
  let C := ∑ i ∈ s, w i * (f i y - f i x)
  have hCeq : C = (∑ i ∈ s, w i * f i y) + A := by
    change (∑ i ∈ s, w i * (f i y - f i x)) =
      (∑ i ∈ s, w i * f i y) + ∑ i ∈ s, w i * w i
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hid : w i * f i x = -(w i * w i) := shortfall_product _
    rw [mul_sub, hid]
    ring
  have hC : 0 < C := by linarith only [hCeq, hyw, hA]
  let B := ∑ i ∈ s, (f i y - f i x) * (f i y - f i x)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  let d := C / (B + C)
  have hden := add_pos_of_nonneg_of_pos hB hC
  have hd : 0 < d := div_pos hC hden
  have hd₁ : d ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hid : d * (B + C) = C := div_mul_cancel₀ _ hden.ne'
  have hdB : d * B ≤ C := by linarith [mul_pos hd hC]
  obtain ⟨z, hz, hseg⟩ := hmix x hx y hy d hd.le hd₁
  have htotal : loss z ≤ A - 2 * d * C + d * d * B := by
    calc
      _ ≤ ∑ i ∈ s, (w i * w i - 2 * d * (w i * (f i y - f i x)) +
          d * d * ((f i y - f i x) * (f i y - f i x))) := by
        exact Finset.sum_le_sum (fun i hi => shortfall_segment (hseg i hi))
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
  have hmin' : A ≤ loss z := hmin hz
  have hsmall := mul_le_mul_of_nonneg_left hdB hd.le
  have hpos := mul_pos hd hC
  linarith only [htotal, hmin', hsmall, hpos]

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators

/-! A seller menu records allocation and an upper allowance for seller
rent. On finite grids the one-sided imitation constraints telescope to
all right sums. They also form closed constraints on a product space. -/

abbrev SellerMenu := ℝ → ℝ × ℝ

def menuBox (M : ℝ) : Set SellerMenu :=
  Set.univ.pi (fun _ : ℝ => Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) M)

def MenuIC (G : Finset ℝ) (m : SellerMenu) : Prop :=
  ∀ x ∈ G, ∀ q ∈ G, x ≤ q →
    (m q).1 ≤ (m x).1 ∧ (m q).2 + (q - x) * (m q).1 ≤ (m x).2

def menuDomain (G : Finset ℝ) (M : ℝ) : Set SellerMenu :=
  menuBox M ∩ {m | MenuIC G m}

def menuScore (W R D : ℝ → ℝ) (t a q : ℝ) (m : SellerMenu) : ℝ :=
  pointSlack W R t a q (max 0 (min (m q).1 1)) (m q).2 (D q)

def MenuOK (W R D : ℝ → ℝ) (t a : ℝ) (G : Finset ℝ) (m : SellerMenu) : Prop :=
  MenuIC G m ∧ ∀ q ∈ G, 0 ≤ menuScore W R D t a q m

def FiniteMenuTest (W R D : ℝ → ℝ) (t a : ℝ) : Prop :=
  ∀ G : Finset ℝ, (∀ q ∈ G, 0 ≤ q) → ∃ M : ℝ, 0 ≤ M ∧
    PositiveWeightTest G (menuDomain G M) (menuScore W R D t a)

def sellerSolutions (W R D : ℝ → ℝ) (t a M : ℝ) : Set SellerMenu :=
  menuBox M ∩ {m | ∀ G : Finset ℝ, (∀ q ∈ G, 0 ≤ q) → MenuOK W R D t a G m}

theorem menuBox_at {m : SellerMenu} {M : ℝ} (hm : m ∈ menuBox M) (q : ℝ) :
    (0 ≤ (m q).1 ∧ (m q).1 ≤ 1) ∧ (0 ≤ (m q).2 ∧ (m q).2 ≤ M) :=
  hm q (Set.mem_univ q)

theorem menuBox_compact (M : ℝ) : IsCompact (menuBox M) := by
  unfold menuBox
  exact isCompact_univ_pi (fun _ => isCompact_Icc.prod isCompact_Icc)

theorem menuScore_eq {W R D : ℝ → ℝ} {t a q M : ℝ} {m : SellerMenu}
    (hm : m ∈ menuBox M) :
    menuScore W R D t a q m = pointSlack W R t a q (m q).1 (m q).2 (D q) := by
  have hx := (menuBox_at hm q).1
  rw [menuScore, min_eq_left hx.2, max_eq_right hx.1]

theorem continuous_menu_alloc (q : ℝ) : Continuous (fun m : SellerMenu => (m q).1) :=
  continuous_fst.comp (continuous_apply q)

theorem continuous_menu_rent (q : ℝ) : Continuous (fun m : SellerMenu => (m q).2) :=
  continuous_snd.comp (continuous_apply q)

theorem menuScore_continuous {W R : ℝ → ℝ}
    (hW : ContinuousOn W (Set.Icc 0 1)) (hR : ContinuousOn R (Set.Icc 0 1))
    (D : ℝ → ℝ) (t a q : ℝ) : Continuous (menuScore W R D t a q) := by
  let u : SellerMenu → ℝ := fun m => max 0 (min (m q).1 1)
  have hu : Continuous u := continuous_const.max
    ((continuous_menu_alloc q).min continuous_const)
  have hmem (m : SellerMenu) : u m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hw : Continuous (fun m => W (u m)) := hW.comp_continuous hu hmem
  have hr : Continuous (fun m => R (u m)) := hR.comp_continuous hu hmem
  unfold menuScore pointSlack
  exact ((((hw.sub (continuous_const.mul hu)).sub
    (continuous_const.mul (hw.sub hr))).sub
    (continuous_const.mul (continuous_menu_rent q))).add continuous_const).sub
    continuous_const

theorem closed_forall_param {X : Type*} [TopologicalSpace X] {I : Sort*}
    {P : X → I → Prop} (h : ∀ i, IsClosed {x | P x i}) :
    IsClosed {x | ∀ i, P x i} := by
  have he : {x | ∀ i, P x i} = ⋂ i, {x | P x i} := by
    ext x
    simp
  rw [he]
  exact isClosed_iInter h

theorem menuIC_closed (G : Finset ℝ) : IsClosed {m | MenuIC G m} := by
  unfold MenuIC
  apply closed_forall_param
  intro x
  apply closed_forall_param
  intro _
  apply closed_forall_param
  intro q
  apply closed_forall_param
  intro _
  apply closed_forall_param
  intro _
  exact (isClosed_le (continuous_menu_alloc q) (continuous_menu_alloc x)).inter
    (isClosed_le ((continuous_menu_rent q).add
      (continuous_const.mul (continuous_menu_alloc q))) (continuous_menu_rent x))

theorem menuDomain_compact (G : Finset ℝ) (M : ℝ) : IsCompact (menuDomain G M) :=
  (menuBox_compact M).inter_right (menuIC_closed G)

theorem menuDomain_nonempty (G : Finset ℝ) {M : ℝ} (hM : 0 ≤ M) :
    (menuDomain G M).Nonempty := by
  refine ⟨fun _ => (0, 0), ?_, ?_⟩
  · intro q _
    exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hM⟩⟩
  · intro x _ q _ _
    exact ⟨le_rfl, by simp⟩

theorem menuOK_closed {W R : ℝ → ℝ}
    (hW : ContinuousOn W (Set.Icc 0 1)) (hR : ContinuousOn R (Set.Icc 0 1))
    (D : ℝ → ℝ) (t a : ℝ) (G : Finset ℝ) :
    IsClosed {m | MenuOK W R D t a G m} := by
  have hc : IsClosed {m | ∀ q ∈ G, 0 ≤ menuScore W R D t a q m} := by
    apply closed_forall_param
    intro q
    apply closed_forall_param
    intro _
    exact isClosed_le continuous_const (menuScore_continuous hW hR D t a q)
  exact (menuIC_closed G).inter hc

theorem sellerSolutions_compact {W R : ℝ → ℝ}
    (hW : ContinuousOn W (Set.Icc 0 1)) (hR : ContinuousOn R (Set.Icc 0 1))
    (D : ℝ → ℝ) (t a M : ℝ) : IsCompact (sellerSolutions W R D t a M) := by
  unfold sellerSolutions
  apply (menuBox_compact M).inter_right
  apply closed_forall_param
  intro G
  apply closed_forall_param
  intro _
  exact menuOK_closed hW hR D t a G

def blendMenu (m n : SellerMenu) (d : ℝ) : SellerMenu := fun q =>
  ((1 - d) * (m q).1 + d * (n q).1, (1 - d) * (m q).2 + d * (n q).2)

theorem blend_interval {x y d M : ℝ} (hx : 0 ≤ x ∧ x ≤ M)
    (hy : 0 ≤ y ∧ y ≤ M) (hd : 0 ≤ d) (hd₁ : d ≤ 1) :
    0 ≤ (1 - d) * x + d * y ∧ (1 - d) * x + d * y ≤ M := by
  have h₀ := sub_nonneg.mpr hd₁
  refine ⟨add_nonneg (mul_nonneg h₀ hx.1) (mul_nonneg hd hy.1), ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hx.2 h₀
  have h₂ := mul_le_mul_of_nonneg_left hy.2 hd
  linear_combination h₁ + h₂

theorem blendMenu_domain {G : Finset ℝ} {M d : ℝ} {m n : SellerMenu}
    (hm : m ∈ menuDomain G M) (hn : n ∈ menuDomain G M)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) : blendMenu m n d ∈ menuDomain G M := by
  constructor
  · intro q _
    have h₁ := menuBox_at hm.1 q
    have h₂ := menuBox_at hn.1 q
    exact ⟨blend_interval h₁.1 h₂.1 hd hd₁, blend_interval h₁.2 h₂.2 hd hd₁⟩
  · intro x hx q hq hxq
    have h₁ := hm.2 x hx q hq hxq
    have h₂ := hn.2 x hx q hq hxq
    have h₀ := sub_nonneg.mpr hd₁
    refine ⟨add_le_add (mul_le_mul_of_nonneg_left h₁.1 h₀)
      (mul_le_mul_of_nonneg_left h₂.1 hd), ?_⟩
    have ha := mul_le_mul_of_nonneg_left h₁.2 h₀
    have hb := mul_le_mul_of_nonneg_left h₂.2 hd
    simp only [blendMenu]
    linear_combination ha + hb

theorem blendMenu_score {W R D : ℝ → ℝ} {G : Finset ℝ}
    {t a M d : ℝ} {m n : SellerMenu}
    (hW : ConcaveOn ℝ (Set.Icc 0 1) W) (hR : ConcaveOn ℝ (Set.Icc 0 1) R)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hm : m ∈ menuDomain G M) (hn : n ∈ menuDomain G M)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (q : ℝ) :
    (1 - d) * menuScore W R D t a q m + d * menuScore W R D t a q n ≤
      menuScore W R D t a q (blendMenu m n d) := by
  have hz := blendMenu_domain hm hn hd hd₁
  have hx : (m q).1 ∈ Set.Icc (0 : ℝ) 1 := (menuBox_at hm.1 q).1
  have hy : (n q).1 ∈ Set.Icc (0 : ℝ) 1 := (menuBox_at hn.1 q).1
  have h₀ := sub_nonneg.mpr hd₁
  have hw := hW.2 hx hy h₀ hd (by ring)
  have hr := hR.2 hx hy h₀ hd (by ring)
  simp only [smul_eq_mul] at hw hr
  have h₁ := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht₁)
  have h₂ := mul_le_mul_of_nonneg_left hr ht
  rw [menuScore_eq hm.1, menuScore_eq hn.1, menuScore_eq hz.1]
  simp only [pointSlack, blendMenu]
  linear_combination h₁ + h₂

/-- Finite simultaneous feasibility follows from distributions with every
listed seller cost assigned strictly positive probability. -/
theorem FiniteMenuTest.simultaneous {W R D : ℝ → ℝ} {t a : ℝ}
    (htest : FiniteMenuTest W R D t a)
    (hW : ContinuousOn W (Set.Icc 0 1)) (hR : ContinuousOn R (Set.Icc 0 1))
    (hw : ConcaveOn ℝ (Set.Icc 0 1) W) (hr : ConcaveOn ℝ (Set.Icc 0 1) R)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (G : Finset ℝ) (hG : ∀ q ∈ G, 0 ≤ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ m ∈ menuBox M, MenuOK W R D t a G m := by
  obtain ⟨M, hM, hweight⟩ := htest G hG
  have hmix : ∀ x ∈ menuDomain G M, ∀ y ∈ menuDomain G M,
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 → ∃ z ∈ menuDomain G M,
        ∀ q ∈ G, (1 - d) * menuScore W R D t a q x +
          d * menuScore W R D t a q y ≤ menuScore W R D t a q z := by
    intro x hx y hy d hd hd₁
    exact ⟨blendMenu x y d, blendMenu_domain hx hy hd hd₁,
      fun q _ => blendMenu_score hw hr ht ht₁ hx hy hd hd₁ q⟩
  obtain ⟨m, hm, hsl⟩ := finite_slack_separation G (menuDomain G M)
    (menuScore W R D t a) (menuDomain_compact G M) (menuDomain_nonempty G hM)
    (menuScore_continuous hW hR D t a) hmix hweight
  exact ⟨M, hM, m, hm.1, hm.2, hsl⟩

/-! A compactness argument replaces the nested-grid limit. The finite
intersection proof uses the union of all cost lists in a finite subcover. -/

theorem compact_grid_solution {X : Type*} [TopologicalSpace X]
    (K : Set X) (P : Finset ℝ → X → Prop) (hk : IsCompact K)
    (hclosed : ∀ G, IsClosed {x | P G x})
    (hsub : ∀ G H, G ⊆ H → ∀ x, P H x → P G x)
    (hsolve : ∀ G, (∀ q ∈ G, 0 ≤ q) → ∃ x ∈ K, P G x) :
    ∃ x ∈ K, ∀ G, (∀ q ∈ G, 0 ≤ q) → P G x := by
  by_contra hn
  let O : Finset ℝ → Set X := fun G => {x | (∀ q ∈ G, 0 ≤ q) → P G x}ᶜ
  have hopen (G : Finset ℝ) : IsOpen (O G) := by
    have hc : IsClosed {x | (∀ q ∈ G, 0 ≤ q) → P G x} :=
      closed_forall_param (I := ∀ q ∈ G, 0 ≤ q)
        (P := fun x _ => P G x) (fun _ => hclosed G)
    exact hc.isOpen_compl
  have hcover : K ⊆ ⋃ G, O G := by
    intro x hx
    by_contra hnot
    apply hn
    refine ⟨x, hx, ?_⟩
    intro G hG
    by_contra hbad
    apply hnot
    exact Set.mem_iUnion.mpr ⟨G, fun h => hbad (h hG)⟩
  obtain ⟨S, hS⟩ := hk.elim_finite_subcover O hopen hcover
  let H := (S.biUnion (fun G => G)).filter (fun q => 0 ≤ q)
  have hH : ∀ q ∈ H, 0 ≤ q := fun _ hq => (Finset.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := hsolve H hH
  obtain ⟨G, hG⟩ := Set.mem_iUnion.mp (hS hx)
  obtain ⟨hGS, hno⟩ := Set.mem_iUnion.mp hG
  apply hno
  intro hpos
  apply hsub G H _ x hp
  intro q hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨G, hGS, hq⟩, hpos q hq⟩

theorem menuOK_subset {W R D : ℝ → ℝ} {t a : ℝ} {G H : Finset ℝ}
    {m : SellerMenu} (hsub : G ⊆ H) (h : MenuOK W R D t a H m) :
    MenuOK W R D t a G m := by
  refine ⟨?_, fun q hq => h.2 q (hsub hq)⟩
  intro x hx q hq hxq
  exact h.1 x (hsub hx) q (hsub hq) hxq

/-- The constraint at zero gives a common compact rent bound regardless
of the largest cost on the finite grid. -/
theorem FiniteMenuTest.solutions {W R D : ℝ → ℝ} {t a C : ℝ}
    (htest : FiniteMenuTest W R D t a)
    (hW : ContinuousOn W (Set.Icc 0 1)) (hR : ContinuousOn R (Set.Icc 0 1))
    (hw : ConcaveOn ℝ (Set.Icc 0 1) W) (hr : ConcaveOn ℝ (Set.Icc 0 1) R)
    (ht : 0 < t) (ht₁ : t ≤ 1) (ha : 0 ≤ a) (hC : 0 ≤ C) (hD : 0 ≤ D 0)
    (hbound : ∀ u, 0 ≤ u → u ≤ 1 → W u ≤ C ∧ R u ≤ C) :
    (sellerSolutions W R D t a (C / t)).Nonempty := by
  have hsolve (G : Finset ℝ) (hG : ∀ q ∈ G, 0 ≤ q) :
      ∃ n ∈ menuBox (C / t), MenuOK W R D t a G n := by
    let H := insert (0 : ℝ) G
    have hH : ∀ q ∈ H, 0 ≤ q := by
      intro q hq
      rcases Finset.mem_insert.mp hq with hq | hq
      · exact hq.ge
      · exact hG q hq
    have hzero : (0 : ℝ) ∈ H := Finset.mem_insert_self _ _
    have hsub : G ⊆ H := Finset.subset_insert _ _
    obtain ⟨M, _, m, hm, hok⟩ := htest.simultaneous hW hR hw hr ht.le ht₁ H hH
    have h0 := hok.2 0 hzero
    rw [menuScore_eq hm] at h0
    have hu := (menuBox_at hm 0).1
    have hb := hbound _ hu.1 hu.2
    have h₁ := mul_le_mul_of_nonneg_left hb.1 (sub_nonneg.mpr ht₁)
    have h₂ := mul_le_mul_of_nonneg_left hb.2 ht.le
    have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) ha) hD
    have hr0 : (m 0).2 ≤ C / t := by
      apply (le_div_iff₀ ht).mpr
      unfold pointSlack at h0
      linear_combination h0 + h₁ + h₂ + h₃
    let n : SellerMenu := fun q => if q ∈ G then m q else (0, 0)
    have he (q : ℝ) (hq : q ∈ G) : n q = m q := by simp only [n, if_pos hq]
    have hbox : n ∈ menuBox (C / t) := by
      intro q _
      by_cases hq : q ∈ G
      · rw [he q hq]
        have hbq := menuBox_at hm q
        have hle := (hok.1 0 hzero q (hsub hq) (hG q hq)).2
        have hp := mul_nonneg (sub_nonneg.mpr (hG q hq)) hbq.1.1
        exact ⟨hbq.1, hbq.2.1, by linarith only [hle, hp, hr0]⟩
      · have hn : n q = (0, 0) := by simp only [n, if_neg hq]
        rw [hn]
        exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, div_nonneg hC ht.le⟩⟩
    refine ⟨n, hbox, ?_, ?_⟩
    · intro x hx q hq hxq
      rw [he x hx, he q hq]
      exact hok.1 x (hsub hx) q (hsub hq) hxq
    · intro q hq
      have hsl := hok.2 q (hsub hq)
      rw [menuScore_eq hm] at hsl
      rw [menuScore_eq hbox, he q hq]
      exact hsl
  obtain ⟨m, hm, hok⟩ := compact_grid_solution (menuBox (C / t))
    (MenuOK W R D t a) (menuBox_compact _) (menuOK_closed hW hR D t a)
    (fun _ _ hsub _ h => menuOK_subset hsub h) hsolve
  exact ⟨m, hm, hok⟩

/-! Componentwise least feasible menus. Independent coordinate minima
remain feasible because every downstream rent and allocation enters the
imitation inequalities with a nonnegative coefficient. -/

theorem least_seller_solution {W R D : ℝ → ℝ} {t a M : ℝ}
    (hW : ContinuousOn W (Set.Icc 0 1)) (hR : ContinuousOn R (Set.Icc 0 1))
    (ht : 0 ≤ t) (hne : (sellerSolutions W R D t a M).Nonempty) :
    ∃ m ∈ sellerSolutions W R D t a M,
      ∀ n ∈ sellerSolutions W R D t a M, ∀ q,
        (m q).1 ≤ (n q).1 ∧ (m q).2 ≤ (n q).2 := by
  let K := sellerSolutions W R D t a M
  have hk : IsCompact K := sellerSolutions_compact hW hR D t a M
  have halloc (q : ℝ) : ∃ m ∈ K, ∀ n ∈ K, (m q).1 ≤ (n q).1 := by
    obtain ⟨m, hm, hmin⟩ := hk.exists_isMinOn hne (continuous_menu_alloc q).continuousOn
    exact ⟨m, hm, fun _ hn => hmin hn⟩
  have hrent (q : ℝ) : ∃ m ∈ K, ∀ n ∈ K, (m q).2 ≤ (n q).2 := by
    obtain ⟨m, hm, hmin⟩ := hk.exists_isMinOn hne (continuous_menu_rent q).continuousOn
    exact ⟨m, hm, fun _ hn => hmin hn⟩
  let u : ℝ → SellerMenu := fun q => Classical.choose (halloc q)
  let v : ℝ → SellerMenu := fun q => Classical.choose (hrent q)
  have hu (q : ℝ) : u q ∈ K ∧ ∀ n ∈ K, (u q q).1 ≤ (n q).1 :=
    Classical.choose_spec (halloc q)
  have hv (q : ℝ) : v q ∈ K ∧ ∀ n ∈ K, (v q q).2 ≤ (n q).2 :=
    Classical.choose_spec (hrent q)
  let m : SellerMenu := fun q => ((u q q).1, (v q q).2)
  have hleast (n : SellerMenu) (hn : n ∈ K) (q : ℝ) :
      (m q).1 ≤ (n q).1 ∧ (m q).2 ≤ (n q).2 :=
    ⟨(hu q).2 n hn, (hv q).2 n hn⟩
  have hbox : m ∈ menuBox M := by
    intro q _
    exact ⟨(menuBox_at (hu q).1.1 q).1, (menuBox_at (hv q).1.1 q).2⟩
  refine ⟨m, ⟨hbox, ?_⟩, hleast⟩
  intro G hG
  constructor
  · intro x hx q hq hxq
    have h₁ := ((hu x).1.2 G hG).1 x hx q hq hxq
    have h₂ := ((hv x).1.2 G hG).1 x hx q hq hxq
    have h₃ := hleast (v x) (hv x).1 q
    refine ⟨le_trans (hleast (u x) (hu x).1 q).1 h₁.1, ?_⟩
    exact le_trans (add_le_add h₃.2
      (mul_le_mul_of_nonneg_left h₃.1 (sub_nonneg.mpr hxq))) h₂.2
  · intro q hq
    have hsl := ((hu q).1.2 G hG).2 q hq
    rw [menuScore_eq (hu q).1.1] at hsl
    rw [menuScore_eq hbox]
    have hle := mul_le_mul_of_nonneg_left (hleast (u q) (hu q).1 q).2 ht
    have he : (m q).1 = (u q q).1 := rfl
    rw [he]
    unfold pointSlack at hsl ⊢
    linear_combination hsl + hle

/-! Return from the auxiliary rent variable to the actual counterfactual
rent integral used in the matching mechanism. -/

theorem solution_pair {W R D : ℝ → ℝ} {t a M : ℝ} {m : SellerMenu}
    (hm : m ∈ sellerSolutions W R D t a M) {x q : ℝ}
    (hx : 0 ≤ x) (hxq : x ≤ q) :
    (m q).1 ≤ (m x).1 ∧ (q - x) * (m q).1 ≤ (m x).2 - (m q).2 := by
  let G : Finset ℝ := {x, q}
  have hG : ∀ r ∈ G, 0 ≤ r := by
    intro r hr
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr
    · rw [hr]
      exact hx
    · rw [hr]
      exact le_trans hx hxq
  have h := (hm.2 G hG).1 x (by simp [G]) q (by simp [G]) hxq
  exact ⟨h.1, by linarith only [h.2]⟩

theorem solution_point {W R D : ℝ → ℝ} {t a M : ℝ} {m : SellerMenu}
    (hm : m ∈ sellerSolutions W R D t a M) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ pointSlack W R t a q (m q).1 (m q).2 (D q) := by
  have hG : ∀ r ∈ ({q} : Finset ℝ), 0 ≤ r := by
    intro r hr
    rw [Finset.mem_singleton.mp hr]
    exact hq
  have h := (hm.2 {q} hG).2 q (Finset.mem_singleton_self q)
  rwa [menuScore_eq hm.1] at h

theorem solution_cost_rule {W R D : ℝ → ℝ} {t a M : ℝ} {m : SellerMenu}
    (hm : m ∈ sellerSolutions W R D t a M) (ht : 0 ≤ t) :
    CostRule (fun q => (m q).1) ∧ ∀ c, 0 ≤ c →
      0 ≤ pointSlack W R t a c (m c).1 (∫ q in Set.Ioi c, (m q).1) (D c) := by
  let y := fun q => (m q).1
  let L := fun q => (m q).2
  have hy (q : ℝ) (_ : 0 ≤ q) : 0 ≤ y q ∧ y q ≤ 1 := (menuBox_at hm.1 q).1
  have hn (q : ℝ) (_ : 0 ≤ q) : 0 ≤ L q := (menuBox_at hm.1 q).2.1
  have ha (x q : ℝ) (hx : 0 ≤ x) (hxq : x ≤ q) : y q ≤ y x :=
    (solution_pair hm hx hxq).1
  have hs (x q : ℝ) (hx : 0 ≤ x) (hxq : x ≤ q) :
      (q - x) * y q ≤ L x - L q := (solution_pair hm hx hxq).2
  have htail (c : ℝ) (hc : 0 ≤ c) := allocation_tail_of_rents hy ha hn hs hc
  refine ⟨⟨hy, ha, fun q hq => (htail q hq).1⟩, ?_⟩
  intro c hc
  have hbase := solution_point hm hc
  have hle : t * (∫ q in Set.Ioi c, (m q).1) ≤ t * (m c).2 :=
    mul_le_mul_of_nonneg_left (htail c hc).2 ht
  unfold pointSlack at hbase ⊢
  linear_combination hbase + hle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Ω → ℝ} {b : ℝ → ℝ}

/-- Existence in a bounded menu box for a buyer with real-domain MHR. -/
theorem ValueLaw.menu_of_finite_tests (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b) {t a : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (ha : 0 ≤ a)
    (htest : FiniteMenuTest (rankWelfare μ V b) (rankRevenue b)
      (meanExcess μ V) t a) :
    ∃ M, (sellerSolutions (rankWelfare μ V b) (rankRevenue b)
      (meanExcess μ V) t a M).Nonempty := by
  have hW := h.rankWelfare_continuous hM hb
  have hR := h.rankRevenue_continuous hM hb
  have hw := h.rank_concave hb
  have hr := hM.revenue_concave hb
  have hbound (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
      rankWelfare μ V b u ≤ meanExcess μ V 0 ∧ rankRevenue b u ≤ meanExcess μ V 0 := by
    have h₁ : rankWelfare μ V b u ≤ meanExcess μ V 0 := by
      simpa only [mul_zero, add_zero] using h.rank_support hb hu hu₁ 0
    exact ⟨h₁, le_trans (h.rank_bounds hb hu hu₁).2 h₁⟩
  have hn := meanExcess_nonneg μ V 0
  exact ⟨_, htest.solutions hW hR hw hr ht ht₁ ha hn hn hbound⟩

/-- Finite weighted seller tests suffice to produce a single unrestricted
cost rule for this buyer. The proof uses the primitive real-domain MHR
condition and permits terminal buyer atoms. -/
theorem ValueLaw.cost_rule_of_finite_tests (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b) {t a : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (ha : 0 ≤ a)
    (htest : FiniteMenuTest (rankWelfare μ V b) (rankRevenue b)
      (meanExcess μ V) t a) : HasCostRule μ V b t a := by
  obtain ⟨M, hne⟩ := h.menu_of_finite_tests hM hb ht ht₁ ha htest
  obtain ⟨m, hm, _⟩ := least_seller_solution
    (h.rankWelfare_continuous hM hb) (h.rankRevenue_continuous hM hb) ht.le hne
  obtain ⟨hy, hsl⟩ := solution_cost_rule hm ht.le
  exact ⟨fun q => (m q).1, hy, hsl⟩

/-- The finite tests on the upper-conditioned buyer supply the bilateral
input to the implemented edge rule, simultaneously for all seller reports. -/
theorem edge_plan_from_finite_tests {B S : Type*} [DecidableEq B] [DecidableEq S]
    (F : Family B S) (p : Allocation B S → ℕ) (hp : Function.Injective p)
    (v : B → ℝ) (c₀ : S → ℝ) (i : B) (j : S)
    (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b) {t a : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (htest : 0 < μ.real {ω | EdgeAt F p v c₀ i j (V ω) 0} →
      FiniteMenuTest
        (rankWelfare (givenEvent μ {ω | EdgeAt F p v c₀ i j (V ω) 0}) V
          (fun r => b (r * μ.real {ω | EdgeAt F p v c₀ i j (V ω) 0})))
        (rankRevenue (fun r => b (r * μ.real {ω | EdgeAt F p v c₀ i j (V ω) 0})))
        (meanExcess (givenEvent μ {ω | EdgeAt F p v c₀ i j (V ω) 0}) V) t a) :
    ∃ r : RankPlan, ∀ R : Plans B S, planAt R v c₀ i j = r →
      ∀ seeds : ℝ → B → S → ℝ, (∀ u, seeds u i j = u) →
      ∀ q : ℝ, 0 ≤ q →
        Integrable (fun w : Ω × ℝ => edgeScore F p (trades F p R (seeds w.2)) t a
          (Function.update v i (V w.1)) (Function.update c₀ j q) i j)
          (μ.prod tieSeed) ∧
        0 ≤ ∫ w, edgeScore F p (trades F p R (seeds w.2)) t a
          (Function.update v i (V w.1)) (Function.update c₀ j q) i j
          ∂(μ.prod tieSeed) := by
  apply edge_plan_from_cost_rule F p hp v c₀ i j h hM hb ht.le ht₁ ha ha₁
  intro hpos
  let U := fun x => EdgeAt F p v c₀ i j x 0
  let A := {ω | U (V ω)}
  let ν := givenEvent μ A
  have hu : UpperEvent U := zero_cost_upper_event F p v c₀ i j
  letI : IsProbabilityMeasure ν := givenEvent_probability hpos
  have hv : ValueLaw ν V := h.given hpos
  have hm : ValueMHR ν V := h.upper_mhr hM hu hpos
  have hbi : UpperInverse (valueTail ν V) (fun r => b (r * μ.real A)) :=
    h.upper_inverse hb hu hpos
  exact hv.cost_rule_of_finite_tests hm hbi ht ht₁ ha (htest hpos)

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! A least allocation simultaneously minimizes the allocation at every
cost, even when competing solutions have different rent bounds. -/

def meetMenu (m n : SellerMenu) : SellerMenu := fun q =>
  (min (m q).1 (n q).1, min (m q).2 (n q).2)

theorem meetMenu_solution {W R D : ℝ → ℝ} {t a M N : ℝ} {m n : SellerMenu}
    (ht : 0 ≤ t) (hm : m ∈ sellerSolutions W R D t a M)
    (hn : n ∈ sellerSolutions W R D t a N) :
    meetMenu m n ∈ sellerSolutions W R D t a M := by
  let z := meetMenu m n
  have hbox : z ∈ menuBox M := by
    intro q _
    have hx := menuBox_at hm.1 q
    have hy := menuBox_at hn.1 q
    exact ⟨⟨le_min hx.1.1 hy.1.1, le_trans (min_le_left _ _) hx.1.2⟩,
      ⟨le_min hx.2.1 hy.2.1, le_trans (min_le_left _ _) hx.2.2⟩⟩
  refine ⟨hbox, ?_⟩
  intro G hG
  constructor
  · intro x hx q hq hxq
    have h₁ := (hm.2 G hG).1 x hx q hq hxq
    have h₂ := (hn.2 G hG).1 x hx q hq hxq
    have hd := sub_nonneg.mpr hxq
    refine ⟨min_le_min h₁.1 h₂.1, le_min ?_ ?_⟩
    · exact le_trans (add_le_add (min_le_left _ _)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hd)) h₁.2
    · exact le_trans (add_le_add (min_le_right _ _)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hd)) h₂.2
  · intro q hq
    change 0 ≤ menuScore W R D t a q z
    rw [menuScore_eq hbox]
    rcases le_total (m q).1 (n q).1 with hle | hle
    · have he : (z q).1 = (m q).1 := min_eq_left hle
      have hr : (z q).2 ≤ (m q).2 := min_le_left _ _
      have hs := solution_point hm (hG q hq)
      have hl := mul_le_mul_of_nonneg_left hr ht
      rw [he]
      unfold pointSlack at hs ⊢
      linear_combination hs + hl
    · have he : (z q).1 = (n q).1 := min_eq_right hle
      have hr : (z q).2 ≤ (n q).2 := min_le_right _ _
      have hs := solution_point hn (hG q hq)
      have hl := mul_le_mul_of_nonneg_left hr ht
      rw [he]
      unfold pointSlack at hs ⊢
      linear_combination hs + hl

theorem least_allocation_all_boxes {W R D : ℝ → ℝ} {t a M : ℝ}
    (hW : ContinuousOn W (Set.Icc 0 1)) (hR : ContinuousOn R (Set.Icc 0 1))
    (ht : 0 ≤ t) (hne : (sellerSolutions W R D t a M).Nonempty) :
    ∃ m ∈ sellerSolutions W R D t a M,
      ∀ N n, n ∈ sellerSolutions W R D t a N → ∀ q, (m q).1 ≤ (n q).1 := by
  obtain ⟨m, hm, hmin⟩ := least_seller_solution hW hR ht hne
  refine ⟨m, hm, ?_⟩
  intro N n hn q
  have hmeet := meetMenu_solution ht hm hn
  exact le_trans (hmin _ hmeet q).1 (min_le_right _ _)

/-! The comparison uses the original buyer's rank curves and an upper-event
probability P. Testing every alternative rank x replaces the conditional
mean excess. The clamp only extends the functions outside their domains. -/

def unitClamp (x : ℝ) : ℝ := max 0 (min x 1)

theorem unitClamp_mem (x : ℝ) : unitClamp x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem unitClamp_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : unitClamp x = x := by
  rw [unitClamp, min_eq_left hx.2, max_eq_right hx.1]

def slotComparison (W R : ℝ → ℝ) (t a P q r L x : ℝ) : ℝ :=
  (1 - t) * W (unitClamp (P * r)) + t * R (unitClamp (P * r)) -
    P * (q * r + t * L) + P * ((1 - t) * (1 - a) * q) -
    (1 - t) * a * (W (unitClamp (P * x)) - P * (q * x))

theorem slotComparison_continuous {X : Type*} [TopologicalSpace X]
    {W R : ℝ → ℝ} (hW : ContinuousOn W (Set.Icc 0 1))
    (hR : ContinuousOn R (Set.Icc 0 1)) (t a x : ℝ)
    {P q r L : X → ℝ} (hP : Continuous P) (hq : Continuous q)
    (hr : Continuous r) (hL : Continuous L) :
    Continuous (fun w => slotComparison W R t a (P w) (q w) (r w) (L w) x) := by
  have hc : Continuous (fun w => unitClamp (P w * r w)) :=
    continuous_const.max ((hP.mul hr).min continuous_const)
  have hx : Continuous (fun w => unitClamp (P w * x)) :=
    continuous_const.max ((hP.mul continuous_const).min continuous_const)
  have hw : Continuous (fun w => W (unitClamp (P w * r w))) :=
    hW.comp_continuous hc (fun _ => unitClamp_mem _)
  have hv : Continuous (fun w => R (unitClamp (P w * r w))) :=
    hR.comp_continuous hc (fun _ => unitClamp_mem _)
  have hu : Continuous (fun w => W (unitClamp (P w * x))) :=
    hW.comp_continuous hx (fun _ => unitClamp_mem _)
  unfold slotComparison
  exact ((((continuous_const.mul hw).add (continuous_const.mul hv)).sub
    (hP.mul ((hq.mul hr).add (continuous_const.mul hL)))).add
    (hP.mul (continuous_const.mul hq))).sub
    (continuous_const.mul (hu.sub (hP.mul (hq.mul continuous_const))))

/-! A negative index stores the entry at the queried cost. Every
nonnegative index still stores its ordinary cost. At duplicate costs the
strict comparison is vacuous, and one may use the queried entry in place
of the ordinary one. This gives a closed graph without requiring the
allocation to be continuous in the seller report. -/

def slotCost (q i : ℝ) : ℝ := if i < 0 then q else i

def SlotFeasible (W R : ℝ → ℝ) (t a : ℝ) (p : ℝ × ℝ) (m : SellerMenu) : Prop :=
  (∀ i j, slotCost p.2 j ≤ slotCost p.2 i ∨
    (m j).1 ≤ (m i).1 ∧
      (m j).2 + (slotCost p.2 j - slotCost p.2 i) * (m j).1 ≤ (m i).2) ∧
  ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 →
    0 ≤ slotComparison W R t a p.1 (slotCost p.2 i) (m i).1 (m i).2 x

theorem slotFeasible_closed {W R : ℝ → ℝ}
    (hW : ContinuousOn W (Set.Icc 0 1)) (hR : ContinuousOn R (Set.Icc 0 1))
    (t a : ℝ) :
    IsClosed {w : (ℝ × ℝ) × SellerMenu | SlotFeasible W R t a w.1 w.2} := by
  let Q := fun i (w : (ℝ × ℝ) × SellerMenu) => slotCost w.1.2 i
  let Y := fun i (w : (ℝ × ℝ) × SellerMenu) => (w.2 i).1
  let L := fun i (w : (ℝ × ℝ) × SellerMenu) => (w.2 i).2
  have hq (i : ℝ) : Continuous (Q i) := by
    by_cases hi : i < 0
    · simp only [Q, slotCost, if_pos hi]
      exact continuous_snd.comp continuous_fst
    · simp only [Q, slotCost, if_neg hi]
      exact continuous_const
  have hy (i : ℝ) : Continuous (Y i) :=
    (continuous_menu_alloc i).comp continuous_snd
  have hl (i : ℝ) : Continuous (L i) :=
    (continuous_menu_rent i).comp continuous_snd
  have hp : Continuous (fun w : (ℝ × ℝ) × SellerMenu => w.1.1) :=
    continuous_fst.comp continuous_fst
  have h₁ : IsClosed {w : (ℝ × ℝ) × SellerMenu | ∀ i j,
      Q j w ≤ Q i w ∨ Y j w ≤ Y i w ∧
        L j w + (Q j w - Q i w) * Y j w ≤ L i w} := by
    apply closed_forall_param
    intro i
    apply closed_forall_param
    intro j
    exact (isClosed_le (hq j) (hq i)).union
      ((isClosed_le (hy j) (hy i)).inter
        (isClosed_le ((hl j).add (((hq j).sub (hq i)).mul (hy j))) (hl i)))
  have h₂ : IsClosed {w : (ℝ × ℝ) × SellerMenu | ∀ i x,
      x ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ slotComparison W R t a w.1.1 (Q i w) (Y i w) (L i w) x} := by
    apply closed_forall_param
    intro i
    apply closed_forall_param
    intro x
    apply closed_forall_param
    intro _
    exact isClosed_le continuous_const
      (slotComparison_continuous hW hR t a x hp (hq i) (hy i) (hl i))
  exact h₁.inter h₂

/-- Projection is measurable because the menu box and the two bounded
parameter intervals form a compact product. Countably many boxes suffice. -/
theorem measurable_menu_projection (A : Set ((ℝ × ℝ) × SellerMenu))
    (hA : IsClosed A) :
    MeasurableSet {p : ℝ × ℝ | ∃ M, ∃ m ∈ menuBox M, (p, m) ∈ A} := by
  let I := fun n : ℕ => Set.Icc (-(n : ℝ)) (n : ℝ)
  let K := fun n : ℕ => ((I n ×ˢ I n) ×ˢ menuBox (n : ℝ)) ∩ A
  have hk (n : ℕ) : IsCompact (K n) := by
    have hi : IsCompact (I n) := isCompact_Icc
    exact ((hi.prod hi).prod (menuBox_compact _)).inter_right hA
  have he : {p : ℝ × ℝ | ∃ M, ∃ m ∈ menuBox M, (p, m) ∈ A} =
      ⋃ n : ℕ, Prod.fst '' K n := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨M, m, hm, ha⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (max M (max |p.1| |p.2|))
      obtain ⟨hM, hp⟩ := max_le_iff.mp hn.le
      obtain ⟨h₁, h₂⟩ := max_le_iff.mp hp
      have hbox : m ∈ menuBox (n : ℝ) := by
        intro q _
        have h := menuBox_at hm q
        exact ⟨h.1, h.2.1, le_trans h.2.2 hM⟩
      refine Set.mem_iUnion.mpr ⟨n, (p, m), ?_, rfl⟩
      exact ⟨⟨⟨abs_le.mp h₁, abs_le.mp h₂⟩, hbox⟩, ha⟩
    · intro hp
      obtain ⟨n, w, hw, he⟩ := Set.mem_iUnion.mp hp
      subst p
      exact ⟨(n : ℝ), w.2, hw.1.2, hw.2⟩
  rw [he]
  exact MeasurableSet.iUnion (fun n =>
    ((hk n).image continuous_fst).isClosed.measurableSet)

/-- The fallback at one makes the infimum defined even for parameters
where no feasible menu exists. It never lowers a feasible minimum. -/
def slotOffers (W R : ℝ → ℝ) (t a : ℝ) (p : ℝ × ℝ) : Set ℝ :=
  {d | 1 ≤ d ∨ ∃ M, ∃ m ∈ menuBox M,
    SlotFeasible W R t a p m ∧ (m (-1)).1 ≤ d}

def selectedFraction (W R : ℝ → ℝ) (t a P q : ℝ) : ℝ :=
  sInf (slotOffers W R t a (P, q))

theorem slotOffers_bdd (W R : ℝ → ℝ) (t a : ℝ) (p : ℝ × ℝ) :
    BddBelow (slotOffers W R t a p) := by
  refine ⟨0, ?_⟩
  intro d hd
  rcases hd with hd | ⟨M, m, hm, _, hd⟩
  · exact le_trans zero_le_one hd
  · exact le_trans (menuBox_at hm (-1)).1.1 hd

theorem slotOffers_up {W R : ℝ → ℝ} {t a : ℝ} {p : ℝ × ℝ} {x y : ℝ}
    (hx : x ∈ slotOffers W R t a p) (hxy : x ≤ y) : y ∈ slotOffers W R t a p := by
  rcases hx with hx | ⟨M, m, hm, hs, hx⟩
  · exact Or.inl (le_trans hx hxy)
  · exact Or.inr ⟨M, m, hm, hs, le_trans hx hxy⟩

theorem slotOffers_measurable {W R : ℝ → ℝ}
    (hW : ContinuousOn W (Set.Icc 0 1)) (hR : ContinuousOn R (Set.Icc 0 1))
    (t a d : ℝ) : MeasurableSet {p : ℝ × ℝ | d ∈ slotOffers W R t a p} := by
  by_cases hd : 1 ≤ d
  · simp [slotOffers, hd]
  · let A := {w : (ℝ × ℝ) × SellerMenu |
        SlotFeasible W R t a w.1 w.2 ∧ (w.2 (-1)).1 ≤ d}
    have hc : IsClosed A := (slotFeasible_closed hW hR t a).inter
      (isClosed_le ((continuous_menu_alloc (-1)).comp continuous_snd) continuous_const)
    have he : {p : ℝ × ℝ | d ∈ slotOffers W R t a p} =
        {p : ℝ × ℝ | ∃ M, ∃ m ∈ menuBox M, (p, m) ∈ A} := by
      apply Set.ext
      intro p
      simp only [slotOffers, Set.mem_setOf_eq, hd, false_or, A]
    rw [he]
    exact measurable_menu_projection A hc

theorem selectedFraction_measurable {W R : ℝ → ℝ}
    (hW : ContinuousOn W (Set.Icc 0 1)) (hR : ContinuousOn R (Set.Icc 0 1))
    (t a : ℝ) : Measurable (fun p : ℝ × ℝ => selectedFraction W R t a p.1 p.2) := by
  apply measurable_of_Iio
  intro d
  let r : ℕ → ℝ := fun n => d - 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : r n < d := sub_lt_self _ (one_div_pos.mpr
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
  have hl : Tendsto r atTop (𝓝 (d - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  change MeasurableSet {p : ℝ × ℝ | sInf (slotOffers W R t a p) < d}
  have he : {p : ℝ × ℝ | sInf (slotOffers W R t a p) < d} =
      ⋃ n : ℕ, {p : ℝ × ℝ | r n ∈ slotOffers W R t a p} := by
    apply Set.ext
    intro p
    constructor
    · intro hp
      have hlt : sInf (slotOffers W R t a p) < d := hp
      obtain ⟨n, hn⟩ := (hl.eventually (Ioi_mem_nhds hlt)).exists
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change r n ∈ slotOffers W R t a p
      by_contra hbad
      have hle : r n ≤ sInf (slotOffers W R t a p) := by
        apply le_csInf (show (slotOffers W R t a p).Nonempty from ⟨1, Or.inl le_rfl⟩)
        intro x hx
        exact le_of_not_gt (fun h => hbad (slotOffers_up hx h.le))
      exact (not_lt_of_ge hle) hn
    · intro hp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
      exact lt_of_le_of_lt (csInf_le (slotOffers_bdd W R t a p) hn) (hr n)
  rw [he]
  exact MeasurableSet.iUnion (fun n => slotOffers_measurable hW hR t a (r n))

/-! Equivalence of the auxiliary closed constraints with ordinary seller
menus, at any queried nonnegative cost. -/

theorem slot_projection_iff {W R W' R' D' : ℝ → ℝ} {t a P q d : ℝ}
    (hq : 0 ≤ q)
    (hpoint : ∀ c r L : ℝ, 0 ≤ c → r ∈ Set.Icc (0 : ℝ) 1 →
      ((∀ x, x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ slotComparison W R t a P c r L x) ↔
        0 ≤ pointSlack W' R' t a c r L (D' c))) :
    (∃ M, ∃ m ∈ menuBox M, SlotFeasible W R t a (P, q) m ∧ (m (-1)).1 ≤ d) ↔
    ∃ M, ∃ n ∈ sellerSolutions W' R' D' t a M, (n q).1 ≤ d := by
  have hneg : (-1 : ℝ) < 0 := by linarith
  constructor
  · rintro ⟨M, m, hm, hs, hd⟩
    let I := fun c : ℝ => if c = q then -1 else c
    let n := fun c : ℝ => m (I c)
    have he (c : ℝ) (hc : 0 ≤ c) : slotCost q (I c) = c := by
      by_cases h : c = q
      · subst c
        simp [I, slotCost, hneg]
      · simp [I, slotCost, h, not_lt_of_ge hc]
    have hn : n ∈ menuBox M := by
      intro c _
      exact hm (I c) (Set.mem_univ _)
    refine ⟨M, n, ⟨hn, ?_⟩, ?_⟩
    · intro G hG
      constructor
      · intro x hx y hy hxy
        rcases lt_or_eq_of_le hxy with hxy | hxy
        · have h := hs.1 (I x) (I y)
          simp only [he x (hG x hx), he y (hG y hy)] at h
          exact h.resolve_left (not_le_of_gt hxy)
        · subst y
          exact ⟨le_rfl, by simp⟩
      · intro c hc
        rw [menuScore_eq hn]
        apply (hpoint c _ _ (hG c hc) (menuBox_at hn c).1).mp
        intro x hx
        have h := hs.2 (I c) x hx
        simp only [he c (hG c hc)] at h
        exact h
    · simpa only [n, I, if_true] using hd
  · rintro ⟨M, n, hn, hd⟩
    let m := fun i : ℝ => n (slotCost q i)
    have hc (i : ℝ) : 0 ≤ slotCost q i := by
      unfold slotCost
      split
      · exact hq
      · rename_i hi
        exact le_of_not_gt hi
    have hm : m ∈ menuBox M := by
      intro i _
      exact hn.1 (slotCost q i) (Set.mem_univ _)
    refine ⟨M, m, hm, ⟨?_, ?_⟩, ?_⟩
    · intro i j
      rcases le_or_gt (slotCost q j) (slotCost q i) with h | h
      · exact Or.inl h
      · have hpair := solution_pair hn (hc i) h.le
        refine Or.inr ⟨hpair.1, ?_⟩
        change (n (slotCost q j)).2 + (slotCost q j - slotCost q i) *
          (n (slotCost q j)).1 ≤ (n (slotCost q i)).2
        linarith only [hpair.2]
    · intro i x hx
      exact (hpoint (slotCost q i) _ _ (hc i) (menuBox_at hm i).1).mpr
        (solution_point hn (hc i)) x hx
    · simpa only [m, slotCost, if_pos hneg] using hd

theorem selectedFraction_solution {W R W' R' D' : ℝ → ℝ} {t a P M : ℝ}
    (hW : ContinuousOn W' (Set.Icc 0 1)) (hR : ContinuousOn R' (Set.Icc 0 1))
    (ht : 0 ≤ t) (hne : (sellerSolutions W' R' D' t a M).Nonempty)
    (hpoint : ∀ c r L : ℝ, 0 ≤ c → r ∈ Set.Icc (0 : ℝ) 1 →
      ((∀ x, x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ slotComparison W R t a P c r L x) ↔
        0 ≤ pointSlack W' R' t a c r L (D' c))) :
    CostRule (selectedFraction W R t a P) ∧ ∀ c, 0 ≤ c →
      0 ≤ pointSlack W' R' t a c (selectedFraction W R t a P c)
        (∫ q in Set.Ioi c, selectedFraction W R t a P q) (D' c) := by
  obtain ⟨m, hm, hmin⟩ := least_allocation_all_boxes hW hR ht hne
  have heq (q : ℝ) (hq : 0 ≤ q) : selectedFraction W R t a P q = (m q).1 := by
    have hmap (d : ℝ) := slot_projection_iff (d := d) hq hpoint
    have hmem : (m q).1 ∈ slotOffers W R t a (P, q) :=
      Or.inr ((hmap _).mpr ⟨M, m, hm, le_rfl⟩)
    unfold selectedFraction
    apply le_antisymm (csInf_le (slotOffers_bdd W R t a (P, q)) hmem)
    apply le_csInf ⟨_, hmem⟩
    intro d hd
    rcases hd with hd | hd
    · exact le_trans (menuBox_at hm.1 q).1.2 hd
    · obtain ⟨N, n, hn, hle⟩ := (hmap d).mp hd
      exact le_trans (hmin N n hn q) hle
  obtain ⟨hy, hsl⟩ := solution_cost_rule hm ht
  have htail (c : ℝ) (hc : 0 ≤ c) :
      (fun q => (m q).1) =ᵐ[volume.restrict (Set.Ioi c)] selectedFraction W R t a P := by
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro q hq
    exact (heq q (le_trans hc (le_of_lt hq))).symm
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    rw [heq q hq]
    exact hy.bounds q hq
  · intro x q hx hxq
    rw [heq x hx, heq q (le_trans hx hxq)]
    exact hy.decreasing x q hx hxq
  · intro q hq
    exact (hy.integrable q hq).congr (htail q hq)
  · intro c hc
    rw [heq c hc, ← integral_congr_ae (htail c hc)]
    exact hsl c hc

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Ω → ℝ} {b : ℝ → ℝ} {U : ℝ → Prop} {t a : ℝ}

/-! The scaled comparison is exactly the conditional seller slack when
required at every competing rank. This avoids imposing continuity of the
survival function at a terminal atom. -/

theorem ValueLaw.upper_slot_comparison (h : ValueLaw μ V)
    (hb : UpperInverse (valueTail μ V) b) (hU : UpperEvent U)
    (hp : 0 < μ.real {ω | U (V ω)}) (ht : t ≤ 1) (ha : 0 ≤ a)
    (q r L : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (∀ x, x ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ slotComparison (rankWelfare μ V b) (rankRevenue b) t a
        (μ.real {ω | U (V ω)}) q r L x) ↔
    0 ≤ pointSlack
      (rankWelfare (givenEvent μ {ω | U (V ω)}) V
        (fun u => b (u * μ.real {ω | U (V ω)})))
      (rankRevenue (fun u => b (u * μ.real {ω | U (V ω)})))
      t a q r L (meanExcess (givenEvent μ {ω | U (V ω)}) V q) := by
  let A := {ω | U (V ω)}
  let P := μ.real A
  let ν := givenEvent μ A
  let b' := fun u : ℝ => b (u * P)
  let W := rankWelfare μ V b
  let R := rankRevenue b
  let W' := rankWelfare ν V b'
  let R' := rankRevenue b'
  letI : IsProbabilityMeasure ν := givenEvent_probability hp
  have hν : ValueLaw ν V := h.given hp
  have hb' : UpperInverse (valueTail ν V) b' := h.upper_inverse hb hU hp
  have hp₁ : P ≤ 1 := probability_mass_le_one _
  have harg (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      unitClamp (P * u) = u * P := by
    rw [mul_comm P u]
    exact unitClamp_eq ⟨mul_nonneg hu.1 hp.le,
      le_trans (mul_le_of_le_one_left hp.le hu.2) hp₁⟩
  have hwr : P * W' r = W (r * P) := (h.upper_ranks hb hU hp hr.1 hr.2).2
  have hrr : P * R' r = R (r * P) := (h.upper_ranks hb hU hp hr.1 hr.2).1
  have hid (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      slotComparison W R t a P q r L x =
        P * pointSlack W' R' t a q r L (W' x - q * x) := by
    have hwx : P * W' x = W (x * P) := (h.upper_ranks hb hU hp hx.1 hx.2).2
    rw [slotComparison, harg r hr, harg x hx, ← hwr, ← hrr, ← hwx]
    unfold pointSlack
    ring
  change (∀ x, x ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ slotComparison W R t a P q r L x) ↔
    0 ≤ pointSlack W' R' t a q r L (meanExcess ν V q)
  constructor
  · intro hs
    let x := valueTail ν V q
    have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨valueTail_nonneg ν V q, valueTail_le_one q⟩
    have hanti : Antitone (valueTail ν V) := valueTail_anti
    have hm : TailMass (valueTail ν V) q x :=
      ⟨le_rfl, fun _ hq => hanti hq.le⟩
    have he : W' x - q * x = meanExcess ν V q := hν.rank_exact hb' hx.1 hx.2 hm
    have hs' := hs x hx
    rw [hid x hx, he] at hs'
    apply le_of_mul_le_mul_left _ hp
    rw [mul_zero]
    exact hs'
  · intro hs x hx
    have hbound : W' x - q * x ≤ meanExcess ν V q := by
      have hsup : W' x ≤ meanExcess ν V q + x * q := hν.rank_support hb' hx.1 hx.2 q
      linarith only [hsup]
    have hd := mul_le_mul_of_nonneg_left hbound (mul_nonneg (sub_nonneg.mpr ht) ha)
    rw [hid x hx]
    apply mul_nonneg hp.le
    unfold pointSlack at hs ⊢
    linear_combination hs + hd

/-- The same measurable function of upper-event probability and cost is
valid for every positive-probability upper conditioning of this buyer. -/
theorem ValueLaw.selected_conditional_rule (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b) (hU : UpperEvent U)
    (hp : 0 < μ.real {ω | U (V ω)}) (ht : 0 < t) (ht₁ : t ≤ 1) (ha : 0 ≤ a)
    (htest : FiniteMenuTest
      (rankWelfare (givenEvent μ {ω | U (V ω)}) V
        (fun r => b (r * μ.real {ω | U (V ω)})))
      (rankRevenue (fun r => b (r * μ.real {ω | U (V ω)})))
      (meanExcess (givenEvent μ {ω | U (V ω)}) V) t a) :
    let y := selectedFraction (rankWelfare μ V b) (rankRevenue b) t a
      (μ.real {ω | U (V ω)})
    CostRule y ∧ ∀ c, 0 ≤ c →
      0 ≤ buyerSlack (givenEvent μ {ω | U (V ω)}) V
        (fun r => b (r * μ.real {ω | U (V ω)})) y t a c := by
  let A := {ω | U (V ω)}
  let ν := givenEvent μ A
  let b' := fun r : ℝ => b (r * μ.real A)
  letI : IsProbabilityMeasure ν := givenEvent_probability hp
  have hν : ValueLaw ν V := h.given hp
  have hb' : UpperInverse (valueTail ν V) b' := h.upper_inverse hb hU hp
  have hM' : ValueMHR ν V := h.upper_mhr hM hU hp
  obtain ⟨M, hne⟩ := hν.menu_of_finite_tests hM' hb' ht ht₁ ha htest
  exact selectedFraction_solution (W := rankWelfare μ V b) (R := rankRevenue b)
    (P := μ.real A) (hν.rankWelfare_continuous hM' hb')
    (hν.rankRevenue_continuous hM' hb') ht.le hne
    (fun c r L _ hr => h.upper_slot_comparison hb hU hp ht₁ ha c r L hr)

/-! Computing the clipped rank from two event probabilities eliminates
any need for a measurable choice of the three threshold tests. -/

theorem ValueLaw.scaledClip_min (h : ValueLaw μ V) {K D : ℝ → Prop}
    {E : ℝ → ℝ → Prop} {k q : ℝ} {y : ℝ → ℝ}
    (hK : ThresholdAt K k)
    (hshape : ∀ x, E x q ↔ U x ∧ K (x - q) ∧ D (-q))
    (hy : 0 ≤ y q) :
    scaledClip μ V U K D y q =
      min (y q * μ.real {ω | U (V ω)}) (μ.real {ω | E (V ω) q}) := by
  let A := {ω | U (V ω)}
  let B := {ω | K (V ω - q)}
  let ν := givenEvent μ A
  let P := μ.real A
  have hp : 0 ≤ P := ENNReal.toReal_nonneg
  have hu : UpperEvent (fun x => K (x - q)) := by
    intro x x' hxx' hx
    exact threshold_mono hK (sub_le_sub_right hxx' q) hx
  have hm : MeasurableSet B := hu.measurable h.measurable
  by_cases hd : D (-q)
  · have he : {ω | E (V ω) q} = B ∩ A := by
      apply Set.ext
      intro ω
      change E (V ω) q ↔ K (V ω - q) ∧ U (V ω)
      rw [hshape]
      exact ⟨fun h' => ⟨h'.2.1, h'.1⟩, fun h' => ⟨h'.2, h'.1, hd⟩⟩
    have hmass : eligibleFraction ν V K q * P = μ.real {ω | E (V ω) q} := by
      rw [he]
      change (givenEvent μ A).real B * μ.real A = μ.real (B ∩ A)
      rw [givenEvent_mass hm]
      by_cases hz : μ.real A = 0
      · have hle : μ.real (B ∩ A) ≤ μ.real A :=
          probability_mass_mono Set.inter_subset_right
        rw [hz, mul_zero]
        exact le_antisymm ENNReal.toReal_nonneg (le_trans hle hz.le)
      · exact div_mul_cancel₀ _ hz
    change costClip y (eligibleFraction ν V K) D q * P =
      min (y q * P) (μ.real {ω | E (V ω) q})
    rw [costClip, if_pos hd, ← hmass]
    rcases le_total (y q) (eligibleFraction ν V K q) with hle | hle
    · rw [min_eq_left hle, min_eq_left (mul_le_mul_of_nonneg_right hle hp)]
    · rw [min_eq_right hle, min_eq_right (mul_le_mul_of_nonneg_right hle hp)]
  · have he : {ω | E (V ω) q} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact hd ((hshape _).mp hω).2.2
    have hz : μ.real {ω | E (V ω) q} = 0 := by simp [he, Measure.real]
    change costClip y (eligibleFraction ν V K) D q * P =
      min (y q * P) (μ.real {ω | E (V ω) q})
    rw [costClip, if_neg hd, zero_mul, hz, min_eq_right (mul_nonneg hy hp)]

def canonicalRank (μ : Measure Ω) (V : Ω → ℝ) (b : ℝ → ℝ)
    (E : ℝ → ℝ → Prop) (t a q : ℝ) : ℝ :=
  let P := μ.real {ω | E (V ω) 0}
  min (selectedFraction (rankWelfare μ V b) (rankRevenue b) t a P q * P)
    (μ.real {ω | E (V ω) q})

theorem measurable_event_probability {X : Type*} [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : X → Ω → Prop)
    (hA : MeasurableSet {w : X × Ω | A w.1 w.2}) :
    Measurable (fun x => μ.real {ω | A x ω}) := by
  let F : X × Ω → ℝ≥0∞ :=
    {w : X × Ω | A w.1 w.2}.indicator (fun _ => 1)
  have hm : Measurable F := measurable_const.indicator hA
  have hi : Measurable (fun x => ∫⁻ ω, F (x, ω) ∂μ) := hm.lintegral_prod_right'
  have he : (fun x => μ.real {ω | A x ω}) =
      fun x => (∫⁻ ω, F (x, ω) ∂μ).toReal := by
    funext x
    have hsec : MeasurableSet {ω | A x ω} := by
      have hpair : Measurable (fun ω : Ω => (x, ω)) :=
        measurable_const.prodMk measurable_id
      exact hpair hA
    have hd : (fun ω => F (x, ω)) =
        {ω | A x ω}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      by_cases hω : A x ω <;> simp [F, hω]
    rw [hd, lintegral_indicator hsec, lintegral_const, Measure.restrict_apply_univ,
      one_mul]
    rfl
  rw [he]
  exact hi.ennreal_toReal

/-- Joint measurability only needs the actual and zero-cost efficient
edge events to be measurable in the ambient sample and buyer draw. -/
theorem ValueLaw.canonicalRank_measurable (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b) (t a : ℝ)
    {X : Type*} [MeasurableSpace X] {E : X → ℝ → ℝ → Prop} {q : X → ℝ}
    (hq : Measurable q)
    (hzero : MeasurableSet {w : X × Ω | E w.1 (V w.2) 0})
    (hnow : MeasurableSet {w : X × Ω | E w.1 (V w.2) (q w.1)}) :
    Measurable (fun x => canonicalRank μ V b (E x) t a (q x)) := by
  let P := fun x => μ.real {ω | E x (V ω) 0}
  let T := fun x => μ.real {ω | E x (V ω) (q x)}
  have hp : Measurable P :=
    measurable_event_probability μ (fun x ω => E x (V ω) 0) hzero
  have ht : Measurable T :=
    measurable_event_probability μ (fun x ω => E x (V ω) (q x)) hnow
  have hy := selectedFraction_measurable
    (h.rankWelfare_continuous hM hb) (h.rankRevenue_continuous hM hb) t a
  exact ((hy.comp (hp.prodMk hq)).mul hp).min ht

/-- The measurable rank selection implements the conditional guarantee,
including upper events of probability zero and either tie convention. -/
theorem ValueLaw.canonicalRank_spec (h : ValueLaw μ V) (hM : ValueMHR μ V)
    (hb : UpperInverse (valueTail μ V) b)
    {E : ℝ → ℝ → Prop} {K D : ℝ → Prop} {k : ℝ}
    (hU : UpperEvent (fun x => E x 0)) (hK : ThresholdAt K k)
    (hD : UpperTest D) (hk : 0 ≤ k)
    (hshape : ∀ x q, 0 ≤ q → (E x q ↔ E x 0 ∧ K (x - q) ∧ D (-q)))
    (ht : 0 < t) (ht₁ : t ≤ 1) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (htest : 0 < μ.real {ω | E (V ω) 0} → FiniteMenuTest
      (rankWelfare (givenEvent μ {ω | E (V ω) 0}) V
        (fun r => b (r * μ.real {ω | E (V ω) 0})))
      (rankRevenue (fun r => b (r * μ.real {ω | E (V ω) 0})))
      (meanExcess (givenEvent μ {ω | E (V ω) 0}) V) t a) :
    FeasibleRank μ V E (canonicalRank μ V b E t a) ∧
    ∀ c, 0 ≤ c →
      Integrable (canonicalRank μ V b E t a) (volume.restrict (Set.Ioi c)) ∧
      0 ≤ lotteryScore μ V b (fun x => E x 0) E (canonicalRank μ V b E t a) t a c := by
  let U := fun x => E x 0
  let A := {ω | U (V ω)}
  let P := μ.real A
  let ν := givenEvent μ A
  let b' := fun r : ℝ => b (r * P)
  let y := selectedFraction (rankWelfare μ V b) (rankRevenue b) t a P
  obtain ⟨f, hf, hsl, he⟩ : ∃ f, CostRule f ∧
      (0 < P → ∀ c, 0 ≤ c → 0 ≤ buyerSlack ν V b' f t a c) ∧
      ∀ q, f q * P = y q * P := by
    rcases eq_or_lt_of_le (show 0 ≤ P from ENNReal.toReal_nonneg) with hz | hp
    · refine ⟨fun _ => 0, zero_cost_rule, fun hpos => (hpos.ne hz).elim, ?_⟩
      intro q
      rw [← hz, mul_zero, mul_zero]
    · have hsol := h.selected_conditional_rule hM hb hU hp ht ht₁ ha (htest hp)
      exact ⟨y, hsol.1, fun _ => hsol.2, fun _ => rfl⟩
  let z := scaledClip μ V U K D f
  let z' := canonicalRank μ V b E t a
  have hid (q : ℝ) (hq : 0 ≤ q) : z q = z' q := by
    have hmin := h.scaledClip_min (U := U) (E := E) (y := f)
      hK (fun x => hshape x q hq) (hf.bounds q hq).1
    change z q = min (f q * P) (μ.real {ω | E (V ω) q}) at hmin
    rw [hmin, he q]
    rfl
  have hz : FeasibleRank μ V E z := h.scaledClip_feasible hb hU hK hD hshape
    (fun q hq => (hf.bounds q hq).1) hf.decreasing
  change FeasibleRank μ V E z' ∧ ∀ c, 0 ≤ c →
    Integrable z' (volume.restrict (Set.Ioi c)) ∧
    0 ≤ lotteryScore μ V b U E z' t a c
  constructor
  · constructor
    · intro q hq
      rw [← hid q hq]
      exact hz.bounded q hq
    · intro x q hx hxq
      rw [← hid x hx, ← hid q (le_trans hx hxq)]
      exact hz.anti x q hx hxq
  · intro c hc
    have htail : z =ᵐ[volume.restrict (Set.Ioi c)] z' := by
      apply (ae_restrict_mem measurableSet_Ioi).mono
      intro q hq
      exact hid q (le_trans hc (le_of_lt hq))
    have hav : Integrable z (volume.restrict (Set.Ioi c)) ∧
        0 ≤ lotteryScore μ V b U E z t a c :=
      h.scaledClip_score hM hb hU hK hD hk hshape ht.le ht₁ ha ha₁ hc
        hf.bounds hf.decreasing (hf.integrable c hc) (fun hp => hsl hp c hc)
    refine ⟨hav.1.congr htail, ?_⟩
    unfold lotteryScore
    rw [← hid c hc, ← integral_congr_ae htail]
    exact hav.2

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators

/-! Joint measurability of efficient selection when all reports vary.
The index sets of the finite comparisons are independent of the reports. -/

variable {X I : Type*} [MeasurableSpace X]

def MeasurableCoords (v : X → I → ℝ) : Prop :=
  ∀ i, Measurable (fun x => v x i)

theorem MeasurableCoords.changed [DecidableEq I] {v : X → I → ℝ}
    (hv : MeasurableCoords v) (i : I) {r : X → ℝ} (hr : Measurable r) :
    MeasurableCoords (fun x => Function.update (v x) i (r x)) := by
  intro k
  by_cases hk : k = i
  · subst k
    simp only [Function.update_self]
    exact hr
  · simp only [Function.update_of_ne hk]
    exact hv k

theorem measurable_constant_truth (P : Prop) : MeasurableSet {_x : X | P} := by
  by_cases h : P <;> simp [h]

theorem measurable_countable_some [Countable I] (P : X → I → Prop)
    (hm : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∃ i, P x i} := by
  have he : {x | ∃ i, P x i} = ⋃ i, {x | P x i} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion hm

theorem measurable_finset_all (s : Finset I) (P : X → I → Prop)
    (hm : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∀ i ∈ s, P x i} := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have he : {x | ∀ k ∈ insert i s, P x k} =
        {x | P x i} ∩ {x | ∀ k ∈ s, P x k} := by
      ext x
      change (∀ k ∈ insert i s, P x k) ↔ P x i ∧ ∀ k ∈ s, P x k
      constructor
      · intro h
        exact ⟨h i (Finset.mem_insert_self _ _),
          fun k hk => h k (Finset.mem_insert_of_mem hk)⟩
      · rintro ⟨h₁, h₂⟩ k hk
        rcases Finset.mem_insert.mp hk with h | h
        · rw [h]
          exact h₁
        · exact h₂ k h
    rw [he]
    exact (hm i).inter ih

theorem measurable_finset_some (s : Finset I) (P : X → I → Prop)
    (hm : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∃ i ∈ s, P x i} := by
  have he : {x | ∃ i ∈ s, P x i} = {x | ∀ i ∈ s, ¬ P x i}ᶜ := by
    ext x
    simp
  rw [he]
  exact (measurable_finset_all s (fun x i => ¬ P x i) (fun i => (hm i).compl)).compl

theorem measurable_finite_real_sum (s : Finset I) (f : I → X → ℝ)
    (h : ∀ i, Measurable (f i)) : Measurable (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem integrable_finite_real_sum {ν : Measure X} (s : Finset I) (f : I → X → ℝ)
    (h : ∀ i, Integrable (f i) ν) : Integrable (fun x => ∑ i ∈ s, f i x) ν := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable {B S : Type*} {v : X → B → ℝ} {c : X → S → ℝ}

theorem gain_reports_measurable (hv : MeasurableCoords v) (hc : MeasurableCoords c)
    (m : Allocation B S) : Measurable (fun x => gain (v x) (c x) m) := by
  exact measurable_finite_real_sum m (fun e x => v x e.1 - c x e.2)
    (fun e => (hv e.1).sub (hc e.2))

theorem ahead_reports_measurable {f : X → ℝ} (hf : Measurable f) (p q : ℕ) :
    MeasurableSet {x | Ahead p q (f x)} := by
  have hz : MeasurableSet {x | f x = 0} := hf (measurableSet_singleton (0 : ℝ))
  have hp : MeasurableSet {x | 0 < f x} := measurableSet_lt measurable_const hf
  exact hp.union (hz.inter (measurable_constant_truth (X := X) (q ≤ p)))

variable [DecidableEq B] [DecidableEq S]

theorem chosen_reports_measurable (F : Family B S) (p : Allocation B S → ℕ)
    (hp : Function.Injective p) (hv : MeasurableCoords v) (hc : MeasurableCoords c)
    (i : B) (j : S) :
    MeasurableSet {x | (i, j) ∈ chosen F p (v x) (c x)} := by
  let P := fun x (m : Allocation B S) => (i, j) ∈ m ∧
    ∀ n ∈ F.feasible, Ahead (p m) (p n) (gain (v x) (c x) m - gain (v x) (c x) n)
  have he : {x | (i, j) ∈ chosen F p (v x) (c x)} =
      {x | ∃ m ∈ F.feasible, P x m} := by
    ext x
    change (i, j) ∈ chosen F p (v x) (c x) ↔ ∃ m ∈ F.feasible, P x m
    constructor
    · intro hx
      have ho := chosen_efficient F p (v x) (c x)
      exact ⟨_, ho.1, hx, ho.2⟩
    · rintro ⟨m, hm, hij, hopt⟩
      have ho : Efficient F p (v x) (c x) m := ⟨hm, hopt⟩
      rw [← optimal_unique hp ho (chosen_efficient F p (v x) (c x))]
      exact hij
  rw [he]
  apply measurable_finset_some F.feasible P
  intro m
  have hcomp : MeasurableSet {x | ∀ n ∈ F.feasible,
      Ahead (p m) (p n) (gain (v x) (c x) m - gain (v x) (c x) n)} := by
    apply measurable_finset_all F.feasible (fun x n =>
      Ahead (p m) (p n) (gain (v x) (c x) m - gain (v x) (c x) n))
    intro n
    exact ahead_reports_measurable ((gain_reports_measurable hv hc m).sub
      (gain_reports_measurable hv hc n)) (p m) (p n)
  exact (measurable_constant_truth (X := X) ((i, j) ∈ m)).inter hcomp

theorem edgeAt_reports_measurable (F : Family B S) (p : Allocation B S → ℕ)
    (hp : Function.Injective p) (hv : MeasurableCoords v) (hc : MeasurableCoords c)
    (i : B) (j : S) {r q : X → ℝ} (hr : Measurable r) (hq : Measurable q) :
    MeasurableSet {x | EdgeAt F p (v x) (c x) i j (r x) (q x)} := by
  have hm := chosen_reports_measurable F p hp (hv.changed i hr) (hc.changed j hq) i j
  simp only [chosen_update_edge hp] at hm
  exact hm

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators

/-! Buyer priors are laws on the original value domain. Quantiles are
constructed from these laws, including at terminal atoms. -/

structure BuyerPrior where
  law : Measure ℝ
  probability : IsProbabilityMeasure law
  valid : ValueLaw law id
  mhr : ValueMHR law id

instance BuyerPrior.isProbability (D : BuyerPrior) : IsProbabilityMeasure D.law :=
  D.probability

def BuyerPrior.quantile (D : BuyerPrior) : ℝ → ℝ :=
  fun r => Classical.choose D.valid.upper_inverse_exists (unitClamp r)

theorem BuyerPrior.quantile_spec (D : BuyerPrior) :
    UpperInverse (valueTail D.law id) D.quantile := by
  have hb : UpperInverse (valueTail D.law id)
      (Classical.choose D.valid.upper_inverse_exists) :=
    Classical.choose_spec D.valid.upper_inverse_exists
  intro r hr hr₁ x
  rw [BuyerPrior.quantile, unitClamp_eq (x := r) ⟨hr.le, hr₁⟩]
  exact hb r hr hr₁ x

theorem BuyerPrior.quantile_measurable (D : BuyerPrior) : Measurable D.quantile := by
  have hb : UpperInverse (valueTail D.law id)
      (Classical.choose D.valid.upper_inverse_exists) :=
    Classical.choose_spec D.valid.upper_inverse_exists
  have hc : Measurable unitClamp :=
    measurable_const.max (measurable_id.min measurable_const)
  exact hb.measurable_comp_rank hc unitClamp_mem

/-- This is a bilateral hypothesis to be discharged. It tests every MHR
law and every positive distribution on every finite seller cost set. -/
def BilateralTests (t a : ℝ) : Prop :=
  ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ValueLaw ν id → ValueMHR ν id →
    ∀ b : ℝ → ℝ, UpperInverse (valueTail ν id) b →
      FiniteMenuTest (rankWelfare ν id b) (rankRevenue b) (meanExcess ν id) t a

variable {B S : Type*} [DecidableEq B] [DecidableEq S]
variable {F : Family B S} {p : Allocation B S → ℕ} {D : B → BuyerPrior}
variable {t a : ℝ}

theorem BilateralTests.conditioned (htest : BilateralTests t a) (L : BuyerPrior)
    {U : ℝ → Prop} (hU : UpperEvent U) (hp : 0 < L.law.real {x | U x}) :
    FiniteMenuTest
      (rankWelfare (givenEvent L.law {x | U x}) id
        (fun r => L.quantile (r * L.law.real {x | U x})))
      (rankRevenue (fun r => L.quantile (r * L.law.real {x | U x})))
      (meanExcess (givenEvent L.law {x | U x}) id) t a := by
  let A := {x : ℝ | U x}
  let ν := givenEvent L.law A
  let b := fun r : ℝ => L.quantile (r * L.law.real A)
  have hprob : IsProbabilityMeasure ν := givenEvent_probability (A := A) hp
  have hv : ValueLaw ν id := L.valid.given (A := A) hp
  have hm : ValueMHR ν id := L.valid.upper_mhr (U := U) L.mhr hU hp
  have hb : UpperInverse (valueTail ν id) b :=
    L.valid.upper_inverse (U := U) L.quantile_spec hU hp
  exact htest ν hprob hv hm b hb

set_option maxHeartbeats 800000 in
theorem canonical_edge_spec (F : Family B S) (p : Allocation B S → ℕ)
    (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) (L : BuyerPrior)
    (ht : 0 < t) (ht₁ : t ≤ 1) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (htest : BilateralTests t a) :
    FeasibleRank L.law id (EdgeAt F p v c i j)
      (canonicalRank L.law id L.quantile (EdgeAt F p v c i j) t a) ∧
    ∀ q, 0 ≤ q →
      Integrable (canonicalRank L.law id L.quantile (EdgeAt F p v c i j) t a)
        (volume.restrict (Set.Ioi q)) ∧
      0 ≤ lotteryScore L.law id L.quantile (fun x => EdgeAt F p v c i j x 0)
        (EdgeAt F p v c i j)
        (canonicalRank L.law id L.quantile (EdgeAt F p v c i j) t a) t a q := by
  have hU := zero_cost_upper_event F p v c i j
  obtain ⟨k, K, P, hk, hK, hP, hshape⟩ := zero_cost_factorization F p v c i j
  exact L.valid.canonicalRank_spec (E := EdgeAt F p v c i j)
    (K := K) (D := P) (k := k) (b := L.quantile) (t := t) (a := a)
    L.mhr L.quantile_spec hU hK hP hk hshape ht ht₁ ha ha₁
    (fun hpos => htest.conditioned L (U := fun x => EdgeAt F p v c i j x 0) hU hpos)

theorem canonical_rank_reports_measurable (F : Family B S) (p : Allocation B S → ℕ)
    (hp : Function.Injective p) (L : BuyerPrior) (i : B) (j : S) (t a : ℝ)
    {X : Type*} [MeasurableSpace X] {v : X → B → ℝ} {c : X → S → ℝ}
    {q : X → ℝ} (hv : MeasurableCoords v) (hc : MeasurableCoords c)
    (hq : Measurable q) :
    Measurable (fun x => canonicalRank L.law id L.quantile
      (EdgeAt F p (v x) (c x) i j) t a (q x)) := by
  have hv' : MeasurableCoords (fun w : X × ℝ => v w.1) :=
    fun k => (hv k).comp measurable_fst
  have hc' : MeasurableCoords (fun w : X × ℝ => c w.1) :=
    fun k => (hc k).comp measurable_fst
  apply L.valid.canonicalRank_measurable L.mhr L.quantile_spec t a
    (E := fun x => EdgeAt F p (v x) (c x) i j) hq
  · exact edgeAt_reports_measurable F p hp hv' hc' i j
      (r := fun w : X × ℝ => w.2) (q := fun _ => 0) measurable_snd measurable_const
  · exact edgeAt_reports_measurable F p hp hv' hc' i j
      (r := fun w : X × ℝ => w.2) (q := fun w => q w.1)
      measurable_snd (hq.comp measurable_fst)

/-- A policy specifies an unconditional buyer rank for each edge and
counterfactual cost. The two endpoint reports are excluded when choosing
this function. -/
structure RankPolicy (F : Family B S) (p : Allocation B S → ℕ) (D : B → BuyerPrior) where
  rank : (B → ℝ) → (S → ℝ) → B → S → ℝ → ℝ
  feasible : ∀ v c i j, FeasibleRank (D i).law id (EdgeAt F p v c i j) (rank v c i j)
  invariant : ∀ v c i j,
    rank (Function.update v i 0) (Function.update c j 0) i j = rank v c i j
  measurable : ∀ i j, Measurable (fun w : ((B → ℝ) × (S → ℝ)) × ℝ =>
    rank w.1.1 w.1.2 i j w.2)

def canonicalPolicy (F : Family B S) (p : Allocation B S → ℕ)
    (hp : Function.Injective p) (D : B → BuyerPrior)
    (ht : 0 < t) (ht₁ : t ≤ 1) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (htest : BilateralTests t a) : RankPolicy F p D where
  rank := fun v c i j => canonicalRank (D i).law id (D i).quantile
    (EdgeAt F p v c i j) t a
  feasible := fun v c i j =>
    (canonical_edge_spec F p v c i j (D i) ht ht₁ ha ha₁ htest).1
  invariant := by
    intro v c i j
    have he : EdgeAt F p (Function.update v i 0) (Function.update c j 0) i j =
        EdgeAt F p v c i j := by
      funext x q
      simp only [EdgeAt, report_overwrite]
    rw [he]
  measurable := by
    intro i j
    refine canonical_rank_reports_measurable F p hp (D i) i j t a
      (v := fun w : ((B → ℝ) × (S → ℝ)) × ℝ => w.1.1)
      (c := fun w => w.1.2) (q := fun w => w.2) ?_ ?_ measurable_snd
    · intro k
      exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)
    · intro k
      exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)

def RankPolicy.plans (π : RankPolicy F p D) : Plans B S :=
  fun v c i j => (π.feasible v c i j).toPlan (D i).quantile_spec

theorem congruent_rank_plans {L : BuyerPrior} {E E' : ℝ → ℝ → Prop}
    {z z' : ℝ → ℝ} (hz : FeasibleRank L.law id E z)
    (hz' : FeasibleRank L.law id E' z') (he : z = z') :
    hz.toPlan L.quantile_spec = hz'.toPlan L.quantile_spec := by
  subst z'
  rfl

theorem RankPolicy.planAt_eq (π : RankPolicy F p D)
    (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) :
    planAt π.plans v c i j = (π.feasible v c i j).toPlan (D i).quantile_spec := by
  exact congruent_rank_plans (L := D i)
    (π.feasible (Function.update v i 0) (Function.update c j 0) i j)
    (π.feasible v c i j) (π.invariant v c i j)

/-- A single uniform seed suffices. Conditional on the other agents, each
edge has the required marginal tie lottery. -/
def RankPolicy.rule (π : RankPolicy F p D) (u : ℝ) : TradeRule B S :=
  trades F p π.plans (fun _ _ => u)

def RankPolicy.direct (π : RankPolicy F p D) (u : ℝ) : Direct B S :=
  critical (π.rule u)

theorem RankPolicy.truthful (π : RankPolicy F p D) (hp : Function.Injective p)
    (u : ℝ) : (∀ v c, (π.direct u).allocation v c ∈ F.feasible) ∧
      (π.direct u).DominantIR :=
  rank_mechanism_truthful F p hp π.plans (fun _ _ => u)

theorem RankPolicy.monotone (π : RankPolicy F p D) (hp : Function.Injective p)
    (u : ℝ) : MonotoneTrade (π.rule u) :=
  trades_monotone F p hp π.plans (fun _ _ => u)

def RankPolicy.NonnegativeEdgeMeans (π : RankPolicy F p D) (t a : ℝ) : Prop :=
  ∀ (v : B → ℝ) (c : S → ℝ) (i : B) (j : S), 0 ≤ c j →
    Integrable (fun w : ℝ × ℝ => edgeScore F p (π.rule w.2) t a
      (Function.update v i w.1) c i j) ((D i).law.prod tieSeed) ∧
    0 ≤ ∫ w, edgeScore F p (π.rule w.2) t a (Function.update v i w.1) c i j
      ∂((D i).law.prod tieSeed)

theorem canonicalPolicy_edge_means (F : Family B S) (p : Allocation B S → ℕ)
    (hp : Function.Injective p) (D : B → BuyerPrior)
    (ht : 0 < t) (ht₁ : t ≤ 1) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (htest : BilateralTests t a) :
    (canonicalPolicy F p hp D ht ht₁ ha ha₁ htest).NonnegativeEdgeMeans t a := by
  let π := canonicalPolicy F p hp D ht ht₁ ha ha₁ htest
  intro v c i j hc
  have hs := (canonical_edge_spec F p v c i j (D i) ht ht₁ ha ha₁ htest).2 (c j) hc
  have hav := feasibleRank_edge_average hp (D i).valid (D i).quantile_spec
    (π.feasible v c i j) (π.planAt_eq v c i j)
    (fun u _ _ => u) (fun _ => rfl) hc hs.1 t a
  exact ⟨hav.1, le_trans hs.2 hav.2.ge⟩

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators

/-! Measurability of the implemented allocations, including deviations. -/

variable {B S X : Type*} [DecidableEq B] [DecidableEq S] [MeasurableSpace X]
variable {F : Family B S} {p : Allocation B S → ℕ} {D : B → BuyerPrior}
variable {v : X → B → ℝ} {c : X → S → ℝ} {u : X → ℝ}

def TradeMeasurable (A : X → TradeRule B S) : Prop :=
  ∀ (v : X → B → ℝ) (c : X → S → ℝ), MeasurableCoords v → MeasurableCoords c →
    ∀ i j, MeasurableSet {x | (i, j) ∈ A x (v x) (c x)}

theorem RankPolicy.rank_measurable (π : RankPolicy F p D)
    (hv : MeasurableCoords v) (hc : MeasurableCoords c) (i : B) (j : S)
    {q : X → ℝ} (hq : Measurable q) :
    Measurable (fun x => π.rank (v x) (c x) i j (q x)) := by
  have hv' : Measurable v := measurable_pi_iff.mpr hv
  have hc' : Measurable c := measurable_pi_iff.mpr hc
  exact (π.measurable i j).comp ((hv'.prodMk hc').prodMk hq)

theorem RankPolicy.rule_measurable (π : RankPolicy F p D)
    (hp : Function.Injective p) (hu : Measurable u) :
    TradeMeasurable (fun x => π.rule (u x)) := by
  intro v c hv hc i j
  let r := fun x => π.rank (v x) (c x) i j (c x j)
  have hr : Measurable r := π.rank_measurable hv hc i j (hc j)
  have hb : Measurable (fun x => (D i).quantile (r x)) :=
    (D i).quantile_measurable.comp hr
  have hzero : MeasurableSet {x | v x i = (D i).quantile (r x)} := by
    have hh := ((hv i).sub hb) (measurableSet_singleton (0 : ℝ))
    change MeasurableSet {x | v x i - (D i).quantile (r x) = 0} at hh
    simpa only [sub_eq_zero] using hh
  have hpositive : MeasurableSet {x | 0 < r x} := measurableSet_lt measurable_const hr
  have hhigh : MeasurableSet {x | (D i).quantile (r x) < v x i} :=
    measurableSet_lt hb (hv i)
  have htie : MeasurableSet {x | strictTail (D i).law id (v x i) +
      u x * atomValue (D i).law id (v x i) ≤ r x} :=
    measurableSet_le (((D i).valid.strict_measurable.comp (hv i)).add
      (hu.mul ((D i).valid.atom_measurable.comp (hv i)))) hr
  have hpass : MeasurableSet {x | (planAt π.plans (v x) (c x) i j).Passes
      (u x) (v x i) (c x j)} := by
    simp only [π.planAt_eq, RankPlan.Passes, FeasibleRank.toPlan]
    exact hpositive.inter (hhigh.union (hzero.inter htie))
  simp only [RankPolicy.rule, mem_trades]
  exact (chosen_reports_measurable F p hp hv hc i j).inter hpass

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators

/-! Critical payments can be tested by countably many counterfactual
reports. These tests use the entire nonnegative real report domain. -/

variable {B S : Type*} [DecidableEq B] [DecidableEq S]
variable {A : TradeRule B S}

theorem critical_charge_lt_iff (hm : MonotoneTrade A)
    (v : B → ℝ) (c : S → ℝ) (i : B) (d : ℝ) :
    (critical A).charge v c i < d ↔
      (¬ UsesBuyer (A v c) i ∧ 0 < d) ∨
      (UsesBuyer (A v c) i ∧ ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (r : ℝ) < d ∧
        UsesBuyer (A (Function.update v i (r : ℝ)) c) i) := by
  by_cases hw : UsesBuyer (A v c) i
  · let W := winningValues A v c i
    have hne : W.Nonempty :=
      ⟨max (v i) 0, le_max_right _ _, hm.buyer v c i _ (le_max_left _ _) hw⟩
    have hb : BddBelow W := ⟨0, fun _ hx => hx.1⟩
    have hprice : (critical A).charge v c i = sInf W := if_pos hw
    rw [hprice]
    constructor
    · intro hlt
      obtain ⟨r, hlo, hhi⟩ := exists_rat_btwn hlt
      have hn : 0 ≤ sInf W := le_csInf hne (fun _ hx => hx.1)
      refine Or.inr ⟨hw, r, le_trans hn hlo.le, hhi, ?_⟩
      by_contra hlose
      apply (not_le_of_gt hlo)
      apply le_csInf hne
      intro x hx
      apply le_of_not_gt
      intro hxr
      have hwin := hm.buyer (Function.update v i x) c i (r : ℝ)
        (by rw [Function.update_self]; exact hxr.le) hx.2
      rw [report_overwrite] at hwin
      exact hlose hwin
    · rintro (⟨hno, _⟩ | ⟨_, r, hr, hrd, hwin⟩)
      · exact (hno hw).elim
      · have hmem : (r : ℝ) ∈ W := ⟨hr, hwin⟩
        exact lt_of_le_of_lt (csInf_le hb hmem) hrd
  · simp [critical, hw]

theorem winningCosts_sup_nonneg (hm : MonotoneTrade A)
    (v : B → ℝ) (c : S → ℝ) (j : S) :
    0 ≤ sSup (winningCosts A v c j) := by
  by_cases hne : (winningCosts A v c j).Nonempty
  · obtain ⟨q, hq⟩ := hne
    exact le_trans hq.1 (le_csSup (hm.bounded v c j) hq)
  · have he : winningCosts A v c j = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun q hq => hne ⟨q, hq⟩)
    rw [he, Real.sSup_empty]

theorem critical_receipt_gt_iff (hm : MonotoneTrade A)
    (v : B → ℝ) (c : S → ℝ) (j : S) (d : ℝ) :
    d < (critical A).receipt v c j ↔
      d < 0 ∨ (UsesSeller (A v c) j ∧ ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ d < (r : ℝ) ∧
        UsesSeller (A v (Function.update c j (r : ℝ))) j) := by
  by_cases hw : UsesSeller (A v c) j
  · let W := winningCosts A v c j
    have hb : BddAbove W := hm.bounded v c j
    have hprice : (critical A).receipt v c j = sSup W := if_pos hw
    rw [hprice]
    constructor
    · intro hlt
      rcases lt_or_ge d 0 with hd | hd
      · exact Or.inl hd
      have hne : W.Nonempty := by
        by_contra hn
        have he : W = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          (fun q hq => hn ⟨q, hq⟩)
        rw [he, Real.sSup_empty] at hlt
        exact (not_lt_of_ge hd) hlt
      obtain ⟨r, hlo, hhi⟩ := exists_rat_btwn hlt
      have hr := le_trans hd hlo.le
      refine Or.inr ⟨hw, r, hr, hlo, ?_⟩
      by_contra hlose
      apply (not_le_of_gt hhi)
      apply csSup_le hne
      intro q hq
      apply le_of_not_gt
      intro hrq
      have hwin := hm.seller v (Function.update c j q) j (r : ℝ) hr
        (by rw [Function.update_self]; exact hrq.le) hq.2
      rw [report_overwrite] at hwin
      exact hlose hwin
    · rintro (hd | ⟨_, r, hr, hdr, hwin⟩)
      · exact lt_of_lt_of_le hd (winningCosts_sup_nonneg hm v c j)
      · have hmem : (r : ℝ) ∈ W := ⟨hr, hwin⟩
        exact lt_of_lt_of_le hdr (le_csSup hb hmem)
  · simp [critical, hw]

theorem critical_charge_bounds (hm : MonotoneTrade A)
    (v : B → ℝ) (c : S → ℝ) (i : B) :
    0 ≤ (critical A).charge v c i ∧ (critical A).charge v c i ≤ ‖v i‖ := by
  by_cases hw : UsesBuyer (A v c) i
  · have hmem : ‖v i‖ ∈ winningValues A v c i := by
      refine ⟨norm_nonneg _, hm.buyer v c i _ ?_ hw⟩
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    have hb : BddBelow (winningValues A v c i) := ⟨0, fun _ hx => hx.1⟩
    have he : (critical A).charge v c i = sInf (winningValues A v c i) := if_pos hw
    rw [he]
    exact ⟨le_csInf ⟨_, hmem⟩ (fun _ hx => hx.1), csInf_le hb hmem⟩
  · simp [critical, hw]

variable [Fintype B] [Fintype S]
variable {F : Family B S} {p : Allocation B S → ℕ} {D : B → BuyerPrior}

theorem RankPolicy.receipt_bounds (π : RankPolicy F p D) (hp : Function.Injective p)
    (u : ℝ) (v : B → ℝ) (c : S → ℝ) (j : S) :
    0 ≤ (π.direct u).receipt v c j ∧
      (π.direct u).receipt v c j ≤ ∑ i : B, ‖v i‖ := by
  have hsum : 0 ≤ ∑ i : B, ‖v i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  by_cases hw : UsesSeller (π.rule u v c) j
  · have he : (π.direct u).receipt v c j = sSup (winningCosts (π.rule u) v c j) :=
      if_pos hw
    rw [he]
    refine ⟨winningCosts_sup_nonneg (π.monotone hp u) v c j, ?_⟩
    obtain ⟨i, hij⟩ := hw
    have hpart : ‖v i‖ ≤ ∑ k : B, ‖v k‖ :=
      Finset.single_le_sum (f := fun k => ‖v k‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    by_cases hne : (winningCosts (π.rule u) v c j).Nonempty
    · apply csSup_le hne
      intro q hq
      have htrade : (i, j) ∈ trades F p π.plans (fun _ _ => u) v c := hij
      have hle := winning_cost_le_partner hp htrade q hq
      refine le_trans hle (le_trans ?_ hpart)
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    · have hem : winningCosts (π.rule u) v c j = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun q hq => hne ⟨q, hq⟩)
      rw [hem, Real.sSup_empty]
      exact hsum
  · have he : (π.direct u).receipt v c j = 0 := if_neg hw
    rw [he]
    exact ⟨le_rfl, hsum⟩

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators

/-! Measurability of critical transfers under arbitrary measurable changes
of the report profile and seed. -/

variable {B S X : Type*} [DecidableEq B] [DecidableEq S]
  [Fintype B] [Fintype S] [MeasurableSpace X]
variable {A : X → TradeRule B S} {v : X → B → ℝ} {c : X → S → ℝ}

theorem TradeMeasurable.buyer_event (hA : TradeMeasurable A)
    (hv : MeasurableCoords v) (hc : MeasurableCoords c) (i : B) :
    MeasurableSet {x | UsesBuyer (A x (v x) (c x)) i} := by
  exact measurable_countable_some (fun x j => (i, j) ∈ A x (v x) (c x))
    (fun j => hA v c hv hc i j)

theorem TradeMeasurable.seller_event (hA : TradeMeasurable A)
    (hv : MeasurableCoords v) (hc : MeasurableCoords c) (j : S) :
    MeasurableSet {x | UsesSeller (A x (v x) (c x)) j} := by
  exact measurable_countable_some (fun x i => (i, j) ∈ A x (v x) (c x))
    (fun i => hA v c hv hc i j)

theorem TradeMeasurable.charge (hA : TradeMeasurable A)
    (hmono : ∀ x, MonotoneTrade (A x))
    (hv : MeasurableCoords v) (hc : MeasurableCoords c) (i : B) :
    Measurable (fun x => (critical (A x)).charge (v x) (c x) i) := by
  apply measurable_of_Iio
  intro d
  let W := fun x => UsesBuyer (A x (v x) (c x)) i
  let P := fun x (r : ℚ) => 0 ≤ (r : ℝ) ∧ (r : ℝ) < d ∧
    UsesBuyer (A x (Function.update (v x) i (r : ℝ)) (c x)) i
  have hw : MeasurableSet {x | W x} := hA.buyer_event hv hc i
  have hP (r : ℚ) : MeasurableSet {x | P x r} := by
    have hv' := hv.changed i (r := fun _ => (r : ℝ)) measurable_const
    exact (measurable_constant_truth (X := X) (0 ≤ (r : ℝ))).inter
      ((measurable_constant_truth (X := X) ((r : ℝ) < d)).inter
        (hA.buyer_event hv' hc i))
  have he : {x | (critical (A x)).charge (v x) (c x) i < d} =
      ({x | W x}ᶜ ∩ {_x : X | 0 < d}) ∪
      ({x | W x} ∩ {x | ∃ r : ℚ, P x r}) := by
    apply Set.ext
    intro x
    exact critical_charge_lt_iff (hmono x) (v x) (c x) i d
  change MeasurableSet {x | (critical (A x)).charge (v x) (c x) i < d}
  rw [he]
  exact (hw.compl.inter (measurable_constant_truth (X := X) (0 < d))).union
    (hw.inter (measurable_countable_some P hP))

theorem TradeMeasurable.receipt (hA : TradeMeasurable A)
    (hmono : ∀ x, MonotoneTrade (A x))
    (hv : MeasurableCoords v) (hc : MeasurableCoords c) (j : S) :
    Measurable (fun x => (critical (A x)).receipt (v x) (c x) j) := by
  apply measurable_of_Ioi
  intro d
  let W := fun x => UsesSeller (A x (v x) (c x)) j
  let P := fun x (r : ℚ) => 0 ≤ (r : ℝ) ∧ d < (r : ℝ) ∧
    UsesSeller (A x (v x) (Function.update (c x) j (r : ℝ))) j
  have hw : MeasurableSet {x | W x} := hA.seller_event hv hc j
  have hP (r : ℚ) : MeasurableSet {x | P x r} := by
    have hc' := hc.changed j (r := fun _ => (r : ℝ)) measurable_const
    exact (measurable_constant_truth (X := X) (0 ≤ (r : ℝ))).inter
      ((measurable_constant_truth (X := X) (d < (r : ℝ))).inter
        (hA.seller_event hv hc' j))
  have he : {x | d < (critical (A x)).receipt (v x) (c x) j} =
      {_x : X | d < 0} ∪ ({x | W x} ∩ {x | ∃ r : ℚ, P x r}) := by
    apply Set.ext
    intro x
    exact critical_receipt_gt_iff (hmono x) (v x) (c x) j d
  change MeasurableSet {x | d < (critical (A x)).receipt (v x) (c x) j}
  rw [he]
  exact (measurable_constant_truth (X := X) (d < 0)).union
    (hw.inter (measurable_countable_some P hP))

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators

/-! Integrability of transfers and market accounting. All bounds use
only the first moments of the original reports. -/

variable {X I B S : Type*} [MeasurableSpace X] {ρ : Measure X}

def IntegrableCoords (ρ : Measure X) (f : X → I → ℝ) : Prop :=
  ∀ i, Integrable (fun x => f x i) ρ

variable [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S]
variable {F : Family B S} {p : Allocation B S → ℕ} {D : B → BuyerPrior}
variable {v : X → B → ℝ} {c : X → S → ℝ} {u : X → ℝ}

theorem RankPolicy.charge_integrable (π : RankPolicy F p D)
    (hp : Function.Injective p) (hu : Measurable u)
    (hv : MeasurableCoords v) (hc : MeasurableCoords c)
    (hi : IntegrableCoords ρ v) (i : B) :
    Integrable (fun x => (π.direct (u x)).charge (v x) (c x) i) ρ := by
  have hm := (π.rule_measurable hp hu).charge
    (fun x => π.monotone hp (u x)) hv hc i
  refine Integrable.mono' (hi i).norm hm.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  have hb := critical_charge_bounds (π.monotone hp (u x)) (v x) (c x) i
  change ‖(critical (π.rule (u x))).charge (v x) (c x) i‖ ≤ ‖v x i‖
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

theorem RankPolicy.receipt_integrable (π : RankPolicy F p D)
    (hp : Function.Injective p) (hu : Measurable u)
    (hv : MeasurableCoords v) (hc : MeasurableCoords c)
    (hi : IntegrableCoords ρ v) (j : S) :
    Integrable (fun x => (π.direct (u x)).receipt (v x) (c x) j) ρ := by
  have hm := (π.rule_measurable hp hu).receipt
    (fun x => π.monotone hp (u x)) hv hc j
  have hs : Integrable (fun x => ∑ i : B, ‖v x i‖) ρ :=
    integrable_finite_real_sum Finset.univ (fun i x => ‖v x i‖) (fun i => (hi i).norm)
  refine Integrable.mono' hs hm.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  have hb := π.receipt_bounds hp (u x) (v x) (c x) j
  change ‖(π.direct (u x)).receipt (v x) (c x) j‖ ≤ ∑ i : B, ‖v x i‖
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

theorem RankPolicy.net_integrable (π : RankPolicy F p D)
    (hp : Function.Injective p) (hu : Measurable u)
    (hv : MeasurableCoords v) (hc : MeasurableCoords c)
    (hi : IntegrableCoords ρ v) :
    Integrable (fun x => (π.direct (u x)).netReceipts (v x) (c x)) ρ := by
  have hb := integrable_finite_real_sum Finset.univ
    (fun i x => (π.direct (u x)).charge (v x) (c x) i)
    (π.charge_integrable hp hu hv hc hi)
  have hs := integrable_finite_real_sum Finset.univ
    (fun j x => (π.direct (u x)).receipt (v x) (c x) j)
    (π.receipt_integrable hp hu hv hc hi)
  exact hb.sub hs

theorem measurable_onEdge {m : X → Allocation B S} {i : B} {j : S} {f : X → ℝ}
    (he : MeasurableSet {x | (i, j) ∈ m x}) (hf : Measurable f) :
    Measurable (fun x => onEdge (m x) i j (f x)) := by
  unfold onEdge
  exact Measurable.ite he hf measurable_const

theorem integrable_onEdge {m : X → Allocation B S} {i : B} {j : S} {f : X → ℝ}
    (he : MeasurableSet {x | (i, j) ∈ m x}) (hf : Integrable f ρ) :
    Integrable (fun x => onEdge (m x) i j (f x)) ρ := by
  have hid : (fun x => onEdge (m x) i j (f x)) =
      {x | (i, j) ∈ m x}.indicator f := by
    funext x
    by_cases h : (i, j) ∈ m x <;> simp [onEdge, h]
  rw [hid]
  exact real_indicator_integrable he hf

theorem welfare_integrable_of_edges {m : X → Allocation B S}
    (he : ∀ i j, MeasurableSet {x | (i, j) ∈ m x})
    (hv : IntegrableCoords ρ v) (hc : IntegrableCoords ρ c) :
    Integrable (fun x => welfare (v x) (c x) (m x)) ρ := by
  have hgain : Integrable (fun x => ∑ i : B, ∑ j : S,
      onEdge (m x) i j (v x i - c x j)) ρ := by
    refine integrable_finite_real_sum Finset.univ
      (fun i x => ∑ j : S, onEdge (m x) i j (v x i - c x j)) ?_
    intro i
    exact integrable_finite_real_sum Finset.univ
      (fun j x => onEdge (m x) i j (v x i - c x j))
      (fun j => integrable_onEdge (he i j) ((hv i).sub (hc j)))
  simp only [sum_onEdge_gain] at hgain
  have hend := integrable_finite_real_sum Finset.univ (fun j x => c x j) hc
  exact hend.add hgain

theorem RankPolicy.edge_measurable (π : RankPolicy F p D)
    (hp : Function.Injective p) (hu : Measurable u)
    (hv : MeasurableCoords v) (hc : MeasurableCoords c)
    (t a : ℝ) (i : B) (j : S) :
    Measurable (fun x => edgeScore F p (π.rule (u x)) t a (v x) (c x) i j) := by
  have hA := π.rule_measurable hp hu
  have he := hA v c hv hc i j
  have hm := fun x => π.monotone hp (u x)
  have hb := hA.charge hm hv hc i
  have hs := hA.receipt hm hv hc j
  have hbal := (measurable_onEdge he hb).sub (measurable_onEdge he hs)
  have hdiff := (hv i).sub (hc j)
  have hzero := chosen_reports_measurable F p hp hv
    (hc.changed j (r := fun _ => 0) measurable_const) i j
  have hnow := chosen_reports_measurable F p hp hv hc i j
  have h₁ := measurable_onEdge he hdiff
  have h₃ := measurable_onEdge hzero (hc j)
  have h₄ := measurable_onEdge hnow hdiff
  unfold edgeScore
  exact (((measurable_const.mul h₁).add (measurable_const.mul hbal)).add
    (measurable_const.mul h₃)).sub (measurable_const.mul h₄)

theorem RankPolicy.edge_integrable (π : RankPolicy F p D)
    (hp : Function.Injective p) (hu : Measurable u)
    (hv : MeasurableCoords v) (hc : MeasurableCoords c)
    (hvi : IntegrableCoords ρ v) (hci : IntegrableCoords ρ c)
    (t a : ℝ) (i : B) (j : S) :
    Integrable (fun x => edgeScore F p (π.rule (u x)) t a (v x) (c x) i j) ρ := by
  have he := π.rule_measurable hp hu v c hv hc i j
  have hb := π.charge_integrable hp hu hv hc hvi i
  have hs := π.receipt_integrable hp hu hv hc hvi j
  have hbal := (integrable_onEdge he hb).sub (integrable_onEdge he hs)
  have hdiff := (hvi i).sub (hci j)
  have hzero := chosen_reports_measurable F p hp hv
    (hc.changed j (r := fun _ => 0) measurable_const) i j
  have hnow := chosen_reports_measurable F p hp hv hc i j
  have h₁ := (integrable_onEdge he hdiff).const_mul (1 - t)
  have h₂ := hbal.const_mul t
  have h₃ := (integrable_onEdge hzero (hci j)).const_mul ((1 - t) * (1 - a))
  have h₄ := (integrable_onEdge hnow hdiff).const_mul ((1 - t) * a)
  exact ((h₁.add h₂).add h₃).sub h₄

/-- With integrable report coordinates, the market accounting inequality
requires only the signs of the unconditional edge expectations. -/
theorem RankPolicy.weighted_accounting (π : RankPolicy F p D)
    (hp : Function.Injective p) (hu : Measurable u)
    (hv : MeasurableCoords v) (hc : MeasurableCoords c)
    (hvi : IntegrableCoords ρ v) (hci : IntegrableCoords ρ c)
    (hn : ∀ᵐ x ∂ρ, ∀ j, 0 ≤ c x j)
    {t a : ℝ} (ht : t ≤ 1) (ha : a ≤ 1)
    (he : ∀ i j, 0 ≤ ∫ x, edgeScore F p (π.rule (u x)) t a (v x) (c x) i j ∂ρ) :
    0 ≤ (1 - t) *
      ((∫ x, welfare (v x) (c x) (π.rule (u x) (v x) (c x)) ∂ρ) -
        a * (∫ x, welfare (v x) (c x) (chosen F p (v x) (c x)) ∂ρ)) +
      t * (∫ x, (π.direct (u x)).netReceipts (v x) (c x) ∂ρ) := by
  have hw := welfare_integrable_of_edges
    (m := fun x => π.rule (u x) (v x) (c x))
    (π.rule_measurable hp hu v c hv hc) hvi hci
  have hf := welfare_integrable_of_edges
    (m := fun x => chosen F p (v x) (c x))
    (chosen_reports_measurable F p hp hv hc) hvi hci
  have hr := π.net_integrable hp hu hv hc hvi
  refine expected_edge_accounting F p (fun x => π.rule (u x)) v c ht ha
    ?_ hw hf hr ?_
  · apply hn.mono
    intro x hx
    exact ⟨(π.truthful hp (u x)).1 (v x) (c x), hx⟩
  · intro i j
    exact ⟨π.edge_integrable hp hu hv hc hvi hci t a i j, he i j⟩

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators

/-! Independence by replacement of one coordinate with a fresh draw.
The identity is imposed on all nonnegative measurable test functions.
Below it is related to the product law of the hidden profile and the
agent's own type. -/

variable {X : Type*} [MeasurableSpace X]
variable {ρ : Measure X} {ν κ : Measure ℝ} {T U : X → ℝ → X}

def StableDraw (ρ : Measure X) (ν : Measure ℝ) (T : X → ℝ → X) : Prop :=
  ∀ f : X → ℝ≥0∞, Measurable f →
    (∫⁻ x, f x ∂ρ) = ∫⁻ x, (∫⁻ y, f (T x y) ∂ν) ∂ρ

def redrawLaw (ρ : Measure X) (ν : Measure ℝ) (T : X → ℝ → X) : Measure X :=
  (ρ.prod ν).map (fun w => T w.1 w.2)

theorem measure_eq_of_nonnegative_tests {α : Type*} [MeasurableSpace α]
    {μ η : Measure α} (h : ∀ f : α → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂μ) = ∫⁻ x, f x ∂η) : μ = η := by
  apply Measure.ext
  intro A hA
  have he := h (A.indicator (fun _ => 1)) (measurable_const.indicator hA)
  rw [lintegral_indicator hA, lintegral_indicator hA,
    lintegral_const, lintegral_const, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, one_mul, one_mul] at he
  exact he

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]

theorem redrawLaw_probability
    (hT : Measurable (fun w : X × ℝ => T w.1 w.2)) :
    IsProbabilityMeasure (redrawLaw ρ ν T) := by
  refine ⟨?_⟩
  rw [redrawLaw, Measure.map_apply hT MeasurableSet.univ]
  simp

theorem redrawLaw_lintegral
    (hT : Measurable (fun w : X × ℝ => T w.1 w.2))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂redrawLaw ρ ν T) =
      ∫⁻ x, (∫⁻ y, f (T x y) ∂ν) ∂ρ := by
  rw [redrawLaw, lintegral_map hf hT]
  exact lintegral_prod _ (hf.comp hT).aemeasurable

theorem stableDraw_iff_product {g : X → ℝ}
    (hT : Measurable (fun w : X × ℝ => T w.1 w.2)) (hg : Measurable g)
    (hread : ∀ x y, g (T x y) = y)
    (hover : ∀ x y z, T (T x y) z = T x z)
    (hself : ∀ x, T x (g x) = x) :
    StableDraw ρ ν T ↔
      ρ.map (fun x => (T x 0, g x)) = (ρ.map (fun x => T x 0)).prod ν := by
  have hm : Measurable (fun x : X => T x 0) :=
    hT.comp (measurable_id.prodMk measurable_const)
  have hp : Measurable (fun x : X => (T x 0, g x)) := hm.prodMk hg
  haveI : IsProbabilityMeasure (ρ.map (fun x => T x 0)) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp
  have hprod (f : X × ℝ → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ w, f w ∂((ρ.map (fun x => T x 0)).prod ν)) =
        ∫⁻ x, (∫⁻ y, f (T x 0, y) ∂ν) ∂ρ := by
    rw [lintegral_prod _ hf.aemeasurable,
      lintegral_map hf.lintegral_prod_right' hm]
  constructor
  · intro h
    apply measure_eq_of_nonnegative_tests
    intro f hf
    have hm' : Measurable (fun x : X => f (T x 0, g x)) := hf.comp hp
    rw [lintegral_map hf hp, h (fun x => f (T x 0, g x)) hm', hprod f hf]
    simp only [hover, hread]
  · intro h f hf
    have hm' : Measurable (fun w : X × ℝ => f (T w.1 w.2)) := hf.comp hT
    have he := hprod (fun w => f (T w.1 w.2)) hm'
    rw [← h, lintegral_map hm' hp] at he
    simpa only [hover, hself] using he

theorem StableDraw.marginal (h : StableDraw ρ ν T) {g : X → ℝ}
    (hg : Measurable g) (hread : ∀ x y, g (T x y) = y) : ρ.map g = ν := by
  apply measure_eq_of_nonnegative_tests
  intro f hf
  have hm' : Measurable (fun x : X => f (g x)) := hf.comp hg
  rw [lintegral_map hf hg, h (fun x => f (g x)) hm']
  simp only [hread, lintegral_const, measure_univ, mul_one]

theorem stableDraw_redraw
    (hT : Measurable (fun w : X × ℝ => T w.1 w.2))
    (hover : ∀ x y z, T (T x y) z = T x z) :
    StableDraw (redrawLaw ρ ν T) ν T := by
  intro f hf
  have hm : Measurable (fun x => ∫⁻ y, f (T x y) ∂ν) :=
    (hf.comp hT).lintegral_prod_right'
  rw [redrawLaw_lintegral hT hf, redrawLaw_lintegral hT hm]
  simp only [hover, lintegral_const, measure_univ, mul_one]

/-- Updating another coordinate preserves every previously established
independence identity. The two fresh draws are exchanged by Tonelli. -/
theorem StableDraw.after (h : StableDraw ρ ν T)
    (hT : Measurable (fun w : X × ℝ => T w.1 w.2))
    (hU : Measurable (fun w : X × ℝ => U w.1 w.2))
    (hcomm : ∀ x a b, T (U x b) a = U (T x a) b) :
    StableDraw (redrawLaw ρ κ U) ν T := by
  intro f hf
  have hmT : Measurable (fun x => ∫⁻ y, f (T x y) ∂ν) :=
    (hf.comp hT).lintegral_prod_right'
  have hmU : Measurable (fun x => ∫⁻ y, f (U x y) ∂κ) :=
    (hf.comp hU).lintegral_prod_right'
  rw [redrawLaw_lintegral hU hf, h _ hmU, redrawLaw_lintegral hU hmT]
  apply lintegral_congr_ae
  apply Eventually.of_forall
  intro x
  let g : ℝ × ℝ → ℝ≥0∞ := fun w => f (U (T x w.1) w.2)
  have hx : Measurable (fun w : ℝ × ℝ => T x w.1) :=
    hT.comp (measurable_const.prodMk measurable_fst)
  have hg : Measurable g := hf.comp (hU.comp (hx.prodMk measurable_snd))
  calc
    _ = ∫⁻ w, g w ∂(ν.prod κ) := (lintegral_prod _ hg.aemeasurable).symm
    _ = ∫⁻ b, (∫⁻ a, g (a, b) ∂ν) ∂κ :=
      lintegral_prod_symm _ hg.aemeasurable
    _ = _ := by simp only [g, hcomm]

/-- Finite construction of independent draws, starting from any probability
law. The additional predicate can record previously sampled agents. -/
theorem stableDraws_finset {ι : Type*} (s : Finset ι)
    (laws : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (laws i)]
    (put : ι → X → ℝ → X)
    (hm : ∀ i, Measurable (fun w : X × ℝ => put i w.1 w.2))
    (hover : ∀ i x a b, put i (put i x a) b = put i x b)
    (hcomm : ∀ i j, i ≠ j → ∀ x a b, put i (put j x b) a = put j (put i x a) b)
    (P : Measure X → Prop)
    (hstep : ∀ i, ∀ τ : Measure X, IsProbabilityMeasure τ → P τ →
      P (redrawLaw τ (laws i) (put i)))
    (base : Measure X) [IsProbabilityMeasure base] (hbase : P base) :
    ∃ τ : Measure X, IsProbabilityMeasure τ ∧ P τ ∧
      ∀ i ∈ s, StableDraw τ (laws i) (put i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨base, inferInstance, hbase, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨τ, hτ, hP, hs⟩ := ih
    letI : IsProbabilityMeasure τ := hτ
    refine ⟨redrawLaw τ (laws i) (put i), redrawLaw_probability (hm i),
      hstep i τ hτ hP, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hj
    · subst j
      exact stableDraw_redraw (hm i) (hover i)
    · have hne : j ≠ i := by
        intro he
        subst j
        exact hi hj
      exact (hs j hj).after (hm j) (hm i) (hcomm j i hne)

theorem valueLaw_of_marginal {g : X → ℝ} (hg : Measurable g)
    (he : ρ.map g = ν) (hv : ValueLaw ν id) : ValueLaw ρ g := by
  refine ⟨hg, ?_, ?_⟩
  · have hn : Measurable (fun r : ℝ => ‖r‖ₑ) := by
      have hm' : Measurable (fun r : ℝ => ENNReal.ofReal ‖r‖) :=
        (measurable_id : Measurable (id : ℝ → ℝ)).norm.ennreal_ofReal
      simpa only [ofReal_norm_eq_enorm] using hm'
    have hf : (∫⁻ r : ℝ, ‖r‖ₑ ∂ν) < ⊤ := hv.integrable.hasFiniteIntegral
    rw [← he, lintegral_map hn hg] at hf
    exact ⟨hg.aestronglyMeasurable, hf⟩
  · have hn := ae_iff.mp hv.nonneg
    have hm : MeasurableSet {r : ℝ | ¬ 0 ≤ id r} := by
      have hpos : MeasurableSet {r : ℝ | 0 ≤ id r} :=
        measurableSet_le measurable_const measurable_id
      exact hpos.compl
    rw [← he, Measure.map_apply hg hm] at hn
    exact ae_iff.mpr hn

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators

/-! A finite market with arbitrary independent seller laws. All priors
are on the original real type space. The zero report is available even
when it is outside the support of the corresponding prior. -/

structure SellerPrior where
  law : Measure ℝ
  probability : IsProbabilityMeasure law
  valid : ValueLaw law id

instance SellerPrior.isProbability (C : SellerPrior) : IsProbabilityMeasure C.law :=
  C.probability

abbrev Profile (B S : Type*) := (B → ℝ) × (S → ℝ)

abbrev MarketSample (B S : Type*) := Profile B S × ℝ

variable {B S : Type*} [DecidableEq B] [DecidableEq S]

def redrawBuyer (i : B) (x : Profile B S) (r : ℝ) : Profile B S :=
  (Function.update x.1 i r, x.2)

def redrawSeller (j : S) (x : Profile B S) (r : ℝ) : Profile B S :=
  (x.1, Function.update x.2 j r)

theorem profile_buyers_measurable : MeasurableCoords (fun x : Profile B S => x.1) :=
  fun i => (measurable_pi_apply i).comp measurable_fst

theorem profile_sellers_measurable : MeasurableCoords (fun x : Profile B S => x.2) :=
  fun j => (measurable_pi_apply j).comp measurable_snd

theorem sample_buyers_measurable :
    MeasurableCoords (fun w : MarketSample B S => w.1.1) :=
  fun i => (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)

theorem sample_sellers_measurable :
    MeasurableCoords (fun w : MarketSample B S => w.1.2) :=
  fun j => (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

theorem redrawBuyer_measurable (i : B) :
    Measurable (fun w : Profile B S × ℝ => redrawBuyer i w.1 w.2) := by
  have hv : MeasurableCoords (fun w : Profile B S × ℝ => w.1.1) :=
    sample_buyers_measurable
  have hv' : Measurable (fun w : Profile B S × ℝ => Function.update w.1.1 i w.2) :=
    measurable_pi_iff.mpr (hv.changed i measurable_snd)
  exact hv'.prodMk (measurable_snd.comp measurable_fst)

theorem redrawSeller_measurable (j : S) :
    Measurable (fun w : Profile B S × ℝ => redrawSeller j w.1 w.2) := by
  have hc : MeasurableCoords (fun w : Profile B S × ℝ => w.1.2) :=
    sample_sellers_measurable
  have hc' : Measurable (fun w : Profile B S × ℝ => Function.update w.1.2 j w.2) :=
    measurable_pi_iff.mpr (hc.changed j measurable_snd)
  exact (measurable_fst.comp measurable_fst).prodMk hc'

theorem distinct_report_updates {I : Type*} [DecidableEq I]
    {i j : I} (hij : i ≠ j) (v : I → ℝ) (a b : ℝ) :
    Function.update (Function.update v j b) i a =
      Function.update (Function.update v i a) j b := by
  funext k
  by_cases hki : k = i
  · subst k
    simp only [Function.update_self, Function.update_of_ne hij]
  · by_cases hkj : k = j
    · subst k
      simp only [Function.update_self, Function.update_of_ne hki]
    · simp only [Function.update_of_ne hki, Function.update_of_ne hkj]

structure MarketLaw (D : B → BuyerPrior) (C : S → SellerPrior) where
  joint : Measure (Profile B S)
  probability : IsProbabilityMeasure joint
  buyer : ∀ i, StableDraw joint (D i).law (redrawBuyer i)
  seller : ∀ j, StableDraw joint (C j).law (redrawSeller j)

variable {D : B → BuyerPrior} {C : S → SellerPrior}

instance MarketLaw.isProbability (L : MarketLaw D C) : IsProbabilityMeasure L.joint :=
  L.probability

theorem MarketLaw.buyer_product (L : MarketLaw D C) (i : B) :
    L.joint.map (fun x => (redrawBuyer i x 0, x.1 i)) =
      (L.joint.map (fun x => redrawBuyer i x 0)).prod (D i).law := by
  apply (stableDraw_iff_product (T := redrawBuyer i) (g := fun x : Profile B S => x.1 i)
    (redrawBuyer_measurable i) (profile_buyers_measurable i) ?_ ?_ ?_).mp (L.buyer i)
  · intro x y
    simp [redrawBuyer]
  · intro x y z
    simp only [redrawBuyer, report_overwrite]
  · intro x
    simp only [redrawBuyer, report_self, Prod.mk.eta]

theorem MarketLaw.seller_product (L : MarketLaw D C) (j : S) :
    L.joint.map (fun x => (redrawSeller j x 0, x.2 j)) =
      (L.joint.map (fun x => redrawSeller j x 0)).prod (C j).law := by
  apply (stableDraw_iff_product (T := redrawSeller j) (g := fun x : Profile B S => x.2 j)
    (redrawSeller_measurable j) (profile_sellers_measurable j) ?_ ?_ ?_).mp (L.seller j)
  · intro x y
    simp [redrawSeller]
  · intro x y z
    simp only [redrawSeller, report_overwrite]
  · intro x
    simp only [redrawSeller, report_self, Prod.mk.eta]

theorem MarketLaw.buyer_marginal (L : MarketLaw D C) (i : B) :
    L.joint.map (fun x => x.1 i) = (D i).law := by
  apply (L.buyer i).marginal (profile_buyers_measurable i)
  intro x y
  simp [redrawBuyer]

theorem MarketLaw.seller_marginal (L : MarketLaw D C) (j : S) :
    L.joint.map (fun x => x.2 j) = (C j).law := by
  apply (L.seller j).marginal (profile_sellers_measurable j)
  intro x y
  simp [redrawSeller]

theorem MarketLaw.buyer_values (L : MarketLaw D C) (i : B) :
    ValueLaw L.joint (fun x => x.1 i) :=
  valueLaw_of_marginal (profile_buyers_measurable i) (L.buyer_marginal i) (D i).valid

theorem MarketLaw.seller_values (L : MarketLaw D C) (j : S) :
    ValueLaw L.joint (fun x => x.2 j) :=
  valueLaw_of_marginal (profile_sellers_measurable j) (L.seller_marginal j) (C j).valid

/-- Independent market laws exist for every collection of the stated
priors, with no nonemptiness condition on either side of the market. -/
theorem MarketLaw.exists_for [Fintype B] [Fintype S]
    (D : B → BuyerPrior) (C : S → SellerPrior) : Nonempty (MarketLaw D C) := by
  have hb : ∃ ρ : Measure (Profile B S), IsProbabilityMeasure ρ ∧ True ∧
      ∀ i ∈ (Finset.univ : Finset B), StableDraw ρ (D i).law (redrawBuyer i) := by
    refine stableDraws_finset Finset.univ (fun i => (D i).law)
      (fun i => redrawBuyer (S := S) i) (fun i => redrawBuyer_measurable i)
      ?_ ?_ (fun _ => True) ?_ (Measure.dirac (0 : Profile B S)) trivial
    · intro i x a b
      simp only [redrawBuyer, report_overwrite]
    · intro i j hij x a b
      simp only [redrawBuyer, distinct_report_updates hij]
    · exact fun _ _ _ _ => trivial
  obtain ⟨ρ, hρ, _, hbuyers⟩ := hb
  letI : IsProbabilityMeasure ρ := hρ
  let P : Measure (Profile B S) → Prop := fun τ =>
    ∀ i, StableDraw τ (D i).law (redrawBuyer i)
  have hp : P ρ := fun i => hbuyers i (Finset.mem_univ i)
  have hstep (j : S) (τ : Measure (Profile B S)) (hτ : IsProbabilityMeasure τ)
      (h : P τ) : P (redrawLaw τ (C j).law (redrawSeller j)) := by
    letI : IsProbabilityMeasure τ := hτ
    intro i
    exact (h i).after (redrawBuyer_measurable i) (redrawSeller_measurable j)
      (fun _ _ _ => rfl)
  have hs : ∃ τ : Measure (Profile B S), IsProbabilityMeasure τ ∧ P τ ∧
      ∀ j ∈ (Finset.univ : Finset S), StableDraw τ (C j).law (redrawSeller j) := by
    refine stableDraws_finset Finset.univ (fun j => (C j).law)
      (fun j => redrawSeller (B := B) j) (fun j => redrawSeller_measurable j)
      ?_ ?_ P hstep ρ hp
    · intro j x a b
      simp only [redrawSeller, report_overwrite]
    · intro i j hij x a b
      simp only [redrawSeller, distinct_report_updates hij]
  obtain ⟨τ, hτ, hbuy, hsell⟩ := hs
  exact ⟨⟨τ, hτ, hbuy, fun j => hsell j (Finset.mem_univ j)⟩⟩

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators

/-! Integrating signed edge payoffs by resampling a buyer together with
an independent seed. Integrability of the two-variable sections is
retained explicitly throughout the argument. -/

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {T : X → ℝ → X}

theorem StableDraw.lintegral_seed (h : StableDraw ρ ν T)
    (hT : Measurable (fun w : X × ℝ => T w.1 w.2))
    {g : X × ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w, g w ∂(ρ.prod tieSeed)) =
      ∫⁻ x, (∫⁻ w, g (T x w.1, w.2) ∂(ν.prod tieSeed)) ∂ρ := by
  rw [lintegral_prod _ hg.aemeasurable, h _ hg.lintegral_prod_right']
  apply lintegral_congr_ae
  apply Eventually.of_forall
  intro x
  have hx : Measurable (fun w : ℝ × ℝ => T x w.1) :=
    hT.comp (measurable_const.prodMk measurable_fst)
  have hm : Measurable (fun w : ℝ × ℝ => g (T x w.1, w.2)) :=
    hg.comp (hx.prodMk measurable_snd)
  exact (lintegral_prod _ hm.aemeasurable).symm

theorem StableDraw.integral_seed (h : StableDraw ρ ν T)
    (hT : Measurable (fun w : X × ℝ => T w.1 w.2))
    {f : X × ℝ → ℝ} (hf : Measurable f) (hi : Integrable f (ρ.prod tieSeed))
    (hsec : ∀ᵐ x ∂ρ, Integrable (fun w => f (T x w.1, w.2)) (ν.prod tieSeed)) :
    Integrable (fun x => ∫ w, f (T x w.1, w.2) ∂(ν.prod tieSeed)) ρ ∧
    (∫ w, f w ∂(ρ.prod tieSeed)) =
      ∫ x, (∫ w, f (T x w.1, w.2) ∂(ν.prod tieSeed)) ∂ρ := by
  let A : X × (ℝ × ℝ) → X × ℝ := fun w => (T w.1 w.2.1, w.2.2)
  have hA : Measurable A :=
    (hT.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  refine real_signed_sections (ρ := ρ) (ν := ν.prod tieSeed)
    (F := f) (f := fun w => f (A w)) hi (hf.comp hA) hsec ?_
  intro k hk
  exact h.lintegral_seed hT (hk.comp hf)

theorem ValueLaw.with_independent {Z : Type*} [MeasurableSpace Z]
    {f : X → ℝ} (h : ValueLaw ρ f) (η : Measure Z) [IsProbabilityMeasure η] :
    ValueLaw (ρ.prod η) (fun w => f w.1) := by
  have hm : Measurable (fun w : X × Z => f w.1) := h.measurable.comp measurable_fst
  refine ⟨hm, (lift_independent η h.measurable h.integrable).1, ?_⟩
  have hpos : MeasurableSet {w : X × Z | 0 ≤ f w.1} :=
    measurableSet_le measurable_const hm
  have hbad : MeasurableSet {w : X × Z | ¬ 0 ≤ f w.1} := hpos.compl
  rw [ae_iff, Measure.prod_apply hbad]
  calc
    _ = ∫⁻ _x, (0 : ℝ≥0∞) ∂ρ := by
      apply lintegral_congr_ae
      apply h.nonneg.mono
      intro x hx
      have he : Prod.mk x ⁻¹' {w : X × Z | ¬ 0 ≤ f w.1} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hy hx
      change η (Prod.mk x ⁻¹' {w : X × Z | ¬ 0 ≤ f w.1}) = 0
      rw [he, measure_empty]
    _ = _ := by simp

theorem ValueLaw.with_seed {f : X → ℝ} (h : ValueLaw ρ f) :
    ValueLaw (ρ.prod tieSeed) (fun w => f w.1) := h.with_independent tieSeed

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators

/-! Market-wide expected welfare, including the retained endowments, and
expected net receipts under independent reports and randomization. -/

variable {B S : Type*} [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S]
variable {D : B → BuyerPrior} {C : S → SellerPrior}
variable {F : Family B S} {p : Allocation B S → ℕ}

def MarketLaw.seeded (L : MarketLaw D C) : Measure (MarketSample B S) :=
  L.joint.prod tieSeed

instance MarketLaw.seeded_probability (L : MarketLaw D C) :
    IsProbabilityMeasure L.seeded := by
  unfold MarketLaw.seeded
  infer_instance

def MarketLaw.firstBest (L : MarketLaw D C) (F : Family B S)
    (p : Allocation B S → ℕ) : ℝ :=
  ∫ x, welfare x.1 x.2 (chosen F p x.1 x.2) ∂L.joint

def MarketLaw.expectedWelfare (L : MarketLaw D C) (M : ℝ → Direct B S) : ℝ :=
  ∫ w, welfare w.1.1 w.1.2 ((M w.2).allocation w.1.1 w.1.2) ∂L.seeded

def MarketLaw.expectedNet (L : MarketLaw D C) (M : ℝ → Direct B S) : ℝ :=
  ∫ w, (M w.2).netReceipts w.1.1 w.1.2 ∂L.seeded

theorem MarketLaw.sample_buyer_integrable (L : MarketLaw D C) :
    IntegrableCoords L.seeded (fun w => w.1.1) := by
  intro i
  exact (L.buyer_values i).with_seed.integrable

theorem MarketLaw.sample_seller_integrable (L : MarketLaw D C) :
    IntegrableCoords L.seeded (fun w => w.1.2) := by
  intro j
  exact (L.seller_values j).with_seed.integrable

theorem MarketLaw.sample_seller_nonnegative (L : MarketLaw D C) :
    ∀ᵐ w ∂L.seeded, ∀ j, 0 ≤ w.1.2 j := by
  apply ae_all_iff.mpr
  intro j
  exact (L.seller_values j).with_seed.nonneg

theorem MarketLaw.firstBest_independent {Z : Type*} [MeasurableSpace Z]
    (L : MarketLaw D C) (η : Measure Z) [IsProbabilityMeasure η]
    (F : Family B S) (p : Allocation B S → ℕ) (hp : Function.Injective p) :
    (∫ w, welfare w.1.1 w.1.2 (chosen F p w.1.1 w.1.2) ∂(L.joint.prod η)) =
      L.firstBest F p := by
  let f : Profile B S → ℝ := fun x => welfare x.1 x.2 (chosen F p x.1 x.2)
  have hv : MeasurableCoords (fun x : Profile B S => x.1) := profile_buyers_measurable
  have hc : MeasurableCoords (fun x : Profile B S => x.2) := profile_sellers_measurable
  have he := chosen_reports_measurable F p hp hv hc
  have hi : Integrable f L.joint := welfare_integrable_of_edges
    (m := fun x : Profile B S => chosen F p x.1 x.2) he
    (fun i => (L.buyer_values i).integrable) (fun j => (L.seller_values j).integrable)
  have hg : Measurable (fun x : Profile B S => ∑ i : B, ∑ j : S,
      onEdge (chosen F p x.1 x.2) i j (x.1 i - x.2 j)) := by
    refine measurable_finite_real_sum Finset.univ
      (fun i (x : Profile B S) => ∑ j : S,
        onEdge (chosen F p x.1 x.2) i j (x.1 i - x.2 j)) ?_
    intro i
    exact measurable_finite_real_sum Finset.univ
      (fun j (x : Profile B S) => onEdge (chosen F p x.1 x.2) i j (x.1 i - x.2 j))
      (fun j => measurable_onEdge (he i j) ((hv i).sub (hc j)))
  simp only [sum_onEdge_gain] at hg
  have hend := measurable_finite_real_sum Finset.univ
    (fun j (x : Profile B S) => x.2 j) hc
  have hm : Measurable f := hend.add hg
  exact (lift_independent η hm hi).2

theorem MarketLaw.firstBest_seed (L : MarketLaw D C)
    (F : Family B S) (p : Allocation B S → ℕ) (hp : Function.Injective p) :
    (∫ w, welfare w.1.1 w.1.2 (chosen F p w.1.1 w.1.2) ∂L.seeded) =
      L.firstBest F p := L.firstBest_independent tieSeed F p hp

/-- Conditional edge inequalities imply their unconditional versions.
The seller report is held fixed inside the resampled buyer integral. -/
theorem RankPolicy.unconditional_edge (π : RankPolicy F p D)
    (L : MarketLaw D C) (hp : Function.Injective p) {t a : ℝ}
    (hmean : π.NonnegativeEdgeMeans t a) (i : B) (j : S) :
    0 ≤ ∫ w, edgeScore F p (π.rule w.2) t a w.1.1 w.1.2 i j ∂L.seeded := by
  let f : MarketSample B S → ℝ := fun w =>
    edgeScore F p (π.rule w.2) t a w.1.1 w.1.2 i j
  have hv : MeasurableCoords (fun w : MarketSample B S => w.1.1) :=
    sample_buyers_measurable
  have hc : MeasurableCoords (fun w : MarketSample B S => w.1.2) :=
    sample_sellers_measurable
  have hm : Measurable f := π.edge_measurable hp measurable_snd hv hc t a i j
  have hi : Integrable f (L.joint.prod tieSeed) :=
    π.edge_integrable hp measurable_snd hv hc L.sample_buyer_integrable
      L.sample_seller_integrable t a i j
  have hsec : ∀ᵐ x ∂L.joint, Integrable
      (fun w => f (redrawBuyer i x w.1, w.2)) ((D i).law.prod tieSeed) := by
    apply (L.seller_values j).nonneg.mono
    intro x hx
    exact (hmean x.1 x.2 i j hx).1
  have hav := (L.buyer i).integral_seed (redrawBuyer_measurable i) hm hi hsec
  change 0 ≤ ∫ w, f w ∂(L.joint.prod tieSeed)
  rw [hav.2]
  apply integral_nonneg_of_ae
  apply (L.seller_values j).nonneg.mono
  intro x hx
  exact (hmean x.1 x.2 i j hx).2

/-- The weighted welfare and budget inequality for the actual implemented
mechanism, under the original product of the agents' type laws. -/
theorem RankPolicy.market_bound (π : RankPolicy F p D)
    (L : MarketLaw D C) (hp : Function.Injective p) {t a : ℝ}
    (ht : t ≤ 1) (ha : a ≤ 1) (hmean : π.NonnegativeEdgeMeans t a) :
    0 ≤ (1 - t) * (L.expectedWelfare π.direct - a * L.firstBest F p) +
      t * L.expectedNet π.direct := by
  have hv : MeasurableCoords (fun w : MarketSample B S => w.1.1) :=
    sample_buyers_measurable
  have hc : MeasurableCoords (fun w : MarketSample B S => w.1.2) :=
    sample_sellers_measurable
  have h := π.weighted_accounting (ρ := L.seeded) hp measurable_snd hv hc
    L.sample_buyer_integrable L.sample_seller_integrable L.sample_seller_nonnegative
    ht ha (π.unconditional_edge L hp hmean)
  rw [L.firstBest_seed F p hp] at h
  exact h

/-- Reduction of the weighted matching problem to the finite bilateral
menu tests. All matching restrictions enter through the downward-closed
family. The bilateral tests remain a hypothesis of this reduction. -/
theorem weighted_matching_of_bilateral_tests (L : MarketLaw D C)
    (F : Family B S) (p : Allocation B S → ℕ) (hp : Function.Injective p)
    {t a : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (htest : BilateralTests t a) :
    ∃ π : RankPolicy F p D,
      (∀ u, (∀ v c, (π.direct u).allocation v c ∈ F.feasible) ∧
        (π.direct u).DominantIR) ∧
      0 ≤ (1 - t) * (L.expectedWelfare π.direct - a * L.firstBest F p) +
        t * L.expectedNet π.direct := by
  let π := canonicalPolicy F p hp D ht ht₁ ha ha₁ htest
  have hmean : π.NonnegativeEdgeMeans t a :=
    canonicalPolicy_edge_means F p hp D ht ht₁ ha ha₁ htest
  exact ⟨π, π.truthful hp, π.market_bound L hp ht₁ ha₁ hmean⟩

end

end FE142




namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! Two objectives and approximate feasibility. A strictly profitable
alternative allows the use of finite mixtures without an assumption that
the attainable set of expected outcomes is closed. -/

theorem two_outcome_mixture {Y : Type*} (K : Y → Prop) (g p : Y → ℝ)
    (hprofit : ∃ y, K y ∧ 0 < p y)
    (hcap : ∃ C, ∀ y, K y → p y ≤ C)
    (htest : ∀ r : ℝ, 0 < r → ∃ x, K x ∧ 0 ≤ g x + r * p x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x y, K x ∧ K y ∧ ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
      0 ≤ (1 - d) * p x + d * p y ∧
      -ε ≤ (1 - d) * g x + d * g y := by
  by_contra hno
  have hbad (x : Y) (hx : K x) (hp : 0 ≤ p x) : g x < -ε := by
    apply lt_of_not_ge
    intro hg
    apply hno
    refine ⟨x, x, hx, hx, 0, le_rfl, zero_le_one, ?_, ?_⟩
    · simpa using hp
    · simpa using hg
  let A := {r : ℝ | ∃ x, K x ∧ p x < 0 ∧ r = (g x + ε) / (-p x)}
  have hupper (y : Y) (hy : K y) (hpy : 0 < p y) :
      ∀ r ∈ A, r ≤ -(g y + ε) / p y := by
    rintro r ⟨x, hx, hpx, rfl⟩
    apply (div_le_div_iff₀ (neg_pos.mpr hpx) hpy).mpr
    by_contra hn
    let d := -p x / (p y - p x)
    have hden : 0 < p y - p x := by linarith
    have hd : 0 ≤ d := div_nonneg (neg_pos.mpr hpx).le hden.le
    have hd₁ : d ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
    have hid : d * (p y - p x) = -p x := div_mul_cancel₀ _ hden.ne'
    have hp : (1 - d) * p x + d * p y = 0 := by
      linarith only [hid]
    have he : (p y - p x) * ((1 - d) * g x + d * g y + ε) =
        (g x + ε) * p y - (-(g y + ε)) * (-p x) := by
      linear_combination (g y - g x) * hid
    have hg : 0 < (1 - d) * g x + d * g y + ε := by
      apply pos_of_mul_pos_right _ hden.le
      rw [he]
      exact sub_pos.mpr (lt_of_not_ge hn)
    exact hno ⟨x, y, hx, hy, d, hd, hd₁, hp.ge, by linarith only [hg]⟩
  obtain ⟨y, hy, hpy⟩ := hprofit
  have hbd : BddAbove A := ⟨_, hupper y hy hpy⟩
  obtain ⟨C, hC⟩ := hcap
  let s := ε / (|C| + 1)
  have hden : 0 < |C| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hs : 0 < s := div_pos hε hden
  have hsid : s * (|C| + 1) = ε := div_mul_cancel₀ _ hden.ne'
  obtain ⟨x₀, hx₀, h₀⟩ := htest s hs
  have hsmall : s * p x₀ < ε := by
    rw [← hsid]
    apply mul_lt_mul_of_pos_left _ hs
    exact lt_of_le_of_lt (le_trans (hC x₀ hx₀) (le_abs_self C))
      (lt_add_of_pos_right _ zero_lt_one)
  have hg₀ : 0 < g x₀ + ε := by linarith only [hsmall, h₀]
  have hp₀ : p x₀ < 0 := by
    apply lt_of_not_ge
    intro hp
    linarith only [hbad x₀ hx₀ hp, hg₀]
  have hmem : (g x₀ + ε) / (-p x₀) ∈ A := ⟨x₀, hx₀, hp₀, rfl⟩
  have hne : A.Nonempty := ⟨_, hmem⟩
  let r := sSup A
  have hr : 0 < r := lt_of_lt_of_le (div_pos hg₀ (neg_pos.mpr hp₀))
    (le_csSup hbd hmem)
  obtain ⟨x, hx, htest'⟩ := htest r hr
  rcases lt_trichotomy (p x) 0 with hp | hp | hp
  · have hle : (g x + ε) / (-p x) ≤ r :=
      le_csSup hbd (show (g x + ε) / (-p x) ∈ A from ⟨x, hx, hp, rfl⟩)
    have h := (div_le_iff₀ (neg_pos.mpr hp)).mp hle
    linarith only [h, htest', hε]
  · rw [hp, mul_zero, add_zero] at htest'
    linarith only [hbad x hx hp.ge, htest', hε]
  · have hle : r ≤ -(g x + ε) / p x := csSup_le hne (hupper x hx hp)
    have h := (le_div_iff₀ hp).mp hle
    linarith only [h, htest', hε]

/-- Reparametrize a positive price on revenue as a normalized weight. -/
theorem positive_price_test {Y : Type*} (K : Y → Prop) (g p : Y → ℝ)
    (htest : ∀ t : ℝ, 0 < t → t < 1 →
      ∃ x, K x ∧ 0 ≤ (1 - t) * g x + t * p x)
    (r : ℝ) (hr : 0 < r) : ∃ x, K x ∧ 0 ≤ g x + r * p x := by
  let t := r / (1 + r)
  have hden : 0 < 1 + r := add_pos zero_lt_one hr
  have ht : 0 < t := div_pos hr hden
  have ht₁ : t < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have hid : t * (1 + r) = r := div_mul_cancel₀ _ hden.ne'
  obtain ⟨x, hx, h⟩ := htest t ht ht₁
  refine ⟨x, hx, ?_⟩
  have hmul := mul_nonneg hden.le h
  linear_combination hmul + (p x - g x) * hid

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! A class of lower-bound witnesses. The payment bounds are properties
of the implemented critical-price and posted-price rules. They are not
restrictions on competing Bayesian mechanisms. -/

variable {B S : Type*} [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S]
variable {D : B → BuyerPrior} {C : S → SellerPrior}
variable {F : Family B S} {p : Allocation B S → ℕ}

structure BoundedTruthful {Z : Type*} [MeasurableSpace Z]
    (F : Family B S) (M : Z → Direct B S) : Prop where
  feasible : ∀ u v c, (M u).allocation v c ∈ F.feasible
  truthful : ∀ u, (M u).DominantIR
  edge : ∀ i j, MeasurableSet {w : Profile B S × Z |
    (i, j) ∈ (M w.2).allocation w.1.1 w.1.2}
  charge : ∀ i, Measurable (fun w : Profile B S × Z =>
    (M w.2).charge w.1.1 w.1.2 i)
  receipt : ∀ j, Measurable (fun w : Profile B S × Z =>
    (M w.2).receipt w.1.1 w.1.2 j)
  charge_bound : ∀ u v c i, 0 ≤ (M u).charge v c i ∧
    (M u).charge v c i ≤ ‖v i‖
  receipt_bound : ∀ u v c j, 0 ≤ (M u).receipt v c j ∧
    (M u).receipt v c j ≤ ∑ i : B, ‖v i‖

theorem RankPolicy.bounded_truthful (π : RankPolicy F p D)
    (hp : Function.Injective p) : BoundedTruthful F π.direct := by
  have hv : MeasurableCoords (fun w : MarketSample B S => w.1.1) :=
    sample_buyers_measurable
  have hc : MeasurableCoords (fun w : MarketSample B S => w.1.2) :=
    sample_sellers_measurable
  have hm : TradeMeasurable (fun w : MarketSample B S => π.rule w.2) :=
    π.rule_measurable hp measurable_snd
  have hmono := fun w : MarketSample B S => π.monotone hp w.2
  exact ⟨fun u => (π.truthful hp u).1, fun u => (π.truthful hp u).2,
    hm _ _ hv hc, hm.charge hmono hv hc, hm.receipt hmono hv hc,
    fun u => critical_charge_bounds (π.monotone hp u), π.receipt_bounds hp⟩

variable {M : ℝ → Direct B S}

def MarketLaw.buyerCap (L : MarketLaw D C) : ℝ :=
  ∫ w, ∑ i : B, ‖w.1.1 i‖ ∂L.seeded

theorem MarketLaw.buyerCap_integrable (L : MarketLaw D C) :
    Integrable (fun w : MarketSample B S => ∑ i : B, ‖w.1.1 i‖) L.seeded :=
  integrable_finite_real_sum Finset.univ
    (fun i (w : MarketSample B S) => ‖w.1.1 i‖)
    (fun i => (L.sample_buyer_integrable i).norm)

theorem BoundedTruthful.charge_integrable (h : BoundedTruthful F M)
    (L : MarketLaw D C) (i : B) :
    Integrable (fun w => (M w.2).charge w.1.1 w.1.2 i) L.seeded := by
  refine Integrable.mono' (L.sample_buyer_integrable i).norm
    (h.charge i).aestronglyMeasurable (Eventually.of_forall ?_)
  intro w
  have hb := h.charge_bound w.2 w.1.1 w.1.2 i
  change ‖(M w.2).charge w.1.1 w.1.2 i‖ ≤ ‖w.1.1 i‖
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

theorem BoundedTruthful.receipt_integrable (h : BoundedTruthful F M)
    (L : MarketLaw D C) (j : S) :
    Integrable (fun w => (M w.2).receipt w.1.1 w.1.2 j) L.seeded := by
  refine Integrable.mono' L.buyerCap_integrable
    (h.receipt j).aestronglyMeasurable (Eventually.of_forall ?_)
  intro w
  have hb := h.receipt_bound w.2 w.1.1 w.1.2 j
  change ‖(M w.2).receipt w.1.1 w.1.2 j‖ ≤ ∑ i : B, ‖w.1.1 i‖
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

theorem BoundedTruthful.net_integrable (h : BoundedTruthful F M)
    (L : MarketLaw D C) :
    Integrable (fun w => (M w.2).netReceipts w.1.1 w.1.2) L.seeded := by
  have hb := integrable_finite_real_sum Finset.univ
    (fun i (w : MarketSample B S) => (M w.2).charge w.1.1 w.1.2 i)
    (h.charge_integrable L)
  have hs := integrable_finite_real_sum Finset.univ
    (fun j (w : MarketSample B S) => (M w.2).receipt w.1.1 w.1.2 j)
    (h.receipt_integrable L)
  exact hb.sub hs

theorem BoundedTruthful.welfare_integrable (h : BoundedTruthful F M)
    (L : MarketLaw D C) :
    Integrable (fun w => welfare w.1.1 w.1.2 ((M w.2).allocation w.1.1 w.1.2))
      L.seeded := by
  exact welfare_integrable_of_edges
    (m := fun w : MarketSample B S => (M w.2).allocation w.1.1 w.1.2)
    h.edge L.sample_buyer_integrable L.sample_seller_integrable

theorem BoundedTruthful.expectedNet_le (h : BoundedTruthful F M)
    (L : MarketLaw D C) : L.expectedNet M ≤ L.buyerCap := by
  apply integral_mono (h.net_integrable L) L.buyerCap_integrable
  intro w
  have hs : 0 ≤ ∑ j : S, (M w.2).receipt w.1.1 w.1.2 j :=
    Finset.sum_nonneg (fun j _ => (h.receipt_bound w.2 w.1.1 w.1.2 j).1)
  have hb : (∑ i : B, (M w.2).charge w.1.1 w.1.2 i) ≤ ∑ i : B, ‖w.1.1 i‖ :=
    Finset.sum_le_sum (fun i _ => (h.charge_bound w.2 w.1.1 w.1.2 i).2)
  exact le_trans (sub_le_self _ hs) hb

/-- Any strictly profitable bounded truthful alternative suffices for
approximate simultaneous feasibility. The weight is chosen before draws. -/
theorem balanced_pair_of_profit (L : MarketLaw D C) (F : Family B S)
    (p : Allocation B S → ℕ) (hp : Function.Injective p)
    {a ε : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hε : 0 < ε)
    (htest : ∀ t : ℝ, 0 < t → t < 1 → BilateralTests t a)
    (hprofit : ∃ M, BoundedTruthful F M ∧ 0 < L.expectedNet M) :
    ∃ M N, BoundedTruthful F M ∧ BoundedTruthful F N ∧
      ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
        0 ≤ (1 - d) * L.expectedNet M + d * L.expectedNet N ∧
        a * L.firstBest F p - ε ≤
          (1 - d) * L.expectedWelfare M + d * L.expectedWelfare N := by
  let g := fun M : ℝ → Direct B S => L.expectedWelfare M - a * L.firstBest F p
  have hweighted : ∀ t : ℝ, 0 < t → t < 1 →
      ∃ M, BoundedTruthful F M ∧ 0 ≤ (1 - t) * g M + t * L.expectedNet M := by
    intro t ht ht₁
    obtain ⟨π, _, hπ⟩ := weighted_matching_of_bilateral_tests L F p hp
      ht ht₁.le ha ha₁ (htest t ht ht₁)
    exact ⟨π.direct, π.bounded_truthful hp, hπ⟩
  have hprice := positive_price_test (BoundedTruthful F) g L.expectedNet hweighted
  have hcap : ∃ C₀, ∀ M, BoundedTruthful F M → L.expectedNet M ≤ C₀ :=
    ⟨L.buyerCap, fun _ h => h.expectedNet_le L⟩
  obtain ⟨M, N, hM, hN, d, hd, hd₁, hnet, hw⟩ :=
    two_outcome_mixture (BoundedTruthful F) g L.expectedNet hprofit hcap hprice hε
  refine ⟨M, N, hM, hN, d, hd, hd₁, hnet, ?_⟩
  unfold g at hw
  linear_combination hw

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! Strict profit from a single feasible edge. The seller receives the
lower posted price and the buyer pays the higher one. -/

variable {B S : Type*} [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S]
variable {D : B → BuyerPrior} {C : S → SellerPrior}
variable {F : Family B S} {p : Allocation B S → ℕ}

theorem Family.empty_feasible (F : Family B S) : (∅ : Allocation B S) ∈ F.feasible := by
  obtain ⟨m, hm⟩ := F.nonempty
  exact F.downward hm (Finset.empty_subset m)

def emptyLottery (_u : ℝ) : Direct B S where
  allocation := fun _ _ => ∅
  charge := fun _ _ _ => 0
  receipt := fun _ _ _ => 0

theorem emptyLottery_bounded (F : Family B S) :
    BoundedTruthful F emptyLottery := by
  constructor
  · exact fun _ _ _ => F.empty_feasible
  · intro u
    constructor
    · intro v c i x _ _
      simp [Direct.buyerUtility, emptyLottery, UsesBuyer]
    · intro v c j y _ _
      simp [Direct.sellerUtility, emptyLottery, UsesSeller]
  · intro i j
    simp [emptyLottery]
  · intro i
    exact measurable_const
  · intro j
    exact measurable_const
  · intro u v c i
    exact ⟨le_rfl, norm_nonneg _⟩
  · intro u v c j
    exact ⟨le_rfl, Finset.sum_nonneg (fun _ _ => norm_nonneg _)⟩

theorem emptyLottery_net (L : MarketLaw D C) : L.expectedNet emptyLottery = 0 := by
  simp [MarketLaw.expectedNet, emptyLottery, Direct.netReceipts]

def postedTrade (i : B) (j : S) (l h : ℝ) (v : B → ℝ) (c : S → ℝ) : Prop :=
  h ≤ v i ∧ c j ≤ l

def postedDirect (i : B) (j : S) (l h : ℝ) (_u : ℝ) : Direct B S where
  allocation := fun v c => if postedTrade i j l h v c then {(i, j)} else ∅
  charge := fun v c k => if k = i then
    (if postedTrade i j l h v c then h else 0) else 0
  receipt := fun v c k => if k = j then
    (if postedTrade i j l h v c then l else 0) else 0

theorem posted_buyer_utility (i : B) (j : S) (l h u : ℝ)
    (v : B → ℝ) (c : S → ℝ) (k : B) (x : ℝ) :
    (postedDirect i j l h u).buyerUtility v c k x =
      if k = i ∧ postedTrade i j l h v c then x - h else 0 := by
  by_cases hk : k = i
  · subst k
    by_cases ht : postedTrade i j l h v c <;>
      simp [Direct.buyerUtility, postedDirect, UsesBuyer, ht]
  · by_cases ht : postedTrade i j l h v c <;>
      simp [Direct.buyerUtility, postedDirect, UsesBuyer, ht, hk]

theorem posted_seller_utility (i : B) (j : S) (l h u : ℝ)
    (v : B → ℝ) (c : S → ℝ) (k : S) (x : ℝ) :
    (postedDirect i j l h u).sellerUtility v c k x =
      if k = j ∧ postedTrade i j l h v c then l - x else 0 := by
  by_cases hk : k = j
  · subst k
    by_cases ht : postedTrade i j l h v c <;>
      simp [Direct.sellerUtility, postedDirect, UsesSeller, ht]
  · by_cases ht : postedTrade i j l h v c <;>
      simp [Direct.sellerUtility, postedDirect, UsesSeller, ht, hk]

theorem posted_choice {P Q : Prop} [Decidable P] [Decidable Q] {x : ℝ}
    (hp : P → 0 ≤ x) (hq : Q → 0 < x → P) :
    0 ≤ (if P then x else 0) ∧
    (if Q then x else 0) ≤ (if P then x else 0) := by
  by_cases h : P
  · rw [if_pos h]
    refine ⟨hp h, ?_⟩
    split
    · exact le_rfl
    · exact hp h
  · rw [if_neg h]
    refine ⟨le_rfl, ?_⟩
    split
    · rename_i h'
      exact le_of_not_gt (fun hx => h (hq h' hx))
    · exact le_rfl

theorem posted_truthful (i : B) (j : S) (l h u : ℝ) :
    (postedDirect i j l h u).DominantIR := by
  constructor
  · intro v c k x _ _
    simp only [posted_buyer_utility]
    apply posted_choice
    · rintro ⟨hki, hv, _⟩
      subst k
      exact sub_nonneg.mpr hv
    · rintro ⟨hki, _, hc⟩ hx
      subst k
      exact ⟨rfl, (sub_pos.mp hx).le, hc⟩
  · intro v c k y _ _
    simp only [posted_seller_utility]
    apply posted_choice
    · rintro ⟨hkj, _, hc⟩
      subst k
      exact sub_nonneg.mpr hc
    · rintro ⟨hkj, hv, _⟩ hy
      subst k
      exact ⟨rfl, hv, (sub_pos.mp hy).le⟩

theorem posted_event_measurable (i : B) (j : S) (l h : ℝ) :
    MeasurableSet {w : MarketSample B S | postedTrade i j l h w.1.1 w.1.2} := by
  have hv : MeasurableCoords (fun w : MarketSample B S => w.1.1) :=
    sample_buyers_measurable
  have hc : MeasurableCoords (fun w : MarketSample B S => w.1.2) :=
    sample_sellers_measurable
  exact (measurableSet_le measurable_const (hv i)).inter
    (measurableSet_le (hc j) measurable_const)

theorem posted_bounded {i : B} {j : S} {l h : ℝ}
    (he : ({(i, j)} : Allocation B S) ∈ F.feasible)
    (hl : 0 ≤ l) (hlh : l ≤ h) : BoundedTruthful F (postedDirect i j l h) := by
  have hm := posted_event_measurable i j l h
  constructor
  · intro u v c
    change (if postedTrade i j l h v c then {(i, j)} else ∅) ∈ F.feasible
    split
    · exact he
    · exact F.empty_feasible
  · exact posted_truthful i j l h
  · intro k m
    have hid : {w : MarketSample B S |
        (k, m) ∈ (postedDirect i j l h w.2).allocation w.1.1 w.1.2} =
        {w : MarketSample B S | postedTrade i j l h w.1.1 w.1.2} ∩
        {_w : MarketSample B S | (k, m) = (i, j)} := by
      ext w
      by_cases ht : postedTrade i j l h w.1.1 w.1.2 <;>
        simp [postedDirect, ht]
    rw [hid]
    exact hm.inter (measurable_constant_truth _)
  · intro k
    exact Measurable.ite (measurable_constant_truth (X := MarketSample B S) (k = i))
      (Measurable.ite hm measurable_const measurable_const) measurable_const
  · intro k
    exact Measurable.ite (measurable_constant_truth (X := MarketSample B S) (k = j))
      (Measurable.ite hm measurable_const measurable_const) measurable_const
  · intro u v c k
    by_cases hk : k = i
    · subst k
      by_cases ht : postedTrade i j l h v c
      · have hle : h ≤ ‖v i‖ := by
          rw [Real.norm_eq_abs]
          exact le_trans ht.1 (le_abs_self _)
        simpa [postedDirect, ht] using And.intro (le_trans hl hlh) hle
      · simp [postedDirect, ht]
    · simp [postedDirect, hk]
  · intro u v c k
    have hsum : 0 ≤ ∑ a : B, ‖v a‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    by_cases hk : k = j
    · subst k
      by_cases ht : postedTrade i j l h v c
      · have hpart : ‖v i‖ ≤ ∑ a : B, ‖v a‖ :=
          Finset.single_le_sum (f := fun a => ‖v a‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
        have hle : l ≤ ∑ a : B, ‖v a‖ := by
          refine le_trans hlh (le_trans ht.1 (le_trans ?_ hpart))
          rw [Real.norm_eq_abs]
          exact le_abs_self _
        simpa [postedDirect, ht] using And.intro hl hle
      · simpa [postedDirect, ht] using hsum
    · simpa [postedDirect, hk] using hsum

theorem posted_net (L : MarketLaw D C) (i : B) (j : S) (l h : ℝ) :
    L.expectedNet (postedDirect i j l h) =
      (h - l) * L.seeded.real {w | postedTrade i j l h w.1.1 w.1.2} := by
  have he (w : MarketSample B S) :
      (postedDirect i j l h w.2).netReceipts w.1.1 w.1.2 =
        (h - l) * eventBit (postedTrade i j l h w.1.1 w.1.2) := by
    by_cases ht : postedTrade i j l h w.1.1 w.1.2 <;>
      simp [Direct.netReceipts, postedDirect, ht, eventBit]
  have hav := eventBit_average L.seeded
    (fun w => postedTrade i j l h w.1.1 w.1.2) (posted_event_measurable i j l h)
  unfold MarketLaw.expectedNet
  simp only [he, integral_const_mul, hav.2]

def MarketLaw.ProfitableEdge (L : MarketLaw D C) (F : Family B S) : Prop :=
  ∃ (i : B) (j : S) (l h : ℝ), ({(i, j)} : Allocation B S) ∈ F.feasible ∧
    0 ≤ l ∧ l < h ∧ 0 < L.seeded.real {w | postedTrade i j l h w.1.1 w.1.2}

theorem MarketLaw.ProfitableEdge.witness {L : MarketLaw D C}
    (h : L.ProfitableEdge F) :
    ∃ M, BoundedTruthful F M ∧ 0 < L.expectedNet M := by
  obtain ⟨i, j, l, h, he, hl, hlh, hm⟩ := h
  refine ⟨postedDirect i j l h, posted_bounded he hl hlh.le, ?_⟩
  rw [posted_net]
  exact mul_pos (sub_pos.mpr hlh) hm

/-! If all profitable posted-price events have probability zero, a
countable family of rational price pairs excludes every strictly positive
efficient gain almost surely. -/

theorem MarketLaw.no_profit_edges (L : MarketLaw D C)
    (hn : ¬ L.ProfitableEdge F) :
    ∀ᵐ w ∂L.seeded, ∀ i j, ({(i, j)} : Allocation B S) ∈ F.feasible →
      w.1.1 i ≤ w.1.2 j := by
  have hrat : ∀ᵐ w ∂L.seeded, ∀ i j, ∀ l h : ℚ,
      ({(i, j)} : Allocation B S) ∈ F.feasible → 0 ≤ (l : ℝ) →
      (l : ℝ) < (h : ℝ) → ¬ postedTrade i j (l : ℝ) (h : ℝ) w.1.1 w.1.2 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro l
    apply ae_all_iff.mpr
    intro h
    by_cases ht : ({(i, j)} : Allocation B S) ∈ F.feasible ∧
        0 ≤ (l : ℝ) ∧ (l : ℝ) < (h : ℝ)
    · have hz : L.seeded {w | postedTrade i j (l : ℝ) (h : ℝ) w.1.1 w.1.2} = 0 := by
        by_contra hne
        exact hn ⟨i, j, l, h, ht.1, ht.2.1, ht.2.2,
          ENNReal.toReal_pos hne (measure_ne_top L.seeded _)⟩
      have hev : ∀ᵐ w ∂L.seeded,
          ¬ postedTrade i j (l : ℝ) (h : ℝ) w.1.1 w.1.2 := by
        rw [ae_iff]
        simpa only [not_not] using hz
      exact hev.mono (fun _ hw _ _ _ => hw)
    · exact Eventually.of_forall (fun _ he hl hlh => (ht ⟨he, hl, hlh⟩).elim)
  apply (hrat.and L.sample_seller_nonnegative).mono
  intro w hw i j he
  apply le_of_not_gt
  intro hgt
  obtain ⟨l, hl, hl'⟩ := exists_rat_btwn hgt
  obtain ⟨h, hh, hh'⟩ := exists_rat_btwn hl'
  exact hw.1 i j l h he (le_trans (hw.2 j) hl.le) hh ⟨hh'.le, hl.le⟩

theorem MarketLaw.firstBest_without_profit (L : MarketLaw D C)
    (hp : Function.Injective p) (hn : ¬ L.ProfitableEdge F) :
    L.expectedWelfare emptyLottery = L.firstBest F p ∧ 0 ≤ L.firstBest F p := by
  have he : L.expectedWelfare emptyLottery = L.firstBest F p := by
    rw [← L.firstBest_seed F p hp]
    unfold MarketLaw.expectedWelfare
    apply integral_congr_ae
    apply (L.no_profit_edges hn).mono
    intro w hw
    let m := chosen F p w.1.1 w.1.2
    have hm : Efficient F p w.1.1 w.1.2 m := chosen_efficient F p _ _
    have hz : gain w.1.1 w.1.2 m = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨i, j⟩ hij
      have hs : ({(i, j)} : Allocation B S) ∈ F.feasible :=
        F.downward hm.1 (Finset.singleton_subset_iff.mpr hij)
      exact le_antisymm (sub_nonpos.mpr (hw i j hs)) (efficient_edge_nonneg hm hij)
    change welfare w.1.1 w.1.2 ∅ = welfare w.1.1 w.1.2 m
    rw [welfare, welfare, hz]
    simp [gain]
  refine ⟨he, ?_⟩
  rw [← he]
  unfold MarketLaw.expectedWelfare
  apply integral_nonneg_of_ae
  apply L.sample_seller_nonnegative.mono
  intro w hw
  have hsum : 0 ≤ ∑ j : S, w.1.2 j := Finset.sum_nonneg (fun j _ => hw j)
  simpa [emptyLottery, welfare, gain] using hsum

/-- For arbitrary downward-closed families, the finite bilateral tests at
all interior weights imply a two-rule lottery with nonnegative expected
net receipts and welfare within any positive tolerance of the target.
This conclusion also covers markets with no profitable edge and F = 0. -/
theorem balanced_pair_of_bilateral_tests (L : MarketLaw D C)
    (F : Family B S) (p : Allocation B S → ℕ) (hp : Function.Injective p)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (htest : ∀ t : ℝ, 0 < t → t < 1 → BilateralTests t a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M N, BoundedTruthful F M ∧ BoundedTruthful F N ∧
      ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
        0 ≤ (1 - d) * L.expectedNet M + d * L.expectedNet N ∧
        a * L.firstBest F p - ε ≤
          (1 - d) * L.expectedWelfare M + d * L.expectedWelfare N := by
  by_cases h : L.ProfitableEdge F
  · exact balanced_pair_of_profit L F p hp ha ha₁ hε htest h.witness
  · obtain ⟨he, hn⟩ := L.firstBest_without_profit hp h
    refine ⟨emptyLottery, emptyLottery, emptyLottery_bounded F, emptyLottery_bounded F,
      0, le_rfl, zero_le_one, ?_, ?_⟩
    · simp [emptyLottery_net]
    · rw [he]
      have hle := mul_le_mul_of_nonneg_right ha₁ hn
      linarith only [hle, hε]

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! The Bayesian benchmark. A true type belongs to the support when every
open interval containing it has positive mass. Deviations range over the
entire nonnegative real domain. An independent seed has its own probability
space, which is chosen by the designer before reports. -/

def SupportedType (ν : Measure ℝ) (x : ℝ) : Prop :=
  0 ≤ x ∧ ∀ l r : ℝ, l < x → x < r → ν (Set.Ioo l r) ≠ 0

def InterimChoice {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (f : ℝ → X → ℝ) (x : ℝ) : Prop :=
  Integrable (f x) ν ∧ 0 ≤ (∫ w, f x w ∂ν) ∧
    ∀ r, 0 ≤ r → Integrable (f r) ν ∧ (∫ w, f r w ∂ν) ≤ ∫ w, f x w ∂ν

theorem interim_of_pointwise {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : ℝ → X → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hi : ∀ r, 0 ≤ r → Integrable (f r) ν)
    (hp : ∀ r, 0 ≤ r → ∀ w, 0 ≤ f x w ∧ f r w ≤ f x w) :
    InterimChoice ν f x := by
  refine ⟨hi x hx, integral_nonneg (fun w => (hp x hx w).1), ?_⟩
  intro r hr
  exact ⟨hi r hr, integral_mono (hi r hr) (hi x hx) (fun w => (hp r hr w).2)⟩

variable {B S Z : Type*} [DecidableEq B] [DecidableEq S]
  [Fintype B] [Fintype S] [MeasurableSpace Z]
variable {D : B → BuyerPrior} {C : S → SellerPrior}
variable {F : Family B S} {M : Z → Direct B S} {ρ : Measure Z}

def buyerDeviation (M : Z → Direct B S) (i : B) (x r : ℝ)
    (w : Profile B S × Z) : ℝ :=
  (M w.2).buyerUtility (Function.update w.1.1 i r) w.1.2 i x

def sellerDeviation (M : Z → Direct B S) (j : S) (x r : ℝ)
    (w : Profile B S × Z) : ℝ :=
  (M w.2).sellerUtility w.1.1 (Function.update w.1.2 j r) j x

def realizedWelfare (M : Z → Direct B S) (w : Profile B S × Z) : ℝ :=
  welfare w.1.1 w.1.2 ((M w.2).allocation w.1.1 w.1.2)

def realizedNet (M : Z → Direct B S) (w : Profile B S × Z) : ℝ :=
  (M w.2).netReceipts w.1.1 w.1.2

def MarketLaw.randomWelfare (L : MarketLaw D C) (ρ : Measure Z)
    (M : Z → Direct B S) : ℝ :=
  ∫ w, realizedWelfare M w ∂(L.joint.prod ρ)

def MarketLaw.randomNet (L : MarketLaw D C) (ρ : Measure Z)
    (M : Z → Direct B S) : ℝ :=
  ∫ w, realizedNet M w ∂(L.joint.prod ρ)

/-- The truthful other reports retain their joint law when the agent's
own coordinate is overwritten. Independence identifies these integrals
with interim expectations, including at individual support points of
probability zero. No payment bound is imposed on the Bayesian benchmark. -/
structure BayesianIR (L : MarketLaw D C) (F : Family B S)
    (ρ : Measure Z) (M : Z → Direct B S) : Prop where
  feasible : ∀ u v c, (∀ i, 0 ≤ v i) → (∀ j, 0 ≤ c j) →
    (M u).allocation v c ∈ F.feasible
  edge : ∀ i j, MeasurableSet {w : Profile B S × Z |
    (i, j) ∈ (M w.2).allocation w.1.1 w.1.2}
  charge : ∀ i, Measurable (fun w : Profile B S × Z =>
    (M w.2).charge w.1.1 w.1.2 i) ∧
    Integrable (fun w => (M w.2).charge w.1.1 w.1.2 i) (L.joint.prod ρ)
  receipt : ∀ j, Measurable (fun w : Profile B S × Z =>
    (M w.2).receipt w.1.1 w.1.2 j) ∧
    Integrable (fun w => (M w.2).receipt w.1.1 w.1.2 j) (L.joint.prod ρ)
  buyer : ∀ i x, SupportedType (D i).law x →
    InterimChoice (L.joint.prod ρ) (buyerDeviation M i x) x
  seller : ∀ j x, SupportedType (C j).law x →
    InterimChoice (L.joint.prod ρ) (sellerDeviation M j x) x

variable {L : MarketLaw D C}

theorem lottery_buyer_coords :
    MeasurableCoords (fun w : Profile B S × Z => w.1.1) :=
  fun i => (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)

theorem lottery_seller_coords :
    MeasurableCoords (fun w : Profile B S × Z => w.1.2) :=
  fun j => (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

theorem MarketLaw.independent_buyers (L : MarketLaw D C)
    (ρ : Measure Z) [IsProbabilityMeasure ρ] :
    IntegrableCoords (L.joint.prod ρ) (fun w => w.1.1) :=
  fun i => ((L.buyer_values i).with_independent ρ).integrable

theorem MarketLaw.independent_sellers (L : MarketLaw D C)
    (ρ : Measure Z) [IsProbabilityMeasure ρ] :
    IntegrableCoords (L.joint.prod ρ) (fun w => w.1.2) :=
  fun j => ((L.seller_values j).with_independent ρ).integrable

theorem MarketLaw.independent_nonnegative (L : MarketLaw D C)
    (ρ : Measure Z) [IsProbabilityMeasure ρ] :
    ∀ᵐ w ∂(L.joint.prod ρ), (∀ i, 0 ≤ w.1.1 i) ∧ ∀ j, 0 ≤ w.1.2 j := by
  have hv : ∀ᵐ w ∂(L.joint.prod ρ), ∀ i, 0 ≤ w.1.1 i :=
    ae_all_iff.mpr (fun i => ((L.buyer_values i).with_independent ρ).nonneg)
  have hc : ∀ᵐ w ∂(L.joint.prod ρ), ∀ j, 0 ≤ w.1.2 j :=
    ae_all_iff.mpr (fun j => ((L.seller_values j).with_independent ρ).nonneg)
  exact hv.and hc

theorem BayesianIR.net_measurable (h : BayesianIR L F ρ M) :
    Measurable (realizedNet M) := by
  have hb := measurable_finite_real_sum Finset.univ
    (fun i (w : Profile B S × Z) => (M w.2).charge w.1.1 w.1.2 i)
    (fun i => (h.charge i).1)
  have hs := measurable_finite_real_sum Finset.univ
    (fun j (w : Profile B S × Z) => (M w.2).receipt w.1.1 w.1.2 j)
    (fun j => (h.receipt j).1)
  exact hb.sub hs

theorem BayesianIR.net_integrable (h : BayesianIR L F ρ M) :
    Integrable (realizedNet M) (L.joint.prod ρ) := by
  have hb := integrable_finite_real_sum Finset.univ
    (fun i (w : Profile B S × Z) => (M w.2).charge w.1.1 w.1.2 i)
    (fun i => (h.charge i).2)
  have hs := integrable_finite_real_sum Finset.univ
    (fun j (w : Profile B S × Z) => (M w.2).receipt w.1.1 w.1.2 j)
    (fun j => (h.receipt j).2)
  exact hb.sub hs

theorem BayesianIR.welfare_measurable (h : BayesianIR L F ρ M) :
    Measurable (realizedWelfare M) := by
  have hv : MeasurableCoords (fun w : Profile B S × Z => w.1.1) :=
    lottery_buyer_coords
  have hc : MeasurableCoords (fun w : Profile B S × Z => w.1.2) :=
    lottery_seller_coords
  let A := fun w : Profile B S × Z => (M w.2).allocation w.1.1 w.1.2
  have hg : Measurable (fun w : Profile B S × Z => ∑ i : B, ∑ j : S,
      onEdge (A w) i j (w.1.1 i - w.1.2 j)) := by
    refine measurable_finite_real_sum Finset.univ
      (fun i (w : Profile B S × Z) => ∑ j : S,
        onEdge (A w) i j (w.1.1 i - w.1.2 j)) ?_
    intro i
    exact measurable_finite_real_sum Finset.univ
      (fun j (w : Profile B S × Z) => onEdge (A w) i j (w.1.1 i - w.1.2 j))
      (fun j => measurable_onEdge (h.edge i j) ((hv i).sub (hc j)))
  simp only [sum_onEdge_gain] at hg
  have hend := measurable_finite_real_sum Finset.univ
    (fun j (w : Profile B S × Z) => w.1.2 j) hc
  exact hend.add hg

theorem BayesianIR.welfare_integrable [IsProbabilityMeasure ρ]
    (h : BayesianIR L F ρ M) :
    Integrable (realizedWelfare M) (L.joint.prod ρ) :=
  welfare_integrable_of_edges
    (m := fun w : Profile B S × Z => (M w.2).allocation w.1.1 w.1.2)
    h.edge (L.independent_buyers ρ) (L.independent_sellers ρ)

theorem BayesianIR.welfare_le [IsProbabilityMeasure ρ]
    (h : BayesianIR L F ρ M) (p : Allocation B S → ℕ) (hp : Function.Injective p) :
    L.randomWelfare ρ M ≤ L.firstBest F p := by
  have hv : MeasurableCoords (fun w : Profile B S × Z => w.1.1) :=
    lottery_buyer_coords
  have hc : MeasurableCoords (fun w : Profile B S × Z => w.1.2) :=
    lottery_seller_coords
  have hi := welfare_integrable_of_edges
    (m := fun w : Profile B S × Z => chosen F p w.1.1 w.1.2)
    (chosen_reports_measurable F p hp hv hc)
    (L.independent_buyers ρ) (L.independent_sellers ρ)
  rw [← L.firstBest_independent ρ F p hp]
  apply integral_mono_ae h.welfare_integrable hi
  apply (L.independent_nonnegative ρ).mono
  intro w hw
  exact efficient_max_welfare (chosen_efficient F p w.1.1 w.1.2)
    (h.feasible w.2 w.1.1 w.1.2 hw.1 hw.2)

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! Integrability at every unilateral report, including reports of zero
probability. This step uses the bounds on the constructed witnesses. -/

variable {X I : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

theorem IntegrableCoords.changed [DecidableEq I] {v : X → I → ℝ}
    (hv : IntegrableCoords ν v) (i : I) (r : ℝ) :
    IntegrableCoords ν (fun x => Function.update (v x) i r) := by
  intro k
  by_cases hk : k = i
  · subst k
    simp only [Function.update_self]
    exact integrable_const _
  · simp only [Function.update_of_ne hk]
    exact hv k

theorem integrable_event_constant (P : X → Prop)
    (hm : MeasurableSet {x | P x}) (r : ℝ) :
    Integrable (fun x => if P x then r else 0) ν := by
  have he : (fun x => if P x then r else 0) =
      {x | P x}.indicator (fun _ => r) := by
    funext x
    by_cases hx : P x <;> simp [hx]
  rw [he]
  exact real_indicator_integrable hm (integrable_const _)

variable {B S Z : Type*} [DecidableEq B] [DecidableEq S]
  [Fintype B] [Fintype S] [MeasurableSpace Z]
variable {D : B → BuyerPrior} {C : S → SellerPrior}
variable {F : Family B S} {M : Z → Direct B S}

theorem BoundedTruthful.payoffs_at (h : BoundedTruthful F M)
    {v : X → B → ℝ} {c : X → S → ℝ} {u : X → Z}
    (hu : Measurable u) (hv : MeasurableCoords v) (hc : MeasurableCoords c)
    (hi : IntegrableCoords ν v) :
    (∀ i, Integrable (fun w => (M (u w)).charge (v w) (c w) i) ν) ∧
    (∀ j, Integrable (fun w => (M (u w)).receipt (v w) (c w) j) ν) ∧
    (∀ i x, Integrable (fun w => (M (u w)).buyerUtility (v w) (c w) i x) ν) ∧
    (∀ j x, Integrable (fun w => (M (u w)).sellerUtility (v w) (c w) j x) ν) := by
  have hv' : Measurable v := measurable_pi_iff.mpr hv
  have hc' : Measurable c := measurable_pi_iff.mpr hc
  have hw : Measurable (fun w => ((v w, c w), u w)) :=
    (hv'.prodMk hc').prodMk hu
  have hedge (i : B) (j : S) : MeasurableSet
      {w | (i, j) ∈ (M (u w)).allocation (v w) (c w)} := hw (h.edge i j)
  have hb (i : B) : Integrable (fun w => (M (u w)).charge (v w) (c w) i) ν := by
    refine Integrable.mono' (hi i).norm ((h.charge i).comp hw).aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro w
    have hbd := h.charge_bound (u w) (v w) (c w) i
    change ‖(M (u w)).charge (v w) (c w) i‖ ≤ ‖v w i‖
    rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]
    exact hbd.2
  have hsum : Integrable (fun w => ∑ i : B, ‖v w i‖) ν :=
    integrable_finite_real_sum Finset.univ (fun i w => ‖v w i‖)
      (fun i => (hi i).norm)
  have hs (j : S) : Integrable (fun w => (M (u w)).receipt (v w) (c w) j) ν := by
    refine Integrable.mono' hsum ((h.receipt j).comp hw).aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro w
    have hbd := h.receipt_bound (u w) (v w) (c w) j
    change ‖(M (u w)).receipt (v w) (c w) j‖ ≤ ∑ i : B, ‖v w i‖
    rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]
    exact hbd.2
  refine ⟨hb, hs, ?_, ?_⟩
  · intro i x
    have he : MeasurableSet {w | UsesBuyer ((M (u w)).allocation (v w) (c w)) i} :=
      measurable_countable_some
        (fun w j => (i, j) ∈ (M (u w)).allocation (v w) (c w)) (hedge i)
    exact (integrable_event_constant (ν := ν)
      (fun w => UsesBuyer ((M (u w)).allocation (v w) (c w)) i) he x).sub (hb i)
  · intro j x
    have he : MeasurableSet {w | UsesSeller ((M (u w)).allocation (v w) (c w)) j} :=
      measurable_countable_some
        (fun w i => (i, j) ∈ (M (u w)).allocation (v w) (c w)) (fun i => hedge i j)
    exact (hs j).sub (integrable_event_constant (ν := ν)
      (fun w => UsesSeller ((M (u w)).allocation (v w) (c w)) j) he x)

/-- Universal truthfulness and ex post IR of the witnesses imply the
Bayesian conditions for all supported types and all nonnegative reports. -/
theorem BoundedTruthful.bayesian (h : BoundedTruthful F M)
    (L : MarketLaw D C) (ρ : Measure Z) [IsProbabilityMeasure ρ] :
    BayesianIR L F ρ M := by
  have hv : MeasurableCoords (fun w : Profile B S × Z => w.1.1) :=
    lottery_buyer_coords
  have hc : MeasurableCoords (fun w : Profile B S × Z => w.1.2) :=
    lottery_seller_coords
  have hi := L.independent_buyers ρ
  have hpay := h.payoffs_at (u := fun w : Profile B S × Z => w.2)
    measurable_snd hv hc hi
  refine ⟨fun u v c _ _ => h.feasible u v c, h.edge,
    fun i => ⟨h.charge i, hpay.1 i⟩, fun j => ⟨h.receipt j, hpay.2.1 j⟩, ?_, ?_⟩
  · intro i x hx
    apply interim_of_pointwise hx.1
    · intro r _
      have hi' := hi.changed i r
      have hv' := hv.changed i (r := fun _ => r) measurable_const
      have h' := h.payoffs_at (u := fun w : Profile B S × Z => w.2)
        measurable_snd hv' hc hi'
      exact h'.2.2.1 i x
    · intro r hr w
      have ht := (h.truthful w.2).1 (Function.update w.1.1 i x) w.1.2 i r
        (by rw [Function.update_self]; exact hx.1) hr
      simp only [Function.update_self, report_overwrite] at ht
      exact ht
  · intro j x hx
    apply interim_of_pointwise hx.1
    · intro r _
      have hc' := hc.changed j (r := fun _ => r) measurable_const
      have h' := h.payoffs_at (u := fun w : Profile B S × Z => w.2)
        measurable_snd hv hc' hi
      exact h'.2.2.2 j x
    · intro r hr w
      have ht := (h.truthful w.2).2 w.1.1 (Function.update w.1.2 j x) j r
        (by rw [Function.update_self]; exact hx.1) hr
      simp only [Function.update_self, report_overwrite] at ht
      exact ht

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! An independent selector implements the two-rule mixture. Its first
seed is used for the original tie lottery, and its second seed selects
which direct mechanism receives the entire report profile. -/

theorem selector_mean (a b : ℝ) {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) :
    Integrable (fun r => if r ≤ d then b else a) tieSeed ∧
    (∫ r, (if r ≤ d then b else a) ∂tieSeed) = (1 - d) * a + d * b := by
  have he : (fun r : ℝ => if r ≤ d then b else a) =
      fun r => a + (b - a) * eventBit (r ≤ d) := by
    funext r
    by_cases hr : r ≤ d <;> simp [eventBit, hr]
  have hm := (eventBit_average tieSeed (fun r => r ≤ d) measurableSet_Iic).1
  have hi := hm.const_mul (b - a)
  rw [he]
  refine ⟨(integrable_const a).add hi, ?_⟩
  rw [integral_add (integrable_const a) hi, integral_const_mul, tieSeed_cdf hd hd₁]
  simp [integral_const, Measure.real]
  ring

/-- Reassociate three independent draws using Tonelli for nonnegative
functions. This calculation does not assume any continuity in the seed. -/
theorem selector_lintegral {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ]
    {k : X × (ℝ × ℝ) → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ w, k w ∂(ρ.prod (tieSeed.prod tieSeed))) =
      ∫⁻ w, (∫⁻ r, k (w.1, (w.2, r)) ∂tieSeed) ∂(ρ.prod tieSeed) := by
  have hm : Measurable (fun w : (X × ℝ) × ℝ => k (w.1.1, (w.1.2, w.2))) :=
    hk.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hs : Measurable (fun w : X × ℝ => ∫⁻ r, k (w.1, (w.2, r)) ∂tieSeed) :=
    hm.lintegral_prod_right'
  rw [lintegral_prod _ hk.aemeasurable, lintegral_prod _ hs.aemeasurable]
  apply lintegral_congr_ae
  apply Eventually.of_forall
  intro x
  have hx : Measurable (fun w : ℝ × ℝ => k (x, w)) :=
    hk.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ hx.aemeasurable

theorem selector_average {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ]
    {H : X × (ℝ × ℝ) → ℝ} {f g : X × ℝ → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hm : Measurable H)
    (hi : Integrable H (ρ.prod (tieSeed.prod tieSeed)))
    (hf : Integrable f (ρ.prod tieSeed)) (hg : Integrable g (ρ.prod tieSeed))
    (he : ∀ x u r, H (x, (u, r)) = if r ≤ d then g (x, u) else f (x, u)) :
    (∫ w, H w ∂(ρ.prod (tieSeed.prod tieSeed))) =
      (1 - d) * (∫ w, f w ∂(ρ.prod tieSeed)) + d * (∫ w, g w ∂(ρ.prod tieSeed)) := by
  let A : (X × ℝ) × ℝ → X × (ℝ × ℝ) := fun w => (w.1.1, (w.1.2, w.2))
  have hA : Measurable A := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hsec (w : X × ℝ) :
      Integrable (fun r => H (w.1, (w.2, r))) tieSeed ∧
      (∫ r, H (w.1, (w.2, r)) ∂tieSeed) = (1 - d) * f w + d * g w := by
    simp only [he, Prod.mk.eta]
    exact selector_mean (f w) (g w) hd hd₁
  have hav := real_signed_sections (ρ := ρ.prod tieSeed) (ν := tieSeed)
    (F := H) (f := fun w => H (A w)) hi (hm.comp hA)
    (Eventually.of_forall (fun w => (hsec w).1))
    (fun k hk => selector_lintegral (ρ := ρ) (hk.comp hm))
  calc
    _ = ∫ w, (∫ r, H (w.1, (w.2, r)) ∂tieSeed) ∂(ρ.prod tieSeed) := hav.2
    _ = ∫ w, ((1 - d) * f w + d * g w) ∂(ρ.prod tieSeed) :=
      integral_congr_ae (Eventually.of_forall (fun w => (hsec w).2))
    _ = _ := by
      rw [integral_add (hf.const_mul (1 - d)) (hg.const_mul d),
        integral_const_mul, integral_const_mul]

variable {B S : Type*} [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S]
variable {D : B → BuyerPrior} {C : S → SellerPrior}
variable {F : Family B S} {M N : ℝ → Direct B S}

def pairLottery (M N : ℝ → Direct B S) (d : ℝ) (s : ℝ × ℝ) : Direct B S :=
  if s.2 ≤ d then N s.1 else M s.1

theorem pairLottery_bounded (hM : BoundedTruthful F M) (hN : BoundedTruthful F N)
    (d : ℝ) : BoundedTruthful F (pairLottery M N d) := by
  let X := Profile B S × (ℝ × ℝ)
  let T := fun w : Profile B S × (ℝ × ℝ) => (w.1, w.2.1)
  have ht : Measurable T := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hs : MeasurableSet {w : Profile B S × (ℝ × ℝ) | w.2.2 ≤ d} :=
    measurableSet_le (measurable_snd.comp measurable_snd) measurable_const
  constructor
  · intro s v c
    unfold pairLottery
    split
    · exact hN.feasible _ _ _
    · exact hM.feasible _ _ _
  · intro s
    unfold pairLottery
    split
    · exact hN.truthful _
    · exact hM.truthful _
  · intro i j
    have he : {w : Profile B S × (ℝ × ℝ) |
        (i, j) ∈ (pairLottery M N d w.2).allocation w.1.1 w.1.2} =
        ({w : Profile B S × (ℝ × ℝ) | w.2.2 ≤ d} ∩
          T ⁻¹' {w | (i, j) ∈ (N w.2).allocation w.1.1 w.1.2}) ∪
        ({w : Profile B S × (ℝ × ℝ) | w.2.2 ≤ d}ᶜ ∩
          T ⁻¹' {w | (i, j) ∈ (M w.2).allocation w.1.1 w.1.2}) := by
      ext w
      by_cases h : w.2.2 ≤ d <;> simp [pairLottery, h, T]
    rw [he]
    exact (hs.inter (ht (hN.edge i j))).union (hs.compl.inter (ht (hM.edge i j)))
  · intro i
    have he : (fun w : Profile B S × (ℝ × ℝ) =>
        (pairLottery M N d w.2).charge w.1.1 w.1.2 i) =
        fun w => if w.2.2 ≤ d then (N w.2.1).charge w.1.1 w.1.2 i
          else (M w.2.1).charge w.1.1 w.1.2 i := by
      funext w
      by_cases h : w.2.2 ≤ d <;> simp only [pairLottery, h, if_true, if_false]
    rw [he]
    exact Measurable.ite hs ((hN.charge i).comp ht) ((hM.charge i).comp ht)
  · intro j
    have he : (fun w : Profile B S × (ℝ × ℝ) =>
        (pairLottery M N d w.2).receipt w.1.1 w.1.2 j) =
        fun w => if w.2.2 ≤ d then (N w.2.1).receipt w.1.1 w.1.2 j
          else (M w.2.1).receipt w.1.1 w.1.2 j := by
      funext w
      by_cases h : w.2.2 ≤ d <;> simp only [pairLottery, h, if_true, if_false]
    rw [he]
    exact Measurable.ite hs ((hN.receipt j).comp ht) ((hM.receipt j).comp ht)
  · intro s v c i
    unfold pairLottery
    split
    · exact hN.charge_bound _ _ _ _
    · exact hM.charge_bound _ _ _ _
  · intro s v c j
    unfold pairLottery
    split
    · exact hN.receipt_bound _ _ _ _
    · exact hM.receipt_bound _ _ _ _

theorem pairLottery_means (L : MarketLaw D C)
    (hM : BoundedTruthful F M) (hN : BoundedTruthful F N)
    {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) :
    L.randomNet (tieSeed.prod tieSeed) (pairLottery M N d) =
      (1 - d) * L.expectedNet M + d * L.expectedNet N ∧
    L.randomWelfare (tieSeed.prod tieSeed) (pairLottery M N d) =
      (1 - d) * L.expectedWelfare M + d * L.expectedWelfare N := by
  have hB := (pairLottery_bounded hM hN d).bayesian L (tieSeed.prod tieSeed)
  constructor
  · refine selector_average (ρ := L.joint) (H := realizedNet (pairLottery M N d))
      (f := realizedNet M) (g := realizedNet N) hd hd₁
      hB.net_measurable hB.net_integrable (hM.net_integrable L)
      (hN.net_integrable L) ?_
    intro x u r
    by_cases h : r ≤ d <;> simp [realizedNet, pairLottery, h]
  · refine selector_average (ρ := L.joint) (H := realizedWelfare (pairLottery M N d))
      (f := realizedWelfare M) (g := realizedWelfare N) hd hd₁
      hB.welfare_measurable hB.welfare_integrable (hM.welfare_integrable L)
      (hN.welfare_integrable L) ?_
    intro x u r
    by_cases h : r ≤ d <;> simp [realizedWelfare, pairLottery, h]

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! Attainable welfare and the second-best supremum. The budget condition
is an expected inequality, imposed on the entire randomized mechanism. -/

variable {B S : Type*} [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S]
variable {D : B → BuyerPrior} {C : S → SellerPrior}
variable {F : Family B S} {L : MarketLaw D C}

inductive Attainable (L : MarketLaw D C) (F : Family B S) : ℝ → Prop where
  | lottery {Z : Type} [MeasurableSpace Z] (ρ : Measure Z) [IsProbabilityMeasure ρ]
      (M : Z → Direct B S) (h : BayesianIR L F ρ M) (hnet : 0 ≤ L.randomNet ρ M) :
      Attainable L F (L.randomWelfare ρ M)

def MarketLaw.secondBest (L : MarketLaw D C) (F : Family B S) : ℝ :=
  sSup {w | Attainable L F w}

theorem emptyLottery_attainable (L : MarketLaw D C) (F : Family B S) :
    Attainable L F (L.expectedWelfare emptyLottery) := by
  exact Attainable.lottery tieSeed emptyLottery
    ((emptyLottery_bounded F).bayesian L tieSeed) (emptyLottery_net L).ge

theorem Attainable.le_firstBest {w : ℝ} (h : Attainable L F w)
    (p : Allocation B S → ℕ) (hp : Function.Injective p) :
    w ≤ L.firstBest F p := by
  cases h with
  | lottery ρ M hM _ => exact hM.welfare_le p hp

theorem MarketLaw.attainable_bdd (L : MarketLaw D C) (F : Family B S)
    (p : Allocation B S → ℕ) (hp : Function.Injective p) :
    BddAbove {w | Attainable L F w} :=
  ⟨L.firstBest F p, fun _ hw => Attainable.le_firstBest hw p hp⟩

theorem Attainable.le_secondBest {w : ℝ} (h : Attainable L F w)
    (p : Allocation B S → ℕ) (hp : Function.Injective p) :
    w ≤ L.secondBest F :=
  le_csSup (L.attainable_bdd F p hp) h

theorem MarketLaw.secondBest_le_firstBest (L : MarketLaw D C) (F : Family B S)
    (p : Allocation B S → ℕ) (hp : Function.Injective p) :
    L.secondBest F ≤ L.firstBest F p := by
  apply csSup_le (show {w | Attainable L F w}.Nonempty from
    ⟨_, emptyLottery_attainable L F⟩)
  intro w hw
  exact Attainable.le_firstBest hw p hp

/-- The supremum can be approached by actual admissible Bayesian
mechanisms. This direction will be used on finite seller distributions. -/
theorem MarketLaw.approximate_secondBest (L : MarketLaw D C) (F : Family B S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w, Attainable L F w ∧ L.secondBest F - ε < w := by
  by_contra hn
  have hle : L.secondBest F ≤ L.secondBest F - ε := by
    apply csSup_le (show {w | Attainable L F w}.Nonempty from
      ⟨_, emptyLottery_attainable L F⟩)
    intro w hw
    exact le_of_not_gt (fun hgt => hn ⟨w, hw, hgt⟩)
  linarith only [hle, hε]

/-- Finite bilateral tests produce an actual randomized, universally
truthful mechanism with an expected budget surplus of at least zero.
The welfare loss can be made smaller than any positive tolerance. -/
theorem approximate_mechanism_of_bilateral_tests (L : MarketLaw D C)
    (F : Family B S) (p : Allocation B S → ℕ) (hp : Function.Injective p)
    {a ε : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hε : 0 < ε)
    (htest : ∀ t : ℝ, 0 < t → t < 1 → BilateralTests t a) :
    ∃ M : ℝ × ℝ → Direct B S, BoundedTruthful F M ∧
      BayesianIR L F (tieSeed.prod tieSeed) M ∧
      0 ≤ L.randomNet (tieSeed.prod tieSeed) M ∧
      a * L.firstBest F p - ε ≤ L.randomWelfare (tieSeed.prod tieSeed) M := by
  obtain ⟨M, N, hM, hN, d, hd, hd₁, hn, hw⟩ :=
    balanced_pair_of_bilateral_tests L F p hp ha ha₁ htest ε hε
  have hB := pairLottery_bounded hM hN d
  have he := pairLottery_means L hM hN hd hd₁
  refine ⟨pairLottery M N d, hB, hB.bayesian L _, ?_, ?_⟩
  · rw [he.1]
    exact hn
  · rw [he.2]
    exact hw

/-- A conditional reduction for the full second-best welfare supremum.
The hypotheses still include the bilateral finite-menu inequalities. -/
theorem secondBest_of_bilateral_tests (L : MarketLaw D C)
    (F : Family B S) (p : Allocation B S → ℕ) (hp : Function.Injective p)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (htest : ∀ t : ℝ, 0 < t → t < 1 → BilateralTests t a) :
    a * L.firstBest F p ≤ L.secondBest F := by
  apply le_of_not_gt
  intro hlt
  let ε := (a * L.firstBest F p - L.secondBest F) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  obtain ⟨M, _, hM, hnet, hw⟩ := approximate_mechanism_of_bilateral_tests
    L F p hp ha ha₁ hε htest
  have hatt := Attainable.lottery (tieSeed.prod tieSeed) M hM hnet
  have hle := le_trans hw (hatt.le_secondBest p hp)
  unfold ε at hle
  linarith only [hle, hlt]

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! Buyer incentive bounds without a density or an envelope derivative.
The layers below discretize interim trade probability, leaving both the
buyer type space and the seller-specific allocations unrestricted. -/

theorem integral_finite_real_sum {X I : Type*} [MeasurableSpace X]
    {μ : Measure X} (s : Finset I) (f : I → X → ℝ)
    (hi : ∀ i, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi' ih =>
    simp only [Finset.sum_insert hi']
    rw [integral_add (hi i) (integrable_finite_real_sum s f hi), ih]

variable {ν : Measure ℝ} {q P b : ℝ → ℝ}

theorem ValueLaw.supported_ae (h : ValueLaw ν id) :
    ∀ᵐ x ∂ν, SupportedType ν x := by
  have hr : ∀ᵐ x ∂ν, ∀ a d : ℚ,
      ν (Set.Ioo (a : ℝ) (d : ℝ)) = 0 → x ∉ Set.Ioo (a : ℝ) (d : ℝ) := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro d
    by_cases hz : ν (Set.Ioo (a : ℝ) (d : ℝ)) = 0
    · have he : ∀ᵐ x ∂ν, x ∉ Set.Ioo (a : ℝ) (d : ℝ) := by
        rw [ae_iff]
        simp only [not_not]
        exact hz
      exact he.mono (fun _ hx _ => hx)
    · exact Eventually.of_forall (fun _ hzero => (hz hzero).elim)
  apply (h.nonneg.and hr).mono
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro l r hl hr' hz
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn hl
  obtain ⟨d, hxd, hd⟩ := exists_rat_btwn hr'
  have hsub : Set.Ioo (a : ℝ) (d : ℝ) ⊆ Set.Ioo l r := by
    intro y hy
    exact ⟨lt_trans ha hy.1, lt_trans hy.2 hd⟩
  have hzero : ν (Set.Ioo (a : ℝ) (d : ℝ)) = 0 :=
    le_antisymm (le_trans (measure_mono hsub) hz.le) bot_le
  exact hx.2 a d hzero ⟨hax, hxd⟩

/-- The buyer's interim allocation and payment. Incentives are imposed
at every supported type against all nonnegative reports. -/
structure BuyerMenuIC (ν : Measure ℝ) (q P : ℝ → ℝ) : Prop where
  bounds : ∀ x, SupportedType ν x → 0 ≤ q x ∧ q x ≤ 1
  ir : ∀ x, SupportedType ν x → 0 ≤ x * q x - P x
  ic : ∀ x, SupportedType ν x → ∀ y, 0 ≤ y →
    x * q y - P y ≤ x * q x - P x

theorem BuyerMenuIC.mono (h : BuyerMenuIC ν q P) {x y : ℝ}
    (hx : SupportedType ν x) (hy : SupportedType ν y) (hxy : x ≤ y) :
    q x ≤ q y := by
  rcases lt_or_eq_of_le hxy with hxy | hxy
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hxy)
    linarith only [h.ic x hx y hy.1, h.ic y hy x hx.1]
  · rw [hxy]

def layerTypes (ν : Measure ℝ) (q : ℝ → ℝ) (n k : ℕ) : Set ℝ :=
  {x | SupportedType ν x ∧ (k : ℝ) + 1 ≤ (n : ℝ) * q x}

def layerGate (ν : Measure ℝ) (q : ℝ → ℝ) (n k : ℕ) (x : ℝ) : Prop :=
  ∃ y ∈ layerTypes ν q n k, y ≤ x

def layerPrice (ν : Measure ℝ) (q : ℝ → ℝ) (n k : ℕ) : ℝ :=
  sInf (layerTypes ν q n k)

def layerMass (ν : Measure ℝ) (q : ℝ → ℝ) (n k : ℕ) : ℝ :=
  ν.real {x | layerGate ν q n k x}

theorem layerGate_upper (ν : Measure ℝ) (q : ℝ → ℝ) (n k : ℕ) :
    UpperEvent (layerGate ν q n k) := by
  rintro x x' hxx' ⟨y, hy, hyx⟩
  exact ⟨y, hy, le_trans hyx hxx'⟩

theorem layerGate_measurable (ν : Measure ℝ) (q : ℝ → ℝ) (n k : ℕ) :
    MeasurableSet {x | layerGate ν q n k x} :=
  (layerGate_upper ν q n k).measurable measurable_id

theorem BuyerMenuIC.gate_iff (h : BuyerMenuIC ν q P) (n k : ℕ)
    {x : ℝ} (hx : SupportedType ν x) :
    layerGate ν q n k x ↔ (k : ℝ) + 1 ≤ (n : ℝ) * q x := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact le_trans hy.2 (mul_le_mul_of_nonneg_left (h.mono hy.1 hx hyx)
      (Nat.cast_nonneg n))
  · intro hq
    exact ⟨x, ⟨hx, hq⟩, le_rfl⟩

/-- A finite sequence of imitation inequalities bounds the rent of a
buyer reaching level l. The infimum defining a level's price need not
itself be an eligible report. -/
theorem BuyerMenuIC.layer_rent (h : BuyerMenuIC ν q P) (n l : ℕ) :
    ∀ x, SupportedType ν x → (l : ℝ) ≤ (n : ℝ) * q x →
      (l : ℝ) * x - (∑ k ∈ Finset.range l, layerPrice ν q n k) ≤
        (n : ℝ) * (x * q x - P x) := by
  induction l with
  | zero =>
    intro x hx _
    simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (h.ir x hx)
  | succ l ih =>
    intro x hx hlev
    rw [Nat.cast_succ] at hlev
    have hne : (layerTypes ν q n l).Nonempty := ⟨x, hx, hlev⟩
    have hlow : ((l : ℝ) + 1) * x -
        (∑ k ∈ Finset.range l, layerPrice ν q n k) -
        (n : ℝ) * (x * q x - P x) ≤ layerPrice ν q n l := by
      change ((l : ℝ) + 1) * x -
        (∑ k ∈ Finset.range l, layerPrice ν q n k) -
        (n : ℝ) * (x * q x - P x) ≤ sInf (layerTypes ν q n l)
      apply le_csInf hne
      intro y hy
      have hy' : (l : ℝ) + 1 ≤ (n : ℝ) * q y := hy.2
      rcases le_total y x with hyx | hxy
      · have hprev := ih y hy.1 (by linarith only [hy'])
        have him := mul_le_mul_of_nonneg_left (h.ic x hx y hy.1.1)
          (Nat.cast_nonneg (α := ℝ) n)
        have hstep := mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr hyx)
        linarith only [hprev, him, hstep]
      · have hprev := ih x hx (by linarith only [hlev])
        linarith only [hprev, hxy]
    rw [Nat.cast_succ, Finset.sum_range_succ]
    linarith only [hlow]

theorem real_layer_bracket (n : ℕ) : ∀ r : ℝ, 0 ≤ r → r ≤ (n : ℝ) →
    ∃ l : ℕ, l ≤ n ∧ (l : ℝ) ≤ r ∧ r < (l : ℝ) + 1 := by
  induction n with
  | zero =>
    intro r hr hr'
    rw [Nat.cast_zero] at hr'
    exact ⟨0, le_rfl, by simpa using hr, by simp only [Nat.cast_zero]; linarith⟩
  | succ n ih =>
    intro r hr hr'
    rcases le_or_gt r (n : ℝ) with hle | hgt
    · obtain ⟨l, hl, h₁, h₂⟩ := ih r hr hle
      exact ⟨l, Nat.le.step hl, h₁, h₂⟩
    · rcases lt_or_eq_of_le hr' with hlt | heq
      · rw [Nat.cast_succ] at hlt
        exact ⟨n, Nat.le_succ n, hgt.le, hlt⟩
      · exact ⟨n + 1, le_rfl, heq.ge, by rw [heq]; exact lt_add_of_pos_right _ zero_lt_one⟩

/-- At a supported value the gates select a prefix of the layers. This
identity applies to any weights, including the level prices. -/
theorem BuyerMenuIC.layer_prefix (h : BuyerMenuIC ν q P) (n : ℕ)
    {x : ℝ} (hx : SupportedType ν x) :
    ∃ l : ℕ, l ≤ n ∧ (l : ℝ) ≤ (n : ℝ) * q x ∧
      (n : ℝ) * q x < (l : ℝ) + 1 ∧
      ∀ w : ℕ → ℝ,
        (∑ k ∈ Finset.range n, w k * eventBit (layerGate ν q n k x)) =
          ∑ k ∈ Finset.range l, w k := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hb := h.bounds x hx
  obtain ⟨l, hl, hlo, hhi⟩ := real_layer_bracket n ((n : ℝ) * q x)
    (mul_nonneg hn hb.1) (mul_le_of_le_one_right hn hb.2)
  refine ⟨l, hl, hlo, hhi, ?_⟩
  intro w
  have he : (∑ k ∈ Finset.range l, w k * eventBit (layerGate ν q n k x)) =
      ∑ k ∈ Finset.range n, w k * eventBit (layerGate ν q n k x) := by
    apply Finset.sum_subset (Finset.range_mono hl)
    intro k _ hk
    have hlk : l ≤ k := le_of_not_gt (fun ht => hk (Finset.mem_range.mpr ht))
    have hcast : (l : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlk
    have hno : ¬ layerGate ν q n k x := by
      intro hgate
      have hh := (h.gate_iff n k hx).mp hgate
      linarith only [hh, hhi, hcast]
    simp [eventBit, hno]
  rw [← he]
  apply Finset.sum_congr rfl
  intro k hk
  have hkl : k + 1 ≤ l := Finset.mem_range.mp hk
  have hcast : ((k + 1 : ℕ) : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hkl
  rw [Nat.cast_succ] at hcast
  have hgate := (h.gate_iff n k hx).mpr (le_trans hcast hlo)
  simp [eventBit, hgate]

theorem BuyerMenuIC.payment_pointwise (h : BuyerMenuIC ν q P) (n : ℕ)
    {x : ℝ} (hx : SupportedType ν x) :
    (n : ℝ) * P x ≤ x + ∑ k ∈ Finset.range n,
      layerPrice ν q n k * eventBit (layerGate ν q n k x) := by
  obtain ⟨l, _, hlo, hhi, he⟩ := h.layer_prefix n hx
  rw [he (layerPrice ν q n)]
  have hrent := h.layer_rent n l x hx hlo
  have hround := mul_le_mul_of_nonneg_right hhi.le hx.1
  linarith only [hrent, hround]

variable [IsProbabilityMeasure ν]

theorem layerMass_mem (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (q : ℝ → ℝ) (n k : ℕ) : layerMass ν q n k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, probability_mass_le_one _⟩

theorem layerPrice_revenue (hb : UpperInverse (valueTail ν id) b)
    (q : ℝ → ℝ) (n k : ℕ) :
    layerPrice ν q n k * layerMass ν q n k ≤ rankRevenue b (layerMass ν q n k) := by
  have hm := layerMass_mem ν q n k
  rcases eq_or_lt_of_le hm.1 with hz | hp
  · rw [← hz, mul_zero, rankRevenue_zero]
  · have hsub : {x | layerGate ν q n k x} ⊆ {x | layerPrice ν q n k ≤ id x} := by
      rintro x ⟨y, hy, hyx⟩
      have hbd : BddBelow (layerTypes ν q n k) := ⟨0, fun _ ht => ht.1.1⟩
      exact le_trans (csInf_le hbd hy) hyx
    have ht : layerMass ν q n k ≤ valueTail ν id (layerPrice ν q n k) :=
      probability_mass_mono hsub
    have hle := (hb _ hp hm.2 _).mp ht
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hle hp.le

theorem layer_average (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (q : ℝ → ℝ) (n : ℕ) (w : ℕ → ℝ) :
    Integrable (fun x => ∑ k ∈ Finset.range n,
      w k * eventBit (layerGate ν q n k x)) ν ∧
    (∫ x, ∑ k ∈ Finset.range n, w k * eventBit (layerGate ν q n k x) ∂ν) =
      ∑ k ∈ Finset.range n, w k * layerMass ν q n k := by
  let f := fun k x => w k * eventBit (layerGate ν q n k x)
  have hav (k : ℕ) := eventBit_average ν (layerGate ν q n k)
    (layerGate_measurable ν q n k)
  have hi (k : ℕ) : Integrable (f k) ν := (hav k).1.const_mul (w k)
  refine ⟨integrable_finite_real_sum (Finset.range n) f hi, ?_⟩
  rw [integral_finite_real_sum (Finset.range n) f hi]
  apply Finset.sum_congr rfl
  intro k _
  unfold f
  rw [integral_const_mul, (hav k).2]
  rfl

/-- The expected buyer payment is bounded by a sum of posted-price
revenues and a rounding error of one buyer mean before division by n. -/
theorem BuyerMenuIC.payment_layers (h : BuyerMenuIC ν q P)
    (hv : ValueLaw ν id) (hb : UpperInverse (valueTail ν id) b)
    (hi : Integrable P ν) (n : ℕ) :
    (n : ℝ) * (∫ x, P x ∂ν) ≤ (∫ x, x ∂ν) +
      ∑ k ∈ Finset.range n, rankRevenue b (layerMass ν q n k) := by
  have he := layer_average ν q n (layerPrice ν q n)
  have hle : (∫ x, (n : ℝ) * P x ∂ν) ≤
      ∫ x, x + ∑ k ∈ Finset.range n,
        layerPrice ν q n k * eventBit (layerGate ν q n k x) ∂ν := by
    apply integral_mono_ae (hi.const_mul (n : ℝ)) (hv.integrable.add he.1)
    exact hv.supported_ae.mono (fun _ hx => h.payment_pointwise n hx)
  have hid : Integrable (fun x : ℝ => x) ν := hv.integrable
  rw [integral_const_mul, integral_add hid he.1, he.2] at hle
  exact le_trans hle (add_le_add le_rfl
    (Finset.sum_le_sum (fun k _ => layerPrice_revenue hb q n k)))

theorem BuyerMenuIC.layer_total (h : BuyerMenuIC ν q P)
    (hv : ValueLaw ν id) (hi : Integrable q ν) (n : ℕ) :
    (n : ℝ) * (∫ x, q x ∂ν) - 1 ≤ ∑ k ∈ Finset.range n, layerMass ν q n k := by
  have he := layer_average ν q n (fun _ => 1)
  have hle : (∫ x, (n : ℝ) * q x - 1 ∂ν) ≤
      ∫ x, ∑ k ∈ Finset.range n, (1 : ℝ) * eventBit (layerGate ν q n k x) ∂ν := by
    apply integral_mono_ae ((hi.const_mul (n : ℝ)).sub (integrable_const 1)) he.1
    apply hv.supported_ae.mono
    intro x hx
    obtain ⟨l, _, _, hhi, hid⟩ := h.layer_prefix n hx
    change (n : ℝ) * q x - 1 ≤
      ∑ k ∈ Finset.range n, (1 : ℝ) * eventBit (layerGate ν q n k x)
    rw [hid (fun _ => 1)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    linarith only [hhi]
  rw [integral_sub (hi.const_mul (n : ℝ)) (integrable_const 1),
    integral_const_mul, he.2] at hle
  simpa [integral_const, Measure.real] using hle

/-! Truncated mass inequalities. A fraction of a layer can be assigned
to either side of a real threshold z. This avoids a second rounding loss. -/

def tailSlice (z : ℝ) (k : ℕ) : ℝ :=
  max ((k : ℝ) + 1 - z) 0 - max ((k : ℝ) - z) 0

theorem tailSlice_bounds (z : ℝ) (k : ℕ) :
    0 ≤ tailSlice z k ∧ tailSlice z k ≤ 1 := by
  unfold tailSlice
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · have h₁ : (k : ℝ) - z ≤ max ((k : ℝ) - z) 0 := le_max_left _ _
    have h₂ : 0 ≤ max ((k : ℝ) - z) 0 := le_max_right _ _
    apply sub_le_iff_le_add.mpr
    apply max_le <;> linarith

theorem tailSlice_sum {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    (∑ k ∈ Finset.range n, tailSlice z k) = max ((n : ℝ) - z) 0 := by
  induction n with
  | zero => simp [max_eq_right (neg_nonpos.mpr hz)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, tailSlice, Nat.cast_succ]
    ring

theorem BuyerMenuIC.layer_hinge_budget (h : BuyerMenuIC ν q P)
    (hv : ValueLaw ν id) (n : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    {g : ℝ → ℝ} (hi : Integrable g ν)
    (hcover : ∀ᵐ v ∂ν, (n : ℝ) * q v - z ≤ g v ∧ 0 ≤ g v) :
    (∑ k ∈ Finset.range n, min (layerMass ν q n k) x) ≤
      z * x + ∫ v, g v ∂ν := by
  have hav := layer_average ν q n (tailSlice z)
  have htail : (∑ k ∈ Finset.range n, tailSlice z k * layerMass ν q n k) ≤
      ∫ v, g v ∂ν := by
    rw [← hav.2]
    apply integral_mono_ae hav.1 hi
    apply (hv.supported_ae.and hcover).mono
    intro v hv'
    obtain ⟨l, _, hlo, _, he⟩ := h.layer_prefix n hv'.1
    change (∑ k ∈ Finset.range n,
      tailSlice z k * eventBit (layerGate ν q n k v)) ≤ g v
    rw [he (tailSlice z), tailSlice_sum hz]
    exact max_le (le_trans (sub_le_sub_right hlo z) hv'.2.1) hv'.2.2
  have hcoef : (∑ k ∈ Finset.range n, (1 - tailSlice z k)) ≤ z := by
    rw [Finset.sum_sub_distrib, tailSlice_sum hz, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    linarith only [le_max_left ((n : ℝ) - z) 0]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ((1 - tailSlice z k) * x +
        tailSlice z k * layerMass ν q n k) := by
      apply Finset.sum_le_sum
      intro k _
      have hd := tailSlice_bounds z k
      have h₁ := mul_le_mul_of_nonneg_left (min_le_right (layerMass ν q n k) x)
        (sub_nonneg.mpr hd.2)
      have h₂ := mul_le_mul_of_nonneg_left (min_le_left (layerMass ν q n k) x) hd.1
      linear_combination h₁ + h₂
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hcoef hx) htail

/-- A seller-specific allocation can be arbitrary in the buyer report.
Only its weighted average q has to obey the buyer's interim incentives. -/
theorem BuyerMenuIC.layer_hinges (h : BuyerMenuIC ν q P)
    (hv : ValueLaw ν id) {I : Type*} (G : Finset I) (π : I → ℝ)
    (A : I → ℝ → ℝ) (hπ : ∀ i ∈ G, 0 ≤ π i)
    (hi : ∀ i, Integrable (A i) ν)
    (hA : ∀ᵐ v ∂ν, ∀ i ∈ G, 0 ≤ A i v ∧ A i v ≤ 1)
    (hq : ∀ᵐ v ∂ν, q v = ∑ i ∈ G, π i * A i v)
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ k ∈ Finset.range n, min (layerMass ν q n k) x) ≤
      (n : ℝ) * ∑ i ∈ G, π i * min (∫ v, A i v ∂ν) x := by
  let Y := fun i => ∫ v, A i v ∂ν
  let d := fun i => if x ≤ Y i then (1 : ℝ) else 0
  let f := fun i v => if x ≤ Y i then (0 : ℝ) else A i v
  let W := ∑ i ∈ G, π i * d i
  let g := fun v => ∑ i ∈ G, π i * f i v
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hd (i : I) : 0 ≤ d i := by
    unfold d
    split <;> simp
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i hi' => mul_nonneg (hπ i hi') (hd i))
  have hf (i : I) : Integrable (f i) ν := by
    by_cases hxy : x ≤ Y i
    · simp [f, hxy]
    · simpa only [f, if_neg hxy] using hi i
  have hg : Integrable g ν := integrable_finite_real_sum G
    (fun i v => π i * f i v) (fun i => (hf i).const_mul (π i))
  have hcover : ∀ᵐ v ∂ν, (n : ℝ) * q v - (n : ℝ) * W ≤ (n : ℝ) * g v ∧
      0 ≤ (n : ℝ) * g v := by
    apply (hA.and hq).mono
    intro v hv'
    have hpoint (i : I) (hi' : i ∈ G) :
        A i v ≤ d i + f i v ∧ 0 ≤ f i v := by
      have hb := hv'.1 i hi'
      by_cases hxy : x ≤ Y i
      · simpa [d, f, hxy] using hb.2
      · simpa [d, f, hxy] using hb.1
    have hle : q v ≤ W + g v := by
      rw [hv'.2]
      unfold W g
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi'
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpoint i hi').1 (hπ i hi')
    have hpos : 0 ≤ g v := Finset.sum_nonneg
      (fun i hi' => mul_nonneg (hπ i hi') (hpoint i hi').2)
    refine ⟨?_, mul_nonneg hn hpos⟩
    have hh := mul_le_mul_of_nonneg_left hle hn
    linarith only [hh]
  have hid : W * x + (∫ v, g v ∂ν) = ∑ i ∈ G, π i * min (Y i) x := by
    unfold W g
    rw [integral_finite_real_sum G (fun i v => π i * f i v)
      (fun i => (hf i).const_mul (π i)), Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    by_cases hxy : x ≤ Y i
    · simp [f, d, hxy, min_eq_right hxy]
    · have he : min (Y i) x = Y i := min_eq_left (le_of_not_ge hxy)
      rw [he]
      simp only [f, d, if_neg hxy, mul_zero, zero_mul, zero_add]
      rfl
  have hbound := h.layer_hinge_budget hv n hx (mul_nonneg hn hW)
    (hg.const_mul (n : ℝ)) hcover
  rw [integral_const_mul] at hbound
  change _ ≤ (n : ℝ) * ∑ i ∈ G, π i * min (Y i) x
  rw [← hid]
  linear_combination hbound

/-- The welfare of any fractional allocation is bounded by the welfare
of a top fraction having exactly the same mass. -/
theorem ValueLaw.fractional_welfare (hv : ValueLaw ν id)
    (hb : UpperInverse (valueTail ν id) b) {A : ℝ → ℝ}
    (hi : Integrable A ν) (hA : ∀ᵐ v ∂ν, 0 ≤ A v ∧ A v ≤ 1) :
    Integrable (fun v => v * A v) ν ∧
    (∫ v, v * A v ∂ν) ≤ rankWelfare ν id b (∫ v, A v ∂ν) := by
  have hnonneg : 0 ≤ ∫ v, A v ∂ν := integral_nonneg_of_ae (hA.mono (fun _ h => h.1))
  have hone : (∫ v, A v ∂ν) ≤ 1 := by
    have hh := integral_mono_ae hi (integrable_const (1 : ℝ))
      (hA.mono (fun _ h => h.2))
    simpa [integral_const, Measure.real] using hh
  have hval : Integrable (fun v => v * A v) ν := by
    refine Integrable.mono' hv.integrable.norm
      (hv.integrable.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    apply hA.mono
    intro v hv'
    change ‖v * A v‖ ≤ ‖v‖
    rw [norm_mul, Real.norm_eq_abs (A v), abs_of_nonneg hv'.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hv'.2
  refine ⟨hval, (hv.le_rank_iff hb hnonneg hone).mpr ?_⟩
  intro p
  have hle : (∫ v, v * A v ∂ν) ≤ ∫ v, max (id v - p) 0 + p * A v ∂ν := by
    apply integral_mono_ae hval ((hv.int_excess p).add (hi.const_mul p))
    apply hA.mono
    intro v hv'
    change v * A v ≤ max (v - p) 0 + p * A v
    rcases le_total p v with hp | hp
    · rw [max_eq_left (sub_nonneg.mpr hp)]
      have hh := mul_le_of_le_one_right (sub_nonneg.mpr hp) hv'.2
      linarith only [hh]
    · rw [max_eq_right (sub_nonpos.mpr hp)]
      have hh := mul_le_mul_of_nonneg_right hp hv'.1
      linarith only [hh]
  rw [integral_add (hv.int_excess p) (hi.const_mul p), integral_const_mul,
    mul_comm p] at hle
  exact hle

end

noncomputable section

open scoped Classical BigOperators

/-! Finite concave comparison from the inequalities for all truncations.
The proof removes the highest remaining contact rank. It does not assume
that ranks are distinct or that the seller weights are equal. -/

theorem concave_chord_real {f : ℝ → ℝ} {c x y z : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc 0 c) f)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ c) (hxz : x < z) :
    (z - y) * f x + (y - x) * f z ≤ (z - x) * f y := by
  let d := (y - x) / (z - x)
  have hden := sub_pos.mpr hxz
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hxy) hden.le
  have hd₁ : d ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hid : d * (z - x) = y - x := div_mul_cancel₀ _ hden.ne'
  have hm : x ∈ Set.Icc (0 : ℝ) c := ⟨hx, le_trans hxz.le hz⟩
  have hn : z ∈ Set.Icc (0 : ℝ) c := ⟨le_trans hx hxz.le, hz⟩
  have h := hf.2 hm hn (sub_nonneg.mpr hd₁) hd (by ring)
  simp only [smul_eq_mul] at h
  have he : (1 - d) * x + d * z = y := by linear_combination hid
  rw [he] at h
  have hh := mul_le_mul_of_nonneg_left h hden.le
  linear_combination hh + (f x - f z) * hid

theorem concave_remove_chord {f : ℝ → ℝ} {b c : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc 0 c) f)
    (hm : MonotoneOn f (Set.Icc 0 c)) (hb : 0 ≤ b) (hbc : b < c) :
    ∃ d : ℝ, 0 ≤ d ∧ d * (c - b) = f c - f b ∧
      ConcaveOn ℝ (Set.Icc 0 b) (fun x => f x - d * x) ∧
      MonotoneOn (fun x => f x - d * x) (Set.Icc 0 b) ∧
      ∀ x, b ≤ x → x ≤ c → f b + d * (x - b) ≤ f x := by
  let d := (f c - f b) / (c - b)
  have hden := sub_pos.mpr hbc
  have hc := le_trans hb hbc.le
  have hfb := hm (show b ∈ Set.Icc (0 : ℝ) c from ⟨hb, hbc.le⟩)
    (show c ∈ Set.Icc (0 : ℝ) c from ⟨hc, le_rfl⟩) hbc.le
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hfb) hden.le
  have hid : d * (c - b) = f c - f b := div_mul_cancel₀ _ hden.ne'
  refine ⟨d, hd, hid, ⟨convex_Icc 0 b, ?_⟩, ?_, ?_⟩
  · intro x hx y hy a e ha he hae
    have hx' : x ∈ Set.Icc (0 : ℝ) c := ⟨hx.1, le_trans hx.2 hbc.le⟩
    have hy' : y ∈ Set.Icc (0 : ℝ) c := ⟨hy.1, le_trans hy.2 hbc.le⟩
    have h := hf.2 hx' hy' ha he hae
    simp only [smul_eq_mul] at h ⊢
    linear_combination h
  · intro x hx y hy hxy
    have hyc := lt_of_le_of_lt hy.2 hbc
    have hxc := lt_of_le_of_lt hxy hyc
    have h₁ := concave_chord_real hf hy.1 hy.2 hbc.le le_rfl hyc
    have h₂ : d * (c - y) ≤ f c - f y := by
      apply le_of_mul_le_mul_left _ hden
      linear_combination h₁ + (c - y) * hid
    have h₃ := concave_chord_real hf hx.1 hxy hyc.le le_rfl hxc
    have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hxy)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hyc)
    linear_combination h₃ + h₄
  · intro x hbx hxc
    have h := concave_chord_real hf hb hbx hxc le_rfl hbc
    apply le_of_mul_le_mul_left _ hden
    linear_combination h + (x - b) * hid

/-- The left-hand ranks need satisfy only the truncated sum inequalities.
The right-hand weights need not be normalized. -/
theorem finite_hinge_concave {I J : Type*} (A : Finset I) (G : Finset J)
    (s : I → ℝ) (y w : J → ℝ)
    (hs : ∀ i ∈ A, 0 ≤ s i) (hy : ∀ j ∈ G, 0 ≤ y j)
    (hw : ∀ j ∈ G, 0 ≤ w j)
    (hhinge : ∀ x : ℝ, 0 ≤ x →
      (∑ i ∈ A, min (s i) x) ≤ ∑ j ∈ G, w j * min (y j) x)
    {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ} (hf₀ : f 0 = 0)
    (hf : ConcaveOn ℝ (Set.Icc 0 c) f)
    (hm : MonotoneOn f (Set.Icc 0 c)) :
    (∑ i ∈ A, f (min (s i) c)) ≤ ∑ j ∈ G, w j * f (min (y j) c) := by
  let H := fun r : ℝ => A.filter (fun i => s i < r)
  have aux (n : ℕ) : ∀ (r : ℝ) (g : ℝ → ℝ), 0 ≤ r → (H r).card < n →
      g 0 = 0 → ConcaveOn ℝ (Set.Icc 0 r) g → MonotoneOn g (Set.Icc 0 r) →
      (∑ i ∈ A, g (min (s i) r)) ≤ ∑ j ∈ G, w j * g (min (y j) r) := by
    induction n with
    | zero =>
      intro r g _ hcard
      exact (Nat.not_lt_zero _ hcard).elim
    | succ n ih =>
      intro r g hr hcard hg₀ hg hmg
      rcases eq_or_lt_of_le hr with hr | hr
      · subst r
        have h₁ : (∑ i ∈ A, g (min (s i) 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [min_eq_right (hs i hi), hg₀]
        have h₂ : (∑ j ∈ G, w j * g (min (y j) 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [min_eq_right (hy j hj), hg₀, mul_zero]
        rw [h₁, h₂]
      obtain ⟨b, hb, hbr, hgap, hsmall⟩ : ∃ b : ℝ, 0 ≤ b ∧ b < r ∧
          (∀ i ∈ A, s i < r → s i ≤ b) ∧
          (b = 0 ∨ (H b).card < (H r).card) := by
        by_cases hne : (H r).Nonempty
        · obtain ⟨i, hi, hmax⟩ := (H r).exists_max_image s hne
          obtain ⟨hiA, hir⟩ := Finset.mem_filter.mp hi
          have hsub : H (s i) ⊂ H r := by
            constructor
            · intro k hk
              obtain ⟨hkA, hki⟩ := Finset.mem_filter.mp hk
              exact Finset.mem_filter.mpr ⟨hkA, lt_trans hki hir⟩
            · intro hback
              exact (lt_irrefl (s i)) (Finset.mem_filter.mp (hback hi)).2
          exact ⟨s i, hs i hiA, hir,
            fun k hk hkr => hmax k (Finset.mem_filter.mpr ⟨hk, hkr⟩),
            Or.inr (Finset.card_lt_card hsub)⟩
        · exact ⟨0, le_rfl, hr,
            fun i hi hir => (hne ⟨i, Finset.mem_filter.mpr ⟨hi, hir⟩⟩).elim,
            Or.inl rfl⟩
      obtain ⟨d, hd, hid, hconc, hmono, hchord⟩ := concave_remove_chord hg hmg hb hbr
      let u := fun x => g x - d * x
      have hu₀ : u 0 = 0 := by simp [u, hg₀]
      have hrec : (∑ i ∈ A, u (min (s i) b)) ≤
          ∑ j ∈ G, w j * u (min (y j) b) := by
        rcases hsmall with hzero | hlt
        · subst b
          have h₁ : (∑ i ∈ A, u (min (s i) 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            rw [min_eq_right (hs i hi), hu₀]
          have h₂ : (∑ j ∈ G, w j * u (min (y j) 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [min_eq_right (hy j hj), hu₀, mul_zero]
          rw [h₁, h₂]
        · have hle : (H r).card ≤ n := Nat.lt_succ_iff.mp hcard
          exact ih b u hb (lt_of_lt_of_le hlt hle) hu₀ hconc hmono
      have hleft (i : I) (hi : i ∈ A) :
          g (min (s i) r) = u (min (s i) b) + d * min (s i) r := by
        rcases lt_or_ge (s i) r with hir | hri
        · rw [min_eq_left hir.le, min_eq_left (hgap i hi hir)]
          unfold u
          ring
        · rw [min_eq_right hri, min_eq_right (le_trans hbr.le hri)]
          unfold u
          linarith only [hid]
      have hright (j : J) :
          u (min (y j) b) + d * min (y j) r ≤ g (min (y j) r) := by
        rcases le_total (y j) b with hj | hj
        · rw [min_eq_left hj, min_eq_left (le_trans hj hbr.le)]
          unfold u
          exact le_of_eq (by ring)
        · rw [min_eq_right hj]
          have hch := hchord (min (y j) r) (le_min hj hbr.le) (min_le_right _ _)
          unfold u
          linear_combination hch
      calc
        _ = ∑ i ∈ A, (u (min (s i) b) + d * min (s i) r) :=
          Finset.sum_congr rfl hleft
        _ = (∑ i ∈ A, u (min (s i) b)) + d * ∑ i ∈ A, min (s i) r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (∑ j ∈ G, w j * u (min (y j) b)) +
            d * ∑ j ∈ G, w j * min (y j) r :=
          add_le_add hrec (mul_le_mul_of_nonneg_left (hhinge r hr.le) hd)
        _ = ∑ j ∈ G, w j * (u (min (y j) b) + d * min (y j) r) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ ≤ _ := Finset.sum_le_sum (fun j hj =>
          mul_le_mul_of_nonneg_left (hright j) (hw j hj))
  exact aux ((H c).card + 1) c f hc (Nat.lt_succ_self _) hf₀ hf hm

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! A concave revenue curve need not be increasing. Scaling its argument
below one gives a finite linear correction that makes it increasing.
The correction will cancel against the total allocation up to rounding. -/

theorem scaled_concave_correction {f : ℝ → ℝ} {C d : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc 0 1) f) (hf₁ : 0 ≤ f 1)
    (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ C)
    (hd : 0 ≤ d) (hd₁ : d < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ConcaveOn ℝ (Set.Icc 0 1) (fun x => f (d * x) + K * x) ∧
      MonotoneOn (fun x => f (d * x) + K * x) (Set.Icc 0 1) := by
  have hC₀ := le_trans hf₁ (hC 1 ⟨zero_le_one, le_rfl⟩)
  let K := C / (1 - d)
  have hden := sub_pos.mpr hd₁
  have hK : 0 ≤ K := div_nonneg hC₀ hden.le
  have hid : K * (1 - d) = C := div_mul_cancel₀ _ hden.ne'
  have hmem (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      d * x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hd hx.1, le_trans (mul_le_of_le_one_right hd hx.2) hd₁.le⟩
  refine ⟨K, hK, ⟨convex_Icc 0 1, ?_⟩, ?_⟩
  · intro x hx y hy a e ha he hae
    have h := hf.2 (hmem x hx) (hmem y hy) ha he hae
    simp only [smul_eq_mul] at h ⊢
    rw [show d * (a * x + e * y) = a * (d * x) + e * (d * y) by ring]
    linear_combination h
  · intro x hx y hy hxy
    have hx' := hmem x hx
    have hy' := hmem y hy
    have hdx := mul_le_of_le_one_right hd hx.2
    have hxlt := lt_of_le_of_lt hdx hd₁
    have hxy' := mul_le_mul_of_nonneg_left hxy hd
    have hch := concave_chord_real hf hx'.1 hxy' hy'.2 le_rfl hxlt
    have h₁ := mul_nonneg (sub_nonneg.mpr hxy') hf₁
    have h₂ := mul_le_mul_of_nonneg_left (hC _ hx') (sub_nonneg.mpr hxy')
    have hle : d * y - d * x ≤ y - x := by
      rw [← mul_sub]
      exact mul_le_of_le_one_left (sub_nonneg.mpr hxy) hd₁.le
    have h₃ := mul_le_mul_of_nonneg_right hle hC₀
    have hKx : C ≤ K * (1 - d * x) := by
      have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hdx 1) hK
      linarith only [hh, hid]
    have h₄ := mul_le_mul_of_nonneg_left hKx (sub_nonneg.mpr hxy)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hxlt)
    linear_combination hch + h₁ + h₂ + h₃ + h₄

/-- A linear correction costs at most K when the left total mass is
short of the right total mass by at most one unit. -/
theorem finite_hinge_corrected {I : Type*} (G : Finset I)
    (π y : I → ℝ) (n : ℕ) (s : ℕ → ℝ)
    (hs : ∀ k, s k ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (hπ : ∀ i ∈ G, 0 ≤ π i)
    (hhinge : ∀ x : ℝ, 0 ≤ x →
      (∑ k ∈ Finset.range n, min (s k) x) ≤
        (n : ℝ) * ∑ i ∈ G, π i * min (y i) x)
    (htotal : (n : ℝ) * (∑ i ∈ G, π i * y i) - 1 ≤
      ∑ k ∈ Finset.range n, s k)
    {f : ℝ → ℝ} {K : ℝ} (hf₀ : f 0 = 0) (hK : 0 ≤ K)
    (hf : ConcaveOn ℝ (Set.Icc 0 1) (fun x => f x + K * x))
    (hm : MonotoneOn (fun x => f x + K * x) (Set.Icc 0 1)) :
    (∑ k ∈ Finset.range n, f (s k)) ≤
      (n : ℝ) * (∑ i ∈ G, π i * f (y i)) + K := by
  have hh (x : ℝ) (hx : 0 ≤ x) :
      (∑ k ∈ Finset.range n, min (s k) x) ≤
        ∑ i ∈ G, (n : ℝ) * π i * min (y i) x := by
    have h := hhinge x hx
    rw [Finset.mul_sum] at h
    simpa only [mul_assoc] using h
  have hc := finite_hinge_concave (Finset.range n) G s y
    (fun i => (n : ℝ) * π i) (fun k _ => (hs k).1)
    (fun i _ => (hy i).1)
    (fun i hi => mul_nonneg (Nat.cast_nonneg n) (hπ i hi)) hh
    zero_le_one (f := fun x => f x + K * x) (by simp [hf₀]) hf hm
  have hleft : (∑ k ∈ Finset.range n,
      (f (min (s k) 1) + K * min (s k) 1)) =
      (∑ k ∈ Finset.range n, f (s k)) + K * (∑ k ∈ Finset.range n, s k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [min_eq_left (hs k).2]
  have hright : (∑ i ∈ G, (n : ℝ) * π i *
      (f (min (y i) 1) + K * min (y i) 1)) =
      (n : ℝ) * (∑ i ∈ G, π i * f (y i)) +
        K * ((n : ℝ) * (∑ i ∈ G, π i * y i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [min_eq_left (hy i).2]
    ring
  rw [hleft, hright] at hc
  have hmass := mul_le_mul_of_nonneg_left htotal hK
  linear_combination hc + hmass

theorem le_of_arbitrarily_many_layers {x y C : ℝ}
    (h : ∀ n : ℕ, (n : ℝ) * x ≤ (n : ℝ) * y + C) : x ≤ y := by
  apply le_of_not_gt
  intro hgt
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (x - y))
  have hh := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hn
  linarith only [h n, hh]

/-- Removal of the scaling uses continuity at all ranks including one.
The clamp only supplies a continuous extension for the limit argument. -/
theorem remove_rank_scaling {I : Type*} (G : Finset I) (π y : I → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {r : ℝ}
    (h : ∀ d : ℝ, 0 ≤ d → d < 1 →
      d * r ≤ ∑ i ∈ G, π i * f (d * y i)) :
    r ≤ ∑ i ∈ G, π i * f (y i) := by
  let H := fun x : ℝ => ∑ i ∈ G, π i * f (unitClamp (x * y i))
  have hH : Continuous H := by
    apply continuous_grid_sum G (fun i x => π i * f (unitClamp (x * y i)))
    intro i
    have hc : Continuous (fun x : ℝ => unitClamp (x * y i)) :=
      continuous_const.max ((continuous_id.mul continuous_const).min continuous_const)
    exact continuous_const.mul (hf.comp_continuous hc (fun _ => unitClamp_mem _))
  have he (x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
      H x = ∑ i ∈ G, π i * f (x * y i) := by
    apply Finset.sum_congr rfl
    intro i _
    have hmem : x * y i ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hx (hy i).1, le_trans (mul_le_of_le_one_right hx (hy i).2) hx₁⟩
    rw [unitClamp_eq hmem]
  let d : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 ≤ d n ∧ d n < 1 := by
    have hp := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) n) zero_lt_one
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr ?_),
      sub_lt_self _ (one_div_pos.mpr hp)⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hl : Tendsto d atTop (𝓝 (1 - (0 : ℝ))) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  have hl₁ : Tendsto (fun n => d n * r) atTop (𝓝 (1 * r)) :=
    hl.mul tendsto_const_nhds
  have hl₂ : Tendsto (fun n => H (d n)) atTop (𝓝 (H 1)) :=
    (hH.tendsto 1).comp hl
  have hle : 1 * r ≤ H 1 := by
    apply le_of_tendsto_of_tendsto hl₁ hl₂
    apply Eventually.of_forall
    intro n
    change d n * r ≤ H (d n)
    rw [he (d n) (hd n).1 (hd n).2.le]
    exact h _ (hd n).1 (hd n).2
  rw [he 1 zero_le_one le_rfl] at hle
  simpa only [one_mul] using hle

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q P b : ℝ → ℝ}

theorem allocation_mean_mem {A : ℝ → ℝ} (hi : Integrable A ν)
    (hA : ∀ v, 0 ≤ A v ∧ A v ≤ 1) :
    (∫ v, A v ∂ν) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun v => (hA v).1), ?_⟩
  have hh := integral_mono hi (integrable_const (1 : ℝ)) (fun v => (hA v).2)
  simpa [integral_const, Measure.real] using hh

/-- The expected buyer payment is bounded by the sum of the revenues
at the seller-specific trade masses. The seller-specific allocations need
not be monotone. Incentives are required only of the interim buyer menu. -/
theorem BuyerMenuIC.payment_bound (h : BuyerMenuIC ν q P)
    (hv : ValueLaw ν id) (hM : ValueMHR ν id)
    (hb : UpperInverse (valueTail ν id) b)
    {I : Type*} (G : Finset I) (π : I → ℝ) (A : I → ℝ → ℝ)
    (hπ : ∀ i ∈ G, 0 ≤ π i) (hi : ∀ i, Integrable (A i) ν)
    (hA : ∀ i v, 0 ≤ A i v ∧ A i v ≤ 1)
    (hq : ∀ᵐ v ∂ν, q v = ∑ i ∈ G, π i * A i v)
    (hP : Integrable P ν) :
    (∫ v, P v ∂ν) ≤ ∑ i ∈ G, π i * rankRevenue b (∫ v, A i v ∂ν) := by
  let y := fun i => ∫ v, A i v ∂ν
  have hy (i : I) : y i ∈ Set.Icc (0 : ℝ) 1 := allocation_mean_mem (hi i) (hA i)
  have hiq : Integrable q ν := by
    have hh := integrable_finite_real_sum G (fun i v => π i * A i v)
      (fun i => (hi i).const_mul (π i))
    exact hh.congr (hq.mono (fun _ hv' => hv'.symm))
  have htotal : (∫ v, q v ∂ν) = ∑ i ∈ G, π i * y i := by
    rw [integral_congr_ae hq, integral_finite_real_sum G
      (fun i v => π i * A i v) (fun i => (hi i).const_mul (π i))]
    simp only [integral_const_mul, y]
  have hC (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      rankRevenue b x ≤ meanExcess ν id 0 := by
    have hw := hv.rank_support hb hx.1 hx.2 0
    rw [mul_zero, add_zero] at hw
    exact le_trans (hv.rank_bounds hb hx.1 hx.2).2 hw
  have hR₁ := (hv.rank_bounds hb zero_le_one le_rfl).1
  apply remove_rank_scaling G π y hy (hv.rankRevenue_continuous hM hb)
  intro d hd hd₁
  obtain ⟨K, hK, hconc, hmono⟩ := scaled_concave_correction
    (hM.revenue_concave hb) hR₁ hC hd hd₁
  apply le_of_arbitrarily_many_layers (C := d * (∫ v, v ∂ν) + K)
  intro n
  have hmass := h.layer_total hv hiq n
  rw [htotal] at hmass
  have hhinge (x : ℝ) (hx : 0 ≤ x) :
      (∑ k ∈ Finset.range n, min (layerMass ν q n k) x) ≤
        (n : ℝ) * ∑ i ∈ G, π i * min (y i) x :=
    h.layer_hinges hv G π A hπ hi
      (Eventually.of_forall (fun v i _ => hA i v)) hq n hx
  have hcmp := finite_hinge_corrected G π y n (layerMass ν q n)
    (layerMass_mem ν q n) hy hπ hhinge hmass
    (f := fun x => rankRevenue b (d * x)) (by simp [rankRevenue_zero])
    hK hconc hmono
  have hscale : d * (∑ k ∈ Finset.range n, rankRevenue b (layerMass ν q n k)) ≤
      ∑ k ∈ Finset.range n, rankRevenue b (d * layerMass ν q n k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hm := layerMass_mem ν q n k
    exact hb.scale_revenue hm.1 hm.2 hd hd₁.le
  have hpay := mul_le_mul_of_nonneg_left (h.payment_layers hv hb hP n) hd
  linear_combination hpay + hscale + hcmp

/-- The analogous sorting bound for gains includes the actual seller cost. -/
theorem ValueLaw.fractional_gain (hv : ValueLaw ν id)
    (hb : UpperInverse (valueTail ν id) b) {A : ℝ → ℝ}
    (hi : Integrable A ν) (hA : ∀ v, 0 ≤ A v ∧ A v ≤ 1) (c : ℝ) :
    Integrable (fun v => (v - c) * A v) ν ∧
    (∫ v, (v - c) * A v ∂ν) ≤
      rankWelfare ν id b (∫ v, A v ∂ν) - c * (∫ v, A v ∂ν) := by
  have h := hv.fractional_welfare hb hi (Eventually.of_forall hA)
  have he : (fun v => (v - c) * A v) = fun v => v * A v - c * A v := by
    funext v
    ring
  rw [he]
  refine ⟨h.1.sub (hi.const_mul c), ?_⟩
  rw [integral_sub h.1 (hi.const_mul c), integral_const_mul]
  exact sub_le_sub h.2 le_rfl

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! Seller interim constraints on a finite support. The rent allowance
can be capped independently of the payment magnitudes and seller weights. -/

structure GridSellerIC (G : Finset ℝ) (y T : ℝ → ℝ) : Prop where
  bounds : ∀ c ∈ G, 0 ≤ y c ∧ y c ≤ 1
  ir : ∀ c ∈ G, 0 ≤ T c - c * y c
  ic : ∀ c ∈ G, ∀ r ∈ G, T r - c * y r ≤ T c - c * y c

variable {G : Finset ℝ} {y T : ℝ → ℝ}

theorem GridSellerIC.decreasing (h : GridSellerIC G y T)
    {c r : ℝ} (hc : c ∈ G) (hr : r ∈ G) (hcr : c ≤ r) : y r ≤ y c := by
  rcases lt_or_eq_of_le hcr with hcr | hcr
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hcr)
    linarith only [h.ic c hc r hr, h.ic r hr c hc]
  · rw [hcr]

/-- Capping the rent at M minus the current cost preserves the downward
imitation constraints because trade probabilities are at most one. -/
theorem GridSellerIC.bounded_menu (h : GridSellerIC G y T)
    (hG : ∀ c ∈ G, 0 ≤ c) :
    ∃ m ∈ menuDomain G (∑ c ∈ G, c),
      ∀ c ∈ G, (m c).1 = y c ∧ (m c).2 ≤ T c - c * y c := by
  let M := ∑ c ∈ G, c
  have hM : 0 ≤ M := Finset.sum_nonneg hG
  have hle (c : ℝ) (hc : c ∈ G) : c ≤ M :=
    Finset.single_le_sum (f := fun x => x) hG hc
  let L := fun c => min (T c - c * y c) (M - c)
  let m : SellerMenu := fun c => if c ∈ G then (y c, L c) else (0, 0)
  have he (c : ℝ) (hc : c ∈ G) : m c = (y c, L c) := by
    simp only [m, if_pos hc]
  have hbox : m ∈ menuBox M := by
    intro c _
    by_cases hc : c ∈ G
    · rw [he c hc]
      exact ⟨h.bounds c hc, le_min (h.ir c hc) (sub_nonneg.mpr (hle c hc)),
        le_trans (min_le_right _ _) (sub_le_self _ (hG c hc))⟩
    · have hz : m c = (0, 0) := by simp only [m, if_neg hc]
      rw [hz]
      exact ⟨⟨le_rfl, zero_le_one⟩, le_rfl, hM⟩
  refine ⟨m, ⟨hbox, ?_⟩, ?_⟩
  · intro c hc r hr hcr
    rw [he c hc, he r hr]
    refine ⟨h.decreasing hc hr hcr, ?_⟩
    change L r + (r - c) * y r ≤ min (T c - c * y c) (M - c)
    apply le_min
    · have hl : L r ≤ T r - r * y r := min_le_left _ _
      linarith only [hl, h.ic c hc r hr]
    · have hl : L r ≤ M - r := min_le_right _ _
      have hy := mul_le_of_le_one_right (sub_nonneg.mpr hcr) (h.bounds r hr).2
      linarith only [hl, hy]
  · intro c hc
    rw [he c hc]
    exact ⟨rfl, min_le_left _ _⟩

/-! Necessary interim data for a bilateral mechanism on a finite seller
support. Charges are averaged over seller types and randomization. Receipts
are averaged over buyer types and randomization. -/

structure GridInterim (ν : Measure ℝ) (G : Finset ℝ) (π : ℝ → ℝ) where
  trade : ℝ → ℝ → ℝ
  charge : ℝ → ℝ
  receipt : ℝ → ℝ
  trade_bounds : ∀ c v, 0 ≤ trade c v ∧ trade c v ≤ 1
  trade_integrable : ∀ c, Integrable (trade c) ν
  charge_integrable : Integrable charge ν
  buyer : BuyerMenuIC ν (fun v => ∑ c ∈ G, π c * trade c v) charge
  seller : GridSellerIC G (fun c => ∫ v, trade c v ∂ν) receipt

variable {ν : Measure ℝ} {π b : ℝ → ℝ}

def gridFirstBest (ν : Measure ℝ) (G : Finset ℝ) (π : ℝ → ℝ) : ℝ :=
  ∑ c ∈ G, π c * (c + meanExcess ν id c)

def GridInterim.welfare (m : GridInterim ν G π) : ℝ :=
  ∑ c ∈ G, π c * (c + ∫ v, (v - c) * m.trade c v ∂ν)

def GridInterim.net (m : GridInterim ν G π) : ℝ :=
  (∫ v, m.charge v ∂ν) - ∑ c ∈ G, π c * m.receipt c

variable [IsProbabilityMeasure ν]

/-- The finite version of the weighted upper bound (2), derived from
both agents' imitation constraints. The same compact rent box works for
all distributions on the given seller support. -/
theorem GridInterim.menu_bound (m : GridInterim ν G π)
    (hv : ValueLaw ν id) (hM : ValueMHR ν id)
    (hb : UpperInverse (valueTail ν id) b)
    (hG : ∀ c ∈ G, 0 ≤ c) (hπ : ∀ c ∈ G, 0 ≤ π c)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (a : ℝ) :
    ∃ z ∈ menuDomain G (∑ c ∈ G, c),
      (1 - t) * (m.welfare - a * gridFirstBest ν G π) + t * m.net ≤
        ∑ c ∈ G, π c * menuScore (rankWelfare ν id b) (rankRevenue b)
          (meanExcess ν id) t a c z := by
  let Y := fun c => ∫ v, m.trade c v ∂ν
  let W := rankWelfare ν id b
  let R := rankRevenue b
  let D := meanExcess ν id
  let B := fun c => ∫ v, (v - c) * m.trade c v ∂ν
  obtain ⟨z, hz, he⟩ := m.seller.bounded_menu hG
  have hpay : (∫ v, m.charge v ∂ν) ≤ ∑ c ∈ G, π c * R (Y c) :=
    m.buyer.payment_bound hv hM hb G π m.trade hπ m.trade_integrable
      m.trade_bounds (Eventually.of_forall (fun _ => rfl)) m.charge_integrable
  have hpoint (c : ℝ) (hc : c ∈ G) :
      (1 - t) * (c + B c - a * (c + D c)) + t * (R (Y c) - m.receipt c) ≤
        menuScore W R D t a c z := by
    have hg : B c ≤ W (Y c) - c * Y c :=
      (hv.fractional_gain hb (m.trade_integrable c) (m.trade_bounds c) c).2
    have hr : (z c).2 ≤ m.receipt c - c * Y c := (he c hc).2
    have hy : (z c).1 = Y c := (he c hc).1
    have h₁ := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht₁)
    have h₂ := mul_le_mul_of_nonneg_left hr ht
    rw [menuScore_eq hz.1, hy]
    unfold pointSlack
    linear_combination h₁ + h₂
  refine ⟨z, hz, ?_⟩
  calc
    _ ≤ (1 - t) * (m.welfare - a * gridFirstBest ν G π) +
        t * ((∑ c ∈ G, π c * R (Y c)) - ∑ c ∈ G, π c * m.receipt c) := by
      unfold GridInterim.net
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hpay le_rfl) ht)
    _ = ∑ c ∈ G, π c * ((1 - t) * (c + B c - a * (c + D c)) +
        t * (R (Y c) - m.receipt c)) := by
      unfold GridInterim.welfare gridFirstBest B D
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ ≤ _ := Finset.sum_le_sum (fun c hc =>
      mul_le_mul_of_nonneg_left (hpoint c hc) (hπ c hc))

/-- The remaining input here is approximation by interim data extracted
from the bilateral benchmark. No common transfer bound is required of
those data. -/
theorem finite_menu_test_of_interim (hv : ValueLaw ν id) (hM : ValueMHR ν id)
    (hb : UpperInverse (valueTail ν id) b) {t a : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (happrox : ∀ G : Finset ℝ, (∀ c ∈ G, 0 ≤ c) →
      ∀ π : ℝ → ℝ, (∀ c ∈ G, 0 < π c) → (∑ c ∈ G, π c) = 1 →
      ∀ ε : ℝ, 0 < ε → ∃ m : GridInterim ν G π,
        0 ≤ m.net ∧ a * gridFirstBest ν G π - ε ≤ m.welfare) :
    FiniteMenuTest (rankWelfare ν id b) (rankRevenue b) (meanExcess ν id) t a := by
  intro G hG
  refine ⟨∑ c ∈ G, c, Finset.sum_nonneg hG, ?_⟩
  intro π hπ hsum ε hε
  obtain ⟨m, hn, hw⟩ := happrox G hG π hπ hsum ε hε
  obtain ⟨z, hz, hupper⟩ := m.menu_bound hv hM hb hG
    (fun c hc => (hπ c hc).le) ht ht₁ a
  have h₁ := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht₁)
  have h₂ := mul_nonneg ht hn
  have h₃ := mul_nonneg ht hε.le
  refine ⟨z, hz, ?_⟩
  linear_combination h₁ + h₂ + h₃ + hupper

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! Signed integration under a change of sampling order. The hypothesis
is an identity for nonnegative tests of the realized payoff. In particular,
section integrability follows from ex ante integrability even for transfers
that have no common pointwise bound. -/

theorem signed_sections_of_lintegral {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {ρ : Measure X} {ν : Measure Y} {τ : Measure Z} [SFinite ρ] [SFinite ν]
    {F : Z → ℝ} {f : X × Y → ℝ}
    (hi : Integrable F τ) (hm : Measurable f)
    (he : ∀ k : ℝ → ℝ≥0∞, Measurable k →
      (∫⁻ w, k (F w) ∂τ) = ∫⁻ x, (∫⁻ y, k (f (x, y)) ∂ν) ∂ρ) :
    (∀ᵐ x ∂ρ, Integrable (fun y => f (x, y)) ν) ∧
    Integrable (fun x => ∫ y, f (x, y) ∂ν) ρ ∧
    (∫ w, F w ∂τ) = ∫ x, (∫ y, f (x, y) ∂ν) ∂ρ := by
  let n : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ‖r‖
  have hn : Measurable n :=
    (measurable_id : Measurable (id : ℝ → ℝ)).norm.ennreal_ofReal
  have hprod : Integrable f (ρ.prod ν) := by
    have hh : (∫⁻ w, n (F w) ∂τ) < ⊤ := by
      simp only [n, ofReal_norm_eq_enorm]
      exact hi.hasFiniteIntegral
    have hfin : (∫⁻ w, n (f w) ∂(ρ.prod ν)) < ⊤ := by
      have hnf : Measurable (fun w => n (f w)) := hn.comp hm
      rw [lintegral_prod _ hnf.aemeasurable, ← he n hn]
      exact hh
    simp only [n, ofReal_norm_eq_enorm] at hfin
    exact ⟨hm.aestronglyMeasurable, hfin⟩
  have hs := real_prod_sections hm hprod
  exact ⟨hs, real_signed_sections (ρ := ρ) (ν := ν) (F := F) (f := f)
    hi hm hs he⟩

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {ρ : Measure X} {ν : Measure ℝ} {η : Measure Z}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
variable {T : X → ℝ → X}

/-- The outer integration is over the agent's own type. All other
reports and the designer's independent seed are inside. -/
theorem StableDraw.interim_lintegral (h : StableDraw ρ ν T)
    (hT : Measurable (fun w : X × ℝ => T w.1 w.2))
    {f : X × Z → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f w ∂(ρ.prod η)) =
      ∫⁻ r, (∫⁻ w, f (T w.1 r, w.2) ∂(ρ.prod η)) ∂ν := by
  rw [lintegral_prod _ hf.aemeasurable, h _ hf.lintegral_prod_right']
  let g : X × ℝ → ℝ≥0∞ := fun w => ∫⁻ u, f (T w.1 w.2, u) ∂η
  have hg : Measurable g := hf.lintegral_prod_right'.comp hT
  calc
    _ = ∫⁻ w, g w ∂(ρ.prod ν) := (lintegral_prod _ hg.aemeasurable).symm
    _ = ∫⁻ r, (∫⁻ x, g (x, r) ∂ρ) ∂ν := lintegral_prod_symm _ hg.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      apply Eventually.of_forall
      intro r
      have hx : Measurable (fun w : X × Z => T w.1 r) :=
        hT.comp (measurable_fst.prodMk measurable_const)
      have hm : Measurable (fun w : X × Z => f (T w.1 r, w.2)) :=
        hf.comp (hx.prodMk measurable_snd)
      exact (lintegral_prod _ hm.aemeasurable).symm

theorem StableDraw.interim_average (h : StableDraw ρ ν T)
    (hT : Measurable (fun w : X × ℝ => T w.1 w.2))
    {f : X × Z → ℝ} (hf : Measurable f) (hi : Integrable f (ρ.prod η)) :
    (∀ᵐ r ∂ν, Integrable (fun w => f (T w.1 r, w.2)) (ρ.prod η)) ∧
    Integrable (fun r => ∫ w, f (T w.1 r, w.2) ∂(ρ.prod η)) ν ∧
    (∫ w, f w ∂(ρ.prod η)) =
      ∫ r, (∫ w, f (T w.1 r, w.2) ∂(ρ.prod η)) ∂ν := by
  let A : ℝ × (X × Z) → X × Z := fun w => (T w.2.1 w.1, w.2.2)
  have hm : Measurable A :=
    (hT.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
      (measurable_snd.comp measurable_snd)
  refine signed_sections_of_lintegral (ρ := ν) (ν := ρ.prod η)
    (f := fun w => f (A w)) hi (hf.comp hm) ?_
  intro k hk
  exact h.interim_lintegral (η := η) hT (hk.comp hf)

/-- Reduction to one marginal and the independent designer seed. -/
theorem marginal_seed_average {g : X → ℝ} (hg : Measurable g)
    (hlaw : ρ.map g = ν) {f : ℝ × Z → ℝ} (hf : Measurable f)
    (hi : Integrable (fun w : X × Z => f (g w.1, w.2)) (ρ.prod η)) :
    Integrable (fun r => ∫ u, f (r, u) ∂η) ν ∧
    (∫ w, f (g w.1, w.2) ∂(ρ.prod η)) = ∫ r, (∫ u, f (r, u) ∂η) ∂ν := by
  have hmap : Measurable (fun w : X × Z => (g w.1, w.2)) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  have he (k : ℝ → ℝ≥0∞) (hk : Measurable k) :
      (∫⁻ w, k (f (g w.1, w.2)) ∂(ρ.prod η)) =
        ∫⁻ r, (∫⁻ u, k (f (r, u)) ∂η) ∂ν := by
    have hm : Measurable (fun w => k (f w)) := hk.comp hf
    have hcomp : Measurable (fun w : X × Z => k (f (g w.1, w.2))) :=
      hm.comp hmap
    have hsec : Measurable (fun r => ∫⁻ u, k (f (r, u)) ∂η) :=
      hm.lintegral_prod_right'
    rw [lintegral_prod _ hcomp.aemeasurable, ← hlaw]
    exact (lintegral_map hsec hg).symm
  exact (signed_sections_of_lintegral (ρ := ν) (ν := η) (f := f) hi hf he).2

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! An arbitrary finite positive distribution of seller costs as an
actual probability measure on the original real report space. -/

def gridLaw (G : Finset ℝ) (π : ℝ → ℝ) : Measure ℝ :=
  ∑ c ∈ G, ENNReal.ofReal (π c) • Measure.dirac c

theorem gridLaw_insert {G : Finset ℝ} {c : ℝ} (π : ℝ → ℝ) (hc : c ∉ G) :
    gridLaw (insert c G) π = ENNReal.ofReal (π c) • Measure.dirac c + gridLaw G π := by
  unfold gridLaw
  rw [Finset.sum_insert hc]

theorem gridLaw_apply (G : Finset ℝ) (π : ℝ → ℝ) (A : Set ℝ) :
    gridLaw G π A = ∑ c ∈ G, if c ∈ A then ENNReal.ofReal (π c) else 0 := by
  induction G using Finset.induction_on with
  | empty => simp [gridLaw]
  | @insert c G hc ih =>
    rw [gridLaw_insert π hc, Measure.add_apply, Measure.smul_apply, ih,
      Finset.sum_insert hc]
    by_cases h : c ∈ A <;> simp [Measure.dirac_apply, h]

theorem gridLaw_integral (G : Finset ℝ) (π : ℝ → ℝ)
    (hπ : ∀ c ∈ G, 0 ≤ π c) (f : ℝ → ℝ) :
    Integrable f (gridLaw G π) ∧ (∫ c, f c ∂gridLaw G π) = ∑ c ∈ G, π c * f c := by
  induction G using Finset.induction_on with
  | empty => simp [gridLaw]
  | @insert c G hc ih =>
    obtain ⟨hi, he⟩ := ih (fun q hq => hπ q (Finset.mem_insert_of_mem hq))
    have hd : Integrable f (Measure.dirac c) := by
      have he : ∀ᵐ x ∂Measure.dirac c, f c = f x := by
        rw [ae_iff]
        simp [Measure.dirac_apply]
      have hi' : Integrable (fun _ : ℝ => f c) (Measure.dirac c) :=
        integrable_const _
      exact hi'.congr he
    have hd' : Integrable f (ENNReal.ofReal (π c) • Measure.dirac c) :=
      hd.smul_measure ENNReal.ofReal_ne_top
    rw [gridLaw_insert π hc, Finset.sum_insert hc]
    refine ⟨hd'.add_measure hi, ?_⟩
    rw [integral_add_measure hd' hi, he, integral_smul_measure,
      ENNReal.toReal_ofReal (hπ c (Finset.mem_insert_self _ _)),
      smul_eq_mul, integral_dirac]

theorem gridLaw_probability {G : Finset ℝ} {π : ℝ → ℝ}
    (hπ : ∀ c ∈ G, 0 ≤ π c) (hsum : (∑ c ∈ G, π c) = 1) :
    IsProbabilityMeasure (gridLaw G π) := by
  have hmass : (∑ c ∈ G, ENNReal.ofReal (π c)) = ENNReal.ofReal (∑ c ∈ G, π c) := by
    clear hsum
    induction G using Finset.induction_on with
    | empty => simp
    | @insert c G hc ih =>
      have hπ' : ∀ q ∈ G, 0 ≤ π q := fun q hq => hπ q (Finset.mem_insert_of_mem hq)
      rw [Finset.sum_insert hc, Finset.sum_insert hc, ih hπ',
        ENNReal.ofReal_add (hπ c (Finset.mem_insert_self _ _)) (Finset.sum_nonneg hπ')]
  refine ⟨?_⟩
  rw [gridLaw_apply]
  simp only [Set.mem_univ, if_true, hmass, hsum, ENNReal.ofReal_one]

theorem gridLaw_valid {G : Finset ℝ} {π : ℝ → ℝ}
    (hG : ∀ c ∈ G, 0 ≤ c) (hπ : ∀ c ∈ G, 0 ≤ π c) :
    ValueLaw (gridLaw G π) id := by
  refine ⟨measurable_id, (gridLaw_integral G π hπ id).1, ?_⟩
  rw [ae_iff, gridLaw_apply]
  apply Finset.sum_eq_zero
  intro c hc
  exact if_neg (show c ∉ {x | ¬ 0 ≤ id x} from fun h => h (hG c hc))

theorem gridLaw_supported {G : Finset ℝ} {π : ℝ → ℝ}
    (hG : ∀ c ∈ G, 0 ≤ c) (hπ : ∀ c ∈ G, 0 < π c)
    (c : ℝ) (hc : c ∈ G) : SupportedType (gridLaw G π) c := by
  have hm : gridLaw G π {c} = ENNReal.ofReal (π c) := by
    rw [gridLaw_apply, Finset.sum_eq_single_of_mem c hc]
    · simp
    · intro d _ hd
      simp [hd]
  refine ⟨hG c hc, ?_⟩
  intro l r hl hr hz
  have hsub : ({c} : Set ℝ) ⊆ Set.Ioo l r := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨hl, hr⟩
  have hle : gridLaw G π {c} ≤ gridLaw G π (Set.Ioo l r) := measure_mono hsub
  rw [hm, hz] at hle
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (hπ c hc))) hle

def gridPrior (G : Finset ℝ) (π : ℝ → ℝ) (hG : ∀ c ∈ G, 0 ≤ c)
    (hπ : ∀ c ∈ G, 0 < π c) (hsum : (∑ c ∈ G, π c) = 1) : SellerPrior where
  law := gridLaw G π
  probability := gridLaw_probability (fun c hc => (hπ c hc).le) hsum
  valid := gridLaw_valid hG (fun c hc => (hπ c hc).le)

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! A bilateral market is a special case of the same matching primitive.
Both the empty allocation and the single trade are feasible. -/

theorem bilateral_allocation (m : Allocation Unit Unit) :
    m = ∅ ∨ m = {((), ())} := by
  by_cases h : ((), ()) ∈ m
  · right
    ext e
    rw [show e = ((), ()) from Subsingleton.elim _ _]
    simp [h]
  · left
    ext e
    rw [show e = ((), ()) from Subsingleton.elim _ _]
    simp [h]

def bilateralFamily : Family Unit Unit where
  feasible := {∅, {((), ())}}
  nonempty := ⟨∅, by simp⟩
  matching := by
    intro m _
    exact ⟨fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  downward := by
    intro m n _ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact bilateral_allocation n

def bilateralPriority (m : Allocation Unit Unit) : ℕ :=
  if ((), ()) ∈ m then 1 else 0

theorem bilateralPriority_injective : Function.Injective bilateralPriority := by
  intro m n h
  rcases bilateral_allocation m with rfl | rfl <;>
    rcases bilateral_allocation n with rfl | rfl <;> simp [bilateralPriority] at h ⊢

theorem bilateral_welfare (v c : Unit → ℝ) (m : Allocation Unit Unit) :
    welfare v c m = c () + (v () - c ()) * eventBit (((), ()) ∈ m) := by
  rcases bilateral_allocation m with rfl | rfl <;> simp [welfare, gain, eventBit]

theorem bilateral_optimal_welfare (v c : Unit → ℝ) :
    welfare v c (chosen bilateralFamily bilateralPriority v c) =
      c () + max (v () - c ()) 0 := by
  have hm := chosen_efficient bilateralFamily bilateralPriority v c
  have h₀ := efficient_max_welfare hm bilateralFamily.empty_feasible
  have h₁ := efficient_max_welfare hm
    (show ({((), ())} : Allocation Unit Unit) ∈ bilateralFamily.feasible by
      simp [bilateralFamily])
  apply le_antisymm
  · rw [bilateral_welfare]
    unfold eventBit
    split
    · rw [mul_one]
      exact add_le_add le_rfl (le_max_left _ _)
    · rw [mul_zero]
      exact add_le_add le_rfl (le_max_right _ _)
  · rcases le_total 0 (v () - c ()) with h | h
    · rw [max_eq_left h]
      simpa [welfare, gain] using h₁
    · rw [max_eq_right h]
      simpa [welfare, gain] using h₀

theorem bilateral_buyer_value (m : Allocation Unit Unit) (x : ℝ) :
    (if UsesBuyer m () then x else 0) = x * eventBit (((), ()) ∈ m) := by
  rcases bilateral_allocation m with rfl | rfl <;> simp [UsesBuyer, eventBit]

theorem bilateral_seller_cost (m : Allocation Unit Unit) (x : ℝ) :
    (if UsesSeller m () then x else 0) = x * eventBit (((), ()) ∈ m) := by
  rcases bilateral_allocation m with rfl | rfl <;> simp [UsesSeller, eventBit]

def pairReports (v c : ℝ) : Profile Unit Unit := (fun _ => v, fun _ => c)

theorem redrawSeller_single (x : Profile Unit Unit) (r : ℝ) :
    redrawSeller () x r = pairReports (x.1 ()) r := by
  apply Prod.ext <;> funext i <;> cases i <;> simp [redrawSeller, pairReports]

theorem pairReports_measurable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {v c : X → ℝ} {u : X → Z} (hv : Measurable v) (hc : Measurable c)
    (hu : Measurable u) : Measurable (fun x => (pairReports (v x) (c x), u x)) := by
  have hv' : Measurable (fun x => fun _ : Unit => v x) :=
    measurable_pi_iff.mpr (fun _ => hv)
  have hc' : Measurable (fun x => fun _ : Unit => c x) :=
    measurable_pi_iff.mpr (fun _ => hc)
  exact (hv'.prodMk hc').prodMk hu

theorem unit_interval_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hm : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f μ ∧ 0 ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ 1 := by
  have hi : Integrable f μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro x
    change ‖f x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2
  have hu := integral_mono hi (integrable_const (1 : ℝ)) (fun x => (hb x).2)
  refine ⟨hi, integral_nonneg (fun x => (hb x).1), ?_⟩
  simpa [integral_const, Measure.real] using hu

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
variable {D : Unit → BuyerPrior} {C : Unit → SellerPrior} {L : MarketLaw D C}
variable {M : Z → Direct Unit Unit} {G : Finset ℝ} {π : ℝ → ℝ}

/-- The probability of trade at two specified reports averages only the
independent mechanism randomness. -/
def bilateralBit (M : Z → Direct Unit Unit) (v c : ℝ) (u : Z) : ℝ :=
  eventBit (((), ()) ∈ (M u).allocation (fun _ => v) (fun _ => c))

def bilateralChance (ρ : Measure Z) (M : Z → Direct Unit Unit) (c v : ℝ) : ℝ :=
  ∫ u, bilateralBit M v c u ∂ρ

def bilateralCharge (L : MarketLaw D C) (ρ : Measure Z)
    (M : Z → Direct Unit Unit) (r : ℝ) : ℝ :=
  ∫ w, (M w.2).charge (Function.update w.1.1 () r) w.1.2 () ∂(L.joint.prod ρ)

def bilateralReceipt (L : MarketLaw D C) (ρ : Measure Z)
    (M : Z → Direct Unit Unit) (r : ℝ) : ℝ :=
  ∫ w, (M w.2).receipt w.1.1 (Function.update w.1.2 () r) () ∂(L.joint.prod ρ)

def buyerReportBit (M : Z → Direct Unit Unit) (r : ℝ) (w : Profile Unit Unit × Z) : ℝ :=
  bilateralBit M r (w.1.2 ()) w.2

def sellerReportBit (M : Z → Direct Unit Unit) (r : ℝ) (w : Profile Unit Unit × Z) : ℝ :=
  bilateralBit M (w.1.1 ()) r w.2

theorem bilateralBit_eval (M : Z → Direct Unit Unit) (u : Z) (v c : Unit → ℝ) :
    eventBit (((), ()) ∈ (M u).allocation v c) = bilateralBit M (v ()) (c ()) u := by
  have hv : (fun _ : Unit => v ()) = v := by funext i; cases i; rfl
  have hc : (fun _ : Unit => c ()) = c := by funext i; cases i; rfl
  rw [bilateralBit, hv, hc]

theorem bilateralBit_bounds (M : Z → Direct Unit Unit) (v c : ℝ) (u : Z) :
    0 ≤ bilateralBit M v c u ∧ bilateralBit M v c u ≤ 1 := by
  unfold bilateralBit eventBit
  split <;> simp

theorem BayesianIR.bilateralBit_measurable (h : BayesianIR L bilateralFamily ρ M)
    {X : Type*} [MeasurableSpace X] {v c : X → ℝ} {u : X → Z}
    (hv : Measurable v) (hc : Measurable c) (hu : Measurable u) :
    Measurable (fun x => bilateralBit M (v x) (c x) (u x)) := by
  have hm := pairReports_measurable hv hc hu
  have he : MeasurableSet {x | ((), ()) ∈
      (M (u x)).allocation (fun _ => v x) (fun _ => c x)} := hm (h.edge () ())
  unfold bilateralBit eventBit
  exact Measurable.ite he measurable_const measurable_const

theorem BayesianIR.bilateral_seed (h : BayesianIR L bilateralFamily ρ M) (v c : ℝ) :
    Integrable (bilateralBit M v c) ρ ∧
      0 ≤ bilateralChance ρ M c v ∧ bilateralChance ρ M c v ≤ 1 := by
  have hm : Measurable (bilateralBit M v c) :=
    h.bilateralBit_measurable (v := fun _ : Z => v) (c := fun _ => c) (u := id)
      measurable_const measurable_const measurable_id
  exact unit_interval_integral hm (bilateralBit_bounds M v c)

theorem BayesianIR.buyer_report_average (h : BayesianIR L bilateralFamily ρ M)
    (hgrid : (C ()).law = gridLaw G π) (hπ : ∀ c ∈ G, 0 ≤ π c) (r : ℝ) :
    Integrable (buyerReportBit M r) (L.joint.prod ρ) ∧
    (∫ w, buyerReportBit M r w ∂(L.joint.prod ρ)) =
      (∑ c ∈ G, π c * bilateralChance ρ M c r) ∧
    0 ≤ (∫ w, buyerReportBit M r w ∂(L.joint.prod ρ)) ∧
      (∫ w, buyerReportBit M r w ∂(L.joint.prod ρ)) ≤ 1 := by
  let f : ℝ × Z → ℝ := fun w => bilateralBit M r w.1 w.2
  have hf : Measurable f := h.bilateralBit_measurable
    (v := fun _ : ℝ × Z => r) (c := Prod.fst) (u := Prod.snd)
    measurable_const measurable_fst measurable_snd
  have hg : Measurable (fun x : Profile Unit Unit => x.2 ()) :=
    profile_sellers_measurable ()
  have hm : Measurable (buyerReportBit M r) :=
    hf.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  have hi := unit_interval_integral (μ := L.joint.prod ρ) hm
    (fun w => bilateralBit_bounds M r (w.1.2 ()) w.2)
  have hav := marginal_seed_average hg (L.seller_marginal ()) hf hi.1
  refine ⟨hi.1, ?_, hi.2⟩
  have he : (∫ w, buyerReportBit M r w ∂(L.joint.prod ρ)) =
      ∫ c, bilateralChance ρ M c r ∂(C ()).law := hav.2
  rw [he, hgrid]
  exact (gridLaw_integral G π hπ (fun c => bilateralChance ρ M c r)).2

theorem BayesianIR.seller_report_average (h : BayesianIR L bilateralFamily ρ M)
    (r : ℝ) :
    Integrable (sellerReportBit M r) (L.joint.prod ρ) ∧
    Integrable (bilateralChance ρ M r) (D ()).law ∧
    (∫ w, sellerReportBit M r w ∂(L.joint.prod ρ)) =
      ∫ v, bilateralChance ρ M r v ∂(D ()).law := by
  let f : ℝ × Z → ℝ := fun w => bilateralBit M w.1 r w.2
  have hf : Measurable f := h.bilateralBit_measurable
    (v := Prod.fst) (c := fun _ : ℝ × Z => r) (u := Prod.snd)
    measurable_fst measurable_const measurable_snd
  have hg : Measurable (fun x : Profile Unit Unit => x.1 ()) :=
    profile_buyers_measurable ()
  have hm : Measurable (sellerReportBit M r) :=
    hf.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  have hi := unit_interval_integral (μ := L.joint.prod ρ) hm
    (fun w => bilateralBit_bounds M (w.1.1 ()) r w.2)
  exact ⟨hi.1, marginal_seed_average hg (L.buyer_marginal ()) hf hi.1⟩

/-! The integrability hypotheses in the next two identities are supplied
by the original interim constraints for the particular true type and
report. They include deviations outside the prior support. -/

theorem BayesianIR.buyer_report_utility (h : BayesianIR L bilateralFamily ρ M)
    (hgrid : (C ()).law = gridLaw G π) (hπ : ∀ c ∈ G, 0 ≤ π c)
    (x r : ℝ) (hi : Integrable (buyerDeviation M () x r) (L.joint.prod ρ)) :
    (∫ w, buyerDeviation M () x r w ∂(L.joint.prod ρ)) =
      x * (∑ c ∈ G, π c * bilateralChance ρ M c r) - bilateralCharge L ρ M r := by
  have hg := h.buyer_report_average hgrid hπ r
  have hpay : (fun w : Profile Unit Unit × Z =>
      (M w.2).charge (Function.update w.1.1 () r) w.1.2 ()) =
      fun w => x * buyerReportBit M r w - buyerDeviation M () x r w := by
    funext w
    rw [buyerDeviation, Direct.buyerUtility, bilateral_buyer_value,
      bilateralBit_eval, Function.update_self, buyerReportBit]
    ring
  unfold bilateralCharge
  rw [hpay, integral_sub (hg.1.const_mul x) hi, integral_const_mul, hg.2.1]
  ring

theorem BayesianIR.seller_report_utility (h : BayesianIR L bilateralFamily ρ M)
    (x r : ℝ) (hi : Integrable (sellerDeviation M () x r) (L.joint.prod ρ)) :
    (∫ w, sellerDeviation M () x r w ∂(L.joint.prod ρ)) =
      bilateralReceipt L ρ M r - x * (∫ v, bilateralChance ρ M r v ∂(D ()).law) := by
  have hg := h.seller_report_average r
  have hpay : (fun w : Profile Unit Unit × Z =>
      (M w.2).receipt w.1.1 (Function.update w.1.2 () r) ()) =
      fun w => sellerDeviation M () x r w + x * sellerReportBit M r w := by
    funext w
    rw [sellerDeviation, Direct.sellerUtility, bilateral_seller_cost,
      bilateralBit_eval, Function.update_self, sellerReportBit]
    ring
  unfold bilateralReceipt
  rw [hpay, integral_add hi (hg.1.const_mul x), integral_const_mul, hg.2.2]
  ring

theorem BayesianIR.bilateral_buyer_menu (h : BayesianIR L bilateralFamily ρ M)
    (hgrid : (C ()).law = gridLaw G π) (hπ : ∀ c ∈ G, 0 ≤ π c) :
    BuyerMenuIC (D ()).law (fun v => ∑ c ∈ G, π c * bilateralChance ρ M c v)
      (bilateralCharge L ρ M) := by
  constructor
  · intro x _
    have hg := h.buyer_report_average hgrid hπ x
    rw [← hg.2.1]
    exact hg.2.2
  · intro x hx
    have hi := h.buyer () x hx
    rw [← h.buyer_report_utility hgrid hπ x x hi.1]
    exact hi.2.1
  · intro x hx r hr
    have hi := h.buyer () x hx
    have hd := hi.2.2 r hr
    rw [← h.buyer_report_utility hgrid hπ x r hd.1,
      ← h.buyer_report_utility hgrid hπ x x hi.1]
    exact hd.2

theorem BayesianIR.bilateral_seller_menu (h : BayesianIR L bilateralFamily ρ M)
    (hs : ∀ c ∈ G, SupportedType (C ()).law c) :
    GridSellerIC G (fun c => ∫ v, bilateralChance ρ M c v ∂(D ()).law)
      (bilateralReceipt L ρ M) := by
  constructor
  · intro c _
    exact allocation_mean_mem (h.seller_report_average c).2.1
      (fun v => (h.bilateral_seed v c).2)
  · intro c hc
    have hi := h.seller () c (hs c hc)
    rw [← h.seller_report_utility c c hi.1]
    exact hi.2.1
  · intro c hc r hr
    have hi := h.seller () c (hs c hc)
    have hd := hi.2.2 r (hs r hr).1
    rw [← h.seller_report_utility c r hd.1, ← h.seller_report_utility c c hi.1]
    exact hd.2

/-- Ex ante transfers agree with the averages of the own-report interim
transfers, even for mechanisms with signed transfers. -/
theorem BayesianIR.bilateral_charge_mean (h : BayesianIR L bilateralFamily ρ M) :
    Integrable (bilateralCharge L ρ M) (D ()).law ∧
    (∫ w, (M w.2).charge w.1.1 w.1.2 () ∂(L.joint.prod ρ)) =
      ∫ v, bilateralCharge L ρ M v ∂(D ()).law := by
  exact ((L.buyer ()).interim_average (redrawBuyer_measurable ())
    (f := fun w : Profile Unit Unit × Z => (M w.2).charge w.1.1 w.1.2 ())
    (h.charge ()).1 (h.charge ()).2).2

theorem BayesianIR.bilateral_receipt_mean (h : BayesianIR L bilateralFamily ρ M) :
    Integrable (bilateralReceipt L ρ M) (C ()).law ∧
    (∫ w, (M w.2).receipt w.1.1 w.1.2 () ∂(L.joint.prod ρ)) =
      ∫ c, bilateralReceipt L ρ M c ∂(C ()).law := by
  exact ((L.seller ()).interim_average (redrawSeller_measurable ())
    (f := fun w : Profile Unit Unit × Z => (M w.2).receipt w.1.1 w.1.2 ())
    (h.receipt ()).1 (h.receipt ()).2).2

def BayesianIR.gridInterim (h : BayesianIR L bilateralFamily ρ M)
    (hgrid : (C ()).law = gridLaw G π) (hG : ∀ c ∈ G, 0 ≤ c)
    (hπ : ∀ c ∈ G, 0 < π c) : GridInterim (D ()).law G π where
  trade := bilateralChance ρ M
  charge := bilateralCharge L ρ M
  receipt := bilateralReceipt L ρ M
  trade_bounds := fun c v => (h.bilateral_seed v c).2
  trade_integrable := fun c => (h.seller_report_average c).2.1
  charge_integrable := h.bilateral_charge_mean.1
  buyer := h.bilateral_buyer_menu hgrid (fun c hc => (hπ c hc).le)
  seller := h.bilateral_seller_menu (by
    intro c hc
    rw [hgrid]
    exact gridLaw_supported hG hπ c hc)

theorem BayesianIR.gridInterim_net (h : BayesianIR L bilateralFamily ρ M)
    (hgrid : (C ()).law = gridLaw G π) (hG : ∀ c ∈ G, 0 ≤ c)
    (hπ : ∀ c ∈ G, 0 < π c) :
    (h.gridInterim hgrid hG hπ).net = L.randomNet ρ M := by
  have he : realizedNet M = fun w : Profile Unit Unit × Z =>
      (M w.2).charge w.1.1 w.1.2 () - (M w.2).receipt w.1.1 w.1.2 () := by
    funext w
    simp [realizedNet, Direct.netReceipts]
  unfold MarketLaw.randomNet
  rw [he, integral_sub (h.charge ()).2 (h.receipt ()).2,
    h.bilateral_charge_mean.2, h.bilateral_receipt_mean.2, hgrid,
    (gridLaw_integral G π (fun c hc => (hπ c hc).le) (bilateralReceipt L ρ M)).2] <;> rfl

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
variable {D : Unit → BuyerPrior} {C : Unit → SellerPrior} {L : MarketLaw D C}
variable {M : Z → Direct Unit Unit} {G : Finset ℝ} {π : ℝ → ℝ}

/-- In a bilateral market the joint expectation is a finite seller sum
of buyer and seed integrals. The measurable payoff is otherwise arbitrary. -/
theorem MarketLaw.bilateral_grid_integral (L : MarketLaw D C)
    (hgrid : (C ()).law = gridLaw G π) (hπ : ∀ c ∈ G, 0 ≤ π c)
    {f : Profile Unit Unit × Z → ℝ} (hf : Measurable f)
    (hi : Integrable f (L.joint.prod ρ)) :
    (∫ w, f w ∂(L.joint.prod ρ)) =
      ∑ c ∈ G, π c * (∫ v, (∫ u, f (pairReports v c, u) ∂ρ) ∂(D ()).law) := by
  have hav := (L.seller ()).interim_average (redrawSeller_measurable ()) hf hi
  have hg : Measurable (fun x : Profile Unit Unit => x.1 ()) :=
    profile_buyers_measurable ()
  have he : (fun c => ∫ w, f (redrawSeller () w.1 c, w.2) ∂(L.joint.prod ρ)) =ᵐ[(C ()).law]
      (fun c => ∫ v, (∫ u, f (pairReports v c, u) ∂ρ) ∂(D ()).law) := by
    apply hav.1.mono
    intro c hc
    let k : ℝ × Z → ℝ := fun w => f (pairReports w.1 c, w.2)
    have hk : Measurable k := hf.comp (pairReports_measurable
      (v := Prod.fst) (c := fun _ : ℝ × Z => c) (u := Prod.snd)
      measurable_fst measurable_const measurable_snd)
    have hid : (fun w : Profile Unit Unit × Z => f (redrawSeller () w.1 c, w.2)) =
        fun w => k (w.1.1 (), w.2) := by
      funext w
      rw [redrawSeller_single] <;> rfl
    change Integrable (fun w => f (redrawSeller () w.1 c, w.2)) (L.joint.prod ρ) at hc
    rw [hid] at hc
    change (∫ w, f (redrawSeller () w.1 c, w.2) ∂(L.joint.prod ρ)) =
      ∫ v, (∫ u, f (pairReports v c, u) ∂ρ) ∂(D ()).law
    rw [hid]
    exact (marginal_seed_average hg (L.buyer_marginal ()) hk hc).2
  rw [hav.2.2, integral_congr_ae he, hgrid]
  exact (gridLaw_integral G π hπ
    (fun c => ∫ v, (∫ u, f (pairReports v c, u) ∂ρ) ∂(D ()).law)).2

theorem MarketLaw.bilateral_firstBest (L : MarketLaw D C)
    (hgrid : (C ()).law = gridLaw G π) (hπ : ∀ c ∈ G, 0 ≤ π c) :
    L.firstBest bilateralFamily bilateralPriority = gridFirstBest (D ()).law G π := by
  let f : MarketSample Unit Unit → ℝ := fun w => welfare w.1.1 w.1.2
    (chosen bilateralFamily bilateralPriority w.1.1 w.1.2)
  have hv : MeasurableCoords (fun w : MarketSample Unit Unit => w.1.1) :=
    sample_buyers_measurable
  have hc : MeasurableCoords (fun w : MarketSample Unit Unit => w.1.2) :=
    sample_sellers_measurable
  have hm : Measurable f := by
    simp only [f, bilateral_optimal_welfare]
    exact (hc ()).add (((hv ()).sub (hc ())).max measurable_const)
  have hi : Integrable f (L.joint.prod tieSeed) := welfare_integrable_of_edges
    (m := fun w : MarketSample Unit Unit =>
      chosen bilateralFamily bilateralPriority w.1.1 w.1.2)
    (chosen_reports_measurable bilateralFamily bilateralPriority
      bilateralPriority_injective hv hc)
    L.sample_buyer_integrable L.sample_seller_integrable
  rw [← L.firstBest_seed bilateralFamily bilateralPriority bilateralPriority_injective]
  change (∫ w, f w ∂(L.joint.prod tieSeed)) = gridFirstBest (D ()).law G π
  rw [L.bilateral_grid_integral hgrid hπ hm hi]
  unfold gridFirstBest
  apply Finset.sum_congr rfl
  intro c _
  have he (v : ℝ) : (∫ u, f (pairReports v c, u) ∂tieSeed) =
      c + max (id v - c) 0 := by
    simp [f, bilateral_optimal_welfare, pairReports, integral_const, Measure.real]
  simp only [he]
  rw [integral_add (integrable_const c) ((D ()).valid.int_excess c)]
  simp [meanExcess, integral_const, Measure.real]

theorem BayesianIR.gridInterim_welfare (h : BayesianIR L bilateralFamily ρ M)
    (hgrid : (C ()).law = gridLaw G π) (hG : ∀ c ∈ G, 0 ≤ c)
    (hπ : ∀ c ∈ G, 0 < π c) :
    (h.gridInterim hgrid hG hπ).welfare = L.randomWelfare ρ M := by
  have hav := L.bilateral_grid_integral hgrid (fun c hc => (hπ c hc).le)
    h.welfare_measurable h.welfare_integrable
  unfold MarketLaw.randomWelfare
  rw [hav]
  change (∑ c ∈ G, π c * (c + ∫ v, (v - c) * bilateralChance ρ M c v ∂(D ()).law)) = _
  apply Finset.sum_congr rfl
  intro c _
  have he (v : ℝ) : (∫ u, realizedWelfare M (pairReports v c, u) ∂ρ) =
      c + (v - c) * bilateralChance ρ M c v := by
    have hid : (fun u => realizedWelfare M (pairReports v c, u)) =
        fun u => c + (v - c) * bilateralBit M v c u := by
      funext u
      exact bilateral_welfare (fun _ => v) (fun _ => c)
        ((M u).allocation (fun _ => v) (fun _ => c))
    rw [hid, integral_add (integrable_const c) ((h.bilateral_seed v c).1.const_mul (v - c)),
      integral_const_mul]
    simp [integral_const, Measure.real, bilateralChance]
  have hgain := ((D ()).valid.fractional_gain (D ()).quantile_spec
    (h.seller_report_average c).2.1 (fun v => (h.bilateral_seed v c).2) c).1
  simp only [he]
  rw [integral_add (integrable_const c) hgain]
  simp [integral_const, Measure.real]

/-- Every admissible mechanism in this finite-seller bilateral market
produces interim data with precisely its own welfare and expected net
receipts. The randomization space is unrestricted. -/
theorem bilateral_attainable_interim (L : MarketLaw D C)
    (hgrid : (C ()).law = gridLaw G π) (hG : ∀ c ∈ G, 0 ≤ c)
    (hπ : ∀ c ∈ G, 0 < π c) {w : ℝ} (hw : Attainable L bilateralFamily w) :
    ∃ m : GridInterim (D ()).law G π, 0 ≤ m.net ∧ m.welfare = w := by
  cases hw with
  | lottery η N h hn =>
    refine ⟨h.gridInterim hgrid hG hπ, ?_, h.gridInterim_welfare hgrid hG hπ⟩
    rw [h.gridInterim_net hgrid hG hπ]
    exact hn

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! A transfer theorem for the actual Bayesian second-best supremum.
The hypothesis quantifies over the same economic primitives in the
one-buyer, one-seller special case. -/

def BilateralGuarantee (a : ℝ) : Prop :=
  ∀ (D : Unit → BuyerPrior) (C : Unit → SellerPrior) (L : MarketLaw D C),
    a * L.firstBest bilateralFamily bilateralPriority ≤ L.secondBest bilateralFamily

def OnPositiveGrid (C : SellerPrior) : Prop :=
  ∃ (G : Finset ℝ) (π : ℝ → ℝ), C.law = gridLaw G π ∧
    (∀ c ∈ G, 0 ≤ c) ∧ (∀ c ∈ G, 0 < π c) ∧ (∑ c ∈ G, π c) = 1

def GridBilateralGuarantee (a : ℝ) : Prop :=
  ∀ (D : Unit → BuyerPrior) (C : Unit → SellerPrior) (L : MarketLaw D C),
    OnPositiveGrid (C ()) →
    a * L.firstBest bilateralFamily bilateralPriority ≤ L.secondBest bilateralFamily

theorem BilateralGuarantee.grid {a : ℝ} (h : BilateralGuarantee a) :
    GridBilateralGuarantee a := fun D C L _ => h D C L

theorem GridBilateralGuarantee.tests {a t : ℝ} (h : GridBilateralGuarantee a)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) : BilateralTests t a := by
  intro ν hν hv hm b hb
  letI : IsProbabilityMeasure ν := hν
  apply finite_menu_test_of_interim hv hm hb ht ht₁
  intro G hG π hπ hsum ε hε
  let D : Unit → BuyerPrior := fun _ => ⟨ν, hν, hv, hm⟩
  let C : Unit → SellerPrior := fun _ => gridPrior G π hG hπ hsum
  obtain ⟨L⟩ := MarketLaw.exists_for D C
  have hgrid : (C ()).law = gridLaw G π := rfl
  have hfirst : L.firstBest bilateralFamily bilateralPriority = gridFirstBest ν G π :=
    L.bilateral_firstBest hgrid (fun c hc => (hπ c hc).le)
  have hlow := h D C L ⟨G, π, hgrid, hG, hπ, hsum⟩
  rw [hfirst] at hlow
  obtain ⟨w, hw, hnear⟩ := L.approximate_secondBest bilateralFamily hε
  obtain ⟨m, hn, he⟩ := bilateral_attainable_interim L hgrid hG hπ hw
  refine ⟨m, hn, ?_⟩
  change a * gridFirstBest ν G π - ε ≤ m.welfare
  rw [he]
  linarith only [hlow, hnear]

theorem BilateralGuarantee.tests {a t : ℝ} (h : BilateralGuarantee a)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) : BilateralTests t a :=
  h.grid.tests ht ht₁

/-- Every bilateral guarantee in the unit interval extends to all finite
matching markets with arbitrary downward-closed feasibility restrictions.
The conclusion concerns the supremum over Bayesian incentive compatible,
interim individually rational mechanisms with nonnegative expected net
receipts. -/
theorem BilateralGuarantee.matching {a : ℝ} (h : BilateralGuarantee a)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    {B S : Type*} [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S]
    {D : B → BuyerPrior} {C : S → SellerPrior} (L : MarketLaw D C)
    (F : Family B S) (p : Allocation B S → ℕ) (hp : Function.Injective p) :
    a * L.firstBest F p ≤ L.secondBest F := by
  exact secondBest_of_bilateral_tests L F p hp ha ha₁
    (fun _ ht ht₁ => h.tests ht.le ht₁.le)

theorem BilateralGuarantee.approximate_mechanism {a ε : ℝ}
    (h : BilateralGuarantee a) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hε : 0 < ε)
    {B S : Type*} [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S]
    {D : B → BuyerPrior} {C : S → SellerPrior} (L : MarketLaw D C)
    (F : Family B S) (p : Allocation B S → ℕ) (hp : Function.Injective p) :
    ∃ M : ℝ × ℝ → Direct B S, BoundedTruthful F M ∧
      BayesianIR L F (tieSeed.prod tieSeed) M ∧
      0 ≤ L.randomNet (tieSeed.prod tieSeed) M ∧
      a * L.firstBest F p - ε ≤ L.randomWelfare (tieSeed.prod tieSeed) M := by
  exact approximate_mechanism_of_bilateral_tests L F p hp ha ha₁ hε
    (fun _ ht ht₁ => h.tests ht.le ht₁.le)

end

end FE142



namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! Priority independence and the nonnegative welfare benchmarks. -/

variable {B S : Type*} [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S]
variable {D : B → BuyerPrior} {C : S → SellerPrior}

theorem matching_priority_exists (B S : Type*) [Fintype B] [Fintype S] :
    ∃ p : Allocation B S → ℕ, Function.Injective p := by
  obtain ⟨h⟩ := (inferInstance : Countable (Finset (B × S)))
  exact h

theorem MarketLaw.firstBest_priority_eq (L : MarketLaw D C) (F : Family B S)
    (p q : Allocation B S → ℕ) : L.firstBest F p = L.firstBest F q := by
  unfold MarketLaw.firstBest
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hp := chosen_efficient F p x.1 x.2
  have hq := chosen_efficient F q x.1 x.2
  exact le_antisymm (efficient_max_welfare hq hp.1) (efficient_max_welfare hp hq.1)

theorem MarketLaw.secondBest_nonnegative (L : MarketLaw D C) (F : Family B S) :
    0 ≤ L.secondBest F := by
  obtain ⟨p, hp⟩ := matching_priority_exists B S
  refine le_trans ?_ ((emptyLottery_attainable L F).le_secondBest p hp)
  unfold MarketLaw.expectedWelfare
  apply integral_nonneg_of_ae
  apply L.sample_seller_nonnegative.mono
  intro w hw
  have hs : 0 ≤ ∑ j : S, w.1.2 j := Finset.sum_nonneg (fun j _ => hw j)
  simpa [emptyLottery, welfare, gain] using hs

theorem MarketLaw.firstBest_nonnegative (L : MarketLaw D C) (F : Family B S)
    (p : Allocation B S → ℕ) : 0 ≤ L.firstBest F p := by
  obtain ⟨q, hq⟩ := matching_priority_exists B S
  rw [L.firstBest_priority_eq F p q]
  exact le_trans (L.secondBest_nonnegative F) (L.secondBest_le_firstBest F q hq)

/-- Finite seller priors in the bilateral premise suffice even when the
seller laws in the conclusion have infinite or unbounded support. -/
theorem GridBilateralGuarantee.all_markets {a : ℝ} (h : GridBilateralGuarantee a)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (L : MarketLaw D C) (F : Family B S)
    (p : Allocation B S → ℕ) : a * L.firstBest F p ≤ L.secondBest F := by
  obtain ⟨q, hq⟩ := matching_priority_exists B S
  rw [L.firstBest_priority_eq F p q]
  exact secondBest_of_bilateral_tests L F q hq ha ha₁
    (fun _ ht ht₁ => h.tests ht.le ht₁.le)

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! An independent positive lower bound. The price p at which expected
buyer excess equals p exists for every nonnegative finite-mean law. -/

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ → ℝ}

theorem ValueLaw.excess_fixed_price (hv : ValueLaw ν id) :
    ∃ p : ℝ, 0 ≤ p ∧ meanExcess ν id p = p := by
  let D := meanExcess ν id
  let A : Set ℝ := {r | 0 ≤ r ∧ r ≤ D r}
  have hzero : (0 : ℝ) ∈ A := ⟨le_rfl, meanExcess_nonneg ν id 0⟩
  have hne : A.Nonempty := ⟨_, hzero⟩
  have hbd : BddAbove A := ⟨D 0, fun _ hr => le_trans hr.2 (hv.excess_anti hr.1)⟩
  let p := sSup A
  have hp : 0 ≤ p := le_csSup hbd hzero
  have hlow : p ≤ (D p + p) / 2 := by
    apply csSup_le hne
    intro r hr
    have hrp : r ≤ p := le_csSup hbd hr
    have hstep : D r - D p ≤ p - r := hv.excess_lipschitz hrp
    have hr' : r ≤ D r := hr.2
    linarith only [hstep, hr']
  have hdp : p ≤ D p := by linarith only [hlow]
  let q := (D p + p) / 2
  have hpq : p ≤ q := hlow
  have hq : q ∈ A := by
    refine ⟨le_trans hp hpq, ?_⟩
    have hstep : D p - D q ≤ q - p := hv.excess_lipschitz hpq
    have he : 2 * q = D p + p := by unfold q; ring
    change q ≤ D q
    linarith only [hstep, he]
  have hqp : q ≤ p := le_csSup hbd hq
  refine ⟨p, hp, le_antisymm ?_ hdp⟩
  change D p ≤ p
  unfold q at hqp
  linarith only [hqp]

/-- At this price the seller can be promised the posted price on trade.
The resulting menu satisfies every pointwise weighted test at one half. -/
theorem ValueLaw.half_menu (hv : ValueLaw ν id)
    (hb : UpperInverse (valueTail ν id) b) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    FiniteMenuTest (rankWelfare ν id b) (rankRevenue b) (meanExcess ν id) t (1 / 2) := by
  obtain ⟨p, hp, hfix⟩ := hv.excess_fixed_price
  let s := valueTail ν id p
  have hs : 0 ≤ s := valueTail_nonneg ν id p
  have hs₁ : s ≤ 1 := valueTail_le_one p
  have hanti : Antitone (valueTail ν id) := valueTail_anti
  have hmass : TailMass (valueTail ν id) p s := ⟨le_rfl, fun _ h => hanti h.le⟩
  have hw : rankWelfare ν id b s - p * s = p :=
    (hv.rank_exact hb hs hs₁ hmass).trans hfix
  have hr : p * s ≤ rankRevenue b s := by
    rcases eq_or_lt_of_le hs with hz | hpos
    · rw [← hz, mul_zero, rankRevenue_zero]
    · have hprice := (hb s hpos hs₁ p).mp hmass.1
      rw [rankRevenue, mul_comm p s]
      exact mul_le_mul_of_nonneg_left hprice hs
  let m : SellerMenu := fun c => if 0 ≤ c ∧ c ≤ p then (s, (p - c) * s) else (0, 0)
  have hwin (c : ℝ) (hc : 0 ≤ c) (hcp : c ≤ p) : m c = (s, (p - c) * s) :=
    if_pos ⟨hc, hcp⟩
  have hlose (c : ℝ) (hcp : ¬ c ≤ p) : m c = (0, 0) :=
    if_neg (fun h => hcp h.2)
  have hbox : m ∈ menuBox p := by
    intro c _
    by_cases hh : 0 ≤ c ∧ c ≤ p
    · rw [hwin c hh.1 hh.2]
      have hd := sub_nonneg.mpr hh.2
      exact ⟨⟨hs, hs₁⟩, mul_nonneg hd hs,
        le_trans (mul_le_of_le_one_right hd hs₁) (sub_le_self _ hh.1)⟩
    · rw [show m c = (0, 0) from if_neg hh]
      exact ⟨⟨le_rfl, zero_le_one⟩, le_rfl, hp⟩
  have hpoint (c : ℝ) (hc : 0 ≤ c) :
      0 ≤ menuScore (rankWelfare ν id b) (rankRevenue b) (meanExcess ν id)
        t (1 / 2) c m := by
    rw [menuScore_eq hbox]
    by_cases hcp : c ≤ p
    · have hl := hv.excess_lipschitz hcp
      have htrade := mul_nonneg (sub_nonneg.mpr hcp) hs
      have hg : 0 ≤ c + rankWelfare ν id b s - c * s -
          (1 / 2) * (c + meanExcess ν id c) := by
        linarith only [hw, hl, hfix, htrade, hc]
      have hn : 0 ≤ rankRevenue b s - c * s - (p - c) * s := by
        linarith only [hr]
      have h₁ := mul_nonneg (sub_nonneg.mpr ht₁) hg
      have h₂ := mul_nonneg ht hn
      rw [hwin c hc hcp]
      simp only [pointSlack]
      linear_combination h₁ + h₂
    · have hdc := hv.excess_anti (le_of_not_ge hcp)
      have hg : 0 ≤ c - (1 / 2) * (c + meanExcess ν id c) := by
        linarith only [hdc, hfix, lt_of_not_ge hcp]
      have h₁ := mul_nonneg (sub_nonneg.mpr ht₁) hg
      rw [hlose c hcp]
      simp only [pointSlack, rankWelfare_zero, rankRevenue_zero]
      linear_combination h₁
  intro G hG
  have hic : MenuIC G m := by
    intro c hc q hq hcq
    by_cases hqp : q ≤ p
    · rw [hwin c (hG c hc) (le_trans hcq hqp), hwin q (hG q hq) hqp]
      refine ⟨le_rfl, ?_⟩
      change (p - q) * s + (q - c) * s ≤ (p - c) * s
      exact le_of_eq (by ring)
    · rw [hlose q hqp]
      have hmc := menuBox_at hbox c
      exact ⟨hmc.1.1, by simpa using hmc.2.1⟩
  refine ⟨p, hp, ?_⟩
  intro π hπ _ ε hε
  exact ⟨m, ⟨hbox, hic⟩, le_trans (neg_nonpos.mpr hε.le)
    (Finset.sum_nonneg (fun c hc => mul_nonneg (hπ c hc).le (hpoint c (hG c hc))))⟩

theorem half_bilateral_tests {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    BilateralTests t (1 / 2) := by
  intro ν hν hv _ b hb
  letI : IsProbabilityMeasure ν := hν
  exact hv.half_menu hb ht ht₁

theorem half_bilateral_guarantee : BilateralGuarantee (1 / 2) := by
  intro D C L
  exact secondBest_of_bilateral_tests L bilateralFamily bilateralPriority
    bilateralPriority_injective (by linarith) (by linarith)
    (fun _ ht ht₁ => half_bilateral_tests ht.le ht₁.le)

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! An explicit MHR law for a strict upper bound. The measure used for
the uniform lottery also gives a uniform buyer on the unit interval. -/

theorem uniform_value_law : ValueLaw tieSeed id := by
  have hs : ∀ᵐ x ∂tieSeed, x ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  refine ⟨measurable_id, ?_, hs.mono (fun _ hx => hx.1.le)⟩
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable ?_
  apply hs.mono
  intro x hx
  change ‖x‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1.le]
  exact hx.2

theorem uniform_tail (x : ℝ) :
    valueTail tieSeed id x = max (min (1 - x) 1) 0 := by
  change ((volume.restrict (Set.Ioc (0 : ℝ) 1)) (Set.Ici x)).toReal = _
  rw [Measure.restrict_apply measurableSet_Ici]
  rcases le_or_gt x 0 with hx | hx
  · have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ici x :=
      fun _ h => le_trans hx h.1.le
    rw [Set.inter_eq_self_of_subset_right hsub, Real.volume_Ioc,
      min_eq_right (by linarith : (1 : ℝ) ≤ 1 - x)]
    simp
  · have he : Set.Ici x ∩ Set.Ioc (0 : ℝ) 1 = Set.Icc x 1 := by
      ext u
      exact ⟨fun h => ⟨h.1, h.2.2⟩,
        fun h => ⟨h.1, lt_of_lt_of_le hx h.1, h.2⟩⟩
    rw [he, Real.volume_Icc, min_eq_left (by linarith : 1 - x ≤ 1)]
    rcases le_total 0 (1 - x) with h | h
    · rw [ENNReal.toReal_ofReal h, max_eq_left h]
    · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_right h]

theorem uniform_tail_pos (x : ℝ) : 0 < valueTail tieSeed id x ↔ x < 1 := by
  rw [uniform_tail, lt_max_iff, lt_min_iff]
  constructor
  · rintro (⟨h, _⟩ | h) <;> linarith
  · intro h
    exact Or.inl ⟨sub_pos.mpr h, zero_lt_one⟩

theorem uniform_tail_below {x : ℝ} (hx : x < 1) :
    valueTail tieSeed id x = min (1 - x) 1 := by
  rw [uniform_tail, max_eq_left (le_min (sub_nonneg.mpr hx.le) zero_le_one)]

theorem uniform_tail_unit {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) :
    valueTail tieSeed id x = 1 - x := by
  rw [uniform_tail_below hx₁, min_eq_left (sub_le_self _ hx)]

theorem positive_log_mixture {x y z a d : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a + d = 1)
    (hle : a * x + d * y ≤ z) :
    a * Real.log x + d * Real.log y ≤ Real.log z := by
  have h₁ := mul_le_mul_of_nonneg_left (log_perspective_bound hz hx) ha
  have h₂ := mul_le_mul_of_nonneg_left (log_perspective_bound hz hy) hd
  apply le_of_mul_le_mul_left _ hz
  linear_combination h₁ + h₂ + hle + (z * (Real.log z - 1)) * had

theorem uniform_value_mhr : ValueMHR tieSeed id := by
  have he : {x | 0 < valueTail tieSeed id x} = Set.Iio 1 := by
    ext x
    exact uniform_tail_pos x
  have hc : Convex ℝ (Set.Iio (1 : ℝ)) := convex_Iio _
  unfold ValueMHR
  rw [he]
  refine ⟨hc, ?_⟩
  intro x hx y hy a d ha hd had
  have hz := hc hx hy ha hd had
  simp only [Set.mem_Iio, smul_eq_mul] at hx hy hz ⊢
  refine positive_log_mixture ((uniform_tail_pos x).mpr hx)
    ((uniform_tail_pos y).mpr hy) ((uniform_tail_pos _).mpr hz) ha hd had ?_
  rw [uniform_tail_below hx, uniform_tail_below hy, uniform_tail_below hz]
  apply le_min
  · have h₁ := mul_le_mul_of_nonneg_left (min_le_left (1 - x) 1) ha
    have h₂ := mul_le_mul_of_nonneg_left (min_le_left (1 - y) 1) hd
    linarith only [h₁, h₂, had]
  · have h₁ := mul_le_mul_of_nonneg_left (min_le_right (1 - x) 1) ha
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right (1 - y) 1) hd
    linarith only [h₁, h₂, had]

theorem uniform_revenue_bound {b : ℝ → ℝ}
    (hb : UpperInverse (valueTail tieSeed id) b) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) : rankRevenue b r ≤ 1 - r := by
  rcases eq_or_lt_of_le hr with hz | hp
  · rw [← hz, rankRevenue_zero, sub_zero]
    exact zero_le_one
  · have hm := (hb.mass hp hr₁).1
    have hlt := (uniform_tail_pos (b r)).mp (lt_of_lt_of_le hp hm)
    rw [uniform_tail_below hlt] at hm
    have hle : b r ≤ 1 - r := by
      linarith only [le_trans hm (min_le_left _ _)]
    exact le_trans (mul_le_mul_of_nonneg_left hle hp.le)
      (mul_le_of_le_one_left (sub_nonneg.mpr hr₁) hr₁)

theorem uniform_excess_le_one {c : ℝ} (hc : 0 ≤ c) :
    meanExcess tieSeed id c ≤ 1 := by
  have hs : ∀ᵐ x ∂tieSeed, x ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hle : (∫ x, max (id x - c) 0 ∂tieSeed) ≤ ∫ _ : ℝ, (1 : ℝ) ∂tieSeed := by
    apply integral_mono_ae (uniform_value_law.int_excess c) (integrable_const _)
    apply hs.mono
    intro x hx
    exact max_le (le_trans (sub_le_self x hc) hx.2) zero_le_one
  unfold meanExcess
  simpa [integral_const, Measure.real] using hle

/-- A quantitative obstruction to full efficiency. Two finite seller
constraints for a uniform buyer already conflict at a factor of 999/1000.
This bound only establishes strictness of the common factor. -/
theorem grid_guarantee_strict_upper : ¬ GridBilateralGuarantee (999 / 1000) := by
  intro h
  have hv := uniform_value_law
  have hm := uniform_value_mhr
  obtain ⟨b, hb⟩ := hv.upper_inverse_exists
  have ht : (0 : ℝ) ≤ 1 / 64 := by linarith
  have ht₁ : (1 : ℝ) / 64 ≤ 1 := by linarith
  have hf := h.tests ht ht₁ tieSeed tieSeed_probability hv hm b hb
  let G : Finset ℝ := {0, 1 / 4}
  have hG : ∀ c ∈ G, 0 ≤ c := by
    intro c hc
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with h' | h' <;> linarith
  have h₀ : (0 : ℝ) ∈ G := by simp [G]
  have h₁ : (1 : ℝ) / 4 ∈ G := by simp [G]
  obtain ⟨M, _, m, hbox, hok⟩ := hf.simultaneous
    (hv.rankWelfare_continuous hm hb) (hv.rankRevenue_continuous hm hb)
    (hv.rank_concave hb) (hm.revenue_concave hb) ht ht₁ G hG
  have hsl₀ := hok.2 0 h₀
  have hsl₁ := hok.2 (1 / 4) h₁
  rw [menuScore_eq hbox, pointSlack] at hsl₀ hsl₁
  have hu := menuBox_at hbox 0
  have hy := menuBox_at hbox (1 / 4)
  have hw₀ := hv.rank_support hb hu.1.1 hu.1.2 (1 / 16)
  have hw₁ := hv.rank_support hb hy.1.1 hy.1.2 (3 / 8)
  have hr₀ := uniform_revenue_bound hb hu.1.1 hu.1.2
  have hr₁ := uniform_revenue_bound hb hy.1.1 hy.1.2
  have hd₀ := (hv.excess_step (show (0 : ℝ) ≤ 1 / 16 by linarith)).1
  have hd₁ := (hv.excess_step (show (1 : ℝ) / 4 ≤ 3 / 8 by linarith)).1
  rw [uniform_tail_unit (by linarith : (0 : ℝ) ≤ 1 / 16) (by linarith)] at hd₀
  rw [uniform_tail_unit (by linarith : (0 : ℝ) ≤ 3 / 8) (by linarith)] at hd₁
  have hupper : (m 0).2 ≤ 13 / 100 := by
    have hbase := hv.rank_support hb hu.1.1 hu.1.2 0
    have hD := uniform_excess_le_one (c := 0) le_rfl
    linarith only [hsl₀, hw₀, hr₀, hd₀, hbase, hD]
  have hlower : 11 / 20 ≤ (m (1 / 4)).1 := by
    have hD := uniform_excess_le_one (c := 1 / 4) (by linarith)
    linarith only [hsl₁, hw₁, hr₁, hd₁, hy.2.1, hD]
  have hic := (hok.1 0 h₀ (1 / 4) h₁ (by linarith)).2
  linarith only [hupper, hlower, hic, hy.2.1]

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! Sharpness defined directly from the economic primitives. The infimum
uses positive first-best welfare. Markets with zero first best are still
included in every unnormalized guarantee. -/

def finiteSellerRatios : Set ℝ :=
  {r | ∃ (D : Unit → BuyerPrior) (C : Unit → SellerPrior) (L : MarketLaw D C),
    OnPositiveGrid (C ()) ∧ 0 < L.firstBest bilateralFamily bilateralPriority ∧
    r = L.secondBest bilateralFamily / L.firstBest bilateralFamily bilateralPriority}

def sharpBilateral : ℝ := sInf finiteSellerRatios

def MatchingGuarantee (a : ℝ) : Prop :=
  ∀ (B S : Type) [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S]
    (D : B → BuyerPrior) (C : S → SellerPrior) (L : MarketLaw D C)
    (F : Family B S) (p : Allocation B S → ℕ),
    a * L.firstBest F p ≤ L.secondBest F

theorem MatchingGuarantee.bilateral {a : ℝ} (h : MatchingGuarantee a) :
    BilateralGuarantee a := by
  intro D C L
  exact h Unit Unit D C L bilateralFamily bilateralPriority

theorem grid_guarantee_iff_lower_bound (a : ℝ) :
    GridBilateralGuarantee a ↔ ∀ r ∈ finiteSellerRatios, a ≤ r := by
  constructor
  · intro h r hr
    obtain ⟨D, C, L, hg, hp, rfl⟩ := hr
    exact (le_div_iff₀ hp).mpr (h D C L hg)
  · intro h D C L hg
    rcases eq_or_lt_of_le (L.firstBest_nonnegative bilateralFamily bilateralPriority)
      with hz | hp
    · rw [← hz, mul_zero]
      exact L.secondBest_nonnegative bilateralFamily
    · apply (le_div_iff₀ hp).mp
      exact h _ ⟨D, C, L, hg, hp, rfl⟩

theorem finiteSellerRatios_nonempty : finiteSellerRatios.Nonempty := by
  by_contra hn
  apply grid_guarantee_strict_upper
  apply (grid_guarantee_iff_lower_bound _).mpr
  intro r hr
  exact (hn ⟨r, hr⟩).elim

theorem finiteSellerRatios_bdd : BddBelow finiteSellerRatios := by
  exact ⟨1 / 2, fun r hr =>
    (grid_guarantee_iff_lower_bound _).mp half_bilateral_guarantee.grid r hr⟩

theorem grid_guarantee_iff (a : ℝ) : GridBilateralGuarantee a ↔ a ≤ sharpBilateral := by
  rw [grid_guarantee_iff_lower_bound]
  constructor
  · intro h
    exact le_csInf finiteSellerRatios_nonempty (fun r hr => h r hr)
  · intro h r hr
    exact le_trans h (csInf_le finiteSellerRatios_bdd hr)

theorem sharpBilateral_bounds : 1 / 2 ≤ sharpBilateral ∧ sharpBilateral < 999 / 1000 := by
  refine ⟨(grid_guarantee_iff _).mp half_bilateral_guarantee.grid, ?_⟩
  exact lt_of_not_ge (fun h => grid_guarantee_strict_upper ((grid_guarantee_iff _).mpr h))

theorem sharpBilateral_grid : GridBilateralGuarantee sharpBilateral :=
  (grid_guarantee_iff _).mpr le_rfl

/-- Unconditional comparison at the exact infimum over bilateral welfare
ratios. No numerical approximation or bilateral guarantee is a premise. -/
theorem sharpBilateral_market {B S : Type*} [DecidableEq B] [DecidableEq S]
    [Fintype B] [Fintype S] {D : B → BuyerPrior} {C : S → SellerPrior}
    (L : MarketLaw D C) (F : Family B S) (p : Allocation B S → ℕ) :
    sharpBilateral * L.firstBest F p ≤ L.secondBest F := by
  have hb := sharpBilateral_bounds
  exact sharpBilateral_grid.all_markets (by linarith [hb.1]) (by linarith [hb.2]) L F p

theorem matching_guarantee_iff (a : ℝ) : MatchingGuarantee a ↔ a ≤ sharpBilateral := by
  constructor
  · intro h
    exact (grid_guarantee_iff _).mp h.bilateral.grid
  · intro ha B S _ _ _ _ D C L F p
    exact le_trans (mul_le_mul_of_nonneg_right ha (L.firstBest_nonnegative F p))
      (sharpBilateral_market L F p)

theorem bilateral_guarantee_iff (a : ℝ) : BilateralGuarantee a ↔ a ≤ sharpBilateral := by
  constructor
  · intro h
    exact (grid_guarantee_iff _).mp h.grid
  · intro h
    exact ((matching_guarantee_iff _).mpr h).bilateral

/-- The same statement holds for every real proposed factor, with the
usual pointwise multiplication by first-best expected total welfare. -/
theorem matching_iff_bilateral (a : ℝ) : MatchingGuarantee a ↔ BilateralGuarantee a :=
  (matching_guarantee_iff a).trans (bilateral_guarantee_iff a).symm

theorem common_greatest_guarantee :
    IsGreatest {a | BilateralGuarantee a} sharpBilateral ∧
    IsGreatest {a | MatchingGuarantee a} sharpBilateral ∧
    IsGreatest {a | GridBilateralGuarantee a} sharpBilateral := by
  exact ⟨⟨(bilateral_guarantee_iff _).mpr le_rfl,
      fun a ha => (bilateral_guarantee_iff a).mp ha⟩,
    ⟨(matching_guarantee_iff _).mpr le_rfl,
      fun a ha => (matching_guarantee_iff a).mp ha⟩,
    ⟨sharpBilateral_grid, fun a ha => (grid_guarantee_iff a).mp ha⟩⟩

/-- Every larger factor has an actual bilateral counterexample with
finite seller support and positive first-best welfare. -/
theorem sharpBilateral_counterexample {a : ℝ} (ha : sharpBilateral < a) :
    ∃ (D : Unit → BuyerPrior) (C : Unit → SellerPrior) (L : MarketLaw D C),
      OnPositiveGrid (C ()) ∧ 0 < L.firstBest bilateralFamily bilateralPriority ∧
      L.secondBest bilateralFamily < a * L.firstBest bilateralFamily bilateralPriority := by
  by_contra hn
  apply (not_le_of_gt ha)
  apply (grid_guarantee_iff a).mp
  apply (grid_guarantee_iff_lower_bound a).mpr
  intro r hr
  obtain ⟨D, C, L, hg, hp, rfl⟩ := hr
  apply (le_div_iff₀ hp).mpr
  exact le_of_not_gt (fun h => hn ⟨D, C, L, hg, hp, h⟩)

/-- Attainability up to arbitrary additive tolerance uses two independent
uniform draws and the constructed truthful, ex post IR mechanisms. -/
theorem sharpBilateral_approximate {B S : Type*} [DecidableEq B] [DecidableEq S]
    [Fintype B] [Fintype S] {D : B → BuyerPrior} {C : S → SellerPrior}
    (L : MarketLaw D C) (F : Family B S) (p : Allocation B S → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ × ℝ → Direct B S, BoundedTruthful F M ∧
      BayesianIR L F (tieSeed.prod tieSeed) M ∧
      0 ≤ L.randomNet (tieSeed.prod tieSeed) M ∧
      sharpBilateral * L.firstBest F p - ε ≤ L.randomWelfare (tieSeed.prod tieSeed) M := by
  obtain ⟨q, hq⟩ := matching_priority_exists B S
  rw [L.firstBest_priority_eq F p q]
  have hb := sharpBilateral_bounds
  exact approximate_mechanism_of_bilateral_tests L F q hq
    (by linarith [hb.1]) (by linarith [hb.2]) hε
    (fun _ ht ht₁ => sharpBilateral_grid.tests ht.le ht₁.le)

end

end FE142







end






@[expose] public section

set_option Elab.async false
set_option linter.all false

namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! All feasible rank policies have integrable counterfactual cost tails.
Deletion of the edge bounds the allocation by buyer survival. -/

variable {B S : Type*} [DecidableEq B] [DecidableEq S]
variable {F : Family B S} {p : Allocation B S → ℕ} {D : B → BuyerPrior}

theorem edgeAt_value_ge_cost {v : B → ℝ} {c : S → ℝ} {i : B} {j : S}
    {x q : ℝ} (h : EdgeAt F p v c i j x q) : q ≤ x := by
  obtain ⟨m, hm, he⟩ := h
  have hn := efficient_edge_nonneg hm he
  rw [Function.update_self, Function.update_self] at hn
  exact sub_nonneg.mp hn

theorem RankPolicy.rank_mem (π : RankPolicy F p D)
    (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) {q : ℝ} (hq : 0 ≤ q) :
    π.rank v c i j q ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := (π.feasible v c i j).bounded q hq
  exact ⟨hb.1, le_trans hb.2 (probability_mass_le_one (μ := (D i).law) _)⟩

theorem RankPolicy.rank_le_survival (π : RankPolicy F p D)
    (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) {q : ℝ} (hq : 0 ≤ q) :
    π.rank v c i j q ≤ valueTail (D i).law id q := by
  refine le_trans ((π.feasible v c i j).bounded q hq).2 ?_
  apply probability_mass_mono
  intro x hx
  exact edgeAt_value_ge_cost hx

theorem RankPolicy.rank_rent_bound (π : RankPolicy F p D)
    (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (π.rank v c i j) (volume.restrict (Set.Ioi q)) ∧
      (∫ r in Set.Ioi q, π.rank v c i j r) ≤ meanExcess (D i).law id q := by
  let z := π.rank v c i j
  have hb (r : ℝ) (hr : 0 ≤ r) : 0 ≤ z r ∧ z r ≤ 1 :=
    π.rank_mem v c i j hr
  have hs (x r : ℝ) (hx : 0 ≤ x) (hxr : x ≤ r) :
      (r - x) * z r ≤ meanExcess (D i).law id x - meanExcess (D i).law id r := by
    have hr : 0 ≤ r := le_trans hx hxr
    have hle : z r ≤ valueTail (D i).law id r := π.rank_le_survival v c i j hr
    exact le_trans (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hxr))
      ((D i).valid.excess_step hxr).1
  exact allocation_tail_of_rents hb (π.feasible v c i j).anti
    (fun r _ => meanExcess_nonneg (D i).law id r) hs hq

/-! Convex combinations are taken at the level of unconditional ranks.
Each resulting policy is implemented anew by its critical transfers. -/

def RankPolicy.blend (π σ : RankPolicy F p D) {d : ℝ}
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) : RankPolicy F p D where
  rank := fun v c i j q => (1 - d) * π.rank v c i j q + d * σ.rank v c i j q
  feasible := by
    intro v c i j
    constructor
    · intro q hq
      exact blend_interval ((π.feasible v c i j).bounded q hq)
        ((σ.feasible v c i j).bounded q hq) hd hd₁
    · intro q r hq hqr
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((π.feasible v c i j).anti q r hq hqr) (sub_nonneg.mpr hd₁))
        (mul_le_mul_of_nonneg_left ((σ.feasible v c i j).anti q r hq hqr) hd)
  invariant := by
    intro v c i j
    funext q
    rw [π.invariant v c i j, σ.invariant v c i j]
  measurable := by
    intro i j
    exact (measurable_const.mul (π.measurable i j)).add
      (measurable_const.mul (σ.measurable i j))

theorem RankPolicy.blend_rank (π σ : RankPolicy F p D) {d : ℝ}
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) (q : ℝ) :
    (π.blend σ hd hd₁).rank v c i j q =
      (1 - d) * π.rank v c i j q + d * σ.rank v c i j q := rfl

/-- Expected contribution relative to efficient trade at weight zero,
and expected net receipts at weight one. The target is independent of
which retention policy is used. -/
def rankReturn (W R : ℝ → ℝ) (t c target : ℝ) (z : ℝ → ℝ) : ℝ :=
  (1 - t) * (W (z c) - c * z c - target) +
    t * (R (z c) - c * z c - (∫ q in Set.Ioi c, z q))

theorem rankReturn_blend {W R z y : ℝ → ℝ} {t c d : ℝ} (target : ℝ)
    (hW : ConcaveOn ℝ (Set.Icc 0 1) W) (hR : ConcaveOn ℝ (Set.Icc 0 1) R)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hz : z c ∈ Set.Icc (0 : ℝ) 1) (hy : y c ∈ Set.Icc (0 : ℝ) 1)
    (hzi : Integrable z (volume.restrict (Set.Ioi c)))
    (hyi : Integrable y (volume.restrict (Set.Ioi c))) :
    (1 - d) * rankReturn W R t c target z + d * rankReturn W R t c target y ≤
      rankReturn W R t c target (fun q => (1 - d) * z q + d * y q) := by
  have h₀ := sub_nonneg.mpr hd₁
  have hw := hW.2 hz hy h₀ hd (by ring)
  have hr := hR.2 hz hy h₀ hd (by ring)
  simp only [smul_eq_mul] at hw hr
  have h₁ := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht₁)
  have h₂ := mul_le_mul_of_nonneg_left hr ht
  have he : (∫ q in Set.Ioi c, (1 - d) * z q + d * y q) =
      (1 - d) * (∫ q in Set.Ioi c, z q) + d * (∫ q in Set.Ioi c, y q) := by
    rw [integral_add (hzi.const_mul (1 - d)) (hyi.const_mul d),
      integral_const_mul, integral_const_mul]
  unfold rankReturn
  rw [he]
  linear_combination h₁ + h₂

def RankPolicy.edgeReturn (π : RankPolicy F p D) (t : ℝ)
    (i : B) (j : S) (x : Profile B S) : ℝ :=
  rankReturn (rankWelfare (D i).law id (D i).quantile)
    (rankRevenue (D i).quantile) t (x.2 j)
    (∫ v, eventGain id (EdgeAt F p x.1 x.2 i j) (x.2 j) v ∂(D i).law)
    (π.rank x.1 x.2 i j)

theorem RankPolicy.edgeReturn_blend (π σ : RankPolicy F p D)
    {t d : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (i : B) (j : S) (x : Profile B S) (hc : 0 ≤ x.2 j) :
    (1 - d) * π.edgeReturn t i j x + d * σ.edgeReturn t i j x ≤
      (π.blend σ hd hd₁).edgeReturn t i j x := by
  exact rankReturn_blend
    (∫ v, eventGain id (EdgeAt F p x.1 x.2 i j) (x.2 j) v ∂(D i).law)
    ((D i).valid.rank_concave (D i).quantile_spec)
    ((D i).mhr.revenue_concave (D i).quantile_spec) ht ht₁ hd hd₁
    (π.rank_mem x.1 x.2 i j hc) (σ.rank_mem x.1 x.2 i j hc)
    (π.rank_rent_bound x.1 x.2 i j hc).1 (σ.rank_rent_bound x.1 x.2 i j hc).1

/-- An upper bound independent of the policy, including at unbounded
buyer or seller values. -/
theorem RankPolicy.edgeReturn_le (π : RankPolicy F p D)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (i : B) (j : S)
    (x : Profile B S) (hc : 0 ≤ x.2 j) :
    π.edgeReturn t i j x ≤ meanExcess (D i).law id 0 := by
  let z := π.rank x.1 x.2 i j
  let E := EdgeAt F p x.1 x.2 i j
  let W := rankWelfare (D i).law id (D i).quantile
  let R := rankRevenue (D i).quantile
  let H := ∫ v, eventGain id E (x.2 j) v ∂(D i).law
  have htarget : 0 ≤ H := by
    apply integral_nonneg
    intro v
    unfold eventGain
    split
    · rename_i he
      exact sub_nonneg.mpr (edgeAt_value_ge_cost he)
    · exact le_rfl
  have hmem := π.rank_mem x.1 x.2 i j hc
  have hrent : 0 ≤ ∫ q in Set.Ioi (x.2 j), z q := by
    apply integral_nonneg_of_ae
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro q hq
    exact (π.rank_mem x.1 x.2 i j (le_trans hc (le_of_lt hq))).1
  have hw : W (z (x.2 j)) ≤ meanExcess (D i).law id 0 := by
    simpa only [mul_zero, add_zero] using
      (D i).valid.rank_support (D i).quantile_spec hmem.1 hmem.2 0
  have hr : R (z (x.2 j)) ≤ W (z (x.2 j)) :=
    ((D i).valid.rank_bounds (D i).quantile_spec hmem.1 hmem.2).2
  have hcost : 0 ≤ x.2 j * z (x.2 j) := mul_nonneg hc hmem.1
  have h₁ := mul_le_mul_of_nonneg_left
    (show W (z (x.2 j)) - x.2 j * z (x.2 j) - H ≤ meanExcess (D i).law id 0 by
      linarith only [hw, hcost, htarget]) (sub_nonneg.mpr ht₁)
  have h₂ := mul_le_mul_of_nonneg_left
    (show R (z (x.2 j)) - x.2 j * z (x.2 j) -
        (∫ q in Set.Ioi (x.2 j), z q) ≤ meanExcess (D i).law id 0 by
      linarith only [hr, hw, hcost, hrent]) ht
  change rankReturn W R t (x.2 j) H z ≤ _
  unfold rankReturn
  linear_combination h₁ + h₂

/-- Conditional averaging for an arbitrary feasible rank policy, including
policies formed by convex combinations and pointwise limits. -/
theorem RankPolicy.edgeReturn_average (π : RankPolicy F p D)
    (hp : Function.Injective p) (t : ℝ) (i : B) (j : S)
    (x : Profile B S) (hc : 0 ≤ x.2 j) :
    Integrable (fun w : ℝ × ℝ => edgeScore F p (π.rule w.2) t 1
      (Function.update x.1 i w.1) x.2 i j) ((D i).law.prod tieSeed) ∧
    (∫ w, edgeScore F p (π.rule w.2) t 1 (Function.update x.1 i w.1) x.2 i j
      ∂((D i).law.prod tieSeed)) = π.edgeReturn t i j x := by
  let E := EdgeAt F p x.1 x.2 i j
  let z := π.rank x.1 x.2 i j
  have hz : FeasibleRank (D i).law id E z := π.feasible x.1 x.2 i j
  have hi := (π.rank_rent_bound x.1 x.2 i j hc).1
  have hav := feasibleRank_edge_average hp (D i).valid (D i).quantile_spec
    (π.feasible x.1 x.2 i j) (π.planAt_eq x.1 x.2 i j)
    (fun u _ _ => u) (fun _ => rfl) hc hi t 1
  refine ⟨hav.1, hav.2.trans ?_⟩
  have hu : UpperEvent (fun v => E v (x.2 j)) := edgeAt_upper F p x.1 x.2 i j _
  have hb := hz.bounded (x.2 j) hc
  have hw := ((D i).valid.winChance_gain (D i).quantile_spec hu hb.1 hb.2 (x.2 j)).2
  have hr := ((D i).valid.winChance_charge (D i).quantile_spec hu hb.1 hb.2 (x.2 j)).2
  change lotteryScore (D i).law id (D i).quantile (fun v => E v 0) E z t 1 (x.2 j) =
    rankReturn (rankWelfare (D i).law id (D i).quantile)
      (rankRevenue (D i).quantile) t (x.2 j)
      (∫ v, eventGain id E (x.2 j) v ∂(D i).law) z
  rw [lotteryScore, hw, hr, rankReturn]
  ring

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

variable {X B S : Type*} [MeasurableSpace X] {μ : Measure X}
  [Fintype B] [Fintype S]

theorem integral_double_finite (f : B → S → X → ℝ)
    (hi : ∀ i j, Integrable (f i j) μ) :
    Integrable (fun x => ∑ i : B, ∑ j : S, f i j x) μ ∧
    (∫ x, ∑ i : B, ∑ j : S, f i j x ∂μ) =
      ∑ i : B, ∑ j : S, ∫ x, f i j x ∂μ := by
  let g := fun i x => ∑ j : S, f i j x
  have hg (i : B) : Integrable (g i) μ :=
    integrable_finite_real_sum Finset.univ (f i) (hi i)
  refine ⟨integrable_finite_real_sum Finset.univ g hg, ?_⟩
  rw [integral_finite_real_sum Finset.univ g hg]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finite_real_sum Finset.univ (f i) (hi i)

variable [DecidableEq B] [DecidableEq S]
variable {F : Family B S} {p : Allocation B S → ℕ}
variable {D : B → BuyerPrior} {C : S → SellerPrior}

theorem RankPolicy.edgeReturn_integral (π : RankPolicy F p D)
    (L : MarketLaw D C) (hp : Function.Injective p) (t : ℝ) (i : B) (j : S) :
    Integrable (π.edgeReturn t i j) L.joint ∧
    (∫ x, π.edgeReturn t i j x ∂L.joint) =
      ∫ w, edgeScore F p (π.rule w.2) t 1 w.1.1 w.1.2 i j ∂L.seeded := by
  let f : MarketSample B S → ℝ := fun w =>
    edgeScore F p (π.rule w.2) t 1 w.1.1 w.1.2 i j
  have hv : MeasurableCoords (fun w : MarketSample B S => w.1.1) :=
    sample_buyers_measurable
  have hc : MeasurableCoords (fun w : MarketSample B S => w.1.2) :=
    sample_sellers_measurable
  have hm : Measurable f := π.edge_measurable hp measurable_snd hv hc t 1 i j
  have hi : Integrable f (L.joint.prod tieSeed) :=
    π.edge_integrable hp measurable_snd hv hc L.sample_buyer_integrable
      L.sample_seller_integrable t 1 i j
  have hsec : ∀ᵐ x ∂L.joint, Integrable
      (fun w => f (redrawBuyer i x w.1, w.2)) ((D i).law.prod tieSeed) := by
    apply (L.seller_values j).nonneg.mono
    intro x hx
    exact (π.edgeReturn_average hp t i j x hx).1
  have hav := (L.buyer i).integral_seed (redrawBuyer_measurable i) hm hi hsec
  have he : (fun x => ∫ w, f (redrawBuyer i x w.1, w.2) ∂((D i).law.prod tieSeed))
      =ᵐ[L.joint] π.edgeReturn t i j := by
    apply (L.seller_values j).nonneg.mono
    intro x hx
    exact (π.edgeReturn_average hp t i j x hx).2
  exact ⟨hav.1.congr he, (hav.2.trans (integral_congr_ae he)).symm⟩

def RankPolicy.marketReturn (π : RankPolicy F p D) (t : ℝ) (x : Profile B S) : ℝ :=
  ∑ i : B, ∑ j : S, π.edgeReturn t i j x

theorem RankPolicy.marketReturn_le (π : RankPolicy F p D)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (x : Profile B S)
    (hc : ∀ j, 0 ≤ x.2 j) :
    π.marketReturn t x ≤ ∑ i : B, ∑ _j : S, meanExcess (D i).law id 0 := by
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun j _ => π.edgeReturn_le ht ht₁ i j x (hc j)))

theorem RankPolicy.marketReturn_blend (π σ : RankPolicy F p D)
    {t d : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (x : Profile B S) (hc : ∀ j, 0 ≤ x.2 j) :
    (1 - d) * π.marketReturn t x + d * σ.marketReturn t x ≤
      (π.blend σ hd hd₁).marketReturn t x := by
  unfold RankPolicy.marketReturn
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun j _ => π.edgeReturn_blend σ ht ht₁ hd hd₁ i j x (hc j)))

theorem RankPolicy.sum_edge_identity (π : RankPolicy F p D)
    (hp : Function.Injective p) (t u : ℝ) (v : B → ℝ) (c : S → ℝ) :
    (∑ i : B, ∑ j : S, edgeScore F p (π.rule u) t 1 v c i j) =
      (1 - t) * (welfare v c ((π.direct u).allocation v c) -
        welfare v c (chosen F p v c)) + t * (π.direct u).netReceipts v c := by
  have hm : IsMatching (π.rule u v c) :=
    F.matching _ ((π.truthful hp u).1 v c)
  simp only [edgeScore, sub_self, mul_zero, zero_mul, add_zero, mul_one,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_onEdge_gain, sum_critical_balance (π.rule u) v c hm, sum_onEdge_gain]
  change (1 - t) * gain v c (π.rule u v c) + t * (π.direct u).netReceipts v c -
      (1 - t) * gain v c (chosen F p v c) =
    (1 - t) * (welfare v c (π.rule u v c) - welfare v c (chosen F p v c)) +
      t * (π.direct u).netReceipts v c
  unfold welfare
  ring

/-- The rank expression integrates to the actual mechanism's expected
welfare shortfall and net receipts, with equality for every policy. -/
theorem RankPolicy.marketReturn_integral (π : RankPolicy F p D)
    (L : MarketLaw D C) (hp : Function.Injective p) (t : ℝ) :
    Integrable (π.marketReturn t) L.joint ∧
    (∫ x, π.marketReturn t x ∂L.joint) =
      (1 - t) * (L.expectedWelfare π.direct - L.firstBest F p) +
        t * L.expectedNet π.direct := by
  have hv : MeasurableCoords (fun w : MarketSample B S => w.1.1) :=
    sample_buyers_measurable
  have hc : MeasurableCoords (fun w : MarketSample B S => w.1.2) :=
    sample_sellers_measurable
  let e := fun i j (w : MarketSample B S) =>
    edgeScore F p (π.rule w.2) t 1 w.1.1 w.1.2 i j
  have hi (i : B) (j : S) : Integrable (e i j) L.seeded :=
    π.edge_integrable hp measurable_snd hv hc L.sample_buyer_integrable
      L.sample_seller_integrable t 1 i j
  have he := integral_double_finite e hi
  have hcond := integral_double_finite (π.edgeReturn t)
    (fun i j => (π.edgeReturn_integral L hp t i j).1)
  have hb := π.bounded_truthful hp
  have hw := hb.welfare_integrable L
  have hn := hb.net_integrable L
  have hf := welfare_integrable_of_edges
    (m := fun w : MarketSample B S => chosen F p w.1.1 w.1.2)
    (chosen_reports_measurable F p hp hv hc)
    L.sample_buyer_integrable L.sample_seller_integrable
  refine ⟨hcond.1, ?_⟩
  calc
    _ = ∑ i : B, ∑ j : S, ∫ x, π.edgeReturn t i j x ∂L.joint := hcond.2
    _ = ∑ i : B, ∑ j : S, ∫ w, e i j w ∂L.seeded := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact (π.edgeReturn_integral L hp t i j).2
    _ = ∫ w, ∑ i : B, ∑ j : S, e i j w ∂L.seeded := he.2.symm
    _ = ∫ w, (1 - t) *
        (welfare w.1.1 w.1.2 ((π.direct w.2).allocation w.1.1 w.1.2) -
          welfare w.1.1 w.1.2 (chosen F p w.1.1 w.1.2)) +
        t * (π.direct w.2).netReceipts w.1.1 w.1.2 ∂L.seeded := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun w => π.sum_edge_identity hp t w.2 w.1.1 w.1.2)
    _ = _ := by
      have hdiff : Integrable (fun w : MarketSample B S =>
          welfare w.1.1 w.1.2 ((π.direct w.2).allocation w.1.1 w.1.2) -
          welfare w.1.1 w.1.2 (chosen F p w.1.1 w.1.2)) L.seeded := hw.sub hf
      rw [integral_add (hdiff.const_mul (1 - t)) (hn.const_mul t),
        integral_const_mul, integral_const_mul, integral_sub hw hf,
        L.firstBest_seed F p hp] <;> rfl

/-- Blending the fractions weakly improves both coordinates relative to
random selection of the two policies. -/
theorem RankPolicy.blend_means (π σ : RankPolicy F p D)
    (L : MarketLaw D C) (hp : Function.Injective p)
    {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) :
    (1 - d) * L.expectedWelfare π.direct + d * L.expectedWelfare σ.direct ≤
      L.expectedWelfare (π.blend σ hd hd₁).direct ∧
    (1 - d) * L.expectedNet π.direct + d * L.expectedNet σ.direct ≤
      L.expectedNet (π.blend σ hd hd₁).direct := by
  let τ := π.blend σ hd hd₁
  have hc : ∀ᵐ x ∂L.joint, ∀ j, 0 ≤ x.2 j :=
    ae_all_iff.mpr (fun j => (L.seller_values j).nonneg)
  have htest (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
      (1 - d) * ((1 - t) * (L.expectedWelfare π.direct - L.firstBest F p) +
        t * L.expectedNet π.direct) +
      d * ((1 - t) * (L.expectedWelfare σ.direct - L.firstBest F p) +
        t * L.expectedNet σ.direct) ≤
      (1 - t) * (L.expectedWelfare τ.direct - L.firstBest F p) +
        t * L.expectedNet τ.direct := by
    have hπ := π.marketReturn_integral L hp t
    have hσ := σ.marketReturn_integral L hp t
    have hτ := τ.marketReturn_integral L hp t
    rw [← hπ.2, ← hσ.2, ← hτ.2, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hπ.1.const_mul (1 - d)) (hσ.1.const_mul d)]
    apply integral_mono_ae ((hπ.1.const_mul (1 - d)).add (hσ.1.const_mul d)) hτ.1
    exact hc.mono (fun x hx => π.marketReturn_blend σ ht ht₁ hd hd₁ x hx)
  have h₀ := htest 0 le_rfl zero_le_one
  have h₁ := htest 1 zero_le_one le_rfl
  change (1 - d) * L.expectedWelfare π.direct + d * L.expectedWelfare σ.direct ≤
      L.expectedWelfare τ.direct ∧
    (1 - d) * L.expectedNet π.direct + d * L.expectedNet σ.direct ≤ L.expectedNet τ.direct
  constructor
  · linear_combination h₀
  · linear_combination h₁

/-- Approximation inside the rank-policy class, with an arbitrarily small
budget tolerance. This is useful for taking convex averages of a sequence
of policies without introducing any extra randomization. -/
theorem approximate_rank_policy (L : MarketLaw D C) (F : Family B S)
    (p : Allocation B S → ℕ) (hp : Function.Injective p)
    {a ε : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hε : 0 < ε)
    (htest : ∀ t : ℝ, 0 < t → t < 1 → BilateralTests t a) :
    ∃ π : RankPolicy F p D, -ε ≤ L.expectedNet π.direct ∧
      a * L.firstBest F p - ε ≤ L.expectedWelfare π.direct := by
  let K : RankPolicy F p D → Prop := fun _ => True
  let g := fun π : RankPolicy F p D => L.expectedWelfare π.direct - a * L.firstBest F p
  let P := fun π : RankPolicy F p D => L.expectedNet π.direct
  have hweighted : ∀ t : ℝ, 0 < t → t < 1 →
      ∃ π, K π ∧ 0 ≤ (1 - t) * g π + t * P π := by
    intro t ht ht₁
    obtain ⟨π, _, hh⟩ := weighted_matching_of_bilateral_tests L F p hp
      ht ht₁.le ha ha₁ (htest t ht ht₁)
    exact ⟨π, trivial, hh⟩
  have hprice := positive_price_test K g P hweighted
  have hprofit : ∃ π, K π ∧ 0 < P π + ε := by
    have hF := L.firstBest_nonnegative F p
    let r := (L.firstBest F p + 1) / ε
    have hr : 0 < r := div_pos (add_pos_of_nonneg_of_pos hF zero_lt_one) hε
    have hid : r * ε = L.firstBest F p + 1 := div_mul_cancel₀ _ hε.ne'
    obtain ⟨π, hπ, hh⟩ := hprice r hr
    have hmax := ((π.bounded_truthful hp).bayesian L tieSeed).welfare_le p hp
    change L.expectedWelfare π.direct ≤ L.firstBest F p at hmax
    refine ⟨π, hπ, ?_⟩
    apply pos_of_mul_pos_right _ hr.le
    unfold g at hh
    linarith only [hh, hid, hmax, mul_nonneg ha hF]
  have hcap : ∃ C₀, ∀ π, K π → P π + ε ≤ C₀ := by
    refine ⟨L.buyerCap + ε, ?_⟩
    intro π _
    exact add_le_add ((π.bounded_truthful hp).expectedNet_le L) le_rfl
  have hshift (r : ℝ) (hr : 0 < r) : ∃ π, K π ∧ 0 ≤ g π + r * (P π + ε) := by
    obtain ⟨π, hπ, hh⟩ := hprice r hr
    exact ⟨π, hπ, by linarith only [hh, mul_pos hr hε]⟩
  obtain ⟨π, σ, _, _, d, hd, hd₁, hn, hw⟩ :=
    two_outcome_mixture K g (fun π => P π + ε) hprofit hcap hshift hε
  have hblend := π.blend_means σ L hp hd hd₁
  refine ⟨π.blend σ hd hd₁, ?_, ?_⟩
  · unfold P at hn
    linarith only [hn, hblend.2]
  · unfold g at hw
    linarith only [hw, hblend.1]

end

end FE142

end



@[expose] public section

set_option Elab.async false
set_option linter.all false

namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! A lower limit of fractions is defined on every report, including
counterfactual seller reports of zero probability. The lower limit is
particularly useful because the rent integral enters revenue negatively. -/

def eventualFloors (s : ℕ → ℝ) : Set ℝ :=
  {r | ∀ᶠ n in atTop, r ≤ s n}

def lowerSequence (s : ℕ → ℝ) : ℝ := sSup (eventualFloors s)

theorem eventualFloors_nonempty {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) :
    (eventualFloors s).Nonempty := ⟨0, Eventually.of_forall hs⟩

theorem eventualFloors_bound {s : ℕ → ℝ} {a : ℝ} (hs : ∀ n, s n ≤ a) :
    ∀ r ∈ eventualFloors s, r ≤ a := by
  intro r hr
  obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, r ≤ s n from hr).exists
  exact le_trans hn (hs n)

theorem lowerSequence_bounds {s : ℕ → ℝ} {a : ℝ}
    (hs : ∀ n, 0 ≤ s n) (ha : ∀ n, s n ≤ a) :
    0 ≤ lowerSequence s ∧ lowerSequence s ≤ a := by
  have hb : BddAbove (eventualFloors s) := ⟨a, eventualFloors_bound ha⟩
  exact ⟨le_csSup hb (show 0 ∈ eventualFloors s from Eventually.of_forall hs),
    csSup_le (eventualFloors_nonempty hs) (eventualFloors_bound ha)⟩

theorem lowerSequence_mono {s t : ℕ → ℝ}
    (hs : ∀ n, 0 ≤ s n) (ht : ∀ n, t n ≤ 1) (hle : ∀ n, s n ≤ t n) :
    lowerSequence s ≤ lowerSequence t := by
  have hb : BddAbove (eventualFloors t) := ⟨1, eventualFloors_bound ht⟩
  apply csSup_le (eventualFloors_nonempty hs)
  intro r hr
  apply le_csSup hb
  exact (show ∀ᶠ n in atTop, r ≤ s n from hr).mono
    (fun n hn => le_trans hn (hle n))

theorem lowerSequence_eventually {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    {r : ℝ} (hr : r < lowerSequence s) : ∀ᶠ n in atTop, r < s n := by
  by_contra hn
  apply (not_le_of_gt hr)
  apply csSup_le (eventualFloors_nonempty hs)
  intro a ha
  apply le_of_not_gt
  intro hgt
  exact hn ((show ∀ᶠ n in atTop, a ≤ s n from ha).mono
    (fun n h => lt_of_lt_of_le hgt h))

theorem lowerSequence_eq {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Set.Icc (0 : ℝ) 1)
    {a : ℝ} (ha : Tendsto s atTop (𝓝 a)) : lowerSequence s = a := by
  have hb : BddAbove (eventualFloors s) :=
    ⟨1, eventualFloors_bound (fun n => (hs n).2)⟩
  apply le_antisymm
  · apply csSup_le (eventualFloors_nonempty (fun n => (hs n).1))
    intro r hr
    exact ge_of_tendsto ha hr
  · apply le_of_not_gt
    intro hlt
    obtain ⟨r, hlo, hhi⟩ := exists_between hlt
    have he : ∀ᶠ n in atTop, r < s n := ha.eventually (Ioi_mem_nhds hhi)
    have hmem : r ∈ eventualFloors s := he.mono (fun _ h => h.le)
    exact (not_le_of_gt hlo) (le_csSup hb hmem)

variable {X : Type*} [MeasurableSpace X]

theorem measurable_tail_comparison {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (N : ℕ) :
    MeasurableSet {x | ∀ n : ℕ, N ≤ n → g x ≤ f n x} := by
  have he : {x | ∀ n : ℕ, N ≤ n → g x ≤ f n x} =
      ⋂ n : ℕ, {x | N ≤ n → g x ≤ f n x} := by
    ext x
    simp
  rw [he]
  apply MeasurableSet.iInter
  intro n
  by_cases hn : N ≤ n
  · simp only [hn, true_implies]
    exact measurableSet_le hg (hf n)
  · simp [hn]

theorem measurable_lowerSequence (f : ℕ → X → ℝ)
    (hf : ∀ n, Measurable (f n))
    (hb : ∀ n x, f n x ∈ Set.Icc (0 : ℝ) 1) :
    Measurable (fun x => lowerSequence (fun n => f n x)) := by
  apply measurable_of_Ioi
  intro d
  let P := fun x (r : ℚ) => d < (r : ℝ) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (r : ℝ) ≤ f n x
  have hm (r : ℚ) : MeasurableSet {x | P x r} := by
    have htail : MeasurableSet {x | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (r : ℝ) ≤ f n x} :=
      measurable_countable_some
        (fun x (N : ℕ) => ∀ n : ℕ, N ≤ n → (r : ℝ) ≤ f n x)
        (fun N => measurable_tail_comparison hf
          (g := fun _ => (r : ℝ)) measurable_const N)
    exact (measurable_constant_truth (X := X) (d < (r : ℝ))).inter htail
  have he : {x | d < lowerSequence (fun n => f n x)} = {x | ∃ r : ℚ, P x r} := by
    ext x
    change d < lowerSequence (fun n => f n x) ↔ ∃ r : ℚ, P x r
    constructor
    · intro hx
      obtain ⟨r, hlo, hhi⟩ := exists_rat_btwn hx
      have hev := lowerSequence_eventually (s := fun n => f n x)
        (fun n => (hb n x).1) hhi
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      exact ⟨r, hlo, N, fun n hn => (hN n hn).le⟩
    · rintro ⟨r, hlo, N, hN⟩
      have hbound : BddAbove (eventualFloors (fun n => f n x)) :=
        ⟨1, eventualFloors_bound (fun n => (hb n x).2)⟩
      have hmem : (r : ℝ) ∈ eventualFloors (fun n => f n x) :=
        eventually_atTop.mpr ⟨N, hN⟩
      exact lt_of_lt_of_le hlo (le_csSup hbound hmem)
  change MeasurableSet {x | d < lowerSequence (fun n => f n x)}
  rw [he]
  exact measurable_countable_some P hm

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! A real-integral lower bound for a sequence of nonnegative functions.
The measure may be infinite, as it is for all higher seller reports.
The covering sets use measurable representatives of the integrands. -/

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem lower_integral_eventually {f : ℕ → X → ℝ} {g : X → ℝ}
    (hi : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x) (hgn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hl : ∀ᵐ x ∂μ, ∀ a : ℝ, a < g x → ∀ᶠ n in atTop, a < f n x)
    {r : ℝ} (hr : r < ∫ x, g x ∂μ) :
    ∀ᶠ n in atTop, r < ∫ x, f n x ∂μ := by
  rcases lt_or_ge r 0 with hr₀ | hr₀
  · exact Eventually.of_forall (fun n => lt_of_lt_of_le hr₀
      (integral_nonneg_of_ae (hn n)))
  let I := ∫ x, g x ∂μ
  have hI : 0 < I := lt_of_le_of_lt hr₀ hr
  have hrI : r < I := hr
  let d := ((r + I) / 2) / I
  have hd : 0 ≤ d := div_nonneg (half_pos (add_pos_of_nonneg_of_pos hr₀ hI)).le hI.le
  have hd₁ : d < 1 := (div_lt_iff₀ hI).mpr (by linarith only [hrI])
  have hid : d * I = (r + I) / 2 := div_mul_cancel₀ _ hI.ne'
  have hgm := hg.aestronglyMeasurable.aemeasurable
  let G : X → ℝ := fun x => ‖hgm.mk g x‖
  have hG : Measurable G := hgm.measurable_mk.norm
  have hGn (x : X) : 0 ≤ G x := norm_nonneg _
  have he : g =ᵐ[μ] G := by
    apply (hgn.and hgm.ae_eq_mk).mono
    intro x hx
    change g x = ‖hgm.mk g x‖
    rw [← hx.2, Real.norm_eq_abs, abs_of_nonneg hx.1]
  have hGi : Integrable G μ := hg.congr he
  have hfm (n : ℕ) := (hi n).aestronglyMeasurable.aemeasurable
  let F : ℕ → X → ℝ := fun n => (hfm n).mk (f n)
  have hF (n : ℕ) : Measurable (F n) := (hfm n).measurable_mk
  have hfe : ∀ᵐ x ∂μ, ∀ n, f n x = F n x :=
    ae_all_iff.mpr (fun n => (hfm n).ae_eq_mk)
  have hfn : ∀ᵐ x ∂μ, ∀ n, 0 ≤ f n x := ae_all_iff.mpr hn
  let E := fun N : ℕ => {x | ∀ n : ℕ, N ≤ n → d * G x ≤ F n x}
  have hE (N : ℕ) : MeasurableSet (E N) :=
    measurable_tail_comparison hF (measurable_const.mul hG) N
  have hmono : Monotone E := by
    intro N M hNM x hx n hn'
    exact hx n (le_trans hNM hn')
  have hcover : ∀ᵐ x ∂μ, ∃ N, x ∈ E N := by
    apply (he.and (hfe.and (hfn.and hl))).mono
    intro x hx
    obtain ⟨hxg, hxf, hxn, hxl⟩ := hx
    rcases eq_or_lt_of_le (hGn x) with hz | hp
    · refine ⟨0, ?_⟩
      intro n _
      rw [← hz, mul_zero, ← hxf n]
      exact hxn n
    · have hlt : d * G x < g x := by
        rw [hxg]
        simpa only [one_mul] using mul_lt_mul_of_pos_right hd₁ hp
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hxl _ hlt)
      refine ⟨N, ?_⟩
      intro n hn'
      rw [← hxf n]
      exact (hN n hn').le
  have hsmall : r < ∫ x, d * G x ∂μ := by
    rw [integral_const_mul, ← integral_congr_ae he]
    change r < d * I
    linarith only [hid, hrI]
  obtain ⟨N, hN⟩ := integral_approx_on_cover (hGi.const_mul d)
    (measurable_const.mul hG) (fun x => mul_nonneg hd (hGn x)) E hE hmono hcover hsmall
  have hint := real_indicator_integrable (hE N) (hGi.const_mul d)
  refine (eventually_ge_atTop N).mono ?_
  intro n hn'
  refine lt_of_lt_of_le hN (integral_mono_ae hint (hi n) ?_)
  apply (hfe.and (hn n)).mono
  intro x hx
  change (E N).indicator (fun x => d * G x) x ≤ f n x
  by_cases hmem : x ∈ E N
  · rw [Set.indicator_of_mem hmem, hx.1 n]
    exact hmem n hn'
  · rw [Set.indicator_of_notMem hmem]
    exact hx.2

def UpperLimitAtMost (s : ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ r : ℝ, v < r → ∀ᶠ n in atTop, s n < r

theorem UpperLimitAtMost.add {s t : ℕ → ℝ} {a b : ℝ}
    (hs : UpperLimitAtMost s a) (ht : UpperLimitAtMost t b) :
    UpperLimitAtMost (fun n => s n + t n) (a + b) := by
  intro r hr
  let d := (r - (a + b)) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hr)
  have h₁ := hs (a + d) (lt_add_of_pos_right _ hd)
  have h₂ := ht (b + d) (lt_add_of_pos_right _ hd)
  refine (h₁.and h₂).mono ?_
  intro n hn
  have he : 2 * d = r - (a + b) := by unfold d; ring
  linarith only [hn.1, hn.2, he]

theorem upperLimitAtMost_sum {I : Type*} (A : Finset I)
    (s : I → ℕ → ℝ) (v : I → ℝ) (h : ∀ i, UpperLimitAtMost (s i) (v i)) :
    UpperLimitAtMost (fun n => ∑ i ∈ A, s i n) (∑ i ∈ A, v i) := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ hr => Eventually.of_forall (fun _ => hr)
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem UpperLimitAtMost.lower_bound {s ε : ℕ → ℝ} {a v : ℝ}
    (h : UpperLimitAtMost s v) (hε : Tendsto ε atTop (𝓝 0))
    (hle : ∀ n, a - ε n ≤ s n) : a ≤ v := by
  apply le_of_not_gt
  intro hgt
  obtain ⟨r, hvr, hra⟩ := exists_between hgt
  have he : ∀ᶠ n in atTop, ε n < a - r :=
    hε.eventually (Iio_mem_nhds (sub_pos.mpr hra))
  obtain ⟨n, hn, hn'⟩ := ((h r hvr).and he).exists
  linarith only [hn, hn', hle n]

/-- An integrable upper bound suffices for the reverse inequality. Here
all market returns have a common constant upper bound. -/
theorem upperLimitAtMost_integral [IsProbabilityMeasure μ]
    {f : ℕ → X → ℝ} {g : X → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, f n x ≤ C) (hgb : ∀ᵐ x ∂μ, g x ≤ C)
    (hl : ∀ᵐ x ∂μ, UpperLimitAtMost (fun n => f n x) (g x)) :
    UpperLimitAtMost (fun n => ∫ x, f n x ∂μ) (∫ x, g x ∂μ) := by
  have he (y : X → ℝ) (hy : Integrable y μ) :
      (∫ x, C - y x ∂μ) = C - ∫ x, y x ∂μ := by
    rw [integral_sub (integrable_const C) hy]
    simp [integral_const, Measure.real]
  intro r hr
  have hsmall : C - r < ∫ x, C - g x ∂μ := by
    rw [he g hg]
    exact sub_lt_sub_left hr C
  have hev : ∀ᶠ n in atTop, C - r < ∫ x, C - f n x ∂μ := by
    refine lower_integral_eventually (f := fun n x => C - f n x)
      (g := fun x => C - g x) (fun n => (integrable_const C).sub (hi n))
      ((integrable_const C).sub hg) ?_ ?_ ?_ hsmall
    · intro n
      exact (hb n).mono (fun _ hx => sub_nonneg.mpr hx)
    · exact hgb.mono (fun _ hx => sub_nonneg.mpr hx)
    · apply hl.mono
      intro x hx a ha
      have hlt : g x < C - a := by linarith only [ha]
      refine (hx _ hlt).mono ?_
      intro n hn
      linarith only [hn]
  refine hev.mono ?_
  intro n hn
  rw [he (f n) (hi n)] at hn
  linarith only [hn]

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

variable {B S : Type*} [DecidableEq B] [DecidableEq S]
variable {F : Family B S} {p : Allocation B S → ℕ}
variable {D : B → BuyerPrior} {C : S → SellerPrior}

/-- Taking a lower limit on the full report space preserves eligibility,
monotonicity, independence of endpoint reports, and measurability. -/
def RankPolicy.lowerLimit (P : ℕ → RankPolicy F p D) : RankPolicy F p D where
  rank := fun v c i j q => lowerSequence (fun n => (P n).rank v c i j (max q 0))
  feasible := by
    intro v c i j
    constructor
    · intro q hq
      simp only [max_eq_left hq]
      exact lowerSequence_bounds
        (fun n => ((P n).feasible v c i j |>.bounded q hq).1)
        (fun n => ((P n).feasible v c i j |>.bounded q hq).2)
    · intro q r hq hqr
      have hr := le_trans hq hqr
      simp only [max_eq_left hq, max_eq_left hr]
      exact lowerSequence_mono
        (fun n => ((P n).rank_mem v c i j hr).1)
        (fun n => ((P n).rank_mem v c i j hq).2)
        (fun n => ((P n).feasible v c i j).anti q r hq hqr)
  invariant := by
    intro v c i j
    funext q
    apply congrArg lowerSequence
    funext n
    exact congrFun ((P n).invariant v c i j) (max q 0)
  measurable := by
    intro i j
    refine measurable_lowerSequence
      (fun n (w : Profile B S × ℝ) => (P n).rank w.1.1 w.1.2 i j (max w.2 0)) ?_ ?_
    · intro n
      exact ((P n).measurable i j).comp
        (measurable_fst.prodMk (measurable_snd.max measurable_const))
    · intro n w
      exact (P n).rank_mem w.1.1 w.1.2 i j (le_max_right _ _)

theorem RankPolicy.lowerLimit_rank (P : ℕ → RankPolicy F p D)
    (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) {q : ℝ} (hq : 0 ≤ q) :
    (RankPolicy.lowerLimit P).rank v c i j q =
      lowerSequence (fun n => (P n).rank v c i j q) := by
  simp only [RankPolicy.lowerLimit, max_eq_left hq]

/-- No convergence assumption at higher counterfactual costs is needed.
The rent of the limiting rule cannot exceed the lower limit of rents. -/
theorem RankPolicy.lowerLimit_rent (P : ℕ → RankPolicy F p D)
    (v : B → ℝ) (c : S → ℝ) (i : B) (j : S) {q r : ℝ} (hq : 0 ≤ q)
    (hr : r < ∫ u in Set.Ioi q, (RankPolicy.lowerLimit P).rank v c i j u) :
    ∀ᶠ n in atTop, r < ∫ u in Set.Ioi q, (P n).rank v c i j u := by
  let τ := RankPolicy.lowerLimit P
  refine lower_integral_eventually (f := fun n => (P n).rank v c i j)
    (g := τ.rank v c i j) (fun n => ((P n).rank_rent_bound v c i j hq).1)
    (τ.rank_rent_bound v c i j hq).1 ?_ ?_ ?_ hr
  · intro n
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro u hu
    exact ((P n).rank_mem v c i j (le_trans hq (le_of_lt hu))).1
  · apply (ae_restrict_mem measurableSet_Ioi).mono
    intro u hu
    exact (τ.rank_mem v c i j (le_trans hq (le_of_lt hu))).1
  · apply (ae_restrict_mem measurableSet_Ioi).mono
    intro u hu a ha
    have hu₀ := le_trans hq (le_of_lt hu)
    have he : τ.rank v c i j u = lowerSequence (fun n => (P n).rank v c i j u) :=
      RankPolicy.lowerLimit_rank P v c i j hu₀
    rw [he] at ha
    exact lowerSequence_eventually (fun n => ((P n).rank_mem v c i j hu₀).1) ha

/-- At a realized cost where the fractions converge, the objective is
upper semicontinuous along the policies. This includes both pure welfare
and pure net-receipts objectives. -/
theorem RankPolicy.lowerLimit_edge (P : ℕ → RankPolicy F p D)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (i : B) (j : S)
    (x : Profile B S) (hc : 0 ≤ x.2 j)
    (hconv : ∃ a : ℝ, Tendsto (fun n => (P n).rank x.1 x.2 i j (x.2 j))
      atTop (𝓝 a)) :
    UpperLimitAtMost (fun n => (P n).edgeReturn t i j x)
      ((RankPolicy.lowerLimit P).edgeReturn t i j x) := by
  let τ := RankPolicy.lowerLimit P
  let y := fun σ : RankPolicy F p D => σ.rank x.1 x.2 i j (x.2 j)
  let L := fun σ : RankPolicy F p D => ∫ q in Set.Ioi (x.2 j), σ.rank x.1 x.2 i j q
  let W := rankWelfare (D i).law id (D i).quantile
  let R := rankRevenue (D i).quantile
  let H := ∫ v, eventGain id (EdgeAt F p x.1 x.2 i j) (x.2 j) v ∂(D i).law
  let J := fun r => (1 - t) * (W r - x.2 j * r - H) + t * (R r - x.2 j * r)
  have hid (σ : RankPolicy F p D) : σ.edgeReturn t i j x = J (y σ) - t * L σ := by
    unfold RankPolicy.edgeReturn rankReturn J y W R H L
    ring
  have hmem (σ : RankPolicy F p D) : y σ ∈ Set.Icc (0 : ℝ) 1 :=
    σ.rank_mem x.1 x.2 i j hc
  obtain ⟨a, ha⟩ := hconv
  have he : y τ = a := by
    change (RankPolicy.lowerLimit P).rank x.1 x.2 i j (x.2 j) = a
    rw [RankPolicy.lowerLimit_rank P x.1 x.2 i j hc]
    exact lowerSequence_eq (fun n => hmem (P n)) ha
  have hy : Tendsto (fun n => y (P n)) atTop (𝓝 (y τ)) := by
    rw [he]
    exact ha
  have hy' : Tendsto (fun n => y (P n)) atTop (𝓝[Set.Icc 0 1] (y τ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy, Eventually.of_forall (fun n => hmem (P n))⟩
  have hw : Tendsto W (𝓝[Set.Icc 0 1] (y τ)) (𝓝 (W (y τ))) :=
    (D i).valid.rankWelfare_continuous (D i).mhr (D i).quantile_spec _ (hmem τ)
  have hr : Tendsto R (𝓝[Set.Icc 0 1] (y τ)) (𝓝 (R (y τ))) :=
    (D i).valid.rankRevenue_continuous (D i).mhr (D i).quantile_spec _ (hmem τ)
  have hcost : Tendsto (fun n => x.2 j * y (P n)) atTop (𝓝 (x.2 j * y τ)) :=
    tendsto_const_nhds.mul hy
  have hJ : Tendsto (fun n => J (y (P n))) atTop (𝓝 (J (y τ))) :=
    (tendsto_const_nhds.mul (((hw.comp hy').sub hcost).sub tendsto_const_nhds)).add
      (tendsto_const_nhds.mul ((hr.comp hy').sub hcost))
  intro r hgt
  change τ.edgeReturn t i j x < r at hgt
  rw [hid τ] at hgt
  let δ := (r - (J (y τ) - t * L τ)) / 3
  have hδ : 0 < δ := by unfold δ; linarith only [hgt]
  have hd : 3 * δ = r - (J (y τ) - t * L τ) := by unfold δ; ring
  have hnear : ∀ᶠ n in atTop, J (y (P n)) < J (y τ) + δ :=
    hJ.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hδ))
  have hrent : ∀ᶠ n in atTop, L τ - δ < L (P n) :=
    RankPolicy.lowerLimit_rent P x.1 x.2 i j hc (sub_lt_self _ hδ)
  refine (hnear.and hrent).mono ?_
  intro n hn
  change (P n).edgeReturn t i j x < r
  rw [hid (P n)]
  have h₁ := mul_le_mul_of_nonneg_left hn.2.le ht
  have h₂ := mul_le_of_le_one_left hδ.le ht₁
  linarith only [hn.1, h₁, h₂, hd, hδ]

variable [Fintype B] [Fintype S]

def RankPolicy.ConvergesOnReports (P : ℕ → RankPolicy F p D)
    (L : MarketLaw D C) : Prop :=
  ∀ᵐ x ∂L.joint, ∀ i j, ∃ r : ℝ,
    Tendsto (fun n => (P n).rank x.1 x.2 i j (x.2 j)) atTop (𝓝 r)

theorem RankPolicy.lowerLimit_market (P : ℕ → RankPolicy F p D)
    (L : MarketLaw D C) (hp : Function.Injective p)
    (hconv : RankPolicy.ConvergesOnReports P L)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    UpperLimitAtMost (fun n => (1 - t) *
      (L.expectedWelfare (P n).direct - L.firstBest F p) + t * L.expectedNet (P n).direct)
      ((1 - t) * (L.expectedWelfare (RankPolicy.lowerLimit P).direct - L.firstBest F p) +
        t * L.expectedNet (RankPolicy.lowerLimit P).direct) := by
  let τ := RankPolicy.lowerLimit P
  let b := ∑ i : B, ∑ _j : S, meanExcess (D i).law id 0
  have hc : ∀ᵐ x ∂L.joint, ∀ j, 0 ≤ x.2 j :=
    ae_all_iff.mpr (fun j => (L.seller_values j).nonneg)
  have hb (σ : RankPolicy F p D) : ∀ᵐ x ∂L.joint, σ.marketReturn t x ≤ b :=
    hc.mono (fun x hx => σ.marketReturn_le ht ht₁ x hx)
  have hpoint : ∀ᵐ x ∂L.joint, UpperLimitAtMost
      (fun n => (P n).marketReturn t x) (τ.marketReturn t x) := by
    apply (hc.and hconv).mono
    intro x hx
    refine upperLimitAtMost_sum Finset.univ
      (fun i n => ∑ j : S, (P n).edgeReturn t i j x)
      (fun i => ∑ j : S, τ.edgeReturn t i j x) ?_
    intro i
    exact upperLimitAtMost_sum Finset.univ
      (fun j n => (P n).edgeReturn t i j x) (fun j => τ.edgeReturn t i j x)
      (fun j => RankPolicy.lowerLimit_edge P ht ht₁ i j x (hx.1 j) (hx.2 i j))
  have hav := upperLimitAtMost_integral (μ := L.joint) (C := b)
    (f := fun n => (P n).marketReturn t) (g := τ.marketReturn t)
    (fun n => ((P n).marketReturn_integral L hp t).1)
    (τ.marketReturn_integral L hp t).1 (fun n => hb (P n)) (hb τ) hpoint
  have he (σ : RankPolicy F p D) := (σ.marketReturn_integral L hp t).2
  simp only [he] at hav
  exact hav

/-- The only convergence required here is almost sure convergence of
fractions at the realized reports. Counterfactual rents were handled by
the lower integral inequality on the entire half-line. -/
theorem RankPolicy.limit_attains (P : ℕ → RankPolicy F p D)
    (L : MarketLaw D C) (hp : Function.Injective p)
    (hconv : RankPolicy.ConvergesOnReports P L)
    {A : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hn : ∀ n, -ε n ≤ L.expectedNet (P n).direct)
    (hw : ∀ n, A - ε n ≤ L.expectedWelfare (P n).direct) :
    0 ≤ L.expectedNet (RankPolicy.lowerLimit P).direct ∧
      A ≤ L.expectedWelfare (RankPolicy.lowerLimit P).direct := by
  have h₀ := RankPolicy.lowerLimit_market P L hp hconv
    (t := 0) le_rfl zero_le_one
  have h₁ := RankPolicy.lowerLimit_market P L hp hconv
    (t := 1) zero_le_one le_rfl
  simp only [sub_self, zero_mul, zero_add, one_mul] at h₁
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h₀
  constructor
  · apply h₁.lower_bound hε
    intro n
    rw [zero_sub]
    exact hn n
  · have hle : A - L.firstBest F p ≤
        L.expectedWelfare (RankPolicy.lowerLimit P).direct - L.firstBest F p := by
      apply h₀.lower_bound hε
      intro n
      linarith only [hw n]
    linarith only [hle]

end

end FE142

end



@[expose] public section

set_option Elab.async false
set_option linter.all false

namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! Almost sure convergence from summable expected variation. The proof
uses monotone convergence of the nonnegative partial variations. -/

theorem bounded_monotone_real_limit {s : ℕ → ℝ} (hm : Monotone s)
    {b : ℝ} (hb : ∀ n, s n ≤ b) : ∃ a, Tendsto s atTop (𝓝 a) := by
  let A := Set.range s
  have hne : A.Nonempty := ⟨s 0, 0, rfl⟩
  have hbd : BddAbove A := by
    refine ⟨b, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hb n
  refine ⟨sSup A, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro r hr
    obtain ⟨n, hn⟩ : ∃ n, r < s n := by
      by_contra hno
      apply (not_le_of_gt hr)
      apply csSup_le hne
      rintro _ ⟨n, rfl⟩
      exact le_of_not_gt (fun h => hno ⟨n, h⟩)
    exact (eventually_ge_atTop n).mono (fun m hnm => lt_of_lt_of_le hn (hm hnm))
  · intro r hr
    exact Eventually.of_forall (fun n => lt_of_le_of_lt
      (le_csSup hbd (show s n ∈ A from ⟨n, rfl⟩)) hr)

theorem bounded_variation_real_limit (s : ℕ → ℝ)
    (hs : ∀ n, s n ≤ 1) {b : ℝ}
    (hb : ∀ n, (∑ k ∈ Finset.range n, ‖s (k + 1) - s k‖) ≤ b) :
    ∃ a, Tendsto s atTop (𝓝 a) := by
  let V := fun n : ℕ => ∑ k ∈ Finset.range n, ‖s (k + 1) - s k‖
  have hstep (n : ℕ) : V (n + 1) = V n + ‖s (n + 1) - s n‖ := by
    exact Finset.sum_range_succ _ _
  have hm : Monotone V := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hstep]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hm' : Monotone (fun n => s n + V n) := by
    apply monotone_nat_of_le_succ
    intro n
    change s n + V n ≤ s (n + 1) + V (n + 1)
    rw [hstep, Real.norm_eq_abs]
    linarith only [neg_le_abs (s (n + 1) - s n)]
  obtain ⟨a, ha⟩ := bounded_monotone_real_limit hm (b := b) hb
  obtain ⟨c, hc⟩ := bounded_monotone_real_limit hm' (b := 1 + b)
    (fun n => add_le_add (hs n) (hb n))
  refine ⟨c - a, ?_⟩
  have hlim : Tendsto (fun n => s n + V n - V n) atTop (𝓝 (c - a)) := hc.sub ha
  simpa only [add_sub_cancel_right] using hlim

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem ae_limit_of_expected_variation (f : ℕ → X → ℝ)
    (hf : ∀ n, Measurable (f n))
    (hb : ∀ n x, f n x ∈ Set.Icc (0 : ℝ) 1)
    (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hd : ∀ n, (∫ x, ‖f (n + 1) x - f n x‖ ∂μ) ≤ e n - e (n + 1)) :
    ∀ᵐ x ∂μ, ∃ a : ℝ, Tendsto (fun n => f n x) atTop (𝓝 a) := by
  let g := fun n x => ‖f (n + 1) x - f n x‖
  let V := fun n x => ∑ k ∈ Finset.range n, g k x
  let H := fun n x => ENNReal.ofReal (V n x)
  have hi (n : ℕ) : Integrable (f n) μ :=
    (unit_interval_integral (μ := μ) (hf n) (fun x => hb n x)).1
  have hgi (n : ℕ) : Integrable (g n) μ := ((hi (n + 1)).sub (hi n)).norm
  have hgm (n : ℕ) : Measurable (g n) := ((hf (n + 1)).sub (hf n)).norm
  have hVi (n : ℕ) : Integrable (V n) μ :=
    integrable_finite_real_sum (Finset.range n) g hgi
  have hVm (n : ℕ) : Measurable (V n) :=
    measurable_finite_real_sum (Finset.range n) g hgm
  have hVn (n : ℕ) (x : X) : 0 ≤ V n x :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hH (n : ℕ) : Measurable (H n) := (hVm n).ennreal_ofReal
  have hmono : Monotone H := by
    apply monotone_nat_of_le_succ
    intro n x
    apply ENNReal.ofReal_le_ofReal
    change V n x ≤ V (n + 1) x
    unfold V
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, ∫ x, g k x ∂μ) ≤ e 0 - e n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h : (∫ x, g n x ∂μ) ≤ e n - e (n + 1) := hd n
      linarith only [ih, h]
  have hbound (n : ℕ) : (∫⁻ x, H n x ∂μ) ≤ ENNReal.ofReal (e 0) := by
    have hfin : (∫⁻ x, H n x ∂μ) < ⊤ := by
      have hh : (∫⁻ x, ‖V n x‖ₑ ∂μ) < ⊤ := (hVi n).hasFiniteIntegral
      have hnorm (x : X) : ‖V n x‖ₑ = H n x := by
        change ‖V n x‖ₑ = ENNReal.ofReal (V n x)
        rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (hVn n x)]
      simp only [hnorm] at hh
      exact hh
    have hreal : (∫ x, V n x ∂μ) = (∫⁻ x, H n x ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hVn n))
        (hVi n).aestronglyMeasurable
    rw [← ENNReal.ofReal_toReal hfin.ne, ← hreal]
    apply ENNReal.ofReal_le_ofReal
    unfold V
    rw [integral_finite_real_sum (Finset.range n) g hgi]
    exact le_trans (hsum n) (sub_le_self _ (he n))
  have hfin : (∫⁻ x, (⨆ n, H n x) ∂μ) < ⊤ := by
    rw [lintegral_iSup hH hmono]
    exact lt_of_le_of_lt (iSup_le hbound) ENNReal.ofReal_lt_top
  have hmeas : Measurable (fun x => ⨆ n, H n x) := by
    apply measurable_of_Ioi
    intro r
    change MeasurableSet {x | r < ⨆ n, H n x}
    simp only [lt_iSup_iff]
    exact measurable_countable_some (fun x n => r < H n x)
      (fun n => measurableSet_lt measurable_const (hH n))
  apply (ae_lt_top hmeas hfin.ne).mono
  intro x hx
  apply bounded_variation_real_limit (fun n => f n x) (fun n => (hb n x).2)
    (b := (⨆ n, H n x).toReal)
  intro n
  have hle : H n x ≤ ⨆ k, H k x := le_iSup (fun k => H k x) n
  have hh := ENNReal.toReal_mono hx.ne hle
  change (ENNReal.ofReal (V n x)).toReal ≤ _ at hh
  rw [ENNReal.toReal_ofReal (hVn n x)] at hh
  exact hh

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! Near-minimization in nested approximate feasibility sets. An energy
infimum is used only through real lower bounds, so no topology or
completeness of the policy space is required. -/

theorem nested_energy_sequence {Y : Type*} (K : ℝ → Y → Prop)
    (E : Y → ℝ) (mid : Y → Y → Y)
    (hne : ∀ r : ℝ, 0 < r → ∃ y, K r y)
    (hmono : ∀ r s : ℝ, r ≤ s → ∀ y, K r y → K s y)
    (hmix : ∀ r x y, K r x → K r y → K r (mid x y))
    (hn : ∀ y, 0 ≤ E y) {C : ℝ} (hb : ∀ y, E y ≤ C)
    (e d : ℕ → ℝ) (he : ∀ n, 0 < e n) (hd : ∀ n, 0 < d n) :
    ∃ P : ℕ → Y, (∀ n, K (e n) (P n)) ∧
      ∀ n, 2 * E (P n) + 2 * E (P (n + 1)) -
        4 * E (mid (P n) (P (n + 1))) ≤ d n * d n := by
  let S : Set ℝ := {b | ∃ r : ℝ, 0 < r ∧ ∀ y, K r y → b ≤ E y}
  let A := sSup S
  let err := fun n => d n * d n / 8
  have herr (n : ℕ) : 0 < err n := div_pos (mul_pos (hd n) (hd n)) (by linarith)
  have hS : S.Nonempty := ⟨0, 1, zero_lt_one, fun y _ => hn y⟩
  have hbd : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro b ⟨r, hr, hl⟩
    obtain ⟨y, hy⟩ := hne r hr
    exact le_trans (hl y hy) (hb y)
  have hlower (n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ y, K r y → A - err n ≤ E y := by
    by_contra hno
    have hle : A ≤ A - err n := by
      apply csSup_le hS
      rintro b ⟨r, hr, hl⟩
      apply le_of_not_gt
      intro hgt
      exact hno ⟨r, hr, fun y hy => le_trans hgt.le (hl y hy)⟩
    linarith only [hle, herr n]
  let r := fun n => Classical.choose (hlower n)
  have hr (n : ℕ) : 0 < r n ∧ ∀ y, K (r n) y → A - err n ≤ E y :=
    Classical.choose_spec (hlower n)
  have hupper (u s : ℝ) (hu : 0 < u) (hs : 0 < s) :
      ∃ y, K u y ∧ E y ≤ A + s := by
    by_contra hno
    have hmem : A + s ∈ S := by
      refine ⟨u, hu, ?_⟩
      intro y hy
      exact le_of_not_gt (fun h => hno ⟨y, hy, h.le⟩)
    have hle : A + s ≤ A := le_csSup hbd hmem
    linarith only [hle, hs]
  have hchoose (n : ℕ) : ∃ y, K (e n) y ∧ K (r n) y ∧ K (r (n - 1)) y ∧
      E y ≤ A + err n ∧ E y ≤ A + err (n - 1) := by
    let u := min (e n) (min (r n) (r (n - 1)))
    have hu : 0 < u := lt_min (he n) (lt_min (hr n).1 (hr (n - 1)).1)
    obtain ⟨y, hy, hE⟩ := hupper u (min (err n) (err (n - 1))) hu
      (lt_min (herr n) (herr (n - 1)))
    have h₁ : u ≤ e n := min_le_left _ _
    have h₂ : u ≤ r n := le_trans (min_le_right _ _) (min_le_left _ _)
    have h₃ : u ≤ r (n - 1) := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨y, hmono _ _ h₁ y hy, hmono _ _ h₂ y hy, hmono _ _ h₃ y hy,
      le_trans hE (add_le_add le_rfl (min_le_left _ _)),
      le_trans hE (add_le_add le_rfl (min_le_right _ _))⟩
  let P := fun n => Classical.choose (hchoose n)
  have hP (n : ℕ) : K (e n) (P n) ∧ K (r n) (P n) ∧ K (r (n - 1)) (P n) ∧
      E (P n) ≤ A + err n ∧ E (P n) ≤ A + err (n - 1) :=
    Classical.choose_spec (hchoose n)
  refine ⟨P, fun n => (hP n).1, ?_⟩
  intro n
  have hnext : K (r n) (P (n + 1)) := by
    simpa only [Nat.add_sub_cancel] using (hP (n + 1)).2.2.1
  have hEnext : E (P (n + 1)) ≤ A + err n := by
    simpa only [Nat.add_sub_cancel] using (hP (n + 1)).2.2.2.2
  have hmid := (hr n).2 _ (hmix (r n) _ _ (hP n).2.1 hnext)
  have hid : 8 * err n = d n * d n := by unfold err; ring
  linarith only [(hP n).2.2.2.1, hEnext, hmid, hid]

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! The energy counts squares of unconditional ranks at the realized
seller reports. Clamping at zero keeps the energy bounded on the whole
profile space, including profiles outside the support. -/

variable {B S : Type*} [DecidableEq B] [DecidableEq S]
variable {F : Family B S} {p : Allocation B S → ℕ}
variable {D : B → BuyerPrior} {C : S → SellerPrior}

def RankPolicy.observedRank (π : RankPolicy F p D) (i : B) (j : S)
    (x : Profile B S) : ℝ := π.rank x.1 x.2 i j (max (x.2 j) 0)

theorem RankPolicy.observedRank_mem (π : RankPolicy F p D) (i : B) (j : S)
    (x : Profile B S) : π.observedRank i j x ∈ Set.Icc (0 : ℝ) 1 :=
  π.rank_mem x.1 x.2 i j (le_max_right _ _)

theorem RankPolicy.observedRank_measurable (π : RankPolicy F p D) (i : B) (j : S) :
    Measurable (π.observedRank i j) := by
  have hv : MeasurableCoords (fun x : Profile B S => x.1) := profile_buyers_measurable
  have hc : MeasurableCoords (fun x : Profile B S => x.2) := profile_sellers_measurable
  exact π.rank_measurable hv hc i j ((hc j).max measurable_const)

theorem RankPolicy.observedRank_integrable (π : RankPolicy F p D)
    (L : MarketLaw D C) (i : B) (j : S) : Integrable (π.observedRank i j) L.joint :=
  (unit_interval_integral (μ := L.joint) (π.observedRank_measurable i j)
    (fun x => π.observedRank_mem i j x)).1

def RankPolicy.midpoint (π σ : RankPolicy F p D) : RankPolicy F p D :=
  π.blend σ (d := 1 / 2) (by linarith) (by linarith)

theorem RankPolicy.midpoint_observed (π σ : RankPolicy F p D)
    (i : B) (j : S) (x : Profile B S) :
    (π.midpoint σ).observedRank i j x =
      (1 - 1 / 2) * π.observedRank i j x + (1 / 2) * σ.observedRank i j x := rfl

variable [Fintype B] [Fintype S]

def RankPolicy.squares (π : RankPolicy F p D) (x : Profile B S) : ℝ :=
  ∑ i : B, ∑ j : S, π.observedRank i j x * π.observedRank i j x

def RankPolicy.energy (π : RankPolicy F p D) (L : MarketLaw D C) : ℝ :=
  ∫ x, π.squares x ∂L.joint

theorem RankPolicy.square_mem (π : RankPolicy F p D) (i : B) (j : S)
    (x : Profile B S) :
    0 ≤ π.observedRank i j x * π.observedRank i j x ∧
      π.observedRank i j x * π.observedRank i j x ≤ 1 := by
  have h := π.observedRank_mem i j x
  exact ⟨mul_self_nonneg _, le_trans (mul_le_of_le_one_right h.1 h.2) h.2⟩

theorem RankPolicy.squares_integrable (π : RankPolicy F p D) (L : MarketLaw D C) :
    Integrable π.squares L.joint := by
  let f := fun i j (x : Profile B S) => π.observedRank i j x * π.observedRank i j x
  have hi (i : B) (j : S) : Integrable (f i j) L.joint := by
    have hm := π.observedRank_measurable i j
    exact (unit_interval_integral (μ := L.joint) (hm.mul hm) (π.square_mem i j)).1
  exact (integral_double_finite f hi).1

theorem RankPolicy.energy_bounds (π : RankPolicy F p D) (L : MarketLaw D C) :
    0 ≤ π.energy L ∧ π.energy L ≤ ∑ _i : B, ∑ _j : S, (1 : ℝ) := by
  let b := ∑ _i : B, ∑ _j : S, (1 : ℝ)
  have hn (x : Profile B S) : 0 ≤ π.squares x :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => (π.square_mem i j x).1))
  have hb (x : Profile B S) : π.squares x ≤ b :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (π.square_mem i j x).2))
  have hle := integral_mono (π.squares_integrable L) (integrable_const b) hb
  refine ⟨integral_nonneg hn, ?_⟩
  simpa [integral_const, Measure.real, RankPolicy.energy, b] using hle

/-- The parallelogram identity on the finite set of edges controls each
individual rank difference by the common midpoint energy gap. -/
theorem RankPolicy.midpoint_difference (π σ : RankPolicy F p D)
    (i : B) (j : S) (x : Profile B S) (d : ℝ) :
    2 * d * ‖σ.observedRank i j x - π.observedRank i j x‖ ≤
      2 * π.squares x + 2 * σ.squares x - 4 * (π.midpoint σ).squares x + d * d := by
  let s := fun k l => σ.observedRank k l x - π.observedRank k l x
  have hpart : s i j * s i j ≤ ∑ k : B, ∑ l : S, s k l * s k l := by
    have h₁ : s i j * s i j ≤ ∑ l : S, s i l * s i l :=
      Finset.single_le_sum (f := fun l => s i l * s i l)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
    have h₂ : (∑ l : S, s i l * s i l) ≤ ∑ k : B, ∑ l : S, s k l * s k l :=
      Finset.single_le_sum (f := fun k => ∑ l : S, s k l * s k l)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)) (Finset.mem_univ i)
    exact le_trans h₁ h₂
  have hid : (∑ k : B, ∑ l : S, s k l * s k l) =
      2 * π.squares x + 2 * σ.squares x - 4 * (π.midpoint σ).squares x := by
    unfold RankPolicy.squares
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [RankPolicy.midpoint_observed]
    unfold s
    ring
  rw [← hid]
  change 2 * d * ‖s i j‖ ≤ _
  rw [Real.norm_eq_abs]
  rcases le_total 0 (s i j) with h | h
  · rw [abs_of_nonneg h]
    linarith only [hpart, mul_self_nonneg (s i j - d)]
  · rw [abs_of_nonpos h]
    linarith only [hpart, mul_self_nonneg (s i j + d)]

theorem RankPolicy.expected_difference (π σ : RankPolicy F p D)
    (L : MarketLaw D C) (i : B) (j : S) {d : ℝ} (hd : 0 < d)
    (hgap : 2 * π.energy L + 2 * σ.energy L - 4 * (π.midpoint σ).energy L ≤ d * d) :
    (∫ x, ‖σ.observedRank i j x - π.observedRank i j x‖ ∂L.joint) ≤ d := by
  have hvar := ((σ.observedRank_integrable L i j).sub
    (π.observedRank_integrable L i j)).norm
  have hπ := (π.squares_integrable L).const_mul 2
  have hσ := (σ.squares_integrable L).const_mul 2
  have hτ := ((π.midpoint σ).squares_integrable L).const_mul 4
  have hi : Integrable (fun x => 2 * π.squares x + 2 * σ.squares x -
      4 * (π.midpoint σ).squares x) L.joint := (hπ.add hσ).sub hτ
  have hle : (∫ x, 2 * d * ‖σ.observedRank i j x - π.observedRank i j x‖ ∂L.joint) ≤
      ∫ x, 2 * π.squares x + 2 * σ.squares x - 4 * (π.midpoint σ).squares x +
        d * d ∂L.joint := by
    exact integral_mono (hvar.const_mul (2 * d)) (hi.add (integrable_const (d * d)))
      (fun x => π.midpoint_difference σ i j x d)
  have hconst : (∫ _x : Profile B S, d * d ∂L.joint) = d * d := by
    simp [integral_const, Measure.real]
  have hπσ : Integrable (fun x => 2 * π.squares x + 2 * σ.squares x) L.joint :=
    hπ.add hσ
  rw [integral_add hi (integrable_const (d * d)), hconst,
    integral_sub hπσ hτ, integral_add hπ hσ] at hle
  simp only [integral_const_mul] at hle
  unfold RankPolicy.energy at hgap
  apply le_of_mul_le_mul_left _ (show 0 < 2 * d by linarith only [hd])
  linear_combination hle + hgap

theorem RankPolicy.converges_of_midpoint_gaps (P : ℕ → RankPolicy F p D)
    (L : MarketLaw D C) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hd : ∀ n, 0 < e n - e (n + 1))
    (hgap : ∀ n, 2 * (P n).energy L + 2 * (P (n + 1)).energy L -
      4 * ((P n).midpoint (P (n + 1))).energy L ≤
        (e n - e (n + 1)) * (e n - e (n + 1))) :
    RankPolicy.ConvergesOnReports P L := by
  have hconv (i : B) (j : S) : ∀ᵐ x ∂L.joint, ∃ a : ℝ,
      Tendsto (fun n => (P n).observedRank i j x) atTop (𝓝 a) := by
    exact ae_limit_of_expected_variation (μ := L.joint)
      (fun n => (P n).observedRank i j)
      (fun n => (P n).observedRank_measurable i j)
      (fun n x => (P n).observedRank_mem i j x) e he
      (fun n => (P n).expected_difference (P (n + 1)) L i j (hd n) (hgap n))
  have hall : ∀ᵐ x ∂L.joint, ∀ i j, ∃ a : ℝ,
      Tendsto (fun n => (P n).observedRank i j x) atTop (𝓝 a) :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hconv i))
  have hc : ∀ᵐ x ∂L.joint, ∀ j, 0 ≤ x.2 j :=
    ae_all_iff.mpr (fun j => (L.seller_values j).nonneg)
  apply (hc.and hall).mono
  intro x hx i j
  have h := hx.2 i j
  simp only [RankPolicy.observedRank, max_eq_left (hx.1 j)] at h
  exact h

/-- Closedness at the desired pair of expected outcomes. Simultaneous
approximation in both coordinates suffices. -/
theorem RankPolicy.attains_of_approximation (L : MarketLaw D C)
    (F : Family B S) (p : Allocation B S → ℕ) (hp : Function.Injective p)
    (A : ℝ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ π : RankPolicy F p D,
      -ε ≤ L.expectedNet π.direct ∧ A - ε ≤ L.expectedWelfare π.direct) :
    ∃ π : RankPolicy F p D, 0 ≤ L.expectedNet π.direct ∧
      A ≤ L.expectedWelfare π.direct := by
  let K := fun r (π : RankPolicy F p D) =>
    -r ≤ L.expectedNet π.direct ∧ A - r ≤ L.expectedWelfare π.direct
  let E := fun π : RankPolicy F p D => π.energy L
  let e := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let d := fun n : ℕ => e n - e (n + 1)
  have he (n : ℕ) : 0 < e n := one_div_pos.mpr
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  have hd (n : ℕ) : 0 < d n := by
    apply sub_pos.mpr
    unfold e
    rw [Nat.cast_succ]
    exact div_lt_div_of_pos_left zero_lt_one
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
      (lt_add_of_pos_right _ zero_lt_one)
  have hmono (r s : ℝ) (hrs : r ≤ s) (π : RankPolicy F p D) (hπ : K r π) :
      K s π := by
    exact ⟨le_trans (neg_le_neg hrs) hπ.1, le_trans (sub_le_sub_left hrs A) hπ.2⟩
  have hmix (r : ℝ) (π σ : RankPolicy F p D) (hπ : K r π) (hσ : K r σ) :
      K r (π.midpoint σ) := by
    have hb := π.blend_means σ L hp (d := 1 / 2) (by linarith) (by linarith)
    change (1 - 1 / 2) * L.expectedWelfare π.direct +
        (1 / 2) * L.expectedWelfare σ.direct ≤ L.expectedWelfare (π.midpoint σ).direct ∧
      (1 - 1 / 2) * L.expectedNet π.direct + (1 / 2) * L.expectedNet σ.direct ≤
        L.expectedNet (π.midpoint σ).direct at hb
    constructor
    · linarith only [hπ.1, hσ.1, hb.2]
    · linarith only [hπ.2, hσ.2, hb.1]
  obtain ⟨P, hP, hgap⟩ := nested_energy_sequence K E RankPolicy.midpoint
    happrox hmono hmix (fun π => (π.energy_bounds L).1)
    (fun π => (π.energy_bounds L).2) e d he hd
  have hconv := RankPolicy.converges_of_midpoint_gaps P L e
    (fun n => (he n).le) hd hgap
  have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨RankPolicy.lowerLimit P, RankPolicy.limit_attains P L hp hconv
    (A := A) hlim (fun n => (hP n).1) (fun n => (hP n).2)⟩

/-- Exact implementation of the common sharp welfare guarantee in every
finite downward-closed matching market. The independent random seed is a
single uniform draw. The critical transfers satisfy the budget constraint
in expectation, and incentives and IR hold for every seed. -/
theorem sharpBilateral_attained_market (L : MarketLaw D C)
    (F : Family B S) (p : Allocation B S → ℕ) :
    ∃ M : ℝ → Direct B S, BoundedTruthful F M ∧ BayesianIR L F tieSeed M ∧
      0 ≤ L.randomNet tieSeed M ∧
      sharpBilateral * L.firstBest F p ≤ L.randomWelfare tieSeed M := by
  obtain ⟨q, hq⟩ := matching_priority_exists B S
  rw [L.firstBest_priority_eq F p q]
  have hb := sharpBilateral_bounds
  have ha : 0 ≤ sharpBilateral := by linarith only [hb.1]
  have ha₁ : sharpBilateral ≤ 1 := by linarith only [hb.2]
  have happ (ε : ℝ) (hε : 0 < ε) : ∃ π : RankPolicy F q D,
      -ε ≤ L.expectedNet π.direct ∧
      sharpBilateral * L.firstBest F q - ε ≤ L.expectedWelfare π.direct := by
    exact approximate_rank_policy L F q hq ha ha₁ hε
      (fun _ ht ht₁ => sharpBilateral_grid.tests ht.le ht₁.le)
  obtain ⟨π, hn, hw⟩ := RankPolicy.attains_of_approximation L F q hq
    (sharpBilateral * L.firstBest F q) happ
  have hπ := π.bounded_truthful hq
  exact ⟨π.direct, hπ, hπ.bayesian L tieSeed, hn, hw⟩

end

end FE142

end



@[expose] public section

set_option Elab.async false
set_option linter.all false

namespace FE142

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

/-! Exact profilewise balance by replacement with interim transfers.
The own-report expectation averages all other reports and the seed.
The integrability argument below also covers individual off-support reports. -/

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {μ : Measure X} {η : Measure Z} {ν : Measure ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]

def interimMean (μ : Measure X) (η : Measure Z) (T : X → ℝ → X)
    (f : X × Z → ℝ) (r : ℝ) : ℝ :=
  ∫ w, f (T w.1 r, w.2) ∂(μ.prod η)

/-- An own-report transfer obtained by averaging a nonnegative measurable
transfer is measurable and has the original ex ante mean. -/
theorem StableDraw.own_transfer {T : X → ℝ → X} (hs : StableDraw μ ν T)
    (hT : Measurable (fun w : X × ℝ => T w.1 w.2))
    {g : X → ℝ} (hg : Measurable g) (hread : ∀ x r, g (T x r) = r)
    {f : X × Z → ℝ} (hf : Measurable f) (hi : Integrable f (μ.prod η))
    (hn : ∀ w, 0 ≤ f w) :
    Measurable (fun w : X × Z => interimMean μ η T f (g w.1)) ∧
    Integrable (fun w : X × Z => interimMean μ η T f (g w.1)) (μ.prod η) ∧
    (∫ w, f w ∂(μ.prod η)) = ∫ w, interimMean μ η T f (g w.1) ∂(μ.prod η) := by
  let k : ℝ × (X × Z) → ℝ := fun w => f (T w.2.1 w.1, w.2.2)
  have hk : Measurable k := hf.comp
    ((hT.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
      (measurable_snd.comp measurable_snd))
  let F := fun r : ℝ => ∫⁻ w, ENNReal.ofReal (k (r, w)) ∂(μ.prod η)
  have hF : Measurable F := hk.ennreal_ofReal.lintegral_prod_right'
  have hmean : interimMean μ η T f = fun r => (F r).toReal := by
    funext r
    have hm : Measurable (fun w : X × Z => k (r, w)) :=
      hk.comp (measurable_const.prodMk measurable_id)
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun w : X × Z => hn (T w.1 r, w.2)))
      hm.aestronglyMeasurable
  have hg' : Measurable (fun w : X × Z => g w.1) := hg.comp measurable_fst
  have hmeas : Measurable (interimMean μ η T f) := by
    rw [hmean]
    exact hF.ennreal_toReal
  refine ⟨hmeas.comp hg', ?_⟩
  let l : (X × Z) × (X × Z) → ℝ := fun w => k (g w.1.1, w.2)
  have hl : Measurable l := hk.comp ((hg'.comp measurable_fst).prodMk measurable_snd)
  refine real_nonneg_sections (ρ := μ.prod η) (ν := μ.prod η)
    (F := f) (f := l) hi hn hl (fun w => hn (T w.2.1 (g w.1.1), w.2.2)) ?_
  rw [hs.interim_lintegral (η := η) hT hf.ennreal_ofReal]
  change (∫⁻ r, F r ∂ν) = ∫⁻ w, F (g w.1) ∂(μ.prod η)
  have hcomp : Measurable (fun w : X × Z => F (g w.1)) := hF.comp hg'
  rw [← hs.marginal hg hread, lintegral_map hF hg, lintegral_prod _ hcomp.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

/-- Centering a report-dependent transfer leaves the comparison of all
reports unchanged. A common rebate with nonnegative expectation preserves IR. -/
theorem InterimChoice.recenter {f g pay : ℝ → X → ℝ} {z : X → ℝ} {x s : ℝ}
    (h : InterimChoice μ f x) (hx : 0 ≤ x)
    (hp : ∀ r, 0 ≤ r → Integrable (pay r) μ)
    (hz : Integrable z μ) (hpos : 0 ≤ ∫ w, z w ∂μ)
    (he : ∀ r w, g r w = f r w + s * (pay r w - (∫ y, pay r y ∂μ)) + z w) :
    InterimChoice μ g x := by
  have hav (r : ℝ) (hr : 0 ≤ r) : Integrable (g r) μ ∧
      (∫ w, g r w ∂μ) = (∫ w, f r w ∂μ) + ∫ w, z w ∂μ := by
    let a := ∫ y, pay r y ∂μ
    have hf := (h.2.2 r hr).1
    have hpr := hp r hr
    have hc : Integrable (fun w => s * (pay r w - a)) μ :=
      (hpr.sub (integrable_const a)).const_mul s
    have hi : Integrable (fun w => f r w + s * (pay r w - a)) μ := hf.add hc
    have hid : g r = fun w => f r w + s * (pay r w - a) + z w := funext (he r)
    rw [hid]
    refine ⟨hi.add hz, ?_⟩
    rw [integral_add hi hz, integral_add hf hc, integral_const_mul,
      integral_sub hpr (integrable_const a)]
    simp [integral_const, Measure.real, a]
  have ht := hav x hx
  refine ⟨ht.1, ?_, ?_⟩
  · rw [ht.2]
    exact add_nonneg h.2.1 hpos
  · intro r hr
    have hd := hav r hr
    refine ⟨hd.1, ?_⟩
    rw [hd.2, ht.2]
    exact add_le_add (h.2.2 r hr).2 le_rfl

theorem gated_rebate (P : Prop) [Decidable P] {z : X → ℝ}
    (hm : Measurable z) (hi : Integrable z μ) (hn : 0 ≤ ∫ w, z w ∂μ) :
    Measurable (fun w => if P then z w else 0) ∧
    Integrable (fun w => if P then z w else 0) μ ∧
    0 ≤ ∫ w, (if P then z w else 0) ∂μ := by
  by_cases h : P
  · simp only [if_pos h]
    exact ⟨hm, hi, hn⟩
  · simp only [if_neg h]
    exact ⟨measurable_const, integrable_const _, by simp⟩

theorem transfer_totals {I : Type*} [Fintype I] (f g : I → X → ℝ)
    (hi : ∀ i, Integrable (f i) μ)
    (he : ∀ i, Measurable (g i) ∧ Integrable (g i) μ ∧
      (∫ x, f i x ∂μ) = ∫ x, g i x ∂μ) :
    Measurable (fun x => ∑ i : I, g i x) ∧
    Integrable (fun x => ∑ i : I, g i x) μ ∧
    (∫ x, ∑ i : I, f i x ∂μ) = ∫ x, ∑ i : I, g i x ∂μ := by
  have hg (i : I) := (he i).2.1
  refine ⟨measurable_finite_real_sum Finset.univ g (fun i => (he i).1),
    integrable_finite_real_sum Finset.univ g hg, ?_⟩
  rw [integral_finite_real_sum Finset.univ f hi,
    integral_finite_real_sum Finset.univ g hg]
  exact Finset.sum_congr rfl (fun i _ => (he i).2.2)

end

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal

variable {B S Z : Type*} [DecidableEq B] [DecidableEq S]
  [Fintype B] [Fintype S] [MeasurableSpace Z]
variable {D : B → BuyerPrior} {C : S → SellerPrior} {F : Family B S}
variable {M : Z → Direct B S}

def MarketLaw.ownCharge (L : MarketLaw D C) (ρ : Measure Z)
    (M : Z → Direct B S) (i : B) (r : ℝ) : ℝ :=
  interimMean L.joint ρ (redrawBuyer i)
    (fun w => (M w.2).charge w.1.1 w.1.2 i) r

def MarketLaw.ownReceipt (L : MarketLaw D C) (ρ : Measure Z)
    (M : Z → Direct B S) (j : S) (r : ℝ) : ℝ :=
  interimMean L.joint ρ (redrawSeller j)
    (fun w => (M w.2).receipt w.1.1 w.1.2 j) r

def MarketLaw.sumCharges (L : MarketLaw D C) (ρ : Measure Z)
    (M : Z → Direct B S) (v : B → ℝ) : ℝ :=
  ∑ i : B, L.ownCharge ρ M i (v i)

def MarketLaw.sumReceipts (L : MarketLaw D C) (ρ : Measure Z)
    (M : Z → Direct B S) (c : S → ℝ) : ℝ :=
  ∑ j : S, L.ownReceipt ρ M j (c j)

def MarketLaw.meanReceipts (L : MarketLaw D C) (ρ : Measure Z)
    (M : Z → Direct B S) : ℝ :=
  ∫ w, L.sumReceipts ρ M w.1.2 ∂(L.joint.prod ρ)

/-- One buyer receives a mean-zero adjustment depending only on sellers.
One seller receives an adjustment depending only on buyers, whose mean is
the original expected surplus. Both adjustments are independent of the
recipient's own report. -/
def MarketLaw.balancedTransfers (L : MarketLaw D C) (ρ : Measure Z)
    (M : Z → Direct B S) (i₀ : B) (j₀ : S) (u : Z) : Direct B S where
  allocation := (M u).allocation
  charge := fun v c i => L.ownCharge ρ M i (v i) -
    (if i = i₀ then L.meanReceipts ρ M - L.sumReceipts ρ M c else 0)
  receipt := fun v c j => L.ownReceipt ρ M j (c j) +
    (if j = j₀ then L.sumCharges ρ M v - L.meanReceipts ρ M else 0)

def ExactlyBalanced (M : Z → Direct B S) : Prop :=
  ∀ u v c, (M u).netReceipts v c = 0

theorem ExactlyBalanced.expected (h : ExactlyBalanced M)
    (L : MarketLaw D C) (ρ : Measure Z) : L.randomNet ρ M = 0 := by
  unfold ExactlyBalanced at h
  simp [MarketLaw.randomNet, realizedNet, h]

theorem MarketLaw.balancedTransfers_exact (L : MarketLaw D C) (ρ : Measure Z)
    (M : Z → Direct B S) (i₀ : B) (j₀ : S) :
    ExactlyBalanced (L.balancedTransfers ρ M i₀ j₀) := by
  intro u v c
  simp [Direct.netReceipts, MarketLaw.balancedTransfers, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, MarketLaw.sumCharges, MarketLaw.sumReceipts] <;> ring

theorem MarketLaw.balancedTransfers_welfare (L : MarketLaw D C) (ρ : Measure Z)
    (M : Z → Direct B S) (i₀ : B) (j₀ : S) :
    L.randomWelfare ρ (L.balancedTransfers ρ M i₀ j₀) = L.randomWelfare ρ M := rfl

theorem BoundedTruthful.ownCharge_spec (h : BoundedTruthful F M)
    (L : MarketLaw D C) (ρ : Measure Z) [IsProbabilityMeasure ρ] (i : B) :
    Measurable (fun w : Profile B S × Z => L.ownCharge ρ M i (w.1.1 i)) ∧
    Integrable (fun w => L.ownCharge ρ M i (w.1.1 i)) (L.joint.prod ρ) ∧
    (∫ w, (M w.2).charge w.1.1 w.1.2 i ∂(L.joint.prod ρ)) =
      ∫ w, L.ownCharge ρ M i (w.1.1 i) ∂(L.joint.prod ρ) := by
  exact (L.buyer i).own_transfer (η := ρ) (redrawBuyer_measurable i)
    (g := fun x => x.1 i) (profile_buyers_measurable i)
    (fun x r => by simp [redrawBuyer])
    (f := fun w => (M w.2).charge w.1.1 w.1.2 i)
    (h.charge i) ((h.bayesian L ρ).charge i).2
    (fun w => (h.charge_bound w.2 w.1.1 w.1.2 i).1)

theorem BoundedTruthful.ownReceipt_spec (h : BoundedTruthful F M)
    (L : MarketLaw D C) (ρ : Measure Z) [IsProbabilityMeasure ρ] (j : S) :
    Measurable (fun w : Profile B S × Z => L.ownReceipt ρ M j (w.1.2 j)) ∧
    Integrable (fun w => L.ownReceipt ρ M j (w.1.2 j)) (L.joint.prod ρ) ∧
    (∫ w, (M w.2).receipt w.1.1 w.1.2 j ∂(L.joint.prod ρ)) =
      ∫ w, L.ownReceipt ρ M j (w.1.2 j) ∂(L.joint.prod ρ) := by
  exact (L.seller j).own_transfer (η := ρ) (redrawSeller_measurable j)
    (g := fun x => x.2 j) (profile_sellers_measurable j)
    (fun x r => by simp [redrawSeller])
    (f := fun w => (M w.2).receipt w.1.1 w.1.2 j)
    (h.receipt j) ((h.bayesian L ρ).receipt j).2
    (fun w => (h.receipt_bound w.2 w.1.1 w.1.2 j).1)

set_option maxHeartbeats 1200000 in
/-- The exact-balance conversion applies to the bounded truthful witnesses.
It preserves all allocation decisions and every interim deviation comparison. -/
theorem BoundedTruthful.balanced_bayesian (h : BoundedTruthful F M)
    (L : MarketLaw D C) (ρ : Measure Z) [IsProbabilityMeasure ρ]
    (i₀ : B) (j₀ : S) (hn : 0 ≤ L.randomNet ρ M) :
    BayesianIR L F ρ (L.balancedTransfers ρ M i₀ j₀) := by
  let τ := L.joint.prod ρ
  let b := fun w : Profile B S × Z => L.sumCharges ρ M w.1.1
  let s := fun w : Profile B S × Z => L.sumReceipts ρ M w.1.2
  let A := L.meanReceipts ρ M
  have hB := h.bayesian L ρ
  have hb := transfer_totals (μ := τ)
    (fun i w => (M w.2).charge w.1.1 w.1.2 i)
    (fun i w => L.ownCharge ρ M i (w.1.1 i))
    (fun i => (hB.charge i).2) (h.ownCharge_spec L ρ)
  have hs := transfer_totals (μ := τ)
    (fun j w => (M w.2).receipt w.1.1 w.1.2 j)
    (fun j w => L.ownReceipt ρ M j (w.1.2 j))
    (fun j => (hB.receipt j).2) (h.ownReceipt_spec L ρ)
  have hbi : Integrable b τ := hb.2.1
  have hsi : Integrable s τ := hs.2.1
  have hbm : Measurable b := hb.1
  have hsm : Measurable s := hs.1
  have hconst : (∫ _w : Profile B S × Z, A ∂τ) = A := by
    simp [integral_const, Measure.real, τ]
  have hzero : 0 ≤ ∫ w, A - s w ∂τ := by
    rw [integral_sub (integrable_const A) hsi, hconst]
    exact sub_nonneg.mpr le_rfl
  have hsurplus : 0 ≤ ∫ w, b w - A ∂τ := by
    rw [integral_sub hbi (integrable_const A), hconst]
    have h₁ := integrable_finite_real_sum (ν := τ) Finset.univ
      (fun (i : B) (w : Profile B S × Z) => (M w.2).charge w.1.1 w.1.2 i)
      (fun i => (hB.charge i).2)
    have h₂ := integrable_finite_real_sum (ν := τ) Finset.univ
      (fun (j : S) (w : Profile B S × Z) => (M w.2).receipt w.1.1 w.1.2 j)
      (fun j => (hB.receipt j).2)
    change 0 ≤ ∫ w, (∑ i : B, (M w.2).charge w.1.1 w.1.2 i) -
      (∑ j : S, (M w.2).receipt w.1.1 w.1.2 j) ∂τ at hn
    rw [integral_sub h₁ h₂, hb.2.2, hs.2.2] at hn
    exact hn
  have hbr (i : B) := gated_rebate (μ := τ) (i = i₀)
    (z := fun w => A - s w) (measurable_const.sub hsm)
    ((integrable_const A).sub hsi) hzero
  have hsr (j : S) := gated_rebate (μ := τ) (j = j₀)
    (z := fun w => b w - A) (hbm.sub measurable_const)
    (hbi.sub (integrable_const A)) hsurplus
  have hv : MeasurableCoords (fun w : Profile B S × Z => w.1.1) :=
    lottery_buyer_coords
  have hc : MeasurableCoords (fun w : Profile B S × Z => w.1.2) :=
    lottery_seller_coords
  have hi := L.independent_buyers ρ
  refine ⟨hB.feasible, hB.edge, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi' := h.ownCharge_spec L ρ i
    exact ⟨hi'.1.sub (hbr i).1, hi'.2.1.sub (hbr i).2.1⟩
  · intro j
    have hj' := h.ownReceipt_spec L ρ j
    exact ⟨hj'.1.add (hsr j).1, hj'.2.1.add (hsr j).2.1⟩
  · intro i x hx
    refine InterimChoice.recenter (s := 1)
      (pay := fun r (w : Profile B S × Z) =>
        (M w.2).charge (Function.update w.1.1 i r) w.1.2 i)
      (z := fun w => if i = i₀ then A - s w else 0)
      (hB.buyer i x hx) hx.1 ?_ (hbr i).2.1 (hbr i).2.2 ?_
    · intro r _
      have hpay := h.payoffs_at (u := fun w : Profile B S × Z => w.2)
        measurable_snd (hv.changed i (r := fun _ => r) measurable_const) hc
        (hi.changed i r)
      exact hpay.1 i
    · intro r w
      have halg (v p m z : ℝ) : v - (m - z) = v - p + 1 * (p - m) + z := by ring
      simp only [buyerDeviation, Direct.buyerUtility, MarketLaw.balancedTransfers,
        Function.update_self, MarketLaw.ownCharge, interimMean, redrawBuyer, A, s]
      exact halg _ _ _ _
  · intro j x hx
    refine InterimChoice.recenter (s := -1)
      (pay := fun r (w : Profile B S × Z) =>
        (M w.2).receipt w.1.1 (Function.update w.1.2 j r) j)
      (z := fun w => if j = j₀ then b w - A else 0)
      (hB.seller j x hx) hx.1 ?_ (hsr j).2.1 (hsr j).2.2 ?_
    · intro r _
      have hpay := h.payoffs_at (u := fun w : Profile B S × Z => w.2)
        measurable_snd hv (hc.changed j (r := fun _ => r) measurable_const) hi
      exact hpay.2.1 j
    · intro r w
      have halg (v p m z : ℝ) : m + z - v = p - v + (-1) * (p - m) + z := by ring
      simp only [sellerDeviation, Direct.sellerUtility, MarketLaw.balancedTransfers,
        Function.update_self, MarketLaw.ownReceipt, interimMean, redrawSeller, A, b]
      exact halg _ _ _ _

/-- The common sharp factor is also achievable with balance at every
profile and seed under Bayesian incentives and interim IR. No agent needs
to be chosen as a rebate recipient in a market without profitable edges. -/
theorem sharpBilateral_exact_balance (L : MarketLaw D C) (F : Family B S)
    (p : Allocation B S → ℕ) :
    ∃ N : ℝ → Direct B S, BayesianIR L F tieSeed N ∧ ExactlyBalanced N ∧
      L.randomNet tieSeed N = 0 ∧
      sharpBilateral * L.firstBest F p ≤ L.randomWelfare tieSeed N := by
  by_cases h : L.ProfitableEdge F
  · obtain ⟨i, j, _⟩ := h
    obtain ⟨M, hm, _, hn, hw⟩ := sharpBilateral_attained_market L F p
    have he := L.balancedTransfers_exact tieSeed M i j
    exact ⟨L.balancedTransfers tieSeed M i j,
      hm.balanced_bayesian L tieSeed i j hn, he, he.expected L tieSeed, hw⟩
  · obtain ⟨q, hq⟩ := matching_priority_exists B S
    have he : ExactlyBalanced (emptyLottery (B := B) (S := S)) := by
      intro u v c
      simp [emptyLottery, Direct.netReceipts]
    obtain ⟨hw, hn⟩ := L.firstBest_without_profit hq h
    refine ⟨emptyLottery, (emptyLottery_bounded F).bayesian L tieSeed, he,
      he.expected L tieSeed, ?_⟩
    change sharpBilateral * L.firstBest F p ≤ L.expectedWelfare emptyLottery
    rw [L.firstBest_priority_eq F p q, hw]
    exact mul_le_of_le_one_left hn (by linarith only [sharpBilateral_bounds.2])

end

end FE142

end




@[expose] public section

set_option Elab.async false
set_option linter.all false

namespace FE142

noncomputable section

open MeasureTheory
open scoped Classical

/-! The unrestricted bilateral benchmark uses every admissible seller
law. The finite seller distributions used in the proof are a subclass. -/

def bilateralRatios : Set ℝ :=
  {r | ∃ (D : Unit → BuyerPrior) (C : Unit → SellerPrior) (L : MarketLaw D C),
    0 < L.firstBest bilateralFamily bilateralPriority ∧
    r = L.secondBest bilateralFamily / L.firstBest bilateralFamily bilateralPriority}

/-- A class of public feasibility restrictions. Each member has the
matching and downward-closure properties in the original primitive. -/
abbrev FamilyClass := ∀ B S : Type, Family B S → Prop

def allMatchingFamilies : FamilyClass := fun _ _ _ => True

def fullMatchingFamilies : FamilyClass := fun B S F =>
  ∀ m : Allocation B S, IsMatching m → m ∈ F.feasible

inductive ClassRatio (K : FamilyClass) : ℝ → Prop where
  | realize {B S : Type} [DecidableEq B] [DecidableEq S]
      [Fintype B] [Fintype S] {D : B → BuyerPrior} {C : S → SellerPrior}
      (L : MarketLaw D C) (F : Family B S) (p : Allocation B S → ℕ)
      (hK : K B S F) (hpos : 0 < L.firstBest F p) :
      ClassRatio K (L.secondBest F / L.firstBest F p)

def classRatios (K : FamilyClass) : Set ℝ := {r | ClassRatio K r}

theorem bilateralFamily_full : fullMatchingFamilies Unit Unit bilateralFamily := by
  intro m _
  rcases bilateral_allocation m with rfl | rfl <;> simp [bilateralFamily]

/-- The finite bilateral examples suffice to determine the infimum of
any set of ratios containing them and satisfying the common lower bound. -/
theorem economic_infimum_of_bounds (R : Set ℝ)
    (hsub : finiteSellerRatios ⊆ R)
    (hlower : ∀ r ∈ R, sharpBilateral ≤ r) :
    R.Nonempty ∧ BddBelow R ∧ sInf R = sharpBilateral := by
  obtain ⟨r, hr⟩ := finiteSellerRatios_nonempty
  have hne : R.Nonempty := ⟨r, hsub hr⟩
  have hbd : BddBelow R := ⟨sharpBilateral, fun x hx => hlower x hx⟩
  refine ⟨hne, hbd, le_antisymm ?_ (le_csInf hne hlower)⟩
  apply (grid_guarantee_iff _).mp
  apply (grid_guarantee_iff_lower_bound _).mpr
  intro x hx
  exact csInf_le hbd (hsub hx)

theorem bilateralRatios_spec :
    bilateralRatios.Nonempty ∧ BddBelow bilateralRatios ∧
      sInf bilateralRatios = sharpBilateral := by
  apply economic_infimum_of_bounds
  · intro r hr
    obtain ⟨D, C, L, _, hp, he⟩ := hr
    exact ⟨D, C, L, hp, he⟩
  · intro r hr
    obtain ⟨D, C, L, hp, rfl⟩ := hr
    exact (le_div_iff₀ hp).mpr
      (sharpBilateral_market L bilateralFamily bilateralPriority)

/-- This includes complete matching markets, arbitrary downward-closed
matching markets, and any intermediate class containing bilateral trade. -/
theorem classRatios_spec {K : FamilyClass} (hK : K Unit Unit bilateralFamily) :
    (classRatios K).Nonempty ∧ BddBelow (classRatios K) ∧
      sInf (classRatios K) = sharpBilateral := by
  apply economic_infimum_of_bounds
  · intro r hr
    obtain ⟨D, C, L, _, hp, rfl⟩ := hr
    exact ClassRatio.realize L bilateralFamily bilateralPriority hK hp
  · intro r hr
    change ClassRatio K r at hr
    cases hr with
    | realize L F p _ hp =>
      exact (le_div_iff₀ hp).mpr (sharpBilateral_market L F p)

theorem bilateralRatios_inf : sInf bilateralRatios = sharpBilateral :=
  bilateralRatios_spec.2.2

theorem matchingRatios_inf :
    sInf (classRatios allMatchingFamilies) = sInf bilateralRatios := by
  rw [bilateralRatios_inf]
  exact (classRatios_spec (K := allMatchingFamilies) trivial).2.2

theorem fullMatchingRatios_inf :
    sInf (classRatios fullMatchingFamilies) = sInf bilateralRatios := by
  rw [bilateralRatios_inf]
  exact (classRatios_spec (K := fullMatchingFamilies) bilateralFamily_full).2.2

/-- The guarantees can equivalently be obtained from the finite weighted
seller menu tests. This characterization has no mechanism-existence or
second-best hypothesis on its right-hand side. -/
theorem guarantee_iff_finite_tests {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    MatchingGuarantee a ↔ ∀ t : ℝ, 0 < t → t < 1 → BilateralTests t a := by
  constructor
  · intro h t ht ht₁
    exact h.bilateral.tests ht.le ht₁.le
  · intro h B S _ _ _ _ D C L F p
    obtain ⟨q, hq⟩ := matching_priority_exists B S
    rw [L.firstBest_priority_eq F p q]
    exact secondBest_of_bilateral_tests L F q hq ha ha₁ h

end

end FE142

open FE142
open scoped Classical

/-- The sharp second-best total-welfare fraction is unchanged by arbitrary
public downward-closed matching restrictions. The reference constant is
the infimum of actual bilateral Bayesian second-best ratios over all
allowed independent priors with positive first-best welfare.

The unnormalized assertion includes zero first-best welfare. The first
implementation has dominant strategies, ex post IR and expected budget
balance. The second has Bayesian incentives, interim IR and profilewise
exact balance. Every strictly larger factor already fails in an independent
bilateral market with finite seller support. -/
theorem resolution :
    (∀ a : ℝ, MatchingGuarantee a ↔ BilateralGuarantee a) ∧
    sInf (classRatios allMatchingFamilies) = sInf bilateralRatios ∧
    sInf (classRatios fullMatchingFamilies) = sInf bilateralRatios ∧
    0 < sInf bilateralRatios ∧ sInf bilateralRatios < 1 ∧
    IsGreatest {a | BilateralGuarantee a} (sInf bilateralRatios) ∧
    IsGreatest {a | MatchingGuarantee a} (sInf bilateralRatios) ∧
    (∀ (B S : Type*) [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S]
      (D : B → BuyerPrior) (C : S → SellerPrior) (L : MarketLaw D C)
      (F : Family B S) (p : Allocation B S → ℕ),
      sInf bilateralRatios * L.firstBest F p ≤ L.secondBest F ∧
      (∃ M : ℝ → Direct B S, BoundedTruthful F M ∧ BayesianIR L F tieSeed M ∧
        0 ≤ L.randomNet tieSeed M ∧
        sInf bilateralRatios * L.firstBest F p ≤ L.randomWelfare tieSeed M) ∧
      (∃ N : ℝ → Direct B S, BayesianIR L F tieSeed N ∧ ExactlyBalanced N ∧
        L.randomNet tieSeed N = 0 ∧
        sInf bilateralRatios * L.firstBest F p ≤ L.randomWelfare tieSeed N)) ∧
    (∀ a : ℝ, sInf bilateralRatios < a →
      ∃ (D : Unit → BuyerPrior) (C : Unit → SellerPrior) (L : MarketLaw D C),
        OnPositiveGrid (C ()) ∧ 0 < L.firstBest bilateralFamily bilateralPriority ∧
        L.secondBest bilateralFamily < a * L.firstBest bilateralFamily bilateralPriority) := by
  refine ⟨matching_iff_bilateral, matchingRatios_inf, fullMatchingRatios_inf, ?_⟩
  rw [bilateralRatios_inf]
  have hb := sharpBilateral_bounds
  refine ⟨by linarith only [hb.1], by linarith only [hb.2],
    common_greatest_guarantee.1, common_greatest_guarantee.2.1, ?_, ?_⟩
  · intro B S _ _ _ _ D C L F p
    exact ⟨sharpBilateral_market L F p, sharpBilateral_attained_market L F p,
      sharpBilateral_exact_balance L F p⟩
  · intro a ha
    exact sharpBilateral_counterexample ha

#print axioms resolution

end
