
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace InventoryRegret

noncomputable section

structure Bounds (P : Type) where
  lower : P → ℝ
  upper : P → ℝ
  nonneg : ∀ i, 0 ≤ lower i
  ordered : ∀ i, lower i ≤ upper i

def Admits {P : Type} (Q : ℝ → Prop) (price : P → ℝ)
    (B : Bounds P) (d : P → ℝ) : Prop :=
  (∀ i, Q (d i)) ∧
  (∀ i, B.lower i ≤ d i ∧ d i ≤ B.upper i) ∧
  (∀ i j, price i < price j → d j ≤ d i)

structure Market (P : Type) [Fintype P] [Nonempty P] (Q : ℝ → Prop) where
  price : P → ℝ
  positive : ∀ i, 0 < price i
  injective : Function.Injective price
  first : Bounds P
  second : Bounds P
  first_nonempty : ∃ d, Admits Q price first d
  second_nonempty : ∃ d, Admits Q price second d

variable {P : Type} [Fintype P] [Nonempty P] {Q : ℝ → Prop}

abbrev Stock (Q : ℝ → Prop) := {s : ℝ // 0 ≤ s ∧ Q s}

abbrev History (s : Stock Q) :=
  {z : ℝ // 0 ≤ z ∧ z ≤ s.val ∧ Q z}

-- The rule observes only the seller's own first-period sales.
abbrev Rule (P : Type) (s : Stock Q) := History s → P

-- Each period has its own independently admissible demand vector.
structure Play (M : Market P Q) where
  d₁ : P → ℝ
  d₂ : P → ℝ
  ok₁ : Admits Q M.price M.first d₁
  ok₂ : Admits Q M.price M.second d₂

variable {M : Market P Q}

def observation (s : Stock Q) (w : Play M) (a : P) : History s :=
  ⟨min s.val (w.d₁ a), by
    refine ⟨le_min s.property.1 ((M.first.nonneg a).trans (w.ok₁.2.1 a).1),
      min_le_left _ _, ?_⟩
    rcases le_total s.val (w.d₁ a) with h | h
    · rw [min_eq_left h]
      exact s.property.2
    · rw [min_eq_right h]
      exact w.ok₁.1 a⟩

-- Each price pair carries its own residual inventory into period two.
def revenue (s : Stock Q) (w : Play M) (i j : P) : ℝ :=
  let z := min s.val (w.d₁ i)
  M.price i * z + M.price j * min (s.val - z) (w.d₂ j)

def hindsight (s : Stock Q) (w : Play M) : ℝ :=
  (Finset.univ : Finset (P × P)).sup' Finset.univ_nonempty
    (fun ij => revenue s w ij.1 ij.2)

def regret (s : Stock Q) (w : Play M) (a : P) (f : Rule P s) : ℝ :=
  hindsight s w - revenue s w a (f (observation s w a))

def worst (M : Market P Q) (s : Stock Q) (a : P) (f : Rule P s) : ℝ :=
  sSup (Set.range (fun w : Play M => regret s w a f))

def opening (M : Market P Q) (s : Stock Q) (a : P) : ℝ :=
  sInf (Set.range (fun f : Rule P s => worst M s a f))

def value (M : Market P Q) (s : Stock Q) : ℝ :=
  sInf (Set.range (opening M s))

-- The two indices false and true represent prices 1 and 2, respectively.
def vec (l x : ℝ) : Bool → ℝ
  | false => l
  | true => x

def exampleBounds : Bounds Bool where
  lower := vec 13 2
  upper := vec 15 7
  nonneg := by
    intro i
    cases i <;> norm_num [vec]
  ordered := by
    intro i
    cases i <;> norm_num [vec]

theorem vector_admissible {l x : ℝ} (ql : Q l) (qx : Q x)
    (hl : 13 ≤ l ∧ l ≤ 15) (hx : 2 ≤ x ∧ x ≤ 7) :
    Admits Q (vec 1 2) exampleBounds (vec l x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i
    · exact ql
    · exact qx
  · intro i
    cases i
    · exact hl
    · exact hx
  · intro i j hp
    cases i <;> cases j
    · exact le_rfl
    · change x ≤ l
      linarith [hl.1, hx.2]
    · norm_num [vec] at hp
    · exact le_rfl

-- These four quantities suffice for the adversarial witnesses.
structure Supports (Q : ℝ → Prop) : Prop where
  q2 : Q 2
  q7 : Q 7
  q13 : Q 13
  q15 : Q 15

def twoPrices (h : Supports Q) : Market Bool Q where
  price := vec 1 2
  positive := by
    intro i
    cases i <;> norm_num [vec]
  injective := by
    intro i j hij
    cases i <;> cases j
    · rfl
    · norm_num [vec] at hij
    · norm_num [vec] at hij
    · rfl
  first := exampleBounds
  second := exampleBounds
  first_nonempty := ⟨vec 13 7, vector_admissible h.q13 h.q7 (by norm_num) (by norm_num)⟩
  second_nonempty := ⟨vec 13 7, vector_admissible h.q13 h.q7 (by norm_num) (by norm_num)⟩

-- All four identities concern the same play, including the same demand
-- vectors for the seller and each possible hindsight benchmark.
theorem revenue_formulas {h : Supports Q} (s : Stock Q)
    (hs : 16 ≤ s.val) (ht : s.val ≤ 17) (w : Play (twoPrices h)) :
    revenue s w false false = s.val ∧
    revenue s w false true =
      min (2 * s.val - w.d₁ false) (w.d₁ false + 2 * w.d₂ true) ∧
    revenue s w true false =
      min (s.val + w.d₁ true) (2 * w.d₁ true + w.d₂ false) ∧
    revenue s w true true = 2 * w.d₁ true + 2 * w.d₂ true := by
  have hl : 13 ≤ w.d₁ false ∧ w.d₁ false ≤ 15 := w.ok₁.2.1 false
  have hx : 2 ≤ w.d₁ true ∧ w.d₁ true ≤ 7 := w.ok₁.2.1 true
  have hm : 13 ≤ w.d₂ false ∧ w.d₂ false ≤ 15 := w.ok₂.2.1 false
  have hy : 2 ≤ w.d₂ true ∧ w.d₂ true ≤ 7 := w.ok₂.2.1 true
  have p₁ : (twoPrices h).price false = 1 := rfl
  have p₂ : (twoPrices h).price true = 2 := rfl
  have capL : min s.val (w.d₁ false) = w.d₁ false :=
    min_eq_right (by linarith [hl.2])
  have capH : min s.val (w.d₁ true) = w.d₁ true :=
    min_eq_right (by linarith [hx.2])
  have capLL : min (s.val - w.d₁ false) (w.d₂ false) = s.val - w.d₁ false :=
    min_eq_left (by linarith [hl.1, hm.1])
  have capHH : min (s.val - w.d₁ true) (w.d₂ true) = w.d₂ true :=
    min_eq_right (by linarith [hx.2, hy.2])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [revenue, p₁, capL, capLL]
    linarith
  · simp only [revenue, p₁, p₂, capL]
    rcases le_total (s.val - w.d₁ false) (w.d₂ true) with hc | hc
    · have hmin : 2 * s.val - w.d₁ false ≤ w.d₁ false + 2 * w.d₂ true := by
        linarith
      rw [min_eq_left hc, min_eq_left hmin]
      linarith
    · have hmin : w.d₁ false + 2 * w.d₂ true ≤ 2 * s.val - w.d₁ false := by
        linarith
      rw [min_eq_right hc, min_eq_right hmin]
      linarith
  · simp only [revenue, p₁, p₂, capH]
    rcases le_total (s.val - w.d₁ true) (w.d₂ false) with hc | hc
    · have hmin : s.val + w.d₁ true ≤ 2 * w.d₁ true + w.d₂ false := by
        linarith
      rw [min_eq_left hc, min_eq_left hmin]
      linarith
    · have hmin : 2 * w.d₁ true + w.d₂ false ≤ s.val + w.d₁ true := by
        linarith
      rw [min_eq_right hc, min_eq_right hmin]
      linarith
  · simp only [revenue, p₂, capH, capHH]

-- The fixed policy (2,1) bounds the gain of every hindsight price pair.
theorem high_low_pair_bound {h : Supports Q} (s : Stock Q)
    (hs : 16 ≤ s.val) (ht : s.val ≤ 17) (w : Play (twoPrices h))
    (i j : Bool) :
    revenue s w i j - revenue s w true false ≤ 21 - s.val := by
  obtain ⟨r11, r12, r21, r22⟩ := revenue_formulas s hs ht w
  have hl : 13 ≤ w.d₁ false ∧ w.d₁ false ≤ 15 := w.ok₁.2.1 false
  have hx : 2 ≤ w.d₁ true ∧ w.d₁ true ≤ 7 := w.ok₁.2.1 true
  have hm : 13 ≤ w.d₂ false ∧ w.d₂ false ≤ 15 := w.ok₂.2.1 false
  have hy : 2 ≤ w.d₂ true ∧ w.d₂ true ≤ 7 := w.ok₂.2.1 true
  have base : 17 ≤ revenue s w true false := by
    rw [r21]
    exact le_min (by linarith [hx.1]) (by linarith [hx.1, hm.1])
  cases i <;> cases j
  · rw [r11]
    linarith
  · have upper : revenue s w false true ≤ 2 * s.val - w.d₁ false := by
      rw [r12]
      exact min_le_left _ _
    linarith [hl.1]
  · linarith
  · rw [r22, r21]
    rcases le_total (s.val + w.d₁ true) (2 * w.d₁ true + w.d₂ false) with hc | hc
    · rw [min_eq_left hc]
      linarith [hx.2, hy.2]
    · rw [min_eq_right hc]
      linarith [hy.2, hm.1]





-- The fixed policy (1,2) gives the other opening's upper bound.
theorem low_high_pair_bound {h : Supports Q} (s : Stock Q)
    (hs : 16 ≤ s.val) (ht : s.val ≤ 17) (w : Play (twoPrices h))
    (i j : Bool) :
    revenue s w i j - revenue s w false true ≤ 43 - 2 * s.val := by
  obtain ⟨r11, r12, r21, r22⟩ := revenue_formulas s hs ht w
  have hl : 13 ≤ w.d₁ false ∧ w.d₁ false ≤ 15 := w.ok₁.2.1 false
  have hx : 2 ≤ w.d₁ true ∧ w.d₁ true ≤ 7 := w.ok₁.2.1 true
  have hy : 2 ≤ w.d₂ true ∧ w.d₂ true ≤ 7 := w.ok₂.2.1 true
  have base : 17 ≤ revenue s w false true := by
    rw [r12]
    exact le_min (by linarith [hl.2]) (by linarith [hl.1, hy.1])
  cases i <;> cases j
  · rw [r11]
    linarith
  · linarith
  · have upper : revenue s w true false ≤ s.val + w.d₁ true := by
      rw [r21]
      exact min_le_left _ _
    linarith [hx.2]
  · rw [r22, r12]
    rcases le_total (2 * s.val - w.d₁ false) (w.d₁ false + 2 * w.d₂ true) with hc | hc
    · rw [min_eq_left hc]
      linarith [hl.2, hx.2, hy.2]
    · rw [min_eq_right hc]
      linarith [hl.1, hx.2]

-- General order bounds for the finite benchmark and the policy's worst regret.
theorem revenue_le_hindsight (s : Stock Q) (w : Play M) (i j : P) :
    revenue s w i j ≤ hindsight s w := by
  unfold hindsight
  exact Finset.le_sup' (fun ij : P × P => revenue s w ij.1 ij.2)
    (Finset.mem_univ (i, j))

theorem hindsight_le_of_pairs (s : Stock Q) (w : Play M) {b : ℝ}
    (hb : ∀ i j : P, revenue s w i j ≤ b) : hindsight s w ≤ b := by
  unfold hindsight
  apply Finset.sup'_le
  intro ij _
  exact hb ij.1 ij.2

theorem revenue_nonneg (s : Stock Q) (w : Play M) (i j : P) :
    0 ≤ revenue s w i j := by
  have hz : 0 ≤ min s.val (w.d₁ i) := (observation s w i).property.1
  have hr : 0 ≤ s.val - min s.val (w.d₁ i) :=
    sub_nonneg.mpr (min_le_left _ _)
  have hd : 0 ≤ w.d₂ j := (M.second.nonneg j).trans (w.ok₂.2.1 j).1
  exact add_nonneg (mul_nonneg (M.positive i).le hz)
    (mul_nonneg (M.positive j).le (le_min hr hd))

theorem regret_bddAbove (M : Market P Q) (s : Stock Q) (a : P) (f : Rule P s) :
    BddAbove (Set.range (fun w : Play M => regret s w a f)) := by
  let cap : P × P → ℝ := fun ij => M.price ij.1 * s.val + M.price ij.2 * s.val
  refine ⟨(Finset.univ : Finset (P × P)).sup' Finset.univ_nonempty cap, ?_⟩
  rintro _ ⟨w, rfl⟩
  unfold regret
  refine le_trans (sub_le_self _ (revenue_nonneg s w a (f (observation s w a)))) ?_
  apply hindsight_le_of_pairs
  intro i j
  refine le_trans ?_ (Finset.le_sup' cap (Finset.mem_univ (i, j)))
  have hz : 0 ≤ min s.val (w.d₁ i) := (observation s w i).property.1
  have h₁ : min s.val (w.d₁ i) ≤ s.val := min_le_left _ _
  have h₂ : min (s.val - min s.val (w.d₁ i)) (w.d₂ j) ≤ s.val :=
    le_trans (min_le_left _ _) (sub_le_self _ hz)
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (M.positive i).le)
    (mul_le_mul_of_nonneg_left h₂ (M.positive j).le)

theorem pair_le_worst (s : Stock Q) (w : Play M) (a : P) (f : Rule P s) (i j : P) :
    revenue s w i j - revenue s w a (f (observation s w a)) ≤ worst M s a f := by
  have hw : regret s w a f ≤ worst M s a f := by
    unfold worst
    exact le_csSup (regret_bddAbove M s a f) ⟨w, rfl⟩
  refine le_trans ?_ hw
  unfold regret
  exact sub_le_sub (revenue_le_hindsight s w i j) le_rfl

theorem worst_le_of_pairs (M : Market P Q) (s : Stock Q) (a : P) (f : Rule P s)
    (b : ℝ) (ub : ∀ (w : Play M) (i j : P),
      revenue s w i j - revenue s w a (f (observation s w a)) ≤ b) :
    worst M s a f ≤ b := by
  obtain ⟨u, hu⟩ := M.first_nonempty
  obtain ⟨v, hv⟩ := M.second_nonempty
  let w₀ : Play M := ⟨u, v, hu, hv⟩
  unfold worst
  refine csSup_le ⟨regret s w₀ a f, ⟨w₀, rfl⟩⟩ ?_
  rintro _ ⟨w, rfl⟩
  unfold regret
  apply sub_le_iff_le_add.mpr
  apply hindsight_le_of_pairs
  intro i j
  exact sub_le_iff_le_add.mp (ub w i j)

-- A matching lower bound for every choice and upper bound at one choice
-- identify the infimum without any compactness assumption on the rules.
theorem inf_range_at {A : Type} (g : A → ℝ) (x : A) (b : ℝ)
    (upper : g x ≤ b) (lower : ∀ y, b ≤ g y) :
    sInf (Set.range g) = b := by
  have hx : g x ∈ Set.range g := ⟨x, rfl⟩
  have hb : ∀ r ∈ Set.range g, b ≤ r := by
    rintro _ ⟨y, rfl⟩
    exact lower y
  have bdd : BddBelow (Set.range g) := ⟨b, hb⟩
  exact le_antisymm ((csInf_le bdd hx).trans upper) (le_csInf ⟨g x, hx⟩ hb)

-- The witnesses have first-period high-price demand seven. The second
-- vector is separately admissible and may have a different high-price demand.
def testPlay (h : Supports Q) (l y : ℝ) (ql : Q l) (qy : Q y)
    (hl : 13 ≤ l ∧ l ≤ 15) (hy : 2 ≤ y ∧ y ≤ 7) : Play (twoPrices h) where
  d₁ := vec l 7
  d₂ := vec l y
  ok₁ := vector_admissible ql h.q7 hl (by norm_num)
  ok₂ := vector_admissible ql qy hl hy

-- Both branches use the same first demand vector and the same observed sale.
theorem high_lower (h : Supports Q) (s : Stock Q)
    (hs : 16 ≤ s.val) (ht : s.val ≤ 17) (f : Rule Bool s) :
    21 - s.val ≤ worst (twoPrices h) s true f := by
  have h7 : (7 : ℝ) ≤ s.val := by linarith
  let z : History s := ⟨7, ⟨by norm_num, ⟨h7, h.q7⟩⟩⟩
  have hz (w : Play (twoPrices h)) (hw : w.d₁ true = 7) :
      observation s w true = z := by
    apply Subtype.ext
    change min s.val (w.d₁ true) = 7
    rw [hw, min_eq_right h7]
  have hm : s.val + 7 ≤ 2 * 7 + 13 := by linarith
  cases act : f z with
  | false =>
    let w := testPlay h 13 7 h.q13 h.q7 (by norm_num) (by norm_num)
    obtain ⟨_, _, r21, r22⟩ := revenue_formulas s hs ht w
    have hw := pair_le_worst s w true f true true
    rw [hz w rfl, act, r22, r21] at hw
    change 2 * (7 : ℝ) + 2 * 7 - min (s.val + 7) (2 * 7 + 13) ≤
      worst (twoPrices h) s true f at hw
    rw [min_eq_left hm] at hw
    linarith only [hw]
  | true =>
    let w := testPlay h 13 2 h.q13 h.q2 (by norm_num) (by norm_num)
    obtain ⟨_, _, r21, r22⟩ := revenue_formulas s hs ht w
    have hw := pair_le_worst s w true f true false
    rw [hz w rfl, act, r21, r22] at hw
    change min (s.val + 7) (2 * 7 + 13) - (2 * 7 + 2 * 2) ≤
      worst (twoPrices h) s true f at hw
    rw [min_eq_left hm] at hw
    linarith only [hw, hs]

theorem low_lower (h : Supports Q) (s : Stock Q)
    (hs : 16 ≤ s.val) (ht : s.val ≤ 17) (f : Rule Bool s) :
    43 - 2 * s.val ≤ worst (twoPrices h) s false f := by
  let w := testPlay h 15 7 h.q15 h.q7 (by norm_num) (by norm_num)
  obtain ⟨r11, r12, _, r22⟩ := revenue_formulas s hs ht w
  have cap : revenue s w false true ≤ 2 * s.val - 15 := by
    rw [r12]
    exact min_le_left _ _
  have r28 : revenue s w true true = 28 := by
    rw [r22]
    change 2 * (7 : ℝ) + 2 * 7 = 28
    norm_num
  have hw := pair_le_worst s w false f true true
  rw [r28] at hw
  cases act : f (observation s w false) with
  | false =>
    rw [act, r11] at hw
    linarith only [hw, hs]
  | true =>
    rw [act] at hw
    linarith only [hw, cap]

theorem opening_high_eq (h : Supports Q) (s : Stock Q)
    (hs : 16 ≤ s.val) (ht : s.val ≤ 17) :
    opening (twoPrices h) s true = 21 - s.val := by
  unfold opening
  refine inf_range_at (fun f : Rule Bool s => worst (twoPrices h) s true f)
    (fun _ => false) (21 - s.val) ?_ (high_lower h s hs ht)
  apply worst_le_of_pairs
  intro w i j
  exact high_low_pair_bound s hs ht w i j

theorem opening_low_eq (h : Supports Q) (s : Stock Q)
    (hs : 16 ≤ s.val) (ht : s.val ≤ 17) :
    opening (twoPrices h) s false = 43 - 2 * s.val := by
  unfold opening
  refine inf_range_at (fun f : Rule Bool s => worst (twoPrices h) s false f)
    (fun _ => true) (43 - 2 * s.val) ?_ (low_lower h s hs ht)
  apply worst_le_of_pairs
  intro w i j
  exact low_high_pair_bound s hs ht w i j

-- This formula holds throughout the real interval when Q permits all reals.
theorem value_formula (h : Supports Q) (s : Stock Q)
    (hs : 16 ≤ s.val) (ht : s.val ≤ 17) :
    value (twoPrices h) s = 21 - s.val := by
  have high := opening_high_eq h s hs ht
  have low := opening_low_eq h s hs ht
  unfold value
  refine inf_range_at (opening (twoPrices h) s) true (21 - s.val) (le_of_eq high) ?_
  intro a
  cases a
  · rw [low]
    linarith
  · exact le_of_eq high.symm

def stock16 (q : Q 16) : Stock Q := ⟨16, ⟨by norm_num, q⟩⟩

def stock17 (q : Q 17) : Stock Q := ⟨17, ⟨by norm_num, q⟩⟩

theorem endpoint_values (h : Supports Q) (q16 : Q 16) (q17 : Q 17) :
    value (twoPrices h) (stock16 q16) = 5 ∧
    value (twoPrices h) (stock17 q17) = 4 := by
  constructor
  · exact (value_formula h (stock16 q16) (by norm_num [stock16])
      (by norm_num [stock16])).trans (by norm_num [stock16])
  · exact (value_formula h (stock17 q17) (by norm_num [stock17])
      (by norm_num [stock17])).trans (by norm_num [stock17])

-- The same market, including both underlying demand bounds, is used at
-- the two inventories. Each inventory has its own space of contingent rules.
def InventoryMonotone (Q : ℝ → Prop) : Prop :=
  ∀ (P : Type) [Fintype P] [Nonempty P] (M : Market P Q)
    (s t : Stock Q), s.val ≤ t.val → value M s ≤ value M t

theorem fails_monotonicity (h : Supports Q) (q16 : Q 16) (q17 : Q 17) :
    ¬ InventoryMonotone Q := by
  unfold InventoryMonotone
  intro hmono
  have hle := hmono Bool (twoPrices h) (stock16 q16) (stock17 q17)
    (by norm_num [stock16, stock17])
  obtain ⟨e16, e17⟩ := endpoint_values h q16 q17
  linarith only [hle, e16, e17]

def realQuantities (_ : ℝ) : Prop := True

def wholeQuantities (x : ℝ) : Prop := ∃ n : ℕ, x = (n : ℝ)

theorem real_support : Supports realQuantities :=
  ⟨True.intro, True.intro, True.intro, True.intro⟩

theorem whole_support : Supports wholeQuantities := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨15, by norm_num⟩

-- The pilot model admits fresh demand realizations in the two periods.
-- Inventory monotonicity fails under both readings of the quantity domain.
theorem resolution :
    (¬ InventoryMonotone realQuantities) ∧ (¬ InventoryMonotone wholeQuantities) := by
  constructor
  · exact fails_monotonicity real_support True.intro True.intro
  · exact fails_monotonicity whole_support ⟨16, by norm_num⟩ ⟨17, by norm_num⟩

#print axioms resolution

end

end InventoryRegret
