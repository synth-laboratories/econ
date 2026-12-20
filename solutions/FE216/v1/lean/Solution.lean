
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable section

namespace Blackwell

open scoped BigOperators

/-- The required support inclusions. Mutual comparison represents an
imposed equality, and absence of both comparisons represents a free pair. -/
structure Constraints (D : Type) where
  rel : D → D → Prop
  refl : ∀ i, rel i i
  trans : ∀ {i j k}, rel i j → rel j k → rel i k

/-- Rows are signals and columns are states. -/
abbrev Table (X D : Type) := X → D → ℝ

variable {D X Y Z : Type}

def Nonnegative (P : Table X D) : Prop :=
  ∀ x i, 0 ≤ P x i

def Normalized [Fintype X] (P : Table X D) : Prop :=
  ∀ i, (∑ x, P x i) = 1

def SupportLE (P : Table X D) (i j : D) : Prop :=
  ∀ x, 0 < P x i → 0 < P x j

def SameColumns (P : Table X D) (i j : D) : Prop :=
  ∀ x, P x i = P x j

/-- The zero element is permitted. Every other element needs a common row.
Only weak support constraints are imposed on general elements. -/
structure Valid (ξ : Constraints D) (P : Table X D) : Prop where
  nonneg : Nonnegative P
  common : (∀ x i, P x i = 0) ∨ ∃ x, ∀ i, 0 < P x i
  respects : ∀ i j, ξ.rel i j → SupportLE P i j

/-- Exact support comparisons and pairwise distinct columns. -/
def Tests (ξ : Constraints D) (U : Table Y D) : Prop :=
  (∀ i j, SupportLE U i j ↔ ξ.rel i j) ∧
  (∀ i j, SameColumns U i j → i = j)

def stack (P : Table X D) (Q : Table Z D) : Table (X ⊕ Z) D :=
  Sum.elim P Q

def tensor (P : Table X D) (Q : Table Y D) : Table (X × Y) D :=
  fun xy i => P xy.1 i * Q xy.2 i

def unitExp (D : Type) : Table Unit D := fun _ _ => 1

/-- The empty word gives the tensor unit at exponent zero. -/
def word (U : Table Y D) (n : ℕ) : Table (Fin n → Y) D :=
  fun w i => ∏ l : Fin n, U (w l) i

def Stochastic [Fintype Z] (K : Table Z X) : Prop :=
  Nonnegative K ∧ Normalized K

/-- One state-independent column-stochastic kernel implements all columns. -/
def Dominates [Fintype X] [Fintype Z] (P : Table X D) (Q : Table Z D) : Prop :=
  ∃ K : Table Z X, Stochastic K ∧
    ∀ z i, (∑ x, K z x * P x i) = Q z i

/-- `false` quantifies over the full semiring. `true` restricts comparisons
 to normalized experiments. Nonempty row types allow a padded zero matrix. -/
def PowerUniversal [Fintype Y] (ξ : Constraints D) (U : Table Y D)
    (normalizedOnly : Bool) : Prop :=
  ∀ (X Z : Type) [Fintype X] [Fintype Z] [Nonempty X] [Nonempty Z]
    (A : Table X D) (B : Table Z D),
    Valid ξ A → Valid ξ B →
    (normalizedOnly = true → Normalized A ∧ Normalized B) →
    Dominates A B → ∃ n : ℕ, Dominates (tensor B (word U n)) A

/-- Every normalized admissible target is an exact garbling of a finite power. -/
def Covers [Fintype Y] (ξ : Constraints D) (U : Table Y D) : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (A : Table X D),
    Valid ξ A → Normalized A → ∃ n : ℕ, Dominates (word U n) A

lemma Dominates.column_sum [Fintype X] [Fintype Z]
    {P : Table X D} {Q : Table Z D} (h : Dominates P Q) (i : D) :
    (∑ z, Q z i) = ∑ x, P x i := by
  obtain ⟨K, hK, he⟩ := h
  calc
    (∑ z, Q z i) = ∑ z, ∑ x, K z x * P x i :=
      Finset.sum_congr rfl (fun z _ => (he z i).symm)
    _ = ∑ x, ∑ z, K z x * P x i := Finset.sum_comm
    _ = ∑ x, P x i := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [← Finset.sum_mul, hK.2 x, one_mul]

lemma Dominates.support_mono [Fintype X] [Fintype Z]
    {P : Table X D} {Q : Table Z D} (h : Dominates P Q)
    (hP : Nonnegative P) {i j : D} (hij : SupportLE P i j) :
    SupportLE Q i j := by
  obtain ⟨K, hK, he⟩ := h
  intro z hz
  rw [← he z i] at hz
  rw [← he z j]
  by_contra hf
  apply ne_of_gt hz
  apply Finset.sum_eq_zero
  intro x hx
  rcases (hK.1 z x).eq_or_lt with hk0 | hkpos
  · rw [← hk0, zero_mul]
  rcases (hP x i).eq_or_lt with hp0 | hppos
  · rw [← hp0, mul_zero]
  exact False.elim (hf (Finset.sum_pos'
    (fun y _ => mul_nonneg (hK.1 z y) (hP y j))
    ⟨x, hx, mul_pos hkpos (hij x hppos)⟩))

lemma Dominates.same_mono [Fintype X] [Fintype Z]
    {P : Table X D} {Q : Table Z D} (h : Dominates P Q)
    {i j : D} (hij : SameColumns P i j) : SameColumns Q i j := by
  obtain ⟨K, _, he⟩ := h
  intro z
  rw [← he z i, ← he z j]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [hij x]

lemma word_nonnegative {U : Table Y D} (hU : Nonnegative U) (n : ℕ) :
    Nonnegative (word U n) := by
  intro w i
  unfold word
  exact Finset.prod_nonneg (fun l _ => hU (w l) i)

lemma word_support_mono {U : Table Y D} (hU : Nonnegative U) (n : ℕ)
    {i j : D} (hij : SupportLE U i j) : SupportLE (word U n) i j := by
  intro w hw
  unfold word at hw ⊢
  apply Finset.prod_pos
  intro l hl
  apply hij (w l)
  rcases (hU (w l) i).eq_or_lt with h0 | hp
  · exact False.elim ((ne_of_gt hw) (Finset.prod_eq_zero hl h0.symm))
  · exact hp

lemma word_same_mono {U : Table Y D} (n : ℕ) {i j : D}
    (hij : SameColumns U i j) : SameColumns (word U n) i j := by
  intro w
  unfold word
  exact Finset.prod_congr rfl (fun l _ => hij (w l))

lemma unit_valid (ξ : Constraints D) : Valid ξ (unitExp D) :=
  ⟨fun _ _ => zero_le_one, Or.inr ⟨(), fun _ => zero_lt_one⟩,
    fun _ _ _ _ _ => zero_lt_one⟩

lemma unit_normalized (D : Type) : Normalized (unitExp D) := by
  intro i
  simp [unitExp]

lemma forget [Fintype X] {A : Table X D} (hA : Normalized A) :
    Dominates A (unitExp D) := by
  refine ⟨fun _ _ => 1, ⟨fun _ _ => zero_le_one, ?_⟩, ?_⟩
  · intro x
    simp
  · intro z i
    simpa [unitExp] using hA i

lemma remove_unit [Fintype Y] [Fintype X] {P : Table Y D} {A : Table X D}
    (h : Dominates (tensor (unitExp D) P) A) : Dominates P A := by
  obtain ⟨K, hK, he⟩ := h
  refine ⟨fun x y => K x ((), y),
    ⟨fun x y => hK.1 x ((), y), fun y => hK.2 ((), y)⟩, ?_⟩
  intro x i
  simpa [Fintype.sum_prod_type, tensor, unitExp] using he x i

lemma PowerUniversal.covers [Fintype Y] {ξ : Constraints D} {U : Table Y D}
    {normalizedOnly : Bool} (h : PowerUniversal ξ U normalizedOnly) :
    Covers ξ U := by
  intro X _ _ A hA hn
  obtain ⟨n, hd⟩ := h X Unit A (unitExp D) hA (unit_valid ξ)
    (fun _ => ⟨hn, unit_normalized D⟩) (forget hn)
  exact ⟨n, remove_unit hd⟩

/-- A two-signal target with a common false signal whenever all p i < 1. -/
def coin (p : D → ℝ) : Table Bool D :=
  fun b i => cond b (p i) (1 - p i)

lemma coin_normalized (p : D → ℝ) : Normalized (coin p) := by
  intro i
  rw [Fintype.sum_bool]
  simp [coin]

lemma coin_valid (ξ : Constraints D) (p : D → ℝ)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i < 1)
    (hm : ∀ i j, ξ.rel i j → 0 < p i → 0 < p j) :
    Valid ξ (coin p) := by
  refine ⟨?_, Or.inr ⟨false, fun i => sub_pos.mpr (h1 i)⟩, ?_⟩
  · intro b i
    cases b
    · exact (sub_pos.mpr (h1 i)).le
    · exact h0 i
  · intro i j hij b hb
    cases b
    · exact sub_pos.mpr (h1 j)
    · exact hm i j hij hb

/-- The principal upper set of i is a feasible positive-signal event.
It distinguishes i from every j for which the inclusion is not required. -/
lemma Covers.no_extra_inclusion [Fintype Y] {ξ : Constraints D} {U : Table Y D}
    (h : Covers ξ U) (hU : Nonnegative U) {i j : D}
    (hs : SupportLE U i j) : ξ.rel i j := by
  classical
  let p : D → ℝ := fun k => if ξ.rel i k then 1 / 2 else 0
  have hp : Valid ξ (coin p) := by
    apply coin_valid
    · intro k
      unfold p
      split <;> norm_num
    · intro k
      unfold p
      split <;> norm_num
    · intro a b hab hpa
      have hia : ξ.rel i a := by
        by_contra hn
        simp [p, hn] at hpa
      have hib := ξ.trans hia hab
      norm_num [p, hib]
  obtain ⟨n, hd⟩ := h Bool (coin p) hp (coin_normalized p)
  have hs' := hd.support_mono (word_nonnegative hU n) (word_support_mono hU n hs)
  have hi : 0 < p i := by norm_num [p, ξ.refl i]
  have hj : 0 < p j := hs' true hi
  by_contra hn
  simp [p, hn] at hj

/-- An everywhere-positive binary target can distinguish any two states,
including two states with imposed equal supports. -/
lemma Covers.distinct [Fintype Y] {ξ : Constraints D} {U : Table Y D}
    (h : Covers ξ U) {i j : D} (hs : SameColumns U i j) : i = j := by
  classical
  by_contra hne
  let p : D → ℝ := fun k => if i = k then 1 / 2 else 1 / 3
  have hp : Valid ξ (coin p) := by
    apply coin_valid
    · intro k
      unfold p
      split <;> norm_num
    · intro k
      unfold p
      split <;> norm_num
    · intro a b _ _
      unfold p
      split <;> norm_num
  obtain ⟨n, hd⟩ := h Bool (coin p) hp (coin_normalized p)
  have he : p i = p j := hd.same_mono (word_same_mono n hs) true
  norm_num [p, hne] at he

/-- Necessity works for both choices of comparison domain. -/
theorem necessary [Fintype Y] {ξ : Constraints D} {U : Table Y D}
    {normalizedOnly : Bool} (hU : Valid ξ U)
    (h : PowerUniversal ξ U normalizedOnly) : Tests ξ U := by
  have hc := h.covers
  constructor
  · intro i j
    exact ⟨fun hs => hc.no_extra_inclusion hU.nonneg hs, hU.respects i j⟩
  · intro i j hs
    exact hc.distinct hs




open scoped Classical

variable {W : Type}

/-- Ignore the first observation in a tensor product. Its column mass
multiplies the output law of the kernel on the second observation. -/
lemma lift_kernel [Fintype X] [Fintype Z] [Fintype W]
    {A : Table X D} {B : Table Z D} {P : Table W D} {K : Table X W}
    (hK : Stochastic K)
    (he : ∀ x i, (∑ z, B z i) * (∑ w, K x w * P w i) = A x i) :
    Dominates (tensor B P) A := by
  refine ⟨fun x zw => K x zw.2,
    ⟨fun x zw => hK.1 x zw.2, fun zw => hK.2 zw.2⟩, ?_⟩
  intro x i
  rw [Fintype.sum_prod_type, ← he x i, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro w _
  exact mul_left_comm _ _ _

/-- The reduction also works for arbitrarily scaled columns and the zero
experiment. Only the target has to be normalized to invoke `Covers`. -/
lemma Covers.powerUniversal [Fintype Y] {ξ : Constraints D} {U : Table Y D}
    (h : Covers ξ U) (b : Bool) : PowerUniversal ξ U b := by
  intro X Z _ _ neX _ A B hA _ _ hAB
  rcases hA.common with ha | ⟨t, ht⟩
  · let t : X := Classical.choice neX
    refine ⟨0, lift_kernel (B := B) (P := word U 0)
      (K := fun x _ => if x = t then 1 else 0) ⟨?_, ?_⟩ ?_⟩
    · intro x w
      change 0 ≤ (if x = t then (1 : ℝ) else 0)
      split <;> norm_num
    · intro w
      simp
    · intro x i
      rw [hAB.column_sum i]
      simp [ha]
  · let m : D → ℝ := fun i => ∑ x, A x i
    have hm (i : D) : 0 < m i :=
      Finset.sum_pos' (fun x _ => hA.nonneg x i)
        ⟨t, Finset.mem_univ t, ht i⟩
    let A' : Table X D := fun x i => A x i / m i
    have hv : Valid ξ A' := by
      refine ⟨fun x i => div_nonneg (hA.nonneg x i) (hm i).le,
        Or.inr ⟨t, fun i => div_pos (ht i) (hm i)⟩, ?_⟩
      intro i j hij x hx
      apply div_pos _ (hm j)
      apply hA.respects i j hij x
      change 0 < A x i / m i at hx
      simpa only [zero_mul] using (lt_div_iff₀ (hm i)).mp hx
    have hn : Normalized A' := by
      intro i
      unfold A'
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      exact div_self (hm i).ne'
    obtain ⟨n, K, hK, he⟩ := h X A' hv hn
    refine ⟨n, lift_kernel (B := B) (P := word U n) hK ?_⟩
    intro x i
    rw [hAB.column_sum i, he x i]
    change m i * (A x i / m i) = A x i
    rw [mul_comm, div_mul_cancel₀ _ (hm i).ne']

theorem powerUniversal_iff_covers [Fintype Y] (ξ : Constraints D)
    (U : Table Y D) (b : Bool) : PowerUniversal ξ U b ↔ Covers ξ U :=
  ⟨PowerUniversal.covers, fun h => h.powerUniversal b⟩

lemma Valid.common_of_normalized [Nonempty D] [Fintype X]
    {ξ : Constraints D} {A : Table X D} (h : Valid ξ A) (hn : Normalized A) :
    ∃ t, ∀ i, 0 < A t i := by
  rcases h.common with hz | hp
  · obtain ⟨i⟩ := ‹Nonempty D›
    have hi := hn i
    simp [hz] at hi
  · exact hp

/-- Factorization of a finite product law, without any normalization
assumption on the one-coordinate weights. -/
lemma product_total [Fintype Y] (p : Y → ℝ) (n : ℕ) :
    (∑ w : Fin n → Y, ∏ l : Fin n, p (w l)) = (∑ y, p y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (Y × (Fin n → Y)) ≃ (Fin (n + 1) → Y) :=
      { toFun := fun b k => Fin.cases (motive := fun _ => Y) b.1 b.2 k
        invFun := fun w => (w 0, fun k => w k.succ)
        left_inv := by
          rintro ⟨y, w⟩
          apply Prod.ext
          · rfl
          · funext k
            simp
        right_inv := by
          intro w
          funext k
          cases k using Fin.cases <;> simp }
    rw [← Equiv.sum_comp e (fun w : Fin (n + 1) → Y =>
      ∏ l : Fin (n + 1), p (w l)), Fintype.sum_prod_type, pow_succ', ← ih,
      Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro w _
    simp [Fin.prod_univ_succ, e]

lemma word_normalized [Fintype Y] {U : Table Y D} (h : Normalized U) (n : ℕ) :
    Normalized (word U n) := by
  intro i
  unfold word
  rw [product_total (fun y => U y i), h i, one_pow]

lemma word_letter_pos {U : Table Y D} (hU : Nonnegative U) {n : ℕ}
    {w : Fin n → Y} {i : D} (hw : 0 < word U n w i) (l : Fin n) :
    0 < U (w l) i := by
  rcases (hU (w l) i).eq_or_lt with h0 | hp
  · unfold word at hw
    exact False.elim ((ne_of_gt hw)
      (Finset.prod_eq_zero (Finset.mem_univ l) h0.symm))
  · exact hp

section Sampling

open Filter
open scoped Topology

/-- A competitor's one-observation weight. For a forbidden comparison,
retain the source likelihood only on the competitor's support. For an
allowed comparison, take the geometric mean of the two likelihoods. -/
def penalty (ξ : Constraints D) (U : Table Y D) (i j : D) (y : Y) : ℝ :=
  if i = j then 0 else
    if ξ.rel i j then Real.sqrt (U y i * U y j)
    else if 0 < U y j then U y i else 0

lemma penalty_nonneg (ξ : Constraints D) {U : Table Y D}
    (hU : Nonnegative U) (i j : D) (y : Y) : 0 ≤ penalty ξ U i j y := by
  unfold penalty
  split
  · exact le_rfl
  split
  · exact Real.sqrt_nonneg _
  split
  · exact hU y i
  · exact le_rfl

private lemma geometric_mean_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 ∧
    (a ≠ b → Real.sqrt (a * b) < (a + b) / 2) := by
  have h : 0 ≤ (a + b) / 2 := div_nonneg (add_nonneg ha hb) (by norm_num)
  constructor
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) h).mp
    rw [Real.sq_sqrt (mul_nonneg ha hb)]
    nlinarith [sq_nonneg (a - b)]
  · intro hab
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) h).mp
    rw [Real.sq_sqrt (mul_nonneg ha hb)]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hab)]

/-- Each competitor's total weight is strictly below one. The two cases
use exactly the distinctness and support-reflection parts of the tests. -/
lemma penalty_total_lt [Fintype Y] {ξ : Constraints D} {U : Table Y D}
    (hU : Nonnegative U) (hn : Normalized U) (ht : Tests ξ U) (i j : D) :
    (∑ y, penalty ξ U i j y) < 1 := by
  by_cases he : i = j
  · simp [penalty, he]
  by_cases hr : ξ.rel i j
  · have hdiff : ¬ SameColumns U i j := fun h => he (ht.2 i j h)
    unfold SameColumns at hdiff
    obtain ⟨y, hy⟩ := not_forall.mp hdiff
    calc
      (∑ x, penalty ξ U i j x) < ∑ x, (U x i + U x j) / 2 := by
        apply Finset.sum_lt_sum
        · intro x _
          simp only [penalty, ite_eq_right he, ite_eq_left hr]
          exact (geometric_mean_bound (hU x i) (hU x j)).1
        · refine ⟨y, Finset.mem_univ y, ?_⟩
          simp only [penalty, ite_eq_right he, ite_eq_left hr]
          exact (geometric_mean_bound (hU y i) (hU y j)).2 hy
      _ = 1 := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_add_distrib, hn i, hn j]
        norm_num
  · have hfail : ¬ SupportLE U i j := fun h => hr ((ht.1 i j).mp h)
    unfold SupportLE at hfail
    obtain ⟨y, hy⟩ := not_forall.mp hfail
    have hi : 0 < U y i := by
      by_contra h
      exact hy (fun h' => (h h').elim)
    have hj : ¬ 0 < U y j := fun h => hy (fun _ => h)
    calc
      (∑ x, penalty ξ U i j x) < ∑ x, U x i := by
        apply Finset.sum_lt_sum
        · intro x _
          simp only [penalty, ite_eq_right he, ite_eq_right hr]
          split
          · exact le_rfl
          · exact hU x i
        · refine ⟨y, Finset.mem_univ y, ?_⟩
          simpa only [penalty, ite_eq_right he, ite_eq_right hr, ite_eq_right hj] using hi
      _ = 1 := hn i

def charge (ξ : Constraints D) (U : Table Y D) {n : ℕ}
    (w : Fin n → Y) (i j : D) : ℝ :=
  ∏ l, penalty ξ U i j (w l)

lemma charge_nonneg (ξ : Constraints D) {U : Table Y D} (hU : Nonnegative U)
    {n : ℕ} (w : Fin n → Y) (i j : D) : 0 ≤ charge ξ U w i j := by
  unfold charge
  exact Finset.prod_nonneg (fun l _ => penalty_nonneg ξ hU i j (w l))

lemma charge_total [Fintype Y] (ξ : Constraints D) (U : Table Y D)
    (n : ℕ) (i j : D) :
    (∑ w : Fin n → Y, charge ξ U w i j) = (∑ y, penalty ξ U i j y) ^ n :=
  product_total (penalty ξ U i j) n

/-- A positive-probability competitor prevents acceptance if its support
comparison is forbidden or if its likelihood is at least as large. -/
lemma charge_dominates {ξ : Constraints D} {U : Table Y D}
    (hU : Nonnegative U) {n : ℕ} {w : Fin n → Y} {i j : D}
    (hne : i ≠ j) (hw : 0 < word U n w j)
    (h : ξ.rel i j → word U n w i ≤ word U n w j) :
    word U n w i ≤ charge ξ U w i j := by
  by_cases hr : ξ.rel i j
  · have hs : (charge ξ U w i j) ^ 2 = word U n w i * word U n w j := by
      rw [pow_two]
      unfold charge word
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro l _
      simp only [penalty, ite_eq_right hne, ite_eq_left hr]
      rw [← pow_two, Real.sq_sqrt (mul_nonneg (hU (w l) i) (hU (w l) j))]
    apply (sq_le_sq₀ (word_nonnegative hU n w i) (charge_nonneg ξ hU w i j)).mp
    rw [hs, pow_two]
    exact mul_le_mul_of_nonneg_left (h hr) (word_nonnegative hU n w i)
  · apply le_of_eq
    unfold word charge
    refine Finset.prod_congr rfl ?_
    intro l _
    simp only [penalty, ite_eq_right hne, ite_eq_right hr,
      ite_eq_left (word_letter_pos hU hw l)]

/-- Accept a candidate only when its likelihood exceeds the sum of all
competitors' charges. This criterion permits rejection. -/
def Accepts [Fintype D] (ξ : Constraints D) (U : Table Y D) {n : ℕ}
    (w : Fin n → Y) (i : D) : Prop :=
  (∑ j, charge ξ U w i j) < word U n w i

lemma Accepts.positive [Fintype D] {ξ : Constraints D} {U : Table Y D}
    {n : ℕ} {w : Fin n → Y} {i : D} (ha : Accepts ξ U w i)
    (hU : Nonnegative U) : 0 < word U n w i :=
  lt_of_le_of_lt (Finset.sum_nonneg (fun j _ => charge_nonneg ξ hU w i j)) ha

lemma Accepts.wins [Fintype D] {ξ : Constraints D} {U : Table Y D}
    {n : ℕ} {w : Fin n → Y} {i j : D} (ha : Accepts ξ U w i)
    (hU : Nonnegative U) (hw : 0 < word U n w j) :
    ξ.rel i j ∧ (i ≠ j → word U n w j < word U n w i) := by
  by_cases hij : i = j
  · subst j
    exact ⟨ξ.refl i, fun h => (h rfl).elim⟩
  have hl : charge ξ U w i j < word U n w i :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun k => charge ξ U w i k)
      (fun k _ => charge_nonneg ξ hU w i k) (Finset.mem_univ j)) ha
  have hno : ¬ (ξ.rel i j → word U n w i ≤ word U n w j) :=
    fun h => (not_le_of_gt hl) (charge_dominates hU hij hw h)
  constructor
  · by_contra hr
    exact hno (fun h => (hr h).elim)
  · intro _
    exact lt_of_not_ge (fun h => hno (fun _ => h))

lemma Accepts.unique [Fintype D] {ξ : Constraints D} {U : Table Y D}
    {n : ℕ} {w : Fin n → Y} {i j : D} (hi : Accepts ξ U w i)
    (hj : Accepts ξ U w j) (hU : Nonnegative U) : i = j := by
  by_contra hne
  exact lt_asymm ((hi.wins hU (hj.positive hU)).2 hne)
    ((hj.wins hU (hi.positive hU)).2 (Ne.symm hne))

/-- `none` denotes rejection. The label uses only the observed word. -/
def classify [Fintype D] (ξ : Constraints D) (U : Table Y D) {n : ℕ}
    (w : Fin n → Y) : Option D :=
  if h : ∃ i, Accepts ξ U w i then some (Classical.choose h) else none

lemma accepted_of_label [Fintype D] {ξ : Constraints D} {U : Table Y D}
    {n : ℕ} {w : Fin n → Y} {i : D} (h : classify ξ U w = some i) :
    Accepts ξ U w i := by
  unfold classify at h
  split at h
  · rename_i hex
    have he := Option.some.inj h
    rw [← he]
    exact Classical.choose_spec hex
  · cases h

lemma label_of_accepted [Fintype D] {ξ : Constraints D} {U : Table Y D}
    (hU : Nonnegative U) {n : ℕ} {w : Fin n → Y} {i : D}
    (ha : Accepts ξ U w i) : classify ξ U w = some i := by
  have hex : ∃ j, Accepts ξ U w j := ⟨i, ha⟩
  unfold classify
  rw [dite_eq_left hex]
  exact congrArg some ((Classical.choose_spec hex).unique ha hU)

/-- Probability of any error, including rejection, under state i. -/
def miss [Fintype Y] (P : Table Y D) (g : Y → Option D) (i : D) : ℝ :=
  ∑ w, if g w = some i then 0 else P w i

lemma miss_le [Fintype D] [Fintype Y] (ξ : Constraints D) {U : Table Y D}
    (hU : Nonnegative U) (n : ℕ) (i : D) :
    miss (word U n) (classify ξ U) i ≤ ∑ j, (∑ y, penalty ξ U i j y) ^ n := by
  calc
    miss (word U n) (classify ξ U) i ≤
        ∑ w : Fin n → Y, ∑ j, charge ξ U w i j := by
      unfold miss
      refine Finset.sum_le_sum ?_
      intro w _
      split
      · exact Finset.sum_nonneg (fun j _ => charge_nonneg ξ hU w i j)
      · rename_i h
        exact le_of_not_gt (fun ha => h (label_of_accepted
          (ξ := ξ) (w := w) (i := i) hU ha))
    _ = ∑ j, ∑ w : Fin n → Y, charge ξ U w i j := Finset.sum_comm
    _ = ∑ j, (∑ y, penalty ξ U i j y) ^ n :=
      Finset.sum_congr rfl (fun j _ => charge_total ξ U n i j)

private lemma sum_limit_zero {I : Type} (s : Finset I) (a : I → ℕ → ℝ)
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ s, a i n) atTop (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    simpa only [zero_add] using (ha i).add ih

lemma miss_eventually_lt [Fintype D] [Fintype Y] {ξ : Constraints D}
    {U : Table Y D} (hU : Nonnegative U) (hn : Normalized U) (ht : Tests ξ U)
    (i : D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, miss (word U n) (classify ξ U) i < ε := by
  have hlim : Tendsto (fun n : ℕ => ∑ j, (∑ y, penalty ξ U i j y) ^ n)
      atTop (𝓝 0) := by
    apply sum_limit_zero Finset.univ (fun j n => (∑ y, penalty ξ U i j y) ^ n)
    intro j
    exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (Finset.sum_nonneg (fun y _ => penalty_nonneg ξ hU i j y))
      (penalty_total_lt hU hn ht i j)
  have hlt : ∀ᶠ n : ℕ in atTop, (∑ j, (∑ y, penalty ξ U i j y) ^ n) < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  exact hlt.mono (fun n h => lt_of_le_of_lt (miss_le ξ hU n i) h)

/-- Conditions needed by the finite exact correction. The error must be
small relative to the target's positive probabilities. -/
structure GoodFor [Fintype Y] (P : Table Y D) (g : Y → Option D)
    (A : Table X D) : Prop where
  support : ∀ w i j, g w = some i → 0 < P w j → SupportLE A i j
  small : ∀ j, miss P g j < 1 / 4
  fits : ∀ z j, 0 < A z j → miss P g j < A z j

/-- The sample size may depend on the entire target, but the classifier
and sample size are simultaneous across all states. -/
theorem classifier_for [Fintype D] [Fintype Y] [Fintype X]
    {ξ : Constraints D} {U : Table Y D} {A : Table X D}
    (hU : Nonnegative U) (hn : Normalized U) (ht : Tests ξ U)
    (hA : Valid ξ A) :
    ∃ n : ℕ, GoodFor (word U n) (classify ξ U) A := by
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ i : D,
      miss (word U n) (classify ξ U) i < 1 / 4 := by
    apply Filter.eventually_all.mpr
    intro i
    exact miss_eventually_lt hU hn ht i (by norm_num)
  have h2 : ∀ᶠ n : ℕ in atTop, ∀ z : X, ∀ i : D, 0 < A z i →
      miss (word U n) (classify ξ U) i < A z i := by
    apply Filter.eventually_all.mpr
    intro z
    apply Filter.eventually_all.mpr
    intro i
    by_cases h : 0 < A z i
    · exact (miss_eventually_lt hU hn ht i h).mono (fun _ he _ => he)
    · exact Filter.Eventually.of_forall (fun _ hp => (h hp).elim)
  obtain ⟨n, hsmall, hfits⟩ := (h1.and h2).exists
  refine ⟨n, ⟨?_, hsmall, hfits⟩⟩
  intro w i j hg hw
  exact hA.respects i j ((accepted_of_label hg).wins hU hw).1

end Sampling

section Correction

/-- A family of probability vectors constrained to the target supports. -/
def simplex [Fintype X] (A : Table X D) : Set (Table X D) :=
  {x | Stochastic x ∧ ∀ z i, A z i = 0 → x z i = 0}

lemma simplex_self [Fintype X] {A : Table X D} (ha : Stochastic A) :
    A ∈ simplex A := ⟨ha, fun _ _ h => h⟩

/-- Rejection outputs the common row. Accepted labels use the proposed
probability vectors, with no dependence on the true state. -/
def rule (t : X) (g : Y → Option D) (x : Table X D) : Table X Y :=
  fun z w => match g w with
    | none => if z = t then 1 else 0
    | some i => x z i

lemma rule_stochastic [Fintype X] (t : X) (g : Y → Option D)
    {x : Table X D} (hx : Stochastic x) : Stochastic (rule t g x) := by
  constructor
  · intro z w
    cases h : g w with
    | none =>
      simp only [rule, h]
      split <;> norm_num
    | some i => simpa [rule, h] using hx.1 z i
  · intro w
    cases h : g w with
    | none => simp [rule, h]
    | some i => simpa [rule, h] using hx.2 i

lemma rule_zero [Fintype X] [Fintype Y] {P : Table Y D} {g : Y → Option D}
    {A x : Table X D} {t : X} (hP : Nonnegative P) (hA : Nonnegative A)
    (ht : ∀ j, 0 < A t j) (hg : GoodFor P g A) (hx : x ∈ simplex A)
    {z : X} {j : D} (hz : A z j = 0) (w : Y) :
    rule t g x z w * P w j = 0 := by
  rcases (hP w j).eq_or_lt with h0 | hp
  · rw [← h0, mul_zero]
  have hzt : z ≠ t := by
    intro h
    subst z
    exact (ht j).ne' hz
  cases hw : g w with
  | none => simp [rule, hw, hzt]
  | some i =>
    have hi : A z i = 0 := by
      refine le_antisymm (le_of_not_gt ?_) (hA z i)
      intro h
      exact (hg.support w i j hw hp z h).ne' hz
    simp [rule, hw, hx.2 z i hi]

/-- Add the discrepancy between the desired and current output laws.
Writing the update as a sum of differences makes correctly classified
words contribute exactly zero. -/
def correct [Fintype Y] (P : Table Y D) (g : Y → Option D) (t : X)
    (A x : Table X D) : Table X D :=
  fun z j => A z j + ∑ w, (x z j - rule t g x z w) * P w j

lemma correct_maps [Fintype X] [Fintype Y] {P : Table Y D} {g : Y → Option D}
    {A x : Table X D} {t : X} (hP : Nonnegative P) (hA : Stochastic A)
    (ht : ∀ j, 0 < A t j) (hg : GoodFor P g A) (hx : x ∈ simplex A) :
    correct P g t A x ∈ simplex A := by
  have hr := rule_stochastic t g hx.1
  have hzero : ∀ z j, A z j = 0 → correct P g t A x z j = 0 := by
    intro z j hz
    unfold correct
    rw [hz, zero_add]
    refine Finset.sum_eq_zero ?_
    intro w _
    rw [hx.2 z j hz, zero_sub, neg_mul, rule_zero hP hA.1 ht hg hx hz w, neg_zero]
  refine ⟨⟨?_, ?_⟩, hzero⟩
  · intro z j
    rcases (hA.1 z j).eq_or_lt with ha | ha
    · exact (hzero z j ha.symm).ge
    have hb : -miss P g j ≤ ∑ w, (x z j - rule t g x z w) * P w j := by
      unfold miss
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum ?_
      intro w _
      by_cases hw : g w = some j
      · simp [hw, rule]
      · rw [ite_eq_right hw]
        have hr1 : rule t g x z w ≤ 1 := by
          rw [← hr.2 w]
          exact Finset.single_le_sum (f := fun a => rule t g x a w)
            (fun a _ => hr.1 a w) (Finset.mem_univ z)
        have hl : -1 ≤ x z j - rule t g x z w := by
          linarith [hx.1.1 z j]
        simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right hl (hP w j)
    unfold correct
    linarith [hg.fits z j ha]
  · intro j
    unfold correct
    rw [Finset.sum_add_distrib, hA.2 j, Finset.sum_comm]
    suffices (∑ w, ∑ z, (x z j - rule t g x z w) * P w j) = 0 by
      rw [this, add_zero]
    refine Finset.sum_eq_zero ?_
    intro w _
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hx.1.2 j, hr.2 w, sub_self, zero_mul]

/-- Coordinatewise contraction estimate. No regularity or positivity of
the proposed vectors is needed for this bound. -/
lemma correct_bound [Fintype Y] {P : Table Y D} (hP : Nonnegative P)
    (g : Y → Option D) (t : X) (A x y : Table X D) (z : X) (j : D)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |x z i - y z i| ≤ r) :
    |correct P g t A x z j - correct P g t A y z j| ≤ 2 * r * miss P g j := by
  unfold correct miss
  rw [add_sub_add_comm, sub_self, zero_add, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro w _
  by_cases hw : g w = some j
  · simp [rule, hw]
  · rw [ite_eq_right hw, ← sub_mul, abs_mul, abs_of_nonneg (hP w j)]
    apply mul_le_mul_of_nonneg_right _ (hP w j)
    have hv : |rule t g x z w - rule t g y z w| ≤ r := by
      cases he : g w with
      | none => simpa [rule, he] using hr
      | some i => simpa [rule, he] using h i
    have h1 := abs_le.mp (h j)
    have h2 := abs_le.mp hv
    apply abs_le.mpr
    constructor <;> linarith

/-- A fixed point supplies an exact finite stochastic garbling. -/
lemma dominates_of_correct_eq [Fintype X] [Fintype Y] {P : Table Y D}
    {g : Y → Option D} {t : X} {A x : Table X D} (hn : Normalized P)
    (hx : x ∈ simplex A) (he : correct P g t A x = x) : Dominates P A := by
  refine ⟨rule t g x, rule_stochastic t g hx.1, ?_⟩
  intro z j
  have h : correct P g t A x z j = x z j := congrFun (congrFun he z) j
  unfold correct at h
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hn j, mul_one] at h
  linarith

end Correction



section Limits

open Filter
open scoped Topology

private lemma finite_sum_limit {I : Type} (s : Finset I)
    (a : I → ℕ → ℝ) (b : I → ℝ)
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 (b i))) :
    Tendsto (fun n => ∑ i ∈ s, a i n) atTop (𝓝 (∑ i ∈ s, b i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

private lemma probability_le_one [Fintype X] {x : Table X D}
    (hx : Stochastic x) (z : X) (i : D) : x z i ≤ 1 := by
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun a => x a i)
    (fun a _ => hx.1 a i) (Finset.mem_univ z)

private lemma probability_gap [Fintype X] {x y : Table X D}
    (hx : Stochastic x) (hy : Stochastic y) (z : X) (i : D) :
    |x z i - y z i| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · linarith [hx.1 z i, probability_le_one hy z i]
  · linarith [hy.1 z i, probability_le_one hx z i]

/-- The estimate compares the nth iterate to every later iterate.
It implies convergence of each real coordinate. -/
private lemma limit_of_tail_bound (a : ℕ → ℝ)
    (hb : ∀ n m : ℕ, |a (m + n) - a n| ≤ ((1 : ℝ) / 2) ^ n) :
    ∃ r : ℝ, Tendsto a atTop (𝓝 r) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : ∀ᶠ n : ℕ in atTop, ((1 : ℝ) / 2) ^ n < ε / 2 :=
    hlim.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨N, hN⟩ := he.exists
  have hk (k : ℕ) (h : N ≤ k) :
      |a k - a N| ≤ ((1 : ℝ) / 2) ^ N := by
    simpa only [Nat.sub_add_cancel h] using hb N (k - N)
  refine ⟨N, ?_⟩
  intro m hm n hn
  rw [Real.dist_eq]
  have hm' := abs_le.mp (hk m hm)
  have hn' := abs_le.mp (hk n hn)
  apply abs_lt.mpr
  constructor <;> linarith

/-- All iterates remain probability vectors. Applying the contraction
n times to the zeroth and mth iterates bounds the entire tail. -/
private lemma iterate_limit [Fintype X] [Fintype Y]
    {P : Table Y D} {g : Y → Option D} {t : X} {A : Table X D}
    (hP : Nonnegative P) (hg : GoodFor P g A)
    (u : ℕ → Table X D) (hu : ∀ n, u n ∈ simplex A)
    (hs : ∀ n, u (n + 1) = correct P g t A (u n)) :
    ∃ x : Table X D, ∀ z j, Tendsto (fun n => u n z j) atTop (𝓝 (x z j)) := by
  have hb : ∀ n m : ℕ, ∀ z j,
      |u (m + n) z j - u n z j| ≤ ((1 : ℝ) / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro m z j
      rw [pow_zero]
      exact probability_gap (hu (m + 0)).1 (hu 0).1 z j
    | succ n ih =>
      intro m z j
      change |u ((m + n) + 1) z j - u (n + 1) z j| ≤
        ((1 : ℝ) / 2) ^ (n + 1)
      rw [hs (m + n), hs n, pow_succ]
      have hr : 0 ≤ ((1 : ℝ) / 2) ^ n := pow_nonneg (by norm_num) n
      refine (correct_bound hP g t A (u (m + n)) (u n) z j hr (ih m z)).trans ?_
      calc
        2 * ((1 : ℝ) / 2) ^ n * miss P g j ≤
            2 * ((1 : ℝ) / 2) ^ n * (1 / 4) :=
          mul_le_mul_of_nonneg_left (hg.small j).le (mul_nonneg (by norm_num) hr)
        _ = ((1 : ℝ) / 2) ^ n * (1 / 2) := by linarith
  have hcoord (z : X) (j : D) :
      ∃ r : ℝ, Tendsto (fun n => u n z j) atTop (𝓝 r) :=
    limit_of_tail_bound (fun n => u n z j) (fun n m => hb n m z j)
  exact ⟨fun z j => Classical.choose (hcoord z j),
    fun z j => Classical.choose_spec (hcoord z j)⟩

/-- Coordinate limits preserve nonnegativity, column masses, and every
required zero of the proposed output vectors. -/
private lemma simplex_limit [Fintype X] {A x : Table X D}
    {u : ℕ → Table X D} (hu : ∀ n, u n ∈ simplex A)
    (hx : ∀ z j, Tendsto (fun n => u n z j) atTop (𝓝 (x z j))) :
    x ∈ simplex A := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z j
    exact ge_of_tendsto (hx z j)
      (Filter.Eventually.of_forall (fun n => (hu n).1.1 z j))
  · intro j
    have hl := finite_sum_limit (Finset.univ : Finset X)
      (fun z n => u n z j) (fun z => x z j) (fun z => hx z j)
    have he : (fun n => ∑ z, u n z j) = (fun _ : ℕ => (1 : ℝ)) :=
      funext (fun n => (hu n).1.2 j)
    rw [he] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  · intro z j hz
    have hl := hx z j
    have he : (fun n => u n z j) = (fun _ : ℕ => (0 : ℝ)) :=
      funext (fun n => (hu n).2 z j hz)
    rw [he] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds

/-- Passing through the finite sum in the correction formula identifies
the limit of the shifted sequence with the correction of the limit. -/
private lemma fixed_of_iterate_limit [Fintype Y]
    {P : Table Y D} {g : Y → Option D} {t : X} {A x : Table X D}
    {u : ℕ → Table X D}
    (hs : ∀ n, u (n + 1) = correct P g t A (u n))
    (hx : ∀ z j, Tendsto (fun n => u n z j) atTop (𝓝 (x z j))) :
    correct P g t A x = x := by
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    exact (eventually_ge_atTop a).mono (fun n hn => hn.trans (Nat.le_succ n))
  funext z j
  have hr (w : Y) : Tendsto (fun n => rule t g (u n) z w) atTop
      (𝓝 (rule t g x z w)) := by
    cases hw : g w with
    | none =>
      simp only [rule, hw]
      exact tendsto_const_nhds
    | some i =>
      simpa only [rule, hw] using hx z i
  have hp (w : Y) : Tendsto (fun _ : ℕ => P w j) atTop (𝓝 (P w j)) :=
    tendsto_const_nhds
  have ha : Tendsto (fun _ : ℕ => A z j) atTop (𝓝 (A z j)) :=
    tendsto_const_nhds
  have hsum := finite_sum_limit (Finset.univ : Finset Y)
    (fun w n => (u n z j - rule t g (u n) z w) * P w j)
    (fun w => (x z j - rule t g x z w) * P w j)
    (fun w => ((hx z j).sub (hr w)).mul (hp w))
  have hc : Tendsto (fun n => correct P g t A (u n) z j) atTop
      (𝓝 (correct P g t A x z j)) := ha.add hsum
  have he : (fun n => correct P g t A (u n) z j) =
      (fun n : ℕ => u (n + 1) z j) := by
    funext n
    rw [hs n]
  rw [he] at hc
  have hl : Tendsto (fun n : ℕ => u (n + 1) z j) atTop (𝓝 (x z j)) :=
    (hx z j).comp hshift
  exact tendsto_nhds_unique hc hl

/-- Existence of an exact correction at the fixed finite sample size. -/
lemma correct_fixed [Fintype X] [Fintype Y]
    {P : Table Y D} {g : Y → Option D} {t : X} {A : Table X D}
    (hP : Nonnegative P) (hA : Stochastic A)
    (ht : ∀ j, 0 < A t j) (hg : GoodFor P g A) :
    ∃ x : Table X D, x ∈ simplex A ∧ correct P g t A x = x := by
  let u : ℕ → Table X D := Nat.rec (motive := fun _ => Table X D)
    A (fun _ y => correct P g t A y)
  have hs : ∀ n, u (n + 1) = correct P g t A (u n) := fun _ => rfl
  have hu : ∀ n, u n ∈ simplex A := by
    intro n
    induction n with
    | zero => exact simplex_self hA
    | succ n ih =>
      rw [hs n]
      exact correct_maps hP hA ht hg ih
  obtain ⟨x, hx⟩ := iterate_limit hP hg u hu hs
  exact ⟨x, simplex_limit hu hx, fixed_of_iterate_limit hs hx⟩

/-- The classifier and its correction together give one stochastic kernel
that implements all desired state-conditional laws exactly. -/
lemma GoodFor.dominates [Fintype X] [Fintype Y]
    {P : Table Y D} {g : Y → Option D} {t : X} {A : Table X D}
    (hg : GoodFor P g A) (hP : Stochastic P) (hA : Stochastic A)
    (ht : ∀ j, 0 < A t j) : Dominates P A := by
  obtain ⟨x, hx, he⟩ := correct_fixed hP.1 hA ht hg
  exact dominates_of_correct_eq hP.2 hx he

end Limits

/-- Sufficiency for every finite target with a common positive row. -/
theorem Tests.covers [Fintype D] [Nonempty D] [Fintype Y]
    {ξ : Constraints D} {U : Table Y D} (ht : Tests ξ U)
    (hU : Valid ξ U) (hn : Normalized U) : Covers ξ U := by
  intro X _ _ A hA hna
  obtain ⟨t, hcommon⟩ := hA.common_of_normalized hna
  obtain ⟨n, hg⟩ := classifier_for hU.nonneg hn ht hA
  exact ⟨n, hg.dominates ⟨word_nonnegative hU.nonneg n, word_normalized hn n⟩
    ⟨hA.nonneg, hna⟩ hcommon⟩

theorem universal_iff_tests [Fintype D] [Nonempty D] [Fintype Y]
    {ξ : Constraints D} {U : Table Y D} (hU : Valid ξ U)
    (hn : Normalized U) (b : Bool) : PowerUniversal ξ U b ↔ Tests ξ U :=
  ⟨necessary hU, fun ht => (ht.covers hU hn).powerUniversal b⟩

section Representatives

/-- Composition of two state-independent stochastic kernels. -/
lemma Dominates.trans [Fintype X] [Fintype Y] [Fintype Z]
    {P : Table X D} {Q : Table Y D} {R : Table Z D}
    (h : Dominates P Q) (k : Dominates Q R) : Dominates P R := by
  obtain ⟨K, hK, he⟩ := h
  obtain ⟨L, hL, hf⟩ := k
  refine ⟨fun z x => ∑ y, L z y * K y x, ⟨?_, ?_⟩, ?_⟩
  · intro z x
    exact Finset.sum_nonneg (fun y _ => mul_nonneg (hL.1 z y) (hK.1 y x))
  · intro x
    change (∑ z, ∑ y, L z y * K y x) = 1
    rw [Finset.sum_comm]
    calc
      (∑ y, ∑ z, L z y * K y x) = ∑ y, K y x := by
        refine Finset.sum_congr rfl ?_
        intro y _
        rw [← Finset.sum_mul, hL.2 y, one_mul]
      _ = 1 := hK.2 x
  · intro z i
    calc
      (∑ x, (∑ y, L z y * K y x) * P x i) =
          ∑ x, ∑ y, L z y * (K y x * P x i) := by
        simp only [Finset.sum_mul, mul_assoc]
      _ = ∑ y, ∑ x, L z y * (K y x * P x i) := Finset.sum_comm
      _ = ∑ y, L z y * Q y i := by
        refine Finset.sum_congr rfl ?_
        intro y _
        rw [← Finset.mul_sum, he y i]
      _ = R z i := hf z i

/-- An elementary change of representative embeds all original rows and
fills every remaining row with zeros. Bijections give permutations. -/
structure RowExtension (P : Table X D) (Q : Table Z D) (e : X → Z) : Prop where
  inj : Function.Injective e
  rows : ∀ x, Q (e x) = P x
  pad : ∀ z, (¬ ∃ x, e x = z) → Q z = fun _ => 0

namespace RowExtension

variable {P : Table X D} {Q : Table Z D} {e : X → Z}

lemma permutation (P : Table X D) (f : X ≃ Z) :
    RowExtension P (fun z => P (f.symm z)) f := by
  refine ⟨f.injective, ?_, ?_⟩
  · intro x
    simp
  · intro z hz
    exact (hz ⟨f.symm z, f.apply_symm_apply z⟩).elim

lemma pad_zeros (P : Table X D) (Z : Type) :
    RowExtension P (stack P (fun (_ : Z) (_ : D) => 0)) Sum.inl := by
  refine ⟨fun _ _ he => Sum.inl.inj he, fun _ => rfl, ?_⟩
  rintro (x | z) h
  · exact (h ⟨x, rfl⟩).elim
  · rfl

lemma forall_rows (h : RowExtension P Q e) (C : (D → ℝ) → Prop)
    (h0 : C (fun _ => 0)) : (∀ z, C (Q z)) ↔ ∀ x, C (P x) := by
  constructor
  · intro hq x
    rw [← h.rows x]
    exact hq (e x)
  · intro hp z
    by_cases hz : ∃ x, e x = z
    · obtain ⟨x, rfl⟩ := hz
      rw [h.rows x]
      exact hp x
    · rw [h.pad z hz]
      exact h0

lemma support_iff (h : RowExtension P Q e) (i j : D) :
    SupportLE Q i j ↔ SupportLE P i j :=
  h.forall_rows (fun r => 0 < r i → 0 < r j) (fun ha => ha)

lemma same_iff (h : RowExtension P Q e) (i j : D) :
    SameColumns Q i j ↔ SameColumns P i j :=
  h.forall_rows (fun r => r i = r j) rfl

lemma tests_iff (h : RowExtension P Q e) (ξ : Constraints D) :
    Tests ξ Q ↔ Tests ξ P := by
  unfold Tests
  simp only [h.support_iff, h.same_iff]

lemma valid_iff [Nonempty D] (h : RowExtension P Q e) (ξ : Constraints D) :
    Valid ξ Q ↔ Valid ξ P := by
  have hn : Nonnegative Q ↔ Nonnegative P :=
    h.forall_rows (fun r => ∀ i, 0 ≤ r i) (fun _ => le_rfl)
  have hz : (∀ z i, Q z i = 0) ↔ ∀ x i, P x i = 0 :=
    h.forall_rows (fun r => ∀ i, r i = 0) (fun _ => rfl)
  have hc : (∃ z, ∀ i, 0 < Q z i) ↔ ∃ x, ∀ i, 0 < P x i := by
    constructor
    · rintro ⟨z, hp⟩
      by_cases he : ∃ x, e x = z
      · obtain ⟨x, rfl⟩ := he
        rw [h.rows x] at hp
        exact ⟨x, hp⟩
      · rw [h.pad z he] at hp
        exact ((lt_irrefl (0 : ℝ)) (hp (Classical.choice ‹Nonempty D›))).elim
    · rintro ⟨x, hp⟩
      refine ⟨e x, ?_⟩
      rw [h.rows x]
      exact hp
  constructor
  · intro hq
    exact ⟨hn.mp hq.nonneg, (or_congr hz hc).mp hq.common,
      fun i j hij => (h.support_iff i j).mp (hq.respects i j hij)⟩
  · intro hp
    exact ⟨hn.mpr hp.nonneg, (or_congr hz hc).mpr hp.common,
      fun i j hij => (h.support_iff i j).mpr (hp.respects i j hij)⟩

private def deterministic (f : X → Z) : Table Z X :=
  fun z x => if f x = z then 1 else 0

private lemma deterministic_stochastic [Fintype Z] (f : X → Z) :
    Stochastic (deterministic f) := by
  constructor
  · intro z x
    unfold deterministic
    split <;> norm_num
  · intro x
    simp [deterministic]

lemma forward [Fintype X] [Fintype Z] (h : RowExtension P Q e) :
    Dominates P Q := by
  refine ⟨deterministic e, deterministic_stochastic e, ?_⟩
  intro z i
  by_cases he : ∃ x, e x = z
  · obtain ⟨x, rfl⟩ := he
    rw [Finset.sum_eq_single x]
    · simp [deterministic, h.rows]
    · intro a _ ha
      have hne : e a ≠ e x := fun heq => ha (h.inj heq)
      simp [deterministic, hne]
    · simp
  · rw [h.pad z he]
    refine Finset.sum_eq_zero ?_
    intro x _
    have hne : e x ≠ z := fun hx => he ⟨x, hx⟩
    simp [deterministic, hne]

/-- Padded rows are impossible observations. A stochastic retraction
may send them to an arbitrary row of the original representative. -/
lemma backward [Fintype X] [Fintype Z] [Nonempty X]
    (h : RowExtension P Q e) : Dominates Q P := by
  let r : Z → X := Function.invFun e
  have hr : Function.LeftInverse r e := Function.leftInverse_invFun h.inj
  refine ⟨deterministic r, deterministic_stochastic r, ?_⟩
  intro x i
  rw [Finset.sum_eq_single (e x)]
  · simp [deterministic, hr x, h.rows]
  · intro z _ hz
    by_cases he : ∃ a, e a = z
    · obtain ⟨a, rfl⟩ := he
      have hne : a ≠ x := fun ha => hz (congrArg e ha)
      simp [deterministic, hr a, hne]
    · simp [h.pad z he]
  · simp

lemma normalized_iff [Fintype X] [Fintype Z] (h : RowExtension P Q e) :
    Normalized Q ↔ Normalized P := by
  constructor
  · intro hn i
    rw [← h.forward.column_sum i]
    exact hn i
  · intro hn i
    rw [h.forward.column_sum i]
    exact hn i

lemma dominates_left_iff [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X]
    (h : RowExtension P Q e) (R : Table Y D) :
    Dominates Q R ↔ Dominates P R :=
  ⟨fun hd => h.forward.trans hd, fun hd => h.backward.trans hd⟩

lemma dominates_right_iff [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X]
    (h : RowExtension P Q e) (R : Table Y D) :
    Dominates R Q ↔ Dominates R P :=
  ⟨fun hd => hd.trans h.backward, fun hd => hd.trans h.forward⟩

lemma under_stack {A : Table Y D} {B : Table W D} {f : Y → W}
    (h : RowExtension P Q e) (k : RowExtension A B f) :
    RowExtension (stack P A) (stack Q B) (Sum.map e f) := by
  constructor
  · intro a b
    cases a <;> cases b <;> simp [Sum.map, h.inj.eq_iff, k.inj.eq_iff]
  · rintro (x | y)
    · exact h.rows x
    · exact k.rows y
  · rintro (z | w) hoff
    · apply h.pad z
      rintro ⟨x, hx⟩
      exact hoff ⟨Sum.inl x, congrArg Sum.inl hx⟩
    · apply k.pad w
      rintro ⟨y, hy⟩
      exact hoff ⟨Sum.inr y, congrArg Sum.inr hy⟩

lemma under_tensor {A : Table Y D} {B : Table W D} {f : Y → W}
    (h : RowExtension P Q e) (k : RowExtension A B f) :
    RowExtension (tensor P A) (tensor Q B) (fun p => (e p.1, f p.2)) := by
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ he
    have hx : e x = e x' := congrArg Prod.fst he
    have hy : f y = f y' := congrArg Prod.snd he
    exact Prod.ext (h.inj hx) (k.inj hy)
  · rintro ⟨x, y⟩
    funext i
    change Q (e x) i * B (f y) i = P x i * A y i
    rw [h.rows x, k.rows y]
  · rintro ⟨z, w⟩ hoff
    funext i
    change Q z i * B w i = 0
    by_cases hz : ∃ x, e x = z
    · obtain ⟨x, hx⟩ := hz
      have hw : ¬ ∃ y, f y = w := by
        rintro ⟨y, hy⟩
        exact hoff ⟨(x, y), Prod.ext hx hy⟩
      rw [k.pad w hw, mul_zero]
    · rw [h.pad z hz, zero_mul]

lemma words (h : RowExtension P Q e) (n : ℕ) :
    RowExtension (word P n) (word Q n) (fun w l => e (w l)) := by
  constructor
  · intro u v he
    funext l
    exact h.inj (congrFun he l)
  · intro u
    funext i
    change (∏ l, Q (e (u l)) i) = ∏ l, P (u l) i
    simp only [h.rows]
  · intro v hv
    funext i
    have hm : ∃ l, ¬ ∃ x, e x = v l := by
      by_contra hn
      have ha : ∀ l, ∃ x, e x = v l := by
        intro l
        by_contra hf
        exact hn ⟨l, hf⟩
      exact hv ⟨fun l => Classical.choose (ha l),
        funext (fun l => Classical.choose_spec (ha l))⟩
    obtain ⟨l, hl⟩ := hm
    change (∏ k, Q (v k) i) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    rw [h.pad (v l) hl]

lemma power_iff [Fintype X] [Fintype Z] [Nonempty X]
    (h : RowExtension P Q e) (ξ : Constraints D) (b : Bool) :
    PowerUniversal ξ Q b ↔ PowerUniversal ξ P b := by
  rw [powerUniversal_iff_covers, powerUniversal_iff_covers]
  constructor
  · intro hc T _ _ A hA hn
    obtain ⟨n, hd⟩ := hc T A hA hn
    exact ⟨n, (h.words n).forward.trans hd⟩
  · intro hc T _ _ A hA hn
    obtain ⟨n, hd⟩ := hc T A hA hn
    exact ⟨n, (h.words n).backward.trans hd⟩

end RowExtension

end Representatives

/-- The explicit three cases of the pairwise criterion. Quantification
over ordered pairs also covers the reversed inclusion orientation. -/
def PairwiseTests (ξ : Constraints D) (U : Table Y D) : Prop :=
  ∀ i j, i ≠ j →
    (ξ.rel i j → ¬ ξ.rel j i → SupportLE U i j ∧ ¬ SupportLE U j i) ∧
    (ξ.rel i j → ξ.rel j i →
      SupportLE U i j ∧ SupportLE U j i ∧ ¬ SameColumns U i j) ∧
    (¬ ξ.rel i j → ¬ ξ.rel j i → ¬ SupportLE U i j ∧ ¬ SupportLE U j i)

lemma tests_iff_pairwise {ξ : Constraints D} {U : Table Y D}
    (hU : Valid ξ U) : Tests ξ U ↔ PairwiseTests ξ U := by
  constructor
  · intro ht i j hne
    refine ⟨?_, ?_, ?_⟩
    · intro hij hji
      exact ⟨(ht.1 i j).mpr hij, fun hs => hji ((ht.1 j i).mp hs)⟩
    · intro hij hji
      exact ⟨(ht.1 i j).mpr hij, (ht.1 j i).mpr hji,
        fun he => hne (ht.2 i j he)⟩
    · intro hij hji
      exact ⟨fun hs => hij ((ht.1 i j).mp hs), fun hs => hji ((ht.1 j i).mp hs)⟩
  · intro hp
    have reflect (i j : D) (hs : SupportLE U i j) : ξ.rel i j := by
      by_contra hij
      have hne : i ≠ j := by
        intro he
        subst j
        exact hij (ξ.refl i)
      by_cases hji : ξ.rel j i
      · exact ((hp j i (Ne.symm hne)).1 hji hij).2 hs
      · exact ((hp i j hne).2.2 hij hji).1 hs
    refine ⟨fun i j => ⟨reflect i j, hU.respects i j⟩, ?_⟩
    intro i j he
    by_contra hne
    have hi : SupportLE U i j := by
      intro x hx
      rw [← he x]
      exact hx
    have hj : SupportLE U j i := by
      intro x hx
      rw [he x]
      exact hx
    exact ((hp i j hne).2.1 (reflect i j hi) (reflect j i hj)).2.2 he

/-- The supplied formulation of Conjecture 3.30, attributed to Frits
Verhagen (2026). The constraint preorder is arbitrary. Each nonzero
admissible experiment has a common positive row. The Boolean parameter
selects normalized comparisons or the full arbitrary-mass semiring.
The exponent is existential inside the quantification over comparisons. -/
theorem resolution [Fintype D] [Nonempty D] [Fintype Y]
    (ξ : Constraints D) (U : Table Y D) (hU : Valid ξ U)
    (hn : Normalized U) (normalizedOnly : Bool) :
    PowerUniversal ξ U normalizedOnly ↔ PairwiseTests ξ U :=
  (universal_iff_tests hU hn normalizedOnly).trans (tests_iff_pairwise hU)

#print axioms resolution

end Blackwell

end

