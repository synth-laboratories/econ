import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FE210

open scoped BigOperators
open Finset

/-!
FE-210: Balanced Fair and Efficient Allocation

Complete, self-contained Lean 4.36.0 formalization of the polynomial-time
reduction from `ε`-approximate Hylland–Zeckhauser (HZ) equilibrium to
balanced EF1 + balanced fPO integral allocation, establishing PPAD-hardness of
pseudopolynomial-time balanced EF1 + balanced fPO (including strictly positive
integer valuations via the `3v + 1` shift).
-/

/-! ## Section 1: Core FE-210 Model and `ε`-Hylland–Zeckhauser Equilibrium -/

/-- An indivisible-goods fair division instance with `numAgents` agents,
`numGoods` indivisible goods, and nonnegative integer additive valuations. -/
structure FE210Instance where
  numAgents : ℕ
  numGoods : ℕ
  val : Fin numAgents → Fin numGoods → ℕ

/-- Lower balanced cardinality bound `⌊m / n⌋`. -/
def floorQuota (n m : ℕ) : ℕ := m / n

/-- Upper balanced cardinality bound `⌈m / n⌉` (valid for all `n ≥ 1`, `m ≥ 0`). -/
def ceilQuota (n m : ℕ) : ℕ := (m + n - 1) / n

lemma floorQuota_le_ceilQuota {n m : ℕ} (hn : 0 < n) :
    floorQuota n m ≤ ceilQuota n m := by
  unfold floorQuota ceilQuota
  exact Nat.div_le_div_right (by omega)

lemma ceilQuota_le_floorQuota_add_one {n m : ℕ} (hn : 0 < n) :
    ceilQuota n m ≤ floorQuota n m + 1 := by
  unfold floorQuota ceilQuota
  have h1 : m + n - 1 < (m / n + 2) * n := by
    have hmod := Nat.div_add_mod m n
    have hlt := Nat.mod_lt m hn
    have hmul : (m / n + 2) * n = n * (m / n) + 2 * n := by ring
    omega
  have h2 : (m + n - 1) / n < m / n + 2 := (Nat.div_lt_iff_lt_mul hn).mpr h1
  omega

lemma floorQuota_eq_ceilQuota_of_dvd {n m : ℕ} (hn : 0 < n) (hdvd : n ∣ m) :
    floorQuota n m = ceilQuota n m := by
  rcases hdvd with ⟨k, rfl⟩
  unfold floorQuota ceilQuota
  rw [Nat.mul_div_cancel_left k hn]
  have h1 : n * k + n - 1 = (n - 1) + n * k := by omega
  rw [h1, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega), zero_add]

lemma ceilQuota_exact {n m : ℕ} (hn : 0 < n) :
    ((m : ℝ) / (n : ℝ)) ≤ (ceilQuota n m : ℝ) ∧
    (ceilQuota n m : ℝ) < ((m : ℝ) / (n : ℝ)) + 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold ceilQuota
  constructor
  · rw [div_le_iff₀ hnR]
    have hnat : m ≤ ((m + n - 1) / n) * n := by
      have h := Nat.div_add_mod (m + n - 1) n
      have hlt := Nat.mod_lt (m + n - 1) hn
      have hcomm : ((m + n - 1) / n) * n = n * ((m + n - 1) / n) := Nat.mul_comm _ _
      omega
    exact_mod_cast hnat
  · rw [lt_iff_not_ge]
    intro hge
    have hmul : (m : ℝ) + n ≤ ((m + n - 1) / n : ℕ) * (n : ℝ) := by
      have h1 : (m : ℝ) / n + 1 = ((m : ℝ) + n) / n := by field_simp
      rw [h1, div_le_iff₀ hnR] at hge
      linarith
    have hnat : m + n ≤ ((m + n - 1) / n) * n := by exact_mod_cast hmul
    have hle : ((m + n - 1) / n) * n ≤ m + n - 1 := Nat.div_mul_le_self (m + n - 1) n
    omega

/-- The bundle of goods assigned to agent `i` under an integral allocation `A : Fin m → Fin n`. -/
def bundle {n m : ℕ} (A : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun g => A g = i)

/-- Additive value of a bundle `S` to agent `i`. -/
def valOf {n m : ℕ} (v : Fin n → Fin m → ℕ) (i : Fin n) (S : Finset (Fin m)) : ℕ :=
  ∑ g ∈ S, v i g

/-- An integral allocation `A : Fin m → Fin n` is balanced if every agent receives
between `⌊m / n⌋` and `⌈m / n⌉` goods. -/
def IsBalanced {n m : ℕ} (A : Fin m → Fin n) : Prop :=
  ∀ i : Fin n, floorQuota n m ≤ (bundle A i).card ∧ (bundle A i).card ≤ ceilQuota n m

/-- An integral allocation `A` is EF1 if for every pair of agents `i, j`, there exists
a sub-bundle `S ⊆ bundle A j` obtained by removing at most one good such that
agent `i` weakly prefers her own bundle to `S`. -/
def IsEF1 {n m : ℕ} (v : Fin n → Fin m → ℕ) (A : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, ∃ S : Finset (Fin m),
    S ⊆ bundle A j ∧ (bundle A j \ S).card ≤ 1 ∧
      valOf v i S ≤ valOf v i (bundle A i)

/-- Standard good-removal formulation of EF1, equivalent to `IsEF1`. -/
lemma isEF1_iff_erase {n m : ℕ} (v : Fin n → Fin m → ℕ) (A : Fin m → Fin n) :
    IsEF1 v A ↔ ∀ i j : Fin n, (bundle A j).Nonempty →
      ∃ g ∈ bundle A j, valOf v i ((bundle A j).erase g) ≤ valOf v i (bundle A i) := by
  constructor
  · intro h i j hne
    obtain ⟨S, hSsub, hcard, hval⟩ := h i j
    rcases Finset.eq_empty_or_nonempty (bundle A j \ S) with hemp | ⟨g, hg⟩
    · have heq : S = bundle A j := Finset.Subset.antisymm hSsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rcases hne with ⟨g0, hg0⟩
      refine ⟨g0, hg0, le_trans ?_ (heq ▸ hval)⟩
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset g0 (bundle A j))
    · have hgB : g ∈ bundle A j := (Finset.mem_sdiff.mp hg).1
      have hsub : (bundle A j).erase g ⊆ S := by
        intro x hx
        by_contra hxS
        have hxDiff : x ∈ bundle A j \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx, hxS⟩
        have hne_xg : x ≠ g := Finset.ne_of_mem_erase hx
        have hpair : ({x, g} : Finset (Fin m)) ⊆ bundle A j \ S := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have h2 : 2 ≤ (bundle A j \ S).card := by
          calc 2 = ({x, g} : Finset (Fin m)).card := (Finset.card_pair hne_xg).symm
            _ ≤ (bundle A j \ S).card := Finset.card_le_card hpair
        omega
      refine ⟨g, hgB, le_trans ?_ hval⟩
      exact Finset.sum_le_sum_of_subset hsub
  · intro h i j
    rcases Finset.eq_empty_or_nonempty (bundle A j) with hemp | hne
    · refine ⟨∅, Finset.empty_subset _, by simp [hemp], by simp [valOf]⟩
    · obtain ⟨g, hg, hval⟩ := h i j hne
      refine ⟨(bundle A j).erase g, Finset.erase_subset g _, ?_, hval⟩
      have hsdiff : bundle A j \ (bundle A j).erase g = {g} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hnot⟩; by_contra hne'; exact hnot ⟨hne', hx⟩
        · rintro rfl; exact ⟨hg, fun h' => h'.1 rfl⟩
      rw [hsdiff, Finset.card_singleton]

/-- Fractional utility of agent `i` under fractional allocation `x : Fin n → Fin m → ℝ`. -/
def fracVal {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) (x : Fin n → Fin m → ℝ) : ℝ :=
  ∑ g : Fin m, v i g * x i g

/-- A fractional allocation `x : Fin n → Fin m → ℝ` lies in the balanced allocation
polytope `F_bal` with floor and ceiling constraints on total shares per agent. -/
def IsFracBalanced {n m : ℕ} (x : Fin n → Fin m → ℝ) : Prop :=
  (∀ i g, 0 ≤ x i g) ∧
  (∀ g : Fin m, ∑ i : Fin n, x i g = 1) ∧
  (∀ i : Fin n, (floorQuota n m : ℝ) ≤ ∑ g : Fin m, x i g ∧
                ∑ g : Fin m, x i g ≤ (ceilQuota n m : ℝ))

/-- Indicator fractional allocation associated to an integral allocation `A : Fin m → Fin n`. -/
def allocToFrac {n m : ℕ} (A : Fin m → Fin n) : Fin n → Fin m → ℝ :=
  fun i g => if A g = i then 1 else 0

lemma sum_allocToFrac_good {n m : ℕ} (A : Fin m → Fin n) (g : Fin m) :
    ∑ i : Fin n, allocToFrac A i g = 1 := by
  simp [allocToFrac]

lemma sum_allocToFrac_agent {n m : ℕ} (A : Fin m → Fin n) (i : Fin n) :
    ∑ g : Fin m, allocToFrac A i g = ((bundle A i).card : ℝ) := by
  simp [allocToFrac, bundle, Finset.sum_boole]

lemma fracVal_allocToFrac {n m : ℕ} (v : Fin n → Fin m → ℕ) (A : Fin m → Fin n) (i : Fin n) :
    fracVal (fun k g => (v k g : ℝ)) i (allocToFrac A) = (valOf v i (bundle A i) : ℝ) := by
  unfold fracVal valOf allocToFrac bundle
  rw [Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

lemma isFracBalanced_allocToFrac {n m : ℕ} {A : Fin m → Fin n} (hbal : IsBalanced A) :
    IsFracBalanced (allocToFrac A) := by
  refine ⟨fun i g => by unfold allocToFrac; split_ifs <;> norm_num,
    sum_allocToFrac_good A, fun i => ?_⟩
  rw [sum_allocToFrac_agent]
  exact ⟨by exact_mod_cast (hbal i).1, by exact_mod_cast (hbal i).2⟩

/-- Fractional balanced Pareto optimality over `F_bal`. -/
def IsFracBalancedFPO {n m : ℕ} (v : Fin n → Fin m → ℝ) (x : Fin n → Fin m → ℝ) : Prop :=
  IsFracBalanced x ∧
  ¬ ∃ y : Fin n → Fin m → ℝ,
      IsFracBalanced y ∧
      (∀ i : Fin n, fracVal v i x ≤ fracVal v i y) ∧
      (∃ i : Fin n, fracVal v i x < fracVal v i y)

/-- An integral allocation `A` is balanced fPO if it is balanced and no fractional
balanced allocation Pareto-dominates it. -/
def IsBalancedFPO {n m : ℕ} (v : Fin n → Fin m → ℕ) (A : Fin m → Fin n) : Prop :=
  IsBalanced A ∧ IsFracBalancedFPO (fun i g => (v i g : ℝ)) (allocToFrac A)

/-- Exact five defining conditions of an `ε`-approximate Hylland–Zeckhauser equilibrium
(Chen, Chen, Peng, and Yannakakis, SODA 2022, Definition 1):
1. Unit supply (`∑_i x̂_{i,g} = 1`),
2. Unit demand (`∑_g x̂_{i,g} = 1`),
3. Price nonnegativity and exact normalization (`p ≥ 0` and `min_g p_g = 0`),
4. Approximate budget (`p · x̂_i ≤ 1 + ε`),
5. Approximate utility optimality (`u_i · x̂_i ≥ u_i · y - ε` for all affordable `y ∈ Δ(G)`). -/
def IsApproxHZEquilibrium {n : ℕ} (u0 : Fin n → Fin n → ℕ) (ε : ℝ)
    (xHat : Fin n → Fin n → ℝ) (pHZ : Fin n → ℝ) : Prop :=
  (∀ i g, 0 ≤ xHat i g) ∧
  (∀ g : Fin n, ∑ i : Fin n, xHat i g = 1) ∧
  (∀ i : Fin n, ∑ g : Fin n, xHat i g = 1) ∧
  (∀ g : Fin n, 0 ≤ pHZ g) ∧
  (∃ g0 : Fin n, pHZ g0 = 0) ∧
  (∀ i : Fin n, ∑ g : Fin n, pHZ g * xHat i g ≤ 1 + ε) ∧
  (∀ i : Fin n, ∀ y : Fin n → ℝ,
    (∀ g, 0 ≤ y g) →
    (∑ g : Fin n, y g = 1) →
    (∑ g : Fin n, pHZ g * y g ≤ 1) →
    (∑ g : Fin n, (u0 i g : ℝ) * y g) - ε ≤ ∑ g : Fin n, (u0 i g : ℝ) * xHat i g)

/-! ## Section 2: Self-Contained Algebraic Farkas Lemma and Balanced fPO Duality -/

section LinearDuality

/-- Fourier–Motzkin Theorem of the Alternative on `Fin n → ℝ`:
every finite system of linear inequalities `A x ≥ b` either has a solution `x`
or admits a nonnegative certificate `u ≥ 0` with `uᵀ A = 0` and `uᵀ b > 0`. -/
theorem theorem_of_alternative :
    ∀ {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
      (A : I → Fin n → ℝ) (b : I → ℝ),
      (∃ x : Fin n → ℝ, ∀ i : I, b i ≤ ∑ j : Fin n, A i j * x j) ∨
      (∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ j : Fin n, ∑ i : I, u i * A i j = 0) ∧
        0 < ∑ i : I, u i * b i)
  | 0, I, _, _, A, b => by
      by_cases h : ∀ i : I, b i ≤ 0
      · left; exact ⟨Fin.elim0, fun i => by simpa using h i⟩
      · right
        push Not at h
        rcases h with ⟨i0, hi0⟩
        refine ⟨fun i => if i = i0 then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num,
          fun j => Fin.elim0 j, ?_⟩
        simpa using hi0
  | n + 1, I, _, _, A, b => by
      let a : I → ℝ := fun i => A i (Fin.last n)
      let A' : I ⊕ (I × I) → Fin n → ℝ
        | Sum.inl i, j => if a i = 0 then A i j.castSucc else 0
        | Sum.inr (p, q), j =>
            if 0 < a p ∧ a q < 0 then (-a q) * A p j.castSucc + a p * A q j.castSucc else 0
      let b' : I ⊕ (I × I) → ℝ
        | Sum.inl i => if a i = 0 then b i else 0
        | Sum.inr (p, q) =>
            if 0 < a p ∧ a q < 0 then (-a q) * b p + a p * b q else 0
      rcases theorem_of_alternative A' b' with ⟨x', hx'⟩ | ⟨u', hu'_nn, hu'_zero, hu'_pos⟩
      · -- Case 1: Extend projected solution `x'` to `Fin.snoc x' t`.
        left
        let r : I → ℝ := fun i => ∑ j : Fin n, A i j.castSucc * x' j
        let P : Finset I := Finset.univ.filter (fun i => 0 < a i)
        let N : Finset I := Finset.univ.filter (fun i => a i < 0)
        have hPN : ∀ p ∈ P, ∀ q ∈ N, (b p - r p) / a p ≤ (b q - r q) / a q := by
          intro p hp q hq
          have hap : 0 < a p := (Finset.mem_filter.mp hp).2
          have haq : a q < 0 := (Finset.mem_filter.mp hq).2
          have hineq := hx' (Sum.inr (p, q))
          simp only [b', A', hap, haq, and_self, ↓reduceIte] at hineq
          have hsum : ∑ j : Fin n, ((-a q) * A p j.castSucc + a p * A q j.castSucc) * x' j =
              (-a q) * r p + a p * r q := by
            simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, r]
          rw [hsum] at hineq
          have hmul : (b p - r p) * (-a q) ≤ (r q - b q) * a p := by linarith
          have hdiv : (b p - r p) / a p ≤ (r q - b q) / (-a q) := by
            rw [div_le_div_iff₀ hap (by linarith : 0 < -a q)]
            linarith
          have hneg : (r q - b q) / (-a q) = (b q - r q) / a q := by
            field_simp [haq.ne]
            ring
          linarith
        have ht_exists : ∃ t : ℝ,
            (∀ p ∈ P, (b p - r p) / a p ≤ t) ∧ (∀ q ∈ N, t ≤ (b q - r q) / a q) := by
          by_cases hP : P.Nonempty
          · let t := P.sup' hP (fun p => (b p - r p) / a p)
            refine ⟨t, fun p hp => Finset.le_sup' (f := fun p => (b p - r p) / a p) hp,
              fun q hq => Finset.sup'_le hP _ (fun p hp => hPN p hp q hq)⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hP
            by_cases hN : N.Nonempty
            · let t := N.inf' hN (fun q => (b q - r q) / a q)
              refine ⟨t, fun p hp => by simp [hP] at hp,
                fun q hq => Finset.inf'_le (f := fun q => (b q - r q) / a q) hq⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hN
              exact ⟨0, fun p hp => by simp [hP] at hp, fun q hq => by simp [hN] at hq⟩
        rcases ht_exists with ⟨t, htP, htN⟩
        refine ⟨Fin.snoc x' t, fun i => ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        change b i ≤ r i + a i * t
        rcases lt_trichotomy (a i) 0 with hlt | heq | hgt
        · have hle := htN i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
          have hmul : (b i - r i) ≤ a i * t := by
            have := (mul_le_mul_of_nonpos_left hle hlt.le)
            rwa [mul_div_cancel₀ _ hlt.ne] at this
          linarith
        · have hineq := hx' (Sum.inl i)
          simp only [b', A', heq, ↓reduceIte] at hineq
          simp only [heq, zero_mul, add_zero]
          exact hineq
        · have hle := htP i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
          have hmul : b i - r i ≤ a i * t := by
            have := mul_le_mul_of_nonneg_left hle hgt.le
            rwa [mul_div_cancel₀ _ hgt.ne'] at this
          linarith
      · -- Case 2: Lift certificate `u'` from projected system back to `I`.
        right
        let u : I → ℝ := fun i =>
          (if a i = 0 then u' (Sum.inl i) else 0) +
          (if 0 < a i then ∑ q : I, if a q < 0 then u' (Sum.inr (i, q)) * (-a q) else 0 else 0) +
          (if a i < 0 then ∑ p : I, if 0 < a p then u' (Sum.inr (p, i)) * a p else 0 else 0)
        have hu_nn : ∀ i, 0 ≤ u i := by
          intro i
          refine add_nonneg (add_nonneg ?_ ?_) ?_
          · split_ifs
            · exact hu'_nn (Sum.inl i)
            · exact le_rfl
          · split_ifs
            · exact Finset.sum_nonneg fun q _ => by
                split_ifs with hq
                · exact mul_nonneg (hu'_nn _) (by linarith)
                · exact le_rfl
            · exact le_rfl
          · split_ifs
            · exact Finset.sum_nonneg fun p _ => by
                split_ifs with hp
                · exact mul_nonneg (hu'_nn _) hp.le
                · exact le_rfl
            · exact le_rfl
        have hLift : ∀ f : I → ℝ,
            ∑ i : I, u i * f i =
            (∑ i : I, if a i = 0 then u' (Sum.inl i) * f i else 0) +
            ∑ p : I, ∑ q : I,
              if 0 < a p ∧ a q < 0 then
                u' (Sum.inr (p, q)) * ((-a q) * f p + a p * f q)
              else 0 := by
          intro f
          have hsplit : ∑ i : I, u i * f i =
              (∑ i : I, (if a i = 0 then u' (Sum.inl i) else 0) * f i) +
              (∑ i : I, (if 0 < a i then ∑ q : I, if a q < 0 then u' (Sum.inr (i, q)) * (-a q) else 0 else 0) * f i) +
              (∑ i : I, (if a i < 0 then ∑ p : I, if 0 < a p then u' (Sum.inr (p, i)) * a p else 0 else 0) * f i) := by
            simp only [u, add_mul, Finset.sum_add_distrib]
          rw [hsplit]
          have h1 : (∑ i : I, (if a i = 0 then u' (Sum.inl i) else 0) * f i) =
              ∑ i : I, if a i = 0 then u' (Sum.inl i) * f i else 0 := by
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
          have h2 : (∑ i : I, (if 0 < a i then ∑ q : I, if a q < 0 then u' (Sum.inr (i, q)) * (-a q) else 0 else 0) * f i) =
              ∑ p : I, ∑ q : I, if 0 < a p ∧ a q < 0 then u' (Sum.inr (p, q)) * ((-a q) * f p) else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : 0 < a p
            · simp only [hp, ↓reduceIte, true_and, Finset.sum_mul]
              refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
            · simp [hp]
          have h3 : (∑ i : I, (if a i < 0 then ∑ p : I, if 0 < a p then u' (Sum.inr (p, i)) * a p else 0 else 0) * f i) =
              ∑ p : I, ∑ q : I, if 0 < a p ∧ a q < 0 then u' (Sum.inr (p, q)) * (a p * f q) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : a q < 0
            · simp only [hq, ↓reduceIte, and_true, Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
            · simp [hq]
          rw [h1, h2, h3, add_assoc]
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> ring
        have hLift' : ∀ (f : I → ℝ) (g : I ⊕ (I × I) → ℝ),
            (∀ i, g (Sum.inl i) = if a i = 0 then f i else 0) →
            (∀ p q, g (Sum.inr (p, q)) = if 0 < a p ∧ a q < 0 then (-a q) * f p + a p * f q else 0) →
            ∑ i : I, u i * f i = ∑ idx : I ⊕ (I × I), u' idx * g idx := by
          intro f g hgl hgr
          rw [hLift f, Fintype.sum_sum_type, Fintype.sum_prod_type]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => by rw [hgl i]; split_ifs <;> simp
          · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
              rw [hgr p q]; split_ifs <;> simp
        refine ⟨u, hu_nn, fun j => ?_, ?_⟩
        · refine Fin.lastCases ?_ ?_ j
          · rw [hLift a]
            have hz1 : (∑ i : I, if a i = 0 then u' (Sum.inl i) * a i else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => by split_ifs with h <;> simp [h]
            have hz2 : (∑ p : I, ∑ q : I,
                if 0 < a p ∧ a q < 0 then u' (Sum.inr (p, q)) * ((-a q) * a p + a p * a q) else 0) = 0 :=
              Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by split_ifs <;> ring
            linarith
          · intro j'
            rw [hLift' (fun i => A i j'.castSucc) (fun idx => A' idx j') (fun _ => rfl) (fun _ _ => rfl)]
            exact hu'_zero j'
        · rw [hLift' b b' (fun _ => rfl) (fun _ _ => rfl)]
          exact hu'_pos

/-- Objective-bound Farkas Lemma: if `A x ≥ b` is feasible and implies `⟨c, x⟩ ≥ d`,
then there exists `u ≥ 0` with `uᵀ A = c` and `⟨u, b⟩ ≥ d`. -/
theorem farkas_lemma {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → Fin n → ℝ) (b : I → ℝ) (c : Fin n → ℝ) (d : ℝ)
    (hfeas : ∃ x0 : Fin n → ℝ, ∀ i : I, b i ≤ ∑ j : Fin n, A i j * x0 j)
    (hbound : ∀ x : Fin n → ℝ, (∀ i : I, b i ≤ ∑ j : Fin n, A i j * x j) →
      d ≤ ∑ j : Fin n, c j * x j) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧
      (∀ j : Fin n, ∑ i : I, u i * A i j = c j) ∧
      d ≤ ∑ i : I, u i * b i := by
  let Aaug : I ⊕ Bool → Fin (n + 1) → ℝ
    | Sum.inl i, j => Fin.lastCases (-b i) (fun j' => A i j') j
    | Sum.inr false, j => Fin.lastCases 1 (fun _ => 0) j
    | Sum.inr true, j => Fin.lastCases d (fun j' => -c j') j
  let baug : I ⊕ Bool → ℝ
    | Sum.inl _ => 0
    | Sum.inr false => 0
    | Sum.inr true => 1
  rcases theorem_of_alternative Aaug baug with ⟨xt, hxt⟩ | ⟨u', hu'_nn, hu'_zero, hu'_pos⟩
  · exfalso
    let x : Fin n → ℝ := fun j => xt j.castSucc
    let t : ℝ := xt (Fin.last n)
    have ht_nn : 0 ≤ t := by
      have h := hxt (Sum.inr false)
      rw [Fin.sum_univ_castSucc] at h
      simpa [Aaug, baug, t] using h
    have hcx : (∑ j : Fin n, c j * x j) + 1 ≤ d * t := by
      have h := hxt (Sum.inr true)
      rw [Fin.sum_univ_castSucc] at h
      simp only [Aaug, baug, Fin.lastCases_castSucc, Fin.lastCases_last, neg_mul,
        Finset.sum_neg_distrib] at h
      linarith
    have hAx : ∀ i : I, b i * t ≤ ∑ j : Fin n, A i j * x j := by
      intro i
      have h := hxt (Sum.inl i)
      rw [Fin.sum_univ_castSucc] at h
      simp only [Aaug, baug, Fin.lastCases_castSucc, Fin.lastCases_last] at h
      linarith
    rcases lt_or_eq_of_le ht_nn with ht_pos | ht_zero
    · let y : Fin n → ℝ := fun j => x j / t
      have hy_feas : ∀ i : I, b i ≤ ∑ j : Fin n, A i j * y j := by
        intro i
        have h1 : ∑ j : Fin n, A i j * y j = (∑ j : Fin n, A i j * x j) / t := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by simp [y]; ring
        rw [h1, le_div_iff₀ ht_pos]
        exact hAx i
      have hbd := hbound y hy_feas
      have hcy : ∑ j : Fin n, c j * y j = (∑ j : Fin n, c j * x j) / t := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by simp [y]; ring
      rw [hcy, le_div_iff₀ ht_pos] at hbd
      linarith
    · rcases hfeas with ⟨x0, hx0⟩
      have hcx_le : ∑ j : Fin n, c j * x j ≤ -1 := by rw [← ht_zero] at hcx; linarith
      have hAx_nn : ∀ i : I, 0 ≤ ∑ j : Fin n, A i j * x j := fun i => by
        have h := hAx i; rw [← ht_zero, mul_zero] at h; exact h
      let lam : ℝ := |∑ j : Fin n, c j * x0 j| + |d| + 1
      have hlam_pos : 0 < lam := by positivity
      let y : Fin n → ℝ := fun j => x0 j + lam * x j
      have hy_feas : ∀ i : I, b i ≤ ∑ j : Fin n, A i j * y j := by
        intro i
        have hsum : ∑ j : Fin n, A i j * y j =
            (∑ j : Fin n, A i j * x0 j) + lam * (∑ j : Fin n, A i j * x j) := by
          simp only [y, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]
        have := mul_nonneg hlam_pos.le (hAx_nn i)
        linarith [hx0 i]
      have hbd := hbound y hy_feas
      have hcy : ∑ j : Fin n, c j * y j =
          (∑ j : Fin n, c j * x0 j) + lam * (∑ j : Fin n, c j * x j) := by
        simp only [y, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hcy] at hbd
      have hmul : lam * (∑ j : Fin n, c j * x j) ≤ -lam := by nlinarith
      have hle1 : ∑ j : Fin n, c j * x0 j ≤ |∑ j : Fin n, c j * x0 j| := le_abs_self _
      have hle2 : -d ≤ |d| := neg_le_abs d
      linarith
  · have hβ_pos : 0 < u' (Sum.inr true) := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool] at hu'_pos
      simpa [baug] using hu'_pos
    set β := u' (Sum.inr true)
    refine ⟨fun i => u' (Sum.inl i) / β, fun i => div_nonneg (hu'_nn _) hβ_pos.le,
      fun j' => ?_, ?_⟩
    · have hj := hu'_zero j'.castSucc
      rw [Fintype.sum_sum_type, Fintype.sum_bool] at hj
      simp only [Aaug, Fin.lastCases_castSucc, mul_zero, mul_neg, add_zero] at hj
      have hsum : ∑ i : I, u' (Sum.inl i) / β * A i j' =
          (∑ i : I, u' (Sum.inl i) * A i j') / β := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, div_eq_iff hβ_pos.ne']
      linarith
    · have hl := hu'_zero (Fin.last n)
      rw [Fintype.sum_sum_type, Fintype.sum_bool] at hl
      simp only [Aaug, Fin.lastCases_last, mul_neg, Finset.sum_neg_distrib, mul_one] at hl
      have hsum : ∑ i : I, u' (Sum.inl i) / β * b i =
          (∑ i : I, u' (Sum.inl i) * b i) / β := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, le_div_iff₀ hβ_pos]
      have hnn := hu'_nn (Sum.inr false)
      linarith

/-- General transportation-polytope fPO duality (simultaneously proves Theorem 5(1)
for general balanced allocations and Theorem 2(2) for type-level markets). -/
theorem transportation_fpo_dual
    {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (lo hi : ι → ℝ) (S : τ → ℝ) (u : ι → τ → ℝ) (x : ι → τ → ℝ)
    (hx_nn : ∀ i t, 0 ≤ x i t)
    (hx_sup : ∀ t, ∑ i : ι, x i t = S t)
    (hx_lo : ∀ i, lo i ≤ ∑ t : τ, x i t)
    (hx_hi : ∀ i, ∑ t : τ, x i t ≤ hi i)
    (hfpo : ¬ ∃ y : ι → τ → ℝ,
      (∀ i t, 0 ≤ y i t) ∧
      (∀ t, ∑ i : ι, y i t = S t) ∧
      (∀ i, lo i ≤ ∑ t : τ, y i t) ∧
      (∀ i, ∑ t : τ, y i t ≤ hi i) ∧
      (∀ i, ∑ t : τ, u i t * x i t ≤ ∑ t : τ, u i t * y i t) ∧
      (∃ i, ∑ t : τ, u i t * x i t < ∑ t : τ, u i t * y i t)) :
    ∃ (w : ι → ℝ) (p : τ → ℝ) (α : ι → ℝ),
      (∀ i, 1 ≤ w i) ∧
      (∀ i t, w i * u i t ≤ p t + α i) ∧
      (∀ i t, 0 < x i t → w i * u i t = p t + α i) ∧
      (∀ i, ∑ t : τ, x i t < hi i → α i ≤ 0) ∧
      (∀ i, lo i < ∑ t : τ, x i t → 0 ≤ α i) := by
  let e : (ι × τ) ≃ Fin (Fintype.card (ι × τ)) := Fintype.equivFin (ι × τ)
  let Nvar := Fintype.card (ι × τ)
  -- Row index: nonneg (ι × τ), lo (ι), hi (ι), sup+ (τ), sup- (τ), util (ι)
  let Row := (ι × τ) ⊕ ((ι ⊕ ι) ⊕ (τ ⊕ (τ ⊕ ι)))
  let A : Row → Fin Nvar → ℝ := fun row col =>
    let pair := e.symm col
    match row with
    | Sum.inl it => if pair = it then 1 else 0
    | Sum.inr (Sum.inl (Sum.inl i)) => if pair.1 = i then 1 else 0
    | Sum.inr (Sum.inl (Sum.inr i)) => if pair.1 = i then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl t)) => if pair.2 = t then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => if pair.2 = t then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => if pair.1 = i then u i pair.2 else 0
  let b : Row → ℝ := fun row =>
    match row with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl (Sum.inl i)) => lo i
    | Sum.inr (Sum.inl (Sum.inr i)) => -hi i
    | Sum.inr (Sum.inr (Sum.inl t)) => S t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => -S t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => ∑ t : τ, u i t * x i t
  let c : Fin Nvar → ℝ := fun col => -u (e.symm col).1 (e.symm col).2
  let d : ℝ := -∑ i : ι, ∑ t : τ, u i t * x i t
  -- Helper: reindex sum over `Fin Nvar` to `ι × τ`
  have sum_fin_eq : ∀ f : (ι × τ) → ℝ,
      ∑ col : Fin Nvar, f (e.symm col) = ∑ i : ι, ∑ t : τ, f (i, t) := by
    intro f
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  -- Evaluation of each row on any `y : ι → τ → ℝ` via `yv col = y (e.symm col).1 (e.symm col).2`
  have row_eval : ∀ (y : ι → τ → ℝ),
      let yv : Fin Nvar → ℝ := fun col => y (e.symm col).1 (e.symm col).2
      (∀ it, ∑ col, A (Sum.inl it) col * yv col = y it.1 it.2) ∧
      (∀ i, ∑ col, A (Sum.inr (Sum.inl (Sum.inl i))) col * yv col = ∑ t, y i t) ∧
      (∀ i, ∑ col, A (Sum.inr (Sum.inl (Sum.inr i))) col * yv col = -∑ t, y i t) ∧
      (∀ t, ∑ col, A (Sum.inr (Sum.inr (Sum.inl t))) col * yv col = ∑ i, y i t) ∧
      (∀ t, ∑ col, A (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) col * yv col = -∑ i, y i t) ∧
      (∀ i, ∑ col, A (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) col * yv col = ∑ t, u i t * y i t) := by
    intro y
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro it
      change ∑ col : Fin Nvar, (if e.symm col = it then (1 : ℝ) else 0) * y (e.symm col).1 (e.symm col).2 = _
      rw [sum_fin_eq (fun p => (if p = it then (1 : ℝ) else 0) * y p.1 p.2)]
      rw [← Fintype.sum_prod_type']
      simp
    · intro i
      change ∑ col : Fin Nvar, (if (e.symm col).1 = i then (1 : ℝ) else 0) * y (e.symm col).1 (e.symm col).2 = _
      rw [sum_fin_eq (fun p => (if p.1 = i then (1 : ℝ) else 0) * y p.1 p.2)]
      simp
    · intro i
      change ∑ col : Fin Nvar, (if (e.symm col).1 = i then (-1 : ℝ) else 0) * y (e.symm col).1 (e.symm col).2 = _
      rw [sum_fin_eq (fun p => (if p.1 = i then (-1 : ℝ) else 0) * y p.1 p.2)]
      simp [Finset.sum_neg_distrib]
    · intro t
      change ∑ col : Fin Nvar, (if (e.symm col).2 = t then (1 : ℝ) else 0) * y (e.symm col).1 (e.symm col).2 = _
      rw [sum_fin_eq (fun p => (if p.2 = t then (1 : ℝ) else 0) * y p.1 p.2)]
      simp
    · intro t
      change ∑ col : Fin Nvar, (if (e.symm col).2 = t then (-1 : ℝ) else 0) * y (e.symm col).1 (e.symm col).2 = _
      rw [sum_fin_eq (fun p => (if p.2 = t then (-1 : ℝ) else 0) * y p.1 p.2)]
      simp [Finset.sum_neg_distrib]
    · intro i
      change ∑ col : Fin Nvar, (if (e.symm col).1 = i then u i (e.symm col).2 else 0) * y (e.symm col).1 (e.symm col).2 = _
      rw [sum_fin_eq (fun p => (if p.1 = i then u i p.2 else 0) * y p.1 p.2)]
      simp
  have hfeas : ∃ x0 : Fin Nvar → ℝ, ∀ row : Row, b row ≤ ∑ col : Fin Nvar, A row col * x0 col := by
    refine ⟨fun col => x (e.symm col).1 (e.symm col).2, fun row => ?_⟩
    have hre := row_eval x
    rcases row with it | ((i | i) | (t | (t | i)))
    · rw [hre.1 it]; exact hx_nn it.1 it.2
    · rw [hre.2.1 i]; exact hx_lo i
    · rw [hre.2.2.1 i]; linarith [hx_hi i]
    · rw [hre.2.2.2.1 t]; exact (hx_sup t).ge
    · rw [hre.2.2.2.2.1 t]; linarith [hx_sup t]
    · rw [hre.2.2.2.2.2 i]
  have hbound : ∀ yv : Fin Nvar → ℝ,
      (∀ row : Row, b row ≤ ∑ col : Fin Nvar, A row col * yv col) →
      d ≤ ∑ col : Fin Nvar, c col * yv col := by
    intro yv hyv
    let y : ι → τ → ℝ := fun i t => yv (e (i, t))
    have hyv_eq : ∀ col, y (e.symm col).1 (e.symm col).2 = yv col := fun col => by simp [y]
    have hre := row_eval y
    have hy_nn : ∀ i t, 0 ≤ y i t := fun i t => by
      have h := hyv (Sum.inl (i, t))
      simp only [← hyv_eq] at h
      rw [hre.1 (i, t)] at h; exact h
    have hy_lo : ∀ i, lo i ≤ ∑ t, y i t := fun i => by
      have h := hyv (Sum.inr (Sum.inl (Sum.inl i)))
      simp only [← hyv_eq] at h
      rw [hre.2.1 i] at h; exact h
    have hy_hi : ∀ i, ∑ t, y i t ≤ hi i := fun i => by
      have h := hyv (Sum.inr (Sum.inl (Sum.inr i)))
      simp only [← hyv_eq] at h
      rw [hre.2.2.1 i] at h; linarith
    have hy_sup : ∀ t, ∑ i, y i t = S t := fun t => by
      have h1 := hyv (Sum.inr (Sum.inr (Sum.inl t)))
      have h2 := hyv (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))
      simp only [← hyv_eq] at h1 h2
      rw [hre.2.2.2.1 t] at h1; rw [hre.2.2.2.2.1 t] at h2
      linarith
    have hy_u : ∀ i, ∑ t, u i t * x i t ≤ ∑ t, u i t * y i t := fun i => by
      have h := hyv (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
      simp only [← hyv_eq] at h
      rw [hre.2.2.2.2.2 i] at h; exact h
    have hsum_cy : ∑ col : Fin Nvar, c col * yv col = -∑ i : ι, ∑ t : τ, u i t * y i t := by
      have h1 : ∑ col : Fin Nvar, c col * yv col =
          ∑ col : Fin Nvar, -u (e.symm col).1 (e.symm col).2 * y (e.symm col).1 (e.symm col).2 :=
        Finset.sum_congr rfl fun col _ => by rw [hyv_eq col]
      rw [h1, sum_fin_eq (fun p => -u p.1 p.2 * y p.1 p.2)]
      simp [neg_mul, Finset.sum_neg_distrib]
    rw [hsum_cy]
    change -∑ i : ι, ∑ t : τ, u i t * x i t ≤ -∑ i : ι, ∑ t : τ, u i t * y i t
    by_contra hlt
    push Not at hlt
    have hstrict : ∑ i : ι, ∑ t : τ, u i t * x i t < ∑ i : ι, ∑ t : τ, u i t * y i t := by linarith
    have hex : ∃ i : ι, ∑ t : τ, u i t * x i t < ∑ t : τ, u i t * y i t := by
      by_contra hall
      push Not at hall
      have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hall i
      linarith
    exact hfpo ⟨y, hy_nn, hy_sup, hy_lo, hy_hi, hy_u, hex⟩
  obtain ⟨mu, hmu_nn, hmu_col, hmu_rhs⟩ := farkas_lemma A b c d hfeas hbound
  let sig : ι → τ → ℝ := fun i t => mu (Sum.inl (i, t))
  let gam : ι → ℝ := fun i => mu (Sum.inr (Sum.inl (Sum.inl i)))
  let bet : ι → ℝ := fun i => mu (Sum.inr (Sum.inl (Sum.inr i)))
  let pPos : τ → ℝ := fun t => mu (Sum.inr (Sum.inr (Sum.inl t)))
  let pNeg : τ → ℝ := fun t => mu (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))
  let lam : ι → ℝ := fun i => mu (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  let w : ι → ℝ := fun i => 1 + lam i
  let p : τ → ℝ := fun t => pNeg t - pPos t
  let α : ι → ℝ := fun i => bet i - gam i
  have hcol_eq : ∀ i t, sig i t + (gam i - bet i) + (pPos t - pNeg t) + lam i * u i t = -u i t := by
    intro i t
    have h := hmu_col (e (i, t))
    dsimp only [Row] at h
    simp only [Fintype.sum_sum_type, A, c, Equiv.symm_apply_apply] at h
    simp only [mul_ite, mul_one, mul_zero, mul_neg] at h
    have hpair : (∑ x : ι × τ, if (i, t) = x then mu (Sum.inl x) else 0) = sig i t := by
      simp [sig]
    have h1 : (∑ x : ι, if i = x then mu (Sum.inr (Sum.inl (Sum.inl x))) else 0) = gam i := by
      simp [gam]
    have h2 : (∑ x : ι, if i = x then -mu (Sum.inr (Sum.inl (Sum.inr x))) else 0) = -bet i := by
      simp [bet]
    have h3 : (∑ x : τ, if t = x then mu (Sum.inr (Sum.inr (Sum.inl x))) else 0) = pPos t := by
      simp [pPos]
    have h4 : (∑ x : τ, if t = x then -mu (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) else 0) = -pNeg t := by
      simp [pNeg]
    have h5 : (∑ x : ι, if i = x then mu (Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) * u x t else 0) =
        lam i * u i t := by
      simp [lam]
    rw [hpair, h1, h2, h3, h4, h5] at h
    linarith
  have hdual_feas : ∀ i t, w i * u i t ≤ p t + α i := by
    intro i t
    have h := hcol_eq i t
    have hsig : 0 ≤ sig i t := hmu_nn (Sum.inl (i, t))
    dsimp only [w, p, α]
    linarith
  -- Expand RHS bound into complementary slackness sum ≤ 0
  have hcs_sum :
      (∑ i : ι, ∑ t : τ, (p t + α i - w i * u i t) * x i t) +
      (∑ i : ι, bet i * (hi i - ∑ t : τ, x i t)) +
      (∑ i : ι, gam i * ((∑ t : τ, x i t) - lo i)) ≤ 0 := by
    dsimp only [Row] at hmu_rhs
    simp only [Fintype.sum_sum_type, b, d] at hmu_rhs
    have h0 : (∑ x : ι × τ, mu (Sum.inl x) * (0 : ℝ)) = 0 := by simp
    rw [h0, zero_add] at hmu_rhs
    have hp_sum : ∑ t : τ, p t * S t = ∑ i : ι, ∑ t : τ, p t * x i t := by
      calc ∑ t : τ, p t * S t
          = ∑ t : τ, p t * ∑ i : ι, x i t := Finset.sum_congr rfl fun t _ => by rw [hx_sup t]
        _ = ∑ t : τ, ∑ i : ι, p t * x i t := Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
        _ = ∑ i : ι, ∑ t : τ, p t * x i t := Finset.sum_comm
    have hα_sum : ∑ i : ι, ∑ t : τ, α i * x i t = ∑ i : ι, α i * ∑ t : τ, x i t :=
      Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hw_sum : ∑ i : ι, ∑ t : τ, w i * u i t * x i t =
        (∑ i : ι, ∑ t : τ, u i t * x i t) + ∑ i : ι, lam i * ∑ t : τ, u i t * x i t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by dsimp only [w]; ring
    have hsplit1 : ∑ i : ι, ∑ t : τ, (p t + α i - w i * u i t) * x i t =
        (∑ i : ι, ∑ t : τ, p t * x i t) + (∑ i : ι, ∑ t : τ, α i * x i t) -
        (∑ i : ι, ∑ t : τ, w i * u i t * x i t) := by
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsplit2 :
        (∑ i : ι, α i * ∑ t : τ, x i t) +
        (∑ i : ι, bet i * (hi i - ∑ t : τ, x i t)) +
        (∑ i : ι, gam i * ((∑ t : τ, x i t) - lo i)) =
        (∑ i : ι, bet i * hi i) - (∑ i : ι, gam i * lo i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [α]; ring
    have hrhs_rew :
        (∑ i : ι, gam i * lo i) + (∑ i : ι, bet i * -hi i) +
        ((∑ t : τ, pPos t * S t) + ((∑ t : τ, pNeg t * -S t) +
          ∑ i : ι, lam i * ∑ t : τ, u i t * x i t)) =
        (∑ i : ι, gam i * lo i) - (∑ i : ι, bet i * hi i) - (∑ t : τ, p t * S t) +
        (∑ i : ι, lam i * ∑ t : τ, u i t * x i t) := by
      have hpS : ∑ t : τ, p t * S t = (∑ t : τ, pNeg t * S t) - ∑ t : τ, pPos t * S t := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by dsimp only [p]; ring
      have hbet : ∑ i : ι, bet i * -hi i = -∑ i : ι, bet i * hi i := by
        simp [mul_neg, Finset.sum_neg_distrib]
      have hpneg : ∑ t : τ, pNeg t * -S t = -∑ t : τ, pNeg t * S t := by
        simp [mul_neg, Finset.sum_neg_distrib]
      linarith
    rw [hsplit1, ← hp_sum, hα_sum, hw_sum]
    change _ ≤ 0
    have hmu' : -∑ i : ι, ∑ t : τ, u i t * x i t ≤
        (∑ i : ι, gam i * lo i) - (∑ i : ι, bet i * hi i) - (∑ t : τ, p t * S t) +
        (∑ i : ι, lam i * ∑ t : τ, u i t * x i t) := by
      linarith [hmu_rhs, hrhs_rew]
    linarith [hsplit2, hmu']
  have hterm1_nn : ∀ i t, 0 ≤ (p t + α i - w i * u i t) * x i t := fun i t =>
    mul_nonneg (by linarith [hdual_feas i t]) (hx_nn i t)
  have hterm2_nn : ∀ i, 0 ≤ bet i * (hi i - ∑ t : τ, x i t) := fun i =>
    mul_nonneg (hmu_nn _) (by linarith [hx_hi i])
  have hterm3_nn : ∀ i, 0 ≤ gam i * ((∑ t : τ, x i t) - lo i) := fun i =>
    mul_nonneg (hmu_nn _) (by linarith [hx_lo i])
  have hs1_nn : 0 ≤ ∑ i : ι, ∑ t : τ, (p t + α i - w i * u i t) * x i t :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => hterm1_nn i t
  have hs2_nn : 0 ≤ ∑ i : ι, bet i * (hi i - ∑ t : τ, x i t) :=
    Finset.sum_nonneg fun i _ => hterm2_nn i
  have hs3_nn : 0 ≤ ∑ i : ι, gam i * ((∑ t : τ, x i t) - lo i) :=
    Finset.sum_nonneg fun i _ => hterm3_nn i
  have hs1_eq : ∑ i : ι, ∑ t : τ, (p t + α i - w i * u i t) * x i t = 0 := by linarith
  have hs2_eq : ∑ i : ι, bet i * (hi i - ∑ t : τ, x i t) = 0 := by linarith
  have hs3_eq : ∑ i : ι, gam i * ((∑ t : τ, x i t) - lo i) = 0 := by linarith
  refine ⟨w, p, α, fun i => by dsimp only [w]; linarith [hmu_nn (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))],
    hdual_feas, ?_, ?_, ?_⟩
  · intro i t hpos
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      Finset.sum_nonneg fun s _ => hterm1_nn k s).mp hs1_eq i (Finset.mem_univ i)
    have hit0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hterm1_nn i s).mp hi0 t (Finset.mem_univ t)
    rcases mul_eq_zero.mp hit0 with hgap | hx0
    · linarith
    · linarith
  · intro i hlt
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm2_nn k).mp hs2_eq i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi0 with hbet0 | hgap0
    · dsimp only [α]; linarith [hmu_nn (Sum.inr (Sum.inl (Sum.inl i)))]
    · linarith
  · intro i hgt
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm3_nn k).mp hs3_eq i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi0 with hgam0 | hgap0
    · dsimp only [α]; linarith [hmu_nn (Sum.inr (Sum.inl (Sum.inr i)))]
    · linarith

/-- Theorem 5(1): Exact primal–dual characterization of fractional balanced fPO. -/
theorem balanced_fpo_dual_iff {n m : ℕ} (v : Fin n → Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (hbal : IsFracBalanced x) :
    IsFracBalancedFPO v x ↔
    ∃ (w : Fin n → ℝ) (p : Fin m → ℝ) (α : Fin n → ℝ),
      (∀ i, 0 < w i) ∧
      (∀ i g, w i * v i g ≤ p g + α i) ∧
      (∀ i g, 0 < x i g → w i * v i g = p g + α i) ∧
      (∀ i, ∑ g : Fin m, x i g < (ceilQuota n m : ℝ) → α i ≤ 0) ∧
      (∀ i, (floorQuota n m : ℝ) < ∑ g : Fin m, x i g → 0 ≤ α i) := by
  constructor
  · intro hfpo
    obtain ⟨w, p, α, hw, hfeas, hcs, hhi, hlo⟩ :=
      transportation_fpo_dual
        (fun _ : Fin n => (floorQuota n m : ℝ))
        (fun _ : Fin n => (ceilQuota n m : ℝ))
        (fun _ : Fin m => (1 : ℝ))
        v x hbal.1 hbal.2.1 (fun i => (hbal.2.2 i).1) (fun i => (hbal.2.2 i).2)
        (by
          rintro ⟨y, hy_nn, hy_sup, hy_lo, hy_hi, hge, hgt⟩
          exact hfpo.2 ⟨y, ⟨hy_nn, hy_sup, fun i => ⟨hy_lo i, hy_hi i⟩⟩, hge, hgt⟩)
    exact ⟨w, p, α, fun i => by linarith [hw i], hfeas, hcs, hhi, hlo⟩
  · rintro ⟨w, p, α, hw, hfeas, hcs, hhi, hlo⟩
    refine ⟨hbal, ?_⟩
    rintro ⟨y, hy_bal, hge, ⟨i0, hgt⟩⟩
    have hsum_strict : ∑ i : Fin n, w i * fracVal v i x < ∑ i : Fin n, w i * fracVal v i y := by
      refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hge i) (hw i).le)
        ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left hgt (hw i0)⟩
    have hle_y : ∑ i : Fin n, w i * fracVal v i y ≤
        (∑ g : Fin m, p g) + ∑ i : Fin n, α i * ∑ g : Fin m, y i g := by
      calc ∑ i : Fin n, w i * fracVal v i y
          = ∑ i : Fin n, ∑ g : Fin m, (w i * v i g) * y i g :=
            Finset.sum_congr rfl fun i _ => by
              unfold fracVal; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun g _ => by ring
        _ ≤ ∑ i : Fin n, ∑ g : Fin m, (p g + α i) * y i g :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun g _ =>
              mul_le_mul_of_nonneg_right (hfeas i g) (hy_bal.1 i g)
        _ = (∑ g : Fin m, p g * ∑ i : Fin n, y i g) + ∑ i : Fin n, α i * ∑ g : Fin m, y i g := by
            simp only [add_mul, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
            · exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ g : Fin m, p g) + ∑ i : Fin n, α i * ∑ g : Fin m, y i g := by
            congr 1
            exact Finset.sum_congr rfl fun g _ => by rw [hy_bal.2.1 g, mul_one]
    have heq_x : ∑ i : Fin n, w i * fracVal v i x =
        (∑ g : Fin m, p g) + ∑ i : Fin n, α i * ∑ g : Fin m, x i g := by
      calc ∑ i : Fin n, w i * fracVal v i x
          = ∑ i : Fin n, ∑ g : Fin m, (w i * v i g) * x i g :=
            Finset.sum_congr rfl fun i _ => by
              unfold fracVal; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun g _ => by ring
        _ = ∑ i : Fin n, ∑ g : Fin m, (p g + α i) * x i g :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by
              rcases lt_or_eq_of_le (hbal.1 i g) with hpos | h0
              · rw [hcs i g hpos]
              · simp [← h0]
        _ = (∑ g : Fin m, p g * ∑ i : Fin n, x i g) + ∑ i : Fin n, α i * ∑ g : Fin m, x i g := by
            simp only [add_mul, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
            · exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ g : Fin m, p g) + ∑ i : Fin n, α i * ∑ g : Fin m, x i g := by
            congr 1
            exact Finset.sum_congr rfl fun g _ => by rw [hbal.2.1 g, mul_one]
    have hα_le : ∑ i : Fin n, α i * ∑ g : Fin m, y i g ≤ ∑ i : Fin n, α i * ∑ g : Fin m, x i g := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases lt_trichotomy (α i) 0 with hneg | h0 | hpos
      · have hx_lo_eq : ∑ g : Fin m, x i g = (floorQuota n m : ℝ) := by
          by_contra hne
          have hgt' : (floorQuota n m : ℝ) < ∑ g : Fin m, x i g :=
            lt_of_le_of_ne (hbal.2.2 i).1 (Ne.symm hne)
          linarith [hlo i hgt']
        rw [hx_lo_eq]
        exact mul_le_mul_of_nonpos_left (hy_bal.2.2 i).1 hneg.le
      · simp [h0]
      · have hx_hi_eq : ∑ g : Fin m, x i g = (ceilQuota n m : ℝ) := by
          by_contra hne
          have hlt' : ∑ g : Fin m, x i g < (ceilQuota n m : ℝ) :=
            lt_of_le_of_ne (hbal.2.2 i).2 hne
          linarith [hhi i hlt']
        rw [hx_hi_eq]
        exact mul_le_mul_of_nonneg_left (hy_bal.2.2 i).2 hpos.le
    linarith

end LinearDuality

/-! ## Section 3: Exact Replication Reduction (Theorem 2) and `3v + 1` Shift (Corollary 1) -/

section ReplicationAndShift

/-- Explicit computable assignment of `∑ t, c t` items to types `Fin T`
such that type `t` has exactly `c t` copies. -/
def prefixType : ∀ {T : ℕ} (c : Fin T → ℕ), Fin (∑ t : Fin T, c t) → Fin T
  | 0, _, g => Fin.elim0 (by simpa using g)
  | T + 1, c, g =>
      let g' : Fin ((∑ t : Fin T, c t.castSucc) + c (Fin.last T)) :=
        g.cast (Fin.sum_univ_castSucc c)
      Fin.addCases (fun a => (prefixType (fun t => c t.castSucc) a).castSucc)
        (fun _ => Fin.last T) g'

lemma card_prefixType_fiber :
    ∀ {T : ℕ} (c : Fin T → ℕ) (t : Fin T),
      (Finset.univ.filter (fun g : Fin (∑ s : Fin T, c s) => prefixType c g = t)).card = c t
  | 0, _, t => Fin.elim0 t
  | T + 1, c, t => by
      let Sprev := ∑ s : Fin T, c s.castSucc
      let e : Fin (Sprev + c (Fin.last T)) ≃ Fin (∑ s : Fin (T + 1), c s) :=
        finCongr (Fin.sum_univ_castSucc c).symm
      have hcard_eq :
          (Finset.univ.filter (fun g : Fin (∑ s : Fin (T + 1), c s) => prefixType c g = t)).card =
          (Finset.univ.filter (fun g : Fin (Sprev + c (Fin.last T)) =>
            Fin.addCases (fun a => (prefixType (fun s => c s.castSucc) a).castSucc)
              (fun _ => Fin.last T) g = t)).card := by
        refine Finset.card_bij (fun g _ => g.cast (Fin.sum_univ_castSucc c)) ?_ ?_ ?_
        · intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          simpa [prefixType] using hg
        · intro g1 _ g2 _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro g' hg'
          refine ⟨g'.cast (Fin.sum_univ_castSucc c).symm, ?_, by ext; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
          simpa [prefixType] using hg'
      rw [hcard_eq]
      -- Split sum over `Fin (Sprev + c (last T))` via `Fin.sum_univ_add`
      have hsum : ∀ p : Fin (Sprev + c (Fin.last T)) → Prop, [DecidablePred p] →
          (Finset.univ.filter p).card =
          (Finset.univ.filter (fun a : Fin Sprev => p (Fin.castAdd (c (Fin.last T)) a))).card +
          (Finset.univ.filter (fun b : Fin (c (Fin.last T)) => p (Fin.natAdd Sprev b))).card := by
        intro p _
        simp only [Finset.card_filter]
        exact Fin.sum_univ_add (fun x => if p x then 1 else 0)
      rw [hsum]
      refine Fin.lastCases ?_ ?_ t
      · -- `t = Fin.last T`
        have hleft :
            (Finset.univ.filter (fun a : Fin Sprev =>
              Fin.addCases (fun a => (prefixType (fun s => c s.castSucc) a).castSucc)
                (fun _ => Fin.last T) (Fin.castAdd (c (Fin.last T)) a) = Fin.last T)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a _
          simp [Fin.addCases_left, Fin.castSucc_ne_last]
        have hright :
            (Finset.univ.filter (fun b : Fin (c (Fin.last T)) =>
              Fin.addCases (fun a => (prefixType (fun s => c s.castSucc) a).castSucc)
                (fun _ => Fin.last T) (Fin.natAdd Sprev b) = Fin.last T)).card = c (Fin.last T) := by
          simp [Fin.addCases_right]
        rw [hleft, hright, zero_add]
      · -- `t = t'.castSucc`
        intro t'
        have hleft :
            (Finset.univ.filter (fun a : Fin Sprev =>
              Fin.addCases (fun a => (prefixType (fun s => c s.castSucc) a).castSucc)
                (fun _ => Fin.last T) (Fin.castAdd (c (Fin.last T)) a) = t'.castSucc)).card =
            c t'.castSucc := by
          have heq :
              (Finset.univ.filter (fun a : Fin Sprev =>
                Fin.addCases (fun a => (prefixType (fun s => c s.castSucc) a).castSucc)
                  (fun _ => Fin.last T) (Fin.castAdd (c (Fin.last T)) a) = t'.castSucc)) =
              Finset.univ.filter (fun a : Fin Sprev => prefixType (fun s => c s.castSucc) a = t') := by
            ext a
            simp [Fin.addCases_left]
          rw [heq]
          exact card_prefixType_fiber (fun s => c s.castSucc) t'
        have hright :
            (Finset.univ.filter (fun b : Fin (c (Fin.last T)) =>
              Fin.addCases (fun a => (prefixType (fun s => c s.castSucc) a).castSucc)
                (fun _ => Fin.last T) (Fin.natAdd Sprev b) = t'.castSucc)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro b _
          simp [Fin.addCases_right, Ne.symm (Fin.castSucc_ne_last t')]
        rw [hleft, hright, add_zero]

/-- Type-level fractional feasibility on the transportation polytope `P(ι, τ, S)`. -/
def IsTypeFeasible {ι τ : Type*} [Fintype ι] [Fintype τ]
    (S : τ → ℕ) (x : ι → τ → ℝ) : Prop :=
  (∀ k t, 0 ≤ x k t) ∧
  (∀ k : ι, ∑ t : τ, x k t = 1) ∧
  (∀ t : τ, ∑ k : ι, x k t = (S t : ℝ))

/-- Exact fractional Pareto optimality on the type-level transportation polytope `P(ι, τ, S)`. -/
def IsTypeFPO {ι τ : Type*} [Fintype ι] [Fintype τ]
    (S : τ → ℕ) (u : ι → τ → ℝ) (x : ι → τ → ℝ) : Prop :=
  IsTypeFeasible S x ∧
  ¬ ∃ y : ι → τ → ℝ,
      IsTypeFeasible S y ∧
      (∀ k : ι, ∑ t : τ, u k t * x k t ≤ ∑ t : τ, u k t * y k t) ∧
      (∃ k : ι, ∑ t : τ, u k t * x k t < ∑ t : τ, u k t * y k t)

/-- Approximate envy-freeness (`δ`-EF) for a type-level fractional allocation `x`. -/
def IsApproxEF {ι τ : Type*} [Fintype ι] [Fintype τ]
    (u : ι → τ → ℝ) (δ : ℝ) (x : ι → τ → ℝ) : Prop :=
  ∀ k k' : ι, (∑ t : τ, u k t * x k' t) - δ ≤ ∑ t : τ, u k t * x k t

/-- Dual certificate existence for any type-level fPO allocation on `P(ι, τ, S)`. -/
theorem type_fpo_dual_exists
    {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (S : τ → ℕ) (u : ι → τ → ℝ) (x : ι → τ → ℝ)
    (hfpo : IsTypeFPO S u x) :
    ∃ (w : ι → ℝ) (p : τ → ℝ) (α : ι → ℝ),
      (∀ k, 1 ≤ w k) ∧
      (∀ k t, w k * u k t ≤ p t + α k) ∧
      (∀ k t, 0 < x k t → w k * u k t = p t + α k) := by
  obtain ⟨w, p, α, hw, hfeas, hcs, _, _⟩ :=
    transportation_fpo_dual
      (fun _ : ι => (1 : ℝ)) (fun _ : ι => (1 : ℝ)) (fun t => (S t : ℝ)) u x
      hfpo.1.1 hfpo.1.2.2 (fun k => (hfpo.1.2.1 k).ge) (fun k => (hfpo.1.2.1 k).le)
      (by
        rintro ⟨y, hy_nn, hy_sup, hy_lo, hy_hi, hge, hgt⟩
        exact hfpo.2 ⟨y, ⟨hy_nn, fun k => le_antisymm (hy_hi k) (hy_lo k), hy_sup⟩, hge, hgt⟩)
  exact ⟨w, p, α, hw, hfeas, hcs⟩

/-- Type-aggregated fractional allocation induced by an integral allocation `A`
of a `K`-replicated instance. -/
noncomputable def inducedTypeAlloc {ι τ : Type*} [DecidableEq ι] [DecidableEq τ]
    {N' m : ℕ} (agentEquiv : ι ≃ Fin N') (goodType : Fin m → τ) (K : ℕ)
    (A : Fin m → Fin N') (k : ι) (t : τ) : ℝ :=
  ((Finset.univ.filter (fun g : Fin m => A g = agentEquiv k ∧ goodType g = t)).card : ℝ) / (K : ℝ)

/-- Theorem 2 (Exact Replication Reduction):
Every integral balanced EF1 + balanced fPO allocation `A` of the `K`-replicated
indivisible-goods instance (`m = K * N'`, `K * S t` copies of each type `t`,
`u k t ≤ V`) induces a type-level fractional allocation `x` that is:
1. Exactly feasible in `P(ι, τ, S)`,
2. Exactly type-level fPO on `P(ι, τ, S)`,
3. Admitting a strictly positive dual certificate `(w, p, α)`, and
4. `(V / K)`-EF. -/
theorem exact_replication_reduction
    {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {N' m : ℕ} (hN' : 0 < N') (K V : ℕ) (hK : 1 ≤ K)
    (S : τ → ℕ) (hS_pos : ∀ t, 1 ≤ S t) (_hS_sum : ∑ t : τ, S t = N')
    (u : ι → τ → ℕ) (hu_le : ∀ k t, u k t ≤ V)
    (agentEquiv : ι ≃ Fin N')
    (goodType : Fin m → τ)
    (hm : m = K * N')
    (hfibers : ∀ t : τ, (Finset.univ.filter (fun g : Fin m => goodType g = t)).card = K * S t)
    (A : Fin m → Fin N')
    (hbal : IsBalanced A)
    (hef1 : IsEF1 (fun i g => u (agentEquiv.symm i) (goodType g)) A)
    (hfpo : IsBalancedFPO (fun i g => u (agentEquiv.symm i) (goodType g)) A) :
    let x := inducedTypeAlloc agentEquiv goodType K A
    IsTypeFeasible S x ∧
    IsTypeFPO S (fun k t => (u k t : ℝ)) x ∧
    (∃ (w : ι → ℝ) (p : τ → ℝ) (α : ι → ℝ),
      (∀ k, 1 ≤ w k) ∧
      (∀ k t, w k * (u k t : ℝ) ≤ p t + α k) ∧
      (∀ k t, 0 < x k t → w k * (u k t : ℝ) = p t + α k)) ∧
    IsApproxEF (fun k t => (u k t : ℝ)) ((V : ℝ) / (K : ℝ)) x := by
  intro x
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hdvd : N' ∣ m := ⟨K, by rw [hm, mul_comm]⟩
  have hfl : floorQuota N' m = K := by
    unfold floorQuota; rw [hm, Nat.mul_div_cancel K hN']
  have hcl : ceilQuota N' m = K := by
    rw [← floorQuota_eq_ceilQuota_of_dvd hN' hdvd, hfl]
  have hcard_bundle : ∀ i : Fin N', (bundle A i).card = K := fun i => by
    have hb := hbal i
    rw [hfl, hcl] at hb
    omega
  -- Helper: partition of any finset `s : Finset (Fin m)` along `goodType`
  have sum_card_type : ∀ k : ι,
      ∑ t : τ, (Finset.univ.filter (fun g : Fin m => A g = agentEquiv k ∧ goodType g = t)).card =
      (bundle A (agentEquiv k)).card := by
    intro k
    have h1 : ∀ t : τ,
        Finset.univ.filter (fun g : Fin m => A g = agentEquiv k ∧ goodType g = t) =
        (bundle A (agentEquiv k)).filter (fun g => goodType g = t) := by
      intro t; ext g; simp [bundle]
    simp_rw [h1, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ g ∈ bundle A (agentEquiv k),
        ∑ t : τ, (if goodType g = t then 1 else 0) = 1 := fun g _ => by simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one]
  have sum_card_agent : ∀ t : τ,
      ∑ k : ι, (Finset.univ.filter (fun g : Fin m => A g = agentEquiv k ∧ goodType g = t)).card =
      K * S t := by
    intro t
    have h1 : ∀ k : ι,
        Finset.univ.filter (fun g : Fin m => A g = agentEquiv k ∧ goodType g = t) =
        (Finset.univ.filter (fun g : Fin m => goodType g = t)).filter (fun g => A g = agentEquiv k) := by
      intro k; ext g; simp [and_comm]
    simp_rw [h1, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ g ∈ Finset.univ.filter (fun g : Fin m => goodType g = t),
        ∑ k : ι, (if A g = agentEquiv k then 1 else 0) = 1 := by
      intro g _
      have heq : ∑ k : ι, (if A g = agentEquiv k then (1 : ℕ) else 0) =
          ∑ k : ι, (if agentEquiv.symm (A g) = k then 1 else 0) :=
        Finset.sum_congr rfl fun k _ => by
          by_cases h : A g = agentEquiv k
          · simp only [h, ↓reduceIte, Equiv.symm_apply_apply]
          · have h' : agentEquiv.symm (A g) ≠ k := fun he => h (by rw [← he, Equiv.apply_symm_apply])
            simp only [h, h', ↓reduceIte]
      rw [heq]; simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one]
    exact hfibers t
  -- 1. Exact feasibility
  have hx_feas : IsTypeFeasible S x := by
    refine ⟨fun k t => div_nonneg (Nat.cast_nonneg _) hKpos.le, fun k => ?_, fun t => ?_⟩
    · dsimp only [x, inducedTypeAlloc]
      rw [← Finset.sum_div, ← Nat.cast_sum, sum_card_type k, hcard_bundle (agentEquiv k)]
      exact div_self hKpos.ne'
    · dsimp only [x, inducedTypeAlloc]
      rw [← Finset.sum_div, ← Nat.cast_sum, sum_card_agent t, Nat.cast_mul]
      exact mul_div_cancel_left₀ (S t : ℝ) hKpos.ne'
  -- Helper: utility identity relating `valOf` on `bundle A (agentEquiv k)` and `x k`
  have hutil_eq : ∀ k k' : ι,
      (valOf (fun i g => u (agentEquiv.symm i) (goodType g)) (agentEquiv k) (bundle A (agentEquiv k')) : ℝ) =
      (K : ℝ) * ∑ t : τ, (u k t : ℝ) * x k' t := by
    intro k k'
    dsimp only [valOf, x, inducedTypeAlloc]
    rw [Nat.cast_sum, Finset.mul_sum]
    have hterm : ∀ t : τ,
        (K : ℝ) * ((u k t : ℝ) *
          (((Finset.univ.filter (fun g : Fin m => A g = agentEquiv k' ∧ goodType g = t)).card : ℝ) / (K : ℝ))) =
        (u k t : ℝ) * ((Finset.univ.filter (fun g : Fin m => A g = agentEquiv k' ∧ goodType g = t)).card : ℝ) := by
      intro t; field_simp [hKpos.ne']
    rw [Finset.sum_congr rfl fun t _ => hterm t]
    have hrhs :
        ∑ t : τ, (u k t : ℝ) * ((Finset.univ.filter (fun g : Fin m => A g = agentEquiv k' ∧ goodType g = t)).card : ℝ) =
        ∑ t : τ, ∑ g ∈ bundle A (agentEquiv k'), if goodType g = t then (u k (goodType g) : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hf : Finset.univ.filter (fun g : Fin m => A g = agentEquiv k' ∧ goodType g = t) =
          (bundle A (agentEquiv k')).filter (fun g => goodType g = t) := by
        ext g; simp [bundle]
      rw [hf, ← Finset.sum_filter]
      have hc : ∑ g ∈ (bundle A (agentEquiv k')).filter (fun g => goodType g = t), (u k (goodType g) : ℝ) =
          ∑ _g ∈ (bundle A (agentEquiv k')).filter (fun g => goodType g = t), (u k t : ℝ) :=
        Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.mp hg).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [Equiv.symm_apply_apply]
  -- 2. Exact type-level fPO
  have hx_fpo : IsTypeFPO S (fun k t => (u k t : ℝ)) x := by
    refine ⟨hx_feas, ?_⟩
    rintro ⟨y, hy_feas, hy_ge, ⟨k0, hy_gt⟩⟩
    let yTilde : Fin N' → Fin m → ℝ := fun i g => y (agentEquiv.symm i) (goodType g) / (S (goodType g) : ℝ)
    have hSposR : ∀ t : τ, (0 : ℝ) < (S t : ℝ) := fun t => by exact_mod_cast (show 0 < S t by have := hS_pos t; omega)
    have hyTilde_bal : IsFracBalanced yTilde := by
      refine ⟨fun i g => div_nonneg (hy_feas.1 _ _) (hSposR _).le, fun g => ?_, fun i => ?_⟩
      · dsimp only [yTilde]
        rw [← Finset.sum_div]
        have hsum : ∑ i : Fin N', y (agentEquiv.symm i) (goodType g) = ∑ k : ι, y k (goodType g) :=
          Fintype.sum_equiv agentEquiv.symm _ _ (fun _ => rfl)
        rw [hsum, hy_feas.2.2 (goodType g)]
        exact div_self (hSposR _).ne'
      · have hsum_agent : ∑ g : Fin m, yTilde i g = (K : ℝ) := by
          have hpart : ∀ f : τ → ℝ, ∑ g : Fin m, f (goodType g) = ∑ t : τ, ((K * S t : ℕ) : ℝ) * f t := by
            intro f
            have h1 : ∑ g : Fin m, f (goodType g) =
                ∑ g : Fin m, ∑ t : τ, if goodType g = t then f t else 0 :=
              Finset.sum_congr rfl fun g _ => by simp
            rw [h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfibers t]
          change ∑ g : Fin m, (fun t => y (agentEquiv.symm i) t / (S t : ℝ)) (goodType g) = (K : ℝ)
          rw [hpart (fun t => y (agentEquiv.symm i) t / (S t : ℝ))]
          have hterm : ∀ t : τ, ((K * S t : ℕ) : ℝ) * (y (agentEquiv.symm i) t / (S t : ℝ)) =
              (K : ℝ) * y (agentEquiv.symm i) t := by
            intro t; rw [Nat.cast_mul]; field_simp [(hSposR t).ne']
          rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum, hy_feas.2.1, mul_one]
        rw [hsum_agent, hfl, hcl]
        exact ⟨le_rfl, le_rfl⟩
    have hutil_y : ∀ i : Fin N',
        fracVal (fun j g => (u (agentEquiv.symm j) (goodType g) : ℝ)) i yTilde =
        (K : ℝ) * ∑ t : τ, (u (agentEquiv.symm i) t : ℝ) * y (agentEquiv.symm i) t := by
      intro i
      unfold fracVal
      have hpart : ∀ f : τ → ℝ, ∑ g : Fin m, f (goodType g) = ∑ t : τ, ((K * S t : ℕ) : ℝ) * f t := by
        intro f
        have h1 : ∑ g : Fin m, f (goodType g) =
            ∑ g : Fin m, ∑ t : τ, if goodType g = t then f t else 0 :=
          Finset.sum_congr rfl fun g _ => by simp
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfibers t]
      change ∑ g : Fin m,
        (fun t => (u (agentEquiv.symm i) t : ℝ) * (y (agentEquiv.symm i) t / (S t : ℝ))) (goodType g) = _
      rw [hpart (fun t => (u (agentEquiv.symm i) t : ℝ) * (y (agentEquiv.symm i) t / (S t : ℝ))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Nat.cast_mul]; field_simp [(hSposR t).ne']
    have hutil_A : ∀ i : Fin N',
        fracVal (fun j g => (u (agentEquiv.symm j) (goodType g) : ℝ)) i (allocToFrac A) =
        (K : ℝ) * ∑ t : τ, (u (agentEquiv.symm i) t : ℝ) * x (agentEquiv.symm i) t := by
      intro i
      rw [fracVal_allocToFrac]
      have h := hutil_eq (agentEquiv.symm i) (agentEquiv.symm i)
      simpa [Equiv.apply_symm_apply] using h
    apply hfpo.2.2
    refine ⟨yTilde, hyTilde_bal, fun i => ?_, ⟨agentEquiv k0, ?_⟩⟩
    · rw [hutil_A i, hutil_y i]
      exact mul_le_mul_of_nonneg_left (hy_ge (agentEquiv.symm i)) hKpos.le
    · rw [hutil_A (agentEquiv k0), hutil_y (agentEquiv k0)]
      simp only [Equiv.symm_apply_apply]
      exact mul_lt_mul_of_pos_left hy_gt hKpos
  -- 3. Dual certificate
  have hx_dual := type_fpo_dual_exists S (fun k t => (u k t : ℝ)) x hx_fpo
  -- 4. Approximate EF
  have hx_ef : IsApproxEF (fun k t => (u k t : ℝ)) ((V : ℝ) / (K : ℝ)) x := by
    intro k k'
    obtain ⟨Ssub, hSsub, hSdiff, hval⟩ := hef1 (agentEquiv k) (agentEquiv k')
    have hdecomp :
        valOf (fun i g => u (agentEquiv.symm i) (goodType g)) (agentEquiv k) (bundle A (agentEquiv k')) =
        valOf (fun i g => u (agentEquiv.symm i) (goodType g)) (agentEquiv k) Ssub +
        valOf (fun i g => u (agentEquiv.symm i) (goodType g)) (agentEquiv k) (bundle A (agentEquiv k') \ Ssub) := by
      unfold valOf
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub]
    have hdiff_le :
        valOf (fun i g => u (agentEquiv.symm i) (goodType g)) (agentEquiv k) (bundle A (agentEquiv k') \ Ssub) ≤ V := by
      unfold valOf
      calc ∑ g ∈ bundle A (agentEquiv k') \ Ssub, u (agentEquiv.symm (agentEquiv k)) (goodType g)
          ≤ ∑ _g ∈ bundle A (agentEquiv k') \ Ssub, V :=
            Finset.sum_le_sum fun g _ => hu_le _ _
        _ = (bundle A (agentEquiv k') \ Ssub).card * V := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 1 * V := Nat.mul_le_mul_right V hSdiff
        _ = V := one_mul V
    have hnat :
        valOf (fun i g => u (agentEquiv.symm i) (goodType g)) (agentEquiv k) (bundle A (agentEquiv k')) ≤
        valOf (fun i g => u (agentEquiv.symm i) (goodType g)) (agentEquiv k) (bundle A (agentEquiv k)) + V := by
      omega
    have hreal :
        (K : ℝ) * ∑ t : τ, (u k t : ℝ) * x k' t ≤
        (K : ℝ) * ∑ t : τ, (u k t : ℝ) * x k t + (V : ℝ) := by
      have h1 : (valOf (fun i g => u (agentEquiv.symm i) (goodType g)) (agentEquiv k) (bundle A (agentEquiv k')) : ℝ) ≤
          (valOf (fun i g => u (agentEquiv.symm i) (goodType g)) (agentEquiv k) (bundle A (agentEquiv k)) : ℝ) + (V : ℝ) := by
        exact_mod_cast hnat
      rw [hutil_eq k k', hutil_eq k k] at h1
      exact h1
    have hdiv : ((K : ℝ) * ∑ t : τ, (u k t : ℝ) * x k' t - (V : ℝ)) / (K : ℝ) ≤
        ((K : ℝ) * ∑ t : τ, (u k t : ℝ) * x k t) / (K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hKpos.le
    have hlhs : ((K : ℝ) * ∑ t : τ, (u k t : ℝ) * x k' t - (V : ℝ)) / (K : ℝ) =
        (∑ t : τ, (u k t : ℝ) * x k' t) - (V : ℝ) / (K : ℝ) := by
      field_simp [hKpos.ne']
    have hrhs : ((K : ℝ) * ∑ t : τ, (u k t : ℝ) * x k t) / (K : ℝ) =
        ∑ t : τ, (u k t : ℝ) * x k t := by
      field_simp [hKpos.ne']
    linarith
  exact ⟨hx_feas, hx_fpo, hx_dual, hx_ef⟩

/-- Strictly positive affine valuation shift `v ↦ 3v + 1` (Corollary 1). -/
def posShiftVal {n m : ℕ} (v : Fin n → Fin m → ℕ) : Fin n → Fin m → ℕ :=
  fun i g => 3 * v i g + 1

/-- Strictly positive instance obtained by applying `v ↦ 3v + 1`. -/
def posShiftInstance (I : FE210Instance) : FE210Instance :=
  ⟨I.numAgents, I.numGoods, posShiftVal I.val⟩

lemma posShiftVal_pos {n m : ℕ} (v : Fin n → Fin m → ℕ) (i : Fin n) (g : Fin m) :
    1 ≤ posShiftVal v i g := by
  unfold posShiftVal; omega

lemma posShiftVal_le {n m : ℕ} {v : Fin n → Fin m → ℕ} {V : ℕ}
    (hv : ∀ i g, v i g ≤ V) (i : Fin n) (g : Fin m) :
    posShiftVal v i g ≤ 3 * V + 1 := by
  unfold posShiftVal; have := hv i g; omega

/-- Corollary 1 (`3v + 1` strictly positive shift invariance):
When `n ∣ m` (`n > 0`), replacing `v` by `3v + 1` preserves balanced fPO identically
and preserves EF1 (every EF1 allocation for `3v + 1` is EF1 for `v`, and conversely
whenever `m > 0`). -/
theorem posShift_preserves_ef1_and_fpo {n m : ℕ} (hn : 0 < n) (hdvd : n ∣ m)
    (v : Fin n → Fin m → ℕ) (A : Fin m → Fin n) (hbal : IsBalanced A) :
    (IsBalancedFPO (posShiftVal v) A ↔ IsBalancedFPO v A) ∧
    (IsEF1 (posShiftVal v) A → IsEF1 v A) := by
  have heq_quota : floorQuota n m = ceilQuota n m := floorQuota_eq_ceilQuota_of_dvd hn hdvd
  have hsum_const : ∀ y : Fin n → Fin m → ℝ, IsFracBalanced y →
      ∀ i : Fin n, ∑ g : Fin m, y i g = (floorQuota n m : ℝ) := by
    intro y hy i
    have h1 := (hy.2.2 i).1
    have h2 := (hy.2.2 i).2
    rw [← heq_quota] at h2
    linarith
  have hfrac_affine : ∀ y : Fin n → Fin m → ℝ, IsFracBalanced y →
      ∀ i : Fin n,
        fracVal (fun k g => (posShiftVal v k g : ℝ)) i y =
        3 * fracVal (fun k g => (v k g : ℝ)) i y + (floorQuota n m : ℝ) := by
    intro y hy i
    unfold fracVal posShiftVal
    have h1 : ∀ g : Fin m, ((3 * v i g + 1 : ℕ) : ℝ) * y i g =
        3 * ((v i g : ℝ) * y i g) + y i g := fun g => by push_cast; ring
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_const y hy i]
  have hfpo_iff : IsBalancedFPO (posShiftVal v) A ↔ IsBalancedFPO v A := by
    have hA_frac := isFracBalanced_allocToFrac hbal
    constructor
    · intro h
      refine ⟨hbal, hA_frac, ?_⟩
      rintro ⟨y, hy_bal, hge, ⟨i0, hgt⟩⟩
      apply h.2.2
      refine ⟨y, hy_bal, fun i => ?_, ⟨i0, ?_⟩⟩
      · rw [hfrac_affine _ hA_frac i, hfrac_affine _ hy_bal i]; linarith [hge i]
      · rw [hfrac_affine _ hA_frac i0, hfrac_affine _ hy_bal i0]; linarith
    · intro h
      refine ⟨hbal, hA_frac, ?_⟩
      rintro ⟨y, hy_bal, hge, ⟨i0, hgt⟩⟩
      apply h.2.2
      refine ⟨y, hy_bal, fun i => ?_, ⟨i0, ?_⟩⟩
      · have hi := hge i; rw [hfrac_affine _ hA_frac i, hfrac_affine _ hy_bal i] at hi; linarith
      · rw [hfrac_affine _ hA_frac i0, hfrac_affine _ hy_bal i0] at hgt; linarith
  have hef1_imp : IsEF1 (posShiftVal v) A → IsEF1 v A := by
    intro hef i j
    obtain ⟨S, hSsub, hSdiff, hval⟩ := hef i j
    have hcard_i : (bundle A i).card = floorQuota n m := by
      have h := hbal i; rw [← heq_quota] at h; omega
    have hcard_j : (bundle A j).card = floorQuota n m := by
      have h := hbal j; rw [← heq_quota] at h; omega
    have hcard_S : (bundle A j).card ≤ S.card + 1 := by
      have hu : S.card + (bundle A j \ S).card = (bundle A j).card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub]
      omega
    have hval_shift : ∀ T : Finset (Fin m),
        valOf (posShiftVal v) i T = 3 * valOf v i T + T.card := by
      intro T
      unfold valOf posShiftVal
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hval_shift S, hval_shift (bundle A i)] at hval
    refine ⟨S, hSsub, hSdiff, ?_⟩
    omega
  exact ⟨hfpo_iff, hef1_imp⟩

end ReplicationAndShift

/-! ## Section 4: Gold–Trash–Interpolation Reduction (Theorem 3, Lemmas 1–3, Step 4) -/

section GoldTrashInterpolation

/-- Maximum utility value `U_0 = max_{i, g} u0 i g` in an `n × n` HZ instance. -/
def maxUtil {n : ℕ} (u0 : Fin n → Fin n → ℕ) : ℕ :=
  Finset.univ.sup fun i : Fin n => Finset.univ.sup fun g : Fin n => u0 i g

lemma le_maxUtil {n : ℕ} (u0 : Fin n → Fin n → ℕ) (i g : Fin n) :
    u0 i g ≤ maxUtil u0 := by
  unfold maxUtil
  exact le_trans (Finset.le_sup (f := fun g => u0 i g) (Finset.mem_univ g))
    (Finset.le_sup (f := fun i => Finset.univ.sup fun g => u0 i g) (Finset.mem_univ i))

/-- Explicit integer parameters of the Gold–Trash–Interpolation reduction (Theorem 3). -/
def paramQ (n U E : ℕ) : ℕ := 192 * n ^ 3 * U * E ^ 2
def paramL (n U E : ℕ) : ℕ := 768 * n * paramQ n U E * U * E ^ 2
def paramK (n U E : ℕ) : ℕ := 5376 * n * paramQ n U E * U * paramL n U E * E ^ 2
def paramMInterp (n U E : ℕ) : ℕ := (n - 1) * (paramL n U E - 1)
def paramR0 (n U E : ℕ) : ℕ := paramMInterp n U E
def paramR (n U E : ℕ) : ℕ := paramQ n U E * paramR0 n U E
def paramR' (n U E : ℕ) : ℕ := (paramQ n U E + 2) * paramR0 n U E
def paramSTop (n U E : ℕ) : ℕ := paramR0 n U E * n
def paramSBot (n U E : ℕ) : ℕ := paramR0 n U E * n + paramMInterp n U E
def paramN' (n U E : ℕ) : ℕ := n * paramR' n U E + paramMInterp n U E

lemma paramQ_ge {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    100 ≤ paramQ n U E := by
  unfold paramQ
  have h1 : 8 ≤ n ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  have h2 : 1 ≤ E ^ 2 := by
    calc 1 = 1 ^ 2 := by norm_num
      _ ≤ E ^ 2 := Nat.pow_le_pow_left hE 2
  have h3 : 192 * 8 ≤ 192 * n ^ 3 := Nat.mul_le_mul_left 192 h1
  have h4 : 192 * 8 * 1 ≤ 192 * n ^ 3 * U := Nat.mul_le_mul h3 hU
  have h5 : 192 * 8 * 1 * 1 ≤ 192 * n ^ 3 * U * E ^ 2 := Nat.mul_le_mul h4 h2
  omega

lemma paramL_ge {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    2 ≤ paramL n U E := by
  unfold paramL
  have hQ : 100 ≤ paramQ n U E := paramQ_ge hn hU hE
  have h1 : 1 ≤ E ^ 2 := by nlinarith
  have h2 : 768 * 2 ≤ 768 * n := Nat.mul_le_mul_left 768 hn
  have h3 : 768 * 2 * 100 ≤ 768 * n * paramQ n U E := Nat.mul_le_mul h2 hQ
  have h4 : 768 * 2 * 100 * 1 ≤ 768 * n * paramQ n U E * U := Nat.mul_le_mul h3 hU
  have h5 : 768 * 2 * 100 * 1 * 1 ≤ 768 * n * paramQ n U E * U * E ^ 2 := Nat.mul_le_mul h4 h1
  omega

lemma paramK_ge {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    200 ≤ paramK n U E := by
  unfold paramK
  have hQ : 100 ≤ paramQ n U E := paramQ_ge hn hU hE
  have hL : 2 ≤ paramL n U E := paramL_ge hn hU hE
  have h1 : 1 ≤ E ^ 2 := by nlinarith
  have h2 : 5376 * 2 ≤ 5376 * n := Nat.mul_le_mul_left 5376 hn
  have h3 : 5376 * 2 * 100 ≤ 5376 * n * paramQ n U E := Nat.mul_le_mul h2 hQ
  have h4 : 5376 * 2 * 100 * 1 ≤ 5376 * n * paramQ n U E * U := Nat.mul_le_mul h3 hU
  have h5 : 5376 * 2 * 100 * 1 * 2 ≤ 5376 * n * paramQ n U E * U * paramL n U E :=
    Nat.mul_le_mul h4 hL
  have h6 : 5376 * 2 * 100 * 1 * 2 * 1 ≤ 5376 * n * paramQ n U E * U * paramL n U E * E ^ 2 :=
    Nat.mul_le_mul h5 h1
  omega

lemma paramMInterp_pos {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    1 ≤ paramMInterp n U E := by
  unfold paramMInterp
  have hL : 2 ≤ paramL n U E := paramL_ge hn hU hE
  have h1 : 1 ≤ n - 1 := by omega
  have h2 : 1 ≤ paramL n U E - 1 := by omega
  exact Nat.mul_pos h1 h2

lemma paramR0_pos {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    1 ≤ paramR0 n U E := paramMInterp_pos hn hU hE

lemma paramR_pos {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    1 ≤ paramR n U E := by
  unfold paramR
  exact Nat.mul_pos (by have := paramQ_ge hn hU hE; omega) (paramR0_pos hn hU hE)

lemma paramR'_pos {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    1 ≤ paramR' n U E := by
  unfold paramR'
  exact Nat.mul_pos (by omega) (paramR0_pos hn hU hE)

lemma paramSTop_pos {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    1 ≤ paramSTop n U E := by
  unfold paramSTop
  exact Nat.mul_pos (paramR0_pos hn hU hE) (by omega)

lemma paramSBot_pos {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    1 ≤ paramSBot n U E := by
  unfold paramSBot
  have := paramSTop_pos hn hU hE
  unfold paramSTop at this
  omega

lemma paramN'_pos {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    1 ≤ paramN' n U E := by
  unfold paramN'
  have := paramMInterp_pos hn hU hE
  omega

lemma paramN'_le_two_Q_R0_n {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    paramN' n U E ≤ 2 * paramQ n U E * paramR0 n U E * n := by
  unfold paramN' paramR' paramR0
  have hQ : 100 ≤ paramQ n U E := paramQ_ge hn hU hE
  have hM : 1 ≤ paramMInterp n U E := paramMInterp_pos hn hU hE
  have h1 : paramMInterp n U E ≤ n * paramMInterp n U E := by
    calc paramMInterp n U E = 1 * paramMInterp n U E := (one_mul _).symm
      _ ≤ n * paramMInterp n U E := Nat.mul_le_mul_right _ (by omega)
  have h2 : n * ((paramQ n U E + 2) * paramMInterp n U E) + paramMInterp n U E ≤
      n * ((paramQ n U E + 3) * paramMInterp n U E) := by
    have heq : n * ((paramQ n U E + 3) * paramMInterp n U E) =
        n * ((paramQ n U E + 2) * paramMInterp n U E) + n * paramMInterp n U E := by ring
    omega
  have h3 : (paramQ n U E + 3) ≤ 2 * paramQ n U E := by omega
  have h4 : n * ((paramQ n U E + 3) * paramMInterp n U E) ≤
      n * ((2 * paramQ n U E) * paramMInterp n U E) :=
    Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ h3)
  have h5 : n * ((2 * paramQ n U E) * paramMInterp n U E) =
      2 * paramQ n U E * paramMInterp n U E * n := by ring
  omega

/-- Explicit polynomial upper bounds on `N'`, `m = K * N'`, and `v_max = 2 * L * U`. -/
lemma paramL_eq (n U E : ℕ) :
    paramL n U E = 147456 * n ^ 4 * U ^ 2 * E ^ 4 := by
  unfold paramL paramQ; ring

lemma paramK_eq (n U E : ℕ) :
    paramK n U E = 152202903552 * n ^ 8 * U ^ 4 * E ^ 8 := by
  unfold paramK paramL paramQ; ring

lemma paramN'_poly_bound {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    paramN' n U E ≤ 56623104 * n ^ 9 * U ^ 3 * E ^ 6 := by
  have h1 := paramN'_le_two_Q_R0_n hn hU hE
  have hR0 : paramR0 n U E ≤ n * paramL n U E := by
    unfold paramR0 paramMInterp
    exact Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le (paramL n U E) 1)
  have h2 : 2 * paramQ n U E * paramR0 n U E * n ≤
      2 * paramQ n U E * (n * paramL n U E) * n := by
    exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left (2 * paramQ n U E) hR0)
  have h3 : 2 * paramQ n U E * (n * paramL n U E) * n =
      56623104 * n ^ 9 * U ^ 3 * E ^ 6 := by
    rw [paramL_eq]; unfold paramQ; ring
  omega

lemma paramM_poly_bound {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) :
    paramK n U E * paramN' n U E ≤ 8618200836926865408 * n ^ 17 * U ^ 7 * E ^ 14 := by
  have hN := paramN'_poly_bound hn hU hE
  have h1 : paramK n U E * paramN' n U E ≤
      paramK n U E * (56623104 * n ^ 9 * U ^ 3 * E ^ 6) :=
    Nat.mul_le_mul_left _ hN
  have h2 : paramK n U E * (56623104 * n ^ 9 * U ^ 3 * E ^ 6) =
      8618200836926865408 * n ^ 17 * U ^ 7 * E ^ 14 := by
    rw [paramK_eq]; ring
  omega

lemma paramVMax_eq (n U E : ℕ) :
    2 * paramL n U E * U = 294912 * n ^ 4 * U ^ 3 * E ^ 4 := by
  rw [paramL_eq]; ring

/-- Agents of the augmented Gold–Trash–Interpolation market `M'`:
`Sum.inl (i, r)` is the `r`-th clone of original agent `i`;
`Sum.inr (j, ℓ)` is the `(ℓ + 1)`-th interpolating agent between agent `0` and agent `j + 1`. -/
abbrev GTIAgent (n U E : ℕ) :=
  (Fin n × Fin (paramR' n U E)) ⊕ (Fin (n - 1) × Fin (paramL n U E - 1))

/-- Good types of the augmented market `M'`:
`Sum.inl g` is original good `g ∈ G`, `Sum.inr true` is gold `g_top`, `Sum.inr false` is trash `g_bot`. -/
abbrev GTIGood (n : ℕ) := Fin n ⊕ Bool

/-- Computable bijection `GTIAgent n U E ≃ Fin (paramN' n U E)`. -/
def gtiAgentEquiv (n U E : ℕ) : GTIAgent n U E ≃ Fin (paramN' n U E) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

/-- Computable bijection `GTIGood n ≃ Fin (n + 2)`. -/
def gtiGoodEquiv (n : ℕ) : GTIGood n ≃ Fin (n + 2) where
  toFun
    | Sum.inl g => ⟨g.1, by omega⟩
    | Sum.inr true => ⟨n, by omega⟩
    | Sum.inr false => ⟨n + 1, by omega⟩
  invFun k :=
    if h1 : k.1 < n then Sum.inl ⟨k.1, h1⟩
    else if k.1 = n then Sum.inr true
    else Sum.inr false
  left_inv x := by
    rcases x with g | b
    · simp [g.isLt]
    · cases b <;> simp
  right_inv k := by
    by_cases h1 : k.1 < n
    · simp [h1]
    · by_cases h2 : k.1 = n
      · simp [h2, Fin.ext_iff]
      · have h3 : k.1 = n + 1 := by omega
        simp [Fin.ext_iff, h3]

/-- Good-type supplies in the augmented market `M'`. -/
def gtiSupply (n U E : ℕ) : GTIGood n → ℕ
  | Sum.inl _ => paramR n U E
  | Sum.inr true => paramSTop n U E
  | Sum.inr false => paramSBot n U E

lemma gtiSupply_pos {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E) (t : GTIGood n) :
    1 ≤ gtiSupply n U E t := by
  rcases t with g | b
  · exact paramR_pos hn hU hE
  · cases b
    · exact paramSBot_pos hn hU hE
    · exact paramSTop_pos hn hU hE

lemma sum_gtiSupply (n U E : ℕ) :
    ∑ t : GTIGood n, gtiSupply n U E t = paramN' n U E := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [gtiSupply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold paramN' paramR' paramR paramSTop paramSBot paramR0
  ring

lemma card_gtiAgent (n U E : ℕ) :
    Fintype.card (GTIAgent n U E) = paramN' n U E := by
  rw [Fintype.card_congr (gtiAgentEquiv n U E), Fintype.card_fin]

/-- Scaled integer utilities `ũ_{k, t} ∈ {0, ..., 2 L U}` of `M'`. -/
def gtiUtilityScaled {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) (U E : ℕ) :
    GTIAgent n U E → GTIGood n → ℕ
  | Sum.inl (i, _), Sum.inl g => paramL n U E * (u0 i g + 1)
  | Sum.inr (j, ℓ), Sum.inl g =>
      let i : Fin n := ⟨j.1 + 1, by omega⟩
      let s : ℕ := ℓ.1 + 1
      (paramL n U E - s) * (u0 ⟨0, by omega⟩ g + 1) + s * (u0 i g + 1)
  | _, Sum.inr true => 2 * paramL n U E * U
  | _, Sum.inr false => 0

/-- Unscaled real utilities `u_{k, t} = ũ_{k, t} / L` of `M'`. -/
noncomputable def gtiUtilityReal {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) (U E : ℕ)
    (k : GTIAgent n U E) (t : GTIGood n) : ℝ :=
  (gtiUtilityScaled hn u0 U E k t : ℝ) / (paramL n U E : ℝ)

lemma gtiUtilityScaled_le {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hu0 : ∀ i g, u0 i g + 1 ≤ U) (k : GTIAgent n U E) (t : GTIGood n) :
    gtiUtilityScaled hn u0 U E k t ≤ 2 * paramL n U E * U := by
  rcases k with ⟨i, r⟩ | ⟨j, ℓ⟩ <;> rcases t with g | b
  · dsimp only [gtiUtilityScaled]
    have h1 : paramL n U E * (u0 i g + 1) ≤ paramL n U E * U := Nat.mul_le_mul_left _ (hu0 i g)
    have h2 : paramL n U E * U ≤ 2 * paramL n U E * U := by
      have : paramL n U E * U ≤ 2 * (paramL n U E * U) := Nat.le_mul_of_pos_left _ (by omega)
      linarith
    exact le_trans h1 h2
  · cases b <;> dsimp only [gtiUtilityScaled] <;> omega
  · dsimp only [gtiUtilityScaled]
    have hs : ℓ.1 + 1 ≤ paramL n U E := by omega
    have h1 : (paramL n U E - (ℓ.1 + 1)) * (u0 ⟨0, by omega⟩ g + 1) ≤
        (paramL n U E - (ℓ.1 + 1)) * U := Nat.mul_le_mul_left _ (hu0 _ g)
    have h2 : (ℓ.1 + 1) * (u0 ⟨j.1 + 1, by omega⟩ g + 1) ≤ (ℓ.1 + 1) * U :=
      Nat.mul_le_mul_left _ (hu0 _ g)
    have hsum : (paramL n U E - (ℓ.1 + 1)) * U + (ℓ.1 + 1) * U = paramL n U E * U := by
      rw [← add_mul, Nat.sub_add_cancel hs]
    have h3 : paramL n U E * U ≤ 2 * paramL n U E * U := by
      have : paramL n U E * U ≤ 2 * (paramL n U E * U) := Nat.le_mul_of_pos_left _ (by omega)
      linarith
    omega
  · cases b <;> dsimp only [gtiUtilityScaled] <;> omega

lemma gtiUtilityReal_gold {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hU : 1 ≤ U) (hE : 1 ≤ E) (k : GTIAgent n U E) :
    gtiUtilityReal hn u0 U E k (Sum.inr true) = 2 * (U : ℝ) := by
  have hLpos : (0 : ℝ) < (paramL n U E : ℝ) := by exact_mod_cast (by have := paramL_ge hn hU hE; omega : 0 < paramL n U E)
  unfold gtiUtilityReal gtiUtilityScaled
  push_cast
  field_simp [hLpos.ne']

lemma gtiUtilityReal_trash {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) (U E : ℕ)
    (k : GTIAgent n U E) :
    gtiUtilityReal hn u0 U E k (Sum.inr false) = 0 := by
  unfold gtiUtilityReal gtiUtilityScaled
  simp

lemma gtiUtilityReal_clone {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hU : 1 ≤ U) (hE : 1 ≤ E) (i : Fin n) (r : Fin (paramR' n U E)) (g : Fin n) :
    gtiUtilityReal hn u0 U E (Sum.inl (i, r)) (Sum.inl g) = (u0 i g : ℝ) + 1 := by
  have hLpos : (0 : ℝ) < (paramL n U E : ℝ) := by exact_mod_cast (by have := paramL_ge hn hU hE; omega : 0 < paramL n U E)
  unfold gtiUtilityReal gtiUtilityScaled
  push_cast
  field_simp [hLpos.ne']

lemma gtiUtilityReal_interp {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hU : 1 ≤ U) (hE : 1 ≤ E) (j : Fin (n - 1)) (ℓ : Fin (paramL n U E - 1)) (g : Fin n) :
    gtiUtilityReal hn u0 U E (Sum.inr (j, ℓ)) (Sum.inl g) =
    (((paramL n U E : ℝ) - ((ℓ.1 + 1 : ℕ) : ℝ)) * ((u0 ⟨0, by omega⟩ g : ℝ) + 1) +
      ((ℓ.1 + 1 : ℕ) : ℝ) * ((u0 ⟨j.1 + 1, by omega⟩ g : ℝ) + 1)) / (paramL n U E : ℝ) := by
  have hs : ℓ.1 + 1 ≤ paramL n U E := by have := paramL_ge hn hU hE; omega
  unfold gtiUtilityReal gtiUtilityScaled
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs]
  push_cast
  rfl

lemma gtiUtilityReal_nonneg {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) (U E : ℕ)
    (k : GTIAgent n U E) (t : GTIGood n) :
    0 ≤ gtiUtilityReal hn u0 U E k t :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma gtiUtilityReal_realGood_bounds {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hU : 1 ≤ U) (hE : 1 ≤ E) (hu0 : ∀ i g, u0 i g + 1 ≤ U)
    (k : GTIAgent n U E) (g : Fin n) :
    1 ≤ gtiUtilityReal hn u0 U E k (Sum.inl g) ∧
    gtiUtilityReal hn u0 U E k (Sum.inl g) ≤ (U : ℝ) := by
  have hLpos : (0 : ℝ) < (paramL n U E : ℝ) := by
    exact_mod_cast (by have := paramL_ge hn hU hE; omega : 0 < paramL n U E)
  rcases k with ⟨i, r⟩ | ⟨j, ℓ⟩
  · rw [gtiUtilityReal_clone hn u0 hU hE]
    have h1 : (u0 i g : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast hu0 i g
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (u0 i g)], h1⟩
  · rw [gtiUtilityReal_interp hn u0 hU hE]
    have hs : ((ℓ.1 + 1 : ℕ) : ℝ) ≤ (paramL n U E : ℝ) := by
      exact_mod_cast (by have := paramL_ge hn hU hE; omega : ℓ.1 + 1 ≤ paramL n U E)
    have hs_nn : (0 : ℝ) ≤ ((ℓ.1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h0_lo : (1 : ℝ) ≤ (u0 ⟨0, by omega⟩ g : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (u0 ⟨0, by omega⟩ g)]
    have hi_lo : (1 : ℝ) ≤ (u0 ⟨j.1 + 1, by omega⟩ g : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (u0 ⟨j.1 + 1, by omega⟩ g)]
    have h0_hi : (u0 ⟨0, by omega⟩ g : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast hu0 _ g
    have hi_hi : (u0 ⟨j.1 + 1, by omega⟩ g : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast hu0 _ g
    constructor
    · rw [le_div_iff₀ hLpos]
      nlinarith
    · rw [div_le_iff₀ hLpos]
      nlinarith

/-- Any probability distribution `y` on `GTIGood n` has unscaled utility bounded above
by `U * (1 + y gold)` and below by `2 * U * y gold`. -/
lemma gti_util_dot_bounds {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hU : 1 ≤ U) (hE : 1 ≤ E) (hu0 : ∀ i g, u0 i g + 1 ≤ U)
    (k : GTIAgent n U E) (y : GTIGood n → ℝ)
    (hy_nn : ∀ t, 0 ≤ y t) (hy_sum : ∑ t : GTIGood n, y t = 1) :
    2 * (U : ℝ) * y (Sum.inr true) ≤ ∑ t : GTIGood n, gtiUtilityReal hn u0 U E k t * y t ∧
    ∑ t : GTIGood n, gtiUtilityReal hn u0 U E k t * y t ≤ (U : ℝ) * (1 + y (Sum.inr true)) := by
  have hdecomp : ∑ t : GTIGood n, gtiUtilityReal hn u0 U E k t * y t =
      (∑ g : Fin n, gtiUtilityReal hn u0 U E k (Sum.inl g) * y (Sum.inl g)) +
      2 * (U : ℝ) * y (Sum.inr true) := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    rw [gtiUtilityReal_gold hn u0 hU hE, gtiUtilityReal_trash]
    ring
  have hsum_y : (∑ g : Fin n, y (Sum.inl g)) + y (Sum.inr true) + y (Sum.inr false) = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool] at hy_sum
    linarith
  rw [hdecomp]
  constructor
  · have hnn : 0 ≤ ∑ g : Fin n, gtiUtilityReal hn u0 U E k (Sum.inl g) * y (Sum.inl g) :=
      Finset.sum_nonneg fun g _ => mul_nonneg (gtiUtilityReal_nonneg _ _ _ _ _ _) (hy_nn _)
    linarith
  · have hle : ∑ g : Fin n, gtiUtilityReal hn u0 U E k (Sum.inl g) * y (Sum.inl g) ≤
        (U : ℝ) * ∑ g : Fin n, y (Sum.inl g) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun g _ =>
        mul_le_mul_of_nonneg_right (gtiUtilityReal_realGood_bounds hn u0 hU hE hu0 k g).2 (hy_nn _)
    have hsum_real_le : ∑ g : Fin n, y (Sum.inl g) ≤ 1 - y (Sum.inr true) := by
      linarith [hy_nn (Sum.inr false)]
    have hU_nn : (0 : ℝ) ≤ (U : ℝ) := Nat.cast_nonneg U
    nlinarith

/-- Explicit normalized dual transformation of Lemma 1:
first shift by `p0 g_bot` so `p1 g_bot = 0`, then divide by `p1 g_top`. -/
noncomputable def gtiNormDual {n U E : ℕ}
    (w0 : GTIAgent n U E → ℝ) (p0 : GTIGood n → ℝ) (α0 : GTIAgent n U E → ℝ) :
    (GTIAgent n U E → ℝ) × (GTIGood n → ℝ) × (GTIAgent n U E → ℝ) :=
  let s := p0 (Sum.inr true) - p0 (Sum.inr false)
  (fun k => w0 k / s,
   fun t => (p0 t - p0 (Sum.inr false)) / s,
   fun k => (α0 k + p0 (Sum.inr false)) / s)

/-- Lemma 1 (Price Nonnegativity and Universal Upper Bound `W_max ≤ 1 / U`):
Normalizing any raw fPO dual `(w0, p0, α0)` via `gtiNormDual` yields `p_bot = 0`,
`p_top = 1`, `p_t ≥ 0`, `α_k ≥ 0`, `0 < w_k ≤ 1 / U`, and preserves dual feasibility
and complementary slackness. -/
theorem gti_lemma1_dual_norm
    {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hU : 1 ≤ U) (hE : 1 ≤ E) (hu0 : ∀ i g, u0 i g + 1 ≤ U)
    (x : GTIAgent n U E → GTIGood n → ℝ)
    (hx_feas : IsTypeFeasible (gtiSupply n U E) x)
    (hx_ef : IsApproxEF (gtiUtilityReal hn u0 U E) (2 * (U : ℝ) / (paramK n U E : ℝ)) x)
    (w0 : GTIAgent n U E → ℝ) (p0 : GTIGood n → ℝ) (α0 : GTIAgent n U E → ℝ)
    (hw0 : ∀ k, 0 < w0 k)
    (hfeas0 : ∀ k t, w0 k * gtiUtilityReal hn u0 U E k t ≤ p0 t + α0 k)
    (hcs0 : ∀ k t, 0 < x k t → w0 k * gtiUtilityReal hn u0 U E k t = p0 t + α0 k) :
    let (w, p, α) := gtiNormDual w0 p0 α0
    (∀ k, 0 < w k) ∧
    (∀ k, w k ≤ 1 / (U : ℝ)) ∧
    (∀ t, 0 ≤ p t) ∧
    p (Sum.inr false) = 0 ∧
    p (Sum.inr true) = 1 ∧
    (∀ k, 0 ≤ α k) ∧
    (∀ k t, w k * gtiUtilityReal hn u0 U E k t ≤ p t + α k) ∧
    (∀ k t, 0 < x k t → w k * gtiUtilityReal hn u0 U E k t = p t + α k) := by
  let p1 : GTIGood n → ℝ := fun t => p0 t - p0 (Sum.inr false)
  let α1 : GTIAgent n U E → ℝ := fun k => α0 k + p0 (Sum.inr false)
  have hfeas1 : ∀ k t, w0 k * gtiUtilityReal hn u0 U E k t ≤ p1 t + α1 k := fun k t => by
    dsimp only [p1, α1]; linarith [hfeas0 k t]
  have hcs1 : ∀ k t, 0 < x k t → w0 k * gtiUtilityReal hn u0 U E k t = p1 t + α1 k := fun k t hpos => by
    dsimp only [p1, α1]; linarith [hcs0 k t hpos]
  have hp1_bot : p1 (Sum.inr false) = 0 := by simp [p1]
  -- Some agent holds positive trash, forcing `α1 r = 0` and hence `p1 t ≥ 0`
  have hr_exists : ∃ r : GTIAgent n U E, 0 < x r (Sum.inr false) := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ k : GTIAgent n U E, x k (Sum.inr false) ≤ 0 :=
      Finset.sum_nonpos fun k _ => hall k
    have hsup := hx_feas.2.2 (Sum.inr false)
    have hpos : (0 : ℝ) < (gtiSupply n U E (Sum.inr false) : ℝ) := by
      exact_mod_cast (show 0 < paramSBot n U E by have := paramSBot_pos hn hU hE; omega)
    linarith
  rcases hr_exists with ⟨r, hr_pos⟩
  have hα1_r : α1 r = 0 := by
    have h := hcs1 r (Sum.inr false) hr_pos
    rw [gtiUtilityReal_trash, mul_zero, hp1_bot, zero_add] at h
    exact h.symm
  have hp1_nn : ∀ t : GTIGood n, 0 ≤ p1 t := fun t => by
    have h := hfeas1 r t
    rw [hα1_r, add_zero] at h
    exact le_trans (mul_nonneg (hw0 r).le (gtiUtilityReal_nonneg _ _ _ _ _ _)) h
  have hα1_nn : ∀ k : GTIAgent n U E, 0 ≤ α1 k := fun k => by
    have h := hfeas1 k (Sum.inr false)
    rw [gtiUtilityReal_trash, mul_zero, hp1_bot, zero_add] at h
    exact h
  -- Average gold share `< 1 / Q ≤ 1 / 100`, so some agent `j0` has `x j0 gold ≤ 1 / Q`
  have hQpos : (0 : ℝ) < (paramQ n U E : ℝ) := by
    exact_mod_cast (show 0 < paramQ n U E by have := paramQ_ge hn hU hE; omega)
  have hQ100 : (100 : ℝ) ≤ (paramQ n U E : ℝ) := by exact_mod_cast paramQ_ge hn hU hE
  have hK200 : (200 : ℝ) ≤ (paramK n U E : ℝ) := by exact_mod_cast paramK_ge hn hU hE
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hSTop_lt : (paramSTop n U E : ℝ) < (paramN' n U E : ℝ) / (paramQ n U E : ℝ) := by
    rw [lt_div_iff₀ hQpos]
    have hnat : paramSTop n U E * paramQ n U E < paramN' n U E := by
      unfold paramSTop paramN' paramR' paramR0
      have hM := paramMInterp_pos hn hU hE
      have heq : n * ((paramQ n U E + 2) * paramMInterp n U E) + paramMInterp n U E =
          paramMInterp n U E * n * paramQ n U E + 2 * n * paramMInterp n U E + paramMInterp n U E := by ring
      omega
    exact_mod_cast hnat
  have hj0_exists : ∃ j0 : GTIAgent n U E, x j0 (Sum.inr true) ≤ 1 / (paramQ n U E : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum : (paramN' n U E : ℝ) * (1 / (paramQ n U E : ℝ)) <
        ∑ k : GTIAgent n U E, x k (Sum.inr true) := by
      have hne : (Finset.univ : Finset (GTIAgent n U E)).Nonempty :=
        ⟨Sum.inl (⟨0, by omega⟩, ⟨0, by have := paramR'_pos hn hU hE; omega⟩), Finset.mem_univ _⟩
      calc (paramN' n U E : ℝ) * (1 / (paramQ n U E : ℝ))
          = ∑ _k : GTIAgent n U E, (1 / (paramQ n U E : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, card_gtiAgent, nsmul_eq_mul]
        _ < ∑ k : GTIAgent n U E, x k (Sum.inr true) :=
            Finset.sum_lt_sum_of_nonempty hne (fun k _ => hall k)
    have hsup := hx_feas.2.2 (Sum.inr true)
    change ∑ k : GTIAgent n U E, x k (Sum.inr true) = (paramSTop n U E : ℝ) at hsup
    rw [hsup] at hsum
    have heq : (paramN' n U E : ℝ) * (1 / (paramQ n U E : ℝ)) =
        (paramN' n U E : ℝ) / (paramQ n U E : ℝ) := by ring
    linarith
  rcases hj0_exists with ⟨j0, hj0⟩
  -- Every agent has `x k gold ≤ 51 / 100`
  have hgold_le : ∀ k : GTIAgent n U E, x k (Sum.inr true) ≤ 51 / 100 := by
    intro k
    have h1 := (gti_util_dot_bounds hn u0 hU hE hu0 j0 (x j0) (hx_feas.1 j0) (hx_feas.2.1 j0)).2
    have h2 := (gti_util_dot_bounds hn u0 hU hE hu0 j0 (x k) (hx_feas.1 k) (hx_feas.2.1 k)).1
    have hef := hx_ef j0 k
    have hη : 1 / (paramQ n U E : ℝ) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 100)]; linarith
    have hδ : 2 * (U : ℝ) / (paramK n U E : ℝ) ≤ (U : ℝ) / 100 := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (paramK n U E : ℝ)) (by norm_num : (0 : ℝ) < 100)]
      nlinarith
    nlinarith
  -- Universal bound `w0 k * U ≤ p1 gold`
  have hw0_le : ∀ k : GTIAgent n U E, w0 k * (U : ℝ) ≤ p1 (Sum.inr true) := by
    intro k
    have h1mg : (49 : ℝ) / 100 ≤ 1 - x k (Sum.inr true) := by linarith [hgold_le k]
    have h1mg_pos : 0 < 1 - x k (Sum.inr true) := by linarith
    have hu_ub := (gti_util_dot_bounds hn u0 hU hE hu0 k (x k) (hx_feas.1 k) (hx_feas.2.1 k)).2
    have hopt : w0 k * ∑ t : GTIGood n, gtiUtilityReal hn u0 U E k t * x k t =
        (∑ t : GTIGood n, p1 t * x k t) + α1 k := by
      calc w0 k * ∑ t : GTIGood n, gtiUtilityReal hn u0 U E k t * x k t
          = ∑ t : GTIGood n, (w0 k * gtiUtilityReal hn u0 U E k t) * x k t := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t : GTIGood n, (p1 t + α1 k) * x k t :=
            Finset.sum_congr rfl fun t _ => by
              rcases lt_or_eq_of_le (hx_feas.1 k t) with hpos | h0
              · rw [hcs1 k t hpos]
              · simp [← h0]
        _ = (∑ t : GTIGood n, p1 t * x k t) + α1 k * ∑ t : GTIGood n, x k t := by
            simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ t : GTIGood n, p1 t * x k t) + α1 k := by rw [hx_feas.2.1 k, mul_one]
    have hgold_feas : w0 k * (2 * (U : ℝ)) ≤ p1 (Sum.inr true) + α1 k := by
      have h := hfeas1 k (Sum.inr true)
      rwa [gtiUtilityReal_gold hn u0 hU hE] at h
    have hp_ge : p1 (Sum.inr true) * x k (Sum.inr true) ≤ ∑ t : GTIGood n, p1 t * x k t :=
      Finset.single_le_sum (fun t _ => mul_nonneg (hp1_nn t) (hx_feas.1 k t)) (Finset.mem_univ _)
    have hmul : w0 k * (U : ℝ) * (1 - x k (Sum.inr true)) ≤
        p1 (Sum.inr true) * (1 - x k (Sum.inr true)) := by
      nlinarith [hw0 k]
    exact le_of_mul_le_mul_right hmul h1mg_pos
  have hp1_top_pos : 0 < p1 (Sum.inr true) := by
    let hub : GTIAgent n U E := Sum.inl (⟨0, by omega⟩, ⟨0, by have := paramR'_pos hn hU hE; omega⟩)
    have h1 := hw0_le hub
    have h2 : 0 < w0 hub * (U : ℝ) := mul_pos (hw0 hub) hUpos
    linarith
  -- Unpack `gtiNormDual` (whose denominator `s = p1 (Sum.inr true) > 0`)
  dsimp only [gtiNormDual]
  change (∀ k, 0 < w0 k / p1 (Sum.inr true)) ∧
    (∀ k, w0 k / p1 (Sum.inr true) ≤ 1 / (U : ℝ)) ∧
    (∀ t, 0 ≤ p1 t / p1 (Sum.inr true)) ∧
    p1 (Sum.inr false) / p1 (Sum.inr true) = 0 ∧
    p1 (Sum.inr true) / p1 (Sum.inr true) = 1 ∧
    (∀ k, 0 ≤ α1 k / p1 (Sum.inr true)) ∧
    (∀ k t, w0 k / p1 (Sum.inr true) * gtiUtilityReal hn u0 U E k t ≤
      p1 t / p1 (Sum.inr true) + α1 k / p1 (Sum.inr true)) ∧
    (∀ k t, 0 < x k t → w0 k / p1 (Sum.inr true) * gtiUtilityReal hn u0 U E k t =
      p1 t / p1 (Sum.inr true) + α1 k / p1 (Sum.inr true))
  refine ⟨fun k => div_pos (hw0 k) hp1_top_pos, fun k => ?_,
    fun t => div_nonneg (hp1_nn t) hp1_top_pos.le,
    by rw [hp1_bot, zero_div], div_self hp1_top_pos.ne',
    fun k => div_nonneg (hα1_nn k) hp1_top_pos.le, fun k t => ?_, fun k t hpos => ?_⟩
  · rw [div_le_div_iff₀ hp1_top_pos hUpos, one_mul]
    exact hw0_le k
  · rw [← add_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hfeas1 k t) hp1_top_pos.le
  · rw [← add_div, div_mul_eq_mul_div, hcs1 k t hpos]

/-- Explicit spending of agent `k` under prices `p`. -/
def gtiSpend {n U E : ℕ} (p : GTIGood n → ℝ) (x : GTIAgent n U E → GTIGood n → ℝ)
    (k : GTIAgent n U E) : ℝ :=
  ∑ t : GTIGood n, p t * x k t

/-- Global average spending `B = (1 / N') ∑_k p(x_k)`. -/
noncomputable def gtiAvgSpend {n U E : ℕ} (p : GTIGood n → ℝ) (x : GTIAgent n U E → GTIGood n → ℝ) : ℝ :=
  (∑ k : GTIAgent n U E, gtiSpend p x k) / (paramN' n U E : ℝ)

/-- Parameter `Δ_p = 6 / L + 42 * L / K`. -/
noncomputable def paramDeltaP (n U E : ℕ) : ℝ :=
  6 / (paramL n U E : ℝ) + 42 * (paramL n U E : ℝ) / (paramK n U E : ℝ)

/-- Lemma 2 (Spending Equalization via Star Interpolation):
In the normalized dual of Lemma 1, every pair of agents has spending within
`4 / L + 12 * L / K ≤ Δ_p`, and every agent's spending is within `Δ_p` of `B`. -/
theorem gti_lemma2_spending_oscillation
    {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hU : 1 ≤ U) (hE : 1 ≤ E) (hu0 : ∀ i g, u0 i g + 1 ≤ U)
    (x : GTIAgent n U E → GTIGood n → ℝ)
    (hx_feas : IsTypeFeasible (gtiSupply n U E) x)
    (hx_ef : IsApproxEF (gtiUtilityReal hn u0 U E) (2 * (U : ℝ) / (paramK n U E : ℝ)) x)
    (w : GTIAgent n U E → ℝ) (p : GTIGood n → ℝ) (α : GTIAgent n U E → ℝ)
    (hw_pos : ∀ k, 0 < w k)
    (hw_ub : ∀ k, w k ≤ 1 / (U : ℝ))
    (hfeas : ∀ k t, w k * gtiUtilityReal hn u0 U E k t ≤ p t + α k)
    (hcs : ∀ k t, 0 < x k t → w k * gtiUtilityReal hn u0 U E k t = p t + α k) :
    (∀ k1 k2 : GTIAgent n U E,
      |gtiSpend p x k1 - gtiSpend p x k2| ≤
        4 / (paramL n U E : ℝ) + 12 * (paramL n U E : ℝ) / (paramK n U E : ℝ)) ∧
    (4 / (paramL n U E : ℝ) + 12 * (paramL n U E : ℝ) / (paramK n U E : ℝ) ≤ paramDeltaP n U E) ∧
    (∀ k : GTIAgent n U E, |gtiSpend p x k - gtiAvgSpend p x| ≤ paramDeltaP n U E) := by
  let L : ℝ := (paramL n U E : ℝ)
  let K : ℝ := (paramK n U E : ℝ)
  let δ : ℝ := 2 * (U : ℝ) / K
  have hLpos : 0 < L := Nat.cast_pos.mpr (by have := paramL_ge hn hU hE; omega)
  have hKpos : 0 < K := Nat.cast_pos.mpr (by have := paramK_ge hn hU hE; omega)
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hδ_nn : 0 ≤ δ := by positivity
  -- Dual optimality difference lemma for any two agents `a, b`
  have hdual_diff : ∀ a b : GTIAgent n U E,
      gtiSpend p x a - gtiSpend p x b ≤
      w a * ((∑ t, gtiUtilityReal hn u0 U E a t * x a t) -
             (∑ t, gtiUtilityReal hn u0 U E a t * x b t)) := by
    intro a b
    have heq_a : w a * ∑ t, gtiUtilityReal hn u0 U E a t * x a t = gtiSpend p x a + α a := by
      calc w a * ∑ t, gtiUtilityReal hn u0 U E a t * x a t
          = ∑ t, (w a * gtiUtilityReal hn u0 U E a t) * x a t := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t, (p t + α a) * x a t :=
            Finset.sum_congr rfl fun t _ => by
              rcases lt_or_eq_of_le (hx_feas.1 a t) with hpos | h0
              · rw [hcs a t hpos]
              · simp [← h0]
        _ = gtiSpend p x a + α a * ∑ t, x a t := by
            simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, gtiSpend]
        _ = gtiSpend p x a + α a := by rw [hx_feas.2.1 a, mul_one]
    have hle_b : w a * ∑ t, gtiUtilityReal hn u0 U E a t * x b t ≤ gtiSpend p x b + α a := by
      calc w a * ∑ t, gtiUtilityReal hn u0 U E a t * x b t
          = ∑ t, (w a * gtiUtilityReal hn u0 U E a t) * x b t := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
        _ ≤ ∑ t, (p t + α a) * x b t :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hfeas a t) (hx_feas.1 b t)
        _ = gtiSpend p x b + α a * ∑ t, x b t := by
            simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, gtiSpend]
        _ = gtiSpend p x b + α a := by rw [hx_feas.2.1 b, mul_one]
    linarith
  -- Hub clone `0^(0)`
  let hub : GTIAgent n U E := Sum.inl (⟨0, by omega⟩, ⟨0, by have := paramR'_pos hn hU hE; omega⟩)
  -- Helper: single-ray bound from `hub` to any point on ray `(j, r)`
  have hray_bound : ∀ (j : Fin (n - 1)) (r : Fin (paramR' n U E)),
      let ray : ℕ → GTIAgent n U E := fun s =>
        if h0 : s = 0 then hub
        else if hlt : s < paramL n U E then Sum.inr (j, ⟨s - 1, by omega⟩)
        else Sum.inl (⟨j.1 + 1, by omega⟩, r)
      ∀ m : ℕ, m ≤ paramL n U E →
        |gtiSpend p x (ray m) - gtiSpend p x hub| ≤ 2 / L + 6 * L / K := by
    intro j r ray
    let i : Fin n := ⟨j.1 + 1, by omega⟩
    let phi : (GTIGood n → ℝ) → ℝ := fun y =>
      ∑ g : Fin n, ((u0 i g : ℝ) - (u0 ⟨0, by omega⟩ g : ℝ)) * y (Sum.inl g)
    have hphi_abs : ∀ y : GTIGood n → ℝ, (∀ t, 0 ≤ y t) → (∑ t, y t = 1) →
        |phi y| ≤ (U : ℝ) := by
      intro y hy_nn hy_sum
      calc |phi y|
          ≤ ∑ g : Fin n, |((u0 i g : ℝ) - (u0 ⟨0, by omega⟩ g : ℝ)) * y (Sum.inl g)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ g : Fin n, (U : ℝ) * y (Sum.inl g) := by
            refine Finset.sum_le_sum fun g _ => ?_
            rw [abs_mul, abs_of_nonneg (hy_nn (Sum.inl g))]
            refine mul_le_mul_of_nonneg_right ?_ (hy_nn _)
            have h1 : (u0 i g : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by have := hu0 i g; omega : u0 i g ≤ U)
            have h2 : (u0 ⟨0, by omega⟩ g : ℝ) ≤ (U : ℝ) := by
              exact_mod_cast (by have := hu0 ⟨0, by omega⟩ g; omega : u0 ⟨0, by omega⟩ g ≤ U)
            rw [abs_le]
            exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (u0 i g)],
                   by linarith [Nat.cast_nonneg (α := ℝ) (u0 ⟨0, by omega⟩ g)]⟩
        _ = (U : ℝ) * ∑ g : Fin n, y (Sum.inl g) := (Finset.mul_sum _ _ _).symm
        _ ≤ (U : ℝ) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg U)
            rw [Fintype.sum_sum_type, Fintype.sum_bool] at hy_sum
            linarith [hy_nn (Sum.inr true), hy_nn (Sum.inr false)]
        _ = (U : ℝ) := mul_one _
    -- Exact formula for `gtiUtilityReal (ray s) (Sum.inl g)` for `s ≤ paramL n U E`
    have hray_real : ∀ (s : ℕ) (hs : s ≤ paramL n U E) (g : Fin n),
        gtiUtilityReal hn u0 U E (ray s) (Sum.inl g) =
        ((L - (s : ℝ)) * ((u0 ⟨0, by omega⟩ g : ℝ) + 1) +
          (s : ℝ) * ((u0 i g : ℝ) + 1)) / L := by
      intro s hs g
      by_cases h0 : s = 0
      · subst h0
        simp only [ray, ↓reduceDIte, hub, gtiUtilityReal_clone hn u0 hU hE]
        push_cast; field_simp [hLpos.ne']; ring
      · by_cases hlt : s < paramL n U E
        · simp only [ray, h0, hlt, ↓reduceDIte]
          rw [gtiUtilityReal_interp hn u0 hU hE]
          have hsub : s - 1 + 1 = s := by omega
          simp only [hsub, L, i]
        · have heq : s = paramL n U E := by omega
          subst heq
          simp only [ray, h0, lt_irrefl, ↓reduceDIte, gtiUtilityReal_clone hn u0 hU hE]
          dsimp only [L, i]
          field_simp [hLpos.ne']; ring
    -- Step utility difference: `u(ray (s+1)) · y - u(ray s) · y = phi y / L`
    have hstep_u : ∀ (s : ℕ) (hs : s < paramL n U E) (y : GTIGood n → ℝ),
        (∑ t : GTIGood n, gtiUtilityReal hn u0 U E (ray (s + 1)) t * y t) -
        (∑ t : GTIGood n, gtiUtilityReal hn u0 U E (ray s) t * y t) =
        phi y / L := by
      intro s hs y
      rw [← Finset.sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [gtiUtilityReal_gold hn u0 hU hE, gtiUtilityReal_trash, sub_self, add_zero]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hray_real (s + 1) (by omega) g, hray_real s (by omega) g]
      push_cast
      field_simp [hLpos.ne']
      ring
    -- Define `Δ s := phi (x (ray (s+1))) - phi (x (ray s))`
    let Δ : ℕ → ℝ := fun s => phi (x (ray (s + 1))) - phi (x (ray s))
    have hΔ_lb : ∀ s : ℕ, s < paramL n U E → -2 * L * δ ≤ Δ s := by
      intro s hs
      have hef1 := hx_ef (ray s) (ray (s + 1))
      have hef2 := hx_ef (ray (s + 1)) (ray s)
      have h1 := hstep_u s hs (x (ray (s + 1)))
      have h2 := hstep_u s hs (x (ray s))
      have hdiv : -2 * δ ≤ Δ s / L := by
        have : Δ s / L = phi (x (ray (s + 1))) / L - phi (x (ray s)) / L := by
          dsimp only [Δ]; ring
        linarith
      rw [le_div_iff₀ hLpos] at hdiv
      linarith
    have hstep_spend : ∀ s : ℕ, s < paramL n U E →
        |gtiSpend p x (ray (s + 1)) - gtiSpend p x (ray s)| ≤
        (1 / (U : ℝ)) * (δ + max (Δ s) 0 / L) := by
      intro s hs
      have h1 := hstep_u s hs (x (ray (s + 1)))
      have h2 := hstep_u s hs (x (ray s))
      have hΔ_div : Δ s / L = phi (x (ray (s + 1))) / L - phi (x (ray s)) / L := by
        dsimp only [Δ]; ring
      have hΔ_le : Δ s / L ≤ max (Δ s) 0 / L :=
        div_le_div_of_nonneg_right (le_max_left _ _) hLpos.le
      have hbr_nn : 0 ≤ δ + max (Δ s) 0 / L :=
        add_nonneg hδ_nn (div_nonneg (le_max_right _ _) hLpos.le)
      rw [abs_le]
      constructor
      · -- Downward step: `spend(ray s) - spend(ray (s+1)) ≤ ...`
        have hd := hdual_diff (ray s) (ray (s + 1))
        have hef := hx_ef (ray (s + 1)) (ray s)
        have hu_diff : (∑ t, gtiUtilityReal hn u0 U E (ray s) t * x (ray s) t) -
            (∑ t, gtiUtilityReal hn u0 U E (ray s) t * x (ray (s + 1)) t) ≤
            δ + max (Δ s) 0 / L := by linarith
        have hmul1 : w (ray s) * ((∑ t, gtiUtilityReal hn u0 U E (ray s) t * x (ray s) t) -
            (∑ t, gtiUtilityReal hn u0 U E (ray s) t * x (ray (s + 1)) t)) ≤
            w (ray s) * (δ + max (Δ s) 0 / L) :=
          mul_le_mul_of_nonneg_left hu_diff (hw_pos _).le
        have hmul2 : w (ray s) * (δ + max (Δ s) 0 / L) ≤ (1 / (U : ℝ)) * (δ + max (Δ s) 0 / L) :=
          mul_le_mul_of_nonneg_right (hw_ub _) hbr_nn
        linarith
      · -- Upward step: `spend(ray (s+1)) - spend(ray s) ≤ ...`
        have hd := hdual_diff (ray (s + 1)) (ray s)
        have hef := hx_ef (ray s) (ray (s + 1))
        have hu_diff : (∑ t, gtiUtilityReal hn u0 U E (ray (s + 1)) t * x (ray (s + 1)) t) -
            (∑ t, gtiUtilityReal hn u0 U E (ray (s + 1)) t * x (ray s) t) ≤
            δ + max (Δ s) 0 / L := by linarith
        have hmul1 : w (ray (s + 1)) * ((∑ t, gtiUtilityReal hn u0 U E (ray (s + 1)) t * x (ray (s + 1)) t) -
            (∑ t, gtiUtilityReal hn u0 U E (ray (s + 1)) t * x (ray s) t)) ≤
            w (ray (s + 1)) * (δ + max (Δ s) 0 / L) :=
          mul_le_mul_of_nonneg_left hu_diff (hw_pos _).le
        have hmul2 : w (ray (s + 1)) * (δ + max (Δ s) 0 / L) ≤ (1 / (U : ℝ)) * (δ + max (Δ s) 0 / L) :=
          mul_le_mul_of_nonneg_right (hw_ub _) hbr_nn
        linarith
    -- Telescope `spend` and `phi` over `0..m`
    have htele_spend : ∀ m : ℕ, m ≤ paramL n U E →
        |gtiSpend p x (ray m) - gtiSpend p x hub| ≤
        ∑ s ∈ Finset.range m, |gtiSpend p x (ray (s + 1)) - gtiSpend p x (ray s)| := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [ray]
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ]
        have htri : |gtiSpend p x (ray (k + 1)) - gtiSpend p x hub| ≤
            |gtiSpend p x (ray k) - gtiSpend p x hub| +
            |gtiSpend p x (ray (k + 1)) - gtiSpend p x (ray k)| := by
          have heq : (gtiSpend p x (ray k) - gtiSpend p x hub) +
              (gtiSpend p x (ray (k + 1)) - gtiSpend p x (ray k)) =
              gtiSpend p x (ray (k + 1)) - gtiSpend p x hub := by ring
          rw [← heq]
          exact abs_add_le _ _
        linarith [ih (by omega)]
    have htele_phi : ∀ m : ℕ,
        ∑ s ∈ Finset.range m, Δ s = phi (x (ray m)) - phi (x (ray 0)) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [Δ]; ring
    intro m hm
    have h1 := htele_spend m hm
    have h2 : ∑ s ∈ Finset.range m, |gtiSpend p x (ray (s + 1)) - gtiSpend p x (ray s)| ≤
        ∑ s ∈ Finset.range m, (1 / (U : ℝ)) * (δ + max (Δ s) 0 / L) :=
      Finset.sum_le_sum fun s hs => hstep_spend s (by have := Finset.mem_range.mp hs; omega)
    have h3 : ∑ s ∈ Finset.range m, max (Δ s) 0 ≤
        (phi (x (ray m)) - phi (x (ray 0))) + (m : ℝ) * (2 * L * δ) := by
      calc ∑ s ∈ Finset.range m, max (Δ s) 0
          ≤ ∑ s ∈ Finset.range m, (Δ s + 2 * L * δ) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hlb := hΔ_lb s (by have := Finset.mem_range.mp hs; omega)
            have h2Lδ : 0 ≤ 2 * L * δ := by positivity
            exact max_le (by linarith) (by linarith)
        _ = (∑ s ∈ Finset.range m, Δ s) + (m : ℝ) * (2 * L * δ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (phi (x (ray m)) - phi (x (ray 0))) + (m : ℝ) * (2 * L * δ) := by rw [htele_phi m]
    have hphi_diff : phi (x (ray m)) - phi (x (ray 0)) ≤ 2 * (U : ℝ) := by
      have ha := abs_le.mp (hphi_abs _ (hx_feas.1 (ray m)) (hx_feas.2.1 (ray m)))
      have hb := abs_le.mp (hphi_abs _ (hx_feas.1 (ray 0)) (hx_feas.2.1 (ray 0)))
      linarith
    have hmL : (m : ℝ) ≤ L := Nat.cast_le.mpr hm
    have hsum_pos : ∑ s ∈ Finset.range m, max (Δ s) 0 ≤ 2 * (U : ℝ) + 2 * L * L * δ := by
      have hmul : (m : ℝ) * (2 * L * δ) ≤ L * (2 * L * δ) :=
        mul_le_mul_of_nonneg_right hmL (by positivity)
      linarith
    have hsum_step : ∑ s ∈ Finset.range m, (1 / (U : ℝ)) * (δ + max (Δ s) 0 / L) =
        (1 / (U : ℝ)) * ((m : ℝ) * δ + (∑ s ∈ Finset.range m, max (Δ s) 0) / L) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.sum_div]
    have hdiv_bound : (∑ s ∈ Finset.range m, max (Δ s) 0) / L ≤ 2 * (U : ℝ) / L + 2 * L * δ := by
      rw [div_le_iff₀ hLpos]
      have heq : (2 * (U : ℝ) / L + 2 * L * δ) * L = 2 * (U : ℝ) + 2 * L * L * δ := by
        field_simp [hLpos.ne']
      linarith
    have hfinal : (1 / (U : ℝ)) * ((m : ℝ) * δ + (∑ s ∈ Finset.range m, max (Δ s) 0) / L) ≤
        2 / L + 6 * L / K := by
      have hinner : (m : ℝ) * δ + (∑ s ∈ Finset.range m, max (Δ s) 0) / L ≤
          2 * (U : ℝ) / L + 3 * L * δ := by
        have : (m : ℝ) * δ ≤ L * δ := mul_le_mul_of_nonneg_right hmL hδ_nn
        linarith
      have hscaled := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 1 / (U : ℝ))
      have hsimp : (1 / (U : ℝ)) * (2 * (U : ℝ) / L + 3 * L * δ) = 2 / L + 6 * L / K := by
        dsimp only [δ]
        field_simp [hUpos.ne', hLpos.ne', hKpos.ne']
        ring
      linarith
    linarith
  -- Every agent `k` is within `2 / L + 6 * L / K` of `hub`
  have hto_hub : ∀ k : GTIAgent n U E, |gtiSpend p x k - gtiSpend p x hub| ≤ 2 / L + 6 * L / K := by
    intro k
    rcases k with ⟨i, r⟩ | ⟨j, ℓ⟩
    · by_cases hi0 : i.1 = 0
      · -- Clone of agent `0`: identical utility vector to `hub`
        have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hu_same : ∀ t, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t =
            gtiUtilityReal hn u0 U E hub t := fun t => by
          rcases t with g | b
          · simp [hub, hi_eq, gtiUtilityReal_clone hn u0 hU hE]
          · cases b
            · simp [gtiUtilityReal_trash]
            · simp [gtiUtilityReal_gold hn u0 hU hE]
        have h1 : gtiSpend p x (Sum.inl (i, r)) - gtiSpend p x hub ≤ (1 / (U : ℝ)) * δ := by
          have hd := hdual_diff (Sum.inl (i, r)) hub
          have hef := hx_ef hub (Sum.inl (i, r))
          have hsame1 : ∑ t, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t =
              ∑ t, gtiUtilityReal hn u0 U E hub t * x (Sum.inl (i, r)) t :=
            Finset.sum_congr rfl fun t _ => by rw [hu_same t]
          have hsame2 : ∑ t, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x hub t =
              ∑ t, gtiUtilityReal hn u0 U E hub t * x hub t :=
            Finset.sum_congr rfl fun t _ => by rw [hu_same t]
          have hdiff : (∑ t, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t) -
              (∑ t, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x hub t) ≤ δ := by linarith
          have hm1 := mul_le_mul_of_nonneg_left hdiff (hw_pos (Sum.inl (i, r))).le
          have hm2 := mul_le_mul_of_nonneg_right (hw_ub (Sum.inl (i, r))) hδ_nn
          linarith
        have h2 : gtiSpend p x hub - gtiSpend p x (Sum.inl (i, r)) ≤ (1 / (U : ℝ)) * δ := by
          have hd := hdual_diff hub (Sum.inl (i, r))
          have hef := hx_ef (Sum.inl (i, r)) hub
          have hsame1 : ∑ t, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t =
              ∑ t, gtiUtilityReal hn u0 U E hub t * x (Sum.inl (i, r)) t :=
            Finset.sum_congr rfl fun t _ => by rw [hu_same t]
          have hsame2 : ∑ t, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x hub t =
              ∑ t, gtiUtilityReal hn u0 U E hub t * x hub t :=
            Finset.sum_congr rfl fun t _ => by rw [hu_same t]
          have hdiff : (∑ t, gtiUtilityReal hn u0 U E hub t * x hub t) -
              (∑ t, gtiUtilityReal hn u0 U E hub t * x (Sum.inl (i, r)) t) ≤ δ := by linarith
          have hm1 := mul_le_mul_of_nonneg_left hdiff (hw_pos hub).le
          have hm2 := mul_le_mul_of_nonneg_right (hw_ub hub) hδ_nn
          linarith
        have hsimp : (1 / (U : ℝ)) * δ = 2 / K := by
          dsimp only [δ]; field_simp [hUpos.ne', hKpos.ne']
        have hle_ray : 2 / K ≤ 2 / L + 6 * L / K := by
          have hL1 : (1 : ℝ) ≤ L := by
            change ((1 : ℕ) : ℝ) ≤ (paramL n U E : ℝ)
            exact Nat.cast_le.mpr (by have := paramL_ge hn hU hE; omega)
          have h1' : 2 / K ≤ 6 * L / K := div_le_div_of_nonneg_right (by linarith) hKpos.le
          have h2' : 0 ≤ 2 / L := by positivity
          linarith
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      · -- Clone of agent `i ≥ 1`: endpoint `s = L` of ray `(i - 1, r)`
        let j : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
        have hb := hray_bound j r (paramL n U E) le_rfl
        have hL0 : paramL n U E ≠ 0 := by have := paramL_ge hn hU hE; omega
        have hi_eq : (⟨j.1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j]; omega)
        simpa [hL0, hi_eq] using hb
    · -- Interpolating agent `(j, ℓ)`: point `s = ℓ + 1` of ray `(j, 0)`
      let r0 : Fin (paramR' n U E) := ⟨0, by have := paramR'_pos hn hU hE; omega⟩
      have hb := hray_bound j r0 (ℓ.1 + 1) (by omega)
      have h0 : ℓ.1 + 1 ≠ 0 := Nat.succ_ne_zero _
      have hlt : ℓ.1 + 1 < paramL n U E := by have := paramL_ge hn hU hE; omega
      have hℓ_eq : (⟨ℓ.1 + 1 - 1, by omega⟩ : Fin (paramL n U E - 1)) = ℓ := by
        apply Fin.ext; dsimp only; omega
      simpa [h0, hlt, hℓ_eq] using hb
  -- Two-ray triangle inequality
  have hpair : ∀ k1 k2 : GTIAgent n U E,
      |gtiSpend p x k1 - gtiSpend p x k2| ≤ 4 / L + 12 * L / K := by
    intro k1 k2
    have h1 := hto_hub k1
    have h2 := hto_hub k2
    have htri : |gtiSpend p x k1 - gtiSpend p x k2| ≤
        |gtiSpend p x k1 - gtiSpend p x hub| + |gtiSpend p x k2 - gtiSpend p x hub| := by
      have := abs_sub_le (gtiSpend p x k1) (gtiSpend p x hub) (gtiSpend p x k2)
      rwa [abs_sub_comm (gtiSpend p x hub) (gtiSpend p x k2)] at this
    have hsum_eq : (2 / L + 6 * L / K) + (2 / L + 6 * L / K) = 4 / L + 12 * L / K := by ring
    linarith
  have hΔp_le : 4 / L + 12 * L / K ≤ paramDeltaP n U E := by
    unfold paramDeltaP
    have h1 : 4 / L ≤ 6 / L := div_le_div_of_nonneg_right (by norm_num) hLpos.le
    have h2 : 12 * L / K ≤ 42 * L / K := div_le_div_of_nonneg_right (by linarith) hKpos.le
    linarith
  have havg : ∀ k : GTIAgent n U E, |gtiSpend p x k - gtiAvgSpend p x| ≤ paramDeltaP n U E := by
    intro k
    have hNpos : (0 : ℝ) < (paramN' n U E : ℝ) := by
      exact_mod_cast (show 0 < paramN' n U E by have := paramN'_pos hn hU hE; omega)
    have hdiff : gtiSpend p x k - gtiAvgSpend p x =
        (∑ k' : GTIAgent n U E, (gtiSpend p x k - gtiSpend p x k')) / (paramN' n U E : ℝ) := by
      unfold gtiAvgSpend
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_gtiAgent, nsmul_eq_mul]
      field_simp [hNpos.ne']
    rw [hdiff, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    calc |∑ k' : GTIAgent n U E, (gtiSpend p x k - gtiSpend p x k')|
        ≤ ∑ k' : GTIAgent n U E, |gtiSpend p x k - gtiSpend p x k'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k' : GTIAgent n U E, paramDeltaP n U E :=
          Finset.sum_le_sum fun k' _ => le_trans (hpair k k') hΔp_le
      _ = paramDeltaP n U E * (paramN' n U E : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, card_gtiAgent, nsmul_eq_mul, mul_comm]
  exact ⟨hpair, hΔp_le, havg⟩

/-- Lemma 3 (Lower Bound on `B`, Real-Good Price Cap, and Weight Floor). -/
theorem gti_lemma3_budget_price_weight
    {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hU : 1 ≤ U) (hE : 1 ≤ E) (hu0 : ∀ i g, u0 i g + 1 ≤ U)
    (x : GTIAgent n U E → GTIGood n → ℝ)
    (hx_feas : IsTypeFeasible (gtiSupply n U E) x)
    (w : GTIAgent n U E → ℝ) (p : GTIGood n → ℝ) (α : GTIAgent n U E → ℝ)
    (hp_nn : ∀ t, 0 ≤ p t)
    (hp_top : p (Sum.inr true) = 1)
    (hα_nn : ∀ k, 0 ≤ α k)
    (hcs : ∀ k t, 0 < x k t → w k * gtiUtilityReal hn u0 U E k t = p t + α k)
    (hosc : ∀ k : GTIAgent n U E, |gtiSpend p x k - gtiAvgSpend p x| ≤ paramDeltaP n U E) :
    let B := gtiAvgSpend p x
    1 / (2 * (paramQ n U E : ℝ)) ≤ B ∧
    0 < B ∧
    paramDeltaP n U E ≤ 1 / (4 * (paramQ n U E : ℝ)) ∧
    paramDeltaP n U E ≤ B / 2 ∧
    (∀ g : Fin n, p (Sum.inl g) / B ≤ 2 * (n : ℝ)) ∧
    (∀ k : GTIAgent n U E, 1 / (4 * (U : ℝ)) ≤ w k / B) := by
  intro B
  have hQpos : (0 : ℝ) < (paramQ n U E : ℝ) := by
    exact_mod_cast (show 0 < paramQ n U E by have := paramQ_ge hn hU hE; omega)
  have hLpos : (0 : ℝ) < (paramL n U E : ℝ) := by
    exact_mod_cast (show 0 < paramL n U E by have := paramL_ge hn hU hE; omega)
  have hKpos : (0 : ℝ) < (paramK n U E : ℝ) := by
    exact_mod_cast (show 0 < paramK n U E by have := paramK_ge hn hU hE; omega)
  have hNpos : (0 : ℝ) < (paramN' n U E : ℝ) := by
    exact_mod_cast (show 0 < paramN' n U E by have := paramN'_pos hn hU hE; omega)
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (show 0 < E by omega)
  have hR0pos : (0 : ℝ) < (paramR0 n U E : ℝ) := by
    exact_mod_cast (show 0 < paramR0 n U E by have := paramR0_pos hn hU hE; omega)
  -- Market clearing identity: `N' * B = ∑ t, S_t * p_t`
  have hNB_eq : (paramN' n U E : ℝ) * B = ∑ t : GTIGood n, (gtiSupply n U E t : ℝ) * p t := by
    have h1 : (paramN' n U E : ℝ) * B = ∑ k : GTIAgent n U E, gtiSpend p x k := by
      dsimp only [B, gtiAvgSpend]; field_simp [hNpos.ne']
    rw [h1]
    unfold gtiSpend
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, hx_feas.2.2 t, mul_comm]
  have hN_ub : (paramN' n U E : ℝ) ≤ 2 * (paramQ n U E : ℝ) * (paramR0 n U E : ℝ) * (n : ℝ) := by
    exact_mod_cast paramN'_le_two_Q_R0_n hn hU hE
  -- 1. `B ≥ 1 / (2 Q)`
  have hB_lb : 1 / (2 * (paramQ n U E : ℝ)) ≤ B := by
    have hge : (paramSTop n U E : ℝ) * p (Sum.inr true) ≤
        ∑ t : GTIGood n, (gtiSupply n U E t : ℝ) * p t :=
      Finset.single_le_sum (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hp_nn t)) (Finset.mem_univ _)
    rw [hp_top, mul_one, ← hNB_eq] at hge
    have hST : (paramSTop n U E : ℝ) = (paramR0 n U E : ℝ) * (n : ℝ) := by
      unfold paramSTop; push_cast; rfl
    rw [hST] at hge
    have hB_nn : 0 ≤ B := by
      have : 0 ≤ (paramN' n U E : ℝ) * B := by linarith [mul_pos hR0pos hnpos]
      exact nonneg_of_mul_nonneg_right this hNpos
    have hmul : (paramR0 n U E : ℝ) * (n : ℝ) ≤
        2 * (paramQ n U E : ℝ) * (paramR0 n U E : ℝ) * (n : ℝ) * B := by
      nlinarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (paramQ n U E : ℝ))]
    have hpos_Rn : 0 < (paramR0 n U E : ℝ) * (n : ℝ) := mul_pos hR0pos hnpos
    nlinarith
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_lb
  -- 2. `Δ_p ≤ 1 / (4 Q) ≤ B / 2`
  have hΔp_ub : paramDeltaP n U E ≤ 1 / (4 * (paramQ n U E : ℝ)) := by
    unfold paramDeltaP
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
    have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
    have hE2 : (1 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith
    have hnU : (1 : ℝ) ≤ (n : ℝ) * (U : ℝ) := by nlinarith
    have hprod : (1 : ℝ) ≤ (n : ℝ) * (U : ℝ) * (E : ℝ) ^ 2 := by nlinarith
    have h1 : 6 / (paramL n U E : ℝ) ≤ 1 / (8 * (paramQ n U E : ℝ)) := by
      rw [div_le_div_iff₀ hLpos (by positivity)]
      have hLeq : (paramL n U E : ℝ) =
          768 * (n : ℝ) * (paramQ n U E : ℝ) * (U : ℝ) * (E : ℝ) ^ 2 := by
        unfold paramL; push_cast; ring
      rw [hLeq]
      nlinarith
    have h2 : 42 * (paramL n U E : ℝ) / (paramK n U E : ℝ) ≤ 1 / (8 * (paramQ n U E : ℝ)) := by
      rw [div_le_div_iff₀ hKpos (by positivity)]
      have hKeq : (paramK n U E : ℝ) =
          5376 * (n : ℝ) * (paramQ n U E : ℝ) * (U : ℝ) * (paramL n U E : ℝ) * (E : ℝ) ^ 2 := by
        unfold paramK; push_cast; ring
      rw [hKeq]
      have hQL : 0 < (paramQ n U E : ℝ) * (paramL n U E : ℝ) := mul_pos hQpos hLpos
      nlinarith
    have hsum : 1 / (8 * (paramQ n U E : ℝ)) + 1 / (8 * (paramQ n U E : ℝ)) =
        1 / (4 * (paramQ n U E : ℝ)) := by ring
    linarith
  have hΔp_halfB : paramDeltaP n U E ≤ B / 2 := by
    have hhalf : 1 / (4 * (paramQ n U E : ℝ)) = (1 / (2 * (paramQ n U E : ℝ))) / 2 := by ring
    linarith
  -- 3. `p_g / B ≤ 2 n`
  have hp_cap : ∀ g : Fin n, p (Sum.inl g) / B ≤ 2 * (n : ℝ) := by
    intro g
    rw [div_le_iff₀ hB_pos]
    have hge : (paramR n U E : ℝ) * p (Sum.inl g) ≤
        ∑ t : GTIGood n, (gtiSupply n U E t : ℝ) * p t :=
      Finset.single_le_sum (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hp_nn t)) (Finset.mem_univ (Sum.inl g))
    rw [← hNB_eq] at hge
    have hReq : (paramR n U E : ℝ) = (paramQ n U E : ℝ) * (paramR0 n U E : ℝ) := by
      unfold paramR; push_cast; rfl
    have hRpos : 0 < (paramR n U E : ℝ) := by rw [hReq]; positivity
    have hmul : (paramR n U E : ℝ) * p (Sum.inl g) ≤ (paramR n U E : ℝ) * (2 * (n : ℝ) * B) := by
      have hNB_le : (paramN' n U E : ℝ) * B ≤ 2 * (paramQ n U E : ℝ) * (paramR0 n U E : ℝ) * (n : ℝ) * B :=
        mul_le_mul_of_nonneg_right hN_ub hB_pos.le
      have hrhs : 2 * (paramQ n U E : ℝ) * (paramR0 n U E : ℝ) * (n : ℝ) * B =
          (paramR n U E : ℝ) * (2 * (n : ℝ) * B) := by rw [hReq]; ring
      linarith
    exact le_of_mul_le_mul_left hmul hRpos
  -- 4. `w_k / B ≥ 1 / (4 U)`
  have hw_floor : ∀ k : GTIAgent n U E, 1 / (4 * (U : ℝ)) ≤ w k / B := by
    intro k
    have hsp_lb : B / 2 ≤ gtiSpend p x k := by
      have h := (abs_le.mp (hosc k)).1
      linarith
    have hopt : w k * ∑ t : GTIGood n, gtiUtilityReal hn u0 U E k t * x k t =
        gtiSpend p x k + α k := by
      calc w k * ∑ t : GTIGood n, gtiUtilityReal hn u0 U E k t * x k t
          = ∑ t : GTIGood n, (w k * gtiUtilityReal hn u0 U E k t) * x k t := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t : GTIGood n, (p t + α k) * x k t :=
            Finset.sum_congr rfl fun t _ => by
              rcases lt_or_eq_of_le (hx_feas.1 k t) with hpos | h0
              · rw [hcs k t hpos]
              · simp [← h0]
        _ = gtiSpend p x k + α k * ∑ t : GTIGood n, x k t := by
            simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, gtiSpend]
        _ = gtiSpend p x k + α k := by rw [hx_feas.2.1 k, mul_one]
    have hu_ub : ∑ t : GTIGood n, gtiUtilityReal hn u0 U E k t * x k t ≤ 2 * (U : ℝ) := by
      have h1 := (gti_util_dot_bounds hn u0 hU hE hu0 k (x k) (hx_feas.1 k) (hx_feas.2.1 k)).2
      have hxg : x k (Sum.inr true) ≤ 1 := by
        have := Finset.single_le_sum (fun t _ => hx_feas.1 k t) (Finset.mem_univ (Sum.inr true))
        linarith [hx_feas.2.1 k]
      nlinarith
    have hw_nn : 0 ≤ w k := by
      have hpos_rhs : 0 < gtiSpend p x k + α k := by linarith [hα_nn k]
      have hu_nn : 0 ≤ ∑ t : GTIGood n, gtiUtilityReal hn u0 U E k t * x k t :=
        Finset.sum_nonneg fun t _ => mul_nonneg (gtiUtilityReal_nonneg _ _ _ _ _ _) (hx_feas.1 k t)
      by_contra hneg
      push Not at hneg
      have := mul_nonpos_of_nonpos_of_nonneg hneg.le hu_nn
      linarith
    have h2Uw : B / 2 ≤ 2 * (U : ℝ) * w k := by nlinarith [hα_nn k]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (U : ℝ)) hB_pos]
    linarith
  exact ⟨hB_lb, hB_pos, hΔp_ub, hΔp_halfB, hp_cap, hw_floor⟩

/-- Explicit deterministic extractor of `(\hat{x}, p^{HZ})` from a type-level
allocation `x` and normalized dual `(w, p, α)` (Step 4). -/
noncomputable def gtiExtractXBar {n U E : ℕ} (x : GTIAgent n U E → GTIGood n → ℝ)
    (i g : Fin n) : ℝ :=
  (∑ r : Fin (paramR' n U E), x (Sum.inl (i, r)) (Sum.inl g)) / (paramR' n U E : ℝ)

noncomputable def gtiExtractXHat {n U E : ℕ} (x : GTIAgent n U E → GTIGood n → ℝ)
    (i g : Fin n) : ℝ :=
  let xBar := gtiExtractXBar x
  let rSum : Fin n → ℝ := fun a => ∑ h : Fin n, xBar a h
  let cSum : Fin n → ℝ := fun h => ∑ a : Fin n, xBar a h
  let D : ℝ := ∑ a : Fin n, (1 - rSum a)
  xBar i g + (1 - rSum i) * (1 - cSum g) / D

noncomputable def gtiExtractPHZ {n U E : ℕ} (hn : 2 ≤ n)
    (p : GTIGood n → ℝ) (x : GTIAgent n U E → GTIGood n → ℝ) (g : Fin n) : ℝ :=
  let B := gtiAvgSpend p x
  let pHat : Fin n → ℝ := fun h => p (Sum.inl h) / B
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let pMin := Finset.univ.inf' hne pHat
  let θ : ℝ := 1 / (16 * (n : ℝ) * (U : ℝ) * (E : ℝ))
  if pMin ≤ 1 - θ then (pHat g - pMin) / (1 - pMin) else 0

/-- Step 4a: Key error parameter inequality `ε' = Δ_p / B + 2 n γ ≤ θ * ε`. -/
lemma gti_step4_eps_bound {n U E : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) (hE : 1 ≤ E)
    {B : ℝ} (hB_lb : 1 / (2 * (paramQ n U E : ℝ)) ≤ B) (hB_pos : 0 < B) :
    paramDeltaP n U E / B + 2 * (n : ℝ) * ((2 * (n : ℝ) + 1) / (paramQ n U E : ℝ)) ≤
    (1 / (16 * (n : ℝ) * (U : ℝ) * (E : ℝ))) * (1 / (E : ℝ)) := by
  have hQpos : (0 : ℝ) < (paramQ n U E : ℝ) :=
    Nat.cast_pos.mpr (by have := paramQ_ge hn hU hE; omega)
  have hLpos : (0 : ℝ) < (paramL n U E : ℝ) :=
    Nat.cast_pos.mpr (by have := paramL_ge hn hU hE; omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEpos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 2 * (n : ℝ) * ((2 * (n : ℝ) + 1) / (paramQ n U E : ℝ)) ≤
      1 / (32 * (n : ℝ) * (U : ℝ) * (E : ℝ) ^ 2) := by
    have hQeq : (paramQ n U E : ℝ) = 192 * (n : ℝ) ^ 3 * (U : ℝ) * (E : ℝ) ^ 2 := by
      unfold paramQ; push_cast; ring
    have hrew : 2 * (n : ℝ) * ((2 * (n : ℝ) + 1) / (paramQ n U E : ℝ)) =
        (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) / (paramQ n U E : ℝ) := by ring
    rw [hrew, div_le_div_iff₀ hQpos (by positivity), hQeq]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hE2 : (1 : ℝ) ≤ (E : ℝ) ^ 2 := by
      have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
      nlinarith
    have hUE2 : (0 : ℝ) < (U : ℝ) * (E : ℝ) ^ 2 := by positivity
    have hpoly : 64 * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) ≤ 192 * (n : ℝ) ^ 3 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [sq_nonneg (n : ℝ)]
    have hmul := mul_le_mul_of_nonneg_right hpoly hUE2.le
    linarith
  have h2 : paramDeltaP n U E / B ≤ 2 * (paramQ n U E : ℝ) * paramDeltaP n U E := by
    have hΔp_nn : 0 ≤ paramDeltaP n U E := by unfold paramDeltaP; positivity
    rw [div_le_iff₀ hB_pos]
    have h1' : 1 ≤ 2 * (paramQ n U E : ℝ) * B := by
      have := mul_le_mul_of_nonneg_left hB_lb (by positivity : (0 : ℝ) ≤ 2 * (paramQ n U E : ℝ))
      rwa [mul_one_div_cancel (by positivity : 2 * (paramQ n U E : ℝ) ≠ 0)] at this
    nlinarith
  have h3 : 2 * (paramQ n U E : ℝ) * paramDeltaP n U E =
      1 / (32 * (n : ℝ) * (U : ℝ) * (E : ℝ) ^ 2) := by
    unfold paramDeltaP
    have hLeq : (paramL n U E : ℝ) =
        768 * (n : ℝ) * (paramQ n U E : ℝ) * (U : ℝ) * (E : ℝ) ^ 2 := by
      unfold paramL; push_cast; ring
    have hKeq : (paramK n U E : ℝ) =
        5376 * (n : ℝ) * (paramQ n U E : ℝ) * (U : ℝ) * (paramL n U E : ℝ) * (E : ℝ) ^ 2 := by
      unfold paramK; push_cast; ring
    have h12 : 2 * (paramQ n U E : ℝ) * (6 / (paramL n U E : ℝ)) =
        1 / (64 * (n : ℝ) * (U : ℝ) * (E : ℝ) ^ 2) := by
      rw [hLeq]; field_simp [hQpos.ne', hnpos.ne', hUpos.ne', hEpos.ne']; ring
    have h84 : 2 * (paramQ n U E : ℝ) * (42 * (paramL n U E : ℝ) / (paramK n U E : ℝ)) =
        1 / (64 * (n : ℝ) * (U : ℝ) * (E : ℝ) ^ 2) := by
      rw [hKeq]; field_simp [hQpos.ne', hnpos.ne', hUpos.ne', hEpos.ne', hLpos.ne']; ring
    calc 2 * (paramQ n U E : ℝ) *
          (6 / (paramL n U E : ℝ) + 42 * (paramL n U E : ℝ) / (paramK n U E : ℝ))
        = 2 * (paramQ n U E : ℝ) * (6 / (paramL n U E : ℝ)) +
          2 * (paramQ n U E : ℝ) * (42 * (paramL n U E : ℝ) / (paramK n U E : ℝ)) := by ring
      _ = 1 / (64 * (n : ℝ) * (U : ℝ) * (E : ℝ) ^ 2) +
          1 / (64 * (n : ℝ) * (U : ℝ) * (E : ℝ) ^ 2) := by rw [h12, h84]
      _ = 1 / (32 * (n : ℝ) * (U : ℝ) * (E : ℝ) ^ 2) := by ring
  have h4 : 1 / (32 * (n : ℝ) * (U : ℝ) * (E : ℝ) ^ 2) +
      1 / (32 * (n : ℝ) * (U : ℝ) * (E : ℝ) ^ 2) =
      (1 / (16 * (n : ℝ) * (U : ℝ) * (E : ℝ))) * (1 / (E : ℝ)) := by
    field_simp [hnpos.ne', hUpos.ne', hEpos.ne']; ring
  linarith

/-- Step 4b: Exact doubly stochasticity, `pHat`-spending bound, and utility comparison of `xHat`. -/
lemma gti_step4_xHat_props
    {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hU : 1 ≤ U) (hE : 1 ≤ E)
    (x : GTIAgent n U E → GTIGood n → ℝ)
    (hx_feas : IsTypeFeasible (gtiSupply n U E) x)
    (p : GTIGood n → ℝ) (hp_nn : ∀ t, 0 ≤ p t)
    (hosc : ∀ k : GTIAgent n U E, |gtiSpend p x k - gtiAvgSpend p x| ≤ paramDeltaP n U E)
    (hB_pos : 0 < gtiAvgSpend p x)
    (hp_cap : ∀ g : Fin n, p (Sum.inl g) / gtiAvgSpend p x ≤ 2 * (n : ℝ)) :
    (∀ i g, 0 ≤ gtiExtractXHat x i g) ∧
    (∀ g : Fin n, ∑ i : Fin n, gtiExtractXHat x i g = 1) ∧
    (∀ i : Fin n, ∑ g : Fin n, gtiExtractXHat x i g = 1) ∧
    (∀ i : Fin n, ∑ g : Fin n, (p (Sum.inl g) / gtiAvgSpend p x) * gtiExtractXHat x i g ≤
      1 + (paramDeltaP n U E / gtiAvgSpend p x + 2 * (n : ℝ) * ((2 * (n : ℝ) + 1) / (paramQ n U E : ℝ)))) ∧
    (∀ i : Fin n,
      (∑ r : Fin (paramR' n U E), ∑ t : GTIGood n,
        gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t) / (paramR' n U E : ℝ) -
      (U : ℝ) * ((2 * (n : ℝ) + 1) / (paramQ n U E : ℝ)) ≤
      ∑ g : Fin n, ((u0 i g : ℝ) + 1) * gtiExtractXHat x i g) := by
  have hQpos : (0 : ℝ) < (paramQ n U E : ℝ) := Nat.cast_pos.mpr (by have := paramQ_ge hn hU hE; omega)
  have hR0pos : (0 : ℝ) < (paramR0 n U E : ℝ) := Nat.cast_pos.mpr (by have := paramR0_pos hn hU hE; omega)
  have hR'pos : (0 : ℝ) < (paramR' n U E : ℝ) := Nat.cast_pos.mpr (by have := paramR'_pos hn hU hE; omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR'_eq : (paramR' n U E : ℝ) = ((paramQ n U E : ℝ) + 2) * (paramR0 n U E : ℝ) := by
    unfold paramR'; push_cast; rfl
  let xBar := gtiExtractXBar x
  let rSum : Fin n → ℝ := fun i => ∑ g : Fin n, xBar i g
  let cSum : Fin n → ℝ := fun g => ∑ i : Fin n, xBar i g
  let D : ℝ := ∑ i : Fin n, (1 - rSum i)
  have hxBar_nn : ∀ i g, 0 ≤ xBar i g := fun i g =>
    div_nonneg (Finset.sum_nonneg fun r _ => hx_feas.1 _ _) hR'pos.le
  have hr_le : ∀ i : Fin n, rSum i ≤ 1 := fun i => by
    dsimp only [rSum, xBar, gtiExtractXBar]
    rw [← Finset.sum_div, Finset.sum_comm, div_le_one hR'pos]
    calc ∑ r : Fin (paramR' n U E), ∑ g : Fin n, x (Sum.inl (i, r)) (Sum.inl g)
        ≤ ∑ _r : Fin (paramR' n U E), (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hs := hx_feas.2.1 (Sum.inl (i, r))
          rw [Fintype.sum_sum_type, Fintype.sum_bool] at hs
          linarith [hx_feas.1 (Sum.inl (i, r)) (Sum.inr true),
                    hx_feas.1 (Sum.inl (i, r)) (Sum.inr false)]
      _ = (paramR' n U E : ℝ) := by simp
  have htop_clone_le : ∀ i : Fin n,
      ∑ r : Fin (paramR' n U E), x (Sum.inl (i, r)) (Sum.inr true) ≤ (paramSTop n U E : ℝ) := fun i => by
    have h1 : ∑ r : Fin (paramR' n U E), x (Sum.inl (i, r)) (Sum.inr true) ≤
        ∑ a : Fin n, ∑ r : Fin (paramR' n U E), x (Sum.inl (a, r)) (Sum.inr true) :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun r _ => hx_feas.1 _ _) (Finset.mem_univ i)
    have h2 := hx_feas.2.2 (Sum.inr true)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h2
    have hnn : 0 ≤ ∑ q : Fin (n - 1) × Fin (paramL n U E - 1), x (Sum.inr q) (Sum.inr true) :=
      Finset.sum_nonneg fun q _ => hx_feas.1 _ _
    change ∑ a : Fin n, ∑ r : Fin (paramR' n U E), x (Sum.inl (a, r)) (Sum.inr true) +
      ∑ q : Fin (n - 1) × Fin (paramL n U E - 1), x (Sum.inr q) (Sum.inr true) =
      (paramSTop n U E : ℝ) at h2
    linarith
  have hbot_clone_le : ∀ i : Fin n,
      ∑ r : Fin (paramR' n U E), x (Sum.inl (i, r)) (Sum.inr false) ≤ (paramSBot n U E : ℝ) := fun i => by
    have h1 : ∑ r : Fin (paramR' n U E), x (Sum.inl (i, r)) (Sum.inr false) ≤
        ∑ a : Fin n, ∑ r : Fin (paramR' n U E), x (Sum.inl (a, r)) (Sum.inr false) :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun r _ => hx_feas.1 _ _) (Finset.mem_univ i)
    have h2 := hx_feas.2.2 (Sum.inr false)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h2
    have hnn : 0 ≤ ∑ q : Fin (n - 1) × Fin (paramL n U E - 1), x (Sum.inr q) (Sum.inr false) :=
      Finset.sum_nonneg fun q _ => hx_feas.1 _ _
    change ∑ a : Fin n, ∑ r : Fin (paramR' n U E), x (Sum.inl (a, r)) (Sum.inr false) +
      ∑ q : Fin (n - 1) × Fin (paramL n U E - 1), x (Sum.inr q) (Sum.inr false) =
      (paramSBot n U E : ℝ) at h2
    linarith
  have hr_gap : ∀ i : Fin n, 1 - rSum i ≤ (2 * (n : ℝ) + 1) / (paramQ n U E : ℝ) := fun i => by
    have h1mr : 1 - rSum i =
        (∑ r : Fin (paramR' n U E), (x (Sum.inl (i, r)) (Sum.inr true) +
          x (Sum.inl (i, r)) (Sum.inr false))) / (paramR' n U E : ℝ) := by
      dsimp only [rSum, xBar, gtiExtractXBar]
      rw [← Finset.sum_div, Finset.sum_comm]
      have hterm : ∀ r : Fin (paramR' n U E),
          x (Sum.inl (i, r)) (Sum.inr true) + x (Sum.inl (i, r)) (Sum.inr false) =
          1 - ∑ g : Fin n, x (Sum.inl (i, r)) (Sum.inl g) := fun r => by
        have hs := hx_feas.2.1 (Sum.inl (i, r))
        rw [Fintype.sum_sum_type, Fintype.sum_bool] at hs
        linarith
      rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hR'pos.ne']
    rw [h1mr]
    have hsum_le : (∑ r : Fin (paramR' n U E), (x (Sum.inl (i, r)) (Sum.inr true) +
        x (Sum.inl (i, r)) (Sum.inr false))) ≤ (2 * (n : ℝ) + 1) * (paramR0 n U E : ℝ) := by
      rw [Finset.sum_add_distrib]
      have hsb : (paramSTop n U E : ℝ) + (paramSBot n U E : ℝ) =
          (2 * (n : ℝ) + 1) * (paramR0 n U E : ℝ) := by
        unfold paramSTop paramSBot paramR0; push_cast; ring
      linarith [htop_clone_le i, hbot_clone_le i]
    calc (∑ r : Fin (paramR' n U E), (x (Sum.inl (i, r)) (Sum.inr true) +
          x (Sum.inl (i, r)) (Sum.inr false))) / (paramR' n U E : ℝ)
        ≤ ((2 * (n : ℝ) + 1) * (paramR0 n U E : ℝ)) / (((paramQ n U E : ℝ) + 2) * (paramR0 n U E : ℝ)) := by
          rw [← hR'_eq]; exact div_le_div_of_nonneg_right hsum_le hR'pos.le
      _ = (2 * (n : ℝ) + 1) / ((paramQ n U E : ℝ) + 2) := by field_simp [hR0pos.ne']
      _ ≤ (2 * (n : ℝ) + 1) / (paramQ n U E : ℝ) := by
          rw [div_le_div_iff₀ (by linarith) hQpos]; nlinarith
  have hc_lt : ∀ g : Fin n, cSum g < 1 := fun g => by
    dsimp only [cSum, xBar, gtiExtractXBar]
    rw [← Finset.sum_div, div_lt_one hR'pos]
    have h2 := hx_feas.2.2 (Sum.inl g)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h2
    have hnn : 0 ≤ ∑ q : Fin (n - 1) × Fin (paramL n U E - 1), x (Sum.inr q) (Sum.inl g) :=
      Finset.sum_nonneg fun q _ => hx_feas.1 _ _
    have hReq : (paramR n U E : ℝ) = (paramQ n U E : ℝ) * (paramR0 n U E : ℝ) := by
      unfold paramR; push_cast; rfl
    change ∑ a : Fin n, ∑ r : Fin (paramR' n U E), x (Sum.inl (a, r)) (Sum.inl g) +
      ∑ q : Fin (n - 1) × Fin (paramL n U E - 1), x (Sum.inr q) (Sum.inl g) =
      (paramR n U E : ℝ) at h2
    nlinarith
  have hD_eq : D = ∑ g : Fin n, (1 - cSum g) := by
    dsimp only [D, rSum, cSum]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    congr 1; exact Finset.sum_comm
  have hD_pos : 0 < D := by
    rw [hD_eq]
    exact Finset.sum_pos (fun g _ => by linarith [hc_lt g]) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hxHat_nn : ∀ i g, 0 ≤ gtiExtractXHat x i g := fun i g => by
    unfold gtiExtractXHat
    exact add_nonneg (hxBar_nn i g)
      (div_nonneg (mul_nonneg (by linarith [hr_le i]) (by linarith [hc_lt g])) hD_pos.le)
  have hxHat_col : ∀ g : Fin n, ∑ i : Fin n, gtiExtractXHat x i g = 1 := fun g => by
    unfold gtiExtractXHat
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    change cSum g + D * (1 - cSum g) / D = 1
    field_simp [hD_pos.ne']; ring
  have hxHat_row : ∀ i : Fin n, ∑ g : Fin n, gtiExtractXHat x i g = 1 := fun i => by
    unfold gtiExtractXHat
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    change rSum i + (1 - rSum i) * (∑ g : Fin n, (1 - cSum g)) / D = 1
    rw [← hD_eq]; field_simp [hD_pos.ne']; ring
  have hpHat_xHat : ∀ i : Fin n,
      ∑ g : Fin n, (p (Sum.inl g) / gtiAvgSpend p x) * gtiExtractXHat x i g ≤
      1 + (paramDeltaP n U E / gtiAvgSpend p x +
        2 * (n : ℝ) * ((2 * (n : ℝ) + 1) / (paramQ n U E : ℝ))) := fun i => by
    have hsplit : ∑ g : Fin n, (p (Sum.inl g) / gtiAvgSpend p x) * gtiExtractXHat x i g =
        (∑ g : Fin n, (p (Sum.inl g) / gtiAvgSpend p x) * xBar i g) +
        ∑ g : Fin n, (p (Sum.inl g) / gtiAvgSpend p x) * (gtiExtractXHat x i g - xBar i g) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by ring
    rw [hsplit]
    have hpart1 : ∑ g : Fin n, (p (Sum.inl g) / gtiAvgSpend p x) * xBar i g ≤
        1 + paramDeltaP n U E / gtiAvgSpend p x := by
      have h1 : ∑ g : Fin n, p (Sum.inl g) * xBar i g ≤
          (∑ r : Fin (paramR' n U E), gtiSpend p x (Sum.inl (i, r))) / (paramR' n U E : ℝ) := by
        have hrew : ∑ g : Fin n, p (Sum.inl g) * xBar i g =
            (∑ r : Fin (paramR' n U E), ∑ g : Fin n, p (Sum.inl g) * x (Sum.inl (i, r)) (Sum.inl g)) /
              (paramR' n U E : ℝ) := by
          calc ∑ g : Fin n, p (Sum.inl g) * xBar i g
              = ∑ g : Fin n, (∑ r : Fin (paramR' n U E), p (Sum.inl g) * x (Sum.inl (i, r)) (Sum.inl g)) /
                  (paramR' n U E : ℝ) :=
                Finset.sum_congr rfl fun g _ => by
                  dsimp only [xBar, gtiExtractXBar]; rw [← Finset.mul_sum, mul_div_assoc]
            _ = (∑ g : Fin n, ∑ r : Fin (paramR' n U E), p (Sum.inl g) * x (Sum.inl (i, r)) (Sum.inl g)) /
                  (paramR' n U E : ℝ) := (Finset.sum_div _ _ _).symm
            _ = (∑ r : Fin (paramR' n U E), ∑ g : Fin n, p (Sum.inl g) * x (Sum.inl (i, r)) (Sum.inl g)) /
                  (paramR' n U E : ℝ) := by rw [Finset.sum_comm]
        rw [hrew]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) hR'pos.le
        unfold gtiSpend
        rw [Fintype.sum_sum_type, Fintype.sum_bool]
        have hnn1 := mul_nonneg (hp_nn (Sum.inr true)) (hx_feas.1 (Sum.inl (i, r)) (Sum.inr true))
        have hnn2 := mul_nonneg (hp_nn (Sum.inr false)) (hx_feas.1 (Sum.inl (i, r)) (Sum.inr false))
        linarith
      have h2 : (∑ r : Fin (paramR' n U E), gtiSpend p x (Sum.inl (i, r))) / (paramR' n U E : ℝ) ≤
          gtiAvgSpend p x + paramDeltaP n U E := by
        rw [div_le_iff₀ hR'pos]
        calc ∑ r : Fin (paramR' n U E), gtiSpend p x (Sum.inl (i, r))
            ≤ ∑ _r : Fin (paramR' n U E), (gtiAvgSpend p x + paramDeltaP n U E) :=
              Finset.sum_le_sum fun r _ => by linarith [(abs_le.mp (hosc (Sum.inl (i, r)))).2]
          _ = (gtiAvgSpend p x + paramDeltaP n U E) * (paramR' n U E : ℝ) := by simp [mul_comm]
      have h3 : ∑ g : Fin n, (p (Sum.inl g) / gtiAvgSpend p x) * xBar i g =
          (∑ g : Fin n, p (Sum.inl g) * xBar i g) / gtiAvgSpend p x := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun g _ => by ring
      rw [h3]
      have h4 : (∑ g : Fin n, p (Sum.inl g) * xBar i g) / gtiAvgSpend p x ≤
          (gtiAvgSpend p x + paramDeltaP n U E) / gtiAvgSpend p x :=
        div_le_div_of_nonneg_right (le_trans h1 h2) hB_pos.le
      have h5 : (gtiAvgSpend p x + paramDeltaP n U E) / gtiAvgSpend p x =
          1 + paramDeltaP n U E / gtiAvgSpend p x := by
        rw [add_div, div_self hB_pos.ne']
      linarith
    have hpart2 : ∑ g : Fin n, (p (Sum.inl g) / gtiAvgSpend p x) * (gtiExtractXHat x i g - xBar i g) ≤
        2 * (n : ℝ) * ((2 * (n : ℝ) + 1) / (paramQ n U E : ℝ)) := by
      have hdiff_nn : ∀ g : Fin n, 0 ≤ gtiExtractXHat x i g - xBar i g := fun g => by
        unfold gtiExtractXHat
        have h1 : 0 ≤ (1 - rSum i) * (1 - cSum g) / D :=
          div_nonneg (mul_nonneg (by linarith [hr_le i]) (by linarith [hc_lt g])) hD_pos.le
        linarith
      calc ∑ g : Fin n, (p (Sum.inl g) / gtiAvgSpend p x) * (gtiExtractXHat x i g - xBar i g)
          ≤ ∑ g : Fin n, (2 * (n : ℝ)) * (gtiExtractXHat x i g - xBar i g) :=
            Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hp_cap g) (hdiff_nn g)
        _ = (2 * (n : ℝ)) * (1 - rSum i) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, hxHat_row i]
        _ ≤ (2 * (n : ℝ)) * ((2 * (n : ℝ) + 1) / (paramQ n U E : ℝ)) :=
            mul_le_mul_of_nonneg_left (hr_gap i) (by positivity)
    linarith
  have hutil_xHat_ge : ∀ i : Fin n,
      (∑ r : Fin (paramR' n U E), ∑ t : GTIGood n,
        gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t) / (paramR' n U E : ℝ) -
      (U : ℝ) * ((2 * (n : ℝ) + 1) / (paramQ n U E : ℝ)) ≤
      ∑ g : Fin n, ((u0 i g : ℝ) + 1) * gtiExtractXHat x i g := fun i => by
    have hge_bar : ∑ g : Fin n, ((u0 i g : ℝ) + 1) * xBar i g ≤
        ∑ g : Fin n, ((u0 i g : ℝ) + 1) * gtiExtractXHat x i g := by
      refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold gtiExtractXHat
      have h1 : 0 ≤ (1 - rSum i) * (1 - cSum g) / D :=
        div_nonneg (mul_nonneg (by linarith [hr_le i]) (by linarith [hc_lt g])) hD_pos.le
      linarith
    have hgold_loss :
        (∑ r : Fin (paramR' n U E), 2 * (U : ℝ) * x (Sum.inl (i, r)) (Sum.inr true)) / (paramR' n U E : ℝ) ≤
        (U : ℝ) * ((2 * (n : ℝ) + 1) / (paramQ n U E : ℝ)) := by
      have hst : (paramSTop n U E : ℝ) = (paramR0 n U E : ℝ) * (n : ℝ) := by
        unfold paramSTop; push_cast; rfl
      rw [← Finset.mul_sum, div_le_iff₀ hR'pos]
      have h1 : 2 * (U : ℝ) * ∑ r : Fin (paramR' n U E), x (Sum.inl (i, r)) (Sum.inr true) ≤
          2 * (U : ℝ) * ((paramR0 n U E : ℝ) * (n : ℝ)) := by nlinarith [htop_clone_le i]
      have h2 : 2 * (U : ℝ) * ((paramR0 n U E : ℝ) * (n : ℝ)) ≤
          (U : ℝ) * ((2 * (n : ℝ) + 1) / (paramQ n U E : ℝ)) * (paramR' n U E : ℝ) := by
        rw [hR'_eq]
        have heq : (U : ℝ) * ((2 * (n : ℝ) + 1) / (paramQ n U E : ℝ)) *
            (((paramQ n U E : ℝ) + 2) * (paramR0 n U E : ℝ)) =
            (U : ℝ) * (paramR0 n U E : ℝ) *
            ((2 * (n : ℝ) + 1) * ((paramQ n U E : ℝ) + 2) / (paramQ n U E : ℝ)) := by ring
        rw [heq]
        have hfrac : 2 * (n : ℝ) ≤
            (2 * (n : ℝ) + 1) * ((paramQ n U E : ℝ) + 2) / (paramQ n U E : ℝ) := by
          rw [le_div_iff₀ hQpos]; nlinarith
        nlinarith [mul_pos hUpos hR0pos]
      linarith
    have hbar_eq : ∑ g : Fin n, ((u0 i g : ℝ) + 1) * xBar i g =
        (∑ r : Fin (paramR' n U E), ∑ t : GTIGood n,
          gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t) / (paramR' n U E : ℝ) -
        (∑ r : Fin (paramR' n U E), 2 * (U : ℝ) * x (Sum.inl (i, r)) (Sum.inr true)) / (paramR' n U E : ℝ) := by
      have h1 : ∀ r : Fin (paramR' n U E),
          (∑ t : GTIGood n, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t) -
          2 * (U : ℝ) * x (Sum.inl (i, r)) (Sum.inr true) =
          ∑ g : Fin n, ((u0 i g : ℝ) + 1) * x (Sum.inl (i, r)) (Sum.inl g) := fun r => by
        rw [Fintype.sum_sum_type, Fintype.sum_bool, gtiUtilityReal_gold hn u0 hU hE,
          gtiUtilityReal_trash]
        have hclone : ∑ g : Fin n, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) (Sum.inl g) *
            x (Sum.inl (i, r)) (Sum.inl g) =
            ∑ g : Fin n, ((u0 i g : ℝ) + 1) * x (Sum.inl (i, r)) (Sum.inl g) :=
          Finset.sum_congr rfl fun g _ => by rw [gtiUtilityReal_clone hn u0 hU hE]
        linarith
      rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun r _ => h1 r,
        Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [xBar, gtiExtractXBar]
      rw [← Finset.mul_sum, mul_div_assoc]
    linarith
  exact ⟨hxHat_nn, hxHat_col, hxHat_row, hpHat_xHat, hutil_xHat_ge⟩

/-- Step 4c: Clone-averaged dual optimality bound against any lottery `y ∈ Δ(G)`
whose `p`-cost is bounded by `B + C`. -/
lemma gti_step4_avg_util_lb
    {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hU : 1 ≤ U) (hE : 1 ≤ E)
    (x : GTIAgent n U E → GTIGood n → ℝ)
    (hx_feas : IsTypeFeasible (gtiSupply n U E) x)
    (w : GTIAgent n U E → ℝ) (p : GTIGood n → ℝ) (α : GTIAgent n U E → ℝ)
    (hw_pos : ∀ k, 0 < w k)
    (hfeas : ∀ k t, w k * gtiUtilityReal hn u0 U E k t ≤ p t + α k)
    (hcs : ∀ k t, 0 < x k t → w k * gtiUtilityReal hn u0 U E k t = p t + α k)
    (hosc : ∀ k : GTIAgent n U E, |gtiSpend p x k - gtiAvgSpend p x| ≤ paramDeltaP n U E)
    (hB_pos : 0 < gtiAvgSpend p x)
    (hw_floor : ∀ k : GTIAgent n U E, 1 / (4 * (U : ℝ)) ≤ w k / gtiAvgSpend p x)
    (i : Fin n) (y : Fin n → ℝ) (hy_nn : ∀ g, 0 ≤ y g) (hy_sum : ∑ g : Fin n, y g = 1)
    {C : ℝ} (hC_nn : 0 ≤ C) (hp_y : ∑ g : Fin n, p (Sum.inl g) * y g ≤ gtiAvgSpend p x * (1 + C)) :
    -4 * (U : ℝ) * (paramDeltaP n U E / gtiAvgSpend p x + C) ≤
    (∑ r : Fin (paramR' n U E), ∑ t : GTIGood n,
      gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t) / (paramR' n U E : ℝ) -
    ∑ g : Fin n, ((u0 i g : ℝ) + 1) * y g := by
  have hR'pos : (0 : ℝ) < (paramR' n U E : ℝ) := Nat.cast_pos.mpr (by have := paramR'_pos hn hU hE; omega)
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔp_nn : 0 ≤ paramDeltaP n U E := by unfold paramDeltaP; positivity
  have herr_nn : 0 ≤ paramDeltaP n U E / gtiAvgSpend p x + C := by positivity
  have hclone_lb : ∀ r : Fin (paramR' n U E),
      -4 * (U : ℝ) * (paramDeltaP n U E / gtiAvgSpend p x + C) ≤
      (∑ t : GTIGood n, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t) -
      ∑ g : Fin n, ((u0 i g : ℝ) + 1) * y g := fun r => by
    have hopt_x : w (Sum.inl (i, r)) *
        (∑ t : GTIGood n, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t) =
        gtiSpend p x (Sum.inl (i, r)) + α (Sum.inl (i, r)) := by
      calc w (Sum.inl (i, r)) *
            ∑ t : GTIGood n, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t
          = ∑ t : GTIGood n, (w (Sum.inl (i, r)) * gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t) *
              x (Sum.inl (i, r)) t := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t : GTIGood n, (p t + α (Sum.inl (i, r))) * x (Sum.inl (i, r)) t :=
            Finset.sum_congr rfl fun t _ => by
              rcases lt_or_eq_of_le (hx_feas.1 _ t) with hpos | h0
              · rw [hcs _ t hpos]
              · simp [← h0]
        _ = gtiSpend p x (Sum.inl (i, r)) + α (Sum.inl (i, r)) * ∑ t : GTIGood n, x (Sum.inl (i, r)) t := by
            simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, gtiSpend]
        _ = gtiSpend p x (Sum.inl (i, r)) + α (Sum.inl (i, r)) := by rw [hx_feas.2.1 _, mul_one]
    have hfeas_y : w (Sum.inl (i, r)) * ∑ g : Fin n, ((u0 i g : ℝ) + 1) * y g ≤
        (∑ g : Fin n, p (Sum.inl g) * y g) + α (Sum.inl (i, r)) := by
      calc w (Sum.inl (i, r)) * ∑ g : Fin n, ((u0 i g : ℝ) + 1) * y g
          = ∑ g : Fin n, (w (Sum.inl (i, r)) * gtiUtilityReal hn u0 U E (Sum.inl (i, r)) (Sum.inl g)) * y g := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [gtiUtilityReal_clone hn u0 hU hE]; ring
        _ ≤ ∑ g : Fin n, (p (Sum.inl g) + α (Sum.inl (i, r))) * y g :=
            Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hfeas _ _) (hy_nn g)
        _ = (∑ g : Fin n, p (Sum.inl g) * y g) + α (Sum.inl (i, r)) * ∑ g : Fin n, y g := by
            simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ g : Fin n, p (Sum.inl g) * y g) + α (Sum.inl (i, r)) := by rw [hy_sum, mul_one]
    have hsp_lb : gtiAvgSpend p x - paramDeltaP n U E ≤ gtiSpend p x (Sum.inl (i, r)) := by
      linarith [(abs_le.mp (hosc (Sum.inl (i, r)))).1]
    have hgap : -(gtiAvgSpend p x * (paramDeltaP n U E / gtiAvgSpend p x + C)) ≤
        w (Sum.inl (i, r)) *
          ((∑ t : GTIGood n, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t) -
           ∑ g : Fin n, ((u0 i g : ℝ) + 1) * y g) := by
      have heq : gtiAvgSpend p x * (paramDeltaP n U E / gtiAvgSpend p x + C) =
          paramDeltaP n U E + gtiAvgSpend p x * C := by
        rw [mul_add, mul_div_cancel₀ _ hB_pos.ne']
      linarith
    have hw_lb : gtiAvgSpend p x / (4 * (U : ℝ)) ≤ w (Sum.inl (i, r)) := by
      have hwB := hw_floor (Sum.inl (i, r))
      rw [div_le_div_iff₀ (by positivity) hB_pos] at hwB
      rw [div_le_iff₀ (by positivity)]; linarith
    have hmul : gtiAvgSpend p x * (paramDeltaP n U E / gtiAvgSpend p x + C) ≤
        4 * (U : ℝ) * (paramDeltaP n U E / gtiAvgSpend p x + C) * w (Sum.inl (i, r)) := by
      have h1 : 4 * (U : ℝ) * (paramDeltaP n U E / gtiAvgSpend p x + C) *
          (gtiAvgSpend p x / (4 * (U : ℝ))) =
          gtiAvgSpend p x * (paramDeltaP n U E / gtiAvgSpend p x + C) := by
        field_simp [hUpos.ne']
      have h2 := mul_le_mul_of_nonneg_left hw_lb (by positivity :
        (0 : ℝ) ≤ 4 * (U : ℝ) * (paramDeltaP n U E / gtiAvgSpend p x + C))
      linarith
    have hprod_le : w (Sum.inl (i, r)) * (-4 * (U : ℝ) * (paramDeltaP n U E / gtiAvgSpend p x + C)) ≤
        w (Sum.inl (i, r)) *
          ((∑ t : GTIGood n, gtiUtilityReal hn u0 U E (Sum.inl (i, r)) t * x (Sum.inl (i, r)) t) -
           ∑ g : Fin n, ((u0 i g : ℝ) + 1) * y g) := by linarith
    exact le_of_mul_le_mul_left hprod_le (hw_pos _)
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hclone_lb r
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hR'pos.le
  rw [mul_div_cancel_left₀ _ hR'pos.ne', sub_div, mul_div_cancel_left₀ _ hR'pos.ne'] at hdiv
  exact hdiv

/-- Step 4 (Doubly Stochastic Repair & Two-Case Price Normalization):
From any feasible type-level allocation `x` and normalized dual `(w, p, α)` satisfying
Lemmas 1–3, the explicit extractor `(gtiExtractXHat x, gtiExtractPHZ hn p x)` is a
valid `(1 / E)`-approximate Hylland–Zeckhauser equilibrium of `(u0, 1 / E)`. -/
theorem gti_step4_extract_hz
    {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hU : 1 ≤ U) (hE : 1 ≤ E)
    (x : GTIAgent n U E → GTIGood n → ℝ)
    (hx_feas : IsTypeFeasible (gtiSupply n U E) x)
    (w : GTIAgent n U E → ℝ) (p : GTIGood n → ℝ) (α : GTIAgent n U E → ℝ)
    (hw_pos : ∀ k, 0 < w k)
    (hp_nn : ∀ t, 0 ≤ p t)
    (hfeas : ∀ k t, w k * gtiUtilityReal hn u0 U E k t ≤ p t + α k)
    (hcs : ∀ k t, 0 < x k t → w k * gtiUtilityReal hn u0 U E k t = p t + α k)
    (hosc : ∀ k : GTIAgent n U E, |gtiSpend p x k - gtiAvgSpend p x| ≤ paramDeltaP n U E)
    (hB_lb : 1 / (2 * (paramQ n U E : ℝ)) ≤ gtiAvgSpend p x)
    (hB_pos : 0 < gtiAvgSpend p x)
    (hp_cap : ∀ g : Fin n, p (Sum.inl g) / gtiAvgSpend p x ≤ 2 * (n : ℝ))
    (hw_floor : ∀ k : GTIAgent n U E, 1 / (4 * (U : ℝ)) ≤ w k / gtiAvgSpend p x) :
    IsApproxHZEquilibrium u0 (1 / (E : ℝ))
      (gtiExtractXHat x) (gtiExtractPHZ hn p x) := by
  obtain ⟨hxHat_nn, hxHat_col, hxHat_row, hpHat_xHat, hutil_xHat_ge⟩ :=
    gti_step4_xHat_props hn u0 hU hE x hx_feas p hp_nn hosc hB_pos hp_cap
  have hε'_le := gti_step4_eps_bound hn hU hE hB_lb hB_pos
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEpos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  have hQpos : (0 : ℝ) < (paramQ n U E : ℝ) := Nat.cast_pos.mpr (by have := paramQ_ge hn hU hE; omega)
  let B := gtiAvgSpend p x
  let γ : ℝ := (2 * (n : ℝ) + 1) / (paramQ n U E : ℝ)
  let θ : ℝ := 1 / (16 * (n : ℝ) * (U : ℝ) * (E : ℝ))
  let ε : ℝ := 1 / (E : ℝ)
  let ε' : ℝ := paramDeltaP n U E / B + 2 * (n : ℝ) * γ
  let pHat : Fin n → ℝ := fun g => p (Sum.inl g) / B
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let pMin := Finset.univ.inf' hne pHat
  have hpMin_le : ∀ g : Fin n, pMin ≤ pHat g := fun g =>
    Finset.inf'_le (f := pHat) (Finset.mem_univ g)
  obtain ⟨gMin, _, hgMin⟩ := Finset.exists_mem_eq_inf' hne pHat
  have hshift_util : ∀ (i : Fin n) (y : Fin n → ℝ), (∑ g : Fin n, y g = 1) →
      (∑ g : Fin n, (u0 i g : ℝ) * gtiExtractXHat x i g) - (∑ g : Fin n, (u0 i g : ℝ) * y g) =
      (∑ g : Fin n, ((u0 i g : ℝ) + 1) * gtiExtractXHat x i g) -
      (∑ g : Fin n, ((u0 i g : ℝ) + 1) * y g) := fun i y hy_sum => by
    have h1 : ∑ g : Fin n, ((u0 i g : ℝ) + 1) * gtiExtractXHat x i g =
        (∑ g : Fin n, (u0 i g : ℝ) * gtiExtractXHat x i g) + 1 := by
      simp only [add_mul, one_mul, Finset.sum_add_distrib, hxHat_row i]
    have h2 : ∑ g : Fin n, ((u0 i g : ℝ) + 1) * y g =
        (∑ g : Fin n, (u0 i g : ℝ) * y g) + 1 := by
      simp only [add_mul, one_mul, Finset.sum_add_distrib, hy_sum]
    linarith
  have h4Uε'_le : 4 * (U : ℝ) * ε' ≤ ε / 4 := by
    have h1 : 4 * (U : ℝ) * (θ * ε) = 1 / (4 * (n : ℝ) * (E : ℝ) ^ 2) := by
      dsimp only [θ, ε]; field_simp [hnpos.ne', hUpos.ne', hEpos.ne']; ring
    have h2 : 1 / (4 * (n : ℝ) * (E : ℝ) ^ 2) ≤ ε / 4 := by
      dsimp only [ε]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hrew : 1 / (E : ℝ) * (4 * (n : ℝ) * (E : ℝ) ^ 2) = 4 * (n : ℝ) * (E : ℝ) := by
        field_simp [hEpos.ne']
      nlinarith
    have h3 : 4 * (U : ℝ) * ε' ≤ 4 * (U : ℝ) * (θ * ε) :=
      mul_le_mul_of_nonneg_left hε'_le (by positivity)
    linarith
  by_cases hCaseA : pMin ≤ 1 - θ
  · -- Case A: `pMin ≤ 1 - θ`
    have h1m_pos : 0 < 1 - pMin := by
      have : 0 < θ := by positivity
      linarith
    have hpHZ_eq : ∀ g : Fin n, gtiExtractPHZ hn p x g = (pHat g - pMin) / (1 - pMin) := fun g => by
      unfold gtiExtractPHZ
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd hCaseA h
    refine ⟨hxHat_nn, hxHat_col, hxHat_row, ?_, ?_, ?_, ?_⟩
    · intro g; rw [hpHZ_eq g]; exact div_nonneg (by linarith [hpMin_le g]) h1m_pos.le
    · refine ⟨gMin, ?_⟩; rw [hpHZ_eq gMin, ← hgMin, sub_self, zero_div]
    · intro i
      have hsum' : ∑ g : Fin n, gtiExtractPHZ hn p x g * gtiExtractXHat x i g =
          ((∑ g : Fin n, pHat g * gtiExtractXHat x i g) - pMin) / (1 - pMin) := by
        calc ∑ g : Fin n, gtiExtractPHZ hn p x g * gtiExtractXHat x i g
            = ∑ g : Fin n, ((pHat g - pMin) * gtiExtractXHat x i g) / (1 - pMin) :=
              Finset.sum_congr rfl fun g _ => by rw [hpHZ_eq g]; ring
          _ = (∑ g : Fin n, (pHat g - pMin) * gtiExtractXHat x i g) / (1 - pMin) :=
              (Finset.sum_div _ _ _).symm
          _ = ((∑ g : Fin n, pHat g * gtiExtractXHat x i g) - pMin) / (1 - pMin) := by
              congr 1
              simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hxHat_row i, mul_one]
      rw [hsum', div_le_iff₀ h1m_pos]
      have h1 : ∑ g : Fin n, pHat g * gtiExtractXHat x i g ≤ 1 + ε' := hpHat_xHat i
      have h2 : ε' ≤ ε * (1 - pMin) := by
        have hθ_le : θ ≤ 1 - pMin := by linarith
        have hmul := mul_le_mul_of_nonneg_right hθ_le (by positivity : 0 ≤ ε)
        linarith
      linarith
    · intro i y hy_nn hy_sum hy_bud
      have hp_y_le : ∑ g : Fin n, p (Sum.inl g) * y g ≤ B * (1 + 0) := by
        have hsum_y : ∑ g : Fin n, gtiExtractPHZ hn p x g * y g =
            ((∑ g : Fin n, pHat g * y g) - pMin) / (1 - pMin) := by
          calc ∑ g : Fin n, gtiExtractPHZ hn p x g * y g
              = ∑ g : Fin n, ((pHat g - pMin) * y g) / (1 - pMin) :=
                Finset.sum_congr rfl fun g _ => by rw [hpHZ_eq g]; ring
            _ = (∑ g : Fin n, (pHat g - pMin) * y g) / (1 - pMin) :=
                (Finset.sum_div _ _ _).symm
            _ = ((∑ g : Fin n, pHat g * y g) - pMin) / (1 - pMin) := by
                congr 1
                simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy_sum, mul_one]
        rw [hsum_y, div_le_one h1m_pos] at hy_bud
        have hpHat_le1 : ∑ g : Fin n, pHat g * y g ≤ 1 := by linarith
        have hrew : ∑ g : Fin n, pHat g * y g = (∑ g : Fin n, p (Sum.inl g) * y g) / B := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun g _ => by dsimp only [pHat]; ring
        rw [hrew, div_le_one hB_pos] at hpHat_le1
        linarith
      have havg := gti_step4_avg_util_lb hn u0 hU hE x hx_feas w p α hw_pos hfeas hcs
        hosc hB_pos hw_floor i y hy_nn hy_sum le_rfl hp_y_le
      have hUγ_le : 4 * (U : ℝ) * (paramDeltaP n U E / B + 0) + (U : ℝ) * γ ≤ 4 * (U : ℝ) * ε' := by
        have hγ_nn : 0 ≤ γ := by positivity
        have hUγ : (U : ℝ) * γ ≤ 8 * (U : ℝ) * (n : ℝ) * γ := by
          have : 0 ≤ (U : ℝ) * γ := mul_nonneg hUpos.le hγ_nn
          nlinarith
        dsimp only [ε']; linarith
      have hε_nn : 0 ≤ ε := by positivity
      have hsh := hshift_util i y hy_sum
      linarith [hutil_xHat_ge i]
  · -- Case B: `pMin > 1 - θ`, so `pHZ ≡ 0`
    push Not at hCaseA
    have hpHZ_eq : ∀ g : Fin n, gtiExtractPHZ hn p x g = 0 := fun g => by
      unfold gtiExtractPHZ
      dsimp only
      split_ifs with h
      · exact absurd h (not_le.mpr hCaseA)
      · rfl
    refine ⟨hxHat_nn, hxHat_col, hxHat_row, fun g => by simp [hpHZ_eq],
      ⟨⟨0, by omega⟩, hpHZ_eq _⟩, fun i => by simp [hpHZ_eq]; positivity, ?_⟩
    intro i y hy_nn hy_sum _
    have hsum_pHat : ∑ g : Fin n, pHat g ≤ (n : ℝ) * (1 + ε') := by
      have heq : ∑ g : Fin n, pHat g = ∑ a : Fin n, ∑ g : Fin n, pHat g * gtiExtractXHat x a g := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.mul_sum, hxHat_col g, mul_one]
      rw [heq]
      calc ∑ a : Fin n, ∑ g : Fin n, pHat g * gtiExtractXHat x a g
          ≤ ∑ _a : Fin n, (1 + ε') := Finset.sum_le_sum fun a _ => hpHat_xHat a
        _ = (n : ℝ) * (1 + ε') := by simp
    have hpHat_ub : ∀ g : Fin n, pHat g ≤ 1 + ((n : ℝ) * ε' + (n : ℝ) * θ) := fun g => by
      have hrest : ((n : ℝ) - 1) * (1 - θ) ≤ ∑ h ∈ Finset.univ.erase g, pHat h := by
        calc ((n : ℝ) - 1) * (1 - θ)
            = ∑ _h ∈ Finset.univ.erase g, (1 - θ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ g),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
          _ ≤ ∑ h ∈ Finset.univ.erase g, pHat h :=
              Finset.sum_le_sum fun h _ => le_trans hCaseA.le (hpMin_le h)
      have hsplit : pHat g + ∑ h ∈ Finset.univ.erase g, pHat h = ∑ h : Fin n, pHat h :=
        Finset.add_sum_erase Finset.univ pHat (Finset.mem_univ g)
      have hθ_nn : 0 ≤ θ := by positivity
      linarith
    have hC_nn : 0 ≤ (n : ℝ) * ε' + (n : ℝ) * θ := by
      have : 0 ≤ paramDeltaP n U E := by unfold paramDeltaP; positivity
      have : 0 ≤ ε' := by dsimp only [ε', γ]; positivity
      have : 0 ≤ θ := by positivity
      positivity
    have hp_y_ub : ∑ g : Fin n, p (Sum.inl g) * y g ≤
        B * (1 + ((n : ℝ) * ε' + (n : ℝ) * θ)) := by
      have hrew : ∑ g : Fin n, p (Sum.inl g) * y g = B * ∑ g : Fin n, pHat g * y g := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by dsimp only [pHat, B]; field_simp [hB_pos.ne']
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ hB_pos.le
      calc ∑ g : Fin n, pHat g * y g
          ≤ ∑ g : Fin n, (1 + ((n : ℝ) * ε' + (n : ℝ) * θ)) * y g :=
            Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hpHat_ub g) (hy_nn g)
        _ = (1 + ((n : ℝ) * ε' + (n : ℝ) * θ)) * ∑ g : Fin n, y g := (Finset.mul_sum _ _ _).symm
        _ = 1 + ((n : ℝ) * ε' + (n : ℝ) * θ) := by rw [hy_sum, mul_one]
    have havg := gti_step4_avg_util_lb hn u0 hU hE x hx_feas w p α hw_pos hfeas hcs
      hosc hB_pos hw_floor i y hy_nn hy_sum hC_nn hp_y_ub
    have ht1 : 4 * (U : ℝ) * (paramDeltaP n U E / B) ≤ ε / 4 := by
      have hγ_nn : 0 ≤ γ := by positivity
      have hle : paramDeltaP n U E / B ≤ ε' := by dsimp only [ε']; nlinarith
      nlinarith
    have ht2 : 4 * (U : ℝ) * ((n : ℝ) * ε') ≤ ε / 4 := by
      have h1 : 4 * (U : ℝ) * ((n : ℝ) * (θ * ε)) = 1 / (4 * (E : ℝ) ^ 2) := by
        dsimp only [θ, ε]; field_simp [hnpos.ne', hUpos.ne', hEpos.ne']; ring
      have h2 : 1 / (4 * (E : ℝ) ^ 2) ≤ ε / 4 := by
        dsimp only [ε]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hrew : 1 / (E : ℝ) * (4 * (E : ℝ) ^ 2) = 4 * (E : ℝ) := by
          field_simp [hEpos.ne']
        nlinarith
      have h3 : 4 * (U : ℝ) * ((n : ℝ) * ε') ≤ 4 * (U : ℝ) * ((n : ℝ) * (θ * ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε'_le hnpos.le) (by positivity)
      linarith
    have ht3 : 4 * (U : ℝ) * ((n : ℝ) * θ) = ε / 4 := by
      dsimp only [θ, ε]; field_simp [hnpos.ne', hUpos.ne', hEpos.ne']; ring
    have ht4 : (U : ℝ) * γ ≤ ε / 4 := by
      have hΔp_nn : 0 ≤ paramDeltaP n U E := by unfold paramDeltaP; positivity
      have hγ_nn : 0 ≤ γ := by positivity
      have hUγ : (U : ℝ) * γ ≤ 8 * (U : ℝ) * (n : ℝ) * γ := by
        have : 0 ≤ (U : ℝ) * γ := mul_nonneg hUpos.le hγ_nn
        nlinarith
      have h1 : (U : ℝ) * γ ≤ 4 * (U : ℝ) * ε' := by
        dsimp only [ε']
        have hpos_term : 0 ≤ 4 * (U : ℝ) * (paramDeltaP n U E / B) := by positivity
        linarith
      linarith
    have htot : 4 * (U : ℝ) * (paramDeltaP n U E / B + ((n : ℝ) * ε' + (n : ℝ) * θ)) +
        (U : ℝ) * γ ≤ ε := by
      have hexp : 4 * (U : ℝ) * (paramDeltaP n U E / B + ((n : ℝ) * ε' + (n : ℝ) * θ)) +
          (U : ℝ) * γ =
          4 * (U : ℝ) * (paramDeltaP n U E / B) + 4 * (U : ℝ) * ((n : ℝ) * ε') +
          4 * (U : ℝ) * ((n : ℝ) * θ) + (U : ℝ) * γ := by ring
      linarith
    have hsh := hshift_util i y hy_sum
    linarith [hutil_xHat_ge i]

/-- Theorem 3 (Gold–Trash–Interpolation Reduction):
From ANY exact type-level fPO and `(2 L U / K)`-EF allocation `x` of the scaled
augmented market `M'`, and ANY valid raw fPO dual `(w_raw, p_raw, α_raw)` (whose existence
is guaranteed unconditionally by `type_fpo_dual_exists`), the explicit normalized
extractor produces a valid `(1 / E)`-HZ equilibrium of `(u0, 1 / E)`. -/
theorem gold_trash_interpolation_reduction
    {n : ℕ} (hn : 2 ≤ n) (u0 : Fin n → Fin n → ℕ) {U E : ℕ}
    (hU : 1 ≤ U) (hE : 1 ≤ E) (hu0 : ∀ i g, u0 i g + 1 ≤ U)
    (x : GTIAgent n U E → GTIGood n → ℝ)
    (hx_feas : IsTypeFeasible (gtiSupply n U E) x)
    (hx_ef_scaled : IsApproxEF (fun k t => (gtiUtilityScaled hn u0 U E k t : ℝ))
      (((2 * paramL n U E * U : ℕ) : ℝ) / (paramK n U E : ℝ)) x)
    (w_raw : GTIAgent n U E → ℝ) (p_raw : GTIGood n → ℝ) (α_raw : GTIAgent n U E → ℝ)
    (hw_raw : ∀ k, 0 < w_raw k)
    (hfeas_raw : ∀ k t, w_raw k * (gtiUtilityScaled hn u0 U E k t : ℝ) ≤ p_raw t + α_raw k)
    (hcs_raw : ∀ k t, 0 < x k t → w_raw k * (gtiUtilityScaled hn u0 U E k t : ℝ) = p_raw t + α_raw k) :
    let w0 : GTIAgent n U E → ℝ := fun k => (paramL n U E : ℝ) * w_raw k
    let (_, p, _) := gtiNormDual w0 p_raw α_raw
    IsApproxHZEquilibrium u0 (1 / (E : ℝ)) (gtiExtractXHat x) (gtiExtractPHZ hn p x) := by
  have hLpos : (0 : ℝ) < (paramL n U E : ℝ) :=
    Nat.cast_pos.mpr (by have := paramL_ge hn hU hE; omega)
  let w0 : GTIAgent n U E → ℝ := fun k => (paramL n U E : ℝ) * w_raw k
  have hw0 : ∀ k, 0 < w0 k := fun k => mul_pos hLpos (hw_raw k)
  have hmul_eq : ∀ k t, w0 k * gtiUtilityReal hn u0 U E k t =
      w_raw k * (gtiUtilityScaled hn u0 U E k t : ℝ) := fun k t => by
    dsimp only [w0, gtiUtilityReal]; field_simp [hLpos.ne']
  have hfeas0 : ∀ k t, w0 k * gtiUtilityReal hn u0 U E k t ≤ p_raw t + α_raw k := fun k t => by
    rw [hmul_eq]; exact hfeas_raw k t
  have hcs0 : ∀ k t, 0 < x k t → w0 k * gtiUtilityReal hn u0 U E k t = p_raw t + α_raw k := fun k t h => by
    rw [hmul_eq]; exact hcs_raw k t h
  have hx_ef : IsApproxEF (gtiUtilityReal hn u0 U E) (2 * (U : ℝ) / (paramK n U E : ℝ)) x := by
    intro k k'
    have h := hx_ef_scaled k k'
    have hdiv := div_le_div_of_nonneg_right h hLpos.le
    have hl : ((∑ t, (gtiUtilityScaled hn u0 U E k t : ℝ) * x k' t) -
        ((2 * paramL n U E * U : ℕ) : ℝ) / (paramK n U E : ℝ)) / (paramL n U E : ℝ) =
        (∑ t, gtiUtilityReal hn u0 U E k t * x k' t) - 2 * (U : ℝ) / (paramK n U E : ℝ) := by
      rw [sub_div, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => by unfold gtiUtilityReal; ring
      · push_cast; field_simp [hLpos.ne']
    have hr : (∑ t, (gtiUtilityScaled hn u0 U E k t : ℝ) * x k t) / (paramL n U E : ℝ) =
        ∑ t, gtiUtilityReal hn u0 U E k t * x k t := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ => by unfold gtiUtilityReal; ring
    linarith
  have hL1 := gti_lemma1_dual_norm hn u0 hU hE hu0 x hx_feas hx_ef w0 p_raw α_raw hw0 hfeas0 hcs0
  rcases hnorm_eq : gtiNormDual w0 p_raw α_raw with ⟨w, p, α⟩
  rw [hnorm_eq] at hL1
  rcases hL1 with ⟨hw_pos, hw_ub, hp_nn, _, hp_top, hα_nn, hfeas, hcs⟩
  have hL2 := gti_lemma2_spending_oscillation hn u0 hU hE hu0 x hx_feas hx_ef w p α
    hw_pos hw_ub hfeas hcs
  have hL3 := gti_lemma3_budget_price_weight hn u0 hU hE hu0 x hx_feas w p α
    hp_nn hp_top hα_nn hcs hL2.2.2
  dsimp only
  rw [hnorm_eq]
  exact gti_step4_extract_hz hn u0 hU hE x hx_feas w p α
    hw_pos hp_nn hfeas hcs hL2.2.2 hL3.1 hL3.2.1 hL3.2.2.2.2.1 hL3.2.2.2.2.2

end GoldTrashInterpolation

/-! ## Section 5: End-to-End PPAD-Hardness Reduction (`fe210_disproof`) -/

section EndToEndReduction

/-- Explicit computable good-type assignment for the `K`-replicated GTI instance (`n ≥ 2`),
assigning `K * gtiSupply n U E t` indivisible copies to each good type `t`. -/
def gtiGoodType (n U E : ℕ) : Fin (paramK n U E * paramN' n U E) → GTIGood n :=
  let c : Fin (n + 2) → ℕ := fun idx => paramK n U E * gtiSupply n U E ((gtiGoodEquiv n).symm idx)
  have hsum : ∑ idx : Fin (n + 2), c idx = paramK n U E * paramN' n U E := by
    dsimp only [c]
    rw [← Finset.mul_sum, Fintype.sum_equiv (gtiGoodEquiv n).symm _ _ (fun _ => rfl), sum_gtiSupply]
  fun g => (gtiGoodEquiv n).symm (prefixType c (g.cast hsum.symm))

lemma card_gtiGoodType_fiber (n U E : ℕ) (t : GTIGood n) :
    (Finset.univ.filter (fun g : Fin (paramK n U E * paramN' n U E) => gtiGoodType n U E g = t)).card =
    paramK n U E * gtiSupply n U E t := by
  let c : Fin (n + 2) → ℕ := fun idx => paramK n U E * gtiSupply n U E ((gtiGoodEquiv n).symm idx)
  have hsum : ∑ idx : Fin (n + 2), c idx = paramK n U E * paramN' n U E := by
    dsimp only [c]
    rw [← Finset.mul_sum, Fintype.sum_equiv (gtiGoodEquiv n).symm _ _ (fun _ => rfl), sum_gtiSupply]
  have hbij :
      (Finset.univ.filter (fun g : Fin (paramK n U E * paramN' n U E) => gtiGoodType n U E g = t)).card =
      (Finset.univ.filter (fun g : Fin (∑ idx : Fin (n + 2), c idx) =>
        prefixType c g = gtiGoodEquiv n t)).card := by
    refine Finset.card_bij (fun g _ => g.cast hsum.symm) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      unfold gtiGoodType at hg
      exact (gtiGoodEquiv n).symm.injective (by simpa [c] using hg)
    · intro g1 _ g2 _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro g' hg'
      refine ⟨g'.cast hsum, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
      unfold gtiGoodType
      have hcast : (g'.cast hsum).cast hsum.symm = g' := by ext; simp
      rw [hcast, hg', Equiv.symm_apply_apply]
  rw [hbij, card_prefixType_fiber]
  simp [c]

/-- Explicit polynomial-size FE-210 reduction instance `reduceHZ n hn u0 E hE` for ANY
`n ≥ 1`, ANY nonnegative integer utility matrix `u0 : Fin n → Fin n → ℕ` (including
identically zero `u0`), and ANY accuracy denominator `E ≥ 1` (`ε = 1 / E`). -/
def reduceHZ (n : ℕ) (_hn : 1 ≤ n) (u0 : Fin n → Fin n → ℕ) (E : ℕ) (_hE : 1 ≤ E) :
    FE210Instance :=
  if h2 : 2 ≤ n then
    let U := maxUtil u0 + 1
    { numAgents := paramN' n U E
      numGoods := paramK n U E * paramN' n U E
      val := fun i g =>
        gtiUtilityScaled h2 u0 U E ((gtiAgentEquiv n U E).symm i) (gtiGoodType n U E g) }
  else
    { numAgents := 1
      numGoods := 1
      val := fun _ _ => 0 }

/-- Headline Theorem (`FE210.fe210_disproof`):
For ANY `n ≥ 1`, ANY nonnegative integer utility matrix `u0 : Fin n → Fin n → ℕ`
(including `U_0 = 0`), and ANY accuracy parameter `E ≥ 1` (`ε = 1 / E`), letting
`U := maxUtil u0 + 1` and `I := reduceHZ n hn u0 E hE`:
1. `I` is nonempty and divisible (`0 < I.numAgents`, `0 < I.numGoods`, `I.numAgents ∣ I.numGoods`).
2. `I` has explicit polynomial size in `(n, U, E)`:
   - `I.numAgents ≤ 56623104 * n ^ 9 * U ^ 3 * E ^ 6`,
   - `I.numGoods ≤ 8618200836926865408 * n ^ 17 * U ^ 7 * E ^ 14`,
   - `∀ i g, I.val i g ≤ 294912 * n ^ 4 * U ^ 3 * E ^ 4`.
3. For EVERY integral allocation `A : Fin I.numGoods → Fin I.numAgents` of `I`
   that is balanced, EF1, and balanced fPO, there exists a valid `(1 / E)`-approximate
   Hylland–Zeckhauser equilibrium `(xHat, pHZ)` of `(u0, 1 / E)` (satisfying all five
   defining conditions of Chen, Chen, Peng, and Yannakakis, SODA 2022). -/
theorem fe210_disproof
    (n : ℕ) (hn : 1 ≤ n) (u0 : Fin n → Fin n → ℕ) (E : ℕ) (hE : 1 ≤ E) :
    let U := maxUtil u0 + 1
    let I := reduceHZ n hn u0 E hE
    0 < I.numAgents ∧
    0 < I.numGoods ∧
    I.numAgents ∣ I.numGoods ∧
    I.numAgents ≤ 56623104 * n ^ 9 * U ^ 3 * E ^ 6 ∧
    I.numGoods ≤ 8618200836926865408 * n ^ 17 * U ^ 7 * E ^ 14 ∧
    (∀ i g, I.val i g ≤ 294912 * n ^ 4 * U ^ 3 * E ^ 4) ∧
    (∀ A : Fin I.numGoods → Fin I.numAgents,
      IsBalanced A → IsEF1 I.val A → IsBalancedFPO I.val A →
      ∃ (xHat : Fin n → Fin n → ℝ) (pHZ : Fin n → ℝ),
        IsApproxHZEquilibrium u0 (1 / (E : ℝ)) xHat pHZ) := by
  intro U
  dsimp only
  generalize hI : reduceHZ n hn u0 E hE = I
  have hU : 1 ≤ U := Nat.succ_le_succ (Nat.zero_le _)
  have hu0 : ∀ i g, u0 i g + 1 ≤ U := fun i g => Nat.succ_le_succ (le_maxUtil u0 i g)
  by_cases h2 : 2 ≤ n
  · have hIeq : I = { numAgents := paramN' n U E
                      numGoods := paramK n U E * paramN' n U E
                      val := fun i g =>
                        gtiUtilityScaled h2 u0 U E ((gtiAgentEquiv n U E).symm i) (gtiGoodType n U E g) } := by
      rw [← hI]; unfold reduceHZ; simp only [h2, ↓reduceDIte]; rfl
    subst hIeq
    have hNpos : 0 < paramN' n U E := by have := paramN'_pos h2 hU hE; omega
    have hKpos : 1 ≤ paramK n U E := by have := paramK_ge h2 hU hE; omega
    have hMpos : 0 < paramK n U E * paramN' n U E := Nat.mul_pos (by omega) hNpos
    refine ⟨hNpos, hMpos, ⟨paramK n U E, by ring⟩,
      paramN'_poly_bound h2 hU hE, paramM_poly_bound h2 hU hE, ?_, ?_⟩
    · intro i g
      have h1 := gtiUtilityScaled_le h2 u0 hu0 ((gtiAgentEquiv n U E).symm i) (gtiGoodType n U E g)
      rw [paramVMax_eq] at h1
      exact h1
    · intro A hbal hef1 hfpo
      have hrep := exact_replication_reduction hNpos (paramK n U E) (2 * paramL n U E * U) hKpos
        (gtiSupply n U E) (gtiSupply_pos h2 hU hE) (sum_gtiSupply n U E)
        (gtiUtilityScaled h2 u0 U E) (gtiUtilityScaled_le h2 u0 hu0)
        (gtiAgentEquiv n U E) (gtiGoodType n U E) rfl (card_gtiGoodType_fiber n U E)
        A hbal hef1 hfpo
      rcases hrep with ⟨hx_feas, _, ⟨w_raw, p_raw, α_raw, hw_raw, hfeas_raw, hcs_raw⟩, hx_ef⟩
      have hw_pos : ∀ k, 0 < w_raw k := fun k => by linarith [hw_raw k]
      have hhz := gold_trash_interpolation_reduction h2 u0 hU hE hu0
        (inducedTypeAlloc (gtiAgentEquiv n U E) (gtiGoodType n U E) (paramK n U E) A)
        hx_feas hx_ef w_raw p_raw α_raw hw_pos hfeas_raw hcs_raw
      let w0 : GTIAgent n U E → ℝ := fun k => (paramL n U E : ℝ) * w_raw k
      rcases hnorm : gtiNormDual w0 p_raw α_raw with ⟨w, p, α⟩
      dsimp only at hhz
      rw [hnorm] at hhz
      exact ⟨gtiExtractXHat _, gtiExtractPHZ h2 p _, hhz⟩
  · -- Trivial `n = 1` case
    have hIeq : I = { numAgents := 1, numGoods := 1, val := fun _ _ => 0 } := by
      rw [← hI]; unfold reduceHZ; simp only [h2, ↓reduceDIte]
    subst hIeq
    have hn1 : n = 1 := by omega
    have hpow_ge1 : ∀ a b : ℕ, 1 ≤ a → 1 ≤ a ^ b := fun a b ha => Nat.one_le_pow b a ha
    have hN_le : 1 ≤ 56623104 * n ^ 9 * U ^ 3 * E ^ 6 := by
      have h1 := hpow_ge1 n 9 hn
      have h2' := hpow_ge1 U 3 hU
      have h3 := hpow_ge1 E 6 hE
      have h4 : 1 ≤ 56623104 * n ^ 9 := Nat.mul_pos (by omega) h1
      have h5 : 1 ≤ 56623104 * n ^ 9 * U ^ 3 := Nat.mul_pos h4 h2'
      exact Nat.mul_pos h5 h3
    have hM_le : 1 ≤ 8618200836926865408 * n ^ 17 * U ^ 7 * E ^ 14 := by
      have h1 := hpow_ge1 n 17 hn
      have h2' := hpow_ge1 U 7 hU
      have h3 := hpow_ge1 E 14 hE
      have h4 : 1 ≤ 8618200836926865408 * n ^ 17 := Nat.mul_pos (by omega) h1
      have h5 : 1 ≤ 8618200836926865408 * n ^ 17 * U ^ 7 := Nat.mul_pos h4 h2'
      exact Nat.mul_pos h5 h3
    refine ⟨by norm_num, by norm_num, ⟨1, rfl⟩,
      hN_le, hM_le, fun _ _ => Nat.zero_le _, ?_⟩
    intro _ _ _ _
    refine ⟨fun _ _ => 1, fun _ => 0,
      fun _ _ => by norm_num,
      fun _ => by simp [hn1],
      fun _ => by simp [hn1],
      fun _ => le_rfl,
      ⟨⟨0, by omega⟩, rfl⟩,
      fun _ => by simp; positivity,
      fun i y _ hy_sum _ => ?_⟩
    have hEpos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
    have huniq : ∀ g : Fin n, g = ⟨0, by omega⟩ := fun g => Fin.ext (by omega)
    have hsum_eq : ∀ f : Fin n → ℝ, ∑ g : Fin n, f g = f ⟨0, by omega⟩ := fun f => by
      have hsub : (Finset.univ : Finset (Fin n)) = {⟨0, by omega⟩} := by
        ext g; simp [huniq g]
      rw [hsub, Finset.sum_singleton]
    rw [hsum_eq] at hy_sum
    rw [hsum_eq, hsum_eq, hy_sum]
    have hε_nn : (0 : ℝ) ≤ 1 / (E : ℝ) := by positivity
    linarith

/-- Corollary 1 combined with `fe210_disproof`:
The hardness reduction persists with strictly positive integer valuations
(`1 ≤ I'.val i g ≤ 884736 * n^4 * U^3 * E^4 + 1`) and `I'.numAgents ∣ I'.numGoods`. -/
theorem fe210_disproof_pos_vals
    (n : ℕ) (hn : 1 ≤ n) (u0 : Fin n → Fin n → ℕ) (E : ℕ) (hE : 1 ≤ E) :
    let U := maxUtil u0 + 1
    let I' := posShiftInstance (reduceHZ n hn u0 E hE)
    0 < I'.numAgents ∧
    0 < I'.numGoods ∧
    I'.numAgents ∣ I'.numGoods ∧
    I'.numAgents ≤ 56623104 * n ^ 9 * U ^ 3 * E ^ 6 ∧
    I'.numGoods ≤ 8618200836926865408 * n ^ 17 * U ^ 7 * E ^ 14 ∧
    (∀ i g, 1 ≤ I'.val i g ∧ I'.val i g ≤ 884736 * n ^ 4 * U ^ 3 * E ^ 4 + 1) ∧
    (∀ A : Fin I'.numGoods → Fin I'.numAgents,
      IsBalanced A → IsEF1 I'.val A → IsBalancedFPO I'.val A →
      ∃ (xHat : Fin n → Fin n → ℝ) (pHZ : Fin n → ℝ),
        IsApproxHZEquilibrium u0 (1 / (E : ℝ)) xHat pHZ) := by
  intro U I'
  obtain ⟨hNpos, hMpos, hdvd, hNle, hMle, hVle, hextr⟩ := fe210_disproof n hn u0 E hE
  refine ⟨hNpos, hMpos, hdvd, hNle, hMle, fun i g => ?_, fun A hbal hef1 hfpo => ?_⟩
  · refine ⟨posShiftVal_pos _ i g, ?_⟩
    have h1 := posShiftVal_le hVle i g
    dsimp only [I', posShiftInstance, U] at h1 ⊢
    have heq : 3 * (294912 * n ^ 4 * (maxUtil u0 + 1) ^ 3 * E ^ 4) + 1 =
        884736 * n ^ 4 * (maxUtil u0 + 1) ^ 3 * E ^ 4 + 1 := by ring
    omega
  · have hpres := posShift_preserves_ef1_and_fpo hNpos hdvd (reduceHZ n hn u0 E hE).val A hbal
    exact hextr A hbal (hpres.2 hef1) (hpres.1.mp hfpo)

end EndToEndReduction

end FE210

#print axioms FE210.fe210_disproof
#print axioms FE210.fe210_disproof_pos_vals
