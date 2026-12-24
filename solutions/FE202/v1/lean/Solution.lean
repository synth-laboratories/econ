import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace FE202

open scoped BigOperators

/-!
================================================================================
SECTION 1: Base-2 Logarithm, Binary Entropy, Gibbs' Inequality, and Concavity
================================================================================
-/

noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

noncomputable def negMulLog2 (x : ℝ) : ℝ := Real.negMulLog x / Real.log 2

noncomputable def h (p : ℝ) : ℝ := negMulLog2 p + negMulLog2 (1 - p)

lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

lemma log_two_ne_zero : Real.log 2 ≠ 0 := ne_of_gt log_two_pos

lemma log2_one : log2 1 = 0 := by simp [log2]

lemma log2_two : log2 2 = 1 := by
  simp [log2, div_self log_two_ne_zero]

lemma log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y := by
  simp only [log2, Real.log_mul hx hy, add_div]

lemma log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x / y) = log2 x - log2 y := by
  simp only [log2, Real.log_div hx hy, sub_div]

lemma log2_inv (x : ℝ) : log2 x⁻¹ = -log2 x := by
  simp only [log2, Real.log_inv, neg_div]

lemma log2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x :=
  div_nonneg (Real.log_nonneg hx) (le_of_lt log_two_pos)

lemma log2_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (le_of_lt log_two_pos)

lemma negMulLog2_eq (x : ℝ) : negMulLog2 x = -(x * log2 x) := by
  simp only [negMulLog2, Real.negMulLog, log2]
  ring

lemma negMulLog2_zero : negMulLog2 0 = 0 := by
  simp [negMulLog2]

lemma negMulLog2_one : negMulLog2 1 = 0 := by
  simp [negMulLog2]

lemma negMulLog2_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ negMulLog2 x := by
  rw [negMulLog2]
  exact div_nonneg (Real.negMulLog_nonneg hx0 hx1) (le_of_lt log_two_pos)

lemma h_zero : h 0 = 0 := by
  simp [h, negMulLog2_zero, negMulLog2_one]

lemma h_one : h 1 = 0 := by
  simp [h, negMulLog2_zero, negMulLog2_one]

lemma h_symm (p : ℝ) : h (1 - p) = h p := by
  simp only [h, sub_sub_cancel, add_comm]

lemma h_half : h (1 / 2 : ℝ) = 1 := by
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h, h1, negMulLog2_eq, one_div, log2_inv, log2_two]
  ring

lemma h_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ h p :=
  add_nonneg (negMulLog2_nonneg hp0 hp1) (negMulLog2_nonneg (by linarith) (by linarith))

lemma continuous_h : Continuous h := by
  unfold h negMulLog2
  exact ((Real.continuous_negMulLog.div_const _).add
    ((Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).div_const _))

lemma concaveOn_h : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) h := by
  have h1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.negMulLog :=
    Real.concaveOn_negMulLog.subset (fun _ hx => hx.1) (convex_Icc 0 1)
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => Real.negMulLog (1 - x)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hx.2]
    have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hy.2]
    have hcomb : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]; nlinarith
    dsimp only
    rw [hcomb]
    exact Real.concaveOn_negMulLog.2 hx' hy' ha hb hab
  have hsum : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x => Real.negMulLog x + Real.negMulLog (1 - x)) := h1.add h2
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hle := hsum.2 hx hy ha hb hab
  have hpos : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (le_of_lt log_two_pos)
  simp only [h, negMulLog2, smul_eq_mul, div_eq_mul_inv] at hle ⊢
  nlinarith

/-- Binary Gibbs inequality: for all `p ∈ [0, 1]` and `q ∈ (0, 1)`,
    `h(p) ≤ p * log₂(1/q) + (1 - p) * log₂(1/(1 - q))`. -/
lemma h_le_gibbs {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    h p ≤ p * log2 (1 / q) + (1 - p) * log2 (1 / (1 - q)) := by
  have hq1' : 0 < 1 - q := by linarith
  by_cases hpz : p = 0
  · subst hpz
    rw [h_zero]
    have h1 : 1 ≤ 1 / (1 - q) := (one_le_div hq1').mpr (by linarith)
    have := log2_nonneg h1
    linarith
  by_cases hpo : p = 1
  · subst hpo
    rw [h_one]
    have h1 : 1 ≤ 1 / q := (one_le_div hq0).mpr (le_of_lt hq1)
    have := log2_nonneg h1
    linarith
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
  have hp1_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith) (by intro heq; apply hpo; linarith)
  have hlog1 : Real.log (q / p) ≤ q / p - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hq0 hp_pos)
  have hlog2 : Real.log ((1 - q) / (1 - p)) ≤ (1 - q) / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hq1' hp1_pos)
  have hcomb : p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ 0 := by
    have h1 : p * Real.log (q / p) ≤ p * (q / p - 1) :=
      mul_le_mul_of_nonneg_left hlog1 (le_of_lt hp_pos)
    have h2 : (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ (1 - p) * ((1 - q) / (1 - p) - 1) :=
      mul_le_mul_of_nonneg_left hlog2 (le_of_lt hp1_pos)
    have h3 : p * (q / p - 1) + (1 - p) * ((1 - q) / (1 - p) - 1) = 0 := by
      field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos]
      ring
    linarith
  have hdiv : (p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p))) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hcomb (le_of_lt log_two_pos)
  rw [Real.log_div (ne_of_gt hq0) (ne_of_gt hp_pos),
      Real.log_div (ne_of_gt hq1') (ne_of_gt hp1_pos)] at hdiv
  simp only [h, negMulLog2_eq, log2, one_div, Real.log_inv]
  have hrewrite :
      (-(p * (Real.log p / Real.log 2)) + -((1 - p) * (Real.log (1 - p) / Real.log 2))) -
      (p * (-Real.log q / Real.log 2) + (1 - p) * (-Real.log (1 - q) / Real.log 2)) =
      (p * (Real.log q - Real.log p) + (1 - p) * (Real.log (1 - q) - Real.log (1 - p))) / Real.log 2 := by
    ring
  linarith

lemma h_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : h p ≤ 1 := by
  have h1 := h_le_gibbs hp0 hp1 (q := 1 / 2) (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h3, h2, log2_two] at h1
  linarith

/-- General finite Gibbs inequality: if `p, q : ι → ℝ` are nonnegative with
    `∑ i ∈ s, q i ≤ ∑ i ∈ s, p i` and `p i > 0 → q i > 0`, then
    `∑ i ∈ s, negMulLog2 (p i) ≤ ∑ i ∈ s, (if p i = 0 then 0 else -(p i * log2 (q i)))`. -/
lemma gibbs_sum_le {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hsum : ∑ i ∈ s, q i ≤ ∑ i ∈ s, p i)
    (hsupp : ∀ i ∈ s, 0 < p i → 0 < q i) :
    ∑ i ∈ s, negMulLog2 (p i) ≤
      ∑ i ∈ s, if p i = 0 then 0 else -(p i * log2 (q i)) := by
  have hterm : ∀ i ∈ s,
      negMulLog2 (p i) - (if p i = 0 then 0 else -(p i * log2 (q i))) ≤
        (q i - p i) / Real.log 2 := by
    intro i hi
    by_cases hpi : p i = 0
    · simp only [hpi, negMulLog2_zero, ↓reduceIte, sub_zero]
      exact div_nonneg (hq i hi) (le_of_lt log_two_pos)
    · have hpp : 0 < p i := lt_of_le_of_ne (hp i hi) (Ne.symm hpi)
      have hqp : 0 < q i := hsupp i hi hpp
      simp only [hpi, ↓reduceIte, negMulLog2_eq, log2]
      have hlog : Real.log (q i / p i) ≤ q i / p i - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hqp hpp)
      have hmul : p i * Real.log (q i / p i) ≤ p i * (q i / p i - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hpp)
      have hsimpl : p i * (q i / p i - 1) = q i - p i := by
        field_simp [ne_of_gt hpp]
      rw [Real.log_div (ne_of_gt hqp) (ne_of_gt hpp)] at hmul
      have hdiv : p i * (Real.log (q i) - Real.log (p i)) / Real.log 2 ≤ (q i - p i) / Real.log 2 :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt log_two_pos)
      have heq : -(p i * (Real.log (p i) / Real.log 2)) - -(p i * (Real.log (q i) / Real.log 2)) =
          p i * (Real.log (q i) - Real.log (p i)) / Real.log 2 := by ring
      linarith
  have htot := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib] at htot
  have hnonpos : (∑ i ∈ s, q i - ∑ i ∈ s, p i) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt log_two_pos)
  linarith

/-!
================================================================================
SECTION 2: Finite Discrete Information Theory
================================================================================
-/

structure IsProbDist {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ P ω
  sum_eq_one : ∑ ω, P ω = 1

def law {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : Ω → ℝ) (X : Ω → α) (x : α) : ℝ :=
  ∑ ω, if X ω = x then P ω else 0

noncomputable def H {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : Ω → ℝ) (X : Ω → α) : ℝ :=
  ∑ x : α, negMulLog2 (law P X x)

noncomputable def H_cond {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (P : Ω → ℝ) (X : Ω → α) (Z : Ω → β) : ℝ :=
  H P (fun ω => (X ω, Z ω)) - H P Z

noncomputable def I_cond {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  H_cond P X Z - H_cond P X (fun ω => (Y ω, Z ω))

noncomputable def condProbBool {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → Bool) (Z : Ω → β) (z : β) : ℝ :=
  if law P Z z = 0 then 0 else law P (fun ω => (X ω, Z ω)) (true, z) / law P Z z

noncomputable def condExp {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    (P : Ω → ℝ) (A : Ω → ℝ) (Z : Ω → β) (z : β) : ℝ :=
  if law P Z z = 0 then 0 else (∑ ω, if Z ω = z then P ω * A ω else 0) / law P Z z

def CondIndep {Ω α β γ : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ x y z,
    law P (fun ω => (X ω, Y ω, Z ω)) (x, y, z) * law P Z z =
      law P (fun ω => (X ω, Z ω)) (x, z) * law P (fun ω => (Y ω, Z ω)) (y, z)

section InfoLemmas

variable {Ω α β γ : Type*} [Fintype Ω]

lemma law_nonneg [DecidableEq α] {P : Ω → ℝ} (hP : IsProbDist P) (X : Ω → α) (x : α) :
    0 ≤ law P X x := by
  unfold law
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact hP.nonneg ω
  · exact le_rfl

lemma law_sum [Fintype α] [DecidableEq α] {P : Ω → ℝ} (hP : IsProbDist P) (X : Ω → α) :
    ∑ x : α, law P X x = 1 := by
  unfold law
  rw [Finset.sum_comm]
  have : ∀ ω : Ω, (∑ x : α, if X ω = x then P ω else 0) = P ω := by
    intro ω
    simp [Finset.sum_ite_eq]
  simp_rw [this]
  exact hP.sum_eq_one

lemma law_le_one [Fintype α] [DecidableEq α] {P : Ω → ℝ} (hP : IsProbDist P) (X : Ω → α) (x : α) :
    law P X x ≤ 1 := by
  rw [← law_sum hP X]
  exact Finset.single_le_sum (fun a _ => law_nonneg hP X a) (Finset.mem_univ x)

lemma law_pair_sum_left [Fintype α] [DecidableEq α] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (y : β) :
    ∑ x : α, law P (fun ω => (X ω, Y ω)) (x, y) = law P Y y := by
  unfold law
  rw [Finset.sum_comm]
  congr 1 with ω
  by_cases hy : Y ω = y
  · subst hy
    simp [Prod.mk.injEq]
  · simp [Prod.mk.injEq, hy]

lemma law_pair_sum_right [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (x : α) :
    ∑ y : β, law P (fun ω => (X ω, Y ω)) (x, y) = law P X x := by
  unfold law
  rw [Finset.sum_comm]
  congr 1 with ω
  by_cases hx : X ω = x
  · subst hx
    simp [Prod.mk.injEq]
  · simp [Prod.mk.injEq, hx]

lemma law_pair_le_right [Fintype α] [DecidableEq α] [DecidableEq β]
    {P : Ω → ℝ} (hP : IsProbDist P) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    law P (fun ω => (X ω, Y ω)) (x, y) ≤ law P Y y := by
  rw [← law_pair_sum_left P X Y y]
  exact Finset.single_le_sum (fun a _ => law_nonneg hP _ (a, y)) (Finset.mem_univ x)

lemma law_pair_le_left [DecidableEq α] [Fintype β] [DecidableEq β]
    {P : Ω → ℝ} (hP : IsProbDist P) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    law P (fun ω => (X ω, Y ω)) (x, y) ≤ law P X x := by
  rw [← law_pair_sum_right P X Y x]
  exact Finset.single_le_sum (fun b _ => law_nonneg hP _ (x, b)) (Finset.mem_univ y)

lemma law_comp_equiv [DecidableEq α] {α' : Type*} [DecidableEq α']
    (P : Ω → ℝ) (X : Ω → α) (e : α ≃ α') (x' : α') :
    law P (fun ω => e (X ω)) x' = law P X (e.symm x') := by
  unfold law
  congr 1 with ω
  simp [e.eq_symm_apply.symm]

lemma H_comp_equiv [Fintype α] [DecidableEq α] {α' : Type*} [Fintype α'] [DecidableEq α']
    (P : Ω → ℝ) (X : Ω → α) (e : α ≃ α') :
    H P (fun ω => e (X ω)) = H P X := by
  unfold H
  simp_rw [law_comp_equiv]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

lemma H_pair_comm [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    H P (fun ω => (X ω, Y ω)) = H P (fun ω => (Y ω, X ω)) :=
  (H_comp_equiv P (fun ω => (X ω, Y ω)) (Equiv.prodComm α β)).symm

lemma H_pair_assoc [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    H P (fun ω => ((X ω, Y ω), Z ω)) = H P (fun ω => (X ω, (Y ω, Z ω))) :=
  (H_comp_equiv P (fun ω => ((X ω, Y ω), Z ω)) (Equiv.prodAssoc α β γ)).symm

lemma H_pair_of_det [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → α) (g : α → β) :
    H P (fun ω => (X ω, g (X ω))) = H P X := by
  unfold H
  rw [Fintype.sum_prod_type]
  congr 1 with x
  have hsingle : ∀ y : β, y ≠ g x → law P (fun ω => (X ω, g (X ω))) (x, y) = 0 := by
    intro y hy
    unfold law
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with h
    · exfalso
      have hx : X ω = x := (Prod.mk.inj h).1
      have hgx : g (X ω) = y := (Prod.mk.inj h).2
      exact hy (hx ▸ hgx.symm)
    · rfl
  rw [Finset.sum_eq_single (g x)]
  · congr 1
    unfold law
    congr 1 with ω
    by_cases hx : X ω = x
    · simp [hx]
    · simp [hx]
  · intro y _ hy
    rw [hsingle y hy, negMulLog2_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

lemma H_cond_of_det [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → α) (g : α → β) :
    H_cond P (fun ω => g (X ω)) X = 0 := by
  unfold H_cond
  rw [H_pair_comm, H_pair_of_det, sub_self]

lemma H_cond_pair_of_det [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Z : Ω → γ) (g : α × γ → β) :
    H_cond P (fun ω => (X ω, g (X ω, Z ω))) Z = H_cond P X Z := by
  unfold H_cond
  congr 1
  let e : (α × β) × γ ≃ (α × γ) × β :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have h1 := H_comp_equiv P (fun ω => ((X ω, g (X ω, Z ω)), Z ω)) e
  calc H P (fun ω => ((X ω, g (X ω, Z ω)), Z ω))
    _ = H P (fun ω => ((X ω, Z ω), g (X ω, Z ω))) := h1.symm
    _ = H P (fun ω => (X ω, Z ω)) := H_pair_of_det P (fun ω => (X ω, Z ω)) g

lemma H_cond_chain_pair [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    H_cond P (fun ω => (X ω, Y ω)) Z =
      H_cond P X Z + H_cond P Y (fun ω => (X ω, Z ω)) := by
  unfold H_cond
  let e : (α × β) × γ ≃ β × (α × γ) :=
    { toFun := fun p => (p.1.2, (p.1.1, p.2))
      invFun := fun q => ((q.2.1, q.1), q.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have h2 : H P (fun ω => ((X ω, Y ω), Z ω)) = H P (fun ω => (Y ω, (X ω, Z ω))) :=
    (H_comp_equiv P (fun ω => ((X ω, Y ω), Z ω)) e).symm
  rw [h2]
  ring

lemma H_cond_comp_right_equiv [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {β' : Type*} [Fintype β'] [DecidableEq β']
    (P : Ω → ℝ) (X : Ω → α) (Z : Ω → β) (e : β ≃ β') :
    H_cond P X (fun ω => e (Z ω)) = H_cond P X Z := by
  unfold H_cond
  rw [H_comp_equiv P Z e]
  have h1 := H_comp_equiv P (fun ω => (X ω, Z ω)) (Equiv.prodCongr (Equiv.refl α) e)
  rw [show (fun ω => (X ω, e (Z ω))) = fun ω => (Equiv.prodCongr (Equiv.refl α) e) (X ω, Z ω) from rfl, h1]

lemma H_cond_add_det_right [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Z : Ω → β) (g : β → γ) :
    H_cond P X (fun ω => (g (Z ω), Z ω)) = H_cond P X Z := by
  unfold H_cond
  have h1 : H P (fun ω => (g (Z ω), Z ω)) = H P Z := by
    rw [H_pair_comm, H_pair_of_det]
  have h2 : H P (fun ω => (X ω, (g (Z ω), Z ω))) = H P (fun ω => (X ω, Z ω)) := by
    let e : α × (γ × β) ≃ (α × β) × γ :=
      { toFun := fun p => ((p.1, p.2.2), p.2.1)
        invFun := fun q => (q.1.1, (q.2, q.1.2))
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have he := (H_comp_equiv P (fun ω => (X ω, (g (Z ω), Z ω))) e).symm
    have hdet := H_pair_of_det P (fun ω => (X ω, Z ω)) (fun p : α × β => g p.2)
    exact he.trans hdet
  rw [h1, h2]

/-- Fiber decomposition of conditional entropy:
    `H(X | Z) = ∑ z, P(Z = z) * ∑ x, negMulLog2 (P(X = x, Z = z) / P(Z = z))`. -/
lemma H_cond_eq_sum_fiber [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {P : Ω → ℝ} (hP : IsProbDist P) (X : Ω → α) (Z : Ω → β) :
    H_cond P X Z =
      ∑ z : β, law P Z z *
        ∑ x : α, negMulLog2 (law P (fun ω => (X ω, Z ω)) (x, z) / law P Z z) := by
  unfold H_cond H
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  congr 1 with z
  by_cases hz : law P Z z = 0
  · rw [hz, negMulLog2_zero, zero_mul, sub_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hle := law_pair_le_right hP X Z x z
    have hnn := law_nonneg hP (fun ω => (X ω, Z ω)) (x, z)
    have hxz : law P (fun ω => (X ω, Z ω)) (x, z) = 0 := le_antisymm (hz ▸ hle) hnn
    rw [hxz, negMulLog2_zero]
  · have hz_pos : 0 < law P Z z := lt_of_le_of_ne (law_nonneg hP Z z) (Ne.symm hz)
    rw [Finset.mul_sum]
    have hterm : ∀ x : α,
        law P Z z * negMulLog2 (law P (fun ω => (X ω, Z ω)) (x, z) / law P Z z) =
          negMulLog2 (law P (fun ω => (X ω, Z ω)) (x, z)) +
            law P (fun ω => (X ω, Z ω)) (x, z) * log2 (law P Z z) := by
      intro x
      by_cases hxz : law P (fun ω => (X ω, Z ω)) (x, z) = 0
      · simp [hxz, negMulLog2_zero]
      · simp only [negMulLog2_eq, log2_div hxz hz]
        field_simp [hz]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, law_pair_sum_left, negMulLog2_eq]
    ring

lemma H_cond_nonneg [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {P : Ω → ℝ} (hP : IsProbDist P) (X : Ω → α) (Z : Ω → β) :
    0 ≤ H_cond P X Z := by
  rw [H_cond_eq_sum_fiber hP]
  refine Finset.sum_nonneg fun z _ => mul_nonneg (law_nonneg hP Z z) ?_
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases hz : law P Z z = 0
  · simp [hz, negMulLog2_zero]
  · have hz_pos : 0 < law P Z z := lt_of_le_of_ne (law_nonneg hP Z z) (Ne.symm hz)
    exact negMulLog2_nonneg
      (div_nonneg (law_nonneg hP _ _) (le_of_lt hz_pos))
      ((div_le_one hz_pos).mpr (law_pair_le_right hP X Z x z))

lemma H_nonneg [Fintype α] [DecidableEq α] {P : Ω → ℝ} (hP : IsProbDist P) (X : Ω → α) :
    0 ≤ H P X := by
  unfold H
  exact Finset.sum_nonneg fun x _ => negMulLog2_nonneg (law_nonneg hP X x) (law_le_one hP X x)

lemma entropy_dist_le_log2_card [Fintype α] (q : α → ℝ)
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x : α, q x = 1) (hcard : 0 < Fintype.card α) :
    ∑ x : α, negMulLog2 (q x) ≤ log2 (Fintype.card α) := by
  have hc_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hcard
  have hgibbs := gibbs_sum_le Finset.univ q (fun _ => 1 / (Fintype.card α : ℝ))
    (fun x _ => hq_nn x)
    (fun _ _ => by positivity)
    (by
      rw [hq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [ne_of_gt hc_pos]
      exact le_rfl)
    (fun _ _ _ => by positivity)
  have hrhs : (∑ x : α, if q x = 0 then 0 else -(q x * log2 (1 / (Fintype.card α : ℝ)))) =
      log2 (Fintype.card α) := by
    have h1 : ∀ x : α,
        (if q x = 0 then 0 else -(q x * log2 (1 / (Fintype.card α : ℝ)))) =
          q x * log2 (Fintype.card α) := by
      intro x
      by_cases hqx : q x = 0
      · simp [hqx]
      · simp only [hqx, ↓reduceIte, one_div, log2_inv]
        ring
    simp_rw [h1, ← Finset.sum_mul, hq_sum, one_mul]
  linarith

lemma H_cond_le_log2_card [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {P : Ω → ℝ} (hP : IsProbDist P) (X : Ω → α) (Z : Ω → β) (hcard : 0 < Fintype.card α) :
    H_cond P X Z ≤ log2 (Fintype.card α) := by
  rw [H_cond_eq_sum_fiber hP]
  calc
    ∑ z : β, law P Z z *
        ∑ x : α, negMulLog2 (law P (fun ω => (X ω, Z ω)) (x, z) / law P Z z)
      ≤ ∑ z : β, law P Z z * log2 (Fintype.card α) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : law P Z z = 0
        · simp [hz]
        · have hz_pos : 0 < law P Z z := lt_of_le_of_ne (law_nonneg hP Z z) (Ne.symm hz)
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hz_pos)
          refine entropy_dist_le_log2_card _ ?_ ?_ hcard
          · intro x; exact div_nonneg (law_nonneg hP _ _) (le_of_lt hz_pos)
          · rw [← Finset.sum_div, law_pair_sum_left, div_self hz]
    _ = log2 (Fintype.card α) := by
        rw [← Finset.sum_mul, law_sum hP Z, one_mul]

lemma H_le_log2_card [Fintype α] [DecidableEq α] {P : Ω → ℝ} (hP : IsProbDist P)
    (X : Ω → α) (hcard : 0 < Fintype.card α) :
    H P X ≤ log2 (Fintype.card α) :=
  entropy_dist_le_log2_card (law P X) (law_nonneg hP X) (law_sum hP X) hcard

/-- Conditioning reduces entropy: `H(X | Z) ≤ H(X)`. -/
lemma H_cond_le_H [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {P : Ω → ℝ} (hP : IsProbDist P) (X : Ω → α) (Z : Ω → β) :
    H_cond P X Z ≤ H P X := by
  unfold H_cond
  have hgibbs := gibbs_sum_le (Finset.univ : Finset (α × β))
    (fun p => law P (fun ω => (X ω, Z ω)) p)
    (fun p => law P X p.1 * law P Z p.2)
    (fun p _ => law_nonneg hP _ p)
    (fun p _ => mul_nonneg (law_nonneg hP X p.1) (law_nonneg hP Z p.2))
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, law_sum hP Z, mul_one, law_sum hP X]
      rw [law_sum hP (fun ω => (X ω, Z ω))])
    (fun p _ hp => by
      have hx : 0 < law P X p.1 := lt_of_lt_of_le hp (law_pair_le_left hP X Z p.1 p.2)
      have hz : 0 < law P Z p.2 := lt_of_lt_of_le hp (law_pair_le_right hP X Z p.1 p.2)
      exact mul_pos hx hz)
  have hrhs : (∑ p : α × β,
      if law P (fun ω => (X ω, Z ω)) p = 0 then 0
      else -(law P (fun ω => (X ω, Z ω)) p * log2 (law P X p.1 * law P Z p.2))) =
      H P X + H P Z := by
    have hsplit : ∀ p : α × β,
        (if law P (fun ω => (X ω, Z ω)) p = 0 then 0
        else -(law P (fun ω => (X ω, Z ω)) p * log2 (law P X p.1 * law P Z p.2))) =
        -(law P (fun ω => (X ω, Z ω)) p * log2 (law P X p.1)) +
        -(law P (fun ω => (X ω, Z ω)) p * log2 (law P Z p.2)) := by
      intro p
      by_cases hp : law P (fun ω => (X ω, Z ω)) p = 0
      · simp [hp]
      · have hpp : 0 < law P (fun ω => (X ω, Z ω)) p :=
          lt_of_le_of_ne (law_nonneg hP _ p) (Ne.symm hp)
        have hx : law P X p.1 ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le hpp (law_pair_le_left hP X Z p.1 p.2))
        have hz : law P Z p.2 ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le hpp (law_pair_le_right hP X Z p.1 p.2))
        simp only [hp, ↓reduceIte, log2_mul hx hz]
        ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ p : α × β, -(law P (fun ω => (X ω, Z ω)) p * log2 (law P X p.1))) = H P X := by
      rw [Fintype.sum_prod_type]
      unfold H
      congr 1 with x
      simp_rw [← neg_mul, ← Finset.sum_mul, Finset.sum_neg_distrib, law_pair_sum_right, negMulLog2_eq]
      ring
    have h2 : (∑ p : α × β, -(law P (fun ω => (X ω, Z ω)) p * log2 (law P Z p.2))) = H P Z := by
      rw [Fintype.sum_prod_type_right]
      unfold H
      congr 1 with z
      simp_rw [← neg_mul, ← Finset.sum_mul, Finset.sum_neg_distrib, law_pair_sum_left, negMulLog2_eq]
      ring
    rw [h1, h2]
  have hH : H P (fun ω => (X ω, Z ω)) ≤ H P X + H P Z := by
    unfold H at hgibbs hrhs ⊢
    linarith
  linarith

lemma I_cond_comm [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    I_cond P X Y Z = I_cond P Y X Z := by
  unfold I_cond H_cond
  let e : α × (β × γ) ≃ β × (α × γ) :=
    { toFun := fun p => (p.2.1, (p.1, p.2.2))
      invFun := fun q => (q.2.1, (q.1, q.2.2))
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have h1 : H P (fun ω => (X ω, (Y ω, Z ω))) = H P (fun ω => (Y ω, (X ω, Z ω))) :=
    (H_comp_equiv P (fun ω => (X ω, (Y ω, Z ω))) e).symm
  rw [h1]
  ring

lemma H_bool {P : Ω → ℝ} (hP : IsProbDist P) (X : Ω → Bool) :
    H P X = h (law P X true) := by
  unfold H h
  rw [Fintype.sum_bool]
  have hsum := law_sum hP X
  rw [Fintype.sum_bool] at hsum
  have hf : law P X false = 1 - law P X true := by linarith
  rw [hf]

lemma condProbBool_mem_Icc [DecidableEq β] {P : Ω → ℝ} (hP : IsProbDist P)
    (X : Ω → Bool) (Z : Ω → β) (z : β) :
    condProbBool P X Z z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold condProbBool
  split_ifs with hz
  · exact ⟨le_rfl, zero_le_one⟩
  · have hz_pos : 0 < law P Z z := lt_of_le_of_ne (law_nonneg hP Z z) (Ne.symm hz)
    exact ⟨div_nonneg (law_nonneg hP _ _) (le_of_lt hz_pos),
           (div_le_one hz_pos).mpr (law_pair_le_right hP X Z true z)⟩

lemma H_cond_bool [Fintype β] [DecidableEq β] {P : Ω → ℝ} (hP : IsProbDist P)
    (X : Ω → Bool) (Z : Ω → β) :
    H_cond P X Z = ∑ z : β, law P Z z * h (condProbBool P X Z z) := by
  rw [H_cond_eq_sum_fiber hP]
  congr 1 with z
  by_cases hz : law P Z z = 0
  · simp [hz]
  · congr 1
    rw [Fintype.sum_bool]
    unfold h condProbBool
    simp only [hz, ↓reduceIte]
    have hsum := law_pair_sum_left P X Z z
    rw [Fintype.sum_bool] at hsum
    have hf : law P (fun ω => (X ω, Z ω)) (false, z) / law P Z z =
        1 - law P (fun ω => (X ω, Z ω)) (true, z) / law P Z z := by
      field_simp [hz]
      linarith
    rw [hf]

lemma sum_law_mul [Fintype β] [DecidableEq β] (P : Ω → ℝ) (Z : Ω → β) (f : β → ℝ) :
    ∑ z : β, law P Z z * f z = ∑ ω : Ω, P ω * f (Z ω) := by
  unfold law
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1 with ω
  have h1 : ∀ z : β, (if Z ω = z then P ω else 0) * f z =
      if Z ω = z then P ω * f z else 0 := by
    intro z; split_ifs <;> ring
  simp_rw [h1]
  simp [Finset.sum_ite_eq]

lemma H_cond_bool_exp [Fintype β] [DecidableEq β] {P : Ω → ℝ} (hP : IsProbDist P)
    (X : Ω → Bool) (Z : Ω → β) :
    H_cond P X Z = ∑ ω : Ω, P ω * h (condProbBool P X Z (Z ω)) := by
  rw [H_cond_bool hP, sum_law_mul]

/-- Conditional independence implies invariance of conditional entropy. -/
lemma CondIndep.H_cond_eq [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    {P : Ω → ℝ} (hP : IsProbDist P) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hci : CondIndep P X Y Z) :
    H_cond P X (fun ω => (Y ω, Z ω)) = H_cond P X Z := by
  rw [H_cond_eq_sum_fiber hP X (fun ω => (Y ω, Z ω)), H_cond_eq_sum_fiber hP X Z]
  rw [Fintype.sum_prod_type_right]
  congr 1 with z
  have hterm : ∀ y : β,
      law P (fun ω => (Y ω, Z ω)) (y, z) *
        ∑ x : α, negMulLog2 (law P (fun ω => (X ω, (Y ω, Z ω))) (x, (y, z)) /
          law P (fun ω => (Y ω, Z ω)) (y, z)) =
      law P (fun ω => (Y ω, Z ω)) (y, z) *
        ∑ x : α, negMulLog2 (law P (fun ω => (X ω, Z ω)) (x, z) / law P Z z) := by
    intro y
    by_cases hyz : law P (fun ω => (Y ω, Z ω)) (y, z) = 0
    · simp [hyz]
    · have hz_ne : law P Z z ≠ 0 := by
        intro hz
        have hle := law_pair_le_right hP Y Z y z
        have hnn := law_nonneg hP (fun ω => (Y ω, Z ω)) (y, z)
        exact hyz (le_antisymm (hz ▸ hle) hnn)
      congr 1
      congr 1 with x
      congr 1
      have hci_xyz := hci x y z
      have hlaw_eq : law P (fun ω => (X ω, (Y ω, Z ω))) (x, (y, z)) =
          law P (fun ω => (X ω, Y ω, Z ω)) (x, y, z) := rfl
      rw [hlaw_eq]
      field_simp [hyz, hz_ne]
      linarith
  simp_rw [hterm, ← Finset.sum_mul, law_pair_sum_left]

lemma CondIndep.condProbBool_eq [Fintype β] [DecidableEq β] [DecidableEq γ]
    {P : Ω → ℝ} (hP : IsProbDist P) {X : Ω → Bool} {Y : Ω → β} {Z : Ω → γ}
    (hci : CondIndep P X Y Z) {y : β} {z : γ}
    (hyz : law P (fun ω => (Y ω, Z ω)) (y, z) ≠ 0) :
    condProbBool P X (fun ω => (Y ω, Z ω)) (y, z) = condProbBool P X Z z := by
  have hz : law P Z z ≠ 0 := by
    intro hz0
    have hle := law_pair_le_right hP Y Z y z
    have hnn := law_nonneg hP (fun ω => (Y ω, Z ω)) (y, z)
    exact hyz (le_antisymm (hz0 ▸ hle) hnn)
  unfold condProbBool
  simp only [hyz, hz, ↓reduceIte]
  have hci_t := hci true y z
  have hlaw_eq : law P (fun ω => (X ω, (Y ω, Z ω))) (true, (y, z)) =
      law P (fun ω => (X ω, Y ω, Z ω)) (true, y, z) := rfl
  rw [hlaw_eq]
  field_simp [hyz, hz]
  linarith

lemma CondIndep.symm [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {P : Ω → ℝ} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hci : CondIndep P X Y Z) : CondIndep P Y X Z := by
  intro y x z
  have h1 := hci x y z
  have heq : law P (fun ω => (Y ω, X ω, Z ω)) (y, x, z) =
      law P (fun ω => (X ω, Y ω, Z ω)) (x, y, z) := by
    unfold law
    congr 1 with ω
    simp [Prod.mk.injEq, and_left_comm]
  rw [heq, h1, mul_comm]

/-- Applying deterministic functions of `(X, Z)` and `(Y, Z)` preserves conditional independence. -/
lemma CondIndep.comp [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [DecidableEq γ] {α' β' : Type*} [DecidableEq α'] [DecidableEq β']
    {P : Ω → ℝ} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hci : CondIndep P X Y Z) (g₁ : α × γ → α') (g₂ : β × γ → β') :
    CondIndep P (fun ω => g₁ (X ω, Z ω)) (fun ω => g₂ (Y ω, Z ω)) Z := by
  intro a b z
  have h1 : law P (fun ω => (g₁ (X ω, Z ω), g₂ (Y ω, Z ω), Z ω)) (a, b, z) =
      ∑ x : α, ∑ y : β,
        if g₁ (x, z) = a ∧ g₂ (y, z) = b then
          law P (fun ω => (X ω, Y ω, Z ω)) (x, y, z)
        else 0 := by
    unfold law
    have hlhs : (∑ ω : Ω, if (g₁ (X ω, Z ω), g₂ (Y ω, Z ω), Z ω) = (a, b, z) then P ω else 0) =
        ∑ ω : Ω, ∑ x : α, ∑ y : β,
          if (X ω = x ∧ Y ω = y ∧ Z ω = z) ∧ (g₁ (x, z) = a ∧ g₂ (y, z) = b) then P ω else 0 := by
      congr 1 with ω
      have hinner : ∀ x : α,
          (∑ y : β, if (X ω = x ∧ Y ω = y ∧ Z ω = z) ∧ (g₁ (x, z) = a ∧ g₂ (y, z) = b)
            then P ω else 0) =
          if (X ω = x ∧ Z ω = z) ∧ (g₁ (x, z) = a ∧ g₂ (Y ω, z) = b) then P ω else 0 := by
        intro x
        rw [Finset.sum_eq_single (Y ω)]
        · simp
        · intro y _ hy
          simp [Ne.symm hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hinner]
      rw [Finset.sum_eq_single (X ω)]
      · by_cases hz : Z ω = z
        · subst hz; simp [Prod.mk.injEq]
        · simp [Prod.mk.injEq, hz]
      · intro x _ hx
        simp [Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hlhs, Finset.sum_comm]
    congr 1 with x
    rw [Finset.sum_comm]
    congr 1 with y
    split_ifs with hg
    · congr 1 with ω; simp [Prod.mk.injEq, hg]
    · refine Finset.sum_eq_zero fun ω _ => by simp [hg]
  have h2 : law P (fun ω => (g₁ (X ω, Z ω), Z ω)) (a, z) =
      ∑ x : α, if g₁ (x, z) = a then law P (fun ω => (X ω, Z ω)) (x, z) else 0 := by
    unfold law
    have hrewrite : (∑ ω : Ω, if (g₁ (X ω, Z ω), Z ω) = (a, z) then P ω else 0) =
        ∑ ω : Ω, ∑ x : α,
          if (X ω = x ∧ Z ω = z) ∧ g₁ (x, z) = a then P ω else 0 := by
      congr 1 with ω
      rw [Finset.sum_eq_single (X ω)]
      · by_cases hz : Z ω = z
        · subst hz; simp [Prod.mk.injEq]
        · simp [Prod.mk.injEq, hz]
      · intro x _ hx; simp [Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hrewrite, Finset.sum_comm]
    congr 1 with x
    split_ifs with hg
    · congr 1 with ω; simp [Prod.mk.injEq, hg]
    · refine Finset.sum_eq_zero fun ω _ => by simp [hg]
  have h3 : law P (fun ω => (g₂ (Y ω, Z ω), Z ω)) (b, z) =
      ∑ y : β, if g₂ (y, z) = b then law P (fun ω => (Y ω, Z ω)) (y, z) else 0 := by
    unfold law
    have hrewrite : (∑ ω : Ω, if (g₂ (Y ω, Z ω), Z ω) = (b, z) then P ω else 0) =
        ∑ ω : Ω, ∑ y : β,
          if (Y ω = y ∧ Z ω = z) ∧ g₂ (y, z) = b then P ω else 0 := by
      congr 1 with ω
      rw [Finset.sum_eq_single (Y ω)]
      · by_cases hz : Z ω = z
        · subst hz; simp [Prod.mk.injEq]
        · simp [Prod.mk.injEq, hz]
      · intro y _ hy; simp [Ne.symm hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hrewrite, Finset.sum_comm]
    congr 1 with y
    split_ifs with hg
    · congr 1 with ω; simp [Prod.mk.injEq, hg]
    · refine Finset.sum_eq_zero fun ω _ => by simp [hg]
  rw [h1, h2, h3, Finset.sum_mul, Finset.sum_mul]
  congr 1 with x
  rw [Finset.sum_mul, Finset.mul_sum]
  congr 1 with y
  by_cases ha : g₁ (x, z) = a <;> by_cases hb : g₂ (y, z) = b
  · simp only [ha, hb, and_self, ↓reduceIte, hci x y z]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

/-- Rectangle fiber criterion for conditional independence under uniform product law. -/
lemma CondIndep.of_rect {M₁ M₂ : ℕ} [DecidableEq γ]
    (Z : Fin M₁ × Fin M₂ → γ)
    (hrect : ∀ z : γ, ∃ (p₁ : Fin M₁ → Prop) (p₂ : Fin M₂ → Prop),
      ∀ m₁ m₂, Z (m₁, m₂) = z ↔ p₁ m₁ ∧ p₂ m₂) :
    CondIndep (fun _ : Fin M₁ × Fin M₂ => (1 : ℝ) / ((M₁ : ℝ) * (M₂ : ℝ)))
      Prod.fst Prod.snd Z := by
  classical
  set c : ℝ := 1 / ((M₁ : ℝ) * (M₂ : ℝ))
  intro m₁ m₂ z
  obtain ⟨p₁, p₂, hp⟩ := hrect z
  have h1 : law (fun _ => c) (fun ω : Fin M₁ × Fin M₂ => (ω.1, ω.2, Z ω)) (m₁, m₂, z) =
      if p₁ m₁ ∧ p₂ m₂ then c else 0 := by
    unfold law
    rw [Finset.sum_eq_single (m₁, m₂)]
    · simp [Prod.mk.injEq, hp]
    · intro ω _ hω
      split_ifs with h
      · exfalso
        exact hω (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
      · rfl
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : law (fun _ => c) (fun ω : Fin M₁ × Fin M₂ => (ω.1, Z ω)) (m₁, z) =
      (if p₁ m₁ then c else 0) * (∑ j : Fin M₂, if p₂ j then (1 : ℝ) else 0) := by
    unfold law
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m₁]
    · rw [Finset.mul_sum]
      congr 1 with j
      simp only [Prod.mk.injEq, true_and, hp]
      by_cases h1' : p₁ m₁ <;> by_cases h2' : p₂ j <;> simp [h1', h2']
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Prod.mk.injEq, hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h3 : law (fun _ => c) (fun ω : Fin M₁ × Fin M₂ => (ω.2, Z ω)) (m₂, z) =
      (if p₂ m₂ then c else 0) * (∑ i : Fin M₁, if p₁ i then (1 : ℝ) else 0) := by
    unfold law
    rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single m₂]
    · rw [Finset.mul_sum]
      congr 1 with i
      simp only [Prod.mk.injEq, true_and, hp]
      by_cases h1' : p₁ i <;> by_cases h2' : p₂ m₂ <;> simp [h1', h2']
    · intro j _ hj
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Prod.mk.injEq, hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h4 : law (fun _ => c) Z z =
      c * (∑ i : Fin M₁, if p₁ i then (1 : ℝ) else 0) *
        (∑ j : Fin M₂, if p₂ j then (1 : ℝ) else 0) := by
    unfold law
    rw [Fintype.sum_prod_type]
    have hmul : c * (∑ i : Fin M₁, if p₁ i then (1 : ℝ) else 0) *
        (∑ j : Fin M₂, if p₂ j then (1 : ℝ) else 0) =
        ∑ i : Fin M₁, ∑ j : Fin M₂,
          c * (if p₁ i then (1 : ℝ) else 0) * (if p₂ j then (1 : ℝ) else 0) := by
      rw [show c * (∑ i : Fin M₁, if p₁ i then (1 : ℝ) else 0) =
          ∑ i : Fin M₁, c * (if p₁ i then (1 : ℝ) else 0) from Finset.mul_sum _ _ _,
          Finset.sum_mul]
      congr 1 with i
      rw [Finset.mul_sum]
    rw [hmul]
    congr 1 with i
    congr 1 with j
    simp only [hp]
    by_cases h1' : p₁ i <;> by_cases h2' : p₂ j <;> simp [h1', h2']
  rw [h1, h2, h3, h4]
  by_cases h1' : p₁ m₁ <;> by_cases h2' : p₂ m₂
  · simp [h1', h2']; ring
  · simp [h1', h2']
  · simp [h1', h2']
  · simp [h1', h2']

/-- Chain rule for conditional entropy over a `Fin n`-indexed tuple. -/
lemma H_cond_chain_fin [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (P : Ω → ℝ) :
    ∀ (n : ℕ) (X : Ω → (Fin n → α)) (Z : Ω → γ),
      H_cond P X Z =
        ∑ t : Fin n,
          H_cond P (fun ω => X ω t)
            (fun ω => (Z ω, fun j : Fin t.1 => X ω ⟨j.1, lt_trans j.2 t.2⟩))
  | 0, X, Z => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hdet : X = fun ω => (fun _ : γ => (Fin.elim0 : Fin 0 → α)) (Z ω) := by
        funext ω j; exact j.elim0
      rw [hdet]
      exact H_cond_of_det P Z (fun _ => Fin.elim0)
  | n + 1, X, Z => by
      let Xinit : Ω → (Fin n → α) := fun ω => Fin.init (X ω)
      let Xlast : Ω → α := fun ω => X ω (Fin.last n)
      let eTuple : (Fin (n + 1) → α) ≃ (Fin n → α) × α :=
        { toFun := fun f => (Fin.init f, f (Fin.last n))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun f => Fin.snoc_init_self f
          right_inv := fun ⟨f, a⟩ => by
            dsimp only
            rw [Fin.init_snoc, Fin.snoc_last] }
      have hstep : H_cond P X Z = H_cond P (fun ω => (Xinit ω, Xlast ω)) Z := by
        unfold H_cond
        congr 1
        have he := H_comp_equiv P (fun ω => (X ω, Z ω)) (Equiv.prodCongr eTuple (Equiv.refl γ))
        exact he.symm
      rw [hstep, H_cond_chain_pair, H_cond_chain_fin P n Xinit Z, Fin.sum_univ_castSucc]
      congr 1
      exact (H_cond_comp_right_equiv P Xlast (fun ω => (Xinit ω, Z ω))
        (Equiv.prodComm (Fin n → α) γ)).symm

/-- Tower identity for conditional Boolean probability when `Z = π ∘ W`. -/
lemma condExp_tower_bool [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {P : Ω → ℝ} (hP : IsProbDist P)
    (X : Ω → Bool) (W : Ω → β) (Z : Ω → γ) (π : β → γ)
    (hπ : ∀ ω, Z ω = π (W ω))
    (A : Ω → ℝ) (hA : ∀ ω, law P W (W ω) ≠ 0 → A ω = condProbBool P X W (W ω))
    (z : γ) (hz : law P Z z ≠ 0) :
    condProbBool P X Z z = condExp P A Z z := by
  unfold condProbBool condExp
  simp only [hz, ↓reduceIte]
  congr 1
  have h1 : (∑ ω : Ω, if Z ω = z then P ω * A ω else 0) =
      ∑ w : β, if π w = z then ∑ ω : Ω, if W ω = w then P ω * A ω else 0 else 0 := by
    have hsplit : ∀ ω : Ω, (if Z ω = z then P ω * A ω else 0) =
        ∑ w : β, if π w = z then (if W ω = w then P ω * A ω else 0) else 0 := by
      intro ω
      rw [Finset.sum_eq_single (W ω)]
      · simp [hπ ω]
      · intro w _ hw; simp [Ne.symm hw]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    congr 1 with w
    split_ifs <;> simp
  have h2 : ∀ w : β,
      (∑ ω : Ω, if W ω = w then P ω * A ω else 0) =
        law P (fun ω => (X ω, W ω)) (true, w) := by
    intro w
    by_cases hw : law P W w = 0
    · have hleft : (∑ ω : Ω, if W ω = w then P ω * A ω else 0) = 0 := by
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with hWw
        · have hPw0 : P ω = 0 := by
            have hle : P ω ≤ law P W w := by
              unfold law
              have hterm : (if W ω = w then P ω else 0) = P ω := by simp [hWw]
              rw [← hterm]
              exact Finset.single_le_sum
                (f := fun ω' => if W ω' = w then P ω' else 0)
                (fun ω' _ => by split_ifs; exact hP.nonneg ω'; exact le_rfl)
                (Finset.mem_univ ω)
            exact le_antisymm (hw ▸ hle) (hP.nonneg ω)
          simp [hPw0]
        · rfl
      have hright : law P (fun ω => (X ω, W ω)) (true, w) = 0 := by
        have hle := law_pair_le_right hP X W true w
        have hnn := law_nonneg hP (fun ω => (X ω, W ω)) (true, w)
        exact le_antisymm (hw ▸ hle) hnn
      rw [hleft, hright]
    · have hinner : (∑ ω : Ω, if W ω = w then P ω * A ω else 0) =
          law P W w * condProbBool P X W w := by
        have hrew : ∀ ω : Ω,
            (if W ω = w then P ω * A ω else 0) =
              (if W ω = w then P ω else 0) * condProbBool P X W w := by
          intro ω
          split_ifs with hWw
          · rw [hA ω (hWw.symm ▸ hw), hWw]
          · ring
        simp_rw [hrew, ← Finset.sum_mul]
        rfl
      rw [hinner]
      unfold condProbBool
      simp only [hw, ↓reduceIte]
      field_simp [hw]
  rw [h1]
  simp_rw [h2]
  unfold law
  have h3 : (∑ w : β, if π w = z then ∑ ω : Ω, if (X ω, W ω) = (true, w) then P ω else 0 else 0) =
      ∑ ω : Ω, ∑ w : β, if π w = z then (if (X ω, W ω) = (true, w) then P ω else 0) else 0 := by
    have hpush : ∀ w : β,
        (if π w = z then ∑ ω : Ω, if (X ω, W ω) = (true, w) then P ω else 0 else 0) =
          ∑ ω : Ω, if π w = z then (if (X ω, W ω) = (true, w) then P ω else 0) else 0 := by
      intro w; split_ifs <;> simp
    simp_rw [hpush]
    rw [Finset.sum_comm]
  rw [h3]
  congr 1 with ω
  rw [Finset.sum_eq_single (W ω)]
  · by_cases hπw : π (W ω) = z
    · simp [hπ ω, hπw, Prod.mk.injEq]
    · simp [hπ ω, hπw, Prod.mk.injEq]
  · intro w _ hw
    by_cases hπw : π w = z
    · simp [hπw, Prod.mk.injEq, Ne.symm hw]
    · simp [hπw]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Fano's inequality using the joint error indicator (holds for all `pe ∈ [0, 1]`). -/
lemma fano_joint [Fintype γ] [DecidableEq γ]
    {m₁ m₂ : ℕ} (hm₁ : 0 < m₁)
    {P : Ω → ℝ} (hP : IsProbDist P)
    (M₁ : Ω → Fin m₁) (M₂ : Ω → Fin m₂) (Y : Ω → γ)
    (d₁ : Fin m₁ → γ → Fin m₂) (d₂ : Fin m₂ → γ → Fin m₁) :
    let pe := ∑ ω, if M₁ ω ≠ d₂ (M₂ ω) (Y ω) ∨ M₂ ω ≠ d₁ (M₁ ω) (Y ω) then P ω else 0
    H_cond P M₁ (fun ω => (M₂ ω, Y ω)) ≤ h pe + pe * log2 m₁ := by
  intro pe
  let E : Ω → Bool := fun ω => decide (M₁ ω ≠ d₂ (M₂ ω) (Y ω) ∨ M₂ ω ≠ d₁ (M₁ ω) (Y ω))
  have hE_law : law P E true = pe := by
    unfold law E
    congr 1 with ω
    simp
  -- E is a deterministic function of (M₁, (M₂, Y))
  let gE : Fin m₁ × (Fin m₂ × γ) → Bool :=
    fun p => decide (p.1 ≠ d₂ p.2.1 p.2.2 ∨ p.2.1 ≠ d₁ p.1 p.2.2)
  have hME : H_cond P M₁ (fun ω => (M₂ ω, Y ω)) =
      H_cond P (fun ω => (M₁ ω, E ω)) (fun ω => (M₂ ω, Y ω)) := by
    exact (H_cond_pair_of_det P M₁ (fun ω => (M₂ ω, Y ω)) gE).symm
  have hchain : H_cond P (fun ω => (M₁ ω, E ω)) (fun ω => (M₂ ω, Y ω)) =
      H_cond P E (fun ω => (M₂ ω, Y ω)) +
        H_cond P M₁ (fun ω => (E ω, (M₂ ω, Y ω))) := by
    have hsw : H_cond P (fun ω => (M₁ ω, E ω)) (fun ω => (M₂ ω, Y ω)) =
        H_cond P (fun ω => (E ω, M₁ ω)) (fun ω => (M₂ ω, Y ω)) := by
      unfold H_cond
      congr 1
      have he := H_comp_equiv P (fun ω => ((M₁ ω, E ω), (M₂ ω, Y ω)))
        (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _))
      exact he.symm
    rw [hsw, H_cond_chain_pair]
  have hE_le : H_cond P E (fun ω => (M₂ ω, Y ω)) ≤ h pe := by
    calc H_cond P E (fun ω => (M₂ ω, Y ω))
      _ ≤ H P E := H_cond_le_H hP E _
      _ = h (law P E true) := H_bool hP E
      _ = h pe := by rw [hE_law]
  have hM1_le : H_cond P M₁ (fun ω => (E ω, (M₂ ω, Y ω))) ≤ pe * log2 m₁ := by
    rw [H_cond_eq_sum_fiber hP, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse_zero :
        (∑ o : Fin m₂ × γ,
          law P (fun ω => (E ω, (M₂ ω, Y ω))) (false, o) *
            ∑ x : Fin m₁,
              negMulLog2 (law P (fun ω => (M₁ ω, (E ω, (M₂ ω, Y ω)))) (x, (false, o)) /
                law P (fun ω => (E ω, (M₂ ω, Y ω))) (false, o))) = 0 := by
      refine Finset.sum_eq_zero fun o _ => ?_
      by_cases ho : law P (fun ω => (E ω, (M₂ ω, Y ω))) (false, o) = 0
      · simp [ho]
      · have hinner : (∑ x : Fin m₁,
            negMulLog2 (law P (fun ω => (M₁ ω, (E ω, (M₂ ω, Y ω)))) (x, (false, o)) /
              law P (fun ω => (E ω, (M₂ ω, Y ω))) (false, o))) = 0 := by
          have hother : ∀ x : Fin m₁, x ≠ d₂ o.1 o.2 →
              law P (fun ω => (M₁ ω, (E ω, (M₂ ω, Y ω)))) (x, (false, o)) = 0 := by
            intro x hx
            unfold law
            refine Finset.sum_eq_zero fun ω _ => ?_
            split_ifs with h
            · exfalso
              have hM1x : M₁ ω = x := (Prod.mk.inj h).1
              have hEf : E ω = false := (Prod.mk.inj (Prod.mk.inj h).2).1
              have ho2 : (M₂ ω, Y ω) = o := (Prod.mk.inj (Prod.mk.inj h).2).2
              have hnot : ¬ (M₁ ω ≠ d₂ (M₂ ω) (Y ω) ∨ M₂ ω ≠ d₁ (M₁ ω) (Y ω)) := by
                simpa [E] using hEf
              push Not at hnot
              rw [Prod.mk.inj ho2 |>.1, Prod.mk.inj ho2 |>.2] at hnot
              exact hx (hM1x ▸ hnot.1)
            · rfl
          rw [Finset.sum_eq_single (d₂ o.1 o.2)]
          · have hsum_all := law_pair_sum_left P M₁ (fun ω => (E ω, (M₂ ω, Y ω))) (false, o)
            rw [Finset.sum_eq_single (d₂ o.1 o.2)] at hsum_all
            · rw [hsum_all, div_self ho, negMulLog2_one]
            · intro x _ hx; exact hother x hx
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx; rw [hother x hx, zero_div, negMulLog2_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hinner, mul_zero]
    rw [hfalse_zero, add_zero]
    calc
      (∑ o : Fin m₂ × γ,
        law P (fun ω => (E ω, (M₂ ω, Y ω))) (true, o) *
          ∑ x : Fin m₁,
            negMulLog2 (law P (fun ω => (M₁ ω, (E ω, (M₂ ω, Y ω)))) (x, (true, o)) /
              law P (fun ω => (E ω, (M₂ ω, Y ω))) (true, o)))
        ≤ ∑ o : Fin m₂ × γ,
            law P (fun ω => (E ω, (M₂ ω, Y ω))) (true, o) * log2 m₁ := by
          refine Finset.sum_le_sum fun o _ => ?_
          by_cases ho : law P (fun ω => (E ω, (M₂ ω, Y ω))) (true, o) = 0
          · simp [ho]
          · have ho_pos : 0 < law P (fun ω => (E ω, (M₂ ω, Y ω))) (true, o) :=
              lt_of_le_of_ne (law_nonneg hP _ _) (Ne.symm ho)
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt ho_pos)
            have hle := entropy_dist_le_log2_card
              (fun x : Fin m₁ =>
                law P (fun ω => (M₁ ω, (E ω, (M₂ ω, Y ω)))) (x, (true, o)) /
                  law P (fun ω => (E ω, (M₂ ω, Y ω))) (true, o))
              (fun x => div_nonneg (law_nonneg hP _ _) (le_of_lt ho_pos))
              (by rw [← Finset.sum_div, law_pair_sum_left, div_self ho])
              (by simpa using hm₁)
            simpa [Fintype.card_fin] using hle
      _ = pe * log2 m₁ := by
          rw [← Finset.sum_mul, law_pair_sum_right, hE_law]
  linarith

/-- Conditional Jensen inequality for `B * h(E[A | Z]) ≤ B * h(E[A | B])`
    when `B = φ ∘ Z` with `A, B ∈ [0, 1]`. -/
lemma cond_jensen_bh [Fintype β] [DecidableEq β]
    {P : Ω → ℝ} (hP : IsProbDist P)
    (A : Ω → ℝ) (hA : ∀ ω, A ω ∈ Set.Icc (0 : ℝ) 1)
    (Z : Ω → β) (φ : β → ℝ) (hφ : ∀ z, φ z ∈ Set.Icc (0 : ℝ) 1) :
    let B : Ω → ℝ := fun ω => φ (Z ω)
    ∑ ω : Ω, P ω * B ω * h (condExp P A Z (Z ω)) ≤
      ∑ ω : Ω, P ω * B ω * h (condExp P A B (B ω)) := by
  classical
  intro B
  let imgB : Finset ℝ := Finset.univ.image B
  -- Rewrite LHS grouped by b ∈ imgB
  have hLHS : (∑ ω : Ω, P ω * B ω * h (condExp P A Z (Z ω))) =
      ∑ b ∈ imgB, b * ∑ z : β,
        if φ z = b then law P Z z * h (condExp P A Z z) else 0 := by
    have h1 : (∑ ω : Ω, P ω * B ω * h (condExp P A Z (Z ω))) =
        ∑ z : β, law P Z z * (φ z * h (condExp P A Z z)) := by
      simpa [B, mul_assoc] using (sum_law_mul P Z (fun z => φ z * h (condExp P A Z z))).symm
    rw [h1]
    have hfib : (∑ z : β, law P Z z * (φ z * h (condExp P A Z z))) =
        ∑ b ∈ imgB, ∑ z : β,
          if φ z = b then law P Z z * (φ z * h (condExp P A Z z)) else 0 := by
      rw [Finset.sum_comm]
      congr 1 with z
      by_cases hz : law P Z z = 0
      · simp [hz]
      · -- There must exist ω with Z ω = z, so φ z ∈ imgB
        have hex : ∃ ω : Ω, Z ω = z := by
          by_contra hno
          push Not at hno
          apply hz
          unfold law
          exact Finset.sum_eq_zero fun ω _ => by simp [hno ω]
        obtain ⟨ω₀, hω₀⟩ := hex
        have hmem : φ z ∈ imgB := Finset.mem_image.mpr ⟨ω₀, Finset.mem_univ _, by simp [B, hω₀]⟩
        rw [Finset.sum_eq_single (φ z)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hm; exact absurd hmem hm
    rw [hfib]
    congr 1 with b
    rw [Finset.mul_sum]
    congr 1 with z
    split_ifs with hφz
    · rw [hφz]; ring
    · ring
  -- Rewrite RHS grouped by b ∈ imgB
  have hRHS : (∑ ω : Ω, P ω * B ω * h (condExp P A B (B ω))) =
      ∑ b ∈ imgB, b * (law P B b * h (condExp P A B b)) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := imgB) (g := B)
      (f := fun ω => P ω * B ω * h (condExp P A B (B ω)))
      (fun ω _ => Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩)
    rw [← hfib]
    congr 1 with b
    have hrew : ∀ ω ∈ Finset.univ.filter (fun ω => B ω = b),
        P ω * B ω * h (condExp P A B (B ω)) =
          P ω * (b * h (condExp P A B b)) := by
      intro ω hω
      have hBω : B ω = b := (Finset.mem_filter.mp hω).2
      rw [hBω]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
    have hlawB : (∑ ω ∈ Finset.univ.filter (fun ω => B ω = b), P ω) = law P B b := by
      unfold law
      rw [Finset.sum_filter]
    rw [hlawB]; ring
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun b hb => ?_
  obtain ⟨ωb, _, hωb⟩ := Finset.mem_image.mp hb
  have hb0 : 0 ≤ b := hωb ▸ (hφ (Z ωb)).1
  refine mul_le_mul_of_nonneg_left ?_ hb0
  by_cases hpb : law P B b = 0
  · have hzero : (∑ z : β, if φ z = b then law P Z z * h (condExp P A Z z) else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      split_ifs with hφz
      · have hle : law P Z z ≤ law P B b := by
          unfold law
          refine Finset.sum_le_sum fun ω _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 (by simp [B, h1, hφz])
          · exact hP.nonneg ω
          · exact le_rfl
        have hz0 : law P Z z = 0 := le_antisymm (hpb ▸ hle) (law_nonneg hP Z z)
        simp [hz0]
      · rfl
    rw [hzero, hpb, zero_mul]
  · have hpb_pos : 0 < law P B b := lt_of_le_of_ne (law_nonneg hP B b) (Ne.symm hpb)
    -- Apply ConcaveOn.le_map_sum on the set of z with φ z = b
    let s : Finset β := Finset.univ.filter (fun z => φ z = b)
    let w : β → ℝ := fun z => law P Z z / law P B b
    have hw_nn : ∀ z ∈ s, 0 ≤ w z := fun z _ =>
      div_nonneg (law_nonneg hP Z z) (le_of_lt hpb_pos)
    have hsum_Z : ∑ z ∈ s, law P Z z = law P B b := by
      unfold law
      rw [Finset.sum_comm]
      congr 1 with ω
      by_cases hBω : B ω = b
      · have hmem : Z ω ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBω⟩
        rw [Finset.sum_eq_single (Z ω)]
        · simp [hBω]
        · intro z _ hz; simp [Ne.symm hz]
        · intro hm; exact absurd hmem hm
      · simp only [hBω, ↓reduceIte]
        refine Finset.sum_eq_zero fun z hz => ?_
        have hφz : φ z = b := (Finset.mem_filter.mp hz).2
        split_ifs with hZω
        · exfalso; exact hBω (by simp [B, hZω, hφz])
        · rfl
    have hw_sum : ∑ z ∈ s, w z = 1 := by
      simp only [w, ← Finset.sum_div, hsum_Z, div_self hpb]
    have hce_mem : ∀ z ∈ s, condExp P A Z z ∈ Set.Icc (0 : ℝ) 1 := by
      intro z _
      unfold condExp
      split_ifs with hz
      · exact ⟨le_rfl, zero_le_one⟩
      · have hz_pos : 0 < law P Z z := lt_of_le_of_ne (law_nonneg hP Z z) (Ne.symm hz)
        constructor
        · refine div_nonneg ?_ (le_of_lt hz_pos)
          refine Finset.sum_nonneg fun ω _ => ?_
          split_ifs
          · exact mul_nonneg (hP.nonneg ω) (hA ω).1
          · exact le_rfl
        · rw [div_le_one hz_pos]
          unfold law
          refine Finset.sum_le_sum fun ω _ => ?_
          split_ifs
          · exact mul_le_of_le_one_right (hP.nonneg ω) (hA ω).2
          · exact le_rfl
    have hjensen := concaveOn_h.le_map_sum hw_nn hw_sum hce_mem
    have havg : (∑ z ∈ s, w z • condExp P A Z z) = condExp P A B b := by
      have hterm : ∀ z ∈ s,
          w z • condExp P A Z z =
            (∑ ω : Ω, if Z ω = z then P ω * A ω else 0) / law P B b := by
        intro z _
        simp only [smul_eq_mul, w, condExp]
        by_cases hz : law P Z z = 0
        · simp only [hz, zero_div, ↓reduceIte, mul_zero]
          have hnum0 : (∑ ω : Ω, if Z ω = z then P ω * A ω else 0) = 0 := by
            refine Finset.sum_eq_zero fun ω _ => ?_
            split_ifs with hZω
            · have hPw0 : P ω = 0 := by
                have hle : P ω ≤ law P Z z := by
                  unfold law
                  have ht : (if Z ω = z then P ω else 0) = P ω := by simp [hZω]
                  rw [← ht]
                  exact Finset.single_le_sum
                    (f := fun ω' => if Z ω' = z then P ω' else 0)
                    (fun ω' _ => by split_ifs; exact hP.nonneg ω'; exact le_rfl)
                    (Finset.mem_univ ω)
                exact le_antisymm (hz ▸ hle) (hP.nonneg ω)
              simp [hPw0]
            · rfl
          rw [hnum0, zero_div]
        · simp only [hz, ↓reduceIte]
          field_simp [hz, hpb]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      unfold condExp
      simp only [hpb, ↓reduceIte]
      congr 1
      rw [Finset.sum_comm]
      congr 1 with ω
      by_cases hBω : B ω = b
      · have hmem : Z ω ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBω⟩
        rw [Finset.sum_eq_single (Z ω)]
        · simp [hBω]
        · intro z _ hz; simp [Ne.symm hz]
        · intro hm; exact absurd hmem hm
      · simp only [hBω, ↓reduceIte]
        refine Finset.sum_eq_zero fun z hz => ?_
        have hφz : φ z = b := (Finset.mem_filter.mp hz).2
        split_ifs with hZω
        · exfalso; exact hBω (by simp [B, hZω, hφz])
        · rfl
    rw [havg] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen (le_of_lt hpb_pos)
    have hrew : law P B b * ∑ z ∈ s, w z • h (condExp P A Z z) =
        ∑ z : β, if φ z = b then law P Z z * h (condExp P A Z z) else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [smul_eq_mul, w]
      field_simp [hpb]
    linarith

end InfoLemmas

/-!
================================================================================
SECTION 3: Exact Problem Definitions (specs/202.md)
  - Blackwell's Binary Multiplying Channel deterministic adaptive two-way codes
  - Symmetric capacity C_sym
  - Zhang-Berger-Schalkwijk (1986) exact supremum R_ZBS_star
================================================================================
-/

/-- Deterministic adaptive blocklength-`n` two-way code for Blackwell's binary
    multiplying channel (`Y_t = X_{1,t} ∧ X_{2,t}`). -/
structure BMCCode (n : ℕ) where
  M₁ : ℕ
  M₂ : ℕ
  hM₁ : 0 < M₁
  hM₂ : 0 < M₂
  f₁ : ∀ t : Fin n, Fin M₁ → (Fin t.1 → Bool) → Bool
  f₂ : ∀ t : Fin n, Fin M₂ → (Fin t.1 → Bool) → Bool
  d₁ : Fin M₁ → (Fin n → Bool) → Fin M₂
  d₂ : Fin M₂ → (Fin n → Bool) → Fin M₁

/-- Causal output prefix `Y^k = (Y_1, ..., Y_k)` generated by messages `(m₁, m₂)`. -/
def yPrefix {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) :
    ∀ k : ℕ, k ≤ n → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := yPrefix c m₁ m₂ k (Nat.le_of_succ_le hk)
    let x1 := c.f₁ ⟨k, hk⟩ m₁ prev
    let x2 := c.f₂ ⟨k, hk⟩ m₂ prev
    Fin.snoc prev (x1 && x2)

def x1At {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) (t : Fin n) : Bool :=
  c.f₁ t m₁ (yPrefix c m₁ m₂ t.1 (Nat.le_of_lt t.2))

def x2At {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) (t : Fin n) : Bool :=
  c.f₂ t m₂ (yPrefix c m₁ m₂ t.1 (Nat.le_of_lt t.2))

def yAt {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) (t : Fin n) : Bool :=
  x1At c m₁ m₂ t && x2At c m₁ m₂ t

def yFull {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) : Fin n → Bool :=
  yPrefix c m₁ m₂ n le_rfl

def x1Full {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) : Fin n → Bool :=
  fun t => x1At c m₁ m₂ t

def x2Full {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) : Fin n → Bool :=
  fun t => x2At c m₁ m₂ t

def x1Prefix {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) (k : ℕ) (hk : k ≤ n) :
    Fin k → Bool :=
  fun j => x1At c m₁ m₂ ⟨j.1, lt_of_lt_of_le j.2 hk⟩

def x2Prefix {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) (k : ℕ) (hk : k ≤ n) :
    Fin k → Bool :=
  fun j => x2At c m₁ m₂ ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- Uniform independent message distribution on `Fin M₁ × Fin M₂`. -/
noncomputable def codeDist {n : ℕ} (c : BMCCode n) : Fin c.M₁ × Fin c.M₂ → ℝ :=
  fun _ => 1 / ((c.M₁ : ℝ) * (c.M₂ : ℝ))

lemma codeDist_isProbDist {n : ℕ} (c : BMCCode n) : IsProbDist (codeDist c) := by
  have h1 : (0 : ℝ) < c.M₁ := Nat.cast_pos.mpr c.hM₁
  have h2 : (0 : ℝ) < c.M₂ := Nat.cast_pos.mpr c.hM₂
  refine ⟨fun _ => by unfold codeDist; positivity, ?_⟩
  unfold codeDist
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
  field_simp [ne_of_gt h1, ne_of_gt h2]

/-- Joint block error probability `P_e^{(n)} = Pr(M̂₁ ≠ M₁ ∨ M̂₂ ≠ M₂)`. -/
noncomputable def errorProb {n : ℕ} (c : BMCCode n) : ℝ :=
  ∑ ω : Fin c.M₁ × Fin c.M₂,
    if ω.1 ≠ c.d₂ ω.2 (yFull c ω.1 ω.2) ∨ ω.2 ≠ c.d₁ ω.1 (yFull c ω.1 ω.2)
    then codeDist c ω else 0

lemma errorProb_nonneg {n : ℕ} (c : BMCCode n) : 0 ≤ errorProb c := by
  unfold errorProb
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact (codeDist_isProbDist c).nonneg ω
  · exact le_rfl

lemma errorProb_le_one {n : ℕ} (c : BMCCode n) : errorProb c ≤ 1 := by
  unfold errorProb
  calc
    (∑ ω : Fin c.M₁ × Fin c.M₂,
      if ω.1 ≠ c.d₂ ω.2 (yFull c ω.1 ω.2) ∨ ω.2 ≠ c.d₁ ω.1 (yFull c ω.1 ω.2)
      then codeDist c ω else 0)
      ≤ ∑ ω : Fin c.M₁ × Fin c.M₂, codeDist c ω := by
        refine Finset.sum_le_sum fun ω _ => ?_
        split_ifs
        · exact le_rfl
        · exact (codeDist_isProbDist c).nonneg ω
    _ = 1 := (codeDist_isProbDist c).sum_eq_one

noncomputable def rate1 (n : ℕ) (c : BMCCode n) : ℝ := log2 c.M₁ / n
noncomputable def rate2 (n : ℕ) (c : BMCCode n) : ℝ := log2 c.M₂ / n

/-- Equal-direction symmetric rate `R_n = min(log₂ M₁ / n, log₂ M₂ / n)` in bits per channel use. -/
noncomputable def symRate (n : ℕ) (c : BMCCode n) : ℝ := min (rate1 n c) (rate2 n c)

/-- A symmetric rate `R ≥ 0` is achievable if there exist deterministic adaptive
    blocklength-`n` codes with rate approaching at least `R` and vanishing error probability. -/
def AchievableSymRate (R : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ codes : ∀ n : ℕ, 0 < n → BMCCode n,
    ∀ ε > 0, ∃ N : ℕ, ∀ n (hn : 0 < n), N ≤ n →
      R - ε ≤ symRate n (codes n hn) ∧ errorProb (codes n hn) ≤ ε

lemma achievableSymRate_zero : AchievableSymRate 0 := by
  refine ⟨le_rfl, ?_⟩
  let triv (n : ℕ) : BMCCode n :=
    { M₁ := 1, M₂ := 1, hM₁ := Nat.one_pos, hM₂ := Nat.one_pos,
      f₁ := fun _ _ _ => false, f₂ := fun _ _ _ => false,
      d₁ := fun _ _ => ⟨0, Nat.one_pos⟩, d₂ := fun _ _ => ⟨0, Nat.one_pos⟩ }
  refine ⟨fun n _ => triv n, fun ε hε => ⟨1, fun n _ _ => ?_⟩⟩
  constructor
  · simp only [symRate, rate1, rate2, triv, Nat.cast_one, log2_one, zero_div, min_self]
    linarith
  · have herr : errorProb (triv n) = 0 := by
      unfold errorProb
      refine Finset.sum_eq_zero fun ω _ => ?_
      have h1 : ω.1 = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
      have h2 : ω.2 = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
      simp [triv, h1, h2]
    linarith

/-- Operational symmetric capacity `C_sym` of Blackwell's binary multiplying channel (in bits). -/
noncomputable def C_sym : ℝ := sSup { R : ℝ | AchievableSymRate R }

/-- Finite-alphabet auxiliary configuration for the Zhang-Berger-Schalkwijk (1986) bound
    as specified in `specs/202.md`. -/
structure ZBSConfig where
  k : ℕ
  hk : 0 < k
  p : Fin k → ℝ
  hp_nonneg : ∀ u, 0 ≤ p u
  hp_sum : ∑ u, p u = 1
  a : Fin k → ℝ
  ha : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1
  b : Fin k → ℝ
  hb : ∀ u, b u ∈ Set.Icc (0 : ℝ) 1

def bernProb (q : ℝ) (x : Bool) : ℝ := if x then q else 1 - q

/-- `Pr(B = 0 | X₁ = 0, X₂ = 0, U = u) = a(1-b)/(a(1-b)+b(1-a))` (with `0` for `0/0`). -/
noncomputable def zbsP0 (a b : ℝ) : ℝ :=
  if a * (1 - b) + b * (1 - a) = 0 then 0
  else (a * (1 - b)) / (a * (1 - b) + b * (1 - a))

lemma zbsP0_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    zbsP0 a b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold zbsP0
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hab : 0 ≤ a * (1 - b) := mul_nonneg ha.1 (by linarith [hb.2])
    have hba : 0 ≤ b * (1 - a) := mul_nonneg hb.1 (by linarith [ha.2])
    have hpos : 0 < a * (1 - b) + b * (1 - a) := lt_of_le_of_ne (add_nonneg hab hba) (Ne.symm h0)
    exact ⟨div_nonneg hab (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩

/-- Conditional law `Pr(B = bv | X₁ = x1, X₂ = x2, U = u)` verbatim from `specs/202.md`:
    on `00` set `B=0` with prob `zbsP0 a b` (else `B=1`); on `01, 10, 11` set `B` to `1, 0, 0`. -/
noncomputable def zbsBProb (a b : ℝ) : Bool → Bool → Bool → ℝ
  | false, false, false => zbsP0 a b
  | false, false, true  => 1 - zbsP0 a b
  | false, true,  true  => 1
  | true,  false, false => 1
  | true,  true,  false => 1
  | _,     _,     _     => 0

lemma zbsBProb_nonneg {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (x1 x2 bv : Bool) : 0 ≤ zbsBProb a b x1 x2 bv := by
  have hp0 := zbsP0_mem_Icc ha hb
  cases x1 <;> cases x2 <;> cases bv <;> simp [zbsBProb] <;> linarith [hp0.1, hp0.2]

lemma zbsBProb_sum (a b : ℝ) (x1 x2 : Bool) :
    ∑ bv : Bool, zbsBProb a b x1 x2 bv = 1 := by
  rw [Fintype.sum_bool]
  cases x1 <;> cases x2 <;> simp [zbsBProb]

/-- Joint probability distribution of `(U, X₁, X₂, Y, B)` for a `ZBSConfig`. -/
abbrev ZBSState (k : ℕ) := Fin k × Bool × Bool × Bool × Bool

noncomputable def zbsJoint (c : ZBSConfig) : ZBSState c.k → ℝ
  | (u, x1, x2, y, bv) =>
    if y = (x1 && x2) then
      c.p u * bernProb (c.a u) x1 * bernProb (c.b u) x2 * zbsBProb (c.a u) (c.b u) x1 x2 bv
    else 0

lemma zbsJoint_isProbDist (c : ZBSConfig) : IsProbDist (zbsJoint c) := by
  constructor
  · rintro ⟨u, x1, x2, y, bv⟩
    dsimp only [zbsJoint]
    split_ifs
    · have ha := c.ha u
      have hb := c.hb u
      have hba : 0 ≤ bernProb (c.a u) x1 := by cases x1 <;> simp [bernProb] <;> linarith [ha.1, ha.2]
      have hbb : 0 ≤ bernProb (c.b u) x2 := by cases x2 <;> simp [bernProb] <;> linarith [hb.1, hb.2]
      exact mul_nonneg (mul_nonneg (mul_nonneg (c.hp_nonneg u) hba) hbb)
        (zbsBProb_nonneg ha hb x1 x2 bv)
    · exact le_rfl
  · simp only [Fintype.sum_prod_type]
    have hinner : ∀ (u : Fin c.k) (x1 x2 : Bool),
        ∑ y : Bool, ∑ bv : Bool, zbsJoint c (u, x1, x2, y, bv) =
          c.p u * bernProb (c.a u) x1 * bernProb (c.b u) x2 := by
      intro u x1 x2
      rw [Finset.sum_eq_single (x1 && x2)]
      · simp only [zbsJoint, ↓reduceIte, ← Finset.mul_sum, zbsBProb_sum, mul_one]
      · intro y _ hy
        refine Finset.sum_eq_zero fun bv _ => by simp [zbsJoint, hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner]
    have h2 : ∀ u : Fin c.k,
        (∑ x1 : Bool, ∑ x2 : Bool, c.p u * bernProb (c.a u) x1 * bernProb (c.b u) x2) = c.p u := by
      intro u
      simp only [Fintype.sum_bool, bernProb, Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [h2]
    exact c.hp_sum

/-- ZBS objective `min { I(X₁; Y,B | X₂,U), I(X₂; Y,B | X₁,U), I(X₁; Y | X₂), I(X₂; Y | X₁) }`. -/
noncomputable def zbsObj (c : ZBSConfig) : ℝ :=
  min (min (I_cond (zbsJoint c) (fun s => s.2.1) (fun s => (s.2.2.2.1, s.2.2.2.2)) (fun s => (s.2.2.1, s.1)))
           (I_cond (zbsJoint c) (fun s => s.2.2.1) (fun s => (s.2.2.2.1, s.2.2.2.2)) (fun s => (s.2.1, s.1))))
      (min (I_cond (zbsJoint c) (fun s => s.2.1) (fun s => s.2.2.2.1) (fun s => s.2.2.1))
           (I_cond (zbsJoint c) (fun s => s.2.2.1) (fun s => s.2.2.2.1) (fun s => s.2.1)))

lemma zbsObj_le_one (c : ZBSConfig) : zbsObj c ≤ 1 := by
  have hP := zbsJoint_isProbDist c
  unfold zbsObj
  refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
  unfold I_cond
  have h1 : H_cond (zbsJoint c) (fun s => s.2.1) (fun s => s.2.2.1) ≤ log2 (Fintype.card Bool) :=
    H_cond_le_log2_card hP _ _ (by decide)
  have h2 : 0 ≤ H_cond (zbsJoint c) (fun s => s.2.1) (fun s => (s.2.2.2.1, s.2.2.1)) :=
    H_cond_nonneg hP _ _
  have hcard : log2 (Fintype.card Bool) = 1 := by simp [Fintype.card_bool, log2_two]
  linarith

lemma bddAbove_range_zbsObj : BddAbove (Set.range zbsObj) :=
  ⟨1, fun _ ⟨c, hc⟩ => hc ▸ zbsObj_le_one c⟩

/-- Exact Zhang-Berger-Schalkwijk (1986) supremum `R_ZBS^*` in bits. -/
noncomputable def R_ZBS_star : ℝ := sSup (Set.range zbsObj)

/-!
================================================================================
SECTION 4: Theorem 2 — Genie-Free Symmetric-Pair Outer Bound & Lagrange Duality
================================================================================
-/

/-- Finite-support symmetric random pair `(A, B)` on `[0, 1]²` with `(A, B) =_d (B, A)`. -/
structure SymPair where
  m : ℕ
  hm : 0 < m
  p : Fin m → ℝ
  hp_nonneg : ∀ i, 0 ≤ p i
  hp_sum : ∑ i, p i = 1
  a : Fin m → ℝ
  b : Fin m → ℝ
  ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1
  hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1
  sym : ∀ x y : ℝ,
    (∑ i : Fin m, if a i = x ∧ b i = y then p i else 0) =
      (∑ i : Fin m, if b i = x ∧ a i = y then p i else 0)

lemma SymPair.isProbDist (sp : SymPair) : IsProbDist sp.p := ⟨sp.hp_nonneg, sp.hp_sum⟩

noncomputable def symPairObj (sp : SymPair) : ℝ :=
  letI := Classical.decEq ℝ
  min (∑ i : Fin sp.m, sp.p i * h (sp.b i))
      (∑ i : Fin sp.m, sp.p i * sp.b i * h (condExp sp.p sp.a sp.b (sp.b i)))

lemma symPairObj_le_one (sp : SymPair) : symPairObj sp ≤ 1 := by
  unfold symPairObj
  refine le_trans (min_le_left _ _) ?_
  calc
    ∑ i : Fin sp.m, sp.p i * h (sp.b i)
      ≤ ∑ i : Fin sp.m, sp.p i * 1 := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (h_le_one (sp.hb i).1 (sp.hb i).2) (sp.hp_nonneg i)
    _ = 1 := by simp [sp.hp_sum]

lemma bddAbove_range_symPairObj : BddAbove (Set.range symPairObj) :=
  ⟨1, fun _ ⟨sp, hsp⟩ => hsp ▸ symPairObj_le_one sp⟩

noncomputable def R_sym_pair_star : ℝ := sSup (Set.range symPairObj)

/-! ### Code dynamics, swapping symmetry, and Lemmas 4.1–4.3 -/

lemma yPrefix_cast {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) :
    ∀ (k : ℕ) (hk : k ≤ n) (j : Fin k),
      yPrefix c m₁ m₂ k hk j = yAt c m₁ m₂ ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  | 0, _, j => j.elim0
  | k + 1, hk, j => by
    refine Fin.lastCases ?_ ?_ j
    · simp only [yPrefix, Fin.snoc_last, yAt, x1At, x2At, Fin.val_last]
    · intro i
      simp only [yPrefix, Fin.snoc_castSucc]
      exact yPrefix_cast c m₁ m₂ k (Nat.le_of_succ_le hk) i

lemma yPrefix_eq_restrict {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂)
    (k : ℕ) (hk : k ≤ n) :
    yPrefix c m₁ m₂ k hk = fun j : Fin k => yFull c m₁ m₂ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
  funext j
  rw [yPrefix_cast c m₁ m₂ k hk j]
  unfold yFull
  rw [yPrefix_cast c m₁ m₂ n le_rfl ⟨j.1, lt_of_lt_of_le j.2 hk⟩]

lemma yPrefix_restrict {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    yPrefix c m₁ m₂ j (le_trans hjk hk) =
      fun i : Fin j => yPrefix c m₁ m₂ k hk ⟨i.1, lt_of_lt_of_le i.2 hjk⟩ := by
  funext i
  rw [yPrefix_cast c m₁ m₂ j (le_trans hjk hk) i,
      yPrefix_cast c m₁ m₂ k hk ⟨i.1, lt_of_lt_of_le i.2 hjk⟩]

/-- Swap Terminal 1 and Terminal 2 of a `BMCCode`. -/
def BMCCode.swap {n : ℕ} (c : BMCCode n) : BMCCode n where
  M₁ := c.M₂
  M₂ := c.M₁
  hM₁ := c.hM₂
  hM₂ := c.hM₁
  f₁ := c.f₂
  f₂ := c.f₁
  d₁ := c.d₂
  d₂ := c.d₁

lemma yPrefix_swap {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) :
    ∀ (k : ℕ) (hk : k ≤ n), yPrefix c.swap m₂ m₁ k hk = yPrefix c m₁ m₂ k hk
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only [yPrefix]
    rw [yPrefix_swap c m₁ m₂ k (Nat.le_of_succ_le hk)]
    simp only [BMCCode.swap, Bool.and_comm]

lemma yFull_swap {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) :
    yFull c.swap m₂ m₁ = yFull c m₁ m₂ :=
  yPrefix_swap c m₁ m₂ n le_rfl

lemma x1At_swap {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) (t : Fin n) :
    x1At c.swap m₂ m₁ t = x2At c m₁ m₂ t := by
  dsimp only [x1At, x2At]
  rw [yPrefix_swap c m₁ m₂ t.1 (Nat.le_of_lt t.2)]
  rfl

lemma x2At_swap {n : ℕ} (c : BMCCode n) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂) (t : Fin n) :
    x2At c.swap m₂ m₁ t = x1At c m₁ m₂ t := by
  dsimp only [x1At, x2At]
  rw [yPrefix_swap c m₁ m₂ t.1 (Nat.le_of_lt t.2)]
  rfl

/-- Past history variables at step `t`: `Z₁,t = (X₂^{t-1}, Y^{t-1})`, `Z₂,t = (X₁^{t-1}, Y^{t-1})`,
    and `W_t = (X₁^{t-1}, X₂^{t-1})`. -/
def Z1 {n : ℕ} (c : BMCCode n) (t : Fin n) (ω : Fin c.M₁ × Fin c.M₂) :
    (Fin t.1 → Bool) × (Fin t.1 → Bool) :=
  (x2Prefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2), yPrefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2))

def Z2 {n : ℕ} (c : BMCCode n) (t : Fin n) (ω : Fin c.M₁ × Fin c.M₂) :
    (Fin t.1 → Bool) × (Fin t.1 → Bool) :=
  (x1Prefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2), yPrefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2))

def W_hist {n : ℕ} (c : BMCCode n) (t : Fin n) (ω : Fin c.M₁ × Fin c.M₂) :
    (Fin t.1 → Bool) × (Fin t.1 → Bool) :=
  (x1Prefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2), x2Prefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2))

noncomputable def A_val {n : ℕ} (c : BMCCode n) (t : Fin n)
    (z2 : (Fin t.1 → Bool) × (Fin t.1 → Bool)) : ℝ :=
  condProbBool (codeDist c) (fun ω => x1At c ω.1 ω.2 t) (Z2 c t) z2

noncomputable def B_val {n : ℕ} (c : BMCCode n) (t : Fin n)
    (z1 : (Fin t.1 → Bool) × (Fin t.1 → Bool)) : ℝ :=
  condProbBool (codeDist c) (fun ω => x2At c ω.1 ω.2 t) (Z1 c t) z1

noncomputable def A_rv {n : ℕ} (c : BMCCode n) (t : Fin n) (ω : Fin c.M₁ × Fin c.M₂) : ℝ :=
  A_val c t (Z2 c t ω)

noncomputable def B_rv {n : ℕ} (c : BMCCode n) (t : Fin n) (ω : Fin c.M₁ × Fin c.M₂) : ℝ :=
  B_val c t (Z1 c t ω)

/-- Exact Cartesian-product fiber characterization for `Z₁,t = (X₂^{t-1}, Y^{t-1})`. -/
lemma fiber_Z1_rect {n : ℕ} (c : BMCCode n) :
    ∀ (k : ℕ) (hk : k ≤ n) (x2p yp : Fin k → Bool) (m₁ : Fin c.M₁) (m₂ : Fin c.M₂),
      (x2Prefix c m₁ m₂ k hk = x2p ∧ yPrefix c m₁ m₂ k hk = yp) ↔
        (∀ s : Fin k,
          ((c.f₁ ⟨s.1, lt_of_lt_of_le s.2 hk⟩ m₁
            (fun j : Fin s.1 => yp ⟨j.1, lt_trans j.2 s.2⟩)) && x2p s) = yp s) ∧
        (∀ s : Fin k,
          c.f₂ ⟨s.1, lt_of_lt_of_le s.2 hk⟩ m₂
            (fun j : Fin s.1 => yp ⟨j.1, lt_trans j.2 s.2⟩) = x2p s) := by
  intro k hk x2p yp m₁ m₂
  constructor
  · rintro ⟨hx2, hy⟩
    constructor
    · intro s
      have hys := congr_fun hy s
      rw [yPrefix_cast c m₁ m₂ k hk s] at hys
      have hx2s := congr_fun hx2 s
      simp only [x2Prefix] at hx2s
      have hpre : yPrefix c m₁ m₂ s.1 (Nat.le_of_lt (lt_of_lt_of_le s.2 hk)) =
          fun j : Fin s.1 => yp ⟨j.1, lt_trans j.2 s.2⟩ := by
        rw [← hy]
        exact yPrefix_restrict c m₁ m₂ (Nat.le_of_lt s.2) hk
      unfold yAt x1At at hys
      rw [hpre, hx2s] at hys
      exact hys
    · intro s
      have hx2s := congr_fun hx2 s
      simp only [x2Prefix, x2At] at hx2s
      have hpre : yPrefix c m₁ m₂ s.1 (Nat.le_of_lt (lt_of_lt_of_le s.2 hk)) =
          fun j : Fin s.1 => yp ⟨j.1, lt_trans j.2 s.2⟩ := by
        rw [← hy]
        exact yPrefix_restrict c m₁ m₂ (Nat.le_of_lt s.2) hk
      rw [hpre] at hx2s
      exact hx2s
  · rintro ⟨hf1, hf2⟩
    -- Prove by strong induction on j ≤ k that yPrefix agrees with yp up to j
    have hy_step : ∀ j : ℕ, (hj : j ≤ k) →
        yPrefix c m₁ m₂ j (le_trans hj hk) = fun i : Fin j => yp ⟨i.1, lt_of_lt_of_le i.2 hj⟩ := by
      intro j
      induction j with
      | zero =>
        intro _; funext i; exact i.elim0
      | succ j ih =>
        intro hj
        have hj' : j ≤ k := Nat.le_of_succ_le hj
        have hprev := ih hj'
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [yPrefix, Fin.snoc_last, Fin.val_last]
          rw [hprev]
          have h2 := hf2 ⟨j, hj⟩
          have h1 := hf1 ⟨j, hj⟩
          dsimp only at h1 h2
          rw [h2, h1]
        · intro r
          simp only [yPrefix, Fin.snoc_castSucc, Fin.val_castSucc]
          exact congr_fun hprev r
    have hy : yPrefix c m₁ m₂ k hk = yp := by
      simpa using hy_step k le_rfl
    refine ⟨?_, hy⟩
    funext s
    simp only [x2Prefix, x2At]
    rw [yPrefix_restrict c m₁ m₂ (Nat.le_of_lt s.2) hk, hy]
    exact hf2 s

/-- Lemma 4.1: Exact Cartesian-product conditional independence `M₁ ⊥ M₂ | Z₁,t`, `Z₂,t`, `W_t`. -/
lemma lemma_4_1_Z1 {n : ℕ} (c : BMCCode n) (t : Fin n) :
    CondIndep (codeDist c) Prod.fst Prod.snd (Z1 c t) := by
  refine CondIndep.of_rect (Z1 c t) fun z1 => ?_
  refine ⟨fun m₁ => ∀ s : Fin t.1,
      ((c.f₁ ⟨s.1, lt_trans s.2 t.2⟩ m₁ (fun j : Fin s.1 => z1.2 ⟨j.1, lt_trans j.2 s.2⟩)) && z1.1 s) = z1.2 s,
    fun m₂ => ∀ s : Fin t.1,
      c.f₂ ⟨s.1, lt_trans s.2 t.2⟩ m₂ (fun j : Fin s.1 => z1.2 ⟨j.1, lt_trans j.2 s.2⟩) = z1.1 s,
    fun m₁ m₂ => ?_⟩
  simpa [Z1, Prod.ext_iff] using fiber_Z1_rect c t.1 (Nat.le_of_lt t.2) z1.1 z1.2 m₁ m₂

lemma lemma_4_1_Z2 {n : ℕ} (c : BMCCode n) (t : Fin n) :
    CondIndep (codeDist c) Prod.fst Prod.snd (Z2 c t) := by
  refine CondIndep.of_rect (Z2 c t) fun z2 => ?_
  refine ⟨fun m₁ => ∀ s : Fin t.1,
      c.f₁ ⟨s.1, lt_trans s.2 t.2⟩ m₁ (fun j : Fin s.1 => z2.2 ⟨j.1, lt_trans j.2 s.2⟩) = z2.1 s,
    fun m₂ => ∀ s : Fin t.1,
      ((c.f₂ ⟨s.1, lt_trans s.2 t.2⟩ m₂ (fun j : Fin s.1 => z2.2 ⟨j.1, lt_trans j.2 s.2⟩)) && z2.1 s) = z2.2 s,
    fun m₁ m₂ => ?_⟩
  have hsw := fiber_Z1_rect c.swap t.1 (Nat.le_of_lt t.2) z2.1 z2.2 m₂ m₁
  have hx1 : x2Prefix c.swap m₂ m₁ t.1 (Nat.le_of_lt t.2) = x1Prefix c m₁ m₂ t.1 (Nat.le_of_lt t.2) := by
    funext s; exact x2At_swap c m₁ m₂ _
  have hy : yPrefix c.swap m₂ m₁ t.1 (Nat.le_of_lt t.2) = yPrefix c m₁ m₂ t.1 (Nat.le_of_lt t.2) :=
    yPrefix_swap c m₁ m₂ t.1 (Nat.le_of_lt t.2)
  rw [hx1, hy] at hsw
  simpa [Z2, Prod.ext_iff, BMCCode.swap, and_comm] using hsw

/-- Lemma 4.2(1): `Pr(X₁,t = 1 | W_t) = A_t` whenever `Pr(W_t) > 0`. -/
lemma lemma_4_2_A {n : ℕ} (c : BMCCode n) (t : Fin n) (ω : Fin c.M₁ × Fin c.M₂)
    (hw : law (codeDist c) (W_hist c t) (W_hist c t ω) ≠ 0) :
    A_rv c t ω = condProbBool (codeDist c) (fun ω' => x1At c ω'.1 ω'.2 t) (W_hist c t) (W_hist c t ω) := by
  have hP := codeDist_isProbDist c
  -- W_hist c t is equivalent to (x2Prefix, Z2) via deterministic yPrefix = x1Prefix && x2Prefix
  let X1t : Fin c.M₁ × Fin c.M₂ → Bool := fun ω' => x1At c ω'.1 ω'.2 t
  let X2p : Fin c.M₁ × Fin c.M₂ → (Fin t.1 → Bool) := fun ω' => x2Prefix c ω'.1 ω'.2 t.1 (Nat.le_of_lt t.2)
  -- Show X1t and X2p are deterministic functions of (m₁, Z2) and (m₂, Z2) respectively
  let g₁ : Fin c.M₁ × ((Fin t.1 → Bool) × (Fin t.1 → Bool)) → Bool :=
    fun p => c.f₁ t p.1 p.2.2
  let g₂ : Fin c.M₂ × ((Fin t.1 → Bool) × (Fin t.1 → Bool)) → (Fin t.1 → Bool) :=
    fun p s => c.f₂ ⟨s.1, lt_trans s.2 t.2⟩ p.1 (fun j : Fin s.1 => p.2.2 ⟨j.1, lt_trans j.2 s.2⟩)
  have hX1_eq : X1t = fun ω' => g₁ (ω'.1, Z2 c t ω') := rfl
  have hX2p_eq : X2p = fun ω' => g₂ (ω'.2, Z2 c t ω') := by
    funext ω' s
    simp only [X2p, x2Prefix, x2At, g₂, Z2]
    rw [yPrefix_restrict c ω'.1 ω'.2 (Nat.le_of_lt s.2) (Nat.le_of_lt t.2)]
  have hci : CondIndep (codeDist c) X1t X2p (Z2 c t) := by
    rw [hX1_eq, hX2p_eq]
    exact (lemma_4_1_Z2 c t).comp g₁ g₂
  -- Observe W_hist ω' = W_hist ω ↔ (X2p ω', Z2 ω') = (X2p ω, Z2 ω)
  have hiff : ∀ ω' : Fin c.M₁ × Fin c.M₂,
      W_hist c t ω' = W_hist c t ω ↔ (X2p ω', Z2 c t ω') = (X2p ω, Z2 c t ω) := by
    intro ω'
    constructor
    · intro h
      have h1 : x1Prefix c ω'.1 ω'.2 t.1 (Nat.le_of_lt t.2) =
          x1Prefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2) := (Prod.mk.inj h).1
      have h2 : x2Prefix c ω'.1 ω'.2 t.1 (Nat.le_of_lt t.2) =
          x2Prefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2) := (Prod.mk.inj h).2
      have hy : yPrefix c ω'.1 ω'.2 t.1 (Nat.le_of_lt t.2) =
          yPrefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2) := by
        funext s
        rw [yPrefix_cast, yPrefix_cast]
        unfold yAt
        have hs1 := congr_fun h1 s
        have hs2 := congr_fun h2 s
        simp only [x1Prefix, x2Prefix] at hs1 hs2
        rw [hs1, hs2]
      simp [X2p, Z2, h1, h2, hy]
    · intro h
      have h2 : X2p ω' = X2p ω := (Prod.mk.inj h).1
      have h1 : (Z2 c t ω').1 = (Z2 c t ω).1 := congr_arg Prod.fst (Prod.mk.inj h).2
      exact Prod.ext h1 h2
  have hlaw_eq : law (codeDist c) (fun ω' => (X2p ω', Z2 c t ω')) (X2p ω, Z2 c t ω) =
      law (codeDist c) (W_hist c t) (W_hist c t ω) := by
    unfold law
    congr 1 with ω'
    simp [hiff ω']
  have hlaw_pair_eq :
      law (codeDist c) (fun ω' => (X1t ω', (X2p ω', Z2 c t ω'))) (true, (X2p ω, Z2 c t ω)) =
      law (codeDist c) (fun ω' => (X1t ω', W_hist c t ω')) (true, W_hist c t ω) := by
    unfold law
    congr 1 with ω'
    simp [Prod.mk.injEq, hiff ω']
  have hne : law (codeDist c) (fun ω' => (X2p ω', Z2 c t ω')) (X2p ω, Z2 c t ω) ≠ 0 := by
    rwa [hlaw_eq]
  have hprob_eq : condProbBool (codeDist c) X1t (fun ω' => (X2p ω', Z2 c t ω')) (X2p ω, Z2 c t ω) =
      condProbBool (codeDist c) X1t (W_hist c t) (W_hist c t ω) := by
    unfold condProbBool
    rw [hlaw_eq, hlaw_pair_eq]
  rw [← hprob_eq]
  exact (hci.condProbBool_eq hP hne).symm

/-- Lemma 4.2(2): Tower identity `Pr(X₁,t = 1 | Z₁,t = z₁) = E[A_t | Z₁,t = z₁]`. -/
lemma lemma_4_2_tower_A {n : ℕ} (c : BMCCode n) (t : Fin n)
    (z1 : (Fin t.1 → Bool) × (Fin t.1 → Bool))
    (hz1 : law (codeDist c) (Z1 c t) z1 ≠ 0) :
    condProbBool (codeDist c) (fun ω => x1At c ω.1 ω.2 t) (Z1 c t) z1 =
      condExp (codeDist c) (A_rv c t) (Z1 c t) z1 := by
  let π : ((Fin t.1 → Bool) × (Fin t.1 → Bool)) → ((Fin t.1 → Bool) × (Fin t.1 → Bool)) :=
    fun w => (w.2, fun s => w.1 s && w.2 s)
  have hπ : ∀ ω, Z1 c t ω = π (W_hist c t ω) := by
    intro ω
    refine Prod.ext rfl ?_
    funext s
    dsimp only [Z1, π, W_hist]
    rw [yPrefix_cast]
    rfl
  exact condExp_tower_bool (codeDist_isProbDist c)
    (fun ω => x1At c ω.1 ω.2 t) (W_hist c t) (Z1 c t) π hπ (A_rv c t)
    (fun ω hw => lemma_4_2_A c t ω hw) z1 hz1

/-- Lemma 4.3(1): `I(M₁; Y^n | M₂) ≤ ∑_t E[B_t * h(E[A_t | B_t])]`. -/
lemma lemma_4_3_out_1 {n : ℕ} (c : BMCCode n) :
    I_cond (codeDist c) Prod.fst (fun ω => yFull c ω.1 ω.2) Prod.snd ≤
      ∑ t : Fin n,
        letI := Classical.decEq ℝ
        ∑ ω : Fin c.M₁ × Fin c.M₂,
          codeDist c ω * B_rv c t ω * h (condExp (codeDist c) (A_rv c t) (B_rv c t) (B_rv c t ω)) := by
  have hP := codeDist_isProbDist c
  -- Step 1: I(M₁; Y^n | M₂) = H(Y^n | M₂)
  have hI_eq : I_cond (codeDist c) Prod.fst (fun ω => yFull c ω.1 ω.2) Prod.snd =
      H_cond (codeDist c) (fun ω => yFull c ω.1 ω.2) Prod.snd := by
    rw [I_cond_comm]
    unfold I_cond
    have hdet : H_cond (codeDist c) (fun ω : Fin c.M₁ × Fin c.M₂ => yFull c ω.1 ω.2)
        (fun ω : Fin c.M₁ × Fin c.M₂ => (ω.1, ω.2)) = 0 :=
      H_cond_of_det (codeDist c) (fun ω : Fin c.M₁ × Fin c.M₂ => (ω.1, ω.2))
        (fun p => yFull c p.1 p.2)
    rw [hdet, sub_zero]
  rw [hI_eq, H_cond_chain_fin]
  refine Finset.sum_le_sum fun t _ => ?_
  -- Step 2: Rewrite prefix as yPrefix and augment conditioning by (X2_t, X2^{t-1})
  have hpref : (fun ω : Fin c.M₁ × Fin c.M₂ =>
      (ω.2, fun j : Fin t.1 => yFull c ω.1 ω.2 ⟨j.1, lt_trans j.2 t.2⟩)) =
      fun ω => (ω.2, yPrefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2)) := by
    funext ω
    exact Prod.ext rfl (yPrefix_eq_restrict c ω.1 ω.2 t.1 (Nat.le_of_lt t.2)).symm
  have hyt : (fun ω : Fin c.M₁ × Fin c.M₂ => yFull c ω.1 ω.2 t) =
      fun ω => yAt c ω.1 ω.2 t := by
    funext ω
    exact yPrefix_cast c ω.1 ω.2 n le_rfl t
  rw [hpref, hyt]
  let X1t : Fin c.M₁ × Fin c.M₂ → Bool := fun ω => x1At c ω.1 ω.2 t
  let X2t : Fin c.M₁ × Fin c.M₂ → Bool := fun ω => x2At c ω.1 ω.2 t
  let Yt  : Fin c.M₁ × Fin c.M₂ → Bool := fun ω => yAt c ω.1 ω.2 t
  let g_aug : Fin c.M₂ × (Fin t.1 → Bool) → Bool × (Fin t.1 → Bool) :=
    fun p => (c.f₂ t p.1 p.2,
      fun s : Fin t.1 => c.f₂ ⟨s.1, lt_trans s.2 t.2⟩ p.1 (fun j : Fin s.1 => p.2 ⟨j.1, lt_trans j.2 s.2⟩))
  have haug_eq : ∀ ω : Fin c.M₁ × Fin c.M₂,
      g_aug (ω.2, yPrefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2)) =
      (X2t ω, x2Prefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2)) := by
    intro ω
    refine Prod.ext rfl ?_
    funext s
    simp only [g_aug, x2Prefix, x2At]
    rw [yPrefix_restrict c ω.1 ω.2 (Nat.le_of_lt s.2) (Nat.le_of_lt t.2)]
  have h1 : H_cond (codeDist c) Yt (fun ω => (ω.2, yPrefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2))) =
      H_cond (codeDist c) Yt (fun ω => (ω.2, (X2t ω, Z1 c t ω))) := by
    rw [← H_cond_add_det_right (codeDist c) Yt (fun ω => (ω.2, yPrefix c ω.1 ω.2 t.1 (Nat.le_of_lt t.2))) g_aug]
    simp_rw [haug_eq]
    let e : (Bool × (Fin t.1 → Bool)) × (Fin c.M₂ × (Fin t.1 → Bool)) ≃
        Fin c.M₂ × (Bool × ((Fin t.1 → Bool) × (Fin t.1 → Bool))) :=
      { toFun := fun p => (p.2.1, (p.1.1, (p.1.2, p.2.2)))
        invFun := fun q => ((q.2.1, q.2.2.1), (q.1, q.2.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
    exact (H_cond_comp_right_equiv (codeDist c) Yt _ e).symm
  -- Step 3: Conditional independence Y_t ⊥ M₂ | (X₂,t, Z₁,t)
  have hci_full : CondIndep (codeDist c) X1t (fun ω => (ω.2, X2t ω)) (Z1 c t) := by
    let g₁ : Fin c.M₁ × ((Fin t.1 → Bool) × (Fin t.1 → Bool)) → Bool := fun p => c.f₁ t p.1 p.2.2
    let g₂ : Fin c.M₂ × ((Fin t.1 → Bool) × (Fin t.1 → Bool)) → Fin c.M₂ × Bool :=
      fun p => (p.1, c.f₂ t p.1 p.2.2)
    exact (lemma_4_1_Z1 c t).comp g₁ g₂
  have hci_X1X2 : CondIndep (codeDist c) X1t X2t (Z1 c t) := by
    let g₁ : Fin c.M₁ × ((Fin t.1 → Bool) × (Fin t.1 → Bool)) → Bool := fun p => c.f₁ t p.1 p.2.2
    let g₂ : Fin c.M₂ × ((Fin t.1 → Bool) × (Fin t.1 → Bool)) → Bool := fun p => c.f₂ t p.1 p.2.2
    exact (lemma_4_1_Z1 c t).comp g₁ g₂
  have hci_YM2 : CondIndep (codeDist c) Yt Prod.snd (fun ω => (X2t ω, Z1 c t ω)) := by
    intro y m₂ ⟨x2, z1⟩
    cases x2 with
    | false =>
      have hfalse1 : ∀ y' : Bool,
          law (codeDist c) (fun ω => (Yt ω, ω.2, (X2t ω, Z1 c t ω))) (y', m₂, (false, z1)) =
          if y' = false then law (codeDist c) (fun ω => (ω.2, (X2t ω, Z1 c t ω))) (m₂, (false, z1)) else 0 := by
        intro y'
        unfold law
        split_ifs with hy'
        · subst hy'
          congr 1 with ω
          by_cases hcond : ω.2 = m₂ ∧ X2t ω = false ∧ Z1 c t ω = z1
          · have hx2 : x2At c ω.1 ω.2 t = false := hcond.2.1
            have hyf : Yt ω = false := by simp [Yt, yAt, hx2]
            simp only [hyf, hcond.1, hcond.2.1, hcond.2.2, ↓reduceIte]
          · simp [Prod.mk.injEq, hcond]
        · refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with h
          · exfalso
            have hx2f : x2At c ω.1 ω.2 t = false := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
            have hyf : Yt ω = y' := (Prod.mk.inj h).1
            exact hy' (by simpa [Yt, yAt, hx2f] using hyf.symm)
          · rfl
      have hfalse2 : ∀ y' : Bool,
          law (codeDist c) (fun ω => (Yt ω, (X2t ω, Z1 c t ω))) (y', (false, z1)) =
          if y' = false then law (codeDist c) (fun ω => (X2t ω, Z1 c t ω)) (false, z1) else 0 := by
        intro y'
        unfold law
        split_ifs with hy'
        · subst hy'
          congr 1 with ω
          by_cases hcond : X2t ω = false ∧ Z1 c t ω = z1
          · have hx2 : x2At c ω.1 ω.2 t = false := hcond.1
            simp [Yt, yAt, X2t, hx2, hcond.2]
          · simp [Prod.mk.injEq, hcond]
        · refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with h
          · exfalso
            have hx2f : x2At c ω.1 ω.2 t = false := (Prod.mk.inj (Prod.mk.inj h).2).1
            have hyf : Yt ω = y' := (Prod.mk.inj h).1
            exact hy' (by simpa [Yt, yAt, hx2f] using hyf.symm)
          · rfl
      rw [hfalse1 y, hfalse2 y]
      split_ifs <;> ring
    | true =>
      have htrue1 : law (codeDist c) (fun ω => (Yt ω, ω.2, (X2t ω, Z1 c t ω))) (y, m₂, (true, z1)) =
          law (codeDist c) (fun ω => (X1t ω, (ω.2, X2t ω), Z1 c t ω)) (y, (m₂, true), z1) := by
        unfold law
        congr 1 with ω
        by_cases h : X2t ω = true
        · have hx2 : x2At c ω.1 ω.2 t = true := h
          simp [Yt, yAt, X1t, X2t, hx2, Prod.mk.injEq]
        · simp [Prod.mk.injEq, h]
      have htrue2 : law (codeDist c) (fun ω => (Yt ω, (X2t ω, Z1 c t ω))) (y, (true, z1)) =
          law (codeDist c) (fun ω => (X1t ω, X2t ω, Z1 c t ω)) (y, true, z1) := by
        unfold law
        congr 1 with ω
        by_cases h : X2t ω = true
        · have hx2 : x2At c ω.1 ω.2 t = true := h
          simp [Yt, yAt, X1t, X2t, hx2, Prod.mk.injEq]
        · simp [Prod.mk.injEq, h]
      have htrue3 : law (codeDist c) (fun ω => (ω.2, (X2t ω, Z1 c t ω))) (m₂, (true, z1)) =
          law (codeDist c) (fun ω => ((ω.2, X2t ω), Z1 c t ω)) ((m₂, true), z1) := by
        unfold law
        congr 1 with ω
        simp [Prod.mk.injEq, and_assoc]
      rw [htrue1, htrue2, htrue3]
      by_cases hz : law (codeDist c) (Z1 c t) z1 = 0
      · have hzero1 : law (codeDist c) (fun ω => (X1t ω, (ω.2, X2t ω), Z1 c t ω)) (y, (m₂, true), z1) = 0 := by
          have hle := law_pair_le_right hP (fun ω => (X1t ω, (ω.2, X2t ω))) (Z1 c t) (y, (m₂, true)) z1
          have hrew : law (codeDist c) (fun ω => ((X1t ω, (ω.2, X2t ω)), Z1 c t ω)) ((y, (m₂, true)), z1) =
              law (codeDist c) (fun ω => (X1t ω, (ω.2, X2t ω), Z1 c t ω)) (y, (m₂, true), z1) := by
            unfold law; congr 1 with ω; simp [Prod.mk.injEq, and_assoc]
          exact le_antisymm (hz ▸ (hrew ▸ hle)) (law_nonneg hP _ _)
        have hzero2 : law (codeDist c) (fun ω => (X1t ω, X2t ω, Z1 c t ω)) (y, true, z1) = 0 := by
          have hle := law_pair_le_right hP (fun ω => (X1t ω, X2t ω)) (Z1 c t) (y, true) z1
          have hrew : law (codeDist c) (fun ω => ((X1t ω, X2t ω), Z1 c t ω)) ((y, true), z1) =
              law (codeDist c) (fun ω => (X1t ω, X2t ω, Z1 c t ω)) (y, true, z1) := by
            unfold law; congr 1 with ω; simp [Prod.mk.injEq, and_assoc]
          exact le_antisymm (hz ▸ (hrew ▸ hle)) (law_nonneg hP _ _)
        rw [hzero1, hzero2]; ring
      · have hf := hci_full y (m₂, true) z1
        have hx := hci_X1X2 y true z1
        have hmul :
            law (codeDist c) (fun ω => (X1t ω, (ω.2, X2t ω), Z1 c t ω)) (y, (m₂, true), z1) *
              law (codeDist c) (fun ω => (X2t ω, Z1 c t ω)) (true, z1) * law (codeDist c) (Z1 c t) z1 =
            law (codeDist c) (fun ω => (X1t ω, X2t ω, Z1 c t ω)) (y, true, z1) *
              law (codeDist c) (fun ω => ((ω.2, X2t ω), Z1 c t ω)) ((m₂, true), z1) * law (codeDist c) (Z1 c t) z1 := by
          calc
            _ = (law (codeDist c) (fun ω => (X1t ω, (ω.2, X2t ω), Z1 c t ω)) (y, (m₂, true), z1) *
                  law (codeDist c) (Z1 c t) z1) *
                law (codeDist c) (fun ω => (X2t ω, Z1 c t ω)) (true, z1) := by ring
            _ = (law (codeDist c) (fun ω => (X1t ω, Z1 c t ω)) (y, z1) *
                  law (codeDist c) (fun ω => (X2t ω, Z1 c t ω)) (true, z1)) *
                law (codeDist c) (fun ω => ((ω.2, X2t ω), Z1 c t ω)) ((m₂, true), z1) := by rw [hf]; ring
            _ = _ := by rw [← hx]; ring
        exact mul_right_cancel₀ hz hmul
  have h2 : H_cond (codeDist c) Yt (fun ω => (ω.2, (X2t ω, Z1 c t ω))) =
      H_cond (codeDist c) Yt (fun ω => (X2t ω, Z1 c t ω)) :=
    hci_YM2.H_cond_eq hP
  -- Step 4: Expand H(Y_t | X₂,t, Z₁,t) = E[B_t * h(E[A_t | Z₁,t])]
  have h3 : H_cond (codeDist c) Yt (fun ω => (X2t ω, Z1 c t ω)) =
      ∑ ω : Fin c.M₁ × Fin c.M₂,
        codeDist c ω * B_rv c t ω * h (condExp (codeDist c) (A_rv c t) (Z1 c t) (Z1 c t ω)) := by
    rw [H_cond_bool hP, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : (∑ z1, law (codeDist c) (fun ω => (X2t ω, Z1 c t ω)) (false, z1) *
        h (condProbBool (codeDist c) Yt (fun ω => (X2t ω, Z1 c t ω)) (false, z1))) = 0 := by
      refine Finset.sum_eq_zero fun z1 _ => ?_
      have hp0 : condProbBool (codeDist c) Yt (fun ω => (X2t ω, Z1 c t ω)) (false, z1) = 0 := by
        unfold condProbBool
        split_ifs with h0
        · rfl
        · have hnum0 : law (codeDist c) (fun ω => (Yt ω, (X2t ω, Z1 c t ω))) (true, (false, z1)) = 0 := by
            unfold law
            refine Finset.sum_eq_zero fun ω _ => ?_
            split_ifs with h
            · exfalso
              have hx2f : x2At c ω.1 ω.2 t = false := (Prod.mk.inj (Prod.mk.inj h).2).1
              have hyt' : Yt ω = true := (Prod.mk.inj h).1
              simp [Yt, yAt, hx2f] at hyt'
            · rfl
          rw [hnum0, zero_div]
      rw [hp0, h_zero, mul_zero]
    rw [hfalse, add_zero]
    have hterm : ∀ z1,
        law (codeDist c) (fun ω => (X2t ω, Z1 c t ω)) (true, z1) *
          h (condProbBool (codeDist c) Yt (fun ω => (X2t ω, Z1 c t ω)) (true, z1)) =
        law (codeDist c) (Z1 c t) z1 *
          (B_val c t z1 * h (condExp (codeDist c) (A_rv c t) (Z1 c t) z1)) := by
      intro z1
      by_cases htz : law (codeDist c) (fun ω => (X2t ω, Z1 c t ω)) (true, z1) = 0
      · rw [htz, zero_mul]
        have hB0 : law (codeDist c) (Z1 c t) z1 * B_val c t z1 = 0 := by
          unfold B_val condProbBool
          split_ifs with hz
          · simp [hz]
          · rw [htz, zero_div, mul_zero]
        rw [← mul_assoc, hB0, zero_mul]
      · have hz1 : law (codeDist c) (Z1 c t) z1 ≠ 0 := by
          intro hz
          have hle := law_pair_le_right hP X2t (Z1 c t) true z1
          exact htz (le_antisymm (hz ▸ hle) (law_nonneg hP _ _))
        have hB : law (codeDist c) (Z1 c t) z1 * B_val c t z1 =
            law (codeDist c) (fun ω => (X2t ω, Z1 c t ω)) (true, z1) := by
          unfold B_val condProbBool
          simp only [hz1, ↓reduceIte]
          change law (codeDist c) (Z1 c t) z1 * (law (codeDist c) (fun ω => (X2t ω, Z1 c t ω)) (true, z1) / law (codeDist c) (Z1 c t) z1) = _
          field_simp [hz1]
        have hYt_eq_X1t :
            condProbBool (codeDist c) Yt (fun ω => (X2t ω, Z1 c t ω)) (true, z1) =
            condProbBool (codeDist c) X1t (fun ω => (X2t ω, Z1 c t ω)) (true, z1) := by
          unfold condProbBool
          simp only [htz, ↓reduceIte]
          congr 1
          unfold law
          congr 1 with ω
          by_cases hx2 : X2t ω = true
          · have hx2' : x2At c ω.1 ω.2 t = true := hx2
            simp [Yt, yAt, X1t, X2t, hx2', Prod.mk.injEq]
          · simp [Prod.mk.injEq, hx2]
        rw [← mul_assoc, hB, hYt_eq_X1t, hci_X1X2.condProbBool_eq hP htz,
            lemma_4_2_tower_A c t z1 hz1]
    simp_rw [hterm]
    simpa [B_rv, mul_assoc] using
      sum_law_mul (codeDist c) (Z1 c t) (fun z1 => B_val c t z1 * h (condExp (codeDist c) (A_rv c t) (Z1 c t) z1))
  rw [h1, h2, h3]
  -- Step 5: Conditional Jensen to drop Z₁,t → B_t
  exact cond_jensen_bh hP (A_rv c t) (fun ω => condProbBool_mem_Icc hP _ _ _)
    (Z1 c t) (B_val c t) (fun z1 => condProbBool_mem_Icc hP _ _ _)

/-- Lemma 4.3(2): `I(M₂; Y^n | M₁) ≤ ∑_t E[h(B_t)]`. -/
lemma lemma_4_3_in_2 {n : ℕ} (c : BMCCode n) :
    I_cond (codeDist c) Prod.snd (fun ω => yFull c ω.1 ω.2) Prod.fst ≤
      ∑ t : Fin n, ∑ ω : Fin c.M₁ × Fin c.M₂, codeDist c ω * h (B_rv c t ω) := by
  have hP := codeDist_isProbDist c
  have hI_eq : I_cond (codeDist c) Prod.snd (fun ω => yFull c ω.1 ω.2) Prod.fst =
      H_cond (codeDist c) (fun ω => yFull c ω.1 ω.2) Prod.fst := by
    rw [I_cond_comm]
    unfold I_cond
    have hdet : H_cond (codeDist c) (fun ω : Fin c.M₁ × Fin c.M₂ => yFull c ω.1 ω.2)
        (fun ω : Fin c.M₁ × Fin c.M₂ => (ω.2, ω.1)) = 0 :=
      H_cond_of_det (codeDist c) (fun ω : Fin c.M₁ × Fin c.M₂ => (ω.2, ω.1))
        (fun p => yFull c p.2 p.1)
    rw [hdet, sub_zero]
  rw [hI_eq]
  have hle_joint : H_cond (codeDist c) (fun ω => yFull c ω.1 ω.2) Prod.fst ≤
      H_cond (codeDist c) (fun ω => fun t : Fin n => (x2At c ω.1 ω.2 t, yFull c ω.1 ω.2 t)) Prod.fst := by
    have hchain := H_cond_chain_pair (codeDist c)
      (fun ω => yFull c ω.1 ω.2) (fun ω => x2Full c ω.1 ω.2) Prod.fst
    have hnn := H_cond_nonneg hP (fun ω => x2Full c ω.1 ω.2) (fun ω => (yFull c ω.1 ω.2, ω.1))
    let e : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool × Bool) :=
      { toFun := fun p t => (p.2 t, p.1 t)
        invFun := fun f => (fun t => (f t).2, fun t => (f t).1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have he : H_cond (codeDist c) (fun ω => (yFull c ω.1 ω.2, x2Full c ω.1 ω.2)) Prod.fst =
        H_cond (codeDist c) (fun ω => fun t : Fin n => (x2At c ω.1 ω.2 t, yFull c ω.1 ω.2 t)) Prod.fst := by
      unfold H_cond
      congr 1
      exact (H_comp_equiv (codeDist c) (fun ω => ((yFull c ω.1 ω.2, x2Full c ω.1 ω.2), ω.1))
        (Equiv.prodCongr e (Equiv.refl _))).symm
    linarith
  refine le_trans hle_joint ?_
  rw [H_cond_chain_fin]
  refine Finset.sum_le_sum fun t _ => ?_
  let X2t : Fin c.M₁ × Fin c.M₂ → Bool := fun ω => x2At c ω.1 ω.2 t
  let Yt  : Fin c.M₁ × Fin c.M₂ → Bool := fun ω => yAt c ω.1 ω.2 t
  have hyt : ∀ ω : Fin c.M₁ × Fin c.M₂, yFull c ω.1 ω.2 t = Yt ω :=
    fun ω => yPrefix_cast c ω.1 ω.2 n le_rfl t
  -- Reassociate history `(m₁, fun j => (X₂,j, Y_j)) ≃ (m₁, Z₁,t)`
  let eHist : Fin c.M₁ × (Fin t.1 → Bool × Bool) ≃ Fin c.M₁ × ((Fin t.1 → Bool) × (Fin t.1 → Bool)) :=
    Equiv.prodCongr (Equiv.refl _)
      { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        invFun := fun p j => (p.1 j, p.2 j)
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hre : H_cond (codeDist c) (fun ω => (X2t ω, yFull c ω.1 ω.2 t))
      (fun ω => (ω.1, fun j : Fin t.1 => (x2At c ω.1 ω.2 ⟨j.1, lt_trans j.2 t.2⟩, yFull c ω.1 ω.2 ⟨j.1, lt_trans j.2 t.2⟩))) =
      H_cond (codeDist c) (fun ω => (X2t ω, Yt ω)) (fun ω => (ω.1, Z1 c t ω)) := by
    simp_rw [hyt]
    have hcomp := H_cond_comp_right_equiv (codeDist c) (fun ω => (X2t ω, Yt ω))
      (fun ω => (ω.1, fun j : Fin t.1 => (x2At c ω.1 ω.2 ⟨j.1, lt_trans j.2 t.2⟩, yFull c ω.1 ω.2 ⟨j.1, lt_trans j.2 t.2⟩))) eHist
    have hfun : (fun ω => eHist (ω.1, fun j : Fin t.1 =>
        (x2At c ω.1 ω.2 ⟨j.1, lt_trans j.2 t.2⟩, yFull c ω.1 ω.2 ⟨j.1, lt_trans j.2 t.2⟩))) =
        fun ω => (ω.1, Z1 c t ω) := by
      funext ω
      refine Prod.ext rfl (Prod.ext rfl ?_)
      exact (yPrefix_eq_restrict c ω.1 ω.2 t.1 (Nat.le_of_lt t.2)).symm
    rw [hfun] at hcomp
    exact hcomp.symm
  rw [hre]
  -- Y_t is deterministic given (X₂,t, (M₁, Z₁,t))
  let gY : Bool × (Fin c.M₁ × ((Fin t.1 → Bool) × (Fin t.1 → Bool))) → Bool :=
    fun p => c.f₁ t p.2.1 p.2.2.2 && p.1
  have hdropY : H_cond (codeDist c) (fun ω => (X2t ω, Yt ω)) (fun ω => (ω.1, Z1 c t ω)) =
      H_cond (codeDist c) X2t (fun ω => (ω.1, Z1 c t ω)) :=
    H_cond_pair_of_det (codeDist c) X2t (fun ω => (ω.1, Z1 c t ω)) gY
  rw [hdropY]
  -- X₂,t ⊥ M₁ | Z₁,t by Lemma 4.1
  have hci : CondIndep (codeDist c) X2t Prod.fst (Z1 c t) := by
    let g₁ : Fin c.M₂ × ((Fin t.1 → Bool) × (Fin t.1 → Bool)) → Bool := fun p => c.f₂ t p.1 p.2.2
    let g₂ : Fin c.M₁ × ((Fin t.1 → Bool) × (Fin t.1 → Bool)) → Fin c.M₁ := fun p => p.1
    exact (lemma_4_1_Z1 c t).symm.comp g₁ g₂
  rw [hci.H_cond_eq hP, H_cond_bool_exp hP]
  exact le_rfl

/-- Mirror of Lemma 4.3(1) via `BMCCode.swap`. -/
lemma lemma_4_3_out_2 {n : ℕ} (c : BMCCode n) :
    I_cond (codeDist c) Prod.snd (fun ω => yFull c ω.1 ω.2) Prod.fst ≤
      ∑ t : Fin n,
        letI := Classical.decEq ℝ
        ∑ ω : Fin c.M₁ × Fin c.M₂,
          codeDist c ω * A_rv c t ω * h (condExp (codeDist c) (B_rv c t) (A_rv c t) (A_rv c t ω)) := by
  classical
  have hsw := lemma_4_3_out_1 c.swap
  let e : Fin c.M₁ × Fin c.M₂ ≃ Fin c.swap.M₁ × Fin c.swap.M₂ := Equiv.prodComm (Fin c.M₁) (Fin c.M₂)
  have hdist : ∀ ω : Fin c.M₁ × Fin c.M₂, codeDist c.swap (e ω) = codeDist c ω := by
    intro _; simp [codeDist, BMCCode.swap, mul_comm]
  have hlaw_e : ∀ {γ : Type} [DecidableEq γ] (X : Fin c.swap.M₁ × Fin c.swap.M₂ → γ) (x : γ),
      law (codeDist c.swap) X x = law (codeDist c) (fun ω => X (e ω)) x := by
    intro γ _ X x
    unfold law
    exact (Fintype.sum_equiv e _ _ (fun ω => by rw [hdist ω])).symm
  have hH_e : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (X : Fin c.swap.M₁ × Fin c.swap.M₂ → γ),
      H (codeDist c.swap) X = H (codeDist c) (fun ω => X (e ω)) := by
    intro γ _ _ X
    unfold H
    congr 1 with x
    rw [hlaw_e X x]
  have hLHS : I_cond (codeDist c.swap) Prod.fst (fun ω => yFull c.swap ω.1 ω.2) Prod.snd =
      I_cond (codeDist c) Prod.snd (fun ω => yFull c ω.1 ω.2) Prod.fst := by
    unfold I_cond H_cond
    rw [hH_e, hH_e, hH_e, hH_e]
    have hy : ∀ ω : Fin c.M₁ × Fin c.M₂, yFull c.swap (e ω).1 (e ω).2 = yFull c ω.1 ω.2 :=
      fun ω => yFull_swap c ω.1 ω.2
    simp_rw [hy]
    rfl
  have hB_swap : ∀ t ω, B_rv c.swap t (e ω) = A_rv c t ω := by
    intro t ω
    unfold B_rv B_val A_rv A_val condProbBool
    have hZ : ∀ ω', Z1 c.swap t (e ω') = Z2 c t ω' := by
      intro ω'
      refine Prod.ext ?_ ?_
      · funext s; exact x2At_swap c ω'.1 ω'.2 _
      · exact yPrefix_swap c ω'.1 ω'.2 t.1 (Nat.le_of_lt t.2)
    have hX : ∀ ω', x2At c.swap (e ω').1 (e ω').2 t = x1At c ω'.1 ω'.2 t :=
      fun ω' => x2At_swap c ω'.1 ω'.2 t
    rw [hlaw_e (Z1 c.swap t), hlaw_e (fun ω' => (x2At c.swap ω'.1 ω'.2 t, Z1 c.swap t ω'))]
    simp_rw [hZ, hX]
  have hA_swap : ∀ t ω, A_rv c.swap t (e ω) = B_rv c t ω := by
    intro t ω
    unfold A_rv A_val B_rv B_val condProbBool
    have hZ : ∀ ω', Z2 c.swap t (e ω') = Z1 c t ω' := by
      intro ω'
      refine Prod.ext ?_ ?_
      · funext s; exact x1At_swap c ω'.1 ω'.2 _
      · exact yPrefix_swap c ω'.1 ω'.2 t.1 (Nat.le_of_lt t.2)
    have hX : ∀ ω', x1At c.swap (e ω').1 (e ω').2 t = x2At c ω'.1 ω'.2 t :=
      fun ω' => x1At_swap c ω'.1 ω'.2 t
    rw [hlaw_e (Z2 c.swap t), hlaw_e (fun ω' => (x1At c.swap ω'.1 ω'.2 t, Z2 c.swap t ω'))]
    simp_rw [hZ, hX]
  rw [← hLHS]
  refine le_trans hsw (le_of_eq ?_)
  refine Finset.sum_congr rfl fun t _ => ?_
  refine (Fintype.sum_equiv e _ _ fun ω => ?_).symm
  rw [hdist ω, hB_swap t ω]
  congr 2
  unfold condExp
  rw [hlaw_e (B_rv c.swap t)]
  have hnum : (∑ ω' : Fin c.swap.M₁ × Fin c.swap.M₂,
      if B_rv c.swap t ω' = A_rv c t ω then codeDist c.swap ω' * A_rv c.swap t ω' else 0) =
      ∑ ω' : Fin c.M₁ × Fin c.M₂,
      if A_rv c t ω' = A_rv c t ω then codeDist c ω' * B_rv c t ω' else 0 := by
    refine (Fintype.sum_equiv e _ _ fun ω' => ?_).symm
    rw [hdist ω', hB_swap t ω', hA_swap t ω']
  simp_rw [hB_swap t]
  rw [hnum]

/-- Mirror of Lemma 4.3(2) via `BMCCode.swap`. -/
lemma lemma_4_3_in_1 {n : ℕ} (c : BMCCode n) :
    I_cond (codeDist c) Prod.fst (fun ω => yFull c ω.1 ω.2) Prod.snd ≤
      ∑ t : Fin n, ∑ ω : Fin c.M₁ × Fin c.M₂, codeDist c ω * h (A_rv c t ω) := by
  have hsw := lemma_4_3_in_2 c.swap
  let e : Fin c.M₁ × Fin c.M₂ ≃ Fin c.swap.M₁ × Fin c.swap.M₂ := Equiv.prodComm (Fin c.M₁) (Fin c.M₂)
  have hdist : ∀ ω : Fin c.M₁ × Fin c.M₂, codeDist c.swap (e ω) = codeDist c ω := by
    intro _; simp [codeDist, BMCCode.swap, mul_comm]
  have hlaw_e : ∀ {γ : Type} [DecidableEq γ] (X : Fin c.swap.M₁ × Fin c.swap.M₂ → γ) (x : γ),
      law (codeDist c.swap) X x = law (codeDist c) (fun ω => X (e ω)) x := by
    intro γ _ X x
    unfold law
    exact (Fintype.sum_equiv e _ _ (fun ω => by rw [hdist ω])).symm
  have hH_e : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (X : Fin c.swap.M₁ × Fin c.swap.M₂ → γ),
      H (codeDist c.swap) X = H (codeDist c) (fun ω => X (e ω)) := by
    intro γ _ _ X
    unfold H
    congr 1 with x
    rw [hlaw_e X x]
  have hLHS : I_cond (codeDist c.swap) Prod.snd (fun ω => yFull c.swap ω.1 ω.2) Prod.fst =
      I_cond (codeDist c) Prod.fst (fun ω => yFull c ω.1 ω.2) Prod.snd := by
    unfold I_cond H_cond
    rw [hH_e, hH_e, hH_e, hH_e]
    have hy : ∀ ω : Fin c.M₁ × Fin c.M₂, yFull c.swap (e ω).1 (e ω).2 = yFull c ω.1 ω.2 :=
      fun ω => yFull_swap c ω.1 ω.2
    simp_rw [hy]
    rfl
  have hB_swap : ∀ t ω, B_rv c.swap t (e ω) = A_rv c t ω := by
    intro t ω
    unfold B_rv B_val A_rv A_val condProbBool
    have hZ : ∀ ω', Z1 c.swap t (e ω') = Z2 c t ω' := by
      intro ω'
      refine Prod.ext ?_ ?_
      · funext s; exact x2At_swap c ω'.1 ω'.2 _
      · exact yPrefix_swap c ω'.1 ω'.2 t.1 (Nat.le_of_lt t.2)
    have hX : ∀ ω', x2At c.swap (e ω').1 (e ω').2 t = x1At c ω'.1 ω'.2 t :=
      fun ω' => x2At_swap c ω'.1 ω'.2 t
    rw [hlaw_e (Z1 c.swap t), hlaw_e (fun ω' => (x2At c.swap ω'.1 ω'.2 t, Z1 c.swap t ω'))]
    simp_rw [hZ, hX]
  rw [← hLHS]
  refine le_trans hsw (le_of_eq ?_)
  refine Finset.sum_congr rfl fun t _ => ?_
  refine (Fintype.sum_equiv e _ _ fun ω => ?_).symm
  rw [hdist ω, hB_swap t ω]

/-! ### Step 5: Time-sharing, terminal symmetrization, `C_sym ≤ R_sym_pair_star`, and Lagrange Duality -/

/-- Exact entropy of uniform `M₁` given independent `M₂`: `H(M₁ | M₂) = log₂ M₁`. -/
lemma H_cond_fst_snd_codeDist {n : ℕ} (c : BMCCode n) :
    H_cond (codeDist c) Prod.fst Prod.snd = log2 c.M₁ := by
  have hP := codeDist_isProbDist c
  have h1 : (0 : ℝ) < c.M₁ := Nat.cast_pos.mpr c.hM₁
  have h2 : (0 : ℝ) < c.M₂ := Nat.cast_pos.mpr c.hM₂
  rw [H_cond_eq_sum_fiber hP]
  have hlaw2 : ∀ m₂ : Fin c.M₂, law (codeDist c) Prod.snd m₂ = 1 / (c.M₂ : ℝ) := by
    intro m₂
    unfold law codeDist
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single m₂]
    · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt h1, ne_of_gt h2]
    · intro j _ hj; exact Finset.sum_eq_zero fun _ _ => by simp [hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlaw12 : ∀ (m₁ : Fin c.M₁) (m₂ : Fin c.M₂),
      law (codeDist c) (fun ω : Fin c.M₁ × Fin c.M₂ => (ω.1, ω.2)) (m₁, m₂) =
        1 / ((c.M₁ : ℝ) * (c.M₂ : ℝ)) := by
    intro m₁ m₂
    unfold law codeDist
    rw [Finset.sum_eq_single (m₁, m₂)]
    · simp
    · intro ω _ hω; simp [hω]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hdiv : ∀ (m₁ : Fin c.M₁) (m₂ : Fin c.M₂),
      law (codeDist c) (fun ω : Fin c.M₁ × Fin c.M₂ => (ω.1, ω.2)) (m₁, m₂) /
        law (codeDist c) Prod.snd m₂ = 1 / (c.M₁ : ℝ) := by
    intro m₁ m₂
    rw [hlaw12, hlaw2]
    field_simp [ne_of_gt h1, ne_of_gt h2]
  simp_rw [hdiv, hlaw2, negMulLog2_eq, one_div, log2_inv, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [ne_of_gt h1, ne_of_gt h2]

lemma H_cond_snd_fst_codeDist {n : ℕ} (c : BMCCode n) :
    H_cond (codeDist c) Prod.snd Prod.fst = log2 c.M₂ := by
  have hsw := H_cond_fst_snd_codeDist c.swap
  let e : Fin c.M₁ × Fin c.M₂ ≃ Fin c.swap.M₁ × Fin c.swap.M₂ := Equiv.prodComm (Fin c.M₁) (Fin c.M₂)
  have hdist : ∀ ω : Fin c.M₁ × Fin c.M₂, codeDist c.swap (e ω) = codeDist c ω := by
    intro _; simp [codeDist, BMCCode.swap, mul_comm]
  have hlaw_e : ∀ {γ : Type} [DecidableEq γ] (X : Fin c.swap.M₁ × Fin c.swap.M₂ → γ) (x : γ),
      law (codeDist c.swap) X x = law (codeDist c) (fun ω => X (e ω)) x := by
    intro γ _ X x
    unfold law
    exact (Fintype.sum_equiv e _ _ (fun ω => by rw [hdist ω])).symm
  have hH_e : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (X : Fin c.swap.M₁ × Fin c.swap.M₂ → γ),
      H (codeDist c.swap) X = H (codeDist c) (fun ω => X (e ω)) := by
    intro γ _ _ X
    unfold H; congr 1 with x; rw [hlaw_e X x]
  have heq : H_cond (codeDist c.swap) Prod.fst Prod.snd = H_cond (codeDist c) Prod.snd Prod.fst := by
    unfold H_cond; rw [hH_e, hH_e]; rfl
  rw [← heq]
  exact hsw

/-- Boundedness of per-direction rates from Fano whenever `errorProb c ≤ 1 / 2`. -/
lemma rate_le_four_of_errorProb {n : ℕ} (hn : 0 < n) (c : BMCCode n)
    (hpe : errorProb c ≤ 1 / 2) :
    rate1 n c ≤ 4 ∧ rate2 n c ≤ 4 := by
  have hP := codeDist_isProbDist c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hY_le : H (codeDist c) (fun ω => yFull c ω.1 ω.2) ≤ n := by
    have h1 := H_le_log2_card hP (fun ω => yFull c ω.1 ω.2) (by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact pow_pos (by norm_num) n)
    have hcard : log2 (Fintype.card (Fin n → Bool)) = n := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      unfold log2
      rw [Real.log_pow]
      field_simp [log_two_ne_zero]
    linarith
  have hbound : ∀ (c' : BMCCode n), errorProb c' ≤ 1 / 2 → rate1 n c' ≤ 4 := by
    intro c' hpe'
    have hP' := codeDist_isProbDist c'
    have hfano : H_cond (codeDist c') Prod.fst (fun ω => (ω.2, yFull c' ω.1 ω.2)) ≤
        h (errorProb c') + errorProb c' * log2 c'.M₁ :=
      fano_joint c'.hM₁ hP' Prod.fst Prod.snd (fun ω => yFull c' ω.1 ω.2) c'.d₁ c'.d₂
    have hI_le : I_cond (codeDist c') Prod.fst (fun ω => yFull c' ω.1 ω.2) Prod.snd ≤ n := by
      rw [I_cond_comm]
      unfold I_cond
      have h1 : H_cond (codeDist c') (fun ω => yFull c' ω.1 ω.2) Prod.snd ≤
          H (codeDist c') (fun ω => yFull c' ω.1 ω.2) := H_cond_le_H hP' _ _
      have h2 : 0 ≤ H_cond (codeDist c') (fun ω => yFull c' ω.1 ω.2) (fun ω => (ω.1, ω.2)) :=
        H_cond_nonneg hP' _ _
      have hY' : H (codeDist c') (fun ω => yFull c' ω.1 ω.2) ≤ n := by
        have hc := H_le_log2_card hP' (fun ω => yFull c' ω.1 ω.2) (by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          exact pow_pos (by norm_num) n)
        have hcard : log2 (Fintype.card (Fin n → Bool)) = n := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
          unfold log2; rw [Real.log_pow]; field_simp [log_two_ne_zero]
        linarith
      linarith
    have hH1 := H_cond_fst_snd_codeDist c'
    have hh_le : h (errorProb c') ≤ 1 := h_le_one (errorProb_nonneg c') (errorProb_le_one c')
    have hlogM_nn : 0 ≤ log2 c'.M₁ := log2_nonneg (by exact_mod_cast c'.hM₁)
    have hcomb : log2 c'.M₁ ≤ n + 1 + errorProb c' * log2 c'.M₁ := by
      have : I_cond (codeDist c') Prod.fst (fun ω => yFull c' ω.1 ω.2) Prod.snd =
          log2 c'.M₁ - H_cond (codeDist c') Prod.fst (fun ω => (yFull c' ω.1 ω.2, ω.2)) := by
        unfold I_cond; rw [hH1]
      have hcomm : H_cond (codeDist c') Prod.fst (fun ω => (yFull c' ω.1 ω.2, ω.2)) =
          H_cond (codeDist c') Prod.fst (fun ω => (ω.2, yFull c' ω.1 ω.2)) :=
        (H_cond_comp_right_equiv (codeDist c') Prod.fst _ (Equiv.prodComm _ _)).symm
      rw [hcomm] at this
      linarith
    have hhalf : (1 / 2 : ℝ) * log2 c'.M₁ ≤ n + 1 := by
      have : errorProb c' * log2 c'.M₁ ≤ (1 / 2) * log2 c'.M₁ :=
        mul_le_mul_of_nonneg_right hpe' hlogM_nn
      linarith
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold rate1
    rw [div_le_iff₀ hn_pos]
    linarith
  have hpe_sw : errorProb c.swap = errorProb c := by
    let e : Fin c.M₁ × Fin c.M₂ ≃ Fin c.swap.M₁ × Fin c.swap.M₂ :=
      { toFun := fun ω => (ω.2, ω.1), invFun := fun ω => (ω.2, ω.1),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
    unfold errorProb
    refine (Fintype.sum_equiv e _ _ fun ω => ?_).symm
    rcases ω with ⟨m₁, m₂⟩
    have hd : codeDist c.swap (m₂, m₁) = codeDist c (m₁, m₂) := by simp [codeDist, BMCCode.swap, mul_comm]
    have hy : yFull c.swap m₂ m₁ = yFull c m₁ m₂ := yFull_swap c m₁ m₂
    have hcond : (m₁ ≠ c.d₂ m₂ (yFull c m₁ m₂) ∨ m₂ ≠ c.d₁ m₁ (yFull c m₁ m₂)) ↔
        ((e (m₁, m₂)).1 ≠ c.swap.d₂ (e (m₁, m₂)).2 (yFull c.swap (e (m₁, m₂)).1 (e (m₁, m₂)).2) ∨
         (e (m₁, m₂)).2 ≠ c.swap.d₁ (e (m₁, m₂)).1 (yFull c.swap (e (m₁, m₂)).1 (e (m₁, m₂)).2)) := by
      change (m₁ ≠ c.d₂ m₂ (yFull c m₁ m₂) ∨ m₂ ≠ c.d₁ m₁ (yFull c m₁ m₂)) ↔
        (m₂ ≠ c.d₁ m₁ (yFull c.swap m₂ m₁) ∨ m₁ ≠ c.d₂ m₂ (yFull c.swap m₂ m₁))
      rw [hy]
      exact or_comm
    have hcd : codeDist c.swap (e (m₁, m₂)) = codeDist c (m₁, m₂) := hd
    rw [hcd]
    by_cases hp : m₁ ≠ c.d₂ m₂ (yFull c m₁ m₂) ∨ m₂ ≠ c.d₁ m₁ (yFull c m₁ m₂)
    · simp only [hp, hcond.mp hp, ↓reduceIte]
    · simp only [hp, mt hcond.mpr hp, ↓reduceIte]
  exact ⟨hbound c hpe, by simpa [rate1, rate2, BMCCode.swap] using hbound c.swap (hpe_sw ▸ hpe)⟩

/-- For any deterministic adaptive code of blocklength `n ≥ 1`, construct the symmetrized
    pair `(A, B) ∈ SymPair` and bound `symRate n c - δ` by `R_sym_pair_star`. -/
lemma code_symRate_le_R_sym_pair_star {n : ℕ} (hn : 0 < n) (c : BMCCode n)
    (hpe : errorProb c ≤ 1 / 2) :
    symRate n c - (h (errorProb c) + 4 * errorProb c) ≤ R_sym_pair_star := by
  classical
  have hP := codeDist_isProbDist c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- Fano in both directions
  have hrate := rate_le_four_of_errorProb hn c hpe
  have hI1_ge : n * (symRate n c - (h (errorProb c) + 4 * errorProb c)) ≤
      I_cond (codeDist c) Prod.fst (fun ω => yFull c ω.1 ω.2) Prod.snd := by
    have hfano : H_cond (codeDist c) Prod.fst (fun ω => (ω.2, yFull c ω.1 ω.2)) ≤
        h (errorProb c) + errorProb c * log2 c.M₁ :=
      fano_joint c.hM₁ hP Prod.fst Prod.snd (fun ω => yFull c ω.1 ω.2) c.d₁ c.d₂
    have hH1 := H_cond_fst_snd_codeDist c
    have hcomm : H_cond (codeDist c) Prod.fst (fun ω => (yFull c ω.1 ω.2, ω.2)) =
        H_cond (codeDist c) Prod.fst (fun ω => (ω.2, yFull c ω.1 ω.2)) :=
      (H_cond_comp_right_equiv (codeDist c) Prod.fst _ (Equiv.prodComm _ _)).symm
    have hI_eq : I_cond (codeDist c) Prod.fst (fun ω => yFull c ω.1 ω.2) Prod.snd =
        log2 c.M₁ - H_cond (codeDist c) Prod.fst (fun ω => (ω.2, yFull c ω.1 ω.2)) := by
      unfold I_cond; rw [hH1, hcomm]
    have hr1 : symRate n c ≤ rate1 n c := min_le_left _ _
    have hlogM1 : log2 c.M₁ = n * rate1 n c := by unfold rate1; field_simp [ne_of_gt hn_pos]
    have h1 : n * symRate n c ≤ log2 c.M₁ := by rw [hlogM1]; exact mul_le_mul_of_nonneg_left hr1 (le_of_lt hn_pos)
    have h2 : errorProb c * log2 c.M₁ ≤ n * (4 * errorProb c) := by
      rw [hlogM1]
      have := mul_le_mul_of_nonneg_left hrate.1 (mul_nonneg (le_of_lt hn_pos) (errorProb_nonneg c))
      nlinarith
    have h3 : h (errorProb c) ≤ n * h (errorProb c) := by
      nlinarith [h_nonneg (errorProb_nonneg c) (errorProb_le_one c)]
    linarith
  have hI2_ge : n * (symRate n c - (h (errorProb c) + 4 * errorProb c)) ≤
      I_cond (codeDist c) Prod.snd (fun ω => yFull c ω.1 ω.2) Prod.fst := by
    have hfano := fano_joint c.hM₂ hP Prod.snd Prod.fst (fun ω => yFull c ω.1 ω.2) c.d₂ c.d₁
    have hpe_comm : (∑ ω : Fin c.M₁ × Fin c.M₂,
        if ω.2 ≠ c.d₁ ω.1 (yFull c ω.1 ω.2) ∨ ω.1 ≠ c.d₂ ω.2 (yFull c ω.1 ω.2)
        then codeDist c ω else 0) = errorProb c := by
      unfold errorProb; congr 1 with ω; simp [or_comm]
    rw [hpe_comm] at hfano
    have hH2 := H_cond_snd_fst_codeDist c
    have hcomm : H_cond (codeDist c) Prod.snd (fun ω => (yFull c ω.1 ω.2, ω.1)) =
        H_cond (codeDist c) Prod.snd (fun ω => (ω.1, yFull c ω.1 ω.2)) :=
      (H_cond_comp_right_equiv (codeDist c) Prod.snd _ (Equiv.prodComm _ _)).symm
    have hI_eq : I_cond (codeDist c) Prod.snd (fun ω => yFull c ω.1 ω.2) Prod.fst =
        log2 c.M₂ - H_cond (codeDist c) Prod.snd (fun ω => (ω.1, yFull c ω.1 ω.2)) := by
      unfold I_cond; rw [hH2, hcomm]
    have hr2 : symRate n c ≤ rate2 n c := min_le_right _ _
    have hlogM2 : log2 c.M₂ = n * rate2 n c := by unfold rate2; field_simp [ne_of_gt hn_pos]
    have h1 : n * symRate n c ≤ log2 c.M₂ := by rw [hlogM2]; exact mul_le_mul_of_nonneg_left hr2 (le_of_lt hn_pos)
    have h2 : errorProb c * log2 c.M₂ ≤ n * (4 * errorProb c) := by
      rw [hlogM2]
      have := mul_le_mul_of_nonneg_left hrate.2 (mul_nonneg (le_of_lt hn_pos) (errorProb_nonneg c))
      nlinarith
    have h3 : h (errorProb c) ≤ n * h (errorProb c) := by
      nlinarith [h_nonneg (errorProb_nonneg c) (errorProb_le_one c)]
    linarith
  -- Construct the time-shared symmetrized space Ω_sym = Fin n × Bool × (Fin c.M₁ × Fin c.M₂)
  let Ωs := Fin n × Bool × (Fin c.M₁ × Fin c.M₂)
  have hΩs_sum : ∀ f : Ωs → ℝ,
      ∑ x : Ωs, f x =
        ∑ t : Fin n, (∑ ω : Fin c.M₁ × Fin c.M₂, f (t, true, ω) + ∑ ω : Fin c.M₁ × Fin c.M₂, f (t, false, ω)) := by
    intro f
    dsimp only [Ωs]
    rw [Fintype.sum_prod_type]
    congr 1 with t
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
  let Ps : Ωs → ℝ := fun x => codeDist c x.2.2 / (2 * n)
  have hPs : IsProbDist Ps := by
    refine ⟨fun x => div_nonneg (hP.nonneg x.2.2) (by positivity), ?_⟩
    rw [hΩs_sum]
    simp only [Ps, ← Finset.sum_div, hP.sum_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hn_pos]
    ring
  let As : Ωs → ℝ := fun x => if x.2.1 then B_rv c x.1 x.2.2 else A_rv c x.1 x.2.2
  let Bs : Ωs → ℝ := fun x => if x.2.1 then A_rv c x.1 x.2.2 else B_rv c x.1 x.2.2
  have hAs_mem : ∀ x : Ωs, As x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x; simp only [As]; split_ifs <;> exact condProbBool_mem_Icc hP _ _ _
  have hBs_mem : ∀ x : Ωs, Bs x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x; simp only [Bs]; split_ifs <;> exact condProbBool_mem_Icc hP _ _ _
  -- Reindex Ωs to Fin m via Fintype.equivFin
  let m := Fintype.card Ωs
  have hm : 0 < m := by
    simp only [m, Ωs, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have h1 := c.hM₁; have h2 := c.hM₂; positivity
  let eFin : Ωs ≃ Fin m := Fintype.equivFin Ωs
  let sp : SymPair :=
    { m := m, hm := hm,
      p := fun i => Ps (eFin.symm i),
      hp_nonneg := fun i => hPs.nonneg (eFin.symm i),
      hp_sum := by rw [Fintype.sum_equiv eFin.symm _ _ (fun _ => rfl)]; exact hPs.sum_eq_one,
      a := fun i => As (eFin.symm i),
      b := fun i => Bs (eFin.symm i),
      ha := fun i => hAs_mem (eFin.symm i),
      hb := fun i => hBs_mem (eFin.symm i),
      sym := fun x y => by
        rw [Fintype.sum_equiv eFin.symm _ (fun z : Ωs => if As z = x ∧ Bs z = y then Ps z else 0) (fun _ => rfl)]
        rw [Fintype.sum_equiv eFin.symm _ (fun z : Ωs => if Bs z = x ∧ As z = y then Ps z else 0) (fun _ => rfl)]
        let flip : Ωs ≃ Ωs :=
          { toFun := fun z => (z.1, !z.2.1, z.2.2)
            invFun := fun z => (z.1, !z.2.1, z.2.2)
            left_inv := fun ⟨_, b, _⟩ => by cases b <;> rfl
            right_inv := fun ⟨_, b, _⟩ => by cases b <;> rfl }
        refine Fintype.sum_equiv flip _ _ fun z => ?_
        rcases z with ⟨t, s, ω⟩
        have hPeq : Ps (flip (t, s, ω)) = Ps (t, s, ω) := rfl
        have hAeq : As (flip (t, s, ω)) = Bs (t, s, ω) := by cases s <;> rfl
        have hBeq : Bs (flip (t, s, ω)) = As (t, s, ω) := by cases s <;> rfl
        simp [hPeq, hAeq, hBeq] }
  -- Bound 1: symRate - δ ≤ E[h(B)]
  have hB_ent : symRate n c - (h (errorProb c) + 4 * errorProb c) ≤
      ∑ i : Fin sp.m, sp.p i * h (sp.b i) := by
    have havg : symRate n c - (h (errorProb c) + 4 * errorProb c) ≤
        (I_cond (codeDist c) Prod.snd (fun ω => yFull c ω.1 ω.2) Prod.fst +
         I_cond (codeDist c) Prod.fst (fun ω => yFull c ω.1 ω.2) Prod.snd) / (2 * n) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
      linarith
    have h43 : (I_cond (codeDist c) Prod.snd (fun ω => yFull c ω.1 ω.2) Prod.fst +
        I_cond (codeDist c) Prod.fst (fun ω => yFull c ω.1 ω.2) Prod.snd) / (2 * n) ≤
        ∑ x : Ωs, Ps x * h (Bs x) := by
      have hsum : ∑ x : Ωs, Ps x * h (Bs x) =
          ((∑ t : Fin n, ∑ ω : Fin c.M₁ × Fin c.M₂, codeDist c ω * h (B_rv c t ω)) +
           (∑ t : Fin n, ∑ ω : Fin c.M₁ × Fin c.M₂, codeDist c ω * h (A_rv c t ω))) / (2 * n) := by
        rw [hΩs_sum]
        simp only [Ps, Bs, Bool.false_eq_true, ↓reduceIte, div_mul_eq_mul_div, ← Finset.sum_div,
          Finset.sum_add_distrib]
        ring
      rw [hsum]
      exact div_le_div_of_nonneg_right (add_le_add (lemma_4_3_in_2 c) (lemma_4_3_in_1 c)) (by positivity)
    have heq : ∑ i : Fin sp.m, sp.p i * h (sp.b i) = ∑ x : Ωs, Ps x * h (Bs x) :=
      Fintype.sum_equiv eFin.symm _ _ (fun _ => rfl)
    linarith
  -- Bound 2: symRate - δ ≤ E[B * h(E[A | B])] using cond_jensen_bh to drop (T, S)
  have hBhEA : symRate n c - (h (errorProb c) + 4 * errorProb c) ≤
      ∑ i : Fin sp.m, sp.p i * sp.b i * h (condExp sp.p sp.a sp.b (sp.b i)) := by
    have havg : symRate n c - (h (errorProb c) + 4 * errorProb c) ≤
        (I_cond (codeDist c) Prod.fst (fun ω => yFull c ω.1 ω.2) Prod.snd +
         I_cond (codeDist c) Prod.snd (fun ω => yFull c ω.1 ω.2) Prod.fst) / (2 * n) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
      linarith
    -- Define Z_ts : Ωs → Fin n × Bool × ℝ (finite image since Ωs is finite; package into subtype!)
    let Zts : Ωs → Fin n × Bool × { v : ℝ // v ∈ Finset.univ.image Bs } :=
      fun x => (x.1, x.2.1, ⟨Bs x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
    let φ : Fin n × Bool × { v : ℝ // v ∈ Finset.univ.image Bs } → ℝ := fun z => z.2.2.1
    have hφ : ∀ z, φ z ∈ Set.Icc (0 : ℝ) 1 := by
      intro z
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp z.2.2.2
      dsimp only [φ]
      rw [← hx]
      exact hBs_mem x
    have hjens := cond_jensen_bh hPs As hAs_mem Zts φ hφ
    -- Identify the conditioned sum over (t, s, B) with the average of Lemma 4.3(1) and mirror
    have hcond_false : ∀ (t : Fin n) (ω : Fin c.M₁ × Fin c.M₂),
        condExp Ps As Zts (Zts (t, false, ω)) =
          condExp (codeDist c) (A_rv c t) (B_rv c t) (B_rv c t ω) := by
      intro t ω
      unfold condExp law
      have hden : (∑ x : Ωs, if Zts x = Zts (t, false, ω) then Ps x else 0) =
          (∑ ω' : Fin c.M₁ × Fin c.M₂, if B_rv c t ω' = B_rv c t ω then codeDist c ω' else 0) / (2 * n) := by
        rw [hΩs_sum, Finset.sum_eq_single t]
        · have htrue0 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if Zts (t, true, ω') = Zts (t, false, ω) then Ps (t, true, ω') else 0) = 0 :=
            Finset.sum_eq_zero fun ω' _ => by simp [Zts]
          rw [htrue0, zero_add]
          simp only [Zts, Bs, Ps, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and, Subtype.mk.injEq]
          rw [Finset.sum_div]
          congr 1 with ω'; split_ifs <;> simp
        · intro t' _ ht'
          have h1 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if Zts (t', true, ω') = Zts (t, false, ω) then Ps (t', true, ω') else 0) = 0 :=
            Finset.sum_eq_zero fun ω' _ => by simp [Zts, ht']
          have h2 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if Zts (t', false, ω') = Zts (t, false, ω) then Ps (t', false, ω') else 0) = 0 :=
            Finset.sum_eq_zero fun ω' _ => by simp [Zts, ht']
          rw [h1, h2, add_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hnum : (∑ x : Ωs, if Zts x = Zts (t, false, ω) then Ps x * As x else 0) =
          (∑ ω' : Fin c.M₁ × Fin c.M₂, if B_rv c t ω' = B_rv c t ω then codeDist c ω' * A_rv c t ω' else 0) / (2 * n) := by
        rw [hΩs_sum, Finset.sum_eq_single t]
        · have htrue0 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if Zts (t, true, ω') = Zts (t, false, ω) then Ps (t, true, ω') * As (t, true, ω') else 0) = 0 :=
            Finset.sum_eq_zero fun ω' _ => by simp [Zts]
          rw [htrue0, zero_add]
          simp only [Zts, Bs, As, Ps, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and, Subtype.mk.injEq]
          rw [Finset.sum_div]
          congr 1 with ω'; split_ifs <;> ring
        · intro t' _ ht'
          have h1 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if Zts (t', true, ω') = Zts (t, false, ω) then Ps (t', true, ω') * As (t', true, ω') else 0) = 0 :=
            Finset.sum_eq_zero fun ω' _ => by simp [Zts, ht']
          have h2 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if Zts (t', false, ω') = Zts (t, false, ω) then Ps (t', false, ω') * As (t', false, ω') else 0) = 0 :=
            Finset.sum_eq_zero fun ω' _ => by simp [Zts, ht']
          rw [h1, h2, add_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hden, hnum]
      have h2n : (2 * (n : ℝ)) ≠ 0 := by positivity
      by_cases h0 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if B_rv c t ω' = B_rv c t ω then codeDist c ω' else 0) = 0
      · simp [h0]
      · have h0' : (∑ ω' : Fin c.M₁ × Fin c.M₂, if B_rv c t ω' = B_rv c t ω then codeDist c ω' else 0) / (2 * n) ≠ 0 :=
          div_ne_zero h0 h2n
        simp only [h0, h0', ↓reduceIte]
        field_simp [h0, h2n]
    have hcond_true : ∀ (t : Fin n) (ω : Fin c.M₁ × Fin c.M₂),
        condExp Ps As Zts (Zts (t, true, ω)) =
          condExp (codeDist c) (B_rv c t) (A_rv c t) (A_rv c t ω) := by
      intro t ω
      unfold condExp law
      have hden : (∑ x : Ωs, if Zts x = Zts (t, true, ω) then Ps x else 0) =
          (∑ ω' : Fin c.M₁ × Fin c.M₂, if A_rv c t ω' = A_rv c t ω then codeDist c ω' else 0) / (2 * n) := by
        rw [hΩs_sum, Finset.sum_eq_single t]
        · have hfalse0 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if Zts (t, false, ω') = Zts (t, true, ω) then Ps (t, false, ω') else 0) = 0 :=
            Finset.sum_eq_zero fun ω' _ => by simp [Zts]
          rw [hfalse0, add_zero]
          simp only [Zts, Bs, Ps, ↓reduceIte, Prod.mk.injEq, true_and, Subtype.mk.injEq]
          rw [Finset.sum_div]
          congr 1 with ω'; split_ifs <;> simp
        · intro t' _ ht'
          have h1 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if Zts (t', true, ω') = Zts (t, true, ω) then Ps (t', true, ω') else 0) = 0 :=
            Finset.sum_eq_zero fun ω' _ => by simp [Zts, ht']
          have h2 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if Zts (t', false, ω') = Zts (t, true, ω) then Ps (t', false, ω') else 0) = 0 :=
            Finset.sum_eq_zero fun ω' _ => by simp [Zts, ht']
          rw [h1, h2, add_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hnum : (∑ x : Ωs, if Zts x = Zts (t, true, ω) then Ps x * As x else 0) =
          (∑ ω' : Fin c.M₁ × Fin c.M₂, if A_rv c t ω' = A_rv c t ω then codeDist c ω' * B_rv c t ω' else 0) / (2 * n) := by
        rw [hΩs_sum, Finset.sum_eq_single t]
        · have hfalse0 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if Zts (t, false, ω') = Zts (t, true, ω) then Ps (t, false, ω') * As (t, false, ω') else 0) = 0 :=
            Finset.sum_eq_zero fun ω' _ => by simp [Zts]
          rw [hfalse0, add_zero]
          simp only [Zts, Bs, As, Ps, ↓reduceIte, Prod.mk.injEq, true_and, Subtype.mk.injEq]
          rw [Finset.sum_div]
          congr 1 with ω'; split_ifs <;> ring
        · intro t' _ ht'
          have h1 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if Zts (t', true, ω') = Zts (t, true, ω) then Ps (t', true, ω') * As (t', true, ω') else 0) = 0 :=
            Finset.sum_eq_zero fun ω' _ => by simp [Zts, ht']
          have h2 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if Zts (t', false, ω') = Zts (t, true, ω) then Ps (t', false, ω') * As (t', false, ω') else 0) = 0 :=
            Finset.sum_eq_zero fun ω' _ => by simp [Zts, ht']
          rw [h1, h2, add_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hden, hnum]
      have h2n : (2 * (n : ℝ)) ≠ 0 := by positivity
      by_cases h0 : (∑ ω' : Fin c.M₁ × Fin c.M₂, if A_rv c t ω' = A_rv c t ω then codeDist c ω' else 0) = 0
      · simp [h0]
      · have h0' : (∑ ω' : Fin c.M₁ × Fin c.M₂, if A_rv c t ω' = A_rv c t ω then codeDist c ω' else 0) / (2 * n) ≠ 0 :=
          div_ne_zero h0 h2n
        simp only [h0, h0', ↓reduceIte]
        field_simp [h0, h2n]
    have hsum_ts : ∑ x : Ωs, Ps x * Bs x * h (condExp Ps As Zts (Zts x)) =
        ((∑ t : Fin n, ∑ ω : Fin c.M₁ × Fin c.M₂,
            codeDist c ω * B_rv c t ω * h (condExp (codeDist c) (A_rv c t) (B_rv c t) (B_rv c t ω))) +
         (∑ t : Fin n, ∑ ω : Fin c.M₁ × Fin c.M₂,
            codeDist c ω * A_rv c t ω * h (condExp (codeDist c) (B_rv c t) (A_rv c t) (A_rv c t ω)))) / (2 * n) := by
      rw [hΩs_sum]
      simp_rw [hcond_false, hcond_true]
      simp only [Ps, Bs, Bool.false_eq_true, ↓reduceIte]
      have hdiv : ∀ (a b c : ℝ), a / (2 * n) * b * c = (a * b * c) / (2 * n) := fun a b c => by ring
      simp_rw [hdiv, ← Finset.sum_div]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      ring
    have h43 : (I_cond (codeDist c) Prod.fst (fun ω => yFull c ω.1 ω.2) Prod.snd +
        I_cond (codeDist c) Prod.snd (fun ω => yFull c ω.1 ω.2) Prod.fst) / (2 * n) ≤
        ∑ x : Ωs, Ps x * Bs x * h (condExp Ps As Zts (Zts x)) := by
      rw [hsum_ts]
      exact div_le_div_of_nonneg_right (add_le_add (lemma_4_3_out_1 c) (lemma_4_3_out_2 c)) (by positivity)
    have hsp_eq : ∑ i : Fin sp.m, sp.p i * sp.b i * h (condExp sp.p sp.a sp.b (sp.b i)) =
        ∑ x : Ωs, Ps x * Bs x * h (condExp Ps As Bs (Bs x)) := by
      refine Fintype.sum_equiv eFin.symm _ _ fun i => ?_
      have hce : condExp sp.p sp.a sp.b (Bs (eFin.symm i)) = condExp Ps As Bs (Bs (eFin.symm i)) := by
        unfold condExp law
        have h1 : (∑ j : Fin sp.m, if sp.b j = Bs (eFin.symm i) then sp.p j else 0) =
            ∑ x : Ωs, if Bs x = Bs (eFin.symm i) then Ps x else 0 :=
          Fintype.sum_equiv eFin.symm _ _ (fun _ => rfl)
        have h2 : (∑ j : Fin sp.m, if sp.b j = Bs (eFin.symm i) then sp.p j * sp.a j else 0) =
            ∑ x : Ωs, if Bs x = Bs (eFin.symm i) then Ps x * As x else 0 :=
          Fintype.sum_equiv eFin.symm _ _ (fun _ => rfl)
        simp only [sp] at h1 h2 ⊢
        rw [h1, h2]
      simp only [sp] at hce ⊢
      rw [hce]
    have hjens' : ∑ x : Ωs, Ps x * Bs x * h (condExp Ps As Zts (Zts x)) ≤
        ∑ x : Ωs, Ps x * Bs x * h (condExp Ps As Bs (Bs x)) := hjens
    linarith
  have hle_obj : symRate n c - (h (errorProb c) + 4 * errorProb c) ≤ symPairObj sp :=
    le_min hB_ent hBhEA
  exact le_trans hle_obj (le_csSup bddAbove_range_symPairObj ⟨sp, rfl⟩)

/-- Theorem 2 (Primal Converse): `C_sym ≤ R_sym_pair_star`. -/
theorem C_sym_le_R_sym_pair_star : C_sym ≤ R_sym_pair_star := by
  refine csSup_le ⟨0, achievableSymRate_zero⟩ ?_
  intro R hR
  obtain ⟨_, codes, hcodes⟩ := hR
  -- Show R ≤ R_sym_pair_star + δ for every δ > 0
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  -- Use continuity of h at 0 to pick ε ∈ (0, min (δ/3) (1/2)) with h(p) ≤ δ/3 for p ∈ [0, ε]
  have hcont : Filter.Tendsto h (nhds 0) (nhds 0) := by
    simpa [h_zero] using (continuous_h.continuousAt (x := 0)).tendsto
  rw [Metric.tendsto_nhds_nhds] at hcont
  obtain ⟨η, hη_pos, hη⟩ := hcont (δ / 3) (by linarith)
  let ε := min (min (δ / 15) (1 / 2)) (η / 2)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := hcodes ε hε_pos
  let n := max N 1
  have hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  obtain ⟨hrate, hpe⟩ := hN n hn (le_max_left N 1)
  have hpe_half : errorProb (codes n hn) ≤ 1 / 2 :=
    le_trans hpe (le_trans (min_le_left _ _) (min_le_right _ _))
  have hbound := code_symRate_le_R_sym_pair_star hn (codes n hn) hpe_half
  have hdist : dist (errorProb (codes n hn)) 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (errorProb_nonneg _)]
    have hε_lt : ε < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    linarith
  have hh_small : h (errorProb (codes n hn)) ≤ δ / 3 := by
    have hlt := hη hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h_nonneg (errorProb_nonneg _) (errorProb_le_one _))] at hlt
    linarith
  have hε_le : ε ≤ δ / 15 := le_trans (min_le_left _ _) (min_le_left _ _)
  linarith

/-! ### Theorem 2 (Lagrange Duality) -/

noncomputable def E_lam (lam b c_val : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ a_hat ∈ Set.Icc (0 : ℝ) 1, v = (1 - lam) * b * h a_hat - c_val * a_hat }

lemma bddAbove_E_lam_set (lam b c_val : ℝ) :
    BddAbove { v : ℝ | ∃ a_hat ∈ Set.Icc (0 : ℝ) 1, v = (1 - lam) * b * h a_hat - c_val * a_hat } := by
  refine ⟨|(1 - lam) * b| + |c_val|, ?_⟩
  rintro v ⟨a_hat, ha, rfl⟩
  have hh0 := h_nonneg ha.1 ha.2
  have hh1 := h_le_one ha.1 ha.2
  have h1 : (1 - lam) * b * h a_hat ≤ |(1 - lam) * b| := by
    calc (1 - lam) * b * h a_hat
      _ ≤ |(1 - lam) * b| * h a_hat := mul_le_mul_of_nonneg_right (le_abs_self _) hh0
      _ ≤ |(1 - lam) * b| * 1 := mul_le_mul_of_nonneg_left hh1 (abs_nonneg _)
      _ = |(1 - lam) * b| := mul_one _
  have h2 : -c_val * a_hat ≤ |c_val| := by
    calc -c_val * a_hat
      _ ≤ |c_val| * a_hat := mul_le_mul_of_nonneg_right (neg_le_abs c_val) ha.1
      _ ≤ |c_val| * 1 := mul_le_mul_of_nonneg_left ha.2 (abs_nonneg _)
      _ = |c_val| := mul_one _
  linarith

lemma le_E_lam (lam b c_val : ℝ) {a_hat : ℝ} (ha : a_hat ∈ Set.Icc (0 : ℝ) 1) :
    (1 - lam) * b * h a_hat - c_val * a_hat ≤ E_lam lam b c_val :=
  le_csSup (bddAbove_E_lam_set lam b c_val) ⟨a_hat, ha, rfl⟩

noncomputable def Phi (lam : ℝ) (c : ℝ → ℝ) (a b : ℝ) : ℝ :=
  lam * h b + c b * a + E_lam lam b (c b)

noncomputable def S_sym (lam : ℝ) (c : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (Phi lam c a b + Phi lam c b a) / 2

lemma S_sym_comm (lam : ℝ) (c : ℝ → ℝ) (a b : ℝ) : S_sym lam c a b = S_sym lam c b a := by
  unfold S_sym; ring

/-- Theorem 2 (Lagrange Duality): For any `lam ∈ [0, 1]` and `c : ℝ → ℝ`,
    if `S_sym lam c a b ≤ M` for all `a, b ∈ [0, 1]`, then `R_sym_pair_star ≤ M`. -/
theorem R_sym_pair_star_le_dual (lam : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ → ℝ) (M : ℝ)
    (hM : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, S_sym lam c a b ≤ M) :
    R_sym_pair_star ≤ M := by
  classical
  have hne : (Set.range symPairObj).Nonempty := by
    let sp0 : SymPair :=
      { m := 1, hm := Nat.one_pos, p := fun _ => 1,
        hp_nonneg := fun _ => zero_le_one, hp_sum := by simp,
        a := fun _ => 0, b := fun _ => 0,
        ha := fun _ => ⟨le_rfl, zero_le_one⟩, hb := fun _ => ⟨le_rfl, zero_le_one⟩,
        sym := fun _ _ => rfl }
    exact ⟨symPairObj sp0, ⟨sp0, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨sp, rfl⟩
  have hP := sp.isProbDist
  -- Convex combination min(X, Y) ≤ lam * X + (1 - lam) * Y
  have hmin : symPairObj sp ≤
      lam * (∑ i : Fin sp.m, sp.p i * h (sp.b i)) +
      (1 - lam) * (∑ i : Fin sp.m, sp.p i * sp.b i * h (condExp sp.p sp.a sp.b (sp.b i))) := by
    unfold symPairObj
    have h1 := mul_le_mul_of_nonneg_left (min_le_left
      (∑ i : Fin sp.m, sp.p i * h (sp.b i))
      (∑ i : Fin sp.m, sp.p i * sp.b i * h (condExp sp.p sp.a sp.b (sp.b i)))) hlam.1
    have h2 := mul_le_mul_of_nonneg_left (min_le_right
      (∑ i : Fin sp.m, sp.p i * h (sp.b i))
      (∑ i : Fin sp.m, sp.p i * sp.b i * h (condExp sp.p sp.a sp.b (sp.b i)))) (sub_nonneg.mpr hlam.2)
    linarith
  -- Orthogonality identity: E[c(B) * (A - E[A | B])] = 0
  have horth : (∑ i : Fin sp.m, sp.p i * c (sp.b i) * (sp.a i - condExp sp.p sp.a sp.b (sp.b i))) = 0 := by
    let imgB := Finset.univ.image sp.b
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := imgB) (g := sp.b)
      (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hrew : ∀ i ∈ Finset.univ.filter (fun i => sp.b i = b),
        sp.p i * c (sp.b i) * (sp.a i - condExp sp.p sp.a sp.b (sp.b i)) =
          c b * (sp.p i * sp.a i - sp.p i * condExp sp.p sp.a sp.b b) := by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hlaw : (∑ i ∈ Finset.univ.filter (fun i => sp.b i = b), sp.p i) = law sp.p sp.b b := by
      unfold law; rw [Finset.sum_filter]
    have hnum : (∑ i ∈ Finset.univ.filter (fun i => sp.b i = b), sp.p i * sp.a i) =
        ∑ i : Fin sp.m, if sp.b i = b then sp.p i * sp.a i else 0 := by
      rw [Finset.sum_filter]
    rw [hlaw, hnum]
    by_cases hpb : law sp.p sp.b b = 0
    · have hnum0 : (∑ i : Fin sp.m, if sp.b i = b then sp.p i * sp.a i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hbi
        · have hpi0 : sp.p i = 0 := by
            have hle : sp.p i ≤ law sp.p sp.b b := by
              unfold law
              have ht : (if sp.b i = b then sp.p i else 0) = sp.p i := by simp [hbi]
              rw [← ht]
              exact Finset.single_le_sum (f := fun j => if sp.b j = b then sp.p j else 0)
                (fun j _ => by split_ifs; exact sp.hp_nonneg j; exact le_rfl) (Finset.mem_univ i)
            exact le_antisymm (hpb ▸ hle) (sp.hp_nonneg i)
          simp [hpi0]
        · rfl
      rw [hnum0, hpb]; ring
    · unfold condExp
      simp only [hpb, ↓reduceIte]
      field_simp [hpb]
      ring
  -- Combine into E[Phi(A, B)]
  have hle_phi : lam * (∑ i : Fin sp.m, sp.p i * h (sp.b i)) +
      (1 - lam) * (∑ i : Fin sp.m, sp.p i * sp.b i * h (condExp sp.p sp.a sp.b (sp.b i))) ≤
      ∑ i : Fin sp.m, sp.p i * Phi lam c (sp.a i) (sp.b i) := by
    have hcomb : lam * (∑ i : Fin sp.m, sp.p i * h (sp.b i)) +
        (1 - lam) * (∑ i : Fin sp.m, sp.p i * sp.b i * h (condExp sp.p sp.a sp.b (sp.b i))) =
        ∑ i : Fin sp.m, sp.p i * (lam * h (sp.b i) + c (sp.b i) * sp.a i +
          ((1 - lam) * sp.b i * h (condExp sp.p sp.a sp.b (sp.b i)) -
            c (sp.b i) * condExp sp.p sp.a sp.b (sp.b i))) := by
      have h0 := horth
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      have hsub : (∑ i : Fin sp.m, (lam * (sp.p i * h (sp.b i)) +
            (1 - lam) * (sp.p i * sp.b i * h (condExp sp.p sp.a sp.b (sp.b i))))) +
          (∑ i : Fin sp.m, sp.p i * c (sp.b i) * (sp.a i - condExp sp.p sp.a sp.b (sp.b i))) =
          ∑ i : Fin sp.m, sp.p i * (lam * h (sp.b i) + c (sp.b i) * sp.a i +
            ((1 - lam) * sp.b i * h (condExp sp.p sp.a sp.b (sp.b i)) -
              c (sp.b i) * condExp sp.p sp.a sp.b (sp.b i))) := by
        rw [← Finset.sum_add_distrib]
        congr 1 with i; ring
      linarith
    rw [hcomb]
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (sp.hp_nonneg i)
    unfold Phi
    have hce_mem : condExp sp.p sp.a sp.b (sp.b i) ∈ Set.Icc (0 : ℝ) 1 := by
      unfold condExp
      split_ifs with hz
      · exact ⟨le_rfl, zero_le_one⟩
      · have hz_pos : 0 < law sp.p sp.b (sp.b i) :=
          lt_of_le_of_ne (law_nonneg hP sp.b (sp.b i)) (Ne.symm hz)
        refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => by
            split_ifs; exact mul_nonneg (sp.hp_nonneg j) (sp.ha j).1; exact le_rfl) (le_of_lt hz_pos),
          (div_le_one hz_pos).mpr ?_⟩
        unfold law
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact mul_le_of_le_one_right (sp.hp_nonneg j) (sp.ha j).2
        · exact le_rfl
    have hE := le_E_lam lam (sp.b i) (c (sp.b i)) hce_mem
    linarith
  -- Symmetry E[Phi(A, B)] = E[Phi(B, A)]
  have hsym_phi : (∑ i : Fin sp.m, sp.p i * Phi lam c (sp.a i) (sp.b i)) =
      ∑ i : Fin sp.m, sp.p i * Phi lam c (sp.b i) (sp.a i) := by
    let imgAB := Finset.univ.image (fun i : Fin sp.m => (sp.a i, sp.b i)) ∪
                 Finset.univ.image (fun i : Fin sp.m => (sp.b i, sp.a i))
    have hL : (∑ i : Fin sp.m, sp.p i * Phi lam c (sp.a i) (sp.b i)) =
        ∑ q ∈ imgAB, (∑ i : Fin sp.m, if sp.a i = q.1 ∧ sp.b i = q.2 then sp.p i else 0) *
          Phi lam c q.1 q.2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := imgAB)
        (g := fun i => (sp.a i, sp.b i))
        (fun i _ => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))]
      congr 1 with q
      have hrew : ∀ i ∈ Finset.univ.filter (fun i => (sp.a i, sp.b i) = q),
          sp.p i * Phi lam c (sp.a i) (sp.b i) = sp.p i * Phi lam c q.1 q.2 := by
        intro i hi
        have hq := (Finset.mem_filter.mp hi).2
        rw [← (Prod.mk.inj hq).1, ← (Prod.mk.inj hq).2]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, Finset.sum_filter]
      congr 1; congr 1 with i; simp [Prod.ext_iff]
    have hR : (∑ i : Fin sp.m, sp.p i * Phi lam c (sp.b i) (sp.a i)) =
        ∑ q ∈ imgAB, (∑ i : Fin sp.m, if sp.b i = q.1 ∧ sp.a i = q.2 then sp.p i else 0) *
          Phi lam c q.1 q.2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := imgAB)
        (g := fun i => (sp.b i, sp.a i))
        (fun i _ => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))]
      congr 1 with q
      have hrew : ∀ i ∈ Finset.univ.filter (fun i => (sp.b i, sp.a i) = q),
          sp.p i * Phi lam c (sp.b i) (sp.a i) = sp.p i * Phi lam c q.1 q.2 := by
        intro i hi
        have hq := (Finset.mem_filter.mp hi).2
        rw [← (Prod.mk.inj hq).1, ← (Prod.mk.inj hq).2]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, Finset.sum_filter]
      congr 1; congr 1 with i; simp [Prod.ext_iff]
    rw [hL, hR]
    congr 1 with q
    rw [sp.sym q.1 q.2]
  have hS : (∑ i : Fin sp.m, sp.p i * Phi lam c (sp.a i) (sp.b i)) =
      ∑ i : Fin sp.m, sp.p i * S_sym lam c (sp.a i) (sp.b i) := by
    have hadd : 2 * (∑ i : Fin sp.m, sp.p i * Phi lam c (sp.a i) (sp.b i)) =
        (∑ i : Fin sp.m, sp.p i * Phi lam c (sp.a i) (sp.b i)) +
        (∑ i : Fin sp.m, sp.p i * Phi lam c (sp.b i) (sp.a i)) := by linarith
    rw [← Finset.sum_add_distrib] at hadd
    have h2 : (∑ i : Fin sp.m, (sp.p i * Phi lam c (sp.a i) (sp.b i) +
          sp.p i * Phi lam c (sp.b i) (sp.a i))) =
        2 * ∑ i : Fin sp.m, sp.p i * S_sym lam c (sp.a i) (sp.b i) := by
      rw [Finset.mul_sum]; congr 1 with i; unfold S_sym; ring
    linarith
  have hle_M : ∑ i : Fin sp.m, sp.p i * S_sym lam c (sp.a i) (sp.b i) ≤ M := by
    calc
      ∑ i : Fin sp.m, sp.p i * S_sym lam c (sp.a i) (sp.b i)
        ≤ ∑ i : Fin sp.m, sp.p i * M :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hM _ (sp.ha i) _ (sp.hb i)) (sp.hp_nonneg i)
      _ = M := by rw [← Finset.sum_mul, sp.hp_sum, one_mul]
  linarith

/-!
================================================================================
SECTION 5: Certified Pure-Nat Exponential / Log₂ Engine & Theorem 1A
  (`64628315 / 100000000 < R_ZBS_star`)
================================================================================
-/

def D_scale : Nat := 100000000000000
def LN2_LO_NUM : Nat := 69314718055000
def LN2_HI_NUM : Nat := 69314718057000

lemma D_scale_pos : (0 : ℝ) < D_scale := by norm_num [D_scale]

def exp32LoLoop (D : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, s => s
  | fuel + 1, j, yN, t, s =>
    let t' := (t * yN) / (j * D)
    exp32LoLoop D fuel (j + 1) yN t' (s + t')

def sqFloor (D a : Nat) : Nat := (a * a) / D

def exp32LoScaled (yN : Nat) : Nat :=
  let s0 := exp32LoLoop D_scale 11 1 yN D_scale D_scale
  sqFloor D_scale (sqFloor D_scale (sqFloor D_scale (sqFloor D_scale (sqFloor D_scale s0))))

lemma exp32LoLoop_le (D : Nat) (hD_nat : 0 < D) :
    ∀ (fuel j yN t s : Nat) (y : ℝ),
      1 ≤ j → 0 ≤ y → (yN : ℝ) / D ≤ y →
      (t : ℝ) / D ≤ y ^ (j - 1) / (j - 1).factorial →
      (s : ℝ) / D ≤ ∑ i ∈ Finset.range j, y ^ i / i.factorial →
      (exp32LoLoop D fuel j yN t s : ℝ) / D ≤
        ∑ i ∈ Finset.range (j + fuel), y ^ i / i.factorial
  | 0, j, _, _, s, y, _, _, _, _, hs => by
    change (s : ℝ) / D ≤ ∑ i ∈ Finset.range (j + 0), y ^ i / i.factorial
    rw [Nat.add_zero]
    exact hs
  | fuel + 1, j, yN, t, s, y, hj, hy0, hyN, ht, hs => by
    have hD : (0 : ℝ) < D := Nat.cast_pos.mpr hD_nat
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    let t' := (t * yN) / (j * D)
    have ht'_nat : t' * (j * D) ≤ t * yN := Nat.div_mul_le_self (t * yN) (j * D)
    have ht'_real : (t' : ℝ) * ((j : ℝ) * D) ≤ (t : ℝ) * yN := by exact_mod_cast ht'_nat
    have ht'_div : (t' : ℝ) / D ≤ ((t : ℝ) / D) * ((yN : ℝ) / D) / j := by
      have h1 : (t' : ℝ) / D = (t' : ℝ) * ((j : ℝ) * D) / ((j : ℝ) * D * D) := by
        field_simp [ne_of_gt hD, ne_of_gt hj_pos]
      have h2 : ((t : ℝ) / D) * ((yN : ℝ) / D) / j =
          ((t : ℝ) * yN) / ((j : ℝ) * D * D) := by
        field_simp [ne_of_gt hD, ne_of_gt hj_pos]
      rw [h1, h2]
      exact div_le_div_of_nonneg_right ht'_real (by positivity)
    have ht'_bound : (t' : ℝ) / D ≤ y ^ j / j.factorial := by
      have hprod : ((t : ℝ) / D) * ((yN : ℝ) / D) ≤
          (y ^ (j - 1) / (j - 1).factorial) * y :=
        mul_le_mul ht hyN (by positivity) (by positivity)
      have hdiv : ((t : ℝ) / D) * ((yN : ℝ) / D) / j ≤
          (y ^ (j - 1) / (j - 1).factorial) * y / j :=
        div_le_div_of_nonneg_right hprod (le_of_lt hj_pos)
      have hfact : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        have hsucc : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
        conv_lhs => rw [hsucc, Nat.factorial_succ]
        rw [Nat.cast_mul, ← hsucc]
      have hpow : y ^ j = y ^ (j - 1) * y := by
        have hsucc : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
        conv_lhs => rw [hsucc, pow_succ]
      have heq : (y ^ (j - 1) / (j - 1).factorial) * y / j = y ^ j / j.factorial := by
        have hfpos : (0 : ℝ) < (j - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [hpow, hfact]
        field_simp [ne_of_gt hj_pos, ne_of_gt hfpos]
      linarith
    have hs'_bound : ((s + t' : Nat) : ℝ) / D ≤ ∑ i ∈ Finset.range (j + 1), y ^ i / i.factorial := by
      rw [Nat.cast_add, add_div, Finset.sum_range_succ]
      linarith
    have hrec := exp32LoLoop_le D hD_nat fuel (j + 1) yN t' (s + t') y (by omega) hy0 hyN
      (by rwa [Nat.add_sub_cancel]) hs'_bound
    have hidx : j + 1 + fuel = j + (fuel + 1) := by omega
    rw [hidx] at hrec
    exact hrec

lemma sqFloor_le {D a : Nat} (hD_nat : 0 < D) {r : ℝ} (hr : 0 ≤ r) (ha : (a : ℝ) / D ≤ r) :
    (sqFloor D a : ℝ) / D ≤ r ^ 2 := by
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr hD_nat
  have hnat : sqFloor D a * D ≤ a * a := Nat.div_mul_le_self (a * a) D
  have hreal : (sqFloor D a : ℝ) * D ≤ (a : ℝ) * a := by exact_mod_cast hnat
  have h1 : (sqFloor D a : ℝ) / D ≤ ((a : ℝ) / D) ^ 2 := by
    have heq1 : (sqFloor D a : ℝ) / D = (sqFloor D a : ℝ) * D / (D * D) := by
      field_simp [ne_of_gt hD]
    have heq2 : ((a : ℝ) / D) ^ 2 = (a : ℝ) * a / (D * D) := by
      field_simp [ne_of_gt hD]
    rw [heq1, heq2]
    exact div_le_div_of_nonneg_right hreal (by positivity)
  have h2 : ((a : ℝ) / D) ^ 2 ≤ r ^ 2 :=
    sq_le_sq' (by linarith [div_nonneg (Nat.cast_nonneg a) (le_of_lt hD)]) ha
  linarith

lemma exp32LoScaled_le_exp {yN : Nat} {y : ℝ} (hy0 : 0 ≤ y) (hyN : (yN : ℝ) / D_scale ≤ y) :
    (exp32LoScaled yN : ℝ) / D_scale ≤ Real.exp (32 * y) := by
  have hD_nat : 0 < D_scale := by norm_num [D_scale]
  have hD : (0 : ℝ) < D_scale := D_scale_pos
  have hs0 : (exp32LoLoop D_scale 11 1 yN D_scale D_scale : ℝ) / D_scale ≤ Real.exp y := by
    have hloop := exp32LoLoop_le D_scale hD_nat 11 1 yN D_scale D_scale y le_rfl hy0 hyN
      (by simp [div_self (ne_of_gt hD)])
      (by simp [div_self (ne_of_gt hD)])
    exact le_trans hloop (Real.sum_le_exp_of_nonneg hy0 12)
  have h1 := sqFloor_le hD_nat (le_of_lt (Real.exp_pos y)) hs0
  have h2 := sqFloor_le hD_nat (by positivity) h1
  have h3 := sqFloor_le hD_nat (by positivity) h2
  have h4 := sqFloor_le hD_nat (by positivity) h3
  have h5 := sqFloor_le hD_nat (by positivity) h4
  have hexp : (((((Real.exp y) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp (32 * y) := by
    have h32 : (((((Real.exp y) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = (Real.exp y) ^ (32 : ℕ) := by ring
    rw [h32, ← Real.exp_nat_mul]
    norm_num
  rw [← hexp]
  exact h5

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

lemma le_ceilDiv_mul (a b : Nat) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  rw [Nat.mul_comm] at h1
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

def exp32HiLoop (D : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, t, s => (t, s)
  | fuel + 1, j, yN, t, s =>
    let t' := ceilDiv (t * yN) (j * D)
    exp32HiLoop D fuel (j + 1) yN t' (s + t')

def sqCeil (D a : Nat) : Nat := ceilDiv (a * a) D

def exp32HiScaled (yN : Nat) : Nat :=
  let (t11, s11) := exp32HiLoop D_scale 11 1 yN D_scale D_scale
  let rem := ceilDiv (t11 * yN * 13) (144 * D_scale)
  let s0 := s11 + rem
  sqCeil D_scale (sqCeil D_scale (sqCeil D_scale (sqCeil D_scale (sqCeil D_scale s0))))

lemma exp32HiLoop_ge (D : Nat) (hD_nat : 0 < D) :
    ∀ (fuel j yN t s : Nat) (y : ℝ),
      1 ≤ j → 0 ≤ y → y ≤ (yN : ℝ) / D →
      y ^ (j - 1) / (j - 1).factorial ≤ (t : ℝ) / D →
      (∑ i ∈ Finset.range j, y ^ i / i.factorial) ≤ (s : ℝ) / D →
      let res := exp32HiLoop D fuel j yN t s
      y ^ (j + fuel - 1) / (j + fuel - 1).factorial ≤ (res.1 : ℝ) / D ∧
      (∑ i ∈ Finset.range (j + fuel), y ^ i / i.factorial) ≤ (res.2 : ℝ) / D
  | 0, j, _, t, s, y, _, _, _, ht, hs => by
    change y ^ (j + 0 - 1) / (j + 0 - 1).factorial ≤ (t : ℝ) / D ∧
      (∑ i ∈ Finset.range (j + 0), y ^ i / i.factorial) ≤ (s : ℝ) / D
    rw [Nat.add_zero]
    exact ⟨ht, hs⟩
  | fuel + 1, j, yN, t, s, y, hj, hy0, hyN, ht, hs => by
    have hD : (0 : ℝ) < D := Nat.cast_pos.mpr hD_nat
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    let t' := ceilDiv (t * yN) (j * D)
    have ht'_nat : t * yN ≤ t' * (j * D) :=
      le_ceilDiv_mul (t * yN) (j * D) (Nat.mul_pos hj hD_nat)
    have ht'_real : (t : ℝ) * yN ≤ (t' : ℝ) * ((j : ℝ) * D) := by exact_mod_cast ht'_nat
    have ht'_div : ((t : ℝ) / D) * ((yN : ℝ) / D) / j ≤ (t' : ℝ) / D := by
      have h1 : (t' : ℝ) / D = (t' : ℝ) * ((j : ℝ) * D) / ((j : ℝ) * D * D) := by
        field_simp [ne_of_gt hD, ne_of_gt hj_pos]
      have h2 : ((t : ℝ) / D) * ((yN : ℝ) / D) / j =
          ((t : ℝ) * yN) / ((j : ℝ) * D * D) := by
        field_simp [ne_of_gt hD, ne_of_gt hj_pos]
      rw [h1, h2]
      exact div_le_div_of_nonneg_right ht'_real (by positivity)
    have ht'_bound : y ^ j / j.factorial ≤ (t' : ℝ) / D := by
      have hprod : (y ^ (j - 1) / (j - 1).factorial) * y ≤
          ((t : ℝ) / D) * ((yN : ℝ) / D) :=
        mul_le_mul ht hyN hy0 (by positivity)
      have hdiv : (y ^ (j - 1) / (j - 1).factorial) * y / j ≤
          ((t : ℝ) / D) * ((yN : ℝ) / D) / j :=
        div_le_div_of_nonneg_right hprod (le_of_lt hj_pos)
      have hfact : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        have hsucc : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
        conv_lhs => rw [hsucc, Nat.factorial_succ]
        rw [Nat.cast_mul, ← hsucc]
      have hpow : y ^ j = y ^ (j - 1) * y := by
        have hsucc : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
        conv_lhs => rw [hsucc, pow_succ]
      have heq : (y ^ (j - 1) / (j - 1).factorial) * y / j = y ^ j / j.factorial := by
        have hfpos : (0 : ℝ) < (j - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [hpow, hfact]
        field_simp [ne_of_gt hj_pos, ne_of_gt hfpos]
      linarith
    have hs'_bound : (∑ i ∈ Finset.range (j + 1), y ^ i / i.factorial) ≤ ((s + t' : Nat) : ℝ) / D := by
      rw [Nat.cast_add, add_div, Finset.sum_range_succ]
      linarith
    have hrec := exp32HiLoop_ge D hD_nat fuel (j + 1) yN t' (s + t') y (by omega) hy0 hyN
      (by rwa [Nat.add_sub_cancel]) hs'_bound
    have hidx : j + 1 + fuel = j + (fuel + 1) := by omega
    rw [hidx] at hrec
    exact hrec

lemma sqCeil_ge {D a : Nat} (hD_nat : 0 < D) {r : ℝ} (hr : 0 ≤ r) (ha : r ≤ (a : ℝ) / D) :
    r ^ 2 ≤ (sqCeil D a : ℝ) / D := by
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr hD_nat
  have hnat : a * a ≤ sqCeil D a * D := le_ceilDiv_mul (a * a) D hD_nat
  have hreal : (a : ℝ) * a ≤ (sqCeil D a : ℝ) * D := by exact_mod_cast hnat
  have h1 : ((a : ℝ) / D) ^ 2 ≤ (sqCeil D a : ℝ) / D := by
    have heq1 : (sqCeil D a : ℝ) / D = (sqCeil D a : ℝ) * D / (D * D) := by
      field_simp [ne_of_gt hD]
    have heq2 : ((a : ℝ) / D) ^ 2 = (a : ℝ) * a / (D * D) := by
      field_simp [ne_of_gt hD]
    rw [heq1, heq2]
    exact div_le_div_of_nonneg_right hreal (by positivity)
  have h2 : r ^ 2 ≤ ((a : ℝ) / D) ^ 2 :=
    sq_le_sq' (by linarith [div_nonneg (Nat.cast_nonneg a) (le_of_lt hD)]) ha
  linarith

lemma exp_le_exp32HiScaled {yN : Nat} {y : ℝ} (hy0 : 0 ≤ y) (hyN : y ≤ (yN : ℝ) / D_scale)
    (hy1 : yN ≤ D_scale) :
    Real.exp (32 * y) ≤ (exp32HiScaled yN : ℝ) / D_scale := by
  have hD_nat : 0 < D_scale := by norm_num [D_scale]
  have hD : (0 : ℝ) < D_scale := D_scale_pos
  have hy_le_one : y ≤ 1 := by
    have h1 : (yN : ℝ) / D_scale ≤ 1 := (div_le_one hD).mpr (by exact_mod_cast hy1)
    linarith
  have hloop := exp32HiLoop_ge D_scale hD_nat 11 1 yN D_scale D_scale y le_rfl hy0 hyN
    (by simp [div_self (ne_of_gt hD)])
    (by simp [div_self (ne_of_gt hD)])
  set res := exp32HiLoop D_scale 11 1 yN D_scale D_scale
  have ht11 : y ^ 11 / (11 : Nat).factorial ≤ (res.1 : ℝ) / D_scale := hloop.1
  have hs11 : (∑ i ∈ Finset.range 12, y ^ i / i.factorial) ≤ (res.2 : ℝ) / D_scale := hloop.2
  let rem := ceilDiv (res.1 * yN * 13) (144 * D_scale)
  have hrem_nat : res.1 * yN * 13 ≤ rem * (144 * D_scale) :=
    le_ceilDiv_mul (res.1 * yN * 13) (144 * D_scale) (by norm_num [D_scale])
  have hrem_real : (res.1 : ℝ) * yN * 13 ≤ (rem : ℝ) * (144 * D_scale) := by exact_mod_cast hrem_nat
  have hrem_bound : y ^ 12 * ((12 : Nat) + 1) / ((12 : Nat).factorial * (12 : Nat)) ≤ (rem : ℝ) / D_scale := by
    have hfact12 : ((12 : Nat).factorial : ℝ) = 12 * ((11 : Nat).factorial : ℝ) := by
      have : (12 : Nat).factorial = 12 * (11 : Nat).factorial := Nat.factorial_succ 11
      exact_mod_cast this
    have hrew : y ^ 12 * ((12 : Nat) + 1) / ((12 : Nat).factorial * (12 : Nat)) =
        (y ^ 11 / (11 : Nat).factorial) * y * 13 / 144 := by
      have hf11 : (0 : ℝ) < (11 : Nat).factorial := Nat.cast_pos.mpr (Nat.factorial_pos 11)
      rw [hfact12]
      field_simp [ne_of_gt hf11]
      ring
    have hprod : (y ^ 11 / (11 : Nat).factorial) * y ≤ ((res.1 : ℝ) / D_scale) * ((yN : ℝ) / D_scale) :=
      mul_le_mul ht11 hyN hy0 (by positivity)
    have hmul13 : (y ^ 11 / (11 : Nat).factorial) * y * 13 / 144 ≤
        ((res.1 : ℝ) / D_scale) * ((yN : ℝ) / D_scale) * 13 / 144 := by
      linarith
    have hdiv : ((res.1 : ℝ) / D_scale) * ((yN : ℝ) / D_scale) * 13 / 144 ≤ (rem : ℝ) / D_scale := by
      have h1 : ((res.1 : ℝ) / D_scale) * ((yN : ℝ) / D_scale) * 13 / 144 =
          ((res.1 : ℝ) * yN * 13) / (144 * D_scale * D_scale) := by
        field_simp [ne_of_gt hD]
      have h2 : (rem : ℝ) / D_scale = (rem : ℝ) * (144 * D_scale) / (144 * D_scale * D_scale) := by
        field_simp [ne_of_gt hD]
      rw [h1, h2]
      exact div_le_div_of_nonneg_right hrem_real (by positivity)
    linarith
  have hexp_y : Real.exp y ≤ ((res.2 + rem : Nat) : ℝ) / D_scale := by
    have hb := Real.exp_bound' hy0 hy_le_one (n := 12) (by norm_num)
    rw [Nat.cast_add, add_div]
    linarith
  have h1 := sqCeil_ge hD_nat (le_of_lt (Real.exp_pos y)) hexp_y
  have h2 := sqCeil_ge hD_nat (by positivity) h1
  have h3 := sqCeil_ge hD_nat (by positivity) h2
  have h4 := sqCeil_ge hD_nat (by positivity) h3
  have h5 := sqCeil_ge hD_nat (by positivity) h4
  have hexp32 : (((((Real.exp y) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp (32 * y) := by
    have h32 : (((((Real.exp y) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = (Real.exp y) ^ (32 : ℕ) := by ring
    rw [h32, ← Real.exp_nat_mul]
    norm_num
  rw [← hexp32]
  exact h5

/-! ### Certified bounds on `Real.log 2` -/

lemma ln2_lo_check : Nat.ble (exp32HiScaled (ceilDiv LN2_LO_NUM 32)) (2 * D_scale) = true := rfl
lemma ln2_hi_check : Nat.ble (2 * D_scale) (exp32LoScaled (LN2_HI_NUM / 32)) = true := rfl

lemma ln2_lo_le : (LN2_LO_NUM : ℝ) / D_scale ≤ Real.log 2 := by
  have hD : (0 : ℝ) < D_scale := D_scale_pos
  have hle_exp : Real.exp ((LN2_LO_NUM : ℝ) / D_scale) ≤ 2 := by
    set yN := ceilDiv LN2_LO_NUM 32
    have hyN_le : yN ≤ D_scale := by decide
    have hnat : LN2_LO_NUM ≤ yN * 32 := le_ceilDiv_mul LN2_LO_NUM 32 (by norm_num)
    have hreal : (LN2_LO_NUM : ℝ) ≤ (yN : ℝ) * 32 := by exact_mod_cast hnat
    have hy : (LN2_LO_NUM : ℝ) / (32 * D_scale) ≤ (yN : ℝ) / D_scale := by
      have h1 : (yN : ℝ) / D_scale = (yN : ℝ) * 32 / (32 * D_scale) := by field_simp [ne_of_gt hD]
      rw [h1]
      exact div_le_div_of_nonneg_right hreal (by positivity)
    have h32 : 32 * ((LN2_LO_NUM : ℝ) / (32 * D_scale)) = (LN2_LO_NUM : ℝ) / D_scale := by
      field_simp [ne_of_gt hD]
    have hexp := exp_le_exp32HiScaled (y := (LN2_LO_NUM : ℝ) / (32 * D_scale))
      (by positivity) hy hyN_le
    rw [h32] at hexp
    have hchk : exp32HiScaled yN ≤ 2 * D_scale := Nat.le_of_ble_eq_true ln2_lo_check
    have hchkR : (exp32HiScaled yN : ℝ) ≤ 2 * D_scale := by exact_mod_cast hchk
    have hdiv : (exp32HiScaled yN : ℝ) / D_scale ≤ 2 := (div_le_iff₀ hD).mpr hchkR
    linarith
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact hle_exp

lemma le_ln2_hi : Real.log 2 ≤ (LN2_HI_NUM : ℝ) / D_scale := by
  have hD : (0 : ℝ) < D_scale := D_scale_pos
  have hge_exp : (2 : ℝ) ≤ Real.exp ((LN2_HI_NUM : ℝ) / D_scale) := by
    set yN := LN2_HI_NUM / 32
    have hnat : yN * 32 ≤ LN2_HI_NUM := Nat.div_mul_le_self LN2_HI_NUM 32
    have hreal : (yN : ℝ) * 32 ≤ (LN2_HI_NUM : ℝ) := by exact_mod_cast hnat
    have hy : (yN : ℝ) / D_scale ≤ (LN2_HI_NUM : ℝ) / (32 * D_scale) := by
      have h1 : (yN : ℝ) / D_scale = (yN : ℝ) * 32 / (32 * D_scale) := by field_simp [ne_of_gt hD]
      rw [h1]
      exact div_le_div_of_nonneg_right hreal (by positivity)
    have h32 : 32 * ((LN2_HI_NUM : ℝ) / (32 * D_scale)) = (LN2_HI_NUM : ℝ) / D_scale := by
      field_simp [ne_of_gt hD]
    have hexp := exp32LoScaled_le_exp (y := (LN2_HI_NUM : ℝ) / (32 * D_scale))
      (by positivity) hy
    rw [h32] at hexp
    have hchk : 2 * D_scale ≤ exp32LoScaled yN := Nat.le_of_ble_eq_true ln2_hi_check
    have hchkR : (2 : ℝ) * D_scale ≤ exp32LoScaled yN := by exact_mod_cast hchk
    have hdiv : (2 : ℝ) ≤ (exp32LoScaled yN : ℝ) / D_scale := (le_div_iff₀ hD).mpr hchkR
    linarith
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact hge_exp

/-! ### Certified `log₂(1/p)` upper and lower bound checkers -/

def checkLog2InvLe (pN pD uN uD : Nat) : Bool :=
  Nat.blt 0 pN && Nat.blt pN pD && Nat.blt 0 uD &&
  let yN := (uN * LN2_LO_NUM) / (32 * uD)
  Nat.ble (pD * D_scale) (pN * exp32LoScaled yN)

def checkLog2InvGe (pN pD lN lD : Nat) : Bool :=
  Nat.blt 0 pN && Nat.blt pN pD && Nat.blt 0 lD &&
  let yN := ceilDiv (lN * LN2_HI_NUM) (32 * lD)
  Nat.ble yN D_scale &&
  Nat.ble (pN * exp32HiScaled yN) (pD * D_scale)

lemma lt_of_blt_eq_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)

lemma log2_inv_le_of_check {pN pD uN uD : Nat} (hchk : checkLog2InvLe pN pD uN uD = true) :
    0 < pN ∧ pN < pD ∧ 0 < uD ∧ log2 ((pD : ℝ) / pN) ≤ (uN : ℝ) / uD := by
  unfold checkLog2InvLe at hchk
  have h1 := Bool.and_eq_true_iff.mp hchk
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  have hpN : 0 < pN := lt_of_blt_eq_true h3.1
  have hpD : pN < pD := lt_of_blt_eq_true h3.2
  have huD : 0 < uD := lt_of_blt_eq_true h2.2
  have hble := h1.2
  refine ⟨hpN, hpD, huD, ?_⟩
  have hD : (0 : ℝ) < D_scale := D_scale_pos
  have hpN_pos : (0 : ℝ) < pN := Nat.cast_pos.mpr hpN
  have hpD_pos : (0 : ℝ) < pD := Nat.cast_pos.mpr (lt_trans hpN hpD)
  have huD_pos : (0 : ℝ) < uD := Nat.cast_pos.mpr huD
  set yN := (uN * LN2_LO_NUM) / (32 * uD)
  have hnat : yN * (32 * uD) ≤ uN * LN2_LO_NUM := Nat.div_mul_le_self _ _
  have hreal : (yN : ℝ) * (32 * uD) ≤ (uN : ℝ) * LN2_LO_NUM := by exact_mod_cast hnat
  have hy_le : (yN : ℝ) / D_scale ≤ ((uN : ℝ) / uD) * ((LN2_LO_NUM : ℝ) / D_scale) / 32 := by
    have h1' : (yN : ℝ) / D_scale = (yN : ℝ) * (32 * uD) / (32 * uD * D_scale) := by
      field_simp [ne_of_gt hD, ne_of_gt huD_pos]
    have h2' : ((uN : ℝ) / uD) * ((LN2_LO_NUM : ℝ) / D_scale) / 32 =
        ((uN : ℝ) * LN2_LO_NUM) / (32 * uD * D_scale) := by
      field_simp [ne_of_gt hD, ne_of_gt huD_pos]
    rw [h1', h2']
    exact div_le_div_of_nonneg_right hreal (by positivity)
  have hexp := exp32LoScaled_le_exp (y := ((uN : ℝ) / uD) * ((LN2_LO_NUM : ℝ) / D_scale) / 32)
    (by positivity) hy_le
  have h32 : 32 * (((uN : ℝ) / uD) * ((LN2_LO_NUM : ℝ) / D_scale) / 32) =
      ((uN : ℝ) / uD) * ((LN2_LO_NUM : ℝ) / D_scale) := by ring
  rw [h32] at hexp
  have hchk_nat : pD * D_scale ≤ pN * exp32LoScaled yN := Nat.le_of_ble_eq_true hble
  have hchk_real : (pD : ℝ) * D_scale ≤ (pN : ℝ) * exp32LoScaled yN := by exact_mod_cast hchk_nat
  have hdiv : (pD : ℝ) / pN ≤ (exp32LoScaled yN : ℝ) / D_scale := by
    rw [div_le_div_iff₀ hpN_pos hD]
    linarith
  have hln2 : ((uN : ℝ) / uD) * ((LN2_LO_NUM : ℝ) / D_scale) ≤ ((uN : ℝ) / uD) * Real.log 2 :=
    mul_le_mul_of_nonneg_left ln2_lo_le (by positivity)
  have hstep : (pD : ℝ) / pN ≤ Real.exp (((uN : ℝ) / uD) * Real.log 2) :=
    le_trans hdiv (le_trans hexp (Real.exp_le_exp.mpr hln2))
  unfold log2
  rw [div_le_iff₀ log_two_pos]
  rw [← Real.exp_le_exp, Real.exp_log (div_pos hpD_pos hpN_pos)]
  exact hstep

lemma le_log2_inv_of_check {pN pD lN lD : Nat} (hchk : checkLog2InvGe pN pD lN lD = true) :
    0 < pN ∧ pN < pD ∧ 0 < lD ∧ (lN : ℝ) / lD ≤ log2 ((pD : ℝ) / pN) := by
  unfold checkLog2InvGe at hchk
  have h1 := Bool.and_eq_true_iff.mp hchk
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  have h4 := Bool.and_eq_true_iff.mp h1.2
  have hpN : 0 < pN := lt_of_blt_eq_true h3.1
  have hpD : pN < pD := lt_of_blt_eq_true h3.2
  have hlD : 0 < lD := lt_of_blt_eq_true h2.2
  have hyN_le : ceilDiv (lN * LN2_HI_NUM) (32 * lD) ≤ D_scale := Nat.le_of_ble_eq_true h4.1
  have hble := h4.2
  refine ⟨hpN, hpD, hlD, ?_⟩
  have hD : (0 : ℝ) < D_scale := D_scale_pos
  have hpN_pos : (0 : ℝ) < pN := Nat.cast_pos.mpr hpN
  have hpD_pos : (0 : ℝ) < pD := Nat.cast_pos.mpr (lt_trans hpN hpD)
  have hlD_pos : (0 : ℝ) < lD := Nat.cast_pos.mpr hlD
  set yN := ceilDiv (lN * LN2_HI_NUM) (32 * lD)
  have hnat : lN * LN2_HI_NUM ≤ yN * (32 * lD) :=
    le_ceilDiv_mul _ _ (Nat.mul_pos (by norm_num) hlD)
  have hreal : (lN : ℝ) * LN2_HI_NUM ≤ (yN : ℝ) * (32 * lD) := by exact_mod_cast hnat
  have hy_ge : ((lN : ℝ) / lD) * ((LN2_HI_NUM : ℝ) / D_scale) / 32 ≤ (yN : ℝ) / D_scale := by
    have h1' : (yN : ℝ) / D_scale = (yN : ℝ) * (32 * lD) / (32 * lD * D_scale) := by
      field_simp [ne_of_gt hD, ne_of_gt hlD_pos]
    have h2' : ((lN : ℝ) / lD) * ((LN2_HI_NUM : ℝ) / D_scale) / 32 =
        ((lN : ℝ) * LN2_HI_NUM) / (32 * lD * D_scale) := by
      field_simp [ne_of_gt hD, ne_of_gt hlD_pos]
    rw [h1', h2']
    exact div_le_div_of_nonneg_right hreal (by positivity)
  have hexp := exp_le_exp32HiScaled (y := ((lN : ℝ) / lD) * ((LN2_HI_NUM : ℝ) / D_scale) / 32)
    (by positivity) hy_ge hyN_le
  have h32 : 32 * (((lN : ℝ) / lD) * ((LN2_HI_NUM : ℝ) / D_scale) / 32) =
      ((lN : ℝ) / lD) * ((LN2_HI_NUM : ℝ) / D_scale) := by ring
  rw [h32] at hexp
  have hchk_nat : pN * exp32HiScaled yN ≤ pD * D_scale := Nat.le_of_ble_eq_true hble
  have hchk_real : (pN : ℝ) * exp32HiScaled yN ≤ (pD : ℝ) * D_scale := by exact_mod_cast hchk_nat
  have hdiv : (exp32HiScaled yN : ℝ) / D_scale ≤ (pD : ℝ) / pN := by
    rw [div_le_div_iff₀ hD hpN_pos]
    linarith
  have hln2 : ((lN : ℝ) / lD) * Real.log 2 ≤ ((lN : ℝ) / lD) * ((LN2_HI_NUM : ℝ) / D_scale) :=
    mul_le_mul_of_nonneg_left le_ln2_hi (by positivity)
  have hstep : Real.exp (((lN : ℝ) / lD) * Real.log 2) ≤ (pD : ℝ) / pN :=
    le_trans (Real.exp_le_exp.mpr hln2) (le_trans hexp hdiv)
  unfold log2
  rw [le_div_iff₀ log_two_pos]
  rw [← Real.exp_le_exp, Real.exp_log (div_pos hpD_pos hpN_pos)]
  exact hstep

lemma h_eq_log2_inv (p : ℝ) :
    h p = p * log2 (1 / p) + (1 - p) * log2 (1 / (1 - p)) := by
  unfold h
  rw [negMulLog2_eq, negMulLog2_eq, one_div, one_div, log2_inv, log2_inv]
  ring

lemma h_ge_of_check {pN pD l0 l1 S : Nat}
    (h0 : checkLog2InvGe pN pD l0 S = true)
    (h1 : checkLog2InvGe (pD - pN) pD l1 S = true) :
    ((pN : ℝ) / pD) * ((l0 : ℝ) / S) + (1 - (pN : ℝ) / pD) * ((l1 : ℝ) / S) ≤ h ((pN : ℝ) / pD) := by
  obtain ⟨hpN, hpD, _, hlog0⟩ := le_log2_inv_of_check h0
  obtain ⟨_, _, _, hlog1⟩ := le_log2_inv_of_check h1
  have hpN_pos : (0 : ℝ) < pN := Nat.cast_pos.mpr hpN
  have hpD_pos : (0 : ℝ) < pD := Nat.cast_pos.mpr (lt_trans hpN hpD)
  have hp_pos : 0 < (pN : ℝ) / pD := div_pos hpN_pos hpD_pos
  have hp_lt1 : (pN : ℝ) / pD < 1 := (div_lt_one hpD_pos).mpr (by exact_mod_cast hpD)
  have hsub : 1 - (pN : ℝ) / pD = ((pD - pN : Nat) : ℝ) / pD := by
    rw [Nat.cast_sub (le_of_lt hpD)]
    field_simp [ne_of_gt hpD_pos]
  have hinv0 : (1 : ℝ) / ((pN : ℝ) / pD) = (pD : ℝ) / pN := by field_simp [ne_of_gt hpN_pos, ne_of_gt hpD_pos]
  have hinv1 : (1 : ℝ) / (1 - (pN : ℝ) / pD) = (pD : ℝ) / ((pD - pN : Nat) : ℝ) := by
    rw [hsub]
    have hsub_pos : (0 : ℝ) < ((pD - pN : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpD)
    field_simp [ne_of_gt hsub_pos, ne_of_gt hpD_pos]
  rw [h_eq_log2_inv, hinv0, hinv1]
  have m0 := mul_le_mul_of_nonneg_left hlog0 (le_of_lt hp_pos)
  have m1 := mul_le_mul_of_nonneg_left hlog1 (by linarith : 0 ≤ 1 - (pN : ℝ) / pD)
  linarith

lemma h_le_of_check {pN pD u0 u1 S : Nat}
    (h0 : checkLog2InvLe pN pD u0 S = true)
    (h1 : checkLog2InvLe (pD - pN) pD u1 S = true) :
    h ((pN : ℝ) / pD) ≤ ((pN : ℝ) / pD) * ((u0 : ℝ) / S) + (1 - (pN : ℝ) / pD) * ((u1 : ℝ) / S) := by
  obtain ⟨hpN, hpD, _, hlog0⟩ := log2_inv_le_of_check h0
  obtain ⟨_, _, _, hlog1⟩ := log2_inv_le_of_check h1
  have hpN_pos : (0 : ℝ) < pN := Nat.cast_pos.mpr hpN
  have hpD_pos : (0 : ℝ) < pD := Nat.cast_pos.mpr (lt_trans hpN hpD)
  have hp_pos : 0 < (pN : ℝ) / pD := div_pos hpN_pos hpD_pos
  have hp_lt1 : (pN : ℝ) / pD < 1 := (div_lt_one hpD_pos).mpr (by exact_mod_cast hpD)
  have hsub : 1 - (pN : ℝ) / pD = ((pD - pN : Nat) : ℝ) / pD := by
    rw [Nat.cast_sub (le_of_lt hpD)]
    field_simp [ne_of_gt hpD_pos]
  have hinv0 : (1 : ℝ) / ((pN : ℝ) / pD) = (pD : ℝ) / pN := by field_simp [ne_of_gt hpN_pos, ne_of_gt hpD_pos]
  have hinv1 : (1 : ℝ) / (1 - (pN : ℝ) / pD) = (pD : ℝ) / ((pD - pN : Nat) : ℝ) := by
    rw [hsub]
    have hsub_pos : (0 : ℝ) < ((pD - pN : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpD)
    field_simp [ne_of_gt hsub_pos, ne_of_gt hpD_pos]
  rw [h_eq_log2_inv, hinv0, hinv1]
  have m0 := mul_le_mul_of_nonneg_left hlog0 (le_of_lt hp_pos)
  have m1 := mul_le_mul_of_nonneg_left hlog1 (by linarith : 0 ≤ 1 - (pN : ℝ) / pD)
  linarith

/-! ### Closed-form evaluation of `zbsObj` on strictly interior configurations -/

lemma zbs_law_UX1X2 (c : ZBSConfig) (u : Fin c.k) (x1 x2 : Bool) :
    law (zbsJoint c) (fun s : ZBSState c.k => (s.1, s.2.1, s.2.2.1)) (u, x1, x2) =
      c.p u * bernProb (c.a u) x1 * bernProb (c.b u) x2 := by
  unfold law
  simp only [ZBSState, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single x1]
    · rw [Finset.sum_eq_single x2]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single (x1 && x2)]
        · simp only [zbsJoint, ↓reduceIte, ← Finset.mul_sum, zbsBProb_sum, mul_one]
        · intro y _ hy; exact Finset.sum_eq_zero fun bv _ => by simp [zbsJoint, hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x2' _ hx2'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hx2']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x1' _ hx1'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hx1']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hu']
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma zbs_J1_eq (c : ZBSConfig)
    (hm2 : 0 < ∑ u : Fin c.k, c.p u * c.b u) :
    let m2 := ∑ u : Fin c.k, c.p u * c.b u
    let q  := ∑ u : Fin c.k, c.p u * c.a u * c.b u
    I_cond (zbsJoint c) (fun s => s.2.1) (fun s => s.2.2.2.1) (fun s => s.2.2.1) =
      m2 * h (q / m2) := by
  intro m2 q
  have hP := zbsJoint_isProbDist c
  rw [I_cond_comm]
  unfold I_cond
  -- H(Y | X₁, X₂) = 0 since Y = X₁ && X₂ on the support of zbsJoint c
  have hdet0 : H_cond (zbsJoint c) (fun s => s.2.2.2.1) (fun s => (s.2.1, s.2.2.1)) = 0 := by
    rw [H_cond_eq_sum_fiber hP]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : law (zbsJoint c) (fun s => (s.2.1, s.2.2.1)) p = 0
    · simp [hp]
    · have hother : ∀ y : Bool, y ≠ (p.1 && p.2) →
          law (zbsJoint c) (fun s => (s.2.2.2.1, (s.2.1, s.2.2.1))) (y, p) = 0 := by
        intro y hy
        unfold law
        refine Finset.sum_eq_zero fun s _ => ?_
        split_ifs with h
        · rcases s with ⟨u, x1, x2, y', bv⟩
          have hy' : y' = y := (Prod.mk.inj h).1
          have hx1 : x1 = p.1 := (Prod.mk.inj (Prod.mk.inj h).2).1
          have hx2 : x2 = p.2 := (Prod.mk.inj (Prod.mk.inj h).2).2
          subst hy'; subst hx1; subst hx2
          simp [zbsJoint, hy]
        · rfl
      have hsum : ∑ y : Bool, negMulLog2 (law (zbsJoint c) (fun s => (s.2.2.2.1, (s.2.1, s.2.2.1))) (y, p) /
          law (zbsJoint c) (fun s => (s.2.1, s.2.2.1)) p) = 0 := by
        rw [Finset.sum_eq_single (p.1 && p.2)]
        · have hall := law_pair_sum_left (zbsJoint c) (fun s => s.2.2.2.1) (fun s => (s.2.1, s.2.2.1)) p
          rw [Finset.sum_eq_single (p.1 && p.2)] at hall
          · rw [hall, div_self hp, negMulLog2_one]
          · intro y _ hy; exact hother y hy
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y _ hy; rw [hother y hy, zero_div, negMulLog2_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum, mul_zero]
  rw [hdet0, sub_zero, H_cond_bool hP, Fintype.sum_bool]
  -- When X₂ = false, Y = false always
  have hfalse : condProbBool (zbsJoint c) (fun s => s.2.2.2.1) (fun s => s.2.2.1) false = 0 := by
    unfold condProbBool
    split_ifs with h0
    · rfl
    · have hnum : law (zbsJoint c) (fun s => (s.2.2.2.1, s.2.2.1)) (true, false) = 0 := by
        unfold law
        refine Finset.sum_eq_zero fun s _ => ?_
        split_ifs with h
        · rcases s with ⟨u, x1, x2, y, bv⟩
          have hy : y = true := (Prod.mk.inj h).1
          have hx2 : x2 = false := (Prod.mk.inj h).2
          subst hy; subst hx2; simp [zbsJoint]
        · rfl
      rw [hnum, zero_div]
  rw [hfalse, h_zero, mul_zero, add_zero]
  -- Compute law X₂ true = m2 and law (Y, X₂) (true, true) = q
  have hlaw_X2 : law (zbsJoint c) (fun s => s.2.2.1) true = m2 := by
    unfold law
    simp only [ZBSState, Fintype.sum_prod_type]
    congr 1 with u
    rw [Fintype.sum_bool]
    have h1 : ∀ x1 : Bool,
        (∑ x2 : Bool, ∑ y : Bool, ∑ bv : Bool, if x2 = true then zbsJoint c (u, x1, x2, y, bv) else 0) =
          c.p u * bernProb (c.a u) x1 * c.b u := by
      intro x1
      rw [Fintype.sum_bool]
      have hf : (∑ y : Bool, ∑ bv : Bool, if false = true then zbsJoint c (u, x1, false, y, bv) else 0) = 0 := by simp
      rw [hf, add_zero]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (x1 && true)]
      · simp only [zbsJoint, ↓reduceIte, ← Finset.mul_sum, zbsBProb_sum, mul_one, bernProb]
      · intro y _ hy
        simp only [Bool.and_true] at hy
        exact Finset.sum_eq_zero fun bv _ => by simp [zbsJoint, hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1 true, h1 false]
    simp only [bernProb, Bool.false_eq_true, ↓reduceIte]
    ring
  have hlaw_YX2 : law (zbsJoint c) (fun s => (s.2.2.2.1, s.2.2.1)) (true, true) = q := by
    unfold law
    simp only [ZBSState, Fintype.sum_prod_type]
    congr 1 with u
    rw [Fintype.sum_bool]
    have hf : (∑ x2 : Bool, ∑ y : Bool, ∑ bv : Bool,
        if (y, x2) = (true, true) then zbsJoint c (u, false, x2, y, bv) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x2 _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun bv _ => ?_
      split_ifs with h
      · have hy : y = true := (Prod.mk.inj h).1; subst hy; simp [zbsJoint]
      · rfl
    rw [hf, add_zero]
    rw [Fintype.sum_bool]
    have hx2f : (∑ y : Bool, ∑ bv : Bool, if (y, false) = (true, true) then zbsJoint c (u, true, false, y, bv) else 0) = 0 := by simp
    rw [hx2f, add_zero]
    rw [Fintype.sum_bool]
    have hyf : (∑ bv : Bool, if (false, true) = (true, true) then zbsJoint c (u, true, true, false, bv) else 0) = 0 := by simp
    rw [hyf, add_zero]
    simp only [↓reduceIte, zbsJoint, Bool.and_self, ← Finset.mul_sum, zbsBProb_sum, mul_one, bernProb]
  rw [hlaw_X2]
  unfold condProbBool
  have hne : m2 ≠ 0 := ne_of_gt hm2
  rw [hlaw_X2, hlaw_YX2]
  simp only [hne, ↓reduceIte]

lemma zbs_J2_eq (c : ZBSConfig)
    (hm1 : 0 < ∑ u : Fin c.k, c.p u * c.a u) :
    let m1 := ∑ u : Fin c.k, c.p u * c.a u
    let q  := ∑ u : Fin c.k, c.p u * c.a u * c.b u
    I_cond (zbsJoint c) (fun s => s.2.2.1) (fun s => s.2.2.2.1) (fun s => s.2.1) =
      m1 * h (q / m1) := by
  intro m1 q
  have hP := zbsJoint_isProbDist c
  rw [I_cond_comm]
  unfold I_cond
  have hdet0 : H_cond (zbsJoint c) (fun s => s.2.2.2.1) (fun s => (s.2.2.1, s.2.1)) = 0 := by
    rw [H_cond_eq_sum_fiber hP]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : law (zbsJoint c) (fun s => (s.2.2.1, s.2.1)) p = 0
    · simp [hp]
    · have hother : ∀ y : Bool, y ≠ (p.2 && p.1) →
          law (zbsJoint c) (fun s => (s.2.2.2.1, (s.2.2.1, s.2.1))) (y, p) = 0 := by
        intro y hy
        unfold law
        refine Finset.sum_eq_zero fun s _ => ?_
        split_ifs with h
        · rcases s with ⟨u, x1, x2, y', bv⟩
          have hy' : y' = y := (Prod.mk.inj h).1
          have hx2 : x2 = p.1 := (Prod.mk.inj (Prod.mk.inj h).2).1
          have hx1 : x1 = p.2 := (Prod.mk.inj (Prod.mk.inj h).2).2
          subst hy'; subst hx1; subst hx2
          simp [zbsJoint, hy]
        · rfl
      have hsum : ∑ y : Bool, negMulLog2 (law (zbsJoint c) (fun s => (s.2.2.2.1, (s.2.2.1, s.2.1))) (y, p) /
          law (zbsJoint c) (fun s => (s.2.2.1, s.2.1)) p) = 0 := by
        rw [Finset.sum_eq_single (p.2 && p.1)]
        · have hall := law_pair_sum_left (zbsJoint c) (fun s => s.2.2.2.1) (fun s => (s.2.2.1, s.2.1)) p
          rw [Finset.sum_eq_single (p.2 && p.1)] at hall
          · rw [hall, div_self hp, negMulLog2_one]
          · intro y _ hy; exact hother y hy
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y _ hy; rw [hother y hy, zero_div, negMulLog2_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum, mul_zero]
  rw [hdet0, sub_zero, H_cond_bool hP, Fintype.sum_bool]
  have hfalse : condProbBool (zbsJoint c) (fun s => s.2.2.2.1) (fun s => s.2.1) false = 0 := by
    unfold condProbBool
    split_ifs with h0
    · rfl
    · have hnum : law (zbsJoint c) (fun s => (s.2.2.2.1, s.2.1)) (true, false) = 0 := by
        unfold law
        refine Finset.sum_eq_zero fun s _ => ?_
        split_ifs with h
        · rcases s with ⟨u, x1, x2, y, bv⟩
          have hy : y = true := (Prod.mk.inj h).1
          have hx1 : x1 = false := (Prod.mk.inj h).2
          subst hy; subst hx1; simp [zbsJoint]
        · rfl
      rw [hnum, zero_div]
  rw [hfalse, h_zero, mul_zero, add_zero]
  have hlaw_X1 : law (zbsJoint c) (fun s => s.2.1) true = m1 := by
    unfold law
    simp only [ZBSState, Fintype.sum_prod_type]
    congr 1 with u
    rw [Fintype.sum_bool]
    have hf : (∑ x2 : Bool, ∑ y : Bool, ∑ bv : Bool, if false = true then zbsJoint c (u, false, x2, y, bv) else 0) = 0 := by simp
    rw [hf, add_zero]
    have h2 : ∀ x2 : Bool,
        (∑ y : Bool, ∑ bv : Bool, if true = true then zbsJoint c (u, true, x2, y, bv) else 0) =
          c.p u * c.a u * bernProb (c.b u) x2 := by
      intro x2
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (true && x2)]
      · simp only [zbsJoint, ↓reduceIte, ← Finset.mul_sum, zbsBProb_sum, mul_one, bernProb]
      · intro y _ hy
        simp only [Bool.true_and] at hy
        exact Finset.sum_eq_zero fun bv _ => by simp [zbsJoint, hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Fintype.sum_bool, h2 true, h2 false]
    simp only [bernProb, Bool.false_eq_true, ↓reduceIte]
    ring
  have hlaw_YX1 : law (zbsJoint c) (fun s => (s.2.2.2.1, s.2.1)) (true, true) = q := by
    unfold law
    simp only [ZBSState, Fintype.sum_prod_type]
    congr 1 with u
    rw [Fintype.sum_bool]
    have hf : (∑ x2 : Bool, ∑ y : Bool, ∑ bv : Bool,
        if (y, false) = (true, true) then zbsJoint c (u, false, x2, y, bv) else 0) = 0 := by simp
    rw [hf, add_zero]
    rw [Fintype.sum_bool]
    have hx2f : (∑ y : Bool, ∑ bv : Bool, if (y, true) = (true, true) then zbsJoint c (u, true, false, y, bv) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun bv _ => ?_
      split_ifs with h
      · have hy : y = true := (Prod.mk.inj h).1; subst hy; simp [zbsJoint]
      · rfl
    rw [hx2f, add_zero]
    rw [Fintype.sum_bool]
    have hyf : (∑ bv : Bool, if (false, true) = (true, true) then zbsJoint c (u, true, true, false, bv) else 0) = 0 := by simp
    rw [hyf, add_zero]
    simp only [↓reduceIte, zbsJoint, Bool.and_self, ← Finset.mul_sum, zbsBProb_sum, mul_one, bernProb]
  rw [hlaw_X1]
  unfold condProbBool
  have hne : m1 ≠ 0 := ne_of_gt hm1
  rw [hlaw_X1, hlaw_YX1]
  simp only [hne, ↓reduceIte]

/-- Closed form for `I(X₁; Y, B | X₂, U)` on strictly interior `ZBSConfig`. -/
lemma zbs_I1_eq (c : ZBSConfig)
    (hint : ∀ u : Fin c.k, 0 < c.p u ∧ 0 < c.a u ∧ c.a u < 1 ∧ 0 < c.b u ∧ c.b u < 1) :
    I_cond (zbsJoint c) (fun s => s.2.1) (fun s => (s.2.2.2.1, s.2.2.2.2)) (fun s => (s.2.2.1, s.1)) =
      ∑ u : Fin c.k, c.p u *
        (c.b u * h (c.a u) +
         (1 - c.b u) * (h ((1 - c.a u) * (1 - zbsP0 (c.a u) (c.b u))) -
                        (1 - c.a u) * h (1 - zbsP0 (c.a u) (c.b u)))) := by
  have hP := zbsJoint_isProbDist c
  rw [I_cond_comm]
  unfold I_cond
  rw [H_cond_eq_sum_fiber hP, H_cond_eq_sum_fiber hP]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  rw [← Finset.sum_sub_distrib]
  congr 1 with u
  obtain ⟨hpu, hau0, hau1, hbu0, hbu1⟩ := hint u
  -- Helper: compute law of (Y, B, X₂, U) and (Y, B, X₁, X₂, U) directly
  have hlaw_X2U : ∀ x2 : Bool,
      law (zbsJoint c) (fun s => (s.2.2.1, s.1)) (x2, u) = c.p u * bernProb (c.b u) x2 := by
    intro x2
    unfold law
    simp only [ZBSState, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · simp only [Prod.mk.injEq, and_true]
      have h1 : ∀ x1 : Bool,
          (∑ x2' : Bool, ∑ y : Bool, ∑ bv : Bool, if x2' = x2 then zbsJoint c (u, x1, x2', y, bv) else 0) =
            c.p u * bernProb (c.a u) x1 * bernProb (c.b u) x2 := by
        intro x1
        rw [Finset.sum_eq_single x2]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single (x1 && x2)]
          · simp only [zbsJoint, ↓reduceIte, ← Finset.mul_sum, zbsBProb_sum, mul_one]
          · intro y _ hy; exact Finset.sum_eq_zero fun bv _ => by simp [zbsJoint, hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x2' _ hx2'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx2']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [Fintype.sum_bool, h1 true, h1 false]
      simp only [bernProb, Bool.false_eq_true, ↓reduceIte]
      ring
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hu']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlaw_YBX2U : ∀ (y bv x2 : Bool),
      law (zbsJoint c) (fun s => ((s.2.2.2.1, s.2.2.2.2), (s.2.2.1, s.1))) ((y, bv), (x2, u)) =
        ∑ x1 : Bool, zbsJoint c (u, x1, x2, y, bv) := by
    intro y bv x2
    unfold law
    simp only [ZBSState, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · congr 1 with x1
      rw [Finset.sum_eq_single x2]
      · rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single bv]
          · simp
          · intro bv' _ hbv'; simp [Prod.mk.injEq, hbv']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x2' _ hx2'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hx2']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hu']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlaw_X1X2U : ∀ (x1 x2 : Bool),
      law (zbsJoint c) (fun s => (s.2.1, (s.2.2.1, s.1))) (x1, (x2, u)) =
        c.p u * bernProb (c.a u) x1 * bernProb (c.b u) x2 := by
    intro x1 x2
    have hrew : law (zbsJoint c) (fun s => (s.2.1, (s.2.2.1, s.1))) (x1, (x2, u)) =
        law (zbsJoint c) (fun s : ZBSState c.k => (s.1, s.2.1, s.2.2.1)) (u, x1, x2) := by
      unfold law; congr 1 with s; simp [Prod.mk.injEq, and_comm, and_assoc]
    rw [hrew, zbs_law_UX1X2]
  have hlaw_YBX1X2U : ∀ (y bv x1 x2 : Bool),
      law (zbsJoint c) (fun s => ((s.2.2.2.1, s.2.2.2.2), (s.2.1, (s.2.2.1, s.1))))
        ((y, bv), (x1, (x2, u))) = zbsJoint c (u, x1, x2, y, bv) := by
    intro y bv x1 x2
    unfold law
    simp only [ZBSState, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single x1]
      · rw [Finset.sum_eq_single x2]
        · rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single bv]
            · simp
            · intro bv' _ hbv'; simp [Prod.mk.injEq, hbv']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x2' _ hx2'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hx2']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x1' _ hx1'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hx1']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hu']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Now expand both sums over Bool × Bool!
  have hpu_ne : c.p u ≠ 0 := ne_of_gt hpu
  have hau_ne : c.a u ≠ 0 := ne_of_gt hau0
  have h1au_ne : 1 - c.a u ≠ 0 := by linarith
  have hbu_ne : c.b u ≠ 0 := ne_of_gt hbu0
  have h1bu_ne : 1 - c.b u ≠ 0 := by linarith
  simp_rw [Fintype.sum_prod_type, hlaw_X2U, hlaw_YBX2U, hlaw_X1X2U, hlaw_YBX1X2U, Fintype.sum_bool]
  simp only [zbsJoint, zbsBProb, bernProb, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add,
    add_zero, mul_one, zero_div, negMulLog2_zero]
  set p0 := zbsP0 (c.a u) (c.b u)
  -- Simplify each ratio in the expanded Bool sum!
  have hr1 : c.p u * c.a u * c.b u / (c.p u * c.b u) = c.a u := by field_simp [hpu_ne, hbu_ne]
  have hr2 : c.p u * (1 - c.a u) * c.b u / (c.p u * c.b u) = 1 - c.a u := by field_simp [hpu_ne, hbu_ne]
  have hr3 : c.p u * (1 - c.a u) * (1 - c.b u) * (1 - p0) / (c.p u * (1 - c.b u)) = (1 - c.a u) * (1 - p0) := by
    field_simp [hpu_ne, h1bu_ne]
  have hr4 : (c.p u * c.a u * (1 - c.b u) + c.p u * (1 - c.a u) * (1 - c.b u) * p0) / (c.p u * (1 - c.b u)) =
      1 - (1 - c.a u) * (1 - p0) := by
    field_simp [hpu_ne, h1bu_ne]; ring
  have hr5 : c.p u * c.a u * c.b u / (c.p u * c.a u * c.b u) = 1 := div_self (by positivity)
  have hr6 : c.p u * (1 - c.a u) * c.b u / (c.p u * (1 - c.a u) * c.b u) = 1 :=
    div_self (mul_ne_zero (mul_ne_zero hpu_ne h1au_ne) hbu_ne)
  have hr7 : c.p u * c.a u * (1 - c.b u) / (c.p u * c.a u * (1 - c.b u)) = 1 :=
    div_self (mul_ne_zero (mul_ne_zero hpu_ne hau_ne) h1bu_ne)
  have hr8 : c.p u * (1 - c.a u) * (1 - c.b u) * (1 - p0) / (c.p u * (1 - c.a u) * (1 - c.b u)) = 1 - p0 := by
    field_simp [hpu_ne, h1au_ne, h1bu_ne]
  have hr9 : c.p u * (1 - c.a u) * (1 - c.b u) * p0 / (c.p u * (1 - c.a u) * (1 - c.b u)) = p0 := by
    field_simp [hpu_ne, h1au_ne, h1bu_ne]
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]
  simp only [negMulLog2_one, zero_add, add_zero, mul_zero]
  unfold h
  have h1p0 : 1 - (1 - p0) = p0 := by ring
  rw [h1p0]
  ring

/-- Closed form for `I(X₂; Y, B | X₁, U)` on strictly interior `ZBSConfig`. -/
lemma zbs_I2_eq (c : ZBSConfig)
    (hint : ∀ u : Fin c.k, 0 < c.p u ∧ 0 < c.a u ∧ c.a u < 1 ∧ 0 < c.b u ∧ c.b u < 1) :
    I_cond (zbsJoint c) (fun s => s.2.2.1) (fun s => (s.2.2.2.1, s.2.2.2.2)) (fun s => (s.2.1, s.1)) =
      ∑ u : Fin c.k, c.p u *
        (c.a u * h (c.b u) +
         (1 - c.a u) * (h ((1 - c.b u) * zbsP0 (c.a u) (c.b u)) -
                        (1 - c.b u) * h (zbsP0 (c.a u) (c.b u)))) := by
  have hP := zbsJoint_isProbDist c
  rw [I_cond_comm]
  unfold I_cond
  rw [H_cond_eq_sum_fiber hP, H_cond_eq_sum_fiber hP]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  rw [← Finset.sum_sub_distrib]
  congr 1 with u
  obtain ⟨hpu, hau0, hau1, hbu0, hbu1⟩ := hint u
  have hlaw_X1U : ∀ x1 : Bool,
      law (zbsJoint c) (fun s => (s.2.1, s.1)) (x1, u) = c.p u * bernProb (c.a u) x1 := by
    intro x1
    unfold law
    simp only [ZBSState, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single x1]
      · simp only [↓reduceIte]
        have h2 : ∀ x2 : Bool,
            (∑ y : Bool, ∑ bv : Bool, zbsJoint c (u, x1, x2, y, bv)) =
              c.p u * bernProb (c.a u) x1 * bernProb (c.b u) x2 := by
          intro x2
          rw [Finset.sum_eq_single (x1 && x2)]
          · simp only [zbsJoint, ↓reduceIte, ← Finset.mul_sum, zbsBProb_sum, mul_one]
          · intro y _ hy; exact Finset.sum_eq_zero fun bv _ => by simp [zbsJoint, hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [Fintype.sum_bool, h2 true, h2 false]
        simp only [bernProb, Bool.false_eq_true, ↓reduceIte]
        ring
      · intro x1' _ hx1'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hx1']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hu']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlaw_YBX1U : ∀ (y bv x1 : Bool),
      law (zbsJoint c) (fun s => ((s.2.2.2.1, s.2.2.2.2), (s.2.1, s.1))) ((y, bv), (x1, u)) =
        ∑ x2 : Bool, zbsJoint c (u, x1, x2, y, bv) := by
    intro y bv x1
    unfold law
    simp only [ZBSState, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single x1]
      · congr 1 with x2
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single bv]
          · simp
          · intro bv' _ hbv'; simp [Prod.mk.injEq, hbv']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x1' _ hx1'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hx1']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hu']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlaw_X2X1U : ∀ (x2 x1 : Bool),
      law (zbsJoint c) (fun s => (s.2.2.1, (s.2.1, s.1))) (x2, (x1, u)) =
        c.p u * bernProb (c.a u) x1 * bernProb (c.b u) x2 := by
    intro x2 x1
    have hrew : law (zbsJoint c) (fun s => (s.2.2.1, (s.2.1, s.1))) (x2, (x1, u)) =
        law (zbsJoint c) (fun s : ZBSState c.k => (s.1, s.2.1, s.2.2.1)) (u, x1, x2) := by
      unfold law; congr 1 with s; simp [Prod.mk.injEq, and_comm, and_left_comm, and_assoc]
    rw [hrew, zbs_law_UX1X2]
  have hlaw_YBX2X1U : ∀ (y bv x2 x1 : Bool),
      law (zbsJoint c) (fun s => ((s.2.2.2.1, s.2.2.2.2), (s.2.2.1, (s.2.1, s.1))))
        ((y, bv), (x2, (x1, u))) = zbsJoint c (u, x1, x2, y, bv) := by
    intro y bv x2 x1
    unfold law
    simp only [ZBSState, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single x1]
      · rw [Finset.sum_eq_single x2]
        · rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single bv]
            · simp
            · intro bv' _ hbv'; simp [Prod.mk.injEq, hbv']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x2' _ hx2'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hx2']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x1' _ hx1'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hx1']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hu']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hpu_ne : c.p u ≠ 0 := ne_of_gt hpu
  have hau_ne : c.a u ≠ 0 := ne_of_gt hau0
  have h1au_ne : 1 - c.a u ≠ 0 := by linarith
  have hbu_ne : c.b u ≠ 0 := ne_of_gt hbu0
  have h1bu_ne : 1 - c.b u ≠ 0 := by linarith
  simp_rw [Fintype.sum_prod_type, hlaw_X1U, hlaw_YBX1U, hlaw_X2X1U, hlaw_YBX2X1U, Fintype.sum_bool]
  simp only [zbsJoint, zbsBProb, bernProb, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add,
    add_zero, mul_one, zero_div, negMulLog2_zero]
  set p0 := zbsP0 (c.a u) (c.b u)
  have hr1 : c.p u * c.a u * c.b u / (c.p u * c.a u) = c.b u := by field_simp [hpu_ne, hau_ne]
  have hr2 : c.p u * c.a u * (1 - c.b u) / (c.p u * c.a u) = 1 - c.b u := by field_simp [hpu_ne, hau_ne]
  have hr3 : (c.p u * (1 - c.a u) * c.b u + c.p u * (1 - c.a u) * (1 - c.b u) * (1 - p0)) / (c.p u * (1 - c.a u)) =
      1 - (1 - c.b u) * p0 := by
    field_simp [hpu_ne, h1au_ne]; ring
  have hr4 : c.p u * (1 - c.a u) * (1 - c.b u) * p0 / (c.p u * (1 - c.a u)) = (1 - c.b u) * p0 := by
    field_simp [hpu_ne, h1au_ne]
  have hr5 : c.p u * c.a u * c.b u / (c.p u * c.a u * c.b u) = 1 := div_self (by positivity)
  have hr6 : c.p u * c.a u * (1 - c.b u) / (c.p u * c.a u * (1 - c.b u)) = 1 :=
    div_self (mul_ne_zero (mul_ne_zero hpu_ne hau_ne) h1bu_ne)
  have hr7 : c.p u * (1 - c.a u) * c.b u / (c.p u * (1 - c.a u) * c.b u) = 1 :=
    div_self (mul_ne_zero (mul_ne_zero hpu_ne h1au_ne) hbu_ne)
  have hr8 : c.p u * (1 - c.a u) * (1 - c.b u) * (1 - p0) / (c.p u * (1 - c.a u) * (1 - c.b u)) = 1 - p0 := by
    field_simp [hpu_ne, h1au_ne, h1bu_ne]
  have hr9 : c.p u * (1 - c.a u) * (1 - c.b u) * p0 / (c.p u * (1 - c.a u) * (1 - c.b u)) = p0 := by
    field_simp [hpu_ne, h1au_ne, h1bu_ne]
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]
  simp only [negMulLog2_one, zero_add, add_zero, mul_zero]
  unfold h
  ring

/-! ### Explicit 3-point witness & Theorem 1A: `64628315 / 100000000 < R_ZBS_star` -/

noncomputable def zbsWitness : ZBSConfig where
  k := 3
  hk := by norm_num
  p := fun u => match u.1 with
    | 0 => 67126714 / 100000000
    | 1 => 16436643 / 100000000
    | _ => 16436643 / 100000000
  hp_nonneg := fun u => by fin_cases u <;> norm_num
  hp_sum := by rw [Fin.sum_univ_three]; norm_num
  a := fun u => match u.1 with
    | 0 => 71026371 / 100000000
    | 1 => 39817867 / 100000000
    | _ => 96850754 / 100000000
  ha := fun u => by fin_cases u <;> constructor <;> norm_num
  b := fun u => match u.1 with
    | 0 => 71026371 / 100000000
    | 1 => 96850754 / 100000000
    | _ => 39817867 / 100000000
  hb := fun u => by fin_cases u <;> constructor <;> norm_num

def zbsS : Nat := 10000000000

lemma zbs_h_qm :
    (9214003901 : ℝ) / 10000000000 ≤
    h ((77568234344773101025837 : ℝ) / 116902337087569950000000) := by
  have h1 := h_ge_of_check
    (show checkLog2InvGe 77568234344773101025837 116902337087569950000000 5917659043 zbsS = true from rfl)
    (show checkLog2InvGe (116902337087569950000000 - 77568234344773101025837) 116902337087569950000000 15714511925 zbsS = true from rfl)
  norm_num [zbsS] at h1
  linarith

lemma zbs_h_a0 : (8683803507 : ℝ) / 10000000000 ≤ h ((71026371 : ℝ) / 100000000) := by
  have h1 := h_ge_of_check
    (show checkLog2InvGe 71026371 100000000 4935733201 zbsS = true from rfl)
    (show checkLog2InvGe (100000000 - 71026371) 100000000 17871876985 zbsS = true from rfl)
  norm_num [zbsS] at h1
  linarith

lemma zbs_h_m0 : (5968474119 : ℝ) / 10000000000 ≤ h ((28973629 : ℝ) / 200000000) := by
  have h1 := h_ge_of_check
    (show checkLog2InvGe 28973629 200000000 27871876985 zbsS = true from rfl)
    (show checkLog2InvGe (200000000 - 28973629) 200000000 2257812046 zbsS = true from rfl)
  norm_num [zbsS] at h1
  linarith

lemma zbs_h_a1 : (9698752090 : ℝ) / 10000000000 ≤ h ((39817867 : ℝ) / 100000000) := by
  have h1 := h_ge_of_check
    (show checkLog2InvGe 39817867 100000000 13285121551 zbsS = true from rfl)
    (show checkLog2InvGe (100000000 - 39817867) 100000000 7325928545 zbsS = true from rfl)
  norm_num [zbsS] at h1
  linarith

lemma zbs_h_b1 : (2018221212 : ℝ) / 10000000000 ≤ h ((96850754 : ℝ) / 100000000) := by
  have h1 := h_ge_of_check
    (show checkLog2InvGe 48425377 50000000 461648141 zbsS = true from rfl)
    (show checkLog2InvGe (50000000 - 48425377) 50000000 49888497331 zbsS = true from rfl)
  have hrew : ((48425377 : Nat) : ℝ) / (50000000 : Nat) = (96850754 : ℝ) / 100000000 := by norm_num
  rw [hrew] at h1
  norm_num [zbsS] at h1
  linarith

lemma zbs_h_m1 :
    (9769463899 : ℝ) / 10000000000 ≤
    h ((175391346690110615817753 : ℝ) / 297704060837828200000000) := by
  have h1 := h_ge_of_check
    (show checkLog2InvGe 175391346690110615817753 297704060837828200000000 7633013295 zbsS = true from rfl)
    (show checkLog2InvGe (297704060837828200000000 - 175391346690110615817753) 297704060837828200000000 12833045238 zbsS = true from rfl)
  norm_num [zbsS] at h1
  linarith

lemma zbs_h_m2 :
    (79592354 : ℝ) / 10000000000 ≤
    h ((98725916278192768843 : ℝ) / 148852030418914100000000) := by
  have h1 := h_ge_of_check
    (show checkLog2InvGe 98725916278192768843 148852030418914100000000 105581624277 zbsS = true from rfl)
    (show checkLog2InvGe (148852030418914100000000 - 98725916278192768843) 148852030418914100000000 9571828 zbsS = true from rfl)
  norm_num [zbsS] at h1
  linarith

lemma zbs_h_p1 :
    h ((2914342479189141 : ℝ) / 2977040608378282) ≤ (1473545573 : ℝ) / 10000000000 := by
  have h1 := h_le_of_check
    (show checkLog2InvLe 2914342479189141 2977040608378282 307084753 zbsS = true from rfl)
    (show checkLog2InvLe (2977040608378282 - 2914342479189141) 2977040608378282 55693126949 zbsS = true from rfl)
  norm_num [zbsS] at h1
  linarith

lemma zbs_h_p0 :
    h ((62698129189141 : ℝ) / 2977040608378282) ≤ (1473545573 : ℝ) / 10000000000 := by
  have h1 : (62698129189141 : ℝ) / 2977040608378282 = 1 - (2914342479189141 : ℝ) / 2977040608378282 := by norm_num
  rw [h1, h_symm]
  exact zbs_h_p1

lemma zbsWitness_hint : ∀ u : Fin zbsWitness.k,
    0 < zbsWitness.p u ∧ 0 < zbsWitness.a u ∧ zbsWitness.a u < 1 ∧
    0 < zbsWitness.b u ∧ zbsWitness.b u < 1 := by
  intro u; fin_cases u <;> simp [zbsWitness] <;> norm_num

lemma real_lt_min {a b c : ℝ} (h1 : a < b) (h2 : a < c) : a < min b c := by
  rcases min_cases b c with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

lemma R_ZBS_star_gt_of_interior (c : ZBSConfig)
    (hint : ∀ u : Fin c.k, 0 < c.p u ∧ 0 < c.a u ∧ c.a u < 1 ∧ 0 < c.b u ∧ c.b u < 1)
    (hm1_pos : 0 < ∑ u : Fin c.k, c.p u * c.a u)
    (hm2_pos : 0 < ∑ u : Fin c.k, c.p u * c.b u)
    {r : ℝ}
    (hI1 : r < ∑ u : Fin c.k, c.p u *
        (c.b u * h (c.a u) +
         (1 - c.b u) * (h ((1 - c.a u) * (1 - zbsP0 (c.a u) (c.b u))) -
                        (1 - c.a u) * h (1 - zbsP0 (c.a u) (c.b u)))))
    (hI2 : r < ∑ u : Fin c.k, c.p u *
        (c.a u * h (c.b u) +
         (1 - c.a u) * (h ((1 - c.b u) * zbsP0 (c.a u) (c.b u)) -
                        (1 - c.b u) * h (zbsP0 (c.a u) (c.b u)))))
    (hJ1 : r < (∑ u : Fin c.k, c.p u * c.b u) *
        h ((∑ u : Fin c.k, c.p u * c.a u * c.b u) / (∑ u : Fin c.k, c.p u * c.b u)))
    (hJ2 : r < (∑ u : Fin c.k, c.p u * c.a u) *
        h ((∑ u : Fin c.k, c.p u * c.a u * c.b u) / (∑ u : Fin c.k, c.p u * c.a u))) :
    r < R_ZBS_star := by
  have hobj : r < zbsObj c := by
    unfold zbsObj
    rw [zbs_I1_eq c hint, zbs_I2_eq c hint, zbs_J1_eq c hm2_pos, zbs_J2_eq c hm1_pos]
    exact real_lt_min (real_lt_min hI1 hI2) (real_lt_min hJ1 hJ2)
  exact lt_of_lt_of_le hobj (le_csSup bddAbove_range_zbsObj ⟨c, rfl⟩)

lemma zbsWitness_hm1 : (∑ u : Fin zbsWitness.k, zbsWitness.p u * zbsWitness.a u) =
    7014140225254197 / 10000000000000000 := by
  change (∑ u : Fin 3, zbsWitness.p u * zbsWitness.a u) = _
  rw [Fin.sum_univ_three]; simp [zbsWitness]; norm_num

lemma zbsWitness_hm2 : (∑ u : Fin zbsWitness.k, zbsWitness.p u * zbsWitness.b u) =
    7014140225254197 / 10000000000000000 := by
  change (∑ u : Fin 3, zbsWitness.p u * zbsWitness.b u) = _
  rw [Fin.sum_univ_three]; simp [zbsWitness]; norm_num

lemma zbsWitness_J1 : (64628315 : ℝ) / 100000000 <
    (∑ u : Fin zbsWitness.k, zbsWitness.p u * zbsWitness.b u) *
      h ((∑ u : Fin zbsWitness.k, zbsWitness.p u * zbsWitness.a u * zbsWitness.b u) /
         (∑ u : Fin zbsWitness.k, zbsWitness.p u * zbsWitness.b u)) := by
  have hq : (∑ u : Fin zbsWitness.k, zbsWitness.p u * zbsWitness.a u * zbsWitness.b u) =
      465409406068638606155022 / 1000000000000000000000000 := by
    change (∑ u : Fin 3, zbsWitness.p u * zbsWitness.a u * zbsWitness.b u) = _
    rw [Fin.sum_univ_three]; simp [zbsWitness]; norm_num
  have hqm_rat : (465409406068638606155022 / 1000000000000000000000000 : ℝ) /
      (7014140225254197 / 10000000000000000 : ℝ) =
      (77568234344773101025837 : ℝ) / 116902337087569950000000 := by norm_num
  rw [zbsWitness_hm2, hq, hqm_rat]
  linarith [zbs_h_qm]

lemma zbsWitness_J2 : (64628315 : ℝ) / 100000000 <
    (∑ u : Fin zbsWitness.k, zbsWitness.p u * zbsWitness.a u) *
      h ((∑ u : Fin zbsWitness.k, zbsWitness.p u * zbsWitness.a u * zbsWitness.b u) /
         (∑ u : Fin zbsWitness.k, zbsWitness.p u * zbsWitness.a u)) := by
  have hq : (∑ u : Fin zbsWitness.k, zbsWitness.p u * zbsWitness.a u * zbsWitness.b u) =
      465409406068638606155022 / 1000000000000000000000000 := by
    change (∑ u : Fin 3, zbsWitness.p u * zbsWitness.a u * zbsWitness.b u) = _
    rw [Fin.sum_univ_three]; simp [zbsWitness]; norm_num
  have hqm_rat : (465409406068638606155022 / 1000000000000000000000000 : ℝ) /
      (7014140225254197 / 10000000000000000 : ℝ) =
      (77568234344773101025837 : ℝ) / 116902337087569950000000 := by norm_num
  rw [zbsWitness_hm1, hq, hqm_rat]
  linarith [zbs_h_qm]

lemma zbsWitness_I1 : (64628315 : ℝ) / 100000000 <
    ∑ u : Fin zbsWitness.k, zbsWitness.p u *
      (zbsWitness.b u * h (zbsWitness.a u) +
       (1 - zbsWitness.b u) * (h ((1 - zbsWitness.a u) * (1 - zbsP0 (zbsWitness.a u) (zbsWitness.b u))) -
                      (1 - zbsWitness.a u) * h (1 - zbsP0 (zbsWitness.a u) (zbsWitness.b u)))) := by
  have hp0_0 : zbsP0 (71026371 / 100000000 : ℝ) (71026371 / 100000000 : ℝ) = 1 / 2 := by
    unfold zbsP0; norm_num
  have hp0_1 : zbsP0 (39817867 / 100000000 : ℝ) (96850754 / 100000000 : ℝ) =
      (62698129189141 : ℝ) / 2977040608378282 := by
    unfold zbsP0; norm_num
  have hp0_2 : zbsP0 (96850754 / 100000000 : ℝ) (39817867 / 100000000 : ℝ) =
      (2914342479189141 : ℝ) / 2977040608378282 := by
    unfold zbsP0; norm_num
  change _ < ∑ u : Fin 3, _
  rw [Fin.sum_univ_three]
  simp only [zbsWitness, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hp0_0, hp0_1, hp0_2]
  have h1 : (1 : ℝ) - (1 : ℝ) / 2 = 1 / 2 := by norm_num
  have h2 : (1 - (71026371 : ℝ) / 100000000) * (1 / 2) = (28973629 : ℝ) / 200000000 := by norm_num
  have h3 : (1 : ℝ) - (62698129189141 : ℝ) / 2977040608378282 =
      (2914342479189141 : ℝ) / 2977040608378282 := by norm_num
  have h4 : (1 : ℝ) - (2914342479189141 : ℝ) / 2977040608378282 =
      (62698129189141 : ℝ) / 2977040608378282 := by norm_num
  have h5 : (1 - (39817867 : ℝ) / 100000000) * ((2914342479189141 : ℝ) / 2977040608378282) =
      (175391346690110615817753 : ℝ) / 297704060837828200000000 := by norm_num
  have h6 : (1 - (96850754 : ℝ) / 100000000) * ((62698129189141 : ℝ) / 2977040608378282) =
      (98725916278192768843 : ℝ) / 148852030418914100000000 := by norm_num
  rw [h1, h2, h3, h4, h5, h6, h_half]
  linarith [zbs_h_a0, zbs_h_m0, zbs_h_a1, zbs_h_b1, zbs_h_m1, zbs_h_m2, zbs_h_p1, zbs_h_p0]

lemma zbsWitness_I2 : (64628315 : ℝ) / 100000000 <
    ∑ u : Fin zbsWitness.k, zbsWitness.p u *
      (zbsWitness.a u * h (zbsWitness.b u) +
       (1 - zbsWitness.a u) * (h ((1 - zbsWitness.b u) * zbsP0 (zbsWitness.a u) (zbsWitness.b u)) -
                      (1 - zbsWitness.b u) * h (zbsP0 (zbsWitness.a u) (zbsWitness.b u)))) := by
  have hp0_0 : zbsP0 (71026371 / 100000000 : ℝ) (71026371 / 100000000 : ℝ) = 1 / 2 := by
    unfold zbsP0; norm_num
  have hp0_1 : zbsP0 (39817867 / 100000000 : ℝ) (96850754 / 100000000 : ℝ) =
      (62698129189141 : ℝ) / 2977040608378282 := by
    unfold zbsP0; norm_num
  have hp0_2 : zbsP0 (96850754 / 100000000 : ℝ) (39817867 / 100000000 : ℝ) =
      (2914342479189141 : ℝ) / 2977040608378282 := by
    unfold zbsP0; norm_num
  change _ < ∑ u : Fin 3, _
  rw [Fin.sum_univ_three]
  simp only [zbsWitness, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hp0_0, hp0_1, hp0_2]
  have h2 : (1 - (71026371 : ℝ) / 100000000) * (1 / 2) = (28973629 : ℝ) / 200000000 := by norm_num
  have h5 : (1 - (39817867 : ℝ) / 100000000) * ((2914342479189141 : ℝ) / 2977040608378282) =
      (175391346690110615817753 : ℝ) / 297704060837828200000000 := by norm_num
  have h6 : (1 - (96850754 : ℝ) / 100000000) * ((62698129189141 : ℝ) / 2977040608378282) =
      (98725916278192768843 : ℝ) / 148852030418914100000000 := by norm_num
  rw [h2, h5, h6, h_half]
  linarith [zbs_h_a0, zbs_h_m0, zbs_h_a1, zbs_h_b1, zbs_h_m1, zbs_h_m2, zbs_h_p1, zbs_h_p0]

/-- Theorem 1A: Explicit 3-point finite distribution witness certifying
    `64628315 / 100000000 < R_ZBS_star`. -/
theorem R_ZBS_star_gt : (64628315 : ℝ) / 100000000 < R_ZBS_star :=
  R_ZBS_star_gt_of_interior zbsWitness zbsWitness_hint
    (by rw [zbsWitness_hm1]; norm_num) (by rw [zbsWitness_hm2]; norm_num)
    zbsWitness_I1 zbsWitness_I2 zbsWitness_J1 zbsWitness_J2

/-!
================================================================================
SECTION 6: Theorem 3 — Exact Rational Dual Certificate (`C_sym ≤ 63914 / 100000`)
           & Headline Resolution `FE202.fe202_main` (`C_sym < R_ZBS_star`)
================================================================================
-/

def S_cert : Nat := 100000000
def G_grid : Nat := 1024

noncomputable def lam0 : ℝ := 103 / 1250

noncomputable def cPoly (u : ℝ) : ℝ :=
  -(279 : ℝ) / 5000 - (18389 : ℝ) / 10000 * u + (503 : ℝ) / 400 * u ^ 2

def cInt (k : Nat) : Int :=
  -558 * (G_grid : Int) * G_grid - 18389 * G_grid * k + 12575 * k * k

lemma cPoly_grid (k : Nat) :
    cPoly ((k : ℝ) / G_grid) = (cInt k : ℝ) / (10000 * (G_grid : ℝ) ^ 2) := by
  unfold cPoly cInt G_grid
  push_cast
  ring

/-! ### Gibbs upper-bound lemmas for `E_lam` -/

lemma E_lam_zero_le (lam c_val ub : ℝ) (h0 : 0 ≤ ub) (hc : -c_val ≤ ub) :
    E_lam lam 0 c_val ≤ ub := by
  refine csSup_le ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h_zero]⟩⟩ ?_
  rintro _ ⟨a_hat, ha, rfl⟩
  have h1 : (1 - lam) * 0 * h a_hat - c_val * a_hat = (-c_val) * a_hat := by ring
  rw [h1]
  by_cases hneg : 0 ≤ -c_val
  · calc (-c_val) * a_hat ≤ (-c_val) * 1 := mul_le_mul_of_nonneg_left ha.2 hneg
      _ = -c_val := mul_one _
      _ ≤ ub := hc
  · have hpos : -c_val ≤ 0 := le_of_not_ge hneg
    have hnp : (-c_val) * a_hat ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpos ha.1
    linarith

lemma E_lam_pos_le {lam b c_val q ub : ℝ}
    (hlam : lam < 1) (hb : 0 < b) (hq0 : 0 < q) (hq1 : q < 1)
    (h1 : (1 - lam) * b * log2 (1 / q) - c_val ≤ ub)
    (h2 : (1 - lam) * b * log2 (1 / (1 - q)) ≤ ub) :
    E_lam lam b c_val ≤ ub := by
  refine csSup_le ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h_zero]⟩⟩ ?_
  rintro _ ⟨a_hat, ha, rfl⟩
  have hw : 0 ≤ (1 - lam) * b := mul_nonneg (by linarith) (le_of_lt hb)
  have hgibbs := h_le_gibbs ha.1 ha.2 hq0 hq1
  have hmul := mul_le_mul_of_nonneg_left hgibbs hw
  have hsplit : (1 - lam) * b * (a_hat * log2 (1 / q) + (1 - a_hat) * log2 (1 / (1 - q))) - c_val * a_hat =
      a_hat * ((1 - lam) * b * log2 (1 / q) - c_val) +
      (1 - a_hat) * ((1 - lam) * b * log2 (1 / (1 - q))) := by ring
  have hb1 : a_hat * ((1 - lam) * b * log2 (1 / q) - c_val) ≤ a_hat * ub :=
    mul_le_mul_of_nonneg_left h1 ha.1
  have hb2 : (1 - a_hat) * ((1 - lam) * b * log2 (1 / (1 - q))) ≤ (1 - a_hat) * ub :=
    mul_le_mul_of_nonneg_left h2 (by linarith [ha.2])
  linarith

/-! ### Balanced binary search tree certificate tables (`hTree`, `eTree`) -/

def intLe (a b : Int) : Bool := decide (a ≤ b)
def intMax (a b : Int) : Int := if a ≤ b then b else a
def intAbs (a : Int) : Int := if a < 0 then -a else a

lemma intLe_sound {a b : Int} (h : intLe a b = true) : a ≤ b := of_decide_eq_true h

lemma intMax_eq (a b : Int) : (intMax a b : ℝ) = max (a : ℝ) (b : ℝ) := by
  unfold intMax
  split_ifs with h
  · have hr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    exact (max_eq_right hr).symm
  · have hr : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast (le_of_not_ge h)
    exact (max_eq_left hr).symm

lemma intAbs_eq (a : Int) : (intAbs a : ℝ) = |(a : ℝ)| := by
  unfold intAbs
  split_ifs with h
  · have hr : (a : ℝ) < 0 := by exact_mod_cast h
    rw [Int.cast_neg, abs_of_neg hr]
  · have hr : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (not_lt.mp h)
    rw [abs_of_nonneg hr]

inductive TableTree where
  | empty
  | node (k v1 v2 : Nat) (l r : TableTree)

def TableTree.lookup (key : Nat) : TableTree → Option (Nat × Nat)
  | .empty => none
  | .node k v1 v2 l r =>
    if Nat.beq key k then some (v1, v2)
    else if Nat.blt key k then l.lookup key
    else r.lookup key

def TableTree.all (f : Nat → Nat → Nat → Bool) : TableTree → Bool
  | .empty => true
  | .node k v1 v2 l r => f k v1 v2 && l.all f && r.all f

lemma TableTree.lookup_sound {f : Nat → Nat → Nat → Bool} {key v1 v2 : Nat} :
    ∀ (t : TableTree), t.all f = true → t.lookup key = some (v1, v2) → f key v1 v2 = true
  | .empty, _, hlook => by cases hlook
  | .node k a b l r, hall, hlook => by
    unfold TableTree.all at hall
    have h1 := Bool.and_eq_true_iff.mp hall
    have h2 := Bool.and_eq_true_iff.mp h1.1
    unfold TableTree.lookup at hlook
    by_cases hbeq : Nat.beq key k = true
    · rw [hbeq] at hlook
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlook
      have hkeq : key = k := Nat.eq_of_beq_eq_true hbeq
      rcases hlook with ⟨rfl, rfl⟩
      rw [hkeq]
      exact h2.1
    · rw [Bool.eq_false_iff.mpr hbeq] at hlook
      simp only [Bool.false_eq_true, ↓reduceIte] at hlook
      by_cases hblt : Nat.blt key k = true
      · rw [hblt] at hlook
        simp only [↓reduceIte] at hlook
        exact TableTree.lookup_sound l h2.2 hlook
      · rw [Bool.eq_false_iff.mpr hblt] at hlook
        simp only [Bool.false_eq_true, ↓reduceIte] at hlook
        exact TableTree.lookup_sound r h1.2 hlook

def checkHEntry (m u0 u1 : Nat) : Bool :=
  checkLog2InvLe m G_grid u0 S_cert && checkLog2InvLe (G_grid - m) G_grid u1 S_cert

def checkEEntry (k eN qN : Nat) : Bool :=
  if Nat.beq k 0 then
    Nat.ble 5580000 eN
  else
    let num1 : Int := (eN : Int) * 10000 * G_grid * G_grid + cInt k * S_cert
    let den1 : Nat := S_cert * 9176 * G_grid * k
    intLe 0 num1 &&
    checkLog2InvLe qN S_cert num1.toNat den1 &&
    checkLog2InvLe (S_cert - qN) S_cert (eN * 10000 * G_grid) (S_cert * 9176 * k)

lemma checkHEntry_sound {m u0 u1 : Nat} (hchk : checkHEntry m u0 u1 = true)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    h u ≤ u * ((u0 : ℝ) / S_cert) + (1 - u) * ((u1 : ℝ) / S_cert) := by
  unfold checkHEntry at hchk
  have h1 := Bool.and_eq_true_iff.mp hchk
  obtain ⟨hm0, hmG, _, hlog0⟩ := log2_inv_le_of_check h1.1
  obtain ⟨_, _, _, hlog1⟩ := log2_inv_le_of_check h1.2
  have hG_pos : (0 : ℝ) < G_grid := by norm_num [G_grid]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hq0 : 0 < (m : ℝ) / G_grid := div_pos hm_pos hG_pos
  have hq1 : (m : ℝ) / G_grid < 1 := (div_lt_one hG_pos).mpr (by exact_mod_cast hmG)
  have hsub : 1 - (m : ℝ) / G_grid = ((G_grid - m : Nat) : ℝ) / G_grid := by
    rw [Nat.cast_sub (le_of_lt hmG)]
    field_simp [ne_of_gt hG_pos]
  have hinv0 : (1 : ℝ) / ((m : ℝ) / G_grid) = (G_grid : ℝ) / m := by
    field_simp [ne_of_gt hm_pos, ne_of_gt hG_pos]
  have hinv1 : (1 : ℝ) / (1 - (m : ℝ) / G_grid) = (G_grid : ℝ) / ((G_grid - m : Nat) : ℝ) := by
    rw [hsub]
    have hsub_pos : (0 : ℝ) < ((G_grid - m : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmG)
    field_simp [ne_of_gt hsub_pos, ne_of_gt hG_pos]
  have hgibbs := h_le_gibbs hu0 hu1 hq0 hq1
  rw [hinv0, hinv1] at hgibbs
  have m0 := mul_le_mul_of_nonneg_left hlog0 hu0
  have m1 := mul_le_mul_of_nonneg_left hlog1 (by linarith : 0 ≤ 1 - u)
  linarith

lemma checkEEntry_sound {k eN qN : Nat} (hchk : checkEEntry k eN qN = true) :
    E_lam lam0 ((k : ℝ) / G_grid) (cPoly ((k : ℝ) / G_grid)) ≤ (eN : ℝ) / S_cert := by
  unfold checkEEntry at hchk
  by_cases hk0 : Nat.beq k 0 = true
  · rw [hk0] at hchk
    simp only [↓reduceIte] at hchk
    have hk : k = 0 := Nat.eq_of_beq_eq_true hk0
    subst hk
    have hle : (5580000 : Nat) ≤ eN := Nat.le_of_ble_eq_true hchk
    have hleR : (5580000 : ℝ) ≤ eN := by exact_mod_cast hle
    have h0 : (0 : ℝ) / G_grid = 0 := by simp
    rw [Nat.cast_zero, h0]
    refine E_lam_zero_le lam0 (cPoly 0) ((eN : ℝ) / S_cert) (by positivity) ?_
    unfold cPoly S_cert
    linarith
  · rw [Bool.eq_false_iff.mpr hk0] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hk_pos_nat : 0 < k := Nat.pos_of_ne_zero (fun h => hk0 (by simp [h]))
    have h1 := Bool.and_eq_true_iff.mp hchk
    have h2 := Bool.and_eq_true_iff.mp h1.1
    have hnum1_nn : 0 ≤ (eN : Int) * 10000 * G_grid * G_grid + cInt k * S_cert := intLe_sound h2.1
    obtain ⟨hqN0, hqNS, _, hlog_q⟩ := log2_inv_le_of_check h2.2
    obtain ⟨_, _, _, hlog_1q⟩ := log2_inv_le_of_check h1.2
    have hS_pos : (0 : ℝ) < S_cert := by norm_num [S_cert]
    have hG_pos : (0 : ℝ) < G_grid := by norm_num [G_grid]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
    have hqN_pos : (0 : ℝ) < qN := Nat.cast_pos.mpr hqN0
    have hq0 : 0 < (qN : ℝ) / S_cert := div_pos hqN_pos hS_pos
    have hq1 : (qN : ℝ) / S_cert < 1 := (div_lt_one hS_pos).mpr (by exact_mod_cast hqNS)
    have hinv0 : (1 : ℝ) / ((qN : ℝ) / S_cert) = (S_cert : ℝ) / qN := by
      field_simp [ne_of_gt hqN_pos, ne_of_gt hS_pos]
    have hsub : 1 - (qN : ℝ) / S_cert = ((S_cert - qN : Nat) : ℝ) / S_cert := by
      rw [Nat.cast_sub (le_of_lt hqNS)]
      field_simp [ne_of_gt hS_pos]
    have hinv1 : (1 : ℝ) / (1 - (qN : ℝ) / S_cert) = (S_cert : ℝ) / ((S_cert - qN : Nat) : ℝ) := by
      rw [hsub]
      have hsub_pos : (0 : ℝ) < ((S_cert - qN : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqNS)
      field_simp [ne_of_gt hsub_pos, ne_of_gt hS_pos]
    have htoNat : (((((eN : Int) * 10000 * G_grid * G_grid + cInt k * S_cert).toNat : Nat) : ℝ)) =
        (eN : ℝ) * 10000 * G_grid * G_grid + (cInt k : ℝ) * S_cert := by
      have hInt : (((((eN : Int) * 10000 * G_grid * G_grid + cInt k * S_cert).toNat : Int))) =
          (eN : Int) * 10000 * G_grid * G_grid + cInt k * S_cert := Int.toNat_of_nonneg hnum1_nn
      have hR : (((((eN : Int) * 10000 * G_grid * G_grid + cInt k * S_cert).toNat : Int) : ℝ)) =
          (((eN : Int) * 10000 * G_grid * G_grid + cInt k * S_cert : Int) : ℝ) := by exact_mod_cast hInt
      push_cast at hR
      exact hR
    refine E_lam_pos_le (q := (qN : ℝ) / S_cert) (by norm_num [lam0]) (div_pos hk_pos hG_pos) hq0 hq1 ?_ ?_
    · rw [hinv0, cPoly_grid]
      rw [htoNat] at hlog_q
      have hw_pos : 0 < (1 - lam0) * ((k : ℝ) / G_grid) := by
        have : 0 < 1 - lam0 := by norm_num [lam0]
        positivity
      have hmul := mul_le_mul_of_nonneg_left hlog_q (le_of_lt hw_pos)
      have heq : (1 - lam0) * ((k : ℝ) / G_grid) *
          (((eN : ℝ) * 10000 * G_grid * G_grid + (cInt k : ℝ) * S_cert) /
            ((S_cert * 9176 * G_grid * k : Nat) : ℝ)) -
          (cInt k : ℝ) / (10000 * (G_grid : ℝ) ^ 2) = (eN : ℝ) / S_cert := by
        unfold lam0
        push_cast
        field_simp [ne_of_gt hS_pos, ne_of_gt hG_pos, ne_of_gt hk_pos]
        ring
      linarith
    · rw [hinv1]
      have hw_pos : 0 < (1 - lam0) * ((k : ℝ) / G_grid) := by
        have : 0 < 1 - lam0 := by norm_num [lam0]
        positivity
      have hmul := mul_le_mul_of_nonneg_left hlog_1q (le_of_lt hw_pos)
      have heq : (1 - lam0) * ((k : ℝ) / G_grid) *
          (((eN * 10000 * G_grid : Nat) : ℝ) / ((S_cert * 9176 * k : Nat) : ℝ)) =
          (eN : ℝ) / S_cert := by
        unfold lam0
        push_cast
        field_simp [ne_of_gt hS_pos, ne_of_gt hG_pos, ne_of_gt hk_pos]
        ring
      linarith

def hTree : TableTree := (.node 664 62496059 150814693 (.node 108 324511252 16079624 (.node 56 419264510 8113679 (.node 12 641503752 1700645 (.node 4 800000002 564659 (.node 2 900000002 282054 (.node 1 1000000002 140960 .empty .empty) (.node 3 841503752 423287 .empty .empty)) (.node 8 700000002 1131534 (.node 6 741503752 847818 .empty .empty) (.node 10 667807193 1415809 .empty .empty))) (.node 32 500000002 4580371 (.node 16 600000002 2272010 (.node 14 619264510 1986045 .empty .empty) (.node 24 541503752 3421574 .empty .empty)) (.node 48 441503752 6926269 (.node 40 467807193 5748552 .empty .empty) (.node 52 429956031 7518752 .empty .empty)))) (.node 80 367807193 11735698 (.node 72 383007502 10518226 (.node 64 400000002 9310943 (.node 60 409310943 8711069 .empty .empty) (.node 68 391253718 9913322 .empty .empty)) (.node 76 375207251 11125678 (.node 74 379054666 10821632 .empty .empty) (.node 78 371459781 11430365 .empty .empty))) (.node 96 341503752 14201903 (.node 88 354056841 12963531 (.node 84 360768260 12348308 .empty .empty) (.node 92 347643807 13581388 .empty .empty)) (.node 104 329956031 15450997 (.node 100 335614384 14825098 .empty .empty) .empty)))) (.node 320 167807193 54056841 (.node 152 275207251 23181570 (.node 124 304580371 18621883 (.node 116 314201903 17345154 (.node 112 319264510 16711001 .empty .empty) (.node 120 309310943 17982106 .empty .empty)) (.node 136 291253718 20558416 (.node 128 300000002 19264510 .empty .empty) (.node 144 283007502 21864031 .empty .empty))) (.node 208 229956031 32757468 (.node 176 254056841 27207957 (.node 160 267807193 24511252 .empty .empty) (.node 192 241503752 29956031 .empty .empty)) (.node 240 209310943 38529018 (.node 224 219264510 35614384 .empty .empty) (.node 288 183007502 47643807 .empty .empty)))) (.node 560 87071701 114201903 (.node 448 119264510 83007502 (.node 384 141503752 67807193 (.node 352 154056841 60768260 .empty .empty) (.node 416 129956031 75207251 .empty .empty)) (.node 528 95560591 104580371 (.node 480 109310943 91253718 .empty .empty) (.node 544 91253718 109310943 .empty .empty))) (.node 624 71459781 135614384 (.node 592 79054666 124511252 (.node 576 83007502 119264510 .empty .empty) (.node 608 75207251 129956031 .empty .empty)) (.node 656 64244802 147643807 (.node 648 66015002 144541117 .empty .empty) .empty))))) (.node 956 9913322 391253718 (.node 744 46084121 187071701 (.node 708 53239447 169621928 (.node 692 56537180 162496059 (.node 680 59060909 157373527 (.node 672 60768260 154056841 .empty .empty) (.node 688 57373527 160768260 .empty .empty)) (.node 700 54878891 166015002 (.node 696 55705653 164244802 .empty .empty) (.node 704 54056841 167807193 .empty .empty))) (.node 724 50015414 177118133 (.node 716 51618425 173321348 (.node 712 52426659 171459781 .empty .empty) (.node 720 50814693 175207251 .empty .empty)) (.node 732 48430019 181017547 (.node 728 49220538 179054666 .empty .empty) (.node 736 47643807 183007502 .empty .empty)))) (.node 880 21864031 283007502 (.node 800 35614384 219264510 (.node 760 43014442 195560591 (.node 752 44541117 191253718 .empty .empty) (.node 784 38529018 209310943 .empty .empty)) (.node 848 27207957 254056841 (.node 816 32757468 229956031 .empty .empty) (.node 864 24511252 267807193 .empty .empty))) (.node 944 11735698 367807193 (.node 928 14201903 341503752 (.node 912 16711001 319264510 .empty .empty) (.node 936 12963531 354056841 .empty .empty)) (.node 952 10518226 383007502 (.node 948 11125678 375207251 .empty .empty) .empty)))) (.node 994 4289798 509310943 (.node 980 6336209 454056841 (.node 972 7518752 429956031 (.node 968 8113679 419264510 (.node 964 8711069 409310943 .empty .empty) (.node 970 7815909 424511252 .empty .empty)) (.node 976 6926269 441503752 (.node 974 7222206 435614384 .empty .empty) (.node 978 6630937 447643807 .empty .empty))) (.node 988 5163279 483007502 (.node 984 5748552 467807193 (.node 982 6042081 460768260 .empty .empty) (.node 986 5455619 475207251 .empty .empty)) (.node 992 4580371 500000002 (.node 990 4871531 491253718 .empty .empty) .empty))) (.node 1003 2989413 560768260 (.node 999 3565916 535614384 (.node 997 3855033 524511252 (.node 996 3999809 519264510 .empty .empty) (.node 998 3710402 529956031 .empty .empty)) (.node 1001 3277377 547643807 (.node 1000 3421574 541503752 .empty .empty) (.node 1002 3133323 554056841 .empty .empty))) (.node 1012 1700645 641503752 (.node 1006 2558544 583007502 (.node 1004 2845647 567807193 .empty .empty) (.node 1008 2272010 600000002 .empty .empty)) (.node 1020 564659 800000002 (.node 1016 1131534 700000002 .empty .empty) .empty))))))

def eTree : TableTree := (.node 672 103543156 69634313 (.node 112 26684693 84165215 (.node 56 16090504 89166862 (.node 12 7728377 99313772 (.node 4 6296673 99999485 (.node 2 5938683 99999999 (.node 0 5580000 50000000 .empty .empty) .empty) (.node 8 7010146 99886158 .empty .empty)) (.node 32 11470707 93751064 (.node 16 8457543 98324071 .empty .empty) (.node 48 14549051 90411270 .empty .empty))) (.node 80 20683053 86464391 (.node 72 19159378 87233655 (.node 64 17628031 88123041 .empty .empty) (.node 76 19922247 86835774 .empty .empty)) (.node 96 23703626 85190799 (.node 88 22198040 85789791 .empty .empty) (.node 104 25199301 84652971 .empty .empty)))) (.node 384 70567506 75864724 (.node 192 40936373 80780134 (.node 144 32518885 82567045 (.node 128 29623602 83307206 (.node 120 28159529 83718896 .empty .empty) .empty) (.node 160 35369711 81912523 .empty .empty)) (.node 256 51527246 78921772 (.node 224 46322139 79802358 .empty .empty) (.node 320 61400090 77331530 .empty .empty))) (.node 576 94001363 71701497 (.node 512 86850370 73075148 (.node 448 79045181 74456854 .empty .empty) (.node 544 90506465 72388102 .empty .empty)) (.node 640 100517239 70325371 (.node 608 97337472 71014210 .empty .empty) (.node 656 102049272 69980155 .empty .empty))))) (.node 960 124279696 63262961 (.node 768 111723195 67543298 (.node 720 107799087 68592477 (.node 704 106417743 68940522 (.node 696 105713144 69114249 (.node 688 104999207 69287786 .empty .empty) .empty) (.node 712 107113045 68766600 .empty .empty)) (.node 736 109143560 68243612 (.node 728 108475912 68418149 .empty .empty) (.node 752 110451487 67893895 .empty .empty))) (.node 896 120632701 64704952 (.node 832 116454422 66131721 (.node 800 114159266 66839378 .empty .empty) (.node 864 118611336 65420254 .empty .empty)) (.node 944 123416557 63624863 (.node 928 122521243 63985836 .empty .empty) (.node 952 123852127 63444027 .empty .empty)))) (.node 996 126105896 62445345 (.node 980 125313893 62809293 (.node 972 124906140 62990931 (.node 968 124699305 63081664 .empty .empty) (.node 976 125111000 62900140 .empty .empty)) (.node 988 125713799 62627431 (.node 984 125514824 62718390 .empty .empty) (.node 992 125910820 62536415 .empty .empty))) (.node 1004 126490231 62263038 (.node 1000 126299032 62354219 (.node 998 126202707 62399789 .empty .empty) (.node 1002 126394872 62308635 .empty .empty)) (.node 1016 127052273 61989167 (.node 1008 126679501 62171802 .empty .empty) (.node 1024 127417393 61806317 .empty .empty))))))

lemma hTree_ok : hTree.all checkHEntry = true := rfl
lemma eTree_ok : eTree.all checkEEntry = true := rfl

/-! ### 1D convexity-chord bracket bound & 2D box cover soundness -/

lemma bracket_sound {xL xU : Nat} {yM u0 u1 eL eU : ℝ}
    (hxLU : xL < xU) (hxU_le : xU ≤ G_grid) (hyM : yM ∈ Set.Icc (0 : ℝ) 1)
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, h x ≤ x * u0 + (1 - x) * u1)
    (heL : E_lam lam0 ((xL : ℝ) / G_grid) (cPoly ((xL : ℝ) / G_grid)) ≤ eL)
    (heU : E_lam lam0 ((xU : ℝ) / G_grid) (cPoly ((xU : ℝ) / G_grid)) ≤ eU)
    {x : ℝ} (hxL : (xL : ℝ) / G_grid ≤ x) (hxU : x ≤ (xU : ℝ) / G_grid) :
    let xL' := (xL : ℝ) / G_grid
    let xU' := (xU : ℝ) / G_grid
    lam0 * h x + E_lam lam0 x (cPoly x) + cPoly x * yM + cPoly yM * x ≤
      max (lam0 * (xL' * u0 + (1 - xL') * u1) + eL + cPoly xL' * yM + cPoly yM * xL')
          (lam0 * (xU' * u0 + (1 - xU') * u1) + eU + cPoly xU' * yM + cPoly yM * xU') +
        (503 / 1600 : ℝ) * (xU' - xL') ^ 2 * (1 - yM) := by
  intro xL' xU'
  have hG_pos : (0 : ℝ) < G_grid := by norm_num [G_grid]
  have hxL_lt : xL' < xU' := div_lt_div_of_pos_right (by exact_mod_cast hxLU) hG_pos
  have hw_pos : 0 < xU' - xL' := sub_pos.mpr hxL_lt
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : (0 : ℝ) ≤ xL' := div_nonneg (Nat.cast_nonneg xL) (le_of_lt hG_pos)
    have h1 : xU' ≤ 1 := (div_le_one hG_pos).mpr (by exact_mod_cast hxU_le)
    exact ⟨le_trans h0 hxL, le_trans hxU h1⟩
  let t : ℝ := (x - xL') / (xU' - xL')
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxL) (le_of_lt hw_pos)
  have ht1 : t ≤ 1 := (div_le_one hw_pos).mpr (sub_le_sub_right hxU xL')
  have hx_eq : x = (1 - t) * xL' + t * xU' := by
    simp only [t]; field_simp [ne_of_gt hw_pos]; ring
  let c_lin : ℝ := (1 - t) * cPoly xL' + t * cPoly xU'
  have hdiff : c_lin - cPoly x = (503 / 400 : ℝ) * t * (1 - t) * (xU' - xL') ^ 2 := by
    simp only [c_lin, hx_eq, cPoly]; ring
  have ht_quad_nn : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  have ht_quad_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hε_nn : 0 ≤ c_lin - cPoly x := by rw [hdiff]; positivity
  have hε_le : c_lin - cPoly x ≤ (503 / 1600 : ℝ) * (xU' - xL') ^ 2 := by
    rw [hdiff]
    have hsq : 0 ≤ (xU' - xL') ^ 2 := sq_nonneg _
    nlinarith
  -- Bound E_lam lam0 x (cPoly x) using csSup_le over a_hat ∈ [0, 1]
  have hlam0_nn : 0 ≤ lam0 := by norm_num [lam0]
  have hhx := mul_le_mul_of_nonneg_left (hh x hx_mem) hlam0_nn
  set M := max (lam0 * (xL' * u0 + (1 - xL') * u1) + eL + cPoly xL' * yM + cPoly yM * xL')
               (lam0 * (xU' * u0 + (1 - xU') * u1) + eU + cPoly xU' * yM + cPoly yM * xU')
  have hE_bound : E_lam lam0 x (cPoly x) ≤
      M + (503 / 1600 : ℝ) * (xU' - xL') ^ 2 * (1 - yM) -
        (lam0 * (x * u0 + (1 - x) * u1) + cPoly x * yM + cPoly yM * x) := by
    refine csSup_le ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h_zero]⟩⟩ ?_
    rintro _ ⟨a_hat, ha, rfl⟩
    have hε_term : (c_lin - cPoly x) * (a_hat - yM) ≤ (503 / 1600 : ℝ) * (xU' - xL') ^ 2 * (1 - yM) := by
      have h1 : (c_lin - cPoly x) * (a_hat - yM) ≤ (c_lin - cPoly x) * (1 - yM) :=
        mul_le_mul_of_nonneg_left (by linarith [ha.2]) hε_nn
      have h2 : (c_lin - cPoly x) * (1 - yM) ≤ (503 / 1600 : ℝ) * (xU' - xL') ^ 2 * (1 - yM) :=
        mul_le_mul_of_nonneg_right hε_le (by linarith [hyM.2])
      linarith
    have hEL := le_trans (le_E_lam lam0 xL' (cPoly xL') ha) heL
    have hEU := le_trans (le_E_lam lam0 xU' (cPoly xU') ha) heU
    have hsplit :
        lam0 * (x * u0 + (1 - x) * u1) + ((1 - lam0) * x * h a_hat - cPoly x * a_hat) +
          cPoly x * yM + cPoly yM * x =
        (1 - t) * (lam0 * (xL' * u0 + (1 - xL') * u1) + ((1 - lam0) * xL' * h a_hat - cPoly xL' * a_hat) +
          cPoly xL' * yM + cPoly yM * xL') +
        t * (lam0 * (xU' * u0 + (1 - xU') * u1) + ((1 - lam0) * xU' * h a_hat - cPoly xU' * a_hat) +
          cPoly xU' * yM + cPoly yM * xU') +
        (c_lin - cPoly x) * (a_hat - yM) := by
      simp only [c_lin, hx_eq]; ring
    have hL_le : lam0 * (xL' * u0 + (1 - xL') * u1) + ((1 - lam0) * xL' * h a_hat - cPoly xL' * a_hat) +
        cPoly xL' * yM + cPoly yM * xL' ≤ M :=
      le_trans (by linarith) (le_max_left _ _)
    have hU_le : lam0 * (xU' * u0 + (1 - xU') * u1) + ((1 - lam0) * xU' * h a_hat - cPoly xU' * a_hat) +
        cPoly xU' * yM + cPoly yM * xU' ≤ M :=
      le_trans (by linarith) (le_max_right _ _)
    have hconv : (1 - t) * (lam0 * (xL' * u0 + (1 - xL') * u1) +
        ((1 - lam0) * xL' * h a_hat - cPoly xL' * a_hat) + cPoly xL' * yM + cPoly yM * xL') +
        t * (lam0 * (xU' * u0 + (1 - xU') * u1) +
        ((1 - lam0) * xU' * h a_hat - cPoly xU' * a_hat) + cPoly xU' * yM + cPoly yM * xU') ≤ M := by
      have c1 := mul_le_mul_of_nonneg_left hL_le (by linarith : 0 ≤ 1 - t)
      have c2 := mul_le_mul_of_nonneg_left hU_le ht0
      linarith
    linarith
  linarith

inductive CoverTree where
  | leaf
  | diag (ll lu uu : CoverTree)
  | splitA (l r : CoverTree)
  | splitB (l r : CoverTree)

def TARGET_SCALED : Int := 127828 * 10000000 * (G_grid : Int) * G_grid * G_grid

def checkLeafCore (aL aU bL bU aM bM ua0 ua1 ub0 ub1 eaL eaU ebL ebU : Nat) : Bool :=
  Nat.blt aL aU && Nat.blt bL bU && Nat.ble aU G_grid && Nat.ble bU G_grid &&
  Nat.beq ((aL + aU) % 2) 0 && Nat.beq ((bL + bU) % 2) 0 &&
  let caL := cInt aL; let caU := cInt aU; let caM := cInt aM
  let cbL := cInt bL; let cbU := cInt bU; let cbM := cInt bM
  let gI : Int := G_grid
  let sI : Int := S_cert
  let lhaL : Int := 824 * ((aL : Int) * ua0 + (gI - aL) * ua1) * gI * gI
  let lhaU : Int := 824 * ((aU : Int) * ua0 + (gI - aU) * ua1) * gI * gI
  let lhbL : Int := 824 * ((bL : Int) * ub0 + (gI - bL) * ub1) * gI * gI
  let lhbU : Int := 824 * ((bU : Int) * ub0 + (gI - bU) * ub1) * gI * gI
  let g3 : Int := gI * gI * gI
  let valBL := lhbL + (ebL : Int) * 10000 * g3 + cbL * aM * sI + caM * bL * sI
  let valBU := lhbU + (ebU : Int) * 10000 * g3 + cbU * aM * sI + caM * bU * sI
  let dqb := 12575 * ((bU - bL : Nat) : Int) * (bU - bL : Nat) * (gI - aM) * 25000000
  let ubB := intMax valBL valBU + dqb
  let valAL := lhaL + (eaL : Int) * 10000 * g3 + caL * bM * sI + cbM * aL * sI
  let valAU := lhaU + (eaU : Int) * 10000 * g3 + caU * bM * sI + cbM * aU * sI
  let dqa := 12575 * ((aU - aL : Nat) : Int) * (aU - aL : Nat) * (gI - bM) * 25000000
  let ubA := intMax valAL valAU + dqa
  let lcb := intMax (intAbs (-18389 * gI + 12575 * ((bL + bM : Nat) : Int)))
                    (intAbs (-18389 * gI + 12575 * ((bU + bM : Nat) : Int)))
  let lca := intMax (intAbs (-18389 * gI + 12575 * ((aL + aM : Nat) : Int)))
                    (intAbs (-18389 * gI + 12575 * ((aU + aM : Nat) : Int)))
  let rem := (lcb + lca) * ((aU - aL : Nat) : Int) * ((bU - bL : Nat) : Int) * 25000000
  intLe (ubB + ubA - cbM * aM * sI - caM * bM * sI + rem) TARGET_SCALED

def checkLeaf (aL aU bL bU : Nat) : Bool :=
  let aM := (aL + aU) / 2
  let bM := (bL + bU) / 2
  match hTree.lookup aM, hTree.lookup bM, eTree.lookup aL, eTree.lookup aU, eTree.lookup bL, eTree.lookup bU with
  | some (ua0, ua1), some (ub0, ub1), some (eaL, _), some (eaU, _), some (ebL, _), some (ebU, _) =>
    checkLeafCore aL aU bL bU aM bM ua0 ua1 ub0 ub1 eaL eaU ebL ebU
  | _, _, _, _, _, _ => false

def checkTree : CoverTree → Nat → Nat → Nat → Nat → Bool
  | .leaf, aL, aU, bL, bU => checkLeaf aL aU bL bU
  | .diag ll lu uu, aL, aU, bL, bU =>
    let aM := (aL + aU) / 2
    Nat.beq aL bL && Nat.beq aU bU && Nat.beq ((aL + aU) % 2) 0 &&
    checkTree ll aL aM bL aM && checkTree lu aL aM aM bU && checkTree uu aM aU aM bU
  | .splitA l r, aL, aU, bL, bU =>
    let aM := (aL + aU) / 2
    Nat.beq ((aL + aU) % 2) 0 &&
    checkTree l aL aM bL bU && checkTree r aM aU bL bU
  | .splitB l r, aL, aU, bL, bU =>
    let bM := (bL + bU) / 2
    Nat.beq ((bL + bU) % 2) 0 &&
    checkTree l aL aU bL bM && checkTree r aL aU bM bU

def rootTree : CoverTree := (.diag (.diag .leaf .leaf (.diag .leaf .leaf .leaf)) (.splitB (.splitA (.splitB .leaf (.splitA .leaf .leaf)) (.splitB (.splitA .leaf (.splitB .leaf .leaf)) (.splitA (.splitB .leaf .leaf) (.splitB (.splitA .leaf .leaf) (.splitA .leaf (.splitB .leaf .leaf)))))) (.splitA (.splitB (.splitA (.splitB .leaf (.splitA .leaf .leaf)) (.splitB .leaf (.splitA (.splitB .leaf .leaf) (.splitB .leaf .leaf)))) (.splitA (.splitB (.splitA (.splitB .leaf (.splitA .leaf (.splitB .leaf .leaf))) (.splitB (.splitA .leaf .leaf) (.splitA (.splitB .leaf (.splitA .leaf .leaf)) (.splitB .leaf (.splitA (.splitB .leaf .leaf) .leaf))))) (.splitA (.splitA (.splitB (.splitA (.splitB .leaf (.splitB .leaf (.splitA (.splitA .leaf .leaf) (.splitA .leaf .leaf)))) (.splitB .leaf (.splitB .leaf .leaf))) (.splitA (.splitB (.splitA (.splitB (.splitA (.splitB (.splitA .leaf .leaf) (.splitA .leaf .leaf)) (.splitB .leaf .leaf)) (.splitA (.splitB (.splitA .leaf .leaf) .leaf) (.splitB .leaf .leaf))) (.splitB (.splitA (.splitB .leaf .leaf) .leaf) (.splitA (.splitB .leaf .leaf) .leaf))) (.splitB (.splitA .leaf .leaf) .leaf)) (.splitB (.splitB .leaf .leaf) (.splitB .leaf .leaf)))) (.splitB (.splitB (.splitA .leaf (.splitB .leaf .leaf)) (.splitA (.splitB .leaf .leaf) (.splitA (.splitB .leaf .leaf) (.splitB .leaf .leaf)))) (.splitB (.splitA (.splitB .leaf .leaf) (.splitB .leaf .leaf)) (.splitA .leaf .leaf)))) (.splitB (.splitA (.splitB (.splitA (.splitB .leaf (.splitA .leaf (.splitB .leaf .leaf))) (.splitB (.splitA .leaf .leaf) (.splitA (.splitB .leaf .leaf) (.splitB .leaf .leaf)))) (.splitA (.splitB (.splitA (.splitB .leaf .leaf) (.splitA .leaf .leaf)) (.splitA .leaf (.splitB .leaf .leaf))) (.splitB (.splitA (.splitB .leaf .leaf) (.splitB .leaf .leaf)) (.splitA (.splitB .leaf .leaf) .leaf)))) (.splitA (.splitB (.splitB (.splitA .leaf .leaf) (.splitA .leaf .leaf)) (.splitB (.splitA (.splitB .leaf .leaf) .leaf) .leaf)) (.splitB (.splitA .leaf .leaf) (.splitB .leaf .leaf)))) (.splitA (.splitB (.splitA (.splitB .leaf .leaf) (.splitB .leaf .leaf)) .leaf) (.splitB (.splitA .leaf .leaf) .leaf))))) (.splitA (.splitB (.splitB (.splitA .leaf .leaf) (.splitA (.splitB .leaf (.splitA .leaf .leaf)) (.splitB .leaf .leaf))) (.splitB (.splitA (.splitB (.splitA .leaf .leaf) (.splitA .leaf .leaf)) (.splitB .leaf .leaf)) (.splitA (.splitB .leaf .leaf) .leaf))) (.splitB (.splitB .leaf (.splitA .leaf .leaf)) (.splitB (.splitA .leaf .leaf) .leaf))))) (.splitA (.splitB (.splitB (.splitA .leaf .leaf) (.splitA (.splitB .leaf .leaf) (.splitB .leaf .leaf))) (.splitB (.splitA (.splitB .leaf .leaf) (.splitB .leaf .leaf)) (.splitA (.splitB .leaf .leaf) .leaf))) (.splitB (.splitB (.splitA (.splitB .leaf .leaf) (.splitB .leaf .leaf)) (.splitA .leaf (.splitB .leaf .leaf))) (.splitB (.splitA .leaf .leaf) .leaf))))) (.diag (.diag (.diag .leaf .leaf .leaf) (.splitB (.splitA .leaf (.splitB .leaf (.splitA .leaf .leaf))) (.splitA (.splitB .leaf (.splitA .leaf .leaf)) (.splitA (.splitB .leaf .leaf) (.splitB (.splitB .leaf .leaf) .leaf)))) (.diag (.diag .leaf (.splitB .leaf (.splitA .leaf .leaf)) (.diag .leaf .leaf (.diag .leaf .leaf .leaf))) (.splitA (.splitB (.splitA (.splitB .leaf .leaf) (.splitB .leaf .leaf)) (.splitB (.splitA .leaf .leaf) .leaf)) (.splitB (.splitA (.splitB (.splitB .leaf .leaf) .leaf) (.splitB (.splitA .leaf .leaf) (.splitB .leaf .leaf))) (.splitB (.splitA .leaf .leaf) .leaf))) (.diag (.diag (.diag .leaf .leaf .leaf) (.splitB .leaf .leaf) .leaf) (.splitB (.splitA .leaf .leaf) .leaf) .leaf))) (.splitB (.splitA (.splitB (.splitA (.splitB .leaf .leaf) (.splitB (.splitA .leaf .leaf) .leaf)) (.splitA (.splitB .leaf .leaf) .leaf)) (.splitB (.splitA (.splitB (.splitA .leaf .leaf) .leaf) (.splitB (.splitA .leaf .leaf) .leaf)) (.splitA .leaf .leaf))) (.splitA (.splitB .leaf .leaf) (.splitB .leaf .leaf))) (.diag (.diag .leaf .leaf .leaf) (.splitB (.splitA .leaf .leaf) (.splitA .leaf .leaf)) (.diag .leaf (.splitA .leaf (.splitB .leaf .leaf)) (.diag (.diag .leaf .leaf (.diag .leaf .leaf .leaf)) (.splitB (.splitA .leaf (.splitA .leaf (.splitB .leaf (.splitB .leaf .leaf)))) (.splitA .leaf (.splitB .leaf .leaf))) (.diag (.diag (.diag .leaf .leaf (.diag .leaf .leaf .leaf)) (.splitB (.splitA .leaf (.splitB (.splitA .leaf .leaf) .leaf)) (.splitA .leaf .leaf)) (.diag (.diag .leaf .leaf .leaf) .leaf .leaf)) (.splitB (.splitA .leaf .leaf) .leaf) (.diag .leaf .leaf .leaf)))))))

lemma tree_ok : checkTree rootTree 0 G_grid 0 G_grid = true := rfl

lemma max_div_of_pos {x y c : ℝ} (hc : 0 < c) : max (x / c) (y / c) = max x y / c := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (le_of_lt hc))]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (le_of_lt hc))]

lemma val_scaled_eq (x y u0 u1 e : Nat) :
    lam0 * (((x : ℝ) / G_grid) * ((u0 : ℝ) / S_cert) + (1 - (x : ℝ) / G_grid) * ((u1 : ℝ) / S_cert)) +
      (e : ℝ) / S_cert + cPoly ((x : ℝ) / G_grid) * ((y : ℝ) / G_grid) +
      cPoly ((y : ℝ) / G_grid) * ((x : ℝ) / G_grid) =
    (((824 * ((x : Int) * u0 + ((G_grid : Int) - x) * u1) * (G_grid : Int) * (G_grid : Int) +
      (e : Int) * 10000 * ((G_grid : Int) * (G_grid : Int) * (G_grid : Int)) +
      cInt x * y * (S_cert : Int) + cInt y * x * (S_cert : Int) : Int) : ℝ)) /
      ((1000000000000 : ℝ) * (G_grid : ℝ) ^ 3) := by
  have hG_pos : (0 : ℝ) < G_grid := by norm_num [G_grid]
  simp only [cPoly_grid, lam0, S_cert]
  push_cast
  field_simp [ne_of_gt hG_pos]
  ring

lemma dq_scaled_eq {xL xU : Nat} (hx : xL < xU) (yM : Nat) :
    (503 / 1600 : ℝ) * ((xU : ℝ) / G_grid - (xL : ℝ) / G_grid) ^ 2 * (1 - (yM : ℝ) / G_grid) =
    (((12575 * ((xU - xL : Nat) : Int) * ((xU - xL : Nat) : Int) * ((G_grid : Int) - yM) * 25000000 : Int) : ℝ)) /
      ((1000000000000 : ℝ) * (G_grid : ℝ) ^ 3) := by
  have hG_pos : (0 : ℝ) < G_grid := by norm_num [G_grid]
  have hsub : (xU : ℝ) / G_grid - (xL : ℝ) / G_grid = ((xU - xL : Nat) : ℝ) / G_grid := by
    rw [Nat.cast_sub (le_of_lt hx)]; ring
  rw [hsub]
  push_cast
  field_simp [ne_of_gt hG_pos]
  ring

lemma mid_scaled_eq (x y : Nat) :
    cPoly ((x : ℝ) / G_grid) * ((y : ℝ) / G_grid) =
    (((cInt x * y * (S_cert : Int) : Int) : ℝ)) / ((1000000000000 : ℝ) * (G_grid : ℝ) ^ 3) := by
  have hG_pos : (0 : ℝ) < G_grid := by norm_num [G_grid]
  simp only [cPoly_grid, S_cert]
  push_cast
  field_simp [ne_of_gt hG_pos]
  ring

lemma bil_rem_bound {xL xU yL yU : Nat} (hx : xL < xU) (hy : yL < yU)
    (hx_even : (xL + xU) % 2 = 0) (hy_even : (yL + yU) % 2 = 0)
    {x y : ℝ}
    (hxL : (xL : ℝ) / G_grid ≤ x) (hxU : x ≤ (xU : ℝ) / G_grid)
    (hyL : (yL : ℝ) / G_grid ≤ y) (hyU : y ≤ (yU : ℝ) / G_grid) :
    (cPoly x - cPoly ((((xL + xU) / 2 : Nat) : ℝ) / G_grid)) *
      (y - ((((yL + yU) / 2 : Nat) : ℝ) / G_grid)) ≤
    ((intMax (intAbs (-18389 * (G_grid : Int) + 12575 * ((xL + (xL + xU) / 2 : Nat) : Int)))
             (intAbs (-18389 * (G_grid : Int) + 12575 * ((xU + (xL + xU) / 2 : Nat) : Int))) : Int) : ℝ) *
      (((xU - xL : Nat) : ℝ) * ((yU - yL : Nat) : ℝ) * 25000000) /
      ((1000000000000 : ℝ) * (G_grid : ℝ) ^ 3) := by
  have hG_pos : (0 : ℝ) < G_grid := by norm_num [G_grid]
  set xM := (xL + xU) / 2
  set yM := (yL + yU) / 2
  let xL' : ℝ := (xL : ℝ) / G_grid
  let xU' : ℝ := (xU : ℝ) / G_grid
  let xM' : ℝ := (xM : ℝ) / G_grid
  let yL' : ℝ := (yL : ℝ) / G_grid
  let yU' : ℝ := (yU : ℝ) / G_grid
  let yM' : ℝ := (yM : ℝ) / G_grid
  have hxM_eq : xM' = (xL' + xU') / 2 := by
    have hR : (2 : ℝ) * xM = (xL : ℝ) + xU := by exact_mod_cast (show 2 * xM = xL + xU by omega)
    simp only [xM', xL', xU']; rw [← add_div, ← hR]; ring
  have hyM_eq : yM' = (yL' + yU') / 2 := by
    have hR : (2 : ℝ) * yM = (yL : ℝ) + yU := by exact_mod_cast (show 2 * yM = yL + yU by omega)
    simp only [yM', yL', yU']; rw [← add_div, ← hR]; ring
  have hcx_diff : cPoly x - cPoly xM' =
      (-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (x + xM')) * (x - xM') := by
    unfold cPoly; ring
  have hlinL : -(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xL' + xM') ≤
      -(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (x + xM') := by linarith
  have hlinU : -(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (x + xM') ≤
      -(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xU' + xM') := by linarith
  have hlin_abs : |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (x + xM')| ≤
      max |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xL' + xM')|
          |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xU' + xM')| := by
    rw [abs_le]
    constructor
    · have h1 := neg_abs_le (-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xL' + xM'))
      have h2 := le_max_left |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xL' + xM')|
                             |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xU' + xM')|
      linarith
    · have h1 := le_abs_self (-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xU' + xM'))
      have h2 := le_max_right |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xL' + xM')|
                              |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xU' + xM')|
      linarith
  have hdx : |x - xM'| ≤ (xU' - xL') / 2 := by rw [abs_le]; constructor <;> linarith
  have hdy : |y - yM'| ≤ (yU' - yL') / 2 := by rw [abs_le]; constructor <;> linarith
  have hprod1 : (cPoly x - cPoly xM') * (y - yM') ≤
      |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (x + xM')| * |x - xM'| * |y - yM'| := by
    calc (cPoly x - cPoly xM') * (y - yM')
      _ ≤ |(cPoly x - cPoly xM') * (y - yM')| := le_abs_self _
      _ = |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (x + xM')| * |x - xM'| * |y - yM'| := by
          rw [hcx_diff, abs_mul, abs_mul]
  have hprod2 : |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (x + xM')| * |x - xM'| * |y - yM'| ≤
      max |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xL' + xM')|
          |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xU' + xM')| *
        ((xU' - xL') / 2) * ((yU' - yL') / 2) := by
    have h1 := mul_le_mul hlin_abs hdx (abs_nonneg _) (le_trans (abs_nonneg _) hlin_abs)
    exact mul_le_mul h1 hdy (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) hlin_abs) (by linarith))
  have hscaleL : -(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xL' + xM') =
      ((-18389 * (G_grid : Int) + 12575 * ((xL + xM : Nat) : Int) : Int) : ℝ) / (10000 * G_grid) := by
    simp only [xL', xM']; push_cast; field_simp [ne_of_gt hG_pos]; ring
  have hscaleU : -(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xU' + xM') =
      ((-18389 * (G_grid : Int) + 12575 * ((xU + xM : Nat) : Int) : Int) : ℝ) / (10000 * G_grid) := by
    simp only [xU', xM']; push_cast; field_simp [ne_of_gt hG_pos]; ring
  have hmax_eq : max |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xL' + xM')|
      |-(18389 / 10000 : ℝ) + (503 / 400 : ℝ) * (xU' + xM')| =
      ((intMax (intAbs (-18389 * (G_grid : Int) + 12575 * ((xL + xM : Nat) : Int)))
               (intAbs (-18389 * (G_grid : Int) + 12575 * ((xU + xM : Nat) : Int))) : Int) : ℝ) /
        (10000 * G_grid) := by
    rw [hscaleL, hscaleU, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10000 * G_grid),
        max_div_of_pos (by positivity : (0 : ℝ) < 10000 * G_grid),
        intMax_eq, intAbs_eq, intAbs_eq]
  have hsubX : xU' - xL' = ((xU - xL : Nat) : ℝ) / G_grid := by
    simp only [xU', xL']; rw [Nat.cast_sub (le_of_lt hx)]; ring
  have hsubY : yU' - yL' = ((yU - yL : Nat) : ℝ) / G_grid := by
    simp only [yU', yL']; rw [Nat.cast_sub (le_of_lt hy)]; ring
  rw [hmax_eq, hsubX, hsubY] at hprod2
  have hrew :
      ((intMax (intAbs (-18389 * (G_grid : Int) + 12575 * ((xL + xM : Nat) : Int)))
               (intAbs (-18389 * (G_grid : Int) + 12575 * ((xU + xM : Nat) : Int))) : Int) : ℝ) /
        (10000 * G_grid) *
        (((xU - xL : Nat) : ℝ) / G_grid / 2) * (((yU - yL : Nat) : ℝ) / G_grid / 2) =
      ((intMax (intAbs (-18389 * (G_grid : Int) + 12575 * ((xL + xM : Nat) : Int)))
               (intAbs (-18389 * (G_grid : Int) + 12575 * ((xU + xM : Nat) : Int))) : Int) : ℝ) *
        (((xU - xL : Nat) : ℝ) * ((yU - yL : Nat) : ℝ) * 25000000) /
        ((1000000000000 : ℝ) * (G_grid : ℝ) ^ 3) := by
    field_simp [ne_of_gt hG_pos]; ring
  linarith

lemma checkLeafCore_sound {aL aU bL bU ua0 ua1 ub0 ub1 eaL eaU ebL ebU : Nat}
    (hchk : checkLeafCore aL aU bL bU ((aL + aU) / 2) ((bL + bU) / 2) ua0 ua1 ub0 ub1 eaL eaU ebL ebU = true)
    (hhA : ∀ u ∈ Set.Icc (0 : ℝ) 1, h u ≤ u * ((ua0 : ℝ) / S_cert) + (1 - u) * ((ua1 : ℝ) / S_cert))
    (hhB : ∀ u ∈ Set.Icc (0 : ℝ) 1, h u ≤ u * ((ub0 : ℝ) / S_cert) + (1 - u) * ((ub1 : ℝ) / S_cert))
    (hEA_L : E_lam lam0 ((aL : ℝ) / G_grid) (cPoly ((aL : ℝ) / G_grid)) ≤ (eaL : ℝ) / S_cert)
    (hEA_U : E_lam lam0 ((aU : ℝ) / G_grid) (cPoly ((aU : ℝ) / G_grid)) ≤ (eaU : ℝ) / S_cert)
    (hEB_L : E_lam lam0 ((bL : ℝ) / G_grid) (cPoly ((bL : ℝ) / G_grid)) ≤ (ebL : ℝ) / S_cert)
    (hEB_U : E_lam lam0 ((bU : ℝ) / G_grid) (cPoly ((bU : ℝ) / G_grid)) ≤ (ebU : ℝ) / S_cert)
    {a b : ℝ} (haL : (aL : ℝ) / G_grid ≤ a) (haU : a ≤ (aU : ℝ) / G_grid)
    (hbL : (bL : ℝ) / G_grid ≤ b) (hbU : b ≤ (bU : ℝ) / G_grid) :
    S_sym lam0 cPoly a b ≤ (63914 : ℝ) / 100000 := by
  set aM := (aL + aU) / 2
  set bM := (bL + bU) / 2
  unfold checkLeafCore at hchk
  have h1 := Bool.and_eq_true_iff.mp hchk
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  have h4 := Bool.and_eq_true_iff.mp h3.1
  have h5 := Bool.and_eq_true_iff.mp h4.1
  have h6 := Bool.and_eq_true_iff.mp h5.1
  have haLU : aL < aU := lt_of_blt_eq_true h6.1
  have hbLU : bL < bU := lt_of_blt_eq_true h6.2
  have haU_le : aU ≤ G_grid := Nat.le_of_ble_eq_true h5.2
  have hbU_le : bU ≤ G_grid := Nat.le_of_ble_eq_true h4.2
  have ha_even : (aL + aU) % 2 = 0 := Nat.eq_of_beq_eq_true h3.2
  have hb_even : (bL + bU) % 2 = 0 := Nat.eq_of_beq_eq_true h2.2
  have hineq_int := intLe_sound h1.2
  have hG_pos : (0 : ℝ) < G_grid := by norm_num [G_grid]
  set M_scale : ℝ := (1000000000000 : ℝ) * (G_grid : ℝ) ^ 3
  have hM_pos : 0 < M_scale := by positivity
  let aM' : ℝ := (aM : ℝ) / G_grid
  let bM' : ℝ := (bM : ℝ) / G_grid
  have haM_mem : aM' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg aM) (le_of_lt hG_pos),
     (div_le_one hG_pos).mpr (by exact_mod_cast (show aM ≤ G_grid by omega))⟩
  have hbM_mem : bM' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg bM) (le_of_lt hG_pos),
     (div_le_one hG_pos).mpr (by exact_mod_cast (show bM ≤ G_grid by omega))⟩
  -- 1D bracket bounds
  have hbrB := bracket_sound hbLU hbU_le haM_mem hhB hEB_L hEB_U hbL hbU
  have hbrA := bracket_sound haLU haU_le hbM_mem hhA hEA_L hEA_U haL haU
  dsimp only at hbrB hbrA
  -- Integer components matching checkLeafCore
  let valBL : Int :=
    824 * ((bL : Int) * ub0 + ((G_grid : Int) - bL) * ub1) * (G_grid : Int) * (G_grid : Int) +
    (ebL : Int) * 10000 * ((G_grid : Int) * (G_grid : Int) * (G_grid : Int)) +
    cInt bL * aM * (S_cert : Int) + cInt aM * bL * (S_cert : Int)
  let valBU : Int :=
    824 * ((bU : Int) * ub0 + ((G_grid : Int) - bU) * ub1) * (G_grid : Int) * (G_grid : Int) +
    (ebU : Int) * 10000 * ((G_grid : Int) * (G_grid : Int) * (G_grid : Int)) +
    cInt bU * aM * (S_cert : Int) + cInt aM * bU * (S_cert : Int)
  let dqb : Int :=
    12575 * ((bU - bL : Nat) : Int) * ((bU - bL : Nat) : Int) * ((G_grid : Int) - aM) * 25000000
  let valAL : Int :=
    824 * ((aL : Int) * ua0 + ((G_grid : Int) - aL) * ua1) * (G_grid : Int) * (G_grid : Int) +
    (eaL : Int) * 10000 * ((G_grid : Int) * (G_grid : Int) * (G_grid : Int)) +
    cInt aL * bM * (S_cert : Int) + cInt bM * aL * (S_cert : Int)
  let valAU : Int :=
    824 * ((aU : Int) * ua0 + ((G_grid : Int) - aU) * ua1) * (G_grid : Int) * (G_grid : Int) +
    (eaU : Int) * 10000 * ((G_grid : Int) * (G_grid : Int) * (G_grid : Int)) +
    cInt aU * bM * (S_cert : Int) + cInt bM * aU * (S_cert : Int)
  let dqa : Int :=
    12575 * ((aU - aL : Nat) : Int) * ((aU - aL : Nat) : Int) * ((G_grid : Int) - bM) * 25000000
  let lcb : Int :=
    intMax (intAbs (-18389 * (G_grid : Int) + 12575 * ((bL + bM : Nat) : Int)))
           (intAbs (-18389 * (G_grid : Int) + 12575 * ((bU + bM : Nat) : Int)))
  let lca : Int :=
    intMax (intAbs (-18389 * (G_grid : Int) + 12575 * ((aL + aM : Nat) : Int)))
           (intAbs (-18389 * (G_grid : Int) + 12575 * ((aU + aM : Nat) : Int)))
  let rem : Int := (lcb + lca) * ((aU - aL : Nat) : Int) * ((bU - bL : Nat) : Int) * 25000000
  -- Rewrite bracket bounds via helper identities
  have hvalBL : lam0 * (((bL : ℝ) / G_grid) * ((ub0 : ℝ) / S_cert) +
      (1 - (bL : ℝ) / G_grid) * ((ub1 : ℝ) / S_cert)) + (ebL : ℝ) / S_cert +
      cPoly ((bL : ℝ) / G_grid) * aM' + cPoly aM' * ((bL : ℝ) / G_grid) = (valBL : ℝ) / M_scale :=
    val_scaled_eq bL aM ub0 ub1 ebL
  have hvalBU : lam0 * (((bU : ℝ) / G_grid) * ((ub0 : ℝ) / S_cert) +
      (1 - (bU : ℝ) / G_grid) * ((ub1 : ℝ) / S_cert)) + (ebU : ℝ) / S_cert +
      cPoly ((bU : ℝ) / G_grid) * aM' + cPoly aM' * ((bU : ℝ) / G_grid) = (valBU : ℝ) / M_scale :=
    val_scaled_eq bU aM ub0 ub1 ebU
  have hvalAL : lam0 * (((aL : ℝ) / G_grid) * ((ua0 : ℝ) / S_cert) +
      (1 - (aL : ℝ) / G_grid) * ((ua1 : ℝ) / S_cert)) + (eaL : ℝ) / S_cert +
      cPoly ((aL : ℝ) / G_grid) * bM' + cPoly bM' * ((aL : ℝ) / G_grid) = (valAL : ℝ) / M_scale :=
    val_scaled_eq aL bM ua0 ua1 eaL
  have hvalAU : lam0 * (((aU : ℝ) / G_grid) * ((ua0 : ℝ) / S_cert) +
      (1 - (aU : ℝ) / G_grid) * ((ua1 : ℝ) / S_cert)) + (eaU : ℝ) / S_cert +
      cPoly ((aU : ℝ) / G_grid) * bM' + cPoly bM' * ((aU : ℝ) / G_grid) = (valAU : ℝ) / M_scale :=
    val_scaled_eq aU bM ua0 ua1 eaU
  have hdqb : (503 / 1600 : ℝ) * ((bU : ℝ) / G_grid - (bL : ℝ) / G_grid) ^ 2 * (1 - aM') = (dqb : ℝ) / M_scale :=
    dq_scaled_eq hbLU aM
  have hdqa : (503 / 1600 : ℝ) * ((aU : ℝ) / G_grid - (aL : ℝ) / G_grid) ^ 2 * (1 - bM') = (dqa : ℝ) / M_scale :=
    dq_scaled_eq haLU bM
  rw [hvalBL, hvalBU, max_div_of_pos hM_pos, ← intMax_eq, hdqb] at hbrB
  rw [hvalAL, hvalAU, max_div_of_pos hM_pos, ← intMax_eq, hdqa] at hbrA
  -- Bilinear remainder bounds
  have hremB : (cPoly b - cPoly bM') * (a - aM') ≤
      (lcb : ℝ) * (((aU - aL : Nat) : ℝ) * ((bU - bL : Nat) : ℝ) * 25000000) / M_scale := by
    have h0 := bil_rem_bound hbLU haLU hb_even ha_even hbL hbU haL haU
    rwa [mul_comm ((bU - bL : Nat) : ℝ) ((aU - aL : Nat) : ℝ)] at h0
  have hremA : (cPoly a - cPoly aM') * (b - bM') ≤
      (lca : ℝ) * (((aU - aL : Nat) : ℝ) * ((bU - bL : Nat) : ℝ) * 25000000) / M_scale :=
    bil_rem_bound haLU hbLU ha_even hb_even haL haU hbL hbU
  have hmidB : cPoly bM' * aM' = (((cInt bM * aM * (S_cert : Int) : Int) : ℝ)) / M_scale :=
    mid_scaled_eq bM aM
  have hmidA : cPoly aM' * bM' = (((cInt aM * bM * (S_cert : Int) : Int) : ℝ)) / M_scale :=
    mid_scaled_eq aM bM
  have htarg : (TARGET_SCALED : ℝ) / M_scale = 2 * ((63914 : ℝ) / 100000) := by
    simp only [TARGET_SCALED, M_scale]; push_cast; field_simp [ne_of_gt hG_pos]; ring
  have hineq_int' :
      intMax valBL valBU + dqb + (intMax valAL valAU + dqa) -
        cInt bM * aM * (S_cert : Int) - cInt aM * bM * (S_cert : Int) + rem ≤
      TARGET_SCALED := hineq_int
  have hineq_div :
      (((intMax valBL valBU + dqb + (intMax valAL valAU + dqa) -
        cInt bM * aM * (S_cert : Int) - cInt aM * bM * (S_cert : Int) + rem : Int) : ℝ)) / M_scale ≤
      2 * ((63914 : ℝ) / 100000) := by
    rw [← htarg]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr hineq_int') (le_of_lt hM_pos)
  have hrem_cast : (rem : ℝ) =
      ((lcb : ℝ) + (lca : ℝ)) * (((aU - aL : Nat) : ℝ) * ((bU - bL : Nat) : ℝ) * 25000000) := by
    simp only [rem]; push_cast; ring
  have hdiv_lin :
      ((intMax valBL valBU : Int) : ℝ) / M_scale + (dqb : ℝ) / M_scale +
      ((intMax valAL valAU : Int) : ℝ) / M_scale + (dqa : ℝ) / M_scale -
      (((cInt bM * aM * (S_cert : Int) : Int) : ℝ)) / M_scale -
      (((cInt aM * bM * (S_cert : Int) : Int) : ℝ)) / M_scale +
      (lcb : ℝ) * (((aU - aL : Nat) : ℝ) * ((bU - bL : Nat) : ℝ) * 25000000) / M_scale +
      (lca : ℝ) * (((aU - aL : Nat) : ℝ) * ((bU - bL : Nat) : ℝ) * 25000000) / M_scale ≤
      2 * ((63914 : ℝ) / 100000) := by
    have hrew :
        ((intMax valBL valBU : Int) : ℝ) / M_scale + (dqb : ℝ) / M_scale +
        ((intMax valAL valAU : Int) : ℝ) / M_scale + (dqa : ℝ) / M_scale -
        (((cInt bM * aM * (S_cert : Int) : Int) : ℝ)) / M_scale -
        (((cInt aM * bM * (S_cert : Int) : Int) : ℝ)) / M_scale +
        (lcb : ℝ) * (((aU - aL : Nat) : ℝ) * ((bU - bL : Nat) : ℝ) * 25000000) / M_scale +
        (lca : ℝ) * (((aU - aL : Nat) : ℝ) * ((bU - bL : Nat) : ℝ) * 25000000) / M_scale =
        (((intMax valBL valBU + dqb + (intMax valAL valAU + dqa) -
          cInt bM * aM * (S_cert : Int) - cInt aM * bM * (S_cert : Int) + rem : Int) : ℝ)) / M_scale := by
      simp only [Int.cast_add, Int.cast_sub, hrem_cast]; ring
    rw [hrew]; exact hineq_div
  have hsplit : 2 * S_sym lam0 cPoly a b =
      (lam0 * h b + E_lam lam0 b (cPoly b) + cPoly b * aM' + cPoly aM' * b) +
      (lam0 * h a + E_lam lam0 a (cPoly a) + cPoly a * bM' + cPoly bM' * a) -
      cPoly bM' * aM' - cPoly aM' * bM' +
      (cPoly b - cPoly bM') * (a - aM') + (cPoly a - cPoly aM') * (b - bM') := by
    unfold S_sym Phi; ring
  have hcomb : 2 * S_sym lam0 cPoly a b ≤ 2 * ((63914 : ℝ) / 100000) := by
    rw [hsplit, hmidB, hmidA]
    linarith only [hbrB, hbrA, hremB, hremA, hdiv_lin]
  linarith only [hcomb]

lemma checkLeaf_sound {aL aU bL bU : Nat} (hchk : checkLeaf aL aU bL bU = true)
    {a b : ℝ} (haL : (aL : ℝ) / G_grid ≤ a) (haU : a ≤ (aU : ℝ) / G_grid)
    (hbL : (bL : ℝ) / G_grid ≤ b) (hbU : b ≤ (bU : ℝ) / G_grid) :
    S_sym lam0 cPoly a b ≤ (63914 : ℝ) / 100000 := by
  unfold checkLeaf at hchk
  dsimp only at hchk
  set aM := (aL + aU) / 2
  set bM := (bL + bU) / 2
  cases hha : hTree.lookup aM with
  | none => rw [hha] at hchk; cases hchk
  | some pA =>
    rcases pA with ⟨ua0, ua1⟩
    cases hhb : hTree.lookup bM with
    | none => rw [hha, hhb] at hchk; cases hchk
    | some pB =>
      rcases pB with ⟨ub0, ub1⟩
      cases heaL : eTree.lookup aL with
      | none => rw [hha, hhb, heaL] at hchk; cases hchk
      | some peAL =>
        rcases peAL with ⟨eaL, qaL⟩
        cases heaU : eTree.lookup aU with
        | none => rw [hha, hhb, heaL, heaU] at hchk; cases hchk
        | some peAU =>
          rcases peAU with ⟨eaU, qaU⟩
          cases hebL : eTree.lookup bL with
          | none => rw [hha, hhb, heaL, heaU, hebL] at hchk; cases hchk
          | some peBL =>
            rcases peBL with ⟨ebL, qbL⟩
            cases hebU : eTree.lookup bU with
            | none => rw [hha, hhb, heaL, heaU, hebL, hebU] at hchk; cases hchk
            | some peBU =>
              rcases peBU with ⟨ebU, qbU⟩
              rw [hha, hhb, heaL, heaU, hebL, hebU] at hchk
              exact checkLeafCore_sound hchk
                (fun _ hu => checkHEntry_sound (TableTree.lookup_sound hTree hTree_ok hha) hu.1 hu.2)
                (fun _ hu => checkHEntry_sound (TableTree.lookup_sound hTree hTree_ok hhb) hu.1 hu.2)
                (checkEEntry_sound (TableTree.lookup_sound eTree eTree_ok heaL))
                (checkEEntry_sound (TableTree.lookup_sound eTree eTree_ok heaU))
                (checkEEntry_sound (TableTree.lookup_sound eTree eTree_ok hebL))
                (checkEEntry_sound (TableTree.lookup_sound eTree eTree_ok hebU))
                haL haU hbL hbU

lemma coverTree_sound :
    ∀ (t : CoverTree) (aL aU bL bU : Nat),
      checkTree t aL aU bL bU = true →
      ∀ (a b : ℝ),
        (aL : ℝ) / G_grid ≤ a → a ≤ (aU : ℝ) / G_grid →
        (bL : ℝ) / G_grid ≤ b → b ≤ (bU : ℝ) / G_grid →
        a ≤ b →
        S_sym lam0 cPoly a b ≤ (63914 : ℝ) / 100000
  | .leaf, aL, aU, bL, bU, hchk, a, b, haL, haU, hbL, hbU, _ =>
    checkLeaf_sound hchk haL haU hbL hbU
  | .diag ll lu uu, aL, aU, bL, bU, hchk, a, b, haL, haU, hbL, hbU, hab => by
    unfold checkTree at hchk
    set aM := (aL + aU) / 2
    have h1 := Bool.and_eq_true_iff.mp hchk
    have h2 := Bool.and_eq_true_iff.mp h1.1
    have h3 := Bool.and_eq_true_iff.mp h2.1
    have h4 := Bool.and_eq_true_iff.mp h3.1
    have h5 := Bool.and_eq_true_iff.mp h4.1
    have hll := h3.2; have hlu := h2.2; have huu := h1.2
    rcases le_or_gt a ((aM : ℝ) / G_grid) with ha_le | ha_gt
    · rcases le_or_gt b ((aM : ℝ) / G_grid) with hb_le | hb_gt
      · exact coverTree_sound ll aL aM bL aM hll a b haL ha_le hbL hb_le hab
      · exact coverTree_sound lu aL aM aM bU hlu a b haL ha_le (le_of_lt hb_gt) hbU hab
    · rcases le_or_gt b ((aM : ℝ) / G_grid) with hb_le | hb_gt
      · linarith
      · exact coverTree_sound uu aM aU aM bU huu a b (le_of_lt ha_gt) haU (le_of_lt hb_gt) hbU hab
  | .splitA l r, aL, aU, bL, bU, hchk, a, b, haL, haU, hbL, hbU, hab => by
    unfold checkTree at hchk
    set aM := (aL + aU) / 2
    have h1 := Bool.and_eq_true_iff.mp hchk
    have h2 := Bool.and_eq_true_iff.mp h1.1
    rcases le_total a ((aM : ℝ) / G_grid) with ha_le | ha_ge
    · exact coverTree_sound l aL aM bL bU h2.2 a b haL ha_le hbL hbU hab
    · exact coverTree_sound r aM aU bL bU h1.2 a b ha_ge haU hbL hbU hab
  | .splitB l r, aL, aU, bL, bU, hchk, a, b, haL, haU, hbL, hbU, hab => by
    unfold checkTree at hchk
    set bM := (bL + bU) / 2
    have h1 := Bool.and_eq_true_iff.mp hchk
    have h2 := Bool.and_eq_true_iff.mp h1.1
    rcases le_total b ((bM : ℝ) / G_grid) with hb_le | hb_ge
    · exact coverTree_sound l aL aU bL bM h2.2 a b haL haU hbL hb_le hab
    · exact coverTree_sound r aL aU bM bU h1.2 a b haL haU hb_ge hbU hab

/-- Theorem 3: For the 4-parameter rational dual certificate `(lam0, cPoly)`,
    `S_sym lam0 cPoly a b ≤ 63914 / 100000` for all `(a, b) ∈ [0, 1]²`. -/
theorem theorem_3_dual_bound :
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      S_sym lam0 cPoly a b ≤ (63914 : ℝ) / 100000 := by
  intro a ha b hb
  have h0 : ((0 : Nat) : ℝ) / G_grid = 0 := by simp
  have h1 : ((G_grid : Nat) : ℝ) / G_grid = 1 := by norm_num [G_grid]
  rcases le_total a b with hab | hba
  · exact coverTree_sound rootTree 0 G_grid 0 G_grid tree_ok a b
      (h0.symm ▸ ha.1) (h1.symm ▸ ha.2) (h0.symm ▸ hb.1) (h1.symm ▸ hb.2) hab
  · rw [S_sym_comm]
    exact coverTree_sound rootTree 0 G_grid 0 G_grid tree_ok b a
      (h0.symm ▸ hb.1) (h1.symm ▸ hb.2) (h0.symm ▸ ha.1) (h1.symm ▸ ha.2) hba

/-- Certified upper bound on the operational symmetric capacity of Blackwell's BMC. -/
theorem C_sym_le_bound : C_sym ≤ (63914 : ℝ) / 100000 :=
  le_trans C_sym_le_R_sym_pair_star
    (R_sym_pair_star_le_dual lam0 (by constructor <;> norm_num [lam0]) cPoly
      ((63914 : ℝ) / 100000) theorem_3_dual_bound)

/-- Headline Theorem (`FE202.fe202_main`):
    The symmetric capacity `C_sym` of Blackwell's binary multiplying channel is
    strictly smaller than the exact Zhang-Berger-Schalkwijk (1986) supremum `R_ZBS_star`,
    with the certified rational separation
    `C_sym ≤ 63914/100000 < 64628315/100000000 ≤ R_ZBS_star`. -/
theorem fe202_main :
    C_sym ≤ (63914 : ℝ) / 100000 ∧
    (63914 : ℝ) / 100000 < (64628315 : ℝ) / 100000000 ∧
    (64628315 : ℝ) / 100000000 ≤ R_ZBS_star ∧
    C_sym < R_ZBS_star := by
  have hC : C_sym ≤ (63914 : ℝ) / 100000 := C_sym_le_bound
  have hgap : (63914 : ℝ) / 100000 < (64628315 : ℝ) / 100000000 := by norm_num
  have hZ : (64628315 : ℝ) / 100000000 < R_ZBS_star := R_ZBS_star_gt
  exact ⟨hC, hgap, le_of_lt hZ, lt_of_le_of_lt hC (lt_trans hgap hZ)⟩

#print axioms FE202.fe202_main

end FE202
