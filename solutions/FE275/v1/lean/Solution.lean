import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Basic

/-!
FE-275: Disproof via Concrete Nonlinear Coboundary Reactive-3 Partner

We formalize the repeated Prisoner's Dilemma with independent implementation errors
`u ∈ (0, 1/2)`, nominal memory-`n` strategies, reactive-`n` strategies, the exact finite
Markov chain transition matrix on `{C, D}^(2n)`, existence and uniqueness of the stationary
distribution via Doeblin `L¹`-contraction, the stationary expected stage payoff `π_u(q, p)`,
the partner predicate, and the candidate affine family from FE-275.

We then exhibit `n = 3, b = 4, c = 1, ε = 1/4` and the reactive-3 strategy
`p(d₁, d₂, d₃) = 1/2 + 1/4 * (d₁ + d₃ + d₁ * d₂ - d₂ * d₃)`, proving:
1. `p` is a valid reactive-3 strategy taking values in `[0, 1]`;
2. `π_(1/4)(q, p) = 2` for every valid nominal memory-3 strategy `q` (via an exact Bellman
   potential `h(x, y) = x₁ + (1/2)x₂ + (1/2)x₃ - (1/2)x₂x₃`);
3. `π_u(p, p) = 3 / (1 + 2u)` for every `u ∈ (0, 1/2)`, hence `lim_{u ↓ 0} π_u(p, p) = 3 = b - c`;
4. `p` does not belong to the candidate affine family (cross-difference `1/4 ≠ 0`).

This refutes the universal statement of FE-275 (`FE275.fe275_disproof`).
-/

namespace FE275

open scoped BigOperators
open Filter Matrix

/-! ## Section 1: Actions, Histories, Strategies, and Payoffs -/

/-- Stage-game actions in the Prisoner's Dilemma: Cooperate (`C`) or Defect (`D`). -/
inductive Action : Type
  | C
  | D
  deriving DecidableEq, Repr

namespace Action

def toBool : Action → Bool
  | C => true
  | D => false

def ofBool : Bool → Action
  | true => C
  | false => D

def equivBool : Action ≃ Bool where
  toFun := toBool
  invFun := ofBool
  left_inv a := by cases a <;> rfl
  right_inv b := by cases b <;> rfl

instance : Fintype Action :=
  Fintype.ofEquiv Bool equivBool.symm

instance : Nonempty Action := ⟨Action.C⟩

lemma sum_univ {α : Type*} [AddCommMonoid α] (f : Action → α) :
    ∑ a : Action, f a = f Action.C + f Action.D := by
  rw [← Equiv.sum_comp equivBool.symm]
  simp [equivBool, ofBool]

end Action

/-- Cooperation indicator: `1` for `C`, `0` for `D`. -/
def coopInd : Action → ℝ
  | Action.C => 1
  | Action.D => 0

/-- Histories of the last `n` realized action pairs from a focal player's own perspective:
`h.1 j` is the focal player's action `j + 1` rounds ago, and `h.2 j` is the opponent's action
`j + 1` rounds ago. -/
abbrev Hist (n : ℕ) : Type := (Fin n → Action) × (Fin n → Action)

/-- A nominal memory-`n` strategy assigns a probability of intending `C` to each history. -/
abbrev Strategy (n : ℕ) : Type := Hist n → ℝ

/-- Perspective swap exchanging focal player and opponent histories. -/
def swapHist {n : ℕ} (s : Hist n) : Hist n := (s.2, s.1)

lemma swapHist_involutive {n : ℕ} (s : Hist n) : swapHist (swapHist s) = s := by
  cases s
  rfl

def swapEquiv (n : ℕ) : Hist n ≃ Hist n where
  toFun := swapHist
  invFun := swapHist
  left_inv := swapHist_involutive
  right_inv := swapHist_involutive

/-- A valid nominal memory-`n` strategy assigns probabilities in `[0, 1]`. -/
def IsValidStrategy {n : ℕ} (q : Strategy n) : Prop :=
  ∀ h : Hist n, q h ∈ Set.Icc (0 : ℝ) 1

/-- A reactive-`n` strategy depends only on the opponent's last `n` realized actions. -/
def IsReactive {n : ℕ} (p : Strategy n) : Prop :=
  ∀ a₁ a₂ d : Fin n → Action, p (a₁, d) = p (a₂, d)

/-- Focal player's stage payoff when focal realizes `x` and opponent realizes `y`. -/
def stagePayoff (b c : ℝ) (x y : Action) : ℝ :=
  b * coopInd y - c * coopInd x

/-- Opponent's stage payoff `j + 1` rounds ago given history `h = (a, d)` from focal's view:
`g_j = b * a_j - c * d_j`. -/
def oppStagePayoff {n : ℕ} (b c : ℝ) (h : Hist n) (j : Fin n) : ℝ :=
  b * coopInd (h.1 j) - c * coopInd (h.2 j)

/-! ## Section 2: Implementation Errors and One-Step Transition Matrix -/

/-- Effective probability of realizing `C` when intending `C` with probability `r`
under independent implementation error probability `u`. -/
def effProb (u r : ℝ) : ℝ :=
  (1 - u) * r + u * (1 - r)

lemma effProb_eq (u r : ℝ) : effProb u r = (1 - 2 * u) * r + u := by
  unfold effProb
  ring

/-- Probability of realizing action `a` given error rate `u` and nominal `C`-probability `r`. -/
def actionProb (u r : ℝ) : Action → ℝ
  | Action.C => effProb u r
  | Action.D => 1 - effProb u r

lemma actionProb_sum (u r : ℝ) : ∑ a : Action, actionProb u r a = 1 := by
  rw [Action.sum_univ]
  simp [actionProb]

lemma effProb_ge {u r : ℝ} (hu1 : u < 1 / 2) (hr0 : 0 ≤ r) : u ≤ effProb u r := by
  rw [effProb_eq]
  nlinarith

lemma effProb_le {u r : ℝ} (hu1 : u < 1 / 2) (hr1 : r ≤ 1) : effProb u r ≤ 1 - u := by
  rw [effProb_eq]
  nlinarith

lemma actionProb_ge {u r : ℝ} (hu1 : u < 1 / 2) (hr : r ∈ Set.Icc (0 : ℝ) 1) (a : Action) :
    u ≤ actionProb u r a := by
  cases a with
  | C => exact effProb_ge hu1 hr.1
  | D =>
    simp only [actionProb]
    linarith [effProb_le hu1 hr.2]

lemma actionProb_nonneg {u r : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (a : Action) : 0 ≤ actionProb u r a :=
  le_trans (le_of_lt hu0) (actionProb_ge hu1 hr a)

/-- Prepend a newly realized action `a` to a length-`n` action history `xs`, dropping the oldest. -/
def shiftVec {n : ℕ} (a : Action) (xs : Fin n → Action) : Fin n → Action :=
  fun j =>
    if _h : j.val = 0 then a
    else xs ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

/-- Update the two-player history state `(x, y)` after realizing `(nx, ny)`. -/
def shiftHist {n : ℕ} (nx ny : Action) (s : Hist n) : Hist n :=
  (shiftVec nx s.1, shiftVec ny s.2)

lemma swapHist_shiftHist {n : ℕ} (nx ny : Action) (s : Hist n) :
    swapHist (shiftHist nx ny s) = shiftHist ny nx (swapHist s) := by
  rfl

/-- Exact finite-state Markov chain transition matrix on `Hist n` when Player 1 uses `q`
and Player 2 uses `p` with shared independent implementation error rate `u`. -/
def transMat {n : ℕ} (u : ℝ) (q p : Strategy n) : Matrix (Hist n) (Hist n) ℝ :=
  Matrix.of fun s s' =>
    ∑ nx : Action, ∑ ny : Action,
      if shiftHist nx ny s = s' then
        actionProb u (q s) nx * actionProb u (p (swapHist s)) ny
      else 0

lemma transMat_nonneg {n : ℕ} {u : ℝ} {q p : Strategy n}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (hq : IsValidStrategy q) (hp : IsValidStrategy p)
    (s s' : Hist n) : 0 ≤ transMat u q p s s' := by
  simp only [transMat, Matrix.of_apply]
  refine Finset.sum_nonneg fun nx _ => Finset.sum_nonneg fun ny _ => ?_
  split_ifs
  · exact mul_nonneg (actionProb_nonneg hu0 hu1 (hq s) nx)
      (actionProb_nonneg hu0 hu1 (hp (swapHist s)) ny)
  · exact le_refl 0

lemma transMat_sum_mul {n : ℕ} (u : ℝ) (q p : Strategy n) (s : Hist n) (f : Hist n → ℝ) :
    ∑ s' : Hist n, transMat u q p s s' * f s' =
      ∑ nx : Action, ∑ ny : Action,
        actionProb u (q s) nx * actionProb u (p (swapHist s)) ny * f (shiftHist nx ny s) := by
  simp only [transMat, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun nx _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ny _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma transMat_row_sum {n : ℕ} (u : ℝ) (q p : Strategy n) (s : Hist n) :
    ∑ s' : Hist n, transMat u q p s s' = 1 := by
  have h := transMat_sum_mul u q p s (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  simp_rw [← Finset.mul_sum, actionProb_sum, mul_one, actionProb_sum]

lemma transMat_ge_shift {n : ℕ} {u : ℝ} {q p : Strategy n}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (hq : IsValidStrategy q) (hp : IsValidStrategy p)
    (nx ny : Action) (s : Hist n) :
    u ^ 2 ≤ transMat u q p s (shiftHist nx ny s) := by
  simp only [transMat, Matrix.of_apply]
  have h1 :
      (∑ ny' : Action,
        if shiftHist nx ny' s = shiftHist nx ny s then
          actionProb u (q s) nx * actionProb u (p (swapHist s)) ny'
        else 0) ≤
      ∑ nx' : Action, ∑ ny' : Action,
        if shiftHist nx' ny' s = shiftHist nx ny s then
          actionProb u (q s) nx' * actionProb u (p (swapHist s)) ny'
        else 0 := by
    refine Finset.single_le_sum
      (f := fun nx' : Action =>
        ∑ ny' : Action,
          if shiftHist nx' ny' s = shiftHist nx ny s then
            actionProb u (q s) nx' * actionProb u (p (swapHist s)) ny'
          else 0)
      (fun nx' _ => Finset.sum_nonneg fun ny' _ => ?_) (Finset.mem_univ nx)
    split_ifs
    · exact mul_nonneg (actionProb_nonneg hu0 hu1 (hq s) nx')
        (actionProb_nonneg hu0 hu1 (hp (swapHist s)) ny')
    · exact le_refl 0
  have h2 :
      actionProb u (q s) nx * actionProb u (p (swapHist s)) ny ≤
      ∑ ny' : Action,
        if shiftHist nx ny' s = shiftHist nx ny s then
          actionProb u (q s) nx * actionProb u (p (swapHist s)) ny'
        else 0 := by
    have hsingle :=
      Finset.single_le_sum (f := fun ny' : Action =>
        if shiftHist nx ny' s = shiftHist nx ny s then
          actionProb u (q s) nx * actionProb u (p (swapHist s)) ny'
        else 0) (fun ny' _ => by
          split_ifs
          · exact mul_nonneg (actionProb_nonneg hu0 hu1 (hq s) nx)
              (actionProb_nonneg hu0 hu1 (hp (swapHist s)) ny')
          · exact le_refl 0) (Finset.mem_univ ny)
    simpa only [↓reduceIte] using hsingle
  have h3 : u ^ 2 ≤ actionProb u (q s) nx * actionProb u (p (swapHist s)) ny := by
    rw [sq]
    exact mul_le_mul (actionProb_ge hu1 (hq s) nx) (actionProb_ge hu1 (hp (swapHist s)) ny)
      (le_of_lt hu0) (actionProb_nonneg hu0 hu1 (hq s) nx)
  exact le_trans h3 (le_trans h2 h1)

lemma transMat_swap {n : ℕ} (u : ℝ) (p : Strategy n) (s s' : Hist n) :
    transMat u p p (swapHist s) (swapHist s') = transMat u p p s s' := by
  simp only [transMat, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun nx _ => Finset.sum_congr rfl fun ny _ => ?_
  have heq : (shiftHist ny nx (swapHist s) = swapHist s') ↔ (shiftHist nx ny s = s') := by
    rw [← swapHist_shiftHist]
    constructor
    · intro h
      have h' := congrArg swapHist h
      simpa [swapHist_involutive] using h'
    · intro h
      rw [h]
  simp only [heq, swapHist_involutive, mul_comm]

/-! ## Section 3: Finite Stochastic Matrices and Doeblin Contraction -/

/-- A row-stochastic matrix on a finite state space `S`. -/
def IsStochastic {S : Type*} [Fintype S] (T : Matrix S S ℝ) : Prop :=
  (∀ s s', 0 ≤ T s s') ∧ (∀ s, ∑ s', T s s' = 1)

/-- A probability distribution on a finite state space `S`. -/
def IsProbDist {S : Type*} [Fintype S] (μ : S → ℝ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1

/-- Left-multiplication of a distribution vector by a transition matrix. -/
def matStep {S : Type*} [Fintype S] (T : Matrix S S ℝ) (μ : S → ℝ) : S → ℝ :=
  fun s' => ∑ s, μ s * T s s'

/-- `μ` is a stationary distribution of transition matrix `T`. -/
def IsStationary {S : Type*} [Fintype S] (T : Matrix S S ℝ) (μ : S → ℝ) : Prop :=
  IsProbDist μ ∧ matStep T μ = μ

lemma IsStochastic.one {S : Type*} [Fintype S] [DecidableEq S] :
    IsStochastic (1 : Matrix S S ℝ) := by
  constructor
  · intro s s'
    simp only [Matrix.one_apply]
    split_ifs <;> norm_num
  · intro s
    simp [Matrix.one_apply]

lemma IsStochastic.mul {S : Type*} [Fintype S] {T₁ T₂ : Matrix S S ℝ}
    (h₁ : IsStochastic T₁) (h₂ : IsStochastic T₂) : IsStochastic (T₁ * T₂) := by
  constructor
  · intro s s'
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (h₁.1 s t) (h₂.1 t s')
  · intro s
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ t, ∑ s', T₁ s t * T₂ t s' = ∑ t, T₁ s t * ∑ s', T₂ t s' := by
        refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum ..).symm
      _ = ∑ t, T₁ s t * 1 := by simp_rw [h₂.2]
      _ = 1 := by simp [h₁.2]

lemma IsStochastic.pow {S : Type*} [Fintype S] [DecidableEq S] {T : Matrix S S ℝ}
    (hT : IsStochastic T) : ∀ k : ℕ, IsStochastic (T ^ k)
  | 0 => by simpa using IsStochastic.one
  | k + 1 => by
    rw [pow_succ]
    exact (IsStochastic.pow hT k).mul hT

lemma matStep_isProbDist {S : Type*} [Fintype S] {T : Matrix S S ℝ} {μ : S → ℝ}
    (hT : IsStochastic T) (hμ : IsProbDist μ) : IsProbDist (matStep T μ) := by
  constructor
  · intro s'
    exact Finset.sum_nonneg fun s _ => mul_nonneg (hμ.1 s) (hT.1 s s')
  · simp only [matStep]
    rw [Finset.sum_comm]
    calc
      ∑ s, ∑ s', μ s * T s s' = ∑ s, μ s * ∑ s', T s s' := by
        refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum ..).symm
      _ = ∑ s, μ s * 1 := by simp_rw [hT.2]
      _ = 1 := by simp [hμ.2]

lemma matStep_mul {S : Type*} [Fintype S] (T₁ T₂ : Matrix S S ℝ) (μ : S → ℝ) :
    matStep (T₁ * T₂) μ = matStep T₂ (matStep T₁ μ) := by
  funext s'
  simp only [matStep, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring

lemma matStep_one {S : Type*} [Fintype S] [DecidableEq S] (μ : S → ℝ) :
    matStep (1 : Matrix S S ℝ) μ = μ := by
  funext s'
  simp [matStep, Matrix.one_apply]

lemma matStep_pow {S : Type*} [Fintype S] [DecidableEq S] (T : Matrix S S ℝ) (μ : S → ℝ) :
    ∀ k : ℕ, matStep (T ^ k) μ = (matStep T)^[k] μ
  | 0 => by simp [matStep_one]
  | k + 1 => by
    rw [pow_succ, matStep_mul, matStep_pow T μ k, Function.iterate_succ_apply']

/-- `L¹` distance between real vectors indexed by a finite type `S`. -/
def l1Dist {S : Type*} [Fintype S] (μ ν : S → ℝ) : ℝ :=
  ∑ s : S, |μ s - ν s|

lemma l1Dist_nonneg {S : Type*} [Fintype S] (μ ν : S → ℝ) : 0 ≤ l1Dist μ ν :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1Dist_eq_zero {S : Type*} [Fintype S] {μ ν : S → ℝ} (h : l1Dist μ ν = 0) : μ = ν := by
  funext s
  have hzero : ∀ t ∈ (Finset.univ : Finset S), |μ t - ν t| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => abs_nonneg _)).mp h
  have hs := hzero s (Finset.mem_univ s)
  exact sub_eq_zero.mp (abs_eq_zero.mp hs)

/-- Doeblin `L¹`-contraction for any finite stochastic matrix with uniform entry lower bound `δ`. -/
lemma doeblin_contraction {S : Type*} [Fintype S] {M : Matrix S S ℝ} {δ : ℝ}
    (hM : IsStochastic M) (hδ : ∀ s s', δ ≤ M s s')
    {μ ν : S → ℝ} (hμ : ∑ s, μ s = 1) (hν : ∑ s, ν s = 1) :
    l1Dist (matStep M μ) (matStep M ν) ≤
      (1 - (Fintype.card S : ℝ) * δ) * l1Dist μ ν := by
  let Q : S → S → ℝ := fun s s' => M s s' - δ
  have hQ_nonneg : ∀ s s', 0 ≤ Q s s' := fun s s' => sub_nonneg.mpr (hδ s s')
  have hQ_row : ∀ s, ∑ s', Q s s' = 1 - (Fintype.card S : ℝ) * δ := fun s => by
    simp only [Q, Finset.sum_sub_distrib, hM.2 s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdiff : ∀ s', matStep M μ s' - matStep M ν s' = ∑ s, (μ s - ν s) * Q s s' := by
    intro s'
    simp only [matStep, Q]
    calc
      (∑ s, μ s * M s s') - (∑ s, ν s * M s s')
          = ∑ s, (μ s - ν s) * M s s' := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s, (μ s - ν s) * (M s s' - δ)) + (∑ s, (μ s - ν s)) * δ := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s, (μ s - ν s) * (M s s' - δ) := by
            have h0 : ∑ s, (μ s - ν s) = 0 := by
              rw [Finset.sum_sub_distrib, hμ, hν, sub_self]
            rw [h0, zero_mul, add_zero]
  calc
    l1Dist (matStep M μ) (matStep M ν)
        = ∑ s', |∑ s, (μ s - ν s) * Q s s'| := by simp only [l1Dist, hdiff]
    _ ≤ ∑ s', ∑ s, |(μ s - ν s) * Q s s'| := by
          refine Finset.sum_le_sum fun s' _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s', ∑ s, |μ s - ν s| * Q s s' := by
          refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => ?_
          rw [abs_mul, abs_of_nonneg (hQ_nonneg s s')]
    _ = ∑ s, ∑ s', |μ s - ν s| * Q s s' := Finset.sum_comm
    _ = ∑ s, |μ s - ν s| * ∑ s', Q s s' := by
          refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum ..).symm
    _ = ∑ s, |μ s - ν s| * (1 - (Fintype.card S : ℝ) * δ) := by
          simp_rw [hQ_row]
    _ = (1 - (Fintype.card S : ℝ) * δ) * l1Dist μ ν := by
          rw [← Finset.sum_mul, mul_comm, l1Dist]

/-- Uniqueness of fixed probability distributions for a uniformly positive stochastic matrix. -/
lemma unique_fixed_of_pos {S : Type*} [Fintype S] [Nonempty S] {M : Matrix S S ℝ} {δ : ℝ}
    (hM : IsStochastic M) (hδpos : 0 < δ) (hδ : ∀ s s', δ ≤ M s s')
    {μ ν : S → ℝ} (hμ : IsStationary M μ) (hν : IsStationary M ν) : μ = ν := by
  have hcard : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 1 - (Fintype.card S : ℝ) * δ < 1 := by nlinarith
  have hle := doeblin_contraction hM hδ hμ.1.2 hν.1.2
  rw [hμ.2, hν.2] at hle
  have hzero : l1Dist μ ν = 0 := by
    have hnn := l1Dist_nonneg μ ν
    nlinarith
  exact l1Dist_eq_zero hzero

private lemma tendsto_finset_sum_real {ι : Type*} (t : Finset ι)
    (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ t, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun k => ∑ i ∈ t, f i k) atTop (nhds (∑ i ∈ t, a i)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    have hi_lim : Tendsto (f i) atTop (nhds (a i)) := hf i (Finset.mem_insert_self i s)
    have hs_lim : Tendsto (fun k => ∑ j ∈ s, f j k) atTop (nhds (∑ j ∈ s, a j)) :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using hi_lim.add hs_lim

/-- Existence and uniqueness of the stationary distribution of any finite stochastic matrix `T`
whose `m`-th power has a strictly positive uniform entry lower bound `δ > 0`. -/
theorem existsUnique_stationary_of_pow_pos {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {T : Matrix S S ℝ} {m : ℕ} {δ : ℝ}
    (hT : IsStochastic T) (hδpos : 0 < δ) (hδ : ∀ s s', δ ≤ (T ^ m) s s') :
    ∃! μ : S → ℝ, IsStationary T μ := by
  set M : Matrix S S ℝ := T ^ m with hM_def
  have hM : IsStochastic M := hT.pow m
  have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := 1 - (Fintype.card S : ℝ) * δ
  have hc0 : 0 ≤ c := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hsum : ∑ s', (M s₀ s' - δ) = c := by
      simp only [c, Finset.sum_sub_distrib, hM.2 s₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hsum]
    exact Finset.sum_nonneg fun s' _ => sub_nonneg.mpr (hδ s₀ s')
  have hc1 : c < 1 := by
    simp only [c]
    nlinarith
  let μ₀ : S → ℝ := fun _ => (1 : ℝ) / (Fintype.card S : ℝ)
  have hμ₀ : IsProbDist μ₀ := by
    constructor
    · intro _; positivity
    · simp only [μ₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [ne_of_gt hcard_pos]
  obtain ⟨seq, hseq0, hseq_succ⟩ :
      ∃ seq : ℕ → (S → ℝ), seq 0 = μ₀ ∧ ∀ k, seq (k + 1) = matStep M (seq k) :=
    ⟨fun k => (matStep M)^[k] μ₀, rfl, fun k => Function.iterate_succ_apply' (matStep M) k μ₀⟩
  have hseq_prob : ∀ k, IsProbDist (seq k) := by
    intro k
    induction k with
    | zero => rwa [hseq0]
    | succ k ih =>
      rw [hseq_succ k]
      exact matStep_isProbDist hM ih
  have hseq_step : ∀ k, l1Dist (seq (k + 1)) (seq k) ≤ c ^ k * l1Dist (seq 1) (seq 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcontr : l1Dist (seq (k + 2)) (seq (k + 1)) ≤ c * l1Dist (seq (k + 1)) (seq k) := by
        have h1 := doeblin_contraction hM hδ (hseq_prob (k + 1)).2 (hseq_prob k).2
        rwa [← hseq_succ (k + 1), ← hseq_succ k] at h1
      calc
        l1Dist (seq (k + 2)) (seq (k + 1))
            ≤ c * l1Dist (seq (k + 1)) (seq k) := hcontr
        _ ≤ c * (c ^ k * l1Dist (seq 1) (seq 0)) :=
              mul_le_mul_of_nonneg_left ih hc0
        _ = c ^ (k + 1) * l1Dist (seq 1) (seq 0) := by ring
  have hlim : ∀ s : S, ∃ a : ℝ, Tendsto (fun k => seq k s) atTop (nhds a) := by
    intro s
    have hcauchy : CauchySeq (fun k => seq k s) := by
      refine cauchySeq_of_le_geometric c (l1Dist (seq 1) (seq 0)) hc1 fun k => ?_
      rw [Real.dist_eq, abs_sub_comm]
      calc
        |seq (k + 1) s - seq k s| ≤ l1Dist (seq (k + 1)) (seq k) :=
          Finset.single_le_sum (f := fun t => |seq (k + 1) t - seq k t|)
            (fun t _ => abs_nonneg _) (Finset.mem_univ s)
        _ ≤ c ^ k * l1Dist (seq 1) (seq 0) := hseq_step k
        _ = l1Dist (seq 1) (seq 0) * c ^ k := mul_comm _ _
    exact cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨μ, hμ_tendsto⟩ : ∃ μ : S → ℝ, ∀ s : S, Tendsto (fun k => seq k s) atTop (nhds (μ s)) :=
    ⟨fun s => Classical.choose (hlim s), fun s => Classical.choose_spec (hlim s)⟩
  have hμ_prob : IsProbDist μ := by
    constructor
    · intro s
      exact ge_of_tendsto' (hμ_tendsto s) fun k => (hseq_prob k).1 s
    · have hsum_lim : Tendsto (fun k => ∑ s, seq k s) atTop (nhds (∑ s, μ s)) :=
        tendsto_finset_sum_real Finset.univ (fun s k => seq k s) μ fun s _ => hμ_tendsto s
      have hconst : (fun k => ∑ s, seq k s) = fun _ => (1 : ℝ) := by
        funext k
        exact (hseq_prob k).2
      rw [hconst] at hsum_lim
      exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  have hμ_fixedM : IsStationary M μ := by
    refine ⟨hμ_prob, ?_⟩
    funext s'
    have h1 : Tendsto (fun k => seq (k + 1) s') atTop (nhds (μ s')) :=
      (hμ_tendsto s').comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => seq (k + 1) s') atTop (nhds (matStep M μ s')) := by
      have heq : (fun k => seq (k + 1) s') = fun k => ∑ s, seq k s * M s s' := by
        funext k
        rw [hseq_succ k]
        rfl
      rw [heq]
      exact tendsto_finset_sum_real Finset.univ (fun s k => seq k s * M s s') (fun s => μ s * M s s')
        fun s _ => (hμ_tendsto s).mul_const (M s s')
    exact tendsto_nhds_unique h2 h1
  have hTμ_fixedM : IsStationary M (matStep T μ) := by
    refine ⟨matStep_isProbDist hT hμ_prob, ?_⟩
    calc
      matStep M (matStep T μ) = matStep (T * M) μ := (matStep_mul T M μ).symm
      _ = matStep (M * T) μ := by
            have hcomm : T * T ^ m = T ^ m * T := by rw [← pow_succ', ← pow_succ]
            rw [hM_def, hcomm]
      _ = matStep T (matStep M μ) := matStep_mul M T μ
      _ = matStep T μ := by rw [hμ_fixedM.2]
  have hμ_stat : IsStationary T μ :=
    ⟨hμ_prob, unique_fixed_of_pos hM hδpos hδ hTμ_fixedM hμ_fixedM⟩
  refine ⟨μ, hμ_stat, ?_⟩
  intro ν hν
  have hν_iter : ∀ k : ℕ, (matStep T)^[k] ν = ν := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hν.2]
  have hν_fixedM : IsStationary M ν := by
    refine ⟨hν.1, ?_⟩
    rw [hM_def, matStep_pow]
    exact hν_iter m
  exact unique_fixed_of_pos hM hδpos hδ hν_fixedM hμ_fixedM

/-! ## Section 4: Primitivity and Stationary Distribution of the Repeated-Game Chain -/

/-- Explicit `k`-step shifting path from history vector `x` toward target vector `x'`. -/
def pathVec {n : ℕ} (x x' : Fin n → Action) : ℕ → (Fin n → Action)
  | 0 => x
  | k + 1 =>
    if h : k < n then
      shiftVec (x' ⟨n - 1 - k, by omega⟩) (pathVec x x' k)
    else
      pathVec x x' k

lemma pathVec_spec {n : ℕ} (x x' : Fin n → Action) :
    ∀ (k : ℕ) (_hk : k ≤ n) (j : Fin n) (_hj : j.val < k),
      pathVec x x' k j = x' ⟨n - k + j.val, by have := j.isLt; omega⟩
  | 0, _, j, hj => by omega
  | k + 1, hk, j, hj => by
    have hklt : k < n := by omega
    have hjlt : j.val < n := j.isLt
    simp only [pathVec, hklt, ↓reduceDIte, shiftVec]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
    · simp only [hj0, ↓reduceDIte]
      have ih := pathVec_spec x x' k (by omega)
        ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ (by simp; omega)
      rw [ih]
      congr 1
      ext
      dsimp only
      omega

lemma pathVec_end {n : ℕ} (x x' : Fin n → Action) : pathVec x x' n = x' := by
  funext j
  have h := pathVec_spec x x' n (le_refl n) j j.isLt
  rw [h]
  congr 1
  ext
  dsimp only
  omega

/-- Every entry of `(transMat u q p) ^ n` is at least `u ^ (2 * n)`. -/
lemma transMat_pow_ge {n : ℕ} {u : ℝ} {q p : Strategy n}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (hq : IsValidStrategy q) (hp : IsValidStrategy p)
    (s s' : Hist n) :
    u ^ (2 * n) ≤ (transMat u q p ^ n) s s' := by
  have hT : IsStochastic (transMat u q p) :=
    ⟨transMat_nonneg hu0 hu1 hq hp, transMat_row_sum u q p⟩
  let path : ℕ → Hist n := fun k => (pathVec s.1 s'.1 k, pathVec s.2 s'.2 k)
  have hstep : ∀ k ≤ n, u ^ (2 * k) ≤ (transMat u q p ^ k) s (path k) := by
    intro k hk
    induction k with
    | zero =>
      have hp0 : path 0 = s := by
        cases s
        rfl
      simp [hp0]
    | succ k ih =>
      have hklt : k < n := by omega
      have hTk : IsStochastic (transMat u q p ^ k) := hT.pow k
      have hpath_succ :
          path (k + 1) =
            shiftHist (s'.1 ⟨n - 1 - k, by omega⟩) (s'.2 ⟨n - 1 - k, by omega⟩) (path k) := by
        simp only [path, pathVec, hklt, ↓reduceDIte, shiftHist]
      rw [pow_succ, Matrix.mul_apply]
      have hsingle :
          (transMat u q p ^ k) s (path k) * transMat u q p (path k) (path (k + 1)) ≤
          ∑ t : Hist n, (transMat u q p ^ k) s t * transMat u q p t (path (k + 1)) :=
        Finset.single_le_sum
          (fun t _ => mul_nonneg (hTk.1 s t) (hT.1 t (path (k + 1))))
          (Finset.mem_univ (path k))
      have hstep_ge : u ^ 2 ≤ transMat u q p (path k) (path (k + 1)) := by
        rw [hpath_succ]
        exact transMat_ge_shift hu0 hu1 hq hp _ _ (path k)
      have hmul :
          u ^ (2 * k) * u ^ 2 ≤
            (transMat u q p ^ k) s (path k) * transMat u q p (path k) (path (k + 1)) :=
        mul_le_mul (ih (by omega)) hstep_ge (by positivity) (hTk.1 s (path k))
      calc
        u ^ (2 * (k + 1)) = u ^ (2 * k) * u ^ 2 := by rw [Nat.mul_add, pow_add]
        _ ≤ (transMat u q p ^ k) s (path k) * transMat u q p (path k) (path (k + 1)) := hmul
        _ ≤ ∑ t : Hist n, (transMat u q p ^ k) s t * transMat u q p t (path (k + 1)) := hsingle
  have hfinal := hstep n (le_refl n)
  have hpn : path n = s' := by
    cases s'
    simp [path, pathVec_end]
  rwa [hpn] at hfinal

/-- Existence and uniqueness of the stationary distribution of `transMat u q p` for `u ∈ (0, 1/2)`. -/
theorem stationary_existsUnique {n : ℕ} {u : ℝ} {q p : Strategy n}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (hq : IsValidStrategy q) (hp : IsValidStrategy p) :
    ∃! μ : Hist n → ℝ, IsStationary (transMat u q p) μ := by
  have hT : IsStochastic (transMat u q p) :=
    ⟨transMat_nonneg hu0 hu1 hq hp, transMat_row_sum u q p⟩
  exact existsUnique_stationary_of_pow_pos hT (by positivity)
    (transMat_pow_ge hu0 hu1 hq hp)

/-- The canonical stationary distribution of `(q, p)` at error rate `u`. -/
noncomputable def stationaryDist {n : ℕ} (u : ℝ) (q p : Strategy n) : Hist n → ℝ := by
  classical
  exact if h : ∃ μ : Hist n → ℝ, IsStationary (transMat u q p) μ then
    Classical.choose h
  else
    fun _ => 0

lemma stationaryDist_isStationary {n : ℕ} {u : ℝ} {q p : Strategy n}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (hq : IsValidStrategy q) (hp : IsValidStrategy p) :
    IsStationary (transMat u q p) (stationaryDist u q p) := by
  obtain ⟨μ, hμ, _⟩ := stationary_existsUnique hu0 hu1 hq hp
  have hex : ∃ μ : Hist n → ℝ, IsStationary (transMat u q p) μ := ⟨μ, hμ⟩
  unfold stationaryDist
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

lemma stationaryDist_eq_of_isStationary {n : ℕ} {u : ℝ} {q p : Strategy n} {μ : Hist n → ℝ}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (hq : IsValidStrategy q) (hp : IsValidStrategy p)
    (hμ : IsStationary (transMat u q p) μ) :
    μ = stationaryDist u q p := by
  obtain ⟨ν, _, huniq⟩ := stationary_existsUnique hu0 hu1 hq hp
  have hstat := stationaryDist_isStationary hu0 hu1 hq hp
  rw [huniq μ hμ, huniq (stationaryDist u q p) hstat]

/-- Player-swap symmetry of the stationary distribution when both players use the same strategy `p`. -/
lemma stationaryDist_swap {n : ℕ} {u : ℝ} {p : Strategy n}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (hp : IsValidStrategy p) (s : Hist n) :
    stationaryDist u p p (swapHist s) = stationaryDist u p p s := by
  let μ := stationaryDist u p p
  have hμ : IsStationary (transMat u p p) μ := stationaryDist_isStationary hu0 hu1 hp hp
  let μswap : Hist n → ℝ := fun t => μ (swapHist t)
  have hμswap : IsStationary (transMat u p p) μswap := by
    refine ⟨⟨fun t => hμ.1.1 (swapHist t), ?_⟩, ?_⟩
    · rw [← Equiv.sum_comp (swapEquiv n)]
      exact hμ.1.2
    · funext s'
      simp only [matStep, μswap]
      rw [← Equiv.sum_comp (swapEquiv n)]
      have hterm :
          ∀ t : Hist n,
            μ (swapHist (swapHist t)) * transMat u p p (swapHist t) s' =
              μ t * transMat u p p t (swapHist s') := by
        intro t
        rw [swapHist_involutive]
        have hsw := transMat_swap u p t (swapHist s')
        rw [swapHist_involutive] at hsw
        rw [hsw]
      simp_rw [swapEquiv, Equiv.coe_fn_mk, hterm]
      exact congrFun hμ.2 (swapHist s')
  exact congrFun (stationaryDist_eq_of_isStationary hu0 hu1 hp hp hμswap) s

/-! ## Section 5: Stationary Expected Stage Payoff, Partner Predicate, and Candidate Family -/

/-- Expected one-step stage payoff to Player 1 from state `s` under `(q, p)` at error rate `u`. -/
def expStagePayoff {n : ℕ} (b c u : ℝ) (q p : Strategy n) (s : Hist n) : ℝ :=
  ∑ nx : Action, ∑ ny : Action,
    actionProb u (q s) nx * actionProb u (p (swapHist s)) ny * stagePayoff b c nx ny

lemma expStagePayoff_eq {n : ℕ} (b c u : ℝ) (q p : Strategy n) (s : Hist n) :
    expStagePayoff b c u q p s =
      b * effProb u (p (swapHist s)) - c * effProb u (q s) := by
  unfold expStagePayoff
  simp only [Action.sum_univ, actionProb, stagePayoff, coopInd]
  ring

/-- Stationary expected stage payoff `π_u(q, p)` of Player 1 using `q` against `p` at error `u`. -/
noncomputable def stationaryPayoff {n : ℕ} (b c u : ℝ) (q p : Strategy n) : ℝ :=
  ∑ s : Hist n, stationaryDist u q p s * expStagePayoff b c u q p s

/-- General one-step expectation identity for any stationary distribution `μ`. -/
lemma stationary_expect_step {n : ℕ} {u : ℝ} {q p : Strategy n} {μ : Hist n → ℝ}
    (hμ : IsStationary (transMat u q p) μ) (f : Hist n → ℝ) :
    ∑ s : Hist n, μ s * f s =
      ∑ s : Hist n, μ s *
        (∑ nx : Action, ∑ ny : Action,
          actionProb u (q s) nx * actionProb u (p (swapHist s)) ny * f (shiftHist nx ny s)) := by
  calc
    ∑ s' : Hist n, μ s' * f s'
        = ∑ s' : Hist n, (∑ s : Hist n, μ s * transMat u q p s s') * f s' := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [show ∑ s, μ s * transMat u q p s s' = μ s' from congrFun hμ.2 s']
    _ = ∑ s' : Hist n, ∑ s : Hist n, μ s * (transMat u q p s s' * f s') := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => mul_assoc _ _ _
    _ = ∑ s : Hist n, ∑ s' : Hist n, μ s * (transMat u q p s s' * f s') := Finset.sum_comm
    _ = ∑ s : Hist n, μ s * ∑ s' : Hist n, transMat u q p s s' * f s' := by
          refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum ..).symm
    _ = ∑ s : Hist n, μ s *
          (∑ nx : Action, ∑ ny : Action,
            actionProb u (q s) nx * actionProb u (p (swapHist s)) ny * f (shiftHist nx ny s)) := by
          simp_rw [transMat_sum_mul]

/-- Consistency check: for `n ≥ 1`, `stationaryPayoff` equals the expectation of the
realized most-recent stage payoff `b * Y_1 - c * X_1` under the stationary distribution. -/
lemma stationaryPayoff_eq_realized {n : ℕ} (hn : 1 ≤ n) {b c u : ℝ} {q p : Strategy n}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (hq : IsValidStrategy q) (hp : IsValidStrategy p) :
    stationaryPayoff b c u q p =
      ∑ s : Hist n,
        stationaryDist u q p s * stagePayoff b c (s.1 ⟨0, hn⟩) (s.2 ⟨0, hn⟩) := by
  have hμ := stationaryDist_isStationary hu0 hu1 hq hp
  have hstep := stationary_expect_step hμ (fun s => stagePayoff b c (s.1 ⟨0, hn⟩) (s.2 ⟨0, hn⟩))
  rw [hstep]
  rfl

/-- `p` is a partner at error rate `ε` if `p` is valid, `lim_{u ↓ 0} π_u(p, p) = b - c`
holding the nominal rule `p` fixed, and no valid nominal memory-`n` deviation `q`
(which may condition on both players' histories) improves on `π_ε(p, p)`. -/
def IsPartner {n : ℕ} (b c ε : ℝ) (p : Strategy n) : Prop :=
  IsValidStrategy p ∧
  Tendsto (fun u => stationaryPayoff b c u p p)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (b - c)) ∧
  ∀ q : Strategy n, IsValidStrategy q →
    stationaryPayoff b c ε q p ≤ stationaryPayoff b c ε p p

/-- The candidate affine family from FE-275: valid rules of the exact form
`p(h) = (∑_{j=1}^n λ_j (a_j - g_j / b) + 1 - c/b - 2ε) / (1 - 2ε)`
for nonnegative weights `λ_1, ..., λ_n` summing to `1`. -/
def InCandidateFamily {n : ℕ} (b c ε : ℝ) (p : Strategy n) : Prop :=
  IsValidStrategy p ∧
  ∃ lam : Fin n → ℝ,
    (∀ j : Fin n, 0 ≤ lam j) ∧
    (∑ j : Fin n, lam j = 1) ∧
    ∀ h : Hist n,
      p h =
        ((∑ j : Fin n, lam j * (coopInd (h.1 j) - oppStagePayoff b c h j / b)) +
          1 - c / b - 2 * ε) / (1 - 2 * ε)

/-! ## Section 6: Concrete Counterexample (`n = 3, b = 4, c = 1, ε = 1/4`) -/

/-- The explicit reactive-3 nonlinear coboundary partner:
`pCounter(d₁, d₂, d₃) = 1/2 + 1/4 * (d₁ + d₃ + d₁ * d₂ - d₂ * d₃)`. -/
noncomputable def pCounter : Strategy 3 :=
  fun h =>
    1 / 2 + 1 / 4 *
      (coopInd (h.2 0) + coopInd (h.2 2) +
        coopInd (h.2 0) * coopInd (h.2 1) - coopInd (h.2 1) * coopInd (h.2 2))

lemma pCounter_reactive : IsReactive pCounter := by
  intro a₁ a₂ d
  rfl

lemma pCounter_valid : IsValidStrategy pCounter := by
  intro h
  rcases h with ⟨a, d⟩
  dsimp only [pCounter]
  generalize d 0 = x0
  generalize d 1 = x1
  generalize d 2 = x2
  cases x0 <;> cases x1 <;> cases x2 <;> simp only [coopInd, Set.mem_Icc] <;> norm_num

/-- Exact Bellman potential / relative-value function certifying `π_(1/4)(q, pCounter) = 2`
for every memory-3 strategy `q`. -/
noncomputable def hBias (s : Hist 3) : ℝ :=
  coopInd (s.1 0) + (1 / 2) * coopInd (s.1 1) + (1 / 2) * coopInd (s.1 2) -
    (1 / 2) * coopInd (s.1 1) * coopInd (s.1 2)

lemma shiftVec3_0 (a : Action) (x : Fin 3 → Action) : shiftVec a x 0 = a := by
  rfl

lemma shiftVec3_1 (a : Action) (x : Fin 3 → Action) : shiftVec a x 1 = x 0 := by
  rfl

lemma shiftVec3_2 (a : Action) (x : Fin 3 → Action) : shiftVec a x 2 = x 1 := by
  rfl

/-- Pointwise Bellman identity: for every state `s` and every strategy `q`,
`r(s, q) + E[hBias(S') | s, q] - hBias(s) = 2`. -/
lemma pCounter_bellman (q : Strategy 3) (s : Hist 3) :
    expStagePayoff 4 1 (1 / 4) q pCounter s +
      (∑ s' : Hist 3, transMat (1 / 4) q pCounter s s' * hBias s') -
      hBias s = 2 := by
  rw [expStagePayoff_eq, transMat_sum_mul]
  simp only [Action.sum_univ, actionProb, shiftHist, hBias, pCounter, swapHist,
    shiftVec3_0, shiftVec3_1, shiftVec3_2, coopInd, effProb_eq]
  ring

/-- Against `pCounter` at `ε = 1/4`, every valid nominal memory-3 strategy `q` earns exactly `2`. -/
theorem pCounter_payoff_eq_two (q : Strategy 3) (hq : IsValidStrategy q) :
    stationaryPayoff 4 1 (1 / 4) q pCounter = 2 := by
  let μ := stationaryDist (1 / 4) q pCounter
  have hu0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hu1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hμ : IsStationary (transMat (1 / 4) q pCounter) μ :=
    stationaryDist_isStationary hu0 hu1 hq pCounter_valid
  have hcancel :
      ∑ s : Hist 3, μ s * (∑ s' : Hist 3, transMat (1 / 4) q pCounter s s' * hBias s') =
        ∑ s : Hist 3, μ s * hBias s := by
    calc
      ∑ s : Hist 3, μ s * (∑ s' : Hist 3, transMat (1 / 4) q pCounter s s' * hBias s')
          = ∑ s : Hist 3, ∑ s' : Hist 3, μ s * (transMat (1 / 4) q pCounter s s' * hBias s') := by
            refine Finset.sum_congr rfl fun s _ => Finset.mul_sum ..
      _ = ∑ s' : Hist 3, ∑ s : Hist 3, μ s * (transMat (1 / 4) q pCounter s s' * hBias s') :=
            Finset.sum_comm
      _ = ∑ s' : Hist 3, (∑ s : Hist 3, μ s * transMat (1 / 4) q pCounter s s') * hBias s' := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm
      _ = ∑ s' : Hist 3, μ s' * hBias s' := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [show ∑ s, μ s * transMat (1 / 4) q pCounter s s' = μ s' from congrFun hμ.2 s']
  have hsum :
      ∑ s : Hist 3,
        μ s * (expStagePayoff 4 1 (1 / 4) q pCounter s +
          (∑ s' : Hist 3, transMat (1 / 4) q pCounter s s' * hBias s') - hBias s) = 2 := by
    calc
      ∑ s : Hist 3,
          μ s * (expStagePayoff 4 1 (1 / 4) q pCounter s +
            (∑ s' : Hist 3, transMat (1 / 4) q pCounter s s' * hBias s') - hBias s)
          = ∑ s : Hist 3, μ s * 2 := by
            refine Finset.sum_congr rfl fun s _ => by rw [pCounter_bellman q s]
      _ = (∑ s : Hist 3, μ s) * 2 := (Finset.sum_mul ..).symm
      _ = 2 := by rw [hμ.1.2, one_mul]
  have hsplit :
      ∑ s : Hist 3,
        μ s * (expStagePayoff 4 1 (1 / 4) q pCounter s +
          (∑ s' : Hist 3, transMat (1 / 4) q pCounter s s' * hBias s') - hBias s) =
      stationaryPayoff 4 1 (1 / 4) q pCounter := by
    have h1 :
        ∀ s : Hist 3,
          μ s * (expStagePayoff 4 1 (1 / 4) q pCounter s +
            (∑ s' : Hist 3, transMat (1 / 4) q pCounter s s' * hBias s') - hBias s) =
          μ s * expStagePayoff 4 1 (1 / 4) q pCounter s +
            μ s * (∑ s' : Hist 3, transMat (1 / 4) q pCounter s s' * hBias s') -
            μ s * hBias s := fun s => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, hcancel, add_sub_cancel_right]
    rfl
  linarith

/-- Shift-invariance identities for any stationary distribution on `Hist 3`. -/
lemma stationary3_shift_1 {u : ℝ} {q p : Strategy 3} {μ : Hist 3 → ℝ}
    (hμ : IsStationary (transMat u q p) μ) :
    ∑ s : Hist 3, μ s * coopInd (s.1 1) = ∑ s : Hist 3, μ s * coopInd (s.1 0) := by
  have h := stationary_expect_step hμ (fun s => coopInd (s.1 1))
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [shiftHist, shiftVec3_1]
  have hsum1 :
      ∑ nx : Action, ∑ ny : Action, actionProb u (q s) nx * actionProb u (p (swapHist s)) ny = 1 := by
    simp_rw [← Finset.mul_sum, actionProb_sum, mul_one, actionProb_sum]
  calc
    ∑ nx : Action, ∑ ny : Action,
        actionProb u (q s) nx * actionProb u (p (swapHist s)) ny * coopInd (s.1 0)
        = (∑ nx : Action, ∑ ny : Action,
            actionProb u (q s) nx * actionProb u (p (swapHist s)) ny) * coopInd (s.1 0) := by
          simp_rw [← Finset.sum_mul]
    _ = coopInd (s.1 0) := by rw [hsum1, one_mul]

lemma stationary3_shift_2 {u : ℝ} {q p : Strategy 3} {μ : Hist 3 → ℝ}
    (hμ : IsStationary (transMat u q p) μ) :
    ∑ s : Hist 3, μ s * coopInd (s.1 2) = ∑ s : Hist 3, μ s * coopInd (s.1 1) := by
  have h := stationary_expect_step hμ (fun s => coopInd (s.1 2))
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [shiftHist, shiftVec3_2]
  have hsum1 :
      ∑ nx : Action, ∑ ny : Action, actionProb u (q s) nx * actionProb u (p (swapHist s)) ny = 1 := by
    simp_rw [← Finset.mul_sum, actionProb_sum, mul_one, actionProb_sum]
  calc
    ∑ nx : Action, ∑ ny : Action,
        actionProb u (q s) nx * actionProb u (p (swapHist s)) ny * coopInd (s.1 1)
        = (∑ nx : Action, ∑ ny : Action,
            actionProb u (q s) nx * actionProb u (p (swapHist s)) ny) * coopInd (s.1 1) := by
          simp_rw [← Finset.sum_mul]
    _ = coopInd (s.1 1) := by rw [hsum1, one_mul]

lemma stationary3_shift_pair {u : ℝ} {q p : Strategy 3} {μ : Hist 3 → ℝ}
    (hμ : IsStationary (transMat u q p) μ) :
    ∑ s : Hist 3, μ s * (coopInd (s.1 1) * coopInd (s.1 2)) =
      ∑ s : Hist 3, μ s * (coopInd (s.1 0) * coopInd (s.1 1)) := by
  have h := stationary_expect_step hμ (fun s => coopInd (s.1 1) * coopInd (s.1 2))
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [shiftHist, shiftVec3_1, shiftVec3_2]
  have hsum1 :
      ∑ nx : Action, ∑ ny : Action, actionProb u (q s) nx * actionProb u (p (swapHist s)) ny = 1 := by
    simp_rw [← Finset.mul_sum, actionProb_sum, mul_one, actionProb_sum]
  calc
    ∑ nx : Action, ∑ ny : Action,
        actionProb u (q s) nx * actionProb u (p (swapHist s)) ny *
          (coopInd (s.1 0) * coopInd (s.1 1))
        = (∑ nx : Action, ∑ ny : Action,
            actionProb u (q s) nx * actionProb u (p (swapHist s)) ny) *
            (coopInd (s.1 0) * coopInd (s.1 1)) := by
          simp_rw [← Finset.sum_mul]
    _ = coopInd (s.1 0) * coopInd (s.1 1) := by rw [hsum1, one_mul]

/-- Exact self-play payoff of `pCounter` at every error rate `u ∈ (0, 1/2)`:
`π_u(pCounter, pCounter) = 3 / (1 + 2u)`. -/
theorem pCounter_self_payoff {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    stationaryPayoff 4 1 u pCounter pCounter = 3 / (1 + 2 * u) := by
  let μ := stationaryDist u pCounter pCounter
  have hμ : IsStationary (transMat u pCounter pCounter) μ :=
    stationaryDist_isStationary hu0 hu1 pCounter_valid pCounter_valid
  let ex : ℝ := ∑ s : Hist 3, μ s * coopInd (s.1 0)
  let ey : ℝ := ∑ s : Hist 3, μ s * coopInd (s.2 0)
  have hex_eq_ey : ey = ex := by
    simp only [ey, ex]
    rw [← Equiv.sum_comp (swapEquiv 3)]
    refine Finset.sum_congr rfl fun s _ => ?_
    change stationaryDist u pCounter pCounter (swapHist s) * coopInd (s.1 0) =
      stationaryDist u pCounter pCounter s * coopInd (s.1 0)
    rw [stationaryDist_swap hu0 hu1 pCounter_valid s]
  have hey_eff : ey = ∑ s : Hist 3, μ s * effProb u (pCounter (swapHist s)) := by
    have hstep := stationary_expect_step hμ (fun s => coopInd (s.2 0))
    rw [show ey = ∑ s : Hist 3, μ s * coopInd (s.2 0) from rfl, hstep]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp only [Action.sum_univ, actionProb, shiftHist, shiftVec3_0, coopInd]
    ring
  have hex_eff : ex = ∑ s : Hist 3, μ s * effProb u (pCounter s) := by
    have hstep := stationary_expect_step hμ (fun s => coopInd (s.1 0))
    rw [show ex = ∑ s : Hist 3, μ s * coopInd (s.1 0) from rfl, hstep]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp only [Action.sum_univ, actionProb, shiftHist, shiftVec3_0, coopInd]
    ring
  have hsh1 : ∑ s : Hist 3, μ s * coopInd (s.1 1) = ex := stationary3_shift_1 hμ
  have hsh2 : ∑ s : Hist 3, μ s * coopInd (s.1 2) = ex := by
    rw [stationary3_shift_2 hμ, hsh1]
  have hshpair :
      ∑ s : Hist 3, μ s * (coopInd (s.1 1) * coopInd (s.1 2)) =
        ∑ s : Hist 3, μ s * (coopInd (s.1 0) * coopInd (s.1 1)) :=
    stationary3_shift_pair hμ
  have hself_eq : ex = 1 / 2 + (1 - 2 * u) / 2 * ex := by
    have hexpand :
        ∀ s : Hist 3,
          μ s * effProb u (pCounter (swapHist s)) =
            (1 / 2) * μ s +
              ((1 - 2 * u) / 4) * (μ s * coopInd (s.1 0)) +
              ((1 - 2 * u) / 4) * (μ s * coopInd (s.1 2)) +
              ((1 - 2 * u) / 4) * (μ s * (coopInd (s.1 0) * coopInd (s.1 1))) -
              ((1 - 2 * u) / 4) * (μ s * (coopInd (s.1 1) * coopInd (s.1 2))) := by
      intro s
      simp only [effProb_eq, pCounter, swapHist]
      ring
    have hcalc :
        ∑ s : Hist 3, μ s * effProb u (pCounter (swapHist s)) =
          1 / 2 + (1 - 2 * u) / 2 * ex := by
      simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hμ.1.2, hsh2, hshpair]
      change 1 / 2 * 1 + (1 - 2 * u) / 4 * ex + (1 - 2 * u) / 4 * ex +
        (1 - 2 * u) / 4 * (∑ s : Hist 3, μ s * (coopInd (s.1 0) * coopInd (s.1 1))) -
        (1 - 2 * u) / 4 * (∑ s : Hist 3, μ s * (coopInd (s.1 0) * coopInd (s.1 1))) = _
      ring
    linarith [hex_eq_ey, hey_eff, hcalc]
  have hden : 1 + 2 * u ≠ 0 := by linarith
  have hex_val : ex = 1 / (1 + 2 * u) := by
    have hlin : (1 + 2 * u) * ex = 1 := by linarith
    field_simp [hden]
    linarith
  have hpi : stationaryPayoff 4 1 u pCounter pCounter = 4 * ey - ex := by
    change ∑ s : Hist 3, μ s * expStagePayoff 4 1 u pCounter pCounter s = 4 * ey - ex
    simp_rw [expStagePayoff_eq]
    have hrew :
        ∀ s : Hist 3,
          μ s * (4 * effProb u (pCounter (swapHist s)) - 1 * effProb u (pCounter s)) =
            4 * (μ s * effProb u (pCounter (swapHist s))) - μ s * effProb u (pCounter s) :=
      fun s => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hey_eff, ← hex_eff]
  rw [hpi, hex_eq_ey, hex_val]
  ring

/-- Vanishing-noise limit: `lim_{u ↓ 0} π_u(pCounter, pCounter) = 3 = 4 - 1`. -/
theorem pCounter_tendsto :
    Tendsto (fun u => stationaryPayoff 4 1 u pCounter pCounter)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 - 1)) := by
  have hden_cont : ContinuousAt (fun u : ℝ => (1 : ℝ) + 2 * u) 0 :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have hden_ne : (1 : ℝ) + 2 * (0 : ℝ) ≠ 0 := by norm_num
  have hcont : ContinuousAt (fun u : ℝ => (3 : ℝ) / (1 + 2 * u)) 0 :=
    continuousAt_const.div hden_cont hden_ne
  have hlim :
      Tendsto (fun u : ℝ => (3 : ℝ) / (1 + 2 * u)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 - 1)) := by
    have h0 : Tendsto (fun u : ℝ => (3 : ℝ) / (1 + 2 * u)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((3 : ℝ) / (1 + 2 * 0))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hval : (3 : ℝ) / (1 + 2 * 0) = 4 - 1 := by norm_num
    rwa [hval] at h0
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
  exact (pCounter_self_payoff hu.1 hu.2).symm

/-- `pCounter` is a partner at `ε = 1/4` for `b = 4, c = 1`. -/
theorem pCounter_isPartner : IsPartner 4 1 (1 / 4) pCounter := by
  refine ⟨pCounter_valid, pCounter_tendsto, ?_⟩
  intro q hq
  rw [pCounter_payoff_eq_two q hq, pCounter_payoff_eq_two pCounter pCounter_valid]

/-- `pCounter` does not belong to the candidate affine family (its cross-difference is `1/4 ≠ 0`). -/
theorem pCounter_not_in_candidate : ¬ InCandidateFamily 4 1 (1 / 4) pCounter := by
  rintro ⟨_, lam, _, _, hcand⟩
  let a0 : Fin 3 → Action := fun _ => Action.D
  let d110 : Fin 3 → Action := fun j => match j with | 0 => Action.C | 1 => Action.C | 2 => Action.D
  let d100 : Fin 3 → Action := fun j => match j with | 0 => Action.C | 1 => Action.D | 2 => Action.D
  let d010 : Fin 3 → Action := fun j => match j with | 0 => Action.D | 1 => Action.C | 2 => Action.D
  let d000 : Fin 3 → Action := fun j => match j with | 0 => Action.D | 1 => Action.D | 2 => Action.D
  have h110 := hcand (a0, d110)
  have h100 := hcand (a0, d100)
  have h010 := hcand (a0, d010)
  have h000 := hcand (a0, d000)
  simp only [pCounter, Fin.sum_univ_three, oppStagePayoff, a0, d110, d100, d010, d000,
    coopInd] at h110 h100 h010 h000
  norm_num at h110 h100 h010 h000
  linarith

/-! ## Section 7: Headline Counterexample and Disproof Theorems -/

/-- Explicit quantitative summary of the concrete `n = 3, b = 4, c = 1, ε = 1/4` counterexample. -/
theorem pCounter_counterexample :
    IsValidStrategy pCounter ∧
    IsReactive pCounter ∧
    (∀ q : Strategy 3, IsValidStrategy q → stationaryPayoff 4 1 (1 / 4) q pCounter = 2) ∧
    (∀ u : ℝ, 0 < u → u < 1 / 2 → stationaryPayoff 4 1 u pCounter pCounter = 3 / (1 + 2 * u)) ∧
    Tendsto (fun u => stationaryPayoff 4 1 u pCounter pCounter)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 - 1)) ∧
    IsPartner 4 1 (1 / 4) pCounter ∧
    ¬ InCandidateFamily 4 1 (1 / 4) pCounter :=
  ⟨pCounter_valid, pCounter_reactive, pCounter_payoff_eq_two,
    fun _ hu0 hu1 => pCounter_self_payoff hu0 hu1,
    pCounter_tendsto, pCounter_isPartner, pCounter_not_in_candidate⟩

/-- Headline disproof of FE-275: it is false that for every admissible `n ≥ 1`, `b > c > 0`,
and `ε ∈ (0, 1/2)`, every reactive-`n` partner at `ε` belongs to the candidate affine family. -/
theorem fe275_disproof :
    ¬ (∀ (n : ℕ), 1 ≤ n →
        ∀ (b c ε : ℝ), 0 < c → c < b → 0 < ε → ε < 1 / 2 →
          ∀ (p : Strategy n), IsReactive p → IsPartner b c ε p →
            InCandidateFamily b c ε p) := by
  intro hall
  have hmem :=
    hall 3 (by decide) 4 1 (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      pCounter pCounter_reactive pCounter_isPartner
  exact pCounter_not_in_candidate hmem

end FE275

#print axioms FE275.fe275_disproof
#print axioms FE275.pCounter_counterexample
