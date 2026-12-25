import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace FE206

open scoped BigOperators

/-!
FE-206: Impossibility of Efficient On-the-Fly Sampling of Optimal Persuasion

Standalone Lean 4.36.0 formalization of the disproof of FE-206
(single-receiver Bayesian persuasion with independent actions, exact rational
marginals, `[0, 1]`-normalized rational payoffs, and at most 5 types per action).
-/

/-! ## Section 1: Core Bayesian Persuasion Model -/

/-- An independent-actions Bayesian persuasion instance with explicit finite
type spaces, strictly positive rational marginals, and rational payoffs. -/
structure PersuasionInstance where
  numActions : ℕ
  numActions_pos : 0 < numActions
  numTypes : Fin numActions → ℕ
  numTypes_pos : ∀ i, 0 < numTypes i
  marginal : ∀ i : Fin numActions, Fin (numTypes i) → ℚ
  marginal_pos : ∀ i t, 0 < marginal i t
  marginal_sum : ∀ i, ∑ t : Fin (numTypes i), marginal i t = 1
  receiverPayoff : ∀ i : Fin numActions, Fin (numTypes i) → ℚ
  senderPayoff : ∀ i : Fin numActions, Fin (numTypes i) → ℚ

instance instNeZeroNumActions (I : PersuasionInstance) : NeZero I.numActions :=
  ⟨Nat.ne_of_gt I.numActions_pos⟩

instance instNeZeroNumTypes (I : PersuasionInstance) (i : Fin I.numActions) :
    NeZero (I.numTypes i) :=
  ⟨Nat.ne_of_gt (I.numTypes_pos i)⟩

/-- A realized type profile specifying the type of each action. -/
abbrev Profile (I : PersuasionInstance) : Type :=
  ∀ i : Fin I.numActions, Fin (I.numTypes i)

/-- Rational product prior probability of a realized profile. -/
def PersuasionInstance.priorProbQ (I : PersuasionInstance) (θ : Profile I) : ℚ :=
  ∏ i : Fin I.numActions, I.marginal i (θ i)

/-- Real-valued product prior probability of a realized profile. -/
def PersuasionInstance.priorProb (I : PersuasionInstance) (θ : Profile I) : ℝ :=
  (I.priorProbQ θ : ℝ)

lemma PersuasionInstance.priorProbQ_pos (I : PersuasionInstance) (θ : Profile I) :
    0 < I.priorProbQ θ :=
  Finset.prod_pos fun i _ => I.marginal_pos i (θ i)

lemma PersuasionInstance.priorProb_pos (I : PersuasionInstance) (θ : Profile I) :
    0 < I.priorProb θ := by
  unfold PersuasionInstance.priorProb
  exact_mod_cast I.priorProbQ_pos θ

lemma PersuasionInstance.priorProb_nonneg (I : PersuasionInstance) (θ : Profile I) :
    0 ≤ I.priorProb θ :=
  le_of_lt (I.priorProb_pos θ)

lemma PersuasionInstance.sum_priorProbQ (I : PersuasionInstance) :
    ∑ θ : Profile I, I.priorProbQ θ = 1 := by
  unfold PersuasionInstance.priorProbQ
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => I.marginal_sum i

lemma PersuasionInstance.sum_priorProb (I : PersuasionInstance) :
    ∑ θ : Profile I, I.priorProb θ = 1 := by
  unfold PersuasionInstance.priorProb
  exact_mod_cast I.sum_priorProbQ

/-- All receiver and sender payoffs lie in `[0, 1]`. -/
def PersuasionInstance.IsNormalized (I : PersuasionInstance) : Prop :=
  (∀ i t, 0 ≤ I.receiverPayoff i t ∧ I.receiverPayoff i t ≤ 1) ∧
  (∀ i t, 0 ≤ I.senderPayoff i t ∧ I.senderPayoff i t ≤ 1)

/-- Binary bit-length of a natural number. -/
def natBitLen (n : ℕ) : ℕ := Nat.log2 n + 1

/-- Binary bit-length of an integer (sign + magnitude). -/
def intBitLen (z : ℤ) : ℕ := natBitLen z.natAbs + 1

/-- Binary bit-length of a reduced rational number. -/
def ratBitLen (q : ℚ) : ℕ := intBitLen q.num + natBitLen q.den

/-- Total binary encoding size of an explicit independent-actions instance. -/
def PersuasionInstance.encodingSize (I : PersuasionInstance) : ℕ :=
  ∑ i : Fin I.numActions, ∑ t : Fin (I.numTypes i),
    (ratBitLen (I.marginal i t) + ratBitLen (I.receiverPayoff i t) + ratBitLen (I.senderPayoff i t))

/-- A randomized recommendation policy: `φ i θ` is the probability of recommending
action `i` given realized type profile `θ`. -/
abbrev Policy (I : PersuasionInstance) : Type :=
  Fin I.numActions → Profile I → ℝ

/-- A valid randomized policy assigns a probability distribution over actions at every profile. -/
def PersuasionInstance.IsValidPolicy (I : PersuasionInstance) (φ : Policy I) : Prop :=
  (∀ i θ, 0 ≤ φ i θ) ∧ (∀ θ, ∑ i : Fin I.numActions, φ i θ = 1)

lemma PersuasionInstance.IsValidPolicy.le_one {I : PersuasionInstance} {φ : Policy I}
    (hφ : I.IsValidPolicy φ) (i : Fin I.numActions) (θ : Profile I) :
    φ i θ ≤ 1 := by
  have hle : φ i θ ≤ ∑ j : Fin I.numActions, φ j θ :=
    Finset.single_le_sum (fun j _ => hφ.1 j θ) (Finset.mem_univ i)
  linarith [hφ.2 θ]

/-- Ex ante probability that action `i` is recommended under policy `φ`. -/
def PersuasionInstance.actionProb (I : PersuasionInstance) (φ : Policy I)
    (i : Fin I.numActions) : ℝ :=
  ∑ θ : Profile I, I.priorProb θ * φ i θ

/-- Receiver's conditional expected payoff from taking action `j` given recommendation `i`. -/
noncomputable def PersuasionInstance.condReceiverPayoff (I : PersuasionInstance) (φ : Policy I)
    (i j : Fin I.numActions) : ℝ :=
  (∑ θ : Profile I, I.priorProb θ * φ i θ * (I.receiverPayoff j (θ j) : ℝ)) / I.actionProb φ i

/-- Exact persuasiveness (obedience): for every recommendation of positive probability,
following it maximizes the receiver's conditional expected payoff. -/
def PersuasionInstance.IsPersuasive (I : PersuasionInstance) (φ : Policy I) : Prop :=
  I.IsValidPolicy φ ∧
  ∀ i : Fin I.numActions, 0 < I.actionProb φ i →
    ∀ j : Fin I.numActions, I.condReceiverPayoff φ i j ≤ I.condReceiverPayoff φ i i

/-- Exact equivalence between conditional-expectation obedience and the `n(n-1)` linear
incentive-compatibility inequalities. -/
lemma PersuasionInstance.isPersuasive_iff_linear (I : PersuasionInstance) (φ : Policy I) :
    I.IsPersuasive φ ↔
      I.IsValidPolicy φ ∧
      ∀ i j : Fin I.numActions,
        0 ≤ ∑ θ : Profile I, I.priorProb θ * φ i θ *
              ((I.receiverPayoff i (θ i) : ℝ) - (I.receiverPayoff j (θ j) : ℝ)) := by
  constructor
  · rintro ⟨hval, hpers⟩
    refine ⟨hval, fun i j => ?_⟩
    have hnonneg : 0 ≤ I.actionProb φ i :=
      Finset.sum_nonneg fun θ _ => mul_nonneg (I.priorProb_nonneg θ) (hval.1 i θ)
    rcases lt_or_eq_of_le hnonneg with hpos | hzero
    · have hcond := hpers i hpos j
      unfold PersuasionInstance.condReceiverPayoff at hcond
      rw [div_le_div_iff_of_pos_right hpos] at hcond
      have hsub :
          ∑ θ : Profile I, I.priorProb θ * φ i θ *
            ((I.receiverPayoff i (θ i) : ℝ) - (I.receiverPayoff j (θ j) : ℝ)) =
          (∑ θ : Profile I, I.priorProb θ * φ i θ * (I.receiverPayoff i (θ i) : ℝ)) -
          (∑ θ : Profile I, I.priorProb θ * φ i θ * (I.receiverPayoff j (θ j) : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun θ _ => by ring
      linarith
    · have hall : ∀ θ : Profile I, I.priorProb θ * φ i θ = 0 := fun θ =>
        (Finset.sum_eq_zero_iff_of_nonneg fun θ' _ =>
          mul_nonneg (I.priorProb_nonneg θ') (hval.1 i θ')).mp hzero.symm θ (Finset.mem_univ θ)
      have hsum0 :
          ∑ θ : Profile I, I.priorProb θ * φ i θ *
            ((I.receiverPayoff i (θ i) : ℝ) - (I.receiverPayoff j (θ j) : ℝ)) = 0 :=
        Finset.sum_eq_zero fun θ _ => by simp [hall θ]
      linarith
  · rintro ⟨hval, hlin⟩
    refine ⟨hval, fun i hpos j => ?_⟩
    unfold PersuasionInstance.condReceiverPayoff
    rw [div_le_div_iff_of_pos_right hpos]
    have h := hlin i j
    have hsub :
        ∑ θ : Profile I, I.priorProb θ * φ i θ *
          ((I.receiverPayoff i (θ i) : ℝ) - (I.receiverPayoff j (θ j) : ℝ)) =
        (∑ θ : Profile I, I.priorProb θ * φ i θ * (I.receiverPayoff i (θ i) : ℝ)) -
        (∑ θ : Profile I, I.priorProb θ * φ i θ * (I.receiverPayoff j (θ j) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun θ _ => by ring
    linarith

/-- Ex ante expected sender payoff of policy `φ`. -/
def PersuasionInstance.senderUtility (I : PersuasionInstance) (φ : Policy I) : ℝ :=
  ∑ θ : Profile I, I.priorProb θ *
    ∑ i : Fin I.numActions, φ i θ * (I.senderPayoff i (θ i) : ℝ)

/-- Optimal ex ante expected sender utility over all exact persuasive policies. -/
noncomputable def PersuasionInstance.OPT (I : PersuasionInstance) : ℝ :=
  sSup { v : ℝ | ∃ φ : Policy I, I.IsPersuasive φ ∧ I.senderUtility φ = v }

/-- A policy is exact optimal if it is persuasive and achieves `OPT`. -/
def PersuasionInstance.IsOptimal (I : PersuasionInstance) (φ : Policy I) : Prop :=
  I.IsPersuasive φ ∧ I.senderUtility φ = I.OPT

/-- Every persuasion instance admits a persuasive policy (full information / receiver best response). -/
lemma PersuasionInstance.exists_persuasive (I : PersuasionInstance) :
    ∃ φ : Policy I, I.IsPersuasive φ := by
  have hbest : ∀ θ : Profile I,
      ∃ i : Fin I.numActions, ∀ j : Fin I.numActions,
        I.receiverPayoff j (θ j) ≤ I.receiverPayoff i (θ i) := by
    intro θ
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin I.numActions))
      (fun j => I.receiverPayoff j (θ j)) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose best hbest using hbest
  refine ⟨fun i θ => if i = best θ then 1 else 0, ?_⟩
  rw [I.isPersuasive_iff_linear]
  refine ⟨⟨fun i θ => by dsimp only; split_ifs <;> norm_num, fun θ => by simp⟩, fun i j => ?_⟩
  refine Finset.sum_nonneg fun θ _ => ?_
  by_cases h : i = best θ
  · subst h
    have hle : (I.receiverPayoff j (θ j) : ℝ) ≤ (I.receiverPayoff (best θ) (θ (best θ)) : ℝ) := by
      exact_mod_cast hbest θ j
    have : 0 ≤ (I.receiverPayoff (best θ) (θ (best θ)) : ℝ) - (I.receiverPayoff j (θ j) : ℝ) := by
      linarith
    simp only [↓reduceIte, mul_one]
    exact mul_nonneg (I.priorProb_nonneg θ) this
  · simp [h]

lemma PersuasionInstance.bddAbove_persuasive_values (I : PersuasionInstance) :
    BddAbove { v : ℝ | ∃ φ : Policy I, I.IsPersuasive φ ∧ I.senderUtility φ = v } := by
  refine ⟨∑ θ : Profile I, I.priorProb θ *
      ∑ i : Fin I.numActions, |(I.senderPayoff i (θ i) : ℝ)|, ?_⟩
  rintro v ⟨φ, hpers, rfl⟩
  unfold PersuasionInstance.senderUtility
  refine Finset.sum_le_sum fun θ _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (I.priorProb_nonneg θ)
  refine Finset.sum_le_sum fun i _ => ?_
  calc φ i θ * (I.senderPayoff i (θ i) : ℝ)
      ≤ φ i θ * |(I.senderPayoff i (θ i) : ℝ)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (hpers.1.1 i θ)
    _ ≤ 1 * |(I.senderPayoff i (θ i) : ℝ)| :=
        mul_le_mul_of_nonneg_right (hpers.1.le_one i θ) (abs_nonneg _)
    _ = |(I.senderPayoff i (θ i) : ℝ)| := one_mul _

lemma PersuasionInstance.senderUtility_le_OPT {I : PersuasionInstance} {φ : Policy I}
    (hφ : I.IsPersuasive φ) : I.senderUtility φ ≤ I.OPT :=
  le_csSup I.bddAbove_persuasive_values ⟨φ, hφ, rfl⟩

lemma PersuasionInstance.exists_isOptimal (I : PersuasionInstance) :
    ∃ φ : Policy I, I.IsOptimal φ := by
  let S : Set (Policy I) := { φ | I.IsPersuasive φ }
  have hS_ne : S.Nonempty := I.exists_persuasive
  have hBox_compact : IsCompact
      { φ : Policy I | ∀ i θ, φ i θ ∈ Set.Icc (0 : ℝ) 1 } := by
    have h1 : IsCompact (Set.pi Set.univ fun _ : Fin I.numActions =>
        Set.pi Set.univ fun _ : Profile I => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    convert h1 using 1
    ext φ
    simp [Pi.le_def, forall_and]
  have hS_sub : S ⊆ { φ : Policy I | ∀ i θ, φ i θ ∈ Set.Icc (0 : ℝ) 1 } := by
    intro φ hφ i θ
    exact ⟨hφ.1.1 i θ, hφ.1.le_one i θ⟩
  have hS_closed : IsClosed S := by
    have hEq : S =
        (⋂ i, ⋂ θ, { φ : Policy I | (0 : ℝ) ≤ φ i θ }) ∩
        (⋂ θ, { φ : Policy I | ∑ i : Fin I.numActions, φ i θ = 1 }) ∩
        (⋂ i, ⋂ j, { φ : Policy I | (0 : ℝ) ≤ ∑ θ : Profile I, I.priorProb θ * φ i θ *
          ((I.receiverPayoff i (θ i) : ℝ) - (I.receiverPayoff j (θ j) : ℝ)) }) := by
      ext φ
      simp only [S, Set.mem_ofPred_eq, I.isPersuasive_iff_linear, PersuasionInstance.IsValidPolicy,
        Set.mem_inter_iff, Set.mem_iInter]
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_iInter fun θ =>
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun θ => isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop))
  have hS_compact : IsCompact S := hBox_compact.of_isClosed_subset hS_closed hS_sub
  have hcont : Continuous I.senderUtility := by
    unfold PersuasionInstance.senderUtility
    fun_prop
  obtain ⟨φ, hφS, hφmax⟩ := hS_compact.exists_isMaxOn hS_ne hcont.continuousOn
  refine ⟨φ, hφS, le_antisymm (I.senderUtility_le_OPT hφS) ?_⟩
  refine csSup_le ⟨I.senderUtility φ, φ, hφS, rfl⟩ ?_
  rintro v ⟨ψ, hψ, rfl⟩
  exact hφmax hψ

lemma PersuasionInstance.isOptimal_iff (I : PersuasionInstance) (φ : Policy I) :
    I.IsOptimal φ ↔
      I.IsPersuasive φ ∧ ∀ ψ : Policy I, I.IsPersuasive ψ → I.senderUtility ψ ≤ I.senderUtility φ := by
  constructor
  · rintro ⟨hφ, heq⟩
    exact ⟨hφ, fun ψ hψ => heq.symm ▸ I.senderUtility_le_OPT hψ⟩
  · rintro ⟨hφ, hmax⟩
    refine ⟨hφ, le_antisymm (I.senderUtility_le_OPT hφ) ?_⟩
    exact csSup_le ⟨I.senderUtility φ, φ, hφ, rfl⟩ (by rintro v ⟨ψ, hψ, rfl⟩; exact hmax ψ hψ)

/-- Total variation distance between two distributions on `Fin n`. -/
noncomputable def tvDist {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, |p i - q i|

lemma tvDist_nonneg {n : ℕ} (p q : Fin n → ℝ) : 0 ≤ tvDist p q := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma abs_sub_le_tvDist {n : ℕ} [NeZero n] {p q : Fin n → ℝ}
    (hp : ∑ i : Fin n, p i = 1) (hq : ∑ i : Fin n, q i = 1) (i₀ : Fin n) :
    |p i₀ - q i₀| ≤ tvDist p q := by
  unfold tvDist
  have hsum0 : ∑ i : Fin n, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hq, sub_self]
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => p i - q i) (Finset.mem_univ i₀)
  have hrest : -(p i₀ - q i₀) = ∑ i ∈ Finset.univ.erase i₀, (p i - q i) := by linarith
  have htri : |p i₀ - q i₀| ≤ ∑ i ∈ Finset.univ.erase i₀, |p i - q i| := by
    rw [← abs_neg, hrest]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsplit_abs := Finset.add_sum_erase Finset.univ (fun i => |p i - q i|) (Finset.mem_univ i₀)
  linarith

/-- Prior-average total variation distance between two policies. -/
noncomputable def PersuasionInstance.priorAvgTV (I : PersuasionInstance) (φ ψ : Policy I) : ℝ :=
  ∑ θ : Profile I, I.priorProb θ * tvDist (fun i => φ i θ) (fun i => ψ i θ)

/-- Ex ante `γ`-approximate persuasiveness. -/
def PersuasionInstance.IsApproxPersuasive (I : PersuasionInstance) (γ : ℝ) (φ : Policy I) : Prop :=
  I.IsValidPolicy φ ∧
  ∀ i j : Fin I.numActions,
    -γ ≤ ∑ θ : Profile I, I.priorProb θ * φ i θ *
           ((I.receiverPayoff i (θ i) : ℝ) - (I.receiverPayoff j (θ j) : ℝ))

/-- Ex ante `η`-approximate optimality. -/
def PersuasionInstance.IsApproxOptimal (I : PersuasionInstance) (η : ℝ) (φ : Policy I) : Prop :=
  I.OPT - η ≤ I.senderUtility φ

/-- Number of subsets `x ∈ {0, 1}^k` with exact weight sum `∑_j a_j x_j = T`. -/
def subsetSumCount {k : ℕ} (a : Fin k → ℕ) (T : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin k → Bool =>
    (∑ j : Fin k, if x j then a j else 0) = T).card

/-- Bicriteria separation threshold `τ(k, A)` from Theorem 3. -/
noncomputable def tau (k A : ℕ) : ℝ :=
  1 / ((64 * (10 : ℝ) ^ 16) * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k)

/-! ## Section 2: Lemma 1 (Exact Reduction, Strong Duality, Complementary Slackness, Affine Invariance) -/

/-- Non-zero actions `{1, ..., n - 1}`. -/
abbrev OtherAction (I : PersuasionInstance) : Type :=
  { j : Fin I.numActions // j ≠ 0 }

/-- Feasibility in the reduced action-0 linear program `(R-LP)`. -/
def PersuasionInstance.IsReducedFeasible (I : PersuasionInstance) (φ₀ : Profile I → ℝ) : Prop :=
  (∀ θ, 0 ≤ φ₀ θ ∧ φ₀ θ ≤ 1) ∧
  ∀ j : OtherAction I,
    0 ≤ ∑ θ : Profile I, I.priorProb θ * φ₀ θ *
          ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))

/-- Objective of the reduced action-0 linear program `(R-LP)`. -/
def PersuasionInstance.reducedUtility (I : PersuasionInstance) (φ₀ : Profile I → ℝ) : ℝ :=
  ∑ θ : Profile I, I.priorProb θ * φ₀ θ * (I.senderPayoff 0 (θ 0) : ℝ)

/-- Optimal value of the reduced action-0 linear program `(R-LP)`. -/
noncomputable def PersuasionInstance.OPT_red (I : PersuasionInstance) : ℝ :=
  sSup { v : ℝ | ∃ φ₀ : Profile I → ℝ, I.IsReducedFeasible φ₀ ∧ I.reducedUtility φ₀ = v }

/-- Virtual value `w_0(θ; λ)` in the Lagrangian dual `(D-LP)`. -/
def PersuasionInstance.virtualValue (I : PersuasionInstance)
    (lam : OtherAction I → ℝ) (θ : Profile I) : ℝ :=
  (I.senderPayoff 0 (θ 0) : ℝ) +
  ∑ j : OtherAction I, lam j *
    ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))

/-- Lagrangian dual objective `g(λ) = E[(w_0(θ; λ))_+]`. -/
def PersuasionInstance.dualObj (I : PersuasionInstance) (lam : OtherAction I → ℝ) : ℝ :=
  ∑ θ : Profile I, I.priorProb θ * max (I.virtualValue lam θ) 0

/-- Exact Lagrangian identity: `E[φ₀ w₀(λ)] = E[s₀ φ₀] + ∑_j λ_j E[φ₀ (r₀ - r_j)]`. -/
lemma PersuasionInstance.sum_virtualValue_eq (I : PersuasionInstance)
    (lam : OtherAction I → ℝ) (φ₀ : Profile I → ℝ) :
    ∑ θ : Profile I, I.priorProb θ * φ₀ θ * I.virtualValue lam θ =
      I.reducedUtility φ₀ +
      ∑ j : OtherAction I, lam j *
        (∑ θ : Profile I, I.priorProb θ * φ₀ θ *
          ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))) := by
  unfold PersuasionInstance.virtualValue PersuasionInstance.reducedUtility
  have h1 :
      ∑ θ : Profile I, I.priorProb θ * φ₀ θ *
        ((I.senderPayoff 0 (θ 0) : ℝ) +
          ∑ j : OtherAction I, lam j *
            ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))) =
      (∑ θ : Profile I, I.priorProb θ * φ₀ θ * (I.senderPayoff 0 (θ 0) : ℝ)) +
      ∑ θ : Profile I, ∑ j : OtherAction I,
        I.priorProb θ * φ₀ θ * (lam j *
          ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [mul_add, Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ => by ring

/-- Weak duality for `(R-LP)` and `(D-LP)`. -/
lemma PersuasionInstance.weak_duality (I : PersuasionInstance)
    {lam : OtherAction I → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {φ₀ : Profile I → ℝ} (hφ : I.IsReducedFeasible φ₀) :
    I.reducedUtility φ₀ ≤ I.dualObj lam := by
  have hlag := I.sum_virtualValue_eq lam φ₀
  have hslack : 0 ≤ ∑ j : OtherAction I, lam j *
      (∑ θ : Profile I, I.priorProb θ * φ₀ θ *
        ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hlam j) (hφ.2 j)
  have hpt : ∑ θ : Profile I, I.priorProb θ * φ₀ θ * I.virtualValue lam θ ≤ I.dualObj lam := by
    unfold PersuasionInstance.dualObj
    refine Finset.sum_le_sum fun θ _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (I.priorProb_nonneg θ)
    rcases le_total 0 (I.virtualValue lam θ) with hw | hw
    · rw [max_eq_left hw]
      exact mul_le_of_le_one_left hw (hφ.1 θ).2
    · rw [max_eq_right hw]
      exact mul_nonpos_of_nonneg_of_nonpos (hφ.1 θ).1 hw
  linarith

/-- Lemma 1 (Parts 1 & 2): Exact reduction from the full `n`-action persuasion LP
to the action-0 reduced LP `(R-LP)` when `s_0 > 0` and `s_j = 0` for `j ≠ 0`. -/
lemma PersuasionInstance.reduction_opt_eq (I : PersuasionInstance)
    (hn : 2 ≤ I.numActions)
    (hs0 : ∀ t, 0 < I.senderPayoff 0 t)
    (hs_other : ∀ j : Fin I.numActions, j ≠ 0 → ∀ t, I.senderPayoff j t = 0) :
    I.OPT = I.OPT_red ∧
    (∀ φ : Policy I, I.IsOptimal φ →
      I.IsReducedFeasible (φ 0) ∧ I.reducedUtility (φ 0) = I.OPT_red) := by
  have hutil_eq : ∀ φ : Policy I, I.senderUtility φ = I.reducedUtility (φ 0) := by
    intro φ
    unfold PersuasionInstance.senderUtility PersuasionInstance.reducedUtility
    refine Finset.sum_congr rfl fun θ _ => ?_
    have hsingle : ∑ i : Fin I.numActions, φ i θ * (I.senderPayoff i (θ i) : ℝ) =
        φ 0 θ * (I.senderPayoff 0 (θ 0) : ℝ) := by
      refine Finset.sum_eq_single 0 ?_ (fun h => (h (Finset.mem_univ 0)).elim)
      intro j _ hj
      simp [hs_other j hj]
    rw [hsingle, mul_assoc]
  have hbdd_red : BddAbove { v : ℝ | ∃ φ₀, I.IsReducedFeasible φ₀ ∧ I.reducedUtility φ₀ = v } := by
    refine ⟨∑ θ : Profile I, I.priorProb θ * |(I.senderPayoff 0 (θ 0) : ℝ)|, ?_⟩
    rintro v ⟨φ₀, hφ₀, rfl⟩
    unfold PersuasionInstance.reducedUtility
    refine Finset.sum_le_sum fun θ _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (I.priorProb_nonneg θ)
    calc φ₀ θ * (I.senderPayoff 0 (θ 0) : ℝ)
        ≤ φ₀ θ * |(I.senderPayoff 0 (θ 0) : ℝ)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hφ₀.1 θ).1
      _ ≤ 1 * |(I.senderPayoff 0 (θ 0) : ℝ)| :=
          mul_le_mul_of_nonneg_right (hφ₀.1 θ).2 (abs_nonneg _)
      _ = |(I.senderPayoff 0 (θ 0) : ℝ)| := one_mul _
  have hne_red : { v : ℝ | ∃ φ₀, I.IsReducedFeasible φ₀ ∧ I.reducedUtility φ₀ = v }.Nonempty := by
    refine ⟨0, fun _ => 0, ⟨fun _ => ⟨le_rfl, by norm_num⟩, fun j => by simp⟩, by
      unfold PersuasionInstance.reducedUtility; simp⟩
  have hopt_le : I.OPT ≤ I.OPT_red := by
    obtain ⟨φ, hφ⟩ := I.exists_isOptimal
    rw [← hφ.2, hutil_eq φ]
    refine le_csSup hbdd_red ⟨φ 0, ?_, rfl⟩
    have hlin := (I.isPersuasive_iff_linear φ).mp hφ.1
    exact ⟨fun θ => ⟨hlin.1.1 0 θ, hlin.1.le_one 0 θ⟩, fun j => hlin.2 0 j.1⟩
  have hred_le : I.OPT_red ≤ I.OPT := by
    refine csSup_le hne_red ?_
    rintro v ⟨φ₀, hφ₀, rfl⟩
    have hother_ne : (Finset.univ.erase (0 : Fin I.numActions)).Nonempty := by
      refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by
        intro h; have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩⟩
    have hbest_other : ∀ θ : Profile I,
        ∃ j : Fin I.numActions, j ≠ 0 ∧
          ∀ ℓ : Fin I.numActions, ℓ ≠ 0 →
            I.receiverPayoff ℓ (θ ℓ) ≤ I.receiverPayoff j (θ j) := by
      intro θ
      obtain ⟨j, hjmem, hjmax⟩ := Finset.exists_max_image
        (Finset.univ.erase (0 : Fin I.numActions))
        (fun ℓ => I.receiverPayoff ℓ (θ ℓ)) hother_ne
      exact ⟨j, (Finset.mem_erase.mp hjmem).1, fun ℓ hℓ =>
        hjmax ℓ (Finset.mem_erase.mpr ⟨hℓ, Finset.mem_univ _⟩)⟩
    choose bestOther hbestOther_ne hbestOther_max using hbest_other
    let φt₀ : Profile I → ℝ := fun θ =>
      if ∀ j : Fin I.numActions, I.receiverPayoff j (θ j) ≤ I.receiverPayoff 0 (θ 0) then 1
      else φ₀ θ
    let φt : Policy I := fun i θ =>
      if i = 0 then φt₀ θ
      else if i = bestOther θ then 1 - φt₀ θ
      else 0
    have hφt₀_bounds : ∀ θ, 0 ≤ φt₀ θ ∧ φt₀ θ ≤ 1 := by
      intro θ
      dsimp only [φt₀]
      split_ifs
      · exact ⟨by norm_num, le_rfl⟩
      · exact hφ₀.1 θ
    have hφt_valid : I.IsValidPolicy φt := by
      refine ⟨fun i θ => ?_, fun θ => ?_⟩
      · dsimp only [φt]
        split_ifs
        · exact (hφt₀_bounds θ).1
        · linarith [(hφt₀_bounds θ).2]
        · exact le_rfl
      · have hsplit := Finset.add_sum_erase Finset.univ (fun i => φt i θ) (Finset.mem_univ 0)
        rw [← hsplit]
        have h0 : φt 0 θ = φt₀ θ := by simp [φt]
        have hrest : ∑ i ∈ Finset.univ.erase 0, φt i θ = 1 - φt₀ θ := by
          rw [Finset.sum_eq_single (bestOther θ)]
          · simp [φt, hbestOther_ne θ]
          · intro i hi hne
            have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
            simp [φt, hi0, hne]
          · intro hmem
            exfalso
            exact hmem (Finset.mem_erase.mpr ⟨hbestOther_ne θ, Finset.mem_univ _⟩)
        linarith
    have hφt_pers : I.IsPersuasive φt := by
      rw [I.isPersuasive_iff_linear]
      refine ⟨hφt_valid, fun i j => ?_⟩
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · subst hj0; simp
        · have hdiff :
              ∑ θ : Profile I, I.priorProb θ * φ₀ θ *
                ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j (θ j) : ℝ)) ≤
              ∑ θ : Profile I, I.priorProb θ * φt 0 θ *
                ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j (θ j) : ℝ)) := by
            refine Finset.sum_le_sum fun θ _ => ?_
            have h0 : φt 0 θ = φt₀ θ := by simp [φt]
            rw [h0]
            dsimp only [φt₀]
            split_ifs with hdom
            · have hge : (0 : ℝ) ≤ (I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j (θ j) : ℝ) := by
                have : (I.receiverPayoff j (θ j) : ℝ) ≤ (I.receiverPayoff 0 (θ 0) : ℝ) := by
                  exact_mod_cast hdom j
                linarith
              have hle1 : I.priorProb θ * φ₀ θ ≤ I.priorProb θ * 1 :=
                mul_le_mul_of_nonneg_left (hφ₀.1 θ).2 (I.priorProb_nonneg θ)
              exact mul_le_mul_of_nonneg_right hle1 hge
            · exact le_rfl
          exact le_trans (hφ₀.2 ⟨j, hj0⟩) hdiff
      · refine Finset.sum_nonneg fun θ _ => ?_
        by_cases hib : i = bestOther θ
        · subst hib
          have hval : φt (bestOther θ) θ = 1 - φt₀ θ := by simp [φt, hbestOther_ne θ]
          rw [hval]
          by_cases hdom : ∀ ℓ : Fin I.numActions,
              I.receiverPayoff ℓ (θ ℓ) ≤ I.receiverPayoff 0 (θ 0)
          · have h1 : φt₀ θ = 1 := by simp [φt₀, hdom]
            simp [h1]
          · push Not at hdom
            rcases hdom with ⟨ℓ₀, hℓ₀⟩
            have hℓ₀_ne : ℓ₀ ≠ 0 := by
              intro h; subst h; exact lt_irrefl _ hℓ₀
            have hge_j : I.receiverPayoff j (θ j) ≤ I.receiverPayoff (bestOther θ) (θ (bestOther θ)) := by
              by_cases hj0 : j = 0
              · subst hj0
                exact le_trans (le_of_lt hℓ₀) (hbestOther_max θ ℓ₀ hℓ₀_ne)
              · exact hbestOther_max θ j hj0
            have hge_r : (0 : ℝ) ≤
                (I.receiverPayoff (bestOther θ) (θ (bestOther θ)) : ℝ) -
                (I.receiverPayoff j (θ j) : ℝ) := by
              have : (I.receiverPayoff j (θ j) : ℝ) ≤
                  (I.receiverPayoff (bestOther θ) (θ (bestOther θ)) : ℝ) := by
                exact_mod_cast hge_j
              linarith
            exact mul_nonneg (mul_nonneg (I.priorProb_nonneg θ) (by linarith [(hφt₀_bounds θ).2])) hge_r
        · simp [φt, hi0, hib]
    have hutil_ge : I.reducedUtility φ₀ ≤ I.senderUtility φt := by
      rw [hutil_eq φt]
      unfold PersuasionInstance.reducedUtility
      refine Finset.sum_le_sum fun θ _ => ?_
      have h0 : φt 0 θ = φt₀ θ := by simp [φt]
      rw [h0]
      have hle : φ₀ θ ≤ φt₀ θ := by
        dsimp only [φt₀]
        split_ifs
        · exact (hφ₀.1 θ).2
        · exact le_rfl
      have hs0_r : (0 : ℝ) < (I.senderPayoff 0 (θ 0) : ℝ) := by exact_mod_cast hs0 (θ 0)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (I.priorProb_nonneg θ)) (le_of_lt hs0_r)
    exact le_trans hutil_ge (I.senderUtility_le_OPT hφt_pers)
  have heq : I.OPT = I.OPT_red := le_antisymm hopt_le hred_le
  refine ⟨heq, fun φ hφ => ?_⟩
  have hlin := (I.isPersuasive_iff_linear φ).mp hφ.1
  refine ⟨⟨fun θ => ⟨hlin.1.1 0 θ, hlin.1.le_one 0 θ⟩, fun j => hlin.2 0 j.1⟩, ?_⟩
  rw [← hutil_eq φ, hφ.2, heq]

/-- Strong duality for `(R-LP)` under Slater's condition, proved directly via
geometric Hahn-Banach separation (`geometric_hahn_banach_compact_closed`). -/
lemma PersuasionInstance.strong_duality_of_slater (I : PersuasionInstance)
    (φ_s : Profile I → ℝ)
    (hφs_bounds : ∀ θ, 0 ≤ φ_s θ ∧ φ_s θ ≤ 1)
    (hφs_strict : ∀ j : OtherAction I,
      0 < ∑ θ : Profile I, I.priorProb θ * φ_s θ *
            ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))) :
    ∃ lam : OtherAction I → ℝ, (∀ j, 0 ≤ lam j) ∧ I.dualObj lam = I.OPT_red := by
  let B : Set (Profile I → ℝ) := { φ | ∀ θ, φ θ ∈ Set.Icc (0 : ℝ) 1 }
  let F : Set (Profile I → ℝ) := { φ | I.IsReducedFeasible φ }
  have hB_compact : IsCompact B := by
    convert (isCompact_univ_pi fun _ : Profile I => isCompact_Icc (a := (0 : ℝ)) (b := 1)) using 1
    ext φ; simp [B, Pi.le_def, forall_and]
  have hB_convex : Convex ℝ B := by
    have hconv : Convex ℝ (Set.pi (Set.univ : Set (Profile I)) fun _ => Set.Icc (0 : ℝ) 1) :=
      convex_pi fun _ _ => convex_Icc (0 : ℝ) 1
    convert hconv using 1
    ext φ; simp [B, Pi.le_def, forall_and]
  have hF_closed : IsClosed F := by
    have hEq : F =
        (⋂ θ, { φ : Profile I → ℝ | (0 : ℝ) ≤ φ θ }) ∩
        (⋂ θ, { φ : Profile I → ℝ | φ θ ≤ 1 }) ∩
        (⋂ j : OtherAction I, { φ : Profile I → ℝ | (0 : ℝ) ≤
          ∑ θ : Profile I, I.priorProb θ * φ θ *
            ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ)) }) := by
      ext φ
      simp only [F, PersuasionInstance.IsReducedFeasible, Set.mem_ofPred_eq,
        Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨fun θ => (h1 θ).1, fun θ => (h1 θ).2⟩, h2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun θ => ⟨h1 θ, h2 θ⟩, h3⟩⟩
    rw [hEq]
    refine ((isClosed_iInter fun θ => isClosed_le continuous_const (continuous_apply θ)).inter
      (isClosed_iInter fun θ => isClosed_le (continuous_apply θ) continuous_const)).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop))
  have hF_sub : F ⊆ B := fun φ hφ θ => hφ.1 θ
  have hF_compact : IsCompact F := hB_compact.of_isClosed_subset hF_closed hF_sub
  have hF_ne : F.Nonempty := ⟨φ_s, hφs_bounds, fun j => le_of_lt (hφs_strict j)⟩
  have hobj_cont : Continuous I.reducedUtility := by
    unfold PersuasionInstance.reducedUtility
    fun_prop
  obtain ⟨φ_opt, hφ_opt_F, hφ_opt_max⟩ := hF_compact.exists_isMaxOn hF_ne hobj_cont.continuousOn
  have hV_eq : I.OPT_red = I.reducedUtility φ_opt := by
    unfold PersuasionInstance.OPT_red
    apply le_antisymm
    · refine csSup_le ⟨I.reducedUtility φ_opt, φ_opt, hφ_opt_F, rfl⟩ ?_
      rintro v ⟨φ, hφ, rfl⟩
      exact hφ_opt_max hφ
    · refine le_csSup ?_ ⟨φ_opt, hφ_opt_F, rfl⟩
      refine ⟨I.reducedUtility φ_opt, ?_⟩
      rintro v ⟨φ, hφ, rfl⟩
      exact hφ_opt_max hφ
  let L : (Profile I → ℝ) →ₗ[ℝ] (ℝ × (OtherAction I → ℝ)) :=
    { toFun := fun φ =>
        (I.reducedUtility φ, fun j =>
          ∑ θ : Profile I, I.priorProb θ * φ θ *
            ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ)))
      map_add' := fun φ ψ => by
        ext
        · simp only [Prod.fst_add, PersuasionInstance.reducedUtility, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun θ _ => by simp [Pi.add_apply]; ring
        · simp only [Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun θ _ => by ring
      map_smul' := fun c φ => by
        ext
        · simp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply,
            PersuasionInstance.reducedUtility, Finset.mul_sum]
          exact Finset.sum_congr rfl fun θ _ => by simp [Pi.smul_apply]; ring
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun θ _ => by ring }
  have hL_cont : Continuous L := by
    refine Continuous.prodMk hobj_cont (continuous_pi fun j => ?_)
    fun_prop
  let K₀ : Set (ℝ × (OtherAction I → ℝ)) := L '' B
  have hK₀_compact : IsCompact K₀ := hB_compact.image hL_cont
  have hK₀_convex : Convex ℝ K₀ := hB_convex.linear_image L
  have h_approx : ∀ δ : ℝ, 0 < δ →
      ∃ lam : OtherAction I → ℝ, (∀ j, 0 ≤ lam j) ∧ I.dualObj lam < I.OPT_red + δ := by
    intro δ hδ
    let U : Set (ℝ × (OtherAction I → ℝ)) :=
      { z | I.OPT_red + δ ≤ z.1 ∧ ∀ j, 0 ≤ z.2 j }
    have hU_closed : IsClosed U := by
      have hEq : U = { z : ℝ × (OtherAction I → ℝ) | I.OPT_red + δ ≤ z.1 } ∩
          (⋂ j : OtherAction I, { z : ℝ × (OtherAction I → ℝ) | (0 : ℝ) ≤ z.2 j }) := by
        ext z; simp [U]
      rw [hEq]
      exact (isClosed_le continuous_const continuous_fst).inter
        (isClosed_iInter fun j => isClosed_le continuous_const ((continuous_apply j).comp continuous_snd))
    have hU_convex : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      refine ⟨?_, fun j => ?_⟩
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        have hcomb : a * (I.OPT_red + δ) + b * (I.OPT_red + δ) = I.OPT_red + δ := by
          rw [← add_mul, hab, one_mul]
        nlinarith [hx.1, hy.1]
      · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.2 j)) (mul_nonneg hb (hy.2 j))
    have hdisj : Disjoint K₀ U := by
      rw [Set.disjoint_left]
      rintro z ⟨φ, hφB, rfl⟩ hzU
      have hφF : I.IsReducedFeasible φ := ⟨hφB, hzU.2⟩
      have hle : I.reducedUtility φ ≤ I.OPT_red := by
        rw [hV_eq]; exact hφ_opt_max hφF
      have hge : I.OPT_red + δ ≤ I.reducedUtility φ := hzU.1
      linarith
    obtain ⟨f, u, v, hfK, huv, hfU⟩ :=
      geometric_hahn_banach_compact_closed hK₀_convex hK₀_compact hU_convex hU_closed hdisj
    let α : ℝ := f (1, 0)
    let β : OtherAction I → ℝ := fun j => f (0, Pi.single j 1)
    have hf_decomp : ∀ (r : ℝ) (w : OtherAction I → ℝ),
        f (r, w) = α * r + ∑ j : OtherAction I, β j * w j := by
      intro r w
      have hvec : (r, w) = r • ((1 : ℝ), (0 : OtherAction I → ℝ)) +
          ∑ j : OtherAction I, (w j) • ((0 : ℝ), Pi.single j (1 : ℝ)) := by
        ext
        · simp [Prod.fst_sum]
        · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.zero_apply,
            smul_zero, zero_add]
          have hsum : (∑ j : OtherAction I, (w j) • ((0 : ℝ), Pi.single j (1 : ℝ))).2 =
              ∑ j : OtherAction I, (w j) • Pi.single j (1 : ℝ) := by
            rw [Prod.snd_sum]; rfl
          rw [hsum, Finset.sum_apply]
          simp [Pi.single_apply]
      conv_lhs => rw [hvec]
      rw [map_add, map_smul, map_sum]
      simp only [smul_eq_mul, map_smul]
      rw [mul_comm r α]
      congr 1
      refine Finset.sum_congr rfl fun j _ => mul_comm (w j) (β j)
    have hβ_nonneg : ∀ j : OtherAction I, 0 ≤ β j := by
      intro j
      by_contra hneg
      push Not at hneg
      let t : ℝ := (|v| + |α * (I.OPT_red + δ)| + 1) / (-β j)
      have ht_pos : 0 ≤ t := div_nonneg (by positivity) (by linarith)
      have hmem : (I.OPT_red + δ, Pi.single (M := fun _ : OtherAction I => ℝ) j t) ∈ U := by
        refine ⟨le_rfl, fun i => ?_⟩
        by_cases hi : i = j
        · subst hi; simp [ht_pos]
        · simp [Pi.single_eq_of_ne hi]
      have hlt := hfU _ hmem
      rw [hf_decomp] at hlt
      have hsingle : ∑ i : OtherAction I,
          β i * Pi.single (M := fun _ : OtherAction I => ℝ) j t i = β j * t := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hsingle] at hlt
      have hbt : β j * t = -(|v| + |α * (I.OPT_red + δ)| + 1) := by
        dsimp only [t]
        have hne : β j ≠ 0 := ne_of_lt hneg
        field_simp [hne]
      have hv_le : -|v| ≤ v := neg_abs_le v
      have ha_le : α * (I.OPT_red + δ) ≤ |α * (I.OPT_red + δ)| := le_abs_self _
      linarith
    have hα_pos : 0 < α := by
      have hmemK : L φ_opt ∈ K₀ := ⟨φ_opt, hφ_opt_F.1, rfl⟩
      have hmemU : (I.OPT_red + δ, 0) ∈ U := ⟨le_rfl, fun _ => le_rfl⟩
      have hlt : f (L φ_opt) < f (I.OPT_red + δ, 0) :=
        lt_trans (lt_trans (hfK _ hmemK) huv) (hfU _ hmemU)
      have hf1 : f (L φ_opt) = α * I.OPT_red + ∑ j : OtherAction I, β j * (L φ_opt).2 j := by
        have := hf_decomp (L φ_opt).1 (L φ_opt).2
        rw [Prod.mk.eta] at this
        simpa [L, hV_eq] using this
      have hf2 : f (I.OPT_red + δ, 0) = α * (I.OPT_red + δ) := by
        rw [hf_decomp]; simp
      have hsum_nn : 0 ≤ ∑ j : OtherAction I, β j * (L φ_opt).2 j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hβ_nonneg j) (hφ_opt_F.2 j)
      have hαδ : 0 < α * δ := by linarith
      exact pos_of_mul_pos_left hαδ (le_of_lt hδ)
    let lam : OtherAction I → ℝ := fun j => β j / α
    have hlam_nn : ∀ j, 0 ≤ lam j := fun j => div_nonneg (hβ_nonneg j) (le_of_lt hα_pos)
    refine ⟨lam, hlam_nn, ?_⟩
    let φ_max : Profile I → ℝ := fun θ => if 0 ≤ I.virtualValue lam θ then 1 else 0
    have hφ_max_B : φ_max ∈ B := by
      intro θ; dsimp only [φ_max]; split_ifs <;> norm_num
    have hlt : f (L φ_max) < f (I.OPT_red + δ, 0) :=
      lt_trans (lt_trans (hfK _ ⟨φ_max, hφ_max_B, rfl⟩) huv) (hfU _ ⟨le_rfl, fun _ => le_rfl⟩)
    have hf1 : f (L φ_max) = α * (L φ_max).1 + ∑ j : OtherAction I, β j * (L φ_max).2 j := by
      have := hf_decomp (L φ_max).1 (L φ_max).2
      rwa [Prod.mk.eta] at this
    have hf2 : f (I.OPT_red + δ, 0) = α * (I.OPT_red + δ) := by
      rw [hf_decomp]; simp
    have hdiv : (L φ_max).1 + ∑ j : OtherAction I, lam j * (L φ_max).2 j < I.OPT_red + δ := by
      have hmul : α * ((L φ_max).1 + ∑ j : OtherAction I, lam j * (L φ_max).2 j) =
          α * (L φ_max).1 + ∑ j : OtherAction I, β j * (L φ_max).2 j := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [lam]
        have hαne : α ≠ 0 := ne_of_gt hα_pos
        field_simp [hαne]
      nlinarith
    have hdual_eq : I.dualObj lam = (L φ_max).1 + ∑ j : OtherAction I, lam j * (L φ_max).2 j := by
      have hlag := I.sum_virtualValue_eq lam φ_max
      change I.dualObj lam = I.reducedUtility φ_max +
        ∑ j : OtherAction I, lam j *
          (∑ θ : Profile I, I.priorProb θ * φ_max θ *
            ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ)))
      rw [← hlag]
      unfold PersuasionInstance.dualObj
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [mul_assoc]
      congr 1
      dsimp only [φ_max]
      split_ifs with hw
      · rw [one_mul, max_eq_left hw]
      · push Not at hw
        rw [zero_mul, max_eq_right (le_of_lt hw)]
    linarith
  -- Compact dual box from Slater slacks
  let slack : OtherAction I → ℝ := fun j =>
    ∑ θ : Profile I, I.priorProb θ * φ_s θ *
      ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))
  let R : OtherAction I → ℝ := fun j => max 0 ((I.OPT_red + 1 - I.reducedUtility φ_s) / slack j)
  let Box : Set (OtherAction I → ℝ) := { lam | ∀ j, lam j ∈ Set.Icc (0 : ℝ) (R j) }
  have hBox_compact : IsCompact Box := by
    convert (isCompact_univ_pi fun j : OtherAction I => isCompact_Icc (a := (0 : ℝ)) (b := R j)) using 1
    ext lam; simp [Box, Pi.le_def, forall_and]
  have hBox_ne : Box.Nonempty := ⟨0, fun j => ⟨le_rfl, le_max_left _ _⟩⟩
  have hdual_cont : Continuous I.dualObj := by
    unfold PersuasionInstance.dualObj PersuasionInstance.virtualValue
    fun_prop
  obtain ⟨lam_opt, hlam_box, hlam_min⟩ := hBox_compact.exists_isMinOn hBox_ne hdual_cont.continuousOn
  refine ⟨lam_opt, fun j => (hlam_box j).1, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push Not at hgt
    let δ : ℝ := min 1 ((I.dualObj lam_opt - I.OPT_red) / 2)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    obtain ⟨lam_δ, hlam_δ_nn, hlam_δ_lt⟩ := h_approx δ hδ_pos
    have hlam_δ_box : lam_δ ∈ Box := by
      intro j
      refine ⟨hlam_δ_nn j, le_trans ?_ (le_max_right _ _)⟩
      have hlag := I.sum_virtualValue_eq lam_δ φ_s
      have hpt : ∑ θ : Profile I, I.priorProb θ * φ_s θ * I.virtualValue lam_δ θ ≤ I.dualObj lam_δ := by
        unfold PersuasionInstance.dualObj
        refine Finset.sum_le_sum fun θ _ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (I.priorProb_nonneg θ)
        rcases le_total 0 (I.virtualValue lam_δ θ) with hw | hw
        · rw [max_eq_left hw]; exact mul_le_of_le_one_left hw (hφs_bounds θ).2
        · rw [max_eq_right hw]; exact mul_nonpos_of_nonneg_of_nonpos (hφs_bounds θ).1 hw
      have hsingle : lam_δ j * slack j ≤ ∑ i : OtherAction I, lam_δ i * slack i :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hlam_δ_nn i) (le_of_lt (hφs_strict i)))
          (Finset.mem_univ j)
      have hmul_le : lam_δ j * slack j ≤ I.OPT_red + 1 - I.reducedUtility φ_s := by
        dsimp only [slack] at hsingle ⊢
        linarith
      exact (le_div_iff₀ (hφs_strict j)).mpr hmul_le
    have hmin_le : I.dualObj lam_opt ≤ I.dualObj lam_δ := hlam_min hlam_δ_box
    have hδ_half : δ ≤ (I.dualObj lam_opt - I.OPT_red) / 2 := min_le_right _ _
    linarith
  · rw [hV_eq]
    exact I.weak_duality (fun j => (hlam_box j).1) hφ_opt_F

/-- Exact complementary slackness for `(R-LP)` and `(D-LP)` (using `p(θ) > 0`). -/
lemma PersuasionInstance.complementary_slackness (I : PersuasionInstance)
    {lam : OtherAction I → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hdual : I.dualObj lam = I.OPT_red)
    {φ₀ : Profile I → ℝ} (hφ : I.IsReducedFeasible φ₀)
    (hopt : I.reducedUtility φ₀ = I.OPT_red) :
    (∀ θ, 0 < I.virtualValue lam θ → φ₀ θ = 1) ∧
    (∀ θ, I.virtualValue lam θ < 0 → φ₀ θ = 0) ∧
    (∀ j : OtherAction I, 0 < lam j →
      ∑ θ : Profile I, I.priorProb θ * φ₀ θ *
        ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ)) = 0) := by
  have hlag := I.sum_virtualValue_eq lam φ₀
  have hgap :
      (∑ θ : Profile I, I.priorProb θ * (max (I.virtualValue lam θ) 0 - φ₀ θ * I.virtualValue lam θ)) +
      (∑ j : OtherAction I, lam j *
        (∑ θ : Profile I, I.priorProb θ * φ₀ θ *
          ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ)))) = 0 := by
    have h1 :
        ∑ θ : Profile I, I.priorProb θ * (max (I.virtualValue lam θ) 0 - φ₀ θ * I.virtualValue lam θ) =
        I.dualObj lam - ∑ θ : Profile I, I.priorProb θ * φ₀ θ * I.virtualValue lam θ := by
      unfold PersuasionInstance.dualObj
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun θ _ => by ring
    linarith
  have hpt_nn : ∀ θ, 0 ≤ I.priorProb θ *
      (max (I.virtualValue lam θ) 0 - φ₀ θ * I.virtualValue lam θ) := by
    intro θ
    refine mul_nonneg (I.priorProb_nonneg θ) ?_
    rcases le_total 0 (I.virtualValue lam θ) with hw | hw
    · rw [max_eq_left hw]; nlinarith [(hφ.1 θ).2]
    · rw [max_eq_right hw]; nlinarith [(hφ.1 θ).1]
  have hdual_nn : ∀ j : OtherAction I, 0 ≤ lam j *
      (∑ θ : Profile I, I.priorProb θ * φ₀ θ *
        ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))) :=
    fun j => mul_nonneg (hlam j) (hφ.2 j)
  have hsum1_nn : 0 ≤ ∑ θ : Profile I, I.priorProb θ *
      (max (I.virtualValue lam θ) 0 - φ₀ θ * I.virtualValue lam θ) :=
    Finset.sum_nonneg fun θ _ => hpt_nn θ
  have hsum2_nn : 0 ≤ ∑ j : OtherAction I, lam j *
      (∑ θ : Profile I, I.priorProb θ * φ₀ θ *
        ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))) :=
    Finset.sum_nonneg fun j _ => hdual_nn j
  have hsum1_zero : ∑ θ : Profile I, I.priorProb θ *
      (max (I.virtualValue lam θ) 0 - φ₀ θ * I.virtualValue lam θ) = 0 := by linarith
  have hsum2_zero : ∑ j : OtherAction I, lam j *
      (∑ θ : Profile I, I.priorProb θ * φ₀ θ *
        ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))) = 0 := by linarith
  have hpt_zero : ∀ θ, max (I.virtualValue lam θ) 0 - φ₀ θ * I.virtualValue lam θ = 0 := by
    intro θ
    have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun θ' _ => hpt_nn θ').mp
      hsum1_zero θ (Finset.mem_univ θ)
    exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt (I.priorProb_pos θ))
  refine ⟨fun θ hw => ?_, fun θ hw => ?_, fun j hj => ?_⟩
  · have h := hpt_zero θ
    rw [max_eq_left (le_of_lt hw)] at h
    have hmul : (1 - φ₀ θ) * I.virtualValue lam θ = 0 := by linarith
    have := (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hw)
    linarith
  · have h := hpt_zero θ
    rw [max_eq_right (le_of_lt hw)] at h
    have hmul : φ₀ θ * I.virtualValue lam θ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (ne_of_lt hw)
  · have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hdual_nn j').mp
      hsum2_zero j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hj)

/-- Positive affine payoff normalization helper: shifts and scales receiver payoffs by
`(r + shift) / D_r` and scales sender payoffs by `s / D_s`, preserving `numActions`,
`numTypes`, and `marginal` identically. -/
def PersuasionInstance.affineNormalize (I : PersuasionInstance)
    (shift D_r D_s : ℚ) : PersuasionInstance where
  numActions := I.numActions
  numActions_pos := I.numActions_pos
  numTypes := I.numTypes
  numTypes_pos := I.numTypes_pos
  marginal := I.marginal
  marginal_pos := I.marginal_pos
  marginal_sum := I.marginal_sum
  receiverPayoff := fun i t => (I.receiverPayoff i t + shift) / D_r
  senderPayoff := fun i t => I.senderPayoff i t / D_s

lemma PersuasionInstance.affineNormalize_invariance (I : PersuasionInstance)
    (shift D_r D_s : ℚ) (hDr : 0 < D_r) (hDs : 0 < D_s) :
    (∀ φ : Policy (I.affineNormalize shift D_r D_s),
      (I.affineNormalize shift D_r D_s).IsPersuasive φ ↔ I.IsPersuasive φ) ∧
    (∀ φ : Policy (I.affineNormalize shift D_r D_s),
      (I.affineNormalize shift D_r D_s).senderUtility φ = I.senderUtility φ / (D_s : ℝ)) ∧
    ((I.affineNormalize shift D_r D_s).OPT = I.OPT / (D_s : ℝ)) ∧
    (∀ φ : Policy (I.affineNormalize shift D_r D_s),
      (I.affineNormalize shift D_r D_s).IsOptimal φ ↔ I.IsOptimal φ) ∧
    (∀ (lam : OtherAction (I.affineNormalize shift D_r D_s) → ℝ)
        (θ : Profile (I.affineNormalize shift D_r D_s)),
      (I.affineNormalize shift D_r D_s).virtualValue
          (fun j => ((D_r : ℝ) / (D_s : ℝ)) * lam j) θ =
        I.virtualValue lam θ / (D_s : ℝ)) ∧
    (∀ lam : OtherAction (I.affineNormalize shift D_r D_s) → ℝ,
      (I.affineNormalize shift D_r D_s).dualObj
          (fun j => ((D_r : ℝ) / (D_s : ℝ)) * lam j) =
        I.dualObj lam / (D_s : ℝ)) := by
  have hDrR : (0 : ℝ) < (D_r : ℝ) := by exact_mod_cast hDr
  have hDsR : (0 : ℝ) < (D_s : ℝ) := by exact_mod_cast hDs
  have hr_diff : ∀ (i j : Fin I.numActions) (θ : Profile I),
      ((I.affineNormalize shift D_r D_s).receiverPayoff i (θ i) : ℝ) -
      ((I.affineNormalize shift D_r D_s).receiverPayoff j (θ j) : ℝ) =
        ((I.receiverPayoff i (θ i) : ℝ) - (I.receiverPayoff j (θ j) : ℝ)) / (D_r : ℝ) := by
    intro i j θ
    simp only [PersuasionInstance.affineNormalize, Rat.cast_div, Rat.cast_add]
    ring
  have hpers_iff : ∀ φ : Policy (I.affineNormalize shift D_r D_s),
      (I.affineNormalize shift D_r D_s).IsPersuasive φ ↔ I.IsPersuasive φ := by
    intro φ
    rw [(I.affineNormalize shift D_r D_s).isPersuasive_iff_linear φ, I.isPersuasive_iff_linear φ]
    have hval : (I.affineNormalize shift D_r D_s).IsValidPolicy φ ↔ I.IsValidPolicy φ := Iff.rfl
    refine and_congr hval (forall₂_congr fun i j => ?_)
    have hsum :
        ∑ θ : Profile (I.affineNormalize shift D_r D_s),
          (I.affineNormalize shift D_r D_s).priorProb θ * φ i θ *
            (((I.affineNormalize shift D_r D_s).receiverPayoff i (θ i) : ℝ) -
             ((I.affineNormalize shift D_r D_s).receiverPayoff j (θ j) : ℝ)) =
        (∑ θ : Profile I, I.priorProb θ * φ i θ *
          ((I.receiverPayoff i (θ i) : ℝ) - (I.receiverPayoff j (θ j) : ℝ))) / (D_r : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun θ _ => ?_
      change I.priorProb θ * φ i θ *
          (((I.affineNormalize shift D_r D_s).receiverPayoff i (θ i) : ℝ) -
           ((I.affineNormalize shift D_r D_s).receiverPayoff j (θ j) : ℝ)) = _
      rw [hr_diff i j θ]
      ring
    rw [hsum]
    exact div_nonneg_iff.trans ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => by linarith),
      fun h => Or.inl ⟨h, le_of_lt hDrR⟩⟩
  have hutil : ∀ φ : Policy (I.affineNormalize shift D_r D_s),
      (I.affineNormalize shift D_r D_s).senderUtility φ = I.senderUtility φ / (D_s : ℝ) := by
    intro φ
    unfold PersuasionInstance.senderUtility
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun θ _ => ?_
    change I.priorProb θ * ∑ i : Fin I.numActions, φ i θ * ((I.senderPayoff i (θ i) / D_s : ℚ) : ℝ) = _
    simp only [Rat.cast_div]
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hOPT : (I.affineNormalize shift D_r D_s).OPT = I.OPT / (D_s : ℝ) := by
    obtain ⟨φ, hφ⟩ := I.exists_isOptimal
    obtain ⟨ψ, hψ⟩ := (I.affineNormalize shift D_r D_s).exists_isOptimal
    have h1 : I.OPT / (D_s : ℝ) ≤ (I.affineNormalize shift D_r D_s).OPT := by
      rw [← hφ.2, ← hutil φ]
      exact (I.affineNormalize shift D_r D_s).senderUtility_le_OPT ((hpers_iff φ).mpr hφ.1)
    have h2 : (I.affineNormalize shift D_r D_s).OPT ≤ I.OPT / (D_s : ℝ) := by
      rw [← hψ.2, hutil ψ]
      exact div_le_div_of_nonneg_right (I.senderUtility_le_OPT ((hpers_iff ψ).mp hψ.1))
        (le_of_lt hDsR)
    exact le_antisymm h2 h1
  have hopt_iff : ∀ φ : Policy (I.affineNormalize shift D_r D_s),
      (I.affineNormalize shift D_r D_s).IsOptimal φ ↔ I.IsOptimal φ := by
    intro φ
    unfold PersuasionInstance.IsOptimal
    rw [hpers_iff φ, hutil φ, hOPT]
    constructor
    · rintro ⟨hp, heq⟩
      exact ⟨hp, (div_left_inj₀ (ne_of_gt hDsR)).mp heq⟩
    · rintro ⟨hp, heq⟩
      exact ⟨hp, by rw [heq]⟩
  have hvirt : ∀ (lam : OtherAction (I.affineNormalize shift D_r D_s) → ℝ)
      (θ : Profile (I.affineNormalize shift D_r D_s)),
      (I.affineNormalize shift D_r D_s).virtualValue
          (fun j => ((D_r : ℝ) / (D_s : ℝ)) * lam j) θ =
        I.virtualValue lam θ / (D_s : ℝ) := by
    intro lam θ
    unfold PersuasionInstance.virtualValue
    change ((I.senderPayoff 0 (θ 0) / D_s : ℚ) : ℝ) +
      ∑ j : OtherAction I, (((D_r : ℝ) / (D_s : ℝ)) * lam j) *
        (((I.affineNormalize shift D_r D_s).receiverPayoff 0 (θ 0) : ℝ) -
         ((I.affineNormalize shift D_r D_s).receiverPayoff j.1 (θ j.1) : ℝ)) = _
    simp only [Rat.cast_div]
    rw [add_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change (((D_r : ℝ) / (D_s : ℝ)) * lam j) *
        ((((I.receiverPayoff 0 (θ 0) + shift) / D_r : ℚ) : ℝ) -
         (((I.receiverPayoff j.1 (θ j.1) + shift) / D_r : ℚ) : ℝ)) =
      lam j * ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ)) / (D_s : ℝ)
    simp only [Rat.cast_div, Rat.cast_add]
    have hDr_ne : (D_r : ℝ) ≠ 0 := ne_of_gt hDrR
    field_simp [hDr_ne]
    ring
  have hdual : ∀ lam : OtherAction (I.affineNormalize shift D_r D_s) → ℝ,
      (I.affineNormalize shift D_r D_s).dualObj
          (fun j => ((D_r : ℝ) / (D_s : ℝ)) * lam j) =
        I.dualObj lam / (D_s : ℝ) := by
    intro lam
    unfold PersuasionInstance.dualObj
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun θ _ => ?_
    change I.priorProb θ *
        max ((I.affineNormalize shift D_r D_s).virtualValue
          (fun j => ((D_r : ℝ) / (D_s : ℝ)) * lam j) θ) 0 = _
    rw [hvirt lam θ]
    have hmax : max (I.virtualValue lam θ / (D_s : ℝ)) 0 =
        max (I.virtualValue lam θ) 0 / (D_s : ℝ) := by
      rcases le_total 0 (I.virtualValue lam θ) with hw | hw
      · rw [max_eq_left hw, max_eq_left (div_nonneg hw (le_of_lt hDsR))]
      · rw [max_eq_right hw, max_eq_right (div_nonpos_of_nonpos_of_nonneg hw (le_of_lt hDsR)),
          zero_div]
    rw [hmax]
    ring
  exact ⟨hpers_iff, hutil, hOPT, hopt_iff, hvirt, hdual⟩

/-! ## Section 3: Explicit Polynomial-Size Reduction Instance and Parameter Bounds -/

/-- Total weight `A = ∑_j a_j` of the subset-sum weights. -/
def totalWeight {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, a j

lemma totalWeight_ge_k {k : ℕ} {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j) :
    k ≤ totalWeight a := by
  calc k = ∑ _j : Fin k, 1 := by simp
    _ ≤ ∑ j : Fin k, a j := Finset.sum_le_sum fun j _ => ha j

lemma totalWeight_pos {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j) :
    1 ≤ totalWeight a :=
  le_trans hk (totalWeight_ge_k ha)

lemma a_le_totalWeight {k : ℕ} (a : Fin k → ℕ) (j : Fin k) :
    a j ≤ totalWeight a :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- Positive guard `max k 1` so rational parameters are well-defined without proof arguments. -/
def kPos (k : ℕ) : ℕ := max k 1

/-- Positive guard `max A 1`. -/
def APos (A : ℕ) : ℕ := max A 1

lemma kPos_eq {k : ℕ} (hk : 1 ≤ k) : kPos k = k := Nat.max_eq_left hk
lemma APos_eq {A : ℕ} (hA : 1 ≤ A) : APos A = A := Nat.max_eq_left hA
lemma one_le_kPos (k : ℕ) : 1 ≤ kPos k := le_max_right k 1
lemma one_le_APos (A : ℕ) : 1 ≤ APos A := le_max_right A 1

/-- Exact rational parameters of the reduction `I(a; T, K)`. -/
def qQ (k : ℕ) : ℚ := 1 / (8 * (kPos k : ℚ))
def PunitQ (k : ℕ) : ℚ := (qQ k) ^ k
def Pnon2Q (k : ℕ) : ℚ := (1 - qQ k) ^ k
def epsQ (k : ℕ) : ℚ := PunitQ k / 1000
def MQ (k A : ℕ) : ℚ := (10 ^ 9 : ℚ) * (kPos k : ℚ) ^ 2 * (APos A : ℚ) ^ 4
def BanchorQ (k A K : ℕ) : ℚ :=
  (100 * (APos A : ℚ) + 1 - epsQ k) * ((K : ℚ) - 1 / 2) / ((8 * (kPos k : ℚ) - 1) ^ k)
def shiftQ (k A : ℕ) : ℚ := 10000 * (kPos k : ℚ) * (APos A : ℚ)
def DsQ (k A : ℕ) : ℚ := MQ k A
def DrQ (k A : ℕ) : ℚ := MQ k A + shiftQ k A

/-- Number of types per action: 5 for actions `0, 1, ..., k`, and 1 for action `k + 1`. -/
def numTypesVec (k : ℕ) (i : Fin (k + 2)) : ℕ :=
  if i.val ≤ k then 5 else 1

/-- Action index for auxiliary action `j ∈ {0, ..., k - 1}` (corresponding to action `j + 1`). -/
def auxIdx {k : ℕ} (j : Fin k) : Fin (k + 2) :=
  ⟨j.val + 1, by omega⟩

/-- Action index for action `k + 1`. -/
def lastIdx (k : ℕ) : Fin (k + 2) :=
  ⟨k + 1, by omega⟩

lemma auxIdx_ne_zero {k : ℕ} (j : Fin k) : auxIdx j ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [auxIdx] at this

lemma lastIdx_ne_zero (k : ℕ) : lastIdx k ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [lastIdx] at this

lemma auxIdx_ne_lastIdx {k : ℕ} (j : Fin k) : auxIdx j ≠ lastIdx k := by
  intro h
  have := congrArg Fin.val h
  simp [auxIdx, lastIdx] at this
  omega

lemma auxIdx_injective {k : ℕ} : Function.Injective (@auxIdx k) := by
  intro j₁ j₂ h
  have := congrArg Fin.val h
  simp [auxIdx] at this
  exact Fin.ext this

/-- Rational marginals for action `0`: `(1/2, 1/8, 1/8, 1/8, 1/8)`. -/
def p0Q : Fin 5 → ℚ
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => 1 / 8
  | ⟨2, _⟩ => 1 / 8
  | ⟨3, _⟩ => 1 / 8
  | ⟨4, _⟩ => 1 / 8

/-- Rational marginals for auxiliary actions `j ∈ {1, ..., k}`: `(q, 1 - 4q, q, q, q)`. -/
def pAuxQ (k : ℕ) : Fin 5 → ℚ
  | ⟨0, _⟩ => qQ k
  | ⟨1, _⟩ => 1 - 4 * qQ k
  | ⟨2, _⟩ => qQ k
  | ⟨3, _⟩ => qQ k
  | ⟨4, _⟩ => qQ k

/-- Unnormalized receiver payoffs for action `0`:
`0 = pin`, `1 = normal+`, `2 = normal-`, `3 = anchor`, `4 = probe`. -/
def r0Q (k A K : ℕ) : Fin 5 → ℚ
  | ⟨0, _⟩ => -100 * (APos A : ℚ) + epsQ k
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -200 * (APos A : ℚ) - 1 + 2 * epsQ k
  | ⟨3, _⟩ => -100 * (APos A : ℚ) + epsQ k - BanchorQ k A K
  | ⟨4, _⟩ => -100 * (APos A : ℚ)

/-- Unnormalized sender payoffs for action `0`. -/
def s0Q (k A T : ℕ) : Fin 5 → ℚ
  | ⟨0, _⟩ => MQ k A
  | ⟨1, _⟩ => (T : ℚ) + 1 / 2
  | ⟨2, _⟩ => (200 * (APos A : ℚ) + 2 - 2 * epsQ k) * (APos A : ℚ) + (T : ℚ) - 1 / 2
  | ⟨3, _⟩ => 300 * (APos A : ℚ) ^ 2
  | ⟨4, _⟩ => epsQ k / (10000 * (APos A : ℚ))

/-- Unnormalized receiver payoffs for auxiliary action `j`:
`0 = -2`, `1 = -1`, `2 = 0`, `3 = 1`, `4 = 2`. -/
def rAuxQ (k A aj : ℕ) : Fin 5 → ℚ
  | ⟨0, _⟩ => -10000 * (kPos k : ℚ) * (APos A : ℚ)
  | ⟨1, _⟩ => -100 * (APos A : ℚ)
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => MQ k A / (aj : ℚ)

/-- Unnormalized receiver payoff for action `k + 1`. -/
def rLastQ (k A : ℕ) : ℚ := -100 * (APos A : ℚ) + epsQ k

lemma qQ_pos (k : ℕ) : 0 < qQ k := by
  unfold qQ
  have hk : (1 : ℚ) ≤ (kPos k : ℚ) := by exact_mod_cast one_le_kPos k
  positivity

lemma one_sub_four_qQ_ge_half (k : ℕ) : (1 / 2 : ℚ) ≤ 1 - 4 * qQ k := by
  unfold qQ
  have hk : (1 : ℚ) ≤ (kPos k : ℚ) := by exact_mod_cast one_le_kPos k
  have h1 : (4 : ℚ) / (8 * (kPos k : ℚ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2 : 4 * (1 / (8 * (kPos k : ℚ))) = 4 / (8 * (kPos k : ℚ)) := by ring
  linarith

lemma p0Q_pos (t : Fin 5) : 0 < p0Q t := by
  fin_cases t <;> norm_num [p0Q]

lemma p0Q_sum : ∑ t : Fin 5, p0Q t = 1 := by
  rw [Fin.sum_univ_five]
  norm_num [p0Q]

lemma pAuxQ_pos (k : ℕ) (t : Fin 5) : 0 < pAuxQ k t := by
  fin_cases t <;> dsimp only [pAuxQ]
  · exact qQ_pos k
  · linarith [one_sub_four_qQ_ge_half k]
  · exact qQ_pos k
  · exact qQ_pos k
  · exact qQ_pos k

lemma pAuxQ_sum (k : ℕ) : ∑ t : Fin 5, pAuxQ k t = 1 := by
  rw [Fin.sum_univ_five]
  dsimp only [pAuxQ]
  ring

/-- The unnormalized independent-actions Bayesian persuasion instance `I(a; T, K)`. -/
def unnormInstance {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) : PersuasionInstance where
  numActions := k + 2
  numActions_pos := by omega
  numTypes := numTypesVec k
  numTypes_pos := fun i => by unfold numTypesVec; split_ifs <;> omega
  marginal := fun i t =>
    if h0 : i.val = 0 then
      p0Q (Fin.cast (by unfold numTypesVec; simp [h0]) t)
    else if hk : i.val ≤ k then
      pAuxQ k (Fin.cast (by unfold numTypesVec; simp [hk]) t)
    else 1
  marginal_pos := fun i t => by
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; exact p0Q_pos _
    · by_cases hk : i.val ≤ k
      · simp only [h0, hk, ↓reduceDIte]; exact pAuxQ_pos k _
      · simp only [h0, hk, ↓reduceDIte]; norm_num
  marginal_sum := fun i => by
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      have hnt : numTypesVec k i = 5 := by unfold numTypesVec; simp [h0]
      let e : Fin (numTypesVec k i) ≃ Fin 5 := finCongr hnt
      have hsum : ∑ t : Fin (numTypesVec k i), p0Q (Fin.cast hnt t) = ∑ t : Fin 5, p0Q t :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [hsum, p0Q_sum]
    · by_cases hk : i.val ≤ k
      · simp only [h0, hk, ↓reduceDIte]
        have hnt : numTypesVec k i = 5 := by unfold numTypesVec; simp [hk]
        let e : Fin (numTypesVec k i) ≃ Fin 5 := finCongr hnt
        have hsum : ∑ t : Fin (numTypesVec k i), pAuxQ k (Fin.cast hnt t) =
            ∑ t : Fin 5, pAuxQ k t := Fintype.sum_equiv e _ _ (fun _ => rfl)
        rw [hsum, pAuxQ_sum]
      · simp only [h0, hk, ↓reduceDIte]
        have hnt : numTypesVec k i = 1 := by unfold numTypesVec; simp [hk]
        simp [hnt]
  receiverPayoff := fun i t =>
    if h0 : i.val = 0 then
      r0Q k (totalWeight a) K (Fin.cast (by unfold numTypesVec; simp [h0]) t)
    else if hk : i.val ≤ k then
      rAuxQ k (totalWeight a) (a ⟨i.val - 1, by omega⟩)
        (Fin.cast (by unfold numTypesVec; simp [hk]) t)
    else rLastQ k (totalWeight a)
  senderPayoff := fun i t =>
    if h0 : i.val = 0 then
      s0Q k (totalWeight a) T (Fin.cast (by unfold numTypesVec; simp [h0]) t)
    else 0

/-- The `[0, 1]`-normalized polynomial-size reduction instance `reduceInstance a T K`. -/
def reduceInstance {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) : PersuasionInstance :=
  (unnormInstance a T K).affineNormalize
    (shiftQ k (totalWeight a)) (DrQ k (totalWeight a)) (DsQ k (totalWeight a))

/-- Non-dependent equivalence `Profile (unnormInstance a T K) ≃ Fin 5 × (Fin k → Fin 5)`. -/
def profileEquiv {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) :
    Profile (unnormInstance a T K) ≃ Fin 5 × (Fin k → Fin 5) where
  toFun θ :=
    (Fin.cast (by change numTypesVec k 0 = 5; unfold numTypesVec; simp) (θ 0),
     fun j => Fin.cast (by
       change numTypesVec k (auxIdx j) = 5
       unfold numTypesVec auxIdx
       simp only [ite_eq_left_iff, not_le]
       omega) (θ (auxIdx j)))
  invFun := fun (t0, v) i =>
    if h0 : i.val = 0 then
      Fin.cast (by change 5 = numTypesVec k i; unfold numTypesVec; simp [h0]) t0
    else if hk : i.val ≤ k then
      Fin.cast (by change 5 = numTypesVec k i; unfold numTypesVec; simp [hk]) (v ⟨i.val - 1, by omega⟩)
    else
      ⟨0, by change 0 < numTypesVec k i; unfold numTypesVec; simp [hk]⟩
  left_inv θ := by
    funext i
    dsimp only
    by_cases h0 : i.val = 0
    · have hi : i = 0 := Fin.ext h0
      subst hi
      simp
    · by_cases hk : i.val ≤ k
      · simp only [h0, hk, ↓reduceDIte]
        have hi : auxIdx ⟨i.val - 1, by omega⟩ = i := Fin.ext (by simp [auxIdx]; omega)
        apply Fin.ext
        simp only [Fin.val_cast]
        exact congrArg (fun x => (θ x).val) hi
      · simp only [h0, hk, ↓reduceDIte]
        have hnt : (unnormInstance a T K).numTypes i = 1 := by
          change numTypesVec k i = 1; unfold numTypesVec; simp [hk]
        apply Fin.ext
        have hlt := (θ i).isLt
        omega
  right_inv := by
    rintro ⟨t0, v⟩
    apply Prod.ext
    · apply Fin.ext; simp
    · funext j
      have h0 : (auxIdx j).val ≠ 0 := by simp [auxIdx]
      have hk : (auxIdx j).val ≤ k := Nat.succ_le_of_lt j.isLt
      dsimp only
      simp only [h0, hk, ↓reduceDIte]
      apply Fin.ext
      have hj : (⟨(auxIdx j).val - 1, by omega⟩ : Fin k) = j := Fin.ext (by simp [auxIdx])
      simp [hj]

/-- The distinguished probe profile `θ* = (probe, -1, ..., -1, 0)`. -/
def thetaStar {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) : Profile (reduceInstance a T K) :=
  (profileEquiv a T K).symm (4, fun _ => 1)

lemma unnormInstance_marginal_0 {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) (t0 : Fin 5) (v : Fin k → Fin 5) :
    (unnormInstance a T K).marginal 0 ((profileEquiv a T K).symm (t0, v) 0) = p0Q t0 := by
  have h := congrArg Prod.fst ((profileEquiv a T K).apply_symm_apply (t0, v))
  dsimp only [unnormInstance]
  simp only [Fin.val_zero, ↓reduceDIte]
  exact congrArg p0Q h

lemma unnormInstance_marginal_aux {k : ℕ} (a : Fin k → ℕ) (T K : ℕ)
    (t0 : Fin 5) (v : Fin k → Fin 5) (j : Fin k) :
    (unnormInstance a T K).marginal (auxIdx j) ((profileEquiv a T K).symm (t0, v) (auxIdx j)) =
      pAuxQ k (v j) := by
  have h0 : (auxIdx j).val ≠ 0 := by simp [auxIdx]
  have hk : (auxIdx j).val ≤ k := Nat.succ_le_of_lt j.isLt
  have h := congrFun (congrArg Prod.snd ((profileEquiv a T K).apply_symm_apply (t0, v))) j
  dsimp only [unnormInstance]
  simp only [h0, hk, ↓reduceDIte]
  exact congrArg (pAuxQ k) h

lemma unnormInstance_marginal_last {k : ℕ} (a : Fin k → ℕ) (T K : ℕ)
    (t0 : Fin 5) (v : Fin k → Fin 5) :
    (unnormInstance a T K).marginal (lastIdx k) ((profileEquiv a T K).symm (t0, v) (lastIdx k)) = 1 := by
  have h0 : (lastIdx k).val ≠ 0 := by simp [lastIdx]
  have hk : ¬ ((lastIdx k).val ≤ k) := by simp [lastIdx]
  dsimp only [unnormInstance]
  simp only [h0, hk, ↓reduceDIte]

lemma unnormInstance_r0 {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) (t0 : Fin 5) (v : Fin k → Fin 5) :
    (unnormInstance a T K).receiverPayoff 0 ((profileEquiv a T K).symm (t0, v) 0) =
      r0Q k (totalWeight a) K t0 := by
  have h := congrArg Prod.fst ((profileEquiv a T K).apply_symm_apply (t0, v))
  dsimp only [unnormInstance]
  simp only [Fin.val_zero, ↓reduceDIte]
  exact congrArg (r0Q k (totalWeight a) K) h

lemma unnormInstance_s0 {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) (t0 : Fin 5) (v : Fin k → Fin 5) :
    (unnormInstance a T K).senderPayoff 0 ((profileEquiv a T K).symm (t0, v) 0) =
      s0Q k (totalWeight a) T t0 := by
  have h := congrArg Prod.fst ((profileEquiv a T K).apply_symm_apply (t0, v))
  dsimp only [unnormInstance]
  simp only [Fin.val_zero, ↓reduceDIte]
  exact congrArg (s0Q k (totalWeight a) T) h

lemma unnormInstance_rAux {k : ℕ} (a : Fin k → ℕ) (T K : ℕ)
    (t0 : Fin 5) (v : Fin k → Fin 5) (j : Fin k) :
    (unnormInstance a T K).receiverPayoff (auxIdx j) ((profileEquiv a T K).symm (t0, v) (auxIdx j)) =
      rAuxQ k (totalWeight a) (a j) (v j) := by
  have h0 : (auxIdx j).val ≠ 0 := by simp [auxIdx]
  have hk : (auxIdx j).val ≤ k := Nat.succ_le_of_lt j.isLt
  have h := congrFun (congrArg Prod.snd ((profileEquiv a T K).apply_symm_apply (t0, v))) j
  have hj : (⟨(auxIdx j).val - 1, by omega⟩ : Fin k) = j := Fin.ext (by simp [auxIdx])
  dsimp only [unnormInstance]
  simp only [h0, hk, ↓reduceDIte]
  rw [hj]
  exact congrArg (rAuxQ k (totalWeight a) (a j)) h

lemma unnormInstance_rLast {k : ℕ} (a : Fin k → ℕ) (T K : ℕ)
    (t0 : Fin 5) (v : Fin k → Fin 5) :
    (unnormInstance a T K).receiverPayoff (lastIdx k)
      ((profileEquiv a T K).symm (t0, v) (lastIdx k)) = rLastQ k (totalWeight a) := by
  have h0 : (lastIdx k).val ≠ 0 := by simp [lastIdx]
  have hk : ¬ ((lastIdx k).val ≤ k) := by simp [lastIdx]
  dsimp only [unnormInstance]
  simp only [h0, hk, ↓reduceDIte]

/-- Factorized prior probability formula under `profileEquiv`. -/
lemma unnormInstance_priorProbQ {k : ℕ} (a : Fin k → ℕ) (T K : ℕ)
    (t0 : Fin 5) (v : Fin k → Fin 5) :
    (unnormInstance a T K).priorProbQ ((profileEquiv a T K).symm (t0, v)) =
      p0Q t0 * ∏ j : Fin k, pAuxQ k (v j) := by
  unfold PersuasionInstance.priorProbQ
  change ∏ i : Fin (k + 2),
      (unnormInstance a T K).marginal i ((profileEquiv a T K).symm (t0, v) i) = _
  rw [Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) (unnormInstance_marginal_0 a T K t0 v) ?_
  rw [Fin.prod_univ_castSucc]
  have hlast : (unnormInstance a T K).marginal (Fin.last k).succ
      ((profileEquiv a T K).symm (t0, v) (Fin.last k).succ) = 1 := by
    have heq : (Fin.last k).succ = lastIdx k := Fin.ext (by simp [lastIdx])
    rw [heq]
    exact unnormInstance_marginal_last a T K t0 v
  rw [hlast, mul_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  have heq : j.castSucc.succ = auxIdx j := Fin.ext (by simp [auxIdx])
  rw [heq]
  exact unnormInstance_marginal_aux a T K t0 v j

lemma unnormInstance_priorProb {k : ℕ} (a : Fin k → ℕ) (T K : ℕ)
    (t0 : Fin 5) (v : Fin k → Fin 5) :
    (unnormInstance a T K).priorProb ((profileEquiv a T K).symm (t0, v)) =
      (p0Q t0 : ℝ) * ∏ j : Fin k, (pAuxQ k (v j) : ℝ) := by
  unfold PersuasionInstance.priorProb
  rw [unnormInstance_priorProbQ]
  push_cast
  rfl

/-- Parameter bounds valid for all `k ≥ 1`, `A ≥ 1`, `1 ≤ K ≤ 2^k`. -/
lemma PunitQ_pos (k : ℕ) : 0 < PunitQ k := pow_pos (qQ_pos k) k

lemma PunitQ_le_one_eighth {k : ℕ} (hk : 1 ≤ k) : PunitQ k ≤ 1 / 8 := by
  unfold PunitQ qQ
  rw [kPos_eq hk]
  have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hq_le : (1 : ℚ) / (8 * (k : ℚ)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hq_nn : (0 : ℚ) ≤ 1 / (8 * (k : ℚ)) := by positivity
  calc (1 / (8 * (k : ℚ))) ^ k
      ≤ (1 / 8 : ℚ) ^ k := pow_le_pow_left₀ hq_nn hq_le k
    _ ≤ (1 / 8 : ℚ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ = 1 / 8 := pow_one _

lemma epsQ_pos (k : ℕ) : 0 < epsQ k := by
  unfold epsQ
  exact div_pos (PunitQ_pos k) (by norm_num)

lemma epsQ_le {k : ℕ} (hk : 1 ≤ k) : epsQ k ≤ 1 / 8000 := by
  unfold epsQ
  linarith [PunitQ_le_one_eighth hk]

lemma epsQ_le_real {k : ℕ} (hk : 1 ≤ k) : (epsQ k : ℝ) ≤ 1 / 8000 := by
  have h : ((epsQ k : ℚ) : ℝ) ≤ ((1 / 8000 : ℚ) : ℝ) := by exact_mod_cast epsQ_le hk
  norm_num at h
  exact h

lemma Pnon2_ge_seven_eighths {k : ℕ} (hk : 1 ≤ k) : (7 / 8 : ℝ) ≤ (Pnon2Q k : ℝ) := by
  unfold Pnon2Q qQ
  rw [kPos_eq hk]
  push_cast
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx : (-2 : ℝ) ≤ -(1 / (8 * (k : ℝ))) := by
    have : (1 : ℝ) / (8 * (k : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hbern := one_add_mul_le_pow hx k
  have h1 : (1 : ℝ) + (k : ℝ) * -(1 / (8 * (k : ℝ))) = 7 / 8 := by
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    field_simp [hk_ne]
    ring
  have h2 : (1 : ℝ) + -(1 / (8 * (k : ℝ))) = 1 - 1 / (8 * (k : ℝ)) := by ring
  rw [h1, h2] at hbern
  exact hbern

lemma one_sub_q_pow_pred_ge {k : ℕ} (hk : 1 ≤ k) :
    (7 / 8 : ℝ) ≤ (1 - (qQ k : ℝ)) ^ (k - 1) := by
  have hbase_nn : (0 : ℝ) ≤ 1 - (qQ k : ℝ) := by
    have hqR : (0 : ℝ) < (qQ k : ℝ) := by exact_mod_cast qQ_pos k
    have h4Q : ((1 / 2 : ℚ) : ℝ) ≤ ((1 - 4 * qQ k : ℚ) : ℝ) := by
      exact_mod_cast one_sub_four_qQ_ge_half k
    push_cast at h4Q
    linarith
  have hbase_le : 1 - (qQ k : ℝ) ≤ 1 := by
    have hqR : (0 : ℝ) < (qQ k : ℝ) := by exact_mod_cast qQ_pos k
    linarith
  have hpow : (Pnon2Q k : ℝ) ≤ (1 - (qQ k : ℝ)) ^ (k - 1) := by
    unfold Pnon2Q
    push_cast
    exact pow_le_pow_of_le_one hbase_nn hbase_le (Nat.sub_le k 1)
  linarith [Pnon2_ge_seven_eighths hk]

lemma priorProb_thetaStar_ge {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℕ) (T K : ℕ) :
    (1 / 16 : ℝ) ≤ (reduceInstance a T K).priorProb (thetaStar a T K) := by
  change (1 / 16 : ℝ) ≤ (unnormInstance a T K).priorProb ((profileEquiv a T K).symm (4, fun _ => 1))
  rw [unnormInstance_priorProb]
  have hp0 : (p0Q 4 : ℝ) = 1 / 8 := by norm_num [p0Q]
  have hp1 : (pAuxQ k 1 : ℝ) = 1 - 1 / (2 * (k : ℝ)) := by
    unfold pAuxQ qQ
    rw [kPos_eq hk]
    push_cast
    have hk_ne : (k : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    field_simp [hk_ne]
    ring
  rw [hp0, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hp1]
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx : (-2 : ℝ) ≤ -(1 / (2 * (k : ℝ))) := by
    have : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hbern := one_add_mul_le_pow hx k
  have h1 : (1 : ℝ) + (k : ℝ) * -(1 / (2 * (k : ℝ))) = 1 / 2 := by
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    field_simp [hk_ne]
    ring
  have h2 : (1 : ℝ) + -(1 / (2 * (k : ℝ))) = 1 - 1 / (2 * (k : ℝ)) := by ring
  rw [h1, h2] at hbern
  linarith

lemma BanchorQ_pos {k A K : ℕ} (hk : 1 ≤ k) (hK1 : 1 ≤ K) :
    0 < BanchorQ k A K := by
  unfold BanchorQ
  have hA : (1 : ℚ) ≤ (APos A : ℚ) := by exact_mod_cast one_le_APos A
  have hkQ : (1 : ℚ) ≤ (kPos k : ℚ) := by exact_mod_cast one_le_kPos k
  have hK : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK1
  have heps : epsQ k ≤ 1 / 8000 := epsQ_le hk
  have h1 : (0 : ℚ) < 100 * (APos A : ℚ) + 1 - epsQ k := by linarith
  have h2 : (0 : ℚ) < (K : ℚ) - 1 / 2 := by linarith
  have h3 : (0 : ℚ) < (8 * (kPos k : ℚ) - 1) ^ k := pow_pos (by linarith) k
  positivity

lemma BanchorQ_lt {k A K : ℕ} (hk : 1 ≤ k) (hA : 1 ≤ A) (hK2 : K ≤ 2 ^ k) :
    BanchorQ k A K < 30 * (A : ℚ) := by
  unfold BanchorQ
  rw [kPos_eq hk, APos_eq hA]
  have hAQ : (1 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA
  have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hK : (K : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast hK2
  have heps : 0 < epsQ k := epsQ_pos k
  have hnum1 : 100 * (A : ℚ) + 1 - epsQ k < 101 * (A : ℚ) := by linarith
  have hnum2 : (K : ℚ) - 1 / 2 < (2 : ℚ) ^ k := by linarith
  have hden : (7 : ℚ) ^ k ≤ (8 * (k : ℚ) - 1) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by linarith) k
  have hden_pos : (0 : ℚ) < (8 * (k : ℚ) - 1) ^ k := pow_pos (by linarith) k
  have hfrac : ((K : ℚ) - 1 / 2) / (8 * (k : ℚ) - 1) ^ k < (2 / 7 : ℚ) := by
    have h7 : (0 : ℚ) < (7 : ℚ) ^ k := by positivity
    have hpow27 : ((2 : ℚ) / 7) ^ k ≤ 2 / 7 := by
      calc ((2 : ℚ) / 7) ^ k ≤ ((2 : ℚ) / 7) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 2 / 7 := pow_one _
    have h1 : ((K : ℚ) - 1 / 2) / (8 * (k : ℚ) - 1) ^ k < (2 : ℚ) ^ k / (7 : ℚ) ^ k := by
      rw [div_lt_div_iff₀ hden_pos h7]
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
      calc ((K : ℚ) - 1 / 2) * (7 : ℚ) ^ k
          < (2 : ℚ) ^ k * (7 : ℚ) ^ k := mul_lt_mul_of_pos_right hnum2 h7
        _ ≤ (2 : ℚ) ^ k * (8 * (k : ℚ) - 1) ^ k := mul_le_mul_of_nonneg_left hden (le_of_lt h2pos)
    rw [← div_pow] at h1
    linarith
  have h1pos : 0 < 100 * (A : ℚ) + 1 - epsQ k := by linarith [epsQ_le hk]
  calc (100 * (A : ℚ) + 1 - epsQ k) * ((K : ℚ) - 1 / 2) / (8 * (k : ℚ) - 1) ^ k
      = (100 * (A : ℚ) + 1 - epsQ k) * (((K : ℚ) - 1 / 2) / (8 * (k : ℚ) - 1) ^ k) := by ring
    _ < (100 * (A : ℚ) + 1 - epsQ k) * (2 / 7) := mul_lt_mul_of_pos_left hfrac h1pos
    _ < (101 * (A : ℚ)) * (2 / 7) := by nlinarith
    _ < 30 * (A : ℚ) := by linarith

lemma BanchorQ_mul_Pnon2Q {k A K : ℕ} :
    Pnon2Q k * BanchorQ k A K =
      (100 * (APos A : ℚ) + 1 - epsQ k) * PunitQ k * ((K : ℚ) - 1 / 2) := by
  unfold Pnon2Q BanchorQ PunitQ qQ
  have hkQ : (1 : ℚ) ≤ (kPos k : ℚ) := by exact_mod_cast one_le_kPos k
  have h8k : (8 * (kPos k : ℚ)) ≠ 0 := by linarith
  have h8k1 : (8 * (kPos k : ℚ) - 1) ≠ 0 := by linarith
  have hsub : 1 - 1 / (8 * (kPos k : ℚ)) = (8 * (kPos k : ℚ) - 1) / (8 * (kPos k : ℚ)) := by
    field_simp [h8k]
  rw [hsub, div_pow, div_pow, one_pow]
  have hp1 : (8 * (kPos k : ℚ) - 1) ^ k ≠ 0 := pow_ne_zero k h8k1
  have hp2 : (8 * (kPos k : ℚ)) ^ k ≠ 0 := pow_ne_zero k h8k
  field_simp [hp1, hp2]

lemma DsQ_pos (k A : ℕ) : 0 < DsQ k A := by
  unfold DsQ MQ
  have hk : (1 : ℚ) ≤ (kPos k : ℚ) := by exact_mod_cast one_le_kPos k
  have hA : (1 : ℚ) ≤ (APos A : ℚ) := by exact_mod_cast one_le_APos A
  positivity

lemma DrQ_pos (k A : ℕ) : 0 < DrQ k A := by
  unfold DrQ shiftQ
  have hDs := DsQ_pos k A
  have hk : (1 : ℚ) ≤ (kPos k : ℚ) := by exact_mod_cast one_le_kPos k
  have hA : (1 : ℚ) ≤ (APos A : ℚ) := by exact_mod_cast one_le_APos A
  unfold DsQ at hDs
  positivity

lemma unnormInstance_s0_pos {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    (T K : ℕ) (t : Fin ((unnormInstance a T K).numTypes 0)) :
    0 < (unnormInstance a T K).senderPayoff 0 t := by
  have hA : 1 ≤ totalWeight a := totalWeight_pos hk ha
  have hAQ : (1 : ℚ) ≤ (totalWeight a : ℚ) := by exact_mod_cast hA
  have heps_pos : 0 < epsQ k := epsQ_pos k
  have heps_le : epsQ k ≤ 1 / 8000 := epsQ_le hk
  have hT_nn : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
  have hM : 0 < MQ k (totalWeight a) := DsQ_pos k (totalWeight a)
  have h5 : ∀ t' : Fin 5, 0 < s0Q k (totalWeight a) T t' := by
    intro t'
    fin_cases t' <;> dsimp only [s0Q]
    · exact hM
    · linarith
    · rw [APos_eq hA]; nlinarith
    · rw [APos_eq hA]; nlinarith
    · rw [APos_eq hA]; positivity
  dsimp only [unnormInstance]
  simp only [Fin.val_zero, ↓reduceDIte]
  exact h5 _

/-- Exact `[0, 1]`-normalization of `reduceInstance a T K`. -/
lemma reduceInstance_isNormalized {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k) :
    (reduceInstance a T K).IsNormalized := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hAQ : (1 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA
  have hTQ : (T : ℚ) ≤ (A : ℚ) := by exact_mod_cast hT
  have hT_nn : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
  have heps_pos : 0 < epsQ k := epsQ_pos k
  have heps_le : epsQ k ≤ 1 / 8000 := epsQ_le hk
  have hB_pos : 0 < BanchorQ k A K := BanchorQ_pos hk hK1
  have hB_lt : BanchorQ k A K < 30 * (A : ℚ) := BanchorQ_lt hk hA hK2
  have hDr_pos : 0 < DrQ k A := DrQ_pos k A
  have hDs_pos : 0 < DsQ k A := DsQ_pos k A
  have hM_eq : MQ k A = (10 ^ 9 : ℚ) * (k : ℚ) ^ 2 * (A : ℚ) ^ 4 := by
    unfold MQ; rw [kPos_eq hk, APos_eq hA]
  have hshift_eq : shiftQ k A = 10000 * (k : ℚ) * (A : ℚ) := by
    unfold shiftQ; rw [kPos_eq hk, APos_eq hA]
  have hM_ge : (10 ^ 9 : ℚ) * (A : ℚ) ^ 2 ≤ MQ k A := by
    rw [hM_eq]
    have h1 : (1 : ℚ) ≤ (k : ℚ) ^ 2 := by nlinarith
    have hA2 : (1 : ℚ) ≤ (A : ℚ) ^ 2 := by nlinarith
    have h2 : (A : ℚ) ^ 2 ≤ (A : ℚ) ^ 4 := by
      have : (A : ℚ) ^ 4 = (A : ℚ) ^ 2 * (A : ℚ) ^ 2 := by ring
      nlinarith
    nlinarith
  have hshift_ge : 10000 * (A : ℚ) ≤ shiftQ k A := by
    rw [hshift_eq]; nlinarith
  have hM_ge_A : 1000 * (A : ℚ) ≤ MQ k A := by nlinarith
  have hr0_bd : ∀ t' : Fin 5, -shiftQ k A ≤ r0Q k A K t' ∧ r0Q k A K t' ≤ MQ k A := by
    intro t'
    fin_cases t' <;> dsimp only [r0Q] <;> (try rw [APos_eq hA]) <;> constructor <;> linarith
  have hrAux_bd : ∀ (j : Fin k) (t' : Fin 5),
      -shiftQ k A ≤ rAuxQ k A (a j) t' ∧ rAuxQ k A (a j) t' ≤ MQ k A := by
    intro j t'
    have haj : (1 : ℚ) ≤ (a j : ℚ) := by exact_mod_cast ha j
    fin_cases t' <;> dsimp only [rAuxQ]
    · rw [kPos_eq hk, APos_eq hA, hshift_eq]; constructor <;> linarith
    · rw [APos_eq hA]; constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith
    · constructor
      · have : 0 ≤ MQ k A / (a j : ℚ) := div_nonneg (by linarith) (by linarith)
        linarith
      · exact div_le_self (by linarith) haj
  have hs0_bd : ∀ t' : Fin 5, 0 ≤ s0Q k A T t' ∧ s0Q k A T t' ≤ MQ k A := by
    intro t'
    fin_cases t' <;> dsimp only [s0Q]
    · exact ⟨by linarith, le_rfl⟩
    · constructor <;> linarith
    · rw [APos_eq hA]; constructor <;> nlinarith
    · rw [APos_eq hA]; constructor <;> nlinarith
    · rw [APos_eq hA]
      constructor
      · positivity
      · have hle : epsQ k / (10000 * (A : ℚ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
  constructor
  · intro i t
    change 0 ≤ ((unnormInstance a T K).receiverPayoff i t + shiftQ k A) / DrQ k A ∧
      ((unnormInstance a T K).receiverPayoff i t + shiftQ k A) / DrQ k A ≤ 1
    rw [div_nonneg_iff, div_le_one hDr_pos]
    suffices h : -shiftQ k A ≤ (unnormInstance a T K).receiverPayoff i t ∧
        (unnormInstance a T K).receiverPayoff i t ≤ MQ k A by
      refine ⟨Or.inl ⟨by linarith [h.1], le_of_lt hDr_pos⟩, ?_⟩
      unfold DrQ
      linarith [h.2]
    dsimp only [unnormInstance]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; exact hr0_bd _
    · by_cases hk_le : i.val ≤ k
      · simp only [h0, hk_le, ↓reduceDIte]; exact hrAux_bd ⟨i.val - 1, by omega⟩ _
      · simp only [h0, hk_le, ↓reduceDIte]; unfold rLastQ; rw [APos_eq hA]; constructor <;> linarith
  · intro i t
    change 0 ≤ (unnormInstance a T K).senderPayoff i t / DsQ k A ∧
      (unnormInstance a T K).senderPayoff i t / DsQ k A ≤ 1
    rw [div_nonneg_iff, div_le_one hDs_pos]
    suffices h : 0 ≤ (unnormInstance a T K).senderPayoff i t ∧
        (unnormInstance a T K).senderPayoff i t ≤ MQ k A by
      exact ⟨Or.inl ⟨h.1, le_of_lt hDs_pos⟩, h.2⟩
    dsimp only [unnormInstance]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; exact hs0_bd _
    · simp only [h0, ↓reduceDIte]; exact ⟨le_rfl, by linarith⟩

/-! ### Polynomial Bit-Size Bound for `reduceInstance a T K` -/

lemma natBitLen_mono {m n : ℕ} (h : m ≤ n) : natBitLen m ≤ natBitLen n := by
  unfold natBitLen
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_mono_right h) 1

lemma lt_two_pow_natBitLen (n : ℕ) : n < 2 ^ natBitLen n := by
  unfold natBitLen
  exact Nat.lt_log2_self

lemma natBitLen_le_of_lt_pow {n b : ℕ} (h : n < 2 ^ b) : natBitLen n ≤ b + 1 := by
  unfold natBitLen
  by_cases hn : n = 0
  · subst hn; simp
  · have hle : Nat.log2 n < b := by
      rw [Nat.log2_eq_log_two]
      exact (Nat.log_lt_iff_lt_pow (by norm_num) hn).mpr h
    omega

lemma natBitLen_mul (m n : ℕ) : natBitLen (m * n) ≤ natBitLen m + natBitLen n := by
  have h1 := lt_two_pow_natBitLen m
  have h2 := lt_two_pow_natBitLen n
  have hprod : m * n < 2 ^ (natBitLen m + natBitLen n) := by
    rw [pow_add]
    exact Nat.mul_lt_mul'' h1 h2
  have hlog : Nat.log2 (m * n) < natBitLen m + natBitLen n := by
    by_cases hmn : m * n = 0
    · rw [hmn]; simp [natBitLen]
    · rw [Nat.log2_eq_log_two]
      exact (Nat.log_lt_iff_lt_pow (by norm_num) hmn).mpr hprod
  unfold natBitLen at hlog ⊢
  omega

lemma natBitLen_pow (m n : ℕ) : natBitLen (m ^ n) ≤ n * natBitLen m + 1 := by
  induction n with
  | zero => simp [natBitLen]
  | succ n ih =>
    calc natBitLen (m ^ (n + 1))
        = natBitLen (m ^ n * m) := by rw [pow_succ]
      _ ≤ natBitLen (m ^ n) + natBitLen m := natBitLen_mul _ _
      _ ≤ (n * natBitLen m + 1) + natBitLen m := Nat.add_le_add_right ih _
      _ = (n + 1) * natBitLen m + 1 := by ring

lemma rat_den_le_of_mul_int {q : ℚ} {D : ℕ} (hD : 0 < D) (z : ℤ)
    (hz : q * (D : ℚ) = (z : ℚ)) : q.den ≤ D := by
  have h1 : (q.num : ℚ) / (q.den : ℚ) * (D : ℚ) = (z : ℚ) := by
    rwa [Rat.num_div_den]
  have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have h2 : (q.num : ℚ) * (D : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    have := congrArg (· * (q.den : ℚ)) h1
    field_simp [hden_ne] at this
    linarith
  have h3 : q.num * (D : ℤ) = z * (q.den : ℤ) := by exact_mod_cast h2
  have h4 : q.num.natAbs * D = z.natAbs * q.den := by
    have := congrArg Int.natAbs h3
    simpa [Int.natAbs_mul] using this
  have hdvd : q.den ∣ q.num.natAbs * D := ⟨z.natAbs, by linarith⟩
  have hdvdD : q.den ∣ D := q.reduced.symm.dvd_of_dvd_mul_left hdvd
  exact Nat.le_of_dvd hD hdvdD

lemma ratBitLen_of_unit_interval {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {D : ℕ} (hD : q.den ≤ D) :
    ratBitLen q ≤ 2 * natBitLen D + 1 := by
  unfold ratBitLen intBitLen
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  have hnum_le_den : q.num ≤ (q.den : ℤ) := by
    have hq : (q.num : ℚ) / (q.den : ℚ) ≤ 1 := by rwa [Rat.num_div_den]
    have hdp : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
    have hle : (q.num : ℚ) ≤ (q.den : ℚ) := (div_le_one hdp).mp hq
    exact_mod_cast hle
  have habs : q.num.natAbs ≤ q.den := by
    omega
  have h1 : natBitLen q.num.natAbs ≤ natBitLen D := natBitLen_mono (le_trans habs hD)
  have h2 : natBitLen q.den ≤ natBitLen D := natBitLen_mono hD
  omega

/-- Universal denominator bound for all rationals appearing in `reduceInstance a T K`. -/
def univDen (k A : ℕ) : ℕ :=
  2 * 10 ^ 7 * A * (8 * k) ^ (2 * k) * (10 ^ 9 * k ^ 2 * A ^ 4 + 10000 * k * A)

lemma univDen_pos {k A : ℕ} (hk : 1 ≤ k) (hA : 1 ≤ A) : 0 < univDen k A := by
  unfold univDen; positivity

lemma natBitLen_univDen {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j) :
    natBitLen (univDen k (totalWeight a)) ≤
      2 * k * natBitLen (8 * k) + 7 * natBitLen (totalWeight a) + 78 := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  let Mnat : ℕ := 10 ^ 9 * k ^ 2 * A ^ 4
  let DrNat : ℕ := Mnat + 10000 * k * A
  have hDr_le : DrNat ≤ 2 * Mnat := by
    dsimp only [DrNat, Mnat]
    have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by omega) k
    have hA4 : A ≤ A ^ 4 := Nat.le_self_pow (by omega) A
    have h3 : 10000 * k * A ≤ 10 ^ 9 * k ^ 2 * A ^ 4 := by
      calc 10000 * k * A
          ≤ 10 ^ 9 * k * A := by nlinarith
        _ ≤ 10 ^ 9 * k ^ 2 * A := by nlinarith
        _ ≤ 10 ^ 9 * k ^ 2 * A ^ 4 := by nlinarith
    omega
  have hD_le : univDen k A ≤ (4 * 10 ^ 16) * k ^ 2 * A ^ 5 * (8 * k) ^ (2 * k) := by
    calc univDen k A = 2 * 10 ^ 7 * A * (8 * k) ^ (2 * k) * DrNat := rfl
      _ ≤ 2 * 10 ^ 7 * A * (8 * k) ^ (2 * k) * (2 * Mnat) :=
          Nat.mul_le_mul_left _ hDr_le
      _ = (4 * 10 ^ 16) * k ^ 2 * A ^ 5 * (8 * k) ^ (2 * k) := by
          dsimp only [Mnat]; ring
  have h1 := natBitLen_mono hD_le
  have h2 := natBitLen_mul ((4 * 10 ^ 16) * k ^ 2 * A ^ 5) ((8 * k) ^ (2 * k))
  have h3 := natBitLen_mul ((4 * 10 ^ 16) * k ^ 2) (A ^ 5)
  have h4 := natBitLen_mul (4 * 10 ^ 16) (k ^ 2)
  have hpow1 := natBitLen_pow (8 * k) (2 * k)
  have hpow2 := natBitLen_pow A 5
  have hpow3 := natBitLen_pow k 2
  have hconst : natBitLen (4 * 10 ^ 16) ≤ 57 :=
    natBitLen_le_of_lt_pow (by norm_num : 4 * 10 ^ 16 < 2 ^ 56)
  have hk_le_A : natBitLen k ≤ natBitLen A := natBitLen_mono (totalWeight_ge_k ha)
  omega

lemma ratBitLen_marginal_le {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 1 ≤ a j) (T K : ℕ)
    (i : Fin (reduceInstance a T K).numActions) (t : Fin ((reduceInstance a T K).numTypes i)) :
    ratBitLen ((reduceInstance a T K).marginal i t) ≤ 2 * natBitLen (univDen k (totalWeight a)) + 1 := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hpos : 0 ≤ (reduceInstance a T K).marginal i t := le_of_lt ((reduceInstance a T K).marginal_pos i t)
  have hle1 : (reduceInstance a T K).marginal i t ≤ 1 := by
    have h1 := Finset.single_le_sum (f := (reduceInstance a T K).marginal i)
      (fun t' _ => le_of_lt ((reduceInstance a T K).marginal_pos i t')) (Finset.mem_univ t)
    linarith [(reduceInstance a T K).marginal_sum i]
  have hDrNat_pos : 0 < 10 ^ 9 * k ^ 2 * A ^ 4 + 10000 * k * A := by positivity
  have h8k_le : 8 * k ≤ univDen k A := by
    unfold univDen
    have hpow : 8 * k ≤ (8 * k) ^ (2 * k) := Nat.le_self_pow (by omega) (8 * k)
    have h1 : 1 ≤ 2 * 10 ^ 7 * A := by nlinarith
    calc 8 * k ≤ (8 * k) ^ (2 * k) := hpow
      _ ≤ (2 * 10 ^ 7 * A) * (8 * k) ^ (2 * k) := Nat.le_mul_of_pos_left _ h1
      _ ≤ (2 * 10 ^ 7 * A) * (8 * k) ^ (2 * k) * (10 ^ 9 * k ^ 2 * A ^ 4 + 10000 * k * A) :=
          Nat.le_mul_of_pos_right _ hDrNat_pos
  have hm_int : ∃ z : ℤ, (reduceInstance a T K).marginal i t * ((8 * k : ℕ) : ℚ) = (z : ℚ) := by
    change ∃ z : ℤ, (unnormInstance a T K).marginal i t * ((8 * k : ℕ) : ℚ) = (z : ℚ)
    have hp0_int : ∀ t' : Fin 5, ∃ z : ℤ, p0Q t' * ((8 * k : ℕ) : ℚ) = (z : ℚ) := by
      intro t'
      fin_cases t' <;> dsimp only [p0Q]
      · exact ⟨4 * (k : ℤ), by push_cast; ring⟩
      · exact ⟨(k : ℤ), by push_cast; ring⟩
      · exact ⟨(k : ℤ), by push_cast; ring⟩
      · exact ⟨(k : ℤ), by push_cast; ring⟩
      · exact ⟨(k : ℤ), by push_cast; ring⟩
    have hpAux_int : ∀ t' : Fin 5, ∃ z : ℤ, pAuxQ k t' * ((8 * k : ℕ) : ℚ) = (z : ℚ) := by
      intro t'
      have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      fin_cases t' <;> dsimp only [pAuxQ, qQ] <;> rw [kPos_eq hk]
      · exact ⟨1, by push_cast; field_simp [hk_ne]⟩
      · exact ⟨8 * (k : ℤ) - 4, by push_cast; field_simp [hk_ne]⟩
      · exact ⟨1, by push_cast; field_simp [hk_ne]⟩
      · exact ⟨1, by push_cast; field_simp [hk_ne]⟩
      · exact ⟨1, by push_cast; field_simp [hk_ne]⟩
    dsimp only [unnormInstance]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; exact hp0_int _
    · by_cases hk_le : i.val ≤ k
      · simp only [h0, hk_le, ↓reduceDIte]; exact hpAux_int _
      · simp only [h0, hk_le, ↓reduceDIte]; exact ⟨8 * (k : ℤ), by push_cast; ring⟩
  rcases hm_int with ⟨z, hz⟩
  exact ratBitLen_of_unit_interval hpos hle1
    (le_trans (rat_den_le_of_mul_int (by omega : 0 < 8 * k) z hz) h8k_le)

lemma ratBitLen_receiverPayoff_le {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 1 ≤ a j) {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    (i : Fin (reduceInstance a T K).numActions) (t : Fin ((reduceInstance a T K).numTypes i)) :
    ratBitLen ((reduceInstance a T K).receiverPayoff i t) ≤ 2 * natBitLen (univDen k (totalWeight a)) + 1 := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hnorm := reduceInstance_isNormalized hk ha hT hK1 hK2
  let Mnat : ℕ := 10 ^ 9 * k ^ 2 * A ^ 4
  let DrNat : ℕ := Mnat + 10000 * k * A
  have hDrNat_pos : 0 < DrNat := by positivity
  have hM_cast : MQ k A = (Mnat : ℚ) := by
    unfold MQ; rw [kPos_eq hk, APos_eq hA]; dsimp only [Mnat]; push_cast; rfl
  have hDr_cast : DrQ k A = (DrNat : ℚ) := by
    unfold DrQ shiftQ; rw [hM_cast, kPos_eq hk, APos_eq hA]; dsimp only [DrNat]; push_cast; rfl
  have hshift_cast : shiftQ k A = ((10000 * k * A : ℕ) : ℚ) := by
    unfold shiftQ; rw [kPos_eq hk, APos_eq hA]; push_cast; rfl
  have hDr_ne : (DrNat : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hDrNat_pos)
  have h8kpow_ne : ((8 * k) ^ k : ℚ) ≠ 0 := pow_ne_zero k (by exact_mod_cast (by omega : 8 * k ≠ 0))
  have h8km1_pos : 0 < 8 * k - 1 := by omega
  have h8km1_le : (8 * k - 1) ^ k ≤ (8 * k) ^ k := Nat.pow_le_pow_left (by omega) k
  have heps_eq : epsQ k = 1 / (1000 * ((8 * k : ℚ) ^ k)) := by
    unfold epsQ PunitQ qQ; rw [kPos_eq hk]; rw [div_pow, one_pow]; ring
  suffices h : ∃ (D : ℕ) (z : ℤ), 0 < D ∧ D ≤ univDen k A ∧
      ((unnormInstance a T K).receiverPayoff i t + shiftQ k A) / DrQ k A * (D : ℚ) = (z : ℚ) by
    rcases h with ⟨D, z, hDpos, hDle, hz⟩
    exact ratBitLen_of_unit_interval (hnorm.1 i t).1 (hnorm.1 i t).2
      (le_trans (rat_den_le_of_mul_int hDpos z hz) hDle)
  have hr0_den : ∀ t' : Fin 5, ∃ (D : ℕ) (z : ℤ), 0 < D ∧ D ≤ univDen k A ∧
      (r0Q k A K t' + shiftQ k A) / DrQ k A * (D : ℚ) = (z : ℚ) := by
    intro t'
    fin_cases t' <;> dsimp only [r0Q]
    · refine ⟨1000 * (8 * k) ^ k * DrNat,
          1000 * ((8 * k) ^ k : ℤ) * (10000 * (k : ℤ) * (A : ℤ) - 100 * (A : ℤ)) + 1,
          by positivity, ?_, ?_⟩
      · unfold univDen
        have hpow : (8 * k) ^ k ≤ (8 * k) ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : 1000 ≤ 2 * 10 ^ 7 * A := by nlinarith
        exact Nat.mul_le_mul_right DrNat (Nat.mul_le_mul h1 hpow)
      · rw [hDr_cast, hshift_cast, APos_eq hA, heps_eq]
        push_cast; field_simp [hDr_ne, h8kpow_ne]; ring
    · refine ⟨DrNat, 1 + 10000 * (k : ℤ) * (A : ℤ), hDrNat_pos, ?_, ?_⟩
      · unfold univDen
        exact Nat.le_mul_of_pos_left DrNat (Nat.mul_pos (by positivity) (by positivity))
      · rw [hDr_cast, hshift_cast]; push_cast; field_simp [hDr_ne]
    · refine ⟨1000 * (8 * k) ^ k * DrNat,
          1000 * ((8 * k) ^ k : ℤ) * (10000 * (k : ℤ) * (A : ℤ) - 200 * (A : ℤ) - 1) + 2,
          by positivity, ?_, ?_⟩
      · unfold univDen
        have hpow : (8 * k) ^ k ≤ (8 * k) ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : 1000 ≤ 2 * 10 ^ 7 * A := by nlinarith
        exact Nat.mul_le_mul_right DrNat (Nat.mul_le_mul h1 hpow)
      · rw [hDr_cast, hshift_cast, APos_eq hA, heps_eq]
        push_cast; field_simp [hDr_ne, h8kpow_ne]; ring
    · let D_anc : ℕ := 2000 * (8 * k) ^ k * (8 * k - 1) ^ k * DrNat
      refine ⟨D_anc,
          2000 * ((8 * k) ^ k : ℤ) * ((8 * k - 1) ^ k : ℤ) * (10000 * (k : ℤ) * (A : ℤ) - 100 * (A : ℤ))
          + 2 * ((8 * k - 1) ^ k : ℤ)
          - (1000 * ((8 * k) ^ k : ℤ) * (100 * (A : ℤ) + 1) - 1) * (2 * (K : ℤ) - 1),
          by positivity, ?_, ?_⟩
      · unfold univDen; dsimp only [D_anc]
        have hpow : (8 * k) ^ k * (8 * k - 1) ^ k ≤ (8 * k) ^ (2 * k) := by
          calc (8 * k) ^ k * (8 * k - 1) ^ k
              ≤ (8 * k) ^ k * (8 * k) ^ k := Nat.mul_le_mul_left _ h8km1_le
            _ = (8 * k) ^ (2 * k) := by rw [← pow_add, two_mul]
        have h1 : 2000 ≤ 2 * 10 ^ 7 * A := by nlinarith
        calc 2000 * (8 * k) ^ k * (8 * k - 1) ^ k * DrNat
            = 2000 * ((8 * k) ^ k * (8 * k - 1) ^ k) * DrNat := by ring
          _ ≤ (2 * 10 ^ 7 * A) * (8 * k) ^ (2 * k) * DrNat :=
              Nat.mul_le_mul_right DrNat (Nat.mul_le_mul h1 hpow)
      · dsimp only [D_anc, BanchorQ]
        rw [hDr_cast, hshift_cast, kPos_eq hk, APos_eq hA, heps_eq]
        have h8km1_cast : ((8 * k - 1 : ℕ) : ℚ) = 8 * (k : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        have hp_ne : (8 * (k : ℚ) - 1) ^ k ≠ 0 := by
          rw [← h8km1_cast]; exact_mod_cast (Nat.ne_of_gt (pow_pos h8km1_pos k))
        push_cast; rw [h8km1_cast]; field_simp [hDr_ne, h8kpow_ne, hp_ne]; ring
    · refine ⟨DrNat, 10000 * (k : ℤ) * (A : ℤ) - 100 * (A : ℤ), hDrNat_pos, ?_, ?_⟩
      · unfold univDen
        exact Nat.le_mul_of_pos_left DrNat (Nat.mul_pos (by positivity) (by positivity))
      · rw [hDr_cast, hshift_cast, APos_eq hA]; push_cast; field_simp [hDr_ne]; ring
  have hrAux_den : ∀ (j : Fin k) (t' : Fin 5), ∃ (D : ℕ) (z : ℤ), 0 < D ∧ D ≤ univDen k A ∧
      (rAuxQ k A (a j) t' + shiftQ k A) / DrQ k A * (D : ℚ) = (z : ℚ) := by
    intro j t'
    have haj_pos : 0 < a j := ha j
    have haj_le : a j ≤ A := a_le_totalWeight a j
    have haj_ne : (a j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt haj_pos)
    fin_cases t' <;> dsimp only [rAuxQ]
    · refine ⟨DrNat, 0, hDrNat_pos, ?_, ?_⟩
      · unfold univDen
        exact Nat.le_mul_of_pos_left DrNat (Nat.mul_pos (by positivity) (by positivity))
      · rw [hDr_cast, hshift_cast, kPos_eq hk, APos_eq hA]; push_cast; field_simp [hDr_ne]; ring
    · refine ⟨DrNat, 10000 * (k : ℤ) * (A : ℤ) - 100 * (A : ℤ), hDrNat_pos, ?_, ?_⟩
      · unfold univDen
        exact Nat.le_mul_of_pos_left DrNat (Nat.mul_pos (by positivity) (by positivity))
      · rw [hDr_cast, hshift_cast, APos_eq hA]; push_cast; field_simp [hDr_ne]; ring
    · refine ⟨DrNat, 1 + 10000 * (k : ℤ) * (A : ℤ), hDrNat_pos, ?_, ?_⟩
      · unfold univDen
        exact Nat.le_mul_of_pos_left DrNat (Nat.mul_pos (by positivity) (by positivity))
      · rw [hDr_cast, hshift_cast]; push_cast; field_simp [hDr_ne]
    · refine ⟨DrNat, 2 + 10000 * (k : ℤ) * (A : ℤ), hDrNat_pos, ?_, ?_⟩
      · unfold univDen
        exact Nat.le_mul_of_pos_left DrNat (Nat.mul_pos (by positivity) (by positivity))
      · rw [hDr_cast, hshift_cast]; push_cast; field_simp [hDr_ne]
    · refine ⟨a j * DrNat, (Mnat : ℤ) + (a j : ℤ) * (10000 * (k : ℤ) * (A : ℤ)),
          Nat.mul_pos haj_pos hDrNat_pos, ?_, ?_⟩
      · unfold univDen
        have h1 : a j ≤ 2 * 10 ^ 7 * A * (8 * k) ^ (2 * k) := by
          have hpow : 1 ≤ (8 * k) ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
          calc a j ≤ A := haj_le
            _ ≤ 2 * 10 ^ 7 * A := by nlinarith
            _ ≤ 2 * 10 ^ 7 * A * (8 * k) ^ (2 * k) := Nat.le_mul_of_pos_right _ hpow
        exact Nat.mul_le_mul_right DrNat h1
      · rw [hM_cast, hDr_cast, hshift_cast]
        push_cast; field_simp [hDr_ne, haj_ne]
  dsimp only [unnormInstance]
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte]; exact hr0_den _
  · by_cases hk_le : i.val ≤ k
    · simp only [h0, hk_le, ↓reduceDIte]; exact hrAux_den ⟨i.val - 1, by omega⟩ _
    · simp only [h0, hk_le, ↓reduceDIte]; unfold rLastQ
      refine ⟨1000 * (8 * k) ^ k * DrNat,
          1000 * ((8 * k) ^ k : ℤ) * (10000 * (k : ℤ) * (A : ℤ) - 100 * (A : ℤ)) + 1,
          by positivity, ?_, ?_⟩
      · unfold univDen
        have hpow : (8 * k) ^ k ≤ (8 * k) ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : 1000 ≤ 2 * 10 ^ 7 * A := by nlinarith
        exact Nat.mul_le_mul_right DrNat (Nat.mul_le_mul h1 hpow)
      · rw [hDr_cast, hshift_cast, APos_eq hA, heps_eq]
        push_cast; field_simp [hDr_ne, h8kpow_ne]; ring

lemma ratBitLen_senderPayoff_le {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 1 ≤ a j) {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    (i : Fin (reduceInstance a T K).numActions) (t : Fin ((reduceInstance a T K).numTypes i)) :
    ratBitLen ((reduceInstance a T K).senderPayoff i t) ≤ 2 * natBitLen (univDen k (totalWeight a)) + 1 := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hnorm := reduceInstance_isNormalized hk ha hT hK1 hK2
  let Mnat : ℕ := 10 ^ 9 * k ^ 2 * A ^ 4
  let DrNat : ℕ := Mnat + 10000 * k * A
  have hMnat_pos : 0 < Mnat := by positivity
  have hD_pos : 0 < univDen k A := univDen_pos hk hA
  have hM_cast : MQ k A = (Mnat : ℚ) := by
    unfold MQ; rw [kPos_eq hk, APos_eq hA]; dsimp only [Mnat]; push_cast; rfl
  have hDs_cast : DsQ k A = (Mnat : ℚ) := hM_cast
  have hM_ne : (Mnat : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hMnat_pos)
  have h8kpow_ne : ((8 * k) ^ k : ℚ) ≠ 0 := pow_ne_zero k (by exact_mod_cast (by omega : 8 * k ≠ 0))
  have hA_ne : (A : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hA)
  have hM_le_Dr : Mnat ≤ DrNat := Nat.le_add_right Mnat _
  have heps_eq : epsQ k = 1 / (1000 * ((8 * k : ℚ) ^ k)) := by
    unfold epsQ PunitQ qQ; rw [kPos_eq hk]; rw [div_pow, one_pow]; ring
  suffices h : ∃ (D : ℕ) (z : ℤ), 0 < D ∧ D ≤ univDen k A ∧
      (unnormInstance a T K).senderPayoff i t / DsQ k A * (D : ℚ) = (z : ℚ) by
    rcases h with ⟨D, z, hDpos, hDle, hz⟩
    exact ratBitLen_of_unit_interval (hnorm.2 i t).1 (hnorm.2 i t).2
      (le_trans (rat_den_le_of_mul_int hDpos z hz) hDle)
  have hs0_den : ∀ t' : Fin 5, ∃ (D : ℕ) (z : ℤ), 0 < D ∧ D ≤ univDen k A ∧
      s0Q k A T t' / DsQ k A * (D : ℚ) = (z : ℚ) := by
    intro t'
    fin_cases t' <;> dsimp only [s0Q]
    · refine ⟨1, 1, by omega, by omega, ?_⟩
      rw [hDs_cast, hM_cast]; push_cast; field_simp [hM_ne]
    · refine ⟨2 * Mnat, 2 * (T : ℤ) + 1, by positivity, ?_, ?_⟩
      · unfold univDen
        have h1 : 2 ≤ 2 * 10 ^ 7 * A * (8 * k) ^ (2 * k) := by
          have hpow : 1 ≤ (8 * k) ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
          calc 2 ≤ 2 * 10 ^ 7 * A := by nlinarith
            _ ≤ 2 * 10 ^ 7 * A * (8 * k) ^ (2 * k) := Nat.le_mul_of_pos_right _ hpow
        exact Nat.mul_le_mul h1 hM_le_Dr
      · rw [hDs_cast]; push_cast; field_simp [hM_ne]
    · refine ⟨2000 * (8 * k) ^ k * Mnat,
          2000 * ((8 * k) ^ k : ℤ) * ((200 * (A : ℤ) + 2) * (A : ℤ) + (T : ℤ))
          - 4 * (A : ℤ) - 1000 * ((8 * k) ^ k : ℤ),
          by positivity, ?_, ?_⟩
      · unfold univDen
        have hpow : (8 * k) ^ k ≤ (8 * k) ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : 2000 ≤ 2 * 10 ^ 7 * A := by nlinarith
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 hpow) hM_le_Dr
      · rw [hDs_cast, APos_eq hA, heps_eq]
        push_cast; field_simp [hM_ne, h8kpow_ne]; ring
    · refine ⟨Mnat, 300 * (A : ℤ) ^ 2, hMnat_pos, ?_, ?_⟩
      · unfold univDen
        have : 1 ≤ 2 * 10 ^ 7 * A * (8 * k) ^ (2 * k) := Nat.mul_pos (by positivity) (by positivity)
        exact le_trans hM_le_Dr (Nat.le_mul_of_pos_left DrNat this)
      · rw [hDs_cast, APos_eq hA]; push_cast; field_simp [hM_ne]
    · refine ⟨10 ^ 7 * A * (8 * k) ^ k * Mnat, 1, by positivity, ?_, ?_⟩
      · unfold univDen
        have hpow : (8 * k) ^ k ≤ (8 * k) ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : 10 ^ 7 * A ≤ 2 * 10 ^ 7 * A := by nlinarith
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 hpow) hM_le_Dr
      · rw [hDs_cast, APos_eq hA, heps_eq]
        push_cast; field_simp [hM_ne, h8kpow_ne, hA_ne]; ring
  dsimp only [unnormInstance]
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte]; exact hs0_den _
  · simp only [h0, ↓reduceDIte]; refine ⟨1, 0, by omega, by omega, by simp⟩

/-- Explicit polynomial upper bound on the binary encoding size of `reduceInstance a T K`. -/
lemma reduceInstance_encodingSize_bound {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 1 ≤ a j) {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k) :
    (reduceInstance a T K).encodingSize ≤
      15 * (k + 2) * (4 * k * natBitLen (8 * k) + 14 * natBitLen (totalWeight a) + 160) := by
  have hbit_D := natBitLen_univDen hk ha
  unfold PersuasionInstance.encodingSize
  calc ∑ i : Fin (reduceInstance a T K).numActions,
        ∑ t : Fin ((reduceInstance a T K).numTypes i),
          (ratBitLen ((reduceInstance a T K).marginal i t) +
           ratBitLen ((reduceInstance a T K).receiverPayoff i t) +
           ratBitLen ((reduceInstance a T K).senderPayoff i t))
      ≤ ∑ i : Fin (reduceInstance a T K).numActions,
        ∑ _t : Fin ((reduceInstance a T K).numTypes i),
          (3 * (2 * natBitLen (univDen k (totalWeight a)) + 1)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => ?_
        have h1 := ratBitLen_marginal_le hk ha T K i t
        have h2 := ratBitLen_receiverPayoff_le hk ha hT hK1 hK2 i t
        have h3 := ratBitLen_senderPayoff_le hk ha hT hK1 hK2 i t
        omega
    _ ≤ ∑ _i : Fin (k + 2), 5 * (3 * (2 * natBitLen (univDen k (totalWeight a)) + 1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hnt : (reduceInstance a T K).numTypes i ≤ 5 := by
          change numTypesVec k i ≤ 5; unfold numTypesVec; split_ifs <;> omega
        exact Nat.mul_le_mul_right _ hnt
    _ = 15 * (k + 2) * (2 * natBitLen (univDen k (totalWeight a)) + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    _ ≤ 15 * (k + 2) * (4 * k * natBitLen (8 * k) + 14 * natBitLen (totalWeight a) + 160) := by
        refine Nat.mul_le_mul_left _ ?_
        have h2mul : 2 * (2 * k * natBitLen (8 * k)) = 4 * k * natBitLen (8 * k) := by ring
        omega

/-! ## Section 4: Factorized Sum Infrastructure for `unnormInstance` -/

/-- Auxiliary action `j + 1` as an `OtherAction (unnormInstance a T K)`. -/
def auxAction {k : ℕ} {a : Fin k → ℕ} {T K : ℕ} (j : Fin k) :
    OtherAction (unnormInstance a T K) :=
  ⟨auxIdx j, auxIdx_ne_zero j⟩

/-- Last action `k + 1` as an `OtherAction (unnormInstance a T K)`. -/
def lastAction {k : ℕ} {a : Fin k → ℕ} {T K : ℕ} :
    OtherAction (unnormInstance a T K) :=
  ⟨lastIdx k, lastIdx_ne_zero k⟩

/-- Equivalence decomposing `OtherAction (unnormInstance a T K)` into `Fin k` and `lastAction`. -/
def otherActionEquiv {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) :
    Option (Fin k) ≃ OtherAction (unnormInstance a T K) where
  toFun
    | some j => auxAction j
    | none => lastAction
  invFun j :=
    if h : j.1.val ≤ k then
      some ⟨j.1.val - 1, by
        have hne : j.1.val ≠ 0 := fun h0 => j.2 (Fin.ext h0)
        omega⟩
    else none
  left_inv x := by
    cases x with
    | none =>
      dsimp only [lastAction, lastIdx]
      simp
    | some j =>
      have hk : (auxIdx j).val ≤ k := Nat.succ_le_of_lt j.isLt
      dsimp only [auxAction]
      simp only [hk, ↓reduceDIte]
      congr 1
  right_inv j := by
    have hne : j.1.val ≠ 0 := fun h0 => j.2 (Fin.ext h0)
    have hlt : j.1.val < k + 2 := j.1.isLt
    by_cases hk : j.1.val ≤ k
    · dsimp only
      simp only [hk, ↓reduceDIte]
      apply Subtype.ext; apply Fin.ext
      simp [auxAction, auxIdx]
      omega
    · dsimp only
      simp only [hk, ↓reduceDIte]
      apply Subtype.ext; apply Fin.ext
      simp [lastAction, lastIdx]
      omega

lemma sum_otherAction {k : ℕ} {a : Fin k → ℕ} {T K : ℕ}
    (f : OtherAction (unnormInstance a T K) → ℝ) :
    ∑ j : OtherAction (unnormInstance a T K), f j =
      (∑ j : Fin k, f (auxAction j)) + f lastAction := by
  rw [← Fintype.sum_equiv (otherActionEquiv a T K) (fun x => f (otherActionEquiv a T K x)) f
    (fun _ => rfl)]
  rw [Fintype.sum_option]
  simp only [otherActionEquiv, Equiv.coe_fn_mk]
  ring

/-- Product probability of auxiliary action types `v : Fin k → Fin 5`. -/
def probV (k : ℕ) (v : Fin k → Fin 5) : ℝ :=
  ∏ j : Fin k, (pAuxQ k (v j) : ℝ)

lemma probV_pos (k : ℕ) (v : Fin k → Fin 5) : 0 < probV k v :=
  Finset.prod_pos fun j _ => by exact_mod_cast pAuxQ_pos k (v j)

lemma probV_nonneg (k : ℕ) (v : Fin k → Fin 5) : 0 ≤ probV k v :=
  le_of_lt (probV_pos k v)

/-- Event `𝒩`: no auxiliary action has type `4` (representing receiver payoff `M / a_j`). -/
def isNon2 {k : ℕ} (v : Fin k → Fin 5) : Prop :=
  ∀ j : Fin k, v j ≠ 4

instance instDecidablePredIsNon2 {k : ℕ} : DecidablePred (@isNon2 k) :=
  fun _ => Fintype.decidableForallFintype

/-- Event `{0, 1}^k` embedded as types `{2, 3}^k` in `Fin k → Fin 5`. -/
def isBoolV {k : ℕ} (v : Fin k → Fin 5) : Prop :=
  ∀ j : Fin k, v j = 2 ∨ v j = 3

instance instDecidablePredIsBoolV {k : ℕ} : DecidablePred (@isBoolV k) :=
  fun _ => Fintype.decidableForallFintype

/-- Embedding of `x ∈ {0, 1}^k` into `Fin k → Fin 5` (`false ↦ 2`, `true ↦ 3`). -/
def boolToV {k : ℕ} (x : Fin k → Bool) : Fin k → Fin 5 :=
  fun j => if x j then 3 else 2

lemma boolToV_isBoolV {k : ℕ} (x : Fin k → Bool) : isBoolV (boolToV x) := by
  intro j; unfold boolToV; cases x j <;> simp

lemma isBoolV_imp_isNon2 {k : ℕ} {v : Fin k → Fin 5} (hv : isBoolV v) : isNon2 v := by
  intro j
  rcases hv j with h2 | h3
  · simp [h2]
  · simp [h3]

lemma probV_boolToV {k : ℕ} (x : Fin k → Bool) :
    probV k (boolToV x) = (PunitQ k : ℝ) := by
  unfold probV PunitQ
  push_cast
  have hterm : ∀ j : Fin k, (pAuxQ k (boolToV x j) : ℝ) = (qQ k : ℝ) := by
    intro j; unfold boolToV; cases x j <;> simp [pAuxQ]
  simp [hterm]

lemma sum_profile_eq {k : ℕ} (a : Fin k → ℕ) (T K : ℕ)
    (F : Profile (unnormInstance a T K) → ℝ) :
    ∑ θ : Profile (unnormInstance a T K), F θ =
      ∑ t0 : Fin 5, ∑ v : Fin k → Fin 5, F ((profileEquiv a T K).symm (t0, v)) := by
  rw [← Fintype.sum_equiv (profileEquiv a T K).symm
    (fun p => F ((profileEquiv a T K).symm p)) F (fun _ => rfl)]
  exact Fintype.sum_prod_type _

/-- Master product-sum factorization over rectangular subsets of `Fin k → Fin 5`. -/
lemma sum_box_prod {k : ℕ} (S : Fin k → Finset (Fin 5)) (g : Fin k → Fin 5 → ℝ) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 5 => ∀ j, v j ∈ S j), ∏ j : Fin k, g j (v j) =
      ∏ j : Fin k, ∑ t ∈ S j, g j t := by
  have h1 : ∏ j : Fin k, ∑ t ∈ S j, g j t =
      ∏ j : Fin k, ∑ t : Fin 5, if t ∈ S j then g j t else 0 := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    congr 1; ext t; simp
  rw [h1, Fintype.prod_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : ∀ j : Fin k, v j ∈ S j
  · rw [ite_eq_left_iff.mpr (fun h => (h hv).elim)]
    exact Finset.prod_congr rfl fun j _ => (ite_eq_left_iff.mpr (fun h => (h (hv j)).elim)).symm
  · rw [ite_eq_right_iff.mpr (fun h => (hv h).elim)]
    push Not at hv
    rcases hv with ⟨j₀, hj₀⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr (fun h => (hj₀ h).elim))

lemma sum_pAuxQ_real (k : ℕ) : ∑ t : Fin 5, (pAuxQ k t : ℝ) = 1 := by
  exact_mod_cast pAuxQ_sum k

lemma sum_pAuxQ_non2 (k : ℕ) :
    ∑ t ∈ (Finset.univ : Finset (Fin 5)).erase 4, (pAuxQ k t : ℝ) = 1 - (qQ k : ℝ) := by
  have h := Finset.add_sum_erase (Finset.univ : Finset (Fin 5)) (fun t => (pAuxQ k t : ℝ))
    (Finset.mem_univ (4 : Fin 5))
  have h4 : (pAuxQ k 4 : ℝ) = (qQ k : ℝ) := rfl
  linarith [sum_pAuxQ_real k]

lemma sum_probV_eq_one (k : ℕ) : ∑ v : Fin k → Fin 5, probV k v = 1 := by
  have h := sum_box_prod (k := k) (fun _ => Finset.univ) (fun _ t => (pAuxQ k t : ℝ))
  have hfilt : (Finset.univ.filter fun v : Fin k → Fin 5 => ∀ j, v j ∈ (Finset.univ : Finset (Fin 5))) =
      Finset.univ := by
    ext v; simp
  rw [hfilt] at h
  simpa [probV, sum_pAuxQ_real] using h

lemma sum_probV_non2 (k : ℕ) :
    ∑ v ∈ Finset.univ.filter (@isNon2 k), probV k v = (Pnon2Q k : ℝ) := by
  have h := sum_box_prod (k := k) (fun _ => Finset.univ.erase 4) (fun _ t => (pAuxQ k t : ℝ))
  have hfilt : (Finset.univ.filter fun v : Fin k → Fin 5 => ∀ j, v j ∈ (Finset.univ : Finset (Fin 5)).erase 4) =
      Finset.univ.filter (@isNon2 k) := by
    ext v; simp [isNon2]
  rw [hfilt] at h
  unfold probV Pnon2Q
  rw [h]
  simp_rw [sum_pAuxQ_non2]
  simp

/-- Single-coordinate marginalization over a rectangular box `S`. -/
lemma sum_box_probV_mul {k : ℕ} (S : Fin k → Finset (Fin 5)) (j₀ : Fin k) (h : Fin 5 → ℝ) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 5 => ∀ j, v j ∈ S j), probV k v * h (v j₀) =
      (∑ t ∈ S j₀, (pAuxQ k t : ℝ) * h t) *
      ∏ j ∈ Finset.univ.erase j₀, ∑ t ∈ S j, (pAuxQ k t : ℝ) := by
  let g : Fin k → Fin 5 → ℝ := fun j t => if j = j₀ then (pAuxQ k t : ℝ) * h t else (pAuxQ k t : ℝ)
  have hprod : ∀ v : Fin k → Fin 5, probV k v * h (v j₀) = ∏ j : Fin k, g j (v j) := by
    intro v
    unfold probV
    rw [← Finset.mul_prod_erase Finset.univ (fun j => g j (v j)) (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun j => (pAuxQ k (v j) : ℝ)) (Finset.mem_univ j₀)]
    have hrest : ∏ j ∈ Finset.univ.erase j₀, g j (v j) =
        ∏ j ∈ Finset.univ.erase j₀, (pAuxQ k (v j) : ℝ) :=
      Finset.prod_congr rfl fun j hj => by simp [g, (Finset.mem_erase.mp hj).1]
    rw [hrest]
    simp only [g, ↓reduceIte]
    ring
  have heq : ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 5 => ∀ j, v j ∈ S j), probV k v * h (v j₀) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 5 => ∀ j, v j ∈ S j), ∏ j : Fin k, g j (v j) :=
    Finset.sum_congr rfl fun v _ => hprod v
  rw [heq, sum_box_prod S g,
    ← Finset.mul_prod_erase Finset.univ (fun j => ∑ t ∈ S j, g j t) (Finset.mem_univ j₀)]
  congr 1
  · simp [g]
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [g, (Finset.mem_erase.mp hj).1]

lemma sum_probV_non2_mul {k : ℕ} (j₀ : Fin k) (h : Fin 5 → ℝ) :
    ∑ v ∈ Finset.univ.filter (@isNon2 k), probV k v * h (v j₀) =
      (1 - (qQ k : ℝ)) ^ (k - 1) *
      ∑ t ∈ (Finset.univ : Finset (Fin 5)).erase 4, (pAuxQ k t : ℝ) * h t := by
  have h1 := sum_box_probV_mul (k := k) (fun _ => Finset.univ.erase 4) j₀ h
  have hfilt : (Finset.univ.filter fun v : Fin k → Fin 5 => ∀ j, v j ∈ (Finset.univ : Finset (Fin 5)).erase 4) =
      Finset.univ.filter (@isNon2 k) := by
    ext v; simp [isNon2]
  rw [hfilt] at h1
  rw [h1]
  have hprod : ∏ _j ∈ (Finset.univ : Finset (Fin k)).erase j₀,
      ∑ t ∈ (Finset.univ : Finset (Fin 5)).erase 4, (pAuxQ k t : ℝ) =
      (1 - (qQ k : ℝ)) ^ (k - 1) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ, Fintype.card_fin, sum_pAuxQ_non2]
  rw [hprod, mul_comm]

lemma sum_probV_single_type2 {k : ℕ} (j₀ : Fin k) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 5 => v j₀ = 4 ∧ ∀ ℓ, ℓ ≠ j₀ → v ℓ ≠ 4),
      probV k v = (qQ k : ℝ) * (1 - (qQ k : ℝ)) ^ (k - 1) := by
  let S : Fin k → Finset (Fin 5) := fun j => if j = j₀ then {4} else Finset.univ.erase 4
  have h1 := sum_box_probV_mul (k := k) S j₀ (fun _ => 1)
  have hfilt : (Finset.univ.filter fun v : Fin k → Fin 5 => ∀ j, v j ∈ S j) =
      Finset.univ.filter (fun v : Fin k → Fin 5 => v j₀ = 4 ∧ ∀ ℓ, ℓ ≠ j₀ → v ℓ ≠ 4) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · intro h
      refine ⟨by simpa using h j₀, fun ℓ hℓ => ?_⟩
      simpa [hℓ] using h ℓ
    · rintro ⟨h4, hrest⟩ j
      by_cases hj : j = j₀
      · subst hj; simpa using h4
      · simpa [hj] using hrest j hj
  rw [hfilt] at h1
  simp only [mul_one] at h1
  rw [h1]
  have hhead : ∑ t ∈ S j₀, (pAuxQ k t : ℝ) = (qQ k : ℝ) := by simp [S, pAuxQ]
  have htail : ∏ j ∈ (Finset.univ : Finset (Fin k)).erase j₀, ∑ t ∈ S j, (pAuxQ k t : ℝ) =
      (1 - (qQ k : ℝ)) ^ (k - 1) := by
    have hcongr : ∏ j ∈ (Finset.univ : Finset (Fin k)).erase j₀, ∑ t ∈ S j, (pAuxQ k t : ℝ) =
        ∏ _j ∈ (Finset.univ : Finset (Fin k)).erase j₀, (1 - (qQ k : ℝ)) :=
      Finset.prod_congr rfl fun j hj => by
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        dsimp only [S]
        rw [ite_eq_right_iff.mpr (fun h => (hne h).elim), sum_pAuxQ_non2]
    rw [hcongr]
    simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
  rw [hhead, htail]

lemma sum_probV_coord_mul {k : ℕ} (j₀ : Fin k) (h : Fin 5 → ℝ) :
    ∑ v : Fin k → Fin 5, probV k v * h (v j₀) = ∑ t : Fin 5, (pAuxQ k t : ℝ) * h t := by
  have h1 := sum_box_probV_mul (k := k) (fun _ => Finset.univ) j₀ h
  have hfilt : (Finset.univ.filter fun v : Fin k → Fin 5 => ∀ j, v j ∈ (Finset.univ : Finset (Fin 5))) =
      Finset.univ := by ext v; simp
  rw [hfilt] at h1
  simpa [sum_pAuxQ_real] using h1

/-- Explicit formula for `virtualValue` of `unnormInstance` at `(profileEquiv.symm (t0, v))`. -/
lemma unnormInstance_virtualValue {k : ℕ} (a : Fin k → ℕ) (T K : ℕ)
    (lam : OtherAction (unnormInstance a T K) → ℝ) (t0 : Fin 5) (v : Fin k → Fin 5) :
    (unnormInstance a T K).virtualValue lam ((profileEquiv a T K).symm (t0, v)) =
      (s0Q k (totalWeight a) T t0 : ℝ) +
      (∑ j : Fin k, lam (auxAction j) *
        ((r0Q k (totalWeight a) K t0 : ℝ) - (rAuxQ k (totalWeight a) (a j) (v j) : ℝ))) +
      lam lastAction * ((r0Q k (totalWeight a) K t0 : ℝ) - (rLastQ k (totalWeight a) : ℝ)) := by
  unfold PersuasionInstance.virtualValue
  rw [unnormInstance_s0, unnormInstance_r0, sum_otherAction]
  have haux : ∀ j : Fin k,
      lam (auxAction j) *
        ((r0Q k (totalWeight a) K t0 : ℝ) -
         ((unnormInstance a T K).receiverPayoff (auxAction j).1
            ((profileEquiv a T K).symm (t0, v) (auxAction j).1) : ℝ)) =
      lam (auxAction j) *
        ((r0Q k (totalWeight a) K t0 : ℝ) - (rAuxQ k (totalWeight a) (a j) (v j) : ℝ)) := by
    intro j
    change lam (auxAction j) *
      ((r0Q k (totalWeight a) K t0 : ℝ) -
       ((unnormInstance a T K).receiverPayoff (auxIdx j)
          ((profileEquiv a T K).symm (t0, v) (auxIdx j)) : ℝ)) = _
    rw [unnormInstance_rAux]
  have hlast :
      lam lastAction *
        ((r0Q k (totalWeight a) K t0 : ℝ) -
         ((unnormInstance a T K).receiverPayoff lastAction.1
            ((profileEquiv a T K).symm (t0, v) lastAction.1) : ℝ)) =
      lam lastAction * ((r0Q k (totalWeight a) K t0 : ℝ) - (rLastQ k (totalWeight a) : ℝ)) := by
    change lam lastAction *
      ((r0Q k (totalWeight a) K t0 : ℝ) -
       ((unnormInstance a T K).receiverPayoff (lastIdx k)
          ((profileEquiv a T K).symm (t0, v) (lastIdx k)) : ℝ)) = _
    rw [unnormInstance_rLast]
  have haux_sum :
      ∑ j : Fin k,
        lam (auxAction j) *
          ((r0Q k (totalWeight a) K t0 : ℝ) -
           ((unnormInstance a T K).receiverPayoff (auxAction j).1
              ((profileEquiv a T K).symm (t0, v) (auxAction j).1) : ℝ)) =
      ∑ j : Fin k,
        lam (auxAction j) *
          ((r0Q k (totalWeight a) K t0 : ℝ) - (rAuxQ k (totalWeight a) (a j) (v j) : ℝ)) :=
    Finset.sum_congr rfl fun j _ => haux j
  rw [haux_sum, hlast]
  ring

/-! ## Section 5: Lemma 2 (Slater Slacks, Strong Duality, and A Priori Dual Bounds) -/

/-- Slater policy `φ^slater_0`: recommends action `0` iff `θ_0 ∈ {pin, normal+}` and `θ_{-0} ∈ 𝒩`. -/
def slaterPolicy {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) :
    Profile (unnormInstance a T K) → ℝ := fun θ =>
  let p := profileEquiv a T K θ
  if (p.1 = 0 ∨ p.1 = 1) ∧ isNon2 p.2 then 1 else 0

lemma slaterPolicy_symm {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) (t0 : Fin 5) (v : Fin k → Fin 5) :
    slaterPolicy a T K ((profileEquiv a T K).symm (t0, v)) =
      if (t0 = 0 ∨ t0 = 1) ∧ isNon2 v then 1 else 0 := by
  unfold slaterPolicy
  rw [Equiv.apply_symm_apply]

lemma slaterPolicy_bounds {k : ℕ} (a : Fin k → ℕ) (T K : ℕ)
    (θ : Profile (unnormInstance a T K)) :
    0 ≤ slaterPolicy a T K θ ∧ slaterPolicy a T K θ ≤ 1 := by
  dsimp only [slaterPolicy]
  split_ifs <;> norm_num

lemma slater_slack_last {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j) (T K : ℕ) :
    10 * (totalWeight a : ℝ) <
      ∑ θ : Profile (unnormInstance a T K),
        (unnormInstance a T K).priorProb θ * slaterPolicy a T K θ *
        (((unnormInstance a T K).receiverPayoff 0 (θ 0) : ℝ) -
         ((unnormInstance a T K).receiverPayoff lastAction.1 (θ lastAction.1) : ℝ)) := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have heps_le : (epsQ k : ℝ) ≤ 1 / 8000 := epsQ_le_real hk
  have hPnon2 := Pnon2_ge_seven_eighths hk
  rw [sum_profile_eq]
  have hterm : ∀ t0 : Fin 5,
      ∑ v : Fin k → Fin 5,
        (unnormInstance a T K).priorProb ((profileEquiv a T K).symm (t0, v)) *
        slaterPolicy a T K ((profileEquiv a T K).symm (t0, v)) *
        (((unnormInstance a T K).receiverPayoff 0 ((profileEquiv a T K).symm (t0, v) 0) : ℝ) -
         ((unnormInstance a T K).receiverPayoff lastAction.1
            ((profileEquiv a T K).symm (t0, v) lastAction.1) : ℝ)) =
      if t0 = 1 then (1 / 8 : ℝ) * (Pnon2Q k : ℝ) * (100 * (A : ℝ) + 1 - (epsQ k : ℝ)) else 0 := by
    intro t0
    have hrewrite : ∀ v : Fin k → Fin 5,
        (unnormInstance a T K).priorProb ((profileEquiv a T K).symm (t0, v)) *
        slaterPolicy a T K ((profileEquiv a T K).symm (t0, v)) *
        (((unnormInstance a T K).receiverPayoff 0 ((profileEquiv a T K).symm (t0, v) 0) : ℝ) -
         ((unnormInstance a T K).receiverPayoff lastAction.1
            ((profileEquiv a T K).symm (t0, v) lastAction.1) : ℝ)) =
        (p0Q t0 : ℝ) * probV k v *
          (if (t0 = 0 ∨ t0 = 1) ∧ isNon2 v then 1 else 0) *
          ((r0Q k A K t0 : ℝ) - (rLastQ k A : ℝ)) := by
      intro v
      rw [unnormInstance_priorProb, slaterPolicy_symm, unnormInstance_r0]
      change _ * _ * (_ - ((unnormInstance a T K).receiverPayoff (lastIdx k)
        ((profileEquiv a T K).symm (t0, v) (lastIdx k)) : ℝ)) = _
      rw [unnormInstance_rLast]
      rfl
    simp_rw [hrewrite]
    fin_cases t0
    · simp only [Fin.isValue, Fin.zero_eta, Fin.reduceEq, ↓reduceIte, r0Q, rLastQ, sub_self,
        mul_zero, Finset.sum_const_zero]
    · simp only [Fin.isValue, Fin.mk_one, ↓reduceIte, true_and, or_true]
      have hfactor : ∀ v : Fin k → Fin 5,
          (p0Q 1 : ℝ) * probV k v * (if isNon2 v then (1 : ℝ) else 0) *
            ((r0Q k A K 1 : ℝ) - (rLastQ k A : ℝ)) =
          (if isNon2 v then probV k v else 0) *
            ((1 / 8 : ℝ) * (100 * (A : ℝ) + 1 - (epsQ k : ℝ))) := by
        intro v
        have hp0 : (p0Q 1 : ℝ) = 1 / 8 := by norm_num [p0Q]
        have hr : (r0Q k A K 1 : ℝ) - (rLastQ k A : ℝ) = 100 * (A : ℝ) + 1 - (epsQ k : ℝ) := by
          unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
        rw [hp0, hr]
        split_ifs <;> ring
      simp_rw [hfactor]
      rw [← Finset.sum_mul, ← Finset.sum_filter, sum_probV_non2]
      ring
    · simp
    · simp
    · simp
  simp_rw [hterm]
  rw [Fin.sum_univ_five]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
  nlinarith

lemma slater_slack_aux {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    (T K : ℕ) (j : Fin k) :
    500 * (totalWeight a : ℝ) <
      ∑ θ : Profile (unnormInstance a T K),
        (unnormInstance a T K).priorProb θ * slaterPolicy a T K θ *
        (((unnormInstance a T K).receiverPayoff 0 (θ 0) : ℝ) -
         ((unnormInstance a T K).receiverPayoff (auxAction j).1 (θ (auxAction j).1) : ℝ)) := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hq_pos : (0 : ℝ) < (qQ k : ℝ) := by exact_mod_cast qQ_pos k
  have hq_eq : (qQ k : ℝ) = 1 / (8 * (k : ℝ)) := by
    unfold qQ; rw [kPos_eq hk]; push_cast; rfl
  have h4q : (1 / 2 : ℝ) ≤ 1 - 4 * (qQ k : ℝ) := by
    have := one_sub_four_qQ_ge_half k
    have h' : ((1 / 2 : ℚ) : ℝ) ≤ ((1 - 4 * qQ k : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h'; linarith
  have heps_pos : (0 : ℝ) < (epsQ k : ℝ) := by exact_mod_cast epsQ_pos k
  have hpow := one_sub_q_pow_pred_ge hk
  rw [sum_profile_eq]
  have hterm : ∀ t0 : Fin 5,
      ∑ v : Fin k → Fin 5,
        (unnormInstance a T K).priorProb ((profileEquiv a T K).symm (t0, v)) *
        slaterPolicy a T K ((profileEquiv a T K).symm (t0, v)) *
        (((unnormInstance a T K).receiverPayoff 0 ((profileEquiv a T K).symm (t0, v) 0) : ℝ) -
         ((unnormInstance a T K).receiverPayoff (auxAction j).1
            ((profileEquiv a T K).symm (t0, v) (auxAction j).1) : ℝ)) =
      if t0 = 0 ∨ t0 = 1 then
        (p0Q t0 : ℝ) * (1 - (qQ k : ℝ)) ^ (k - 1) *
          ∑ t ∈ (Finset.univ : Finset (Fin 5)).erase 4,
            (pAuxQ k t : ℝ) * ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) t : ℝ))
      else 0 := by
    intro t0
    have hrewrite : ∀ v : Fin k → Fin 5,
        (unnormInstance a T K).priorProb ((profileEquiv a T K).symm (t0, v)) *
        slaterPolicy a T K ((profileEquiv a T K).symm (t0, v)) *
        (((unnormInstance a T K).receiverPayoff 0 ((profileEquiv a T K).symm (t0, v) 0) : ℝ) -
         ((unnormInstance a T K).receiverPayoff (auxAction j).1
            ((profileEquiv a T K).symm (t0, v) (auxAction j).1) : ℝ)) =
        if (t0 = 0 ∨ t0 = 1) ∧ isNon2 v then
          (p0Q t0 : ℝ) * (probV k v * ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)))
        else 0 := by
      intro v
      rw [unnormInstance_priorProb, slaterPolicy_symm, unnormInstance_r0]
      change _ * _ * (_ - ((unnormInstance a T K).receiverPayoff (auxIdx j)
        ((profileEquiv a T K).symm (t0, v) (auxIdx j)) : ℝ)) = _
      rw [unnormInstance_rAux]
      split_ifs <;> simp [probV]; ring
    simp_rw [hrewrite]
    by_cases ht : t0 = 0 ∨ t0 = 1
    · simp only [ht, true_and, ↓reduceIte]
      rw [← Finset.sum_filter, ← Finset.mul_sum,
        sum_probV_non2_mul (h := fun t => (r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) t : ℝ))]
      ring
    · simp [ht]
  simp_rw [hterm]
  rw [Fin.sum_univ_five]
  simp only [Fin.isValue, Fin.reduceEq, true_or, or_true, or_self, ↓reduceIte, add_zero]
  have herase : (Finset.univ : Finset (Fin 5)).erase 4 = {0, 1, 2, 3} := by decide
  have hSpin : 1212 * (A : ℝ) <
      ∑ t ∈ (Finset.univ : Finset (Fin 5)).erase 4,
        (pAuxQ k t : ℝ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) t : ℝ)) := by
    rw [herase]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton]
    have hsum_eq :
        (pAuxQ k 0 : ℝ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) 0 : ℝ)) +
        ((pAuxQ k 1 : ℝ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) 1 : ℝ)) +
        ((pAuxQ k 2 : ℝ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) 2 : ℝ)) +
        (pAuxQ k 3 : ℝ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) 3 : ℝ)))) =
        (qQ k : ℝ) * (10000 * (k : ℝ) * (A : ℝ) - 300 * (A : ℝ) - 3) +
        (1 - (qQ k : ℝ)) * (epsQ k : ℝ) := by
      unfold pAuxQ r0Q rAuxQ
      rw [kPos_eq hk, APos_eq hA]
      push_cast
      ring
    rw [hsum_eq, hq_eq]
    have h1 : (1 / (8 * (k : ℝ))) * (10000 * (k : ℝ) * (A : ℝ)) = 1250 * (A : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := by linarith
      field_simp [hk_ne]; ring
    have h2 : (1 / (8 * (k : ℝ))) * (300 * (A : ℝ) + 3) ≤ 38 * (A : ℝ) := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      nlinarith
    have h3 : 0 < (1 - 1 / (8 * (k : ℝ))) * (epsQ k : ℝ) := by
      have : (1 / (8 * (k : ℝ))) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    nlinarith
  have hSnorm : 0 <
      ∑ t ∈ (Finset.univ : Finset (Fin 5)).erase 4,
        (pAuxQ k t : ℝ) * ((r0Q k A K 1 : ℝ) - (rAuxQ k A (a j) t : ℝ)) := by
    rw [herase]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton]
    have hsum_eq :
        (pAuxQ k 0 : ℝ) * ((r0Q k A K 1 : ℝ) - (rAuxQ k A (a j) 0 : ℝ)) +
        ((pAuxQ k 1 : ℝ) * ((r0Q k A K 1 : ℝ) - (rAuxQ k A (a j) 1 : ℝ)) +
        ((pAuxQ k 2 : ℝ) * ((r0Q k A K 1 : ℝ) - (rAuxQ k A (a j) 2 : ℝ)) +
        (pAuxQ k 3 : ℝ) * ((r0Q k A K 1 : ℝ) - (rAuxQ k A (a j) 3 : ℝ)))) =
        (qQ k : ℝ) * (10000 * (k : ℝ) * (A : ℝ)) +
        (1 - 4 * (qQ k : ℝ)) * (100 * (A : ℝ) + 1) := by
      unfold pAuxQ r0Q rAuxQ
      rw [kPos_eq hk, APos_eq hA]
      push_cast
      ring
    rw [hsum_eq]
    have h1 : 0 < (qQ k : ℝ) * (10000 * (k : ℝ) * (A : ℝ)) := by positivity
    have h2 : 0 < (1 - 4 * (qQ k : ℝ)) * (100 * (A : ℝ) + 1) := by nlinarith only [h4q, hAR]
    linarith
  have hp00 : (p0Q 0 : ℝ) = 1 / 2 := by norm_num [p0Q]
  have hp01 : (p0Q 1 : ℝ) = 1 / 8 := by norm_num [p0Q]
  rw [hp00, hp01]
  nlinarith

/-- Existence of an optimal dual vector for `unnormInstance a T K` via Slater's condition. -/
lemma unnormInstance_exists_optimal_dual {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 1 ≤ a j) (T K : ℕ) :
    ∃ lam : OtherAction (unnormInstance a T K) → ℝ,
      (∀ j, 0 ≤ lam j) ∧ (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red := by
  refine (unnormInstance a T K).strong_duality_of_slater (slaterPolicy a T K)
    (slaterPolicy_bounds a T K) ?_
  intro j
  have hA : (1 : ℝ) ≤ (totalWeight a : ℝ) := by exact_mod_cast totalWeight_pos hk ha
  have hcase : j = lastAction ∨ ∃ j' : Fin k, j = auxAction j' := by
    have h := (otherActionEquiv a T K).apply_symm_apply j
    cases hx : (otherActionEquiv a T K).symm j with
    | none => left; rw [← h, hx]; rfl
    | some j' => right; exact ⟨j', by rw [← h, hx]; rfl⟩
  rcases hcase with rfl | ⟨j', rfl⟩
  · linarith [slater_slack_last hk ha T K]
  · linarith [slater_slack_aux hk ha T K j']

/-- Reference dual vector `λ̄ = (a_1, ..., a_k, 0)`. -/
def lamBar {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) : OtherAction (unnormInstance a T K) → ℝ :=
  fun j =>
    match (otherActionEquiv a T K).symm j with
    | some j' => (a j' : ℝ)
    | none => 0

lemma lamBar_aux {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) (j : Fin k) :
    lamBar a T K (auxAction j) = (a j : ℝ) := by
  unfold lamBar
  have h : (otherActionEquiv a T K).symm (auxAction j) = some j :=
    (otherActionEquiv a T K).symm_apply_apply (some j)
  rw [h]

lemma lamBar_last {k : ℕ} (a : Fin k → ℕ) (T K : ℕ) :
    lamBar a T K lastAction = 0 := by
  unfold lamBar
  have h : (otherActionEquiv a T K).symm lastAction = none :=
    (otherActionEquiv a T K).symm_apply_apply none
  rw [h]

lemma lamBar_nonneg {k : ℕ} (a : Fin k → ℕ) (T K : ℕ)
    (j : OtherAction (unnormInstance a T K)) : 0 ≤ lamBar a T K j := by
  unfold lamBar
  cases (otherActionEquiv a T K).symm j with
  | none => exact le_rfl
  | some j' => exact Nat.cast_nonneg _

/-- Pointwise bound for Lemma 2: `(w_0(θ; λ̄))_+ - s_0(θ_0) φ^slater_0(θ) ≤ 10300 k A^2`. -/
lemma lamBar_pointwise_bound {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    (t0 : Fin 5) (v : Fin k → Fin 5) :
    max ((unnormInstance a T K).virtualValue (lamBar a T K) ((profileEquiv a T K).symm (t0, v))) 0 -
      ((unnormInstance a T K).senderPayoff 0 ((profileEquiv a T K).symm (t0, v) 0) : ℝ) *
        slaterPolicy a T K ((profileEquiv a T K).symm (t0, v)) ≤
      10300 * (k : ℝ) * (totalWeight a : ℝ) ^ 2 := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hTR : (T : ℝ) ≤ (A : ℝ) := by exact_mod_cast hT
  have heps_pos : (0 : ℝ) < (epsQ k : ℝ) := by exact_mod_cast epsQ_pos k
  have heps_le : (epsQ k : ℝ) ≤ 1 / 8000 := epsQ_le_real hk
  have hB_pos : (0 : ℝ) < (BanchorQ k A K : ℝ) := by exact_mod_cast BanchorQ_pos hk hK1
  have hM_eq : (MQ k A : ℝ) = (10 ^ 9 : ℝ) * (k : ℝ) ^ 2 * (A : ℝ) ^ 4 := by
    unfold MQ; rw [kPos_eq hk, APos_eq hA]; push_cast; rfl
  have hM_ge : (10 ^ 9 : ℝ) * (k : ℝ) * (A : ℝ) ^ 2 ≤ (MQ k A : ℝ) := by
    rw [hM_eq]
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hA2 : (A : ℝ) ^ 2 ≤ (A : ℝ) ^ 4 := by
      have : (1 : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hkA2 : 0 ≤ (k : ℝ) * (A : ℝ) ^ 2 := by positivity
    nlinarith
  have hM_nn : (0 : ℝ) ≤ (MQ k A : ℝ) := by
    have : 0 ≤ (10 ^ 9 : ℝ) * (k : ℝ) * (A : ℝ) ^ 2 := by positivity
    linarith
  have hsum_a : ∑ j : Fin k, (a j : ℝ) = (A : ℝ) := by
    unfold A totalWeight; push_cast; rfl
  rw [unnormInstance_virtualValue, unnormInstance_s0, slaterPolicy_symm, lamBar_last, zero_mul, add_zero]
  simp_rw [lamBar_aux]
  change max ((s0Q k A T t0 : ℝ) +
      ∑ j : Fin k, (a j : ℝ) * ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ))) 0 -
      (s0Q k A T t0 : ℝ) * (if (t0 = 0 ∨ t0 = 1) ∧ isNon2 v then 1 else 0) ≤
      10300 * (k : ℝ) * (A : ℝ) ^ 2
  -- Useful upper bounds on a_j * (r0 - rAux)
  have hterm_non2 : ∀ (t0' : Fin 5) (j : Fin k), v j ≠ 4 →
      (a j : ℝ) * ((r0Q k A K t0' : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) ≤
        (a j : ℝ) * (if t0' = 1 then 10000 * (k : ℝ) * (A : ℝ) + 1 else 10000 * (k : ℝ) * (A : ℝ)) := by
    intro t0' j hvj
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hrAux_ge : -10000 * (k : ℝ) * (A : ℝ) ≤ (rAuxQ k A (a j) (v j) : ℝ) := by
      generalize hv : v j = t at hvj ⊢
      fin_cases t
      · unfold rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; linarith
      · unfold rAuxQ; rw [APos_eq hA]; push_cast; nlinarith only [hkR, hAR]
      · unfold rAuxQ; push_cast; nlinarith only [hkR, hAR]
      · unfold rAuxQ; push_cast; nlinarith only [hkR, hAR]
      · exact absurd rfl hvj
    fin_cases t0' <;> (try simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]) <;> unfold r0Q <;>
      (try rw [APos_eq hA]) <;> push_cast <;> linarith
  have hterm_type2 : ∀ (t0' : Fin 5) (j : Fin k), v j = 4 →
      (a j : ℝ) * ((r0Q k A K t0' : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) =
        (a j : ℝ) * (r0Q k A K t0' : ℝ) - (MQ k A : ℝ) := by
    intro t0' j hvj
    rw [hvj]
    unfold rAuxQ
    push_cast
    have haj_ne : (a j : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (ha j))
    field_simp [haj_ne]
  have hsum_bound_any : ∀ (t0' : Fin 5) (S : Finset (Fin k)),
      (∀ j ∈ S, v j = 4) →
      ∑ j : Fin k, (a j : ℝ) * ((r0Q k A K t0' : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) ≤
        (A : ℝ) * (if t0' = 1 then 10000 * (k : ℝ) * (A : ℝ) + 1 else 10000 * (k : ℝ) * (A : ℝ)) -
        (S.card : ℝ) * (MQ k A : ℝ) := by
    intro t0' S hS
    have hpt : ∀ j : Fin k,
        (a j : ℝ) * ((r0Q k A K t0' : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) ≤
        (a j : ℝ) * (if t0' = 1 then 10000 * (k : ℝ) * (A : ℝ) + 1 else 10000 * (k : ℝ) * (A : ℝ)) -
        (if j ∈ S then (MQ k A : ℝ) else 0) := by
      intro j
      by_cases hjS : j ∈ S
      · simp only [hjS, ↓reduceIte]
        rw [hterm_type2 t0' j (hS j hjS)]
        have hr0_le : (r0Q k A K t0' : ℝ) ≤
            (if t0' = 1 then 10000 * (k : ℝ) * (A : ℝ) + 1 else 10000 * (k : ℝ) * (A : ℝ)) := by
          fin_cases t0' <;> (try simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]) <;> unfold r0Q <;>
            (try rw [APos_eq hA]) <;> push_cast <;> nlinarith only [hkR, hAR, heps_le, hB_pos]
        have := mul_le_mul_of_nonneg_left hr0_le (Nat.cast_nonneg (a j))
        linarith
      · simp only [hjS, ↓reduceIte, sub_zero]
        by_cases hvj : v j = 4
        · rw [hterm_type2 t0' j hvj]
          have hr0_le : (r0Q k A K t0' : ℝ) ≤
              (if t0' = 1 then 10000 * (k : ℝ) * (A : ℝ) + 1 else 10000 * (k : ℝ) * (A : ℝ)) := by
            fin_cases t0' <;> (try simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]) <;> unfold r0Q <;>
              (try rw [APos_eq hA]) <;> push_cast <;> nlinarith only [hkR, hAR, heps_le, hB_pos]
          have := mul_le_mul_of_nonneg_left hr0_le (Nat.cast_nonneg (a j))
          linarith
        · exact hterm_non2 t0' j hvj
    calc ∑ j : Fin k, (a j : ℝ) * ((r0Q k A K t0' : ℝ) - (rAuxQ k A (a j) (v j) : ℝ))
        ≤ ∑ j : Fin k, ((a j : ℝ) * (if t0' = 1 then 10000 * (k : ℝ) * (A : ℝ) + 1
            else 10000 * (k : ℝ) * (A : ℝ)) - (if j ∈ S then (MQ k A : ℝ) else 0)) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (∑ j : Fin k, (a j : ℝ)) * (if t0' = 1 then 10000 * (k : ℝ) * (A : ℝ) + 1
            else 10000 * (k : ℝ) * (A : ℝ)) - (S.card : ℝ) * (MQ k A : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ = (A : ℝ) * (if t0' = 1 then 10000 * (k : ℝ) * (A : ℝ) + 1
            else 10000 * (k : ℝ) * (A : ℝ)) - (S.card : ℝ) * (MQ k A : ℝ) := by rw [hsum_a]
  have h10300_nn : (0 : ℝ) ≤ 10300 * (k : ℝ) * (A : ℝ) ^ 2 := by positivity
  -- Case split on t0 : Fin 5
  fin_cases t0
  · -- t0 = 0 (pin)
    by_cases hnon2 : isNon2 v
    · simp only [Fin.isValue, Fin.zero_eta, true_or, hnon2, and_self, ↓reduceIte, mul_one]
      have hsum := hsum_bound_any 0 ∅ (by simp)
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.card_empty, Nat.cast_zero,
        zero_mul, sub_zero] at hsum
      have hs0 : (s0Q k A T 0 : ℝ) = (MQ k A : ℝ) := rfl
      rw [hs0]
      have hmax : max ((MQ k A : ℝ) + ∑ j : Fin k, (a j : ℝ) *
          ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ))) 0 ≤
          (MQ k A : ℝ) + 10000 * (k : ℝ) * (A : ℝ) ^ 2 := by
        refine max_le (by nlinarith only [hsum]) (by nlinarith only [hM_nn, h10300_nn])
      linarith
    · simp only [Fin.isValue, Fin.zero_eta, true_or, hnon2, and_false, ↓reduceIte, mul_zero, sub_zero]
      have h2set : (Finset.univ.filter fun j : Fin k => v j = 4).Nonempty := by
        unfold isNon2 at hnon2; push Not at hnon2
        rcases hnon2 with ⟨j₀, hj₀⟩
        exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
      let S2 := Finset.univ.filter fun j : Fin k => v j = 4
      have hcard : 1 ≤ S2.card := Finset.card_pos.mpr h2set
      have hsum := hsum_bound_any 0 S2 (fun j hj => (Finset.mem_filter.mp hj).2)
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hsum
      have hs0 : (s0Q k A T 0 : ℝ) = (MQ k A : ℝ) := rfl
      rw [hs0]
      have hcardR : (1 : ℝ) ≤ (S2.card : ℝ) := by exact_mod_cast hcard
      refine max_le ?_ h10300_nn
      nlinarith only [hsum, hcardR, hM_nn, hkR, hAR]
  · -- t0 = 1 (normal+)
    by_cases hnon2 : isNon2 v
    · simp only [Fin.isValue, Fin.mk_one, or_true, hnon2, and_self, ↓reduceIte, mul_one]
      have hsum := hsum_bound_any 1 ∅ (by simp)
      simp only [Fin.isValue, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero] at hsum
      have hs0_pos : 0 < (s0Q k A T 1 : ℝ) := by unfold s0Q; push_cast; linarith
      refine sub_le_iff_le_add.mpr (max_le (by nlinarith only [hsum, hkR, hAR]) (by linarith))
    · simp only [Fin.isValue, Fin.mk_one, or_true, hnon2, and_false, ↓reduceIte, mul_zero, sub_zero]
      unfold isNon2 at hnon2; push Not at hnon2
      rcases hnon2 with ⟨j₀, hj₀⟩
      have hsum := hsum_bound_any 1 {j₀} (by simp [hj₀])
      simp only [Fin.isValue, ↓reduceIte, Finset.card_singleton, Nat.cast_one, one_mul] at hsum
      have hs0_le : (s0Q k A T 1 : ℝ) ≤ (A : ℝ) + 1 := by unfold s0Q; push_cast; linarith
      refine max_le ?_ h10300_nn
      nlinarith only [hsum, hs0_le, hM_ge, hkR, hAR]
  · -- t0 = 2 (normal-)
    change max ((s0Q k A T 2 : ℝ) +
        ∑ j : Fin k, (a j : ℝ) * ((r0Q k A K 2 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ))) 0 -
        (s0Q k A T 2 : ℝ) * (if ((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) ∧ isNon2 v then 1 else 0) ≤
        10300 * (k : ℝ) * (A : ℝ) ^ 2
    have hnot : ¬ ((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) := by decide
    simp only [hnot, false_and, ↓reduceIte, mul_zero, sub_zero]
    have hsum := hsum_bound_any 2 ∅ (by simp)
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.card_empty, Nat.cast_zero,
      zero_mul, sub_zero] at hsum
    have hs0_le : (s0Q k A T 2 : ℝ) ≤ 300 * (A : ℝ) ^ 2 := by
      unfold s0Q; rw [APos_eq hA]; push_cast; nlinarith only [hAR, hTR, heps_pos]
    refine max_le ?_ h10300_nn
    nlinarith only [hsum, hs0_le, hkR, hAR]
  · -- t0 = 3 (anchor)
    change max ((s0Q k A T 3 : ℝ) +
        ∑ j : Fin k, (a j : ℝ) * ((r0Q k A K 3 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ))) 0 -
        (s0Q k A T 3 : ℝ) * (if ((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) ∧ isNon2 v then 1 else 0) ≤
        10300 * (k : ℝ) * (A : ℝ) ^ 2
    have hnot : ¬ ((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) := by decide
    simp only [hnot, false_and, ↓reduceIte, mul_zero, sub_zero]
    have hsum := hsum_bound_any 3 ∅ (by simp)
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.card_empty, Nat.cast_zero,
      zero_mul, sub_zero] at hsum
    have hs0_le : (s0Q k A T 3 : ℝ) = 300 * (A : ℝ) ^ 2 := by
      unfold s0Q; rw [APos_eq hA]; push_cast; rfl
    refine max_le ?_ h10300_nn
    nlinarith only [hsum, hs0_le, hkR, hAR]
  · -- t0 = 4 (probe)
    change max ((s0Q k A T 4 : ℝ) +
        ∑ j : Fin k, (a j : ℝ) * ((r0Q k A K 4 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ))) 0 -
        (s0Q k A T 4 : ℝ) * (if ((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 1) ∧ isNon2 v then 1 else 0) ≤
        10300 * (k : ℝ) * (A : ℝ) ^ 2
    have hnot : ¬ ((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 1) := by decide
    simp only [hnot, false_and, ↓reduceIte, mul_zero, sub_zero]
    have hsum := hsum_bound_any 4 ∅ (by simp)
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.card_empty, Nat.cast_zero,
      zero_mul, sub_zero] at hsum
    have hs0_le : (s0Q k A T 4 : ℝ) ≤ 1 := by
      unfold s0Q; rw [APos_eq hA]; push_cast
      rw [div_le_one (by positivity)]; linarith
    refine max_le ?_ h10300_nn
    nlinarith only [hsum, hs0_le, hkR, hAR]

/-- Lemma 2 (A Priori Dual Bounds): Every optimal dual `λ*` of `(D-LP)` for `unnormInstance a T K`
satisfies `∑_{j=1}^k λ*_j < 21 k A` and `λ*_{k+1} ≤ 1030 k A`. -/
lemma dual_apriori_bounds {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    {lam : OtherAction (unnormInstance a T K) → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_opt : (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red) :
    (∑ j : Fin k, lam (auxAction j)) < 21 * (k : ℝ) * (totalWeight a : ℝ) ∧
    lam lastAction ≤ 1030 * (k : ℝ) * (totalWeight a : ℝ) := by
  let I := unnormInstance a T K
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  -- `dualObj lam ≤ dualObj lamBar` via optimal primal + weak duality
  obtain ⟨φ, hφ_opt⟩ := I.exists_isOptimal
  have hred := I.reduction_opt_eq (by change 2 ≤ k + 2; omega)
    (unnormInstance_s0_pos hk ha T K)
    (fun j hj t => by
      dsimp only [I, unnormInstance]
      have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      simp [hj0])
  have hφ0 := hred.2 φ hφ_opt
  have hle_bar : I.dualObj lam ≤ I.dualObj (lamBar a T K) := by
    rw [hlam_opt, ← hφ0.2]
    exact I.weak_duality (lamBar_nonneg a T K) hφ0.1
  -- Lower bound `dualObj lam - reducedUtility slater` via Lagrangian at `slaterPolicy`
  have hlag := I.sum_virtualValue_eq lam (slaterPolicy a T K)
  have hpt_le : ∑ θ : Profile I, I.priorProb θ * slaterPolicy a T K θ * I.virtualValue lam θ ≤
      I.dualObj lam := by
    unfold PersuasionInstance.dualObj
    refine Finset.sum_le_sum fun θ _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (I.priorProb_nonneg θ)
    rcases le_total 0 (I.virtualValue lam θ) with hw | hw
    · rw [max_eq_left hw]; exact mul_le_of_le_one_left hw (slaterPolicy_bounds a T K θ).2
    · rw [max_eq_right hw]; exact mul_nonpos_of_nonneg_of_nonpos (slaterPolicy_bounds a T K θ).1 hw
  have hslack_lb :
      500 * (A : ℝ) * (∑ j : Fin k, lam (auxAction j)) + 10 * (A : ℝ) * lam lastAction ≤
      ∑ j : OtherAction I, lam j *
        (∑ θ : Profile I, I.priorProb θ * slaterPolicy a T K θ *
          ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))) := by
    rw [sum_otherAction, Finset.mul_sum]
    have haux_le : ∑ j : Fin k, 500 * (A : ℝ) * lam (auxAction j) ≤
        ∑ j : Fin k, lam (auxAction j) *
          (∑ θ : Profile I, I.priorProb θ * slaterPolicy a T K θ *
            ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff (auxAction j).1 (θ (auxAction j).1) : ℝ))) :=
      Finset.sum_le_sum fun j _ => by
        rw [mul_comm (500 * (A : ℝ))]
        exact mul_le_mul_of_nonneg_left (le_of_lt (slater_slack_aux hk ha T K j)) (hlam_nn _)
    have hlast_le : 10 * (A : ℝ) * lam lastAction ≤
        lam lastAction *
          (∑ θ : Profile I, I.priorProb θ * slaterPolicy a T K θ *
            ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff lastAction.1 (θ lastAction.1) : ℝ))) := by
      rw [mul_comm (10 * (A : ℝ))]
      exact mul_le_mul_of_nonneg_left (le_of_lt (slater_slack_last hk ha T K)) (hlam_nn _)
    linarith
  -- Upper bound `dualObj lamBar - reducedUtility slater ≤ 10300 k A^2`
  have hbar_ub : I.dualObj (lamBar a T K) - I.reducedUtility (slaterPolicy a T K) ≤
      10300 * (k : ℝ) * (A : ℝ) ^ 2 := by
    unfold PersuasionInstance.dualObj PersuasionInstance.reducedUtility
    rw [← Finset.sum_sub_distrib]
    have hle_sum :
        ∑ θ : Profile I,
          (I.priorProb θ * max (I.virtualValue (lamBar a T K) θ) 0 -
           I.priorProb θ * slaterPolicy a T K θ * (I.senderPayoff 0 (θ 0) : ℝ)) ≤
        ∑ θ : Profile I, I.priorProb θ * (10300 * (k : ℝ) * (A : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun θ _ => ?_
      have hpt : max (I.virtualValue (lamBar a T K) θ) 0 -
          (I.senderPayoff 0 (θ 0) : ℝ) * slaterPolicy a T K θ ≤
          10300 * (k : ℝ) * (A : ℝ) ^ 2 := by
        obtain ⟨⟨t0, v⟩, rfl⟩ := (profileEquiv a T K).symm.surjective θ
        exact lamBar_pointwise_bound hk ha hT hK1 hK2 t0 v
      have hrew : I.priorProb θ * max (I.virtualValue (lamBar a T K) θ) 0 -
          I.priorProb θ * slaterPolicy a T K θ * (I.senderPayoff 0 (θ 0) : ℝ) =
          I.priorProb θ * (max (I.virtualValue (lamBar a T K) θ) 0 -
            (I.senderPayoff 0 (θ 0) : ℝ) * slaterPolicy a T K θ) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hpt (I.priorProb_nonneg θ)
    have hsum1 : ∑ θ : Profile I, I.priorProb θ * (10300 * (k : ℝ) * (A : ℝ) ^ 2) =
        10300 * (k : ℝ) * (A : ℝ) ^ 2 := by
      rw [← Finset.sum_mul, I.sum_priorProb, one_mul]
    linarith
  have hcomb : 500 * (A : ℝ) * (∑ j : Fin k, lam (auxAction j)) + 10 * (A : ℝ) * lam lastAction ≤
      10300 * (k : ℝ) * (A : ℝ) ^ 2 := by linarith
  have hsum_nn : 0 ≤ ∑ j : Fin k, lam (auxAction j) := Finset.sum_nonneg fun j _ => hlam_nn _
  have hlast_nn : 0 ≤ lam lastAction := hlam_nn lastAction
  constructor
  · nlinarith
  · nlinarith

/-! ## Section 6: Lemma 3 (Dual Pinning Lemma) -/

/-- Pinning error parameter `E_pin = 210000 k^2 A^2`. -/
def EpinR (k A : ℕ) : ℝ := 210000 * (k : ℝ) ^ 2 * (A : ℝ) ^ 2

/-- Bound (1) from Lemma 3: on `C_j = {t0 = 0, v j = 4, ∀ ℓ ≠ j, v ℓ ≠ 4}`,
all non-`M` terms in `w_0` have magnitude `< E_pin`. -/
lemma virtualValue_pin_single_type2 {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    {lam : OtherAction (unnormInstance a T K) → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_opt : (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red)
    (j : Fin k) {v : Fin k → Fin 5} (hvj : v j = 4) (hv_other : ∀ ℓ, ℓ ≠ j → v ℓ ≠ 4) :
    |(unnormInstance a T K).virtualValue lam ((profileEquiv a T K).symm (0, v)) -
      (MQ k (totalWeight a) : ℝ) * (1 - lam (auxAction j) / (a j : ℝ))| <
      EpinR k (totalWeight a) := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have heps_pos : (0 : ℝ) < (epsQ k : ℝ) := by exact_mod_cast epsQ_pos k
  have heps_le : (epsQ k : ℝ) ≤ 1 / 8000 := epsQ_le_real hk
  have hbd := dual_apriori_bounds hk ha hT hK1 hK2 hlam_nn hlam_opt
  rw [unnormInstance_virtualValue]
  have hlast0 : (r0Q k A K 0 : ℝ) - (rLastQ k A : ℝ) = 0 := by unfold r0Q rLastQ; ring
  rw [hlast0, mul_zero, add_zero]
  have hs0 : (s0Q k A T 0 : ℝ) = (MQ k A : ℝ) := rfl
  rw [hs0]
  rw [← Finset.add_sum_erase Finset.univ
    (fun ℓ : Fin k => lam (auxAction ℓ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ)))
    (Finset.mem_univ j)]
  have hj_term : lam (auxAction j) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) =
      lam (auxAction j) * (-100 * (A : ℝ) + (epsQ k : ℝ)) -
      (MQ k A : ℝ) * (lam (auxAction j) / (a j : ℝ)) := by
    rw [hvj]; unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; ring
  have hdiff :
      (MQ k A : ℝ) +
        (lam (auxAction j) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) +
         ∑ ℓ ∈ Finset.univ.erase j,
           lam (auxAction ℓ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ))) -
        (MQ k A : ℝ) * (1 - lam (auxAction j) / (a j : ℝ)) =
      lam (auxAction j) * (-100 * (A : ℝ) + (epsQ k : ℝ)) +
      ∑ ℓ ∈ Finset.univ.erase j,
        lam (auxAction ℓ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ)) := by
    rw [hj_term]; ring
  rw [hdiff]
  have hj_abs : |lam (auxAction j) * (-100 * (A : ℝ) + (epsQ k : ℝ))| ≤
      10000 * (k : ℝ) * (A : ℝ) * lam (auxAction j) := by
    rw [abs_mul, abs_of_nonneg (hlam_nn _)]
    have h1 : |-100 * (A : ℝ) + (epsQ k : ℝ)| ≤ 10000 * (k : ℝ) * (A : ℝ) := by
      rw [abs_le]; constructor <;> nlinarith
    nlinarith [hlam_nn (auxAction j)]
  have hother_abs : ∀ ℓ ∈ (Finset.univ : Finset (Fin k)).erase j,
      |lam (auxAction ℓ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ))| ≤
        10000 * (k : ℝ) * (A : ℝ) * lam (auxAction ℓ) := by
    intro ℓ hℓ
    have hne : v ℓ ≠ 4 := hv_other ℓ (Finset.mem_erase.mp hℓ).1
    rw [abs_mul, abs_of_nonneg (hlam_nn _)]
    have h1 : |(r0Q k A K 0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ)| ≤ 10000 * (k : ℝ) * (A : ℝ) := by
      rw [abs_le]
      generalize hv : v ℓ = t at hne ⊢
      fin_cases t
      · unfold r0Q rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; constructor <;> nlinarith
      · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; constructor <;> nlinarith
      · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; constructor <;> nlinarith
      · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; constructor <;> nlinarith
      · exact absurd rfl hne
    nlinarith [hlam_nn (auxAction ℓ)]
  have hsum_abs :
      |lam (auxAction j) * (-100 * (A : ℝ) + (epsQ k : ℝ)) +
       ∑ ℓ ∈ Finset.univ.erase j,
         lam (auxAction ℓ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ))| ≤
      10000 * (k : ℝ) * (A : ℝ) * ∑ ℓ : Fin k, lam (auxAction ℓ) := by
    calc |lam (auxAction j) * (-100 * (A : ℝ) + (epsQ k : ℝ)) +
          ∑ ℓ ∈ Finset.univ.erase j,
            lam (auxAction ℓ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ))|
        ≤ |lam (auxAction j) * (-100 * (A : ℝ) + (epsQ k : ℝ))| +
          |∑ ℓ ∈ Finset.univ.erase j,
            lam (auxAction ℓ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ))| := abs_add_le _ _
      _ ≤ 10000 * (k : ℝ) * (A : ℝ) * lam (auxAction j) +
          ∑ ℓ ∈ Finset.univ.erase j,
            |lam (auxAction ℓ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ))| :=
          add_le_add hj_abs (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 10000 * (k : ℝ) * (A : ℝ) * lam (auxAction j) +
          ∑ ℓ ∈ Finset.univ.erase j, 10000 * (k : ℝ) * (A : ℝ) * lam (auxAction ℓ) :=
          add_le_add le_rfl (Finset.sum_le_sum hother_abs)
      _ = 10000 * (k : ℝ) * (A : ℝ) * ∑ ℓ : Fin k, lam (auxAction ℓ) := by
          rw [← Finset.mul_sum, ← mul_add,
            Finset.add_sum_erase Finset.univ (fun ℓ => lam (auxAction ℓ)) (Finset.mem_univ j)]
  have hlt : 10000 * (k : ℝ) * (A : ℝ) * ∑ ℓ : Fin k, lam (auxAction ℓ) < EpinR k A := by
    unfold EpinR
    have hbd1 : ∑ ℓ : Fin k, lam (auxAction ℓ) < 21 * (k : ℝ) * (A : ℝ) := hbd.1
    have hmul := mul_lt_mul_of_pos_left hbd1 (by positivity : (0 : ℝ) < 10000 * (k : ℝ) * (A : ℝ))
    linarith
  exact lt_of_le_of_lt hsum_abs hlt

/-- Lemma 3 (Step 1): `a_j (1 - E_pin / M) ≤ λ*_j` for all `j ∈ {1, ..., k}`. -/
lemma dual_pinning_lower {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    {lam : OtherAction (unnormInstance a T K) → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_opt : (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red)
    (j : Fin k) :
    (a j : ℝ) * (1 - EpinR k (totalWeight a) / (MQ k (totalWeight a) : ℝ)) ≤ lam (auxAction j) := by
  let I := unnormInstance a T K
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have haj_pos : (1 : ℝ) ≤ (a j : ℝ) := by exact_mod_cast ha j
  have haj_le : (a j : ℝ) ≤ (A : ℝ) := by exact_mod_cast a_le_totalWeight a j
  have hM_eq : (MQ k A : ℝ) = (10 ^ 9 : ℝ) * (k : ℝ) ^ 2 * (A : ℝ) ^ 4 := by
    unfold MQ; rw [kPos_eq hk, APos_eq hA]; push_cast; rfl
  have hM_pos : (0 : ℝ) < (MQ k A : ℝ) := by rw [hM_eq]; positivity
  have heps_le : (epsQ k : ℝ) ≤ 1 / 8000 := epsQ_le_real hk
  have hB_pos : (0 : ℝ) < (BanchorQ k A K : ℝ) := by exact_mod_cast BanchorQ_pos hk hK1
  by_contra hlt
  push Not at hlt
  -- Obtain an optimal reduced primal policy `φ₀`
  obtain ⟨φ, hφ_opt⟩ := I.exists_isOptimal
  have hred := I.reduction_opt_eq (by change 2 ≤ k + 2; omega)
    (unnormInstance_s0_pos hk ha T K)
    (fun i hi t => by
      dsimp only [I, unnormInstance]
      have hi0 : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [hi0])
  obtain ⟨hφ0_feas, hφ0_opt⟩ := hred.2 φ hφ_opt
  have hcs := I.complementary_slackness hlam_nn hlam_opt hφ0_feas hφ0_opt
  -- On C_j, virtualValue > 0, so φ 0 = 1
  have hφ_Cj : ∀ v : Fin k → Fin 5, v j = 4 → (∀ ℓ, ℓ ≠ j → v ℓ ≠ 4) →
      φ 0 ((profileEquiv a T K).symm (0, v)) = 1 := by
    intro v hvj hv_other
    apply hcs.1
    have habs := virtualValue_pin_single_type2 hk ha hT hK1 hK2 hlam_nn hlam_opt j hvj hv_other
    have hM_gt : EpinR k A < (MQ k A : ℝ) * (1 - lam (auxAction j) / (a j : ℝ)) := by
      have h1 : lam (auxAction j) / (a j : ℝ) < 1 - EpinR k A / (MQ k A : ℝ) := by
        rw [div_lt_iff₀ (by linarith)]
        linarith
      have h2 : EpinR k A / (MQ k A : ℝ) < 1 - lam (auxAction j) / (a j : ℝ) := by linarith
      rw [mul_comm]
      exact (div_lt_iff₀ hM_pos).mp h2
    linarith [(abs_lt.mp habs).1]
  -- Contradict primal feasibility of constraint `auxAction j`
  have hic := hφ0_feas.2 (auxAction j)
  rw [sum_profile_eq] at hic
  -- Split inner sum over v into `v j = 4` vs `v j ≠ 4`
  have hneg_type2 : ∀ (t0 : Fin 5) (v : Fin k → Fin 5), v j = 4 →
      (r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ) ≤ 1 - (MQ k A : ℝ) / (a j : ℝ) := by
    intro t0 v hvj
    rw [hvj]; unfold rAuxQ; push_cast
    have hr0_le : (r0Q k A K t0 : ℝ) ≤ 1 := by
      fin_cases t0 <;> unfold r0Q <;> (try rw [APos_eq hA]) <;> push_cast <;> linarith
    linarith
  have hM_div_gt : 1 < (MQ k A : ℝ) / (a j : ℝ) := by
    rw [one_lt_div (by linarith), hM_eq]
    have hA4 : (A : ℝ) ≤ (A : ℝ) ^ 4 := by
      have h3 : (1 : ℝ) ≤ (A : ℝ) ^ 3 := one_le_pow₀ hAR
      nlinarith only [hAR, h3]
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
    nlinarith only [haj_le, hA4, hk2, hAR]
  have hpt_ub : ∀ (t0 : Fin 5) (v : Fin k → Fin 5),
      I.priorProb ((profileEquiv a T K).symm (t0, v)) *
        φ 0 ((profileEquiv a T K).symm (t0, v)) *
        ((I.receiverPayoff 0 ((profileEquiv a T K).symm (t0, v) 0) : ℝ) -
         (I.receiverPayoff (auxAction j).1 ((profileEquiv a T K).symm (t0, v) (auxAction j).1) : ℝ)) ≤
      (if t0 = 0 ∧ v j = 4 ∧ (∀ ℓ, ℓ ≠ j → v ℓ ≠ 4) then
        (1 / 2 : ℝ) * probV k v * (-(MQ k A : ℝ) / (A : ℝ))
       else if v j ≠ 4 then
        I.priorProb ((profileEquiv a T K).symm (t0, v)) * (10001 * (k : ℝ) * (A : ℝ))
       else 0) := by
    intro t0 v
    rw [unnormInstance_r0]
    change I.priorProb ((profileEquiv a T K).symm (t0, v)) *
      φ 0 ((profileEquiv a T K).symm (t0, v)) *
      ((r0Q k A K t0 : ℝ) - ((unnormInstance a T K).receiverPayoff (auxIdx j)
        ((profileEquiv a T K).symm (t0, v) (auxIdx j)) : ℝ)) ≤ _
    rw [unnormInstance_rAux]
    by_cases hC : t0 = 0 ∧ v j = 4 ∧ (∀ ℓ, ℓ ≠ j → v ℓ ≠ 4)
    · rcases hC with ⟨rfl, hvj, hvo⟩
      have hcond : (0 : Fin 5) = 0 ∧ v j = 4 ∧ (∀ ℓ, ℓ ≠ j → v ℓ ≠ 4) := ⟨rfl, hvj, hvo⟩
      rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim)]
      rw [hφ_Cj v hvj hvo, mul_one, unnormInstance_priorProb]
      have hp0 : (p0Q 0 : ℝ) = 1 / 2 := by norm_num [p0Q]
      rw [hp0, hvj]
      have hdiff_le : (r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) 4 : ℝ) ≤ -(MQ k A : ℝ) / (A : ℝ) := by
        unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast
        have hdiv : (MQ k A : ℝ) / (A : ℝ) ≤ (MQ k A : ℝ) / (a j : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hM_pos) (by linarith) haj_le
        rw [neg_div]
        linarith
      change (1 / 2 : ℝ) * probV k v * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) 4 : ℝ)) ≤
        (1 / 2 : ℝ) * probV k v * (-(MQ k A : ℝ) / (A : ℝ))
      exact mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg (by norm_num) (probV_nonneg k v))
    · rw [ite_eq_right_iff.mpr (fun h => (hC h).elim)]
      by_cases hvj : v j = 4
      · simp only [hvj, ne_eq, not_true_eq_false, ↓reduceIte]
        have hle := hneg_type2 t0 v hvj
        rw [hvj] at hle
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (I.priorProb_nonneg _) (hφ0_feas.1 _).1) (by linarith)
      · simp only [hvj, ne_eq, not_false_eq_true, ↓reduceIte]
        have hdiff_le : (r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ) ≤ 10001 * (k : ℝ) * (A : ℝ) := by
          have hr0_le : (r0Q k A K t0 : ℝ) ≤ 1 := by
            fin_cases t0 <;> unfold r0Q <;> (try rw [APos_eq hA]) <;> push_cast <;> linarith
          have hrA_ge : -10000 * (k : ℝ) * (A : ℝ) ≤ (rAuxQ k A (a j) (v j) : ℝ) := by
            generalize hv : v j = t at hvj ⊢
            fin_cases t
            · unfold rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; linarith
            · unfold rAuxQ; rw [APos_eq hA]; push_cast; nlinarith
            · unfold rAuxQ; push_cast; nlinarith
            · unfold rAuxQ; push_cast; nlinarith
            · exact absurd rfl hvj
          nlinarith
        have h1 : I.priorProb ((profileEquiv a T K).symm (t0, v)) *
            φ 0 ((profileEquiv a T K).symm (t0, v)) ≤
            I.priorProb ((profileEquiv a T K).symm (t0, v)) :=
          mul_le_of_le_one_right (I.priorProb_nonneg _) (hφ0_feas.1 _).2
        calc I.priorProb ((profileEquiv a T K).symm (t0, v)) *
              φ 0 ((profileEquiv a T K).symm (t0, v)) *
              ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ))
            ≤ I.priorProb ((profileEquiv a T K).symm (t0, v)) *
              φ 0 ((profileEquiv a T K).symm (t0, v)) * (10001 * (k : ℝ) * (A : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg (I.priorProb_nonneg _) (hφ0_feas.1 _).1)
          _ ≤ I.priorProb ((profileEquiv a T K).symm (t0, v)) * (10001 * (k : ℝ) * (A : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
  have hub :
      ∑ t0 : Fin 5, ∑ v : Fin k → Fin 5,
        (if t0 = 0 ∧ v j = 4 ∧ (∀ ℓ, ℓ ≠ j → v ℓ ≠ 4) then
          (1 / 2 : ℝ) * probV k v * (-(MQ k A : ℝ) / (A : ℝ))
         else if v j ≠ 4 then
          I.priorProb ((profileEquiv a T K).symm (t0, v)) * (10001 * (k : ℝ) * (A : ℝ))
         else 0) ≤
      (1 / 2 : ℝ) * (qQ k : ℝ) * (1 - (qQ k : ℝ)) ^ (k - 1) * (-(MQ k A : ℝ) / (A : ℝ)) +
        10001 * (k : ℝ) * (A : ℝ) := by
    have hsplit : ∀ (t0 : Fin 5) (v : Fin k → Fin 5),
        (if t0 = 0 ∧ v j = 4 ∧ (∀ ℓ, ℓ ≠ j → v ℓ ≠ 4) then
          (1 / 2 : ℝ) * probV k v * (-(MQ k A : ℝ) / (A : ℝ))
         else if v j ≠ 4 then
          I.priorProb ((profileEquiv a T K).symm (t0, v)) * (10001 * (k : ℝ) * (A : ℝ))
         else 0) ≤
        (if t0 = 0 ∧ v j = 4 ∧ (∀ ℓ, ℓ ≠ j → v ℓ ≠ 4) then
          (1 / 2 : ℝ) * probV k v * (-(MQ k A : ℝ) / (A : ℝ))
         else 0) +
        I.priorProb ((profileEquiv a T K).symm (t0, v)) * (10001 * (k : ℝ) * (A : ℝ)) := by
      intro t0 v
      have hpnn : 0 ≤ I.priorProb ((profileEquiv a T K).symm (t0, v)) * (10001 * (k : ℝ) * (A : ℝ)) :=
        mul_nonneg (I.priorProb_nonneg _) (by positivity)
      split_ifs <;> linarith
    calc ∑ t0 : Fin 5, ∑ v : Fin k → Fin 5,
          (if t0 = 0 ∧ v j = 4 ∧ (∀ ℓ, ℓ ≠ j → v ℓ ≠ 4) then
            (1 / 2 : ℝ) * probV k v * (-(MQ k A : ℝ) / (A : ℝ))
           else if v j ≠ 4 then
            I.priorProb ((profileEquiv a T K).symm (t0, v)) * (10001 * (k : ℝ) * (A : ℝ))
           else 0)
        ≤ ∑ t0 : Fin 5, ∑ v : Fin k → Fin 5,
            ((if t0 = 0 ∧ v j = 4 ∧ (∀ ℓ, ℓ ≠ j → v ℓ ≠ 4) then
              (1 / 2 : ℝ) * probV k v * (-(MQ k A : ℝ) / (A : ℝ))
             else 0) +
            I.priorProb ((profileEquiv a T K).symm (t0, v)) * (10001 * (k : ℝ) * (A : ℝ))) :=
          Finset.sum_le_sum fun t0 _ => Finset.sum_le_sum fun v _ => hsplit t0 v
      _ = (∑ t0 : Fin 5, ∑ v : Fin k → Fin 5,
            if t0 = 0 ∧ v j = 4 ∧ (∀ ℓ, ℓ ≠ j → v ℓ ≠ 4) then
              (1 / 2 : ℝ) * probV k v * (-(MQ k A : ℝ) / (A : ℝ))
            else 0) +
          (∑ t0 : Fin 5, ∑ v : Fin k → Fin 5,
            I.priorProb ((profileEquiv a T K).symm (t0, v)) * (10001 * (k : ℝ) * (A : ℝ))) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (1 / 2 : ℝ) * (qQ k : ℝ) * (1 - (qQ k : ℝ)) ^ (k - 1) * (-(MQ k A : ℝ) / (A : ℝ)) +
          10001 * (k : ℝ) * (A : ℝ) := by
          congr 1
          · rw [Fin.sum_univ_five]
            simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, ↓reduceIte,
              Finset.sum_const_zero, add_zero]
            rw [← Finset.sum_filter]
            have hfact : ∀ v : Fin k → Fin 5,
                (1 / 2 : ℝ) * probV k v * (-(MQ k A : ℝ) / (A : ℝ)) =
                probV k v * ((1 / 2 : ℝ) * (-(MQ k A : ℝ) / (A : ℝ))) := fun _ => by ring
            simp_rw [hfact]
            rw [← Finset.sum_mul, sum_probV_single_type2]
            ring
          · rw [← sum_profile_eq a T K (fun θ => I.priorProb θ * (10001 * (k : ℝ) * (A : ℝ))),
              ← Finset.sum_mul, I.sum_priorProb, one_mul]
  have htotal : 0 ≤ (1 / 2 : ℝ) * (qQ k : ℝ) * (1 - (qQ k : ℝ)) ^ (k - 1) * (-(MQ k A : ℝ) / (A : ℝ)) +
      10001 * (k : ℝ) * (A : ℝ) :=
    le_trans hic (le_trans (Finset.sum_le_sum fun t0 _ => Finset.sum_le_sum fun v _ => hpt_ub t0 v) hub)
  have hq_eq : (qQ k : ℝ) = 1 / (8 * (k : ℝ)) := by unfold qQ; rw [kPos_eq hk]; push_cast; rfl
  have hpow := one_sub_q_pow_pred_ge hk
  have hterm_neg : (1 / 2 : ℝ) * (qQ k : ℝ) * (1 - (qQ k : ℝ)) ^ (k - 1) * (-(MQ k A : ℝ) / (A : ℝ)) ≤
      -(7 / 128 : ℝ) * (10 ^ 9 : ℝ) * (k : ℝ) * (A : ℝ) ^ 3 := by
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hA_ne : (A : ℝ) ≠ 0 := by linarith
    have hsimp : (1 / 2 : ℝ) * (qQ k : ℝ) * (1 - (qQ k : ℝ)) ^ (k - 1) * (-(MQ k A : ℝ) / (A : ℝ)) =
        -(1 / 16 : ℝ) * (1 - (qQ k : ℝ)) ^ (k - 1) * ((10 ^ 9 : ℝ) * (k : ℝ) * (A : ℝ) ^ 3) := by
      rw [hM_eq]
      calc (1 / 2 : ℝ) * (qQ k : ℝ) * (1 - (qQ k : ℝ)) ^ (k - 1) *
              (-((10 ^ 9 : ℝ) * (k : ℝ) ^ 2 * (A : ℝ) ^ 4) / (A : ℝ))
          = (1 / 2 : ℝ) * (1 / (8 * (k : ℝ))) * (1 - (qQ k : ℝ)) ^ (k - 1) *
              (-((10 ^ 9 : ℝ) * (k : ℝ) ^ 2 * (A : ℝ) ^ 4) / (A : ℝ)) := by rw [hq_eq]
        _ = -(1 / 16 : ℝ) * (1 - (qQ k : ℝ)) ^ (k - 1) * ((10 ^ 9 : ℝ) * (k : ℝ) * (A : ℝ) ^ 3) := by
              field_simp [hk_ne, hA_ne]; ring
    rw [hsimp]
    have hpos : 0 ≤ (10 ^ 9 : ℝ) * (k : ℝ) * (A : ℝ) ^ 3 := by positivity
    nlinarith only [hpow, hpos]
  have hA3 : (A : ℝ) ≤ (A : ℝ) ^ 3 := by
    have h2 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ hAR
    nlinarith only [hAR, h2]
  have hkA3 : (k : ℝ) * (A : ℝ) ≤ (k : ℝ) * (A : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left hA3 (by positivity)
  have hkA_pos : 0 < (k : ℝ) * (A : ℝ) := by positivity
  linarith

/-- Lemma 3 (Step 2): Whenever `t0 ≠ 0` and some `v j = 4`, `w_0((t0, v); λ*) < 0`. -/
lemma virtualValue_neg_of_nonpin_type2 {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    {lam : OtherAction (unnormInstance a T K) → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_opt : (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red)
    {t0 : Fin 5} (ht0 : t0 ≠ 0) {v : Fin k → Fin 5} (j : Fin k) (hvj : v j = 4) :
    (unnormInstance a T K).virtualValue lam ((profileEquiv a T K).symm (t0, v)) < 0 := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hTR : (T : ℝ) ≤ (A : ℝ) := by exact_mod_cast hT
  have heps_pos : (0 : ℝ) < (epsQ k : ℝ) := by exact_mod_cast epsQ_pos k
  have heps_le : (epsQ k : ℝ) ≤ 1 / 8000 := epsQ_le_real hk
  have hB_pos : (0 : ℝ) < (BanchorQ k A K : ℝ) := by exact_mod_cast BanchorQ_pos hk hK1
  have hbd := dual_apriori_bounds hk ha hT hK1 hK2 hlam_nn hlam_opt
  have hlow := dual_pinning_lower hk ha hT hK1 hK2 hlam_nn hlam_opt j
  have hM_eq : (MQ k A : ℝ) = (10 ^ 9 : ℝ) * (k : ℝ) ^ 2 * (A : ℝ) ^ 4 := by
    unfold MQ; rw [kPos_eq hk, APos_eq hA]; push_cast; rfl
  have hEdiv : EpinR k A / (MQ k A : ℝ) = 21 / (100000 * (A : ℝ) ^ 2) := by
    unfold EpinR; rw [hM_eq]
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hA_ne : (A : ℝ) ≠ 0 := by linarith
    field_simp [hk_ne, hA_ne]; ring
  have hlam_j_gt : (999 / 1000 : ℝ) * (a j : ℝ) < lam (auxAction j) := by
    rw [hEdiv] at hlow
    have h1 : (21 : ℝ) / (100000 * (A : ℝ) ^ 2) < 1 / 1000 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have haj_pos : (1 : ℝ) ≤ (a j : ℝ) := by exact_mod_cast ha j
    nlinarith
  have hM_div_gt : ∀ ℓ : Fin k, 1 < (MQ k A : ℝ) / (a ℓ : ℝ) := by
    intro ℓ
    have haℓ : (1 : ℝ) ≤ (a ℓ : ℝ) := by exact_mod_cast ha ℓ
    have haℓ_le : (a ℓ : ℝ) ≤ (A : ℝ) := by exact_mod_cast a_le_totalWeight a ℓ
    rw [one_lt_div (by linarith), hM_eq]
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hA4 : (A : ℝ) ≤ (A : ℝ) ^ 4 := by
      have : (1 : ℝ) ≤ (A : ℝ) ^ 3 := by nlinarith
      nlinarith
    nlinarith
  rw [unnormInstance_virtualValue]
  rw [← Finset.add_sum_erase Finset.univ
    (fun ℓ : Fin k => lam (auxAction ℓ) * ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ)))
    (Finset.mem_univ j)]
  have hother_le : ∑ ℓ ∈ (Finset.univ : Finset (Fin k)).erase j,
      lam (auxAction ℓ) * ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ)) ≤
      (10001 * (k : ℝ) * (A : ℝ)) * (21 * (k : ℝ) * (A : ℝ)) := by
    have hpt : ∀ ℓ ∈ (Finset.univ : Finset (Fin k)).erase j,
        lam (auxAction ℓ) * ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ)) ≤
        (10001 * (k : ℝ) * (A : ℝ)) * lam (auxAction ℓ) := by
      intro ℓ _
      rw [mul_comm (10001 * (k : ℝ) * (A : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (hlam_nn _)
      by_cases hvℓ : v ℓ = 4
      · rw [hvℓ]; unfold rAuxQ; push_cast
        have hr0_le : (r0Q k A K t0 : ℝ) ≤ 1 := by
          fin_cases t0 <;> unfold r0Q <;> (try rw [APos_eq hA]) <;> push_cast <;> linarith
        have hpos_kA : 0 ≤ 10001 * (k : ℝ) * (A : ℝ) := by positivity
        linarith [hM_div_gt ℓ]
      · have hr0_le : (r0Q k A K t0 : ℝ) ≤ 1 := by
          fin_cases t0 <;> unfold r0Q <;> (try rw [APos_eq hA]) <;> push_cast <;> linarith
        have hrA_ge : -10000 * (k : ℝ) * (A : ℝ) ≤ (rAuxQ k A (a ℓ) (v ℓ) : ℝ) := by
          generalize hv : v ℓ = t at hvℓ ⊢
          fin_cases t
          · unfold rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; linarith
          · unfold rAuxQ; rw [APos_eq hA]; push_cast; nlinarith only [hkR, hAR]
          · unfold rAuxQ; push_cast; nlinarith only [hkR, hAR]
          · unfold rAuxQ; push_cast; nlinarith only [hkR, hAR]
          · exact absurd rfl hvℓ
        nlinarith only [hr0_le, hrA_ge, hkR, hAR]
    calc ∑ ℓ ∈ Finset.univ.erase j,
            lam (auxAction ℓ) * ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ))
        ≤ ∑ ℓ ∈ Finset.univ.erase j, (10001 * (k : ℝ) * (A : ℝ)) * lam (auxAction ℓ) :=
          Finset.sum_le_sum hpt
      _ = (10001 * (k : ℝ) * (A : ℝ)) * ∑ ℓ ∈ Finset.univ.erase j, lam (auxAction ℓ) := by
          rw [← Finset.mul_sum]
      _ ≤ (10001 * (k : ℝ) * (A : ℝ)) * ∑ ℓ : Fin k, lam (auxAction ℓ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _)
            (fun ℓ _ _ => hlam_nn _)
      _ ≤ (10001 * (k : ℝ) * (A : ℝ)) * (21 * (k : ℝ) * (A : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hbd.1) (by positivity)
  have hj_le : lam (auxAction j) * ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) ≤
      21 * (k : ℝ) * (A : ℝ) - (999 / 1000 : ℝ) * (MQ k A : ℝ) := by
    rw [hvj]; unfold rAuxQ; push_cast
    have hr0_le : (r0Q k A K t0 : ℝ) ≤ 1 := by
      fin_cases t0 <;> unfold r0Q <;> (try rw [APos_eq hA]) <;> push_cast <;> linarith
    have hlam_j_le : lam (auxAction j) ≤ 21 * (k : ℝ) * (A : ℝ) :=
      le_trans (Finset.single_le_sum (fun ℓ _ => hlam_nn (auxAction ℓ)) (Finset.mem_univ j))
        (le_of_lt hbd.1)
    have hMterm : (999 / 1000 : ℝ) * (MQ k A : ℝ) ≤ lam (auxAction j) * ((MQ k A : ℝ) / (a j : ℝ)) := by
      have haj_pos : (0 : ℝ) < (a j : ℝ) := by exact_mod_cast ha j
      have hM_pos : (0 : ℝ) < (MQ k A : ℝ) := by rw [hM_eq]; positivity
      have hmul : (999 / 1000 : ℝ) * (a j : ℝ) * ((MQ k A : ℝ) / (a j : ℝ)) ≤
          lam (auxAction j) * ((MQ k A : ℝ) / (a j : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hlam_j_gt) (div_nonneg (le_of_lt hM_pos) (le_of_lt haj_pos))
      have hcancel : (999 / 1000 : ℝ) * (a j : ℝ) * ((MQ k A : ℝ) / (a j : ℝ)) =
          (999 / 1000 : ℝ) * (MQ k A : ℝ) := by
        have haj_ne : (a j : ℝ) ≠ 0 := ne_of_gt haj_pos
        field_simp [haj_ne]
      linarith
    have h1 : lam (auxAction j) * (r0Q k A K t0 : ℝ) ≤ 21 * (k : ℝ) * (A : ℝ) := by
      have := mul_le_mul_of_nonneg_left hr0_le (hlam_nn (auxAction j))
      linarith
    have hdist : lam (auxAction j) * ((r0Q k A K t0 : ℝ) - (MQ k A : ℝ) / (a j : ℝ)) =
        lam (auxAction j) * (r0Q k A K t0 : ℝ) - lam (auxAction j) * ((MQ k A : ℝ) / (a j : ℝ)) := by ring
    linarith
  have hs0_le : (s0Q k A T t0 : ℝ) ≤ 300 * (A : ℝ) ^ 2 := by
    fin_cases t0
    · exact absurd rfl ht0
    · unfold s0Q; push_cast; nlinarith only [hTR, hAR]
    · unfold s0Q; rw [APos_eq hA]; push_cast; nlinarith only [hTR, hAR, heps_pos]
    · unfold s0Q; rw [APos_eq hA]; push_cast; linarith
    · unfold s0Q; rw [APos_eq hA]; push_cast
      have hle1 : (epsQ k : ℝ) / (10000 * (A : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith only [hle1, hAR]
  have hlast_le : lam lastAction * ((r0Q k A K t0 : ℝ) - (rLastQ k A : ℝ)) ≤
      1030 * (k : ℝ) * (A : ℝ) * (101 * (A : ℝ)) := by
    have hr_le : (r0Q k A K t0 : ℝ) - (rLastQ k A : ℝ) ≤ 101 * (A : ℝ) := by
      fin_cases t0
      · exact absurd rfl ht0
      · unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; linarith
      · unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; linarith
      · unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; linarith
      · unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; linarith
    have h1 : lam lastAction * ((r0Q k A K t0 : ℝ) - (rLastQ k A : ℝ)) ≤
        lam lastAction * (101 * (A : ℝ)) :=
      mul_le_mul_of_nonneg_left hr_le (hlam_nn lastAction)
    have hbd2 : lam lastAction ≤ 1030 * (k : ℝ) * (A : ℝ) := hbd.2
    have h2 : lam lastAction * (101 * (A : ℝ)) ≤ 1030 * (k : ℝ) * (A : ℝ) * (101 * (A : ℝ)) :=
      mul_le_mul_of_nonneg_right hbd2 (by positivity)
    linarith
  have hk2A2 : (k : ℝ) ^ 2 * (A : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * (A : ℝ) ^ 4 := by
    have hA2 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ hAR
    have hnn : 0 ≤ (k : ℝ) ^ 2 * (A : ℝ) ^ 2 := by positivity
    nlinarith only [hA2, hnn]
  have hkA_le : (k : ℝ) * (A : ℝ) ≤ (k : ℝ) ^ 2 * (A : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) * (A : ℝ) := by nlinarith only [hkR, hAR]
    nlinarith only [h1]
  have hA2_le : (A : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * (A : ℝ) ^ 2 := by
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
    have hnn : 0 ≤ (A : ℝ) ^ 2 := by positivity
    nlinarith only [hk2, hnn]
  have hkA2_le : (k : ℝ) * (A : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * (A : ℝ) ^ 2 := by
    have hnn : 0 ≤ (k : ℝ) * (A : ℝ) ^ 2 := by positivity
    nlinarith only [hkR, hnn]
  have hpos_k2A2 : 0 < (k : ℝ) ^ 2 * (A : ℝ) ^ 2 := by positivity
  have h1 : (10001 * (k : ℝ) * (A : ℝ)) * (21 * (k : ℝ) * (A : ℝ)) =
      210021 * ((k : ℝ) ^ 2 * (A : ℝ) ^ 2) := by ring
  have h2 : 1030 * (k : ℝ) * (A : ℝ) * (101 * (A : ℝ)) =
      104030 * ((k : ℝ) * (A : ℝ) ^ 2) := by ring
  rw [h1] at hother_le
  rw [h2] at hlast_le
  rw [hM_eq] at hj_le
  linarith

/-- Helper for Lemma 3 (Step 3): if `λ*_j > a_j (1 + E_pin / M)`, then `w_0(t0, v; λ*) < 0`
whenever `v j = 4`. -/
lemma virtualValue_neg_of_lam_gt_type2 {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    {lam : OtherAction (unnormInstance a T K) → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_opt : (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red)
    (j : Fin k)
    (hgt : (a j : ℝ) * (1 + EpinR k (totalWeight a) / (MQ k (totalWeight a) : ℝ)) < lam (auxAction j))
    (t0 : Fin 5) (v : Fin k → Fin 5) (hvj : v j = 4) :
    (unnormInstance a T K).virtualValue lam ((profileEquiv a T K).symm (t0, v)) < 0 := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have haj_pos : (1 : ℝ) ≤ (a j : ℝ) := by exact_mod_cast ha j
  have heps_le : (epsQ k : ℝ) ≤ 1 / 8000 := epsQ_le_real hk
  have hbd := dual_apriori_bounds hk ha hT hK1 hK2 hlam_nn hlam_opt
  have hM_eq : (MQ k A : ℝ) = (10 ^ 9 : ℝ) * (k : ℝ) ^ 2 * (A : ℝ) ^ 4 := by
    unfold MQ; rw [kPos_eq hk, APos_eq hA]; push_cast; rfl
  have hM_pos : (0 : ℝ) < (MQ k A : ℝ) := by rw [hM_eq]; positivity
  by_cases ht0 : t0 = 0
  · subst ht0
    by_cases hother : ∀ ℓ, ℓ ≠ j → v ℓ ≠ 4
    · have habs := virtualValue_pin_single_type2 hk ha hT hK1 hK2 hlam_nn hlam_opt j hvj hother
      have hM_lt : (MQ k A : ℝ) * (1 - lam (auxAction j) / (a j : ℝ)) < -EpinR k A := by
        have h1 : 1 + EpinR k A / (MQ k A : ℝ) < lam (auxAction j) / (a j : ℝ) := by
          rw [lt_div_iff₀ (by linarith)]; linarith
        have h2 : 1 - lam (auxAction j) / (a j : ℝ) < -(EpinR k A / (MQ k A : ℝ)) := by linarith
        have h3 := mul_lt_mul_of_pos_left h2 hM_pos
        have hMne : (MQ k A : ℝ) ≠ 0 := ne_of_gt hM_pos
        have h4 : (MQ k A : ℝ) * -(EpinR k A / (MQ k A : ℝ)) = -EpinR k A := by
          field_simp [hMne]
        linarith
      linarith [(abs_lt.mp habs).2]
    · push Not at hother
      rcases hother with ⟨ℓ₀, hℓ₀_ne, hvℓ₀⟩
      rw [unnormInstance_virtualValue]
      have hlast0 : (r0Q k A K 0 : ℝ) - (rLastQ k A : ℝ) = 0 := by unfold r0Q rLastQ; ring
      rw [hlast0, mul_zero, add_zero]
      have hs0 : (s0Q k A T 0 : ℝ) = (MQ k A : ℝ) := rfl
      rw [hs0]
      have hlow_ℓ₀ := dual_pinning_lower hk ha hT hK1 hK2 hlam_nn hlam_opt ℓ₀
      have hEdiv : EpinR k A / (MQ k A : ℝ) = 21 / (100000 * (A : ℝ) ^ 2) := by
        unfold EpinR; rw [hM_eq]
        have hk_ne : (k : ℝ) ≠ 0 := by linarith
        have hA_ne : (A : ℝ) ≠ 0 := by linarith
        field_simp [hk_ne, hA_ne]; ring
      have hlam_ℓ₀_gt : (999 / 1000 : ℝ) * (a ℓ₀ : ℝ) < lam (auxAction ℓ₀) := by
        rw [hEdiv] at hlow_ℓ₀
        have h1 : (21 : ℝ) / (100000 * (A : ℝ) ^ 2) < 1 / 1000 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hAR]
        have haℓ₀ : (1 : ℝ) ≤ (a ℓ₀ : ℝ) := by exact_mod_cast ha ℓ₀
        nlinarith only [hlow_ℓ₀, h1, haℓ₀]
      have hlam_j_gt : (a j : ℝ) < lam (auxAction j) := by
        have hEpos : 0 < EpinR k A / (MQ k A : ℝ) := by unfold EpinR; positivity
        nlinarith only [hgt, haj_pos, hEpos]
      have hneg100 : -100 * (A : ℝ) + (epsQ k : ℝ) ≤ 10000 * (k : ℝ) * (A : ℝ) := by
        nlinarith only [hkR, hAR, heps_le]
      have hpt_le : ∀ m : Fin k,
          lam (auxAction m) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a m) (v m) : ℝ)) ≤
          10000 * (k : ℝ) * (A : ℝ) * lam (auxAction m) -
            (if m = j then (MQ k A : ℝ) else if m = ℓ₀ then (999 / 1000 : ℝ) * (MQ k A : ℝ) else 0) := by
        intro m
        by_cases hmj : m = j
        · subst hmj; simp only [↓reduceIte]; rw [hvj]; unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast
          have hM1 : (MQ k A : ℝ) ≤ lam (auxAction m) * ((MQ k A : ℝ) / (a m : ℝ)) := by
            have hne : (a m : ℝ) ≠ 0 := by linarith
            have h1 := mul_le_mul_of_nonneg_right (le_of_lt hlam_j_gt)
              (div_nonneg (le_of_lt hM_pos) (by linarith : (0 : ℝ) ≤ (a m : ℝ)))
            have h2 : (a m : ℝ) * ((MQ k A : ℝ) / (a m : ℝ)) = (MQ k A : ℝ) := by field_simp [hne]
            linarith
          have hdist : lam (auxAction m) * (-100 * (A : ℝ) + (epsQ k : ℝ) - (MQ k A : ℝ) / (a m : ℝ)) =
              lam (auxAction m) * (-100 * (A : ℝ) + (epsQ k : ℝ)) -
              lam (auxAction m) * ((MQ k A : ℝ) / (a m : ℝ)) := by ring
          have h1 := mul_le_mul_of_nonneg_left hneg100 (hlam_nn (auxAction m))
          linarith
        · by_cases hmℓ : m = ℓ₀
          · subst hmℓ; simp only [hmj, ↓reduceIte]; rw [hvℓ₀]; unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast
            have haℓ₀ : (1 : ℝ) ≤ (a m : ℝ) := by exact_mod_cast ha m
            have hM2 : (999 / 1000 : ℝ) * (MQ k A : ℝ) ≤ lam (auxAction m) * ((MQ k A : ℝ) / (a m : ℝ)) := by
              have hne : (a m : ℝ) ≠ 0 := by linarith
              have h1 := mul_le_mul_of_nonneg_right (le_of_lt hlam_ℓ₀_gt)
                (div_nonneg (le_of_lt hM_pos) (by linarith : (0 : ℝ) ≤ (a m : ℝ)))
              have h2 : (999 / 1000 : ℝ) * (a m : ℝ) * ((MQ k A : ℝ) / (a m : ℝ)) =
                  (999 / 1000 : ℝ) * (MQ k A : ℝ) := by field_simp [hne]
              linarith
            have hdist : lam (auxAction m) * (-100 * (A : ℝ) + (epsQ k : ℝ) - (MQ k A : ℝ) / (a m : ℝ)) =
                lam (auxAction m) * (-100 * (A : ℝ) + (epsQ k : ℝ)) -
                lam (auxAction m) * ((MQ k A : ℝ) / (a m : ℝ)) := by ring
            have h1 := mul_le_mul_of_nonneg_left hneg100 (hlam_nn (auxAction m))
            linarith
          · simp only [hmj, hmℓ, ↓reduceIte, sub_zero]
            have hr_le : (r0Q k A K 0 : ℝ) - (rAuxQ k A (a m) (v m) : ℝ) ≤ 10000 * (k : ℝ) * (A : ℝ) := by
              generalize hv : v m = t
              fin_cases t
              · unfold r0Q rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; linarith
              · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; nlinarith only [hkR, hAR, heps_le]
              · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; nlinarith only [hkR, hAR, heps_le]
              · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; nlinarith only [hkR, hAR, heps_le]
              · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast
                have hdiv_nn : 0 ≤ (MQ k A : ℝ) / (a m : ℝ) := div_nonneg (le_of_lt hM_pos) (Nat.cast_nonneg _)
                linarith
            have h1 := mul_le_mul_of_nonneg_left hr_le (hlam_nn (auxAction m))
            linarith
      have hsum_le : ∑ m : Fin k, lam (auxAction m) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a m) (v m) : ℝ)) ≤
          10000 * (k : ℝ) * (A : ℝ) * (21 * (k : ℝ) * (A : ℝ)) -
          (MQ k A : ℝ) - (999 / 1000 : ℝ) * (MQ k A : ℝ) := by
        calc ∑ m : Fin k, lam (auxAction m) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a m) (v m) : ℝ))
            ≤ ∑ m : Fin k, (10000 * (k : ℝ) * (A : ℝ) * lam (auxAction m) -
                (if m = j then (MQ k A : ℝ) else if m = ℓ₀ then (999 / 1000 : ℝ) * (MQ k A : ℝ) else 0)) :=
              Finset.sum_le_sum fun m _ => hpt_le m
          _ = 10000 * (k : ℝ) * (A : ℝ) * (∑ m : Fin k, lam (auxAction m)) -
              ((MQ k A : ℝ) + (999 / 1000 : ℝ) * (MQ k A : ℝ)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
              congr 1
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
              simp only [↓reduceIte]
              congr 1
              rw [Finset.sum_eq_single ℓ₀]
              · simp [hℓ₀_ne]
              · intro m hm hmℓ
                have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
                simp [hmj, hmℓ]
              · intro hmem; exact (hmem (Finset.mem_erase.mpr ⟨hℓ₀_ne, Finset.mem_univ _⟩)).elim
          _ ≤ 10000 * (k : ℝ) * (A : ℝ) * (21 * (k : ℝ) * (A : ℝ)) -
              (MQ k A : ℝ) - (999 / 1000 : ℝ) * (MQ k A : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_left (le_of_lt hbd.1)
                (by positivity : 0 ≤ 10000 * (k : ℝ) * (A : ℝ))
              linarith
      have hk2A2 : (k : ℝ) ^ 2 * (A : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * (A : ℝ) ^ 4 := by
        have hA2 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ hAR
        have hnn : 0 ≤ (k : ℝ) ^ 2 * (A : ℝ) ^ 2 := by positivity
        nlinarith only [hA2, hnn]
      have hpos : 0 < (k : ℝ) ^ 2 * (A : ℝ) ^ 2 := by positivity
      have hmul : 10000 * (k : ℝ) * (A : ℝ) * (21 * (k : ℝ) * (A : ℝ)) =
          210000 * ((k : ℝ) ^ 2 * (A : ℝ) ^ 2) := by ring
      rw [hmul, hM_eq] at hsum_le
      rw [hM_eq]
      linarith
  · exact virtualValue_neg_of_nonpin_type2 hk ha hT hK1 hK2 hlam_nn hlam_opt ht0 j hvj

/-- Helper for Lemma 3 (Step 3): `w_0(0, v; λ*) > 0` whenever `isNon2 v`. -/
lemma virtualValue_pos_pin_non2 {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    {lam : OtherAction (unnormInstance a T K) → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_opt : (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red)
    {v : Fin k → Fin 5} (hnon2 : isNon2 v) :
    0 < (unnormInstance a T K).virtualValue lam ((profileEquiv a T K).symm (0, v)) := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have heps_pos : (0 : ℝ) < (epsQ k : ℝ) := by exact_mod_cast epsQ_pos k
  have hbd := dual_apriori_bounds hk ha hT hK1 hK2 hlam_nn hlam_opt
  have hM_eq : (MQ k A : ℝ) = (10 ^ 9 : ℝ) * (k : ℝ) ^ 2 * (A : ℝ) ^ 4 := by
    unfold MQ; rw [kPos_eq hk, APos_eq hA]; push_cast; rfl
  rw [unnormInstance_virtualValue]
  have hlast0 : (r0Q k A K 0 : ℝ) - (rLastQ k A : ℝ) = 0 := by unfold r0Q rLastQ; ring
  rw [hlast0, mul_zero, add_zero]
  have hs0 : (s0Q k A T 0 : ℝ) = (MQ k A : ℝ) := rfl
  rw [hs0]
  have hsum_ge : -102 * (A : ℝ) * (21 * (k : ℝ) * (A : ℝ)) ≤
      ∑ ℓ : Fin k, lam (auxAction ℓ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ)) := by
    have hpt : ∀ ℓ : Fin k,
        (-102 * (A : ℝ)) * lam (auxAction ℓ) ≤
        lam (auxAction ℓ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ)) := by
      intro ℓ
      rw [mul_comm (-102 * (A : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (hlam_nn _)
      have hne : v ℓ ≠ 4 := hnon2 ℓ
      generalize hv : v ℓ = t at hne ⊢
      fin_cases t
      · unfold r0Q rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; nlinarith only [hkR, hAR, heps_pos]
      · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
      · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
      · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
      · exact absurd rfl hne
    have hbd1 : ∑ ℓ : Fin k, lam (auxAction ℓ) ≤ 21 * (k : ℝ) * (A : ℝ) := le_of_lt hbd.1
    have hmul : -102 * (A : ℝ) * (21 * (k : ℝ) * (A : ℝ)) ≤
        (-102 * (A : ℝ)) * ∑ ℓ : Fin k, lam (auxAction ℓ) := by
      have hneg : -102 * (A : ℝ) ≤ 0 := by linarith
      exact mul_le_mul_of_nonpos_left hbd1 hneg
    calc -102 * (A : ℝ) * (21 * (k : ℝ) * (A : ℝ))
        ≤ (-102 * (A : ℝ)) * ∑ ℓ : Fin k, lam (auxAction ℓ) := hmul
      _ = ∑ ℓ : Fin k, (-102 * (A : ℝ)) * lam (auxAction ℓ) := by rw [Finset.mul_sum]
      _ ≤ ∑ ℓ : Fin k, lam (auxAction ℓ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a ℓ) (v ℓ) : ℝ)) :=
          Finset.sum_le_sum fun ℓ _ => hpt ℓ
  have hkA2 : (k : ℝ) * (A : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * (A : ℝ) ^ 4 := by
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
    have hA4 : (A : ℝ) ^ 2 ≤ (A : ℝ) ^ 4 := by
      have hA2 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ hAR
      have hnn : 0 ≤ (A : ℝ) ^ 2 := by positivity
      nlinarith only [hA2, hnn]
    exact mul_le_mul hk2 hA4 (by positivity) (by positivity)
  have hpos : 0 < (k : ℝ) * (A : ℝ) ^ 2 := by positivity
  have hrew : -102 * (A : ℝ) * (21 * (k : ℝ) * (A : ℝ)) = -2142 * ((k : ℝ) * (A : ℝ) ^ 2) := by ring
  rw [hrew] at hsum_ge
  rw [hM_eq]
  linarith

/-- Lemma 3 (Step 3): `λ*_j ≤ a_j (1 + E_pin / M)` for all `j ∈ {1, ..., k}`. -/
lemma dual_pinning_upper {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    {lam : OtherAction (unnormInstance a T K) → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_opt : (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red)
    (j : Fin k) :
    lam (auxAction j) ≤ (a j : ℝ) * (1 + EpinR k (totalWeight a) / (MQ k (totalWeight a) : ℝ)) := by
  let I := unnormInstance a T K
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have haj_pos : (1 : ℝ) ≤ (a j : ℝ) := by exact_mod_cast ha j
  have heps_pos : (0 : ℝ) < (epsQ k : ℝ) := by exact_mod_cast epsQ_pos k
  have heps_le : (epsQ k : ℝ) ≤ 1 / 8000 := epsQ_le_real hk
  have hB_lt : (BanchorQ k A K : ℝ) < 30 * (A : ℝ) := by exact_mod_cast BanchorQ_lt hk hA hK2
  have hM_eq : (MQ k A : ℝ) = (10 ^ 9 : ℝ) * (k : ℝ) ^ 2 * (A : ℝ) ^ 4 := by
    unfold MQ; rw [kPos_eq hk, APos_eq hA]; push_cast; rfl
  have hM_pos : (0 : ℝ) < (MQ k A : ℝ) := by rw [hM_eq]; positivity
  by_contra hgt
  push Not at hgt
  obtain ⟨φ, hφ_opt⟩ := I.exists_isOptimal
  have hred := I.reduction_opt_eq (by change 2 ≤ k + 2; omega)
    (unnormInstance_s0_pos hk ha T K)
    (fun i hi t => by
      dsimp only [I, unnormInstance]
      have hi0 : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [hi0])
  obtain ⟨hφ0_feas, hφ0_opt⟩ := hred.2 φ hφ_opt
  have hcs := I.complementary_slackness hlam_nn hlam_opt hφ0_feas hφ0_opt
  have hφ_zero_type2 : ∀ (t0 : Fin 5) (v : Fin k → Fin 5), v j = 4 →
      φ 0 ((profileEquiv a T K).symm (t0, v)) = 0 := fun t0 v hvj =>
    hcs.2.1 _ (virtualValue_neg_of_lam_gt_type2 hk ha hT hK1 hK2 hlam_nn hlam_opt j hgt t0 v hvj)
  have hφ_one_pin_non2 : ∀ v : Fin k → Fin 5, isNon2 v →
      φ 0 ((profileEquiv a T K).symm (0, v)) = 1 := fun v hnon2 =>
    hcs.1 _ (virtualValue_pos_pin_non2 hk ha hT hK1 hK2 hlam_nn hlam_opt hnon2)
  -- Complementary slackness forces constraint `auxAction j` to be 0 (since `lam j > a_j > 0`)
  have hlam_j_pos : 0 < lam (auxAction j) := by
    have : 0 < EpinR k A / (MQ k A : ℝ) := by unfold EpinR; positivity
    nlinarith
  have hcs_zero := hcs.2.2 (auxAction j) hlam_j_pos
  rw [sum_profile_eq] at hcs_zero
  -- Lower bound each of the 5 `t0` contributions
  have hrew : ∀ (t0 : Fin 5) (v : Fin k → Fin 5),
      I.priorProb ((profileEquiv a T K).symm (t0, v)) *
        φ 0 ((profileEquiv a T K).symm (t0, v)) *
        ((I.receiverPayoff 0 ((profileEquiv a T K).symm (t0, v) 0) : ℝ) -
         (I.receiverPayoff (auxAction j).1 ((profileEquiv a T K).symm (t0, v) (auxAction j).1) : ℝ)) =
      (p0Q t0 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (t0, v)) *
        ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) := by
    intro t0 v
    rw [unnormInstance_priorProb, unnormInstance_r0]
    change _ * _ * (_ - ((unnormInstance a T K).receiverPayoff (auxIdx j)
      ((profileEquiv a T K).symm (t0, v) (auxIdx j)) : ℝ)) = _
    rw [unnormInstance_rAux]
    rfl
  simp_rw [hrew] at hcs_zero
  -- t0 = 0 contribution > 500 A - 13 A
  have ht0_0 : 487 * (A : ℝ) < ∑ v : Fin k → Fin 5,
      (p0Q 0 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (0, v)) *
        ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) := by
    have hsplit : ∀ v : Fin k → Fin 5,
        (if isNon2 v then
          (1 / 2 : ℝ) * probV k v * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ))
         else 0) +
        (if v j = 2 ∨ v j = 3 then (1 / 2 : ℝ) * probV k v * (-102 * (A : ℝ)) else 0) ≤
        (p0Q 0 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (0, v)) *
          ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) := by
      intro v
      have hp0 : (p0Q 0 : ℝ) = 1 / 2 := by norm_num [p0Q]
      rw [hp0]
      by_cases hnon2 : isNon2 v
      · simp only [hnon2, ↓reduceIte, hφ_one_pin_non2 v hnon2, mul_one]
        have hle0 : (if v j = 2 ∨ v j = 3 then (1 / 2 : ℝ) * probV k v * (-102 * (A : ℝ)) else 0) ≤ 0 := by
          split_ifs
          · nlinarith [probV_nonneg k v]
          · exact le_rfl
        linarith
      · simp only [hnon2, ↓reduceIte, zero_add]
        by_cases hvj4 : v j = 4
        · have hv23 : ¬ (v j = 2 ∨ v j = 3) := by rw [hvj4]; decide
          simp [hv23, hφ_zero_type2 0 v hvj4]
        · by_cases hv23 : v j = 2 ∨ v j = 3
          · simp only [hv23, ↓reduceIte]
            have hge : -102 * (A : ℝ) ≤ (r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ) := by
              rcases hv23 with h2 | h3
              · rw [h2]; unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
              · rw [h3]; unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
            have hneg : (r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ) ≤ 0 := by
              rcases hv23 with h2 | h3
              · rw [h2]; unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
              · rw [h3]; unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
            have h1 : (1 / 2 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (0, v)) ≤
                (1 / 2 : ℝ) * probV k v :=
              mul_le_of_le_one_right (mul_nonneg (by norm_num) (probV_nonneg k v)) (hφ0_feas.1 _).2
            nlinarith [probV_nonneg k v, (hφ0_feas.1 ((profileEquiv a T K).symm (0, v))).1]
          · simp only [hv23, ↓reduceIte]
            have hnn : 0 ≤ (r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ) := by
              generalize hv : v j = t at hv23 hvj4 ⊢
              fin_cases t
              · unfold r0Q rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; nlinarith
              · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
              · exact absurd (Or.inl rfl) hv23
              · exact absurd (Or.inr rfl) hv23
              · exact absurd rfl hvj4
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (probV_nonneg k v))
              (hφ0_feas.1 _).1) hnn
    have hsum1 : 500 * (A : ℝ) < ∑ v : Fin k → Fin 5,
        if isNon2 v then
          (1 / 2 : ℝ) * probV k v * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ))
        else 0 := by
      rw [← Finset.sum_filter]
      have hfact : ∀ v : Fin k → Fin 5,
          (1 / 2 : ℝ) * probV k v * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) =
          (1 / 2 : ℝ) * (probV k v * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ))) :=
        fun _ => by ring
      simp_rw [hfact]
      rw [← Finset.mul_sum,
        sum_probV_non2_mul (h := fun t => (r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) t : ℝ))]
      have herase : (Finset.univ : Finset (Fin 5)).erase 4 = {0, 1, 2, 3} := by decide
      rw [herase]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton]
      have hsum_eq :
          (pAuxQ k 0 : ℝ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) 0 : ℝ)) +
          ((pAuxQ k 1 : ℝ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) 1 : ℝ)) +
          ((pAuxQ k 2 : ℝ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) 2 : ℝ)) +
          (pAuxQ k 3 : ℝ) * ((r0Q k A K 0 : ℝ) - (rAuxQ k A (a j) 3 : ℝ)))) =
          (qQ k : ℝ) * (10000 * (k : ℝ) * (A : ℝ) - 300 * (A : ℝ) - 3) +
          (1 - (qQ k : ℝ)) * (epsQ k : ℝ) := by
        unfold pAuxQ r0Q rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; ring
      rw [hsum_eq]
      have hq_eq : (qQ k : ℝ) = 1 / (8 * (k : ℝ)) := by unfold qQ; rw [kPos_eq hk]; push_cast; rfl
      rw [hq_eq]
      have h1 : (1 / (8 * (k : ℝ))) * (10000 * (k : ℝ) * (A : ℝ)) = 1250 * (A : ℝ) := by
        have hk_ne : (k : ℝ) ≠ 0 := by linarith
        field_simp [hk_ne]; ring
      have h2 : (1 / (8 * (k : ℝ))) * (300 * (A : ℝ) + 3) ≤ 38 * (A : ℝ) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; nlinarith
      have h3 : 0 < (1 - 1 / (8 * (k : ℝ))) * (epsQ k : ℝ) := by
        have : (1 / (8 * (k : ℝ))) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        nlinarith
      have hpow := one_sub_q_pow_pred_ge hk
      rw [hq_eq] at hpow
      nlinarith only [h1, h2, h3, hpow, hAR]
    have hsum2 : -13 * (A : ℝ) ≤ ∑ v : Fin k → Fin 5,
        if v j = 2 ∨ v j = 3 then (1 / 2 : ℝ) * probV k v * (-102 * (A : ℝ)) else 0 := by
      have hfact : ∀ v : Fin k → Fin 5,
          (if v j = 2 ∨ v j = 3 then (1 / 2 : ℝ) * probV k v * (-102 * (A : ℝ)) else 0) =
          probV k v * (if v j = 2 ∨ v j = 3 then -51 * (A : ℝ) else 0) := by
        intro v; split_ifs <;> ring
      simp_rw [hfact]
      rw [sum_probV_coord_mul (h := fun t => if t = 2 ∨ t = 3 then -51 * (A : ℝ) else 0),
        Fin.sum_univ_five]
      simp only [Fin.isValue, Fin.reduceEq, true_or, or_true, or_self, ↓reduceIte,
        mul_zero, zero_add, add_zero]
      have hq_eq : (pAuxQ k 2 : ℝ) = 1 / (8 * (k : ℝ)) ∧ (pAuxQ k 3 : ℝ) = 1 / (8 * (k : ℝ)) := by
        unfold pAuxQ qQ; rw [kPos_eq hk]; push_cast; exact ⟨rfl, rfl⟩
      rw [hq_eq.1, hq_eq.2]
      have hle : (1 : ℝ) / (8 * (k : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hle := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hsplit v
    rw [Finset.sum_add_distrib] at hle
    linarith
  -- Helper for lower-bounding `t0 ∈ {1, 2, 3, 4}`
  have ht0_bound : ∀ (t0 : Fin 5) (C : ℝ), 0 ≤ C →
      (∀ t : Fin 5, t ≠ 4 → -C ≤ (r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) t : ℝ)) →
      -(p0Q t0 : ℝ) * C ≤ ∑ v : Fin k → Fin 5,
        (p0Q t0 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (t0, v)) *
          ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) := by
    intro t0 C hC hge
    have hpt : ∀ v : Fin k → Fin 5,
        (p0Q t0 : ℝ) * probV k v * (-C) ≤
        (p0Q t0 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (t0, v)) *
          ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) := by
      intro v
      have hp0_nn : 0 ≤ (p0Q t0 : ℝ) := le_of_lt (by exact_mod_cast p0Q_pos t0)
      by_cases hv4 : v j = 4
      · rw [hφ_zero_type2 t0 v hv4, mul_zero, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp0_nn (probV_nonneg k v)) (by linarith)
      · have h1 := hge (v j) hv4
        have hφ_b := hφ0_feas.1 ((profileEquiv a T K).symm (t0, v))
        have h2 : (-C) * 1 ≤ φ 0 ((profileEquiv a T K).symm (t0, v)) *
            ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) := by
          rcases le_total 0 ((r0Q k A K t0 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) with hr | hr
          · nlinarith only [hC, h1, hφ_b.1, hr]
          · nlinarith only [hC, h1, hφ_b.2, hr]
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hp0_nn (probV_nonneg k v))
        linarith
    calc -(p0Q t0 : ℝ) * C
        = ∑ v : Fin k → Fin 5, (p0Q t0 : ℝ) * probV k v * (-C) := by
          have hfact : ∀ v : Fin k → Fin 5, (p0Q t0 : ℝ) * probV k v * (-C) =
              probV k v * (-(p0Q t0 : ℝ) * C) := fun _ => by ring
          simp_rw [hfact]
          rw [← Finset.sum_mul, sum_probV_eq_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun v _ => hpt v
  have ht0_1 : -(1 / 8 : ℝ) * (1 : ℝ) ≤ ∑ v : Fin k → Fin 5,
      (p0Q 1 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (1, v)) *
        ((r0Q k A K 1 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) := by
    have hp : (p0Q 1 : ℝ) = 1 / 8 := by norm_num [p0Q]
    rw [← hp]
    refine ht0_bound 1 1 (by norm_num) fun t ht => ?_
    fin_cases t
    · unfold r0Q rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; nlinarith only [hkR, hAR]
    · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
    · unfold r0Q rAuxQ; push_cast; linarith
    · unfold r0Q rAuxQ; push_cast; linarith
    · exact absurd rfl ht
  have ht0_2 : -(1 / 8 : ℝ) * (203 * (A : ℝ)) ≤ ∑ v : Fin k → Fin 5,
      (p0Q 2 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (2, v)) *
        ((r0Q k A K 2 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) := by
    have hp : (p0Q 2 : ℝ) = 1 / 8 := by norm_num [p0Q]
    rw [← hp]
    refine ht0_bound 2 (203 * (A : ℝ)) (by positivity) fun t ht => ?_
    fin_cases t
    · unfold r0Q rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; nlinarith only [hkR, hAR, heps_pos]
    · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
    · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
    · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
    · exact absurd rfl ht
  have ht0_3 : -(1 / 8 : ℝ) * (132 * (A : ℝ)) ≤ ∑ v : Fin k → Fin 5,
      (p0Q 3 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (3, v)) *
        ((r0Q k A K 3 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) := by
    have hp : (p0Q 3 : ℝ) = 1 / 8 := by norm_num [p0Q]
    rw [← hp]
    refine ht0_bound 3 (132 * (A : ℝ)) (by positivity) fun t ht => ?_
    fin_cases t
    · unfold r0Q rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; nlinarith only [hkR, hAR, heps_pos, hB_lt]
    · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
    · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
    · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
    · exact absurd rfl ht
  have ht0_4 : -(1 / 8 : ℝ) * (102 * (A : ℝ)) ≤ ∑ v : Fin k → Fin 5,
      (p0Q 4 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (4, v)) *
        ((r0Q k A K 4 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) := by
    have hp : (p0Q 4 : ℝ) = 1 / 8 := by norm_num [p0Q]
    rw [← hp]
    refine ht0_bound 4 (102 * (A : ℝ)) (by positivity) fun t ht => ?_
    fin_cases t
    · unfold r0Q rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; nlinarith only [hkR, hAR]
    · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
    · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
    · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
    · exact absurd rfl ht
  rw [Fin.sum_univ_five] at hcs_zero
  linarith

/-- Lemma 3 (Full Dual Pinning): `|λ*_j - a_j| ≤ 21 a_j / (100000 A^2)` and
`∑_j |λ*_j - a_j| ≤ 21 / (100000 A)`. -/
lemma dual_pinning {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    {lam : OtherAction (unnormInstance a T K) → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_opt : (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red) :
    (∀ j : Fin k, |lam (auxAction j) - (a j : ℝ)| ≤
      21 * (a j : ℝ) / (100000 * (totalWeight a : ℝ) ^ 2)) ∧
    (∑ j : Fin k, |lam (auxAction j) - (a j : ℝ)| ≤ 21 / (100000 * (totalWeight a : ℝ))) := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hM_eq : (MQ k A : ℝ) = (10 ^ 9 : ℝ) * (k : ℝ) ^ 2 * (A : ℝ) ^ 4 := by
    unfold MQ; rw [kPos_eq hk, APos_eq hA]; push_cast; rfl
  have hEdiv : EpinR k A / (MQ k A : ℝ) = 21 / (100000 * (A : ℝ) ^ 2) := by
    unfold EpinR; rw [hM_eq]
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hA_ne : (A : ℝ) ≠ 0 := by linarith
    field_simp [hk_ne, hA_ne]; ring
  have hcoord : ∀ j : Fin k, |lam (auxAction j) - (a j : ℝ)| ≤
      21 * (a j : ℝ) / (100000 * (A : ℝ) ^ 2) := by
    intro j
    have hlo := dual_pinning_lower hk ha hT hK1 hK2 hlam_nn hlam_opt j
    have hhi := dual_pinning_upper hk ha hT hK1 hK2 hlam_nn hlam_opt j
    rw [hEdiv] at hlo hhi
    have hmul : (a j : ℝ) * (21 / (100000 * (A : ℝ) ^ 2)) =
        21 * (a j : ℝ) / (100000 * (A : ℝ) ^ 2) := by ring
    rw [abs_le]
    constructor <;> linarith
  refine ⟨hcoord, ?_⟩
  calc ∑ j : Fin k, |lam (auxAction j) - (a j : ℝ)|
      ≤ ∑ j : Fin k, 21 * (a j : ℝ) / (100000 * (A : ℝ) ^ 2) :=
        Finset.sum_le_sum fun j _ => hcoord j
    _ = (∑ j : Fin k, (a j : ℝ)) * (21 / (100000 * (A : ℝ) ^ 2)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = (A : ℝ) * (21 / (100000 * (A : ℝ) ^ 2)) := by
        have : ∑ j : Fin k, (a j : ℝ) = (A : ℝ) := by unfold A totalWeight; push_cast; rfl
        rw [this]
    _ = 21 / (100000 * (A : ℝ)) := by
        have hA_ne : (A : ℝ) ≠ 0 := by linarith
        field_simp [hA_ne]

/-! ## Section 7: Lemma 4 (Sharp Phase Transition of `λ*_{k+1}` and Uniqueness at `θ*`) -/

/-- Number of subsets `x ∈ {0, 1}^k` with weight sum `≤ t`. -/
def subsetSumLeCount {k : ℕ} (a : Fin k → ℕ) (t : ℤ) : ℕ :=
  (Finset.univ.filter fun x : Fin k → Bool =>
    ((∑ j : Fin k, if x j then a j else 0 : ℕ) : ℤ) ≤ t).card

lemma subsetSumCount_eq_sub_le {k : ℕ} (a : Fin k → ℕ) (T : ℕ) :
    (subsetSumCount a T : ℝ) =
      (subsetSumLeCount a (T : ℤ) : ℝ) - (subsetSumLeCount a ((T : ℤ) - 1) : ℝ) := by
  unfold subsetSumCount subsetSumLeCount
  let S_le := Finset.univ.filter fun x : Fin k → Bool =>
    ((∑ j : Fin k, if x j then a j else 0 : ℕ) : ℤ) ≤ (T : ℤ)
  let S_lt := Finset.univ.filter fun x : Fin k → Bool =>
    ((∑ j : Fin k, if x j then a j else 0 : ℕ) : ℤ) ≤ (T : ℤ) - 1
  let S_eq := Finset.univ.filter fun x : Fin k → Bool =>
    (∑ j : Fin k, if x j then a j else 0) = T
  have hdisj : Disjoint S_lt S_eq := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hlt := (Finset.mem_filter.mp h1).2
    have heq := (Finset.mem_filter.mp h2).2
    omega
  have hunion : S_le = S_lt ∪ S_eq := by
    ext x
    simp only [S_le, S_lt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard : S_le.card = S_lt.card + S_eq.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcardR : (S_le.card : ℝ) = (S_lt.card : ℝ) + (S_eq.card : ℝ) := by exact_mod_cast hcard
  linarith

/-- Decoding from `Fin k → Fin 5` to `Fin k → Bool` (inverse of `boolToV` on `isBoolV`). -/
def vToBool {k : ℕ} (v : Fin k → Fin 5) : Fin k → Bool :=
  fun j => decide (v j = 3)

lemma vToBool_boolToV {k : ℕ} (x : Fin k → Bool) : vToBool (boolToV x) = x := by
  funext j; unfold vToBool boolToV; cases x j <;> decide

lemma boolToV_vToBool {k : ℕ} {v : Fin k → Fin 5} (hv : isBoolV v) :
    boolToV (vToBool v) = v := by
  funext j; unfold boolToV vToBool
  rcases hv j with h2 | h3
  · rw [h2]; decide
  · rw [h3]; decide

lemma boolToV_injective {k : ℕ} : Function.Injective (@boolToV k) := by
  intro x₁ x₂ h
  have := congrArg vToBool h
  rwa [vToBool_boolToV, vToBool_boolToV] at this

lemma sum_probV_bool_filter {k : ℕ} (P : (Fin k → Bool) → Prop) [DecidablePred P] :
    ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 5 => isBoolV v ∧ P (vToBool v)), probV k v =
      (PunitQ k : ℝ) * ((Finset.univ.filter P).card : ℝ) := by
  have hbij : ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 5 => isBoolV v ∧ P (vToBool v)), probV k v =
      ∑ x ∈ Finset.univ.filter P, probV k (boolToV x) := by
    symm
    refine Finset.sum_bij (fun x _ => boolToV x) ?_ ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, boolToV_isBoolV x, ?_⟩
      rw [vToBool_boolToV]; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact boolToV_injective h
    · intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hb, hP⟩
      exact ⟨vToBool v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, boolToV_vToBool hb⟩
    · intro _ _; rfl
  rw [hbij]
  simp_rw [probV_boolToV]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Probability mass of `𝒩 \ {0, 1}^k` (non-type-2 auxiliary profiles not in `{2, 3}^k`). -/
def PslackR (k : ℕ) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 5 => isNon2 v ∧ ¬ isBoolV v), probV k v

/-- Algebraic identity (2): `w_0(normal+, boolToV x; λ)`. -/
lemma virtualValue_normalPlus_bool {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    (T K : ℕ) (lam : OtherAction (unnormInstance a T K) → ℝ) (x : Fin k → Bool) :
    (unnormInstance a T K).virtualValue lam ((profileEquiv a T K).symm (1, boolToV x)) =
      (T : ℝ) + 1 / 2 + lam lastAction * (100 * (totalWeight a : ℝ) + 1 - (epsQ k : ℝ)) -
      ∑ j : Fin k, lam (auxAction j) * (if x j then (1 : ℝ) else 0) := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  rw [unnormInstance_virtualValue]
  have hs0 : (s0Q k A T 1 : ℝ) = (T : ℝ) + 1 / 2 := by unfold s0Q; push_cast; ring
  have hlast : (r0Q k A K 1 : ℝ) - (rLastQ k A : ℝ) = 100 * (A : ℝ) + 1 - (epsQ k : ℝ) := by
    unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
  have hterm : ∀ j : Fin k,
      lam (auxAction j) * ((r0Q k A K 1 : ℝ) - (rAuxQ k A (a j) (boolToV x j) : ℝ)) =
      -(lam (auxAction j) * (if x j then (1 : ℝ) else 0)) := by
    intro j
    unfold boolToV
    cases x j
    · simp [r0Q, rAuxQ]
    · simp only [↓reduceIte, r0Q, rAuxQ]; push_cast; ring
  rw [hs0, hlast]
  have hsum : ∑ j : Fin k, lam (auxAction j) *
      ((r0Q k (totalWeight a) K 1 : ℝ) - (rAuxQ k (totalWeight a) (a j) (boolToV x j) : ℝ)) =
      ∑ j : Fin k, -(lam (auxAction j) * (if x j then (1 : ℝ) else 0)) :=
    Finset.sum_congr rfl fun j _ => hterm j
  rw [hsum, Finset.sum_neg_distrib]
  ring

/-- Algebraic identity (3): `w_0(normal-, boolToV x; λ)`. -/
lemma virtualValue_normalMinus_bool {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    (T K : ℕ) (lam : OtherAction (unnormInstance a T K) → ℝ) (x : Fin k → Bool) :
    (unnormInstance a T K).virtualValue lam ((profileEquiv a T K).symm (2, boolToV x)) =
      (T : ℝ) - 1 / 2 - lam lastAction * (100 * (totalWeight a : ℝ) + 1 - (epsQ k : ℝ)) +
      (200 * (totalWeight a : ℝ) + 2 - 2 * (epsQ k : ℝ)) *
        ((totalWeight a : ℝ) - ∑ j : Fin k, lam (auxAction j)) -
      ∑ j : Fin k, lam (auxAction j) * (if x j then (1 : ℝ) else 0) := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  rw [unnormInstance_virtualValue]
  have hs0 : (s0Q k A T 2 : ℝ) =
      (200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ)) * (A : ℝ) + (T : ℝ) - 1 / 2 := by
    unfold s0Q; rw [APos_eq hA]; push_cast; ring
  have hlast : (r0Q k A K 2 : ℝ) - (rLastQ k A : ℝ) = -(100 * (A : ℝ) + 1 - (epsQ k : ℝ)) := by
    unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
  have hterm : ∀ j : Fin k,
      lam (auxAction j) * ((r0Q k A K 2 : ℝ) - (rAuxQ k A (a j) (boolToV x j) : ℝ)) =
      -(200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ)) * lam (auxAction j) -
      lam (auxAction j) * (if x j then (1 : ℝ) else 0) := by
    intro j
    unfold boolToV
    cases x j
    · simp only [Bool.false_eq_true, ↓reduceIte, r0Q, rAuxQ, APos_eq hA]; push_cast; ring
    · simp only [↓reduceIte, r0Q, rAuxQ, APos_eq hA]; push_cast; ring
  rw [hs0, hlast]
  have hsum : ∑ j : Fin k, lam (auxAction j) *
      ((r0Q k (totalWeight a) K 2 : ℝ) - (rAuxQ k (totalWeight a) (a j) (boolToV x j) : ℝ)) =
      ∑ j : Fin k, (-(200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ)) * lam (auxAction j) -
        lam (auxAction j) * (if x j then (1 : ℝ) else 0)) :=
    Finset.sum_congr rfl fun j _ => hterm j
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Algebraic identity (4): `w_0(θ*; λ) = ε (1 / (10000 A) - λ_{k+1})`. -/
lemma virtualValue_thetaStar {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    (T K : ℕ) (lam : OtherAction (unnormInstance a T K) → ℝ) :
    (unnormInstance a T K).virtualValue lam (thetaStar a T K) =
      (epsQ k : ℝ) * (1 / (10000 * (totalWeight a : ℝ)) - lam lastAction) := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  change (unnormInstance a T K).virtualValue lam ((profileEquiv a T K).symm (4, fun _ => 1)) = _
  rw [unnormInstance_virtualValue]
  have hs0 : (s0Q k A T 4 : ℝ) = (epsQ k : ℝ) / (10000 * (A : ℝ)) := by
    unfold s0Q; rw [APos_eq hA]; push_cast; rfl
  have haux0 : ∀ j : Fin k,
      lam (auxAction j) * ((r0Q k A K 4 : ℝ) - (rAuxQ k A (a j) 1 : ℝ)) = 0 := by
    intro j; unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; ring
  have hlast : (r0Q k A K 4 : ℝ) - (rLastQ k A : ℝ) = -(epsQ k : ℝ) := by
    unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
  rw [hs0, hlast]
  have hsum : ∑ j : Fin k, lam (auxAction j) *
      ((r0Q k (totalWeight a) K 4 : ℝ) - (rAuxQ k (totalWeight a) (a j) 1 : ℝ)) =
      ∑ _j : Fin k, (0 : ℝ) :=
    Finset.sum_congr rfl fun j _ => haux0 j
  rw [hsum, Finset.sum_const_zero]
  ring

/-- Pinning error bounds for Lemma 4: `|∑ (a_j - λ*_j) x_j| ≤ 21 / 100000` and
`(200 A + 2 - 2 ε) |A - ∑ λ*_j| ≤ 4242 / 100000`. -/
lemma pinning_error_bounds {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    {lam : OtherAction (unnormInstance a T K) → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_opt : (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red) :
    (∀ x : Fin k → Bool,
      |(∑ j : Fin k, (if x j then (a j : ℝ) else 0)) -
       (∑ j : Fin k, lam (auxAction j) * (if x j then (1 : ℝ) else 0))| ≤ 21 / 100000) ∧
    ((200 * (totalWeight a : ℝ) + 2 - 2 * (epsQ k : ℝ)) *
      |(totalWeight a : ℝ) - ∑ j : Fin k, lam (auxAction j)| ≤ 4242 / 100000) ∧
    (∑ j : Fin k, lam (auxAction j) ≤ (totalWeight a : ℝ) + 1 / 1000) ∧
    (∀ j : Fin k, (999 / 1000 : ℝ) ≤ lam (auxAction j)) := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have heps_pos : (0 : ℝ) < (epsQ k : ℝ) := by exact_mod_cast epsQ_pos k
  have hpin := dual_pinning hk ha hT hK1 hK2 hlam_nn hlam_opt
  have hpin_sum : ∑ j : Fin k, |lam (auxAction j) - (a j : ℝ)| ≤ 21 / (100000 * (A : ℝ)) := hpin.2
  have hdiv_le : (21 : ℝ) / (100000 * (A : ℝ)) ≤ 21 / 100000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsum_a : ∑ j : Fin k, (a j : ℝ) = (A : ℝ) := by unfold A totalWeight; push_cast; rfl
  have h1 : ∀ x : Fin k → Bool,
      |(∑ j : Fin k, (if x j then (a j : ℝ) else 0)) -
       (∑ j : Fin k, lam (auxAction j) * (if x j then (1 : ℝ) else 0))| ≤ 21 / 100000 := by
    intro x
    have hrew : (∑ j : Fin k, (if x j then (a j : ℝ) else 0)) -
        (∑ j : Fin k, lam (auxAction j) * (if x j then (1 : ℝ) else 0)) =
        ∑ j : Fin k, if x j then ((a j : ℝ) - lam (auxAction j)) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases x j <;> simp
    rw [hrew]
    calc |∑ j : Fin k, if x j then ((a j : ℝ) - lam (auxAction j)) else 0|
        ≤ ∑ j : Fin k, |if x j then ((a j : ℝ) - lam (auxAction j)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k, |lam (auxAction j) - (a j : ℝ)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          cases x j
          · simp
          · simp [abs_sub_comm]
      _ ≤ 21 / 100000 := le_trans hpin_sum hdiv_le
  have hdiffA : |(A : ℝ) - ∑ j : Fin k, lam (auxAction j)| ≤ 21 / (100000 * (A : ℝ)) := by
    have hrew : (A : ℝ) - ∑ j : Fin k, lam (auxAction j) =
        ∑ j : Fin k, ((a j : ℝ) - lam (auxAction j)) := by
      rw [Finset.sum_sub_distrib, hsum_a]
    rw [hrew]
    calc |∑ j : Fin k, ((a j : ℝ) - lam (auxAction j))|
        ≤ ∑ j : Fin k, |(a j : ℝ) - lam (auxAction j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin k, |lam (auxAction j) - (a j : ℝ)| :=
          Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
      _ ≤ 21 / (100000 * (A : ℝ)) := hpin_sum
  have h2 : (200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ)) *
      |(A : ℝ) - ∑ j : Fin k, lam (auxAction j)| ≤ 4242 / 100000 := by
    have hcoeff_nn : 0 ≤ 200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ) := by
      have := epsQ_le_real hk; linarith
    have hcoeff_le : 200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ) ≤ 202 * (A : ℝ) := by linarith
    have hA_ne : (A : ℝ) ≠ 0 := by linarith
    calc (200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ)) * |(A : ℝ) - ∑ j : Fin k, lam (auxAction j)|
        ≤ (202 * (A : ℝ)) * (21 / (100000 * (A : ℝ))) :=
          mul_le_mul hcoeff_le hdiffA (abs_nonneg _) (by positivity)
      _ = 4242 / 100000 := by field_simp [hA_ne]; ring
  have h3 : ∑ j : Fin k, lam (auxAction j) ≤ (A : ℝ) + 1 / 1000 := by
    have hle := (abs_le.mp (le_trans hdiffA hdiv_le)).1
    linarith
  have h4 : ∀ j : Fin k, (999 / 1000 : ℝ) ≤ lam (auxAction j) := by
    intro j
    have hc := hpin.1 j
    have haj : (1 : ℝ) ≤ (a j : ℝ) := by exact_mod_cast ha j
    have haj_le : (a j : ℝ) ≤ (A : ℝ) := by exact_mod_cast a_le_totalWeight a j
    have hbound : 21 * (a j : ℝ) / (100000 * (A : ℝ) ^ 2) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hA2 : (A : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith only [hAR]
      nlinarith only [haj_le, hA2]
    linarith [(abs_le.mp hc).1]
  exact ⟨h1, h2, h3, h4⟩

/-- Helper for Lemma 4: `w_0 > 0` on `normal+ × (𝒩 \ {0, 1}^k)` (for all `λ_{k+1} ≥ 0`),
on `normal- × (𝒩 \ {0, 1}^k)` (when `λ_{k+1} ≤ 1 / (500 A)`), and on `anchor × 𝒩`
(when `λ_{k+1} ≤ 1 / (500 A)`). -/
lemma virtualValue_pos_slack_and_anchor {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    {lam : OtherAction (unnormInstance a T K) → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_opt : (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red) :
    (∀ v : Fin k → Fin 5, isNon2 v → ¬ isBoolV v →
      0 < (unnormInstance a T K).virtualValue lam ((profileEquiv a T K).symm (1, v))) ∧
    (lam lastAction ≤ 1 / (500 * (totalWeight a : ℝ)) →
      (∀ v : Fin k → Fin 5, isNon2 v → ¬ isBoolV v →
        0 < (unnormInstance a T K).virtualValue lam ((profileEquiv a T K).symm (2, v))) ∧
      (∀ v : Fin k → Fin 5, isNon2 v →
        0 < (unnormInstance a T K).virtualValue lam ((profileEquiv a T K).symm (3, v)))) := by
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have heps_pos : (0 : ℝ) < (epsQ k : ℝ) := by exact_mod_cast epsQ_pos k
  have heps_le : (epsQ k : ℝ) ≤ 1 / 8000 := epsQ_le_real hk
  have hB_lt : (BanchorQ k A K : ℝ) < 30 * (A : ℝ) := by exact_mod_cast BanchorQ_lt hk hA hK2
  have hB_pos : (0 : ℝ) < (BanchorQ k A K : ℝ) := by exact_mod_cast BanchorQ_pos hk hK1
  have herr := pinning_error_bounds hk ha hT hK1 hK2 hlam_nn hlam_opt
  -- Lower bound on `∑_j λ*_j (1 - rAux j (v j))` for `v ∈ 𝒩 \ {0, 1}^k`
  have hslack_sum : ∀ v : Fin k → Fin 5, isNon2 v → ¬ isBoolV v →
      (999 / 1000 : ℝ) * (100 * (A : ℝ) + 1) - ((A : ℝ) + 1 / 1000) ≤
      ∑ j : Fin k, lam (auxAction j) * (1 - (rAuxQ k A (a j) (v j) : ℝ)) := by
    intro v hnon2 hnotb
    unfold isBoolV at hnotb; push Not at hnotb
    rcases hnotb with ⟨j₀, hj₀2, hj₀3⟩
    have hj₀4 : v j₀ ≠ 4 := hnon2 j₀
    have hj₀_ge : 100 * (A : ℝ) + 1 ≤ 1 - (rAuxQ k A (a j₀) (v j₀) : ℝ) := by
      generalize hv : v j₀ = t at hj₀2 hj₀3 hj₀4 ⊢
      fin_cases t
      · unfold rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; nlinarith only [hkR, hAR]
      · unfold rAuxQ; rw [APos_eq hA]; push_cast; linarith
      · exact absurd rfl hj₀2
      · exact absurd rfl hj₀3
      · exact absurd rfl hj₀4
    have hother_ge : ∀ ℓ ∈ (Finset.univ : Finset (Fin k)).erase j₀,
        -lam (auxAction ℓ) ≤ lam (auxAction ℓ) * (1 - (rAuxQ k A (a ℓ) (v ℓ) : ℝ)) := by
      intro ℓ _
      have hℓ4 : v ℓ ≠ 4 := hnon2 ℓ
      have h1 : (-1 : ℝ) ≤ 1 - (rAuxQ k A (a ℓ) (v ℓ) : ℝ) := by
        generalize hv : v ℓ = t at hℓ4 ⊢
        fin_cases t
        · unfold rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; nlinarith only [hkR, hAR]
        · unfold rAuxQ; rw [APos_eq hA]; push_cast; linarith
        · unfold rAuxQ; push_cast; linarith
        · unfold rAuxQ; push_cast; linarith
        · exact absurd rfl hℓ4
      have hmul := mul_le_mul_of_nonneg_left h1 (hlam_nn (auxAction ℓ))
      linarith
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin k => lam (auxAction j) * (1 - (rAuxQ k A (a j) (v j) : ℝ))) (Finset.mem_univ j₀)]
    have hj₀_term : (999 / 1000 : ℝ) * (100 * (A : ℝ) + 1) ≤
        lam (auxAction j₀) * (1 - (rAuxQ k A (a j₀) (v j₀) : ℝ)) :=
      mul_le_mul (herr.2.2.2 j₀) hj₀_ge (by positivity) (hlam_nn _)
    have hrest_term : -((A : ℝ) + 1 / 1000) ≤
        ∑ ℓ ∈ Finset.univ.erase j₀, lam (auxAction ℓ) * (1 - (rAuxQ k A (a ℓ) (v ℓ) : ℝ)) := by
      have hsum_er : ∑ ℓ ∈ Finset.univ.erase j₀, lam (auxAction ℓ) ≤ (A : ℝ) + 1 / 1000 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j₀ _)
          (fun ℓ _ _ => hlam_nn _)) herr.2.2.1
      have h1 : ∑ ℓ ∈ Finset.univ.erase j₀, (-lam (auxAction ℓ)) ≤
          ∑ ℓ ∈ Finset.univ.erase j₀, lam (auxAction ℓ) * (1 - (rAuxQ k A (a ℓ) (v ℓ) : ℝ)) :=
        Finset.sum_le_sum hother_ge
      rw [Finset.sum_neg_distrib] at h1
      linarith
    linarith
  constructor
  · -- Part 1: `t0 = 1` (`normal+`), `v ∈ 𝒩 \ {0, 1}^k`
    intro v hnon2 hnotb
    rw [unnormInstance_virtualValue]
    have hs0 : (s0Q k A T 1 : ℝ) = (T : ℝ) + 1 / 2 := by unfold s0Q; push_cast; ring
    have hr0 : (r0Q k A K 1 : ℝ) = 1 := by unfold r0Q; push_cast; rfl
    have hlast_nn : 0 ≤ lam lastAction * ((r0Q k A K 1 : ℝ) - (rLastQ k A : ℝ)) := by
      refine mul_nonneg (hlam_nn lastAction) ?_
      unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; linarith
    rw [hs0, hr0]
    rw [hr0] at hlast_nn
    have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    have hss := hslack_sum v hnon2 hnotb
    change 0 < (T : ℝ) + 1 / 2 +
      (∑ j : Fin k, lam (auxAction j) * (1 - (rAuxQ k A (a j) (v j) : ℝ))) +
      lam lastAction * (1 - (rLastQ k A : ℝ))
    linarith
  · intro hlam_last
    have hlast_prod : lam lastAction * (100 * (A : ℝ) + 1 - (epsQ k : ℝ)) ≤ 202 / 1000 := by
      have hA_ne : (A : ℝ) ≠ 0 := by linarith
      calc lam lastAction * (100 * (A : ℝ) + 1 - (epsQ k : ℝ))
          ≤ (1 / (500 * (A : ℝ))) * (101 * (A : ℝ)) :=
            mul_le_mul hlam_last (by linarith) (by linarith) (by positivity)
        _ = 202 / 1000 := by field_simp [hA_ne]; ring
    constructor
    · -- Part 2a: `t0 = 2` (`normal-`), `v ∈ 𝒩 \ {0, 1}^k`
      intro v hnon2 hnotb
      rw [unnormInstance_virtualValue]
      have hs0 : (s0Q k A T 2 : ℝ) =
          (200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ)) * (A : ℝ) + (T : ℝ) - 1 / 2 := by
        unfold s0Q; rw [APos_eq hA]; push_cast; ring
      have hlast : (r0Q k A K 2 : ℝ) - (rLastQ k A : ℝ) = -(100 * (A : ℝ) + 1 - (epsQ k : ℝ)) := by
        unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
      have hrew_aux : ∑ j : Fin k, lam (auxAction j) * ((r0Q k A K 2 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) =
          -(200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ)) * (∑ j : Fin k, lam (auxAction j)) +
          ∑ j : Fin k, lam (auxAction j) * (1 - (rAuxQ k A (a j) (v j) : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold r0Q; rw [APos_eq hA]; push_cast; ring
      rw [hs0, hlast, hrew_aux]
      have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      have herr2 : -(4242 / 100000 : ℝ) ≤
          (200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ)) * ((A : ℝ) - ∑ j : Fin k, lam (auxAction j)) := by
        have h := herr.2.1
        have hcoeff_nn : 0 ≤ 200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ) := by linarith
        have habs := neg_abs_le ((A : ℝ) - ∑ j : Fin k, lam (auxAction j))
        have hmul := mul_le_mul_of_nonneg_left habs hcoeff_nn
        linarith
      have hss := hslack_sum v hnon2 hnotb
      linarith
    · -- Part 2b: `t0 = 3` (`anchor`), `v ∈ 𝒩`
      intro v hnon2
      rw [unnormInstance_virtualValue]
      have hs0 : (s0Q k A T 3 : ℝ) = 300 * (A : ℝ) ^ 2 := by
        unfold s0Q; rw [APos_eq hA]; push_cast; rfl
      have hlast : (r0Q k A K 3 : ℝ) - (rLastQ k A : ℝ) = -(BanchorQ k A K : ℝ) := by
        unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
      have hlast_ge : -1 ≤ lam lastAction * (-(BanchorQ k A K : ℝ)) := by
        have hA_ne : (A : ℝ) ≠ 0 := by linarith
        have h1 : lam lastAction * (BanchorQ k A K : ℝ) ≤ 1 := by
          calc lam lastAction * (BanchorQ k A K : ℝ)
              ≤ (1 / (500 * (A : ℝ))) * (30 * (A : ℝ)) :=
                mul_le_mul hlam_last (le_of_lt hB_lt) (le_of_lt hB_pos) (by positivity)
            _ = 3 / 50 := by field_simp [hA_ne]; ring
            _ ≤ 1 := by norm_num
        linarith
      have haux_ge : -((A : ℝ) + 1 / 1000) * (132 * (A : ℝ)) ≤
          ∑ j : Fin k, lam (auxAction j) * ((r0Q k A K 3 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) := by
        have hpt : ∀ j : Fin k,
            (-132 * (A : ℝ)) * lam (auxAction j) ≤
            lam (auxAction j) * ((r0Q k A K 3 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) := by
          intro j
          rw [mul_comm (-132 * (A : ℝ))]
          refine mul_le_mul_of_nonneg_left ?_ (hlam_nn _)
          have hj4 : v j ≠ 4 := hnon2 j
          generalize hv : v j = t at hj4 ⊢
          fin_cases t
          · unfold r0Q rAuxQ; rw [kPos_eq hk, APos_eq hA]; push_cast; nlinarith only [hkR, hAR, hB_lt, heps_pos]
          · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
          · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
          · unfold r0Q rAuxQ; rw [APos_eq hA]; push_cast; linarith
          · exact absurd rfl hj4
        have hmul : (-132 * (A : ℝ)) * ((A : ℝ) + 1 / 1000) ≤
            (-132 * (A : ℝ)) * ∑ j : Fin k, lam (auxAction j) :=
          mul_le_mul_of_nonpos_left herr.2.2.1 (by linarith)
        calc -((A : ℝ) + 1 / 1000) * (132 * (A : ℝ))
            = (-132 * (A : ℝ)) * ((A : ℝ) + 1 / 1000) := by ring
          _ ≤ (-132 * (A : ℝ)) * ∑ j : Fin k, lam (auxAction j) := hmul
          _ = ∑ j : Fin k, (-132 * (A : ℝ)) * lam (auxAction j) := by rw [Finset.mul_sum]
          _ ≤ ∑ j : Fin k, lam (auxAction j) * ((r0Q k A K 3 : ℝ) - (rAuxQ k A (a j) (v j) : ℝ)) :=
              Finset.sum_le_sum fun j _ => hpt j
      rw [hs0, hlast]
      nlinarith only [hAR, hlast_ge, haux_ge]

/-- Lemma 4 (Case YES): If `K ≤ subsetSumCount a T`, then every optimal dual `λ*` satisfies
`λ*_{k+1} = 0` and `w_0(θ*; λ*) = +ε / (10000 A) > 0`, and every optimal persuasive policy `φ*`
of `unnormInstance a T K` satisfies `φ*_0(θ*) = 1`. -/
lemma phase_transition_yes {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    (hyes : K ≤ subsetSumCount a T)
    {lam : OtherAction (unnormInstance a T K) → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_opt : (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red) :
    lam lastAction = 0 ∧
    (unnormInstance a T K).virtualValue lam (thetaStar a T K) =
      (epsQ k : ℝ) / (10000 * (totalWeight a : ℝ)) ∧
    (∀ φ : Policy (unnormInstance a T K), (unnormInstance a T K).IsOptimal φ →
      φ 0 (thetaStar a T K) = 1) := by
  let I := unnormInstance a T K
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have heps_pos : (0 : ℝ) < (epsQ k : ℝ) := by exact_mod_cast epsQ_pos k
  have heps_le : (epsQ k : ℝ) ≤ 1 / 8000 := epsQ_le_real hk
  have hPunit_pos : (0 : ℝ) < (PunitQ k : ℝ) := by exact_mod_cast PunitQ_pos k
  have herr := pinning_error_bounds hk ha hT hK1 hK2 hlam_nn hlam_opt
  have hslack_anc := virtualValue_pos_slack_and_anchor hk ha hT hK1 hK2 hlam_nn hlam_opt
  have hred := I.reduction_opt_eq (by change 2 ≤ k + 2; omega)
    (unnormInstance_s0_pos hk ha T K)
    (fun i hi t => by
      dsimp only [I, unnormInstance]
      have hi0 : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [hi0])
  have hlam_zero : lam lastAction = 0 := by
    by_contra hne
    have hlam_pos : 0 < lam lastAction := lt_of_le_of_ne (hlam_nn lastAction) (Ne.symm hne)
    obtain ⟨φ, hφ_opt⟩ := I.exists_isOptimal
    obtain ⟨hφ0_feas, hφ0_opt⟩ := hred.2 φ hφ_opt
    have hcs := I.complementary_slackness hlam_nn hlam_opt hφ0_feas hφ0_opt
    have hcs_last := hcs.2.2 lastAction hlam_pos
    rw [sum_profile_eq] at hcs_last
    have hrew : ∀ (t0 : Fin 5) (v : Fin k → Fin 5),
        I.priorProb ((profileEquiv a T K).symm (t0, v)) *
          φ 0 ((profileEquiv a T K).symm (t0, v)) *
          ((I.receiverPayoff 0 ((profileEquiv a T K).symm (t0, v) 0) : ℝ) -
           (I.receiverPayoff lastAction.1 ((profileEquiv a T K).symm (t0, v) lastAction.1) : ℝ)) =
        (p0Q t0 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (t0, v)) *
          ((r0Q k A K t0 : ℝ) - (rLastQ k A : ℝ)) := by
      intro t0 v
      rw [unnormInstance_priorProb, unnormInstance_r0]
      change _ * _ * (_ - ((unnormInstance a T K).receiverPayoff (lastIdx k)
        ((profileEquiv a T K).symm (t0, v) (lastIdx k)) : ℝ)) = _
      rw [unnormInstance_rLast]; rfl
    simp_rw [hrew] at hcs_last
    let C : ℝ := 100 * (A : ℝ) + 1 - (epsQ k : ℝ)
    have hC_pos : 0 < C := by dsimp only [C]; linarith
    -- t0 = 0: contribution = 0
    have ht0_0 : ∑ v : Fin k → Fin 5,
        (p0Q 0 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (0, v)) *
          ((r0Q k A K 0 : ℝ) - (rLastQ k A : ℝ)) = 0 :=
      Finset.sum_eq_zero fun v _ => by unfold r0Q rLastQ; ring
    -- t0 = 1 (normal+): lower bound by (1/8) * C * (Pslack + Punit * N_≤(T))
    have ht0_1 : (1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a (T : ℤ) : ℝ)) ≤
        ∑ v : Fin k → Fin 5,
          (p0Q 1 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (1, v)) *
            ((r0Q k A K 1 : ℝ) - (rLastQ k A : ℝ)) := by
      have hp0 : (p0Q 1 : ℝ) = 1 / 8 := by norm_num [p0Q]
      have hr : (r0Q k A K 1 : ℝ) - (rLastQ k A : ℝ) = C := by
        dsimp only [C]; unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
      simp_rw [hp0, hr]
      let P1 : (Fin k → Bool) → Prop := fun x =>
        ((∑ j : Fin k, if x j then a j else 0 : ℕ) : ℤ) ≤ (T : ℤ)
      have hpt : ∀ v : Fin k → Fin 5,
          ((if isNon2 v ∧ ¬ isBoolV v then probV k v else 0) +
           (if isBoolV v ∧ P1 (vToBool v) then probV k v else 0)) * ((1 / 8 : ℝ) * C) ≤
          (1 / 8 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (1, v)) * C := by
        intro v
        by_cases h1 : isNon2 v ∧ ¬ isBoolV v
        · have hnot2 : ¬ (isBoolV v ∧ P1 (vToBool v)) := fun h => h1.2 h.1
          rw [ite_eq_left_iff.mpr (fun h => (h h1).elim),
            ite_eq_right_iff.mpr (fun h => (hnot2 h).elim), add_zero]
          have hφ1 : φ 0 ((profileEquiv a T K).symm (1, v)) = 1 :=
            hcs.1 _ (hslack_anc.1 v h1.1 h1.2)
          rw [hφ1]; exact le_of_eq (by ring)
        · rw [ite_eq_right_iff.mpr (fun h => (h1 h).elim), zero_add]
          by_cases h2 : isBoolV v ∧ P1 (vToBool v)
          · rw [ite_eq_left_iff.mpr (fun h => (h h2).elim)]
            have hφ1 : φ 0 ((profileEquiv a T K).symm (1, v)) = 1 := by
              apply hcs.1
              rw [← boolToV_vToBool h2.1, virtualValue_normalPlus_bool hk ha T K lam]
              have hle : (∑ j : Fin k, if vToBool v j then (a j : ℝ) else 0) ≤ (T : ℝ) := by
                have hnat : ((∑ j : Fin k, if vToBool v j then a j else 0 : ℕ) : ℤ) ≤ (T : ℤ) := h2.2
                have hcast : ((∑ j : Fin k, if vToBool v j then a j else 0 : ℕ) : ℝ) ≤ (T : ℝ) := by
                  exact_mod_cast hnat
                simpa [Nat.cast_sum] using hcast
              have he := (abs_le.mp (herr.1 (vToBool v))).1
              have hlamC : 0 ≤ lam lastAction * (100 * (A : ℝ) + 1 - (epsQ k : ℝ)) :=
                mul_nonneg (hlam_nn lastAction) hC_pos.le
              linarith
            rw [hφ1]; exact le_of_eq (by ring)
          · rw [ite_eq_right_iff.mpr (fun h => (h2 h).elim), zero_mul]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (probV_nonneg k v))
              (hφ0_feas.1 _).1) hC_pos.le
      calc (1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a (T : ℤ) : ℝ))
          = (∑ v : Fin k → Fin 5, ((if isNon2 v ∧ ¬ isBoolV v then probV k v else 0) +
              (if isBoolV v ∧ P1 (vToBool v) then probV k v else 0))) * ((1 / 8 : ℝ) * C) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
            rw [sum_probV_bool_filter P1]
            unfold PslackR subsetSumLeCount; ring
        _ = ∑ v : Fin k → Fin 5, (((if isNon2 v ∧ ¬ isBoolV v then probV k v else 0) +
              (if isBoolV v ∧ P1 (vToBool v) then probV k v else 0)) * ((1 / 8 : ℝ) * C)) := by
            rw [Finset.sum_mul]
        _ ≤ _ := Finset.sum_le_sum fun v _ => hpt v
    -- t0 = 2 (normal-): lower bound by -(1/8) * C * (Pslack + Punit * N_≤(T - 1))
    have ht0_2 : -(1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a ((T : ℤ) - 1) : ℝ)) ≤
        ∑ v : Fin k → Fin 5,
          (p0Q 2 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (2, v)) *
            ((r0Q k A K 2 : ℝ) - (rLastQ k A : ℝ)) := by
      have hp0 : (p0Q 2 : ℝ) = 1 / 8 := by norm_num [p0Q]
      have hr : (r0Q k A K 2 : ℝ) - (rLastQ k A : ℝ) = -C := by
        dsimp only [C]; unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
      simp_rw [hp0, hr]
      let P2 : (Fin k → Bool) → Prop := fun x =>
        ((∑ j : Fin k, if x j then a j else 0 : ℕ) : ℤ) ≤ (T : ℤ) - 1
      have hpt : ∀ v : Fin k → Fin 5,
          ((if isNon2 v ∧ ¬ isBoolV v then probV k v else 0) +
           (if isBoolV v ∧ P2 (vToBool v) then probV k v else 0)) * (-(1 / 8 : ℝ) * C) ≤
          (1 / 8 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (2, v)) * (-C) := by
        intro v
        by_cases hnon2 : isNon2 v
        · by_cases hb : isBoolV v
          · have hnot1 : ¬ (isNon2 v ∧ ¬ isBoolV v) := fun h => h.2 hb
            rw [ite_eq_right_iff.mpr (fun h => (hnot1 h).elim), zero_add]
            by_cases hP2 : P2 (vToBool v)
            · rw [ite_eq_left_iff.mpr (fun h => (h ⟨hb, hP2⟩).elim)]
              have hφ1 := (hφ0_feas.1 ((profileEquiv a T K).symm (2, v))).2
              have hnn : 0 ≤ (1 / 8 : ℝ) * probV k v * C := mul_nonneg (mul_nonneg (by norm_num) (probV_nonneg k v)) hC_pos.le
              nlinarith only [hφ1, hnn]
            · rw [ite_eq_right_iff.mpr (fun h => (hP2 h.2).elim), zero_mul]
              have hφ0 : φ 0 ((profileEquiv a T K).symm (2, v)) = 0 := by
                apply hcs.2.1
                rw [← boolToV_vToBool hb, virtualValue_normalMinus_bool hk ha T K lam]
                have hge : (T : ℝ) ≤ ∑ j : Fin k, if vToBool v j then (a j : ℝ) else 0 := by
                  have hnat : (T : ℤ) ≤ ((∑ j : Fin k, if vToBool v j then a j else 0 : ℕ) : ℤ) := by
                    dsimp only [P2] at hP2; omega
                  have hcast : (T : ℝ) ≤ ((∑ j : Fin k, if vToBool v j then a j else 0 : ℕ) : ℝ) := by
                    exact_mod_cast hnat
                  simpa [Nat.cast_sum] using hcast
                have he1 := (abs_le.mp (herr.1 (vToBool v))).2
                have he2 : (200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ)) * ((A : ℝ) - ∑ j : Fin k, lam (auxAction j)) ≤
                    4242 / 100000 := by
                  have hcoeff_nn : 0 ≤ 200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ) := by linarith
                  have hmul := mul_le_mul_of_nonneg_left (le_abs_self ((A : ℝ) - ∑ j : Fin k, lam (auxAction j))) hcoeff_nn
                  linarith [herr.2.1]
                have hlamC : 0 ≤ lam lastAction * (100 * (A : ℝ) + 1 - (epsQ k : ℝ)) :=
                  mul_nonneg (hlam_nn lastAction) hC_pos.le
                linarith
              rw [hφ0]; exact le_of_eq (by ring)
          · have h1 : isNon2 v ∧ ¬ isBoolV v := ⟨hnon2, hb⟩
            have hnot2 : ¬ (isBoolV v ∧ P2 (vToBool v)) := fun h => hb h.1
            rw [ite_eq_left_iff.mpr (fun h => (h h1).elim),
              ite_eq_right_iff.mpr (fun h => (hnot2 h).elim), add_zero]
            have hφ1 := (hφ0_feas.1 ((profileEquiv a T K).symm (2, v))).2
            have hnn : 0 ≤ (1 / 8 : ℝ) * probV k v * C := mul_nonneg (mul_nonneg (by norm_num) (probV_nonneg k v)) hC_pos.le
            nlinarith only [hφ1, hnn]
        · have hnot1 : ¬ (isNon2 v ∧ ¬ isBoolV v) := fun h => hnon2 h.1
          have hnot2 : ¬ (isBoolV v ∧ P2 (vToBool v)) := fun h => hnon2 (isBoolV_imp_isNon2 h.1)
          rw [ite_eq_right_iff.mpr (fun h => (hnot1 h).elim),
            ite_eq_right_iff.mpr (fun h => (hnot2 h).elim), add_zero, zero_mul]
          unfold isNon2 at hnon2; push Not at hnon2
          rcases hnon2 with ⟨j₀, hj₀⟩
          have hφ0 : φ 0 ((profileEquiv a T K).symm (2, v)) = 0 :=
            hcs.2.1 _ (virtualValue_neg_of_nonpin_type2 hk ha hT hK1 hK2 hlam_nn hlam_opt (by decide) j₀ hj₀)
          rw [hφ0]; exact le_of_eq (by ring)
      calc -(1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a ((T : ℤ) - 1) : ℝ))
          = (∑ v : Fin k → Fin 5, ((if isNon2 v ∧ ¬ isBoolV v then probV k v else 0) +
              (if isBoolV v ∧ P2 (vToBool v) then probV k v else 0))) * (-(1 / 8 : ℝ) * C) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
            rw [sum_probV_bool_filter P2]
            unfold PslackR subsetSumLeCount; ring
        _ = ∑ v : Fin k → Fin 5, (((if isNon2 v ∧ ¬ isBoolV v then probV k v else 0) +
              (if isBoolV v ∧ P2 (vToBool v) then probV k v else 0)) * (-(1 / 8 : ℝ) * C)) := by
            rw [Finset.sum_mul]
        _ ≤ _ := Finset.sum_le_sum fun v _ => hpt v
    -- t0 = 3 (anchor): lower bound by -(1/8) * C * Punit * (K - 1/2)
    have ht0_3 : -(1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((K : ℝ) - 1 / 2) ≤
        ∑ v : Fin k → Fin 5,
          (p0Q 3 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (3, v)) *
            ((r0Q k A K 3 : ℝ) - (rLastQ k A : ℝ)) := by
      have hp0 : (p0Q 3 : ℝ) = 1 / 8 := by norm_num [p0Q]
      have hr : (r0Q k A K 3 : ℝ) - (rLastQ k A : ℝ) = -(BanchorQ k A K : ℝ) := by
        unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
      have hB_pos : (0 : ℝ) < (BanchorQ k A K : ℝ) := by exact_mod_cast BanchorQ_pos hk hK1
      simp_rw [hp0, hr]
      have hpt : ∀ v : Fin k → Fin 5,
          (if isNon2 v then probV k v else 0) * (-(1 / 8 : ℝ) * (BanchorQ k A K : ℝ)) ≤
          (1 / 8 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (3, v)) * (-(BanchorQ k A K : ℝ)) := by
        intro v
        by_cases hnon2 : isNon2 v
        · rw [ite_eq_left_iff.mpr (fun h => (h hnon2).elim)]
          have hφ1 := (hφ0_feas.1 ((profileEquiv a T K).symm (3, v))).2
          have hnn : 0 ≤ (1 / 8 : ℝ) * probV k v * (BanchorQ k A K : ℝ) :=
            mul_nonneg (mul_nonneg (by norm_num) (probV_nonneg k v)) hB_pos.le
          nlinarith only [hφ1, hnn]
        · rw [ite_eq_right_iff.mpr (fun h => (hnon2 h).elim), zero_mul]
          unfold isNon2 at hnon2; push Not at hnon2
          rcases hnon2 with ⟨j₀, hj₀⟩
          have hφ0 : φ 0 ((profileEquiv a T K).symm (3, v)) = 0 :=
            hcs.2.1 _ (virtualValue_neg_of_nonpin_type2 hk ha hT hK1 hK2 hlam_nn hlam_opt (by decide) j₀ hj₀)
          rw [hφ0]; exact le_of_eq (by ring)
      have hPB : (Pnon2Q k : ℝ) * (BanchorQ k A K : ℝ) = C * (PunitQ k : ℝ) * ((K : ℝ) - 1 / 2) := by
        have hQ := BanchorQ_mul_Pnon2Q (k := k) (A := A) (K := K)
        have hR : ((Pnon2Q k * BanchorQ k A K : ℚ) : ℝ) =
            (((100 * (APos A : ℚ) + 1 - epsQ k) * PunitQ k * ((K : ℚ) - 1 / 2) : ℚ) : ℝ) := by
          exact_mod_cast hQ
        rw [APos_eq hA] at hR
        push_cast at hR
        dsimp only [C]
        linarith
      calc -(1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((K : ℝ) - 1 / 2)
          = (Pnon2Q k : ℝ) * (-(1 / 8 : ℝ) * (BanchorQ k A K : ℝ)) := by linarith
        _ = (∑ v : Fin k → Fin 5, if isNon2 v then probV k v else 0) * (-(1 / 8 : ℝ) * (BanchorQ k A K : ℝ)) := by
            rw [← Finset.sum_filter, sum_probV_non2]
        _ = ∑ v : Fin k → Fin 5, ((if isNon2 v then probV k v else 0) * (-(1 / 8 : ℝ) * (BanchorQ k A K : ℝ))) := by
            rw [Finset.sum_mul]
        _ ≤ _ := Finset.sum_le_sum fun v _ => hpt v
    -- t0 = 4 (probe): lower bound by -(1/8) * eps = -Punit / 8000
    have ht0_4 : -(PunitQ k : ℝ) / 8000 ≤
        ∑ v : Fin k → Fin 5,
          (p0Q 4 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (4, v)) *
            ((r0Q k A K 4 : ℝ) - (rLastQ k A : ℝ)) := by
      have hp0 : (p0Q 4 : ℝ) = 1 / 8 := by norm_num [p0Q]
      have hr : (r0Q k A K 4 : ℝ) - (rLastQ k A : ℝ) = -(epsQ k : ℝ) := by
        unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
      have heps_eq : (epsQ k : ℝ) = (PunitQ k : ℝ) / 1000 := by unfold epsQ; push_cast; rfl
      simp_rw [hp0, hr]
      calc -(PunitQ k : ℝ) / 8000
          = (∑ v : Fin k → Fin 5, probV k v) * (-(1 / 8 : ℝ) * (epsQ k : ℝ)) := by
            rw [sum_probV_eq_one, heps_eq]; ring
        _ = ∑ v : Fin k → Fin 5, (probV k v * (-(1 / 8 : ℝ) * (epsQ k : ℝ))) := by rw [Finset.sum_mul]
        _ ≤ ∑ v : Fin k → Fin 5, (1 / 8 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (4, v)) * (-(epsQ k : ℝ)) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hφ1 := (hφ0_feas.1 ((profileEquiv a T K).symm (4, v))).2
            have hnn : 0 ≤ (1 / 8 : ℝ) * probV k v * (epsQ k : ℝ) :=
              mul_nonneg (mul_nonneg (by norm_num) (probV_nonneg k v)) heps_pos.le
            nlinarith only [hφ1, hnn]
    rw [Fin.sum_univ_five] at hcs_last
    have hdiff_count := subsetSumCount_eq_sub_le a T
    have hyesR : (K : ℝ) ≤ (subsetSumCount a T : ℝ) := by exact_mod_cast hyes
    have hcombine : (1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((subsetSumCount a T : ℝ) - (K : ℝ) + 1 / 2) -
        (PunitQ k : ℝ) / 8000 ≤ 0 := by
      have hsum_ge :
          (1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a (T : ℤ) : ℝ)) +
          (-(1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a ((T : ℤ) - 1) : ℝ))) +
          (-(1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((K : ℝ) - 1 / 2)) +
          (-(PunitQ k : ℝ) / 8000) ≤ 0 := by linarith
      have halg :
          (1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a (T : ℤ) : ℝ)) +
          (-(1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a ((T : ℤ) - 1) : ℝ))) +
          (-(1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((K : ℝ) - 1 / 2)) =
          (1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((subsetSumCount a T : ℝ) - (K : ℝ) + 1 / 2) := by
        rw [hdiff_count]; ring
      linarith
    have hC_ge : 100 ≤ C := by dsimp only [C]; linarith
    have hpos_prod : (100 / 16 : ℝ) * (PunitQ k : ℝ) ≤
        (1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((subsetSumCount a T : ℝ) - (K : ℝ) + 1 / 2) := by
      have h1 : (100 / 8 : ℝ) * (PunitQ k : ℝ) ≤ (1 / 8 : ℝ) * C * (PunitQ k : ℝ) := by
        nlinarith only [hC_ge, hPunit_pos]
      have h2 : (1 / 2 : ℝ) ≤ (subsetSumCount a T : ℝ) - (K : ℝ) + 1 / 2 := by linarith
      nlinarith only [h1, h2, hPunit_pos]
    linarith
  have hvirt : I.virtualValue lam (thetaStar a T K) = (epsQ k : ℝ) / (10000 * (A : ℝ)) := by
    rw [virtualValue_thetaStar hk ha T K lam, hlam_zero]
    ring
  refine ⟨hlam_zero, hvirt, fun φ hφ => ?_⟩
  obtain ⟨hφ0_feas, hφ0_opt⟩ := hred.2 φ hφ
  have hcs := I.complementary_slackness hlam_nn hlam_opt hφ0_feas hφ0_opt
  apply hcs.1
  rw [hvirt]
  positivity

/-- Lemma 4 (Case NO): If `subsetSumCount a T < K`, then every optimal dual `λ*` satisfies
`1 / (500 A) < λ*_{k+1}` and `w_0(θ*; λ*) < -ε / (1000 A) < 0`, and every optimal persuasive
policy `φ*` of `unnormInstance a T K` satisfies `φ*_0(θ*) = 0`. -/
lemma phase_transition_no {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    (hno : subsetSumCount a T < K)
    {lam : OtherAction (unnormInstance a T K) → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_opt : (unnormInstance a T K).dualObj lam = (unnormInstance a T K).OPT_red) :
    1 / (500 * (totalWeight a : ℝ)) < lam lastAction ∧
    (unnormInstance a T K).virtualValue lam (thetaStar a T K) <
      -(epsQ k : ℝ) / (1000 * (totalWeight a : ℝ)) ∧
    (∀ φ : Policy (unnormInstance a T K), (unnormInstance a T K).IsOptimal φ →
      φ 0 (thetaStar a T K) = 0) := by
  let I := unnormInstance a T K
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have heps_pos : (0 : ℝ) < (epsQ k : ℝ) := by exact_mod_cast epsQ_pos k
  have heps_le : (epsQ k : ℝ) ≤ 1 / 8000 := epsQ_le_real hk
  have hPunit_pos : (0 : ℝ) < (PunitQ k : ℝ) := by exact_mod_cast PunitQ_pos k
  have herr := pinning_error_bounds hk ha hT hK1 hK2 hlam_nn hlam_opt
  have hslack_anc := virtualValue_pos_slack_and_anchor hk ha hT hK1 hK2 hlam_nn hlam_opt
  have hred := I.reduction_opt_eq (by change 2 ≤ k + 2; omega)
    (unnormInstance_s0_pos hk ha T K)
    (fun i hi t => by
      dsimp only [I, unnormInstance]
      have hi0 : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [hi0])
  have hlam_gt : 1 / (500 * (A : ℝ)) < lam lastAction := by
    by_contra hle
    push Not at hle
    have hanc := hslack_anc.2 hle
    obtain ⟨φ, hφ_opt⟩ := I.exists_isOptimal
    obtain ⟨hφ0_feas, hφ0_opt⟩ := hred.2 φ hφ_opt
    have hcs := I.complementary_slackness hlam_nn hlam_opt hφ0_feas hφ0_opt
    have hic_last := hφ0_feas.2 lastAction
    rw [sum_profile_eq] at hic_last
    have hrew : ∀ (t0 : Fin 5) (v : Fin k → Fin 5),
        I.priorProb ((profileEquiv a T K).symm (t0, v)) *
          φ 0 ((profileEquiv a T K).symm (t0, v)) *
          ((I.receiverPayoff 0 ((profileEquiv a T K).symm (t0, v) 0) : ℝ) -
           (I.receiverPayoff lastAction.1 ((profileEquiv a T K).symm (t0, v) lastAction.1) : ℝ)) =
        (p0Q t0 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (t0, v)) *
          ((r0Q k A K t0 : ℝ) - (rLastQ k A : ℝ)) := by
      intro t0 v
      rw [unnormInstance_priorProb, unnormInstance_r0]
      change _ * _ * (_ - ((unnormInstance a T K).receiverPayoff (lastIdx k)
        ((profileEquiv a T K).symm (t0, v) (lastIdx k)) : ℝ)) = _
      rw [unnormInstance_rLast]; rfl
    simp_rw [hrew] at hic_last
    let C : ℝ := 100 * (A : ℝ) + 1 - (epsQ k : ℝ)
    have hC_pos : 0 < C := by dsimp only [C]; linarith
    have hlast_prod : lam lastAction * C ≤ 202 / 1000 := by
      have hA_ne : (A : ℝ) ≠ 0 := by linarith
      calc lam lastAction * C
          ≤ (1 / (500 * (A : ℝ))) * (101 * (A : ℝ)) :=
            mul_le_mul hle (by dsimp only [C]; linarith) hC_pos.le (by positivity)
        _ = 202 / 1000 := by field_simp [hA_ne]; ring
    -- t0 = 0: contribution = 0
    have ht0_0 : ∑ v : Fin k → Fin 5,
        (p0Q 0 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (0, v)) *
          ((r0Q k A K 0 : ℝ) - (rLastQ k A : ℝ)) = 0 :=
      Finset.sum_eq_zero fun v _ => by unfold r0Q rLastQ; ring
    -- t0 = 1 (normal+): upper bound by (1/8) * C * (Pslack + Punit * N_≤(T))
    have ht0_1 : ∑ v : Fin k → Fin 5,
        (p0Q 1 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (1, v)) *
          ((r0Q k A K 1 : ℝ) - (rLastQ k A : ℝ)) ≤
        (1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a (T : ℤ) : ℝ)) := by
      have hp0 : (p0Q 1 : ℝ) = 1 / 8 := by norm_num [p0Q]
      have hr : (r0Q k A K 1 : ℝ) - (rLastQ k A : ℝ) = C := by
        dsimp only [C]; unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
      simp_rw [hp0, hr]
      let P1 : (Fin k → Bool) → Prop := fun x =>
        ((∑ j : Fin k, if x j then a j else 0 : ℕ) : ℤ) ≤ (T : ℤ)
      have hpt : ∀ v : Fin k → Fin 5,
          (1 / 8 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (1, v)) * C ≤
          ((if isNon2 v ∧ ¬ isBoolV v then probV k v else 0) +
           (if isBoolV v ∧ P1 (vToBool v) then probV k v else 0)) * ((1 / 8 : ℝ) * C) := by
        intro v
        by_cases hnon2 : isNon2 v
        · by_cases hb : isBoolV v
          · have hnot1 : ¬ (isNon2 v ∧ ¬ isBoolV v) := fun h => h.2 hb
            rw [ite_eq_right_iff.mpr (fun h => (hnot1 h).elim), zero_add]
            by_cases hP1 : P1 (vToBool v)
            · rw [ite_eq_left_iff.mpr (fun h => (h ⟨hb, hP1⟩).elim)]
              have hφ1 := (hφ0_feas.1 ((profileEquiv a T K).symm (1, v))).2
              have hnn : 0 ≤ (1 / 8 : ℝ) * probV k v * C := mul_nonneg (mul_nonneg (by norm_num) (probV_nonneg k v)) hC_pos.le
              nlinarith only [hφ1, hnn]
            · rw [ite_eq_right_iff.mpr (fun h => (hP1 h.2).elim), zero_mul]
              have hφ0 : φ 0 ((profileEquiv a T K).symm (1, v)) = 0 := by
                apply hcs.2.1
                rw [← boolToV_vToBool hb, virtualValue_normalPlus_bool hk ha T K lam]
                have hge : (T : ℝ) + 1 ≤ ∑ j : Fin k, if vToBool v j then (a j : ℝ) else 0 := by
                  have hnat : (T : ℤ) + 1 ≤ ((∑ j : Fin k, if vToBool v j then a j else 0 : ℕ) : ℤ) := by
                    dsimp only [P1] at hP1; omega
                  have hcast : (T : ℝ) + 1 ≤ ((∑ j : Fin k, if vToBool v j then a j else 0 : ℕ) : ℝ) := by
                    exact_mod_cast hnat
                  simpa [Nat.cast_sum] using hcast
                have he := (abs_le.mp (herr.1 (vToBool v))).2
                dsimp only [C] at hlast_prod
                linarith
              rw [hφ0]; exact le_of_eq (by ring)
          · have h1 : isNon2 v ∧ ¬ isBoolV v := ⟨hnon2, hb⟩
            have hnot2 : ¬ (isBoolV v ∧ P1 (vToBool v)) := fun h => hb h.1
            rw [ite_eq_left_iff.mpr (fun h => (h h1).elim),
              ite_eq_right_iff.mpr (fun h => (hnot2 h).elim), add_zero]
            have hφ1 := (hφ0_feas.1 ((profileEquiv a T K).symm (1, v))).2
            have hnn : 0 ≤ (1 / 8 : ℝ) * probV k v * C := mul_nonneg (mul_nonneg (by norm_num) (probV_nonneg k v)) hC_pos.le
            nlinarith only [hφ1, hnn]
        · have hnot1 : ¬ (isNon2 v ∧ ¬ isBoolV v) := fun h => hnon2 h.1
          have hnot2 : ¬ (isBoolV v ∧ P1 (vToBool v)) := fun h => hnon2 (isBoolV_imp_isNon2 h.1)
          rw [ite_eq_right_iff.mpr (fun h => (hnot1 h).elim),
            ite_eq_right_iff.mpr (fun h => (hnot2 h).elim), add_zero, zero_mul]
          unfold isNon2 at hnon2; push Not at hnon2
          rcases hnon2 with ⟨j₀, hj₀⟩
          have hφ0 : φ 0 ((profileEquiv a T K).symm (1, v)) = 0 :=
            hcs.2.1 _ (virtualValue_neg_of_nonpin_type2 hk ha hT hK1 hK2 hlam_nn hlam_opt (by decide) j₀ hj₀)
          rw [hφ0]; exact le_of_eq (by ring)
      calc ∑ v : Fin k → Fin 5, (1 / 8 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (1, v)) * C
          ≤ ∑ v : Fin k → Fin 5, (((if isNon2 v ∧ ¬ isBoolV v then probV k v else 0) +
              (if isBoolV v ∧ P1 (vToBool v) then probV k v else 0)) * ((1 / 8 : ℝ) * C)) :=
            Finset.sum_le_sum fun v _ => hpt v
        _ = (∑ v : Fin k → Fin 5, ((if isNon2 v ∧ ¬ isBoolV v then probV k v else 0) +
              (if isBoolV v ∧ P1 (vToBool v) then probV k v else 0))) * ((1 / 8 : ℝ) * C) := by
            rw [← Finset.sum_mul]
        _ = (1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a (T : ℤ) : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
            rw [sum_probV_bool_filter P1]
            unfold PslackR subsetSumLeCount; ring
    -- t0 = 2 (normal-): upper bound by -(1/8) * C * (Pslack + Punit * N_≤(T - 1))
    have ht0_2 : ∑ v : Fin k → Fin 5,
        (p0Q 2 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (2, v)) *
          ((r0Q k A K 2 : ℝ) - (rLastQ k A : ℝ)) ≤
        -(1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a ((T : ℤ) - 1) : ℝ)) := by
      have hp0 : (p0Q 2 : ℝ) = 1 / 8 := by norm_num [p0Q]
      have hr : (r0Q k A K 2 : ℝ) - (rLastQ k A : ℝ) = -C := by
        dsimp only [C]; unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
      simp_rw [hp0, hr]
      let P2 : (Fin k → Bool) → Prop := fun x =>
        ((∑ j : Fin k, if x j then a j else 0 : ℕ) : ℤ) ≤ (T : ℤ) - 1
      have hpt : ∀ v : Fin k → Fin 5,
          (1 / 8 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (2, v)) * (-C) ≤
          ((if isNon2 v ∧ ¬ isBoolV v then probV k v else 0) +
           (if isBoolV v ∧ P2 (vToBool v) then probV k v else 0)) * (-(1 / 8 : ℝ) * C) := by
        intro v
        by_cases h1 : isNon2 v ∧ ¬ isBoolV v
        · have hnot2 : ¬ (isBoolV v ∧ P2 (vToBool v)) := fun h => h1.2 h.1
          rw [ite_eq_left_iff.mpr (fun h => (h h1).elim),
            ite_eq_right_iff.mpr (fun h => (hnot2 h).elim), add_zero]
          have hφ1 : φ 0 ((profileEquiv a T K).symm (2, v)) = 1 :=
            hcs.1 _ (hanc.1 v h1.1 h1.2)
          rw [hφ1]; exact le_of_eq (by ring)
        · rw [ite_eq_right_iff.mpr (fun h => (h1 h).elim), zero_add]
          by_cases h2 : isBoolV v ∧ P2 (vToBool v)
          · rw [ite_eq_left_iff.mpr (fun h => (h h2).elim)]
            have hφ1 : φ 0 ((profileEquiv a T K).symm (2, v)) = 1 := by
              apply hcs.1
              rw [← boolToV_vToBool h2.1, virtualValue_normalMinus_bool hk ha T K lam]
              have hleT : (∑ j : Fin k, if vToBool v j then (a j : ℝ) else 0) ≤ (T : ℝ) - 1 := by
                have hnat : ((∑ j : Fin k, if vToBool v j then a j else 0 : ℕ) : ℤ) ≤ (T : ℤ) - 1 := h2.2
                have hcast : ((∑ j : Fin k, if vToBool v j then a j else 0 : ℕ) : ℝ) ≤ (T : ℝ) - 1 := by
                  exact_mod_cast hnat
                simpa [Nat.cast_sum] using hcast
              have he1 := (abs_le.mp (herr.1 (vToBool v))).1
              have he2 : -(4242 / 100000 : ℝ) ≤
                  (200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ)) * ((A : ℝ) - ∑ j : Fin k, lam (auxAction j)) := by
                have hcoeff_nn : 0 ≤ 200 * (A : ℝ) + 2 - 2 * (epsQ k : ℝ) := by linarith
                have hmul := mul_le_mul_of_nonneg_left (neg_abs_le ((A : ℝ) - ∑ j : Fin k, lam (auxAction j))) hcoeff_nn
                linarith [herr.2.1]
              dsimp only [C] at hlast_prod
              linarith
            rw [hφ1]; exact le_of_eq (by ring)
          · rw [ite_eq_right_iff.mpr (fun h => (h2 h).elim), zero_mul]
            exact mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (mul_nonneg (by norm_num) (probV_nonneg k v)) (hφ0_feas.1 _).1) (by linarith)
      calc ∑ v : Fin k → Fin 5, (1 / 8 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (2, v)) * (-C)
          ≤ ∑ v : Fin k → Fin 5, (((if isNon2 v ∧ ¬ isBoolV v then probV k v else 0) +
              (if isBoolV v ∧ P2 (vToBool v) then probV k v else 0)) * (-(1 / 8 : ℝ) * C)) :=
            Finset.sum_le_sum fun v _ => hpt v
        _ = (∑ v : Fin k → Fin 5, ((if isNon2 v ∧ ¬ isBoolV v then probV k v else 0) +
              (if isBoolV v ∧ P2 (vToBool v) then probV k v else 0))) * (-(1 / 8 : ℝ) * C) := by
            rw [← Finset.sum_mul]
        _ = -(1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a ((T : ℤ) - 1) : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
            rw [sum_probV_bool_filter P2]
            unfold PslackR subsetSumLeCount; ring
    -- t0 = 3 (anchor): upper bound by -(1/8) * C * Punit * (K - 1/2)
    have ht0_3 : ∑ v : Fin k → Fin 5,
        (p0Q 3 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (3, v)) *
          ((r0Q k A K 3 : ℝ) - (rLastQ k A : ℝ)) ≤
        -(1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((K : ℝ) - 1 / 2) := by
      have hp0 : (p0Q 3 : ℝ) = 1 / 8 := by norm_num [p0Q]
      have hr : (r0Q k A K 3 : ℝ) - (rLastQ k A : ℝ) = -(BanchorQ k A K : ℝ) := by
        unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
      have hB_pos : (0 : ℝ) < (BanchorQ k A K : ℝ) := by exact_mod_cast BanchorQ_pos hk hK1
      simp_rw [hp0, hr]
      have hpt : ∀ v : Fin k → Fin 5,
          (1 / 8 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (3, v)) * (-(BanchorQ k A K : ℝ)) ≤
          (if isNon2 v then probV k v else 0) * (-(1 / 8 : ℝ) * (BanchorQ k A K : ℝ)) := by
        intro v
        by_cases hnon2 : isNon2 v
        · rw [ite_eq_left_iff.mpr (fun h => (h hnon2).elim)]
          have hφ1 : φ 0 ((profileEquiv a T K).symm (3, v)) = 1 :=
            hcs.1 _ (hanc.2 v hnon2)
          rw [hφ1]; exact le_of_eq (by ring)
        · rw [ite_eq_right_iff.mpr (fun h => (hnon2 h).elim), zero_mul]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg (by norm_num) (probV_nonneg k v)) (hφ0_feas.1 _).1) (by linarith)
      have hPB : (Pnon2Q k : ℝ) * (BanchorQ k A K : ℝ) = C * (PunitQ k : ℝ) * ((K : ℝ) - 1 / 2) := by
        have hQ := BanchorQ_mul_Pnon2Q (k := k) (A := A) (K := K)
        have hR : ((Pnon2Q k * BanchorQ k A K : ℚ) : ℝ) =
            (((100 * (APos A : ℚ) + 1 - epsQ k) * PunitQ k * ((K : ℚ) - 1 / 2) : ℚ) : ℝ) := by
          exact_mod_cast hQ
        rw [APos_eq hA] at hR; push_cast at hR; dsimp only [C]; linarith
      calc ∑ v : Fin k → Fin 5, (1 / 8 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (3, v)) * (-(BanchorQ k A K : ℝ))
          ≤ ∑ v : Fin k → Fin 5, ((if isNon2 v then probV k v else 0) * (-(1 / 8 : ℝ) * (BanchorQ k A K : ℝ))) :=
            Finset.sum_le_sum fun v _ => hpt v
        _ = (∑ v : Fin k → Fin 5, if isNon2 v then probV k v else 0) * (-(1 / 8 : ℝ) * (BanchorQ k A K : ℝ)) := by
            rw [← Finset.sum_mul]
        _ = (Pnon2Q k : ℝ) * (-(1 / 8 : ℝ) * (BanchorQ k A K : ℝ)) := by
            rw [← Finset.sum_filter, sum_probV_non2]
        _ = -(1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((K : ℝ) - 1 / 2) := by linarith
    -- t0 = 4 (probe): upper bound by 0
    have ht0_4 : ∑ v : Fin k → Fin 5,
        (p0Q 4 : ℝ) * probV k v * φ 0 ((profileEquiv a T K).symm (4, v)) *
          ((r0Q k A K 4 : ℝ) - (rLastQ k A : ℝ)) ≤ 0 := by
      refine Finset.sum_nonpos fun v _ => ?_
      have hp0 : (p0Q 4 : ℝ) = 1 / 8 := by norm_num [p0Q]
      have hr : (r0Q k A K 4 : ℝ) - (rLastQ k A : ℝ) = -(epsQ k : ℝ) := by
        unfold r0Q rLastQ; rw [APos_eq hA]; push_cast; ring
      rw [hp0, hr]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by norm_num) (probV_nonneg k v)) (hφ0_feas.1 _).1) (by linarith)
    rw [Fin.sum_univ_five] at hic_last
    have hdiff_count := subsetSumCount_eq_sub_le a T
    have hnoR : (subsetSumCount a T : ℝ) ≤ (K : ℝ) - 1 := by
      have : subsetSumCount a T + 1 ≤ K := hno
      have hcast : (subsetSumCount a T : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast this
      linarith
    have hcombine : 0 ≤ (1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((subsetSumCount a T : ℝ) - (K : ℝ) + 1 / 2) := by
      have halg :
          (1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a (T : ℤ) : ℝ)) +
          (-(1 / 8 : ℝ) * C * (PslackR k + (PunitQ k : ℝ) * (subsetSumLeCount a ((T : ℤ) - 1) : ℝ))) +
          (-(1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((K : ℝ) - 1 / 2)) =
          (1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((subsetSumCount a T : ℝ) - (K : ℝ) + 1 / 2) := by
        rw [hdiff_count]; ring
      linarith
    have hneg_prod : (1 / 8 : ℝ) * C * (PunitQ k : ℝ) * ((subsetSumCount a T : ℝ) - (K : ℝ) + 1 / 2) < 0 := by
      have h1 : 0 < (1 / 8 : ℝ) * C * (PunitQ k : ℝ) := by positivity
      have h2 : (subsetSumCount a T : ℝ) - (K : ℝ) + 1 / 2 ≤ -(1 / 2 : ℝ) := by linarith
      nlinarith only [h1, h2]
    linarith
  have hvirt : I.virtualValue lam (thetaStar a T K) < -(epsQ k : ℝ) / (1000 * (A : ℝ)) := by
    rw [virtualValue_thetaStar hk ha T K lam]
    have h1 : 1 / (10000 * (A : ℝ)) - lam lastAction < -1 / (1000 * (A : ℝ)) := by
      have hA_ne : (A : ℝ) ≠ 0 := by linarith
      have hdiff : 1 / (10000 * (A : ℝ)) - 1 / (500 * (A : ℝ)) = -19 / (10000 * (A : ℝ)) := by
        field_simp [hA_ne]; ring
      have hlt2 : -19 / (10000 * (A : ℝ)) < -1 / (1000 * (A : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hmul := mul_lt_mul_of_pos_left h1 heps_pos
    have hrew : (epsQ k : ℝ) * (-1 / (1000 * (A : ℝ))) = -(epsQ k : ℝ) / (1000 * (A : ℝ)) := by ring
    linarith
  refine ⟨hlam_gt, hvirt, fun φ hφ => ?_⟩
  obtain ⟨hφ0_feas, hφ0_opt⟩ := hred.2 φ hφ
  have hcs := I.complementary_slackness hlam_nn hlam_opt hφ0_feas hφ0_opt
  apply hcs.2.1
  have hneg : -(epsQ k : ℝ) / (1000 * (A : ℝ)) < 0 := by
    rw [neg_div]; exact neg_lt_zero.mpr (by positivity)
  linarith

/-! ## Section 8: Theorems 1, 2, and 3 on `[0, 1]`-Normalized `reduceInstance` -/

/-- Theorem 1 (Exact Separation on `[0, 1]`-Normalized Explicit Persuasion Instances). -/
theorem theorem1_exact_separation {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k) :
    let I := reduceInstance a T K
    I.IsNormalized ∧
    I.numActions = k + 2 ∧
    (∀ i, I.numTypes i ≤ 5) ∧
    I.encodingSize ≤ 15 * (k + 2) * (4 * k * natBitLen (8 * k) + 14 * natBitLen (totalWeight a) + 160) ∧
    (1 / 16 : ℝ) ≤ I.priorProb (thetaStar a T K) ∧
    (∃ φ : Policy I, I.IsOptimal φ) ∧
    (∀ φ : Policy I, I.IsOptimal φ →
      (K ≤ subsetSumCount a T → φ 0 (thetaStar a T K) = 1) ∧
      (subsetSumCount a T < K → φ 0 (thetaStar a T K) = 0)) := by
  intro I
  have hinv := (unnormInstance a T K).affineNormalize_invariance
    (shiftQ k (totalWeight a)) (DrQ k (totalWeight a)) (DsQ k (totalWeight a))
    (DrQ_pos k (totalWeight a)) (DsQ_pos k (totalWeight a))
  obtain ⟨lam, hlam_nn, hlam_opt⟩ := unnormInstance_exists_optimal_dual hk ha T K
  refine ⟨reduceInstance_isNormalized hk ha hT hK1 hK2, rfl,
    fun i => by change numTypesVec k i ≤ 5; unfold numTypesVec; split_ifs <;> omega,
    reduceInstance_encodingSize_bound hk ha hT hK1 hK2,
    priorProb_thetaStar_ge hk a T K,
    I.exists_isOptimal,
    fun φ hφ => ⟨fun hyes => ?_, fun hno => ?_⟩⟩
  · have hφ_un := (hinv.2.2.2.1 φ).mp hφ
    exact (phase_transition_yes hk ha hT hK1 hK2 hyes hlam_nn hlam_opt).2.2 φ hφ_un
  · have hφ_un := (hinv.2.2.2.1 φ).mp hφ
    exact (phase_transition_no hk ha hT hK1 hK2 hno hlam_nn hlam_opt).2.2 φ hφ_un

/-- Theorem 2 (Prior-Average TV-Close Separation): Any valid policy within prior-average TV
distance `1/32 - δ` of some exact optimal persuasive policy separates YES and NO instances
by `± 16 δ` around `1/2` at `θ*`. -/
theorem theorem2_tv_separation {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    {φhat φstar : Policy (reduceInstance a T K)}
    (hhat : (reduceInstance a T K).IsValidPolicy φhat)
    (hstar : (reduceInstance a T K).IsOptimal φstar)
    {δ : ℝ} (htv : (reduceInstance a T K).priorAvgTV φhat φstar ≤ 1 / 32 - δ) :
    (K ≤ subsetSumCount a T → 1 / 2 + 16 * δ ≤ φhat 0 (thetaStar a T K)) ∧
    (subsetSumCount a T < K → φhat 0 (thetaStar a T K) ≤ 1 / 2 - 16 * δ) := by
  have hp_ge : (1 / 16 : ℝ) ≤ (reduceInstance a T K).priorProb (thetaStar a T K) :=
    priorProb_thetaStar_ge hk a T K
  have hsingle : (reduceInstance a T K).priorProb (thetaStar a T K) *
      tvDist (fun i => φhat i (thetaStar a T K)) (fun i => φstar i (thetaStar a T K)) ≤
      (reduceInstance a T K).priorAvgTV φhat φstar :=
    Finset.single_le_sum
      (f := fun θ => (reduceInstance a T K).priorProb θ *
        tvDist (fun i => φhat i θ) (fun i => φstar i θ))
      (fun θ _ => mul_nonneg ((reduceInstance a T K).priorProb_nonneg θ) (tvDist_nonneg _ _))
      (Finset.mem_univ (thetaStar a T K))
  have habs_le : |φhat 0 (thetaStar a T K) - φstar 0 (thetaStar a T K)| ≤
      tvDist (fun i => φhat i (thetaStar a T K)) (fun i => φstar i (thetaStar a T K)) :=
    abs_sub_le_tvDist (hhat.2 (thetaStar a T K)) (hstar.1.1.2 (thetaStar a T K)) 0
  have hdiff_le : |φhat 0 (thetaStar a T K) - φstar 0 (thetaStar a T K)| ≤ 1 / 2 - 16 * δ := by
    have h1 : (1 / 16 : ℝ) * |φhat 0 (thetaStar a T K) - φstar 0 (thetaStar a T K)| ≤ 1 / 32 - δ :=
      calc (1 / 16 : ℝ) * |φhat 0 (thetaStar a T K) - φstar 0 (thetaStar a T K)|
          ≤ (reduceInstance a T K).priorProb (thetaStar a T K) *
              tvDist (fun i => φhat i (thetaStar a T K)) (fun i => φstar i (thetaStar a T K)) :=
            mul_le_mul hp_ge habs_le (abs_nonneg _) ((reduceInstance a T K).priorProb_nonneg _)
        _ ≤ (reduceInstance a T K).priorAvgTV φhat φstar := hsingle
        _ ≤ 1 / 32 - δ := htv
    linarith
  have hpin := (theorem1_exact_separation hk ha hT hK1 hK2).2.2.2.2.2.2 φstar hstar
  constructor
  · intro hyes
    rw [hpin.1 hyes] at hdiff_le
    linarith [(abs_le.mp hdiff_le).1]
  · intro hno
    rw [hpin.2 hno] at hdiff_le
    linarith [(abs_le.mp hdiff_le).2]

/-- Theorem 3 (Bicriteria Separation): Every `γ`-persuasive, `η`-optimal policy for
`reduceInstance a T K` with `η + 2104 k A γ ≤ τ(k, A)` satisfies `φ_0(θ*) ≥ 3/4` on YES
instances and `φ_0(θ*) ≤ 1/4` on NO instances. -/
theorem theorem3_bicriteria_separation {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 1 ≤ a j)
    {T K : ℕ} (hT : T ≤ totalWeight a) (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ k)
    {γ η : ℝ} (hγ : 0 ≤ γ)
    {φ : Policy (reduceInstance a T K)}
    (hpers : (reduceInstance a T K).IsApproxPersuasive γ φ)
    (hopt : (reduceInstance a T K).IsApproxOptimal η φ)
    (hgap : η + 2104 * (k : ℝ) * (totalWeight a : ℝ) * γ ≤ tau k (totalWeight a)) :
    (K ≤ subsetSumCount a T → 3 / 4 ≤ φ 0 (thetaStar a T K)) ∧
    (subsetSumCount a T < K → φ 0 (thetaStar a T K) ≤ 1 / 4) := by
  let Iu := unnormInstance a T K
  let I := reduceInstance a T K
  set A := totalWeight a
  have hA : 1 ≤ A := totalWeight_pos hk ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hinv := Iu.affineNormalize_invariance (shiftQ k A) (DrQ k A) (DsQ k A)
    (DrQ_pos k A) (DsQ_pos k A)
  obtain ⟨lam, hlam_nn, hlam_opt⟩ := unnormInstance_exists_optimal_dual hk ha T K
  have hbd := dual_apriori_bounds hk ha hT hK1 hK2 hlam_nn hlam_opt
  have hDr_pos : (0 : ℝ) < (DrQ k A : ℝ) := by exact_mod_cast DrQ_pos k A
  have hDs_pos : (0 : ℝ) < (DsQ k A : ℝ) := by exact_mod_cast DsQ_pos k A
  have hM_eq : (DsQ k A : ℝ) = (10 ^ 9 : ℝ) * (k : ℝ) ^ 2 * (A : ℝ) ^ 4 := by
    unfold DsQ MQ; rw [kPos_eq hk, APos_eq hA]; push_cast; rfl
  have hratio_lt : (DrQ k A : ℝ) / (DsQ k A : ℝ) < 2 := by
    rw [div_lt_iff₀ hDs_pos]
    unfold DrQ shiftQ
    rw [kPos_eq hk, APos_eq hA]
    push_cast
    change (DsQ k A : ℝ) + 10000 * (k : ℝ) * (A : ℝ) < 2 * (DsQ k A : ℝ)
    rw [hM_eq]
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
    have hA4 : (A : ℝ) ≤ (A : ℝ) ^ 4 := by
      have h3 : (1 : ℝ) ≤ (A : ℝ) ^ 3 := one_le_pow₀ hAR
      nlinarith only [hAR, h3]
    have hmul : (k : ℝ) * (A : ℝ) ≤ (k : ℝ) ^ 2 * (A : ℝ) ^ 4 :=
      mul_le_mul hk2 hA4 (by positivity) (by positivity)
    have hpos : 0 < (k : ℝ) * (A : ℝ) := by positivity
    linarith
  let lamT : OtherAction I → ℝ := fun j => ((DrQ k A : ℝ) / (DsQ k A : ℝ)) * lam j
  have hlamT_nn : ∀ j, 0 ≤ lamT j := fun j => mul_nonneg (div_nonneg hDr_pos.le hDs_pos.le) (hlam_nn j)
  have hlamT_sum : ∑ j : OtherAction I, lamT j ≤ 2104 * (k : ℝ) * (A : ℝ) := by
    have h1 : ∑ j : OtherAction Iu, lamT j =
        ((DrQ k A : ℝ) / (DsQ k A : ℝ)) * ∑ j : OtherAction Iu, lam j := by
      dsimp only [lamT]; rw [← Finset.mul_sum]
    have h2 : ∑ j : OtherAction Iu, lam j ≤ 1051 * (k : ℝ) * (A : ℝ) := by
      rw [sum_otherAction]; linarith [hbd.1, hbd.2]
    have hsum_nn : 0 ≤ ∑ j : OtherAction Iu, lam j := Finset.sum_nonneg fun j _ => hlam_nn j
    change ∑ j : OtherAction Iu, lamT j ≤ _
    rw [h1]
    have hmul : ((DrQ k A : ℝ) / (DsQ k A : ℝ)) * ∑ j : OtherAction Iu, lam j ≤
        2 * (1051 * (k : ℝ) * (A : ℝ)) :=
      mul_le_mul (le_of_lt hratio_lt) h2 hsum_nn (by norm_num)
    have hkA_nn : 0 ≤ (k : ℝ) * (A : ℝ) := by positivity
    linarith
  -- `I.OPT = I.dualObj lamT`
  have hred := Iu.reduction_opt_eq (by change 2 ≤ k + 2; omega)
    (unnormInstance_s0_pos hk ha T K)
    (fun i hi t => by
      dsimp only [Iu, unnormInstance]
      have hi0 : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [hi0])
  have hOPT_dual : I.OPT = I.dualObj lamT := by
    have h1 := hinv.2.2.1
    have h2 := hinv.2.2.2.2.2 lam
    change I.OPT = Iu.OPT / (DsQ k A : ℝ) at h1
    change I.dualObj lamT = Iu.dualObj lam / (DsQ k A : ℝ) at h2
    rw [h1, h2, hred.1, hlam_opt]
  -- `I.senderUtility φ = I.reducedUtility (φ 0)` since `s_j = 0` for `j ≠ 0`
  have hutil_eq : I.senderUtility φ = I.reducedUtility (φ 0) := by
    unfold PersuasionInstance.senderUtility PersuasionInstance.reducedUtility
    refine Finset.sum_congr rfl fun θ _ => ?_
    have hsingle : ∑ i : Fin I.numActions, φ i θ * (I.senderPayoff i (θ i) : ℝ) =
        φ 0 θ * (I.senderPayoff 0 (θ 0) : ℝ) := by
      refine Finset.sum_eq_single 0 ?_ (fun h => (h (Finset.mem_univ 0)).elim)
      intro j _ hj
      have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      have hs0 : I.senderPayoff j (θ j) = 0 := by
        change (unnormInstance a T K).senderPayoff j (θ j) / DsQ k A = 0
        dsimp only [unnormInstance]; simp [hj0]
      simp [hs0]
    rw [hsingle, mul_assoc]
  -- Lagrangian slack bound at `θ*`
  have hlag := I.sum_virtualValue_eq lamT (φ 0)
  have hic_sum : -(γ * ∑ j : OtherAction I, lamT j) ≤
      ∑ j : OtherAction I, lamT j *
        (∑ θ : Profile I, I.priorProb θ * φ 0 θ *
          ((I.receiverPayoff 0 (θ 0) : ℝ) - (I.receiverPayoff j.1 (θ j.1) : ℝ))) := by
    calc -(γ * ∑ j : OtherAction I, lamT j)
        = ∑ j : OtherAction I, lamT j * (-γ) := by rw [← Finset.sum_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hpers.2 0 j.1) (hlamT_nn j)
  have hslack_total :
      ∑ θ : Profile I, I.priorProb θ * (max (I.virtualValue lamT θ) 0 - φ 0 θ * I.virtualValue lamT θ) ≤
      η + 2104 * (k : ℝ) * (A : ℝ) * γ := by
    have hrew :
        ∑ θ : Profile I, I.priorProb θ * (max (I.virtualValue lamT θ) 0 - φ 0 θ * I.virtualValue lamT θ) =
        I.dualObj lamT - ∑ θ : Profile I, I.priorProb θ * φ 0 θ * I.virtualValue lamT θ := by
      unfold PersuasionInstance.dualObj
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun θ _ => by ring
    have hγmul : γ * ∑ j : OtherAction I, lamT j ≤ 2104 * (k : ℝ) * (A : ℝ) * γ := by
      rw [mul_comm γ]; exact mul_le_mul_of_nonneg_right hlamT_sum hγ
    have hopt' : I.OPT - η ≤ I.senderUtility φ := hopt
    linarith
  have hpt_nn : ∀ θ : Profile I, 0 ≤ I.priorProb θ *
      (max (I.virtualValue lamT θ) 0 - φ 0 θ * I.virtualValue lamT θ) := by
    intro θ
    refine mul_nonneg (I.priorProb_nonneg θ) ?_
    have hφ0_nn := hpers.1.1 0 θ
    have hφ0_le1 := hpers.1.le_one 0 θ
    rcases le_total 0 (I.virtualValue lamT θ) with hw | hw
    · rw [max_eq_left hw]; nlinarith only [hw, hφ0_le1]
    · rw [max_eq_right hw]; nlinarith only [hw, hφ0_nn]
  have hsingle_star :
      I.priorProb (thetaStar a T K) *
        (max (I.virtualValue lamT (thetaStar a T K)) 0 -
         φ 0 (thetaStar a T K) * I.virtualValue lamT (thetaStar a T K)) ≤
      tau k A :=
    le_trans (le_trans (Finset.single_le_sum (fun θ _ => hpt_nn θ) (Finset.mem_univ (thetaStar a T K)))
      hslack_total) hgap
  have hp_star := priorProb_thetaStar_ge hk a T K
  have hvirt_scale : I.virtualValue lamT (thetaStar a T K) =
      Iu.virtualValue lam (thetaStar a T K) / (DsQ k A : ℝ) :=
    hinv.2.2.2.2.1 lam (thetaStar a T K)
  have hunit_val : (epsQ k : ℝ) / (10000 * (A : ℝ)) / (DsQ k A : ℝ) =
      1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k) := by
    rw [hM_eq]
    unfold epsQ PunitQ qQ; rw [kPos_eq hk]; push_cast
    rw [div_pow, one_pow]
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hA_ne : (A : ℝ) ≠ 0 := by linarith
    have h8k_ne : (8 * (k : ℝ)) ^ k ≠ 0 := pow_ne_zero k (by positivity)
    field_simp [hk_ne, hA_ne, h8k_ne]
    ring
  have htau_eq : tau k A =
      (1 / 4 : ℝ) * ((1 / 16 : ℝ) * (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k))) := by
    unfold tau
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hA_ne : (A : ℝ) ≠ 0 := by linarith
    have h8k_ne : (8 * (k : ℝ)) ^ k ≠ 0 := pow_ne_zero k (by positivity)
    field_simp [hk_ne, hA_ne, h8k_ne]
    ring
  have hmag_pos : 0 < 1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k) := by positivity
  constructor
  · intro hyes
    have hw_un := (phase_transition_yes hk ha hT hK1 hK2 hyes hlam_nn hlam_opt).2.1
    have hw : I.virtualValue lamT (thetaStar a T K) =
        1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k) := by
      rw [hvirt_scale, hw_un, hunit_val]
    rw [hw, max_eq_left hmag_pos.le] at hsingle_star
    have hφ_le1 := hpers.1.le_one 0 (thetaStar a T K)
    have h1 : (1 / 16 : ℝ) * ((1 - φ 0 (thetaStar a T K)) *
        (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k))) ≤ tau k A := by
      have hfactor : 1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k) -
          φ 0 (thetaStar a T K) * (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k)) =
          (1 - φ 0 (thetaStar a T K)) * (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k)) := by ring
      rw [hfactor] at hsingle_star
      have hnn : 0 ≤ (1 - φ 0 (thetaStar a T K)) * (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k)) :=
        mul_nonneg (by linarith) hmag_pos.le
      exact le_trans (mul_le_mul_of_nonneg_right hp_star hnn) hsingle_star
    rw [htau_eq] at h1
    have hprod_pos : 0 < (1 / 16 : ℝ) * (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k)) := by
      positivity
    have h2 : (1 - φ 0 (thetaStar a T K)) *
        ((1 / 16 : ℝ) * (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k))) ≤
        (1 / 4 : ℝ) * ((1 / 16 : ℝ) * (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k))) := by
      linarith
    have h3 : 1 - φ 0 (thetaStar a T K) ≤ 1 / 4 := le_of_mul_le_mul_right h2 hprod_pos
    linarith
  · intro hno
    have hw_un := (phase_transition_no hk ha hT hK1 hK2 hno hlam_nn hlam_opt).2.1
    have hw_lt : I.virtualValue lamT (thetaStar a T K) <
        -(1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k)) := by
      rw [hvirt_scale]
      have h1 : Iu.virtualValue lam (thetaStar a T K) / (DsQ k A : ℝ) <
          (-(epsQ k : ℝ) / (1000 * (A : ℝ))) / (DsQ k A : ℝ) :=
        div_lt_div_of_pos_right hw_un hDs_pos
      have h2 : (-(epsQ k : ℝ) / (1000 * (A : ℝ))) / (DsQ k A : ℝ) =
          -10 * ((epsQ k : ℝ) / (10000 * (A : ℝ)) / (DsQ k A : ℝ)) := by ring
      rw [h2, hunit_val] at h1
      linarith
    have hw_neg : I.virtualValue lamT (thetaStar a T K) < 0 := by linarith
    rw [max_eq_right hw_neg.le] at hsingle_star
    have hφ_nn := hpers.1.1 0 (thetaStar a T K)
    have h1 : (1 / 16 : ℝ) * (φ 0 (thetaStar a T K) *
        (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k))) ≤ tau k A := by
      have hinner : φ 0 (thetaStar a T K) * (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k)) ≤
          0 - φ 0 (thetaStar a T K) * I.virtualValue lamT (thetaStar a T K) := by
        have := mul_le_mul_of_nonneg_left (le_of_lt hw_lt) hφ_nn
        linarith
      exact le_trans (mul_le_mul hp_star hinner (mul_nonneg hφ_nn hmag_pos.le) (I.priorProb_nonneg _))
        hsingle_star
    rw [htau_eq] at h1
    have hprod_pos : 0 < (1 / 16 : ℝ) * (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k)) := by
      positivity
    have h2 : φ 0 (thetaStar a T K) *
        ((1 / 16 : ℝ) * (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k))) ≤
        (1 / 4 : ℝ) * ((1 / 16 : ℝ) * (1 / ((10 : ℝ) ^ 16 * (k : ℝ) ^ 2 * (A : ℝ) ^ 5 * (8 * (k : ℝ)) ^ k))) := by
      linarith
    exact le_of_mul_le_mul_right h2 hprod_pos

/-! ## Section 9: Lemma 5 (Parsimonious `3SAT → Exact-Subset-Sum`) and Main Theorem `fe206_disproof` -/

/-- A Boolean literal over `v` variables (`pos = true` for `+x_i`, `pos = false` for `¬x_i`). -/
structure Literal (v : ℕ) where
  var : Fin v
  pos : Bool
deriving DecidableEq

/-- A strict 3-clause over `v` variables with 3 distinct variable indices. -/
structure StrictClause (v : ℕ) where
  l1 : Literal v
  l2 : Literal v
  l3 : Literal v
  h12 : l1.var ≠ l2.var
  h13 : l1.var ≠ l3.var
  h23 : l2.var ≠ l3.var

/-- A strict 3-CNF formula on `v` variables and `c` clauses. -/
abbrev Strict3CNF (v c : ℕ) : Type := Fin c → StrictClause v

/-- Evaluate a literal under truth assignment `α`. -/
def evalLiteral {v : ℕ} (α : Fin v → Bool) (l : Literal v) : Bool :=
  if l.pos then α l.var else !(α l.var)

/-- Number of satisfied literals in a strict 3-clause (`∈ {0, 1, 2, 3}`). -/
def satLitCount {v : ℕ} (α : Fin v → Bool) (C : StrictClause v) : ℕ :=
  (if evalLiteral α C.l1 then 1 else 0) +
  (if evalLiteral α C.l2 then 1 else 0) +
  (if evalLiteral α C.l3 then 1 else 0)

/-- Whether truth assignment `α` satisfies strict 3-clause `C`. -/
def satClause {v : ℕ} (α : Fin v → Bool) (C : StrictClause v) : Prop :=
  0 < satLitCount α C

instance instDecidableSatClause {v : ℕ} (α : Fin v → Bool) (C : StrictClause v) :
    Decidable (satClause α C) :=
  inferInstanceAs (Decidable (0 < satLitCount α C))

/-- Whether truth assignment `α` satisfies every clause of strict 3-CNF `φ`. -/
def satCNF {v c : ℕ} (φ : Strict3CNF v c) (α : Fin v → Bool) : Prop :=
  ∀ r : Fin c, satClause α (φ r)

instance instDecidableSatCNF {v c : ℕ} (φ : Strict3CNF v c) : DecidablePred (satCNF φ) :=
  fun _ => Fintype.decidableForallFintype

/-- Exact number of satisfying assignments `#SAT(φ)` of a strict 3-CNF formula. -/
def satCount {v c : ℕ} (φ : Strict3CNF v c) : ℕ :=
  (Finset.univ.filter (satCNF φ)).card

/-- Whether literal `(i, b)` appears in strict 3-clause `C`. -/
def clauseHasLit {v : ℕ} (C : StrictClause v) (i : Fin v) (b : Bool) : Bool :=
  decide (C.l1 = ⟨i, b⟩ ∨ C.l2 = ⟨i, b⟩ ∨ C.l3 = ⟨i, b⟩)

/-- Parsimonious base-10 weights `(t_0, ..., t_{v-1}, f_0, ..., f_{v-1}, s_{0,1}, ..., s_{c-1,2})`
from Lemma 5. -/
def threeSatWeights {v c : ℕ} (φ : Strict3CNF v c) : Fin (2 * v + 2 * c) → ℕ := fun j =>
  if h1 : j.val < v then
    10 ^ j.val + ∑ r : Fin c, if clauseHasLit (φ r) ⟨j.val, h1⟩ true then 10 ^ (v + r.val) else 0
  else if h2 : j.val < 2 * v then
    10 ^ (j.val - v) + ∑ r : Fin c,
      if clauseHasLit (φ r) ⟨j.val - v, by omega⟩ false then 10 ^ (v + r.val) else 0
  else if h3 : j.val < 2 * v + c then
    10 ^ (v + (j.val - 2 * v))
  else
    2 * 10 ^ (v + (j.val - (2 * v + c)))

/-- Parsimonious base-10 target `T = ∑_{i < v} 10^i + ∑_{r < c} 4 * 10^(v + r)`. -/
def threeSatTarget (v c : ℕ) : ℕ :=
  (∑ i : Fin v, 10 ^ i.val) + (∑ r : Fin c, 4 * 10 ^ (v + r.val))

lemma threeSatWeights_pos {v c : ℕ} (φ : Strict3CNF v c) (j : Fin (2 * v + 2 * c)) :
    1 ≤ threeSatWeights φ j := by
  unfold threeSatWeights
  split_ifs
  · have : 1 ≤ 10 ^ j.val := Nat.one_le_pow _ _ (by omega)
    omega
  · have : 1 ≤ 10 ^ (j.val - v) := Nat.one_le_pow _ _ (by omega)
    omega
  · exact Nat.one_le_pow _ _ (by omega)
  · have : 1 ≤ 10 ^ (v + (j.val - (2 * v + c))) := Nat.one_le_pow _ _ (by omega)
    omega

/-- Uniqueness of base-10 expansions with digits `< 10`. -/
lemma base10_digits_eq : ∀ {m : ℕ} (d₁ d₂ : Fin m → ℕ),
    (∀ i, d₁ i < 10) → (∀ i, d₂ i < 10) →
    (∑ i : Fin m, d₁ i * 10 ^ i.val = ∑ i : Fin m, d₂ i * 10 ^ i.val) →
    d₁ = d₂
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | m + 1, d₁, d₂, h1, h2, hsum => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hfact1 : ∑ i : Fin m, d₁ i.succ * (10 * 10 ^ i.val) =
        10 * ∑ i : Fin m, d₁ i.succ * 10 ^ i.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hfact2 : ∑ i : Fin m, d₂ i.succ * (10 * 10 ^ i.val) =
        10 * ∑ i : Fin m, d₂ i.succ * 10 ^ i.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hfact1, hfact2] at hsum
    have hd0 : d₁ 0 = d₂ 0 := by
      have h10 := h1 0
      have h20 := h2 0
      omega
    have htail_sum : ∑ i : Fin m, d₁ i.succ * 10 ^ i.val = ∑ i : Fin m, d₂ i.succ * 10 ^ i.val := by
      omega
    have htail := base10_digits_eq (fun i : Fin m => d₁ i.succ) (fun i : Fin m => d₂ i.succ)
      (fun i => h1 i.succ) (fun i => h2 i.succ) htail_sum
    funext i
    refine Fin.cases hd0 (fun j => congrFun htail j) i

/-- Helper index embeddings into `Fin (2 * v + 2 * c)`. -/
def varTrueIdx {v c : ℕ} (i : Fin v) : Fin (2 * v + 2 * c) := ⟨i.val, by omega⟩
def varFalseIdx {v c : ℕ} (i : Fin v) : Fin (2 * v + 2 * c) := ⟨v + i.val, by omega⟩
def slack1Idx {v c : ℕ} (r : Fin c) : Fin (2 * v + 2 * c) := ⟨2 * v + r.val, by omega⟩
def slack2Idx {v c : ℕ} (r : Fin c) : Fin (2 * v + 2 * c) := ⟨2 * v + c + r.val, by omega⟩

lemma sum_fin_2v2c {v c : ℕ} (f : Fin (2 * v + 2 * c) → ℕ) :
    ∑ j : Fin (2 * v + 2 * c), f j =
      (∑ i : Fin v, f (varTrueIdx i)) +
      (∑ i : Fin v, f (varFalseIdx i)) +
      (∑ r : Fin c, f (slack1Idx r)) +
      (∑ r : Fin c, f (slack2Idx r)) := by
  let e : (Fin v ⊕ Fin v) ⊕ (Fin c ⊕ Fin c) ≃ Fin (2 * v + 2 * c) :=
    { toFun
        | Sum.inl (Sum.inl i) => varTrueIdx i
        | Sum.inl (Sum.inr i) => varFalseIdx i
        | Sum.inr (Sum.inl r) => slack1Idx r
        | Sum.inr (Sum.inr r) => slack2Idx r
      invFun j :=
        if h1 : j.val < v then Sum.inl (Sum.inl ⟨j.val, h1⟩)
        else if h2 : j.val < 2 * v then Sum.inl (Sum.inr ⟨j.val - v, by omega⟩)
        else if h3 : j.val < 2 * v + c then Sum.inr (Sum.inl ⟨j.val - 2 * v, by omega⟩)
        else Sum.inr (Sum.inr ⟨j.val - (2 * v + c), by omega⟩)
      left_inv x := by
        rcases x with (i | i) | (r | r)
        · simp [varTrueIdx, i.isLt]
        · have h1 : ¬ (v + i.val < v) := by omega
          have h2 : v + i.val < 2 * v := by omega
          simp [varFalseIdx, h1, h2]
        · have h1 : ¬ (2 * v + r.val < v) := by omega
          have h2 : ¬ (2 * v + r.val < 2 * v) := by omega
          have h3 : 2 * v + r.val < 2 * v + c := by omega
          simp [slack1Idx, h1, h2, h3]
        · have h1 : ¬ (2 * v + c + r.val < v) := by omega
          have h2 : ¬ (2 * v + c + r.val < 2 * v) := by omega
          have h3 : ¬ (2 * v + c + r.val < 2 * v + c) := by omega
          simp [slack2Idx, h1, h2, h3]
      right_inv j := by
        by_cases h1 : j.val < v
        · simp [h1, varTrueIdx]
        · by_cases h2 : j.val < 2 * v
          · simp only [h1, h2, ↓reduceDIte, varFalseIdx]; apply Fin.ext; dsimp; omega
          · by_cases h3 : j.val < 2 * v + c
            · simp only [h1, h2, h3, ↓reduceDIte, slack1Idx]; apply Fin.ext; dsimp; omega
            · simp only [h1, h2, h3, ↓reduceDIte, slack2Idx]; apply Fin.ext; dsimp; omega }
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  dsimp only [e, Equiv.coe_fn_mk]
  omega

/-- Digit coefficient in column `d : Fin (v + c)` for a subset `x : Fin (2 * v + 2 * c) → Bool`. -/
def subsetDigit {v c : ℕ} (φ : Strict3CNF v c) (x : Fin (2 * v + 2 * c) → Bool)
    (d : Fin (v + c)) : ℕ :=
  if h : d.val < v then
    (if x (varTrueIdx ⟨d.val, h⟩) then 1 else 0) +
    (if x (varFalseIdx ⟨d.val, h⟩) then 1 else 0)
  else
    let r : Fin c := ⟨d.val - v, by omega⟩
    (∑ i : Fin v, if x (varTrueIdx i) && clauseHasLit (φ r) i true then 1 else 0) +
    (∑ i : Fin v, if x (varFalseIdx i) && clauseHasLit (φ r) i false then 1 else 0) +
    (if x (slack1Idx r) then 1 else 0) +
    (if x (slack2Idx r) then 2 else 0)

lemma sum_clauseHasLit_le_three {v : ℕ} (C : StrictClause v)
    (pT pF : Fin v → Bool) :
    (∑ i : Fin v, if pT i && clauseHasLit C i true then 1 else 0) +
    (∑ i : Fin v, if pF i && clauseHasLit C i false then 1 else 0) ≤ 3 := by
  have hle : ∀ i : Fin v,
      (if pT i && clauseHasLit C i true then 1 else 0) +
      (if pF i && clauseHasLit C i false then 1 else 0) ≤
      (if i = C.l1.var then 1 else 0) + (if i = C.l2.var then 1 else 0) + (if i = C.l3.var then 1 else 0) := by
    intro i
    have h12 := C.h12; have h13 := C.h13; have h23 := C.h23
    unfold clauseHasLit
    by_cases h1 : i = C.l1.var
    · subst h1
      have hne2 : C.l1.var ≠ C.l2.var := h12
      have hne3 : C.l1.var ≠ C.l3.var := h13
      have h2t : C.l2 ≠ ⟨C.l1.var, true⟩ := fun h => hne2 (congrArg Literal.var h).symm
      have h2f : C.l2 ≠ ⟨C.l1.var, false⟩ := fun h => hne2 (congrArg Literal.var h).symm
      have h3t : C.l3 ≠ ⟨C.l1.var, true⟩ := fun h => hne3 (congrArg Literal.var h).symm
      have h3f : C.l3 ≠ ⟨C.l1.var, false⟩ := fun h => hne3 (congrArg Literal.var h).symm
      cases hb : C.l1.pos
      · have h1t : C.l1 ≠ ⟨C.l1.var, true⟩ := fun h => by have := congrArg Literal.pos h; simp [hb] at this
        simp [h1t, h2t, h3t]
        split_ifs <;> omega
      · have h1f : C.l1 ≠ ⟨C.l1.var, false⟩ := fun h => by have := congrArg Literal.pos h; simp [hb] at this
        simp [h1f, h2f, h3f]
        split_ifs <;> omega
    · by_cases h2 : i = C.l2.var
      · subst h2
        have hne1 : C.l2.var ≠ C.l1.var := Ne.symm h12
        have hne3 : C.l2.var ≠ C.l3.var := h23
        have h1t : C.l1 ≠ ⟨C.l2.var, true⟩ := fun h => hne1 (congrArg Literal.var h).symm
        have h1f : C.l1 ≠ ⟨C.l2.var, false⟩ := fun h => hne1 (congrArg Literal.var h).symm
        have h3t : C.l3 ≠ ⟨C.l2.var, true⟩ := fun h => hne3 (congrArg Literal.var h).symm
        have h3f : C.l3 ≠ ⟨C.l2.var, false⟩ := fun h => hne3 (congrArg Literal.var h).symm
        cases hb : C.l2.pos
        · have h2t : C.l2 ≠ ⟨C.l2.var, true⟩ := fun h => by have := congrArg Literal.pos h; simp [hb] at this
          simp [h1t, h2t, h3t]
          split_ifs <;> omega
        · have h2f : C.l2 ≠ ⟨C.l2.var, false⟩ := fun h => by have := congrArg Literal.pos h; simp [hb] at this
          simp [h1f, h2f, h3f]
          split_ifs <;> omega
      · by_cases h3 : i = C.l3.var
        · subst h3
          have hne1 : C.l3.var ≠ C.l1.var := Ne.symm h13
          have hne2 : C.l3.var ≠ C.l2.var := Ne.symm h23
          have h1t : C.l1 ≠ ⟨C.l3.var, true⟩ := fun h => hne1 (congrArg Literal.var h).symm
          have h1f : C.l1 ≠ ⟨C.l3.var, false⟩ := fun h => hne1 (congrArg Literal.var h).symm
          have h2t : C.l2 ≠ ⟨C.l3.var, true⟩ := fun h => hne2 (congrArg Literal.var h).symm
          have h2f : C.l2 ≠ ⟨C.l3.var, false⟩ := fun h => hne2 (congrArg Literal.var h).symm
          cases hb : C.l3.pos
          · have h3t : C.l3 ≠ ⟨C.l3.var, true⟩ := fun h => by have := congrArg Literal.pos h; simp [hb] at this
            simp [h1t, h2t, h3t]
            split_ifs <;> omega
          · have h3f : C.l3 ≠ ⟨C.l3.var, false⟩ := fun h => by have := congrArg Literal.pos h; simp [hb] at this
            simp [h1f, h2f, h3f]
            split_ifs <;> omega
        · have h1t : C.l1 ≠ ⟨i, true⟩ := fun h => h1 (congrArg Literal.var h).symm
          have h1f : C.l1 ≠ ⟨i, false⟩ := fun h => h1 (congrArg Literal.var h).symm
          have h2t : C.l2 ≠ ⟨i, true⟩ := fun h => h2 (congrArg Literal.var h).symm
          have h2f : C.l2 ≠ ⟨i, false⟩ := fun h => h2 (congrArg Literal.var h).symm
          have h3t : C.l3 ≠ ⟨i, true⟩ := fun h => h3 (congrArg Literal.var h).symm
          have h3f : C.l3 ≠ ⟨i, false⟩ := fun h => h3 (congrArg Literal.var h).symm
          simp [h1t, h1f, h2t, h2f, h3t, h3f]
  calc (∑ i : Fin v, if pT i && clauseHasLit C i true then 1 else 0) +
        (∑ i : Fin v, if pF i && clauseHasLit C i false then 1 else 0)
      = ∑ i : Fin v, ((if pT i && clauseHasLit C i true then 1 else 0) +
          (if pF i && clauseHasLit C i false then 1 else 0)) := by rw [Finset.sum_add_distrib]
    _ ≤ ∑ i : Fin v, ((if i = C.l1.var then 1 else 0) + (if i = C.l2.var then 1 else 0) +
          (if i = C.l3.var then 1 else 0)) := Finset.sum_le_sum fun i _ => hle i
    _ = 3 := by simp [Finset.sum_add_distrib]

lemma subsetDigit_lt_ten {v c : ℕ} (φ : Strict3CNF v c) (x : Fin (2 * v + 2 * c) → Bool)
    (d : Fin (v + c)) : subsetDigit φ x d < 10 := by
  unfold subsetDigit
  by_cases h : d.val < v
  · simp only [h, ↓reduceDIte]
    split_ifs <;> omega
  · simp only [h, ↓reduceDIte]
    have h3 := sum_clauseHasLit_le_three (φ ⟨d.val - v, by omega⟩)
      (fun i => x (varTrueIdx i)) (fun i => x (varFalseIdx i))
    split_ifs <;> omega

lemma subsetSum_eq_base10 {v c : ℕ} (φ : Strict3CNF v c) (x : Fin (2 * v + 2 * c) → Bool) :
    (∑ j : Fin (2 * v + 2 * c), if x j then threeSatWeights φ j else 0) =
      ∑ d : Fin (v + c), subsetDigit φ x d * 10 ^ d.val := by
  rw [sum_fin_2v2c]
  have hvarT : ∀ i : Fin v, threeSatWeights φ (varTrueIdx i) =
      10 ^ i.val + ∑ r : Fin c, if clauseHasLit (φ r) i true then 10 ^ (v + r.val) else 0 := by
    intro i; unfold threeSatWeights varTrueIdx; simp [i.isLt]
  have hvarF : ∀ i : Fin v, threeSatWeights φ (varFalseIdx i) =
      10 ^ i.val + ∑ r : Fin c, if clauseHasLit (φ r) i false then 10 ^ (v + r.val) else 0 := by
    intro i; unfold threeSatWeights varFalseIdx
    have h1 : ¬ (v + i.val < v) := by omega
    have h2 : v + i.val < 2 * v := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hsub : v + i.val - v = i.val := by omega
    simp [hsub]
  have hsl1 : ∀ r : Fin c, threeSatWeights φ (slack1Idx r) = 10 ^ (v + r.val) := by
    intro r; unfold threeSatWeights slack1Idx
    have h1 : ¬ (2 * v + r.val < v) := by omega
    have h2 : ¬ (2 * v + r.val < 2 * v) := by omega
    have h3 : 2 * v + r.val < 2 * v + c := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
    have hsub : 2 * v + r.val - 2 * v = r.val := by omega
    rw [hsub]
  have hsl2 : ∀ r : Fin c, threeSatWeights φ (slack2Idx r) = 2 * 10 ^ (v + r.val) := by
    intro r; unfold threeSatWeights slack2Idx
    have h1 : ¬ (2 * v + c + r.val < v) := by omega
    have h2 : ¬ (2 * v + c + r.val < 2 * v) := by omega
    have h3 : ¬ (2 * v + c + r.val < 2 * v + c) := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
    have hsub : 2 * v + c + r.val - (2 * v + c) = r.val := by omega
    rw [hsub]
  simp_rw [hvarT, hvarF, hsl1, hsl2]
  -- Split RHS `Fin (v + c)` into `Fin v` and `Fin c`
  rw [Fin.sum_univ_add]
  have hrhs1 : ∑ i : Fin v, subsetDigit φ x (Fin.castAdd c i) * 10 ^ (Fin.castAdd c i).val =
      (∑ i : Fin v, if x (varTrueIdx i) then 10 ^ i.val else 0) +
      (∑ i : Fin v, if x (varFalseIdx i) then 10 ^ i.val else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold subsetDigit
    simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]
    by_cases hT : x (varTrueIdx i) = true <;> by_cases hF : x (varFalseIdx i) = true <;>
      (simp [hT, hF]; try ring)
  have hrhs2 : ∑ r : Fin c, subsetDigit φ x (Fin.natAdd v r) * 10 ^ (Fin.natAdd v r).val =
      (∑ i : Fin v, if x (varTrueIdx i) then
          ∑ r : Fin c, if clauseHasLit (φ r) i true then 10 ^ (v + r.val) else 0 else 0) +
      (∑ i : Fin v, if x (varFalseIdx i) then
          ∑ r : Fin c, if clauseHasLit (φ r) i false then 10 ^ (v + r.val) else 0 else 0) +
      (∑ r : Fin c, if x (slack1Idx r) then 10 ^ (v + r.val) else 0) +
      (∑ r : Fin c, if x (slack2Idx r) then 2 * 10 ^ (v + r.val) else 0) := by
    have h1 : ∀ r : Fin c,
        subsetDigit φ x (Fin.natAdd v r) * 10 ^ (Fin.natAdd v r).val =
        (∑ i : Fin v, if x (varTrueIdx i) && clauseHasLit (φ r) i true then 10 ^ (v + r.val) else 0) +
        (∑ i : Fin v, if x (varFalseIdx i) && clauseHasLit (φ r) i false then 10 ^ (v + r.val) else 0) +
        (if x (slack1Idx r) then 10 ^ (v + r.val) else 0) +
        (if x (slack2Idx r) then 2 * 10 ^ (v + r.val) else 0) := by
      intro r
      unfold subsetDigit
      have hnot : ¬ (v + r.val < v) := by omega
      simp only [Fin.val_natAdd, hnot, ↓reduceDIte]
      have hr_eq : (⟨v + r.val - v, by omega⟩ : Fin c) = r := Fin.ext (by dsimp; omega)
      simp only [hr_eq]
      rw [add_mul, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      · refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      · split_ifs <;> simp
      · split_ifs <;> simp
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1; congr 1; congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x (varTrueIdx i) <;> simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x (varFalseIdx i) <;> simp
  rw [hrhs1, hrhs2]
  have hsplitT : ∑ i : Fin v,
      (if x (varTrueIdx i) then
        10 ^ i.val + ∑ r : Fin c, if clauseHasLit (φ r) i true then 10 ^ (v + r.val) else 0 else 0) =
      (∑ i : Fin v, if x (varTrueIdx i) then 10 ^ i.val else 0) +
      (∑ i : Fin v, if x (varTrueIdx i) then
        ∑ r : Fin c, if clauseHasLit (φ r) i true then 10 ^ (v + r.val) else 0 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases x (varTrueIdx i) <;> simp
  have hsplitF : ∑ i : Fin v,
      (if x (varFalseIdx i) then
        10 ^ i.val + ∑ r : Fin c, if clauseHasLit (φ r) i false then 10 ^ (v + r.val) else 0 else 0) =
      (∑ i : Fin v, if x (varFalseIdx i) then 10 ^ i.val else 0) +
      (∑ i : Fin v, if x (varFalseIdx i) then
        ∑ r : Fin c, if clauseHasLit (φ r) i false then 10 ^ (v + r.val) else 0 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases x (varFalseIdx i) <;> simp
  rw [hsplitT, hsplitF]
  omega

lemma satLitCount_eq_clauseSum {v : ℕ} (C : StrictClause v) (α : Fin v → Bool) :
    (∑ i : Fin v, if α i && clauseHasLit C i true then 1 else 0) +
    (∑ i : Fin v, if (!(α i)) && clauseHasLit C i false then 1 else 0) =
    satLitCount α C := by
  have hterm : ∀ i : Fin v,
      (if α i && clauseHasLit C i true then 1 else 0) +
      (if (!(α i)) && clauseHasLit C i false then 1 else 0) =
      (if i = C.l1.var ∧ evalLiteral α C.l1 then 1 else 0) +
      (if i = C.l2.var ∧ evalLiteral α C.l2 then 1 else 0) +
      (if i = C.l3.var ∧ evalLiteral α C.l3 then 1 else 0) := by
    intro i
    have h12 := C.h12; have h13 := C.h13; have h23 := C.h23
    unfold clauseHasLit evalLiteral
    by_cases h1 : i = C.l1.var
    · subst h1
      have h2t : C.l2 ≠ ⟨C.l1.var, true⟩ := fun h => h12 (congrArg Literal.var h).symm
      have h2f : C.l2 ≠ ⟨C.l1.var, false⟩ := fun h => h12 (congrArg Literal.var h).symm
      have h3t : C.l3 ≠ ⟨C.l1.var, true⟩ := fun h => h13 (congrArg Literal.var h).symm
      have h3f : C.l3 ≠ ⟨C.l1.var, false⟩ := fun h => h13 (congrArg Literal.var h).symm
      rcases C with ⟨⟨v1, p1⟩, ⟨v2, p2⟩, ⟨v3, p3⟩, _, _, _⟩
      dsimp only at h12 h13 h23 h2t h2f h3t h3f ⊢
      cases p1 <;> cases hα : α v1 <;> simp [h12, h13, h2t, h2f, h3t, h3f, hα]
    · by_cases h2 : i = C.l2.var
      · subst h2
        have h1t : C.l1 ≠ ⟨C.l2.var, true⟩ := fun h => h12 (by simpa using congrArg Literal.var h)
        have h1f : C.l1 ≠ ⟨C.l2.var, false⟩ := fun h => h12 (by simpa using congrArg Literal.var h)
        have h3t : C.l3 ≠ ⟨C.l2.var, true⟩ := fun h => h23 (by simpa using (congrArg Literal.var h).symm)
        have h3f : C.l3 ≠ ⟨C.l2.var, false⟩ := fun h => h23 (by simpa using (congrArg Literal.var h).symm)
        rcases C with ⟨⟨v1, p1⟩, ⟨v2, p2⟩, ⟨v3, p3⟩, _, _, _⟩
        dsimp only at h12 h13 h23 h1t h1f h3t h3f ⊢
        cases p2 <;> cases hα : α v2 <;> simp [Ne.symm h12, h23, h1t, h1f, h3t, h3f]
      · by_cases h3 : i = C.l3.var
        · subst h3
          have h1t : C.l1 ≠ ⟨C.l3.var, true⟩ := fun h => h13 (by simpa using congrArg Literal.var h)
          have h1f : C.l1 ≠ ⟨C.l3.var, false⟩ := fun h => h13 (by simpa using congrArg Literal.var h)
          have h2t : C.l2 ≠ ⟨C.l3.var, true⟩ := fun h => h23 (by simpa using congrArg Literal.var h)
          have h2f : C.l2 ≠ ⟨C.l3.var, false⟩ := fun h => h23 (by simpa using congrArg Literal.var h)
          rcases C with ⟨⟨v1, p1⟩, ⟨v2, p2⟩, ⟨v3, p3⟩, _, _, _⟩
          dsimp only at h12 h13 h23 h1t h1f h2t h2f ⊢
          cases p3 <;> cases hα : α v3 <;> simp [Ne.symm h13, Ne.symm h23, h1t, h1f, h2t, h2f]
        · have h1t : C.l1 ≠ ⟨i, true⟩ := fun h => h1 (congrArg Literal.var h).symm
          have h1f : C.l1 ≠ ⟨i, false⟩ := fun h => h1 (congrArg Literal.var h).symm
          have h2t : C.l2 ≠ ⟨i, true⟩ := fun h => h2 (congrArg Literal.var h).symm
          have h2f : C.l2 ≠ ⟨i, false⟩ := fun h => h2 (congrArg Literal.var h).symm
          have h3t : C.l3 ≠ ⟨i, true⟩ := fun h => h3 (congrArg Literal.var h).symm
          have h3f : C.l3 ≠ ⟨i, false⟩ := fun h => h3 (congrArg Literal.var h).symm
          simp [h1, h2, h3, h1t, h1f, h2t, h2f, h3t, h3f]
  rw [← Finset.sum_add_distrib]
  simp_rw [hterm, Finset.sum_add_distrib]
  unfold satLitCount
  have hsingle : ∀ (v0 : Fin v) (b : Bool),
      ∑ i : Fin v, (if i = v0 ∧ b = true then 1 else 0) = if b = true then 1 else 0 := by
    intro v0 b
    rw [Finset.sum_eq_single v0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact (h (Finset.mem_univ v0)).elim
  simp [hsingle]

/-- Lemma 5 (Parsimonious `3SAT → Exact-Subset-Sum` Bijection):
`subsetSumCount (threeSatWeights φ) (threeSatTarget v c) = satCount φ`, with
`totalWeight (threeSatWeights φ) ≤ 10 ^ (v + c)` and `threeSatTarget v c ≤ totalWeight`. -/
theorem lemma5_parsimonious_3sat_to_subsetSum {v c : ℕ} (φ : Strict3CNF v c) :
    subsetSumCount (threeSatWeights φ) (threeSatTarget v c) = satCount φ ∧
    totalWeight (threeSatWeights φ) ≤ 10 ^ (v + c) ∧
    (∀ j, 1 ≤ threeSatWeights φ j) ∧
    (satCount φ ≥ 1 → threeSatTarget v c ≤ totalWeight (threeSatWeights φ)) := by
  -- Helper: target in base-10 digits
  let targetDigit : Fin (v + c) → ℕ := fun d => if d.val < v then 1 else 4
  have htarget_eq : threeSatTarget v c = ∑ d : Fin (v + c), targetDigit d * 10 ^ d.val := by
    unfold threeSatTarget
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp [targetDigit, i.isLt]
    · refine Finset.sum_congr rfl fun r _ => by
        have hnot : ¬ (v + r.val < v) := by omega
        simp [targetDigit, hnot]
  have htarget_lt : ∀ d, targetDigit d < 10 := by
    intro d; dsimp only [targetDigit]; split_ifs <;> omega
  -- Total weight bound `≤ 10 ^ (v + c)`
  have htot_le : totalWeight (threeSatWeights φ) ≤ 10 ^ (v + c) := by
    have hall : totalWeight (threeSatWeights φ) =
        ∑ j : Fin (2 * v + 2 * c), if (fun _ => true) j then threeSatWeights φ j else 0 := by
      unfold totalWeight; simp
    rw [hall, subsetSum_eq_base10]
    have h9 : ∀ m : ℕ, ∑ d : Fin m, 9 * 10 ^ d.val + 1 = 10 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [pow_succ]
        omega
    have hle9 : ∑ d : Fin (v + c), subsetDigit φ (fun _ => true) d * 10 ^ d.val ≤
        ∑ d : Fin (v + c), 9 * 10 ^ d.val := by
      refine Finset.sum_le_sum fun d _ => Nat.mul_le_mul_right _ ?_
      have := subsetDigit_lt_ten φ (fun _ => true) d
      omega
    have := h9 (v + c)
    omega
  -- Exact bijection between satisfying assignments and subset-sum solutions
  let toSub : (Fin v → Bool) → (Fin (2 * v + 2 * c) → Bool) := fun α j =>
    if h1 : j.val < v then α ⟨j.val, h1⟩
    else if h2 : j.val < 2 * v then !(α ⟨j.val - v, by omega⟩)
    else if h3 : j.val < 2 * v + c then
      let t := satLitCount α (φ ⟨j.val - 2 * v, by omega⟩)
      decide (t = 1 ∨ t = 3)
    else
      let t := satLitCount α (φ ⟨j.val - (2 * v + c), by omega⟩)
      decide (t = 1 ∨ t = 2)
  have hcount : subsetSumCount (threeSatWeights φ) (threeSatTarget v c) = satCount φ := by
    unfold subsetSumCount satCount
    symm
    refine Finset.card_bij (fun α _ => toSub α) ?_ ?_ ?_
    · -- Maps satisfying assignment to subset-sum solution
      intro α hα
      have hsat : satCNF φ α := (Finset.mem_filter.mp hα).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [subsetSum_eq_base10, htarget_eq]
      refine Finset.sum_congr rfl fun d _ => congrArg (· * 10 ^ d.val) ?_
      unfold subsetDigit targetDigit
      by_cases h : d.val < v
      · simp only [h, ↓reduceDIte, ↓reduceIte]
        have hT_eq : toSub α (varTrueIdx ⟨d.val, h⟩) = α ⟨d.val, h⟩ := by
          unfold toSub varTrueIdx; simp [h]
        have hF_eq : toSub α (varFalseIdx ⟨d.val, h⟩) = !(α ⟨d.val, h⟩) := by
          unfold toSub varFalseIdx
          have h1 : ¬ (v + d.val < v) := by omega
          have h2 : v + d.val < 2 * v := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 2; apply Fin.ext; dsimp; omega
        rw [hT_eq, hF_eq]
        cases α ⟨d.val, h⟩ <;> simp
      · simp only [h, ↓reduceDIte, ↓reduceIte]
        set r : Fin c := ⟨d.val - v, by omega⟩
        have hT_eq : ∀ i : Fin v, toSub α (varTrueIdx i) = α i := fun i => by
          unfold toSub varTrueIdx; simp [i.isLt]
        have hF_eq : ∀ i : Fin v, toSub α (varFalseIdx i) = !(α i) := fun i => by
          unfold toSub varFalseIdx
          have h1 : ¬ (v + i.val < v) := by omega
          have h2 : v + i.val < 2 * v := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 2; apply Fin.ext; dsimp; omega
        have hs1_eq : toSub α (slack1Idx r) = decide (satLitCount α (φ r) = 1 ∨ satLitCount α (φ r) = 3) := by
          unfold toSub slack1Idx
          have h1 : ¬ (2 * v + r.val < v) := by omega
          have h2 : ¬ (2 * v + r.val < 2 * v) := by omega
          have h3 : 2 * v + r.val < 2 * v + c := by omega
          simp only [h1, h2, h3, ↓reduceDIte]
          have hr' : (⟨2 * v + r.val - 2 * v, by omega⟩ : Fin c) = r := Fin.ext (by dsimp; omega)
          rw [hr']
        have hs2_eq : toSub α (slack2Idx r) = decide (satLitCount α (φ r) = 1 ∨ satLitCount α (φ r) = 2) := by
          unfold toSub slack2Idx
          have h1 : ¬ (2 * v + c + r.val < v) := by omega
          have h2 : ¬ (2 * v + c + r.val < 2 * v) := by omega
          have h3 : ¬ (2 * v + c + r.val < 2 * v + c) := by omega
          simp only [h1, h2, h3, ↓reduceDIte]
          have hr' : (⟨2 * v + c + r.val - (2 * v + c), by omega⟩ : Fin c) = r := Fin.ext (by dsimp; omega)
          rw [hr']
        simp_rw [hT_eq, hF_eq, hs1_eq, hs2_eq]
        rw [satLitCount_eq_clauseSum]
        have hpos : 0 < satLitCount α (φ r) := hsat r
        have hle3 : satLitCount α (φ r) ≤ 3 := by unfold satLitCount; split_ifs <;> omega
        have hcases : satLitCount α (φ r) = 1 ∨ satLitCount α (φ r) = 2 ∨ satLitCount α (φ r) = 3 := by omega
        rcases hcases with h1 | h2 | h3
        · simp [h1]
        · simp [h2]
        · simp [h3]
    · -- Injective
      intro α₁ _ α₂ _ heq
      funext i
      have h := congrFun heq (varTrueIdx i)
      unfold toSub varTrueIdx at h
      simpa [i.isLt] using h
    · -- Surjective
      intro x hx
      have hsum := (Finset.mem_filter.mp hx).2
      rw [subsetSum_eq_base10, htarget_eq] at hsum
      have hdig := base10_digits_eq (subsetDigit φ x) targetDigit
        (subsetDigit_lt_ten φ x) htarget_lt hsum
      let α : Fin v → Bool := fun i => x (varTrueIdx i)
      have hxF : ∀ i : Fin v, x (varFalseIdx i) = !(α i) := by
        intro i
        have hi := congrFun hdig ⟨i.val, by omega⟩
        unfold subsetDigit targetDigit at hi
        simp only [i.isLt, ↓reduceDIte, ↓reduceIte, Fin.eta] at hi
        dsimp only [α]
        cases hT : x (varTrueIdx i) <;> cases hF : x (varFalseIdx i) <;> simp [hT, hF] at hi ⊢
      have hclause : ∀ r : Fin c,
          satLitCount α (φ r) + (if x (slack1Idx r) then 1 else 0) + (if x (slack2Idx r) then 2 else 0) = 4 := by
        intro r
        have hr := congrFun hdig ⟨v + r.val, by omega⟩
        unfold subsetDigit targetDigit at hr
        have hnot : ¬ (v + r.val < v) := by omega
        simp only [hnot, ↓reduceDIte, ↓reduceIte] at hr
        have hr' : (⟨v + r.val - v, by omega⟩ : Fin c) = r := Fin.ext (by dsimp; omega)
        rw [hr'] at hr
        have hrew : (∑ i : Fin v, if x (varTrueIdx i) && clauseHasLit (φ r) i true then 1 else 0) +
            (∑ i : Fin v, if x (varFalseIdx i) && clauseHasLit (φ r) i false then 1 else 0) =
            satLitCount α (φ r) := by
          simp_rw [hxF]; exact satLitCount_eq_clauseSum (φ r) α
        omega
      refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩, ?_⟩
      · have hc := hclause r
        unfold satClause
        split_ifs at hc <;> omega
      · funext j
        unfold toSub
        by_cases h1 : j.val < v
        · simp only [h1, ↓reduceDIte]; rfl
        · by_cases h2 : j.val < 2 * v
          · simp only [h1, h2, ↓reduceDIte]
            have := hxF ⟨j.val - v, by omega⟩
            rw [← this]; unfold varFalseIdx; congr 1; apply Fin.ext; dsimp; omega
          · by_cases h3 : j.val < 2 * v + c
            · simp only [h1, h2, h3, ↓reduceDIte]
              set r : Fin c := ⟨j.val - 2 * v, by omega⟩
              have hj_eq : j = slack1Idx r := Fin.ext (by dsimp [slack1Idx, r]; omega)
              have hc := hclause r
              have hle3 : satLitCount α (φ r) ≤ 3 := by unfold satLitCount; split_ifs <;> omega
              rw [hj_eq]
              cases hs1 : x (slack1Idx r) <;> cases hs2 : x (slack2Idx r) <;> simp [hs1, hs2] at hc ⊢ <;> omega
            · simp only [h1, h2, h3, ↓reduceDIte]
              set r : Fin c := ⟨j.val - (2 * v + c), by omega⟩
              have hj_eq : j = slack2Idx r := Fin.ext (by dsimp [slack2Idx, r]; omega)
              have hc := hclause r
              have hle3 : satLitCount α (φ r) ≤ 3 := by unfold satLitCount; split_ifs <;> omega
              rw [hj_eq]
              cases hs1 : x (slack1Idx r) <;> cases hs2 : x (slack2Idx r) <;> simp [hs1, hs2] at hc ⊢ <;> omega
  refine ⟨hcount, htot_le, threeSatWeights_pos φ, fun hpos => ?_⟩
  have hne : (Finset.univ.filter fun x : Fin (2 * v + 2 * c) → Bool =>
      (∑ j : Fin (2 * v + 2 * c), if x j then threeSatWeights φ j else 0) = threeSatTarget v c).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : subsetSumCount (threeSatWeights φ) (threeSatTarget v c) = 0 := by
      unfold subsetSumCount; rw [hemp]; rfl
    omega
  rcases hne with ⟨x, hx⟩
  have heq := (Finset.mem_filter.mp hx).2
  rw [← heq]
  unfold totalWeight
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs <;> omega

/-- Unconditional target bound `threeSatTarget v c ≤ totalWeight (threeSatWeights φ)`. -/
lemma threeSatTarget_le_totalWeight {v c : ℕ} (φ : Strict3CNF v c) :
    threeSatTarget v c ≤ totalWeight (threeSatWeights φ) := by
  have hall : totalWeight (threeSatWeights φ) =
      ∑ j : Fin (2 * v + 2 * c), if (fun _ => true) j then threeSatWeights φ j else 0 := by
    unfold totalWeight; simp
  rw [hall, subsetSum_eq_base10]
  unfold threeSatTarget
  rw [Fin.sum_univ_add]
  refine Nat.add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    unfold subsetDigit
    simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte]
    have : 1 * 10 ^ i.val ≤ (1 + 1) * 10 ^ i.val := Nat.mul_le_mul_right _ (by omega)
    simpa using this
  · refine Finset.sum_le_sum fun r _ => ?_
    unfold subsetDigit
    have hnot : ¬ (v + r.val < v) := by omega
    simp only [Fin.val_natAdd, hnot, ↓reduceDIte]
    have hr' : (⟨v + r.val - v, by omega⟩ : Fin c) = r := Fin.ext (by dsimp; omega)
    simp only [hr']
    refine Nat.mul_le_mul_right _ ?_
    simp only [Bool.true_and, ↓reduceIte]
    have hl1 : 1 ≤ (if clauseHasLit (φ r) (φ r).l1.var true then 1 else 0) +
        (if clauseHasLit (φ r) (φ r).l1.var false then 1 else 0) := by
      unfold clauseHasLit
      cases h : (φ r).l1 with
      | mk var pos =>
        cases pos <;> simp
    have hsum_ge : (if clauseHasLit (φ r) (φ r).l1.var true then 1 else 0) +
        (if clauseHasLit (φ r) (φ r).l1.var false then 1 else 0) ≤
        (∑ i : Fin v, if clauseHasLit (φ r) i true then 1 else 0) +
        (∑ i : Fin v, if clauseHasLit (φ r) i false then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.single_le_sum
        (f := fun i => (if clauseHasLit (φ r) i true then 1 else 0) +
          (if clauseHasLit (φ r) i false then 1 else 0))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (φ r).l1.var)
    omega

/-- Composed polynomial-size reduction mapping a strict 3-CNF `φ` and counting threshold `K`
directly to a `[0, 1]`-normalized Bayesian persuasion instance. -/
def reduce3SAT {v c : ℕ} (φ : Strict3CNF v c) (K : ℕ) : PersuasionInstance :=
  reduceInstance (threeSatWeights φ) (threeSatTarget v c) K

/-- Distinguished constant-probability probe profile `θ*` for `reduce3SAT φ K`. -/
def thetaStar3SAT {v c : ℕ} (φ : Strict3CNF v c) (K : ℕ) : Profile (reduce3SAT φ K) :=
  thetaStar (threeSatWeights φ) (threeSatTarget v c) K

/-- **Main Theorem (`FE206.fe206_disproof`)**: Complete end-to-end disproof of FE-206.
For every strict 3-CNF formula `φ` on `v ≥ 1` variables and `c ≥ 1` clauses and every counting
threshold `1 ≤ K ≤ 2 ^ v` (covering `3SAT` at `K = 1`, `MAJ-3SAT` / `PP`-complete threshold at
`K = 2^(v-1) + 1`, and `#3SAT` binary search across `1 ≤ K ≤ 2^v`), the explicit reduction
`I = reduce3SAT φ K` satisfies:
1. `[0, 1]`-normalized rational payoffs, `2v + 2c + 2` independent actions, at most `5` types
   per action, and explicit polynomial encoding size in `(v, c)`;
2. Explicit probe profile `θ*` with constant prior probability `p(θ*) ≥ 1/16`;
3. Non-vacuity: `I` admits at least one exact optimal persuasive policy;
4. **Exact optimal-face uniqueness (Theorem 1):** Every exact optimal persuasive policy `ψ` of `I`
   has `ψ_0(θ*) = 1` if `#SAT(φ) ≥ K` and `ψ_0(θ*) = 0` if `#SAT(φ) < K`;
5. **Prior-average TV-close hardness (Theorem 2):** Any valid policy `ψhat` within prior-average
   TV distance `1/32 - δ` of some optimal policy satisfies `ψhat_0(θ*) ≥ 1/2 + 16δ` if
   `#SAT(φ) ≥ K` and `≤ 1/2 - 16δ` if `#SAT(φ) < K`;
6. **Bicriteria approximate hardness (Theorem 3):** Any `γ`-persuasive, `η`-optimal policy with
   `η + 2104 (2v + 2c) A γ ≤ τ(2v + 2c, A)` satisfies `ψ_0(θ*) ≥ 3/4` if `#SAT(φ) ≥ K` and
   `≤ 1/4` if `#SAT(φ) < K`. -/
theorem fe206_disproof {v c : ℕ} (hv : 1 ≤ v) (hc : 1 ≤ c) (φ : Strict3CNF v c)
    {K : ℕ} (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ v) :
    let I := reduce3SAT φ K
    let θstar := thetaStar3SAT φ K
    let k := 2 * v + 2 * c
    let A := totalWeight (threeSatWeights φ)
    -- (1) Explicit model validity, normalization, and polynomial encoding size
    (I.IsNormalized ∧
     I.numActions = k + 2 ∧
     (∀ i, I.numTypes i ≤ 5) ∧
     A ≤ 10 ^ (v + c) ∧
     I.encodingSize ≤ 15 * (k + 2) * (4 * k * natBitLen (8 * k) + 56 * (v + c) + 188)) ∧
    -- (2) Constant ex ante probability at `θ*` and non-vacuous existence of an optimal policy
    ((1 / 16 : ℝ) ≤ I.priorProb θstar ∧
     (∃ ψ : Policy I, I.IsOptimal ψ)) ∧
    -- (3) Theorem 1: Exact optimal-face pinning for EVERY optimal persuasive policy
    (∀ ψ : Policy I, I.IsOptimal ψ →
      (K ≤ satCount φ → ψ 0 θstar = 1) ∧
      (satCount φ < K → ψ 0 θstar = 0)) ∧
    -- (4) Theorem 2: Prior-average TV-close separation
    (∀ (ψhat ψstar : Policy I) (δ : ℝ),
      I.IsValidPolicy ψhat → I.IsOptimal ψstar →
      I.priorAvgTV ψhat ψstar ≤ 1 / 32 - δ →
      (K ≤ satCount φ → 1 / 2 + 16 * δ ≤ ψhat 0 θstar) ∧
      (satCount φ < K → ψhat 0 θstar ≤ 1 / 2 - 16 * δ)) ∧
    -- (5) Theorem 3: Weakly-polynomial bicriteria separation
    (∀ (ψ : Policy I) (γ η : ℝ),
      0 ≤ γ → I.IsApproxPersuasive γ ψ → I.IsApproxOptimal η ψ →
      η + 2104 * (k : ℝ) * (A : ℝ) * γ ≤ tau k A →
      (K ≤ satCount φ → 3 / 4 ≤ ψ 0 θstar) ∧
      (satCount φ < K → ψ 0 θstar ≤ 1 / 4)) := by
  intro I θstar k A
  have hk : 1 ≤ k := by dsimp only [k]; omega
  have h5 := lemma5_parsimonious_3sat_to_subsetSum φ
  have hcount : subsetSumCount (threeSatWeights φ) (threeSatTarget v c) = satCount φ := h5.1
  have hAle : A ≤ 10 ^ (v + c) := h5.2.1
  have ha : ∀ j, 1 ≤ threeSatWeights φ j := h5.2.2.1
  have hT : threeSatTarget v c ≤ A := threeSatTarget_le_totalWeight φ
  have hK2' : K ≤ 2 ^ k := le_trans hK2 (Nat.pow_le_pow_right (by omega) (by dsimp only [k]; omega))
  have ht1 := theorem1_exact_separation hk ha hT hK1 hK2'
  have hbitA : natBitLen A ≤ 4 * (v + c) + 2 := by
    have h10_16 : 10 ^ (v + c) < 2 ^ (4 * (v + c) + 1) := by
      have hpow : 10 ^ (v + c) ≤ 16 ^ (v + c) := Nat.pow_le_pow_left (by omega) (v + c)
      have h16 : 16 ^ (v + c) = 2 ^ (4 * (v + c)) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
      have hlt : 2 ^ (4 * (v + c)) < 2 ^ (4 * (v + c) + 1) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    exact natBitLen_le_of_lt_pow (lt_of_le_of_lt hAle h10_16)
  have henc : I.encodingSize ≤
      15 * (k + 2) * (4 * k * natBitLen (8 * k) + 56 * (v + c) + 188) := by
    have h0 := ht1.2.2.2.1
    refine le_trans h0 (Nat.mul_le_mul_left _ ?_)
    dsimp only [A] at hbitA
    omega
  refine ⟨⟨ht1.1, ht1.2.1, ht1.2.2.1, hAle, henc⟩,
    ⟨ht1.2.2.2.2.1, ht1.2.2.2.2.2.1⟩,
    fun ψ hψ => ?_,
    fun ψhat ψstar δ hhat hstar htv => ?_,
    fun ψ γ η hγ hpers hopt hgap => ?_⟩
  · have h := ht1.2.2.2.2.2.2 ψ hψ
    rw [hcount] at h
    exact h
  · have h := theorem2_tv_separation hk ha hT hK1 hK2' hhat hstar htv
    rw [hcount] at h
    exact h
  · have h := theorem3_bicriteria_separation hk ha hT hK1 hK2' hγ hpers hopt hgap
    rw [hcount] at h
    exact h

/-- Corollary (Deterministic Single-Query Decision from Any Finite-Precision Exact On-the-Fly
Optimal Persuasion Sampler, Single-Stage or Two-Stage):
If a randomized algorithm `sampler` over any finite probability space `(Ω, w)` (capturing both
single-stage coin flips `r ∈ {0, 1}^t` and two-stage preprocessing `(r_0, r_1)`) outputs actions
whose induced distribution is an exact optimal persuasive policy of `reduce3SAT φ K`, then
on **every** positive-probability random tape `ω ∈ Ω`, `sampler ω (thetaStar3SAT φ K) = 0` holds
**if and only if** `K ≤ satCount φ` (deciding `#3SAT ≥ K`, hence `3SAT` and `MAJ-3SAT`,
deterministically on a single fixed tape!). -/
theorem fe206_exact_sampler_decides_3sat_threshold
    {v c : ℕ} (hv : 1 ≤ v) (hc : 1 ≤ c) (φ : Strict3CNF v c)
    {K : ℕ} (hK1 : 1 ≤ K) (hK2 : K ≤ 2 ^ v)
    {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (sampler : Ω → Profile (reduce3SAT φ K) → Fin (reduce3SAT φ K).numActions)
    (himpl : (reduce3SAT φ K).IsOptimal
      (fun i θ => ∑ ω : Ω, if sampler ω θ = i then w ω else 0))
    {ω₀ : Ω} (hω₀ : 0 < w ω₀) :
    sampler ω₀ (thetaStar3SAT φ K) = 0 ↔ K ≤ satCount φ := by
  have hmain := fe206_disproof hv hc φ hK1 hK2
  have hpin := hmain.2.2.1 _ himpl
  let θstar := thetaStar3SAT φ K
  constructor
  · intro h0
    by_contra hlt
    push Not at hlt
    have hsum0 : (∑ ω : Ω, if sampler ω θstar = 0 then w ω else 0) = 0 := hpin.2 hlt
    have hsingle : (if sampler ω₀ θstar = 0 then w ω₀ else 0) ≤
        ∑ ω : Ω, if sampler ω θstar = 0 then w ω else 0 :=
      Finset.single_le_sum (f := fun ω => if sampler ω θstar = 0 then w ω else 0)
        (fun ω _ => by split_ifs; exact hw_nn ω; exact le_rfl)
        (Finset.mem_univ ω₀)
    rw [h0, ite_eq_left_iff.mpr (fun h => (h rfl).elim)] at hsingle
    linarith
  · intro hyes
    have hsum1 : (∑ ω : Ω, if sampler ω θstar = 0 then w ω else 0) = 1 := hpin.1 hyes
    by_contra hne
    have hdiff : ∑ ω : Ω, (w ω - if sampler ω θstar = 0 then w ω else 0) = 0 := by
      rw [Finset.sum_sub_distrib, hw_sum, hsum1, sub_self]
    have hterm_nn : ∀ ω : Ω, 0 ≤ w ω - if sampler ω θstar = 0 then w ω else 0 := by
      intro ω; split_ifs; linarith; rw [sub_zero]; exact hw_nn ω
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hterm_nn ω).mp hdiff ω₀
      (Finset.mem_univ ω₀)
    rw [ite_eq_right_iff.mpr (fun h => (hne h).elim), sub_zero] at hzero
    linarith

#print axioms FE206.fe206_disproof
#print axioms FE206.fe206_exact_sampler_decides_3sat_threshold
#print axioms FE206.theorem1_exact_separation
#print axioms FE206.theorem2_tv_separation
#print axioms FE206.theorem3_bicriteria_separation
#print axioms FE206.lemma5_parsimonious_3sat_to_subsetSum

end FE206
