import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

namespace FE327

noncomputable section

set_option Elab.async false
set_option linter.all false

/-!
FE-327: Complete Dichotomy for Sender-Optimal Cheap Talk with Constant Receiver Actions

This file formalizes the complete sharp dichotomy resolving FE-327 (`specs/327.md`):
- **Model**: Finite cheap-talk game `(Fin n, Fin k, μ, uS, uR)`, exact finite-message
  cheap-talk equilibrium `IsCheapTalkEq`, and sender expected payoff `senderPayoff`.
- **Theorem 1 (`three_message_reduction_k3`, `tightness_k3_four_states`)**:
  For `k = 3`, every finite-message cheap-talk equilibrium reduces to a `3`-message
  equilibrium with at least as large sender payoff, and `3` messages are strictly tight
  on a `4`-state uniform-prior integer-payoff game (`5 < 55 / 6`).
- **Theorem 2 (`lp_decoupling_iff_k3`, `lp_decoupling_iff_k3_exact`, `k3Subproblems_card_le`)**:
  Exact decoupled `(LP1, LP2)` characterization over at most `O(n^3)` cyclic breakpoint
  partitions and `7^3 = 343` nonempty support triples.
- **Theorem 3 (`subsetSum_completeness`, `subsetSum_soundness_gap`, `fe327_k_ge_4_reduction`)**:
  Exact Karp reduction from `SubsetSum` to `k = 4` (and every fixed `k ≥ 4` via strictly
  dominated padding) with uniform prior, integer utilities, and exact `1 / (2m + 1)` gap.
- **Proposition 4 (`message_lower_bound_k4`)**:
  For every `m ≥ 3`, the `(2m + 1)`-state, `4`-action instance with `a_i = 1, T = m`
  attains `2m / (2m + 1)` with `m + 1` messages, and every optimal equilibrium uses at
  least `m + 1 = (n + 1) / 2` distinct active messages.
-/

/-! ## Section 1: Exact Cheap-Talk Model -/

/-- A finite single-sender, single-receiver cheap-talk game with `n` states and `k` actions. -/
structure CheapTalkGame (n k : ℕ) where
  μ : Fin n → ℝ
  uS : Fin n → Fin k → ℝ
  uR : Fin n → Fin k → ℝ
  μ_nonneg : ∀ ω, 0 ≤ μ ω
  μ_sum : ∑ ω, μ ω = 1

/-- Exact finite-message cheap-talk equilibrium over `Fin M` matching `specs/327.md`:
stochastic sender `σ`, mixed receiver `x`, exact Sender IC, and exact Receiver Obedience. -/
structure IsCheapTalkEq {n k M : ℕ} (G : CheapTalkGame n k)
    (σ : Fin n → Fin M → ℝ) (x : Fin M → Fin k → ℝ) : Prop where
  σ_nonneg : ∀ ω m, 0 ≤ σ ω m
  σ_sum : ∀ ω, ∑ m, σ ω m = 1
  x_nonneg : ∀ m a, 0 ≤ x m a
  x_sum : ∀ m, ∑ a, x m a = 1
  senderIC : ∀ ω m m', 0 < σ ω m →
    ∑ a, G.uS ω a * x m' a ≤ ∑ a, G.uS ω a * x m a
  receiverOb : ∀ m a a', 0 < x m a →
    ∑ ω, G.μ ω * σ ω m * G.uR ω a' ≤ ∑ ω, G.μ ω * σ ω m * G.uR ω a

/-- Expected sender payoff of `(σ, x)` in cheap-talk game `G`. -/
def senderPayoff {n k M : ℕ} (G : CheapTalkGame n k)
    (σ : Fin n → Fin M → ℝ) (x : Fin M → Fin k → ℝ) : ℝ :=
  ∑ ω, ∑ m, G.μ ω * σ ω m * (∑ a, G.uS ω a * x m a)

/-- Unnormalized-posterior representation `q m ω = μ ω * σ ω m` of a cheap-talk equilibrium. -/
structure IsUnnormEq {n k M : ℕ} (G : CheapTalkGame n k)
    (q : Fin M → Fin n → ℝ) (x : Fin M → Fin k → ℝ) : Prop where
  q_nonneg : ∀ m ω, 0 ≤ q m ω
  q_sum : ∀ ω, ∑ m, q m ω = G.μ ω
  x_nonneg : ∀ m a, 0 ≤ x m a
  x_sum : ∀ m, ∑ a, x m a = 1
  senderIC : ∀ ω m m', 0 < q m ω →
    ∑ a, G.uS ω a * x m' a ≤ ∑ a, G.uS ω a * x m a
  receiverOb : ∀ m a a', 0 < x m a →
    ∑ ω, q m ω * G.uR ω a' ≤ ∑ ω, q m ω * G.uR ω a

/-- Expected sender payoff in unnormalized-posterior form. -/
def unnormPayoff {n k M : ℕ} (G : CheapTalkGame n k)
    (q : Fin M → Fin n → ℝ) (x : Fin M → Fin k → ℝ) : ℝ :=
  ∑ ω, ∑ m, q m ω * (∑ a, G.uS ω a * x m a)

private lemma isCheapTalkEq_to_unnorm {n k M : ℕ} {G : CheapTalkGame n k}
    {σ : Fin n → Fin M → ℝ} {x : Fin M → Fin k → ℝ}
    (h : IsCheapTalkEq G σ x) :
    IsUnnormEq G (fun m ω => G.μ ω * σ ω m) x ∧
      unnormPayoff G (fun m ω => G.μ ω * σ ω m) x = senderPayoff G σ x := by
  refine ⟨⟨?_, ?_, h.x_nonneg, h.x_sum, ?_, h.receiverOb⟩, rfl⟩
  · intro m ω
    exact mul_nonneg (G.μ_nonneg ω) (h.σ_nonneg ω m)
  · intro ω
    rw [← Finset.mul_sum, h.σ_sum ω, mul_one]
  · intro ω m m' hpos
    have hσ : 0 < σ ω m := by
      by_contra hle
      push Not at hle
      have h0 : σ ω m = 0 := le_antisymm hle (h.σ_nonneg ω m)
      simp [h0] at hpos
    exact h.senderIC ω m m' hσ

private lemma isUnnormEq_to_cheapTalk {n k M : ℕ} (hM : 1 ≤ M) {G : CheapTalkGame n k}
    {q : Fin M → Fin n → ℝ} {x : Fin M → Fin k → ℝ}
    (h : IsUnnormEq G q x) :
    ∃ σ : Fin n → Fin M → ℝ, IsCheapTalkEq G σ x ∧
      senderPayoff G σ x = unnormPayoff G q x := by
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hmax : ∀ ω : Fin n, ∃ m₀ : Fin M,
      ∀ m' : Fin M, ∑ a, G.uS ω a * x m' a ≤ ∑ a, G.uS ω a * x m₀ a := by
    intro ω
    obtain ⟨m₀, _, hm₀⟩ := Finset.exists_max_image Finset.univ
      (fun m : Fin M => ∑ a, G.uS ω a * x m a) Finset.univ_nonempty
    exact ⟨m₀, fun m' => hm₀ m' (Finset.mem_univ m')⟩
  choose mBest hmBest using hmax
  let σ : Fin n → Fin M → ℝ := fun ω m =>
    if 0 < G.μ ω then q m ω / G.μ ω else if m = mBest ω then 1 else 0
  have hmul : ∀ ω m, G.μ ω * σ ω m = q m ω := by
    intro ω m
    dsimp only [σ]
    split_ifs with hμ
    · exact mul_div_cancel₀ _ (ne_of_gt hμ)
    · have hμ0 : G.μ ω = 0 := le_antisymm (not_lt.mp hμ) (G.μ_nonneg ω)
      have hq0 : q m ω = 0 := by
        have hsum := h.q_sum ω
        rw [hμ0] at hsum
        have hle : q m ω ≤ ∑ m', q m' ω :=
          Finset.single_le_sum (fun m' _ => h.q_nonneg m' ω) (Finset.mem_univ m)
        linarith [h.q_nonneg m ω]
      simp [hμ0, hq0]
    · have hμ0 : G.μ ω = 0 := le_antisymm (not_lt.mp hμ) (G.μ_nonneg ω)
      have hq0 : q m ω = 0 := by
        have hsum := h.q_sum ω
        rw [hμ0] at hsum
        have hle : q m ω ≤ ∑ m', q m' ω :=
          Finset.single_le_sum (fun m' _ => h.q_nonneg m' ω) (Finset.mem_univ m)
        linarith [h.q_nonneg m ω]
      simp [hμ0, hq0]
  refine ⟨σ, ⟨?_, ?_, h.x_nonneg, h.x_sum, ?_, ?_⟩, ?_⟩
  · intro ω m
    dsimp only [σ]
    split_ifs with hμ
    · exact div_nonneg (h.q_nonneg m ω) (le_of_lt hμ)
    · norm_num
    · norm_num
  · intro ω
    dsimp only [σ]
    split_ifs with hμ
    · simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, h.q_sum ω, mul_inv_cancel₀ (ne_of_gt hμ)]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro ω m m' hpos
    dsimp only [σ] at hpos
    split_ifs at hpos with hμ hm
    · have hqpos : 0 < q m ω := by
        by_contra hle
        push Not at hle
        have hq0 : q m ω = 0 := le_antisymm hle (h.q_nonneg m ω)
        simp [hq0] at hpos
      exact h.senderIC ω m m' hqpos
    · subst hm
      exact hmBest ω m'
    · linarith
  · intro m a a' hx
    simpa only [hmul] using h.receiverOb m a a' hx
  · simp only [senderPayoff, unnormPayoff, hmul]

private lemma unnormEq_pad {n k r M : ℕ} (hr : 1 ≤ r) (hrM : r ≤ M)
    {G : CheapTalkGame n k} {q : Fin r → Fin n → ℝ} {x : Fin r → Fin k → ℝ}
    (h : IsUnnormEq G q x) :
    ∃ (q' : Fin M → Fin n → ℝ) (x' : Fin M → Fin k → ℝ),
      IsUnnormEq G q' x' ∧ unnormPayoff G q' x' = unnormPayoff G q x := by
  let emb : Fin r → Fin M := fun m => ⟨m.val, lt_of_lt_of_le m.isLt hrM⟩
  let q' : Fin M → Fin n → ℝ := fun m ω =>
    if hm : m.val < r then q ⟨m.val, hm⟩ ω else 0
  let x' : Fin M → Fin k → ℝ := fun m =>
    if hm : m.val < r then x ⟨m.val, hm⟩ else x ⟨0, hr⟩
  have hsum_q : ∀ ω, ∑ m : Fin M, q' m ω = ∑ m : Fin r, q m ω := by
    intro ω
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m _ => ?_
        simp [q', emb]
      · intro a _ b _ hab
        exact Fin.ext (by simpa [emb] using congrArg Fin.val hab)
    · intro m _ hm
      have hnot : ¬ m.val < r := by
        intro hlt
        exact hm (Finset.mem_image.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [q', hnot]
  refine ⟨q', x', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m ω
    dsimp only [q']
    split_ifs with hm
    · exact h.q_nonneg ⟨m.val, hm⟩ ω
    · rfl
  · intro ω
    rw [hsum_q ω, h.q_sum ω]
  · intro m a
    dsimp only [x']
    split_ifs with hm
    · exact h.x_nonneg ⟨m.val, hm⟩ a
    · exact h.x_nonneg ⟨0, hr⟩ a
  · intro m
    dsimp only [x']
    split_ifs with hm
    · exact h.x_sum ⟨m.val, hm⟩
    · exact h.x_sum ⟨0, hr⟩
  · intro ω m m' hpos
    dsimp only [q'] at hpos
    split_ifs at hpos with hm
    · dsimp only [x']
      rw [dif_pos hm]
      split_ifs with hm'
      · exact h.senderIC ω ⟨m.val, hm⟩ ⟨m'.val, hm'⟩ hpos
      · exact h.senderIC ω ⟨m.val, hm⟩ ⟨0, hr⟩ hpos
    · linarith
  · intro m a a' hx
    dsimp only [q']
    split_ifs with hm
    · dsimp only [x'] at hx
      rw [dif_pos hm] at hx
      exact h.receiverOb ⟨m.val, hm⟩ a a' hx
    · simp
  · simp only [unnormPayoff]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m _ => ?_
        simp [q', x', emb]
      · intro a _ b _ hab
        exact Fin.ext (by simpa [emb] using congrArg Fin.val hab)
    · intro m _ hm
      have hnot : ¬ m.val < r := by
        intro hlt
        exact hm (Finset.mem_image.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [q', hnot]

/-! ## Section 2: Elementary Linear Algebra & 2D Planar Convex Geometry -/

/-- Elementary Gaussian elimination: any `k < r` homogeneous linear equations on `Fin r → ℝ`
have a nonzero solution. -/
private lemma exists_nonzero_ker_fin :
    ∀ {k r : ℕ}, k < r → ∀ L : Fin k → Fin r → ℝ,
      ∃ δ : Fin r → ℝ, (∃ i, δ i ≠ 0) ∧ ∀ j, ∑ i, L j i * δ i = 0
  | 0, r, hr, _ => by
      refine ⟨fun _ => 1, ⟨⟨0, hr⟩, one_ne_zero⟩, fun j => Fin.elim0 j⟩
  | k + 1, 0, hr, _ => absurd hr (Nat.not_lt_zero _)
  | k + 1, r + 1, hr, L => by
      by_cases hzero : ∀ i : Fin (r + 1), L 0 i = 0
      · have hkr : k < r + 1 := Nat.lt_of_succ_lt hr
        obtain ⟨δ, hδne, hδ⟩ := exists_nonzero_ker_fin hkr (fun j => L j.succ)
        refine ⟨δ, hδne, fun j => ?_⟩
        refine Fin.cases ?_ (fun j' => hδ j') j
        simp [hzero]
      · push Not at hzero
        obtain ⟨i₀, hi₀⟩ := hzero
        have hkr : k < r := Nat.lt_of_succ_lt_succ hr
        let L' : Fin k → Fin r → ℝ := fun j u =>
          L j.succ (i₀.succAbove u) - (L j.succ i₀ / L 0 i₀) * L 0 (i₀.succAbove u)
        obtain ⟨δ', ⟨u₀, hu₀⟩, hδ'⟩ := exists_nonzero_ker_fin hkr L'
        let c₀ : ℝ := -(∑ u : Fin r, L 0 (i₀.succAbove u) * δ' u) / L 0 i₀
        let δ : Fin (r + 1) → ℝ := i₀.insertNth c₀ δ'
        have hδ_i₀ : δ i₀ = c₀ := by simp [δ]
        have hδ_succ : ∀ u : Fin r, δ (i₀.succAbove u) = δ' u := by
          intro u; simp [δ]
        refine ⟨δ, ⟨i₀.succAbove u₀, by rw [hδ_succ]; exact hu₀⟩, fun j => ?_⟩
        rw [Fin.sum_univ_succAbove _ i₀]
        simp_rw [hδ_i₀, hδ_succ]
        refine Fin.cases ?_ (fun j' => ?_) j
        · dsimp only [c₀]
          have : L 0 i₀ * (-(∑ u : Fin r, L 0 (i₀.succAbove u) * δ' u) / L 0 i₀) =
              -(∑ u : Fin r, L 0 (i₀.succAbove u) * δ' u) := by
            field_simp [hi₀]
          linarith
        · have h0 := hδ' j'
          dsimp only [L'] at h0
          have hexp : ∑ u : Fin r, (L j'.succ (i₀.succAbove u) -
                L j'.succ i₀ / L 0 i₀ * L 0 (i₀.succAbove u)) * δ' u =
              (∑ u : Fin r, L j'.succ (i₀.succAbove u) * δ' u) -
                (L j'.succ i₀ / L 0 i₀) * (∑ u : Fin r, L 0 (i₀.succAbove u) * δ' u) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u _ => by ring
          rw [hexp] at h0
          dsimp only [c₀]
          have hterm : L j'.succ i₀ * (-(∑ u : Fin r, L 0 (i₀.succAbove u) * δ' u) / L 0 i₀) =
              -(L j'.succ i₀ / L 0 i₀ * ∑ u : Fin r, L 0 (i₀.succAbove u) * δ' u) := by
            field_simp [hi₀]
          linarith

/-- Specialization to 3 homogeneous linear equations on `Fin r → ℝ` with `r ≥ 4`. -/
private lemma exists_nonzero_ker_three {r : ℕ} (hr : 4 ≤ r)
    (L₀ L₁ L₂ : Fin r → ℝ) :
    ∃ δ : Fin r → ℝ, (∃ i, δ i ≠ 0) ∧
      (∑ i, L₀ i * δ i = 0) ∧ (∑ i, L₁ i * δ i = 0) ∧ (∑ i, L₂ i * δ i = 0) := by
  let L : Fin 3 → Fin r → ℝ := ![L₀, L₁, L₂]
  obtain ⟨δ, hne, hker⟩ := exists_nonzero_ker_fin (show 3 < r by omega) L
  exact ⟨δ, hne, hker 0, hker 1, hker 2⟩

/-! ### 2D Planar Algebra & Cyclic Ray Ordering -/

/-- 2D cross product (signed determinant) `u.1 * v.2 - u.2 * v.1`. -/
private def cross2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- 2D dot product `u.1 * v.1 + u.2 * v.2`. -/
private def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- 2D subtraction. -/
private def sub2 (u v : ℝ × ℝ) : ℝ × ℝ := (u.1 - v.1, u.2 - v.2)

/-- 2D addition. -/
private def add2 (u v : ℝ × ℝ) : ℝ × ℝ := (u.1 + v.1, u.2 + v.2)

/-- 2D scalar multiplication. -/
private def smul2 (c : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (c * u.1, c * u.2)

/-- Outward 90°-clockwise normal `(v.2, -v.1)` of a counterclockwise edge vector `v`. -/
private def rotCW (v : ℝ × ℝ) : ℝ × ℝ := (v.2, -v.1)

private lemma cross2_self (u : ℝ × ℝ) : cross2 u u = 0 := by
  simp [cross2]; ring

private lemma cross2_swap (u v : ℝ × ℝ) : cross2 v u = -cross2 u v := by
  simp [cross2]; ring

private lemma dot2_rotCW_self (v : ℝ × ℝ) : dot2 (rotCW v) v = 0 := by
  simp [dot2, rotCW]; ring

private lemma dot2_rotCW_eq_neg_cross2 (v w : ℝ × ℝ) :
    dot2 (rotCW v) w = -cross2 v w := by
  simp [dot2, rotCW, cross2]; ring

private lemma cross2_rotCW (v w : ℝ × ℝ) :
    cross2 (rotCW v) (rotCW w) = cross2 v w := by
  simp [cross2, rotCW]; ring

/-- 2D Cramer identity: `(cross2 a c) • b = (cross2 b c) • a + (cross2 a b) • c`. -/
private lemma cramer2 (a b c : ℝ × ℝ) :
    cross2 a c * b.1 = cross2 b c * a.1 + cross2 a b * c.1 ∧
    cross2 a c * b.2 = cross2 b c * a.2 + cross2 a b * c.2 := by
  constructor <;> simp [cross2] <;> ring

/-- Upper half-plane indicator for exact counterclockwise ray ordering (no trigonometry). -/
private def upper2 (v : ℝ × ℝ) : Prop := 0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1)

/-- Exact counterclockwise strict order on nonzero 2D rays starting from the positive x-axis. -/
private def rayLT (u v : ℝ × ℝ) : Prop :=
  (upper2 u ∧ ¬upper2 v) ∨ ((upper2 u ↔ upper2 v) ∧ 0 < cross2 u v)

/-- Positive ray equivalence on nonzero 2D vectors. -/
private def sameRay2 (u v : ℝ × ℝ) : Prop :=
  u ≠ (0, 0) ∧ v ≠ (0, 0) ∧ (upper2 u ↔ upper2 v) ∧ cross2 u v = 0

private lemma sameRay2_iff_exists_pos {u v : ℝ × ℝ} (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) :
    sameRay2 u v ↔ ∃ t : ℝ, 0 < t ∧ v = smul2 t u := by
  constructor
  · rintro ⟨_, _, hup, hcr⟩
    simp only [cross2] at hcr
    have hcases : (0 < u.2 ∧ 0 < v.2) ∨ (u.2 < 0 ∧ v.2 < 0) ∨
        (u.2 = 0 ∧ v.2 = 0 ∧ ((0 < u.1 ∧ 0 < v.1) ∨ (u.1 < 0 ∧ v.1 < 0))) := by
      rcases lt_trichotomy u.2 0 with hu2 | hu2 | hu2
      · have hnu : ¬upper2 u := by
          rintro (h | ⟨h, _⟩) <;> linarith
        have hnv : ¬upper2 v := mt hup.mpr hnu
        rcases lt_trichotomy v.2 0 with hv2 | hv2 | hv2
        · exact Or.inr (Or.inl ⟨hu2, hv2⟩)
        · have hv1 : v.1 < 0 := by
            rcases lt_trichotomy v.1 0 with h | h | h
            · exact h
            · exfalso; exact hv (Prod.ext h hv2)
            · exfalso; exact hnv (Or.inr ⟨hv2, h⟩)
          have hpos : 0 < u.2 * v.1 := mul_pos_of_neg_of_neg hu2 hv1
          rw [hv2] at hcr; linarith
        · exfalso; exact hnv (Or.inl hv2)
      · rcases lt_trichotomy u.1 0 with hu1 | hu1 | hu1
        · have hnu : ¬upper2 u := by
            rintro (h | ⟨_, h⟩) <;> linarith
          have hnv : ¬upper2 v := mt hup.mpr hnu
          have hv2 : v.2 = 0 := by
            rw [hu2] at hcr
            have : u.1 * v.2 = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left (ne_of_lt hu1)
          have hv1 : v.1 < 0 := by
            rcases lt_trichotomy v.1 0 with h | h | h
            · exact h
            · exfalso; exact hv (Prod.ext h hv2)
            · exfalso; exact hnv (Or.inr ⟨hv2, h⟩)
          exact Or.inr (Or.inr ⟨hu2, hv2, Or.inr ⟨hu1, hv1⟩⟩)
        · exfalso; exact hu (Prod.ext hu1 hu2)
        · have hpu : upper2 u := Or.inr ⟨hu2, hu1⟩
          have hpv : upper2 v := hup.mp hpu
          have hv2 : v.2 = 0 := by
            rw [hu2] at hcr
            have : u.1 * v.2 = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hu1)
          have hv1 : 0 < v.1 := by
            rcases hpv with h | ⟨_, h⟩
            · linarith
            · exact h
          exact Or.inr (Or.inr ⟨hu2, hv2, Or.inl ⟨hu1, hv1⟩⟩)
      · have hpu : upper2 u := Or.inl hu2
        have hpv : upper2 v := hup.mp hpu
        rcases hpv with hv2 | ⟨hv2, hv1⟩
        · exact Or.inl ⟨hu2, hv2⟩
        · have hpos : 0 < u.2 * v.1 := mul_pos hu2 hv1
          rw [hv2] at hcr; linarith
    rcases hcases with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ | ⟨hu2, hv2, ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩⟩
    · refine ⟨v.2 / u.2, div_pos hv2 hu2, Prod.ext ?_ ?_⟩
      · simp only [smul2]; field_simp [ne_of_gt hu2]; linarith
      · simp only [smul2]; field_simp [ne_of_gt hu2]
    · refine ⟨v.2 / u.2, div_pos_of_neg_of_neg hv2 hu2, Prod.ext ?_ ?_⟩
      · simp only [smul2]; field_simp [ne_of_lt hu2]; linarith
      · simp only [smul2]; field_simp [ne_of_lt hu2]
    · refine ⟨v.1 / u.1, div_pos hv1 hu1, Prod.ext ?_ ?_⟩
      · simp only [smul2]; field_simp [ne_of_gt hu1]
      · simp [smul2, hu2, hv2]
    · refine ⟨v.1 / u.1, div_pos_of_neg_of_neg hv1 hu1, Prod.ext ?_ ?_⟩
      · simp only [smul2]; field_simp [ne_of_lt hu1]
      · simp [smul2, hu2, hv2]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨hu, hv, ?_, ?_⟩
    · simp only [upper2, smul2]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl (mul_pos ht h)
        · exact Or.inr ⟨by simp [h1], mul_pos ht h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl (pos_of_mul_pos_right h (le_of_lt ht))
        · exact Or.inr ⟨by nlinarith, pos_of_mul_pos_right h2 (le_of_lt ht)⟩
    · simp [cross2, smul2]; ring

private lemma rayLT_irrefl (u : ℝ × ℝ) : ¬rayLT u u := by
  simp [rayLT, cross2_self]

private lemma rayLT_asymm {u v : ℝ × ℝ} (h : rayLT u v) : ¬rayLT v u := by
  rcases h with ⟨hu, hv⟩ | ⟨hiff, hcr⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · exact hv h1
    · exact hv (h1.mpr hu)
  · rintro (⟨h1, h2⟩ | ⟨_, hcr2⟩)
    · exact h2 (hiff.mpr h1)
    · rw [cross2_swap] at hcr2; linarith

private lemma cross2_trans_upper {u v w : ℝ × ℝ}
    (hu : upper2 u) (hv : upper2 v) (hw : upper2 w)
    (h1 : 0 < cross2 u v) (h2 : 0 < cross2 v w) : 0 < cross2 u w := by
  simp only [cross2] at h1 h2 ⊢
  rcases hv with hv2 | ⟨hv2, hv1⟩
  · rcases hu with hu2 | ⟨hu2, hu1⟩
    · rcases hw with hw2 | ⟨hw2, hw1⟩
      · nlinarith
      · have : 0 < v.2 * w.1 := mul_pos hv2 hw1
        rw [hw2] at h2; linarith
    · rcases hw with hw2 | ⟨hw2, hw1⟩
      · have : 0 < u.1 * w.2 := mul_pos hu1 hw2
        rw [hu2]; linarith
      · have : 0 < v.2 * w.1 := mul_pos hv2 hw1
        rw [hw2] at h2; linarith
  · rcases hu with hu2 | ⟨hu2, hu1⟩
    · have : 0 < u.2 * v.1 := mul_pos hu2 hv1
      rw [hv2] at h1; linarith
    · rw [hu2, hv2] at h1; linarith

private lemma cross2_trans_lower {u v w : ℝ × ℝ}
    (hu : ¬upper2 u) (hv : ¬upper2 v) (hw : ¬upper2 w)
    (hun : u ≠ (0, 0)) (hvn : v ≠ (0, 0)) (hwn : w ≠ (0, 0))
    (h1 : 0 < cross2 u v) (h2 : 0 < cross2 v w) : 0 < cross2 u w := by
  have hneg : ∀ z : ℝ × ℝ, ¬upper2 z → z ≠ (0, 0) → upper2 (-z.1, -z.2) := by
    intro z hnz hzne
    rcases lt_trichotomy z.2 0 with hz2 | hz2 | hz2
    · exact Or.inl (by linarith)
    · rcases lt_trichotomy z.1 0 with hz1 | hz1 | hz1
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exfalso; exact hzne (Prod.ext hz1 hz2)
      · exfalso; exact hnz (Or.inr ⟨hz2, hz1⟩)
    · exfalso; exact hnz (Or.inl hz2)
  have hc : ∀ a b : ℝ × ℝ, cross2 (-a.1, -a.2) (-b.1, -b.2) = cross2 a b := by
    intro a b; simp [cross2]
  rw [← hc u w]
  exact cross2_trans_upper (hneg u hu hun) (hneg v hv hvn) (hneg w hw hwn)
    (by rw [hc]; exact h1) (by rw [hc]; exact h2)

private lemma rayLT_trans {u v w : ℝ × ℝ}
    (hun : u ≠ (0, 0)) (hvn : v ≠ (0, 0)) (hwn : w ≠ (0, 0))
    (h1 : rayLT u v) (h2 : rayLT v w) : rayLT u w := by
  rcases h1 with ⟨hu, hnv⟩ | ⟨huv, hcr1⟩
  · rcases h2 with ⟨hv, _⟩ | ⟨hvw, _⟩
    · exact absurd hv hnv
    · exact Or.inl ⟨hu, fun hw => hnv (hvw.mpr hw)⟩
  · rcases h2 with ⟨hv, hnw⟩ | ⟨hvw, hcr2⟩
    · exact Or.inl ⟨huv.mpr hv, hnw⟩
    · refine Or.inr ⟨huv.trans hvw, ?_⟩
      by_cases hu : upper2 u
      · exact cross2_trans_upper hu (huv.mp hu) (hvw.mp (huv.mp hu)) hcr1 hcr2
      · exact cross2_trans_lower hu (fun h => hu (huv.mpr h))
          (fun h => hu (huv.mpr (hvw.mpr h))) hun hvn hwn hcr1 hcr2

private lemma rayLT_trichotomy {u v : ℝ × ℝ} (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) :
    rayLT u v ∨ sameRay2 u v ∨ rayLT v u := by
  by_cases h1 : upper2 u <;> by_cases h2 : upper2 v
  · rcases lt_trichotomy (cross2 u v) 0 with hc | hc | hc
    · exact Or.inr (Or.inr (Or.inr ⟨by simp [h1, h2], by rw [cross2_swap]; linarith⟩))
    · exact Or.inr (Or.inl ⟨hu, hv, by simp [h1, h2], hc⟩)
    · exact Or.inl (Or.inr ⟨by simp [h1, h2], hc⟩)
  · exact Or.inl (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
  · rcases lt_trichotomy (cross2 u v) 0 with hc | hc | hc
    · exact Or.inr (Or.inr (Or.inr ⟨by simp [h1, h2], by rw [cross2_swap]; linarith⟩))
    · exact Or.inr (Or.inl ⟨hu, hv, by simp [h1, h2], hc⟩)
    · exact Or.inl (Or.inr ⟨by simp [h1, h2], hc⟩)

/-- If `cross2 u v > 0` and `cross2 v w > 0`, then `v` lies strictly
between `u` and `w` in cyclic `rayLT` order. -/
private lemma rayLT_between_of_cross2 {u v w : ℝ × ℝ}
    (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) (hw : w ≠ (0, 0))
    (huv : 0 < cross2 u v) (hvw : 0 < cross2 v w) :
    (rayLT u w → rayLT u v ∧ rayLT v w) ∧
    (rayLT w u → rayLT u v ∨ rayLT v w) := by
  have hneg : ∀ z : ℝ × ℝ, ¬upper2 z → z ≠ (0, 0) → upper2 (-z.1, -z.2) := by
    intro z hnz hzne
    rcases lt_trichotomy z.2 0 with hz2 | hz2 | hz2
    · exact Or.inl (by linarith)
    · rcases lt_trichotomy z.1 0 with hz1 | hz1 | hz1
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exfalso; exact hzne (Prod.ext hz1 hz2)
      · exfalso; exact hnz (Or.inr ⟨hz2, hz1⟩)
    · exfalso; exact hnz (Or.inl hz2)
  have hcheck : ∀ a b : ℝ × ℝ, 0 < cross2 a b →
      (upper2 a ∧ upper2 b → rayLT a b) ∧
      (¬upper2 a ∧ ¬upper2 b → rayLT a b) := fun a b h =>
    ⟨fun ⟨ha, hb⟩ => Or.inr ⟨by simp [ha, hb], h⟩,
     fun ⟨ha, hb⟩ => Or.inr ⟨by simp [ha, hb], h⟩⟩
  constructor
  · intro huw
    by_cases h1 : upper2 u <;> by_cases h2 : upper2 v <;> by_cases h3 : upper2 w
    · -- T, T, T
      exact ⟨(hcheck u v huv).1 ⟨h1, h2⟩, (hcheck v w hvw).1 ⟨h2, h3⟩⟩
    · -- T, T, F
      exact ⟨(hcheck u v huv).1 ⟨h1, h2⟩, Or.inl ⟨h2, h3⟩⟩
    · -- T, F, T: cross u v > 0 and cross v w > 0 => cross (-v) w > 0? Wait:
      -- u, w upper, rayLT u w => cross u w > 0; -v upper, cross u (-v) < 0 -> cross (-v) u > 0
      -- and cross w (-v) = -cross w v = cross v w > 0! So cross w (-v) > 0, cross (-v) u > 0 => cross w u > 0!
      exfalso
      have hcuw : 0 < cross2 u w := by
        rcases huw with ⟨_, h⟩ | ⟨_, hc⟩
        · exact absurd h3 h
        · exact hc
      have h1' : 0 < cross2 w (-v.1, -v.2) := by simp [cross2] at hvw ⊢; linarith
      have h2' : 0 < cross2 (-v.1, -v.2) u := by simp [cross2] at huv ⊢; linarith
      have h3' := cross2_trans_upper h3 (hneg v h2 hv) h1 h1' h2'
      rw [cross2_swap] at h3'; linarith
    · -- T, F, F
      exact ⟨Or.inl ⟨h1, h2⟩, (hcheck v w hvw).2 ⟨h2, h3⟩⟩
    · -- F, T, T
      exfalso; exact rayLT_asymm (Or.inl ⟨h3, h1⟩) huw
    · -- F, T, F
      exfalso
      have hcuw : 0 < cross2 u w := by
        rcases huw with ⟨h, _⟩ | ⟨_, hc⟩
        · exact absurd h h1
        · exact hc
      have h1' : 0 < cross2 (-w.1, -w.2) v := by simp [cross2] at hvw ⊢; linarith
      have h2' : 0 < cross2 v (-u.1, -u.2) := by simp [cross2] at huv ⊢; linarith
      have h3' := cross2_trans_upper (hneg w h3 hw) h2 (hneg u h1 hu) h1' h2'
      simp [cross2] at h3' hcuw
      linarith
    · -- F, F, T
      exfalso; exact rayLT_asymm (Or.inl ⟨h3, h1⟩) huw
    · -- F, F, F
      exact ⟨(hcheck u v huv).2 ⟨h1, h2⟩, (hcheck v w hvw).2 ⟨h2, h3⟩⟩
  · intro hwu
    by_cases h1 : upper2 u <;> by_cases h2 : upper2 v <;> by_cases h3 : upper2 w
    · -- T, T, T
      exfalso
      have hcwu : 0 < cross2 w u := by
        rcases hwu with ⟨_, h⟩ | ⟨_, hc⟩
        · exact absurd h1 h
        · exact hc
      have h1' := cross2_trans_upper h3 h1 h2 hcwu huv
      have h2' := cross2_trans_upper h3 h2 h3 h1' hvw
      rw [cross2_self] at h2'; linarith
    · -- T, T, F
      exfalso; exact rayLT_asymm (Or.inl ⟨h1, h3⟩) hwu
    · -- T, F, T
      exact Or.inl (Or.inl ⟨h1, h2⟩)
    · -- T, F, F
      exfalso; exact rayLT_asymm (Or.inl ⟨h1, h3⟩) hwu
    · -- F, T, T
      exact Or.inr ((hcheck v w hvw).1 ⟨h2, h3⟩)
    · -- F, T, F
      exact Or.inr (Or.inl ⟨h2, h3⟩)
    · -- F, F, T
      exact Or.inl ((hcheck u v huv).2 ⟨h1, h2⟩)
    · -- F, F, F
      exfalso
      have hcwu : 0 < cross2 w u := by
        rcases hwu with ⟨h, _⟩ | ⟨_, hc⟩
        · exact absurd h h3
        · exact hc
      have h1' := cross2_trans_lower h3 h1 h2 hw hu hv hcwu huv
      have h2' := cross2_trans_lower h3 h2 h3 hw hv hw h1' hvw
      rw [cross2_self] at h2'; linarith

/-- If `cross2 u v > 0` and `cross2 u w ≤ 0`, then `v` lies strictly
between `u` and `w` in cyclic `rayLT` order. -/
private lemma rayLT_of_cross2_pos_cases {u v w : ℝ × ℝ}
    (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) (hw : w ≠ (0, 0))
    (huv : 0 < cross2 u v) (huw_le : cross2 u w ≤ 0) :
    (rayLT u w → rayLT u v ∧ rayLT v w) ∧
    (rayLT w u → rayLT u v ∨ rayLT v w) := by
  have hneg : ∀ z : ℝ × ℝ, ¬upper2 z → z ≠ (0, 0) → upper2 (-z.1, -z.2) := by
    intro z hnz hzne
    rcases lt_trichotomy z.2 0 with hz2 | hz2 | hz2
    · exact Or.inl (by linarith)
    · rcases lt_trichotomy z.1 0 with hz1 | hz1 | hz1
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exfalso; exact hzne (Prod.ext hz1 hz2)
      · exfalso; exact hnz (Or.inr ⟨hz2, hz1⟩)
    · exfalso; exact hnz (Or.inl hz2)
  constructor
  · intro huw
    by_cases h1 : upper2 u <;> by_cases h2 : upper2 v <;> by_cases h3 : upper2 w
    · -- T, T, T
      exfalso
      rcases huw with ⟨_, h⟩ | ⟨_, hc⟩
      · exact h h3
      · linarith
    · -- T, T, F
      exact ⟨Or.inr ⟨by simp [h1, h2], huv⟩, Or.inl ⟨h2, h3⟩⟩
    · -- T, F, T
      exfalso
      rcases huw with ⟨_, h⟩ | ⟨_, hc⟩
      · exact h h3
      · linarith
    · -- T, F, F
      refine ⟨Or.inl ⟨h1, h2⟩, ?_⟩
      by_cases h0 : cross2 u w = 0
      · have hsr : sameRay2 u (-w.1, -w.2) :=
          ⟨hu, fun h => hw (Prod.ext (by simpa using congrArg Prod.fst h)
            (by simpa using congrArg Prod.snd h)), by simp [h1, hneg w h3 hw],
            by simp [cross2] at h0 ⊢; linarith⟩
        obtain ⟨t, ht, htw⟩ := (sameRay2_iff_exists_pos hu (fun h => hw (Prod.ext
          (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h)))).mp hsr
        have hvw : 0 < cross2 v w := by
          have hw1 : w.1 = -(t * u.1) := by
            have := congrArg Prod.fst htw; simp [smul2] at this; linarith
          have hw2 : w.2 = -(t * u.2) := by
            have := congrArg Prod.snd htw; simp [smul2] at this; linarith
          simp only [cross2, hw1, hw2] at huv ⊢
          have : v.1 * -(t * u.2) - v.2 * -(t * u.1) = t * (u.1 * v.2 - u.2 * v.1) := by ring
          rw [this]; exact mul_pos ht huv
        exact Or.inr ⟨by simp [h2, h3], hvw⟩
      · have hcuw : cross2 u w < 0 := lt_of_le_of_ne huw_le h0
        have h1' : 0 < cross2 (-v.1, -v.2) u := by simp [cross2] at huv ⊢; linarith
        have h2' : 0 < cross2 u (-w.1, -w.2) := by simp [cross2] at hcuw ⊢; linarith
        have h3' := cross2_trans_upper (hneg v h2 hv) h1 (hneg w h3 hw) h1' h2'
        have hvw : 0 < cross2 v w := by simp [cross2] at h3' ⊢; linarith
        exact Or.inr ⟨by simp [h2, h3], hvw⟩
    · -- F, T, T
      exfalso; exact rayLT_asymm (Or.inl ⟨h3, h1⟩) huw
    · -- F, T, F
      exfalso
      rcases huw with ⟨h, _⟩ | ⟨_, hc⟩
      · exact h1 h
      · linarith
    · -- F, F, T
      exfalso; exact rayLT_asymm (Or.inl ⟨h3, h1⟩) huw
    · -- F, F, F
      exfalso
      rcases huw with ⟨h, _⟩ | ⟨_, hc⟩
      · exact h1 h
      · linarith
  · intro hwu
    by_cases h1 : upper2 u <;> by_cases h2 : upper2 v <;> by_cases h3 : upper2 w
    · -- T, T, T
      exact Or.inl (Or.inr ⟨by simp [h1, h2], huv⟩)
    · -- T, T, F
      exfalso; exact rayLT_asymm (Or.inl ⟨h1, h3⟩) hwu
    · -- T, F, T
      exact Or.inl (Or.inl ⟨h1, h2⟩)
    · -- T, F, F
      exfalso; exact rayLT_asymm (Or.inl ⟨h1, h3⟩) hwu
    · -- F, T, T
      right
      by_cases h0 : cross2 u w = 0
      · have hsr : sameRay2 (-u.1, -u.2) w :=
          ⟨fun h => hu (Prod.ext (by simpa using congrArg Prod.fst h)
            (by simpa using congrArg Prod.snd h)), hw, by simp [hneg u h1 hu, h3],
            by simp [cross2] at h0 ⊢; linarith⟩
        obtain ⟨t, ht, htw⟩ := (sameRay2_iff_exists_pos (fun h => hu (Prod.ext
          (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h))) hw).mp hsr
        have hvw : 0 < cross2 v w := by
          have hw1 : w.1 = t * (-u.1) := by
            have := congrArg Prod.fst htw; simp [smul2] at this; linarith
          have hw2 : w.2 = t * (-u.2) := by
            have := congrArg Prod.snd htw; simp [smul2] at this; linarith
          simp only [cross2, hw1, hw2] at huv ⊢
          have : v.1 * (t * -u.2) - v.2 * (t * -u.1) = t * (u.1 * v.2 - u.2 * v.1) := by ring
          rw [this]; exact mul_pos ht huv
        exact Or.inr ⟨by simp [h2, h3], hvw⟩
      · have hcuw : cross2 u w < 0 := lt_of_le_of_ne huw_le h0
        have h1' : 0 < cross2 v (-u.1, -u.2) := by simp [cross2] at huv ⊢; linarith
        have h2' : 0 < cross2 (-u.1, -u.2) w := by simp [cross2] at hcuw ⊢; linarith
        exact Or.inr ⟨by simp [h2, h3], cross2_trans_upper h2 (hneg u h1 hu) h3 h1' h2'⟩
    · -- F, T, F
      exact Or.inr (Or.inl ⟨h2, h3⟩)
    · -- F, F, T
      exact Or.inl (Or.inr ⟨by simp [h1, h2], huv⟩)
    · -- F, F, F
      exact Or.inl (Or.inr ⟨by simp [h1, h2], huv⟩)

/-- Every finite family indexed by `Fin r` equipped with a strict total order on its image
admits a sorting permutation `π : Fin r ≃ Fin r`. -/
private lemma exists_sorted_equiv {α : Type*} (lt : α → α → Prop)
    (hirrefl : ∀ a, ¬lt a a)
    (hasymm : ∀ a b, lt a b → ¬lt b a) :
    ∀ {r : ℕ} (f : Fin r → α),
      (∀ i j k, lt (f i) (f j) → lt (f j) (f k) → lt (f i) (f k)) →
      (∀ i j, i ≠ j → lt (f i) (f j) ∨ lt (f j) (f i)) →
      ∃ π : Fin r ≃ Fin r, ∀ i j : Fin r, i < j → lt (f (π i)) (f (π j))
  | 0, _, _, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | r + 1, f, htrans, htot => by
      have hex_min : ∀ (m : ℕ) (g : Fin (m + 1) → α),
          (∀ i j k, lt (g i) (g j) → lt (g j) (g k) → lt (g i) (g k)) →
          (∀ i j, i ≠ j → lt (g i) (g j) ∨ lt (g j) (g i)) →
          ∃ i₀ : Fin (m + 1), ∀ j : Fin (m + 1), j ≠ i₀ → lt (g i₀) (g j) := by
        intro m
        induction m with
        | zero =>
            intro g _ _
            exact ⟨0, fun j hj => absurd (Fin.ext (by omega)) hj⟩
        | succ m ih =>
            intro g htr hto
            obtain ⟨i₁, hi₁⟩ := ih (fun u => g u.succ)
              (fun i j k => htr i.succ j.succ k.succ)
              (fun i j hij => hto i.succ j.succ (fun h => hij (Fin.succ_injective _ h)))
            rcases hto 0 i₁.succ (Fin.succ_ne_zero i₁).symm with h0 | h1
            · refine ⟨0, fun j hj => ?_⟩
              obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr hj
              by_cases hu : u = i₁
              · subst hu; exact h0
              · exact htr 0 i₁.succ u.succ h0 (hi₁ u hu)
            · refine ⟨i₁.succ, fun j hj => ?_⟩
              by_cases hj0 : j = 0
              · subst hj0; exact h1
              · obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr hj0
                exact hi₁ u (fun h => hj (congrArg Fin.succ h))
      obtain ⟨i₀, hi₀⟩ := hex_min r f htrans htot
      obtain ⟨π', hπ'⟩ := exists_sorted_equiv lt hirrefl hasymm (fun u : Fin r => f (i₀.succAbove u))
        (fun i j k => htrans _ _ _)
        (fun i j hij => htot _ _ (fun h => hij (Fin.succAbove_right_injective h)))
      let toFun : Fin (r + 1) → Fin (r + 1) :=
        Fin.cases i₀ (fun u => i₀.succAbove (π' u))
      have hinj : Function.Injective toFun := by
        intro a b
        refine Fin.cases ?_ (fun u => ?_) a <;> refine Fin.cases ?_ (fun v => ?_) b
        · intro _; rfl
        · intro hab
          simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab.symm (Fin.succAbove_ne i₀ (π' v))
        · intro hab
          simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab (Fin.succAbove_ne i₀ (π' u))
        · intro hab
          simp only [toFun, Fin.cases_succ] at hab
          exact congrArg Fin.succ (π'.injective (Fin.succAbove_right_injective hab))
      let π : Fin (r + 1) ≃ Fin (r + 1) := Equiv.ofBijective toFun
        ((Finite.injective_iff_bijective).mp hinj)
      refine ⟨π, fun a b => ?_⟩
      change a < b → lt (f (toFun a)) (f (toFun b))
      refine Fin.cases ?_ (fun u => ?_) a
      · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun v _ => ?_) b
        simp only [toFun, Fin.cases_zero, Fin.cases_succ]
        exact hi₀ _ (Fin.succAbove_ne i₀ (π' v))
      · refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun v h => ?_) b
        simp only [toFun, Fin.cases_succ]
        exact hπ' u v (Fin.succ_lt_succ_iff.mp h)

/-- Cyclic successor in `Fin r` (for `r > 0`). -/
private def cycNext {r : ℕ} (hr : 0 < r) (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ hr⟩

/-- Cyclic predecessor in `Fin r` (for `r > 0`). -/
private def cycPrev {r : ℕ} (hr : 0 < r) (i : Fin r) : Fin r :=
  ⟨(i.val + r - 1) % r, Nat.mod_lt _ hr⟩

/-- Cyclic `k`-step shift in `Fin r`. -/
private def cycStep {r : ℕ} (hr : 0 < r) (s : Fin r) (k : ℕ) : Fin r :=
  ⟨(s.val + k) % r, Nat.mod_lt _ hr⟩

private lemma cycPrev_cycNext {r : ℕ} (hr : 0 < r) (i : Fin r) :
    cycPrev hr (cycNext hr i) = i := by
  apply Fin.ext
  simp only [cycPrev, cycNext]
  by_cases h : i.val + 1 < r
  · rw [Nat.mod_eq_of_lt h]
    have : i.val + 1 + r - 1 = i.val + r := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hi : i.val + 1 = r := by omega
    rw [hi, Nat.mod_self]
    have : 0 + r - 1 = r - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]; omega

private lemma cycNext_cycPrev {r : ℕ} (hr : 0 < r) (i : Fin r) :
    cycNext hr (cycPrev hr i) = i := by
  apply Fin.ext
  simp only [cycPrev, cycNext]
  by_cases h : i.val = 0
  · rw [h]
    have h1 : (0 + r - 1) % r = r - 1 := by
      rw [show 0 + r - 1 = r - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show r - 1 + 1 = r by omega, Nat.mod_self]
  · have hi := i.isLt
    have h1 : (i.val + r - 1) % r = i.val - 1 := by
      rw [show i.val + r - 1 = (i.val - 1) + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

private lemma cycNext_ne_self {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    cycNext (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext] at hv
  by_cases hlt : i.val + 1 < r
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : i.val + 1 = r := by omega
    rw [this, Nat.mod_self] at hv; omega

private lemma cycPrev_ne_cycNext {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    cycPrev (by omega) i ≠ cycNext (by omega) i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycPrev, cycNext] at hv
  have h1 := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    simp only [Nat.zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · by_cases hl : i.val + 1 < r
    · have : i.val + r - 1 = (i.val - 1) + r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl] at hv
      omega
    · have hi : i.val + 1 = r := by omega
      have : i.val + r - 1 = (i.val - 1) + r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hi, Nat.mod_self] at hv
      omega

private lemma cycStep_zero {r : ℕ} (hr : 0 < r) (s : Fin r) : cycStep hr s 0 = s := by
  apply Fin.ext; simp [cycStep, Nat.mod_eq_of_lt s.isLt]

private lemma cycStep_succ {r : ℕ} (hr : 0 < r) (s : Fin r) (k : ℕ) :
    cycStep hr s (k + 1) = cycNext hr (cycStep hr s k) := by
  apply Fin.ext
  simp only [cycStep, cycNext]
  rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma cycStep_pred_last {r : ℕ} (hr : 0 < r) (e : Fin r) :
    cycStep hr (cycNext hr e) (r - 1) = e := by
  have h := cycStep_succ hr (cycNext hr e) (r - 1)
  have h2 : cycStep hr (cycNext hr e) r = cycNext hr e := by
    apply Fin.ext; simp [cycStep, Nat.mod_eq_of_lt (cycNext hr e).isLt]
  rw [show r - 1 + 1 = r by omega, h2] at h
  have h3 := congrArg (cycPrev hr) h.symm
  rw [cycPrev_cycNext, cycPrev_cycNext] at h3
  exact h3

private lemma cycStep_eq_self_iff {r : ℕ} (hr : 0 < r) (s : Fin r) {k : ℕ} (hk : k < r) :
    cycStep hr s k = s ↔ k = 0 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [cycStep] at hv
    by_cases hlt : s.val + k < r
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : s.val + k = (s.val + k - r) + r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rintro rfl; exact cycStep_zero hr s

/-- Strict convex position for `r` points in `ℝ²`: pairwise distinct and no point is a convex
combination of the remaining points. -/
private def StrictConvexPos {r : ℕ} (y : Fin r → ℝ × ℝ) : Prop :=
  Function.Injective y ∧
  ∀ (m₀ : Fin r) (w : Fin r → ℝ),
    (∀ m, 0 ≤ w m) → w m₀ = 0 → (∑ m, w m = 1) →
    (∑ m, w m * (y m).1, ∑ m, w m * (y m).2) ≠ y m₀

/-- Helper: if `y m₀` is a convex combination of `y` with `w m₀ < 1`, then `y m₀` is a convex
combination of `{y m : m ≠ m₀}`, contradicting `StrictConvexPos y`. -/
private lemma strictConvexPos_absurd_lt_one {r : ℕ} {y : Fin r → ℝ × ℝ}
    (hconv : StrictConvexPos y) (m₀ : Fin r) (w : Fin r → ℝ)
    (hw : ∀ m, 0 ≤ w m) (hwsum : ∑ m, w m = 1) (hwm₀ : w m₀ < 1)
    (heq1 : ∑ m, w m * (y m).1 = (y m₀).1)
    (heq2 : ∑ m, w m * (y m).2 = (y m₀).2) : False := by
  have hd : 0 < 1 - w m₀ := by linarith
  let w' : Fin r → ℝ := fun m => if m = m₀ then 0 else w m / (1 - w m₀)
  have hw'_nonneg : ∀ m, 0 ≤ w' m := by
    intro m; dsimp only [w']; split_ifs
    · rfl
    · exact div_nonneg (hw m) (le_of_lt hd)
  have hw'_zero : w' m₀ = 0 := by simp [w']
  have hsum_rest : ∑ m ∈ Finset.univ.erase m₀, w m = 1 - w m₀ := by
    have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ m₀)
    linarith
  have hw'_sum : ∑ m, w' m = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀), hw'_zero, zero_add]
    have hcongr : ∑ m ∈ Finset.univ.erase m₀, w' m =
        ∑ m ∈ Finset.univ.erase m₀, w m * (1 - w m₀)⁻¹ := by
      refine Finset.sum_congr rfl fun m hm => ?_
      simp [w', Finset.ne_of_mem_erase hm, div_eq_mul_inv]
    rw [hcongr, ← Finset.sum_mul, hsum_rest, mul_inv_cancel₀ (ne_of_gt hd)]
  have hcoord : ∀ (proj : ℝ × ℝ → ℝ),
      (∑ m, w m * proj (y m) = proj (y m₀)) →
      ∑ m, w' m * proj (y m) = proj (y m₀) := by
    intro proj hpeq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀), hw'_zero, zero_mul, zero_add]
    have h1 := Finset.add_sum_erase Finset.univ (fun m => w m * proj (y m)) (Finset.mem_univ m₀)
    have hrest : ∑ m ∈ Finset.univ.erase m₀, w m * proj (y m) = (1 - w m₀) * proj (y m₀) := by
      linarith
    have hcongr : ∑ m ∈ Finset.univ.erase m₀, w' m * proj (y m) =
        (1 - w m₀)⁻¹ * ∑ m ∈ Finset.univ.erase m₀, w m * proj (y m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp [w', Finset.ne_of_mem_erase hm, div_eq_mul_inv]; ring
    rw [hcongr, hrest, inv_mul_cancel_left₀ (ne_of_gt hd)]
  exact hconv.2 m₀ w' hw'_nonneg hw'_zero hw'_sum
    (Prod.ext (hcoord Prod.fst heq1) (hcoord Prod.snd heq2))

/-- Any `r ≥ 4` points in strict convex position in `ℝ²` can be permuted into strictly convex
counterclockwise order satisfying `H_conv`: every other vertex lies strictly to the left of
every directed edge `p e → p (cycNext e)`. -/
private lemma exists_ccw_convex_polygon {r : ℕ} (hr : 4 ≤ r)
    (y : Fin r → ℝ × ℝ) (hconv : StrictConvexPos y) :
    ∃ π : Fin r ≃ Fin r,
      ∀ (e k : Fin r), k ≠ e → k ≠ cycNext (by omega) e →
        0 < cross2 (sub2 (y (π (cycNext (by omega) e))) (y (π e)))
                   (sub2 (y (π k)) (y (π e))) := by
  have hr0 : 0 < r := by omega
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
  let o : ℝ × ℝ := ((∑ m, (y m).1) / r, (∑ m, (y m).2) / r)
  let w : Fin r → ℝ × ℝ := fun m => sub2 (y m) o
  have hw_sum1 : ∑ m, (w m).1 = 0 := by
    simp only [w, sub2, o, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (ne_of_gt hrpos), sub_self]
  have hw_sum2 : ∑ m, (w m).2 = 0 := by
    simp only [w, sub2, o, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (ne_of_gt hrpos), sub_self]
  have hw_ne : ∀ m, w m ≠ (0, 0) := by
    intro m hm
    have h1 : (y m).1 = o.1 := sub_eq_zero.mp (congrArg Prod.fst hm)
    have h2 : (y m).2 = o.2 := sub_eq_zero.mp (congrArg Prod.snd hm)
    refine strictConvexPos_absurd_lt_one hconv m (fun _ => (1 : ℝ) / r)
      (fun _ => by positivity) ?_ ?_ ?_ ?_
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hrpos]
    · rw [div_lt_one hrpos]; exact_mod_cast (show 1 < r by omega)
    · simp only [← Finset.mul_sum, h1, o]; field_simp [ne_of_gt hrpos]
    · simp only [← Finset.mul_sum, h2, o]; field_simp [ne_of_gt hrpos]
  have hno_sameRay : ∀ m₁ m₂, m₁ ≠ m₂ → ¬sameRay2 (w m₁) (w m₂) := by
    intro m₁ m₂ hne hsr
    obtain ⟨t, ht, hteq⟩ := (sameRay2_iff_exists_pos (hw_ne m₁) (hw_ne m₂)).mp hsr
    have htne : t ≠ 1 := by
      intro h1
      subst h1
      have hy : y m₁ = y m₂ := by
        apply Prod.ext
        · have := congrArg Prod.fst hteq; simp [w, sub2, smul2] at this; linarith
        · have := congrArg Prod.snd hteq; simp [w, sub2, smul2] at this; linarith
      exact hne (hconv.1 hy)
    -- WLOG t < 1 (otherwise swap m₁, m₂ and replace t with t⁻¹)
    have haux : ∀ (a b : Fin r) (s : ℝ), a ≠ b → 0 < s → s < 1 → w b = smul2 s (w a) → False := by
      intro a b s hab hs0 hs1 hwb
      let wt : Fin r → ℝ := fun m => (if m = a then s else 0) + (1 - s) / r
      have hwt_nn : ∀ m, 0 ≤ wt m := by
        intro m; dsimp only [wt]; split_ifs <;> positivity
      have hwt_sum : ∑ m, wt m = 1 := by
        simp only [wt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hrpos]; ring
      have hwt_b : wt b < 1 := by
        simp only [wt, if_neg hab.symm, zero_add]
        rw [div_lt_one hrpos]
        have : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
        linarith
      -- Do fst and snd directly!
      have heq1 : ∑ m, wt m * (y m).1 = (y b).1 := by
        have h1 : (y b).1 - o.1 = s * ((y a).1 - o.1) := by
          have := congrArg Prod.fst hwb; simpa [w, sub2, smul2] using this
        have hsum : ∑ m, wt m * (y m).1 = s * (y a).1 + (1 - s) * o.1 := by
          have hexp : ∀ m, wt m * (y m).1 =
              (if m = a then s * (y a).1 else 0) + ((1 - s) / r) * (y m).1 := by
            intro m; dsimp only [wt]; split_ifs with h
            · subst h; ring
            · ring
          simp_rw [hexp]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ← Finset.mul_sum]
          dsimp only [o]
          field_simp [ne_of_gt hrpos]
        linarith
      have heq2 : ∑ m, wt m * (y m).2 = (y b).2 := by
        have h2 : (y b).2 - o.2 = s * ((y a).2 - o.2) := by
          have := congrArg Prod.snd hwb; simpa [w, sub2, smul2] using this
        have hsum : ∑ m, wt m * (y m).2 = s * (y a).2 + (1 - s) * o.2 := by
          have hexp : ∀ m, wt m * (y m).2 =
              (if m = a then s * (y a).2 else 0) + ((1 - s) / r) * (y m).2 := by
            intro m; dsimp only [wt]; split_ifs with h
            · subst h; ring
            · ring
          simp_rw [hexp]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ← Finset.mul_sum]
          dsimp only [o]
          field_simp [ne_of_gt hrpos]
        linarith
      exact strictConvexPos_absurd_lt_one hconv b wt hwt_nn hwt_sum hwt_b heq1 heq2
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · exact haux m₁ m₂ t hne ht hlt hteq
    · refine haux m₂ m₁ t⁻¹ hne.symm (inv_pos.mpr ht) (inv_lt_one_of_one_lt₀ hgt) ?_
      apply Prod.ext
      · have := congrArg Prod.fst hteq; simp only [smul2] at this ⊢; rw [this]; field_simp [ne_of_gt ht]
      · have := congrArg Prod.snd hteq; simp only [smul2] at this ⊢; rw [this]; field_simp [ne_of_gt ht]
  obtain ⟨π, hπ⟩ := exists_sorted_equiv rayLT rayLT_irrefl (fun _ _ => rayLT_asymm) w
    (fun i j k => rayLT_trans (hw_ne i) (hw_ne j) (hw_ne k))
    (fun i j hij => by
      rcases rayLT_trichotomy (hw_ne i) (hw_ne j) with h | h | h
      · exact Or.inl h
      · exact absurd h (hno_sameRay i j hij)
      · exact Or.inr h)
  let pw : Fin r → ℝ × ℝ := fun i => w (π i)
  have hpw_ne : ∀ i, pw i ≠ (0, 0) := fun i => hw_ne (π i)
  have hpw_ord : ∀ i j : Fin r, i < j → rayLT (pw i) (pw j) := hπ
  have hpw_adj : ∀ i j : Fin r, j ≠ i → j ≠ cycNext hr0 i →
      (rayLT (pw i) (pw (cycNext hr0 i)) → ¬(rayLT (pw i) (pw j) ∧ rayLT (pw j) (pw (cycNext hr0 i)))) ∧
      (rayLT (pw (cycNext hr0 i)) (pw i) → ¬(rayLT (pw i) (pw j) ∨ rayLT (pw j) (pw (cycNext hr0 i)))) := by
    intro i j hji hjni
    by_cases hlast : i.val + 1 < r
    · have hni : (cycNext hr0 i).val = i.val + 1 := Nat.mod_eq_of_lt hlast
      have hlt : i < cycNext hr0 i := by simp only [Fin.lt_def, hni]; omega
      constructor
      · intro _ ⟨h1, h2⟩
        rcases lt_trichotomy j i with hji' | hji' | hji'
        · exact rayLT_asymm (hpw_ord j i hji') h1
        · exact hji hji'
        · have hjgt : cycNext hr0 i < j := by
            simp only [Fin.lt_def, hni]
            have : j.val ≠ i.val + 1 := fun h => hjni (Fin.ext (by rw [hni]; exact h))
            have : i.val < j.val := hji'
            omega
          exact rayLT_asymm (hpw_ord (cycNext hr0 i) j hjgt) h2
      · intro hba; exact absurd (hpw_ord i (cycNext hr0 i) hlt) (rayLT_asymm hba)
    · have hilast : i.val = r - 1 := by have := i.isLt; omega
      have hni0 : cycNext hr0 i = ⟨0, hr0⟩ := Fin.ext (by simp [cycNext, hilast, Nat.sub_add_cancel hr0])
      have hgt : cycNext hr0 i < i := by simp only [Fin.lt_def, hni0, hilast]; omega
      constructor
      · intro hab; exact absurd (hpw_ord (cycNext hr0 i) i hgt) (rayLT_asymm hab)
      · intro _ hdisj
        rcases hdisj with h1 | h2
        · have hjlt : j < i := lt_of_le_of_ne (by simp only [Fin.le_def, hilast]; have := j.isLt; omega) hji
          exact rayLT_asymm (hpw_ord j i hjlt) h1
        · have hjgt : cycNext hr0 i < j := lt_of_le_of_ne
            (by simp only [Fin.le_def, hni0]; exact Nat.zero_le _) hjni.symm
          exact rayLT_asymm (hpw_ord (cycNext hr0 i) j hjgt) h2
  -- Step 1: Every consecutive gap satisfies cross2 (pw i) (pw (cycNext i)) > 0
  have hcross_adj : ∀ i : Fin r, 0 < cross2 (pw i) (pw (cycNext hr0 i)) := by
    intro i
    by_contra hle
    push Not at hle
    -- Then NO j can have cross2 (pw i) (pw j) > 0!
    have hall_le : ∀ j : Fin r, cross2 (pw i) (pw j) ≤ 0 := by
      intro j
      by_contra hpos
      push Not at hpos
      have hji : j ≠ i := by rintro rfl; rw [cross2_self] at hpos; linarith
      have hjni : j ≠ cycNext hr0 i := by rintro rfl; linarith
      have hbet := rayLT_of_cross2_pos_cases (hpw_ne i) (hpw_ne j) (hpw_ne (cycNext hr0 i)) hpos hle
      have hadj := hpw_adj i j hji hjni
      rcases rayLT_trichotomy (hpw_ne i) (hpw_ne (cycNext hr0 i)) with h | h | h
      · exact hadj.1 h (hbet.1 h)
      · exact hno_sameRay (π i) (π (cycNext hr0 i))
          (fun heq => cycNext_ne_self (by omega) i (π.injective heq).symm) h
      · exact hadj.2 h (hbet.2 h)
    -- Summing cross2 (pw i) (pw j) over all j gives 0, so every term is 0!
    have hsum0 : ∑ j : Fin r, cross2 (pw i) (pw j) = 0 := by
      have hexp : ∑ j : Fin r, cross2 (pw i) (pw j) =
          (pw i).1 * (∑ j : Fin r, (pw j).2) - (pw i).2 * (∑ j : Fin r, (pw j).1) := by
        simp only [cross2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hs1 : ∑ j : Fin r, (pw j).1 = 0 := by
        rw [Equiv.sum_comp π (fun m => (w m).1)]; exact hw_sum1
      have hs2 : ∑ j : Fin r, (pw j).2 = 0 := by
        rw [Equiv.sum_comp π (fun m => (w m).2)]; exact hw_sum2
      rw [hexp, hs1, hs2]; ring
    have hall0 : ∀ j : Fin r, cross2 (pw i) (pw j) = 0 := by
      intro j
      have hge : 0 ≤ cross2 (pw i) (pw j) := by
        have hrest : ∑ k ∈ Finset.univ.erase j, cross2 (pw i) (pw k) ≤ 0 :=
          Finset.sum_nonpos fun k _ => hall_le k
        have hadd := Finset.add_sum_erase Finset.univ (fun k => cross2 (pw i) (pw k)) (Finset.mem_univ j)
        linarith
      exact le_antisymm (hall_le j) hge
    -- By pigeonhole among 3 distinct elements (r ≥ 4), two share upper2 status -> sameRay2!
    let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    let i2 : Fin r := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
    have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
    have hex_pair : ∃ a b : Fin r, a ≠ b ∧ (upper2 (pw a) ↔ upper2 (pw b)) := by
      by_cases hu0 : upper2 (pw i0) <;> by_cases hu1 : upper2 (pw i1) <;> by_cases hu2 : upper2 (pw i2)
      · exact ⟨i0, i1, h01, by simp [hu0, hu1]⟩
      · exact ⟨i0, i1, h01, by simp [hu0, hu1]⟩
      · exact ⟨i0, i2, h02, by simp [hu0, hu2]⟩
      · exact ⟨i1, i2, h12, by simp [hu1, hu2]⟩
      · exact ⟨i1, i2, h12, by simp [hu1, hu2]⟩
      · exact ⟨i0, i2, h02, by simp [hu0, hu2]⟩
      · exact ⟨i0, i1, h01, by simp [hu0, hu1]⟩
      · exact ⟨i0, i1, h01, by simp [hu0, hu1]⟩
    obtain ⟨a, b, hab, hiff⟩ := hex_pair
    -- Both pw a and pw b are collinear with pw i ≠ 0, so cross2 (pw a) (pw b) = 0!
    have hcab : cross2 (pw a) (pw b) = 0 := by
      have ha0 := hall0 a
      have hb0 := hall0 b
      simp only [cross2] at ha0 hb0 ⊢
      by_cases hi1 : (pw i).1 ≠ 0
      · have hmul : (pw i).1 * ((pw a).1 * (pw b).2 - (pw a).2 * (pw b).1) =
            (pw a).1 * ((pw i).1 * (pw b).2 - (pw i).2 * (pw b).1) -
            (pw b).1 * ((pw i).1 * (pw a).2 - (pw i).2 * (pw a).1) := by ring
        rw [ha0, hb0] at hmul
        have : (pw i).1 * ((pw a).1 * (pw b).2 - (pw a).2 * (pw b).1) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hi1
      · push Not at hi1
        have hi2 : (pw i).2 ≠ 0 := fun h2 => hpw_ne i (Prod.ext hi1 h2)
        rw [hi1] at ha0 hb0
        have ha1 : (pw a).1 = 0 := (mul_eq_zero.mp (by linarith : (pw i).2 * (pw a).1 = 0)).resolve_left hi2
        have hb1 : (pw b).1 = 0 := (mul_eq_zero.mp (by linarith : (pw i).2 * (pw b).1 = 0)).resolve_left hi2
        rw [ha1, hb1]; ring
    exact hno_sameRay (π a) (π b) (fun h => hab (π.injective h)) ⟨hpw_ne a, hpw_ne b, hiff, hcab⟩
  -- Step 2: Prove H_conv for every edge e and vertex k ∉ {e, cycNext e}!
  refine ⟨π, fun e k hke hkne => ?_⟩
  have hsub_eq : sub2 (y (π (cycNext hr0 e))) (y (π e)) = sub2 (pw (cycNext hr0 e)) (pw e) ∧
      sub2 (y (π k)) (y (π e)) = sub2 (pw k) (pw e) := by
    constructor <;> apply Prod.ext <;> simp [pw, w, sub2]
  rw [hsub_eq.1, hsub_eq.2]
  by_contra hLle
  push Not at hLle
  set u₀ := pw e
  set u₁ := pw (cycNext hr0 e)
  set uk := pw k
  have hc01 : 0 < cross2 u₀ u₁ := hcross_adj e
  -- Notice cross2 (u₁ - u₀) (uk - u₀) = cross2 u₀ u₁ + cross2 u₁ uk + cross2 uk u₀
  -- Let D = cross2 uk (u₁ - u₀) = cross2 u₀ u₁ - cross2 (u₁ - u₀) (uk - u₀) ≥ cross2 u₀ u₁ > 0
  let D : ℝ := cross2 uk u₁ + cross2 u₀ uk
  have hD_eq : D = cross2 u₀ u₁ - cross2 (sub2 u₁ u₀) (sub2 uk u₀) := by
    simp only [D, cross2, sub2]; ring
  have hD_pos : 0 < D := by linarith
  let t : ℝ := cross2 u₀ u₁ / D
  have ht_pos : 0 < t := div_pos hc01 hD_pos
  have ht_le : t ≤ 1 := (div_le_one hD_pos).mpr (by linarith)
  let s : ℝ := cross2 u₀ uk / D
  have h1s : 1 - s = cross2 uk u₁ / D := by
    rw [eq_div_iff (ne_of_gt hD_pos)]
    have hsd : s * D = cross2 u₀ uk := div_mul_cancel₀ _ (ne_of_gt hD_pos)
    dsimp only [D] at hsd ⊢
    linarith
  have hcomb1 : t * uk.1 = (1 - s) * u₀.1 + s * u₁.1 := by
    have hcr := (cramer2 u₀ uk u₁).1
    dsimp only [t, s]; rw [h1s]; field_simp [ne_of_gt hD_pos]; linarith
  have hcomb2 : t * uk.2 = (1 - s) * u₀.2 + s * u₁.2 := by
    have hcr := (cramer2 u₀ uk u₁).2
    dsimp only [t, s]; rw [h1s]; field_simp [ne_of_gt hD_pos]; linarith
  -- Case split on s < 0, 0 ≤ s ≤ 1, or 1 < s
  by_cases hs0 : s < 0
  · -- s' = 1 - s > 1: express u₀ as convex combination of uk, u₁, and 0 (= centroid)!
    let s' : ℝ := 1 - s
    have hs'1 : 1 < s' := by linarith
    have hs'0 : 0 < s' := by linarith
    let wt : Fin r → ℝ := fun m =>
      (if m = π k then t / s' else 0) +
      (if m = π (cycNext hr0 e) then (s' - 1) / s' else 0) +
      ((1 - t) / s') / r
    have hwt_nn : ∀ m, 0 ≤ wt m := by
      intro m; dsimp only [wt]
      have h1 : 0 ≤ (if m = π k then t / s' else 0) := by split_ifs <;> positivity
      have h2 : 0 ≤ (if m = π (cycNext hr0 e) then (s' - 1) / s' else 0) := by
        split_ifs
        · exact div_nonneg (by linarith) (le_of_lt hs'0)
        · rfl
      have h3 : 0 ≤ ((1 - t) / s') / r := div_nonneg (div_nonneg (by linarith) (le_of_lt hs'0)) (le_of_lt hrpos)
      linarith
    have hwt_sum : ∑ m, wt m = 1 := by
      simp only [wt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hs'0, ne_of_gt hrpos]; ring
    have hwt_e : wt (π e) < 1 := by
      have h1 : π e ≠ π k := fun h => hke (π.injective h).symm
      have h2 : π e ≠ π (cycNext hr0 e) := fun h => cycNext_ne_self (by omega) e (π.injective h).symm
      simp only [wt, if_neg h1, if_neg h2, zero_add]
      have hle1 : (1 - t) / s' < 1 := (div_lt_one hs'0).mpr (by linarith)
      have hr1 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
      rw [div_lt_one hrpos]; linarith
    have heq1 : ∑ m, wt m * (y m).1 = (y (π e)).1 := by
      have hsum : ∑ m, wt m * (y m).1 =
          (t / s') * (y (π k)).1 + ((s' - 1) / s') * (y (π (cycNext hr0 e))).1 +
          ((1 - t) / s') * o.1 := by
        have hexp : ∀ m, wt m * (y m).1 =
            (if m = π k then (t / s') * (y (π k)).1 else 0) +
            (if m = π (cycNext hr0 e) then ((s' - 1) / s') * (y (π (cycNext hr0 e))).1 else 0) +
            (((1 - t) / s') / r) * (y m).1 := by
          intro m
          by_cases ha : m = π k
          · subst ha
            have hne' : π k ≠ π (cycNext hr0 e) := fun h => hkne (π.injective h)
            simp [wt, hne']; ring
          · by_cases hb : m = π (cycNext hr0 e)
            · subst hb; simp [wt, ha]; ring
            · simp [wt, ha, hb]
        simp_rw [hexp]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          ← Finset.mul_sum]
        dsimp only [o]; field_simp [ne_of_gt hrpos]
      rw [hsum]
      have hrel : s' * ((y (π e)).1 - o.1) =
          t * ((y (π k)).1 - o.1) + (s' - 1) * ((y (π (cycNext hr0 e))).1 - o.1) := by
        dsimp only [s', u₀, u₁, uk, pw, w, sub2] at hcomb1 ⊢; linarith
      field_simp [ne_of_gt hs'0]; linarith
    have heq2 : ∑ m, wt m * (y m).2 = (y (π e)).2 := by
      have hsum : ∑ m, wt m * (y m).2 =
          (t / s') * (y (π k)).2 + ((s' - 1) / s') * (y (π (cycNext hr0 e))).2 +
          ((1 - t) / s') * o.2 := by
        have hexp : ∀ m, wt m * (y m).2 =
            (if m = π k then (t / s') * (y (π k)).2 else 0) +
            (if m = π (cycNext hr0 e) then ((s' - 1) / s') * (y (π (cycNext hr0 e))).2 else 0) +
            (((1 - t) / s') / r) * (y m).2 := by
          intro m
          by_cases ha : m = π k
          · subst ha
            have hne' : π k ≠ π (cycNext hr0 e) := fun h => hkne (π.injective h)
            simp [wt, hne']; ring
          · by_cases hb : m = π (cycNext hr0 e)
            · subst hb; simp [wt, ha]; ring
            · simp [wt, ha, hb]
        simp_rw [hexp]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          ← Finset.mul_sum]
        dsimp only [o]; field_simp [ne_of_gt hrpos]
      rw [hsum]
      have hrel : s' * ((y (π e)).2 - o.2) =
          t * ((y (π k)).2 - o.2) + (s' - 1) * ((y (π (cycNext hr0 e))).2 - o.2) := by
        dsimp only [s', u₀, u₁, uk, pw, w, sub2] at hcomb2 ⊢; linarith
      field_simp [ne_of_gt hs'0]; linarith
    exact strictConvexPos_absurd_lt_one hconv (π e) wt hwt_nn hwt_sum hwt_e heq1 heq2
  · by_cases hs1 : 1 < s
    · -- s > 1: express u₁ as convex combination of uk, u₀, and 0 (= centroid)!
      have hspos : 0 < s := by linarith
      let wt : Fin r → ℝ := fun m =>
        (if m = π k then t / s else 0) +
        (if m = π e then (s - 1) / s else 0) +
        ((1 - t) / s) / r
      have hwt_nn : ∀ m, 0 ≤ wt m := by
        intro m; dsimp only [wt]
        have h1 : 0 ≤ (if m = π k then t / s else 0) := by split_ifs <;> positivity
        have h2 : 0 ≤ (if m = π e then (s - 1) / s else 0) := by
          split_ifs
          · exact div_nonneg (by linarith) (le_of_lt hspos)
          · rfl
        have h3 : 0 ≤ ((1 - t) / s) / r := div_nonneg (div_nonneg (by linarith) (le_of_lt hspos)) (le_of_lt hrpos)
        linarith
      have hwt_sum : ∑ m, wt m = 1 := by
        simp only [wt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hspos, ne_of_gt hrpos]; ring
      have hwt_e1 : wt (π (cycNext hr0 e)) < 1 := by
        have h1 : π (cycNext hr0 e) ≠ π k := fun h => hkne (π.injective h).symm
        have h2 : π (cycNext hr0 e) ≠ π e := fun h => cycNext_ne_self (by omega) e (π.injective h)
        simp only [wt, if_neg h1, if_neg h2, zero_add]
        have hle1 : (1 - t) / s < 1 := (div_lt_one hspos).mpr (by linarith)
        have hr1 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
        rw [div_lt_one hrpos]; linarith
      have heq1 : ∑ m, wt m * (y m).1 = (y (π (cycNext hr0 e))).1 := by
        have hsum : ∑ m, wt m * (y m).1 =
            (t / s) * (y (π k)).1 + ((s - 1) / s) * (y (π e)).1 + ((1 - t) / s) * o.1 := by
          have hexp : ∀ m, wt m * (y m).1 =
              (if m = π k then (t / s) * (y (π k)).1 else 0) +
              (if m = π e then ((s - 1) / s) * (y (π e)).1 else 0) +
              (((1 - t) / s) / r) * (y m).1 := by
            intro m
            by_cases ha : m = π k
            · subst ha
              have hne' : π k ≠ π e := fun h => hke (π.injective h)
              simp [wt, hne']; ring
            · by_cases hb : m = π e
              · subst hb; simp [wt, ha]; ring
              · simp [wt, ha, hb]
          simp_rw [hexp]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ← Finset.mul_sum]
          dsimp only [o]; field_simp [ne_of_gt hrpos]
        rw [hsum]
        have hrel : s * ((y (π (cycNext hr0 e))).1 - o.1) =
            t * ((y (π k)).1 - o.1) + (s - 1) * ((y (π e)).1 - o.1) := by
          dsimp only [u₀, u₁, uk, pw, w, sub2] at hcomb1 ⊢; linarith
        field_simp [ne_of_gt hspos]; linarith
      have heq2 : ∑ m, wt m * (y m).2 = (y (π (cycNext hr0 e))).2 := by
        have hsum : ∑ m, wt m * (y m).2 =
            (t / s) * (y (π k)).2 + ((s - 1) / s) * (y (π e)).2 + ((1 - t) / s) * o.2 := by
          have hexp : ∀ m, wt m * (y m).2 =
              (if m = π k then (t / s) * (y (π k)).2 else 0) +
              (if m = π e then ((s - 1) / s) * (y (π e)).2 else 0) +
              (((1 - t) / s) / r) * (y m).2 := by
            intro m
            by_cases ha : m = π k
            · subst ha
              have hne' : π k ≠ π e := fun h => hke (π.injective h)
              simp [wt, hne']; ring
            · by_cases hb : m = π e
              · subst hb; simp [wt, ha]; ring
              · simp [wt, ha, hb]
          simp_rw [hexp]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ← Finset.mul_sum]
          dsimp only [o]; field_simp [ne_of_gt hrpos]
        rw [hsum]
        have hrel : s * ((y (π (cycNext hr0 e))).2 - o.2) =
            t * ((y (π k)).2 - o.2) + (s - 1) * ((y (π e)).2 - o.2) := by
          dsimp only [u₀, u₁, uk, pw, w, sub2] at hcomb2 ⊢; linarith
        field_simp [ne_of_gt hspos]; linarith
      exact strictConvexPos_absurd_lt_one hconv (π (cycNext hr0 e)) wt hwt_nn hwt_sum hwt_e1 heq1 heq2
    · -- 0 ≤ s ≤ 1: uk lies in the angular sector between u₀ and u₁!
      push Not at hs0 hs1
      have h0k : 0 ≤ cross2 u₀ uk := by
        have : s * D = cross2 u₀ uk := div_mul_cancel₀ _ (ne_of_gt hD_pos)
        nlinarith
      have hk1 : 0 ≤ cross2 uk u₁ := by
        have : (1 - s) * D = cross2 uk u₁ := by rw [h1s]; exact div_mul_cancel₀ _ (ne_of_gt hD_pos)
        nlinarith
      by_cases h0k0 : cross2 u₀ uk = 0
      · -- s = 0, so t * uk = u₀ => uk = t⁻¹ • u₀ (sameRay2!), contradicting k ≠ e!
        have hs_eq0 : s = 0 := by simp [s, h0k0]
        rw [hs_eq0, sub_zero, one_mul, zero_mul, add_zero] at hcomb1 hcomb2
        have hsr : sameRay2 u₀ uk := (sameRay2_iff_exists_pos (hpw_ne e) (hpw_ne k)).mpr
          ⟨t⁻¹, inv_pos.mpr ht_pos, Prod.ext
            (by simp [smul2]; field_simp [ne_of_gt ht_pos]; linarith)
            (by simp [smul2]; field_simp [ne_of_gt ht_pos]; linarith)⟩
        exact hno_sameRay (π e) (π k) (fun h => hke (π.injective h).symm) hsr
      · by_cases hk10 : cross2 uk u₁ = 0
        · -- s = 1, so t * uk = u₁ => uk = t⁻¹ • u₁ (sameRay2!), contradicting k ≠ cycNext e!
          have hs_eq1 : s = 1 := by
            have : 1 - s = 0 := by rw [h1s, hk10, zero_div]
            linarith
          rw [hs_eq1, sub_self, zero_mul, zero_add, one_mul] at hcomb1 hcomb2
          have hsr : sameRay2 u₁ uk := (sameRay2_iff_exists_pos (hpw_ne (cycNext hr0 e)) (hpw_ne k)).mpr
            ⟨t⁻¹, inv_pos.mpr ht_pos, Prod.ext
              (by simp [smul2]; field_simp [ne_of_gt ht_pos]; linarith)
              (by simp [smul2]; field_simp [ne_of_gt ht_pos]; linarith)⟩
          exact hno_sameRay (π (cycNext hr0 e)) (π k) (fun h => hkne (π.injective h).symm) hsr
        · -- Both cross2 u₀ uk > 0 and cross2 uk u₁ > 0: strictly between u₀ and u₁ in rayLT!
          have h0k_pos : 0 < cross2 u₀ uk := lt_of_le_of_ne h0k (Ne.symm h0k0)
          have hk1_pos : 0 < cross2 uk u₁ := lt_of_le_of_ne hk1 (Ne.symm hk10)
          have hbet := rayLT_between_of_cross2 (hpw_ne e) (hpw_ne k) (hpw_ne (cycNext hr0 e)) h0k_pos hk1_pos
          have hadj := hpw_adj e k hke hkne
          rcases rayLT_trichotomy (hpw_ne e) (hpw_ne (cycNext hr0 e)) with h | h | h
          · exact hadj.1 h (hbet.1 h)
          · exact hno_sameRay (π e) (π (cycNext hr0 e))
              (fun heq => cycNext_ne_self (by omega) e (π.injective heq).symm) h
          · exact hadj.2 h (hbet.2 h)

/-! ### Normal Cones & Fixed-Normal Support-Function Deformation (Lemma 2) -/

/-- For a strictly convex CCW `r`-gon (`r ≥ 4`), if `c` achieves a local maximum at vertex `m`
(`dot2 c (p (m-1)) ≤ dot2 c (p m)` and `dot2 c (p (m+1)) ≤ dot2 c (p m)`), then `c` lies in
the outward normal cone `ℝ≥0 u_{m-1} + ℝ≥0 u_m`, and hence `m` is a global maximum of `dot2 c`. -/
private lemma normal_cone_of_local_max {r : ℕ} (hr : 4 ≤ r)
    (p : Fin r → ℝ × ℝ)
    (hconv : ∀ (e k : Fin r), k ≠ e → k ≠ cycNext (by omega) e →
      0 < cross2 (sub2 (p (cycNext (by omega) e)) (p e)) (sub2 (p k) (p e)))
    (m : Fin r) (c : ℝ × ℝ)
    (hprev : dot2 c (p (cycPrev (by omega) m)) ≤ dot2 c (p m))
    (hnext : dot2 c (p (cycNext (by omega) m)) ≤ dot2 c (p m)) :
    let hr0 : 0 < r := by omega
    let u : Fin r → ℝ × ℝ := fun e => rotCW (sub2 (p (cycNext hr0 e)) (p e))
    (∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ c = add2 (smul2 α (u (cycPrev hr0 m))) (smul2 β (u m))) ∧
    (∀ k : Fin r, dot2 c (p k) ≤ dot2 c (p m)) := by
  have hr0 : 0 < r := by omega
  let v : Fin r → ℝ × ℝ := fun e => sub2 (p (cycNext hr0 e)) (p e)
  let u : Fin r → ℝ × ℝ := fun e => rotCW (v e)
  have hdot_le : ∀ e k : Fin r, dot2 (u e) (p k) ≤ dot2 (u e) (p e) := by
    intro e k
    by_cases h1 : k = e
    · subst h1; rfl
    · by_cases h2 : k = cycNext hr0 e
      · subst h2
        have : dot2 (u e) (p (cycNext hr0 e)) - dot2 (u e) (p e) = dot2 (u e) (v e) := by
          simp [dot2, v, sub2]; ring
        rw [dot2_rotCW_self] at this; linarith
      · have hc := hconv e k h1 h2
        have hsub : dot2 (u e) (p k) - dot2 (u e) (p e) = -cross2 (v e) (sub2 (p k) (p e)) := by
          simp [u, v, dot2, rotCW, cross2, sub2]; ring
        linarith
  have hdot_next : ∀ e : Fin r, dot2 (u e) (p (cycNext hr0 e)) = dot2 (u e) (p e) := by
    intro e
    have : dot2 (u e) (p (cycNext hr0 e)) - dot2 (u e) (p e) = dot2 (u e) (v e) := by
      simp [dot2, v, sub2]; ring
    rw [dot2_rotCW_self] at this; linarith
  let u₁ := u (cycPrev hr0 m)
  let u₂ := u m
  have hdet : 0 < cross2 u₁ u₂ := by
    have hne1 : cycNext hr0 m ≠ cycPrev hr0 m := (cycPrev_ne_cycNext (by omega) m).symm
    have hne2 : cycNext hr0 m ≠ cycNext hr0 (cycPrev hr0 m) := by
      rw [cycNext_cycPrev]; exact cycNext_ne_self (by omega) m
    have hc := hconv (cycPrev hr0 m) (cycNext hr0 m) hne1 hne2
    have hsub : sub2 (p (cycNext hr0 m)) (p (cycPrev hr0 m)) =
        add2 (v (cycPrev hr0 m)) (v m) := by
      apply Prod.ext <;> simp [v, sub2, add2, cycNext_cycPrev]
    rw [hsub] at hc
    have hcr : cross2 u₁ u₂ = cross2 (v (cycPrev hr0 m)) (add2 (v (cycPrev hr0 m)) (v m)) := by
      simp [u₁, u₂, u, rotCW, cross2, add2]; ring
    linarith
  let α : ℝ := cross2 c u₂ / cross2 u₁ u₂
  let β : ℝ := cross2 u₁ c / cross2 u₁ u₂
  have hc_eq : c = add2 (smul2 α u₁) (smul2 β u₂) := by
    have hcr := cramer2 u₁ c u₂
    apply Prod.ext
    · simp only [add2, smul2, α, β]; field_simp [ne_of_gt hdet]; linarith [hcr.1]
    · simp only [add2, smul2, α, β]; field_simp [ne_of_gt hdet]; linarith [hcr.2]
  have hα : 0 ≤ α := by
    have hd : dot2 c (v m) = -α * cross2 u₁ u₂ := by
      rw [hc_eq]
      have h1 : dot2 u₁ (v m) = -cross2 u₁ u₂ := by
        simp [u₁, u₂, u, rotCW, dot2, cross2]; ring
      have h2 : dot2 u₂ (v m) = 0 := dot2_rotCW_self (v m)
      have hlin : dot2 (add2 (smul2 α u₁) (smul2 β u₂)) (v m) =
          α * dot2 u₁ (v m) + β * dot2 u₂ (v m) := by
        simp [dot2, add2, smul2]; ring
      rw [hlin, h1, h2]; ring
    have hle : dot2 c (v m) ≤ 0 := by
      have : dot2 c (v m) = dot2 c (p (cycNext hr0 m)) - dot2 c (p m) := by
        simp [v, dot2, sub2]; ring
      linarith
    nlinarith
  have hβ : 0 ≤ β := by
    have hd : dot2 c (v (cycPrev hr0 m)) = β * cross2 u₁ u₂ := by
      rw [hc_eq]
      have h1 : dot2 u₁ (v (cycPrev hr0 m)) = 0 := dot2_rotCW_self (v (cycPrev hr0 m))
      have h2 : dot2 u₂ (v (cycPrev hr0 m)) = cross2 u₁ u₂ := by
        simp [u₁, u₂, u, rotCW, dot2, cross2]; ring
      have hlin : dot2 (add2 (smul2 α u₁) (smul2 β u₂)) (v (cycPrev hr0 m)) =
          α * dot2 u₁ (v (cycPrev hr0 m)) + β * dot2 u₂ (v (cycPrev hr0 m)) := by
        simp [dot2, add2, smul2]; ring
      rw [hlin, h1, h2]; ring
    have hge : 0 ≤ dot2 c (v (cycPrev hr0 m)) := by
      have : dot2 c (v (cycPrev hr0 m)) = dot2 c (p m) - dot2 c (p (cycPrev hr0 m)) := by
        simp [v, dot2, sub2, cycNext_cycPrev]; ring
      linarith
    nlinarith
  refine ⟨⟨α, β, hα, hβ, hc_eq⟩, fun k => ?_⟩
  rw [hc_eq]
  have hlin : ∀ z : ℝ × ℝ, dot2 (add2 (smul2 α u₁) (smul2 β u₂)) z =
      α * dot2 u₁ z + β * dot2 u₂ z := fun z => by simp [dot2, add2, smul2]; ring
  rw [hlin (p k), hlin (p m)]
  have h1 : dot2 u₁ (p k) ≤ dot2 u₁ (p m) := by
    have heq := hdot_next (cycPrev hr0 m)
    rw [cycNext_cycPrev] at heq
    linarith [hdot_le (cycPrev hr0 m) k]
  have h2 : dot2 u₂ (p k) ≤ dot2 u₂ (p m) := hdot_le m k
  nlinarith

/-- Linear vertex map `yOfH` determined by support distances `h : Fin r → ℝ` along fixed outward
normals `u e = rotCW (p (e+1) - p e)`. -/
private def yOfH {r : ℕ} (hr0 : 0 < r) (p : Fin r → ℝ × ℝ) (h : Fin r → ℝ) (m : Fin r) : ℝ × ℝ :=
  let u : Fin r → ℝ × ℝ := fun e => rotCW (sub2 (p (cycNext hr0 e)) (p e))
  let u₁ := u (cycPrev hr0 m)
  let u₂ := u m
  let det := cross2 u₁ u₂
  ((h (cycPrev hr0 m) * u₂.2 - u₁.2 * h m) / det,
   (u₁.1 * h m - h (cycPrev hr0 m) * u₂.1) / det)

private lemma yOfH_dot_prev {r : ℕ} (hr0 : 0 < r) (p : Fin r → ℝ × ℝ) (h : Fin r → ℝ) (m : Fin r)
    (hd : cross2 (rotCW (sub2 (p (cycNext hr0 (cycPrev hr0 m))) (p (cycPrev hr0 m))))
                 (rotCW (sub2 (p (cycNext hr0 m)) (p m))) ≠ 0) :
    dot2 (rotCW (sub2 (p (cycNext hr0 (cycPrev hr0 m))) (p (cycPrev hr0 m)))) (yOfH hr0 p h m) =
      h (cycPrev hr0 m) := by
  dsimp only [yOfH, dot2]
  set u₁ := rotCW (sub2 (p (cycNext hr0 (cycPrev hr0 m))) (p (cycPrev hr0 m)))
  set u₂ := rotCW (sub2 (p (cycNext hr0 m)) (p m))
  have hd' : cross2 u₁ u₂ ≠ 0 := hd
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hd']
  dsimp only [cross2]
  ring

private lemma yOfH_dot_curr {r : ℕ} (hr0 : 0 < r) (p : Fin r → ℝ × ℝ) (h : Fin r → ℝ) (m : Fin r)
    (hd : cross2 (rotCW (sub2 (p (cycNext hr0 (cycPrev hr0 m))) (p (cycPrev hr0 m))))
                 (rotCW (sub2 (p (cycNext hr0 m)) (p m))) ≠ 0) :
    dot2 (rotCW (sub2 (p (cycNext hr0 m)) (p m))) (yOfH hr0 p h m) = h m := by
  dsimp only [yOfH, dot2]
  set u₁ := rotCW (sub2 (p (cycNext hr0 (cycPrev hr0 m))) (p (cycPrev hr0 m)))
  set u₂ := rotCW (sub2 (p (cycNext hr0 m)) (p m))
  have hd' : cross2 u₁ u₂ ≠ 0 := hd
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hd']
  dsimp only [cross2]
  ring

/-- Signed edge length `lenOfH` of edge `e` under support distances `h`. -/
private def lenOfH {r : ℕ} (hr0 : 0 < r) (p : Fin r → ℝ × ℝ) (h : Fin r → ℝ) (e : Fin r) : ℝ :=
  let v := sub2 (p (cycNext hr0 e)) (p e)
  dot2 v (sub2 (yOfH hr0 p h (cycNext hr0 e)) (yOfH hr0 p h e)) / dot2 v v

/-- Lemma 2 (Support-function feasibility & normal-cone preservation):
if all signed edge lengths `lenOfH h e ≥ 0`, then every vertex `yOfH h m` satisfies every
half-space `dot2 (u e') (yOfH h m) ≤ h e'`, and every `c` maximized at `p m` over `p` is
maximized at `yOfH h m` over `yOfH h`. -/
private lemma lemma2_support_feas {r : ℕ} (hr : 4 ≤ r)
    (p : Fin r → ℝ × ℝ)
    (hconv : ∀ (e k : Fin r), k ≠ e → k ≠ cycNext (by omega) e →
      0 < cross2 (sub2 (p (cycNext (by omega) e)) (p e)) (sub2 (p k) (p e)))
    (h : Fin r → ℝ)
    (hlen : ∀ e : Fin r, 0 ≤ lenOfH (by omega) p h e) :
    let hr0 : 0 < r := by omega
    let u : Fin r → ℝ × ℝ := fun e => rotCW (sub2 (p (cycNext hr0 e)) (p e))
    (∀ e' m : Fin r, dot2 (u e') (yOfH hr0 p h m) ≤ h e') ∧
    (∀ (m : Fin r) (c : ℝ × ℝ), (∀ k, dot2 c (p k) ≤ dot2 c (p m)) →
      ∀ m' : Fin r, dot2 c (yOfH hr0 p h m') ≤ dot2 c (yOfH hr0 p h m)) := by
  have hr0 : 0 < r := by omega
  let v : Fin r → ℝ × ℝ := fun e => sub2 (p (cycNext hr0 e)) (p e)
  let u : Fin r → ℝ × ℝ := fun e => rotCW (v e)
  have hdet_pos : ∀ m : Fin r, 0 < cross2 (u (cycPrev hr0 m)) (u m) := by
    intro m
    have hne1 : cycNext hr0 m ≠ cycPrev hr0 m := (cycPrev_ne_cycNext (by omega) m).symm
    have hne2 : cycNext hr0 m ≠ cycNext hr0 (cycPrev hr0 m) := by
      rw [cycNext_cycPrev]; exact cycNext_ne_self (by omega) m
    have hc := hconv (cycPrev hr0 m) (cycNext hr0 m) hne1 hne2
    have hsub : sub2 (p (cycNext hr0 m)) (p (cycPrev hr0 m)) =
        add2 (v (cycPrev hr0 m)) (v m) := by
      apply Prod.ext <;> simp [v, sub2, add2, cycNext_cycPrev]
    rw [hsub] at hc
    have hcr : cross2 (u (cycPrev hr0 m)) (u m) =
        cross2 (v (cycPrev hr0 m)) (add2 (v (cycPrev hr0 m)) (v m)) := by
      simp [u, rotCW, cross2, add2]; ring
    linarith
  have hv_sq_pos : ∀ e : Fin r, 0 < dot2 (v e) (v e) := by
    intro e
    have hne : v e ≠ (0, 0) := by
      intro hv0
      have hd := hdet_pos e
      have hu0 : u e = (0, 0) := by simp [u, hv0, rotCW]
      rw [hu0] at hd; simp [cross2] at hd
    have h12 : (v e).1 ≠ 0 ∨ (v e).2 ≠ 0 := by
      by_contra hboth; push Not at hboth; exact hne (Prod.ext hboth.1 hboth.2)
    simp only [dot2]
    rcases h12 with h1 | h2
    · have : 0 < (v e).1 * (v e).1 := mul_self_pos.mpr h1
      have : 0 ≤ (v e).2 * (v e).2 := mul_self_nonneg _
      linarith
    · have : 0 ≤ (v e).1 * (v e).1 := mul_self_nonneg _
      have : 0 < (v e).2 * (v e).2 := mul_self_pos.mpr h2
      linarith
  have hy_eq_prev : ∀ m : Fin r, dot2 (u (cycPrev hr0 m)) (yOfH hr0 p h m) = h (cycPrev hr0 m) :=
    fun m => yOfH_dot_prev hr0 p h m (ne_of_gt (hdet_pos m))
  have hy_eq_curr : ∀ m : Fin r, dot2 (u m) (yOfH hr0 p h m) = h m :=
    fun m => yOfH_dot_curr hr0 p h m (ne_of_gt (hdet_pos m))
  have hedge_vec : ∀ e : Fin r,
      sub2 (yOfH hr0 p h (cycNext hr0 e)) (yOfH hr0 p h e) = smul2 (lenOfH hr0 p h e) (v e) := by
    intro e
    set d := sub2 (yOfH hr0 p h (cycNext hr0 e)) (yOfH hr0 p h e)
    have horth : dot2 (u e) d = 0 := by
      have h1 := hy_eq_prev (cycNext hr0 e)
      rw [cycPrev_cycNext] at h1
      have h2 := hy_eq_curr e
      have hsub : dot2 (u e) d = dot2 (u e) (yOfH hr0 p h (cycNext hr0 e)) - dot2 (u e) (yOfH hr0 p h e) := by
        simp [d, dot2, sub2]; ring
      linarith
    have hsq := ne_of_gt (hv_sq_pos e)
    simp only [u, rotCW, dot2] at horth
    apply Prod.ext
    · simp only [smul2, lenOfH, dot2] at hsq ⊢
      change d.1 = ((v e).1 * d.1 + (v e).2 * d.2) / ((v e).1 * (v e).1 + (v e).2 * (v e).2) * (v e).1
      rw [div_mul_eq_mul_div, eq_div_iff hsq]
      have hid : d.1 * ((v e).1 * (v e).1 + (v e).2 * (v e).2) -
          ((v e).1 * d.1 + (v e).2 * d.2) * (v e).1 =
          (v e).2 * ((v e).2 * d.1 + -(v e).1 * d.2) := by ring
      rw [horth, mul_zero] at hid; linarith
    · simp only [smul2, lenOfH, dot2] at hsq ⊢
      change d.2 = ((v e).1 * d.1 + (v e).2 * d.2) / ((v e).1 * (v e).1 + (v e).2 * (v e).2) * (v e).2
      rw [div_mul_eq_mul_div, eq_div_iff hsq]
      have hid : d.2 * ((v e).1 * (v e).1 + (v e).2 * (v e).2) -
          ((v e).1 * d.1 + (v e).2 * d.2) * (v e).2 =
          -(v e).1 * ((v e).2 * d.1 + -(v e).1 * d.2) := by ring
      rw [horth, mul_zero] at hid; linarith
  -- Step 1: Prove ∀ e' m, dot2 (u e') (yOfH hr0 p h m) ≤ h e'
  have hfeas : ∀ e' m : Fin r, dot2 (u e') (yOfH hr0 p h m) ≤ h e' := by
    intro e' m
    let s : ℕ → Fin r := fun k => cycStep hr0 (cycNext hr0 e') k
    let f : Fin r → ℝ := fun k => dot2 (u e') (p k)
    let g : Fin r → ℝ := fun k => dot2 (u e') (yOfH hr0 p h k)
    have hg_step : ∀ j : Fin r, g (cycNext hr0 j) - g j = lenOfH hr0 p h j * (f (cycNext hr0 j) - f j) := by
      intro j
      have h1 : g (cycNext hr0 j) - g j = dot2 (u e') (sub2 (yOfH hr0 p h (cycNext hr0 j)) (yOfH hr0 p h j)) := by
        simp [g, dot2, sub2]; ring
      rw [h1, hedge_vec j]
      simp only [f, v, dot2, smul2, sub2]; ring
    have hf_lt : ∀ k : Fin r, k ≠ e' → k ≠ cycNext hr0 e' → f k < f e' := by
      intro k hk1 hk2
      have hc := hconv e' k hk1 hk2
      have : f k - f e' = -cross2 (v e') (sub2 (p k) (p e')) := by
        simp [f, u, v, dot2, rotCW, cross2, sub2]; ring
      linarith
    -- Write m = s d for unique d ∈ {0, ..., r - 1}
    let d : ℕ := (m.val + r - (cycNext hr0 e').val) % r
    have hd_lt : d < r := Nat.mod_lt _ hr0
    have hsd : s d = m := by
      apply Fin.ext
      simp only [s, cycStep, d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hle : (cycNext hr0 e').val < r := (cycNext hr0 e').isLt
      have : (cycNext hr0 e').val + (m.val + r - (cycNext hr0 e').val) = m.val + r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]
    rw [← hsd]
    -- Either forward path 0..d is nonincreasing in f, or backward path d..(r-1) is nondecreasing in f!
    have hpath : (∀ j : ℕ, j < d → f (s (j + 1)) ≤ f (s j)) ∨
        (∀ j : ℕ, d ≤ j → j < r - 1 → f (s j) ≤ f (s (j + 1))) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨j₁, hj₁_lt, hj₁_inc⟩, ⟨j₂, hj₂_ge, hj₂_lt, hj₂_dec⟩⟩ := hboth
      have hIcc_ne : (Finset.Icc (j₁ + 1) j₂).Nonempty :=
        Finset.nonempty_Icc.mpr (by omega)
      obtain ⟨kstar, hkstar_mem, hkstar_max⟩ :=
        Finset.exists_max_image (Finset.Icc (j₁ + 1) j₂) (fun k => f (s k)) hIcc_ne
      rw [Finset.mem_Icc] at hkstar_mem
      have hk_ge1 : 1 ≤ kstar := by omega
      have hk_le : kstar ≤ r - 2 := by omega
      have hne_next : s kstar ≠ cycNext hr0 e' := by
        intro heq
        have := (cycStep_eq_self_iff hr0 (cycNext hr0 e') (by omega : kstar < r)).mp heq
        omega
      have hne_e : s kstar ≠ e' := by
        intro heq
        have h1 : cycStep hr0 (cycNext hr0 e') kstar = cycStep hr0 (cycNext hr0 e') (r - 1) := by
          change s kstar = cycStep hr0 (cycNext hr0 e') (r - 1)
          rw [heq, cycStep_pred_last]
        have hv := congrArg Fin.val h1
        simp only [cycStep] at hv
        have hlt1 : kstar < r := by omega
        have hlt2 : r - 1 < r := by omega
        have hne : kstar ≠ r - 1 := by omega
        have hmod : ((cycNext hr0 e').val + kstar) % r = ((cycNext hr0 e').val + (r - 1)) % r := hv
        -- Cancel (cycNext hr0 e').val mod r
        have hdif : ∀ a b : ℕ, a < r → b < r → ((cycNext hr0 e').val + a) % r = ((cycNext hr0 e').val + b) % r → a = b := by
          intro a b ha hb he
          set c := (cycNext hr0 e').val
          have hc : c < r := (cycNext hr0 e').isLt
          by_cases hca : c + a < r <;> by_cases hcb : c + b < r
          · rw [Nat.mod_eq_of_lt hca, Nat.mod_eq_of_lt hcb] at he; omega
          · rw [Nat.mod_eq_of_lt hca, show c + b = (c + b - r) + r by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at he; omega
          · rw [show c + a = (c + a - r) + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt hcb] at he; omega
          · rw [show c + a = (c + a - r) + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              show c + b = (c + b - r) + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at he; omega
        exact hne (hdif kstar (r - 1) hlt1 hlt2 hmod)
      have hprev_eq : cycPrev hr0 (s kstar) = s (kstar - 1) := by
        have h1 := cycStep_succ hr0 (cycNext hr0 e') (kstar - 1)
        rw [show kstar - 1 + 1 = kstar by omega] at h1
        have h2 := congrArg (cycPrev hr0) h1
        rw [cycPrev_cycNext] at h2
        exact h2
      have hnext_eq : cycNext hr0 (s kstar) = s (kstar + 1) := (cycStep_succ hr0 (cycNext hr0 e') kstar).symm
      have hloc_prev : f (cycPrev hr0 (s kstar)) ≤ f (s kstar) := by
        rw [hprev_eq]
        by_cases heq : kstar = j₁ + 1
        · rw [heq, Nat.add_sub_cancel]; exact le_of_lt hj₁_inc
        · exact hkstar_max (kstar - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hloc_next : f (cycNext hr0 (s kstar)) ≤ f (s kstar) := by
        rw [hnext_eq]
        by_cases heq : kstar = j₂
        · rw [heq]; exact le_of_lt hj₂_dec
        · exact hkstar_max (kstar + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hglob := (normal_cone_of_local_max hr p hconv (s kstar) (u e') hloc_prev hloc_next).2 e'
      linarith [hf_lt (s kstar) hne_e hne_next]
    rcases hpath with hfwd | hbwd
    · have hind : ∀ k : ℕ, k ≤ d → g (s k) ≤ h e' := by
        intro k
        induction k with
        | zero =>
            intro _
            dsimp only [g, s]
            rw [cycStep_zero]
            have := hy_eq_prev (cycNext hr0 e')
            rw [cycPrev_cycNext] at this
            linarith
        | succ k ih =>
            intro hk
            have hk_le : k ≤ d := by omega
            have hstep := hg_step (s k)
            rw [← cycStep_succ] at hstep
            have hfl : f (s (k + 1)) - f (s k) ≤ 0 := by linarith [hfwd k (by omega)]
            have hprod : lenOfH hr0 p h (s k) * (f (s (k + 1)) - f (s k)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (hlen (s k)) hfl
            linarith [ih hk_le]
      exact hind d (le_refl d)
    · have hind : ∀ t : ℕ, t ≤ r - 1 - d → g (s (r - 1 - t)) ≤ h e' := by
        intro t
        induction t with
        | zero =>
            intro _
            dsimp only [g, s]
            rw [Nat.sub_zero, cycStep_pred_last]
            linarith [hy_eq_curr e']
        | succ t ih =>
            intro ht
            have ht_le : t ≤ r - 1 - d := by omega
            have hstep := hg_step (s (r - 1 - (t + 1)))
            have hnext_s : cycNext hr0 (s (r - 1 - (t + 1))) = s (r - 1 - t) := by
              rw [← cycStep_succ]; congr 1; omega
            rw [hnext_s] at hstep
            have hfl : 0 ≤ f (s (r - 1 - t)) - f (s (r - 1 - (t + 1))) := by
              have hle := hbwd (r - 1 - (t + 1)) (by omega) (by omega)
              rw [show r - 1 - (t + 1) + 1 = r - 1 - t by omega] at hle
              linarith
            have hprod : 0 ≤ lenOfH hr0 p h (s (r - 1 - (t + 1))) *
                (f (s (r - 1 - t)) - f (s (r - 1 - (t + 1)))) :=
              mul_nonneg (hlen _) hfl
            linarith [ih ht_le]
      have hres := hind (r - 1 - d) (le_refl _)
      rw [show r - 1 - (r - 1 - d) = d by omega] at hres
      exact hres
  refine ⟨hfeas, fun m c hmax m' => ?_⟩
  obtain ⟨α, β, hα, hβ, hc_eq⟩ :=
    (normal_cone_of_local_max hr p hconv m c (hmax (cycPrev hr0 m)) (hmax (cycNext hr0 m))).1
  rw [hc_eq]
  have hlin : ∀ z : ℝ × ℝ, dot2 (add2 (smul2 α (u (cycPrev hr0 m))) (smul2 β (u m))) z =
      α * dot2 (u (cycPrev hr0 m)) z + β * dot2 (u m) z :=
    fun z => by simp [dot2, add2, smul2]; ring
  rw [hlin (yOfH hr0 p h m'), hlin (yOfH hr0 p h m), hy_eq_prev m, hy_eq_curr m]
  have h1 := hfeas (cycPrev hr0 m) m'
  have h2 := hfeas m m'
  nlinarith

/-! ## Section 3: Theorem 1 — 3-Message Optimality (`k = 3`) and 4-State Tightness -/

/-- Convert a 2D point `(y₁, y₂)` in the triangle `T` to a 3-action probability vector. -/
private def toSimplex3 (y : ℝ × ℝ) : Fin 3 → ℝ :=
  ![y.1, y.2, 1 - y.1 - y.2]

/-- Project a 3-action lottery to `ℝ²`. -/
private def fromSimplex3 (x : Fin 3 → ℝ) : ℝ × ℝ := (x 0, x 1)

private lemma toSimplex3_fromSimplex3 {x : Fin 3 → ℝ} (hx : ∑ a, x a = 1) :
    toSimplex3 (fromSimplex3 x) = x := by
  funext a
  rw [Fin.sum_univ_three] at hx
  fin_cases a <;> simp [toSimplex3, fromSimplex3] <;> linarith

private lemma dot_uS_simplex3 {n : ℕ} (G : CheapTalkGame n 3) (ω : Fin n)
    (x : Fin 3 → ℝ) (hx : ∑ a, x a = 1) :
    ∑ a, G.uS ω a * x a =
      G.uS ω 2 + dot2 (G.uS ω 0 - G.uS ω 2, G.uS ω 1 - G.uS ω 2) (fromSimplex3 x) := by
  rw [Fin.sum_univ_three] at hx ⊢
  simp only [dot2, fromSimplex3]
  have hx2 : x 2 = 1 - x 0 - x 1 := by linarith
  rw [hx2]; ring

/-- Merge duplicate lotteries `x m₁ = x m₂` (`m₁ ≠ m₂`) in an `(r + 1)`-message unnormalized
equilibrium into an `r`-message equilibrium with identical payoff. -/
private lemma merge_duplicate_unnorm {n k r : ℕ} {G : CheapTalkGame n k}
    {q : Fin (r + 1) → Fin n → ℝ} {x : Fin (r + 1) → Fin k → ℝ}
    (h : IsUnnormEq G q x) {m₁ m₂ : Fin (r + 1)} (hne : m₁ ≠ m₂) (heq : x m₁ = x m₂) :
    ∃ (q' : Fin r → Fin n → ℝ) (x' : Fin r → Fin k → ℝ),
      IsUnnormEq G q' x' ∧ unnormPayoff G q' x' = unnormPayoff G q x := by
  -- Express m₂ = m₁.succAbove u₂
  obtain ⟨u₂, hu₂⟩ := Fin.exists_succAbove_eq hne.symm
  let q' : Fin r → Fin n → ℝ := fun u ω =>
    q (m₁.succAbove u) ω + if u = u₂ then q m₁ ω else 0
  let x' : Fin r → Fin k → ℝ := fun u => x (m₁.succAbove u)
  have hsum_q : ∀ ω, ∑ u : Fin r, q' u ω = G.μ ω := by
    intro ω
    have h1 := Fin.sum_univ_succAbove (fun m => q m ω) m₁
    rw [h.q_sum ω] at h1
    simp only [q', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  refine ⟨q', x', ⟨?_, hsum_q, fun u a => h.x_nonneg _ a, fun u => h.x_sum _, ?_, ?_⟩, ?_⟩
  · intro u ω; dsimp only [q']; split_ifs
    · linarith [h.q_nonneg (m₁.succAbove u) ω, h.q_nonneg m₁ ω]
    · linarith [h.q_nonneg (m₁.succAbove u) ω]
  · intro ω u u' hpos
    dsimp only [q'] at hpos
    by_cases hu : u = u₂
    · rw [hu, if_pos rfl] at hpos
      have hor : 0 < q (m₁.succAbove u₂) ω ∨ 0 < q m₁ ω := by
        by_contra hboth; push Not at hboth
        linarith [h.q_nonneg (m₁.succAbove u₂) ω, h.q_nonneg m₁ ω]
      rw [hu]
      rcases hor with h1 | h2
      · exact h.senderIC ω (m₁.succAbove u₂) (m₁.succAbove u') h1
      · have hic := h.senderIC ω m₁ (m₁.succAbove u') h2
        dsimp only [x']; rw [hu₂, ← heq]; exact hic
    · rw [if_neg hu, add_zero] at hpos
      exact h.senderIC ω (m₁.succAbove u) (m₁.succAbove u') hpos
  · intro u a a' hx
    dsimp only [q']
    by_cases hu : u = u₂
    · rw [hu] at hx ⊢
      simp only [↓reduceIte, add_mul, Finset.sum_add_distrib]
      have h1 := h.receiverOb (m₁.succAbove u₂) a a' hx
      have hx1 : 0 < x m₁ a := by dsimp only [x'] at hx; rw [hu₂, ← heq] at hx; exact hx
      have h2 := h.receiverOb m₁ a a' hx1
      linarith
    · simp only [if_neg hu, add_zero]
      exact h.receiverOb (m₁.succAbove u) a a' hx
  · simp only [unnormPayoff]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have h1 := Fin.sum_univ_succAbove (fun m => q m ω * ∑ a, G.uS ω a * x m a) m₁
    rw [h1]
    have hexp : ∀ u : Fin r, q' u ω * ∑ a, G.uS ω a * x' u a =
        q (m₁.succAbove u) ω * ∑ a, G.uS ω a * x (m₁.succAbove u) a +
        (if u = u₂ then q m₁ ω * ∑ a, G.uS ω a * x m₁ a else 0) := by
      intro u; dsimp only [q', x']; split_ifs with hu
      · subst hu; rw [hu₂, ← heq]; ring
      · ring
    simp_rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- Merge a non-extreme point `x m₀ = ∑ m, w m • x m` (`w m₀ = 0, w ≥ 0, ∑ w = 1`) into any
vertex `m* ≠ m₀` with `w m* > 0`, reducing from `r + 1` to `r` messages with identical payoff. -/
private lemma merge_nonextreme_unnorm {n k r : ℕ} {G : CheapTalkGame n k}
    {q : Fin (r + 1) → Fin n → ℝ} {x : Fin (r + 1) → Fin k → ℝ}
    (h : IsUnnormEq G q x) (m₀ : Fin (r + 1)) (w : Fin (r + 1) → ℝ)
    (hw : ∀ m, 0 ≤ w m) (hw0 : w m₀ = 0) (hwsum : ∑ m, w m = 1)
    (hcomb : ∀ a : Fin k, ∑ m, w m * x m a = x m₀ a) :
    ∃ (q' : Fin r → Fin n → ℝ) (x' : Fin r → Fin k → ℝ),
      IsUnnormEq G q' x' ∧ unnormPayoff G q' x' = unnormPayoff G q x := by
  have hex_pos : ∃ mstar : Fin (r + 1), 0 < w mstar := by
    by_contra hall
    push Not at hall
    have h0 : ∑ m, w m ≤ 0 := Finset.sum_nonpos fun m _ => hall m
    linarith
  obtain ⟨mstar, hmstar_pos⟩ := hex_pos
  have hne : mstar ≠ m₀ := by rintro rfl; linarith
  obtain ⟨u₂, hu₂⟩ := Fin.exists_succAbove_eq hne
  -- Key property 1: supp(x mstar) ⊆ supp(x m₀)
  have hsupp : ∀ a : Fin k, 0 < x mstar a → 0 < x m₀ a := by
    intro a hxa
    rw [← hcomb a]
    have hle : w mstar * x mstar a ≤ ∑ m, w m * x m a :=
      Finset.single_le_sum (fun m _ => mul_nonneg (hw m) (h.x_nonneg m a)) (Finset.mem_univ mstar)
    have hpos : 0 < w mstar * x mstar a := mul_pos hmstar_pos hxa
    linarith
  -- Key property 2: if q m₀ ω > 0, then uS ω · x mstar = uS ω · x m₀!
  have hic_eq : ∀ ω : Fin n, 0 < q m₀ ω →
      ∑ a, G.uS ω a * x mstar a = ∑ a, G.uS ω a * x m₀ a := by
    intro ω hqpos
    let V : Fin (r + 1) → ℝ := fun m => ∑ a, G.uS ω a * x m a
    have hle : ∀ m, V m ≤ V m₀ := fun m => h.senderIC ω m₀ m hqpos
    have havg : ∑ m, w m * V m = V m₀ := by
      simp only [V]
      have hswap : ∑ m, w m * ∑ a, G.uS ω a * x m a =
          ∑ a, G.uS ω a * ∑ m, w m * x m a := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun a _ => by rw [hcomb a]
    by_contra hneq
    have hlt : V mstar < V m₀ := lt_of_le_of_ne (hle mstar) hneq
    have hsum_lt : ∑ m, w m * V m < ∑ m, w m * V m₀ := by
      refine Finset.sum_lt_sum (fun m _ => mul_le_mul_of_nonneg_left (hle m) (hw m))
        ⟨mstar, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hmstar_pos⟩
    rw [← Finset.sum_mul, hwsum, one_mul] at hsum_lt
    linarith
  let q' : Fin r → Fin n → ℝ := fun u ω =>
    q (m₀.succAbove u) ω + if u = u₂ then q m₀ ω else 0
  let x' : Fin r → Fin k → ℝ := fun u => x (m₀.succAbove u)
  have hsum_q : ∀ ω, ∑ u : Fin r, q' u ω = G.μ ω := by
    intro ω
    have h1 := Fin.sum_univ_succAbove (fun m => q m ω) m₀
    rw [h.q_sum ω] at h1
    simp only [q', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  refine ⟨q', x', ⟨?_, hsum_q, fun u a => h.x_nonneg _ a, fun u => h.x_sum _, ?_, ?_⟩, ?_⟩
  · intro u ω; dsimp only [q']; split_ifs
    · linarith [h.q_nonneg (m₀.succAbove u) ω, h.q_nonneg m₀ ω]
    · linarith [h.q_nonneg (m₀.succAbove u) ω]
  · intro ω u u' hpos
    dsimp only [q'] at hpos
    by_cases hu : u = u₂
    · rw [hu, if_pos rfl] at hpos
      have hor : 0 < q (m₀.succAbove u₂) ω ∨ 0 < q m₀ ω := by
        by_contra hboth; push Not at hboth
        linarith [h.q_nonneg (m₀.succAbove u₂) ω, h.q_nonneg m₀ ω]
      rw [hu]
      rcases hor with h1 | h2
      · exact h.senderIC ω (m₀.succAbove u₂) (m₀.succAbove u') h1
      · dsimp only [x']; rw [hu₂, hic_eq ω h2]
        exact h.senderIC ω m₀ (m₀.succAbove u') h2
    · rw [if_neg hu, add_zero] at hpos
      exact h.senderIC ω (m₀.succAbove u) (m₀.succAbove u') hpos
  · intro u a a' hx
    dsimp only [q']
    by_cases hu : u = u₂
    · rw [hu] at hx ⊢
      simp only [↓reduceIte, add_mul, Finset.sum_add_distrib]
      have h1 := h.receiverOb (m₀.succAbove u₂) a a' hx
      have hx0 : 0 < x m₀ a := hsupp a (by dsimp only [x'] at hx; rwa [hu₂] at hx)
      have h2 := h.receiverOb m₀ a a' hx0
      linarith
    · simp only [if_neg hu, add_zero]
      exact h.receiverOb (m₀.succAbove u) a a' hx
  · simp only [unnormPayoff]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have h1 := Fin.sum_univ_succAbove (fun m => q m ω * ∑ a, G.uS ω a * x m a) m₀
    rw [h1]
    have hexp : ∀ u : Fin r, q' u ω * ∑ a, G.uS ω a * x' u a =
        q (m₀.succAbove u) ω * ∑ a, G.uS ω a * x (m₀.succAbove u) a +
        (if u = u₂ then q m₀ ω * ∑ a, G.uS ω a * x m₀ a else 0) := by
      intro u; dsimp only [q', x']; split_ifs with hu
      · subst hu
        rw [hu₂]
        by_cases hq0 : q m₀ ω = 0
        · simp [hq0]
        · have hqpos : 0 < q m₀ ω := lt_of_le_of_ne (h.q_nonneg m₀ ω) (Ne.symm hq0)
          rw [hic_eq ω hqpos]; ring
      · ring
    simp_rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- Key induction step for Theorem 1: any `(r + 1)`-message equilibrium with `r + 1 ≥ 4`
in a `3`-action game reduces to an `r`-message equilibrium with at least as large payoff. -/
private lemma reduce_by_one_k3 {n r : ℕ} (hr : 3 ≤ r) {G : CheapTalkGame n 3}
    (q : Fin (r + 1) → Fin n → ℝ) (x : Fin (r + 1) → Fin 3 → ℝ)
    (h : IsUnnormEq G q x) :
    ∃ (q' : Fin r → Fin n → ℝ) (x' : Fin r → Fin 3 → ℝ),
      IsUnnormEq G q' x' ∧ unnormPayoff G q x ≤ unnormPayoff G q' x' := by
  classical
  -- Strong induction on K = total support cardinality across the r + 1 messages
  suffices hstrong : ∀ K : ℕ,
      ∀ (x : Fin (r + 1) → Fin 3 → ℝ),
        IsUnnormEq G q x →
        (∑ m : Fin (r + 1), (Finset.univ.filter (fun a : Fin 3 => 0 < x m a)).card) ≤ K →
        ∃ (q' : Fin r → Fin n → ℝ) (x' : Fin r → Fin 3 → ℝ),
          IsUnnormEq G q' x' ∧ unnormPayoff G q x ≤ unnormPayoff G q' x' by
    exact hstrong _ x h (le_refl _)
  intro K
  induction K with
  | zero =>
      intro x hx hK
      exfalso
      have h0 : (Finset.univ.filter (fun a : Fin 3 => 0 < x 0 a)).card = 0 := by
        have hle := Finset.single_le_sum (f := fun m : Fin (r + 1) =>
          (Finset.univ.filter (fun a : Fin 3 => 0 < x m a)).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (r + 1)))
        omega
      have hall0 : ∀ a : Fin 3, x 0 a = 0 := by
        intro a
        have hnot : a ∉ Finset.univ.filter (fun a : Fin 3 => 0 < x 0 a) := by
          rw [Finset.card_eq_zero.mp h0]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hx.x_nonneg 0 a)
      have hsum := hx.x_sum 0
      simp [hall0] at hsum
  | succ K ih =>
      intro x hx hK
      -- Case 1: duplicate lotteries
      by_cases hinj : Function.Injective x
      swap
      · simp only [Function.Injective, not_forall] at hinj
        obtain ⟨m₁, m₂, heq, hne⟩ := hinj
        obtain ⟨q', x', hq', hpay⟩ := merge_duplicate_unnorm hx hne heq
        exact ⟨q', x', hq', le_of_eq hpay.symm⟩
      -- Case 2: non-extreme point in Δ_2 (i.e. ¬StrictConvexPos (fromSimplex3 ∘ x))
      let y0 : Fin (r + 1) → ℝ × ℝ := fun m => fromSimplex3 (x m)
      have hy0_inj : Function.Injective y0 := by
        intro m₁ m₂ heq
        apply hinj
        rw [← toSimplex3_fromSimplex3 (hx.x_sum m₁), ← toSimplex3_fromSimplex3 (hx.x_sum m₂)]
        exact congrArg toSimplex3 heq
      by_cases hsc : StrictConvexPos y0
      swap
      · simp only [StrictConvexPos, hy0_inj, true_and, not_forall, not_ne_iff] at hsc
        obtain ⟨m₀, w, hw, hw0, hwsum, hcomb2⟩ := hsc
        have hcomb3 : ∀ a : Fin 3, ∑ m, w m * x m a = x m₀ a := by
          intro a
          fin_cases a
          · exact congrArg Prod.fst hcomb2
          · exact congrArg Prod.snd hcomb2
          · change ∑ m, w m * x m 2 = x m₀ 2
            have h2 : ∀ m, x m 2 = 1 - x m 0 - x m 1 := by
              intro m; have := hx.x_sum m; rw [Fin.sum_univ_three] at this; linarith
            simp_rw [h2]
            have h1 := congrArg Prod.fst hcomb2
            have h2' := congrArg Prod.snd hcomb2
            simp only [y0, fromSimplex3] at h1 h2'
            have hexp : ∑ m, w m * (1 - x m 0 - x m 1) =
                (∑ m, w m) - (∑ m, w m * x m 0) - (∑ m, w m * x m 1) := by
              have hterm : ∀ m, w m * (1 - x m 0 - x m 1) = w m - w m * x m 0 - w m * x m 1 :=
                fun m => by ring
              simp_rw [hterm]
              rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
            rw [hexp, hwsum, h1, h2']
        obtain ⟨q', x', hq', hpay⟩ := merge_nonextreme_unnorm hx m₀ w hw hw0 hwsum hcomb3
        exact ⟨q', x', hq', le_of_eq hpay.symm⟩
      -- Case 3: Strict convex (r + 1)-gon with r + 1 ≥ 4!
      have hr4 : 4 ≤ r + 1 := by omega
      have hr0 : 0 < r + 1 := by omega
      obtain ⟨π, hconv⟩ := exists_ccw_convex_polygon hr4 y0 hsc
      let p : Fin (r + 1) → ℝ × ℝ := fun i => y0 (π i)
      let v : Fin (r + 1) → ℝ × ℝ := fun e => sub2 (p (cycNext hr0 e)) (p e)
      let u : Fin (r + 1) → ℝ × ℝ := fun e => rotCW (v e)
      have hdet_pos : ∀ m : Fin (r + 1), 0 < cross2 (u (cycPrev hr0 m)) (u m) := by
        intro m
        have hne1 : cycNext hr0 m ≠ cycPrev hr0 m := (cycPrev_ne_cycNext (by omega) m).symm
        have hne2 : cycNext hr0 m ≠ cycNext hr0 (cycPrev hr0 m) := by
          rw [cycNext_cycPrev]; exact cycNext_ne_self (by omega) m
        have hc := hconv (cycPrev hr0 m) (cycNext hr0 m) hne1 hne2
        have hsub : sub2 (p (cycNext hr0 m)) (p (cycPrev hr0 m)) =
            add2 (v (cycPrev hr0 m)) (v m) := by
          apply Prod.ext <;> simp [v, sub2, add2, cycNext_cycPrev]
        rw [hsub] at hc
        have hcr : cross2 (u (cycPrev hr0 m)) (u m) =
            cross2 (v (cycPrev hr0 m)) (add2 (v (cycPrev hr0 m)) (v m)) := by
          simp [u, rotCW, cross2, add2]; ring
        linarith
      -- Original support distances h₀
      let h₀ : Fin (r + 1) → ℝ := fun e => dot2 (u e) (p e)
      have hy0_eq : ∀ m : Fin (r + 1), yOfH hr0 p h₀ m = p m := by
        intro m
        have hd := ne_of_gt (hdet_pos m)
        have hprev : h₀ (cycPrev hr0 m) = dot2 (u (cycPrev hr0 m)) (p m) := by
          dsimp only [h₀]
          have : dot2 (u (cycPrev hr0 m)) (p m) - dot2 (u (cycPrev hr0 m)) (p (cycPrev hr0 m)) =
              dot2 (u (cycPrev hr0 m)) (v (cycPrev hr0 m)) := by
            simp [v, dot2, sub2, cycNext_cycPrev]; ring
          rw [dot2_rotCW_self] at this; linarith
        apply Prod.ext
        · dsimp only [yOfH]
          rw [hprev]; dsimp only [h₀, dot2, cross2] at hd ⊢
          rw [div_eq_iff hd]; ring
        · dsimp only [yOfH]
          rw [hprev]; dsimp only [h₀, dot2, cross2] at hd ⊢
          rw [div_eq_iff hd]; ring
      have hv_sq_pos : ∀ e : Fin (r + 1), 0 < dot2 (v e) (v e) := by
        intro e
        have hne : v e ≠ (0, 0) := by
          intro hv0; have hd := hdet_pos e
          have hu0 : u e = (0, 0) := by simp [u, hv0, rotCW]
          rw [hu0] at hd; simp [cross2] at hd
        have h12 : (v e).1 ≠ 0 ∨ (v e).2 ≠ 0 := by
          by_contra hboth; push Not at hboth; exact hne (Prod.ext hboth.1 hboth.2)
        simp only [dot2]
        rcases h12 with h1 | h2
        · linarith [mul_self_pos.mpr h1, mul_self_nonneg (v e).2]
        · linarith [mul_self_nonneg (v e).1, mul_self_pos.mpr h2]
      have hlen0 : ∀ e : Fin (r + 1), lenOfH hr0 p h₀ e = 1 := by
        intro e
        simp only [lenOfH, hy0_eq]
        exact div_self (ne_of_gt (hv_sq_pos e))
      have hy_aff : ∀ (δ : Fin (r + 1) → ℝ) (t : ℝ) (m : Fin (r + 1)),
          yOfH hr0 p (fun e => h₀ e + t * δ e) m = add2 (p m) (smul2 t (yOfH hr0 p δ m)) := by
        intro δ t m
        rw [← hy0_eq m]
        apply Prod.ext <;> dsimp only [yOfH, add2, smul2] <;> ring
      have hlen_aff : ∀ (δ : Fin (r + 1) → ℝ) (t : ℝ) (e : Fin (r + 1)),
          lenOfH hr0 p (fun e => h₀ e + t * δ e) e = 1 + t * lenOfH hr0 p δ e := by
        intro δ t e
        have hsq := ne_of_gt (hv_sq_pos e)
        have h1 : sub2 (yOfH hr0 p (fun e => h₀ e + t * δ e) (cycNext hr0 e))
            (yOfH hr0 p (fun e => h₀ e + t * δ e) e) =
            add2 (v e) (smul2 t (sub2 (yOfH hr0 p δ (cycNext hr0 e)) (yOfH hr0 p δ e))) := by
          rw [hy_aff, hy_aff]
          apply Prod.ext <;> simp [v, sub2, add2, smul2] <;> ring
        dsimp only [lenOfH]
        rw [h1]
        have hdot : dot2 (v e) (add2 (v e) (smul2 t (sub2 (yOfH hr0 p δ (cycNext hr0 e)) (yOfH hr0 p δ e)))) =
            dot2 (v e) (v e) + t * dot2 (v e) (sub2 (yOfH hr0 p δ (cycNext hr0 e)) (yOfH hr0 p δ e)) := by
          simp [dot2, add2, smul2]; ring
        rw [hdot]
        change (dot2 (v e) (v e) + t * dot2 (v e) (sub2 (yOfH hr0 p δ (cycNext hr0 e)) (yOfH hr0 p δ e))) /
            dot2 (v e) (v e) =
          1 + t * (dot2 (v e) (sub2 (yOfH hr0 p δ (cycNext hr0 e)) (yOfH hr0 p δ e)) / dot2 (v e) (v e))
        rw [add_div, div_self hsq, mul_div_assoc]
      -- Build ≤ 3 linear functionals (one per simplex edge a : Fin 3) preserving all zero coordinates!
      -- Simplex coordinates: x_a(y) = c_a - dot2 n_a y ≥ 0
      let nEdge : Fin 3 → ℝ × ℝ := ![(-1, 0), (0, -1), (1, 1)]
      let cEdge : Fin 3 → ℝ := ![0, 0, 1]
      have hxEdge : ∀ (a : Fin 3) (y : ℝ × ℝ), toSimplex3 y a = cEdge a - dot2 (nEdge a) y := by
        intro a y; fin_cases a <;> simp [toSimplex3, nEdge, cEdge, dot2] <;> ring
      have hnEdge_ne : ∀ a : Fin 3, nEdge a ≠ (0, 0) := by
        intro a; fin_cases a <;> simp [nEdge]
      have hex_L : ∀ a : Fin 3, ∃ L : Fin (r + 1) → ℝ,
          ∀ δ : Fin (r + 1) → ℝ, (∑ i, L i * δ i = 0) →
            ∀ m : Fin (r + 1), x (π m) a = 0 → dot2 (nEdge a) (yOfH hr0 p δ m) = 0 := by
        intro a
        have hle_all : ∀ m : Fin (r + 1), dot2 (nEdge a) (p m) ≤ cEdge a := by
          intro m
          have hnn := hx.x_nonneg (π m) a
          have heq := hxEdge a (p m)
          rw [show toSimplex3 (p m) = x (π m) from toSimplex3_fromSimplex3 (hx.x_sum (π m))] at heq
          linarith
        by_cases hex1 : ∃ m₁ : Fin (r + 1), x (π m₁) a = 0
        · obtain ⟨m₁, hm₁⟩ := hex1
          have hm₁_eq : dot2 (nEdge a) (p m₁) = cEdge a := by
            have heq := hxEdge a (p m₁)
            rw [show toSimplex3 (p m₁) = x (π m₁) from toSimplex3_fromSimplex3 (hx.x_sum (π m₁))] at heq
            linarith
          by_cases hex2 : ∃ m₂ : Fin (r + 1), m₂ ≠ m₁ ∧ x (π m₂) a = 0
          · -- Two vertices on edge a: nEdge a is a positive scalar multiple of a unique edge normal u e*!
            obtain ⟨m₂, hm₂_ne, hm₂⟩ := hex2
            have hm₂_eq : dot2 (nEdge a) (p m₂) = cEdge a := by
              have heq := hxEdge a (p m₂)
              rw [show toSimplex3 (p m₂) = x (π m₂) from toSimplex3_fromSimplex3 (hx.x_sum (π m₂))] at heq
              linarith
            have hmax1 : ∀ k, dot2 (nEdge a) (p k) ≤ dot2 (nEdge a) (p m₁) := by
              intro k; rw [hm₁_eq]; exact hle_all k
            obtain ⟨α, β, hα, hβ, hna_eq⟩ :=
              (normal_cone_of_local_max hr4 p hconv m₁ (nEdge a) (hmax1 _) (hmax1 _)).1
            have hdot_lt : ∀ e k : Fin (r + 1), k ≠ e → k ≠ cycNext hr0 e →
                dot2 (u e) (p k) < dot2 (u e) (p e) := by
              intro e k h1 h2
              have hc := hconv e k h1 h2
              have : dot2 (u e) (p k) - dot2 (u e) (p e) = -cross2 (v e) (sub2 (p k) (p e)) := by
                simp [u, v, dot2, rotCW, cross2, sub2]; ring
              linarith
            have hdot_next : ∀ e : Fin (r + 1), dot2 (u e) (p (cycNext hr0 e)) = dot2 (u e) (p e) := by
              intro e
              have : dot2 (u e) (p (cycNext hr0 e)) - dot2 (u e) (p e) = dot2 (u e) (v e) := by
                simp [v, dot2, sub2]; ring
              rw [dot2_rotCW_self] at this; linarith
            have hlin_na : ∀ z : ℝ × ℝ, dot2 (nEdge a) z =
                α * dot2 (u (cycPrev hr0 m₁)) z + β * dot2 (u m₁) z := by
              intro z; rw [hna_eq]; simp [dot2, add2, smul2]; ring
            have hprev_eq_m₁ : dot2 (u (cycPrev hr0 m₁)) (p m₁) = dot2 (u (cycPrev hr0 m₁)) (p (cycPrev hr0 m₁)) := by
              have := hdot_next (cycPrev hr0 m₁); rwa [cycNext_cycPrev] at this
            have hdiff0 : α * (dot2 (u (cycPrev hr0 m₁)) (p m₂) - dot2 (u (cycPrev hr0 m₁)) (p m₁)) +
                β * (dot2 (u m₁) (p m₂) - dot2 (u m₁) (p m₁)) = 0 := by
              have h1 := hlin_na (p m₂); have h2 := hlin_na (p m₁); linarith
            have hle_p1 : dot2 (u (cycPrev hr0 m₁)) (p m₂) ≤ dot2 (u (cycPrev hr0 m₁)) (p m₁) := by
              by_cases h1 : m₂ = cycPrev hr0 m₁
              · rw [h1, hprev_eq_m₁]
              · have h2 : m₂ ≠ cycNext hr0 (cycPrev hr0 m₁) := by rw [cycNext_cycPrev]; exact hm₂_ne
                rw [hprev_eq_m₁]; exact le_of_lt (hdot_lt _ _ h1 h2)
            have hle_p2 : dot2 (u m₁) (p m₂) ≤ dot2 (u m₁) (p m₁) := by
              by_cases h2 : m₂ = cycNext hr0 m₁
              · rw [h2, hdot_next]
              · exact le_of_lt (hdot_lt _ _ hm₂_ne h2)
            -- Either α = 0 (so nEdge a = β • u m₁, β > 0) or β = 0 (so nEdge a = α • u (cycPrev m₁), α > 0)!
            have hcases : (β = 0 ∧ 0 < α) ∨ (α = 0 ∧ 0 < β) := by
              by_cases hα0 : α = 0
              · right; refine ⟨hα0, lt_of_le_of_ne hβ ?_⟩
                intro hβ0; apply hnEdge_ne a; rw [hna_eq, hα0, ← hβ0]; simp [add2, smul2]
              · by_cases hβ0 : β = 0
                · left; exact ⟨hβ0, lt_of_le_of_ne hα (Ne.symm hα0)⟩
                · exfalso
                  have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
                  have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
                  by_cases hm2_prev : m₂ = cycPrev hr0 m₁
                  · have h2ne : m₂ ≠ cycNext hr0 m₁ := by rw [hm2_prev]; exact cycPrev_ne_cycNext (by omega) m₁
                    have hlt2 := hdot_lt m₁ m₂ hm₂_ne h2ne
                    nlinarith
                  · have h2ne : m₂ ≠ cycNext hr0 (cycPrev hr0 m₁) := by rw [cycNext_cycPrev]; exact hm₂_ne
                    have hlt1 := hdot_lt (cycPrev hr0 m₁) m₂ hm2_prev h2ne
                    rw [← hprev_eq_m₁] at hlt1
                    nlinarith
            -- Pick e* = cycPrev m₁ (if β = 0) or m₁ (if α = 0)
            have hex_estar : ∃ (estar : Fin (r + 1)) (γ : ℝ), 0 < γ ∧ nEdge a = smul2 γ (u estar) := by
              rcases hcases with ⟨hβ0, hαp⟩ | ⟨hα0, hβp⟩
              · refine ⟨cycPrev hr0 m₁, α, hαp, ?_⟩
                rw [hna_eq, hβ0]; apply Prod.ext <;> simp [add2, smul2, u, v]
              · refine ⟨m₁, β, hβp, ?_⟩
                rw [hna_eq, hα0]; apply Prod.ext <;> simp [add2, smul2, u, v]
            obtain ⟨estar, γ, hγp, hna_star⟩ := hex_estar
            refine ⟨fun i => if i = estar then 1 else 0, fun δ hker m hm => ?_⟩
            have hδe : δ estar = 0 := by
              have hexp : ∀ i, (if i = estar then (1 : ℝ) else 0) * δ i =
                  if i = estar then δ estar else 0 := by
                intro i; by_cases hi : i = estar <;> simp [hi]
              simp_rw [hexp] at hker
              simpa [Finset.sum_ite_eq'] using hker
            have hm_eq : dot2 (nEdge a) (p m) = cEdge a := by
              have heq := hxEdge a (p m)
              rw [show toSimplex3 (p m) = x (π m) from toSimplex3_fromSimplex3 (hx.x_sum (π m))] at heq
              linarith
            have hm_on : m = estar ∨ m = cycNext hr0 estar := by
              by_contra hnot; push Not at hnot
              have hlt := hdot_lt estar m hnot.1 hnot.2
              have h1 : dot2 (nEdge a) (p m) = γ * dot2 (u estar) (p m) := by
                rw [hna_star]; simp [dot2, smul2]; ring
              have h2 : dot2 (nEdge a) (p estar) = γ * dot2 (u estar) (p estar) := by
                rw [hna_star]; simp [dot2, smul2]; ring
              have h3 := hle_all estar
              nlinarith
            have hdot_δ : dot2 (u estar) (yOfH hr0 p δ m) = δ estar := by
              rcases hm_on with hm_eq' | hm_eq'
              · rw [hm_eq']
                exact yOfH_dot_curr hr0 p δ estar (ne_of_gt (hdet_pos estar))
              · rw [hm_eq']
                have h1 := yOfH_dot_prev hr0 p δ (cycNext hr0 estar) (ne_of_gt (hdet_pos (cycNext hr0 estar)))
                rwa [cycPrev_cycNext] at h1
            rw [hna_star]
            have : dot2 (smul2 γ (u estar)) (yOfH hr0 p δ m) = γ * dot2 (u estar) (yOfH hr0 p δ m) := by
              simp [dot2, smul2]; ring
            rw [this, hdot_δ, hδe, mul_zero]
          · -- Unique vertex m₁ on edge a: 1 linear equation dot2 (nEdge a) (yOfH δ m₁) = 0!
            push Not at hex2
            let u₁ := u (cycPrev hr0 m₁)
            let u₂ := u m₁
            let det := cross2 u₁ u₂
            let c₁ : ℝ := ((nEdge a).1 * u₂.2 - (nEdge a).2 * u₂.1) / det
            let c₂ : ℝ := (-(nEdge a).1 * u₁.2 + (nEdge a).2 * u₁.1) / det
            refine ⟨fun i => (if i = cycPrev hr0 m₁ then c₁ else 0) + (if i = m₁ then c₂ else 0),
              fun δ hker m hm => ?_⟩
            have hm_eq : m = m₁ := by
              by_contra hne; exact hex2 m hne hm
            rw [hm_eq]
            have hne_prev : cycPrev hr0 m₁ ≠ m₁ := by
              intro h; have h2 := congrArg (cycNext hr0) h
              rw [cycNext_cycPrev] at h2; exact cycNext_ne_self (by omega) m₁ h2.symm
            have hsum_eq : ∑ i, ((if i = cycPrev hr0 m₁ then c₁ else 0) + (if i = m₁ then c₂ else 0)) * δ i =
                c₁ * δ (cycPrev hr0 m₁) + c₂ * δ m₁ := by
              have hexp : ∀ i, ((if i = cycPrev hr0 m₁ then c₁ else 0) + (if i = m₁ then c₂ else 0)) * δ i =
                  (if i = cycPrev hr0 m₁ then c₁ * δ (cycPrev hr0 m₁) else 0) +
                  (if i = m₁ then c₂ * δ m₁ else 0) := by
                intro i
                by_cases h1 : i = cycPrev hr0 m₁
                · subst h1; simp [hne_prev]
                · by_cases h2 : i = m₁
                  · subst h2; simp [hne_prev.symm]
                  · simp [h1, h2]
              simp_rw [hexp]
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hsum_eq] at hker
            have hdot_eq : dot2 (nEdge a) (yOfH hr0 p δ m₁) = c₁ * δ (cycPrev hr0 m₁) + c₂ * δ m₁ := by
              dsimp only [yOfH, dot2, c₁, c₂, u₁, u₂, det]; ring
            rw [hdot_eq, hker]
        · -- No vertex on edge a: 0 equations!
          push Not at hex1
          exact ⟨fun _ => 0, fun _ _ m hm => absurd hm (hex1 m)⟩
      obtain ⟨L₀, hL₀⟩ := hex_L 0
      obtain ⟨L₁, hL₁⟩ := hex_L 1
      obtain ⟨L₂, hL₂⟩ := hex_L 2
      obtain ⟨δ₀, ⟨e₀, hδ₀_ne⟩, hker0, hker1, hker2⟩ := exists_nonzero_ker_three hr4 L₀ L₁ L₂
      -- Payoff slope along δ
      let slopePay : (Fin (r + 1) → ℝ) → ℝ := fun δ =>
        ∑ ω : Fin n, ∑ m : Fin (r + 1), q (π m) ω *
          dot2 (G.uS ω 0 - G.uS ω 2, G.uS ω 1 - G.uS ω 2) (yOfH hr0 p δ m)
      -- Flip sign if slopePay δ₀ < 0 so slopePay δ ≥ 0
      let δ : Fin (r + 1) → ℝ := if 0 ≤ slopePay δ₀ then δ₀ else fun i => -δ₀ i
      have hδ_ne : δ e₀ ≠ 0 := by
        dsimp only [δ]; split_ifs
        · exact hδ₀_ne
        · exact neg_ne_zero.mpr hδ₀_ne
      have hδ_ker : ∀ a : Fin 3, ∀ m : Fin (r + 1), x (π m) a = 0 → dot2 (nEdge a) (yOfH hr0 p δ m) = 0 := by
        have hker_all : (∑ i, L₀ i * δ i = 0) ∧ (∑ i, L₁ i * δ i = 0) ∧ (∑ i, L₂ i * δ i = 0) := by
          dsimp only [δ]; split_ifs
          · exact ⟨hker0, hker1, hker2⟩
          · refine ⟨?_, ?_, ?_⟩
            · simp only [mul_neg, Finset.sum_neg_distrib, hker0, neg_zero]
            · simp only [mul_neg, Finset.sum_neg_distrib, hker1, neg_zero]
            · simp only [mul_neg, Finset.sum_neg_distrib, hker2, neg_zero]
        intro a m hm
        fin_cases a
        · exact hL₀ δ hker_all.1 m hm
        · exact hL₁ δ hker_all.2.1 m hm
        · exact hL₂ δ hker_all.2.2 m hm
      have hslope_nn : 0 ≤ slopePay δ := by
        dsimp only [δ]; split_ifs with hs
        · exact hs
        · push Not at hs
          have hneg : slopePay (fun i => -δ₀ i) = -slopePay δ₀ := by
            simp only [slopePay, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun m _ => ?_
            have hy_neg : yOfH hr0 p (fun i => -δ₀ i) m = smul2 (-1) (yOfH hr0 p δ₀ m) := by
              apply Prod.ext <;> simp [yOfH, smul2] <;> ring
            rw [hy_neg]; simp [dot2, smul2]; ring
          linarith
      -- Collect all positive hit times among (1) edges with lenOfH δ e < 0, and
      -- (2) positive coordinates (m, a) with 0 < x (π m) a and dot2 (nEdge a) (yOfH δ m) > 0!
      let edgeHits : Finset ℝ :=
        (Finset.univ.filter (fun e : Fin (r + 1) => lenOfH hr0 p δ e < 0)).image
          (fun e => 1 / (-lenOfH hr0 p δ e))
      let coordHits : Finset ℝ :=
        ((Finset.univ : Finset (Fin (r + 1) × Fin 3)).filter
          (fun ma => 0 < x (π ma.1) ma.2 ∧ 0 < dot2 (nEdge ma.2) (yOfH hr0 p δ ma.1))).image
          (fun ma => x (π ma.1) ma.2 / dot2 (nEdge ma.2) (yOfH hr0 p δ ma.1))
      let allHits : Finset ℝ := edgeHits ∪ coordHits
      -- Prove allHits is nonempty (otherwise yOfH (h₀ + t • δ) e₀ ∈ T for arbitrarily large t,
      -- contradicting unboundedness of h₀ e₀ + t * δ e₀!)
      have hallHits_ne : allHits.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hlen_ge : ∀ e : Fin (r + 1), 0 ≤ lenOfH hr0 p δ e := by
          intro e
          by_contra hlt; push Not at hlt
          have hmem : 1 / (-lenOfH hr0 p δ e) ∈ allHits :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
          rw [hempty] at hmem; simp at hmem
        have hcoord_le : ∀ (m : Fin (r + 1)) (a : Fin 3), dot2 (nEdge a) (yOfH hr0 p δ m) ≤ 0 := by
          intro m a
          by_cases h0 : x (π m) a = 0
          · rw [hδ_ker a m h0]
          · have hpos : 0 < x (π m) a := lt_of_le_of_ne (hx.x_nonneg (π m) a) (Ne.symm h0)
            by_contra hgt; push Not at hgt
            have hmem : x (π m) a / dot2 (nEdge a) (yOfH hr0 p δ m) ∈ allHits :=
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(m, a),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hgt⟩, rfl⟩)
            rw [hempty] at hmem; simp at hmem
        -- For every t ≥ 0, y(t) = yOfH (h₀ + t • δ) e₀ stays in T = {y₁ ≥ 0, y₂ ≥ 0, y₁ + y₂ ≤ 1},
        -- so |dot2 (u e₀) y(t)| ≤ |u e₀.1| + |u e₀.2|, yet dot2 (u e₀) y(t) = h₀ e₀ + t * δ e₀!
        let B : ℝ := |(u e₀).1| + |(u e₀).2| + |h₀ e₀| + 1
        let t : ℝ := B / |δ e₀|
        have ht_nn : 0 ≤ t := div_nonneg (by positivity) (abs_nonneg _)
        let y_t : ℝ × ℝ := yOfH hr0 p (fun e => h₀ e + t * δ e) e₀
        have hy_t_in : ∀ a : Fin 3, 0 ≤ toSimplex3 y_t a := by
          intro a
          dsimp only [y_t]
          rw [hxEdge a, hy_aff]
          have hlin : dot2 (nEdge a) (add2 (p e₀) (smul2 t (yOfH hr0 p δ e₀))) =
              dot2 (nEdge a) (p e₀) + t * dot2 (nEdge a) (yOfH hr0 p δ e₀) := by
            simp [dot2, add2, smul2]; ring
          rw [hlin]
          have horig := hx.x_nonneg (π e₀) a
          have heq := hxEdge a (p e₀)
          rw [show toSimplex3 (p e₀) = x (π e₀) from toSimplex3_fromSimplex3 (hx.x_sum (π e₀))] at heq
          have hmul : t * dot2 (nEdge a) (yOfH hr0 p δ e₀) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ht_nn (hcoord_le e₀ a)
          linarith
        have hy1_nn : 0 ≤ y_t.1 := by simpa [toSimplex3] using hy_t_in 0
        have hy2_nn : 0 ≤ y_t.2 := by simpa [toSimplex3] using hy_t_in 1
        have hy12_le : y_t.1 + y_t.2 ≤ 1 := by
          have := hy_t_in 2; simp [toSimplex3] at this; linarith
        have hy1_le : y_t.1 ≤ 1 := by linarith
        have hy2_le : y_t.2 ≤ 1 := by linarith
        have hdot_bound : |dot2 (u e₀) y_t| ≤ |(u e₀).1| + |(u e₀).2| := by
          simp only [dot2]
          calc |(u e₀).1 * y_t.1 + (u e₀).2 * y_t.2|
              ≤ |(u e₀).1 * y_t.1| + |(u e₀).2 * y_t.2| := abs_add_le _ _
            _ = |(u e₀).1| * |y_t.1| + |(u e₀).2| * |y_t.2| := by rw [abs_mul, abs_mul]
            _ = |(u e₀).1| * y_t.1 + |(u e₀).2| * y_t.2 := by
                rw [abs_of_nonneg hy1_nn, abs_of_nonneg hy2_nn]
            _ ≤ |(u e₀).1| * 1 + |(u e₀).2| * 1 := by nlinarith [abs_nonneg (u e₀).1, abs_nonneg (u e₀).2]
            _ = |(u e₀).1| + |(u e₀).2| := by ring
        have hdot_val : dot2 (u e₀) y_t = h₀ e₀ + t * δ e₀ :=
          yOfH_dot_curr hr0 p (fun e => h₀ e + t * δ e) e₀ (ne_of_gt (hdet_pos e₀))
        have hbig : |t * δ e₀| = B := by
          rw [abs_mul, abs_of_nonneg ht_nn]
          dsimp only [t]
          exact div_mul_cancel₀ B (abs_ne_zero.mpr hδ_ne)
        have htri : |t * δ e₀| ≤ |dot2 (u e₀) y_t| + |h₀ e₀| := by
          have : t * δ e₀ = dot2 (u e₀) y_t + (-h₀ e₀) := by linarith
          calc |t * δ e₀| = |dot2 (u e₀) y_t + (-h₀ e₀)| := by rw [this]
            _ ≤ |dot2 (u e₀) y_t| + |-h₀ e₀| := abs_add_le _ _
            _ = |dot2 (u e₀) y_t| + |h₀ e₀| := by rw [abs_neg]
        dsimp only [B] at hbig
        linarith
      -- Take minimum hit time t* > 0
      let tstar : ℝ := allHits.min' hallHits_ne
      have htstar_mem : tstar ∈ allHits := Finset.min'_mem allHits hallHits_ne
      have htstar_le : ∀ s ∈ allHits, tstar ≤ s := fun s hs => Finset.min'_le allHits s hs
      have htstar_pos : 0 < tstar := by
        rcases Finset.mem_union.mp htstar_mem with he | hc
        · obtain ⟨e, he_mem, he_eq⟩ := Finset.mem_image.mp he
          have hlt := (Finset.mem_filter.mp he_mem).2
          rw [← he_eq]; exact div_pos one_pos (by linarith)
        · obtain ⟨ma, hma_mem, hma_eq⟩ := Finset.mem_image.mp hc
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hma_mem).2
          rw [← hma_eq]; exact div_pos h1 h2
      let hstar : Fin (r + 1) → ℝ := fun e => h₀ e + tstar * δ e
      have hlen_star : ∀ e : Fin (r + 1), 0 ≤ lenOfH hr0 p hstar e := by
        intro e
        rw [hlen_aff]
        by_cases hneg : lenOfH hr0 p δ e < 0
        · have hmem : 1 / (-lenOfH hr0 p δ e) ∈ allHits :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩, rfl⟩)
          have hle := htstar_le _ hmem
          have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ -lenOfH hr0 p δ e by linarith)
          rw [div_mul_cancel₀ _ (by linarith)] at hmul
          linarith
        · push Not at hneg; nlinarith
      -- Construct new lotteries xnew indexed by Fin (r + 1) via π.symm
      let xnew : Fin (r + 1) → Fin 3 → ℝ := fun m => toSimplex3 (yOfH hr0 p hstar (π.symm m))
      have hxnew_pi : ∀ m : Fin (r + 1), xnew (π m) = toSimplex3 (yOfH hr0 p hstar m) := by
        intro m; simp [xnew]
      have hxnew_coord : ∀ (m : Fin (r + 1)) (a : Fin 3),
          xnew (π m) a = x (π m) a - tstar * dot2 (nEdge a) (yOfH hr0 p δ m) := by
        intro m a
        rw [hxnew_pi m, hxEdge a, hy_aff]
        have hlin : dot2 (nEdge a) (add2 (p m) (smul2 tstar (yOfH hr0 p δ m))) =
            dot2 (nEdge a) (p m) + tstar * dot2 (nEdge a) (yOfH hr0 p δ m) := by
          simp [dot2, add2, smul2]; ring
        rw [hlin]
        have heq := hxEdge a (p m)
        rw [show toSimplex3 (p m) = x (π m) from toSimplex3_fromSimplex3 (hx.x_sum (π m))] at heq
        linarith
      have hxnew_nn : ∀ (m : Fin (r + 1)) (a : Fin 3), 0 ≤ xnew m a := by
        intro m a
        have hm : m = π (π.symm m) := (π.apply_symm_apply m).symm
        rw [hm, hxnew_coord]
        by_cases h0 : x (π (π.symm m)) a = 0
        · rw [hδ_ker a (π.symm m) h0, mul_zero, sub_zero, h0]
        · have hpos : 0 < x (π (π.symm m)) a := lt_of_le_of_ne (hx.x_nonneg _ a) (Ne.symm h0)
          by_cases hgt : 0 < dot2 (nEdge a) (yOfH hr0 p δ (π.symm m))
          · have hmem : x (π (π.symm m)) a / dot2 (nEdge a) (yOfH hr0 p δ (π.symm m)) ∈ allHits :=
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(π.symm m, a),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hgt⟩, rfl⟩)
            have hle := htstar_le _ hmem
            have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hgt)
            rw [div_mul_cancel₀ _ (ne_of_gt hgt)] at hmul
            linarith
          · push Not at hgt; nlinarith
      have hxnew_sum : ∀ m : Fin (r + 1), ∑ a : Fin 3, xnew m a = 1 := by
        intro m; rw [Fin.sum_univ_three]; simp [xnew, toSimplex3]
      have hxnew_supp : ∀ (m : Fin (r + 1)) (a : Fin 3), 0 < xnew m a → 0 < x m a := by
        intro m a hpos
        by_contra hle; push Not at hle
        have h0 : x m a = 0 := le_antisymm hle (hx.x_nonneg m a)
        have hm : m = π (π.symm m) := (π.apply_symm_apply m).symm
        rw [hm] at hpos h0
        rw [hxnew_coord, h0, hδ_ker a (π.symm m) h0] at hpos
        linarith
      have hlem2 := (lemma2_support_feas hr4 p hconv hstar hlen_star).2
      have hxnew_eq : IsUnnormEq G q xnew := by
        refine ⟨hx.q_nonneg, hx.q_sum, hxnew_nn, hxnew_sum, ?_, ?_⟩
        · intro ω m m' hqpos
          rw [dot_uS_simplex3 G ω (xnew m') (hxnew_sum m'), dot_uS_simplex3 G ω (xnew m) (hxnew_sum m)]
          have hfrom : ∀ k : Fin (r + 1), fromSimplex3 (xnew k) = yOfH hr0 p hstar (π.symm k) := by
            intro k; simp [xnew, fromSimplex3, toSimplex3]
          rw [hfrom m', hfrom m]
          have hmax : ∀ k : Fin (r + 1),
              dot2 (G.uS ω 0 - G.uS ω 2, G.uS ω 1 - G.uS ω 2) (p k) ≤
              dot2 (G.uS ω 0 - G.uS ω 2, G.uS ω 1 - G.uS ω 2) (p (π.symm m)) := by
            intro k
            have hic := hx.senderIC ω m (π k) hqpos
            rw [dot_uS_simplex3 G ω (x (π k)) (hx.x_sum _),
                dot_uS_simplex3 G ω (x m) (hx.x_sum _)] at hic
            have hpm : p (π.symm m) = fromSimplex3 (x m) := by simp [p, y0]
            rw [hpm]; linarith
          linarith [hlem2 (π.symm m) (G.uS ω 0 - G.uS ω 2, G.uS ω 1 - G.uS ω 2) hmax (π.symm m')]
        · intro m a a' hpos
          exact hx.receiverOb m a a' (hxnew_supp m a hpos)
      have hpay_ge : unnormPayoff G q x ≤ unnormPayoff G q xnew := by
        have hdiff : unnormPayoff G q xnew - unnormPayoff G q x = tstar * slopePay δ := by
          dsimp only [unnormPayoff, slopePay]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          rw [← Equiv.sum_comp π (fun m => q m ω * ∑ a, G.uS ω a * xnew m a - q m ω * ∑ a, G.uS ω a * x m a)]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [dot_uS_simplex3 G ω (xnew (π m)) (hxnew_sum _),
              dot_uS_simplex3 G ω (x (π m)) (hx.x_sum _)]
          have h1 : fromSimplex3 (xnew (π m)) = add2 (p m) (smul2 tstar (yOfH hr0 p δ m)) := by
            have hf : fromSimplex3 (xnew (π m)) = yOfH hr0 p hstar m := by
              simp [hxnew_pi, fromSimplex3, toSimplex3]
            rw [hf]; exact hy_aff δ tstar m
          have h2 : fromSimplex3 (x (π m)) = p m := rfl
          rw [h1, h2]
          simp [dot2, add2, smul2]; ring
        nlinarith
      -- Inspect which hit achieved tstar!
      rcases Finset.mem_union.mp htstar_mem with he | hc
      · -- Edge hit: lenOfH hstar e = 0 => xnew (π (cycNext e)) = xnew (π e) => duplicate!
        obtain ⟨e, he_mem, he_eq⟩ := Finset.mem_image.mp he
        have hlt := (Finset.mem_filter.mp he_mem).2
        have hlen0' : lenOfH hr0 p hstar e = 0 := by
          rw [hlen_aff, ← he_eq]
          have hne : lenOfH hr0 p δ e ≠ 0 := ne_of_lt hlt
          field_simp [hne]; ring
        have hsame_y : yOfH hr0 p hstar (cycNext hr0 e) = yOfH hr0 p hstar e := by
          have h1 : dot2 (u e) (yOfH hr0 p hstar (cycNext hr0 e)) = hstar e := by
            have h' := yOfH_dot_prev hr0 p hstar (cycNext hr0 e) (ne_of_gt (hdet_pos (cycNext hr0 e)))
            rwa [cycPrev_cycNext] at h'
          have h2 : dot2 (u e) (yOfH hr0 p hstar e) = hstar e :=
            yOfH_dot_curr hr0 p hstar e (ne_of_gt (hdet_pos e))
          set d := sub2 (yOfH hr0 p hstar (cycNext hr0 e)) (yOfH hr0 p hstar e)
          have horth : dot2 (u e) d = 0 := by
            have : dot2 (u e) d = dot2 (u e) (yOfH hr0 p hstar (cycNext hr0 e)) - dot2 (u e) (yOfH hr0 p hstar e) := by
              simp [d, dot2, sub2]; ring
            linarith
          have hpar : dot2 (v e) d = 0 := by
            dsimp only [lenOfH] at hlen0'
            exact (div_eq_zero_iff.mp hlen0').resolve_right (ne_of_gt (hv_sq_pos e))
          have hsq := ne_of_gt (hv_sq_pos e)
          simp only [u, rotCW, dot2] at horth hpar hsq
          have hd1 : d.1 = 0 := by
            have : ((v e).1 * (v e).1 + (v e).2 * (v e).2) * d.1 =
                (v e).1 * ((v e).1 * d.1 + (v e).2 * d.2) + (v e).2 * ((v e).2 * d.1 + -(v e).1 * d.2) := by ring
            rw [hpar, horth] at this
            exact (mul_eq_zero.mp (by linarith)).resolve_left hsq
          have hd2 : d.2 = 0 := by
            have : ((v e).1 * (v e).1 + (v e).2 * (v e).2) * d.2 =
                (v e).2 * ((v e).1 * d.1 + (v e).2 * d.2) - (v e).1 * ((v e).2 * d.1 + -(v e).1 * d.2) := by ring
            rw [hpar, horth] at this
            exact (mul_eq_zero.mp (by linarith)).resolve_left hsq
          apply Prod.ext <;> simp only [d, sub2] at hd1 hd2 <;> linarith
        have hdup : xnew (π (cycNext hr0 e)) = xnew (π e) := by
          rw [hxnew_pi, hxnew_pi, hsame_y]
        have hne_pi : π (cycNext hr0 e) ≠ π e := fun h => cycNext_ne_self (by omega) e (π.injective h)
        obtain ⟨q', x', hq', hpay⟩ := merge_duplicate_unnorm hxnew_eq hne_pi hdup
        exact ⟨q', x', hq', by linarith⟩
      · -- Coordinate hit: some (m, a) with 0 < x (π m) a now has xnew (π m) a = 0 => K' ≤ K!
        obtain ⟨⟨m, a⟩, hma_mem, hma_eq⟩ := Finset.mem_image.mp hc
        obtain ⟨hpos_ma, hgt_ma⟩ := (Finset.mem_filter.mp hma_mem).2
        have hzero_new : xnew (π m) a = 0 := by
          rw [hxnew_coord, ← hma_eq, div_mul_cancel₀ _ (ne_of_gt hgt_ma), sub_self]
        have hcard_le : ∀ j : Fin (r + 1),
            (Finset.univ.filter (fun b : Fin 3 => 0 < xnew j b)).card ≤
            (Finset.univ.filter (fun b : Fin 3 => 0 < x j b)).card := by
          intro j
          refine Finset.card_le_card fun b hb => ?_
          rw [Finset.mem_filter] at hb ⊢
          exact ⟨Finset.mem_univ _, hxnew_supp j b hb.2⟩
        have hcard_lt : (Finset.univ.filter (fun b : Fin 3 => 0 < xnew (π m) b)).card <
            (Finset.univ.filter (fun b : Fin 3 => 0 < x (π m) b)).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb => ?_, fun heq => ?_⟩)
          · rw [Finset.mem_filter] at hb ⊢
            exact ⟨Finset.mem_univ _, hxnew_supp (π m) b hb.2⟩
          · have hmem : a ∈ Finset.univ.filter (fun b : Fin 3 => 0 < x (π m) b) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos_ma⟩
            rw [← heq, Finset.mem_filter] at hmem
            linarith [hmem.2]
        have hsum_lt : (∑ j : Fin (r + 1), (Finset.univ.filter (fun b : Fin 3 => 0 < xnew j b)).card) <
            (∑ j : Fin (r + 1), (Finset.univ.filter (fun b : Fin 3 => 0 < x j b)).card) :=
          Finset.sum_lt_sum (fun j _ => hcard_le j) ⟨π m, Finset.mem_univ _, hcard_lt⟩
        obtain ⟨q', x', hq', hpay⟩ := ih xnew hxnew_eq (by omega)
        exact ⟨q', x', hq', le_trans hpay_ge hpay⟩

/-- **Theorem 1 (Part 1 — 3-Message Optimality for `k = 3`)**:
For EVERY `3`-action cheap-talk game `G` and EVERY finite-message cheap-talk equilibrium
`(σ, x)` over ANY `M ≥ 1`, there exists a `3`-message cheap-talk equilibrium `(σ', x')`
achieving at least as large expected sender payoff. -/
theorem three_message_reduction_k3 {n M : ℕ} (hM : 1 ≤ M) (G : CheapTalkGame n 3)
    (σ : Fin n → Fin M → ℝ) (x : Fin M → Fin 3 → ℝ)
    (heq : IsCheapTalkEq G σ x) :
    ∃ (σ' : Fin n → Fin 3 → ℝ) (x' : Fin 3 → Fin 3 → ℝ),
      IsCheapTalkEq G σ' x' ∧ senderPayoff G σ x ≤ senderPayoff G σ' x' := by
  obtain ⟨hu, hpay⟩ := isCheapTalkEq_to_unnorm heq
  suffices hred : ∀ m : ℕ, 1 ≤ m →
      ∀ (q : Fin m → Fin n → ℝ) (x : Fin m → Fin 3 → ℝ),
        IsUnnormEq G q x →
        ∃ (q' : Fin 3 → Fin n → ℝ) (x' : Fin 3 → Fin 3 → ℝ),
          IsUnnormEq G q' x' ∧ unnormPayoff G q x ≤ unnormPayoff G q' x' by
    obtain ⟨q', x', hq', hge⟩ := hred M hM _ x hu
    obtain ⟨σ', hσ', hpay'⟩ := isUnnormEq_to_cheapTalk (by omega : 1 ≤ 3) hq'
    exact ⟨σ', x', hσ', by linarith⟩
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m ih =>
      intro _ q x hq
      by_cases hle : m + 1 ≤ 3
      · obtain ⟨q', x', hq', heq'⟩ := unnormEq_pad (by omega : 1 ≤ m + 1) hle hq
        exact ⟨q', x', hq', le_of_eq heq'.symm⟩
      · have hm3 : 3 ≤ m := by omega
        obtain ⟨q₁, x₁, hq₁, hge₁⟩ := reduce_by_one_k3 hm3 q x hq
        obtain ⟨q', x', hq', hge'⟩ := ih (by omega) q₁ x₁ hq₁
        exact ⟨q', x', hq', le_trans hge₁ hge'⟩

/-! ### Theorem 1 (Part 2 — 4-State Tightness for `k = 3`) -/

/-- Explicit 4-state, 3-action, uniform-prior integer-payoff tightness game (`research.md` §4.2). -/
def tightnessGameK3 : CheapTalkGame 4 3 where
  μ := fun _ => (1 : ℝ) / 4
  uS := ![![10, 0, 0], ![0, 10, 12], ![0, 0, 10], ![0, 0, 10]]
  uR := ![![10, 0, 0], ![0, 10, 0], ![1, 0, 0], ![0, 0, 1]]
  μ_nonneg := fun _ => by norm_num
  μ_sum := by rw [Fin.sum_univ_four]; norm_num

/-- **Theorem 1 (Part 2 — Tightness of `|M| ≤ 3` for `k = 3`)**:
In the explicit `4`-state, `3`-action uniform-prior integer-payoff game `tightnessGameK3`:
1. An explicit `3`-message cheap-talk equilibrium achieves expected sender payoff `55 / 6`.
2. Every cheap-talk equilibrium using `M ≤ 2` messages achieves payoff `≤ 5` (`5 < 55 / 6`). -/
theorem tightness_k3_four_states :
    (∃ (σ : Fin 4 → Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ),
      IsCheapTalkEq tightnessGameK3 σ x ∧ senderPayoff tightnessGameK3 σ x = 55 / 6) ∧
    (∀ (M : ℕ) (_ : M ≤ 2) (σ : Fin 4 → Fin M → ℝ) (x : Fin M → Fin 3 → ℝ),
      IsCheapTalkEq tightnessGameK3 σ x → senderPayoff tightnessGameK3 σ x ≤ 5) := by
  constructor
  · -- Part 1: Explicit 3-message equilibrium achieving 55 / 6
    let σ : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]]
    let x : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![1 / 6, 0, 5 / 6]]
    refine ⟨σ, x, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro ω m; fin_cases ω <;> fin_cases m <;> norm_num [σ]
    · intro ω; fin_cases ω <;> simp [Fin.sum_univ_three, σ]
    · intro m a; fin_cases m <;> fin_cases a <;> norm_num [x]
    · intro m; fin_cases m <;> norm_num [Fin.sum_univ_three, x]
    · intro ω m m' hpos
      fin_cases ω <;> fin_cases m <;> fin_cases m' <;>
        simp [σ, x, tightnessGameK3, Fin.sum_univ_three] at hpos ⊢ <;>
        norm_num
    · intro m a a' hpos
      fin_cases m <;> fin_cases a <;> fin_cases a' <;>
        simp [σ, x, tightnessGameK3, Fin.sum_univ_four] at hpos ⊢ <;>
        norm_num
    · simp only [senderPayoff, Fin.sum_univ_four, Fin.sum_univ_three, tightnessGameK3, σ, x]
      norm_num
  · -- Part 2: Every M ≤ 2 equilibrium has payoff ≤ 5
    intro M hM σ x heq
    have hcases : M = 0 ∨ M = 1 ∨ M = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exfalso
      have h := heq.σ_sum 0
      simp at h
    · -- M = 1 (babbling)
      have hσ : ∀ ω : Fin 4, σ ω 0 = 1 := fun ω => by simpa using heq.σ_sum ω
      have hx1 : x 0 1 = 0 := by
        by_contra hne
        have hpos : 0 < x 0 1 := lt_of_le_of_ne (heq.x_nonneg 0 1) (Ne.symm hne)
        have hob := heq.receiverOb 0 1 0 hpos
        simp [Fin.sum_univ_four, tightnessGameK3, hσ] at hob
        linarith
      have hx2 : x 0 2 = 0 := by
        by_contra hne
        have hpos : 0 < x 0 2 := lt_of_le_of_ne (heq.x_nonneg 0 2) (Ne.symm hne)
        have hob := heq.receiverOb 0 2 0 hpos
        simp [Fin.sum_univ_four, tightnessGameK3, hσ] at hob
        linarith
      have hx0 : x 0 0 = 1 := by
        have hs := heq.x_sum 0; rw [Fin.sum_univ_three] at hs; linarith
      simp only [senderPayoff, Fin.sum_univ_four, Fin.sum_univ_one, Fin.sum_univ_three,
        tightnessGameK3, hσ, hx0, hx1, hx2]
      norm_num
    · -- M = 2
      have hσ_sum : ∀ ω : Fin 4, σ ω 0 + σ ω 1 = 1 := fun ω => by
        simpa [Fin.sum_univ_two] using heq.σ_sum ω
      have hx_sum : ∀ m : Fin 2, x m 0 + x m 1 + x m 2 = 1 := fun m => by
        simpa [Fin.sum_univ_three] using heq.x_sum m
      have hob_a2 : ∀ m : Fin 2, 0 < x m 2 →
          10 * σ 0 m + σ 2 m ≤ σ 3 m ∧ 10 * σ 1 m ≤ σ 3 m := by
        intro m hpos
        have h0 := heq.receiverOb m 2 0 hpos
        have h1 := heq.receiverOb m 2 1 hpos
        simp [Fin.sum_univ_four, tightnessGameK3] at h0 h1
        constructor <;> linarith
      -- Subcase: if both x 0 2 = 0 and x 1 2 = 0, payoff ≤ 5 directly!
      by_cases hboth0 : x 0 2 = 0 ∧ x 1 2 = 0
      · have hbound : ∀ (ω : Fin 4) (m : Fin 2), ∑ a, tightnessGameK3.uS ω a * x m a ≤
            if ω.val < 2 then 10 else 0 := by
          intro ω m
          have hnn0 := heq.x_nonneg m 0
          have hnn1 := heq.x_nonneg m 1
          have hnn2 := heq.x_nonneg m 2
          have hsm := hx_sum m
          fin_cases ω <;> fin_cases m <;>
            simp [Fin.sum_univ_three, tightnessGameK3, hboth0.1, hboth0.2] at hnn0 hnn1 hnn2 hsm ⊢ <;>
            linarith
        have hpay : senderPayoff tightnessGameK3 σ x ≤
            ∑ ω : Fin 4, ∑ m : Fin 2, (1 / 4 : ℝ) * σ ω m * (if ω.val < 2 then 10 else 0) := by
          refine Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun m _ => ?_
          dsimp only [tightnessGameK3]
          exact mul_le_mul_of_nonneg_left (hbound ω m) (mul_nonneg (by norm_num) (heq.σ_nonneg ω m))
        have hcalc : (∑ ω : Fin 4, ∑ m : Fin 2, (1 / 4 : ℝ) * σ ω m * (if ω.val < 2 then 10 else 0)) = 5 := by
          simp only [Fin.sum_univ_four, Fin.sum_univ_two]
          have h0 := hσ_sum 0; have h1 := hσ_sum 1; norm_num; linarith
        linarith
      · -- At least one message m₁ has x m₁ 2 > 0; derive a contradiction!
        exfalso
        have hcontra : ∀ (m₀ m₁ : Fin 2), m₀ ≠ m₁ → 0 < x m₁ 2 → False := by
          intro m₀ m₁ hne hpos1
          have hσ_pair : ∀ ω : Fin 4, σ ω m₀ + σ ω m₁ = 1 := by
            intro ω
            fin_cases m₀ <;> fin_cases m₁
            · exact absurd rfl hne
            · exact hσ_sum ω
            · have h := hσ_sum ω; dsimp only; simp only [Fin.mk_one, Fin.mk_zero]; linarith
            · exact absurd rfl hne
          obtain ⟨hR0, hR1⟩ := hob_a2 m₁ hpos1
          by_cases hpos0 : 0 < x m₀ 2
          · obtain ⟨hR0', _⟩ := hob_a2 m₀ hpos0
            linarith [hσ_pair 0, hσ_pair 2, hσ_pair 3]
          · have hx02 : x m₀ 2 = 0 := le_antisymm (not_lt.mp hpos0) (heq.x_nonneg m₀ 2)
            have hσ3_le : σ 3 m₁ ≤ 1 := by linarith [hσ_pair 3, heq.σ_nonneg 3 m₀]
            have hσ0_pos : 0 < σ 0 m₀ := by linarith [hσ_pair 0, heq.σ_nonneg 2 m₁]
            have hσ1_pos : 0 < σ 1 m₀ := by linarith [hσ_pair 1]
            have hic0 := heq.senderIC 0 m₀ m₁ hσ0_pos
            have hic1 := heq.senderIC 1 m₀ m₁ hσ1_pos
            simp [Fin.sum_univ_three, tightnessGameK3] at hic0 hic1
            linarith [hx_sum m₀, hx_sum m₁]
        by_cases h0 : 0 < x 0 2
        · exact hcontra 1 0 (by decide) h0
        · have hx0 : x 0 2 = 0 := le_antisymm (not_lt.mp h0) (heq.x_nonneg 0 2)
          have h1 : 0 < x 1 2 := lt_of_le_of_ne (heq.x_nonneg 1 2) fun h => hboth0 ⟨hx0, h.symm⟩
          exact hcontra 0 1 (by decide) h1

/-! ## Section 4: Theorem 2 — Exact LP1/LP2 Decoupling Characterization for `k = 3` -/

/-- State sender-difference vector `c_ω = (u_S(ω, 0) - u_S(ω, 2), u_S(ω, 1) - u_S(ω, 2)) ∈ ℝ²`. -/
def cVec {n : ℕ} (G : CheapTalkGame n 3) (ω : Fin n) : ℝ × ℝ :=
  (G.uS ω 0 - G.uS ω 2, G.uS ω 1 - G.uS ω 2)

/-- Sorted distinct-ray configuration of the nonzero sender-difference vectors `{c_ω : c_ω ≠ 0}`. -/
structure RayConfig {n : ℕ} (G : CheapTalkGame n 3) where
  D : ℕ
  hD_le : D ≤ n
  rays : Fin D → ℝ × ℝ
  rays_ne : ∀ d, rays d ≠ (0, 0)
  rays_sorted : ∀ d₁ d₂ : Fin D, d₁ < d₂ → rayLT (rays d₁) (rays d₂)
  ray_index : ∀ ω : Fin n, cVec G ω ≠ (0, 0) → Fin D
  ray_spec : ∀ (ω : Fin n) (h : cVec G ω ≠ (0, 0)), sameRay2 (cVec G ω) (rays (ray_index ω h))

private lemma sameRay2_refl {u : ℝ × ℝ} (hu : u ≠ (0, 0)) : sameRay2 u u :=
  ⟨hu, hu, Iff.rfl, cross2_self u⟩

private lemma sameRay2_symm {u v : ℝ × ℝ} (h : sameRay2 u v) : sameRay2 v u :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [cross2_swap, h.2.2.2, neg_zero]⟩

private lemma sameRay2_trans {u v w : ℝ × ℝ} (h1 : sameRay2 u v) (h2 : sameRay2 v w) :
    sameRay2 u w := by
  obtain ⟨t1, ht1, heq1⟩ := (sameRay2_iff_exists_pos h1.1 h1.2.1).mp h1
  obtain ⟨t2, ht2, heq2⟩ := (sameRay2_iff_exists_pos h2.1 h2.2.1).mp h2
  refine (sameRay2_iff_exists_pos h1.1 h2.2.1).mpr ⟨t2 * t1, mul_pos ht2 ht1, ?_⟩
  rw [heq2, heq1]
  apply Prod.ext <;> simp [smul2] <;> ring

private lemma rayLT_of_sameRay2_left {u u' v : ℝ × ℝ} (hs : sameRay2 u u') (hlt : rayLT u v) :
    rayLT u' v := by
  obtain ⟨t, ht, rfl⟩ := (sameRay2_iff_exists_pos hs.1 hs.2.1).mp hs
  rcases hlt with ⟨hu, hnv⟩ | ⟨hiff, hcr⟩
  · exact Or.inl ⟨hs.2.2.1.mp hu, hnv⟩
  · refine Or.inr ⟨hs.2.2.1.symm.trans hiff, ?_⟩
    have : cross2 (smul2 t u) v = t * cross2 u v := by simp [cross2, smul2]; ring
    rw [this]; exact mul_pos ht hcr

private lemma rayLT_of_sameRay2_right {u v v' : ℝ × ℝ} (hs : sameRay2 v v') (hlt : rayLT u v) :
    rayLT u v' := by
  obtain ⟨t, ht, rfl⟩ := (sameRay2_iff_exists_pos hs.1 hs.2.1).mp hs
  rcases hlt with ⟨hu, hnv⟩ | ⟨hiff, hcr⟩
  · exact Or.inl ⟨hu, fun h => hnv (hs.2.2.1.mpr h)⟩
  · refine Or.inr ⟨hiff.trans hs.2.2.1, ?_⟩
    have : cross2 u (smul2 t v) = t * cross2 u v := by simp [cross2, smul2]; ring
    rw [this]; exact mul_pos ht hcr

private lemma exists_rayConfig {n : ℕ} (G : CheapTalkGame n 3) : Nonempty (RayConfig G) := by
  classical
  -- Group nonzero states by sameRay2 equivalence classes
  let eqClass : Fin n → Finset (Fin n) := fun ω =>
    Finset.univ.filter (fun ω' => sameRay2 (cVec G ω) (cVec G ω'))
  let nzStates : Finset (Fin n) := Finset.univ.filter (fun ω => cVec G ω ≠ (0, 0))
  let classes : Finset (Finset (Fin n)) := nzStates.image eqClass
  let D := classes.card
  have hD_le : D ≤ n := by
    calc classes.card ≤ nzStates.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Fintype.card_fin n
  let eC : Fin D ≃ {C // C ∈ classes} := (Fintype.equivFinOfCardEq (Fintype.card_coe classes)).symm
  have hC_ne : ∀ d : Fin D, (eC d).1.Nonempty := by
    intro d
    obtain ⟨ω, hω_nz, hω_eq⟩ := Finset.mem_image.mp (eC d).2
    refine ⟨ω, ?_⟩
    rw [← hω_eq, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, sameRay2_refl (Finset.mem_filter.mp hω_nz).2⟩
  let rawRays : Fin D → ℝ × ℝ := fun d => cVec G (hC_ne d).choose
  have hraw_ne : ∀ d : Fin D, rawRays d ≠ (0, 0) := by
    intro d
    obtain ⟨ω, _, hω_eq⟩ := Finset.mem_image.mp (eC d).2
    set x0 := (hC_ne d).choose
    have hmem : x0 ∈ (eC d).1 := (hC_ne d).choose_spec
    rw [← hω_eq, Finset.mem_filter] at hmem
    exact hmem.2.2.1
  have hraw_dist : ∀ d₁ d₂ : Fin D, d₁ ≠ d₂ → ¬sameRay2 (rawRays d₁) (rawRays d₂) := by
    intro d₁ d₂ hne hsr
    apply hne
    apply eC.injective
    apply Subtype.ext
    obtain ⟨ω₁, _, hω₁⟩ := Finset.mem_image.mp (eC d₁).2
    obtain ⟨ω₂, _, hω₂⟩ := Finset.mem_image.mp (eC d₂).2
    set x1 := (hC_ne d₁).choose
    set x2 := (hC_ne d₂).choose
    have h1 : x1 ∈ (eC d₁).1 := (hC_ne d₁).choose_spec
    have h2 : x2 ∈ (eC d₂).1 := (hC_ne d₂).choose_spec
    rw [← hω₁, Finset.mem_filter] at h1
    rw [← hω₂, Finset.mem_filter] at h2
    have h12 : sameRay2 (cVec G ω₁) (cVec G ω₂) :=
      sameRay2_trans h1.2 (sameRay2_trans hsr (sameRay2_symm h2.2))
    rw [← hω₁, ← hω₂]
    ext ω'
    simp only [eqClass, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => sameRay2_trans (sameRay2_symm h12) h, fun h => sameRay2_trans h12 h⟩
  obtain ⟨π, hπ⟩ := exists_sorted_equiv rayLT rayLT_irrefl (fun _ _ => rayLT_asymm) rawRays
    (fun i j k => rayLT_trans (hraw_ne i) (hraw_ne j) (hraw_ne k))
    (fun i j hij => by
      rcases rayLT_trichotomy (hraw_ne i) (hraw_ne j) with h | h | h
      · exact Or.inl h
      · exact absurd h (hraw_dist i j hij)
      · exact Or.inr h)
  have hex_idx : ∀ (ω : Fin n), cVec G ω ≠ (0, 0) → ∃ d : Fin D, sameRay2 (cVec G ω) (rawRays (π d)) := by
    intro ω hω
    have hmem : eqClass ω ∈ classes := Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩, rfl⟩
    let d₀ : Fin D := eC.symm ⟨eqClass ω, hmem⟩
    refine ⟨π.symm d₀, ?_⟩
    rw [π.apply_symm_apply]
    have heq : (eC d₀).1 = eqClass ω := by simp [d₀]
    set x0 := (hC_ne d₀).choose
    have hch : x0 ∈ (eC d₀).1 := (hC_ne d₀).choose_spec
    rw [heq, Finset.mem_filter] at hch
    exact hch.2
  exact ⟨⟨D, hD_le, fun d => rawRays (π d), fun d => hraw_ne (π d), hπ,
    fun ω h => (hex_idx ω h).choose, fun ω h => (hex_idx ω h).choose_spec⟩⟩

/-- Canonical sorted ray configuration for a 3-action cheap-talk game `G`. -/
def rayConfig {n : ℕ} (G : CheapTalkGame n 3) : RayConfig G :=
  Classical.choice (exists_rayConfig G)

/-- Counterclockwise cyclic order starting at base ray `r₀ ≠ 0`. -/
private def cycOrderFrom (r₀ u v : ℝ × ℝ) : Prop :=
  (sameRay2 r₀ u ∧ ¬sameRay2 r₀ v) ∨
  (¬sameRay2 r₀ u ∧ ¬sameRay2 r₀ v ∧
    ((rayLT r₀ u ∧ rayLT u v) ∨ (rayLT r₀ u ∧ rayLT v r₀) ∨ (rayLT u v ∧ rayLT v r₀)))

private lemma cycOrderFrom_irrefl (r₀ u : ℝ × ℝ) : ¬cycOrderFrom r₀ u u := by
  rintro (⟨h1, h2⟩ | ⟨_, _, ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h, _⟩⟩)
  · exact h2 h1
  · exact rayLT_irrefl u h
  · exact rayLT_asymm h1 h2
  · exact rayLT_irrefl u h

private lemma cycOrderFrom_asymm {r₀ u v : ℝ × ℝ} (hr₀ : r₀ ≠ (0, 0))
    (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) (h : cycOrderFrom r₀ u v) : ¬cycOrderFrom r₀ v u := by
  rintro h2
  rcases h with ⟨hu0, hnv0⟩ | ⟨hnu0, hnv0, ⟨hru, huv⟩ | ⟨hru, hvr⟩ | ⟨huv, hvr⟩⟩
  · rcases h2 with ⟨hv0, _⟩ | ⟨_, hnu0, _⟩
    · exact hnv0 hv0
    · exact hnu0 hu0
  · rcases h2 with ⟨hv0, _⟩ | ⟨_, _, ⟨_, hvu⟩ | ⟨hrv, hur⟩ | ⟨hvu, hur⟩⟩
    · exact hnv0 hv0
    · exact rayLT_asymm huv hvu
    · exact rayLT_asymm hru hur
    · exact rayLT_asymm huv hvu
  · rcases h2 with ⟨hv0, _⟩ | ⟨_, _, ⟨hrv, _⟩ | ⟨hrv, _⟩ | ⟨_, hur⟩⟩
    · exact hnv0 hv0
    · exact rayLT_asymm hvr hrv
    · exact rayLT_asymm hvr hrv
    · exact rayLT_asymm hru hur
  · rcases h2 with ⟨hv0, _⟩ | ⟨_, _, ⟨hrv, _⟩ | ⟨hrv, _⟩ | ⟨hvu, _⟩⟩
    · exact hnv0 hv0
    · exact rayLT_asymm hvr hrv
    · exact rayLT_asymm hvr hrv
    · exact rayLT_asymm huv hvu

private lemma cycOrderFrom_trans {r₀ u v w : ℝ × ℝ} (hr₀ : r₀ ≠ (0, 0))
    (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) (hw : w ≠ (0, 0))
    (h1 : cycOrderFrom r₀ u v) (h2 : cycOrderFrom r₀ v w) : cycOrderFrom r₀ u w := by
  rcases h1 with ⟨hu0, hnv0⟩ | ⟨hnu0, hnv0, h1'⟩
  · rcases h2 with ⟨hv0, _⟩ | ⟨_, hnw0, _⟩
    · exact absurd hv0 hnv0
    · exact Or.inl ⟨hu0, hnw0⟩
  · rcases h2 with ⟨hv0, _⟩ | ⟨_, hnw0, h2'⟩
    · exact absurd hv0 hnv0
    · refine Or.inr ⟨hnu0, hnw0, ?_⟩
      rcases h1' with ⟨hru, huv⟩ | ⟨hru, hvr⟩ | ⟨huv, hvr⟩
      · rcases h2' with ⟨_, hvw⟩ | ⟨_, hwr⟩ | ⟨hvw, hwr⟩
        · exact Or.inl ⟨hru, rayLT_trans hu hv hw huv hvw⟩
        · exact Or.inr (Or.inl ⟨hru, hwr⟩)
        · exact Or.inr (Or.inl ⟨hru, hwr⟩)
      · rcases h2' with ⟨hrv, _⟩ | ⟨hrv, _⟩ | ⟨_, hwr⟩
        · exact absurd hrv (rayLT_asymm hvr)
        · exact absurd hrv (rayLT_asymm hvr)
        · exact Or.inr (Or.inl ⟨hru, hwr⟩)
      · rcases h2' with ⟨hrv, _⟩ | ⟨hrv, _⟩ | ⟨hvw, hwr⟩
        · exact absurd hrv (rayLT_asymm hvr)
        · exact absurd hrv (rayLT_asymm hvr)
        · exact Or.inr (Or.inr ⟨rayLT_trans hu hv hw huv hvw, hwr⟩)

private lemma cycOrderFrom_trichotomy {r₀ u v : ℝ × ℝ} (hr₀ : r₀ ≠ (0, 0))
    (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) :
    cycOrderFrom r₀ u v ∨ sameRay2 u v ∨ cycOrderFrom r₀ v u := by
  by_cases hu0 : sameRay2 r₀ u
  · by_cases hv0 : sameRay2 r₀ v
    · exact Or.inr (Or.inl (sameRay2_trans (sameRay2_symm hu0) hv0))
    · exact Or.inl (Or.inl ⟨hu0, hv0⟩)
  · by_cases hv0 : sameRay2 r₀ v
    · exact Or.inr (Or.inr (Or.inl ⟨hv0, hu0⟩))
    · rcases rayLT_trichotomy hr₀ hu with hru | hsr | hur
      · rcases rayLT_trichotomy hr₀ hv with hrv | hsr' | hvr
        · rcases rayLT_trichotomy hu hv with huv | hsr'' | hvu
          · exact Or.inl (Or.inr ⟨hu0, hv0, Or.inl ⟨hru, huv⟩⟩)
          · exact Or.inr (Or.inl hsr'')
          · exact Or.inr (Or.inr (Or.inr ⟨hv0, hu0, Or.inl ⟨hrv, hvu⟩⟩))
        · exact absurd hsr' hv0
        · exact Or.inl (Or.inr ⟨hu0, hv0, Or.inr (Or.inl ⟨hru, hvr⟩)⟩)
      · exact absurd hsr hu0
      · rcases rayLT_trichotomy hr₀ hv with hrv | hsr' | hvr
        · exact Or.inr (Or.inr (Or.inr ⟨hv0, hu0, Or.inr (Or.inl ⟨hrv, hur⟩)⟩))
        · exact absurd hsr' hv0
        · rcases rayLT_trichotomy hu hv with huv | hsr'' | hvu
          · exact Or.inl (Or.inr ⟨hu0, hv0, Or.inr (Or.inr ⟨huv, hvr⟩)⟩)
          · exact Or.inr (Or.inl hsr'')
          · exact Or.inr (Or.inr (Or.inr ⟨hv0, hu0, Or.inr (Or.inr ⟨hvu, hur⟩)⟩))

/-- Cyclic slot index in `{0, ..., 2*D - 1}` of a nonzero vector `v` relative to `rc : RayConfig G`
(when `D ≥ 1`): even slot `2*d` if `v` shares ray `d`, else odd slot `2*k - 1` (or `2*D - 1`
if `v` precedes `rays 0`). -/
private def raySlot {n : ℕ} {G : CheapTalkGame n 3} (rc : RayConfig G) (hD : 0 < rc.D)
    (v : ℝ × ℝ) : Fin (2 * rc.D) := by
  classical
  exact if h : ∃ d : Fin rc.D, sameRay2 v (rc.rays d) then
    ⟨2 * h.choose.val, by omega⟩
  else
    let k := (Finset.univ.filter (fun d : Fin rc.D => rayLT (rc.rays d) v)).card
    if hk : k = 0 then ⟨2 * rc.D - 1, by omega⟩
    else ⟨2 * k - 1, by
      have hle : k ≤ rc.D := by
        calc k ≤ (Finset.univ : Finset (Fin rc.D)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = rc.D := Fintype.card_fin rc.D
      omega⟩

private lemma raySlot_spec {n : ℕ} {G : CheapTalkGame n 3} (rc : RayConfig G) (hD : 0 < rc.D)
    {v : ℝ × ℝ} (hv : v ≠ (0, 0)) (d : Fin rc.D) :
    let r₀ := rc.rays ⟨0, hD⟩
    (sameRay2 v (rc.rays d) ↔ (raySlot rc hD v).val = 2 * d.val) ∧
    (cycOrderFrom r₀ (rc.rays d) v ↔ 2 * d.val < (raySlot rc hD v).val) ∧
    (cycOrderFrom r₀ v (rc.rays d) ↔ (raySlot rc hD v).val < 2 * d.val) := by
  classical
  set r₀ := rc.rays ⟨0, hD⟩
  have hr₀ : r₀ ≠ (0, 0) := rc.rays_ne ⟨0, hD⟩
  have hrd_ne : rc.rays d ≠ (0, 0) := rc.rays_ne d
  have hord_d : ∀ d₁ d₂ : Fin rc.D, d₁ < d₂ → cycOrderFrom r₀ (rc.rays d₁) (rc.rays d₂) := by
    intro d₁ d₂ hlt
    by_cases h0 : d₁.val = 0
    · have hd1 : d₁ = ⟨0, hD⟩ := Fin.ext h0
      subst hd1
      refine Or.inl ⟨sameRay2_refl hr₀, fun hsr => ?_⟩
      exact rayLT_asymm (rc.rays_sorted ⟨0, hD⟩ d₂ hlt)
        (rayLT_of_sameRay2_right (sameRay2_symm hsr) (rc.rays_sorted ⟨0, hD⟩ d₂ hlt) |> fun _ => by
          have := rayLT_of_sameRay2_right (sameRay2_symm hsr) (rc.rays_sorted ⟨0, hD⟩ d₂ hlt)
          exact absurd this (rayLT_irrefl _))
    · have h0lt : (⟨0, hD⟩ : Fin rc.D) < d₁ := by simp only [Fin.lt_def]; omega
      have h0lt2 : (⟨0, hD⟩ : Fin rc.D) < d₂ := lt_trans h0lt hlt
      have hns1 : ¬sameRay2 r₀ (rc.rays d₁) := fun hsr =>
        rayLT_irrefl r₀ (rayLT_of_sameRay2_right (sameRay2_symm hsr) (rc.rays_sorted _ _ h0lt))
      have hns2 : ¬sameRay2 r₀ (rc.rays d₂) := fun hsr =>
        rayLT_irrefl r₀ (rayLT_of_sameRay2_right (sameRay2_symm hsr) (rc.rays_sorted _ _ h0lt2))
      exact Or.inr ⟨hns1, hns2, Or.inl ⟨rc.rays_sorted _ _ h0lt, rc.rays_sorted _ _ hlt⟩⟩
  -- Prove exact relation between slot value and d
  by_cases hex : ∃ d' : Fin rc.D, sameRay2 v (rc.rays d')
  · have hsl : (raySlot rc hD v).val = 2 * hex.choose.val := by
      simp only [raySlot, dif_pos hex]
    have hch : sameRay2 v (rc.rays hex.choose) := hex.choose_spec
    have huniq : ∀ d' : Fin rc.D, sameRay2 v (rc.rays d') ↔ d' = hex.choose := by
      intro d'
      constructor
      · intro hsr
        by_contra hne
        have hsr' := sameRay2_trans (sameRay2_symm hsr) hch
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact rayLT_irrefl _ (rayLT_of_sameRay2_right (sameRay2_symm hsr') (rc.rays_sorted d' hex.choose hlt))
        · exact rayLT_irrefl _ (rayLT_of_sameRay2_left (sameRay2_symm hsr') (rc.rays_sorted hex.choose d' hgt))
      · rintro rfl; exact hch
    refine ⟨?_, ?_, ?_⟩
    · rw [hsl, huniq d]
      constructor
      · rintro rfl; rfl
      · intro h; exact Fin.ext (by omega)
    · rw [hsl]
      constructor
      · intro hc
        by_contra hle; push Not at hle
        have hd_ge : hex.choose ≤ d := by simp only [Fin.le_def]; omega
        rcases eq_or_lt_of_le hd_ge with heq | hlt
        · rw [heq] at hch
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · exact h2 (sameRay2_trans h1 (sameRay2_symm hch))
          · rcases h3 with ⟨_, hlt'⟩ | ⟨h1', h2'⟩ | ⟨hlt', _⟩
            · exact rayLT_irrefl _ (rayLT_of_sameRay2_right hch hlt')
            · exact rayLT_asymm h1' (rayLT_of_sameRay2_left hch h2')
            · exact rayLT_irrefl _ (rayLT_of_sameRay2_right hch hlt')
        · have hc' : cycOrderFrom r₀ (rc.rays hex.choose) (rc.rays d) := hord_d _ _ hlt
          -- Transport hc' along sameRay2_symm hch to get cycOrderFrom r₀ v (rc.rays d)
          have htr : cycOrderFrom r₀ v (rc.rays d) := by
            rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
            · exact Or.inl ⟨sameRay2_trans h1 (sameRay2_symm hch), h2⟩
            · refine Or.inr ⟨fun h => h1 (sameRay2_trans h hch), h2, ?_⟩
              rcases h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact Or.inl ⟨rayLT_of_sameRay2_right (sameRay2_symm hch) ha,
                  rayLT_of_sameRay2_left (sameRay2_symm hch) hb⟩
              · exact Or.inr (Or.inl ⟨rayLT_of_sameRay2_right (sameRay2_symm hch) ha, hb⟩)
              · exact Or.inr (Or.inr ⟨rayLT_of_sameRay2_left (sameRay2_symm hch) ha, hb⟩)
          exact cycOrderFrom_asymm hr₀ hrd_ne hv hc htr
      · intro hlt
        have hd_lt : d < hex.choose := by simp only [Fin.lt_def]; omega
        have hc' := hord_d d hex.choose hd_lt
        rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h1, fun h => h2 (sameRay2_trans h hch)⟩
        · refine Or.inr ⟨h1, fun h => h2 (sameRay2_trans h hch), ?_⟩
          rcases h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨ha, rayLT_of_sameRay2_right (sameRay2_symm hch) hb⟩
          · exact Or.inr (Or.inl ⟨ha, rayLT_of_sameRay2_left (sameRay2_symm hch) hb⟩)
          · exact Or.inr (Or.inr ⟨rayLT_of_sameRay2_right (sameRay2_symm hch) ha,
              rayLT_of_sameRay2_left (sameRay2_symm hch) hb⟩)
    · rw [hsl]
      constructor
      · intro hc
        by_contra hle; push Not at hle
        have hd_le : d ≤ hex.choose := by simp only [Fin.le_def]; omega
        rcases eq_or_lt_of_le hd_le with heq | hlt
        · subst heq
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · exact h2 (sameRay2_trans h1 hch)
          · rcases h3 with ⟨_, hlt'⟩ | ⟨h1', h2'⟩ | ⟨hlt', _⟩
            · exact rayLT_irrefl _ (rayLT_of_sameRay2_left hch hlt')
            · exact rayLT_asymm (rayLT_of_sameRay2_right hch h1') h2'
            · exact rayLT_irrefl _ (rayLT_of_sameRay2_left hch hlt')
        · have hc' := hord_d d hex.choose hlt
          have htr : cycOrderFrom r₀ (rc.rays d) v := by
            rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
            · exact Or.inl ⟨h1, fun h => h2 (sameRay2_trans h hch)⟩
            · refine Or.inr ⟨h1, fun h => h2 (sameRay2_symm (sameRay2_symm (sameRay2_trans h hch))), ?_⟩
              rcases h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact Or.inl ⟨ha, rayLT_of_sameRay2_right (sameRay2_symm hch) hb⟩
              · exact Or.inr (Or.inl ⟨ha, rayLT_of_sameRay2_left (sameRay2_symm hch) hb⟩)
              · exact Or.inr (Or.inr ⟨rayLT_of_sameRay2_right (sameRay2_symm hch) ha,
                  rayLT_of_sameRay2_left (sameRay2_symm hch) hb⟩)
          exact cycOrderFrom_asymm hr₀ hv hrd_ne hc htr
      · intro hlt
        have hd_gt : hex.choose < d := by simp only [Fin.lt_def]; omega
        have hc' := hord_d hex.choose d hd_gt
        rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨sameRay2_trans h1 (sameRay2_symm hch), h2⟩
        · refine Or.inr ⟨fun h => h1 (sameRay2_trans h hch), h2, ?_⟩
          rcases h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨rayLT_of_sameRay2_right (sameRay2_symm hch) ha,
              rayLT_of_sameRay2_left (sameRay2_symm hch) hb⟩
          · exact Or.inr (Or.inl ⟨rayLT_of_sameRay2_right (sameRay2_symm hch) ha, hb⟩)
          · exact Or.inr (Or.inr ⟨rayLT_of_sameRay2_left (sameRay2_symm hch) ha, hb⟩)
  · -- v does NOT match any ray: slot is odd!
    let S := Finset.univ.filter (fun d' : Fin rc.D => rayLT (rc.rays d') v)
    let k := S.card
    have hnot_sr : ∀ d' : Fin rc.D, ¬sameRay2 v (rc.rays d') := fun d' h => hex ⟨d', h⟩
    have hns0 : ¬sameRay2 r₀ v := fun h => hnot_sr ⟨0, hD⟩ (sameRay2_symm h)
    -- S is a downward-closed prefix of Fin rc.D, so d' ∈ S ↔ d'.val < k!
    have hS_down : ∀ d₁ d₂ : Fin rc.D, d₁ < d₂ → d₂ ∈ S → d₁ ∈ S := by
      intro d₁ d₂ hlt h2
      rw [Finset.mem_filter] at h2 ⊢
      exact ⟨Finset.mem_univ _, rayLT_trans (rc.rays_ne d₁) (rc.rays_ne d₂) hv (rc.rays_sorted d₁ d₂ hlt) h2.2⟩
    have hS_eq_Iio : S = Finset.univ.filter (fun d' : Fin rc.D => d'.val < k) := by
      -- Standard prefix cardinality argument on Fin rc.D
      have hcard_lt : (Finset.univ.filter (fun d' : Fin rc.D => d'.val < k)).card = k := by
        have hk_le : k ≤ rc.D := by
          calc k ≤ (Finset.univ : Finset (Fin rc.D)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = rc.D := Fintype.card_fin rc.D
        let emb : Fin k → Fin rc.D := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩
        have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
        have himg : Finset.univ.filter (fun d' : Fin rc.D => d'.val < k) =
            (Finset.univ : Finset (Fin k)).image emb := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
          constructor
          · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
          · rintro ⟨i, rfl⟩; exact i.isLt
        rw [himg, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
      by_cases hsub : S ⊆ Finset.univ.filter (fun d' : Fin rc.D => d'.val < k)
      · exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lt])
      · exfalso
        rw [Finset.not_subset] at hsub
        obtain ⟨dmax, hdmax_in, hdmax_not⟩ := hsub
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hdmax_not
        have hsup : Finset.univ.filter (fun d' : Fin rc.D => d'.val ≤ dmax.val) ⊆ S := by
          intro d' hd'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd'
          rcases eq_or_lt_of_le hd' with heq | hlt
          · rwa [show d' = dmax from Fin.ext heq]
          · exact hS_down d' dmax hlt hdmax_in
        have hcard_ge : dmax.val + 1 ≤ k := by
          have hc1 : (Finset.univ.filter (fun d' : Fin rc.D => d'.val ≤ dmax.val)).card = dmax.val + 1 := by
            let emb2 : Fin (dmax.val + 1) → Fin rc.D := fun i => ⟨i.val, lt_of_lt_of_le i.isLt dmax.isLt⟩
            have hemb2_inj : Function.Injective emb2 := fun a b h => Fin.ext (by simpa [emb2] using congrArg Fin.val h)
            have himg : Finset.univ.filter (fun d' : Fin rc.D => d'.val ≤ dmax.val) =
                (Finset.univ : Finset (Fin (dmax.val + 1))).image emb2 := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb2]
              constructor
              · intro hx; exact ⟨⟨x.val, Nat.lt_succ_of_le hx⟩, Fin.ext rfl⟩
              · rintro ⟨i, rfl⟩; exact Nat.lt_succ_iff.mp i.isLt
            rw [himg, Finset.card_image_of_injective _ hemb2_inj, Finset.card_univ, Fintype.card_fin]
          rw [← hc1]; exact Finset.card_le_card hsup
        omega
    have hmem_S_iff : ∀ d' : Fin rc.D, rayLT (rc.rays d') v ↔ d'.val < k := by
      intro d'
      have := Finset.ext_iff.mp hS_eq_Iio d'
      simpa [S] using this
    by_cases hk0 : k = 0
    · -- v precedes rays 0: slot = 2*D - 1 (largest slot, so EVERY rays d < v in cycOrderFrom r₀!)
      have hsl : (raySlot rc hD v).val = 2 * rc.D - 1 := by
        simp only [raySlot, dif_neg hex, show (Finset.univ.filter (fun d' : Fin rc.D => rayLT (rc.rays d') v)).card = k from rfl, dif_pos hk0]
      have hvr0 : rayLT v r₀ := by
        rcases rayLT_trichotomy hv hr₀ with h | h | h
        · exact h
        · exact absurd (sameRay2_symm h) hns0
        · exfalso; have := (hmem_S_iff ⟨0, hD⟩).mp h; omega
      have hlt_all : cycOrderFrom r₀ (rc.rays d) v := by
        by_cases hd0 : d.val = 0
        · rw [show d = ⟨0, hD⟩ from Fin.ext hd0]
          exact Or.inl ⟨sameRay2_refl hr₀, hns0⟩
        · have h0lt : (⟨0, hD⟩ : Fin rc.D) < d := by simp only [Fin.lt_def]; omega
          have hnsd : ¬sameRay2 r₀ (rc.rays d) := fun hsr =>
            rayLT_irrefl r₀ (rayLT_of_sameRay2_right (sameRay2_symm hsr) (rc.rays_sorted _ _ h0lt))
          exact Or.inr ⟨hnsd, hns0, Or.inr (Or.inl ⟨rc.rays_sorted _ _ h0lt, hvr0⟩)⟩
      refine ⟨⟨fun h => absurd h (hnot_sr d), fun h => by rw [hsl] at h; omega⟩, ?_, ?_⟩
      · constructor
        · intro _; rw [hsl]; have := d.isLt; omega
        · intro _; exact hlt_all
      · constructor
        · intro hc; exact absurd hc (cycOrderFrom_asymm hr₀ hrd_ne hv hlt_all)
        · intro h; rw [hsl] at h; have := d.isLt; omega
    · -- k > 0: rayLT r₀ v holds, slot = 2*k - 1!
      have hsl : (raySlot rc hD v).val = 2 * k - 1 := by
        simp only [raySlot, dif_neg hex, show (Finset.univ.filter (fun d' : Fin rc.D => rayLT (rc.rays d') v)).card = k from rfl, dif_neg hk0]
      have hr0v : rayLT r₀ v := (hmem_S_iff ⟨0, hD⟩).mpr (show (0 : ℕ) < k by omega)
      refine ⟨⟨fun h => absurd h (hnot_sr d), fun h => by rw [hsl] at h; omega⟩, ?_, ?_⟩
      · rw [hsl]
        constructor
        · intro hc
          by_cases hd0 : d.val = 0
          · omega
          · have hlt_v : rayLT (rc.rays d) v := by
              have h0lt : (⟨0, hD⟩ : Fin rc.D) < d := by simp only [Fin.lt_def]; omega
              have hnsd : ¬sameRay2 r₀ (rc.rays d) := fun hsr =>
                rayLT_irrefl r₀ (rayLT_of_sameRay2_right (sameRay2_symm hsr) (rc.rays_sorted _ _ h0lt))
              rcases hc with ⟨h1, _⟩ | ⟨_, _, ⟨_, hlt⟩ | ⟨_, hvr⟩ | ⟨_, hvr⟩⟩
              · exact absurd h1 hnsd
              · exact hlt
              · exact absurd hvr (rayLT_asymm hr0v)
              · exact absurd hvr (rayLT_asymm hr0v)
            have := (hmem_S_iff d).mp hlt_v; omega
        · intro hlt
          by_cases hd0 : d.val = 0
          · rw [show d = ⟨0, hD⟩ from Fin.ext hd0]; exact Or.inl ⟨sameRay2_refl hr₀, hns0⟩
          · have h0lt : (⟨0, hD⟩ : Fin rc.D) < d := by simp only [Fin.lt_def]; omega
            have hnsd : ¬sameRay2 r₀ (rc.rays d) := fun hsr =>
              rayLT_irrefl r₀ (rayLT_of_sameRay2_right (sameRay2_symm hsr) (rc.rays_sorted _ _ h0lt))
            exact Or.inr ⟨hnsd, hns0, Or.inl ⟨rc.rays_sorted _ _ h0lt, (hmem_S_iff d).mpr (by omega)⟩⟩
      · rw [hsl]
        constructor
        · intro hc
          by_cases hd0 : d.val = 0
          · exfalso
            rw [show d = ⟨0, hD⟩ from Fin.ext hd0] at hc
            exact cycOrderFrom_asymm hr₀ hr₀ hv (Or.inl ⟨sameRay2_refl hr₀, hns0⟩) hc
          · have h0lt : (⟨0, hD⟩ : Fin rc.D) < d := by simp only [Fin.lt_def]; omega
            have hnsd : ¬sameRay2 r₀ (rc.rays d) := fun hsr =>
              rayLT_irrefl r₀ (rayLT_of_sameRay2_right (sameRay2_symm hsr) (rc.rays_sorted _ _ h0lt))
            have hvd : rayLT v (rc.rays d) := by
              rcases hc with ⟨h1, _⟩ | ⟨_, _, ⟨_, hlt⟩ | ⟨_, hdr⟩ | ⟨_, hdr⟩⟩
              · exact absurd h1 hns0
              · exact hlt
              · exact absurd hdr (rayLT_asymm (rc.rays_sorted _ _ h0lt))
              · exact absurd hdr (rayLT_asymm (rc.rays_sorted _ _ h0lt))
            have hnot_in : ¬(d.val < k) := fun h => rayLT_asymm ((hmem_S_iff d).mpr h) hvd
            omega
        · intro hlt
          have hnot_lt : ¬rayLT (rc.rays d) v := fun h => by have := (hmem_S_iff d).mp h; omega
          have hvd : rayLT v (rc.rays d) := by
            rcases rayLT_trichotomy hv hrd_ne with h | h | h
            · exact h
            · exact absurd h (hnot_sr d)
            · exact absurd h hnot_lt
          have hd0 : d.val ≠ 0 := by omega
          have h0lt : (⟨0, hD⟩ : Fin rc.D) < d := by simp only [Fin.lt_def]; omega
          have hnsd : ¬sameRay2 r₀ (rc.rays d) := fun hsr =>
            rayLT_irrefl r₀ (rayLT_of_sameRay2_right (sameRay2_symm hsr) (rc.rays_sorted _ _ h0lt))
          exact Or.inr ⟨hns0, hnsd, Or.inl ⟨hr0v, hvd⟩⟩

private lemma raySlot_mono {n : ℕ} {G : CheapTalkGame n 3} (rc : RayConfig G) (hD : 0 < rc.D)
    {u v : ℝ × ℝ} (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0))
    (h : cycOrderFrom (rc.rays ⟨0, hD⟩) u v) :
    (raySlot rc hD u).val ≤ (raySlot rc hD v).val := by
  by_contra hgt; push Not at hgt
  set su := (raySlot rc hD u).val
  set sv := (raySlot rc hD v).val
  set r₀ := rc.rays ⟨0, hD⟩
  have hr₀ := rc.rays_ne ⟨0, hD⟩
  -- Since sv < su, there is an even number 2*d with sv ≤ 2*d ≤ su and at least one inequality strict!
  -- Specifically: if sv is even (sv = 2*d), then 2*d = sv < su, so sameRay2 v (rays d) ∧ cycOrderFrom r₀ (rays d) u!
  -- If sv is odd (sv = 2*d + 1), then since sv < su < 2*D, d + 1 < D and sv < 2*(d+1) ≤ su!
  by_cases hpar : sv % 2 = 0
  · let d : Fin rc.D := ⟨sv / 2, by have := (raySlot rc hD v).isLt; omega⟩
    have h2d : 2 * d.val = sv := by simp only [d]; omega
    have hspec_v := raySlot_spec rc hD hv d
    have hspec_u := raySlot_spec rc hD hu d
    have hsr : sameRay2 v (rc.rays d) := hspec_v.1.mpr h2d.symm
    have hdu : cycOrderFrom r₀ (rc.rays d) u := hspec_u.2.1.mpr (by omega)
    have hvu : cycOrderFrom r₀ v u := by
      rcases hdu with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨sameRay2_trans h1 (sameRay2_symm hsr), h2⟩
      · refine Or.inr ⟨fun ha => h1 (sameRay2_trans ha hsr), h2, ?_⟩
        rcases h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨rayLT_of_sameRay2_right (sameRay2_symm hsr) ha,
            rayLT_of_sameRay2_left (sameRay2_symm hsr) hb⟩
        · exact Or.inr (Or.inl ⟨rayLT_of_sameRay2_right (sameRay2_symm hsr) ha, hb⟩)
        · exact Or.inr (Or.inr ⟨rayLT_of_sameRay2_left (sameRay2_symm hsr) ha, hb⟩)
    exact cycOrderFrom_asymm hr₀ hu hv h hvu
  · have hsu_lt : su < 2 * rc.D := (raySlot rc hD u).isLt
    let d : Fin rc.D := ⟨sv / 2 + 1, by omega⟩
    have h2d_gt : sv < 2 * d.val := by simp only [d]; omega
    have h2d_le : 2 * d.val ≤ su := by simp only [d]; omega
    have hspec_v := raySlot_spec rc hD hv d
    have hspec_u := raySlot_spec rc hD hu d
    have hvd : cycOrderFrom r₀ v (rc.rays d) := hspec_v.2.2.mpr h2d_gt
    rcases eq_or_lt_of_le h2d_le with heq | hlt
    · have hsr : sameRay2 u (rc.rays d) := hspec_u.1.mpr heq.symm
      have hvu : cycOrderFrom r₀ v u := by
        rcases hvd with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h1, fun ha => h2 (sameRay2_trans ha hsr)⟩
        · refine Or.inr ⟨h1, fun ha => h2 (sameRay2_trans ha hsr), ?_⟩
          rcases h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨ha, rayLT_of_sameRay2_right (sameRay2_symm hsr) hb⟩
          · exact Or.inr (Or.inl ⟨ha, rayLT_of_sameRay2_left (sameRay2_symm hsr) hb⟩)
          · exact Or.inr (Or.inr ⟨rayLT_of_sameRay2_right (sameRay2_symm hsr) ha,
              rayLT_of_sameRay2_left (sameRay2_symm hsr) hb⟩)
      exact cycOrderFrom_asymm hr₀ hu hv h hvu
    · have hdu : cycOrderFrom r₀ (rc.rays d) u := hspec_u.2.1.mpr hlt
      have hvu : cycOrderFrom r₀ v u := cycOrderFrom_trans hr₀ hv (rc.rays_ne d) hu hvd hdu
      exact cycOrderFrom_asymm hr₀ hu hv h hvu

/-- Helper: if `cross2 u v > 0` and `cross2 v w > 0`, then `v` lies strictly between `u` and `w`
in `cycOrderFrom r₀`. -/
private lemma cycOrderFrom_between_of_cross2 {r₀ u v w : ℝ × ℝ}
    (hr₀ : r₀ ≠ (0, 0)) (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) (hw : w ≠ (0, 0))
    (huv : 0 < cross2 u v) (hvw : 0 < cross2 v w) :
    (cycOrderFrom r₀ u w → cycOrderFrom r₀ u v ∧ cycOrderFrom r₀ v w) ∧
    (cycOrderFrom r₀ w u → cycOrderFrom r₀ u v ∨ cycOrderFrom r₀ v w) := by
  have hbet := rayLT_between_of_cross2 hu hv hw huv hvw
  have hns_uv : ¬sameRay2 u v := fun h => by linarith [h.2.2.2]
  have hns_vw : ¬sameRay2 v w := fun h => by linarith [h.2.2.2]
  -- Helper: check all 3 positions of r₀ relative to (u, v, w)
  constructor
  · intro huw
    rcases cycOrderFrom_trichotomy hr₀ hu hv with h1 | h1 | h1
    · rcases cycOrderFrom_trichotomy hr₀ hv hw with h2 | h2 | h2
      · exact ⟨h1, h2⟩
      · exact absurd h2 hns_vw
      · exfalso
        -- u < w < v in cycOrderFrom r₀ contradicts rayLT_between_of_cross2!
        rcases rayLT_trichotomy hu hw with hlt | hsr | hgt
        · obtain ⟨huv', hvw'⟩ := hbet.1 hlt
          rcases h2 with ⟨hw0, _⟩ | ⟨hnw0, hnv0, ⟨_, hwv⟩ | ⟨hrw, hvr⟩ | ⟨hwv, hvr⟩⟩
          · rcases huw with ⟨_, hn⟩ | ⟨_, hn, _⟩ <;> exact hn hw0
          · exact rayLT_asymm hvw' hwv
          · -- rayLT r₀ w, rayLT v r₀, rayLT u v, huw : cycOrderFrom r₀ u w
            -- From huw + rayLT r₀ w: either u = r₀ (then rayLT r₀ v contradicts hvr) or rayLT r₀ u (then rayLT r₀ v contradicts hvr)!
            rcases huw with ⟨hu0, _⟩ | ⟨_, _, ⟨hru, _⟩ | ⟨hru, _⟩ | ⟨_, hwr⟩⟩
            · exact rayLT_asymm (rayLT_of_sameRay2_left (sameRay2_symm hu0) huv') hvr
            · exact rayLT_asymm (rayLT_trans hr₀ hu hv hru huv') hvr
            · exact rayLT_asymm (rayLT_trans hr₀ hu hv hru huv') hvr
            · exact rayLT_asymm hrw hwr
          · exact rayLT_asymm hvw' hwv
        · -- u and w are sameRay2, contradicting cycOrderFrom r₀ u w!
          rcases huw with ⟨h1', h2'⟩ | ⟨h1', h2', ⟨_, hlt'⟩ | ⟨h1'', h2''⟩ | ⟨hlt', _⟩⟩
          · exact h2' (sameRay2_trans h1' hsr)
          · exact rayLT_irrefl _ (rayLT_of_sameRay2_right (sameRay2_symm hsr) hlt')
          · exact rayLT_asymm h1'' (rayLT_of_sameRay2_left (sameRay2_symm hsr) h2'')
          · exact rayLT_irrefl _ (rayLT_of_sameRay2_right (sameRay2_symm hsr) hlt')
        · -- rayLT w u: since cycOrderFrom r₀ u w, we must have r₀ ≤ u and w < r₀!
          have hwr : rayLT w r₀ := by
            rcases huw with ⟨hu0, hnw0⟩ | ⟨_, _, ⟨hru, huw'⟩ | ⟨_, hwr⟩ | ⟨huw', _⟩⟩
            · exact rayLT_of_sameRay2_right (sameRay2_symm hu0) hgt
            · exact absurd huw' (rayLT_asymm hgt)
            · exact hwr
            · exact absurd huw' (rayLT_asymm hgt)
          have hru_le : sameRay2 r₀ u ∨ rayLT r₀ u := by
            rcases huw with ⟨hu0, _⟩ | ⟨_, _, ⟨hru, _⟩ | ⟨hru, _⟩ | ⟨huw', _⟩⟩
            · exact Or.inl hu0
            · exact Or.inr hru
            · exact Or.inr hru
            · exact absurd huw' (rayLT_asymm hgt)
          -- From h2 (cycOrderFrom r₀ w v) and rayLT w r₀: must have rayLT w v ∧ rayLT v r₀!
          have hwv_vr : rayLT w v ∧ rayLT v r₀ := by
            rcases h2 with ⟨hw0, _⟩ | ⟨_, _, ⟨hrw, _⟩ | ⟨hrw, _⟩ | ⟨hwv, hvr⟩⟩
            · exact absurd (rayLT_of_sameRay2_left (sameRay2_symm hw0) hwr) (rayLT_irrefl _)
            · exact absurd hrw (rayLT_asymm hwr)
            · exact absurd hrw (rayLT_asymm hwr)
            · exact ⟨hwv, hvr⟩
          -- From hbet.2 hgt: rayLT u v ∨ rayLT v w!
          rcases hbet.2 hgt with huv' | hvw'
          · rcases hru_le with hu0 | hru
            · exact rayLT_asymm (rayLT_of_sameRay2_left (sameRay2_symm hu0) huv') hwv_vr.2
            · exact rayLT_asymm (rayLT_trans hr₀ hu hv hru huv') hwv_vr.2
          · exact rayLT_asymm hwv_vr.1 hvw'
    · exact absurd h1 hns_uv
    · exfalso
      -- v < u < w in cycOrderFrom r₀
      have hvw_c : cycOrderFrom r₀ v w := cycOrderFrom_trans hr₀ hv hu hw h1 huw
      rcases rayLT_trichotomy hu hw with hlt | hsr | hgt
      · obtain ⟨huv', _⟩ := hbet.1 hlt
        -- h1 : cycOrderFrom r₀ v u with rayLT u v: must have r₀ ≤ v and u < r₀!
        have hur : rayLT u r₀ := by
          rcases h1 with ⟨hv0, _⟩ | ⟨_, _, ⟨_, hvu⟩ | ⟨_, hur⟩ | ⟨hvu, _⟩⟩
          · exact rayLT_of_sameRay2_right (sameRay2_symm hv0) huv'
          · exact absurd hvu (rayLT_asymm huv')
          · exact hur
          · exact absurd hvu (rayLT_asymm huv')
        -- Since u < r₀ and cycOrderFrom r₀ u w: must have rayLT u w ∧ rayLT w r₀!
        -- Wait: huw + hur forces rayLT u w ∧ rayLT w r₀, and h1 gives r₀ ≤ v!
        -- Then rayLT v w contradicts hbet.1 hlt (wait: rayLT v w holds, and w < r₀ ≤ v -> contradiction!)
        have hwr : rayLT w r₀ := by
          rcases huw with ⟨hu0, _⟩ | ⟨_, _, ⟨hru, _⟩ | ⟨hru, _⟩ | ⟨_, hwr⟩⟩
          · exact absurd (rayLT_of_sameRay2_left (sameRay2_symm hu0) hur) (rayLT_irrefl _)
          · exact absurd hru (rayLT_asymm hur)
          · exact absurd hru (rayLT_asymm hur)
          · exact hwr
        have hrv_le : sameRay2 r₀ v ∨ rayLT r₀ v := by
          rcases h1 with ⟨hv0, _⟩ | ⟨_, _, ⟨_, hvu⟩ | ⟨hrv, _⟩ | ⟨hvu, _⟩⟩
          · exact Or.inl hv0
          · exact absurd hvu (rayLT_asymm huv')
          · exact Or.inr hrv
          · exact absurd hvu (rayLT_asymm huv')
        obtain ⟨_, hvw'⟩ := hbet.1 hlt
        rcases hrv_le with hv0 | hrv
        · exact rayLT_asymm (rayLT_of_sameRay2_left (sameRay2_symm hv0) hvw') hwr
        · exact rayLT_asymm (rayLT_trans hr₀ hv hw hrv hvw') hwr
      · rcases huw with ⟨h1', h2'⟩ | ⟨h1', h2', ⟨_, hlt'⟩ | ⟨h1'', h2''⟩ | ⟨hlt', _⟩⟩
        · exact h2' (sameRay2_trans h1' hsr)
        · exact rayLT_irrefl _ (rayLT_of_sameRay2_right (sameRay2_symm hsr) hlt')
        · exact rayLT_asymm h1'' (rayLT_of_sameRay2_left (sameRay2_symm hsr) h2'')
        · exact rayLT_irrefl _ (rayLT_of_sameRay2_right (sameRay2_symm hsr) hlt')
      · -- rayLT w u, cycOrderFrom r₀ v u, cycOrderFrom r₀ u w => w < r₀ ≤ v < u!
        -- Wait: from huw and rayLT w u: w < r₀ and r₀ ≤ u;
        -- from h1 (v < u in cycOrderFrom r₀) and r₀ ≤ u: either v = r₀ or r₀ < v < u!
        have hwr : rayLT w r₀ := by
          rcases huw with ⟨hu0, _⟩ | ⟨_, _, ⟨_, huw'⟩ | ⟨_, hwr⟩ | ⟨huw', _⟩⟩
          · exact rayLT_of_sameRay2_right (sameRay2_symm hu0) hgt
          · exact absurd huw' (rayLT_asymm hgt)
          · exact hwr
          · exact absurd huw' (rayLT_asymm hgt)
        have hru : rayLT r₀ u := by
          rcases h1 with ⟨_, hnu0⟩ | ⟨_, hnu0, _⟩
          · rcases huw with ⟨hu0, _⟩ | ⟨_, _, ⟨hru, _⟩ | ⟨hru, _⟩ | ⟨huw', _⟩⟩
            · exact absurd hu0 hnu0
            · exact hru
            · exact hru
            · exact absurd huw' (rayLT_asymm hgt)
          · rcases huw with ⟨hu0, _⟩ | ⟨_, _, ⟨hru, _⟩ | ⟨hru, _⟩ | ⟨huw', _⟩⟩
            · exact absurd hu0 hnu0
            · exact hru
            · exact hru
            · exact absurd huw' (rayLT_asymm hgt)
        have hvu_rv : rayLT v u ∧ (sameRay2 r₀ v ∨ rayLT r₀ v) := by
          rcases h1 with ⟨hv0, _⟩ | ⟨_, _, ⟨hrv, hvu⟩ | ⟨_, hur⟩ | ⟨_, hur⟩⟩
          · exact ⟨rayLT_of_sameRay2_left hv0 hru, Or.inl hv0⟩
          · exact ⟨hvu, Or.inr hrv⟩
          · exact absurd hur (rayLT_asymm hru)
          · exact absurd hur (rayLT_asymm hru)
        rcases hbet.2 hgt with huv' | hvw'
        · exact rayLT_asymm hvu_rv.1 huv'
        · rcases hvu_rv.2 with hv0 | hrv
          · exact rayLT_asymm (rayLT_of_sameRay2_left (sameRay2_symm hv0) hvw') hwr
          · exact rayLT_asymm (rayLT_trans hr₀ hv hw hrv hvw') hwr
  · intro hwu
    -- By trichotomy on (u, v) and (v, w): if neither cycOrderFrom r₀ u v nor cycOrderFrom r₀ v w,
    -- then v < u and w < v, so w < v < u in cycOrderFrom r₀!
    by_contra hneither; push Not at hneither
    have hvu : cycOrderFrom r₀ v u := by
      rcases cycOrderFrom_trichotomy hr₀ hu hv with h | h | h
      · exact absurd h hneither.1
      · exact absurd h hns_uv
      · exact h
    have hwv : cycOrderFrom r₀ w v := by
      rcases cycOrderFrom_trichotomy hr₀ hv hw with h | h | h
      · exact absurd h hneither.2
      · exact absurd h hns_vw
      · exact h
    -- Now w < v < u in cycOrderFrom r₀, contradicting rayLT_between_of_cross2!
    rcases rayLT_trichotomy hu hw with hlt | hsr | hgt
    · -- rayLT u w, while w < v < u in cycOrderFrom r₀ => r₀ ≤ w, u < r₀!
      obtain ⟨huv', hvw'⟩ := hbet.1 hlt
      have hur : rayLT u r₀ := by
        rcases hwu with ⟨hw0, _⟩ | ⟨_, _, ⟨_, hwu'⟩ | ⟨_, hur⟩ | ⟨hwu', _⟩⟩
        · exact rayLT_of_sameRay2_right (sameRay2_symm hw0) hlt
        · exact absurd hwu' (rayLT_asymm hlt)
        · exact hur
        · exact absurd hwu' (rayLT_asymm hlt)
      have hrw_le : sameRay2 r₀ w ∨ rayLT r₀ w := by
        rcases hwu with ⟨hw0, _⟩ | ⟨_, _, ⟨hrw, _⟩ | ⟨hrw, _⟩ | ⟨hwu', _⟩⟩
        · exact Or.inl hw0
        · exact Or.inr hrw
        · exact Or.inr hrw
        · exact absurd hwu' (rayLT_asymm hlt)
      -- Since w < v < u and u < r₀ and r₀ ≤ w: either r₀ < v (contradicts v < w? wait: w < v!)
      -- Actually: if v < r₀ then rayLT v u (contradicts huv'!),
      -- if r₀ ≤ v then rayLT w v (contradicts hvw'!)!
      rcases cycOrderFrom_trichotomy hr₀ hr₀ hv with hrv | hsr0 | hvr
      · -- cycOrderFrom r₀ r₀ v (i.e. ¬sameRay2 r₀ v)
        rcases rayLT_trichotomy hr₀ hv with hr_v | hsr0' | hv_r
        · -- rayLT r₀ v: since w < v in cycOrderFrom r₀ and r₀ ≤ w: rayLT w v! Contradicts hvw'!
          have hwv' : rayLT w v := by
            rcases hwv with ⟨hw0, _⟩ | ⟨_, _, ⟨_, hwv'⟩ | ⟨_, hvr'⟩ | ⟨_, hvr'⟩⟩
            · exact rayLT_of_sameRay2_left hw0 hr_v
            · exact hwv'
            · exact absurd hvr' (rayLT_asymm hr_v)
            · exact absurd hvr' (rayLT_asymm hr_v)
          exact rayLT_asymm hwv' hvw'
        · exact absurd hsr0' (by rcases hrv with ⟨_, hn⟩ | ⟨_, hn, _⟩ <;> exact hn)
        · -- rayLT v r₀: since v < u in cycOrderFrom r₀ and u < r₀: rayLT v u! Contradicts huv'!
          have hvu' : rayLT v u := by
            rcases hvu with ⟨hv0, _⟩ | ⟨_, _, ⟨hrv', _⟩ | ⟨hrv', _⟩ | ⟨hvu', _⟩⟩
            · exact absurd (rayLT_of_sameRay2_left (sameRay2_symm hv0) hv_r) (rayLT_irrefl _)
            · exact absurd hrv' (rayLT_asymm hv_r)
            · exact absurd hrv' (rayLT_asymm hv_r)
            · exact hvu'
          exact rayLT_asymm hvu' huv'
      · -- v = r₀: impossible since hwv : cycOrderFrom r₀ w v!
        rcases hwv with ⟨_, hn⟩ | ⟨_, hn, _⟩ <;> exact hn hsr0
      · -- cycOrderFrom r₀ v r₀: impossible!
        rcases hvr with ⟨_, hn⟩ | ⟨_, hn, _⟩ <;> exact hn (sameRay2_refl hr₀)
    · rcases hwu with ⟨h1', h2'⟩ | ⟨h1', h2', ⟨_, hlt'⟩ | ⟨h1'', h2''⟩ | ⟨hlt', _⟩⟩
      · exact h2' (sameRay2_trans h1' (sameRay2_symm hsr))
      · exact rayLT_irrefl _ (rayLT_of_sameRay2_right hsr hlt')
      · exact rayLT_asymm h1'' (rayLT_of_sameRay2_left hsr h2'')
      · exact rayLT_irrefl _ (rayLT_of_sameRay2_right hsr hlt')
    · -- rayLT w u, while w < v < u in cycOrderFrom r₀!
      -- Either both w, u ≥ r₀ (so r₀ ≤ w < v < u) or both w, u < r₀ (so w < v < u < r₀)!
      -- In BOTH cases, rayLT w v ∧ rayLT v u, contradicting hbet.2 hgt (rayLT u v ∨ rayLT v w)!
      have hboth : rayLT w v ∧ rayLT v u := by
        rcases hwv with ⟨hw0, hnv0⟩ | ⟨_, _, ⟨hrw, hwv'⟩ | ⟨hrw, hvr⟩ | ⟨hwv', hvr⟩⟩
        · have hru : rayLT r₀ u := rayLT_of_sameRay2_left (sameRay2_symm hw0) hgt
          rcases hvu with ⟨hv0, _⟩ | ⟨_, _, ⟨hrv, hvu'⟩ | ⟨_, hur⟩ | ⟨_, hur⟩⟩
          · exact absurd hv0 hnv0
          · exact ⟨rayLT_of_sameRay2_left hw0 hrv, hvu'⟩
          · exact absurd hur (rayLT_asymm hru)
          · exact absurd hur (rayLT_asymm hru)
        · rcases hvu with ⟨hv0, _⟩ | ⟨_, _, ⟨_, hvu'⟩ | ⟨_, hur⟩ | ⟨_, hur⟩⟩
          · exact absurd (rayLT_of_sameRay2_right (sameRay2_symm hv0) (rayLT_trans hr₀ hw hv hrw hwv')) (rayLT_irrefl _)
          · exact ⟨hwv', hvu'⟩
          · exact absurd (rayLT_trans hu hr₀ hw hur hrw) (rayLT_asymm hgt)
          · exact absurd (rayLT_trans hu hr₀ hw hur hrw) (rayLT_asymm hgt)
        · -- rayLT r₀ w ∧ rayLT v r₀: then hvu (v < u) forces u < r₀, contradicting rayLT w u!
          exfalso
          rcases hvu with ⟨hv0, _⟩ | ⟨_, _, ⟨hrv, _⟩ | ⟨hrv, _⟩ | ⟨_, hur⟩⟩
          · exact rayLT_irrefl _ (rayLT_of_sameRay2_left (sameRay2_symm hv0) hvr)
          · exact rayLT_asymm hvr hrv
          · exact rayLT_asymm hvr hrv
          · exact rayLT_asymm (rayLT_trans hu hr₀ hw hur hrw) hgt
        · rcases hvu with ⟨hv0, _⟩ | ⟨_, _, ⟨hrv, _⟩ | ⟨hrv, _⟩ | ⟨hvu', _⟩⟩
          · exact absurd (rayLT_of_sameRay2_left (sameRay2_symm hv0) hvr) (rayLT_irrefl _)
          · exact absurd hrv (rayLT_asymm hvr)
          · exact absurd hrv (rayLT_asymm hvr)
          · exact ⟨hwv', hvu'⟩
      rcases hbet.2 hgt with huv' | hvw'
      · exact rayLT_asymm hboth.2 huv'
      · exact rayLT_asymm hboth.1 hvw'

/-- Allowed-message assignment for `r = 1` (single active message `{0}`). -/
def assignR1 (n : ℕ) : Fin n → Finset (Fin 3) := fun _ => {0}

/-- Allowed-message assignment for `r = 2` given cyclic breakpoints `(b₀, b₁)` (`0 ≤ b₀ ≤ b₁ < 2*D`). -/
def assignR2 {n : ℕ} (G : CheapTalkGame n 3) (hD : 0 < (rayConfig G).D)
    (b₀ b₁ : Fin (2 * (rayConfig G).D)) : Fin n → Finset (Fin 3) := fun ω =>
  if h : cVec G ω = (0, 0) then {0, 1}
  else
    let s := 2 * ((rayConfig G).ray_index ω h).val
    if s = b₀.val ∨ s = b₁.val then {0, 1}
    else if b₀.val < s ∧ s < b₁.val then {1}
    else {0}

/-- Allowed-message assignment for `r = 3` given cyclic breakpoints `(b₀, b₁, b₂)` (`0 ≤ b₀ ≤ b₁ ≤ b₂ < 2*D`). -/
def assignR3 {n : ℕ} (G : CheapTalkGame n 3) (hD : 0 < (rayConfig G).D)
    (b₀ b₁ b₂ : Fin (2 * (rayConfig G).D)) : Fin n → Finset (Fin 3) := fun ω =>
  if h : cVec G ω = (0, 0) then {0, 1, 2}
  else
    let s := 2 * ((rayConfig G).ray_index ω h).val
    if s = b₀.val then {0, 1}
    else if s = b₁.val then {1, 2}
    else if s = b₂.val then {2, 0}
    else if b₀.val < s ∧ s < b₁.val then {1}
    else if b₁.val < s ∧ s < b₂.val then {2}
    else {0}

/-- The complete polynomial-size family of cyclic breakpoint partitions for a `3`-action game `G`. -/
def k3Partitions {n : ℕ} (G : CheapTalkGame n 3) : Finset (Fin n → Finset (Fin 3)) := by
  classical
  exact if hD : 0 < (rayConfig G).D then
    let P1 : Finset (Fin n → Finset (Fin 3)) := {assignR1 n}
    let P2 : Finset (Fin n → Finset (Fin 3)) :=
      ((Finset.univ : Finset (Fin (2 * (rayConfig G).D) × Fin (2 * (rayConfig G).D))).filter
        (fun b => b.1 ≤ b.2)).image (fun b => assignR2 G hD b.1 b.2)
    let P3 : Finset (Fin n → Finset (Fin 3)) :=
      ((Finset.univ : Finset (Fin (2 * (rayConfig G).D) × Fin (2 * (rayConfig G).D) × Fin (2 * (rayConfig G).D))).filter
        (fun b => b.1 ≤ b.2.1 ∧ b.2.1 ≤ b.2.2)).image (fun b => assignR3 G hD b.1 b.2.1 b.2.2)
    P1 ∪ P2 ∪ P3
  else
    {assignR1 n, fun _ => {0, 1}, fun _ => {0, 1, 2}}

/-- All `7^3 = 343` nonempty support triples `S : Fin 3 → Finset (Fin 3)`. -/
def nonemptySupportTriples3 : Finset (Fin 3 → Finset (Fin 3)) :=
  Finset.univ.filter (fun S : Fin 3 → Finset (Fin 3) => ∀ m : Fin 3, (S m).Nonempty)

private lemma card_nonemptySupportTriples3 : nonemptySupportTriples3.card = 343 := by
  have h1 : (Finset.univ.filter (fun s : Finset (Fin 3) => s.Nonempty)).card = 7 := by decide
  have heq : nonemptySupportTriples3 =
      (Fintype.piFinset fun _ : Fin 3 => Finset.univ.filter (fun s : Finset (Fin 3) => s.Nonempty)) := by
    ext S
    simp [nonemptySupportTriples3, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset]
  simp [h1]

/-- Explicit `O(n^3)` upper bound on the total number of decoupled `(LP1, LP2)` subproblems! -/
theorem k3Subproblems_card_le {n : ℕ} (G : CheapTalkGame n 3) :
    (k3Partitions G).card * nonemptySupportTriples3.card ≤
      (1 + (2 * n + 1) ^ 2 + (2 * n + 1) ^ 3) * 343 := by
  classical
  rw [card_nonemptySupportTriples3]
  refine Nat.mul_le_mul_right 343 ?_
  by_cases hD : 0 < (rayConfig G).D
  · simp only [k3Partitions, dif_pos hD]
    set D := (rayConfig G).D
    have hD_le : D ≤ n := (rayConfig G).hD_le
    let P1 : Finset (Fin n → Finset (Fin 3)) := {assignR1 n}
    let P2 : Finset (Fin n → Finset (Fin 3)) :=
      ((Finset.univ : Finset (Fin (2 * D) × Fin (2 * D))).filter
        (fun b => b.1 ≤ b.2)).image (fun b => assignR2 G hD b.1 b.2)
    let P3 : Finset (Fin n → Finset (Fin 3)) :=
      ((Finset.univ : Finset (Fin (2 * D) × Fin (2 * D) × Fin (2 * D))).filter
        (fun b => b.1 ≤ b.2.1 ∧ b.2.1 ≤ b.2.2)).image (fun b => assignR3 G hD b.1 b.2.1 b.2.2)
    change (P1 ∪ P2 ∪ P3).card ≤ _
    have h1 : P1.card ≤ 1 := by simp [P1]
    have h2 : P2.card ≤ (2 * D) ^ 2 := by
      calc P2.card ≤ ((Finset.univ : Finset (Fin (2 * D) × Fin (2 * D))).filter (fun b => b.1 ≤ b.2)).card :=
            Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin (2 * D) × Fin (2 * D))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = (2 * D) * (2 * D) := by simp
        _ = (2 * D) ^ 2 := by ring
    have h3 : P3.card ≤ (2 * D) ^ 3 := by
      calc P3.card ≤ ((Finset.univ : Finset (Fin (2 * D) × Fin (2 * D) × Fin (2 * D))).filter
              (fun b => b.1 ≤ b.2.1 ∧ b.2.1 ≤ b.2.2)).card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin (2 * D) × Fin (2 * D) × Fin (2 * D))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = (2 * D) * ((2 * D) * (2 * D)) := by simp
        _ = (2 * D) ^ 3 := by ring
    have hu1 := Finset.card_union_le (P1 ∪ P2) P3
    have hu2 := Finset.card_union_le P1 P2
    have hsq : (2 * D) ^ 2 ≤ (2 * n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hcb : (2 * D) ^ 3 ≤ (2 * n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  · simp only [k3Partitions, dif_neg hD]
    let f1 : Fin n → Finset (Fin 3) := assignR1 n
    let f2 : Fin n → Finset (Fin 3) := fun _ => {0, 1}
    let f3 : Fin n → Finset (Fin 3) := fun _ => {0, 1, 2}
    change ({f1, f2, f3} : Finset (Fin n → Finset (Fin 3))).card ≤ _
    have hc : ({f1, f2, f3} : Finset (Fin n → Finset (Fin 3))).card ≤ 3 := by
      have h1 := Finset.card_insert_le f1 ({f2, f3} : Finset (Fin n → Finset (Fin 3)))
      have h2 := Finset.card_insert_le f2 ({f3} : Finset (Fin n → Finset (Fin 3)))
      simp at h2
      omega
    have h1 : 1 ≤ (2 * n + 1) ^ 2 := Nat.one_le_pow 2 (2 * n + 1) (by omega)
    have h2 : 1 ≤ (2 * n + 1) ^ 3 := Nat.one_le_pow 3 (2 * n + 1) (by omega)
    omega

/-- Receiver-obedience feasibility LP1 in `q : Fin 3 → Fin n → ℝ` (`3n` nonnegative variables). -/
def LP1Feasible {n : ℕ} (G : CheapTalkGame n 3)
    (A : Fin n → Finset (Fin 3)) (S : Fin 3 → Finset (Fin 3))
    (q : Fin 3 → Fin n → ℝ) : Prop :=
  (∀ m ω, 0 ≤ q m ω) ∧
  (∀ ω, ∑ m, q m ω = G.μ ω) ∧
  (∀ ω m, m ∉ A ω → q m ω = 0) ∧
  (∀ m a a', a ∈ S m → ∑ ω, q m ω * G.uR ω a' ≤ ∑ ω, q m ω * G.uR ω a)

/-- Sender-IC optimization LP2 in `x : Fin 3 → Fin 3 → ℝ` (`9` nonnegative variables). -/
def LP2Feasible {n : ℕ} (G : CheapTalkGame n 3)
    (A : Fin n → Finset (Fin 3)) (S : Fin 3 → Finset (Fin 3))
    (x : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ m a, 0 ≤ x m a) ∧
  (∀ m, ∑ a, x m a = 1) ∧
  (∀ m a, a ∉ S m → x m a = 0) ∧
  (∀ ω m m', m ∈ A ω → m' ∈ A ω →
    ∑ a, G.uS ω a * x m a = ∑ a, G.uS ω a * x m' a) ∧
  (∀ ω m m', m ∈ A ω →
    ∑ a, G.uS ω a * x m' a ≤ ∑ a, G.uS ω a * x m a)

/-- Linear objective of `LP2(G, A, S)` evaluated at a fixed representative `m₀(ω) ∈ A ω`. -/
def lp2Obj {n : ℕ} (G : CheapTalkGame n 3) (A : Fin n → Finset (Fin 3))
    (x : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ ω, G.μ ω * (∑ a, G.uS ω a * x (if h : (A ω).Nonempty then h.choose else 0) a)

private lemma k3Partitions_nonempty {n : ℕ} (G : CheapTalkGame n 3)
    {A : Fin n → Finset (Fin 3)} (hA : A ∈ k3Partitions G) (ω : Fin n) : (A ω).Nonempty := by
  classical
  dsimp only [k3Partitions] at hA
  split_ifs at hA with hD
  · rcases Finset.mem_union.mp hA with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rw [Finset.mem_singleton.mp h1]; exact ⟨0, by simp [assignR1]⟩
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h2
        dsimp only [assignR2]
        split_ifs
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h3
      dsimp only [assignR3]
      split_ifs
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
      · exact ⟨0, by simp⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨0, by simp [assignR1]⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩

/-- Soundness of `(LP1, LP2)`: any feasible `(q, x)` pair yields an exact `3`-message cheap-talk
equilibrium with expected sender payoff literally equal to `lp2Obj G A x`. -/
private lemma lp_decoupling_sound {n : ℕ} (G : CheapTalkGame n 3)
    {A : Fin n → Finset (Fin 3)} (hA : ∀ ω, (A ω).Nonempty)
    {S : Fin 3 → Finset (Fin 3)} {q : Fin 3 → Fin n → ℝ} {x : Fin 3 → Fin 3 → ℝ}
    (h1 : LP1Feasible G A S q) (h2 : LP2Feasible G A S x) :
    ∃ σ : Fin n → Fin 3 → ℝ, IsCheapTalkEq G σ x ∧ senderPayoff G σ x = lp2Obj G A x := by
  have hu : IsUnnormEq G q x := by
    refine ⟨h1.1, h1.2.1, h2.1, h2.2.1, ?_, ?_⟩
    · intro ω m m' hqpos
      have hmA : m ∈ A ω := by
        by_contra hnot
        have h0 := h1.2.2.1 ω m hnot
        linarith
      exact h2.2.2.2.2 ω m m' hmA
    · intro m a a' hxpos
      have haS : a ∈ S m := by
        by_contra hnot
        have h0 := h2.2.2.1 m a hnot
        linarith
      exact h1.2.2.2 m a a' haS
  have hpay : unnormPayoff G q x = lp2Obj G A x := by
    simp only [unnormPayoff, lp2Obj]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hne := hA ω
    rw [dif_pos hne]
    set m₀ := hne.choose
    have hm₀ : m₀ ∈ A ω := hne.choose_spec
    have hterm : ∀ m : Fin 3, q m ω * ∑ a, G.uS ω a * x m a =
        q m ω * ∑ a, G.uS ω a * x m₀ a := by
      intro m
      by_cases hmA : m ∈ A ω
      · rw [h2.2.2.2.1 ω m m₀ hmA hm₀]
      · rw [h1.2.2.1 ω m hmA, zero_mul, zero_mul]
    simp_rw [hterm]
    rw [← Finset.sum_mul, h1.2.1 ω]
  obtain ⟨σ, hσ, hsp⟩ := isUnnormEq_to_cheapTalk (by omega : 1 ≤ 3) hu
  exact ⟨σ, hσ, hsp.trans hpay⟩

private lemma suppOf_simplex3 {z : Fin 3 → ℝ} (hnn : ∀ a, 0 ≤ z a) (hsum : ∑ a, z a = 1) :
    (Finset.univ.filter (fun a : Fin 3 => 0 < z a)).Nonempty := by
  classical
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hz0 : ∀ a : Fin 3, z a = 0 := by
    intro a
    have hnot : a ∉ Finset.univ.filter (fun a : Fin 3 => 0 < z a) := by rw [hempty]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact le_antisymm hnot (hnn a)
  simp [hz0] at hsum

private lemma ray_collinear_of_cross2_zero {u v : ℝ × ℝ} (hu : u ≠ (0, 0)) (hc : cross2 u v = 0) :
    ∃ s : ℝ, v = smul2 s u := by
  simp only [cross2] at hc
  by_cases h1 : u.1 ≠ 0
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · simp only [smul2]; field_simp [h1]
    · simp only [smul2]; rw [div_mul_eq_mul_div, eq_div_iff h1]; linarith
  · push Not at h1
    have h2 : u.2 ≠ 0 := fun h2' => hu (Prod.ext h1 h2')
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · simp only [smul2, h1, mul_zero]
      have : u.2 * v.1 = 0 := by rw [h1] at hc; linarith
      exact (mul_eq_zero.mp this).resolve_left h2
    · simp only [smul2]; field_simp [h2]

/-- Completeness helper for `r = 1` (single active message). -/
private lemma lp_complete_r1 {n : ℕ} (G : CheapTalkGame n 3)
    (q1 : Fin 1 → Fin n → ℝ) (x1 : Fin 1 → Fin 3 → ℝ) (h1 : IsUnnormEq G q1 x1) :
    ∃ A ∈ k3Partitions G, ∃ S ∈ nonemptySupportTriples3,
      ∃ (q' : Fin 3 → Fin n → ℝ) (x' : Fin 3 → Fin 3 → ℝ),
        LP1Feasible G A S q' ∧ LP2Feasible G A S x' ∧ lp2Obj G A x' = unnormPayoff G q1 x1 := by
  classical
  let A := assignR1 n
  have hA_mem : A ∈ k3Partitions G := by
    dsimp only [k3Partitions]
    split_ifs with hD
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    · simp [A]
  let S0 := Finset.univ.filter (fun a : Fin 3 => 0 < x1 0 a)
  let S : Fin 3 → Finset (Fin 3) := fun _ => S0
  have hS_mem : S ∈ nonemptySupportTriples3 := by
    simp only [nonemptySupportTriples3, Finset.mem_filter, Finset.mem_univ, true_and]
    intro _; exact suppOf_simplex3 (h1.x_nonneg 0) (h1.x_sum 0)
  let q' : Fin 3 → Fin n → ℝ := fun m ω => if m = 0 then q1 0 ω else 0
  let x' : Fin 3 → Fin 3 → ℝ := fun _ => x1 0
  refine ⟨A, hA_mem, S, hS_mem, q', x', ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m ω; dsimp only [q']; split_ifs
    · exact h1.q_nonneg 0 ω
    · rfl
  · intro ω; simp only [q', Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simpa using h1.q_sum ω
  · intro ω m hm; dsimp only [A, assignR1] at hm
    have hm0 : m ≠ 0 := by simpa using hm
    simp [q', hm0]
  · intro m a a' ha
    have ha_pos : 0 < x1 0 a := (Finset.mem_filter.mp ha).2
    dsimp only [q']; split_ifs
    · exact h1.receiverOb 0 a a' ha_pos
    · simp
  · intro m a; exact h1.x_nonneg 0 a
  · intro m; exact h1.x_sum 0
  · intro m a ha
    simp only [S, S0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    exact le_antisymm ha (h1.x_nonneg 0 a)
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _; rfl
  · simp only [lp2Obj, unnormPayoff, Fin.sum_univ_one, x']
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hq0 : q1 0 ω = G.μ ω := by simpa using h1.q_sum ω
    rw [hq0]

/-- Completeness helper for `r = 2` (line segment or collapsed point). -/
private lemma lp_complete_r2 {n : ℕ} (G : CheapTalkGame n 3)
    (q2 : Fin 2 → Fin n → ℝ) (x2 : Fin 2 → Fin 3 → ℝ) (h2 : IsUnnormEq G q2 x2) :
    ∃ A ∈ k3Partitions G, ∃ S ∈ nonemptySupportTriples3,
      ∃ (q' : Fin 3 → Fin n → ℝ) (x' : Fin 3 → Fin 3 → ℝ),
        LP1Feasible G A S q' ∧ LP2Feasible G A S x' ∧ lp2Obj G A x' = unnormPayoff G q2 x2 := by
  classical
  by_cases hsame : x2 0 = x2 1
  · obtain ⟨q1, x1, h1, hp1⟩ := merge_duplicate_unnorm h2 (by decide : (0 : Fin 2) ≠ 1) hsame
    obtain ⟨A, hA, S, hS, q', x', hLP1, hLP2, hobj⟩ := lp_complete_r1 G q1 x1 h1
    exact ⟨A, hA, S, hS, q', x', hLP1, hLP2, hobj.trans hp1⟩
  set rc := rayConfig G
  by_cases hD : 0 < rc.D
  · set r₀ := rc.rays ⟨0, hD⟩
    have hr₀ := rc.rays_ne ⟨0, hD⟩
    let dvec := sub2 (fromSimplex3 (x2 1)) (fromSimplex3 (x2 0))
    have hd_ne : dvec ≠ (0, 0) := by
      intro hd0; apply hsame
      rw [← toSimplex3_fromSimplex3 (h2.x_sum 0), ← toSimplex3_fromSimplex3 (h2.x_sum 1)]
      congr 1; apply Prod.ext
      · exact (sub_eq_zero.mp (congrArg Prod.fst hd0)).symm
      · exact (sub_eq_zero.mp (congrArg Prod.snd hd0)).symm
    let vm := rotCW dvec
    let vp := (-dvec.2, dvec.1)
    have hvm_ne : vm ≠ (0, 0) := by
      intro h; apply hd_ne; apply Prod.ext
      · have := congrArg Prod.snd h; simp [vm, rotCW] at this; exact this
      · have := congrArg Prod.fst h; simp [vm, rotCW] at this; exact this
    have hvp_ne : vp ≠ (0, 0) := by
      intro h; apply hd_ne; apply Prod.ext
      · have := congrArg Prod.snd h; simp [vp] at this; exact this
      · have := congrArg Prod.fst h; simp [vp] at this; exact this
    have hns_mp : ¬sameRay2 vm vp := by
      intro hsr
      obtain ⟨t, ht, hteq⟩ := (sameRay2_iff_exists_pos hvm_ne hvp_ne).mp hsr
      have h1 : -dvec.2 = t * dvec.2 := by simpa [vm, vp, rotCW, smul2] using congrArg Prod.fst hteq
      have h2' : dvec.1 = t * (-dvec.1) := by simpa [vm, vp, rotCW, smul2] using congrArg Prod.snd hteq
      apply hd_ne; apply Prod.ext <;> nlinarith
    have hex_orient : ∃ (q2' : Fin 2 → Fin n → ℝ) (x2' : Fin 2 → Fin 3 → ℝ),
        IsUnnormEq G q2' x2' ∧ unnormPayoff G q2' x2' = unnormPayoff G q2 x2 ∧
        let d' := sub2 (fromSimplex3 (x2' 1)) (fromSimplex3 (x2' 0))
        d' ≠ (0, 0) ∧ cycOrderFrom r₀ (rotCW d') (-d'.2, d'.1) := by
      rcases cycOrderFrom_trichotomy hr₀ hvm_ne hvp_ne with hc | hsr | hc
      · exact ⟨q2, x2, h2, rfl, hd_ne, hc⟩
      · exact absurd hsr hns_mp
      · let sw : Fin 2 → Fin 2 := fun m => if m = 0 then 1 else 0
        let q2' : Fin 2 → Fin n → ℝ := fun m => q2 (sw m)
        let x2' : Fin 2 → Fin 3 → ℝ := fun m => x2 (sw m)
        have hsw_eq : IsUnnormEq G q2' x2' := by
          refine ⟨fun m ω => h2.q_nonneg _ ω, fun ω => ?_, fun m a => h2.x_nonneg _ a,
            fun m => h2.x_sum _, fun ω m m' hp => h2.senderIC ω (sw m) (sw m') hp,
            fun m a a' hp => h2.receiverOb (sw m) a a' hp⟩
          have := h2.q_sum ω; simp [Fin.sum_univ_two, q2', sw] at this ⊢; linarith
        have hsw_pay : unnormPayoff G q2' x2' = unnormPayoff G q2 x2 := by
          simp only [unnormPayoff]
          refine Finset.sum_congr rfl fun ω _ => ?_
          simp [Fin.sum_univ_two, q2', x2', sw]; ring
        have hd'_eq : sub2 (fromSimplex3 (x2' 1)) (fromSimplex3 (x2' 0)) = (-dvec.1, -dvec.2) := by
          apply Prod.ext <;> simp [x2', sw, dvec, sub2, fromSimplex3] <;> ring
        refine ⟨q2', x2', hsw_eq, hsw_pay, ?_, ?_⟩
        · rw [hd'_eq]; intro h; apply hd_ne
          apply Prod.ext
          · have := congrArg Prod.fst h; simp at this; exact this
          · have := congrArg Prod.snd h; simp at this; exact this
        · rw [hd'_eq]; simpa [vm, vp, rotCW] using hc
    obtain ⟨q2', x2', h2', hpay2', hd'_ne, hcyc_mp⟩ := hex_orient
    set d' := sub2 (fromSimplex3 (x2' 1)) (fromSimplex3 (x2' 0))
    set vm' := rotCW d'
    set vp' := (-d'.2, d'.1)
    have hvm'_ne : vm' ≠ (0, 0) := by
      intro h; apply hd'_ne; apply Prod.ext
      · have := congrArg Prod.snd h; simp [vm', rotCW] at this; exact this
      · have := congrArg Prod.fst h; simp [vm', rotCW] at this; exact this
    have hvp'_ne : vp' ≠ (0, 0) := by
      intro h; apply hd'_ne; apply Prod.ext
      · have := congrArg Prod.snd h; simp [vp'] at this; exact this
      · have := congrArg Prod.fst h; simp [vp'] at this; exact this
    let b₀ := raySlot rc hD vm'
    let b₁ := raySlot rc hD vp'
    have hb01 : b₀ ≤ b₁ := raySlot_mono rc hD hvm'_ne hvp'_ne hcyc_mp
    let A := assignR2 G hD b₀ b₁
    have hA_mem : A ∈ k3Partitions G := by
      dsimp only [k3Partitions]; rw [dif_pos hD]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(b₀, b₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb01⟩, rfl⟩))
    have hup_opp : upper2 vp' ↔ ¬upper2 vm' := by
      simp only [vp', vm', rotCW, upper2]
      rcases lt_trichotomy d'.1 0 with h1 | h1 | h1
      · constructor
        · intro h; rcases h with h' | ⟨h', _⟩ <;> linarith
        · intro h; exfalso; exact h (Or.inl (by linarith))
      · rcases lt_trichotomy d'.2 0 with h2 | h2 | h2
        · simp [h1]; constructor <;> intro <;> linarith
        · exfalso; exact hd'_ne (Prod.ext h1 h2)
        · simp [h1]; constructor <;> intro <;> linarith
      · constructor
        · intro _ h; rcases h with h' | ⟨h', _⟩ <;> linarith
        · intro _; exact Or.inl h1
    have hsign : ∀ ω : Fin n,
        (∑ a, G.uS ω a * x2' 1 a - ∑ a, G.uS ω a * x2' 0 a = dot2 (cVec G ω) d') ∧
        ((dot2 (cVec G ω) d' = 0 → A ω = {0, 1}) ∧
         (0 < dot2 (cVec G ω) d' → A ω = {1}) ∧
         (dot2 (cVec G ω) d' < 0 → A ω = {0})) := by
      intro ω
      have hdiff : ∑ a, G.uS ω a * x2' 1 a - ∑ a, G.uS ω a * x2' 0 a = dot2 (cVec G ω) d' := by
        rw [dot_uS_simplex3 G ω (x2' 1) (h2'.x_sum 1), dot_uS_simplex3 G ω (x2' 0) (h2'.x_sum 0)]
        simp [cVec, d', dot2, sub2]; ring
      refine ⟨hdiff, ?_⟩
      by_cases h0 : cVec G ω = (0, 0)
      · have hdot0 : dot2 (cVec G ω) d' = 0 := by simp [h0, dot2]
        have hA0 : A ω = {0, 1} := by simp [A, assignR2, h0]
        exact ⟨fun _ => hA0, fun h => by linarith, fun h => by linarith⟩
      · set idx := rc.ray_index ω h0
        have hsr : sameRay2 (cVec G ω) (rc.rays idx) := rc.ray_spec ω h0
        obtain ⟨t, ht, hteq⟩ := (sameRay2_iff_exists_pos h0 (rc.rays_ne idx)).mp hsr
        have hdot_scale : dot2 (rc.rays idx) d' = t * dot2 (cVec G ω) d' := by
          rw [hteq]; simp [dot2, smul2]; ring
        have hcr_m : cross2 vm' (rc.rays idx) = dot2 (rc.rays idx) d' := by
          simp [vm', rotCW, cross2, dot2]; ring
        have hcr_p : cross2 (rc.rays idx) vp' = dot2 (rc.rays idx) d' := by
          simp [vp', cross2, dot2]
        have hspec_m := raySlot_spec rc hD hvm'_ne idx
        have hspec_p := raySlot_spec rc hD hvp'_ne idx
        have hA_def : A ω =
            if 2 * idx.val = b₀.val ∨ 2 * idx.val = b₁.val then {0, 1}
            else if b₀.val < 2 * idx.val ∧ 2 * idx.val < b₁.val then {1}
            else {0} := by
          simp only [A, assignR2, dif_neg h0]; rfl
        refine ⟨?_, ?_, ?_⟩
        · intro hd0
          have hcr0 : cross2 vm' (rc.rays idx) = 0 := by rw [hcr_m, hdot_scale, hd0, mul_zero]
          have hor : sameRay2 vm' (rc.rays idx) ∨ sameRay2 vp' (rc.rays idx) := by
            by_cases hup : upper2 vm' ↔ upper2 (rc.rays idx)
            · exact Or.inl ⟨hvm'_ne, rc.rays_ne idx, hup, hcr0⟩
            · refine Or.inr ⟨hvp'_ne, rc.rays_ne idx, ?_, ?_⟩
              · constructor
                · intro h1; by_contra h2; exact hup ⟨fun hm => absurd (hup_opp.mp h1) (not_not.mpr hm), fun hr => absurd hr h2⟩
                · intro h2; rw [hup_opp]; intro hm; exact hup ⟨fun _ => h2, fun _ => hm⟩
              · rw [cross2_swap, hcr_p, hdot_scale, hd0, mul_zero, neg_zero]
          have heq_s : 2 * idx.val = b₀.val ∨ 2 * idx.val = b₁.val := by
            rcases hor with h | h
            · exact Or.inl (hspec_m.1.mp h).symm
            · exact Or.inr (hspec_p.1.mp h).symm
          rw [hA_def, if_pos heq_s]
        · intro hpos
          have hpos' : 0 < dot2 (rc.rays idx) d' := by rw [hdot_scale]; exact mul_pos ht hpos
          have hbet := (cycOrderFrom_between_of_cross2 hr₀ hvm'_ne (rc.rays_ne idx) hvp'_ne
            (by rw [hcr_m]; exact hpos') (by rw [hcr_p]; exact hpos')).1 hcyc_mp
          have hlt1 : b₀.val < 2 * idx.val := hspec_m.2.2.mp hbet.1
          have hlt2 : 2 * idx.val < b₁.val := hspec_p.2.1.mp hbet.2
          have hnot : ¬(2 * idx.val = b₀.val ∨ 2 * idx.val = b₁.val) := by omega
          rw [hA_def, if_neg hnot, if_pos ⟨hlt1, hlt2⟩]
        · intro hneg
          have hneg' : dot2 (rc.rays idx) d' < 0 := by rw [hdot_scale]; exact mul_neg_of_pos_of_neg ht hneg
          have hbet := (cycOrderFrom_between_of_cross2 hr₀ hvp'_ne (rc.rays_ne idx) hvm'_ne
            (by rw [cross2_swap, hcr_p]; linarith) (by rw [cross2_swap, hcr_m]; linarith)).2 hcyc_mp
          have hout : b₁.val < 2 * idx.val ∨ 2 * idx.val < b₀.val := by
            rcases hbet with h1 | h2
            · exact Or.inl (hspec_p.2.2.mp h1)
            · exact Or.inr (hspec_m.2.1.mp h2)
          have hnot1 : ¬(2 * idx.val = b₀.val ∨ 2 * idx.val = b₁.val) := by omega
          have hnot2 : ¬(b₀.val < 2 * idx.val ∧ 2 * idx.val < b₁.val) := by omega
          rw [hA_def, if_neg hnot1, if_neg hnot2]
    let S : Fin 3 → Finset (Fin 3) := fun m =>
      Finset.univ.filter (fun a : Fin 3 => 0 < (if m = 1 then x2' 1 a else x2' 0 a))
    have hS_mem : S ∈ nonemptySupportTriples3 := by
      simp only [nonemptySupportTriples3, Finset.mem_filter, Finset.mem_univ, true_and]
      intro m; dsimp only [S]; split_ifs
      · exact suppOf_simplex3 (h2'.x_nonneg 1) (h2'.x_sum 1)
      · exact suppOf_simplex3 (h2'.x_nonneg 0) (h2'.x_sum 0)
    let q' : Fin 3 → Fin n → ℝ := fun m ω =>
      if m = 0 then q2' 0 ω else if m = 1 then q2' 1 ω else 0
    let x' : Fin 3 → Fin 3 → ℝ := fun m => if m = 1 then x2' 1 else x2' 0
    have hLP1 : LP1Feasible G A S q' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m ω; dsimp only [q']; split_ifs
        · exact h2'.q_nonneg 0 ω
        · exact h2'.q_nonneg 1 ω
        · rfl
      · intro ω; simp only [Fin.sum_univ_three, q']; norm_num
        simpa [Fin.sum_univ_two] using h2'.q_sum ω
      · intro ω m hm
        dsimp only [q']
        obtain ⟨hdiff, hz, hp, hn⟩ := hsign ω
        split_ifs with hm0 hm1
        · subst hm0
          by_contra hne
          have hqpos : 0 < q2' 0 ω := lt_of_le_of_ne (h2'.q_nonneg 0 ω) (Ne.symm hne)
          have hic := h2'.senderIC ω 0 1 hqpos
          have hdle : dot2 (cVec G ω) d' ≤ 0 := by linarith
          rcases eq_or_lt_of_le hdle with hd0 | hdlt
          · rw [hz hd0] at hm; simp at hm
          · rw [hn hdlt] at hm; simp at hm
        · subst hm1
          by_contra hne
          have hqpos : 0 < q2' 1 ω := lt_of_le_of_ne (h2'.q_nonneg 1 ω) (Ne.symm hne)
          have hic := h2'.senderIC ω 1 0 hqpos
          have hdge : 0 ≤ dot2 (cVec G ω) d' := by linarith
          rcases eq_or_lt_of_le hdge with hd0 | hdgt
          · rw [hz hd0.symm] at hm; simp at hm
          · rw [hp hdgt] at hm; simp at hm
        · rfl
      · intro m a a' ha
        have ha_pos := (Finset.mem_filter.mp ha).2
        fin_cases m
        · simp only [q', x'] at ha_pos ⊢; norm_num at ha_pos ⊢
          exact h2'.receiverOb 0 a a' ha_pos
        · simp only [q', x'] at ha_pos ⊢; norm_num at ha_pos ⊢
          exact h2'.receiverOb 1 a a' ha_pos
        · simp [q']
    have hLP2 : LP2Feasible G A S x' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro m a; dsimp only [x']; split_ifs
        · exact h2'.x_nonneg 1 a
        · exact h2'.x_nonneg 0 a
      · intro m; dsimp only [x']; split_ifs
        · exact h2'.x_sum 1
        · exact h2'.x_sum 0
      · intro m a ha
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        dsimp only [x'] at ha ⊢; split_ifs at ha ⊢
        · exact le_antisymm ha (h2'.x_nonneg 1 a)
        · exact le_antisymm ha (h2'.x_nonneg 0 a)
      · intro ω m m' hm hm'
        obtain ⟨hdiff, hz, hp, hn⟩ := hsign ω
        rcases lt_trichotomy (dot2 (cVec G ω) d') 0 with hlt | heq | hgt
        · rw [hn hlt] at hm hm'; rw [Finset.mem_singleton.mp hm, Finset.mem_singleton.mp hm']
        · rw [hz heq] at hm hm'
          fin_cases m <;> fin_cases m' <;> simp [x'] at hm hm' ⊢ <;> linarith
        · rw [hp hgt] at hm hm'; rw [Finset.mem_singleton.mp hm, Finset.mem_singleton.mp hm']
      · intro ω m m' hm
        obtain ⟨hdiff, hz, hp, hn⟩ := hsign ω
        rcases lt_trichotomy (dot2 (cVec G ω) d') 0 with hlt | heq | hgt
        · rw [hn hlt] at hm; rw [Finset.mem_singleton.mp hm]
          fin_cases m' <;> simp [x'] <;> linarith
        · rw [hz heq] at hm
          fin_cases m <;> fin_cases m' <;> simp [x'] at hm ⊢ <;> linarith
        · rw [hp hgt] at hm; rw [Finset.mem_singleton.mp hm]
          fin_cases m' <;> simp [x'] <;> linarith
    have hpay_eq : lp2Obj G A x' = unnormPayoff G q2 x2 := by
      have h1 : unnormPayoff G q' x' = lp2Obj G A x' := by
        simp only [unnormPayoff, lp2Obj]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hne := k3Partitions_nonempty G hA_mem ω
        rw [dif_pos hne]
        have hterm : ∀ m : Fin 3, q' m ω * ∑ a, G.uS ω a * x' m a =
            q' m ω * ∑ a, G.uS ω a * x' hne.choose a := by
          intro m
          by_cases hmA : m ∈ A ω
          · rw [hLP2.2.2.2.1 ω m hne.choose hmA hne.choose_spec]
          · rw [hLP1.2.2.1 ω m hmA, zero_mul, zero_mul]
        simp_rw [hterm]; rw [← Finset.sum_mul, hLP1.2.1 ω]
      have h2eq : unnormPayoff G q' x' = unnormPayoff G q2' x2' := by
        simp only [unnormPayoff, Fin.sum_univ_three, Fin.sum_univ_two, q', x']; norm_num
      linarith
    exact ⟨A, hA_mem, S, hS_mem, q', x', hLP1, hLP2, hpay_eq⟩
  · -- D = 0
    have hall0 : ∀ ω : Fin n, cVec G ω = (0, 0) := by
      intro ω; by_contra hne
      exact hD (Nat.pos_of_ne_zero (by have := (rc.ray_index ω hne).isLt; omega))
    let A : Fin n → Finset (Fin 3) := fun _ => {0, 1}
    have hA_mem : A ∈ k3Partitions G := by
      dsimp only [k3Partitions]; rw [dif_neg hD]; simp [A]
    let S : Fin 3 → Finset (Fin 3) := fun m =>
      Finset.univ.filter (fun a : Fin 3 => 0 < (if m = 1 then x2 1 a else x2 0 a))
    have hS_mem : S ∈ nonemptySupportTriples3 := by
      simp only [nonemptySupportTriples3, Finset.mem_filter, Finset.mem_univ, true_and]
      intro m; dsimp only [S]; split_ifs
      · exact suppOf_simplex3 (h2.x_nonneg 1) (h2.x_sum 1)
      · exact suppOf_simplex3 (h2.x_nonneg 0) (h2.x_sum 0)
    let q' : Fin 3 → Fin n → ℝ := fun m ω => if m = 0 then q2 0 ω else if m = 1 then q2 1 ω else 0
    let x' : Fin 3 → Fin 3 → ℝ := fun m => if m = 1 then x2 1 else x2 0
    have hconst : ∀ (ω : Fin n) (m m' : Fin 3),
        ∑ a, G.uS ω a * x' m a = ∑ a, G.uS ω a * x' m' a := by
      intro ω m m'
      have hxm : ∑ a, x' m a = 1 := by dsimp only [x']; split_ifs <;> [exact h2.x_sum 1; exact h2.x_sum 0]
      have hxm' : ∑ a, x' m' a = 1 := by dsimp only [x']; split_ifs <;> [exact h2.x_sum 1; exact h2.x_sum 0]
      rw [dot_uS_simplex3 G ω (x' m) hxm, dot_uS_simplex3 G ω (x' m') hxm']
      have hc := hall0 ω
      have h1 := congrArg Prod.fst hc; have h2' := congrArg Prod.snd hc
      simp only [cVec] at h1 h2'; simp [dot2, h1, h2']
    refine ⟨A, hA_mem, S, hS_mem, q', x', ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro m ω; dsimp only [q']; split_ifs <;> [exact h2.q_nonneg 0 ω; exact h2.q_nonneg 1 ω; rfl]
    · intro ω; simp only [Fin.sum_univ_three, q']; norm_num
      simpa [Fin.sum_univ_two] using h2.q_sum ω
    · intro ω m hm; fin_cases m <;> simp [A, q'] at hm ⊢
    · intro m a a' ha
      have ha_pos := (Finset.mem_filter.mp ha).2
      fin_cases m
      · simp only [q', x'] at ha_pos ⊢; norm_num at ha_pos ⊢; exact h2.receiverOb 0 a a' ha_pos
      · simp only [q', x'] at ha_pos ⊢; norm_num at ha_pos ⊢; exact h2.receiverOb 1 a a' ha_pos
      · simp [q']
    · intro m a; dsimp only [x']; split_ifs <;> [exact h2.x_nonneg 1 a; exact h2.x_nonneg 0 a]
    · intro m; dsimp only [x']; split_ifs <;> [exact h2.x_sum 1; exact h2.x_sum 0]
    · intro m a ha
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      dsimp only [x'] at ha ⊢; split_ifs at ha ⊢ <;>
        [exact le_antisymm ha (h2.x_nonneg 1 a); exact le_antisymm ha (h2.x_nonneg 0 a)]
    · intro ω m m' _ _; exact hconst ω m m'
    · intro ω m m' _; exact le_of_eq (hconst ω m' m)
    · simp only [lp2Obj, unnormPayoff, Fin.sum_univ_two]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hne := k3Partitions_nonempty G hA_mem ω
      rw [dif_pos hne]
      have heq0 : ∑ a, G.uS ω a * x2 0 a = ∑ a, G.uS ω a * x' hne.choose a := hconst ω 0 hne.choose
      have heq1 : ∑ a, G.uS ω a * x2 1 a = ∑ a, G.uS ω a * x' hne.choose a := hconst ω 1 hne.choose
      rw [heq0, heq1, ← add_mul]
      have hqs := h2.q_sum ω; simp only [Fin.sum_univ_two] at hqs; rw [hqs]

/-- Helper for `r = 3`: given three CCW outward normals `(ν0, ν1, ν2)` ordered in `cycOrderFrom r₀`,
characterize each of the 3 normal cones by cyclic slot intervals! -/
private lemma triangle_cone_slot_iff {n : ℕ} {G : CheapTalkGame n 3} (rc : RayConfig G) (hD : 0 < rc.D)
    {ν0 ν1 ν2 : ℝ × ℝ} (hν0 : ν0 ≠ (0, 0)) (hν1 : ν1 ≠ (0, 0)) (hν2 : ν2 ≠ (0, 0))
    (hcr01 : 0 < cross2 ν0 ν1) (hcr12 : 0 < cross2 ν1 ν2) (hcr20 : 0 < cross2 ν2 ν0)
    (hc01 : cycOrderFrom (rc.rays ⟨0, hD⟩) ν0 ν1)
    (hc12 : cycOrderFrom (rc.rays ⟨0, hD⟩) ν1 ν2)
    (idx : Fin rc.D) :
    let R := rc.rays idx
    let b₀ := raySlot rc hD ν0
    let b₁ := raySlot rc hD ν1
    let b₂ := raySlot rc hD ν2
    ((0 ≤ cross2 ν0 R ∧ cross2 ν1 R ≤ 0) ↔ (b₀.val ≤ 2 * idx.val ∧ 2 * idx.val ≤ b₁.val)) ∧
    ((0 ≤ cross2 ν1 R ∧ cross2 ν2 R ≤ 0) ↔ (b₁.val ≤ 2 * idx.val ∧ 2 * idx.val ≤ b₂.val)) ∧
    ((cross2 ν0 R ≤ 0 ∧ 0 ≤ cross2 ν2 R) ↔ (2 * idx.val ≤ b₀.val ∨ b₂.val ≤ 2 * idx.val)) := by
  set r₀ := rc.rays ⟨0, hD⟩
  have hr₀ := rc.rays_ne ⟨0, hD⟩
  set R := rc.rays idx
  have hR_ne : R ≠ (0, 0) := rc.rays_ne idx
  set b₀ := raySlot rc hD ν0
  set b₁ := raySlot rc hD ν1
  set b₂ := raySlot rc hD ν2
  have hc02 : cycOrderFrom r₀ ν0 ν2 := cycOrderFrom_trans hr₀ hν0 hν1 hν2 hc01 hc12
  have hb01 : b₀.val ≤ b₁.val := raySlot_mono rc hD hν0 hν1 hc01
  have hb12 : b₁.val ≤ b₂.val := raySlot_mono rc hD hν1 hν2 hc12
  have hsp0 := raySlot_spec rc hD hν0 idx
  have hsp1 := raySlot_spec rc hD hν1 idx
  have hsp2 := raySlot_spec rc hD hν2 idx
  -- Helper: if cross2 a R = 0 and cross2 b R has the right sign, then sameRay2 a R!
  have hsame_of_zero : ∀ {a b : ℝ × ℝ}, a ≠ (0, 0) → 0 < cross2 a b →
      cross2 a R = 0 → cross2 b R ≤ 0 → sameRay2 a R := by
    intro a b ha hab h0 hle
    obtain ⟨s, hs⟩ := ray_collinear_of_cross2_zero ha h0
    have hspos : 0 < s := by
      have h1 : cross2 b R = -s * cross2 a b := by rw [hs]; simp [cross2, smul2]; ring
      have hne0 : s ≠ 0 := fun h' => hR_ne (by rw [hs, h']; simp [smul2])
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · nlinarith
      · exact hpos
    exact (sameRay2_iff_exists_pos ha hR_ne).mpr ⟨s, hspos, hs⟩
  have hsame_of_zero' : ∀ {a b : ℝ × ℝ}, b ≠ (0, 0) → 0 < cross2 a b →
      cross2 b R = 0 → 0 ≤ cross2 a R → sameRay2 b R := by
    intro a b hb hab h0 hge
    obtain ⟨s, hs⟩ := ray_collinear_of_cross2_zero hb h0
    have hspos : 0 < s := by
      have h1 : cross2 a R = s * cross2 a b := by rw [hs]; simp [cross2, smul2]; ring
      have hne0 : s ≠ 0 := fun h' => hR_ne (by rw [hs, h']; simp [smul2])
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · nlinarith
      · exact hpos
    exact (sameRay2_iff_exists_pos hb hR_ne).mpr ⟨s, hspos, hs⟩
  have hsame_not_01 : ¬sameRay2 ν0 ν1 := fun h => by linarith [h.2.2.2]
  have hsame_not_12 : ¬sameRay2 ν1 ν2 := fun h => by linarith [h.2.2.2]
  have hsame_not_20 : ¬sameRay2 ν2 ν0 := fun h => by linarith [h.2.2.2]
  -- Forward implications for all 3 cones
  have hf1 : (0 ≤ cross2 ν0 R ∧ cross2 ν1 R ≤ 0) → (b₀.val ≤ 2 * idx.val ∧ 2 * idx.val ≤ b₁.val) := by
    rintro ⟨hge, hle⟩
    by_cases h0 : cross2 ν0 R = 0
    · have heq := hsp0.1.mp (hsame_of_zero hν0 hcr01 h0 hle); omega
    · by_cases h1 : cross2 ν1 R = 0
      · have heq := hsp1.1.mp (hsame_of_zero' hν1 hcr01 h1 hge); omega
      · have hp0 : 0 < cross2 ν0 R := lt_of_le_of_ne hge (Ne.symm h0)
        have hp1 : 0 < cross2 R ν1 := by rw [cross2_swap]; linarith [lt_of_le_of_ne hle h1]
        have hbet := (cycOrderFrom_between_of_cross2 hr₀ hν0 hR_ne hν1 hp0 hp1).1 hc01
        exact ⟨le_of_lt (hsp0.2.2.mp hbet.1), le_of_lt (hsp1.2.1.mp hbet.2)⟩
  have hf2 : (0 ≤ cross2 ν1 R ∧ cross2 ν2 R ≤ 0) → (b₁.val ≤ 2 * idx.val ∧ 2 * idx.val ≤ b₂.val) := by
    rintro ⟨hge, hle⟩
    by_cases h1 : cross2 ν1 R = 0
    · have heq := hsp1.1.mp (hsame_of_zero hν1 hcr12 h1 hle); omega
    · by_cases h2 : cross2 ν2 R = 0
      · have heq := hsp2.1.mp (hsame_of_zero' hν2 hcr12 h2 hge); omega
      · have hp1 : 0 < cross2 ν1 R := lt_of_le_of_ne hge (Ne.symm h1)
        have hp2 : 0 < cross2 R ν2 := by rw [cross2_swap]; linarith [lt_of_le_of_ne hle h2]
        have hbet := (cycOrderFrom_between_of_cross2 hr₀ hν1 hR_ne hν2 hp1 hp2).1 hc12
        exact ⟨le_of_lt (hsp1.2.2.mp hbet.1), le_of_lt (hsp2.2.1.mp hbet.2)⟩
  have hf0 : (cross2 ν0 R ≤ 0 ∧ 0 ≤ cross2 ν2 R) → (2 * idx.val ≤ b₀.val ∨ b₂.val ≤ 2 * idx.val) := by
    rintro ⟨hle, hge⟩
    by_cases h0 : cross2 ν0 R = 0
    · have heq := hsp0.1.mp (hsame_of_zero' hν0 hcr20 h0 hge); exact Or.inl (by omega)
    · by_cases h2 : cross2 ν2 R = 0
      · have heq := hsp2.1.mp (hsame_of_zero hν2 hcr20 h2 hle); exact Or.inr (by omega)
      · have hp2 : 0 < cross2 ν2 R := lt_of_le_of_ne hge (Ne.symm h2)
        have hp0 : 0 < cross2 R ν0 := by rw [cross2_swap]; linarith [lt_of_le_of_ne hle h0]
        have hbet := (cycOrderFrom_between_of_cross2 hr₀ hν2 hR_ne hν0 hp2 hp0).2 hc02
        rcases hbet with h1' | h2'
        · exact Or.inr (le_of_lt (hsp2.2.2.mp h1'))
        · exact Or.inl (le_of_lt (hsp0.2.1.mp h2'))
  -- Exhaustiveness of the 3 cones (using positive linear dependence of ν0, ν1, ν2? Even simpler:
  -- since cross2 ν0 ν1 > 0, cross2 ν1 ν2 > 0, cross2 ν2 ν0 > 0, R cannot have all 3 cross products
  -- strictly negative or all 3 strictly positive!)
  have htot : (0 ≤ cross2 ν0 R ∧ cross2 ν1 R ≤ 0) ∨
      (0 ≤ cross2 ν1 R ∧ cross2 ν2 R ≤ 0) ∨ (cross2 ν0 R ≤ 0 ∧ 0 ≤ cross2 ν2 R) := by
    have hcr_dep : cross2 ν1 ν2 * cross2 ν0 R + cross2 ν2 ν0 * cross2 ν1 R + cross2 ν0 ν1 * cross2 ν2 R = 0 := by
      simp [cross2]; ring
    by_cases a0 : 0 ≤ cross2 ν0 R
    · by_cases a1 : cross2 ν1 R ≤ 0
      · exact Or.inl ⟨a0, a1⟩
      · exact Or.inr (Or.inl ⟨by linarith, by nlinarith [hcr01, hcr12, hcr20, hcr_dep]⟩)
    · by_cases a2 : 0 ≤ cross2 ν2 R
      · exact Or.inr (Or.inr ⟨by linarith, a2⟩)
      · exact Or.inr (Or.inl ⟨by nlinarith [hcr01, hcr12, hcr20, hcr_dep], by linarith⟩)
  -- Helper: from sameRay2 ν_e R, deduce both cone signs at boundary!
  have hbdy0 : sameRay2 ν0 R → (0 ≤ cross2 ν0 R ∧ cross2 ν1 R ≤ 0) ∧ (cross2 ν0 R ≤ 0 ∧ 0 ≤ cross2 ν2 R) := by
    intro hs
    obtain ⟨s, hspos, hseq⟩ := (sameRay2_iff_exists_pos hν0 hR_ne).mp hs
    have hc1 : cross2 ν1 R = -s * cross2 ν0 ν1 := by rw [hseq]; simp [cross2, smul2]; ring
    have hc2 : cross2 ν2 R = s * cross2 ν2 ν0 := by rw [hseq]; simp [cross2, smul2]; ring
    exact ⟨⟨ge_of_eq hs.2.2.2, by nlinarith⟩, ⟨le_of_eq hs.2.2.2, by nlinarith⟩⟩
  have hbdy1 : sameRay2 ν1 R → (0 ≤ cross2 ν0 R ∧ cross2 ν1 R ≤ 0) ∧ (0 ≤ cross2 ν1 R ∧ cross2 ν2 R ≤ 0) := by
    intro hs
    obtain ⟨s, hspos, hseq⟩ := (sameRay2_iff_exists_pos hν1 hR_ne).mp hs
    have hc0 : cross2 ν0 R = s * cross2 ν0 ν1 := by rw [hseq]; simp [cross2, smul2]; ring
    have hc2 : cross2 ν2 R = -s * cross2 ν1 ν2 := by rw [hseq]; simp [cross2, smul2]; ring
    exact ⟨⟨by nlinarith, le_of_eq hs.2.2.2⟩, ⟨ge_of_eq hs.2.2.2, by nlinarith⟩⟩
  have hbdy2 : sameRay2 ν2 R → (0 ≤ cross2 ν1 R ∧ cross2 ν2 R ≤ 0) ∧ (cross2 ν0 R ≤ 0 ∧ 0 ≤ cross2 ν2 R) := by
    intro hs
    obtain ⟨s, hspos, hseq⟩ := (sameRay2_iff_exists_pos hν2 hR_ne).mp hs
    have hc0 : cross2 ν0 R = -s * cross2 ν2 ν0 := by rw [hseq]; simp [cross2, smul2]; ring
    have hc1 : cross2 ν1 R = s * cross2 ν1 ν2 := by rw [hseq]; simp [cross2, smul2]; ring
    exact ⟨⟨by nlinarith, le_of_eq hs.2.2.2⟩, ⟨by nlinarith, ge_of_eq hs.2.2.2⟩⟩
  refine ⟨⟨hf1, fun ⟨hge, hle⟩ => ?_⟩, ⟨hf2, fun ⟨hge, hle⟩ => ?_⟩, ⟨hf0, fun hor => ?_⟩⟩
  · rcases htot with hok | h2 | h0
    · exact hok
    · have ⟨h1', _⟩ := hf2 h2
      exact (hbdy1 (hsp1.1.mpr (by omega))).1
    · rcases hf0 h0 with h0' | h2'
      · exact (hbdy0 (hsp0.1.mpr (by omega))).1
      · exfalso
        exact hsame_not_12 (sameRay2_trans (hsp1.1.mpr (by omega)) (sameRay2_symm (hsp2.1.mpr (by omega))))
  · rcases htot with h1 | hok | h0
    · have ⟨_, h1'⟩ := hf1 h1
      exact (hbdy1 (hsp1.1.mpr (by omega))).2
    · exact hok
    · rcases hf0 h0 with h0' | h2'
      · exfalso
        exact hsame_not_01 (sameRay2_trans (hsp0.1.mpr (by omega)) (sameRay2_symm (hsp1.1.mpr (by omega))))
      · exact (hbdy2 (hsp2.1.mpr (by omega))).1
  · rcases htot with h1 | h2 | hok
    · have ⟨h0', h1'⟩ := hf1 h1
      rcases hor with hle0 | hge2
      · exact (hbdy0 (hsp0.1.mpr (by omega))).2
      · exfalso
        exact hsame_not_12 (sameRay2_trans (hsp1.1.mpr (by omega)) (sameRay2_symm (hsp2.1.mpr (by omega))))
    · have ⟨h1', h2'⟩ := hf2 h2
      rcases hor with hle0 | hge2
      · exfalso
        exact hsame_not_01 (sameRay2_trans (hsp0.1.mpr (by omega)) (sameRay2_symm (hsp1.1.mpr (by omega))))
      · exact (hbdy2 (hsp2.1.mpr (by omega))).2
    · exact hok

private def cyc3 (k m : Fin 3) : Fin 3 :=
  ⟨(k.val + m.val) % 3, Nat.mod_lt _ (by omega)⟩

/-- Completeness of `(LP1, LP2)` for any `3`-message unnormalized equilibrium `(q, x)`:
reducing to its `r ∈ {1, 2, 3}` extreme vertices yields a feasible `(LP1, LP2)` pair in
`k3Partitions G × nonemptySupportTriples3` with the exact same payoff! -/
private lemma lp_decoupling_complete_3 {n : ℕ} (G : CheapTalkGame n 3)
    (q : Fin 3 → Fin n → ℝ) (x : Fin 3 → Fin 3 → ℝ)
    (h : IsUnnormEq G q x) :
    ∃ A ∈ k3Partitions G, ∃ S ∈ nonemptySupportTriples3,
      ∃ (q' : Fin 3 → Fin n → ℝ) (x' : Fin 3 → Fin 3 → ℝ),
        LP1Feasible G A S q' ∧ LP2Feasible G A S x' ∧ lp2Obj G A x' = unnormPayoff G q x := by
  classical
  by_cases hdup : ¬Function.Injective x
  · simp only [Function.Injective, not_forall] at hdup
    obtain ⟨m₁, m₂, heq, hne⟩ := hdup
    obtain ⟨q2, x2, h2, hp2⟩ := merge_duplicate_unnorm h hne heq
    obtain ⟨A, hA, S, hS, q', x', hLP1, hLP2, hobj⟩ := lp_complete_r2 G q2 x2 h2
    exact ⟨A, hA, S, hS, q', x', hLP1, hLP2, hobj.trans hp2⟩
  push Not at hdup
  let y : Fin 3 → ℝ × ℝ := fun m => fromSimplex3 (x m)
  by_cases hcol : cross2 (sub2 (y 1) (y 0)) (sub2 (y 2) (y 0)) = 0
  · -- Collinear 3 distinct points: reduce to r = 2 via merge_nonextreme_unnorm!
    have hne01 : sub2 (y 1) (y 0) ≠ (0, 0) := by
      intro h0; apply (by decide : (1 : Fin 3) ≠ 0)
      apply hdup
      rw [← toSimplex3_fromSimplex3 (h.x_sum 1), ← toSimplex3_fromSimplex3 (h.x_sum 0)]
      congr 1; apply Prod.ext
      · exact sub_eq_zero.mp (congrArg Prod.fst h0)
      · exact sub_eq_zero.mp (congrArg Prod.snd h0)
    obtain ⟨s, hs⟩ := ray_collinear_of_cross2_zero hne01 hcol
    have hs1 : (y 2).1 - (y 0).1 = s * ((y 1).1 - (y 0).1) := by simpa [sub2, smul2] using congrArg Prod.fst hs
    have hs2 : (y 2).2 - (y 0).2 = s * ((y 1).2 - (y 0).2) := by simpa [sub2, smul2] using congrArg Prod.snd hs
    have htri : ∃ (i j k : Fin 3) (t : ℝ), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 ≤ t ∧ t ≤ 1 ∧
        y i = add2 (smul2 (1 - t) (y j)) (smul2 t (y k)) := by
      by_cases h0 : s ≤ 0
      · have hd : 0 < 1 - s := by linarith
        refine ⟨0, 2, 1, -s / (1 - s), by decide, by decide, by decide,
          div_nonneg (by linarith) (le_of_lt hd), (div_le_one hd).mpr (by linarith), Prod.ext ?_ ?_⟩
        · simp only [add2, smul2]; field_simp [ne_of_gt hd]; linarith
        · simp only [add2, smul2]; field_simp [ne_of_gt hd]; linarith
      · by_cases h1 : s ≤ 1
        · refine ⟨2, 0, 1, s, by decide, by decide, by decide, by linarith, h1, Prod.ext ?_ ?_⟩
          · simp only [add2, smul2]; linarith
          · simp only [add2, smul2]; linarith
        · have hspos : 0 < s := by linarith
          refine ⟨1, 0, 2, 1 / s, by decide, by decide, by decide,
            div_nonneg zero_le_one (le_of_lt hspos), (div_le_one hspos).mpr (by linarith), Prod.ext ?_ ?_⟩
          · simp only [add2, smul2]; field_simp [ne_of_gt hspos]; linarith
          · simp only [add2, smul2]; field_simp [ne_of_gt hspos]; linarith
    obtain ⟨i, j, k, t, hij, hik, hjk, ht0, ht1, hyi⟩ := htri
    let w : Fin 3 → ℝ := fun m => if m = j then 1 - t else if m = k then t else 0
    have hw_nn : ∀ m, 0 ≤ w m := fun m => by dsimp only [w]; split_ifs <;> linarith
    have hw_i : w i = 0 := by simp [w, hij, hik]
    have hw_sum : ∑ m, w m = 1 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [Fin.sum_univ_three, w] at hij hik hjk ⊢ <;> ring
    have hcomb3 : ∀ a : Fin 3, ∑ m, w m * x m a = x i a := by
      have hc2 : (∑ m, w m * (y m).1 = (y i).1) ∧ (∑ m, w m * (y m).2 = (y i).2) := by
        have h1 := congrArg Prod.fst hyi; have h2 := congrArg Prod.snd hyi
        simp only [add2, smul2] at h1 h2
        constructor <;>
          (fin_cases i <;> fin_cases j <;> fin_cases k <;>
            simp [Fin.sum_univ_three, w] at hij hik hjk h1 h2 ⊢ <;> linarith)
      intro a
      fin_cases a
      · exact hc2.1
      · exact hc2.2
      · change ∑ m, w m * x m 2 = x i 2
        have hx2 : ∀ m, x m 2 = 1 - x m 0 - x m 1 := fun m => by
          have := h.x_sum m; rw [Fin.sum_univ_three] at this; linarith
        simp_rw [hx2]
        have hterm : ∀ m, w m * (1 - x m 0 - x m 1) = w m - w m * x m 0 - w m * x m 1 := fun m => by ring
        simp_rw [hterm]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hw_sum]
        have hc0 : ∑ m, w m * x m 0 = x i 0 := hc2.1
        have hc1 : ∑ m, w m * x m 1 = x i 1 := hc2.2
        rw [hc0, hc1]
    obtain ⟨q2, x2, h2, hp2⟩ := merge_nonextreme_unnorm h i w hw_nn hw_i hw_sum hcomb3
    obtain ⟨A, hA, S, hS, q', x', hLP1, hLP2, hobj⟩ := lp_complete_r2 G q2 x2 h2
    exact ⟨A, hA, S, hS, q', x', hLP1, hLP2, hobj.trans hp2⟩
  -- Non-degenerate triangle!
  set rc := rayConfig G
  by_cases hD : 0 < rc.D
  · set r₀ := rc.rays ⟨0, hD⟩
    have hr₀ := rc.rays_ne ⟨0, hD⟩
    have hex_ccw : ∃ (q3 : Fin 3 → Fin n → ℝ) (x3 : Fin 3 → Fin 3 → ℝ),
        IsUnnormEq G q3 x3 ∧ unnormPayoff G q3 x3 = unnormPayoff G q x ∧
        0 < cross2 (sub2 (fromSimplex3 (x3 1)) (fromSimplex3 (x3 0)))
                   (sub2 (fromSimplex3 (x3 2)) (fromSimplex3 (x3 0))) := by
      rcases lt_or_gt_of_ne hcol with hneg | hpos
      · let sw : Fin 3 → Fin 3 := ![0, 2, 1]
        refine ⟨fun m => q (sw m), fun m => x (sw m), ⟨fun m ω => h.q_nonneg _ ω, fun ω => ?_,
          fun m a => h.x_nonneg _ a, fun m => h.x_sum _,
          fun ω m m' hp => h.senderIC ω (sw m) (sw m') hp,
          fun m a a' hp => h.receiverOb (sw m) a a' hp⟩, ?_, ?_⟩
        · have := h.q_sum ω; simp [Fin.sum_univ_three, sw] at this ⊢; linarith
        · simp only [unnormPayoff]
          refine Finset.sum_congr rfl fun ω _ => ?_
          simp [Fin.sum_univ_three, sw]; ring
        · change 0 < cross2 (sub2 (y 2) (y 0)) (sub2 (y 1) (y 0))
          rw [cross2_swap]; linarith
      · exact ⟨q, x, h, rfl, hpos⟩
    obtain ⟨q3, x3, h3, hpay3, hccw⟩ := hex_ccw
    have hcyc_eq : ∀ k : Fin 3,
        IsUnnormEq G (fun m => q3 (cyc3 k m)) (fun m => x3 (cyc3 k m)) ∧
        unnormPayoff G (fun m => q3 (cyc3 k m)) (fun m => x3 (cyc3 k m)) = unnormPayoff G q3 x3 ∧
        0 < cross2 (sub2 (fromSimplex3 (x3 (cyc3 k 1))) (fromSimplex3 (x3 (cyc3 k 0))))
                   (sub2 (fromSimplex3 (x3 (cyc3 k 2))) (fromSimplex3 (x3 (cyc3 k 0)))) := by
      intro k
      refine ⟨⟨fun m ω => h3.q_nonneg _ ω, fun ω => ?_, fun m a => h3.x_nonneg _ a,
        fun m => h3.x_sum _, fun ω m m' hp => h3.senderIC ω (cyc3 k m) (cyc3 k m') hp,
        fun m a a' hp => h3.receiverOb (cyc3 k m) a a' hp⟩, ?_, ?_⟩
      · have := h3.q_sum ω
        fin_cases k <;> simp [Fin.sum_univ_three, cyc3] at this ⊢ <;> linarith
      · simp only [unnormPayoff]
        refine Finset.sum_congr rfl fun ω _ => ?_
        fin_cases k <;> simp [Fin.sum_univ_three, cyc3] <;> ring
      · fin_cases k <;> simp [cyc3, cross2, sub2] at hccw ⊢ <;> linarith
    let z : Fin 3 → ℝ × ℝ := fun m => fromSimplex3 (x3 m)
    let ν : Fin 3 → ℝ × ℝ := fun e => rotCW (sub2 (z (cyc3 e 1)) (z e))
    have hν_cr : ∀ e : Fin 3, 0 < cross2 (ν e) (ν (cyc3 e 1)) := by
      intro e
      fin_cases e <;> simp [ν, z, cyc3, rotCW, cross2, sub2] at hccw ⊢ <;> linarith
    have hν_ne : ∀ e : Fin 3, ν e ≠ (0, 0) := by
      intro e h0; have hc := hν_cr e; rw [h0] at hc; simp [cross2] at hc
    have hν_ns : ∀ e₁ e₂ : Fin 3, e₁ ≠ e₂ → ¬sameRay2 (ν e₁) (ν e₂) := by
      intro e₁ e₂ hne hsr
      have h0 := hsr.2.2.2
      fin_cases e₁ <;> fin_cases e₂ <;> first | exact absurd rfl hne | (
        have h1 := hν_cr 0; have h2 := hν_cr 1; have h3' := hν_cr 2
        simp [cyc3, cross2] at h1 h2 h3' h0; linarith)
    have hex_k : ∃ k : Fin 3, cycOrderFrom r₀ (ν k) (ν (cyc3 k 1)) ∧
        cycOrderFrom r₀ (ν (cyc3 k 1)) (ν (cyc3 k 2)) := by
      have hmin : ∃ k : Fin 3, ∀ j : Fin 3, j ≠ k → cycOrderFrom r₀ (ν k) (ν j) := by
        rcases cycOrderFrom_trichotomy hr₀ (hν_ne 0) (hν_ne 1) with h01 | h | h10
        · rcases cycOrderFrom_trichotomy hr₀ (hν_ne 0) (hν_ne 2) with h02 | h | h20
          · exact ⟨0, fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact h01 | exact h02⟩
          · exact absurd h (hν_ns 0 2 (by decide))
          · exact ⟨2, fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact h20 |
              exact cycOrderFrom_trans hr₀ (hν_ne 2) (hν_ne 0) (hν_ne 1) h20 h01⟩
        · exact absurd h (hν_ns 0 1 (by decide))
        · rcases cycOrderFrom_trichotomy hr₀ (hν_ne 1) (hν_ne 2) with h12 | h | h21
          · exact ⟨1, fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact h10 | exact h12⟩
          · exact absurd h (hν_ns 1 2 (by decide))
          · exact ⟨2, fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact h21 |
              exact cycOrderFrom_trans hr₀ (hν_ne 2) (hν_ne 1) (hν_ne 0) h21 h10⟩
      obtain ⟨k, hk⟩ := hmin
      have hk2 : cycOrderFrom r₀ (ν k) (ν (cyc3 k 2)) := hk (cyc3 k 2) (by fin_cases k <;> decide)
      have hcr1 : 0 < cross2 (ν k) (ν (cyc3 k 1)) := hν_cr k
      have hcr2 : 0 < cross2 (ν (cyc3 k 1)) (ν (cyc3 k 2)) := by
        have := hν_cr (cyc3 k 1)
        have hstep : cyc3 (cyc3 k 1) 1 = cyc3 k 2 := by fin_cases k <;> decide
        rwa [hstep] at this
      exact ⟨k, (cycOrderFrom_between_of_cross2 hr₀ (hν_ne k) (hν_ne (cyc3 k 1)) (hν_ne (cyc3 k 2))
        hcr1 hcr2).1 hk2⟩
    obtain ⟨k, hk01, hk12⟩ := hex_k
    let q' : Fin 3 → Fin n → ℝ := fun m => q3 (cyc3 k m)
    let x' : Fin 3 → Fin 3 → ℝ := fun m => x3 (cyc3 k m)
    obtain ⟨hq'_eq, hq'_pay, hccw'⟩ := hcyc_eq k
    let p' : Fin 3 → ℝ × ℝ := fun m => fromSimplex3 (x' m)
    let ν0 := rotCW (sub2 (p' 1) (p' 0))
    let ν1 := rotCW (sub2 (p' 2) (p' 1))
    let ν2 := rotCW (sub2 (p' 0) (p' 2))
    have hν0_eq : ν0 = ν k := by fin_cases k <;> simp [ν0, ν, p', z, x', cyc3]
    have hν1_eq : ν1 = ν (cyc3 k 1) := by fin_cases k <;> simp [ν1, ν, p', z, x', cyc3]
    have hν2_eq : ν2 = ν (cyc3 k 2) := by fin_cases k <;> simp [ν2, ν, p', z, x', cyc3]
    have hν0_ne : ν0 ≠ (0, 0) := by rw [hν0_eq]; exact hν_ne k
    have hν1_ne : ν1 ≠ (0, 0) := by rw [hν1_eq]; exact hν_ne (cyc3 k 1)
    have hν2_ne : ν2 ≠ (0, 0) := by rw [hν2_eq]; exact hν_ne (cyc3 k 2)
    have hc01 : cycOrderFrom r₀ ν0 ν1 := by rw [hν0_eq, hν1_eq]; exact hk01
    have hc12 : cycOrderFrom r₀ ν1 ν2 := by rw [hν1_eq, hν2_eq]; exact hk12
    have hcr01 : 0 < cross2 ν0 ν1 := by rw [hν0_eq, hν1_eq]; exact hν_cr k
    have hcr12 : 0 < cross2 ν1 ν2 := by
      rw [hν1_eq, hν2_eq]; have := hν_cr (cyc3 k 1)
      have hst : cyc3 (cyc3 k 1) 1 = cyc3 k 2 := by fin_cases k <;> decide
      rwa [hst] at this
    have hcr20 : 0 < cross2 ν2 ν0 := by
      rw [hν2_eq, hν0_eq]; have := hν_cr (cyc3 k 2)
      have hst : cyc3 (cyc3 k 2) 1 = k := by fin_cases k <;> decide
      rwa [hst] at this
    let b₀ := raySlot rc hD ν0
    let b₁ := raySlot rc hD ν1
    let b₂ := raySlot rc hD ν2
    have hb01 : b₀ ≤ b₁ := raySlot_mono rc hD hν0_ne hν1_ne hc01
    have hb12 : b₁ ≤ b₂ := raySlot_mono rc hD hν1_ne hν2_ne hc12
    let A := assignR3 G hD b₀ b₁ b₂
    have hA_mem : A ∈ k3Partitions G := by
      dsimp only [k3Partitions]; rw [dif_pos hD]
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(b₀, b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb01, hb12⟩, rfl⟩)
    have hmax_iff : ∀ (ω : Fin n) (m : Fin 3),
        m ∈ A ω ↔ ∀ m' : Fin 3, ∑ a, G.uS ω a * x' m' a ≤ ∑ a, G.uS ω a * x' m a := by
      intro ω m
      have hpay_diff : ∀ m₁ m₂ : Fin 3,
          (∑ a, G.uS ω a * x' m₂ a ≤ ∑ a, G.uS ω a * x' m₁ a) ↔
          dot2 (cVec G ω) (sub2 (p' m₂) (p' m₁)) ≤ 0 := by
        intro m₁ m₂
        rw [dot_uS_simplex3 G ω (x' m₂) (hq'_eq.x_sum m₂), dot_uS_simplex3 G ω (x' m₁) (hq'_eq.x_sum m₁)]
        have : dot2 (cVec G ω) (sub2 (p' m₂) (p' m₁)) =
            dot2 (cVec G ω) (p' m₂) - dot2 (cVec G ω) (p' m₁) := by simp [dot2, sub2]; ring
        simp only [p', cVec] at this ⊢; constructor <;> intro h' <;> linarith
      by_cases h0 : cVec G ω = (0, 0)
      · have hA0 : A ω = {0, 1, 2} := by simp [A, assignR3, h0]
        rw [hA0]
        exact ⟨fun _ m' => (hpay_diff m m').mpr (by simp [h0, dot2]), fun _ => by fin_cases m <;> simp⟩
      · set idx := rc.ray_index ω h0
        set R := rc.rays idx
        have hR_ne : R ≠ (0, 0) := rc.rays_ne idx
        obtain ⟨t, ht, hteq⟩ := (sameRay2_iff_exists_pos h0 hR_ne).mp (rc.ray_spec ω h0)
        have hdot_le_iff : ∀ v : ℝ × ℝ, dot2 (cVec G ω) v ≤ 0 ↔ dot2 R v ≤ 0 := by
          intro v
          have : dot2 R v = t * dot2 (cVec G ω) v := by rw [hteq]; simp [dot2, smul2]; ring
          rw [this]; exact ⟨fun h' => mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) h',
            fun h' => nonpos_of_mul_nonpos_right h' ht⟩
        have hcr0 : cross2 ν0 R = dot2 R (sub2 (p' 1) (p' 0)) := by simp [ν0, rotCW, cross2, dot2]; ring
        have hcr1 : cross2 ν1 R = dot2 R (sub2 (p' 2) (p' 1)) := by simp [ν1, rotCW, cross2, dot2]; ring
        have hcr2 : cross2 ν2 R = dot2 R (sub2 (p' 0) (p' 2)) := by simp [ν2, rotCW, cross2, dot2]; ring
        have hrhs : (∀ m' : Fin 3, ∑ a, G.uS ω a * x' m' a ≤ ∑ a, G.uS ω a * x' m a) ↔
            match m with
            | 0 => cross2 ν0 R ≤ 0 ∧ 0 ≤ cross2 ν2 R
            | 1 => 0 ≤ cross2 ν0 R ∧ cross2 ν1 R ≤ 0
            | 2 => 0 ≤ cross2 ν1 R ∧ cross2 ν2 R ≤ 0 := by
          have hall : (∀ m' : Fin 3, ∑ a, G.uS ω a * x' m' a ≤ ∑ a, G.uS ω a * x' m a) ↔
              (dot2 R (sub2 (p' 0) (p' m)) ≤ 0 ∧ dot2 R (sub2 (p' 1) (p' m)) ≤ 0 ∧
               dot2 R (sub2 (p' 2) (p' m)) ≤ 0) := by
            constructor
            · intro H
              exact ⟨(hdot_le_iff _).mp ((hpay_diff m 0).mp (H 0)),
                     (hdot_le_iff _).mp ((hpay_diff m 1).mp (H 1)),
                     (hdot_le_iff _).mp ((hpay_diff m 2).mp (H 2))⟩
            · rintro ⟨H0, H1, H2⟩ m'
              fin_cases m'
              · exact (hpay_diff m 0).mpr ((hdot_le_iff _).mpr H0)
              · exact (hpay_diff m 1).mpr ((hdot_le_iff _).mpr H1)
              · exact (hpay_diff m 2).mpr ((hdot_le_iff _).mpr H2)
          rw [hall]
          have hsub_neg : ∀ a b : ℝ × ℝ, dot2 R (sub2 a b) = -dot2 R (sub2 b a) := by
            intro a b; simp [dot2, sub2]; ring
          have hsub_zero : ∀ v : ℝ × ℝ, dot2 R (sub2 v v) = 0 := by
            intro v; simp [dot2, sub2]
          fin_cases m
          · change (dot2 R (sub2 (p' 0) (p' 0)) ≤ 0 ∧ dot2 R (sub2 (p' 1) (p' 0)) ≤ 0 ∧
              dot2 R (sub2 (p' 2) (p' 0)) ≤ 0) ↔ cross2 ν0 R ≤ 0 ∧ 0 ≤ cross2 ν2 R
            rw [hsub_zero, hsub_neg (p' 2) (p' 0), ← hcr0, ← hcr2]
            exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨le_refl _, h1, by linarith⟩⟩
          · change (dot2 R (sub2 (p' 0) (p' 1)) ≤ 0 ∧ dot2 R (sub2 (p' 1) (p' 1)) ≤ 0 ∧
              dot2 R (sub2 (p' 2) (p' 1)) ≤ 0) ↔ 0 ≤ cross2 ν0 R ∧ cross2 ν1 R ≤ 0
            rw [hsub_zero, hsub_neg (p' 0) (p' 1), ← hcr0, ← hcr1]
            exact ⟨fun ⟨h0', _, h2⟩ => ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ => ⟨by linarith, le_refl _, h2⟩⟩
          · change (dot2 R (sub2 (p' 0) (p' 2)) ≤ 0 ∧ dot2 R (sub2 (p' 1) (p' 2)) ≤ 0 ∧
              dot2 R (sub2 (p' 2) (p' 2)) ≤ 0) ↔ 0 ≤ cross2 ν1 R ∧ cross2 ν2 R ≤ 0
            rw [hsub_zero, hsub_neg (p' 1) (p' 2), ← hcr1, ← hcr2]
            exact ⟨fun ⟨h0', h1', _⟩ => ⟨by linarith, h0'⟩, fun ⟨h1, h2⟩ => ⟨h2, by linarith, le_refl _⟩⟩
        rw [hrhs]
        obtain ⟨hcone01, hcone12, hcone20⟩ :=
          triangle_cone_slot_iff rc hD hν0_ne hν1_ne hν2_ne hcr01 hcr12 hcr20 hc01 hc12 idx
        have hsp0 := raySlot_spec rc hD hν0_ne idx
        have hsp1 := raySlot_spec rc hD hν1_ne idx
        have hsp2 := raySlot_spec rc hD hν2_ne idx
        have hne_b01 : 2 * idx.val = b₀.val → 2 * idx.val ≠ b₁.val := fun h1 h2 => by
          have hsame := sameRay2_trans (hsp0.1.mpr h1.symm) (sameRay2_symm (hsp1.1.mpr h2.symm))
          linarith [hsame.2.2.2]
        have hne_b12 : 2 * idx.val = b₁.val → 2 * idx.val ≠ b₂.val := fun h1 h2 => by
          have hsame := sameRay2_trans (hsp1.1.mpr h1.symm) (sameRay2_symm (hsp2.1.mpr h2.symm))
          linarith [hsame.2.2.2]
        have hb01' : b₀.val ≤ b₁.val := hb01
        have hb12' : b₁.val ≤ b₂.val := hb12
        have hA_def : A ω =
            if 2 * idx.val = b₀.val then {0, 1}
            else if 2 * idx.val = b₁.val then {1, 2}
            else if 2 * idx.val = b₂.val then {2, 0}
            else if b₀.val < 2 * idx.val ∧ 2 * idx.val < b₁.val then {1}
            else if b₁.val < 2 * idx.val ∧ 2 * idx.val < b₂.val then {2}
            else {0} := by
          simp only [A, assignR3, dif_neg h0]; rfl
        rw [hA_def]
        fin_cases m
        · rw [hcone20]
          split_ifs with c0 c1 c2 c01 c12 <;> simp <;> omega
        · rw [hcone01]
          split_ifs with c0 c1 c2 c01 c12 <;> simp <;> omega
        · rw [hcone12]
          split_ifs with c0 c1 c2 c01 c12 <;> simp <;> omega
    let S : Fin 3 → Finset (Fin 3) := fun m => Finset.univ.filter (fun a : Fin 3 => 0 < x' m a)
    have hS_mem : S ∈ nonemptySupportTriples3 := by
      simp only [nonemptySupportTriples3, Finset.mem_filter, Finset.mem_univ, true_and]
      intro m; exact suppOf_simplex3 (hq'_eq.x_nonneg m) (hq'_eq.x_sum m)
    have hLP1 : LP1Feasible G A S q' := by
      refine ⟨hq'_eq.q_nonneg, hq'_eq.q_sum, ?_, ?_⟩
      · intro ω m hm
        by_contra hne
        have hqpos : 0 < q' m ω := lt_of_le_of_ne (hq'_eq.q_nonneg m ω) (Ne.symm hne)
        exact hm ((hmax_iff ω m).mpr (fun m' => hq'_eq.senderIC ω m m' hqpos))
      · intro m a a' ha
        exact hq'_eq.receiverOb m a a' (Finset.mem_filter.mp ha).2
    have hLP2 : LP2Feasible G A S x' := by
      refine ⟨hq'_eq.x_nonneg, hq'_eq.x_sum, ?_, ?_, ?_⟩
      · intro m a ha
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        exact le_antisymm ha (hq'_eq.x_nonneg m a)
      · intro ω m m' hm hm'
        exact le_antisymm ((hmax_iff ω m').mp hm' m) ((hmax_iff ω m).mp hm m')
      · intro ω m m' hm
        exact (hmax_iff ω m).mp hm m'
    have hpay_eq : lp2Obj G A x' = unnormPayoff G q x := by
      have h1 : unnormPayoff G q' x' = lp2Obj G A x' := by
        simp only [unnormPayoff, lp2Obj]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hne := k3Partitions_nonempty G hA_mem ω
        rw [dif_pos hne]
        have hterm : ∀ m : Fin 3, q' m ω * ∑ a, G.uS ω a * x' m a =
            q' m ω * ∑ a, G.uS ω a * x' hne.choose a := by
          intro m
          by_cases hmA : m ∈ A ω
          · rw [hLP2.2.2.2.1 ω m hne.choose hmA hne.choose_spec]
          · rw [hLP1.2.2.1 ω m hmA, zero_mul, zero_mul]
        simp_rw [hterm]; rw [← Finset.sum_mul, hLP1.2.1 ω]
      linarith
    exact ⟨A, hA_mem, S, hS_mem, q', x', hLP1, hLP2, hpay_eq⟩
  · -- D = 0
    have hall0 : ∀ ω : Fin n, cVec G ω = (0, 0) := by
      intro ω; by_contra hne
      exact hD (Nat.pos_of_ne_zero (by have := (rc.ray_index ω hne).isLt; omega))
    let A : Fin n → Finset (Fin 3) := fun _ => {0, 1, 2}
    have hA_mem : A ∈ k3Partitions G := by
      dsimp only [k3Partitions]; rw [dif_neg hD]; simp [A]
    let S : Fin 3 → Finset (Fin 3) := fun m => Finset.univ.filter (fun a : Fin 3 => 0 < x m a)
    have hS_mem : S ∈ nonemptySupportTriples3 := by
      simp only [nonemptySupportTriples3, Finset.mem_filter, Finset.mem_univ, true_and]
      intro m; exact suppOf_simplex3 (h.x_nonneg m) (h.x_sum m)
    have hconst : ∀ (ω : Fin n) (m m' : Fin 3),
        ∑ a, G.uS ω a * x m a = ∑ a, G.uS ω a * x m' a := by
      intro ω m m'
      rw [dot_uS_simplex3 G ω (x m) (h.x_sum m), dot_uS_simplex3 G ω (x m') (h.x_sum m')]
      have hc := hall0 ω
      have h1 := congrArg Prod.fst hc; have h2 := congrArg Prod.snd hc
      simp only [cVec] at h1 h2; simp [dot2, h1, h2]
    refine ⟨A, hA_mem, S, hS_mem, q, x, ⟨h.q_nonneg, h.q_sum, ?_, ?_⟩,
      ⟨h.x_nonneg, h.x_sum, ?_, fun ω m m' _ _ => hconst ω m m', fun ω m m' _ => le_of_eq (hconst ω m' m)⟩, ?_⟩
    · intro ω m hm; exfalso; fin_cases m <;> simp [A] at hm
    · intro m a a' ha; exact h.receiverOb m a a' (Finset.mem_filter.mp ha).2
    · intro m a ha
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      exact le_antisymm ha (h.x_nonneg m a)
    · simp only [lp2Obj, unnormPayoff]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hne := k3Partitions_nonempty G hA_mem ω
      rw [dif_pos hne]
      have hterm : ∀ m : Fin 3, q m ω * ∑ a, G.uS ω a * x m a =
          q m ω * ∑ a, G.uS ω a * x hne.choose a := fun m => by rw [hconst ω m hne.choose]
      simp_rw [hterm]; rw [← Finset.sum_mul, h.q_sum ω]

/-- **Theorem 2 (Exact `3`-Message LP1/LP2 Decoupling Characterization for `k = 3`)**:
A payoff `V` is attained by a `3`-message cheap-talk equilibrium of `G` if and only if
it is attained by a feasible decoupled `(LP1, LP2)` pair over some cyclic breakpoint partition
`A ∈ k3Partitions G` and nonempty support triple `S ∈ nonemptySupportTriples3`. -/
theorem lp_decoupling_iff_k3_exact {n : ℕ} (G : CheapTalkGame n 3) (V : ℝ) :
    (∃ (σ : Fin n → Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ),
      IsCheapTalkEq G σ x ∧ senderPayoff G σ x = V) ↔
    (∃ A ∈ k3Partitions G, ∃ S ∈ nonemptySupportTriples3,
      ∃ (q : Fin 3 → Fin n → ℝ) (x : Fin 3 → Fin 3 → ℝ),
        LP1Feasible G A S q ∧ LP2Feasible G A S x ∧ lp2Obj G A x = V) := by
  constructor
  · rintro ⟨σ, x, heq, rfl⟩
    obtain ⟨hu, hpay⟩ := isCheapTalkEq_to_unnorm heq
    obtain ⟨A, hA, S, hS, q', x', h1, h2, hobj⟩ := lp_decoupling_complete_3 G _ x hu
    exact ⟨A, hA, S, hS, q', x', h1, h2, hobj.trans hpay⟩
  · rintro ⟨A, hA, S, _, q, x, h1, h2, hobj⟩
    obtain ⟨σ, hσ, hpay⟩ := lp_decoupling_sound G (k3Partitions_nonempty G hA) h1 h2
    exact ⟨σ, x, hσ, hpay.trans hobj⟩

/-- **Theorem 2 (Full Threshold LP1/LP2 Decoupling Characterization for `k = 3`)**:
Combining Theorem 1 (`three_message_reduction_k3`) with exact `3`-message decoupling:
a threshold payoff `V` is achievable by SOME finite-message cheap-talk equilibrium over ANY
`M ≥ 1` if and only if it is achieved by a feasible `(LP1, LP2)` pair over one of the at most
`(1 + (2n + 1)^2 + (2n + 1)^3) * 343 = O(n^3)` cyclic breakpoint partitions and support triples. -/
theorem lp_decoupling_iff_k3 {n : ℕ} (G : CheapTalkGame n 3) (V : ℝ) :
    (∃ (M : ℕ) (_ : 1 ≤ M) (σ : Fin n → Fin M → ℝ) (x : Fin M → Fin 3 → ℝ),
      IsCheapTalkEq G σ x ∧ V ≤ senderPayoff G σ x) ↔
    (∃ A ∈ k3Partitions G, ∃ S ∈ nonemptySupportTriples3,
      ∃ (q : Fin 3 → Fin n → ℝ) (x : Fin 3 → Fin 3 → ℝ),
        LP1Feasible G A S q ∧ LP2Feasible G A S x ∧ V ≤ lp2Obj G A x) := by
  constructor
  · rintro ⟨M, hM, σ, x, heq, hV⟩
    obtain ⟨σ3, x3, heq3, hge⟩ := three_message_reduction_k3 hM G σ x heq
    obtain ⟨A, hA, S, hS, q', x', h1, h2, hobj⟩ :=
      (lp_decoupling_iff_k3_exact G (senderPayoff G σ3 x3)).mp ⟨σ3, x3, heq3, rfl⟩
    exact ⟨A, hA, S, hS, q', x', h1, h2, by linarith⟩
  · rintro ⟨A, hA, S, hS, q, x, h1, h2, hV⟩
    obtain ⟨σ, x', heq, hpay⟩ :=
      (lp_decoupling_iff_k3_exact G (lp2Obj G A x)).mpr ⟨A, hA, S, hS, q, x, h1, h2, rfl⟩
    exact ⟨3, by omega, σ, x', heq, by linarith⟩

/-! ## Section 5: Theorem 3 — Exact Karp Reduction from `SubsetSum` for All `k ≥ 4` -/

/-- A positive integer `Subset Sum` instance `(a_1, ..., a_m; T)` with `m ≥ 3` and `0 < T < ∑ a_i`. -/
structure SubsetSumInstance where
  m : ℕ
  hm : 3 ≤ m
  a : Fin m → ℕ
  ha : ∀ i, 0 < a i
  T : ℕ
  hT_pos : 0 < T
  hT_lt : T < ∑ i, a i

/-- `HasSubsetSum inst` holds iff some subset `S ⊆ Fin m` sums to `T`. -/
def HasSubsetSum (inst : SubsetSumInstance) : Prop :=
  ∃ S : Finset (Fin inst.m), ∑ i ∈ S, inst.a i = inst.T

/-- Positive integer state weight `w_ω` (used to fold the weighted prior into exact integer
utilities under the uniform prior `μ(ω) = 1 / (2m + 1)`). -/
def ssWeight {m : ℕ} (a : Fin m → ℕ) (T : ℕ) (ω : Fin (2 * m + 1)) : ℕ :=
  if h1 : ω.val < m then 1
  else if h2 : ω.val = m then T
  else a ⟨ω.val - (m + 1), by omega⟩

/-- Base integer sender utility table `u_S^{base}` for the `(2m + 1)`-state, `4`-action reduction. -/
def ssUSBase (m : ℕ) (ω : Fin (2 * m + 1)) (act : Fin 4) : ℤ :=
  let N : ℤ := 4 * (m : ℤ) * (m : ℤ)
  if ω.val < m - 1 then
    let k : ℤ := (ω.val : ℤ) + 1
    if act.val = 0 then 2 * ((2 * k + 1) * N - k * (k + 1))
    else if act.val = 1 then 0
    else if act.val = 2 then 2 * (-N - k * (k + 1))
    else 2 * (-k * (k + 1))
  else if ω.val = m - 1 then
    if act.val = 0 then 2 * (-((m : ℤ) + 1) * N + (m : ℤ))
    else if act.val = 1 then 0
    else if act.val = 2 then 2 * (N + (m : ℤ))
    else 2 * (m : ℤ)
  else if ω.val = m then
    if act.val = 1 then 0 else 2
  else
    let i : ℤ := (ω.val : ℤ) - (m : ℤ)
    if act.val = 0 then 2 * (2 * i * N - i * i)
    else if act.val = 1 then -1
    else if act.val = 2 then 2 * (-N - i * i)
    else 2 * (-i * i)

/-- Base integer receiver utility table `u_R^{base}` for the `(2m + 1)`-state, `4`-action reduction. -/
def ssURBase (m A T : ℕ) (ω : Fin (2 * m + 1)) (act : Fin 4) : ℤ :=
  let M : ℤ := 101 * ((A : ℤ) + (T : ℤ)) + 1
  if ω.val < m then
    if act.val = 1 then M else 0
  else if ω.val = m then
    if act.val = 0 then 1
    else if act.val = 1 then -100
    else 0
  else
    if act.val = 0 then 0
    else if act.val = 1 then -100
    else 1

/-- Exact integer sender utility table under the uniform prior (padded to `k ≥ 4` actions). -/
def ssUSInt {m : ℕ} (a : Fin m → ℕ) (T k : ℕ) (ω : Fin (2 * m + 1)) (act : Fin k) : ℤ :=
  if h : act.val < 4 then (ssWeight a T ω : ℤ) * ssUSBase m ω ⟨act.val, h⟩ else 0

/-- Exact integer receiver utility table under the uniform prior (padded to `k ≥ 4` actions with
strictly dominated actions `act ≥ 4` paying `-101 * w_ω < 0 ≤ u_R(ω, 0)`). -/
def ssURInt {m : ℕ} (a : Fin m → ℕ) (T k : ℕ) (ω : Fin (2 * m + 1)) (act : Fin k) : ℤ :=
  if h : act.val < 4 then (ssWeight a T ω : ℤ) * ssURBase m (∑ i, a i) T ω ⟨act.val, h⟩
  else (ssWeight a T ω : ℤ) * (-101)

/-- Core `(2m + 1)`-state, `k`-action uniform-prior integer-payoff reduction game (accepting any
`T ≤ ∑ a_i`, covering both Theorem 3 and Proposition 4). -/
def subsetSumGameCore {m : ℕ} (a : Fin m → ℕ) (T k : ℕ) : CheapTalkGame (2 * m + 1) k where
  μ := fun _ => (1 : ℝ) / (2 * m + 1 : ℕ)
  uS := fun ω act => (ssUSInt a T k ω act : ℝ)
  uR := fun ω act => (ssURInt a T k ω act : ℝ)
  μ_nonneg := fun _ => by positivity
  μ_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (2 * m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    field_simp [ne_of_gt hpos]

/-- Explicit `4`-action uniform-prior integer-payoff reduction game for a `SubsetSumInstance`. -/
def subsetSumGame (inst : SubsetSumInstance) : CheapTalkGame (2 * inst.m + 1) 4 :=
  subsetSumGameCore inst.a inst.T 4

/-- Padded `k`-action uniform-prior integer-payoff reduction game for any `k ≥ 4`. -/
def subsetSumGamePad (inst : SubsetSumInstance) (k : ℕ) (_ : 4 ≤ k) :
    CheapTalkGame (2 * inst.m + 1) k :=
  subsetSumGameCore inst.a inst.T k

/-- Vertex `v_i` on face `F_2` (padded to `k ≥ 4` actions) for item `i : Fin m` (1-indexed `i+1`). -/
private def ssVertex (m k : ℕ) (i : Fin m) (act : Fin k) : ℝ :=
  let N : ℝ := 4 * (m : ℝ) * (m : ℝ)
  let idx : ℝ := (i.val : ℝ) + 1
  if act.val = 0 then idx / N
  else if act.val = 2 then (idx * idx) / N
  else if act.val = 3 then 1 - (idx + idx * idx) / N
  else 0

/-- Apex lottery `e_2` putting mass `1` on action `1` (padded to `k ≥ 4` actions). -/
private def ssApex (k : ℕ) (act : Fin k) : ℝ :=
  if act.val = 1 then 1 else 0

private lemma ssUSBase_dot_eval {m : ℕ} (hm : 3 ≤ m) (x : Fin 4 → ℝ) (hx : ∑ a, x a = 1) :
    let N : ℝ := 4 * (m : ℝ) * (m : ℝ)
    let s : ℝ := 1 - x 1
    let X : ℝ := N * x 0
    let Y : ℝ := N * x 2
    (∀ (k : ℕ) (hk : k < m - 1),
      ∑ a : Fin 4, (ssUSBase m ⟨k, by omega⟩ a : ℝ) * x a =
        2 * ((2 * ((k : ℝ) + 1) + 1) * X - Y - ((k : ℝ) + 1) * (((k : ℝ) + 1) + 1) * s)) ∧
    (∑ a : Fin 4, (ssUSBase m ⟨m - 1, by omega⟩ a : ℝ) * x a =
      2 * (Y - ((m : ℝ) + 1) * X + (m : ℝ) * s)) ∧
    (∑ a : Fin 4, (ssUSBase m ⟨m, by omega⟩ a : ℝ) * x a = 2 * s) ∧
    (∀ i : Fin m,
      ∑ a : Fin 4, (ssUSBase m ⟨m + 1 + i.val, by omega⟩ a : ℝ) * x a =
        -x 1 + 2 * (2 * ((i.val : ℝ) + 1) * X - Y - ((i.val : ℝ) + 1) * ((i.val : ℝ) + 1) * s)) := by
  have hxsum : x 0 + x 1 + x 2 + x 3 = 1 := by simpa [Fin.sum_univ_four] using hx
  have hx3 : x 3 = (1 - x 1) - x 0 - x 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [Fin.sum_univ_four]
    simp [ssUSBase, hk]
    push_cast; rw [hx3]; ring
  · rw [Fin.sum_univ_four]
    simp [ssUSBase]
    push_cast; rw [hx3]; ring
  · rw [Fin.sum_univ_four]
    have h1 : ¬ m < m - 1 := by omega
    have h2 : ¬ m = m - 1 := by omega
    simp [ssUSBase, h1, h2]
    push_cast; rw [hx3]; ring
  · intro i
    rw [Fin.sum_univ_four]
    have h1 : ¬ m + 1 + i.val < m - 1 := by omega
    have h2 : ¬ m + 1 + i.val = m - 1 := by omega
    have h3 : ¬ m + 1 + i.val = m := by omega
    simp [ssUSBase, h1, h2, h3]
    push_cast; rw [hx3]; ring

/-- Core algebraic properties of any 4-action lottery `x` satisfying all `m` guard inequalities
`u_S^{base}(γ_k) · x ≤ 0`:
1. If `x 1 < 1`, then `x 0 > 0`, `x 2 > 0`, `x 3 > 0` (Claim 3).
2. For every item `i : Fin m`, `u_S^{base}(β_i) · x ≤ 0`, with equality iff `x = ssVertex m 4 i`! -/
private lemma ss_guard_cone_bounds {m : ℕ} (hm : 3 ≤ m) (x : Fin 4 → ℝ)
    (hx_nn : ∀ a, 0 ≤ x a) (hx_sum : ∑ a, x a = 1)
    (hguard : ∀ (ω : Fin (2 * m + 1)), ω.val < m →
      ∑ a : Fin 4, (ssUSBase m ω a : ℝ) * x a ≤ 0) :
    (x 1 < 1 → 0 < x 0 ∧ 0 < x 2 ∧ 0 < x 3) ∧
    (∀ i : Fin m, ∑ a : Fin 4, (ssUSBase m ⟨m + 1 + i.val, by omega⟩ a : ℝ) * x a ≤ 0) ∧
    (∀ i : Fin m, ∑ a : Fin 4, (ssUSBase m ⟨m + 1 + i.val, by omega⟩ a : ℝ) * x a = 0 →
      x = ssVertex m 4 i) := by
  obtain ⟨hg_low, hg_top, _, hbeta⟩ := ssUSBase_dot_eval hm x hx_sum
  set N : ℝ := 4 * (m : ℝ) * (m : ℝ)
  set s : ℝ := 1 - x 1
  set X : ℝ := N * x 0
  set Y : ℝ := N * x 2
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hNpos : 0 < N := by dsimp only [N]; nlinarith
  have hs_nn : 0 ≤ s := by
    have h1 := hx_sum; rw [Fin.sum_univ_four] at h1
    linarith [hx_nn 0, hx_nn 2, hx_nn 3]
  have htop : Y ≤ ((m : ℝ) + 1) * X - (m : ℝ) * s := by
    have h := hguard ⟨m - 1, by omega⟩ (by dsimp; omega)
    rw [hg_top] at h; linarith
  have hlow : ∀ (k : ℕ) (hk : k < m - 1),
      (2 * ((k : ℝ) + 1) + 1) * X - ((k : ℝ) + 1) * (((k : ℝ) + 1) + 1) * s ≤ Y := by
    intro k hk
    have h := hguard ⟨k, by omega⟩ (by dsimp; omega)
    rw [hg_low k hk] at h; linarith
  -- From k = 0 (3X - 2s ≤ Y) and k = m - 2 ((2m - 1)X - m(m - 1)s ≤ Y):
  have hlow0 : 3 * X - 2 * s ≤ Y := by
    have h := hlow 0 (by omega); norm_num at h; linarith
  have hlowM : (2 * (m : ℝ) - 1) * X - (m : ℝ) * ((m : ℝ) - 1) * s ≤ Y := by
    have h := hlow (m - 2) (by omega)
    have hcast : ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 := by
      have : (m - 2 : ℕ) + 2 = m := by omega
      have h' : ((m - 2 : ℕ) : ℝ) + 2 = (m : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast] at h
    nlinarith
  have hX_ge : s ≤ X := by nlinarith
  have hX_le : X ≤ (m : ℝ) * s := by nlinarith
  -- Key item bound: 2 * i * X - Y - i^2 * s ≤ 0 for all i ∈ {1..m}, with equality iff X = i*s ∧ Y = i^2*s!
  have hitem_ineq : ∀ i : Fin m,
      2 * ((i.val : ℝ) + 1) * X - Y - ((i.val : ℝ) + 1) * ((i.val : ℝ) + 1) * s ≤ 0 ∧
      (2 * ((i.val : ℝ) + 1) * X - Y - ((i.val : ℝ) + 1) * ((i.val : ℝ) + 1) * s = 0 →
        X = ((i.val : ℝ) + 1) * s ∧ Y = ((i.val : ℝ) + 1) * ((i.val : ℝ) + 1) * s) := by
    intro i
    by_cases hi0 : i.val = 0
    · simp only [hi0, Nat.cast_zero, zero_add]
      exact ⟨by linarith, fun heq => ⟨by linarith, by linarith⟩⟩
    · by_cases him : i.val = m - 1
      · have hcast : (i.val : ℝ) + 1 = (m : ℝ) := by
          have : i.val + 1 = m := by omega
          exact_mod_cast this
        rw [hcast]
        exact ⟨by nlinarith, fun heq => ⟨by nlinarith, by nlinarith⟩⟩
      · have h1 := hlow (i.val - 1) (by omega)
        have h2 := hlow i.val (by omega)
        have hcast : ((i.val - 1 : ℕ) : ℝ) + 1 = (i.val : ℝ) := by
          have : i.val - 1 + 1 = i.val := by omega
          exact_mod_cast this
        rw [hcast] at h1
        set r : ℝ := (i.val : ℝ) + 1
        have h1' : (2 * r - 1) * X - r * (r - 1) * s ≤ Y := by dsimp only [r]; nlinarith
        have h2' : (2 * r + 1) * X - r * (r + 1) * s ≤ Y := h2
        refine ⟨by linarith, fun heq => ⟨by linarith, by nlinarith⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hx1_lt
    have hs_pos : 0 < s := by linarith
    have hX_pos : 0 < X := by linarith
    have hY_pos : 0 < Y := by linarith
    have hY_le : Y ≤ (m : ℝ) * (m : ℝ) * s := by nlinarith
    have hXY_lt : X + Y < N * s := by dsimp only [N]; nlinarith
    have hx0_pos : 0 < x 0 := pos_of_mul_pos_right hX_pos (le_of_lt hNpos)
    have hx2_pos : 0 < x 2 := pos_of_mul_pos_right hY_pos (le_of_lt hNpos)
    have hx3_eq : N * x 3 = N * s - (X + Y) := by
      have h1 := hx_sum; rw [Fin.sum_univ_four] at h1
      dsimp only [s, X, Y]; nlinarith
    have hx3_pos : 0 < x 3 := pos_of_mul_pos_right (by linarith : 0 < N * x 3) (le_of_lt hNpos)
    exact ⟨hx0_pos, hx2_pos, hx3_pos⟩
  · intro i
    rw [hbeta i]
    linarith [hx_nn 1, (hitem_ineq i).1]
  · intro i heq
    rw [hbeta i] at heq
    have hx1_zero : x 1 = 0 := by linarith [hx_nn 1, (hitem_ineq i).1]
    have hitem0 : 2 * ((i.val : ℝ) + 1) * X - Y - ((i.val : ℝ) + 1) * ((i.val : ℝ) + 1) * s = 0 := by linarith
    obtain ⟨hX_eq, hY_eq⟩ := (hitem_ineq i).2 hitem0
    have hs1 : s = 1 := by dsimp only [s]; linarith
    rw [hs1, mul_one] at hX_eq hY_eq
    have hx0 : x 0 = ((i.val : ℝ) + 1) / N := by
      rw [eq_div_iff (ne_of_gt hNpos)]; dsimp only [X] at hX_eq; linarith
    have hx2 : x 2 = (((i.val : ℝ) + 1) * ((i.val : ℝ) + 1)) / N := by
      rw [eq_div_iff (ne_of_gt hNpos)]; dsimp only [Y] at hY_eq; linarith
    have hx3 : x 3 = 1 - (((i.val : ℝ) + 1) + ((i.val : ℝ) + 1) * ((i.val : ℝ) + 1)) / N := by
      have h1 := hx_sum; rw [Fin.sum_univ_four] at h1
      rw [hx0, hx1_zero, hx2] at h1
      rw [add_div]; linarith
    funext a
    fin_cases a <;> simp [ssVertex, hx0, hx1_zero, hx2, hx3, N]

/-- Core completeness construction: given ANY `S ⊆ Fin m` with `∑ i ∈ S, a i = T` (with `m ≥ 3`,
`T > 0`, `k ≥ 4`), build an explicit `(|S| + 1)`-message equilibrium of `subsetSumGameCore a T k`
achieving `(3 * T - A) / (2 * m + 1)`. -/
private lemma ss_core_completeness {m k : ℕ} (hm : 3 ≤ m) (hk : 4 ≤ k)
    (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (T : ℕ) (hT_pos : 0 < T)
    (S : Finset (Fin m)) (hS : ∑ i ∈ S, a i = T) :
    ∃ (σ : Fin (2 * m + 1) → Fin (S.card + 1) → ℝ) (x : Fin (S.card + 1) → Fin k → ℝ),
      IsCheapTalkEq (subsetSumGameCore a T k) σ x ∧
      senderPayoff (subsetSumGameCore a T k) σ x =
        (3 * (T : ℝ) - (∑ i, a i : ℕ)) / (2 * m + 1 : ℕ) := by
  classical
  let eS : Fin S.card ≃ {i : Fin m // i ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  -- Message 0 = apex e_2; message j.succ = vertex v_{eS j}
  let x : Fin (S.card + 1) → Fin k → ℝ :=
    Fin.cases (ssApex k) (fun j => ssVertex m k (eS j).1)
  let σ : Fin (2 * m + 1) → Fin (S.card + 1) → ℝ := fun ω msg =>
    if ω.val < m then
      if msg = 0 then 1 else 0
    else if ω.val = m then
      Fin.cases 0 (fun j => (a (eS j).1 : ℝ) / (T : ℝ)) msg
    else
      let i : Fin m := ⟨ω.val - (m + 1), by omega⟩
      if hi : i ∈ S then
        if msg = (eS.symm ⟨i, hi⟩).succ then 1 else 0
      else
        if msg = 0 then 1 else 0
  have hNpos : (0 : ℝ) < 4 * (m : ℝ) * (m : ℝ) := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hTposR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hv_nn : ∀ (i : Fin m) (act : Fin k), 0 ≤ ssVertex m k i act := by
    intro i act
    dsimp only [ssVertex]
    have hi1 : (1 : ℝ) ≤ (i.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
    have him : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    split_ifs
    · positivity
    · positivity
    · have hle : ((i.val : ℝ) + 1 + ((i.val : ℝ) + 1) * ((i.val : ℝ) + 1)) / (4 * (m : ℝ) * (m : ℝ)) ≤ 1 := by
        rw [div_le_one hNpos]; nlinarith
      linarith
    · rfl
  have hv_sum : ∀ i : Fin m, ∑ act : Fin k, ssVertex m k i act = 1 := by
    intro i
    let f4 : Fin 4 → Fin k := fun a4 => ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩
    have hf4_inj : Function.Injective f4 := fun u v h => Fin.ext (by simpa [f4] using congrArg Fin.val h)
    rw [← Finset.sum_subset (s₁ := Finset.univ.image f4) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun u _ v _ h => hf4_inj h), Fin.sum_univ_four]
      simp [f4, ssVertex]; ring
    · intro act _ hnot
      have hge4 : 4 ≤ act.val := by
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_image.mpr ⟨⟨act.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      dsimp only [ssVertex]; split_ifs with h0 h2 h3 <;> first | omega | rfl
  have ha_sum : ∑ act : Fin k, ssApex k act = 1 := by
    have h1 : (⟨1, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h1]
    have hzero : ∀ act ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin k), ssApex k act = 0 := by
      intro act hact
      have hne : act.val ≠ 1 := fun h => (Finset.ne_of_mem_erase hact) (Fin.ext h)
      simp [ssApex, hne]
    rw [Finset.sum_eq_zero hzero, add_zero]; simp [ssApex]
  -- Evaluate uS(ω) · x msg for any ω and msg!
  have huS_eval : ∀ (ω : Fin (2 * m + 1)) (msg : Fin (S.card + 1)),
      ∑ act : Fin k, (subsetSumGameCore a T k).uS ω act * x msg act =
        (ssWeight a T ω : ℝ) * ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x msg ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩ := by
    intro ω msg
    let f4 : Fin 4 → Fin k := fun a4 => ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩
    have hf4_inj : Function.Injective f4 := fun u v h => Fin.ext (by simpa [f4] using congrArg Fin.val h)
    rw [← Finset.sum_subset (s₁ := Finset.univ.image f4) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun u _ v _ h => hf4_inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a4 _ => ?_
      simp [subsetSumGameCore, ssUSInt, f4, a4.isLt]; ring
    · intro act _ hnot
      have hge4 : ¬act.val < 4 := fun hlt =>
        hnot (Finset.mem_image.mpr ⟨⟨act.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [subsetSumGameCore, ssUSInt, hge4]
  have hbase_apex : ∀ ω : Fin (2 * m + 1),
      ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * ssApex k ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩ =
        if ω.val ≤ m then 0 else -1 := by
    intro ω
    rw [Fin.sum_univ_four]
    simp [ssApex, ssUSBase]
    split_ifs <;> first | omega | norm_num
  have hbase_vert : ∀ (ω : Fin (2 * m + 1)) (j : Fin m),
      ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * ssVertex m k j ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩ =
        if ω.val < m - 1 then
          -2 * (((j.val : ℝ) + 1) - ((ω.val : ℝ) + 1)) * (((j.val : ℝ) + 1) - ((ω.val : ℝ) + 2))
        else if ω.val = m - 1 then
          2 * (((j.val : ℝ) + 1) - 1) * (((j.val : ℝ) + 1) - (m : ℝ))
        else if ω.val = m then 2
        else -2 * (((j.val : ℝ) + 1) - ((ω.val : ℝ) - (m : ℝ))) ^ 2 := by
    intro ω j
    let xv : Fin 4 → ℝ := fun a4 => ssVertex m k j ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩
    have hxv_sum : ∑ a4 : Fin 4, xv a4 = 1 := by
      rw [Fin.sum_univ_four]; simp [xv, ssVertex]; ring
    obtain ⟨hgl, hgt, hrho, hbet⟩ := ssUSBase_dot_eval hm xv hxv_sum
    have hxv0 : 4 * (m : ℝ) * (m : ℝ) * xv 0 = (j.val : ℝ) + 1 := by
      simp only [xv, ssVertex]; norm_num; exact mul_div_cancel₀ _ (ne_of_gt hNpos)
    have hxv1 : xv 1 = 0 := by simp [xv, ssVertex]
    have hxv2 : 4 * (m : ℝ) * (m : ℝ) * xv 2 = ((j.val : ℝ) + 1) * ((j.val : ℝ) + 1) := by
      simp only [xv, ssVertex]; norm_num; exact mul_div_cancel₀ _ (ne_of_gt hNpos)
    by_cases h1 : ω.val < m - 1
    · rw [if_pos h1]
      have := hgl ω.val h1
      rw [show (⟨ω.val, _⟩ : Fin (2 * m + 1)) = ω from Fin.ext rfl] at this
      rw [this, hxv0, hxv1, hxv2]; ring
    · rw [if_neg h1]
      by_cases h2 : ω.val = m - 1
      · rw [if_pos h2]
        have := hgt
        rw [show (⟨m - 1, _⟩ : Fin (2 * m + 1)) = ω from Fin.ext h2.symm] at this
        rw [this, hxv0, hxv1, hxv2]; ring
      · rw [if_neg h2]
        by_cases h3 : ω.val = m
        · rw [if_pos h3]
          have := hrho
          rw [show (⟨m, _⟩ : Fin (2 * m + 1)) = ω from Fin.ext h3.symm] at this
          rw [this, hxv1]; ring
        · rw [if_neg h3]
          let ii : Fin m := ⟨ω.val - (m + 1), by omega⟩
          have := hbet ii
          rw [show (⟨m + 1 + ii.val, _⟩ : Fin (2 * m + 1)) = ω from Fin.ext (by simp [ii]; omega)] at this
          have hcast : (ii.val : ℝ) + 1 = (ω.val : ℝ) - (m : ℝ) := by
            have : ii.val + 1 + m = ω.val := by simp [ii]; omega
            have h' : (ii.val : ℝ) + 1 + (m : ℝ) = (ω.val : ℝ) := by exact_mod_cast this
            linarith
          rw [this, hxv0, hxv1, hxv2, hcast]; ring
  have hwt_pos : ∀ ω : Fin (2 * m + 1), 0 < (ssWeight a T ω : ℝ) := by
    intro ω; exact Nat.cast_pos.mpr (by
      dsimp only [ssWeight]; split_ifs
      · omega
      · exact hT_pos
      · exact ha _)
  -- Verify all 6 equilibrium conditions + exact payoff!
  refine ⟨σ, x, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- σ_nonneg
    intro ω msg; dsimp only [σ]
    split_ifs
    · positivity
    · rfl
    · refine Fin.cases (le_refl 0) (fun j => div_nonneg (Nat.cast_nonneg _) (le_of_lt hTposR)) msg
    · positivity
    · rfl
    · positivity
    · rfl
  · -- σ_sum
    intro ω; dsimp only [σ]
    split_ifs with h1 h2 h3
    · simp
    · rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, zero_add]
      have hsumS : ∑ j : Fin S.card, (a (eS j).1 : ℝ) = (T : ℝ) := by
        rw [← hS]; push_cast
        rw [← Finset.sum_coe_sort S (fun i => (a i : ℝ))]
        exact Equiv.sum_comp eS (fun i : {i : Fin m // i ∈ S} => (a i.1 : ℝ))
      simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hsumS, mul_inv_cancel₀ (ne_of_gt hTposR)]
    · simp
    · simp
  · -- x_nonneg
    intro msg act
    refine Fin.cases ?_ (fun j => hv_nn (eS j).1 act) msg
    simp only [x, Fin.cases_zero, ssApex]; split_ifs <;> norm_num
  · -- x_sum
    intro msg
    refine Fin.cases ha_sum (fun j => hv_sum (eS j).1) msg
  · -- senderIC
    intro ω msg msg' hpos
    rw [huS_eval ω msg', huS_eval ω msg]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hwt_pos ω))
    have hval_msg : ∀ (m0 : Fin (S.card + 1)),
        ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x m0 ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩ =
          Fin.cases (if ω.val ≤ m then (0 : ℝ) else -1)
            (fun j =>
              if ω.val < m - 1 then
                -2 * (((eS j).1.val : ℝ) + 1 - ((ω.val : ℝ) + 1)) * (((eS j).1.val : ℝ) + 1 - ((ω.val : ℝ) + 2))
              else if ω.val = m - 1 then
                2 * (((eS j).1.val : ℝ) + 1 - 1) * (((eS j).1.val : ℝ) + 1 - (m : ℝ))
              else if ω.val = m then 2
              else -2 * (((eS j).1.val : ℝ) + 1 - ((ω.val : ℝ) - (m : ℝ))) ^ 2) m0 := by
      intro m0
      refine Fin.cases (hbase_apex ω) (fun j => hbase_vert ω (eS j).1) m0
    rw [hval_msg msg', hval_msg msg]
    -- Case split on ω: guard (< m), budget (= m), item (> m)
    by_cases h1 : ω.val < m
    · have hmsg0 : msg = 0 := by
        dsimp only [σ] at hpos; rw [if_pos h1] at hpos
        by_contra hne; simp [hne] at hpos
      rw [hmsg0, Fin.cases_zero, if_pos (by omega)]
      refine Fin.cases (by simp) (fun j => ?_) msg'
      simp only [Fin.cases_succ]
      by_cases hlt : ω.val < m - 1
      · rw [if_pos hlt]
        have hnat : ((eS j).1.val + 1 ≤ ω.val + 1) ∨ (ω.val + 2 ≤ (eS j).1.val + 1) := by omega
        rcases hnat with ha' | hb'
        · have h1' : ((eS j).1.val : ℝ) + 1 ≤ (ω.val : ℝ) + 1 := by exact_mod_cast ha'
          nlinarith
        · have h2' : (ω.val : ℝ) + 2 ≤ ((eS j).1.val : ℝ) + 1 := by exact_mod_cast hb'
          nlinarith
      · have heq : ω.val = m - 1 := by omega
        rw [if_neg hlt, if_pos heq]
        have hge : (1 : ℝ) ≤ ((eS j).1.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (eS j).1.val]
        have hle : ((eS j).1.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (eS j).1.isLt
        nlinarith
    · by_cases h2 : ω.val = m
      · have hmsg_ne0 : msg ≠ 0 := by
          intro h0; dsimp only [σ] at hpos; rw [if_neg h1, if_pos h2, h0, Fin.cases_zero] at hpos; linarith
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hmsg_ne0
        have hm_not_lt : ¬m < m - 1 := by omega
        have hm_not_eq : ¬m = m - 1 := by omega
        simp only [Fin.cases_succ, h2, hm_not_lt, hm_not_eq, ↓reduceIte]
        refine Fin.cases (by rw [Fin.cases_zero, if_pos (le_refl m)]; norm_num) (fun j' => ?_) msg'
        simp only [Fin.cases_succ, hm_not_lt, hm_not_eq, ↓reduceIte]
        exact le_refl 2
      · -- Item state β_i
        let i : Fin m := ⟨ω.val - (m + 1), by omega⟩
        have hlt1 : ¬ω.val < m - 1 := by omega
        have heq1 : ¬ω.val = m - 1 := by omega
        have hle_m : ¬ω.val ≤ m := by omega
        have hi_cast : (ω.val : ℝ) - (m : ℝ) = (i.val : ℝ) + 1 := by
          have : i.val + 1 + m = ω.val := by simp [i]; omega
          have h' : (i.val : ℝ) + 1 + (m : ℝ) = (ω.val : ℝ) := by exact_mod_cast this
          linarith
        by_cases hiS : i ∈ S
        · have hmsg_eq : msg = (eS.symm ⟨i, hiS⟩).succ := by
            dsimp only [σ] at hpos; rw [if_neg h1, if_neg h2] at hpos
            change (if hi : i ∈ S then if msg = (eS.symm ⟨i, hi⟩).succ then (1 : ℝ) else 0
              else if msg = 0 then 1 else 0) > 0 at hpos
            rw [dif_pos hiS] at hpos
            by_contra hne; simp [hne] at hpos
          rw [hmsg_eq]
          simp only [Fin.cases_succ, hlt1, heq1, h2, ↓reduceIte, eS.apply_symm_apply, hi_cast, sub_self,
            sq, mul_zero]
          refine Fin.cases (by rw [if_neg hle_m]; norm_num) (fun j' => ?_) msg'
          simp only [Fin.cases_succ, hlt1, heq1, h2, ↓reduceIte, hi_cast]
          nlinarith [sq_nonneg (((eS j').1.val : ℝ) + 1 - ((i.val : ℝ) + 1))]
        · have hmsg0 : msg = 0 := by
            dsimp only [σ] at hpos; rw [if_neg h1, if_neg h2] at hpos
            change (if hi : i ∈ S then if msg = (eS.symm ⟨i, hi⟩).succ then (1 : ℝ) else 0
              else if msg = 0 then 1 else 0) > 0 at hpos
            rw [dif_neg hiS] at hpos
            by_contra hne; simp [hne] at hpos
          rw [hmsg0, Fin.cases_zero, if_neg hle_m]
          refine Fin.cases (by simp) (fun j' => ?_) msg'
          simp only [Fin.cases_succ, hlt1, heq1, h2, ↓reduceIte, hi_cast]
          have hne_idx : (eS j').1.val ≠ i.val := fun h => hiS (Fin.ext h ▸ (eS j').2)
          have hdiff_ge1 : (1 : ℝ) ≤ |((eS j').1.val : ℝ) + 1 - ((i.val : ℝ) + 1)| := by
            have : (eS j').1.val + 1 ≤ i.val ∨ i.val + 1 ≤ (eS j').1.val := by omega
            rcases this with ha' | hb'
            · have h' : ((eS j').1.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast ha'
              rw [abs_of_nonpos (by linarith)]; linarith
            · have h' : (i.val : ℝ) + 1 ≤ ((eS j').1.val : ℝ) := by exact_mod_cast hb'
              rw [abs_of_nonneg (by linarith)]; linarith
          have hsq_ge1 : (1 : ℝ) ≤ (((eS j').1.val : ℝ) + 1 - ((i.val : ℝ) + 1)) ^ 2 := by
            rw [← sq_abs]; nlinarith
          nlinarith
  · -- receiverOb
    intro msg act act' hpos
    have hμpos : (0 : ℝ) < (1 : ℝ) / (2 * m + 1 : ℕ) := by positivity
    -- Cancel common positive factor μ = 1 / (2m + 1)
    have hcancel : ∀ b : Fin k,
        ∑ ω : Fin (2 * m + 1), (subsetSumGameCore a T k).μ ω * σ ω msg * (subsetSumGameCore a T k).uR ω b =
          ((1 : ℝ) / (2 * m + 1 : ℕ)) *
            ∑ ω : Fin (2 * m + 1), σ ω msg * (ssURInt a T k ω b : ℝ) := by
      intro b; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by
        simp [subsetSumGameCore]; ring
    rw [hcancel act', hcancel act]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hμpos)
    revert hpos
    refine Fin.cases ?_ (fun j => ?_) msg
    · -- msg = 0 (apex e_2): only act.val = 1 has x 0 act > 0!
      intro hpos
      have hact1 : act.val = 1 := by
        dsimp only [x, Fin.cases_zero, ssApex] at hpos
        by_contra hne; simp [hne] at hpos
      have hsum_guard : ∑ ω ∈ Finset.univ.filter (fun ω : Fin (2 * m + 1) => ω.val < m),
          σ ω 0 * ((ssURInt a T k ω act : ℝ) - (ssURInt a T k ω act' : ℝ)) ≥
          if act'.val = 1 then 0 else (m : ℝ) * (101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1) := by
        have hcard_g : (Finset.univ.filter (fun ω : Fin (2 * m + 1) => ω.val < m)).card = m := by
          let emb : Fin m → Fin (2 * m + 1) := fun i => ⟨i.val, by omega⟩
          have hemb_inj : Function.Injective emb := fun u v h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
          have himg : Finset.univ.filter (fun ω : Fin (2 * m + 1) => ω.val < m) = Finset.univ.image emb := by
            ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
            exact ⟨fun h => ⟨⟨ω.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt⟩
          rw [himg, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
        by_cases ha'1 : act'.val = 1
        · rw [if_pos ha'1]
          have heq : act' = act := Fin.ext (ha'1.trans hact1.symm)
          rw [heq]; simp
        · rw [if_neg ha'1]
          have hterm : ∀ ω ∈ Finset.univ.filter (fun ω : Fin (2 * m + 1) => ω.val < m),
              (101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1) ≤
                σ ω 0 * ((ssURInt a T k ω act : ℝ) - (ssURInt a T k ω act' : ℝ)) := by
            intro ω hω
            have hlt : ω.val < m := (Finset.mem_filter.mp hω).2
            have hσ1 : σ ω 0 = 1 := by simp [σ, hlt]
            have hw1 : ssWeight a T ω = 1 := by simp [ssWeight, hlt]
            have hact_val : (ssURInt a T k ω act : ℝ) = 101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1 := by
              have hlt4 : act.val < 4 := by omega
              simp [ssURInt, dif_pos hlt4, hw1, ssURBase, hlt, hact1]
            have hact'_le : (ssURInt a T k ω act' : ℝ) ≤ 0 := by
              dsimp only [ssURInt]; split_ifs with hlt4
              · simp [hw1, ssURBase, hlt, ha'1]
              · simp [hw1]
            rw [hσ1, one_mul, hact_val]; linarith
          have hsum := Finset.sum_le_sum hterm
          simp only [Finset.sum_const, hcard_g, nsmul_eq_mul] at hsum
          exact hsum
      have hsum_non_guard : ∑ ω ∈ Finset.univ.filter (fun ω : Fin (2 * m + 1) => ¬ω.val < m),
          σ ω 0 * ((ssURInt a T k ω act' : ℝ) - (ssURInt a T k ω act : ℝ)) ≤
          if act'.val = 1 then 0 else 101 * ((∑ i, a i : ℕ) : ℝ) := by
        by_cases ha'1 : act'.val = 1
        · rw [if_pos ha'1, show act' = act from Fin.ext (ha'1.trans hact1.symm)]; simp
        · rw [if_neg ha'1]
          let embI : Fin m → Fin (2 * m + 1) := fun i => ⟨m + 1 + i.val, by omega⟩
          have hsub_le : ∑ ω ∈ Finset.univ.filter (fun ω : Fin (2 * m + 1) => ¬ω.val < m),
              σ ω 0 * ((ssURInt a T k ω act' : ℝ) - (ssURInt a T k ω act : ℝ)) ≤
              ∑ ω ∈ Finset.univ.image embI, (101 : ℝ) * (ssWeight a T ω : ℝ) := by
            have hzero_m : σ ⟨m, by omega⟩ 0 * ((ssURInt a T k ⟨m, by omega⟩ act' : ℝ) -
                (ssURInt a T k ⟨m, by omega⟩ act : ℝ)) = 0 := by
              have hσ0 : σ ⟨m, by omega⟩ 0 = 0 := by simp [σ]
              rw [hσ0, zero_mul]
            have hsplit : Finset.univ.filter (fun ω : Fin (2 * m + 1) => ¬ω.val < m) =
                insert ⟨m, by omega⟩ (Finset.univ.image embI) := by
              ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_image, embI]
              constructor
              · intro hge
                by_cases hm' : ω.val = m
                · exact Or.inl (Fin.ext hm')
                · exact Or.inr ⟨⟨ω.val - (m + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩
              · rintro (rfl | ⟨i, rfl⟩) <;> dsimp <;> omega
            have hnotmem : (⟨m, by omega⟩ : Fin (2 * m + 1)) ∉ Finset.univ.image embI := by
              simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              intro i h; have := congrArg Fin.val h; simp [embI] at this; omega
            rw [hsplit, Finset.sum_insert hnotmem, hzero_m, zero_add]
            refine Finset.sum_le_sum fun ω hω => ?_
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hω
            have hge1 : ¬(embI i).val < m := by simp [embI]; omega
            have hne_m : ¬(embI i).val = m := by simp [embI]; omega
            have hact_val : (ssURInt a T k (embI i) act : ℝ) = (ssWeight a T (embI i) : ℝ) * (-100) := by
              have hlt4 : act.val < 4 := by omega
              simp [ssURInt, dif_pos hlt4, ssURBase, hge1, hne_m, hact1]
            have hact'_le : (ssURInt a T k (embI i) act' : ℝ) ≤ (ssWeight a T (embI i) : ℝ) * 1 := by
              have hw_nn : (0 : ℝ) ≤ (ssWeight a T (embI i) : ℝ) := Nat.cast_nonneg _
              dsimp only [ssURInt]; split_ifs with hlt4
              · simp only [ssURBase, hge1, hne_m, ↓reduceIte]
                split_ifs <;> push_cast <;> nlinarith
              · push_cast; nlinarith
            have hσ_le : σ (embI i) 0 ≤ 1 := by
              dsimp only [σ, embI]; split_ifs <;> norm_num
            have hσ_nn : 0 ≤ σ (embI i) 0 := by
              dsimp only [σ, embI]; split_ifs <;> norm_num
            have hw_nn : (0 : ℝ) ≤ (ssWeight a T (embI i) : ℝ) := Nat.cast_nonneg _
            nlinarith
          have himg_sum : ∑ ω ∈ Finset.univ.image embI, (101 : ℝ) * (ssWeight a T ω : ℝ) =
              101 * ((∑ i, a i : ℕ) : ℝ) := by
            rw [Finset.sum_image (fun u _ v _ h => Fin.ext (by have := congrArg Fin.val h; simp [embI] at this; omega))]
            rw [← Finset.mul_sum]; congr 1; push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : ¬(embI i).val < m := by simp [embI]; omega
            have h2 : ¬(embI i).val = m := by simp [embI]; omega
            simp [ssWeight, embI, h1, h2]
          linarith
      have htotal_split : ∑ ω : Fin (2 * m + 1), σ ω 0 * ((ssURInt a T k ω act : ℝ) - (ssURInt a T k ω act' : ℝ)) =
          (∑ ω ∈ Finset.univ.filter (fun ω : Fin (2 * m + 1) => ω.val < m),
            σ ω 0 * ((ssURInt a T k ω act : ℝ) - (ssURInt a T k ω act' : ℝ))) -
          (∑ ω ∈ Finset.univ.filter (fun ω : Fin (2 * m + 1) => ¬ω.val < m),
            σ ω 0 * ((ssURInt a T k ω act' : ℝ) - (ssURInt a T k ω act : ℝ))) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Fin (2 * m + 1) => ω.val < m)]
        have hneg : ∑ ω ∈ Finset.univ.filter (fun ω : Fin (2 * m + 1) => ¬ω.val < m),
            σ ω 0 * ((ssURInt a T k ω act : ℝ) - (ssURInt a T k ω act' : ℝ)) =
            -(∑ ω ∈ Finset.univ.filter (fun ω : Fin (2 * m + 1) => ¬ω.val < m),
              σ ω 0 * ((ssURInt a T k ω act' : ℝ) - (ssURInt a T k ω act : ℝ))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ω _ => by ring
        linarith
      have hdiff_nn : 0 ≤ ∑ ω : Fin (2 * m + 1), σ ω 0 * ((ssURInt a T k ω act : ℝ) - (ssURInt a T k ω act' : ℝ)) := by
        rw [htotal_split]
        by_cases ha'1 : act'.val = 1
        · simp only [if_pos ha'1] at hsum_guard hsum_non_guard; linarith
        · simp only [if_neg ha'1] at hsum_guard hsum_non_guard
          have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hA_nn : (0 : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
      have hsub_eq : ∑ ω : Fin (2 * m + 1), σ ω 0 * ((ssURInt a T k ω act : ℝ) - (ssURInt a T k ω act' : ℝ)) =
          (∑ ω : Fin (2 * m + 1), σ ω 0 * (ssURInt a T k ω act : ℝ)) -
          (∑ ω : Fin (2 * m + 1), σ ω 0 * (ssURInt a T k ω act' : ℝ)) := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
      linarith
    · -- msg = j.succ (vertex v_{eS j}): only ω = ρ_0 and ω = β_{eS j} put mass here!
      intro hpos
      set i := (eS j).1
      have hiS : i ∈ S := (eS j).2
      have hact_supp : act.val = 0 ∨ act.val = 2 ∨ act.val = 3 := by
        dsimp only [x, Fin.cases_succ, ssVertex] at hpos
        by_contra hnot; push Not at hnot
        simp [hnot.1, hnot.2.1, hnot.2.2] at hpos
      let ω_rho : Fin (2 * m + 1) := ⟨m, by omega⟩
      let ω_beta : Fin (2 * m + 1) := ⟨m + 1 + i.val, by omega⟩
      have hne_rb : ω_rho ≠ ω_beta := fun h => by have := congrArg Fin.val h; simp [ω_rho, ω_beta] at this; omega
      have hsum_two : ∀ b : Fin k,
          ∑ ω : Fin (2 * m + 1), σ ω j.succ * (ssURInt a T k ω b : ℝ) =
            ((a i : ℝ) / (T : ℝ)) * (ssURInt a T k ω_rho b : ℝ) + (ssURInt a T k ω_beta b : ℝ) := by
        intro b
        rw [← Finset.sum_subset (s₁ := {ω_rho, ω_beta}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne_rb]
          have hσr : σ ω_rho j.succ = (a i : ℝ) / (T : ℝ) := by
            dsimp only [σ, ω_rho]; simp [i]
          have hσb : σ ω_beta j.succ = 1 := by
            have h1 : ¬ω_beta.val < m := by simp [ω_beta]; omega
            have h2 : ¬ω_beta.val = m := by simp [ω_beta]; omega
            have hi_eq : (⟨ω_beta.val - (m + 1), by omega⟩ : Fin m) = i := Fin.ext (by simp [ω_beta])
            dsimp only [σ]; rw [if_neg h1, if_neg h2]
            change (if hi : (⟨ω_beta.val - (m + 1), _⟩ : Fin m) ∈ S then
              if j.succ = (eS.symm ⟨_, hi⟩).succ then 1 else 0 else _) = 1
            have hsym : eS.symm ⟨⟨ω_beta.val - (m + 1), by omega⟩, hi_eq.symm ▸ hiS⟩ = j := by
              apply eS.injective; rw [eS.apply_symm_apply]; exact Subtype.ext hi_eq
            rw [dif_pos (hi_eq.symm ▸ hiS), if_pos (congrArg Fin.succ hsym.symm)]
          rw [hσr, hσb, one_mul]
        · intro ω _ hnot
          have hnr : ω ≠ ω_rho := fun h => hnot (by simp [h])
          have hnb : ω ≠ ω_beta := fun h => hnot (by simp [h])
          have hσ0 : σ ω j.succ = 0 := by
            dsimp only [σ]
            by_cases h1 : ω.val < m
            · simp [h1]
            · rw [if_neg h1]
              have h2 : ¬ω.val = m := fun h => hnr (Fin.ext h)
              rw [if_neg h2]
              split_ifs with hi' heq'
              · exfalso; apply hnb
                have hjeq : j = eS.symm ⟨⟨ω.val - (m + 1), by omega⟩, hi'⟩ := Fin.succ_injective _ heq'
                have hsub := congrArg (fun u => (eS u).1.val) hjeq
                rw [eS.apply_symm_apply] at hsub
                exact Fin.ext (by dsimp only [ω_beta, i] at hsub ⊢; omega)
              · rfl
              · exfalso; exact Fin.succ_ne_zero j ‹j.succ = 0›
              · rfl
          rw [hσ0, zero_mul]
      rw [hsum_two act', hsum_two act]
      -- Evaluate at ω_rho (weight T) and ω_beta (weight a i):
      have hw_r : ssWeight a T ω_rho = T := by simp [ssWeight, ω_rho]
      have hw_b : ssWeight a T ω_beta = a i := by
        have h1 : ¬ω_beta.val < m := by simp [ω_beta]; omega
        have h2 : ¬ω_beta.val = m := by simp [ω_beta]; omega
        simp [ssWeight, ω_beta, h1, h2]
      have hact_val : ((a i : ℝ) / (T : ℝ)) * (ssURInt a T k ω_rho act : ℝ) + (ssURInt a T k ω_beta act : ℝ) = (a i : ℝ) := by
        have hlt4 : act.val < 4 := by omega
        have h1 : ¬ω_beta.val < m := by simp [ω_beta]; omega
        have h2 : ¬ω_beta.val = m := by simp [ω_beta]; omega
        simp only [ssURInt, dif_pos hlt4, hw_r, hw_b, ssURBase, ω_rho, h1, h2, lt_irrefl, ↓reduceIte]
        rcases hact_supp with h0 | h2' | h3'
        · simp [h0]; field_simp [ne_of_gt hTposR]
        · simp [h2']
        · simp [h3']
      have hact'_le : ((a i : ℝ) / (T : ℝ)) * (ssURInt a T k ω_rho act' : ℝ) + (ssURInt a T k ω_beta act' : ℝ) ≤ (a i : ℝ) := by
        have h1 : ¬ω_beta.val < m := by simp [ω_beta]; omega
        have h2 : ¬ω_beta.val = m := by simp [ω_beta]; omega
        have hai_nn : (0 : ℝ) ≤ (a i : ℝ) := Nat.cast_nonneg _
        dsimp only [ssURInt]; split_ifs with hlt4
        · simp only [hw_r, hw_b, ssURBase, ω_rho, h1, h2, lt_irrefl, ↓reduceIte]
          by_cases ha0 : act'.val = 0
          · simp [ha0]; field_simp [ne_of_gt hTposR]; linarith
          · by_cases ha1 : act'.val = 1
            · simp [ha1]; field_simp [ne_of_gt hTposR]; nlinarith
            · simp [ha0, ha1]
        · simp only [hw_r, hw_b]; push_cast; field_simp [ne_of_gt hTposR]; nlinarith
      linarith
  · -- Exact sender payoff = (3 * T - A) / (2 * m + 1)
    simp only [senderPayoff, subsetSumGameCore]
    have hfactor : ∀ ω : Fin (2 * m + 1),
        ∑ msg : Fin (S.card + 1), (1 : ℝ) / (2 * m + 1 : ℕ) * σ ω msg *
          ∑ act : Fin k, (ssUSInt a T k ω act : ℝ) * x msg act =
        ((1 : ℝ) / (2 * m + 1 : ℕ)) *
          if ω.val < m then 0
          else if ω.val = m then 2 * (T : ℝ)
          else if (⟨ω.val - (m + 1), by omega⟩ : Fin m) ∈ S then 0
          else -(a ⟨ω.val - (m + 1), by omega⟩ : ℝ) := by
      intro ω
      have hpull : ∑ msg : Fin (S.card + 1), (1 : ℝ) / (2 * m + 1 : ℕ) * σ ω msg *
          ∑ act : Fin k, (ssUSInt a T k ω act : ℝ) * x msg act =
          ((1 : ℝ) / (2 * m + 1 : ℕ)) *
            ∑ msg : Fin (S.card + 1), σ ω msg * ∑ act : Fin k, (subsetSumGameCore a T k).uS ω act * x msg act := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun msg _ => by simp [subsetSumGameCore]; ring
      rw [hpull]; congr 1
      simp_rw [huS_eval ω]
      by_cases h1 : ω.val < m
      · rw [if_pos h1]
        have hsum : ∑ msg : Fin (S.card + 1), σ ω msg *
            ((ssWeight a T ω : ℝ) * ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x msg ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩) =
            (ssWeight a T ω : ℝ) * ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x 0 ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (S.card + 1)))]
          have h0 : σ ω 0 = 1 := by simp [σ, h1]
          have hrest : ∑ msg ∈ Finset.univ.erase (0 : Fin (S.card + 1)), σ ω msg *
              ((ssWeight a T ω : ℝ) * ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x msg ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩) = 0 := by
            refine Finset.sum_eq_zero fun msg hmsg => ?_
            have hne := Finset.ne_of_mem_erase hmsg
            simp [σ, h1, hne]
          rw [h0, one_mul, hrest, add_zero]
        rw [hsum, show x 0 = ssApex k from rfl, hbase_apex ω, if_pos (by omega), mul_zero]
      · rw [if_neg h1]
        by_cases h2 : ω.val = m
        · rw [if_pos h2, Fin.sum_univ_succ]
          have h0 : σ ω 0 = 0 := by simp [σ, h1, h2]
          rw [h0, zero_mul, zero_add]
          have hw : ssWeight a T ω = T := by simp [ssWeight, h1, h2]
          have hterm : ∀ j : Fin S.card, σ ω j.succ * ((ssWeight a T ω : ℝ) *
              ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x j.succ ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩) =
              2 * (a (eS j).1 : ℝ) := by
            intro j
            have hσj : σ ω j.succ = (a (eS j).1 : ℝ) / (T : ℝ) := by simp [σ, h1, h2]
            have hlt1 : ¬ω.val < m - 1 := by omega
            have heq1 : ¬ω.val = m - 1 := by omega
            rw [hσj, hw, show x j.succ = ssVertex m k (eS j).1 from rfl, hbase_vert ω (eS j).1,
              if_neg hlt1, if_neg heq1, if_pos h2]
            field_simp [ne_of_gt hTposR]
          simp_rw [hterm, ← Finset.mul_sum]
          have hsumS : ∑ j : Fin S.card, (a (eS j).1 : ℝ) = (T : ℝ) := by
            rw [← hS]; push_cast
            rw [← Finset.sum_coe_sort S (fun i => (a i : ℝ))]
            exact Equiv.sum_comp eS (fun i : {i : Fin m // i ∈ S} => (a i.1 : ℝ))
          rw [hsumS]
        · rw [if_neg h2]
          let i : Fin m := ⟨ω.val - (m + 1), by omega⟩
          have hw : ssWeight a T ω = a i := by simp [ssWeight, h1, h2, i]
          by_cases hiS : i ∈ S
          · rw [if_pos hiS]
            let j0 := (eS.symm ⟨i, hiS⟩).succ
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
            have hσj0 : σ ω j0 = 1 := by
              dsimp only [σ]; rw [if_neg h1, if_neg h2]; change (if hi : i ∈ S then if j0 = (eS.symm ⟨i, hi⟩).succ then 1 else 0 else _) = 1
              rw [dif_pos hiS, if_pos rfl]
            have hrest : ∑ msg ∈ Finset.univ.erase j0, σ ω msg *
                ((ssWeight a T ω : ℝ) * ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x msg ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩) = 0 := by
              refine Finset.sum_eq_zero fun msg hmsg => ?_
              have hne := Finset.ne_of_mem_erase hmsg
              have hσ0 : σ ω msg = 0 := by
                dsimp only [σ]; rw [if_neg h1, if_neg h2]
                change (if hi : i ∈ S then if msg = (eS.symm ⟨i, hi⟩).succ then 1 else 0 else _) = 0
                rw [dif_pos hiS, if_neg hne]
              rw [hσ0, zero_mul]
            have hlt1 : ¬ω.val < m - 1 := by omega
            have heq1 : ¬ω.val = m - 1 := by omega
            have hcast : (i.val : ℝ) + 1 = (ω.val : ℝ) - (m : ℝ) := by
              have : i.val + 1 + m = ω.val := by simp [i]; omega
              have h' : (i.val : ℝ) + 1 + (m : ℝ) = (ω.val : ℝ) := by exact_mod_cast this
              linarith
            rw [hσj0, one_mul, hrest, add_zero, show x j0 = ssVertex m k i from by simp [x, j0],
              hbase_vert ω i, if_neg hlt1, if_neg heq1, if_neg h2, hcast, sub_self, sq, mul_zero, mul_zero, mul_zero]
          · rw [if_neg hiS]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (S.card + 1)))]
            have hσ0 : σ ω 0 = 1 := by
              dsimp only [σ]; rw [if_neg h1, if_neg h2]
              change (if hi : i ∈ S then _ else if (0 : Fin (S.card + 1)) = 0 then 1 else 0) = 1
              rw [dif_neg hiS, if_pos rfl]
            have hrest : ∑ msg ∈ Finset.univ.erase (0 : Fin (S.card + 1)), σ ω msg *
                ((ssWeight a T ω : ℝ) * ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x msg ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩) = 0 := by
              refine Finset.sum_eq_zero fun msg hmsg => ?_
              have hne := Finset.ne_of_mem_erase hmsg
              have hσ0' : σ ω msg = 0 := by
                dsimp only [σ]; rw [if_neg h1, if_neg h2]
                change (if hi : i ∈ S then _ else if msg = 0 then 1 else 0) = 0
                rw [dif_neg hiS, if_neg hne]
              rw [hσ0', zero_mul]
            rw [hσ0, one_mul, hrest, add_zero, hw, show x 0 = ssApex k from rfl, hbase_apex ω,
              if_neg (by omega)]; ring
    simp_rw [hfactor, ← Finset.mul_sum]
    rw [one_div_mul_eq_div]
    congr 1
    -- Split sum over Fin (2m + 1) into guards (< m), budget (= m), and items (> m)
    let embG : Fin m → Fin (2 * m + 1) := fun i => ⟨i.val, by omega⟩
    let embI : Fin m → Fin (2 * m + 1) := fun i => ⟨m + 1 + i.val, by omega⟩
    have hsplit : (Finset.univ : Finset (Fin (2 * m + 1))) =
        Finset.univ.image embG ∪ insert ⟨m, by omega⟩ (Finset.univ.image embI) := by
      ext ω; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        true_and, true_iff, embG, embI]
      by_cases h1 : ω.val < m
      · exact Or.inl ⟨⟨ω.val, h1⟩, Fin.ext rfl⟩
      · by_cases h2 : ω.val = m
        · exact Or.inr (Or.inl (Fin.ext h2))
        · exact Or.inr (Or.inr ⟨⟨ω.val - (m + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩)
    have hdisj1 : Disjoint (Finset.univ.image embG) (insert ⟨m, by omega⟩ (Finset.univ.image embI)) := by
      rw [Finset.disjoint_left]
      intro ω h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
      rcases h2 with heq | ⟨j, heq⟩
      · have := congrArg Fin.val heq; simp [embG] at this; omega
      · have := congrArg Fin.val heq; simp [embG, embI] at this; omega
    have hnotmem : (⟨m, by omega⟩ : Fin (2 * m + 1)) ∉ Finset.univ.image embI := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i h; have := congrArg Fin.val h; simp [embI] at this; omega
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hnotmem]
    have hG0 : ∑ ω ∈ Finset.univ.image embG,
        (if ω.val < m then (0 : ℝ) else if ω.val = m then 2 * (T : ℝ)
         else if (⟨ω.val - (m + 1), by omega⟩ : Fin m) ∈ S then 0 else -(a ⟨ω.val - (m + 1), by omega⟩ : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun ω hω => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hω
      simp [embG, i.isLt]
    have hI_val : ∑ ω ∈ Finset.univ.image embI,
        (if ω.val < m then (0 : ℝ) else if ω.val = m then 2 * (T : ℝ)
         else if (⟨ω.val - (m + 1), by omega⟩ : Fin m) ∈ S then 0 else -(a ⟨ω.val - (m + 1), by omega⟩ : ℝ)) =
        (T : ℝ) - ((∑ i, a i : ℕ) : ℝ) := by
      rw [Finset.sum_image (fun u _ v _ h => Fin.ext (by have := congrArg Fin.val h; simp [embI] at this; omega))]
      have hterm : ∀ i : Fin m,
          (if (embI i).val < m then (0 : ℝ) else if (embI i).val = m then 2 * (T : ℝ)
           else if (⟨(embI i).val - (m + 1), by omega⟩ : Fin m) ∈ S then 0
           else -(a ⟨(embI i).val - (m + 1), by omega⟩ : ℝ)) =
          (if i ∈ S then (a i : ℝ) else 0) - (a i : ℝ) := by
        intro i
        have h1 : ¬(embI i).val < m := by simp [embI]; omega
        have h2 : ¬(embI i).val = m := by simp [embI]; omega
        have hi_eq : (⟨(embI i).val - (m + 1), by omega⟩ : Fin m) = i := Fin.ext (by simp [embI])
        simp only [h1, h2, ↓reduceIte, hi_eq]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hsumS : ∑ i : Fin m, (if i ∈ S then (a i : ℝ) else 0) = (T : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← hS]
        push_cast; rfl
      rw [hsumS]; push_cast; rfl
    rw [hG0, zero_add, hI_val]
    simp only [lt_irrefl, ↓reduceIte]
    ring

/-- Core soundness & active-subset analysis (Claims 1–4) for ANY `M ≥ 1` cheap-talk equilibrium of
`subsetSumGameCore a T k` (`m ≥ 3`, `k ≥ 4`, `0 < T ≤ ∑ a_i`). -/
private lemma ss_core_soundness {m k M : ℕ} (hm : 3 ≤ m) (hk : 4 ≤ k) (hM : 1 ≤ M)
    (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (T : ℕ) (hT_pos : 0 < T) (hT_le : T ≤ ∑ i, a i)
    (σ : Fin (2 * m + 1) → Fin M → ℝ) (x : Fin M → Fin k → ℝ)
    (heq : IsCheapTalkEq (subsetSumGameCore a T k) σ x) :
    let actMsgs := Finset.univ.filter (fun msg : Fin M => ∃ ω, 0 < σ ω msg)
    (∀ msg ∈ actMsgs, ∀ act : Fin k, 4 ≤ act.val → x msg act = 0) ∧
    (∃ msg0 ∈ actMsgs, x msg0 = ssApex k) ∧
    (∀ msg ∈ actMsgs, ∀ (ω : Fin (2 * m + 1)), ω.val < m →
      ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x msg ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩ ≤ 0) ∧
    (∃ S : Finset (Fin m), (∑ i ∈ S, a i ≤ T) ∧
      senderPayoff (subsetSumGameCore a T k) σ x ≤
        (2 * (T : ℝ) - ((∑ i, a i : ℕ) : ℝ) + ((∑ i ∈ S, a i : ℕ) : ℝ)) / (2 * m + 1 : ℕ)) := by
  classical
  set G := subsetSumGameCore a T k
  set actMsgs := Finset.univ.filter (fun msg : Fin M => ∃ ω, 0 < σ ω msg)
  have hwt_pos : ∀ ω : Fin (2 * m + 1), 0 < (ssWeight a T ω : ℝ) := fun ω =>
    Nat.cast_pos.mpr (by dsimp only [ssWeight]; split_ifs <;> [omega; exact hT_pos; exact ha _])
  -- Step 0: Strictly dominated actions act ≥ 4 have x msg act = 0 on every active message!
  have hdom : ∀ msg ∈ actMsgs, ∀ act : Fin k, 4 ≤ act.val → x msg act = 0 := by
    intro msg hmsg act hact4
    obtain ⟨ω₀, hσ₀⟩ := (Finset.mem_filter.mp hmsg).2
    by_contra hne
    have hxpos : 0 < x msg act := lt_of_le_of_ne (heq.x_nonneg msg act) (Ne.symm hne)
    have hob := heq.receiverOb msg act ⟨0, by omega⟩ hxpos
    have hlt_all : ∀ ω : Fin (2 * m + 1), G.uR ω act < G.uR ω ⟨0, by omega⟩ := by
      intro ω
      have hnot4 : ¬act.val < 4 := by omega
      have h0lt4 : (0 : ℕ) < 4 := by omega
      simp only [G, subsetSumGameCore, ssURInt, dif_neg hnot4, dif_pos h0lt4]
      have hge0 : (0 : ℝ) ≤ (ssURBase m (∑ i, a i) T ω 0 : ℝ) := by
        simp only [ssURBase, Fin.val_zero]; split_ifs <;> first | omega | positivity | norm_num
      have hwp := hwt_pos ω
      push_cast; nlinarith
    have hstrict : ∑ ω : Fin (2 * m + 1), G.μ ω * σ ω msg * G.uR ω act <
        ∑ ω : Fin (2 * m + 1), G.μ ω * σ ω msg * G.uR ω ⟨0, by omega⟩ := by
      refine Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (le_of_lt (hlt_all ω))
        (mul_nonneg (G.μ_nonneg ω) (heq.σ_nonneg ω msg)))
        ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt_all ω₀)
          (mul_pos (by simp [G, subsetSumGameCore]; positivity) hσ₀)⟩
    linarith
  -- Helper: on every active message, x restricts to a 4-action simplex vector
  let x4 : Fin M → Fin 4 → ℝ := fun msg a4 => x msg ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩
  have hx4_nn : ∀ (msg : Fin M) (a4 : Fin 4), 0 ≤ x4 msg a4 := fun msg a4 => heq.x_nonneg msg _
  have hx4_sum : ∀ msg ∈ actMsgs, ∑ a4 : Fin 4, x4 msg a4 = 1 := by
    intro msg hmsg
    let f4 : Fin 4 → Fin k := fun a4 => ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩
    have hf4_inj : Function.Injective f4 := fun u v h => Fin.ext (by simpa [f4] using congrArg Fin.val h)
    have hsum := heq.x_sum msg
    rw [← Finset.sum_subset (s₁ := Finset.univ.image f4) (Finset.subset_univ _)] at hsum
    · rw [Finset.sum_image (fun u _ v _ h => hf4_inj h)] at hsum; exact hsum
    · intro act _ hnot
      have hge4 : 4 ≤ act.val := by
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_image.mpr ⟨⟨act.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      exact hdom msg hmsg act hge4
  have hx_apex_iff : ∀ msg ∈ actMsgs, x msg = ssApex k ↔ x4 msg 1 = 1 := by
    intro msg hmsg
    constructor
    · intro h; simp [x4, h, ssApex]
    · intro h1
      have hs := hx4_sum msg hmsg; rw [Fin.sum_univ_four] at hs
      have h0 : x4 msg 0 = 0 := by linarith [hx4_nn msg 0, hx4_nn msg 2, hx4_nn msg 3]
      have h2 : x4 msg 2 = 0 := by linarith [hx4_nn msg 0, hx4_nn msg 2, hx4_nn msg 3]
      have h3 : x4 msg 3 = 0 := by linarith [hx4_nn msg 0, hx4_nn msg 2, hx4_nn msg 3]
      funext act
      by_cases hlt4 : act.val < 4
      · have hcases : act.val = 0 ∨ act.val = 1 ∨ act.val = 2 ∨ act.val = 3 := by omega
        rcases hcases with hv | hv | hv | hv
        · have : act = ⟨0, by omega⟩ := Fin.ext hv; rw [this]; simpa [x4, ssApex] using h0
        · have : act = ⟨1, by omega⟩ := Fin.ext hv; rw [this]; simpa [x4, ssApex] using h1
        · have : act = ⟨2, by omega⟩ := Fin.ext hv; rw [this]; simpa [x4, ssApex] using h2
        · have : act = ⟨3, by omega⟩ := Fin.ext hv; rw [this]; simpa [x4, ssApex] using h3
      · rw [hdom msg hmsg act (by omega)]; simp [ssApex, show act.val ≠ 1 by omega]
  -- Step 1 (Claim 1): Every guard γ_k (ω.val < m) puts positive mass on some msg with x msg = ssApex k!
  have hclaim1 : ∀ (ω : Fin (2 * m + 1)), ω.val < m → ∃ msg ∈ actMsgs, 0 < σ ω msg ∧ x msg = ssApex k := by
    intro ωg hωg
    by_contra hnone; push Not at hnone
    let Mne := actMsgs.filter (fun msg => x4 msg 1 < 1)
    have hguard_on_Mne : ∑ msg ∈ Mne, σ ωg msg = 1 := by
      rw [← heq.σ_sum ωg]
      refine Finset.sum_subset (Finset.subset_univ _) fun msg _ hnot => ?_
      by_contra hpos_ne
      have hpos : 0 < σ ωg msg := lt_of_le_of_ne (heq.σ_nonneg ωg msg) (Ne.symm hpos_ne)
      have hact : msg ∈ actMsgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ωg, hpos⟩
      have hge1 : 1 ≤ x4 msg 1 := by
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_filter.mpr ⟨hact, hlt⟩)
      have hle1 : x4 msg 1 ≤ 1 := by
        have hs := hx4_sum msg hact; rw [Fin.sum_univ_four] at hs
        linarith [hx4_nn msg 0, hx4_nn msg 2, hx4_nn msg 3]
      exact hnone msg hact hpos ((hx_apex_iff msg hact).mpr (le_antisymm hle1 hge1))
    -- On every msg ∈ Mne, some action a_m ∈ {0, 2, 3} has x4 msg a_m > 0, so receiverOb holds vs action 1!
    have hob_Mne : ∀ msg ∈ Mne,
        ∑ ω : Fin (2 * m + 1), σ ω msg *
          ((if ω.val < m then -((101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1)) else 101 * (ssWeight a T ω : ℝ))) ≥ 0 := by
      intro msg hmsg
      have hact : msg ∈ actMsgs := (Finset.mem_filter.mp hmsg).1
      have hlt1 : x4 msg 1 < 1 := (Finset.mem_filter.mp hmsg).2
      have hex_a : ∃ a4 : Fin 4, a4 ≠ 1 ∧ 0 < x4 msg a4 := by
        by_contra hall; push Not at hall
        have h0 : x4 msg 0 = 0 := le_antisymm (hall 0 (by decide)) (hx4_nn msg 0)
        have h2 : x4 msg 2 = 0 := le_antisymm (hall 2 (by decide)) (hx4_nn msg 2)
        have h3 : x4 msg 3 = 0 := le_antisymm (hall 3 (by decide)) (hx4_nn msg 3)
        have hs := hx4_sum msg hact; rw [Fin.sum_univ_four] at hs; linarith
      obtain ⟨a4, ha4_ne1, ha4_pos⟩ := hex_a
      have hob := heq.receiverOb msg ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩ ⟨1, by omega⟩ ha4_pos
      have hμpos : (0 : ℝ) < (1 : ℝ) / (2 * m + 1 : ℕ) := by positivity
      have hcancel : 0 ≤ ∑ ω : Fin (2 * m + 1), σ ω msg *
          ((ssURInt a T k ω ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩ : ℝ) - (ssURInt a T k ω ⟨1, by omega⟩ : ℝ)) := by
        have hmul : 0 ≤ ((1 : ℝ) / (2 * m + 1 : ℕ)) * ∑ ω : Fin (2 * m + 1), σ ω msg *
            ((ssURInt a T k ω ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩ : ℝ) - (ssURInt a T k ω ⟨1, by omega⟩ : ℝ)) := by
          rw [Finset.mul_sum]
          have heq' : ∑ ω : Fin (2 * m + 1), (1 : ℝ) / (2 * m + 1 : ℕ) * (σ ω msg *
                ((ssURInt a T k ω ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩ : ℝ) - (ssURInt a T k ω ⟨1, by omega⟩ : ℝ))) =
              (∑ ω, G.μ ω * σ ω msg * G.uR ω ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩) -
              (∑ ω, G.μ ω * σ ω msg * G.uR ω ⟨1, by omega⟩) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ω _ => by simp [G, subsetSumGameCore]; ring
          linarith
        exact nonneg_of_mul_nonneg_right hmul hμpos
      refine le_trans hcancel (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (heq.σ_nonneg ω msg))
      have hlt4 : a4.val < 4 := a4.isLt
      have h1lt4 : (1 : ℕ) < 4 := by omega
      have ha4_val_ne1 : a4.val ≠ 1 := fun h => ha4_ne1 (Fin.ext h)
      simp only [ssURInt, dif_pos hlt4, dif_pos h1lt4]
      by_cases hg : ω.val < m
      · rw [if_pos hg]
        have hw1 : ssWeight a T ω = 1 := by simp [ssWeight, hg]
        simp [hw1, ssURBase, hg, ha4_val_ne1]
      · rw [if_neg hg]
        have hw_nn : (0 : ℝ) ≤ (ssWeight a T ω : ℝ) := Nat.cast_nonneg _
        simp only [ssURBase, if_neg hg]
        by_cases hm' : ω.val = m
        · rw [if_pos hm']; simp only [ha4_val_ne1, ↓reduceIte]
          split_ifs <;> push_cast <;> nlinarith
        · rw [if_neg hm']; simp only [ha4_val_ne1, ↓reduceIte]
          split_ifs <;> push_cast <;> nlinarith
    -- Summing hob_Mne over msg ∈ Mne gives ≤ -(101(A+T) + 1) + 101(A+T) = -1 < 0!
    have hsum_nn : 0 ≤ ∑ msg ∈ Mne, ∑ ω : Fin (2 * m + 1), σ ω msg *
        (if ω.val < m then -((101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1)) else 101 * (ssWeight a T ω : ℝ)) :=
      Finset.sum_nonneg fun msg hmsg => hob_Mne msg hmsg
    rw [Finset.sum_comm] at hsum_nn
    have hterm_le : ∀ ω : Fin (2 * m + 1),
        (∑ msg ∈ Mne, σ ω msg *
          (if ω.val < m then -((101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1)) else 101 * (ssWeight a T ω : ℝ))) ≤
        if ω = ωg then -(101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1)
        else if ω.val < m then 0
        else 101 * (ssWeight a T ω : ℝ) := by
      intro ω
      rw [← Finset.sum_mul]
      have hsum_le1 : ∑ msg ∈ Mne, σ ω msg ≤ 1 := by
        rw [← heq.σ_sum ω]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => heq.σ_nonneg ω _)
      have hsum_nn' : 0 ≤ ∑ msg ∈ Mne, σ ω msg := Finset.sum_nonneg fun _ _ => heq.σ_nonneg ω _
      by_cases hωeq : ω = ωg
      · rw [hωeq, if_pos rfl, if_pos hωg, hguard_on_Mne, one_mul]
      · rw [if_neg hωeq]
        by_cases hg : ω.val < m
        · rw [if_pos hg, if_pos hg]
          have hM_nn : (0 : ℝ) ≤ 101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1 := by positivity
          nlinarith
        · rw [if_neg hg, if_neg hg]
          have hw_nn : (0 : ℝ) ≤ (ssWeight a T ω : ℝ) := Nat.cast_nonneg _
          nlinarith
    have hsum_ub : ∑ ω : Fin (2 * m + 1),
        (if ω = ωg then -(101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1)
         else if ω.val < m then 0
         else 101 * (ssWeight a T ω : ℝ)) = -1 := by
      let embG : Fin m → Fin (2 * m + 1) := fun i => ⟨i.val, by omega⟩
      let embI : Fin m → Fin (2 * m + 1) := fun i => ⟨m + 1 + i.val, by omega⟩
      have hsplit : (Finset.univ : Finset (Fin (2 * m + 1))) =
          Finset.univ.image embG ∪ insert ⟨m, by omega⟩ (Finset.univ.image embI) := by
        ext ω; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
          true_and, true_iff, embG, embI]
        by_cases h1 : ω.val < m
        · exact Or.inl ⟨⟨ω.val, h1⟩, Fin.ext rfl⟩
        · by_cases h2 : ω.val = m
          · exact Or.inr (Or.inl (Fin.ext h2))
          · exact Or.inr (Or.inr ⟨⟨ω.val - (m + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩)
      have hdisj1 : Disjoint (Finset.univ.image embG) (insert ⟨m, by omega⟩ (Finset.univ.image embI)) := by
        rw [Finset.disjoint_left]; intro ω h1 h2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
        rcases h2 with heq' | ⟨j, heq'⟩
        · have := congrArg Fin.val heq'; simp [embG] at this; omega
        · have := congrArg Fin.val heq'; simp [embG, embI] at this; omega
      have hnotmem : (⟨m, by omega⟩ : Fin (2 * m + 1)) ∉ Finset.univ.image embI := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i h; have := congrArg Fin.val h; simp [embI] at this; omega
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hnotmem]
      have hG : ∑ ω ∈ Finset.univ.image embG,
          (if ω = ωg then -(101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1)
           else if ω.val < m then 0 else 101 * (ssWeight a T ω : ℝ)) =
          -(101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1) := by
        have hmem_g : ωg ∈ Finset.univ.image embG := Finset.mem_image.mpr ⟨⟨ωg.val, hωg⟩, Finset.mem_univ _, Fin.ext rfl⟩
        rw [← Finset.add_sum_erase _ _ hmem_g, if_pos rfl]
        have hzero : ∑ ω ∈ (Finset.univ.image embG).erase ωg,
            (if ω = ωg then -(101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1)
             else if ω.val < m then 0 else 101 * (ssWeight a T ω : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun ω hω => ?_
          have hne := Finset.ne_of_mem_erase hω
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hω)
          simp [hne, embG, i.isLt]
        rw [hzero, add_zero]
      have hrho_term : (if (⟨m, by omega⟩ : Fin (2 * m + 1)) = ωg then -(101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1)
          else if m < m then 0 else 101 * (ssWeight a T ⟨m, by omega⟩ : ℝ)) = 101 * (T : ℝ) := by
        have hne : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ ωg := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [hne, ssWeight]
      have hI : ∑ ω ∈ Finset.univ.image embI,
          (if ω = ωg then -(101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1)
           else if ω.val < m then 0 else 101 * (ssWeight a T ω : ℝ)) = 101 * ((∑ i, a i : ℕ) : ℝ) := by
        rw [Finset.sum_image (fun u _ v _ h => Fin.ext (by have := congrArg Fin.val h; simp [embI] at this; omega))]
        have ht : ∀ i : Fin m,
            (if embI i = ωg then -(101 * (((∑ i, a i : ℕ) : ℝ) + (T : ℝ)) + 1)
             else if (embI i).val < m then 0 else 101 * (ssWeight a T (embI i) : ℝ)) = 101 * (a i : ℝ) := by
          intro i
          have hne : embI i ≠ ωg := fun h => by have := congrArg Fin.val h; simp [embI] at this; omega
          have h1 : ¬(embI i).val < m := by simp [embI]; omega
          have h2 : ¬(embI i).val = m := by simp [embI]; omega
          simp [hne, h1, h2, ssWeight, embI]
        simp_rw [ht, ← Finset.mul_sum]; push_cast; rfl
      rw [hG, hrho_term, hI]; ring
    have hle_neg1 := le_trans hsum_nn (Finset.sum_le_sum fun ω _ => hterm_le ω)
    rw [hsum_ub] at hle_neg1; linarith
  -- Obtain apex message msg0 from guard 0!
  obtain ⟨msg0, hmsg0_act, _, hmsg0_apex⟩ := hclaim1 ⟨0, by omega⟩ (by dsimp; omega)
  -- Helper: evaluate uS on any active message via x4
  have huS_act : ∀ (ω : Fin (2 * m + 1)) (msg : Fin M), msg ∈ actMsgs →
      ∑ act : Fin k, G.uS ω act * x msg act =
        (ssWeight a T ω : ℝ) * ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x4 msg a4 := by
    intro ω msg hmsg
    let f4 : Fin 4 → Fin k := fun a4 => ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩
    have hf4_inj : Function.Injective f4 := fun u v h => Fin.ext (by simpa [f4] using congrArg Fin.val h)
    rw [← Finset.sum_subset (s₁ := Finset.univ.image f4) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun u _ v _ h => hf4_inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a4 _ => ?_
      simp [G, subsetSumGameCore, ssUSInt, f4, x4, a4.isLt]; ring
    · intro act _ hnot
      have hge4 : 4 ≤ act.val := by
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_image.mpr ⟨⟨act.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hdom msg hmsg act hge4, mul_zero]
  -- Step 2 (Claim 2): Every active message satisfies all m guard inequalities!
  have hclaim2 : ∀ msg ∈ actMsgs, ∀ (ω : Fin (2 * m + 1)), ω.val < m →
      ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x4 msg a4 ≤ 0 := by
    intro msg hmsg ω hω
    obtain ⟨msgk, hmsgk_act, hσk, hmsgk_apex⟩ := hclaim1 ω hω
    have hic := heq.senderIC ω msgk msg hσk
    rw [huS_act ω msg hmsg, huS_act ω msgk hmsgk_act] at hic
    have hapex0 : ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x4 msgk a4 = 0 := by
      have hval : ∀ a4 : Fin 4, x4 msgk a4 = if a4.val = 1 then 1 else 0 := fun a4 => by
        simp [x4, hmsgk_apex, ssApex]
      rw [Fin.sum_univ_four]
      simp only [hval]; norm_num
      dsimp only [ssUSBase]
      split_ifs <;> first | omega | norm_num
    rw [hapex0, mul_zero] at hic
    exact nonpos_of_mul_nonpos_right hic (hwt_pos ω)
  -- Step 3 (Claim 3): Every active message msg with x4 msg 1 < 1 satisfies R(msg, 2) = R(msg, 0)!
  have hclaim3 : ∀ msg ∈ actMsgs, x4 msg 1 < 1 →
      ∑ i : Fin m, (a i : ℝ) * σ ⟨m + 1 + i.val, by omega⟩ msg = (T : ℝ) * σ ⟨m, by omega⟩ msg := by
    intro msg hmsg hlt1
    have hbounds := (ss_guard_cone_bounds hm (x4 msg)
      (fun a4 => heq.x_nonneg msg ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩)
      (hx4_sum msg hmsg) (hclaim2 msg hmsg)).1 hlt1
    have hob1 := heq.receiverOb msg ⟨0, by omega⟩ ⟨2, by omega⟩ hbounds.1
    have hob2 := heq.receiverOb msg ⟨2, by omega⟩ ⟨0, by omega⟩ hbounds.2.1
    have heqR : ∑ ω : Fin (2 * m + 1), G.μ ω * σ ω msg * (G.uR ω ⟨2, by omega⟩ - G.uR ω ⟨0, by omega⟩) = 0 := by
      have hsub : ∑ ω : Fin (2 * m + 1), G.μ ω * σ ω msg * (G.uR ω ⟨2, by omega⟩ - G.uR ω ⟨0, by omega⟩) =
          (∑ ω, G.μ ω * σ ω msg * G.uR ω ⟨2, by omega⟩) - (∑ ω, G.μ ω * σ ω msg * G.uR ω ⟨0, by omega⟩) := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
      linarith
    have hμpos : (0 : ℝ) < (1 : ℝ) / (2 * m + 1 : ℕ) := by positivity
    have hdiff0 : ∑ ω : Fin (2 * m + 1), σ ω msg *
        ((ssURInt a T k ω ⟨2, by omega⟩ : ℝ) - (ssURInt a T k ω ⟨0, by omega⟩ : ℝ)) = 0 := by
      have hmul : ((1 : ℝ) / (2 * m + 1 : ℕ)) * ∑ ω : Fin (2 * m + 1), σ ω msg *
          ((ssURInt a T k ω ⟨2, by omega⟩ : ℝ) - (ssURInt a T k ω ⟨0, by omega⟩ : ℝ)) = 0 := by
        rw [Finset.mul_sum]
        convert heqR using 2 with ω; simp [G, subsetSumGameCore]; ring
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hμpos)
    let embG : Fin m → Fin (2 * m + 1) := fun i => ⟨i.val, by omega⟩
    let embI : Fin m → Fin (2 * m + 1) := fun i => ⟨m + 1 + i.val, by omega⟩
    have hsplit : (Finset.univ : Finset (Fin (2 * m + 1))) =
        Finset.univ.image embG ∪ insert ⟨m, by omega⟩ (Finset.univ.image embI) := by
      ext ω; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        true_and, true_iff, embG, embI]
      by_cases h1 : ω.val < m
      · exact Or.inl ⟨⟨ω.val, h1⟩, Fin.ext rfl⟩
      · by_cases h2 : ω.val = m
        · exact Or.inr (Or.inl (Fin.ext h2))
        · exact Or.inr (Or.inr ⟨⟨ω.val - (m + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩)
    have hdisj1 : Disjoint (Finset.univ.image embG) (insert ⟨m, by omega⟩ (Finset.univ.image embI)) := by
      rw [Finset.disjoint_left]; intro ω h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
      rcases h2 with heq' | ⟨j, heq'⟩
      · have := congrArg Fin.val heq'; simp [embG] at this; omega
      · have := congrArg Fin.val heq'; simp [embG, embI] at this; omega
    have hnotmem : (⟨m, by omega⟩ : Fin (2 * m + 1)) ∉ Finset.univ.image embI := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i h; have := congrArg Fin.val h; simp [embI] at this; omega
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hnotmem] at hdiff0
    have hG0 : ∑ ω ∈ Finset.univ.image embG, σ ω msg *
        ((ssURInt a T k ω ⟨2, by omega⟩ : ℝ) - (ssURInt a T k ω ⟨0, by omega⟩ : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun ω hω => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hω
      simp [ssURInt, ssURBase, embG, i.isLt]
    have hrho_val : σ ⟨m, by omega⟩ msg *
        ((ssURInt a T k ⟨m, by omega⟩ ⟨2, by omega⟩ : ℝ) - (ssURInt a T k ⟨m, by omega⟩ ⟨0, by omega⟩ : ℝ)) =
        -((T : ℝ) * σ ⟨m, by omega⟩ msg) := by
      simp [ssURInt, ssURBase, ssWeight]; ring
    have hI_val : ∑ ω ∈ Finset.univ.image embI, σ ω msg *
        ((ssURInt a T k ω ⟨2, by omega⟩ : ℝ) - (ssURInt a T k ω ⟨0, by omega⟩ : ℝ)) =
        ∑ i : Fin m, (a i : ℝ) * σ ⟨m + 1 + i.val, by omega⟩ msg := by
      rw [Finset.sum_image (fun u _ v _ h => Fin.ext (by have := congrArg Fin.val h; simp [embI] at this; omega))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ¬(embI i).val < m := by simp [embI]; omega
      have h2 : ¬(embI i).val = m := by simp [embI]; omega
      simp [ssURInt, ssURBase, ssWeight, embI, h1, h2]; ring
    rw [hG0, zero_add, hrho_val, hI_val] at hdiff0
    linarith
  -- Step 4 (Claim 4): Define active item set S = {i | ∃ msg ∈ actMsgs, uSBase(β_i) · x4 msg > -1}!
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m =>
    ∃ msg ∈ actMsgs, (-1 : ℝ) < ∑ a4 : Fin 4, (ssUSBase m ⟨m + 1 + i.val, by omega⟩ a4 : ℝ) * x4 msg a4)
  let Mne := actMsgs.filter (fun msg => x4 msg 1 < 1)
  -- Every i ∈ S puts 100% of its mass on Mne!
  have hS_on_Mne : ∀ i ∈ S, ∑ msg ∈ Mne, σ ⟨m + 1 + i.val, by omega⟩ msg = 1 := by
    intro i hi
    obtain ⟨msg_hi, hmsg_hi_act, hgt_m1⟩ := (Finset.mem_filter.mp hi).2
    rw [← heq.σ_sum ⟨m + 1 + i.val, by omega⟩]
    refine Finset.sum_subset (Finset.subset_univ _) fun msg _ hnot => ?_
    by_contra hpos_ne
    have hpos : 0 < σ ⟨m + 1 + i.val, by omega⟩ msg := lt_of_le_of_ne (heq.σ_nonneg _ msg) (Ne.symm hpos_ne)
    have hact : msg ∈ actMsgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hpos⟩
    have hge1 : 1 ≤ x4 msg 1 := by
      by_contra hlt; push Not at hlt
      exact hnot (Finset.mem_filter.mpr ⟨hact, hlt⟩)
    have hle1 : x4 msg 1 ≤ 1 := by
      have hs := hx4_sum msg hact; rw [Fin.sum_univ_four] at hs
      linarith [hx4_nn msg 0, hx4_nn msg 2, hx4_nn msg 3]
    have hapex : x msg = ssApex k := (hx_apex_iff msg hact).mpr (le_antisymm hle1 hge1)
    have hic := heq.senderIC ⟨m + 1 + i.val, by omega⟩ msg msg_hi hpos
    rw [huS_act _ msg_hi hmsg_hi_act, huS_act _ msg hact] at hic
    have hval_apex : ∑ a4 : Fin 4, (ssUSBase m ⟨m + 1 + i.val, by omega⟩ a4 : ℝ) * x4 msg a4 = -1 := by
      have hval : ∀ a4 : Fin 4, x4 msg a4 = if a4.val = 1 then 1 else 0 := fun a4 => by
        simp [x4, hapex, ssApex]
      rw [Fin.sum_univ_four]; simp only [hval]; norm_num
      have h1 : ¬m + 1 + i.val < m - 1 := by omega
      have h2 : ¬m + 1 + i.val = m - 1 := by omega
      have h3 : ¬m + 1 + i.val = m := by omega
      simp [ssUSBase, h1, h2, h3]
    rw [hval_apex] at hic
    have hwp := hwt_pos ⟨m + 1 + i.val, by omega⟩
    nlinarith
  -- Sum Claim 3 over msg ∈ Mne => ∑ i ∈ S, a i ≤ T!
  have hS_le_T : ∑ i ∈ S, a i ≤ T := by
    have hsum_eq : ∑ msg ∈ Mne, ∑ i : Fin m, (a i : ℝ) * σ ⟨m + 1 + i.val, by omega⟩ msg =
        ∑ msg ∈ Mne, (T : ℝ) * σ ⟨m, by omega⟩ msg :=
      Finset.sum_congr rfl fun msg hmsg =>
        hclaim3 msg (Finset.mem_filter.mp hmsg).1 (Finset.mem_filter.mp hmsg).2
    rw [Finset.sum_comm, ← Finset.mul_sum] at hsum_eq
    have hleft_ge : ((∑ i ∈ S, a i : ℕ) : ℝ) ≤
        ∑ i : Fin m, ∑ msg ∈ Mne, (a i : ℝ) * σ ⟨m + 1 + i.val, by omega⟩ msg := by
      push_cast
      have hsub : ∑ i ∈ S, (a i : ℝ) = ∑ i ∈ S, ∑ msg ∈ Mne, (a i : ℝ) * σ ⟨m + 1 + i.val, by omega⟩ msg := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.mul_sum, hS_on_Mne i hi, mul_one]
      rw [hsub]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => Finset.sum_nonneg fun msg _ => mul_nonneg (Nat.cast_nonneg _) (heq.σ_nonneg _ msg))
    have hright_le : (T : ℝ) * ∑ msg ∈ Mne, σ ⟨m, by omega⟩ msg ≤ (T : ℝ) := by
      have h1 : ∑ msg ∈ Mne, σ ⟨m, by omega⟩ msg ≤ 1 := by
        rw [← heq.σ_sum ⟨m, by omega⟩]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => heq.σ_nonneg _ _)
      nlinarith [Nat.cast_nonneg (α := ℝ) T]
    have hR : ((∑ i ∈ S, a i : ℕ) : ℝ) ≤ (T : ℝ) := by linarith
    exact_mod_cast hR
  -- Upper bound senderPayoff state-by-state!
  have hpay_ub : senderPayoff G σ x ≤
      (2 * (T : ℝ) - ((∑ i, a i : ℕ) : ℝ) + ((∑ i ∈ S, a i : ℕ) : ℝ)) / (2 * m + 1 : ℕ) := by
    have hstate_ub : ∀ ω : Fin (2 * m + 1),
        ∑ msg : Fin M, G.μ ω * σ ω msg * ∑ act : Fin k, G.uS ω act * x msg act ≤
        ((1 : ℝ) / (2 * m + 1 : ℕ)) *
          if ω.val < m then 0
          else if ω.val = m then 2 * (T : ℝ)
          else if (⟨ω.val - (m + 1), by omega⟩ : Fin m) ∈ S then 0
          else -(a ⟨ω.val - (m + 1), by omega⟩ : ℝ) := by
      intro ω
      have hpull : ∑ msg : Fin M, G.μ ω * σ ω msg * ∑ act : Fin k, G.uS ω act * x msg act =
          ((1 : ℝ) / (2 * m + 1 : ℕ)) *
            ∑ msg : Fin M, σ ω msg * ∑ act : Fin k, G.uS ω act * x msg act := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun msg _ => by simp [G, subsetSumGameCore]; ring
      rw [hpull]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hbound_msg : ∀ msg : Fin M,
          σ ω msg * ∑ act : Fin k, G.uS ω act * x msg act ≤
          σ ω msg * (if ω.val < m then 0
            else if ω.val = m then 2 * (T : ℝ)
            else if (⟨ω.val - (m + 1), by omega⟩ : Fin m) ∈ S then 0
            else -(a ⟨ω.val - (m + 1), by omega⟩ : ℝ)) := by
        intro msg
        by_cases hσ0 : σ ω msg = 0
        · simp [hσ0]
        · have hσpos : 0 < σ ω msg := lt_of_le_of_ne (heq.σ_nonneg ω msg) (Ne.symm hσ0)
          have hact : msg ∈ actMsgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω, hσpos⟩
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hσpos)
          rw [huS_act ω msg hact]
          by_cases h1 : ω.val < m
          · rw [if_pos h1]
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hwt_pos ω)) (hclaim2 msg hact ω h1)
          · rw [if_neg h1]
            by_cases h2 : ω.val = m
            · rw [if_pos h2]
              have hw : ssWeight a T ω = T := by simp [ssWeight, h1, h2]
              have hrho := (ssUSBase_dot_eval hm (x4 msg) (hx4_sum msg hact)).2.2.1
              rw [show (⟨m, _⟩ : Fin (2 * m + 1)) = ω from Fin.ext h2.symm] at hrho
              rw [hw, hrho]
              have hx1_nn : 0 ≤ x4 msg 1 := heq.x_nonneg msg ⟨1, by omega⟩
              nlinarith [Nat.cast_nonneg (α := ℝ) T]
            · rw [if_neg h2]
              let i : Fin m := ⟨ω.val - (m + 1), by omega⟩
              have hw : ssWeight a T ω = a i := by simp [ssWeight, h1, h2, i]
              have hω_eq : ω = ⟨m + 1 + i.val, by omega⟩ := Fin.ext (by simp [i]; omega)
              rw [hw]
              by_cases hiS : i ∈ S
              · rw [if_pos hiS]
                have hle0 := (ss_guard_cone_bounds hm (x4 msg)
                  (fun a4 => heq.x_nonneg msg ⟨a4.val, lt_of_lt_of_le a4.isLt hk⟩)
                  (hx4_sum msg hact) (hclaim2 msg hact)).2.1 i
                rw [← hω_eq] at hle0
                exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle0
              · rw [if_neg hiS]
                have hle_m1 : ∑ a4 : Fin 4, (ssUSBase m ω a4 : ℝ) * x4 msg a4 ≤ -1 := by
                  by_contra hgt; push Not at hgt
                  apply hiS
                  rw [Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, msg, hact, hω_eq ▸ hgt⟩
                have hai_nn : (0 : ℝ) ≤ (a i : ℝ) := Nat.cast_nonneg _
                nlinarith
      calc ∑ msg : Fin M, σ ω msg * ∑ act : Fin k, G.uS ω act * x msg act
          ≤ ∑ msg : Fin M, σ ω msg * (if ω.val < m then 0
              else if ω.val = m then 2 * (T : ℝ)
              else if (⟨ω.val - (m + 1), by omega⟩ : Fin m) ∈ S then 0
              else -(a ⟨ω.val - (m + 1), by omega⟩ : ℝ)) := Finset.sum_le_sum fun msg _ => hbound_msg msg
        _ = _ := by rw [← Finset.sum_mul, heq.σ_sum ω, one_mul]
    calc senderPayoff G σ x
        ≤ ∑ ω : Fin (2 * m + 1), ((1 : ℝ) / (2 * m + 1 : ℕ)) *
            (if ω.val < m then 0
             else if ω.val = m then 2 * (T : ℝ)
             else if (⟨ω.val - (m + 1), by omega⟩ : Fin m) ∈ S then 0
             else -(a ⟨ω.val - (m + 1), by omega⟩ : ℝ)) := Finset.sum_le_sum fun ω _ => hstate_ub ω
      _ = (2 * (T : ℝ) - ((∑ i, a i : ℕ) : ℝ) + ((∑ i ∈ S, a i : ℕ) : ℝ)) / (2 * m + 1 : ℕ) := by
          rw [← Finset.mul_sum, one_div_mul_eq_div]; congr 1
          let embG : Fin m → Fin (2 * m + 1) := fun i => ⟨i.val, by omega⟩
          let embI : Fin m → Fin (2 * m + 1) := fun i => ⟨m + 1 + i.val, by omega⟩
          have hsplit : (Finset.univ : Finset (Fin (2 * m + 1))) =
              Finset.univ.image embG ∪ insert ⟨m, by omega⟩ (Finset.univ.image embI) := by
            ext ω; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
              true_and, true_iff, embG, embI]
            by_cases h1 : ω.val < m
            · exact Or.inl ⟨⟨ω.val, h1⟩, Fin.ext rfl⟩
            · by_cases h2 : ω.val = m
              · exact Or.inr (Or.inl (Fin.ext h2))
              · exact Or.inr (Or.inr ⟨⟨ω.val - (m + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩)
          have hdisj1 : Disjoint (Finset.univ.image embG) (insert ⟨m, by omega⟩ (Finset.univ.image embI)) := by
            rw [Finset.disjoint_left]; intro ω h1 h2
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
            rcases h2 with heq' | ⟨j, heq'⟩
            · have := congrArg Fin.val heq'; simp [embG] at this; omega
            · have := congrArg Fin.val heq'; simp [embG, embI] at this; omega
          have hnotmem : (⟨m, by omega⟩ : Fin (2 * m + 1)) ∉ Finset.univ.image embI := by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro i h; have := congrArg Fin.val h; simp [embI] at this; omega
          rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hnotmem]
          have hG0 : ∑ ω ∈ Finset.univ.image embG,
              (if ω.val < m then (0 : ℝ) else if ω.val = m then 2 * (T : ℝ)
               else if (⟨ω.val - (m + 1), by omega⟩ : Fin m) ∈ S then 0 else -(a ⟨ω.val - (m + 1), by omega⟩ : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun ω hω => ?_
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hω; simp [embG, i.isLt]
          have hI_val : ∑ ω ∈ Finset.univ.image embI,
              (if ω.val < m then (0 : ℝ) else if ω.val = m then 2 * (T : ℝ)
               else if (⟨ω.val - (m + 1), by omega⟩ : Fin m) ∈ S then 0 else -(a ⟨ω.val - (m + 1), by omega⟩ : ℝ)) =
              ((∑ i ∈ S, a i : ℕ) : ℝ) - ((∑ i, a i : ℕ) : ℝ) := by
            rw [Finset.sum_image (fun u _ v _ h => Fin.ext (by have := congrArg Fin.val h; simp [embI] at this; omega))]
            have hterm : ∀ i : Fin m,
                (if (embI i).val < m then (0 : ℝ) else if (embI i).val = m then 2 * (T : ℝ)
                 else if (⟨(embI i).val - (m + 1), by omega⟩ : Fin m) ∈ S then 0
                 else -(a ⟨(embI i).val - (m + 1), by omega⟩ : ℝ)) =
                (if i ∈ S then (a i : ℝ) else 0) - (a i : ℝ) := by
              intro i
              have h1 : ¬(embI i).val < m := by simp [embI]; omega
              have h2 : ¬(embI i).val = m := by simp [embI]; omega
              have hi_eq : (⟨(embI i).val - (m + 1), by omega⟩ : Fin m) = i := Fin.ext (by simp [embI])
              simp only [h1, h2, ↓reduceIte, hi_eq]; split_ifs <;> ring
            simp_rw [hterm, Finset.sum_sub_distrib]
            have hsumS : ∑ i : Fin m, (if i ∈ S then (a i : ℝ) else 0) = ((∑ i ∈ S, a i : ℕ) : ℝ) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; push_cast; rfl
            rw [hsumS]; push_cast; rfl
          rw [hG0, zero_add, hI_val]; simp only [lt_irrefl, ↓reduceIte]; ring
  exact ⟨hdom, ⟨msg0, hmsg0_act, hmsg0_apex⟩, hclaim2, ⟨S, hS_le_T, hpay_ub⟩⟩

/-- **Theorem 3 (Completeness for `k ≥ 4`)**:
If `HasSubsetSum inst`, then for every fixed `k ≥ 4`, there exists a finite-message cheap-talk
equilibrium of the uniform-prior integer-payoff game `subsetSumGamePad inst k hk` attaining exact
sender payoff `(3 * T - A) / (2 * m + 1)`. -/
theorem subsetSum_completeness (inst : SubsetSumInstance) (k : ℕ) (hk : 4 ≤ k)
    (hyes : HasSubsetSum inst) :
    ∃ (M : ℕ) (_ : 1 ≤ M) (σ : Fin (2 * inst.m + 1) → Fin M → ℝ) (x : Fin M → Fin k → ℝ),
      IsCheapTalkEq (subsetSumGamePad inst k hk) σ x ∧
      senderPayoff (subsetSumGamePad inst k hk) σ x =
        (3 * (inst.T : ℝ) - ((∑ i, inst.a i : ℕ) : ℝ)) / (2 * inst.m + 1 : ℕ) := by
  obtain ⟨S, hS⟩ := hyes
  obtain ⟨σ, x, heq, hpay⟩ := ss_core_completeness inst.hm hk inst.a inst.ha inst.T inst.hT_pos S hS
  exact ⟨S.card + 1, by omega, σ, x, heq, hpay⟩

/-- **Theorem 3 (Soundness with Exact `1 / (2m + 1)` Gap for `k ≥ 4`)**:
If `¬ HasSubsetSum inst`, then for every fixed `k ≥ 4`, every `M ≥ 1`, and EVERY finite-message
cheap-talk equilibrium `(σ, x)` of `subsetSumGamePad inst k hk`, the sender payoff is at most
`(3 * T - A - 1) / (2 * m + 1)`. -/
theorem subsetSum_soundness_gap (inst : SubsetSumInstance) (k : ℕ) (hk : 4 ≤ k)
    (hno : ¬HasSubsetSum inst)
    {M : ℕ} (hM : 1 ≤ M) (σ : Fin (2 * inst.m + 1) → Fin M → ℝ) (x : Fin M → Fin k → ℝ)
    (heq : IsCheapTalkEq (subsetSumGamePad inst k hk) σ x) :
    senderPayoff (subsetSumGamePad inst k hk) σ x ≤
      (3 * (inst.T : ℝ) - ((∑ i, inst.a i : ℕ) : ℝ) - 1) / (2 * inst.m + 1 : ℕ) := by
  obtain ⟨_, _, _, S, hS_le, hpay_ub⟩ :=
    ss_core_soundness inst.hm hk hM inst.a inst.ha inst.T inst.hT_pos (le_of_lt inst.hT_lt) σ x heq
  have hS_ne : ∑ i ∈ S, inst.a i ≠ inst.T := fun h => hno ⟨S, h⟩
  have hS_lt : ∑ i ∈ S, inst.a i + 1 ≤ inst.T := by omega
  have hS_R : ((∑ i ∈ S, inst.a i : ℕ) : ℝ) + 1 ≤ (inst.T : ℝ) := by exact_mod_cast hS_lt
  have hden : (0 : ℝ) < (2 * inst.m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  calc senderPayoff (subsetSumGamePad inst k hk) σ x
      ≤ (2 * (inst.T : ℝ) - ((∑ i, inst.a i : ℕ) : ℝ) + ((∑ i ∈ S, inst.a i : ℕ) : ℝ)) / (2 * inst.m + 1 : ℕ) := hpay_ub
    _ ≤ (3 * (inst.T : ℝ) - ((∑ i, inst.a i : ℕ) : ℝ) - 1) / (2 * inst.m + 1 : ℕ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)

/-- **Theorem 3 + Corollary 5 (Complete Exact Karp Reduction for Every Fixed `k ≥ 4`)**:
For every `SubsetSumInstance` and every fixed `k ≥ 4`, `HasSubsetSum inst` holds if and only if
the uniform-prior integer-payoff `(2m + 1)`-state, `k`-action game `subsetSumGamePad inst k hk`
has a finite-message cheap-talk equilibrium achieving payoff `≥ (3 * T - A) / (2 * m + 1)`
(with exact strict gap `1 / (2m + 1)` on NO instances). -/
theorem fe327_k_ge_4_reduction (inst : SubsetSumInstance) (k : ℕ) (hk : 4 ≤ k) :
    HasSubsetSum inst ↔
      ∃ (M : ℕ) (_ : 1 ≤ M) (σ : Fin (2 * inst.m + 1) → Fin M → ℝ) (x : Fin M → Fin k → ℝ),
        IsCheapTalkEq (subsetSumGamePad inst k hk) σ x ∧
        (3 * (inst.T : ℝ) - ((∑ i, inst.a i : ℕ) : ℝ)) / (2 * inst.m + 1 : ℕ) ≤
          senderPayoff (subsetSumGamePad inst k hk) σ x := by
  constructor
  · intro hyes
    obtain ⟨M, hM, σ, x, heq, hpay⟩ := subsetSum_completeness inst k hk hyes
    exact ⟨M, hM, σ, x, heq, le_of_eq hpay.symm⟩
  · rintro ⟨M, hM, σ, x, heq, hge⟩
    by_contra hno
    have hgap := subsetSum_soundness_gap inst k hk hno hM σ x heq
    have hden : (0 : ℝ) < (2 * inst.m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlt : (3 * (inst.T : ℝ) - ((∑ i, inst.a i : ℕ) : ℝ) - 1) / (2 * inst.m + 1 : ℕ) <
        (3 * (inst.T : ℝ) - ((∑ i, inst.a i : ℕ) : ℝ)) / (2 * inst.m + 1 : ℕ) :=
      div_lt_div_of_pos_right (by linarith) hden
    linarith

/-! ## Section 6: Proposition 4 — Linear Message-Complexity Lower Bound for `k = 4` -/

/-- The `(2m + 1)`-state, `4`-action uniform-prior integer-payoff game with `a_i = 1, T = m`. -/
def msgBoundGameK4 (m : ℕ) : CheapTalkGame (2 * m + 1) 4 :=
  subsetSumGameCore (fun _ : Fin m => 1) m 4

/-- **Proposition 4 (Linear Message-Complexity Lower Bound for `k = 4`)**:
For every `m ≥ 3`, in the `(2m + 1)`-state, `4`-action uniform-prior integer-payoff game
`msgBoundGameK4 m`:
1. An explicit `(m + 1)`-message cheap-talk equilibrium achieves expected sender payoff
   `2 * m / (2 * m + 1)`.
2. Every finite-message cheap-talk equilibrium achieving payoff `≥ 2 * m / (2 * m + 1)` has
   at least `m + 1` distinct active message lotteries (and hence `M ≥ m + 1 = (n + 1) / 2`)! -/
theorem message_lower_bound_k4 (m : ℕ) (hm : 3 ≤ m) :
    (∃ (σ : Fin (2 * m + 1) → Fin (m + 1) → ℝ) (x : Fin (m + 1) → Fin 4 → ℝ),
      IsCheapTalkEq (msgBoundGameK4 m) σ x ∧
      senderPayoff (msgBoundGameK4 m) σ x = (2 * (m : ℝ)) / (2 * m + 1 : ℕ)) ∧
    (∀ (M : ℕ) (_ : 1 ≤ M) (σ : Fin (2 * m + 1) → Fin M → ℝ) (x : Fin M → Fin 4 → ℝ),
      IsCheapTalkEq (msgBoundGameK4 m) σ x →
      (2 * (m : ℝ)) / (2 * m + 1 : ℕ) ≤ senderPayoff (msgBoundGameK4 m) σ x →
      m + 1 ≤ ((Finset.univ.filter (fun msg : Fin M => ∃ ω, 0 < σ ω msg)).image x).card ∧
      m + 1 ≤ M) := by
  classical
  have hsum1 : ∑ _i : Fin m, (1 : ℕ) = m := by simp
  constructor
  · -- Part 1: Explicit (m + 1)-message equilibrium achieving 2m / (2m + 1)
    obtain ⟨σ0, x0, heq0, hpay0⟩ :=
      ss_core_completeness hm (le_refl 4) (fun _ : Fin m => 1) (fun _ => Nat.one_pos)
        m (by omega) Finset.univ hsum1
    have hcard : (Finset.univ : Finset (Fin m)).card = m := Fintype.card_fin m
    let eM : Fin (m + 1) ≃ Fin ((Finset.univ : Finset (Fin m)).card + 1) :=
      finCongr (by omega)
    let σ : Fin (2 * m + 1) → Fin (m + 1) → ℝ := fun ω msg => σ0 ω (eM msg)
    let x : Fin (m + 1) → Fin 4 → ℝ := fun msg => x0 (eM msg)
    refine ⟨σ, x, ⟨fun ω msg => heq0.σ_nonneg ω _, fun ω => ?_, fun msg a => heq0.x_nonneg _ a,
      fun msg => heq0.x_sum _, fun ω msg msg' hp => heq0.senderIC ω (eM msg) (eM msg') hp,
      fun msg a a' hp => heq0.receiverOb (eM msg) a a' hp⟩, ?_⟩
    · rw [Equiv.sum_comp eM (fun msg => σ0 ω msg)]; exact heq0.σ_sum ω
    · have hpeq : senderPayoff (msgBoundGameK4 m) σ x = senderPayoff (msgBoundGameK4 m) σ0 x0 := by
        simp only [senderPayoff, σ, x]
        refine Finset.sum_congr rfl fun ω _ =>
          Equiv.sum_comp eM (fun msg => (msgBoundGameK4 m).μ ω * σ0 ω msg * ∑ a, (msgBoundGameK4 m).uS ω a * x0 msg a)
      rw [hpeq]; dsimp only [msgBoundGameK4]; rw [hpay0, hsum1]
      congr 1; ring
  · -- Part 2: Every optimal equilibrium uses ≥ m + 1 distinct active lotteries!
    intro M hM σ x heq hpay_ge
    set actMsgs := Finset.univ.filter (fun msg : Fin M => ∃ ω, 0 < σ ω msg)
    obtain ⟨_, ⟨msg0, hmsg0_act, hmsg0_apex⟩, hclaim2, _⟩ :=
      ss_core_soundness hm (le_refl 4) hM (fun _ : Fin m => 1) (fun _ => Nat.one_pos)
        m (by omega) (by rw [hsum1]) σ x heq
    have hwt : ∀ ω : Fin (2 * m + 1), ssWeight (fun _ : Fin m => 1) m ω = if ω.val = m then m else 1 := by
      intro ω; dsimp only [ssWeight]; split_ifs <;> first | rfl | omega
    -- Upper bound each state's expected payoff: guards ≤ 0, budget ≤ 2m, items ≤ 0!
    have hstate_val : ∀ (ω : Fin (2 * m + 1)) (msg : Fin M),
        ∑ act : Fin 4, (msgBoundGameK4 m).uS ω act * x msg act =
          (ssWeight (fun _ : Fin m => 1) m ω : ℝ) * ∑ act : Fin 4, (ssUSBase m ω act : ℝ) * x msg act := by
      intro ω msg; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun act _ => by
        simp [msgBoundGameK4, subsetSumGameCore, ssUSInt, act.isLt]; ring
    have hstate_le : ∀ ω : Fin (2 * m + 1),
        ∑ msg : Fin M, σ ω msg * ∑ act : Fin 4, (msgBoundGameK4 m).uS ω act * x msg act ≤
          if ω.val = m then 2 * (m : ℝ) else 0 := by
      intro ω
      have hterm : ∀ msg : Fin M,
          σ ω msg * ∑ act : Fin 4, (msgBoundGameK4 m).uS ω act * x msg act ≤
          σ ω msg * (if ω.val = m then 2 * (m : ℝ) else 0) := by
        intro msg
        by_cases hσ0 : σ ω msg = 0
        · simp [hσ0]
        · have hσpos : 0 < σ ω msg := lt_of_le_of_ne (heq.σ_nonneg ω msg) (Ne.symm hσ0)
          have hact : msg ∈ actMsgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω, hσpos⟩
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hσpos)
          rw [hstate_val ω msg, hwt ω]
          by_cases h1 : ω.val < m
          · rw [if_neg (by omega), if_neg (by omega)]; push_cast; rw [one_mul]
            exact hclaim2 msg hact ω h1
          · by_cases h2 : ω.val = m
            · rw [if_pos h2, if_pos h2]
              have hrho := (ssUSBase_dot_eval hm (x msg) (heq.x_sum msg)).2.2.1
              rw [show (⟨m, _⟩ : Fin (2 * m + 1)) = ω from Fin.ext h2.symm] at hrho
              rw [hrho]; nlinarith [heq.x_nonneg msg 1, Nat.cast_nonneg (α := ℝ) m]
            · rw [if_neg h2, if_neg h2]; push_cast; rw [one_mul]
              let i : Fin m := ⟨ω.val - (m + 1), by omega⟩
              have hle0 := (ss_guard_cone_bounds hm (x msg) (heq.x_nonneg msg)
                (heq.x_sum msg) (hclaim2 msg hact)).2.1 i
              rwa [show (⟨m + 1 + i.val, _⟩ : Fin (2 * m + 1)) = ω from Fin.ext (by simp [i]; omega)] at hle0
      calc ∑ msg : Fin M, σ ω msg * ∑ act : Fin 4, (msgBoundGameK4 m).uS ω act * x msg act
          ≤ ∑ msg : Fin M, σ ω msg * (if ω.val = m then 2 * (m : ℝ) else 0) := Finset.sum_le_sum fun msg _ => hterm msg
        _ = if ω.val = m then 2 * (m : ℝ) else 0 := by rw [← Finset.sum_mul, heq.σ_sum ω, one_mul]
    -- The sum of upper bounds equals 2m / (2m + 1), so EVERY state attains its upper bound!
    have hsum_ub : ∑ ω : Fin (2 * m + 1), (if ω.val = m then 2 * (m : ℝ) else 0) = 2 * (m : ℝ) := by
      have heq' : ∀ ω : Fin (2 * m + 1), (if ω.val = m then 2 * (m : ℝ) else 0) =
          if ω = ⟨m, by omega⟩ then 2 * (m : ℝ) else 0 := by
        intro ω; by_cases h : ω.val = m
        · rw [if_pos h, if_pos (Fin.ext h)]
        · rw [if_neg h, if_neg (fun heq => h (congrArg Fin.val heq))]
      simp_rw [heq']; simp
    have hsum_ge : 2 * (m : ℝ) ≤ ∑ ω : Fin (2 * m + 1),
        ∑ msg : Fin M, σ ω msg * ∑ act : Fin 4, (msgBoundGameK4 m).uS ω act * x msg act := by
      have hpull : senderPayoff (msgBoundGameK4 m) σ x =
          ((1 : ℝ) / (2 * m + 1 : ℕ)) * ∑ ω : Fin (2 * m + 1),
            ∑ msg : Fin M, σ ω msg * ∑ act : Fin 4, (msgBoundGameK4 m).uS ω act * x msg act := by
        simp only [senderPayoff, msgBoundGameK4, subsetSumGameCore]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun msg _ => by ring
      rw [hpull, one_div_mul_eq_div] at hpay_ge
      have hden : (0 : ℝ) < (2 * m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      exact (div_le_div_iff_of_pos_right hden).mp hpay_ge
    -- Therefore for EVERY item i : Fin m, some active message msg_i has x msg_i = ssVertex m 4 i!
    have hex_vert : ∀ i : Fin m, ∃ msg ∈ actMsgs, x msg = ssVertex m 4 i := by
      intro i
      let ωi : Fin (2 * m + 1) := ⟨m + 1 + i.val, by omega⟩
      have hωi_eq : ∑ msg : Fin M, σ ωi msg * ∑ act : Fin 4, (msgBoundGameK4 m).uS ωi act * x msg act = 0 := by
        have hle := hstate_le ωi
        have hne_m : ¬ωi.val = m := by simp [ωi]; omega
        rw [if_neg hne_m] at hle
        by_contra hlt_ne
        have hlt : ∑ msg : Fin M, σ ωi msg * ∑ act : Fin 4, (msgBoundGameK4 m).uS ωi act * x msg act <
            if ωi.val = m then 2 * (m : ℝ) else 0 := by
          rw [if_neg hne_m]; exact lt_of_le_of_ne hle hlt_ne
        have hsum_lt := Finset.sum_lt_sum (fun ω _ => hstate_le ω) ⟨ωi, Finset.mem_univ _, hlt⟩
        linarith
      -- Since ∑ msg, σ ωi msg = 1, some msg has σ ωi msg > 0 AND uS ωi · x msg = 0!
      have hex_m : ∃ msg : Fin M, 0 < σ ωi msg ∧
          ∑ act : Fin 4, (ssUSBase m ωi act : ℝ) * x msg act = 0 := by
        by_contra hnone; push Not at hnone
        have hstrict : ∀ msg : Fin M, 0 < σ ωi msg →
            σ ωi msg * ∑ act : Fin 4, (msgBoundGameK4 m).uS ωi act * x msg act < 0 := by
          intro msg hpos
          have hact : msg ∈ actMsgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ωi, hpos⟩
          rw [hstate_val ωi msg, hwt ωi, if_neg (by simp [ωi]; omega)]; push_cast; rw [one_mul]
          have hle0 := (ss_guard_cone_bounds hm (x msg) (heq.x_nonneg msg)
            (heq.x_sum msg) (hclaim2 msg hact)).2.1 i
          have hlt0 : ∑ act : Fin 4, (ssUSBase m ωi act : ℝ) * x msg act < 0 :=
            lt_of_le_of_ne hle0 (hnone msg hpos)
          exact mul_neg_of_pos_of_neg hpos hlt0
        have hex_pos : ∃ msg : Fin M, 0 < σ ωi msg := by
          by_contra hall; push Not at hall
          have h0 : ∑ msg : Fin M, σ ωi msg ≤ 0 := Finset.sum_nonpos fun msg _ => hall msg
          linarith [heq.σ_sum ωi]
        obtain ⟨msg1, hmsg1⟩ := hex_pos
        have hsum_neg : ∑ msg : Fin M, σ ωi msg * ∑ act : Fin 4, (msgBoundGameK4 m).uS ωi act * x msg act < 0 := by
          calc ∑ msg : Fin M, σ ωi msg * ∑ act : Fin 4, (msgBoundGameK4 m).uS ωi act * x msg act
              < ∑ _msg : Fin M, (0 : ℝ) := by
                refine Finset.sum_lt_sum (fun msg _ => ?_) ⟨msg1, Finset.mem_univ _, hstrict msg1 hmsg1⟩
                by_cases h0 : σ ωi msg = 0
                · simp [h0]
                · exact le_of_lt (hstrict msg (lt_of_le_of_ne (heq.σ_nonneg ωi msg) (Ne.symm h0)))
            _ = 0 := Finset.sum_const_zero
        linarith
      obtain ⟨msg, hσpos, hval0⟩ := hex_m
      have hact : msg ∈ actMsgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ωi, hσpos⟩
      have hval0' : ∑ act : Fin 4, (ssUSBase m ⟨m + 1 + i.val, by omega⟩ act : ℝ) * x msg act = 0 := hval0
      exact ⟨msg, hact, (ss_guard_cone_bounds hm (x msg) (heq.x_nonneg msg)
        (heq.x_sum msg) (hclaim2 msg hact)).2.2 i hval0'⟩
    -- Build the injective map Fin (m + 1) → actMsgs.image x sending 0 ↦ e_2 and i.succ ↦ v_i!
    let target : Fin (m + 1) → Fin 4 → ℝ := Fin.cases (ssApex 4) (fun i => ssVertex m 4 i)
    have htarget_inj : Function.Injective target := by
      have hNpos : (0 : ℝ) < 4 * (m : ℝ) * (m : ℝ) := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      intro u v
      refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v
      · intro _; rfl
      · intro huv; exfalso
        have h1 := congrFun huv 1
        simp [target, ssApex, ssVertex] at h1
      · intro huv; exfalso
        have h1 := congrFun huv 1
        simp [target, ssApex, ssVertex] at h1
      · intro huv
        have h0 := congrFun huv 0
        simp only [target, Fin.cases_succ, ssVertex, ↓reduceIte] at h0
        have hcast : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 :=
          (div_left_inj' (ne_of_gt hNpos)).mp h0
        have hnat : i.val = j.val := by
          have : (i.val : ℝ) = (j.val : ℝ) := by linarith
          exact_mod_cast this
        exact congrArg Fin.succ (Fin.ext hnat)
    have hsub : (Finset.univ : Finset (Fin (m + 1))).image target ⊆ actMsgs.image x := by
      intro z hz
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
      refine Fin.cases ?_ (fun i => ?_) u
      · exact Finset.mem_image.mpr ⟨msg0, hmsg0_act, hmsg0_apex⟩
      · obtain ⟨msg, hmsg_act, hmsg_eq⟩ := hex_vert i
        exact Finset.mem_image.mpr ⟨msg, hmsg_act, hmsg_eq⟩
    have hcard_ge : m + 1 ≤ (actMsgs.image x).card := by
      calc m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := (Fintype.card_fin (m + 1)).symm
        _ = ((Finset.univ : Finset (Fin (m + 1))).image target).card :=
            (Finset.card_image_of_injective _ htarget_inj).symm
        _ ≤ (actMsgs.image x).card := Finset.card_le_card hsub
    have hM_ge : m + 1 ≤ M := by
      calc m + 1 ≤ (actMsgs.image x).card := hcard_ge
        _ ≤ actMsgs.card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = M := Fintype.card_fin M
    exact ⟨hcard_ge, hM_ge⟩

end

end FE327

/-! ## Section 7: Axiom Audit for All Top-Level Theorems -/

#print axioms FE327.three_message_reduction_k3
#print axioms FE327.tightness_k3_four_states
#print axioms FE327.k3Subproblems_card_le
#print axioms FE327.lp_decoupling_iff_k3_exact
#print axioms FE327.lp_decoupling_iff_k3
#print axioms FE327.subsetSum_completeness
#print axioms FE327.subsetSum_soundness_gap
#print axioms FE327.fe327_k_ge_4_reduction
#print axioms FE327.message_lower_bound_k4
