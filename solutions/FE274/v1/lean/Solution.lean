import Mathlib.Basic.ENNReal.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
FE-274: Optimal local tolls and load balancing on identical machines

This file formalizes a complete, self-contained proof that for every integer `d ≥ 2`
(and indeed every `d ≥ 1`), the optimal Price of Anarchy achievable by local toll rules
in finite atomic unit-weight degree-`≤ d` polynomial congestion games (`P d`) equals
the untolled Price of Anarchy of restricted load balancing on identical machines (`Q d`).

Moreover, `P d = Q d = ENNReal.ofReal (L_le d)` where `L_le d = max_{1 ≤ j ≤ d} L_star j`
is the maximum exact-step-1 load-balancing ratio across pure monomials `x^j` (`1 ≤ j ≤ d`),
and `P d` is attained by an explicit cone-linear, nonnegative local toll rule `T_star d`
inducing nondecreasing effective costs.
-/

open scoped BigOperators

namespace FE274
section
open Classical

/-! ## Section 1: Polynomials, Congestion Games, Local Rules, `P d`, and `Q d` -/

/-- A polynomial of degree at most `d` with nonnegative real coefficients,
allowing the zero polynomial. -/
structure LatencyPoly (d : ℕ) where
  coeff : Fin (d + 1) → ℝ
  coeff_nonneg : ∀ j : Fin (d + 1), 0 ≤ coeff j

namespace LatencyPoly

@[ext]
lemma ext {d : ℕ} {ℓ₁ ℓ₂ : LatencyPoly d} (h : ∀ j, ℓ₁.coeff j = ℓ₂.coeff j) : ℓ₁ = ℓ₂ := by
  cases ℓ₁; cases ℓ₂; simp only [mk.injEq]; exact funext h

/-- Evaluation of a nonnegative-coefficient polynomial at a real argument. -/
def eval {d : ℕ} (ℓ : LatencyPoly d) (x : ℝ) : ℝ :=
  ∑ j : Fin (d + 1), ℓ.coeff j * x ^ (j : ℕ)

/-- The zero latency polynomial. -/
def zero (d : ℕ) : LatencyPoly d where
  coeff := fun _ => 0
  coeff_nonneg := fun _ => le_refl 0

/-- Pure monomial `x^j` of degree `j ≤ d`. -/
def monomial (d j : ℕ) (_hj : j ≤ d) : LatencyPoly d where
  coeff := fun i => if i.1 = j then 1 else 0
  coeff_nonneg := fun i => by split_ifs <;> norm_num

/-- Sum of two nonnegative-coefficient polynomials. -/
def add {d : ℕ} (ℓ₁ ℓ₂ : LatencyPoly d) : LatencyPoly d where
  coeff := fun j => ℓ₁.coeff j + ℓ₂.coeff j
  coeff_nonneg := fun j => add_nonneg (ℓ₁.coeff_nonneg j) (ℓ₂.coeff_nonneg j)

/-- Nonnegative scalar multiple of a polynomial. -/
def smul {d : ℕ} (a : ℝ) (ha : 0 ≤ a) (ℓ : LatencyPoly d) : LatencyPoly d where
  coeff := fun j => a * ℓ.coeff j
  coeff_nonneg := fun j => mul_nonneg ha (ℓ.coeff_nonneg j)

lemma eval_zero {d : ℕ} (x : ℝ) : (zero d).eval x = 0 := by
  simp [eval, zero]

lemma eval_monomial {d j : ℕ} (hj : j ≤ d) (x : ℝ) :
    (monomial d j hj).eval x = x ^ j := by
  unfold eval monomial
  rw [Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
  · simp
  · intro i _ hi
    have hne : i.1 ≠ j := fun h => hi (Fin.ext h)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma eval_nonneg {d : ℕ} (ℓ : LatencyPoly d) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ℓ.eval x := by
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (ℓ.coeff_nonneg j) (pow_nonneg hx _)

lemma mul_eval_eq_sum {d : ℕ} (ℓ : LatencyPoly d) (k : ℕ) :
    (k : ℝ) * ℓ.eval (k : ℝ) = ∑ j : Fin (d + 1), ℓ.coeff j * ((k : ℝ) * (k : ℝ) ^ (j : ℕ)) := by
  unfold eval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Auxiliary vanishing lemma for real polynomials evaluated on positive integers. -/
private lemma poly_coeffs_zero_of_eval_pnat_zero :
    ∀ (d : ℕ) (a : Fin (d + 1) → ℝ),
      (∀ k : ℕ+, ∑ j : Fin (d + 1), a j * ((k : ℕ) : ℝ) ^ (j : ℕ) = 0) →
      ∀ j : Fin (d + 1), a j = 0
  | 0, a, h, j => by
    have h1 := h 1
    rw [Fin.sum_univ_one] at h1
    simp only [Fin.val_zero, pow_zero, mul_one] at h1
    have hj : j = 0 := Fin.eq_zero j
    rw [hj]
    exact h1
  | d + 1, a, h, j => by
    have hlast : a (Fin.last (d + 1)) = 0 := by
      by_contra hne
      set c : ℝ := |a (Fin.last (d + 1))|
      have hc : 0 < c := abs_pos.mpr hne
      set B : ℝ := ∑ i : Fin (d + 1), |a i.castSucc|
      have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
      set K : ℕ := Nat.ceil (B / c) + 1
      have hK_pos : 0 < K := Nat.succ_pos _
      have hK_gt : B / c < (K : ℝ) := by
        have h1 : B / c ≤ (Nat.ceil (B / c) : ℝ) := Nat.le_ceil _
        push_cast [K]
        linarith
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      have hK_pow_pos : (0 : ℝ) < (K : ℝ) ^ d := pow_pos (by positivity) d
      have hsum0 := h ⟨K, hK_pos⟩
      rw [Fin.sum_univ_castSucc] at hsum0
      have heq : a (Fin.last (d + 1)) * (K : ℝ) ^ (d + 1) =
          -(∑ i : Fin (d + 1), a i.castSucc * (K : ℝ) ^ (i : ℕ)) := by
        simp only [Fin.val_last, Fin.val_castSucc, PNat.mk_coe] at hsum0
        linarith
      have habs_le : |a (Fin.last (d + 1)) * (K : ℝ) ^ (d + 1)| ≤ B * (K : ℝ) ^ d := by
        rw [heq, abs_neg]
        calc
          |∑ i : Fin (d + 1), a i.castSucc * (K : ℝ) ^ (i : ℕ)|
              ≤ ∑ i : Fin (d + 1), |a i.castSucc * (K : ℝ) ^ (i : ℕ)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin (d + 1), |a i.castSucc| * (K : ℝ) ^ (i : ℕ) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) K) (i : ℕ))]
          _ ≤ ∑ i : Fin (d + 1), |a i.castSucc| * (K : ℝ) ^ d := by
                refine Finset.sum_le_sum fun i _ => ?_
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hK_ge1 (Nat.le_of_lt_succ i.2)) (abs_nonneg _)
          _ = B * (K : ℝ) ^ d := by rw [Finset.sum_mul]
      have habs_eq : |a (Fin.last (d + 1)) * (K : ℝ) ^ (d + 1)| = c * (K : ℝ) * (K : ℝ) ^ d := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) K) (d + 1)), pow_succ']
        ring
      have hlt : B * (K : ℝ) ^ d < c * (K : ℝ) * (K : ℝ) ^ d := by
        have hBc : B < c * (K : ℝ) := by
          have := (div_lt_iff₀ hc).mp hK_gt
          linarith
        exact mul_lt_mul_of_pos_right hBc hK_pow_pos
      linarith
    have hrest : ∀ k : ℕ+, ∑ i : Fin (d + 1), a i.castSucc * ((k : ℕ) : ℝ) ^ (i : ℕ) = 0 := by
      intro k
      have hk := h k
      rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero] at hk
      exact hk
    have hih := poly_coeffs_zero_of_eval_pnat_zero d (fun i => a i.castSucc) hrest
    refine Fin.lastCases hlast (fun i => hih i) j

/-- A polynomial in `LatencyPoly d` is uniquely determined by its values on `ℕ+`. -/
theorem eval_pnat_injective {d : ℕ} :
    Function.Injective (fun (ℓ : LatencyPoly d) (k : ℕ+) => ℓ.eval ((k : ℕ) : ℝ)) := by
  intro ℓ₁ ℓ₂ h
  have hdiff : ∀ k : ℕ+, ∑ j : Fin (d + 1), (ℓ₁.coeff j - ℓ₂.coeff j) * ((k : ℕ) : ℝ) ^ (j : ℕ) = 0 := by
    intro k
    have hk : ℓ₁.eval ((k : ℕ) : ℝ) = ℓ₂.eval ((k : ℕ) : ℝ) := congrFun h k
    unfold eval at hk
    have : ∑ j : Fin (d + 1), (ℓ₁.coeff j - ℓ₂.coeff j) * ((k : ℕ) : ℝ) ^ (j : ℕ) =
        (∑ j : Fin (d + 1), ℓ₁.coeff j * ((k : ℕ) : ℝ) ^ (j : ℕ)) -
        (∑ j : Fin (d + 1), ℓ₂.coeff j * ((k : ℕ) : ℝ) ^ (j : ℕ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  have hzero := poly_coeffs_zero_of_eval_pnat_zero d (fun j => ℓ₁.coeff j - ℓ₂.coeff j) hdiff
  ext j
  linarith [hzero j]

end LatencyPoly

/-- Underlying finite atomic unit-weight congestion game data (before imposing `optCost > 0`). -/
structure GameData (d : ℕ) where
  numPlayers : ℕ
  numResources : ℕ
  numPlayers_pos : 0 < numPlayers
  strategies : Fin numPlayers → Finset (Finset (Fin numResources))
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  strategy_nonempty : ∀ i, ∀ S ∈ strategies i, S.Nonempty
  latency : Fin numResources → LatencyPoly d

/-- Valid strategy of player `i`. -/
abbrev Strategy {d : ℕ} (G : GameData d) (i : Fin G.numPlayers) : Type :=
  { S : Finset (Fin G.numResources) // S ∈ G.strategies i }

/-- Strategy profile assigning each player an allowable resource subset. -/
abbrev Profile {d : ℕ} (G : GameData d) : Type :=
  ∀ i : Fin G.numPlayers, Strategy G i

noncomputable instance instNonemptyStrategy {d : ℕ} (G : GameData d) (i : Fin G.numPlayers) :
    Nonempty (Strategy G i) :=
  let ⟨S, hS⟩ := G.strategies_nonempty i
  ⟨⟨S, hS⟩⟩

/-- Load `x_e(s)`: number of players selecting resource `e` in profile `s`. -/
noncomputable def load {d : ℕ} (G : GameData d) (s : Profile G) (e : Fin G.numResources) : ℕ :=
  (Finset.univ.filter (fun i : Fin G.numPlayers => e ∈ (s i).1)).card

/-- Social cost `C(s) = ∑_e x_e(s) ℓ_e(x_e(s))` (excluding tolls). -/
noncomputable def socialCost {d : ℕ} (G : GameData d) (s : Profile G) : ℝ :=
  ∑ e : Fin G.numResources, (load G s e : ℝ) * (G.latency e).eval (load G s e : ℝ)

/-- Minimum social cost `OPT(G)` across all strategy profiles. -/
noncomputable def optCost {d : ℕ} (G : GameData d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s : Profile G => socialCost G s)

lemma optCost_le {d : ℕ} (G : GameData d) (s : Profile G) :
    optCost G ≤ socialCost G s :=
  Finset.inf'_le (fun s : Profile G => socialCost G s) (Finset.mem_univ s)

lemma le_optCost {d : ℕ} (G : GameData d) {c : ℝ} (hc : ∀ s : Profile G, c ≤ socialCost G s) :
    c ≤ optCost G :=
  Finset.le_inf' Finset.univ_nonempty (fun s : Profile G => socialCost G s) (fun s _ => hc s)

lemma exists_optProfile {d : ℕ} (G : GameData d) :
    ∃ s : Profile G, socialCost G s = optCost G := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s : Profile G => socialCost G s)
  exact ⟨s, hs.symm⟩

/-- An atomic unit-weight congestion game instance with strictly positive minimum social cost. -/
structure CongestionGame (d : ℕ) extends GameData d where
  optCost_pos : 0 < optCost toGameData

/-- A local toll rule assigning each latency polynomial `ℓ` a real toll `T ℓ k` for each `k : ℕ+`. -/
abbrev LocalRule (d : ℕ) : Type := LatencyPoly d → ℕ+ → ℝ

/-- Effective resource cost `ℓ(k) + T(ℓ)(k)` for `k ≥ 1`, and `0` at `k = 0`. -/
def effCost {d : ℕ} (T : LocalRule d) (ℓ : LatencyPoly d) (k : ℕ) : ℝ :=
  if h : 0 < k then ℓ.eval (k : ℝ) + T ℓ ⟨k, h⟩ else 0

/-- Effective cost paid by player `i` in profile `s` under local rule `T`. -/
noncomputable def playerCost {d : ℕ} (G : GameData d) (T : LocalRule d)
    (s : Profile G) (i : Fin G.numPlayers) : ℝ :=
  ∑ e ∈ (s i).1, effCost T (G.latency e) (load G s e)

/-- Pure Nash equilibrium: no player has a strictly profitable unilateral deviation
evaluated at the resulting loads. -/
def IsPNE {d : ℕ} (G : GameData d) (T : LocalRule d) (s : Profile G) : Prop :=
  ∀ (i : Fin G.numPlayers) (S' : Strategy G i),
    playerCost G T s i ≤ playerCost G T (Function.update s i S') i

/-- Equilibrium social-cost ratio `C(s) / OPT(G)` in `ENNReal`, excluding tolls. -/
noncomputable def poaRatio {d : ℕ} (G : CongestionGame d) (s : Profile G.toGameData) : ENNReal :=
  ENNReal.ofReal (socialCost G.toGameData s / optCost G.toGameData)

/-- Worst-case Price of Anarchy of a local rule `T` over all degree-`≤ d` instances and PNEs. -/
noncomputable def rulePoA (d : ℕ) (T : LocalRule d) : ENNReal :=
  ⨆ (G : CongestionGame d) (s : Profile G.toGameData) (_ : IsPNE G.toGameData T s), poaRatio G s

/-- `P_d`: infimum over all local rules of the worst-case Price of Anarchy. -/
noncomputable def P (d : ℕ) : ENNReal :=
  ⨅ (T : LocalRule d), rulePoA d T

/-- Restricted load balancing on identical machines: every player picks one machine from a
nonempty eligible set `E_i`, and all machines share a single latency polynomial `ℓ`. -/
def IsRestrictedIdentical {d : ℕ} (G : CongestionGame d) : Prop :=
  (∀ i : Fin G.numPlayers, ∃ E_i : Finset (Fin G.numResources),
    E_i.Nonempty ∧ G.strategies i = E_i.image (fun e => ({e} : Finset (Fin G.numResources)))) ∧
  (∃ ℓ : LatencyPoly d, ∀ e : Fin G.numResources, G.latency e = ℓ)

/-- The untolled local rule `T ≡ 0`. -/
def untolledRule (d : ℕ) : LocalRule d := fun _ _ => 0

/-- `Q_d`: supremum of the Price of Anarchy over untolled PNEs in restricted identical-machine
load balancing games. -/
noncomputable def Q (d : ℕ) : ENNReal :=
  ⨆ (G : CongestionGame d) (_ : IsRestrictedIdentical G) (s : Profile G.toGameData)
    (_ : IsPNE G.toGameData (untolledRule d) s), poaRatio G s

/-! ## Section 2: Exact-step-1 weights, `L_star`, `L_le`, and Lemma 1 -/

/-- Exact-step-1 rational weights `p_0 = 1`, `p_{k+1} = (y_k / (k+1)) p_k`. -/
def pWeight (y : ℕ → ℕ+) : ℕ → ℚ
  | 0 => 1
  | k + 1 => ((y k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) * pWeight y k

lemma pWeight_pos (y : ℕ → ℕ+) : ∀ k : ℕ, 0 < pWeight y k
  | 0 => by simp [pWeight]
  | k + 1 => by
    unfold pWeight
    have hy : (0 : ℚ) < ((y k : ℕ) : ℚ) := by exact_mod_cast (y k).pos
    have hk : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos k
    exact mul_pos (div_pos hy hk) (pWeight_pos y k)

lemma pWeight_real_pos (y : ℕ → ℕ+) (k : ℕ) : (0 : ℝ) < (pWeight y k : ℝ) := by
  exact_mod_cast pWeight_pos y k

lemma pWeight_recurrence_real (y : ℕ → ℕ+) (k : ℕ) :
    (((y k : ℕ) : ℝ)) * (pWeight y k : ℝ) = ((k + 1 : ℕ) : ℝ) * (pWeight y (k + 1) : ℝ) := by
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hq : ((y k : ℕ) : ℚ) * pWeight y k = ((k + 1 : ℕ) : ℚ) * pWeight y (k + 1) := by
    rw [pWeight]
    field_simp [hk]
  exact_mod_cast hq

/-- Exact-step-1 ratio `R_j(y_0, ..., y_m)` for horizon `m + 1 ≥ 1`. -/
noncomputable def ratioR (j : ℕ) (m : ℕ) (y : ℕ → ℕ+) : ℝ :=
  (∑ k ∈ Finset.range (m + 2), ((k : ℝ) ^ (j + 1)) * (pWeight y k : ℝ)) /
  (∑ k ∈ Finset.range (m + 1), (((y k : ℕ) : ℝ) ^ (j + 1)) * (pWeight y k : ℝ))

lemma ratioR_denom_pos (j m : ℕ) (y : ℕ → ℕ+) :
    0 < ∑ k ∈ Finset.range (m + 1), (((y k : ℕ) : ℝ) ^ (j + 1)) * (pWeight y k : ℝ) := by
  apply Finset.sum_pos
  · intro k _
    have hy : (0 : ℝ) < ((y k : ℕ) : ℝ) := by exact_mod_cast (y k).pos
    exact mul_pos (pow_pos hy _) (pWeight_real_pos y k)
  · exact Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)

lemma ratioR_nonneg (j m : ℕ) (y : ℕ → ℕ+) : 0 ≤ ratioR j m y := by
  unfold ratioR
  apply div_nonneg
  · exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (pow_nonneg (Nat.cast_nonneg k) _) (le_of_lt (pWeight_real_pos y k))
  · exact le_of_lt (ratioR_denom_pos j m y)

/-- Supremum `L_j^*` of exact-step-1 ratios for monomial `x^j`. -/
noncomputable def L_star (j : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (m : ℕ) (y : ℕ → ℕ+), r = ratioR j m y }

/-- `L^*_{\le d} = \max_{1 \le j \le d} L_j^*`. -/
noncomputable def L_le (d : ℕ) : ℝ :=
  if h : (Finset.Icc 1 d).Nonempty then (Finset.Icc 1 d).sup' h L_star else 1

/-- Pointwise inequality (1) for Lemma 1 with `b(k) = 2 k^j`. -/
private lemma lemma1_pointwise {j : ℕ} (hj : 1 ≤ j) (k : ℕ) (y : ℕ+) :
    (k : ℝ) ^ (j + 1) + ((y : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) ^ j) -
      (k : ℝ) * (2 * (k : ℝ) ^ j) ≤
      (2 : ℝ) ^ ((j + 1) ^ 2) * ((y : ℕ) : ℝ) ^ (j + 1) := by
  have hy1 : (1 : ℝ) ≤ ((y : ℕ) : ℝ) := by exact_mod_cast y.pos
  have hy0 : (0 : ℝ) ≤ ((y : ℕ) : ℝ) := by linarith
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((j + 1) ^ 2) := by
    have hexp : 1 ≤ (j + 1) ^ 2 := by nlinarith
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((j + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) hexp
  by_cases hk0 : k = 0
  · subst hk0
    have h0pow : (0 : ℝ) ^ (j + 1) = 0 := zero_pow (Nat.succ_ne_zero j)
    have h0powj : (0 : ℝ) ^ j = 0 := zero_pow (Nat.pos_iff_ne_zero.mp hj)
    have hy_le : ((y : ℕ) : ℝ) ≤ ((y : ℕ) : ℝ) ^ (j + 1) := by
      calc ((y : ℕ) : ℝ) = ((y : ℕ) : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ ((y : ℕ) : ℝ) ^ (j + 1) := pow_le_pow_right₀ hy1 (by omega)
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_pow, mul_one, zero_mul, sub_zero, h0pow]
    calc ((y : ℕ) : ℝ) * 2 = 2 * ((y : ℕ) : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ ((j + 1) ^ 2) * ((y : ℕ) : ℝ) ^ (j + 1) :=
          mul_le_mul hpow2 hy_le hy0 (by positivity)
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have : k + 1 ≤ 2 * k := by omega
      exact_mod_cast this
    have hpow_step : ((k + 1 : ℕ) : ℝ) ^ j ≤ (2 : ℝ) ^ j * (k : ℝ) ^ j := by
      calc ((k + 1 : ℕ) : ℝ) ^ j ≤ (2 * (k : ℝ)) ^ j :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le j
        _ = (2 : ℝ) ^ j * (k : ℝ) ^ j := mul_pow 2 (k : ℝ) j
    have hLHS :
        (k : ℝ) ^ (j + 1) + ((y : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) ^ j) -
          (k : ℝ) * (2 * (k : ℝ) ^ j) ≤
          (k : ℝ) ^ j * ((2 : ℝ) ^ (j + 1) * ((y : ℕ) : ℝ) - (k : ℝ)) := by
      have hmul : ((y : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) ^ j) ≤
          ((y : ℕ) : ℝ) * (2 * ((2 : ℝ) ^ j * (k : ℝ) ^ j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_step (by norm_num)) hy0
      have hring :
          (k : ℝ) ^ (j + 1) + ((y : ℕ) : ℝ) * (2 * ((2 : ℝ) ^ j * (k : ℝ) ^ j)) -
            (k : ℝ) * (2 * (k : ℝ) ^ j) =
            (k : ℝ) ^ j * ((2 : ℝ) ^ (j + 1) * ((y : ℕ) : ℝ) - (k : ℝ)) := by
        rw [pow_succ, pow_succ]
        ring
      linarith
    by_cases hbig : (2 : ℝ) ^ (j + 1) * ((y : ℕ) : ℝ) ≤ (k : ℝ)
    · have hnonpos : (k : ℝ) ^ j * ((2 : ℝ) ^ (j + 1) * ((y : ℕ) : ℝ) - (k : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Nat.cast_nonneg k) j) (by linarith)
      have hRHS_nonneg : 0 ≤ (2 : ℝ) ^ ((j + 1) ^ 2) * ((y : ℕ) : ℝ) ^ (j + 1) := by positivity
      linarith
    · push Not at hbig
      have hk_pow : (k : ℝ) ^ j ≤ ((2 : ℝ) ^ (j + 1) * ((y : ℕ) : ℝ)) ^ j :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (le_of_lt hbig) j
      have hdiff_le : (2 : ℝ) ^ (j + 1) * ((y : ℕ) : ℝ) - (k : ℝ) ≤
          (2 : ℝ) ^ (j + 1) * ((y : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hprod :
          (k : ℝ) ^ j * ((2 : ℝ) ^ (j + 1) * ((y : ℕ) : ℝ) - (k : ℝ)) ≤
            ((2 : ℝ) ^ (j + 1) * ((y : ℕ) : ℝ)) ^ j * ((2 : ℝ) ^ (j + 1) * ((y : ℕ) : ℝ)) :=
        mul_le_mul hk_pow hdiff_le (by linarith) (by positivity)
      have heq_rhs :
          ((2 : ℝ) ^ (j + 1) * ((y : ℕ) : ℝ)) ^ j * ((2 : ℝ) ^ (j + 1) * ((y : ℕ) : ℝ)) =
            (2 : ℝ) ^ ((j + 1) ^ 2) * ((y : ℕ) : ℝ) ^ (j + 1) := by
        rw [← pow_succ, mul_pow, ← pow_mul, sq]
      linarith

/-- Telescoping identity for weighted exact-step-1 differences. -/
private lemma weighted_telescope (y : ℕ → ℕ+) (c : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      (pWeight y k : ℝ) * (((y k : ℕ) : ℝ) * c (k + 1) - (k : ℝ) * c k) =
      ((m + 1 : ℕ) : ℝ) * (pWeight y (m + 1) : ℝ) * c (m + 1) := by
  have hrewrite :
      ∑ k ∈ Finset.range (m + 1),
        (pWeight y k : ℝ) * (((y k : ℕ) : ℝ) * c (k + 1) - (k : ℝ) * c k) =
      ∑ k ∈ Finset.range (m + 1),
        (((k + 1 : ℕ) : ℝ) * (pWeight y (k + 1) : ℝ) * c (k + 1) -
          ((k : ℕ) : ℝ) * (pWeight y k : ℝ) * c k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hrec := pWeight_recurrence_real y k
    calc
      (pWeight y k : ℝ) * (((y k : ℕ) : ℝ) * c (k + 1) - (k : ℝ) * c k)
          = (((y k : ℕ) : ℝ) * (pWeight y k : ℝ)) * c (k + 1) -
            (k : ℝ) * (pWeight y k : ℝ) * c k := by ring
      _ = ((k + 1 : ℕ) : ℝ) * (pWeight y (k + 1) : ℝ) * c (k + 1) -
            (k : ℝ) * (pWeight y k : ℝ) * c k := by rw [hrec]
  rw [hrewrite, Finset.sum_range_sub (fun k => ((k : ℕ) : ℝ) * (pWeight y k : ℝ) * c k)]
  simp

/-- **Lemma 1 (Part A)**: Every exact-step-1 ratio is bounded above by `2^((j+1)^2)`. -/
lemma ratioR_le_bound {j : ℕ} (hj : 1 ≤ j) (m : ℕ) (y : ℕ → ℕ+) :
    ratioR j m y ≤ (2 : ℝ) ^ ((j + 1) ^ 2) := by
  unfold ratioR
  rw [div_le_iff₀ (ratioR_denom_pos j m y)]
  let b : ℕ → ℝ := fun k => 2 * (k : ℝ) ^ j
  have hsum :
      ∑ k ∈ Finset.range (m + 1),
        (pWeight y k : ℝ) * ((k : ℝ) ^ (j + 1) + ((y k : ℕ) : ℝ) * b (k + 1) - (k : ℝ) * b k) ≤
      ∑ k ∈ Finset.range (m + 1),
        (pWeight y k : ℝ) * ((2 : ℝ) ^ ((j + 1) ^ 2) * ((y k : ℕ) : ℝ) ^ (j + 1)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_left (lemma1_pointwise hj k (y k)) (le_of_lt (pWeight_real_pos y k))
  have hLHS_split :
      ∑ k ∈ Finset.range (m + 1),
        (pWeight y k : ℝ) * ((k : ℝ) ^ (j + 1) + ((y k : ℕ) : ℝ) * b (k + 1) - (k : ℝ) * b k) =
      (∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ (j + 1) * (pWeight y k : ℝ)) +
      (∑ k ∈ Finset.range (m + 1),
        (pWeight y k : ℝ) * (((y k : ℕ) : ℝ) * b (k + 1) - (k : ℝ) * b k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hRHS_eq :
      ∑ k ∈ Finset.range (m + 1),
        (pWeight y k : ℝ) * ((2 : ℝ) ^ ((j + 1) ^ 2) * ((y k : ℕ) : ℝ) ^ (j + 1)) =
      (2 : ℝ) ^ ((j + 1) ^ 2) *
        ∑ k ∈ Finset.range (m + 1), (((y k : ℕ) : ℝ) ^ (j + 1)) * (pWeight y k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hLHS_split, weighted_telescope y b m, hRHS_eq] at hsum
  have htail :
      ((m + 1 : ℕ) : ℝ) ^ (j + 1) * (pWeight y (m + 1) : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * (pWeight y (m + 1) : ℝ) * b (m + 1) := by
    dsimp [b]
    have hp : (0 : ℝ) ≤ (pWeight y (m + 1) : ℝ) := le_of_lt (pWeight_real_pos y (m + 1))
    have hpow : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (j + 1) := by positivity
    have hring :
        ((m + 1 : ℕ) : ℝ) * (pWeight y (m + 1) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) ^ j) =
        2 * (((m + 1 : ℕ) : ℝ) ^ (j + 1) * (pWeight y (m + 1) : ℝ)) := by
      rw [pow_succ']
      ring
    rw [hring]
    nlinarith
  rw [Finset.sum_range_succ]
  linarith

lemma ratioR_set_nonempty (j : ℕ) :
    { r : ℝ | ∃ (m : ℕ) (y : ℕ → ℕ+), r = ratioR j m y }.Nonempty :=
  ⟨ratioR j 0 (fun _ => 1), 0, fun _ => 1, rfl⟩

lemma ratioR_set_bddAbove {j : ℕ} (hj : 1 ≤ j) :
    BddAbove { r : ℝ | ∃ (m : ℕ) (y : ℕ → ℕ+), r = ratioR j m y } := by
  refine ⟨(2 : ℝ) ^ ((j + 1) ^ 2), ?_⟩
  rintro r ⟨m, y, rfl⟩
  exact ratioR_le_bound hj m y

lemma ratioR_le_L_star {j : ℕ} (hj : 1 ≤ j) (m : ℕ) (y : ℕ → ℕ+) :
    ratioR j m y ≤ L_star j :=
  le_csSup (ratioR_set_bddAbove hj) ⟨m, y, rfl⟩

/-- **Lemma 1 (Bounds and finiteness)**: For every `j ≥ 1`, `1 ≤ L_star j ≤ 2^((j+1)^2)`. -/
theorem lemma1_L_star_bounds {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ L_star j ∧ L_star j ≤ (2 : ℝ) ^ ((j + 1) ^ 2) := by
  constructor
  · have h1 : ratioR j 0 (fun _ => 1) = 1 := by
      unfold ratioR
      simp [Finset.sum_range_succ, pWeight, zero_pow (Nat.succ_ne_zero j)]
    rw [← h1]
    exact ratioR_le_L_star hj 0 (fun _ => 1)
  · apply csSup_le (ratioR_set_nonempty j)
    rintro r ⟨m, y, rfl⟩
    exact ratioR_le_bound hj m y

lemma L_star_le_L_le {d j : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    L_star j ≤ L_le d := by
  have hne : (Finset.Icc 1 d).Nonempty := ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjd⟩⟩
  unfold L_le
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' L_star (Finset.mem_Icc.mpr ⟨hj1, hjd⟩)

lemma exists_L_star_eq_L_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d ∧ L_star j = L_le d := by
  have hne : (Finset.Icc 1 d).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hd⟩⟩
  unfold L_le
  simp only [hne, ↓reduceDIte]
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hne L_star
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hjeq.symm⟩

lemma one_le_L_le (d : ℕ) : 1 ≤ L_le d := by
  by_cases hd : 1 ≤ d
  · calc (1 : ℝ) ≤ L_star 1 := (lemma1_L_star_bounds (le_refl 1)).1
      _ ≤ L_le d := L_star_le_L_le (le_refl 1) hd
  · have hne : ¬ (Finset.Icc 1 d).Nonempty := by
      rintro ⟨j, hj⟩
      have := (Finset.mem_Icc.mp hj).1
      have := (Finset.mem_Icc.mp hj).2
      omega
    unfold L_le
    simp only [hne, ↓reduceDIte, le_refl]

/-! ## Section 3: Lemma 2 — Universal exact-step-1 lower bound -/

/-- Double-counting identity: summing a resource function over all players' selected resources
equals weighting by resource load. -/
private lemma sum_players_eq_sum_load {d : ℕ} (G : GameData d) (s : Profile G)
    (f : Fin G.numResources → ℝ) :
    (∑ i : Fin G.numPlayers, ∑ e ∈ (s i).1, f e) =
      ∑ e : Fin G.numResources, (load G s e : ℝ) * f e := by
  calc
    (∑ i : Fin G.numPlayers, ∑ e ∈ (s i).1, f e)
        = ∑ i : Fin G.numPlayers, ∑ e : Fin G.numResources, if e ∈ (s i).1 then f e else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext e
          simp
    _ = ∑ e : Fin G.numResources, ∑ i : Fin G.numPlayers, if e ∈ (s i).1 then f e else 0 :=
          Finset.sum_comm
    _ = ∑ e : Fin G.numResources, (load G s e : ℝ) * f e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rfl

/-- Unilateral load behavior: when player `i` deviates to `S'`, the load on any resource
increases by at most `1`. -/
private lemma load_update_le_succ {d : ℕ} (G : GameData d) (s : Profile G)
    (i : Fin G.numPlayers) (S' : Strategy G i) (e : Fin G.numResources) :
    load G (Function.update s i S') e ≤ load G s e + 1 := by
  unfold load
  have hsub :
      Finset.univ.filter (fun p : Fin G.numPlayers => e ∈ (Function.update s i S' p).1) ⊆
      insert i (Finset.univ.filter (fun p : Fin G.numPlayers => e ∈ (s p).1)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hpi : p = i
    · subst hpi; exact Finset.mem_insert_self _ _
    · rw [Function.update_of_ne hpi] at hp
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
  calc
    (Finset.univ.filter (fun p : Fin G.numPlayers => e ∈ (Function.update s i S' p).1)).card
        ≤ (insert i (Finset.univ.filter (fun p : Fin G.numPlayers => e ∈ (s p).1))).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun p : Fin G.numPlayers => e ∈ (s p).1)).card + 1 :=
          Finset.card_insert_le _ _

/-- Exact load change on a newly entered resource `e ∈ S'.1 \ (s i).1`. -/
private lemma load_update_of_mem_not_mem {d : ℕ} (G : GameData d) (s : Profile G)
    (i : Fin G.numPlayers) (S' : Strategy G i) (e : Fin G.numResources)
    (h1 : e ∈ S'.1) (h2 : e ∉ (s i).1) :
    load G (Function.update s i S') e = load G s e + 1 := by
  unfold load
  have heq :
      Finset.univ.filter (fun p : Fin G.numPlayers => e ∈ (Function.update s i S' p).1) =
      insert i (Finset.univ.filter (fun p : Fin G.numPlayers => e ∈ (s p).1)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hpi : p = i
    · subst hpi
      simp [Function.update_self, h1]
    · simp [hpi]
  rw [heq, Finset.card_insert_of_notMem]
  simp [h2]

/-- Positive load on any resource selected by a player. -/
private lemma load_pos_of_mem {d : ℕ} (G : GameData d) (s : Profile G)
    (i : Fin G.numPlayers) {e : Fin G.numResources} (he : e ∈ (s i).1) :
    0 < load G s e := by
  unfold load
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩⟩

/-- Fiber cardinality for Euclidean division `r / b = a` over `Fin (b * c)`. -/
private lemma card_div_fiber (b c : ℕ) (hb : 0 < b) (a : Fin c) :
    (Finset.univ.filter (fun r : Fin (b * c) => r.1 / b = a.1)).card = b := by
  let S := Finset.univ.filter (fun r : Fin (b * c) => r.1 / b = a.1)
  have hbij : Fintype.card { r : Fin (b * c) // r.1 / b = a.1 } = Fintype.card (Fin b) := by
    apply Fintype.card_congr
    exact
      { toFun := fun r => ⟨r.1.1 % b, Nat.mod_lt _ hb⟩
        invFun := fun t =>
          ⟨⟨a.1 * b + t.1, by
            have ha1 : a.1 + 1 ≤ c := a.2
            have ht : t.1 < b := t.2
            have : a.1 * b + t.1 < (a.1 + 1) * b := by nlinarith
            have : (a.1 + 1) * b ≤ b * c := by nlinarith
            omega⟩,
           by
            dsimp only
            rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt t.2, add_zero]⟩
        left_inv := fun r => by
          apply Subtype.ext
          apply Fin.ext
          dsimp only
          have hr : r.1.1 / b = a.1 := r.2
          calc
            a.1 * b + r.1.1 % b = r.1.1 / b * b + r.1.1 % b := by rw [hr]
            _ = b * (r.1.1 / b) + r.1.1 % b := by rw [mul_comm]
            _ = r.1.1 := Nat.div_add_mod r.1.1 b
        right_inv := fun t => by
          apply Fin.ext
          dsimp
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2] }
  rw [Fintype.card_subtype] at hbij
  simpa [S] using hbij

/-- Integer machine counts `M_k = ((m+1)! / k!) * ∏_{r < k} y_r` for Lemma 2. -/
private def machineCount (m : ℕ) (y : ℕ → ℕ+) (k : ℕ) : ℕ :=
  ((m + 1).factorial / k.factorial) * ∏ r ∈ Finset.range k, (y r : ℕ)

private lemma prod_range_pnat_pos (y : ℕ → ℕ+) :
    ∀ k : ℕ, 0 < ∏ r ∈ Finset.range k, (y r : ℕ)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.prod_range_succ]
    exact Nat.mul_pos (prod_range_pnat_pos y k) (y k).pos

private lemma machineCount_pos {m : ℕ} (y : ℕ → ℕ+) {k : ℕ} (hk : k ≤ m + 1) :
    0 < machineCount m y k := by
  unfold machineCount
  apply Nat.mul_pos
  · exact Nat.div_pos (Nat.factorial_le hk) (Nat.factorial_pos k)
  · exact prod_range_pnat_pos y k

private lemma machineCount_recurrence {m : ℕ} (y : ℕ → ℕ+) {k : ℕ} (hk : k < m + 1) :
    (k + 1) * machineCount m y (k + 1) = (y k : ℕ) * machineCount m y k := by
  unfold machineCount
  have hdvd : (k + 1).factorial ∣ (m + 1).factorial := Nat.factorial_dvd_factorial (Nat.succ_le_of_lt hk)
  obtain ⟨q, hq⟩ := hdvd
  have hkfac_pos : 0 < k.factorial := Nat.factorial_pos k
  have hk1fac_pos : 0 < (k + 1).factorial := Nat.factorial_pos (k + 1)
  have hdiv1 : (m + 1).factorial / (k + 1).factorial = q := by
    rw [hq, Nat.mul_div_cancel_left q hk1fac_pos]
  have hdiv0 : (m + 1).factorial / k.factorial = (k + 1) * q := by
    have hq' : (m + 1).factorial = k.factorial * ((k + 1) * q) := by
      rw [hq, Nat.factorial_succ]
      ring
    rw [hq', Nat.mul_div_cancel_left _ hkfac_pos]
  rw [hdiv1, hdiv0, Finset.prod_range_succ]
  ring

private lemma machineCount_cast_eq (m : ℕ) (y : ℕ → ℕ+) :
    ∀ k : ℕ, k ≤ m + 1 →
      (machineCount m y k : ℝ) = ((m + 1).factorial : ℝ) * (pWeight y k : ℝ)
  | 0, _ => by
    simp [machineCount, pWeight]
  | k + 1, hk => by
    have hih := machineCount_cast_eq m y k (Nat.le_of_succ_le hk)
    have hnat : ((k + 1 : ℕ) : ℝ) * (machineCount m y (k + 1) : ℝ) =
        ((y k : ℕ) : ℝ) * (machineCount m y k : ℝ) := by
      exact_mod_cast machineCount_recurrence y (Nat.lt_of_succ_le hk)
    have hrec := pWeight_recurrence_real y k
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hmul :
        ((k + 1 : ℕ) : ℝ) * (machineCount m y (k + 1) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * (((m + 1).factorial : ℝ) * (pWeight y (k + 1) : ℝ)) := by
      calc
        ((k + 1 : ℕ) : ℝ) * (machineCount m y (k + 1) : ℝ)
            = ((y k : ℕ) : ℝ) * (machineCount m y k : ℝ) := hnat
        _ = ((y k : ℕ) : ℝ) * (((m + 1).factorial : ℝ) * (pWeight y k : ℝ)) := by rw [hih]
        _ = ((m + 1).factorial : ℝ) * (((y k : ℕ) : ℝ) * (pWeight y k : ℝ)) := by ring
        _ = ((m + 1).factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * (pWeight y (k + 1) : ℝ)) := by rw [hrec]
        _ = ((k + 1 : ℕ) : ℝ) * (((m + 1).factorial : ℝ) * (pWeight y (k + 1) : ℝ)) := by ring
    exact mul_left_cancel₀ hk_ne hmul

/-- **Lemma 2 (Universal exact-step-1 lower bound)**:
For every `1 ≤ j ≤ d`, horizon `m + 1 ≥ 1`, and positive integer sequence `y`,
there is a restricted identical-machine load balancing game `G` with shared latency `x^j`
and a profile `s` that is a PNE under EVERY local rule `T` with `poaRatio G s ≥ ratioR j m y`. -/
theorem lemma2_universal_lower_bound {d j : ℕ} (_hj1 : 1 ≤ j) (hjd : j ≤ d)
    (m : ℕ) (y : ℕ → ℕ+) :
    ∃ (G : CongestionGame d) (s : Profile G.toGameData),
      IsRestrictedIdentical G ∧
      (∀ T : LocalRule d, IsPNE G.toGameData T s) ∧
      ENNReal.ofReal (ratioR j m y) ≤ poaRatio G s := by
  let M : ℕ → ℕ := machineCount m y
  let Mach := (k : Fin (m + 2)) × Fin (M k.1)
  let Play := (k : Fin (m + 1)) × Fin ((k.1 + 1) * M (k.1 + 1))
  let eMach : Mach ≃ Fin (Fintype.card Mach) := Fintype.equivFin Mach
  let ePlay : Play ≃ Fin (Fintype.card Play) := Fintype.equivFin Play
  have hM_pos : ∀ k : ℕ, k ≤ m + 1 → 0 < M k := fun k hk => machineCount_pos y hk
  have hPlay_nonempty : Nonempty Play :=
    ⟨⟨⟨0, Nat.zero_lt_succ m⟩, ⟨0, by
      have h1 : 0 < M 1 := hM_pos 1 (Nat.succ_le_succ (Nat.zero_le m))
      simpa using h1⟩⟩⟩
  have hPlay_card_pos : 0 < Fintype.card Play := Fintype.card_pos_iff.mpr hPlay_nonempty
  let machS : Play → Mach := fun p =>
    ⟨p.1.succ, ⟨p.2.1 / (p.1.1 + 1), by
      exact Nat.div_lt_of_lt_mul p.2.2⟩⟩
  let machOpt : Play → Mach := fun p =>
    ⟨p.1.castSucc, ⟨p.2.1 / (y p.1.1 : ℕ), by
      have hrec := machineCount_recurrence y p.1.2
      have hlt : p.2.1 < (y p.1.1 : ℕ) * M p.1.1 := by
        simpa [M, hrec] using p.2.2
      exact Nat.div_lt_of_lt_mul hlt⟩⟩
  have hmach_ne : ∀ p : Play, machS p ≠ machOpt p := by
    intro p h
    have h1 := congrArg Sigma.fst h
    have hval := congrArg Fin.val h1
    dsimp [machS, machOpt] at hval
    omega
  let elig : Fin (Fintype.card Play) → Finset (Fin (Fintype.card Mach)) := fun i =>
    {eMach (machS (ePlay.symm i)), eMach (machOpt (ePlay.symm i))}
  let mono : LatencyPoly d := LatencyPoly.monomial d j hjd
  let GD : GameData d :=
    { numPlayers := Fintype.card Play
      numResources := Fintype.card Mach
      numPlayers_pos := hPlay_card_pos
      strategies := fun i => (elig i).image (fun e => ({e} : Finset (Fin (Fintype.card Mach))))
      strategies_nonempty := fun i =>
        ⟨{eMach (machS (ePlay.symm i))}, Finset.mem_image.mpr ⟨_, by simp [elig], rfl⟩⟩
      strategy_nonempty := fun i S hS => by
        rcases Finset.mem_image.mp hS with ⟨e, _, rfl⟩
        exact Finset.singleton_nonempty e
      latency := fun _ => mono }
  -- Every profile has social cost ≥ numPlayers > 0
  have hopt_pos : 0 < optCost GD := by
    have hlb : ∀ s' : Profile GD, (GD.numPlayers : ℝ) ≤ socialCost GD s' := by
      intro s'
      have hcard_one : ∀ i : Fin GD.numPlayers, ((s' i).1.card : ℝ) = 1 := by
        intro i
        rcases Finset.mem_image.mp (s' i).2 with ⟨e, _, he⟩
        rw [← he, Finset.card_singleton, Nat.cast_one]
      have hsum_load : (∑ e : Fin GD.numResources, (load GD s' e : ℝ)) = (GD.numPlayers : ℝ) := by
        have h1 := sum_players_eq_sum_load GD s' (fun _ => (1 : ℝ))
        simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
        rw [← h1]
        have : ∑ i : Fin GD.numPlayers, ((s' i).1.card : ℝ) = ∑ _i : Fin GD.numPlayers, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ => hcard_one i
        rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      unfold socialCost
      rw [← hsum_load]
      refine Finset.sum_le_sum fun e _ => ?_
      change (load GD s' e : ℝ) ≤ (load GD s' e : ℝ) * mono.eval (load GD s' e : ℝ)
      rw [LatencyPoly.eval_monomial hjd]
      by_cases hx : load GD s' e = 0
      · simp [hx]
      · have hx1 : (1 : ℝ) ≤ (load GD s' e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx
        have hpow1 : (1 : ℝ) ≤ (load GD s' e : ℝ) ^ j := one_le_pow₀ hx1
        nlinarith
    have hge : (GD.numPlayers : ℝ) ≤ optCost GD := le_optCost GD hlb
    have hpos : (0 : ℝ) < (GD.numPlayers : ℝ) := by exact_mod_cast GD.numPlayers_pos
    linarith
  let G : CongestionGame d := { toGameData := GD, optCost_pos := hopt_pos }
  have hRI : IsRestrictedIdentical G := by
    refine ⟨fun i => ⟨elig i, ⟨eMach (machS (ePlay.symm i)), by simp [elig]⟩, rfl⟩,
      ⟨mono, fun _ => rfl⟩⟩
  -- Define profiles s and sOpt
  let s : Profile GD := fun i =>
    ⟨{eMach (machS (ePlay.symm i))}, Finset.mem_image.mpr ⟨_, by simp [elig], rfl⟩⟩
  let sOpt : Profile GD := fun i =>
    ⟨{eMach (machOpt (ePlay.symm i))}, Finset.mem_image.mpr ⟨_, by simp [elig], rfl⟩⟩
  -- Exact load formulas for s and sOpt
  have hload_s : ∀ (k : Fin (m + 2)) (a : Fin (M k.1)), load GD s (eMach ⟨k, a⟩) = k.1 := by
    intro k a
    unfold load
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin GD.numPlayers => eMach ⟨k, a⟩ ∈ (s i).1)).card =
        (Finset.univ.filter (fun p : Play => machS p = ⟨k, a⟩)).card := by
      refine Finset.card_bij (fun i _ => ePlay.symm i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Finset.mem_singleton] at hi ⊢
        exact eMach.injective hi.symm
      · intro i₁ _ i₂ _ h
        exact ePlay.symm.injective h
      · intro p hp
        refine ⟨ePlay p, ?_, ePlay.symm_apply_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Finset.mem_singleton,
          Equiv.symm_apply_apply] at hp ⊢
        exact congrArg eMach hp.symm
    rw [hcard_eq]
    clear hcard_eq
    revert a
    refine Fin.cases ?_ ?_ k
    · -- k = 0: no player has machS p at level 0
      intro a
      change (Finset.univ.filter (fun p : Play => machS p = ⟨0, a⟩)).card = 0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h
      have h1 := congrArg Sigma.fst h
      exact Fin.succ_ne_zero _ h1
    · -- k = k'.succ
      intro k' a
      have hcard_k' :
          (Finset.univ.filter (fun p : Play => machS p = ⟨k'.succ, a⟩)).card =
          (Finset.univ.filter (fun r : Fin ((k'.1 + 1) * M (k'.1 + 1)) => r.1 / (k'.1 + 1) = a.1)).card := by
        refine Finset.card_bij
          (fun p hp => by
            have hp' : machS p = ⟨k'.succ, a⟩ := (Finset.mem_filter.mp hp).2
            have hk1 : p.1 = k' := Fin.succ_injective _ (congrArg Sigma.fst hp')
            exact hk1 ▸ p.2)
          ?_ ?_ ?_
        · intro p hp
          have hp' : machS p = ⟨k'.succ, a⟩ := (Finset.mem_filter.mp hp).2
          rcases p with ⟨k'', r⟩
          have hk1 : k'' = k' := Fin.succ_injective _ (congrArg Sigma.fst hp')
          subst hk1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp [machS] at hp'
          have ha_eq : (⟨r.1 / (k''.1 + 1), Nat.div_lt_of_lt_mul r.2⟩ : Fin (M (k''.1 + 1))) = a :=
            eq_of_heq (Sigma.mk.inj_iff.mp hp').2
          exact congrArg Fin.val ha_eq
        · intro p₁ hp₁ p₂ hp₂ heq
          have hp₁' : machS p₁ = ⟨k'.succ, a⟩ := (Finset.mem_filter.mp hp₁).2
          have hp₂' : machS p₂ = ⟨k'.succ, a⟩ := (Finset.mem_filter.mp hp₂).2
          rcases p₁ with ⟨k₁, r₁⟩
          rcases p₂ with ⟨k₂, r₂⟩
          have hk₁ : k₁ = k' := Fin.succ_injective _ (congrArg Sigma.fst hp₁')
          have hk₂ : k₂ = k' := Fin.succ_injective _ (congrArg Sigma.fst hp₂')
          subst hk₁; subst hk₂
          dsimp at heq
          rw [heq]
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨⟨k', r⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp [machS]
          congr 1
          exact Fin.ext hr
      rw [hcard_k', card_div_fiber (k'.1 + 1) (M (k'.1 + 1)) (Nat.succ_pos k'.1) a]
      rfl
  have hload_sOpt : ∀ (k : Fin (m + 2)) (a : Fin (M k.1)),
      load GD sOpt (eMach ⟨k, a⟩) = if h : k.1 < m + 1 then (y k.1 : ℕ) else 0 := by
    intro k a
    unfold load
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin GD.numPlayers => eMach ⟨k, a⟩ ∈ (sOpt i).1)).card =
        (Finset.univ.filter (fun p : Play => machOpt p = ⟨k, a⟩)).card := by
      refine Finset.card_bij (fun i _ => ePlay.symm i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sOpt, Finset.mem_singleton] at hi ⊢
        exact eMach.injective hi.symm
      · intro i₁ _ i₂ _ h
        exact ePlay.symm.injective h
      · intro p hp
        refine ⟨ePlay p, ?_, ePlay.symm_apply_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sOpt, Finset.mem_singleton,
          Equiv.symm_apply_apply] at hp ⊢
        exact congrArg eMach hp.symm
    rw [hcard_eq]
    clear hcard_eq
    revert a
    refine Fin.lastCases ?_ ?_ k
    · -- k = last (m + 1)
      intro a
      have hnot : ¬ ((Fin.last (m + 1) : Fin (m + 2)).1 < m + 1) := by simp
      simp only [hnot, ↓reduceDIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h
      have h1 := congrArg Sigma.fst h
      exact Fin.castSucc_ne_last p.1 h1
    · -- k = k'.castSucc
      intro k' a
      simp only [Fin.val_castSucc, k'.2, ↓reduceDIte]
      have hrec : (k'.1 + 1) * M (k'.1 + 1) = (y k'.1 : ℕ) * M k'.1 :=
        machineCount_recurrence y k'.2
      have hcard_k' :
          (Finset.univ.filter (fun p : Play => machOpt p = ⟨k'.castSucc, a⟩)).card =
          (Finset.univ.filter (fun r : Fin ((y k'.1 : ℕ) * M k'.1) => r.1 / (y k'.1 : ℕ) = a.1)).card := by
        refine Finset.card_bij
          (fun p hp => by
            have hp' : machOpt p = ⟨k'.castSucc, a⟩ := (Finset.mem_filter.mp hp).2
            have hk1 : p.1 = k' := Fin.castSucc_injective _ (congrArg Sigma.fst hp')
            exact ⟨p.2.1, by rw [← hrec, ← hk1]; exact p.2.2⟩)
          ?_ ?_ ?_
        · intro p hp
          have hp' : machOpt p = ⟨k'.castSucc, a⟩ := (Finset.mem_filter.mp hp).2
          rcases p with ⟨k'', r⟩
          have hk1 : k'' = k' := Fin.castSucc_injective _ (congrArg Sigma.fst hp')
          subst hk1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp [machOpt] at hp'
          have ha_eq : (⟨r.1 / (y k''.1 : ℕ), _⟩ : Fin (M k''.1)) = a :=
            eq_of_heq (Sigma.mk.inj_iff.mp hp').2
          exact congrArg Fin.val ha_eq
        · intro p₁ hp₁ p₂ hp₂ heq
          have hp₁' : machOpt p₁ = ⟨k'.castSucc, a⟩ := (Finset.mem_filter.mp hp₁).2
          have hp₂' : machOpt p₂ = ⟨k'.castSucc, a⟩ := (Finset.mem_filter.mp hp₂).2
          rcases p₁ with ⟨k₁, r₁⟩
          rcases p₂ with ⟨k₂, r₂⟩
          have hk₁ : k₁ = k' := Fin.castSucc_injective _ (congrArg Sigma.fst hp₁')
          have hk₂ : k₂ = k' := Fin.castSucc_injective _ (congrArg Sigma.fst hp₂')
          subst hk₁; subst hk₂
          have hr : r₁.1 = r₂.1 := by simpa using congrArg Fin.val heq
          congr 1
          exact Fin.ext hr
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨⟨k', ⟨r.1, by rw [hrec]; exact r.2⟩⟩, ?_, by apply Fin.ext; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp [machOpt]
          congr 1
          exact Fin.ext hr
      rw [hcard_k', card_div_fiber (y k'.1 : ℕ) (M k'.1) (y k'.1).pos a]
  -- Universal PNE verification for every local rule T
  have hPNE : ∀ T : LocalRule d, IsPNE GD T s := by
    intro T i S'
    set p : Play := ePlay.symm i
    have hS'_mem : S'.1 ∈ GD.strategies i := S'.2
    rcases Finset.mem_image.mp hS'_mem with ⟨e', he', he'_eq⟩
    simp only [elig, Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl
    · -- S' = s i (no deviation)
      have hS'_eq : S' = s i := Subtype.ext he'_eq.symm
      rw [hS'_eq, Function.update_eq_self]
    · -- S' = {eMach (machOpt p)} (exact-step-1 deviation)
      have hne_res : eMach (machOpt p) ≠ eMach (machS p) :=
        fun h => hmach_ne p (eMach.injective h).symm
      have hnot_mem : eMach (machOpt p) ∉ (s i).1 := by
        simp [s, p, hne_res]
      have hmem_S' : eMach (machOpt p) ∈ S'.1 := by
        rw [← he'_eq]; exact Finset.mem_singleton_self _
      have hload_dev : load GD (Function.update s i S') (eMach (machOpt p)) = p.1.1 + 1 := by
        rw [load_update_of_mem_not_mem GD s i S' (eMach (machOpt p)) hmem_S' hnot_mem]
        have := hload_s p.1.castSucc (machOpt p).2
        simpa [machOpt] using this
      have hload_cur : load GD s (eMach (machS p)) = p.1.1 + 1 := by
        have := hload_s p.1.succ (machS p).2
        simpa [machS] using this
      unfold playerCost
      have hsi : (s i).1 = {eMach (machS p)} := rfl
      have hupd : (Function.update s i S' i).1 = {eMach (machOpt p)} := by
        rw [Function.update_self, ← he'_eq]
      rw [hsi, hupd, Finset.sum_singleton, Finset.sum_singleton]
      change effCost T mono (load GD s (eMach (machS p))) ≤
        effCost T mono (load GD (Function.update s i S') (eMach (machOpt p)))
      rw [hload_cur, hload_dev]
  -- Social costs of s and sOpt
  have hcost_s :
      socialCost GD s =
      ((m + 1).factorial : ℝ) * ∑ k ∈ Finset.range (m + 2), ((k : ℝ) ^ (j + 1)) * (pWeight y k : ℝ) := by
    unfold socialCost
    rw [← Equiv.sum_comp eMach]
    rw [Fintype.sum_sigma]
    have hinner : ∀ k : Fin (m + 2),
        (∑ a : Fin (M k.1), (load GD s (eMach ⟨k, a⟩) : ℝ) *
          (GD.latency (eMach ⟨k, a⟩)).eval (load GD s (eMach ⟨k, a⟩) : ℝ)) =
        ((m + 1).factorial : ℝ) * ((k.1 : ℝ) ^ (j + 1) * (pWeight y k.1 : ℝ)) := by
      intro k
      have hterm : ∀ a : Fin (M k.1),
          (load GD s (eMach ⟨k, a⟩) : ℝ) *
            (GD.latency (eMach ⟨k, a⟩)).eval (load GD s (eMach ⟨k, a⟩) : ℝ) =
          (k.1 : ℝ) ^ (j + 1) := by
        intro a
        rw [hload_s k a]
        change (k.1 : ℝ) * mono.eval (k.1 : ℝ) = (k.1 : ℝ) ^ (j + 1)
        rw [LatencyPoly.eval_monomial hjd, pow_succ']
      rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, machineCount_cast_eq m y k.1 (Nat.le_of_lt_succ k.2)]
      ring
    rw [Finset.sum_congr rfl (fun k _ => hinner k), ← Finset.mul_sum]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) ^ (j + 1) * (pWeight y k : ℝ)) (m + 2)
  have hcost_sOpt :
      socialCost GD sOpt =
      ((m + 1).factorial : ℝ) *
        ∑ k ∈ Finset.range (m + 1), (((y k : ℕ) : ℝ) ^ (j + 1)) * (pWeight y k : ℝ) := by
    unfold socialCost
    rw [← Equiv.sum_comp eMach]
    rw [Fintype.sum_sigma]
    rw [Fin.sum_univ_castSucc]
    have hlast :
        (∑ a : Fin (M (Fin.last (m + 1)).1),
          (load GD sOpt (eMach ⟨Fin.last (m + 1), a⟩) : ℝ) *
            (GD.latency (eMach ⟨Fin.last (m + 1), a⟩)).eval
              (load GD sOpt (eMach ⟨Fin.last (m + 1), a⟩) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      rw [hload_sOpt (Fin.last (m + 1)) a]
      simp
    rw [hlast, add_zero]
    have hinner : ∀ k : Fin (m + 1),
        (∑ a : Fin (M k.castSucc.1), (load GD sOpt (eMach ⟨k.castSucc, a⟩) : ℝ) *
          (GD.latency (eMach ⟨k.castSucc, a⟩)).eval (load GD sOpt (eMach ⟨k.castSucc, a⟩) : ℝ)) =
        ((m + 1).factorial : ℝ) * ((((y k.1 : ℕ) : ℝ) ^ (j + 1)) * (pWeight y k.1 : ℝ)) := by
      intro k
      have hterm : ∀ a : Fin (M k.castSucc.1),
          (load GD sOpt (eMach ⟨k.castSucc, a⟩) : ℝ) *
            (GD.latency (eMach ⟨k.castSucc, a⟩)).eval (load GD sOpt (eMach ⟨k.castSucc, a⟩) : ℝ) =
          ((y k.1 : ℕ) : ℝ) ^ (j + 1) := by
        intro a
        rw [hload_sOpt k.castSucc a]
        simp only [Fin.val_castSucc, k.2, ↓reduceDIte]
        change ((y k.1 : ℕ) : ℝ) * mono.eval ((y k.1 : ℕ) : ℝ) = ((y k.1 : ℕ) : ℝ) ^ (j + 1)
        rw [LatencyPoly.eval_monomial hjd, pow_succ']
      rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      change (M k.1 : ℝ) * ((y k.1 : ℕ) : ℝ) ^ (j + 1) = _
      rw [machineCount_cast_eq m y k.1 (Nat.le_of_lt k.2)]
      ring
    rw [Finset.sum_congr rfl (fun k _ => hinner k), ← Finset.mul_sum]
    congr 1
    exact Fin.sum_univ_eq_sum_range
      (fun k => (((y k : ℕ) : ℝ) ^ (j + 1)) * (pWeight y k : ℝ)) (m + 1)
  -- Ratio bound
  have hratio : ratioR j m y ≤ socialCost GD s / optCost GD := by
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (m + 1)
    have hcost_sOpt_pos : 0 < socialCost GD sOpt := by
      rw [hcost_sOpt]
      exact mul_pos hfac_pos (ratioR_denom_pos j m y)
    have hcost_s_nonneg : 0 ≤ socialCost GD s := by
      have : 0 < optCost GD := hopt_pos
      linarith [optCost_le GD s]
    have hdiv_eq : socialCost GD s / socialCost GD sOpt = ratioR j m y := by
      rw [hcost_s, hcost_sOpt, mul_div_mul_left _ _ (ne_of_gt hfac_pos)]
      rfl
    rw [← hdiv_eq]
    exact div_le_div_of_nonneg_left hcost_s_nonneg hopt_pos (optCost_le GD sOpt)
  exact ⟨G, s, hRI, hPNE, ENNReal.ofReal_le_ofReal hratio⟩

/-- Helper transferring a real lower bound on all `ratioR j m y` into `ENNReal.ofReal (L_star j) ≤ x`. -/
private lemma ofReal_L_star_le {j : ℕ} {x : ENNReal}
    (hx : ∀ (m : ℕ) (y : ℕ → ℕ+), ENNReal.ofReal (ratioR j m y) ≤ x) :
    ENNReal.ofReal (L_star j) ≤ x := by
  by_cases htop : x = ⊤
  · rw [htop]; exact le_top
  · have hxr : ENNReal.ofReal x.toReal = x := ENNReal.ofReal_toReal htop
    rw [← hxr]
    apply ENNReal.ofReal_le_ofReal
    apply csSup_le (ratioR_set_nonempty j)
    rintro r ⟨m, y, rfl⟩
    have h1 := hx m y
    rw [← hxr] at h1
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1

/-- Consequence of Lemma 2: `ENNReal.ofReal (L_le d) ≤ P d` and `ENNReal.ofReal (L_le d) ≤ Q d`. -/
theorem lemma2_L_le_lower_bounds {d : ℕ} (hd : 1 ≤ d) :
    ENNReal.ofReal (L_le d) ≤ P d ∧ ENNReal.ofReal (L_le d) ≤ Q d := by
  obtain ⟨j, hj1, hjd, hj_eq⟩ := exists_L_star_eq_L_le hd
  rw [← hj_eq]
  constructor
  · apply le_iInf
    intro T
    apply ofReal_L_star_le
    intro m y
    obtain ⟨G, s, _, hPNE, hrat⟩ := lemma2_universal_lower_bound hj1 hjd m y
    exact hrat.trans (le_iSup_of_le G (le_iSup_of_le s (le_iSup_of_le (hPNE T) (le_refl _))))
  · apply ofReal_L_star_le
    intro m y
    obtain ⟨G, s, hRI, hPNE, hrat⟩ := lemma2_universal_lower_bound hj1 hjd m y
    exact hrat.trans
      (le_iSup_of_le G (le_iSup_of_le hRI (le_iSup_of_le s
        (le_iSup_of_le (hPNE (untolledRule d)) (le_refl _)))))

/-! ## Section 4: Lemma 3 — Greedy dual sequence at `ρ = L_star j` -/

/-- Step objective `g_k(y) = (L_j^* y^{j+1} + k a - k^{j+1}) / y` for Lemma 3. -/
private noncomputable def greedyObj (j k : ℕ) (a : ℝ) (y : ℕ+) : ℝ :=
  (L_star j * ((y : ℕ) : ℝ) ^ (j + 1) + (k : ℝ) * a - (k : ℝ) ^ (j + 1)) / ((y : ℕ) : ℝ)

/-- Global attainment of the infimum of `greedyObj j k a` over `y : ℕ+`. -/
private lemma greedyObj_exists_min {j : ℕ} (hj : 1 ≤ j) (k : ℕ) (a : ℝ) :
    ∃ y₀ : ℕ+, ∀ y : ℕ+, greedyObj j k a y₀ ≤ greedyObj j k a y := by
  let A : ℝ := (k : ℝ) * a - (k : ℝ) ^ (j + 1)
  have hL : 1 ≤ L_star j := (lemma1_L_star_bounds hj).1
  let Y : ℕ := Nat.ceil (|greedyObj j k a 1| + |A|) + 1
  have hY_pos : 0 < Y := Nat.succ_pos _
  have hY_gt : |greedyObj j k a 1| + |A| < (Y : ℝ) := by
    have h1 : |greedyObj j k a 1| + |A| ≤ (Nat.ceil (|greedyObj j k a 1| + |A|) : ℝ) :=
      Nat.le_ceil _
    push_cast [Y]
    linarith
  -- Minimize over the finite nonempty set `Finset.Icc 1 Y`
  let fNat : ℕ → ℝ := fun n => if h : 0 < n then greedyObj j k a ⟨n, h⟩ else 0
  have hS_ne : (Finset.Icc 1 Y).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hY_pos⟩⟩
  obtain ⟨n₀, hn₀_mem, hn₀_min⟩ := Finset.exists_min_image (Finset.Icc 1 Y) fNat hS_ne
  have hn₀_pos : 0 < n₀ := (Finset.mem_Icc.mp hn₀_mem).1
  refine ⟨⟨n₀, hn₀_pos⟩, ?_⟩
  intro y
  by_cases hyY : (y : ℕ) ≤ Y
  · have hy_mem : (y : ℕ) ∈ Finset.Icc 1 Y := Finset.mem_Icc.mpr ⟨y.pos, hyY⟩
    have hle : fNat n₀ ≤ fNat (y : ℕ) := hn₀_min (y : ℕ) hy_mem
    dsimp [fNat] at hle
    simp only [hn₀_pos, y.pos, ↓reduceDIte] at hle
    exact hle
  · push Not at hyY
    have h1_mem : 1 ∈ Finset.Icc 1 Y := Finset.mem_Icc.mpr ⟨le_refl 1, hY_pos⟩
    have hle1 : greedyObj j k a ⟨n₀, hn₀_pos⟩ ≤ greedyObj j k a 1 := by
      have h1 : fNat n₀ ≤ fNat 1 := hn₀_min 1 h1_mem
      dsimp [fNat] at h1
      simp only [hn₀_pos, ↓reduceDIte] at h1
      exact h1
    have hy_pos : (0 : ℝ) < ((y : ℕ) : ℝ) := by exact_mod_cast y.pos
    have hy_ge1 : (1 : ℝ) ≤ ((y : ℕ) : ℝ) := by exact_mod_cast y.pos
    have hy_gtY : (Y : ℝ) < ((y : ℕ) : ℝ) := by exact_mod_cast hyY
    have hform : greedyObj j k a y = L_star j * ((y : ℕ) : ℝ) ^ j + A / ((y : ℕ) : ℝ) := by
      unfold greedyObj
      dsimp [A]
      rw [pow_succ]
      field_simp [ne_of_gt hy_pos]
      ring
    have hterm1 : ((y : ℕ) : ℝ) ≤ L_star j * ((y : ℕ) : ℝ) ^ j := by
      calc ((y : ℕ) : ℝ) = 1 * ((y : ℕ) : ℝ) ^ 1 := by simp
        _ ≤ L_star j * ((y : ℕ) : ℝ) ^ j :=
            mul_le_mul hL (pow_le_pow_right₀ hy_ge1 hj) (by positivity) (by linarith)
    have hterm2 : -|A| ≤ A / ((y : ℕ) : ℝ) := by
      have hdiv : |A| / ((y : ℕ) : ℝ) ≤ |A| := div_le_self (abs_nonneg A) hy_ge1
      have hneg : -|A| / ((y : ℕ) : ℝ) ≤ A / ((y : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (neg_abs_le A) (le_of_lt hy_pos)
      rw [neg_div] at hneg
      linarith
    have h1_le_abs : greedyObj j k a 1 ≤ |greedyObj j k a 1| := le_abs_self _
    linarith

/-- Greedy dual sequence `c_j(k)` defined recursively at `ρ = L_star j`. -/
noncomputable def cGreedy (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => sInf (Set.range (greedyObj j k (cGreedy j k)))

lemma cGreedy_zero (j : ℕ) : cGreedy j 0 = 0 := rfl

/-- **Lemma 3 (Part 1)**: Attainment and lower-bound property of the greedy infimum at step `k`. -/
lemma cGreedy_step_attained {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (∃ y₀ : ℕ+, cGreedy j (k + 1) = greedyObj j k (cGreedy j k) y₀) ∧
    (∀ y : ℕ+, cGreedy j (k + 1) ≤ greedyObj j k (cGreedy j k) y) := by
  obtain ⟨y₀, hy₀⟩ := greedyObj_exists_min hj k (cGreedy j k)
  have hleast : IsLeast (Set.range (greedyObj j k (cGreedy j k))) (greedyObj j k (cGreedy j k) y₀) := by
    refine ⟨⟨y₀, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hy₀ y
  have heq : cGreedy j (k + 1) = greedyObj j k (cGreedy j k) y₀ := hleast.csInf_eq
  refine ⟨⟨y₀, heq⟩, fun y => ?_⟩
  rw [heq]
  exact hy₀ y

/-- **Lemma 3 (Part 2)**: For every `m ≥ 1`, `m^j ≤ cGreedy j m`. -/
lemma cGreedy_ge_pow {j : ℕ} (hj : 1 ≤ j) : ∀ (m : ℕ), 1 ≤ m → (m : ℝ) ^ j ≤ cGreedy j m := by
  -- Extract a minimizer sequence `yOpt : ℕ → ℕ+`
  have hex : ∀ k : ℕ, ∃ y₀ : ℕ+, cGreedy j (k + 1) = greedyObj j k (cGreedy j k) y₀ :=
    fun k => (cGreedy_step_attained hj k).1
  let yOpt : ℕ → ℕ+ := fun k => Classical.choose (hex k)
  have hyOpt : ∀ k : ℕ, cGreedy j (k + 1) = greedyObj j k (cGreedy j k) (yOpt k) :=
    fun k => Classical.choose_spec (hex k)
  have hstep_eq : ∀ k : ℕ,
      (k : ℝ) ^ (j + 1) + ((yOpt k : ℕ) : ℝ) * cGreedy j (k + 1) - (k : ℝ) * cGreedy j k =
      L_star j * ((yOpt k : ℕ) : ℝ) ^ (j + 1) := by
    intro k
    have h := hyOpt k
    unfold greedyObj at h
    have hy_ne : ((yOpt k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.pos_iff_ne_zero.mp (yOpt k).pos
    have hmul := (eq_div_iff hy_ne).mp h
    linarith
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ (j + 1) * (pWeight yOpt k : ℝ)) +
      ((n + 1 : ℕ) : ℝ) * (pWeight yOpt (n + 1) : ℝ) * cGreedy j (n + 1) =
      L_star j * ∑ k ∈ Finset.range (n + 1), (((yOpt k : ℕ) : ℝ) ^ (j + 1)) * (pWeight yOpt k : ℝ) := by
    rw [← weighted_telescope yOpt (cGreedy j) n, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hstep_eq k
    calc
      (k : ℝ) ^ (j + 1) * (pWeight yOpt k : ℝ) +
          (pWeight yOpt k : ℝ) * (((yOpt k : ℕ) : ℝ) * cGreedy j (k + 1) - (k : ℝ) * cGreedy j k)
          = (pWeight yOpt k : ℝ) *
              ((k : ℝ) ^ (j + 1) + ((yOpt k : ℕ) : ℝ) * cGreedy j (k + 1) - (k : ℝ) * cGreedy j k) := by ring
      _ = (pWeight yOpt k : ℝ) * (L_star j * ((yOpt k : ℕ) : ℝ) ^ (j + 1)) := by rw [hk]
      _ = L_star j * ((((yOpt k : ℕ) : ℝ) ^ (j + 1)) * (pWeight yOpt k : ℝ)) := by ring
  have hrat_le : ratioR j n yOpt ≤ L_star j := ratioR_le_L_star hj n yOpt
  unfold ratioR at hrat_le
  have hden_pos := ratioR_denom_pos j n yOpt
  have hnum_le := (div_le_iff₀ hden_pos).mp hrat_le
  rw [Finset.sum_range_succ] at hnum_le
  have hcmp :
      ((n + 1 : ℕ) : ℝ) ^ (j + 1) * (pWeight yOpt (n + 1) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * (pWeight yOpt (n + 1) : ℝ) * cGreedy j (n + 1) := by
    linarith
  have hfac_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * (pWeight yOpt (n + 1) : ℝ) :=
    mul_pos (by exact_mod_cast Nat.succ_pos n) (pWeight_real_pos yOpt (n + 1))
  have hrewrite :
      ((n + 1 : ℕ) : ℝ) ^ (j + 1) * (pWeight yOpt (n + 1) : ℝ) =
      (((n + 1 : ℕ) : ℝ) * (pWeight yOpt (n + 1) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ j := by
    rw [pow_succ']
    ring
  rw [hrewrite] at hcmp
  exact le_of_mul_le_mul_left hcmp hfac_pos

/-- **Lemma 3 (Part 3)**: Smoothness inequality (4) for `cGreedy j` for all `k, y : ℕ`. -/
theorem lemma3_cGreedy_smooth {j : ℕ} (hj : 1 ≤ j) (k y : ℕ) :
    (k : ℝ) ^ (j + 1) + (y : ℝ) * cGreedy j (k + 1) - (k : ℝ) * cGreedy j k ≤
      L_star j * (y : ℝ) ^ (j + 1) := by
  by_cases hy : y = 0
  · subst hy
    have h0pow : (0 : ℝ) ^ (j + 1) = 0 := zero_pow (Nat.succ_ne_zero j)
    simp only [Nat.cast_zero, zero_mul, add_zero, h0pow, mul_zero]
    by_cases hk : k = 0
    · subst hk; simp [zero_pow (Nat.succ_ne_zero j)]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hge := cGreedy_ge_pow hj k hk1
      have hmul : (k : ℝ) * (k : ℝ) ^ j ≤ (k : ℝ) * cGreedy j k :=
        mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg k)
      rw [pow_succ']
      linarith
  · have hy_pos : 0 < y := Nat.pos_of_ne_zero hy
    have hle := (cGreedy_step_attained hj k).2 ⟨y, hy_pos⟩
    unfold greedyObj at hle
    have hyR_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
    have hmul := (le_div_iff₀ hyR_pos).mp hle
    simp only [PNat.mk_coe] at hmul
    linarith

/-! ## Section 5: Lemma 4 — Monotonization Lemma -/

/-- Elementary algebraic convexity of `x ↦ x^n` on `[0, ∞)`, needing zero calculus imports. -/
private lemma pow_convex_comb_le {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∀ n : ℕ, (a * u + b * v) ^ n ≤ a * u ^ n + b * v ^ n
  | 0 => by simp [hab]
  | n + 1 => by
    have hih := pow_convex_comb_le hu hv ha hb hab n
    have hlin_nonneg : 0 ≤ a * u + b * v := by positivity
    have hstep1 : (a * u + b * v) ^ (n + 1) ≤ (a * u ^ n + b * v ^ n) * (a * u + b * v) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hih hlin_nonneg
    have hcheb : 0 ≤ (u ^ n - v ^ n) * (u - v) := by
      rcases le_total u v with huv | hvu
      · have hp : u ^ n ≤ v ^ n := pow_le_pow_left₀ hu huv n
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hp : v ^ n ≤ u ^ n := pow_le_pow_left₀ hv hvu n
        exact mul_nonneg (by linarith) (by linarith)
    have hdiff :
        a * u ^ (n + 1) + b * v ^ (n + 1) - (a * u ^ n + b * v ^ n) * (a * u + b * v) =
        a * b * ((u ^ n - v ^ n) * (u - v)) := by
      have ha1 : a = a * (a + b) := by rw [hab, mul_one]
      have hb1 : b = b * (a + b) := by rw [hab, mul_one]
      calc
        a * u ^ (n + 1) + b * v ^ (n + 1) - (a * u ^ n + b * v ^ n) * (a * u + b * v)
            = a * (a + b) * (u ^ n * u) + b * (a + b) * (v ^ n * v) -
                (a * u ^ n + b * v ^ n) * (a * u + b * v) := by
              rw [← ha1, ← hb1, pow_succ, pow_succ]
        _ = a * b * ((u ^ n - v ^ n) * (u - v)) := by ring
    have hstep2 : (a * u ^ n + b * v ^ n) * (a * u + b * v) ≤ a * u ^ (n + 1) + b * v ^ (n + 1) := by
      have : 0 ≤ a * b * ((u ^ n - v ^ n) * (u - v)) := mul_nonneg (mul_nonneg ha hb) hcheb
      linarith
    linarith

/-- Lower monotone envelope `cMono c k = inf_{m ≥ k} c(m)`. -/
noncomputable def cMono (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  sInf (c '' Set.Ici k)

/-- **Lemma 4 (Monotonization Lemma)**:
For any `j ≥ 1`, `ρ > 0`, and `c : ℕ → ℝ` with `c 0 = 0` satisfying `(5)`,
its lower monotone envelope `cMono c` is nondecreasing, satisfies `cMono c 0 = 0`,
`k^j ≤ cMono c k` for `k ≥ 1`, and still satisfies `(5)` with the exact same `ρ`. -/
theorem lemma4_monotonize {j : ℕ} (hj : 1 ≤ j) {ρ : ℝ} (_hρ : 0 < ρ)
    (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hc : ∀ k y : ℕ, (k : ℝ) ^ (j + 1) + (y : ℝ) * c (k + 1) - (k : ℝ) * c k ≤ ρ * (y : ℝ) ^ (j + 1)) :
    cMono c 0 = 0 ∧
    Monotone (cMono c) ∧
    (∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ j ≤ cMono c k) ∧
    (∀ k y : ℕ, (k : ℝ) ^ (j + 1) + (y : ℝ) * cMono c (k + 1) - (k : ℝ) * cMono c k ≤
      ρ * (y : ℝ) ^ (j + 1)) := by
  -- First deduce c(k) ≥ k^j for all k ≥ 1 from y = 0
  have hc_ge : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ j ≤ c k := by
    intro k hk
    have h0 := hc k 0
    have h0pow : (0 : ℝ) ^ (j + 1) = 0 := zero_pow (Nat.succ_ne_zero j)
    simp only [Nat.cast_zero, zero_mul, add_zero, h0pow, mul_zero] at h0
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [pow_succ'] at h0
    have hmul : (k : ℝ) * (k : ℝ) ^ j ≤ (k : ℝ) * c k := by linarith
    exact le_of_mul_le_mul_left hmul hk_pos
  -- Attainment of the minimum on Set.Ici k
  have hattain : ∀ k : ℕ, ∃ m₀ : ℕ, k ≤ m₀ ∧ cMono c k = c m₀ ∧ ∀ m : ℕ, k ≤ m → cMono c k ≤ c m := by
    intro k
    let N : ℕ := max k (Nat.ceil (c k)) + 1
    have hkN : k ≤ N := by omega
    have hI_ne : (Finset.Icc k N).Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨le_refl k, hkN⟩⟩
    obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := Finset.exists_min_image (Finset.Icc k N) c hI_ne
    have hm₀_ge : k ≤ m₀ := (Finset.mem_Icc.mp hm₀_mem).1
    have hall : ∀ m : ℕ, k ≤ m → c m₀ ≤ c m := by
      intro m hkm
      by_cases hmN : m ≤ N
      · exact hm₀_min m (Finset.mem_Icc.mpr ⟨hkm, hmN⟩)
      · push Not at hmN
        have hm1 : 1 ≤ m := by omega
        have hck_le_N : c k ≤ (N : ℝ) := by
          have h1 : c k ≤ (Nat.ceil (c k) : ℝ) := Nat.le_ceil _
          have h2 : Nat.ceil (c k) ≤ N := by omega
          have h3 : (Nat.ceil (c k) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
          linarith
        have hN_lt_m : (N : ℝ) < (m : ℝ) := by exact_mod_cast hmN
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hm_le_pow : (m : ℝ) ≤ (m : ℝ) ^ j := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ j := pow_le_pow_right₀ hm_ge1 hj
        have hle_ck : c m₀ ≤ c k := hm₀_min k (Finset.mem_Icc.mpr ⟨le_refl k, hkN⟩)
        have hcm := hc_ge m hm1
        linarith
    have hleast : IsLeast (c '' Set.Ici k) (c m₀) := by
      refine ⟨⟨m₀, hm₀_ge, rfl⟩, ?_⟩
      rintro _ ⟨m, hkm, rfl⟩
      exact hall m hkm
    have heq : cMono c k = c m₀ := hleast.csInf_eq
    exact ⟨m₀, hm₀_ge, heq, fun m hkm => by rw [heq]; exact hall m hkm⟩
  -- Property 1: cMono c 0 = 0
  have hzero : cMono c 0 = 0 := by
    obtain ⟨m₀, _, hm₀_eq, hm₀_le⟩ := hattain 0
    have hle0 : cMono c 0 ≤ 0 := by
      calc cMono c 0 ≤ c 0 := hm₀_le 0 (le_refl 0)
        _ = 0 := hc0
    have hge0 : 0 ≤ cMono c 0 := by
      rw [hm₀_eq]
      by_cases hm : m₀ = 0
      · rw [hm, hc0]
      · have hm1 : 1 ≤ m₀ := Nat.pos_of_ne_zero hm
        have h1 : (0 : ℝ) ≤ (m₀ : ℝ) ^ j := pow_nonneg (Nat.cast_nonneg m₀) j
        linarith [hc_ge m₀ hm1]
    linarith
  -- Property 2: Monotonicity
  have hmono : Monotone (cMono c) := by
    intro k₁ k₂ hk
    obtain ⟨m₂, hm₂_ge, hm₂_eq, _⟩ := hattain k₂
    obtain ⟨_, _, _, hk₁_le⟩ := hattain k₁
    rw [hm₂_eq]
    exact hk₁_le m₂ (le_trans hk hm₂_ge)
  -- Property 3: Lower bound k^j ≤ cMono c k for k ≥ 1
  have hge : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ j ≤ cMono c k := by
    intro k hk
    obtain ⟨m₀, hm₀_ge, hm₀_eq, _⟩ := hattain k
    rw [hm₀_eq]
    have hm1 : 1 ≤ m₀ := le_trans hk hm₀_ge
    calc (k : ℝ) ^ j ≤ (m₀ : ℝ) ^ j :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hm₀_ge) j
      _ ≤ c m₀ := hc_ge m₀ hm1
  -- Property 4: Smoothness inequality
  have hsmooth : ∀ k y : ℕ,
      (k : ℝ) ^ (j + 1) + (y : ℝ) * cMono c (k + 1) - (k : ℝ) * cMono c k ≤
        ρ * (y : ℝ) ^ (j + 1) := by
    intro k y
    obtain ⟨m_star, hm_ge, hm_eq, hk_le⟩ := hattain k
    have hle_ck : cMono c k ≤ c k := hk_le k (le_refl k)
    rcases eq_or_lt_of_le hle_ck with hcase1 | hcase2
    · -- Case 1: cMono c k = c k
      obtain ⟨_, _, _, hk1_le⟩ := hattain (k + 1)
      have hck1 : cMono c (k + 1) ≤ c (k + 1) := hk1_le (k + 1) (le_refl (k + 1))
      have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
      have h1 := mul_le_mul_of_nonneg_left hck1 hy0
      have h2 := hc k y
      rw [hcase1]
      linarith
    · -- Case 2: cMono c k < c k
      have hk1 : 1 ≤ k := by
        by_contra h
        have hk0 : k = 0 := by omega
        subst hk0
        linarith [hzero, hc0]
      have hm_gt : k + 1 ≤ m_star := by
        by_contra h
        have hmeq : m_star = k := by omega
        rw [hmeq] at hm_eq
        linarith
      -- cMono c (k + 1) = cMono c k
      have hflat : cMono c (k + 1) = cMono c k := by
        obtain ⟨_, _, _, hk1_le⟩ := hattain (k + 1)
        have hle1 : cMono c (k + 1) ≤ cMono c k := by
          rw [hm_eq]; exact hk1_le m_star hm_gt
        have hge1 : cMono c k ≤ cMono c (k + 1) := hmono (Nat.le_succ k)
        linarith
      -- cMono c k ≤ c (m_star + 1)
      have hm_succ : cMono c k ≤ c (m_star + 1) := hk_le (m_star + 1) (Nat.le_succ_of_le hm_ge)
      -- Construct r_star = max { r < k | c r ≤ cMono c k }
      let S : Finset ℕ := (Finset.range k).filter (fun r => c r ≤ cMono c k)
      have h0_mem : 0 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, ?_⟩
        rw [hc0]
        have : (0 : ℝ) ≤ (k : ℝ) ^ j := pow_nonneg (Nat.cast_nonneg k) j
        linarith [hge k hk1]
      have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
      let r_star : ℕ := S.max' hS_ne
      have hr_mem : r_star ∈ S := Finset.max'_mem S hS_ne
      have hr_lt : r_star < k := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
      have hr_le : c r_star ≤ cMono c k := (Finset.mem_filter.mp hr_mem).2
      have hr_succ_gt : cMono c k < c (r_star + 1) := by
        by_cases hnext : r_star + 1 = k
        · rw [hnext]; exact hcase2
        · have hnext_lt : r_star + 1 < k := by omega
          by_contra hle_next
          push Not at hle_next
          have hmem_next : r_star + 1 ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnext_lt, hle_next⟩
          have hle_max : r_star + 1 ≤ r_star := Finset.le_max' S (r_star + 1) hmem_next
          omega
      -- Convexity on r_star < k < m_star
      have hden_pos : (0 : ℝ) < (m_star : ℝ) - (r_star : ℝ) := by
        have : r_star < m_star := by omega
        have : (r_star : ℝ) < (m_star : ℝ) := by exact_mod_cast this
        linarith
      let α : ℝ := ((m_star : ℝ) - (k : ℝ)) / ((m_star : ℝ) - (r_star : ℝ))
      let β : ℝ := ((k : ℝ) - (r_star : ℝ)) / ((m_star : ℝ) - (r_star : ℝ))
      have hα : 0 ≤ α := div_nonneg (by
        have : (k : ℝ) ≤ (m_star : ℝ) := by exact_mod_cast (le_of_lt (Nat.lt_of_succ_le hm_gt))
        linarith) (le_of_lt hden_pos)
      have hβ : 0 ≤ β := div_nonneg (by
        have : (r_star : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_lt hr_lt)
        linarith) (le_of_lt hden_pos)
      have hαβ : α + β = 1 := by
        dsimp [α, β]
        field_simp [ne_of_gt hden_pos]
        ring
      have hcomb : α * (r_star : ℝ) + β * (m_star : ℝ) = (k : ℝ) := by
        dsimp [α, β]
        field_simp [ne_of_gt hden_pos]
        ring
      have hpow_conv :
          (k : ℝ) ^ (j + 1) ≤ α * (r_star : ℝ) ^ (j + 1) + β * (m_star : ℝ) ^ (j + 1) := by
        rw [← hcomb]
        exact pow_convex_comb_le (Nat.cast_nonneg r_star) (Nat.cast_nonneg m_star) hα hβ hαβ (j + 1)
      -- Endpoint bounds for h(x) = x^(j+1) + (y - x) * cMono c k
      have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
      have hr0 : (0 : ℝ) ≤ (r_star : ℝ) := Nat.cast_nonneg r_star
      have h_end_r :
          (r_star : ℝ) ^ (j + 1) + ((y : ℝ) - (r_star : ℝ)) * cMono c k ≤ ρ * (y : ℝ) ^ (j + 1) := by
        have h1 : (y : ℝ) * cMono c k ≤ (y : ℝ) * c (r_star + 1) :=
          mul_le_mul_of_nonneg_left (le_of_lt hr_succ_gt) hy0
        have h2 : (r_star : ℝ) * c r_star ≤ (r_star : ℝ) * cMono c k :=
          mul_le_mul_of_nonneg_left hr_le hr0
        have h3 := hc r_star y
        linarith
      have h_end_m :
          (m_star : ℝ) ^ (j + 1) + ((y : ℝ) - (m_star : ℝ)) * cMono c k ≤ ρ * (y : ℝ) ^ (j + 1) := by
        have h1 : (y : ℝ) * cMono c k ≤ (y : ℝ) * c (m_star + 1) :=
          mul_le_mul_of_nonneg_left hm_succ hy0
        have h3 := hc m_star y
        rw [hm_eq] at h1 ⊢
        linarith
      have hlin_comb :
          ((y : ℝ) - (k : ℝ)) * cMono c k =
          α * (((y : ℝ) - (r_star : ℝ)) * cMono c k) + β * (((y : ℝ) - (m_star : ℝ)) * cMono c k) := by
        calc
          ((y : ℝ) - (k : ℝ)) * cMono c k
              = ((α + β) * (y : ℝ) - (α * (r_star : ℝ) + β * (m_star : ℝ))) * cMono c k := by
                rw [hαβ, one_mul, hcomb]
          _ = α * (((y : ℝ) - (r_star : ℝ)) * cMono c k) +
              β * (((y : ℝ) - (m_star : ℝ)) * cMono c k) := by ring
      have hbound_α := mul_le_mul_of_nonneg_left h_end_r hα
      have hbound_β := mul_le_mul_of_nonneg_left h_end_m hβ
      have hrhs_comb : α * (ρ * (y : ℝ) ^ (j + 1)) + β * (ρ * (y : ℝ) ^ (j + 1)) =
          ρ * (y : ℝ) ^ (j + 1) := by
        calc
          α * (ρ * (y : ℝ) ^ (j + 1)) + β * (ρ * (y : ℝ) ^ (j + 1))
              = (α + β) * (ρ * (y : ℝ) ^ (j + 1)) := by ring
          _ = ρ * (y : ℝ) ^ (j + 1) := by rw [hαβ, one_mul]
      rw [hflat]
      linarith
  exact ⟨hzero, hmono, hge, hsmooth⟩

/-! ## Section 6: Explicit optimal local rule `T_star` and Main Theorem -/

/-- Monotone dual sequence `c̃_j` for every monomial degree `j : ℕ` (including `j = 0`). -/
noncomputable def cTilde : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 0 else 1
  | j + 1 => cMono (cGreedy (j + 1))

lemma cTilde_zero (j : ℕ) : cTilde j 0 = 0 := by
  cases j with
  | zero => simp [cTilde]
  | succ j =>
    have hj : 1 ≤ j + 1 := Nat.succ_pos j
    have hρ : 0 < L_star (j + 1) := by linarith [(lemma1_L_star_bounds hj).1]
    exact (lemma4_monotonize hj hρ (cGreedy (j + 1)) (cGreedy_zero (j + 1))
      (lemma3_cGreedy_smooth hj)).1

lemma cTilde_mono (j : ℕ) : Monotone (cTilde j) := by
  cases j with
  | zero =>
    intro a b hab
    dsimp [cTilde]
    split_ifs <;> try linarith
    omega
  | succ j =>
    have hj : 1 ≤ j + 1 := Nat.succ_pos j
    have hρ : 0 < L_star (j + 1) := by linarith [(lemma1_L_star_bounds hj).1]
    exact (lemma4_monotonize hj hρ (cGreedy (j + 1)) (cGreedy_zero (j + 1))
      (lemma3_cGreedy_smooth hj)).2.1

lemma cTilde_ge_pow (j : ℕ) {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) ^ j ≤ cTilde j k := by
  cases j with
  | zero =>
    have hkne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
    simp [cTilde, hkne]
  | succ j =>
    have hj : 1 ≤ j + 1 := Nat.succ_pos j
    have hρ : 0 < L_star (j + 1) := by linarith [(lemma1_L_star_bounds hj).1]
    exact (lemma4_monotonize hj hρ (cGreedy (j + 1)) (cGreedy_zero (j + 1))
      (lemma3_cGreedy_smooth hj)).2.2.1 k hk

lemma cTilde_smooth {d j : ℕ} (hjd : j ≤ d) (k y : ℕ) :
    (k : ℝ) * (k : ℝ) ^ j + (y : ℝ) * cTilde j (k + 1) - (k : ℝ) * cTilde j k ≤
      L_le d * ((y : ℝ) * (y : ℝ) ^ j) := by
  cases j with
  | zero =>
    have hL1 : 1 ≤ L_le d := one_le_L_le d
    have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    by_cases hk : k = 0
    · subst hk
      simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, zero_add, sub_zero, cTilde,
        Nat.succ_ne_zero, ↓reduceIte]
      nlinarith
    · simp only [pow_zero, mul_one, cTilde, Nat.succ_ne_zero, ↓reduceIte, hk]
      nlinarith
  | succ j =>
    have hj : 1 ≤ j + 1 := Nat.succ_pos j
    have hρ : 0 < L_star (j + 1) := by linarith [(lemma1_L_star_bounds hj).1]
    have h4 := (lemma4_monotonize hj hρ (cGreedy (j + 1)) (cGreedy_zero (j + 1))
      (lemma3_cGreedy_smooth hj)).2.2.2 k y
    have hL : L_star (j + 1) ≤ L_le d := L_star_le_L_le hj hjd
    have hy_pow : (0 : ℝ) ≤ (y : ℝ) ^ (j + 1 + 1) := pow_nonneg (Nat.cast_nonneg y) _
    have hmul : L_star (j + 1) * (y : ℝ) ^ (j + 1 + 1) ≤ L_le d * (y : ℝ) ^ (j + 1 + 1) :=
      mul_le_mul_of_nonneg_right hL hy_pow
    change (k : ℝ) * (k : ℝ) ^ (j + 1) + (y : ℝ) * cMono (cGreedy (j + 1)) (k + 1) -
      (k : ℝ) * cMono (cGreedy (j + 1)) k ≤ L_le d * ((y : ℝ) * (y : ℝ) ^ (j + 1))
    rw [← pow_succ', ← pow_succ']
    linarith

/-- Optimal monotone effective cost `c^*(ℓ)(k) = ∑_{j=0}^d a_j c̃_j(k)`. -/
noncomputable def cStar (d : ℕ) (ℓ : LatencyPoly d) (k : ℕ) : ℝ :=
  ∑ j : Fin (d + 1), ℓ.coeff j * cTilde j.1 k

/-- Explicit optimal local toll rule `T^*(ℓ)(k) = c^*(ℓ)(k) - ℓ(k)`. -/
noncomputable def T_star (d : ℕ) : LocalRule d :=
  fun ℓ k => cStar d ℓ (k : ℕ) - ℓ.eval ((k : ℕ) : ℝ)

lemma effCost_T_star (d : ℕ) (ℓ : LatencyPoly d) (k : ℕ) :
    effCost (T_star d) ℓ k = cStar d ℓ k := by
  unfold effCost T_star
  split_ifs with hk
  · dsimp; ring
  · have hk0 : k = 0 := by omega
    subst hk0
    unfold cStar
    exact (Finset.sum_eq_zero fun j _ => by rw [cTilde_zero, mul_zero]).symm

lemma T_star_nonneg (d : ℕ) (ℓ : LatencyPoly d) (k : ℕ+) :
    0 ≤ T_star d ℓ k := by
  unfold T_star cStar LatencyPoly.eval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ => ?_
  have hge := cTilde_ge_pow j.1 k.pos
  have ha := ℓ.coeff_nonneg j
  have : ℓ.coeff j * cTilde j.1 (k : ℕ) - ℓ.coeff j * ((k : ℕ) : ℝ) ^ (j : ℕ) =
      ℓ.coeff j * (cTilde j.1 (k : ℕ) - ((k : ℕ) : ℝ) ^ (j : ℕ)) := by ring
  rw [this]
  exact mul_nonneg ha (by linarith)

lemma T_star_effective_monotone (d : ℕ) (ℓ : LatencyPoly d) :
    Monotone (cStar d ℓ) := by
  intro a b hab
  unfold cStar
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (cTilde_mono j.1 hab) (ℓ.coeff_nonneg j)

lemma T_star_add (d : ℕ) (ℓ₁ ℓ₂ : LatencyPoly d) (k : ℕ+) :
    T_star d (LatencyPoly.add ℓ₁ ℓ₂) k = T_star d ℓ₁ k + T_star d ℓ₂ k := by
  unfold T_star cStar LatencyPoly.eval LatencyPoly.add
  simp only [add_mul, Finset.sum_add_distrib]
  ring

lemma T_star_smul (d : ℕ) (a : ℝ) (ha : 0 ≤ a) (ℓ : LatencyPoly d) (k : ℕ+) :
    T_star d (LatencyPoly.smul a ha ℓ) k = a * T_star d ℓ k := by
  unfold T_star cStar LatencyPoly.eval LatencyPoly.smul
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

/-- Resource-level smoothness inequality (8) for `cStar d ℓ`. -/
lemma cStar_smooth (d : ℕ) (ℓ : LatencyPoly d) (k y : ℕ) :
    (k : ℝ) * ℓ.eval (k : ℝ) + (y : ℝ) * cStar d ℓ (k + 1) - (k : ℝ) * cStar d ℓ k ≤
      L_le d * ((y : ℝ) * ℓ.eval (y : ℝ)) := by
  rw [LatencyPoly.mul_eval_eq_sum ℓ k, LatencyPoly.mul_eval_eq_sum ℓ y]
  unfold cStar
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsm := cTilde_smooth (Nat.le_of_lt_succ j.2) k y
  have hmul := mul_le_mul_of_nonneg_left hsm (ℓ.coeff_nonneg j)
  have hL :
      ℓ.coeff j * ((k : ℝ) * (k : ℝ) ^ (j : ℕ)) + (y : ℝ) * (ℓ.coeff j * cTilde j.1 (k + 1)) -
        (k : ℝ) * (ℓ.coeff j * cTilde j.1 k) =
      ℓ.coeff j * ((k : ℝ) * (k : ℝ) ^ j.1 + (y : ℝ) * cTilde j.1 (k + 1) - (k : ℝ) * cTilde j.1 k) := by
    ring
  have hR :
      L_le d * (ℓ.coeff j * ((y : ℝ) * (y : ℝ) ^ (j : ℕ))) =
      ℓ.coeff j * (L_le d * ((y : ℝ) * (y : ℝ) ^ j.1)) := by
    ring
  linarith

/-- Upper bound for `T_star d`: every PNE under `T_star d` has ratio at most `L_le d`. -/
lemma T_star_pne_ratio_le {d : ℕ} (G : CongestionGame d) (s : Profile G.toGameData)
    (hs : IsPNE G.toGameData (T_star d) s) :
    poaRatio G s ≤ ENNReal.ofReal (L_le d) := by
  obtain ⟨sOpt, hsOpt⟩ := exists_optProfile G.toGameData
  -- Per-player PNE inequality combined with monotonicity of cStar
  have hplayer : ∀ i : Fin G.numPlayers,
      ∑ e ∈ (s i).1, cStar d (G.latency e) (load G.toGameData s e) ≤
      ∑ e ∈ (sOpt i).1, cStar d (G.latency e) (load G.toGameData s e + 1) := by
    intro i
    have hi := hs i (sOpt i)
    unfold playerCost at hi
    rw [Function.update_self] at hi
    have hL : ∑ e ∈ (s i).1, effCost (T_star d) (G.latency e) (load G.toGameData s e) =
        ∑ e ∈ (s i).1, cStar d (G.latency e) (load G.toGameData s e) :=
      Finset.sum_congr rfl fun e _ => effCost_T_star d (G.latency e) _
    have hR : ∑ e ∈ (sOpt i).1, effCost (T_star d) (G.latency e)
          (load G.toGameData (Function.update s i (sOpt i)) e) ≤
        ∑ e ∈ (sOpt i).1, cStar d (G.latency e) (load G.toGameData s e + 1) := by
      refine Finset.sum_le_sum fun e _ => ?_
      rw [effCost_T_star]
      exact T_star_effective_monotone d (G.latency e) (load_update_le_succ G.toGameData s i (sOpt i) e)
    linarith
  -- Sum over players and swap order of summation
  have hsum_players :
      ∑ e : Fin G.numResources,
        (load G.toGameData s e : ℝ) * cStar d (G.latency e) (load G.toGameData s e) ≤
      ∑ e : Fin G.numResources,
        (load G.toGameData sOpt e : ℝ) * cStar d (G.latency e) (load G.toGameData s e + 1) := by
    rw [← sum_players_eq_sum_load G.toGameData s
          (fun e => cStar d (G.latency e) (load G.toGameData s e)),
        ← sum_players_eq_sum_load G.toGameData sOpt
          (fun e => cStar d (G.latency e) (load G.toGameData s e + 1))]
    exact Finset.sum_le_sum fun i _ => hplayer i
  -- Sum resource-level smoothness (8)
  have hcost_le : socialCost G.toGameData s ≤ L_le d * socialCost G.toGameData sOpt := by
    have hres :
        ∑ e : Fin G.numResources,
          ((load G.toGameData s e : ℝ) * (G.latency e).eval (load G.toGameData s e : ℝ) +
            (load G.toGameData sOpt e : ℝ) * cStar d (G.latency e) (load G.toGameData s e + 1) -
            (load G.toGameData s e : ℝ) * cStar d (G.latency e) (load G.toGameData s e)) ≤
        L_le d * socialCost G.toGameData sOpt := by
      unfold socialCost
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      exact cStar_smooth d (G.latency e) (load G.toGameData s e) (load G.toGameData sOpt e)
    have hsplit :
        ∑ e : Fin G.numResources,
          ((load G.toGameData s e : ℝ) * (G.latency e).eval (load G.toGameData s e : ℝ) +
            (load G.toGameData sOpt e : ℝ) * cStar d (G.latency e) (load G.toGameData s e + 1) -
            (load G.toGameData s e : ℝ) * cStar d (G.latency e) (load G.toGameData s e)) =
        socialCost G.toGameData s +
          (∑ e : Fin G.numResources,
            (load G.toGameData sOpt e : ℝ) * cStar d (G.latency e) (load G.toGameData s e + 1)) -
          (∑ e : Fin G.numResources,
            (load G.toGameData s e : ℝ) * cStar d (G.latency e) (load G.toGameData s e)) := by
      unfold socialCost
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  rw [hsOpt] at hcost_le
  have hdiv : socialCost G.toGameData s / optCost G.toGameData ≤ L_le d :=
    (div_le_iff₀ G.optCost_pos).mpr hcost_le
  exact ENNReal.ofReal_le_ofReal hdiv

lemma rulePoA_T_star_le (d : ℕ) : rulePoA d (T_star d) ≤ ENNReal.ofReal (L_le d) := by
  refine iSup_le fun G => iSup_le fun s => iSup_le fun hs => ?_
  exact T_star_pne_ratio_le G s hs

lemma P_le_L_le (d : ℕ) : P d ≤ ENNReal.ofReal (L_le d) :=
  (iInf_le (rulePoA d) (T_star d)).trans (rulePoA_T_star_le d)

/-- Upper bound `Q d ≤ ENNReal.ofReal (L_le d)`. -/
lemma Q_le_L_le (d : ℕ) : Q d ≤ ENNReal.ofReal (L_le d) := by
  refine iSup_le fun G => iSup_le fun hRI => iSup_le fun s => iSup_le fun hs => ?_
  rcases hRI with ⟨hsingle, ℓ, hℓ⟩
  by_cases hconst : ∀ j : Fin (d + 1), 1 ≤ j.1 → ℓ.coeff j = 0
  · -- Constant latency: every profile has identical social cost `numPlayers * ℓ.coeff 0`
    have heval_const : ∀ x : ℝ, ℓ.eval x = ℓ.coeff 0 := by
      intro x
      unfold LatencyPoly.eval
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp
      · intro j _ hj
        have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        rw [hconst j hj1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcost_const : ∀ s' : Profile G.toGameData,
        socialCost G.toGameData s' = (G.numPlayers : ℝ) * ℓ.coeff 0 := by
      intro s'
      have hcard_one : ∀ i : Fin G.numPlayers, ((s' i).1.card : ℝ) = 1 := by
        intro i
        obtain ⟨E_i, _, hEi⟩ := hsingle i
        have hmem : (s' i).1 ∈ E_i.image (fun e => ({e} : Finset (Fin G.numResources))) := by
          rw [← hEi]; exact (s' i).2
        rcases Finset.mem_image.mp hmem with ⟨e, _, he⟩
        rw [← he, Finset.card_singleton, Nat.cast_one]
      have hsum_load : (∑ e : Fin G.numResources, (load G.toGameData s' e : ℝ)) =
          (G.numPlayers : ℝ) := by
        have h1 := sum_players_eq_sum_load G.toGameData s' (fun _ => (1 : ℝ))
        simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
        rw [← h1]
        have : ∑ i : Fin G.numPlayers, ((s' i).1.card : ℝ) =
            ∑ _i : Fin G.numPlayers, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ => hcard_one i
        rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      unfold socialCost
      calc
        ∑ e : Fin G.numResources,
            (load G.toGameData s' e : ℝ) * (G.latency e).eval (load G.toGameData s' e : ℝ)
            = ∑ e : Fin G.numResources, (load G.toGameData s' e : ℝ) * ℓ.coeff 0 := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [hℓ e, heval_const]
        _ = (∑ e : Fin G.numResources, (load G.toGameData s' e : ℝ)) * ℓ.coeff 0 := by
              rw [Finset.sum_mul]
        _ = (G.numPlayers : ℝ) * ℓ.coeff 0 := by rw [hsum_load]
    obtain ⟨sOpt, hsOpt⟩ := exists_optProfile G.toGameData
    have heq_cost : socialCost G.toGameData s = optCost G.toGameData := by
      rw [← hsOpt, hcost_const s, hcost_const sOpt]
    unfold poaRatio
    rw [heq_cost, div_self (ne_of_gt G.optCost_pos)]
    exact ENNReal.ofReal_le_ofReal (one_le_L_le d)
  · -- Non-constant latency: ℓ is strictly increasing on ℕ, so untolled PNE ⇒ T_star PNE
    push Not at hconst
    obtain ⟨j₀, hj₀_ge, hj₀_ne⟩ := hconst
    have hj₀_pos : 0 < ℓ.coeff j₀ := lt_of_le_of_ne (ℓ.coeff_nonneg j₀) (Ne.symm hj₀_ne)
    have hstrict : StrictMono (fun k : ℕ => ℓ.eval (k : ℝ)) := by
      intro a b hab
      unfold LatencyPoly.eval
      apply Finset.sum_lt_sum
      · intro j _
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast le_of_lt hab) j.1)
          (ℓ.coeff_nonneg j)
      · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
        exact mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ (by exact_mod_cast hab) (Nat.cast_nonneg a) (Nat.pos_iff_ne_zero.mp hj₀_ge))
          hj₀_pos
    have hPNE_star : IsPNE G.toGameData (T_star d) s := by
      intro i S'
      obtain ⟨E_i, _, hEi⟩ := hsingle i
      have hsi_mem : (s i).1 ∈ E_i.image (fun e => ({e} : Finset (Fin G.numResources))) := by
        rw [← hEi]; exact (s i).2
      have hS'_mem : S'.1 ∈ E_i.image (fun e => ({e} : Finset (Fin G.numResources))) := by
        rw [← hEi]; exact S'.2
      rcases Finset.mem_image.mp hsi_mem with ⟨e, _, he⟩
      rcases Finset.mem_image.mp hS'_mem with ⟨e', _, he'⟩
      have hhi := hs i S'
      unfold playerCost at hhi ⊢
      rw [Function.update_self] at hhi ⊢
      rw [← he, ← he', Finset.sum_singleton, Finset.sum_singleton] at hhi ⊢
      rw [hℓ e, hℓ e'] at hhi ⊢
      have hpos1 : 0 < load G.toGameData s e :=
        load_pos_of_mem G.toGameData s i (by rw [← he]; exact Finset.mem_singleton_self e)
      have hpos2 : 0 < load G.toGameData (Function.update s i S') e' :=
        load_pos_of_mem G.toGameData (Function.update s i S') i
          (by rw [Function.update_self, ← he']; exact Finset.mem_singleton_self e')
      unfold effCost untolledRule at hhi
      simp only [hpos1, hpos2, ↓reduceDIte, add_zero] at hhi
      have hload_le : load G.toGameData s e ≤ load G.toGameData (Function.update s i S') e' :=
        hstrict.le_iff_le.mp hhi
      rw [effCost_T_star, effCost_T_star]
      exact T_star_effective_monotone d ℓ hload_le
    exact T_star_pne_ratio_le G s hPNE_star

/-- **Exact characterization and attainment (for all `d ≥ 1`)**:
`P d = Q d = ENNReal.ofReal (L_le d)` and `P d` is attained by the explicit local rule `T_star d`. -/
theorem fe274_exact (d : ℕ) (hd : 1 ≤ d) :
    P d = ENNReal.ofReal (L_le d) ∧
    Q d = ENNReal.ofReal (L_le d) ∧
    rulePoA d (T_star d) = P d := by
  have ⟨hP_lb, hQ_lb⟩ := lemma2_L_le_lower_bounds hd
  have hP_ub : P d ≤ ENNReal.ofReal (L_le d) := P_le_L_le d
  have hQ_ub : Q d ≤ ENNReal.ofReal (L_le d) := Q_le_L_le d
  have hP_eq : P d = ENNReal.ofReal (L_le d) := le_antisymm hP_ub hP_lb
  have hQ_eq : Q d = ENNReal.ofReal (L_le d) := le_antisymm hQ_ub hQ_lb
  have hatt : rulePoA d (T_star d) = P d := by
    apply le_antisymm
    · rw [hP_eq]; exact rulePoA_T_star_le d
    · exact iInf_le (rulePoA d) (T_star d)
  exact ⟨hP_eq, hQ_eq, hatt⟩

/-- **Headline Theorem (FE-274)**: For every integer `d ≥ 2`, `P d = Q d`. -/
theorem fe274_main : ∀ d : ℕ, 2 ≤ d → P d = Q d := by
  intro d hd
  have ⟨hP, hQ, _⟩ := fe274_exact d (by omega)
  rw [hP, hQ]

end
end FE274

#print axioms FE274.fe274_main
#print axioms FE274.fe274_exact
#print axioms FE274.LatencyPoly.eval_pnat_injective
