import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace FE194

/-!
FE-194: Unconditional Exponential Oracle Lower Bound for Simulating Bayesian Agreement

Standalone Lean 4.36.0 formalization of the disproof of FE-194 (`specs/194.md`):
simulating Scott Aaronson's (§4) bounded-length alternating Bayesian agreement conversation
to within any fixed constant total variation error `η < 1/2` requires exponentially many
value-evaluation oracle queries `Q ≥ ((1 - 2η) / 24) · 2^{r_max}` (ruling out any
`poly(1/ε, 1/δ)` or `poly(n, 1/ε, 1/δ)` black-box simulator), even under the known uniform
common prior `Unif({0,1}^n × {0,1}^n)`, `{0,1}`-valued functions `f`, and centralized
simulators given both `(X, Y)` simultaneously.
-/

/-! ## Section 0: Elementary Analytic and Combinatorial Helpers -/

lemma cosh_avg_le_exp_half_sq (θ : ℝ) (hθ : 0 ≤ θ) :
    (Real.exp θ + Real.exp (-θ)) / 2 ≤ Real.exp (θ ^ 2 / 2) := by
  have h1 : ∀ x : ℝ, 0 ≤ x → Real.exp x - Real.exp (-x) ≤ x * (Real.exp x + Real.exp (-x)) := by
    intro x hx
    let g : ℝ → ℝ := fun t => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
    have hderiv : ∀ t : ℝ, HasDerivAt g (t * (Real.exp t - Real.exp (-t))) t := by
      intro t
      have he1 : HasDerivAt (fun u : ℝ => Real.exp u) (Real.exp t) t := Real.hasDerivAt_exp t
      have he2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_id t).neg.exp
      have hadd : HasDerivAt (fun u : ℝ => Real.exp u + Real.exp (-u))
          (Real.exp t + Real.exp (-t) * (-1)) t := he1.add he2
      have hsub : HasDerivAt (fun u : ℝ => Real.exp u - Real.exp (-u))
          (Real.exp t - Real.exp (-t) * (-1)) t := he1.sub he2
      have hmul : HasDerivAt (fun u : ℝ => u * (Real.exp u + Real.exp (-u)))
          (1 * (Real.exp t + Real.exp (-t)) + t * (Real.exp t + Real.exp (-t) * (-1))) t :=
        (hasDerivAt_id t).mul hadd
      have htot := hmul.sub hsub
      convert htot using 1
      ring
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hderiv t).deriv]
        have ht0 : 0 ≤ t := le_of_lt ht
        have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
        exact mul_nonneg ht0 (sub_nonneg.mpr hexp)
    have hg0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [g, zero_mul, Real.exp_zero, neg_zero, sub_self] at hg0
    linarith
  let h : ℝ → ℝ := fun t => ((Real.exp t + Real.exp (-t)) / 2) * Real.exp (-(t ^ 2 / 2))
  have hderiv : ∀ t : ℝ,
      HasDerivAt h
        (((Real.exp t - Real.exp (-t)) - t * (Real.exp t + Real.exp (-t))) / 2 *
          Real.exp (-(t ^ 2 / 2))) t := by
    intro t
    have he1 : HasDerivAt (fun u : ℝ => Real.exp u) (Real.exp t) t := Real.hasDerivAt_exp t
    have he2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).neg.exp
    have havg : HasDerivAt (fun u : ℝ => (Real.exp u + Real.exp (-u)) / 2)
        ((Real.exp t + Real.exp (-t) * (-1)) / 2) t := (he1.add he2).div_const 2
    have hsq : HasDerivAt (fun u : ℝ => -(u ^ 2 / 2)) (-t) t := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 : ℕ) * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      convert hp.neg using 1
      ring
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2 / 2)))
        (Real.exp (-(t ^ 2 / 2)) * (-t)) t := hsq.exp
    have hmul : HasDerivAt h
        (((Real.exp t + Real.exp (-t) * (-1)) / 2) * Real.exp (-(t ^ 2 / 2)) +
          ((Real.exp t + Real.exp (-t)) / 2) * (Real.exp (-(t ^ 2 / 2)) * (-t))) t :=
      havg.mul hexp
    convert hmul using 1
    ring
  have hanti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt ht
      have hle := h1 t ht0
      have hnum : ((Real.exp t - Real.exp (-t)) - t * (Real.exp t + Real.exp (-t))) / 2 ≤ 0 := by
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hnum (Real.exp_pos _).le
  have hh : h θ ≤ h 0 := hanti (Set.mem_Ici.mpr le_rfl) hθ hθ
  simp only [h, Real.exp_zero, neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_one] at hh
  have hh' : ((Real.exp θ + Real.exp (-θ)) / 2) * Real.exp (-(θ ^ 2 / 2)) ≤ 1 := by
    linarith
  have hpos : 0 < Real.exp (θ ^ 2 / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hh' hpos.le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

lemma exp_ge_partial_sum (k : ℕ) :
    ∀ x : ℝ, 0 ≤ x → ∑ j ∈ Finset.range k, x ^ j / (j.factorial : ℝ) ≤ Real.exp x := by
  induction k with
  | zero =>
    intro x _
    simp [(Real.exp_pos x).le]
  | succ k ih =>
    intro x hx
    let f : ℝ → ℝ := fun t => Real.exp t - ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ)
    have hderiv : ∀ t : ℝ,
        HasDerivAt f (Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) t := by
      intro t
      have hsum : HasDerivAt (fun u => ∑ j ∈ Finset.range (k + 1), u ^ j / (j.factorial : ℝ))
          (∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) t := by
        have heq : (fun u : ℝ => ∑ j ∈ Finset.range (k + 1), u ^ j / (j.factorial : ℝ)) =
            (fun u : ℝ => (∑ j ∈ Finset.range k, u ^ (j + 1) / ((j + 1).factorial : ℝ)) + 1) := by
          ext u
          rw [Finset.sum_range_succ']
          simp
        rw [heq]
        have h1 : HasDerivAt (fun u : ℝ => ∑ j ∈ Finset.range k, u ^ (j + 1) / ((j + 1).factorial : ℝ))
            (∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) t := by
          apply HasDerivAt.fun_sum
          intro j _
          have hp := (hasDerivAt_pow (j + 1) t).div_const ((j + 1).factorial : ℝ)
          convert hp using 1
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          simp only [Nat.add_sub_cancel]
          field_simp [hne]
        simpa using h1.add_const (1 : ℝ)
      exact (Real.hasDerivAt_exp t).sub hsum
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hderiv t).deriv]
        exact sub_nonneg.mpr (ih t (le_of_lt ht))
    have hf0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    have hzero : f 0 = 0 := by
      simp only [f, Real.exp_zero, Finset.sum_range_succ']
      simp
    linarith

lemma pow_div_factorial_le_exp (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have h1 := exp_ge_partial_sum (k + 1) x hx
  have hterm : x ^ k / (k.factorial : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ) :=
    Finset.single_le_sum (f := fun j => x ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  linarith

lemma sum_eq_zero_of_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (ι : α → α) (g : α → ℝ)
    (hmem : ∀ a ∈ S, ι a ∈ S)
    (hinv : ∀ a ∈ S, ι (ι a) = a)
    (hneg : ∀ a ∈ S, g (ι a) = - g a) :
    ∑ a ∈ S, g a = 0 := by
  have hbij : ∑ a ∈ S, g (ι a) = ∑ a ∈ S, g a := by
    refine Finset.sum_bij (fun a _ => ι a) hmem ?_ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ heq
      have := congrArg ι heq
      rwa [hinv a₁ ha₁, hinv a₂ ha₂] at this
    · intro b hb
      exact ⟨ι b, hmem b hb, hinv b hb⟩
    · intro a _; rfl
  have hnegsum : ∑ a ∈ S, g (ι a) = - ∑ a ∈ S, g a := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hneg
  linarith

/-! ## Section 1: Exact FE-194 Model (`specs/194.md`) -/

/-- An `n`-bit private string. -/
abbrev BitString (n : ℕ) : Type := Fin n → Bool

/-- Joint state `(x, y) ∈ {0, 1}^n × {0, 1}^n`. -/
abbrev State (n : ℕ) : Type := BitString n × BitString n

/-- Uniform common prior on `{0, 1}^n × {0, 1}^n`. -/
noncomputable def unifPrior (n : ℕ) : State n → ℝ :=
  fun _ => 1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)

lemma card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

lemma card_state (n : ℕ) : Fintype.card (State n) = 2 ^ n * 2 ^ n := by
  simp [State]

lemma unifPrior_nonneg (n : ℕ) (s : State n) : 0 ≤ unifPrior n s := by
  unfold unifPrior; positivity

lemma unifPrior_pos (n : ℕ) (s : State n) : 0 < unifPrior n s := by
  unfold unifPrior; positivity

lemma unifPrior_sum (n : ℕ) : ∑ s : State n, unifPrior n s = 1 := by
  simp [unifPrior]
  have h : ((2 : ℝ) ^ n * (2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [h]

/-- Valid FE-194 protocol parameters matching `specs/194.md`:
    agreement target `(ε, δ)` with `ε ∈ (0, 1)`, `δ ∈ (0, 1]`,
    mesh `2^(-b)` with `b ≥ log₂(200/ε)` (equivalently `200/ε ≤ 2^b`),
    and integer `L ≥ 1` with `L · 2^(-b) ∈ [ε/50, ε/40]`. -/
structure SpecParams where
  ε : ℝ
  δ : ℝ
  hε_pos : 0 < ε
  hε_lt_one : ε < 1
  hδ_pos : 0 < δ
  hδ_le_one : δ ≤ 1
  b : ℕ
  hb : 200 / ε ≤ (2 : ℝ) ^ b
  L : ℕ
  hL_pos : 0 < L
  hL_lo : ε / 50 ≤ (L : ℝ) / (2 : ℝ) ^ b
  hL_hi : (L : ℝ) / (2 : ℝ) ^ b ≤ ε / 40

/-- Conversation length `T = ⌈2 / (δ ε²)⌉` from `specs/194.md`. -/
noncomputable def conversationLen (p : SpecParams) : ℕ :=
  Nat.ceil (2 / (p.δ * p.ε ^ 2))

lemma log2_mesh_iff (ε : ℝ) (hε : 0 < ε) (b : ℕ) :
    Real.log (200 / ε) / Real.log 2 ≤ (b : ℝ) ↔ 200 / ε ≤ (2 : ℝ) ^ b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < 200 / ε := by positivity
  rw [div_le_iff₀ hlog2]
  constructor
  · intro h
    have hexp := Real.exp_le_exp.mpr h
    rw [Real.exp_log hpos] at hexp
    have hpow : Real.exp ((b : ℝ) * Real.log 2) = (2 : ℝ) ^ b := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    linarith
  · intro h
    have hlog := Real.log_le_log hpos h
    rwa [Real.log_pow] at hlog

lemma exists_specParams (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ p : SpecParams, p.ε = ε ∧ p.δ = δ := by
  have hex : ∃ b : ℕ, 200 / ε ≤ (2 : ℝ) ^ b := by
    obtain ⟨b, hb⟩ := exists_nat_gt (200 / ε)
    refine ⟨b, le_trans hb.le ?_⟩
    have hnat : b ≤ 2 ^ b := le_of_lt (Nat.lt_two_pow_self)
    exact_mod_cast hnat
  obtain ⟨b, hb⟩ := hex
  let L : ℕ := Nat.ceil ((ε / 50) * (2 : ℝ) ^ b)
  have h2b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hL_ge : (ε / 50) * (2 : ℝ) ^ b ≤ (L : ℝ) := Nat.le_ceil _
  have hL_pos : 0 < L := by
    have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL_ge
    exact_mod_cast this
  have hL_lt : (L : ℝ) < (ε / 50) * (2 : ℝ) ^ b + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hgap : (1 : ℝ) ≤ (ε / 200) * (2 : ℝ) ^ b := by
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ε / 200)
    have hcancel : (ε / 200) * (200 / ε) = 1 := by field_simp [hε0.ne']
    linarith
  have hL_le : (L : ℝ) ≤ (ε / 40) * (2 : ℝ) ^ b := by linarith
  refine ⟨⟨ε, δ, hε0, hε1, hδ0, hδ1, b, hb, L, hL_pos, ?_, ?_⟩, rfl, rfl⟩
  · rwa [le_div_iff₀ h2b]
  · rwa [div_le_iff₀ h2b]

/-- Signed mesh offset `j ∈ {-L, ..., L}` indexed by `Fin (2 * L + 1)`. -/
def noiseOffset (L : ℕ) (k : Fin (2 * L + 1)) : ℤ :=
  (k.1 : ℤ) - (L : ℤ)

/-- Triangular noise PMF `Pr[J = j] = (L - |j|) / L²` for `|j| ≤ L`. -/
noncomputable def triProb (L : ℕ) (k : Fin (2 * L + 1)) : ℝ :=
  ((L : ℝ) - |(noiseOffset L k : ℝ)|) / ((L : ℝ) ^ 2)

lemma noiseOffset_abs_le (L : ℕ) (k : Fin (2 * L + 1)) :
    |noiseOffset L k| ≤ (L : ℤ) := by
  unfold noiseOffset
  rw [abs_le]
  omega

lemma triProb_nonneg (L : ℕ) (k : Fin (2 * L + 1)) : 0 ≤ triProb L k := by
  unfold triProb
  have habs : |(noiseOffset L k : ℝ)| ≤ (L : ℝ) := by
    exact_mod_cast noiseOffset_abs_le L k
  have hnum : 0 ≤ (L : ℝ) - |(noiseOffset L k : ℝ)| := by linarith
  positivity

lemma triProb_pos_iff (L : ℕ) (hL : 0 < L) (k : Fin (2 * L + 1)) :
    0 < triProb L k ↔ |noiseOffset L k| ≤ (L : ℤ) - 1 := by
  unfold triProb
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  rw [div_pos_iff_of_pos_right hL2, sub_pos]
  constructor
  · intro h
    have hint : |noiseOffset L k| < (L : ℤ) := by exact_mod_cast h
    omega
  · intro h
    have hint : |noiseOffset L k| < (L : ℤ) := by omega
    exact_mod_cast hint

lemma sum_tri_num (L : ℕ) :
    ∑ k : Fin (2 * L + 1), ((L : ℝ) - |(noiseOffset L k : ℝ)|) = (L : ℝ) ^ 2 := by
  induction L with
  | zero =>
    simp [noiseOffset]
  | succ L ih =>
    have hsplit : ∑ k : Fin (2 * (L + 1) + 1), (((L + 1 : ℕ) : ℝ) - |(noiseOffset (L + 1) k : ℝ)|) =
        ∑ k ∈ Finset.range (2 * L + 3),
          (((L + 1 : ℕ) : ℝ) - |(((k : ℤ) - ((L + 1 : ℕ) : ℤ)) : ℝ)|) := by
      have heq : 2 * (L + 1) + 1 = 2 * L + 3 := by omega
      have h1 : ∑ k : Fin (2 * (L + 1) + 1), (((L + 1 : ℕ) : ℝ) - |(noiseOffset (L + 1) k : ℝ)|) =
          ∑ k : Fin (2 * (L + 1) + 1), (((L + 1 : ℕ) : ℝ) - |(((k.1 : ℤ) - ((L + 1 : ℕ) : ℤ)) : ℝ)|) :=
        Finset.sum_congr rfl (fun k _ => by simp [noiseOffset])
      rw [h1, Fin.sum_univ_eq_sum_range (fun k : ℕ => (((L + 1 : ℕ) : ℝ) - |(((k : ℤ) - ((L + 1 : ℕ) : ℤ)) : ℝ)|)), heq]
    rw [hsplit]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h0 : (((L + 1 : ℕ) : ℝ) - |((((0 : ℕ) : ℤ) - ((L + 1 : ℕ) : ℤ)) : ℝ)|) = 0 := by
      push_cast
      rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      ring
    have hlast : (((L + 1 : ℕ) : ℝ) - |((((2 * L + 2 : ℕ) : ℤ) - ((L + 1 : ℕ) : ℤ)) : ℝ)|) = 0 := by
      push_cast
      have : (2 : ℝ) * (L : ℝ) + 2 - ((L : ℝ) + 1) = (L : ℝ) + 1 := by ring
      rw [this, abs_of_nonneg (by positivity)]
      ring
    rw [h0, hlast, add_zero, add_zero]
    have hmid : ∑ k ∈ Finset.range (2 * L + 1),
        (((L + 1 : ℕ) : ℝ) - |((((k + 1 : ℕ) : ℤ) - ((L + 1 : ℕ) : ℤ)) : ℝ)|) =
        ∑ k : Fin (2 * L + 1), (((L : ℝ) - |(noiseOffset L k : ℝ)|) + 1) := by
      have h2 : ∑ k : Fin (2 * L + 1), (((L : ℝ) - |(noiseOffset L k : ℝ)|) + 1) =
          ∑ k : Fin (2 * L + 1), (((L : ℝ) - |(((k.1 : ℤ) - (L : ℤ)) : ℝ)|) + 1) :=
        Finset.sum_congr rfl (fun k _ => by simp [noiseOffset])
      rw [h2, Fin.sum_univ_eq_sum_range (fun k : ℕ => (((L : ℝ) - |(((k : ℤ) - (L : ℤ)) : ℝ)|) + 1))]
      refine Finset.sum_congr rfl ?_
      intro k _
      push_cast
      ring_nf
    rw [hmid, Finset.sum_add_distrib, ih]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring

lemma triProb_sum_one (L : ℕ) (hL : 0 < L) :
    ∑ k : Fin (2 * L + 1), triProb L k = 1 := by
  unfold triProb
  rw [← Finset.sum_div, sum_tri_num L]
  have hL2 : ((L : ℝ) ^ 2) ≠ 0 := by positivity
  exact div_self hL2

/-- Any valid mesh-`2^(-b)` rounding rule `|round(μ) - μ| ≤ 2^(-b)` on `[0, 1]`,
    with optional `[0, 1]` clamping of the noisy report (`clamp = false` for unclamped
    §4 reports, `clamp = true` for `[0, 1]`-clamped reports). -/
structure RoundingRule (p : SpecParams) where
  roundIdx : ℝ → ℤ
  err_le : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
    |(roundIdx μ : ℝ) / (2 : ℝ) ^ p.b - μ| ≤ 1 / (2 : ℝ) ^ p.b
  clamp : Bool

/-- Noisy report emitted from posterior expectation `μ` and triangular noise index `k`. -/
noncomputable def reportMsg (p : SpecParams) (rr : RoundingRule p)
    (μ : ℝ) (k : Fin (2 * p.L + 1)) : ℝ :=
  let raw := ((rr.roundIdx μ : ℝ) + (noiseOffset p.L k : ℝ)) / (2 : ℝ) ^ p.b
  if rr.clamp then max 0 (min 1 raw) else raw

/-- Exact likelihood `Pr[M = m | μ]` of observing message `m` from posterior mean `μ`. -/
noncomputable def msgLikelihood (p : SpecParams) (rr : RoundingRule p) (μ m : ℝ) : ℝ :=
  open Classical in
  ∑ k ∈ Finset.univ.filter (fun k => reportMsg p rr μ k = m), triProb p.L k

lemma msgLikelihood_nonneg (p : SpecParams) (rr : RoundingRule p) (μ m : ℝ) :
    0 ≤ msgLikelihood p rr μ m := by
  unfold msgLikelihood
  exact Finset.sum_nonneg (fun k _ => triProb_nonneg p.L k)

lemma msgLikelihood_pos_of_eq (p : SpecParams) (rr : RoundingRule p) (μ : ℝ)
    (k : Fin (2 * p.L + 1)) (hk : 0 < triProb p.L k) :
    0 < msgLikelihood p rr μ (reportMsg p rr μ k) := by
  unfold msgLikelihood
  classical
  have hle : triProb p.L k ≤
      ∑ k' ∈ Finset.univ.filter (fun k' => reportMsg p rr μ k' = reportMsg p rr μ k),
        triProb p.L k' :=
    Finset.single_le_sum (fun k' _ => triProb_nonneg p.L k') (by simp)
  linarith

/-- Alice's posterior denominator `∑_y w(x, y)`. -/
noncomputable def aliceDenom {n : ℕ} (w : State n → ℝ) (x : BitString n) : ℝ :=
  ∑ y : BitString n, w (x, y)

/-- Alice's exact Bayesian posterior expectation `E[f(X, Y) | X = x, H]`. -/
noncomputable def alicePostMean {n : ℕ} (w : State n → ℝ) (f : State n → ℝ) (x : BitString n) : ℝ :=
  (∑ y : BitString n, w (x, y) * f (x, y)) / aliceDenom w x

/-- Bob's posterior denominator `∑_x w(x, y)`. -/
noncomputable def bobDenom {n : ℕ} (w : State n → ℝ) (y : BitString n) : ℝ :=
  ∑ x : BitString n, w (x, y)

/-- Bob's exact Bayesian posterior expectation `E[f(X, Y) | Y = y, H]`. -/
noncomputable def bobPostMean {n : ℕ} (w : State n → ℝ) (f : State n → ℝ) (y : BitString n) : ℝ :=
  (∑ x : BitString n, w (x, y) * f (x, y)) / bobDenom w y

/-- Active speaker's exact Bayesian posterior expectation in round `t`
    (0-indexed: even `t` = odd 1-indexed round = Alice; odd `t` = even 1-indexed round = Bob). -/
noncomputable def speakerPostMean {n : ℕ} (w : State n → ℝ) (f : State n → ℝ)
    (t : ℕ) (s : State n) : ℝ :=
  if t % 2 = 0 then alicePostMean w f s.1 else bobPostMean w f s.2

/-- Exact joint probability `Pr[(X, Y) = s, M_1 = h_0, ..., M_t = h_{t-1}]` under the
    §4 alternating Bayesian agreement conversation with prior `D` and function `f`. -/
noncomputable def jointWeight (p : SpecParams) (rr : RoundingRule p) {n : ℕ}
    (D : State n → ℝ) (f : State n → ℝ) :
    ∀ t : ℕ, State n → (Fin t → ℝ) → ℝ
  | 0, s, _ => D s
  | t + 1, s, h =>
      let hprev : Fin t → ℝ := fun i => h i.castSucc
      let wprev : State n → ℝ := fun s' => jointWeight p rr D f t s' hprev
      wprev s * msgLikelihood p rr (speakerPostMean wprev f t s) (h (Fin.last t))

lemma jointWeight_nonneg (p : SpecParams) (rr : RoundingRule p) {n : ℕ}
    (D : State n → ℝ) (hD : ∀ s, 0 ≤ D s) (f : State n → ℝ) :
    ∀ t (s : State n) (h : Fin t → ℝ), 0 ≤ jointWeight p rr D f t s h
  | 0, s, _ => hD s
  | t + 1, s, h =>
      mul_nonneg (jointWeight_nonneg p rr D hD f t s (fun i => h i.castSucc))
        (msgLikelihood_nonneg p rr _ _)

/-- Forward-sampled ideal transcript `(M_1, ..., M_t)` produced by running the exact §4
    Bayesian agreement conversation on realized state `s` and noise sequence `ks`. -/
noncomputable def idealTranscript (p : SpecParams) (rr : RoundingRule p) {n : ℕ}
    (D : State n → ℝ) (f : State n → ℝ) :
    ∀ t : ℕ, State n → (Fin t → Fin (2 * p.L + 1)) → (Fin t → ℝ)
  | 0, _, _ => Fin.elim0
  | t + 1, s, ks =>
      let hprev := idealTranscript p rr D f t s (fun i => ks i.castSucc)
      let wprev : State n → ℝ := fun s' => jointWeight p rr D f t s' hprev
      let μ := speakerPostMean wprev f t s
      let m := reportMsg p rr μ (ks (Fin.last t))
      Fin.snoc hprev m

lemma idealTranscript_castSucc (p : SpecParams) (rr : RoundingRule p) {n : ℕ}
    (D : State n → ℝ) (f : State n → ℝ) (t : ℕ) (s : State n)
    (ks : Fin (t + 1) → Fin (2 * p.L + 1)) (i : Fin t) :
    idealTranscript p rr D f (t + 1) s ks i.castSucc =
      idealTranscript p rr D f t s (fun j => ks j.castSucc) i := by
  simp [idealTranscript]

lemma idealTranscript_last (p : SpecParams) (rr : RoundingRule p) {n : ℕ}
    (D : State n → ℝ) (f : State n → ℝ) (t : ℕ) (s : State n)
    (ks : Fin (t + 1) → Fin (2 * p.L + 1)) :
    idealTranscript p rr D f (t + 1) s ks (Fin.last t) =
      reportMsg p rr
        (speakerPostMean
          (fun s' => jointWeight p rr D f t s'
            (idealTranscript p rr D f t s (fun j => ks j.castSucc)))
          f t s)
        (ks (Fin.last t)) := by
  simp [idealTranscript]

lemma idealTranscript_take (p : SpecParams) (rr : RoundingRule p) {n : ℕ}
    (D : State n → ℝ) (f : State n → ℝ) :
    ∀ (T t : ℕ) (ht : t ≤ T) (s : State n) (ks : Fin T → Fin (2 * p.L + 1)) (i : Fin t),
      idealTranscript p rr D f T s ks ⟨i.1, lt_of_lt_of_le i.2 ht⟩ =
        idealTranscript p rr D f t s (fun j => ks ⟨j.1, lt_of_lt_of_le j.2 ht⟩) i
  | T, t, ht, s, ks, i => by
    induction T generalizing t with
    | zero =>
      have : t = 0 := Nat.eq_zero_of_le_zero ht
      subst this; exact Fin.elim0 i
    | succ T ih =>
      by_cases hle : t ≤ T
      · have h1 := idealTranscript_castSucc p rr D f T s ks ⟨i.1, lt_of_lt_of_le i.2 hle⟩
        have h2 := ih t hle (fun j => ks j.castSucc) i
        simpa [Fin.castSucc] using h1.trans h2
      · have heq : t = T + 1 := by omega
        subst heq
        congr 1

/-- Product probability weight of `(s, ks)` in the ideal §4 conversation. -/
noncomputable def idealWeight (p : SpecParams) {n : ℕ} (D : State n → ℝ) (T : ℕ)
    (sk : State n × (Fin T → Fin (2 * p.L + 1))) : ℝ :=
  D sk.1 * ∏ t : Fin T, triProb p.L (sk.2 t)

lemma idealWeight_nonneg (p : SpecParams) {n : ℕ} (D : State n → ℝ) (hD : ∀ s, 0 ≤ D s)
    (T : ℕ) (sk : State n × (Fin T → Fin (2 * p.L + 1))) :
    0 ≤ idealWeight p D T sk :=
  mul_nonneg (hD sk.1) (Finset.prod_nonneg (fun t _ => triProb_nonneg p.L (sk.2 t)))

lemma idealWeight_sum_one (p : SpecParams) {n : ℕ} (D : State n → ℝ) (hD1 : ∑ s, D s = 1)
    (T : ℕ) :
    ∑ sk : State n × (Fin T → Fin (2 * p.L + 1)), idealWeight p D T sk = 1 := by
  unfold idealWeight
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  have hprod : ∑ ks : Fin T → Fin (2 * p.L + 1), ∏ t : Fin T, triProb p.L (ks t) = 1 := by
    rw [← Fintype.prod_sum]
    simp [triProb_sum_one p.L p.hL_pos]
  simp [hprod, hD1]

/-- Exact consistency: pushing `idealWeight` forward through `idealTranscript` reproduces
    `jointWeight` identically at every state `s` and transcript `h`. -/
lemma idealTranscript_pushforward_eq_jointWeight (p : SpecParams) (rr : RoundingRule p) {n : ℕ}
    (D : State n → ℝ) (f : State n → ℝ) :
    ∀ (t : ℕ) (s : State n) (h : Fin t → ℝ),
      open Classical in
      ∑ ks ∈ Finset.univ.filter (fun ks : Fin t → Fin (2 * p.L + 1) =>
        idealTranscript p rr D f t s ks = h),
        idealWeight p D t (s, ks) = jointWeight p rr D f t s h := by
  intro t
  induction t with
  | zero =>
    intro s h
    classical
    have huniq : ∀ ks : Fin 0 → Fin (2 * p.L + 1), idealTranscript p rr D f 0 s ks = h := by
      intro ks; ext i; exact Fin.elim0 i
    simp [idealWeight, jointWeight, huniq]
  | succ t ih =>
    intro s h
    classical
    let hprev : Fin t → ℝ := fun i => h i.castSucc
    let wprev : State n → ℝ := fun s' => jointWeight p rr D f t s' hprev
    let μ := speakerPostMean wprev f t s
    let e : (Fin (t + 1) → Fin (2 * p.L + 1)) ≃
        (Fin t → Fin (2 * p.L + 1)) × Fin (2 * p.L + 1) :=
      { toFun := fun ks => (fun i => ks i.castSucc, ks (Fin.last t))
        invFun := fun pk => Fin.snoc pk.1 pk.2
        left_inv := fun ks => by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun pk => by
          ext i
          · simp
          · simp }
    have hsum :
        ∑ ks ∈ Finset.univ.filter (fun ks => idealTranscript p rr D f (t + 1) s ks = h),
          idealWeight p D (t + 1) (s, ks) =
        ∑ pk : (Fin t → Fin (2 * p.L + 1)) × Fin (2 * p.L + 1),
          if idealTranscript p rr D f (t + 1) s (e.symm pk) = h
          then idealWeight p D (t + 1) (s, e.symm pk) else 0 := by
      rw [Finset.sum_filter]
      exact Fintype.sum_equiv e _ _ (fun ks => by simp)
    rw [hsum, Fintype.sum_prod_type]
    have hcond : ∀ (ks0 : Fin t → Fin (2 * p.L + 1)) (k : Fin (2 * p.L + 1)),
        (idealTranscript p rr D f (t + 1) s (e.symm (ks0, k)) = h) ↔
        (idealTranscript p rr D f t s ks0 = hprev ∧ reportMsg p rr μ k = h (Fin.last t)) := by
      intro ks0 k
      constructor
      · intro heq
        have hp : idealTranscript p rr D f t s ks0 = hprev := by
          ext i
          have := congrFun heq i.castSucc
          simpa [e, idealTranscript, hprev] using this
        have hl : reportMsg p rr μ k = h (Fin.last t) := by
          have := congrFun heq (Fin.last t)
          simpa [e, idealTranscript, hp, μ, wprev, hprev] using this
        exact ⟨hp, hl⟩
      · rintro ⟨hp, hl⟩
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simpa [e, idealTranscript, hp, μ, wprev, hprev] using hl
        · intro j
          have := congrFun hp j
          simpa [e, idealTranscript, hprev] using this
    have hwt : ∀ (ks0 : Fin t → Fin (2 * p.L + 1)) (k : Fin (2 * p.L + 1)),
        idealWeight p D (t + 1) (s, e.symm (ks0, k)) =
          idealWeight p D t (s, ks0) * triProb p.L k := by
      intro ks0 k
      unfold idealWeight
      rw [Fin.prod_univ_castSucc]
      simp [e, mul_assoc]
    simp_rw [hcond, hwt]
    have hfactor : ∀ ks0 : Fin t → Fin (2 * p.L + 1),
        (∑ k : Fin (2 * p.L + 1),
          if idealTranscript p rr D f t s ks0 = hprev ∧ reportMsg p rr μ k = h (Fin.last t)
          then idealWeight p D t (s, ks0) * triProb p.L k else 0) =
        (if idealTranscript p rr D f t s ks0 = hprev then idealWeight p D t (s, ks0) else 0) *
          msgLikelihood p rr μ (h (Fin.last t)) := by
      intro ks0
      by_cases hp : idealTranscript p rr D f t s ks0 = hprev
      · simp [hp, msgLikelihood, Finset.sum_filter, Finset.mul_sum]
      · simp [hp]
    simp_rw [hfactor, ← Finset.sum_mul, ← Finset.sum_filter]
    rw [ih s hprev]
    rfl

/-! ### Black-Box Adaptive Query Simulator and Total Variation Distance -/

/-- A deterministic adaptive centralized oracle algorithm making at most `q` queries
    to `f : State n → ℝ` and outputting a transcript `Fin T → ℝ`. -/
inductive DetQueryTree (n T : ℕ) : ℕ → Type
  | halt  : ∀ {q}, (Fin T → ℝ) → DetQueryTree n T q
  | query : ∀ {q}, State n → (ℝ → DetQueryTree n T q) → DetQueryTree n T (q + 1)

/-- Evaluate a deterministic adaptive query tree against oracle `f`. -/
def DetQueryTree.eval {n T : ℕ} : ∀ {q : ℕ}, DetQueryTree n T q → (State n → ℝ) → (Fin T → ℝ)
  | _, .halt out, _ => out
  | _, .query pt next, f => (next (f pt)).eval f

/-- List of state pairs queried by `tree` when interacting with oracle `f`. -/
def DetQueryTree.queries {n T : ℕ} : ∀ {q : ℕ}, DetQueryTree n T q → (State n → ℝ) → List (State n)
  | _, .halt _, _ => []
  | _, .query pt next, f => pt :: (next (f pt)).queries f

lemma DetQueryTree.queries_length_le {n T : ℕ} :
    ∀ {q : ℕ} (t : DetQueryTree n T q) (f : State n → ℝ), (t.queries f).length ≤ q
  | _, .halt _, _ => Nat.zero_le _
  | _, .query pt next, f => Nat.succ_le_succ ((next (f pt)).queries_length_le f)

lemma DetQueryTree.eval_eq_of_queries_agree {n T : ℕ} :
    ∀ {q : ℕ} (t : DetQueryTree n T q) (f₁ f₂ : State n → ℝ),
      (∀ pt ∈ t.queries f₁, f₁ pt = f₂ pt) → t.eval f₁ = t.eval f₂
  | _, .halt _, _, _, _ => rfl
  | _, .query pt next, f₁, f₂, h => by
    have hpt : f₁ pt = f₂ pt := h pt (List.mem_cons_self ..)
    simp only [DetQueryTree.eval, hpt]
    apply DetQueryTree.eval_eq_of_queries_agree
    intro pt' hpt'
    apply h pt'
    rw [DetQueryTree.queries, hpt]
    exact List.mem_cons_of_mem pt hpt'

/-- A randomized centralized simulator given both `(X, Y)` simultaneously (and arbitrary
    white-box knowledge of `Unif` plus unlimited conditional-sampling calls absorbed into `Coin`),
    making at most `Q` worst-case queries to `f`. -/
structure RandSimulator (n T Q : ℕ) where
  Coin : Type
  [fintypeCoin : Fintype Coin]
  w : Coin → ℝ
  hw_nonneg : ∀ c, 0 ≤ w c
  hw_sum : ∑ c : Coin, w c = 1
  run : Coin → State n → DetQueryTree n T Q

attribute [instance] RandSimulator.fintypeCoin

/-- Joint probability weight of `(s, c)` under `Unif(State n)` and `sim`'s coins. -/
noncomputable def simWeight {n T Q : ℕ} (sim : RandSimulator n T Q) (sc : State n × sim.Coin) : ℝ :=
  unifPrior n sc.1 * sim.w sc.2

lemma simWeight_nonneg {n T Q : ℕ} (sim : RandSimulator n T Q) (sc : State n × sim.Coin) :
    0 ≤ simWeight sim sc :=
  mul_nonneg (unifPrior_nonneg n sc.1) (sim.hw_nonneg sc.2)

lemma simWeight_sum_one {n T Q : ℕ} (sim : RandSimulator n T Q) :
    ∑ sc : State n × sim.Coin, simWeight sim sc = 1 := by
  unfold simWeight
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, sim.hw_sum, mul_one, unifPrior_sum]

/-- Exact total variation distance `sup_E |P(E) - Q(E)|` between two finite probability
    distributions on an arbitrary outcome type `α`. -/
noncomputable def tvDist {α ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (w₁ : ι₁ → ℝ) (X₁ : ι₁ → α) (w₂ : ι₂ → ℝ) (X₂ : ι₂ → α) : ℝ :=
  open Classical in
  sSup { d : ℝ | ∃ E : α → Prop,
    d = |∑ i ∈ Finset.univ.filter (fun i => E (X₁ i)), w₁ i -
         ∑ j ∈ Finset.univ.filter (fun j => E (X₂ j)), w₂ j| }

lemma abs_sub_prob_le_tvDist {α ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (w₁ : ι₁ → ℝ) (hw₁ : ∀ i, 0 ≤ w₁ i) (h1 : ∑ i, w₁ i = 1)
    (w₂ : ι₂ → ℝ) (hw₂ : ∀ j, 0 ≤ w₂ j) (h2 : ∑ j, w₂ j = 1)
    (X₁ : ι₁ → α) (X₂ : ι₂ → α) (E : α → Prop) :
    open Classical in
    |∑ i ∈ Finset.univ.filter (fun i => E (X₁ i)), w₁ i -
     ∑ j ∈ Finset.univ.filter (fun j => E (X₂ j)), w₂ j| ≤
      tvDist w₁ X₁ w₂ X₂ := by
  classical
  unfold tvDist
  refine le_csSup ?_ ⟨E, rfl⟩
  refine ⟨1, ?_⟩
  rintro d ⟨F, rfl⟩
  have ha0 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => F (X₁ i)), w₁ i :=
    Finset.sum_nonneg (fun i _ => hw₁ i)
  have ha1 : ∑ i ∈ Finset.univ.filter (fun i => F (X₁ i)), w₁ i ≤ 1 := by
    calc ∑ i ∈ Finset.univ.filter (fun i => F (X₁ i)), w₁ i
        ≤ ∑ i : ι₁, w₁ i := Finset.sum_le_univ_sum_of_nonneg hw₁
      _ = 1 := h1
  have hb0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => F (X₂ j)), w₂ j :=
    Finset.sum_nonneg (fun j _ => hw₂ j)
  have hb1 : ∑ j ∈ Finset.univ.filter (fun j => F (X₂ j)), w₂ j ≤ 1 := by
    calc ∑ j ∈ Finset.univ.filter (fun j => F (X₂ j)), w₂ j
        ≤ ∑ j : ι₂, w₂ j := Finset.sum_le_univ_sum_of_nonneg hw₂
      _ = 1 := h2
  rw [abs_le]
  constructor <;> linarith

/-- Exact total variation error between `sim`'s joint law `(X, Y, M̃_{1:T})` and the ideal
    §4 alternating Bayesian conversation `(X, Y, M_{1:T})` under `Unif(State n)` and `f`. -/
noncomputable def simTVError (p : SpecParams) (rr : RoundingRule p) (n : ℕ)
    (f : State n → ℝ) {Q : ℕ} (sim : RandSimulator n (conversationLen p) Q) : ℝ :=
  tvDist
    (simWeight sim)
    (fun sc => (sc.1, (sim.run sc.2 sc.1).eval f))
    (idealWeight p (unifPrior n) (conversationLen p))
    (fun sk => (sk.1, idealTranscript p rr (unifPrior n) f (conversationLen p) sk.1 sk.2))

/-! ## Section 2: Step Scale and Strict Support Separation (Lemma 1) -/

private lemma exists_two_pow_ge (ε : ℝ) : ∃ d : ℕ, 20 / ε ≤ (2 : ℝ) ^ d := by
  obtain ⟨d, hd⟩ := exists_nat_gt (20 / ε)
  refine ⟨d, le_trans hd.le ?_⟩
  exact_mod_cast (le_of_lt (Nat.lt_two_pow_self (n := d)))

/-- Step exponent `d = ⌈log₂(20 / ε)⌉` (the smallest natural `d` with `20 / ε ≤ 2^d`). -/
noncomputable def stepExp (ε : ℝ) : ℕ :=
  open Classical in
  Nat.find (exists_two_pow_ge ε)

/-- Step size `γ = 2^(-d) ∈ (ε/40, ε/20]`. -/
noncomputable def stepGamma (ε : ℝ) : ℝ :=
  1 / (2 : ℝ) ^ (stepExp ε)

lemma stepExp_spec (ε : ℝ) :
    20 / ε ≤ (2 : ℝ) ^ (stepExp ε) := by
  classical
  exact Nat.find_spec (exists_two_pow_ge ε)

lemma five_le_stepExp (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : 5 ≤ stepExp ε := by
  by_contra hlt
  push Not at hlt
  have hpow : (2 : ℝ) ^ (stepExp ε) ≤ (2 : ℝ) ^ 4 := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : (20 : ℝ) < 20 / ε := by
    rw [lt_div_iff₀ hε0]; linarith
  have h2 := stepExp_spec ε
  norm_num at hpow
  linarith

lemma stepExp_lt_double (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (2 : ℝ) ^ (stepExp ε) < 40 / ε := by
  classical
  have hd5 := five_le_stepExp ε hε0 hε1
  have hlt_find : stepExp ε - 1 < Nat.find (exists_two_pow_ge ε) := by
    change stepExp ε - 1 < stepExp ε
    omega
  have hprev : ¬ (20 / ε ≤ (2 : ℝ) ^ (stepExp ε - 1)) :=
    Nat.find_min (exists_two_pow_ge ε) hlt_find
  push Not at hprev
  have hsplit : (2 : ℝ) ^ (stepExp ε) = 2 * (2 : ℝ) ^ (stepExp ε - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ stepExp ε)]
    rw [pow_succ]
    ring
  rw [hsplit]
  have h40 : 2 * (20 / ε) = 40 / ε := by ring
  linarith

lemma stepGamma_gt (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε / 40 < stepGamma ε := by
  unfold stepGamma
  have h2d : (0 : ℝ) < (2 : ℝ) ^ (stepExp ε) := by positivity
  have hlt := stepExp_lt_double ε hε0 hε1
  rw [div_lt_div_iff₀ (by norm_num) h2d]
  have hmul := mul_lt_mul_of_pos_left hlt hε0
  have hc : ε * (40 / ε) = 40 := by field_simp [hε0.ne']
  linarith

lemma stepGamma_le (ε : ℝ) (hε0 : 0 < ε) :
    stepGamma ε ≤ ε / 20 := by
  unfold stepGamma
  have h2d : (0 : ℝ) < (2 : ℝ) ^ (stepExp ε) := by positivity
  have hge := stepExp_spec ε
  rw [div_le_div_iff₀ h2d (by norm_num)]
  have hmul := mul_le_mul_of_nonneg_left hge hε0.le
  have hc : ε * (20 / ε) = 20 := by field_simp [hε0.ne']
  linarith

lemma stepGamma_lt_inv20 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    stepGamma ε < 1 / 20 := by
  have h := stepGamma_le ε hε0
  linarith

/-- Lemma 1 (Strict Support Separation): for every valid rounding rule (clamped or unclamped),
    every `μ ∈ [0, 1]`, and every noise outcome `k` with `triProb p.L k > 0`, the raw noisy
    report lies within `ε/40 < γ` of `μ`. -/
lemma raw_report_dist_lt_gamma (p : SpecParams) (rr : RoundingRule p)
    (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (k : Fin (2 * p.L + 1)) (hk : 0 < triProb p.L k) :
    |((rr.roundIdx μ : ℝ) + (noiseOffset p.L k : ℝ)) / (2 : ℝ) ^ p.b - μ| <
      stepGamma p.ε := by
  have h2b : (0 : ℝ) < (2 : ℝ) ^ p.b := by positivity
  have herr := rr.err_le μ hμ0 hμ1
  have hnoff : |(noiseOffset p.L k : ℝ)| ≤ (p.L : ℝ) - 1 := by
    have hi := (triProb_pos_iff p.L p.hL_pos k).mp hk
    exact_mod_cast hi
  have hsplit : ((rr.roundIdx μ : ℝ) + (noiseOffset p.L k : ℝ)) / (2 : ℝ) ^ p.b - μ =
      ((rr.roundIdx μ : ℝ) / (2 : ℝ) ^ p.b - μ) + (noiseOffset p.L k : ℝ) / (2 : ℝ) ^ p.b := by
    ring
  rw [hsplit]
  have htri := abs_add_le ((rr.roundIdx μ : ℝ) / (2 : ℝ) ^ p.b - μ)
    ((noiseOffset p.L k : ℝ) / (2 : ℝ) ^ p.b)
  have hdiv : |(noiseOffset p.L k : ℝ) / (2 : ℝ) ^ p.b| ≤ ((p.L : ℝ) - 1) / (2 : ℝ) ^ p.b := by
    rw [abs_div, abs_of_pos h2b]
    exact div_le_div_of_nonneg_right hnoff h2b.le
  have hLhi := p.hL_hi
  have hgam := stepGamma_gt p.ε p.hε_pos p.hε_lt_one
  have hsum : 1 / (2 : ℝ) ^ p.b + ((p.L : ℝ) - 1) / (2 : ℝ) ^ p.b = (p.L : ℝ) / (2 : ℝ) ^ p.b := by
    ring
  linarith

/-- Strict separation above `c` for `μ_+ = c + γ`, valid for both clamped and unclamped reports
    whenever `c ∈ [γ, 1 - γ]`. -/
lemma reportMsg_gt_center (p : SpecParams) (rr : RoundingRule p)
    (c : ℝ) (hc0 : stepGamma p.ε ≤ c) (hc1 : c ≤ 1 - stepGamma p.ε)
    (k : Fin (2 * p.L + 1)) (hk : 0 < triProb p.L k) :
    c < reportMsg p rr (c + stepGamma p.ε) k := by
  have hγ : 0 < stepGamma p.ε := by unfold stepGamma; positivity
  have hdist := raw_report_dist_lt_gamma p rr (c + stepGamma p.ε)
    (by linarith) (by linarith) k hk
  have hraw : c < ((rr.roundIdx (c + stepGamma p.ε) : ℝ) + (noiseOffset p.L k : ℝ)) /
      (2 : ℝ) ^ p.b := by
    rw [abs_lt] at hdist
    linarith
  unfold reportMsg
  by_cases hcl : rr.clamp
  · simp only [hcl, ↓reduceIte]
    have hlt1 : c < 1 := by linarith
    exact lt_max_of_lt_right (lt_min hlt1 hraw)
  · simp [hcl, hraw]

/-- Strict separation below `c` for `μ_- = c - γ`, valid for both clamped and unclamped reports
    whenever `c ∈ [γ, 1 - γ]`. -/
lemma reportMsg_lt_center (p : SpecParams) (rr : RoundingRule p)
    (c : ℝ) (hc0 : stepGamma p.ε ≤ c) (hc1 : c ≤ 1 - stepGamma p.ε)
    (k : Fin (2 * p.L + 1)) (hk : 0 < triProb p.L k) :
    reportMsg p rr (c - stepGamma p.ε) k < c := by
  have hγ : 0 < stepGamma p.ε := by unfold stepGamma; positivity
  have hdist := raw_report_dist_lt_gamma p rr (c - stepGamma p.ε)
    (by linarith) (by linarith) k hk
  have hraw : ((rr.roundIdx (c - stepGamma p.ε) : ℝ) + (noiseOffset p.L k : ℝ)) /
      (2 : ℝ) ^ p.b < c := by
    rw [abs_lt] at hdist
    linarith
  unfold reportMsg
  by_cases hcl : rr.clamp
  · simp only [hcl, ↓reduceIte]
    have hgt0 : 0 < c := by linarith
    exact max_lt hgt0 (lt_of_le_of_lt (min_le_right _ _) hraw)
  · simp [hcl, hraw]

lemma msgLikelihood_zero_of_lt_center (p : SpecParams) (rr : RoundingRule p)
    (c : ℝ) (hc0 : stepGamma p.ε ≤ c) (hc1 : c ≤ 1 - stepGamma p.ε)
    (m : ℝ) (hm : m < c) :
    msgLikelihood p rr (c + stepGamma p.ε) m = 0 := by
  unfold msgLikelihood
  classical
  refine Finset.sum_eq_zero ?_
  intro k hk
  have hmeq : reportMsg p rr (c + stepGamma p.ε) k = m := (Finset.mem_filter.mp hk).2
  by_contra hne
  have hpos : 0 < triProb p.L k := lt_of_le_of_ne (triProb_nonneg p.L k) (Ne.symm hne)
  have hgt := reportMsg_gt_center p rr c hc0 hc1 k hpos
  linarith

lemma msgLikelihood_zero_of_gt_center (p : SpecParams) (rr : RoundingRule p)
    (c : ℝ) (hc0 : stepGamma p.ε ≤ c) (hc1 : c ≤ 1 - stepGamma p.ε)
    (m : ℝ) (hm : c < m) :
    msgLikelihood p rr (c - stepGamma p.ε) m = 0 := by
  unfold msgLikelihood
  classical
  refine Finset.sum_eq_zero ?_
  intro k hk
  have hmeq : reportMsg p rr (c - stepGamma p.ε) k = m := (Finset.mem_filter.mp hk).2
  by_contra hne
  have hpos : 0 < triProb p.L k := lt_of_le_of_ne (triProb_nonneg p.L k) (Ne.symm hne)
  have hlt := reportMsg_lt_center p rr c hc0 hc1 k hpos
  linarith

/-! ## Section 3: 2-Step-Delayed Stopped Alternating Martingale & Binary Lift (Lemma 2) -/

/-- Sign vector in `{-1, +1}^r`, represented as `Fin r → Bool` (`true ↦ +1`, `false ↦ -1`). -/
abbrev SignVec (r : ℕ) : Type := Fin r → Bool

/-- Prefix pair `(α_{<r}, β_{<r}) ∈ {-1, +1}^{r-1} × {-1, +1}^{r-1}`. -/
abbrev PrefixVec (r : ℕ) : Type := (Fin (r - 1) → Bool) × (Fin (r - 1) → Bool)

/-- Signed integer value of a boolean (`true ↦ +1`, `false ↦ -1`). -/
def signVal (b : Bool) : ℤ := if b then 1 else -1

lemma signVal_not (b : Bool) : signVal (!b) = - signVal b := by
  cases b <;> rfl

lemma signVal_eq_one_or_neg_one (b : Bool) : signVal b = 1 ∨ signVal b = -1 := by
  cases b <;> simp [signVal]

/-- Extract `(α_{<r}, β_{<r})` from `(α, β)`. -/
def prefixOf {r : ℕ} (α β : SignVec r) : PrefixVec r :=
  (fun i => α ⟨i.1, by omega⟩, fun i => β ⟨i.1, by omega⟩)

/-- Parity-chain sign `W_k ∈ {-1, +1}` for 0-indexed step `k < 2*r` (and `0` for `k ≥ 2*r`). -/
def walkSign {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) (k : ℕ) : ℤ :=
  if h : k < 2 * r then
    if k = 0 then
      signVal (α ⟨0, by omega⟩)
    else if k % 2 = 0 then
      signVal (α ⟨k / 2, by omega⟩) * signVal (β ⟨k / 2 - 1, by omega⟩)
    else if k = 2 * r - 1 then
      signVal (α ⟨r - 1, by omega⟩) * signVal (β ⟨r - 1, by omega⟩) * signVal (τ (prefixOf α β))
    else
      signVal (α ⟨k / 2, by omega⟩) * signVal (β ⟨k / 2, by omega⟩)
  else 0

lemma walkSign_eq_one_or_neg_one {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r)
    (k : ℕ) (hk : k < 2 * r) :
    walkSign τ α β k = 1 ∨ walkSign τ α β k = -1 := by
  unfold walkSign
  simp only [hk, ↓reduceDIte]
  split_ifs
  · exact signVal_eq_one_or_neg_one _
  · rcases signVal_eq_one_or_neg_one (α ⟨k / 2, by omega⟩) with h1 | h1 <;>
      rcases signVal_eq_one_or_neg_one (β ⟨k / 2 - 1, by omega⟩) with h2 | h2 <;>
      simp [h1, h2]
  · rcases signVal_eq_one_or_neg_one (α ⟨r - 1, by omega⟩) with h1 | h1 <;>
      rcases signVal_eq_one_or_neg_one (β ⟨r - 1, by omega⟩) with h2 | h2 <;>
      rcases signVal_eq_one_or_neg_one (τ (prefixOf α β)) with h3 | h3 <;>
      simp [h1, h2, h3]
  · rcases signVal_eq_one_or_neg_one (α ⟨k / 2, by omega⟩) with h1 | h1 <;>
      rcases signVal_eq_one_or_neg_one (β ⟨k / 2, by omega⟩) with h2 | h2 <;>
      simp [h1, h2]

lemma walkSign_abs_le_one {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) (k : ℕ) :
    -1 ≤ walkSign τ α β k ∧ walkSign τ α β k ≤ 1 := by
  by_cases hk : k < 2 * r
  · rcases walkSign_eq_one_or_neg_one τ α β k hk with h | h <;> omega
  · simp [walkSign, hk]

lemma walkSign_eq_zero_of_ge {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r)
    (k : ℕ) (hk : 2 * r ≤ k) : walkSign τ α β k = 0 := by
  unfold walkSign
  have hnot : ¬ k < 2 * r := by omega
  simp [hnot]

/-- Band predicate `[2, 2^d - 2]` in integer units of `γ = 2^(-d)` (corresponding to `[2γ, 1 - 2γ]`). -/
def inBandInt (d : ℕ) (v : ℤ) : Prop :=
  (2 : ℤ) ≤ v ∧ v ≤ (2 ^ d : ℤ) - 2

instance (d : ℕ) (v : ℤ) : Decidable (inBandInt d v) :=
  inferInstanceAs (Decidable ((2 : ℤ) ≤ v ∧ v ≤ (2 ^ d : ℤ) - 2))

/-- 2-step-delayed stopped alternating martingale `V_k(α, β)` in integer units of `γ = 2^(-d)`. -/
def walkValInt (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) : ℕ → ℤ
  | 0 => (2 ^ (d - 1) : ℕ)
  | k + 1 =>
      if ∀ s : Fin k, inBandInt d (walkValInt d τ α β s.1) then
        walkValInt d τ α β k + walkSign τ α β k
      else
        walkValInt d τ α β k

/-- Whether step `k` (updating `V_k` to `V_{k+1}`) is active: `V_s ∈ [2γ, 1-2γ]` for all `s < k`. -/
def stepActive (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) (k : ℕ) : Prop :=
  ∀ s : Fin k, inBandInt d (walkValInt d τ α β s.1)

instance (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) (k : ℕ) :
    Decidable (stepActive d τ α β k) :=
  inferInstanceAs (Decidable (∀ s : Fin k, inBandInt d (walkValInt d τ α β s.1)))

/-- Step increment `Δ_k ∈ {-1, 0, +1}` in integer units of `γ`. -/
def walkStepInt (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) (k : ℕ) : ℤ :=
  if stepActive d τ α β k then walkSign τ α β k else 0

lemma walkValInt_succ (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) (k : ℕ) :
    walkValInt d τ α β (k + 1) = walkValInt d τ α β k + walkStepInt d τ α β k := by
  by_cases ha : stepActive d τ α β k
  · have ha' : ∀ s : Fin k, inBandInt d (walkValInt d τ α β s.1) := ha
    have h1 : walkValInt d τ α β (k + 1) = walkValInt d τ α β k + walkSign τ α β k := by
      rw [walkValInt, ite_eq_left_iff]; intro h; exact absurd ha' h
    have h2 : walkStepInt d τ α β k = walkSign τ α β k := by
      rw [walkStepInt, ite_eq_left_iff]; intro h; exact absurd ha h
    rw [h1, h2]
  · have ha' : ¬ ∀ s : Fin k, inBandInt d (walkValInt d τ α β s.1) := ha
    have h1 : walkValInt d τ α β (k + 1) = walkValInt d τ α β k := by
      rw [walkValInt, ite_eq_right_iff]; intro h; exact absurd h ha'
    have h2 : walkStepInt d τ α β k = 0 := by
      rw [walkStepInt, ite_eq_right_iff]; intro h; exact absurd h ha
    rw [h1, h2, add_zero]

lemma walkValInt_eq_add_sum (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r)
    (a b : ℕ) (hab : a ≤ b) :
    walkValInt d τ α β b =
      walkValInt d τ α β a + ∑ k ∈ Finset.Ico a b, walkStepInt d τ α β k := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp
  | succ b ih =>
    by_cases hle : a ≤ b
    · rw [walkValInt_succ, ih hle, Finset.sum_Ico_succ_top hle]
      ring
    · have ha : a = b + 1 := by omega
      subst ha; simp

lemma stepActive_mono {d r : ℕ} {τ : PrefixVec r → Bool} {α β : SignVec r}
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hact : stepActive d τ α β k₂) :
    stepActive d τ α β k₁ :=
  fun s => hact ⟨s.1, lt_of_lt_of_le s.2 h⟩

lemma walkValInt_const_of_not_active {d r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r)
    {k₀ : ℕ} (hnot : ¬ stepActive d τ α β k₀) :
    ∀ k : ℕ, k₀ ≤ k → walkValInt d τ α β k = walkValInt d τ α β k₀ := by
  intro k hk
  induction k with
  | zero =>
    have : k₀ = 0 := Nat.eq_zero_of_le_zero hk
    subst this; rfl
  | succ k ih =>
    by_cases hle : k₀ ≤ k
    · have hnotk : ¬ stepActive d τ α β k := fun h => hnot (stepActive_mono hle h)
      rw [walkValInt_succ, walkStepInt, ite_eq_right_iff.mpr (fun h => absurd h hnotk), add_zero, ih hle]
    · have : k₀ = k + 1 := by omega
      subst this; rfl

lemma walkValInt_const_after_two_r (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) :
    ∀ k : ℕ, 2 * r ≤ k → walkValInt d τ α β k = walkValInt d τ α β (2 * r) := by
  intro k hk
  induction k with
  | zero =>
    have : 2 * r = 0 := by omega
    rw [← this]
  | succ k ih =>
    by_cases hle : 2 * r ≤ k
    · rw [walkValInt_succ, walkStepInt, walkSign_eq_zero_of_ge τ α β k hle, ite_self, add_zero, ih hle]
    · have : k + 1 = 2 * r := by omega
      rw [this]

lemma inBandInt_zero (d : ℕ) (hd : 5 ≤ d) : inBandInt d (2 ^ (d - 1) : ℕ) := by
  unfold inBandInt
  have h1 : (2 : ℕ) ^ 4 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (2 : ℕ) ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [pow_succ]; ring
  have h1z : (16 : ℤ) ≤ (2 ^ (d - 1) : ℕ) := by exact_mod_cast h1
  have h2z : (2 ^ d : ℤ) = 2 * ((2 ^ (d - 1) : ℕ) : ℤ) := by exact_mod_cast h2
  omega

/-- Lemma 2(1) in integer units: `V_k ∈ [0, 2^d]` everywhere, and `V_k ∈ [1, 2^d - 1]`
    whenever `stepActive k` holds. -/
lemma walkValInt_bounds_strong (d : ℕ) (hd : 5 ≤ d) {r : ℕ}
    (τ : PrefixVec r → Bool) (α β : SignVec r) :
    ∀ k : ℕ,
      (0 ≤ walkValInt d τ α β k ∧ walkValInt d τ α β k ≤ (2 ^ d : ℤ)) ∧
      (stepActive d τ α β k →
        1 ≤ walkValInt d τ α β k ∧ walkValInt d τ α β k ≤ (2 ^ d : ℤ) - 1) := by
  intro k
  induction k with
  | zero =>
    have h0 := inBandInt_zero d hd
    unfold inBandInt at h0
    unfold walkValInt
    exact ⟨by omega, fun _ => by omega⟩
  | succ k ih =>
    rcases ih with ⟨hb, hact⟩
    rw [walkValInt_succ]
    have hs := walkSign_abs_le_one τ α β k
    by_cases ha : stepActive d τ α β k
    · have hbk := hact ha
      rw [walkStepInt, ite_eq_left_iff.mpr (fun h => absurd ha h)]
      refine ⟨by omega, ?_⟩
      intro ha'
      have hmid : inBandInt d (walkValInt d τ α β k) := ha' ⟨k, Nat.lt_succ_self k⟩
      unfold inBandInt at hmid
      omega
    · rw [walkStepInt, ite_eq_right_iff.mpr (fun h => absurd h ha), add_zero]
      refine ⟨hb, ?_⟩
      intro ha'
      exact absurd (stepActive_mono (Nat.le_succ k) ha') ha

lemma walkValInt_bounds (d : ℕ) (hd : 5 ≤ d) {r : ℕ}
    (τ : PrefixVec r → Bool) (α β : SignVec r) (k : ℕ) :
    0 ≤ walkValInt d τ α β k ∧ walkValInt d τ α β k ≤ (2 ^ d : ℤ) :=
  (walkValInt_bounds_strong d hd τ α β k).1

lemma walkValInt_inner_bounds (d : ℕ) (hd : 5 ≤ d) {r : ℕ}
    (τ : PrefixVec r → Bool) (α β : SignVec r) (k : ℕ) (ha : stepActive d τ α β k) :
    1 ≤ walkValInt d τ α β k ∧ walkValInt d τ α β k ≤ (2 ^ d : ℤ) - 1 :=
  (walkValInt_bounds_strong d hd τ α β k).2 ha

/-- Real-valued martingale partial sum `V_k(α, β) = walkValInt / 2^d ∈ [0, 1]`. -/
noncomputable def walkVal (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) (k : ℕ) : ℝ :=
  (walkValInt d τ α β k : ℝ) / (2 : ℝ) ^ d

lemma walkVal_bounds (d : ℕ) (hd : 5 ≤ d) {r : ℕ}
    (τ : PrefixVec r → Bool) (α β : SignVec r) (k : ℕ) :
    0 ≤ walkVal d τ α β k ∧ walkVal d τ α β k ≤ 1 := by
  unfold walkVal
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hb := walkValInt_bounds d hd τ α β k
  have hb0 : (0 : ℝ) ≤ (walkValInt d τ α β k : ℝ) := by exact_mod_cast hb.1
  have hb1 : (walkValInt d τ α β k : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hb.2
  exact ⟨div_nonneg hb0 h2d.le, (div_le_one h2d).mpr hb1⟩

lemma walkVal_inner_bounds (p : SpecParams) {r : ℕ}
    (τ : PrefixVec r → Bool) (α β : SignVec r) (k : ℕ)
    (ha : stepActive (stepExp p.ε) τ α β k) :
    stepGamma p.ε ≤ walkVal (stepExp p.ε) τ α β k ∧
      walkVal (stepExp p.ε) τ α β k ≤ 1 - stepGamma p.ε := by
  unfold walkVal stepGamma
  have hd := five_le_stepExp p.ε p.hε_pos p.hε_lt_one
  have h2d : (0 : ℝ) < (2 : ℝ) ^ (stepExp p.ε) := by positivity
  have hb := walkValInt_inner_bounds (stepExp p.ε) hd τ α β k ha
  have hb0 : (1 : ℝ) ≤ (walkValInt (stepExp p.ε) τ α β k : ℝ) := by exact_mod_cast hb.1
  have hb1 : (walkValInt (stepExp p.ε) τ α β k : ℝ) ≤ (2 : ℝ) ^ (stepExp p.ε) - 1 := by
    exact_mod_cast hb.2
  constructor
  · exact div_le_div_of_nonneg_right hb0 h2d.le
  · have hsub : 1 - 1 / (2 : ℝ) ^ (stepExp p.ε) = ((2 : ℝ) ^ (stepExp p.ε) - 1) / (2 : ℝ) ^ (stepExp p.ε) := by
      field_simp [h2d.ne']
    rw [hsub]
    exact div_le_div_of_nonneg_right hb1 h2d.le

/-! ### Prefix-Measurability Lemmas -/

lemma walkSign_congr_prefix {r : ℕ} (τ₁ τ₂ : PrefixVec r → Bool)
    (α₁ α₂ β₁ β₂ : SignVec r) (k : ℕ) (hk : k < 2 * r)
    (hα : ∀ i : Fin r, i.1 < (k + 2) / 2 → α₁ i = α₂ i)
    (hβ : ∀ j : Fin r, j.1 < (k + 1) / 2 → β₁ j = β₂ j)
    (hτ : k = 2 * r - 1 → τ₁ (prefixOf α₁ β₁) = τ₂ (prefixOf α₂ β₂)) :
    walkSign τ₁ α₁ β₁ k = walkSign τ₂ α₂ β₂ k := by
  unfold walkSign
  simp only [hk, ↓reduceDIte]
  split_ifs with h0 hev hlast
  · rw [hα ⟨0, by omega⟩ (by dsimp; omega)]
  · rw [hα ⟨k / 2, by omega⟩ (by dsimp; omega), hβ ⟨k / 2 - 1, by omega⟩ (by dsimp; omega)]
  · rw [hα ⟨r - 1, by omega⟩ (by dsimp; omega), hβ ⟨r - 1, by omega⟩ (by dsimp; omega), hτ hlast]
  · rw [hα ⟨k / 2, by omega⟩ (by dsimp; omega), hβ ⟨k / 2, by omega⟩ (by dsimp; omega)]

lemma walkValInt_congr_prefix (d : ℕ) {r : ℕ} (τ₁ τ₂ : PrefixVec r → Bool)
    (α₁ α₂ β₁ β₂ : SignVec r) :
    ∀ k : ℕ,
      (∀ i : Fin r, i.1 < (k + 1) / 2 → α₁ i = α₂ i) →
      (∀ j : Fin r, j.1 < k / 2 → β₁ j = β₂ j) →
      (2 * r ≤ k → τ₁ (prefixOf α₁ β₁) = τ₂ (prefixOf α₂ β₂)) →
      walkValInt d τ₁ α₁ β₁ k = walkValInt d τ₂ α₂ β₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hα hβ hτ
    cases k with
    | zero => simp [walkValInt]
    | succ k =>
      have hprev : walkValInt d τ₁ α₁ β₁ k = walkValInt d τ₂ α₂ β₂ k :=
        ih k (Nat.lt_succ_self k)
          (fun i hi => hα i (by omega))
          (fun j hj => hβ j (by omega))
          (fun hk => hτ (by omega))
      have hact : stepActive d τ₁ α₁ β₁ k ↔ stepActive d τ₂ α₂ β₂ k := by
        unfold stepActive
        refine forall_congr' (fun s => ?_)
        have hs : walkValInt d τ₁ α₁ β₁ s.1 = walkValInt d τ₂ α₂ β₂ s.1 :=
          ih s.1 (Nat.lt_succ_of_lt s.2)
            (fun i hi => hα i (by omega))
            (fun j hj => hβ j (by omega))
            (fun hk => hτ (by omega))
        rw [hs]
      have hsign : walkSign τ₁ α₁ β₁ k = walkSign τ₂ α₂ β₂ k := by
        by_cases hk : k < 2 * r
        · exact walkSign_congr_prefix τ₁ τ₂ α₁ α₂ β₁ β₂ k hk
            (fun i hi => hα i (by omega))
            (fun j hj => hβ j (by omega))
            (fun hlast => hτ (by omega))
        · rw [walkSign_eq_zero_of_ge _ _ _ k (by omega),
              walkSign_eq_zero_of_ge _ _ _ k (by omega)]
      rw [walkValInt_succ, walkValInt_succ, hprev, walkStepInt, walkStepInt, hsign]
      simp [hact]

lemma stepActive_congr_prefix (d : ℕ) {r : ℕ} (τ₁ τ₂ : PrefixVec r → Bool)
    (α₁ α₂ β₁ β₂ : SignVec r) (k : ℕ) (hk : k ≤ 2 * r)
    (hα : ∀ i : Fin r, i.1 < k / 2 → α₁ i = α₂ i)
    (hβ : ∀ j : Fin r, j.1 < (k - 1) / 2 → β₁ j = β₂ j) :
    stepActive d τ₁ α₁ β₁ k ↔ stepActive d τ₂ α₂ β₂ k := by
  unfold stepActive
  refine forall_congr' (fun s => ?_)
  have hs : walkValInt d τ₁ α₁ β₁ s.1 = walkValInt d τ₂ α₂ β₂ s.1 :=
    walkValInt_congr_prefix d τ₁ τ₂ α₁ α₂ β₁ β₂ s.1
      (fun i hi => hα i (by omega))
      (fun j hj => hβ j (by omega))
      (fun hge => by omega)
  rw [hs]

/-- The alive event `G_alive(α, β)`: `V_s ∈ [2γ, 1 - 2γ]` for all `0 ≤ s ≤ 2r - 2`,
    equivalently `stepActive (2r - 1)` (independent of `α_{r-1}`, `β_{r-1}`, and `τ`). -/
def gAlive (d r : ℕ) (α β : SignVec r) : Prop :=
  stepActive d (fun _ : PrefixVec r => true) α β (2 * r - 1)

instance (d r : ℕ) (α β : SignVec r) : Decidable (gAlive d r α β) :=
  inferInstanceAs (Decidable (stepActive d (fun _ : PrefixVec r => true) α β (2 * r - 1)))

lemma gAlive_iff_stepActive (d r : ℕ) (τ : PrefixVec r → Bool) (α β : SignVec r) :
    gAlive d r α β ↔ stepActive d τ α β (2 * r - 1) := by
  unfold gAlive
  exact stepActive_congr_prefix d _ τ α α β β (2 * r - 1) (by omega)
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma gAlive_congr_prefix (d r : ℕ) (α₁ α₂ β₁ β₂ : SignVec r)
    (h : prefixOf α₁ β₁ = prefixOf α₂ β₂) :
    gAlive d r α₁ β₁ ↔ gAlive d r α₂ β₂ := by
  unfold gAlive
  have h1 : ∀ i : Fin (r - 1), α₁ ⟨i.1, by omega⟩ = α₂ ⟨i.1, by omega⟩ :=
    fun i => congrFun (congrArg Prod.fst h) i
  have h2 : ∀ j : Fin (r - 1), β₁ ⟨j.1, by omega⟩ = β₂ ⟨j.1, by omega⟩ :=
    fun j => congrFun (congrArg Prod.snd h) j
  exact stepActive_congr_prefix d _ _ α₁ α₂ β₁ β₂ (2 * r - 1) (by omega)
    (fun i hi => h1 ⟨i.1, by omega⟩)
    (fun j hj => h2 ⟨j.1, by omega⟩)

/-! ### Hard Instance Family and Cyclic Binary Lift (Lemma 2(2)) -/

/-- Fiber coordinate `(α, φ) ∈ {-1, +1}^r × Fin (2^(n - r))`. -/
abbrev FiberCoord (n r : ℕ) : Type := SignVec r × Fin (2 ^ (n - r))

/-- Hard instance `ω = (π_A, π_B, τ, s)` of FE-194. -/
structure Instance (n r : ℕ) where
  πA : BitString n ≃ FiberCoord n r
  πB : BitString n ≃ FiberCoord n r
  τ  : PrefixVec r → Bool
  s  : SignVec r → SignVec r → Fin (2 ^ (n - r))

/-- Equivalence between `Instance n r` and an explicit finite product type. -/
def instanceEquiv (n r : ℕ) :
    Instance n r ≃
      (BitString n ≃ FiberCoord n r) ×
      (BitString n ≃ FiberCoord n r) ×
      (PrefixVec r → Bool) ×
      (SignVec r → SignVec r → Fin (2 ^ (n - r))) where
  toFun ω := (ω.πA, ω.πB, ω.τ, ω.s)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeInstance (n r : ℕ) : Fintype (Instance n r) :=
  Fintype.ofEquiv _ (instanceEquiv n r).symm

lemma card_fiberCoord (n r : ℕ) (hrn : r ≤ n) :
    Fintype.card (FiberCoord n r) = 2 ^ n := by
  simp only [FiberCoord, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_add, Nat.add_sub_cancel' hrn]

lemma nonempty_equiv_fiberCoord (n r : ℕ) (hrn : r ≤ n) :
    Nonempty (BitString n ≃ FiberCoord n r) := by
  apply Fintype.card_eq.mp
  rw [card_bitString, card_fiberCoord n r hrn]

lemma nonempty_instance (n r : ℕ) (hrn : r ≤ n) : Nonempty (Instance n r) := by
  obtain ⟨e⟩ := nonempty_equiv_fiberCoord n r hrn
  exact ⟨⟨e, e, fun _ => true, fun _ _ => ⟨0, by positivity⟩⟩⟩

/-- Integer block threshold `K_ω(α, β) = F · V_{2r}(α, β) ∈ {0, ..., F}`. -/
def blockThresh (d r n : ℕ) (ω : Instance n r) (α β : SignVec r) : ℕ :=
  (walkValInt d ω.τ α β (2 * r)).toNat * 2 ^ (n - r - d)

lemma blockThresh_le (d r n : ℕ) (hd : 5 ≤ d) (hrd : r + d ≤ n)
    (ω : Instance n r) (α β : SignVec r) :
    blockThresh d r n ω α β ≤ 2 ^ (n - r) := by
  unfold blockThresh
  have hb := walkValInt_bounds d hd ω.τ α β (2 * r)
  have hto : (walkValInt d ω.τ α β (2 * r)).toNat ≤ 2 ^ d := by
    zify
    rw [Int.toNat_of_nonneg hb.1]
    exact hb.2
  calc (walkValInt d ω.τ α β (2 * r)).toNat * 2 ^ (n - r - d)
      ≤ 2 ^ d * 2 ^ (n - r - d) := Nat.mul_le_mul_right _ hto
    _ = 2 ^ (n - r) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]

lemma blockThresh_div_eq_walkVal (d r n : ℕ) (hd : 5 ≤ d) (hrd : r + d ≤ n)
    (ω : Instance n r) (α β : SignVec r) :
    (blockThresh d r n ω α β : ℝ) / (2 ^ (n - r) : ℝ) = walkVal d ω.τ α β (2 * r) := by
  unfold blockThresh walkVal
  have hb := walkValInt_bounds d hd ω.τ α β (2 * r)
  have hcast : ((walkValInt d ω.τ α β (2 * r)).toNat : ℝ) = (walkValInt d ω.τ α β (2 * r) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hb.1
  have hpow : (2 : ℝ) ^ (n - r) = (2 : ℝ) ^ d * (2 : ℝ) ^ (n - r - d) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  push_cast
  rw [hcast, hpow]
  have hne1 : ((2 : ℝ) ^ d) ≠ 0 := by positivity
  have hne2 : ((2 : ℝ) ^ (n - r - d)) ≠ 0 := by positivity
  field_simp [hne1, hne2]

/-- Coordinate-level cyclic binary lift `f_ω` evaluated directly on fiber coordinates `(aφ, bψ)`. -/
def binaryLiftCoords (d r n : ℕ) (τ : PrefixVec r → Bool)
    (s : SignVec r → SignVec r → Fin (2 ^ (n - r)))
    (aφ bψ : FiberCoord n r) : ℝ :=
  if (aφ.2.1 + bψ.2.1 + (s aφ.1 bψ.1).1) % 2 ^ (n - r) <
      (walkValInt d τ aφ.1 bψ.1 (2 * r)).toNat * 2 ^ (n - r - d)
  then 1 else 0

/-- Cyclic binary lift `f_ω : {0, 1}^n × {0, 1}^n → {0, 1}`. -/
def binaryLift (d r n : ℕ) (ω : Instance n r) (xy : State n) : ℝ :=
  binaryLiftCoords d r n ω.τ ω.s (ω.πA xy.1) (ω.πB xy.2)

lemma binaryLift_is_binary (d r n : ℕ) (ω : Instance n r) (xy : State n) :
    binaryLift d r n ω xy = 0 ∨ binaryLift d r n ω xy = 1 := by
  dsimp only [binaryLift, binaryLiftCoords]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma binaryLift_range (d r n : ℕ) (ω : Instance n r) (xy : State n) :
    0 ≤ binaryLift d r n ω xy ∧ binaryLift d r n ω xy ≤ 1 := by
  rcases binaryLift_is_binary d r n ω xy with h | h <;> rw [h] <;> norm_num

lemma sum_mod_lt_eq (F K c : ℕ) (hF : 0 < F) (hKF : K ≤ F) :
    ∑ z : Fin F, (if (c + z.1) % F < K then (1 : ℝ) else 0) = (K : ℝ) := by
  let shift : Fin F ≃ Fin F :=
    { toFun := fun z => ⟨(c + z.1) % F, Nat.mod_lt _ hF⟩
      invFun := fun u => ⟨(u.1 + (F - c % F)) % F, Nat.mod_lt _ hF⟩
      left_inv := fun z => by
        ext
        dsimp
        have hz : z.1 < F := z.2
        have hcm : c % F < F := Nat.mod_lt c hF
        have h1 : ((c + z.1) % F + (F - c % F)) % F = (c + z.1 + (F - c % F)) % F := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : c + z.1 + (F - c % F) = (c / F + 1) * F + z.1 := by
          have hdm := Nat.div_add_mod c F
          rw [Nat.add_mul, one_mul, mul_comm (c / F) F]
          omega
        rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hz]
      right_inv := fun u => by
        ext
        dsimp
        have hu : u.1 < F := u.2
        have hcm : c % F < F := Nat.mod_lt c hF
        have h1 : (c + (u.1 + (F - c % F)) % F) % F = (c + (u.1 + (F - c % F))) % F := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : c + (u.1 + (F - c % F)) = (c / F + 1) * F + u.1 := by
          have hdm := Nat.div_add_mod c F
          rw [Nat.add_mul, one_mul, mul_comm (c / F) F]
          omega
        rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu] }
  have hbij : ∑ z : Fin F, (if (c + z.1) % F < K then (1 : ℝ) else 0) =
      ∑ u : Fin F, (if u.1 < K then (1 : ℝ) else 0) :=
    Fintype.sum_equiv shift _ _ (fun z => rfl)
  rw [hbij, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter (fun u : Fin F => u.1 < K)).card = K := by
    have heq : Finset.univ.filter (fun u : Fin F => u.1 < K) =
        (Finset.range K).attach.image (fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) hKF⟩) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hu; exact ⟨u.1, hu, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact hk
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      ext
      exact congrArg Fin.val hab
  rw [hcard]

/-- Lemma 2(2) (Row Fiber Average): for every `x` with `a(x) = α` and every `β`,
    the average of `f_ω(x, y')` over Bob's fiber `B_β` is identically `V_{2r}(α, β)`. -/
lemma fiberB_sum_binaryLift (d r n : ℕ) (hd : 5 ≤ d) (hrd : r + d ≤ n)
    (ω : Instance n r) (x : BitString n) (β : SignVec r) :
    ∑ y ∈ Finset.univ.filter (fun y : BitString n => (ω.πB y).1 = β),
      binaryLift d r n ω (x, y) =
      (2 ^ (n - r) : ℝ) * walkVal d ω.τ (ω.πA x).1 β (2 * r) := by
  have hbij :
      ∑ y ∈ Finset.univ.filter (fun y : BitString n => (ω.πB y).1 = β),
        binaryLift d r n ω (x, y) =
      ∑ ψ : Fin (2 ^ (n - r)), binaryLift d r n ω (x, ω.πB.symm (β, ψ)) := by
    refine Finset.sum_bij (fun y _ => (ω.πB y).2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 : (ω.πB y₁).1 = β := (Finset.mem_filter.mp hy₁).2
      have h2 : (ω.πB y₂).1 = β := (Finset.mem_filter.mp hy₂).2
      apply ω.πB.injective
      exact Prod.ext (h1.trans h2.symm) heq
    · intro ψ _
      refine ⟨ω.πB.symm (β, ψ), ?_, ?_⟩
      · simp
      · simp
    · intro y hy
      have h1 : (ω.πB y).1 = β := (Finset.mem_filter.mp hy).2
      have heq : (β, (ω.πB y).2) = ω.πB y := Prod.ext h1.symm rfl
      rw [heq, ω.πB.symm_apply_apply]
  rw [hbij]
  have hform : ∀ ψ : Fin (2 ^ (n - r)),
      binaryLift d r n ω (x, ω.πB.symm (β, ψ)) =
      if (((ω.πA x).2.1 + (ω.s (ω.πA x).1 β).1) + ψ.1) % 2 ^ (n - r) <
          blockThresh d r n ω (ω.πA x).1 β
      then (1 : ℝ) else 0 := by
    intro ψ
    unfold binaryLift binaryLiftCoords blockThresh
    simp only [Equiv.apply_symm_apply]
    have hadd : (ω.πA x).2.1 + ψ.1 + (ω.s (ω.πA x).1 β).1 =
        ((ω.πA x).2.1 + (ω.s (ω.πA x).1 β).1) + ψ.1 := by omega
    rw [hadd]
  simp_rw [hform]
  rw [sum_mod_lt_eq (2 ^ (n - r)) (blockThresh d r n ω (ω.πA x).1 β) _
    (by positivity) (blockThresh_le d r n hd hrd ω (ω.πA x).1 β)]
  rw [← blockThresh_div_eq_walkVal d r n hd hrd ω (ω.πA x).1 β]
  have hF : ((2 ^ (n - r) : ℝ)) ≠ 0 := by positivity
  field_simp [hF]

/-- Lemma 2(2) (Column Fiber Average): for every `y` with `b(y) = β` and every `α`,
    the average of `f_ω(x', y)` over Alice's fiber `A_α` is identically `V_{2r}(α, β)`. -/
lemma fiberA_sum_binaryLift (d r n : ℕ) (hd : 5 ≤ d) (hrd : r + d ≤ n)
    (ω : Instance n r) (y : BitString n) (α : SignVec r) :
    ∑ x ∈ Finset.univ.filter (fun x : BitString n => (ω.πA x).1 = α),
      binaryLift d r n ω (x, y) =
      (2 ^ (n - r) : ℝ) * walkVal d ω.τ α (ω.πB y).1 (2 * r) := by
  have hbij :
      ∑ x ∈ Finset.univ.filter (fun x : BitString n => (ω.πA x).1 = α),
        binaryLift d r n ω (x, y) =
      ∑ φ : Fin (2 ^ (n - r)), binaryLift d r n ω (ω.πA.symm (α, φ), y) := by
    refine Finset.sum_bij (fun x _ => (ω.πA x).2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : (ω.πA x₁).1 = α := (Finset.mem_filter.mp hx₁).2
      have h2 : (ω.πA x₂).1 = α := (Finset.mem_filter.mp hx₂).2
      apply ω.πA.injective
      exact Prod.ext (h1.trans h2.symm) heq
    · intro φ _
      refine ⟨ω.πA.symm (α, φ), ?_, ?_⟩
      · simp
      · simp
    · intro x hx
      have h1 : (ω.πA x).1 = α := (Finset.mem_filter.mp hx).2
      have heq : (α, (ω.πA x).2) = ω.πA x := Prod.ext h1.symm rfl
      rw [heq, ω.πA.symm_apply_apply]
  rw [hbij]
  have hform : ∀ φ : Fin (2 ^ (n - r)),
      binaryLift d r n ω (ω.πA.symm (α, φ), y) =
      if (((ω.πB y).2.1 + (ω.s α (ω.πB y).1).1) + φ.1) % 2 ^ (n - r) <
          blockThresh d r n ω α (ω.πB y).1
      then (1 : ℝ) else 0 := by
    intro φ
    unfold binaryLift binaryLiftCoords blockThresh
    simp only [Equiv.apply_symm_apply]
    have hadd : φ.1 + (ω.πB y).2.1 + (ω.s α (ω.πB y).1).1 =
        ((ω.πB y).2.1 + (ω.s α (ω.πB y).1).1) + φ.1 := by omega
    rw [hadd]
  simp_rw [hform]
  rw [sum_mod_lt_eq (2 ^ (n - r)) (blockThresh d r n ω α (ω.πB y).1) _
    (by positivity) (blockThresh_le d r n hd hrd ω α (ω.πB y).1)]
  rw [← blockThresh_div_eq_walkVal d r n hd hrd ω α (ω.πB y).1]
  have hF : ((2 ^ (n - r) : ℝ)) ≠ 0 := by positivity
  field_simp [hF]

lemma card_fiberB (n r : ℕ) (ω : Instance n r) (β : SignVec r) :
    (Finset.univ.filter (fun y : BitString n => (ω.πB y).1 = β)).card = 2 ^ (n - r) := by
  have heq : Finset.univ.filter (fun y : BitString n => (ω.πB y).1 = β) =
      Finset.univ.image (fun ψ : Fin (2 ^ (n - r)) => ω.πB.symm (β, ψ)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      refine ⟨(ω.πB y).2, ?_⟩
      have : (β, (ω.πB y).2) = ω.πB y := Prod.ext hy.symm rfl
      rw [this, ω.πB.symm_apply_apply]
    · rintro ⟨ψ, rfl⟩; simp
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro ψ₁ ψ₂ h
    have := ω.πB.symm.injective h
    exact congrArg Prod.snd this

lemma card_fiberA (n r : ℕ) (ω : Instance n r) (α : SignVec r) :
    (Finset.univ.filter (fun x : BitString n => (ω.πA x).1 = α)).card = 2 ^ (n - r) := by
  have heq : Finset.univ.filter (fun x : BitString n => (ω.πA x).1 = α) =
      Finset.univ.image (fun φ : Fin (2 ^ (n - r)) => ω.πA.symm (α, φ)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨(ω.πA x).2, ?_⟩
      have : (α, (ω.πA x).2) = ω.πA x := Prod.ext hx.symm rfl
      rw [this, ω.πA.symm_apply_apply]
    · rintro ⟨φ, rfl⟩; simp
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro φ₁ φ₂ h
    have := ω.πA.symm.injective h
    exact congrArg Prod.snd this

/-! ## Section 4: Exact Ideal Bayesian Conversation on `f_ω` (Lemma 3) -/

/-- Flip a single coordinate `idx` of a sign vector `v : Fin r → Bool`. -/
def flipCoord {r : ℕ} (idx : Fin r) (v : SignVec r) : SignVec r :=
  fun i => if i = idx then !v i else v i

lemma flipCoord_invol {r : ℕ} (idx : Fin r) (v : SignVec r) :
    flipCoord idx (flipCoord idx v) = v := by
  ext i
  unfold flipCoord
  by_cases h : i = idx <;> simp [h]

lemma flipCoord_ne {r : ℕ} (idx i : Fin r) (h : i ≠ idx) (v : SignVec r) :
    flipCoord idx v i = v i := by
  simp [flipCoord, h]

lemma flipCoord_self {r : ℕ} (idx : Fin r) (v : SignVec r) :
    flipCoord idx v idx = !v idx := by
  simp [flipCoord]

/-- Equation (1) of Lemma 3: conditional expectation of `V_{2r}(α, β')` over all `β'`
    matching `β0` on indices `< j` equals `V_{2j+1}(α, β0)`. -/
lemma sum_walkValInt_over_beta (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool)
    (α β0 : SignVec r) (j : ℕ) (hj : j ≤ r) :
    let SB := Finset.univ.filter (fun β' : SignVec r => ∀ i : Fin r, i.1 < j → β' i = β0 i)
    ∑ β' ∈ SB, (walkValInt d τ α β' (2 * r) : ℝ) =
      (SB.card : ℝ) * (walkValInt d τ α β0 (min (2 * j + 1) (2 * r)) : ℝ) := by
  intro SB
  rcases eq_or_lt_of_le hj with rfl | hlt
  · have hmin : min (2 * j + 1) (2 * j) = 2 * j := by omega
    rw [hmin]
    have hSB : SB = {β0} := by
      ext β'
      simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; ext i; exact h i i.2
      · rintro rfl _ _; rfl
    rw [hSB]; simp
  · have hmin : min (2 * j + 1) (2 * r) = 2 * j + 1 := by omega
    rw [hmin]
    have hdecomp : ∀ β' ∈ SB,
        (walkValInt d τ α β' (2 * r) : ℝ) =
          (walkValInt d τ α β0 (2 * j + 1) : ℝ) +
          ∑ k ∈ Finset.Ico (2 * j + 1) (2 * r), (walkStepInt d τ α β' k : ℝ) := by
      intro β' hβ'
      have hβm := (Finset.mem_filter.mp hβ').2
      have h1 := walkValInt_eq_add_sum d τ α β' (2 * j + 1) (2 * r) (by omega)
      have h2 : walkValInt d τ α β' (2 * j + 1) = walkValInt d τ α β0 (2 * j + 1) :=
        walkValInt_congr_prefix d τ τ α α β' β0 (2 * j + 1)
          (fun _ _ => rfl)
          (fun i hi => hβm i (by omega))
          (fun hge => by omega)
      rw [h1, h2]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_comm]
    have hzero : ∑ k ∈ Finset.Ico (2 * j + 1) (2 * r),
        ∑ β' ∈ SB, (walkStepInt d τ α β' k : ℝ) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k hk
      have hk1 : 2 * j + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk2 : k < 2 * r := (Finset.mem_Ico.mp hk).2
      let idx : Fin r := ⟨(k - 1) / 2, by omega⟩
      refine sum_eq_zero_of_involution SB (flipCoord idx)
        (fun β' => (walkStepInt d τ α β' k : ℝ)) ?_ ?_ ?_
      · intro β' hβ'
        rw [Finset.mem_filter] at hβ' ⊢
        refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
        rw [flipCoord_ne idx i (by intro heq; have := congrArg Fin.val heq; simp [idx] at this; omega)]
        exact hβ'.2 i hi
      · intro β' _; exact flipCoord_invol idx β'
      · intro β' _
        have hact : stepActive d τ α (flipCoord idx β') k ↔ stepActive d τ α β' k :=
          stepActive_congr_prefix d τ τ α α (flipCoord idx β') β' k (by omega)
            (fun _ _ => rfl)
            (fun i hi => flipCoord_ne idx i (by intro heq; have := congrArg Fin.val heq; simp [idx] at this; omega) β')
        have hsign : walkSign τ α (flipCoord idx β') k = - walkSign τ α β' k := by
          unfold walkSign
          simp only [hk2, ↓reduceDIte]
          have hk0 : k ≠ 0 := by omega
          simp only [hk0, ↓reduceIte]
          split_ifs with hev hlast
          · have hidx : (⟨k / 2 - 1, by omega⟩ : Fin r) = idx := by ext; simp [idx]; omega
            rw [hidx, flipCoord_self, signVal_not]; ring
          · have hidx : (⟨r - 1, by omega⟩ : Fin r) = idx := by ext; simp [idx]; omega
            have hpref : prefixOf α (flipCoord idx β') = prefixOf α β' := by
              ext i
              · rfl
              · exact flipCoord_ne idx ⟨i.1, by omega⟩
                  (by intro heq; have := congrArg Fin.val heq; simp [idx] at this; omega) β'
            rw [hidx, flipCoord_self, signVal_not, hpref]; ring
          · have hidx : (⟨k / 2, by omega⟩ : Fin r) = idx := by ext; simp [idx]; omega
            rw [hidx, flipCoord_self, signVal_not]; ring
        have hstep : walkStepInt d τ α (flipCoord idx β') k = - walkStepInt d τ α β' k := by
          unfold walkStepInt
          by_cases ha : stepActive d τ α β' k
          · simp only [ha, hact.mpr ha, ↓reduceIte, hsign]
          · simp only [ha, show ¬ stepActive d τ α (flipCoord idx β') k from fun h => ha (hact.mp h),
              ↓reduceIte, neg_zero]
        exact_mod_cast hstep
    rw [hzero, add_zero]

/-- Equation (2) of Lemma 3: conditional expectation of `V_{2r}(α', β)` over all `α'`
    matching `α0` on indices `< j` equals `V_{2j}(α0, β)`. -/
lemma sum_walkValInt_over_alpha (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool)
    (α0 β : SignVec r) (j : ℕ) (hj : j ≤ r) :
    let SA := Finset.univ.filter (fun α' : SignVec r => ∀ i : Fin r, i.1 < j → α' i = α0 i)
    ∑ α' ∈ SA, (walkValInt d τ α' β (2 * r) : ℝ) =
      (SA.card : ℝ) * (walkValInt d τ α0 β (2 * j) : ℝ) := by
  intro SA
  have hdecomp : ∀ α' ∈ SA,
      (walkValInt d τ α' β (2 * r) : ℝ) =
        (walkValInt d τ α0 β (2 * j) : ℝ) +
        ∑ k ∈ Finset.Ico (2 * j) (2 * r), (walkStepInt d τ α' β k : ℝ) := by
    intro α' hα'
    have hαm := (Finset.mem_filter.mp hα').2
    have h1 := walkValInt_eq_add_sum d τ α' β (2 * j) (2 * r) (by omega)
    have h2 : walkValInt d τ α' β (2 * j) = walkValInt d τ α0 β (2 * j) :=
      walkValInt_congr_prefix d τ τ α' α0 β β (2 * j)
        (fun i hi => hαm i (by omega))
        (fun _ _ => rfl)
        (fun hge => by
          have hjr : j = r := by omega
          subst hjr
          have : α' = α0 := by ext i; exact hαm i i.2
          rw [this])
    rw [h1, h2]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_comm]
  have hzero : ∑ k ∈ Finset.Ico (2 * j) (2 * r),
      ∑ α' ∈ SA, (walkStepInt d τ α' β k : ℝ) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k hk
    have hk1 : 2 * j ≤ k := (Finset.mem_Ico.mp hk).1
    have hk2 : k < 2 * r := (Finset.mem_Ico.mp hk).2
    let idx : Fin r := ⟨k / 2, by omega⟩
    refine sum_eq_zero_of_involution SA (flipCoord idx)
      (fun α' => (walkStepInt d τ α' β k : ℝ)) ?_ ?_ ?_
    · intro α' hα'
      rw [Finset.mem_filter] at hα' ⊢
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      rw [flipCoord_ne idx i (by intro heq; have := congrArg Fin.val heq; simp [idx] at this; omega)]
      exact hα'.2 i hi
    · intro α' _; exact flipCoord_invol idx α'
    · intro α' _
      have hact : stepActive d τ (flipCoord idx α') β k ↔ stepActive d τ α' β k :=
        stepActive_congr_prefix d τ τ (flipCoord idx α') α' β β k (by omega)
          (fun i hi => flipCoord_ne idx i (by intro heq; have := congrArg Fin.val heq; simp [idx] at this; omega) α')
          (fun _ _ => rfl)
      have hsign : walkSign τ (flipCoord idx α') β k = - walkSign τ α' β k := by
        unfold walkSign
        simp only [hk2, ↓reduceDIte]
        split_ifs with h0 hev hlast
        · have hidx : (⟨0, by omega⟩ : Fin r) = idx := by ext; simp [idx]; omega
          rw [hidx, flipCoord_self, signVal_not]
        · have hidx : (⟨k / 2, by omega⟩ : Fin r) = idx := rfl
          rw [hidx, flipCoord_self, signVal_not]; ring
        · have hidx : (⟨r - 1, by omega⟩ : Fin r) = idx := by ext; simp [idx]; omega
          have hpref : prefixOf (flipCoord idx α') β = prefixOf α' β := by
            ext i
            · exact flipCoord_ne idx ⟨i.1, by omega⟩
                (by intro heq; have := congrArg Fin.val heq; simp [idx] at this; omega) α'
            · rfl
          rw [hidx, flipCoord_self, signVal_not, hpref]; ring
        · have hidx : (⟨k / 2, by omega⟩ : Fin r) = idx := rfl
          rw [hidx, flipCoord_self, signVal_not]; ring
      have hstep : walkStepInt d τ (flipCoord idx α') β k = - walkStepInt d τ α' β k := by
        unfold walkStepInt
        by_cases ha : stepActive d τ α' β k
        · simp only [ha, hact.mpr ha, ↓reduceIte, hsign]
        · simp only [ha, show ¬ stepActive d τ (flipCoord idx α') β k from fun h => ha (hact.mp h),
            ↓reduceIte, neg_zero]
      exact_mod_cast hstep
  rw [hzero, add_zero]

/-! ### Exact Posterior Means on Product Fiber Rectangles -/

/-- Compatible rectangle `R_m(α0, β0)` after `m` revealed active steps. -/
def compatA {n r : ℕ} (ω : Instance n r) (α0 : SignVec r) (m : ℕ) (x : BitString n) : Prop :=
  ∀ i : Fin r, i.1 < (m + 1) / 2 → (ω.πA x).1 i = α0 i

def compatB {n r : ℕ} (ω : Instance n r) (β0 : SignVec r) (m : ℕ) (y : BitString n) : Prop :=
  ∀ j : Fin r, j.1 < m / 2 → (ω.πB y).1 j = β0 j

def compatRect {n r : ℕ} (ω : Instance n r) (α0 β0 : SignVec r) (m : ℕ) (s : State n) : Prop :=
  compatA ω α0 m s.1 ∧ compatB ω β0 m s.2

instance {n r : ℕ} (ω : Instance n r) (α0 : SignVec r) (m : ℕ) (x : BitString n) :
    Decidable (compatA ω α0 m x) :=
  inferInstanceAs (Decidable (∀ i : Fin r, i.1 < (m + 1) / 2 → (ω.πA x).1 i = α0 i))

instance {n r : ℕ} (ω : Instance n r) (β0 : SignVec r) (m : ℕ) (y : BitString n) :
    Decidable (compatB ω β0 m y) :=
  inferInstanceAs (Decidable (∀ j : Fin r, j.1 < m / 2 → (ω.πB y).1 j = β0 j))

instance {n r : ℕ} (ω : Instance n r) (α0 β0 : SignVec r) (m : ℕ) (s : State n) :
    Decidable (compatRect ω α0 β0 m s) :=
  inferInstanceAs (Decidable (compatA ω α0 m s.1 ∧ compatB ω β0 m s.2))

/-- Alice's exact posterior mean when the joint weight is uniform (`c > 0`) on `compatRect m`. -/
lemma alicePostMean_on_compatRect (d r n : ℕ) (hd : 5 ≤ d) (hrd : r + d ≤ n)
    (ω : Instance n r) (α0 β0 : SignVec r) (m : ℕ) (hm : m ≤ 2 * r)
    (w : State n → ℝ) (c : ℝ) (hc : 0 < c)
    (hw : ∀ s', w s' = if compatRect ω α0 β0 m s' then c else 0)
    (x : BitString n) (hx : compatA ω α0 m x) :
    alicePostMean w (binaryLift d r n ω) x =
      walkVal d ω.τ (ω.πA x).1 β0 (min (2 * (m / 2) + 1) (2 * r)) := by
  unfold alicePostMean aliceDenom
  let SB := Finset.univ.filter (fun β' : SignVec r => ∀ j : Fin r, j.1 < m / 2 → β' j = β0 j)
  have hSB_pos : 0 < SB.card := Finset.card_pos.mpr ⟨β0, by simp [SB]⟩
  have hrow : ∀ y : BitString n, w (x, y) = if (ω.πB y).1 ∈ SB then c else 0 := by
    intro y
    rw [hw (x, y)]
    have hiff : compatRect ω α0 β0 m (x, y) ↔ (ω.πB y).1 ∈ SB := by
      simp [compatRect, compatB, hx, SB]
    simp [hiff]
  have hden : ∑ y : BitString n, w (x, y) = c * (SB.card : ℝ) * (2 ^ (n - r) : ℝ) := by
    simp_rw [hrow]
    rw [← Finset.sum_filter]
    have hpart :
        ∑ y ∈ Finset.univ.filter (fun y : BitString n => (ω.πB y).1 ∈ SB), c =
        ∑ β' ∈ SB, ∑ y ∈ Finset.univ.filter (fun y : BitString n => (ω.πB y).1 = β'), c := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext y
        simp
      · intro β₁ _ β₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
    rw [hpart]
    simp_rw [Finset.sum_const, card_fiberB, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  have hnum : ∑ y : BitString n, w (x, y) * binaryLift d r n ω (x, y) =
      c * (2 ^ (n - r) : ℝ) * (SB.card : ℝ) *
        walkVal d ω.τ (ω.πA x).1 β0 (min (2 * (m / 2) + 1) (2 * r)) := by
    have hterm : ∀ y : BitString n,
        w (x, y) * binaryLift d r n ω (x, y) =
        if (ω.πB y).1 ∈ SB then c * binaryLift d r n ω (x, y) else 0 := by
      intro y; rw [hrow]; split_ifs <;> ring
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hpart :
        ∑ y ∈ Finset.univ.filter (fun y : BitString n => (ω.πB y).1 ∈ SB),
          c * binaryLift d r n ω (x, y) =
        ∑ β' ∈ SB, ∑ y ∈ Finset.univ.filter (fun y : BitString n => (ω.πB y).1 = β'),
          c * binaryLift d r n ω (x, y) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext y; simp
      · intro β₁ _ β₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
    rw [hpart]
    have hinner : ∀ β' ∈ SB,
        ∑ y ∈ Finset.univ.filter (fun y : BitString n => (ω.πB y).1 = β'),
          c * binaryLift d r n ω (x, y) =
        c * ((2 ^ (n - r) : ℝ) * walkVal d ω.τ (ω.πA x).1 β' (2 * r)) := by
      intro β' _
      rw [← Finset.mul_sum, fiberB_sum_binaryLift d r n hd hrd ω x]
    rw [Finset.sum_congr rfl hinner]
    have hpull : ∑ β' ∈ SB, c * ((2 ^ (n - r) : ℝ) * walkVal d ω.τ (ω.πA x).1 β' (2 * r)) =
        c * (2 ^ (n - r) : ℝ) / (2 : ℝ) ^ d * ∑ β' ∈ SB, (walkValInt d ω.τ (ω.πA x).1 β' (2 * r) : ℝ) := by
      unfold walkVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun β' _ => by ring)
    have hsumB := sum_walkValInt_over_beta d ω.τ (ω.πA x).1 β0 (m / 2) (by omega)
    dsimp only at hsumB
    rw [hpull, hsumB]
    unfold walkVal
    ring
  rw [hnum, hden]
  have hcne : c ≠ 0 := hc.ne'
  have hSBne : (SB.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hSB_pos)
  have hFne : ((2 ^ (n - r) : ℝ)) ≠ 0 := by positivity
  field_simp [hcne, hSBne, hFne]

/-- Bob's exact posterior mean when the joint weight is uniform (`c > 0`) on `compatRect m`. -/
lemma bobPostMean_on_compatRect (d r n : ℕ) (hd : 5 ≤ d) (hrd : r + d ≤ n)
    (ω : Instance n r) (α0 β0 : SignVec r) (m : ℕ) (hm : m ≤ 2 * r)
    (w : State n → ℝ) (c : ℝ) (hc : 0 < c)
    (hw : ∀ s', w s' = if compatRect ω α0 β0 m s' then c else 0)
    (y : BitString n) (hy : compatB ω β0 m y) :
    bobPostMean w (binaryLift d r n ω) y =
      walkVal d ω.τ α0 (ω.πB y).1 (2 * ((m + 1) / 2)) := by
  unfold bobPostMean bobDenom
  let SA := Finset.univ.filter (fun α' : SignVec r => ∀ i : Fin r, i.1 < (m + 1) / 2 → α' i = α0 i)
  have hSA_pos : 0 < SA.card := Finset.card_pos.mpr ⟨α0, by simp [SA]⟩
  have hcol : ∀ x : BitString n, w (x, y) = if (ω.πA x).1 ∈ SA then c else 0 := by
    intro x
    rw [hw (x, y)]
    have hiff : compatRect ω α0 β0 m (x, y) ↔ (ω.πA x).1 ∈ SA := by
      simp [compatRect, compatA, hy, SA]
    simp [hiff]
  have hden : ∑ x : BitString n, w (x, y) = c * (SA.card : ℝ) * (2 ^ (n - r) : ℝ) := by
    simp_rw [hcol]
    rw [← Finset.sum_filter]
    have hpart :
        ∑ x ∈ Finset.univ.filter (fun x : BitString n => (ω.πA x).1 ∈ SA), c =
        ∑ α' ∈ SA, ∑ x ∈ Finset.univ.filter (fun x : BitString n => (ω.πA x).1 = α'), c := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext x; simp
      · intro α₁ _ α₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    rw [hpart]
    simp_rw [Finset.sum_const, card_fiberA, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  have hnum : ∑ x : BitString n, w (x, y) * binaryLift d r n ω (x, y) =
      c * (2 ^ (n - r) : ℝ) * (SA.card : ℝ) *
        walkVal d ω.τ α0 (ω.πB y).1 (2 * ((m + 1) / 2)) := by
    have hterm : ∀ x : BitString n,
        w (x, y) * binaryLift d r n ω (x, y) =
        if (ω.πA x).1 ∈ SA then c * binaryLift d r n ω (x, y) else 0 := by
      intro x; rw [hcol]; split_ifs <;> ring
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hpart :
        ∑ x ∈ Finset.univ.filter (fun x : BitString n => (ω.πA x).1 ∈ SA),
          c * binaryLift d r n ω (x, y) =
        ∑ α' ∈ SA, ∑ x ∈ Finset.univ.filter (fun x : BitString n => (ω.πA x).1 = α'),
          c * binaryLift d r n ω (x, y) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext x; simp
      · intro α₁ _ α₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    rw [hpart]
    have hinner : ∀ α' ∈ SA,
        ∑ x ∈ Finset.univ.filter (fun x : BitString n => (ω.πA x).1 = α'),
          c * binaryLift d r n ω (x, y) =
        c * ((2 ^ (n - r) : ℝ) * walkVal d ω.τ α' (ω.πB y).1 (2 * r)) := by
      intro α' _
      rw [← Finset.mul_sum, fiberA_sum_binaryLift d r n hd hrd ω y]
    rw [Finset.sum_congr rfl hinner]
    have hpull : ∑ α' ∈ SA, c * ((2 ^ (n - r) : ℝ) * walkVal d ω.τ α' (ω.πB y).1 (2 * r)) =
        c * (2 ^ (n - r) : ℝ) / (2 : ℝ) ^ d * ∑ α' ∈ SA, (walkValInt d ω.τ α' (ω.πB y).1 (2 * r) : ℝ) := by
      unfold walkVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun α' _ => by ring)
    have hsumA := sum_walkValInt_over_alpha d ω.τ α0 (ω.πB y).1 ((m + 1) / 2) (by omega)
    dsimp only at hsumA
    rw [hpull, hsumA]
    unfold walkVal
    ring
  rw [hnum, hden]
  have hcne : c ≠ 0 := hc.ne'
  have hSAne : (SA.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hSA_pos)
  have hFne : ((2 ^ (n - r) : ℝ)) ≠ 0 := by positivity
  field_simp [hcne, hSAne, hFne]

/-- Number of active steps revealed during the first `t` rounds (`min t k*` in Lemma 3). -/
def revealedCount (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
      if t < 2 * r ∧ stepActive d τ α β t then t + 1 else revealedCount d τ α β t

lemma revealedCount_le (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) :
    ∀ t, revealedCount d τ α β t ≤ t ∧ revealedCount d τ α β t ≤ 2 * r
  | 0 => ⟨le_rfl, Nat.zero_le _⟩
  | t + 1 => by
    unfold revealedCount
    split_ifs with h
    · exact ⟨le_rfl, by omega⟩
    · have ih := revealedCount_le d τ α β t
      exact ⟨by omega, ih.2⟩

lemma revealedCount_eq_self_of_active (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) :
    ∀ t, t ≤ 2 * r → stepActive d τ α β t → revealedCount d τ α β t = t
  | 0, _, _ => rfl
  | t + 1, ht, ha => by
    unfold revealedCount
    have hact : stepActive d τ α β t := stepActive_mono (Nat.le_succ t) ha
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, hact⟩ h)]

lemma revealedCount_frozen_not_active (d : ℕ) {r : ℕ} (τ : PrefixVec r → Bool) (α β : SignVec r) :
    ∀ t, ¬ (t < 2 * r ∧ stepActive d τ α β t) →
      revealedCount d τ α β t = 2 * r ∨ ¬ stepActive d τ α β (revealedCount d τ α β t)
  | 0, h => by
    unfold revealedCount
    by_cases hr : 0 < 2 * r
    · right; intro ha; exact h ⟨hr, ha⟩
    · left; omega
  | t + 1, h => by
    unfold revealedCount
    split_ifs with ht
    · by_cases h2r : t + 1 = 2 * r
      · left; exact h2r
      · right; intro ha; exact h ⟨by omega, ha⟩
    · exact revealedCount_frozen_not_active d τ α β t ht

/-- Core induction of Lemma 3: on any positive-probability noise sequence `ks`,
    the exact uncollapsed Bayesian posterior weight `jointWeight t · h_t` is identically
    uniform (`c > 0`) on `compatRect ω α0 β0 (revealedCount t)` and `0` outside. -/
lemma ideal_posterior_uniform_on_compatRect (p : SpecParams) (rr : RoundingRule p)
    {r n : ℕ} (hrd : r + stepExp p.ε ≤ n) (ω : Instance n r) (s0 : State n) :
    ∀ (t : ℕ) (ks : Fin t → Fin (2 * p.L + 1)),
      (∀ i : Fin t, 0 < triProb p.L (ks i)) →
      ∃ c : ℝ, 0 < c ∧
        ∀ s' : State n,
          jointWeight p rr (unifPrior n) (binaryLift (stepExp p.ε) r n ω) t s'
            (idealTranscript p rr (unifPrior n) (binaryLift (stepExp p.ε) r n ω) t s0 ks) =
          if compatRect ω (ω.πA s0.1).1 (ω.πB s0.2).1
              (revealedCount (stepExp p.ε) ω.τ (ω.πA s0.1).1 (ω.πB s0.2).1 t) s'
          then c else 0 := by
  set d := stepExp p.ε
  have hd5 : 5 ≤ d := five_le_stepExp p.ε p.hε_pos p.hε_lt_one
  set α0 := (ω.πA s0.1).1
  set β0 := (ω.πB s0.2).1
  set f := binaryLift d r n ω
  intro t
  induction t with
  | zero =>
    intro ks _
    refine ⟨unifPrior n s0, unifPrior_pos n s0, fun s' => ?_⟩
    have hcompat : compatRect ω α0 β0 0 s' := by
      simp [compatRect, compatA, compatB]
    simp [jointWeight, revealedCount, hcompat, unifPrior]
  | succ t ih =>
    intro ks hks
    let ks_prev : Fin t → Fin (2 * p.L + 1) := fun i => ks i.castSucc
    have hks_prev : ∀ i : Fin t, 0 < triProb p.L (ks_prev i) := fun i => hks i.castSucc
    obtain ⟨c, hc, hw0⟩ := ih ks_prev hks_prev
    set hprev := idealTranscript p rr (unifPrior n) f t s0 ks_prev
    set wprev : State n → ℝ := fun s' => jointWeight p rr (unifPrior n) f t s' hprev
    set pt := revealedCount d ω.τ α0 β0 t
    have hw : ∀ s' : State n, wprev s' = if compatRect ω α0 β0 pt s' then c else 0 := hw0
    have hpt_le : pt ≤ t ∧ pt ≤ 2 * r := revealedCount_le d ω.τ α0 β0 t
    have hs0_compat : compatRect ω α0 β0 pt s0 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    set μ0 := speakerPostMean wprev f t s0
    set m_t := reportMsg p rr μ0 (ks (Fin.last t))
    have hlast_pos : 0 < triProb p.L (ks (Fin.last t)) := hks (Fin.last t)
    have hLpos : 0 < msgLikelihood p rr μ0 m_t := msgLikelihood_pos_of_eq p rr μ0 _ hlast_pos
    have hnext_eq : ∀ s' : State n,
        jointWeight p rr (unifPrior n) f (t + 1) s'
          (idealTranscript p rr (unifPrior n) f (t + 1) s0 ks) =
        wprev s' * msgLikelihood p rr (speakerPostMean wprev f t s') m_t := by
      intro s'
      have hcast : (fun i : Fin t =>
          idealTranscript p rr (unifPrior n) f (t + 1) s0 ks i.castSucc) = hprev := by
        ext i; exact idealTranscript_castSucc p rr (unifPrior n) f t s0 ks i
      have hlast : idealTranscript p rr (unifPrior n) f (t + 1) s0 ks (Fin.last t) = m_t :=
        idealTranscript_last p rr (unifPrior n) f t s0 ks
      simp only [jointWeight, hcast, hlast]
      rfl
    by_cases hact : t < 2 * r ∧ stepActive d ω.τ α0 β0 t
    · -- Case A: step `t` is active; `pt = t` and `revealedCount (t+1) = t + 1`.
      have hpt_eq : pt = t := revealedCount_eq_self_of_active d ω.τ α0 β0 t (by omega) hact.2
      have hrev_next : revealedCount d ω.τ α0 β0 (t + 1) = t + 1 := by
        rw [revealedCount, ite_eq_left_iff]
        intro h; exact absurd hact h
      refine ⟨c * msgLikelihood p rr μ0 m_t, mul_pos hc hLpos, fun s' => ?_⟩
      rw [hnext_eq s', hrev_next]
      have hcenter := walkVal_inner_bounds p ω.τ α0 β0 t hact.2
      have hγ : 0 < stepGamma p.ε := by unfold stepGamma; positivity
      by_cases hprev_c : compatRect ω α0 β0 pt s'
      · have hw_s' : wprev s' = c := by rw [hw s', ite_eq_left_iff]; intro h; exact absurd hprev_c h
        rw [hw_s']
        by_cases heven : t % 2 = 0
        · -- Alice speaks: round `t = 2j`, reveals `α_j`
          have hμ_s' : speakerPostMean wprev f t s' = walkVal d ω.τ (ω.πA s'.1).1 β0 (t + 1) := by
            unfold speakerPostMean
            simp only [heven, ↓reduceIte]
            rw [alicePostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 wprev c hc hw s'.1 hprev_c.1]
            have : min (2 * (pt / 2) + 1) (2 * r) = t + 1 := by omega
            rw [this]
          have hμ_0 : μ0 = walkVal d ω.τ α0 β0 (t + 1) := by
            show speakerPostMean wprev f t s0 = _
            unfold speakerPostMean
            simp only [heven, ↓reduceIte]
            rw [alicePostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 wprev c hc hw s0.1 hs0_compat.1]
            have : min (2 * (pt / 2) + 1) (2 * r) = t + 1 := by omega
            rw [this]
          have hVt_s' : walkValInt d ω.τ (ω.πA s'.1).1 β0 t = walkValInt d ω.τ α0 β0 t :=
            walkValInt_congr_prefix d ω.τ ω.τ (ω.πA s'.1).1 α0 β0 β0 t
              (fun i hi => hprev_c.1 i (by omega)) (fun _ _ => rfl) (fun hge => by omega)
          have hact_s' : stepActive d ω.τ (ω.πA s'.1).1 β0 t :=
            (stepActive_congr_prefix d ω.τ ω.τ (ω.πA s'.1).1 α0 β0 β0 t (by omega)
              (fun i hi => hprev_c.1 i (by omega)) (fun _ _ => rfl)).mpr hact.2
          let jIdx : Fin r := ⟨t / 2, by omega⟩
          have hcompat_iff : compatRect ω α0 β0 (t + 1) s' ↔ (ω.πA s'.1).1 jIdx = α0 jIdx := by
            constructor
            · intro hc'; exact hc'.1 jIdx (by simp [jIdx]; omega)
            · intro hbit
              refine ⟨fun i hi => ?_, fun j hj => hprev_c.2 j (by omega)⟩
              by_cases hlt : i.1 < (pt + 1) / 2
              · exact hprev_c.1 i hlt
              · have : i = jIdx := by ext; simp [jIdx]; omega
                rw [this, hbit]
          by_cases hbit : (ω.πA s'.1).1 jIdx = α0 jIdx
          · have hsign_eq : walkSign ω.τ (ω.πA s'.1).1 β0 t = walkSign ω.τ α0 β0 t :=
              walkSign_congr_prefix ω.τ ω.τ (ω.πA s'.1).1 α0 β0 β0 t hact.1
                (fun i hi => (hcompat_iff.mpr hbit).1 i (by omega))
                (fun _ _ => rfl) (fun hlast => by omega)
            have hμ_eq : speakerPostMean wprev f t s' = μ0 := by
              rw [hμ_s', hμ_0]
              unfold walkVal
              rw [walkValInt_succ, walkValInt_succ, hVt_s', walkStepInt, walkStepInt]
              simp only [hact_s', hact.2, ↓reduceIte, hsign_eq]
            simp only [hcompat_iff.mpr hbit, ↓reduceIte, hμ_eq]
          · simp only [show ¬ compatRect ω α0 β0 (t + 1) s' from fun hc' => hbit (hcompat_iff.mp hc'), ↓reduceIte]
            have hbit_not : (ω.πA s'.1).1 jIdx = !α0 jIdx := by
              cases h1 : (ω.πA s'.1).1 jIdx <;> cases h2 : α0 jIdx <;> simp_all
            have hsign_neg : walkSign ω.τ (ω.πA s'.1).1 β0 t = - walkSign ω.τ α0 β0 t := by
              unfold walkSign
              simp only [hact.1, ↓reduceDIte]
              split_ifs with h0
              · have hji : (⟨0, by omega⟩ : Fin r) = jIdx := by ext; simp [jIdx]; omega
                rw [hji, hbit_not, signVal_not]
              · have hji : (⟨t / 2, by omega⟩ : Fin r) = jIdx := rfl
                rw [hji, hbit_not, signVal_not]; ring
            have hμ_s'_val : speakerPostMean wprev f t s' =
                walkVal d ω.τ α0 β0 t - (walkSign ω.τ α0 β0 t : ℝ) * stepGamma p.ε := by
              rw [hμ_s']
              unfold walkVal stepGamma
              rw [walkValInt_succ, hVt_s', walkStepInt]
              simp only [hact_s', ↓reduceIte, hsign_neg]
              push_cast; ring
            have hμ_0_val : μ0 =
                walkVal d ω.τ α0 β0 t + (walkSign ω.τ α0 β0 t : ℝ) * stepGamma p.ε := by
              rw [hμ_0]
              unfold walkVal stepGamma
              rw [walkValInt_succ, walkStepInt]
              simp only [hact.2, ↓reduceIte]
              push_cast; ring
            have hL0 : msgLikelihood p rr (speakerPostMean wprev f t s') m_t = 0 := by
              rcases walkSign_eq_one_or_neg_one ω.τ α0 β0 t hact.1 with hsgn | hsgn
              · rw [hμ_s'_val, hsgn]
                simp only [Int.cast_one, one_mul]
                apply msgLikelihood_zero_of_gt_center p rr (walkVal d ω.τ α0 β0 t) hcenter.1 hcenter.2
                have hm : m_t = reportMsg p rr (walkVal d ω.τ α0 β0 t + stepGamma p.ε) (ks (Fin.last t)) := by
                  simp [m_t, hμ_0_val, hsgn]
                rw [hm]
                exact reportMsg_gt_center p rr _ hcenter.1 hcenter.2 _ hlast_pos
              · rw [hμ_s'_val, hsgn]
                simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add]
                apply msgLikelihood_zero_of_lt_center p rr (walkVal d ω.τ α0 β0 t) hcenter.1 hcenter.2
                have hm : m_t = reportMsg p rr (walkVal d ω.τ α0 β0 t - stepGamma p.ε) (ks (Fin.last t)) := by
                  simp [m_t, hμ_0_val, hsgn, sub_eq_add_neg]
                rw [hm]
                exact reportMsg_lt_center p rr _ hcenter.1 hcenter.2 _ hlast_pos
            rw [hL0, mul_zero]
        · -- Bob speaks: round `t = 2j + 1`, reveals `β_j`
          have hμ_s' : speakerPostMean wprev f t s' = walkVal d ω.τ α0 (ω.πB s'.2).1 (t + 1) := by
            unfold speakerPostMean
            simp only [heven, ↓reduceIte]
            rw [bobPostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 wprev c hc hw s'.2 hprev_c.2]
            have : 2 * ((pt + 1) / 2) = t + 1 := by omega
            rw [this]
          have hμ_0 : μ0 = walkVal d ω.τ α0 β0 (t + 1) := by
            show speakerPostMean wprev f t s0 = _
            unfold speakerPostMean
            simp only [heven, ↓reduceIte]
            rw [bobPostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 wprev c hc hw s0.2 hs0_compat.2]
            have : 2 * ((pt + 1) / 2) = t + 1 := by omega
            rw [this]
          have hVt_s' : walkValInt d ω.τ α0 (ω.πB s'.2).1 t = walkValInt d ω.τ α0 β0 t :=
            walkValInt_congr_prefix d ω.τ ω.τ α0 α0 (ω.πB s'.2).1 β0 t
              (fun _ _ => rfl) (fun j hj => hprev_c.2 j (by omega)) (fun hge => by omega)
          have hact_s' : stepActive d ω.τ α0 (ω.πB s'.2).1 t :=
            (stepActive_congr_prefix d ω.τ ω.τ α0 α0 (ω.πB s'.2).1 β0 t (by omega)
              (fun _ _ => rfl) (fun j hj => hprev_c.2 j (by omega))).mpr hact.2
          let jIdx : Fin r := ⟨t / 2, by omega⟩
          have hcompat_iff : compatRect ω α0 β0 (t + 1) s' ↔ (ω.πB s'.2).1 jIdx = β0 jIdx := by
            constructor
            · intro hc'; exact hc'.2 jIdx (by simp [jIdx]; omega)
            · intro hbit
              refine ⟨fun i hi => hprev_c.1 i (by omega), fun j hj => ?_⟩
              by_cases hlt : j.1 < pt / 2
              · exact hprev_c.2 j hlt
              · have : j = jIdx := by ext; simp [jIdx]; omega
                rw [this, hbit]
          by_cases hbit : (ω.πB s'.2).1 jIdx = β0 jIdx
          · have hsign_eq : walkSign ω.τ α0 (ω.πB s'.2).1 t = walkSign ω.τ α0 β0 t :=
              walkSign_congr_prefix ω.τ ω.τ α0 α0 (ω.πB s'.2).1 β0 t hact.1
                (fun _ _ => rfl)
                (fun j hj => (hcompat_iff.mpr hbit).2 j (by omega))
                (fun hlast => by
                  have hpref : prefixOf α0 (ω.πB s'.2).1 = prefixOf α0 β0 := by
                    ext i
                    · rfl
                    · exact hprev_c.2 ⟨i.1, by omega⟩ (by dsimp; omega)
                  rw [hpref])
            have hμ_eq : speakerPostMean wprev f t s' = μ0 := by
              rw [hμ_s', hμ_0]
              unfold walkVal
              rw [walkValInt_succ, walkValInt_succ, hVt_s', walkStepInt, walkStepInt]
              simp only [hact_s', hact.2, ↓reduceIte, hsign_eq]
            simp only [hcompat_iff.mpr hbit, ↓reduceIte, hμ_eq]
          · simp only [show ¬ compatRect ω α0 β0 (t + 1) s' from fun hc' => hbit (hcompat_iff.mp hc'), ↓reduceIte]
            have hbit_not : (ω.πB s'.2).1 jIdx = !β0 jIdx := by
              cases h1 : (ω.πB s'.2).1 jIdx <;> cases h2 : β0 jIdx <;> simp_all
            have hsign_neg : walkSign ω.τ α0 (ω.πB s'.2).1 t = - walkSign ω.τ α0 β0 t := by
              unfold walkSign
              simp only [hact.1, ↓reduceDIte]
              have ht0 : t ≠ 0 := by omega
              simp only [ht0, heven, ↓reduceIte]
              split_ifs with hlast
              · have hji : (⟨r - 1, by omega⟩ : Fin r) = jIdx := by ext; simp [jIdx]; omega
                have hpref : prefixOf α0 (ω.πB s'.2).1 = prefixOf α0 β0 := by
                  ext i
                  · rfl
                  · exact hprev_c.2 ⟨i.1, by omega⟩ (by dsimp; omega)
                rw [hji, hbit_not, signVal_not, hpref]; ring
              · have hji : (⟨t / 2, by omega⟩ : Fin r) = jIdx := rfl
                rw [hji, hbit_not, signVal_not]; ring
            have hμ_s'_val : speakerPostMean wprev f t s' =
                walkVal d ω.τ α0 β0 t - (walkSign ω.τ α0 β0 t : ℝ) * stepGamma p.ε := by
              rw [hμ_s']
              unfold walkVal stepGamma
              rw [walkValInt_succ, hVt_s', walkStepInt]
              simp only [hact_s', ↓reduceIte, hsign_neg]
              push_cast; ring
            have hμ_0_val : μ0 =
                walkVal d ω.τ α0 β0 t + (walkSign ω.τ α0 β0 t : ℝ) * stepGamma p.ε := by
              rw [hμ_0]
              unfold walkVal stepGamma
              rw [walkValInt_succ, walkStepInt]
              simp only [hact.2, ↓reduceIte]
              push_cast; ring
            have hL0 : msgLikelihood p rr (speakerPostMean wprev f t s') m_t = 0 := by
              rcases walkSign_eq_one_or_neg_one ω.τ α0 β0 t hact.1 with hsgn | hsgn
              · rw [hμ_s'_val, hsgn]
                simp only [Int.cast_one, one_mul]
                apply msgLikelihood_zero_of_gt_center p rr (walkVal d ω.τ α0 β0 t) hcenter.1 hcenter.2
                have hm : m_t = reportMsg p rr (walkVal d ω.τ α0 β0 t + stepGamma p.ε) (ks (Fin.last t)) := by
                  simp [m_t, hμ_0_val, hsgn]
                rw [hm]
                exact reportMsg_gt_center p rr _ hcenter.1 hcenter.2 _ hlast_pos
              · rw [hμ_s'_val, hsgn]
                simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add]
                apply msgLikelihood_zero_of_lt_center p rr (walkVal d ω.τ α0 β0 t) hcenter.1 hcenter.2
                have hm : m_t = reportMsg p rr (walkVal d ω.τ α0 β0 t - stepGamma p.ε) (ks (Fin.last t)) := by
                  simp [m_t, hμ_0_val, hsgn, sub_eq_add_neg]
                rw [hm]
                exact reportMsg_lt_center p rr _ hcenter.1 hcenter.2 _ hlast_pos
            rw [hL0, mul_zero]
      · -- `s' ∉ compatRect pt` -> `wprev s' = 0` and `s' ∉ compatRect (t + 1)`
        have hnot_next : ¬ compatRect ω α0 β0 (t + 1) s' := by
          intro hc'
          exact hprev_c ⟨fun i hi => hc'.1 i (by omega), fun j hj => hc'.2 j (by omega)⟩
        rw [hw s']
        simp only [hprev_c, hnot_next, ↓reduceIte, zero_mul]
    · -- Case B: step `t` is frozen (`t ≥ 2r` or `¬ stepActive t`); `revealedCount (t+1) = pt`.
      have hrev_next : revealedCount d ω.τ α0 β0 (t + 1) = pt := by
        unfold revealedCount; simp only [hact, ↓reduceIte]; rfl
      have hfrozen : pt = 2 * r ∨ ¬ stepActive d ω.τ α0 β0 pt :=
        revealedCount_frozen_not_active d ω.τ α0 β0 t hact
      refine ⟨c * msgLikelihood p rr μ0 m_t, mul_pos hc hLpos, fun s' => ?_⟩
      rw [hnext_eq s', hrev_next]
      by_cases hprev_c : compatRect ω α0 β0 pt s'
      · have hw_s' : wprev s' = c := by rw [hw s']; simp only [hprev_c, ↓reduceIte]
        rw [hw_s']
        simp only [hprev_c, ↓reduceIte]
        have hconst_val : ∀ (α' β' : SignVec r),
            (∀ i : Fin r, i.1 < (pt + 1) / 2 → α' i = α0 i) →
            (∀ j : Fin r, j.1 < pt / 2 → β' j = β0 j) →
            ∀ k : ℕ, pt ≤ k → walkValInt d ω.τ α' β' k = walkValInt d ω.τ α0 β0 pt := by
          intro α' β' hα' hβ' k hk
          rcases hfrozen with h2r | hna
          · have hαeq : α' = α0 := by ext i; exact hα' i (by omega)
            have hβeq : β' = β0 := by ext j; exact hβ' j (by omega)
            rw [hαeq, hβeq, h2r]
            exact walkValInt_const_after_two_r d ω.τ α0 β0 k (by omega)
          · have hna' : ¬ stepActive d ω.τ α' β' pt := by
              intro ha'
              exact hna ((stepActive_congr_prefix d ω.τ ω.τ α' α0 β' β0 pt hpt_le.2
                (fun i hi => hα' i (by omega))
                (fun j hj => hβ' j (by omega))).mp ha')
            rw [walkValInt_const_of_not_active ω.τ α' β' hna' k hk]
            exact walkValInt_congr_prefix d ω.τ ω.τ α' α0 β' β0 pt hα' hβ' (fun hge => by
              have hαeq : α' = α0 := by ext i; exact hα' i (by omega)
              have hβeq : β' = β0 := by ext j; exact hβ' j (by omega)
              rw [hαeq, hβeq])
        have hμ_eq : speakerPostMean wprev f t s' = μ0 := by
          show speakerPostMean wprev f t s' = speakerPostMean wprev f t s0
          unfold speakerPostMean
          by_cases heven : t % 2 = 0
          · simp only [heven, ↓reduceIte]
            rw [alicePostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 wprev c hc hw s'.1 hprev_c.1,
                alicePostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 wprev c hc hw s0.1 hs0_compat.1]
            unfold walkVal
            have h1 := hconst_val (ω.πA s'.1).1 β0 hprev_c.1 (fun _ _ => rfl) (min (2 * (pt / 2) + 1) (2 * r)) (by omega)
            have h2 := hconst_val (ω.πA s0.1).1 β0 (fun _ _ => rfl) (fun _ _ => rfl) (min (2 * (pt / 2) + 1) (2 * r)) (by omega)
            rw [h1, h2]
          · simp only [heven, ↓reduceIte]
            rw [bobPostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 wprev c hc hw s'.2 hprev_c.2,
                bobPostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 wprev c hc hw s0.2 hs0_compat.2]
            unfold walkVal
            have h1 := hconst_val α0 (ω.πB s'.2).1 (fun _ _ => rfl) hprev_c.2 (2 * ((pt + 1) / 2)) (by omega)
            have h2 := hconst_val α0 (ω.πB s0.2).1 (fun _ _ => rfl) (fun _ _ => rfl) (2 * ((pt + 1) / 2)) (by omega)
            rw [h1, h2]
        rw [hμ_eq]
      · rw [hw s']
        simp only [hprev_c, ↓reduceIte, zero_mul]

/-- Lemma 3(1) & 3(2): Exact speaker posterior means at every round `t`, and exact zero-disagreement
    agreement immediately after round `2r` and at every subsequent round `t ≥ 2r`. -/
theorem fe194_ideal_agreement_on_hard_family (p : SpecParams) (rr : RoundingRule p)
    {r n : ℕ} (hrd : r + stepExp p.ε ≤ n) (ω : Instance n r) (s0 : State n) :
    let d := stepExp p.ε
    let f := binaryLift d r n ω
    let α0 := (ω.πA s0.1).1
    let β0 := (ω.πB s0.2).1
    (∀ s, f s = 0 ∨ f s = 1) ∧
    (∀ (t : ℕ) (ks : Fin t → Fin (2 * p.L + 1)),
      (∀ i, 0 < triProb p.L (ks i)) →
      let w_t := fun s' => jointWeight p rr (unifPrior n) f t s'
        (idealTranscript p rr (unifPrior n) f t s0 ks)
      speakerPostMean w_t f t s0 = walkVal d ω.τ α0 β0 (min (t + 1) (2 * r)) ∧
      (2 * r ≤ t →
        alicePostMean w_t f s0.1 = walkVal d ω.τ α0 β0 (2 * r) ∧
        bobPostMean w_t f s0.2 = walkVal d ω.τ α0 β0 (2 * r))) := by
  set d := stepExp p.ε
  have hd5 : 5 ≤ d := five_le_stepExp p.ε p.hε_pos p.hε_lt_one
  refine ⟨binaryLift_is_binary d r n ω, ?_⟩
  intro t ks hks
  obtain ⟨c, hc, hw⟩ := ideal_posterior_uniform_on_compatRect p rr hrd ω s0 t ks hks
  set α0 := (ω.πA s0.1).1
  set β0 := (ω.πB s0.2).1
  set f := binaryLift d r n ω
  set w_t : State n → ℝ := fun s' => jointWeight p rr (unifPrior n) f t s'
    (idealTranscript p rr (unifPrior n) f t s0 ks)
  set pt := revealedCount d ω.τ α0 β0 t
  have hpt_le : pt ≤ t ∧ pt ≤ 2 * r := revealedCount_le d ω.τ α0 β0 t
  have hs0 : compatRect ω α0 β0 pt s0 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hval_const : ∀ k : ℕ, pt ≤ k →
      ¬ (t < 2 * r ∧ stepActive d ω.τ α0 β0 t) →
      walkValInt d ω.τ α0 β0 k = walkValInt d ω.τ α0 β0 pt := by
    intro k hk hna
    have hfr : pt = 2 * r ∨ ¬ stepActive d ω.τ α0 β0 pt :=
      revealedCount_frozen_not_active d ω.τ α0 β0 t hna
    rcases hfr with h2r | hnot
    · rw [h2r]; exact walkValInt_const_after_two_r d ω.τ α0 β0 k (by omega)
    · exact walkValInt_const_of_not_active ω.τ α0 β0 hnot k hk
  constructor
  · unfold speakerPostMean
    by_cases hact : t < 2 * r ∧ stepActive d ω.τ α0 β0 t
    · have hpt_eq : pt = t := revealedCount_eq_self_of_active d ω.τ α0 β0 t (by omega) hact.2
      by_cases heven : t % 2 = 0
      · simp only [heven, ↓reduceIte]
        rw [alicePostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 w_t c hc hw s0.1 hs0.1]
        have : min (2 * (pt / 2) + 1) (2 * r) = min (t + 1) (2 * r) := by omega
        rw [this]
      · simp only [heven, ↓reduceIte]
        rw [bobPostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 w_t c hc hw s0.2 hs0.2]
        have : 2 * ((pt + 1) / 2) = min (t + 1) (2 * r) := by omega
        rw [this]
    · by_cases heven : t % 2 = 0
      · simp only [heven, ↓reduceIte]
        rw [alicePostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 w_t c hc hw s0.1 hs0.1]
        unfold walkVal
        have h1 := hval_const (min (2 * (pt / 2) + 1) (2 * r)) (by omega) hact
        have h2 := hval_const (min (t + 1) (2 * r)) (by omega) hact
        rw [h1, h2]
      · simp only [heven, ↓reduceIte]
        rw [bobPostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 w_t c hc hw s0.2 hs0.2]
        unfold walkVal
        have h1 := hval_const (2 * ((pt + 1) / 2)) (by omega) hact
        have h2 := hval_const (min (t + 1) (2 * r)) (by omega) hact
        rw [h1, h2]
  · intro ht2r
    have hna : ¬ (t < 2 * r ∧ stepActive d ω.τ α0 β0 t) := by omega
    constructor
    · rw [alicePostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 w_t c hc hw s0.1 hs0.1]
      unfold walkVal
      have h1 := hval_const (min (2 * (pt / 2) + 1) (2 * r)) (by omega) hna
      have h2 := hval_const (2 * r) hpt_le.2 hna
      rw [h1, h2]
    · rw [bobPostMean_on_compatRect d r n hd5 hrd ω α0 β0 pt hpt_le.2 w_t c hc hw s0.2 hs0.2]
      unfold walkVal
      have h1 := hval_const (2 * ((pt + 1) / 2)) (by omega) hna
      have h2 := hval_const (2 * r) hpt_le.2 hna
      rw [h1, h2]

/-- Referee's sign-agreement correctness event `E_ok(ω, x, y, m_{1:T})` at round `2r` (0-indexed `2r - 1`). -/
def okEvent (d r n T : ℕ) (h2r : 2 * r ≤ T) (hr : 1 ≤ r)
    (ω : Instance n r) (s : State n) (m : Fin T → ℝ) : Prop :=
  let α := (ω.πA s.1).1
  let β := (ω.πB s.2).1
  let m2r := m ⟨2 * r - 1, by omega⟩
  let vPrev := walkVal d ω.τ α β (2 * r - 1)
  ¬ gAlive d r α β ∨
    (walkSign ω.τ α β (2 * r - 1) = 1 ∧ vPrev < m2r) ∨
    (walkSign ω.τ α β (2 * r - 1) = -1 ∧ m2r < vPrev)

/-- Lemma 3(3): On the ideal §4 conversation, `okEvent` holds for EVERY positive-probability
    noise sequence `ks` (hence with probability `1`). -/
lemma ideal_okEvent_of_pos (p : SpecParams) (rr : RoundingRule p)
    {r n T : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ T) (hrd : r + stepExp p.ε ≤ n)
    (ω : Instance n r) (s0 : State n) (ks : Fin T → Fin (2 * p.L + 1))
    (hks : ∀ i : Fin T, 0 < triProb p.L (ks i)) :
    okEvent (stepExp p.ε) r n T h2r hr ω s0
      (idealTranscript p rr (unifPrior n) (binaryLift (stepExp p.ε) r n ω) T s0 ks) := by
  set d := stepExp p.ε
  set α0 := (ω.πA s0.1).1
  set β0 := (ω.πB s0.2).1
  set f := binaryLift d r n ω
  unfold okEvent
  by_cases hal : gAlive d r α0 β0
  · right
    have hact : stepActive d ω.τ α0 β0 (2 * r - 1) := (gAlive_iff_stepActive d r ω.τ α0 β0).mp hal
    have hcenter := walkVal_inner_bounds p ω.τ α0 β0 (2 * r - 1) hact
    let ks2r : Fin (2 * r) → Fin (2 * p.L + 1) := fun j => ks ⟨j.1, lt_of_lt_of_le j.2 h2r⟩
    have hm_take : idealTranscript p rr (unifPrior n) f T s0 ks ⟨2 * r - 1, by omega⟩ =
        idealTranscript p rr (unifPrior n) f (2 * r) s0 ks2r ⟨2 * r - 1, by omega⟩ :=
      idealTranscript_take p rr (unifPrior n) f T (2 * r) h2r s0 ks ⟨2 * r - 1, by omega⟩
    have h2r_eq : 2 * r = (2 * r - 1) + 1 := by omega
    let ks_prev : Fin (2 * r - 1) → Fin (2 * p.L + 1) :=
      fun j => ks ⟨j.1, by omega⟩
    have hks_prev : ∀ j : Fin (2 * r - 1), 0 < triProb p.L (ks_prev j) := fun j => hks _
    have hμ_prev :
        speakerPostMean
          (fun s' => jointWeight p rr (unifPrior n) f (2 * r - 1) s'
            (idealTranscript p rr (unifPrior n) f (2 * r - 1) s0 ks_prev))
          f (2 * r - 1) s0 = walkVal d ω.τ α0 β0 (2 * r) := by
      have hagree := (fe194_ideal_agreement_on_hard_family p rr hrd ω s0).2 (2 * r - 1) ks_prev hks_prev
      have hmin : min ((2 * r - 1) + 1) (2 * r) = 2 * r := by omega
      simpa [hmin] using hagree.1
    have hm_eq : idealTranscript p rr (unifPrior n) f T s0 ks ⟨2 * r - 1, by omega⟩ =
        reportMsg p rr (walkVal d ω.τ α0 β0 (2 * r)) (ks ⟨2 * r - 1, by omega⟩) := by
      have h1 := idealTranscript_take p rr (unifPrior n) f T ((2 * r - 1) + 1) (by omega) s0 ks
        (Fin.last (2 * r - 1))
      have h2 := idealTranscript_last p rr (unifPrior n) f (2 * r - 1) s0
        (fun j : Fin ((2 * r - 1) + 1) => ks ⟨j.1, by omega⟩)
      have h3 : (fun j : Fin (2 * r - 1) => ks ⟨j.castSucc.1, by omega⟩) = ks_prev := rfl
      rw [h3, hμ_prev] at h2
      simpa [Fin.last] using h1.trans h2
    rw [hm_eq]
    have hval_step : walkVal d ω.τ α0 β0 (2 * r) =
        walkVal d ω.τ α0 β0 (2 * r - 1) + (walkSign ω.τ α0 β0 (2 * r - 1) : ℝ) * stepGamma p.ε := by
      unfold walkVal stepGamma
      have hsucc : walkValInt d ω.τ α0 β0 (2 * r) =
          walkValInt d ω.τ α0 β0 (2 * r - 1) + walkSign ω.τ α0 β0 (2 * r - 1) := by
        conv_lhs => rw [h2r_eq]
        rw [walkValInt_succ, walkStepInt, ite_eq_left_iff.mpr (fun h => absurd hact h)]
      rw [hsucc]
      push_cast; ring
    rw [hval_step]
    rcases walkSign_eq_one_or_neg_one ω.τ α0 β0 (2 * r - 1) (by omega) with hsgn | hsgn
    · left
      refine ⟨hsgn, ?_⟩
      rw [hsgn]; simp only [Int.cast_one, one_mul]
      exact reportMsg_gt_center p rr _ hcenter.1 hcenter.2 _ (hks _)
    · right
      refine ⟨hsgn, ?_⟩
      rw [hsgn]; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg]
      exact reportMsg_lt_center p rr _ hcenter.1 hcenter.2 _ (hks _)
  · exact Or.inl hal

/-- Consequently, under the ideal §4 conversation on `f_ω`, `Pr[¬ okEvent] = 0`. -/
lemma ideal_prob_not_okEvent_eq_zero (p : SpecParams) (rr : RoundingRule p)
    {r n T : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ T) (hrd : r + stepExp p.ε ≤ n)
    (ω : Instance n r) :
    open Classical in
    ∑ sk ∈ Finset.univ.filter (fun sk : State n × (Fin T → Fin (2 * p.L + 1)) =>
      ¬ okEvent (stepExp p.ε) r n T h2r hr ω sk.1
        (idealTranscript p rr (unifPrior n) (binaryLift (stepExp p.ε) r n ω) T sk.1 sk.2)),
      idealWeight p (unifPrior n) T sk = 0 := by
  classical
  refine Finset.sum_eq_zero ?_
  intro sk hsk
  have hnot := (Finset.mem_filter.mp hsk).2
  by_contra hne
  have hpos : 0 < idealWeight p (unifPrior n) T sk :=
    lt_of_le_of_ne (idealWeight_nonneg p (unifPrior n) (unifPrior_nonneg n) T sk) (Ne.symm hne)
  have hks_pos : ∀ i : Fin T, 0 < triProb p.L (sk.2 i) := by
    intro i
    by_contra hi
    have hi0 : triProb p.L (sk.2 i) = 0 :=
      le_antisymm (le_of_not_gt hi) (triProb_nonneg p.L (sk.2 i))
    have hprod0 : ∏ t : Fin T, triProb p.L (sk.2 t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi0
    unfold idealWeight at hpos
    rw [hprod0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact hnot (ideal_okEvent_of_pos p rr hr h2r hrd ω sk.1 sk.2 hks_pos)

/-! ## Section 5: Exponential Martingale Maximal Exit Bound (Lemma 4) -/

/-- Real-valued Rademacher step (`true ↦ +1`, `false ↦ -1`). -/
def signR (b : Bool) : ℝ := if b then 1 else -1

/-- Event that a simple random walk starting at `s` hits `≥ a` within `m` steps. -/
def hitUp : ∀ m : ℕ, ℝ → ℝ → (Fin m → Bool) → Prop
  | 0, s, a, _ => a ≤ s
  | m + 1, s, a, W => a ≤ s ∨ hitUp m (s + signR (W 0)) a (fun i => W i.succ)

/-- Stopped exponential supermartingale `Y_σ` for parameter `θ` and threshold `a`. -/
noncomputable def stoppedExp (θ a : ℝ) : ∀ m : ℕ, ℝ → (Fin m → Bool) → ℝ
  | 0, s, _ => Real.exp (θ * s)
  | m + 1, s, W =>
      if a ≤ s then Real.exp (θ * s)
      else Real.exp (-(θ ^ 2 / 2)) * stoppedExp θ a m (s + signR (W 0)) (fun i => W i.succ)

lemma stoppedExp_nonneg (θ a : ℝ) :
    ∀ (m : ℕ) (s : ℝ) (W : Fin m → Bool), 0 ≤ stoppedExp θ a m s W
  | 0, s, _ => (Real.exp_pos _).le
  | m + 1, s, W => by
    unfold stoppedExp
    split_ifs
    · exact (Real.exp_pos _).le
    · exact mul_nonneg (Real.exp_pos _).le (stoppedExp_nonneg θ a m _ _)

/-- Optional stopping supermartingale bound: `E[Y_σ] ≤ exp(θ s)`. -/
lemma sum_stoppedExp_le (θ a : ℝ) (hθ : 0 ≤ θ) :
    ∀ (m : ℕ) (s : ℝ),
      ∑ W : Fin m → Bool, stoppedExp θ a m s W ≤ (2 : ℝ) ^ m * Real.exp (θ * s)
  | 0, s => by
    have huniq : Fintype.card (Fin 0 → Bool) = 1 := by simp
    simp [stoppedExp]
  | m + 1, s => by
    by_cases hs : a ≤ s
    · have hterm : ∀ W : Fin (m + 1) → Bool, stoppedExp θ a (m + 1) s W = Real.exp (θ * s) := by
        intro W; simp [stoppedExp, hs]
      simp_rw [hterm]
      simp [Finset.sum_const, nsmul_eq_mul]
    · let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun W => (W 0, fun i => W i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun W => by
            ext i
            refine Fin.cases ?_ ?_ i
            · rfl
            · intro j; rfl
          right_inv := fun p => by
            ext
            · rfl
            · rfl }
      have hsplit : ∑ W : Fin (m + 1) → Bool, stoppedExp θ a (m + 1) s W =
          Real.exp (-(θ ^ 2 / 2)) *
            ((∑ W' : Fin m → Bool, stoppedExp θ a m (s + 1) W') +
             (∑ W' : Fin m → Bool, stoppedExp θ a m (s - 1) W')) := by
        have h1 : ∑ W : Fin (m + 1) → Bool, stoppedExp θ a (m + 1) s W =
            ∑ p : Bool × (Fin m → Bool), stoppedExp θ a (m + 1) s (e.symm p) :=
          Fintype.sum_equiv e _ _ (fun W => by simp)
        rw [h1, Fintype.sum_prod_type, Fintype.sum_bool]
        have htrue : ∀ W' : Fin m → Bool,
            stoppedExp θ a (m + 1) s (e.symm (true, W')) =
              Real.exp (-(θ ^ 2 / 2)) * stoppedExp θ a m (s + 1) W' := by
          intro W'
          simp only [stoppedExp, hs, ↓reduceIte, e, Equiv.coe_fn_symm_mk, Fin.cons_zero,
            Fin.cons_succ, signR]
        have hfalse : ∀ W' : Fin m → Bool,
            stoppedExp θ a (m + 1) s (e.symm (false, W')) =
              Real.exp (-(θ ^ 2 / 2)) * stoppedExp θ a m (s - 1) W' := by
          intro W'
          simp only [stoppedExp, hs, ↓reduceIte, e, Equiv.coe_fn_symm_mk, Fin.cons_zero,
            Fin.cons_succ, signR, Bool.false_eq_true, sub_eq_add_neg]
        simp_rw [htrue, hfalse, ← Finset.mul_sum, ← mul_add]
      rw [hsplit]
      have ih1 := sum_stoppedExp_le θ a hθ m (s + 1)
      have ih2 := sum_stoppedExp_le θ a hθ m (s - 1)
      have hsum : (∑ W' : Fin m → Bool, stoppedExp θ a m (s + 1) W') +
          (∑ W' : Fin m → Bool, stoppedExp θ a m (s - 1) W') ≤
          (2 : ℝ) ^ m * (Real.exp (θ * (s + 1)) + Real.exp (θ * (s - 1))) := by
        linarith
      have hcosh := cosh_avg_le_exp_half_sq θ hθ
      have hkey : Real.exp (-(θ ^ 2 / 2)) * (Real.exp (θ * (s + 1)) + Real.exp (θ * (s - 1))) ≤
          2 * Real.exp (θ * s) := by
        have hfac : Real.exp (θ * (s + 1)) + Real.exp (θ * (s - 1)) =
            2 * Real.exp (θ * s) * ((Real.exp θ + Real.exp (-θ)) / 2) := by
          have h1 : θ * (s + 1) = θ * s + θ := by ring
          have h2 : θ * (s - 1) = θ * s + (-θ) := by ring
          rw [h1, h2, Real.exp_add, Real.exp_add]
          ring
        rw [hfac]
        have hle : Real.exp (-(θ ^ 2 / 2)) * ((Real.exp θ + Real.exp (-θ)) / 2) ≤ 1 := by
          have hmul := mul_le_mul_of_nonneg_left hcosh (Real.exp_pos (-(θ ^ 2 / 2))).le
          rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        calc Real.exp (-(θ ^ 2 / 2)) * (2 * Real.exp (θ * s) * ((Real.exp θ + Real.exp (-θ)) / 2))
            = (2 * Real.exp (θ * s)) * (Real.exp (-(θ ^ 2 / 2)) * ((Real.exp θ + Real.exp (-θ)) / 2)) := by ring
          _ ≤ (2 * Real.exp (θ * s)) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 2 * Real.exp (θ * s) := mul_one _
      calc Real.exp (-(θ ^ 2 / 2)) *
              ((∑ W' : Fin m → Bool, stoppedExp θ a m (s + 1) W') +
               (∑ W' : Fin m → Bool, stoppedExp θ a m (s - 1) W'))
          ≤ Real.exp (-(θ ^ 2 / 2)) *
              ((2 : ℝ) ^ m * (Real.exp (θ * (s + 1)) + Real.exp (θ * (s - 1)))) :=
            mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
        _ = (2 : ℝ) ^ m * (Real.exp (-(θ ^ 2 / 2)) *
              (Real.exp (θ * (s + 1)) + Real.exp (θ * (s - 1)))) := by ring
        _ ≤ (2 : ℝ) ^ m * (2 * Real.exp (θ * s)) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = (2 : ℝ) ^ (m + 1) * Real.exp (θ * s) := by rw [pow_succ]; ring

lemma hitUp_imp_stoppedExp_ge (θ a : ℝ) (hθ : 0 ≤ θ) :
    ∀ (m : ℕ) (s : ℝ) (W : Fin m → Bool),
      hitUp m s a W → Real.exp (θ * a - (m : ℝ) * (θ ^ 2 / 2)) ≤ stoppedExp θ a m s W
  | 0, s, W, hhit => by
    simp only [hitUp] at hhit
    simp only [stoppedExp, Nat.cast_zero, zero_mul, sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhit hθ)
  | m + 1, s, W, hhit => by
    unfold stoppedExp
    by_cases hs : a ≤ s
    · simp only [hs, ↓reduceIte]
      apply Real.exp_le_exp.mpr
      have h1 : θ * a ≤ θ * s := mul_le_mul_of_nonneg_left hs hθ
      have h2 : 0 ≤ ((m + 1 : ℕ) : ℝ) * (θ ^ 2 / 2) := by positivity
      linarith
    · simp only [hs, ↓reduceIte]
      have hnext : hitUp m (s + signR (W 0)) a (fun i => W i.succ) := by
        simp only [hitUp] at hhit
        exact hhit.resolve_left hs
      have ih := hitUp_imp_stoppedExp_ge θ a hθ m (s + signR (W 0)) (fun i => W i.succ) hnext
      calc Real.exp (θ * a - ((m + 1 : ℕ) : ℝ) * (θ ^ 2 / 2))
          = Real.exp (-(θ ^ 2 / 2)) * Real.exp (θ * a - (m : ℝ) * (θ ^ 2 / 2)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (-(θ ^ 2 / 2)) * stoppedExp θ a m (s + signR (W 0)) (fun i => W i.succ) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

/-- Exponential-martingale maximal inequality for one-sided hitting `hitUp m 0 a`. -/
lemma rw_hitUp_card_le (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (ha : 0 < a) :
    open Classical in
    ((Finset.univ.filter (fun W : Fin m → Bool => hitUp m 0 a W)).card : ℝ) ≤
      (2 : ℝ) ^ m * Real.exp (-(a ^ 2 / (2 * (m : ℝ)))) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := a / (m : ℝ)
  have hθ : 0 ≤ θ := by positivity
  have hexp_eq : θ * a - (m : ℝ) * (θ ^ 2 / 2) = a ^ 2 / (2 * (m : ℝ)) := by
    unfold θ; field_simp [hm_pos.ne']; ring
  let S := Finset.univ.filter (fun W : Fin m → Bool => hitUp m 0 a W)
  have hmarkov : (S.card : ℝ) * Real.exp (a ^ 2 / (2 * (m : ℝ))) ≤ (2 : ℝ) ^ m := by
    calc (S.card : ℝ) * Real.exp (a ^ 2 / (2 * (m : ℝ)))
        = ∑ _W ∈ S, Real.exp (θ * a - (m : ℝ) * (θ ^ 2 / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hexp_eq]
      _ ≤ ∑ W ∈ S, stoppedExp θ a m 0 W :=
          Finset.sum_le_sum (fun W hW => hitUp_imp_stoppedExp_ge θ a hθ m 0 W (Finset.mem_filter.mp hW).2)
      _ ≤ ∑ W : Fin m → Bool, stoppedExp θ a m 0 W :=
          Finset.sum_le_univ_sum_of_nonneg (stoppedExp_nonneg θ a m 0)
      _ ≤ (2 : ℝ) ^ m * Real.exp (θ * 0) := sum_stoppedExp_le θ a hθ m 0
      _ = (2 : ℝ) ^ m := by simp
  have hmul := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos (-(a ^ 2 / (2 * (m : ℝ))))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Partial sum `S_k = ∑_{i < k} signVal (W i)` of a Rademacher sequence `W : Fin m → Bool`. -/
def rwSum {m : ℕ} (W : Fin m → Bool) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), signVal (W i)

lemma rwSum_zero {m : ℕ} (W : Fin m → Bool) : rwSum W 0 = 0 := by
  simp [rwSum]

lemma rwSum_succ_cons {m : ℕ} (W : Fin (m + 1) → Bool) (k : ℕ) :
    rwSum W (k + 1) = signVal (W 0) + rwSum (fun i : Fin m => W i.succ) k := by
  unfold rwSum
  have h0 : (0 : Fin (m + 1)) ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 < k + 1) := by
    simp
  rw [← Finset.add_sum_erase _ _ h0]
  congr 1
  refine Finset.sum_bij (fun i hi => i.pred (by
    intro hz; exact (Finset.mem_erase.mp hi).1 hz)) ?_ ?_ ?_ ?_
  · intro i hi
    have hlt : i.1 < k + 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
    have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hpos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_pred]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := congrArg Fin.succ heq
    simp only [Fin.succ_pred] at h1
    exact h1
  · intro j hj
    refine ⟨j.succ, ?_, by simp⟩
    rw [Finset.mem_erase, Finset.mem_filter]
    refine ⟨Fin.succ_ne_zero j, Finset.mem_univ _, ?_⟩
    have hjlt : j.1 < k := (Finset.mem_filter.mp hj).2
    simp [hjlt]
  · intro i hi
    simp

lemma rwSum_ge_imp_hitUp :
    ∀ (m : ℕ) (s a : ℝ) (W : Fin m → Bool) (k : ℕ),
      k ≤ m → a ≤ s + (rwSum W k : ℝ) → hitUp m s a W
  | 0, s, a, W, k, hk, hle => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp only [rwSum_zero, Int.cast_zero, add_zero] at hle
    exact hle
  | m + 1, s, a, W, k, hk, hle => by
    cases k with
    | zero =>
      simp only [rwSum_zero, Int.cast_zero, add_zero] at hle
      exact Or.inl hle
    | succ k =>
      right
      apply rwSum_ge_imp_hitUp m (s + signR (W 0)) a (fun i => W i.succ) k (by omega)
      rw [rwSum_succ_cons] at hle
      have hsr : (signVal (W 0) : ℝ) = signR (W 0) := by cases W 0 <;> simp [signVal, signR]
      push_cast at hle
      linarith

/-- Two-sided maximal exit bound for Rademacher partial sums. -/
lemma rw_two_sided_card_le (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (ha : 0 < a) :
    open Classical in
    ((Finset.univ.filter (fun W : Fin m → Bool =>
      ∃ k ≤ m, a ≤ |(rwSum W k : ℝ)|)).card : ℝ) ≤
      2 * (2 : ℝ) ^ m * Real.exp (-(a ^ 2 / (2 * (m : ℝ)))) := by
  classical
  let E_all := Finset.univ.filter (fun W : Fin m → Bool => ∃ k ≤ m, a ≤ |(rwSum W k : ℝ)|)
  let E_up := Finset.univ.filter (fun W : Fin m → Bool => hitUp m 0 a W)
  let E_dn := Finset.univ.filter (fun W : Fin m → Bool => hitUp m 0 a (fun i => !W i))
  have hsub : E_all ⊆ E_up ∪ E_dn := by
    intro W hW
    rcases (Finset.mem_filter.mp hW).2 with ⟨k, hk, habs⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_or_gt 0 (rwSum W k : ℝ) with hnn | hneg
    · left
      refine ⟨Finset.mem_univ _, rwSum_ge_imp_hitUp m 0 a W k hk ?_⟩
      rw [abs_of_nonneg hnn] at habs; linarith
    · right
      refine ⟨Finset.mem_univ _, rwSum_ge_imp_hitUp m 0 a (fun i => !W i) k hk ?_⟩
      have hneg_sum : rwSum (fun i => !W i) k = - rwSum W k := by
        unfold rwSum
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun i _ => signVal_not (W i))
      rw [hneg_sum]
      rw [abs_of_neg hneg] at habs
      push_cast; linarith
  have hdn_eq : E_dn.card = E_up.card := by
    refine Finset.card_bij (fun W _ => fun i => !W i) ?_ ?_ ?_
    · intro W hW; simp only [E_up, E_dn, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢; exact hW
    · intro W₁ _ W₂ _ heq
      ext i; have := congrFun heq i; cases h1 : W₁ i <;> cases h2 : W₂ i <;> simp_all
    · intro W hW
      refine ⟨fun i => !W i, ?_, by ext i; simp⟩
      simp only [E_up, E_dn, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
      simpa using hW
  have hcard_le : (E_all.card : ℝ) ≤ (E_up.card : ℝ) + (E_dn.card : ℝ) := by
    have h1 : E_all.card ≤ (E_up ∪ E_dn).card := Finset.card_le_card hsub
    have h2 : (E_up ∪ E_dn).card ≤ E_up.card + E_dn.card := Finset.card_union_le E_up E_dn
    exact_mod_cast le_trans h1 h2
  have hup := rw_hitUp_card_le m hm a ha
  rw [hdn_eq] at hcard_le
  linarith

/-- Parity-chain map from `PrefixVec r = (α_{<r}, β_{<r})` to `Fin (2*r - 2) → Bool`. -/
def parityBits (r : ℕ) (u : PrefixVec r) (k : Fin (2 * r - 2)) : Bool :=
  if k.1 = 0 then
    u.1 ⟨0, by have := k.2; omega⟩
  else if k.1 % 2 = 0 then
    (u.1 ⟨k.1 / 2, by have := k.2; omega⟩ == u.2 ⟨k.1 / 2 - 1, by have := k.2; omega⟩)
  else
    (u.1 ⟨k.1 / 2, by have := k.2; omega⟩ == u.2 ⟨k.1 / 2, by have := k.2; omega⟩)

lemma signVal_beq (b₁ b₂ : Bool) : signVal (b₁ == b₂) = signVal b₁ * signVal b₂ := by
  cases b₁ <;> cases b₂ <;> rfl

lemma parityBits_signVal {r : ℕ} (α β : SignVec r) (k : Fin (2 * r - 2)) :
    signVal (parityBits r (prefixOf α β) k) =
      walkSign (fun _ : PrefixVec r => true) α β k.1 := by
  unfold parityBits walkSign
  have hk : k.1 < 2 * r := by omega
  have hnotlast : k.1 ≠ 2 * r - 1 := by omega
  simp only [hk, hnotlast, ↓reduceDIte, ↓reduceIte]
  by_cases h0 : k.1 = 0
  · simp [h0, prefixOf]
  · by_cases hev : k.1 % 2 = 0
    · simp [h0, hev, prefixOf, signVal_beq]
    · simp [h0, hev, prefixOf, signVal_beq]

lemma parityBits_injective (r : ℕ) : Function.Injective (parityBits r) := by
  intro u₁ u₂ heq
  have hpair : ∀ j : ℕ, ∀ hj : j < r - 1,
      u₁.1 ⟨j, hj⟩ = u₂.1 ⟨j, hj⟩ ∧ u₁.2 ⟨j, hj⟩ = u₂.2 ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hk0 := congrFun heq ⟨0, by omega⟩
      have hk1 := congrFun heq ⟨1, by omega⟩
      have hα0 : u₁.1 ⟨0, hj⟩ = u₂.1 ⟨0, hj⟩ := by
        simpa [parityBits] using hk0
      have hβ0 : u₁.2 ⟨0, hj⟩ = u₂.2 ⟨0, hj⟩ := by
        simp only [parityBits, one_ne_zero, ↓reduceIte] at hk1
        have h1 : (1 : ℕ) % 2 ≠ 0 := by decide
        simp only [h1, ↓reduceIte] at hk1
        rw [hα0] at hk1
        cases ha : u₂.1 ⟨0, hj⟩ <;> cases hb1 : u₁.2 ⟨0, hj⟩ <;>
          cases hb2 : u₂.2 ⟨0, hj⟩ <;> simp_all
      exact ⟨hα0, hβ0⟩
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hk_ev := congrFun heq ⟨2 * (j + 1), by omega⟩
      have hk_od := congrFun heq ⟨2 * (j + 1) + 1, by omega⟩
      have hα : u₁.1 ⟨j + 1, hj⟩ = u₂.1 ⟨j + 1, hj⟩ := by
        simp only [parityBits] at hk_ev
        have hne : 2 * (j + 1) ≠ 0 := by omega
        have hev : (2 * (j + 1)) % 2 = 0 := by omega
        simp only [hne, hev, ↓reduceIte] at hk_ev
        have h1 : (⟨(2 * (j + 1)) / 2, by omega⟩ : Fin (r - 1)) = ⟨j + 1, hj⟩ := by ext; dsimp; omega
        have h2 : (⟨(2 * (j + 1)) / 2 - 1, by omega⟩ : Fin (r - 1)) = ⟨j, by omega⟩ := by ext; dsimp; omega
        rw [h1, h2, hprev.2] at hk_ev
        cases hb : u₂.2 ⟨j, by omega⟩ <;> cases ha1 : u₁.1 ⟨j + 1, hj⟩ <;>
          cases ha2 : u₂.1 ⟨j + 1, hj⟩ <;> simp_all
      have hβ : u₁.2 ⟨j + 1, hj⟩ = u₂.2 ⟨j + 1, hj⟩ := by
        simp only [parityBits] at hk_od
        have hne : 2 * (j + 1) + 1 ≠ 0 := by omega
        have hod : (2 * (j + 1) + 1) % 2 ≠ 0 := by omega
        simp only [hne, hod, ↓reduceIte] at hk_od
        have h1 : (⟨(2 * (j + 1) + 1) / 2, by omega⟩ : Fin (r - 1)) = ⟨j + 1, hj⟩ := by ext; dsimp; omega
        rw [h1, hα] at hk_od
        cases ha : u₂.1 ⟨j + 1, hj⟩ <;> cases hb1 : u₁.2 ⟨j + 1, hj⟩ <;>
          cases hb2 : u₂.2 ⟨j + 1, hj⟩ <;> simp_all
      exact ⟨hα, hβ⟩
  ext i
  · exact (hpair i.1 i.2).1
  · exact (hpair i.1 i.2).2

noncomputable def parityEquiv (r : ℕ) : PrefixVec r ≃ (Fin (2 * r - 2) → Bool) :=
  Equiv.ofBijective (parityBits r) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
    parityBits_injective r, by
      simp only [PrefixVec, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_add]
      congr 1; omega⟩)

lemma not_gAlive_imp_rwSum_exit (d r : ℕ) (hd : 5 ≤ d) (hr : 2 ≤ r) (α β : SignVec r)
    (hnot : ¬ gAlive d r α β) :
    ∃ k ≤ 2 * r - 2,
      ((2 ^ (d - 1) : ℤ) - 2 : ℝ) ≤ |(rwSum (parityBits r (prefixOf α β)) k : ℝ)| := by
  classical
  unfold gAlive stepActive at hnot
  push Not at hnot
  have hex : ∃ k : ℕ, k < 2 * r - 1 ∧ ¬ inBandInt d (walkValInt d (fun _ => true) α β k) := by
    rcases hnot with ⟨s, hs⟩
    exact ⟨s.1, s.2, hs⟩
  let k0 := Nat.find hex
  have hk0_spec := Nat.find_spec hex
  have hk0_min : ∀ s < k0, inBandInt d (walkValInt d (fun _ => true) α β s) := by
    intro s hs
    have h := Nat.find_min hex hs
    push Not at h
    exact h (lt_trans hs hk0_spec.1)
  have hval_eq : walkValInt d (fun _ => true) α β k0 =
      (2 ^ (d - 1) : ℕ) + rwSum (parityBits r (prefixOf α β)) k0 := by
    have hsum := walkValInt_eq_add_sum d (fun _ => true) α β 0 k0 (Nat.zero_le _)
    rw [hsum]
    have h0 : walkValInt d (fun _ => true) α β 0 = (2 ^ (d - 1) : ℕ) := by simp [walkValInt]
    rw [h0]
    congr 1
    unfold rwSum
    have hbij : ∑ k ∈ Finset.Ico 0 k0, walkStepInt d (fun _ => true) α β k =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r - 2) => i.1 < k0),
          signVal (parityBits r (prefixOf α β) i) := by
      refine Finset.sum_bij (fun k hk => ⟨k, by have := (Finset.mem_Ico.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
      · intro k hk; simp [(Finset.mem_Ico.mp hk).2]
      · intro k₁ _ k₂ _ heq; exact congrArg Fin.val heq
      · intro i hi
        refine ⟨i.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hi).2⟩, by ext; rfl⟩
      · intro k hk
        have hklt : k < k0 := (Finset.mem_Ico.mp hk).2
        have hact : stepActive d (fun _ => true) α β k :=
          fun s => hk0_min s.1 (lt_trans s.2 hklt)
        rw [walkStepInt, ite_eq_left_iff.mpr (fun h => absurd hact h)]
        exact (parityBits_signVal α β ⟨k, by omega⟩).symm
    exact hbij
  refine ⟨k0, by omega, ?_⟩
  have hnb := hk0_spec.2
  rw [hval_eq] at hnb
  unfold inBandInt at hnb
  have h2d : (2 ^ d : ℤ) = 2 * ((2 ^ (d - 1) : ℕ) : ℤ) := by
    have hnat : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [pow_succ]; ring
    exact_mod_cast hnat
  have hpow_cast : ((2 ^ (d - 1) : ℕ) : ℤ) = (2 ^ (d - 1) : ℤ) := by push_cast; rfl
  have hint : (2 ^ (d - 1) : ℤ) - 2 ≤ |rwSum (parityBits r (prefixOf α β)) k0| := by
    rw [le_abs]
    rw [hpow_cast] at hnb h2d
    omega
  exact_mod_cast hint

/-- Maximal round parameter `r_max(ε, δ, η)` from Theorem 1. -/
noncomputable def rMax (p : SpecParams) (η : ℝ) : ℕ :=
  let γ := stepGamma p.ε
  min (Nat.floor ((1 / 2 - 2 * γ) ^ 2 / (4 * γ ^ 2 * Real.log (6 / (1 - 2 * η)))))
      (conversationLen p / 2)

/-- Lemma 4: Survival probability of `G_alive` under uniform `(α, β)` is at least `1 - (1 - 2η)/3`
    whenever `1 ≤ r ≤ rMax p η`. -/
lemma prob_not_gAlive_le (p : SpecParams) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1 / 2)
    (r : ℕ) (hr1 : 1 ≤ r) (hrmax : r ≤ rMax p η) :
    open Classical in
    ((Finset.univ.filter (fun ab : SignVec r × SignVec r => ¬ gAlive (stepExp p.ε) r ab.1 ab.2)).card : ℝ) /
      ((2 : ℝ) ^ r * (2 : ℝ) ^ r) ≤ (1 - 2 * η) / 3 := by
  classical
  set d := stepExp p.ε
  have hd5 : 5 ≤ d := five_le_stepExp p.ε p.hε_pos p.hε_lt_one
  by_cases hr2 : r < 2
  · have hr_eq : r = 1 := by omega
    subst hr_eq
    have hempty : Finset.univ.filter (fun ab : SignVec 1 × SignVec 1 => ¬ gAlive d 1 ab.1 ab.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ab _
      push Not
      intro s
      have hs0 : s.1 = 0 := by omega
      rw [hs0]
      simpa [walkValInt] using inBandInt_zero d hd5
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    linarith
  · have hr_ge2 : 2 ≤ r := by omega
    let m := 2 * r - 2
    have hm1 : 1 ≤ m := by omega
    let a : ℝ := ((2 ^ (d - 1) : ℤ) - 2 : ℝ)
    have ha_pos : 0 < a := by
      have h16 : (16 : ℕ) ≤ 2 ^ (d - 1) := by
        simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 4 ≤ d - 1)
      have h16r : (16 : ℝ) ≤ (2 ^ (d - 1) : ℤ) := by exact_mod_cast h16
      dsimp [a]; linarith
    -- Factor `SignVec r × SignVec r` into `PrefixVec r × (Bool × Bool)` (4 copies of each prefix)
    let splitEquiv : (SignVec r × SignVec r) ≃ PrefixVec r × (Bool × Bool) :=
      { toFun := fun ab => (prefixOf ab.1 ab.2, (ab.1 ⟨r - 1, by omega⟩, ab.2 ⟨r - 1, by omega⟩))
        invFun := fun p =>
          (fun i => if h : i.1 < r - 1 then p.1.1 ⟨i.1, h⟩ else p.2.1,
           fun j => if h : j.1 < r - 1 then p.1.2 ⟨j.1, h⟩ else p.2.2)
        left_inv := fun ab => by
          ext i
          · dsimp [prefixOf]; split_ifs with h
            · rfl
            · have : i = ⟨r - 1, by omega⟩ := by ext; dsimp; omega
              rw [this]
          · dsimp [prefixOf]; split_ifs with h
            · rfl
            · have : i = ⟨r - 1, by omega⟩ := by ext; dsimp; omega
              rw [this]
        right_inv := fun p => by
          ext i
          · dsimp [prefixOf]; simp [i.2]
          · dsimp [prefixOf]; simp [i.2]
          · dsimp; simp
          · dsimp; simp }
    let badW := Finset.univ.filter (fun W : Fin m → Bool => ∃ k ≤ m, a ≤ |(rwSum W k : ℝ)|)
    let badAB := Finset.univ.filter (fun ab : SignVec r × SignVec r => ¬ gAlive d r ab.1 ab.2)
    have hcard_ab : badAB.card ≤ 4 * badW.card := by
      have hinj : ∀ ab ∈ badAB, (parityBits r (prefixOf ab.1 ab.2),
          (ab.1 ⟨r - 1, by omega⟩, ab.2 ⟨r - 1, by omega⟩)) ∈ badW ×ˢ (Finset.univ : Finset (Bool × Bool)) := by
        intro ab hab
        rw [Finset.mem_product]
        refine ⟨?_, Finset.mem_univ _⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, not_gAlive_imp_rwSum_exit d r hd5 hr_ge2 ab.1 ab.2
          (Finset.mem_filter.mp hab).2⟩
      have hcard_le := Finset.card_le_card_of_injOn
        (fun ab : SignVec r × SignVec r => (parityBits r (prefixOf ab.1 ab.2),
          (ab.1 ⟨r - 1, by omega⟩, ab.2 ⟨r - 1, by omega⟩)))
        hinj (by
          intro ab₁ _ ab₂ _ heq
          have hp : prefixOf ab₁.1 ab₁.2 = prefixOf ab₂.1 ab₂.2 :=
            parityBits_injective r (congrArg Prod.fst heq)
          have hl : (ab₁.1 ⟨r - 1, by omega⟩, ab₁.2 ⟨r - 1, by omega⟩) =
              (ab₂.1 ⟨r - 1, by omega⟩, ab₂.2 ⟨r - 1, by omega⟩) := congrArg Prod.snd heq
          exact splitEquiv.injective (Prod.ext hp hl))
      rw [Finset.card_product] at hcard_le
      have h4 : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
      rw [h4, mul_comm] at hcard_le
      exact hcard_le
    have hbadW := rw_two_sided_card_le m hm1 a ha_pos
    have hpow4 : (4 : ℝ) * (2 : ℝ) ^ m = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by
      have hm_eq : m + 2 = 2 * r := by omega
      have hnat : 4 * 2 ^ m = 2 ^ r * 2 ^ r := by
        calc 4 * 2 ^ m = 2 ^ 2 * 2 ^ m := by norm_num
          _ = 2 ^ (m + 2) := by rw [← pow_add]; ring_nf
          _ = 2 ^ (2 * r) := by rw [hm_eq]
          _ = 2 ^ r * 2 ^ r := by rw [two_mul, pow_add]
      exact_mod_cast hnat
    have hprob_exp : (badAB.card : ℝ) / ((2 : ℝ) ^ r * (2 : ℝ) ^ r) ≤
        2 * Real.exp (-(a ^ 2 / (2 * (m : ℝ)))) := by
      have hden : (0 : ℝ) < (2 : ℝ) ^ r * (2 : ℝ) ^ r := by positivity
      rw [div_le_iff₀ hden]
      have hc : (badAB.card : ℝ) ≤ 4 * (badW.card : ℝ) := by exact_mod_cast hcard_ab
      calc (badAB.card : ℝ) ≤ 4 * (badW.card : ℝ) := hc
        _ ≤ 4 * (2 * (2 : ℝ) ^ m * Real.exp (-(a ^ 2 / (2 * (m : ℝ))))) := by linarith
        _ = 2 * Real.exp (-(a ^ 2 / (2 * (m : ℝ)))) * ((4 : ℝ) * (2 : ℝ) ^ m) := by ring
        _ = 2 * Real.exp (-(a ^ 2 / (2 * (m : ℝ)))) * ((2 : ℝ) ^ r * (2 : ℝ) ^ r) := by rw [hpow4]
    -- Compare `a^2 / (2m)` with `Real.log (6 / (1 - 2η))` using `r ≤ rMax p η`
    have h1m2η : 0 < 1 - 2 * η := by linarith
    have h6gt1 : 1 < 6 / (1 - 2 * η) := by
      rw [one_lt_div h1m2η]; linarith
    have hlog_pos : 0 < Real.log (6 / (1 - 2 * η)) := Real.log_pos h6gt1
    have hγ_pos : 0 < stepGamma p.ε := by unfold stepGamma; positivity
    have ha_eq : a = (1 / 2 - 2 * stepGamma p.ε) / stepGamma p.ε := by
      unfold a stepGamma
      have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d)]
        rw [pow_succ]; ring
      have h2dne : ((2 : ℝ) ^ d) ≠ 0 := by positivity
      push_cast
      rw [h2d]
      have hne : ((2 : ℝ) ^ (d - 1)) ≠ 0 := by positivity
      field_simp [hne]
    have hr_le_floor : r ≤ Nat.floor ((1 / 2 - 2 * stepGamma p.ε) ^ 2 /
        (4 * (stepGamma p.ε) ^ 2 * Real.log (6 / (1 - 2 * η)))) :=
      le_trans hrmax (min_le_left _ _)
    have hr_le_real : (r : ℝ) ≤ (1 / 2 - 2 * stepGamma p.ε) ^ 2 /
        (4 * (stepGamma p.ε) ^ 2 * Real.log (6 / (1 - 2 * η))) := by
      have hnonneg : 0 ≤ (1 / 2 - 2 * stepGamma p.ε) ^ 2 /
          (4 * (stepGamma p.ε) ^ 2 * Real.log (6 / (1 - 2 * η))) := by positivity
      exact le_trans (by exact_mod_cast hr_le_floor) (Nat.floor_le hnonneg)
    have hlog_le : Real.log (6 / (1 - 2 * η)) ≤ a ^ 2 / (2 * (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_le : (m : ℝ) ≤ 2 * (r : ℝ) := by
        have : m ≤ 2 * r := by omega
        exact_mod_cast this
      have ha_sq : a ^ 2 = (1 / 2 - 2 * stepGamma p.ε) ^ 2 / (stepGamma p.ε) ^ 2 := by
        rw [ha_eq, div_pow]
      have h1 : 4 * (r : ℝ) * Real.log (6 / (1 - 2 * η)) ≤ a ^ 2 := by
        have hden : 0 < 4 * (stepGamma p.ε) ^ 2 * Real.log (6 / (1 - 2 * η)) := by positivity
        rw [le_div_iff₀ hden] at hr_le_real
        rw [ha_sq, le_div_iff₀ (by positivity)]
        linarith
      rw [le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))]
      have h2 : Real.log (6 / (1 - 2 * η)) * (2 * (m : ℝ)) ≤
          Real.log (6 / (1 - 2 * η)) * (4 * (r : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hlog_pos.le
        linarith
      linarith
    have hexp_le : Real.exp (-(a ^ 2 / (2 * (m : ℝ)))) ≤ (1 - 2 * η) / 6 := by
      have h1 : Real.exp (-(a ^ 2 / (2 * (m : ℝ)))) ≤ Real.exp (-Real.log (6 / (1 - 2 * η))) :=
        Real.exp_le_exp.mpr (neg_le_neg hlog_le)
      have h2 : Real.exp (-Real.log (6 / (1 - 2 * η))) = (1 - 2 * η) / 6 := by
        rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) h1m2η), inv_div]
      linarith
    linarith

/-! ## Section 6: Involution Coupling (Lemma 5) & Adaptive Bijection-Symmetry (Lemma 6) -/

/-- Flip the terminal sign table `τ` at `u* = prefixOf (a x) (b y)`. -/
def flipInstance {n r : ℕ} (ω : Instance n r) (xy : State n) : Instance n r :=
  let uStar := prefixOf (ω.πA xy.1).1 (ω.πB xy.2).1
  { ω with τ := fun u => if u = uStar then !ω.τ u else ω.τ u }

lemma flipInstance_invol {n r : ℕ} (ω : Instance n r) (xy : State n) :
    flipInstance (flipInstance ω xy) xy = ω := by
  cases ω with | mk πA πB τ s =>
  simp only [flipInstance]
  congr 1
  ext u
  by_cases h : u = prefixOf (πA xy.1).1 (πB xy.2).1 <;> simp [h]

/-- Bad rectangle `G*(ω, x, y) = { (x', y') : prefixOf (a x') (b y') = prefixOf (a x) (b y) }`. -/
def badRect {n r : ℕ} (ω : Instance n r) (xy pt : State n) : Prop :=
  prefixOf (ω.πA pt.1).1 (ω.πB pt.2).1 = prefixOf (ω.πA xy.1).1 (ω.πB xy.2).1

/-- Lemma 5(2): Outside `G*(ω, x, y)`, `f_ω` and `f_{Flip(ω; x, y)}` agree identically. -/
lemma binaryLift_flipInstance_eq_outside (d r n : ℕ) (ω : Instance n r) (xy pt : State n)
    (hout : ¬ badRect ω xy pt) :
    binaryLift d r n (flipInstance ω xy) pt = binaryLift d r n ω pt := by
  have hval : walkValInt d (flipInstance ω xy).τ (ω.πA pt.1).1 (ω.πB pt.2).1 (2 * r) =
      walkValInt d ω.τ (ω.πA pt.1).1 (ω.πB pt.2).1 (2 * r) := by
    apply walkValInt_congr_prefix d _ _ _ _ _ _ (2 * r) (fun _ _ => rfl) (fun _ _ => rfl)
    intro _
    simp [flipInstance, badRect] at hout ⊢
    intro h; exact absurd h hout
  unfold binaryLift binaryLiftCoords
  have hπA : (flipInstance ω xy).πA = ω.πA := rfl
  have hπB : (flipInstance ω xy).πB = ω.πB := rfl
  have hs : (flipInstance ω xy).s = ω.s := rfl
  simp only [hπA, hπB, hs, hval]

lemma sum_mod_disagree_eq (F K₁ K₂ c : ℕ) (hF : 0 < F) (hK₁ : K₁ ≤ F) (hK₂ : K₂ ≤ F) :
    ((Finset.univ.filter (fun z : Fin F =>
      ((c + z.1) % F < K₁) ≠ ((c + z.1) % F < K₂))).card : ℝ) =
    |(K₁ : ℝ) - (K₂ : ℝ)| := by
  let shift : Fin F ≃ Fin F :=
    { toFun := fun z => ⟨(c + z.1) % F, Nat.mod_lt _ hF⟩
      invFun := fun u => ⟨(u.1 + (F - c % F)) % F, Nat.mod_lt _ hF⟩
      left_inv := fun z => by
        ext; dsimp
        have hz : z.1 < F := z.2
        have hcm : c % F < F := Nat.mod_lt c hF
        have h1 : ((c + z.1) % F + (F - c % F)) % F = (c + z.1 + (F - c % F)) % F := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : c + z.1 + (F - c % F) = (c / F + 1) * F + z.1 := by
          have hdm := Nat.div_add_mod c F
          rw [Nat.add_mul, one_mul, mul_comm (c / F) F]; omega
        rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hz]
      right_inv := fun u => by
        ext; dsimp
        have hu : u.1 < F := u.2
        have hcm : c % F < F := Nat.mod_lt c hF
        have h1 : (c + (u.1 + (F - c % F)) % F) % F = (c + (u.1 + (F - c % F))) % F := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : c + (u.1 + (F - c % F)) = (c / F + 1) * F + u.1 := by
          have hdm := Nat.div_add_mod c F
          rw [Nat.add_mul, one_mul, mul_comm (c / F) F]; omega
        rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu] }
  have hcard :
      (Finset.univ.filter (fun z : Fin F => ((c + z.1) % F < K₁) ≠ ((c + z.1) % F < K₂))).card =
      (Finset.univ.filter (fun u : Fin F => (u.1 < K₁) ≠ (u.1 < K₂))).card := by
    refine Finset.card_bij (fun z _ => shift z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, shift] at hz ⊢
      exact hz
    · intro z₁ _ z₂ _ heq; exact shift.injective heq
    · intro u hu
      refine ⟨shift.symm u, ?_, shift.apply_symm_apply u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have heq := shift.apply_symm_apply u
      have hval : (c + (shift.symm u).1) % F = u.1 := congrArg Fin.val heq
      rw [hval]; exact hu
  rw [hcard]
  have hinterval : (Finset.univ.filter (fun u : Fin F => (u.1 < K₁) ≠ (u.1 < K₂))).card =
      max K₁ K₂ - min K₁ K₂ := by
    have heq : Finset.univ.filter (fun u : Fin F => (u.1 < K₁) ≠ (u.1 < K₂)) =
        (Finset.Ico (min K₁ K₂) (max K₁ K₂)).attach.image
          (fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 (max_le hK₁ hK₂)⟩) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      constructor
      · intro hne
        refine ⟨u.1, ?_, rfl⟩
        rcases le_total K₁ K₂ with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          by_cases h1 : u.1 < K₁
          · exact absurd (by simp [h1, lt_of_lt_of_le h1 hle]) hne
          · by_cases h2 : u.1 < K₂
            · exact ⟨by omega, h2⟩
            · exact absurd (by simp [h1, h2]) hne
        · rw [min_eq_right hle, max_eq_left hle]
          by_cases h2 : u.1 < K₂
          · exact absurd (by simp [h2, lt_of_lt_of_le h2 hle]) hne
          · by_cases h1 : u.1 < K₁
            · exact ⟨by omega, h1⟩
            · exact absurd (by simp [h1, h2]) hne
      · rintro ⟨k, ⟨hlo, hhi⟩, hku⟩
        have huk : u.1 = k := by simpa using (congrArg Fin.val hku).symm
        rw [huk]
        rcases le_total K₁ K₂ with hle | hle
        · rw [min_eq_left hle] at hlo
          rw [max_eq_right hle] at hhi
          have h1 : ¬ k < K₁ := by omega
          simp [h1, hhi]
        · rw [min_eq_right hle] at hlo
          rw [max_eq_left hle] at hhi
          have h2 : ¬ k < K₂ := by omega
          simp [h2, hhi]
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab; ext; exact congrArg Fin.val hab
  rw [hinterval]
  rcases le_total K₁ K₂ with hle | hle
  · have hleR : (K₁ : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hle
    rw [min_eq_left hle, max_eq_right hle, Nat.cast_sub hle, abs_of_nonpos (by linarith)]
    ring
  · have hleR : (K₂ : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hle
    rw [min_eq_right hle, max_eq_left hle, Nat.cast_sub hle, abs_of_nonneg (by linarith)]

/-- Lemma 5(3): Averaged over all `ω : Instance n r` and `(X, Y)`, `Pr[f_ω(X,Y) ≠ f_{ω'}(X,Y)] ≤ 2γ`. -/
lemma prob_flip_disagree_at_point_le (d r n : ℕ) (hd : 5 ≤ d) (hr : 1 ≤ r) (hrd : r + d ≤ n) :
    open Classical in
    ((Finset.univ.filter (fun p : Instance n r × State n =>
      binaryLift d r n p.1 p.2 ≠ binaryLift d r n (flipInstance p.1 p.2) p.2)).card : ℝ) ≤
      (2 / (2 : ℝ) ^ d) * (Fintype.card (Instance n r) : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
  classical
  -- Fix `(xy, πA, πB, τ)` and sum over all shift tables `s`, splitting `s` into `(s α β, rest)`.
  let FullProd := State n × (BitString n ≃ FiberCoord n r) × (BitString n ≃ FiberCoord n r) ×
    (PrefixVec r → Bool) × (SignVec r → SignVec r → Fin (2 ^ (n - r)))
  let eAll : Instance n r × State n ≃ FullProd :=
    { toFun := fun p => (p.2, p.1.πA, p.1.πB, p.1.τ, p.1.s)
      invFun := fun q => (⟨q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcount :
      ((Finset.univ.filter (fun p : Instance n r × State n =>
        binaryLift d r n p.1 p.2 ≠ binaryLift d r n (flipInstance p.1 p.2) p.2)).card : ℝ) =
      ∑ xy : State n, ∑ πA : BitString n ≃ FiberCoord n r,
        ∑ πB : BitString n ≃ FiberCoord n r, ∑ τ : PrefixVec r → Bool,
        ∑ s : SignVec r → SignVec r → Fin (2 ^ (n - r)),
          if binaryLift d r n ⟨πA, πB, τ, s⟩ xy ≠ binaryLift d r n (flipInstance ⟨πA, πB, τ, s⟩ xy) xy
          then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have h1 := Fintype.sum_equiv eAll
      (fun p : Instance n r × State n =>
        if binaryLift d r n p.1 p.2 ≠ binaryLift d r n (flipInstance p.1 p.2) p.2 then (1 : ℝ) else 0)
      (fun q : FullProd =>
        if binaryLift d r n ⟨q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩ q.1 ≠
           binaryLift d r n (flipInstance ⟨q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩ q.1) q.1
        then (1 : ℝ) else 0)
      (fun p => by simp [eAll])
    rw [h1]
    simp only [FullProd, Fintype.sum_prod_type]
  rw [hcount]
  have hinner : ∀ (xy : State n) (πA πB : BitString n ≃ FiberCoord n r) (τ : PrefixVec r → Bool),
      ∑ s : SignVec r → SignVec r → Fin (2 ^ (n - r)),
        (if binaryLift d r n ⟨πA, πB, τ, s⟩ xy ≠ binaryLift d r n (flipInstance ⟨πA, πB, τ, s⟩ xy) xy
         then (1 : ℝ) else 0) ≤
      (2 / (2 : ℝ) ^ d) * (Fintype.card (SignVec r → SignVec r → Fin (2 ^ (n - r))) : ℝ) := by
    intro xy πA πB τ
    set F := 2 ^ (n - r)
    let α := (πA xy.1).1
    let β := (πB xy.2).1
    let φ := (πA xy.1).2
    let ψ := (πB xy.2).2
    have hF : 0 < F := by positivity
    let ω0 : Instance n r := ⟨πA, πB, τ, fun _ _ => ⟨0, hF⟩⟩
    let K₁ := blockThresh d r n ω0 α β
    let K₂ := blockThresh d r n (flipInstance ω0 xy) α β
    have hK₁ : K₁ ≤ F := blockThresh_le d r n hd hrd ω0 α β
    have hK₂ : K₂ ≤ F := blockThresh_le d r n hd hrd (flipInstance ω0 xy) α β
    have hdiff_K : |(K₁ : ℝ) - (K₂ : ℝ)| ≤ (2 / (2 : ℝ) ^ d) * (F : ℝ) := by
      unfold K₁ K₂ blockThresh
      have h1_nn := (walkValInt_bounds d hd ω0.τ α β (2 * r)).1
      have h2_nn := (walkValInt_bounds d hd (flipInstance ω0 xy).τ α β (2 * r)).1
      have hc1 : ((walkValInt d ω0.τ α β (2 * r)).toNat : ℝ) = (walkValInt d ω0.τ α β (2 * r) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h1_nn
      have hc2 : ((walkValInt d (flipInstance ω0 xy).τ α β (2 * r)).toNat : ℝ) =
          (walkValInt d (flipInstance ω0 xy).τ α β (2 * r) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h2_nn
      push_cast
      rw [hc1, hc2, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n - r - d))]
      have h2r_eq : 2 * r = (2 * r - 1) + 1 := by omega
      have hprev_eq : walkValInt d (flipInstance ω0 xy).τ α β (2 * r - 1) =
          walkValInt d ω0.τ α β (2 * r - 1) :=
        walkValInt_congr_prefix d _ _ α α β β (2 * r - 1) (fun _ _ => rfl) (fun _ _ => rfl) (fun h => by omega)
      have hact_iff : stepActive d (flipInstance ω0 xy).τ α β (2 * r - 1) ↔
          stepActive d ω0.τ α β (2 * r - 1) :=
        stepActive_congr_prefix d _ _ α α β β (2 * r - 1) (by omega) (fun _ _ => rfl) (fun _ _ => rfl)
      have hsub_le : |(walkValInt d ω0.τ α β (2 * r) : ℝ) -
          (walkValInt d (flipInstance ω0 xy).τ α β (2 * r) : ℝ)| ≤ 2 := by
        rw [h2r_eq, walkValInt_succ, walkValInt_succ, hprev_eq]
        push_cast
        have hstep1 := walkSign_abs_le_one ω0.τ α β (2 * r - 1)
        have hstep2 := walkSign_abs_le_one (flipInstance ω0 xy).τ α β (2 * r - 1)
        unfold walkStepInt
        by_cases ha : stepActive d ω0.τ α β (2 * r - 1)
        · have ha2 : stepActive d (flipInstance ω0 xy).τ α β (2 * r - 1) := hact_iff.mpr ha
          simp only [ha, ha2, ↓reduceIte]
          rw [abs_le]
          have h1r : (-1 : ℝ) ≤ (walkSign ω0.τ α β (2 * r - 1) : ℝ) ∧
              (walkSign ω0.τ α β (2 * r - 1) : ℝ) ≤ 1 := by exact_mod_cast hstep1
          have h2r' : (-1 : ℝ) ≤ (walkSign (flipInstance ω0 xy).τ α β (2 * r - 1) : ℝ) ∧
              (walkSign (flipInstance ω0 xy).τ α β (2 * r - 1) : ℝ) ≤ 1 := by exact_mod_cast hstep2
          constructor <;> linarith
        · have ha2 : ¬ stepActive d (flipInstance ω0 xy).τ α β (2 * r - 1) := fun h => ha (hact_iff.mp h)
          simp only [ha, ha2, ↓reduceIte]
          norm_num
      have hFpow : (F : ℝ) = (2 : ℝ) ^ d * (2 : ℝ) ^ (n - r - d) := by
        dsimp [F]
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        push_cast; rfl
      rw [hFpow]
      have hne : ((2 : ℝ) ^ d) ≠ 0 := by positivity
      calc |(walkValInt d ω0.τ α β (2 * r) : ℝ) - (walkValInt d (flipInstance ω0 xy).τ α β (2 * r) : ℝ)| *
              (2 : ℝ) ^ (n - r - d)
          ≤ 2 * (2 : ℝ) ^ (n - r - d) := mul_le_mul_of_nonneg_right hsub_le (by positivity)
        _ = 2 / (2 : ℝ) ^ d * ((2 : ℝ) ^ d * (2 : ℝ) ^ (n - r - d)) := by field_simp [hne]
    -- Split `s` into `z = s α β : Fin F` and the remaining entries `s' : {p : SignVec r × SignVec r // p ≠ (α, β)} → Fin F`
    let Rest := {p : SignVec r × SignVec r // p ≠ (α, β)} → Fin F
    let eS : (SignVec r → SignVec r → Fin F) ≃ Fin F × Rest :=
      { toFun := fun s => (s α β, fun p => s p.1.1 p.1.2)
        invFun := fun zr a b => if h : (a, b) = (α, β) then zr.1 else zr.2 ⟨(a, b), h⟩
        left_inv := fun s => by
          ext a b
          by_cases h : (a, b) = (α, β)
          · have ha : a = α := congrArg Prod.fst h
            have hb : b = β := congrArg Prod.snd h
            subst ha; subst hb; simp
          · simp [h]
        right_inv := fun zr => by
          ext
          · simp
          · rename_i p
            simp [p.2] }
    have hpred : ∀ (s : SignVec r → SignVec r → Fin F),
        (binaryLift d r n ⟨πA, πB, τ, s⟩ xy ≠ binaryLift d r n (flipInstance ⟨πA, πB, τ, s⟩ xy) xy) ↔
        (((φ.1 + ψ.1 + (s α β).1) % F < K₁) ≠ ((φ.1 + ψ.1 + (s α β).1) % F < K₂)) := by
      intro s
      have heq1 : binaryLift d r n ⟨πA, πB, τ, s⟩ xy =
          if (φ.1 + ψ.1 + (s α β).1) % F < K₁ then (1 : ℝ) else 0 := by
        unfold binaryLift binaryLiftCoords
        rfl
      have heq2 : binaryLift d r n (flipInstance ⟨πA, πB, τ, s⟩ xy) xy =
          if (φ.1 + ψ.1 + (s α β).1) % F < K₂ then (1 : ℝ) else 0 := by
        unfold binaryLift binaryLiftCoords flipInstance
        rfl
      rw [heq1, heq2]
      by_cases h1 : (φ.1 + ψ.1 + (s α β).1) % F < K₁ <;>
        by_cases h2 : (φ.1 + ψ.1 + (s α β).1) % F < K₂ <;> simp [h1, h2]
    have hsum_s :
        ∑ s : SignVec r → SignVec r → Fin F,
          (if binaryLift d r n ⟨πA, πB, τ, s⟩ xy ≠ binaryLift d r n (flipInstance ⟨πA, πB, τ, s⟩ xy) xy
           then (1 : ℝ) else 0) =
        (Fintype.card Rest : ℝ) * |(K₁ : ℝ) - (K₂ : ℝ)| := by
      simp_rw [hpred]
      have h1 := Fintype.sum_equiv eS
        (fun s => if (((φ.1 + ψ.1 + (s α β).1) % F < K₁) ≠ ((φ.1 + ψ.1 + (s α β).1) % F < K₂))
                  then (1 : ℝ) else 0)
        (fun zr : Fin F × Rest =>
          if (((φ.1 + ψ.1 + zr.1.1) % F < K₁) ≠ ((φ.1 + ψ.1 + zr.1.1) % F < K₂))
          then (1 : ℝ) else 0)
        (fun s => rfl)
      rw [h1, Fintype.sum_prod_type]
      have hconst : ∀ z : Fin F,
          ∑ _r : Rest,
            (if (((φ.1 + ψ.1 + z.1) % F < K₁) ≠ ((φ.1 + ψ.1 + z.1) % F < K₂))
             then (1 : ℝ) else 0) =
          (Fintype.card Rest : ℝ) *
            (if (((φ.1 + ψ.1 + z.1) % F < K₁) ≠ ((φ.1 + ψ.1 + z.1) % F < K₂))
             then (1 : ℝ) else 0) := by
        intro z; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.sum_congr rfl (fun z _ => hconst z), ← Finset.mul_sum]
      have hsumz : ∑ z : Fin F,
          (if (((φ.1 + ψ.1 + z.1) % F < K₁) ≠ ((φ.1 + ψ.1 + z.1) % F < K₂)) then (1 : ℝ) else 0) =
          |(K₁ : ℝ) - (K₂ : ℝ)| := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact sum_mod_disagree_eq F K₁ K₂ (φ.1 + ψ.1) hF hK₁ hK₂
      rw [hsumz]
    have hcard_S : (Fintype.card (SignVec r → SignVec r → Fin F) : ℝ) =
        (F : ℝ) * (Fintype.card Rest : ℝ) := by
      have hc : Fintype.card (SignVec r → SignVec r → Fin F) = F * Fintype.card Rest := by
        rw [Fintype.card_congr eS, Fintype.card_prod, Fintype.card_fin]
      exact_mod_cast hc
    rw [hsum_s, hcard_S]
    calc (Fintype.card Rest : ℝ) * |(K₁ : ℝ) - (K₂ : ℝ)|
        ≤ (Fintype.card Rest : ℝ) * ((2 / (2 : ℝ) ^ d) * (F : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff_K (Nat.cast_nonneg _)
      _ = (2 / (2 : ℝ) ^ d) * ((F : ℝ) * (Fintype.card Rest : ℝ)) := by ring
  have hsum_all :
      ∑ xy : State n, ∑ πA : BitString n ≃ FiberCoord n r,
        ∑ πB : BitString n ≃ FiberCoord n r, ∑ τ : PrefixVec r → Bool,
        ∑ s : SignVec r → SignVec r → Fin (2 ^ (n - r)),
          (if binaryLift d r n ⟨πA, πB, τ, s⟩ xy ≠ binaryLift d r n (flipInstance ⟨πA, πB, τ, s⟩ xy) xy
           then (1 : ℝ) else 0) ≤
      ∑ _xy : State n, ∑ _πA : BitString n ≃ FiberCoord n r,
        ∑ _πB : BitString n ≃ FiberCoord n r, ∑ _τ : PrefixVec r → Bool,
          (2 / (2 : ℝ) ^ d) * (Fintype.card (SignVec r → SignVec r → Fin (2 ^ (n - r))) : ℝ) := by
    refine Finset.sum_le_sum (fun xy _ => Finset.sum_le_sum (fun πA _ =>
      Finset.sum_le_sum (fun πB _ => Finset.sum_le_sum (fun τ _ => hinner xy πA πB τ))))
  refine le_trans hsum_all ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_inst : (Fintype.card (Instance n r) : ℝ) =
      (Fintype.card (BitString n ≃ FiberCoord n r) : ℝ) *
      ((Fintype.card (BitString n ≃ FiberCoord n r) : ℝ) *
      ((Fintype.card (PrefixVec r → Bool) : ℝ) *
       (Fintype.card (SignVec r → SignVec r → Fin (2 ^ (n - r))) : ℝ))) := by
    have hc : Fintype.card (Instance n r) =
        Fintype.card (BitString n ≃ FiberCoord n r) *
        (Fintype.card (BitString n ≃ FiberCoord n r) *
        (Fintype.card (PrefixVec r → Bool) *
         Fintype.card (SignVec r → SignVec r → Fin (2 ^ (n - r))))) := by
      rw [Fintype.card_congr (instanceEquiv n r)]
      simp [Fintype.card_prod]
    exact_mod_cast hc
  have hcard_st : (Fintype.card (State n) : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [card_state]; push_cast; rfl
  rw [hcard_inst, hcard_st]
  ring_nf
  exact le_rfl

/-! ### Lemma 6: Adaptive Bijection-Symmetry Bound -/

/-- Prefix `(α_0, ..., α_{r-2})` of a fiber coordinate `(α, φ) : FiberCoord n r`. -/
def coordPref {n r : ℕ} (c : FiberCoord n r) : Fin (r - 1) → Bool :=
  fun i => c.1 ⟨i.1, by omega⟩

/-- Set of bijections `π : BitString n ≃ FiberCoord n r` extending a partial map `ρ` on `W`. -/
def extSet {n r : ℕ} (W : Finset (BitString n)) (ρ : W → FiberCoord n r) :
    Finset (BitString n ≃ FiberCoord n r) :=
  Finset.univ.filter (fun π => ∀ u : W, π u.1 = ρ u)

/-- Extend a partial map `ρ : W → FiberCoord n r` to `insert x' W` by sending `x' ↦ c`. -/
def extendMap {n r : ℕ} (W : Finset (BitString n)) (ρ : W → FiberCoord n r)
    (x' : BitString n) (c : FiberCoord n r) :
    ↥(insert x' W) → FiberCoord n r :=
  fun u => if h : u.1 = x' then c else ρ ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩

lemma extSet_insert_card_eq {n r : ℕ} (W : Finset (BitString n)) (ρ : W → FiberCoord n r)
    (x' : BitString n) (_hx' : x' ∉ W) (c₁ c₂ : FiberCoord n r)
    (hc₁ : ∀ u : W, ρ u ≠ c₁) (hc₂ : ∀ u : W, ρ u ≠ c₂) :
    (extSet (insert x' W) (extendMap W ρ x' c₁)).card =
      (extSet (insert x' W) (extendMap W ρ x' c₂)).card := by
  let sw : FiberCoord n r ≃ FiberCoord n r := Equiv.swap c₁ c₂
  refine Finset.card_bij (fun π _ => π.trans sw) ?_ ?_ ?_
  · intro π hπ
    have hπm := (Finset.mem_filter.mp hπ).2
    unfold extSet
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun u => ?_⟩
    simp only [Equiv.trans_apply, sw, extendMap]
    by_cases hu : u.1 = x'
    · have h1 := hπm ⟨x', Finset.mem_insert_self x' W⟩
      simp only [extendMap, ↓reduceDIte] at h1
      simp only [hu, ↓reduceDIte, h1, Equiv.swap_apply_left]
    · have huW : u.1 ∈ W := (Finset.mem_insert.mp u.2).resolve_left hu
      have h1 := hπm ⟨u.1, Finset.mem_insert_of_mem huW⟩
      simp only [extendMap, hu, ↓reduceDIte] at h1
      simp only [hu, ↓reduceDIte, h1]
      exact Equiv.swap_apply_of_ne_of_ne (hc₁ ⟨u.1, huW⟩) (hc₂ ⟨u.1, huW⟩)
  · intro π₁ _ π₂ _ heq
    apply Equiv.ext
    intro z
    have h : sw (π₁ z) = sw (π₂ z) := congrArg (fun e : BitString n ≃ FiberCoord n r => e z) heq
    exact sw.injective h
  · intro π hπ
    refine ⟨π.trans sw, ?_, by apply Equiv.ext; intro z; simp [sw]⟩
    have hπm := (Finset.mem_filter.mp hπ).2
    unfold extSet
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun u => ?_⟩
    simp only [Equiv.trans_apply, sw, extendMap]
    by_cases hu : u.1 = x'
    · have h1 := hπm ⟨x', Finset.mem_insert_self x' W⟩
      simp only [extendMap, ↓reduceDIte] at h1
      simp only [hu, ↓reduceDIte, h1, Equiv.swap_apply_right]
    · have huW : u.1 ∈ W := (Finset.mem_insert.mp u.2).resolve_left hu
      have h1 := hπm ⟨u.1, Finset.mem_insert_of_mem huW⟩
      simp only [extendMap, hu, ↓reduceDIte] at h1
      simp only [hu, ↓reduceDIte, h1]
      exact Equiv.swap_apply_of_ne_of_ne (hc₁ ⟨u.1, huW⟩) (hc₂ ⟨u.1, huW⟩)

lemma card_coordPref_eq (n r : ℕ) (hr1 : 1 ≤ r) (pref : Fin (r - 1) → Bool) :
    (Finset.univ.filter (fun c : FiberCoord n r => coordPref c = pref)).card = 2 ^ (n - r + 1) := by
  let e : {c : FiberCoord n r // coordPref c = pref} ≃ Bool × Fin (2 ^ (n - r)) :=
    { toFun := fun c => (c.1.1 ⟨r - 1, by omega⟩, c.1.2)
      invFun := fun p => ⟨(fun i => if h : i.1 < r - 1 then pref ⟨i.1, h⟩ else p.1, p.2), by
        ext i; simp [coordPref, i.2]⟩
      left_inv := fun c => by
        ext i
        · dsimp; split_ifs with h
          · exact (congrFun c.2 ⟨i.1, h⟩).symm
          · have : i = ⟨r - 1, by omega⟩ := by ext; dsimp; omega
            rw [this]
        · rfl
      right_inv := fun p => by
        ext
        · dsimp; simp
        · rfl }
  have h1 : (Finset.univ.filter (fun c : FiberCoord n r => coordPref c = pref)).card =
      Fintype.card {c : FiberCoord n r // coordPref c = pref} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      pow_succ, mul_comm]

/-- Whether `tree` queries some `(x', y')` with `x' ∉ W` and `coordPref (π x') = targetPref`,
    against the abstract oracle `fun s => F (π s.1) s.2`. -/
def hitFirst {n r T : ℕ} (F : FiberCoord n r → BitString n → ℝ)
    (W : Finset (BitString n)) (targetPref : Fin (r - 1) → Bool)
    {q : ℕ} (tree : DetQueryTree n T q) (π : BitString n ≃ FiberCoord n r) : Prop :=
  ∃ pt ∈ tree.queries (fun s => F (π s.1) s.2), pt.1 ∉ W ∧ coordPref (π pt.1) = targetPref

/-- Core structural induction of Lemma 6 (pure `ℕ` multiplicative form, zero division). -/
lemma bijection_hitFirst_card_le {n r T : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (F : FiberCoord n r → BitString n → ℝ)
    (targetX : BitString n) :
    ∀ {q : ℕ} (tree : DetQueryTree n T q)
      (W : Finset (BitString n)) (hxW : targetX ∈ W),
      W.card + q ≤ 2 ^ n →
      ∀ (ρ : W → FiberCoord n r),
      Function.Injective ρ →
      open Classical in
      ((extSet W ρ).filter (fun π => hitFirst F W (coordPref (ρ ⟨targetX, hxW⟩)) tree π)).card *
        (2 ^ n - (W.card + q - 1)) ≤
        q * (2 ^ (n - r + 1) - 1) * (extSet W ρ).card := by
  intro q tree
  induction tree with
  | @halt q out =>
    intro W hxW _hWq ρ _hρ
    classical
    have hempty : (extSet W ρ).filter (fun π => hitFirst F W (coordPref (ρ ⟨targetX, hxW⟩))
        (DetQueryTree.halt (q := q) out) π) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro π _
      rintro ⟨pt, hpt, _⟩
      simp [DetQueryTree.queries] at hpt
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  | @query q pt next ih =>
    intro W hxW hWq ρ hρ
    classical
    set targetPref := coordPref (ρ ⟨targetX, hxW⟩)
    by_cases hptW : pt.1 ∈ W
    · -- Subcase 1: `pt.1 ∈ W`, so oracle answer `F (π pt.1) pt.2 = F (ρ ⟨pt.1, hptW⟩) pt.2` is fixed!
      let v0 := F (ρ ⟨pt.1, hptW⟩) pt.2
      have hhit_iff : ∀ π ∈ extSet W ρ,
          hitFirst F W targetPref (.query pt next) π ↔ hitFirst F W targetPref (next v0) π := by
        intro π hπ
        have hπpt : π pt.1 = ρ ⟨pt.1, hptW⟩ := (Finset.mem_filter.mp hπ).2 ⟨pt.1, hptW⟩
        unfold hitFirst
        simp only [DetQueryTree.queries, List.mem_cons, hπpt]
        constructor
        · rintro ⟨s, rfl | hs, hnotW, hpref⟩
          · exact absurd hptW hnotW
          · exact ⟨s, hs, hnotW, hpref⟩
        · rintro ⟨s, hs, hnotW, hpref⟩
          exact ⟨s, Or.inr hs, hnotW, hpref⟩
      have hfilter_eq :
          (extSet W ρ).filter (fun π => hitFirst F W targetPref (.query pt next) π) =
          (extSet W ρ).filter (fun π => hitFirst F W targetPref (next v0) π) := by
        ext π
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1, (hhit_iff π h.1).mp h.2⟩, fun h => ⟨h.1, (hhit_iff π h.1).mpr h.2⟩⟩
      rw [hfilter_eq]
      have hih := ih v0 W hxW (by omega) ρ hρ
      have hden_le : 2 ^ n - (W.card + (q + 1) - 1) ≤ 2 ^ n - (W.card + q - 1) := by omega
      calc ((extSet W ρ).filter (fun π => hitFirst F W targetPref (next v0) π)).card *
              (2 ^ n - (W.card + (q + 1) - 1))
          ≤ ((extSet W ρ).filter (fun π => hitFirst F W targetPref (next v0) π)).card *
              (2 ^ n - (W.card + q - 1)) := Nat.mul_le_mul_left _ hden_le
        _ ≤ q * (2 ^ (n - r + 1) - 1) * (extSet W ρ).card := hih
        _ ≤ (q + 1) * (2 ^ (n - r + 1) - 1) * (extSet W ρ).card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ q))
    · -- Subcase 2: `pt.1 ∉ W`, partition `extSet W ρ` by `c = π pt.1 ∈ rem`.
      let imgW : Finset (FiberCoord n r) := Finset.univ.image ρ
      let rem : Finset (FiberCoord n r) := Finset.univ \ imgW
      have himg_card : imgW.card = W.card := by
        rw [Finset.card_image_of_injective _ hρ, Finset.card_univ, Fintype.card_coe]
      have hrem_card : rem.card = 2 ^ n - W.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_fiberCoord n r hrn, himg_card]
      have hrem_pos : 0 < rem.card := by
        have : W.card < 2 ^ n := by omega
        omega
      obtain ⟨c0, hc0_mem⟩ := Finset.card_pos.mp hrem_pos
      let K : ℕ := (extSet (insert pt.1 W) (extendMap W ρ pt.1 c0)).card
      have hmem_rem_iff : ∀ c : FiberCoord n r, c ∈ rem ↔ ∀ u : W, ρ u ≠ c := by
        intro c
        simp [rem, imgW]
      have hK_eq : ∀ c ∈ rem, (extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).card = K := by
        intro c hc
        exact extSet_insert_card_eq W ρ pt.1 hptW c c0
          ((hmem_rem_iff c).mp hc) ((hmem_rem_iff c0).mp hc0_mem)
      have hpart_ext : extSet W ρ = rem.biUnion (fun c => extSet (insert pt.1 W) (extendMap W ρ pt.1 c)) := by
        ext π
        simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hπ
          refine ⟨π pt.1, ?_, ?_⟩
          · rw [hmem_rem_iff]
            intro u hu
            have : π u.1 = π pt.1 := (hπ u).trans hu
            exact hptW (π.injective this ▸ u.2)
          · intro u
            simp only [extendMap]
            by_cases hu : u.1 = pt.1
            · simp [hu]
            · simp only [hu, ↓reduceDIte]
              exact hπ ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩
        · rintro ⟨c, _, hπc⟩ u
          have hu := hπc ⟨u.1, Finset.mem_insert_of_mem u.2⟩
          have hne : u.1 ≠ pt.1 := fun h => hptW (h ▸ u.2)
          simpa [extendMap, hne] using hu
      have hdisj : Set.PairwiseDisjoint (rem : Set (FiberCoord n r))
          (fun c => extSet (insert pt.1 W) (extendMap W ρ pt.1 c)) := by
        intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro π h1 h2
        have e1 := (Finset.mem_filter.mp h1).2 ⟨pt.1, Finset.mem_insert_self pt.1 W⟩
        have e2 := (Finset.mem_filter.mp h2).2 ⟨pt.1, Finset.mem_insert_self pt.1 W⟩
        simp only [extendMap, ↓reduceDIte] at e1 e2
        exact hne (e1.symm.trans e2)
      have hExt_card : (extSet W ρ).card = rem.card * K := by
        rw [hpart_ext, Finset.card_biUnion hdisj]
        rw [Finset.sum_congr rfl hK_eq, Finset.sum_const, smul_eq_mul]
      -- Bound the filtered cardinality by summing over `c ∈ rem`
      have hfilt_card :
          ((extSet W ρ).filter (fun π => hitFirst F W targetPref (.query pt next) π)).card =
          ∑ c ∈ rem,
            ((extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).filter
              (fun π => hitFirst F W targetPref (.query pt next) π)).card := by
        rw [hpart_ext, Finset.filter_biUnion, Finset.card_biUnion]
        intro c₁ hc₁ c₂ hc₂ hne
        exact (hdisj hc₁ hc₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      let remBad := rem.filter (fun c => coordPref c = targetPref)
      let remGood := rem.filter (fun c => coordPref c ≠ targetPref)
      have hremBad_le : remBad.card ≤ 2 ^ (n - r + 1) - 1 := by
        let allMatch := Finset.univ.filter (fun c : FiberCoord n r => coordPref c = targetPref)
        have hsub : remBad ⊆ allMatch.erase (ρ ⟨targetX, hxW⟩) := by
          intro c hc
          rw [Finset.mem_erase, Finset.mem_filter]
          have hcm := Finset.mem_filter.mp hc
          refine ⟨?_, Finset.mem_univ _, hcm.2⟩
          intro heq
          exact ((hmem_rem_iff c).mp hcm.1 ⟨targetX, hxW⟩) heq.symm
        have hmem_all : ρ ⟨targetX, hxW⟩ ∈ allMatch := by
          simp [allMatch, targetPref]
        have hcard_er : (allMatch.erase (ρ ⟨targetX, hxW⟩)).card = 2 ^ (n - r + 1) - 1 := by
          rw [Finset.card_erase_of_mem hmem_all, card_coordPref_eq n r hr1 targetPref]
        exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_er)
      have hsplit_sum :
          ∑ c ∈ rem,
            ((extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).filter
              (fun π => hitFirst F W targetPref (.query pt next) π)).card =
          (∑ c ∈ remBad,
            ((extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).filter
              (fun π => hitFirst F W targetPref (.query pt next) π)).card) +
          (∑ c ∈ remGood,
            ((extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).filter
              (fun π => hitFirst F W targetPref (.query pt next) π)).card) := by
        rw [← Finset.sum_filter_add_sum_filter_not rem (fun c => coordPref c = targetPref)]
      -- Bound `remBad` part by `remBad.card * K`
      have hbad_sum :
          ∑ c ∈ remBad,
            ((extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).filter
              (fun π => hitFirst F W targetPref (.query pt next) π)).card ≤
          (2 ^ (n - r + 1) - 1) * K := by
        calc ∑ c ∈ remBad,
              ((extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).filter
                (fun π => hitFirst F W targetPref (.query pt next) π)).card
            ≤ ∑ c ∈ remBad, (extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).card :=
              Finset.sum_le_sum (fun c _ => Finset.card_filter_le _ _)
          _ = ∑ _c ∈ remBad, K := Finset.sum_congr rfl (fun c hc => hK_eq c (Finset.mem_filter.mp hc).1)
          _ = remBad.card * K := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (2 ^ (n - r + 1) - 1) * K := Nat.mul_le_mul_right K hremBad_le
      -- Bound `remGood` part by IH!
      have hgood_term : ∀ c ∈ remGood,
          ((extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).filter
            (fun π => hitFirst F W targetPref (.query pt next) π)).card *
            (2 ^ n - (W.card + (q + 1) - 1)) ≤
          q * (2 ^ (n - r + 1) - 1) * K := by
        intro c hc
        have hc_rem : c ∈ rem := (Finset.mem_filter.mp hc).1
        have hc_ne : coordPref c ≠ targetPref := (Finset.mem_filter.mp hc).2
        have hW'_card : (insert pt.1 W).card = W.card + 1 := Finset.card_insert_of_notMem hptW
        have hρ'_inj : Function.Injective (extendMap W ρ pt.1 c) := by
          intro u₁ u₂ heq
          unfold extendMap at heq
          by_cases h1 : u₁.1 = pt.1 <;> by_cases h2 : u₂.1 = pt.1
          · exact Subtype.ext (h1.trans h2.symm)
          · simp only [h1, h2, ↓reduceDIte] at heq
            exact absurd heq.symm ((hmem_rem_iff c).mp hc_rem _)
          · simp only [h1, h2, ↓reduceDIte] at heq
            exact absurd heq ((hmem_rem_iff c).mp hc_rem _)
          · simp only [h1, h2, ↓reduceDIte] at heq
            have hsub := hρ heq
            exact Subtype.ext (congrArg (fun w : ↥W => w.1) hsub)
        have hxW' : targetX ∈ insert pt.1 W := Finset.mem_insert_of_mem hxW
        have hpref_eq : coordPref (extendMap W ρ pt.1 c ⟨targetX, hxW'⟩) = targetPref := by
          have hne : targetX ≠ pt.1 := fun h => hptW (h ▸ hxW)
          simp [extendMap, hne, targetPref]
        have hfilt_eq :
            (extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).filter
              (fun π => hitFirst F W targetPref (.query pt next) π) =
            (extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).filter
              (fun π => hitFirst F (insert pt.1 W) (coordPref (extendMap W ρ pt.1 c ⟨targetX, hxW'⟩))
                (next (F c pt.2)) π) := by
          ext π
          simp only [Finset.mem_filter]
          refine and_congr_right (fun hπ => ?_)
          have hπpt : π pt.1 = c := by
            have := (Finset.mem_filter.mp hπ).2 ⟨pt.1, Finset.mem_insert_self pt.1 W⟩
            simpa [extendMap] using this
          rw [hpref_eq]
          unfold hitFirst
          simp only [DetQueryTree.queries, List.mem_cons, hπpt, Finset.mem_insert, not_or]
          constructor
          · rintro ⟨s, rfl | hs, hnotW, hpref⟩
            · exact absurd (hπpt ▸ hpref) hc_ne
            · refine ⟨s, hs, ⟨?_, hnotW⟩, hpref⟩
              intro hseq
              rw [hseq, hπpt] at hpref
              exact hc_ne hpref
          · rintro ⟨s, hs, ⟨_, hnotW⟩, hpref⟩
            exact ⟨s, Or.inr hs, hnotW, hpref⟩
        rw [hfilt_eq]
        have hih := ih (F c pt.2) (insert pt.1 W) hxW' (by rw [hW'_card]; omega)
          (extendMap W ρ pt.1 c) hρ'_inj
        have hidx_eq : 2 ^ n - ((insert pt.1 W).card + q - 1) = 2 ^ n - (W.card + (q + 1) - 1) := by
          rw [hW'_card]; omega
        rw [hidx_eq, hK_eq c hc_rem] at hih
        exact hih
      have hgood_sum :
          (∑ c ∈ remGood,
            ((extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).filter
              (fun π => hitFirst F W targetPref (.query pt next) π)).card) *
            (2 ^ n - (W.card + (q + 1) - 1)) ≤
          rem.card * (q * (2 ^ (n - r + 1) - 1) * K) := by
        rw [Finset.sum_mul]
        calc ∑ c ∈ remGood,
              ((extSet (insert pt.1 W) (extendMap W ρ pt.1 c)).filter
                (fun π => hitFirst F W targetPref (.query pt next) π)).card *
                (2 ^ n - (W.card + (q + 1) - 1))
            ≤ ∑ _c ∈ remGood, q * (2 ^ (n - r + 1) - 1) * K :=
              Finset.sum_le_sum hgood_term
          _ = remGood.card * (q * (2 ^ (n - r + 1) - 1) * K) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ rem.card * (q * (2 ^ (n - r + 1) - 1) * K) :=
              Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      have hden_le_rem : 2 ^ n - (W.card + (q + 1) - 1) ≤ rem.card := by
        rw [hrem_card]; omega
      rw [hfilt_card, hsplit_sum, Nat.add_mul, hExt_card]
      calc (∑ c ∈ remBad, _) * (2 ^ n - (W.card + (q + 1) - 1)) +
              (∑ c ∈ remGood, _) * (2 ^ n - (W.card + (q + 1) - 1))
          ≤ (2 ^ (n - r + 1) - 1) * K * rem.card + rem.card * (q * (2 ^ (n - r + 1) - 1) * K) :=
            Nat.add_le_add (Nat.mul_le_mul hbad_sum hden_le_rem) hgood_sum
        _ = (q + 1) * (2 ^ (n - r + 1) - 1) * (rem.card * K) := by ring

/-- Root corollary of Lemma 6: over ALL bijections `π : BitString n ≃ FiberCoord n r`,
    the number of bijections on which `tree` hits a fresh `x' ≠ targetX` with `a_{<r}(x') = a_{<r}(targetX)`
    satisfies `hits * (2^n - Q) ≤ Q * (2^(n-r+1) - 1) * |Equiv|`. -/
lemma bijection_hitFirst_root_le {n r T Q : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (hQ : Q < 2 ^ n)
    (F : FiberCoord n r → BitString n → ℝ) (targetX : BitString n) (tree : DetQueryTree n T Q) :
    open Classical in
    ((Finset.univ.filter (fun π : BitString n ≃ FiberCoord n r =>
      ∃ pt ∈ tree.queries (fun s => F (π s.1) s.2),
        pt.1 ≠ targetX ∧ coordPref (π pt.1) = coordPref (π targetX))).card : ℝ) *
      ((2 : ℝ) ^ n - (Q : ℝ)) ≤
      (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) * (Fintype.card (BitString n ≃ FiberCoord n r) : ℝ) := by
  classical
  let ρc : FiberCoord n r → ({targetX} : Finset (BitString n)) → FiberCoord n r := fun c _ => c
  have hpart : (Finset.univ : Finset (BitString n ≃ FiberCoord n r)) =
      Finset.univ.biUnion (fun c : FiberCoord n r => extSet {targetX} (ρc c)) := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, extSet, Finset.mem_filter, true_iff]
    refine ⟨π targetX, fun u => ?_⟩
    have hu : u.1 = targetX := Finset.mem_singleton.mp u.2
    rw [hu]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (FiberCoord n r)) : Set (FiberCoord n r))
      (fun c => extSet {targetX} (ρc c)) := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h1 h2
    have e1 := (Finset.mem_filter.mp h1).2 ⟨targetX, Finset.mem_singleton_self targetX⟩
    have e2 := (Finset.mem_filter.mp h2).2 ⟨targetX, Finset.mem_singleton_self targetX⟩
    exact hne (e1.symm.trans e2)
  have hnat :
      (Finset.univ.filter (fun π : BitString n ≃ FiberCoord n r =>
        ∃ pt ∈ tree.queries (fun s => F (π s.1) s.2),
          pt.1 ≠ targetX ∧ coordPref (π pt.1) = coordPref (π targetX))).card * (2 ^ n - Q) ≤
      Q * (2 ^ (n - r + 1) - 1) * Fintype.card (BitString n ≃ FiberCoord n r) := by
    conv_lhs => rw [hpart, Finset.filter_biUnion, Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne =>
      (hdisj hc₁ hc₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have htot : Fintype.card (BitString n ≃ FiberCoord n r) =
        ∑ c : FiberCoord n r, (extSet {targetX} (ρc c)).card := by
      rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
    rw [htot, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum (fun c _ => ?_)
    have hρ_inj : Function.Injective (ρc c) := by
      intro u₁ u₂ _
      exact Subtype.ext ((Finset.mem_singleton.mp u₁.2).trans (Finset.mem_singleton.mp u₂.2).symm)
    have hbound := bijection_hitFirst_card_le hr1 hrn F targetX tree {targetX}
      (Finset.mem_singleton_self targetX) (by simp; omega) (ρc c) hρ_inj
    have h1 : ({targetX} : Finset (BitString n)).card + Q - 1 = Q := by simp
    rw [h1] at hbound
    refine le_trans (Nat.mul_le_mul_right _ (le_of_eq ?_)) hbound
    congr 1
    ext π
    simp only [Finset.mem_filter]
    refine and_congr_right (fun hπ => ?_)
    have hπt : π targetX = c := (Finset.mem_filter.mp hπ).2 ⟨targetX, Finset.mem_singleton_self targetX⟩
    simp [hitFirst, hπt, ρc]
  have hcast : (((Finset.univ.filter (fun π : BitString n ≃ FiberCoord n r =>
        ∃ pt ∈ tree.queries (fun s => F (π s.1) s.2),
          pt.1 ≠ targetX ∧ coordPref (π pt.1) = coordPref (π targetX))).card * (2 ^ n - Q) : ℕ) : ℝ) ≤
      ((Q * (2 ^ (n - r + 1) - 1) * Fintype.card (BitString n ≃ FiberCoord n r) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h1le : 1 ≤ 2 ^ (n - r + 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt hQ),
      Nat.cast_sub h1le] at hcast
  push_cast at hcast
  exact hcast

/-- Swap `(x', y') ↦ (y', x')` in every query of a `DetQueryTree` so `E_Y` reduces to `E_X`. -/
def DetQueryTree.swapQueries {n T : ℕ} : ∀ {q : ℕ}, DetQueryTree n T q → DetQueryTree n T q
  | _, .halt out => .halt out
  | _, .query pt next => .query (pt.2, pt.1) (fun v => (next v).swapQueries)

lemma DetQueryTree.queries_swapQueries {n T : ℕ} :
    ∀ {q : ℕ} (tree : DetQueryTree n T q) (f : State n → ℝ),
      tree.swapQueries.queries (fun s => f (s.2, s.1)) =
        (tree.queries f).map (fun pt => (pt.2, pt.1))
  | _, .halt _, _ => rfl
  | _, .query pt next, f => by
    simp only [DetQueryTree.swapQueries, DetQueryTree.queries, List.map_cons]
    congr 1
    exact DetQueryTree.queries_swapQueries (next (f pt)) f

/-- Lemma 6 (Full Adaptive Bijection-Symmetry Bound): for any fixed `(xy, tree)` with `Q < 2^n`,
    the fraction of instances `ω : Instance n r` on which `tree` queries a point in `G*(ω, xy) \ {xy}`
    is at most `2 * Q * (2^(n-r+1) - 1) / (2^n - Q)`. -/
lemma prob_hit_badRect_le (d r n T Q : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hQ : Q < 2 ^ n)
    (xy : State n) (tree : DetQueryTree n T Q) :
    open Classical in
    ((Finset.univ.filter (fun ω : Instance n r =>
      ∃ pt ∈ tree.queries (binaryLift d r n ω), pt ≠ xy ∧ badRect ω xy pt)).card : ℝ) *
      ((2 : ℝ) ^ n - (Q : ℝ)) ≤
      2 * (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) * (Fintype.card (Instance n r) : ℝ) := by
  classical
  -- Split `E_hit ⊆ E_X ∪ E_Y`
  let hitSet := Finset.univ.filter (fun ω : Instance n r =>
    ∃ pt ∈ tree.queries (binaryLift d r n ω), pt ≠ xy ∧ badRect ω xy pt)
  let hitX := Finset.univ.filter (fun ω : Instance n r =>
    ∃ pt ∈ tree.queries (binaryLift d r n ω), pt.1 ≠ xy.1 ∧ coordPref (ω.πA pt.1) = coordPref (ω.πA xy.1))
  let hitY := Finset.univ.filter (fun ω : Instance n r =>
    ∃ pt ∈ tree.queries (binaryLift d r n ω), pt.2 ≠ xy.2 ∧ coordPref (ω.πB pt.2) = coordPref (ω.πB xy.2))
  have hsub : hitSet ⊆ hitX ∪ hitY := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨pt, hpt, hne, hbad⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have hbadA : coordPref (ω.πA pt.1) = coordPref (ω.πA xy.1) := congrArg Prod.fst hbad
    have hbadB : coordPref (ω.πB pt.2) = coordPref (ω.πB xy.2) := congrArg Prod.snd hbad
    by_cases hx : pt.1 ≠ xy.1
    · exact Or.inl ⟨Finset.mem_univ _, pt, hpt, hx, hbadA⟩
    · push Not at hx
      have hy : pt.2 ≠ xy.2 := fun hy => hne (Prod.ext hx hy)
      exact Or.inr ⟨Finset.mem_univ _, pt, hpt, hy, hbadB⟩
  have hcard_le : (hitSet.card : ℝ) ≤ (hitX.card : ℝ) + (hitY.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le hitX hitY)
  have hcard_inst : (Fintype.card (Instance n r) : ℝ) =
      (Fintype.card (BitString n ≃ FiberCoord n r) : ℝ) *
      (Fintype.card (BitString n ≃ FiberCoord n r) : ℝ) *
      (Fintype.card (PrefixVec r → Bool) : ℝ) *
      (Fintype.card (SignVec r → SignVec r → Fin (2 ^ (n - r))) : ℝ) := by
    have hc : Fintype.card (Instance n r) =
        Fintype.card (BitString n ≃ FiberCoord n r) *
        Fintype.card (BitString n ≃ FiberCoord n r) *
        Fintype.card (PrefixVec r → Bool) *
        Fintype.card (SignVec r → SignVec r → Fin (2 ^ (n - r))) := by
      rw [Fintype.card_congr (instanceEquiv n r)]
      simp [Fintype.card_prod, mul_assoc]
    exact_mod_cast hc
  -- Bound `hitX` by conditioning on `(πB, τ, s)` and applying `bijection_hitFirst_root_le` to `πA`
  have hboundX : (hitX.card : ℝ) * ((2 : ℝ) ^ n - (Q : ℝ)) ≤
      (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) * (Fintype.card (Instance n r) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hsum :
        (∑ ω : Instance n r, if ∃ pt ∈ tree.queries (binaryLift d r n ω),
            pt.1 ≠ xy.1 ∧ coordPref (ω.πA pt.1) = coordPref (ω.πA xy.1) then (1 : ℝ) else 0) =
        ∑ πB : BitString n ≃ FiberCoord n r, ∑ τ : PrefixVec r → Bool,
          ∑ s : SignVec r → SignVec r → Fin (2 ^ (n - r)),
          ∑ πA : BitString n ≃ FiberCoord n r,
            if ∃ pt ∈ tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩),
              pt.1 ≠ xy.1 ∧ coordPref (πA pt.1) = coordPref (πA xy.1) then (1 : ℝ) else 0 := by
      let eX : Instance n r ≃
          (BitString n ≃ FiberCoord n r) × (PrefixVec r → Bool) ×
          (SignVec r → SignVec r → Fin (2 ^ (n - r))) × (BitString n ≃ FiberCoord n r) :=
        { toFun := fun ω => (ω.πB, ω.τ, ω.s, ω.πA)
          invFun := fun t => ⟨t.2.2.2, t.1, t.2.1, t.2.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h1 := Fintype.sum_equiv eX
        (fun ω : Instance n r => if ∃ pt ∈ tree.queries (binaryLift d r n ω),
          pt.1 ≠ xy.1 ∧ coordPref (ω.πA pt.1) = coordPref (ω.πA xy.1) then (1 : ℝ) else 0)
        (fun t =>
          if ∃ pt ∈ tree.queries (binaryLift d r n ⟨t.2.2.2, t.1, t.2.1, t.2.2.1⟩),
            pt.1 ≠ xy.1 ∧ coordPref (t.2.2.2 pt.1) = coordPref (t.2.2.2 xy.1) then (1 : ℝ) else 0)
        (fun _ => rfl)
      rw [h1]
      simp only [Fintype.sum_prod_type]
    have hstep : ∀ (πB : BitString n ≃ FiberCoord n r) (τ : PrefixVec r → Bool)
        (s : SignVec r → SignVec r → Fin (2 ^ (n - r))),
        (∑ πA : BitString n ≃ FiberCoord n r,
          if ∃ pt ∈ tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩),
            pt.1 ≠ xy.1 ∧ coordPref (πA pt.1) = coordPref (πA xy.1) then (1 : ℝ) else 0) *
          ((2 : ℝ) ^ n - (Q : ℝ)) ≤
        (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) * (Fintype.card (BitString n ≃ FiberCoord n r) : ℝ) := by
      intro πB τ s
      let F_A : FiberCoord n r → BitString n → ℝ := fun aφ y' =>
        binaryLiftCoords d r n τ s aφ (πB y')
      have hroot := bijection_hitFirst_root_le hr1 hrn hQ F_A xy.1 tree
      have hsum_eq :
          (∑ πA : BitString n ≃ FiberCoord n r,
            if ∃ pt ∈ tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩),
              pt.1 ≠ xy.1 ∧ coordPref (πA pt.1) = coordPref (πA xy.1) then (1 : ℝ) else 0) =
          (open Classical in
            ((Finset.univ.filter (fun πA : BitString n ≃ FiberCoord n r =>
              ∃ pt ∈ tree.queries (fun st => F_A (πA st.1) st.2),
                pt.1 ≠ xy.1 ∧ coordPref (πA pt.1) = coordPref (πA xy.1))).card : ℝ)) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun πA _ => ?_)
        have hfeq : binaryLift d r n ⟨πA, πB, τ, s⟩ = fun st => F_A (πA st.1) st.2 := rfl
        by_cases h : ∃ pt ∈ tree.queries (fun st => F_A (πA st.1) st.2),
            pt.1 ≠ xy.1 ∧ coordPref (πA pt.1) = coordPref (πA xy.1)
        · have h' : ∃ pt ∈ tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩),
              pt.1 ≠ xy.1 ∧ coordPref (πA pt.1) = coordPref (πA xy.1) := hfeq ▸ h
          simp [h, h']
        · have h' : ¬ ∃ pt ∈ tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩),
              pt.1 ≠ xy.1 ∧ coordPref (πA pt.1) = coordPref (πA xy.1) := hfeq ▸ h
          simp [h, h']
      rw [hsum_eq]
      exact hroot
    rw [hsum, Finset.sum_mul]
    have hle_top :
        ∑ πB : BitString n ≃ FiberCoord n r,
          (∑ τ : PrefixVec r → Bool,
            ∑ s : SignVec r → SignVec r → Fin (2 ^ (n - r)),
            ∑ πA : BitString n ≃ FiberCoord n r,
              if ∃ pt ∈ tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩),
                pt.1 ≠ xy.1 ∧ coordPref (πA pt.1) = coordPref (πA xy.1) then (1 : ℝ) else 0) *
            ((2 : ℝ) ^ n - (Q : ℝ)) ≤
        ∑ _πB : BitString n ≃ FiberCoord n r,
          ∑ _τ : PrefixVec r → Bool,
          ∑ _s : SignVec r → SignVec r → Fin (2 ^ (n - r)),
            (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) * (Fintype.card (BitString n ≃ FiberCoord n r) : ℝ) := by
      refine Finset.sum_le_sum (fun πB _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun τ _ => ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun s _ => hstep πB τ s)
    refine le_trans hle_top ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard_inst]; ring_nf; exact le_rfl
  -- Bound `hitY` symmetrically by conditioning on `(πA, τ, s)` and using `tree.swapQueries`
  have hboundY : (hitY.card : ℝ) * ((2 : ℝ) ^ n - (Q : ℝ)) ≤
      (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) * (Fintype.card (Instance n r) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hsum :
        (∑ ω : Instance n r, if ∃ pt ∈ tree.queries (binaryLift d r n ω),
            pt.2 ≠ xy.2 ∧ coordPref (ω.πB pt.2) = coordPref (ω.πB xy.2) then (1 : ℝ) else 0) =
        ∑ πA : BitString n ≃ FiberCoord n r, ∑ τ : PrefixVec r → Bool,
          ∑ s : SignVec r → SignVec r → Fin (2 ^ (n - r)),
          ∑ πB : BitString n ≃ FiberCoord n r,
            if ∃ pt ∈ tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩),
              pt.2 ≠ xy.2 ∧ coordPref (πB pt.2) = coordPref (πB xy.2) then (1 : ℝ) else 0 := by
      let eY : Instance n r ≃
          (BitString n ≃ FiberCoord n r) × (PrefixVec r → Bool) ×
          (SignVec r → SignVec r → Fin (2 ^ (n - r))) × (BitString n ≃ FiberCoord n r) :=
        { toFun := fun ω => (ω.πA, ω.τ, ω.s, ω.πB)
          invFun := fun t => ⟨t.1, t.2.2.2, t.2.1, t.2.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h1 := Fintype.sum_equiv eY
        (fun ω : Instance n r => if ∃ pt ∈ tree.queries (binaryLift d r n ω),
          pt.2 ≠ xy.2 ∧ coordPref (ω.πB pt.2) = coordPref (ω.πB xy.2) then (1 : ℝ) else 0)
        (fun t =>
          if ∃ pt ∈ tree.queries (binaryLift d r n ⟨t.1, t.2.2.2, t.2.1, t.2.2.1⟩),
            pt.2 ≠ xy.2 ∧ coordPref (t.2.2.2 pt.2) = coordPref (t.2.2.2 xy.2) then (1 : ℝ) else 0)
        (fun _ => rfl)
      rw [h1]
      simp only [Fintype.sum_prod_type]
    have hstep : ∀ (πA : BitString n ≃ FiberCoord n r) (τ : PrefixVec r → Bool)
        (s : SignVec r → SignVec r → Fin (2 ^ (n - r))),
        (∑ πB : BitString n ≃ FiberCoord n r,
          if ∃ pt ∈ tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩),
            pt.2 ≠ xy.2 ∧ coordPref (πB pt.2) = coordPref (πB xy.2) then (1 : ℝ) else 0) *
          ((2 : ℝ) ^ n - (Q : ℝ)) ≤
        (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) * (Fintype.card (BitString n ≃ FiberCoord n r) : ℝ) := by
      intro πA τ s
      let F_B : FiberCoord n r → BitString n → ℝ := fun bψ x' =>
        binaryLiftCoords d r n τ s (πA x') bψ
      have hiff : ∀ πB : BitString n ≃ FiberCoord n r,
          (∃ pt ∈ tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩),
            pt.2 ≠ xy.2 ∧ coordPref (πB pt.2) = coordPref (πB xy.2)) ↔
          (∃ pt ∈ tree.swapQueries.queries (fun st => F_B (πB st.1) st.2),
            pt.1 ≠ xy.2 ∧ coordPref (πB pt.1) = coordPref (πB xy.2)) := by
        intro πB
        have hswap_q : tree.swapQueries.queries (fun st => F_B (πB st.1) st.2) =
            (tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩)).map (fun pt => (pt.2, pt.1)) :=
          DetQueryTree.queries_swapQueries tree (binaryLift d r n ⟨πA, πB, τ, s⟩)
        rw [hswap_q]
        constructor
        · rintro ⟨pt, hpt, hne, hpref⟩
          exact ⟨(pt.2, pt.1), List.mem_map_of_mem hpt, hne, hpref⟩
        · rintro ⟨pt', hpt', hne, hpref⟩
          rcases List.mem_map.mp hpt' with ⟨pt, hpt, rfl⟩
          exact ⟨pt, hpt, hne, hpref⟩
      have hroot := bijection_hitFirst_root_le hr1 hrn hQ F_B xy.2 tree.swapQueries
      have hsum_eq :
          (∑ πB : BitString n ≃ FiberCoord n r,
            if ∃ pt ∈ tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩),
              pt.2 ≠ xy.2 ∧ coordPref (πB pt.2) = coordPref (πB xy.2) then (1 : ℝ) else 0) =
          (open Classical in
            ((Finset.univ.filter (fun πB : BitString n ≃ FiberCoord n r =>
              ∃ pt ∈ tree.swapQueries.queries (fun st => F_B (πB st.1) st.2),
                pt.1 ≠ xy.2 ∧ coordPref (πB pt.1) = coordPref (πB xy.2))).card : ℝ)) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun πB _ => ?_)
        by_cases h : ∃ pt ∈ tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩),
            pt.2 ≠ xy.2 ∧ coordPref (πB pt.2) = coordPref (πB xy.2)
        · have h' := (hiff πB).mp h
          simp [h, h']
        · have h' : ¬ ∃ pt ∈ tree.swapQueries.queries (fun st => F_B (πB st.1) st.2),
              pt.1 ≠ xy.2 ∧ coordPref (πB pt.1) = coordPref (πB xy.2) :=
            fun hx => h ((hiff πB).mpr hx)
          simp [h, h']
      rw [hsum_eq]
      exact hroot
    rw [hsum, Finset.sum_mul]
    have hle_top :
        ∑ πA : BitString n ≃ FiberCoord n r,
          (∑ τ : PrefixVec r → Bool,
            ∑ s : SignVec r → SignVec r → Fin (2 ^ (n - r)),
            ∑ πB : BitString n ≃ FiberCoord n r,
              if ∃ pt ∈ tree.queries (binaryLift d r n ⟨πA, πB, τ, s⟩),
                pt.2 ≠ xy.2 ∧ coordPref (πB pt.2) = coordPref (πB xy.2) then (1 : ℝ) else 0) *
            ((2 : ℝ) ^ n - (Q : ℝ)) ≤
        ∑ _πA : BitString n ≃ FiberCoord n r,
          ∑ _τ : PrefixVec r → Bool,
          ∑ _s : SignVec r → SignVec r → Fin (2 ^ (n - r)),
            (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) * (Fintype.card (BitString n ≃ FiberCoord n r) : ℝ) := by
      refine Finset.sum_le_sum (fun πA _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun τ _ => ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun s _ => hstep πA τ s)
    refine le_trans hle_top ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard_inst]; ring_nf; exact le_rfl
  have hden_nn : 0 ≤ (2 : ℝ) ^ n - (Q : ℝ) := by
    have : (Q : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast le_of_lt hQ
    linarith
  calc (hitSet.card : ℝ) * ((2 : ℝ) ^ n - (Q : ℝ))
      ≤ ((hitX.card : ℝ) + (hitY.card : ℝ)) * ((2 : ℝ) ^ n - (Q : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le hden_nn
    _ = (hitX.card : ℝ) * ((2 : ℝ) ^ n - (Q : ℝ)) + (hitY.card : ℝ) * ((2 : ℝ) ^ n - (Q : ℝ)) := by ring
    _ ≤ 2 * (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) * (Fintype.card (Instance n r) : ℝ) := by linarith

/-! ## Section 7: Main Theorems (Theorems 1, 2, and `fe194_disproof`) -/

/-- Explicit lower bound on `rMax p η`: grows as `Ω_η(1 / ε²)` uniformly in `δ ∈ (0, 1]`. -/
lemma rMax_ge (p : SpecParams) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1 / 2) :
    min (16 / Real.log (6 / (1 - 2 * η))) (1 / p.δ) * (1 / p.ε ^ 2) - 1 ≤ (rMax p η : ℝ) := by
  unfold rMax
  have h1m2η : 0 < 1 - 2 * η := by linarith
  have h6gt1 : 1 < 6 / (1 - 2 * η) := by rw [one_lt_div h1m2η]; linarith
  have hlog_pos : 0 < Real.log (6 / (1 - 2 * η)) := Real.log_pos h6gt1
  have hγ_pos : 0 < stepGamma p.ε := by unfold stepGamma; positivity
  have hγ_le : stepGamma p.ε ≤ p.ε / 20 := stepGamma_le p.ε p.hε_pos
  have hγ_lt : stepGamma p.ε < 1 / 20 := stepGamma_lt_inv20 p.ε p.hε_pos p.hε_lt_one
  have h1 : 16 / Real.log (6 / (1 - 2 * η)) * (1 / p.ε ^ 2) - 1 ≤
      (Nat.floor ((1 / 2 - 2 * stepGamma p.ε) ^ 2 /
        (4 * (stepGamma p.ε) ^ 2 * Real.log (6 / (1 - 2 * η)))) : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((1 / 2 - 2 * stepGamma p.ε) ^ 2 /
      (4 * (stepGamma p.ε) ^ 2 * Real.log (6 / (1 - 2 * η))))
    have hnum_gt : (2 / 5 : ℝ) < 1 / 2 - 2 * stepGamma p.ε := by linarith
    have hnum_sq : (4 / 25 : ℝ) ≤ (1 / 2 - 2 * stepGamma p.ε) ^ 2 := by nlinarith
    have hγ_sq : (stepGamma p.ε) ^ 2 ≤ (p.ε / 20) ^ 2 := by nlinarith
    have hε2_pos : 0 < p.ε ^ 2 := pow_pos p.hε_pos 2
    have hratio : 16 / p.ε ^ 2 ≤ (1 / 2 - 2 * stepGamma p.ε) ^ 2 / (4 * (stepGamma p.ε) ^ 2) := by
      rw [div_le_div_iff₀ hε2_pos (by positivity)]
      have : 16 * (4 * (stepGamma p.ε) ^ 2) ≤ 16 * (4 * (p.ε / 20) ^ 2) := by nlinarith
      nlinarith
    have hdiv : 16 / Real.log (6 / (1 - 2 * η)) * (1 / p.ε ^ 2) ≤
        (1 / 2 - 2 * stepGamma p.ε) ^ 2 /
          (4 * (stepGamma p.ε) ^ 2 * Real.log (6 / (1 - 2 * η))) := by
      have hl : 16 / Real.log (6 / (1 - 2 * η)) * (1 / p.ε ^ 2) =
          (16 / p.ε ^ 2) / Real.log (6 / (1 - 2 * η)) := by ring
      have hr : (1 / 2 - 2 * stepGamma p.ε) ^ 2 /
          (4 * (stepGamma p.ε) ^ 2 * Real.log (6 / (1 - 2 * η))) =
          ((1 / 2 - 2 * stepGamma p.ε) ^ 2 / (4 * (stepGamma p.ε) ^ 2)) / Real.log (6 / (1 - 2 * η)) := by
        ring
      rw [hl, hr]
      exact div_le_div_of_nonneg_right hratio hlog_pos.le
    linarith
  have h2 : (1 / p.δ) * (1 / p.ε ^ 2) - 1 ≤ (conversationLen p / 2 : ℕ) := by
    have hT : 2 / (p.δ * p.ε ^ 2) ≤ (conversationLen p : ℝ) := Nat.le_ceil _
    have hdiv2 : (conversationLen p : ℝ) ≤ 2 * ((conversationLen p / 2 : ℕ) : ℝ) + 1 := by
      have : conversationLen p ≤ 2 * (conversationLen p / 2) + 1 := by omega
      exact_mod_cast this
    have heq : (1 / p.δ) * (1 / p.ε ^ 2) = (2 / (p.δ * p.ε ^ 2)) / 2 := by ring
    rw [heq]; linarith
  rw [Nat.cast_min]
  apply le_min
  · exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) 1) h1
  · exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) 1) h2

/-- Theorems 1 & 2(1) (Unconditional Exponential Worst-Case Oracle Lower Bound):
    for any valid `(p, rr)`, any `η < 1/2` with `ε ≤ (10/3)(1 - 2η)`, any `n ≥ r + d` with
    `1 ≤ r ≤ rMax p η`, every randomized centralized simulator achieving TV error `≤ η` on all
    `{0, 1}`-valued functions `f` under `Unif({0,1}^n × {0,1}^n)` must make at least
    `Q ≥ ((1 - 2η) / 24) · 2^r` worst-case queries to `f`. -/
theorem fe194_query_lower_bound (p : SpecParams) (rr : RoundingRule p)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1 / 2) (hε_eta : p.ε ≤ (10 / 3) * (1 - 2 * η))
    {r n Q : ℕ} (hr1 : 1 ≤ r) (hrd : r + stepExp p.ε ≤ n) (hrmax : r ≤ rMax p η)
    (sim : RandSimulator n (conversationLen p) Q)
    (hsim : ∀ f : State n → ℝ, (∀ s, f s = 0 ∨ f s = 1) → simTVError p rr n f sim ≤ η) :
    ((1 - 2 * η) / 24) * (2 : ℝ) ^ r ≤ (Q : ℝ) := by
  classical
  set d := stepExp p.ε
  have hd5 : 5 ≤ d := five_le_stepExp p.ε p.hε_pos p.hε_lt_one
  have hrn : r ≤ n := by omega
  have h2rT : 2 * r ≤ conversationLen p := by
    have : r ≤ conversationLen p / 2 := le_trans hrmax (min_le_right _ _)
    omega
  -- Trivial branch: if `2^(n - 1) ≤ Q`, then `Q ≥ 16 * 2^r ≥ ((1 - 2η) / 24) * 2^r`.
  by_cases hQbig : 2 ^ (n - 1) ≤ Q
  · have hpow : 16 * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (n - 1) := by
      have hnat : 16 * 2 ^ r ≤ 2 ^ (n - 1) := by
        calc 16 * 2 ^ r = 2 ^ 4 * 2 ^ r := by norm_num
          _ = 2 ^ (r + 4) := by rw [← pow_add, add_comm]
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    have hQr : (2 : ℝ) ^ (n - 1) ≤ (Q : ℝ) := by exact_mod_cast hQbig
    have hcoeff : (1 - 2 * η) / 24 ≤ 16 := by linarith
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    nlinarith
  push Not at hQbig
  have hQlt : Q < 2 ^ n := by
    have : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1)
    omega
  have hInst_pos : 0 < Fintype.card (Instance n r) := by
    have : Nonempty (Instance n r) := nonempty_instance n r hrn
    exact Fintype.card_pos
  have hInst_r : (0 : ℝ) < (Fintype.card (Instance n r) : ℝ) := Nat.cast_pos.mpr hInst_pos
  -- Normalized product weight over `Instance n r × State n × sim.Coin`
  let W : Instance n r × State n × sim.Coin → ℝ :=
    fun t => (1 / (Fintype.card (Instance n r) : ℝ)) * simWeight sim (t.2.1, t.2.2)
  have hW_nn : ∀ t, 0 ≤ W t := fun t => mul_nonneg (by positivity) (simWeight_nonneg sim _)
  have hW_sum : ∑ t : Instance n r × State n × sim.Coin, W t = 1 := by
    dsimp only [W]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ _ω : Instance n r,
        ∑ sc : State n × sim.Coin,
          (1 / (Fintype.card (Instance n r) : ℝ)) * simWeight sim (sc.1, sc.2) =
        1 / (Fintype.card (Instance n r) : ℝ) := by
      intro _ω
      rw [← Finset.mul_sum, simWeight_sum_one sim, mul_one]
    rw [Finset.sum_congr rfl (fun ω _ => hinner ω)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hInst_r.ne']
  -- Event 1: `Pr[¬ okEvent ω] ≤ η`
  have hprob_ok :
      ∑ t ∈ Finset.univ.filter (fun t : Instance n r × State n × sim.Coin =>
        ¬ okEvent d r n (conversationLen p) h2rT hr1 t.1 t.2.1
          ((sim.run t.2.2 t.2.1).eval (binaryLift d r n t.1))), W t ≤ η := by
    have hper : ∀ ω : Instance n r,
        ∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
          ¬ okEvent d r n (conversationLen p) h2rT hr1 ω sc.1
            ((sim.run sc.2 sc.1).eval (binaryLift d r n ω))), simWeight sim sc ≤ η := by
      intro ω
      have htv := hsim (binaryLift d r n ω) (binaryLift_is_binary d r n ω)
      let E : State n × (Fin (conversationLen p) → ℝ) → Prop :=
        fun sm => ¬ okEvent d r n (conversationLen p) h2rT hr1 ω sm.1 sm.2
      have habs := abs_sub_prob_le_tvDist
        (simWeight sim) (simWeight_nonneg sim) (simWeight_sum_one sim)
        (idealWeight p (unifPrior n) (conversationLen p))
        (idealWeight_nonneg p (unifPrior n) (unifPrior_nonneg n) (conversationLen p))
        (idealWeight_sum_one p (unifPrior n) (unifPrior_sum n) (conversationLen p))
        (fun sc => (sc.1, (sim.run sc.2 sc.1).eval (binaryLift d r n ω)))
        (fun sk => (sk.1, idealTranscript p rr (unifPrior n) (binaryLift d r n ω) (conversationLen p) sk.1 sk.2))
        E
      have hsim_le_abs :
          ∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
            ¬ okEvent d r n (conversationLen p) h2rT hr1 ω sc.1
              ((sim.run sc.2 sc.1).eval (binaryLift d r n ω))), simWeight sim sc ≤
          |∑ i ∈ Finset.univ.filter (fun i : State n × sim.Coin =>
              E (i.1, (sim.run i.2 i.1).eval (binaryLift d r n ω))), simWeight sim i -
           ∑ j ∈ Finset.univ.filter (fun j : State n × (Fin (conversationLen p) → Fin (2 * p.L + 1)) =>
              E (j.1, idealTranscript p rr (unifPrior n) (binaryLift d r n ω) (conversationLen p) j.1 j.2)),
              idealWeight p (unifPrior n) (conversationLen p) j| := by
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : State n × sim.Coin =>
            E (i.1, (sim.run i.2 i.1).eval (binaryLift d r n ω))), simWeight sim i =
            ∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
              ¬ okEvent d r n (conversationLen p) h2rT hr1 ω sc.1
                ((sim.run sc.2 sc.1).eval (binaryLift d r n ω))), simWeight sim sc := by
          congr 1
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : State n × (Fin (conversationLen p) → Fin (2 * p.L + 1)) =>
            E (j.1, idealTranscript p rr (unifPrior n) (binaryLift d r n ω) (conversationLen p) j.1 j.2)),
            idealWeight p (unifPrior n) (conversationLen p) j = 0 := by
          convert ideal_prob_not_okEvent_eq_zero p rr hr1 h2rT hrd ω using 1
        rw [h1, h2, sub_zero, abs_of_nonneg (Finset.sum_nonneg (fun sc _ => simWeight_nonneg sim sc))]
      unfold simTVError at htv
      exact le_trans (le_trans hsim_le_abs (by convert habs)) htv
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    calc ∑ ω : Instance n r, ∑ sc : State n × sim.Coin,
          (if ¬ okEvent d r n (conversationLen p) h2rT hr1 ω sc.1
              ((sim.run sc.2 sc.1).eval (binaryLift d r n ω)) then W (ω, sc) else 0)
        = ∑ ω : Instance n r, (1 / (Fintype.card (Instance n r) : ℝ)) *
            ∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
              ¬ okEvent d r n (conversationLen p) h2rT hr1 ω sc.1
                ((sim.run sc.2 sc.1).eval (binaryLift d r n ω))), simWeight sim sc := by
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun sc _ => by dsimp [W]; split_ifs <;> ring)
      _ ≤ ∑ _ω : Instance n r, (1 / (Fintype.card (Instance n r) : ℝ)) * η :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hper ω) (by positivity))
      _ = η := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hInst_r.ne']
  -- Event 2: `Pr[¬ okEvent ω'] ≤ η` via the measure-preserving involution `flipInstance`
  let flipAll : Instance n r × State n × sim.Coin ≃ Instance n r × State n × sim.Coin :=
    { toFun := fun t => (flipInstance t.1 t.2.1, t.2.1, t.2.2)
      invFun := fun t => (flipInstance t.1 t.2.1, t.2.1, t.2.2)
      left_inv := fun t => by simp [flipInstance_invol]
      right_inv := fun t => by simp [flipInstance_invol] }
  have hprob_ok_flip :
      ∑ t ∈ Finset.univ.filter (fun t : Instance n r × State n × sim.Coin =>
        ¬ okEvent d r n (conversationLen p) h2rT hr1 (flipInstance t.1 t.2.1) t.2.1
          ((sim.run t.2.2 t.2.1).eval (binaryLift d r n (flipInstance t.1 t.2.1)))), W t ≤ η := by
    have heq :
        ∑ t ∈ Finset.univ.filter (fun t : Instance n r × State n × sim.Coin =>
          ¬ okEvent d r n (conversationLen p) h2rT hr1 (flipInstance t.1 t.2.1) t.2.1
            ((sim.run t.2.2 t.2.1).eval (binaryLift d r n (flipInstance t.1 t.2.1)))), W t =
        ∑ t ∈ Finset.univ.filter (fun t : Instance n r × State n × sim.Coin =>
          ¬ okEvent d r n (conversationLen p) h2rT hr1 t.1 t.2.1
            ((sim.run t.2.2 t.2.1).eval (binaryLift d r n t.1))), W t := by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Fintype.sum_equiv flipAll _ _ (fun t => by rfl)
    rw [heq]; exact hprob_ok
  -- Event 3: `Pr[¬ gAlive] ≤ (1 - 2η) / 3` by Lemma 4
  have hprob_not_alive :
      ∑ t ∈ Finset.univ.filter (fun t : Instance n r × State n × sim.Coin =>
        ¬ gAlive d r (t.1.πA t.2.1.1).1 (t.1.πB t.2.1.2).1), W t ≤ (1 - 2 * η) / 3 := by
    have hper_ω : ∀ ω : Instance n r,
        ∑ xy ∈ Finset.univ.filter (fun xy : State n => ¬ gAlive d r (ω.πA xy.1).1 (ω.πB xy.2).1),
          unifPrior n xy =
        ((Finset.univ.filter (fun ab : SignVec r × SignVec r => ¬ gAlive d r ab.1 ab.2)).card : ℝ) /
          ((2 : ℝ) ^ r * (2 : ℝ) ^ r) := by
      intro ω
      let eAB : State n ≃ (SignVec r × SignVec r) × (Fin (2 ^ (n - r)) × Fin (2 ^ (n - r))) :=
        { toFun := fun xy => (((ω.πA xy.1).1, (ω.πB xy.2).1), ((ω.πA xy.1).2, (ω.πB xy.2).2))
          invFun := fun q => (ω.πA.symm (q.1.1, q.2.1), ω.πB.symm (q.1.2, q.2.2))
          left_inv := fun xy => by simp
          right_inv := fun q => by simp }
      rw [Finset.sum_filter]
      have h1 := Fintype.sum_equiv eAB
        (fun xy => if ¬ gAlive d r (ω.πA xy.1).1 (ω.πB xy.2).1 then unifPrior n xy else 0)
        (fun q => if ¬ gAlive d r q.1.1 q.1.2 then (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) else 0)
        (fun xy => rfl)
      rw [h1, Fintype.sum_prod_type]
      have hinner_ab : ∀ ab : SignVec r × SignVec r,
          ∑ _z : Fin (2 ^ (n - r)) × Fin (2 ^ (n - r)),
            (if ¬ gAlive d r ab.1 ab.2 then (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) else 0) =
          ((2 ^ (n - r) * 2 ^ (n - r) : ℕ) : ℝ) *
            (if ¬ gAlive d r ab.1 ab.2 then (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) else 0) := by
        intro ab
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl (fun ab _ => hinner_ab ab)]
      have hpull : ∑ ab : SignVec r × SignVec r,
          ((2 ^ (n - r) * 2 ^ (n - r) : ℕ) : ℝ) *
            (if ¬ gAlive d r ab.1 ab.2 then (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) else 0) =
          ((2 ^ (n - r) * 2 ^ (n - r) : ℕ) : ℝ) *
            ∑ ab ∈ Finset.univ.filter (fun ab : SignVec r × SignVec r => ¬ gAlive d r ab.1 ab.2),
              (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) := by
        rw [← Finset.mul_sum, ← Finset.sum_filter]
      rw [hpull, Finset.sum_const, nsmul_eq_mul]
      have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ r * (2 : ℝ) ^ (n - r) := by
        rw [← pow_add, Nat.add_sub_cancel' hrn]
      push_cast
      rw [hpow]
      have hne1 : ((2 : ℝ) ^ r) ≠ 0 := by positivity
      have hne2 : ((2 : ℝ) ^ (n - r)) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hsum :
        (∑ ω : Instance n r, ∑ sc : State n × sim.Coin,
          if ¬ gAlive d r (ω.πA sc.1.1).1 (ω.πB sc.1.2).1 then W (ω, sc) else 0) =
        ((Finset.univ.filter (fun ab : SignVec r × SignVec r => ¬ gAlive d r ab.1 ab.2)).card : ℝ) /
          ((2 : ℝ) ^ r * (2 : ℝ) ^ r) := by
      have hinner : ∀ ω : Instance n r,
          ∑ sc : State n × sim.Coin,
            (if ¬ gAlive d r (ω.πA sc.1.1).1 (ω.πB sc.1.2).1 then W (ω, sc) else 0) =
          (1 / (Fintype.card (Instance n r) : ℝ)) *
            (((Finset.univ.filter (fun ab : SignVec r × SignVec r => ¬ gAlive d r ab.1 ab.2)).card : ℝ) /
              ((2 : ℝ) ^ r * (2 : ℝ) ^ r)) := by
        intro ω
        rw [Fintype.sum_prod_type]
        have hcol : ∀ xy : State n,
            ∑ c : sim.Coin,
              (if ¬ gAlive d r (ω.πA xy.1).1 (ω.πB xy.2).1 then W (ω, xy, c) else 0) =
            (1 / (Fintype.card (Instance n r) : ℝ)) *
              (if ¬ gAlive d r (ω.πA xy.1).1 (ω.πB xy.2).1 then unifPrior n xy else 0) := by
          intro xy
          by_cases hg : gAlive d r (ω.πA xy.1).1 (ω.πB xy.2).1
          · simp [hg]
          · have h1 : ∀ c : sim.Coin,
                (if ¬ gAlive d r (ω.πA xy.1).1 (ω.πB xy.2).1 then W (ω, xy, c) else 0) =
                  (1 / (Fintype.card (Instance n r) : ℝ)) * unifPrior n xy * sim.w c := by
              intro c; simp only [hg, not_false_eq_true, ↓reduceIte, W, simWeight]; ring
            simp_rw [h1]
            rw [← Finset.mul_sum, sim.hw_sum, mul_one, ite_eq_left_iff.mpr (fun h => absurd hg h)]
        simp_rw [hcol]
        rw [← Finset.mul_sum, ← Finset.sum_filter, hper_ω ω]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hInst_r.ne']
    rw [hsum]
    exact prob_not_gAlive_le p η hη0 hη1 r hr1 hrmax
  -- Lower bound on `Pr[Diff]`:
  let DiffSet := Finset.univ.filter (fun t : Instance n r × State n × sim.Coin =>
    (sim.run t.2.2 t.2.1).eval (binaryLift d r n t.1) ≠
      (sim.run t.2.2 t.2.1).eval (binaryLift d r n (flipInstance t.1 t.2.1)))
  have hDiff_lb : (2 / 3) * (1 - 2 * η) ≤ ∑ t ∈ DiffSet, W t := by
    let B1 := Finset.univ.filter (fun t : Instance n r × State n × sim.Coin =>
      ¬ gAlive d r (t.1.πA t.2.1.1).1 (t.1.πB t.2.1.2).1)
    let B2 := Finset.univ.filter (fun t : Instance n r × State n × sim.Coin =>
      ¬ okEvent d r n (conversationLen p) h2rT hr1 t.1 t.2.1
        ((sim.run t.2.2 t.2.1).eval (binaryLift d r n t.1)))
    let B3 := Finset.univ.filter (fun t : Instance n r × State n × sim.Coin =>
      ¬ okEvent d r n (conversationLen p) h2rT hr1 (flipInstance t.1 t.2.1) t.2.1
        ((sim.run t.2.2 t.2.1).eval (binaryLift d r n (flipInstance t.1 t.2.1))))
    have hcover : ∀ t : Instance n r × State n × sim.Coin,
        t ∈ DiffSet ∨ t ∈ B1 ∨ t ∈ B2 ∨ t ∈ B3 := by
      intro t
      by_cases h1 : t ∈ B1
      · exact Or.inr (Or.inl h1)
      by_cases h2 : t ∈ B2
      · exact Or.inr (Or.inr (Or.inl h2))
      by_cases h3 : t ∈ B3
      · exact Or.inr (Or.inr (Or.inr h3))
      left
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro heq
      have hal : gAlive d r (t.1.πA t.2.1.1).1 (t.1.πB t.2.1.2).1 := by
        simpa [B1] using h1
      have hok1 : okEvent d r n (conversationLen p) h2rT hr1 t.1 t.2.1
          ((sim.run t.2.2 t.2.1).eval (binaryLift d r n t.1)) := by
        simpa [B2] using h2
      have hok2 : okEvent d r n (conversationLen p) h2rT hr1 (flipInstance t.1 t.2.1) t.2.1
          ((sim.run t.2.2 t.2.1).eval (binaryLift d r n t.1)) := by
        rw [heq]; simpa [B3] using h3
      set α := (t.1.πA t.2.1.1).1
      set β := (t.1.πB t.2.1.2).1
      set m2r := ((sim.run t.2.2 t.2.1).eval (binaryLift d r n t.1)) ⟨2 * r - 1, by omega⟩
      have hv_eq : walkVal d (flipInstance t.1 t.2.1).τ α β (2 * r - 1) =
          walkVal d t.1.τ α β (2 * r - 1) := by
        unfold walkVal
        congr 1
        exact_mod_cast walkValInt_congr_prefix d _ _ α α β β (2 * r - 1)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun h => by omega)
      have hs_neg : walkSign (flipInstance t.1 t.2.1).τ α β (2 * r - 1) =
          - walkSign t.1.τ α β (2 * r - 1) := by
        unfold walkSign
        have hlt : 2 * r - 1 < 2 * r := by omega
        have hne0 : 2 * r - 1 ≠ 0 := by omega
        have hodd : (2 * r - 1) % 2 ≠ 0 := by omega
        simp only [hlt, ↓reduceDIte, hne0, hodd, ↓reduceIte, flipInstance, α, β]
        rw [signVal_not]; ring
      unfold okEvent at hok1 hok2
      dsimp only at hok1 hok2
      have hok1' : (walkSign t.1.τ α β (2 * r - 1) = 1 ∧ walkVal d t.1.τ α β (2 * r - 1) < m2r) ∨
        (walkSign t.1.τ α β (2 * r - 1) = -1 ∧ m2r < walkVal d t.1.τ α β (2 * r - 1)) :=
        hok1.resolve_left (not_not.mpr hal)
      have hok2' : (walkSign (flipInstance t.1 t.2.1).τ α β (2 * r - 1) = 1 ∧
          walkVal d (flipInstance t.1 t.2.1).τ α β (2 * r - 1) < m2r) ∨
        (walkSign (flipInstance t.1 t.2.1).τ α β (2 * r - 1) = -1 ∧
          m2r < walkVal d (flipInstance t.1 t.2.1).τ α β (2 * r - 1)) :=
        hok2.resolve_left (not_not.mpr hal)
      rw [hv_eq, hs_neg] at hok2'
      rcases hok1' with ⟨hs1, hm1⟩ | ⟨hs1, hm1⟩ <;> rcases hok2' with ⟨hs2, hm2⟩ | ⟨hs2, hm2⟩ <;>
        linarith
    have hsum_ge : 1 ≤ (∑ t ∈ DiffSet, W t) + (∑ t ∈ B1, W t) + (∑ t ∈ B2, W t) + (∑ t ∈ B3, W t) := by
      rw [← hW_sum]
      calc ∑ t : Instance n r × State n × sim.Coin, W t
          ≤ ∑ t : Instance n r × State n × sim.Coin,
              ((if t ∈ DiffSet then W t else 0) + (if t ∈ B1 then W t else 0) +
               (if t ∈ B2 then W t else 0) + (if t ∈ B3 then W t else 0)) := by
            refine Finset.sum_le_sum (fun t _ => ?_)
            have hwt := hW_nn t
            rcases hcover t with h | h | h | h <;> simp only [h, ↓reduceIte] <;>
              split_ifs <;> linarith
        _ = (∑ t ∈ DiffSet, W t) + (∑ t ∈ B1, W t) + (∑ t ∈ B2, W t) + (∑ t ∈ B3, W t) := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    linarith
  -- Upper bound on `Pr[Diff]` from Lemmas 5(3) and 6:
  have hDiff_ub : ∑ t ∈ DiffSet, W t ≤ 2 * stepGamma p.ε + 8 * (Q : ℝ) / (2 : ℝ) ^ r := by
    let E_pt := Finset.univ.filter (fun t : Instance n r × State n × sim.Coin =>
      binaryLift d r n t.1 t.2.1 ≠ binaryLift d r n (flipInstance t.1 t.2.1) t.2.1)
    let E_hit := Finset.univ.filter (fun t : Instance n r × State n × sim.Coin =>
      ∃ pt ∈ (sim.run t.2.2 t.2.1).queries (binaryLift d r n t.1),
        pt ≠ t.2.1 ∧ badRect t.1 t.2.1 pt)
    have hsub : DiffSet ⊆ E_pt ∪ E_hit := by
      intro t ht
      have hne := (Finset.mem_filter.mp ht).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hpt : binaryLift d r n t.1 t.2.1 ≠ binaryLift d r n (flipInstance t.1 t.2.1) t.2.1
      · exact Or.inl ⟨Finset.mem_univ _, hpt⟩
      · right
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hnohit
        push Not at hpt hnohit
        apply hne
        apply DetQueryTree.eval_eq_of_queries_agree
        intro qpt hqpt
        by_cases hqeq : qpt = t.2.1
        · rw [hqeq]; exact hpt
        · exact (binaryLift_flipInstance_eq_outside d r n t.1 t.2.1 qpt (hnohit qpt hqpt hqeq)).symm
    have hle_union : ∑ t ∈ DiffSet, W t ≤ (∑ t ∈ E_pt, W t) + (∑ t ∈ E_hit, W t) := by
      have h1 : ∑ t ∈ DiffSet, W t ≤ ∑ t ∈ E_pt ∪ E_hit, W t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hW_nn t)
      have h2 := Finset.sum_union_inter (s₁ := E_pt) (s₂ := E_hit) (f := W)
      have h3 : 0 ≤ ∑ t ∈ E_pt ∩ E_hit, W t := Finset.sum_nonneg (fun t _ => hW_nn t)
      linarith
    -- Bound `∑ E_pt` by `2 * γ` using `prob_flip_disagree_at_point_le`
    have hpt_ub : ∑ t ∈ E_pt, W t ≤ 2 * stepGamma p.ε := by
      rw [Finset.sum_filter]
      have hfac :
          ∑ t : Instance n r × State n × sim.Coin,
            (if binaryLift d r n t.1 t.2.1 ≠ binaryLift d r n (flipInstance t.1 t.2.1) t.2.1
             then W t else 0) =
          (1 / ((Fintype.card (Instance n r) : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n))) *
            ((Finset.univ.filter (fun p : Instance n r × State n =>
              binaryLift d r n p.1 p.2 ≠ binaryLift d r n (flipInstance p.1 p.2) p.2)).card : ℝ) := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ ω : Instance n r,
            ∑ sc : State n × sim.Coin,
              (if binaryLift d r n ω sc.1 ≠ binaryLift d r n (flipInstance ω sc.1) sc.1
               then W (ω, sc) else 0) =
            (1 / ((Fintype.card (Instance n r) : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n))) *
              ∑ xy : State n,
                if binaryLift d r n ω xy ≠ binaryLift d r n (flipInstance ω xy) xy then (1 : ℝ) else 0 := by
          intro ω
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun xy _ => ?_)
          by_cases h : binaryLift d r n ω xy = binaryLift d r n (flipInstance ω xy) xy
          · simp [h]
          · have h1 : ∀ c : sim.Coin,
                (if binaryLift d r n ω xy ≠ binaryLift d r n (flipInstance ω xy) xy
                 then W (ω, xy, c) else 0) =
                (1 / ((Fintype.card (Instance n r) : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n))) * sim.w c := by
              intro c
              simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, W, simWeight, unifPrior]
              ring
            simp_rw [h1]
            rw [← Finset.mul_sum, sim.hw_sum, mul_one,
                ite_eq_left_iff.mpr (fun heq => absurd h heq), mul_one]
        rw [Finset.sum_congr rfl (fun ω _ => hinner ω), ← Finset.mul_sum]
        congr 1
        have hprod :
            (∑ ω : Instance n r, ∑ xy : State n,
              if binaryLift d r n ω xy ≠ binaryLift d r n (flipInstance ω xy) xy then (1 : ℝ) else 0) =
            ∑ p : Instance n r × State n,
              if binaryLift d r n p.1 p.2 ≠ binaryLift d r n (flipInstance p.1 p.2) p.2 then (1 : ℝ) else 0 :=
          (Fintype.sum_prod_type (fun p : Instance n r × State n =>
            if binaryLift d r n p.1 p.2 ≠ binaryLift d r n (flipInstance p.1 p.2) p.2 then (1 : ℝ) else 0)).symm
        rw [hprod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hfac]
      have hcard := prob_flip_disagree_at_point_le d r n hd5 hr1 hrd
      have hden : (0 : ℝ) < (Fintype.card (Instance n r) : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by positivity
      calc (1 / ((Fintype.card (Instance n r) : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n))) * _
          ≤ (1 / ((Fintype.card (Instance n r) : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n))) *
              ((2 / (2 : ℝ) ^ d) * (Fintype.card (Instance n r) : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = 2 * stepGamma p.ε := by
            unfold stepGamma; dsimp only [d]; field_simp [hden.ne']
    -- Bound `∑ E_hit` by `8 * Q / 2^r` using `prob_hit_badRect_le`
    have hhit_ub : ∑ t ∈ E_hit, W t ≤ 8 * (Q : ℝ) / (2 : ℝ) ^ r := by
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n - (Q : ℝ) := by
        have : (Q : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hQlt
        linarith
      have hden_ge : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n - (Q : ℝ) := by
        have h1 : (Q : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast le_of_lt hQbig
        have h2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
          rw [pow_succ]; ring
        linarith
      have hratio : 2 * (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) / ((2 : ℝ) ^ n - (Q : ℝ)) ≤
          8 * (Q : ℝ) / (2 : ℝ) ^ r := by
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        have hpow : (2 : ℝ) ^ (n - r + 1) * (2 : ℝ) ^ r = 4 * (2 : ℝ) ^ (n - 1) := by
          have hnat : 2 ^ (n - r + 1) * 2 ^ r = 4 * 2 ^ (n - 1) := by
            rw [← pow_add]
            have : (4 : ℕ) * 2 ^ (n - 1) = 2 ^ 2 * 2 ^ (n - 1) := by norm_num
            rw [this, ← pow_add]
            congr 1; omega
          exact_mod_cast hnat
        have h1 : 2 * (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) * (2 : ℝ) ^ r ≤
            2 * (Q : ℝ) * (2 : ℝ) ^ (n - r + 1) * (2 : ℝ) ^ r := by
          have : (0 : ℝ) ≤ 2 * (Q : ℝ) * (2 : ℝ) ^ r := by positivity
          nlinarith
        calc 2 * (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) * (2 : ℝ) ^ r
            ≤ 2 * (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) * (2 : ℝ) ^ r) := by linarith
          _ = 8 * (Q : ℝ) * (2 : ℝ) ^ (n - 1) := by rw [hpow]; ring
          _ ≤ 8 * (Q : ℝ) * ((2 : ℝ) ^ n - (Q : ℝ)) :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ sc : State n × sim.Coin,
          ∑ ω : Instance n r,
            (if ∃ pt ∈ (sim.run sc.2 sc.1).queries (binaryLift d r n ω),
              pt ≠ sc.1 ∧ badRect ω sc.1 pt
             then W (ω, sc) else 0) ≤
          simWeight sim sc * (8 * (Q : ℝ) / (2 : ℝ) ^ r) := by
        intro sc
        have hconst_w :
            (∑ ω : Instance n r,
              if ∃ pt ∈ (sim.run sc.2 sc.1).queries (binaryLift d r n ω),
                pt ≠ sc.1 ∧ badRect ω sc.1 pt
              then W (ω, sc) else 0) =
            ((Finset.univ.filter (fun ω : Instance n r =>
              ∃ pt ∈ (sim.run sc.2 sc.1).queries (binaryLift d r n ω),
                pt ≠ sc.1 ∧ badRect ω sc.1 pt)).card : ℝ) *
              ((1 / (Fintype.card (Instance n r) : ℝ)) * simWeight sim sc) := by
          dsimp only [W]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hconst_w]
        have hprob := prob_hit_badRect_le d r n (conversationLen p) Q hr1 hrn hQlt sc.1 (sim.run sc.2 sc.1)
        have hcard_le : ((Finset.univ.filter (fun ω : Instance n r =>
            ∃ pt ∈ (sim.run sc.2 sc.1).queries (binaryLift d r n ω),
              pt ≠ sc.1 ∧ badRect ω sc.1 pt)).card : ℝ) / (Fintype.card (Instance n r) : ℝ) ≤
            2 * (Q : ℝ) * ((2 : ℝ) ^ (n - r + 1) - 1) / ((2 : ℝ) ^ n - (Q : ℝ)) := by
          rw [div_le_div_iff₀ hInst_r hden_pos]
          convert hprob using 2
        have h1 : ((Finset.univ.filter (fun ω : Instance n r =>
            ∃ pt ∈ (sim.run sc.2 sc.1).queries (binaryLift d r n ω),
              pt ≠ sc.1 ∧ badRect ω sc.1 pt)).card : ℝ) *
            ((1 / (Fintype.card (Instance n r) : ℝ)) * simWeight sim sc) =
            simWeight sim sc * (((Finset.univ.filter (fun ω : Instance n r =>
              ∃ pt ∈ (sim.run sc.2 sc.1).queries (binaryLift d r n ω),
                pt ≠ sc.1 ∧ badRect ω sc.1 pt)).card : ℝ) / (Fintype.card (Instance n r) : ℝ)) := by
          ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left (le_trans hcard_le hratio) (simWeight_nonneg sim sc)
      calc ∑ sc : State n × sim.Coin, ∑ ω : Instance n r,
            (if ∃ pt ∈ (sim.run sc.2 sc.1).queries (binaryLift d r n ω),
              pt ≠ sc.1 ∧ badRect ω sc.1 pt then W (ω, sc) else 0)
          ≤ ∑ sc : State n × sim.Coin, simWeight sim sc * (8 * (Q : ℝ) / (2 : ℝ) ^ r) :=
            Finset.sum_le_sum (fun sc _ => hinner sc)
        _ = (∑ sc : State n × sim.Coin, simWeight sim sc) * (8 * (Q : ℝ) / (2 : ℝ) ^ r) := by
            rw [← Finset.sum_mul]
        _ = 8 * (Q : ℝ) / (2 : ℝ) ^ r := by rw [simWeight_sum_one sim, one_mul]
    linarith
  -- Combine lower and upper bounds on `Pr[Diff]`!
  have h2γ_le : 2 * stepGamma p.ε ≤ (1 - 2 * η) / 3 := by
    have h := stepGamma_le p.ε p.hε_pos
    linarith
  have h8Q : (1 - 2 * η) / 3 ≤ 8 * (Q : ℝ) / (2 : ℝ) ^ r := by linarith
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [le_div_iff₀ h2r_pos] at h8Q
  linarith

/-! ### Theorem 2(2): Expected (Las Vegas) Query Complexity Lower Bound -/

/-- Truncate a `DetQueryTree` to make at most `qLim` queries, halting with `defaultOut` if exceeded. -/
def DetQueryTree.truncate {n T : ℕ} (defaultOut : Fin T → ℝ) :
    ∀ {q : ℕ} (qLim : ℕ), DetQueryTree n T q → DetQueryTree n T qLim
  | _, _, .halt out => .halt out
  | _, 0, .query _ _ => .halt defaultOut
  | _, qLim + 1, .query pt next => .query pt (fun v => (next v).truncate defaultOut qLim)

lemma DetQueryTree.truncate_eval_eq_of_length_le {n T : ℕ} (defaultOut : Fin T → ℝ) :
    ∀ {q : ℕ} (qLim : ℕ) (t : DetQueryTree n T q) (f : State n → ℝ),
      (t.queries f).length ≤ qLim → (t.truncate defaultOut qLim).eval f = t.eval f
  | _, qLim, .halt _, _, _ => by cases qLim <;> rfl
  | _, 0, .query _ _, _, hlen => by simp [DetQueryTree.queries] at hlen
  | _, qLim + 1, .query pt next, f, hlen => by
    simp only [DetQueryTree.truncate, DetQueryTree.eval]
    apply DetQueryTree.truncate_eval_eq_of_length_le
    simp only [DetQueryTree.queries, List.length_cons] at hlen
    omega

/-- Expected number of `f`-queries made by `sim` under `Unif(State n)` and `sim`'s coins. -/
noncomputable def expectedQueries {n T Q : ℕ} (sim : RandSimulator n T Q) (f : State n → ℝ) : ℝ :=
  ∑ sc : State n × sim.Coin, simWeight sim sc * ((sim.run sc.2 sc.1).queries f).length

/-- Theorem 2(2) (Expected / Las Vegas Query Lower Bound):
    if `ε ≤ (5/3)(1 - 2η)` and `sim` has expected query count `≤ Q_bar` and TV error `≤ η`
    on all `{0,1}`-valued functions, then `Q_bar ≥ ((1 - 2η)² / 192) · 2^{r'}`. -/
theorem fe194_expected_query_lower_bound (p : SpecParams) (rr : RoundingRule p)
    (η Q_bar : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1 / 2) (hε_eta : p.ε ≤ (5 / 3) * (1 - 2 * η))
    (hQbar_nn : 0 ≤ Q_bar)
    {r n Q_cap : ℕ} (hr1 : 1 ≤ r) (hrd : r + stepExp p.ε ≤ n)
    (hrmax : r ≤ rMax p (η + (1 - 2 * η) / 4))
    (sim : RandSimulator n (conversationLen p) Q_cap)
    (hsim_tv : ∀ f : State n → ℝ, (∀ s, f s = 0 ∨ f s = 1) → simTVError p rr n f sim ≤ η)
    (hsim_q : ∀ f : State n → ℝ, (∀ s, f s = 0 ∨ f s = 1) → expectedQueries sim f ≤ Q_bar) :
    ((1 - 2 * η) ^ 2 / 192) * (2 : ℝ) ^ r ≤ Q_bar := by
  classical
  let η' : ℝ := η + (1 - 2 * η) / 4
  have hη'0 : 0 ≤ η' := by dsimp [η']; linarith
  have hη'1 : η' < 1 / 2 := by dsimp [η']; linarith
  have h1m2η : 0 < 1 - 2 * η := by linarith
  have hε_eta' : p.ε ≤ (10 / 3) * (1 - 2 * η') := by dsimp [η']; linarith
  let κ : ℝ := 4 / (1 - 2 * η)
  let Q_max : ℕ := Nat.floor (κ * Q_bar)
  let sim_trunc : RandSimulator n (conversationLen p) Q_max :=
    { Coin := sim.Coin
      w := sim.w
      hw_nonneg := sim.hw_nonneg
      hw_sum := sim.hw_sum
      run := fun c s => (sim.run c s).truncate (fun _ => 0) Q_max }
  have htrunc_tv : ∀ f : State n → ℝ, (∀ s, f s = 0 ∨ f s = 1) →
      simTVError p rr n f sim_trunc ≤ η' := by
    intro f hf
    unfold simTVError tvDist
    apply csSup_le
    · exact ⟨_, ⟨fun _ => False, rfl⟩⟩
    · rintro d ⟨E, rfl⟩
      have hsim_e := abs_sub_prob_le_tvDist
        (simWeight sim) (simWeight_nonneg sim) (simWeight_sum_one sim)
        (idealWeight p (unifPrior n) (conversationLen p))
        (idealWeight_nonneg p (unifPrior n) (unifPrior_nonneg n) (conversationLen p))
        (idealWeight_sum_one p (unifPrior n) (unifPrior_sum n) (conversationLen p))
        (fun sc => (sc.1, (sim.run sc.2 sc.1).eval f))
        (fun sk => (sk.1, idealTranscript p rr (unifPrior n) f (conversationLen p) sk.1 sk.2))
        E
      have hsim_le : |∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
            E (sc.1, (sim.run sc.2 sc.1).eval f)), simWeight sim sc -
          ∑ sk ∈ Finset.univ.filter (fun sk =>
            E (sk.1, idealTranscript p rr (unifPrior n) f (conversationLen p) sk.1 sk.2)),
            idealWeight p (unifPrior n) (conversationLen p) sk| ≤ η :=
        le_trans hsim_e (hsim_tv f hf)
      -- Truncation error bounded by Markov's inequality
      have hdiff_trunc :
          |∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
            E (sc.1, (sim_trunc.run sc.2 sc.1).eval f)), simWeight sim sc -
           ∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
            E (sc.1, (sim.run sc.2 sc.1).eval f)), simWeight sim sc| ≤ (1 - 2 * η) / 4 := by
        let Over := Finset.univ.filter (fun sc : State n × sim.Coin =>
          Q_max + 1 ≤ ((sim.run sc.2 sc.1).queries f).length)
        have hmarkov : ∑ sc ∈ Over, simWeight sim sc ≤ (1 - 2 * η) / 4 := by
          have h1 : ((Q_max + 1 : ℕ) : ℝ) * ∑ sc ∈ Over, simWeight sim sc ≤ expectedQueries sim f := by
            unfold expectedQueries
            rw [Finset.mul_sum]
            calc ∑ sc ∈ Over, ((Q_max + 1 : ℕ) : ℝ) * simWeight sim sc
                ≤ ∑ sc ∈ Over, simWeight sim sc * (((sim.run sc.2 sc.1).queries f).length : ℝ) := by
                  refine Finset.sum_le_sum (fun sc hsc => ?_)
                  have hge : ((Q_max + 1 : ℕ) : ℝ) ≤ (((sim.run sc.2 sc.1).queries f).length : ℝ) := by
                    exact_mod_cast (Finset.mem_filter.mp hsc).2
                  rw [mul_comm]
                  exact mul_le_mul_of_nonneg_left hge (simWeight_nonneg sim sc)
              _ ≤ ∑ sc : State n × sim.Coin,
                    simWeight sim sc * (((sim.run sc.2 sc.1).queries f).length : ℝ) :=
                  Finset.sum_le_univ_sum_of_nonneg (fun sc =>
                    mul_nonneg (simWeight_nonneg sim sc) (Nat.cast_nonneg _))
          have hlt : κ * Q_bar < ((Q_max + 1 : ℕ) : ℝ) := by
            push_cast; exact Nat.lt_floor_add_one (κ * Q_bar)
          have hQpos : (0 : ℝ) < ((Q_max + 1 : ℕ) : ℝ) := by positivity
          have h2 : ((Q_max + 1 : ℕ) : ℝ) * ∑ sc ∈ Over, simWeight sim sc ≤ Q_bar :=
            le_trans h1 (hsim_q f hf)
          have h3 : (∑ sc ∈ Over, simWeight sim sc) * κ * Q_bar ≤ Q_bar := by
            have hnn : 0 ≤ ∑ sc ∈ Over, simWeight sim sc :=
              Finset.sum_nonneg (fun sc _ => simWeight_nonneg sim sc)
            nlinarith
          by_cases hQb0 : Q_bar = 0
          · subst hQb0
            have h0 : ∑ sc ∈ Over, simWeight sim sc ≤ 0 := by nlinarith
            linarith
          · have hQb_pos : 0 < Q_bar := lt_of_le_of_ne hQbar_nn (Ne.symm hQb0)
            have h4 : (∑ sc ∈ Over, simWeight sim sc) * κ ≤ 1 := by nlinarith
            dsimp [κ] at h4
            rw [← mul_div_assoc, div_le_iff₀ h1m2η] at h4
            linarith
        have hpt_le : ∀ sc : State n × sim.Coin,
            |(if E (sc.1, (sim_trunc.run sc.2 sc.1).eval f) then simWeight sim sc else 0) -
             (if E (sc.1, (sim.run sc.2 sc.1).eval f) then simWeight sim sc else 0)| ≤
            if sc ∈ Over then simWeight sim sc else 0 := by
          intro sc
          by_cases hov : sc ∈ Over
          · simp only [hov, ↓reduceIte]
            have hw := simWeight_nonneg sim sc
            split_ifs <;> rw [abs_le] <;> constructor <;> linarith
          · simp only [hov, ↓reduceIte]
            have hle : ((sim.run sc.2 sc.1).queries f).length ≤ Q_max := by
              simp only [Over, Finset.mem_filter, Finset.mem_univ, true_and] at hov
              omega
            have heq : (sim_trunc.run sc.2 sc.1).eval f = (sim.run sc.2 sc.1).eval f :=
              DetQueryTree.truncate_eval_eq_of_length_le _ Q_max (sim.run sc.2 sc.1) f hle
            rw [heq, sub_self, abs_zero]
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        calc |∑ sc : State n × sim.Coin,
                ((if E (sc.1, (sim_trunc.run sc.2 sc.1).eval f) then simWeight sim sc else 0) -
                 (if E (sc.1, (sim.run sc.2 sc.1).eval f) then simWeight sim sc else 0))|
            ≤ ∑ sc : State n × sim.Coin,
                |(if E (sc.1, (sim_trunc.run sc.2 sc.1).eval f) then simWeight sim sc else 0) -
                 (if E (sc.1, (sim.run sc.2 sc.1).eval f) then simWeight sim sc else 0)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ sc : State n × sim.Coin, (if sc ∈ Over then simWeight sim sc else 0) :=
              Finset.sum_le_sum (fun sc _ => hpt_le sc)
          _ = ∑ sc ∈ Over, simWeight sim sc := by rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ ≤ (1 - 2 * η) / 4 := hmarkov
      have hsim_w_eq : simWeight sim_trunc = simWeight sim := rfl
      rw [hsim_w_eq]
      have htri := abs_add_le
        (∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
            E (sc.1, (sim_trunc.run sc.2 sc.1).eval f)), simWeight sim sc -
         ∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
            E (sc.1, (sim.run sc.2 sc.1).eval f)), simWeight sim sc)
        (∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
            E (sc.1, (sim.run sc.2 sc.1).eval f)), simWeight sim sc -
         ∑ sk ∈ Finset.univ.filter (fun sk =>
            E (sk.1, idealTranscript p rr (unifPrior n) f (conversationLen p) sk.1 sk.2)),
            idealWeight p (unifPrior n) (conversationLen p) sk)
      have hsum_id :
          (∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
              E (sc.1, (sim_trunc.run sc.2 sc.1).eval f)), simWeight sim sc -
           ∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
              E (sc.1, (sim.run sc.2 sc.1).eval f)), simWeight sim sc) +
          (∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
              E (sc.1, (sim.run sc.2 sc.1).eval f)), simWeight sim sc -
           ∑ sk ∈ Finset.univ.filter (fun sk =>
              E (sk.1, idealTranscript p rr (unifPrior n) f (conversationLen p) sk.1 sk.2)),
              idealWeight p (unifPrior n) (conversationLen p) sk) =
          ∑ sc ∈ Finset.univ.filter (fun sc : State n × sim.Coin =>
              E (sc.1, (sim_trunc.run sc.2 sc.1).eval f)), simWeight sim sc -
          ∑ sk ∈ Finset.univ.filter (fun sk =>
              E (sk.1, idealTranscript p rr (unifPrior n) f (conversationLen p) sk.1 sk.2)),
              idealWeight p (unifPrior n) (conversationLen p) sk := by ring
      rw [hsum_id] at htri
      dsimp [η']
      linarith
  have hlb := fe194_query_lower_bound p rr η' hη'0 hη'1 hε_eta' hr1 hrd hrmax sim_trunc htrunc_tv
  have hQmax_le : (Q_max : ℝ) ≤ κ * Q_bar := Nat.floor_le (by positivity)
  have hcomb : ((1 - 2 * η') / 24) * (2 : ℝ) ^ r ≤ (4 / (1 - 2 * η)) * Q_bar :=
    le_trans hlb hQmax_le
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (1 - 2 * η) / 4)
  have hrhs : ((1 - 2 * η) / 4) * ((4 / (1 - 2 * η)) * Q_bar) = Q_bar := by
    field_simp [h1m2η.ne']
  have hlhs : ((1 - 2 * η) / 4) * (((1 - 2 * η') / 24) * (2 : ℝ) ^ r) =
      ((1 - 2 * η) ^ 2 / 192) * (2 : ℝ) ^ r := by
    dsimp [η']; ring
  linarith

/-! ### Main Disproof Corollary: No `poly(n, 1/ε, 1/δ)` Black-Box Simulator Exists -/

/-- **FE-194 Disproof (`fe194_disproof`):**
    For any fixed constant simulation error threshold `η ∈ [0, 1/2)` and any polynomial
    bound `C · (n + ⌈1/ε⌉ + ⌈1/δ⌉ + 1)^deg`, there exist valid FE-194 parameters `p`
    (with `δ = 1`, `b ≥ log₂(200/ε)`, `L·2^(-b) ∈ [ε/50, ε/40]`) and private bit-length `n`
    such that for EVERY valid rounding rule `rr` (clamped or unclamped), NO randomized
    centralized simulator making `Q ≤ C · (n + ⌈1/ε⌉ + ⌈1/δ⌉ + 1)^deg` queries achieves
    total variation error `≤ η` across all `{0, 1}`-valued functions `f` under `Unif`. -/
theorem fe194_disproof (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1 / 2)
    (C : ℝ) (deg : ℕ) :
    ∃ (p : SpecParams) (n : ℕ),
      p.δ = 1 ∧
      ∀ (rr : RoundingRule p) (Q : ℕ),
        (Q : ℝ) ≤ C * ((n : ℝ) + (Nat.ceil (1 / p.ε) : ℝ) + (Nat.ceil (1 / p.δ) : ℝ) + 1) ^ deg →
        ∀ (sim : RandSimulator n (conversationLen p) Q),
          ∃ f : State n → ℝ,
            (∀ s, f s = 0 ∨ f s = 1) ∧ η < simTVError p rr n f sim := by
  have h1m2η : 0 < 1 - 2 * η := by linarith
  have h6gt1 : 1 < 6 / (1 - 2 * η) := by rw [one_lt_div h1m2η]; linarith
  have hlog6 : 0 < Real.log (6 / (1 - 2 * η)) := Real.log_pos h6gt1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c0 : ℝ := min (16 / Real.log (6 / (1 - 2 * η))) 1
  have hc0_pos : 0 < c0 := lt_min (div_pos (by norm_num) hlog6) (by norm_num)
  -- Pick a target round count `r0 ≥ 1` large enough that `((1 - 2η) / 24) * 2^r0` strictly beats
  -- `max C 1 * (4 * r0)^deg` via `pow_div_factorial_le_exp (deg + 1) (r0 * log 2)`.
  let Cpos : ℝ := max C 1
  have hCpos : 0 < Cpos := lt_of_lt_of_le (by norm_num) (le_max_right C 1)
  have hC_le : C ≤ Cpos := le_max_left C 1
  let B : ℝ := (24 / (1 - 2 * η)) * Cpos * (4 : ℝ) ^ deg * ((deg + 1).factorial : ℝ) /
      (Real.log 2) ^ (deg + 1)
  obtain ⟨r0, hr0_gt⟩ := exists_nat_gt (max B 10)
  have hr0_ge10 : 10 ≤ r0 := by
    have : (10 : ℝ) < (r0 : ℝ) := lt_of_le_of_lt (le_max_right B 10) hr0_gt
    exact_mod_cast le_of_lt this
  have hr0_gtB : B < (r0 : ℝ) := lt_of_le_of_lt (le_max_left B 10) hr0_gt
  -- Pick integer `M ≥ 2` large enough so `ε = 1 / M` satisfies `ε ≤ (10/3)(1 - 2η)` and `r0 ≤ rMax p η`
  -- AND `n = r0 + d ≤ 2 * r0` and `M ≤ r0`? Wait: set `r = rMax p η` instead so `r ≥ M^2 * c0 - 1`
  -- dominates BOTH `d` and `M`!
  let threshM : ℝ := max (max (3 / (10 * (1 - 2 * η))) (2 / c0)) (Real.sqrt (((r0 : ℝ) + 1) / c0) + 10)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max threshM 20)
  have hM_ge20 : 20 ≤ M := by
    have : (20 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_right threshM 20) hM_gt
    exact_mod_cast le_of_lt this
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_gt_thresh : threshM < (M : ℝ) := lt_of_le_of_lt (le_max_left threshM 20) hM_gt
  let ε : ℝ := 1 / (M : ℝ)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    dsimp [ε]; rw [div_lt_one hM_pos]; exact_mod_cast (show 1 < M by omega)
  obtain ⟨p, hpε, hpδ⟩ := exists_specParams ε 1 hε0 hε1 (by norm_num) le_rfl
  let r := rMax p η
  let d := stepExp p.ε
  let n := r + d
  have hε_eta : p.ε ≤ (10 / 3) * (1 - 2 * η) := by
    rw [hpε]; dsimp [ε]
    have h1 : 3 / (10 * (1 - 2 * η)) < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hM_gt_thresh
    rw [div_le_iff₀ hM_pos]
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have hr_ge_c0M2 : c0 * (M : ℝ) ^ 2 - 1 ≤ (r : ℝ) := by
    have hrm := rMax_ge p η hη0 hη1
    rw [hpε, hpδ] at hrm
    have h1 : 1 / ε ^ 2 = (M : ℝ) ^ 2 := by dsimp [ε]; field_simp [hM_pos.ne']
    have h2 : (1 : ℝ) / 1 = 1 := div_one 1
    rw [h1, h2] at hrm
    exact hrm
  have hr_ge_r0 : r0 ≤ r := by
    have hM_sq : ((r0 : ℝ) + 1) / c0 < (M : ℝ) ^ 2 := by
      have h1 : Real.sqrt (((r0 : ℝ) + 1) / c0) < (M : ℝ) := by
        have := lt_of_le_of_lt (le_max_right _ _) hM_gt_thresh
        linarith
      have hnn : 0 ≤ ((r0 : ℝ) + 1) / c0 := by positivity
      calc ((r0 : ℝ) + 1) / c0 = (Real.sqrt (((r0 : ℝ) + 1) / c0)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ < (M : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (((r0 : ℝ) + 1) / c0)]
    have hmul : (r0 : ℝ) + 1 < c0 * (M : ℝ) ^ 2 := by
      rwa [div_lt_iff₀ hc0_pos, mul_comm] at hM_sq
    have : (r0 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hr_ge_M : M ≤ r := by
    have hM2 : 2 / c0 < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hM_gt_thresh
    have h1 : 2 < c0 * (M : ℝ) := by rwa [div_lt_iff₀ hc0_pos, mul_comm] at hM2
    have h2 : 2 * (M : ℝ) ≤ c0 * (M : ℝ) ^ 2 := by nlinarith
    have h3 : (M : ℝ) ≤ (r : ℝ) := by
      have : (20 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge20
      linarith
    exact_mod_cast h3
  have hd_le_r : d ≤ r := by
    have hlt := stepExp_lt_double p.ε p.hε_pos p.hε_lt_one
    rw [hpε] at hlt
    have h40 : 40 / ε = 40 * (M : ℝ) := by dsimp [ε]; field_simp [hM_pos.ne']
    rw [h40] at hlt
    have h2d_le : (2 : ℝ) ^ d < 40 * (M : ℝ) := by dsimp [d]; rw [hpε]; exact hlt
    have hd_lt_2d : (d : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
    -- Actually `d ≤ 2 * M` is weaker; even better, since `2^d < 40 * M` and `M ≥ 20`:
    -- Wait: `d < 40 * M` doesn't immediately give `d ≤ M`, so use `d ≤ M` directly via `40 * M < 2^M`!
    have hpowM : 40 * M ≤ 2 ^ M := by
      have hstep : ∀ k : ℕ, 20 ≤ k → 40 * k ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          rw [pow_succ]
          omega
      exact hstep M hM_ge20
    have hd_lt_M : d < M := by
      by_contra hge
      push Not at hge
      have h1 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ d := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hge
      have h2 : 40 * (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast hpowM
      linarith
    omega
  refine ⟨p, n, hpδ, ?_⟩
  intro rr Q hQ_poly sim
  by_contra hno
  push Not at hno
  have hQ_lb := fe194_query_lower_bound p rr η hη0 hη1 hε_eta (by omega : 1 ≤ r) le_rfl le_rfl sim hno
  -- Show `C * (n + ⌈1/p.ε⌉ + ⌈1/p.δ⌉ + 1)^deg < ((1 - 2η) / 24) * 2^r`!
  have hceil_eps : (Nat.ceil (1 / p.ε) : ℝ) = (M : ℝ) := by
    rw [hpε]; dsimp [ε]
    have h1 : 1 / (1 / (M : ℝ)) = (M : ℝ) := by field_simp [hM_pos.ne']
    rw [h1, Nat.ceil_natCast]
  have hceil_del : (Nat.ceil (1 / p.δ) : ℝ) = 1 := by
    rw [hpδ]; norm_num
  have hbase_le : (n : ℝ) + (Nat.ceil (1 / p.ε) : ℝ) + (Nat.ceil (1 / p.δ) : ℝ) + 1 ≤ 4 * (r : ℝ) := by
    rw [hceil_eps, hceil_del]
    have hn_le : (n : ℝ) ≤ 2 * (r : ℝ) := by
      have : n ≤ 2 * r := by dsimp [n]; omega
      exact_mod_cast this
    have hM_le : (M : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge_M
    have hr_ge10 : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_trans hr0_ge10 hr_ge_r0
    linarith
  have hpoly_le : C * ((n : ℝ) + (Nat.ceil (1 / p.ε) : ℝ) + (Nat.ceil (1 / p.δ) : ℝ) + 1) ^ deg ≤
      Cpos * (4 * (r : ℝ)) ^ deg := by
    have hbase_nn : 0 ≤ (n : ℝ) + (Nat.ceil (1 / p.ε) : ℝ) + (Nat.ceil (1 / p.δ) : ℝ) + 1 := by positivity
    have hpow_le : ((n : ℝ) + (Nat.ceil (1 / p.ε) : ℝ) + (Nat.ceil (1 / p.δ) : ℝ) + 1) ^ deg ≤
        (4 * (r : ℝ)) ^ deg := pow_le_pow_left₀ hbase_nn hbase_le deg
    calc C * ((n : ℝ) + (Nat.ceil (1 / p.ε) : ℝ) + (Nat.ceil (1 / p.δ) : ℝ) + 1) ^ deg
        ≤ Cpos * ((n : ℝ) + (Nat.ceil (1 / p.ε) : ℝ) + (Nat.ceil (1 / p.δ) : ℝ) + 1) ^ deg :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ ≤ Cpos * (4 * (r : ℝ)) ^ deg :=
          mul_le_mul_of_nonneg_left hpow_le hCpos.le
  have hexp_gt : Cpos * (4 * (r : ℝ)) ^ deg < ((1 - 2 * η) / 24) * (2 : ℝ) ^ r := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have : 1 ≤ r := by omega
      exact Nat.cast_pos.mpr (by omega)
    have hr_gtB : B < (r : ℝ) := lt_of_lt_of_le hr0_gtB (by exact_mod_cast hr_ge_r0)
    have h2r_eq : (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    have hpow_exp := pow_div_factorial_le_exp (deg + 1) ((r : ℝ) * Real.log 2) (by positivity)
    rw [← h2r_eq] at hpow_exp
    have hfac_pos : (0 : ℝ) < ((deg + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hB_mul : (24 / (1 - 2 * η)) * Cpos * (4 : ℝ) ^ deg * ((deg + 1).factorial : ℝ) <
        (r : ℝ) * (Real.log 2) ^ (deg + 1) := by
      dsimp [B] at hr_gtB
      rw [div_lt_iff₀ (by positivity)] at hr_gtB
      linarith
    have hmul_rdeg := mul_lt_mul_of_pos_right hB_mul (by positivity : (0 : ℝ) < (r : ℝ) ^ deg)
    have hstep : Cpos * (4 * (r : ℝ)) ^ deg <
        ((1 - 2 * η) / 24) * (((r : ℝ) * Real.log 2) ^ (deg + 1) / ((deg + 1).factorial : ℝ)) := by
      rw [mul_pow, ← mul_div_assoc, lt_div_iff₀ hfac_pos]
      have hlhs : Cpos * ((4 : ℝ) ^ deg * (r : ℝ) ^ deg) * ((deg + 1).factorial : ℝ) =
          ((1 - 2 * η) / 24) * ((24 / (1 - 2 * η)) * Cpos * (4 : ℝ) ^ deg *
            ((deg + 1).factorial : ℝ) * (r : ℝ) ^ deg) := by
        field_simp [h1m2η.ne']
      have hrhs : ((1 - 2 * η) / 24) * ((r : ℝ) * Real.log 2) ^ (deg + 1) =
          ((1 - 2 * η) / 24) * ((r : ℝ) * (Real.log 2) ^ (deg + 1) * (r : ℝ) ^ deg) := by
        rw [mul_pow, pow_succ]; ring
      rw [hlhs, hrhs]
      exact mul_lt_mul_of_pos_left hmul_rdeg (by positivity)
    have hstep2 : ((1 - 2 * η) / 24) * (((r : ℝ) * Real.log 2) ^ (deg + 1) / ((deg + 1).factorial : ℝ)) ≤
        ((1 - 2 * η) / 24) * (2 : ℝ) ^ r :=
      mul_le_mul_of_nonneg_left hpow_exp (by positivity)
    linarith
  linarith

#print axioms FE194.fe194_ideal_agreement_on_hard_family
#print axioms FE194.fe194_query_lower_bound
#print axioms FE194.fe194_expected_query_lower_bound
#print axioms FE194.fe194_disproof

end FE194
