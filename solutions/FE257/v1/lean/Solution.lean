import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators
open MeasureTheory

namespace FE257

set_option linter.unusedSectionVars false

/-!
Section 1: Probability Simplex, Euclidean Norm, TV Distance, and Lemma 1
-/

/-- The probability simplex `Δ(X)` as a subspace of `X → ℝ`. -/
abbrev Simplex (X : Type*) [Fintype X] : Type _ :=
  { m : X → ℝ // (∀ x, 0 ≤ m x) ∧ ∑ x : X, m x = 1 }

section SimplexBasics

variable {X : Type*} [Fintype X]

lemma Simplex.nonneg (m : Simplex X) (x : X) : 0 ≤ m.1 x := m.2.1 x

lemma Simplex.sum_eq_one (m : Simplex X) : ∑ x : X, m.1 x = 1 := m.2.2

lemma Simplex.le_one (m : Simplex X) (x : X) : m.1 x ≤ 1 := by
  have h := Finset.single_le_sum (fun y _ => m.nonneg y) (Finset.mem_univ x)
  linarith [m.sum_eq_one]

/-- The simplex set `{m : X → ℝ | (∀ x, 0 ≤ m x) ∧ ∑ x, m x = 1}` is compact. -/
lemma isCompact_simplexSet :
    IsCompact { m : X → ℝ | (∀ x, 0 ≤ m x) ∧ ∑ x : X, m x = 1 } := by
  have hclosed : IsClosed { m : X → ℝ | (∀ x, 0 ≤ m x) ∧ ∑ x : X, m x = 1 } := by
    have h1 : IsClosed { m : X → ℝ | ∀ x, 0 ≤ m x } := by
      have : { m : X → ℝ | ∀ x, 0 ≤ m x } = ⋂ x : X, { m : X → ℝ | 0 ≤ m x } := by
        ext m; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed { m : X → ℝ | ∑ x : X, m x = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const
    exact h1.inter h2
  have hsub : { m : X → ℝ | (∀ x, 0 ≤ m x) ∧ ∑ x : X, m x = 1 } ⊆
      Set.Icc (0 : X → ℝ) (fun _ => 1) := by
    intro m hm
    refine ⟨fun x => hm.1 x, fun x => ?_⟩
    have h := Finset.single_le_sum (fun y _ => hm.1 y) (Finset.mem_univ x)
    linarith [hm.2]
  exact IsCompact.of_isClosed_subset isCompact_Icc hclosed hsub

instance instCompactSpaceSimplex : CompactSpace (Simplex X) :=
  isCompact_iff_compactSpace.mp isCompact_simplexSet

/-- Indicator (Dirac mass) of `x : X`. -/
def dirac [DecidableEq X] (x : X) : X → ℝ :=
  fun y => if y = x then 1 else 0

omit [Fintype X] in
@[simp] lemma dirac_self [DecidableEq X] (x : X) : dirac x x = 1 := by
  simp [dirac]

omit [Fintype X] in
@[simp] lemma dirac_ne [DecidableEq X] {x y : X} (h : y ≠ x) : dirac x y = 0 := by
  simp [dirac, h]

omit [Fintype X] in
lemma dirac_nonneg [DecidableEq X] (x y : X) : 0 ≤ dirac x y := by
  unfold dirac; split_ifs <;> norm_num

lemma sum_dirac [DecidableEq X] (x : X) : ∑ y : X, dirac x y = 1 := by
  simp [dirac]

lemma sum_dirac_mul [DecidableEq X] (x : X) (f : X → ℝ) :
    ∑ y : X, dirac x y * f y = f x := by
  simp [dirac]

/-- Point mass at `x` as an element of `Simplex X`. -/
def diracSimplex [DecidableEq X] (x : X) : Simplex X :=
  ⟨dirac x, fun y => dirac_nonneg x y, sum_dirac x⟩

instance instNonemptySimplex [Nonempty X] : Nonempty (Simplex X) := by
  classical
  exact ⟨diracSimplex (Classical.arbitrary X)⟩

/-- Empirical distribution of `n + 1` states in `X`. -/
noncomputable def empDist [DecidableEq X] {n : ℕ} (x : Fin (n + 1) → X) : Simplex X :=
  ⟨fun z => (∑ i : Fin (n + 1), dirac (x i) z) / (n + 1 : ℝ),
   fun z => div_nonneg (Finset.sum_nonneg fun i _ => dirac_nonneg (x i) z) (by positivity),
   by
     rw [← Finset.sum_div, Finset.sum_comm]
     have h : ∀ i : Fin (n + 1), ∑ z : X, dirac (x i) z = 1 := fun i => sum_dirac (x i)
     have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
     simp [h, hpos]⟩

/-- Squared Euclidean norm on `X → ℝ`. -/
def l2Sq (v : X → ℝ) : ℝ := ∑ x : X, (v x) ^ 2

/-- Euclidean norm on `X → ℝ`. -/
noncomputable def l2Norm (v : X → ℝ) : ℝ := Real.sqrt (l2Sq v)

/-- Total variation distance on `X → ℝ`. -/
noncomputable def tvDist (P Q : X → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ x : X, |P x - Q x|

lemma l2Sq_nonneg (v : X → ℝ) : 0 ≤ l2Sq v :=
  Finset.sum_nonneg fun x _ => sq_nonneg (v x)

lemma l2Norm_nonneg (v : X → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

lemma l2Norm_sq (v : X → ℝ) : (l2Norm v) ^ 2 = l2Sq v :=
  Real.sq_sqrt (l2Sq_nonneg v)

lemma l2Norm_zero : l2Norm (fun _ : X => (0 : ℝ)) = 0 := by
  simp [l2Norm, l2Sq]

lemma l2Norm_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (v : X → ℝ) :
    l2Norm (fun x => c * v x) = c * l2Norm v := by
  unfold l2Norm l2Sq
  have : (∑ x : X, (c * v x) ^ 2) = c ^ 2 * ∑ x : X, (v x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma l2Norm_add_le (u v : X → ℝ) :
    l2Norm (fun x => u x + v x) ≤ l2Norm u + l2Norm v := by
  have hcs : (∑ x : X, u x * v x) ^ 2 ≤ l2Sq u * l2Sq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hinner : ∑ x : X, u x * v x ≤ l2Norm u * l2Norm v := by
    have h1 : |∑ x : X, u x * v x| ≤ Real.sqrt (l2Sq u * l2Sq v) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    have h2 : Real.sqrt (l2Sq u * l2Sq v) = l2Norm u * l2Norm v := by
      rw [Real.sqrt_mul (l2Sq_nonneg u)]; rfl
    exact (le_abs_self _).trans (h1.trans_eq h2)
  have hsq : l2Sq (fun x => u x + v x) ≤ (l2Norm u + l2Norm v) ^ 2 := by
    have hexp : l2Sq (fun x => u x + v x) = l2Sq u + 2 * (∑ x : X, u x * v x) + l2Sq v := by
      unfold l2Sq
      have : ∀ x : X, (u x + v x) ^ 2 = (u x) ^ 2 + 2 * (u x * v x) + (v x) ^ 2 := fun x => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, add_sq, l2Norm_sq, l2Norm_sq]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v), hsq⟩

lemma l2Norm_sub_le (u v w : X → ℝ) :
    l2Norm (fun x => u x - w x) ≤ l2Norm (fun x => u x - v x) + l2Norm (fun x => v x - w x) := by
  have h : (fun x => u x - w x) = (fun x => (u x - v x) + (v x - w x)) := by
    ext x; ring
  rw [h]
  exact l2Norm_add_le _ _

lemma l2Norm_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → X → ℝ) :
    l2Norm (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, l2Norm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [l2Norm_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (l2Norm_add_le (f a) (fun x => ∑ i ∈ s, f i x)).trans (add_le_add le_rfl ih)

lemma abs_apply_le_l2Norm (v : X → ℝ) (x : X) : |v x| ≤ l2Norm v := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun y _ => sq_nonneg (v y)) (Finset.mem_univ x))

lemma l2Norm_le_sqrt_card_mul_dist (u v : X → ℝ) :
    l2Norm (fun x => u x - v x) ≤ Real.sqrt (Fintype.card X : ℝ) * dist u v := by
  unfold l2Norm l2Sq
  have hsum : ∑ x : X, (u x - v x) ^ 2 ≤ (Fintype.card X : ℝ) * (dist u v) ^ 2 := by
    calc
      ∑ x : X, (u x - v x) ^ 2 ≤ ∑ _x : X, (dist u v) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hx : |u x - v x| ≤ dist u v := by
          rw [← Real.dist_eq]
          exact dist_le_pi_dist u v x
        have hsq : |u x - v x| ^ 2 ≤ (dist u v) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hx 2
        simpa [sq_abs] using hsq
      _ = (Fintype.card X : ℝ) * (dist u v) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
  calc
    Real.sqrt (∑ x : X, (u x - v x) ^ 2)
        ≤ Real.sqrt ((Fintype.card X : ℝ) * (dist u v) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card X : ℝ) * dist u v := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq dist_nonneg]

lemma continuous_of_l2Lip {f : Simplex X → ℝ} (L : ℝ)
    (hf : ∀ m m' : Simplex X, |f m - f m'| ≤ L * l2Norm (fun x => m.1 x - m'.1 x)) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro m ε hε
  set C : ℝ := max L 0 * Real.sqrt (Fintype.card X : ℝ) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun m' hm' => ?_⟩
  rw [Real.dist_eq]
  have h1 : |f m' - f m| ≤ max L 0 * l2Norm (fun x => m'.1 x - m.1 x) :=
    (hf m' m).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (l2Norm_nonneg _))
  have h2 : l2Norm (fun x => m'.1 x - m.1 x) ≤ Real.sqrt (Fintype.card X : ℝ) * dist m' m :=
    l2Norm_le_sqrt_card_mul_dist m'.1 m.1
  have h3 : |f m' - f m| ≤ C * dist m' m := by
    calc
      |f m' - f m| ≤ max L 0 * (Real.sqrt (Fintype.card X : ℝ) * dist m' m) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (le_max_right L 0))
      _ = (max L 0 * Real.sqrt (Fintype.card X : ℝ)) * dist m' m := by ring
      _ ≤ C * dist m' m := by
        have : max L 0 * Real.sqrt (Fintype.card X : ℝ) ≤ C := by dsimp [C]; linarith
        exact mul_le_mul_of_nonneg_right this dist_nonneg
  calc
    |f m' - f m| ≤ C * dist m' m := h3
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hm' hC
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)

/-- Lemma 1(1): Total variation is bounded by `(√|X| / 2) * ‖P - Q‖₂`. -/
lemma lemma1_tv_le_l2 (P Q : X → ℝ) :
    tvDist P Q ≤ (Real.sqrt (Fintype.card X : ℝ) / 2) * l2Norm (fun x => P x - Q x) := by
  unfold tvDist l2Norm l2Sq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : X => (1 : ℝ)) (fun x => |P x - Q x|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hsqrt : ∑ x : X, |P x - Q x| ≤
      Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (∑ x : X, (P x - Q x) ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  linarith

/-- Lemma 1(2a): `‖δ_x - δ_y‖₂ = √2 · 1_{x ≠ y}`. -/
lemma lemma1_dirac_sub_dirac [DecidableEq X] (x y : X) :
    l2Norm (fun z => dirac x z - dirac y z) = Real.sqrt 2 * (if x = y then 0 else 1) := by
  by_cases hxy : x = y
  · subst hxy
    simp [l2Norm, l2Sq]
  · simp only [hxy, ↓reduceIte, mul_one]
    unfold l2Norm l2Sq
    congr 1
    have h1 : ∑ z : X, (dirac x z - dirac y z) ^ 2 =
        (dirac x x - dirac y x) ^ 2 + ∑ z ∈ Finset.univ.erase x, (dirac x z - dirac y z) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun z => (dirac x z - dirac y z) ^ 2)
        (Finset.mem_univ x)).symm
    have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩
    have h2 : ∑ z ∈ Finset.univ.erase x, (dirac x z - dirac y z) ^ 2 =
        (dirac x y - dirac y y) ^ 2 +
          ∑ z ∈ (Finset.univ.erase x).erase y, (dirac x z - dirac y z) ^ 2 :=
      (Finset.add_sum_erase (Finset.univ.erase x) (fun z => (dirac x z - dirac y z) ^ 2)
        hy_mem).symm
    have h3 : ∑ z ∈ (Finset.univ.erase x).erase y, (dirac x z - dirac y z) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      simp [dirac, hzx, hzy]
    rw [h1, h2, h3]
    simp [dirac, hxy, Ne.symm hxy]
    norm_num

/-- Identity: `‖δ_x - m‖₂² = 1 - 2 m(x) + ‖m‖₂²`. -/
lemma l2Sq_dirac_sub_simplex [DecidableEq X] (x : X) (m : Simplex X) :
    l2Sq (fun z => dirac x z - m.1 z) = 1 - 2 * m.1 x + l2Sq m.1 := by
  unfold l2Sq
  have hexp : ∀ z : X, (dirac x z - m.1 z) ^ 2 =
      (dirac x z) ^ 2 - 2 * (dirac x z * m.1 z) + (m.1 z) ^ 2 := fun z => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ z : X, (dirac x z) ^ 2 = 1 := by
    have : ∀ z : X, (dirac x z) ^ 2 = dirac x z := fun z => by
      unfold dirac; split_ifs <;> norm_num
    simp_rw [this]
    exact sum_dirac x
  rw [h1, sum_dirac_mul]

/-- Lemma 1(2b): `‖δ_x - m‖₂² ≤ 2` for all `x ∈ X` and `m ∈ Δ(X)`. -/
lemma lemma1_dirac_sub_simplex_sq_le_two [DecidableEq X] (x : X) (m : Simplex X) :
    l2Sq (fun z => dirac x z - m.1 z) ≤ 2 := by
  rw [l2Sq_dirac_sub_simplex]
  have hm2 : l2Sq m.1 ≤ 1 := by
    calc
      l2Sq m.1 = ∑ z : X, (m.1 z) ^ 2 := rfl
      _ ≤ ∑ z : X, m.1 z := Finset.sum_le_sum fun z _ => by
        have h0 := m.nonneg z
        have h1 := m.le_one z
        nlinarith
      _ = 1 := m.sum_eq_one
  have hx := m.nonneg x
  linarith

/-- Lemma 1(3a): `E_m[δ_Y - m] = 0`. -/
lemma lemma1_mean_zero [DecidableEq X] (m : Simplex X) (z : X) :
    ∑ y : X, m.1 y * (dirac y z - m.1 z) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, m.sum_eq_one, one_mul]
  have h : ∑ y : X, m.1 y * dirac y z = m.1 z := by
    have : ∀ y : X, m.1 y * dirac y z = if y = z then m.1 y else 0 := fun y => by
      unfold dirac
      by_cases hyz : y = z
      · subst hyz; simp
      · simp [hyz, Ne.symm hyz]
    simp_rw [this]
    simp
  rw [h, sub_self]

/-- Lemma 1(3b): `E_m[‖δ_Y - m‖₂²] = 1 - ‖m‖₂² ≤ 1`. -/
lemma lemma1_variance_eq [DecidableEq X] (m : Simplex X) :
    ∑ y : X, m.1 y * l2Sq (fun z => dirac y z - m.1 z) = 1 - l2Sq m.1 := by
  simp_rw [l2Sq_dirac_sub_simplex]
  have h1 : ∀ y : X, m.1 y * (1 - 2 * m.1 y + l2Sq m.1) =
      m.1 y - 2 * (m.1 y) ^ 2 + m.1 y * l2Sq m.1 := fun y => by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, m.sum_eq_one, one_mul]
  unfold l2Sq
  ring

lemma lemma1_variance_le_one [DecidableEq X] (m : Simplex X) :
    ∑ y : X, m.1 y * l2Sq (fun z => dirac y z - m.1 z) ≤ 1 := by
  rw [lemma1_variance_eq]
  linarith [l2Sq_nonneg m.1]

/-- Finite-space Jensen inequality for `Real.sqrt`. -/
lemma sum_mul_sqrt_le_sqrt_sum {Ω : Type*} [Fintype Ω] (w g : Ω → ℝ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hg : ∀ ω, 0 ≤ g ω) :
    ∑ ω, w ω * Real.sqrt (g ω) ≤ Real.sqrt (∑ ω, w ω * g ω) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => Real.sqrt (w ω)) (fun ω => Real.sqrt (w ω) * Real.sqrt (g ω))
  have h1 : ∀ ω, Real.sqrt (w ω) * (Real.sqrt (w ω) * Real.sqrt (g ω)) =
      w ω * Real.sqrt (g ω) := fun ω => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw0 ω)]
  have h2 : ∀ ω, (Real.sqrt (w ω)) ^ 2 = w ω := fun ω => Real.sq_sqrt (hw0 ω)
  have h3 : ∀ ω, (Real.sqrt (w ω) * Real.sqrt (g ω)) ^ 2 = w ω * g ω := fun ω => by
    rw [mul_pow, Real.sq_sqrt (hw0 ω), Real.sq_sqrt (hg ω)]
  simp_rw [h1, h2, h3, hw1, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Non-dependent product-of-sums identity `∑ x, ∏ i, f i (x i) = ∏ i, ∑ a, f i a`. -/
lemma sum_prod_eq_prod_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (f : ι → α → ℝ) :
    ∑ x : ι → α, ∏ i : ι, f i (x i) = ∏ i : ι, ∑ a : α, f i a :=
  (Fintype.prod_sum f).symm

/-- Equivalence between pairs of vectors and vectors of pairs. -/
def pairArrowEquiv (n : ℕ) (α : Type*) :
    ((Fin (n + 1) → α) × (Fin (n + 1) → α)) ≃ (Fin (n + 1) → α × α) where
  toFun p i := (p.1 i, p.2 i)
  invFun xy := (fun i => (xy i).1, fun i => (xy i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Marginalizing a product distribution to a single coordinate `j`. -/
lemma sum_prod_apply_single {β : Type*} [Fintype β] {n : ℕ}
    (p : Fin (n + 1) → Simplex β) (j : Fin (n + 1)) (g : β → ℝ) :
    ∑ v : Fin (n + 1) → β, (∏ i : Fin (n + 1), (p i).1 (v i)) * g (v j) =
      ∑ b : β, (p j).1 b * g b := by
  have hterm : ∀ v : Fin (n + 1) → β,
      (∏ i : Fin (n + 1), (p i).1 (v i)) * g (v j) =
        ∏ i : Fin (n + 1), (p i).1 (v i) * (if i = j then g (v i) else 1) := fun v => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [hterm]
  rw [sum_prod_eq_prod_sum (fun i b => (p i).1 b * (if i = j then g b else 1))]
  have hcoord : ∀ i : Fin (n + 1),
      (∑ b : β, (p i).1 b * (if i = j then g b else 1)) =
        if i = j then ∑ b : β, (p j).1 b * g b else 1 := fun i => by
    split_ifs with hij
    · subst hij; rfl
    · simp [(p i).sum_eq_one]
  simp_rw [hcoord, Finset.prod_ite_eq']
  simp

/-- Marginalizing a product distribution to two distinct coordinates `j₁ ≠ j₂`. -/
lemma sum_prod_apply_pair {β : Type*} [Fintype β] {n : ℕ}
    (p : Fin (n + 1) → Simplex β) {j₁ j₂ : Fin (n + 1)} (hne : j₁ ≠ j₂)
    (g₁ g₂ : β → ℝ) :
    ∑ v : Fin (n + 1) → β, (∏ i : Fin (n + 1), (p i).1 (v i)) * (g₁ (v j₁) * g₂ (v j₂)) =
      (∑ b : β, (p j₁).1 b * g₁ b) * (∑ b : β, (p j₂).1 b * g₂ b) := by
  have hterm : ∀ v : Fin (n + 1) → β,
      (∏ i : Fin (n + 1), (p i).1 (v i)) * (g₁ (v j₁) * g₂ (v j₂)) =
        ∏ i : Fin (n + 1),
          (p i).1 (v i) * (if i = j₁ then g₁ (v i) else if i = j₂ then g₂ (v i) else 1) := fun v => by
    rw [Finset.prod_mul_distrib]
    congr 1
    have hsplit : (∏ i : Fin (n + 1), if i = j₁ then g₁ (v i) else if i = j₂ then g₂ (v i) else 1) =
        g₁ (v j₁) * ∏ i ∈ Finset.univ.erase j₁,
          (if i = j₁ then g₁ (v i) else if i = j₂ then g₂ (v i) else 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
      simp
    rw [hsplit]
    congr 1
    have hrem : ∏ i ∈ Finset.univ.erase j₁,
          (if i = j₁ then g₁ (v i) else if i = j₂ then g₂ (v i) else 1) =
        ∏ i ∈ Finset.univ.erase j₁, (if i = j₂ then g₂ (v i) else 1) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : i ≠ j₁ := (Finset.mem_erase.mp hi).1
      simp [hi1]
    rw [hrem, Finset.prod_ite_eq']
    simp [Ne.symm hne]
  simp_rw [hterm]
  rw [sum_prod_eq_prod_sum (fun i b =>
    (p i).1 b * (if i = j₁ then g₁ b else if i = j₂ then g₂ b else 1))]
  have hcoord : ∀ i : Fin (n + 1),
      (∑ b : β, (p i).1 b * (if i = j₁ then g₁ b else if i = j₂ then g₂ b else 1)) =
        if i = j₁ then (∑ b : β, (p j₁).1 b * g₁ b)
        else if i = j₂ then (∑ b : β, (p j₂).1 b * g₂ b) else 1 := fun i => by
    split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; rfl
    · simp [(p i).sum_eq_one]
  simp_rw [hcoord]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
  simp only [↓reduceIte]
  congr 1
  have hrem : ∏ i ∈ Finset.univ.erase j₁,
        (if i = j₁ then ∑ b : β, (p j₁).1 b * g₁ b
         else if i = j₂ then ∑ b : β, (p j₂).1 b * g₂ b else 1) =
      ∏ i ∈ Finset.univ.erase j₁,
        (if i = j₂ then ∑ b : β, (p j₂).1 b * g₂ b else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi1 : i ≠ j₁ := (Finset.mem_erase.mp hi).1
    simp [hi1]
  rw [hrem, Finset.prod_ite_eq']
  simp [Ne.symm hne]

end SimplexBasics

/-!
Section 2: Explicit Maximal Coupling on Finite `X` (Lemma 2)
-/

section MaxCoupling

variable {X : Type*} [Fintype X]

lemma min_eq_half_add_sub_abs (a b : ℝ) :
    min a b = (a + b - |a - b|) / 2 := by
  cases le_total a b with
  | inl h =>
    rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  | inr h =>
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Overlap mass `θ(P, Q) = ∑_x min(P(x), Q(x))`. -/
def overlapMass (P Q : Simplex X) : ℝ :=
  ∑ x : X, min (P.1 x) (Q.1 x)

lemma overlapMass_eq_one_sub_tv (P Q : Simplex X) :
    overlapMass P Q = 1 - tvDist P.1 Q.1 := by
  unfold overlapMass tvDist
  simp_rw [min_eq_half_add_sub_abs, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, P.sum_eq_one, Q.sum_eq_one]
  ring

lemma overlapMass_nonneg (P Q : Simplex X) : 0 ≤ overlapMass P Q :=
  Finset.sum_nonneg fun x _ => le_min (P.nonneg x) (Q.nonneg x)

lemma overlapMass_le_one (P Q : Simplex X) : overlapMass P Q ≤ 1 := by
  calc
    overlapMass P Q ≤ ∑ x : X, P.1 x :=
      Finset.sum_le_sum fun x _ => min_le_left _ _
    _ = 1 := P.sum_eq_one

lemma tvDist_nonneg (P Q : X → ℝ) : 0 ≤ tvDist P Q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => abs_nonneg _)

lemma tvDist_le_one (P Q : Simplex X) : tvDist P.1 Q.1 ≤ 1 := by
  have h1 := overlapMass_eq_one_sub_tv P Q
  have h2 := overlapMass_nonneg P Q
  linarith

lemma eq_of_overlapMass_eq_one {P Q : Simplex X} (h : overlapMass P Q = 1) (x : X) :
    P.1 x = Q.1 x := by
  have htv : tvDist P.1 Q.1 = 0 := by
    have := overlapMass_eq_one_sub_tv P Q
    linarith
  have hsum : ∑ y : X, |P.1 y - Q.1 y| = 0 := by
    unfold tvDist at htv; linarith
  have hzero : |P.1 x - Q.1 x| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ => abs_nonneg _).mp hsum x (Finset.mem_univ x)
  linarith [abs_eq_zero.mp hzero]

variable [DecidableEq X]

/-- Explicit maximal coupling weight `Γ(P, Q)(x, y)`. -/
noncomputable def maxCouplingWeight (P Q : Simplex X) (p : X × X) : ℝ :=
  let w : X → ℝ := fun x => min (P.1 x) (Q.1 x)
  let θ : ℝ := overlapMass P Q
  if θ = 1 then
    if p.1 = p.2 then P.1 p.1 else 0
  else
    (if p.1 = p.2 then w p.1 else 0) + (P.1 p.1 - w p.1) * (Q.1 p.2 - w p.2) / (1 - θ)

lemma maxCouplingWeight_nonneg (P Q : Simplex X) (p : X × X) :
    0 ≤ maxCouplingWeight P Q p := by
  unfold maxCouplingWeight
  dsimp only
  split_ifs with hθ hxy
  · exact P.nonneg p.1
  · exact le_rfl
  · have hpos : 0 < 1 - overlapMass P Q :=
      sub_pos.mpr (lt_of_le_of_ne (overlapMass_le_one P Q) hθ)
    refine add_nonneg (le_min (P.nonneg _) (Q.nonneg _)) ?_
    exact div_nonneg
      (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _)))
      hpos.le
  · have hpos : 0 < 1 - overlapMass P Q :=
      sub_pos.mpr (lt_of_le_of_ne (overlapMass_le_one P Q) hθ)
    refine add_nonneg le_rfl ?_
    exact div_nonneg
      (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _)))
      hpos.le

lemma maxCouplingWeight_fst (P Q : Simplex X) (x : X) :
    ∑ y : X, maxCouplingWeight P Q (x, y) = P.1 x := by
  unfold maxCouplingWeight
  dsimp only
  by_cases hθ : overlapMass P Q = 1
  · simp [hθ]
  · simp only [hθ, ↓reduceIte]
    rw [Finset.sum_add_distrib]
    have hdiag : ∑ y : X, (if x = y then min (P.1 x) (Q.1 x) else 0) = min (P.1 x) (Q.1 x) := by
      simp
    have hrem : ∑ y : X, (P.1 x - min (P.1 x) (Q.1 x)) * (Q.1 y - min (P.1 y) (Q.1 y)) /
        (1 - overlapMass P Q) = P.1 x - min (P.1 x) (Q.1 x) := by
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Q.sum_eq_one]
      change (P.1 x - min (P.1 x) (Q.1 x)) * (1 - overlapMass P Q) / (1 - overlapMass P Q) = _
      have hne : 1 - overlapMass P Q ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
      exact mul_div_cancel_right₀ _ hne
    rw [hdiag, hrem]
    ring

lemma maxCouplingWeight_snd (P Q : Simplex X) (y : X) :
    ∑ x : X, maxCouplingWeight P Q (x, y) = Q.1 y := by
  unfold maxCouplingWeight
  dsimp only
  by_cases hθ : overlapMass P Q = 1
  · simp only [hθ, ↓reduceIte]
    have : ∑ x : X, (if x = y then P.1 x else 0) = P.1 y := by simp
    rw [this]
    exact eq_of_overlapMass_eq_one hθ y
  · simp only [hθ, ↓reduceIte]
    rw [Finset.sum_add_distrib]
    have hdiag : ∑ x : X, (if x = y then min (P.1 x) (Q.1 x) else 0) = min (P.1 y) (Q.1 y) := by
      simp
    have hrem : ∑ x : X, (P.1 x - min (P.1 x) (Q.1 x)) * (Q.1 y - min (P.1 y) (Q.1 y)) /
        (1 - overlapMass P Q) = Q.1 y - min (P.1 y) (Q.1 y) := by
      rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib, P.sum_eq_one]
      change (1 - overlapMass P Q) * (Q.1 y - min (P.1 y) (Q.1 y)) / (1 - overlapMass P Q) = _
      have hne : 1 - overlapMass P Q ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
      exact mul_div_cancel_left₀ _ hne
    rw [hdiag, hrem]
    ring

/-- Lemma 2: Maximal coupling `Γ(P, Q)` as a `Simplex (X × X)`. -/
noncomputable def maxCoupling (P Q : Simplex X) : Simplex (X × X) :=
  ⟨maxCouplingWeight P Q,
   maxCouplingWeight_nonneg P Q,
   by
     rw [Fintype.sum_prod_type]
     simp_rw [maxCouplingWeight_fst]
     exact P.sum_eq_one⟩

lemma maxCoupling_fst (P Q : Simplex X) (x : X) :
    ∑ y : X, (maxCoupling P Q).1 (x, y) = P.1 x :=
  maxCouplingWeight_fst P Q x

lemma maxCoupling_snd (P Q : Simplex X) (y : X) :
    ∑ x : X, (maxCoupling P Q).1 (x, y) = Q.1 y :=
  maxCouplingWeight_snd P Q y

lemma maxCoupling_diag (P Q : Simplex X) (x : X) :
    (maxCoupling P Q).1 (x, x) = min (P.1 x) (Q.1 x) := by
  change maxCouplingWeight P Q (x, x) = min (P.1 x) (Q.1 x)
  unfold maxCouplingWeight
  dsimp only
  by_cases hθ : overlapMass P Q = 1
  · simp only [hθ, ↓reduceIte]
    have hPQ := eq_of_overlapMass_eq_one hθ x
    rw [hPQ, min_self]
  · simp only [hθ, ↓reduceIte]
    have hzero : (P.1 x - min (P.1 x) (Q.1 x)) * (Q.1 x - min (P.1 x) (Q.1 x)) = 0 := by
      cases le_total (P.1 x) (Q.1 x) with
      | inl h => simp [min_eq_left h]
      | inr h => simp [min_eq_right h]
    rw [hzero, zero_div, add_zero]

/-- Lemma 2 (disagreement probability equals total variation distance). -/
lemma maxCoupling_offDiag_eq_tv (P Q : Simplex X) :
    ∑ p : X × X, (maxCoupling P Q).1 p * (if p.1 ≠ p.2 then 1 else 0) = tvDist P.1 Q.1 := by
  have hsplit : ∑ p : X × X, (maxCoupling P Q).1 p =
      (∑ p : X × X, (maxCoupling P Q).1 p * (if p.1 = p.2 then 1 else 0)) +
        (∑ p : X × X, (maxCoupling P Q).1 p * (if p.1 ≠ p.2 then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1 = p.2 <;> simp [h]
  have hdiag : ∑ p : X × X, (maxCoupling P Q).1 p * (if p.1 = p.2 then 1 else 0) =
      overlapMass P Q := by
    rw [Fintype.sum_prod_type]
    have : ∀ x : X, ∑ y : X, (maxCoupling P Q).1 (x, y) * (if x = y then 1 else 0) =
        min (P.1 x) (Q.1 x) := fun x => by
      have : ∑ y : X, (maxCoupling P Q).1 (x, y) * (if x = y then 1 else 0) =
          (maxCoupling P Q).1 (x, x) := by
        simp [mul_ite]
      rw [this, maxCoupling_diag]
    simp_rw [this]
    rfl
  have htot := (maxCoupling P Q).sum_eq_one
  have hov := overlapMass_eq_one_sub_tv P Q
  linarith

end MaxCoupling

/-!
Section 3: Finite Markov Chain Path Marginalization & Game Definitions
-/

section MarkovChain

variable {S : Type*} [Fintype S]

/-- Equivalence splitting `Fin (m + 1) → S` into prefix `Fin m → S` and last entry `S`. -/
def finSnocEquiv (S : Type*) (m : ℕ) : ((Fin m → S) × S) ≃ (Fin (m + 1) → S) where
  toFun p := Fin.snoc (α := fun _ => S) p.1 p.2
  invFun x := (Fin.init x, x (Fin.last m))
  left_inv p := by
    ext i
    · simp [Fin.init, Fin.snoc]
    · simp [Fin.snoc]
  right_inv x := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc]
    · intro j
      simp [Fin.init, Fin.snoc]

/-- Equivalence splitting `Fin (n + 1) → α` into head `α` and tail `Fin n → α`. -/
def finConsEquiv (α : Type*) (n : ℕ) : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons (α := fun _ => α) p.1 p.2
  invFun f := (f 0, fun j => f j.succ)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

/-- Time-`t` state distribution of a finite Markov chain. -/
def markovStateDist (init : S → ℝ) (K : ℕ → S → S → ℝ) : ℕ → S → ℝ
  | 0 => init
  | t + 1 => fun s' => ∑ s : S, markovStateDist init K t s * K t s s'

lemma markovStateDist_nonneg (init : S → ℝ) (K : ℕ → S → S → ℝ)
    (hinit : ∀ s, 0 ≤ init s) (hK : ∀ t s s', 0 ≤ K t s s') :
    ∀ t s, 0 ≤ markovStateDist init K t s
  | 0, s => hinit s
  | t + 1, s' => Finset.sum_nonneg fun s _ =>
      mul_nonneg (markovStateDist_nonneg init K hinit hK t s) (hK t s s')

lemma markovStateDist_sum_one (init : S → ℝ) (K : ℕ → S → S → ℝ)
    (hinit : ∑ s, init s = 1) (hK : ∀ t s, ∑ s', K t s s' = 1) :
    ∀ t, ∑ s : S, markovStateDist init K t s = 1
  | 0 => hinit
  | t + 1 => by
      simp only [markovStateDist]
      rw [Finset.sum_comm]
      have h : ∀ s : S, ∑ s' : S, markovStateDist init K t s * K t s s' =
          markovStateDist init K t s := fun s => by
        rw [← Finset.mul_sum, hK t s, mul_one]
      simp_rw [h]
      exact markovStateDist_sum_one init K hinit hK t

/-- Full trajectory probability weight on `Fin T → S`. -/
def markovPathProb (init : S → ℝ) (K : ℕ → S → S → ℝ) : (T : ℕ) → (Fin T → S) → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun x => init (x 0) * ∏ t : Fin k, K t.1 (x t.castSucc) (x t.succ)

lemma markovPathProb_snoc (init : S → ℝ) (K : ℕ → S → S → ℝ) (k : ℕ)
    (x : Fin (k + 1) → S) (s' : S) :
    markovPathProb init K (k + 2) (Fin.snoc (α := fun _ => S) x s') =
      markovPathProb init K (k + 1) x * K k (x (Fin.last k)) s' := by
  simp only [markovPathProb]
  have h0 : Fin.snoc (α := fun _ => S) x s' (0 : Fin (k + 2)) = x (0 : Fin (k + 1)) :=
    Fin.snoc_apply_zero (α := fun _ => S) s' x
  rw [h0, Fin.prod_univ_castSucc]
  have hprod : (∏ t : Fin k, K t.castSucc.1 (Fin.snoc (α := fun _ => S) x s' t.castSucc.castSucc)
        (Fin.snoc (α := fun _ => S) x s' t.castSucc.succ)) =
      ∏ t : Fin k, K t.1 (x t.castSucc) (x t.succ) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    have h1 : Fin.snoc (α := fun _ => S) x s' t.castSucc.castSucc = x t.castSucc :=
      Fin.snoc_castSucc (α := fun _ => S) s' x t.castSucc
    have h2 : Fin.snoc (α := fun _ => S) x s' t.castSucc.succ = x t.succ := by
      have : t.castSucc.succ = t.succ.castSucc := rfl
      rw [this]
      exact Fin.snoc_castSucc (α := fun _ => S) s' x t.succ
    rw [h1, h2]
    rfl
  have hlast1 : Fin.snoc (α := fun _ => S) x s' (Fin.last k).castSucc = x (Fin.last k) :=
    Fin.snoc_castSucc (α := fun _ => S) s' x (Fin.last k)
  have hlast2 : Fin.snoc (α := fun _ => S) x s' (Fin.last k).succ = s' := by
    have : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [this]
    exact Fin.snoc_last (α := fun _ => S) s' x
  rw [hprod, hlast1, hlast2]
  simp only [Fin.val_last]
  ring

/-- Time-`t` expectation under the full trajectory law equals the expectation under `markovStateDist`. -/
lemma sum_markovPathProb_eval (init : S → ℝ) (K : ℕ → S → S → ℝ)
    (hK : ∀ t s, ∑ s' : S, K t s s' = 1) :
    ∀ (T : ℕ) (t : Fin T) (f : S → ℝ),
      ∑ x : Fin T → S, markovPathProb init K T x * f (x t) =
        ∑ s : S, markovStateDist init K t.1 s * f s
  | 0, t, _ => Fin.elim0 t
  | 1, t, f => by
    have ht : t = 0 := Subsingleton.elim t 0
    subst ht
    let e : S ≃ (Fin 1 → S) := (Equiv.funUnique (Fin 1) S).symm
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [e, markovPathProb, markovStateDist]
  | k + 2, t, f => by
    rw [← Equiv.sum_comp (finSnocEquiv S (k + 1)), Fintype.sum_prod_type]
    simp_rw [finSnocEquiv, Equiv.coe_fn_mk, markovPathProb_snoc]
    refine Fin.lastCases ?_ ?_ t
    · simp_rw [Fin.snoc_last]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => ?_
      have hfactor : ∑ x : Fin (k + 1) → S,
          markovPathProb init K (k + 1) x * K k (x (Fin.last k)) s' * f s' =
          (∑ x : Fin (k + 1) → S,
            markovPathProb init K (k + 1) x * K k (x (Fin.last k)) s') * f s' := by
        rw [Finset.sum_mul]
      rw [hfactor]
      have ih := sum_markovPathProb_eval init K hK (k + 1) (Fin.last k) (fun s => K k s s')
      rw [ih]
      simp [markovStateDist]
    · intro t'
      simp_rw [Fin.snoc_castSucc]
      have hpeel : ∀ x : Fin (k + 1) → S,
          ∑ s' : S, markovPathProb init K (k + 1) x * K k (x (Fin.last k)) s' * f (x t') =
            markovPathProb init K (k + 1) x * f (x t') := fun x => by
        have : ∀ s' : S,
            markovPathProb init K (k + 1) x * K k (x (Fin.last k)) s' * f (x t') =
              (markovPathProb init K (k + 1) x * f (x t')) * K k (x (Fin.last k)) s' :=
          fun s' => by ring
        simp_rw [this, ← Finset.mul_sum, hK k (x (Fin.last k)), mul_one]
      simp_rw [hpeel]
      exact sum_markovPathProb_eval init K hK (k + 1) t' f

end MarkovChain

/-- Finite-horizon mean-field game data (`specs/257.md`). -/
structure Game (X A : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype A] [DecidableEq A] [Nonempty A] (T : ℕ) where
  μ₀ : Simplex X
  r : Fin T → X → A → Simplex X → ℝ
  p : Fin T → X → A → Simplex X → Simplex X
  L_r : ℝ
  L_p : ℝ
  L_r_nonneg : 0 ≤ L_r
  L_p_nonneg : 0 ≤ L_p
  r_lip : ∀ t x a (m m' : Simplex X),
    |r t x a m - r t x a m'| ≤ L_r * l2Norm (fun y => m.1 y - m'.1 y)
  p_lip : ∀ t x a (m m' : Simplex X),
    l2Norm (fun y => (p t x a m).1 y - (p t x a m').1 y) ≤
      L_p * l2Norm (fun y => m.1 y - m'.1 y)

/-- Deterministic Markov policies on horizon `T`. -/
abbrev Policy (X A : Type*) (T : ℕ) : Type _ := Fin T → X → A

section GameConstants

variable {X A : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}

lemma continuous_r (G : Game X A T) (t : Fin T) (x : X) (a : A) :
    Continuous (fun m : Simplex X => G.r t x a m) :=
  continuous_of_l2Lip G.L_r (G.r_lip t x a)

lemma continuous_p_coord (G : Game X A T) (t : Fin T) (x : X) (a : A) (x' : X) :
    Continuous (fun m : Simplex X => (G.p t x a m).1 x') :=
  continuous_of_l2Lip G.L_p fun m m' =>
    (abs_apply_le_l2Norm (fun y => (G.p t x a m).1 y - (G.p t x a m').1 y) x').trans
      (G.p_lip t x a m m')

/-- Set of reward values attained at date `t`. -/
def rewardRange (G : Game X A T) (t : Fin T) : Set ℝ :=
  ⋃ x : X, ⋃ a : A, Set.range (fun m : Simplex X => G.r t x a m)

lemma isCompact_rewardRange (G : Game X A T) (t : Fin T) :
    IsCompact (rewardRange G t) := by
  unfold rewardRange
  exact isCompact_iUnion fun x => isCompact_iUnion fun a => isCompact_range (continuous_r G t x a)

lemma rewardRange_nonempty (G : Game X A T) (t : Fin T) :
    (rewardRange G t).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨G.r t x a G.μ₀, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨a, ⟨G.μ₀, rfl⟩⟩⟩⟩

lemma mem_rewardRange (G : Game X A T) (t : Fin T) (x : X) (a : A) (m : Simplex X) :
    G.r t x a m ∈ rewardRange G t :=
  Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨a, ⟨m, rfl⟩⟩⟩

/-- Reward oscillation at date `t`. -/
noncomputable def periodOsc (G : Game X A T) (t : Fin T) : ℝ :=
  sSup (rewardRange G t) - sInf (rewardRange G t)

lemma periodOsc_nonneg (G : Game X A T) (t : Fin T) : 0 ≤ periodOsc G t := by
  unfold periodOsc
  obtain ⟨y, hy⟩ := rewardRange_nonempty G t
  have hba := (isCompact_rewardRange G t).bddAbove
  have hbb := (isCompact_rewardRange G t).bddBelow
  linarith [le_csSup hba hy, csInf_le hbb hy]

lemma abs_r_sub_r_le_periodOsc (G : Game X A T) (t : Fin T)
    (x₁ x₂ : X) (a₁ a₂ : A) (m₁ m₂ : Simplex X) :
    |G.r t x₁ a₁ m₁ - G.r t x₂ a₂ m₂| ≤ periodOsc G t := by
  unfold periodOsc
  have hba := (isCompact_rewardRange G t).bddAbove
  have hbb := (isCompact_rewardRange G t).bddBelow
  have h1u : G.r t x₁ a₁ m₁ ≤ sSup (rewardRange G t) := le_csSup hba (mem_rewardRange G t x₁ a₁ m₁)
  have h1l : sInf (rewardRange G t) ≤ G.r t x₁ a₁ m₁ := csInf_le hbb (mem_rewardRange G t x₁ a₁ m₁)
  have h2u : G.r t x₂ a₂ m₂ ≤ sSup (rewardRange G t) := le_csSup hba (mem_rewardRange G t x₂ a₂ m₂)
  have h2l : sInf (rewardRange G t) ≤ G.r t x₂ a₂ m₂ := csInf_le hbb (mem_rewardRange G t x₂ a₂ m₂)
  rw [abs_le]
  constructor <;> linarith

/-- Maximum reward oscillation `R_osc` across dates `0, ..., T - 1`. -/
noncomputable def R_osc (G : Game X A T) : ℝ :=
  if h : (Finset.univ : Finset (Fin T)).Nonempty then
    Finset.univ.sup' h (periodOsc G)
  else 0

lemma R_osc_nonneg (G : Game X A T) : 0 ≤ R_osc G := by
  unfold R_osc
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    exact (periodOsc_nonneg G t).trans (Finset.le_sup' (periodOsc G) ht)
  · exact le_rfl

lemma abs_r_sub_r_le_R_osc (G : Game X A T) (t : Fin T)
    (x₁ x₂ : X) (a₁ a₂ : A) (m₁ m₂ : Simplex X) :
    |G.r t x₁ a₁ m₁ - G.r t x₂ a₂ m₂| ≤ R_osc G := by
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨t, Finset.mem_univ t⟩
  unfold R_osc
  simp only [hne, ↓reduceDIte]
  exact (abs_r_sub_r_le_periodOsc G t x₁ x₂ a₁ a₂ m₁ m₂).trans
    (Finset.le_sup' (periodOsc G) (Finset.mem_univ t))

/-- TV-Lipschitz constant `L̃_p = (√|X| / 2) L_p`. -/
noncomputable def L_p_tilde (G : Game X A T) : ℝ :=
  (Real.sqrt (Fintype.card X : ℝ) / 2) * G.L_p

lemma L_p_tilde_nonneg (G : Game X A T) : 0 ≤ L_p_tilde G := by
  unfold L_p_tilde
  have := G.L_p_nonneg
  positivity

/-- Propagation factor `α = 1 + √2 · L̃_p`. -/
noncomputable def alpha (G : Game X A T) : ℝ :=
  1 + Real.sqrt 2 * L_p_tilde G

lemma one_le_alpha (G : Game X A T) : 1 ≤ alpha G := by
  unfold alpha
  have : 0 ≤ Real.sqrt 2 * L_p_tilde G := mul_nonneg (Real.sqrt_nonneg _) (L_p_tilde_nonneg G)
  linarith

/-- Universal game constant `C₀ = ∑_{t=0}^{T-1} (R_osc / √2 · (α^t - 1) + L_r · α^t)`. -/
noncomputable def C₀ (G : Game X A T) : ℝ :=
  ∑ t : Fin T, (R_osc G / Real.sqrt 2 * ((alpha G) ^ t.1 - 1) + G.L_r * (alpha G) ^ t.1)

lemma C₀_nonneg (G : Game X A T) : 0 ≤ C₀ G := by
  unfold C₀
  refine Finset.sum_nonneg fun t _ => add_nonneg ?_ ?_
  · refine mul_nonneg (div_nonneg (R_osc_nonneg G) (Real.sqrt_nonneg _)) ?_
    have h1 : (1 : ℝ) ≤ (alpha G) ^ t.1 := one_le_pow₀ (one_le_alpha G)
    linarith
  · exact mul_nonneg G.L_r_nonneg (pow_nonneg (by linarith [one_le_alpha G]) _)

end GameConstants

/-!
Section 4: Mean-Field Limit, `N`-Player Implementation, and Maximal-Coupling System
-/

section DynamicsAndCoupling

variable {X A Pol : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype Pol] [DecidableEq Pol] [Nonempty Pol] {T : ℕ}

/-- Mixture of distributions `f : Pol → Simplex X` under weights `ν : Simplex Pol`. -/
def mixSimplex (ν : Simplex Pol) (f : Pol → Simplex X) : Simplex X :=
  ⟨fun x => ∑ π : Pol, ν.1 π * (f π).1 x,
   fun x => Finset.sum_nonneg fun π _ => mul_nonneg (ν.nonneg π) ((f π).nonneg x),
   by
     rw [Finset.sum_comm]
     have h : ∀ π : Pol, ∑ x : X, ν.1 π * (f π).1 x = ν.1 π := fun π => by
       rw [← Finset.mul_sum, (f π).sum_eq_one, mul_one]
     simp_rw [h]
     exact ν.sum_eq_one⟩

/-- Pushforward of `μ : Simplex X` through transition kernel `K : X → Simplex X`. -/
def pushSimplex (μ : Simplex X) (K : X → Simplex X) : Simplex X :=
  ⟨fun x' => ∑ x : X, μ.1 x * (K x).1 x',
   fun x' => Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) ((K x).nonneg x'),
   by
     rw [Finset.sum_comm]
     have h : ∀ x : X, ∑ x' : X, μ.1 x * (K x).1 x' = μ.1 x := fun x => by
       rw [← Finset.mul_sum, (K x).sum_eq_one, mul_one]
     simp_rw [h]
     exact μ.sum_eq_one⟩

/-- Policy-type state laws `μ_k^{ν, π}` defined recursively for `k : ℕ`. -/
def stepFlows (G : Game X A T) (eval : Pol → Fin T → X → A) (ν : Simplex Pol) :
    ℕ → Pol → Simplex X
  | 0 => fun _ => G.μ₀
  | k + 1 => fun π =>
      if hk : k < T then
        let prev := stepFlows G eval ν k
        let m := mixSimplex ν prev
        pushSimplex (prev π) (fun x => G.p ⟨k, hk⟩ x (eval π ⟨k, hk⟩ x) m)
      else
        G.μ₀

/-- Policy-type state law `μ_t^{ν, π}` at date `t : Fin T`. -/
def typeFlow (G : Game X A T) (eval : Pol → Fin T → X → A) (ν : Simplex Pol)
    (π : Pol) (t : Fin T) : Simplex X :=
  stepFlows G eval ν t.1 π

/-- Mean-field population flow `m_t^ν = ∑_π ν(π) μ_t^{ν, π}` at date `t : Fin T`. -/
def popFlow (G : Game X A T) (eval : Pol → Fin T → X → A) (ν : Simplex Pol)
    (t : Fin T) : Simplex X :=
  mixSimplex ν (stepFlows G eval ν t.1)

lemma continuous_stepFlows (G : Game X A T) (eval : Pol → Fin T → X → A) :
    ∀ k (π : Pol), Continuous (fun ν : Simplex Pol => stepFlows G eval ν k π)
  | 0, _ => continuous_const
  | k + 1, π => by
      have ih := continuous_stepFlows G eval k
      have hm : Continuous (fun ν : Simplex Pol => mixSimplex ν (stepFlows G eval ν k)) := by
        refine Continuous.subtype_mk (continuous_pi fun x => ?_) _
        exact continuous_finsetSum _ fun π' _ =>
          (((continuous_apply π').comp continuous_subtype_val).mul
            (((continuous_apply x).comp continuous_subtype_val).comp (ih π')))
      by_cases hk : k < T
      · simp only [stepFlows, hk, ↓reduceDIte]
        refine Continuous.subtype_mk (continuous_pi fun x' => ?_) _
        exact continuous_finsetSum _ fun x _ =>
          ((((continuous_apply x).comp continuous_subtype_val).comp (ih π)).mul
            ((continuous_p_coord G ⟨k, hk⟩ x (eval π ⟨k, hk⟩ x) x').comp hm))
      · simp only [stepFlows, hk, ↓reduceDIte]
        exact continuous_const

lemma continuous_popFlow (G : Game X A T) (eval : Pol → Fin T → X → A) (t : Fin T) :
    Continuous (fun ν : Simplex Pol => popFlow G eval ν t) := by
  unfold popFlow
  refine Continuous.subtype_mk (continuous_pi fun x => ?_) _
  exact continuous_finsetSum _ fun π _ =>
    (((continuous_apply π).comp continuous_subtype_val).mul
      (((continuous_apply x).comp continuous_subtype_val).comp
        (continuous_stepFlows G eval t.1 π)))

/-- Tagged agent's mean-field expected total reward `J_∞(π'; m^ν)`. -/
def J_inf_gen (G : Game X A T) (eval : Pol → Fin T → X → A) (ν : Simplex Pol) (π' : Pol) : ℝ :=
  ∑ t : Fin T, ∑ x : X, (typeFlow G eval ν π' t).1 x * G.r t x (eval π' t x) (popFlow G eval ν t)

/-- Mean-field conditional obeying payoff `V_∞^{obey}(ν)`. -/
def V_inf_obey_cond_gen (G : Game X A T) (eval : Pol → Fin T → X → A) (ν : Simplex Pol) : ℝ :=
  ∑ π : Pol, ν.1 π * J_inf_gen G eval ν π

/-- Mean-field conditional deviating payoff `V_∞^{dev}(u | ν)`. -/
def V_inf_dev_cond_gen (G : Game X A T) (eval : Pol → Fin T → X → A)
    (u : Pol → Pol) (ν : Simplex Pol) : ℝ :=
  ∑ π : Pol, ν.1 π * J_inf_gen G eval ν (u π)

lemma continuous_J_inf_gen (G : Game X A T) (eval : Pol → Fin T → X → A) (π' : Pol) :
    Continuous (fun ν : Simplex Pol => J_inf_gen G eval ν π') := by
  unfold J_inf_gen typeFlow
  refine continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun x _ => ?_
  exact (((continuous_apply x).comp continuous_subtype_val).comp
      (continuous_stepFlows G eval t.1 π')).mul
    ((continuous_r G t x (eval π' t x)).comp (continuous_popFlow G eval t))

lemma continuous_V_inf_obey_cond_gen (G : Game X A T) (eval : Pol → Fin T → X → A) :
    Continuous (fun ν : Simplex Pol => V_inf_obey_cond_gen G eval ν) :=
  continuous_finsetSum _ fun π _ =>
    ((continuous_apply π).comp continuous_subtype_val).mul (continuous_J_inf_gen G eval π)

lemma continuous_V_inf_dev_cond_gen (G : Game X A T) (eval : Pol → Fin T → X → A) (u : Pol → Pol) :
    Continuous (fun ν : Simplex Pol => V_inf_dev_cond_gen G eval u ν) :=
  continuous_finsetSum _ fun π _ =>
    ((continuous_apply π).comp continuous_subtype_val).mul (continuous_J_inf_gen G eval (u π))

/-- Initial state distribution `μ₀^{⊗ (n+1)}` for `n + 1` players. -/
def nPlayerInit (G : Game X A T) (n : ℕ) (x : Fin (n + 1) → X) : ℝ :=
  ∏ i : Fin (n + 1), G.μ₀.1 (x i)

/-- One-step transition kernel of the `(n + 1)`-player interacting system under executed profile `ψ`. -/
noncomputable def nPlayerKernel (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ψ : Fin (n + 1) → Pol) (t : ℕ) (x x' : Fin (n + 1) → X) : ℝ :=
  if ht : t < T then
    ∏ i : Fin (n + 1),
      (G.p ⟨t, ht⟩ (x i) (eval (ψ i) ⟨t, ht⟩ (x i)) (empDist x)).1 (x' i)
  else
    if x' = x then 1 else 0

lemma nPlayerKernel_sum_one (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ψ : Fin (n + 1) → Pol) (t : ℕ) (x : Fin (n + 1) → X) :
    ∑ x' : Fin (n + 1) → X, nPlayerKernel G eval ψ t x x' = 1 := by
  unfold nPlayerKernel
  split_ifs with ht
  · rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => (G.p ⟨t, ht⟩ _ _ _).sum_eq_one
  · simp

/-- Full trajectory probability weight of the `(n + 1)`-player game under executed profile `ψ`. -/
noncomputable def nPlayerPathProb (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ψ : Fin (n + 1) → Pol) : (Fin T → Fin (n + 1) → X) → ℝ :=
  markovPathProb (nPlayerInit G n) (nPlayerKernel G eval ψ) T

/-- Time-`t` state distribution of the `(n + 1)`-player game under executed profile `ψ`. -/
noncomputable def nPlayerStateDist (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ψ : Fin (n + 1) → Pol) : ℕ → (Fin (n + 1) → X) → ℝ :=
  markovStateDist (nPlayerInit G n) (nPlayerKernel G eval ψ)

/-- Player `0`'s expected total reward in the `(n + 1)`-player game under executed profile `ψ`. -/
noncomputable def player0ExpectedReward (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ψ : Fin (n + 1) → Pol) : ℝ :=
  ∑ x : Fin T → Fin (n + 1) → X,
    nPlayerPathProb G eval ψ x *
      ∑ t : Fin T, G.r t (x t 0) (eval (ψ 0) t (x t 0)) (empDist (x t))

lemma player0ExpectedReward_eq_sum_stateDist (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ψ : Fin (n + 1) → Pol) :
    player0ExpectedReward G eval ψ =
      ∑ t : Fin T, ∑ x : Fin (n + 1) → X,
        nPlayerStateDist G eval ψ t.1 x * G.r t (x 0) (eval (ψ 0) t (x 0)) (empDist x) := by
  unfold player0ExpectedReward nPlayerPathProb nPlayerStateDist
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact sum_markovPathProb_eval (nPlayerInit G n) (nPlayerKernel G eval ψ)
    (nPlayerKernel_sum_one G eval ψ) T t
    (fun x => G.r t (x 0) (eval (ψ 0) t (x 0)) (empDist x))

/-- Conditional `N`-player obeying payoff `V_N^{obey}(ν)` (for `N ≥ 1`; `0` at `N = 0`). -/
noncomputable def V_N_obey_cond_gen (G : Game X A T) (eval : Pol → Fin T → X → A) :
    ℕ → Simplex Pol → ℝ
  | 0, _ => 0
  | n + 1, ν =>
      ∑ πs : Fin (n + 1) → Pol, (∏ i : Fin (n + 1), ν.1 (πs i)) * player0ExpectedReward G eval πs

/-- Conditional `N`-player deviating payoff `V_N^{dev}(u | ν)` when player `0` switches by `u`. -/
noncomputable def V_N_dev_cond_gen (G : Game X A T) (eval : Pol → Fin T → X → A) :
    ℕ → (Pol → Pol) → Simplex Pol → ℝ
  | 0, _, _ => 0
  | n + 1, u, ν =>
      ∑ πs : Fin (n + 1) → Pol,
        (∏ i : Fin (n + 1), ν.1 (πs i)) *
          player0ExpectedReward G eval (Function.update πs 0 (u (πs 0)))

/-- Conditional `N`-player payoff `J_N(π'; ν)` when player `0` plays fixed `π'` and others draw i.i.d. `ν`. -/
noncomputable def J_N_cond_gen (G : Game X A T) (eval : Pol → Fin T → X → A) :
    ℕ → Pol → Simplex Pol → ℝ
  | 0, _, _ => 0
  | n + 1, π', ν =>
      ∑ πs : Fin n → Pol,
        (∏ j : Fin n, ν.1 (πs j)) * player0ExpectedReward G eval (Fin.cons π' πs)

lemma continuous_V_N_obey_cond_gen (G : Game X A T) (eval : Pol → Fin T → X → A) (N : ℕ) :
    Continuous (fun ν : Simplex Pol => V_N_obey_cond_gen G eval N ν) := by
  cases N with
  | zero => exact continuous_const
  | succ n =>
    exact continuous_finsetSum _ fun πs _ =>
      Continuous.mul
        (f := fun ν : Simplex Pol => ∏ i : Fin (n + 1), ν.1 (πs i))
        (g := fun _ => player0ExpectedReward G eval πs)
        (continuous_finsetProd _ fun i _ => (continuous_apply (πs i)).comp continuous_subtype_val)
        continuous_const

lemma continuous_V_N_dev_cond_gen (G : Game X A T) (eval : Pol → Fin T → X → A)
    (N : ℕ) (u : Pol → Pol) :
    Continuous (fun ν : Simplex Pol => V_N_dev_cond_gen G eval N u ν) := by
  cases N with
  | zero => exact continuous_const
  | succ n =>
    exact continuous_finsetSum _ fun πs _ =>
      Continuous.mul
        (f := fun ν : Simplex Pol => ∏ i : Fin (n + 1), ν.1 (πs i))
        (g := fun _ => player0ExpectedReward G eval (Function.update πs 0 (u (πs 0))))
        (continuous_finsetProd _ fun i _ => (continuous_apply (πs i)).comp continuous_subtype_val)
        continuous_const

/-- Algebraic decomposition: `V_N^{dev}(u | ν) = ∑_π ν(π) J_N(u(π); ν)`. -/
lemma V_N_dev_cond_gen_eq (G : Game X A T) (eval : Pol → Fin T → X → A)
    (n : ℕ) (u : Pol → Pol) (ν : Simplex Pol) :
    V_N_dev_cond_gen G eval (n + 1) u ν =
      ∑ π₀ : Pol, ν.1 π₀ * J_N_cond_gen G eval (n + 1) (u π₀) ν := by
  simp only [V_N_dev_cond_gen, J_N_cond_gen]
  rw [← Equiv.sum_comp (finConsEquiv Pol n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun πs _ => ?_
  simp only [finConsEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hupd : Function.update (Fin.cons (α := fun _ => Pol) π₀ πs) 0 (u π₀) =
      Fin.cons (α := fun _ => Pol) (u π₀) πs := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  rw [hupd, mul_assoc]

/-!
Coupled `(X, Y)` system using step-by-step maximal coupling `maxCoupling`
-/

/-- Policy profile weight: player `0` draws from `ν₀`, players `1..n` draw i.i.d. from `ν`. -/
def polWeight {n : ℕ} (ν₀ ν : Simplex Pol) (πs : Fin (n + 1) → Pol) : ℝ :=
  ∏ i : Fin (n + 1), (if i = 0 then ν₀ else ν).1 (πs i)

lemma polWeight_nonneg {n : ℕ} (ν₀ ν : Simplex Pol) (πs : Fin (n + 1) → Pol) :
    0 ≤ polWeight ν₀ ν πs :=
  Finset.prod_nonneg fun i _ => (if i = 0 then ν₀ else ν).nonneg (πs i)

lemma polWeight_sum_one {n : ℕ} (ν₀ ν : Simplex Pol) :
    ∑ πs : Fin (n + 1) → Pol, polWeight ν₀ ν πs = 1 := by
  unfold polWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => (if i = 0 then ν₀ else ν).sum_eq_one

/-- Initial distribution of the coupled `(X, Y)` system: `X_0^i = Y_0^i ~ μ₀` independently. -/
def coupledInit (G : Game X A T) (n : ℕ) (xy : Fin (n + 1) → X × X) : ℝ :=
  ∏ i : Fin (n + 1), if (xy i).1 = (xy i).2 then G.μ₀.1 (xy i).1 else 0

lemma coupledInit_nonneg (G : Game X A T) (n : ℕ) (xy : Fin (n + 1) → X × X) :
    0 ≤ coupledInit G n xy :=
  Finset.prod_nonneg fun i _ => by split_ifs; exact G.μ₀.nonneg _; exact le_rfl

lemma coupledInit_sum_one (G : Game X A T) (n : ℕ) :
    ∑ xy : Fin (n + 1) → X × X, coupledInit G n xy = 1 := by
  unfold coupledInit
  rw [sum_prod_eq_prod_sum (fun _ (p : X × X) => if p.1 = p.2 then G.μ₀.1 p.1 else 0)]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_prod_type]
  have : ∀ x : X, ∑ y : X, (if x = y then G.μ₀.1 x else 0) = G.μ₀.1 x := fun x => by simp
  simp_rw [this]
  exact G.μ₀.sum_eq_one

/-- One-step coupled kernel: independent `maxCoupling (P_t^i) (Q_t^i)` across `i = 0..n`. -/
noncomputable def coupledKernel (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ν : Simplex Pol) (πs : Fin (n + 1) → Pol) (t : ℕ)
    (xy xy' : Fin (n + 1) → X × X) : ℝ :=
  if ht : t < T then
    let tFin : Fin T := ⟨t, ht⟩
    let x : Fin (n + 1) → X := fun i => (xy i).1
    ∏ i : Fin (n + 1),
      (maxCoupling
        (G.p tFin (xy i).1 (eval (πs i) tFin (xy i).1) (empDist x))
        (G.p tFin (xy i).2 (eval (πs i) tFin (xy i).2) (popFlow G eval ν tFin))).1 (xy' i)
  else
    if xy' = xy then 1 else 0

lemma coupledKernel_nonneg (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ν : Simplex Pol) (πs : Fin (n + 1) → Pol) (t : ℕ) (xy xy' : Fin (n + 1) → X × X) :
    0 ≤ coupledKernel G eval ν πs t xy xy' := by
  unfold coupledKernel
  split_ifs
  · exact Finset.prod_nonneg fun i _ => (maxCoupling _ _).nonneg _
  · norm_num
  · norm_num

lemma coupledKernel_sum_one (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ν : Simplex Pol) (πs : Fin (n + 1) → Pol) (t : ℕ) (xy : Fin (n + 1) → X × X) :
    ∑ xy' : Fin (n + 1) → X × X, coupledKernel G eval ν πs t xy xy' = 1 := by
  unfold coupledKernel
  split_ifs with ht
  · rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (maxCoupling _ _).sum_eq_one
  · simp

/-- Time-`t` distribution of the coupled `(X, Y)` state pairs given fixed `ν` and `πs`. -/
noncomputable def coupledStateDist (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ν : Simplex Pol) (πs : Fin (n + 1) → Pol) : ℕ → (Fin (n + 1) → X × X) → ℝ :=
  markovStateDist (coupledInit G n) (coupledKernel G eval ν πs)

lemma coupledStateDist_nonneg (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ν : Simplex Pol) (πs : Fin (n + 1) → Pol) (t : ℕ) (xy : Fin (n + 1) → X × X) :
    0 ≤ coupledStateDist G eval ν πs t xy :=
  markovStateDist_nonneg _ _ (coupledInit_nonneg G n) (coupledKernel_nonneg G eval ν πs) t xy

lemma coupledStateDist_sum_one (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ν : Simplex Pol) (πs : Fin (n + 1) → Pol) (t : ℕ) :
    ∑ xy : Fin (n + 1) → X × X, coupledStateDist G eval ν πs t xy = 1 :=
  markovStateDist_sum_one _ _ (coupledInit_sum_one G n) (coupledKernel_sum_one G eval ν πs) t

lemma coupledStateDist_succ (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ν : Simplex Pol) (πs : Fin (n + 1) → Pol) (t : ℕ) (xy' : Fin (n + 1) → X × X) :
    coupledStateDist G eval ν πs (t + 1) xy' =
      ∑ xy : Fin (n + 1) → X × X,
        coupledStateDist G eval ν πs t xy * coupledKernel G eval ν πs t xy xy' := rfl

lemma nPlayerStateDist_succ (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ψ : Fin (n + 1) → Pol) (t : ℕ) (x' : Fin (n + 1) → X) :
    nPlayerStateDist G eval ψ (t + 1) x' =
      ∑ x : Fin (n + 1) → X, nPlayerStateDist G eval ψ t x * nPlayerKernel G eval ψ t x x' := rfl

/-- Lemma 3(1): `X`-marginal of `coupledStateDist` equals `nPlayerStateDist`. -/
lemma coupledStateDist_fst (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ν : Simplex Pol) (πs : Fin (n + 1) → Pol) :
    ∀ (t : ℕ) (x : Fin (n + 1) → X),
      ∑ y : Fin (n + 1) → X, coupledStateDist G eval ν πs t (fun i => (x i, y i)) =
        nPlayerStateDist G eval πs t x
  | 0, x => by
    simp only [coupledStateDist, nPlayerStateDist, markovStateDist, coupledInit, nPlayerInit]
    rw [sum_prod_eq_prod_sum (fun i y_i => if x i = y_i then G.μ₀.1 (x i) else 0)]
    refine Finset.prod_congr rfl fun i _ => by simp
  | t + 1, x' => by
    simp_rw [coupledStateDist_succ]
    rw [nPlayerStateDist_succ, Finset.sum_comm]
    have hstep : ∀ xy : Fin (n + 1) → X × X,
        ∑ y' : Fin (n + 1) → X, coupledStateDist G eval ν πs t xy *
            coupledKernel G eval ν πs t xy (fun i => (x' i, y' i)) =
          coupledStateDist G eval ν πs t xy * nPlayerKernel G eval πs t (fun i => (xy i).1) x' := by
      intro xy
      rw [← Finset.mul_sum]
      congr 1
      unfold coupledKernel nPlayerKernel
      by_cases ht : t < T
      · simp only [ht, ↓reduceDIte]
        rw [sum_prod_eq_prod_sum (fun i y'_i =>
          (maxCoupling
            (G.p ⟨t, ht⟩ (xy i).1 (eval (πs i) ⟨t, ht⟩ (xy i).1) (empDist (fun j => (xy j).1)))
            (G.p ⟨t, ht⟩ (xy i).2 (eval (πs i) ⟨t, ht⟩ (xy i).2) (popFlow G eval ν ⟨t, ht⟩))).1
            (x' i, y'_i))]
        refine Finset.prod_congr rfl fun i _ => maxCoupling_fst _ _ (x' i)
      · simp only [ht, ↓reduceDIte]
        by_cases hx : x' = fun i => (xy i).1
        · subst hx
          have : ∑ y' : Fin (n + 1) → X,
              (if (fun i => ((xy i).1, y' i)) = xy then (1 : ℝ) else 0) =
              ∑ y' : Fin (n + 1) → X, (if y' = fun i => (xy i).2 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun y' _ => ?_
            have hiff : ((fun i => ((xy i).1, y' i)) = xy) ↔ (y' = fun i => (xy i).2) := by
              constructor
              · intro h; ext i; exact congrArg (fun f => (f i).2) h
              · intro h; ext i; rfl; exact congrFun h i
            simp [hiff]
          rw [this]; simp
        · simp only [hx, ↓reduceIte]
          refine Finset.sum_eq_zero fun y' _ => ?_
          have hne : (fun i => (x' i, y' i)) ≠ xy := fun h =>
            hx (funext fun i => congrArg (fun f => (f i).1) h)
          simp [hne]
    simp_rw [hstep]
    rw [← Equiv.sum_comp (pairArrowEquiv n X), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (∑ y : Fin (n + 1) → X,
      coupledStateDist G eval ν πs t (fun i => (x i, y i)) * nPlayerKernel G eval πs t x x') = _
    rw [← Finset.sum_mul, coupledStateDist_fst G eval ν πs t x]

/-- Lemma 3(2a): For fixed `πs`, the `Y`-marginal of `coupledStateDist` factorizes as `∏ i, μ_t^{ν, π_i}(y_i)`. -/
lemma coupledStateDist_snd (G : Game X A T) (eval : Pol → Fin T → X → A) {n : ℕ}
    (ν : Simplex Pol) (πs : Fin (n + 1) → Pol) :
    ∀ (t : ℕ), t ≤ T → ∀ (y : Fin (n + 1) → X),
      ∑ x : Fin (n + 1) → X, coupledStateDist G eval ν πs t (fun i => (x i, y i)) =
        ∏ i : Fin (n + 1), (stepFlows G eval ν t (πs i)).1 (y i)
  | 0, _, y => by
    simp only [coupledStateDist, markovStateDist, coupledInit, stepFlows]
    rw [sum_prod_eq_prod_sum (fun i x_i => if x_i = y i then G.μ₀.1 x_i else 0)]
    refine Finset.prod_congr rfl fun i _ => by simp
  | t + 1, ht, y' => by
    have ht' : t < T := Nat.lt_of_succ_le ht
    simp_rw [coupledStateDist_succ]
    rw [Finset.sum_comm]
    have hstep : ∀ xy : Fin (n + 1) → X × X,
        ∑ x' : Fin (n + 1) → X, coupledStateDist G eval ν πs t xy *
            coupledKernel G eval ν πs t xy (fun i => (x' i, y' i)) =
          coupledStateDist G eval ν πs t xy *
            ∏ i : Fin (n + 1),
              (G.p ⟨t, ht'⟩ (xy i).2 (eval (πs i) ⟨t, ht'⟩ (xy i).2)
                (popFlow G eval ν ⟨t, ht'⟩)).1 (y' i) := by
      intro xy
      rw [← Finset.mul_sum]
      congr 1
      unfold coupledKernel
      simp only [ht', ↓reduceDIte]
      rw [sum_prod_eq_prod_sum (fun i x'_i =>
        (maxCoupling
          (G.p ⟨t, ht'⟩ (xy i).1 (eval (πs i) ⟨t, ht'⟩ (xy i).1) (empDist (fun j => (xy j).1)))
          (G.p ⟨t, ht'⟩ (xy i).2 (eval (πs i) ⟨t, ht'⟩ (xy i).2) (popFlow G eval ν ⟨t, ht'⟩))).1
          (x'_i, y' i))]
      refine Finset.prod_congr rfl fun i _ => maxCoupling_snd _ _ (y' i)
    simp_rw [hstep]
    rw [← Equiv.sum_comp (pairArrowEquiv n X), Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ y : Fin (n + 1) → X,
        ∑ x : Fin (n + 1) → X,
          coupledStateDist G eval ν πs t (fun i => (x i, y i)) *
            ∏ i : Fin (n + 1),
              (G.p ⟨t, ht'⟩ (y i) (eval (πs i) ⟨t, ht'⟩ (y i))
                (popFlow G eval ν ⟨t, ht'⟩)).1 (y' i) =
          (∏ i : Fin (n + 1), (stepFlows G eval ν t (πs i)).1 (y i)) *
            ∏ i : Fin (n + 1),
              (G.p ⟨t, ht'⟩ (y i) (eval (πs i) ⟨t, ht'⟩ (y i))
                (popFlow G eval ν ⟨t, ht'⟩)).1 (y' i) := fun y => by
      rw [← Finset.sum_mul, coupledStateDist_snd G eval ν πs t (le_of_lt ht') y]
    change (∑ y : Fin (n + 1) → X, ∑ x : Fin (n + 1) → X,
      coupledStateDist G eval ν πs t (fun i => (x i, y i)) *
        ∏ i : Fin (n + 1),
          (G.p ⟨t, ht'⟩ (y i) (eval (πs i) ⟨t, ht'⟩ (y i))
            (popFlow G eval ν ⟨t, ht'⟩)).1 (y' i)) = _
    simp_rw [hinner, ← Finset.prod_mul_distrib]
    rw [sum_prod_eq_prod_sum (fun i y_i =>
      (stepFlows G eval ν t (πs i)).1 y_i *
        (G.p ⟨t, ht'⟩ y_i (eval (πs i) ⟨t, ht'⟩ y_i) (popFlow G eval ν ⟨t, ht'⟩)).1 (y' i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [stepFlows, ht', pushSimplex, popFlow]

/-- Expectation under `(polWeight ν₀ ν, coupledStateDist G eval ν · t)`. -/
noncomputable def cExp (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (t : ℕ)
    (f : (Fin (n + 1) → Pol) → (Fin (n + 1) → X × X) → ℝ) : ℝ :=
  ∑ πs : Fin (n + 1) → Pol, polWeight ν₀ ν πs *
    ∑ xy : Fin (n + 1) → X × X, coupledStateDist G eval ν πs t xy * f πs xy

lemma cExp_add (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (t : ℕ) (f g : (Fin (n + 1) → Pol) → (Fin (n + 1) → X × X) → ℝ) :
    cExp G eval n ν₀ ν t (fun πs xy => f πs xy + g πs xy) =
      cExp G eval n ν₀ ν t f + cExp G eval n ν₀ ν t g := by
  unfold cExp
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]

lemma cExp_mul_const (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (t : ℕ) (c : ℝ)
    (f : (Fin (n + 1) → Pol) → (Fin (n + 1) → X × X) → ℝ) :
    cExp G eval n ν₀ ν t (fun πs xy => c * f πs xy) = c * cExp G eval n ν₀ ν t f := by
  unfold cExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun πs _ => ?_
  have : ∀ xy, coupledStateDist G eval ν πs t xy * (c * f πs xy) =
      c * (coupledStateDist G eval ν πs t xy * f πs xy) := fun xy => by ring
  simp_rw [this, ← Finset.mul_sum]
  ring

lemma cExp_mono (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (t : ℕ) {f g : (Fin (n + 1) → Pol) → (Fin (n + 1) → X × X) → ℝ}
    (h : ∀ πs xy, f πs xy ≤ g πs xy) :
    cExp G eval n ν₀ ν t f ≤ cExp G eval n ν₀ ν t g := by
  unfold cExp
  refine Finset.sum_le_sum fun πs _ => mul_le_mul_of_nonneg_left ?_ (polWeight_nonneg ν₀ ν πs)
  exact Finset.sum_le_sum fun xy _ =>
    mul_le_mul_of_nonneg_left (h πs xy) (coupledStateDist_nonneg G eval ν πs t xy)

lemma abs_cExp_le (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (t : ℕ) (f : (Fin (n + 1) → Pol) → (Fin (n + 1) → X × X) → ℝ) :
    |cExp G eval n ν₀ ν t f| ≤ cExp G eval n ν₀ ν t (fun πs xy => |f πs xy|) := by
  unfold cExp
  calc
    |∑ πs, polWeight ν₀ ν πs * ∑ xy, coupledStateDist G eval ν πs t xy * f πs xy|
        ≤ ∑ πs, |polWeight ν₀ ν πs * ∑ xy, coupledStateDist G eval ν πs t xy * f πs xy| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ πs, polWeight ν₀ ν πs * ∑ xy, coupledStateDist G eval ν πs t xy * |f πs xy| := by
          refine Finset.sum_le_sum fun πs _ => ?_
          rw [abs_mul, abs_of_nonneg (polWeight_nonneg ν₀ ν πs)]
          refine mul_le_mul_of_nonneg_left ?_ (polWeight_nonneg ν₀ ν πs)
          calc
            |∑ xy, coupledStateDist G eval ν πs t xy * f πs xy|
                ≤ ∑ xy, |coupledStateDist G eval ν πs t xy * f πs xy| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = ∑ xy, coupledStateDist G eval ν πs t xy * |f πs xy| := by
                  refine Finset.sum_congr rfl fun xy _ => ?_
                  rw [abs_mul, abs_of_nonneg (coupledStateDist_nonneg G eval ν πs t xy)]

lemma cExp_sqrt_le_sqrt_cExp (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (t : ℕ) (g : (Fin (n + 1) → Pol) → (Fin (n + 1) → X × X) → ℝ)
    (hg : ∀ πs xy, 0 ≤ g πs xy) :
    cExp G eval n ν₀ ν t (fun πs xy => Real.sqrt (g πs xy)) ≤
      Real.sqrt (cExp G eval n ν₀ ν t g) := by
  let w : ((Fin (n + 1) → Pol) × (Fin (n + 1) → X × X)) → ℝ :=
    fun p => polWeight ν₀ ν p.1 * coupledStateDist G eval ν p.1 t p.2
  have hw0 : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg (polWeight_nonneg ν₀ ν p.1) (coupledStateDist_nonneg G eval ν p.1 t p.2)
  have hw1 : ∑ p, w p = 1 := by
    rw [Fintype.sum_prod_type]
    have : ∀ πs : Fin (n + 1) → Pol,
        ∑ xy : Fin (n + 1) → X × X, polWeight ν₀ ν πs * coupledStateDist G eval ν πs t xy =
          polWeight ν₀ ν πs := fun πs => by
      rw [← Finset.mul_sum, coupledStateDist_sum_one G eval ν πs t, mul_one]
    simp_rw [w, this]
    exact polWeight_sum_one ν₀ ν
  have h := sum_mul_sqrt_le_sqrt_sum w (fun p => g p.1 p.2) hw0 hw1 (fun p => hg p.1 p.2)
  have hlhs : ∑ p, w p * Real.sqrt (g p.1 p.2) =
      cExp G eval n ν₀ ν t (fun πs xy => Real.sqrt (g πs xy)) := by
    rw [Fintype.sum_prod_type]
    unfold cExp
    refine Finset.sum_congr rfl fun πs _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => by dsimp [w]; ring
  have hrhs : ∑ p, w p * g p.1 p.2 = cExp G eval n ν₀ ν t g := by
    rw [Fintype.sum_prod_type]
    unfold cExp
    refine Finset.sum_congr rfl fun πs _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => by dsimp [w]; ring
  rwa [hlhs, hrhs] at h

/-- Marginalizing `cExp` of a function depending only on `Y_t` yields independent draws `L_i`. -/
lemma cExp_of_snd_only (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (t : Fin T) (f : (Fin (n + 1) → X) → ℝ) :
    cExp G eval n ν₀ ν t.1 (fun _ xy => f (fun i => (xy i).2)) =
      ∑ y : Fin (n + 1) → X,
        (∏ i : Fin (n + 1),
          (mixSimplex (if i = 0 then ν₀ else ν) (stepFlows G eval ν t.1)).1 (y i)) * f y := by
  unfold cExp
  have h1 : ∀ πs : Fin (n + 1) → Pol,
      ∑ xy : Fin (n + 1) → X × X,
          coupledStateDist G eval ν πs t.1 xy * f (fun i => (xy i).2) =
        ∑ y : Fin (n + 1) → X,
          (∏ i : Fin (n + 1), (stepFlows G eval ν t.1 (πs i)).1 (y i)) * f y := fun πs => by
    rw [← Equiv.sum_comp (pairArrowEquiv n X), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (∑ x : Fin (n + 1) → X,
      coupledStateDist G eval ν πs t.1 (fun i => (x i, y i)) * f y) = _
    rw [← Finset.sum_mul, coupledStateDist_snd G eval ν πs t.1 (le_of_lt t.2) y]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 : ∑ πs : Fin (n + 1) → Pol,
      polWeight ν₀ ν πs * ((∏ i : Fin (n + 1), (stepFlows G eval ν t.1 (πs i)).1 (y i)) * f y) =
      (∑ πs : Fin (n + 1) → Pol,
        ∏ i : Fin (n + 1),
          (if i = 0 then ν₀ else ν).1 (πs i) * (stepFlows G eval ν t.1 (πs i)).1 (y i)) * f y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun πs _ => ?_
    unfold polWeight
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [h2, sum_prod_eq_prod_sum (fun i π =>
    (if i = 0 then ν₀ else ν).1 π * (stepFlows G eval ν t.1 π).1 (y i))]
  rfl

/-- Lemma 3(3): Mean-square empirical concentration of `m̄_t^N` around `m_t^ν`. -/
lemma cExp_mbar_sub_m_l2Sq_eq (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (t : Fin T) :
    cExp G eval n ν₀ ν t.1
        (fun _ xy => l2Sq (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z)) =
      (1 / ((n + 1 : ℝ) ^ 2)) *
        ∑ i : Fin (n + 1),
          ∑ y : X, (mixSimplex (if i = 0 then ν₀ else ν) (stepFlows G eval ν t.1)).1 y *
            l2Sq (fun z => dirac y z - (popFlow G eval ν t).1 z) := by
  let L : Fin (n + 1) → Simplex X :=
    fun i => mixSimplex (if i = 0 then ν₀ else ν) (stepFlows G eval ν t.1)
  let m : Simplex X := popFlow G eval ν t
  have hL_ne0 : ∀ i : Fin (n + 1), i ≠ 0 → L i = m := fun i hi => by
    simp [L, m, popFlow, hi]
  rw [cExp_of_snd_only G eval n ν₀ ν t (fun y => l2Sq (fun z => (empDist y).1 z - m.1 z))]
  have hexp_sq : ∀ y : Fin (n + 1) → X,
      l2Sq (fun z => (empDist y).1 z - m.1 z) =
        (1 / ((n + 1 : ℝ) ^ 2)) *
          ∑ z : X, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (dirac (y i) z - m.1 z) * (dirac (y j) z - m.1 z) := fun y => by
    unfold l2Sq empDist
    have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
    have hcoord : ∀ z : X,
        ((∑ i : Fin (n + 1), dirac (y i) z) / (n + 1 : ℝ) - m.1 z) ^ 2 =
          (1 / ((n + 1 : ℝ) ^ 2)) *
            ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (dirac (y i) z - m.1 z) * (dirac (y j) z - m.1 z) := fun z => by
      have hdiff : (∑ i : Fin (n + 1), dirac (y i) z) / (n + 1 : ℝ) - m.1 z =
          (∑ i : Fin (n + 1), (dirac (y i) z - m.1 z)) / (n + 1 : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one, sub_div, mul_div_cancel_left₀ _ hpos]
      rw [hdiff, div_pow, sq, Finset.sum_mul]
      have h2 : ∑ i : Fin (n + 1),
            (dirac (y i) z - m.1 z) * ∑ j : Fin (n + 1), (dirac (y j) z - m.1 z) =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (dirac (y i) z - m.1 z) * (dirac (y j) z - m.1 z) :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [h2, div_eq_mul_inv, mul_comm, one_div]
    simp_rw [hcoord, ← Finset.mul_sum]
  simp_rw [hexp_sq]
  have hpull : ∑ y : Fin (n + 1) → X,
      (∏ k : Fin (n + 1), (L k).1 (y k)) *
        ((1 / ((n + 1 : ℝ) ^ 2)) *
          ∑ z : X, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (dirac (y i) z - m.1 z) * (dirac (y j) z - m.1 z)) =
      (1 / ((n + 1 : ℝ) ^ 2)) *
        ∑ z : X, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          ∑ y : Fin (n + 1) → X,
            (∏ k : Fin (n + 1), (L k).1 (y k)) *
              ((dirac (y i) z - m.1 z) * (dirac (y j) z - m.1 z)) := by
    have h1 : ∀ y : Fin (n + 1) → X,
        (∏ k : Fin (n + 1), (L k).1 (y k)) *
          ((1 / ((n + 1 : ℝ) ^ 2)) *
            ∑ z : X, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (dirac (y i) z - m.1 z) * (dirac (y j) z - m.1 z)) =
        (1 / ((n + 1 : ℝ) ^ 2)) *
          ∑ z : X, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (∏ k : Fin (n + 1), (L k).1 (y k)) *
              ((dirac (y i) z - m.1 z) * (dirac (y j) z - m.1 z)) := fun y => by
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp_rw [h1]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hpull]
  congr 1
  have hterm : ∀ z : X, ∀ i j : Fin (n + 1),
      ∑ y : Fin (n + 1) → X,
        (∏ k : Fin (n + 1), (L k).1 (y k)) *
          ((dirac (y i) z - m.1 z) * (dirac (y j) z - m.1 z)) =
      if i = j then ∑ b : X, (L i).1 b * (dirac b z - m.1 z) ^ 2 else 0 := by
    intro z i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← sq]
      exact sum_prod_apply_single L i (fun b => (dirac b z - m.1 z) ^ 2)
    · simp only [hij, ↓reduceIte]
      rw [sum_prod_apply_pair L hij (fun b => dirac b z - m.1 z) (fun b => dirac b z - m.1 z)]
      by_cases hi0 : i = 0
      · have hj0 : j ≠ 0 := fun h => hij (hi0.trans h.symm)
        rw [hL_ne0 j hj0, lemma1_mean_zero m z, mul_zero]
      · rw [hL_ne0 i hi0, lemma1_mean_zero m z, zero_mul]
  simp_rw [hterm]
  have hcollapse : ∀ z : X, ∀ i : Fin (n + 1),
      ∑ j : Fin (n + 1), (if i = j then ∑ b : X, (L i).1 b * (dirac b z - m.1 z) ^ 2 else 0) =
        ∑ b : X, (L i).1 b * (dirac b z - m.1 z) ^ 2 := fun z i => by simp
  simp_rw [hcollapse]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  rfl

/-- Lemma 3(3), Case (a): for arbitrary `ν₀`, `E[‖m̄_t - m_t^ν‖₂] ≤ √(N + 1) / N`. -/
lemma cExp_mbar_sub_m_l2Norm_le_general (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (t : Fin T) :
    cExp G eval n ν₀ ν t.1
        (fun _ xy => l2Norm (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z)) ≤
      Real.sqrt ((n + 1 : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have hsq : cExp G eval n ν₀ ν t.1
      (fun _ xy => l2Sq (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z)) ≤
      (((n + 1 : ℕ) + 1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
    rw [cExp_mbar_sub_m_l2Sq_eq]
    have hsum_le : ∑ i : Fin (n + 1),
        ∑ y : X, (mixSimplex (if i = 0 then ν₀ else ν) (stepFlows G eval ν t.1)).1 y *
          l2Sq (fun z => dirac y z - (popFlow G eval ν t).1 z) ≤ (n + 1 : ℕ) + 1 := by
      rw [Fin.sum_univ_succ]
      have h0 : ∑ y : X, (mixSimplex ν₀ (stepFlows G eval ν t.1)).1 y *
          l2Sq (fun z => dirac y z - (popFlow G eval ν t).1 z) ≤ 2 := by
        calc
          _ ≤ ∑ y : X, (mixSimplex ν₀ (stepFlows G eval ν t.1)).1 y * 2 :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (lemma1_dirac_sub_simplex_sq_le_two y _)
                ((mixSimplex _ _).nonneg y)
          _ = 2 := by rw [← Finset.sum_mul, (mixSimplex _ _).sum_eq_one, one_mul]
      have hrest : ∑ j : Fin n,
          ∑ y : X, (mixSimplex (if j.succ = 0 then ν₀ else ν) (stepFlows G eval ν t.1)).1 y *
            l2Sq (fun z => dirac y z - (popFlow G eval ν t).1 z) ≤ (n : ℝ) := by
        calc
          _ ≤ ∑ _j : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj : j.succ ≠ 0 := Fin.succ_ne_zero j
            simp only [hj, ↓reduceIte]
            exact lemma1_variance_le_one (popFlow G eval ν t)
          _ = (n : ℝ) := by simp
      simp only [↓reduceIte]
      push_cast
      linarith
    have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℝ) ^ 2) := by positivity
    calc
      (1 / ((n + 1 : ℝ) ^ 2)) * _ ≤ (1 / ((n + 1 : ℝ) ^ 2)) * (((n + 1 : ℕ) + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le hpos
      _ = ((n + 1 : ℕ) + 1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) := by push_cast; ring
  calc
    cExp G eval n ν₀ ν t.1
        (fun _ xy => l2Norm (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z))
        ≤ Real.sqrt (cExp G eval n ν₀ ν t.1
            (fun _ xy => l2Sq (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z))) :=
          cExp_sqrt_le_sqrt_cExp G eval n ν₀ ν t.1 _ fun _ _ => l2Sq_nonneg _
    _ ≤ Real.sqrt (((n + 1 : ℕ) + 1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((n + 1 : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]

/-- Lemma 3(3), Case (b): when `ν₀ = ν`, `E[‖m̄_t - m_t^ν‖₂] ≤ 1 / √N`. -/
lemma cExp_mbar_sub_m_l2Norm_le_obey (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν : Simplex Pol) (t : Fin T) :
    cExp G eval n ν ν t.1
        (fun _ xy => l2Norm (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z)) ≤
      1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  have hsq : cExp G eval n ν ν t.1
      (fun _ xy => l2Sq (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z)) ≤
      1 / ((n + 1 : ℕ) : ℝ) := by
    rw [cExp_mbar_sub_m_l2Sq_eq]
    have hsum_le : ∑ i : Fin (n + 1),
        ∑ y : X, (mixSimplex (if i = 0 then ν else ν) (stepFlows G eval ν t.1)).1 y *
          l2Sq (fun z => dirac y z - (popFlow G eval ν t).1 z) ≤ ((n + 1 : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [ite_self]
          exact lemma1_variance_le_one (popFlow G eval ν t)
        _ = ((n + 1 : ℕ) : ℝ) := by simp
    have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℝ) ^ 2) := by positivity
    have hn : ((n + 1 : ℝ)) ≠ 0 := by positivity
    calc
      (1 / ((n + 1 : ℝ) ^ 2)) * _ ≤ (1 / ((n + 1 : ℝ) ^ 2)) * ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le hpos
      _ = 1 / ((n + 1 : ℕ) : ℝ) := by push_cast; field_simp [hn]
  calc
    cExp G eval n ν ν t.1
        (fun _ xy => l2Norm (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z))
        ≤ Real.sqrt (cExp G eval n ν ν t.1
            (fun _ xy => l2Sq (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z))) :=
          cExp_sqrt_le_sqrt_cExp G eval n ν ν t.1 _ fun _ _ => l2Sq_nonneg _
    _ ≤ Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hsq
    _ = 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [Real.sqrt_div (by positivity), Real.sqrt_one]

/-!
Section 5: Coupling Error Recursion (Lemma 4) and Uniform Payoff Approximation (Theorem 1)
-/

/-- Expected disagreement indicator `E[1_{X_k^j ≠ Y_k^j}]`. -/
noncomputable def expD (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (k : ℕ) (j : Fin (n + 1)) : ℝ :=
  cExp G eval n ν₀ ν k (fun _ xy => if (xy j).1 ≠ (xy j).2 then 1 else 0)

/-- Average expected disagreement `e_k = (1 / N) ∑_j E[D_k^j]`. -/
noncomputable def avgExpD (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (k : ℕ) : ℝ :=
  (∑ j : Fin (n + 1), expD G eval n ν₀ ν k j) / ((n + 1 : ℕ) : ℝ)

/-- Expected empirical-measure error `M_t = E[‖m̂_t^N - m_t^ν‖₂]`. -/
noncomputable def empErr (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (t : Fin T) : ℝ :=
  cExp G eval n ν₀ ν t.1
    (fun _ xy => l2Norm (fun z => (empDist (fun i => (xy i).1)).1 z - (popFlow G eval ν t).1 z))

lemma expD_zero (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (j : Fin (n + 1)) :
    expD G eval n ν₀ ν 0 j = 0 := by
  unfold expD cExp coupledStateDist markovStateDist coupledInit
  refine Finset.sum_eq_zero fun πs _ => mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun xy _ => ?_
  by_cases h : (xy j).1 = (xy j).2
  · simp [h]
  · have hprod : (∏ i : Fin (n + 1), if (xy i).1 = (xy i).2 then G.μ₀.1 (xy i).1 else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h])
    simp [hprod]

lemma avgExpD_zero (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) :
    avgExpD G eval n ν₀ ν 0 = 0 := by
  unfold avgExpD
  simp [expD_zero]

lemma empDist_sub_empDist_le {n : ℕ} (xy : Fin (n + 1) → X × X) :
    l2Norm (fun z => (empDist (fun i => (xy i).1)).1 z - (empDist (fun i => (xy i).2)).1 z) ≤
      Real.sqrt 2 * ((∑ i : Fin (n + 1), if (xy i).1 ≠ (xy i).2 then (1 : ℝ) else 0) /
        ((n + 1 : ℕ) : ℝ)) := by
  have hrewrite : (fun z => (empDist (fun i => (xy i).1)).1 z - (empDist (fun i => (xy i).2)).1 z) =
      fun z => (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ i : Fin (n + 1), (dirac (xy i).1 z - dirac (xy i).2 z) := by
    ext z
    unfold empDist
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    ring
  rw [hrewrite, l2Norm_smul_nonneg (by positivity)]
  calc
    (1 / ((n + 1 : ℕ) : ℝ)) * l2Norm (fun z => ∑ i : Fin (n + 1), (dirac (xy i).1 z - dirac (xy i).2 z))
        ≤ (1 / ((n + 1 : ℕ) : ℝ)) *
            ∑ i : Fin (n + 1), l2Norm (fun z => dirac (xy i).1 z - dirac (xy i).2 z) :=
          mul_le_mul_of_nonneg_left (l2Norm_sum_le Finset.univ _) (by positivity)
    _ = (1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ i : Fin (n + 1), Real.sqrt 2 * (if (xy i).1 ≠ (xy i).2 then (1 : ℝ) else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lemma1_dirac_sub_dirac]
          by_cases h : (xy i).1 = (xy i).2 <;> simp [h]
    _ = Real.sqrt 2 * ((∑ i : Fin (n + 1), if (xy i).1 ≠ (xy i).2 then (1 : ℝ) else 0) /
          ((n + 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]; ring

lemma empErr_le_sqrt_two_avgExpD_add (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (t : Fin T) (η : ℝ)
    (hη : cExp G eval n ν₀ ν t.1
      (fun _ xy => l2Norm (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z)) ≤ η) :
    empErr G eval n ν₀ ν t ≤ Real.sqrt 2 * avgExpD G eval n ν₀ ν t.1 + η := by
  unfold empErr
  have hpt : ∀ (πs : Fin (n + 1) → Pol) (xy : Fin (n + 1) → X × X),
      l2Norm (fun z => (empDist (fun i => (xy i).1)).1 z - (popFlow G eval ν t).1 z) ≤
        Real.sqrt 2 * ((∑ i : Fin (n + 1), if (xy i).1 ≠ (xy i).2 then (1 : ℝ) else 0) /
          ((n + 1 : ℕ) : ℝ)) +
        l2Norm (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z) := fun _ xy =>
    (l2Norm_sub_le _ (empDist (fun i => (xy i).2)).1 _).trans
      (add_le_add (empDist_sub_empDist_le xy) le_rfl)
  have h1 := cExp_mono G eval n ν₀ ν t.1 hpt
  rw [cExp_add, cExp_mul_const] at h1
  have havg : cExp G eval n ν₀ ν t.1
      (fun _ xy => (∑ i : Fin (n + 1), if (xy i).1 ≠ (xy i).2 then (1 : ℝ) else 0) /
        ((n + 1 : ℕ) : ℝ)) = avgExpD G eval n ν₀ ν t.1 := by
    unfold avgExpD expD cExp
    have hdiv : ∀ πs xy,
        coupledStateDist G eval ν πs t.1 xy *
            ((∑ i : Fin (n + 1), if (xy i).1 ≠ (xy i).2 then (1 : ℝ) else 0) /
              ((n + 1 : ℕ) : ℝ)) =
          (∑ i : Fin (n + 1), coupledStateDist G eval ν πs t.1 xy *
            (if (xy i).1 ≠ (xy i).2 then (1 : ℝ) else 0)) / ((n + 1 : ℕ) : ℝ) := fun πs xy => by
      rw [← mul_div_assoc, Finset.mul_sum]
    simp_rw [hdiv, ← Finset.sum_div, ← mul_div_assoc, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n + 1) → X × X))),
      Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [havg] at h1
  linarith

/-- One-step recursion (1): `E[D_{k+1}^j] ≤ E[D_k^j] + L̃_p · M_k`. -/
lemma expD_step (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (k : ℕ) (hk : k < T) (j : Fin (n + 1)) :
    expD G eval n ν₀ ν (k + 1) j ≤ expD G eval n ν₀ ν k j + L_p_tilde G * empErr G eval n ν₀ ν ⟨k, hk⟩ := by
  have hpeel : expD G eval n ν₀ ν (k + 1) j =
      cExp G eval n ν₀ ν k (fun πs xy =>
        tvDist
          (G.p ⟨k, hk⟩ (xy j).1 (eval (πs j) ⟨k, hk⟩ (xy j).1) (empDist (fun i => (xy i).1))).1
          (G.p ⟨k, hk⟩ (xy j).2 (eval (πs j) ⟨k, hk⟩ (xy j).2) (popFlow G eval ν ⟨k, hk⟩)).1) := by
    unfold expD cExp
    refine Finset.sum_congr rfl fun πs _ => ?_
    congr 1
    simp_rw [coupledStateDist_succ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have : ∀ xy' : Fin (n + 1) → X × X,
        coupledStateDist G eval ν πs k xy * coupledKernel G eval ν πs k xy xy' *
          (if (xy' j).1 ≠ (xy' j).2 then (1 : ℝ) else 0) =
        coupledStateDist G eval ν πs k xy *
          (coupledKernel G eval ν πs k xy xy' * (if (xy' j).1 ≠ (xy' j).2 then (1 : ℝ) else 0)) :=
      fun _ => by ring
    simp_rw [this, ← Finset.mul_sum]
    congr 1
    unfold coupledKernel
    simp only [hk, ↓reduceDIte]
    let q : Fin (n + 1) → Simplex (X × X) := fun i =>
      maxCoupling
        (G.p ⟨k, hk⟩ (xy i).1 (eval (πs i) ⟨k, hk⟩ (xy i).1) (empDist (fun i => (xy i).1)))
        (G.p ⟨k, hk⟩ (xy i).2 (eval (πs i) ⟨k, hk⟩ (xy i).2) (popFlow G eval ν ⟨k, hk⟩))
    have h1 := sum_prod_apply_single q j (fun b : X × X => if b.1 ≠ b.2 then (1 : ℝ) else 0)
    exact h1.trans (maxCoupling_offDiag_eq_tv _ _)
  rw [hpeel]
  have hpt : ∀ (πs : Fin (n + 1) → Pol) (xy : Fin (n + 1) → X × X),
      tvDist
        (G.p ⟨k, hk⟩ (xy j).1 (eval (πs j) ⟨k, hk⟩ (xy j).1) (empDist (fun i => (xy i).1))).1
        (G.p ⟨k, hk⟩ (xy j).2 (eval (πs j) ⟨k, hk⟩ (xy j).2) (popFlow G eval ν ⟨k, hk⟩)).1 ≤
      (if (xy j).1 ≠ (xy j).2 then (1 : ℝ) else 0) +
        L_p_tilde G *
          l2Norm (fun z => (empDist (fun i => (xy i).1)).1 z - (popFlow G eval ν ⟨k, hk⟩).1 z) := by
    intro πs xy
    by_cases hxy : (xy j).1 = (xy j).2
    · simp only [hxy, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      have h1 := lemma1_tv_le_l2
        (G.p ⟨k, hk⟩ (xy j).2 (eval (πs j) ⟨k, hk⟩ (xy j).2) (empDist (fun i => (xy i).1))).1
        (G.p ⟨k, hk⟩ (xy j).2 (eval (πs j) ⟨k, hk⟩ (xy j).2) (popFlow G eval ν ⟨k, hk⟩)).1
      have h2 := G.p_lip ⟨k, hk⟩ (xy j).2 (eval (πs j) ⟨k, hk⟩ (xy j).2)
        (empDist (fun i => (xy i).1)) (popFlow G eval ν ⟨k, hk⟩)
      unfold L_p_tilde
      calc
        _ ≤ (Real.sqrt (Fintype.card X : ℝ) / 2) *
              (G.L_p * l2Norm (fun z => (empDist (fun i => (xy i).1)).1 z -
                (popFlow G eval ν ⟨k, hk⟩).1 z)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = ((Real.sqrt (Fintype.card X : ℝ) / 2) * G.L_p) *
              l2Norm (fun z => (empDist (fun i => (xy i).1)).1 z -
                (popFlow G eval ν ⟨k, hk⟩).1 z) := by ring
    · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
      have htv1 := tvDist_le_one
        (G.p ⟨k, hk⟩ (xy j).1 (eval (πs j) ⟨k, hk⟩ (xy j).1) (empDist (fun i => (xy i).1)))
        (G.p ⟨k, hk⟩ (xy j).2 (eval (πs j) ⟨k, hk⟩ (xy j).2) (popFlow G eval ν ⟨k, hk⟩))
      have hnonneg : 0 ≤ L_p_tilde G *
          l2Norm (fun z => (empDist (fun i => (xy i).1)).1 z - (popFlow G eval ν ⟨k, hk⟩).1 z) :=
        mul_nonneg (L_p_tilde_nonneg G) (l2Norm_nonneg _)
      linarith
  have hmono := cExp_mono G eval n ν₀ ν k hpt
  rw [cExp_add, cExp_mul_const] at hmono
  exact hmono

lemma avgExpD_step (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (k : ℕ) (hk : k < T) :
    avgExpD G eval n ν₀ ν (k + 1) ≤ avgExpD G eval n ν₀ ν k + L_p_tilde G * empErr G eval n ν₀ ν ⟨k, hk⟩ := by
  unfold avgExpD
  have hsum : ∑ j : Fin (n + 1), expD G eval n ν₀ ν (k + 1) j ≤
      (∑ j : Fin (n + 1), expD G eval n ν₀ ν k j) +
        ((n + 1 : ℕ) : ℝ) * (L_p_tilde G * empErr G eval n ν₀ ν ⟨k, hk⟩) := by
    calc
      ∑ j : Fin (n + 1), expD G eval n ν₀ ν (k + 1) j
          ≤ ∑ j : Fin (n + 1), (expD G eval n ν₀ ν k j + L_p_tilde G * empErr G eval n ν₀ ν ⟨k, hk⟩) :=
            Finset.sum_le_sum fun j _ => expD_step G eval n ν₀ ν k hk j
      _ = (∑ j : Fin (n + 1), expD G eval n ν₀ ν k j) +
            ((n + 1 : ℕ) : ℝ) * (L_p_tilde G * empErr G eval n ν₀ ν ⟨k, hk⟩) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  calc
    ∑ j : Fin (n + 1), expD G eval n ν₀ ν (k + 1) j
        ≤ (∑ j : Fin (n + 1), expD G eval n ν₀ ν k j) +
            ((n + 1 : ℕ) : ℝ) * (L_p_tilde G * empErr G eval n ν₀ ν ⟨k, hk⟩) := hsum
    _ = ((∑ j : Fin (n + 1), expD G eval n ν₀ ν k j) / ((n + 1 : ℕ) : ℝ) +
          L_p_tilde G * empErr G eval n ν₀ ν ⟨k, hk⟩) * ((n + 1 : ℕ) : ℝ) := by
          field_simp [ne_of_gt hpos]

/-- Lemma 4: Propagation of chaos bounds on `S_k = √2 e_k + η`, `M_t`, and `E[D_t^j]`. -/
lemma lemma4_S_bound (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (η : ℝ)
    (hη : ∀ t : Fin T, cExp G eval n ν₀ ν t.1
      (fun _ xy => l2Norm (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z)) ≤ η) :
    ∀ k : ℕ, k ≤ T → Real.sqrt 2 * avgExpD G eval n ν₀ ν k + η ≤ (alpha G) ^ k * η
  | 0, _ => by
      simp [avgExpD_zero]
  | k + 1, hk => by
      have hk' : k < T := Nat.lt_of_succ_le hk
      have ih := lemma4_S_bound G eval n ν₀ ν η hη k (le_of_lt hk')
      have hM := empErr_le_sqrt_two_avgExpD_add G eval n ν₀ ν ⟨k, hk'⟩ η (hη ⟨k, hk'⟩)
      have he := avgExpD_step G eval n ν₀ ν k hk'
      have hLp : 0 ≤ Real.sqrt 2 * L_p_tilde G := mul_nonneg (Real.sqrt_nonneg _) (L_p_tilde_nonneg G)
      have hstep : Real.sqrt 2 * avgExpD G eval n ν₀ ν (k + 1) + η ≤
          alpha G * (Real.sqrt 2 * avgExpD G eval n ν₀ ν k + η) := by
        unfold alpha
        nlinarith [Real.sqrt_nonneg 2]
      calc
        Real.sqrt 2 * avgExpD G eval n ν₀ ν (k + 1) + η
            ≤ alpha G * (Real.sqrt 2 * avgExpD G eval n ν₀ ν k + η) := hstep
        _ ≤ alpha G * ((alpha G) ^ k * η) :=
            mul_le_mul_of_nonneg_left ih (by linarith [one_le_alpha G])
        _ = (alpha G) ^ (k + 1) * η := by ring

lemma lemma4_empErr_le (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (η : ℝ)
    (hη : ∀ t : Fin T, cExp G eval n ν₀ ν t.1
      (fun _ xy => l2Norm (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z)) ≤ η)
    (t : Fin T) :
    empErr G eval n ν₀ ν t ≤ (alpha G) ^ t.1 * η :=
  (empErr_le_sqrt_two_avgExpD_add G eval n ν₀ ν t η (hη t)).trans
    (lemma4_S_bound G eval n ν₀ ν η hη t.1 (le_of_lt t.2))

lemma lemma4_expD_le (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (η : ℝ)
    (hη : ∀ t : Fin T, cExp G eval n ν₀ ν t.1
      (fun _ xy => l2Norm (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z)) ≤ η)
    (j : Fin (n + 1)) :
    ∀ k : ℕ, k ≤ T → expD G eval n ν₀ ν k j ≤ ((alpha G) ^ k - 1) / Real.sqrt 2 * η
  | 0, _ => by
      simp [expD_zero]
  | k + 1, hk => by
      have hk' : k < T := Nat.lt_of_succ_le hk
      have ih := lemma4_expD_le G eval n ν₀ ν η hη j k (le_of_lt hk')
      have hM := lemma4_empErr_le G eval n ν₀ ν η hη ⟨k, hk'⟩
      have hstep := expD_step G eval n ν₀ ν k hk' j
      have hsq2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      have halg : ((alpha G) ^ k - 1) / Real.sqrt 2 * η +
            L_p_tilde G * ((alpha G) ^ k * η) =
          ((alpha G) ^ (k + 1) - 1) / Real.sqrt 2 * η := by
        unfold alpha
        field_simp [hsq2]
        ring
      calc
        expD G eval n ν₀ ν (k + 1) j
            ≤ expD G eval n ν₀ ν k j + L_p_tilde G * empErr G eval n ν₀ ν ⟨k, hk'⟩ := hstep
        _ ≤ ((alpha G) ^ k - 1) / Real.sqrt 2 * η + L_p_tilde G * ((alpha G) ^ k * η) :=
            add_le_add ih (mul_le_mul_of_nonneg_left hM (L_p_tilde_nonneg G))
        _ = ((alpha G) ^ (k + 1) - 1) / Real.sqrt 2 * η := halg

/-- Unified fixed-`ν` payoff approximation bound for arbitrary player-`0` law `ν₀`. -/
lemma unified_payoff_approx (G : Game X A T) (eval : Pol → Fin T → X → A) (n : ℕ)
    (ν₀ ν : Simplex Pol) (η : ℝ)
    (hη : ∀ t : Fin T, cExp G eval n ν₀ ν t.1
      (fun _ xy => l2Norm (fun z => (empDist (fun i => (xy i).2)).1 z - (popFlow G eval ν t).1 z)) ≤ η) :
    |(∑ πs : Fin (n + 1) → Pol, polWeight ν₀ ν πs * player0ExpectedReward G eval πs) -
      (∑ π : Pol, ν₀.1 π * J_inf_gen G eval ν π)| ≤ C₀ G * η := by
  have hX_rew : ∑ πs : Fin (n + 1) → Pol, polWeight ν₀ ν πs * player0ExpectedReward G eval πs =
      ∑ t : Fin T, cExp G eval n ν₀ ν t.1 (fun πs xy =>
        G.r t (xy 0).1 (eval (πs 0) t (xy 0).1) (empDist (fun i => (xy i).1))) := by
    have h1 : ∀ πs : Fin (n + 1) → Pol,
        polWeight ν₀ ν πs * player0ExpectedReward G eval πs =
          ∑ t : Fin T, polWeight ν₀ ν πs * ∑ x : Fin (n + 1) → X,
            nPlayerStateDist G eval πs t.1 x * G.r t (x 0) (eval (πs 0) t (x 0)) (empDist x) :=
      fun πs => by rw [player0ExpectedReward_eq_sum_stateDist, Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold cExp
    refine Finset.sum_congr rfl fun πs _ => ?_
    congr 1
    rw [← Equiv.sum_comp (pairArrowEquiv n X), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = ∑ y : Fin (n + 1) → X,
      coupledStateDist G eval ν πs t.1 (fun i => (x i, y i)) *
        G.r t (x 0) (eval (πs 0) t (x 0)) (empDist x)
    rw [← Finset.sum_mul, coupledStateDist_fst G eval ν πs t.1 x]
  have hY_rew : ∑ π : Pol, ν₀.1 π * J_inf_gen G eval ν π =
      ∑ t : Fin T, cExp G eval n ν₀ ν t.1 (fun πs xy =>
        G.r t (xy 0).2 (eval (πs 0) t (xy 0).2) (popFlow G eval ν t)) := by
    have h1 : ∀ π : Pol,
        ν₀.1 π * J_inf_gen G eval ν π =
          ∑ t : Fin T, ν₀.1 π * ∑ x : X,
            (typeFlow G eval ν π t).1 x * G.r t x (eval π t x) (popFlow G eval ν t) :=
      fun π => by unfold J_inf_gen; rw [Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold cExp
    have hinner : ∀ πs : Fin (n + 1) → Pol,
        ∑ xy : Fin (n + 1) → X × X, coupledStateDist G eval ν πs t.1 xy *
            G.r t (xy 0).2 (eval (πs 0) t (xy 0).2) (popFlow G eval ν t) =
          ∑ x : X, (typeFlow G eval ν (πs 0) t).1 x *
            G.r t x (eval (πs 0) t x) (popFlow G eval ν t) := fun πs => by
      rw [← Equiv.sum_comp (pairArrowEquiv n X), Fintype.sum_prod_type, Finset.sum_comm]
      have hmarg : ∀ y : Fin (n + 1) → X,
          ∑ x : Fin (n + 1) → X, coupledStateDist G eval ν πs t.1 (fun i => (x i, y i)) *
              G.r t (y 0) (eval (πs 0) t (y 0)) (popFlow G eval ν t) =
            (∏ i : Fin (n + 1), (stepFlows G eval ν t.1 (πs i)).1 (y i)) *
              G.r t (y 0) (eval (πs 0) t (y 0)) (popFlow G eval ν t) := fun y => by
        rw [← Finset.sum_mul, coupledStateDist_snd G eval ν πs t.1 (le_of_lt t.2) y]
      change (∑ y : Fin (n + 1) → X, ∑ x : Fin (n + 1) → X,
        coupledStateDist G eval ν πs t.1 (fun i => (x i, y i)) *
          G.r t (y 0) (eval (πs 0) t (y 0)) (popFlow G eval ν t)) = _
      simp_rw [hmarg]
      exact sum_prod_apply_single (fun i => stepFlows G eval ν t.1 (πs i)) 0
        (fun x => G.r t x (eval (πs 0) t x) (popFlow G eval ν t))
    simp_rw [hinner]
    have hsp := sum_prod_apply_single (fun i : Fin (n + 1) => if i = 0 then ν₀ else ν) 0
      (fun π => ∑ x : X, (typeFlow G eval ν π t).1 x *
        G.r t x (eval π t x) (popFlow G eval ν t))
    simpa only [↓reduceIte, polWeight] using hsp.symm
  rw [hX_rew, hY_rew, ← Finset.sum_sub_distrib]
  calc
    |∑ t : Fin T, (cExp G eval n ν₀ ν t.1 (fun πs xy =>
          G.r t (xy 0).1 (eval (πs 0) t (xy 0).1) (empDist (fun i => (xy i).1))) -
        cExp G eval n ν₀ ν t.1 (fun πs xy =>
          G.r t (xy 0).2 (eval (πs 0) t (xy 0).2) (popFlow G eval ν t)))|
        ≤ ∑ t : Fin T, |cExp G eval n ν₀ ν t.1 (fun πs xy =>
            G.r t (xy 0).1 (eval (πs 0) t (xy 0).1) (empDist (fun i => (xy i).1))) -
          cExp G eval n ν₀ ν t.1 (fun πs xy =>
            G.r t (xy 0).2 (eval (πs 0) t (xy 0).2) (popFlow G eval ν t))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : Fin T, (R_osc G / Real.sqrt 2 * ((alpha G) ^ t.1 - 1) +
          G.L_r * (alpha G) ^ t.1) * η := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hsub : cExp G eval n ν₀ ν t.1 (fun πs xy =>
                G.r t (xy 0).1 (eval (πs 0) t (xy 0).1) (empDist (fun i => (xy i).1))) -
              cExp G eval n ν₀ ν t.1 (fun πs xy =>
                G.r t (xy 0).2 (eval (πs 0) t (xy 0).2) (popFlow G eval ν t)) =
              cExp G eval n ν₀ ν t.1 (fun πs xy =>
                G.r t (xy 0).1 (eval (πs 0) t (xy 0).1) (empDist (fun i => (xy i).1)) -
                  G.r t (xy 0).2 (eval (πs 0) t (xy 0).2) (popFlow G eval ν t)) := by
            have := cExp_add G eval n ν₀ ν t.1
              (fun πs xy => G.r t (xy 0).1 (eval (πs 0) t (xy 0).1) (empDist (fun i => (xy i).1)) -
                G.r t (xy 0).2 (eval (πs 0) t (xy 0).2) (popFlow G eval ν t))
              (fun πs xy => G.r t (xy 0).2 (eval (πs 0) t (xy 0).2) (popFlow G eval ν t))
            simp only [sub_add_cancel] at this
            linarith
          rw [hsub]
          have hpt : ∀ (πs : Fin (n + 1) → Pol) (xy : Fin (n + 1) → X × X),
              |G.r t (xy 0).1 (eval (πs 0) t (xy 0).1) (empDist (fun i => (xy i).1)) -
                  G.r t (xy 0).2 (eval (πs 0) t (xy 0).2) (popFlow G eval ν t)| ≤
                R_osc G * (if (xy 0).1 ≠ (xy 0).2 then (1 : ℝ) else 0) +
                  G.L_r * l2Norm (fun z => (empDist (fun i => (xy i).1)).1 z -
                    (popFlow G eval ν t).1 z) := by
            intro πs xy
            by_cases h0 : (xy 0).1 = (xy 0).2
            · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
              exact G.r_lip t (xy 0).2 (eval (πs 0) t (xy 0).2)
                (empDist (fun i => (xy i).1)) (popFlow G eval ν t)
            · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
              have hosc := abs_r_sub_r_le_R_osc G t (xy 0).1 (xy 0).2
                (eval (πs 0) t (xy 0).1) (eval (πs 0) t (xy 0).2)
                (empDist (fun i => (xy i).1)) (popFlow G eval ν t)
              have hnonneg : 0 ≤ G.L_r * l2Norm (fun z => (empDist (fun i => (xy i).1)).1 z -
                  (popFlow G eval ν t).1 z) := mul_nonneg G.L_r_nonneg (l2Norm_nonneg _)
              linarith
          have h1 := (abs_cExp_le G eval n ν₀ ν t.1 _).trans (cExp_mono G eval n ν₀ ν t.1 hpt)
          rw [cExp_add, cExp_mul_const, cExp_mul_const] at h1
          have hd0 := lemma4_expD_le G eval n ν₀ ν η hη 0 t.1 (le_of_lt t.2)
          have hM := lemma4_empErr_le G eval n ν₀ ν η hη t
          calc
            _ ≤ R_osc G * (((alpha G) ^ t.1 - 1) / Real.sqrt 2 * η) +
                  G.L_r * ((alpha G) ^ t.1 * η) :=
              h1.trans (add_le_add (mul_le_mul_of_nonneg_left hd0 (R_osc_nonneg G))
                (mul_le_mul_of_nonneg_left hM G.L_r_nonneg))
            _ = (R_osc G / Real.sqrt 2 * ((alpha G) ^ t.1 - 1) +
                  G.L_r * (alpha G) ^ t.1) * η := by ring
    _ = C₀ G * η := by unfold C₀; rw [Finset.sum_mul]

/-- Theorem 1(1): Uniform fixed-`ν` payoff bound for a tagged deviating policy `π'`. -/
theorem theorem1_J_N_gen (G : Game X A T) (eval : Pol → Fin T → X → A)
    (N : ℕ) (hN : 1 ≤ N) (ν : Simplex Pol) (π' : Pol) :
    |J_N_cond_gen G eval N π' ν - J_inf_gen G eval ν π'| ≤
      C₀ G * (Real.sqrt ((N : ℝ) + 1) / (N : ℝ)) := by
  cases N with
  | zero => omega
  | succ n =>
    have h1 := unified_payoff_approx G eval n (diracSimplex π') ν
      (Real.sqrt ((n + 1 : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ))
      (fun t => cExp_mbar_sub_m_l2Norm_le_general G eval n (diracSimplex π') ν t)
    have hlhs : ∑ πs : Fin (n + 1) → Pol, polWeight (diracSimplex π') ν πs *
          player0ExpectedReward G eval πs = J_N_cond_gen G eval (n + 1) π' ν := by
      simp only [J_N_cond_gen]
      rw [← Equiv.sum_comp (finConsEquiv Pol n), Fintype.sum_prod_type]
      have hterm : ∀ π₀ : Pol,
          ∑ πs : Fin n → Pol, polWeight (diracSimplex π') ν (Fin.cons π₀ πs) *
              player0ExpectedReward G eval (Fin.cons π₀ πs) =
            dirac π' π₀ * ∑ πs : Fin n → Pol,
              (∏ j : Fin n, ν.1 (πs j)) * player0ExpectedReward G eval (Fin.cons π₀ πs) := fun π₀ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun πs _ => ?_
        unfold polWeight
        rw [Fin.prod_univ_succ]
        simp [diracSimplex, Fin.succ_ne_zero, mul_assoc]
      simp_rw [finConsEquiv, Equiv.coe_fn_mk, hterm]
      exact sum_dirac_mul π' _
    have hrhs : ∑ π : Pol, (diracSimplex π').1 π * J_inf_gen G eval ν π = J_inf_gen G eval ν π' :=
      sum_dirac_mul π' _
    rwa [hlhs, hrhs] at h1

/-- Theorem 1(2): Uniform fixed-`ν` payoff bound for the obeying profile. -/
theorem theorem1_V_N_obey_gen (G : Game X A T) (eval : Pol → Fin T → X → A)
    (N : ℕ) (hN : 1 ≤ N) (ν : Simplex Pol) :
    |V_N_obey_cond_gen G eval N ν - V_inf_obey_cond_gen G eval ν| ≤
      C₀ G / Real.sqrt (N : ℝ) := by
  cases N with
  | zero => omega
  | succ n =>
    have h1 := unified_payoff_approx G eval n ν ν (1 / Real.sqrt ((n + 1 : ℕ) : ℝ))
      (fun t => cExp_mbar_sub_m_l2Norm_le_obey G eval n ν t)
    have hlhs : ∑ πs : Fin (n + 1) → Pol, polWeight ν ν πs * player0ExpectedReward G eval πs =
        V_N_obey_cond_gen G eval (n + 1) ν := by
      simp only [V_N_obey_cond_gen, polWeight, ite_self]
    rw [hlhs, mul_one_div] at h1
    exact h1

/-- Theorem 1(3): Uniform fixed-`ν` payoff bound for any deviation map `u : Pol → Pol`. -/
theorem theorem1_V_N_dev_gen (G : Game X A T) (eval : Pol → Fin T → X → A)
    (N : ℕ) (hN : 1 ≤ N) (u : Pol → Pol) (ν : Simplex Pol) :
    |V_N_dev_cond_gen G eval N u ν - V_inf_dev_cond_gen G eval u ν| ≤
      C₀ G * (Real.sqrt ((N : ℝ) + 1) / (N : ℝ)) := by
  cases N with
  | zero => omega
  | succ n =>
    rw [V_N_dev_cond_gen_eq]
    unfold V_inf_dev_cond_gen
    rw [← Finset.sum_sub_distrib]
    have hsub : ∀ π : Pol, ν.1 π * J_N_cond_gen G eval (n + 1) (u π) ν -
        ν.1 π * J_inf_gen G eval ν (u π) =
        ν.1 π * (J_N_cond_gen G eval (n + 1) (u π) ν - J_inf_gen G eval ν (u π)) := fun π => by ring
    simp_rw [hsub]
    calc
      |∑ π : Pol, ν.1 π * (J_N_cond_gen G eval (n + 1) (u π) ν - J_inf_gen G eval ν (u π))|
          ≤ ∑ π : Pol, |ν.1 π * (J_N_cond_gen G eval (n + 1) (u π) ν - J_inf_gen G eval ν (u π))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ π : Pol, ν.1 π * (C₀ G * (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun π _ => ?_
            rw [abs_mul, abs_of_nonneg (ν.nonneg π)]
            exact mul_le_mul_of_nonneg_left
              (theorem1_J_N_gen G eval (n + 1) (by omega) ν (u π)) (ν.nonneg π)
      _ = C₀ G * (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) := by
            rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]

/-!
Section 6: Integration over Borel `ρ`, Theorem 2, and Disproof of FE-257
-/

/-- Any continuous real-valued function on the compact simplex `Δ(Pol)` is integrable under any
    Borel probability measure `ρ`. -/
lemma integrable_of_continuous_simplex {f : Simplex Pol → ℝ} (hf : Continuous f)
    (ρ : Measure (Simplex Pol)) [IsProbabilityMeasure ρ] :
    Integrable f ρ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := C)
      (Filter.Eventually.of_forall fun ν => hC ν (Set.mem_univ ν))⟩

/-- Ex-ante mean-field obeying payoff under Borel device `ρ`. -/
noncomputable def V_inf_obey_gen (G : Game X A T) (eval : Pol → Fin T → X → A)
    (ρ : Measure (Simplex Pol)) : ℝ :=
  ∫ ν, V_inf_obey_cond_gen G eval ν ∂ρ

/-- Ex-ante mean-field deviating payoff under Borel device `ρ`. -/
noncomputable def V_inf_dev_gen (G : Game X A T) (eval : Pol → Fin T → X → A)
    (ρ : Measure (Simplex Pol)) (u : Pol → Pol) : ℝ :=
  ∫ ν, V_inf_dev_cond_gen G eval u ν ∂ρ

/-- Ex-ante mean-field deviation gain `Δ_∞(u)`. -/
noncomputable def Δ_inf_gen (G : Game X A T) (eval : Pol → Fin T → X → A)
    (ρ : Measure (Simplex Pol)) (u : Pol → Pol) : ℝ :=
  V_inf_dev_gen G eval ρ u - V_inf_obey_gen G eval ρ

/-- Ex-ante `N`-player obeying payoff under Borel device `ρ`. -/
noncomputable def V_N_obey_gen (G : Game X A T) (eval : Pol → Fin T → X → A)
    (ρ : Measure (Simplex Pol)) (N : ℕ) : ℝ :=
  ∫ ν, V_N_obey_cond_gen G eval N ν ∂ρ

/-- Ex-ante `N`-player deviating payoff under Borel device `ρ`. -/
noncomputable def V_N_dev_gen (G : Game X A T) (eval : Pol → Fin T → X → A)
    (ρ : Measure (Simplex Pol)) (N : ℕ) (u : Pol → Pol) : ℝ :=
  ∫ ν, V_N_dev_cond_gen G eval N u ν ∂ρ

/-- Ex-ante `N`-player deviation gain `Δ_N(u)`. -/
noncomputable def Δ_N_gen (G : Game X A T) (eval : Pol → Fin T → X → A)
    (ρ : Measure (Simplex Pol)) (N : ℕ) (u : Pol → Pol) : ℝ :=
  V_N_dev_gen G eval ρ N u - V_N_obey_gen G eval ρ N

/-- The two equilibrium deviation classes from `specs/257.md`. -/
inductive DevClass
  | CE   -- all maps u : Pol → Pol
  | CCE  -- constant maps u : Pol → Pol
  deriving DecidableEq

/-- Finite set of allowed deviation maps `u : Pol → Pol` for a deviation class. -/
def devSet (cls : DevClass) (Pol : Type*) [Fintype Pol] [DecidableEq Pol] : Finset (Pol → Pol) :=
  match cls with
  | .CE => Finset.univ
  | .CCE => Finset.univ.image (fun π₀ : Pol => Function.const Pol π₀)

lemma devSet_nonempty (cls : DevClass) (Pol : Type*) [Fintype Pol] [DecidableEq Pol] [Nonempty Pol] :
    (devSet cls Pol).Nonempty := by
  cases cls with
  | CE => exact ⟨id, Finset.mem_univ id⟩
  | CCE =>
    obtain ⟨π₀⟩ := ‹Nonempty Pol›
    exact ⟨Function.const Pol π₀, Finset.mem_image.mpr ⟨π₀, Finset.mem_univ π₀, rfl⟩⟩

/-- Maximum mean-field deviation gain `D_∞`. -/
noncomputable def D_inf_gen (cls : DevClass) (G : Game X A T) (eval : Pol → Fin T → X → A)
    (ρ : Measure (Simplex Pol)) : ℝ :=
  (devSet cls Pol).sup' (devSet_nonempty cls Pol) (fun u => Δ_inf_gen G eval ρ u)

/-- Maximum `N`-player deviation gain `D_N`. -/
noncomputable def D_N_gen (cls : DevClass) (G : Game X A T) (eval : Pol → Fin T → X → A)
    (ρ : Measure (Simplex Pol)) (N : ℕ) : ℝ :=
  (devSet cls Pol).sup' (devSet_nonempty cls Pol) (fun u => Δ_N_gen G eval ρ N u)

/-- Elementary `√(N + 1) / N ≤ √2 / √N` for `N ≥ 1`. -/
lemma sqrt_add_one_div_le (N : ℕ) (hN : 1 ≤ N) :
    Real.sqrt ((N : ℝ) + 1) / (N : ℝ) ≤ Real.sqrt 2 / Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hsq : Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  rw [div_le_div_iff₀ hNpos hsqrtN]
  calc
    Real.sqrt ((N : ℝ) + 1) * Real.sqrt (N : ℝ)
        ≤ (Real.sqrt 2 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_right hsq hsqrtN.le
    _ = Real.sqrt 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
    _ = Real.sqrt 2 * (N : ℝ) := by rw [Real.mul_self_sqrt hNpos.le]

/-- Theorem 2(1): Universal `O(N^{-1/2})` bound on `|Δ_N(u) - Δ_∞(u)|`. -/
theorem theorem2_Delta_gen (G : Game X A T) (eval : Pol → Fin T → X → A)
    (ρ : Measure (Simplex Pol)) [IsProbabilityMeasure ρ]
    (N : ℕ) (hN : 1 ≤ N) (u : Pol → Pol) :
    |Δ_N_gen G eval ρ N u - Δ_inf_gen G eval ρ u| ≤
      (1 + Real.sqrt 2) * C₀ G / Real.sqrt (N : ℝ) := by
  have hint_Ndev := integrable_of_continuous_simplex (continuous_V_N_dev_cond_gen G eval N u) ρ
  have hint_Nobey := integrable_of_continuous_simplex (continuous_V_N_obey_cond_gen G eval N) ρ
  have hint_idev := integrable_of_continuous_simplex (continuous_V_inf_dev_cond_gen G eval u) ρ
  have hint_iobey := integrable_of_continuous_simplex (continuous_V_inf_obey_cond_gen G eval) ρ
  let B : ℝ := C₀ G * (1 / Real.sqrt (N : ℝ) + Real.sqrt ((N : ℝ) + 1) / (N : ℝ))
  have hdev_diff : |V_N_dev_gen G eval ρ N u - V_inf_dev_gen G eval ρ u| ≤
      C₀ G * (Real.sqrt ((N : ℝ) + 1) / (N : ℝ)) := by
    unfold V_N_dev_gen V_inf_dev_gen
    rw [← integral_sub hint_Ndev hint_idev]
    calc
      |∫ ν, (V_N_dev_cond_gen G eval N u ν - V_inf_dev_cond_gen G eval u ν) ∂ρ|
          ≤ ∫ ν, |V_N_dev_cond_gen G eval N u ν - V_inf_dev_cond_gen G eval u ν| ∂ρ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _ν, (C₀ G * (Real.sqrt ((N : ℝ) + 1) / (N : ℝ))) ∂ρ :=
            integral_mono (hint_Ndev.sub hint_idev).abs (integrable_const _)
              (fun ν => theorem1_V_N_dev_gen G eval N hN u ν)
      _ = C₀ G * (Real.sqrt ((N : ℝ) + 1) / (N : ℝ)) := by
            simp [integral_const]
  have hobey_diff : |V_N_obey_gen G eval ρ N - V_inf_obey_gen G eval ρ| ≤
      C₀ G / Real.sqrt (N : ℝ) := by
    unfold V_N_obey_gen V_inf_obey_gen
    rw [← integral_sub hint_Nobey hint_iobey]
    calc
      |∫ ν, (V_N_obey_cond_gen G eval N ν - V_inf_obey_cond_gen G eval ν) ∂ρ|
          ≤ ∫ ν, |V_N_obey_cond_gen G eval N ν - V_inf_obey_cond_gen G eval ν| ∂ρ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _ν, (C₀ G / Real.sqrt (N : ℝ)) ∂ρ :=
            integral_mono (hint_Nobey.sub hint_iobey).abs (integrable_const _)
              (fun ν => theorem1_V_N_obey_gen G eval N hN ν)
      _ = C₀ G / Real.sqrt (N : ℝ) := by
            simp [integral_const]
  have htri : |Δ_N_gen G eval ρ N u - Δ_inf_gen G eval ρ u| ≤
      |V_N_dev_gen G eval ρ N u - V_inf_dev_gen G eval ρ u| +
        |V_N_obey_gen G eval ρ N - V_inf_obey_gen G eval ρ| := by
    unfold Δ_N_gen Δ_inf_gen
    have : (V_N_dev_gen G eval ρ N u - V_N_obey_gen G eval ρ N) -
        (V_inf_dev_gen G eval ρ u - V_inf_obey_gen G eval ρ) =
        (V_N_dev_gen G eval ρ N u - V_inf_dev_gen G eval ρ u) -
          (V_N_obey_gen G eval ρ N - V_inf_obey_gen G eval ρ) := by ring
    rw [this]
    exact abs_sub _ _
  have hB : C₀ G * (Real.sqrt ((N : ℝ) + 1) / (N : ℝ)) + C₀ G / Real.sqrt (N : ℝ) ≤
      (1 + Real.sqrt 2) * C₀ G / Real.sqrt (N : ℝ) := by
    have hsr := sqrt_add_one_div_le N hN
    have hC0 := C₀_nonneg G
    have hmul : C₀ G * (Real.sqrt ((N : ℝ) + 1) / (N : ℝ)) ≤
        C₀ G * (Real.sqrt 2 / Real.sqrt (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hsr hC0
    linarith [show C₀ G * (Real.sqrt 2 / Real.sqrt (N : ℝ)) + C₀ G / Real.sqrt (N : ℝ) =
      (1 + Real.sqrt 2) * C₀ G / Real.sqrt (N : ℝ) by ring]
  linarith

lemma abs_sup'_sub_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) (B : ℝ) (h : ∀ u ∈ s, |f u - g u| ≤ B) :
    |s.sup' hs f - s.sup' hs g| ≤ B := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : s.sup' hs f ≤ s.sup' hs g + B := by
      refine Finset.sup'_le hs _ fun u hu => ?_
      have hgu : g u ≤ s.sup' hs g := Finset.le_sup' g hu
      have hfu : f u - g u ≤ B := (abs_le.mp (h u hu)).2
      linarith
    linarith
  · have h2 : s.sup' hs g ≤ s.sup' hs f + B := by
      refine Finset.sup'_le hs _ fun u hu => ?_
      have hfu : f u ≤ s.sup' hs f := Finset.le_sup' f hu
      have hgu : g u - f u ≤ B := by linarith [(abs_le.mp (h u hu)).1]
      linarith
    linarith

lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max 0 a - max 0 b| ≤ |a - b| := by
  rcases max_cases (0 : ℝ) a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases max_cases (0 : ℝ) b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rw [ha, hb, abs_le] <;>
    constructor <;>
    linarith [neg_abs_le (a - b), le_abs_self (a - b)]

/-- Theorem 2(2): Universal `O(N^{-1/2})` bound on `|D_N - D_∞|` for both CE and CCE. -/
theorem theorem2_D_gen (cls : DevClass) (G : Game X A T) (eval : Pol → Fin T → X → A)
    (ρ : Measure (Simplex Pol)) [IsProbabilityMeasure ρ]
    (N : ℕ) (hN : 1 ≤ N) :
    |D_N_gen cls G eval ρ N - D_inf_gen cls G eval ρ| ≤
      (1 + Real.sqrt 2) * C₀ G / Real.sqrt (N : ℝ) :=
  abs_sup'_sub_sup'_le (devSet cls Pol) (devSet_nonempty cls Pol) _ _ _ fun u _ =>
    theorem2_Delta_gen G eval ρ N hN u

/-- Asymptotic contradiction: no `O(N^{-1/2})` sequence can exceed `c N^{-1/4}` infinitely often. -/
lemma not_infinitely_often_quarter_rate {f : ℕ → ℝ} {K c : ℝ}
    (hc : 0 < c)
    (hbound : ∀ N : ℕ, 1 ≤ N → f N ≤ K / Real.sqrt (N : ℝ)) :
    ¬ ∀ N₀ : ℕ, ∃ N ≥ N₀, f N ≥ c * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  intro hinf
  set N₀ : ℕ := Nat.ceil ((K / c) ^ 4) + 1
  obtain ⟨N, hNge, hbig⟩ := hinf N₀
  have hN1 : 1 ≤ N := le_trans (Nat.le_add_left 1 _) hNge
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNgt : (K / c) ^ 4 < (N : ℝ) := by
    have hceil : (K / c) ^ 4 ≤ (Nat.ceil ((K / c) ^ 4) : ℝ) := Nat.le_ceil _
    have hcast : ((Nat.ceil ((K / c) ^ 4) : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hNge
    linarith
  have hle : c * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ K / Real.sqrt (N : ℝ) :=
    le_trans hbig (hbound N hN1)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hmul : c * (N : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (N : ℝ) ≤ K :=
    (le_div_iff₀ hsqrt_pos).mp hle
  have hrpow : (N : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
    norm_num
  have h14 : c * (N : ℝ) ^ (1 / 4 : ℝ) ≤ K := by
    rwa [mul_assoc, hrpow] at hmul
  have hdiv : (N : ℝ) ^ (1 / 4 : ℝ) ≤ K / c := (le_div_iff₀' hc).mpr h14
  have hpow : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (K / c) ^ 4 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hdiv 4
  have hpow_eq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  rw [hpow_eq] at hpow
  linarith

end DynamicsAndCoupling

/-!
Headline Specialization to Deterministic Markov Policies `Policy X A T = Fin T → X → A`
-/

section MainTheorems

variable {X A : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}

/-- Mean-field expected gain `D_∞` for deterministic Markov policies `Pol = Fin T → X → A`. -/
noncomputable def D_inf (cls : DevClass) (G : Game X A T)
    (ρ : Measure (Simplex (Policy X A T))) : ℝ :=
  D_inf_gen cls G id ρ

/-- `N`-player expected gain `D_N` for deterministic Markov policies `Pol = Fin T → X → A`. -/
noncomputable def D_N (cls : DevClass) (G : Game X A T)
    (ρ : Measure (Simplex (Policy X A T))) (N : ℕ) : ℝ :=
  D_N_gen cls G id ρ N

/-- Nonnegative mean-field incentive tolerance `ε_∞ = max(0, D_∞)`. -/
noncomputable def eps_inf (cls : DevClass) (G : Game X A T)
    (ρ : Measure (Simplex (Policy X A T))) : ℝ :=
  max 0 (D_inf cls G ρ)

/-- Nonnegative `N`-player incentive tolerance `ε_N = max(0, D_N)`. -/
noncomputable def eps_N (cls : DevClass) (G : Game X A T)
    (ρ : Measure (Simplex (Policy X A T))) (N : ℕ) : ℝ :=
  max 0 (D_N cls G ρ N)

/-- Theorem 2: Universal `O(N^{-1/2})` error bound on `|D_N - D_∞|` and `|ε_N - ε_∞|`. -/
theorem theorem2_universal_bound (cls : DevClass) (G : Game X A T)
    (ρ : Measure (Simplex (Policy X A T))) [IsProbabilityMeasure ρ]
    (N : ℕ) (hN : 1 ≤ N) :
    |D_N cls G ρ N - D_inf cls G ρ| ≤ (1 + Real.sqrt 2) * C₀ G / Real.sqrt (N : ℝ) :=
  theorem2_D_gen cls G id ρ N hN

theorem theorem2_universal_bound_tol (cls : DevClass) (G : Game X A T)
    (ρ : Measure (Simplex (Policy X A T))) [IsProbabilityMeasure ρ]
    (N : ℕ) (hN : 1 ≤ N) :
    |eps_N cls G ρ N - eps_inf cls G ρ| ≤ (1 + Real.sqrt 2) * C₀ G / Real.sqrt (N : ℝ) :=
  (abs_max_zero_sub_max_zero_le _ _).trans (theorem2_universal_bound cls G ρ N hN)

/-- Headline Disproof of FE-257:
    No deviation class (CE or CCE), fixed finite-horizon Lipschitz mean-field game,
    Borel probability device `ρ` on `Δ(Pol)`, and constant `c > 0` can satisfy
    `D_N - D_∞ ≥ c N^{-1/4}` for infinitely many `N`. -/
theorem fe257_disproof :
    ¬ ∃ (cls : DevClass) (G : Game X A T)
      (ρ : Measure (Simplex (Policy X A T))) (_ : IsProbabilityMeasure ρ)
      (c : ℝ), 0 < c ∧
        ∀ N₀ : ℕ, ∃ N ≥ N₀,
          D_N cls G ρ N - D_inf cls G ρ ≥ c * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rintro ⟨cls, G, ρ, hρ, c, hc, hinf⟩
  exact not_infinitely_often_quarter_rate hc
    (fun N hN => (le_abs_self _).trans (theorem2_universal_bound cls G ρ N hN)) hinf

/-- Equivalent disproof for nonnegative incentive tolerances `ε_N = max(0, D_N)`,
    `ε_∞ = max(0, D_∞)`. -/
theorem fe257_disproof_tol :
    ¬ ∃ (cls : DevClass) (G : Game X A T)
      (ρ : Measure (Simplex (Policy X A T))) (_ : IsProbabilityMeasure ρ)
      (c : ℝ), 0 < c ∧
        ∀ N₀ : ℕ, ∃ N ≥ N₀,
          eps_N cls G ρ N - eps_inf cls G ρ ≥ c * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rintro ⟨cls, G, ρ, hρ, c, hc, hinf⟩
  exact not_infinitely_often_quarter_rate hc
    (fun N hN => (le_abs_self _).trans (theorem2_universal_bound_tol cls G ρ N hN)) hinf

/-- Stationary-policy variant (when time is encoded in `X` and `Pol = X → A`). -/
theorem fe257_disproof_stationary :
    ¬ ∃ (cls : DevClass) (G : Game X A T)
      (ρ : Measure (Simplex (X → A))) (_ : IsProbabilityMeasure ρ)
      (c : ℝ), 0 < c ∧
        ∀ N₀ : ℕ, ∃ N ≥ N₀,
          D_N_gen cls G (fun π _ x => π x) ρ N - D_inf_gen cls G (fun π _ x => π x) ρ ≥
            c * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rintro ⟨cls, G, ρ, hρ, c, hc, hinf⟩
  exact not_infinitely_often_quarter_rate hc
    (fun N hN => (le_abs_self _).trans (theorem2_D_gen cls G (fun π _ x => π x) ρ N hN)) hinf

end MainTheorems

end FE257

#print axioms FE257.fe257_disproof
