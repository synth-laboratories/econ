import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
FE-241: Optimal truthful unit-interval covering for four agents

Exact formalization of the optimal approximation ratio `5 / 4` over all universally
strategyproof (USP) randomized mechanisms for four-agent unit-interval covering on `ℝ`,
without anonymity, onto-reports, rank-based selection, continuity, or Moulin assumptions.

Main results in namespace `FE241`:
* `FE241.upper_bound`: `f2` and `f3` are deterministic strategyproof, and the uniform
  two-rule lottery `muStar` attains `expectedSC muStar s ≤ (5 / 4) * OPT s` on every profile.
* `FE241.lower_bound`: every USP randomized rule achieving approximation ratio `C` on all
  profiles satisfies `(5 / 4 : ℝ) ≤ C`.
* `FE241.fe241_infimum`: the exact infimum over all USP randomized rules is `5 / 4`.
* `FE241.lower_bound_pos_opt` & `FE241.fe241_infimum_pos_opt`: the infimum remains `5 / 4`
  even when the ratio bound is required only on positive-optimum profiles.
* `FE241.det_upper_bound`, `FE241.det_lower_bound`, `FE241.det_infimum`: deterministic
  corollary giving exact deterministic infimum `3 / 2`.
-/

open scoped BigOperators
open MeasureTheory

namespace FE241

/-! ## Section 1: Model Definitions -/

/-- A 4-agent profile of unit-interval starting points on `ℝ`. -/
abbrev Profile := Fin 4 → ℝ

/-- Capped distance cost `min 1 |x - y|` for an agent at `x` when the public start is `y`. -/
def cost (y x : ℝ) : ℝ := min 1 |x - y|

/-- Social cost `SC(y, s) = ∑ i, min 1 |s i - y|`. -/
def SC (y : ℝ) (s : Profile) : ℝ := ∑ i : Fin 4, cost y (s i)

/-- Optimal social cost `OPT(s) = inf_{y ∈ ℝ} SC(y, s)`. -/
noncomputable def OPT (s : Profile) : ℝ := sInf (Set.range fun y : ℝ => SC y s)

/-- Deterministic strategyproofness: no agent can reduce their true cost by misreporting. -/
def Strategyproof (f : Profile → ℝ) : Prop :=
  ∀ (s : Profile) (i : Fin 4) (x' : ℝ),
    cost (f s) (s i) ≤ cost (f (Function.update s i x')) (s i)

/-- A universally strategyproof (USP) randomized rule: a report-independent probability
measure over deterministic strategyproof rules whose induced social cost at every fixed
profile is measurable. No anonymity, onto-reports, rank-based, continuity, or Moulin
structure is assumed. -/
structure USPRule (Ω : Type u) [MeasurableSpace Ω] where
  μ : Measure Ω
  isProb : IsProbabilityMeasure μ
  rule : Ω → Profile → ℝ
  sp : ∀ ω, Strategyproof (rule ω)
  meas : ∀ s, Measurable (fun ω => SC (rule ω s) s)

attribute [instance] USPRule.isProb

/-- Expected social cost of a USP rule `M` on profile `s`. -/
noncomputable def expectedSC {Ω : Type u} [MeasurableSpace Ω]
    (M : USPRule Ω) (s : Profile) : ℝ :=
  ∫ ω, SC (M.rule ω s) s ∂M.μ

/-- Approximation ratio `C` on all profiles `s ∈ ℝ^4`, including zero-optimum profiles. -/
def AchievesRatio {Ω : Type u} [MeasurableSpace Ω] (M : USPRule Ω) (C : ℝ) : Prop :=
  ∀ s : Profile, expectedSC M s ≤ C * OPT s

/-- Approximation ratio `C` restricted to positive-optimum profiles (`OPT s > 0`). -/
def AchievesRatioPos {Ω : Type u} [MeasurableSpace Ω] (M : USPRule Ω) (C : ℝ) : Prop :=
  ∀ s : Profile, 0 < OPT s → expectedSC M s ≤ C * OPT s

/-- Deterministic strategyproof rule achieving approximation ratio `C` on all profiles. -/
def DetAchievesRatio (f : Profile → ℝ) (C : ℝ) : Prop :=
  Strategyproof f ∧ ∀ s : Profile, SC (f s) s ≤ C * OPT s

/-! ## Section 2: Basic Cost & Profile Helpers -/

@[simp] lemma vec4_0 (a b c d : ℝ) : (![a, b, c, d] : Profile) 0 = a := rfl
@[simp] lemma vec4_1 (a b c d : ℝ) : (![a, b, c, d] : Profile) 1 = b := rfl
@[simp] lemma vec4_2 (a b c d : ℝ) : (![a, b, c, d] : Profile) 2 = c := rfl
@[simp] lemma vec4_3 (a b c d : ℝ) : (![a, b, c, d] : Profile) 3 = d := rfl

lemma cost_nonneg (y x : ℝ) : 0 ≤ cost y x :=
  le_min zero_le_one (abs_nonneg _)

lemma cost_le_one (y x : ℝ) : cost y x ≤ 1 :=
  min_le_left _ _

lemma cost_self (x : ℝ) : cost x x = 0 := by
  simp [cost]

lemma cost_eq_zero_iff (y x : ℝ) : cost y x = 0 ↔ y = x := by
  constructor
  · intro h
    have habs : |x - y| = 0 := by
      unfold cost at h
      rcases le_total 1 |x - y| with hle | hle
      · rw [min_eq_left hle] at h; linarith
      · rw [min_eq_right hle] at h; exact h
    have hsub : x - y = 0 := abs_eq_zero.mp habs
    linarith
  · rintro rfl
    exact cost_self y

lemma cost_neg_neg (y x : ℝ) : cost (-y) (-x) = cost y x := by
  unfold cost
  have h : |-x - -y| = |x - y| := by
    rw [show -x - -y = -(x - y) by ring, abs_neg]
  rw [h]

lemma cost_mono_abs {y₁ y₂ x : ℝ} (h : |x - y₁| ≤ |x - y₂|) :
    cost y₁ x ≤ cost y₂ x :=
  min_le_min_left 1 h

lemma sc_nonneg (y : ℝ) (s : Profile) : 0 ≤ SC y s :=
  Finset.sum_nonneg fun i _ => cost_nonneg y (s i)

lemma sc_le_four (y : ℝ) (s : Profile) : SC y s ≤ 4 := by
  have h : SC y s ≤ ∑ _i : Fin 4, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => cost_le_one y (s i)
  simpa using h

lemma sc_comp_perm (y : ℝ) (s : Profile) (σ : Equiv.Perm (Fin 4)) :
    SC y (s ∘ σ) = SC y s :=
  Equiv.sum_comp σ (fun i => cost y (s i))

lemma sc_const (y q : ℝ) : SC y (fun _ : Fin 4 => q) = 4 * cost y q := by
  simp [SC]

lemma sc_const_self (q : ℝ) : SC q (fun _ : Fin 4 => q) = 0 := by
  rw [sc_const, cost_self, mul_zero]

lemma sc_const_eq_zero_iff (y q : ℝ) : SC y (fun _ : Fin 4 => q) = 0 ↔ y = q := by
  rw [sc_const, mul_eq_zero]
  simp [cost_eq_zero_iff]

lemma sc_bddBelow (s : Profile) : BddBelow (Set.range fun y : ℝ => SC y s) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact sc_nonneg y s⟩

lemma opt_le_sc (y : ℝ) (s : Profile) : OPT s ≤ SC y s :=
  csInf_le (sc_bddBelow s) ⟨y, rfl⟩

lemma opt_nonneg (s : Profile) : 0 ≤ OPT s :=
  le_csInf ⟨SC 0 s, 0, rfl⟩ (by rintro _ ⟨y, rfl⟩; exact sc_nonneg y s)

lemma opt_const (q : ℝ) : OPT (fun _ : Fin 4 => q) = 0 :=
  le_antisymm ((opt_le_sc q _).trans_eq (sc_const_self q)) (opt_nonneg _)

lemma opt_comp_perm (s : Profile) (σ : Equiv.Perm (Fin 4)) : OPT (s ∘ σ) = OPT s := by
  unfold OPT
  have hr : (Set.range fun y : ℝ => SC y (s ∘ σ)) = Set.range fun y : ℝ => SC y s := by
    ext z; simp [sc_comp_perm]
  rw [hr]

lemma min_one_subadditive {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min (1 : ℝ) (u + v) ≤ min 1 u + min 1 v := by
  rcases le_total 1 u with hu1 | hu1 <;> rcases le_total 1 v with hv1 | hv1
  · rw [min_eq_left hu1, min_eq_left hv1]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left hu1, min_eq_right hv1]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right hu1, min_eq_left hv1]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right hu1, min_eq_right hv1]
    exact min_le_right _ _

lemma min_one_concave {t u v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * min (1 : ℝ) u + t * min 1 v ≤ min 1 ((1 - t) * u + t * v) := by
  apply le_min
  · have h1 : min (1 : ℝ) u ≤ 1 := min_le_left _ _
    have h2 : min (1 : ℝ) v ≤ 1 := min_le_left _ _
    nlinarith
  · have h1 : min (1 : ℝ) u ≤ u := min_le_right _ _
    have h2 : min (1 : ℝ) v ≤ v := min_le_right _ _
    nlinarith

lemma cost_concave_outside {a b y x : ℝ} (hab : a ≤ b) (hy1 : a ≤ y) (hy2 : y ≤ b)
    (hx : x ≤ a ∨ b ≤ x) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hyt : y = (1 - t) * a + t * b) :
    (1 - t) * cost a x + t * cost b x ≤ cost y x := by
  unfold cost
  have habs : |x - y| = (1 - t) * |x - a| + t * |x - b| := by
    rcases hx with hxa | hbx
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
      rw [hyt]; ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
      rw [hyt]; ring
  rw [habs]
  exact min_one_concave ht0 ht1

lemma sc_update_0 (x0 x1 x2 x3 y : ℝ) :
    Function.update ![x0, x1, x2, x3] 0 y = ![y, x1, x2, x3] := by
  ext i; fin_cases i <;> rfl

lemma sc_update_1 (x0 x1 x2 x3 y : ℝ) :
    Function.update ![x0, x1, x2, x3] 1 y = ![x0, y, x2, x3] := by
  ext i; fin_cases i <;> rfl

lemma sc_update_2 (x0 x1 x2 x3 y : ℝ) :
    Function.update ![x0, x1, x2, x3] 2 y = ![x0, x1, y, x3] := by
  ext i; fin_cases i <;> rfl

lemma sc_update_3 (x0 x1 x2 x3 y : ℝ) :
    Function.update ![x0, x1, x2, x3] 3 y = ![x0, x1, x2, y] := by
  ext i; fin_cases i <;> rfl

lemma vec4_const (q : ℝ) : ![q, q, q, q] = fun _ : Fin 4 => q := by
  ext i; fin_cases i <;> rfl

lemma sp_neg {f : Profile → ℝ} (hf : Strategyproof f) :
    Strategyproof (fun s => -f (fun j => -s j)) := by
  intro s i x'
  dsimp only
  have hupd : (fun j => -(Function.update s i x' j)) = Function.update (fun j => -s j) i (-x') := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hupd, ← cost_neg_neg (-f (fun j => -s j)) (s i),
      ← cost_neg_neg (-f (Function.update (fun j => -s j) i (-x'))) (s i),
      neg_neg, neg_neg]
  exact hf (fun j => -s j) i (-x')

lemma sp_comp_perm {f : Profile → ℝ} (hf : Strategyproof f) (σ : Equiv.Perm (Fin 4)) :
    Strategyproof (fun s => f (s ∘ σ)) := by
  intro s i x'
  dsimp only
  have hupd : (Function.update s i x') ∘ σ = Function.update (s ∘ σ) (σ.symm i) x' := by
    ext j
    by_cases hj : j = σ.symm i
    · subst hj; simp
    · have hne : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
      simp [Function.comp, hne, hj]
  rw [hupd]
  simpa using hf (s ∘ σ) (σ.symm i) x'

/-! ## Section 3: Order Statistics, Lemma 1, Lemma 2, and Upper Bound (5/4 & 3/2) -/

/-- Nondecreasing sorted rearrangement of a 4-agent profile. -/
noncomputable def sorted (s : Profile) : Profile := s ∘ Tuple.sort s

/-- Second order statistic `f2(s) = s_(2)` (0-indexed position `1`). -/
noncomputable def f2 (s : Profile) : ℝ := sorted s 1

/-- Third order statistic `f3(s) = s_(3)` (0-indexed position `2`). -/
noncomputable def f3 (s : Profile) : ℝ := sorted s 2

lemma sorted_monotone (s : Profile) : Monotone (sorted s) :=
  Tuple.monotone_sort s

lemma sorted_eq_of_monotone_perm {s : Profile} {σ : Equiv.Perm (Fin 4)}
    (hmono : Monotone (s ∘ σ)) : sorted s = s ∘ σ :=
  ((Tuple.comp_sort_eq_comp_iff_monotone).mpr hmono).symm

lemma sorted_eq_self_of_monotone {s : Profile} (hmono : Monotone s) : sorted s = s :=
  sorted_eq_of_monotone_perm (σ := Equiv.refl _) hmono

lemma sc_sorted_eq (y : ℝ) (s : Profile) : SC y (sorted s) = SC y s :=
  sc_comp_perm y s (Tuple.sort s)

/-- Concavity on an adjacent sorted interval `[a, b]` containing no coordinates in `(a, b)`. -/
lemma sc_ge_min_on_interval {u : Profile}
    {a b y : ℝ} (hab : a ≤ b) (hy1 : a ≤ y) (hy2 : y ≤ b)
    (hout : ∀ i : Fin 4, u i ≤ a ∨ b ≤ u i) :
    min (SC a u) (SC b u) ≤ SC y u := by
  by_cases heq : a = b
  · have hy : y = a := le_antisymm (heq ▸ hy2) hy1
    subst hy; exact min_le_left _ _
  · have hlt : a < b := lt_of_le_of_ne hab heq
    set t : ℝ := (y - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hab)
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hy2 a)
    have hyt : y = (1 - t) * a + t * b := by
      dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
    have hsum : (1 - t) * SC a u + t * SC b u ≤ SC y u := by
      simp only [SC, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ =>
        cost_concave_outside hab hy1 hy2 (hout i) ht0 ht1 hyt
    have hmin : min (SC a u) (SC b u) ≤ (1 - t) * SC a u + t * SC b u := by
      have hm1 : min (SC a u) (SC b u) ≤ SC a u := min_le_left _ _
      have hm2 : min (SC a u) (SC b u) ≤ SC b u := min_le_right _ _
      nlinarith
    exact hmin.trans hsum

/-- Helper inequalities for a monotone profile: `SC(u 1, u) ≤ SC(u 0, u)` and
`SC(u 2, u) ≤ SC(u 3, u)`. -/
lemma sc_u1_le_u0 {u : Profile} (hmono : Monotone u) : SC (u 1) u ≤ SC (u 0) u := by
  have h01 : u 0 ≤ u 1 := hmono (by decide : (0 : Fin 4) ≤ 1)
  have h12 : u 1 ≤ u 2 := hmono (by decide : (1 : Fin 4) ≤ 2)
  have h23 : u 2 ≤ u 3 := hmono (by decide : (2 : Fin 4) ≤ 3)
  simp only [SC, Fin.sum_univ_four, cost]
  rw [show |u 0 - u 0| = 0 by simp, show |u 1 - u 1| = 0 by simp,
      show |u 0 - u 1| = u 1 - u 0 by rw [abs_of_nonpos (by linarith)]; ring,
      show |u 1 - u 0| = u 1 - u 0 by rw [abs_of_nonneg (by linarith)],
      show |u 2 - u 1| = u 2 - u 1 by rw [abs_of_nonneg (by linarith)],
      show |u 2 - u 0| = u 2 - u 0 by rw [abs_of_nonneg (by linarith)],
      show |u 3 - u 1| = u 3 - u 1 by rw [abs_of_nonneg (by linarith)],
      show |u 3 - u 0| = u 3 - u 0 by rw [abs_of_nonneg (by linarith)]]
  have hm2 : min (1 : ℝ) (u 2 - u 1) ≤ min 1 (u 2 - u 0) :=
    min_le_min_left 1 (by linarith)
  have hm3 : min (1 : ℝ) (u 3 - u 1) ≤ min 1 (u 3 - u 0) :=
    min_le_min_left 1 (by linarith)
  have hm0 : min (1 : ℝ) 0 = 0 := by norm_num
  linarith

lemma sc_u2_le_u3 {u : Profile} (hmono : Monotone u) : SC (u 2) u ≤ SC (u 3) u := by
  have h01 : u 0 ≤ u 1 := hmono (by decide : (0 : Fin 4) ≤ 1)
  have h12 : u 1 ≤ u 2 := hmono (by decide : (1 : Fin 4) ≤ 2)
  have h23 : u 2 ≤ u 3 := hmono (by decide : (2 : Fin 4) ≤ 3)
  simp only [SC, Fin.sum_univ_four, cost]
  rw [show |u 2 - u 2| = 0 by simp, show |u 3 - u 3| = 0 by simp,
      show |u 3 - u 2| = u 3 - u 2 by rw [abs_of_nonneg (by linarith)],
      show |u 2 - u 3| = u 3 - u 2 by rw [abs_of_nonpos (by linarith)]; ring,
      show |u 1 - u 2| = u 2 - u 1 by rw [abs_of_nonpos (by linarith)]; ring,
      show |u 1 - u 3| = u 3 - u 1 by rw [abs_of_nonpos (by linarith)]; ring,
      show |u 0 - u 2| = u 2 - u 0 by rw [abs_of_nonpos (by linarith)]; ring,
      show |u 0 - u 3| = u 3 - u 0 by rw [abs_of_nonpos (by linarith)]; ring]
  have hm0 : min (1 : ℝ) (u 2 - u 0) ≤ min 1 (u 3 - u 0) :=
    min_le_min_left 1 (by linarith)
  have hm1 : min (1 : ℝ) (u 2 - u 1) ≤ min 1 (u 3 - u 1) :=
    min_le_min_left 1 (by linarith)
  have hzero : min (1 : ℝ) 0 = 0 := by norm_num
  linarith

/-- Lemma 1 (Optimal location characterization): `OPT s = min (SC (f2 s) s) (SC (f3 s) s)`. -/
theorem opt_eq_min_f2_f3 (s : Profile) :
    OPT s = min (SC (f2 s) s) (SC (f3 s) s) := by
  set u := sorted s
  have hmono : Monotone u := sorted_monotone s
  have h01 : u 0 ≤ u 1 := hmono (by decide : (0 : Fin 4) ≤ 1)
  have h12 : u 1 ≤ u 2 := hmono (by decide : (1 : Fin 4) ≤ 2)
  have h23 : u 2 ≤ u 3 := hmono (by decide : (2 : Fin 4) ≤ 3)
  have h10 : SC (u 1) u ≤ SC (u 0) u := sc_u1_le_u0 hmono
  have h23_sc : SC (u 2) u ≤ SC (u 3) u := sc_u2_le_u3 hmono
  have h_le_all : ∀ y : ℝ, min (SC (u 1) u) (SC (u 2) u) ≤ SC y u := by
    intro y
    rcases le_total y (u 0) with hy0 | hy0
    · have hle : SC (u 0) u ≤ SC y u := by
        apply Finset.sum_le_sum
        intro i _
        have hui : u 0 ≤ u i := hmono (Fin.zero_le i)
        apply cost_mono_abs
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      exact (min_le_left _ _).trans (h10.trans hle)
    · rcases le_total y (u 1) with hy1 | hy1
      · have hint := sc_ge_min_on_interval h01 hy0 hy1 (fun i => by
          fin_cases i
          · left; exact le_rfl
          · right; exact le_rfl
          · right; exact h12
          · right; exact h12.trans h23)
        exact (le_min (min_le_left _ _ |>.trans h10) (min_le_left _ _)).trans hint
      · rcases le_total y (u 2) with hy2 | hy2
        · exact sc_ge_min_on_interval h12 hy1 hy2 (fun i => by
            fin_cases i
            · left; exact h01
            · left; exact le_rfl
            · right; exact le_rfl
            · right; exact h23)
        · rcases le_total y (u 3) with hy3 | hy3
          · have hint := sc_ge_min_on_interval h23 hy2 hy3 (fun i => by
              fin_cases i
              · left; exact h01.trans h12
              · left; exact h12
              · left; exact le_rfl
              · right; exact le_rfl)
            exact (le_min (min_le_right _ _) (min_le_right _ _ |>.trans h23_sc)).trans hint
          · have hle : SC (u 3) u ≤ SC y u := by
              apply Finset.sum_le_sum
              intro i _
              have hui : u i ≤ u 3 := hmono (Fin.le_last i)
              apply cost_mono_abs
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
              linarith
            exact (min_le_right _ _).trans (h23_sc.trans hle)
  have hopt_u : OPT u = min (SC (u 1) u) (SC (u 2) u) := by
    apply le_antisymm
    · exact le_min (opt_le_sc (u 1) u) (opt_le_sc (u 2) u)
    · exact le_csInf ⟨SC (u 1) u, u 1, rfl⟩ (by rintro _ ⟨y, rfl⟩; exact h_le_all y)
  have hopt_eq : OPT u = OPT s := opt_comp_perm s (Tuple.sort s)
  rw [← hopt_eq, hopt_u]
  simp only [f2, f3, u, sc_sorted_eq]

/-- Helper permutations on `Fin 4` to insert element `0` into sorted positions `1, 2, 3`. -/
private def permInsert1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1

private def permInsert2 : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 0, 3]
  invFun := ![2, 0, 1, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def permInsert3 : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Extend a permutation on `Fin 3` to a permutation on `Fin 4` fixing `0`. -/
private def liftPerm3 (ρ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun := Fin.cases 0 (fun j => (ρ j).succ)
  invFun := Fin.cases 0 (fun j => (ρ.symm j).succ)
  left_inv i := by
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; simp
  right_inv i := by
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; simp

/-- Characterization of `f2` and `f3` under a single-agent report change. -/
lemma f2_f3_update_clamp (s : Profile) (i : Fin 4) :
    ∃ z1 z2 z3 : ℝ, z1 ≤ z2 ∧ z2 ≤ z3 ∧
      (∀ x : ℝ, f2 (Function.update s i x) = max z1 (min z2 x)) ∧
      (∀ x : ℝ, f3 (Function.update s i x) = max z2 (min z3 x)) := by
  let sw : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  let t : Profile := s ∘ sw
  let u3 : Fin 3 → ℝ := fun j => t j.succ
  let ρ : Equiv.Perm (Fin 3) := Tuple.sort u3
  let z : Fin 3 → ℝ := u3 ∘ ρ
  have hz_mono : Monotone z := Tuple.monotone_sort u3
  have hz01 : z 0 ≤ z 1 := hz_mono (by decide : (0 : Fin 3) ≤ 1)
  have hz12 : z 1 ≤ z 2 := hz_mono (by decide : (1 : Fin 3) ≤ 2)
  have hboth : ∀ x : ℝ,
      f2 (Function.update s i x) = max (z 0) (min (z 1) x) ∧
      f3 (Function.update s i x) = max (z 1) (min (z 2) x) := by
    intro x
    let s' := Function.update s i x
    let τ0 : Equiv.Perm (Fin 4) := (liftPerm3 ρ).trans sw
    have h0 : (s' ∘ τ0) 0 = x := by
      change s' (sw 0) = x
      simp [s', sw]
    have hsucc : ∀ j : Fin 3, (s' ∘ τ0) j.succ = z j := by
      intro j
      have hne : sw (ρ j).succ ≠ i := fun h =>
        Fin.succ_ne_zero _ (sw.injective (by simpa [sw] using h))
      change s' (sw (ρ j).succ) = s (sw (ρ j).succ)
      simp [s', hne]
    have hvec : s' ∘ τ0 = ![x, z 0, z 1, z 2] := by
      ext k; fin_cases k
      · exact h0
      · exact hsucc 0
      · exact hsucc 1
      · exact hsucc 2
    rcases le_total x (z 0) with hx0 | hx0
    · have hmono : Monotone (s' ∘ τ0) := by
        rw [hvec]; intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all <;> linarith
      have hs := sorted_eq_of_monotone_perm hmono
      have hf2 : f2 s' = z 0 := by rw [f2, hs, hvec]; rfl
      have hf3 : f3 s' = z 1 := by rw [f3, hs, hvec]; rfl
      rw [hf2, hf3, min_eq_right (hx0.trans hz01), max_eq_left hx0,
          min_eq_right (hx0.trans (hz01.trans hz12)), max_eq_left (hx0.trans hz01)]
      exact ⟨rfl, rfl⟩
    · rcases le_total x (z 1) with hx1 | hx1
      · have hvec1 : s' ∘ (permInsert1.trans τ0) = ![z 0, x, z 1, z 2] := by
          ext k; change (s' ∘ τ0) (permInsert1 k) = _; rw [hvec]
          fin_cases k <;> rfl
        have hmono : Monotone (s' ∘ (permInsert1.trans τ0)) := by
          rw [hvec1]; intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all <;> linarith
        have hs := sorted_eq_of_monotone_perm hmono
        have hf2 : f2 s' = x := by rw [f2, hs, hvec1]; rfl
        have hf3 : f3 s' = z 1 := by rw [f3, hs, hvec1]; rfl
        rw [hf2, hf3, min_eq_right hx1, max_eq_right hx0,
            min_eq_right (hx1.trans hz12), max_eq_left hx1]
        exact ⟨rfl, rfl⟩
      · rcases le_total x (z 2) with hx2 | hx2
        · have hvec2 : s' ∘ (permInsert2.trans τ0) = ![z 0, z 1, x, z 2] := by
            ext k; change (s' ∘ τ0) (permInsert2 k) = _; rw [hvec]
            fin_cases k <;> rfl
          have hmono : Monotone (s' ∘ (permInsert2.trans τ0)) := by
            rw [hvec2]; intro a b hab
            fin_cases a <;> fin_cases b <;> simp_all; linarith
          have hs := sorted_eq_of_monotone_perm hmono
          have hf2 : f2 s' = z 1 := by rw [f2, hs, hvec2]; rfl
          have hf3 : f3 s' = x := by rw [f3, hs, hvec2]; rfl
          rw [hf2, hf3, min_eq_left hx1, max_eq_right hz01,
              min_eq_right hx2, max_eq_right hx1]
          exact ⟨rfl, rfl⟩
        · have hvec3 : s' ∘ (permInsert3.trans τ0) = ![z 0, z 1, z 2, x] := by
            ext k; change (s' ∘ τ0) (permInsert3 k) = _; rw [hvec]
            fin_cases k <;> rfl
          have hmono : Monotone (s' ∘ (permInsert3.trans τ0)) := by
            rw [hvec3]; intro a b hab
            fin_cases a <;> fin_cases b <;> simp_all; linarith
          have hs := sorted_eq_of_monotone_perm hmono
          have hf2 : f2 s' = z 1 := by rw [f2, hs, hvec3]; rfl
          have hf3 : f3 s' = z 2 := by rw [f3, hs, hvec3]; rfl
          rw [hf2, hf3, min_eq_left (hz12.trans hx2), max_eq_right hz01,
              min_eq_left hx2, max_eq_right hz12]
          exact ⟨rfl, rfl⟩
  exact ⟨z 0, z 1, z 2, hz01, hz12, fun x => (hboth x).1, fun x => (hboth x).2⟩

/-- Projection onto a closed interval `[a, b]` minimizes capped distance `cost`. -/
lemma cost_clamp_le {a b x x' : ℝ} (hab : a ≤ b) :
    cost (max a (min b x)) x ≤ cost (max a (min b x')) x := by
  apply cost_mono_abs
  set r := max a (min b x')
  have hra : a ≤ r := le_max_left _ _
  have hrb : r ≤ b := max_le hab (min_le_left _ _)
  rcases le_total x a with hxa | hxa
  · rw [min_eq_right (hxa.trans hab), max_eq_left hxa]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total x b with hxb | hxb
    · rw [min_eq_right hxb, max_eq_right hxa, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left hxb, max_eq_right hab]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- Lemma 2: `f2` is deterministic strategyproof. -/
theorem f2_strategyproof : Strategyproof f2 := by
  intro s i x'
  obtain ⟨z1, z2, _z3, hz12, _hz23, hf2, _hf3⟩ := f2_f3_update_clamp s i
  have hself : Function.update s i (s i) = s := Function.update_eq_self i s
  have h1 : f2 s = max z1 (min z2 (s i)) := by simpa [hself] using hf2 (s i)
  rw [h1, hf2 x']
  exact cost_clamp_le hz12

/-- Lemma 2: `f3` is deterministic strategyproof. -/
theorem f3_strategyproof : Strategyproof f3 := by
  intro s i x'
  obtain ⟨_z1, z2, z3, _hz12, hz23, _hf2, hf3⟩ := f2_f3_update_clamp s i
  have hself : Function.update s i (s i) = s := Function.update_eq_self i s
  have h1 : f3 s = max z2 (min z3 (s i)) := by simpa [hself] using hf3 (s i)
  rw [h1, hf3 x']
  exact cost_clamp_le hz23

/-- Core gap inequality: `2 * SC (f3 s) s ≤ 3 * SC (f2 s) s` and symmetrically
`2 * SC (f2 s) s ≤ 3 * SC (f3 s) s`. -/
lemma three_C2_ge_two_C3 (s : Profile) :
    2 * SC (f3 s) s ≤ 3 * SC (f2 s) s ∧ 2 * SC (f2 s) s ≤ 3 * SC (f3 s) s := by
  set u := sorted s
  have hmono : Monotone u := sorted_monotone s
  have h01 : u 0 ≤ u 1 := hmono (by decide : (0 : Fin 4) ≤ 1)
  have h12 : u 1 ≤ u 2 := hmono (by decide : (1 : Fin 4) ≤ 2)
  have h23 : u 2 ≤ u 3 := hmono (by decide : (2 : Fin 4) ≤ 3)
  set a := u 1 - u 0
  set b := u 2 - u 1
  set c := u 3 - u 2
  have ha : 0 ≤ a := sub_nonneg.mpr h01
  have hb : 0 ≤ b := sub_nonneg.mpr h12
  have hc : 0 ≤ c := sub_nonneg.mpr h23
  have hC2 : SC (f2 s) s = min 1 a + min 1 b + min 1 (b + c) := by
    rw [← sc_sorted_eq (f2 s) s]
    change SC (u 1) u = _
    simp only [SC, Fin.sum_univ_four, cost]
    rw [show |u 0 - u 1| = a by rw [abs_of_nonpos (by linarith)]; dsimp [a]; ring,
        show |u 1 - u 1| = 0 by simp,
        show |u 2 - u 1| = b by rw [abs_of_nonneg (by linarith)],
        show |u 3 - u 1| = b + c by rw [abs_of_nonneg (by linarith)]; dsimp [b, c]; ring]
    have h0 : min (1 : ℝ) 0 = 0 := by norm_num
    linarith
  have hC3 : SC (f3 s) s = min 1 (a + b) + min 1 b + min 1 c := by
    rw [← sc_sorted_eq (f3 s) s]
    change SC (u 2) u = _
    simp only [SC, Fin.sum_univ_four, cost]
    rw [show |u 0 - u 2| = a + b by rw [abs_of_nonpos (by linarith)]; dsimp [a, b]; ring,
        show |u 1 - u 2| = b by rw [abs_of_nonpos (by linarith)]; dsimp [b]; ring,
        show |u 2 - u 2| = 0 by simp,
        show |u 3 - u 2| = c by rw [abs_of_nonneg (by linarith)]]
    have h0 : min (1 : ℝ) 0 = 0 := by norm_num
    linarith
  rw [hC2, hC3]
  have hsub_ab : min (1 : ℝ) (a + b) ≤ min 1 a + min 1 b := min_one_subadditive ha hb
  have hsub_bc : min (1 : ℝ) (b + c) ≤ min 1 b + min 1 c := min_one_subadditive hb hc
  have hma : 0 ≤ min (1 : ℝ) a := le_min zero_le_one ha
  have hmc : 0 ≤ min (1 : ℝ) c := le_min zero_le_one hc
  have hmbc_c : min (1 : ℝ) c ≤ min 1 (b + c) := min_le_min_left 1 (by linarith)
  have hmbc_b : min (1 : ℝ) b ≤ min 1 (b + c) := min_le_min_left 1 (by linarith)
  have hmab_a : min (1 : ℝ) a ≤ min 1 (a + b) := min_le_min_left 1 (by linarith)
  have hmab_b : min (1 : ℝ) b ≤ min 1 (a + b) := min_le_min_left 1 (by linarith)
  constructor <;> linarith

lemma f2_ratio_le_three_halves (s : Profile) :
    SC (f2 s) s ≤ (3 / 2 : ℝ) * OPT s := by
  rw [opt_eq_min_f2_f3]
  have ⟨_, h23⟩ := three_C2_ge_two_C3 s
  have h0 : 0 ≤ SC (f2 s) s := sc_nonneg _ _
  rcases le_total (SC (f2 s) s) (SC (f3 s) s) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

lemma f3_ratio_le_three_halves (s : Profile) :
    SC (f3 s) s ≤ (3 / 2 : ℝ) * OPT s := by
  rw [opt_eq_min_f2_f3]
  have ⟨h32, _⟩ := three_C2_ge_two_C3 s
  have h0 : 0 ≤ SC (f3 s) s := sc_nonneg _ _
  rcases le_total (SC (f2 s) s) (SC (f3 s) s) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

lemma avg_f2_f3_le_five_fourths (s : Profile) :
    (SC (f2 s) s + SC (f3 s) s) / 2 ≤ (5 / 4 : ℝ) * OPT s := by
  rw [opt_eq_min_f2_f3]
  have ⟨h32, h23⟩ := three_C2_ge_two_C3 s
  rcases le_total (SC (f2 s) s) (SC (f3 s) s) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- Two-outcome probability space in arbitrary universe `u` for the uniform lottery `μ*`. -/
inductive Coin : Type u
  | second
  | third

instance : MeasurableSpace Coin.{u} := ⊤

instance : MeasurableSingletonClass Coin.{u} := ⟨fun _ => trivial⟩

noncomputable def coinMeasure : Measure Coin.{u} :=
  (1 / 2 : ENNReal) • Measure.dirac Coin.second +
  (1 / 2 : ENNReal) • Measure.dirac Coin.third

lemma coinMeasure_isProb : IsProbabilityMeasure coinMeasure.{u} := by
  constructor
  simp only [coinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  exact ENNReal.add_halves 1

/-- The uniform two-rule USP lottery `μ* = (1/2) δ_{f2} + (1/2) δ_{f3}`. -/
noncomputable def muStar : USPRule Coin.{u} where
  μ := coinMeasure.{u}
  isProb := coinMeasure_isProb.{u}
  rule := fun c => match c with
    | Coin.second => f2
    | Coin.third => f3
  sp := fun c => match c with
    | Coin.second => f2_strategyproof
    | Coin.third => f3_strategyproof
  meas := fun _ _ _ => trivial

lemma expectedSC_muStar (s : Profile) :
    expectedSC muStar.{u} s = (SC (f2 s) s + SC (f3 s) s) / 2 := by
  set g : Coin.{u} → ℝ := fun c => match c with
    | Coin.second => SC (f2 s) s
    | Coin.third => SC (f3 s) s
  have hfun : (fun ω => SC (muStar.{u}.rule ω s) s) = g := by
    ext ω; cases ω <;> rfl
  unfold expectedSC
  rw [hfun]
  change ∫ ω, g ω ∂((1 / 2 : ENNReal) • Measure.dirac Coin.second +
    (1 / 2 : ENNReal) • Measure.dirac Coin.third) = _
  have hhalf_ne_top : (1 / 2 : ENNReal) ≠ ⊤ := by norm_num
  have h1 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac Coin.second) :=
    (integrable_dirac (by simp : ‖g Coin.second‖ₑ < ⊤)).smul_measure hhalf_ne_top
  have h2 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac Coin.third) :=
    (integrable_dirac (by simp : ‖g Coin.third‖ₑ < ⊤)).smul_measure hhalf_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
  have hhalf : (1 / 2 : ENNReal).toReal = (1 / 2 : ℝ) := by norm_num
  simp only [smul_eq_mul, hhalf, g]
  ring

/-- Proposition 1 (Upper bound): `f2, f3` are deterministic SP and `muStar` attains `5/4`. -/
theorem upper_bound :
    Strategyproof f2 ∧
    Strategyproof f3 ∧
    (∀ s : Profile, expectedSC muStar.{u} s = (SC (f2 s) s + SC (f3 s) s) / 2) ∧
    AchievesRatio muStar.{u} (5 / 4) := by
  refine ⟨f2_strategyproof, f3_strategyproof, expectedSC_muStar.{u}, ?_⟩
  intro s
  rw [expectedSC_muStar.{u}]
  exact avg_f2_f3_le_five_fourths s

/-- Deterministic upper bound: both `f2` and `f3` achieve deterministic ratio `3/2`. -/
theorem det_upper_bound :
    DetAchievesRatio f2 (3 / 2) ∧ DetAchievesRatio f3 (3 / 2) :=
  ⟨⟨f2_strategyproof, f2_ratio_le_three_halves⟩, ⟨f3_strategyproof, f3_ratio_le_three_halves⟩⟩

/-! ## Section 4: Local Rigidity (Lemmas 3, 4, 5, 6) -/

/-- Lemma 3(1) (Universal Push Upward). -/
lemma universal_push_up {f : Profile → ℝ} (hf : Strategyproof f)
    (s : Profile) (i : Fin 4) {x' : ℝ}
    (hsx : s i < x') (hxy : x' ≤ f s) (hgap : f s - x' < 1) :
    min (f s) (s i + 1) ≤ f (Function.update s i x') ∧ f (Function.update s i x') ≤ f s := by
  set y := f s
  set s' := Function.update s i x'
  set y' := f s'
  have hs'_rev : Function.update s' i (s i) = s := by
    simp [s', Function.update_idem, Function.update_eq_self]
  have hs'_i : s' i = x' := by simp [s']
  rcases hxy.eq_or_lt with rfl | hxy_lt
  · have hsp := hf s' i (s i)
    rw [hs'_rev, hs'_i, cost_self] at hsp
    have heq : y' = y := (cost_eq_zero_iff y' y).mp (le_antisymm hsp (cost_nonneg _ _))
    rw [heq]
    exact ⟨min_le_left _ _, le_rfl⟩
  · have hsp1 := hf s' i (s i)
    rw [hs'_rev, hs'_i] at hsp1
    have hcy : cost y x' = y - x' := by
      unfold cost
      rw [abs_of_nonpos (by linarith), show -(x' - y) = y - x' by ring,
          min_eq_right (le_of_lt hgap)]
    rw [hcy] at hsp1
    have habs1 : |x' - y'| ≤ y - x' := by
      unfold cost at hsp1
      rcases le_total 1 |x' - y'| with h1 | h1
      · rw [min_eq_left h1] at hsp1; linarith
      · rw [min_eq_right h1] at hsp1; exact hsp1
    have hband : 2 * x' - y ≤ y' ∧ y' ≤ y := by
      have h := abs_le.mp habs1
      constructor <;> linarith
    have hsp2 := hf s i x'
    change cost y (s i) ≤ cost y' (s i) at hsp2
    have hcy2 : cost y (s i) = min 1 (y - s i) := by
      unfold cost
      rw [abs_of_nonpos (by linarith), show -(s i - y) = y - s i by ring]
    rw [hcy2] at hsp2
    have hlower : min y (s i + 1) ≤ y' := by
      rcases le_total (y - s i) 1 with hys | hys
      · rw [min_eq_right hys] at hsp2
        have habs2 : y - s i ≤ |s i - y'| := hsp2.trans (min_le_right _ _)
        rcases le_total y' (s i) with hy's | hy's
        · rw [abs_of_nonneg (by linarith)] at habs2; linarith
        · rw [abs_of_nonpos (by linarith)] at habs2
          exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_left hys] at hsp2
        have habs2 : 1 ≤ |s i - y'| := hsp2.trans (min_le_right _ _)
        rcases le_total y' (s i) with hy's | hy's
        · rw [abs_of_nonneg (by linarith)] at habs2; linarith
        · rw [abs_of_nonpos (by linarith)] at habs2
          exact (min_le_right _ _).trans (by linarith)
    exact ⟨hlower, hband.2⟩

/-- Lemma 3(2) (Universal Push Downward). -/
lemma universal_push_down {f : Profile → ℝ} (hf : Strategyproof f)
    (s : Profile) (i : Fin 4) {x' : ℝ}
    (hyx : f s ≤ x') (hxs : x' < s i) (hgap : x' - f s < 1) :
    f s ≤ f (Function.update s i x') ∧ f (Function.update s i x') ≤ max (f s) (s i - 1) := by
  let g : Profile → ℝ := fun r => -f (fun j => -r j)
  have hg : Strategyproof g := sp_neg hf
  let ns : Profile := fun j => -s j
  have h1 : ns i < -x' := by simp [ns]; linarith
  have h2 : -x' ≤ g ns := by
    have hnn : (fun j => -ns j) = s := by ext j; simp [ns]
    simp [g, hnn]; linarith
  have h3 : g ns - -x' < 1 := by
    have hnn : (fun j => -ns j) = s := by ext j; simp [ns]
    simp [g, hnn]; linarith
  have hres := universal_push_up hg ns i h1 h2 h3
  have hnn : (fun j => -ns j) = s := by ext j; simp [ns]
  have hupd : (fun j => -(Function.update ns i (-x') j)) = Function.update s i x' := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [ns]
    · simp [ns, hji]
  have hg1 : g ns = -f s := by simp [g, hnn]
  have hg2 : g (Function.update ns i (-x')) = -f (Function.update s i x') := by
    simp [g, hupd]
  rw [hg1, hg2] at hres
  have hmin : min (-f s) (ns i + 1) = -max (f s) (s i - 1) := by
    simp only [ns]
    rcases le_total (f s) (s i - 1) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h, min_eq_left (by linarith)]
  rw [hmin] at hres
  exact ⟨by linarith, by linarith⟩

/-- Forbidden strip above `v` for Lemma 4. -/
private lemma forbidden_strip_above {f : Profile → ℝ} (hf : Strategyproof f)
    {u v : ℝ} (hgap : v - u < 1) (hfv : f (fun _ => v) = v)
    (r : Profile) (hr : ∀ i, u ≤ r i ∧ r i ≤ v) :
    ¬ (v < f r ∧ f r < v + 1) := by
  rintro ⟨hgt, hlt⟩
  set y0 := f r
  set t := min y0 (u + 1)
  have ht_gt : v < t := lt_min hgt (by linarith)
  have ht_le_y0 : t ≤ y0 := min_le_left _ _
  have ht_le_u1 : t ≤ u + 1 := min_le_right _ _
  have hstep : ∀ (p : Profile) (i : Fin 4),
      (u ≤ p i ∧ p i ≤ v) → (t ≤ f p ∧ f p ≤ y0) →
      t ≤ f (Function.update p i v) ∧ f (Function.update p i v) ≤ y0 := by
    intro p i ⟨hpi_lo, hpi_hi⟩ ⟨hfp_lo, hfp_hi⟩
    rcases hpi_hi.eq_or_lt with hpeq | hplt
    · rw [← hpeq, Function.update_eq_self]; exact ⟨hfp_lo, hfp_hi⟩
    · have hpush := universal_push_up hf p i hplt (by linarith) (by linarith)
      exact ⟨(le_min hfp_lo (by linarith)).trans hpush.1, hpush.2.trans hfp_hi⟩
  let r1 := Function.update r 0 v
  let r2 := Function.update r1 1 v
  let r3 := Function.update r2 2 v
  let r4 := Function.update r3 3 v
  have h0 : t ≤ f r ∧ f r ≤ y0 := ⟨ht_le_y0, le_rfl⟩
  have h1 : t ≤ f r1 ∧ f r1 ≤ y0 := hstep r 0 (hr 0) h0
  have h2 : t ≤ f r2 ∧ f r2 ≤ y0 :=
    hstep r1 1 (by simpa [r1] using hr 1) h1
  have h3 : t ≤ f r3 ∧ f r3 ≤ y0 :=
    hstep r2 2 (by simpa [r2, r1] using hr 2) h2
  have h4 : t ≤ f r4 ∧ f r4 ≤ y0 :=
    hstep r3 3 (by simpa [r3, r2, r1] using hr 3) h3
  have hr4_eq : r4 = fun _ => v := by
    ext i; fin_cases i <;> simp [r4, r3, r2, r1]
  rw [hr4_eq, hfv] at h4
  linarith

/-- Forbidden strip below `u` for Lemma 4 (via negation symmetry). -/
private lemma forbidden_strip_below {f : Profile → ℝ} (hf : Strategyproof f)
    {u v : ℝ} (hgap : v - u < 1) (hfu : f (fun _ => u) = u)
    (r : Profile) (hr : ∀ i, u ≤ r i ∧ r i ≤ v) :
    ¬ (u - 1 < f r ∧ f r < u) := by
  let g : Profile → ℝ := fun s => -f (fun j => -s j)
  have hg : Strategyproof g := sp_neg hf
  have hgu : g (fun _ => -u) = -u := by
    simp [g, hfu]
  have hna := forbidden_strip_above hg (u := -v) (v := -u) (by linarith) hgu
    (fun j => -r j) (fun i => ⟨by linarith [(hr i).2], by linarith [(hr i).1]⟩)
  have hgr : g (fun j => -r j) = -f r := by simp [g]
  rw [hgr] at hna
  rintro ⟨h1, h2⟩
  exact hna ⟨by linarith, by linarith⟩

/-- Lemma 4 (Diameter-<1 Pareto Efficiency). -/
lemma pareto_lt_one {f : Profile → ℝ} (hf : Strategyproof f)
    {u v : ℝ} (huv : u < v) (hgap : v - u < 1)
    (hfu : f (fun _ => u) = u) (hfv : f (fun _ => v) = v)
    (s : Profile) (hs : ∀ i, u ≤ s i ∧ s i ≤ v) :
    u ≤ f s ∧ f s ≤ v := by
  have hstep : ∀ (p : Profile) (i : Fin 4) (x : ℝ),
      (∀ j, u ≤ p j ∧ p j ≤ v) → (u ≤ f p ∧ f p ≤ v) → (u ≤ x ∧ x ≤ v) →
      (∀ j, u ≤ Function.update p i x j ∧ Function.update p i x j ≤ v) ∧
      (u ≤ f (Function.update p i x) ∧ f (Function.update p i x) ≤ v) := by
    intro p i x hp hfp hx
    set p' := Function.update p i x
    have hp' : ∀ j, u ≤ p' j ∧ p' j ≤ v := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa [p'] using hx
      · simpa [p', hji] using hp j
    refine ⟨hp', ?_⟩
    have hsp := hf p' i (p i)
    have hrev : Function.update p' i (p i) = p := by
      simp [p', Function.update_idem, Function.update_eq_self]
    have hp'_i : p' i = x := by simp [p']
    rw [hrev, hp'_i] at hsp
    have hdist : |x - f p| ≤ v - u := abs_le.mpr ⟨by linarith, by linarith⟩
    have hcost_p : cost (f p) x ≤ v - u := (min_le_right _ _).trans hdist
    have hcost_p' : cost (f p') x < 1 := (hsp.trans hcost_p).trans_lt hgap
    have habs : |x - f p'| ≤ v - u := by
      have h1 : cost (f p') x ≤ v - u := hsp.trans hcost_p
      unfold cost at h1 hcost_p'
      rcases le_total 1 |x - f p'| with hle | hle
      · rw [min_eq_left hle] at hcost_p'; linarith
      · rw [min_eq_right hle] at h1; exact h1
    have hband := abs_le.mp habs
    have hlo : u - 1 < f p' := by linarith
    have hhi : f p' < v + 1 := by linarith
    have hna := forbidden_strip_above hf hgap hfv p' hp'
    have hnb := forbidden_strip_below hf hgap hfu p' hp'
    constructor
    · by_contra hlt; push Not at hlt; exact hnb ⟨hlo, hlt⟩
    · by_contra hgt; push Not at hgt; exact hna ⟨hgt, hhi⟩
  let w0 : Profile := fun _ => u
  let w1 := Function.update w0 0 (s 0)
  let w2 := Function.update w1 1 (s 1)
  let w3 := Function.update w2 2 (s 2)
  let w4 := Function.update w3 3 (s 3)
  have hw0 : (∀ j, u ≤ w0 j ∧ w0 j ≤ v) ∧ (u ≤ f w0 ∧ f w0 ≤ v) :=
    ⟨fun _ => ⟨le_rfl, le_of_lt huv⟩, by simp [w0, hfu, le_of_lt huv]⟩
  have hw1 := hstep w0 0 (s 0) hw0.1 hw0.2 (hs 0)
  have hw2 := hstep w1 1 (s 1) hw1.1 hw1.2 (hs 1)
  have hw3 := hstep w2 2 (s 2) hw2.1 hw2.2 (hs 2)
  have hw4 : (∀ j, u ≤ w4 j ∧ w4 j ≤ v) ∧ (u ≤ f w4 ∧ f w4 ≤ v) :=
    hstep w3 3 (s 3) hw3.1 hw3.2 (hs 3)
  have hw4_eq : w4 = s := by
    ext i; fin_cases i <;> simp [w4, w3, w2, w1, w0]
  rw [hw4_eq] at hw4
  exact hw4.2

/-- Lemma 5 (Local Monotonicity on Diameter-<1 Boxes). -/
lemma local_monotone {f : Profile → ℝ} (hf : Strategyproof f)
    {u v : ℝ} (huv : u < v) (hgap : v - u < 1)
    (hfu : f (fun _ => u) = u) (hfv : f (fun _ => v) = v)
    (s : Profile) (hs : ∀ j, u ≤ s j ∧ s j ≤ v)
    (i : Fin 4) {x' : ℝ} (hx'_lo : u ≤ x') (hx'_hi : x' ≤ v) (hinc : s i ≤ x') :
    f s ≤ f (Function.update s i x') := by
  rcases hinc.eq_or_lt with heq | hlt
  · rw [← heq, Function.update_eq_self]
  · set s' := Function.update s i x'
    have hs' : ∀ j, u ≤ s' j ∧ s' j ≤ v := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa [s'] using And.intro hx'_lo hx'_hi
      · simpa [s', hji] using hs j
    set y := f s
    set y' := f s'
    have hy : u ≤ y ∧ y ≤ v := pareto_lt_one hf huv hgap hfu hfv s hs
    have hy' : u ≤ y' ∧ y' ≤ v := pareto_lt_one hf huv hgap hfu hfv s' hs'
    have hsp1 : cost y (s i) ≤ cost y' (s i) := hf s i x'
    have hsp2 : cost y' x' ≤ cost y x' := by
      have h := hf s' i (s i)
      have hrev : Function.update s' i (s i) = s := by
        simp [s', Function.update_idem, Function.update_eq_self]
      have hs'_i : s' i = x' := by simp [s']
      rwa [hrev, hs'_i] at h
    have hle1 : |s i - y| ≤ 1 :=
      (abs_le.mpr ⟨by linarith [(hs i).1, hy.2], by linarith [(hs i).2, hy.1]⟩).trans (le_of_lt hgap)
    have hle2 : |s i - y'| ≤ 1 :=
      (abs_le.mpr ⟨by linarith [(hs i).1, hy'.2], by linarith [(hs i).2, hy'.1]⟩).trans (le_of_lt hgap)
    have hle3 : |x' - y'| ≤ 1 :=
      (abs_le.mpr ⟨by linarith [hx'_lo, hy'.2], by linarith [hx'_hi, hy'.1]⟩).trans (le_of_lt hgap)
    have hle4 : |x' - y| ≤ 1 :=
      (abs_le.mpr ⟨by linarith [hx'_lo, hy.2], by linarith [hx'_hi, hy.1]⟩).trans (le_of_lt hgap)
    have ha1 : |s i - y| ≤ |s i - y'| := by
      unfold cost at hsp1
      rwa [min_eq_right hle1, min_eq_right hle2] at hsp1
    have ha2 : |x' - y'| ≤ |x' - y| := by
      unfold cost at hsp2
      rwa [min_eq_right hle3, min_eq_right hle4] at hsp2
    have hsq1 : (s i - y) ^ 2 ≤ (s i - y') ^ 2 := by
      rw [← sq_abs (s i - y), ← sq_abs (s i - y')]
      nlinarith [abs_nonneg (s i - y), abs_nonneg (s i - y')]
    have hsq2 : (x' - y') ^ 2 ≤ (x' - y) ^ 2 := by
      rw [← sq_abs (x' - y'), ← sq_abs (x' - y)]
      nlinarith [abs_nonneg (x' - y'), abs_nonneg (x' - y)]
    nlinarith

/-- Lemma 6(1) (Finite-Grid Diagonal Extension, Rightward). -/
lemma diag_ext_right {f : Profile → ℝ} (hf : Strategyproof f)
    {M : ℕ} {δ u v0 : ℝ} (hδ : 0 < δ) (huv : u < v0)
    (hgap : v0 + (M : ℝ) * δ - u < 1)
    (hfu : f (fun _ => u) = u)
    (hfv : ∀ r : ℕ, r ≤ M → f (fun _ => v0 + (r : ℝ) * δ) = v0 + (r : ℝ) * δ)
    (hp : f ![u, u, v0, v0] ≤ v0 - 2 * δ) :
    f ![u, u, v0 + (M : ℝ) * δ, v0 + (M : ℝ) * δ] = f ![u, u, v0, v0] := by
  set p := f ![u, u, v0, v0]
  suffices h : ∀ r : ℕ, r ≤ M → f ![u, u, v0 + (r : ℝ) * δ, v0 + (r : ℝ) * δ] = p from h M le_rfl
  intro r
  induction r with
  | zero =>
    intro _
    simp [p]
  | succ r ih =>
    intro hrM
    have hprev : f ![u, u, v0 + (r : ℝ) * δ, v0 + (r : ℝ) * δ] = p :=
      ih (Nat.le_of_succ_le hrM)
    set vr := v0 + (r : ℝ) * δ
    set vr1 := v0 + ((r + 1 : ℕ) : ℝ) * δ
    have hvr1_eq : vr1 = vr + δ := by dsimp only [vr, vr1]; push_cast; ring
    have hrM_real : ((r + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hrM
    have huv1 : u < vr1 := by
      have : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      dsimp only [vr1]; nlinarith
    have hgap1 : vr1 - u < 1 := by dsimp only [vr1]; nlinarith
    have hfvr1 : f (fun _ => vr1) = vr1 := hfv (r + 1) hrM
    have hvr_ge_v0 : v0 ≤ vr := by
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
      dsimp only [vr]; nlinarith
    have hbox_of : ∀ a b c d : ℝ,
        (u ≤ a ∧ a ≤ vr1) → (u ≤ b ∧ b ≤ vr1) → (u ≤ c ∧ c ≤ vr1) → (u ≤ d ∧ d ≤ vr1) →
        ∀ j, u ≤ (![a, b, c, d] : Profile) j ∧ (![a, b, c, d] : Profile) j ≤ vr1 := by
      intro a b c d ha hb hc hd j; fin_cases j
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    have hu_in : u ≤ u ∧ u ≤ vr1 := ⟨le_rfl, le_of_lt huv1⟩
    have hvr_in : u ≤ vr ∧ vr ≤ vr1 := ⟨by linarith, by linarith⟩
    have hvr1_in : u ≤ vr1 ∧ vr1 ≤ vr1 := ⟨le_of_lt huv1, le_rfl⟩
    have hbox_rr := hbox_of u u vr vr hu_in hu_in hvr_in hvr_in
    have hbox_rr1 := hbox_of u u vr vr1 hu_in hu_in hvr_in hvr1_in
    have hbox_r1r1 := hbox_of u u vr1 vr1 hu_in hu_in hvr1_in hvr1_in
    set w := f ![u, u, vr, vr1]
    set z := f ![u, u, vr1, vr1]
    have hp_box : u ≤ p ∧ p ≤ vr1 := by
      rw [← hprev]; exact pareto_lt_one hf huv1 hgap1 hfu hfvr1 _ hbox_rr
    have hw_box : u ≤ w ∧ w ≤ vr1 := pareto_lt_one hf huv1 hgap1 hfu hfvr1 _ hbox_rr1
    have hz_box : u ≤ z ∧ z ≤ vr1 := pareto_lt_one hf huv1 hgap1 hfu hfvr1 _ hbox_r1r1
    have hpw : p ≤ w := by
      have h1 := local_monotone hf huv1 hgap1 hfu hfvr1 ![u, u, vr, vr] hbox_rr 3
        (le_of_lt huv1) le_rfl (by simp; linarith)
      rw [sc_update_3, hprev] at h1
      exact h1
    have hwz : w ≤ z := by
      have h1 := local_monotone hf huv1 hgap1 hfu hfvr1 ![u, u, vr, vr1] hbox_rr1 2
        (le_of_lt huv1) le_rfl (by simp; linarith)
      rw [sc_update_2] at h1
      exact h1
    have hw_eq_p : w = p := by
      have hsp : cost p vr ≤ cost w vr := by
        have h := hf ![u, u, vr, vr] 3 vr1
        rw [sc_update_3, hprev] at h
        exact h
      have hle_p : |vr - p| ≤ 1 :=
        (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_of_lt hgap1)
      have hle_w : |vr - w| ≤ 1 :=
        (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_of_lt hgap1)
      have habs : |vr - p| ≤ |vr - w| := by
        unfold cost at hsp
        rwa [min_eq_right hle_p, min_eq_right hle_w] at hsp
      rw [abs_of_nonneg (by linarith : 0 ≤ vr - p)] at habs
      rcases le_total w vr with hwvr | hwvr
      · rw [abs_of_nonneg (by linarith : 0 ≤ vr - w)] at habs; linarith
      · rw [abs_of_nonpos (by linarith : vr - w ≤ 0)] at habs; linarith
    have hz_eq_p : z = p := by
      have hsp : cost p vr ≤ cost z vr := by
        have h := hf ![u, u, vr, vr1] 2 vr1
        rw [sc_update_2] at h
        change cost w vr ≤ cost z vr at h
        rwa [hw_eq_p] at h
      have hle_p : |vr - p| ≤ 1 :=
        (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_of_lt hgap1)
      have hle_z : |vr - z| ≤ 1 :=
        (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_of_lt hgap1)
      have habs : |vr - p| ≤ |vr - z| := by
        unfold cost at hsp
        rwa [min_eq_right hle_p, min_eq_right hle_z] at hsp
      rw [abs_of_nonneg (by linarith : 0 ≤ vr - p)] at habs
      rcases le_total z vr with hzvr | hzvr
      · rw [abs_of_nonneg (by linarith : 0 ≤ vr - z)] at habs; linarith
      · rw [abs_of_nonpos (by linarith : vr - z ≤ 0)] at habs; linarith
    exact hz_eq_p

/-- Pair-swapping permutation `(0 ↔ 2, 1 ↔ 3)` for asymmetric reflection in Lemma 6(2). -/
private def pairSwap : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 0, 1]
  invFun := ![2, 3, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Lemma 6(2) (Finite-Grid Diagonal Extension, Leftward), respecting fixed agent labels
via negation + pair swap without any anonymity assumption. -/
lemma diag_ext_left {f : Profile → ℝ} (hf : Strategyproof f)
    {M : ℕ} {δ u0 v : ℝ} (hδ : 0 < δ) (huv : u0 < v)
    (hgap : v - (u0 - (M : ℝ) * δ) < 1)
    (hfv : f (fun _ => v) = v)
    (hfu : ∀ r : ℕ, r ≤ M → f (fun _ => u0 - (r : ℝ) * δ) = u0 - (r : ℝ) * δ)
    (hp : u0 + 2 * δ ≤ f ![u0, u0, v, v]) :
    f ![u0 - (M : ℝ) * δ, u0 - (M : ℝ) * δ, v, v] = f ![u0, u0, v, v] := by
  let f1 : Profile → ℝ := fun s => f (s ∘ pairSwap)
  have hf1 : Strategyproof f1 := sp_comp_perm hf pairSwap
  let g : Profile → ℝ := fun s => -f1 (fun j => -s j)
  have hg : Strategyproof g := sp_neg hf1
  have hg_const : ∀ q : ℝ, g (fun _ => -q) = -f (fun _ => q) := by
    intro q
    have heq : (fun j => -(fun _ : Fin 4 => -q) j) ∘ pairSwap = fun _ => q := by
      ext j; simp
    change -f ((fun j => -(fun _ : Fin 4 => -q) j) ∘ pairSwap) = -f (fun _ => q)
    rw [heq]
  have hg_two : ∀ a b : ℝ, g ![-b, -b, -a, -a] = -f ![a, a, b, b] := by
    intro a b
    have heq : (fun j => -((![-b, -b, -a, -a] : Profile) j)) ∘ pairSwap = ![a, a, b, b] := by
      ext j; fin_cases j
      · exact neg_neg a
      · exact neg_neg a
      · exact neg_neg b
      · exact neg_neg b
    simp [g, f1, heq]
  have hgu : g (fun _ => -v) = -v := by rw [hg_const, hfv]
  have hgv : ∀ r : ℕ, r ≤ M → g (fun _ => -u0 + (r : ℝ) * δ) = -u0 + (r : ℝ) * δ := by
    intro r hr
    have hq : -u0 + (r : ℝ) * δ = -(u0 - (r : ℝ) * δ) := by ring
    rw [hq, hg_const, hfu r hr]
  have hgp : g ![-v, -v, -u0, -u0] ≤ -u0 - 2 * δ := by
    rw [hg_two]; linarith
  have hres := diag_ext_right hg hδ (u := -v) (v0 := -u0) (by linarith) (by linarith) hgu hgv hgp
  have hM : -u0 + (M : ℝ) * δ = -(u0 - (M : ℝ) * δ) := by ring
  rw [hM, hg_two, hg_two] at hres
  linarith

/-! ## Section 5: Two-Profile Yao Lower Bound (Theorems 1 & 2) -/

/-- Grid parameters for integer `m ≥ 4`. -/
noncomputable def paramA (m : ℕ) : ℝ := ((m : ℝ) - 1) / (m : ℝ)
noncomputable def paramH (m : ℕ) : ℝ := paramA m / 2
noncomputable def paramDelta (m : ℕ) : ℝ := paramH m / (m : ℝ)

/-- Hard profiles `s* = (0, 0, a, 2a)` and `s** = (0, a, 2a, 2a)`. -/
noncomputable def sStar (m : ℕ) : Profile := ![0, 0, paramA m, 2 * paramA m]
noncomputable def sDStar (m : ℕ) : Profile := ![0, paramA m, 2 * paramA m, 2 * paramA m]

lemma param_props {m : ℕ} (hm : 4 ≤ m) :
    (3 / 4 : ℝ) ≤ paramA m ∧
    paramA m < 1 ∧
    0 < paramDelta m ∧
    paramH m = (m : ℝ) * paramDelta m ∧
    4 * paramDelta m ≤ paramH m ∧
    paramA m + 2 * paramDelta m < 1 ∧
    0 < paramA m - 2 * paramDelta m := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm0
  have ha_ge : (3 / 4 : ℝ) ≤ paramA m := by
    dsimp [paramA]
    rw [le_div_iff₀ hm0]; linarith
  have ha_lt : paramA m < 1 := by
    dsimp [paramA]
    rw [div_lt_one hm0]; linarith
  have hδ_pos : 0 < paramDelta m := by
    dsimp [paramDelta, paramH, paramA]
    positivity
  have hh_eq : paramH m = (m : ℝ) * paramDelta m := by
    dsimp [paramDelta]; field_simp [hmne]
  have h4δ : 4 * paramDelta m ≤ paramH m := by
    rw [hh_eq]; nlinarith
  have ha_plus : paramA m + 2 * paramDelta m < 1 := by
    have hval : paramA m + 2 * paramDelta m = 1 - 1 / ((m : ℝ) ^ 2) := by
      dsimp [paramDelta, paramH, paramA]
      field_simp [hmne]; ring
    rw [hval]
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) ^ 2) := by positivity
    linarith
  have ha_minus : 0 < paramA m - 2 * paramDelta m := by
    have : 2 * paramDelta m ≤ paramH m := by linarith
    dsimp [paramH] at this
    linarith
  exact ⟨ha_ge, ha_lt, hδ_pos, hh_eq, h4δ, ha_plus, ha_minus⟩

lemma opt_sStar {m : ℕ} (hm : 4 ≤ m) : OPT (sStar m) = 1 + paramA m := by
  obtain ⟨ha_ge, ha_lt, _, _, _, _, _⟩ := param_props hm
  have hmono : Monotone (sStar m) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [sStar] at hij ⊢ <;> linarith
  have hsort : sorted (sStar m) = sStar m := sorted_eq_self_of_monotone hmono
  have hf2 : f2 (sStar m) = 0 := by rw [f2, hsort]; rfl
  have hf3 : f3 (sStar m) = paramA m := by rw [f3, hsort]; rfl
  rw [opt_eq_min_f2_f3, hf2, hf3]
  have h0 : SC 0 (sStar m) = 1 + paramA m := by
    simp only [SC, Fin.sum_univ_four, sStar, cost, vec4_0, vec4_1, vec4_2, vec4_3]
    rw [show |(0 : ℝ) - 0| = 0 by simp,
        show |paramA m - 0| = paramA m by rw [abs_of_nonneg (by linarith)]; ring,
        show |2 * paramA m - 0| = 2 * paramA m by rw [abs_of_nonneg (by linarith)]; ring,
        min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        min_eq_right (le_of_lt ha_lt),
        min_eq_left (by linarith : (1 : ℝ) ≤ 2 * paramA m)]
    ring
  have ha : SC (paramA m) (sStar m) = 3 * paramA m := by
    simp only [SC, Fin.sum_univ_four, sStar, cost, vec4_0, vec4_1, vec4_2, vec4_3]
    rw [show |(0 : ℝ) - paramA m| = paramA m by rw [abs_of_nonpos (by linarith)]; ring,
        show |paramA m - paramA m| = 0 by simp,
        show |2 * paramA m - paramA m| = paramA m by rw [abs_of_nonneg (by linarith)]; ring,
        min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        min_eq_right (le_of_lt ha_lt)]
    ring
  rw [h0, ha, min_eq_left (by linarith)]

lemma sc_sDStar_eq_sc_sStar (m : ℕ) (y : ℝ) :
    SC y (sDStar m) = SC (2 * paramA m - y) (sStar m) := by
  simp only [SC, Fin.sum_univ_four, sDStar, sStar, cost, vec4_0, vec4_1, vec4_2, vec4_3]
  have h1 : |0 - y| = |2 * paramA m - (2 * paramA m - y)| := by
    rw [show 2 * paramA m - (2 * paramA m - y) = y by ring, zero_sub, abs_neg]
  have h2 : |paramA m - y| = |paramA m - (2 * paramA m - y)| := by
    rw [show paramA m - (2 * paramA m - y) = -(paramA m - y) by ring, abs_neg]
  have h3 : |2 * paramA m - y| = |0 - (2 * paramA m - y)| := by
    rw [zero_sub, abs_neg]
  rw [h1, h2, h3]
  ring

lemma opt_sDStar {m : ℕ} (hm : 4 ≤ m) : OPT (sDStar m) = 1 + paramA m := by
  have hr : (Set.range fun y : ℝ => SC y (sDStar m)) = Set.range fun y : ℝ => SC y (sStar m) := by
    ext z; constructor
    · rintro ⟨y, rfl⟩; exact ⟨2 * paramA m - y, (sc_sDStar_eq_sc_sStar m y).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨2 * paramA m - y, ?_⟩
      dsimp only
      rw [sc_sDStar_eq_sc_sStar]
      congr 1; ring
  unfold OPT
  rw [hr]
  exact opt_sStar hm

/-- Cost lower bound on `s*` for `y ≥ a - 2δ`. -/
lemma sc_sStar_ge_three_a {m : ℕ} (hm : 4 ≤ m) {y : ℝ}
    (hy : paramA m - 2 * paramDelta m ≤ y) :
    3 * paramA m ≤ SC y (sStar m) := by
  obtain ⟨ha_ge, ha_lt, hδ_pos, _, _, ha_plus, ha_minus⟩ := param_props hm
  set a := paramA m
  set δ := paramDelta m
  simp only [SC, Fin.sum_univ_four, sStar, cost, vec4_0, vec4_1, vec4_2, vec4_3]
  rcases le_total y a with hya | hya
  · rw [show |0 - y| = y by rw [abs_of_nonpos (by linarith)]; ring,
        show |a - y| = a - y by rw [abs_of_nonneg (by linarith)],
        show |2 * a - y| = 2 * a - y by rw [abs_of_nonneg (by linarith)],
        min_eq_right (by linarith : y ≤ 1),
        min_eq_right (by linarith : a - y ≤ 1),
        min_eq_right (by linarith : 2 * a - y ≤ 1)]
    linarith
  · rcases le_total y (2 * a) with hy2a | hy2a
    · rw [show |0 - y| = y by rw [abs_of_nonpos (by linarith)]; ring,
          show |a - y| = y - a by rw [abs_of_nonpos (by linarith)]; ring,
          show |2 * a - y| = 2 * a - y by rw [abs_of_nonneg (by linarith)],
          min_eq_right (by linarith : y - a ≤ 1),
          min_eq_right (by linarith : 2 * a - y ≤ 1)]
      have hmin_y : a ≤ min (1 : ℝ) y := le_min (le_of_lt ha_lt) hya
      linarith
    · rw [show |0 - y| = y by rw [abs_of_nonpos (by linarith)]; ring,
          show |a - y| = y - a by rw [abs_of_nonpos (by linarith)]; ring,
          show |2 * a - y| = y - 2 * a by rw [abs_of_nonpos (by linarith)]; ring,
          min_eq_left (by linarith : 1 ≤ y)]
      have hmin1 : a ≤ min (1 : ℝ) (y - a) := le_min (le_of_lt ha_lt) (by linarith)
      have hmin2 : 0 ≤ min (1 : ℝ) (y - 2 * a) := le_min zero_le_one (by linarith)
      linarith

/-- Symmetric cost lower bound on `s**` for `y ≤ a + 2δ`. -/
lemma sc_sDStar_ge_three_a {m : ℕ} (hm : 4 ≤ m) {y : ℝ}
    (hy : y ≤ paramA m + 2 * paramDelta m) :
    3 * paramA m ≤ SC y (sDStar m) := by
  rw [sc_sDStar_eq_sc_sStar]
  exact sc_sStar_ge_three_a hm (by linarith)

/-- Theorem 1 (Deterministic two-profile sum and max bounds). -/
theorem det_two_profile_bound {m : ℕ} (hm : 4 ≤ m) {f : Profile → ℝ}
    (hf : Strategyproof f)
    (hun : ∀ j : Fin (4 * m + 1), f (fun _ => (j : ℝ) * paramDelta m) = (j : ℝ) * paramDelta m) :
    3 * paramA m ≤ max (SC (f (sStar m)) (sStar m)) (SC (f (sDStar m)) (sDStar m)) ∧
    1 + 4 * paramA m ≤ SC (f (sStar m)) (sStar m) + SC (f (sDStar m)) (sDStar m) := by
  obtain ⟨ha_ge, ha_lt, hδ_pos, hh_eq, h4δ, ha_plus, ha_minus⟩ := param_props hm
  set a := paramA m
  set h := paramH m
  set δ := paramDelta m
  have ha_eq : a = 2 * h := by dsimp [a, h, paramH]; ring
  have hgrid : ∀ k : ℕ, k ≤ 4 * m → f (fun _ => (k : ℝ) * δ) = (k : ℝ) * δ := by
    intro k hk
    exact hun ⟨k, Nat.lt_succ_of_le hk⟩
  have hfx0 : f (fun _ => 0) = 0 := by
    simpa using hgrid 0 (Nat.zero_le _)
  have hfx1 : f (fun _ => h) = h := by
    have h1 := hgrid m (by omega)
    rwa [← hh_eq] at h1
  have hfx2 : f (fun _ => a) = a := by
    have h2 := hgrid (2 * m) (by omega)
    have heq : ((2 * m : ℕ) : ℝ) * δ = a := by push_cast; rw [ha_eq, hh_eq]; ring
    rwa [heq] at h2
  have hfx3 : f (fun _ => 3 * h) = 3 * h := by
    have h3 := hgrid (3 * m) (by omega)
    have heq : ((3 * m : ℕ) : ℝ) * δ = 3 * h := by push_cast; rw [hh_eq]; ring
    rwa [heq] at h3
  have hfx4 : f (fun _ => 2 * a) = 2 * a := by
    have h4 := hgrid (4 * m) (by omega)
    have heq : ((4 * m : ℕ) : ℝ) * δ = 2 * a := by push_cast; rw [ha_eq, hh_eq]; ring
    rwa [heq] at h4
  set p1 := f ![h, h, a, a]
  set p2 := f ![a, a, 3 * h, 3 * h]
  have hp1_box : h ≤ p1 ∧ p1 ≤ a :=
    pareto_lt_one hf (by linarith) (by linarith) hfx1 hfx2 ![h, h, a, a]
      (fun j => by fin_cases j <;> simp <;> linarith)
  have hp2_box : a ≤ p2 ∧ p2 ≤ 3 * h :=
    pareto_lt_one hf (by linarith) (by linarith) hfx2 hfx3 ![a, a, 3 * h, 3 * h]
      (fun j => by fin_cases j <;> simp <;> linarith)
  have hdisj : a - 2 * δ ≤ f (sStar m) ∨ f (sDStar m) ≤ a + 2 * δ := by
    rcases le_or_gt (a - 2 * δ) p1 with hcase1 | hcase2
    · left
      have hfu_left : ∀ r : ℕ, r ≤ m → f (fun _ => h - (r : ℝ) * δ) = h - (r : ℝ) * δ := by
        intro r hr
        have hg := hgrid (m - r) (by omega)
        have hcast : ((m - r : ℕ) : ℝ) * δ = h - (r : ℝ) * δ := by
          rw [Nat.cast_sub hr, hh_eq]; ring
        rwa [hcast] at hg
      have hext := diag_ext_left hf hδ_pos (u0 := h) (v := a) (M := m)
        (by linarith) (by rw [← hh_eq]; linarith) hfx2 hfu_left (by linarith)
      have h0_eq : h - (m : ℝ) * δ = 0 := by rw [hh_eq]; ring
      rw [h0_eq] at hext
      have hsp := hf (sStar m) 3 a
      have hupd : Function.update (sStar m) 3 a = ![0, 0, a, a] := by
        dsimp [sStar]; exact sc_update_3 0 0 a (2 * a) a
      rw [hupd, hext] at hsp
      have hs3 : (sStar m) 3 = 2 * a := rfl
      rw [hs3] at hsp
      have hcost_p1 : cost p1 (2 * a) = 2 * a - p1 := by
        unfold cost
        rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
      rw [hcost_p1] at hsp
      have hlt1 : cost (f (sStar m)) (2 * a) < 1 := hsp.trans_lt (by linarith)
      have habs : |2 * a - f (sStar m)| ≤ a + 2 * δ := by
        have hle : cost (f (sStar m)) (2 * a) ≤ a + 2 * δ := hsp.trans (by linarith)
        unfold cost at hle hlt1
        rcases le_total 1 |2 * a - f (sStar m)| with h1 | h1
        · rw [min_eq_left h1] at hlt1; linarith
        · rw [min_eq_right h1] at hle; exact hle
      have hband := abs_le.mp habs
      linarith
    · right
      have hp2_lt : p2 < a + 2 * δ := by
        by_contra hge; push Not at hge
        have hfv_r : ∀ r : ℕ, r ≤ m → f (fun _ => a + (r : ℝ) * δ) = a + (r : ℝ) * δ := by
          intro r hr
          have hg := hgrid (2 * m + r) (by omega)
          have hcast : ((2 * m + r : ℕ) : ℝ) * δ = a + (r : ℝ) * δ := by
            push_cast; rw [ha_eq, hh_eq]; ring
          rwa [hcast] at hg
        have hfu_l : ∀ r : ℕ, r ≤ m → f (fun _ => a - (r : ℝ) * δ) = a - (r : ℝ) * δ := by
          intro r hr
          have hg := hgrid (2 * m - r) (by omega)
          have hcast : ((2 * m - r : ℕ) : ℝ) * δ = a - (r : ℝ) * δ := by
            rw [Nat.cast_sub (by omega : r ≤ 2 * m)]; push_cast; rw [ha_eq, hh_eq]; ring
          rwa [hcast] at hg
        have hr_ext := diag_ext_right hf hδ_pos (u := h) (v0 := a) (M := m)
          (by linarith) (by rw [← hh_eq]; linarith) hfx1 hfv_r (le_of_lt hcase2)
        have hl_ext := diag_ext_left hf hδ_pos (u0 := a) (v := 3 * h) (M := m)
          (by linarith) (by rw [← hh_eq]; linarith) hfx3 hfu_l hge
        have h3h : a + (m : ℝ) * δ = 3 * h := by rw [← hh_eq, ha_eq]; ring
        have h1h : a - (m : ℝ) * δ = h := by rw [← hh_eq, ha_eq]; ring
        rw [h3h] at hr_ext
        rw [h1h] at hl_ext
        have hpeq : p1 = p2 := hr_ext.symm.trans hl_ext
        linarith
      have hfv_r2 : ∀ r : ℕ, r ≤ m → f (fun _ => 3 * h + (r : ℝ) * δ) = 3 * h + (r : ℝ) * δ := by
        intro r hr
        have hg := hgrid (3 * m + r) (by omega)
        have hcast : ((3 * m + r : ℕ) : ℝ) * δ = 3 * h + (r : ℝ) * δ := by
          push_cast; rw [hh_eq]; ring
        rwa [hcast] at hg
      have hext2 := diag_ext_right hf hδ_pos (u := a) (v0 := 3 * h) (M := m)
        (by linarith) (by rw [← hh_eq]; linarith) hfx2 hfv_r2 (by linarith)
      have h2a_eq : 3 * h + (m : ℝ) * δ = 2 * a := by rw [← hh_eq, ha_eq]; ring
      rw [h2a_eq] at hext2
      have hsp := hf (sDStar m) 0 a
      have hupd : Function.update (sDStar m) 0 a = ![a, a, 2 * a, 2 * a] := by
        dsimp [sDStar]; exact sc_update_0 0 a (2 * a) (2 * a) a
      rw [hupd, hext2] at hsp
      have hs0 : (sDStar m) 0 = 0 := rfl
      rw [hs0] at hsp
      have hcost_p2 : cost p2 0 = p2 := by
        unfold cost
        rw [abs_of_nonpos (by linarith), show -(0 - p2) = p2 by ring,
            min_eq_right (by linarith)]
      rw [hcost_p2] at hsp
      have hlt1 : cost (f (sDStar m)) 0 < 1 := hsp.trans_lt (by linarith)
      have habs : |0 - f (sDStar m)| ≤ a + 2 * δ := by
        have hle : cost (f (sDStar m)) 0 ≤ a + 2 * δ := hsp.trans (le_of_lt hp2_lt)
        unfold cost at hle hlt1
        rcases le_total 1 |0 - f (sDStar m)| with h1 | h1
        · rw [min_eq_left h1] at hlt1; linarith
        · rw [min_eq_right h1] at hle; exact hle
      have hband := abs_le.mp habs
      linarith
  have hopt1 : 1 + a ≤ SC (f (sStar m)) (sStar m) := by
    rw [← opt_sStar hm]; exact opt_le_sc _ _
  have hopt2 : 1 + a ≤ SC (f (sDStar m)) (sDStar m) := by
    rw [← opt_sDStar hm]; exact opt_le_sc _ _
  rcases hdisj with h1 | h2
  · have hsc1 : 3 * a ≤ SC (f (sStar m)) (sStar m) := sc_sStar_ge_three_a hm h1
    exact ⟨hsc1.trans (le_max_left _ _), by linarith⟩
  · have hsc2 : 3 * a ≤ SC (f (sDStar m)) (sDStar m) := sc_sDStar_ge_three_a hm h2
    exact ⟨hsc2.trans (le_max_right _ _), by linarith⟩

/-- Integrability of the bounded measurable social cost random variable `X_s`. -/
lemma sc_integrable {Ω : Type u} [MeasurableSpace Ω] (M : USPRule Ω) (s : Profile) :
    Integrable (fun ω => SC (M.rule ω s) s) M.μ :=
  (integrable_const (4 : ℝ)).mono' (M.meas s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sc_nonneg _ _)]
      exact sc_le_four _ _)

/-- Core lower bound given a.e. unanimity at every point `q ∈ ℝ`. -/
lemma lower_bound_of_ae_unanimous {Ω : Type u} [MeasurableSpace Ω]
    (M : USPRule Ω) (C : ℝ)
    (hun_ae : ∀ q : ℝ, ∀ᵐ ω ∂M.μ, M.rule ω (fun _ => q) = q)
    (hstar : ∀ m : ℕ, 4 ≤ m →
      expectedSC M (sStar m) ≤ C * OPT (sStar m) ∧
      expectedSC M (sDStar m) ≤ C * OPT (sDStar m)) :
    (5 / 4 : ℝ) ≤ C := by
  have hbound_m : ∀ m : ℕ, 4 ≤ m →
      (5 * (m : ℝ) - 4) / (4 * (m : ℝ) - 2) ≤ C := by
    intro m hm
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm0
    have hae_grid : ∀ᵐ ω ∂M.μ, ∀ j : Fin (4 * m + 1),
        M.rule ω (fun _ => (j : ℝ) * paramDelta m) = (j : ℝ) * paramDelta m :=
      Filter.eventually_all.mpr fun j => hun_ae ((j : ℝ) * paramDelta m)
    have hae_sum : ∀ᵐ ω ∂M.μ,
        1 + 4 * paramA m ≤
          SC (M.rule ω (sStar m)) (sStar m) + SC (M.rule ω (sDStar m)) (sDStar m) :=
      hae_grid.mono fun ω hω => (det_two_profile_bound hm (M.sp ω) hω).2
    have hint_le :
        ∫ _ω, (1 + 4 * paramA m) ∂M.μ ≤
          ∫ ω, (SC (M.rule ω (sStar m)) (sStar m) + SC (M.rule ω (sDStar m)) (sDStar m)) ∂M.μ :=
      integral_mono_ae (integrable_const _)
        ((sc_integrable M (sStar m)).add (sc_integrable M (sDStar m))) hae_sum
    rw [integral_const, probReal_univ, one_smul,
        integral_add (sc_integrable M (sStar m)) (sc_integrable M (sDStar m))] at hint_le
    obtain ⟨h1, h2⟩ := hstar m hm
    rw [opt_sStar hm] at h1
    rw [opt_sDStar hm] at h2
    have hcomb : 1 + 4 * paramA m ≤ C * (2 * (1 + paramA m)) := by
      unfold expectedSC at h1 h2; linarith
    have hdenom_pos : (0 : ℝ) < 4 * (m : ℝ) - 2 := by linarith
    rw [div_le_iff₀ hdenom_pos]
    have h1a : 1 + 4 * paramA m = (5 * (m : ℝ) - 4) / (m : ℝ) := by
      dsimp [paramA]; field_simp [hmne]; ring
    have h2a : 2 * (1 + paramA m) = (4 * (m : ℝ) - 2) / (m : ℝ) := by
      dsimp [paramA]; field_simp [hmne]; ring
    rw [h1a, h2a] at hcomb
    have hmul := (mul_le_mul_iff_left₀ hm0).mpr hcomb
    field_simp [hmne] at hmul
    linarith
  by_contra hlt
  push Not at hlt
  set ε := (5 / 4 : ℝ) - C with hε_def
  have hε : 0 < ε := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / (4 * ε))
  set m := max 4 (N + 1)
  have hm4 : 4 ≤ m := le_max_left _ _
  have hmN : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast le_max_right 4 (N + 1)
  have hbm := hbound_m m hm4
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hden : (0 : ℝ) < 4 * (m : ℝ) - 2 := by linarith
  have hden2 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hident : (5 * (m : ℝ) - 4) / (4 * (m : ℝ) - 2) =
      (5 / 4 : ℝ) - 3 / (4 * (2 * (m : ℝ) - 1)) := by
    rw [div_eq_iff (ne_of_gt hden)]
    have hsub : ((5 / 4 : ℝ) - 3 / (4 * (2 * (m : ℝ) - 1))) * (4 * (m : ℝ) - 2) =
        (5 / 4 : ℝ) * (4 * (m : ℝ) - 2) -
          (3 * (4 * (m : ℝ) - 2)) / (4 * (2 * (m : ℝ) - 1)) := by ring
    rw [hsub]
    have hfrac : (3 * (4 * (m : ℝ) - 2)) / (4 * (2 * (m : ℝ) - 1)) = 3 / 2 := by
      rw [div_eq_iff (by positivity)]
      ring
    rw [hfrac]; ring
  rw [hident] at hbm
  have hsmall : 3 / (4 * (2 * (m : ℝ) - 1)) < ε := by
    have h1 : 3 / (4 * ε) < 2 * (m : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < 4 * (2 * (m : ℝ) - 1) := by linarith
    rw [div_lt_iff₀ h2]
    have h3 := (div_lt_iff₀ (show (0 : ℝ) < 4 * ε by linarith)).mp h1
    linarith
  linarith

/-- Theorem 2 (Universal impossibility for all USP lotteries):
Every USP rule satisfying `E[SC(y, s)] ≤ C * OPT(s)` on all profiles has `C ≥ 5/4`. -/
theorem lower_bound {Ω : Type u} [MeasurableSpace Ω]
    (M : USPRule Ω) (C : ℝ) (hC : AchievesRatio M C) :
    (5 / 4 : ℝ) ≤ C := by
  apply lower_bound_of_ae_unanimous M C
  · intro q
    have hle : expectedSC M (fun _ => q) ≤ 0 := by
      have h := hC (fun _ => q)
      rwa [opt_const, mul_zero] at h
    have hge : 0 ≤ expectedSC M (fun _ => q) :=
      integral_nonneg fun ω => sc_nonneg _ _
    have heq0 : ∫ ω, SC (M.rule ω (fun _ => q)) (fun _ => q) ∂M.μ = 0 :=
      le_antisymm hle hge
    have hae0 : (fun ω => SC (M.rule ω (fun _ => q)) (fun _ => q)) =ᵐ[M.μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sc_nonneg _ _) (sc_integrable M _)).mp heq0
    exact hae0.mono fun ω hω => (sc_const_eq_zero_iff _ q).mp hω
  · intro m _
    exact ⟨hC (sStar m), hC (sDStar m)⟩

/-- Section 3 Remark: even if the ratio bound holds ONLY on positive-optimum profiles
(`OPT s > 0`), unanimity is forced almost surely and `C ≥ 5/4` still holds. -/
theorem lower_bound_pos_opt {Ω : Type u} [MeasurableSpace Ω]
    (M : USPRule Ω) (C : ℝ) (hC : AchievesRatioPos M C) :
    (5 / 4 : ℝ) ≤ C := by
  have hopt_sη : ∀ (q η : ℝ), 0 < η → η < 1 → OPT ![q, q, q, q + η] = η := by
    intro q η hη0 hη1
    have hmono : Monotone (![q, q, q, q + η] : Profile) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
    have hsort := sorted_eq_self_of_monotone hmono
    have hf2 : f2 ![q, q, q, q + η] = q := by rw [f2, hsort]; rfl
    have hf3 : f3 ![q, q, q, q + η] = q := by rw [f3, hsort]; rfl
    rw [opt_eq_min_f2_f3, hf2, hf3, min_self]
    simp only [SC, Fin.sum_univ_four, cost, vec4_0, vec4_1, vec4_2, vec4_3]
    rw [show |q - q| = 0 by simp,
        show |q + η - q| = η by rw [show q + η - q = η by ring, abs_of_nonneg (le_of_lt hη0)],
        min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        min_eq_right (le_of_lt hη1)]
    ring
  apply lower_bound_of_ae_unanimous M C
  · intro q
    have hnull_k : ∀ k : ℕ,
        M.μ {ω | 4 * (1 / ((k : ℝ) + 1)) ≤ SC (M.rule ω (fun _ => q)) (fun _ => q)} = 0 := by
      intro k
      set t : ℝ := 1 / ((k : ℝ) + 1)
      have ht_pos : 0 < t := by positivity
      set A : Set Ω := {ω | 4 * t ≤ SC (M.rule ω (fun _ => q)) (fun _ => q)}
      have hA_meas : MeasurableSet A := measurableSet_le measurable_const (M.meas (fun _ => q))
      have hreal_bound : ∀ n : ℕ, M.μ.real A * (3 * t) ≤ C * (1 / ((n : ℝ) + 2)) := by
        intro n
        set η : ℝ := 1 / ((n : ℝ) + 2)
        have hη0 : 0 < η := by positivity
        have hη1 : η < 1 := by
          dsimp [η]; rw [div_lt_one (by positivity)]; linarith
        set sη : Profile := ![q, q, q, q + η]
        have hopt : OPT sη = η := hopt_sη q η hη0 hη1
        have hpt : ∀ ω, A.indicator (fun _ => 3 * t) ω ≤ SC (M.rule ω sη) sη := by
          intro ω
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω]
            have ht_le : t ≤ cost (M.rule ω (fun _ => q)) q := by
              have hmem : 4 * t ≤ SC (M.rule ω (fun _ => q)) (fun _ => q) := hω
              rw [sc_const] at hmem; linarith
            have hsp := M.sp ω (fun _ => q) 3 (q + η)
            have hupd : Function.update (fun _ : Fin 4 => q) 3 (q + η) = sη := by
              ext i; fin_cases i <;> simp [sη]
            rw [hupd] at hsp
            have h3 : t ≤ cost (M.rule ω sη) q := ht_le.trans hsp
            have hsc_ge : 3 * cost (M.rule ω sη) q ≤ SC (M.rule ω sη) sη := by
              simp only [SC, Fin.sum_univ_four, sη, vec4_0, vec4_1, vec4_2, vec4_3]
              have h4 := cost_nonneg (M.rule ω sη) (q + η)
              linarith
            linarith
          · rw [Set.indicator_of_notMem hω]
            exact sc_nonneg _ _
        have hint := integral_mono ((integrable_const (3 * t)).indicator hA_meas)
          (sc_integrable M sη) hpt
        rw [integral_indicator_const (3 * t) hA_meas, smul_eq_mul] at hint
        have hC_sη := hC sη (by rw [hopt]; exact hη0)
        rw [hopt] at hC_sη
        exact hint.trans hC_sη
      have hreal_zero : M.μ.real A = 0 := by
        by_contra hne
        have hpos : 0 < M.μ.real A := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
        have h3t_pos : 0 < M.μ.real A * (3 * t) := by positivity
        rcases le_or_gt C 0 with hC0 | hC0
        · have hb := hreal_bound 0
          have : C * (1 / ((0 : ℝ) + 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 (by positivity)
          linarith
        · obtain ⟨N, hN⟩ := exists_nat_gt (C / (M.μ.real A * (3 * t)))
          have hb := hreal_bound N
          have hden : (0 : ℝ) < (N : ℝ) + 2 := by positivity
          have hlt : C * (1 / ((N : ℝ) + 2)) < M.μ.real A * (3 * t) := by
            rw [mul_one_div, div_lt_iff₀ hden]
            have h1 := (div_lt_iff₀ h3t_pos).mp hN
            nlinarith
          linarith
      exact (ENNReal.toReal_eq_zero_iff (M.μ A)).mp hreal_zero |>.resolve_right (measure_ne_top M.μ A)
    have hpos_null : M.μ {ω | 0 < SC (M.rule ω (fun _ => q)) (fun _ => q)} = 0 := by
      refine measure_mono_null ?_ (measure_iUnion_null hnull_k)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      obtain ⟨k, hk⟩ := exists_nat_gt (4 / SC (M.rule ω (fun _ => q)) (fun _ => q))
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simp only [Set.mem_ofPred_eq]
      have h1 : 4 < SC (M.rule ω (fun _ => q)) (fun _ => q) * ((k : ℝ) + 1) := by
        have h2 := (div_lt_iff₀ hω).mp hk
        nlinarith
      have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [mul_one_div, div_le_iff₀ hden]
      linarith
    have hae_zero : ∀ᵐ ω ∂M.μ, SC (M.rule ω (fun _ => q)) (fun _ => q) = 0 := by
      rw [ae_iff]
      refine measure_mono_null ?_ hpos_null
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact lt_of_le_of_ne (sc_nonneg _ _) (Ne.symm hω)
    exact hae_zero.mono fun ω hω => (sc_const_eq_zero_iff _ q).mp hω
  · intro m hm
    obtain ⟨ha_ge, _, _, _, _, _, _⟩ := param_props hm
    have hpos1 : 0 < OPT (sStar m) := by rw [opt_sStar hm]; linarith
    have hpos2 : 0 < OPT (sDStar m) := by rw [opt_sDStar hm]; linarith
    exact ⟨hC (sStar m) hpos1, hC (sDStar m) hpos2⟩

/-- Main Headline Theorem (FE-241): Exact infimum over ALL universally strategyproof
randomized rules is `5 / 4`. -/
theorem fe241_infimum :
    sInf {C : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (M : USPRule Ω), AchievesRatio M C} =
      (5 / 4 : ℝ) := by
  set S : Set ℝ :=
    {C : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (M : USPRule Ω), AchievesRatio M C}
  have hmem : (5 / 4 : ℝ) ∈ S := ⟨Coin.{u}, inferInstance, muStar.{u}, upper_bound.{u}.2.2.2⟩
  have hlb : ∀ C ∈ S, (5 / 4 : ℝ) ≤ C := by
    rintro C ⟨Ω, _, M, hM⟩
    exact lower_bound M C hM
  exact le_antisymm (csInf_le ⟨5 / 4, hlb⟩ hmem) (le_csInf ⟨5 / 4, hmem⟩ hlb)

/-- Exact infimum remains `5 / 4` even when restricting the ratio guarantee to
positive-optimum profiles (`OPT s > 0`). -/
theorem fe241_infimum_pos_opt :
    sInf {C : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (M : USPRule Ω), AchievesRatioPos M C} =
      (5 / 4 : ℝ) := by
  set S : Set ℝ :=
    {C : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (M : USPRule Ω), AchievesRatioPos M C}
  have hmem : (5 / 4 : ℝ) ∈ S :=
    ⟨Coin.{u}, inferInstance, muStar.{u}, fun s _ => upper_bound.{u}.2.2.2 s⟩
  have hlb : ∀ C ∈ S, (5 / 4 : ℝ) ≤ C := by
    rintro C ⟨Ω, _, M, hM⟩
    exact lower_bound_pos_opt M C hM
  exact le_antisymm (csInf_le ⟨5 / 4, hlb⟩ hmem) (le_csInf ⟨5 / 4, hmem⟩ hlb)

/-! ## Section 6: Deterministic Corollary (`3 / 2`) -/

/-- Deterministic lower bound: every deterministic SP rule achieving ratio `C` has `C ≥ 3/2`. -/
theorem det_lower_bound (f : Profile → ℝ) (C : ℝ) (hC : DetAchievesRatio f C) :
    (3 / 2 : ℝ) ≤ C := by
  obtain ⟨hf, hratio⟩ := hC
  have hun : ∀ q : ℝ, f (fun _ => q) = q := by
    intro q
    have hle : SC (f (fun _ => q)) (fun _ => q) ≤ 0 := by
      have h := hratio (fun _ => q)
      rwa [opt_const, mul_zero] at h
    exact (sc_const_eq_zero_iff _ q).mp (le_antisymm hle (sc_nonneg _ _))
  have hbound_m : ∀ m : ℕ, 4 ≤ m → (3 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1) ≤ C := by
    intro m hm
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm0
    have hmax := (det_two_profile_bound hm hf (fun j => hun _)).1
    have h1 := hratio (sStar m); rw [opt_sStar hm] at h1
    have h2 := hratio (sDStar m); rw [opt_sDStar hm] at h2
    have hle : 3 * paramA m ≤ C * (1 + paramA m) := hmax.trans (max_le h1 h2)
    have hden : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hden]
    have h3a : 3 * paramA m = (3 * (m : ℝ) - 3) / (m : ℝ) := by
      dsimp [paramA]; field_simp [hmne]
    have h1a : 1 + paramA m = (2 * (m : ℝ) - 1) / (m : ℝ) := by
      dsimp [paramA]; field_simp [hmne]; ring
    rw [h3a, h1a] at hle
    have hmul := (mul_le_mul_iff_left₀ hm0).mpr hle
    field_simp [hmne] at hmul
    linarith
  by_contra hlt
  push Not at hlt
  set ε := (3 / 2 : ℝ) - C with hε_def
  have hε : 0 < ε := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / (2 * ε))
  set m := max 4 (N + 1)
  have hm4 : 4 ≤ m := le_max_left _ _
  have hmN : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast le_max_right 4 (N + 1)
  have hbm := hbound_m m hm4
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hden : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hident : (3 * (m : ℝ) - 3) / (2 * (m : ℝ) - 1) =
      (3 / 2 : ℝ) - 3 / (2 * (2 * (m : ℝ) - 1)) := by
    rw [div_eq_iff (ne_of_gt hden)]
    have hsub : ((3 / 2 : ℝ) - 3 / (2 * (2 * (m : ℝ) - 1))) * (2 * (m : ℝ) - 1) =
        (3 / 2 : ℝ) * (2 * (m : ℝ) - 1) -
          (3 * (2 * (m : ℝ) - 1)) / (2 * (2 * (m : ℝ) - 1)) := by ring
    rw [hsub]
    have hfrac : (3 * (2 * (m : ℝ) - 1)) / (2 * (2 * (m : ℝ) - 1)) = 3 / 2 := by
      rw [div_eq_iff (by positivity)]
      ring
    rw [hfrac]; ring
  rw [hident] at hbm
  have hsmall : 3 / (2 * (2 * (m : ℝ) - 1)) < ε := by
    have h1 : 3 / (2 * ε) < 2 * (m : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < 2 * (2 * (m : ℝ) - 1) := by linarith
    rw [div_lt_iff₀ h2]
    have h3 := (div_lt_iff₀ (show (0 : ℝ) < 2 * ε by linarith)).mp h1
    linarith
  linarith

/-- Deterministic exact infimum is `3 / 2`. -/
theorem det_infimum :
    sInf {C : ℝ | ∃ f : Profile → ℝ, DetAchievesRatio f C} = (3 / 2 : ℝ) := by
  set S : Set ℝ := {C : ℝ | ∃ f : Profile → ℝ, DetAchievesRatio f C}
  have hmem : (3 / 2 : ℝ) ∈ S := ⟨f2, det_upper_bound.1⟩
  have hlb : ∀ C ∈ S, (3 / 2 : ℝ) ≤ C := by
    rintro C ⟨f, hf⟩; exact det_lower_bound f C hf
  exact le_antisymm (csInf_le ⟨3 / 2, hlb⟩ hmem) (le_csInf ⟨3 / 2, hmem⟩ hlb)

end FE241

#print axioms FE241.upper_bound
#print axioms FE241.lower_bound
#print axioms FE241.fe241_infimum
#print axioms FE241.lower_bound_pos_opt
#print axioms FE241.fe241_infimum_pos_opt
#print axioms FE241.det_infimum
