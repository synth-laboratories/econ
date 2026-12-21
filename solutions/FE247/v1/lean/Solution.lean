
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace FE247

/-- Rewards and feasible posted payments have the same coordinate bounds. -/
structure Box (O : Type) where
  val : O → ℝ
  lo : ∀ j, 0 ≤ val j
  hi : ∀ j, val j ≤ 1

structure Law (O : Type) [Fintype O] where
  mass : O → ℝ
  nonneg : ∀ j, 0 ≤ mass j
  total : ∑ j, mass j = 1

namespace Law

variable {O : Type} [Fintype O]

def mean (q : Law O) (g : O → ℝ) : ℝ := ∑ j, q.mass j * g j

theorem mean_const (q : Law O) (x : ℝ) : q.mean (fun _ => x) = x := by
  unfold mean
  rw [← Finset.sum_mul, q.total, one_mul]

theorem mean_mono (q : Law O) {g g' : O → ℝ} (h : ∀ j, g j ≤ g' j) :
    q.mean g ≤ q.mean g' := by
  unfold mean
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (q.nonneg j)

theorem mean_sub (q : Law O) (g g' : O → ℝ) :
    q.mean (fun j => g j - g' j) = q.mean g - q.mean g' := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_box (q : Law O) (t : Box O) :
    0 ≤ q.mean t.val ∧ q.mean t.val ≤ 1 := by
  constructor
  · calc
      0 = q.mean (fun _ => 0) := (q.mean_const 0).symm
      _ ≤ q.mean t.val := q.mean_mono t.lo
  · calc
      q.mean t.val ≤ q.mean (fun _ => 1) := q.mean_mono t.hi
      _ = 1 := q.mean_const 1

end Law

structure Agent (O I : Type) [Fintype O] where
  law : I → Law O
  cost : I → ℝ
  cost_lo : ∀ i, 0 ≤ cost i
  cost_hi : ∀ i, cost i ≤ 1

namespace Agent

variable {O I : Type} [Fintype O]

def utility (A : Agent O I) (t : Box O) (i : I) : ℝ :=
  (A.law i).mean t.val - A.cost i

def payoff (A : Agent O I) (r t : Box O) (i : I) : ℝ :=
  (A.law i).mean (fun j => r.val j - t.val j)

theorem payoff_eq (A : Agent O I) (r t : Box O) (i : I) :
    A.payoff r t i = (A.law i).mean r.val - (A.law i).mean t.val :=
  (A.law i).mean_sub r.val t.val

theorem payoff_bounds (A : Agent O I) (r t : Box O) (i : I) :
    -1 ≤ A.payoff r t i ∧ A.payoff r t i ≤ 1 := by
  rw [payoff_eq]
  obtain ⟨hr, hr'⟩ := (A.law i).mean_box r
  obtain ⟨ht, ht'⟩ := (A.law i).mean_box t
  constructor <;> linarith

end Agent

/-- Here f is the failure payment, a the uniform success mean, and b the
    mean payment on the successes specified by the hidden signs. -/
def commonU (z f a : ℝ) : ℝ := f + z * (a - f) - z * (z - 1 / 2) / 2

def commonP (z f a : ℝ) : ℝ := z * (1 - a + f) - f

def specialU (b : ℝ) : ℝ := b - 5 / 16

def specialP (b : ℝ) : ℝ := 1 - b

theorem common_comparison (z f a : ℝ) :
    commonU z f a - commonU (1 / 2) f a =
      (z - 1 / 2) * (a - f - z / 2) := by
  unfold commonU
  ring

/-- Any common action that beats or ties the lower endpoint gives at most 1/2. -/
theorem common_cap {z f a : ℝ} (hz : 1 / 2 ≤ z) (hf : 0 ≤ f) (ha : 0 ≤ a)
    (hwin : commonU (1 / 2) f a ≤ commonU z f a) : commonP z f a ≤ 1 / 2 := by
  rcases hz.eq_or_lt with he | hl
  · rw [← he]
    unfold commonP
    linarith
  · have hprod : 0 ≤ (z - 1 / 2) * (a - f - z / 2) := by
      rw [← common_comparison]
      exact sub_nonneg.mpr hwin
    have hp : 0 ≤ a - f - z / 2 := by
      apply le_of_not_gt
      intro hneg
      exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg (sub_pos.mpr hl) hneg)
    have hz0 : 0 ≤ z := by linarith
    unfold commonP
    linarith only [hf, mul_nonneg hz0 hp, sq_nonneg (1 - z)]

theorem special_cap {f a b : ℝ} (hf : 0 ≤ f) (hab : b / 2 ≤ a)
    (hwin : commonU (1 / 2) f a ≤ specialU b) : specialP b ≤ 7 / 12 := by
  unfold commonU specialU at hwin
  unfold specialP
  linarith

/-- A necessary condition on any contract selecting the hidden action. -/
theorem special_separation {f a b : ℝ} (hwin : commonU 1 f a ≤ specialU b) :
    1 / 16 ≤ b - a := by
  unfold commonU specialU at hwin
  linarith

theorem small_payment {z a : ℝ} (hz : 1 / 2 ≤ z) (ha : a ≤ 1 / 4) :
    commonU z 0 a ≤ commonU (1 / 2) 0 a := by
  apply sub_nonpos.mp
  rw [common_comparison]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- Paying 5/12 on the hidden support dominates each common action under
    the stated utility and principal-payoff tie rule. -/
theorem optimal_probe {z : ℝ} (hz : 1 / 2 ≤ z) :
    commonU z 0 (5 / 24) ≤ specialU (5 / 12) ∧
    (commonU z 0 (5 / 24) = specialU (5 / 12) →
      commonP z 0 (5 / 24) < specialP (5 / 12)) := by
  have he : commonU (1 / 2) 0 (5 / 24) = specialU (5 / 12) := by
    norm_num [commonU, specialU]
  constructor
  · exact (small_payment hz (by norm_num : (5 : ℝ) / 24 ≤ 1 / 4)).trans he.le
  · intro ht
    have hc := common_cap hz (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 5 / 24)
      (he.trans ht.symm).le
    unfold specialP
    linarith

theorem common_strict {w z : ℝ} (hne : w ≠ z) :
    commonU w 0 (z - 1 / 4) < commonU z 0 (z - 1 / 4) := by
  have hs : 0 < (w - z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  unfold commonU
  linarith only [hs]

theorem uniform_excludes_special (x : ℝ) : specialU x < commonU 1 0 x := by
  unfold specialU commonU
  linarith

theorem special_strict {z : ℝ} (hz : 1 / 2 ≤ z) :
    commonU z 0 (7 / 32) < specialU (7 / 16) := by
  apply lt_of_le_of_lt (small_payment hz (by norm_num : (7 : ℝ) / 32 ≤ 1 / 4))
  norm_num [commonU, specialU]

end FE247


namespace FE247

/-- The three successive comparisons in the agent's choice rule.
    A larger rank comes earlier in the fixed final tie order. -/
structure Best {I : Type} (u v : I → ℝ) (p : I → ℕ) (i : I) : Prop where
  primary : ∀ j, u j ≤ u i
  secondary : ∀ j, u j = u i → v j ≤ v i
  tertiary : ∀ j, u j = u i → v j = v i → p j ≤ p i

theorem best_exists {I : Type} [Fintype I] [Nonempty I]
    (u v : I → ℝ) (p : I → ℕ) : ∃ i, Best u v p i := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  let s := Finset.univ.filter (fun j => u j = u a)
  have has : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image s v ⟨a, has⟩
  let w := s.filter (fun j => v j = v b)
  have hbw : b ∈ w := Finset.mem_filter.mpr ⟨hb, rfl⟩
  obtain ⟨c, hc, hr⟩ := Finset.exists_max_image w p ⟨b, hbw⟩
  have hcs : c ∈ s := (Finset.mem_filter.mp hc).1
  have hcu : u c = u a := (Finset.mem_filter.mp hcs).2
  have hcv : v c = v b := (Finset.mem_filter.mp hc).2
  refine ⟨c, ⟨?_, ?_, ?_⟩⟩
  · intro j
    rw [hcu]
    exact ha j (Finset.mem_univ _)
  · intro j hj
    rw [hcv]
    exact hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans hcu⟩)
  · intro j hj hk
    apply hr j
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hj.trans hcu⟩, hk.trans hcv⟩

theorem Best.unique {I : Type} {u v : I → ℝ} {p : I → ℕ} {i j : I}
    (a : Best u v p i) (b : Best u v p j) (hp : Function.Injective p) : i = j := by
  have hu := le_antisymm (b.primary i) (a.primary j)
  have hv := le_antisymm (b.secondary i hu) (a.secondary j hu.symm)
  exact hp (le_antisymm (b.tertiary i hu hv) (a.tertiary j hu.symm hv.symm))

def bestIndex {I : Type} [Fintype I] [Nonempty I]
    (u v : I → ℝ) (p : I → ℕ) : I := (best_exists u v p).choose

theorem bestIndex_spec {I : Type} [Fintype I] [Nonempty I]
    (u v : I → ℝ) (p : I → ℕ) : Best u v p (bestIndex u v p) :=
  (best_exists u v p).choose_spec

namespace Agent

variable {O I : Type} [Fintype O] [Fintype I] [Nonempty I]

def act (A : Agent O I) (ρ : I ↪ ℕ) (r t : Box O) : I :=
  bestIndex (A.utility t) (A.payoff r t) (fun i => ρ i)

theorem best_act (A : Agent O I) (ρ : I ↪ ℕ) (r t : Box O) :
    Best (A.utility t) (A.payoff r t) (fun i => ρ i) (A.act ρ r t) :=
  bestIndex_spec _ _ _

def U (A : Agent O I) (ρ : I ↪ ℕ) (r t : Box O) : ℝ :=
  A.payoff r t (A.act ρ r t)

def benchmark (A : Agent O I) (ρ : I ↪ ℕ) (r : Box O) : ℝ :=
  sSup (Set.range (A.U ρ r))

theorem U_bounds (A : Agent O I) (ρ : I ↪ ℕ) (r t : Box O) :
    -1 ≤ A.U ρ r t ∧ A.U ρ r t ≤ 1 :=
  A.payoff_bounds r t (A.act ρ r t)

theorem U_le_benchmark (A : Agent O I) (ρ : I ↪ ℕ) (r t : Box O) :
    A.U ρ r t ≤ A.benchmark ρ r := by
  have hb : BddAbove (Set.range (A.U ρ r)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (A.U_bounds ρ r w).2
  exact le_csSup hb ⟨t, rfl⟩

theorem benchmark_le (A : Agent O I) (ρ : I ↪ ℕ) (r : Box O) {x : ℝ}
    (h : ∀ t, A.U ρ r t ≤ x) : A.benchmark ρ r ≤ x := by
  unfold benchmark
  refine csSup_le ⟨A.U ρ r r, r, rfl⟩ ?_
  rintro _ ⟨t, rfl⟩
  exact h t

def StrictlyInducible (A : Agent O I) : Prop :=
  ∀ i, ∃ t : Box O, ∀ j, j ≠ i → A.utility t j < A.utility t i

end Agent

theorem dim_pos (d : ℕ) [NeZero d] : 0 < (d : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))

theorem dim_ne (d : ℕ) [NeZero d] : (d : ℝ) ≠ 0 := (dim_pos d).ne'

namespace Law

variable {O : Type} [Fintype O]

def mix (p q : Law O) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) : Law O where
  mass j := (1 - z) * p.mass j + z * q.mass j
  nonneg j := add_nonneg (mul_nonneg (sub_nonneg.mpr hz') (p.nonneg j))
    (mul_nonneg hz (q.nonneg j))
  total := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.total, q.total]
    ring

theorem mean_mix (p q : Law O) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (g : O → ℝ) :
    (mix p q z hz hz').mean g = (1 - z) * p.mean g + z * q.mean g := by
  simp only [mean, mix, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

variable [DecidableEq O]

def point (x : O) : Law O where
  mass j := if j = x then 1 else 0
  nonneg j := by split <;> norm_num
  total := by simp

theorem mean_point (x : O) (g : O → ℝ) : (point x).mean g = g x := by
  simp [mean, point, ite_mul]

/-- The pushforward of a uniform index, allowing repeated labels. -/
def along {d : ℕ} [NeZero d] (x : Fin d → O) : Law O where
  mass j := (d : ℝ)⁻¹ * ∑ i, (point (x i)).mass j
  nonneg j := mul_nonneg (inv_nonneg.mpr (dim_pos d).le)
    (Finset.sum_nonneg fun i _ => (point (x i)).nonneg j)
  total := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h : ∀ i, (∑ j, (point (x i)).mass j) = 1 := fun i => (point (x i)).total
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, inv_mul_cancel₀ (dim_ne d)]

theorem mean_along {d : ℕ} [NeZero d] (x : Fin d → O) (g : O → ℝ) :
    (along x).mean g = (d : ℝ)⁻¹ * ∑ i, g (x i) := by
  change (∑ j, ((d : ℝ)⁻¹ * ∑ i, (point (x i)).mass j) * g j) = _
  simp only [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (fun z : ℝ => (d : ℝ)⁻¹ * z) ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  exact mean_point (x i) g

end Law

namespace Hard

/-- None is the failure outcome. The remaining labels are paired successes. -/
abbrev Out (d : ℕ) := Option (Fin d × Bool)

/-- None is the hidden action. There are s+2 common actions. -/
abbrev Act (s : ℕ) := Option (Fin (s + 2))

abbrev Signs (d : ℕ) := Fin d → Bool

theorem outcome_card (d : ℕ) : Fintype.card (Out d) = 2 * d + 1 := by
  simp [Out, Nat.mul_comm]

theorem action_card (s : ℕ) : Fintype.card (Act s) = s + 3 := by
  simp [Act]

theorem sign_card (d : ℕ) : Fintype.card (Signs d) = 2 ^ d := by
  simp [Signs]

variable {d s : ℕ}

def grid (i : Fin (s + 2)) : ℝ :=
  1 / 2 + (i.val : ℝ) / (2 * ((s : ℝ) + 1))

theorem grid_bounds (i : Fin (s + 2)) : 1 / 2 ≤ grid i ∧ grid i ≤ 1 := by
  have hs : 0 < 2 * ((s : ℝ) + 1) := by positivity
  have hi : i.val ≤ s + 1 := Nat.le_of_lt_succ i.isLt
  have hi' : (i.val : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hi
  unfold grid
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hs.le)
  · have he : (i.val : ℝ) / (2 * ((s : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hs]
      linarith
    linarith

theorem grid_first (s : ℕ) : grid (0 : Fin (s + 2)) = 1 / 2 := by
  simp [grid]

theorem grid_last (s : ℕ) : grid (s := s) (Fin.last (s + 1)) = 1 := by
  have hd : 2 * ((s : ℝ) + 1) ≠ 0 := by positivity
  have he : ((s : ℝ) + 1) / (2 * ((s : ℝ) + 1)) = 1 / 2 := by
    apply mul_right_cancel₀ hd
    rw [div_mul_cancel₀ _ hd]
    ring
  change (1 : ℝ) / 2 + ((s + 1 : ℕ) : ℝ) / (2 * ((s : ℝ) + 1)) = 1
  rw [Nat.cast_add, Nat.cast_one, he]
  norm_num

theorem grid_injective (s : ℕ) : Function.Injective (grid (s := s)) := by
  intro i j h
  unfold grid at h
  have he := add_left_cancel h
  have hd : 2 * ((s : ℝ) + 1) ≠ 0 := by positivity
  have hij : (i.val : ℝ) = (j.val : ℝ) := by
    calc
      _ = (i.val : ℝ) / (2 * ((s : ℝ) + 1)) * (2 * ((s : ℝ) + 1)) :=
        (div_mul_cancel₀ _ hd).symm
      _ = _ := by rw [he, div_mul_cancel₀ _ hd]
  apply Fin.ext
  exact_mod_cast hij

def actionCost (i : Act s) : ℝ :=
  match i with
  | none => 5 / 16
  | some j => grid j * (grid j - 1 / 2) / 2

theorem cost_bounds (i : Act s) : 0 ≤ actionCost i ∧ actionCost i ≤ 1 := by
  cases i with
  | none => norm_num [actionCost]
  | some j =>
    obtain ⟨hl, hu⟩ := grid_bounds j
    have hz : 0 ≤ grid j := by linarith
    change 0 ≤ grid j * (grid j - 1 / 2) / 2 ∧ grid j * (grid j - 1 / 2) / 2 ≤ 1
    constructor
    · exact div_nonneg (mul_nonneg hz (sub_nonneg.mpr hl)) (by norm_num)
    · have hp := mul_le_mul_of_nonneg_left (show grid j - 1 / 2 ≤ 1 / 2 by linarith) hz
      linarith

def onSuccess (g : Fin d → Bool → ℝ) (h0 : ∀ i b, 0 ≤ g i b)
    (h1 : ∀ i b, g i b ≤ 1) : Box (Out d) where
  val o := match o with
    | none => 0
    | some x => g x.1 x.2
  lo o := by
    cases o with
    | none => exact le_rfl
    | some x => exact h0 x.1 x.2
  hi o := by
    cases o with
    | none => exact zero_le_one
    | some x => exact h1 x.1 x.2

def flat (d : ℕ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Box (Out d) :=
  onSuccess (fun _ _ => x) (fun _ _ => h0) (fun _ _ => h1)

def reward (d : ℕ) : Box (Out d) := flat d 1 zero_le_one le_rfl

def probe (σ : Signs d) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Box (Out d) :=
  onSuccess (fun i b => if b = σ i then x else 0)
    (by intro i b; split <;> linarith) (by intro i b; split <;> linarith)

def signed (b : Bool) (x : ℝ) : ℝ := if b then x else -x

def spread (t : Box (Out d)) (i : Fin d) : ℝ :=
  t.val (some (i, true)) - t.val (some (i, false))

theorem signed_bounds (σ : Signs d) (t : Box (Out d)) (i : Fin d) :
    -1 ≤ signed (σ i) (spread t i) ∧ signed (σ i) (spread t i) ≤ 1 := by
  have h0 := t.lo (some (i, false))
  have h1 := t.hi (some (i, false))
  have h2 := t.lo (some (i, true))
  have h3 := t.hi (some (i, true))
  unfold signed spread
  split <;> constructor <;> linarith

variable [NeZero d]

def support (σ : Signs d) : Law (Out d) :=
  Law.along (fun i => some (i, σ i))

def uniform (d : ℕ) [NeZero d] : Law (Out d) :=
  Law.mix (support (fun _ : Fin d => false)) (support (fun _ : Fin d => true))
    (1 / 2) (by norm_num) (by norm_num)

def a (t : Box (Out d)) : ℝ := (uniform d).mean t.val

def b (σ : Signs d) (t : Box (Out d)) : ℝ := (support σ).mean t.val

theorem a_eq (t : Box (Out d)) :
    a t = (b (fun _ => false) t + b (fun _ => true) t) / 2 := by
  unfold a uniform
  rw [Law.mean_mix]
  unfold b
  ring

theorem d_mul_b (σ : Signs d) (t : Box (Out d)) :
    (d : ℝ) * b σ t = ∑ i, t.val (some (i, σ i)) := by
  unfold b support
  rw [Law.mean_along, ← mul_assoc, mul_inv_cancel₀ (dim_ne d), one_mul]

theorem twice_d_mul_a (t : Box (Out d)) :
    2 * (d : ℝ) * a t = ∑ i, (t.val (some (i, false)) + t.val (some (i, true))) := by
  rw [a_eq, Finset.sum_add_distrib, ← d_mul_b (fun _ : Fin d => false) t,
    ← d_mul_b (fun _ : Fin d => true) t]
  ring

theorem half_b_le_a (σ : Signs d) (t : Box (Out d)) : b σ t / 2 ≤ a t := by
  have h : (d : ℝ) * b σ t ≤ 2 * (d : ℝ) * a t := by
    rw [d_mul_b, twice_d_mul_a]
    refine Finset.sum_le_sum ?_
    intro i _
    cases σ i with
    | false => exact le_add_of_nonneg_right (t.lo _)
    | true => exact le_add_of_nonneg_left (t.lo _)
  apply le_of_mul_le_mul_left _ (dim_pos d)
  linarith only [h]

theorem contrast (σ : Signs d) (t : Box (Out d)) :
    (∑ i, signed (σ i) (spread t i)) = 2 * (d : ℝ) * (b σ t - a t) := by
  calc
    _ = ∑ i, (2 * t.val (some (i, σ i)) -
        (t.val (some (i, false)) + t.val (some (i, true)))) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      cases σ i <;> simp [signed, spread] <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← d_mul_b σ t, ← twice_d_mul_a t]
      ring

theorem b_flat (σ : Signs d) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    b σ (flat d x h0 h1) = x := by
  apply mul_left_cancel₀ (dim_ne d)
  rw [d_mul_b]
  simp [flat, onSuccess, nsmul_eq_mul]

theorem a_flat (d : ℕ) [NeZero d] (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    a (flat d x h0 h1) = x := by
  rw [a_eq, b_flat, b_flat]
  ring

theorem b_probe (σ : Signs d) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    b σ (probe σ x h0 h1) = x := by
  apply mul_left_cancel₀ (dim_ne d)
  rw [d_mul_b]
  simp [probe, onSuccess, nsmul_eq_mul]

theorem a_probe (σ : Signs d) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    a (probe σ x h0 h1) = x / 2 := by
  have hd : 2 * (d : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (dim_ne d)
  apply mul_left_cancel₀ hd
  rw [twice_d_mul_a]
  have he : ∀ i : Fin d, (probe σ x h0 h1).val (some (i, false)) +
      (probe σ x h0 h1).val (some (i, true)) = x := by
    intro i
    cases hs : σ i <;> simp [probe, onSuccess, hs]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

def commonLaw (d : ℕ) [NeZero d] (i : Fin (s + 2)) : Law (Out d) :=
  Law.mix (Law.point none) (uniform d) (grid i)
    (by linarith [(grid_bounds i).1]) (grid_bounds i).2

def family (s : ℕ) (σ : Signs d) : Agent (Out d) (Act s) where
  law i := match i with
    | none => support σ
    | some j => commonLaw d j
  cost := actionCost
  cost_lo i := (cost_bounds i).1
  cost_hi i := (cost_bounds i).2

theorem mean_common (t : Box (Out d)) (i : Fin (s + 2)) :
    (commonLaw d i).mean t.val = (1 - grid i) * t.val none + grid i * a t := by
  simp only [commonLaw, Law.mean_mix, Law.mean_point, a]

theorem utility_common (σ : Signs d) (t : Box (Out d)) (i : Fin (s + 2)) :
    (family s σ).utility t (some i) = commonU (grid i) (t.val none) (a t) := by
  change (commonLaw d i).mean t.val - grid i * (grid i - 1 / 2) / 2 = _
  rw [mean_common]
  unfold commonU
  ring

theorem utility_special (σ : Signs d) (t : Box (Out d)) :
    (family s σ).utility t none = specialU (b σ t) := rfl

theorem payoff_common (σ : Signs d) (t : Box (Out d)) (i : Fin (s + 2)) :
    (family s σ).payoff (reward d) t (some i) = commonP (grid i) (t.val none) (a t) := by
  rw [Agent.payoff_eq]
  change (commonLaw d i).mean (reward d).val - (commonLaw d i).mean t.val = _
  have hr : (reward d).val none = 0 := rfl
  have ha : a (reward d) = 1 := a_flat d 1 zero_le_one le_rfl
  rw [mean_common, mean_common, hr, ha]
  unfold commonP
  ring

theorem payoff_special (σ : Signs d) (t : Box (Out d)) :
    (family s σ).payoff (reward d) t none = specialP (b σ t) := by
  rw [Agent.payoff_eq]
  change b σ (reward d) - b σ t = specialP (b σ t)
  simp only [reward, b_flat, specialP]

theorem cap_common (ρ : Act s ↪ ℕ) (σ : Signs d) (t : Box (Out d))
    {i : Fin (s + 2)} (h : (family s σ).act ρ (reward d) t = some i) :
    (family s σ).U ρ (reward d) t ≤ 1 / 2 := by
  have hw := ((family s σ).best_act ρ (reward d) t).primary (some 0)
  rw [h, utility_common, utility_common, grid_first] at hw
  rw [Agent.U, h, payoff_common]
  exact common_cap (grid_bounds i).1 (t.lo none) ((uniform d).mean_box t).1 hw

theorem payoff_upper (ρ : Act s ↪ ℕ) (σ : Signs d) (t : Box (Out d)) :
    (family s σ).U ρ (reward d) t ≤ 7 / 12 := by
  cases he : (family s σ).act ρ (reward d) t with
  | none =>
    have hw := ((family s σ).best_act ρ (reward d) t).primary (some 0)
    rw [he, utility_common, grid_first, utility_special] at hw
    rw [Agent.U, he, payoff_special]
    exact special_cap (t.lo none) (half_b_le_a σ t) hw
  | some i => exact (cap_common ρ σ t he).trans (by norm_num)

/-- The favorable tie rule is used here, including at the exact optimal price. -/
theorem optimal_contract (ρ : Act s ↪ ℕ) (σ : Signs d) :
    (family s σ).U ρ (reward d) (probe σ (5 / 12) (by norm_num) (by norm_num)) =
      7 / 12 := by
  let t := probe σ (5 / 12) (by norm_num) (by norm_num)
  have hf : t.val none = 0 := rfl
  have ha : a t = 5 / 24 := by
    unfold t
    rw [a_probe]
    norm_num
  have hb : b σ t = 5 / 12 := b_probe σ _ _ _
  have hw : (family s σ).act ρ (reward d) t = none := by
    cases he : (family s σ).act ρ (reward d) t with
    | none => rfl
    | some i =>
      have h := (family s σ).best_act ρ (reward d) t
      have hu := h.primary none
      have hp := h.secondary none
      simp only [he, utility_special, utility_common, payoff_special, payoff_common,
        hf, ha, hb] at hu hp
      obtain ⟨hle, hlt⟩ := optimal_probe (grid_bounds i).1
      have heq := le_antisymm hle hu
      exact (not_le_of_gt (hlt heq) (hp heq.symm)).elim
  change (family s σ).U ρ (reward d) t = _
  rw [Agent.U, hw, payoff_special, hb]
  norm_num [specialP]

theorem benchmark_eq (ρ : Act s ↪ ℕ) (σ : Signs d) :
    (family s σ).benchmark ρ (reward d) = 7 / 12 := by
  apply le_antisymm
  · exact (family s σ).benchmark_le ρ (reward d) (payoff_upper ρ σ)
  · rw [← optimal_contract ρ σ]
    exact (family s σ).U_le_benchmark _ _ _

theorem gap_if_miss (ρ : Act s ↪ ℕ) (σ : Signs d) (t : Box (Out d))
    (h : (family s σ).act ρ (reward d) t ≠ none) :
    1 / 12 ≤ (family s σ).benchmark ρ (reward d) - (family s σ).U ρ (reward d) t := by
  have hu : (family s σ).U ρ (reward d) t ≤ 1 / 2 := by
    cases he : (family s σ).act ρ (reward d) t with
    | none => exact (h he).elim
    | some i => exact cap_common ρ σ t he
  rw [benchmark_eq]
  linarith

/-- All the actions of each instance can be induced strictly. -/
theorem strictly_inducible (s : ℕ) (σ : Signs d) : (family s σ).StrictlyInducible := by
  intro i
  cases i with
  | none =>
    let t := probe σ (7 / 16) (by norm_num) (by norm_num)
    have hf : t.val none = 0 := rfl
    have ha : a t = 7 / 32 := by
      unfold t
      rw [a_probe]
      norm_num
    have hb : b σ t = 7 / 16 := b_probe σ _ _ _
    refine ⟨t, ?_⟩
    intro j hj
    cases j with
    | none => exact (hj rfl).elim
    | some j =>
      rw [utility_common, utility_special, hf, ha, hb]
      exact special_strict (grid_bounds j).1
  | some i =>
    have h0 : 0 ≤ grid i - 1 / 4 := by linarith [(grid_bounds i).1]
    have h1 : grid i - 1 / 4 ≤ 1 := by linarith [(grid_bounds i).2]
    let t := flat d (grid i - 1 / 4) h0 h1
    have hf : t.val none = 0 := rfl
    have ha : a t = grid i - 1 / 4 := a_flat d _ h0 h1
    have hb : b σ t = grid i - 1 / 4 := b_flat σ _ h0 h1
    refine ⟨t, ?_⟩
    intro j hj
    cases j with
    | none =>
      rw [utility_special, utility_common, hf, ha, hb]
      apply lt_of_lt_of_le (uniform_excludes_special _)
      by_cases he : (1 : ℝ) = grid i
      · rw [he]
      · exact (common_strict he).le
    | some j =>
      rw [utility_common, utility_common, hf, ha]
      apply common_strict
      intro he
      exact hj (congrArg some (grid_injective s he))

/-- The reference action is computed using the common actions only.
    Its definition does not mention the hidden signs. -/
def reference (ρ : Act s ↪ ℕ) (t : Box (Out d)) : Fin (s + 2) :=
  bestIndex (fun i => commonU (grid i) (t.val none) (a t))
    (fun i => commonP (grid i) (t.val none) (a t)) (fun i => ρ (some i))

theorem reference_if_miss (ρ : Act s ↪ ℕ) (σ : Signs d) (t : Box (Out d))
    (h : (family s σ).act ρ (reward d) t ≠ none) :
    (family s σ).act ρ (reward d) t = some (reference ρ t) := by
  cases he : (family s σ).act ρ (reward d) t with
  | none => exact (h he).elim
  | some i =>
    have hw := (family s σ).best_act ρ (reward d) t
    rw [he] at hw
    have hc : Best (fun j : Fin (s + 2) => commonU (grid j) (t.val none) (a t))
        (fun j => commonP (grid j) (t.val none) (a t)) (fun j => ρ (some j)) i := by
      constructor
      · intro j
        simpa only [utility_common] using hw.primary (some j)
      · intro j
        simpa only [utility_common, payoff_common] using hw.secondary (some j)
      · intro j
        simpa only [utility_common, payoff_common] using hw.tertiary (some j)
    apply congrArg some
    unfold reference
    exact hc.unique (bestIndex_spec _ _ _) (fun j k e => Option.some.inj (ρ.injective e))

theorem law_if_miss (ρ : Act s ↪ ℕ) (σ : Signs d) (t : Box (Out d))
    (h : (family s σ).act ρ (reward d) t ≠ none) :
    (family s σ).law ((family s σ).act ρ (reward d) t) = commonLaw d (reference ρ t) := by
  rw [reference_if_miss ρ σ t h]
  rfl

/-- A hit requires a large signed deviation, independently of all other actions. -/
theorem threshold (ρ : Act s ↪ ℕ) (σ : Signs d) (t : Box (Out d))
    (h : (family s σ).act ρ (reward d) t = none) :
    (d : ℝ) / 8 ≤ ∑ i, signed (σ i) (spread t i) := by
  have hw := ((family s σ).best_act ρ (reward d) t).primary (some (Fin.last (s + 1)))
  rw [h, utility_common, grid_last, utility_special] at hw
  have hs := special_separation hw
  rw [contrast]
  linarith only [mul_le_mul_of_nonneg_left hs (dim_pos d).le]

def hit (ρ : Act s ↪ ℕ) (σ : Signs d) (t : Box (Out d)) : ℝ :=
  if (family s σ).act ρ (reward d) t = none then 1 else 0

theorem hit_nonneg (ρ : Act s ↪ ℕ) (σ : Signs d) (t : Box (Out d)) :
    0 ≤ hit ρ σ t := by
  unfold hit
  split <;> norm_num

end Hard

namespace Tail

/-- Squaring an affine exponential majorant doubles the exponent.
    The error term is controlled uniformly on the specified interval. -/
theorem exp_double {y c M C : ℝ} (h : Real.exp y ≤ 1 + y + c)
    (hl : -M ≤ y) (hu : y ≤ M) (hc : 0 ≤ c)
    (he : 2 * c + (M + c) ^ 2 ≤ C) : Real.exp (2 * y) ≤ 1 + 2 * y + C := by
  have hs := pow_le_pow_left₀ (Real.exp_pos y).le h 2
  have hp := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ M + y + 2 * c by linarith)
  have hq : (y + c) ^ 2 ≤ (M + c) ^ 2 := by linarith only [hp]
  rw [two_mul, Real.exp_add]
  linarith only [hs, hq, he]

/-- An elementary rational majorant sufficient for the dimension 256h. -/
theorem exp_affine {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    Real.exp (x / 8) ≤ 101 / 100 + x / 8 := by
  have hq := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + x by linarith)
  have he : Real.exp (x / 64) * (1 - x / 64) ≤ 1 := by
    calc
      _ ≤ Real.exp (x / 64) * Real.exp (-(x / 64)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith only [Real.add_one_le_exp (-(x / 64))]
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h0 : Real.exp (x / 64) ≤ 1 + x / 64 + 1 / 4000 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 - x / 64 by linarith)
    exact he.trans (by linarith only [hu, hq])
  have h1 := exp_double (M := 1 / 64) (C := 1 / 1300) h0
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  rw [show 2 * (x / 64) = x / 32 by ring] at h1
  have h2 := exp_double (M := 1 / 32) (C := 13 / 5000) h1
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  rw [show 2 * (x / 32) = x / 16 by ring] at h2
  have h3 := exp_double (M := 1 / 16) (C := 1 / 100) h2
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  rw [show 2 * (x / 16) = x / 8 by ring] at h3
  linarith only [h3]

theorem prod_exp {I : Type} (w : Finset I) (f : I → ℝ) :
    (∏ i ∈ w, Real.exp (f i)) = Real.exp (∑ i ∈ w, f i) := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Real.exp_add]

theorem prod_mono_nonneg {I : Type} (w : Finset I) (f g : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    (∏ i ∈ w, f i) ≤ ∏ i ∈ w, g i := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (h i) ih (Finset.prod_nonneg fun j _ => hf j)
      ((hf i).trans (h i))

theorem product_lower {d : ℕ} (y : Fin d → ℝ)
    (hy : ∀ i, -1 ≤ y i ∧ y i ≤ 1) (hs : (d : ℝ) / 8 ≤ ∑ i, y i) :
    (65 / 64 : ℝ) ^ d ≤ ∏ i, (101 / 100 + y i / 8) := by
  have he : (65 : ℝ) / 64 ≤ Real.exp (1 / 64) := by
    linarith only [Real.add_one_le_exp (1 / 64)]
  calc
    _ ≤ Real.exp (1 / 64) ^ d := pow_le_pow_left₀ (by norm_num) he d
    _ = ∏ _i : Fin d, Real.exp ((1 : ℝ) / 64) := by simp
    _ = Real.exp (∑ _i : Fin d, (1 : ℝ) / 64) := prod_exp _ _
    _ ≤ Real.exp (∑ i, y i / 8) := by
      apply Real.exp_le_exp.mpr
      have hdiv : (∑ i, y i / 8) = (∑ i, y i) / 8 := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdiv]
      linarith only [hs]
    _ = ∏ i, Real.exp (y i / 8) := (prod_exp _ _).symm
    _ ≤ _ := prod_mono_nonneg Finset.univ (fun i => Real.exp (y i / 8))
      (fun i => 101 / 100 + y i / 8) (fun i => (Real.exp_pos _).le)
      (fun i => exp_affine (hy i).1 (hy i).2)

theorem ratio {d h : ℕ} (hd : d = 256 * h) :
    ((2 : ℝ) ^ h) ^ 2 * (101 / 100) ^ d ≤ (65 / 64) ^ d := by
  have hb : (2 : ℝ) ^ 2 * (101 / 100) ^ 256 ≤ (65 / 64) ^ 256 := by
    norm_num
  have he : ((2 : ℝ) ^ h) ^ 2 = ((2 : ℝ) ^ 2) ^ h := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm h 2]
  rw [he, hd, pow_mul, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb h

end Tail

namespace Hard

variable {d s : ℕ}

def weight (x : Fin d → ℝ) (σ : Signs d) : ℝ :=
  ∏ i, (101 / 100 + signed (σ i) (x i) / 8)

/-- Summing over all sign functions factorizes into the two choices per pair. -/
theorem sum_weight (x : Fin d → ℝ) :
    (∑ σ : Signs d, weight x σ) = (Fintype.card (Signs d) : ℝ) * (101 / 100) ^ d := by
  let f : Fin d → Bool → ℝ := fun i e => 101 / 100 + signed e (x i) / 8
  have hf : ∀ i, (∑ e : Bool, f i e) = 2 * (101 / 100 : ℝ) := by
    intro i
    simp [f, signed]
    ring
  calc
    _ = ∏ i : Fin d, ∑ e : Bool, f i e := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [sign_card]
      simp only [hf]
      simp [mul_pow]

variable [NeZero d]

/-- For every real bounded contract, at most a 4⁻ʰ fraction of the hidden
    agents select the special action. No discretization of contracts is used. -/
theorem hit_bound {h : ℕ} (hd : d = 256 * h) (ρ : Act s ↪ ℕ) (t : Box (Out d)) :
    ((2 : ℝ) ^ h) ^ 2 * (∑ σ : Signs d, hit ρ σ t) ≤ (Fintype.card (Signs d) : ℝ) := by
  have hs : (65 / 64 : ℝ) ^ d * (∑ σ : Signs d, hit ρ σ t) ≤
      (Fintype.card (Signs d) : ℝ) * (101 / 100) ^ d := by
    rw [← sum_weight (spread t), Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro σ _
    unfold hit
    split
    · rename_i he
      rw [mul_one]
      exact Tail.product_lower (fun i => signed (σ i) (spread t i))
        (signed_bounds σ t) (threshold ρ σ t he)
    · rw [mul_zero]
      unfold weight
      refine Finset.prod_nonneg ?_
      intro i _
      linarith only [(signed_bounds σ t i).1]
  have hn : 0 ≤ ∑ σ : Signs d, hit ρ σ t :=
    Finset.sum_nonneg fun σ _ => hit_nonneg ρ σ t
  apply le_of_mul_le_mul_right _ (show 0 < (101 / 100 : ℝ) ^ d by positivity)
  calc
    _ = (((2 : ℝ) ^ h) ^ 2 * (101 / 100) ^ d) * (∑ σ : Signs d, hit ρ σ t) := by ring
    _ ≤ (65 / 64 : ℝ) ^ d * (∑ σ : Signs d, hit ρ σ t) :=
      mul_le_mul_of_nonneg_right (Tail.ratio hd) hn
    _ ≤ _ := hs

end Hard

end FE247



namespace FE247

open MeasureTheory

universe u

namespace Law

variable {O : Type} [Fintype O]

theorem mean_nonneg (q : Law O) (f : O → ℝ) (h : ∀ j, 0 ≤ f j) :
    0 ≤ q.mean f := by
  unfold mean
  exact Finset.sum_nonneg fun j _ => mul_nonneg (q.nonneg j) (h j)

theorem const_le_mean (q : Law O) (f : O → ℝ) {c : ℝ} (h : ∀ j, c ≤ f j) :
    c ≤ q.mean f := by
  calc
    c = q.mean (fun _ => c) := (q.mean_const c).symm
    _ ≤ _ := q.mean_mono h

theorem mean_le_const (q : Law O) (f : O → ℝ) {c : ℝ} (h : ∀ j, f j ≤ c) :
    q.mean f ≤ c := by
  calc
    _ ≤ q.mean (fun _ => c) := q.mean_mono h
    _ = c := q.mean_const c

theorem mean_add (q : Law O) (f g : O → ℝ) :
    q.mean (fun j => f j + g j) = q.mean f + q.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mul_mean (q : Law O) (c : ℝ) (f : O → ℝ) :
    c * q.mean f = q.mean (fun j => c * f j) := by
  unfold mean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

theorem sum_mean {S : Type} [Fintype S] (q : Law O) (f : S → O → ℝ) :
    (∑ i : S, q.mean (f i)) = q.mean (fun j => ∑ i : S, f i j) := by
  unfold mean
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

end Law

/-- Histories are stored most recent round first. Both the posted contract
    and the realized outcome are available. The selected action is hidden. -/
abbrev History (O : Type) := List (Box O × O)

/-- A strategy conditional on a complete realization of private randomness.
    Its input can contain an arbitrary finite history of past observations. -/
abbrev Plan (O : Type) := History O → Box O

namespace Agent

variable {O I : Type} [Fintype O] [Fintype I] [Nonempty I]

/-- Expected total earnings conditional on a private seed and initial history.
    Each continuation is averaged with a fresh draw from the selected law.
    The agent, rewards and final tie order remain fixed through the recursion. -/
def earn (A : Agent O I) (ρ : I ↪ ℕ) (r : Box O) (π : Plan O) :
    ℕ → History O → ℝ
  | 0, _ => 0
  | l + 1, w => A.U ρ r (π w) +
      (A.law (A.act ρ r (π w))).mean
        (fun j => earn A ρ r π l ((π w, j) :: w))

def loss (A : Agent O I) (ρ : I ↪ ℕ) (r : Box O) (π : Plan O)
    (l : ℕ) (w : History O) : ℝ :=
  (l : ℝ) * A.benchmark ρ r - A.earn ρ r π l w

theorem loss_zero (A : Agent O I) (ρ : I ↪ ℕ) (r : Box O) (π : Plan O)
    (w : History O) : A.loss ρ r π 0 w = 0 := by
  simp [loss, earn]

theorem loss_succ (A : Agent O I) (ρ : I ↪ ℕ) (r : Box O) (π : Plan O)
    (l : ℕ) (w : History O) :
    A.loss ρ r π (l + 1) w = A.benchmark ρ r - A.U ρ r (π w) +
      (A.law (A.act ρ r (π w))).mean
        (fun j => A.loss ρ r π l ((π w, j) :: w)) := by
  unfold loss
  rw [earn, Law.mean_sub, Law.mean_const, Nat.cast_succ]
  ring

theorem loss_nonneg (A : Agent O I) (ρ : I ↪ ℕ) (r : Box O) (π : Plan O)
    (l : ℕ) (w : History O) : 0 ≤ A.loss ρ r π l w := by
  induction l generalizing w with
  | zero => simp [loss_zero]
  | succ l ih =>
    rw [loss_succ]
    exact add_nonneg (sub_nonneg.mpr (A.U_le_benchmark ρ r (π w)))
      (Law.mean_nonneg _ _ (fun j => ih _))

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Expected regret, averaging the expected earnings of each deterministic
    plan over the policy's private randomness. -/
def regret (A : Agent O I) (ρ : I ↪ ℕ) (r : Box O) (μ : Measure Ω)
    (π : Ω → Plan O) (T : ℕ) : ℝ :=
  (T : ℝ) * A.benchmark ρ r - ∫ ω, A.earn ρ r (π ω) T [] ∂μ

theorem regret_eq_integral (A : Agent O I) (ρ : I ↪ ℕ) (r : Box O)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Plan O) (T : ℕ)
    (hi : Integrable (fun ω => A.earn ρ r (π ω) T []) μ) :
    A.regret ρ r μ π T = ∫ ω, A.loss ρ r (π ω) T [] ∂μ := by
  unfold regret loss
  rw [integral_sub (integrable_const _) hi]
  simp [integral_const]

end Agent

namespace Seed

variable {Ω : Type u} [MeasurableSpace Ω] {S : Type}

theorem finite_integral (μ : Measure Ω) (w : Finset S) (f : S → Ω → ℝ)
    (hi : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ w, f i ω) μ ∧
      (∫ ω, ∑ i ∈ w, f i ω ∂μ) = ∑ i ∈ w, ∫ ω, f i ω ∂μ := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w h ih =>
    simp only [Finset.sum_insert h]
    constructor
    · exact (hi i).add ih.1
    · rw [integral_add (hi i) ih.1, ih.2]

/-- The maximizing index is chosen after integrating over private randomness.
    It is a single index independent of the realized seed. -/
theorem exists_large_integral [Fintype S] [Nonempty S] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : S → Ω → ℝ) (c : ℝ)
    (hi : ∀ i, Integrable (f i) μ)
    (h : ∀ ω, (Fintype.card S : ℝ) * c ≤ ∑ i : S, f i ω) :
    ∃ i, c ≤ ∫ ω, f i ω ∂μ := by
  obtain ⟨hs, he⟩ := finite_integral μ Finset.univ f hi
  have hl : (Fintype.card S : ℝ) * c ≤ ∑ i : S, ∫ ω, f i ω ∂μ := by
    rw [← he]
    calc
      _ = ∫ _ω : Ω, (Fintype.card S : ℝ) * c ∂μ := by simp [integral_const]
      _ ≤ _ := integral_mono (integrable_const _) hs h
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset S)
    (fun j => ∫ ω, f j ω ∂μ) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have hm : (∑ j : S, ∫ ω, f j ω ∂μ) ≤ ∑ _j : S, ∫ ω, f i ω ∂μ :=
    Finset.sum_le_sum hmax
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hm
  exact le_of_mul_le_mul_left (hl.trans hm) (Nat.cast_pos.mpr Fintype.card_pos)

end Seed

/-- The lower bound holds for arbitrary private probability spaces and all
    plans for which the expected earnings on the indicated agents exist.
    The known horizon, rewards, dimensions and order may inform the plan.
    The quantified plan is shared across all hidden agents. -/
def Forces {O I : Type} [Fintype O] [Fintype I] [Nonempty I]
    (ρ : I ↪ ℕ) (r : Box O) (T : ℕ) (L : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Ω → Plan O),
    (∀ A : Agent O I, A.StrictlyInducible →
      Integrable (fun ω => A.earn ρ r (π ω) T []) μ) →
    ∃ A : Agent O I, A.StrictlyInducible ∧ L ≤ A.regret ρ r μ π T

namespace Hard

variable {d s : ℕ} [NeZero d]

/-- Expected number of hits along the reference process. This process always
    uses the common-action law, including after a reference hit. -/
def tally (ρ : Act s ↪ ℕ) (σ : Signs d) (π : Plan (Out d)) :
    ℕ → History (Out d) → ℝ
  | 0, _ => 0
  | l + 1, w => hit ρ σ (π w) +
      (commonLaw d (reference ρ (π w))).mean
        (fun j => tally ρ σ π l ((π w, j) :: w))

theorem tally_nonneg (ρ : Act s ↪ ℕ) (σ : Signs d) (π : Plan (Out d))
    (l : ℕ) (w : History (Out d)) : 0 ≤ tally ρ σ π l w := by
  induction l generalizing w with
  | zero => simp [tally]
  | succ l ih =>
    rw [tally]
    exact add_nonneg (hit_nonneg ρ σ (π w))
      (Law.mean_nonneg _ _ (fun j => ih _))

/-- A direct recursion comparing actual expected regret with the hit count.
    On a hit the bound follows from nonnegative actual regret. On a miss the
    next outcome has exactly the reference law, so induction applies. -/
theorem loss_plus_tally (ρ : Act s ↪ ℕ) (σ : Signs d) (π : Plan (Out d))
    (l : ℕ) (w : History (Out d)) :
    (l : ℝ) ≤ 12 * (family s σ).loss ρ (reward d) π l w +
      (l : ℝ) * tally ρ σ π l w := by
  induction l generalizing w with
  | zero => simp [Agent.loss_zero]
  | succ l ih =>
    let q := commonLaw d (reference ρ (π w))
    by_cases he : (family s σ).act ρ (reward d) (π w) = none
    · have hn : 1 ≤ tally ρ σ π (l + 1) w := by
        rw [tally, hit, ite_eq_left he]
        exact le_add_of_nonneg_right
          (q.mean_nonneg _ (fun j => tally_nonneg ρ σ π l _))
      have hnon := (family s σ).loss_nonneg ρ (reward d) π (l + 1) w
      calc
        _ = ((l + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((l + 1 : ℕ) : ℝ) * tally ρ σ π (l + 1) w :=
          mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by norm_num) hnon)
    · have hcont : (l : ℝ) ≤ q.mean (fun j =>
          12 * (family s σ).loss ρ (reward d) π l ((π w, j) :: w) +
            (l : ℝ) * tally ρ σ π l ((π w, j) :: w)) := by
        apply Law.const_le_mean
        intro j
        exact ih _
      rw [Law.mean_add, ← Law.mul_mean, ← Law.mul_mean] at hcont
      have hnon : 0 ≤ q.mean (fun j => tally ρ σ π l ((π w, j) :: w)) :=
        q.mean_nonneg _ (fun j => tally_nonneg ρ σ π l _)
      have hgap := gap_if_miss ρ σ (π w) he
      rw [Agent.loss_succ, law_if_miss ρ σ (π w) he, tally, hit, ite_eq_right he,
        zero_add, Nat.cast_succ]
      dsimp only [q] at hcont hnon
      linarith only [hcont, hnon, hgap]

/-- At every history the reference continuation law is independent of the
    sign vector. Hence the single-contract bound can be summed adaptively. -/
theorem tally_bound {h : ℕ} (hd : d = 256 * h) (ρ : Act s ↪ ℕ)
    (π : Plan (Out d)) (l : ℕ) (w : History (Out d)) :
    ((2 : ℝ) ^ h) ^ 2 * (∑ σ : Signs d, tally ρ σ π l w) ≤
      (l : ℝ) * (Fintype.card (Signs d) : ℝ) := by
  induction l generalizing w with
  | zero => simp [tally]
  | succ l ih =>
    have hle : ((2 : ℝ) ^ h) ^ 2 *
        (∑ σ : Signs d, (commonLaw d (reference ρ (π w))).mean
          (fun j => tally ρ σ π l ((π w, j) :: w))) ≤
        (l : ℝ) * (Fintype.card (Signs d) : ℝ) := by
      rw [Law.sum_mean, Law.mul_mean]
      apply Law.mean_le_const
      intro j
      exact ih _
    simp only [tally, Finset.sum_add_distrib, Nat.cast_succ]
    rw [mul_add]
    exact (add_le_add (hit_bound hd ρ (π w)) hle).trans (by apply le_of_eq; ring)

/-- The average deterministic regret is at least (T-1)/12. -/
theorem total_loss {h T : ℕ} (hd : d = 256 * h) (hT : T = 2 ^ h)
    (ρ : Act s ↪ ℕ) (π : Plan (Out d)) :
    (Fintype.card (Signs d) : ℝ) * (((T : ℝ) - 1) / 12) ≤
      ∑ σ : Signs d, (family s σ).loss ρ (reward d) π T [] := by
  have ht : 0 < (T : ℝ) := by rw [hT]; positivity
  have hc : (T : ℝ) * (∑ σ : Signs d, tally ρ σ π T []) ≤
      (Fintype.card (Signs d) : ℝ) := by
    apply le_of_mul_le_mul_left _ ht
    rw [← mul_assoc, ← sq]
    have hs := tally_bound hd ρ π T []
    have he : (T : ℝ) = (2 : ℝ) ^ h := by simp [hT]
    rw [← he] at hs
    exact hs
  have hsum : (∑ _σ : Signs d, (T : ℝ)) ≤
      ∑ σ : Signs d, (12 * (family s σ).loss ρ (reward d) π T [] +
        (T : ℝ) * tally ρ σ π T []) :=
    Finset.sum_le_sum fun σ _ => loss_plus_tally ρ σ π T []
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith only [hc, hsum]

/-- One fixed sign vector gives the lower bound against the randomized
    policy. The sign is independent of the private seed and all outcomes. -/
theorem fixed_sign {h T : ℕ} (hd : d = 256 * h) (hT : T = 2 ^ h)
    (ρ : Act s ↪ ℕ) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (π : Ω → Plan (Out d))
    (hi : ∀ σ : Signs d, Integrable (fun ω =>
      (family s σ).earn ρ (reward d) (π ω) T []) μ) :
    ∃ σ : Signs d, ((T : ℝ) - 1) / 12 ≤
      (family s σ).regret ρ (reward d) μ π T := by
  have hi' : ∀ σ : Signs d, Integrable (fun ω =>
      (family s σ).loss ρ (reward d) (π ω) T []) μ := by
    intro σ
    unfold Agent.loss
    exact (integrable_const ((T : ℝ) * (family s σ).benchmark ρ (reward d))).sub (hi σ)
  obtain ⟨σ, hσ⟩ := Seed.exists_large_integral μ
    (fun σ ω => (family s σ).loss ρ (reward d) (π ω) T [])
    (((T : ℝ) - 1) / 12) hi' (fun ω => total_loss hd hT ρ (π ω))
  refine ⟨σ, ?_⟩
  rw [(family s σ).regret_eq_integral ρ (reward d) μ π T (hi σ)]
  exact hσ

/-- The family works for every action count s+3 and every final tie order. -/
theorem lower_bound (s h : ℕ) (hh : 0 < h) (ρ : Act s ↪ ℕ) :
    Forces.{u} ρ (reward (256 * h)) (2 ^ h)
      ((((2 ^ h : ℕ) : ℝ) - 1) / 12) := by
  let : NeZero (256 * h) := ⟨(Nat.mul_pos (by norm_num) hh).ne'⟩
  intro Ω mΩ μ hμ π hi
  obtain ⟨σ, hσ⟩ := fixed_sign (d := 256 * h) (h := h) (T := 2 ^ h)
    rfl rfl ρ μ π (fun σ => hi (family s σ) (strictly_inducible s σ))
  exact ⟨family s σ, strictly_inducible s σ, hσ⟩

end Hard

/-- An arbitrary real polynomial in the two dimensions, evaluated on natural
    dimensions. The finite support contains pairs of monomial exponents. -/
def BivariatePolynomial (P : ℕ → ℕ → ℝ) : Prop :=
  ∃ (w : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
    ∀ m n : ℕ, P m n = ∑ e ∈ w, c e * (m : ℝ) ^ e.1 * (n : ℝ) ^ e.2

namespace Growth

def scale (m n : ℕ) : ℝ := 2 + (m : ℝ) + (n : ℝ)

/-- The logarithmic factor has a fixed nonnegative integer exponent.
    Any fixed nonnegative real power is bounded by such a power for log ≥ 1. -/
def rate (P : ℕ → ℕ → ℝ) (ε : ℝ) (L m n T : ℕ) : ℝ :=
  P m n * (T : ℝ) ^ (1 - ε) * Real.log (scale m n + (T : ℝ)) ^ L

theorem polynomial_upper {P : ℕ → ℕ → ℝ} (hp : BivariatePolynomial P) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ m n : ℕ, P m n ≤ C * scale m n ^ D := by
  obtain ⟨w, c, hw⟩ := hp
  let D := ∑ e ∈ w, (e.1 + e.2)
  refine ⟨∑ e ∈ w, |c e|, D, Finset.sum_nonneg (fun e _ => abs_nonneg _), ?_⟩
  intro m n
  rw [hw, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro e he
  have hd : e.1 + e.2 ≤ D := by
    exact Finset.single_le_sum (f := fun x : ℕ × ℕ => x.1 + x.2)
      (fun x _ => Nat.zero_le _) he
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hm : (m : ℝ) ≤ scale m n := by unfold scale; linarith only [hn0]
  have hn : (n : ℝ) ≤ scale m n := by unfold scale; linarith only [hm0]
  have hs : 1 ≤ scale m n := by unfold scale; linarith only [hm0, hn0]
  have hs0 := zero_le_one.trans hs
  calc
    _ = c e * ((m : ℝ) ^ e.1 * (n : ℝ) ^ e.2) := mul_assoc _ _ _
    _ ≤ |c e| * (scale m n ^ e.1 * scale m n ^ e.2) :=
      mul_le_mul (le_abs_self _)
        (mul_le_mul (pow_le_pow_left₀ hm0 hm _) (pow_le_pow_left₀ hn0 hn _)
          (pow_nonneg hn0 _) (pow_nonneg hs0 _))
        (mul_nonneg (pow_nonneg hm0 _) (pow_nonneg hn0 _)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hd) (abs_nonneg _)

theorem log_add_bound {a t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) :
    Real.log (a + t) ≤ a + Real.log t := by
  have ht' : 0 < t := by linarith
  have ha' : 0 < a + 1 := by linarith
  calc
    _ ≤ Real.log ((a + 1) * t) :=
      Real.log_le_log (by linarith) (by linarith only [mul_nonneg ha (sub_nonneg.mpr ht)])
    _ = Real.log (a + 1) + Real.log t := Real.log_mul ha'.ne' ht'.ne'
    _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos ha']

/-- A simultaneous polynomial bound for the dimensions and logarithm along
    the hard horizons, valid for all action counts up to the given power. -/
theorem scale_bounds {k h m n T : ℕ} (hh : 0 < h) (hm : m = 512 * h + 1)
    (hn : n ≤ m ^ k) (hT : T = 2 ^ h) :
    0 ≤ scale m n ∧
    scale m n ≤ (516 + (513 : ℝ) ^ k) * (h : ℝ) ^ (k + 1) ∧
    0 ≤ Real.log (scale m n + (T : ℝ)) ∧
    Real.log (scale m n + (T : ℝ)) ≤
      (516 + (513 : ℝ) ^ k) * (h : ℝ) ^ (k + 1) := by
  have hh' : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h from hh)
  have hp : (h : ℝ) ≤ (h : ℝ) ^ (k + 1) := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hh' (show 1 ≤ k + 1 from Nat.succ_pos k))
  have hpk : (h : ℝ) ^ k ≤ (h : ℝ) ^ (k + 1) :=
    pow_le_pow_right₀ hh' (Nat.le_succ k)
  have hm' : (m : ℝ) ≤ 513 * (h : ℝ) := by
    have he : (m : ℝ) = 512 * (h : ℝ) + 1 := by exact_mod_cast hm
    linarith only [he, hh']
  have hn' := (show (n : ℝ) ≤ (m : ℝ) ^ k by exact_mod_cast hn).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' k)
  rw [mul_pow] at hn'
  have hb : scale m n + (h : ℝ) ≤
      (516 + (513 : ℝ) ^ k) * (h : ℝ) ^ (k + 1) := by
    have hmn : (n : ℝ) ≤ (513 : ℝ) ^ k * (h : ℝ) ^ (k + 1) :=
      hn'.trans (mul_le_mul_of_nonneg_left hpk (by positivity))
    have hm2 : 2 + (m : ℝ) + (h : ℝ) ≤ 516 * (h : ℝ) ^ (k + 1) := by
      linarith only [hh', hm', hp]
    calc
      _ = (2 + (m : ℝ) + (h : ℝ)) + (n : ℝ) := by unfold scale; ring
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add hm2 hmn
  have hz : 0 ≤ scale m n := by unfold scale; positivity
  have ht0 : 0 < T := by rw [hT]; positivity
  have ht : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T from ht0)
  have hlog : Real.log (T : ℝ) ≤ (h : ℝ) := by
    have he : (T : ℝ) = (2 : ℝ) ^ h := by simp [hT]
    rw [he, Real.log_pow]
    have hl : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg h)
  refine ⟨hz, (le_add_of_nonneg_right (Nat.cast_nonneg h)).trans hb,
    Real.log_nonneg (by linarith only [hz, ht]), ?_⟩
  exact (log_add_bound hz ht).trans ((add_le_add le_rfl hlog).trans hb)

/-- An elementary exponential domination argument. Taking an extra power
    leaves a factor h whose size can be chosen by the Archimedean property. -/
theorem exponential_wins (C : ℝ) (D : ℕ) {ε : ℝ} (he : 0 < ε) (N : ℕ := 0) :
    ∃ h : ℕ, N < h ∧ C * (h : ℝ) ^ D <
      Real.exp (Real.log (((2 ^ h : ℕ) : ℝ)) * ε) := by
  let a : ℝ := Real.log 2 * ε / ((D : ℝ) + 1)
  have ha : 0 < a := by
    unfold a
    exact div_pos (mul_pos (Real.log_pos (by norm_num)) he) (by positivity)
  obtain ⟨h, hh⟩ := exists_nat_gt (max (N : ℝ) (C / a ^ (D + 1)))
  have hn' : (N : ℝ) < (h : ℝ) := (le_max_left _ _).trans_lt hh
  have hn : N < h := by exact_mod_cast hn'
  have hh0 : 0 < (h : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) hn'
  have hb : C < (h : ℝ) * a ^ (D + 1) :=
    (div_lt_iff₀ (by positivity : 0 < a ^ (D + 1))).mp ((le_max_right _ _).trans_lt hh)
  refine ⟨h, hn, ?_⟩
  have ha1 : a * ((D : ℝ) + 1) = Real.log 2 * ε := by
    unfold a
    exact div_mul_cancel₀ _ (by positivity)
  have hlog : Real.log (((2 ^ h : ℕ) : ℝ)) = (h : ℝ) * Real.log 2 := by
    rw [show ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h by simp, Real.log_pow]
  calc
    _ < ((h : ℝ) * a ^ (D + 1)) * (h : ℝ) ^ D :=
      mul_lt_mul_of_pos_right hb (by positivity)
    _ = (a * (h : ℝ)) ^ (D + 1) := by
      rw [mul_pow, pow_succ (h : ℝ) D]
      ring
    _ ≤ Real.exp (a * (h : ℝ)) ^ (D + 1) :=
      pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.add_one_le_exp (a * (h : ℝ))]) _
    _ = Real.exp (((D + 1 : ℕ) : ℝ) * (a * (h : ℝ))) := by
      simpa only [Finset.prod_const, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] using
        (Tail.prod_exp (Finset.univ : Finset (Fin (D + 1))) (fun _ => a * (h : ℝ)))
    _ = _ := by
      rw [hlog, Nat.cast_add, Nat.cast_one]
      apply congrArg Real.exp
      calc
        _ = (h : ℝ) * (a * ((D : ℝ) + 1)) := by ring
        _ = _ := by rw [ha1]; ring

/-- No proposed polynomial and fixed logarithmic power can reach the finite
    lower bound along all hard horizons. The same h works for every n ≤ m^k. -/
theorem rate_small (k : ℕ) (P : ℕ → ℕ → ℝ) (hp : BivariatePolynomial P)
    (ε : ℝ) (he : 0 < ε) (L : ℕ) (N : ℕ := 0) :
    ∃ h : ℕ, N < h ∧ ∀ m n T : ℕ, m = 512 * h + 1 → n ≤ m ^ k → T = 2 ^ h →
      rate P ε L m n T < ((T : ℝ) - 1) / 12 := by
  obtain ⟨C, D, hc, hp'⟩ := polynomial_upper hp
  let K : ℝ := 516 + (513 : ℝ) ^ k
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨h, hN, hpow⟩ := exponential_wins (24 * C * K ^ (D + L))
    ((k + 1) * (D + L)) he N
  have hh : 0 < h := lt_of_le_of_lt (Nat.zero_le N) hN
  refine ⟨h, hN, ?_⟩
  intro m n T hm hn hT
  obtain ⟨hs0, hs, hl0, hl⟩ := scale_bounds hh hm hn hT
  let x : ℝ := K * (h : ℝ) ^ (k + 1)
  have hx : 0 ≤ x := mul_nonneg hK (pow_nonneg (Nat.cast_nonneg _) _)
  have hc' : P m n ≤ C * x ^ D :=
    (hp' m n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs D) hc)
  have hpoly : P m n * Real.log (scale m n + (T : ℝ)) ^ L ≤ C * x ^ (D + L) := by
    calc
      _ ≤ (C * x ^ D) * x ^ L := mul_le_mul hc' (pow_le_pow_left₀ hl0 hl L)
        (pow_nonneg hl0 _) (mul_nonneg hc (pow_nonneg hx _))
      _ = _ := by rw [pow_add, mul_assoc]
  have hmid : 24 * (P m n * Real.log (scale m n + (T : ℝ)) ^ L) <
      Real.exp (Real.log (T : ℝ) * ε) := by
    calc
      _ ≤ 24 * (C * x ^ (D + L)) :=
        mul_le_mul_of_nonneg_left hpoly (by norm_num)
      _ = 24 * C * K ^ (D + L) * (h : ℝ) ^ ((k + 1) * (D + L)) := by
        unfold x
        rw [mul_pow, pow_mul]
        ring
      _ < _ := by rw [hT]; exact hpow
  have ht : (2 : ℝ) ≤ (T : ℝ) := by
    rw [show (T : ℝ) = (2 : ℝ) ^ h by simp [hT]]
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ h from hh))
  have ht' : 0 < (T : ℝ) := by linarith
  have hprod : Real.exp (Real.log (T : ℝ) * ε) * (T : ℝ) ^ (1 - ε) = (T : ℝ) := by
    rw [Real.rpow_def_of_pos ht', ← Real.exp_add,
      show Real.log (T : ℝ) * ε + Real.log (T : ℝ) * (1 - ε) = Real.log (T : ℝ) by ring,
      Real.exp_log ht']
  have hfin := mul_lt_mul_of_pos_right hmid (Real.rpow_pos_of_pos ht' (1 - ε))
  rw [hprod] at hfin
  unfold rate
  linarith only [hfin, ht]

end Growth

end FE247



namespace FE247

open MeasureTheory

universe v

/-- A policy is chosen for the public data before the hidden agent is chosen.
    Its private seed may have an arbitrary probability law. The two conditions
    on each agent require that its expected earnings exist and that its regret
    satisfies the proposed bound. -/
def Achievable {O I : Type} [Fintype O] [Fintype I] [Nonempty I]
    (ρ : I ↪ ℕ) (r : Box O) (T : ℕ) (B : ℝ) : Prop :=
  ∃ (Ω : Type v) (_m : MeasurableSpace Ω) (μ : Measure Ω) (π : Ω → Plan O),
    IsProbabilityMeasure μ ∧ ∀ A : Agent O I,
      Integrable (fun ω => A.earn ρ r (π ω) T []) μ ∧ A.regret ρ r μ π T ≤ B

theorem Forces.excludes {O I : Type} [Fintype O] [Fintype I] [Nonempty I]
    {ρ : I ↪ ℕ} {r : Box O} {T : ℕ} {L B : ℝ}
    (h : Forces.{v} ρ r T L) (hB : B < L) : ¬ Achievable.{v} ρ r T B := by
  rintro ⟨Ω, mΩ, μ, π, hμ, hi⟩
  obtain ⟨A, _, hA⟩ := @h Ω mΩ μ hμ π (fun A _ => (hi A).1)
  exact (not_le_of_gt hB) (hA.trans (hi A).2)

namespace Relabel

variable {O V I J : Type}

/-- Transport both rewards and posted payments along an outcome bijection. -/
def box (e : O ≃ V) (x : Box O) : Box V where
  val j := x.val (e.symm j)
  lo j := x.lo (e.symm j)
  hi j := x.hi (e.symm j)

theorem box_ext {x y : Box O} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x with
  | mk x hx hx' =>
    cases y with
    | mk y hy hy' =>
      have he : x = y := funext h
      cases he
      rfl

theorem back (e : O ≃ V) (x : Box O) : box e.symm (box e x) = x := by
  apply box_ext
  intro i
  simp [box]

theorem forward (e : O ≃ V) (x : Box V) : box e (box e.symm x) = x := by
  apply box_ext
  intro i
  simp [box]

def rank (f : I ≃ J) (ρ : J ↪ ℕ) : I ↪ ℕ where
  toFun i := ρ (f i)
  inj' := fun _ _ h => f.injective (ρ.injective h)

/-- A relabeled history retains the entire sequence of contracts and outcomes. -/
def transcript (e : O ≃ V) (w : History O) : History V :=
  w.map (fun p => (box e p.1, e p.2))

def pull (e : O ≃ V) (π : Plan V) : Plan O :=
  fun w => box e.symm (π (transcript e w))

theorem transcript_step (e : O ≃ V) (π : Plan V) (w : History O) (i : O) :
    transcript e ((pull e π w, i) :: w) =
      (π (transcript e w), e i) :: transcript e w := by
  change (box e (box e.symm (π (transcript e w))), e i) :: transcript e w = _
  rw [forward]

variable [Fintype O] [Fintype V]

def law (e : O ≃ V) (q : Law O) : Law V where
  mass j := q.mass (e.symm j)
  nonneg j := q.nonneg (e.symm j)
  total := (Equiv.sum_comp e.symm q.mass).trans q.total

theorem mean (e : O ≃ V) (q : Law O) (g : V → ℝ) :
    (law e q).mean g = q.mean (fun i => g (e i)) := by
  unfold Law.mean
  simpa only [law, Equiv.symm_apply_apply] using
    (Equiv.sum_comp e (fun j => (law e q).mass j * g j)).symm

def agent (e : O ≃ V) (f : I ≃ J) (A : Agent O I) : Agent V J where
  law j := law e (A.law (f.symm j))
  cost j := A.cost (f.symm j)
  cost_lo j := A.cost_lo (f.symm j)
  cost_hi j := A.cost_hi (f.symm j)

theorem action_law (e : O ≃ V) (f : I ≃ J) (A : Agent O I) (i : I) :
    (agent e f A).law (f i) = law e (A.law i) := by
  simp [agent]

theorem utility (e : O ≃ V) (f : I ≃ J) (A : Agent O I) (t : Box V) (i : I) :
    (agent e f A).utility t (f i) = A.utility (box e.symm t) i := by
  simp [Agent.utility, agent, mean, box]

theorem payoff (e : O ≃ V) (f : I ≃ J) (A : Agent O I) (r : Box O)
    (t : Box V) (i : I) :
    (agent e f A).payoff (box e r) t (f i) = A.payoff r (box e.symm t) i := by
  simp [Agent.payoff, agent, mean, box]

theorem inducible (e : O ≃ V) (f : I ≃ J) (A : Agent O I)
    (ha : A.StrictlyInducible) : (agent e f A).StrictlyInducible := by
  intro j
  obtain ⟨i, rfl⟩ := f.surjective j
  obtain ⟨t, ht⟩ := ha i
  refine ⟨box e t, ?_⟩
  intro j hj
  obtain ⟨k, rfl⟩ := f.surjective j
  rw [utility, utility, back]
  exact ht k (fun he => hj (congrArg f he))

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- All three comparisons, including the fixed final priority, are preserved. -/
theorem act (e : O ≃ V) (f : I ≃ J) (A : Agent O I) (ρ : J ↪ ℕ)
    (r : Box O) (t : Box V) :
    (agent e f A).act ρ (box e r) t = f (A.act (rank f ρ) r (box e.symm t)) := by
  have h := A.best_act (rank f ρ) r (box e.symm t)
  refine ((agent e f A).best_act ρ (box e r) t).unique ?_ ρ.injective
  constructor
  · intro j
    obtain ⟨i, rfl⟩ := f.surjective j
    rw [utility, utility]
    exact h.primary i
  · intro j
    obtain ⟨i, rfl⟩ := f.surjective j
    simp only [utility, payoff]
    exact h.secondary i
  · intro j
    obtain ⟨i, rfl⟩ := f.surjective j
    simp only [utility, payoff]
    exact h.tertiary i

theorem value (e : O ≃ V) (f : I ≃ J) (A : Agent O I) (ρ : J ↪ ℕ)
    (r : Box O) (t : Box V) :
    (agent e f A).U ρ (box e r) t = A.U (rank f ρ) r (box e.symm t) := by
  unfold Agent.U
  rw [act, payoff]

theorem benchmark (e : O ≃ V) (f : I ≃ J) (A : Agent O I) (ρ : J ↪ ℕ)
    (r : Box O) :
    (agent e f A).benchmark ρ (box e r) = A.benchmark (rank f ρ) r := by
  apply le_antisymm
  · apply Agent.benchmark_le
    intro t
    rw [value]
    exact A.U_le_benchmark _ _ _
  · apply Agent.benchmark_le
    intro t
    have h := (agent e f A).U_le_benchmark ρ (box e r) (box e t)
    rw [value, back] at h
    exact h

/-- Relabeling preserves earnings for every deterministic realization of the
    private seed, every horizon and every initial history. -/
theorem earn (e : O ≃ V) (f : I ≃ J) (A : Agent O I) (ρ : J ↪ ℕ)
    (r : Box O) (π : Plan V) (l : ℕ) (w : History O) :
    (agent e f A).earn ρ (box e r) π l (transcript e w) =
      A.earn (rank f ρ) r (pull e π) l w := by
  induction l generalizing w with
  | zero => simp [Agent.earn]
  | succ l ih =>
    rw [Agent.earn, Agent.earn, value, act, action_law, mean]
    refine congrArg (fun z : ℝ => A.U (rank f ρ) r (pull e π w) + z) ?_
    refine congrArg (A.law (A.act (rank f ρ) r (pull e π w))).mean ?_
    funext i
    have hi := ih ((pull e π w, i) :: w)
    rw [transcript_step] at hi
    exact hi

theorem forces (e : O ≃ V) (f : I ≃ J) (ρ : J ↪ ℕ) (r : Box O)
    {T : ℕ} {L : ℝ} (h : Forces.{v} (rank f ρ) r T L) :
    Forces.{v} ρ (box e r) T L := by
  intro Ω mΩ μ hμ π hi
  have hfun (A : Agent O I) :
      (fun ω => (agent e f A).earn ρ (box e r) (π ω) T []) =
      (fun ω => A.earn (rank f ρ) r (pull e (π ω)) T []) := by
    funext ω
    exact earn e f A ρ r (π ω) T []
  have hint : ∀ A : Agent O I, A.StrictlyInducible →
      Integrable (fun ω => A.earn (rank f ρ) r (pull e (π ω)) T []) μ := by
    intro A ha
    rw [← hfun A]
    exact hi _ (inducible e f A ha)
  obtain ⟨A, ha, hA⟩ := @h Ω mΩ μ hμ (fun ω => pull e (π ω)) hint
  refine ⟨agent e f A, inducible e f A ha, ?_⟩
  unfold Agent.regret
  rw [benchmark, hfun A]
  exact hA

end Relabel

namespace Hard

/-- The exact finite lower bound on the ordinary indexed outcome and action
    sets. The reward vector is common to all policies and all final orders. -/
theorem indexed_lower_bound {h n : ℕ} [NeZero n] (hh : 0 < h) (hn : 3 ≤ n) :
    ∃ r : Box (Fin (512 * h + 1)), ∀ ρ : Fin n ↪ ℕ,
      Forces.{v} ρ r (2 ^ h) ((((2 ^ h : ℕ) : ℝ) - 1) / 12) := by
  let s := n - 3
  have ho : Fintype.card (Out (256 * h)) = 512 * h + 1 := by
    rw [outcome_card]
    ring
  have hi : Fintype.card (Act s) = n := by
    rw [action_card]
    exact Nat.sub_add_cancel hn
  let e : Out (256 * h) ≃ Fin (512 * h + 1) := Fintype.equivFinOfCardEq ho
  let f : Act s ≃ Fin n := Fintype.equivFinOfCardEq hi
  refine ⟨Relabel.box e (reward (256 * h)), ?_⟩
  intro ρ
  exact Relabel.forces e f ρ (reward (256 * h))
    (lower_bound.{v} s h hh (Relabel.rank f ρ))

end Hard

namespace Growth

theorem horizon_large (h : ℕ) : h + 1 ≤ 2 ^ h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [pow_succ, mul_two]
    have h1 : 1 ≤ 2 ^ h := Nat.le_trans (Nat.succ_pos h) ih
    exact Nat.add_le_add ih h1

theorem horizon_fraction {h : ℕ} (hh : 0 < h) :
    ((2 ^ h : ℕ) : ℝ) / 24 ≤ (((2 ^ h : ℕ) : ℝ) - 1) / 12 := by
  have ht : 2 ≤ 2 ^ h :=
    Nat.le_trans (Nat.succ_le_succ (show 1 ≤ h from hh)) (horizon_large h)
  have ht' : (2 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast ht
  linarith only [ht']

/-- The final guarantee allows any fixed real logarithmic exponent. -/
def rateReal (P : ℕ → ℕ → ℝ) (ε L : ℝ) (m n T : ℕ) : ℝ :=
  P m n * (T : ℝ) ^ (1 - ε) * Real.log (scale m n + (T : ℝ)) ^ L

theorem one_le_log {m n T : ℕ} (hm : 2 ≤ m) :
    1 ≤ Real.log (scale m n + (T : ℝ)) := by
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hb
    linarith only [hb]
  have h4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [h2]
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
  refine h4.trans (Real.log_le_log (by norm_num) ?_)
  unfold scale
  linarith only [hm', hn, ht]

/-- The rate comparison holds beyond any prescribed uniform cutoff, including
    for polynomials with arbitrary real coefficients and real log powers. -/
theorem rateReal_small (k : ℕ) (P : ℕ → ℕ → ℝ) (hp : BivariatePolynomial P)
    (ε : ℝ) (he : 0 < ε) (L : ℝ) (N : ℕ) :
    ∃ h : ℕ, N < h ∧ ∀ m n T : ℕ, m = 512 * h + 1 → n ≤ m ^ k → T = 2 ^ h →
      rateReal P ε L m n T < ((T : ℝ) - 1) / 12 := by
  obtain ⟨a, ha⟩ := exists_nat_gt L
  obtain ⟨h, hh, hb⟩ := rate_small k P hp ε he a N
  refine ⟨h, hh, ?_⟩
  intro m n T hm hn hT
  have hh0 : 0 < h := lt_of_le_of_lt (Nat.zero_le N) hh
  have hm2 : 2 ≤ m := by
    rw [hm]
    exact Nat.succ_le_succ (Nat.mul_pos (by norm_num) hh0)
  have hlog := one_le_log (n := n) (T := T) hm2
  have hz : 0 ≤ Real.log (scale m n + (T : ℝ)) := zero_le_one.trans hlog
  by_cases hsign : 0 ≤ P m n
  · have ha' := Real.rpow_le_rpow_of_exponent_le hlog ha.le
    rw [Real.rpow_natCast] at ha'
    have hmul : 0 ≤ P m n * (T : ℝ) ^ (1 - ε) :=
      mul_nonneg hsign (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact (mul_le_mul_of_nonneg_left ha' hmul).trans_lt (hb m n T hm hn hT)
  · have hnon : rateReal P ε L m n T ≤ 0 := by
      unfold rateReal
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hsign).le
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg hz _)
    apply lt_of_le_of_lt hnon
    rw [hT]
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) / 24)
      (horizon_fraction hh0)

end Growth

/-- At these dimensions there is a single public reward vector for which
    every fixed final order admits no policy with the stated uniform bound. -/
def Obstruction (m n T : ℕ) (B : ℝ) : Prop :=
  ∃ (_hn : NeZero n) (r : Box (Fin m)), ∀ ρ : Fin n ↪ ℕ,
    ¬ Achievable.{v} ρ r T B

/-- One choice of m and T defeats the proposed rate simultaneously for
    every action count from three through the polynomial ceiling. -/
theorem hard_scales (k : ℕ) (hk : 0 < k) (P : ℕ → ℕ → ℝ)
    (hp : BivariatePolynomial P) (ε : ℝ) (he : 0 < ε) (L : ℝ) (N : ℕ) :
    ∃ m T : ℕ, 2 ≤ m ∧ 3 ≤ m ^ k ∧ 0 < T ∧ N ≤ T ∧
      ∀ n : ℕ, 3 ≤ n → n ≤ m ^ k →
        Obstruction.{v} m n T (Growth.rateReal P ε L m n T) := by
  obtain ⟨h, hN, hsmall⟩ := Growth.rateReal_small k P hp ε he L N
  have hh : 0 < h := lt_of_le_of_lt (Nat.zero_le N) hN
  let m := 512 * h + 1
  have hm : 3 ≤ m := by
    calc
      3 ≤ 512 * 1 + 1 := by norm_num
      _ ≤ m := Nat.add_le_add_right (Nat.mul_le_mul_left 512 (show 1 ≤ h from hh)) 1
  have hmk : 3 ≤ m ^ k := by
    have hm1 : 1 ≤ m := (show 1 ≤ 3 by norm_num).trans hm
    have hle : m ≤ m ^ k := by
      simpa only [pow_one] using (pow_le_pow_right₀ hm1 (show 1 ≤ k from hk))
    exact hm.trans hle
  have hlarge : h < 2 ^ h := Growth.horizon_large h
  refine ⟨m, 2 ^ h, (show 2 ≤ 3 by norm_num).trans hm, hmk,
    hh.trans hlarge, (hN.trans hlarge).le, ?_⟩
  intro n hn hn'
  let hn0 : NeZero n := ⟨(lt_of_lt_of_le (by norm_num : 0 < 3) hn).ne'⟩
  obtain ⟨r, hr⟩ := Hard.indexed_lower_bound.{v} hh hn
  refine ⟨hn0, r, ?_⟩
  intro ρ
  refine Forces.excludes.{v} (ρ := ρ) (r := r) (T := 2 ^ h) ?_
    (hsmall m n (2 ^ h) rfl hn' rfl)
  intro Ω mΩ μ hμ π hi
  exact @hr ρ Ω mΩ μ hμ π hi

/-- The same violation occurs at fixed n = 3 and at exactly n = m^k. -/
theorem both_counts (k : ℕ) (hk : 0 < k) (P : ℕ → ℕ → ℝ)
    (hp : BivariatePolynomial P) (ε : ℝ) (he : 0 < ε) (L : ℝ) (N : ℕ) :
    ∃ m T : ℕ, 2 ≤ m ∧ 3 ≤ m ^ k ∧ 0 < T ∧ N ≤ T ∧
      Obstruction.{v} m 3 T (Growth.rateReal P ε L m 3 T) ∧
      Obstruction.{v} m (m ^ k) T (Growth.rateReal P ε L m (m ^ k) T) := by
  obtain ⟨m, T, hm, hmk, ht, hN, hbad⟩ := hard_scales.{v} k hk P hp ε he L N
  exact ⟨m, T, hm, hmk, ht, hN, hbad 3 le_rfl hmk, hbad (m ^ k) hmk le_rfl⟩

/-- Any prescribed fixed ordering of the actions for each action count. -/
abbrev Orders := (n : ℕ) → Fin n ↪ ℕ

/-- The proposed uniform guarantee. The polynomial, saving exponent, log
    exponent and optional starting horizon are independent of all public
    data and hidden agents. For each public input a fresh randomized policy
    may be chosen, with unrestricted computation and private randomness. -/
def UniformGuarantee (k : ℕ) (ρ : Orders) : Prop :=
  ∃ (P : ℕ → ℕ → ℝ) (ε L : ℝ) (N : ℕ), BivariatePolynomial P ∧ 0 < ε ∧
    ∀ (m n T : ℕ) [NeZero n], 2 ≤ m → n ≤ m ^ k → 0 < T → N ≤ T →
      ∀ r : Box (Fin m),
        Achievable.{v} (ρ n) r T (Growth.rateReal P ε L m n T)

end FE247

/-- Negative resolution of FE-247 for every positive integer k and every
    fixed final tie order, even allowing a uniform asymptotic cutoff. -/
theorem resolution.{w} (k : ℕ) (hk : 0 < k) (ρ : FE247.Orders) :
    ¬ FE247.UniformGuarantee.{w} k ρ := by
  rintro ⟨P, ε, L, N, hp, he, hpol⟩
  obtain ⟨m, T, hm, _, ht, hN, _, hfull⟩ :=
    FE247.both_counts.{w} k hk P hp ε he L N
  obtain ⟨hn, r, hr⟩ := hfull
  exact hr (ρ (m ^ k)) (@hpol m (m ^ k) T hn hm le_rfl ht hN r)

#print axioms resolution

