
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Disclosure

/-- Guaranteed fraction of the payoff when using a tree with one leaf
    on the left at each internal node, with at most `k + 1` inputs. -/
noncomputable def combRate (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => a * (combRate a k + (1 - combRate a k) / ((k : ℝ) + 2))

/-- The comb already strictly improves the repeated two-point bound. -/
theorem combRate_spec {a : ℝ} (ha : 0 < a) (ha' : a < 1) (k : ℕ) :
    a ^ k ≤ combRate a k ∧ combRate a k ≤ 1 ∧
    (0 < k → combRate a k < 1) ∧ (2 ≤ k → a ^ k < combRate a k) := by
  induction k with
  | zero => simp [combRate]
  | succ k ih =>
    obtain ⟨hl, hu, hs, _⟩ := ih
    have hd : 0 < (k : ℝ) + 2 := by positivity
    have hk : 0 ≤ (k : ℝ) := by positivity
    have hd' : 1 ≤ (k : ℝ) + 2 := by linarith
    have hn : 0 ≤ 1 - combRate a k := sub_nonneg.mpr hu
    have hf : (1 - combRate a k) / ((k : ℝ) + 2) ≤ 1 - combRate a k :=
      (div_le_iff₀ hd).2 (le_mul_of_one_le_right hn hd')
    have hb : combRate a k + (1 - combRate a k) / ((k : ℝ) + 2) ≤ 1 := by
      linarith
    have ht : a * (combRate a k + (1 - combRate a k) / ((k : ℝ) + 2)) < 1 :=
      (mul_le_of_le_one_right ha.le hb).trans_lt ha'
    rw [pow_succ, mul_comm (a ^ k) a, combRate]
    refine ⟨mul_le_mul_of_nonneg_left
      (hl.trans (le_add_of_nonneg_right (div_nonneg hn hd.le))) ha.le,
      ht.le, fun _ => ht, ?_⟩
    intro hk2
    have hp : 0 < 1 - combRate a k := sub_pos.mpr (hs (by omega))
    exact mul_lt_mul_of_pos_left
      (hl.trans_lt (lt_add_of_pos_right _ (div_pos hp hd))) ha

/-- Choosing a largest weighted payoff as the first leaf suffices. -/
lemma combRate_step {a r t : ℝ} (ha : 0 < a) (ha' : a < 1) (k : ℕ)
    (h : r + t ≤ ((k : ℝ) + 2) * r) :
    combRate a (k + 1) * (r + t) ≤ a * (1 * r + combRate a k * t) := by
  have hu := (combRate_spec ha ha' k).2.1
  have hd : 0 < (k : ℝ) + 2 := by positivity
  have hg : (1 - combRate a k) / ((k : ℝ) + 2) * (r + t) ≤
      (1 - combRate a k) * r := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).2
    rw [mul_assoc, mul_comm r]
    exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)
  rw [combRate, mul_assoc a]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [add_mul]
  linarith

section Pooling

variable {E I J : Type*} [AddCommGroup E] [Module ℝ E]

/-- The local hypotheses needed to pool posteriors. The domain will be
    the probability simplex and the discount will be `1 / M`. -/
structure PoolRules (D : Set E) (u : E → ℝ) (f : I → E → ℝ) (a : ℝ) : Prop where
  domain_nonempty : D.Nonempty
  domain_convex : Convex ℝ D
  nonneg : ∀ x ∈ D, 0 ≤ u x
  cost : ∀ i, ConvexOn ℝ D (f i)
  pos : 0 < a
  lt_one : a < 1
  mix : ∀ ⦃x : E⦄, x ∈ D → ∀ ⦃y : E⦄, y ∈ D →
    ∀ ⦃r s : ℝ⦄, 0 ≤ r → 0 ≤ s → r + s = 1 →
      a * (r * u x + s * u y) ≤ u (r • x + s • y)

variable {D : Set E} {u : E → ℝ} {f : I → E → ℝ} {a : ℝ}

/-- Homogeneous two-point pooling. This includes children of zero mass. -/
lemma PoolRules.merge (H : PoolRules D u f a) {x y : E} (hx : x ∈ D) (hy : y ∈ D)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ z ∈ D, (r + s) • z = r • x + s • y ∧
      (∀ i, (r + s) * f i z ≤ r * f i x + s * f i y) ∧
      a * (r * u x + s * u y) ≤ (r + s) * u z := by
  rcases (add_nonneg hr hs).eq_or_lt with hz | hp
  · have er : r = 0 := by linarith
    have es : s = 0 := by linarith
    refine ⟨x, hx, ?_, ?_, ?_⟩ <;> simp [er, es]
  · have hr' := div_nonneg hr hp.le
    have hs' := div_nonneg hs hp.le
    have hm : r / (r + s) + s / (r + s) = 1 := by
      rw [← add_div, div_self hp.ne']
    have cancel (v : ℝ) : (r + s) * (v / (r + s)) = v := by
      have hn := hp.ne'
      field_simp
    have scale (v w : ℝ) :
        (r + s) * (r / (r + s) * v + s / (r + s) * w) = r * v + s * w := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, cancel, cancel]
    refine ⟨_, H.domain_convex hx hy hr' hs' hm, ?_, ?_, ?_⟩
    · rw [smul_add, smul_smul, smul_smul, cancel, cancel]
    · intro i
      have hc := (H.cost i).2 hx hy hr' hs' hm
      change f i _ ≤ r / (r + s) * f i x + s / (r + s) * f i y at hc
      exact (mul_le_mul_of_nonneg_left hc hp.le).trans_eq (scale _ _)
    · have hpay := mul_le_mul_of_nonneg_left (H.mix hx hy hr' hs' hm) hp.le
      rw [mul_left_comm (r + s) a, scale] at hpay
      exact hpay

/-- A pooled belief preserves the vector of unnormalized probabilities,
    weakly lowers every expected cost, and retains a fraction `b` of payoff. -/
def CanPool (D : Set E) (u : E → ℝ) (f : I → E → ℝ)
    (x : J → E) (w : J → ℝ) (s : Finset J) (b : ℝ) : Prop :=
  ∃ z ∈ D, (∑ j ∈ s, w j) • z = ∑ j ∈ s, w j • x j ∧
    (∀ i, (∑ j ∈ s, w j) * f i z ≤ ∑ j ∈ s, w j * f i (x j)) ∧
    b * (∑ j ∈ s, w j * u (x j)) ≤ (∑ j ∈ s, w j) * u z

variable {x : J → E} {w : J → ℝ} {s t : Finset J} {b c d : ℝ}

lemma CanPool.empty (hD : D.Nonempty) : CanPool D u f x w ∅ b := by
  obtain ⟨z, hz⟩ := hD
  refine ⟨z, hz, ?_, ?_, ?_⟩ <;> simp

lemma CanPool.singleton {j : J} (hx : x j ∈ D) : CanPool D u f x w {j} 1 := by
  refine ⟨x j, hx, ?_, ?_, ?_⟩ <;> simp

lemma CanPool.join [DecidableEq J] (H : PoolRules D u f a) (hd : Disjoint s t)
    (hw : ∀ j, 0 ≤ w j) (hL : CanPool D u f x w s b) (hR : CanPool D u f x w t c)
    (hval : d * ((∑ j ∈ s, w j * u (x j)) + ∑ j ∈ t, w j * u (x j)) ≤
      a * (b * (∑ j ∈ s, w j * u (x j)) + c * (∑ j ∈ t, w j * u (x j)))) :
    CanPool D u f x w (s ∪ t) d := by
  obtain ⟨p, hp, pe, pf, pu⟩ := hL
  obtain ⟨q, hq, qe, qf, qu⟩ := hR
  have hs : 0 ≤ ∑ j ∈ s, w j := Finset.sum_nonneg fun j _ => hw j
  have ht : 0 ≤ ∑ j ∈ t, w j := Finset.sum_nonneg fun j _ => hw j
  obtain ⟨z, hz, ze, zf, zu⟩ := H.merge hp hq hs ht
  refine ⟨z, hz, ?_, ?_, ?_⟩
  · rw [Finset.sum_union hd, Finset.sum_union hd, ze, pe, qe]
  · intro i
    rw [Finset.sum_union hd, Finset.sum_union hd]
    exact (zf i).trans (add_le_add (pf i) (qf i))
  · rw [Finset.sum_union hd, Finset.sum_union hd]
    exact hval.trans ((mul_le_mul_of_nonneg_left (add_le_add pu qu) H.pos.le).trans zu)

/-- A simultaneous pooling guarantee for arbitrary nonnegative masses.
    No constraint count or restriction on the state dimension is needed here. -/
theorem comb_pool (H : PoolRules D u f a) (hx : ∀ j, x j ∈ D) (hw : ∀ j, 0 ≤ w j)
    (k : ℕ) (s : Finset J) (hc : s.card ≤ k + 1) :
    CanPool D u f x w s (combRate a k) := by
  classical
  induction k generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact CanPool.empty H.domain_nonempty
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hc (Finset.card_pos.mpr hn))
      exact CanPool.singleton (hx j)
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact CanPool.empty H.domain_nonempty
    · obtain ⟨j, hj, hm⟩ := Finset.exists_max_image s (fun i => w i * u (x i)) hn
      have he : (s.erase j).card ≤ k + 1 := by
        rw [Finset.card_erase_of_mem hj]
        omega
      have hsum : w j * u (x j) + (∑ i ∈ s.erase j, w i * u (x i)) ≤
          ((k : ℝ) + 2) * (w j * u (x j)) := by
        rw [Finset.add_sum_erase s (fun i => w i * u (x i)) hj]
        calc
          _ ≤ ∑ _i ∈ s, w j * u (x j) := Finset.sum_le_sum hm
          _ = (s.card : ℝ) * (w j * u (x j)) := by simp [nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
            (mul_nonneg (hw j) (H.nonneg _ (hx j)))
      have hun : ({j} : Finset J) ∪ s.erase j = s := by
        ext i
        by_cases h : i = j <;> simp [h, hj]
      rw [← hun]
      refine CanPool.join H (s := {j}) (t := s.erase j) (by simp) hw
        (CanPool.singleton (hx j)) (ih _ he) ?_
      simp only [Finset.sum_singleton]
      exact combRate_step H.pos H.lt_one k hsum

end Pooling

end Disclosure


namespace Disclosure

section Sparse

variable {J V : Type*} [AddCommGroup V] [Module ℝ V]

/-- More than m+1 inputs give a signed perturbation preserving mass and
    every one of the m constraint moments. -/
lemma moment_direction {m : ℕ} (g : J → Fin m → ℝ) (s : Finset J)
    (hs : m + 1 < s.card) :
    ∃ d : J → ℝ, (∑ j ∈ s, d j) = 0 ∧ (∑ j ∈ s, d j • g j) = 0 ∧
      (∃ j ∈ s, 0 < d j) ∧ (∃ j ∈ s, d j < 0) := by
  classical
  let col : J → Option (Fin m) → ℝ := fun j i => i.elim 1 (g j)
  let v : ↥s → Option (Fin m) → ℝ := fun j => col j.val
  have hli : ¬ LinearIndependent ℝ v := by
    intro h
    have hb : s.card ≤ m + 1 := by
      simpa [Module.finrank_pi] using h.fintype_card_le_finrank
    exact hs.not_ge hb
  have hdep : ∃ r : ↥s → ℝ, (∑ j, r j • v j) = 0 ∧ ∃ j, r j ≠ 0 := by
    by_contra h
    apply hli
    refine Fintype.linearIndependent_iff.mpr ?_
    intro r hr j
    by_contra hj
    exact h ⟨r, hr, j, hj⟩
  obtain ⟨r, hr, i, hi⟩ := hdep
  let d : J → ℝ := fun j => if hj : j ∈ s then r ⟨j, hj⟩ else 0
  have hd : (∑ j ∈ s, d j • col j) = 0 := by
    rw [← Finset.sum_attach]
    change (∑ j : ↥s, d j.val • v j) = 0
    simpa [d] using hr
  have hn : d i.val ≠ 0 := by simpa [d] using hi
  have h0 : (∑ j ∈ s, d j) = 0 := by
    simpa [Finset.sum_apply, col, Option.elim] using congrFun hd none
  have hg : (∑ j ∈ s, d j • g j) = 0 := by
    funext k
    simpa [Finset.sum_apply, col, Option.elim] using congrFun hd (some k)
  refine ⟨d, h0, hg, ?_, ?_⟩
  · by_contra h
    have he : ∀ j ∈ s, d j ≤ 0 := fun j hj =>
      le_of_not_gt fun hp => h ⟨j, hj, hp⟩
    have hl : (∑ j ∈ s, d j) < ∑ _j ∈ s, (0 : ℝ) :=
      Finset.sum_lt_sum he ⟨i.val, i.property,
        lt_of_le_of_ne (he i.val i.property) hn⟩
    simp [h0] at hl
  · by_contra h
    have he : ∀ j ∈ s, 0 ≤ d j := fun j hj =>
      le_of_not_gt fun hp => h ⟨j, hj, hp⟩
    have hl : (∑ _j ∈ s, (0 : ℝ)) < ∑ j ∈ s, d j :=
      Finset.sum_lt_sum he ⟨i.val, i.property,
        lt_of_le_of_ne (he i.val i.property) hn.symm⟩
    simp [h0] at hl

/-- Move in a direction until the first positive mass reaches zero. -/
lemma vanishing_step {s : Finset J} {w d : J → ℝ}
    (hw : ∀ j ∈ s, 0 < w j) (hd : ∃ j ∈ s, 0 < d j) :
    ∃ t : ℝ, 0 < t ∧ (∀ j ∈ s, 0 ≤ w j - t * d j) ∧
      ∃ j ∈ s, w j - t * d j = 0 := by
  classical
  obtain ⟨i, hi, pi⟩ := hd
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image
    (s.filter (fun k => 0 < d k)) (fun k => w k / d k)
    ⟨i, Finset.mem_filter.mpr ⟨hi, pi⟩⟩
  obtain ⟨hj', hp⟩ := Finset.mem_filter.mp hj
  have ht := div_pos (hw j hj') hp
  refine ⟨w j / d j, ht, ?_, j, hj', ?_⟩
  · intro k hk
    apply sub_nonneg.mpr
    rcases le_or_gt (d k) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le h).trans (hw k hk).le
    · exact (le_div_iff₀ h).mp (hmin k (Finset.mem_filter.mpr ⟨hk, h⟩))
  · exact sub_eq_zero.mpr (div_mul_cancel₀ (w j) hp.ne').symm

lemma shifted_sum (s : Finset J) (w d : J → ℝ) (t : ℝ) (x : J → V) :
    (∑ j ∈ s, (w j - t * d j) • x j) =
      (∑ j ∈ s, w j • x j) - t • (∑ j ∈ s, d j • x j) := by
  simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]

lemma convex_between_shifts {C : Set V} (hC : Convex ℝ C)
    {x v : V} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hl : x - r • v ∈ C) (hu : x + t • v ∈ C) : x ∈ C := by
  have hp := add_pos ht hr
  have hs : t / (t + r) + r / (t + r) = 1 := by
    rw [← add_div, div_self hp.ne']
  have hc := hC hl hu (div_nonneg ht.le hp.le) (div_nonneg hr.le hp.le) hs
  have he : t / (t + r) * r = r / (t + r) * t := by ring
  have hc' : (t / (t + r)) • (x - r • v) + (r / (t + r)) • (x + t • v) = x := by
    rw [smul_sub, smul_add, smul_smul, smul_smul, he,
      add_comm ((r / (t + r)) • x), ← add_assoc, sub_add_cancel,
      ← add_smul, hs, one_smul]
  rw [hc'] at hc
  exact hc

/-- It suffices to establish membership of a convex target for probability
    vectors supported on at most m+1 inputs with the prescribed moments.
    The target can record both the prior and a guaranteed payoff. -/
theorem sparse_moments {m : ℕ} (g : J → Fin m → ℝ) (b : Fin m → ℝ)
    (y : J → V) {C : Set V} (hC : Convex ℝ C)
    (base : ∀ (s : Finset J) (w : J → ℝ), s.card ≤ m + 1 →
      (∀ j ∈ s, 0 ≤ w j) → (∑ j ∈ s, w j) = 1 →
      (∑ j ∈ s, w j • g j) = b → (∑ j ∈ s, w j • y j) ∈ C)
    (s : Finset J) (w : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (h1 : (∑ j ∈ s, w j) = 1) (hg : (∑ j ∈ s, w j • g j) = b) :
    (∑ j ∈ s, w j • y j) ∈ C := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hs : s.card ≤ m + 1
    · exact base s w hs hw h1 hg
    have remove (r : J → ℝ) (hr : ∀ j ∈ s, 0 ≤ r j)
        (hm : (∑ j ∈ s, r j) = 1) (hb : (∑ j ∈ s, r j • g j) = b)
        (hz : ∃ j ∈ s, r j = 0) : (∑ j ∈ s, r j • y j) ∈ C := by
      obtain ⟨j, hj, hj0⟩ := hz
      have em : (∑ i ∈ s.erase j, r i) = ∑ i ∈ s, r i := by
        simpa only [hj0, zero_add] using Finset.add_sum_erase s r hj
      have eb : (∑ i ∈ s.erase j, r i • g i) = ∑ i ∈ s, r i • g i := by
        simpa only [hj0, zero_smul, zero_add] using
          Finset.add_sum_erase s (fun i => r i • g i) hj
      have ey : (∑ i ∈ s.erase j, r i • y i) = ∑ i ∈ s, r i • y i := by
        simpa only [hj0, zero_smul, zero_add] using
          Finset.add_sum_erase s (fun i => r i • y i) hj
      rw [← ey]
      exact ih (s.erase j) (Finset.erase_ssubset hj) r
        (fun i hi => hr i (Finset.mem_of_mem_erase hi)) (em.trans hm) (eb.trans hb)
    by_cases hz : ∃ j ∈ s, w j = 0
    · exact remove w hw h1 hg hz
    have hp : ∀ j ∈ s, 0 < w j := fun j hj =>
      lt_of_le_of_ne (hw j hj) (fun he => hz ⟨j, hj, he.symm⟩)
    obtain ⟨d, hd, hdg, pd, nd⟩ := moment_direction g s (lt_of_not_ge hs)
    have endpoint (e : J → ℝ) (he : (∑ j ∈ s, e j) = 0)
        (heg : (∑ j ∈ s, e j • g j) = 0) (hep : ∃ j ∈ s, 0 < e j) :
        ∃ t : ℝ, 0 < t ∧
          (∑ j ∈ s, w j • y j) - t • (∑ j ∈ s, e j • y j) ∈ C := by
      obtain ⟨t, ht, hw', hz'⟩ := vanishing_step hp hep
      refine ⟨t, ht, ?_⟩
      rw [← shifted_sum]
      refine remove (fun j => w j - t * e j) hw' ?_ ?_ hz'
      · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, he, mul_zero, sub_zero, h1]
      · rw [shifted_sum, heg, smul_zero, sub_zero, hg]
    obtain ⟨r, hr, hl⟩ := endpoint d hd hdg pd
    obtain ⟨j, hj, hj'⟩ := nd
    obtain ⟨t, ht, hu⟩ := endpoint (fun i => -d i)
      (by simp only [Finset.sum_neg_distrib, hd, neg_zero])
      (by simp only [neg_smul, Finset.sum_neg_distrib, hdg, neg_zero])
      ⟨j, hj, neg_pos.mpr hj'⟩
    simp only [neg_smul, Finset.sum_neg_distrib, smul_neg, sub_neg_eq_add] at hu
    exact convex_between_shifts hC hr ht hl hu

/-- A finite probability vector can be thinned while preserving all its
    specified moments. This follows by applying the sparse induction to
    the empty convex target if no small representation exists. -/
lemma thin_moments {m : ℕ} (g : J → Fin m → ℝ) (b : Fin m → ℝ)
    (s : Finset J) (w : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (h1 : (∑ j ∈ s, w j) = 1) (hg : (∑ j ∈ s, w j • g j) = b) :
    ∃ (t : Finset J) (v : J → ℝ), t.card ≤ m + 1 ∧
      (∀ j ∈ t, 0 ≤ v j) ∧ (∑ j ∈ t, v j) = 1 ∧
      (∑ j ∈ t, v j • g j) = b := by
  by_contra hn
  have hC : Convex ℝ (∅ : Set ℝ) := by
    intro x hx
    exact False.elim hx
  have hmem := sparse_moments g b (fun _ => (0 : ℝ)) hC
    (fun t v ht hv hm hb => False.elim (hn ⟨t, v, ht, hv, hm, hb⟩))
    s w hw h1 hg
  exact hmem

end Sparse

section FiniteComparison

variable {E I J : Type*} [AddCommGroup E] [Module ℝ E]

/-- The ex post feasible posterior and all payoff levels it covers. -/
def postBelow (D : Set E) (u : E → ℝ) (f : I → E → ℝ) (c : I → ℝ) :
    Set (E × ℝ) :=
  {z | z.1 ∈ D ∧ (∀ i, f i z.1 ≤ c i) ∧ z.2 ≤ u z.1}

lemma pool_localize {D : Set E} {u : E → ℝ} {f : I → E → ℝ} {r : ℝ}
    {x : J → E} {w : J → ℝ} {s : Finset J} (hw : ∀ j ∈ s, 0 ≤ w j)
    (pool : ∀ v : J → ℝ, (∀ j, 0 ≤ v j) → CanPool D u f x v s r) :
    CanPool D u f x w s r := by
  let v : J → ℝ := fun j => max (w j) 0
  have hv : ∀ j, 0 ≤ v j := fun j => le_max_right _ _
  have he : ∀ j ∈ s, v j = w j := fun j hj => max_eq_left (hw j hj)
  have em : (∑ j ∈ s, v j) = ∑ j ∈ s, w j := Finset.sum_congr rfl he
  have ex : (∑ j ∈ s, v j • x j) = ∑ j ∈ s, w j • x j :=
    Finset.sum_congr rfl fun j hj => by rw [he j hj]
  have ep (g : J → ℝ) : (∑ j ∈ s, v j * g j) = ∑ j ∈ s, w j * g j :=
    Finset.sum_congr rfl fun j hj => by rw [he j hj]
  obtain ⟨z, hz, ez, ef, eu⟩ := pool v hv
  refine ⟨z, hz, ?_, ?_, ?_⟩
  · simpa only [em, ex] using ez
  · intro i
    simpa only [em, ep (fun j => f i (x j))] using ef i
  · simpa only [em, ep (fun j => u (x j))] using eu

lemma comb_pool_local {D : Set E} {u : E → ℝ} {f : I → E → ℝ} {a : ℝ}
    {x : J → E} {w : J → ℝ} (H : PoolRules D u f a) (hx : ∀ j, x j ∈ D)
    (k : ℕ) (s : Finset J) (hw : ∀ j ∈ s, 0 ≤ w j) (hc : s.card ≤ k + 1) :
    CanPool D u f x w s (combRate a k) :=
  pool_localize hw (fun v hv => comb_pool H hx hv k s hc)

/-- A pooling rate for small supports yields a comparison for every finite
    ex ante law. The output convex hull uses only ex post feasible beliefs. -/
theorem finite_upgrade {m : ℕ} {D : Set E} {u : E → ℝ}
    {f : Fin m → E → ℝ} {x : J → E} {r : ℝ}
    (hpool : ∀ (t : Finset J) (v : J → ℝ), t.card ≤ m + 1 →
      (∀ j ∈ t, 0 ≤ v j) → CanPool D u f x v t r)
    (c : Fin m → ℝ) (s : Finset J) (w : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (h1 : (∑ j ∈ s, w j) = 1) (hc : ∀ i, (∑ j ∈ s, w j * f i (x j)) ≤ c i) :
    ((∑ j ∈ s, w j • x j), r * (∑ j ∈ s, w j * u (x j))) ∈
      convexHull ℝ (postBelow D u f c) := by
  let g : J → Fin m → ℝ := fun j i => f i (x j)
  let b : Fin m → ℝ := ∑ j ∈ s, w j • g j
  let y : J → E × ℝ := fun j => (x j, r * u (x j))
  have hb : ∀ i, b i ≤ c i := by
    intro i
    simpa [b, g, Finset.sum_apply] using hc i
  have hpair (t : Finset J) (v : J → ℝ) :
      (∑ j ∈ t, v j • y j) =
        ((∑ j ∈ t, v j • x j), r * (∑ j ∈ t, v j * u (x j))) := by
    apply Prod.ext
    · change LinearMap.fst ℝ E ℝ (∑ j ∈ t, v j • y j) = ∑ j ∈ t, v j • x j
      rw [map_sum]
      rfl
    · change LinearMap.snd ℝ E ℝ (∑ j ∈ t, v j • y j) =
        r * (∑ j ∈ t, v j * u (x j))
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change v j * (r * u (x j)) = r * (v j * u (x j))
      exact mul_left_comm _ _ _
  rw [← hpair s w]
  refine sparse_moments g b y (convex_convexHull ℝ _) ?_ s w hw h1 rfl
  intro t v ht hv hm hg
  obtain ⟨z, hz, ez, ef, eu⟩ := hpool t v ht hv
  rw [hm, one_smul] at ez
  rw [hm, one_mul] at eu
  rw [hpair, ← ez]
  apply subset_convexHull ℝ (postBelow D u f c)
  refine ⟨hz, ?_, eu⟩
  intro i
  have hle := ef i
  rw [hm, one_mul] at hle
  apply hle.trans
  have hbi : (∑ j ∈ t, v j • g j) i ≤ c i := by
    rw [hg]
    exact hb i
  simpa [g, Finset.sum_apply] using hbi

/-- The comb rate applies independently of the number of original messages. -/
theorem finite_comb_upgrade {m : ℕ} {D : Set E} {u : E → ℝ}
    {f : Fin m → E → ℝ} {a : ℝ} {x : J → E}
    (H : PoolRules D u f a) (hx : ∀ j, x j ∈ D)
    (c : Fin m → ℝ) (s : Finset J) (w : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (h1 : (∑ j ∈ s, w j) = 1) (hc : ∀ i, (∑ j ∈ s, w j * f i (x j)) ≤ c i) :
    ((∑ j ∈ s, w j • x j), combRate a m * (∑ j ∈ s, w j * u (x j))) ∈
      convexHull ℝ (postBelow D u f c) := by
  exact finite_upgrade (fun t v ht hv => comb_pool_local H hx m t hv ht) c s w hw h1 hc

end FiniteComparison

end Disclosure



namespace Disclosure

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The probability simplex over an arbitrary finite state space. -/
def simplex (Ω : Type*) [Fintype Ω] : Set (Ω → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1}

abbrev Posterior (Ω : Type*) [Fintype Ω] := ↥(simplex Ω)

theorem simplex_convex (Ω : Type*) [Fintype Ω] : Convex ℝ (simplex Ω) := by
  intro x hx y hy r s hr hs hrs
  refine ⟨fun i => add_nonneg (mul_nonneg hr (hx.1 i)) (mul_nonneg hs (hy.1 i)), ?_⟩
  change (∑ i, (r * x i + s * y i)) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, mul_one, hrs]

theorem simplex_compact (Ω : Type*) [Fintype Ω] : IsCompact (simplex Ω) := by
  have hc : Continuous (fun x : Ω → ℝ => ∑ i, x i) := by fun_prop
  have he : IsClosed {x : Ω → ℝ | (∑ i, x i) = 1} :=
    isClosed_eq hc continuous_const
  have hn : IsClosed {x : Ω → ℝ | ∀ i, 0 ≤ x i} := by
    have hset : {x : Ω → ℝ | ∀ i, 0 ≤ x i} =
        ⋂ i : Ω, {x : Ω → ℝ | 0 ≤ x i} := by
      ext x
      simp
    rw [hset]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hbox : IsCompact (Set.Icc (0 : Ω → ℝ) 1) := isCompact_Icc
  refine hbox.of_isClosed_subset (hn.inter he) ?_
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  exact (Finset.single_le_sum (f := x) (fun j _ => hx.1 j)
    (Finset.mem_univ i)).trans_eq hx.2

section HullCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All averages of exactly `n` points, allowing zero weights. -/
def barycenters (S : Set E) (n : ℕ) : Set E :=
  Set.range fun q : Posterior (Fin n) × (Fin n → ↥S) =>
    ∑ i : Fin n, q.1.val i • (q.2 i).val

lemma compact_barycenters {S : Set E} (hS : IsCompact S) (n : ℕ) :
    IsCompact (barycenters S n) := by
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp hS
  letI : CompactSpace (Posterior (Fin n)) :=
    isCompact_iff_compactSpace.mp (simplex_compact (Fin n))
  unfold barycenters
  apply isCompact_range
  apply continuous_finsetSum
  intro i _
  have hw : Continuous (fun q : Posterior (Fin n) × (Fin n → ↥S) => q.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hx : Continuous (fun q : Posterior (Fin n) × (Fin n → ↥S) => (q.2 i).val) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  exact hw.smul hx

lemma barycenters_subset (S : Set E) (n : ℕ) :
    barycenters S n ⊆ convexHull ℝ S := by
  rintro z ⟨q, rfl⟩
  exact mem_convexHull_iff_exists_fintype.mpr
    ⟨Fin n, inferInstance, q.1.val, fun i => (q.2 i).val,
      q.1.property.1, q.1.property.2, fun i => (q.2 i).property, rfl⟩

lemma reindex_attached {J W : Type*} [AddCommMonoid W] (s : Finset J)
    (e : Fin s.card ≃ ↥s) (g : J → W) :
    (∑ i : Fin s.card, g (e i).val) = ∑ j ∈ s, g j := by
  calc
    _ = ∑ j : ↥s, g j.val := e.sum_comp (fun j : ↥s => g j.val)
    _ = _ := Finset.sum_attach s g

/-- Compactness of the ordinary convex hull in finite dimension. The
    support reduction is applied to every coordinate in a finite basis.
    The resulting hull is a finite union of compact sets of averages. -/
lemma compact_finite_hull [FiniteDimensional ℝ E] {S : Set E}
    (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  classical
  let d := Module.finrank ℝ E
  let L : E ≃ₗ[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun
  have heq : convexHull ℝ S = ⋃ i : Fin (d + 2), barycenters S i.val := by
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => barycenters_subset S i.val)
    intro z hz
    obtain ⟨J, inst, w, y, hw, h1, hy, he⟩ :=
      mem_convexHull_iff_exists_fintype.mp hz
    letI : Fintype J := inst
    have hcoord : (∑ j, w j • L (y j)) = L z := by
      simpa only [map_sum, map_smul] using congrArg L he
    obtain ⟨s, v, hs, hv, hm, hb⟩ := thin_moments
      (fun j => L (y j)) (L z) Finset.univ w (fun j _ => hw j) h1 hcoord
    have hsum : (∑ j ∈ s, v j • y j) = z := by
      apply L.injective
      simpa only [map_sum, map_smul] using hb
    let e : Fin s.card ≃ ↥s := Fintype.equivOfCardEq (by simp)
    let p : Posterior (Fin s.card) :=
      ⟨fun i => v (e i).val, fun i => hv _ (e i).property,
        (reindex_attached s e v).trans hm⟩
    let x : Fin s.card → ↥S := fun i => ⟨y (e i).val, hy _⟩
    refine Set.mem_iUnion.mpr ⟨⟨s.card, Nat.lt_succ_of_le hs⟩, ?_⟩
    refine ⟨(p, x), ?_⟩
    exact (reindex_attached s e (fun j => v j • y j)).trans hsum
  rw [heq]
  exact isCompact_iUnion fun i => compact_barycenters hS i.val

end HullCompactness

/-- Payoffs and costs use ambient functions, with all restrictions imposed
    only on the simplex. Upper semicontinuity is expressed by open strict
    sublevel sets in the relative topology. -/
structure Problem (Ω : Type*) [Fintype Ω] (m : ℕ) (M : ℝ) where
  prior : Posterior Ω
  u : (Ω → ℝ) → ℝ
  f : Fin m → (Ω → ℝ) → ℝ
  c : Fin m → ℝ
  nonneg : ∀ x ∈ simplex Ω, 0 ≤ u x
  usc : ∀ t : ℝ, IsOpen {x : Posterior Ω | u x.val < t}
  continuous_cost : ∀ i, Continuous (fun x : Posterior Ω => f i x.val)
  convex_cost : ∀ i, ConvexOn ℝ (simplex Ω) (f i)
  pair : ∀ x ∈ simplex Ω, ∀ y ∈ simplex Ω, ∀ l ∈ Set.Icc (0 : ℝ) 1,
    l * u x + (1 - l) * u y ≤ M * u (l • x + (1 - l) • y)

/-- The coordinates are posterior, constraint vector and sender payoff. -/
abbrev Statistics (Ω : Type*) (m : ℕ) := (Ω → ℝ) × (Fin m → ℝ) × ℝ

section Mixtures

variable {X : Type*} [MeasurableSpace X]

def blend (r s : ℝ) (μ ν : Measure X) : Measure X :=
  ENNReal.ofReal r • μ + ENNReal.ofReal s • ν

lemma blend_apply (r s : ℝ) (μ ν : Measure X) (U : Set X) :
    blend r s μ ν U = ENNReal.ofReal r * μ U + ENNReal.ofReal s * ν U := by
  simp [blend, smul_eq_mul]

lemma blend_probability (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r + s = 1) : IsProbabilityMeasure (blend r s μ ν) := by
  refine ⟨?_⟩
  rw [blend_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hr hs, hrs, ENNReal.ofReal_one]

end Mixtures

namespace Problem

variable {Ω : Type*} [Fintype Ω] {m : ℕ} {M : ℝ} (P : Problem Ω m M)

def data (x : Posterior Ω) : Statistics Ω m :=
  (x.val, (fun i => P.f i x.val), P.u x.val)

/-- Joint expectation under a Borel law on the posterior simplex. -/
def mean (μ : Measure (Posterior Ω)) : Statistics Ω m := ∫ x, P.data x ∂μ

/-- Every open neighborhood of a point in the support has positive mass. -/
def supportFeasible (μ : Measure (Posterior Ω)) : Prop :=
  ∀ x : Posterior Ω, (∀ U : Set (Posterior Ω), IsOpen U → x ∈ U → μ U ≠ 0) →
    ∀ i, P.f i x.val ≤ P.c i

def antePayoffs : Set ℝ :=
  {v | ∃ μ : Measure (Posterior Ω), IsProbabilityMeasure μ ∧
    (P.mean μ).1 = P.prior.val ∧ (∀ i, (P.mean μ).2.1 i ≤ P.c i) ∧
    (P.mean μ).2.2 = v}

def postPayoffs : Set ℝ :=
  {v | ∃ μ : Measure (Posterior Ω), IsProbabilityMeasure μ ∧
    (P.mean μ).1 = P.prior.val ∧ P.supportFeasible μ ∧ (P.mean μ).2.2 = v}

def A : ℝ := sSup P.antePayoffs

def B : ℝ := sSup P.postPayoffs

lemma rules (hM : 1 < M) : PoolRules (simplex Ω) P.u P.f M⁻¹ := by
  have hp : 0 < M := zero_lt_one.trans hM
  have hi : M⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ hp, one_mul]
    exact hM
  refine ⟨⟨P.prior.val, P.prior.property⟩, simplex_convex Ω, P.nonneg,
    P.convex_cost, inv_pos.mpr hp, hi, ?_⟩
  intro x hx y hy r s hr hs he
  have h := P.pair x hx y hy r ⟨hr, by linarith⟩
  rw [show 1 - r = s by linarith] at h
  exact (inv_mul_le_iff₀ hp).mpr h

/-- A rate is tested only on pools of at most one more input than the
    number of expected constraints. -/
def Retains (r : ℝ) : Prop :=
  0 < r ∧ ∀ {J : Type} (x : J → Ω → ℝ), (∀ j, x j ∈ simplex Ω) →
    ∀ (s : Finset J) (w : J → ℝ), s.card ≤ m + 1 →
      (∀ j ∈ s, 0 ≤ w j) → CanPool (simplex Ω) P.u P.f x w s r

lemma retains_comb (hM : 1 < M) : P.Retains (combRate M⁻¹ m) := by
  have H := P.rules hM
  refine ⟨(pow_pos H.pos m).trans_le (combRate_spec H.pos H.lt_one m).1, ?_⟩
  intro J x hx s w hs hw
  exact comb_pool_local H hx m s hw hs

/-- Compactness and upper semicontinuity give a common finite ceiling. -/
lemma bounded_u : ∃ b : ℝ, ∀ x : Posterior Ω, P.u x.val ≤ b := by
  letI : CompactSpace (Posterior Ω) :=
    isCompact_iff_compactSpace.mp (simplex_compact Ω)
  let U : ℝ → Set (Posterior Ω) := fun t => {x | P.u x.val < t}
  have hcov : Set.univ ⊆ ⋃ b : ℝ, U b := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨P.u x.val + 1, ?_⟩
    change P.u x.val < P.u x.val + 1
    exact lt_add_one (P.u x.val)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U P.usc hcov
  obtain ⟨b, hb⟩ := s.finite_toSet.bddAbove
  refine ⟨b, fun x => ?_⟩
  obtain ⟨k, hk, hkx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact (show P.u x.val < k from hkx).le.trans (hb hk)

lemma closed_hypograph :
    IsClosed {q : Posterior Ω × ℝ | q.2 ≤ P.u q.1.val} := by
  rw [← isOpen_compl_iff]
  let V (t : ℝ) := {q : Posterior Ω × ℝ | P.u q.1.val < t ∧ t < q.2}
  have he : {q : Posterior Ω × ℝ | q.2 ≤ P.u q.1.val}ᶜ = ⋃ t : ℝ, V t := by
    ext q
    rw [Set.mem_compl_iff, Set.mem_iUnion]
    change (¬q.2 ≤ P.u q.1.val) ↔ ∃ t : ℝ, P.u q.1.val < t ∧ t < q.2
    rw [not_le]
    exact ⟨exists_between, fun ⟨_, ht, h⟩ => lt_trans ht h⟩
  rw [he]
  exact isOpen_iUnion fun t =>
    ((P.usc t).preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd)

/-- A compact set of payoff lower bounds with the true costs recorded. -/
def cap : Set (Statistics Ω m) :=
  {z | z.1 ∈ simplex Ω ∧ z.2.1 = (fun i => P.f i z.1) ∧
    0 ≤ z.2.2 ∧ z.2.2 ≤ P.u z.1}

lemma data_mem (x : Posterior Ω) : P.data x ∈ P.cap :=
  ⟨x.property, rfl, P.nonneg _ x.property, le_rfl⟩

lemma compact_cap : IsCompact P.cap := by
  letI : CompactSpace (Posterior Ω) :=
    isCompact_iff_compactSpace.mp (simplex_compact Ω)
  obtain ⟨b, hb⟩ := P.bounded_u
  let K := {q : Posterior Ω × ℝ | 0 ≤ q.2 ∧ q.2 ≤ P.u q.1.val}
  have hbox : IsCompact (Set.prod (Set.univ : Set (Posterior Ω)) (Set.Icc (0 : ℝ) b)) :=
    isCompact_univ.prod isCompact_Icc
  have hlow : IsClosed {q : Posterior Ω × ℝ | 0 ≤ q.2} :=
    isClosed_le continuous_const continuous_snd
  have hK : IsCompact K := by
    refine hbox.of_isClosed_subset (hlow.inter P.closed_hypograph) ?_
    intro q hq
    exact ⟨Set.mem_univ _, hq.1, hq.2.trans (hb q.1)⟩
  let F : Posterior Ω × ℝ → Statistics Ω m := fun q =>
    (q.1.val, (fun i => P.f i q.1.val), q.2)
  have hx : Continuous (fun q : Posterior Ω × ℝ => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hf : Continuous (fun x : Posterior Ω => fun i => P.f i x.val) :=
    continuous_pi P.continuous_cost
  have hF : Continuous F := hx.prodMk ((hf.comp continuous_fst).prodMk continuous_snd)
  have he : P.cap = F '' K := by
    ext z
    constructor
    · rintro ⟨hz, hf', ht⟩
      refine ⟨(⟨z.1, hz⟩, z.2.2), ht, ?_⟩
      exact Prod.ext rfl (Prod.ext hf'.symm rfl)
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      exact ⟨x.property, rfl, ht⟩
  rw [he]
  exact hK.image hF

lemma measurable_data : Measurable P.data := by
  have hu : Measurable (fun x : Posterior Ω => P.u x.val) :=
    measurable_of_Iio fun t => (P.usc t).measurableSet
  have hf : Continuous (fun x : Posterior Ω => fun i => P.f i x.val) :=
    continuous_pi P.continuous_cost
  have hx : Measurable (fun x : Posterior Ω => x.val) :=
    continuous_subtype_val.measurable
  exact hx.prodMk (hf.measurable.prodMk hu)

lemma integrable_data (μ : Measure (Posterior Ω)) [IsFiniteMeasure μ] :
    Integrable P.data μ := by
  obtain ⟨b, hb⟩ := P.compact_cap.isBounded.exists_norm_le
  exact (integrable_const (μ := μ) b).mono' P.measurable_data.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hb _ (P.data_mem x))

/-- The expectation lies in the ordinary convex hull, so it admits a
    finite representation without any approximation of the constraints. -/
lemma mean_mem (μ : Measure (Posterior Ω)) [IsProbabilityMeasure μ] :
    P.mean μ ∈ convexHull ℝ P.cap := by
  have hc : IsCompact (convexHull ℝ P.cap) := compact_finite_hull P.compact_cap
  by_contra hout
  obtain ⟨L, b, hsep, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ P.cap) hc.isClosed hout
  have hp : ∀ x : Posterior Ω, L (P.data x) ≤ b := fun x =>
    (hsep _ (subset_convexHull ℝ P.cap (P.data_mem x))).le
  have hi := P.integrable_data μ
  have hle : (∫ x, L (P.data x) ∂μ) ≤ ∫ _ : Posterior Ω, b ∂μ :=
    integral_mono (L.integrable_comp hi) (integrable_const b) hp
  have he : (∫ x, L (P.data x) ∂μ) = L (P.mean μ) := by
    unfold mean
    exact L.integral_comp_comm hi
  rw [he] at hle
  exact hgt.not_ge (by simpa using hle)

/-- Raising the hypograph coordinates to actual payoffs permits the
    simultaneous finite pooling argument while preserving all moments. -/
lemma cap_to_post {r : ℝ} (hr : P.Retains r) {z : Statistics Ω m}
    (hz : z ∈ convexHull ℝ P.cap) (hc : ∀ i, z.2.1 i ≤ P.c i) :
    ∃ t : ℝ, r * z.2.2 ≤ t ∧
      (z.1, t) ∈ convexHull ℝ (postBelow (simplex Ω) P.u P.f P.c) := by
  classical
  have rep : ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (y : J → Statistics Ω m),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ j, y j ∈ P.cap) ∧
      (∑ j, w j • y j) = z := by
    exact mem_convexHull_iff_exists_fintype.mp hz
  obtain ⟨J, inst, w, y, hw, h1, hy, he⟩ := rep
  letI : Fintype J := inst
  let x : J → Ω → ℝ := fun j => (y j).1
  have hx : ∀ j, x j ∈ simplex Ω := fun j => (hy j).1
  have hmean : (∑ j, w j • x j) = z.1 := by
    have h := congrArg (LinearMap.fst ℝ (Ω → ℝ) ((Fin m → ℝ) × ℝ)) he
    rw [map_sum] at h
    exact h
  have hs := congrArg (LinearMap.snd ℝ (Ω → ℝ) ((Fin m → ℝ) × ℝ)) he
  rw [map_sum] at hs
  change (∑ j, w j • (y j).2) = z.2 at hs
  have hcost := congrArg (LinearMap.fst ℝ (Fin m → ℝ) ℝ) hs
  rw [map_sum] at hcost
  change (∑ j, w j • (y j).2.1) = z.2.1 at hcost
  have hf : ∀ i, (∑ j, w j * P.f i (x j)) ≤ P.c i := by
    intro i
    have hi := congrFun hcost i
    rw [Finset.sum_apply] at hi
    calc
      _ = ∑ j, (w j • (y j).2.1) i := Finset.sum_congr rfl fun j _ =>
        congrArg (fun v : Fin m → ℝ => w j * v i) (hy j).2.1.symm
      _ ≤ _ := hi.le.trans (hc i)
  have hval := congrArg (LinearMap.snd ℝ (Fin m → ℝ) ℝ) hs
  rw [map_sum] at hval
  change (∑ j, w j * (y j).2.2) = z.2.2 at hval
  have hu : z.2.2 ≤ ∑ j, w j * P.u (x j) :=
    hval.ge.trans (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hy j).2.2.2 (hw j))
  have hpost := finite_upgrade (hr.2 x hx) P.c Finset.univ w (fun j _ => hw j) h1 hf
  rw [hmean] at hpost
  exact ⟨_, mul_le_mul_of_nonneg_left hu hr.1.le, hpost⟩

lemma mean_blend (μ ν : Measure (Posterior Ω)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    P.mean (blend r s μ ν) = r • P.mean μ + s • P.mean ν := by
  have hμ : Integrable P.data (ENNReal.ofReal r • μ) := by
    apply (P.integrable_data μ).smul_measure
    exact ENNReal.ofReal_ne_top
  have hν : Integrable P.data (ENNReal.ofReal s • ν) := by
    apply (P.integrable_data ν).smul_measure
    exact ENNReal.ofReal_ne_top
  unfold mean blend
  rw [integral_add_measure hμ hν, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hs]

/-- A witness law with no mass on any constraint violation, and a payoff
    at least as large as the claimed payoff coordinate. -/
def realizable : Set ((Ω → ℝ) × ℝ) :=
  {z | ∃ μ : Measure (Posterior Ω), IsProbabilityMeasure μ ∧
    (∀ i, μ {x : Posterior Ω | P.c i < P.f i x.val} = 0) ∧
    (P.mean μ).1 = z.1 ∧ z.2 ≤ (P.mean μ).2.2}

lemma realizable_convex : Convex ℝ P.realizable := by
  rintro p ⟨μ, hμ, hμf, hμp, hμu⟩ q ⟨ν, hν, hνf, hνp, hνu⟩ r s hr hs hrs
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := hν
  refine ⟨blend r s μ ν, blend_probability μ ν hr hs hrs, ?_, ?_, ?_⟩
  · intro i
    rw [blend_apply, hμf i, hνf i, mul_zero, mul_zero, add_zero]
  · rw [P.mean_blend μ ν hr hs]
    change r • (P.mean μ).1 + s • (P.mean ν).1 = r • p.1 + s • q.1
    rw [hμp, hνp]
  · rw [P.mean_blend μ ν hr hs]
    exact add_le_add (mul_le_mul_of_nonneg_left hμu hr)
      (mul_le_mul_of_nonneg_left hνu hs)

lemma realizable_hull :
    convexHull ℝ (postBelow (simplex Ω) P.u P.f P.c) ⊆ P.realizable := by
  refine convexHull_min ?_ P.realizable_convex
  rintro z ⟨hz, hf, hu⟩
  let x : Posterior Ω := ⟨z.1, hz⟩
  have he : P.mean (Measure.dirac x) = P.data x := by simp [mean]
  refine ⟨Measure.dirac x, inferInstance, ?_, ?_, ?_⟩
  · intro i
    have hx : x ∉ {y : Posterior Ω | P.c i < P.f i y.val} := not_lt.mpr (hf i)
    rw [Measure.dirac_apply, Set.indicator_of_notMem hx]
  · exact congrArg Prod.fst he
  · rw [he]
    exact hu

/-- Continuous costs turn zero violation probability into feasibility
    at every point of the topological support. -/
lemma support_of_zero (μ : Measure (Posterior Ω))
    (h : ∀ i, μ {x : Posterior Ω | P.c i < P.f i x.val} = 0) :
    P.supportFeasible μ := by
  intro x hx i
  have ho : IsOpen {y : Posterior Ω | P.c i < P.f i y.val} :=
    isOpen_lt continuous_const (P.continuous_cost i)
  exact le_of_not_gt fun he => hx _ ho he (h i)

/-- An arbitrary ex ante law yields an ex post law at the same prior. -/
theorem transfer {r : ℝ} (hr : P.Retains r) {v : ℝ} (hv : v ∈ P.antePayoffs) :
    ∃ w ∈ P.postPayoffs, r * v ≤ w := by
  obtain ⟨μ, hμ, hp, hf, rfl⟩ := hv
  letI : IsProbabilityMeasure μ := hμ
  obtain ⟨t, ht, hz⟩ := P.cap_to_post hr (P.mean_mem μ) hf
  obtain ⟨ν, hν, hνf, hνp, hνu⟩ := P.realizable_hull hz
  exact ⟨(P.mean ν).2.2,
    ⟨ν, hν, hνp.trans hp, P.support_of_zero ν hνf, rfl⟩, ht.trans hνu⟩

lemma post_bdd : BddAbove P.postPayoffs := by
  obtain ⟨b, hb⟩ := P.bounded_u
  let H : Set (Statistics Ω m) := {z | z.2.2 ≤ b}
  have hsub : P.cap ⊆ H := fun z hz => hz.2.2.2.trans (hb ⟨z.1, hz.1⟩)
  have hc : Convex ℝ H := by
    intro x hx y hy r s hr hs hrs
    change r * x.2.2 + s * y.2.2 ≤ b
    calc
      _ ≤ r * b + s * b := add_le_add (mul_le_mul_of_nonneg_left hx hr)
        (mul_le_mul_of_nonneg_left hy hs)
      _ = b := by rw [← add_mul, hrs, one_mul]
  refine ⟨b, ?_⟩
  rintro v ⟨μ, hμ, _, _, rfl⟩
  letI : IsProbabilityMeasure μ := hμ
  exact convexHull_min hsub hc (P.mean_mem μ)

/-- Comparison of the two optimal values, without assuming attainment. -/
theorem ratio_le {r : ℝ} (hr : P.Retains r) (ha : P.antePayoffs.Nonempty)
    (hB : 0 < P.B) : P.A / P.B ≤ r⁻¹ := by
  apply (div_le_iff₀ hB).2
  refine csSup_le ha ?_
  intro v hv
  obtain ⟨w, hw, hle⟩ := P.transfer hr hv
  exact (le_inv_mul_iff₀ hr.1).2 (hle.trans (le_csSup P.post_bdd hw))

end Problem

universe u

/-- The comparison ranges over all finite state spaces and all primitives
    satisfying the pairwise assumption, with a feasible ex ante law and
    strictly positive ex post value. -/
def ratios (m : ℕ) (M : ℝ) : Set ℝ :=
  {q | ∃ (Ω : Type u) (_ : Fintype Ω) (P : Problem Ω m M),
    P.antePayoffs.Nonempty ∧ 0 < P.B ∧ q = P.A / P.B}

lemma comb_inverse_lt {m : ℕ} {M : ℝ} (hm : 2 ≤ m) (hM : 1 < M) :
    (combRate M⁻¹ m)⁻¹ < M ^ m := by
  have hp : 0 < M := zero_lt_one.trans hM
  have hi : M⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ hp, one_mul]
    exact hM
  have hlt := (combRate_spec (inv_pos.mpr hp) hi m).2.2.2 hm
  have hinv := one_div_lt_one_div_of_lt (pow_pos (inv_pos.mpr hp) m) hlt
  simpa only [one_div, inv_pow, inv_inv] using hinv

/-- The strict gap is uniform over the primitives, hence persists after
    taking the supremum over instances. -/
theorem sup_ratios_lt {m : ℕ} {M : ℝ} (hm : 2 ≤ m) (hM : 1 < M) :
    sSup (ratios.{u} m M) < M ^ m := by
  rcases (ratios.{u} m M).eq_empty_or_nonempty with he | hn
  · rw [he, Real.sSup_empty]
    exact pow_pos (zero_lt_one.trans hM) m
  · refine lt_of_le_of_lt (csSup_le hn ?_) (comb_inverse_lt hm hM)
    rintro q ⟨Ω, inst, P, ha, hB, rfl⟩
    letI : Fintype Ω := inst
    exact P.ratio_le (P.retains_comb hM) ha hB

end

end Disclosure










namespace Disclosure

noncomputable section

/-- The recursion for the best total discount on a binary tree.
    The zero entry is a convention for empty sets of coordinates. -/
structure ScoreSpec (a : ℝ) (S : ℕ → ℝ) : Prop where
  zero : S 0 = 0
  one : S 1 = 1
  join : ∀ i j : ℕ, 0 < i → 0 < j → a * (S i + S j) ≤ S (i + j)
  split : ∀ n : ℕ, 2 ≤ n → ∃ i j : ℕ,
    0 < i ∧ 0 < j ∧ i + j = n ∧ S n = a * (S i + S j)

section Scores

variable {a : ℝ} {S : ℕ → ℝ}

lemma ScoreSpec.positive (H : ScoreSpec a S) (ha : 0 < a)
    (n : ℕ) (hn : 0 < n) : 0 < S n := by
  have h1 : 0 < S 1 := by rw [H.one]; exact one_pos
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · exact h1
    · exact (mul_pos ha (add_pos (ih hp) h1)).trans_le (H.join n 1 hp Nat.one_pos)

lemma ScoreSpec.nonneg (H : ScoreSpec a S) (ha : 0 < a) (n : ℕ) : 0 ≤ S n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact H.zero.ge
  · exact (H.positive ha n hn).le

lemma ScoreSpec.join_all (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1)
    (i j : ℕ) : a * (S i + S j) ≤ S (i + j) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Nat.zero_add, H.zero, zero_add]
    exact mul_le_of_le_one_left (H.nonneg ha j) ha'.le
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.add_zero, H.zero, add_zero]
    exact mul_le_of_le_one_left (H.nonneg ha i) ha'.le
  exact H.join i j hi hj

lemma ScoreSpec.floor_bound (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1)
    (n : ℕ) : (n : ℝ) * a ^ n ≤ S n := by
  induction n with
  | zero => simp [H.zero]
  | succ n ih =>
    have hb : a ^ n ≤ S 1 := by
      rw [H.one]
      exact pow_le_one₀ ha.le ha'.le
    calc
      _ = a * ((n : ℝ) * a ^ n + a ^ n) := by rw [Nat.cast_succ, pow_succ]; ring
      _ ≤ a * (S n + S 1) := mul_le_mul_of_nonneg_left (add_le_add ih hb) ha.le
      _ ≤ _ := H.join_all ha ha' n 1

/-- Total discount of the comb with `k` internal vertices. -/
def combTotal (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => a * (1 + combTotal a k)

def chainScore (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => combTotal a k

lemma combTotal_le_one (ha : 0 < a) (ha' : a < 1 / 2) (k : ℕ) :
    combTotal a k ≤ 1 := by
  induction k with
  | zero => simp [combTotal]
  | succ k ih =>
    rw [combTotal]
    exact (mul_le_mul_of_nonneg_left
      (show 1 + combTotal a k ≤ 2 by linarith) ha.le).trans (by linarith)

lemma combTotal_join (ha : 0 < a) (ha' : a < 1 / 2) (k l : ℕ) :
    a * (combTotal a k + combTotal a l) ≤ combTotal a (k + l + 1) := by
  induction k with
  | zero =>
    rw [Nat.zero_add]
    exact le_rfl
  | succ k ih =>
    rw [Nat.succ_add]
    change a * (a * (1 + combTotal a k) + combTotal a l) ≤
      a * (1 + combTotal a (k + l + 1))
    apply mul_le_mul_of_nonneg_left _ ha.le
    have hh := mul_nonneg (show 0 ≤ 1 - a by linarith)
      (sub_nonneg.mpr (combTotal_le_one ha ha' l))
    calc
      _ ≤ 1 + a * (combTotal a k + combTotal a l) := by linarith only [hh]
      _ ≤ _ := add_le_add le_rfl ih

lemma chainScore_spec (ha : 0 < a) (ha' : a < 1 / 2) :
    ScoreSpec a (chainScore a) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i j hi hj
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [show k + 1 + (l + 1) = k + l + 1 + 1 by omega]
    exact combTotal_join ha ha' k l
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact ⟨1, k + 1, by omega, by omega, by omega, rfl⟩

lemma combTotal_formula (a : ℝ) (k : ℕ) :
    combTotal a (k + 1) = (∑ j ∈ Finset.range k, a ^ (j + 1)) + 2 * a ^ (k + 1) := by
  induction k with
  | zero => simp [combTotal] <;> ring
  | succ k ih =>
    have hshift : (∑ j ∈ Finset.range (k + 1), a ^ (j + 1)) =
        (∑ j ∈ Finset.range k, a ^ (j + 1)) * a + a := by
      rw [Finset.sum_range_succ', Finset.sum_mul]
      simp only [pow_succ, pow_zero, one_mul] <;> ring
    rw [combTotal, ih, hshift, pow_succ a (k + 1)]
    ring

/-- The affine extension of the balanced-tree score on a dyadic interval. -/
def levelLine (a : ℝ) (h n : ℕ) : ℝ :=
  ((2 : ℝ) ^ (h + 1) - (n : ℝ)) * a ^ h +
    2 * ((n : ℝ) - (2 : ℝ) ^ h) * a ^ (h + 1)

lemma exists_level {n : ℕ} (hn : 0 < n) :
    ∃ h : ℕ, 2 ^ h ≤ n ∧ n < 2 ^ (h + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      exact ⟨0, by decide, by decide⟩
    obtain ⟨h, hl, hu⟩ := ih (by omega)
    by_cases hk : n.succ < 2 ^ (h + 1)
    · exact ⟨h, by omega, hk⟩
    · refine ⟨h + 1, by omega, ?_⟩
      rw [pow_succ (2 : ℕ) (h + 1)]
      omega

lemma exists_positive_level {n : ℕ} (hn : 2 ≤ n) :
    ∃ h : ℕ, 2 ^ (h + 1) ≤ n ∧ n < 2 ^ (h + 1 + 1) := by
  obtain ⟨h, hl, hu⟩ := exists_level (show 0 < n by omega)
  cases h with
  | zero =>
    have he : n < 2 := by simpa using hu
    omega
  | succ h => exact ⟨h, hl, hu⟩

lemma levelLine_diff (a : ℝ) (k n : ℕ) :
    levelLine a (k + 1) n - levelLine a k n =
      ((1 - a) * (2 * a - 1) * a ^ k) * ((2 : ℝ) ^ (k + 1) - (n : ℝ)) := by
  simp only [levelLine, pow_succ]
  ring

lemma levelLine_join (a : ℝ) (h i j : ℕ) :
    levelLine a (h + 1) (i + j) = a * (levelLine a h i + levelLine a h j) := by
  simp only [levelLine, Nat.cast_add, pow_succ]
  ring

/-- At discounts at least one half, the correct dyadic line is the
    minimum of all affine extensions. The endpoints may be included. -/
lemma levelLine_min (ha : 1 / 2 ≤ a) (ha' : a < 1) {h n : ℕ}
    (hl : 2 ^ h ≤ n) (hu : n ≤ 2 ^ (h + 1)) (k : ℕ) :
    levelLine a h n ≤ levelLine a k n := by
  have hf (j : ℕ) : 0 ≤ (1 - a) * (2 * a - 1) * a ^ j :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (pow_nonneg (by linarith) _)
  have up (j : ℕ) (hj : h ≤ j) : levelLine a j n ≤ levelLine a (j + 1) n := by
    have he : n ≤ (2 : ℕ) ^ (j + 1) :=
      hu.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hj))
    apply sub_nonneg.mp
    rw [levelLine_diff]
    exact mul_nonneg (hf j) (sub_nonneg.mpr (by exact_mod_cast he))
  have down (j : ℕ) (hj : j + 1 ≤ h) : levelLine a (j + 1) n ≤ levelLine a j n := by
    have he : (2 : ℕ) ^ (j + 1) ≤ n :=
      (Nat.pow_le_pow_right (by decide) hj).trans hl
    apply sub_nonpos.mp
    rw [levelLine_diff]
    exact mul_nonpos_of_nonneg_of_nonpos (hf j) (sub_nonpos.mpr (by exact_mod_cast he))
  rcases le_total h k with hk | hk
  · induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (up j hj)
  · have aux (j : ℕ) (hj : k ≤ j) : j ≤ h → levelLine a j n ≤ levelLine a k n := by
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hj ih =>
        intro hs
        exact (down j hs).trans (ih (by omega))
    exact aux h hk le_rfl

def balancedScore (a : ℝ) (n : ℕ) : ℝ :=
  if hn : 0 < n then levelLine a (exists_level hn).choose n else 0

lemma balancedScore_le_line (ha : 1 / 2 ≤ a) (ha' : a < 1) {n : ℕ}
    (hn : 0 < n) (k : ℕ) : balancedScore a n ≤ levelLine a k n := by
  rw [balancedScore, dif_pos hn]
  have hs := (exists_level hn).choose_spec
  exact levelLine_min ha ha' hs.1 hs.2.le k

lemma balancedScore_on (ha : 1 / 2 ≤ a) (ha' : a < 1) {h n : ℕ}
    (hl : 2 ^ h ≤ n) (hu : n ≤ 2 ^ (h + 1)) :
    balancedScore a n = levelLine a h n := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hl
  refine le_antisymm (balancedScore_le_line ha ha' hn h) ?_
  rw [balancedScore, dif_pos hn]
  exact levelLine_min ha ha' hl hu _

lemma balancedScore_spec (ha : 1 / 2 ≤ a) (ha' : a < 1) :
    ScoreSpec a (balancedScore a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [balancedScore]
  · calc
      balancedScore a 1 = levelLine a 0 1 := balancedScore_on ha ha' (by decide) (by decide)
      _ = 1 := by simp [levelLine] <;> ring
  · intro i j hi hj
    obtain ⟨h, hl, hu⟩ := exists_positive_level (n := i + j) (by omega)
    rw [balancedScore_on ha ha' hl hu.le, levelLine_join]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (balancedScore_le_line ha ha' hi h) (balancedScore_le_line ha ha' hj h)) (by linarith)
  · intro n hn
    obtain ⟨h, hl, hu⟩ := exists_positive_level hn
    let i := n / 2
    let j := n - i
    have hp : 0 < (2 : ℕ) ^ h := by positivity
    have hs : 2 ^ h ≤ i ∧ i ≤ 2 ^ (h + 1) ∧ 2 ^ h ≤ j ∧
        j ≤ 2 ^ (h + 1) ∧ i + j = n := by
      simp only [i, j, pow_succ] at hl hu ⊢
      omega
    obtain ⟨hil, hiu, hjl, hju, hij⟩ := hs
    refine ⟨i, j, hp.trans_le hil, hp.trans_le hjl, hij, ?_⟩
    rw [balancedScore_on ha ha' hl hu.le, balancedScore_on ha ha' hil hiu,
      balancedScore_on ha ha' hjl hju, ← levelLine_join, hij]

def sharpScore (a : ℝ) : ℕ → ℝ :=
  if 1 / 2 ≤ a then balancedScore a else chainScore a

lemma sharpScore_spec (ha : 0 < a) (ha' : a < 1) : ScoreSpec a (sharpScore a) := by
  by_cases hh : 1 / 2 ≤ a
  · rw [sharpScore, if_pos hh]
    exact balancedScore_spec hh ha'
  · rw [sharpScore, if_neg hh]
    exact chainScore_spec ha (lt_of_not_ge hh)

/-- The closed form, with `h` characterized by its dyadic interval. -/
theorem sharpScore_formula (ha' : a < 1) {n h : ℕ} (hn : 2 ≤ n)
    (hl : 2 ^ h ≤ n) (hu : n < 2 ^ (h + 1)) :
    sharpScore a n = if 1 / 2 ≤ a then
      ((2 : ℝ) ^ (h + 1) - (n : ℝ)) * a ^ h +
        2 * ((n : ℝ) - (2 : ℝ) ^ h) * a ^ (h + 1)
      else (∑ j ∈ Finset.range (n - 2), a ^ (j + 1)) + 2 * a ^ (n - 1) := by
  by_cases hh : 1 / 2 ≤ a
  · simp only [sharpScore, if_pos hh]
    exact balancedScore_on hh ha' hl hu.le
  · simp only [sharpScore, if_neg hh]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
    exact combTotal_formula a k

end Scores

section OptimalPooling

variable {J E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Assign the highest weighted contributions to a child of capacity `k`.
    The bound also holds if some or all of the available places are empty. -/
lemma top_partition [DecidableEq J] (g : J → ℝ) (hg : ∀ j, 0 ≤ g j)
    (k l : ℕ) (s : Finset J) (hs : s.card ≤ k + l) :
    ∃ t r : Finset J, Disjoint t r ∧ t ∪ r = s ∧ t.card ≤ k ∧ r.card ≤ l ∧
      (k : ℝ) * (∑ j ∈ r, g j) ≤ (l : ℝ) * (∑ j ∈ t, g j) := by
  induction k generalizing s with
  | zero => exact ⟨∅, s, by simp, by simp, by simp, by omega, by simp⟩
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s g hn
    have hcard : (s.erase i).card ≤ k + l := by
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨t, r, hd, he, ht, hr, hval⟩ := ih (s.erase i) hcard
    have hout : i ∉ t ∪ r := by rw [he]; simp
    have hit : i ∉ t := fun h => hout (Finset.mem_union.mpr (Or.inl h))
    have hir : i ∉ r := fun h => hout (Finset.mem_union.mpr (Or.inr h))
    have hd' : Disjoint (insert i t) r := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj hj'
      rcases Finset.mem_insert.mp hj with rfl | hjt
      · exact hir hj'
      · exact Finset.disjoint_left.mp hd hjt hj'
    have hsub : ∀ j ∈ r, j ∈ s := by
      intro j hj
      have hh : j ∈ s.erase i := by
        rw [← he]
        exact Finset.mem_union.mpr (Or.inr hj)
      exact Finset.mem_of_mem_erase hh
    refine ⟨insert i t, r, hd', ?_, ?_, hr, ?_⟩
    · have hh : insert i t ∪ r = insert i (t ∪ r) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_insert, or_assoc]
      rw [hh, he, Finset.insert_erase hi]
    · rw [Finset.card_insert_of_notMem hit]
      omega
    · have hsum : (∑ j ∈ r, g j) ≤ (l : ℝ) * g i := by
        calc
          _ ≤ ∑ _j ∈ r, g i := Finset.sum_le_sum fun j hj => hmax j (hsub j hj)
          _ = (r.card : ℝ) * g i := by simp [nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (hg i)
      rw [Finset.sum_insert hit, Nat.cast_succ]
      linarith only [hsum, hval]

lemma split_rate_le {a L R X Y : ℝ} {i j : ℕ} (ha : 0 < a)
    (hi : 0 < i) (hj : 0 < j) (hr : R / (j : ℝ) ≤ L / (i : ℝ))
    (hb : (i : ℝ) * Y ≤ (j : ℝ) * X) :
    a * (L + R) / ((i : ℝ) + (j : ℝ)) * (X + Y) ≤
      a * (L / (i : ℝ) * X + R / (j : ℝ) * Y) := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (add_pos hi' hj')).mpr
  calc
    _ = a * ((L / (i : ℝ) * i + R / (j : ℝ) * j) * (X + Y)) := by
      rw [div_mul_cancel₀ _ hi'.ne', div_mul_cancel₀ _ hj'.ne', mul_assoc]
    _ ≤ a * ((L / (i : ℝ) * X + R / (j : ℝ) * Y) * ((i : ℝ) + j)) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hb)]
    _ = _ := by ring

/-- The Bellman score divided by capacity is guaranteed even when the
    actual number of input beliefs is smaller than that capacity. -/
theorem score_pool {I : Type*} {D : Set E} {u : E → ℝ} {f : I → E → ℝ}
    {a : ℝ} {S : ℕ → ℝ} {x : J → E} {w : J → ℝ}
    (H : PoolRules D u f a) (HS : ScoreSpec a S)
    (hx : ∀ j, x j ∈ D) (hw : ∀ j, 0 ≤ w j)
    (n : ℕ) (hn : 0 < n) (s : Finset J) (hs : s.card ≤ n) :
    CanPool D u f x w s (S n / (n : ℝ)) := by
  classical
  let g : J → ℝ := fun j => w j * u (x j)
  have hg : ∀ j, 0 ≤ g j := fun j => mul_nonneg (hw j) (H.nonneg _ (hx j))
  suffices aux : ∀ d k : ℕ, 0 < k → k ≤ d → ∀ t : Finset J, t.card ≤ k →
      CanPool D u f x w t (S k / (k : ℝ)) by
    exact aux n n hn le_rfl s hs
  intro d
  induction d with
  | zero =>
    intro k hk hd
    omega
  | succ d ih =>
    intro k hk hd t ht
    by_cases h1 : k = 1
    · subst k
      rw [HS.one, Nat.cast_one, div_one]
      exact comb_pool H hx hw 0 t ht
    have combine (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i + j = k)
        (he : S k = a * (S i + S j)) (hr : S j / (j : ℝ) ≤ S i / (i : ℝ)) :
        CanPool D u f x w t (S k / (k : ℝ)) := by
      obtain ⟨l, r, hdis, hu, hli, hrj, hb⟩ := top_partition g hg i j t (by omega)
      have hl := ih i hi (by omega) l hli
      have hright := ih j hj (by omega) r hrj
      rw [← hu]
      refine CanPool.join H hdis hw hl hright ?_
      rw [he, ← hij, Nat.cast_add]
      exact split_rate_le H.pos hi hj hr hb
    obtain ⟨i, j, hi, hj, hij, he⟩ := HS.split k (by omega)
    rcases le_total (S j / (j : ℝ)) (S i / (i : ℝ)) with h | h
    · exact combine i j hi hj hij he h
    · exact combine j i hj hi (by omega) (by rw [he, add_comm (S i) (S j)]) h

end OptimalPooling

lemma Problem.retains_score {Ω : Type*} [Fintype Ω] {m : ℕ} {M : ℝ}
    (P : Problem Ω m M) (hM : 1 < M) {S : ℕ → ℝ} (HS : ScoreSpec M⁻¹ S) :
    P.Retains (S (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
  have H := P.rules hM
  refine ⟨div_pos (HS.positive H.pos (m + 1) (by omega)) (by positivity), ?_⟩
  intro J x hx s w hs hw
  exact pool_localize hw (fun v hv => score_pool H HS hx hv (m + 1) (by omega) s hs)

universe v

/-- Universal upper bound with the optimal binary-tree score, for the
    original unrestricted Borel posterior laws. -/
theorem sharp_upper {m : ℕ} {M : ℝ} (hM : 1 < M) :
    ∀ q ∈ ratios.{v} m M, q ≤ ((m + 1 : ℕ) : ℝ) / sharpScore M⁻¹ (m + 1) := by
  rintro q ⟨Ω, inst, P, ha, hB, rfl⟩
  letI : Fintype Ω := inst
  have H := P.rules hM
  have hs := sharpScore_spec H.pos H.lt_one
  simpa only [inv_div] using P.ratio_le (P.retains_score hM hs) ha hB

section Offers

variable {a : ℝ} {S : ℕ → ℝ} {Ω : Type*}

/-- Each coordinate subset is allowed at most its own tree score.
    The lower bound makes the set compact and allows negative auxiliary
    coefficients without requiring negative sender payoffs. -/
def offers (Ω : Type*) (S : ℕ → ℝ) : Set (Ω → ℝ) :=
  {w | (∀ i, -1 ≤ w i) ∧ ∀ t : Finset Ω, (∑ i ∈ t, w i) ≤ S t.card}

lemma ScoreSpec.offer_upper (H : ScoreSpec a S) {w : Ω → ℝ}
    (hw : w ∈ offers Ω S) (i : Ω) : w i ≤ 1 := by
  simpa only [Finset.sum_singleton, Finset.card_singleton, H.one] using hw.2 {i}

/-- A single state can be offered one, using minus one on the other states. -/
lemma ScoreSpec.vertex_offer (H : ScoreSpec a S) (ha : 0 < a) (i : Ω) :
    ∃ w ∈ offers Ω S, w i = 1 := by
  classical
  let w : Ω → ℝ := fun j => (if j = i then 2 else 0) - 1
  have hwi : w i = 1 := by simp [w] <;> ring
  refine ⟨w, ⟨?_, ?_⟩, hwi⟩
  · intro j
    by_cases hj : j = i
    · rw [hj, hwi]
      linarith
    · simp [w, hj]
  · intro t
    have hsum : (∑ j ∈ t, w j) = (if i ∈ t then 2 else 0) - (t.card : ℝ) := by
      simp [w, Finset.sum_sub_distrib, nsmul_eq_mul]
    rw [hsum]
    by_cases hi : i ∈ t
    · rw [if_pos hi]
      by_cases hone : t.card = 1
      · rw [hone, H.one, Nat.cast_one]
        linarith
      · have hn : 0 < t.card := Finset.card_pos.mpr ⟨i, hi⟩
        have hc : (2 : ℝ) ≤ (t.card : ℝ) := by
          exact_mod_cast (show 2 ≤ t.card by omega)
        exact (sub_nonpos.mpr hc).trans (H.nonneg ha _)
    · rw [if_neg hi]
      exact (sub_nonpos.mpr (Nat.cast_nonneg _)).trans (H.nonneg ha _)

/-- Splitting a subset according to which vector wins proves closure
    under the discounted coordinatewise maximum. -/
lemma ScoreSpec.max_offer (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1)
    {v w : Ω → ℝ} (hv : v ∈ offers Ω S) (hw : w ∈ offers Ω S) :
    (fun i => a * max (v i) (w i)) ∈ offers Ω S := by
  classical
  refine ⟨?_, ?_⟩
  · intro i
    exact (show (-1 : ℝ) ≤ a * (-1) by linarith).trans
      (mul_le_mul_of_nonneg_left ((hv.1 i).trans (le_max_left _ _)) ha.le)
  · intro t
    let p : Ω → Prop := fun i => w i ≤ v i
    let l := t.filter p
    let r := t.filter fun i => ¬p i
    have hd : Disjoint l r := Finset.disjoint_left.mpr fun i hi hi' =>
      (Finset.mem_filter.mp hi').2 (Finset.mem_filter.mp hi).2
    have he : l ∪ r = t := by
      ext i
      by_cases hi : p i <;> simp [l, r, hi]
    have hl : (∑ i ∈ l, max (v i) (w i)) = ∑ i ∈ l, v i :=
      Finset.sum_congr rfl fun i hi => max_eq_left (Finset.mem_filter.mp hi).2
    have hr : (∑ i ∈ r, max (v i) (w i)) = ∑ i ∈ r, w i :=
      Finset.sum_congr rfl fun i hi => max_eq_right
        (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
    rw [← Finset.mul_sum, ← he, Finset.card_union_of_disjoint hd,
      Finset.sum_union hd, hl, hr]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hv.2 l) (hw.2 r)) ha.le).trans
      (H.join_all ha ha' _ _)

variable [Fintype Ω]

lemma ScoreSpec.constant_offer (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1) :
    (fun _ : Ω => a ^ Fintype.card Ω) ∈ offers Ω S := by
  refine ⟨fun _ => ?_, ?_⟩
  · have hp := pow_pos ha (Fintype.card Ω)
    linarith
  · intro t
    calc
      (∑ _i ∈ t, a ^ Fintype.card Ω) = (t.card : ℝ) * a ^ Fintype.card Ω := by
        simp [nsmul_eq_mul]
      _ ≤ (t.card : ℝ) * a ^ t.card := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ha.le ha'.le (Finset.card_le_univ t)) (by positivity)
      _ ≤ _ := H.floor_bound ha ha' t.card

lemma ScoreSpec.offers_compact (H : ScoreSpec a S) : IsCompact (offers Ω S) := by
  have hb : IsCompact (Set.Icc (-1 : Ω → ℝ) 1) := isCompact_Icc
  let C := {w : Ω → ℝ | ∀ t : Finset Ω, (∑ i ∈ t, w i) ≤ S t.card}
  have hc : IsClosed C := by
    have he : C = ⋂ t : Finset Ω, {w : Ω → ℝ | (∑ i ∈ t, w i) ≤ S t.card} := by
      ext w
      simp [C]
    rw [he]
    apply isClosed_iInter
    intro t
    apply isClosed_le _ continuous_const
    apply continuous_finsetSum
    intro i _
    exact continuous_apply i
  have he : offers Ω S = Set.Icc (-1 : Ω → ℝ) 1 ∩ C := by
    ext w
    exact ⟨fun hw => ⟨⟨hw.1, fun i => H.offer_upper hw i⟩, hw.2⟩,
      fun hw => ⟨hw.1.1, hw.2⟩⟩
  rw [he]
  exact hb.of_isClosed_subset (hb.isClosed.inter hc) Set.inter_subset_left

def offerValue (x w : Ω → ℝ) : ℝ := ∑ i, x i * w i

/-- The matching sender payoff is the support function of the offer set. -/
def envelope (S : ℕ → ℝ) (x : Ω → ℝ) : ℝ := sSup (offerValue x '' offers Ω S)

lemma ScoreSpec.envelope_greatest (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1)
    (x : Ω → ℝ) : IsGreatest (offerValue x '' offers Ω S) (envelope S x) := by
  have hc : Continuous (offerValue x) := by
    unfold offerValue
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_apply i)
  obtain ⟨w, hw, hm⟩ := (H.offers_compact (Ω := Ω)).exists_isMaxOn
    ⟨_, H.constant_offer ha ha'⟩ hc.continuousOn
  have hg : IsGreatest (offerValue x '' offers Ω S) (offerValue x w) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hm hv
  have he : envelope S x = offerValue x w := hg.csSup_eq
  rw [he]
  exact hg

lemma ScoreSpec.envelope_ge (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1)
    (x : Ω → ℝ) {w : Ω → ℝ} (hw : w ∈ offers Ω S) :
    offerValue x w ≤ envelope S x :=
  (H.envelope_greatest ha ha' x).2 ⟨w, hw, rfl⟩

lemma ScoreSpec.envelope_pos (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1)
    {x : Ω → ℝ} (hx : x ∈ simplex Ω) : 0 < envelope S x := by
  have h := H.envelope_ge ha ha' x (H.constant_offer ha ha')
  rw [offerValue, ← Finset.sum_mul, hx.2, one_mul] at h
  exact (pow_pos ha _).trans_le h

lemma ScoreSpec.envelope_le_one (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1)
    {x : Ω → ℝ} (hx : x ∈ simplex Ω) : envelope S x ≤ 1 := by
  obtain ⟨w, hw, he⟩ := (H.envelope_greatest ha ha' x).1
  rw [← he, offerValue]
  exact (Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (hx.1 i) (H.offer_upper hw i)).trans_eq hx.2

lemma offerValue_mix (x y v : Ω → ℝ) (r s : ℝ) :
    offerValue (r • x + s • y) v = r * offerValue x v + s * offerValue y v := by
  simp only [offerValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

lemma ScoreSpec.envelope_convex (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1) :
    ConvexOn ℝ (simplex Ω) (envelope S) := by
  refine ⟨simplex_convex Ω, ?_⟩
  intro x _ y _ r s hr hs _
  obtain ⟨w, hw, he⟩ := (H.envelope_greatest ha ha' (r • x + s • y)).1
  rw [← he, offerValue_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left (H.envelope_ge ha ha' x hw) hr)
    (mul_le_mul_of_nonneg_left (H.envelope_ge ha ha' y hw) hs)

/-- The pairwise payoff assumption holds for all mixtures, including
    zero masses. No restriction on the support of either belief is used. -/
lemma ScoreSpec.envelope_pair (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1)
    {x y : Ω → ℝ} (hx : x ∈ simplex Ω) (hy : y ∈ simplex Ω)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    a * (r * envelope S x + s * envelope S y) ≤ envelope S (r • x + s • y) := by
  obtain ⟨v, hv, ex⟩ := (H.envelope_greatest ha ha' x).1
  obtain ⟨w, hw, ey⟩ := (H.envelope_greatest ha ha' y).1
  let z : Ω → ℝ := fun i => a * max (v i) (w i)
  have hz : z ∈ offers Ω S := H.max_offer ha ha' hv hw
  have hl : a * envelope S x ≤ offerValue x z := by
    rw [← ex]
    unfold offerValue
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm a]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_left (v i) (w i)) ha.le) (hx.1 i)
  have hu : a * envelope S y ≤ offerValue y z := by
    rw [← ey]
    unfold offerValue
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm a]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_right (v i) (w i)) ha.le) (hy.1 i)
  refine le_trans ?_ (H.envelope_ge ha ha' (r • x + s • y) hz)
  rw [offerValue_mix]
  calc
    _ = r * (a * envelope S x) + s * (a * envelope S y) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hl hr) (mul_le_mul_of_nonneg_left hu hs)

/-- If coordinate `k` is minimal, the sender payoff has an affine upper
    bound in that coordinate. Its expectation at a uniform prior is S_n/n. -/
lemma ScoreSpec.envelope_min_bound (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1)
    {x : Ω → ℝ} (hx : x ∈ simplex Ω) (k : Ω) (hk : ∀ i, x k ≤ x i) :
    envelope S x ≤ 1 + x k * (S (Fintype.card Ω) - (Fintype.card Ω : ℝ)) := by
  obtain ⟨w, hw, he⟩ := (H.envelope_greatest ha ha' x).1
  have hsum := hw.2 Finset.univ
  rw [Finset.card_univ] at hsum
  rw [← he, offerValue]
  calc
    _ ≤ ∑ i, (x i - x k + x k * w i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hp := mul_nonneg (sub_nonneg.mpr (hk i))
        (sub_nonneg.mpr (H.offer_upper hw i))
      linarith only [hp]
    _ = 1 - (Fintype.card Ω : ℝ) * x k + x k * (∑ i, w i) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hx.2, ← Finset.mul_sum]
      simp [nsmul_eq_mul]
    _ ≤ 1 - (Fintype.card Ω : ℝ) * x k + x k * S (Fintype.card Ω) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (hx.1 k))
    _ = _ := by ring

end Offers

end

end Disclosure



namespace Disclosure

open MeasureTheory Filter TopologicalSpace
open scoped Topology

noncomputable section

section FiniteEnvelope

/-- A sufficiently short extrapolation preserves all the inequalities
    whose slack is recorded by `p`, provided the tight ones stay tight. -/
lemma finite_slack_step {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, p i = 0 → q i = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 0 ≤ p i + t * (p i - q i) := by
  classical
  let U := Finset.univ.filter (fun i => 0 < q i)
  have aux : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ U, t ≤ p i / q i := by
    rcases U.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, ?_⟩
      simp [h]
    obtain ⟨i, hi, hm⟩ := Finset.exists_min_image U (fun i => p i / q i) h
    have hq : 0 < q i := (Finset.mem_filter.mp hi).2
    have hpi : 0 < p i := lt_of_le_of_ne (hp i)
      (fun he => hq.ne' (hz i he.symm))
    exact ⟨_, div_pos hpi hq, hm⟩
  obtain ⟨t, ht, hm⟩ := aux
  refine ⟨t, ht, fun i => ?_⟩
  have hle : t * q i ≤ p i := by
    rcases le_or_gt (q i) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le h).trans (hp i)
    · exact (le_div_iff₀ h).mp (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
  linarith only [hle, mul_nonneg ht.le (hp i)]

variable {Ω : Type*} {a : ℝ} {S : ℕ → ℝ}

/-- Slacks for the coordinate lower bounds and subset upper bounds. -/
def offerSlack (S : ℕ → ℝ) (w : Ω → ℝ) : Ω ⊕ Finset Ω → ℝ
  | .inl i => w i - (-1)
  | .inr t => S t.card - ∑ i ∈ t, w i

lemma offerSlack_iff (S : ℕ → ℝ) (w : Ω → ℝ) :
    w ∈ offers Ω S ↔ ∀ k, 0 ≤ offerSlack S w k := by
  constructor
  · intro hw k
    cases k with
    | inl i => exact sub_nonneg.mpr (hw.1 i)
    | inr t => exact sub_nonneg.mpr (hw.2 t)
  · intro h
    exact ⟨fun i => sub_nonneg.mp (h (.inl i)),
      fun t => sub_nonneg.mp (h (.inr t))⟩

lemma offerSlack_extend (S : ℕ → ℝ) (w v : Ω → ℝ) (t : ℝ)
    (k : Ω ⊕ Finset Ω) :
    offerSlack S (fun i => w i + t * (w i - v i)) k =
      offerSlack S w k + t * (offerSlack S w k - offerSlack S v k) := by
  cases k with
  | inl i =>
    simp only [offerSlack]
    ring
  | inr s =>
    simp only [offerSlack, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    ring

variable [Fintype Ω]

lemma offerValue_extend (x w v : Ω → ℝ) (t : ℝ) :
    offerValue x (fun i => w i + t * (w i - v i)) =
      offerValue x w + t * (offerValue x w - offerValue x v) := by
  unfold offerValue
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Every feasible offer sharing the tight inequalities of a maximizer
    is also a maximizer. -/
lemma ScoreSpec.envelope_replace (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1)
    {x w v : Ω → ℝ} (hw : w ∈ offers Ω S) (he : offerValue x w = envelope S x)
    (hv : v ∈ offers Ω S)
    (hz : ∀ k, offerSlack S w k = 0 → offerSlack S v k = 0) :
    offerValue x v = envelope S x := by
  refine le_antisymm (H.envelope_ge ha ha' x hv) ?_
  obtain ⟨t, ht, hs⟩ := finite_slack_step (offerSlack S w) (offerSlack S v)
    ((offerSlack_iff S w).mp hw) hz
  have hu : (fun i => w i + t * (w i - v i)) ∈ offers Ω S := by
    apply (offerSlack_iff S _).mpr
    intro k
    rw [offerSlack_extend]
    exact hs k
  have hb := H.envelope_ge ha ha' x hu
  rw [offerValue_extend, he] at hb
  by_contra h
  exact (lt_add_of_pos_right (envelope S x)
    (mul_pos ht (sub_pos.mpr (lt_of_not_ge h)))).not_ge hb

/-- A finite maximum of linear forms suffices on the entire ambient space.
    Choose one representative for each realized set of tight inequalities. -/
theorem ScoreSpec.envelope_piecewise (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1) :
    ∃ W : Finset (Ω → ℝ), ∀ x : Ω → ℝ,
      IsGreatest (offerValue x '' (W : Set (Ω → ℝ))) (envelope S x) := by
  classical
  let act : (Ω → ℝ) → Set (Ω ⊕ Finset Ω) := fun w => {k | offerSlack S w k = 0}
  let A := act '' offers Ω S
  letI : Fintype ↥A := Fintype.ofFinite _
  have hex (q : ↥A) : ∃ w ∈ offers Ω S, act w = q.val := q.property
  let rep : ↥A → Ω → ℝ := fun q => (hex q).choose
  have hr (q : ↥A) : rep q ∈ offers Ω S ∧ act (rep q) = q.val :=
    (hex q).choose_spec
  refine ⟨Finset.univ.image rep, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨w, hw, he⟩ := (H.envelope_greatest ha ha' x).1
    let q : ↥A := ⟨act w, ⟨w, hw, rfl⟩⟩
    have hmem : rep q ∈ Finset.univ.image rep :=
      Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    refine ⟨rep q, hmem, H.envelope_replace ha ha' hw he (hr q).1 ?_⟩
    intro k hk
    change k ∈ act (rep q)
    rw [(hr q).2]
    exact hk
  · rintro _ ⟨w, hw, rfl⟩
    change w ∈ Finset.univ.image rep at hw
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hw
    exact H.envelope_ge ha ha' x (hr q).1

lemma ScoreSpec.envelope_continuous (H : ScoreSpec a S) (ha : 0 < a) (ha' : a < 1) :
    Continuous (envelope S : (Ω → ℝ) → ℝ) := by
  obtain ⟨W, hW⟩ := H.envelope_piecewise (Ω := Ω) ha ha'
  have hc (w : Ω → ℝ) : Continuous (fun x : Ω → ℝ => offerValue x w) := by
    unfold offerValue
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).mul continuous_const
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨w, hw, he⟩ := (hW x).1
    have ho : IsOpen {y : Ω → ℝ | b < offerValue y w} :=
      isOpen_lt continuous_const (hc w)
    have hev : ∀ᶠ y in 𝓝 x, b < offerValue y w :=
      ho.mem_nhds (show b < offerValue x w by rw [he]; exact hb)
    exact hev.mono fun y hy => hy.trans_le ((hW y).2 ⟨w, hw, rfl⟩)
  · intro b hb
    have hev : ∀ᶠ y in 𝓝 x, ∀ w : ↥W, offerValue y w.val < b := by
      apply Filter.eventually_all.mpr
      intro w
      have ho : IsOpen {y : Ω → ℝ | offerValue y w.val < b} :=
        isOpen_lt (hc w.val) continuous_const
      exact ho.mem_nhds (((hW x).2 ⟨w.val, w.property, rfl⟩).trans_lt hb)
    refine hev.mono ?_
    intro y hy
    obtain ⟨w, hw, he⟩ := (hW y).1
    rw [← he]
    exact hy ⟨w, hw⟩

end FiniteEnvelope

section Laws

/-- The complement of the support is covered by countably many null
    basis elements. This applies to every Borel law on a finite simplex. -/
lemma ae_support_points {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) :
    ∀ᵐ x ∂μ, ∀ U : Set X, IsOpen U → x ∈ U → μ U ≠ 0 := by
  obtain ⟨B, hB, _, hb⟩ := TopologicalSpace.exists_countable_basis X
  let Z : Set (Set X) := {V | V ∈ B ∧ μ V = 0}
  have hZ : Z.Countable := hB.mono fun _ h => h.1
  have hnull : μ (⋃ V : ↥Z, V.val) = 0 := by
    letI : Countable ↥Z := hZ.to_subtype
    apply measure_iUnion_null
    intro V
    exact V.property.2
  refine ae_iff.mpr (measure_mono_null ?_ hnull)
  intro x hx
  by_contra h
  apply hx
  intro U hU hxu hu
  obtain ⟨V, hv, hxv, hsub⟩ := hb.mem_nhds_iff.mp (hU.mem_nhds hxu)
  let W : ↥Z := ⟨V, hv, measure_mono_null hsub hu⟩
  exact h (Set.mem_iUnion.mpr ⟨W, hxv⟩)

namespace Problem

variable {Ω : Type*} [Fintype Ω] {m : ℕ} {M : ℝ} (P : Problem Ω m M)

/-- Realize a finite collection of posterior weights as a probability
    measure, with all three blocks of the joint expectation specified. -/
lemma realize_finite {J : Type*} [Fintype J] (x : J → Posterior Ω) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hm : (∑ j, w j) = 1) :
    ∃ μ : Measure (Posterior Ω), IsProbabilityMeasure μ ∧
      (P.mean μ).1 = (∑ j, w j • (x j).val) ∧
      (∀ i, (P.mean μ).2.1 i = ∑ j, w j * P.f i (x j).val) ∧
      (P.mean μ).2.2 = ∑ j, w j * P.u (x j).val := by
  classical
  let R : Set (Statistics Ω m) :=
    {z | ∃ μ : Measure (Posterior Ω), IsProbabilityMeasure μ ∧ P.mean μ = z}
  have hsub : Set.range P.data ⊆ R := by
    rintro _ ⟨y, rfl⟩
    exact ⟨Measure.dirac y, inferInstance, by simp [mean]⟩
  have hconv : Convex ℝ R := by
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ r s hr hs hrs
    letI : IsProbabilityMeasure μ := hμ
    letI : IsProbabilityMeasure ν := hν
    exact ⟨blend r s μ ν, blend_probability μ ν hr hs hrs, P.mean_blend μ ν hr hs⟩
  have hz : (∑ j, w j • P.data (x j)) ∈ convexHull ℝ (Set.range P.data) := by
    let e := (Fintype.equivFin J).symm
    exact mem_convexHull_iff_exists_fintype.mpr
      ⟨Fin (Fintype.card J), inferInstance, fun i => w (e i),
        fun i => P.data (x (e i)), fun i => hw (e i), (e.sum_comp w).trans hm,
        fun i => ⟨x (e i), rfl⟩, e.sum_comp (fun j => w j • P.data (x j))⟩
  obtain ⟨μ, hμ, he⟩ := convexHull_min hsub hconv hz
  have hp := congrArg (LinearMap.fst ℝ (Ω → ℝ) ((Fin m → ℝ) × ℝ)) he
  rw [map_sum] at hp
  have hs := congrArg (LinearMap.snd ℝ (Ω → ℝ) ((Fin m → ℝ) × ℝ)) he
  rw [map_sum] at hs
  change (P.mean μ).2 = ∑ j, w j • (P.data (x j)).2 at hs
  have hc := congrArg (LinearMap.fst ℝ (Fin m → ℝ) ℝ) hs
  rw [map_sum] at hc
  change (P.mean μ).2.1 = ∑ j, w j • (P.data (x j)).2.1 at hc
  have hu := congrArg (LinearMap.snd ℝ (Fin m → ℝ) ℝ) hs
  rw [map_sum] at hu
  refine ⟨μ, hμ, hp, ?_, hu⟩
  intro i
  rw [hc, Finset.sum_apply]
  rfl

/-- An affine payoff bound valid almost surely can be evaluated at the
    prior. The proof uses the joint expectation in the definition of A and B. -/
lemma affine_mean_bound (μ : Measure (Posterior Ω)) [IsProbabilityMeasure μ]
    (k : Ω) (b d : ℝ) (hu : ∀ᵐ x ∂μ, P.u x.val ≤ b + x.val k * d) :
    (P.mean μ).2.2 ≤ b + (P.mean μ).1 k * d := by
  let L : Statistics Ω m →L[ℝ] ℝ :=
    { toFun := fun z => z.2.2 - z.1 k * d
      map_add' := by
        intro x y
        change x.2.2 + y.2.2 - (x.1 k + y.1 k) * d =
          x.2.2 - x.1 k * d + (y.2.2 - y.1 k * d)
        ring
      map_smul' := by
        intro r x
        change r * x.2.2 - r * x.1 k * d = r * (x.2.2 - x.1 k * d)
        ring
      cont := by
        change Continuous (fun z : Statistics Ω m => z.2.2 - z.1 k * d)
        fun_prop }
  have hh : ∀ᵐ x ∂μ, L (P.data x) ≤ b :=
    hu.mono fun x hx => sub_le_iff_le_add.mpr hx
  have hi := P.integrable_data μ
  have hle : (∫ x, L (P.data x) ∂μ) ≤ ∫ _ : Posterior Ω, b ∂μ :=
    integral_mono_ae (L.integrable_comp hi) (integrable_const b) hh
  have he : (∫ x, L (P.data x) ∂μ) = L (P.mean μ) := by
    unfold mean
    exact L.integral_comp_comm hi
  rw [he] at hle
  have hb : L (P.mean μ) ≤ b := by simpa using hle
  exact sub_le_iff_le_add.mp hb

end Problem

end Laws

section MatchingInstance

lemma discount_bounds {M : ℝ} (hM : 1 < M) : 0 < M⁻¹ ∧ M⁻¹ < 1 := by
  have hp : 0 < M := zero_lt_one.trans hM
  refine ⟨inv_pos.mpr hp, ?_⟩
  rw [← one_div, div_lt_iff₀ hp, one_mul]
  exact hM

def uniformPrior (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Posterior Ω := by
  have hn : 0 < Fintype.card Ω := Fintype.card_pos
  have hp : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast hn
  refine ⟨fun _ => (Fintype.card Ω : ℝ)⁻¹, fun _ => (inv_pos.mpr hp).le, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']

variable {Ω : Type*} [Fintype Ω] {a M : ℝ} {S : ℕ → ℝ} {m : ℕ}

def pureBelief [DecidableEq Ω] (j : Ω) : Posterior Ω :=
  ⟨fun i => if j = i then 1 else 0,
    fun i => by by_cases h : j = i <;> simp [h], by simp⟩

lemma ScoreSpec.envelope_pure [DecidableEq Ω] (H : ScoreSpec a S)
    (ha : 0 < a) (ha' : a < 1) (j : Ω) : envelope S (pureBelief j).val = 1 := by
  refine le_antisymm (H.envelope_le_one ha ha' (pureBelief j).property) ?_
  obtain ⟨w, hw, he⟩ := H.vertex_offer ha j
  have h := H.envelope_ge ha ha' (pureBelief j).val hw
  simpa [offerValue, pureBelief, ite_mul, he] using h

variable [Nonempty Ω]

/-- The distinguished coordinate is required to be weakly smaller than
    each other coordinate. All m costs are linear and bind at the uniform prior. -/
def extremalProblem (e : Option (Fin m) ≃ Ω) (hM : 1 < M)
    (H : ScoreSpec M⁻¹ S) : Problem Ω m M := by
  have hp : 0 < M := zero_lt_one.trans hM
  have ha := (discount_bounds hM).1
  have ha' := (discount_bounds hM).2
  refine
    { prior := uniformPrior Ω
      u := envelope S
      f := fun i x => x (e none) - x (e (some i))
      c := fun _ => 0
      nonneg := fun x hx => (H.envelope_pos ha ha' hx).le
      usc := ?_
      continuous_cost := ?_
      convex_cost := ?_
      pair := ?_ }
  · intro t
    have hc : Continuous (fun x : Posterior Ω => envelope S x.val) :=
      (H.envelope_continuous (Ω := Ω) ha ha').comp continuous_subtype_val
    exact isOpen_lt hc continuous_const
  · intro i
    have hv : Continuous (fun x : Posterior Ω => x.val) := continuous_subtype_val
    have heval (k : Ω) : Continuous (fun y : Ω → ℝ => y k) := continuous_apply k
    exact ((heval (e none)).comp hv).sub ((heval (e (some i))).comp hv)
  · intro i
    refine ⟨simplex_convex Ω, ?_⟩
    intro x _ y _ r s _ _ _
    change r * x (e none) + s * y (e none) -
        (r * x (e (some i)) + s * y (e (some i))) ≤
      r * (x (e none) - x (e (some i))) + s * (y (e none) - y (e (some i)))
    exact le_of_eq (by ring)
  · intro x hx y hy l hl
    apply (inv_mul_le_iff₀ hp).mp
    exact H.envelope_pair ha ha' hx hy hl.1 (sub_nonneg.mpr hl.2)

/-- Full disclosure attains the global payoff ceiling. -/
theorem extremal_ante (e : Option (Fin m) ≃ Ω) (hM : 1 < M)
    (H : ScoreSpec M⁻¹ S) : IsGreatest (extremalProblem e hM H).antePayoffs 1 := by
  classical
  let P := extremalProblem e hM H
  let p := uniformPrior Ω
  have ha := (discount_bounds hM).1
  have ha' := (discount_bounds hM).2
  change IsGreatest P.antePayoffs 1
  constructor
  · obtain ⟨μ, hμ, hp, hf, hu⟩ := P.realize_finite (fun j : Ω => pureBelief j)
      p.val p.property.1 p.property.2
    have hmom (k : Ω) : (∑ j, p.val j * (pureBelief j).val k) = p.val k := by
      simp [pureBelief, mul_ite]
    refine ⟨μ, hμ, ?_, ?_, ?_⟩
    · rw [hp]
      funext k
      rw [Finset.sum_apply]
      exact hmom k
    · intro i
      rw [hf i]
      change (∑ j, p.val j * ((pureBelief j).val (e none) -
        (pureBelief j).val (e (some i)))) ≤ 0
      simp only [mul_sub, Finset.sum_sub_distrib, hmom]
      exact sub_nonpos.mpr le_rfl
    · rw [hu]
      change (∑ j, p.val j * envelope S (pureBelief j).val) = 1
      simp only [H.envelope_pure ha ha', mul_one]
      exact p.property.2
  · rintro v ⟨μ, hμ, _, _, rfl⟩
    letI : IsProbabilityMeasure μ := hμ
    have hu : ∀ᵐ x ∂μ, P.u x.val ≤ 1 + x.val (e none) * 0 :=
      Filter.Eventually.of_forall fun x => by
        rw [mul_zero, add_zero]
        exact H.envelope_le_one ha ha' x.property
    simpa only [mul_zero, add_zero] using P.affine_mean_bound μ (e none) 1 0 hu

/-- Every ex post law is bounded by the same affine majorant on its
    support. Transferring full revelation attains that majorant at the prior. -/
theorem extremal_post (e : Option (Fin m) ≃ Ω) (hM : 1 < M)
    (H : ScoreSpec M⁻¹ S) :
    IsGreatest (extremalProblem e hM H).postPayoffs
      (S (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
  let P := extremalProblem e hM H
  have ha := (discount_bounds hM).1
  have ha' := (discount_bounds hM).2
  have hcard : Fintype.card Ω = m + 1 := by
    simpa using (Fintype.card_congr e).symm
  have hub (v : ℝ) (hv : v ∈ P.postPayoffs) :
      v ≤ S (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    obtain ⟨μ, hμ, hp, hf, rfl⟩ := hv
    letI : IsProbabilityMeasure μ := hμ
    let d := S (Fintype.card Ω) - (Fintype.card Ω : ℝ)
    have hu : ∀ᵐ x ∂μ, P.u x.val ≤ 1 + x.val (e none) * d := by
      refine (ae_support_points μ).mono ?_
      intro x hx
      refine H.envelope_min_bound ha ha' x.property (e none) ?_
      intro j
      obtain ⟨o, rfl⟩ := e.surjective j
      cases o with
      | none => exact le_rfl
      | some i =>
        have hi := hf x hx i
        change x.val (e none) - x.val (e (some i)) ≤ 0 at hi
        exact sub_nonpos.mp hi
    have h := P.affine_mean_bound μ (e none) 1 d hu
    rw [hp] at h
    refine h.trans_eq ?_
    change 1 + (Fintype.card Ω : ℝ)⁻¹ *
      (S (Fintype.card Ω) - (Fintype.card Ω : ℝ)) = _
    rw [hcard]
    have hn : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_sub, inv_mul_cancel₀ hn, div_eq_mul_inv]
    ring
  obtain ⟨v, hv, hl⟩ := P.transfer (P.retains_score hM H) (extremal_ante e hM H).1
  rw [mul_one] at hl
  have he := le_antisymm (hub v hv) hl
  rw [he] at hv
  refine ⟨hv, ?_⟩
  intro w hw
  exact hub w hw

end MatchingInstance

universe w

/-- The sharp bound is attained in every universe of finite state spaces. -/
theorem sharp_maximum {m : ℕ} {M : ℝ} (hM : 1 < M) :
    IsGreatest (ratios.{w} m M) (((m + 1 : ℕ) : ℝ) / sharpScore M⁻¹ (m + 1)) := by
  constructor
  · let Ω := ULift.{w} (Option (Fin m))
    let e : Option (Fin m) ≃ Ω := Equiv.ulift.symm
    have hd := discount_bounds hM
    have H := sharpScore_spec hd.1 hd.2
    let P := extremalProblem e hM H
    have hgA := extremal_ante e hM H
    have hgB := extremal_post e hM H
    have hA : P.A = 1 := hgA.csSup_eq
    have hB : P.B = sharpScore M⁻¹ (m + 1) / ((m + 1 : ℕ) : ℝ) := hgB.csSup_eq
    refine ⟨Ω, inferInstance, P, ⟨1, hgA.1⟩, ?_, ?_⟩
    · rw [hB]
      exact div_pos (H.positive hd.1 _ (by omega)) (by positivity)
    · rw [hA, hB, one_div, inv_div]
  · intro q hq
    exact sharp_upper.{w} hM q hq

lemma ScoreSpec.three {a : ℝ} {S : ℕ → ℝ} (H : ScoreSpec a S) :
    S 3 = a + 2 * a ^ 2 := by
  have h2 : S 2 = a * (1 + 1) := by
    obtain ⟨i, j, hi, hj, hij, he⟩ := H.split 2 (by decide)
    rw [he, show i = 1 by omega, show j = 1 by omega, H.one]
  obtain ⟨i, j, hi, hj, hij, he⟩ := H.split 3 (by decide)
  have hc : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [he, H.one, h2]
    ring
  · rw [he, H.one, h2]
    ring

theorem two_constraints {M : ℝ} (hM : 1 < M) :
    sSup (ratios.{w} 2 M) = 3 * M ^ 2 / (M + 2) := by
  have hd := discount_bounds hM
  have H := sharpScore_spec hd.1 hd.2
  have h3 := H.positive hd.1 3 (by decide)
  have hp : 0 < M := zero_lt_one.trans hM
  have hb : 0 < M + 2 := by linarith
  rw [(sharp_maximum.{w} (m := 2) hM).csSup_eq]
  change ((3 : ℕ) : ℝ) / sharpScore M⁻¹ 3 = _
  rw [div_eq_div_iff h3.ne' hb.ne', H.three]
  field_simp
  <;> ring

end

end Disclosure

open Disclosure

universe r

/-- The optimal-value comparison for the disclosure constraints of
    Babichenko, Talgam-Cohen and Zabarnyi. Both optimization problems
    range over unrestricted Borel probability laws for the same primitives.
    The maximum across instances has a strict gap from M^m. -/
theorem resolution (m : ℕ) (M : ℝ) (hm : 2 ≤ m) (hM : 1 < M) :
    let n := m + 1
    let a := M⁻¹
    IsGreatest (ratios.{r} m M) ((n : ℝ) / sharpScore a n) ∧
      sSup (ratios.{r} m M) = (n : ℝ) / sharpScore a n ∧
      sSup (ratios.{r} m M) < M ^ m ∧
      ∃ h : ℕ, 2 ^ h ≤ n ∧ n < 2 ^ (h + 1) ∧
        sharpScore a n = if 1 / 2 ≤ a then
          ((2 : ℝ) ^ (h + 1) - (n : ℝ)) * a ^ h +
            2 * ((n : ℝ) - (2 : ℝ) ^ h) * a ^ (h + 1)
        else (∑ j ∈ Finset.range (n - 2), a ^ (j + 1)) + 2 * a ^ (n - 1) := by
  dsimp only
  have hg := sharp_maximum.{r} (m := m) hM
  obtain ⟨h, hl, hu⟩ := exists_level (n := m + 1) (by omega)
  refine ⟨hg, hg.csSup_eq, sup_ratios_lt.{r} hm hM, h, hl, hu, ?_⟩
  exact sharpScore_formula (discount_bounds hM).2 (by omega) hl hu

#print axioms resolution

