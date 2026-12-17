import Model
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open FE094
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

private def ways (i : X) : ℕ := 2 ^ (3 - i.val)

private def winning (i : X) : Finset (Finset X) :=
  Finset.univ.filter fun s => i ∈ s ∧ ∀ j ∈ s, i ≤ j

private lemma winning_card : ∀ i : X, (winning i).card = ways i := by
  decide

private lemma separated : ∀ a : X, ∃ b c : X,
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    ((a < b ∧ b < c) ∨ (c < b ∧ b < a)) := by
  decide

private lemma pair_bound : ∀ i j k : X, i ≠ j → j ≠ k →
    (j < i ∨ j < k) → ways i + ways k ≤ 10 := by
  decide

open scoped Classical

private def score (i : X) : ℝ := (ways i : ℝ) * (1 / 15)

private lemma four (f : X → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
  rw [show (Finset.univ : Finset X) = {0, 1, 2, 3} by decide]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton] <;> decide

private lemma score_sum : ∑ i, score i = 1 := by
  rw [four]
  norm_num [score, show ways 0 = 8 from rfl, show ways 1 = 4 from rfl,
    show ways 2 = 2 from rfl, show ways 3 = 1 from rfl]

private lemma menu_prob : IsProbability uniformMenu := by
  constructor
  · intro A
    norm_num [uniformMenu]
  · have hc : (Finset.univ : Finset Menu).card = 15 := by
      rw [← show ((Finset.univ : Finset (Finset X)).erase ∅).card = 15 by decide]
      refine Finset.card_bij (fun A _ => A.val) ?_ ?_ ?_
      · intro A _
        exact Finset.mem_erase.mpr ⟨A.property.ne_empty, Finset.mem_univ _⟩
      · intro A _ B _ h
        exact Subtype.ext h
      · intro s hs
        exact ⟨⟨s, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1⟩,
          Finset.mem_univ _, rfl⟩
    unfold uniformMenu
    rw [Finset.sum_const, hc, nsmul_eq_mul]
    norm_num

private lemma deterministic (r : Ranking) (x : X) :
    (∑ A : Menu, if Chooses r A x then uniformMenu A else 0) = score (r x) := by
  have hc : ((Finset.univ : Finset Menu).filter fun A => Chooses r A x).card =
      ways (r x) := by
    rw [← winning_card]
    unfold winning
    refine Finset.card_bij (fun A _ => A.val.image r) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hx, h⟩ := (Finset.mem_filter.mp hA).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
      intro j hj
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      exact h y hy
    · intro A _ B _ h
      apply Subtype.ext
      simpa [Finset.image_image, Function.comp_def] using
        congrArg (Finset.image r.symm) h
    · intro s hs
      obtain ⟨hx, h⟩ := (Finset.mem_filter.mp hs).2
      have hx' : x ∈ s.image r.symm :=
        Finset.mem_image.mpr ⟨r x, hx, r.symm_apply_apply x⟩
      refine ⟨⟨s.image r.symm, ⟨x, hx'⟩⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx', ?_⟩
        intro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        simpa using h j hj
      · change (s.image r.symm).image r = s
        simp [Finset.image_image, Function.comp_def]
  unfold uniformMenu score
  rw [← Finset.sum_filter, Finset.sum_const, hc, nsmul_eq_mul]

private lemma marginal (p : Ranking → ℝ) (x : X) :
    choiceMarginal uniformMenu p x = ∑ r : Ranking, p r * score (r x) := by
  unfold choiceMarginal
  simp_rw [deterministic]

private lemma total (p : Ranking → ℝ) (f : X → ℝ) :
    (∑ x : X, ∑ r : Ranking, p r * f (r x)) =
      (∑ r, p r) * ∑ i, f i := by
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.mul_sum, Equiv.sum_comp r f]

private lemma symmetry (p : Ranking → ℝ) (f : X → ℝ) (x y : X)
    (h : ∀ r : Ranking, p ((Equiv.swap x y).trans r) = p r) :
    (∑ r : Ranking, p r * f (r x)) = ∑ r : Ranking, p r * f (r y) := by
  let s := Equiv.swap x y
  let e : Ranking ≃ Ranking :=
    { toFun := fun r => s.trans r
      invFun := fun r => s.symm.trans r
      left_inv := by
        intro r
        apply Equiv.ext
        intro i
        exact congrArg r (s.apply_symm_apply i)
      right_inv := by
        intro r
        apply Equiv.ext
        intro i
        exact congrArg r (s.symm_apply_apply i) }
  refine Fintype.sum_equiv e _ _ ?_
  intro r
  change p r * f (r x) =
    p ((Equiv.swap x y).trans r) * f (r ((Equiv.swap x y) y))
  rw [h, Equiv.swap_apply_right]

private lemma uniform_prob : IsProbability uniformRanking := by
  constructor
  · intro r
    norm_num [uniformRanking]
  · unfold uniformRanking
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [Ranking, X, Fintype.card_perm, Nat.factorial]

private lemma uniform_eval (f : X → ℝ) (x : X) :
    (∑ r : Ranking, uniformRanking r * f (r x)) = (∑ i, f i) / 4 := by
  have hs (y : X) :
      (∑ r : Ranking, uniformRanking r * f (r y)) =
        ∑ r : Ranking, uniformRanking r * f (r x) :=
    symmetry uniformRanking f y x (fun _ => rfl)
  have h := total uniformRanking f
  rw [four, hs 0, hs 1, hs 2, hs 3, uniform_prob.2] at h
  linarith

private lemma top_prob : IsProbability topLaw := by
  constructor
  · intro r
    unfold topLaw
    split <;> norm_num
  · calc
      (∑ r : Ranking, topLaw r) =
          ∑ r : Ranking, uniformRanking r * (if r 0 = 0 then 4 else 0) := by
            apply Finset.sum_congr rfl
            intro r _
            unfold uniformRanking topLaw
            split <;> norm_num
      _ = 1 := by
        refine (uniform_eval (fun i => if i = 0 then 4 else 0) 0).trans ?_
        rw [four]
        norm_num [show (1 : X) ≠ 0 by decide, show (2 : X) ≠ 0 by decide,
          show (3 : X) ≠ 0 by decide]

private lemma top_rat :
    Rationalizes uniformMenu counterexampleChoice topLaw := by
  refine ⟨top_prob, ?_⟩
  intro x
  rw [marginal]
  have hz : (∑ r : Ranking, topLaw r * score (r 0)) = 8 / 15 := by
    calc
      _ = ∑ r : Ranking, topLaw r * score 0 := by
        apply Finset.sum_congr rfl
        intro r _
        by_cases h : r 0 = 0
        · rw [h]
        · simp [topLaw, h]
      _ = 8 / 15 := by
        rw [← Finset.sum_mul, top_prob.2, one_mul]
        norm_num [score, show ways 0 = 8 from rfl]
  by_cases hx : x = 0
  · subst x
    simpa [counterexampleChoice] using hz
  rw [show counterexampleChoice x = 7 / 45 by simp [counterexampleChoice, hx]]
  have hs (y : X) (hy : y ≠ 0) :
      (∑ r : Ranking, topLaw r * score (r y)) =
        ∑ r : Ranking, topLaw r * score (r x) := by
    apply symmetry
    intro r
    simp [topLaw, Equiv.swap_apply_of_ne_of_ne (Ne.symm hy) (Ne.symm hx)]
  have h := total topLaw score
  rw [four, hz, hs 1 (by decide), hs 2 (by decide), hs 3 (by decide),
    top_prob.2, score_sum] at h
  linarith

private lemma consistent_of_rat {ν : X → ℝ} {p : Ranking → ℝ}
    (hr : Rationalizes uniformMenu ν p) : Consistent uniformMenu ν := by
  refine ⟨menu_prob, ⟨?_, ?_⟩, p, hr⟩
  · intro x
    rw [← hr.2 x, marginal]
    apply Finset.sum_nonneg
    intro r _
    unfold score
    exact mul_nonneg (hr.1.1 r) (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
  · calc
      (∑ x, ν x) = ∑ x : X, ∑ r : Ranking, p r * score (r x) :=
        Finset.sum_congr rfl fun x _ => (hr.2 x).symm.trans (marginal p x)
      _ = 1 := by rw [total, hr.1.2, score_sum, one_mul]

private lemma perturb (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    FullSupport (perturbedLaw ε) ∧
    Rationalizes uniformMenu (perturbedChoice ε) (perturbedLaw ε) := by
  have hp : FullSupport (perturbedLaw ε) := by
    intro r
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr he1.le) (top_prob.1 r))
      (mul_pos he (by norm_num [uniformRanking]))
  refine ⟨hp, ⟨fun r => (hp r).le, ?_⟩, ?_⟩
  · unfold perturbedLaw
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      top_prob.2, uniform_prob.2]
    ring
  · intro x
    have hu := uniform_eval score x
    rw [score_sum] at hu
    rw [marginal, perturbedChoice, ← top_rat.2 x, marginal, ← hu,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    unfold perturbedLaw
    ring

private lemma no_axis (ν : X → ℝ)
    (hν : ∀ x : X, x ≠ 0 → 2 / 3 < ν 0 + ν x) :
    ¬ CommonAxisRationalizable uniformMenu ν := by
  rintro ⟨a, p, ⟨⟨hp, hs⟩, hm⟩, hsp⟩
  obtain ⟨b, c, hd⟩ := separated (a 0)
  obtain ⟨y, rfl⟩ := a.surjective b
  obtain ⟨x, rfl⟩ := a.surjective c
  obtain ⟨h0, hy, hx, ho⟩ := hd
  apply (hν x (fun e => hx (congrArg a e))).not_ge
  rw [← hm 0, ← hm x, marginal, marginal, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ r : Ranking, p r * (2 / 3) := by
      apply Finset.sum_le_sum
      intro r _
      rw [← mul_add]
      rcases (hp r).eq_or_lt with he | he
      · simp [← he]
      apply mul_le_mul_of_nonneg_left _ (hp r)
      have hv : r y < r 0 ∨ r y < r x := by
        rcases ho with ⟨u, v⟩ | ⟨u, v⟩
        · exact hsp r he 0 y x u v
        · exact (hsp r he x y 0 u v).symm
      have hc := pair_bound (r 0) (r y) (r x)
        (fun e => h0 (congrArg a (r.injective e)))
        (fun e => hy (congrArg a (r.injective e))) hv
      have hr : (ways (r 0) : ℝ) + (ways (r x) : ℝ) ≤ 10 := by
        exact_mod_cast hc
      unfold score
      linarith
    _ = 2 / 3 := by rw [← Finset.sum_mul, hs, one_mul]

/-- Four alternatives with full-support menu probabilities suffice to disprove
universal common-axis rationalizability. The explicit counterexample remains
impossible under sufficiently small positive uniform-ranking perturbations,
which give the unrestricted rationalization full support. -/
theorem resolution :
    FullSupport uniformMenu ∧
    Consistent uniformMenu counterexampleChoice ∧
    Rationalizes uniformMenu counterexampleChoice topLaw ∧
    ¬ CommonAxisRationalizable uniformMenu counterexampleChoice ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < δ →
        FullSupport (perturbedLaw ε) ∧
        Consistent uniformMenu (perturbedChoice ε) ∧
        Rationalizes uniformMenu (perturbedChoice ε) (perturbedLaw ε) ∧
        ¬ CommonAxisRationalizable uniformMenu (perturbedChoice ε)) := by
  refine ⟨fun _ => by norm_num [uniformMenu], consistent_of_rat top_rat,
    top_rat, ?_, 2 / 17, by norm_num, by norm_num, ?_⟩
  · apply no_axis
    intro x hx
    norm_num [counterexampleChoice, hx]
  · intro ε he hδ
    obtain ⟨hf, hr⟩ := perturb ε he (by linarith)
    refine ⟨hf, consistent_of_rat hr, hr, no_axis _ ?_⟩
    intro x hx
    simp [perturbedChoice, counterexampleChoice, hx]
    ring_nf
    linarith only [hδ]

#print axioms resolution
