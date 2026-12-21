
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith

namespace Temporal

/-- The contribution of one item to the proportional deficit. -/
noncomputable def loss {ι : Type*} [DecidableEq ι] (N u : ℝ) (a i : ι) : ℝ :=
  u / N - (if a = i then u else 0)

/-- The signed improvement offered by correcting this particular item. -/
def gain {ι : Type*} [DecidableEq ι] (u : ℝ) (a i : ι) : ℝ :=
  if a = i then -u else u

/-- A row of centered increments supports a deficit increment and a correction
at the old rank s. The second condition handles every possible new minimum. -/
def Fits {ι : Type*} [LinearOrder ι] (x : ι → ℝ) (s : ι) (d c : ℝ) : Prop :=
  d ≤ x s ∧ ∀ r, d ≤ x r ∨ (s ≤ r ∧ d - c ≤ x r)

theorem Fits.of_le {ι : Type*} [LinearOrder ι] {x : ι → ℝ} {s : ι} {d c : ℝ}
    (h : ∀ r, d ≤ x r) : Fits x s d c :=
  ⟨h s, fun r => Or.inl (h r)⟩

/-- The two simultaneous bounds propagate through one unsorted update.
D is the old deficit, M the old correction, and M' the new correction. -/
theorem Fits.advance {ι : Type*} [LinearOrder ι] {h x : ι → ℝ} {s : ι}
    {D M d c M' : ℝ} (hs : Fits x s d c) (hh : Monotone h)
    (hd : D ≤ h s) (hc : ∀ r, D - M ≤ h r)
    (hm : M ≤ M') (hg : c ≤ M') :
    D + d ≤ h s + x s ∧ ∀ r, D + d - M' ≤ h r + x r := by
  refine ⟨add_le_add hd hs.1, fun r => ?_⟩
  rcases hs.2 r with hk | ⟨hsr, hk⟩
  · linarith only [hc r, hk, hm]
  · linarith only [hd, hh hsr, hk, hg]

theorem loss_lower {ι : Type*} [DecidableEq ι] (N : ℝ) (p r : ι)
    {u : ℝ} (hu : u ≤ 0) : u / N ≤ loss N u p r := by
  by_cases hp : p = r
  · simp only [loss, ite_eq_left hp]
    linarith
  · simp [loss, hp]

/-- A signed column admits centered rank increments fixed before the rank
bijection is chosen. After that choice a single actual recipient works for
all agents, including agents with negative value in a mixed column. -/
theorem signed_column {ι : Type*} [LinearOrder ι]
    (lo hi : ι) (hlo : ∀ r, lo ≤ r) (hhi : ∀ r, r ≤ hi)
    (N : ℝ) (hN : 0 < N) (v : ι → ℝ) :
    ∃ (p : ι) (w : ι → ℝ), ∀ e : ι ≃ ι, ∃ a : ι, ∀ i : ι,
      Fits (fun r => loss N (w i) p r) (e i) (loss N (v i) a i) (gain (v i) a i) := by
  classical
  by_cases pos : ∃ k, 0 < v k
  · obtain ⟨k, hk⟩ := pos
    refine ⟨hi, fun i => max (v i) 0, ?_⟩
    intro e
    obtain ⟨a, ha, hkeep⟩ : ∃ a, 0 < v a ∧ (0 < v (e.symm hi) → a = e.symm hi) := by
      by_cases ht : 0 < v (e.symm hi)
      · exact ⟨e.symm hi, ht, fun _ => rfl⟩
      · exact ⟨k, hk, fun h => False.elim (ht h)⟩
    refine ⟨a, ?_⟩
    intro i
    change Fits (fun r => loss N (max (v i) 0) hi r) (e i)
      (loss N (v i) a i) (gain (v i) a i)
    by_cases hv : 0 < v i
    · rw [max_eq_left hv.le]
      by_cases hai : a = i
      · apply Fits.of_le
        intro r
        by_cases hr : hi = r
        · simp only [loss, ite_eq_left hai, ite_eq_left hr, le_refl]
        · simp only [loss, ite_eq_left hai, ite_eq_right hr]
          linarith
      · have hp : hi ≠ e i := by
          intro he
          have he' : e.symm hi = i := by rw [he, e.symm_apply_apply]
          apply hai
          exact (hkeep (by rw [he']; exact hv)).trans he'
        refine ⟨by simp only [loss, ite_eq_right hai, ite_eq_right hp, le_refl], ?_⟩
        intro r
        by_cases hr : hi = r
        · subst r
          exact Or.inr ⟨hhi _, by simp [loss, gain, hai]⟩
        · exact Or.inl (by simp only [loss, ite_eq_right hai, ite_eq_right hr, le_refl])
    · have hv0 : v i ≤ 0 := le_of_not_gt hv
      have hai : a ≠ i := by
        intro he
        apply hv
        rw [← he]
        exact ha
      rw [max_eq_right hv0]
      apply Fits.of_le
      intro r
      simpa [loss, hai] using (div_nonpos_of_nonpos_of_nonneg hv0 hN.le)
  · refine ⟨lo, v, ?_⟩
    intro e
    refine ⟨e.symm lo, ?_⟩
    intro i
    have hv : v i ≤ 0 := le_of_not_gt (fun h => pos ⟨i, h⟩)
    by_cases ha : e.symm lo = i
    · have hp : lo = e i := by rw [← ha, e.apply_symm_apply]
      refine ⟨by simp only [loss, ite_eq_left ha, ite_eq_left hp, le_refl], ?_⟩
      intro r
      refine Or.inr ⟨by rw [← hp]; exact hlo r, ?_⟩
      calc
        loss N (v i) (e.symm lo) i - gain (v i) (e.symm lo) i = v i / N := by
          simp only [loss, gain, ite_eq_left ha]
          linarith
        _ ≤ loss N (v i) lo r := loss_lower N lo r hv
    · apply Fits.of_le
      intro r
      simpa only [loss, ite_eq_right ha, sub_zero] using (loss_lower N lo r hv)





/-- Sort a finite row by a permutation. On a subset we additionally
require that the permutation fix all positions outside the subset. -/
theorem sorting_perm {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι → ℝ) :
    ∃ d : ι ≃ ι, Monotone (fun r => x (d r)) := by
  classical
  suffices hpart : ∀ (s : Finset ι) (f : ι → ℝ), ∃ d : ι ≃ ι,
      (∀ i ∉ s, d i = i) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≤ j → f (d i) ≤ f (d j)) by
    obtain ⟨d, _, hd⟩ := hpart Finset.univ x
    refine ⟨d, ?_⟩
    intro i j hij
    exact hd i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro f
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hfirst⟩ := s.exists_min_image (fun i => i) hs
      obtain ⟨b, hb, hmin⟩ := s.exists_min_image f hs
      obtain ⟨d, hfix, hd⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
        (fun i => f (Equiv.swap a b i))
      let e : ι ≃ ι := d.trans (Equiv.swap a b)
      have he : ∀ i ∉ s, e i = i := by
        intro i hi
        have hia : i ≠ a := by
          rintro rfl
          exact hi ha
        have hib : i ≠ b := by
          rintro rfl
          exact hi hb
        change Equiv.swap a b (d i) = i
        rw [hfix i (fun h => hi (Finset.mem_erase.mp h).2),
          Equiv.swap_apply_of_ne_of_ne hia hib]
      refine ⟨e, he, ?_⟩
      intro i hi j hj hij
      by_cases hia : i = a
      · subst i
        have hea : e a = b := by
          change Equiv.swap a b (d a) = b
          rw [hfix a (by simp), Equiv.swap_apply_left]
        rw [hea]
        apply hmin
        by_contra hbad
        have heq : e j = j := e.injective (he (e j) hbad)
        apply hbad
        rw [heq]
        exact hj
      · have hja : j ≠ a := by
          intro hja
          subst j
          exact hia (le_antisymm hij (hfirst i hi))
        exact hd i (Finset.mem_erase.mpr ⟨hia, hi⟩)
          j (Finset.mem_erase.mpr ⟨hja, hj⟩) hij
    · exact ⟨Equiv.refl ι, fun _ _ => rfl,
        fun i hi => False.elim (hs ⟨i, hi⟩)⟩

/-- Pull a prescribed permutation of new ranks back to distinct old positions.
Each row has its own sorting permutation. The weak inequality allows ties. -/
theorem backward_ranks {ι : Type*} [Fintype ι] [LinearOrder ι]
    (z : ι → ι → ℝ) (σ : ι → (ι ≃ ι))
    (hm : ∀ i, Monotone (fun r => z i (σ i r))) (e : ι ≃ ι) :
    ∃ d : ι ≃ ι, ∀ i, z i (d i) ≤ z i (σ i (e i)) := by
  classical
  suffices hpart : ∀ s : Finset ι, ∃ d : ι ≃ ι,
      ∀ i ∈ s, z i (d i) ≤ z i (σ i (e i)) by
    obtain ⟨d, hd⟩ := hpart Finset.univ
    exact ⟨d, fun i => hd i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmax⟩ := s.exists_max_image (fun i => e i) hs
      obtain ⟨d, hd⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
      let f : ι ≃ ι := (e.trans (σ a)).trans d.symm
      have hfree : ∃ b ∈ s, f b ∉ s.erase a := by
        by_contra hnone
        have hsub : s.image f ⊆ s.erase a := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          by_contra hbad
          exact hnone ⟨x, hx, hbad⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ f.injective] at hle
        exact (not_le_of_gt (Finset.card_lt_card (Finset.erase_ssubset ha))) hle
      obtain ⟨b, hb, hfb⟩ := hfree
      refine ⟨(Equiv.swap a (f b)).trans d, ?_⟩
      intro i hi
      change z i (d (Equiv.swap a (f b) i)) ≤ z i (σ i (e i))
      by_cases hia : i = a
      · subst i
        have hf : d (f b) = σ a (e b) := d.apply_symm_apply _
        rw [Equiv.swap_apply_left, hf]
        exact hm a (hmax b hb)
      · have hi' : i ∈ s.erase a := Finset.mem_erase.mpr ⟨hia, hi⟩
        have hif : i ≠ f b := by
          intro he
          apply hfb
          rw [← he]
          exact hi'
        rw [Equiv.swap_apply_of_ne_of_ne hia hif]
        exact hd i hi'
    · exact ⟨Equiv.refl ι, fun i hi => False.elim (hs ⟨i, hi⟩)⟩

/-- The centered rank increments sum to zero, for either sign of the value. -/
theorem sum_loss {n : ℕ} (hN : 0 < (n : ℝ)) (u : ℝ) (p : Fin n) :
    (∑ r : Fin n, loss (n : ℝ) u p r) = 0 := by
  have hc : (∑ _r : Fin n, (u / (n : ℝ))) = u := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_comm, div_mul_cancel₀ _ hN.ne']
  unfold loss
  rw [Finset.sum_sub_distrib, hc]
  simp

/-- Sorted rows of centered bounds, one row for each agent. -/
def Balanced {n : ℕ} (h : Fin n → Fin n → ℝ) : Prop :=
  ∀ i, Monotone (h i) ∧ (∑ r, h i r) = 0

/-- The raw deficit is bounded at the assigned rank, and the deficit after
one correction is bounded at every rank. -/
def Bound {n : ℕ} (h : Fin n → ℝ) (s : Fin n) (D M : ℝ) : Prop :=
  D ≤ h s ∧ ∀ r, D - M ≤ h r

theorem Bound.le_correction {n : ℕ} (hn : 0 < n) {h : Fin n → ℝ}
    {s : Fin n} {D M : ℝ} (hb : Bound h s D M) (hz : (∑ r, h r) = 0) :
    D ≤ M := by
  have ht : (∑ _r : Fin n, (D - M)) ≤ ∑ r, h r :=
    Finset.sum_le_sum (fun r _ => hb.2 r)
  rw [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  by_contra hbad
  exact (not_lt_of_ge ht) (mul_pos hN (sub_pos.mpr (lt_of_not_ge hbad)))

/-- A single column produces new sorted rows independently of the terminal
rank assignment. Every terminal permutation can then be realized by an old
permutation and one recipient, simultaneously for all agents. -/
theorem balanced_step {n : ℕ} (hn : 0 < n)
    {h : Fin n → Fin n → ℝ} (hh : Balanced h) (v : Fin n → ℝ) :
    ∃ H : Fin n → Fin n → ℝ, Balanced H ∧
      ∀ E : Fin n ≃ Fin n, ∃ (e : Fin n ≃ Fin n) (a : Fin n),
        ∀ (i : Fin n) (D M M' : ℝ),
          Bound (h i) (e i) D M → M ≤ M' → gain (v i) a i ≤ M' →
          Bound (H i) (E i) (D + loss (n : ℝ) (v i) a i) M' := by
  classical
  let lo : Fin n := ⟨0, hn⟩
  let hi : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hlo : ∀ r, lo ≤ r := fun r => Nat.zero_le r.val
  have hhi : ∀ r, r ≤ hi := by
    intro r
    change r.val ≤ n - 1
    exact Nat.le_sub_one_of_lt r.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨p, w, hw⟩ := signed_column lo hi hlo hhi (n : ℝ) hN v
  let z : Fin n → Fin n → ℝ := fun i r => h i r + loss (n : ℝ) (w i) p r
  let σ : Fin n → (Fin n ≃ Fin n) := fun i => Classical.choose (sorting_perm (z i))
  have hm : ∀ i, Monotone (fun r => z i (σ i r)) :=
    fun i => Classical.choose_spec (sorting_perm (z i))
  refine ⟨fun i r => z i (σ i r), ?_, ?_⟩
  · intro i
    refine ⟨hm i, ?_⟩
    calc
      (∑ r, z i (σ i r)) = ∑ r, z i r := Equiv.sum_comp (σ i) (z i)
      _ = 0 := by
        unfold z
        rw [Finset.sum_add_distrib, (hh i).2, sum_loss hN (w i) p, zero_add]
  · intro E
    obtain ⟨e, he⟩ := backward_ranks z σ hm E
    obtain ⟨a, ha⟩ := hw e
    refine ⟨e, a, ?_⟩
    intro i D M M' hb hM hg
    obtain ⟨hu, hl⟩ := (ha i).advance (hh i).1 hb.1 hb.2 hM hg
    exact ⟨hu.trans (he i), fun r => hl (σ i r)⟩

end Temporal



namespace Temporal

/-- With zero-based item indices, these are exactly the first t arrivals. -/
def arrived (m t : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => j.val < t)

theorem mem_arrived {m t : ℕ} {j : Fin m} :
    j ∈ arrived m t ↔ j.val < t := by
  simp [arrived]

theorem arrived_zero (m : ℕ) : arrived m 0 = ∅ := by
  apply Finset.ext
  intro j
  simp [mem_arrived]

theorem arrived_succ {m t : ℕ} (ht : t < m) :
    arrived m (Nat.succ t) = insert (⟨t, ht⟩ : Fin m) (arrived m t) := by
  apply Finset.ext
  intro j
  rw [mem_arrived, Finset.mem_insert, mem_arrived]
  constructor
  · intro hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (Fin.ext heq)
  · rintro (hj | hj)
    · rw [hj]
      exact Nat.lt_succ_self t
    · exact Nat.lt_succ_of_lt hj

variable {n m : ℕ}

/-- The whole-set proportional benchmark minus the utility actually received. -/
noncomputable def deficit (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n)
    (i : Fin n) (s : Finset (Fin m)) : ℝ :=
  ∑ j ∈ s, loss (n : ℝ) (v i j) (a j) i

/-- Each item offers exactly one signed change, according to whether it is
owned. Zero permits the agent to decline every change. -/
noncomputable def offers (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n)
    (i : Fin n) (s : Finset (Fin m)) : Finset ℝ :=
  insert (0 : ℝ) (s.image (fun j => gain (v i j) (a j) i))

theorem offers_nonempty (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n)
    (i : Fin n) (s : Finset (Fin m)) : (offers v a i s).Nonempty := by
  unfold offers
  exact ⟨0, Finset.mem_insert_self _ _⟩

/-- The best single hypothetical correction, retaining the original benchmark. -/
noncomputable def correction (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n)
    (i : Fin n) (s : Finset (Fin m)) : ℝ :=
  (offers v a i s).max' (offers_nonempty v a i s)

theorem correction_mem (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n)
    (i : Fin n) (s : Finset (Fin m)) :
    correction v a i s ∈ offers v a i s :=
  Finset.max'_mem _ (offers_nonempty v a i s)

theorem correction_empty (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n)
    (i : Fin n) : correction v a i ∅ = 0 := by
  simpa [offers] using correction_mem v a i ∅

theorem gain_le_correction (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n)
    (i : Fin n) {s : Finset (Fin m)} {j : Fin m} (hj : j ∈ s) :
    gain (v i j) (a j) i ≤ correction v a i s := by
  have h : gain (v i j) (a j) i ∈ offers v a i s := by
    unfold offers
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
  exact Finset.le_max' _ _ h

/-- Extending an allocation while retaining all old assignments retains
all old correction options. -/
theorem correction_mono (v : Fin n → Fin m → ℝ) (i : Fin n)
    {a b : Fin m → Fin n} {s u : Finset (Fin m)}
    (hs : s ⊆ u) (hab : ∀ j ∈ s, b j = a j) :
    correction v a i s ≤ correction v b i u := by
  have h := correction_mem v a i s
  have h' : correction v a i s ∈ offers v b i u := by
    unfold offers at h ⊢
    rcases Finset.mem_insert.mp h with hz | ho
    · exact Finset.mem_insert.mpr (Or.inl hz)
    · obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp ho
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, hs hj, ?_⟩))
      simpa only [hab j hj] using hjv
  exact Finset.le_max' _ _ h'

theorem deficit_agree (v : Fin n → Fin m → ℝ) (i : Fin n)
    {a b : Fin m → Fin n} {s : Finset (Fin m)}
    (hab : ∀ j ∈ s, b j = a j) :
    deficit v b i s = deficit v a i s := by
  unfold deficit
  apply Finset.sum_congr rfl
  intro j hj
  rw [hab j hj]

theorem deficit_eq (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n)
    (i : Fin n) (s : Finset (Fin m)) :
    deficit v a i s = (∑ j ∈ s, v i j) / (n : ℝ) -
      (∑ j ∈ s.filter (fun j => a j = i), v i j) := by
  simp only [deficit, loss, Finset.sum_sub_distrib, Finset.sum_filter,
    div_eq_mul_inv, Finset.sum_mul]

/-- The rows can be computed before the terminal permutation is prescribed.
For each such prescription there is one allocation satisfying all prefixes
through time t and the stronger rank bounds at time t. -/
theorem prefix_plan (hn : 0 < n) (v : Fin n → Fin m → ℝ) :
    ∀ t : ℕ, t ≤ m →
      ∃ h : Fin n → Fin n → ℝ, Balanced h ∧
        ∀ E : Fin n ≃ Fin n, ∃ a : Fin m → Fin n,
          (∀ i : Fin n, Bound (h i) (E i)
            (deficit v a i (arrived m t)) (correction v a i (arrived m t))) ∧
          (∀ s : ℕ, s ≤ t → ∀ i : Fin n,
            deficit v a i (arrived m s) ≤ correction v a i (arrived m s)) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro i
      refine ⟨?_, by simp⟩
      intro r s hrs
      exact le_rfl
    · intro E
      refine ⟨fun _ => ⟨0, hn⟩, ?_, ?_⟩
      · intro i
        simp [Bound, deficit, arrived_zero, correction_empty]
      · intro s hs i
        have hs0 : s = 0 := le_antisymm hs (Nat.zero_le s)
        rw [hs0]
        simp [deficit, arrived_zero, correction_empty]
  | succ t ih =>
    intro ht
    have ht' : t < m := ht
    let j : Fin m := ⟨t, ht'⟩
    have hjout : j ∉ arrived m t := by
      intro hj
      exact (Nat.lt_irrefl t) (mem_arrived.mp hj)
    have hnext : arrived m (Nat.succ t) = insert j (arrived m t) :=
      arrived_succ ht'
    obtain ⟨h, hh, hold⟩ := ih (Nat.le_of_lt ht')
    obtain ⟨H, hH, hstep⟩ := balanced_step hn hh (fun i => v i j)
    refine ⟨H, hH, ?_⟩
    intro E
    obtain ⟨e, p, hp⟩ := hstep E
    obtain ⟨a, ha, hprev⟩ := hold e
    let b : Fin m → Fin n := fun k => if k = j then p else a k
    have hbj : b j = p := by simp [b]
    have hag : ∀ k ∈ arrived m t, b k = a k := by
      intro k hk
      have hkj : k ≠ j := by
        intro he
        apply hjout
        rw [← he]
        exact hk
      simp [b, hkj]
    have hd : ∀ i : Fin n, deficit v b i (arrived m (Nat.succ t)) =
        deficit v a i (arrived m t) + loss (n : ℝ) (v i j) p i := by
      intro i
      rw [hnext]
      calc
        deficit v b i (insert j (arrived m t)) =
            loss (n : ℝ) (v i j) (b j) i + deficit v b i (arrived m t) := by
          unfold deficit
          rw [Finset.sum_insert hjout]
        _ = _ := by rw [hbj, deficit_agree v i hag, add_comm]
    have hb : ∀ i : Fin n, Bound (H i) (E i)
        (deficit v b i (arrived m (Nat.succ t)))
        (correction v b i (arrived m (Nat.succ t))) := by
      intro i
      rw [hd i]
      refine hp i _ _ _ (ha i) ?_ ?_
      · refine correction_mono v i ?_ hag
        intro k hk
        rw [hnext]
        exact Finset.mem_insert.mpr (Or.inr hk)
      · rw [← hbj]
        apply gain_le_correction
        rw [hnext]
        exact Finset.mem_insert_self _ _
    refine ⟨b, hb, ?_⟩
    intro s hs i
    rcases lt_or_eq_of_le hs with hlt | heq
    · have hst : s ≤ t := Nat.le_of_lt_succ hlt
      have hag_s : ∀ k ∈ arrived m s, b k = a k := by
        intro k hk
        apply hag k
        exact mem_arrived.mpr (lt_of_lt_of_le (mem_arrived.mp hk) hst)
      rw [deficit_agree v i hag_s]
      refine (hprev s hst i).trans (correction_mono v i ?_ hag_s)
      intro k hk
      exact hk
    · rw [heq]
      exact Bound.le_correction hn (hb i) (hH i).2

end Temporal

/-- Temporal proportionality up to one signed correction for arbitrary
real additive utilities. The single recipient map is chosen before the
quantification over agents and prefix lengths. -/
theorem resolution (n m : ℕ) (hn : 3 ≤ n) (v : Fin n → Fin m → ℝ) :
    ∃ a : Fin m → Fin n, ∀ i : Fin n, ∀ t : ℕ, t ≤ m →
      (∑ j ∈ (Temporal.arrived m t).filter (fun j => a j = i), v i j) +
        Temporal.correction v a i (Temporal.arrived m t) ≥
          (∑ j ∈ Temporal.arrived m t, v i j) / (n : ℝ) := by
  have hn' : 0 < n := lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  obtain ⟨h, hh, hplan⟩ := Temporal.prefix_plan hn' v m (Nat.le_refl m)
  obtain ⟨a, ha, hfair⟩ := hplan (Equiv.refl (Fin n))
  refine ⟨a, ?_⟩
  intro i t ht
  have hi := hfair t ht i
  rw [Temporal.deficit_eq] at hi
  linarith only [hi]

#print axioms resolution
