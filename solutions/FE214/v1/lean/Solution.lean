
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

namespace FE214

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Label := Bool × Bool
abbrev Game (n : ℕ) := Cell n → Label
abbrev Mix (n : ℕ) := Fin n → ℚ

variable {n : ℕ}

def bit (b : Bool) : ℚ := if b then 1 else 0

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by
  cases b <;> simp [bit]

def IsDistribution (x : Mix n) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1

def rowPayoff (g : Game n) (y : Mix n) (i : Fin n) : ℚ :=
  ∑ j, bit (g (i, j)).1 * y j

def colPayoff (g : Game n) (x : Mix n) (j : Fin n) : ℚ :=
  ∑ i, bit (g (i, j)).2 * x i

/-- Both strategies are probability vectors and each action played with
positive probability is a best reply to the opponent's distribution. -/
def IsNash (g : Game n) (x y : Mix n) : Prop :=
  IsDistribution x ∧ IsDistribution y ∧
  (∀ i, 0 < x i → ∀ k, rowPayoff g y k ≤ rowPayoff g y i) ∧
  (∀ j, 0 < y j → ∀ l, colPayoff g x l ≤ colPayoff g x j)

def pointMass (i : Fin n) : Mix n :=
  fun k => if k = i then 1 else 0

def uniformTwo (i k : Fin n) : Mix n :=
  fun r => (pointMass i r + pointMass k r) * (1 / 2)

theorem eval_pointMass (f : Fin n → ℚ) (i : Fin n) :
    (∑ k, f k * pointMass i k) = f i := by
  rw [Finset.sum_eq_single i]
  · simp [pointMass]
  · intro k _ hk
    simp [pointMass, hk]
  · simp

theorem pointMass_valid (i : Fin n) : IsDistribution (pointMass i) := by
  constructor
  · intro k
    by_cases hk : k = i <;> simp [pointMass, hk]
  · simpa only [one_mul] using eval_pointMass (fun _ => 1) i

theorem pointMass_support {i k : Fin n} (h : 0 < pointMass i k) : k = i := by
  by_contra hk
  simp [pointMass, hk] at h

theorem eval_uniformTwo (f : Fin n → ℚ) (i k : Fin n) :
    (∑ r, f r * uniformTwo i k r) = (f i + f k) * (1 / 2) := by
  simp only [uniformTwo, ← mul_assoc, mul_add]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, eval_pointMass, eval_pointMass]

theorem uniformTwo_valid (i k : Fin n) : IsDistribution (uniformTwo i k) := by
  constructor
  · intro r
    exact mul_nonneg (add_nonneg ((pointMass_valid i).1 r)
      ((pointMass_valid k).1 r)) (by norm_num)
  · unfold uniformTwo
    rw [← Finset.sum_mul, Finset.sum_add_distrib,
      (pointMass_valid i).2, (pointMass_valid k).2]
    norm_num

theorem uniformTwo_support {i k r : Fin n} (h : 0 < uniformTwo i k r) :
    r = i ∨ r = k := by
  by_cases hi : r = i
  · exact Or.inl hi
  right
  by_contra hk
  simp [uniformTwo, pointMass, hi, hk] at h

theorem rowPayoff_pointMass (g : Game n) (i j : Fin n) :
    rowPayoff g (pointMass j) i = bit (g (i, j)).1 :=
  eval_pointMass (fun c => bit (g (i, c)).1) j

theorem colPayoff_pointMass (g : Game n) (i j : Fin n) :
    colPayoff g (pointMass i) j = bit (g (i, j)).2 :=
  eval_pointMass (fun r => bit (g (r, j)).2) i

theorem rowPayoff_uniformTwo (g : Game n) (i j l : Fin n) :
    rowPayoff g (uniformTwo j l) i =
      (bit (g (i, j)).1 + bit (g (i, l)).1) * (1 / 2) :=
  eval_uniformTwo (fun c => bit (g (i, c)).1) j l

theorem colPayoff_uniformTwo (g : Game n) (i k j : Fin n) :
    colPayoff g (uniformTwo i k) j =
      (bit (g (i, j)).2 + bit (g (k, j)).2) * (1 / 2) :=
  eval_uniformTwo (fun r => bit (g (r, j)).2) i k

/-- Soundness of the first search, pointwise on every realized game. -/
theorem pure_nash {g : Game n} {i j : Fin n} (h : g (i, j) = (true, true)) :
    IsNash g (pointMass i) (pointMass j) := by
  refine ⟨pointMass_valid i, pointMass_valid j, ?_, ?_⟩
  · intro r hr t
    rw [pointMass_support hr, rowPayoff_pointMass, rowPayoff_pointMass, h]
    exact bit_le_one _
  · intro c hc t
    rw [pointMass_support hc, colPayoff_pointMass, colPayoff_pointMass, h]
    exact bit_le_one _

def Edge (g : Game n) (i j : Fin n) : Prop := g (i, j) ≠ (false, false)

instance (g : Game n) (i j : Fin n) : Decidable (Edge g i j) := by
  unfold Edge
  infer_instance

/-- Increasing indices give one representation of each unordered square.
The Boolean b selects one of the two alternating label patterns. -/
structure Certificate (g : Game n) (i k j l : Fin n) : Prop where
  rows : i < k
  cols : j < l
  alternating : ∃ b : Bool,
    g (i, j) = (b, !b) ∧ g (i, l) = (!b, b) ∧
    g (k, j) = (!b, b) ∧ g (k, l) = (b, !b)
  commonRows : ∀ r, (Edge g r j ∧ Edge g r l) ↔ (r = i ∨ r = k)
  commonCols : ∀ c, (Edge g i c ∧ Edge g k c) ↔ (c = j ∨ c = l)

theorem bit_sums_le_one {z w : Label}
    (h : ¬ (z ≠ (false, false) ∧ w ≠ (false, false))) :
    bit z.1 + bit w.1 ≤ 1 ∧ bit z.2 + bit w.2 ≤ 1 := by
  by_cases hz : z = (false, false)
  · subst z
    change 0 + bit w.1 ≤ 1 ∧ 0 + bit w.2 ≤ 1
    simp only [zero_add]
    exact ⟨bit_le_one _, bit_le_one _⟩
  · have hw : w = (false, false) := by
      by_contra hw
      exact h ⟨hz, hw⟩
    subst w
    change bit z.1 + 0 ≤ 1 ∧ bit z.2 + 0 ≤ 1
    simp only [add_zero]
    exact ⟨bit_le_one _, bit_le_one _⟩

theorem half_bound {a : ℚ} (h : a ≤ 1) : a * (1 / 2) ≤ 1 / 2 := by
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right h (show (0 : ℚ) ≤ 1 / 2 by norm_num)

theorem ordered_pair_unique {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (heq : ∀ t, (t = a ∨ t = b) ↔ (t = c ∨ t = d)) :
    a = c ∧ b = d := by
  have ha := (heq a).mp (Or.inl rfl)
  have hb := (heq b).mp (Or.inr rfl)
  rcases ha with hac | had
  · exact ⟨hac, hb.resolve_left (fun hbc => hab.ne (hac.trans hbc.symm))⟩
  · rcases hb with hbc | hbd
    · have hba : b < a := by
        rw [hbc, had]
        exact hcd
      exact False.elim ((not_lt_of_ge hab.le) hba)
    · exact False.elim (hab.ne (had.trans hbd.symm))

namespace Certificate

variable {g : Game n} {i k j l : Fin n}

theorem cols_unique (h : Certificate g i k j l) {j' l' : Fin n}
    (h' : Certificate g i k j' l') : j = j' ∧ l = l' :=
  ordered_pair_unique h.cols h'.cols
    (fun c => (h.commonCols c).symm.trans (h'.commonCols c))

theorem rows_unique (h : Certificate g i k j l) {i' k' : Fin n}
    (h' : Certificate g i' k' j l) : i = i' ∧ k = k' :=
  ordered_pair_unique h.rows h'.rows
    (fun r => (h.commonRows r).symm.trans (h'.commonRows r))

theorem payoffs (h : Certificate g i k j l) :
    rowPayoff g (uniformTwo j l) i = 1 / 2 ∧
    rowPayoff g (uniformTwo j l) k = 1 / 2 ∧
    colPayoff g (uniformTwo i k) j = 1 / 2 ∧
    colPayoff g (uniformTwo i k) l = 1 / 2 := by
  obtain ⟨b, hij, hil, hkj, hkl⟩ := h.alternating
  cases b <;> simp [rowPayoff_uniformTwo, colPayoff_uniformTwo,
    hij, hil, hkj, hkl, bit]

/-- Soundness of the second search, including every outside deviation. -/
theorem isNash (h : Certificate g i k j l) :
    IsNash g (uniformTwo i k) (uniformTwo j l) := by
  obtain ⟨hi, hk, hj, hl⟩ := h.payoffs
  have row_eq (r : Fin n) (hr : r = i ∨ r = k) :
      rowPayoff g (uniformTwo j l) r = 1 / 2 := by
    rcases hr with hri | hrk
    · rw [hri]
      exact hi
    · rw [hrk]
      exact hk
  have col_eq (c : Fin n) (hc : c = j ∨ c = l) :
      colPayoff g (uniformTwo i k) c = 1 / 2 := by
    rcases hc with hcj | hcl
    · rw [hcj]
      exact hj
    · rw [hcl]
      exact hl
  refine ⟨uniformTwo_valid i k, uniformTwo_valid j l, ?_, ?_⟩
  · intro r hr t
    rw [row_eq r (uniformTwo_support hr)]
    by_cases ht : t = i ∨ t = k
    · exact (row_eq t ht).le
    · have hn : ¬ (g (t, j) ≠ (false, false) ∧ g (t, l) ≠ (false, false)) :=
        fun he => ht ((h.commonRows t).mp he)
      rw [rowPayoff_uniformTwo]
      exact half_bound (bit_sums_le_one hn).1
  · intro c hc t
    rw [col_eq c (uniformTwo_support hc)]
    by_cases ht : t = j ∨ t = l
    · exact (col_eq t ht).le
    · have hn : ¬ (g (i, t) ≠ (false, false) ∧ g (k, t) ≠ (false, false)) :=
        fun he => ht ((h.commonCols t).mp he)
      rw [colPayoff_uniformTwo]
      exact half_bound (bit_sums_le_one hn).2

end Certificate

end FE214


namespace FE214

variable {n : ℕ}

/-- The certificate predicate has a finite, executable decision procedure. -/
theorem certificate_iff (g : Game n) (i k j l : Fin n) :
    Certificate g i k j l ↔
      i < k ∧ j < l ∧
      (∃ b : Bool, g (i, j) = (b, !b) ∧ g (i, l) = (!b, b) ∧
        g (k, j) = (!b, b) ∧ g (k, l) = (b, !b)) ∧
      (∀ r, (Edge g r j ∧ Edge g r l) ↔ (r = i ∨ r = k)) ∧
      (∀ c, (Edge g i c ∧ Edge g k c) ↔ (c = j ∨ c = l)) := by
  constructor
  · intro h
    exact ⟨h.rows, h.cols, h.alternating, h.commonRows, h.commonCols⟩
  · rintro ⟨hr, hc, ha, hu, hv⟩
    exact ⟨hr, hc, ha, hu, hv⟩

instance (g : Game n) (i k j l : Fin n) : Decidable (Certificate g i k j l) :=
  decidable_of_iff _ (certificate_iff g i k j l).symm

abbrev Square (n : ℕ) := Cell n × Cell n

abbrev Certified (g : Game n) (s : Square n) : Prop :=
  Certificate g s.1.1 s.1.2 s.2.1 s.2.2

def certificates (g : Game n) : Finset (Square n) :=
  Finset.univ.filter (Certified g)

theorem mem_certificates {g : Game n} {s : Square n} :
    s ∈ certificates g ↔ Certified g s := by
  simp only [certificates, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of certificates in the original game, including games with a 11 cell. -/
def Y (g : Game n) : ℕ := (certificates g).card

/-- The two games agree on every cell other than the specified cell. -/
def AgreesOff (g g' : Game n) (a b : Fin n) : Prop :=
  ∀ r c, r ≠ a ∨ c ≠ b → g (r, c) = g' (r, c)

theorem AgreesOff.symm {g g' : Game n} {a b : Fin n}
    (h : AgreesOff g g' a b) : AgreesOff g' g a b :=
  fun r c hn => (h r c hn).symm

theorem AgreesOff.edge_iff {g g' : Game n} {a b : Fin n}
    (h : AgreesOff g g' a b) (r c : Fin n) (hn : r ≠ a ∨ c ≠ b) :
    Edge g r c ↔ Edge g' r c := by
  unfold Edge
  rw [h r c hn]

abbrev columnEdge (g : Game n) (c r : Fin n) : Prop := Edge g r c

/-- Neighbors of b, excluding a. The same definition works on the
transposed incidence relation. -/
def incidentExcept (e : Fin n → Fin n → Prop) [DecidableRel e]
    (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun r => r ≠ a ∧ e r b)

/-- Increasing pairs formed by a and a neighbor of b other than a. -/
def markedPairs (e : Fin n → Fin n → Prop) [DecidableRel e]
    (a b : Fin n) : Finset (Cell n) :=
  (incidentExcept e a b).image (fun r => if a < r then (a, r) else (r, a))

theorem marked_first {e : Fin n → Fin n → Prop} [DecidableRel e]
    {a b i k : Fin n} (hik : i < k) (hi : i = a) (he : e k b) :
    (i, k) ∈ markedPairs e a b := by
  subst a
  unfold markedPairs incidentExcept
  refine Finset.mem_image.mpr ⟨k, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik.ne', he⟩
  · exact if_pos hik

theorem marked_second {e : Fin n → Fin n → Prop} [DecidableRel e]
    {a b i k : Fin n} (hik : i < k) (hk : k = a) (he : e i b) :
    (i, k) ∈ markedPairs e a b := by
  subst a
  unfold markedPairs incidentExcept
  refine Finset.mem_image.mpr ⟨i, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik.ne, he⟩
  · exact if_neg (not_lt_of_ge hik.le)

/-- An unmarked pair has exactly the same common neighbors after the change.
This applies in both directions of the bipartite graph. -/
theorem both_edges_unchanged {e e' : Fin n → Fin n → Prop} [DecidableRel e]
    {a b i k : Fin n}
    (agree : ∀ r c, r ≠ a ∨ c ≠ b → (e r c ↔ e' r c))
    (hik : i < k) (hn : (i, k) ∉ markedPairs e a b) (c : Fin n) :
    (e' i c ∧ e' k c) ↔ (e i c ∧ e k c) := by
  by_cases hc : c = b
  · subst c
    by_cases hi : i = a
    · have hk : k ≠ a := by
        rw [← hi]
        exact hik.ne'
      have h0 : ¬ e k b := fun he => hn (marked_first hik hi he)
      have h1 : ¬ e' k b := fun he => h0 ((agree k b (Or.inl hk)).mpr he)
      simp [h0, h1]
    by_cases hk : k = a
    · have h0 : ¬ e i b := fun he => hn (marked_second hik hk he)
      have h1 : ¬ e' i b := fun he => h0 ((agree i b (Or.inl hi)).mpr he)
      simp [h0, h1]
    exact and_congr (agree i b (Or.inl hi)).symm (agree k b (Or.inl hk)).symm
  · exact and_congr (agree i c (Or.inr hc)).symm (agree k c (Or.inr hc)).symm

/-- Every lost certificate has a marked row pair or a marked column pair.
The marks use only cell labels that agree between the two games. -/
theorem Certificate.lost_pair {g g' : Game n} {a b i k j l : Fin n}
    (h : Certificate g i k j l) (ha : AgreesOff g g' a b)
    (hlost : ¬ Certificate g' i k j l) :
    (i, k) ∈ markedPairs (Edge g) a b ∨
    (j, l) ∈ markedPairs (columnEdge g) b a := by
  by_cases hr : (i, k) ∈ markedPairs (Edge g) a b
  · exact Or.inl hr
  right
  by_contra hc
  apply hlost
  have same (r c : Fin n) (hrow : r = i ∨ r = k) (hcol : c = j ∨ c = l) :
      g (r, c) = g' (r, c) := by
    apply ha r c
    by_cases hra : r = a
    · right
      intro hcb
      subst r
      subst c
      have edges := (h.commonCols b).mpr hcol
      apply hr
      rcases hrow with hi | hk
      · exact marked_first h.rows hi.symm edges.2
      · exact marked_second h.rows hk.symm edges.1
    · exact Or.inl hra
  refine ⟨h.rows, h.cols, ?_, ?_, ?_⟩
  · obtain ⟨d, dij, dil, dkj, dkl⟩ := h.alternating
    exact ⟨d,
      (same i j (Or.inl rfl) (Or.inl rfl)).symm.trans dij,
      (same i l (Or.inl rfl) (Or.inr rfl)).symm.trans dil,
      (same k j (Or.inr rfl) (Or.inl rfl)).symm.trans dkj,
      (same k l (Or.inr rfl) (Or.inr rfl)).symm.trans dkl⟩
  · intro r
    have hag : ∀ c t, c ≠ b ∨ t ≠ a →
        (columnEdge g c t ↔ columnEdge g' c t) :=
      fun c t hn => ha.edge_iff t c (hn.elim Or.inr Or.inl)
    exact (both_edges_unchanged hag h.cols hc r).trans (h.commonRows r)
  · intro c
    exact (both_edges_unchanged ha.edge_iff h.rows hr c).trans (h.commonCols c)

theorem rowPair_injOn (g : Game n) :
    Set.InjOn (fun s : Square n => s.1) (↑(certificates g) : Set (Square n)) := by
  rintro ⟨r, c⟩ hs ⟨r', c'⟩ ht he
  change r = r' at he
  subst r'
  have hx := (mem_certificates (g := g) (s := (r, c))).mp hs
  have hy := (mem_certificates (g := g) (s := (r, c'))).mp ht
  have h := Certificate.cols_unique hx hy
  exact Prod.ext rfl (Prod.ext h.1 h.2)

theorem colPair_injOn (g : Game n) :
    Set.InjOn (fun s : Square n => s.2) (↑(certificates g) : Set (Square n)) := by
  rintro ⟨r, c⟩ hs ⟨r', c'⟩ ht he
  change c = c' at he
  subst c'
  have hx := (mem_certificates (g := g) (s := (r, c))).mp hs
  have hy := (mem_certificates (g := g) (s := (r', c))).mp ht
  have h := Certificate.rows_unique hx hy
  exact Prod.ext (Prod.ext h.1 h.2) rfl

theorem count_marked {α β : Type} [DecidableEq β]
    (s : Finset α) (f : α → β) (t : Finset β)
    (hf : Set.InjOn f (↑s : Set α)) :
    (s.filter (fun x => f x ∈ t)).card ≤ t.card := by
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx y hy hxy
    exact hf (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy

/-- Sum of the endpoint degrees, with the changed cell excluded from both. -/
def cellInfluence (g : Game n) (a b : Fin n) : ℕ :=
  (incidentExcept (Edge g) a b).card + (incidentExcept (columnEdge g) b a).card

theorem certificate_count_le {g g' : Game n} {a b : Fin n}
    (ha : AgreesOff g g' a b) : Y g ≤ Y g' + cellInfluence g a b := by
  let sr := (certificates g).filter (fun s => s.1 ∈ markedPairs (Edge g) a b)
  let sc := (certificates g).filter (fun s => s.2 ∈ markedPairs (columnEdge g) b a)
  have hsub : certificates g ⊆ certificates g' ∪ (sr ∪ sc) := by
    intro s hs
    by_cases ht : s ∈ certificates g'
    · exact Finset.mem_union.mpr (Or.inl ht)
    have hcert := mem_certificates.mp hs
    have hlost : ¬ Certified g' s := fun h => ht (mem_certificates.mpr h)
    have hmark := Certificate.lost_pair hcert ha hlost
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_union.mpr
    rcases hmark with hr | hc
    · exact Or.inl (Finset.mem_filter.mpr ⟨hs, hr⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hs, hc⟩)
  have hrs : sr.card ≤ (incidentExcept (Edge g) a b).card := by
    have ht : sr.card ≤ (markedPairs (Edge g) a b).card :=
      count_marked (certificates g) (fun s => s.1) (markedPairs (Edge g) a b)
        (rowPair_injOn g)
    exact ht.trans (by unfold markedPairs; exact Finset.card_image_le)
  have hcs : sc.card ≤ (incidentExcept (columnEdge g) b a).card := by
    have ht : sc.card ≤ (markedPairs (columnEdge g) b a).card :=
      count_marked (certificates g) (fun s => s.2) (markedPairs (columnEdge g) b a)
        (colPair_injOn g)
    exact ht.trans (by unfold markedPairs; exact Finset.card_image_le)
  calc
    Y g ≤ (certificates g' ∪ (sr ∪ sc)).card := Finset.card_le_card hsub
    _ ≤ Y g' + (sr ∪ sc).card := Finset.card_union_le _ _
    _ ≤ Y g' + cellInfluence g a b :=
      Nat.add_le_add (Nat.le_refl _)
        ((Finset.card_union_le sr sc).trans (Nat.add_le_add hrs hcs))

theorem incidentExcept_congr {e e' : Fin n → Fin n → Prop}
    [DecidableRel e] [DecidableRel e'] {a b : Fin n}
    (agree : ∀ r c, r ≠ a ∨ c ≠ b → (e r c ↔ e' r c)) :
    incidentExcept e a b = incidentExcept e' a b := by
  apply Finset.ext
  intro r
  by_cases hr : r = a
  · simp [incidentExcept, hr]
  · simp [incidentExcept, hr, agree r b (Or.inl hr)]

theorem AgreesOff.influence_eq {g g' : Game n} {a b : Fin n}
    (ha : AgreesOff g g' a b) : cellInfluence g a b = cellInfluence g' a b := by
  have hc : incidentExcept (columnEdge g) b a = incidentExcept (columnEdge g') b a :=
    incidentExcept_congr (fun c r hn => ha.edge_iff r c (hn.elim Or.inr Or.inl))
  unfold cellInfluence
  rw [incidentExcept_congr ha.edge_iff, hc]

/-- The one-cell sensitivity estimate, with no distributional hypothesis. -/
theorem one_cell_bound {g g' : Game n} {a b : Fin n}
    (ha : AgreesOff g g' a b) :
    |(Y g : ℝ) - (Y g' : ℝ)| ≤ (cellInfluence g a b : ℝ) := by
  have h₁ := certificate_count_le ha
  have h₂ := certificate_count_le ha.symm
  rw [← ha.influence_eq] at h₂
  have p₁ : (Y g : ℝ) ≤ (Y g' : ℝ) + (cellInfluence g a b : ℝ) := by
    exact_mod_cast h₁
  have p₂ : (Y g' : ℝ) ≤ (Y g : ℝ) + (cellInfluence g a b : ℝ) := by
    exact_mod_cast h₂
  apply abs_le.mpr
  constructor
  · linarith only [p₂]
  · linarith only [p₁]

theorem cellInfluence_le (g : Game n) (a b : Fin n) :
    cellInfluence g a b ≤ 2 * n := by
  have hc (s : Finset (Fin n)) : s.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ s)
  unfold cellInfluence
  rw [two_mul]
  exact Nat.add_le_add (hc _) (hc _)

/-! Finite enumeration and the two short searches. -/

def pairList {α : Type} (xs : List α) : List (α × α) :=
  xs.flatMap (fun x => xs.map (fun y => (x, y)))

theorem mem_pairList {α : Type} {xs : List α} (h : ∀ x, x ∈ xs) (p : α × α) :
    p ∈ pairList xs := by
  unfold pairList
  exact List.mem_flatMap.mpr ⟨p.1, h _, List.mem_map.mpr ⟨p.2, h _, rfl⟩⟩

theorem pairList_length {α : Type} (xs : List α) :
    (pairList xs).length = xs.length * xs.length := by
  have h (us : List α) :
      (us.flatMap (fun x => xs.map (fun y => (x, y)))).length = us.length * xs.length := by
    induction us with
    | nil => simp
    | cons x us ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
      change xs.length + us.length * xs.length = (us.length + 1) * xs.length
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  exact h xs

def cellList (n : ℕ) : List (Cell n) :=
  pairList (List.ofFn (fun i : Fin n => i))

def squareList (n : ℕ) : List (Square n) := pairList (cellList n)

theorem mem_cellList (z : Cell n) : z ∈ cellList n := by
  unfold cellList
  apply mem_pairList
  intro i
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem mem_squareList (s : Square n) : s ∈ squareList n :=
  mem_pairList mem_cellList s

theorem cellList_length (n : ℕ) : (cellList n).length = n * n := by
  simp [cellList, pairList_length]

theorem squareList_length (n : ℕ) :
    (squareList n).length = (n * n) * (n * n) := by
  rw [squareList, pairList_length, cellList_length]

def firstSatisfying {α : Type} (P : α → Prop) [DecidablePred P] : List α → Option α
  | [] => none
  | x :: xs => if P x then some x else firstSatisfying P xs

theorem firstSatisfying_sound {α : Type} (P : α → Prop) [DecidablePred P]
    (xs : List α) {y : α} (h : firstSatisfying P xs = some y) : P y := by
  induction xs with
  | nil => simp [firstSatisfying] at h
  | cons x xs ih =>
    by_cases hx : P x
    · have he : x = y := by simpa [firstSatisfying, hx] using h
      rw [← he]
      exact hx
    · apply ih
      simpa [firstSatisfying, hx] using h

theorem firstSatisfying_none {α : Type} (P : α → Prop) [DecidablePred P]
    (xs : List α) : firstSatisfying P xs = none ↔ ∀ x ∈ xs, ¬ P x := by
  induction xs with
  | nil => simp [firstSatisfying]
  | cons x xs ih =>
    by_cases hx : P x <;> simp [firstSatisfying, hx, ih]

def findWin (g : Game n) : Option (Cell n) :=
  firstSatisfying (fun z => g z = (true, true)) (cellList n)

def findCertificate (g : Game n) : Option (Square n) :=
  firstSatisfying (Certified g) (squareList n)

theorem findWin_none_iff (g : Game n) :
    findWin g = none ↔ ∀ z, g z ≠ (true, true) := by
  unfold findWin
  rw [firstSatisfying_none]
  exact ⟨fun h z => h z (mem_cellList z), fun h z _ => h z⟩

theorem findCertificate_none_iff (g : Game n) :
    findCertificate g = none ↔ Y g = 0 := by
  unfold findCertificate Y
  rw [firstSatisfying_none, Finset.card_eq_zero]
  constructor
  · intro h
    apply Finset.ext
    intro s
    simpa [mem_certificates] using h s (mem_squareList s)
  · intro h s _ hc
    have hm : s ∈ certificates g := mem_certificates.mpr hc
    simpa [h] using hm

/-- Failure is explicit. An exact fallback is still needed on that branch. -/
def shortSearch (g : Game n) : Option (Mix n × Mix n) :=
  match findWin g with
  | some z => some (pointMass z.1, pointMass z.2)
  | none =>
    match findCertificate g with
    | some s => some (uniformTwo s.1.1 s.1.2, uniformTwo s.2.1 s.2.2)
    | none => none

theorem shortSearch_sound {g : Game n} {x y : Mix n}
    (h : shortSearch g = some (x, y)) : IsNash g x y := by
  unfold shortSearch at h
  cases hw : findWin g with
  | some z =>
    rw [hw] at h
    cases h
    have hz : g z = (true, true) :=
      firstSatisfying_sound (fun t => g t = (true, true)) (cellList n) hw
    exact pure_nash hz
  | none =>
    rw [hw] at h
    cases hs : findCertificate g with
    | none =>
      rw [hs] at h
      cases h
    | some s =>
      rw [hs] at h
      cases h
      have hc : Certified g s := firstSatisfying_sound (Certified g) (squareList n) hs
      exact Certificate.isNash hc

theorem shortSearch_none_iff (g : Game n) :
    shortSearch g = none ↔ (∀ z, g z ≠ (true, true)) ∧ Y g = 0 := by
  rw [← findWin_none_iff g, ← findCertificate_none_iff g]
  unfold shortSearch
  cases findWin g <;> cases findCertificate g <;> simp

/-! The finite product law of all payoff bits. -/

noncomputable def bernWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

noncomputable def labelWeight (p : ℝ) (z : Label) : ℝ :=
  bernWeight p z.1 * bernWeight p z.2

noncomputable def gameWeight (p : ℝ) (g : Game n) : ℝ :=
  ∏ z, labelWeight p (g z)

open scoped Classical in
noncomputable def probability (p : ℝ) (P : Game n → Prop) : ℝ :=
  ∑ g : Game n, if P g then gameWeight p g else 0

noncomputable def expected (p : ℝ) (X : Game n → ℝ) : ℝ :=
  ∑ g : Game n, gameWeight p g * X g

theorem labelWeight_total (p : ℝ) : (∑ z : Label, labelWeight p z) = 1 := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool, labelWeight, bernWeight] <;> ring

theorem gameWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Game n) :
    0 ≤ gameWeight p g := by
  have hb (b : Bool) : 0 ≤ bernWeight p b := by
    cases b
    · exact sub_nonneg.mpr hp1
    · exact hp0
  unfold gameWeight labelWeight
  apply Finset.prod_nonneg
  intro z _
  exact mul_nonneg (hb _) (hb _)

/-- Factorization for arbitrary cellwise restrictions. Each cell may have
its own allowed set of ordered payoff labels. -/
theorem probability_rectangle (p : ℝ) (P : Cell n → Label → Prop)
    [∀ z, DecidablePred (P z)] :
    probability p (fun g : Game n => ∀ z, P z (g z)) =
      ∏ z, ∑ w : Label, if P z w then labelWeight p w else 0 := by
  unfold probability
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl ?_
  intro g _
  by_cases h : ∀ z, P z (g z)
  · rw [if_pos h]
    unfold gameWeight
    apply Finset.prod_congr rfl
    intro z _
    exact (if_pos (h z)).symm
  · rw [if_neg h]
    obtain ⟨z, hz⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ z)
    exact if_neg hz

theorem gameWeight_total (p : ℝ) (n : ℕ) :
    (∑ g : Game n, gameWeight p g) = 1 := by
  simpa [probability, labelWeight_total] using
    (probability_rectangle (n := n) p (fun _ _ => True))

theorem probability_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P Q : Game n → Prop} (h : ∀ g, P g → Q g) :
    probability p P ≤ probability p Q := by
  unfold probability
  apply Finset.sum_le_sum
  intro g _
  by_cases hg : P g
  · simp [hg, h g hg]
  · by_cases hq : Q g
    · simpa [hg, hq] using gameWeight_nonneg hp0 hp1 g
    · simp [hg, hq]

/-- Exact probability of reaching the second search under the full input law. -/
theorem findWin_none_probability (p : ℝ) (n : ℕ) :
    probability p (fun g : Game n => findWin g = none) = (1 - p ^ 2) ^ (n * n) := by
  have hw : (∑ w : Label, if w ≠ (true, true) then labelWeight p w else 0) =
      1 - p ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool, labelWeight, bernWeight] <;> ring
  have heq : (fun g : Game n => findWin g = none) =
      (fun g : Game n => ∀ z, g z ≠ (true, true)) :=
    funext (fun g => propext (findWin_none_iff g))
  rw [heq]
  refine (probability_rectangle (n := n) p (fun _ w => w ≠ (true, true))).trans ?_
  calc
    _ = ∏ _z : Cell n, (1 - p ^ 2) := Finset.prod_congr rfl (fun _ _ => hw)
    _ = _ := by simp [Cell, Fintype.card_prod]

theorem shortSearch_failure_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    probability p (fun g : Game n => shortSearch g = none) ≤ (1 - p ^ 2) ^ (n * n) ∧
    probability p (fun g : Game n => shortSearch g = none) ≤
      probability p (fun g : Game n => Y g = 0) := by
  constructor
  · rw [← findWin_none_probability p n]
    apply probability_mono hp0 hp1
    intro g hg
    exact (findWin_none_iff g).mpr ((shortSearch_none_iff g).mp hg).1
  · apply probability_mono hp0 hp1
    intro g hg
    exact ((shortSearch_none_iff g).mp hg).2

/-- Linearity reduces the mean certificate count to fixed-square events.
No independence between different certificate events is assumed. -/
theorem expected_Y_eq_sum (p : ℝ) (n : ℕ) :
    expected p (fun g : Game n => (Y g : ℝ)) =
      ∑ s : Square n, probability p (fun g : Game n => s ∈ certificates g) := by
  unfold expected probability
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro g _
  calc
    gameWeight p g * (Y g : ℝ) =
        ∑ s : Square n, if s ∈ certificates g then gameWeight p g else 0 := by
      rw [← Finset.sum_filter]
      have he : (Finset.univ.filter (fun s => s ∈ certificates g)) = certificates g := by
        apply Finset.ext
        intro s
        simp
      simp [he, Y, nsmul_eq_mul, mul_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s ∈ certificates g <;> simp [hs]

end FE214



namespace FE214

variable {n : ℕ}

noncomputable section

open scoped Classical

/-! Resampling under the finite product law. The identities below do not
require division by a label probability, even for degenerate parameters. -/

def redraw (p : ℝ) (z : Cell n) (X : Game n → ℝ) (g : Game n) : ℝ :=
  ∑ t : Label, labelWeight p t * X (Function.update g z t)

def swapLabel (z : Cell n) (a : Game n × Label) : Game n × Label :=
  (Function.update a.1 z a.2, a.1 z)

theorem swapLabel_twice (z : Cell n) (a : Game n × Label) :
    swapLabel z (swapLabel z a) = a := by
  rcases a with ⟨g, t⟩
  apply Prod.ext
  · funext c
    by_cases hc : c = z
    · subst c
      simp [swapLabel]
    · simp [swapLabel, Function.update_of_ne hc]
  · simp [swapLabel]

theorem swapLabel_weight (p : ℝ) (z : Cell n) (g : Game n) (t : Label) :
    gameWeight p (Function.update g z t) * labelWeight p (g z) =
      gameWeight p g * labelWeight p t := by
  have split (f : Game n) : gameWeight p f = labelWeight p (f z) *
      ∏ c ∈ (Finset.univ : Finset (Cell n)).erase z, labelWeight p (f c) :=
    (Finset.mul_prod_erase Finset.univ (fun c => labelWeight p (f c))
      (Finset.mem_univ z)).symm
  have hrest : (∏ c ∈ (Finset.univ : Finset (Cell n)).erase z,
      labelWeight p (Function.update g z t c)) =
      ∏ c ∈ (Finset.univ : Finset (Cell n)).erase z, labelWeight p (g c) := by
    apply Finset.prod_congr rfl
    intro c hc
    rw [Function.update_of_ne (Finset.mem_erase.mp hc).1]
  rw [split (Function.update g z t), split g, Function.update_self, hrest]
  ring

/-- Averaging over a fresh independent label leaves the expectation unchanged. -/
theorem expected_redraw (p : ℝ) (z : Cell n) (X : Game n → ℝ) :
    expected p (redraw p z X) = expected p X := by
  let e : (Game n × Label) ≃ (Game n × Label) :=
    { toFun := swapLabel z
      invFun := swapLabel z
      left_inv := swapLabel_twice z
      right_inv := swapLabel_twice z }
  let F : Game n × Label → ℝ :=
    fun a => gameWeight p a.1 * labelWeight p a.2 * X a.1
  calc
    expected p (redraw p z X) = ∑ a : Game n × Label, F (e a) := by
      rw [Fintype.sum_prod_type]
      unfold expected
      apply Finset.sum_congr rfl
      intro g _
      unfold redraw
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      change gameWeight p g * (labelWeight p t * X (Function.update g z t)) =
        gameWeight p (Function.update g z t) * labelWeight p (g z) *
          X (Function.update g z t)
      rw [swapLabel_weight, mul_assoc]
    _ = ∑ a : Game n × Label, F a := Equiv.sum_comp e F
    _ = expected p X := by
      rw [Fintype.sum_prod_type]
      unfold expected
      apply Finset.sum_congr rfl
      intro g _
      change (∑ t : Label, gameWeight p g * labelWeight p t * X g) = _
      rw [← Finset.sum_mul, ← Finset.mul_sum, labelWeight_total, mul_one]

theorem expected_scale (p a : ℝ) (X : Game n → ℝ) :
    expected p (fun g => a * X g) = a * expected p X := by
  unfold expected
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  ring

def eventInd (P : Prop) : ℝ := if P then 1 else 0

theorem eventInd_and (P Q : Prop) :
    eventInd (P ∧ Q) = eventInd P * eventInd Q := by
  by_cases h : P <;> simp [eventInd, h]

theorem probability_eq_expected (p : ℝ) (P : Game n → Prop) :
    probability p P = expected p (fun g => eventInd (P g)) := by
  unfold probability expected
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : P g <;> simp [eventInd, h]

theorem probability_congr (p : ℝ) {P Q : Game n → Prop}
    (h : ∀ g, P g ↔ Q g) : probability p P = probability p Q :=
  congrArg (probability p) (funext fun g => propext (h g))

theorem probability_true (p : ℝ) (n : ℕ) :
    probability p (fun _ : Game n => True) = 1 := by
  simpa [probability] using gameWeight_total p n

theorem probability_union (p : ℝ) (P Q : Game n → Prop)
    (hd : ∀ g, P g → Q g → False) :
    probability p (fun g => P g ∨ Q g) = probability p P + probability p Q := by
  unfold probability
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hp : P g
  · have hq : ¬ Q g := hd g hp
    simp [hp, hq]
  · simp [hp]

/-- Probability of a test on two independently sampled ordered labels. -/
def pairMass (p : ℝ) (A : Label → Label → Prop) : ℝ :=
  ∑ a : Label, labelWeight p a * ∑ b : Label, labelWeight p b * eventInd (A a b)

/-- The event B can depend arbitrarily on all the other cells. -/
theorem probability_two_cells (p : ℝ) {z u : Cell n} (hne : z ≠ u)
    (A : Label → Label → Prop) (B : Game n → Prop)
    (hB : ∀ g g' : Game n, (∀ t, t ≠ z → t ≠ u → g t = g' t) → (B g ↔ B g')) :
    probability p (fun g => A (g z) (g u) ∧ B g) =
      pairMass p A * probability p B := by
  let X : Game n → ℝ := fun g => eventInd (A (g z) (g u) ∧ B g)
  have hdraw : redraw p z (redraw p u X) =
      fun g => pairMass p A * eventInd (B g) := by
    funext g
    simp only [redraw, pairMass]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_assoc, Finset.sum_mul]
    apply congrArg (fun r : ℝ => labelWeight p a * r)
    apply Finset.sum_congr rfl
    intro b _
    have hb : B (Function.update (Function.update g z a) u b) ↔ B g := by
      apply hB
      intro t ht hu
      rw [Function.update_of_ne hu, Function.update_of_ne ht]
    simp only [X, Function.update_of_ne hne, Function.update_self, hb,
      eventInd_and, mul_assoc]
  calc
    probability p (fun g => A (g z) (g u) ∧ B g) = expected p X :=
      probability_eq_expected p _
    _ = expected p (redraw p z (redraw p u X)) :=
      (expected_redraw p u X).symm.trans (expected_redraw p z (redraw p u X)).symm
    _ = pairMass p A * probability p B := by
      rw [hdraw, expected_scale, probability_eq_expected]

/-- Factorization for an arbitrary finite collection of disjoint two-cell
blocks, retaining an arbitrary event on the complementary cells. -/
theorem probability_pairs {ι : Type} (p : ℝ) (s : Finset ι)
    (z u : ι → Cell n) (A : ι → Label → Label → Prop) (B : Game n → Prop)
    (hne : ∀ i ∈ s, z i ≠ u i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, j ≠ i →
      z j ≠ z i ∧ z j ≠ u i ∧ u j ≠ z i ∧ u j ≠ u i)
    (hB : ∀ i ∈ s, ∀ g g' : Game n,
      (∀ t, t ≠ z i → t ≠ u i → g t = g' t) → (B g ↔ B g')) :
    probability p (fun g => (∀ i ∈ s, A i (g (z i)) (g (u i))) ∧ B g) =
      (∏ i ∈ s, pairMass p (A i)) * probability p B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' : i ∈ insert i s := Finset.mem_insert_self _ _
    have hsub (j : ι) (hj : j ∈ s) : j ∈ insert i s :=
      Finset.mem_insert.mpr (Or.inr hj)
    have ih' := ih (fun j hj => hne j (hsub j hj))
      (fun j hj k hk => hsep j (hsub j hj) k (hsub k hk))
      (fun j hj => hB j (hsub j hj))
    let rest : Game n → Prop :=
      fun g => (∀ j ∈ s, A j (g (z j)) (g (u j))) ∧ B g
    have hrest : ∀ g g' : Game n,
        (∀ t, t ≠ z i → t ≠ u i → g t = g' t) → (rest g ↔ rest g') := by
      intro g g' hagree
      refine and_congr ?_ (hB i hi' g g' hagree)
      refine forall_congr' (fun j => forall_congr' (fun hj => ?_))
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      obtain ⟨hzz, hzu, huz, huu⟩ := hsep i hi' j (hsub j hj) hji
      rw [hagree (z j) hzz hzu, hagree (u j) huz huu]
    have step := probability_two_cells p (hne i hi') (A i) rest hrest
    simp only [Finset.forall_mem_insert, and_assoc, Finset.prod_insert hi]
    refine step.trans ?_
    dsimp only [rest]
    rw [ih', mul_assoc]

/-! The probability of a fixed certificate. -/

def edgeProb (p : ℝ) : ℝ := 2 * p - p ^ 2

def sparseTest (x y : Label) : Prop :=
  ¬ (x ≠ (false, false) ∧ y ≠ (false, false))

theorem pairMass_fixed (p : ℝ) (a b : Label) :
    pairMass p (fun x y => x = a ∧ y = b) = labelWeight p a * labelWeight p b := by
  unfold pairMass
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [eventInd]
    · intro t _ ht
      simp [eventInd, ht]
    · simp
  · intro t _ ht
    simp [eventInd, ht]
  · simp

theorem pairMass_sparseTest (p : ℝ) :
    pairMass p sparseTest = 1 - edgeProb p ^ 2 := by
  simp [pairMass, Label, Fintype.sum_prod_type, eventInd, sparseTest,
    labelWeight, bernWeight, edgeProb] <;> ring

def outside (i k : Fin n) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin n)).erase i).erase k

theorem mem_outside {i k r : Fin n} :
    r ∈ outside i k ↔ r ≠ i ∧ r ≠ k := by
  simp [outside, and_comm]

theorem outside_card {i k : Fin n} (hik : i ≠ k) :
    (outside i k).card = n - 2 := by
  have hk : k ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩
  unfold outside
  rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

/-- In the two selected columns each row contributes one test. For the
selected rows it fixes the labels. For all others it excludes a common edge. -/
def lineTest (i k : Fin n) (b : Bool) (r : Fin n) (x y : Label) : Prop :=
  if r = i then x = (b, !b) ∧ y = (!b, b)
  else if r = k then x = (!b, b) ∧ y = (b, !b)
  else sparseTest x y

def patternEvent (i k j l : Fin n) (b : Bool) (g : Game n) : Prop :=
  (∀ r ∈ (Finset.univ : Finset (Fin n)),
    lineTest i k b r (g (r, j)) (g (r, l))) ∧
  (∀ c ∈ outside j l, sparseTest (g (i, c)) (g (k, c)))

theorem pattern_labels {i k j l : Fin n} {b : Bool} {g : Game n}
    (hik : i ≠ k) (h : patternEvent i k j l b g) :
    (g (i, j) = (b, !b) ∧ g (i, l) = (!b, b)) ∧
    (g (k, j) = (!b, b) ∧ g (k, l) = (b, !b)) := by
  constructor
  · simpa [lineTest] using h.1 i (Finset.mem_univ _)
  · simpa [lineTest, hik.symm] using h.1 k (Finset.mem_univ _)

theorem pattern_certificate {i k j l : Fin n} {b : Bool} {g : Game n}
    (hik : i < k) (hjl : j < l) (h : patternEvent i k j l b g) :
    Certificate g i k j l := by
  obtain ⟨⟨hij, hil⟩, ⟨hkj, hkl⟩⟩ := pattern_labels hik.ne h
  have hbits : (b, !b) ≠ (false, false) ∧ (!b, b) ≠ (false, false) := by
    cases b <;> simp
  refine ⟨hik, hjl, ⟨b, hij, hil, hkj, hkl⟩, ?_, ?_⟩
  · intro r
    constructor
    · intro he
      by_cases hi : r = i
      · exact Or.inl hi
      by_cases hk : r = k
      · exact Or.inr hk
      have hno : sparseTest (g (r, j)) (g (r, l)) := by
        simpa [lineTest, hi, hk] using h.1 r (Finset.mem_univ _)
      exact False.elim (hno he)
    · rintro (hr | hr)
      · unfold Edge
        rw [hr, hij, hil]
        exact hbits
      · unfold Edge
        rw [hr, hkj, hkl]
        exact ⟨hbits.2, hbits.1⟩
  · intro c
    constructor
    · intro he
      by_contra hn
      have hc : c ∈ outside j l := mem_outside.mpr
        ⟨fun h' => hn (Or.inl h'), fun h' => hn (Or.inr h')⟩
      exact h.2 c hc he
    · rintro (hc | hc)
      · unfold Edge
        rw [hc, hij, hkj]
        exact hbits
      · unfold Edge
        rw [hc, hil, hkl]
        exact ⟨hbits.2, hbits.1⟩

theorem Certificate.patterns {i k j l : Fin n} {g : Game n}
    (h : Certificate g i k j l) :
    patternEvent i k j l true g ∨ patternEvent i k j l false g := by
  obtain ⟨b, hij, hil, hkj, hkl⟩ := h.alternating
  have hb : patternEvent i k j l b g := by
    constructor
    · intro r _
      by_cases hi : r = i
      · subst r
        simp [lineTest, hij, hil]
      by_cases hk : r = k
      · subst r
        simp [lineTest, hi, hkj, hkl]
      have hno : sparseTest (g (r, j)) (g (r, l)) :=
        fun he => ((h.commonRows r).mp he).elim hi hk
      simpa [lineTest, hi, hk] using hno
    · intro c hc he
      obtain ⟨hj, hl⟩ := mem_outside.mp hc
      exact ((h.commonCols c).mp he).elim hj hl
  cases b with
  | false => exact Or.inr hb
  | true => exact Or.inl hb

theorem lineTest_product (p : ℝ) {i k : Fin n} (hik : i ≠ k) (b : Bool) :
    (∏ r : Fin n, pairMass p (lineTest i k b r)) =
      (p * (1 - p)) ^ 4 * (1 - edgeProb p ^ 2) ^ (n - 2) := by
  let f : Fin n → ℝ := fun r => pairMass p (lineTest i k b r)
  have hi : f i = (p * (1 - p)) ^ 2 := by
    have ht : lineTest i k b i = (fun x y => x = (b, !b) ∧ y = (!b, b)) := by
      funext x y
      simp [lineTest]
    change pairMass p (lineTest i k b i) = _
    rw [ht, pairMass_fixed]
    cases b <;> simp [labelWeight, bernWeight] <;> ring
  have hk : f k = (p * (1 - p)) ^ 2 := by
    have ht : lineTest i k b k = (fun x y => x = (!b, b) ∧ y = (b, !b)) := by
      funext x y
      simp [lineTest, hik.symm]
    change pairMass p (lineTest i k b k) = _
    rw [ht, pairMass_fixed]
    cases b <;> simp [labelWeight, bernWeight] <;> ring
  have ho : (∏ r ∈ outside i k, f r) = (1 - edgeProb p ^ 2) ^ (n - 2) := by
    calc
      _ = ∏ _r ∈ outside i k, (1 - edgeProb p ^ 2) := by
        apply Finset.prod_congr rfl
        intro r hr
        obtain ⟨hri, hrk⟩ := mem_outside.mp hr
        have ht : lineTest i k b r = sparseTest := by
          funext x y
          simp [lineTest, hri, hrk]
        exact (congrArg (pairMass p) ht).trans (pairMass_sparseTest p)
      _ = _ := by rw [Finset.prod_const, outside_card hik]
  have hk' : k ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩
  change (∏ r, f r) = _
  unfold outside at ho
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ f hk', hi, hk, ho]
  ring

/-- One alternating pattern, including every outside best-reply test. The
row blocks occupy the two selected columns and the column blocks avoid them. -/
theorem pattern_probability (p : ℝ) {i k j l : Fin n}
    (hik : i ≠ k) (hjl : j ≠ l) (b : Bool) :
    probability p (patternEvent i k j l b) =
      (p * (1 - p)) ^ 4 * (1 - edgeProb p ^ 2) ^ (2 * (n - 2)) := by
  let Col : Game n → Prop :=
    fun g => ∀ c ∈ outside j l, sparseTest (g (i, c)) (g (k, c))
  have hc : probability p Col = (1 - edgeProb p ^ 2) ^ (n - 2) := by
    have hf := probability_pairs p (outside j l) (fun c => (i, c)) (fun c => (k, c))
      (fun _ => sparseTest) (fun _ => True)
      (by intro c _; simp [hik])
      (by intro c _ d _ hdc; simp [hdc])
      (by intro c _ g g' _; exact Iff.rfl)
    simpa only [Col, and_true, pairMass_sparseTest, Finset.prod_const,
      outside_card hjl, probability_true, mul_one] using hf
  have hs : ∀ r ∈ (Finset.univ : Finset (Fin n)), ∀ g g' : Game n,
      (∀ t, t ≠ (r, j) → t ≠ (r, l) → g t = g' t) → (Col g ↔ Col g') := by
    intro r _ g g' hagree
    unfold Col
    refine forall_congr' (fun c => forall_congr' (fun h => ?_))
    obtain ⟨hcj, hcl⟩ := mem_outside.mp h
    rw [hagree (i, c) (by simp [hcj]) (by simp [hcl]),
      hagree (k, c) (by simp [hcj]) (by simp [hcl])]
  have hf := probability_pairs p (Finset.univ : Finset (Fin n))
    (fun r => (r, j)) (fun r => (r, l)) (lineTest i k b) Col
    (by intro r _; simp [hjl])
    (by intro r _ t _ htr; simp [htr]) hs
  rw [hc, lineTest_product p hik b] at hf
  refine hf.trans ?_
  rw [two_mul, pow_add]
  ring

theorem certificate_probability_of_lt (p : ℝ) {i k j l : Fin n}
    (hik : i < k) (hjl : j < l) :
    probability p (fun g : Game n => Certificate g i k j l) =
      2 * (p * (1 - p)) ^ 4 * (1 - edgeProb p ^ 2) ^ (2 * (n - 2)) := by
  have he (g : Game n) : Certificate g i k j l ↔
      patternEvent i k j l true g ∨ patternEvent i k j l false g := by
    constructor
    · exact Certificate.patterns
    · rintro (ht | hf)
      · exact pattern_certificate hik hjl ht
      · exact pattern_certificate hik hjl hf
  have hd (g : Game n) (ht : patternEvent i k j l true g)
      (hf : patternEvent i k j l false g) : False := by
    have hx := ((pattern_labels hik.ne ht).1.1).symm.trans (pattern_labels hik.ne hf).1.1
    cases hx
  rw [probability_congr p he,
    probability_union p (patternEvent i k j l true) (patternEvent i k j l false) hd,
    pattern_probability p hik.ne hjl.ne true, pattern_probability p hik.ne hjl.ne false]
  ring

/-! Counting increasing pairs without a division in the finite indexing type. -/

def incWeight (u : Cell n) : ℝ := eventInd (u.1 < u.2)

theorem incWeight_sum (n : ℕ) :
    (∑ u : Cell n, incWeight u) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hswap : (∑ u : Cell n, incWeight u.swap) = ∑ u : Cell n, incWeight u :=
    Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) incWeight
  have hdiag : (∑ u : Cell n, eventInd (u.1 = u.2)) = (n : ℝ) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single i]
        · simp [eventInd]
        · intro j _ hji
          simp [eventInd, Ne.symm hji]
        · simp
      _ = _ := by simp
  have ht : (∑ u : Cell n, incWeight u) + (∑ u : Cell n, incWeight u.swap) +
      (∑ u : Cell n, eventInd (u.1 = u.2)) = (n : ℝ) * (n : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _u : Cell n, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        rintro ⟨i, k⟩ _
        rcases lt_trichotomy i k with h | h | h
        · simp [incWeight, eventInd, h, h.ne, not_lt_of_ge h.le]
        · simp [incWeight, eventInd, h]
        · simp [incWeight, eventInd, h, h.ne', not_lt_of_ge h.le]
      _ = _ := by simp [Cell, Fintype.card_prod]
  rw [hswap, hdiag] at ht
  nlinarith only [ht]

theorem square_probability (p : ℝ) (s : Square n) :
    probability p (fun g : Game n => s ∈ certificates g) =
      incWeight s.1 * (incWeight s.2 *
        (2 * (p * (1 - p)) ^ 4 * (1 - edgeProb p ^ 2) ^ (2 * (n - 2)))) := by
  rcases s with ⟨⟨i, k⟩, ⟨j, l⟩⟩
  have he : (fun g : Game n => ((i, k), (j, l)) ∈ certificates g) =
      (fun g : Game n => Certificate g i k j l) := by
    funext g
    exact propext (mem_certificates (g := g) (s := ((i, k), (j, l))))
  rw [he]
  by_cases hr : i < k
  · by_cases hc : j < l
    · rw [certificate_probability_of_lt p hr hc]
      simp [incWeight, eventInd, hr, hc]
    · have hnot (g : Game n) : ¬ Certificate g i k j l := fun h => hc h.cols
      simp [probability, hnot, incWeight, eventInd, hc]
  · have hnot (g : Game n) : ¬ Certificate g i k j l := fun h => hr h.rows
    simp [probability, hnot, incWeight, eventInd, hr]

/-- Exact mean under the original joint law, with no conditioning on the
failure of the pure-equilibrium search. -/
theorem expected_Y (p : ℝ) (n : ℕ) :
    expected p (fun g : Game n => (Y g : ℝ)) =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 *
        (2 * (p * (1 - p)) ^ 4 * (1 - edgeProb p ^ 2) ^ (2 * (n - 2))) := by
  rw [expected_Y_eq_sum]
  simp only [square_probability]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, incWeight_sum]
  ring

/-! Quantitative estimates in the square-root-density band. -/

theorem band_square {α β p : ℝ} (ha : 0 ≤ α)
    (hl : α ≤ p * Real.sqrt (n : ℝ)) (hu : p * Real.sqrt (n : ℝ) ≤ β) :
    α ^ 2 ≤ p ^ 2 * (n : ℝ) ∧ p ^ 2 * (n : ℝ) ≤ β ^ 2 := by
  have hx : (p * Real.sqrt (n : ℝ)) ^ 2 = p ^ 2 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h₁ := pow_le_pow_left₀ ha hl 2
  have h₂ := pow_le_pow_left₀ (ha.trans hl) hu 2
  rw [hx] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem survival_lower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (k : ℕ) :
    Real.exp (-(2 * x) * (k : ℝ)) ≤ (1 - x) ^ k := by
  have h : Real.exp (-(2 * x)) ≤ 1 - x := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      (1 : ℝ) ≤ (1 - x) * (2 * x + 1) := by
        nlinarith only [mul_nonneg hx0 (show 0 ≤ 1 - 2 * x by linarith)]
      _ ≤ (1 - x) * Real.exp (2 * x) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
  rw [mul_comm (-(2 * x)) (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h k

/-- A finite-size version of the uniform mean lower bound. The size
hypothesis implies p ≤ 1/2 and bounds the squared edge probability by 1/2. -/
theorem expected_Y_lower_band {α β p : ℝ} (ha : 0 < α) (hp0 : 0 ≤ p)
    (hl : α ≤ p * Real.sqrt (n : ℝ)) (hu : p * Real.sqrt (n : ℝ) ≤ β)
    (hn : 2 ≤ n) (hsize : 8 * β ^ 2 ≤ (n : ℝ)) :
    α ^ 4 * Real.exp (-(16 * β ^ 2)) / 128 * (n : ℝ) ^ 2 ≤
      expected p (fun g : Game n => (Y g : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := band_square ha.le hl hu
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hp2 : p ^ 2 ≤ 1 / 8 := by
    by_contra h
    have hbad := mul_lt_mul_of_pos_right (lt_of_not_ge h) hn0
    linarith only [hbad, hhi, hsize]
  have hph : p ≤ 1 / 2 := by
    nlinarith only [hp2, sq_nonneg (p - 1 / 2)]
  have hq0 : 0 ≤ edgeProb p := by
    unfold edgeProb
    nlinarith only [mul_nonneg hp0 (show 0 ≤ 2 - p by linarith)]
  have hq2 : edgeProb p ^ 2 ≤ 4 * p ^ 2 := by
    have hu' : edgeProb p ≤ 2 * p := sub_le_self _ (sq_nonneg p)
    calc
      _ ≤ (2 * p) ^ 2 := pow_le_pow_left₀ hq0 hu' 2
      _ = _ := by ring
  have he : edgeProb p ^ 2 * (n : ℝ) ≤ 4 * β ^ 2 := by
    calc
      _ ≤ 4 * p ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hq2 hn0.le
      _ = 4 * (p ^ 2 * (n : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hhi (by norm_num)
  have hqhalf : edgeProb p ^ 2 ≤ 1 / 2 := by linarith only [hq2, hp2]
  have hsurv : Real.exp (-(16 * β ^ 2)) ≤
      (1 - edgeProb p ^ 2) ^ (2 * (n - 2)) := by
    have hk : ((2 * (n - 2) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le n 2)
    refine le_trans ?_ (survival_lower (sq_nonneg (edgeProb p)) hqhalf (2 * (n - 2)))
    rw [Real.exp_le_exp]
    calc
      -(16 * β ^ 2) ≤ -(4 * (edgeProb p ^ 2 * (n : ℝ))) := by linarith only [he]
      _ = -(2 * edgeProb p ^ 2) * (2 * (n : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hk (neg_nonpos.mpr (by positivity))
  let m : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 2
  let t : ℝ := p * (1 - p)
  have hm : (n : ℝ) ^ 2 / 4 ≤ m := by
    dsimp [m]
    nlinarith only [mul_nonneg hn0.le (sub_nonneg.mpr hn2)]
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  have ht : p / 2 ≤ t := by
    dsimp [t]
    nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr hph)]
  have hmt : (n : ℝ) * α ^ 2 / 16 ≤ m * t ^ 2 := by
    calc
      _ ≤ (n : ℝ) * (p ^ 2 * (n : ℝ)) / 16 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hn0.le) (by norm_num)
      _ = (n : ℝ) ^ 2 / 4 * (p / 2) ^ 2 := by ring
      _ ≤ m * t ^ 2 := mul_le_mul hm (pow_le_pow_left₀ (by positivity) ht 2)
        (sq_nonneg _) hm0
  have hpow : α ^ 4 / 128 * (n : ℝ) ^ 2 ≤ m ^ 2 * (2 * t ^ 4) := by
    calc
      _ = 2 * ((n : ℝ) * α ^ 2 / 16) ^ 2 := by ring
      _ ≤ 2 * (m * t ^ 2) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hmt 2) (by norm_num)
      _ = _ := by ring
  rw [expected_Y]
  calc
    _ = (α ^ 4 / 128 * (n : ℝ) ^ 2) * Real.exp (-(16 * β ^ 2)) := by ring
    _ ≤ m ^ 2 * (2 * t ^ 4) * (1 - edgeProb p ^ 2) ^ (2 * (n - 2)) :=
      mul_le_mul hpow hsurv (Real.exp_pos _).le (by positivity)
    _ = _ := by dsimp [m, t]; ring

/-- The exponential bound for the probability of starting the second search. -/
theorem findWin_none_exp {α p : ℝ} (ha : 0 ≤ α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hl : α ≤ p * Real.sqrt (n : ℝ)) :
    probability p (fun g : Game n => findWin g = none) ≤
      Real.exp (-(α ^ 2 * (n : ℝ))) := by
  have hx : α ^ 2 ≤ p ^ 2 * (n : ℝ) := by
    have h := pow_le_pow_left₀ ha hl 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
    exact h
  have h0 : 0 ≤ 1 - p ^ 2 := by
    apply sub_nonneg.mpr
    simpa using pow_le_pow_left₀ hp0 hp1 2
  have h1 : 1 - p ^ 2 ≤ Real.exp (-(p ^ 2)) := by
    linarith only [Real.add_one_le_exp (-(p ^ 2))]
  rw [findWin_none_probability]
  refine (pow_le_pow_left₀ h0 h1 (n * n)).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul]
  calc
    (n : ℝ) * (n : ℝ) * -(p ^ 2) = -(p ^ 2 * (n : ℝ) * (n : ℝ)) := by ring
    _ ≤ _ := neg_le_neg (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg n))

end

end FE214



namespace FE214

variable {n : ℕ}

noncomputable section

open scoped Classical

/-! Finite expectation identities for successive exposure. -/

theorem labelWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Label) :
    0 ≤ labelWeight p a := by
  have hb (b : Bool) : 0 ≤ bernWeight p b := by
    cases b
    · exact sub_nonneg.mpr hp1
    · exact hp0
  exact mul_nonneg (hb _) (hb _)

theorem edgeProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ edgeProb p := by
  unfold edgeProb
  nlinarith only [mul_nonneg hp0 (show 0 ≤ 2 - p by linarith)]

theorem expected_const (p a : ℝ) (n : ℕ) :
    expected p (fun _ : Game n => a) = a := by
  unfold expected
  rw [← Finset.sum_mul, gameWeight_total, one_mul]

theorem expected_add (p : ℝ) (X Z : Game n → ℝ) :
    expected p (fun g => X g + Z g) = expected p X + expected p Z := by
  simp only [expected, mul_add, Finset.sum_add_distrib]

theorem expected_sub (p : ℝ) (X Z : Game n → ℝ) :
    expected p (fun g => X g - Z g) = expected p X - expected p Z := by
  simp only [expected, mul_sub, Finset.sum_sub_distrib]

theorem expected_sum {ι : Type} [Fintype ι] (p : ℝ) (X : Game n → ι → ℝ) :
    expected p (fun g => ∑ i, X g i) = ∑ i, expected p (fun g => X g i) := by
  simp only [expected, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expected_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X Z : Game n → ℝ} (h : ∀ g, X g ≤ Z g) : expected p X ≤ expected p Z := by
  unfold expected
  exact Finset.sum_le_sum (fun g _ =>
    mul_le_mul_of_nonneg_left (h g) (gameWeight_nonneg hp0 hp1 g))

theorem expected_abs_sub_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X Z H : Game n → ℝ} (h : ∀ g, |X g - Z g| ≤ H g) :
    |expected p X - expected p Z| ≤ expected p H := by
  apply abs_le.mpr
  constructor
  · have hu : expected p Z - expected p X ≤ expected p H := by
      rw [← expected_sub]
      apply expected_mono hp0 hp1
      intro g
      linarith only [(abs_le.mp (h g)).1]
    linarith only [hu]
  · rw [← expected_sub]
    exact expected_mono hp0 hp1 (fun g => (abs_le.mp (h g)).2)

/-- The numerical indicator that a cell is an edge of the incidence graph. -/
def edgeValue (a : Label) : ℝ := eventInd (a ≠ (false, false))

theorem edgeValue_nonneg (a : Label) : 0 ≤ edgeValue a := by
  by_cases h : a = (false, false) <;> simp [edgeValue, eventInd, h]

theorem edgeValue_le_one (a : Label) : edgeValue a ≤ 1 := by
  by_cases h : a = (false, false) <;> simp [edgeValue, eventInd, h]

theorem edgeValue_mass (p : ℝ) :
    (∑ a : Label, labelWeight p a * edgeValue a) = edgeProb p := by
  rw [Fintype.sum_prod_type]
  simp [edgeValue, eventInd, labelWeight, bernWeight, edgeProb] <;> ring

theorem expected_edgeValue (p : ℝ) (z : Cell n) :
    expected p (fun g => edgeValue (g z)) = edgeProb p := by
  rw [← expected_redraw p z (fun g => edgeValue (g z))]
  change expected p (fun g : Game n => ∑ a : Label,
    labelWeight p a * edgeValue (Function.update g z a z)) = edgeProb p
  simp only [Function.update_self, edgeValue_mass, expected_const]

/-! A one-label exponential inequality. Centering at the empty label
retains the factor equal to the probability of a nonempty label. -/

theorem exp_quadratic_upper {x b : ℝ} (hb : 0 ≤ b) (hx : x ≤ b) :
    Real.exp x ≤ 1 + x + Real.exp b * x ^ 2 := by
  have h : Real.exp x ≤ 1 + x * Real.exp x := by
    have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x))
      (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
    linarith only [h']
  rcases le_total 0 x with hx0 | hx0
  · have hu := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hx0
    have he : Real.exp x ≤ 1 + x * Real.exp b := by linarith only [h, hu]
    have ht := mul_le_mul_of_nonneg_left he hx0
    linarith only [h, ht]
  · have he := mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) hx0
    have hb' : 1 ≤ Real.exp b := by linarith only [hb, Real.add_one_le_exp b]
    have ht := mul_le_mul_of_nonneg_right hb' (sq_nonneg x)
    linarith only [h, he, ht]

/-- Coefficient multiplying the sum of squared exposure radii. -/
def tiltRate (n : ℕ) (p s : ℝ) : ℝ :=
  s ^ 2 * Real.exp (s * (2 * (n : ℝ))) * edgeProb p

theorem tiltRate_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    0 ≤ tiltRate n p s :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (edgeProb_nonneg hp0 hp1)

theorem label_exp_upper {s h : ℝ} (hs : 0 ≤ s) (hh : h ≤ 2 * (n : ℝ))
    (f : Label → ℝ) (hf : ∀ a b, |f a - f b| ≤ h) (a : Label) :
    Real.exp (s * (f (false, false) - f a)) ≤
      1 + s * (f (false, false) - f a) +
        (s ^ 2 * Real.exp (s * (2 * (n : ℝ))) * h ^ 2) * edgeValue a := by
  by_cases ha : a = (false, false)
  · subst a
    simp [edgeValue, eventInd]
  have hd := hf (false, false) a
  have hu : s * (f (false, false) - f a) ≤ s * (2 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (((le_abs_self _).trans hd).trans hh) hs
  have hsq : (f (false, false) - f a) ^ 2 ≤ h ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hv : edgeValue a = 1 := by simp [edgeValue, eventInd, ha]
  refine (exp_quadratic_upper (by positivity) hu).trans ?_
  rw [hv, mul_one]
  refine add_le_add le_rfl ?_
  calc
    _ = s ^ 2 * Real.exp (s * (2 * (n : ℝ))) * (f (false, false) - f a) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- The exponential supermartingale inequality for one independent label.
The range bound may depend on the previously observed labels. -/
theorem centered_label_exp {p s h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs : 0 ≤ s) (hh : h ≤ 2 * (n : ℝ))
    (f : Label → ℝ) (hf : ∀ a b, |f a - f b| ≤ h) :
    (∑ a : Label, labelWeight p a * Real.exp
      (s * ((∑ b : Label, labelWeight p b * f b) - f a) - tiltRate n p s * h ^ 2)) ≤ 1 := by
  let m : ℝ := ∑ b : Label, labelWeight p b * f b
  let d : ℝ := f (false, false)
  let A : ℝ := s ^ 2 * Real.exp (s * (2 * (n : ℝ))) * h ^ 2
  let C : ℝ := s * (d - m) + tiltRate n p s * h ^ 2
  have hraw : (∑ a : Label, labelWeight p a * Real.exp (s * (d - f a))) ≤
      Real.exp C := by
    calc
      _ ≤ ∑ a : Label, labelWeight p a * (1 + s * (d - f a) + A * edgeValue a) := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (label_exp_upper hs hh f hf a)
          (labelWeight_nonneg hp0 hp1 a)
      _ = ∑ a : Label, ((1 + s * d) * labelWeight p a -
          s * (labelWeight p a * f a) + A * (labelWeight p a * edgeValue a)) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = C + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          labelWeight_total, edgeValue_mass]
        dsimp only [C, m, A, tiltRate]
        ring
      _ ≤ _ := Real.add_one_le_exp C
  calc
    _ = Real.exp (-C) * (∑ a : Label, labelWeight p a * Real.exp (s * (d - f a))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_left_comm (Real.exp (-C)), ← Real.exp_add]
      apply congrArg (fun t : ℝ => labelWeight p a * Real.exp t)
      dsimp only [C, m]
      ring
    _ ≤ Real.exp (-C) * Real.exp C :=
      mul_le_mul_of_nonneg_left hraw (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-! A finite implementation of conditioning on the past. Cells in S are
still unobserved. Their values are supplied by an independent full game. -/

def fillFuture (S : Finset (Cell n)) (g t : Game n) : Game n :=
  fun z => if z ∈ S then t z else g z

def futureMean (p : ℝ) (S : Finset (Cell n)) (X : Game n → ℝ) (g : Game n) : ℝ :=
  expected p (fun t => X (fillFuture S g t))

theorem futureMean_empty (p : ℝ) (X : Game n → ℝ) (g : Game n) :
    futureMean p ∅ X g = X g := by
  have he (t : Game n) : fillFuture ∅ g t = g := by
    funext c
    simp [fillFuture]
  simp only [futureMean, he, expected_const]

theorem futureMean_univ (p : ℝ) (X : Game n → ℝ) (g : Game n) :
    futureMean p Finset.univ X g = expected p X := by
  have he (t : Game n) : fillFuture Finset.univ g t = t := by
    funext c
    simp [fillFuture]
  simp only [futureMean, he]

theorem fillFuture_insert {S : Finset (Cell n)} {z : Cell n} (hz : z ∉ S)
    (g t : Game n) (a : Label) :
    fillFuture (insert z S) g (Function.update t z a) =
      fillFuture S (Function.update g z a) t := by
  funext u
  by_cases hu : u = z
  · subst u
    simp [fillFuture, hz]
  · simp [fillFuture, hu, Function.update_of_ne hu]

/-- The next label is averaged with its original law. This identity is
valid without dividing by the probability of any particular past. -/
theorem futureMean_insert (p : ℝ) {S : Finset (Cell n)} {z : Cell n} (hz : z ∉ S)
    (X : Game n → ℝ) (g : Game n) :
    futureMean p (insert z S) X g =
      ∑ a : Label, labelWeight p a * futureMean p S X (Function.update g z a) := by
  unfold futureMean
  rw [← expected_redraw p z (fun t => X (fillFuture (insert z S) g t))]
  change expected p (fun t : Game n => ∑ a : Label,
    labelWeight p a * X (fillFuture (insert z S) g (Function.update t z a))) = _
  rw [expected_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [fillFuture_insert hz, expected_scale]

theorem fillFuture_agrees (S : Finset (Cell n)) (z : Cell n)
    (g t : Game n) (a : Label) :
    AgreesOff (fillFuture S (Function.update g z a) t)
      (fillFuture (insert z S) g t) z.1 z.2 := by
  intro r c hn
  have hne : (r, c) ≠ z := by
    intro he
    rcases hn with hr | hc
    · exact hr (congrArg Prod.fst he)
    · exact hc (congrArg Prod.snd he)
  simp [fillFuture, hne, Function.update_of_ne hne]

/-! Endpoint degrees and bounds on the exposure radii. -/

def rowDegree (g : Game n) (i : Fin n) : ℝ :=
  ∑ j, edgeValue (g (i, j))

def colDegree (g : Game n) (j : Fin n) : ℝ :=
  ∑ i, edgeValue (g (i, j))

def degreeSum (z : Cell n) (g : Game n) : ℝ := rowDegree g z.1 + colDegree g z.2

def degreeScale (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * edgeProb p

def countReal (g : Game n) : ℝ := (Y g : ℝ)

theorem lineDegree_bounds (v : Fin n → Label) :
    0 ≤ (∑ i, edgeValue (v i)) ∧ (∑ i, edgeValue (v i)) ≤ (n : ℝ) := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => edgeValue_nonneg _)
  · calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => edgeValue_le_one _)
      _ = _ := by simp

theorem rowDegree_bounds (g : Game n) (i : Fin n) :
    0 ≤ rowDegree g i ∧ rowDegree g i ≤ (n : ℝ) :=
  lineDegree_bounds (fun j => g (i, j))

theorem colDegree_bounds (g : Game n) (j : Fin n) :
    0 ≤ colDegree g j ∧ colDegree g j ≤ (n : ℝ) :=
  lineDegree_bounds (fun i => g (i, j))

theorem degreeSum_bounds (z : Cell n) (g : Game n) :
    0 ≤ degreeSum z g ∧ degreeSum z g ≤ 2 * (n : ℝ) := by
  unfold degreeSum
  rw [two_mul]
  exact ⟨add_nonneg (rowDegree_bounds g _).1 (colDegree_bounds g _).1,
    add_le_add (rowDegree_bounds g _).2 (colDegree_bounds g _).2⟩

theorem incidentExcept_le_sum (e : Fin n → Fin n → Prop) [DecidableRel e]
    (a b : Fin n) :
    ((incidentExcept e a b).card : ℝ) ≤ ∑ r, eventInd (e r b) := by
  calc
    _ = ∑ _r ∈ incidentExcept e a b, (1 : ℝ) := by simp
    _ ≤ _ := by
      rw [incidentExcept, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro r _
      by_cases hr : r = a
      · subst r
        by_cases he : e a b <;> simp [eventInd, he]
      · by_cases he : e r b <;> simp [eventInd, he, hr]

theorem cellInfluence_le_degreeSum (g : Game n) (z : Cell n) :
    (cellInfluence g z.1 z.2 : ℝ) ≤ degreeSum z g := by
  unfold cellInfluence degreeSum
  rw [Nat.cast_add, add_comm (rowDegree g z.1)]
  exact add_le_add (incidentExcept_le_sum (Edge g) z.1 z.2)
    (incidentExcept_le_sum (columnEdge g) z.2 z.1)

/-- Conditional expected endpoint degree before the next observation. -/
def exposureRadius (p : ℝ) (S : Finset (Cell n)) (z : Cell n) (g : Game n) : ℝ :=
  futureMean p (insert z S) (degreeSum z) g

theorem exposureRadius_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Cell n)) (z : Cell n) (g : Game n) :
    0 ≤ exposureRadius p S z g ∧ exposureRadius p S z g ≤ 2 * (n : ℝ) := by
  unfold exposureRadius futureMean
  constructor
  · rw [← expected_const p 0 n]
    exact expected_mono hp0 hp1 (fun t => (degreeSum_bounds z _).1)
  · rw [← expected_const p (2 * (n : ℝ)) n]
    exact expected_mono hp0 hp1 (fun t => (degreeSum_bounds z _).2)

/-- Common future labels couple any two choices of the next observation. -/
theorem future_count_gap {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Cell n)) (z : Cell n) (g : Game n) (a b : Label) :
    |futureMean p S countReal (Function.update g z a) -
      futureMean p S countReal (Function.update g z b)| ≤ exposureRadius p S z g := by
  unfold exposureRadius futureMean
  apply expected_abs_sub_le hp0 hp1
  intro t
  have ha := fillFuture_agrees S z g t a
  have hb := fillFuture_agrees S z g t b
  have hab : AgreesOff (fillFuture S (Function.update g z a) t)
      (fillFuture S (Function.update g z b) t) z.1 z.2 :=
    fun r c h => (ha r c h).trans (hb r c h).symm
  refine (one_cell_bound hab).trans ?_
  rw [ha.influence_eq]
  exact cellInfluence_le_degreeSum _ _

/-- For every completion, each observed edge contributes at most its final
indicator. Each unobserved edge contributes its unconditional probability. -/
theorem future_edge_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Cell n)) (g u : Game n) (c : Cell n) :
    expected p (fun t => edgeValue (fillFuture S g t c)) ≤
      edgeValue (fillFuture S g u c) + edgeProb p := by
  by_cases hc : c ∈ S
  · simp only [fillFuture, if_pos hc, expected_edgeValue]
    linarith only [edgeValue_nonneg (u c)]
  · simp only [fillFuture, if_neg hc, expected_const]
    linarith only [edgeProb_nonneg hp0 hp1]

theorem future_line_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Cell n)) (g u : Game n) (v : Fin n → Cell n) :
    expected p (fun t => ∑ i, edgeValue (fillFuture S g t (v i))) ≤
      (∑ i, edgeValue (fillFuture S g u (v i))) + degreeScale n p := by
  rw [expected_sum]
  calc
    _ ≤ ∑ i, (edgeValue (fillFuture S g u (v i)) + edgeProb p) :=
      Finset.sum_le_sum (fun i _ => future_edge_bound hp0 hp1 S g u (v i))
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul, degreeScale]

theorem exposureRadius_pathwise {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Cell n)) (z : Cell n) (g u : Game n) :
    exposureRadius p S z g ≤
      degreeSum z (fillFuture (insert z S) g u) + 2 * degreeScale n p := by
  unfold exposureRadius futureMean degreeSum rowDegree colDegree
  rw [expected_add]
  have hr := future_line_bound hp0 hp1 (insert z S) g u (fun j => (z.1, j))
  have hc := future_line_bound hp0 hp1 (insert z S) g u (fun i => (i, z.2))
  linarith only [hr, hc]

/-! Multiplication of the one-label bounds by induction on the set of
unobserved cells. The penalty is a pathwise upper bound for the sum of
squared predictable radii. -/

def degreeEnergy (p : ℝ) (S : Finset (Cell n)) (g : Game n) : ℝ :=
  ∑ z ∈ S, (degreeSum z g + 2 * degreeScale n p) ^ 2

def expPotential (p s m : ℝ) (S : Finset (Cell n)) (g : Game n) : ℝ :=
  Real.exp (s * (m - countReal g) - tiltRate n p s * degreeEnergy p S g)

theorem expPotential_step {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset (Cell n)} {z : Cell n} (hz : z ∉ S) (s m d h : ℝ) (u : Game n)
    (h0 : 0 ≤ h) (hu : h ≤ degreeSum z u + 2 * degreeScale n p) :
    expPotential p s m (insert z S) u ≤
      Real.exp (s * (m - d) - tiltRate n p s * h ^ 2) * expPotential p s d S u := by
  unfold expPotential degreeEnergy
  rw [← Real.exp_add, Real.exp_le_exp, Finset.sum_insert hz]
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hu 2)
    (tiltRate_nonneg n hp0 hp1 s)
  linarith only [ht]

/-- Conditional exponential bound for any fixed past and any set of
remaining cells. No filtration or regular conditional probability is needed. -/
theorem exposure_mgf {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s)
    (S : Finset (Cell n)) :
    ∀ g : Game n, futureMean p S
      (expPotential p s (futureMean p S countReal g) S) g ≤ 1 := by
  induction S using Finset.induction_on with
  | empty =>
    intro g
    simp [futureMean_empty, expPotential, degreeEnergy]
  | @insert z S hz ih =>
    intro g
    let h := exposureRadius p S z g
    let f : Label → ℝ := fun a => futureMean p S countReal (Function.update g z a)
    let m := futureMean p (insert z S) countReal g
    let w : Label → ℝ := fun a => Real.exp (s * (m - f a) - tiltRate n p s * h ^ 2)
    have hh : 0 ≤ h ∧ h ≤ 2 * (n : ℝ) := exposureRadius_bounds hp0 hp1 S z g
    have hf : ∀ a b, |f a - f b| ≤ h := future_count_gap hp0 hp1 S z g
    have hm : m = ∑ a : Label, labelWeight p a * f a :=
      futureMean_insert p hz countReal g
    have hw : (∑ a : Label, labelWeight p a * w a) ≤ 1 := by
      dsimp only [w]
      rw [hm]
      exact centered_label_exp hp0 hp1 hs hh.2 f hf
    change futureMean p (insert z S) (expPotential p s m (insert z S)) g ≤ 1
    rw [futureMean_insert p hz]
    refine le_trans (Finset.sum_le_sum ?_) hw
    intro a _
    apply mul_le_mul_of_nonneg_left _ (labelWeight_nonneg hp0 hp1 a)
    let ga := Function.update g z a
    let X := expPotential p s (f a) S
    have hi : futureMean p S X ga ≤ 1 := ih ga
    have hpoint (t : Game n) :
        expPotential p s m (insert z S) (fillFuture S ga t) ≤
          w a * X (fillFuture S ga t) := by
      have hu : h ≤ degreeSum z (fillFuture S ga t) + 2 * degreeScale n p := by
        have he : fillFuture S ga t = fillFuture (insert z S) g (Function.update t z a) :=
          (fillFuture_insert hz g t a).symm
        rw [he]
        exact exposureRadius_pathwise hp0 hp1 S z g (Function.update t z a)
      exact expPotential_step hp0 hp1 hz s m (f a) h (fillFuture S ga t) hh.1 hu
    calc
      _ ≤ expected p (fun t => w a * X (fillFuture S ga t)) :=
        expected_mono hp0 hp1 hpoint
      _ = w a * futureMean p S X ga :=
        expected_scale p (w a) (fun t => X (fillFuture S ga t))
      _ ≤ w a * 1 := mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
      _ = w a := mul_one _

/-- Unconditional exponential estimate under the independent payoff law. -/
theorem certificate_mgf {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s)
    (n : ℕ) :
    expected p (expPotential p s (expected p (countReal (n := n)))
      (Finset.univ : Finset (Cell n))) ≤ 1 := by
  let g : Game n := fun _ => (false, false)
  have h := exposure_mgf hp0 hp1 hs Finset.univ g
  simpa only [futureMean_univ] using h

/-- A finite lower-tail inequality on the event that the degree energy
is bounded. The energy event is imposed only after exposure. -/
theorem certificate_tail_energy {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs : 0 ≤ s) (n : ℕ) (t v : ℝ) :
    probability p (fun g : Game n =>
      t ≤ expected p (countReal (n := n)) - countReal g ∧
      degreeEnergy p Finset.univ g ≤ v) ≤ Real.exp (-s * t + tiltRate n p s * v) := by
  let m := expected p (countReal (n := n))
  let P : Game n → Prop := fun g => t ≤ m - countReal g ∧ degreeEnergy p Finset.univ g ≤ v
  let X := expPotential p s m (Finset.univ : Finset (Cell n))
  let c := -s * t + tiltRate n p s * v
  have hpoint (g : Game n) : eventInd (P g) ≤ Real.exp c * X g := by
    by_cases hg : P g
    · rw [show eventInd (P g) = 1 by simp [eventInd, hg]]
      dsimp only [X, expPotential]
      rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
      have ht := mul_le_mul_of_nonneg_left hg.1 hs
      have hv := mul_le_mul_of_nonneg_left hg.2 (tiltRate_nonneg n hp0 hp1 s)
      dsimp only [c]
      linarith only [ht, hv]
    · rw [show eventInd (P g) = 0 by simp [eventInd, hg]]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  change probability p P ≤ Real.exp c
  rw [probability_eq_expected]
  calc
    _ ≤ expected p (fun g => Real.exp c * X g) := expected_mono hp0 hp1 hpoint
    _ = Real.exp c * expected p X := expected_scale p _ _
    _ ≤ Real.exp c * 1 := mul_le_mul_of_nonneg_left
      (certificate_mgf hp0 hp1 hs n) (Real.exp_pos _).le
    _ = _ := mul_one _

/-! Controlling high degrees by an exponential moment of total excess.
This avoids conditioning the future labels on a degree event. -/

abbrev Line (n : ℕ) := Fin n → Label

def lineWeight (p : ℝ) (v : Line n) : ℝ := ∏ j, labelWeight p (v j)

def lineScore (v : Line n) : ℝ := ∑ j, edgeValue (v j)

def degreeThreshold (n : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) * (edgeProb p * Real.exp 1)

def excess (H d : ℝ) : ℝ := max (d - H) 0

def rowExcess (p : ℝ) (g : Game n) : ℝ :=
  ∑ i, excess (degreeThreshold n p) (rowDegree g i)

def colExcess (p : ℝ) (g : Game n) : ℝ :=
  ∑ j, excess (degreeThreshold n p) (colDegree g j)

theorem lineWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : Line n) :
    0 ≤ lineWeight p v := by
  unfold lineWeight
  exact Finset.prod_nonneg (fun j _ => labelWeight_nonneg hp0 hp1 _)

theorem line_product_sum (n : ℕ) (F : Label → ℝ) :
    (∑ v : Line n, ∏ j, F (v j)) = (∑ a : Label, F a) ^ n := by
  calc
    _ = ∏ _j : Fin n, (∑ a : Label, F a) := by rw [Fintype.prod_sum]
    _ = _ := by simp

theorem lineWeight_total (p : ℝ) (n : ℕ) :
    (∑ v : Line n, lineWeight p v) = 1 := by
  simpa only [lineWeight, labelWeight_total, one_pow] using
    line_product_sum n (labelWeight p)

theorem edge_exp_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ a : Label, labelWeight p a * Real.exp (edgeValue a)) ≤
      Real.exp (edgeProb p * Real.exp 1) := by
  have he : (∑ a : Label, labelWeight p a * Real.exp (edgeValue a)) =
      edgeProb p * Real.exp 1 + (1 - edgeProb p) := by
    rw [Fintype.sum_prod_type]
    simp [edgeValue, eventInd, labelWeight, bernWeight, edgeProb] <;> ring
  rw [he]
  linarith only [edgeProb_nonneg hp0 hp1, Real.add_one_le_exp (edgeProb p * Real.exp 1)]

theorem lineScore_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (∑ v : Line n, lineWeight p v * Real.exp (lineScore v)) ≤
      Real.exp (degreeThreshold n p) := by
  have h0 : 0 ≤ ∑ a : Label, labelWeight p a * Real.exp (edgeValue a) :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (labelWeight_nonneg hp0 hp1 a)
      (Real.exp_pos _).le)
  calc
    _ = ∑ v : Line n, ∏ j, (labelWeight p (v j) * Real.exp (edgeValue (v j))) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.prod_mul_distrib, lineWeight, lineScore, Real.exp_sum]
    _ = (∑ a : Label, labelWeight p a * Real.exp (edgeValue a)) ^ n :=
      line_product_sum n (fun a => labelWeight p a * Real.exp (edgeValue a))
    _ ≤ (Real.exp (edgeProb p * Real.exp 1)) ^ n :=
      pow_le_pow_left₀ h0 (edge_exp_bound hp0 hp1) n
    _ = _ := by rw [degreeThreshold, Real.exp_nat_mul]

theorem excess_exp_le (H d : ℝ) :
    Real.exp (excess H d) ≤ 1 + Real.exp (d - H) := by
  unfold excess
  rcases le_total (d - H) 0 with h | h
  · rw [max_eq_right h, Real.exp_zero]
    linarith only [Real.exp_pos (d - H)]
  · rw [max_eq_left h]
    linarith

theorem lineExcess_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (∑ v : Line n, lineWeight p v *
      Real.exp (excess (degreeThreshold n p) (lineScore v))) ≤ 2 := by
  let H := degreeThreshold n p
  calc
    _ ≤ ∑ v : Line n, (lineWeight p v + Real.exp (-H) *
        (lineWeight p v * Real.exp (lineScore v))) := by
      apply Finset.sum_le_sum
      intro v _
      calc
        _ ≤ lineWeight p v * (1 + Real.exp (lineScore v - H)) :=
          mul_le_mul_of_nonneg_left (excess_exp_le H (lineScore v))
            (lineWeight_nonneg hp0 hp1 v)
        _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ = 1 + Real.exp (-H) *
        (∑ v : Line n, lineWeight p v * Real.exp (lineScore v)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, lineWeight_total]
    _ ≤ 1 + Real.exp (-H) * Real.exp H :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (lineScore_mgf hp0 hp1 n)
        (Real.exp_pos _).le)
    _ = 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; norm_num

/-- Entire rows are independent under the original product law. -/
theorem expected_row_product (p : ℝ) (n : ℕ) (F : ℝ → ℝ) :
    expected p (fun g : Game n => ∏ i, F (rowDegree g i)) =
      (∑ v : Line n, lineWeight p v * F (lineScore v)) ^ n := by
  let e : (Fin n → Line n) ≃ Game n :=
    { toFun := fun m z => m z.1 z.2
      invFun := fun g i j => g (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ m : Fin n → Line n,
        gameWeight p (e m) * (∏ i, F (rowDegree (e m) i)) :=
      (Equiv.sum_comp e (fun g => gameWeight p g * (∏ i, F (rowDegree g i)))).symm
    _ = ∑ m : Fin n → Line n, ∏ i, (lineWeight p (m i) * F (lineScore (m i))) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.prod_mul_distrib, gameWeight, Fintype.prod_prod_type]
      rfl
    _ = ∏ _i : Fin n, (∑ v : Line n, lineWeight p v * F (lineScore v)) := by
      rw [Fintype.prod_sum]
    _ = _ := by simp

theorem rowExcess_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    expected p (fun g : Game n => Real.exp (rowExcess p g)) ≤ (2 : ℝ) ^ n := by
  unfold rowExcess
  simp only [Real.exp_sum]
  rw [expected_row_product p n (fun d => Real.exp (excess (degreeThreshold n p) d))]
  apply pow_le_pow_left₀ _ (lineExcess_mgf hp0 hp1 n) n
  exact Finset.sum_nonneg (fun v _ =>
    mul_nonneg (lineWeight_nonneg hp0 hp1 v) (Real.exp_pos _).le)

/-- Transpose the cell positions, leaving the two payoff coordinates in
place. This is a measure-preserving permutation of the independent labels. -/
def flipGame (g : Game n) : Game n := fun z => g z.swap

theorem gameWeight_flip (p : ℝ) (g : Game n) :
    gameWeight p (flipGame g) = gameWeight p g :=
  Equiv.prod_comp (Equiv.prodComm (Fin n) (Fin n)) (fun z => labelWeight p (g z))

theorem expected_flip (p : ℝ) (X : Game n → ℝ) :
    expected p (fun g => X (flipGame g)) = expected p X := by
  let e : Game n ≃ Game n :=
    { toFun := flipGame
      invFun := flipGame
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ g : Game n, gameWeight p (e g) * X (e g) := by
      unfold expected
      apply Finset.sum_congr rfl
      intro g _
      change gameWeight p g * X (flipGame g) = gameWeight p (flipGame g) * X (flipGame g)
      rw [gameWeight_flip]
    _ = _ := Equiv.sum_comp e (fun g => gameWeight p g * X g)

theorem colExcess_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    expected p (fun g : Game n => Real.exp (colExcess p g)) ≤ (2 : ℝ) ^ n := by
  have h := expected_flip p (fun g : Game n => Real.exp (rowExcess p g))
  exact h.le.trans (rowExcess_mgf hp0 hp1 n)

/-! Deterministic comparison of the accumulated exposure penalty with
the two total degree excesses. -/

theorem excess_nonneg (H d : ℝ) : 0 ≤ excess H d := le_max_right _ _

theorem degree_square_excess {N H d : ℝ} (hH : 0 ≤ H) (hd : 0 ≤ d) (hu : d ≤ N) :
    d ^ 2 ≤ H ^ 2 + 2 * N * excess H d := by
  unfold excess
  rcases le_total d H with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, add_zero]
    exact pow_le_pow_left₀ hd h 2
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have ht := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * N - (d + H) by linarith)
    nlinarith only [ht]

theorem endpoint_square_excess {N H x y : ℝ} (b : ℝ) (hH : 0 ≤ H)
    (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    (x + y + 2 * b) ^ 2 ≤
      8 * (H ^ 2 + b ^ 2) + 8 * N * (excess H x + excess H y) := by
  have h₁ := degree_square_excess hH hx.1 hx.2
  have h₂ := degree_square_excess hH hy.1 hy.2
  calc
    _ ≤ 4 * (x ^ 2 + y ^ 2) + 8 * b ^ 2 := by
      nlinarith only [sq_nonneg (x - y), sq_nonneg (x + y - 2 * b)]
    _ ≤ _ := by linarith only [h₁, h₂]

theorem degreeEnergy_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Game n) :
    degreeEnergy p Finset.univ g ≤ 8 * (n : ℝ) ^ 2 *
      (degreeThreshold n p ^ 2 + degreeScale n p ^ 2 + rowExcess p g + colExcess p g) := by
  let H := degreeThreshold n p
  let b := degreeScale n p
  have hH : 0 ≤ H := by
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (edgeProb_nonneg hp0 hp1)
      (Real.exp_pos _).le)
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
        (8 * (H ^ 2 + b ^ 2) + 8 * (n : ℝ) *
          (excess H (rowDegree g i) + excess H (colDegree g j))) := by
      rw [degreeEnergy, Fintype.sum_prod_type]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact endpoint_square_excess b hH (rowDegree_bounds g i) (colDegree_bounds g j)
    _ = _ := by
      unfold rowExcess colExcess
      dsimp only [H, b]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem exposure_penalty_bound {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hsmall : 16 * (n : ℝ) ^ 2 * tiltRate n p s ≤ 1) (g : Game n) :
    tiltRate n p s * degreeEnergy p Finset.univ g ≤
      (degreeThreshold n p ^ 2 + degreeScale n p ^ 2 + rowExcess p g + colExcess p g) / 2 := by
  let A := degreeThreshold n p ^ 2 + degreeScale n p ^ 2 + rowExcess p g + colExcess p g
  have hr : 0 ≤ rowExcess p g := Finset.sum_nonneg (fun _ _ => excess_nonneg _ _)
  have hc : 0 ≤ colExcess p g := Finset.sum_nonneg (fun _ _ => excess_nonneg _ _)
  have hA : 0 ≤ A := add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hr) hc
  calc
    _ ≤ tiltRate n p s * (8 * (n : ℝ) ^ 2 * A) :=
      mul_le_mul_of_nonneg_left (degreeEnergy_bound hp0 hp1 g) (tiltRate_nonneg n hp0 hp1 s)
    _ = (16 * (n : ℝ) ^ 2 * tiltRate n p s) * A / 2 := by ring
    _ ≤ A / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsmall hA

theorem exp_three_bound {t x y z : ℝ} (h : 4 * t ≤ 2 * x + y + z) :
    Real.exp t ≤ Real.exp x + Real.exp y + Real.exp z := by
  rcases le_total t x with hx | hx
  · linarith only [Real.exp_le_exp.mpr hx, Real.exp_pos y, Real.exp_pos z]
  rcases le_total t y with hy | hy
  · linarith only [Real.exp_le_exp.mpr hy, Real.exp_pos x, Real.exp_pos z]
  have hz : t ≤ z := by linarith only [h, hx, hy]
  linarith only [Real.exp_le_exp.mpr hz, Real.exp_pos x, Real.exp_pos y]

/-- An unconditional finite bound for the probability of no certificate.
The only size condition is the displayed inequality on the tilt rate.
The excess moments use independent rows and independent columns separately,
without assuming independence between the two collections. -/
theorem no_certificate_exp {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s)
    (n : ℕ) (hsmall : 16 * (n : ℝ) ^ 2 * tiltRate n p s ≤ 1) :
    probability p (fun g : Game n => Y g = 0) ≤
      (1 + 2 * (2 : ℝ) ^ n) * Real.exp
        (-((2 * s * expected p (countReal (n := n)) -
          (degreeThreshold n p ^ 2 + degreeScale n p ^ 2)) / 4)) := by
  let m := expected p (countReal (n := n))
  let D := degreeThreshold n p ^ 2 + degreeScale n p ^ 2
  let t := (2 * s * m - D) / 4
  let X := expPotential p s m (Finset.univ : Finset (Cell n))
  let R : Game n → ℝ := fun g => Real.exp (rowExcess p g)
  let C : Game n → ℝ := fun g => Real.exp (colExcess p g)
  let P : Game n → Prop := fun g => Y g = 0
  have hpoint (g : Game n) : Real.exp t * eventInd (P g) ≤ X g + R g + C g := by
    by_cases hg : Y g = 0
    · have hP : P g := hg
      rw [show eventInd (P g) = 1 by simp [eventInd, hP], mul_one]
      dsimp only [X, R, C, expPotential]
      apply exp_three_bound
      have hy : countReal g = 0 := by simp [countReal, hg]
      rw [hy, sub_zero]
      have hpen := exposure_penalty_bound hp0 hp1 hsmall g
      dsimp only [t, D]
      linarith only [hpen]
    · have hP : ¬ P g := hg
      rw [show eventInd (P g) = 0 by simp [eventInd, hP], mul_zero]
      exact add_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.exp_pos _).le
  have hmain : Real.exp t * probability p P ≤ 1 + 2 * (2 : ℝ) ^ n := by
    rw [probability_eq_expected, ← expected_scale]
    calc
      _ ≤ expected p (fun g => X g + R g + C g) := expected_mono hp0 hp1 hpoint
      _ = expected p X + expected p R + expected p C := by rw [expected_add, expected_add]
      _ ≤ 1 + (2 : ℝ) ^ n + (2 : ℝ) ^ n :=
        add_le_add (add_le_add (certificate_mgf hp0 hp1 hs n)
          (rowExcess_mgf hp0 hp1 n)) (colExcess_mgf hp0 hp1 n)
      _ = _ := by ring
  change probability p P ≤ (1 + 2 * (2 : ℝ) ^ n) * Real.exp (-t)
  calc
    _ = Real.exp t * probability p P * Real.exp (-t) := by
      rw [mul_comm (Real.exp t), mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le

theorem shortSearch_failure_exp {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s)
    (n : ℕ) (hsmall : 16 * (n : ℝ) ^ 2 * tiltRate n p s ≤ 1) :
    probability p (fun g : Game n => shortSearch g = none) ≤
      (1 + 2 * (2 : ℝ) ^ n) * Real.exp
        (-((2 * s * expected p (countReal (n := n)) -
          (degreeThreshold n p ^ 2 + degreeScale n p ^ 2)) / 4)) :=
  (shortSearch_failure_bounds hp0 hp1 n).2.trans
    (no_certificate_exp hp0 hp1 hs n hsmall)

end

end FE214


namespace FE214

variable {n : ℕ}

noncomputable section

open scoped Classical

/-! Uniform logarithmic tilt in the square-root-density band. -/

def InBand (α β : ℝ) (n : ℕ) (p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ α ≤ p * Real.sqrt (n : ℝ) ∧ p * Real.sqrt (n : ℝ) ≤ β

def meanCoefficient (α β : ℝ) : ℝ :=
  α ^ 4 * Real.exp (-(16 * β ^ 2)) / 128

def energyCoefficient (β : ℝ) : ℝ :=
  (2 * β) ^ 2 * (Real.exp 1 ^ 2 + 1)

theorem meanCoefficient_pos {α : ℝ} (ha : 0 < α) (β : ℝ) :
    0 < meanCoefficient α β := by
  unfold meanCoefficient
  positivity

theorem edge_sqrt_bound {p β : ℝ} (hu : p * Real.sqrt (n : ℝ) ≤ β) :
    edgeProb p * Real.sqrt (n : ℝ) ≤ 2 * β := by
  have hq : edgeProb p ≤ 2 * p := sub_le_self _ (sq_nonneg p)
  calc
    _ ≤ 2 * p * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
    _ = 2 * (p * Real.sqrt (n : ℝ)) := by ring
    _ ≤ 2 * β := mul_le_mul_of_nonneg_left hu (by norm_num)

theorem energyCoefficient_bound {p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hu : p * Real.sqrt (n : ℝ) ≤ β) :
    degreeThreshold n p ^ 2 + degreeScale n p ^ 2 ≤ energyCoefficient β * (n : ℝ) := by
  have hq := edge_sqrt_bound hu
  have hs := pow_le_pow_left₀
    (mul_nonneg (edgeProb_nonneg hp0 hp1) (Real.sqrt_nonneg (n : ℝ))) hq 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hs
  have hd : degreeScale n p ^ 2 ≤ (2 * β) ^ 2 * (n : ℝ) := by
    calc
      _ = (edgeProb p ^ 2 * (n : ℝ)) * (n : ℝ) := by unfold degreeScale; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)
  have ht : degreeThreshold n p = degreeScale n p * Real.exp 1 := by
    unfold degreeThreshold degreeScale
    ring
  calc
    _ = degreeScale n p ^ 2 * (Real.exp 1 ^ 2 + 1) := by rw [ht]; ring
    _ ≤ ((2 * β) ^ 2 * (n : ℝ)) * (Real.exp 1 ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by unfold energyCoefficient; ring

/-- The choice t = log n / 16 gives exp(8t) = sqrt n. This elementary
identity suffices to control the tilt without a little-o calculation. -/
theorem log_tilt_small {p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hu : p * Real.sqrt (n : ℝ) ≤ β) (hn : 1 ≤ (n : ℝ))
    (hlog : 128 * β ≤ Real.log (n : ℝ)) :
    16 * (n : ℝ) ^ 2 * tiltRate n p (Real.log (n : ℝ) / 16 / (n : ℝ)) ≤ 1 := by
  let t := Real.log (n : ℝ) / 16
  let s := t / (n : ℝ)
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hn) (by norm_num)
  have hsn : s * (n : ℝ) = t := div_mul_cancel₀ t hn0.ne'
  have hroot : Real.exp (8 * t) = Real.sqrt (n : ℝ) := by
    have he : Real.exp (8 * t) ^ 2 = (n : ℝ) := by
      rw [pow_two, ← Real.exp_add,
        show 8 * t + 8 * t = Real.log (n : ℝ) by dsimp only [t]; ring,
        Real.exp_log hn0]
    calc
      _ = Real.sqrt (Real.exp (8 * t) ^ 2) := (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ = _ := congrArg Real.sqrt he
  have hq : edgeProb p * Real.exp (8 * t) ≤ 2 * β := by
    rw [hroot]
    exact edge_sqrt_bound hu
  have hd : 32 * β ≤ Real.exp (4 * t) := by
    have h' : 32 * β ≤ 4 * t := by dsimp only [t]; linarith only [hlog]
    linarith only [h', Real.add_one_le_exp (4 * t)]
  have hmain : 16 * Real.exp (4 * t) * edgeProb p ≤ 1 := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (4 * t))
    calc
      _ = 16 * (edgeProb p * Real.exp (8 * t)) := by
        rw [show Real.exp (8 * t) = Real.exp (4 * t) * Real.exp (4 * t) by
          rw [← Real.exp_add, show 4 * t + 4 * t = 8 * t by ring]]
        ring
      _ ≤ 32 * β := by linarith only [hq]
      _ ≤ _ := by rw [one_mul]; exact hd
  have ht2 : t ^ 2 ≤ Real.exp (2 * t) := by
    have ht1 : t ≤ Real.exp t := by linarith only [Real.add_one_le_exp t]
    rw [two_mul, Real.exp_add, ← pow_two]
    exact pow_le_pow_left₀ ht ht1 2
  change 16 * (n : ℝ) ^ 2 * tiltRate n p s ≤ 1
  calc
    _ = 16 * ((s * (n : ℝ)) ^ 2 * Real.exp (2 * (s * (n : ℝ)))) * edgeProb p := by
      unfold tiltRate
      rw [show s * (2 * (n : ℝ)) = 2 * (s * (n : ℝ)) by ring]
      ring
    _ ≤ 16 * (Real.exp (2 * t) * Real.exp (2 * t)) * edgeProb p := by
      rw [hsn]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht2
          (Real.exp_pos _).le) (by norm_num)) (edgeProb_nonneg hp0 hp1)
    _ = 16 * Real.exp (4 * t) * edgeProb p := by
      rw [← Real.exp_add, show 2 * t + 2 * t = 4 * t by ring]
    _ ≤ 1 := hmain

theorem prefactor_exp_bound (hn : 1 ≤ (n : ℝ)) :
    1 + 2 * (2 : ℝ) ^ n ≤ Real.exp (3 * (n : ℝ)) := by
  have h₂ : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    have h : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h n
    rwa [← Real.exp_nat_mul, mul_one] at h'
  calc
    _ ≤ 3 * Real.exp (n : ℝ) := by
      linarith only [h₂, hn, Real.add_one_le_exp (n : ℝ)]
    _ ≤ Real.exp 2 * Real.exp (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 2])
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hn]

/-- A finite-size superexponential estimate with all size requirements
explicit. Its exponent coefficient is uniform over the entire band. -/
theorem no_certificate_log_bound {α β p : ℝ} (ha : 0 < α)
    (hband : InBand α β n p) (hn : 2 ≤ n)
    (hsize : 8 * β ^ 2 ≤ (n : ℝ))
    (htilt : 128 * β ≤ Real.log (n : ℝ))
    (hlog : 16 * (12 + energyCoefficient β) ≤
      meanCoefficient α β * Real.log (n : ℝ)) :
    probability p (fun g : Game n => Y g = 0) ≤
      Real.exp (-(meanCoefficient α β / 64 * (n : ℝ) * Real.log (n : ℝ))) := by
  obtain ⟨hp0, hp1, hl, hu⟩ := hband
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  let a := meanCoefficient α β
  let D := energyCoefficient β
  let m := expected p (countReal (n := n))
  let s := Real.log (n : ℝ) / 16 / (n : ℝ)
  have hs : 0 ≤ s := div_nonneg (div_nonneg (Real.log_nonneg hn1)
    (by norm_num)) hn0.le
  have hsn : s * (n : ℝ) = Real.log (n : ℝ) / 16 := div_mul_cancel₀ _ hn0.ne'
  have hm : a * (n : ℝ) ^ 2 ≤ m := expected_Y_lower_band ha hp0 hl hu hn hsize
  have hgain : a * Real.log (n : ℝ) * (n : ℝ) / 8 ≤ 2 * s * m := by
    calc
      _ = 2 * (s * (n : ℝ)) * (a * (n : ℝ)) := by rw [hsn]; ring
      _ = 2 * s * (a * (n : ℝ) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have hd : degreeThreshold n p ^ 2 + degreeScale n p ^ 2 ≤ D * (n : ℝ) :=
    energyCoefficient_bound hp0 hp1 hu
  have hlogn : 16 * (12 + D) * (n : ℝ) ≤ a * Real.log (n : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hlog hn0.le
  have hsmall : 16 * (n : ℝ) ^ 2 * tiltRate n p s ≤ 1 :=
    log_tilt_small hp0 hp1 hu hn1 htilt
  change probability p (fun g : Game n => Y g = 0) ≤
    Real.exp (-(a / 64 * (n : ℝ) * Real.log (n : ℝ)))
  calc
    _ ≤ (1 + 2 * (2 : ℝ) ^ n) * Real.exp
        (-((2 * s * m - (degreeThreshold n p ^ 2 + degreeScale n p ^ 2)) / 4)) :=
      no_certificate_exp hp0 hp1 hs n hsmall
    _ ≤ Real.exp (3 * (n : ℝ)) * Real.exp
        (-((2 * s * m - (degreeThreshold n p ^ 2 + degreeScale n p ^ 2)) / 4)) :=
      mul_le_mul_of_nonneg_right (prefactor_exp_bound hn1) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hgain, hd, hlogn]

/-- A common cutoff simultaneously enforces an ordinary lower bound and
a logarithmic lower bound on all subsequent integer sizes. -/
theorem exists_log_cutoff (b c : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b ≤ (n : ℝ) ∧ c ≤ Real.log (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max b (Real.exp c))
  refine ⟨N, ?_⟩
  intro n hn
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := max_le_iff.mp (hN.trans hcast)
  refine ⟨h.1, ?_⟩
  have ht := Real.log_le_log (Real.exp_pos c) h.2
  rwa [Real.log_exp] at ht

theorem no_certificate_uniform {α : ℝ} (ha : 0 < α) (β : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ, InBand α β n p →
      probability p (fun g : Game n => Y g = 0) ≤
        Real.exp (-(meanCoefficient α β / 64 * (n : ℝ) * Real.log (n : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_log_cutoff (max 2 (8 * β ^ 2))
    (max (128 * β) (16 * (12 + energyCoefficient β) / meanCoefficient α β))
  refine ⟨N, ?_⟩
  intro n hn p hp
  obtain ⟨h₁, h₂⟩ := hN n hn
  obtain ⟨hn2, hsize⟩ := max_le_iff.mp h₁
  obtain ⟨htilt, hlog⟩ := max_le_iff.mp h₂
  have hn2' : 2 ≤ n := by exact_mod_cast hn2
  apply no_certificate_log_bound ha hp hn2' hsize htilt
  have h := (div_le_iff₀ (meanCoefficient_pos ha β)).mp hlog
  rwa [mul_comm (Real.log (n : ℝ))] at h

/-- The two searches fail with probability at most exp(-δ n log n) for
one positive δ and one cutoff depending only on the band endpoints. -/
theorem shortSearch_uniform_tail {α : ℝ} (ha : 0 < α) (β : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ, InBand α β n p →
      probability p (fun g : Game n => shortSearch g = none) ≤
        Real.exp (-(δ * (n : ℝ) * Real.log (n : ℝ))) := by
  obtain ⟨N, hN⟩ := no_certificate_uniform ha β
  refine ⟨meanCoefficient α β / 64, div_pos (meanCoefficient_pos ha β)
    (by norm_num), N, ?_⟩
  intro n hn p hp
  exact (shortSearch_failure_bounds hp.1 hp.2.1 n).2.trans (hN n hn p hp)

/-! Expected cost consequences. The branch cost hypothesis below is a
separate obligation about a concrete machine implementation. -/

def scanScale (n : ℕ) : ℝ := (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 1)

def BranchCostBound (T : (n : ℕ) → Game n → ℕ) (A C K : ℝ) (d : ℕ) : Prop :=
  0 ≤ A ∧ 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ g : Game n,
    (T n g : ℝ) ≤ A * scanScale n +
      C * (n : ℝ) ^ d * eventInd (findWin g = none) +
      Real.exp (K * (n : ℝ)) * eventInd (shortSearch g = none)

theorem log_le_twice_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hr := Real.sqrt_pos.mpr hx
  have he : Real.log x = Real.log (Real.sqrt x) + Real.log (Real.sqrt x) := by
    rw [← Real.log_mul hr.ne' hr.ne', ← pow_two, Real.sq_sqrt hx.le]
  have h := Real.add_one_le_exp (Real.log (Real.sqrt x))
  rw [Real.exp_log hr] at h
  linarith only [he, h]

theorem polynomial_times_exp_le_one {α : ℝ} (ha : 0 < α) (d : ℕ)
    (hn : 0 < (n : ℝ))
    (hsize : (2 * (d : ℝ) / α ^ 2) ^ 2 ≤ (n : ℝ)) :
    (n : ℝ) ^ d * Real.exp (-(α ^ 2 * (n : ℝ))) ≤ 1 := by
  have hr := Real.sqrt_pos.mpr hn
  have hroot : 2 * (d : ℝ) / α ^ 2 ≤ Real.sqrt (n : ℝ) := by
    by_contra h
    have hlt := lt_of_not_ge h
    have hmul := mul_pos (sub_pos.mpr hlt) (add_pos (hr.trans hlt) hr)
    nlinarith only [hmul, hsize, Real.sq_sqrt hn.le]
  have hratio : 2 * (d : ℝ) ≤ Real.sqrt (n : ℝ) * α ^ 2 :=
    (div_le_iff₀ (by positivity : 0 < α ^ 2)).mp hroot
  have hlog : (d : ℝ) * Real.log (n : ℝ) ≤ α ^ 2 * (n : ℝ) := by
    calc
      _ ≤ (d : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_le_twice_sqrt hn) (Nat.cast_nonneg d)
      _ = 2 * (d : ℝ) * Real.sqrt (n : ℝ) := by ring
      _ ≤ (Real.sqrt (n : ℝ) * α ^ 2) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hratio hr.le
      _ = α ^ 2 * (n : ℝ) := by
        rw [mul_comm (Real.sqrt (n : ℝ)) (α ^ 2), mul_assoc, ← pow_two,
          Real.sq_sqrt hn.le]
  have he : (n : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hn]
  rw [he, ← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
  linarith only [hlog]

theorem eventual_scanScale_lower (hn : 1 ≤ (n : ℝ))
    (hlog : 1 ≤ Real.log (n : ℝ)) : 1 ≤ scanScale n := by
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
  have hl : 1 ≤ Real.log ((n : ℝ) + 1) := hlog.trans
    (Real.log_le_log hn0 (le_add_of_nonneg_right zero_le_one))
  have hs : 1 ≤ (n : ℝ) ^ 2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hn 2
  unfold scanScale
  simpa only [one_mul] using mul_le_mul hs hl zero_le_one (sq_nonneg (n : ℝ))

/-- Uniform expected bit cost for any actual runtime satisfying the three
branch bounds. Neither the runtime nor the algorithm takes p as an input. -/
theorem expected_cost_uniform {α A C K : ℝ} {d : ℕ}
    (T : (n : ℕ) → Game n → ℕ) (hT : BranchCostBound T A C K d)
    (ha : 0 < α) (β : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ, InBand α β n p →
      expected p (fun g : Game n => (T n g : ℝ)) ≤ (A + C + 1) * scanScale n := by
  obtain ⟨_, hC, hcost⟩ := hT
  obtain ⟨δ, hδ, N₀, hN₀⟩ := shortSearch_uniform_tail ha β
  obtain ⟨N₁, hN₁⟩ := exists_log_cutoff
    (max 1 ((2 * (d : ℝ) / α ^ 2) ^ 2)) (max 1 (K / δ))
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn p hp
  obtain ⟨hn₀, hn₁⟩ := max_le_iff.mp hn
  obtain ⟨hsize, hlog⟩ := hN₁ n hn₁
  obtain ⟨hn1, hd⟩ := max_le_iff.mp hsize
  obtain ⟨hl1, hk⟩ := max_le_iff.mp hlog
  have hn1' : 1 ≤ n := by exact_mod_cast hn1
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hS := eventual_scanScale_lower hn1 hl1
  have htail := hN₀ n hn₀ p hp
  obtain ⟨hp0, hp1, hlo, _⟩ := hp
  let W : Game n → Prop := fun g => findWin g = none
  let F : Game n → Prop := fun g => shortSearch g = none
  have hsecond : C * (n : ℝ) ^ d * probability p W ≤ C := by
    calc
      _ ≤ C * (n : ℝ) ^ d * Real.exp (-(α ^ 2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (findWin_none_exp ha.le hp0 hp1 hlo) (by positivity)
      _ = C * ((n : ℝ) ^ d * Real.exp (-(α ^ 2 * (n : ℝ)))) := by ring
      _ ≤ C := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (polynomial_times_exp_le_one ha d hn0 hd) hC
  have hfallback : Real.exp (K * (n : ℝ)) * probability p F ≤ 1 := by
    calc
      _ ≤ Real.exp (K * (n : ℝ)) * Real.exp (-(δ * (n : ℝ) * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
      _ ≤ 1 := by
        rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
        have hkn := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hk) hn0.le
        linarith only [hkn]
  calc
    _ ≤ expected p (fun g : Game n => A * scanScale n +
        C * (n : ℝ) ^ d * eventInd (W g) +
        Real.exp (K * (n : ℝ)) * eventInd (F g)) :=
      expected_mono hp0 hp1 (hcost n hn1')
    _ = A * scanScale n + C * (n : ℝ) ^ d * probability p W +
        Real.exp (K * (n : ℝ)) * probability p F := by
      rw [expected_add, expected_add, expected_const, expected_scale, expected_scale,
        probability_eq_expected p W, probability_eq_expected p F]
    _ ≤ A * scanScale n + C + 1 :=
      add_le_add (add_le_add le_rfl hsecond) hfallback
    _ ≤ _ := by linarith only [hS, mul_le_mul_of_nonneg_left hS hC]

open Filter
open scoped Topology

/-- The pilot's asymptotic assumption is expressed as convergence of
p_n sqrt n to its positive limiting constant. Initial probabilities may
be arbitrary valid Bernoulli parameters. -/
theorem pilot_eventual_band (p : ℕ → ℝ) (c : ℝ)
    (hc₀ : Real.exp (-52) / 256 < c) (hc₁ : c < 977 / 1000)
    (hp : ∀ n : ℕ, 1 ≤ n → 0 ≤ p n ∧ p n ≤ 1)
    (hlim : Tendsto (fun n : ℕ => p n * Real.sqrt (n : ℝ)) atTop (𝓝 c)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → InBand (Real.exp (-52) / 512) 1 n (p n) := by
  have hlo : Real.exp (-52) / 512 < c := by
    linarith only [hc₀, Real.exp_pos (-52)]
  have hhi : c < (1 : ℝ) := by linarith only [hc₁]
  have hnear : ∀ᶠ x : ℝ in 𝓝 c, x ∈ Set.Ioo (Real.exp (-52) / 512) 1 :=
    Ioo_mem_nhds hlo hhi
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually hnear)
  refine ⟨max N 1, ?_⟩
  intro n hn
  obtain ⟨hn₀, hn₁⟩ := max_le_iff.mp hn
  obtain ⟨h0, h1⟩ := hp n hn₁
  have hb := hN n hn₀
  exact ⟨h0, h1, hb.1.le, hb.2.le⟩

theorem expected_cost_pilot {A C K : ℝ} {d : ℕ}
    (T : (n : ℕ) → Game n → ℕ) (hT : BranchCostBound T A C K d)
    (p : ℕ → ℝ) (c : ℝ)
    (hc₀ : Real.exp (-52) / 256 < c) (hc₁ : c < 977 / 1000)
    (hp : ∀ n : ℕ, 1 ≤ n → 0 ≤ p n ∧ p n ≤ 1)
    (hlim : Tendsto (fun n : ℕ => p n * Real.sqrt (n : ℝ)) atTop (𝓝 c)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      expected (p n) (fun g : Game n => (T n g : ℝ)) ≤ (A + C + 1) * scanScale n := by
  obtain ⟨N₀, hN₀⟩ := pilot_eventual_band p c hc₀ hc₁ hp hlim
  obtain ⟨N₁, hN₁⟩ := expected_cost_uniform T hT
    (by positivity : 0 < Real.exp (-52) / 512) 1
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn
  obtain ⟨hn₀, hn₁⟩ := max_le_iff.mp hn
  exact hN₁ n hn₁ (p n) (hN₀ n hn₀)

end

/-! Rational complementary systems for the fallback. A row action has
first coordinate false and a column action has first coordinate true.
Adding one to each payoff preserves each player's best replies. -/

abbrev Action (n : ℕ) := Bool × Fin n

def rowSide (z : Action n → ℚ) : Mix n := fun i => z (false, i)

def colSide (z : Action n → ℚ) : Mix n := fun j => z (true, j)

def mass (x : Mix n) : ℚ := ∑ i, x i

def normalize (x : Mix n) : Mix n := fun i => x i / mass x

def shiftedPay (g : Game n) (u v : Action n) : ℚ :=
  if u.1 then
    if v.1 then 0 else 1 + bit (g (v.2, u.2)).2
  else
    if v.1 then 1 + bit (g (u.2, v.2)).1 else 0

def activity (g : Game n) (z : Action n → ℚ) (u : Action n) : ℚ :=
  ∑ v, shiftedPay g u v * z v

structure Complementary (g : Game n) (z : Action n → ℚ) : Prop where
  nonneg : ∀ u, 0 ≤ z u
  bounded : ∀ u, activity g z u ≤ 1
  tight : ∀ u, 0 < z u → activity g z u = 1
  nontrivial : ∃ u, 0 < z u

theorem activity_row (g : Game n) (z : Action n → ℚ) (i : Fin n) :
    activity g z (false, i) = mass (colSide z) + rowPayoff g (colSide z) i := by
  rw [activity, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [shiftedPay, add_mul, Finset.sum_add_distrib, mass, colSide, rowPayoff]

theorem activity_col (g : Game n) (z : Action n → ℚ) (j : Fin n) :
    activity g z (true, j) = mass (rowSide z) + colPayoff g (rowSide z) j := by
  rw [activity, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [shiftedPay, add_mul, Finset.sum_add_distrib, mass, rowSide, colPayoff]

theorem mass_positive {x : Mix n} (hx : ∀ i, 0 ≤ x i)
    (h : ∃ i, 0 < x i) : 0 < mass x := by
  obtain ⟨i, hi⟩ := h
  unfold mass
  exact hi.trans_le (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i))

theorem normalize_valid {x : Mix n} (hx : ∀ i, 0 ≤ x i) (hm : 0 < mass x) :
    IsDistribution (normalize x) := by
  constructor
  · intro i
    exact div_nonneg (hx i) hm.le
  · simp only [normalize, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hm.ne'

theorem normalize_support {x : Mix n} (hx : ∀ i, 0 ≤ x i) {i : Fin n}
    (hi : 0 < normalize x i) : 0 < x i := by
  by_cases h : x i = 0
  · simp [normalize, h] at hi
  · exact lt_of_le_of_ne (hx i) (Ne.symm h)

theorem rowPayoff_normalize (g : Game n) (y : Mix n) (i : Fin n) :
    rowPayoff g (normalize y) i = rowPayoff g y i / mass y := by
  simp only [rowPayoff, normalize, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]

theorem colPayoff_normalize (g : Game n) (x : Mix n) (j : Fin n) :
    colPayoff g (normalize x) j = colPayoff g x j / mass x := by
  simp only [colPayoff, normalize, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]

/-- A nonzero complementary solution necessarily has positive mass on
both sides. This also handles games in which a payoff matrix vanishes. -/
theorem Complementary.positive_masses {g : Game n} {z : Action n → ℚ}
    (h : Complementary g z) : 0 < mass (rowSide z) ∧ 0 < mass (colSide z) := by
  have hr (i : Fin n) : 0 ≤ rowSide z i := h.nonneg (false, i)
  have hc (j : Fin n) : 0 ≤ colSide z j := h.nonneg (true, j)
  have hrc : (∃ i, 0 < rowSide z i) → ∃ j, 0 < colSide z j := by
    rintro ⟨i, hi⟩
    by_contra hn
    have hz (j : Fin n) : colSide z j = 0 :=
      le_antisymm (le_of_not_gt (fun hj => hn ⟨j, hj⟩)) (hc j)
    have he := h.tight (false, i) hi
    rw [activity_row] at he
    simp [mass, rowPayoff, hz] at he
  have hcr : (∃ j, 0 < colSide z j) → ∃ i, 0 < rowSide z i := by
    rintro ⟨j, hj⟩
    by_contra hn
    have hz (i : Fin n) : rowSide z i = 0 :=
      le_antisymm (le_of_not_gt (fun hi => hn ⟨i, hi⟩)) (hr i)
    have he := h.tight (true, j) hj
    rw [activity_col] at he
    simp [mass, colPayoff, hz] at he
  obtain ⟨⟨b, i⟩, hi⟩ := h.nontrivial
  cases b with
  | false =>
    have hp : ∃ i, 0 < rowSide z i := ⟨i, hi⟩
    exact ⟨mass_positive hr hp, mass_positive hc (hrc hp)⟩
  | true =>
    have hp : ∃ j, 0 < colSide z j := ⟨i, hi⟩
    exact ⟨mass_positive hr (hcr hp), mass_positive hc hp⟩

/-- Exact conversion to the original rational mixed-strategy game. -/
theorem Complementary.isNash {g : Game n} {z : Action n → ℚ}
    (h : Complementary g z) :
    IsNash g (normalize (rowSide z)) (normalize (colSide z)) := by
  obtain ⟨hmr, hmc⟩ := h.positive_masses
  have hr (i : Fin n) : 0 ≤ rowSide z i := h.nonneg (false, i)
  have hc (j : Fin n) : 0 ≤ colSide z j := h.nonneg (true, j)
  refine ⟨normalize_valid hr hmr, normalize_valid hc hmc, ?_, ?_⟩
  · intro i hi k
    have he := h.tight (false, i) (normalize_support hr hi)
    have hu := h.bounded (false, k)
    rw [activity_row] at he hu
    rw [rowPayoff_normalize, rowPayoff_normalize]
    exact div_le_div_of_nonneg_right (by linarith only [he, hu]) hmc.le
  · intro j hj l
    have he := h.tight (true, j) (normalize_support hc hj)
    have hu := h.bounded (true, l)
    rw [activity_col] at he hu
    rw [colPayoff_normalize, colPayoff_normalize]
    exact div_le_div_of_nonneg_right (by linarith only [he, hu]) hmr.le

/-! Column selections in the system w + Mz = 1. The false column is
the slack column and the true column is the shifted payoff column. -/

def selectedColumns {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → Bool) : Finset (ι × Bool) :=
  Finset.univ.image (fun i => (i, f i))

def systemColumn (g : Game n) (u : Action n) (v : Action n × Bool) : ℚ :=
  if v.2 then shiftedPay g u v.1 else if v.1 = u then 1 else 0

def RepresentsOne (g : Game n) (B : Finset (Action n × Bool)) : Prop :=
  ∃ w : Action n × Bool → ℚ, (∀ v, 0 ≤ w v) ∧
    ∀ u, (∑ v ∈ B, systemColumn g u v * w v) = 1

theorem selected_weights_complementary {g : Game n} {f : Action n → Bool}
    (hf : f ≠ (fun _ => false)) (w : Action n × Bool → ℚ)
    (hw : ∀ v, 0 ≤ w v)
    (he : ∀ u, (∑ v ∈ selectedColumns f, systemColumn g u v * w v) = 1) :
    Complementary g (fun i => if f i then w (i, true) else 0) := by
  let z : Action n → ℚ := fun i => if f i then w (i, true) else 0
  change Complementary g z
  let slack : Action n → ℚ := fun i => if f i then 0 else w (i, false)
  have hz (i : Action n) : 0 ≤ z i := by
    cases hi : f i <;> simp [z, hi, hw]
  have hs (i : Action n) : 0 ≤ slack i := by
    cases hi : f i <;> simp [slack, hi, hw]
  have hinj : Set.InjOn (fun i : Action n => (i, f i))
      (↑(Finset.univ : Finset (Action n)) : Set (Action n)) := by
    intro i _ j _ hij
    exact congrArg Prod.fst hij
  have hsum (u : Action n) : activity g z u + slack u = 1 := by
    have he' := he u
    rw [selectedColumns, Finset.sum_image hinj] at he'
    calc
      _ = ∑ v : Action n, (shiftedPay g u v * z v +
          (if v = u then slack v else 0)) := by
        rw [Finset.sum_add_distrib]
        simp [activity]
      _ = ∑ v : Action n, systemColumn g u (v, f v) * w (v, f v) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hvu : v = u
        · subst v
          cases hv : f u <;> simp [systemColumn, z, slack, hv]
        · cases hv : f v <;> simp [systemColumn, z, slack, hv, hvu]
      _ = 1 := he'
  refine ⟨hz, ?_, ?_, ?_⟩
  · intro u
    linarith only [hsum u, hs u]
  · intro u hu
    have hfu : f u = true := by
      cases he' : f u with
      | false => simp [z, he'] at hu
      | true => rfl
    have hs0 : slack u = 0 := by simp [slack, hfu]
    linarith only [hsum u, hs0]
  · by_contra hn
    have hz0 (u : Action n) : z u = 0 :=
      le_antisymm (le_of_not_gt (fun hu => hn ⟨u, hu⟩)) (hz u)
    apply hf
    funext u
    cases hu : f u with
    | false => rfl
    | true =>
      have he' := hsum u
      simp [activity, hz0, slack, hu] at he'

theorem selected_representation_complementary {g : Game n} {f : Action n → Bool}
    (hf : f ≠ (fun _ => false)) (h : RepresentsOne g (selectedColumns f)) :
    ∃ z : Action n → ℚ, Complementary g z := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨_, selected_weights_complementary hf w hw he⟩

theorem selected_representation_nash {g : Game n} {f : Action n → Bool}
    (hf : f ≠ (fun _ => false)) (h : RepresentsOne g (selectedColumns f)) :
    ∃ x y : Mix n, IsNash g x y := by
  obtain ⟨z, hz⟩ := selected_representation_complementary hf h
  exact ⟨normalize (rowSide z), normalize (colSide z), hz.isNash⟩

/-! Finite parity argument for complementary column selections. For a
fixed label r, a frame includes both columns at r and one column at every
other label. Deleting a column produces an ordinary basis candidate. -/

section Frames

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def droppedColumns (r : ι) (f : ι → Bool) : Option ι → Finset (ι × Bool)
  | none => selectedColumns f
  | some i => insert (r, true)
      ((Finset.univ.erase i).image (fun j => (j, f j)))

theorem droppedColumns_ignore (r i : ι) (f : ι → Bool) (b : Bool) :
    droppedColumns r (Function.update f i b) (some i) = droppedColumns r f (some i) := by
  simp only [droppedColumns]
  apply congrArg (fun s : Finset (ι × Bool) => insert (r, true) s)
  apply Finset.image_congr
  intro j hj
  change (j, Function.update f i b j) = (j, f j)
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem droppedColumns_root (r : ι) (f : ι → Bool) :
    droppedColumns r f (some r) = selectedColumns (Function.update f r true) := by
  calc
    _ = droppedColumns r (Function.update f r true) (some r) :=
      (droppedColumns_ignore r r f true).symm
    _ = _ := by
      have he := congrArg
        (fun s : Finset ι => s.image (fun i => (i, Function.update f r true i)))
        (Finset.insert_erase (Finset.mem_univ r))
      simpa only [droppedColumns, selectedColumns, Finset.image_insert,
        Function.update_self] using he

noncomputable section

open scoped Classical

def tick (P : Prop) : ℕ := if P then 1 else 0

theorem even_finset_sum {α : Type} (s : Finset α) (F : α → ℕ)
    (h : ∀ i ∈ s, Even (F i)) : Even (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨b, hb⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨d, hd⟩ := ih (fun i hi => h i (Finset.mem_insert.mpr (Or.inr hi)))
    exact ⟨b + d, by rw [hb, hd]; ring⟩

/-- A set in which each member has exactly one distinct partner has
cardinality zero or two. -/
theorem even_unique_partner {α : Type} [Fintype α] (P : α → Prop)
    (h : ∀ x, P x → ∃! y, y ≠ x ∧ P y) : Even (∑ x, tick (P x)) := by
  by_cases hex : ∃ x, P x
  · obtain ⟨x, hx⟩ := hex
    obtain ⟨y, ⟨hyx, hy⟩, hu⟩ := h x hx
    refine ⟨1, ?_⟩
    calc
      _ = ∑ z, ((if z = x then (1 : ℕ) else 0) +
          (if z = y then (1 : ℕ) else 0)) := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hzx : z = x
        · subst z
          simp [tick, hx, hyx.symm]
        by_cases hzy : z = y
        · subst z
          simp [tick, hy, hyx]
        have hn : ¬ P z := fun hz => hzy (hu z ⟨hzx, hz⟩)
        simp [tick, hn, hzx, hzy]
      _ = _ := by simp [Finset.sum_add_distrib]
  · have hn (x : α) : ¬ P x := fun hx => hex ⟨x, hx⟩
    exact ⟨0, by simp [tick, hn]⟩

def frameFlag (good : Finset (ι × Bool) → Prop) (r : ι)
    (f : ι → Bool) (k : Option ι) : Prop :=
  f r = false ∧ good (droppedColumns r f k)

/-- Flags deleting a column away from r come in pairs. Flipping the
missing label changes the frame and leaves its remaining columns fixed. -/
theorem even_flags_away (good : Finset (ι × Bool) → Prop) (r i : ι) (hi : i ≠ r) :
    Even (∑ f : ι → Bool, tick (frameFlag good r f (some i))) := by
  let F : (ι → Bool) → (ι → Bool) := fun f => Function.update f i (!(f i))
  have hinv (f : ι → Bool) : F (F f) = f := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [F]
    · simp [F, hj]
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := F
      invFun := F
      left_inv := hinv
      right_inv := hinv }
  let R : (ι → Bool) → ℕ := fun f => tick (frameFlag good r f (some i))
  let Z : (ι → Bool) → ℕ := fun f => if f i = false then R f else 0
  have hR (f : ι → Bool) : R (e f) = R f := by
    have hr : e f r = f r := by simp [e, F, hi.symm]
    have hd : droppedColumns r (e f) (some i) = droppedColumns r f (some i) :=
      droppedColumns_ignore r i f (!(f i))
    dsimp only [R, frameFlag]
    rw [hr, hd]
  refine ⟨∑ f, Z f, ?_⟩
  calc
    _ = ∑ f, (Z f + Z (e f)) := by
      apply Finset.sum_congr rfl
      intro f _
      change R f = (if f i = false then R f else 0) +
        (if e f i = false then R (e f) else 0)
      have he : e f i = !(f i) := by simp [e, F]
      rw [hR, he]
      cases f i <;> simp
    _ = _ := by rw [Finset.sum_add_distrib, Equiv.sum_comp e Z]

/-- The combinatorial part of complementary pivoting. The geometric
obligation is precisely the unique alternative deletion in every frame
that contains a good deletion. -/
theorem second_selection_of_pivots (good : Finset (ι × Bool) → Prop) (r : ι)
    (hbase : good (selectedColumns (fun _ : ι => false)))
    (hpivot : ∀ f : ι → Bool, f r = false → ∀ k : Option ι,
      good (droppedColumns r f k) →
      ∃! l : Option ι, l ≠ k ∧ good (droppedColumns r f l)) :
    ∃ f : ι → Bool, f ≠ (fun _ => false) ∧ good (selectedColumns f) := by
  by_contra hn
  let G : Option ι → ℕ := fun k => ∑ f : ι → Bool, tick (frameFlag good r f k)
  have htotal : Even (∑ k, G k) := by
    dsimp only [G]
    rw [Finset.sum_comm]
    apply even_finset_sum
    intro f _
    apply even_unique_partner
    intro k hk
    obtain ⟨l, ⟨hlk, hl⟩, hu⟩ := hpivot f hk.1 k hk.2
    refine ⟨l, ⟨hlk, hk.1, hl⟩, ?_⟩
    intro t ht
    exact hu t ⟨ht.1, ht.2.2⟩
  have hnone : G none = 1 := by
    calc
      _ = ∑ f : ι → Bool, if f = (fun _ => false) then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro f _
        by_cases hf : f = (fun _ => false)
        · subst f
          simp [tick, frameFlag, droppedColumns, hbase]
        · have hbad : ¬ good (selectedColumns f) := fun h => hn ⟨f, hf, h⟩
          simp [tick, frameFlag, droppedColumns, hbad, hf]
      _ = _ := by simp
  have hroot : G (some r) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    have hf : Function.update f r true ≠ (fun _ => false) := by
      intro he
      have h := congrFun he r
      simp at h
    have hbad : ¬ good (selectedColumns (Function.update f r true)) :=
      fun h => hn ⟨_, hf, h⟩
    simp [tick, frameFlag, droppedColumns_root, hbad]
  have hrest : Even (∑ k ∈ (Finset.univ : Finset (Option ι)).erase none, G k) := by
    apply even_finset_sum
    intro k hk
    have hk' := (Finset.mem_erase.mp hk).1
    cases k with
    | none => exact False.elim (hk' rfl)
    | some i =>
      by_cases hi : i = r
      · subst i
        rw [hroot]
        exact ⟨0, rfl⟩
      · exact even_flags_away good r i hi
  rw [← Finset.add_sum_erase _ G (Finset.mem_univ none), hnone] at htotal
  obtain ⟨a, ha⟩ := htotal
  obtain ⟨b, hb⟩ := hrest
  omega

end

end Frames

/-- Interface between the parity argument and exact best replies.
All three premises concern the same family of column sets. -/
theorem nash_of_pivot_family (g : Game n) (r : Action n)
    (good : Finset (Action n × Bool) → Prop)
    (hbase : good (selectedColumns (fun _ : Action n => false)))
    (hpivot : ∀ f : Action n → Bool, f r = false → ∀ k : Option (Action n),
      good (droppedColumns r f k) →
      ∃! l : Option (Action n), l ≠ k ∧ good (droppedColumns r f l))
    (hrep : ∀ f : Action n → Bool, good (selectedColumns f) →
      RepresentsOne g (selectedColumns f)) :
    ∃ x y : Mix n, IsNash g x y := by
  obtain ⟨f, hf, hg⟩ := second_selection_of_pivots good r hbase hpivot
  exact selected_representation_nash hf (hrep f hg)

end FE214



namespace FE214

/-! Rational row operations and a lexicographic perturbation of the
right-hand side. The first coordinate of the comparison is the sum of
the entries, so positivity implies feasibility at the unperturbed vector
of ones. The remaining coordinates resolve every tie. -/

section RowAlgebra

variable {ι V : Type} [Fintype ι]

def vDot (x y : ι → ℚ) : ℚ := ∑ i, x i * y i

def unitRow [DecidableEq ι] (i : ι) : ι → ℚ :=
  fun j => if j = i then 1 else 0

theorem vDot_comm (x y : ι → ℚ) : vDot x y = vDot y x := by
  unfold vDot
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem vDot_add (x y z : ι → ℚ) : vDot (x + y) z = vDot x z + vDot y z := by
  simp only [vDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem vDot_sub (x y z : ι → ℚ) : vDot (x - y) z = vDot x z - vDot y z := by
  simp only [vDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem vDot_smul (a : ℚ) (x y : ι → ℚ) : vDot (a • x) y = a * vDot x y := by
  simp only [vDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem vDot_unit_left [DecidableEq ι] (i : ι) (x : ι → ℚ) :
    vDot (unitRow i) x = x i := by
  simp [vDot, unitRow]

theorem vDot_unit_right [DecidableEq ι] (i : ι) (x : ι → ℚ) :
    vDot x (unitRow i) = x i := by
  rw [vDot_comm, vDot_unit_left]

theorem vDot_adjust [DecidableEq ι] (x y : ι → ℚ) (a : ℚ) (i : ι) :
    vDot x (y + a • unitRow i) = vDot x y + a * x i := by
  rw [vDot_comm x, vDot_add, vDot_smul, vDot_unit_left, vDot_comm y]

theorem vDot_comb (B : Finset V) (q : V → ℚ) (d : V → ι → ℚ) (x : ι → ℚ) :
    vDot (fun i => ∑ v ∈ B, q v * d v i) x =
      ∑ v ∈ B, q v * vDot (d v) x := by
  simp only [vDot, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end RowAlgebra

noncomputable section

section LexOrder

variable {ι V : Type} [Fintype ι]

/-- The first nonzero entry in a fixed finite ordering is positive. -/
def HeadPositive (x : ι → ℚ) : Prop :=
  ∃ i, 0 < x i ∧ ∀ j, Fintype.equivFin ι j < Fintype.equivFin ι i → x j = 0

def LexPositive (x : ι → ℚ) : Prop :=
  0 < (∑ i, x i) ∨ ((∑ i, x i) = 0 ∧ HeadPositive x)

theorem HeadPositive.add {x y : ι → ℚ} (hx : HeadPositive x) (hy : HeadPositive y) :
    HeadPositive (x + y) := by
  obtain ⟨i, hi, hxi⟩ := hx
  obtain ⟨j, hj, hyj⟩ := hy
  rcases lt_trichotomy (Fintype.equivFin ι i) (Fintype.equivFin ι j) with h | h | h
  · refine ⟨i, ?_, ?_⟩
    · rw [Pi.add_apply, hyj i h, add_zero]
      exact hi
    · intro k hk
      rw [Pi.add_apply, hxi k hk, hyj k (hk.trans h), add_zero]
  · have he := (Fintype.equivFin ι).injective h
    subst j
    refine ⟨i, add_pos hi hj, ?_⟩
    intro k hk
    rw [Pi.add_apply, hxi k hk, hyj k hk, add_zero]
  · refine ⟨j, ?_, ?_⟩
    · rw [Pi.add_apply, hxi j h, zero_add]
      exact hj
    · intro k hk
      rw [Pi.add_apply, hxi k (hk.trans h), hyj k hk, add_zero]

theorem HeadPositive.scale {x : ι → ℚ} {a : ℚ} (hx : HeadPositive x) (ha : 0 < a) :
    HeadPositive (a • x) := by
  obtain ⟨i, hi, hz⟩ := hx
  refine ⟨i, mul_pos ha hi, ?_⟩
  intro j hj
  simp only [Pi.smul_apply, smul_eq_mul, hz j hj, mul_zero]

theorem LexPositive.sum_nonneg {x : ι → ℚ} (hx : LexPositive x) :
    0 ≤ ∑ i, x i := by
  rcases hx with h | ⟨h, _⟩
  · exact h.le
  · exact h.ge

theorem LexPositive.ne_zero {x : ι → ℚ} (hx : LexPositive x) : x ≠ 0 := by
  intro he
  rw [he] at hx
  simp [LexPositive, HeadPositive] at hx

theorem LexPositive.add {x y : ι → ℚ} (hx : LexPositive x) (hy : LexPositive y) :
    LexPositive (x + y) := by
  have hy0 := hy.sum_nonneg
  unfold LexPositive
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  rcases hx with hx | ⟨hx, hx'⟩
  · exact Or.inl (add_pos_of_pos_of_nonneg hx hy0)
  rcases hy with hy | ⟨hy, hy'⟩
  · left
    rw [hx, zero_add]
    exact hy
  · exact Or.inr ⟨by rw [hx, hy, add_zero], hx'.add hy'⟩

theorem LexPositive.scale {x : ι → ℚ} {a : ℚ} (hx : LexPositive x) (ha : 0 < a) :
    LexPositive (a • x) := by
  have he : (∑ i, (a • x) i) = a * (∑ i, x i) := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  unfold LexPositive
  rw [he]
  rcases hx with hx | ⟨hx, hx'⟩
  · exact Or.inl (mul_pos ha hx)
  · exact Or.inr ⟨by rw [hx, mul_zero], hx'.scale ha⟩

theorem LexPositive.scalar_pos {x : ι → ℚ} {a : ℚ} (hx : LexPositive x)
    (hax : LexPositive (a • x)) : 0 < a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have h := hax.add (hx.scale (neg_pos.mpr ha))
    rw [← add_smul, add_neg_cancel, zero_smul] at h
    exact False.elim (h.ne_zero rfl)
  · rw [ha, zero_smul] at hax
    exact False.elim (hax.ne_zero rfl)
  · exact ha

theorem LexPositive.unit [DecidableEq ι] (i : ι) : LexPositive (unitRow i) := by
  left
  simp [unitRow]

theorem lex_sign {x : ι → ℚ} (hx : x ≠ 0) : LexPositive x ∨ LexPositive (-x) := by
  have hneg : (∑ i, (-x) i) = -(∑ i, x i) := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
  rcases lt_trichotomy (∑ i, x i) 0 with h | h | h
  · right
    left
    rw [hneg]
    exact neg_pos.mpr h
  · let S := Finset.univ.filter (fun i => x i ≠ 0)
    have hn : S.Nonempty := by
      by_contra he
      apply hx
      funext i
      by_contra hi
      exact he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S (Fintype.equivFin ι) hn
    have hz (j : ι) (hj : Fintype.equivFin ι j < Fintype.equivFin ι i) : x j = 0 := by
      by_contra hj0
      exact (not_lt_of_ge (hmin j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hj0⟩))) hj
    have hi0 : x i ≠ 0 := (Finset.mem_filter.mp hi).2
    rcases lt_or_gt_of_ne hi0 with hi' | hi'
    · right
      right
      refine ⟨by rw [hneg, h, neg_zero], i, neg_pos.mpr hi', ?_⟩
      intro j hj
      simp only [Pi.neg_apply, hz j hj, neg_zero]
    · exact Or.inl (Or.inr ⟨h, i, hi', hz⟩)
  · exact Or.inl (Or.inl h)

/-- A finite family of distinct rows has a strict lexicographic minimum. -/
theorem lex_least [DecidableEq V] (S : Finset V) (f : V → ι → ℚ)
    (hn : S.Nonempty) (hinj : Set.InjOn f (↑S : Set V)) :
    ∃ r ∈ S, ∀ j ∈ S, j ≠ r → LexPositive (f j - f r) := by
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert a S ha ih =>
    have hsub (j : V) (hj : j ∈ S) : j ∈ insert a S :=
      Finset.mem_insert.mpr (Or.inr hj)
    by_cases hs : S.Nonempty
    · have hi : Set.InjOn f (↑S : Set V) := by
        intro x hx y hy he
        exact hinj (hsub x hx) (hsub y hy) he
      obtain ⟨r, hr, hmin⟩ := ih hs hi
      have hne : f a ≠ f r := by
        intro he
        have he' := hinj (Finset.mem_insert_self a S) (hsub r hr) he
        exact ha (he'.symm ▸ hr)
      rcases lex_sign (sub_ne_zero.mpr hne) with h | h
      · refine ⟨r, hsub r hr, ?_⟩
        intro j hj hjr
        rcases Finset.mem_insert.mp hj with hj | hj
        · subst j
          exact h
        · exact hmin j hj hjr
      · rw [neg_sub] at h
        refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro j hj hja
        have hj' := (Finset.mem_insert.mp hj).resolve_left hja
        by_cases hjr : j = r
        · subst j
          exact h
        · have hsum := (hmin j hj' hjr).add h
          rw [sub_add_sub_cancel] at hsum
          exact hsum
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      exact ⟨a, by simp, by simp⟩

end LexOrder

/-! A basis is witnessed by its dual rows. Separation and biorthogonality
are both preserved by the rational pivot operation. -/

section BasisGeometry

variable {ι V : Type} [Fintype ι] [DecidableEq V]

structure LexBasis (A : V → ι → ℚ) (B : Finset V) (d : V → ι → ℚ) : Prop where
  dual : ∀ v ∈ B, ∀ w ∈ B, vDot (d v) (A w) = if v = w then 1 else 0
  separates : ∀ x : ι → ℚ, (∀ v ∈ B, vDot x (A v) = 0) → x = 0
  valid : ∀ v ∈ B, LexPositive (d v)

def GoodBasis (A : V → ι → ℚ) (B : Finset V) : Prop :=
  ∃ d : V → ι → ℚ, LexBasis A B d

variable {A : V → ι → ℚ} {B : Finset V} {d : V → ι → ℚ}

theorem LexBasis.recompose (h : LexBasis A B d) (x : ι → ℚ) :
    (fun j => ∑ v ∈ B, vDot x (A v) * d v j) = x := by
  apply sub_eq_zero.mp
  apply h.separates
  intro w hw
  rw [vDot_sub, vDot_comb, Finset.sum_eq_single_of_mem w hw]
  · simp [h.dual w hw w hw]
  · intro v hv hne
    rw [h.dual v hv w hw, if_neg hne, mul_zero]

theorem LexBasis.synthesis [DecidableEq ι] (h : LexBasis A B d)
    (y : ι → ℚ) (i : ι) :
    (∑ v ∈ B, A v i * vDot (d v) y) = y i := by
  have he := congrArg (fun x => vDot x y) (h.recompose (unitRow i))
  change vDot (fun j => ∑ v ∈ B, vDot (unitRow i) (A v) * d v j) y =
    vDot (unitRow i) y at he
  simpa only [vDot_comb, vDot_unit_left] using he

/-- There is only one coefficient at each basis column in a representation
of the original right-hand side. -/
theorem LexBasis.read_weight (h : LexBasis A B d) (w : V → ℚ)
    (hw : ∀ i, (∑ u ∈ B, A u i * w u) = 1) (v : V) (hv : v ∈ B) :
    w v = ∑ i, d v i := by
  calc
    _ = ∑ u ∈ B, w u * vDot (d v) (A u) := by
      symm
      rw [Finset.sum_eq_single_of_mem v hv]
      · simp [h.dual v hv v hv]
      · intro u hu hne
        rw [h.dual v hv u hu, if_neg hne.symm, mul_zero]
    _ = ∑ i, d v i * (∑ u ∈ B, A u i * w u) := by
      simp only [vDot, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by simp only [hw, mul_one]

theorem LexBasis.multiple (h : LexBasis A B d) {r : V} (hr : r ∈ B)
    (x : ι → ℚ) (hx : ∀ j ∈ B, j ≠ r → vDot x (A j) = 0) :
    x = vDot x (A r) • d r := by
  apply sub_eq_zero.mp
  apply h.separates
  intro j hj
  rw [vDot_sub, vDot_smul, h.dual r hr j hj]
  by_cases he : r = j
  · subst j
    simp
  · simp [he, hx j hj (Ne.symm he)]

/-- Nonnegative columns and a nonzero entering column rule out an
unbounded ray in the pivot direction. -/
theorem LexBasis.positive_coefficient [DecidableEq ι] (h : LexBasis A B d)
    (hA : ∀ v i, 0 ≤ A v i) (c : V) (hc : ∃ i, 0 < A c i) :
    ∃ r ∈ B, 0 < vDot (d r) (A c) := by
  obtain ⟨i, hi⟩ := hc
  by_contra hn
  have hnon : (∑ v ∈ B, A v i * vDot (d v) (A c)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro v hv
    exact mul_nonpos_of_nonneg_of_nonpos (hA v i)
      (le_of_not_gt (fun hp => hn ⟨v, hv, hp⟩))
  rw [h.synthesis] at hnon
  exact (not_lt_of_ge hnon) hi

/-- The lexicographic ratio test is strict because distinct dual rows
cannot be proportional, as witnessed by evaluation on an old column. -/
theorem LexBasis.ratio_test [DecidableEq ι] (h : LexBasis A B d)
    (hA : ∀ v i, 0 ≤ A v i) (c : V) (hc : ∃ i, 0 < A c i) :
    ∃ r ∈ B, 0 < vDot (d r) (A c) ∧
      ∀ j ∈ B, j ≠ r → LexPositive
        (d j - vDot (d j) (A c) • ((vDot (d r) (A c))⁻¹ • d r)) := by
  let t : V → ℚ := fun j => vDot (d j) (A c)
  let R : V → ι → ℚ := fun j => (t j)⁻¹ • d j
  let S := B.filter (fun j => 0 < t j)
  obtain ⟨v, hv, hp⟩ := h.positive_coefficient hA c hc
  have hn : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, hp⟩⟩
  have hinj : Set.InjOn R (↑S : Set V) := by
    intro i hi j hj he
    obtain ⟨hib, hit⟩ := Finset.mem_filter.mp (show i ∈ S from hi)
    obtain ⟨hjb, _⟩ := Finset.mem_filter.mp (show j ∈ S from hj)
    by_contra hij
    have hdot : vDot (R i) (A i) = vDot (R j) (A i) := by rw [he]
    dsimp only [R] at hdot
    rw [vDot_smul, vDot_smul, h.dual i hib i hib, h.dual j hjb i hib,
      if_pos rfl, if_neg (Ne.symm hij), mul_one, mul_zero] at hdot
    exact (inv_pos.mpr hit).ne' hdot
  obtain ⟨r, hr, hmin⟩ := lex_least S R hn hinj
  obtain ⟨hrb, hrt⟩ := Finset.mem_filter.mp hr
  have hR : LexPositive (R r) := (h.valid r hrb).scale (inv_pos.mpr hrt)
  refine ⟨r, hrb, hrt, ?_⟩
  intro j hj hjr
  change LexPositive (d j - t j • R r)
  by_cases ht : 0 < t j
  · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hj, ht⟩
    have hu := (hmin j hjS hjr).scale ht
    have he : t j • R j = d j := by
      dsimp only [R]
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [smul_sub, he] at hu
    exact hu
  · rcases (le_of_not_gt ht).eq_or_lt with ht0 | ht0
    · rw [ht0, zero_smul, sub_zero]
      exact h.valid j hj
    · have hu := (h.valid j hj).add (hR.scale (neg_pos.mpr ht0))
      rw [neg_smul, ← sub_eq_add_neg] at hu
      exact hu

/-- Replace the leaving column by c and update all dual rows. For any
other old column with a positive coefficient, its new coefficient on the
leaving column is strictly negative. -/
theorem LexBasis.exchange [DecidableEq ι] (h : LexBasis A B d)
    (hA : ∀ v i, 0 ≤ A v i) (c : V) (hc : c ∉ B) (hcpos : ∃ i, 0 < A c i) :
    ∃ r ∈ B, ∃ e : V → ι → ℚ, LexBasis A (insert c (B.erase r)) e ∧
      ∀ j ∈ B, j ≠ r → 0 < vDot (d j) (A c) → vDot (e j) (A r) < 0 := by
  obtain ⟨r, hr, hp, hpos⟩ := h.ratio_test hA c hcpos
  let t : V → ℚ := fun j => vDot (d j) (A c)
  let a : ι → ℚ := (t r)⁻¹ • d r
  let e : V → ι → ℚ := fun j => if j = c then a else d j - t j • a
  have hne (j : V) (hj : j ∈ B) : j ≠ c := by
    intro he
    subst j
    exact hc hj
  have hec : e c = a := by simp [e]
  have he (j : V) (hj : j ∈ B) : e j = d j - t j • a := by
    simp only [e, if_neg (hne j hj)]
  have hap : LexPositive a := (h.valid r hr).scale (inv_pos.mpr hp)
  have hac : vDot a (A c) = 1 := by
    dsimp only [a]
    rw [vDot_smul]
    exact inv_mul_cancel₀ hp.ne'
  have har : vDot a (A r) = (t r)⁻¹ := by
    dsimp only [a]
    rw [vDot_smul, h.dual r hr r hr, if_pos rfl, mul_one]
  have haz (i : V) (hi : i ∈ B.erase r) : vDot a (A i) = 0 := by
    obtain ⟨hir, hib⟩ := Finset.mem_erase.mp hi
    dsimp only [a]
    rw [vDot_smul, h.dual r hr i hib, if_neg hir.symm, mul_zero]
  refine ⟨r, hr, e, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j hj i hi
    rcases Finset.mem_insert.mp hj with hj | hj
    · subst j
      rw [hec]
      rcases Finset.mem_insert.mp hi with hi | hi
      · subst i
        rw [hac, if_pos rfl]
      · rw [haz i hi, if_neg (hne i (Finset.mem_erase.mp hi).2).symm]
    · have hjb := (Finset.mem_erase.mp hj).2
      rw [he j hjb]
      rcases Finset.mem_insert.mp hi with hi | hi
      · subst i
        rw [vDot_sub, vDot_smul, hac, if_neg (hne j hjb), mul_one]
        exact sub_self _
      · rw [vDot_sub, vDot_smul, haz i hi, mul_zero, sub_zero]
        exact h.dual j hjb i (Finset.mem_erase.mp hi).2
  · intro x hx
    have hmul := h.multiple hr x (fun j hj hjr =>
      hx j (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hjr, hj⟩))))
    have hz := hx c (Finset.mem_insert_self _ _)
    have ht := congrArg (fun y => vDot y (A c)) hmul
    change vDot x (A c) = vDot (vDot x (A r) • d r) (A c) at ht
    rw [hz, vDot_smul] at ht
    have hxr := (mul_eq_zero.mp ht.symm).resolve_right hp.ne'
    rw [hxr, zero_smul] at hmul
    exact hmul
  · intro j hj
    rcases Finset.mem_insert.mp hj with hj | hj
    · subst j
      rw [hec]
      exact hap
    · obtain ⟨hjr, hjb⟩ := Finset.mem_erase.mp hj
      rw [he j hjb]
      exact hpos j hjb hjr
  · intro j hj hjr hjp
    rw [he j hj, vDot_sub, vDot_smul, har, h.dual j hj r hr, if_neg hjr, zero_sub]
    exact neg_lt_zero.mpr (mul_pos hjp (inv_pos.mpr hp))

/-- If two different deletions are feasible, the coefficient used to
move between them must be positive. This holds in either direction. -/
theorem LexBasis.other_positive {F : Finset V} {k r : V}
    (h : LexBasis A (F.erase k) d) (hk : k ∈ F) (hr : r ∈ F) (hrk : r ≠ k)
    (hg : GoodBasis A (F.erase r)) : 0 < vDot (d r) (A k) := by
  obtain ⟨e, he⟩ := hg
  have hk' : k ∈ F.erase r := Finset.mem_erase.mpr ⟨hrk.symm, hk⟩
  have hr' : r ∈ F.erase k := Finset.mem_erase.mpr ⟨hrk, hr⟩
  have hm : d r = vDot (d r) (A k) • e k := by
    apply he.multiple hk'
    intro j hj hjk
    obtain ⟨hjr, hjF⟩ := Finset.mem_erase.mp hj
    rw [h.dual r hr' j (Finset.mem_erase.mpr ⟨hjk, hjF⟩), if_neg hjr.symm]
  have hp := h.valid r hr'
  rw [hm] at hp
  exact (he.valid k hk').scalar_pos hp

/-- Every feasible deletion in a frame has exactly one feasible partner. -/
theorem unique_basis_deletion [DecidableEq ι] (hA : ∀ v i, 0 ≤ A v i)
    (hpos : ∀ v, ∃ i, 0 < A v i) (F : Finset V) (k : V) (hk : k ∈ F)
    (hg : GoodBasis A (F.erase k)) :
    ∃! r : V, r ∈ F ∧ r ≠ k ∧ GoodBasis A (F.erase r) := by
  obtain ⟨d, h⟩ := hg
  obtain ⟨r, hr, e, he, hneg⟩ := h.exchange hA k (by simp) (hpos k)
  obtain ⟨hrk, hrF⟩ := Finset.mem_erase.mp hr
  have hset : insert k ((F.erase k).erase r) = F.erase r := by
    apply Finset.ext
    intro i
    by_cases hi : i = k
    · subst i
      simp [hk, hrk.symm]
    · simp [hi]
  rw [hset] at he
  refine ⟨r, ⟨hrF, hrk, e, he⟩, ?_⟩
  rintro j ⟨hjF, hjk, hjgood⟩
  by_contra hjr
  have hp := h.other_positive hk hjF hjk hjgood
  have hp' := he.other_positive hrF hjF hjr hjgood
  exact (not_lt_of_ge hp'.le)
    (hneg j (Finset.mem_erase.mpr ⟨hjk, hjF⟩) hjr hp)

end BasisGeometry

/-! Translating the two feasible deletions into the option-indexed
frames used in the parity proof. -/

section FrameGeometry

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def frameColumn (r : ι) (f : ι → Bool) : Option ι → ι × Bool
  | none => (r, true)
  | some i => (i, f i)

theorem frameColumn_injective {r : ι} {f : ι → Bool} (hf : f r = false) :
    Function.Injective (frameColumn r f) := by
  intro k l he
  cases k with
  | none =>
    cases l with
    | none => rfl
    | some j =>
      change (r, true) = (j, f j) at he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      subst j
      simp [hf] at h₂
  | some i =>
    cases l with
    | none =>
      change (i, f i) = (r, true) at he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      subst i
      simp [hf] at h₂
    | some j =>
      change (i, f i) = (j, f j) at he
      exact congrArg some (congrArg Prod.fst he)

theorem mem_droppedColumns (r : ι) (f : ι → Bool) (k : Option ι) (v : ι × Bool) :
    v ∈ droppedColumns r f k ↔ ∃ l, l ≠ k ∧ frameColumn r f l = v := by
  cases k with
  | none =>
    rw [droppedColumns, selectedColumns, Finset.mem_image]
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨some i, by simp, hi⟩
    · rintro ⟨l, hl, he⟩
      cases l with
      | none => exact False.elim (hl rfl)
      | some i => exact ⟨i, Finset.mem_univ _, he⟩
  | some i =>
    rw [droppedColumns, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (he | ⟨j, hj, he⟩)
      · exact ⟨none, by simp, he.symm⟩
      · have hji := (Finset.mem_erase.mp hj).1
        exact ⟨some j, by simpa using hji, he⟩
    · rintro ⟨l, hl, he⟩
      cases l with
      | none => exact Or.inl he.symm
      | some j =>
        have hji : j ≠ i := fun h => hl (congrArg some h)
        exact Or.inr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, he⟩

theorem droppedColumns_erase {r : ι} {f : ι → Bool} (hf : f r = false)
    (k : Option ι) :
    droppedColumns r f k =
      (Finset.univ.image (frameColumn r f)).erase (frameColumn r f k) := by
  apply Finset.ext
  intro v
  rw [mem_droppedColumns, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨fun h => hl (frameColumn_injective hf h), l, Finset.mem_univ _, rfl⟩
  · rintro ⟨hne, l, _, rfl⟩
    exact ⟨l, fun h => hne (congrArg (frameColumn r f) h), rfl⟩

theorem frame_pivots {A : ι × Bool → ι → ℚ} (hA : ∀ v i, 0 ≤ A v i)
    (hpos : ∀ v, ∃ i, 0 < A v i) {r : ι} {f : ι → Bool} (hf : f r = false)
    (k : Option ι) (hk : GoodBasis A (droppedColumns r f k)) :
    ∃! l : Option ι, l ≠ k ∧ GoodBasis A (droppedColumns r f l) := by
  let F := Finset.univ.image (frameColumn r f)
  have hm (l : Option ι) : frameColumn r f l ∈ F :=
    Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
  rw [droppedColumns_erase hf k] at hk
  obtain ⟨v, ⟨hv, hne, hg⟩, hu⟩ :=
    unique_basis_deletion hA hpos F (frameColumn r f k) (hm k) hk
  obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hv
  subst v
  refine ⟨l, ⟨fun h => hne (congrArg (frameColumn r f) h), ?_⟩, ?_⟩
  · rw [droppedColumns_erase hf]
    exact hg
  · rintro j ⟨hjk, hj⟩
    rw [droppedColumns_erase hf] at hj
    apply frameColumn_injective hf
    exact hu (frameColumn r f j) ⟨hm j, fun h => hjk (frameColumn_injective hf h), hj⟩

end FrameGeometry

end

/-! Application to the shifted bimatrix system. -/

variable {n : ℕ}

def gameColumns (g : Game n) (v : Action n × Bool) (i : Action n) : ℚ :=
  systemColumn g i v

theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by
  cases b <;> simp [bit]

theorem gameColumns_nonneg (g : Game n) (v : Action n × Bool) (i : Action n) :
    0 ≤ gameColumns g v i := by
  unfold gameColumns systemColumn
  split
  · unfold shiftedPay
    split <;> split <;> first
      | exact le_rfl
      | exact add_nonneg zero_le_one (bit_nonneg _)
  · split <;> norm_num

theorem gameColumns_positive (g : Game n) (v : Action n × Bool) :
    ∃ i, 0 < gameColumns g v i := by
  have hp (b : Bool) : 0 < 1 + bit b := add_pos_of_pos_of_nonneg zero_lt_one (bit_nonneg b)
  rcases v with ⟨⟨b, i⟩, a⟩
  cases a with
  | false =>
    exact ⟨(b, i), by simp [gameColumns, systemColumn]⟩
  | true =>
    refine ⟨(!b, i), ?_⟩
    cases b with
    | false => exact hp (g (i, i)).2
    | true => exact hp (g (i, i)).1

theorem gameColumns_slack (g : Game n) (i : Action n) :
    gameColumns g (i, false) = unitRow i := by
  funext j
  simp [gameColumns, systemColumn, unitRow, eq_comm]

theorem slack_good_basis (g : Game n) :
    GoodBasis (gameColumns g) (selectedColumns (fun _ : Action n => false)) := by
  unfold selectedColumns
  refine ⟨fun v => unitRow v.1, ?_, ?_, ?_⟩
  · intro v hv w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    rw [gameColumns_slack, vDot_unit_left]
    simp [unitRow]
  · intro x hx
    funext i
    have h := hx (i, false) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [gameColumns_slack, vDot_unit_right] at h
    exact h
  · intro v _
    exact LexPositive.unit v.1

/-- A nontrivial complementary basis exists for every positive game size,
including completely degenerate payoff matrices. -/
theorem game_good_selection (g : Game n) (hn : 1 ≤ n) :
    ∃ f : Action n → Bool, f ≠ (fun _ => false) ∧
      GoodBasis (gameColumns g) (selectedColumns f) := by
  let r : Action n := (false, ⟨0, hn⟩)
  apply second_selection_of_pivots (GoodBasis (gameColumns g)) r (slack_good_basis g)
  intro f hf k hk
  exact frame_pivots (gameColumns_nonneg g) (gameColumns_positive g) hf k hk

theorem good_basis_represents {g : Game n} {B : Finset (Action n × Bool)}
    (hg : GoodBasis (gameColumns g) B) : RepresentsOne g B := by
  obtain ⟨d, h⟩ := hg
  let w : Action n × Bool → ℚ := fun v => max (∑ i, d v i) 0
  refine ⟨w, fun v => le_max_right _ _, ?_⟩
  intro u
  calc
    _ = ∑ v ∈ B, gameColumns g v u * vDot (d v) (fun _ => 1) := by
      apply Finset.sum_congr rfl
      intro v hv
      have hw : w v = ∑ i, d v i := max_eq_left (h.valid v hv).sum_nonneg
      rw [hw]
      simp only [gameColumns, vDot, mul_one]
    _ = 1 := h.synthesis (fun _ => 1) u

/-- Finite rational equilibrium existence derived from complementary
pivoting, without an external Nash existence assumption. -/
theorem rational_nash_exists (g : Game n) (hn : 1 ≤ n) :
    ∃ x y : Mix n, IsNash g x y := by
  obtain ⟨f, hf, hg⟩ := game_good_selection g hn
  exact selected_representation_nash hf (good_basis_represents hg)

/-! Executable rational elimination. When a row is nonzero, eliminate a
pivot variable from every remaining row and then restore its value.
The solver is total even on inconsistent systems. Its specification
below applies whenever a solution exists. -/

section Elimination

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def eliminate (cols : List ι) : List ι → (ι → ι → ℚ) → (ι → ℚ) → (ι → ℚ)
  | [], _, _ => 0
  | i :: ks, M, b =>
    match firstSatisfying (fun j => M i j ≠ 0) cols with
    | none => eliminate cols ks M b
    | some j =>
      let a := fun k => M k j / M i j
      let z := eliminate cols ks (fun k => M k - a k • M i)
        (fun k => b k - a k * b i)
      let t := (b i - vDot (M i) z) / M i j
      z + t • unitRow j

theorem eliminate_correct (cols : List ι) (hcols : ∀ j, j ∈ cols) (rows : List ι) :
    ∀ (M : ι → ι → ℚ) (b w : ι → ℚ),
      (∀ k ∈ rows, vDot (M k) w = b k) →
      ∀ k ∈ rows, vDot (M k) (eliminate cols rows M b) = b k := by
  induction rows with
  | nil => simp
  | cons i ks ih =>
    intro M b w hw k hk
    have hi := hw i (List.mem_cons.mpr (Or.inl rfl))
    have hr (l : ι) (hl : l ∈ ks) : vDot (M l) w = b l :=
      hw l (List.mem_cons.mpr (Or.inr hl))
    rw [eliminate]
    cases hp : firstSatisfying (fun j => M i j ≠ 0) cols with
    | none =>
      have hnone := (firstSatisfying_none (fun j => M i j ≠ 0) cols).mp hp
      have hz : M i = 0 := by
        funext j
        by_contra hj
        exact hnone j (hcols j) hj
      change vDot (M k) (eliminate cols ks M b) = b k
      rcases List.mem_cons.mp hk with hki | hk'
      · subst k
        rw [← hi, hz]
        simp [vDot]
      · exact ih M b w hr k hk'
    | some j =>
      have hpiv : M i j ≠ 0 :=
        firstSatisfying_sound (fun l => M i l ≠ 0) cols hp
      let a : ι → ℚ := fun l => M l j / M i j
      let R : ι → ι → ℚ := fun l => M l - a l • M i
      let b' : ι → ℚ := fun l => b l - a l * b i
      let z := eliminate cols ks R b'
      have hsub (l : ι) (hl : l ∈ ks) : vDot (R l) w = b' l := by
        dsimp only [R, b']
        rw [vDot_sub, vDot_smul, hr l hl, hi]
      have he : vDot (M k) z - a k * vDot (M i) z = b k - a k * b i := by
        rcases List.mem_cons.mp hk with hki | hk'
        · subst k
          have ha : a i = 1 := div_self hpiv
          simp [ha]
        · have hh := ih R b' w hsub k hk'
          change vDot (M k - a k • M i) z = b k - a k * b i at hh
          rwa [vDot_sub, vDot_smul] at hh
      change vDot (M k) (z + ((b i - vDot (M i) z) / M i j) • unitRow j) = b k
      rw [vDot_adjust]
      calc
        _ = vDot (M k) z + a k * (b i - vDot (M i) z) := by
          dsimp only [a]
          ring
        _ = b k := by linarith only [he]

end Elimination

/-! Boolean enumeration of complementary selections. -/

def boolAssignments {ι : Type} [DecidableEq ι] : List ι → List (ι → Bool)
  | [] => [fun _ => false]
  | i :: xs =>
    let L := boolAssignments xs
    L.map (fun f => Function.update f i false) ++
      L.map (fun f => Function.update f i true)

theorem boolAssignments_length {ι : Type} [DecidableEq ι] (xs : List ι) :
    (boolAssignments xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp [boolAssignments]
  | cons i xs ih =>
    simp only [boolAssignments, List.length_append, List.length_map, ih,
      List.length_cons, pow_succ]
    ring

theorem boolAssignments_extend {ι : Type} [DecidableEq ι] (xs : List ι)
    (f : ι → Bool) :
    ∃ g ∈ boolAssignments xs, ∀ i ∈ xs, g i = f i := by
  induction xs with
  | nil => exact ⟨fun _ => false, by simp [boolAssignments], by simp⟩
  | cons i xs ih =>
    obtain ⟨g, hg, he⟩ := ih
    refine ⟨Function.update g i (f i), ?_, ?_⟩
    · rw [boolAssignments]
      cases h : f i with
      | false => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨g, hg, rfl⟩))
      | true => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨g, hg, rfl⟩))
    · intro j hj
      by_cases hji : j = i
      · subst j
        simp
      · rw [Function.update_of_ne hji]
        exact he j ((List.mem_cons.mp hj).resolve_left hji)

theorem mem_boolAssignments {ι : Type} [DecidableEq ι] (xs : List ι)
    (hxs : ∀ i, i ∈ xs) (f : ι → Bool) : f ∈ boolAssignments xs := by
  obtain ⟨g, hg, he⟩ := boolAssignments_extend xs f
  have hgf : g = f := funext (fun i => he i (hxs i))
  rwa [← hgf]

def actionList (n : ℕ) : List (Action n) :=
  List.ofFn (fun i : Fin n => (false, i)) ++
    List.ofFn (fun i : Fin n => (true, i))

theorem mem_actionList (i : Action n) : i ∈ actionList n := by
  rcases i with ⟨b, i⟩
  unfold actionList
  cases b with
  | false => exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩))
  | true => exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩))

theorem actionList_length (n : ℕ) : (actionList n).length = n + n := by
  simp [actionList]

def pickedMatrix (g : Game n) (f : Action n → Bool) (u j : Action n) : ℚ :=
  systemColumn g u (j, f j)

def solveSelection (g : Game n) (f : Action n → Bool) : Action n → ℚ :=
  eliminate (actionList n) (actionList n) (pickedMatrix g f) (fun _ => 1)

theorem selection_sum (g : Game n) (f : Action n → Bool) (u : Action n)
    (w : Action n × Bool → ℚ) :
    (∑ v ∈ selectedColumns f, systemColumn g u v * w v) =
      vDot (pickedMatrix g f u) (fun j => w (j, f j)) := by
  have hinj : Set.InjOn (fun i : Action n => (i, f i))
      (↑(Finset.univ : Finset (Action n)) : Set (Action n)) := by
    intro i _ j _ hij
    exact congrArg Prod.fst hij
  unfold selectedColumns vDot pickedMatrix
  rw [Finset.sum_image hinj]

/-- On a good basis, rational elimination recovers the nonnegative
coefficients of the unperturbed system. -/
theorem solveSelection_good {g : Game n} {f : Action n → Bool}
    (hg : GoodBasis (gameColumns g) (selectedColumns f)) :
    (∀ v : Action n × Bool, 0 ≤ solveSelection g f v.1) ∧
    ∀ u, (∑ v ∈ selectedColumns f, systemColumn g u v * solveSelection g f v.1) = 1 := by
  obtain ⟨w, _, hw⟩ := good_basis_represents hg
  have hconsistent (u : Action n) (_ : u ∈ actionList n) :
      vDot (pickedMatrix g f u) (fun j => w (j, f j)) = 1 := by
    rw [← selection_sum g f u w]
    exact hw u
  have hsolve (u : Action n) : vDot (pickedMatrix g f u) (solveSelection g f) = 1 :=
    eliminate_correct (actionList n) mem_actionList (actionList n)
      (pickedMatrix g f) (fun _ => 1) (fun j => w (j, f j)) hconsistent u (mem_actionList u)
  let w' : Action n × Bool → ℚ := fun v => solveSelection g f v.1
  have he (u : Action n) : (∑ v ∈ selectedColumns f, systemColumn g u v * w' v) = 1 := by
    rw [selection_sum g f u w']
    exact hsolve u
  refine ⟨?_, he⟩
  intro v
  obtain ⟨d, hd⟩ := hg
  have hm : (v.1, f v.1) ∈ selectedColumns f :=
    Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, rfl⟩
  have hval : w' (v.1, f v.1) = ∑ i, d (v.1, f v.1) i :=
    hd.read_weight w' he _ hm
  change 0 ≤ w' (v.1, f v.1)
  rw [hval]
  exact (hd.valid _ hm).sum_nonneg

def candidateActions (g : Game n) (f : Action n → Bool) : Action n → ℚ :=
  let w := solveSelection g f
  fun i => if f i then w i else 0

def candidateProfile (g : Game n) (f : Action n → Bool) : Mix n × Mix n :=
  let z := candidateActions g f
  (normalize (rowSide z), normalize (colSide z))

theorem candidateProfile_good {g : Game n} {f : Action n → Bool}
    (hf : f ≠ (fun _ => false)) (hg : GoodBasis (gameColumns g) (selectedColumns f)) :
    IsNash g (candidateProfile g f).1 (candidateProfile g f).2 := by
  obtain ⟨hw, he⟩ := solveSelection_good hg
  have hz : Complementary g (candidateActions g f) :=
    selected_weights_complementary hf (fun v => solveSelection g f v.1) hw he
  exact hz.isNash

instance (g : Game n) (x y : Mix n) : Decidable (IsNash g x y) := by
  unfold IsNash IsDistribution
  infer_instance

def candidateList (g : Game n) : List (Mix n × Mix n) :=
  (boolAssignments (actionList n)).map (candidateProfile g)

theorem candidateList_length (g : Game n) :
    (candidateList g).length = 2 ^ (n + n) := by
  rw [candidateList, List.length_map, boolAssignments_length, actionList_length]

theorem candidateList_contains_nash (g : Game n) (hn : 1 ≤ n) :
    ∃ z ∈ candidateList g, IsNash g z.1 z.2 := by
  obtain ⟨f, hf, hg⟩ := game_good_selection g hn
  refine ⟨candidateProfile g f, ?_, candidateProfile_good hf hg⟩
  exact List.mem_map.mpr ⟨f, mem_boolAssignments (actionList n) mem_actionList f, rfl⟩

/-- The final check uses the original payoffs and both best-reply
conditions, including all unsupported actions. The default is unreachable
for every positive input size. -/
def exactFallback (g : Game n) : Mix n × Mix n :=
  (firstSatisfying (fun z : Mix n × Mix n => IsNash g z.1 z.2)
    (candidateList g)).getD (0, 0)

theorem exactFallback_correct (g : Game n) (hn : 1 ≤ n) :
    IsNash g (exactFallback g).1 (exactFallback g).2 := by
  let P : Mix n × Mix n → Prop := fun z => IsNash g z.1 z.2
  unfold exactFallback
  cases h : firstSatisfying (fun z : Mix n × Mix n => IsNash g z.1 z.2)
      (candidateList g) with
  | none =>
    obtain ⟨z, hz, hp⟩ := candidateList_contains_nash g hn
    have hnone := (firstSatisfying_none
      (fun z : Mix n × Mix n => IsNash g z.1 z.2) (candidateList g)).mp h
    exact False.elim (hnone z hz hp)
  | some z =>
    exact firstSatisfying_sound (fun z : Mix n × Mix n => IsNash g z.1 z.2)
      (candidateList g) h

/-- One deterministic algorithm for all sizes and all Bernoulli
parameters. The fallback is evaluated only on the failure branch. -/
def exactSolver (g : Game n) : Mix n × Mix n :=
  match shortSearch g with
  | some z => z
  | none => exactFallback g

theorem exactSolver_correct (g : Game n) (hn : 1 ≤ n) :
    IsNash g (exactSolver g).1 (exactSolver g).2 := by
  unfold exactSolver
  cases h : shortSearch g with
  | none => exact exactFallback_correct g hn
  | some z =>
    exact shortSearch_sound (g := g) (x := z.1) (y := z.2) h

end FE214



namespace FE214

/-! Integer implementation of elimination. A single signed denominator
is shared by the whole answer vector. No division or gcd computation is
needed during forward elimination or back substitution. -/

section IntegerElimination

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure ZAnswer (ι : Type) where
  num : ι → ℤ
  den : ℤ

def ZAnswer.encodes (z : ZAnswer ι) (x : ι → ℚ) : Prop :=
  z.den ≠ 0 ∧ ∀ k, (z.num k : ℚ) = (z.den : ℚ) * x k

def zeroAnswer (ι : Type) : ZAnswer ι := ⟨fun _ => 0, 1⟩

def clearColumnZ (M : ι → ι → ℤ) (i j : ι) (v : ι → ℤ) (k : ι) : ℤ :=
  M i j * v k - M k j * v i

def clearMatrixZ (M : ι → ι → ℤ) (i j : ι) (k l : ι) : ℤ :=
  clearColumnZ M i j (fun u => M u l) k

def residualZ (u : ι → ℤ) (b : ℤ) (z : ZAnswer ι) : ℤ :=
  b * z.den - ∑ k, u k * z.num k

def restoreZ (u : ι → ℤ) (b : ℤ) (j : ι) (z : ZAnswer ι) : ZAnswer ι :=
  let t := residualZ u b z
  ⟨fun k => u j * z.num k + if k = j then t else 0, u j * z.den⟩

def eliminateZ (cols : List ι) : List ι → (ι → ι → ℤ) → (ι → ℤ) → ZAnswer ι
  | [], _, _ => zeroAnswer ι
  | i :: ks, M, b =>
    match firstSatisfying (fun j => M i j ≠ 0) cols with
    | none => eliminateZ cols ks M b
    | some j =>
      let z := eliminateZ cols ks (clearMatrixZ M i j) (clearColumnZ M i j b)
      restoreZ (M i) (b i) j z

theorem firstSatisfying_congr {α : Type} (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (xs : List α) (he : ∀ x, P x ↔ Q x) :
    firstSatisfying P xs = firstSatisfying Q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x
    · simp [firstSatisfying, h, (he x).mp h]
    · have hq : ¬ Q x := fun h' => h ((he x).mpr h')
      simp [firstSatisfying, h, hq, ih]

theorem clearColumnZ_cast {M : ι → ι → ℤ} {A : ι → ι → ℚ}
    {v : ι → ℤ} {w : ι → ℚ} {s : ℚ} {i j : ι}
    (hM : ∀ k l, (M k l : ℚ) = s * A k l)
    (hv : ∀ k, (v k : ℚ) = s * w k) (hp : A i j ≠ 0) (k : ι) :
    (clearColumnZ M i j v k : ℚ) =
      ((M i j : ℚ) * s) * (w k - A k j / A i j * w i) := by
  have hc : (M k j : ℚ) = (M i j : ℚ) * (A k j / A i j) := by
    rw [hM k j, hM i j, mul_assoc, mul_comm (A i j), div_mul_cancel₀ _ hp]
  rw [clearColumnZ, Int.cast_sub, Int.cast_mul, Int.cast_mul, hv k, hv i, hc]
  ring

theorem restoreZ_encodes {u : ι → ℤ} {a : ι → ℚ} {b : ℤ} {r s : ℚ}
    {j : ι} {z : ZAnswer ι} {x : ι → ℚ}
    (hu : ∀ k, (u k : ℚ) = s * a k) (hb : (b : ℚ) = s * r)
    (hs : s ≠ 0) (hj : a j ≠ 0) (hz : z.encodes x) :
    (restoreZ u b j z).encodes (x + ((r - vDot a x) / a j) • unitRow j) := by
  have huj : (u j : ℚ) ≠ 0 := by
    rw [hu j]
    exact mul_ne_zero hs hj
  have huj' : u j ≠ 0 := by exact_mod_cast huj
  have hsum : ((∑ k, u k * z.num k : ℤ) : ℚ) =
      s * (z.den : ℚ) * vDot a x := by
    rw [Int.cast_sum, vDot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Int.cast_mul, hu k, hz.2 k]
    ring
  have ht : (residualZ u b z : ℚ) =
      (u j : ℚ) * (z.den : ℚ) * ((r - vDot a x) / a j) := by
    rw [residualZ, Int.cast_sub, Int.cast_mul, hsum, hb, hu j]
    calc
      _ = s * (z.den : ℚ) * (r - vDot a x) := by ring
      _ = s * (z.den : ℚ) * (((r - vDot a x) / a j) * a j) := by
        rw [div_mul_cancel₀ _ hj]
      _ = _ := by ring
  refine ⟨mul_ne_zero huj' hz.1, ?_⟩
  intro k
  simp only [restoreZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitRow,
    Int.cast_add, Int.cast_mul, hz.2 k]
  by_cases hk : k = j
  · simp only [if_pos hk, ht]
    ring
  · simp only [if_neg hk, Int.cast_zero]
    ring

/-- The integer and rational executions agree even on singular or
inconsistent input systems. A nonzero common scaling of the input is
allowed at every recursive call. -/
theorem eliminateZ_encodes (cols rows : List ι) :
    ∀ (M : ι → ι → ℤ) (b : ι → ℤ) (A : ι → ι → ℚ) (r : ι → ℚ) (s : ℚ),
      s ≠ 0 → (∀ k l, (M k l : ℚ) = s * A k l) →
      (∀ k, (b k : ℚ) = s * r k) →
      (eliminateZ cols rows M b).encodes (eliminate cols rows A r) := by
  induction rows with
  | nil =>
    intro M b A r s _ _ _
    simp [eliminateZ, eliminate, ZAnswer.encodes, zeroAnswer]
  | cons i ks ih =>
    intro M b A r s hs hM hb
    have hselect : firstSatisfying (fun j => M i j ≠ 0) cols =
        firstSatisfying (fun j => A i j ≠ 0) cols := by
      apply firstSatisfying_congr
      intro j
      have he : (M i j : ℚ) ≠ 0 ↔ A i j ≠ 0 := by
        rw [hM i j, mul_ne_zero_iff]
        simp [hs]
      exact_mod_cast he
    rw [eliminateZ, eliminate, hselect]
    cases hp : firstSatisfying (fun j => A i j ≠ 0) cols with
    | none => exact ih M b A r s hs hM hb
    | some j =>
      have hpiv : A i j ≠ 0 :=
        firstSatisfying_sound (fun l => A i l ≠ 0) cols hp
      have hscale : (M i j : ℚ) * s ≠ 0 := by
        rw [hM i j]
        exact mul_ne_zero (mul_ne_zero hs hpiv) hs
      let A' : ι → ι → ℚ := fun k => A k - (A k j / A i j) • A i
      let r' : ι → ℚ := fun k => r k - A k j / A i j * r i
      have hA' (k l : ι) : (clearMatrixZ M i j k l : ℚ) =
          ((M i j : ℚ) * s) * A' k l := by
        change (clearColumnZ M i j (fun u => M u l) k : ℚ) =
          ((M i j : ℚ) * s) * (A k l - A k j / A i j * A i l)
        exact clearColumnZ_cast (w := fun u => A u l) hM (fun u => hM u l) hpiv k
      have hr' (k : ι) : (clearColumnZ M i j b k : ℚ) =
          ((M i j : ℚ) * s) * r' k :=
        clearColumnZ_cast hM hb hpiv k
      have hz := ih (clearMatrixZ M i j) (clearColumnZ M i j b)
        A' r' ((M i j : ℚ) * s) hscale hA' hr'
      exact restoreZ_encodes (hM i) (hb i) hs hpiv hz

/-! Bounds on all intermediate integer tables. The precision budget may
increase exponentially in the number of eliminated rows. The resulting
bit length is still singly exponential in the game dimension. -/

def SystemFits (H : ℤ) (M : ι → ι → ℤ) (b : ι → ℤ) : Prop :=
  (∀ k l, |M k l| ≤ H) ∧ ∀ k, |b k| ≤ H

def AnswerFits (H : ℤ) (z : ZAnswer ι) : Prop :=
  |z.den| ≤ H ∧ ∀ k, |z.num k| ≤ H

def tableHeight (B : ℤ) (k : ℕ) : ℤ := B ^ (8 ^ k)

/-- The bound covers the entire recursive computation, including the
matrices on the way down and the answer vectors on the way back up. -/
def TablesFit (cols : List ι) (H : ℤ) :
    List ι → (ι → ι → ℤ) → (ι → ℤ) → Prop
  | [], M, b => SystemFits H M b ∧ AnswerFits H (zeroAnswer ι)
  | i :: ks, M, b =>
    SystemFits H M b ∧ AnswerFits H (eliminateZ cols (i :: ks) M b) ∧
      match firstSatisfying (fun j => M i j ≠ 0) cols with
      | none => TablesFit cols H ks M b
      | some j => TablesFit cols H ks (clearMatrixZ M i j) (clearColumnZ M i j b)

theorem SystemFits.mono {B H : ℤ} {M : ι → ι → ℤ} {b : ι → ℤ}
    (h : SystemFits B M b) (hBH : B ≤ H) : SystemFits H M b :=
  ⟨fun i j => (h.1 i j).trans hBH, fun i => (h.2 i).trans hBH⟩

theorem AnswerFits.mono {B H : ℤ} {z : ZAnswer ι}
    (h : AnswerFits B z) (hBH : B ≤ H) : AnswerFits H z :=
  ⟨h.1.trans hBH, fun i => (h.2 i).trans hBH⟩

theorem int_product_bound {x y B R : ℤ} (hx : |x| ≤ B) (hy : |y| ≤ R) :
    |x * y| ≤ B * R := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem int_partial_sum_bound {α : Type} (S : Finset α) (v : α → ℤ)
    {B : ℤ} (hv : ∀ i, |v i| ≤ B) :
    |∑ i ∈ S, v i| ≤ (S.card : ℤ) * B := by
  calc
    _ ≤ ∑ i ∈ S, |v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum (fun i _ => hv i)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem clearColumnZ_bound {B : ℤ} (hB : 2 ≤ B)
    {M : ι → ι → ℤ} {v : ι → ℤ}
    (hM : ∀ k l, |M k l| ≤ B) (hv : ∀ k, |v k| ≤ B) (i j k : ι) :
    |clearColumnZ M i j v k| ≤ B ^ 3 := by
  rw [clearColumnZ, sub_eq_add_neg]
  calc
    _ ≤ |M i j * v k| + |-(M k j * v i)| := abs_add_le _ _
    _ ≤ B * B + B * B := by
      rw [abs_neg]
      exact add_le_add (int_product_bound (hM i j) (hv k))
        (int_product_bound (hM k j) (hv i))
    _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg B)]

theorem SystemFits.clear {B : ℤ} {M : ι → ι → ℤ} {b : ι → ℤ}
    (h : SystemFits B M b) (hB : 2 ≤ B) (i j : ι) :
    SystemFits (B ^ 3) (clearMatrixZ M i j) (clearColumnZ M i j b) := by
  constructor
  · intro k l
    exact clearColumnZ_bound hB h.1 (v := fun u => M u l) (fun u => h.1 u l) i j k
  · exact clearColumnZ_bound hB h.1 h.2 i j

theorem restoreZ_bound {B R : ℤ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hd : (Fintype.card ι : ℤ) + 2 ≤ B)
    {u : ι → ℤ} {b : ℤ} {z : ZAnswer ι}
    (hu : ∀ k, |u k| ≤ B) (hb : |b| ≤ B) (hz : AnswerFits R z) (j : ι) :
    AnswerFits (B * B * R) (restoreZ u b j z) := by
  have hBR := mul_nonneg hB hR
  have hdim : 0 ≤ (Fintype.card ι : ℤ) := by positivity
  have htotal := mul_le_mul_of_nonneg_right hd hBR
  have hcard := mul_nonneg hdim hBR
  have hsmall : B * R ≤ B * B * R := by
    linarith only [htotal, hcard, hBR]
  have hsum : |∑ k, u k * z.num k| ≤ (Fintype.card ι : ℤ) * (B * R) := by
    simpa only [Finset.card_univ] using
      int_partial_sum_bound Finset.univ (fun k => u k * z.num k)
        (fun k => int_product_bound (hu k) (hz.2 k))
  have ht : |residualZ u b z| ≤ B * R + (Fintype.card ι : ℤ) * (B * R) := by
    rw [residualZ, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (int_product_bound hb hz.1) hsum
  constructor
  · exact (int_product_bound (hu j) hz.1).trans hsmall
  · intro k
    have hk := int_product_bound (hu j) (hz.2 k)
    by_cases he : k = j
    · simp only [restoreZ, if_pos he]
      refine (abs_add_le _ _).trans ?_
      linarith only [hk, ht, htotal]
    · simp only [restoreZ, if_neg he, add_zero]
      exact hk.trans hsmall

theorem tableHeight_ge {B : ℤ} (hB : 1 ≤ B) (k : ℕ) : B ≤ tableHeight B k := by
  have hk : 1 ≤ (8 : ℕ) ^ k :=
    Nat.succ_le_of_lt (by positivity : 0 < (8 : ℕ) ^ k)
  simpa only [pow_one, tableHeight] using pow_le_pow_right₀ hB hk

theorem tableHeight_mono_step {B : ℤ} (hB : 1 ≤ B) (k : ℕ) :
    tableHeight B k ≤ tableHeight B (k + 1) := by
  unfold tableHeight
  exact pow_le_pow_right₀ hB (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))

theorem tableHeight_pivot {B : ℤ} (hB : 1 ≤ B) (k : ℕ) :
    tableHeight (B ^ 3) k ≤ tableHeight B (k + 1) ∧
    B * B * tableHeight (B ^ 3) k ≤ tableHeight B (k + 1) := by
  have hk : 0 < (8 : ℕ) ^ k := by positivity
  constructor
  · unfold tableHeight
    rw [← pow_mul, pow_succ (8 : ℕ) k]
    apply pow_le_pow_right₀ hB
    omega
  · unfold tableHeight
    rw [← pow_two, ← pow_mul, ← pow_add, pow_succ (8 : ℕ) k]
    apply pow_le_pow_right₀ hB
    omega

/-- A simultaneous induction bounds the answer at its own scale and
all recursive tables at any larger common scale H. -/
theorem eliminateZ_tables (cols rows : List ι) :
    ∀ (M : ι → ι → ℤ) (b : ι → ℤ) (B H : ℤ),
      (Fintype.card ι : ℤ) + 2 ≤ B → SystemFits B M b →
      tableHeight B rows.length ≤ H →
      AnswerFits (tableHeight B rows.length) (eliminateZ cols rows M b) ∧
      TablesFit cols H rows M b := by
  induction rows with
  | nil =>
    intro M b B H hd hsys hH
    have hdim : 0 ≤ (Fintype.card ι : ℤ) := by positivity
    have hB : 1 ≤ B := by linarith only [hd, hdim]
    have hB0 : 0 ≤ B := by linarith only [hB]
    have hBH : B ≤ H := by simpa [tableHeight] using hH
    have hz : AnswerFits B (zeroAnswer ι) := by
      simp [AnswerFits, zeroAnswer, hB, hB0]
    rw [TablesFit, eliminateZ]
    exact ⟨by simpa [tableHeight] using hz, hsys.mono hBH, hz.mono hBH⟩
  | cons i ks ih =>
    intro M b B H hd hsys hH
    have hdim : 0 ≤ (Fintype.card ι : ℤ) := by positivity
    have hB : 2 ≤ B := by linarith only [hd, hdim]
    have hB1 : 1 ≤ B := by linarith only [hB]
    have hB0 : 0 ≤ B := by linarith only [hB]
    have hcube : B ≤ B ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hB1 (show (1 : ℕ) ≤ 3 by decide)
    rw [List.length_cons] at hH ⊢
    have hBH := (tableHeight_ge hB1 (ks.length + 1)).trans hH
    rw [TablesFit, eliminateZ]
    cases hp : firstSatisfying (fun j => M i j ≠ 0) cols with
    | none =>
      have hle := tableHeight_mono_step hB1 ks.length
      obtain ⟨hz, hrun⟩ := ih M b B H hd hsys (hle.trans hH)
      exact ⟨hz.mono hle, hsys.mono hBH, hz.mono (hle.trans hH), hrun⟩
    | some j =>
      obtain ⟨hle, hback⟩ := tableHeight_pivot hB1 ks.length
      obtain ⟨hz, hrun⟩ := ih (clearMatrixZ M i j) (clearColumnZ M i j b)
        (B ^ 3) H (hd.trans hcube) (hsys.clear hB i j) (hle.trans hH)
      have hr0 : 0 ≤ tableHeight (B ^ 3) ks.length := by
        unfold tableHeight
        positivity
      have hrest := (restoreZ_bound hB0 hr0 hd (hsys.1 i) (hsys.2 i) hz j).mono hback
      exact ⟨hrest, hsys.mono hBH, hrest.mono hH, hrun⟩

end IntegerElimination

/-! Application of the integer execution to every complementary
selection, including selections that will fail the equilibrium test. -/

variable {n : ℕ}

def awardZ (b : Bool) : ℤ := if b then 2 else 1

theorem awardZ_cast (b : Bool) : (awardZ b : ℚ) = 1 + bit b := by
  cases b <;> norm_num [awardZ, bit]

def pickedZ (g : Game n) (f : Action n → Bool) (u j : Action n) : ℤ :=
  if f j then
    if u.1 then
      if j.1 then 0 else awardZ (g (j.2, u.2)).2
    else
      if j.1 then awardZ (g (u.2, j.2)).1 else 0
  else if j = u then 1 else 0

theorem pickedZ_cast (g : Game n) (f : Action n → Bool) (u j : Action n) :
    (pickedZ g f u j : ℚ) = pickedMatrix g f u j := by
  have hslack : ((if j = u then (1 : ℤ) else 0) : ℚ) =
      (if j = u then 1 else 0) := by
    by_cases he : j = u <;> simp [he]
  cases hf : f j with
  | false => simp [pickedZ, pickedMatrix, systemColumn, hf, hslack]
  | true =>
    cases hu : u.1 <;> cases hj : j.1 <;>
      simp [pickedZ, pickedMatrix, systemColumn, shiftedPay, hf, hu, hj, awardZ_cast]

theorem pickedZ_bound (g : Game n) (f : Action n → Bool) (u j : Action n) :
    |pickedZ g f u j| ≤ 2 := by
  have ha (b : Bool) : |awardZ b| ≤ 2 := by cases b <;> norm_num [awardZ]
  unfold pickedZ
  split
  · split <;> split <;> first
      | exact ha _
      | norm_num
  · split <;> norm_num

def solveSelectionZ (g : Game n) (f : Action n → Bool) : ZAnswer (Action n) :=
  eliminateZ (actionList n) (actionList n) (pickedZ g f) (fun _ => 1)

theorem solveSelectionZ_encodes (g : Game n) (f : Action n → Bool) :
    (solveSelectionZ g f).encodes (solveSelection g f) := by
  exact eliminateZ_encodes (actionList n) (actionList n)
    (pickedZ g f) (fun _ => 1) (pickedMatrix g f) (fun _ => 1) 1 one_ne_zero
    (fun i j => by simp [pickedZ_cast]) (fun i => by norm_num)

def workBits (n : ℕ) : ℕ := (n + n + 2) * 8 ^ (n + n)

theorem action_card (n : ℕ) : Fintype.card (Action n) = n + n := by
  simp [Action, Fintype.card_prod, two_mul]

theorem selection_initial_bound (n : ℕ) :
    (Fintype.card (Action n) : ℤ) + 2 ≤ (2 : ℤ) ^ (n + n + 2) := by
  rw [action_card]
  have h : n + n + 2 < 2 ^ (n + n + 2) := Nat.lt_two_pow_self
  exact_mod_cast h.le

/-- Every matrix entry, right-hand side, numerator and denominator in
one complete integer elimination is bounded by 2 raised to workBits n. -/
theorem solveSelectionZ_tables (g : Game n) (f : Action n → Bool) :
    AnswerFits ((2 : ℤ) ^ workBits n) (solveSelectionZ g f) ∧
    TablesFit (actionList n) ((2 : ℤ) ^ workBits n) (actionList n)
      (pickedZ g f) (fun _ => 1) := by
  let B : ℤ := 2 ^ (n + n + 2)
  have hd : (Fintype.card (Action n) : ℤ) + 2 ≤ B := selection_initial_bound n
  have hdim : 0 ≤ (Fintype.card (Action n) : ℤ) := by positivity
  have hB : 2 ≤ B := by linarith only [hd, hdim]
  have hs : SystemFits B (pickedZ g f) (fun _ => 1) := by
    constructor
    · exact fun i j => (pickedZ_bound g f i j).trans hB
    · intro i
      change |(1 : ℤ)| ≤ B
      rw [abs_one]
      linarith only [hB]
  have he : tableHeight B (actionList n).length = (2 : ℤ) ^ workBits n := by
    dsimp only [tableHeight, B, workBits]
    rw [actionList_length, pow_mul]
  rw [← he]
  exact eliminateZ_tables (actionList n) (actionList n) (pickedZ g f)
    (fun _ => 1) B _ hd hs le_rfl

/-- The bit budget, as opposed to the integer magnitudes it bounds,
is singly exponential in the original game size. -/
theorem workBits_exp (n : ℕ) (hn : 1 ≤ n) : workBits n ≤ 2 ^ (10 * n) := by
  calc
    workBits n ≤ 2 ^ (n + n + 2) * 8 ^ (n + n) :=
      Nat.mul_le_mul_right _
        (show n + n + 2 < 2 ^ (n + n + 2) from Nat.lt_two_pow_self).le
    _ = 2 ^ (n + n + 2 + 3 * (n + n)) := by
      rw [pow_add (2 : ℕ) (n + n + 2) (3 * (n + n)),
        pow_mul (2 : ℕ) 3 (n + n)] <;> norm_num
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      omega

/-! A signed integer representation of a candidate strategy. Its
normalization denominator is its total weight. The integer tests below
reject zero totals and handle either sign of a nonzero total. -/

abbrev Tickets (n : ℕ) := Fin n → ℤ

def ticketTotal (v : Tickets n) : ℤ := ∑ i, v i

def ticketMix (v : Tickets n) : Mix n :=
  fun i => (v i : ℚ) / (ticketTotal v : ℚ)

def ticketScore (v : Tickets n) (a : Fin n → Bool) : ℤ :=
  ∑ i, if a i then v i else 0

def ValidTickets (v : Tickets n) : Prop :=
  ticketTotal v ≠ 0 ∧ ∀ i, 0 ≤ v i * ticketTotal v

def TicketNash (g : Game n) (x y : Tickets n) : Prop :=
  ValidTickets x ∧ ValidTickets y ∧
  (∀ i, 0 < x i * ticketTotal x → ∀ k,
    ticketScore y (fun j => (g (k, j)).1) * ticketTotal y ≤
      ticketScore y (fun j => (g (i, j)).1) * ticketTotal y) ∧
  (∀ j, 0 < y j * ticketTotal y → ∀ l,
    ticketScore x (fun i => (g (i, l)).2) * ticketTotal x ≤
      ticketScore x (fun i => (g (i, j)).2) * ticketTotal x)

instance (g : Game n) (x y : Tickets n) : Decidable (TicketNash g x y) := by
  unfold TicketNash ValidTickets
  infer_instance

theorem ticketMix_scaled {v : Tickets n} {x : Mix n} {s : ℚ}
    (hs : s ≠ 0) (hv : ∀ i, (v i : ℚ) = s * x i) : ticketMix v = normalize x := by
  have ht : (ticketTotal v : ℚ) = s * mass x := by
    rw [ticketTotal, Int.cast_sum, mass, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hv i)
  funext i
  rw [ticketMix, hv i, ht, normalize, mul_div_mul_left _ _ hs]

theorem ticketMix_mul {v : Tickets n} (hd : ticketTotal v ≠ 0) (i : Fin n) :
    ticketMix v i * (ticketTotal v : ℚ) ^ 2 = ((v i * ticketTotal v : ℤ) : ℚ) := by
  have hd' : (ticketTotal v : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [ticketMix, pow_two, ← mul_assoc, div_mul_cancel₀ _ hd', Int.cast_mul]

theorem scaled_order {d a b : ℤ} {x y : ℚ} (hd : d ≠ 0)
    (hx : x * (d : ℚ) ^ 2 = (a : ℚ)) (hy : y * (d : ℚ) ^ 2 = (b : ℚ)) :
    x ≤ y ↔ a ≤ b := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hp : 0 < (d : ℚ) ^ 2 := sq_pos_of_ne_zero hd'
  constructor
  · intro h
    have he := mul_le_mul_of_nonneg_right h hp.le
    rw [hx, hy] at he
    exact_mod_cast he
  · intro h
    apply le_of_mul_le_mul_right _ hp
    rw [hx, hy]
    exact_mod_cast h

theorem ticketMix_pos_iff {v : Tickets n} (hd : ticketTotal v ≠ 0) (i : Fin n) :
    0 < ticketMix v i ↔ 0 < v i * ticketTotal v := by
  have he := scaled_order (y := 0) (b := 0) hd (ticketMix_mul hd i) (by simp)
  simpa only [not_le] using not_congr he

theorem ticketMix_valid_iff (v : Tickets n) :
    IsDistribution (ticketMix v) ↔ ValidTickets v := by
  constructor
  · intro hv
    have hd : ticketTotal v ≠ 0 := by
      intro he
      have ht := hv.2
      simp [ticketMix, he] at ht
    refine ⟨hd, ?_⟩
    intro i
    exact (scaled_order (x := 0) (a := 0) hd (by simp) (ticketMix_mul hd i)).mp (hv.1 i)
  · rintro ⟨hd, hv⟩
    constructor
    · intro i
      exact (scaled_order (x := 0) (a := 0) hd (by simp) (ticketMix_mul hd i)).mpr (hv i)
    · have hd' : (ticketTotal v : ℚ) ≠ 0 := by exact_mod_cast hd
      have ht : (∑ i, (v i : ℚ)) = (ticketTotal v : ℚ) := by
        rw [ticketTotal, Int.cast_sum]
      simp only [ticketMix, div_eq_mul_inv, ← Finset.sum_mul]
      rw [ht, mul_inv_cancel₀ hd']

theorem ticketScore_scaled {v : Tickets n} (hd : ticketTotal v ≠ 0)
    (a : Fin n → Bool) :
    (∑ i, bit (a i) * ticketMix v i) * (ticketTotal v : ℚ) ^ 2 =
      ((ticketScore v a * ticketTotal v : ℤ) : ℚ) := by
  rw [ticketScore, Finset.sum_mul, Finset.sum_mul, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ticketMix_mul hd i]
  cases h : a i <;> simp [bit]

/-- The fully integer verification test is equivalent to the original
rational best-reply predicate, with no assumption of feasibility. -/
theorem ticketNash_iff (g : Game n) (x y : Tickets n) :
    IsNash g (ticketMix x) (ticketMix y) ↔ TicketNash g x y := by
  rw [IsNash, TicketNash, ticketMix_valid_iff, ticketMix_valid_iff]
  by_cases hx : ValidTickets x
  · by_cases hy : ValidTickets y
    · have hr (k i : Fin n) : rowPayoff g (ticketMix y) k ≤ rowPayoff g (ticketMix y) i ↔
          ticketScore y (fun j => (g (k, j)).1) * ticketTotal y ≤
            ticketScore y (fun j => (g (i, j)).1) * ticketTotal y :=
        scaled_order hy.1 (ticketScore_scaled hy.1 (fun j => (g (k, j)).1))
          (ticketScore_scaled hy.1 (fun j => (g (i, j)).1))
      have hc (l j : Fin n) : colPayoff g (ticketMix x) l ≤ colPayoff g (ticketMix x) j ↔
          ticketScore x (fun i => (g (i, l)).2) * ticketTotal x ≤
            ticketScore x (fun i => (g (i, j)).2) * ticketTotal x :=
        scaled_order hx.1 (ticketScore_scaled hx.1 (fun i => (g (i, l)).2))
          (ticketScore_scaled hx.1 (fun i => (g (i, j)).2))
      simp only [ticketMix_pos_iff hx.1, ticketMix_pos_iff hy.1, hr, hc]
    · simp [hy]
  · simp [hx]

def selectionTickets (g : Game n) (f : Action n → Bool) : Tickets n × Tickets n :=
  let z := solveSelectionZ g f
  let v := fun a => if f a then z.num a else 0
  (fun i => v (false, i), fun j => v (true, j))

def decodeTickets (z : Tickets n × Tickets n) : Mix n × Mix n :=
  (ticketMix z.1, ticketMix z.2)

theorem selectionTickets_decode (g : Game n) (f : Action n → Bool) :
    decodeTickets (selectionTickets g f) = candidateProfile g f := by
  let z := solveSelectionZ g f
  let v : Action n → ℤ := fun a => if f a then z.num a else 0
  have hz : z.encodes (solveSelection g f) := solveSelectionZ_encodes g f
  have hd : (z.den : ℚ) ≠ 0 := by exact_mod_cast hz.1
  have hv (a : Action n) : (v a : ℚ) = (z.den : ℚ) * candidateActions g f a := by
    cases ha : f a with
    | false => simp [v, candidateActions, ha]
    | true => simpa [v, candidateActions, ha] using hz.2 a
  change (ticketMix (fun i => v (false, i)), ticketMix (fun j => v (true, j))) =
    (normalize (rowSide (candidateActions g f)), normalize (colSide (candidateActions g f)))
  exact Prod.ext (ticketMix_scaled hd (fun i => hv (false, i)))
    (ticketMix_scaled hd (fun j => hv (true, j)))

def ticketCandidates (g : Game n) : List (Tickets n × Tickets n) :=
  (boolAssignments (actionList n)).map (selectionTickets g)

theorem ticketCandidates_decode (g : Game n) :
    (ticketCandidates g).map decodeTickets = candidateList g := by
  unfold ticketCandidates candidateList
  rw [List.map_map]
  have he : decodeTickets ∘ selectionTickets g = candidateProfile g :=
    funext (fun f => selectionTickets_decode g f)
  rw [he]

theorem ticketCandidates_length (g : Game n) :
    (ticketCandidates g).length = 2 ^ (n + n) := by
  rw [ticketCandidates, List.length_map, boolAssignments_length, actionList_length]

theorem firstSatisfying_map {α β : Type} (P : α → Prop) (Q : β → Prop)
    [DecidablePred P] [DecidablePred Q] (f : α → β) (xs : List α)
    (he : ∀ x, P x ↔ Q (f x)) :
    (firstSatisfying P xs).map f = firstSatisfying Q (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x
    · simp [firstSatisfying, h, (he x).mp h]
    · have hq : ¬ Q (f x) := fun h' => h ((he x).mpr h')
      simp [firstSatisfying, h, hq, ih]

def ticketFallback (g : Game n) : Tickets n × Tickets n :=
  (firstSatisfying (fun z : Tickets n × Tickets n => TicketNash g z.1 z.2)
    (ticketCandidates g)).getD (0, 0)

/-- Replacing the rational fallback by the integer implementation
preserves its exact output, including the enumeration order. -/
theorem ticketFallback_decode (g : Game n) :
    decodeTickets (ticketFallback g) = exactFallback g := by
  have h := firstSatisfying_map
    (fun z : Tickets n × Tickets n => TicketNash g z.1 z.2)
    (fun z : Mix n × Mix n => IsNash g z.1 z.2)
    decodeTickets (ticketCandidates g) (fun z => (ticketNash_iff g z.1 z.2).symm)
  rw [ticketCandidates_decode] at h
  unfold ticketFallback exactFallback
  rw [← h]
  cases firstSatisfying (fun z : Tickets n × Tickets n => TicketNash g z.1 z.2)
      (ticketCandidates g) with
  | some z => rfl
  | none =>
    have hz : ticketMix (0 : Tickets n) = 0 := by
      funext i
      simp [ticketMix]
    change (ticketMix (0 : Tickets n), ticketMix (0 : Tickets n)) = (0, 0)
    rw [hz]

theorem ticketFallback_correct (g : Game n) (hn : 1 ≤ n) :
    TicketNash g (ticketFallback g).1 (ticketFallback g).2 := by
  apply (ticketNash_iff g _ _).mp
  change IsNash g (decodeTickets (ticketFallback g)).1 (decodeTickets (ticketFallback g)).2
  rw [ticketFallback_decode]
  exact exactFallback_correct g hn

/-! Size bounds for the integer verification computations. An arbitrary
partial sum is covered, so the result is independent of traversal order. -/

def TicketsFit (H : ℤ) (x : Tickets n) : Prop := ∀ i, |x i| ≤ H

theorem selectionTickets_fit (g : Game n) (f : Action n → Bool) :
    TicketsFit ((2 : ℤ) ^ workBits n) (selectionTickets g f).1 ∧
    TicketsFit ((2 : ℤ) ^ workBits n) (selectionTickets g f).2 := by
  have hz := (solveSelectionZ_tables g f).1
  have hv (a : Action n) :
      |if f a then (solveSelectionZ g f).num a else 0| ≤ (2 : ℤ) ^ workBits n := by
    cases ha : f a with
    | false => simp
    | true => simpa using hz.2 a
  exact ⟨fun i => hv (false, i), fun j => hv (true, j)⟩

theorem ticketCandidates_fit (g : Game n) (z : Tickets n × Tickets n)
    (hz : z ∈ ticketCandidates g) :
    TicketsFit ((2 : ℤ) ^ workBits n) z.1 ∧ TicketsFit ((2 : ℤ) ^ workBits n) z.2 := by
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hz
  exact selectionTickets_fit g f

theorem ticket_partial_sum_bound {x : Tickets n} {H : ℤ} (hx : TicketsFit H x)
    (hH : 0 ≤ H) (hn : (n : ℤ) ≤ H) (S : Finset (Fin n)) :
    |∑ i ∈ S, x i| ≤ H ^ 2 := by
  have hc : S.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have hc' : (S.card : ℤ) ≤ (n : ℤ) := by exact_mod_cast hc
  calc
    _ ≤ (S.card : ℤ) * H := int_partial_sum_bound S x hx
    _ ≤ H * H := mul_le_mul_of_nonneg_right (hc'.trans hn) hH
    _ = _ := (pow_two H).symm

theorem ticket_verification_bounds {x : Tickets n} {H : ℤ} (hx : TicketsFit H x)
    (hH : 1 ≤ H) (hn : (n : ℤ) ≤ H) :
    |ticketTotal x| ≤ H ^ 2 ∧
    (∀ a, |ticketScore x a| ≤ H ^ 2) ∧
    (∀ i, |x i * ticketTotal x| ≤ H ^ 4) ∧
    ∀ a, |ticketScore x a * ticketTotal x| ≤ H ^ 4 := by
  have hH0 : 0 ≤ H := by linarith only [hH]
  have ht : |ticketTotal x| ≤ H ^ 2 := ticket_partial_sum_bound hx hH0 hn Finset.univ
  have hs (a : Fin n → Bool) : |ticketScore x a| ≤ H ^ 2 := by
    have hsel : TicketsFit H (fun i => if a i then x i else 0) := by
      intro i
      cases ha : a i <;> simp [ha, hH0, hx i]
    exact ticket_partial_sum_bound hsel hH0 hn Finset.univ
  have hle : H ≤ H ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hH (show (1 : ℕ) ≤ 2 by decide)
  refine ⟨ht, hs, ?_, ?_⟩
  · intro i
    calc
      _ ≤ H ^ 2 * H ^ 2 := int_product_bound ((hx i).trans hle) ht
      _ = _ := by ring
  · intro a
    calc
      _ ≤ H ^ 2 * H ^ 2 := int_product_bound (hs a) ht
      _ = _ := by ring

theorem workMagnitude_dimension (n : ℕ) :
    1 ≤ (2 : ℤ) ^ workBits n ∧ (n : ℤ) ≤ (2 : ℤ) ^ workBits n := by
  have hdim := selection_initial_bound n
  rw [action_card, Nat.cast_add] at hdim
  have h0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
  have hpow : (2 : ℤ) ^ (n + n + 2) ≤ (2 : ℤ) ^ workBits n := by
    apply pow_le_pow_right₀ (by norm_num)
    unfold workBits
    have h : 1 ≤ (8 : ℕ) ^ (n + n) :=
      Nat.succ_le_of_lt (by positivity : 0 < (8 : ℕ) ^ (n + n))
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n + n + 2) h
  constructor <;> linarith only [hdim, h0, hpow]

/-- The products appearing in the support and payoff comparisons use
at most four times the elimination bit budget, up to a sign bit. -/
theorem candidate_check_bit_bound (g : Game n) (z : Tickets n × Tickets n)
    (hz : z ∈ ticketCandidates g) :
    ∀ x : Tickets n, x = z.1 ∨ x = z.2 →
      (∀ i, |x i * ticketTotal x| ≤ (2 : ℤ) ^ (workBits n * 4)) ∧
      ∀ a, |ticketScore x a * ticketTotal x| ≤ (2 : ℤ) ^ (workBits n * 4) := by
  obtain ⟨hx, hy⟩ := ticketCandidates_fit g z hz
  obtain ⟨hH, hn⟩ := workMagnitude_dimension n
  intro x h
  have hfit : TicketsFit ((2 : ℤ) ^ workBits n) x := by
    rcases h with h | h
    · rw [h]
      exact hx
    · rw [h]
      exact hy
  obtain ⟨_, _, hsupport, hscore⟩ := ticket_verification_bounds hfit hH hn
  rw [pow_mul]
  exact ⟨hsupport, hscore⟩

theorem verification_bits_exp (n : ℕ) (hn : 1 ≤ n) :
    workBits n * 4 ≤ 2 ^ (12 * n) := by
  calc
    _ ≤ 2 ^ (10 * n) * 4 := Nat.mul_le_mul_right _ (workBits_exp n hn)
    _ = 2 ^ (10 * n + 2) := by rw [pow_add] <;> norm_num
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      omega

end FE214



namespace FE214

/-! Materialized elimination and its operation counts.

The counters here distinguish scalar operations from bit operations.
A table is an actual list of entries. A lookup visits successive entries,
and each new elimination matrix is constructed in full before recursion.
The peak counter includes the operands and result of each integer operation.
The counters are instrumentation and need not be stored by the algorithm.
-/

structure Work (α : Type) where
  out : α
  steps : ℕ
  peak : ℤ

namespace Work

variable {α β : Type}

def finish (x : α) : Work α := ⟨x, 1, 0⟩

def word (x : ℤ) : Work ℤ := ⟨x, 1, |x|⟩

def arith (op : ℤ → ℤ → ℤ) (x y : ℤ) : Work ℤ :=
  ⟨op x y, 1, max (max |x| |y|) |op x y|⟩

def bind (w : Work α) (f : α → Work β) : Work β :=
  let v := f w.out
  ⟨v.out, w.steps + v.steps, max w.peak v.peak⟩

def visit (w : Work α) : Work α := ⟨w.out, w.steps + 1, w.peak⟩

structure Spec (w : Work α) (K : ℤ) (t : ℕ) (x : α) : Prop where
  result : w.out = x
  time : w.steps ≤ t
  bound : w.peak ≤ K

variable {K : ℤ} {t u : ℕ} {w : Work α} {x : α}

theorem finish_ok (hK : 0 ≤ K) (x : α) : (finish x).Spec K 1 x :=
  ⟨rfl, le_rfl, hK⟩

theorem word_ok {a : ℤ} (ha : |a| ≤ K) : (word a).Spec K 1 a :=
  ⟨rfl, le_rfl, ha⟩

theorem Spec.relax (h : w.Spec K t x) (ht : t ≤ u) : w.Spec K u x :=
  ⟨h.result, h.time.trans ht, h.bound⟩

theorem Spec.raise {K' : ℤ} (h : w.Spec K t x) (hk : K ≤ K') :
    w.Spec K' t x := ⟨h.result, h.time, h.bound.trans hk⟩

theorem Spec.visit (h : w.Spec K t x) : w.visit.Spec K (t + 1) x :=
  ⟨h.result, Nat.add_le_add_right h.time 1, h.bound⟩

theorem Spec.chain {f : α → Work β} {y : β}
    (hw : w.Spec K t x) (hf : (f x).Spec K u y) :
    (w.bind f).Spec K (t + u) y := by
  obtain ⟨he, ht, hk⟩ := hw
  subst x
  exact ⟨hf.result, Nat.add_le_add ht hf.time, max_le hk hf.bound⟩

theorem arith_ok (op : ℤ → ℤ → ℤ) {a b : ℤ}
    (ha : |a| ≤ K) (hb : |b| ≤ K) (hc : |op a b| ≤ K) :
    (arith op a b).Spec K 1 (op a b) :=
  ⟨rfl, le_rfl, max_le (max_le ha hb) hc⟩

theorem add_ok {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (h : A + B ≤ K) : (arith (· + ·) a b).Spec K 1 (a + b) := by
  have hA := (abs_nonneg a).trans ha
  have hB := (abs_nonneg b).trans hb
  exact arith_ok _ (ha.trans (by linarith only [hB, h]))
    (hb.trans (by linarith only [hA, h]))
    ((abs_add_le a b).trans ((add_le_add ha hb).trans h))

theorem sub_ok {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (h : A + B ≤ K) : (arith (· - ·) a b).Spec K 1 (a - b) := by
  have hA := (abs_nonneg a).trans ha
  have hB := (abs_nonneg b).trans hb
  have hc : |a - b| ≤ K := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add ha hb).trans h
  exact arith_ok _ (ha.trans (by linarith only [hB, h]))
    (hb.trans (by linarith only [hA, h])) hc

/-- One visit per list constructor in addition to the element computation. -/
def blockCost (l t : ℕ) : ℕ := l * (t + 1) + 1

theorem blockCost_zero (t : ℕ) : blockCost 0 t = 1 := by
  simp [blockCost]

theorem blockCost_succ (l t : ℕ) :
    blockCost (l + 1) t = t + (blockCost l t + 1) := by
  unfold blockCost
  ring

end Work

abbrev Table (α β : Type) := List (α × β)

def material {α β : Type} (keys : List α) (f : α → β) : Table α β :=
  keys.map (fun i => (i, f i))

theorem material_length {α β : Type} (keys : List α) (f : α → β) :
    (material keys f).length = keys.length := by
  simp [material]

/-! The loading function specifies how a single stored value is read.
Integer loads instrument the magnitude of the value. Boolean and label
loads use a single visit. -/

def readTable {α β : Type} [DecidableEq α] (load : β → Work β)
    (fallback : β) (key : α) : Table α β → Work β
  | [] => load fallback
  | (i, x) :: xs => if key = i then load x else (readTable load fallback key xs).visit

theorem readTable_ok {α β : Type} [DecidableEq α]
    (load : β → Work β) (fallback : β) (f : α → β)
    {keys : List α} {key : α} {K : ℤ} (hk : key ∈ keys)
    (hl : (load (f key)).Spec K 1 (f key)) :
    (readTable load fallback key (material keys f)).Spec K (keys.length + 1) (f key) := by
  induction keys with
  | nil => simp at hk
  | cons i xs ih =>
    change (readTable load fallback key ((i, f i) :: material xs f)).Spec K
      (xs.length + 1 + 1) (f key)
    rw [readTable]
    by_cases he : key = i
    · subst i
      rw [if_pos rfl]
      exact hl.relax (by omega)
    · rw [if_neg he]
      exact (ih ((List.mem_cons.mp hk).resolve_left he)).visit

def buildTable {α β : Type} (f : α → Work β) : List α → Work (Table α β)
  | [] => Work.finish []
  | i :: xs => (f i).bind fun a =>
      (buildTable f xs).bind fun t => Work.finish ((i, a) :: t)

theorem buildTable_ok {α β : Type} {K : ℤ} {u : ℕ}
    (keys : List α) (f : α → Work β) (v : α → β)
    (hK : 0 ≤ K) (hf : ∀ i, (f i).Spec K u (v i)) :
    (buildTable f keys).Spec K (Work.blockCost keys.length u) (material keys v) := by
  induction keys with
  | nil =>
    rw [List.length_nil, Work.blockCost_zero, buildTable]
    exact Work.finish_ok hK _
  | cons i xs ih =>
    rw [List.length_cons, Work.blockCost_succ, buildTable]
    refine Work.Spec.chain (hf i) ?_
    refine Work.Spec.chain ih ?_
    exact Work.finish_ok hK _

/-! Summing a list of integer computations explicitly charges every
addition and bounds each addition's operands. -/

def sumWork {α : Type} (f : α → Work ℤ) : List α → Work ℤ
  | [] => Work.word 0
  | i :: xs => (f i).bind fun a =>
      (sumWork f xs).bind fun b => Work.arith (· + ·) a b

theorem int_list_sum_bound {α : Type} (xs : List α) (v : α → ℤ)
    {B : ℤ} (hv : ∀ i, |v i| ≤ B) :
    |(xs.map v).sum| ≤ (xs.length : ℤ) * B := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    calc
      _ ≤ |v i| + |(xs.map v).sum| := abs_add_le _ _
      _ ≤ B + (xs.length : ℤ) * B := add_le_add (hv i) ih
      _ = _ := by ring

theorem sumWork_ok {α : Type} {K B : ℤ} {u : ℕ}
    (xs : List α) (f : α → Work ℤ) (v : α → ℤ)
    (hB : 0 ≤ B) (hv : ∀ i, |v i| ≤ B)
    (hf : ∀ i, (f i).Spec K u (v i))
    (hroom : ((xs.length : ℤ) + 1) * B ≤ K) :
    (sumWork f xs).Spec K (Work.blockCost xs.length u) (xs.map v).sum := by
  induction xs with
  | nil =>
    rw [List.length_nil, Work.blockCost_zero, sumWork, List.map_nil, List.sum_nil]
    apply Work.word_ok
    rw [abs_zero]
    exact le_trans (by positivity) hroom
  | cons i xs ih =>
    rw [List.length_cons, Nat.cast_succ] at hroom
    have hsmall : ((xs.length : ℤ) + 1) * B ≤ K := by
      linarith only [hB, hroom]
    rw [List.length_cons, Work.blockCost_succ, sumWork, List.map_cons, List.sum_cons]
    refine Work.Spec.chain (hf i) ?_
    refine Work.Spec.chain (ih hsmall) ?_
    exact Work.add_ok (hv i) (int_list_sum_bound xs v hv)
      (by linarith only [hsmall])

/-! Common space for temporary values. In particular the residual, which
is absent from the saved answer table, is accounted for separately. -/

structure ArithmeticRoom (d : ℕ) (H K : ℤ) : Prop where
  lower : 2 ≤ H
  enough : ((d : ℤ) + 2) * (H * H) ≤ K

namespace ArithmeticRoom

variable {d : ℕ} {H K : ℤ} (r : ArithmeticRoom d H K)

theorem square_twice (r : ArithmeticRoom d H K) : H * H + H * H ≤ K := by
  have h := mul_nonneg (show (0 : ℤ) ≤ (d : ℤ) by positivity) (mul_self_nonneg H)
  linarith only [h, r.enough]

theorem square_le (r : ArithmeticRoom d H K) : H * H ≤ K := by
  linarith only [r.square_twice, mul_self_nonneg H]

theorem height_le (r : ArithmeticRoom d H K) : H ≤ K := by
  have h : H ≤ H * H := by
    nlinarith only [r.lower, sq_nonneg (H - 1)]
  exact h.trans r.square_le

theorem zero_le (r : ArithmeticRoom d H K) : 0 ≤ K := by
  linarith only [r.lower, r.height_le]

theorem residual_room (r : ArithmeticRoom d H K) :
    ((d : ℤ) + 1) * (H * H) ≤ K := by
  linarith only [r.enough, mul_self_nonneg H]

theorem multiply (r : ArithmeticRoom d H K) {a b : ℤ}
    (ha : |a| ≤ H) (hb : |b| ≤ H) :
    (Work.arith (· * ·) a b).Spec K 1 (a * b) :=
  Work.arith_ok _ (ha.trans r.height_le) (hb.trans r.height_le)
    ((int_product_bound ha hb).trans r.square_le)

end ArithmeticRoom

section PackedTables

variable {ι : Type}

/-- A `none` column stores the right-hand side. In an answer vector the
`none` position stores the shared denominator. -/
abbrev MatrixKey (ι : Type) := ι × Option ι
abbrev MatrixStore (ι : Type) := Table (MatrixKey ι) ℤ
abbrev AnswerStore (ι : Type) := Table (Option ι) ℤ

def answerKeys (xs : List ι) : List (Option ι) := none :: xs.map some

def matrixKeys (xs : List ι) : List (MatrixKey ι) :=
  xs.flatMap fun i => (answerKeys xs).map fun j => (i, j)

theorem answerKeys_length (xs : List ι) : (answerKeys xs).length = xs.length + 1 := by
  simp [answerKeys]

theorem matrixKeys_length (xs : List ι) :
    (matrixKeys xs).length = xs.length * (xs.length + 1) := by
  have h (ys : List ι) :
      (ys.flatMap fun i => (answerKeys xs).map fun j => (i, j)).length =
        ys.length * (xs.length + 1) := by
    induction ys with
    | nil => simp
    | cons i ys ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map,
        answerKeys_length, ih, List.length_cons]
      ring
  exact h xs

theorem mem_answerKeys {xs : List ι} (hx : ∀ i, i ∈ xs) (j : Option ι) :
    j ∈ answerKeys xs := by
  cases j with
  | none => exact List.mem_cons.mpr (Or.inl rfl)
  | some i => exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨i, hx i, rfl⟩))

theorem mem_matrixKeys {xs : List ι} (hx : ∀ i, i ∈ xs) (k : MatrixKey ι) :
    k ∈ matrixKeys xs := by
  exact List.mem_flatMap.mpr ⟨k.1, hx _, List.mem_map.mpr
    ⟨k.2, mem_answerKeys hx k.2, rfl⟩⟩

def systemAt (M : ι → ι → ℤ) (b : ι → ℤ) (k : MatrixKey ι) : ℤ :=
  match k.2 with
  | none => b k.1
  | some j => M k.1 j

def answerAt (z : ZAnswer ι) : Option ι → ℤ
  | none => z.den
  | some j => z.num j

def storeSystem (xs : List ι) (M : ι → ι → ℤ) (b : ι → ℤ) : MatrixStore ι :=
  material (matrixKeys xs) (systemAt M b)

def storeAnswer (xs : List ι) (z : ZAnswer ι) : AnswerStore ι :=
  material (answerKeys xs) (answerAt z)

theorem SystemFits.entry {H : ℤ} {M : ι → ι → ℤ} {b : ι → ℤ}
    (h : SystemFits H M b) (k : MatrixKey ι) : |systemAt M b k| ≤ H := by
  rcases k with ⟨i, j⟩
  cases j with
  | none => exact h.2 i
  | some j => exact h.1 i j

theorem AnswerFits.entry {H : ℤ} {z : ZAnswer ι}
    (h : AnswerFits H z) (j : Option ι) : |answerAt z j| ≤ H := by
  cases j with
  | none => exact h.1
  | some i => exact h.2 i

/-- A single upper bound for either a matrix scan or an answer scan. -/
def probeCost (d : ℕ) : ℕ := d * (d + 1) + (d + 1) + 1

variable [DecidableEq ι]

def readInt {α : Type} [DecidableEq α] (T : Table α ℤ) (i : α) : Work ℤ :=
  readTable Work.word 0 i T

variable {xs : List ι} {H K : ℤ}

theorem readSystem_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    {M : ι → ι → ℤ} {b : ι → ℤ} (h : SystemFits H M b) (k : MatrixKey ι) :
    (readInt (storeSystem xs M b) k).Spec K (probeCost xs.length) (systemAt M b k) := by
  have hs := readTable_ok Work.word 0 (systemAt M b) (mem_matrixKeys hx k)
    (Work.word_ok ((h.entry k).trans r.height_le))
  apply hs.relax
  rw [matrixKeys_length]
  unfold probeCost
  omega

theorem readAnswer_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    {z : ZAnswer ι} (h : AnswerFits H z) (k : Option ι) :
    (readInt (storeAnswer xs z) k).Spec K (probeCost xs.length) (answerAt z k) := by
  have hs := readTable_ok Work.word 0 (answerAt z) (mem_answerKeys hx k)
    (Work.word_ok ((h.entry k).trans r.height_le))
  apply hs.relax
  rw [answerKeys_length]
  unfold probeCost
  omega

/-! Pivot search over a materialized row. -/

def seekPivot (T : MatrixStore ι) (i : ι) : List ι → Work (Option ι)
  | [] => Work.finish none
  | j :: js => (readInt T (i, some j)).bind fun a =>
      if a ≠ 0 then Work.finish (some j) else (seekPivot T i js).visit

theorem seekPivot_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    {M : ι → ι → ℤ} {b : ι → ℤ} (h : SystemFits H M b) (i : ι) (js : List ι) :
    (seekPivot (storeSystem xs M b) i js).Spec K
      (Work.blockCost js.length (probeCost xs.length))
      (firstSatisfying (fun j => M i j ≠ 0) js) := by
  induction js with
  | nil =>
    rw [List.length_nil, Work.blockCost_zero, seekPivot, firstSatisfying]
    exact Work.finish_ok r.zero_le _
  | cons j js ih =>
    rw [List.length_cons, Work.blockCost_succ, seekPivot, firstSatisfying]
    refine Work.Spec.chain (readSystem_ok r hx h (i, some j)) ?_
    change (if M i j ≠ 0 then Work.finish (some j) else
        (seekPivot (storeSystem xs M b) i js).visit).Spec K
      (Work.blockCost js.length (probeCost xs.length) + 1)
      (if M i j ≠ 0 then some j else firstSatisfying (fun l => M i l ≠ 0) js)
    by_cases hj : M i j ≠ 0
    · rw [if_pos hj, if_pos hj]
      exact (Work.finish_ok r.zero_le (some j)).relax
        (Nat.succ_le_succ (Nat.zero_le _))
    · rw [if_neg hj, if_neg hj]
      exact ih.visit

/-! Forward elimination. Each matrix cell uses four scans, two products
and one subtraction. This includes the right-hand-side cells. -/

def clearEntryWork (T : MatrixStore ι) (i j : ι) (k : MatrixKey ι) : Work ℤ :=
  (readInt T (i, some j)).bind fun a =>
  (readInt T k).bind fun b =>
  (readInt T (k.1, some j)).bind fun c =>
  (readInt T (i, k.2)).bind fun e =>
  (Work.arith (· * ·) a b).bind fun p =>
  (Work.arith (· * ·) c e).bind fun q =>
  Work.arith (· - ·) p q

def clearEntryCost (d : ℕ) : ℕ :=
  probeCost d + (probeCost d + (probeCost d + (probeCost d + (1 + (1 + 1)))))

def clearStoreWork (xs : List ι) (T : MatrixStore ι) (i j : ι) : Work (MatrixStore ι) :=
  buildTable (clearEntryWork T i j) (matrixKeys xs)

def clearStoreCost (d : ℕ) : ℕ := Work.blockCost (d * (d + 1)) (clearEntryCost d)

theorem systemAt_clear (M : ι → ι → ℤ) (b : ι → ℤ) (i j : ι) (k : MatrixKey ι) :
    systemAt (clearMatrixZ M i j) (clearColumnZ M i j b) k =
      M i j * systemAt M b k - M k.1 j * systemAt M b (i, k.2) := by
  rcases k with ⟨u, v⟩
  cases v <;> rfl

theorem clearEntryWork_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    {M : ι → ι → ℤ} {b : ι → ℤ} (h : SystemFits H M b)
    (i j : ι) (k : MatrixKey ι) :
    (clearEntryWork (storeSystem xs M b) i j k).Spec K (clearEntryCost xs.length)
      (systemAt (clearMatrixZ M i j) (clearColumnZ M i j b) k) := by
  rw [systemAt_clear]
  unfold clearEntryWork clearEntryCost
  refine Work.Spec.chain (readSystem_ok r hx h (i, some j)) ?_
  refine Work.Spec.chain (readSystem_ok r hx h k) ?_
  refine Work.Spec.chain (readSystem_ok r hx h (k.1, some j)) ?_
  refine Work.Spec.chain (readSystem_ok r hx h (i, k.2)) ?_
  refine Work.Spec.chain (r.multiply (h.1 i j) (h.entry k)) ?_
  refine Work.Spec.chain (r.multiply (h.1 k.1 j) (h.entry (i, k.2))) ?_
  exact Work.sub_ok (int_product_bound (h.1 i j) (h.entry k))
    (int_product_bound (h.1 k.1 j) (h.entry (i, k.2))) r.square_twice

theorem clearStoreWork_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    {M : ι → ι → ℤ} {b : ι → ℤ} (h : SystemFits H M b) (i j : ι) :
    (clearStoreWork xs (storeSystem xs M b) i j).Spec K (clearStoreCost xs.length)
      (storeSystem xs (clearMatrixZ M i j) (clearColumnZ M i j b)) := by
  have ht := buildTable_ok (matrixKeys xs)
    (clearEntryWork (storeSystem xs M b) i j)
    (systemAt (clearMatrixZ M i j) (clearColumnZ M i j b)) r.zero_le
    (clearEntryWork_ok r hx h i j)
  rw [matrixKeys_length] at ht
  exact ht

/-! Back substitution. The common residual is computed once and then
used while the entire restored vector is written. -/

def dotEntryWork (T : MatrixStore ι) (Z : AnswerStore ι) (i j : ι) : Work ℤ :=
  (readInt T (i, some j)).bind fun a =>
  (readInt Z (some j)).bind fun b =>
  Work.arith (· * ·) a b

def dotEntryCost (d : ℕ) : ℕ := probeCost d + (probeCost d + 1)

def dotStoreWork (xs : List ι) (T : MatrixStore ι) (Z : AnswerStore ι) (i : ι) : Work ℤ :=
  sumWork (dotEntryWork T Z i) xs

def dotStoreCost (d : ℕ) : ℕ := Work.blockCost d (dotEntryCost d)

theorem dotEntryWork_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    {M : ι → ι → ℤ} {b : ι → ℤ} {z : ZAnswer ι}
    (h : SystemFits H M b) (hz : AnswerFits H z) (i j : ι) :
    (dotEntryWork (storeSystem xs M b) (storeAnswer xs z) i j).Spec K
      (dotEntryCost xs.length) (M i j * z.num j) := by
  unfold dotEntryWork dotEntryCost
  refine Work.Spec.chain (readSystem_ok r hx h (i, some j)) ?_
  refine Work.Spec.chain (readAnswer_ok r hx hz (some j)) ?_
  exact r.multiply (h.1 i j) (hz.2 j)

def restoreEntryWork (Z : AnswerStore ι) (j : ι) (a t : ℤ) (k : Option ι) : Work ℤ :=
  (readInt Z k).bind fun x =>
  (Work.arith (· * ·) a x).bind fun y =>
  Work.arith (· + ·) y (if k = some j then t else 0)

def restoreEntryCost (d : ℕ) : ℕ := probeCost d + (1 + 1)

def restoreStoreWork (xs : List ι) (T : MatrixStore ι) (Z : AnswerStore ι)
    (i j : ι) : Work (AnswerStore ι) :=
  (readInt T (i, some j)).bind fun a =>
  (readInt T (i, none)).bind fun b =>
  (readInt Z none).bind fun den =>
  (Work.arith (· * ·) b den).bind fun q =>
  (dotStoreWork xs T Z i).bind fun s =>
  (Work.arith (· - ·) q s).bind fun t =>
  buildTable (restoreEntryWork Z j a t) (answerKeys xs)

def restoreStoreCost (d : ℕ) : ℕ :=
  probeCost d + (probeCost d + (probeCost d +
    (1 + (dotStoreCost d + (1 + Work.blockCost (d + 1) (restoreEntryCost d))))))

variable [Fintype ι]

/-- The traversal order must compute the ordinary finite sum. -/
def SumOrder (xs : List ι) : Prop :=
  ∀ v : ι → ℤ, (xs.map v).sum = ∑ i, v i

theorem dotStoreWork_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    (ho : SumOrder xs) {M : ι → ι → ℤ} {b : ι → ℤ} {z : ZAnswer ι}
    (h : SystemFits H M b) (hz : AnswerFits H z) (i : ι) :
    (dotStoreWork xs (storeSystem xs M b) (storeAnswer xs z) i).Spec K
      (dotStoreCost xs.length) (∑ j, M i j * z.num j) := by
  have ht := sumWork_ok xs (dotEntryWork (storeSystem xs M b) (storeAnswer xs z) i)
    (fun j => M i j * z.num j) (mul_self_nonneg H)
    (fun j => int_product_bound (h.1 i j) (hz.2 j))
    (dotEntryWork_ok r hx h hz i) r.residual_room
  rw [ho (fun j => M i j * z.num j)] at ht
  exact ht

theorem dotStore_bound (ho : SumOrder xs) {M : ι → ι → ℤ} {b : ι → ℤ}
    {z : ZAnswer ι} (h : SystemFits H M b) (hz : AnswerFits H z) (i : ι) :
    |∑ j, M i j * z.num j| ≤ (xs.length : ℤ) * (H * H) := by
  rw [← ho (fun j => M i j * z.num j)]
  exact int_list_sum_bound xs _ (fun j => int_product_bound (h.1 i j) (hz.2 j))

theorem residualStore_bound (ho : SumOrder xs) {M : ι → ι → ℤ} {b : ι → ℤ}
    {z : ZAnswer ι} (h : SystemFits H M b) (hz : AnswerFits H z) (i : ι) :
    |residualZ (M i) (b i) z| ≤ ((xs.length : ℤ) + 1) * (H * H) := by
  rw [residualZ, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have hp := int_product_bound (h.2 i) hz.1
  have hd := dotStore_bound ho h hz i
  linarith only [hp, hd]

theorem answerAt_restore (u : ι → ℤ) (b : ℤ) (j : ι) (z : ZAnswer ι) (k : Option ι) :
    answerAt (restoreZ u b j z) k = u j * answerAt z k +
      if k = some j then residualZ u b z else 0 := by
  cases k <;> simp [answerAt, restoreZ]

theorem restoreEntryWork_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    (ho : SumOrder xs) {M : ι → ι → ℤ} {b : ι → ℤ} {z : ZAnswer ι}
    (h : SystemFits H M b) (hz : AnswerFits H z) (i j : ι) (k : Option ι) :
    (restoreEntryWork (storeAnswer xs z) j (M i j) (residualZ (M i) (b i) z) k).Spec K
      (restoreEntryCost xs.length) (answerAt (restoreZ (M i) (b i) j z) k) := by
  have ht : |if k = some j then residualZ (M i) (b i) z else 0| ≤
      ((xs.length : ℤ) + 1) * (H * H) := by
    by_cases he : k = some j
    · rw [if_pos he]
      exact residualStore_bound ho h hz i
    · rw [if_neg he, abs_zero]
      exact mul_nonneg (by positivity) (mul_self_nonneg H)
  rw [answerAt_restore]
  unfold restoreEntryWork restoreEntryCost
  refine Work.Spec.chain (readAnswer_ok r hx hz k) ?_
  refine Work.Spec.chain (r.multiply (h.1 i j) (hz.entry k)) ?_
  exact Work.add_ok (int_product_bound (h.1 i j) (hz.entry k)) ht
    (by linarith only [r.enough])

theorem restoreStoreWork_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    (ho : SumOrder xs) {M : ι → ι → ℤ} {b : ι → ℤ} {z : ZAnswer ι}
    (h : SystemFits H M b) (hz : AnswerFits H z) (i j : ι) :
    (restoreStoreWork xs (storeSystem xs M b) (storeAnswer xs z) i j).Spec K
      (restoreStoreCost xs.length) (storeAnswer xs (restoreZ (M i) (b i) j z)) := by
  have hp := int_product_bound (h.2 i) hz.1
  have hd := dotStore_bound ho h hz i
  have hsub : H * H + (xs.length : ℤ) * (H * H) ≤ K := by
    linarith only [r.residual_room]
  have ht := buildTable_ok (answerKeys xs)
    (restoreEntryWork (storeAnswer xs z) j (M i j) (residualZ (M i) (b i) z))
    (answerAt (restoreZ (M i) (b i) j z)) r.zero_le
    (restoreEntryWork_ok r hx ho h hz i j)
  rw [answerKeys_length] at ht
  unfold restoreStoreWork restoreStoreCost
  refine Work.Spec.chain (readSystem_ok r hx h (i, some j)) ?_
  refine Work.Spec.chain (readSystem_ok r hx h (i, none)) ?_
  refine Work.Spec.chain (readAnswer_ok r hx hz none) ?_
  refine Work.Spec.chain (r.multiply (h.2 i) hz.1) ?_
  refine Work.Spec.chain (dotStoreWork_ok r hx ho h hz i) ?_
  refine Work.Spec.chain (Work.sub_ok hp hd hsub) ?_
  exact ht

/-! The recursive evaluator passes a completed matrix list to its child.
Back substitution reads the child's completed vector list. -/

def zeroStoreWork (xs : List ι) : Work (AnswerStore ι) :=
  buildTable (fun k => Work.word (answerAt (zeroAnswer ι) k)) (answerKeys xs)

def eliminatePacked (xs : List ι) : List ι → MatrixStore ι → Work (AnswerStore ι)
  | [], _ => zeroStoreWork xs
  | i :: ks, T =>
    (seekPivot T i xs).bind fun pivot =>
    match pivot with
    | none => eliminatePacked xs ks T
    | some j =>
      (clearStoreWork xs T i j).bind fun U =>
      (eliminatePacked xs ks U).bind fun Z =>
      restoreStoreWork xs T Z i j

def packedCost (d : ℕ) : ℕ → ℕ
  | 0 => Work.blockCost (d + 1) 1
  | m + 1 => Work.blockCost d (probeCost d) +
      (clearStoreCost d + (packedCost d m + restoreStoreCost d))

theorem packedCost_closed (d m : ℕ) :
    packedCost d m = Work.blockCost (d + 1) 1 +
      m * (Work.blockCost d (probeCost d) + clearStoreCost d + restoreStoreCost d) := by
  induction m with
  | zero => simp [packedCost]
  | succ m ih =>
    rw [packedCost, ih]
    ring

theorem TablesFit.answer {cols rows : List ι} {M : ι → ι → ℤ} {b : ι → ℤ}
    (h : TablesFit cols H rows M b) : AnswerFits H (eliminateZ cols rows M b) := by
  cases rows with
  | nil =>
    rw [TablesFit] at h
    exact h.2
  | cons i ks =>
    rw [TablesFit] at h
    exact h.2.1

theorem zeroStoreWork_ok (r : ArithmeticRoom xs.length H K) :
    (zeroStoreWork xs).Spec K (Work.blockCost (xs.length + 1) 1)
      (storeAnswer xs (zeroAnswer ι)) := by
  have hv (k : Option ι) : |answerAt (zeroAnswer ι) k| ≤ K := by
    cases k with
    | none =>
      change |(1 : ℤ)| ≤ K
      rw [abs_one]
      linarith only [r.lower, r.height_le]
    | some i =>
      change |(0 : ℤ)| ≤ K
      rw [abs_zero]
      exact r.zero_le
  have ht := buildTable_ok (answerKeys xs)
    (fun k => Work.word (answerAt (zeroAnswer ι) k))
    (answerAt (zeroAnswer ι)) r.zero_le (fun k => Work.word_ok (hv k))
  rw [answerKeys_length] at ht
  exact ht

/-- Simultaneous semantic agreement and resource bounds for the
materialized integer implementation, including singular systems. -/
theorem eliminatePacked_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    (ho : SumOrder xs) (rows : List ι) :
    ∀ (M : ι → ι → ℤ) (b : ι → ℤ), TablesFit xs H rows M b →
      (eliminatePacked xs rows (storeSystem xs M b)).Spec K
        (packedCost xs.length rows.length)
        (storeAnswer xs (eliminateZ xs rows M b)) := by
  induction rows with
  | nil =>
    intro M b _
    rw [eliminatePacked, eliminateZ, List.length_nil, packedCost]
    exact zeroStoreWork_ok r
  | cons i ks ih =>
    intro M b h
    rw [TablesFit] at h
    have htail := h.2.2
    rw [eliminatePacked, eliminateZ, List.length_cons, packedCost]
    refine Work.Spec.chain (seekPivot_ok r hx h.1 i xs) ?_
    cases hp : firstSatisfying (fun j => M i j ≠ 0) xs with
    | none =>
      rw [hp] at htail
      exact (ih M b htail).relax (by omega)
    | some j =>
      rw [hp] at htail
      have ht : TablesFit xs H ks (clearMatrixZ M i j) (clearColumnZ M i j b) := htail
      refine Work.Spec.chain (clearStoreWork_ok r hx h.1 i j) ?_
      refine Work.Spec.chain (ih _ _ ht) ?_
      exact restoreStoreWork_ok r hx ho h.1 ht.answer i j

end PackedTables

/-! Materialized initial systems. The input to this stage consists of
the indexed game cells and the indexed Boolean choices for one selection.
Both are looked up by scanning their lists. -/

variable {n : ℕ}

theorem enum_fin_sum (n : ℕ) (v : Fin n → ℤ) :
    (List.ofFn v).sum = ∑ i, v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

theorem actionList_sumOrder (n : ℕ) : SumOrder (actionList n) := by
  intro v
  rw [actionList, List.map_append, List.sum_append, List.map_ofFn, List.map_ofFn,
    enum_fin_sum, enum_fin_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Function.comp_apply]
  exact add_comm _ _

abbrev GameStore (n : ℕ) := Table (Cell n) Label
abbrev ChoiceStore (n : ℕ) := Table (Action n) Bool

def storeGame (g : Game n) : GameStore n := material (cellList n) g

def storeChoice (f : Action n → Bool) : ChoiceStore n := material (actionList n) f

def initialEntryWork (G : GameStore n) (F : ChoiceStore n)
    (k : MatrixKey (Action n)) : Work ℤ :=
  match k.2 with
  | none => Work.word 1
  | some j =>
    (readTable Work.finish false j F).bind fun selected =>
    (readTable Work.finish (false, false) (j.2, k.1.2) G).bind fun a =>
    (readTable Work.finish (false, false) (k.1.2, j.2) G).bind fun b =>
    Work.word (if selected then
      if k.1.1 then
        if j.1 then 0 else awardZ a.2
      else if j.1 then awardZ b.1 else 0
    else if j = k.1 then 1 else 0)

def initialEntryCost (n : ℕ) : ℕ :=
  (n + n + 1) + ((n * n + 1) + ((n * n + 1) + 1))

def initialStoreWork (G : GameStore n) (F : ChoiceStore n) : Work (MatrixStore (Action n)) :=
  buildTable (initialEntryWork G F) (matrixKeys (actionList n))

def initialStoreCost (n : ℕ) : ℕ :=
  Work.blockCost ((n + n) * (n + n + 1)) (initialEntryCost n)

theorem initialEntryWork_ok {K : ℤ} (hK : 2 ≤ K) (g : Game n)
    (f : Action n → Bool) (k : MatrixKey (Action n)) :
    (initialEntryWork (storeGame g) (storeChoice f) k).Spec K (initialEntryCost n)
      (systemAt (pickedZ g f) (fun _ => 1) k) := by
  have h0 : 0 ≤ K := by linarith only [hK]
  rcases k with ⟨u, v⟩
  cases v with
  | none =>
    have h1 : |(1 : ℤ)| ≤ K := by rw [abs_one]; linarith only [hK]
    exact (Work.word_ok h1).relax (by unfold initialEntryCost; omega)
  | some j =>
    have hf := readTable_ok Work.finish false f (mem_actionList j)
      (Work.finish_ok h0 (f j))
    have ha := readTable_ok Work.finish (false, false) g (mem_cellList (j.2, u.2))
      (Work.finish_ok h0 (g (j.2, u.2)))
    have hb := readTable_ok Work.finish (false, false) g (mem_cellList (u.2, j.2))
      (Work.finish_ok h0 (g (u.2, j.2)))
    rw [actionList_length] at hf
    rw [cellList_length] at ha hb
    unfold initialEntryWork initialEntryCost
    refine Work.Spec.chain hf ?_
    refine Work.Spec.chain ha ?_
    refine Work.Spec.chain hb ?_
    exact Work.word_ok ((pickedZ_bound g f u j).trans hK)

theorem initialStoreWork_ok {K : ℤ} (hK : 2 ≤ K) (g : Game n)
    (f : Action n → Bool) :
    (initialStoreWork (storeGame g) (storeChoice f)).Spec K (initialStoreCost n)
      (storeSystem (actionList n) (pickedZ g f) (fun _ => 1)) := by
  have ht := buildTable_ok (matrixKeys (actionList n))
    (initialEntryWork (storeGame g) (storeChoice f))
    (systemAt (pickedZ g f) (fun _ => 1)) (by linarith only [hK] : 0 ≤ K)
    (initialEntryWork_ok hK g f)
  rw [matrixKeys_length, actionList_length] at ht
  exact ht

/-- The common bit budget for the integer temporaries also covers the
saved tables. This does not require polynomial bit length in the fallback. -/
theorem selection_arithmetic_room (n : ℕ) :
    ArithmeticRoom (actionList n).length ((2 : ℤ) ^ workBits n)
      ((2 : ℤ) ^ (workBits n * 4)) := by
  let H : ℤ := 2 ^ workBits n
  have hdim : ((actionList n).length : ℤ) + 2 ≤ H := by
    have h := selection_initial_bound n
    rw [action_card] at h
    rw [actionList_length]
    refine h.trans ?_
    apply pow_le_pow_right₀ (by norm_num)
    unfold workBits
    have hp : 1 ≤ (8 : ℕ) ^ (n + n) :=
      Nat.succ_le_of_lt (by positivity : 0 < (8 : ℕ) ^ (n + n))
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n + n + 2) hp
  have hd0 : (0 : ℤ) ≤ ((actionList n).length : ℤ) := by positivity
  have hH : 2 ≤ H := by linarith only [hdim, hd0]
  have h1 : 1 ≤ H := by linarith only [hH]
  refine ⟨hH, ?_⟩
  rw [pow_mul]
  change (((actionList n).length : ℤ) + 2) * (H * H) ≤ H ^ 4
  calc
    _ ≤ H * (H * H) := mul_le_mul_of_nonneg_right hdim (mul_self_nonneg H)
    _ = H ^ 3 := by ring
    _ ≤ H ^ 4 := pow_le_pow_right₀ h1 (by decide : (3 : ℕ) ≤ 4)

def selectionWork (G : GameStore n) (F : ChoiceStore n) : Work (AnswerStore (Action n)) :=
  (initialStoreWork G F).bind fun T => eliminatePacked (actionList n) (actionList n) T

def selectionCost (n : ℕ) : ℕ := initialStoreCost n + packedCost (n + n) (n + n)

/-- Every selection is solved by a list-based integer computation with
polynomially many visits and scalar operations. The bound on the largest
integer applies to all the operations, including unsuccessful selections. -/
theorem selectionWork_ok (g : Game n) (f : Action n → Bool) :
    (selectionWork (storeGame g) (storeChoice f)).Spec
      ((2 : ℤ) ^ (workBits n * 4)) (selectionCost n)
      (storeAnswer (actionList n) (solveSelectionZ g f)) := by
  have r := selection_arithmetic_room n
  have hk := r.lower.trans r.height_le
  have hs := eliminatePacked_ok r mem_actionList (actionList_sumOrder n)
    (actionList n) (pickedZ g f) (fun _ => 1) (solveSelectionZ_tables g f).2
  rw [actionList_length] at hs
  unfold selectionWork selectionCost
  refine Work.Spec.chain (initialStoreWork_ok hk g f) ?_
  exact hs

theorem selectionCost_polynomial (n : ℕ) :
    selectionCost n = 4 + 48 * n + 160 * n ^ 2 + 268 * n ^ 3 +
      264 * n ^ 4 + 128 * n ^ 5 := by
  rw [selectionCost, packedCost_closed]
  unfold initialStoreCost initialEntryCost clearStoreCost clearEntryCost
    restoreStoreCost dotStoreCost dotEntryCost restoreEntryCost probeCost Work.blockCost
  ring

theorem selectionCost_upper (n : ℕ) : selectionCost n ≤ 1024 * (n + 1) ^ 5 := by
  rw [selectionCost_polynomial]
  ring_nf
  omega

/-- This counts the solves for the whole complementary enumeration.
Generation of the choice lists and the final candidate tests are separate
operations. -/
theorem all_selection_cost_upper (n : ℕ) (hn : 1 ≤ n) :
    (boolAssignments (actionList n)).length * selectionCost n ≤ 2 ^ (17 * n) := by
  rw [boolAssignments_length, actionList_length]
  have hpow : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt Nat.lt_two_pow_self
  calc
    _ ≤ 2 ^ (n + n) * (1024 * (n + 1) ^ 5) :=
      Nat.mul_le_mul_left _ (selectionCost_upper n)
    _ ≤ 2 ^ (n + n) * (1024 * (2 ^ n) ^ 5) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow 5))
    _ = 2 ^ (n + n + (10 + n * 5)) := by
      rw [pow_add (2 : ℕ) (n + n) (10 + n * 5),
        pow_add (2 : ℕ) 10 (n * 5), pow_mul (2 : ℕ) n 5] <;> norm_num
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      omega

/-- Concrete operation and magnitude bounds for every indexed game and
selection. The width exponent in the second inequality is itself singly
exponential in n. -/
theorem selectionWork_resources (g : Game n) (f : Action n → Bool) (hn : 1 ≤ n) :
    (selectionWork (storeGame g) (storeChoice f)).steps ≤ 1024 * (n + 1) ^ 5 ∧
    (selectionWork (storeGame g) (storeChoice f)).peak ≤
      (2 : ℤ) ^ ((2 : ℕ) ^ (12 * n)) ∧
    (selectionWork (storeGame g) (storeChoice f)).out =
      storeAnswer (actionList n) (solveSelectionZ g f) := by
  have h := selectionWork_ok g f
  exact ⟨h.time.trans (selectionCost_upper n),
    h.bound.trans (pow_le_pow_right₀ (by norm_num) (verification_bits_exp n hn)),
    h.result⟩

end FE214



namespace FE214

/-! Integer certification of a complementary selection. The same stored
matrix used for elimination can be used to check every equation. This
avoids rational arithmetic in the rejection test. -/

variable {n : ℕ}

def rowFlag {ι : Type} [Fintype ι] (M : ι → ι → ℤ) (z : ZAnswer ι) (i : ι) : Bool :=
  decide (0 ≤ z.num i * z.den ∧ (∑ j, M i j * z.num j) = z.den)

def storeFlag {ι : Type} [Fintype ι] (xs : List ι) (f : ι → Bool)
    (M : ι → ι → ℤ) (z : ZAnswer ι) : Bool :=
  xs.all (rowFlag M z) && !(xs.all (fun i => !(f i)))

def passes (g : Game n) (f : Action n → Bool) : Bool :=
  storeFlag (actionList n) f (pickedZ g f) (solveSelectionZ g f)

theorem integer_equation_iff {a d : ℤ} {x : ℚ} (hd : d ≠ 0)
    (he : (a : ℚ) = (d : ℚ) * x) : a = d ↔ x = 1 := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  constructor
  · intro ha
    rw [ha] at he
    apply mul_left_cancel₀ hd'
    rw [mul_one]
    exact he.symm
  · intro hx
    rw [hx, mul_one] at he
    exact_mod_cast he

theorem rowFlag_iff (g : Game n) (f : Action n → Bool) (i : Action n) :
    rowFlag (pickedZ g f) (solveSelectionZ g f) i = true ↔
      0 ≤ solveSelection g f i ∧
        vDot (pickedMatrix g f i) (solveSelection g f) = 1 := by
  let z := solveSelectionZ g f
  have hz : z.encodes (solveSelection g f) := solveSelectionZ_encodes g f
  have hp : solveSelection g f i * (z.den : ℚ) ^ 2 =
      ((z.num i * z.den : ℤ) : ℚ) := by
    rw [Int.cast_mul, hz.2 i]
    ring
  have hs : ((∑ j, pickedZ g f i j * z.num j : ℤ) : ℚ) =
      (z.den : ℚ) * vDot (pickedMatrix g f i) (solveSelection g f) := by
    rw [Int.cast_sum, vDot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.cast_mul, pickedZ_cast, hz.2 j]
    ring
  rw [rowFlag, decide_eq_true_eq]
  exact and_congr (scaled_order (x := 0) (a := 0) hz.1 (by simp) hp).symm
    (integer_equation_iff hz.1 hs)

theorem passes_iff (g : Game n) (f : Action n → Bool) :
    passes g f = true ↔ f ≠ (fun _ => false) ∧
      ∀ i, 0 ≤ solveSelection g f i ∧
        vDot (pickedMatrix g f i) (solveSelection g f) = 1 := by
  have hand (a b : Bool) : (a && !b) = true ↔ a = true ∧ ¬ b = true := by
    cases a <;> cases b <;> decide
  have hnot (b : Bool) : (!b) = true ↔ b = false := by
    cases b <;> decide
  have hfalse : (actionList n).all (fun i => !(f i)) = true ↔
      f = (fun _ => false) := by
    rw [List.all_eq_true]
    constructor
    · intro h
      exact funext (fun i => (hnot (f i)).mp (h i (mem_actionList i)))
    · intro h i _
      exact (hnot (f i)).mpr (congrFun h i)
  rw [passes, storeFlag, hand, hfalse, List.all_eq_true]
  constructor
  · rintro ⟨h, hf⟩
    exact ⟨hf, fun i => (rowFlag_iff g f i).mp (h i (mem_actionList i))⟩
  · rintro ⟨hf, h⟩
    exact ⟨fun i _ => (rowFlag_iff g f i).mpr (h i), hf⟩

theorem good_passes {g : Game n} {f : Action n → Bool}
    (hf : f ≠ (fun _ => false))
    (hg : GoodBasis (gameColumns g) (selectedColumns f)) : passes g f = true := by
  obtain ⟨hw, he⟩ := solveSelection_good hg
  apply (passes_iff g f).mpr
  refine ⟨hf, ?_⟩
  intro i
  have hi := he i
  rw [selection_sum g f i (fun v => solveSelection g f v.1)] at hi
  exact ⟨hw (i, false), hi⟩

/-- Every accepted integer answer gives two valid ticket distributions
and satisfies both players' original best-reply tests. -/
theorem passes_ticketNash {g : Game n} {f : Action n → Bool}
    (hp : passes g f = true) :
    TicketNash g (selectionTickets g f).1 (selectionTickets g f).2 := by
  obtain ⟨hf, h⟩ := (passes_iff g f).mp hp
  let w : Action n × Bool → ℚ := fun v => solveSelection g f v.1
  have hw (v : Action n × Bool) : 0 ≤ w v := (h v.1).1
  have he (u : Action n) :
      (∑ v ∈ selectedColumns f, systemColumn g u v * w v) = 1 := by
    rw [selection_sum g f u w]
    exact (h u).2
  have hc : Complementary g (candidateActions g f) :=
    selected_weights_complementary hf w hw he
  apply (ticketNash_iff g _ _).mp
  change IsNash g (decodeTickets (selectionTickets g f)).1
    (decodeTickets (selectionTickets g f)).2
  rw [selectionTickets_decode]
  exact hc.isNash

/-! Metered Boolean traversals and integer verification. -/

theorem Work.Spec.reout {α : Type} {w : Work α} {K : ℤ} {t : ℕ} {x y : α}
    (h : w.Spec K t x) (he : x = y) : w.Spec K t y :=
  ⟨h.result.trans he, h.time, h.bound⟩

def everyWork {α : Type} (w : α → Work Bool) : List α → Work Bool
  | [] => Work.finish true
  | i :: xs => (w i).bind fun a =>
      (everyWork w xs).bind fun b => Work.finish (a && b)

theorem everyWork_ok {α : Type} {K : ℤ} {u : ℕ} (xs : List α)
    (w : α → Work Bool) (v : α → Bool) (hK : 0 ≤ K)
    (hw : ∀ i, (w i).Spec K u (v i)) :
    (everyWork w xs).Spec K (Work.blockCost xs.length u) (xs.all v) := by
  induction xs with
  | nil =>
    rw [List.length_nil, Work.blockCost_zero, everyWork]
    exact Work.finish_ok hK true
  | cons i xs ih =>
    rw [List.length_cons, Work.blockCost_succ, everyWork, List.all_cons]
    refine Work.Spec.chain (hw i) ?_
    refine Work.Spec.chain ih ?_
    exact Work.finish_ok hK _

section StoreChecks

variable {ι : Type} [DecidableEq ι]

def checkEntryWork (xs : List ι) (T : MatrixStore ι) (Z : AnswerStore ι)
    (den : ℤ) (i : ι) : Work Bool :=
  (readInt Z (some i)).bind fun a =>
  (Work.arith (· * ·) a den).bind fun p =>
  (dotStoreWork xs T Z i).bind fun b =>
  Work.finish (decide (0 ≤ p ∧ b = den))

def checkEntryCost (d : ℕ) : ℕ := probeCost d + (1 + (dotStoreCost d + 1))

def slackEntryWork (F : Table ι Bool) (i : ι) : Work Bool :=
  (readTable Work.finish false i F).bind fun b => Work.finish (!b)

def checkStoreWork (xs : List ι) (F : Table ι Bool) (T : MatrixStore ι)
    (Z : AnswerStore ι) : Work Bool :=
  (readInt Z none).bind fun den =>
  (everyWork (checkEntryWork xs T Z den) xs).bind fun ok =>
  (everyWork (slackEntryWork F) xs).bind fun empty =>
  Work.finish (ok && !empty)

def checkStoreCost (d : ℕ) : ℕ :=
  probeCost d + (Work.blockCost d (checkEntryCost d) +
    (Work.blockCost d (d + 1 + 1) + 1))

def emitEntryWork (F : Table ι Bool) (Z : AnswerStore ι) (i : ι) : Work ℤ :=
  (readTable Work.finish false i F).bind fun b =>
  (readInt Z (some i)).bind fun a =>
  Work.word (if b then a else 0)

def emitStoreWork (xs : List ι) (F : Table ι Bool) (Z : AnswerStore ι) :
    Work (Table ι ℤ) := buildTable (emitEntryWork F Z) xs

def emitStoreCost (d : ℕ) : ℕ :=
  Work.blockCost d ((d + 1) + (probeCost d + 1))

variable {xs : List ι} {H K : ℤ}

theorem slackEntryWork_ok (hK : 0 ≤ K) (hx : ∀ i, i ∈ xs)
    (f : ι → Bool) (i : ι) :
    (slackEntryWork (material xs f) i).Spec K (xs.length + 1 + 1) (!(f i)) := by
  unfold slackEntryWork
  refine Work.Spec.chain (readTable_ok Work.finish false f (hx i)
    (Work.finish_ok hK (f i))) ?_
  exact Work.finish_ok hK _

theorem emitEntryWork_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    {z : ZAnswer ι} (hz : AnswerFits H z) (f : ι → Bool) (i : ι) :
    (emitEntryWork (material xs f) (storeAnswer xs z) i).Spec K
      ((xs.length + 1) + (probeCost xs.length + 1))
      (if f i then z.num i else 0) := by
  unfold emitEntryWork
  refine Work.Spec.chain (readTable_ok Work.finish false f (hx i)
    (Work.finish_ok r.zero_le (f i))) ?_
  refine Work.Spec.chain (readAnswer_ok r hx hz (some i)) ?_
  have hv : |if f i then z.num i else 0| ≤ K := by
    cases hi : f i with
    | false => simpa using r.zero_le
    | true => simpa using (hz.2 i).trans r.height_le
  exact Work.word_ok hv

theorem emitStoreWork_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    {z : ZAnswer ι} (hz : AnswerFits H z) (f : ι → Bool) :
    (emitStoreWork xs (material xs f) (storeAnswer xs z)).Spec K
      (emitStoreCost xs.length) (material xs (fun i => if f i then z.num i else 0)) :=
  buildTable_ok xs (emitEntryWork (material xs f) (storeAnswer xs z))
    (fun i => if f i then z.num i else 0) r.zero_le (emitEntryWork_ok r hx hz f)

variable [Fintype ι]

theorem checkEntryWork_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    (ho : SumOrder xs) {M : ι → ι → ℤ} {b : ι → ℤ} {z : ZAnswer ι}
    (h : SystemFits H M b) (hz : AnswerFits H z) (i : ι) :
    (checkEntryWork xs (storeSystem xs M b) (storeAnswer xs z) z.den i).Spec K
      (checkEntryCost xs.length) (rowFlag M z i) := by
  unfold checkEntryWork checkEntryCost
  refine Work.Spec.chain (readAnswer_ok r hx hz (some i)) ?_
  refine Work.Spec.chain (r.multiply (hz.2 i) hz.1) ?_
  refine Work.Spec.chain (dotStoreWork_ok r hx ho h hz i) ?_
  exact Work.finish_ok r.zero_le _

theorem checkStoreWork_ok (r : ArithmeticRoom xs.length H K) (hx : ∀ i, i ∈ xs)
    (ho : SumOrder xs) {M : ι → ι → ℤ} {b : ι → ℤ} {z : ZAnswer ι}
    (h : SystemFits H M b) (hz : AnswerFits H z) (f : ι → Bool) :
    (checkStoreWork xs (material xs f) (storeSystem xs M b) (storeAnswer xs z)).Spec K
      (checkStoreCost xs.length) (storeFlag xs f M z) := by
  have hr := everyWork_ok xs
    (checkEntryWork xs (storeSystem xs M b) (storeAnswer xs z) z.den)
    (rowFlag M z) r.zero_le (checkEntryWork_ok r hx ho h hz)
  have hs := everyWork_ok xs (slackEntryWork (material xs f))
    (fun i => !(f i)) r.zero_le (slackEntryWork_ok r.zero_le hx f)
  unfold checkStoreWork checkStoreCost
  refine Work.Spec.chain (readAnswer_ok r hx hz none) ?_
  refine Work.Spec.chain hr ?_
  refine Work.Spec.chain hs ?_
  exact Work.finish_ok r.zero_le _

theorem TablesFit.input {cols rows : List ι} {M : ι → ι → ℤ} {b : ι → ℤ}
    (h : TablesFit cols H rows M b) : SystemFits H M b := by
  cases rows with
  | nil =>
    rw [TablesFit] at h
    exact h.1
  | cons i ks =>
    rw [TablesFit] at h
    exact h.1

end StoreChecks

/-! A trial materializes the initial matrix once, eliminates it, checks
the original equations and signs, and extracts the two sets of tickets.
The result of a rejected trial is explicitly empty. -/

abbrev TicketStore (n : ℕ) := Table (Action n) ℤ

def ticketAt (z : Tickets n × Tickets n) (i : Action n) : ℤ :=
  if i.1 then z.2 i.2 else z.1 i.2

def storeTickets (z : Tickets n × Tickets n) : TicketStore n :=
  material (actionList n) (ticketAt z)

def integerLimit (n : ℕ) : ℤ := 2 ^ (workBits n * 4)

theorem integerLimit_lower (n : ℕ) : 2 ≤ integerLimit n := by
  have r := selection_arithmetic_room n
  exact r.lower.trans r.height_le

theorem integerLimit_nonneg (n : ℕ) : 0 ≤ integerLimit n := by
  linarith only [integerLimit_lower n]

theorem integerLimit_exp (n : ℕ) (hn : 1 ≤ n) :
    integerLimit n ≤ (2 : ℤ) ^ ((2 : ℕ) ^ (12 * n)) :=
  pow_le_pow_right₀ (by norm_num) (verification_bits_exp n hn)

theorem material_selectionTickets (g : Game n) (f : Action n → Bool) :
    material (actionList n) (fun i => if f i then (solveSelectionZ g f).num i else 0) =
      storeTickets (selectionTickets g f) := by
  unfold storeTickets
  apply congrArg (material (actionList n))
  funext i
  rcases i with ⟨b, i⟩
  cases b <;> rfl

def trialWork (G : GameStore n) (F : ChoiceStore n) : Work (Option (TicketStore n)) :=
  (initialStoreWork G F).bind fun T =>
  (eliminatePacked (actionList n) (actionList n) T).bind fun Z =>
  (checkStoreWork (actionList n) F T Z).bind fun ok =>
  (emitStoreWork (actionList n) F Z).bind fun nums =>
  Work.finish (if ok then some nums else none)

def trialCost (n : ℕ) : ℕ :=
  initialStoreCost n + (packedCost (n + n) (n + n) +
    (checkStoreCost (n + n) + (emitStoreCost (n + n) + 1)))

theorem trialWork_ok (g : Game n) (f : Action n → Bool) :
    (trialWork (storeGame g) (storeChoice f)).Spec (integerLimit n) (trialCost n)
      (if passes g f then some (storeTickets (selectionTickets g f)) else none) := by
  have r := selection_arithmetic_room n
  obtain ⟨hz, ht⟩ := solveSelectionZ_tables g f
  have he := eliminatePacked_ok r mem_actionList (actionList_sumOrder n)
    (actionList n) (pickedZ g f) (fun _ => 1) ht
  have hc := checkStoreWork_ok r mem_actionList (actionList_sumOrder n) ht.input hz f
  have hu := emitStoreWork_ok r mem_actionList hz f
  rw [material_selectionTickets] at hu
  rw [actionList_length] at he hc hu
  unfold trialWork trialCost
  refine Work.Spec.chain (initialStoreWork_ok (integerLimit_lower n) g f) ?_
  refine Work.Spec.chain he ?_
  refine Work.Spec.chain hc ?_
  refine Work.Spec.chain hu ?_
  exact Work.finish_ok (integerLimit_nonneg n) _

/-! Binary recursion enumerates all selections. A choice table is
updated by scanning the previous table and constructing its replacement.
Both descendants are evaluated and the leftmost success is retained. -/

def preferAnswer {α : Type} (a b : Option α) : Option α :=
  match a with
  | some x => some x
  | none => b

theorem preferAnswer_map {α β : Type} (f : α → β) (a b : Option α) :
    preferAnswer (a.map f) (b.map f) = (preferAnswer a b).map f := by
  cases a <;> rfl

def chooseTree (g : Game n) : List (Action n) → (Action n → Bool) →
    Option (Action n → Bool)
  | [], f => if passes g f then some f else none
  | i :: xs, f => preferAnswer
      (chooseTree g xs (Function.update f i false))
      (chooseTree g xs (Function.update f i true))

/-- Failure excludes every assignment extending the fixed coordinates.
Success comes with the integer feasibility certificate. -/
theorem chooseTree_spec (g : Game n) (xs : List (Action n)) :
    ∀ f : Action n → Bool,
      match chooseTree g xs f with
      | some a => passes g a = true
      | none => ∀ a : Action n → Bool,
          (∀ i, i ∉ xs → a i = f i) → passes g a ≠ true := by
  induction xs with
  | nil =>
    intro f
    rw [chooseTree]
    cases h : passes g f with
    | true => exact h
    | false =>
      intro a ha
      have he : a = f := funext (fun i => ha i (by simp))
      simp [he, h]
  | cons i xs ih =>
    intro f
    have hl := ih (Function.update f i false)
    have hr := ih (Function.update f i true)
    rw [chooseTree]
    cases h₀ : chooseTree g xs (Function.update f i false) with
    | some a =>
      rw [h₀] at hl
      exact hl
    | none =>
      rw [h₀] at hl
      cases h₁ : chooseTree g xs (Function.update f i true) with
      | some a =>
        rw [h₁] at hr
        exact hr
      | none =>
        rw [h₁] at hr
        intro a ha
        have hfix (j : Action n) (hj : j ∉ xs) :
            a j = Function.update f i (a i) j := by
          by_cases hji : j = i
          · subst j
            simp
          · rw [Function.update_of_ne hji]
            exact ha j (by simp [hji, hj])
        cases hb : a i with
        | false =>
          rw [hb] at hfix
          exact hl a hfix
        | true =>
          rw [hb] at hfix
          exact hr a hfix

theorem chooseTree_success (g : Game n) (hn : 1 ≤ n) :
    ∃ f : Action n → Bool,
      chooseTree g (actionList n) (fun _ => false) = some f ∧ passes g f = true := by
  have hs := chooseTree_spec g (actionList n) (fun _ => false)
  cases he : chooseTree g (actionList n) (fun _ => false) with
  | some f =>
    rw [he] at hs
    exact ⟨f, rfl, hs⟩
  | none =>
    rw [he] at hs
    obtain ⟨f, hf, hg⟩ := game_good_selection g hn
    have hfix (i : Action n) (hi : i ∉ actionList n) : f i = false :=
      False.elim (hi (mem_actionList i))
    exact False.elim (hs f hfix (good_passes hf hg))

def replaceEntryWork (F : ChoiceStore n) (i : Action n) (b : Bool)
    (j : Action n) : Work Bool :=
  (readTable Work.finish false j F).bind fun a =>
  Work.finish (if j = i then b else a)

def replaceChoiceWork (F : ChoiceStore n) (i : Action n) (b : Bool) :
    Work (ChoiceStore n) :=
  buildTable (replaceEntryWork F i b) (actionList n)

def replaceChoiceCost (n : ℕ) : ℕ := Work.blockCost (n + n) (n + n + 1 + 1)

theorem replaceChoiceWork_ok {K : ℤ} (hK : 0 ≤ K)
    (f : Action n → Bool) (i : Action n) (b : Bool) :
    (replaceChoiceWork (storeChoice f) i b).Spec K (replaceChoiceCost n)
      (storeChoice (Function.update f i b)) := by
  have h (j : Action n) :
      (replaceEntryWork (storeChoice f) i b j).Spec K
        ((actionList n).length + 1 + 1) (Function.update f i b j) := by
    unfold replaceEntryWork
    refine Work.Spec.chain (readTable_ok Work.finish false f (mem_actionList j)
      (Work.finish_ok hK (f j))) ?_
    have he : (if j = i then b else f j) = Function.update f i b j := by
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj]
    exact (Work.finish_ok hK _).reout he
  have ht := buildTable_ok (actionList n) (replaceEntryWork (storeChoice f) i b)
    (Function.update f i b) hK h
  rw [actionList_length] at ht
  exact ht

def treeWork (G : GameStore n) : List (Action n) → ChoiceStore n →
    Work (Option (TicketStore n))
  | [], F => trialWork G F
  | i :: xs, F =>
    (replaceChoiceWork F i false).bind fun L =>
    (treeWork G xs L).bind fun a =>
    (replaceChoiceWork F i true).bind fun R =>
    (treeWork G xs R).bind fun b =>
    Work.finish (preferAnswer a b)

def treeCost (n : ℕ) : ℕ → ℕ
  | 0 => trialCost n
  | k + 1 => replaceChoiceCost n + (treeCost n k +
      (replaceChoiceCost n + (treeCost n k + 1)))

def chosenStore (g : Game n) (f : Action n → Bool) : TicketStore n :=
  storeTickets (selectionTickets g f)

theorem treeWork_ok (g : Game n) (xs : List (Action n)) :
    ∀ f : Action n → Bool,
      (treeWork (storeGame g) xs (storeChoice f)).Spec (integerLimit n)
        (treeCost n xs.length) ((chooseTree g xs f).map (chosenStore g)) := by
  induction xs with
  | nil =>
    intro f
    have ht := trialWork_ok g f
    rw [treeWork, List.length_nil, treeCost, chooseTree]
    cases he : passes g f <;> rw [he] at ht <;> exact ht
  | cons i xs ih =>
    intro f
    rw [treeWork, List.length_cons, treeCost, chooseTree, ← preferAnswer_map]
    refine Work.Spec.chain (replaceChoiceWork_ok (integerLimit_nonneg n) f i false) ?_
    refine Work.Spec.chain (ih (Function.update f i false)) ?_
    refine Work.Spec.chain (replaceChoiceWork_ok (integerLimit_nonneg n) f i true) ?_
    refine Work.Spec.chain (ih (Function.update f i true)) ?_
    exact Work.finish_ok (integerLimit_nonneg n) _

def forkCost (n : ℕ) : ℕ := replaceChoiceCost n + replaceChoiceCost n + 1

theorem treeCost_closed (n k : ℕ) :
    treeCost n k + forkCost n = 2 ^ k * (trialCost n + forkCost n) := by
  induction k with
  | zero => simp [treeCost]
  | succ k ih =>
    rw [treeCost, pow_succ]
    calc
      _ = 2 * (treeCost n k + forkCost n) := by unfold forkCost; ring
      _ = _ := by rw [ih]; ring

/-! The stored output represents rational probabilities explicitly by
signed integer numerators and a nonzero denominator for each player.
Reduction to lowest terms is unnecessary for exact interpretation. -/

structure StoredProfile (n : ℕ) where
  nums : TicketStore n
  rowDen : ℤ
  colDen : ℤ

def encodeProfile (z : Tickets n × Tickets n) : StoredProfile n :=
  ⟨storeTickets z, ticketTotal z.1, ticketTotal z.2⟩

def decodeProfile (z : StoredProfile n) : Mix n × Mix n :=
  (fun i => ((readInt z.nums (false, i)).out : ℚ) / (z.rowDen : ℚ),
   fun j => ((readInt z.nums (true, j)).out : ℚ) / (z.colDen : ℚ))

def ExactOutput (g : Game n) (z : StoredProfile n) : Prop :=
  z.rowDen ≠ 0 ∧ z.colDen ≠ 0 ∧
    IsNash g (decodeProfile z).1 (decodeProfile z).2

theorem readInt_material {α : Type} [DecidableEq α] {xs : List α} (v : α → ℤ)
    (i : α) (hi : i ∈ xs) : (readInt (material xs v) i).out = v i :=
  (readTable_ok Work.word 0 v hi (Work.word_ok (le_refl |v i|))).result

theorem decodeProfile_encode (z : Tickets n × Tickets n) :
    decodeProfile (encodeProfile z) = decodeTickets z := by
  apply Prod.ext
  · funext i
    change ((readInt (material (actionList n) (ticketAt z)) (false, i)).out : ℚ) /
      (ticketTotal z.1 : ℚ) = ticketMix z.1 i
    rw [readInt_material (ticketAt z) (false, i) (mem_actionList _)]
    rfl
  · funext j
    change ((readInt (material (actionList n) (ticketAt z)) (true, j)).out : ℚ) /
      (ticketTotal z.2 : ℚ) = ticketMix z.2 j
    rw [readInt_material (ticketAt z) (true, j) (mem_actionList _)]
    rfl

theorem encodeProfile_exact {g : Game n} {z : Tickets n × Tickets n}
    (h : TicketNash g z.1 z.2) : ExactOutput g (encodeProfile z) := by
  refine ⟨h.1.1, h.2.1.1, ?_⟩
  rw [decodeProfile_encode]
  exact (ticketNash_iff g z.1 z.2).mpr h

def indexList (n : ℕ) : List (Fin n) := List.ofFn (fun i : Fin n => i)

theorem indexList_length (n : ℕ) : (indexList n).length = n := by
  simp [indexList]

theorem mem_indexList (i : Fin n) : i ∈ indexList n :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

theorem indexList_sumOrder (n : ℕ) : SumOrder (indexList n) := by
  intro v
  rw [indexList, List.map_ofFn]
  exact enum_fin_sum n v

def totalWork (Z : TicketStore n) (side : Bool) : Work ℤ :=
  sumWork (fun i : Fin n => readInt Z (side, i)) (indexList n)

def totalCost (n : ℕ) : ℕ := Work.blockCost n (n + n + 1)

def outputWork (Z : TicketStore n) : Work (StoredProfile n) :=
  (totalWork Z false).bind fun a =>
  (totalWork Z true).bind fun b =>
  Work.finish ⟨Z, a, b⟩

def outputCost (n : ℕ) : ℕ := totalCost n + (totalCost n + 1)

theorem ticketAt_fit {z : Tickets n × Tickets n} {H : ℤ}
    (hz : TicketsFit H z.1 ∧ TicketsFit H z.2) (i : Action n) :
    |ticketAt z i| ≤ H := by
  rcases i with ⟨b, i⟩
  cases b with
  | false => exact hz.1 i
  | true => exact hz.2 i

theorem output_addition_room (n : ℕ) :
    ((n : ℤ) + 1) * ((2 : ℤ) ^ workBits n) ≤ integerLimit n := by
  let H : ℤ := 2 ^ workBits n
  have r := selection_arithmetic_room n
  have hH : 2 ≤ H := r.lower
  have hH0 : 0 ≤ H := by linarith only [hH]
  have hs : H ≤ H * H := by nlinarith only [hH, sq_nonneg (H - 1)]
  have hd : (n : ℤ) + 1 ≤ ((actionList n).length : ℤ) + 2 := by
    rw [actionList_length, Nat.cast_add]
    have h0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
    linarith only [h0]
  exact (mul_le_mul hd hs hH0 (by positivity)).trans r.enough

theorem totalWork_ok {z : Tickets n × Tickets n}
    (hz : TicketsFit ((2 : ℤ) ^ workBits n) z.1 ∧
      TicketsFit ((2 : ℤ) ^ workBits n) z.2) (side : Bool) :
    (totalWork (storeTickets z) side).Spec (integerLimit n) (totalCost n)
      (ticketTotal (fun i => ticketAt z (side, i))) := by
  let v : Fin n → ℤ := fun i => ticketAt z (side, i)
  have r := selection_arithmetic_room n
  have hv (i : Fin n) : |v i| ≤ (2 : ℤ) ^ workBits n := ticketAt_fit hz _
  have hf (i : Fin n) :
      (readInt (storeTickets z) (side, i)).Spec (integerLimit n) (n + n + 1) (v i) := by
    have h := readTable_ok Work.word 0 (ticketAt z) (mem_actionList (side, i))
      (Work.word_ok ((hv i).trans r.height_le))
    rw [actionList_length] at h
    exact h
  have hroom : (((indexList n).length : ℤ) + 1) * ((2 : ℤ) ^ workBits n) ≤
      integerLimit n := by
    rw [indexList_length]
    exact output_addition_room n
  have ht := sumWork_ok (indexList n) (fun i => readInt (storeTickets z) (side, i)) v
    (by positivity) hv hf hroom
  rw [indexList_length, indexList_sumOrder n v] at ht
  exact ht

theorem outputWork_ok {z : Tickets n × Tickets n}
    (hz : TicketsFit ((2 : ℤ) ^ workBits n) z.1 ∧
      TicketsFit ((2 : ℤ) ^ workBits n) z.2) :
    (outputWork (storeTickets z)).Spec (integerLimit n) (outputCost n) (encodeProfile z) := by
  unfold outputWork outputCost
  refine Work.Spec.chain (totalWork_ok hz false) ?_
  refine Work.Spec.chain (totalWork_ok hz true) ?_
  exact Work.finish_ok (integerLimit_nonneg n) _

def seedWork (n : ℕ) : Work (ChoiceStore n) :=
  buildTable (fun _ => Work.finish false) (actionList n)

def seedCost (n : ℕ) : ℕ := Work.blockCost (n + n) 1

theorem seedWork_ok (n : ℕ) :
    (seedWork n).Spec (integerLimit n) (seedCost n)
      (storeChoice (fun _ : Action n => false)) := by
  have h := buildTable_ok (actionList n) (fun _ => Work.finish false)
    (fun _ => false) (integerLimit_nonneg n)
    (fun _ => Work.finish_ok (integerLimit_nonneg n) false)
  rw [actionList_length] at h
  exact h

def fallbackWork (G : GameStore n) : Work (StoredProfile n) :=
  (seedWork n).bind fun F =>
  (treeWork G (actionList n) F).bind fun o =>
  outputWork (o.getD [])

def fallbackCost (n : ℕ) : ℕ := seedCost n + (treeCost n (n + n) + outputCost n)

/-- The complete materialized fallback has an exact rational output on
all positive input sizes. The empty default list is unreachable. -/
theorem fallbackWork_ok (g : Game n) (hn : 1 ≤ n) :
    ∃ z : StoredProfile n,
      (fallbackWork (storeGame g)).Spec (integerLimit n) (fallbackCost n) z ∧
      ExactOutput g z := by
  obtain ⟨f, hf, hp⟩ := chooseTree_success g hn
  have ht := treeWork_ok g (actionList n) (fun _ => false)
  rw [actionList_length, hf, Option.map_some] at ht
  refine ⟨encodeProfile (selectionTickets g f), ?_,
    encodeProfile_exact (passes_ticketNash hp)⟩
  unfold fallbackWork fallbackCost
  refine Work.Spec.chain (seedWork_ok n) ?_
  refine Work.Spec.chain ht ?_
  exact outputWork_ok (selectionTickets_fit g f)

/-! Explicit scalar operation counts. These include the scans performed
by the equation check, assignment updates and output normalization. -/

theorem trialCost_decompose (n : ℕ) :
    trialCost n = selectionCost n + checkStoreCost (n + n) + emitStoreCost (n + n) + 1 := by
  unfold trialCost selectionCost
  ring

theorem fallback_unit_polynomial (n : ℕ) :
    seedCost n + (trialCost n + forkCost n + outputCost n) =
      18 + 100 * n + 224 * n ^ 2 + 316 * n ^ 3 + 296 * n ^ 4 + 128 * n ^ 5 := by
  rw [trialCost_decompose, selectionCost_polynomial]
  unfold seedCost forkCost replaceChoiceCost outputCost totalCost checkStoreCost
    checkEntryCost dotStoreCost dotEntryCost emitStoreCost probeCost Work.blockCost
  ring

theorem fallback_unit_upper (n : ℕ) :
    seedCost n + (trialCost n + forkCost n + outputCost n) ≤ 2048 * (n + 1) ^ 5 := by
  rw [fallback_unit_polynomial]
  ring_nf
  omega

theorem fallbackCost_upper (n : ℕ) (hn : 1 ≤ n) : fallbackCost n ≤ 2 ^ (18 * n) := by
  have hp : 1 ≤ (2 : ℕ) ^ (n + n) :=
    Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ) ^ (n + n))
  have hminor : seedCost n + outputCost n ≤
      2 ^ (n + n) * (seedCost n + outputCost n) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (seedCost n + outputCost n) hp
  have hpow : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt Nat.lt_two_pow_self
  calc
    fallbackCost n = treeCost n (n + n) + (seedCost n + outputCost n) := by
      unfold fallbackCost
      ring
    _ ≤ (treeCost n (n + n) + forkCost n) +
        2 ^ (n + n) * (seedCost n + outputCost n) :=
      Nat.add_le_add (Nat.le_add_right _ _) hminor
    _ = 2 ^ (n + n) * (seedCost n + (trialCost n + forkCost n + outputCost n)) := by
      rw [treeCost_closed]
      ring
    _ ≤ 2 ^ (n + n) * (2048 * (n + 1) ^ 5) :=
      Nat.mul_le_mul_left _ (fallback_unit_upper n)
    _ ≤ 2 ^ (n + n) * (2048 * (2 ^ n) ^ 5) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow 5))
    _ = 2 ^ (n + n + (11 + n * 5)) := by
      rw [pow_add (2 : ℕ) (n + n) (11 + n * 5),
        pow_add (2 : ℕ) 11 (n * 5), pow_mul (2 : ℕ) n 5] <;> norm_num
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      omega

theorem fallbackWork_resources (g : Game n) (hn : 1 ≤ n) :
    ExactOutput g (fallbackWork (storeGame g)).out ∧
    (fallbackWork (storeGame g)).steps ≤ 2 ^ (18 * n) ∧
    (fallbackWork (storeGame g)).peak ≤ (2 : ℤ) ^ ((2 : ℕ) ^ (12 * n)) := by
  obtain ⟨z, hw, hz⟩ := fallbackWork_ok g hn
  exact ⟨hw.result.symm ▸ hz, hw.time.trans (fallbackCost_upper n hn),
    hw.bound.trans (integerLimit_exp n hn)⟩

end FE214


namespace FE214

/-! The first input traversal aligns the two row-major bit vectors. The
second traversal scans the indexed cells directly for a joint win. -/

variable {n : ℕ}

def rowInput (g : Game n) : List Bool := (cellList n).map (fun c => (g c).1)

def colInput (g : Game n) : List Bool := (cellList n).map (fun c => (g c).2)

def alignWork : List (Cell n) → List Bool → List Bool → Work (GameStore n)
  | z :: zs, a :: us, b :: vs =>
    (alignWork zs us vs).bind fun t => Work.finish ((z, (a, b)) :: t)
  | _, _, _ => Work.finish []

theorem alignWork_ok {K : ℤ} (hK : 0 ≤ K) (g : Game n) (xs : List (Cell n)) :
    (alignWork xs (xs.map (fun c => (g c).1)) (xs.map (fun c => (g c).2))).Spec
      K (xs.length + 1) (material xs g) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, alignWork, List.length_nil]
    exact Work.finish_ok hK _
  | cons z zs ih =>
    rw [List.map_cons, List.map_cons, alignWork, List.length_cons]
    refine Work.Spec.chain ih ?_
    exact Work.finish_ok hK _

theorem alignGame_ok {K : ℤ} (hK : 0 ≤ K) (g : Game n) :
    (alignWork (cellList n) (rowInput g) (colInput g)).Spec K (n * n + 1) (storeGame g) := by
  have h := alignWork_ok hK g (cellList n)
  rw [cellList_length] at h
  exact h

def scanWinWork : GameStore n → Work (Option (Cell n))
  | [] => Work.finish none
  | (z, a) :: xs => if a = (true, true) then Work.finish (some z)
      else (scanWinWork xs).visit

theorem scanWinWork_ok {K : ℤ} (hK : 0 ≤ K) (g : Game n) (xs : List (Cell n)) :
    (scanWinWork (material xs g)).Spec K (xs.length + 1)
      (firstSatisfying (fun z => g z = (true, true)) xs) := by
  induction xs with
  | nil =>
    change (Work.finish (none : Option (Cell n))).Spec K 1 none
    exact Work.finish_ok hK _
  | cons z zs ih =>
    change (scanWinWork ((z, g z) :: material zs g)).Spec K (zs.length + 1 + 1)
      (firstSatisfying (fun t => g t = (true, true)) (z :: zs))
    rw [scanWinWork, firstSatisfying]
    by_cases hz : g z = (true, true)
    · rw [if_pos hz, if_pos hz]
      exact (Work.finish_ok hK (some z)).relax (Nat.succ_le_succ (Nat.zero_le _))
    · rw [if_neg hz, if_neg hz]
      exact ih.visit

theorem scanGame_ok {K : ℤ} (hK : 0 ≤ K) (g : Game n) :
    (scanWinWork (storeGame g)).Spec K (n * n + 1) (findWin g) := by
  have h := scanWinWork_ok hK g (cellList n)
  rw [cellList_length] at h
  exact h

/-! A square check uses four corner reads and two complete traversals
of the possible common neighbors. Each indexed read scans its list. -/

def readCellWork (G : GameStore n) (z : Cell n) : Work Label :=
  readTable Work.finish (false, false) z G

theorem readCellWork_ok {K : ℤ} (hK : 0 ≤ K) (g : Game n) (z : Cell n) :
    (readCellWork (storeGame g) z).Spec K (n * n + 1) (g z) := by
  have h := readTable_ok Work.finish (false, false) g (mem_cellList z)
    (Work.finish_ok hK (g z))
  rw [cellList_length] at h
  exact h

def pairFlag (i k r : Fin n) (a b : Label) : Bool :=
  decide ((a ≠ (false, false) ∧ b ≠ (false, false)) ↔ (r = i ∨ r = k))

def pairCheckWork (G : GameStore n) (v w : Fin n → Cell n)
    (i k r : Fin n) : Work Bool :=
  (readCellWork G (v r)).bind fun a =>
  (readCellWork G (w r)).bind fun b =>
  Work.finish (pairFlag i k r a b)

def pairCheckCost (n : ℕ) : ℕ := (n * n + 1) + ((n * n + 1) + 1)

def commonWork (G : GameStore n) (v w : Fin n → Cell n) (i k : Fin n) : Work Bool :=
  everyWork (pairCheckWork G v w i k) (indexList n)

def commonCost (n : ℕ) : ℕ := Work.blockCost n (pairCheckCost n)

def commonFlag (g : Game n) (v w : Fin n → Cell n) (i k : Fin n) : Bool :=
  (indexList n).all (fun r => pairFlag i k r (g (v r)) (g (w r)))

theorem commonFlag_iff (g : Game n) (v w : Fin n → Cell n) (i k : Fin n) :
    commonFlag g v w i k = true ↔ ∀ r,
      (g (v r) ≠ (false, false) ∧ g (w r) ≠ (false, false)) ↔ (r = i ∨ r = k) := by
  rw [commonFlag, List.all_eq_true]
  constructor
  · intro h r
    have hr := h r (mem_indexList r)
    simpa only [pairFlag, decide_eq_true_eq] using hr
  · intro h r _
    simpa only [pairFlag, decide_eq_true_eq] using h r

theorem commonWork_ok {K : ℤ} (hK : 0 ≤ K) (g : Game n)
    (v w : Fin n → Cell n) (i k : Fin n) :
    (commonWork (storeGame g) v w i k).Spec K (commonCost n) (commonFlag g v w i k) := by
  have h (r : Fin n) : (pairCheckWork (storeGame g) v w i k r).Spec K
      (pairCheckCost n) (pairFlag i k r (g (v r)) (g (w r))) := by
    unfold pairCheckWork pairCheckCost
    refine Work.Spec.chain (readCellWork_ok hK g (v r)) ?_
    refine Work.Spec.chain (readCellWork_ok hK g (w r)) ?_
    exact Work.finish_ok hK _
  have ht := everyWork_ok (indexList n) (pairCheckWork (storeGame g) v w i k)
    (fun r => pairFlag i k r (g (v r)) (g (w r))) hK h
  rw [indexList_length] at ht
  exact ht

def cornerFlag (i k j l : Fin n) (a b c d : Label) : Bool :=
  decide (i < k ∧ j < l ∧ ∃ e : Bool,
    a = (e, !e) ∧ b = (!e, e) ∧ c = (!e, e) ∧ d = (e, !e))

def squareCheckWork (G : GameStore n) (s : Square n) : Work Bool :=
  let i := s.1.1
  let k := s.1.2
  let j := s.2.1
  let l := s.2.2
  (readCellWork G (i, j)).bind fun a =>
  (readCellWork G (i, l)).bind fun b =>
  (readCellWork G (k, j)).bind fun c =>
  (readCellWork G (k, l)).bind fun d =>
  (commonWork G (fun r => (r, j)) (fun r => (r, l)) i k).bind fun rows =>
  (commonWork G (fun t => (i, t)) (fun t => (k, t)) j l).bind fun cols =>
  Work.finish (cornerFlag i k j l a b c d && (rows && cols))

def squareCheckCost (n : ℕ) : ℕ :=
  (n * n + 1) + ((n * n + 1) + ((n * n + 1) + ((n * n + 1) +
    (commonCost n + (commonCost n + 1)))))

theorem bool_ext_true {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem squareCheckWork_ok {K : ℤ} (hK : 0 ≤ K) (g : Game n) (s : Square n) :
    (squareCheckWork (storeGame g) s).Spec K (squareCheckCost n)
      (decide (Certified g s)) := by
  rcases s with ⟨⟨i, k⟩, ⟨j, l⟩⟩
  have he : (cornerFlag i k j l (g (i, j)) (g (i, l)) (g (k, j)) (g (k, l)) &&
      (commonFlag g (fun r => (r, j)) (fun r => (r, l)) i k &&
        commonFlag g (fun t => (i, t)) (fun t => (k, t)) j l)) =
      decide (Certificate g i k j l) := by
    apply bool_ext_true
    simp only [Bool.and_eq_true, cornerFlag, decide_eq_true_eq, commonFlag_iff,
      certificate_iff, Edge, and_assoc]
  dsimp only [squareCheckWork, squareCheckCost]
  refine Work.Spec.chain (readCellWork_ok hK g (i, j)) ?_
  refine Work.Spec.chain (readCellWork_ok hK g (i, l)) ?_
  refine Work.Spec.chain (readCellWork_ok hK g (k, j)) ?_
  refine Work.Spec.chain (readCellWork_ok hK g (k, l)) ?_
  refine Work.Spec.chain (commonWork_ok hK g (fun r => (r, j)) (fun r => (r, l)) i k) ?_
  refine Work.Spec.chain (commonWork_ok hK g (fun t => (i, t)) (fun t => (k, t)) j l) ?_
  exact (Work.finish_ok hK _).reout he

def firstWork {α : Type} (f : α → Work Bool) : List α → Work (Option α)
  | [] => Work.finish none
  | x :: xs => (f x).bind fun ok =>
      if ok then Work.finish (some x) else (firstWork f xs).visit

theorem firstWork_ok {α : Type} {K : ℤ} {t : ℕ} (hK : 0 ≤ K)
    (P : α → Prop) [DecidablePred P] (f : α → Work Bool)
    (hf : ∀ x, (f x).Spec K t (decide (P x))) (xs : List α) :
    (firstWork f xs).Spec K (Work.blockCost xs.length t) (firstSatisfying P xs) := by
  induction xs with
  | nil =>
    rw [firstWork, List.length_nil, Work.blockCost_zero, firstSatisfying]
    exact Work.finish_ok hK _
  | cons x xs ih =>
    rw [firstWork, List.length_cons, Work.blockCost_succ, firstSatisfying]
    refine Work.Spec.chain (hf x) ?_
    change (if decide (P x) then Work.finish (some x) else (firstWork f xs).visit).Spec K
      (Work.blockCost xs.length t + 1) (if P x then some x else firstSatisfying P xs)
    by_cases hx : P x
    · have hd : decide (P x) = true := by simp [hx]
      rw [if_pos hd, if_pos hx]
      exact (Work.finish_ok hK (some x)).relax (Nat.succ_le_succ (Nat.zero_le _))
    · have hd : ¬ decide (P x) = true := by simp [hx]
      rw [if_neg hd, if_neg hx]
      exact ih.visit

def scanSquareWork (G : GameStore n) : Work (Option (Square n)) :=
  firstWork (squareCheckWork G) (squareList n)

def scanSquareCost (n : ℕ) : ℕ :=
  Work.blockCost ((n * n) * (n * n)) (squareCheckCost n)

theorem scanSquareWork_ok {K : ℤ} (hK : 0 ≤ K) (g : Game n) :
    (scanSquareWork (storeGame g)).Spec K (scanSquareCost n) (findCertificate g) := by
  have h := firstWork_ok hK (Certified g) (squareCheckWork (storeGame g))
    (squareCheckWork_ok hK g) (squareList n)
  rw [squareList_length] at h
  exact h

theorem scanSquareCost_polynomial (n : ℕ) :
    scanSquareCost n = 4 * n ^ 7 + 4 * n ^ 6 + 8 * n ^ 5 + 8 * n ^ 4 + 1 := by
  unfold scanSquareCost squareCheckCost commonCost pairCheckCost Work.blockCost
  ring

theorem scanSquareCost_upper (n : ℕ) (hn : 1 ≤ n) :
    scanSquareCost n ≤ 25 * n ^ 7 := by
  rw [scanSquareCost_polynomial]
  have h₁ : n ^ 6 ≤ n ^ 7 := pow_le_pow_right₀ hn (by decide)
  have h₂ : n ^ 5 ≤ n ^ 7 := pow_le_pow_right₀ hn (by decide)
  have h₃ : n ^ 4 ≤ n ^ 7 := pow_le_pow_right₀ hn (by decide)
  have h₄ : 1 ≤ n ^ 7 := by
    simpa only [pow_zero] using pow_le_pow_right₀ hn (show (0 : ℕ) ≤ 7 by decide)
  omega

/-! The two fast branches share an output routine. Repeating a selected
action gives a point mass. Distinct selected actions get probability 1/2. -/

def quickTickets (i k : Fin n) : Tickets n :=
  fun r => (if r = i then 1 else 0) + (if r = k then 1 else 0)

def quickPair (s : Square n) : Tickets n × Tickets n :=
  (quickTickets s.1.1 s.1.2, quickTickets s.2.1 s.2.2)

theorem quickTickets_total (i k : Fin n) : ticketTotal (quickTickets i k) = 2 := by
  simp [ticketTotal, quickTickets, Finset.sum_add_distrib]

theorem quickTickets_fit (i k : Fin n) : TicketsFit 2 (quickTickets i k) := by
  intro r
  have h (j : Fin n) : |if r = j then (1 : ℤ) else 0| ≤ 1 := by
    by_cases hr : r = j <;> norm_num [hr]
  unfold quickTickets
  calc
    _ ≤ |if r = i then (1 : ℤ) else 0| + |if r = k then (1 : ℤ) else 0| :=
      abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add (h i) (h k)
    _ = 2 := by norm_num

theorem quickTickets_mix (i k : Fin n) : ticketMix (quickTickets i k) = uniformTwo i k := by
  funext r
  rw [ticketMix, quickTickets_total]
  by_cases hi : r = i <;> by_cases hk : r = k <;>
    norm_num [quickTickets, uniformTwo, pointMass, hi, hk] <;> ring

theorem uniformTwo_same (i : Fin n) : uniformTwo i i = pointMass i := by
  funext r
  unfold uniformTwo
  ring

def pureSquare (z : Cell n) : Square n := ((z.1, z.1), (z.2, z.2))

def quickWork (s : Square n) : Work (StoredProfile n) :=
  (buildTable (fun i => Work.word (ticketAt (quickPair s) i)) (actionList n)).bind
    fun nums => Work.finish ⟨nums, 2, 2⟩

def quickCost (n : ℕ) : ℕ := Work.blockCost (n + n) 1 + 1

theorem quickWork_ok {K : ℤ} (hK : 2 ≤ K) (s : Square n) :
    (quickWork s).Spec K (quickCost n) (encodeProfile (quickPair s)) := by
  have h0 : 0 ≤ K := by linarith only [hK]
  have hz : TicketsFit 2 (quickPair s).1 ∧ TicketsFit 2 (quickPair s).2 :=
    ⟨quickTickets_fit _ _, quickTickets_fit _ _⟩
  have ht := buildTable_ok (actionList n)
    (fun i => Work.word (ticketAt (quickPair s) i)) (ticketAt (quickPair s)) h0
    (fun i => Work.word_ok ((ticketAt_fit hz i).trans hK))
  rw [actionList_length] at ht
  unfold quickWork quickCost
  refine Work.Spec.chain ht ?_
  have he : encodeProfile (quickPair s) =
      (⟨storeTickets (quickPair s), 2, 2⟩ : StoredProfile n) := by
    simp only [encodeProfile, quickPair, quickTickets_total]
  rw [he]
  exact Work.finish_ok h0 _

theorem quick_exact {g : Game n} {s : Square n}
    (h : IsNash g (uniformTwo s.1.1 s.1.2) (uniformTwo s.2.1 s.2.2)) :
    ExactOutput g (encodeProfile (quickPair s)) := by
  apply encodeProfile_exact
  apply (ticketNash_iff g _ _).mp
  simpa only [quickPair, quickTickets_mix] using h

theorem quick_win_exact {g : Game n} {z : Cell n} (h : findWin g = some z) :
    ExactOutput g (encodeProfile (quickPair (pureSquare z))) := by
  have hz : g z = (true, true) :=
    firstSatisfying_sound (fun t => g t = (true, true)) (cellList n) h
  apply quick_exact
  simpa only [pureSquare, uniformTwo_same] using
    (pure_nash (g := g) (i := z.1) (j := z.2) hz)

theorem quick_certificate_exact {g : Game n} {s : Square n}
    (h : findCertificate g = some s) : ExactOutput g (encodeProfile (quickPair s)) := by
  have hc : Certified g s := firstSatisfying_sound (Certified g) (squareList n) h
  exact quick_exact (Certificate.isNash hc)

/-! Composition of the three branches. The dimension and the two binary
vectors suffice as input. The Bernoulli parameter is absent. -/

def runWork (n : ℕ) (A B : List Bool) : Work (StoredProfile n) :=
  (alignWork (cellList n) A B).bind fun G =>
  (scanWinWork G).bind fun win =>
  match win with
  | some z => quickWork (pureSquare z)
  | none =>
    (scanSquareWork G).bind fun cert =>
    match cert with
    | some s => quickWork s
    | none => fallbackWork G

def measured (g : Game n) : Work (StoredProfile n) :=
  runWork n (rowInput g) (colInput g)

def onMissing {α : Type} (o : Option α) (t : ℕ) : ℕ :=
  match o with
  | none => t
  | some _ => 0

def visitBound (g : Game n) : ℕ :=
  (n * n + 1) + ((n * n + 1) + (quickCost n +
    (onMissing (findWin g) (scanSquareCost n) +
      onMissing (shortSearch g) (fallbackCost n))))

/-- One specification tracks the output, all metered operations, and the
largest integer touched. The large integer budget is required only if
both short searches fail. -/
theorem measured_ok (g : Game n) (hn : 1 ≤ n) {K : ℤ} (hK : 2 ≤ K)
    (hfail : shortSearch g = none → integerLimit n ≤ K) :
    ∃ z : StoredProfile n, (measured g).Spec K (visitBound g) z ∧ ExactOutput g z := by
  have h0 : 0 ≤ K := by linarith only [hK]
  have hload := alignGame_ok h0 g
  have hwin := scanGame_ok h0 g
  cases hw : findWin g with
  | some z =>
    refine ⟨encodeProfile (quickPair (pureSquare z)), ?_, quick_win_exact hw⟩
    have hs : shortSearch g = some (pointMass z.1, pointMass z.2) := by
      simp [shortSearch, hw]
    unfold measured runWork visitBound
    rw [hw, hs]
    refine Work.Spec.chain hload ?_
    refine Work.Spec.chain hwin ?_
    rw [hw]
    exact quickWork_ok hK _
  | none =>
    have hscan := scanSquareWork_ok h0 g
    cases hc : findCertificate g with
    | some s =>
      refine ⟨encodeProfile (quickPair s), ?_, quick_certificate_exact hc⟩
      have hs : shortSearch g = some (uniformTwo s.1.1 s.1.2,
          uniformTwo s.2.1 s.2.2) := by simp [shortSearch, hw, hc]
      unfold measured runWork visitBound
      rw [hw, hs]
      refine Work.Spec.chain hload ?_
      refine Work.Spec.chain hwin ?_
      rw [hw]
      change ((scanSquareWork (storeGame g)).bind (fun c =>
        match c with
        | some u => quickWork u
        | none => fallbackWork (storeGame g))).Spec K
          (quickCost n + (scanSquareCost n + 0)) _
      rw [Nat.add_zero, Nat.add_comm (quickCost n)]
      refine Work.Spec.chain hscan ?_
      rw [hc]
      exact quickWork_ok hK s
    | none =>
      have hs : shortSearch g = none := by simp [shortSearch, hw, hc]
      obtain ⟨z, hz, he⟩ := fallbackWork_ok g hn
      refine ⟨z, ?_, he⟩
      unfold measured runWork visitBound
      rw [hw, hs]
      refine Work.Spec.chain hload ?_
      refine Work.Spec.chain hwin ?_
      rw [hw]
      change ((scanSquareWork (storeGame g)).bind (fun c =>
        match c with
        | some u => quickWork u
        | none => fallbackWork (storeGame g))).Spec K
          (quickCost n + (scanSquareCost n + fallbackCost n)) z
      rw [Nat.add_left_comm (quickCost n)]
      refine Work.Spec.chain hscan ?_
      rw [hc]
      exact (hz.raise (hfail hs)).relax (Nat.le_add_left _ _)

theorem measured_correct (g : Game n) (hn : 1 ≤ n) :
    ExactOutput g (measured g).out := by
  obtain ⟨z, hz, he⟩ := measured_ok g hn (integerLimit_lower n) (fun _ => le_rfl)
  rw [hz.result]
  exact he

theorem measured_steps_le (g : Game n) (hn : 1 ≤ n) :
    (measured g).steps ≤ visitBound g := by
  obtain ⟨_, hz, _⟩ := measured_ok g hn (integerLimit_lower n) (fun _ => le_rfl)
  exact hz.time

theorem measured_peak_short (g : Game n) (hn : 1 ≤ n) (hs : shortSearch g ≠ none) :
    (measured g).peak ≤ 2 := by
  obtain ⟨_, hz, _⟩ := measured_ok g hn (le_refl (2 : ℤ))
    (fun he => False.elim (hs he))
  exact hz.bound

theorem measured_peak_all (g : Game n) (hn : 1 ≤ n) :
    (measured g).peak ≤ (2 : ℤ) ^ ((2 : ℕ) ^ (12 * n)) := by
  obtain ⟨_, hz, _⟩ := measured_ok g hn (integerLimit_lower n) (fun _ => le_rfl)
  exact hz.bound.trans (integerLimit_exp n hn)

/-! Expected number of recorded scalar operations and table visits.
This is a statement about the specified counters. It does not identify
a scalar operation with a bit operation. -/

def recordedSteps (n : ℕ) (g : Game n) : ℕ := (measured g).steps

noncomputable section

open scoped Classical

theorem onMissing_cast_le {α : Type} (o : Option α) {t : ℕ} {b : ℝ}
    (h : (t : ℝ) ≤ b) : (onMissing o t : ℝ) ≤ b * eventInd (o = none) := by
  cases o with
  | none => simpa [onMissing, eventInd] using h
  | some a => simp [onMissing, eventInd]

theorem scan_log_lower (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / 2 ≤ Real.log ((n : ℝ) + 1) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he := Real.add_one_le_exp (-Real.log 2)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
  have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [he]
  exact h₂.trans (Real.log_le_log (by norm_num) (by linarith only [hn']))

theorem base_visits_bound (n : ℕ) (hn : 1 ≤ n) :
    (((n * n + 1) + ((n * n + 1) + quickCost n) : ℕ) : ℝ) ≤ 20 * scanScale n := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith only [hn', sq_nonneg ((n : ℝ) - 1)]
  have hl := mul_le_mul_of_nonneg_left (scan_log_lower n hn) (sq_nonneg (n : ℝ))
  unfold quickCost Work.blockCost scanScale
  push_cast
  linarith only [hn', hs, hl]

theorem fallbackCost_exp (n : ℕ) (hn : 1 ≤ n) :
    (fallbackCost n : ℝ) ≤ Real.exp (18 * (n : ℝ)) := by
  have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ (2 : ℝ) ^ (18 * n) := by exact_mod_cast fallbackCost_upper n hn
    _ ≤ (Real.exp 1) ^ (18 * n) := pow_le_pow_left₀ (by norm_num) h₂ _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one, Nat.cast_mul]; norm_num

theorem recordedSteps_branch : BranchCostBound recordedSteps 20 25 18 7 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n hn g
  have hbase := base_visits_bound n hn
  have hscan : (scanSquareCost n : ℝ) ≤ 25 * (n : ℝ) ^ 7 := by
    exact_mod_cast scanSquareCost_upper n hn
  have hsecond := onMissing_cast_le (findWin g) hscan
  have hfallback := onMissing_cast_le (shortSearch g) (fallbackCost_exp n hn)
  have htime : (recordedSteps n g : ℝ) ≤ (visitBound g : ℝ) := by
    exact_mod_cast measured_steps_le g hn
  refine htime.trans ?_
  unfold visitBound
  simp only [Nat.cast_add] at hbase ⊢
  linarith only [hbase, hsecond, hfallback]

/-- Uniform expected visit bound for the actual instrumented computation,
including both subtrees of every complementary enumeration. -/
theorem recordedSteps_uniform {α : ℝ} (ha : 0 < α) (β : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ, InBand α β n p →
      expected p (fun g : Game n => (recordedSteps n g : ℝ)) ≤ 46 * scanScale n := by
  have h := expected_cost_uniform recordedSteps recordedSteps_branch ha β
  norm_num at h
  exact h

open Filter
open scoped Topology

/-- The pilot quantifiers for correctness and the expected scalar count.
The cutoff can depend on the sequence of Bernoulli parameters. -/
theorem recordedSteps_pilot (p : ℕ → ℝ) (c : ℝ)
    (hc₀ : Real.exp (-52) / 256 < c) (hc₁ : c < 977 / 1000)
    (hp : ∀ n : ℕ, 1 ≤ n → 0 ≤ p n ∧ p n ≤ 1)
    (hlim : Tendsto (fun n : ℕ => p n * Real.sqrt (n : ℝ)) atTop (𝓝 c)) :
    (∀ n : ℕ, 1 ≤ n → ∀ g : Game n, ExactOutput g (measured g).out) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      expected (p n) (fun g : Game n => (recordedSteps n g : ℝ)) ≤ 46 * scanScale n := by
  refine ⟨fun _ hn g => measured_correct g hn, ?_⟩
  have h := expected_cost_pilot recordedSteps recordedSteps_branch p c hc₀ hc₁ hp hlim
  norm_num at h
  exact h

end

end FE214



namespace FE214.BitMachine

/-! A fixed four-stack bit machine. The instruction tables have finite
input and output alphabets. An elementary transition inspects the four
top symbols and performs at most one push or pop on each stack. The
control program is independent of the input dimension. -/

abbrev Tape := List Bool

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

abbrev Bank := Four Tape
abbrev Window := Four (Option Bool)

inductive Move where
  | stay
  | take
  | put (bit : Bool)

abbrev Moves := Four Move

def Move.applyTape : Move → Tape → Tape
  | .stay, w => w
  | .take, w => w.tail
  | .put b, w => b :: w

theorem Move.length_bound (m : Move) (w : Tape) :
    (m.applyTape w).length ≤ w.length + 1 := by
  cases m <;> cases w <;> simp [Move.applyTape] <;> omega

def peek (s : Bank) : Window :=
  ⟨s.a.head?, s.b.head?, s.c.head?, s.d.head?⟩

def transition (f : Window → Moves) (s : Bank) : Bank :=
  let m := f (peek s)
  ⟨m.a.applyTape s.a, m.b.applyTape s.b,
    m.c.applyTape s.c, m.d.applyTape s.d⟩

/-- A loop runs its guard program before each test. The exit program
runs once when the test fails. -/
inductive Code where
  | nop
  | step (f : Window → Moves)
  | seq (p q : Code)
  | branch (test : Window → Bool) (yes no : Code)
  | loop (guard : Code) (test : Window → Bool) (body exit : Code)

/-- Exact execution lengths. Sequence joins are free jumps and every
conditional transition costs one step, including the final loop test. -/
inductive Exec : Code → Bank → Bank → ℕ → Prop where
  | nop (s : Bank) : Exec .nop s s 0
  | step (f : Window → Moves) (s : Bank) : Exec (.step f) s (transition f s) 1
  | seq {p q : Code} {s u v : Bank} {k l : ℕ} :
      Exec p s u k → Exec q u v l → Exec (.seq p q) s v (k + l)
  | yes {test : Window → Bool} {p q : Code} {s v : Bank} {k : ℕ} :
      test (peek s) = true → Exec p s v k → Exec (.branch test p q) s v (1 + k)
  | no {test : Window → Bool} {p q : Code} {s v : Bank} {k : ℕ} :
      test (peek s) = false → Exec q s v k → Exec (.branch test p q) s v (1 + k)
  | stop {test : Window → Bool} {guard body exit : Code} {s u v : Bank} {k l : ℕ} :
      Exec guard s u k → test (peek u) = false → Exec exit u v l →
      Exec (.loop guard test body exit) s v (k + 1 + l)
  | again {test : Window → Bool} {guard body exit : Code} {s u v w : Bank}
      {k l m : ℕ} :
      Exec guard s u k → test (peek u) = true → Exec body u v l →
      Exec (.loop guard test body exit) v w m →
      Exec (.loop guard test body exit) s w (k + 1 + l + m)

theorem Exec.growth {p : Code} {s v : Bank} {k : ℕ} (h : Exec p s v k) :
    v.a.length ≤ s.a.length + k := by
  induction h with
  | nop => simp
  | step f s => exact Move.length_bound (f (peek s)).a s.a
  | seq _ _ ih₁ ih₂ => omega
  | yes _ _ ih => omega
  | no _ _ ih => omega
  | stop _ _ _ ih₁ ih₂ => omega
  | again _ _ _ _ ih₁ ih₂ ih₃ => omega

/-- A bound must be witnessed by an actual finite execution. -/
def Within (p : Code) (s v : Bank) (t : ℕ) : Prop :=
  ∃ k, Exec p s v k ∧ k ≤ t

namespace Within

variable {p q guard body exit : Code} {s u v w : Bank} {k l m : ℕ}
  {test : Window → Bool}

theorem nop (s : Bank) : Within .nop s s 0 := ⟨0, .nop s, le_rfl⟩

theorem step (f : Window → Moves) (s : Bank) :
    Within (.step f) s (transition f s) 1 := ⟨1, .step f s, le_rfl⟩

theorem relax (h : Within p s v k) (hle : k ≤ l) : Within p s v l := by
  obtain ⟨t, ht, htk⟩ := h
  exact ⟨t, ht, htk.trans hle⟩

theorem seq (hp : Within p s u k) (hq : Within q u v l) :
    Within (.seq p q) s v (k + l) := by
  obtain ⟨a, ha, hak⟩ := hp
  obtain ⟨b, hb, hbl⟩ := hq
  exact ⟨_, .seq ha hb, Nat.add_le_add hak hbl⟩

theorem yes (hc : test (peek s) = true) (hp : Within p s v k) :
    Within (.branch test p q) s v (1 + k) := by
  obtain ⟨t, ht, htk⟩ := hp
  exact ⟨_, .yes hc ht, Nat.add_le_add le_rfl htk⟩

theorem no (hc : test (peek s) = false) (hq : Within q s v k) :
    Within (.branch test p q) s v (1 + k) := by
  obtain ⟨t, ht, htk⟩ := hq
  exact ⟨_, .no hc ht, Nat.add_le_add le_rfl htk⟩

theorem stop (hg : Within guard s u k) (hc : test (peek u) = false)
    (he : Within exit u v l) : Within (.loop guard test body exit) s v (k + 1 + l) := by
  obtain ⟨a, ha, hak⟩ := hg
  obtain ⟨b, hb, hbl⟩ := he
  exact ⟨_, .stop ha hc hb, by omega⟩

theorem again (hg : Within guard s u k) (hc : test (peek u) = true)
    (hb : Within body u v l) (hr : Within (.loop guard test body exit) v w m) :
    Within (.loop guard test body exit) s w (k + 1 + l + m) := by
  obtain ⟨a, ha, hak⟩ := hg
  obtain ⟨b, hb, hbl⟩ := hb
  obtain ⟨c, hr, hcm⟩ := hr
  exact ⟨_, .again ha hc hb hr, by omega⟩

theorem growth (h : Within p s v k) : v.a.length ≤ s.a.length + k := by
  obtain ⟨t, ht, htk⟩ := h
  exact ht.growth.trans (Nat.add_le_add le_rfl htk)

end Within

/-! The joint-win scan on the actual two bit strings. The third and
fourth stacks retain the consumed prefixes, in reverse order. A unary
dimension parameter occupies the bottom of the fourth stack. -/

section InputScan

variable {n : ℕ}

def scanState (g : Game n) (todo seen : List (Cell n)) : Bank :=
  ⟨todo.map (fun z => (g z).1), todo.map (fun z => (g z).2),
   seen.map (fun z => (g z).1),
   seen.map (fun z => (g z).2) ++ List.replicate n true⟩

def inputState (g : Game n) : Bank :=
  ⟨rowInput g, colInput g, [], List.replicate n true⟩

def scanTest (v : Window) : Bool :=
  v.a.isSome && decide ((v.a.getD false, v.b.getD false) ≠ (true, true))

def scanMove (v : Window) : Moves :=
  ⟨.take, .take, .put (v.a.getD false), .put (v.b.getD false)⟩

def scanBits : Code := .loop .nop scanTest (.step scanMove) .nop

theorem scanMove_ok (g : Game n) (z : Cell n) (xs seen : List (Cell n)) :
    Within (.step scanMove) (scanState g (z :: xs) seen)
      (scanState g xs (z :: seen)) 1 :=
  Within.step scanMove _

theorem scanBits_aux (g : Game n) (xs : List (Cell n)) :
    ∀ seen : List (Cell n), ∃ rev tail : List (Cell n),
      rev.reverse ++ tail = xs ∧
      tail.head? = firstSatisfying (fun z => g z = (true, true)) xs ∧
      Within scanBits (scanState g xs seen) (scanState g tail (rev ++ seen))
        (2 * xs.length + 1) := by
  induction xs with
  | nil =>
    intro seen
    refine ⟨[], [], rfl, rfl, ?_⟩
    exact Within.stop (Within.nop _) (by rfl) (Within.nop _)
  | cons z xs ih =>
    intro seen
    by_cases hz : g z = (true, true)
    · have htest : scanTest (peek (scanState g (z :: xs) seen)) = false := by
        change (true && decide (g z ≠ (true, true))) = false
        simp [hz]
      refine ⟨[], z :: xs, rfl, ?_, ?_⟩
      · simp [firstSatisfying, hz]
      · have hstop : Within scanBits (scanState g (z :: xs) seen)
            (scanState g (z :: xs) seen) 1 :=
          Within.stop (Within.nop _) htest (Within.nop _)
        exact hstop.relax (by omega)
    · have htest : scanTest (peek (scanState g (z :: xs) seen)) = true := by
        change (true && decide (g z ≠ (true, true))) = true
        simp [hz]
      obtain ⟨rev, tail, hdec, hhead, hrun⟩ := ih (z :: seen)
      refine ⟨rev ++ [z], tail, ?_, ?_, ?_⟩
      · simp [List.reverse_append, List.append_assoc, hdec]
      · simpa [firstSatisfying, hz] using hhead
      · have hstep := Within.again (Within.nop _) htest (scanMove_ok g z xs seen) hrun
        rw [List.append_assoc, List.singleton_append]
        exact hstep.relax (by rw [List.length_cons]; omega)

/-- A single program scans every size. The remaining input begins at
exactly the cell found by the previously verified pure search. -/
theorem scanBits_ok (g : Game n) :
    ∃ seen todo : List (Cell n), seen.reverse ++ todo = cellList n ∧
      todo.head? = findWin g ∧
      Within scanBits (inputState g) (scanState g todo seen) (2 * (n * n) + 1) := by
  obtain ⟨seen, todo, hdec, hhead, hrun⟩ := scanBits_aux g (cellList n) []
  rw [List.append_nil, cellList_length] at hrun
  exact ⟨seen, todo, hdec, hhead, hrun⟩

/-- If the second search is needed, the first scan has saved every
payoff bit. The dimension is still present after the saved column bits. -/
theorem scanBits_failure (g : Game n) (hw : findWin g = none) :
    Within scanBits (inputState g)
      ⟨[], [], (rowInput g).reverse, (colInput g).reverse ++ List.replicate n true⟩
      (2 * (n * n) + 1) := by
  obtain ⟨seen, todo, hdec, hhead, hrun⟩ := scanBits_ok g
  rw [hw] at hhead
  cases todo with
  | cons z zs => simp at hhead
  | nil =>
    rw [List.append_nil] at hdec
    have hs : seen = (cellList n).reverse := by rw [← hdec, List.reverse_reverse]
    subst seen
    simpa [scanState, rowInput, colInput, List.map_reverse] using hrun

end InputScan

/-! Self-delimiting binary trees provide a common representation for
compound tape values. A leaf has code 0 and a pair has code 1 followed
by its two subtrees. The machine operations below preserve arbitrary
suffixes on both data stacks, so recursive calls can retain live values. -/

inductive DataTree where
  | leaf
  | node (left right : DataTree)

def DataTree.bits : DataTree → Tape
  | .leaf => [false]
  | .node x y => true :: (x.bits ++ y.bits)

def DataTree.mark : DataTree → Bool
  | .leaf => false
  | .node _ _ => true

def ready (a b : Tape) : Bank := ⟨a, b, [], []⟩

def orient (back : Bool) (x y tmp debt : Tape) : Bank :=
  if back then ⟨y, x, tmp, debt⟩ else ⟨x, y, tmp, debt⟩

def hasDebt (v : Window) : Bool := v.d.isSome

def hasBuffer (v : Window) : Bool := v.c.isSome

def frontBit (v : Window) : Bool := v.a.getD false

def startDebt : Window → Moves := fun _ => ⟨.stay, .stay, .stay, .put true⟩

/-- A leaf discharges one pending subtree. A fork replaces one pending
subtree by two, increasing the pending count by one. -/
def gatherMove (back : Bool) (v : Window) : Moves :=
  let b := (if back then v.b else v.a).getD false
  let m := if b then Move.put true else Move.take
  if back then ⟨.stay, .take, .put b, m⟩ else ⟨.take, .stay, .put b, m⟩

def gather (back : Bool) : Code :=
  .loop .nop hasDebt (.step (gatherMove back)) .nop

theorem gather_next (back b : Bool) (l a tmp d : Tape) {v : Bank} {k : ℕ}
    (h : Within (gather back)
      (orient back l a (b :: tmp) (if b then true :: true :: d else d)) v k) :
    Within (gather back) (orient back (b :: l) a tmp (true :: d)) v (2 + k) := by
  have ht : hasDebt (peek (orient back (b :: l) a tmp (true :: d))) = true := by
    cases back <;> rfl
  have hm : Within (.step (gatherMove back))
      (orient back (b :: l) a tmp (true :: d))
      (orient back l a (b :: tmp) (if b then true :: true :: d else d)) 1 := by
    cases back <;> cases b <;> exact Within.step _ _
  exact Within.again (Within.nop _) ht hm h

/-- The continuation can contain further pending subtrees. This stronger
statement proves that a transfer stops at the exact subtree boundary. -/
theorem gather_tree (back : Bool) (x : DataTree) (a : Tape) {v : Bank}
    (l tmp d : Tape) {k : ℕ}
    (h : Within (gather back) (orient back l a (x.bits.reverse ++ tmp) d) v k) :
    Within (gather back) (orient back (x.bits ++ l) a tmp (true :: d)) v
      (2 * x.bits.length + k) := by
  induction x generalizing l tmp d k with
  | leaf =>
    have ht : Within (gather back) (orient back l a (false :: tmp) d) v k := by
      simpa [DataTree.bits] using h
    exact gather_next back false l a tmp d ht
  | node x y ix iy =>
    have ht : Within (gather back)
        (orient back l a (y.bits.reverse ++ (x.bits.reverse ++ true :: tmp)) d) v k := by
      simpa [DataTree.bits, List.reverse_append, List.append_assoc] using h
    have hy := iy l (x.bits.reverse ++ true :: tmp) d ht
    have hx := ix (y.bits ++ l) (true :: tmp) (true :: d) hy
    have he : 2 * (DataTree.node x y).bits.length + k =
        2 + (2 * x.bits.length + (2 * y.bits.length + k)) := by
      simp only [DataTree.bits, List.length_cons, List.length_append]
      ring
    rw [he]
    simpa only [DataTree.bits, List.cons_append, List.append_assoc] using
      gather_next back true (x.bits ++ (y.bits ++ l)) a tmp d hx

def give (send : Bool) (xs ys : Tape) : Tape := if send then xs ++ ys else ys

def scatterMove (a b : Bool) (v : Window) : Moves :=
  let bit := v.c.getD false
  ⟨if a then .put bit else .stay, if b then .put bit else .stay, .take, .stay⟩

def scatter (a b : Bool) : Code :=
  .loop .nop hasBuffer (.step (scatterMove a b)) .nop

theorem scatter_ok (a b : Bool) (xs l r : Tape) :
    Within (scatter a b) ⟨l, r, xs, []⟩
      (ready (give a xs.reverse l) (give b xs.reverse r)) (2 * xs.length + 1) := by
  induction xs generalizing l r with
  | nil =>
    have he (p : Bool) (u : Tape) : give p [].reverse u = u := by
      cases p <;> simp [give]
    rw [he, he]
    exact Within.stop (Within.nop _) (by rfl) (Within.nop _)
  | cons c xs ih =>
    have he (p : Bool) (u : Tape) : give p (c :: xs).reverse u =
        give p xs.reverse (if p then c :: u else u) := by
      cases p <;> simp [give, List.append_assoc]
    have hm : Within (.step (scatterMove a b)) ⟨l, r, c :: xs, []⟩
        ⟨if a then c :: l else l, if b then c :: r else r, xs, []⟩ 1 := by
      cases a <;> cases b <;> exact Within.step _ _
    have ht := ih (if a then c :: l else l) (if b then c :: r else r)
    have htest : hasBuffer (peek ⟨l, r, c :: xs, []⟩) = true := rfl
    rw [he, he]
    exact (Within.again (Within.nop _) htest hm ht).relax (by
      rw [List.length_cons]
      omega)

def transfer (back a b : Bool) : Code :=
  .seq (.step startDebt) (.seq (gather back) (scatter a b))

def toll (x : DataTree) : ℕ :=
  1 + ((2 * x.bits.length + 1) + (2 * x.bits.length + 1))

/-- Copy, discard, save and restore are four instances of one verified
linear-time operation. Each transferred bit is read and written explicitly. -/
theorem transfer_ok (back a b : Bool) (x : DataTree) (l r : Tape) :
    Within (transfer back a b) (orient back (x.bits ++ l) r [] [])
      (ready (give a x.bits (if back then r else l))
        (give b x.bits (if back then l else r))) (toll x) := by
  have hstart : Within (.step startDebt) (orient back (x.bits ++ l) r [] [])
      (orient back (x.bits ++ l) r [] [true]) 1 := by
    cases back <;> exact Within.step _ _
  have hend : Within (gather back) (orient back l r (x.bits.reverse ++ []) [])
      (orient back l r (x.bits.reverse ++ []) []) 1 := by
    have ht : hasDebt (peek (orient back l r (x.bits.reverse ++ []) [])) = false := by
      cases back <;> rfl
    exact Within.stop (Within.nop _) ht (Within.nop _)
  have hg := gather_tree back x r l [] [] hend
  have hs := scatter_ok a b x.bits.reverse (if back then r else l) (if back then l else r)
  rw [List.reverse_reverse, List.length_reverse] at hs
  have he : orient back l r (x.bits.reverse ++ []) [] =
      (⟨if back then r else l, if back then l else r, x.bits.reverse, []⟩ : Bank) := by
    cases back <;> simp [orient]
  rw [he] at hg
  exact Within.seq hstart (Within.seq hg hs)

def duplicate : Code := transfer false true true
def park : Code := transfer false false true
def discard : Code := transfer false false false
def resume : Code := transfer true true false

theorem duplicate_ok (x : DataTree) (l r : Tape) :
    Within duplicate (ready (x.bits ++ l) r) (ready (x.bits ++ l) (x.bits ++ r)) (toll x) :=
  transfer_ok false true true x l r

theorem park_ok (x : DataTree) (l r : Tape) :
    Within park (ready (x.bits ++ l) r) (ready l (x.bits ++ r)) (toll x) :=
  transfer_ok false false true x l r

theorem discard_ok (x : DataTree) (l r : Tape) :
    Within discard (ready (x.bits ++ l) r) (ready l r) (toll x) :=
  transfer_ok false false false x l r

theorem resume_ok (x : DataTree) (l r : Tape) :
    Within resume (ready l (x.bits ++ r)) (ready (x.bits ++ l) r) (toll x) :=
  transfer_ok true true false x r l

def emit (b : Bool) : Code := .step (fun _ => ⟨.put b, .stay, .stay, .stay⟩)

def consume : Code := .step (fun _ => ⟨.take, .stay, .stay, .stay⟩)

theorem emit_ok (b : Bool) (l r : Tape) :
    Within (emit b) (ready l r) (ready (b :: l) r) 1 := Within.step _ _

theorem consume_ok (b : Bool) (l r : Tape) :
    Within consume (ready (b :: l) r) (ready l r) 1 := Within.step _ _

/-! Compositional rules for concrete bit programs. -/

def Maps (p : Code) (x y : DataTree) (t : ℕ) : Prop :=
  ∀ l r : Tape, Within p (ready (x.bits ++ l) r) (ready (y.bits ++ l) r) t

namespace Maps

variable {p q : Code} {x y z : DataTree} {k l : ℕ}

theorem relax (h : Maps p x y k) (hle : k ≤ l) : Maps p x y l :=
  fun a b => (h a b).relax hle

theorem growth (h : Maps p x y k) : y.bits.length ≤ x.bits.length + k := by
  simpa [ready] using (h [] []).growth

theorem identity (x : DataTree) : Maps .nop x x 0 := fun _ _ => Within.nop _

theorem seq (hp : Maps p x y k) (hq : Maps q y z l) :
    Maps (.seq p q) x z (k + l) := fun a b => Within.seq (hp a b) (hq a b)

theorem leaf (x : DataTree) :
    Maps (.seq discard (emit false)) x .leaf (toll x + 1) := by
  intro a b
  exact Within.seq (discard_ok x a b) (emit_ok false a b)

end Maps

def pairCode (p q : Code) : Code :=
  .seq duplicate (.seq q (.seq resume (.seq p (emit true))))

def leftCode : Code := .seq consume (.seq park (.seq discard resume))

def rightCode : Code := .seq consume discard

theorem Maps.pair {p q : Code} {x y z : DataTree} {k l : ℕ}
    (hp : Maps p x y k) (hq : Maps q x z l) :
    Maps (pairCode p q) x (.node y z) (toll x + (l + (toll x + (k + 1)))) := by
  intro a b
  simp only [DataTree.bits, List.cons_append, List.append_assoc]
  exact Within.seq (duplicate_ok x a b)
    (Within.seq (hq a (x.bits ++ b))
      (Within.seq (resume_ok x (z.bits ++ a) b)
        (Within.seq (hp (z.bits ++ a) b) (emit_ok true _ _))))

theorem Maps.left (x y : DataTree) :
    Maps leftCode (.node x y) x (1 + (toll x + (toll y + toll x))) := by
  intro a b
  simp only [DataTree.bits, List.cons_append, List.append_assoc]
  exact Within.seq (consume_ok true _ _)
    (Within.seq (park_ok x (y.bits ++ a) b)
      (Within.seq (discard_ok y a (x.bits ++ b)) (resume_ok x a b)))

theorem Maps.right (x y : DataTree) :
    Maps rightCode (.node x y) y (1 + toll x) := by
  intro a b
  simp only [DataTree.bits, List.cons_append, List.append_assoc]
  exact Within.seq (consume_ok true _ _) (discard_ok x (y.bits ++ a) b)

/-- Compute a test on a copy, inspect its root, discard the full test
result and restore the input. The guard leaves a single Boolean on top. -/
def returnFlag (b : Bool) : Code := .seq discard (.seq resume (emit b))

def probe (p : Code) : Code :=
  .seq duplicate (.seq p (.branch frontBit (returnFlag true) (returnFlag false)))

def probeTime (x y : DataTree) (t : ℕ) : ℕ :=
  toll x + (t + (1 + (toll y + (toll x + 1))))

theorem probe_ok {p : Code} {x y : DataTree} {t : ℕ} (h : Maps p x y t)
    (a b : Tape) : Within (probe p) (ready (x.bits ++ a) b)
      (ready (y.mark :: (x.bits ++ a)) b) (probeTime x y t) := by
  have hr (c : Bool) : Within (returnFlag c) (ready (y.bits ++ a) (x.bits ++ b))
      (ready (c :: (x.bits ++ a)) b) (toll y + (toll x + 1)) :=
    Within.seq (discard_ok y a (x.bits ++ b))
      (Within.seq (resume_ok x a b) (emit_ok c _ _))
  have hv : frontBit (peek (ready (y.bits ++ a) (x.bits ++ b))) = y.mark := by
    cases y <;> rfl
  have hb : Within (.branch frontBit (returnFlag true) (returnFlag false))
      (ready (y.bits ++ a) (x.bits ++ b)) (ready (y.mark :: (x.bits ++ a)) b)
      (1 + (toll y + (toll x + 1))) := by
    cases he : y.mark with
    | false => exact Within.no (hv.trans he) (hr false)
    | true => exact Within.yes (hv.trans he) (hr true)
  exact Within.seq (duplicate_ok x a b) (Within.seq (h a (x.bits ++ b)) hb)

def chooseCode (test yes no : Code) : Code :=
  .seq (probe test) (.branch frontBit (.seq consume yes) (.seq consume no))

def loopCode (test body : Code) : Code :=
  .loop (probe test) frontBit (.seq consume body) consume

theorem Maps.choose {test yes no : Code} {x y z : DataTree} {t u : ℕ}
    (ht : Maps test x y t) (h : Maps (if y.mark then yes else no) x z u) :
    Maps (chooseCode test yes no) x z (probeTime x y t + (1 + (1 + u))) := by
  intro a b
  have hp := probe_ok ht a b
  cases he : y.mark with
  | false =>
    rw [he] at hp h
    exact Within.seq hp (Within.no (by rfl)
      (Within.seq (consume_ok false (x.bits ++ a) b) (h a b)))
  | true =>
    rw [he] at hp h
    exact Within.seq hp (Within.yes (by rfl)
      (Within.seq (consume_ok true (x.bits ++ a) b) (h a b)))

theorem Maps.loop_stop {test body : Code} {x y : DataTree} {t : ℕ}
    (ht : Maps test x y t) (he : y.mark = false) :
    Maps (loopCode test body) x x (probeTime x y t + 1 + 1) := by
  intro a b
  have hp := probe_ok ht a b
  rw [he] at hp
  exact Within.stop hp (by rfl) (consume_ok false (x.bits ++ a) b)

theorem Maps.loop_step {test body : Code} {x y z w : DataTree} {t u v : ℕ}
    (ht : Maps test x y t) (he : y.mark = true) (hb : Maps body x z u)
    (hr : Maps (loopCode test body) z w v) :
    Maps (loopCode test body) x w (probeTime x y t + 1 + (1 + u) + v) := by
  intro a b
  have hp := probe_ok ht a b
  rw [he] at hp
  exact Within.again hp (by rfl)
    (Within.seq (consume_ok true (x.bits ++ a) b) (hb a b)) (hr a b)

/-! Uniform polynomial bounds. The index type can describe an arbitrary
family of related inputs and outputs. One fixed finite bit program must
work at every index. The size parameter is used only in the proof. -/

section Polynomial

variable {I J : Type}

def Modest (s f : I → ℕ) : Prop :=
  ∃ d : ℕ, ∀ i, f i ≤ (s i + 2) ^ d

namespace Modest

variable {s f g : I → ℕ}

theorem const (s : I → ℕ) (b : ℕ) : Modest s (fun _ => b) := by
  refine ⟨b, ?_⟩
  intro i
  exact (show b < 2 ^ b from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left (by omega) b)

theorem power (s : I → ℕ) (d : ℕ) : Modest s (fun i => (s i + 2) ^ d) :=
  ⟨d, fun _ => le_rfl⟩

theorem self (s : I → ℕ) : Modest s s := by
  refine ⟨1, ?_⟩
  intro i
  rw [pow_one]
  omega

theorem mono (h : Modest s f) (hle : ∀ i, g i ≤ f i) : Modest s g := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun i => (hle i).trans (hd i)⟩

theorem pull (h : Modest s f) (r : J → I) :
    Modest (fun j => s (r j)) (fun j => f (r j)) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun j => hd (r j)⟩

theorem mul (hf : Modest s f) (hg : Modest s g) :
    Modest s (fun i => f i * g i) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  refine ⟨d + e, ?_⟩
  intro i
  rw [pow_add]
  exact Nat.mul_le_mul (hd i) (he i)

theorem add (hf : Modest s f) (hg : Modest s g) :
    Modest s (fun i => f i + g i) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  refine ⟨d + e + 1, ?_⟩
  intro i
  have hbase : 1 ≤ s i + 2 := by omega
  have h₁ := (hd i).trans (pow_le_pow_right₀ hbase (Nat.le_add_right d e))
  have h₂ := (he i).trans (pow_le_pow_right₀ hbase (Nat.le_add_left e d))
  have h₃ := Nat.mul_le_mul_left ((s i + 2) ^ (d + e)) (show 2 ≤ s i + 2 by omega)
  change f i + g i ≤ (s i + 2) ^ (d + e + 1)
  rw [pow_succ]
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← Nat.mul_two]
  exact h₃

theorem pow (hf : Modest s f) (d : ℕ) : Modest s (fun i => f i ^ d) := by
  obtain ⟨e, he⟩ := hf
  refine ⟨e * d, ?_⟩
  intro i
  rw [pow_mul]
  exact Nat.pow_le_pow_left (he i) d

theorem change_scale {u : I → ℕ} (h : Modest s f) (hs : Modest u s) : Modest u f := by
  obtain ⟨d, hd⟩ := h
  exact ((hs.add (const u 2)).pow d).mono hd

theorem transfer_cost {x : I → DataTree}
    (h : Modest s (fun i => (x i).bits.length)) :
    Modest s (fun i => toll (x i)) := by
  have hu := ((const s 2).mul h).add (const s 1)
  exact (const s 1).add (hu.add hu)

end Modest

/-- The program and the polynomial degree are chosen before the family
index. A proof cannot use a separate circuit or an advice string for each
input. Both input size and the actual bit execution are bounded. -/
def Builds (s : I → ℕ) (x y : I → DataTree) : Prop :=
  Modest s (fun i => (x i).bits.length) ∧
    ∃ (p : Code) (t : I → ℕ), Modest s t ∧ ∀ i, Maps p (x i) (y i) (t i)

namespace Builds

variable {s : I → ℕ} {x y z : I → DataTree}

theorem output (h : Builds s x y) : Modest s (fun i => (y i).bits.length) := by
  obtain ⟨hx, _, _, ht, hr⟩ := h
  exact (hx.add ht).mono (fun i => (hr i).growth)

theorem uniform (h : Builds s x y) :
    ∃ (p : Code) (d : ℕ), ∀ i, Maps p (x i) (y i) ((s i + 2) ^ d) := by
  obtain ⟨_, p, _, ⟨d, hd⟩, hr⟩ := h
  exact ⟨p, d, fun i => (hr i).relax (hd i)⟩

theorem pull (h : Builds s x y) (r : J → I) :
    Builds (fun j => s (r j)) (fun j => x (r j)) (fun j => y (r j)) := by
  obtain ⟨hx, p, t, ht, hr⟩ := h
  exact ⟨hx.pull r, p, fun j => t (r j), ht.pull r, fun j => hr (r j)⟩

theorem change_scale {u : I → ℕ} (h : Builds s x y) (hs : Modest u s) :
    Builds u x y := by
  obtain ⟨hx, p, t, ht, hr⟩ := h
  exact ⟨hx.change_scale hs, p, t, ht.change_scale hs, hr⟩

theorem identity (hx : Modest s (fun i => (x i).bits.length)) : Builds s x x :=
  ⟨hx, .nop, _, Modest.const s 0, fun i => Maps.identity (x i)⟩

theorem seq (h : Builds s x y) (g : Builds s y z) : Builds s x z := by
  obtain ⟨hx, p, t, ht, hp⟩ := h
  obtain ⟨_, q, u, hu, hq⟩ := g
  exact ⟨hx, .seq p q, _, ht.add hu, fun i => (hp i).seq (hq i)⟩

theorem pair (h : Builds s x y) (g : Builds s x z) :
    Builds s x (fun i => .node (y i) (z i)) := by
  obtain ⟨hx, p, t, ht, hp⟩ := h
  obtain ⟨_, q, u, hu, hq⟩ := g
  have hc := hx.transfer_cost
  exact ⟨hx, pairCode p q, _, hc.add (hu.add (hc.add (ht.add (Modest.const s 1)))),
    fun i => (hp i).pair (hq i)⟩

theorem constant (hx : Modest s (fun i => (x i).bits.length)) (v : DataTree) :
    Builds s x (fun _ => v) := by
  induction v with
  | leaf =>
    exact ⟨hx, .seq discard (emit false), _, hx.transfer_cost.add (Modest.const s 1),
      fun i => Maps.leaf (x i)⟩
  | node a b ia ib => exact ia.pair ib

theorem projections (h : Builds s x (fun i => .node (y i) (z i))) :
    Builds s x y ∧ Builds s x z := by
  have ho := h.output
  have hy : Modest s (fun i => (y i).bits.length) := by
    apply ho.mono
    intro i
    simp only [DataTree.bits, List.length_cons, List.length_append]
    omega
  have hz : Modest s (fun i => (z i).bits.length) := by
    apply ho.mono
    intro i
    simp only [DataTree.bits, List.length_cons, List.length_append]
    omega
  have a := hy.transfer_cost
  have b := hz.transfer_cost
  constructor
  · exact h.seq ⟨ho, leftCode, _, (Modest.const s 1).add (a.add (b.add a)),
      fun i => Maps.left (y i) (z i)⟩
  · exact h.seq ⟨ho, rightCode, _, (Modest.const s 1).add a,
      fun i => Maps.right (y i) (z i)⟩

theorem uniform_probe (h : Builds s x y) :
    ∃ (p : Code) (d : ℕ), ∀ i, ∃ t, Maps p (x i) (y i) t ∧
      probeTime (x i) (y i) t ≤ (s i + 2) ^ d := by
  have hy := h.output
  obtain ⟨hx, p, t, ht, hp⟩ := h
  have a := hx.transfer_cost
  have b := hy.transfer_cost
  have hm : Modest s (fun i => probeTime (x i) (y i) (t i)) :=
    a.add (ht.add ((Modest.const s 1).add (b.add (a.add (Modest.const s 1)))))
  obtain ⟨d, hd⟩ := hm
  exact ⟨p, d, fun i => ⟨t i, hp i, hd i⟩⟩

/-- Each branch needs a correctness and cost proof only on the inputs
that actually enter it. The test itself is a uniformly bounded program. -/
theorem choose {flag : I → DataTree} (ht : Builds s x flag)
    (hy : Builds (fun j : {i // (flag i).mark = true} => s j.val)
      (fun j => x j.val) (fun j => y j.val))
    (hn : Builds (fun j : {i // (flag i).mark = false} => s j.val)
      (fun j => x j.val) (fun j => y j.val)) : Builds s x y := by
  obtain ⟨test, a, ha⟩ := ht.uniform_probe
  obtain ⟨yes, b, hb⟩ := hy.uniform
  obtain ⟨no, c, hc⟩ := hn.uniform
  have htime := (Modest.power s a).add ((Modest.const s 1).add
    ((Modest.const s 1).add ((Modest.power s b).add (Modest.power s c))))
  refine ⟨ht.1, chooseCode test yes no, _, htime, ?_⟩
  intro i
  obtain ⟨t, htest, hcost⟩ := ha i
  have hbranch : Maps (if (flag i).mark then yes else no) (x i) (y i)
      ((s i + 2) ^ b + (s i + 2) ^ c) := by
    cases he : (flag i).mark with
    | true =>
      have h : Maps yes (x i) (y i) ((s i + 2) ^ b) := hb ⟨i, he⟩
      exact h.relax (Nat.le_add_right _ _)
    | false =>
      have h : Maps no (x i) (y i) ((s i + 2) ^ c) := hc ⟨i, he⟩
      exact h.relax (Nat.le_add_left _ _)
  exact (Maps.choose htest hbranch).relax (Nat.add_le_add hcost le_rfl)

end Builds

abbrev Through (m : I → ℕ) := {j : I × ℕ // j.2 ≤ m j.1}
abbrev Before (m : I → ℕ) := {j : I × ℕ // j.2 < m j.1}

/-- A bounded iteration rule for a single fixed program. The guard is
computed at every visited state, including the last state. The iteration
count is a bound in the mathematical proof and need not be available to
the machine. -/
theorem Builds.iterate {s m : I → ℕ} (state flag : I → ℕ → DataTree)
    (hm : Modest s m)
    (hflag : ∀ i k, k ≤ m i → ((flag i k).mark = true ↔ k < m i))
    (ht : Builds (fun j : Through m => s j.val.1)
      (fun j => state j.val.1 j.val.2) (fun j => flag j.val.1 j.val.2))
    (hb : Builds (fun j : Before m => s j.val.1)
      (fun j => state j.val.1 j.val.2) (fun j => state j.val.1 (j.val.2 + 1))) :
    Builds s (fun i => state i 0) (fun i => state i (m i)) := by
  obtain ⟨test, a, ha⟩ := ht.uniform_probe
  obtain ⟨body, b, hbody⟩ := hb.uniform
  let B : I → ℕ := fun i => (s i + 2) ^ a + 1 + (1 + (s i + 2) ^ b)
  have hB : Modest s B :=
    ((Modest.power s a).add (Modest.const s 1)).add
      ((Modest.const s 1).add (Modest.power s b))
  have hin : Modest s (fun i => (state i 0).bits.length) :=
    ht.1.pull (fun i : I => (⟨(i, 0), Nat.zero_le _⟩ : Through m))
  refine ⟨hin, loopCode test body, _, (hm.add (Modest.const s 1)).mul hB, ?_⟩
  intro i
  have hguard (k : ℕ) (hk : k ≤ m i) : ∃ t,
      Maps test (state i k) (flag i k) t ∧
        probeTime (state i k) (flag i k) t ≤ (s i + 2) ^ a :=
    ha ⟨(i, k), hk⟩
  have hrun (d k : ℕ) (hk : k + d = m i) :
      Maps (loopCode test body) (state i k) (state i (m i)) ((d + 1) * B i) := by
    induction d generalizing k with
    | zero =>
      have he : k = m i := by omega
      subst k
      obtain ⟨t, htest, htime⟩ := hguard (m i) le_rfl
      have hstop : (flag i (m i)).mark = false := by
        cases hv : (flag i (m i)).mark with
        | false => rfl
        | true => exact False.elim ((Nat.lt_irrefl _) ((hflag i _ le_rfl).mp hv))
      apply (Maps.loop_stop (body := body) htest hstop).relax
      simp only [Nat.zero_add, Nat.one_mul]
      dsimp only [B]
      omega
    | succ d ih =>
      have hlt : k < m i := by omega
      obtain ⟨t, htest, htime⟩ := hguard k hlt.le
      have hgo := (hflag i k hlt.le).mpr hlt
      have hnext : Maps body (state i k) (state i (k + 1)) ((s i + 2) ^ b) :=
        hbody ⟨(i, k), hlt⟩
      have hrest := ih (k + 1) (by omega)
      apply (Maps.loop_step htest hgo hnext hrest).relax
      have he : (d.succ + 1) * B i = B i + (d + 1) * B i := by
        change ((d + 1) + 1) * B i = B i + (d + 1) * B i
        rw [Nat.add_mul (d + 1) 1, Nat.one_mul, Nat.add_comm]
      rw [he]
      apply Nat.add_le_add _ le_rfl
      dsimp only [B]
      omega
  exact hrun (m i) 0 (Nat.zero_add _)

end Polynomial

end FE214.BitMachine



namespace FE214.BitMachine

/-! Determinism of the finite-control execution relation. In particular,
a bounded execution witnesses termination and fixes the only possible
output and exact transition count. -/

theorem Exec.unique {p : Code} {s v : Bank} {k : ℕ} (h : Exec p s v k) :
    ∀ {w : Bank} {l : ℕ}, Exec p s w l → v = w ∧ k = l := by
  induction h with
  | nop s =>
    intro w l hw
    cases hw
    exact ⟨rfl, rfl⟩
  | step f s =>
    intro w l hw
    cases hw
    exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    intro w l hw
    cases hw with
    | seq h₁ h₂ =>
      obtain ⟨rfl, rfl⟩ := ih₁ h₁
      obtain ⟨rfl, rfl⟩ := ih₂ h₂
      exact ⟨rfl, rfl⟩
  | yes ht _ ih =>
    intro w l hw
    cases hw with
    | yes _ h' =>
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩
    | no ht' _ => simp [ht] at ht'
  | no ht _ ih =>
    intro w l hw
    cases hw with
    | yes ht' _ => simp [ht] at ht'
    | no _ h' =>
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩
  | stop _ ht _ ig ie =>
    intro w l hw
    cases hw with
    | stop hg' _ he' =>
      obtain ⟨rfl, rfl⟩ := ig hg'
      obtain ⟨rfl, rfl⟩ := ie he'
      exact ⟨rfl, rfl⟩
    | again hg' ht' _ _ =>
      obtain ⟨rfl, rfl⟩ := ig hg'
      simp [ht] at ht'
  | again _ ht _ _ ig ib ir =>
    intro w l hw
    cases hw with
    | stop hg' ht' _ =>
      obtain ⟨rfl, rfl⟩ := ig hg'
      simp [ht] at ht'
    | again hg' _ hb' hr' =>
      obtain ⟨rfl, rfl⟩ := ig hg'
      obtain ⟨rfl, rfl⟩ := ib hb'
      obtain ⟨rfl, rfl⟩ := ir hr'
      exact ⟨rfl, rfl⟩

theorem Within.unique {p : Code} {s v w : Bank} {k l : ℕ}
    (hv : Within p s v k) (hw : Within p s w l) : v = w := by
  obtain ⟨_, h, _⟩ := hv
  obtain ⟨_, h', _⟩ := hw
  exact (h.unique h').1

/-! The first joint win has a well-defined row-major position. The
position is recovered from the number of consumed cells, independently
of the labels on the unconsumed suffix. -/

section Positions

variable {α : Type}

theorem split_at_append (xs ys : List α) (a : α) :
    ∀ l r : List α, l ++ a :: r = xs ++ ys →
      (∃ u v : List α, u ++ a :: v = xs ∧ l.length = u.length) ∨
      (∃ u v : List α, u ++ a :: v = ys ∧ l.length = xs.length + u.length) := by
  induction xs with
  | nil =>
    intro l r h
    right
    exact ⟨l, r, h, by simp⟩
  | cons b xs ih =>
    intro l r h
    cases l with
    | nil =>
      have hab : a = b := (List.cons.inj h).1
      subst b
      exact Or.inl ⟨[], xs, rfl, rfl⟩
    | cons c l =>
      have h₁ : c = b := (List.cons.inj h).1
      have h₂ : l ++ a :: r = xs ++ ys := (List.cons.inj h).2
      subst c
      rcases ih l r h₂ with ⟨u, v, he, hl⟩ | ⟨u, v, he, hl⟩
      · left
        refine ⟨b :: u, v, ?_, ?_⟩
        · exact congrArg (List.cons b) he
        · simp only [List.length_cons, hl]
      · right
        refine ⟨u, v, he, ?_⟩
        simp only [List.length_cons]
        omega

theorem ofFn_position (m : ℕ) :
    ∀ (f : Fin m → α) (a : α) (l r : List α), l ++ a :: r = List.ofFn f →
      ∃ i : Fin m, f i = a ∧ l.length = i.val := by
  induction m with
  | zero =>
    intro f a l r h
    have hh := congrArg List.length h
    simp at hh
  | succ m ih =>
    intro f a l r h
    rw [List.ofFn_succ] at h
    cases l with
    | nil => exact ⟨0, (List.cons.inj h).1.symm, rfl⟩
    | cons b l =>
      obtain ⟨i, hi, hl⟩ := ih (fun j => f j.succ) a l r (List.cons.inj h).2
      exact ⟨i.succ, hi, congrArg Nat.succ hl⟩

variable {n : ℕ}

theorem grid_position (m : ℕ) :
    ∀ (f : Fin m → Fin n) (z : Cell n) (l r : List (Cell n)),
      l ++ z :: r = (List.ofFn f).flatMap
        (fun i => (indexList n).map (fun j => (i, j))) →
      ∃ i : Fin m, f i = z.1 ∧ l.length = i.val * n + z.2.val := by
  induction m with
  | zero =>
    intro f z l r h
    have hh := congrArg List.length h
    simp at hh
  | succ m ih =>
    intro f z l r h
    rw [List.ofFn_succ, List.flatMap_cons] at h
    rcases split_at_append _ _ z l r h with ⟨u, v, he, hl⟩ | ⟨u, v, he, hl⟩
    · rw [indexList, List.map_ofFn] at he
      obtain ⟨j, hj, hu⟩ := ofFn_position n _ z u v he
      have hpair : (f 0, j) = z := hj
      have hcol : j = z.2 := congrArg Prod.snd hpair
      refine ⟨0, congrArg Prod.fst hpair, ?_⟩
      rw [hl, hu, hcol]
      simp
    · obtain ⟨i, hi, hu⟩ := ih (fun j => f j.succ) z u v he
      refine ⟨i.succ, hi, ?_⟩
      rw [hl, List.length_map, indexList_length, hu]
      change n + (i.val * n + z.2.val) = (i.val + 1) * n + z.2.val
      ring

theorem cellList_position (z : Cell n) (l r : List (Cell n))
    (h : l ++ z :: r = cellList n) : l.length = z.1.val * n + z.2.val := by
  obtain ⟨i, hi, hl⟩ := grid_position n (fun i : Fin n => i) z l r h
  have he : i = z.1 := hi
  rw [he] at hl
  exact hl

end Positions

/-! Fixed bit programs for counters, division by the dimension and pure
strategy output. A run of true bits represents a nonnegative counter.
The two pure strategies are written as separate length-n vectors of bits. -/

def reps (b : Bool) : ℕ → Tape
  | 0 => []
  | k + 1 => b :: reps b k

theorem reps_length (b : Bool) (k : ℕ) : (reps b k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [reps, List.length_cons, ih]

theorem reps_replicate (b : Bool) (k : ℕ) : List.replicate k b = reps b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, reps, ih]

theorem reps_shift (b : Bool) (k : ℕ) (a : Tape) :
    reps b (k + 1) ++ a = reps b k ++ (b :: a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change b :: (reps b (k + 1) ++ a) = b :: (reps b k ++ (b :: a))
    rw [ih]

theorem reps_add (b : Bool) (k l : ℕ) :
    reps b (k + l) = reps b k ++ reps b l := by
  induction k with
  | zero => simp [reps]
  | succ k ih =>
    rw [Nat.succ_add, reps, reps, ih]
    rfl

theorem reps_reverse (b : Bool) (k : ℕ) : (reps b k).reverse = reps b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (b :: reps b k).reverse = reps b (k + 1)
    rw [List.reverse_cons, ih]
    simpa only [List.append_nil] using (reps_shift b k []).symm

def spin (test : Window → Bool) (f : Window → Moves) : Code :=
  .loop .nop test (.step f) .nop

theorem spin_stop {test : Window → Bool} {f : Window → Moves} {s : Bank}
    (ht : test (peek s) = false) : Within (spin test f) s s 1 :=
  Within.stop (Within.nop s) ht (Within.nop s)

theorem spin_step {test : Window → Bool} {f : Window → Moves} {s v : Bank} {k : ℕ}
    (ht : test (peek s) = true)
    (hr : Within (spin test f) (transition f s) v (2 * k + 1)) :
    Within (spin test f) s v (2 * (k + 1) + 1) := by
  have h : Within (spin test f) s v (0 + 1 + 1 + (2 * k + 1)) :=
    Within.again (Within.nop s) ht (Within.step f s) hr
  exact h.relax (by omega)

def hasA (v : Window) : Bool := v.a.isSome

def hasB (v : Window) : Bool := v.b.isSome

def clearSuffix : Code := spin hasA (fun _ => ⟨.take, .take, .stay, .stay⟩)

theorem clearSuffix_ok (a b c d : Tape) (h : a.length = b.length) :
    Within clearSuffix ⟨a, b, c, d⟩ ⟨[], [], c, d⟩ (2 * a.length + 1) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact spin_stop (by rfl)
    | cons y b => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have he : a.length = b.length := Nat.succ.inj h
      rw [List.length_cons]
      refine spin_step (by rfl) ?_
      exact ih b he

def countSeen : Code := spin hasBuffer (fun _ => ⟨.put true, .stay, .take, .take⟩)

theorem countSeen_ok (a c d e : Tape) (h : c.length = d.length) :
    Within countSeen ⟨a, [], c, d ++ e⟩ ⟨reps true c.length ++ a, [], [], e⟩
      (2 * c.length + 1) := by
  induction c generalizing a d with
  | nil =>
    cases d with
    | nil => exact spin_stop (by rfl)
    | cons y d => simp at h
  | cons x c ih =>
    cases d with
    | nil => simp at h
    | cons y d =>
      have he : c.length = d.length := Nat.succ.inj h
      rw [List.length_cons, reps_shift]
      refine spin_step (by rfl) ?_
      exact ih (true :: a) d he

def divBank (k j i d : ℕ) : Bank :=
  ⟨reps true k, reps true j, reps true i, reps true d⟩

def takePosition : Code := .seq clearSuffix countSeen

theorem takePosition_ok {n : ℕ} (g : Game n) (todo seen : List (Cell n)) :
    Within takePosition (scanState g todo seen) (divBank seen.length 0 0 n)
      ((2 * todo.length + 1) + (2 * seen.length + 1)) := by
  let a := todo.map (fun z => (g z).1)
  let b := todo.map (fun z => (g z).2)
  let c := seen.map (fun z => (g z).1)
  let d := seen.map (fun z => (g z).2)
  have ha : a.length = todo.length := by simp [a]
  have hb : b.length = todo.length := by simp [b]
  have hc : c.length = seen.length := by simp [c]
  have hd : d.length = seen.length := by simp [d]
  have h₁ := clearSuffix_ok a b c (d ++ List.replicate n true) (ha.trans hb.symm)
  have h₂ := countSeen_ok [] c d (List.replicate n true) (hc.trans hd.symm)
  rw [ha] at h₁
  rw [hc, List.append_nil] at h₂
  have h := Within.seq h₁ h₂
  change Within takePosition (scanState g todo seen)
    ⟨reps true seen.length, [], [], List.replicate n true⟩ _ at h
  rw [reps_replicate] at h
  exact h

/-! While the first stack is nonempty, decrement the remaining position
and the remaining width of the row. At a row boundary transfer the
column counter back to the width stack and increment the row counter. -/

def resetColumns : Code := spin hasB (fun _ => ⟨.stay, .take, .stay, .put true⟩)

theorem resetColumns_ok (j : ℕ) (a c d : Tape) :
    Within resetColumns ⟨a, reps true j, c, d⟩ ⟨a, [], c, reps true j ++ d⟩
      (2 * j + 1) := by
  induction j generalizing d with
  | zero => exact spin_stop (by rfl)
  | succ j ih =>
    rw [reps_shift]
    refine spin_step (by rfl) ?_
    exact ih (true :: d)

def advanceMove : Window → Moves := fun _ => ⟨.take, .put true, .stay, .take⟩

def incrementRow : Window → Moves := fun _ => ⟨.stay, .stay, .put true, .stay⟩

def marchBody : Code := .seq (.step advanceMove)
  (.branch hasDebt .nop (.seq resetColumns (.step incrementRow)))

def march : Code := .loop .nop hasA marchBody .nop

theorem march_next {k j i d t : ℕ} {v : Bank}
    (h : Within march (divBank k (j + 1) i (d + 1)) v t) :
    Within march (divBank (k + 1) j i (d + 2)) v (3 + t) := by
  have hm : Within (.step advanceMove) (divBank (k + 1) j i (d + 2))
      (divBank k (j + 1) i (d + 1)) 1 := Within.step _ _
  have hb : Within marchBody (divBank (k + 1) j i (d + 2))
      (divBank k (j + 1) i (d + 1)) (1 + (1 + 0)) :=
    Within.seq hm (Within.yes (by rfl) (Within.nop _))
  exact Within.again (Within.nop _) (by rfl) hb h

theorem march_wrap {k j i t : ℕ} {v : Bank}
    (h : Within march (divBank k 0 (i + 1) (j + 1)) v t) :
    Within march (divBank (k + 1) j i 1) v (2 * (j + 1) + 5 + t) := by
  have hm : Within (.step advanceMove) (divBank (k + 1) j i 1)
      (divBank k (j + 1) i 0) 1 := Within.step _ _
  have hr : Within resetColumns (divBank k (j + 1) i 0)
      (divBank k 0 i (j + 1)) (2 * (j + 1) + 1) := by
    have hx := resetColumns_ok (j + 1) (reps true k) (reps true i) []
    rw [List.append_nil] at hx
    exact hx
  have hi : Within (.step incrementRow) (divBank k 0 i (j + 1))
      (divBank k 0 (i + 1) (j + 1)) 1 := Within.step _ _
  have hb : Within marchBody (divBank (k + 1) j i 1)
      (divBank k 0 (i + 1) (j + 1)) (1 + (1 + (2 * (j + 1) + 1 + 1))) :=
    Within.seq hm (Within.no (by rfl) (Within.seq hr hi))
  have he : Within march (divBank (k + 1) j i 1) v
      (0 + 1 + (1 + (1 + (2 * (j + 1) + 1 + 1))) + t) :=
    Within.again (Within.nop _) (by rfl) hb h
  exact he.relax (by omega)

theorem march_part (j : ℕ) {v : Bank} :
    ∀ k i d t : ℕ, Within march (divBank k j i (d + 1)) v t →
      Within march (divBank (j + k) 0 i (j + (d + 1))) v (3 * j + t) := by
  induction j with
  | zero =>
    intro k i d t h
    simpa only [Nat.zero_add, Nat.mul_zero] using h
  | succ j ih =>
    intro k i d t h
    have h' := ih (k + 1) i (d + 1) (3 + t) (march_next h)
    rw [show j.succ + k = j + (k + 1) by omega,
      show j.succ + (d + 1) = j + (d + 1 + 1) by omega]
    exact h'.relax (by omega)

theorem march_row {n k i t : ℕ} {v : Bank} (hn : 1 ≤ n)
    (h : Within march (divBank k 0 (i + 1) n) v t) :
    Within march (divBank (n + k) 0 i n) v (5 * n + 2 + t) := by
  cases n with
  | zero => omega
  | succ j =>
    have hw := march_wrap h
    have hp := march_part j (k + 1) i 0 _ hw
    rw [show j.succ + k = j + (k + 1) by omega]
    exact hp.relax (by omega)

theorem march_divide (n i j : ℕ) (hj : j < n) :
    ∀ a : ℕ, Within march (divBank (i * n + j) 0 a n)
      (divBank 0 j (a + i) (n - j)) (i * (5 * n + 2) + (3 * j + 1)) := by
  induction i with
  | zero =>
    intro a
    have hstop : Within march (divBank 0 j a (n - (j + 1) + 1))
        (divBank 0 j a (n - (j + 1) + 1)) 1 :=
      Within.stop (Within.nop _) (by rfl) (Within.nop _)
    have h := march_part j 0 a (n - (j + 1)) 1 hstop
    rw [show j + (n - (j + 1) + 1) = n by omega,
      show n - (j + 1) + 1 = n - j by omega] at h
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] using h
  | succ i ih =>
    intro a
    have h := march_row (n := n) (by omega) (ih (a + 1))
    rw [show a + 1 + i = a + i.succ by omega,
      show n + (i * n + j) = i.succ * n + j by rw [Nat.succ_mul]; omega] at h
    apply h.relax
    rw [Nat.succ_mul i (5 * n + 2)]
    omega

/-! The pure output represents each probability by one bit. -/

variable {n : ℕ}

def hot (i : Fin n) : Tape := reps false i.val ++ true :: reps false (n - (i.val + 1))

theorem hot_length (i : Fin n) : (hot i).length = n := by
  have hi := i.isLt
  rw [hot, List.length_append, List.length_cons, reps_length, reps_length]
  omega

theorem hot_reverse (i : Fin n) :
    (hot i).reverse = reps false (n - (i.val + 1)) ++ true :: reps false i.val := by
  simp [hot, List.reverse_append, reps_reverse, List.append_assoc]

def digit : Tape → ℕ → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: xs, k + 1 => digit xs k

theorem digit_blank (m k : ℕ) : digit (reps false m) k = false := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem digit_hot_aux (a b k : ℕ) :
    digit (reps false a ++ true :: reps false b) k = decide (k = a) := by
  induction a generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      change digit (reps false b) k = decide (k.succ = 0)
      simp [digit_blank]
  | succ a ih =>
    cases k with
    | zero =>
      change false = decide (0 = a.succ)
      simp
    | succ k =>
      change digit (reps false a ++ true :: reps false b) k = decide (k.succ = a.succ)
      rw [ih]
      simp

def readPure (w : Tape) : Mix n := fun i => bit (digit w i.val)

theorem readPure_hot (i : Fin n) : readPure (hot i) = pointMass i := by
  funext k
  rw [readPure, hot, digit_hot_aux]
  have he : k.val = i.val ↔ k = i := ⟨Fin.ext, fun h => congrArg Fin.val h⟩
  by_cases h : k = i
  · simp [bit, pointMass, h]
  · have hv : k.val ≠ i.val := fun h' => h (he.mp h')
    simp [bit, pointMass, h, hv]

def zerosB : Code := spin hasB (fun _ => ⟨.put false, .take, .stay, .stay⟩)

def zerosD : Code := spin hasDebt (fun _ => ⟨.put false, .stay, .stay, .take⟩)

theorem zerosB_ok (k : ℕ) (a c d : Tape) :
    Within zerosB ⟨a, reps true k, c, d⟩ ⟨reps false k ++ a, [], c, d⟩
      (2 * k + 1) := by
  induction k generalizing a with
  | zero => exact spin_stop (by rfl)
  | succ k ih =>
    rw [reps_shift]
    refine spin_step (by rfl) ?_
    exact ih (false :: a)

theorem zerosD_ok (k : ℕ) (a b c : Tape) :
    Within zerosD ⟨a, b, c, reps true k⟩ ⟨reps false k ++ a, b, c, []⟩
      (2 * k + 1) := by
  induction k generalizing a with
  | zero => exact spin_stop (by rfl)
  | succ k ih =>
    rw [reps_shift]
    refine spin_step (by rfl) ?_
    exact ih (false :: a)

def markD : Window → Moves := fun _ => ⟨.put true, .stay, .stay, .take⟩

def writeColumn : Code := .seq zerosB (.seq (.step markD) zerosD)

theorem writeColumn_ok (j : Fin n) (c : Tape) :
    Within writeColumn ⟨[], reps true j.val, c, reps true (n - j.val)⟩
      ⟨(hot j).reverse, [], c, []⟩ (2 * n + 3) := by
  let d := n - (j.val + 1)
  have hj := j.isLt
  have he : n - j.val = d + 1 := by dsimp only [d]; omega
  have h₁ := zerosB_ok j.val [] c (reps true (d + 1))
  rw [List.append_nil] at h₁
  have h₂ : Within (.step markD)
      ⟨reps false j.val, [], c, reps true (d + 1)⟩
      ⟨true :: reps false j.val, [], c, reps true d⟩ 1 := Within.step _ _
  have h₃ := zerosD_ok d (true :: reps false j.val) [] c
  rw [he, hot_reverse]
  apply (Within.seq h₁ (Within.seq h₂ h₃)).relax
  dsimp only [d]
  omega

/-- Reverse the completed column vector and reconstruct a length counter
at the same time, without rereading either payoff matrix. -/
def copyColumn : Code := spin hasA
  (fun v => ⟨.take, .put true, .stay, .put (frontBit v)⟩)

theorem copyColumn_ok (xs b c d : Tape) :
    Within copyColumn ⟨xs, b, c, d⟩
      ⟨[], reps true xs.length ++ b, c, xs.reverse ++ d⟩ (2 * xs.length + 1) := by
  induction xs generalizing b d with
  | nil => exact spin_stop (by rfl)
  | cons x xs ih =>
    rw [List.length_cons, reps_shift, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    refine spin_step (by rfl) ?_
    exact ih (true :: b) (x :: d)

def rowPrefix : Code := spin hasBuffer
  (fun _ => ⟨.put false, .take, .take, .stay⟩)

theorem rowPrefix_ok (k : ℕ) (a b d : Tape) :
    Within rowPrefix ⟨a, reps true k ++ b, reps true k, d⟩
      ⟨reps false k ++ a, b, [], d⟩ (2 * k + 1) := by
  induction k generalizing a with
  | zero => exact spin_stop (by rfl)
  | succ k ih =>
    rw [reps_shift false]
    refine spin_step (by rfl) ?_
    exact ih (false :: a)

def markB : Window → Moves := fun _ => ⟨.put true, .take, .stay, .stay⟩

def writeRow : Code := .seq rowPrefix (.seq (.step markB) zerosB)

theorem writeRow_ok (i : Fin n) (d : Tape) :
    Within writeRow ⟨[], reps true n, reps true i.val, d⟩
      ⟨(hot i).reverse, [], [], d⟩ (2 * n + 3) := by
  let m := n - (i.val + 1)
  have hi := i.isLt
  have he : reps true n = reps true i.val ++ reps true (m + 1) := by
    rw [← reps_add]
    exact congrArg (reps true) (by dsimp only [m]; omega)
  have h₁ := rowPrefix_ok i.val [] (reps true (m + 1)) d
  rw [List.append_nil] at h₁
  have h₂ : Within (.step markB)
      ⟨reps false i.val, reps true (m + 1), [], d⟩
      ⟨true :: reps false i.val, reps true m, [], d⟩ 1 := Within.step _ _
  have h₃ := zerosB_ok m (true :: reps false i.val) [] d
  rw [he, hot_reverse]
  apply (Within.seq h₁ (Within.seq h₂ h₃)).relax
  dsimp only [m]
  omega

def reverseRow : Code := spin hasA
  (fun v => ⟨.take, .put (frontBit v), .stay, .stay⟩)

theorem reverseRow_ok (xs b c d : Tape) :
    Within reverseRow ⟨xs, b, c, d⟩ ⟨[], xs.reverse ++ b, c, d⟩
      (2 * xs.length + 1) := by
  induction xs generalizing b with
  | nil => exact spin_stop (by rfl)
  | cons x xs ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine spin_step (by rfl) ?_
    exact ih (x :: b)

def pureBank (i j : Fin n) : Bank := ⟨[], hot i, [], hot j⟩

def writePure : Code := .seq writeColumn (.seq copyColumn (.seq writeRow reverseRow))

theorem writePure_ok (i j : Fin n) :
    Within writePure (divBank 0 j.val i.val (n - j.val)) (pureBank i j)
      (8 * n + 8) := by
  have h₁ := writeColumn_ok j (reps true i.val)
  have h₂ := copyColumn_ok (hot j).reverse [] (reps true i.val) []
  rw [List.reverse_reverse, List.length_reverse, hot_length, List.append_nil,
    List.append_nil] at h₂
  have h₃ := writeRow_ok i (hot j)
  have h₄ := reverseRow_ok (hot i).reverse [] [] (hot j)
  rw [List.reverse_reverse, List.length_reverse, hot_length, List.append_nil] at h₄
  exact (Within.seq h₁ (Within.seq h₂ (Within.seq h₃ h₄))).relax (by omega)

def pureBits : Code := .seq takePosition (.seq march writePure)

theorem dimension_le_area (n : ℕ) (hn : 1 ≤ n) : n ≤ n * n := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hn

/-- The entire pure-output branch, from the state immediately after the
joint-win scan. The two vector writes and the quotient computation are
included in the transition count. -/
theorem pureBits_ok (g : Game n) (z : Cell n) (seen xs : List (Cell n))
    (h : seen.reverse ++ z :: xs = cellList n) :
    Within pureBits (scanState g (z :: xs) seen) (pureBank z.1 z.2) (24 * (n * n)) := by
  have hpos := cellList_position z seen.reverse xs h
  rw [List.length_reverse] at hpos
  have hlen := congrArg List.length h
  rw [List.length_append, List.length_reverse, cellList_length] at hlen
  have h₁ := takePosition_ok g (z :: xs) seen
  have h₂ := march_divide n z.1.val z.2.val z.2.isLt 0
  rw [Nat.zero_add, ← hpos] at h₂
  have h₃ := writePure_ok z.1 z.2
  apply (Within.seq h₁ (Within.seq h₂ h₃)).relax
  have hi := z.1.isLt
  have hj := z.2.isLt
  have hn : 1 ≤ n := by omega
  have harea := dimension_le_area n hn
  have hm := Nat.mul_le_mul_right (5 * n + 2)
    (show z.1.val + 1 ≤ n from hi)
  have he : n * (5 * n + 2) = 5 * (n * n) + 2 * n := by ring
  rw [Nat.add_mul z.1.val 1 (5 * n + 2), Nat.one_mul, he] at hm
  omega

/-! Packing the saved game after the joint-win search fails. The result
is a tree containing a unary dimension and a row-major list of ordered
pairs of bits. The transformation is a fixed bit program. -/

def boolTree : Bool → DataTree
  | false => .leaf
  | true => .node .leaf .leaf

def labelTree (z : Label) : DataTree := .node (boolTree z.1) (boolTree z.2)

def labelsTree : List Label → DataTree
  | [] => .leaf
  | a :: xs => .node (labelTree a) (labelsTree xs)

def countTree : ℕ → DataTree
  | 0 => .leaf
  | k + 1 => .node .leaf (countTree k)

def gameTree (g : Game n) : DataTree :=
  .node (countTree n) (labelsTree ((cellList n).map g))

theorem pushA_ok (b : Bool) (a u c d : Tape) :
    Within (emit b) ⟨a, u, c, d⟩ ⟨b :: a, u, c, d⟩ 1 := Within.step _ _

def prependBool (test : Window → Bool) : Code :=
  .branch test (.seq (emit false) (.seq (emit false) (emit true))) (emit false)

theorem prependBool_ok (test : Window → Bool) (a u c d : Tape) (x : Bool)
    (h : test (peek ⟨a, u, c, d⟩) = x) :
    Within (prependBool test) ⟨a, u, c, d⟩ ⟨(boolTree x).bits ++ a, u, c, d⟩ 4 := by
  cases x with
  | false =>
    have he : Within (prependBool test) ⟨a, u, c, d⟩ ⟨false :: a, u, c, d⟩ (1 + 1) :=
      Within.no h (pushA_ok false a u c d)
    exact he.relax (by decide)
  | true =>
    exact Within.yes h (Within.seq (pushA_ok false a u c d)
      (Within.seq (pushA_ok false _ u c d) (pushA_ok true _ u c d)))

def readC (v : Window) : Bool := v.c.getD false

def readD (v : Window) : Bool := v.d.getD false

def closeCell : Window → Moves := fun _ => ⟨.put true, .stay, .take, .take⟩

def packCell : Code := .seq (prependBool readD)
  (.seq (prependBool readC) (.seq (emit true) (.step closeCell)))

def packCells : Code := .loop .nop hasBuffer packCell .nop

def packing (xs ys : List Label) (d : Tape) : Bank :=
  ⟨(labelsTree ys).bits, [], xs.map Prod.fst, xs.map Prod.snd ++ d⟩

theorem packCell_ok (x : Label) (xs ys : List Label) (d : Tape) :
    Within packCell (packing (x :: xs) ys d) (packing xs (x :: ys) d) 10 := by
  let a := (labelsTree ys).bits
  let c := x.1 :: xs.map Prod.fst
  let u := x.2 :: (xs.map Prod.snd ++ d)
  have h₁ := prependBool_ok readD a [] c u x.2 (by rfl)
  have h₂ := prependBool_ok readC ((boolTree x.2).bits ++ a) [] c u x.1 (by rfl)
  let w := (boolTree x.1).bits ++ ((boolTree x.2).bits ++ a)
  have h₃ := pushA_ok true w [] c u
  have h₄ : Within (.step closeCell) ⟨true :: w, [], c, u⟩
      ⟨true :: true :: w, [], xs.map Prod.fst, xs.map Prod.snd ++ d⟩ 1 :=
    Within.step _ _
  have ht := Within.seq h₁ (Within.seq h₂ (Within.seq h₃ h₄))
  have he : (labelsTree (x :: ys)).bits = true :: true :: w := by
    simp only [labelsTree, labelTree, DataTree.bits, List.cons_append,
      List.append_assoc, w, a]
  unfold packing
  rw [he]
  exact ht

theorem packCells_ok (xs ys : List Label) (d : Tape) :
    Within packCells (packing xs ys d) (packing [] (xs.reverse ++ ys) d)
      (11 * xs.length + 1) := by
  induction xs generalizing ys with
  | nil => exact Within.stop (Within.nop _) (by rfl) (Within.nop _)
  | cons x xs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    have ht : hasBuffer (peek (packing (x :: xs) ys d)) = true := rfl
    have hr := Within.again (Within.nop _) ht (packCell_ok x xs ys d) (ih (x :: ys))
    exact hr.relax (by omega)

def growCount : Code := .seq (emit false)
  (.step (fun _ => ⟨.put true, .stay, .stay, .take⟩))

def packCount : Code := .loop .nop hasDebt growCount .nop

theorem packCount_ok (k a : ℕ) (l : Tape) :
    Within packCount ⟨(countTree a).bits ++ l, [], [], reps true k⟩
      (ready ((countTree (a + k)).bits ++ l) []) (3 * k + 1) := by
  induction k generalizing a with
  | zero => exact Within.stop (Within.nop _) (by rfl) (Within.nop _)
  | succ k ih =>
    have ht : hasDebt (peek ⟨(countTree a).bits ++ l, [], [], reps true (k + 1)⟩) = true := rfl
    have hb : Within growCount ⟨(countTree a).bits ++ l, [], [], reps true (k + 1)⟩
        ⟨(countTree (a + 1)).bits ++ l, [], [], reps true k⟩ (1 + 1) :=
      Within.seq (pushA_ok false _ _ _ _) (Within.step _ _)
    have hr := Within.again (Within.nop _) ht hb (ih (a + 1))
    rw [show a + k.succ = a + 1 + k by omega]
    exact hr.relax (by omega)

def savedInput (g : Game n) : Bank :=
  ⟨[], [], (rowInput g).reverse, (colInput g).reverse ++ List.replicate n true⟩

def prepareBits : Code := .seq (emit false)
  (.seq packCells (.seq (emit false) (.seq packCount (emit true))))

def prepareCost (n : ℕ) : ℕ := 1 + ((11 * (n * n) + 1) + (1 + ((3 * n + 1) + 1)))

/-- The packing operation works for every saved input. Its proof does
not need the probability of reaching this branch to be positive. -/
theorem prepareBits_ok (g : Game n) :
    Within prepareBits (savedInput g) (ready (gameTree g).bits []) (prepareCost n) := by
  let xs := (cellList n).map g
  let d := List.replicate n true
  let l := (labelsTree xs).bits
  have hstart : Within (emit false) (savedInput g) (packing xs.reverse [] d) 1 := by
    have he : packing xs.reverse [] d =
        (⟨[false], [], (rowInput g).reverse, (colInput g).reverse ++ d⟩ : Bank) := by
      simp [packing, xs, labelsTree, DataTree.bits, List.map_reverse,
        List.map_map, rowInput, colInput, Function.comp_def]
    rw [he]
    exact pushA_ok false _ _ _ _
  have hcells := packCells_ok xs.reverse [] d
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hcells
  have hlen : xs.length = n * n := by
    dsimp only [xs]
    rw [List.length_map, cellList_length]
  rw [hlen] at hcells
  have hseed : Within (emit false) (packing [] xs d)
      ⟨(countTree 0).bits ++ l, [], [], reps true n⟩ 1 := by
    have hd : d = reps true n := reps_replicate true n
    rw [hd]
    exact pushA_ok false l [] [] _
  have hcount := packCount_ok n 0 l
  rw [Nat.zero_add] at hcount
  have hend : Within (emit true) (ready ((countTree n).bits ++ l) [])
      (ready (gameTree g).bits []) 1 := emit_ok true _ _
  exact Within.seq hstart (Within.seq hcells (Within.seq hseed (Within.seq hcount hend)))

theorem prepareCost_upper (n : ℕ) (hn : 1 ≤ n) : prepareCost n ≤ 20 * (n * n) := by
  have h := dimension_le_area n hn
  unfold prepareCost
  omega

theorem gameTree_size (g : Game n) (hn : 1 ≤ n) :
    (gameTree g).bits.length ≤ 20 * (n * n) := by
  have h := (prepareBits_ok g).growth
  change (gameTree g).bits.length ≤ 0 + prepareCost n at h
  rw [Nat.zero_add] at h
  exact h.trans (prepareCost_upper n hn)

/-! Routing at the bit level. If a joint win is found then the first
stack is nonempty at the end of the scan. Otherwise both consumed
prefixes are exactly the reversed input matrices. -/

def route (slow : Code) : Code :=
  .seq scanBits (.branch hasA pureBits (.seq prepareBits slow))

theorem route_win (slow : Code) (g : Game n) {z : Cell n} (hw : findWin g = some z) :
    Within (route slow) (inputState g) (pureBank z.1 z.2) (32 * (n * n)) := by
  obtain ⟨seen, todo, hdec, hhead, hscan⟩ := scanBits_ok g
  cases todo with
  | nil => simp [hw] at hhead
  | cons v vs =>
    have hv : v = z := Option.some.inj (hhead.trans hw)
    subst v
    have htest : hasA (peek (scanState g (z :: vs) seen)) = true := rfl
    have hbranch : Within (.branch hasA pureBits (.seq prepareBits slow))
        (scanState g (z :: vs) seen) (pureBank z.1 z.2) (1 + 24 * (n * n)) :=
      Within.yes htest (pureBits_ok g z seen vs hdec)
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le z.1.val |>.trans_lt z.1.isLt)
    have harea := dimension_le_area n hn
    exact (Within.seq hscan hbranch).relax (by omega)

theorem route_miss {slow : Code} {x : DataTree} {t : ℕ} (g : Game n)
    (hn : 1 ≤ n) (hw : findWin g = none) (h : Maps slow (gameTree g) x t) :
    Within (route slow) (inputState g) (ready x.bits []) (32 * (n * n) + t) := by
  have hscan : Within scanBits (inputState g) (savedInput g) (2 * (n * n) + 1) :=
    scanBits_failure g hw
  have hs : Within slow (ready (gameTree g).bits []) (ready x.bits []) t := by
    simpa only [List.append_nil] using h [] []
  have hb : Within (.branch hasA pureBits (.seq prepareBits slow))
      (savedInput g) (ready x.bits []) (1 + (prepareCost n + t)) :=
    Within.no (by rfl) (Within.seq (prepareBits_ok g) hs)
  have hcost := prepareCost_upper n hn
  have harea := dimension_le_area n hn
  exact (Within.seq hscan hb).relax (by omega)

/-! A concrete output format for the remaining bit programs. A binary
natural is a least-significant-bit-first list. An integer has a sign
flag and a binary magnitude. A strategy has an integer denominator and
a list of integer numerators, one for each pure action. -/

def DataTree.spine : DataTree → ℕ
  | .leaf => 0
  | .node _ t => t.spine + 1

def DataTree.entry : DataTree → ℕ → DataTree
  | .leaf, _ => .leaf
  | .node x _, 0 => x
  | .node _ t, k + 1 => t.entry k

def DataTree.natural : DataTree → ℕ
  | .leaf => 0
  | .node b t => (if b.mark then 1 else 0) + 2 * t.natural

def DataTree.integer : DataTree → ℤ
  | .leaf => 0
  | .node sign magnitude =>
    if sign.mark then -(magnitude.natural : ℤ) else (magnitude.natural : ℤ)

def binaryMix (den nums : DataTree) : Mix n :=
  fun i => ((nums.entry i.val).integer : ℚ) / (den.integer : ℚ)

def TreeSolution (g : Game n) (x : DataTree) : Prop :=
  ∃ a b u v : DataTree, x = .node (.node a u) (.node b v) ∧
    a.integer ≠ 0 ∧ b.integer ≠ 0 ∧ u.spine = n ∧ v.spine = n ∧
    IsNash g (binaryMix a u) (binaryMix b v)

/-- The prefix-tree representation has a unique boundary, including
when the subtree is embedded in a larger stack. -/
theorem DataTree.bits_prefix (x y : DataTree) (a b : Tape)
    (h : x.bits ++ a = y.bits ++ b) : x = y ∧ a = b := by
  induction x generalizing y a b with
  | leaf =>
    cases y with
    | leaf => exact ⟨rfl, (List.cons.inj h).2⟩
    | node u v => simp [DataTree.bits] at h
  | node x z ix iz =>
    cases y with
    | leaf => simp [DataTree.bits] at h
    | node y w =>
      have he : x.bits ++ (z.bits ++ a) = y.bits ++ (w.bits ++ b) := by
        simpa [DataTree.bits, List.append_assoc] using h
      obtain ⟨hxy, ht⟩ := ix y (z.bits ++ a) (w.bits ++ b) he
      obtain ⟨hzw, hab⟩ := iz w a b ht
      rw [hxy, hzw]
      exact ⟨rfl, hab⟩

theorem DataTree.bits_injective : Function.Injective DataTree.bits := by
  intro x y h
  exact (DataTree.bits_prefix x y [] [] (by simpa only [List.append_nil] using h)).1

def Printed (g : Game n) (s : Bank) : Prop :=
  (s.a = [] ∧ s.c = [] ∧ s.b.length = n ∧ s.d.length = n ∧
    IsNash g (readPure s.b) (readPure s.d)) ∨
  ∃ x : DataTree, s = ready x.bits [] ∧ TreeSolution g x

theorem printed_win (g : Game n) {z : Cell n} (hw : findWin g = some z) :
    Printed g (pureBank z.1 z.2) := by
  have hz : g z = (true, true) :=
    firstSatisfying_sound (fun t => g t = (true, true)) (cellList n) hw
  left
  refine ⟨rfl, rfl, hot_length _, hot_length _, ?_⟩
  change IsNash g (readPure (hot z.1)) (readPure (hot z.2))
  rw [readPure_hot, readPure_hot]
  exact pure_nash hz

/-- Full execution and correctness on every input containing a joint win.
This theorem holds for any choice of the continuation program. -/
theorem pure_branch_bit_correct (slow : Code) (g : Game n) (hw : findWin g ≠ none) :
    ∃ v : Bank, Within (route slow) (inputState g) v (32 * (n * n)) ∧ Printed g v := by
  cases he : findWin g with
  | none => exact False.elim (hw he)
  | some z => exact ⟨_, route_win slow g he, printed_win g he⟩

/-! Two separate implementation specifications. The programs must be
fixed across dimensions and must preserve arbitrary surrounding data.
The second search returns a leaf precisely when no certificate exists.
The exponential program is required only on the remaining games. -/

def ScreenSpec (screen : Code) (d : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ g : Game n, findWin g = none →
    ∃ x : DataTree, Maps screen (gameTree g) x ((n + 2) ^ d) ∧
      (x.mark = false ↔ findCertificate g = none) ∧
      (x.mark = true → TreeSolution g x)

def RescueSpec (rescue : Code) (e : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ g : Game n, shortSearch g = none →
    ∃ x : DataTree, Maps rescue (gameTree g) x ((2 ^ n + 2) ^ e) ∧ TreeSolution g x

def assembled (screen rescue : Code) : Code :=
  route (chooseCode screen screen rescue)

def bitBudget (d e n : ℕ) (g : Game n) : ℕ :=
  512 * (n * n) + onMissing (findWin g) (16 * (n + 2) ^ d) +
    onMissing (shortSearch g) ((2 ^ n + 2) ^ e)

theorem onMissing_le {α : Type} (o : Option α) (t : ℕ) : onMissing o t ≤ t := by
  cases o <;> simp [onMissing]

theorem probeTime_upper {p : Code} {x y : DataTree} {t : ℕ}
    (h : Maps p x y t) : probeTime x y t ≤ 12 * x.bits.length + 5 * t + 11 := by
  have hg := h.growth
  unfold probeTime toll
  omega

/-- The actual bit-program composition, including the cost of computing
the screen twice if it succeeds. The proof uses no unit-cost arithmetic
assumption. The two component specifications remain independent goals. -/
theorem assembled_within {screen rescue : Code} {d e : ℕ}
    (hs : ScreenSpec screen d) (hr : RescueSpec rescue e)
    (g : Game n) (hn : 1 ≤ n) :
    ∃ v : Bank, Within (assembled screen rescue) (inputState g) v (bitBudget d e n g) ∧
      Printed g v := by
  cases hw : findWin g with
  | some z =>
    refine ⟨pureBank z.1 z.2, ?_, printed_win g hw⟩
    apply (route_win (chooseCode screen screen rescue) g hw).relax
    unfold bitBudget
    omega
  | none =>
    obtain ⟨x, hx, hf, hc⟩ := hs n hn g hw
    have hp := probeTime_upper hx
    have hsize := gameTree_size g hn
    have harea := dimension_le_area n hn
    cases hm : x.mark with
    | true =>
      have hb : Maps (if x.mark then screen else rescue) (gameTree g) x
          ((n + 2) ^ d) := by
        rw [hm]
        exact hx
      have hmapped := Maps.choose hx hb
      refine ⟨ready x.bits [], ?_, Or.inr ⟨x, rfl, hc hm⟩⟩
      apply (route_miss g hn hw hmapped).relax
      rw [bitBudget, hw, onMissing]
      omega
    | false =>
      have hcert := hf.mp hm
      have hshort : shortSearch g = none := by simp [shortSearch, hw, hcert]
      obtain ⟨y, hy, hgood⟩ := hr n hn g hshort
      have hb : Maps (if x.mark then screen else rescue) (gameTree g) y
          ((2 ^ n + 2) ^ e) := by
        rw [hm]
        exact hy
      have hmapped := Maps.choose hx hb
      refine ⟨ready y.bits [], ?_, Or.inr ⟨y, rfl, hgood⟩⟩
      apply (route_miss g hn hw hmapped).relax
      rw [bitBudget, hw, hshort]
      simp only [onMissing]
      omega

/-- Every execution of the composed program returns the same correct
answer and obeys the bound witnessed by the terminating execution. -/
theorem assembled_exec_correct {screen rescue : Code} {d e : ℕ}
    (hs : ScreenSpec screen d) (hr : RescueSpec rescue e)
    (g : Game n) (hn : 1 ≤ n) {v : Bank} {k : ℕ}
    (h : Exec (assembled screen rescue) (inputState g) v k) :
    Printed g v ∧ k ≤ bitBudget d e n g := by
  obtain ⟨w, ⟨l, hw, hl⟩, hp⟩ := assembled_within hs hr g hn
  obtain ⟨he, hk⟩ := h.unique hw
  rw [he, hk]
  exact ⟨hp, hl⟩

/-! Distributional consequences of the explicit bit budget. These
inequalities hold independently of the two program construction goals. -/

noncomputable section

open scoped Classical

theorem rescue_budget_exp (n e : ℕ) (hn : 1 ≤ n) :
    (((2 ^ n + 2) ^ e : ℕ) : ℝ) ≤ Real.exp ((2 * (e : ℝ)) * (n : ℝ)) := by
  have h₂ : 2 ≤ (2 : ℕ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hn
  have hbase : (2 : ℕ) ^ n + 2 ≤ 2 ^ (n + n) := by
    rw [pow_add]
    have ht := Nat.mul_le_mul_left ((2 : ℕ) ^ n) h₂
    omega
  have hp : (2 ^ n + 2) ^ e ≤ (2 : ℕ) ^ ((n + n) * e) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hbase e
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ (2 : ℝ) ^ ((n + n) * e) := by exact_mod_cast hp
    _ ≤ (Real.exp 1) ^ ((n + n) * e) := pow_le_pow_left₀ (by norm_num) he _
    _ = _ := by
      rw [← Real.exp_nat_mul, mul_one, Nat.cast_mul, Nat.cast_add]
      congr 1
      ring

theorem screen_budget_poly (n d : ℕ) (hn : 1 ≤ n) :
    ((16 * (n + 2) ^ d : ℕ) : ℝ) ≤ 16 * (3 : ℝ) ^ d * (n : ℝ) ^ d := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbase : (n : ℝ) + 2 ≤ 3 * (n : ℝ) := by linarith only [hn']
  push_cast
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d)
    (by norm_num)

theorem bitBudget_branch (d e : ℕ) :
    BranchCostBound (bitBudget d e) 1024 (16 * (3 : ℝ) ^ d) (2 * (e : ℝ)) d := by
  refine ⟨by norm_num, by positivity, ?_⟩
  intro n hn g
  have hbase : ((512 * (n * n) : ℕ) : ℝ) ≤ 1024 * scanScale n := by
    have hl := mul_le_mul_of_nonneg_left (scan_log_lower n hn) (sq_nonneg (n : ℝ))
    unfold scanScale
    push_cast
    linarith only [hl]
  have hscreen := onMissing_cast_le (findWin g) (screen_budget_poly n d hn)
  have hrescue := onMissing_cast_le (shortSearch g) (rescue_budget_exp n e hn)
  unfold bitBudget
  rw [Nat.cast_add, Nat.cast_add]
  exact add_le_add (add_le_add hbase hscreen) hrescue

theorem bitBudget_uniform (d e : ℕ) {α : ℝ} (ha : 0 < α) (β : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ, InBand α β n p →
      expected p (fun g : Game n => (bitBudget d e n g : ℝ)) ≤
        (1024 + 16 * (3 : ℝ) ^ d + 1) * scanScale n :=
  expected_cost_uniform (bitBudget d e) (bitBudget_branch d e) ha β

open Filter
open scoped Topology

theorem bitBudget_pilot (d e : ℕ) (p : ℕ → ℝ) (c : ℝ)
    (hc₀ : Real.exp (-52) / 256 < c) (hc₁ : c < 977 / 1000)
    (hp : ∀ n : ℕ, 1 ≤ n → 0 ≤ p n ∧ p n ≤ 1)
    (hlim : Tendsto (fun n : ℕ => p n * Real.sqrt (n : ℝ)) atTop (𝓝 c)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      expected (p n) (fun g : Game n => (bitBudget d e n g : ℝ)) ≤
        (1024 + 16 * (3 : ℝ) ^ d + 1) * scanScale n :=
  expected_cost_pilot (bitBudget d e) (bitBudget_branch d e) p c hc₀ hc₁ hp hlim

end

end FE214.BitMachine



namespace FE214.BitMachine

/-! Uniform constructions on encoded trees. All the programs in this
section are composed from the four-stack instructions above. -/

def DataTree.first : DataTree → DataTree
  | .leaf => .leaf
  | .node a _ => a

def DataTree.rest : DataTree → DataTree
  | .leaf => .leaf
  | .node _ b => b

theorem DataTree.rest_length (x : DataTree) : x.rest.bits.length ≤ x.bits.length := by
  cases x with
  | leaf => exact le_rfl
  | node a b =>
    simp only [DataTree.rest, DataTree.bits, List.length_cons, List.length_append]
    omega

theorem countTree_length (k : ℕ) : (countTree k).bits.length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [countTree, DataTree.bits, List.length_cons, List.length_append, ih]
    change 1 + (2 * k + 1) + 1 = 2 * (k + 1) + 1
    omega

theorem countTree_mark (k : ℕ) : (countTree k).mark = true ↔ 0 < k := by
  cases k <;> simp [countTree, DataTree.mark]

theorem countTree_decrement {m k : ℕ} (hk : k < m) :
    countTree (m - k) = .node .leaf (countTree (m - (k + 1))) := by
  calc
    _ = countTree (m - (k + 1) + 1) := congrArg countTree (by omega)
    _ = _ := rfl

section Families

variable {I J : Type} {s : I → ℕ} {x y z : I → DataTree}

theorem Modest.node (hx : Modest s (fun i => (x i).bits.length))
    (hy : Modest s (fun i => (y i).bits.length)) :
    Modest s (fun i => (DataTree.node (x i) (y i)).bits.length) := by
  apply ((hx.add hy).add (Modest.const s 1)).mono
  intro i
  simp [DataTree.bits]

theorem Modest.count {m : I → ℕ} (h : Modest s m) :
    Modest s (fun i => (countTree (m i)).bits.length) := by
  apply (((Modest.const s 2).mul h).add (Modest.const s 1)).mono
  intro i
  rw [countTree_length]

theorem Builds.counter {m : I → ℕ}
    (h : Builds s x (fun i => countTree (m i))) : Modest s m := by
  apply h.output.mono
  intro i
  rw [countTree_length]
  omega

theorem Builds.retarget (h : Builds s x y) (he : ∀ i, y i = z i) : Builds s x z := by
  have hfun : y = z := funext he
  rw [← hfun]
  exact h

theorem Builds.extend (h : Builds s x y) (r : J → I) {w : J → DataTree}
    (hw : Builds (fun j => s (r j)) w (fun j => x (r j))) :
    Builds (fun j => s (r j)) w (fun j => y (r j)) :=
  hw.seq (h.pull r)

theorem Builds.ifMark {flag : I → DataTree} (ht : Builds s x flag)
    (hy : Builds s x y) (hz : Builds s x z) :
    Builds s x (fun i => if (flag i).mark then y i else z i) := by
  apply Builds.choose ht
  · apply (hy.pull (fun j : {i // (flag i).mark = true} => j.val)).retarget
    intro j
    simp [j.property]
  · apply (hz.pull (fun j : {i // (flag i).mark = false} => j.val)).retarget
    intro j
    simp [j.property]

/-- Total projections return a leaf on a leaf. This convention allows
bounded traversal even at the end of a list. -/
theorem Builds.parts (h : Builds s x y) :
    Builds s x (fun i => (y i).first) ∧ Builds s x (fun i => (y i).rest) := by
  have hp : Builds s x (fun i => .node (y i).first (y i).rest) := by
    apply (h.ifMark h (Builds.constant h.1 (.node .leaf .leaf))).retarget
    intro i
    cases y i <;> rfl
  exact hp.projections

/-- A bounded iteration with a counter, a persistent input, and an
accumulator. The step program sees the number of remaining iterations
after the present one. Its correctness is required only on reachable
accumulators. -/
theorem Builds.accumulate {m b : I → ℕ}
    (hm : Builds s x (fun i => countTree (m i)))
    (a : I → ℕ → DataTree) (hzero : Builds s x (fun i => a i 0))
    (hb : Modest s b)
    (hsize : ∀ i k, k ≤ m i → (a i k).bits.length ≤ b i)
    (hstep : ∀ (U : Type) (r : U → I) (w : U → DataTree) (k : U → ℕ),
      (∀ j, k j < m (r j)) →
      Builds (fun j => s (r j)) w (fun j => x (r j)) →
      Builds (fun j => s (r j)) w (fun j => countTree (m (r j) - (k j + 1))) →
      Builds (fun j => s (r j)) w (fun j => a (r j) (k j)) →
      Builds (fun j => s (r j)) w (fun j => a (r j) (k j + 1))) :
    Builds s x (fun i => a i (m i)) := by
  let st : I → ℕ → DataTree := fun i k =>
    .node (countTree (m i - k)) (.node (x i) (a i k))
  let flag : I → ℕ → DataTree := fun i k => countTree (m i - k)
  have hs (U : Type) (r : U → I) (k : U → ℕ) (hk : ∀ j, k j ≤ m (r j)) :
      Builds (fun j => s (r j)) (fun j => st (r j) (k j))
        (fun j => st (r j) (k j)) := by
    apply Builds.identity
    dsimp only [st]
    refine Modest.node ?_ (Modest.node (hm.1.pull r) ?_)
    · apply Modest.count
      exact (hm.counter.pull r).mono (fun j => Nat.sub_le _ _)
    · exact (hb.pull r).mono (fun j => hsize (r j) (k j) (hk j))
  have ht : Builds (fun j : Through m => s j.val.1)
      (fun j => st j.val.1 j.val.2) (fun j => flag j.val.1 j.val.2) := by
    have h := hs (Through m) (fun j => j.val.1) (fun j => j.val.2)
      (fun j => j.property)
    dsimp only [st] at h
    exact h.projections.1
  have hbody : Builds (fun j : Before m => s j.val.1)
      (fun j => st j.val.1 j.val.2) (fun j => st j.val.1 (j.val.2 + 1)) := by
    let r : Before m → I := fun j => j.val.1
    let k : Before m → ℕ := fun j => j.val.2
    let w : Before m → DataTree := fun j => st (r j) (k j)
    have hk : ∀ j, k j < m (r j) := fun j => j.property
    have h : Builds (fun j => s (r j)) w (fun j =>
        .node (countTree (m (r j) - k j)) (.node (x (r j)) (a (r j) (k j)))) :=
      hs (Before m) r k (fun j => (hk j).le)
    have hc : Builds (fun j => s (r j)) w (fun j =>
        .node .leaf (countTree (m (r j) - (k j + 1)))) :=
      h.projections.1.retarget (fun j => countTree_decrement (hk j))
    have hrem := hc.projections.2
    have hctx := h.projections.2.projections.1
    have hacc := h.projections.2.projections.2
    exact hrem.pair (hctx.pair (hstep (Before m) r w k hk hctx hrem hacc))
  have hguard (i : I) (k : ℕ) (_ : k ≤ m i) :
      (flag i k).mark = true ↔ k < m i := by
    rw [show flag i k = countTree (m i - k) from rfl, countTree_mark]
    omega
  have hloop := Builds.iterate st flag hm.counter hguard ht hbody
  have hinit : Builds s x (fun i => st i 0) := by
    dsimp only [st, Nat.sub_zero]
    exact hm.pair ((Builds.identity hm.1).pair hzero)
  have hfinal : Builds s x (fun i =>
      .node (countTree (m i - m i)) (.node (x i) (a i (m i)))) := hinit.seq hloop
  exact hfinal.projections.2.projections.2

end Families

/-! Uniform arithmetic on unary indices and access to self-delimiting
lists. These operations will also serve to address the fallback tables. -/

def skipRight : ℕ → DataTree → DataTree
  | 0, x => x
  | k + 1, x => (skipRight k x).rest

theorem skipRight_length (k : ℕ) (x : DataTree) :
    (skipRight k x).bits.length ≤ x.bits.length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (DataTree.rest_length (skipRight k x)).trans ih

theorem skipRight_step (k : ℕ) (x : DataTree) :
    skipRight (k + 1) x = skipRight k x.rest := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg DataTree.rest ih

theorem skipRight_entry (k : ℕ) (x : DataTree) :
    (skipRight k x).first = x.entry k := by
  induction k generalizing x with
  | zero => cases x <;> rfl
  | succ k ih =>
    rw [skipRight_step, ih]
    cases x <;> rfl

theorem skipRight_count (k m : ℕ) :
    skipRight k (countTree m) = countTree (m - k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ht (a : ℕ) : (countTree a).rest = countTree (a - 1) := by
      cases a <;> rfl
    rw [skipRight, ih, ht, Nat.sub_sub]

section Unary

variable {I : Type} {s : I → ℕ} {x y : I → DataTree} {a b : I → ℕ}

theorem Builds.skip (hy : Builds s x y) (ha : Builds s x (fun i => countTree (a i))) :
    Builds s x (fun i => skipRight (a i) (y i)) := by
  refine Builds.accumulate ha (fun i k => skipRight k (y i)) hy hy.output ?_ ?_
  · intro i k _
    exact skipRight_length k (y i)
  · intro U r w k hk hctx hrem hacc
    exact hacc.parts.2

theorem Builds.entry (hy : Builds s x y) (ha : Builds s x (fun i => countTree (a i))) :
    Builds s x (fun i => (y i).entry (a i)) :=
  (hy.skip ha).parts.1.retarget (fun i => skipRight_entry (a i) (y i))

theorem Builds.unarySub (ha : Builds s x (fun i => countTree (a i)))
    (hb : Builds s x (fun i => countTree (b i))) :
    Builds s x (fun i => countTree (a i - b i)) :=
  (ha.skip hb).retarget (fun i => skipRight_count (b i) (a i))

theorem Builds.unaryAdd (ha : Builds s x (fun i => countTree (a i)))
    (hb : Builds s x (fun i => countTree (b i))) :
    Builds s x (fun i => countTree (a i + b i)) := by
  refine Builds.accumulate hb (fun i k => countTree (a i + k)) ha
    (Modest.count (ha.counter.add hb.counter)) ?_ ?_
  · intro i k hk
    rw [countTree_length, countTree_length]
    omega
  · intro U r w k hk hctx hrem hacc
    exact (Builds.constant hacc.1 .leaf).pair hacc

theorem Builds.unaryMul (ha : Builds s x (fun i => countTree (a i)))
    (hb : Builds s x (fun i => countTree (b i))) :
    Builds s x (fun i => countTree (a i * b i)) := by
  have hzero : Builds s x (fun i => countTree (a i * 0)) := by
    simpa only [Nat.mul_zero] using Builds.constant ha.1 (countTree 0)
  refine Builds.accumulate hb (fun i k => countTree (a i * k)) hzero
    (Modest.count (ha.counter.mul hb.counter)) ?_ ?_
  · intro i k hk
    have h := Nat.mul_le_mul_left (a i) hk
    rw [countTree_length, countTree_length]
    omega
  · intro U r w k hk hctx hrem hacc
    apply (hacc.unaryAdd (ha.extend r hctx)).retarget
    intro j
    rw [Nat.mul_succ]

end Unary

/-! Predicates represented by a Boolean tree. The logical definition of
a predicate is used only to specify a uniform bit computation. -/

noncomputable section

open scoped Classical

def truthTree (P : Prop) : DataTree := if P then boolTree true else .leaf

theorem truthTree_true (P : Prop) : (truthTree P).mark = true ↔ P := by
  by_cases h : P <;> simp [truthTree, h, boolTree, DataTree.mark]

def Checks {I : Type} (s : I → ℕ) (x : I → DataTree) (P : I → Prop) : Prop :=
  Builds s x (fun i => truthTree (P i))

namespace Checks

variable {I J : Type} {s : I → ℕ} {x y z : I → DataTree} {P Q : I → Prop}

theorem program (h : Checks s x P) : Builds s x (fun i => truthTree (P i)) := h

theorem equiv (h : Checks s x P) (he : ∀ i, P i ↔ Q i) : Checks s x Q := by
  have hfun : P = Q := funext (fun i => propext (he i))
  rw [← hfun]
  exact h

theorem extend (h : Checks s x P) (r : J → I) {w : J → DataTree}
    (hw : Builds (fun j => s (r j)) w (fun j => x (r j))) :
    Checks (fun j => s (r j)) w (fun j => P (r j)) := h.program.extend r hw

theorem of_mark (h : Builds s x y) (he : ∀ i, (y i).mark = true ↔ P i) :
    Checks s x P := by
  have ht := h.ifMark (Builds.constant h.1 (boolTree true)) (Builds.constant h.1 .leaf)
  apply ht.retarget
  intro i
  by_cases hp : P i
  · have hm := (he i).mpr hp
    simp [truthTree, hp, hm]
  · have hm : (y i).mark ≠ true := fun h' => hp ((he i).mp h')
    simp [truthTree, hp, hm]

theorem select [DecidablePred P] (h : Checks s x P)
    (hy : Builds s x y) (hz : Builds s x z) :
    Builds s x (fun i => if P i then y i else z i) := by
  apply (h.program.ifMark hy hz).retarget
  intro i
  by_cases hp : P i <;> simp [truthTree, hp, boolTree, DataTree.mark]

theorem neg (h : Checks s x P) : Checks s x (fun i => ¬ P i) := by
  have ht := h.select (Builds.constant h.program.1 .leaf)
    (Builds.constant h.program.1 (boolTree true))
  apply ht.retarget
  intro i
  by_cases hp : P i <;> simp [truthTree, hp]

theorem both (h : Checks s x P) (g : Checks s x Q) :
    Checks s x (fun i => P i ∧ Q i) := by
  apply (h.select g.program (Builds.constant h.program.1 .leaf)).retarget
  intro i
  by_cases hp : P i <;> simp [truthTree, hp]

theorem either (h : Checks s x P) (g : Checks s x Q) :
    Checks s x (fun i => P i ∨ Q i) := by
  apply (h.select (Builds.constant h.program.1 (boolTree true)) g.program).retarget
  intro i
  by_cases hp : P i <;> simp [truthTree, hp]

theorem same (h : Checks s x P) (g : Checks s x Q) :
    Checks s x (fun i => P i ↔ Q i) := by
  apply (h.select g.program g.neg.program).retarget
  intro i
  by_cases hp : P i <;> simp [truthTree, hp]

theorem unaryLt {a b : I → ℕ} (ha : Builds s x (fun i => countTree (a i)))
    (hb : Builds s x (fun i => countTree (b i))) : Checks s x (fun i => a i < b i) := by
  apply of_mark (hb.unarySub ha)
  intro i
  rw [countTree_mark]
  omega

theorem unaryEq {a b : I → ℕ} (ha : Builds s x (fun i => countTree (a i)))
    (hb : Builds s x (fun i => countTree (b i))) : Checks s x (fun i => a i = b i) := by
  apply ((unaryLt ha hb).neg.both (unaryLt hb ha).neg).equiv
  intro i
  omega

theorem boolValue {a : I → Bool} (ha : Builds s x (fun i => boolTree (a i))) (b : Bool) :
    Checks s x (fun i => a i = b) := by
  have ht : Checks s x (fun i => a i = true) := by
    apply of_mark ha
    intro i
    cases a i <;> decide
  cases b with
  | true => exact ht
  | false =>
    apply ht.neg.equiv
    intro i
    cases a i <;> decide

theorem labelValue {a : I → Label} (ha : Builds s x (fun i => labelTree (a i)))
    (b : Label) : Checks s x (fun i => a i = b) := by
  unfold labelTree at ha
  have h₁ := boolValue ha.projections.1 b.1
  have h₂ := boolValue ha.projections.2 b.2
  apply (h₁.both h₂).equiv
  intro i
  exact ⟨fun h => Prod.ext h.1 h.2,
    fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

end Checks

end

/-! Right-to-left finite traversals. One program for the elements must
work uniformly over all indices of each input. The intermediate size
bound comes from that program's actual output bound. -/

def reverseIndex {m : ℕ} (k : ℕ) (hk : k < m) : Fin m :=
  ⟨m - (k + 1), by omega⟩

def foldTrees {m : ℕ} (op : DataTree → DataTree → DataTree)
    (f : Fin m → DataTree) : ℕ → DataTree
  | 0 => .leaf
  | k + 1 => if hk : k < m then
      op (f (reverseIndex k hk)) (foldTrees op f k) else .leaf

theorem foldTrees_length {m b : ℕ} (op : DataTree → DataTree → DataTree)
    (hop : ∀ x y, (op x y).bits.length ≤ x.bits.length + y.bits.length + 1)
    (f : Fin m → DataTree) (hf : ∀ j, (f j).bits.length ≤ b)
    (k : ℕ) (hk : k ≤ m) : (foldTrees op f k).bits.length ≤ k * (b + 1) + 1 := by
  induction k with
  | zero => simp [foldTrees, DataTree.bits]
  | succ k ih =>
    have hlt : k < m := hk
    rw [foldTrees, dif_pos hlt]
    calc
      _ ≤ (f (reverseIndex k hlt)).bits.length + (foldTrees op f k).bits.length + 1 :=
        hop _ _
      _ ≤ b + (k * (b + 1) + 1) + 1 :=
        Nat.add_le_add (Nat.add_le_add (hf _) (ih hlt.le)) le_rfl
      _ = _ := by ring

def AtIndices {I : Type} (s : I → ℕ) (x : I → DataTree) (m : I → ℕ)
    (f : (i : I) → Fin (m i) → DataTree) : Prop :=
  ∀ (J : Type) (r : J → I) (w : J → DataTree) (j : (u : J) → Fin (m (r u))),
    Builds (fun u => s (r u)) w (fun u => x (r u)) →
    Builds (fun u => s (r u)) w (fun u => countTree (j u).val) →
    Builds (fun u => s (r u)) w (fun u => f (r u) (j u))

section FiniteTraversal

variable {I : Type} {s : I → ℕ} {x : I → DataTree} {m : I → ℕ}
  {f : (i : I) → Fin (m i) → DataTree}

theorem AtIndices.bound (hf : AtIndices s x m f)
    (hm : Builds s x (fun i => countTree (m i))) :
    ∃ d : ℕ, ∀ i j, (f i j).bits.length ≤ (s i + 2) ^ d := by
  let J := (i : I) × Fin (m i)
  let r : J → I := fun j => j.1
  let v : (j : J) → Fin (m (r j)) := fun j => j.2
  let w : J → DataTree := fun j => .node (x (r j)) (countTree (v j).val)
  have hv : Modest (fun j => s (r j)) (fun j => (v j).val) :=
    (hm.counter.pull r).mono (fun j => (v j).isLt.le)
  have hw : Builds (fun j => s (r j)) w
      (fun j => .node (x (r j)) (countTree (v j).val)) := by
    apply Builds.identity
    exact Modest.node (hm.1.pull r) hv.count
  obtain ⟨d, hd⟩ := (hf J r w v hw.projections.1 hw.projections.2).output
  exact ⟨d, fun i j => hd ⟨i, j⟩⟩

/-- An element computation and a binary combining operation suffice for
a uniformly polynomial traversal when the combining operation has at most
additive output growth. -/
theorem Builds.reduceAll (op : DataTree → DataTree → DataTree)
    (hlen : ∀ u v, (op u v).bits.length ≤ u.bits.length + v.bits.length + 1)
    (hop : ∀ (J : Type) (σ : J → ℕ) (w u v : J → DataTree),
      Builds σ w u → Builds σ w v → Builds σ w (fun j => op (u j) (v j)))
    (hm : Builds s x (fun i => countTree (m i))) (hf : AtIndices s x m f) :
    Builds s x (fun i => foldTrees op (f i) (m i)) := by
  obtain ⟨d, hd⟩ := hf.bound hm
  have hb := (hm.counter.mul ((Modest.power s d).add (Modest.const s 1))).add
    (Modest.const s 1)
  refine Builds.accumulate hm (fun i k => foldTrees op (f i) k)
    (Builds.constant hm.1 .leaf) hb ?_ ?_
  · intro i k hk
    exact (foldTrees_length op hlen (f i) (hd i) k hk).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ hk) le_rfl)
  · intro J r w k hk hctx hrem hacc
    let j : (u : J) → Fin (m (r u)) := fun u => reverseIndex (k u) (hk u)
    have he := hf J r w j hctx hrem
    apply (hop J _ w _ _ he hacc).retarget
    intro u
    rw [foldTrees, dif_pos (hk u)]

def vectorTree {d : ℕ} (v : Fin d → DataTree) : DataTree :=
  foldTrees DataTree.node v d

theorem Builds.vector (hm : Builds s x (fun i => countTree (m i)))
    (hf : AtIndices s x m f) : Builds s x (fun i => vectorTree (f i)) := by
  refine Builds.reduceAll DataTree.node ?_ ?_ hm hf
  · intro u v
    simp [DataTree.bits]
  · intro J σ w u v hu hv
    exact hu.pair hv

def preferTree (a b : DataTree) : DataTree := if a.mark then a else b

def pickTree {d : ℕ} (v : Fin d → DataTree) : DataTree := foldTrees preferTree v d

theorem Builds.pick (hm : Builds s x (fun i => countTree (m i)))
    (hf : AtIndices s x m f) : Builds s x (fun i => pickTree (f i)) := by
  refine Builds.reduceAll preferTree ?_ ?_ hm hf
  · intro u v
    unfold preferTree
    split <;> omega
  · intro J σ w u v hu hv
    exact hu.ifMark hu hv

end FiniteTraversal

section TraversalMeaning

variable {m : ℕ}

theorem vector_stage_spine (f : Fin m → DataTree) (k : ℕ) (hk : k ≤ m) :
    (foldTrees DataTree.node f k).spine = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < m := hk
    rw [foldTrees, dif_pos hlt, DataTree.spine, ih hlt.le]

theorem vectorTree_spine (f : Fin m → DataTree) : (vectorTree f).spine = m :=
  vector_stage_spine f m le_rfl

theorem vector_stage_entry (f : Fin m → DataTree) (k : ℕ) (hk : k ≤ m)
    (i : Fin m) (hi : m ≤ i.val + k) :
    (foldTrees DataTree.node f k).entry (i.val + k - m) = f i := by
  induction k with
  | zero =>
    have h := i.isLt
    omega
  | succ k ih =>
    have hlt : k < m := hk
    rw [foldTrees, dif_pos hlt]
    by_cases h : m ≤ i.val + k
    · rw [show i.val + k.succ - m = (i.val + k - m) + 1 by omega,
        DataTree.entry]
      exact ih hlt.le h
    · have he : reverseIndex k hlt = i := by
        apply Fin.ext
        change m - (k + 1) = i.val
        omega
      rw [show i.val + k.succ - m = 0 by omega, DataTree.entry, he]

theorem vectorTree_entry (f : Fin m → DataTree) (i : Fin m) :
    (vectorTree f).entry i.val = f i := by
  have h := vector_stage_entry f m le_rfl i (by omega)
  rw [Nat.add_sub_cancel] at h
  exact h

/-- At every stage a successful result is one of the original values.
A failed result excludes every index in the processed suffix. -/
theorem pick_stage_spec (f : Fin m → DataTree) (k : ℕ) (hk : k ≤ m) :
    ((foldTrees preferTree f k).mark = false →
      ∀ j : Fin m, m ≤ j.val + k → (f j).mark = false) ∧
    ((foldTrees preferTree f k).mark = true →
      ∃ j : Fin m, foldTrees preferTree f k = f j) := by
  induction k with
  | zero =>
    constructor
    · intro _ j hj
      have h := j.isLt
      omega
    · intro h
      change false = true at h
      cases h
  | succ k ih =>
    have hlt : k < m := hk
    have hprev := ih hlt.le
    let j := reverseIndex k hlt
    rw [foldTrees, dif_pos hlt]
    cases he : (f j).mark with
    | true =>
      have hp : preferTree (f (reverseIndex k hlt)) (foldTrees preferTree f k) = f j := by
        change preferTree (f j) _ = f j
        simp [preferTree, he]
      rw [hp]
      constructor
      · intro h
        rw [he] at h
        cases h
      · intro _
        exact ⟨j, rfl⟩
    | false =>
      have hp : preferTree (f (reverseIndex k hlt)) (foldTrees preferTree f k) =
          foldTrees preferTree f k := by
        change preferTree (f j) _ = _
        simp [preferTree, he]
      rw [hp]
      refine ⟨?_, hprev.2⟩
      intro h i hi
      by_cases hi' : m ≤ i.val + k
      · exact hprev.1 h i hi'
      · have hij : i = j := by
          apply Fin.ext
          change i.val = m - (k + 1)
          omega
        rw [hij]
        exact he

theorem pickTree_hit {f : Fin m → DataTree} (h : (pickTree f).mark = true) :
    ∃ j : Fin m, pickTree f = f j := (pick_stage_spec f m le_rfl).2 h

theorem pickTree_mark (f : Fin m → DataTree) :
    (pickTree f).mark = true ↔ ∃ j : Fin m, (f j).mark = true := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := pickTree_hit h
    exact ⟨j, by rw [← hj]; exact h⟩
  · rintro ⟨j, hj⟩
    cases he : (pickTree f).mark with
    | true => rfl
    | false =>
      have h := (pick_stage_spec f m le_rfl).1 he j (by omega)
      rw [hj] at h
      cases h

end TraversalMeaning

noncomputable section

open scoped Classical

/-- Uniform finite quantification implemented by a search for a failing
index. The index set depends on the received input. -/
theorem Checks.allFin {I : Type} {s m : I → ℕ} {x : I → DataTree}
    (hm : Builds s x (fun i => countTree (m i)))
    (P : (i : I) → Fin (m i) → Prop)
    (hf : AtIndices s x m (fun i j => truthTree (P i j))) :
    Checks s x (fun i => ∀ j : Fin (m i), P i j) := by
  have hn : AtIndices s x m (fun i j => truthTree (¬ P i j)) := by
    intro J r w j hctx hj
    have h : Checks (fun u => s (r u)) w (fun u => P (r u) (j u)) :=
      hf J r w j hctx hj
    exact h.neg.program
  have hbad : Checks s x (fun i => ∃ j, ¬ P i j) := by
    apply Checks.of_mark (Builds.pick hm hn)
    intro i
    simp only [pickTree_mark, truthTree_true]
  apply hbad.neg.equiv
  intro i
  simp

end

/-! Access to the original, ordered payoff labels. The computed address
uses both coordinates of the requested cell in row-major order. -/

section CellAccess

variable {n : ℕ}

theorem cell_decomposition (z : Cell n) :
    ∃ l r : List (Cell n), l ++ z :: r = cellList n := by
  have h : z ∈ cellList n := mem_cellList z
  generalize cellList n = xs at h ⊢
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with he | he
    · subst a
      exact ⟨[], xs, rfl⟩
    · obtain ⟨l, r, hl⟩ := ih he
      exact ⟨a :: l, r, congrArg (List.cons a) hl⟩

theorem labelsTree_at (g : Game n) (z : Cell n) (l r : List (Cell n)) :
    (labelsTree ((l ++ z :: r).map g)).entry l.length = labelTree (g z) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append, List.map_cons, labelsTree, List.length_cons, DataTree.entry]
    exact ih

theorem gameTree_at (g : Game n) (z : Cell n) :
    (labelsTree ((cellList n).map g)).entry (z.1.val * n + z.2.val) = labelTree (g z) := by
  obtain ⟨l, r, he⟩ := cell_decomposition z
  have hp := cellList_position z l r he
  rw [← hp, ← he]
  exact labelsTree_at g z l r

variable {I : Type} {s N : I → ℕ} {x : I → DataTree} {g : (i : I) → Game (N i)}

theorem Builds.dimension (hg : Builds s x (fun i => gameTree (g i))) :
    Builds s x (fun i => countTree (N i)) := by
  unfold gameTree at hg
  exact hg.projections.1

theorem Builds.cell (hg : Builds s x (fun i => gameTree (g i)))
    (a b : (i : I) → Fin (N i))
    (ha : Builds s x (fun i => countTree (a i).val))
    (hb : Builds s x (fun i => countTree (b i).val)) :
    Builds s x (fun i => labelTree (g i (a i, b i))) := by
  have haddr := (ha.unaryMul hg.dimension).unaryAdd hb
  unfold gameTree at hg
  apply (hg.projections.2.entry haddr).retarget
  intro i
  exact gameTree_at (g i) (a i, b i)

end CellAccess

/-! Fixed programs for all three parts of a certificate, including the
two common-neighbor conditions. No table of precomputed predicates is
supplied to the bit machine. -/

noncomputable section

open scoped Classical

namespace Checks

variable {I : Type} {s N : I → ℕ} {x : I → DataTree}

theorem finEq (a b : (i : I) → Fin (N i))
    (ha : Builds s x (fun i => countTree (a i).val))
    (hb : Builds s x (fun i => countTree (b i).val)) :
    Checks s x (fun i => a i = b i) := by
  apply (unaryEq ha hb).equiv
  intro i
  exact ⟨Fin.ext, fun h => congrArg Fin.val h⟩

theorem pattern {A B C D : I → Label}
    (hA : Builds s x (fun i => labelTree (A i)))
    (hB : Builds s x (fun i => labelTree (B i)))
    (hC : Builds s x (fun i => labelTree (C i)))
    (hD : Builds s x (fun i => labelTree (D i))) (b : Bool) :
    Checks s x (fun i => A i = (b, !b) ∧ B i = (!b, b) ∧
      C i = (!b, b) ∧ D i = (b, !b)) :=
  (labelValue hA (b, !b)).both ((labelValue hB (!b, b)).both
    ((labelValue hC (!b, b)).both (labelValue hD (b, !b))))

theorem alternating {A B C D : I → Label}
    (hA : Builds s x (fun i => labelTree (A i)))
    (hB : Builds s x (fun i => labelTree (B i)))
    (hC : Builds s x (fun i => labelTree (C i)))
    (hD : Builds s x (fun i => labelTree (D i))) :
    Checks s x (fun i => ∃ b : Bool, A i = (b, !b) ∧ B i = (!b, b) ∧
      C i = (!b, b) ∧ D i = (b, !b)) := by
  apply ((pattern hA hB hC hD true).either (pattern hA hB hC hD false)).equiv
  intro i
  constructor
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · rintro ⟨b, h⟩
    cases b with
    | true => exact Or.inl h
    | false => exact Or.inr h

theorem commonPair {A B : I → Label} (r a b : (i : I) → Fin (N i))
    (hA : Builds s x (fun i => labelTree (A i)))
    (hB : Builds s x (fun i => labelTree (B i)))
    (hr : Builds s x (fun i => countTree (r i).val))
    (ha : Builds s x (fun i => countTree (a i).val))
    (hb : Builds s x (fun i => countTree (b i).val)) :
    Checks s x (fun i => (A i ≠ (false, false) ∧ B i ≠ (false, false)) ↔
      (r i = a i ∨ r i = b i)) :=
  ((labelValue hA (false, false)).neg.both (labelValue hB (false, false)).neg).same
    ((finEq r a hr ha).either (finEq r b hr hb))

theorem certificate (g : (i : I) → Game (N i)) (a b c d : (i : I) → Fin (N i))
    (hg : Builds s x (fun i => gameTree (g i)))
    (ha : Builds s x (fun i => countTree (a i).val))
    (hb : Builds s x (fun i => countTree (b i).val))
    (hc : Builds s x (fun i => countTree (c i).val))
    (hd : Builds s x (fun i => countTree (d i).val)) :
    Checks s x (fun i => Certificate (g i) (a i) (b i) (c i) (d i)) := by
  have hrow : Checks s x (fun i => a i < b i) := unaryLt ha hb
  have hcol : Checks s x (fun i => c i < d i) := unaryLt hc hd
  have halt := alternating (hg.cell a c ha hc) (hg.cell a d ha hd)
    (hg.cell b c hb hc) (hg.cell b d hb hd)
  have hr : Checks s x (fun i => ∀ u, (Edge (g i) u (c i) ∧ Edge (g i) u (d i)) ↔
      (u = a i ∨ u = b i)) := by
    refine allFin hg.dimension (fun i u =>
      (Edge (g i) u (c i) ∧ Edge (g i) u (d i)) ↔ (u = a i ∨ u = b i)) ?_
    intro J r w u hctx hu
    have hg' := hg.extend r hctx
    have h₁ := hg'.cell u (fun j => c (r j)) hu (hc.extend r hctx)
    have h₂ := hg'.cell u (fun j => d (r j)) hu (hd.extend r hctx)
    exact (commonPair u (fun j => a (r j)) (fun j => b (r j)) h₁ h₂ hu
      (ha.extend r hctx) (hb.extend r hctx)).program
  have ht : Checks s x (fun i => ∀ u, (Edge (g i) (a i) u ∧ Edge (g i) (b i) u) ↔
      (u = c i ∨ u = d i)) := by
    refine allFin hg.dimension (fun i u =>
      (Edge (g i) (a i) u ∧ Edge (g i) (b i) u) ↔ (u = c i ∨ u = d i)) ?_
    intro J r w u hctx hu
    have hg' := hg.extend r hctx
    have h₁ := hg'.cell (fun j => a (r j)) u (ha.extend r hctx) hu
    have h₂ := hg'.cell (fun j => b (r j)) u (hb.extend r hctx) hu
    exact (commonPair u (fun j => c (r j)) (fun j => d (r j)) h₁ h₂ hu
      (hc.extend r hctx) (hd.extend r hctx)).program
  apply (hrow.both (hcol.both (halt.both (hr.both ht)))).equiv
  intro i
  exact (certificate_iff (g i) (a i) (b i) (c i) (d i)).symm

end Checks

end

/-! Rational output for the second search. Each numerator has value
zero, one or two. The denominator is encoded in binary as two. -/

def oneTree : DataTree := .node .leaf (.node (boolTree true) .leaf)

def twoTree : DataTree := .node .leaf (.node .leaf (.node (boolTree true) .leaf))

theorem oneTree_integer : oneTree.integer = 1 := by rfl

theorem twoTree_integer : twoTree.integer = 2 := by rfl

variable {n : ℕ}

def quickEntry (a b r : Fin n) : DataTree :=
  if r = a then (if r = b then twoTree else oneTree)
  else if r = b then oneTree else .leaf

theorem quickEntry_integer (a b r : Fin n) :
    (quickEntry a b r).integer = quickTickets a b r := by
  unfold quickEntry quickTickets
  by_cases ha : r = a
  · by_cases hb : r = b
    · simp only [if_pos ha, if_pos hb] <;> rfl
    · simp only [if_pos ha, if_neg hb] <;> rfl
  · by_cases hb : r = b
    · simp only [if_neg ha, if_pos hb] <;> rfl
    · simp only [if_neg ha, if_neg hb] <;> rfl

def quickVector (a b : Fin n) : DataTree := vectorTree (quickEntry a b)

def squareOutput (a b c d : Fin n) : DataTree :=
  .node (.node twoTree (quickVector a b)) (.node twoTree (quickVector c d))

theorem quickVector_mix (a b : Fin n) :
    binaryMix twoTree (quickVector a b) = uniformTwo a b := by
  rw [← quickTickets_mix]
  funext i
  rw [binaryMix, quickVector, vectorTree_entry, quickEntry_integer,
    twoTree_integer, ticketMix, quickTickets_total]

theorem squareOutput_solution {g : Game n} {a b c d : Fin n}
    (h : Certificate g a b c d) : TreeSolution g (squareOutput a b c d) := by
  refine ⟨twoTree, twoTree, quickVector a b, quickVector c d, rfl, ?_, ?_,
    vectorTree_spine _, vectorTree_spine _, ?_⟩
  · rw [twoTree_integer]
    norm_num
  · rw [twoTree_integer]
    norm_num
  · rw [quickVector_mix, quickVector_mix]
    exact h.isNash

def screenedSquare (g : Game n) (a b c d : Fin n) : DataTree :=
  if Certificate g a b c d then squareOutput a b c d else .leaf

theorem screenedSquare_mark (g : Game n) (a b c d : Fin n) :
    (screenedSquare g a b c d).mark = true ↔ Certificate g a b c d := by
  by_cases h : Certificate g a b c d <;>
    simp [screenedSquare, h, squareOutput, DataTree.mark]

theorem screenedSquare_solution {g : Game n} {a b c d : Fin n}
    (h : (screenedSquare g a b c d).mark = true) :
    TreeSolution g (screenedSquare g a b c d) := by
  have hc := (screenedSquare_mark g a b c d).mp h
  rw [screenedSquare, if_pos hc]
  exact squareOutput_solution hc

section UniformOutput

variable {I : Type} {s N : I → ℕ} {x : I → DataTree}

theorem Builds.quickVectorProgram (hm : Builds s x (fun i => countTree (N i)))
    (a b : (i : I) → Fin (N i))
    (ha : Builds s x (fun i => countTree (a i).val))
    (hb : Builds s x (fun i => countTree (b i).val)) :
    Builds s x (fun i => quickVector (a i) (b i)) := by
  refine Builds.vector (f := fun i => quickEntry (a i) (b i)) hm ?_
  intro J r w u hctx hu
  have h₁ := Checks.finEq u (fun j => a (r j)) hu (ha.extend r hctx)
  have h₂ := Checks.finEq u (fun j => b (r j)) hu (hb.extend r hctx)
  have hz := Builds.constant hu.1 .leaf
  have hone := Builds.constant hu.1 oneTree
  have htwo := Builds.constant hu.1 twoTree
  exact h₁.select (h₂.select htwo hone) (h₂.select hone hz)

theorem Builds.squareOutputProgram (hm : Builds s x (fun i => countTree (N i)))
    (a b c d : (i : I) → Fin (N i))
    (ha : Builds s x (fun i => countTree (a i).val))
    (hb : Builds s x (fun i => countTree (b i).val))
    (hc : Builds s x (fun i => countTree (c i).val))
    (hd : Builds s x (fun i => countTree (d i).val)) :
    Builds s x (fun i => squareOutput (a i) (b i) (c i) (d i)) := by
  have htwo := Builds.constant hm.1 twoTree
  have hrow := Builds.quickVectorProgram hm a b ha hb
  have hcol := Builds.quickVectorProgram hm c d hc hd
  exact (htwo.pair hrow).pair (htwo.pair hcol)

theorem Builds.screenedSquareProgram (g : (i : I) → Game (N i))
    (a b c d : (i : I) → Fin (N i))
    (hg : Builds s x (fun i => gameTree (g i)))
    (ha : Builds s x (fun i => countTree (a i).val))
    (hb : Builds s x (fun i => countTree (b i).val))
    (hc : Builds s x (fun i => countTree (c i).val))
    (hd : Builds s x (fun i => countTree (d i).val)) :
    Builds s x (fun i => screenedSquare (g i) (a i) (b i) (c i) (d i)) := by
  have hcheck := Checks.certificate g a b c d hg ha hb hc hd
  have hout := Builds.squareOutputProgram hg.dimension a b c d ha hb hc hd
  exact hcheck.select hout (Builds.constant hg.1 .leaf)

end UniformOutput

/-! The four finite searches enumerate every candidate square. The
order affects which equilibrium is printed but not the failure event. -/

def screenValue (g : Game n) : DataTree :=
  pickTree (fun a : Fin n => pickTree (fun b : Fin n =>
    pickTree (fun c : Fin n => pickTree (fun d : Fin n => screenedSquare g a b c d))))

theorem screenValue_mark (g : Game n) :
    (screenValue g).mark = true ↔ ∃ a b c d : Fin n, Certificate g a b c d := by
  simp only [screenValue, pickTree_mark, screenedSquare_mark]

theorem screenValue_failure (g : Game n) :
    (screenValue g).mark = false ↔ findCertificate g = none := by
  have hnone : findCertificate g = none ↔
      ¬ ∃ a b c d : Fin n, Certificate g a b c d := by
    rw [findCertificate, firstSatisfying_none]
    constructor
    · intro h
      rintro ⟨a, b, c, d, hc⟩
      exact h ((a, b), (c, d)) (mem_squareList _) hc
    · intro h u _ hu
      exact h ⟨u.1.1, u.1.2, u.2.1, u.2.2, hu⟩
  rw [hnone, ← screenValue_mark]
  cases (screenValue g).mark <;> decide

theorem screenValue_solution (g : Game n) (h : (screenValue g).mark = true) :
    TreeSolution g (screenValue g) := by
  unfold screenValue at h ⊢
  obtain ⟨a, ha⟩ := pickTree_hit h
  rw [ha] at h ⊢
  obtain ⟨b, hb⟩ := pickTree_hit h
  rw [hb] at h ⊢
  obtain ⟨c, hc⟩ := pickTree_hit h
  rw [hc] at h ⊢
  obtain ⟨d, hd⟩ := pickTree_hit h
  rw [hd] at h ⊢
  exact screenedSquare_solution h

/-- The game can itself be computed from a larger input. Each inner
search receives the game and the already selected indices through the
persistent part of its loop state. -/
theorem Builds.screenProgram {I : Type} {s N : I → ℕ} {x : I → DataTree}
    (g : (i : I) → Game (N i)) (hg : Builds s x (fun i => gameTree (g i))) :
    Builds s x (fun i => screenValue (g i)) := by
  have hm := hg.dimension
  unfold screenValue
  apply Builds.pick hm
  intro J₁ r₁ w₁ a h₁ ha
  have hg₁ := hg.extend r₁ h₁
  apply Builds.pick hg₁.dimension
  intro J₂ r₂ w₂ b h₂ hb
  have hg₂ := hg₁.extend r₂ h₂
  have ha₂ := ha.extend r₂ h₂
  apply Builds.pick hg₂.dimension
  intro J₃ r₃ w₃ c h₃ hc
  have hg₃ := hg₂.extend r₃ h₃
  have ha₃ := ha₂.extend r₃ h₃
  have hb₃ := hb.extend r₃ h₃
  apply Builds.pick hg₃.dimension
  intro J₄ r₄ w₄ d h₄ hd
  exact Builds.screenedSquareProgram
    (fun i => g (r₁ (r₂ (r₃ (r₄ i)))))
    (fun i => a (r₂ (r₃ (r₄ i)))) (fun i => b (r₃ (r₄ i)))
    (fun i => c (r₄ i)) d (hg₃.extend r₄ h₄)
    (ha₃.extend r₄ h₄) (hb₃.extend r₄ h₄) (hc.extend r₄ h₄) hd

/-- A single family includes all positive dimensions and every realized
payoff matrix. Its size index is used solely in the complexity proof. -/
structure GameInstance where
  size : ℕ
  positive : 1 ≤ size
  game : Game size

def GameInstance.input (i : GameInstance) : DataTree := gameTree i.game

theorem GameInstance.input_modest :
    Modest GameInstance.size (fun i => i.input.bits.length) := by
  have h := Modest.self GameInstance.size
  apply ((Modest.const GameInstance.size 20).mul (h.mul h)).mono
  intro i
  exact gameTree_size i.game i.positive

theorem game_input_builds : Builds GameInstance.size GameInstance.input
    (fun i => gameTree i.game) := Builds.identity GameInstance.input_modest

/-- Existence of the actual uniform polynomial-time bit program for the
certificate search, including reading the game, checking all unsupported
actions, and writing a self-delimiting exact rational profile. -/
theorem screen_exists : ∃ (screen : Code) (d : ℕ), ScreenSpec screen d := by
  have h := Builds.screenProgram (fun i : GameInstance => i.game) game_input_builds
  obtain ⟨p, d, hp⟩ := h.uniform
  refine ⟨p, d, ?_⟩
  intro n hn g _
  exact ⟨screenValue g, hp ⟨n, hn, g⟩, screenValue_failure g, screenValue_solution g⟩

/-- The only remaining program in this composition is the exact fallback.
This reduction retains the full distribution and all positive game sizes. -/
theorem assembled_of_rescue {rescue : Code} {e : ℕ} (hr : RescueSpec rescue e) :
    ∃ (p : Code) (d : ℕ), ∀ n : ℕ, 1 ≤ n → ∀ g : Game n,
      ∃ v : Bank, Within p (inputState g) v (bitBudget d e n g) ∧ Printed g v := by
  obtain ⟨screen, d, hs⟩ := screen_exists
  exact ⟨assembled screen rescue, d, fun _ hn g => assembled_within hs hr g hn⟩

end FE214.BitMachine



namespace FE214.BitMachine

/-! Binary arithmetic for the fallback. The mathematical integer attached
 to a word can have either sign. The word itself retains a prescribed
 number of low bits. The width is available to the machine as a counter.
 Arithmetic on these words is valid without any magnitude hypothesis.
 Signed comparisons and printing will use explicit magnitude bounds. -/

section CounterIteration

variable {I : Type} {s m : I → ℕ} {x : I → DataTree}

theorem Builds.unarySucc (h : Builds s x (fun i => countTree (m i))) :
    Builds s x (fun i => countTree (m i + 1)) :=
  (Builds.constant h.1 .leaf).pair h

theorem Builds.unaryTail (h : Builds s x (fun i => countTree (m i + 1))) :
    Builds s x (fun i => countTree (m i)) := by
  have h' : Builds s x (fun i => DataTree.node .leaf (countTree (m i))) := h
  exact h'.projections.2

/-- In addition to the accumulator, the step can compute its current
 zero-based index. The decreasing counter still controls termination. -/
theorem Builds.accumulateUp {b : I → ℕ}
    (hm : Builds s x (fun i => countTree (m i)))
    (a : I → ℕ → DataTree) (hzero : Builds s x (fun i => a i 0))
    (hb : Modest s b)
    (hsize : ∀ i k, k ≤ m i → (a i k).bits.length ≤ b i)
    (hstep : ∀ (J : Type) (r : J → I) (w : J → DataTree) (k : J → ℕ),
      (∀ j, k j < m (r j)) →
      Builds (fun j => s (r j)) w (fun j => x (r j)) →
      Builds (fun j => s (r j)) w (fun j => countTree (k j)) →
      Builds (fun j => s (r j)) w (fun j => a (r j) (k j)) →
      Builds (fun j => s (r j)) w (fun j => a (r j) (k j + 1))) :
    Builds s x (fun i => a i (m i)) := by
  refine Builds.accumulate hm a hzero hb hsize ?_
  intro J r w k hk hctx hrem hacc
  have hcur : Builds (fun j => s (r j)) w (fun j => countTree (k j)) := by
    apply ((hm.extend r hctx).unarySub hrem.unarySucc).retarget
    intro j
    apply congrArg countTree
    have ht := hk j
    omega
  exact hstep J r w k hk hctx hcur hacc

/-- The exponential counter is constructed by doubling, with a size
 hypothesis on its value. In the fallback the scale will be 2^n. -/
theorem Builds.powerCounter (hm : Builds s x (fun i => countTree (m i)))
    (hb : Modest s (fun i => 2 ^ m i)) :
    Builds s x (fun i => countTree (2 ^ m i)) := by
  have hzero : Builds s x (fun _ => countTree ((2 : ℕ) ^ 0)) :=
    Builds.constant hm.1 (countTree 1)
  refine Builds.accumulate hm (fun _ k => countTree (2 ^ k)) hzero hb.count ?_ ?_
  · intro i k hk
    rw [countTree_length, countTree_length]
    have h := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hk
    omega
  · intro J r w k hk hctx hrem hacc
    apply (hacc.unaryAdd hacc).retarget
    intro j
    rw [pow_succ, Nat.mul_two]

end CounterIteration

noncomputable section

open scoped Classical

/-- Arithmetic right shift, including on negative integers. -/
def shiftZ : ℕ → ℤ → ℤ
  | 0, z => z
  | k + 1, z => shiftZ k z / 2

def oddZ (z : ℤ) : Prop := z % 2 = 1

/-- Least-significant bit first, with exactly m digit positions. -/
def lowBits : ℕ → ℤ → DataTree
  | 0, _ => .leaf
  | m + 1, z => .node (truthTree (oddZ z)) (lowBits m (z / 2))

theorem shiftZ_succ (k : ℕ) (z : ℤ) :
    shiftZ (k + 1) z = shiftZ k (z / 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change shiftZ (k + 1) z / 2 = shiftZ k (z / 2) / 2
    rw [ih]

theorem shiftZ_complement (k : ℕ) (z : ℤ) :
    shiftZ k (-1 - z) = -1 - shiftZ k z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change shiftZ k (-1 - z) / 2 = -1 - shiftZ k z / 2
    rw [ih]
    omega

theorem truthTree_length (P : Prop) : (truthTree P).bits.length ≤ 3 := by
  by_cases h : P <;> simp [truthTree, h, boolTree, DataTree.bits]

theorem lowBits_length (m : ℕ) (z : ℤ) :
    (lowBits m z).bits.length ≤ 4 * m + 1 := by
  induction m generalizing z with
  | zero => simp [lowBits, DataTree.bits]
  | succ m ih =>
    rw [lowBits, DataTree.bits, List.length_cons, List.length_append]
    have h := truthTree_length (oddZ z)
    have ht := ih (z / 2)
    omega

theorem lowBits_spine (m : ℕ) (z : ℤ) : (lowBits m z).spine = m := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih => rw [lowBits, DataTree.spine, ih]

theorem lowBits_entry (m k : ℕ) (z : ℤ) (hk : k < m) :
    (lowBits m z).entry k = truthTree (oddZ (shiftZ k z)) := by
  induction m generalizing k z with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [lowBits, DataTree.entry, shiftZ_succ]
      exact ih k (z / 2) (by omega)

theorem lowBits_zero (m : ℕ) : lowBits m 0 = countTree m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : truthTree (oddZ 0) = .leaf := by simp [truthTree, oddZ]
    rw [lowBits, h, show (0 : ℤ) / 2 = 0 by decide, ih]
    rfl

theorem lowBits_one (m : ℕ) :
    lowBits (m + 1) 1 = .node (boolTree true) (countTree m) := by
  have h : truthTree (oddZ 1) = boolTree true := by
    rw [truthTree, if_pos (by unfold oddZ; decide)]
  rw [lowBits, h, show (1 : ℤ) / 2 = 0 by decide, lowBits_zero]

/-- Dropping an arbitrary multiple of the modulus preserves every
 stored bit, including for negative inputs. -/
theorem lowBits_period (m : ℕ) (z q : ℤ) :
    lowBits m (z + 2 ^ m * q) = lowBits m z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    have he : z + 2 ^ (m + 1) * q = z + 2 * (2 ^ m * q) := by
      rw [pow_succ]
      ring
    have ho : oddZ (z + 2 * (2 ^ m * q)) ↔ oddZ z := by
      unfold oddZ
      omega
    have hd : (z + 2 * (2 ^ m * q)) / 2 = z / 2 + 2 ^ m * q := by omega
    rw [he]
    simp only [lowBits, propext ho, hd, ih]

/-- A single extra high bit identifies the sign of a bounded integer. -/
theorem highBit_sign (m : ℕ) (z : ℤ) (hl : -(2 ^ m) ≤ z) (hu : z < 2 ^ m) :
    oddZ (shiftZ m z) ↔ z < 0 := by
  induction m generalizing z with
  | zero =>
    rw [pow_zero] at hl hu
    change oddZ z ↔ z < 0
    unfold oddZ
    omega
  | succ m ih =>
    rw [pow_succ] at hl hu
    rw [shiftZ_succ, ih (z / 2) (by omega) (by omega)]
    omega

theorem lowBits_natural (m : ℕ) (z : ℤ) (hl : 0 ≤ z) (hu : z < 2 ^ m) :
    ((lowBits m z).natural : ℤ) = z := by
  induction m generalizing z with
  | zero =>
    rw [pow_zero] at hu
    change ((0 : ℕ) : ℤ) = z
    omega
  | succ m ih =>
    rw [pow_succ] at hu
    have ht := ih (z / 2) (by omega) (by omega)
    rw [lowBits, DataTree.natural, Nat.cast_add, Nat.cast_mul, ht]
    by_cases hp : oddZ z
    · rw [if_pos ((truthTree_true _).mpr hp)]
      unfold oddZ at hp
      omega
    · have hf : (truthTree (oddZ z)).mark ≠ true :=
        fun h => hp ((truthTree_true _).mp h)
      rw [if_neg hf]
      unfold oddZ at hp
      omega

/-- External signed-magnitude encoding. The arithmetic representation
 may use a different high bit for the same mathematical integer. -/
def signedTree (m : ℕ) (z : ℤ) : DataTree :=
  .node (truthTree (z < 0)) (lowBits (m + 1) |z|)

theorem signedTree_integer (m : ℕ) (z : ℤ) (hz : |z| < 2 ^ m) :
    (signedTree m z).integer = z := by
  have hpow : (2 : ℤ) ^ m ≤ 2 ^ (m + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
  have hv := lowBits_natural (m + 1) |z| (abs_nonneg _) (hz.trans_le hpow)
  rw [signedTree, DataTree.integer, hv]
  by_cases h : z < 0
  · rw [if_pos ((truthTree_true _).mpr h), abs_of_neg h, neg_neg]
  · have hf : (truthTree (z < 0)).mark ≠ true := fun he => h ((truthTree_true _).mp he)
    rw [if_neg hf, abs_of_nonneg (le_of_not_gt h)]

/-! Uniform construction of words from digit tests. The accumulator
 always consists of a suffix of the desired word. -/

section WordPrograms

variable {I J : Type} {s m L : I → ℕ} {x : I → DataTree}

theorem Builds.makeLowBits (z : I → ℤ)
    (hm : Builds s x (fun i => countTree (m i)))
    (hd : AtIndices s x m (fun i j => truthTree (oddZ (shiftZ j.val (z i))))) :
    Builds s x (fun i => lowBits (m i) (z i)) := by
  let a : I → ℕ → DataTree := fun i k => lowBits k (shiftZ (m i - k) (z i))
  have hb := ((Modest.const s 4).mul hm.counter).add (Modest.const s 1)
  have h : Builds s x (fun i => a i (m i)) := by
    refine Builds.accumulate hm a (Builds.constant hm.1 .leaf) hb ?_ ?_
    · intro i k hk
      exact (lowBits_length k _).trans
        (Nat.add_le_add (Nat.mul_le_mul_left 4 hk) le_rfl)
    · intro U r w k hk hctx hrem hacc
      let j : (u : U) → Fin (m (r u)) := fun u => reverseIndex (k u) (hk u)
      have ht := hd U r w j hctx hrem
      apply (ht.pair hacc).retarget
      intro u
      have he : shiftZ (m (r u) - k u) (z (r u)) =
          shiftZ (m (r u) - (k u + 1)) (z (r u)) / 2 := by
        have hlt := hk u
        rw [show m (r u) - k u = m (r u) - (k u + 1) + 1 by omega]
        rfl
      dsimp only [a, j, reverseIndex]
      rw [he] <;> rfl
  apply h.retarget
  intro i
  dsimp only [a]
  rw [Nat.sub_self]
  rfl

/-- A word program computes both its width and its low bits, uniformly
 on the entire family. The specification does not grant access to z. -/
structure BinWord (s : I → ℕ) (x : I → DataTree) (m : I → ℕ) (z : I → ℤ) : Prop where
  width : Builds s x (fun i => countTree (m i))
  data : Builds s x (fun i => lowBits (m i) (z i))

namespace BinWord

variable {a b : I → ℤ}

theorem extend (h : BinWord s x m a) (r : J → I) {w : J → DataTree}
    (hw : Builds (fun j => s (r j)) w (fun j => x (r j))) :
    BinWord (fun j => s (r j)) w (fun j => m (r j)) (fun j => a (r j)) :=
  ⟨h.width.extend r hw, h.data.extend r hw⟩

theorem congr (h : BinWord s x m a) (he : ∀ i, a i = b i) : BinWord s x m b := by
  have hfun : a = b := funext he
  rw [← hfun]
  exact h

theorem zero (hm : Builds s x (fun i => countTree (m i))) :
    BinWord s x m (fun _ => 0) :=
  ⟨hm, hm.retarget (fun i => (lowBits_zero (m i)).symm)⟩

theorem one (hm : Builds s x (fun i => countTree (L i + 1))) :
    BinWord s x (fun i => L i + 1) (fun _ => 1) := by
  refine ⟨hm, ?_⟩
  apply ((Builds.constant hm.1 (boolTree true)).pair hm.unaryTail).retarget
  intro i
  exact (lowBits_one (L i)).symm

theorem select {P : I → Prop} [DecidablePred P] (hp : Checks s x P)
    (ha : BinWord s x m a) (hb : BinWord s x m b) :
    BinWord s x m (fun i => if P i then a i else b i) := by
  refine ⟨ha.width, ?_⟩
  apply (hp.select ha.data hb.data).retarget
  intro i
  by_cases h : P i <;> simp [h]

theorem digitAt {k : I → ℕ} (h : BinWord s x m a)
    (hk : Builds s x (fun i => countTree (k i))) (hlt : ∀ i, k i < m i) :
    Checks s x (fun i => oddZ (shiftZ (k i) (a i))) := by
  apply (h.data.entry hk).retarget
  intro i
  exact lowBits_entry (m i) (k i) (a i) (hlt i)

theorem complement (h : BinWord s x m a) :
    BinWord s x m (fun i => -1 - a i) := by
  refine ⟨h.width, Builds.makeLowBits _ h.width ?_⟩
  intro U r w j hctx hj
  have hd := (h.extend r hctx).digitAt hj (fun u => (j u).isLt)
  have he (u : U) : (¬ oddZ (shiftZ (j u).val (a (r u)))) ↔
      oddZ (shiftZ (j u).val (-1 - a (r u))) := by
    rw [shiftZ_complement]
    unfold oddZ
    omega
  exact (hd.neg.equiv he).program

/-- Fixed-width accumulation has a uniform size bound even when the
 mathematical integers used in its invariant become very large. -/
theorem accumulate {k : I → ℕ} (hk : Builds s x (fun i => countTree (k i)))
    (v : I → ℕ → ℤ) (hzero : BinWord s x m (fun i => v i 0))
    (hstep : ∀ (U : Type) (r : U → I) (w : U → DataTree) (j : U → ℕ),
      (∀ u, j u < k (r u)) →
      Builds (fun u => s (r u)) w (fun u => x (r u)) →
      Builds (fun u => s (r u)) w (fun u => countTree (j u)) →
      BinWord (fun u => s (r u)) w (fun u => m (r u))
        (fun u => v (r u) (j u)) →
      BinWord (fun u => s (r u)) w (fun u => m (r u))
        (fun u => v (r u) (j u + 1))) :
    BinWord s x m (fun i => v i (k i)) := by
  have hb := ((Modest.const s 4).mul hzero.width.counter).add (Modest.const s 1)
  refine ⟨hzero.width, Builds.accumulateUp hk (fun i j => lowBits (m i) (v i j))
    hzero.data hb ?_ ?_⟩
  · intro i j _
    exact lowBits_length _ _
  · intro U r w j hj hctx hcur hacc
    exact (hstep U r w j hj hctx hcur ⟨hzero.width.extend r hctx, hacc⟩).data

end BinWord

end WordPrograms

/-! Carry propagation. Each carry is one Boolean. The following integer
 identities justify the logic on both positive and negative operands. -/

def carryZ (a b c : ℤ) (k : ℕ) : ℤ :=
  shiftZ k (a + b + c) - shiftZ k a - shiftZ k b

theorem carryZ_zero (a b c : ℤ) : carryZ a b c 0 = c := by
  simp only [carryZ, shiftZ]
  ring

theorem carryZ_step (a b c : ℤ) (k : ℕ) :
    carryZ a b c (k + 1) =
      (shiftZ k a % 2 + shiftZ k b % 2 + carryZ a b c k) / 2 := by
  simp only [carryZ, shiftZ]
  omega

theorem carryZ_range (a b : ℤ) {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) :
    carryZ a b c k = 0 ∨ carryZ a b c k = 1 := by
  induction k with
  | zero => rwa [carryZ_zero]
  | succ k ih =>
    rw [carryZ_step]
    omega

theorem carryZ_test (a b : ℤ) {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) :
    (oddZ (shiftZ k a) ∧ oddZ (shiftZ k b) ∨
      (oddZ (shiftZ k a) ∨ oddZ (shiftZ k b)) ∧ carryZ a b c k = 1) ↔
    carryZ a b c (k + 1) = 1 := by
  have h := carryZ_range a b hc k
  rw [carryZ_step]
  unfold oddZ
  omega

theorem oddZ_triple (a b c : ℤ) (hc : c = 0 ∨ c = 1) :
    ((oddZ a ↔ oddZ b) ↔ c = 1) ↔ oddZ (a + b + c) := by
  unfold oddZ
  omega

theorem add_digit_test (a b : ℤ) {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) :
    ((oddZ (shiftZ k a) ↔ oddZ (shiftZ k b)) ↔ carryZ a b c k = 1) ↔
    oddZ (shiftZ k (a + b + c)) := by
  have h := oddZ_triple (shiftZ k a) (shiftZ k b) (carryZ a b c k)
    (carryZ_range a b hc k)
  have he : shiftZ k a + shiftZ k b + carryZ a b c k = shiftZ k (a + b + c) := by
    unfold carryZ
    ring
  rwa [he] at h

section ArithmeticPrograms

variable {I : Type} {s m L : I → ℕ} {x : I → DataTree}
  {a b : I → ℤ}

namespace BinWord

theorem carry {k : I → ℕ} {c : ℤ} (ha : BinWord s x m a) (hb : BinWord s x m b)
    (hc : c = 0 ∨ c = 1) (hk : Builds s x (fun i => countTree (k i)))
    (hlt : ∀ i, k i < m i) : Checks s x (fun i => carryZ (a i) (b i) c (k i) = 1) := by
  let v : I → ℕ → DataTree := fun i j => truthTree (carryZ (a i) (b i) c j = 1)
  have hz : Builds s x (fun i => v i 0) := by
    apply (Builds.constant hk.1 (truthTree (c = 1))).retarget
    intro i
    simp only [v, carryZ_zero]
  refine Builds.accumulateUp hk v hz (Modest.const s 3) ?_ ?_
  · intro i j _
    exact truthTree_length _
  · intro U r w j hj hctx hcur hacc
    have hjm (u : U) : j u < m (r u) := (hj u).trans (hlt (r u))
    have h₁ := (ha.extend r hctx).digitAt hcur hjm
    have h₂ := (hb.extend r hctx).digitAt hcur hjm
    have hprev : Checks (fun u => s (r u)) w
        (fun u => carryZ (a (r u)) (b (r u)) c (j u) = 1) := hacc
    have ht := (h₁.both h₂).either ((h₁.either h₂).both hprev)
    exact (ht.equiv (fun u => carryZ_test (a (r u)) (b (r u)) hc (j u))).program

/-- Each output digit is obtained from the two input digits and a
 bounded traversal computing its carry. No unbounded integer operation
 appears in the four-stack program. -/
theorem addCarry (ha : BinWord s x m a) (hb : BinWord s x m b)
    (c : ℤ) (hc : c = 0 ∨ c = 1) :
    BinWord s x m (fun i => a i + b i + c) := by
  refine ⟨ha.width, Builds.makeLowBits _ ha.width ?_⟩
  intro U r w j hctx hj
  have ha' := ha.extend r hctx
  have hb' := hb.extend r hctx
  have h₁ := ha'.digitAt hj (fun u => (j u).isLt)
  have h₂ := hb'.digitAt hj (fun u => (j u).isLt)
  have h₃ := ha'.carry hb' hc hj (fun u => (j u).isLt)
  exact (((h₁.same h₂).same h₃).equiv
    (fun u => add_digit_test (a (r u)) (b (r u)) hc (j u).val)).program

theorem add (ha : BinWord s x m a) (hb : BinWord s x m b) :
    BinWord s x m (fun i => a i + b i) :=
  (ha.addCarry hb 0 (Or.inl rfl)).congr (fun i => add_zero _)

theorem sub (ha : BinWord s x m a) (hb : BinWord s x m b) :
    BinWord s x m (fun i => a i - b i) := by
  apply (ha.addCarry hb.complement 1 (Or.inr rfl)).congr
  intro i
  ring

theorem opposite (ha : BinWord s x m a) : BinWord s x m (fun i => -a i) := by
  apply ((zero ha.width).sub ha).congr
  intro i
  ring

theorem ofCounter {k : I → ℕ} (hm : Builds s x (fun i => countTree (L i + 1)))
    (hk : Builds s x (fun i => countTree (k i))) :
    BinWord s x (fun i => L i + 1) (fun i => (k i : ℤ)) := by
  refine accumulate hk (fun _ j => (j : ℤ)) (zero hm) ?_
  intro U r w j hj hctx hcur hacc
  apply (hacc.add (one (hm.extend r hctx))).congr
  intro u
  simp

end BinWord

end ArithmeticPrograms

/-! Multiplication reads the multiplier from its highest retained digit
 down. At stage k, subtracting the shifted high part of the multiplier
 makes the initial product zero even when the multiplier is negative. -/

def productStage (a b : ℤ) (m k : ℕ) : ℤ :=
  a * (shiftZ (m - k) b - 2 ^ k * shiftZ m b)

theorem productStage_zero (a b : ℤ) (m : ℕ) : productStage a b m 0 = 0 := by
  simp [productStage]

theorem productStage_step (a b : ℤ) (m k : ℕ) (hk : k < m) :
    productStage a b m (k + 1) =
      if oddZ (shiftZ (m - (k + 1)) b) then
        productStage a b m k + productStage a b m k + a
      else productStage a b m k + productStage a b m k := by
  have hs : shiftZ (m - k) b = shiftZ (m - (k + 1)) b / 2 := by
    rw [show m - k = m - (k + 1) + 1 by omega]
    rfl
  unfold productStage
  rw [pow_succ]
  by_cases h : oddZ (shiftZ (m - (k + 1)) b)
  · rw [if_pos h]
    have he : shiftZ (m - (k + 1)) b = 2 * shiftZ (m - k) b + 1 := by
      unfold oddZ at h
      omega
    rw [he]
    ring
  · rw [if_neg h]
    have he : shiftZ (m - (k + 1)) b = 2 * shiftZ (m - k) b := by
      unfold oddZ at h
      omega
    rw [he]
    ring

theorem productStage_final (a b : ℤ) (m : ℕ) :
    lowBits m (productStage a b m m) = lowBits m (a * b) := by
  have he : productStage a b m m = a * b + 2 ^ m * (-(a * shiftZ m b)) := by
    simp only [productStage, Nat.sub_self, shiftZ]
    ring
  rw [he, lowBits_period]

section ProductPrograms

variable {I : Type} {s m L : I → ℕ} {x : I → DataTree} {a b : I → ℤ}

namespace BinWord

theorem mul (ha : BinWord s x m a) (hb : BinWord s x m b) :
    BinWord s x m (fun i => a i * b i) := by
  let v : I → ℕ → ℤ := fun i k => productStage (a i) (b i) (m i) k
  have hz : BinWord s x m (fun i => v i 0) := by
    apply (zero ha.width).congr
    intro i
    exact (productStage_zero _ _ _).symm
  have h : BinWord s x m (fun i => v i (m i)) := by
    refine accumulate ha.width v hz ?_
    intro U r w k hk hctx hcur hacc
    have ha' := ha.extend r hctx
    have hb' := hb.extend r hctx
    have hrem := ha'.width.unarySub hcur.unarySucc
    have hlt (u : U) : m (r u) - (k u + 1) < m (r u) := by
      have h := hk u
      omega
    have hd := hb'.digitAt hrem hlt
    have htwice := hacc.add hacc
    apply (select hd (htwice.add ha') htwice).congr
    intro u
    exact (productStage_step (a (r u)) (b (r u)) (m (r u)) (k u) (hk u)).symm
  exact ⟨ha.width, h.data.retarget (fun i => productStage_final _ _ _)⟩

/-- Sign, equality to zero and signed output are exact when the
 absolute value fits below the sign position. -/
theorem negative (h : BinWord s x (fun i => L i + 1) a)
    (hb : ∀ i, |a i| < 2 ^ L i) : Checks s x (fun i => a i < 0) := by
  apply (h.digitAt h.width.unaryTail (fun i => Nat.lt_succ_self _)).equiv
  intro i
  obtain ⟨hl, hu⟩ := abs_lt.mp (hb i)
  exact highBit_sign (L i) (a i) hl.le hu

theorem nonnegative (h : BinWord s x (fun i => L i + 1) a)
    (hb : ∀ i, |a i| < 2 ^ L i) : Checks s x (fun i => 0 ≤ a i) := by
  apply (h.negative hb).neg.equiv
  intro i
  exact not_lt

theorem zeroTest (h : BinWord s x (fun i => L i + 1) a)
    (hb : ∀ i, |a i| < 2 ^ L i) : Checks s x (fun i => a i = 0) := by
  have hneg := h.opposite.nonnegative (fun i => by rw [abs_neg]; exact hb i)
  apply ((h.nonnegative hb).both hneg).equiv
  intro i
  omega

theorem equalTest (ha : BinWord s x (fun i => L i + 1) a)
    (hb : BinWord s x (fun i => L i + 1) b)
    (hd : ∀ i, |a i - b i| < 2 ^ L i) : Checks s x (fun i => a i = b i) := by
  apply ((ha.sub hb).zeroTest hd).equiv
  intro i
  exact sub_eq_zero

theorem signedOutput (h : BinWord s x (fun i => L i + 1) a)
    (hb : ∀ i, |a i| < 2 ^ L i) :
    Builds s x (fun i => signedTree (L i) (a i)) := by
  have hn := h.negative hb
  have hm : BinWord s x (fun i => L i + 1) (fun i => |a i|) := by
    apply (select hn h.opposite h).congr
    intro i
    by_cases hi : a i < 0
    · rw [if_pos hi, abs_of_neg hi]
    · rw [if_neg hi, abs_of_nonneg (le_of_not_gt hi)]
  exact hn.program.pair hm.data

end BinWord

end ProductPrograms

/-! Finite sums of encoded words. A partial sum is specified in ℤ.
 Its low bits suffice for the entire addition loop. -/

def partialZ {m : ℕ} (v : Fin m → ℤ) (k : ℕ) : ℤ :=
  ∑ j, if j.val < k then v j else 0

theorem partialZ_zero {m : ℕ} (v : Fin m → ℤ) : partialZ v 0 = 0 := by
  simp [partialZ]

theorem partialZ_full {m : ℕ} (v : Fin m → ℤ) : partialZ v m = ∑ j, v j := by
  unfold partialZ
  apply Finset.sum_congr rfl
  intro j _
  exact if_pos j.isLt

theorem partialZ_step {m : ℕ} (v : Fin m → ℤ) (k : ℕ) (hk : k < m) :
    partialZ v (k + 1) = partialZ v k + v ⟨k, hk⟩ := by
  let u : Fin m := ⟨k, hk⟩
  calc
    _ = ∑ j : Fin m, ((if j.val < k then v j else 0) +
        (if j = u then v j else 0)) := by
      unfold partialZ
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : j = u
      · subst j
        simp [u]
      · have hv : j.val ≠ k := fun h => he (Fin.ext h)
        have hlt : j.val < k + 1 ↔ j.val < k := by omega
        simp [he, hlt]
    _ = _ := by simp [Finset.sum_add_distrib, partialZ, u]

section SumPrograms

variable {I : Type} {s m d : I → ℕ} {x : I → DataTree}

theorem BinWord.sumFin (hm : Builds s x (fun i => countTree (m i)))
    (hd : Builds s x (fun i => countTree (d i)))
    (v : (i : I) → Fin (d i) → ℤ)
    (hf : AtIndices s x d (fun i j => lowBits (m i) (v i j))) :
    BinWord s x m (fun i => ∑ j, v i j) := by
  have hz : BinWord s x m (fun i => partialZ (v i) 0) :=
    (BinWord.zero hm).congr (fun i => (partialZ_zero _).symm)
  have h : BinWord s x m (fun i => partialZ (v i) (d i)) := by
    refine BinWord.accumulate hd (fun i k => partialZ (v i) k) hz ?_
    intro U r w k hk hctx hcur hacc
    let j : (u : U) → Fin (d (r u)) := fun u => ⟨k u, hk u⟩
    have hterm : BinWord (fun u => s (r u)) w (fun u => m (r u))
        (fun u => v (r u) (j u)) :=
      ⟨hm.extend r hctx, hf U r w j hctx hcur⟩
    exact (hacc.add hterm).congr (fun u => (partialZ_step (v (r u)) (k u) (hk u)).symm)
  exact h.congr (fun i => partialZ_full _)

theorem Builds.vectorEntry {f : (i : I) → Fin (d i) → DataTree}
    (hv : Builds s x (fun i => vectorTree (f i)))
    (j : (i : I) → Fin (d i))
    (hj : Builds s x (fun i => countTree (j i).val)) :
    Builds s x (fun i => f i (j i)) :=
  (hv.entry hj).retarget (fun i => vectorTree_entry (f i) (j i))

theorem Builds.vectorIndices {f : (i : I) → Fin (d i) → DataTree}
    (hv : Builds s x (fun i => vectorTree (f i))) : AtIndices s x d f := by
  intro U r w j hctx hj
  exact (hv.extend r hctx).vectorEntry j hj

theorem BinWord.sumVector (hm : Builds s x (fun i => countTree (m i)))
    (hd : Builds s x (fun i => countTree (d i)))
    (v : (i : I) → Fin (d i) → ℤ)
    (hv : Builds s x (fun i => vectorTree (fun j => lowBits (m i) (v i j)))) :
    BinWord s x m (fun i => ∑ j, v i j) :=
  BinWord.sumFin hm hd v hv.vectorIndices

end SumPrograms

/-! Construction of the common arithmetic width. A further bit above
 the previously established bound is reserved for the sign test. -/

def precision (n : ℕ) : ℕ := workBits n * 4 + 1

theorem integerLimit_strict (n : ℕ) : integerLimit n < (2 : ℤ) ^ precision n := by
  have h := integerLimit_lower n
  rw [precision, pow_succ]
  unfold integerLimit at h ⊢
  omega

theorem precision_expression (n : ℕ) :
    (n + n + 1 + 1) *
      (((2 ^ n * 2 ^ n) * (2 ^ n * 2 ^ n)) * (2 ^ n * 2 ^ n)) * 4 + 1 =
      precision n := by
  have he : (8 : ℕ) ^ n = (2 ^ n) ^ 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, Nat.mul_comm 3 n, pow_mul]
  rw [precision, workBits, pow_add (8 : ℕ), he]
  ring

theorem Builds.precisionCounter {I : Type} {s N : I → ℕ} {x : I → DataTree}
    (hn : Builds s x (fun i => countTree (N i)))
    (hb : Modest s (fun i => 2 ^ N i)) :
    Builds s x (fun i => countTree (precision (N i))) := by
  have hp := hn.powerCounter hb
  have hs := hp.unaryMul hp
  have h8 := (hs.unaryMul hs).unaryMul hs
  have hbase := (hn.unaryAdd hn).unarySucc.unarySucc
  have hfour := Builds.constant hn.1 (countTree 4)
  apply (((hbase.unaryMul h8).unaryMul hfour).unarySucc).retarget
  intro i
  exact congrArg countTree (precision_expression (N i))

/-! Enumerating Boolean choices with two counters. There are 2^n row
 masks and 2^n column masks. Every choice of one column per label is
 represented, so the existence proof for good bases applies directly. -/

def choiceDigit (t k : ℕ) : Bool := decide (shiftZ k (t : ℤ) % 2 = 1)

theorem choiceDigit_test (t k : ℕ) :
    choiceDigit t k = true ↔ oddZ (shiftZ k (t : ℤ)) := by
  rw [choiceDigit, decide_eq_true_eq]
  rfl

theorem choiceDigit_low (t : ℕ) (b : Bool) :
    choiceDigit (2 * t + (if b then 1 else 0)) 0 = b := by
  cases b with
  | false =>
    apply bool_ext_true
    rw [choiceDigit_test]
    constructor
    · intro h
      change ((↑(2 * t + 0 : ℕ) : ℤ) % 2 = 1) at h
      push_cast at h
      exfalso
      omega
    · intro h
      cases h
  | true =>
    rw [choiceDigit_test]
    simp only [shiftZ, oddZ, if_true]
    push_cast
    omega

theorem choiceDigit_high (t k : ℕ) (b : Bool) :
    choiceDigit (2 * t + (if b then 1 else 0)) (k + 1) = choiceDigit t k := by
  have h : ((2 * t + (if b then 1 else 0) : ℕ) : ℤ) / 2 = (t : ℤ) := by
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> push_cast <;> omega
  unfold choiceDigit
  rw [shiftZ_succ, h]

theorem choiceDigit_surjective (n : ℕ) :
    ∀ f : Fin n → Bool, ∃ t : Fin (2 ^ n), ∀ j : Fin n, choiceDigit t.val j.val = f j := by
  induction n with
  | zero =>
    intro f
    exact ⟨⟨0, by decide⟩, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro f
    obtain ⟨t, ht⟩ := ih (fun j => f j.succ)
    let v := 2 * t.val + if f 0 then 1 else 0
    have hv : v < 2 ^ (n + 1) := by
      have h := t.isLt
      rw [pow_succ]
      dsimp only [v]
      split <;> omega
    refine ⟨⟨v, hv⟩, ?_⟩
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact choiceDigit_low t.val (f 0)
    · exact (choiceDigit_high t.val i.val (f 0)).trans (ht i)

variable {n : ℕ}

def maskChoice (u v : Fin (2 ^ n)) (j : Action n) : Bool :=
  if j.1 then choiceDigit v.val j.2.val else choiceDigit u.val j.2.val

theorem maskChoice_surjective (f : Action n → Bool) :
    ∃ u v : Fin (2 ^ n), maskChoice (n := n) u v = f := by
  obtain ⟨u, hu⟩ := choiceDigit_surjective n (fun j => f (false, j))
  obtain ⟨v, hv⟩ := choiceDigit_surjective n (fun j => f (true, j))
  refine ⟨u, v, ?_⟩
  funext j
  rcases j with ⟨b, j⟩
  cases b with
  | false => exact hu j
  | true => exact hv j

def actionVector (f : Action n → DataTree) : DataTree :=
  .node (vectorTree (fun i => f (false, i))) (vectorTree (fun j => f (true, j)))

def choiceTree (f : Action n → Bool) : DataTree := actionVector (fun j => boolTree (f j))

section ChoicePrograms

variable {I : Type} {s N : I → ℕ} {x : I → DataTree}

theorem Checks.toBoolTree {a : I → Bool} (h : Checks s x (fun i => a i = true)) :
    Builds s x (fun i => boolTree (a i)) := by
  apply h.program.retarget
  intro i
  cases a i <;> simp [truthTree, boolTree]

theorem Builds.maskVector (hn : Builds s x (fun i => countTree (N i)))
    (u : (i : I) → Fin (2 ^ N i))
    (hu : Builds s x (fun i => countTree (u i).val)) :
    Builds s x (fun i => vectorTree (fun j : Fin (N i) =>
      boolTree (choiceDigit (u i).val j.val))) := by
  have hw := BinWord.ofCounter hn.unarySucc hu
  apply Builds.vector hn
  intro J r w j hctx hj
  have hd := (hw.extend r hctx).digitAt hj
    (fun t => (j t).isLt.trans (Nat.lt_succ_self _))
  have hc : Checks (fun t => s (r t)) w
      (fun t => choiceDigit (u (r t)).val (j t).val = true) :=
    hd.equiv (fun t => (choiceDigit_test _ _).symm)
  exact hc.toBoolTree

theorem Builds.maskProgram (hn : Builds s x (fun i => countTree (N i)))
    (u v : (i : I) → Fin (2 ^ N i))
    (hu : Builds s x (fun i => countTree (u i).val))
    (hv : Builds s x (fun i => countTree (v i).val)) :
    Builds s x (fun i => choiceTree (maskChoice (n := N i) (u i) (v i))) :=
  (hn.maskVector u hu).pair (hn.maskVector v hv)

end ChoicePrograms

/-! Exact output from a pair of bounded ticket vectors. Both denominator
 sums and the signed-magnitude conversions are computed by bit programs. -/

def sideTree (L : ℕ) (z : Tickets n) : DataTree :=
  .node (signedTree L (ticketTotal z)) (vectorTree (fun j => signedTree L (z j)))

def ticketTree (z : Tickets n × Tickets n) : DataTree :=
  .node (sideTree (precision n) z.1) (sideTree (precision n) z.2)

def ticketWords (z : Tickets n × Tickets n) : DataTree :=
  actionVector (fun j => lowBits (precision n + 1) (ticketAt z j))

theorem ticket_print_bounds (z : Tickets n) (hz : TicketsFit ((2 : ℤ) ^ workBits n) z) :
    |ticketTotal z| < (2 : ℤ) ^ precision n ∧
    ∀ j, |z j| < (2 : ℤ) ^ precision n := by
  obtain ⟨hH, hn⟩ := workMagnitude_dimension n
  have htotal := (ticket_verification_bounds hz hH hn).1
  have hsq : ((2 : ℤ) ^ workBits n) ^ 2 ≤ integerLimit n := by
    rw [integerLimit, pow_mul]
    exact pow_le_pow_right₀ hH (by decide : (2 : ℕ) ≤ 4)
  have hsingle : (2 : ℤ) ^ workBits n ≤ integerLimit n :=
    (selection_arithmetic_room n).height_le
  exact ⟨(htotal.trans hsq).trans_lt (integerLimit_strict n),
    fun j => ((hz j).trans hsingle).trans_lt (integerLimit_strict n)⟩

theorem sideTree_mix (z : Tickets n) (hz : TicketsFit ((2 : ℤ) ^ workBits n) z) :
    binaryMix (signedTree (precision n) (ticketTotal z))
      (vectorTree (fun j => signedTree (precision n) (z j))) = ticketMix z := by
  obtain ⟨ht, hv⟩ := ticket_print_bounds z hz
  funext j
  rw [binaryMix, vectorTree_entry, signedTree_integer _ _ (hv j),
    signedTree_integer _ _ ht, ticketMix]

theorem ticketTree_solution {g : Game n} {z : Tickets n × Tickets n}
    (hz : TicketsFit ((2 : ℤ) ^ workBits n) z.1 ∧
      TicketsFit ((2 : ℤ) ^ workBits n) z.2)
    (h : TicketNash g z.1 z.2) : TreeSolution g (ticketTree z) := by
  refine ⟨signedTree (precision n) (ticketTotal z.1),
    signedTree (precision n) (ticketTotal z.2),
    vectorTree (fun j => signedTree (precision n) (z.1 j)),
    vectorTree (fun j => signedTree (precision n) (z.2 j)), rfl,
    ?_, ?_, vectorTree_spine _, vectorTree_spine _, ?_⟩
  · rw [signedTree_integer _ _ (ticket_print_bounds z.1 hz.1).1]
    exact h.1.1
  · rw [signedTree_integer _ _ (ticket_print_bounds z.2 hz.2).1]
    exact h.2.1.1
  · rw [sideTree_mix z.1 hz.1, sideTree_mix z.2 hz.2]
    exact (ticketNash_iff g z.1 z.2).mpr h

section TicketPrograms

variable {I : Type} {s N : I → ℕ} {x : I → DataTree}

theorem Builds.sideProgram (hn : Builds s x (fun i => countTree (N i)))
    (hL : Builds s x (fun i => countTree (precision (N i))))
    (z : (i : I) → Tickets (N i))
    (hz : ∀ i, TicketsFit ((2 : ℤ) ^ workBits (N i)) (z i))
    (hv : Builds s x (fun i => vectorTree
      (fun j => lowBits (precision (N i) + 1) (z i j)))) :
    Builds s x (fun i => sideTree (precision (N i)) (z i)) := by
  have hm := hL.unarySucc
  have hsum : BinWord s x (fun i => precision (N i) + 1)
      (fun i => ticketTotal (z i)) := BinWord.sumVector hm hn z hv
  have hden := hsum.signedOutput (fun i => (ticket_print_bounds (z i) (hz i)).1)
  have hnums : Builds s x (fun i => vectorTree
      (fun j => signedTree (precision (N i)) (z i j))) := by
    apply Builds.vector hn
    intro J r w j hctx hj
    have hword : BinWord (fun u => s (r u)) w
        (fun u => precision (N (r u)) + 1) (fun u => z (r u) (j u)) :=
      ⟨hm.extend r hctx, (hv.extend r hctx).vectorEntry j hj⟩
    exact hword.signedOutput
      (fun u => (ticket_print_bounds (z (r u)) (hz (r u))).2 (j u))
  exact hden.pair hnums

theorem Builds.ticketProgram (hn : Builds s x (fun i => countTree (N i)))
    (hb : Modest s (fun i => 2 ^ N i)) (z : (i : I) → Tickets (N i) × Tickets (N i))
    (hz : ∀ i, TicketsFit ((2 : ℤ) ^ workBits (N i)) (z i).1 ∧
      TicketsFit ((2 : ℤ) ^ workBits (N i)) (z i).2)
    (hv : Builds s x (fun i => ticketWords (z i))) :
    Builds s x (fun i => ticketTree (z i)) := by
  have hL := hn.precisionCounter hb
  unfold ticketWords actionVector at hv
  have hrow := hn.sideProgram hL (fun i => (z i).1) (fun i => (hz i).1) hv.projections.1
  have hcol := hn.sideProgram hL (fun i => (z i).2) (fun i => (hz i).2) hv.projections.2
  exact hrow.pair hcol

end TicketPrograms

/-! The remaining interface is a single selection, with its game and
 Boolean choice vector already supplied by uniform bit programs. The
 checks concern the original integer equations, including singular
 selections. No equilibrium or probability hypothesis occurs here. -/

def SolvesTrial : Prop :=
  ∀ (I : Type) (s N : I → ℕ) (x : I → DataTree)
    (g : (i : I) → Game (N i)) (f : (i : I) → Action (N i) → Bool),
    Modest s (fun i => 2 ^ N i) →
    Builds s x (fun i => gameTree (g i)) →
    Builds s x (fun i => choiceTree (f i)) →
    Checks s x (fun i => passes (g i) (f i) = true) ∧
    Builds s x (fun i => ticketWords (selectionTickets (g i) (f i)))

def trialTree (g : Game n) (f : Action n → Bool) : DataTree :=
  if passes g f then ticketTree (selectionTickets g f) else .leaf

theorem trialTree_mark (g : Game n) (f : Action n → Bool) :
    (trialTree g f).mark = true ↔ passes g f = true := by
  cases h : passes g f <;> simp [trialTree, h, ticketTree, DataTree.mark]

theorem trialTree_solution (g : Game n) (f : Action n → Bool)
    (h : (trialTree g f).mark = true) : TreeSolution g (trialTree g f) := by
  have hp := (trialTree_mark g f).mp h
  rw [trialTree, if_pos hp]
  exact ticketTree_solution (selectionTickets_fit g f) (passes_ticketNash hp)

theorem Builds.trialProgram {I : Type} {s N : I → ℕ} {x : I → DataTree}
    (htrial : SolvesTrial) (g : (i : I) → Game (N i))
    (f : (i : I) → Action (N i) → Bool)
    (hb : Modest s (fun i => 2 ^ N i))
    (hg : Builds s x (fun i => gameTree (g i)))
    (hf : Builds s x (fun i => choiceTree (f i))) :
    Builds s x (fun i => trialTree (g i) (f i)) := by
  obtain ⟨hc, hw⟩ := htrial I s N x g f hb hg hf
  have hout := hg.dimension.ticketProgram hb
    (fun i => selectionTickets (g i) (f i))
    (fun i => selectionTickets_fit (g i) (f i)) hw
  exact hc.select hout (Builds.constant hg.1 .leaf)

/-- The outer enumeration consists of two bounded loops. Both loops
 have a bound computable from the input dimension alone. -/
def rescueValue (g : Game n) : DataTree :=
  pickTree (fun u : Fin (2 ^ n) => pickTree (fun v : Fin (2 ^ n) =>
    trialTree g (maskChoice (n := n) u v)))

theorem rescueValue_mark (g : Game n) (hn : 1 ≤ n) :
    (rescueValue g).mark = true := by
  obtain ⟨f, hf, hg⟩ := game_good_selection g hn
  obtain ⟨u, v, he⟩ := maskChoice_surjective f
  unfold rescueValue
  rw [pickTree_mark]
  refine ⟨u, ?_⟩
  rw [pickTree_mark]
  refine ⟨v, ?_⟩
  rw [trialTree_mark, he]
  exact good_passes hf hg

theorem rescueValue_solution (g : Game n) (hn : 1 ≤ n) :
    TreeSolution g (rescueValue g) := by
  have h := rescueValue_mark g hn
  unfold rescueValue at h ⊢
  obtain ⟨u, hu⟩ := pickTree_hit h
  rw [hu] at h ⊢
  obtain ⟨v, hv⟩ := pickTree_hit h
  rw [hv] at h ⊢
  exact trialTree_solution _ _ h

theorem Builds.rescueProgram {I : Type} {s N : I → ℕ} {x : I → DataTree}
    (htrial : SolvesTrial) (g : (i : I) → Game (N i))
    (hb : Modest s (fun i => 2 ^ N i))
    (hg : Builds s x (fun i => gameTree (g i))) :
    Builds s x (fun i => rescueValue (g i)) := by
  have hcount := hg.dimension.powerCounter hb
  unfold rescueValue
  apply Builds.pick hcount
  intro J r w u hctx hu
  have hg₁ := hg.extend r hctx
  apply Builds.pick (hcount.extend r hctx)
  intro U t y v hctx' hv
  have hg₂ := hg₁.extend t hctx'
  have hu' := hu.extend t hctx'
  have hf := hg₂.dimension.maskProgram (fun j => u (t j)) v hu' hv
  exact Builds.trialProgram htrial (fun j => g (r (t j)))
    (fun j => maskChoice (n := N (r (t j))) (u (t j)) (v j))
    ((hb.pull r).pull t) hg₂ hf

/-- A uniform implementation of the single-selection integer system
 suffices for the complete exponential fallback. This statement includes
 generation of the masks and the final rational output. -/
theorem rescue_of_trials (htrial : SolvesTrial) :
    ∃ (rescue : Code) (e : ℕ), RescueSpec rescue e := by
  let s : GameInstance → ℕ := fun i => 2 ^ i.size
  have hs : Modest s GameInstance.size := by
    apply (Modest.self s).mono
    intro i
    exact (show i.size < 2 ^ i.size from Nat.lt_two_pow_self).le
  have hg := game_input_builds.change_scale hs
  have h := Builds.rescueProgram htrial (fun i : GameInstance => i.game)
    (Modest.self s) hg
  obtain ⟨p, e, hp⟩ := h.uniform
  refine ⟨p, e, ?_⟩
  intro n hn g _
  exact ⟨rescueValue g, hp ⟨n, hn, g⟩, rescueValue_solution g hn⟩

end

end FE214.BitMachine



namespace FE214.BitMachine

noncomputable section

open scoped Classical

/-! Addressing both halves of an action vector. The side is a Boolean
and the position within the side is a unary counter. -/

variable {n : ℕ}

def actionTree (j : Action n) : DataTree :=
  .node (boolTree j.1) (countTree j.2.val)

theorem boolTree_mark (b : Bool) : (boolTree b).mark = b := by
  cases b <;> rfl

def AtActions {I : Type} (s N : I → ℕ) (x : I → DataTree)
    (f : (i : I) → Action (N i) → DataTree) : Prop :=
  ∀ (J : Type) (r : J → I) (w : J → DataTree)
    (j : (u : J) → Action (N (r u))),
    Builds (fun u => s (r u)) w (fun u => x (r u)) →
    Builds (fun u => s (r u)) w (fun u => actionTree (j u)) →
    Builds (fun u => s (r u)) w (fun u => f (r u) (j u))

section ActionPrograms

variable {I : Type} {s N : I → ℕ} {x : I → DataTree}
  {f : (i : I) → Action (N i) → DataTree}

theorem Builds.actionSide {a : (i : I) → Action (N i)}
    (ha : Builds s x (fun i => actionTree (a i))) :
    Builds s x (fun i => boolTree (a i).1) := by
  unfold actionTree at ha
  exact ha.projections.1

theorem Builds.actionIndex {a : (i : I) → Action (N i)}
    (ha : Builds s x (fun i => actionTree (a i))) :
    Builds s x (fun i => countTree (a i).2.val) := by
  unfold actionTree at ha
  exact ha.projections.2

theorem Builds.actionLookup (hv : Builds s x (fun i => actionVector (f i)))
    (a : (i : I) → Action (N i))
    (ha : Builds s x (fun i => actionTree (a i))) :
    Builds s x (fun i => f i (a i)) := by
  unfold actionVector at hv
  have hl := hv.projections.1.vectorEntry (fun i => (a i).2) ha.actionIndex
  have hr := hv.projections.2.vectorEntry (fun i => (a i).2) ha.actionIndex
  apply (ha.actionSide.ifMark hr hl).retarget
  intro i
  rw [boolTree_mark]
  rcases a i with ⟨b, j⟩
  cases b <;> rfl

theorem Builds.actions (hn : Builds s x (fun i => countTree (N i)))
    (hf : AtActions s N x f) : Builds s x (fun i => actionVector (f i)) := by
  have hside (b : Bool) : Builds s x (fun i => vectorTree
      (fun j : Fin (N i) => f i (b, j))) := by
    apply Builds.vector hn
    intro J r w j hctx hj
    have ha : Builds (fun u => s (r u)) w
        (fun u => actionTree (b, j u)) :=
      (Builds.constant hj.1 (boolTree b)).pair hj
    exact hf J r w (fun u => (b, j u)) hctx ha
  exact (hside false).pair (hside true)

theorem Checks.actionEq (a b : (i : I) → Action (N i))
    (ha : Builds s x (fun i => actionTree (a i)))
    (hb : Builds s x (fun i => actionTree (b i))) :
    Checks s x (fun i => a i = b i) := by
  have hs := (Checks.boolValue ha.actionSide true).same
    (Checks.boolValue hb.actionSide true)
  have hi := Checks.finEq (fun i => (a i).2) (fun i => (b i).2)
    ha.actionIndex hb.actionIndex
  have he (u v : Bool) : (u = true ↔ v = true) ↔ u = v := by
    cases u <;> cases v <;> decide
  apply (hs.both hi).equiv
  intro i
  rw [he]
  exact ⟨fun h => Prod.ext h.1 h.2,
    fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

theorem Checks.allActions (hn : Builds s x (fun i => countTree (N i)))
    (P : (i : I) → Action (N i) → Prop)
    (hf : AtActions s N x (fun i j => truthTree (P i j))) :
    Checks s x (fun i => ∀ j, P i j) := by
  have hside (b : Bool) : Checks s x (fun i => ∀ j : Fin (N i), P i (b, j)) := by
    refine Checks.allFin hn (fun i j => P i (b, j)) ?_
    intro J r w j hctx hj
    exact hf J r w (fun u => (b, j u)) hctx
      ((Builds.constant hj.1 (boolTree b)).pair hj)
  apply ((hside false).both (hside true)).equiv
  intro i
  constructor
  · rintro ⟨hl, hr⟩ ⟨b, j⟩
    cases b with
    | false => exact hl j
    | true => exact hr j
  · intro h
    exact ⟨fun j => h (false, j), fun j => h (true, j)⟩

theorem BinWord.sumActions {m : I → ℕ}
    (hm : Builds s x (fun i => countTree (m i)))
    (hn : Builds s x (fun i => countTree (N i)))
    (v : (i : I) → Action (N i) → ℤ)
    (hf : AtActions s N x (fun i j => lowBits (m i) (v i j))) :
    BinWord s x m (fun i => ∑ j, v i j) := by
  have hside (b : Bool) : BinWord s x m
      (fun i => ∑ j : Fin (N i), v i (b, j)) := by
    refine BinWord.sumFin hm hn (fun i j => v i (b, j)) ?_
    intro J r w j hctx hj
    exact hf J r w (fun u => (b, j u)) hctx
      ((Builds.constant hj.1 (boolTree b)).pair hj)
  apply ((hside true).add (hside false)).congr
  intro i
  rw [Fintype.sum_prod_type, Fintype.sum_bool]

end ActionPrograms

/-! A leftmost successful search agrees with the pivot search used by
integer elimination. A successful value is wrapped in a node so that even
a leaf-valued result can be distinguished from failure. -/

theorem foldTrees_tail {m : ℕ} (op : DataTree → DataTree → DataTree)
    (v : Fin (m + 1) → DataTree) (k : ℕ) (hk : k ≤ m) :
    foldTrees op v k = foldTrees op (fun j : Fin m => v j.succ) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h₁ : k < m := hk
    have h₂ : k < m + 1 := by omega
    have he : reverseIndex k h₂ = (reverseIndex k h₁).succ := by
      apply Fin.ext
      change m + 1 - (k + 1) = m - (k + 1) + 1
      omega
    simp only [foldTrees, dif_pos h₁, dif_pos h₂, he, ih h₁.le]

theorem pickTree_cons {m : ℕ} (v : Fin (m + 1) → DataTree) :
    pickTree v = preferTree (v 0) (pickTree (fun j : Fin m => v j.succ)) := by
  have h : m < m + 1 := Nat.lt_succ_self _
  have he : reverseIndex m h = 0 := by
    apply Fin.ext
    change m + 1 - (m + 1) = 0
    omega
  unfold pickTree
  rw [foldTrees, dif_pos h, he, foldTrees_tail preferTree v m le_rfl]

def wrapFirst {α : Type} (v : α → DataTree) : Option α → DataTree
  | none => .leaf
  | some j => .node .leaf (v j)

def offerFirst {α : Type} (P : α → Prop) [DecidablePred P]
    (v : α → DataTree) (j : α) : DataTree :=
  if P j then .node .leaf (v j) else .leaf

theorem pickTree_first {α : Type} (P : α → Prop) [DecidablePred P]
    (v : α → DataTree) (m : ℕ) (u : Fin m → α) :
    pickTree (fun j => offerFirst P v (u j)) =
      wrapFirst v (firstSatisfying P (List.ofFn u)) := by
  induction m with
  | zero => simp [pickTree, foldTrees, firstSatisfying, wrapFirst]
  | succ m ih =>
    rw [pickTree_cons, List.ofFn_succ, firstSatisfying, ih (fun j => u j.succ)]
    by_cases h : P (u 0) <;> simp [offerFirst, h, preferTree, DataTree.mark, wrapFirst]

theorem wrapFirst_append {α : Type} (P : α → Prop) [DecidablePred P]
    (v : α → DataTree) (xs ys : List α) :
    preferTree (wrapFirst v (firstSatisfying P xs))
      (wrapFirst v (firstSatisfying P ys)) =
      wrapFirst v (firstSatisfying P (xs ++ ys)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, firstSatisfying, firstSatisfying]
    by_cases h : P a
    · simp [h, wrapFirst, preferTree, DataTree.mark]
    · simpa only [if_neg h] using ih

def pickAction (v : Action n → DataTree) : DataTree :=
  preferTree (pickTree (fun i : Fin n => v (false, i)))
    (pickTree (fun i : Fin n => v (true, i)))

theorem pickAction_first (P : Action n → Prop) [DecidablePred P]
    (v : Action n → DataTree) :
    pickAction (offerFirst P v) = wrapFirst v (firstSatisfying P (actionList n)) := by
  unfold pickAction actionList
  rw [pickTree_first P v n (fun i => (false, i)),
    pickTree_first P v n (fun i => (true, i)), wrapFirst_append]

def resolveChoice {α β : Type} (o : Option α) (d : β) (v : α → β) : β :=
  match o with
  | none => d
  | some j => v j

section PivotSearch

variable {I : Type} {s N : I → ℕ} {x : I → DataTree}

theorem Builds.pickActionProgram (hn : Builds s x (fun i => countTree (N i)))
    {v : (i : I) → Action (N i) → DataTree} (hv : AtActions s N x v) :
    Builds s x (fun i => pickAction (v i)) := by
  have hside (b : Bool) : Builds s x (fun i => pickTree
      (fun j : Fin (N i) => v i (b, j))) := by
    apply Builds.pick hn
    intro J r w j hctx hj
    exact hv J r w (fun u => (b, j u)) hctx
      ((Builds.constant hj.1 (boolTree b)).pair hj)
  exact (hside false).ifMark (hside false) (hside true)

/-- Run the selected operation at the first nonzero pivot. The default
is used when the row contains no nonzero entry. -/
theorem Builds.firstActionMap {Y : I → Type}
    (encode : (i : I) → Y i → DataTree)
    (P : (i : I) → Action (N i) → Prop) [∀ i, DecidablePred (P i)]
    (d : (i : I) → Y i) (v : (i : I) → Action (N i) → Y i)
    (hn : Builds s x (fun i => countTree (N i)))
    (ht : AtActions s N x (fun i j => truthTree (P i j)))
    (hd : Builds s x (fun i => encode i (d i)))
    (hv : AtActions s N x (fun i j => encode i (v i j))) :
    Builds s x (fun i => encode i
      (resolveChoice (firstSatisfying (P i) (actionList (N i))) (d i) (v i))) := by
  let f : (i : I) → Action (N i) → DataTree := fun i j => encode i (v i j)
  have ho : AtActions s N x (fun i => offerFirst (P i) (f i)) := by
    intro J r w j hctx hj
    have hc : Checks (fun u => s (r u)) w (fun u => P (r u) (j u)) :=
      ht J r w j hctx hj
    have hleaf := Builds.constant hctx.1 .leaf
    exact hc.select (hleaf.pair (hv J r w j hctx hj)) hleaf
  have hp := Builds.pickActionProgram hn ho
  apply (hp.ifMark hp.parts.2 hd).retarget
  intro i
  rw [pickAction_first]
  cases firstSatisfying (P i) (actionList (N i)) <;> rfl

end PivotSearch

/-! A forward pass through the selected integer system. The row order
is fixed. Replaying a prefix of the pass permits back substitution with
no unbounded stack of matrix values. -/

structure Augmented (n : ℕ) where
  mat : Action n → Action n → ℤ
  rhs : Action n → ℤ

def initialSystem (g : Game n) (f : Action n → Bool) : Augmented n :=
  ⟨pickedZ g f, fun _ => 1⟩

def Augmented.cleared (S : Augmented n) (i j : Action n) : Augmented n :=
  ⟨clearMatrixZ S.mat i j, clearColumnZ S.mat i j S.rhs⟩

def Augmented.pivot (S : Augmented n) (i : Action n) : Option (Action n) :=
  firstSatisfying (fun j => S.mat i j ≠ 0) (actionList n)

def Augmented.forward (S : Augmented n) (i : Action n) : Augmented n :=
  resolveChoice (S.pivot i) S (S.cleared i)

def Augmented.backward (S : Augmented n) (i : Action n) (z : ZAnswer (Action n)) :
    ZAnswer (Action n) :=
  resolveChoice (S.pivot i) z (fun j => restoreZ (S.mat i) (S.rhs i) j z)

def Augmented.answer (S : Augmented n) (rows : List (Action n)) : ZAnswer (Action n) :=
  eliminateZ (actionList n) rows S.mat S.rhs

def Augmented.safe (S : Augmented n) (rows : List (Action n)) : Prop :=
  TablesFit (actionList n) ((2 : ℤ) ^ workBits n) rows S.mat S.rhs

theorem Augmented.answer_cons (S : Augmented n) (i : Action n)
    (rows : List (Action n)) :
    S.answer (i :: rows) = S.backward i ((S.forward i).answer rows) := by
  unfold Augmented.answer Augmented.backward Augmented.forward Augmented.pivot
  rw [eliminateZ]
  cases firstSatisfying (fun j => S.mat i j ≠ 0) (actionList n) <;> rfl

theorem Augmented.safe_tail {S : Augmented n} {i : Action n} {rows : List (Action n)}
    (h : S.safe (i :: rows)) : (S.forward i).safe rows := by
  unfold Augmented.safe at h ⊢
  rw [TablesFit] at h
  have ht := h.2.2
  unfold Augmented.forward Augmented.pivot
  cases he : firstSatisfying (fun j => S.mat i j ≠ 0) (actionList n) with
  | none =>
    rw [he] at ht
    exact ht
  | some j =>
    rw [he] at ht
    exact ht

theorem Augmented.safe_input {S : Augmented n} {rows : List (Action n)}
    (h : S.safe rows) : SystemFits ((2 : ℤ) ^ workBits n) S.mat S.rhs :=
  TablesFit.input h

theorem initialSystem_safe (g : Game n) (f : Action n → Bool) :
    (initialSystem g f).safe (actionList n) := (solveSelectionZ_tables g f).2

theorem list_cut_step {α : Type} (xs : List α) (k : ℕ) (h : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]] ∧
    xs.drop k = xs[k] :: xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => simp at h
  | cons a xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h' : k < xs.length := Nat.lt_of_succ_lt_succ h
      obtain ⟨ht, hd⟩ := ih k h'
      constructor
      · simpa only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
          using congrArg (List.cons a) ht
      · simpa only [List.drop_succ_cons, List.getElem_cons_succ] using hd

def rowIndex (n k : ℕ) (hk : k < n + n) : Action n :=
  (actionList n)[k]'(by rw [actionList_length]; exact hk)

theorem actionList_cut (n k : ℕ) (hk : k < n + n) :
    (actionList n).take (k + 1) = (actionList n).take k ++ [rowIndex n k hk] ∧
    (actionList n).drop k = rowIndex n k hk :: (actionList n).drop (k + 1) :=
  list_cut_step (actionList n) k (by rw [actionList_length]; exact hk)

theorem rowIndex_tree (n k : ℕ) (hk : k < n + n) :
    actionTree (rowIndex n k hk) =
      if k < n then .node (boolTree false) (countTree k)
      else .node (boolTree true) (countTree (k - n)) := by
  have hfull : k < (List.ofFn (fun i : Fin n => (false, i)) ++
      List.ofFn (fun i : Fin n => (true, i))).length := by
    simpa only [List.length_append, List.length_ofFn] using hk
  have he : rowIndex n k hk =
      (List.ofFn (fun i : Fin n => (false, i)) ++
        List.ofFn (fun i : Fin n => (true, i)))[k]'hfull := rfl
  rw [he]
  by_cases h : k < n
  · have hlen : k < (List.ofFn (fun i : Fin n => (false, i))).length := by
      simpa using h
    rw [List.getElem_append_left hlen, List.getElem_ofFn, if_pos h] <;> rfl
  · have hlen : (List.ofFn (fun i : Fin n => (false, i))).length ≤ k := by
      simpa using le_of_not_gt h
    rw [List.getElem_append_right hlen, List.getElem_ofFn, if_neg h] <;>
      simp [actionTree]

def frontSystem (S : Augmented n) (k : ℕ) : Augmented n :=
  ((actionList n).take k).foldl Augmented.forward S

def remainingAnswer (S : Augmented n) (k : ℕ) : ZAnswer (Action n) :=
  (frontSystem S k).answer ((actionList n).drop k)

theorem frontSystem_zero (S : Augmented n) : frontSystem S 0 = S := by
  simp [frontSystem]

theorem frontSystem_succ (S : Augmented n) (k : ℕ) (hk : k < n + n) :
    frontSystem S (k + 1) = (frontSystem S k).forward (rowIndex n k hk) := by
  unfold frontSystem
  rw [(actionList_cut n k hk).1, List.foldl_append]
  rfl

theorem frontSystem_safe {S : Augmented n} (h : S.safe (actionList n))
    (k : ℕ) (hk : k ≤ n + n) :
    (frontSystem S k).safe ((actionList n).drop k) := by
  induction k with
  | zero => simpa only [frontSystem_zero, List.drop_zero] using h
  | succ k ih =>
    have hlt : k < n + n := hk
    have ht := ih hlt.le
    rw [(actionList_cut n k hlt).2] at ht
    rw [frontSystem_succ S k hlt]
    exact Augmented.safe_tail ht

theorem remainingAnswer_step (S : Augmented n) (k : ℕ) (hk : k < n + n) :
    remainingAnswer S k = (frontSystem S k).backward (rowIndex n k hk)
      (remainingAnswer S (k + 1)) := by
  unfold remainingAnswer
  rw [(actionList_cut n k hk).2, frontSystem_succ S k hk]
  exact Augmented.answer_cons _ _ _

theorem remainingAnswer_last (S : Augmented n) :
    remainingAnswer S (n + n) = zeroAnswer (Action n) := by
  have he : (actionList n).drop (n + n) = [] := by
    rw [← actionList_length n, List.drop_length]
  rw [remainingAnswer, he]
  rfl

theorem remainingAnswer_initial (g : Game n) (f : Action n → Bool) :
    remainingAnswer (initialSystem g f) 0 = solveSelectionZ g f := by
  rw [remainingAnswer, frontSystem_zero, List.drop_zero]
  rfl

/-! Fixed-width arrays. Their size bound is independent of the values of
all entries, including discarded intermediate values. -/

def wordVector (v : Action n → ℤ) : DataTree :=
  actionVector (fun j => lowBits (precision n + 1) (v j))

def systemTree (S : Augmented n) : DataTree :=
  .node (actionVector (fun i => wordVector (S.mat i))) (wordVector S.rhs)

def answerTree (z : ZAnswer (Action n)) : DataTree :=
  .node (wordVector z.num) (lowBits (precision n + 1) z.den)

def arrayCap (n b : ℕ) : ℕ :=
  (n * (b + 1) + 1) + (n * (b + 1) + 1) + 1

def wordCap (n : ℕ) : ℕ := 4 * (precision n + 1) + 1

def systemCap (n : ℕ) : ℕ :=
  arrayCap n (arrayCap n (wordCap n)) + arrayCap n (wordCap n) + 1

def answerCap (n : ℕ) : ℕ := arrayCap n (wordCap n) + wordCap n + 1

theorem vectorTree_bound {b : ℕ} (v : Fin n → DataTree)
    (h : ∀ i, (v i).bits.length ≤ b) :
    (vectorTree v).bits.length ≤ n * (b + 1) + 1 :=
  foldTrees_length DataTree.node (fun u w => by simp [DataTree.bits]) v h n le_rfl

theorem actionVector_bound {b : ℕ} (v : Action n → DataTree)
    (h : ∀ i, (v i).bits.length ≤ b) :
    (actionVector v).bits.length ≤ arrayCap n b := by
  rw [actionVector, DataTree.bits, List.length_cons, List.length_append]
  exact Nat.add_le_add (Nat.add_le_add
    (vectorTree_bound _ (fun j => h (false, j)))
    (vectorTree_bound _ (fun j => h (true, j)))) le_rfl

theorem wordVector_bound (v : Action n → ℤ) :
    (wordVector v).bits.length ≤ arrayCap n (wordCap n) :=
  actionVector_bound _ (fun j => lowBits_length _ _)

theorem systemTree_bound (S : Augmented n) :
    (systemTree S).bits.length ≤ systemCap n := by
  rw [systemTree, DataTree.bits, List.length_cons, List.length_append]
  exact Nat.add_le_add (Nat.add_le_add
    (actionVector_bound _ (fun i => wordVector_bound (S.mat i)))
    (wordVector_bound S.rhs)) le_rfl

theorem answerTree_bound (z : ZAnswer (Action n)) :
    (answerTree z).bits.length ≤ answerCap n := by
  rw [answerTree, DataTree.bits, List.length_cons, List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (wordVector_bound z.num)
    (lowBits_length _ _)) le_rfl

section ArrayPrograms

variable {I J : Type} {s N : I → ℕ} {x : I → DataTree}

structure Sizes (s N : I → ℕ) (x : I → DataTree) : Prop where
  dim : Builds s x (fun i => countTree (N i))
  width : Builds s x (fun i => countTree (precision (N i) + 1))

theorem Sizes.extend (h : Sizes s N x) (r : J → I) {w : J → DataTree}
    (hctx : Builds (fun j => s (r j)) w (fun j => x (r j))) :
    Sizes (fun j => s (r j)) (fun j => N (r j)) w :=
  ⟨h.dim.extend r hctx, h.width.extend r hctx⟩

theorem Modest.array {b : I → ℕ} (hn : Modest s N) (hb : Modest s b) :
    Modest s (fun i => arrayCap (N i) (b i)) := by
  have h := (hn.mul (hb.add (Modest.const s 1))).add (Modest.const s 1)
  exact (h.add h).add (Modest.const s 1)

theorem Sizes.wordBound (h : Sizes s N x) : Modest s (fun i => wordCap (N i)) :=
  ((Modest.const s 4).mul h.width.counter).add (Modest.const s 1)

theorem Sizes.systemBound (h : Sizes s N x) : Modest s (fun i => systemCap (N i)) := by
  have hv := h.dim.counter.array h.wordBound
  exact ((h.dim.counter.array hv).add hv).add (Modest.const s 1)

theorem Sizes.answerBound (h : Sizes s N x) : Modest s (fun i => answerCap (N i)) :=
  ((h.dim.counter.array h.wordBound).add h.wordBound).add (Modest.const s 1)

theorem Sizes.rowProgram (h : Sizes s N x) {k : I → ℕ}
    (hk : Builds s x (fun i => countTree (k i))) (hlt : ∀ i, k i < N i + N i) :
    Builds s x (fun i => actionTree (rowIndex (N i) (k i) (hlt i))) := by
  have htest := Checks.unaryLt hk h.dim
  have hl := (Builds.constant hk.1 (boolTree false)).pair hk
  have hr := (Builds.constant hk.1 (boolTree true)).pair (hk.unarySub h.dim)
  exact (htest.select hl hr).retarget (fun i => (rowIndex_tree _ _ _).symm)

theorem Builds.wordAt {v : (i : I) → Action (N i) → ℤ}
    (h : Builds s x (fun i => wordVector (v i))) (p : Sizes s N x)
    (a : (i : I) → Action (N i)) (ha : Builds s x (fun i => actionTree (a i))) :
    BinWord s x (fun i => precision (N i) + 1) (fun i => v i (a i)) := by
  unfold wordVector at h
  exact ⟨p.width, h.actionLookup a ha⟩

theorem Builds.choiceAt {f : (i : I) → Action (N i) → Bool}
    (h : Builds s x (fun i => choiceTree (f i)))
    (a : (i : I) → Action (N i)) (ha : Builds s x (fun i => actionTree (a i))) :
    Builds s x (fun i => boolTree (f i (a i))) := by
  unfold choiceTree at h
  exact h.actionLookup a ha

theorem Builds.matrixWord {S : (i : I) → Augmented (N i)}
    (h : Builds s x (fun i => systemTree (S i))) (p : Sizes s N x)
    (a b : (i : I) → Action (N i))
    (ha : Builds s x (fun i => actionTree (a i)))
    (hb : Builds s x (fun i => actionTree (b i))) :
    BinWord s x (fun i => precision (N i) + 1)
      (fun i => (S i).mat (a i) (b i)) := by
  unfold systemTree at h
  exact (h.projections.1.actionLookup a ha).wordAt p b hb

theorem Builds.rhsWord {S : (i : I) → Augmented (N i)}
    (h : Builds s x (fun i => systemTree (S i))) (p : Sizes s N x)
    (a : (i : I) → Action (N i)) (ha : Builds s x (fun i => actionTree (a i))) :
    BinWord s x (fun i => precision (N i) + 1) (fun i => (S i).rhs (a i)) := by
  unfold systemTree at h
  exact h.projections.2.wordAt p a ha

theorem Builds.numWord {z : (i : I) → ZAnswer (Action (N i))}
    (h : Builds s x (fun i => answerTree (z i))) (p : Sizes s N x)
    (a : (i : I) → Action (N i)) (ha : Builds s x (fun i => actionTree (a i))) :
    BinWord s x (fun i => precision (N i) + 1) (fun i => (z i).num (a i)) := by
  unfold answerTree at h
  exact h.projections.1.wordAt p a ha

theorem Builds.denWord {z : (i : I) → ZAnswer (Action (N i))}
    (h : Builds s x (fun i => answerTree (z i))) (p : Sizes s N x) :
    BinWord s x (fun i => precision (N i) + 1) (fun i => (z i).den) := by
  unfold answerTree at h
  exact ⟨p.width, h.projections.2⟩

/-! Constructing the selected matrix uses only the two input labels,
the selected-column bit and action comparisons. -/

theorem Builds.initialWord (p : Sizes s N x)
    (g : (i : I) → Game (N i)) (f : (i : I) → Action (N i) → Bool)
    (hg : Builds s x (fun i => gameTree (g i)))
    (hf : Builds s x (fun i => choiceTree (f i)))
    (a b : (i : I) → Action (N i))
    (ha : Builds s x (fun i => actionTree (a i)))
    (hb : Builds s x (fun i => actionTree (b i))) :
    BinWord s x (fun i => precision (N i) + 1)
      (fun i => pickedZ (g i) (f i) (a i) (b i)) := by
  have hz := BinWord.zero p.width
  have ho := BinWord.one p.width
  have ht : BinWord s x (fun i => precision (N i) + 1) (fun _ => 2) :=
    (ho.add ho).congr (fun _ => by norm_num)
  have hsel := Checks.boolValue (hf.choiceAt b hb) true
  have hu := Checks.boolValue ha.actionSide true
  have hj := Checks.boolValue hb.actionSide true
  have heq := Checks.actionEq b a hb ha
  have hr := hg.cell (fun i => (a i).2) (fun i => (b i).2) ha.actionIndex hb.actionIndex
  have hc := hg.cell (fun i => (b i).2) (fun i => (a i).2) hb.actionIndex ha.actionIndex
  unfold labelTree at hr hc
  have hrow := BinWord.select (Checks.boolValue hr.projections.1 true) ht ho
  have hcol := BinWord.select (Checks.boolValue hc.projections.2 true) ht ho
  have hpay := BinWord.select hu (BinWord.select hj hz hcol) (BinWord.select hj hrow hz)
  exact BinWord.select hsel hpay (BinWord.select heq ho hz)

theorem Builds.initialProgram (p : Sizes s N x)
    (g : (i : I) → Game (N i)) (f : (i : I) → Action (N i) → Bool)
    (hg : Builds s x (fun i => gameTree (g i)))
    (hf : Builds s x (fun i => choiceTree (f i))) :
    Builds s x (fun i => systemTree (initialSystem (g i) (f i))) := by
  have hm : Builds s x (fun i => actionVector
      (fun a => wordVector (pickedZ (g i) (f i) a))) := by
    apply Builds.actions p.dim
    intro J r w a hctx ha
    have p' := p.extend r hctx
    have hg' := hg.extend r hctx
    have hf' := hf.extend r hctx
    unfold wordVector
    apply Builds.actions p'.dim
    intro U t y b hctx' hb
    exact (Builds.initialWord (p'.extend t hctx')
      (fun u => g (r (t u))) (fun u => f (r (t u)))
      (hg'.extend t hctx') (hf'.extend t hctx')
      (fun u => a (t u)) b (ha.extend t hctx') hb).data
  have hr : Builds s x (fun i => wordVector (fun _ : Action (N i) => 1)) := by
    unfold wordVector
    apply Builds.actions p.dim
    intro J r w a hctx ha
    exact (BinWord.one (p.width.extend r hctx)).data
  exact hm.pair hr

/-! One elimination step, including the right-hand side. -/

theorem Builds.clearProgram (p : Sizes s N x)
    (S : (i : I) → Augmented (N i)) (a b : (i : I) → Action (N i))
    (hS : Builds s x (fun i => systemTree (S i)))
    (ha : Builds s x (fun i => actionTree (a i)))
    (hb : Builds s x (fun i => actionTree (b i))) :
    Builds s x (fun i => systemTree ((S i).cleared (a i) (b i))) := by
  have hp := hS.matrixWord p a b ha hb
  have hm : Builds s x (fun i => actionVector (fun k => wordVector
      (clearMatrixZ (S i).mat (a i) (b i) k))) := by
    apply Builds.actions p.dim
    intro J r w k hctx hk
    have p' := p.extend r hctx
    have hS' := hS.extend r hctx
    have hc := hS'.matrixWord p' k (fun j => b (r j)) hk (hb.extend r hctx)
    unfold wordVector
    apply Builds.actions p'.dim
    intro U t y l hctx' hl
    have p'' := p'.extend t hctx'
    have hS'' := hS'.extend t hctx'
    have hv := hS''.matrixWord p'' (fun u => k (t u)) l (hk.extend t hctx') hl
    have hu := hS''.matrixWord p'' (fun u => a (r (t u))) l
      ((ha.extend r hctx).extend t hctx') hl
    have hq := (hp.extend r hctx).extend t hctx'
    exact ((hq.mul hv).sub ((hc.extend t hctx').mul hu)).data
  have hr : Builds s x (fun i => wordVector
      (clearColumnZ (S i).mat (a i) (b i) (S i).rhs)) := by
    unfold wordVector
    apply Builds.actions p.dim
    intro J r w k hctx hk
    have p' := p.extend r hctx
    have hS' := hS.extend r hctx
    have hc := hS'.matrixWord p' k (fun j => b (r j)) hk (hb.extend r hctx)
    have hv := hS'.rhsWord p' k hk
    have hu := (hS.rhsWord p a ha).extend r hctx
    exact (((hp.extend r hctx).mul hv).sub (hc.mul hu)).data
  exact hm.pair hr

theorem Builds.pivotTests (p : Sizes s N x)
    (S : (i : I) → Augmented (N i)) (a : (i : I) → Action (N i))
    (hS : Builds s x (fun i => systemTree (S i)))
    (ha : Builds s x (fun i => actionTree (a i)))
    (hfit : ∀ i, SystemFits ((2 : ℤ) ^ workBits (N i)) (S i).mat (S i).rhs) :
    AtActions s N x (fun i j => truthTree ((S i).mat (a i) j ≠ 0)) := by
  intro J r w b hctx hb
  have hw := (hS.extend r hctx).matrixWord (p.extend r hctx)
    (fun j => a (r j)) b (ha.extend r hctx) hb
  have hbound (j : J) : |(S (r j)).mat (a (r j)) (b j)| <
      (2 : ℤ) ^ precision (N (r j)) := by
    have h := (hfit (r j)).1 (a (r j)) (b j)
    exact (h.trans (selection_arithmetic_room _).height_le).trans_lt
      (integerLimit_strict _)
  exact (hw.zeroTest hbound).neg.program

theorem Builds.forwardProgram (p : Sizes s N x)
    (S : (i : I) → Augmented (N i)) (a : (i : I) → Action (N i))
    (hS : Builds s x (fun i => systemTree (S i)))
    (ha : Builds s x (fun i => actionTree (a i)))
    (hfit : ∀ i, SystemFits ((2 : ℤ) ^ workBits (N i)) (S i).mat (S i).rhs) :
    Builds s x (fun i => systemTree ((S i).forward (a i))) := by
  refine Builds.firstActionMap (Y := fun i => Augmented (N i))
    (fun _ => systemTree) (fun i j => (S i).mat (a i) j ≠ 0)
    S (fun i => (S i).cleared (a i)) p.dim
    (Builds.pivotTests p S a hS ha hfit) hS ?_
  intro J r w b hctx hb
  exact Builds.clearProgram (p.extend r hctx) (fun j => S (r j))
    (fun j => a (r j)) b (hS.extend r hctx) (ha.extend r hctx) hb

/-! Back substitution computes each dot product by a finite sum of
products of words. All intermediate arithmetic retains the same width. -/

theorem Builds.dotProgram (p : Sizes s N x)
    (S : (i : I) → Augmented (N i)) (a : (i : I) → Action (N i))
    (z : (i : I) → ZAnswer (Action (N i)))
    (hS : Builds s x (fun i => systemTree (S i)))
    (ha : Builds s x (fun i => actionTree (a i)))
    (hz : Builds s x (fun i => answerTree (z i))) :
    BinWord s x (fun i => precision (N i) + 1)
      (fun i => ∑ j, (S i).mat (a i) j * (z i).num j) := by
  refine BinWord.sumActions p.width p.dim
    (fun i j => (S i).mat (a i) j * (z i).num j) ?_
  intro J r w j hctx hj
  have p' := p.extend r hctx
  have hm := (hS.extend r hctx).matrixWord p' (fun u => a (r u)) j
    (ha.extend r hctx) hj
  have hv := (hz.extend r hctx).numWord p' j hj
  exact (hm.mul hv).data

theorem Builds.restoreProgram (p : Sizes s N x)
    (S : (i : I) → Augmented (N i)) (a b : (i : I) → Action (N i))
    (z : (i : I) → ZAnswer (Action (N i)))
    (hS : Builds s x (fun i => systemTree (S i)))
    (ha : Builds s x (fun i => actionTree (a i)))
    (hb : Builds s x (fun i => actionTree (b i)))
    (hz : Builds s x (fun i => answerTree (z i))) :
    Builds s x (fun i => answerTree
      (restoreZ ((S i).mat (a i)) ((S i).rhs (a i)) (b i) (z i))) := by
  have hp := hS.matrixWord p a b ha hb
  have hd := hz.denWord p
  have hr := hS.rhsWord p a ha
  have hdot := Builds.dotProgram p S a z hS ha hz
  have ht : BinWord s x (fun i => precision (N i) + 1)
      (fun i => residualZ ((S i).mat (a i)) ((S i).rhs (a i)) (z i)) :=
    (hr.mul hd).sub hdot
  have hnums : Builds s x (fun i => wordVector
      (restoreZ ((S i).mat (a i)) ((S i).rhs (a i)) (b i) (z i)).num) := by
    unfold wordVector
    apply Builds.actions p.dim
    intro J r w k hctx hk
    have p' := p.extend r hctx
    have hv := (hz.extend r hctx).numWord p' k hk
    have he := Checks.actionEq k (fun j => b (r j)) hk (hb.extend r hctx)
    have hdelta := BinWord.select he (ht.extend r hctx) (BinWord.zero p'.width)
    exact (((hp.extend r hctx).mul hv).add hdelta).data
  exact hnums.pair (hp.mul hd).data

theorem Builds.backwardProgram (p : Sizes s N x)
    (S : (i : I) → Augmented (N i)) (a : (i : I) → Action (N i))
    (z : (i : I) → ZAnswer (Action (N i)))
    (hS : Builds s x (fun i => systemTree (S i)))
    (ha : Builds s x (fun i => actionTree (a i)))
    (hz : Builds s x (fun i => answerTree (z i)))
    (hfit : ∀ i, SystemFits ((2 : ℤ) ^ workBits (N i)) (S i).mat (S i).rhs) :
    Builds s x (fun i => answerTree ((S i).backward (a i) (z i))) := by
  refine Builds.firstActionMap (Y := fun i => ZAnswer (Action (N i)))
    (fun _ => answerTree) (fun i j => (S i).mat (a i) j ≠ 0)
    z (fun i j => restoreZ ((S i).mat (a i)) ((S i).rhs (a i)) j (z i))
    p.dim (Builds.pivotTests p S a hS ha hfit) hz ?_
  intro J r w b hctx hb
  exact Builds.restoreProgram (p.extend r hctx) (fun j => S (r j))
    (fun j => a (r j)) b (fun j => z (r j)) (hS.extend r hctx)
    (ha.extend r hctx) hb (hz.extend r hctx)

theorem Builds.zeroAnswerProgram (p : Sizes s N x) :
    Builds s x (fun i => answerTree (zeroAnswer (Action (N i)))) := by
  have hv : Builds s x (fun i => wordVector (fun _ : Action (N i) => 0)) := by
    unfold wordVector
    apply Builds.actions p.dim
    intro J r w a hctx ha
    exact (BinWord.zero (p.width.extend r hctx)).data
  exact hv.pair (BinWord.one p.width).data

/-! The forward and backward loops. During the backward pass the
remaining counter is exactly the prefix length to replay. -/

theorem Builds.forwardPass (p : Sizes s N x)
    (S : (i : I) → Augmented (N i))
    (hS : Builds s x (fun i => systemTree (S i)))
    (hsafe : ∀ i, (S i).safe (actionList (N i)))
    {m : I → ℕ} (hm : Builds s x (fun i => countTree (m i)))
    (hle : ∀ i, m i ≤ N i + N i) :
    Builds s x (fun i => systemTree (frontSystem (S i) (m i))) := by
  have hz : Builds s x (fun i => systemTree (frontSystem (S i) 0)) :=
    hS.retarget (fun i => by rw [frontSystem_zero])
  refine Builds.accumulateUp hm (fun i k => systemTree (frontSystem (S i) k))
    hz p.systemBound (fun i k _ => systemTree_bound _) ?_
  intro J r w k hk hctx hcur hacc
  have ht (u : J) : k u < N (r u) + N (r u) := (hk u).trans_le (hle (r u))
  have p' := p.extend r hctx
  have ha := p'.rowProgram hcur ht
  let R : (u : J) → Augmented (N (r u)) := fun u => frontSystem (S (r u)) (k u)
  let a : (u : J) → Action (N (r u)) := fun u => rowIndex _ (k u) (ht u)
  have hfit (u : J) : SystemFits ((2 : ℤ) ^ workBits (N (r u)))
      (R u).mat (R u).rhs :=
    Augmented.safe_input (frontSystem_safe (hsafe (r u)) (k u) (ht u).le)
  apply (Builds.forwardProgram p' R a hacc ha hfit).retarget
  intro u
  rw [frontSystem_succ (S (r u)) (k u) (ht u)]

theorem Builds.backwardPass (p : Sizes s N x)
    (S : (i : I) → Augmented (N i))
    (hS : Builds s x (fun i => systemTree (S i)))
    (hsafe : ∀ i, (S i).safe (actionList (N i))) :
    Builds s x (fun i => answerTree (remainingAnswer (S i) 0)) := by
  let d : I → ℕ := fun i => N i + N i
  let acc : I → ℕ → DataTree := fun i k =>
    answerTree (remainingAnswer (S i) (d i - k))
  have hd : Builds s x (fun i => countTree (d i)) := p.dim.unaryAdd p.dim
  have hz : Builds s x (fun i => acc i 0) := by
    apply (Builds.zeroAnswerProgram p).retarget
    intro i
    dsimp only [acc, d, Nat.sub_zero]
    rw [remainingAnswer_last]
  have hloop : Builds s x (fun i => acc i (d i)) := by
    refine Builds.accumulate hd acc hz p.answerBound
      (fun i k _ => answerTree_bound _) ?_
    intro J r w k hk hctx hrem hacc
    let m : J → ℕ := fun u => d (r u) - (k u + 1)
    have ht (u : J) : m u < N (r u) + N (r u) := by
      have h := hk u
      change d (r u) - (k u + 1) < d (r u)
      omega
    have he (u : J) : d (r u) - k u = m u + 1 := by
      have h := hk u
      dsimp only [m]
      omega
    have p' := p.extend r hctx
    have hS' := hS.extend r hctx
    have hrows := p'.rowProgram (k := m) hrem ht
    have hfront := Builds.forwardPass p' (fun u => S (r u)) hS'
      (fun u => hsafe (r u)) (m := m) hrem (fun u => (ht u).le)
    let R : (u : J) → Augmented (N (r u)) := fun u => frontSystem (S (r u)) (m u)
    let a : (u : J) → Action (N (r u)) := fun u => rowIndex _ (m u) (ht u)
    let z : (u : J) → ZAnswer (Action (N (r u))) :=
      fun u => remainingAnswer (S (r u)) (m u + 1)
    have hz' : Builds (fun u => s (r u)) w (fun u => answerTree (z u)) := by
      apply hacc.retarget
      intro u
      dsimp only [acc, z]
      rw [he u]
    have hfit (u : J) : SystemFits ((2 : ℤ) ^ workBits (N (r u)))
        (R u).mat (R u).rhs :=
      Augmented.safe_input (frontSystem_safe (hsafe (r u)) (m u) (ht u).le)
    apply (Builds.backwardProgram p' R a z hfront hrows hz' hfit).retarget
    intro u
    exact congrArg answerTree (remainingAnswer_step (S (r u)) (m u) (ht u)).symm
  apply hloop.retarget
  intro i
  dsimp only [acc]
  rw [Nat.sub_self]

theorem Builds.solveProgram (p : Sizes s N x)
    (g : (i : I) → Game (N i)) (f : (i : I) → Action (N i) → Bool)
    (hg : Builds s x (fun i => gameTree (g i)))
    (hf : Builds s x (fun i => choiceTree (f i))) :
    Builds s x (fun i => answerTree (solveSelectionZ (g i) (f i))) := by
  have h := Builds.initialProgram p g f hg hf
  have hb := Builds.backwardPass p (fun i => initialSystem (g i) (f i)) h
    (fun i => initialSystem_safe (g i) (f i))
  exact hb.retarget (fun i => congrArg answerTree (remainingAnswer_initial _ _))

end ArrayPrograms

/-! Exact signed verification. Products are checked against the sign
position before interpreting their signs. A difference of a dot product
and its target fits by the separate residual bound. -/

theorem signed_product_bound {M : Action n → Action n → ℤ}
    {b : Action n → ℤ} {z : ZAnswer (Action n)}
    (hs : SystemFits ((2 : ℤ) ^ workBits n) M b)
    (hz : AnswerFits ((2 : ℤ) ^ workBits n) z) (i : Action n) :
    |z.num i * z.den| < (2 : ℤ) ^ precision n ∧
    |(∑ j, M i j * z.num j) - z.den| < (2 : ℤ) ^ precision n := by
  let H : ℤ := 2 ^ workBits n
  have r : ArithmeticRoom (actionList n).length H (integerLimit n) :=
    selection_arithmetic_room n
  have hd := dotStore_bound (actionList_sumOrder n) hs hz i
  have hH : H ≤ H * H := by nlinarith only [r.lower, sq_nonneg (H - 1)]
  constructor
  · exact ((int_product_bound (hz.2 i) hz.1).trans r.square_le).trans_lt
      (integerLimit_strict n)
  · apply lt_of_le_of_lt _ (integerLimit_strict n)
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have ht : |z.den| ≤ H * H := hz.1.trans hH
    have hroom := r.residual_room
    rw [add_mul, one_mul] at hroom
    exact (add_le_add hd ht).trans hroom

theorem passes_rows (g : Game n) (f : Action n → Bool) :
    ((∀ a, rowFlag (pickedZ g f) (solveSelectionZ g f) a = true) ∧
      ¬ ∀ a, f a = false) ↔ passes g f = true := by
  rw [passes_iff]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨fun he => hn (fun a => congrFun he a), ?_⟩
    intro a
    exact (rowFlag_iff g f a).mp (h a)
  · rintro ⟨hf, h⟩
    exact ⟨fun a => (rowFlag_iff g f a).mpr (h a), fun he => hf (funext he)⟩

section VerifyPrograms

variable {I : Type} {s N : I → ℕ} {x : I → DataTree}

theorem Checks.rowProgram (p : Sizes s N x)
    (S : (i : I) → Augmented (N i))
    (z : (i : I) → ZAnswer (Action (N i)))
    (hS : Builds s x (fun i => systemTree (S i)))
    (hz : Builds s x (fun i => answerTree (z i)))
    (hsfit : ∀ i, SystemFits ((2 : ℤ) ^ workBits (N i)) (S i).mat (S i).rhs)
    (hzfit : ∀ i, AnswerFits ((2 : ℤ) ^ workBits (N i)) (z i))
    (a : (i : I) → Action (N i)) (ha : Builds s x (fun i => actionTree (a i))) :
    Checks s x (fun i => rowFlag (S i).mat (z i) (a i) = true) := by
  have hd := hz.denWord p
  have hnum := hz.numWord p a ha
  have hdot := Builds.dotProgram p S a z hS ha hz
  have hb (i : I) := signed_product_bound (hsfit i) (hzfit i) (a i)
  have hpos := (hnum.mul hd).nonnegative (fun i => (hb i).1)
  have heq := hdot.equalTest hd (fun i => (hb i).2)
  apply (hpos.both heq).equiv
  intro i
  rw [rowFlag, decide_eq_true_eq]

theorem Checks.passProgram (p : Sizes s N x)
    (g : (i : I) → Game (N i)) (f : (i : I) → Action (N i) → Bool)
    (hf : Builds s x (fun i => choiceTree (f i)))
    (hS : Builds s x (fun i => systemTree (initialSystem (g i) (f i))))
    (hz : Builds s x (fun i => answerTree (solveSelectionZ (g i) (f i)))) :
    Checks s x (fun i => passes (g i) (f i) = true) := by
  have hr : Checks s x (fun i => ∀ a,
      rowFlag (pickedZ (g i) (f i)) (solveSelectionZ (g i) (f i)) a = true) := by
    refine Checks.allActions p.dim (fun i a =>
      rowFlag (pickedZ (g i) (f i)) (solveSelectionZ (g i) (f i)) a = true) ?_
    intro J r w a hctx ha
    exact (Checks.rowProgram (p.extend r hctx)
      (fun j => initialSystem (g (r j)) (f (r j)))
      (fun j => solveSelectionZ (g (r j)) (f (r j)))
      (hS.extend r hctx) (hz.extend r hctx)
      (fun j => Augmented.safe_input (initialSystem_safe (g (r j)) (f (r j))))
      (fun j => (solveSelectionZ_tables (g (r j)) (f (r j))).1) a ha).program
  have he : Checks s x (fun i => ∀ a, f i a = false) := by
    refine Checks.allActions p.dim (fun i a => f i a = false) ?_
    intro J r w a hctx ha
    exact (Checks.boolValue ((hf.extend r hctx).choiceAt a ha) false).program
  exact (hr.both he.neg).equiv (fun i => passes_rows (g i) (f i))

theorem Builds.extractTicketWords (p : Sizes s N x)
    (g : (i : I) → Game (N i)) (f : (i : I) → Action (N i) → Bool)
    (hf : Builds s x (fun i => choiceTree (f i)))
    (hz : Builds s x (fun i => answerTree (solveSelectionZ (g i) (f i)))) :
    Builds s x (fun i => ticketWords (selectionTickets (g i) (f i))) := by
  unfold ticketWords
  apply Builds.actions p.dim
  intro J r w a hctx ha
  have p' := p.extend r hctx
  have hc := Checks.boolValue ((hf.extend r hctx).choiceAt a ha) true
  have hv := (hz.extend r hctx).numWord p' a ha
  apply (BinWord.select hc hv (BinWord.zero p'.width)).data.retarget
  intro j
  rcases a j with ⟨b, u⟩
  cases b <;> rfl

end VerifyPrograms

/-- Construction of the bit program for one complementary selection.
The size scale may vary arbitrarily with the input family, provided it
polynomially bounds the unary counter for 2^n. -/
theorem solvesTrial_proof : SolvesTrial := by
  intro I s N x g f hb hg hf
  have hn := hg.dimension
  have p : Sizes s N x := ⟨hn, (hn.precisionCounter hb).unarySucc⟩
  have hS := Builds.initialProgram p g f hg hf
  have hz := Builds.solveProgram p g f hg hf
  exact ⟨Checks.passProgram p g f hf hS hz,
    Builds.extractTicketWords p g f hf hz⟩

theorem rescue_exists : ∃ (rescue : Code) (e : ℕ), RescueSpec rescue e :=
  rescue_of_trials solvesTrial_proof

/-! Passage from the budget to the number of transitions of the unique
terminating execution. The same program is used for all probabilities
and all positive game sizes. -/

def RunsExactly (p : Code) (T : (n : ℕ) → Game n → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ g : Game n,
    (∃ v : Bank, Exec p (inputState g) v (T n g) ∧ Printed g v) ∧
    ∀ v : Bank, ∀ k : ℕ, Exec p (inputState g) v k → Printed g v ∧ k = T n g

theorem exactRuntime_exists :
    ∃ (p : Code) (T : (n : ℕ) → Game n → ℕ) (d e : ℕ),
      RunsExactly p T ∧ ∀ n : ℕ, 1 ≤ n → ∀ g : Game n, T n g ≤ bitBudget d e n g := by
  obtain ⟨rescue, e, hr⟩ := rescue_exists
  obtain ⟨p, d, hp⟩ := assembled_of_rescue hr
  have hex (n : ℕ) (g : Game n) : ∃ k : ℕ, 1 ≤ n →
      (∃ v : Bank, Exec p (inputState g) v k ∧ Printed g v) ∧ k ≤ bitBudget d e n g := by
    by_cases hn : 1 ≤ n
    · obtain ⟨v, ⟨k, he, hk⟩, hv⟩ := hp n hn g
      exact ⟨k, fun _ => ⟨⟨v, he, hv⟩, hk⟩⟩
    · exact ⟨0, fun h => False.elim (hn h)⟩
  let T : (n : ℕ) → Game n → ℕ := fun n g => Classical.choose (hex n g)
  have ht (n : ℕ) (hn : 1 ≤ n) (g : Game n) :
      (∃ v : Bank, Exec p (inputState g) v (T n g) ∧ Printed g v) ∧
        T n g ≤ bitBudget d e n g := Classical.choose_spec (hex n g) hn
  refine ⟨p, T, d, e, ?_, fun n hn g => (ht n hn g).2⟩
  intro n hn g
  obtain ⟨v, he, hv⟩ := (ht n hn g).1
  refine ⟨⟨v, he, hv⟩, ?_⟩
  intro w k hw
  obtain ⟨h₁, h₂⟩ := hw.unique he
  rw [h₁]
  exact ⟨hv, h₂⟩

theorem bitBudget_worst (d e : ℕ) :
    ∃ D : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ g : Game n, bitBudget d e n g ≤ 2 ^ ((n + n) * D) := by
  let s : ℕ → ℕ := fun n => 2 ^ n
  have hn : Modest s (fun n => n) := by
    apply (Modest.self s).mono
    intro n
    exact (show n < 2 ^ n from Nat.lt_two_pow_self).le
  have hbase := (Modest.const s 512).mul (hn.mul hn)
  have hscreen := (Modest.const s 16).mul ((hn.add (Modest.const s 2)).pow d)
  have hrescue := ((Modest.self s).add (Modest.const s 2)).pow e
  obtain ⟨D, hD⟩ := (hbase.add hscreen).add hrescue
  refine ⟨D, ?_⟩
  intro n hn' g
  have ht : 2 ≤ (2 : ℕ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hn'
  have hp : s n + 2 ≤ 2 ^ (n + n) := by
    rw [pow_add]
    have h := Nat.mul_le_mul_left ((2 : ℕ) ^ n) ht
    dsimp only [s]
    omega
  have hb : bitBudget d e n g ≤ 512 * (n * n) + 16 * (n + 2) ^ d + (2 ^ n + 2) ^ e :=
    Nat.add_le_add (Nat.add_le_add le_rfl (onMissing_le _ _)) (onMissing_le _ _)
  rw [pow_mul]
  exact hb.trans ((hD n).trans (Nat.pow_le_pow_left hp D))

theorem actual_branch_bound {T : (n : ℕ) → Game n → ℕ} {d e : ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → ∀ g : Game n, T n g ≤ bitBudget d e n g) :
    BranchCostBound T 1024 (16 * (3 : ℝ) ^ d) (2 * (e : ℝ)) d := by
  obtain ⟨ha, hc, ht⟩ := bitBudget_branch d e
  refine ⟨ha, hc, ?_⟩
  intro n hn g
  have hcast : (T n g : ℝ) ≤ (bitBudget d e n g : ℝ) := by
    exact_mod_cast h n hn g
  exact hcast.trans (ht n hn g)

end

end FE214.BitMachine

open FE214 FE214.BitMachine Filter
open scoped Topology

/-- FE-214. Complete information after the draw, independent Bernoulli
payoff entries, exact rational best replies, and one deterministic
finite-control bit program. The actual runtime is bounded on every
input and has a uniform expected bound on each fixed positive band.
The last clause specializes to the pilot with a sequence-dependent
onset. Pointwise termination implies almost sure termination. -/
theorem resolution :
    ∃ (program : Code) (T : (n : ℕ) → Game n → ℕ) (C : ℝ) (D : ℕ),
      0 < C ∧ RunsExactly program T ∧
      (∀ n : ℕ, 1 ≤ n → ∀ g : Game n, T n g ≤ 2 ^ ((n + n) * D)) ∧
      (∀ α β : ℝ, 0 < α → α ≤ β →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ, InBand α β n p →
          expected p (fun g : Game n => (T n g : ℝ)) ≤ C * scanScale n) ∧
      (∀ (p : ℕ → ℝ) (c : ℝ), Real.exp (-52) / 256 < c → c < 977 / 1000 →
        (∀ n : ℕ, 1 ≤ n → 0 ≤ p n ∧ p n ≤ 1) →
        Tendsto (fun n : ℕ => p n * Real.sqrt (n : ℝ)) atTop (𝓝 c) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          expected (p n) (fun g : Game n => (T n g : ℝ)) ≤ C * scanScale n) := by
  obtain ⟨program, T, d, e, hrun, ht⟩ := exactRuntime_exists
  obtain ⟨D, hworst⟩ := bitBudget_worst d e
  have hbranch := actual_branch_bound ht
  refine ⟨program, T, 1024 + 16 * (3 : ℝ) ^ d + 1, D, by positivity,
    hrun, ?_, ?_, ?_⟩
  · intro n hn g
    exact (ht n hn g).trans (hworst n hn g)
  · intro α β ha _
    exact expected_cost_uniform T hbranch ha β
  · intro p c hc₀ hc₁ hp hlim
    exact expected_cost_pilot T hbranch p c hc₀ hc₁ hp hlim





namespace FE214.BitMachine

/-! Explicit almost-sure termination and all-size polynomial bounds.
The initial probabilities of an asymptotic sequence are unrestricted
apart from being valid Bernoulli parameters. The worst-case bound
controls this finite prefix without any distributional approximation. -/

theorem RunsExactly.probability_one {program : Code}
    {T : (n : ℕ) → Game n → ℕ} (h : RunsExactly program T)
    (n : ℕ) (hn : 1 ≤ n) (p : ℝ) :
    probability p (fun g : Game n => ∃ v : Bank,
      Exec program (inputState g) v (T n g) ∧ Printed g v) = 1 := by
  rw [← probability_true p n]
  apply probability_congr
  intro g
  exact ⟨fun _ => True.intro, fun _ => (h n hn g).1⟩

theorem scanScale_polynomial_bounds (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / 2 ≤ scanScale n ∧ scanScale n ≤ (n : ℝ) ^ 3 := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hn' 2
  have hl := scan_log_lower n hn
  have he := Real.add_one_le_exp (Real.log ((n : ℝ) + 1))
  rw [Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at he
  have hu : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) := by linarith only [he]
  unfold scanScale
  constructor
  · simpa only [one_mul] using mul_le_mul hs hl
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (n : ℝ))
  · calc
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = _ := by ring

/-- Extend the asymptotic estimate to every positive size. The enlarged
constant depends on the cutoff and is independent of the realized game. -/
theorem cost_including_prefix {T : (n : ℕ) → Game n → ℕ} {C : ℝ} {D : ℕ}
    (hC : 0 < C)
    (hworst : ∀ n : ℕ, 1 ≤ n → ∀ g : Game n, T n g ≤ 2 ^ ((n + n) * D))
    (N n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (heventual : N ≤ n → expected p (fun g : Game n => (T n g : ℝ)) ≤
      C * scanScale n) :
    expected p (fun g : Game n => (T n g : ℝ)) ≤
      (C + 2 * (2 : ℝ) ^ ((N + N) * D)) * scanScale n ∧
    (C + 2 * (2 : ℝ) ^ ((N + N) * D)) * scanScale n ≤
      (C + 2 * (2 : ℝ) ^ ((N + N) * D)) * (n : ℝ) ^ 3 := by
  let B : ℝ := 2 ^ ((N + N) * D)
  have hB : 0 ≤ B := by unfold B; positivity
  have hK : 0 ≤ C + 2 * B := by positivity
  obtain ⟨hl, hu⟩ := scanScale_polynomial_bounds n hn
  have hs : 0 ≤ scanScale n := by linarith only [hl]
  refine ⟨?_, mul_le_mul_of_nonneg_left hu hK⟩
  by_cases h : N ≤ n
  · have hle : C ≤ C + 2 * B := le_add_of_nonneg_right (by positivity)
    exact (heventual h).trans (mul_le_mul_of_nonneg_right hle hs)
  · have hmono : (n + n) * D ≤ (N + N) * D :=
      Nat.mul_le_mul_right D (by omega)
    have hpow : (2 : ℕ) ^ ((n + n) * D) ≤ 2 ^ ((N + N) * D) :=
      pow_le_pow_right₀ (by norm_num) hmono
    have hpoint (g : Game n) : (T n g : ℝ) ≤ B := by
      unfold B
      exact_mod_cast (hworst n hn g).trans hpow
    calc
      _ ≤ expected p (fun _ : Game n => B) := expected_mono hp.1 hp.2 hpoint
      _ = B := expected_const p B n
      _ = 2 * B * (1 / 2) := by ring
      _ ≤ (C + 2 * B) * scanScale n :=
        mul_le_mul (le_add_of_nonneg_left hC.le) hl (by norm_num) hK

/-- The same fixed bit program has probability-one exact termination
under every valid input law. On a fixed band the bound holds for all
positive sizes with one band-dependent constant. For an asymptotic pilot
sequence the constant may additionally depend on its finite prefix. -/
theorem all_sizes_bit_complexity :
    ∃ (program : Code) (T : (n : ℕ) → Game n → ℕ) (D : ℕ),
      RunsExactly program T ∧
      (∀ n : ℕ, 1 ≤ n → ∀ g : Game n, T n g ≤ 2 ^ ((n + n) * D)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        probability p (fun g : Game n => ∃ v : Bank,
          Exec program (inputState g) v (T n g) ∧ Printed g v) = 1) ∧
      (∀ α β : ℝ, 0 < α → α ≤ β →
        ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, InBand α β n p →
          expected p (fun g : Game n => (T n g : ℝ)) ≤ K * scanScale n ∧
          K * scanScale n ≤ K * (n : ℝ) ^ 3) ∧
      (∀ (p : ℕ → ℝ) (c : ℝ), Real.exp (-52) / 256 < c → c < 977 / 1000 →
        (∀ n : ℕ, 1 ≤ n → 0 ≤ p n ∧ p n ≤ 1) →
        Tendsto (fun n : ℕ => p n * Real.sqrt (n : ℝ)) atTop (𝓝 c) →
        ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
          expected (p n) (fun g : Game n => (T n g : ℝ)) ≤ K * scanScale n ∧
          K * scanScale n ≤ K * (n : ℝ) ^ 3) := by
  obtain ⟨program, T, C, D, hC, hrun, hworst, hband, hpilot⟩ := resolution
  refine ⟨program, T, D, hrun, hworst, ?_, ?_, ?_⟩
  · intro n hn p _ _
    exact hrun.probability_one n hn p
  · intro α β ha hab
    obtain ⟨N, hN⟩ := hband α β ha hab
    refine ⟨C + 2 * (2 : ℝ) ^ ((N + N) * D), by positivity, ?_⟩
    intro n hn p hp
    exact cost_including_prefix hC hworst N n hn p ⟨hp.1, hp.2.1⟩
      (fun h => hN n h p hp)
  · intro p c hc₀ hc₁ hp hlim
    obtain ⟨N, hN⟩ := hpilot p c hc₀ hc₁ hp hlim
    refine ⟨C + 2 * (2 : ℝ) ^ ((N + N) * D), by positivity, ?_⟩
    intro n hn
    exact cost_including_prefix hC hworst N n hn (p n) (hp n hn) (hN n)

end FE214.BitMachine

#print axioms resolution
