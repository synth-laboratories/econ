
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace FE152

/-- The prior is the probability of state +1. Sigma is the private signal
standard deviation, common to both states and all agents. -/
structure Parameters where
  prior : ℝ
  prior_pos : 0 < prior
  prior_lt_one : prior < 1
  sigma : ℝ
  sigma_pos : 0 < sigma

/-- Index zero denotes generation one. The entry S t i describes the
predecessors of position i in generation t+2, all in generation t+1. -/
abbrev Schedule (I : Type*) := ℕ → I → Finset I

def observations {I : Type*} (S : Schedule I) : ℕ → I → Finset I
  | 0, _ => ∅
  | t + 1, i => S t i

def FixedLists {I : Type*} (S : Schedule I) : Prop :=
  ∀ t i, S t i = S 0 i

def PeriodicLists {I : Type*} (S : Schedule I) (b : ℕ) : Prop :=
  0 < b ∧ ∀ t i, S (t + b) i = S t i

def benchmark (K : ℕ) : ℝ := 2 - 1 / (K : ℝ)

/-- Conditional expected loss when the posterior probability is q. -/
def loss (q a : ℝ) : ℝ := q * (1 - a)^2 + (1 - q) * a^2

theorem loss_gap (q a : ℝ) : loss q a = loss q q + (a - q)^2 := by
  unfold loss
  ring

theorem optimal_report {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ∃! a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ b : ℝ, b ∈ Set.Icc (0 : ℝ) 1 → loss q a ≤ loss q b := by
  refine ⟨q, ⟨hq, ?_⟩, ?_⟩
  · intro b _
    rw [loss_gap q b]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro a ha
    have h := ha.2 q hq
    rw [loss_gap q a] at h
    by_contra hne
    have hpos : 0 < (a - q)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    linarith only [h, hpos]

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def energy (x : E) : ℝ := inner ℝ x x

theorem energy_nonneg (x : E) : 0 ≤ energy x := by
  unfold energy
  rw [real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem energy_add (x y : E) :
    energy (x + y) = energy x + energy y + 2 * inner ℝ x y := by
  have h : inner ℝ y x = inner ℝ x y := real_inner_comm _ _
  unfold energy
  rw [inner_add_left, inner_add_right, inner_add_right, h]
  ring

theorem energy_sub (x y : E) :
    energy (x - y) = energy x + energy y - 2 * inner ℝ x y := by
  have h : inner ℝ y x = inner ℝ x y := real_inner_comm _ _
  unfold energy
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h]
  ring

theorem energy_smul (a : ℝ) (x : E) : energy (a • x) = a^2 * energy x := by
  unfold energy
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- The normal equations for projection of the state loading u onto V. -/
structure IsPool (u : E) (V : Submodule ℝ E) (p : E) : Prop where
  mem : p ∈ V
  agrees : ∀ x ∈ V, inner ℝ p x = inner ℝ u x

/-- A private signal coordinate orthogonal to all predecessor statistics. -/
structure Fresh (u : E) (V : Submodule ℝ E) (e : E) : Prop where
  unit_energy : energy e = 1
  loading : inner ℝ u e = 1
  perp : ∀ x ∈ V, inner ℝ e x = 0

variable {u p x e : E} {V : Submodule ℝ E}

theorem IsPool.calibrated (hp : IsPool u V p) : inner ℝ u p = energy p :=
  (hp.agrees p hp.mem).symm

/-- Any vector matching all the available loadings bounds pooled information
from above. The comparison vector need not belong to V. -/
theorem IsPool.min_energy (hp : IsPool u V p) {w : E}
    (hw : ∀ v ∈ V, inner ℝ w v = inner ℝ u v) : energy p ≤ energy w := by
  have hwp : inner ℝ w p = energy p := (hw p hp.mem).trans hp.calibrated
  have h := energy_nonneg (w - p)
  rw [energy_sub, hwp] at h
  linarith only [h]

/-- Signed linear combinations in the observed span give lower bounds. -/
theorem IsPool.compare (hp : IsPool u V p) (hx : x ∈ V) (a : ℝ) :
    2 * a * inner ℝ u x - a^2 * energy x ≤ energy p := by
  have h := energy_nonneg (p - a • x)
  rw [energy_sub, energy_smul, real_inner_smul_right, hp.agrees x hx] at h
  linarith only [h]

theorem IsPool.rayleigh (hp : IsPool u V p) (hx : x ∈ V)
    (hpos : 0 < energy x) : (inner ℝ u x)^2 / energy x ≤ energy p := by
  calc
    (inner ℝ u x)^2 / energy x =
        2 * (inner ℝ u x / energy x) * inner ℝ u x -
          (inner ℝ u x / energy x)^2 * energy x := by
            field_simp [hpos.ne']
            ring
    _ ≤ energy p := hp.compare hx _

/-- Adding an independent private coordinate to the information space adds
that coordinate with coefficient one to the projected statistic. -/
theorem IsPool.with_private (hp : IsPool u V p) (he : Fresh u V e) :
    IsPool u (V ⊔ Submodule.span ℝ ({e} : Set E)) (p + e) := by
  constructor
  · exact Submodule.mem_sup.mpr
      ⟨p, hp.mem, e, Submodule.subset_span (Set.mem_singleton e), rfl⟩
  · intro y hy
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hpe : inner ℝ p e = 0 :=
      (show inner ℝ p e = inner ℝ e p from real_inner_comm _ _).trans (he.perp p hp.mem)
    have hee : inner ℝ e e = 1 := he.unit_energy
    simp only [inner_add_left, inner_add_right, real_inner_smul_right,
      hp.agrees v hv, he.perp v hv, hpe, hee, he.loading, mul_zero, add_zero, zero_add]

theorem IsPool.private_energy (hp : IsPool u V p) (he : Fresh u V e) :
    energy (p + e) = energy p + 1 := by
  have hpe : inner ℝ p e = 0 :=
    (show inner ℝ p e = inner ℝ e p from real_inner_comm _ _).trans (he.perp p hp.mem)
  rw [energy_add, he.unit_energy, hpe]
  ring

/-- On an observation edge the squared distance is exactly the increase
in effective count. The new private signal guarantees a gain of at least one. -/
theorem IsPool.edge (hp : IsPool u V p) (he : Fresh u V e)
    (hx : x ∈ V) (hcal : inner ℝ u x = energy x) :
    energy (p + e - x) = energy (p + e) - energy x ∧
      energy x + 1 ≤ energy (p + e) := by
  have hpx : inner ℝ p x = energy x := (hp.agrees x hx).trans hcal
  constructor
  · rw [energy_sub, inner_add_left, hpx, he.perp x hx]
    ring
  · have h := energy_nonneg (p - x)
    rw [energy_sub, hpx] at h
    rw [hp.private_energy he]
    linarith only [h]

end Geometry

/-- Polynomial certificate for the uniform lower bound used in the
two-group construction. It avoids real cube roots. -/
theorem block_lower_bound {y c n : ℝ} (hy : 0 < y) (hc : 0 < c)
    (hn : 32 * c^3 ≤ n) : 3 * c ≤ y + n / (8 * y^2) := by
  have hden : 0 < 8 * y^2 := mul_pos (by norm_num) (pow_pos hy _)
  have h := mul_nonneg (add_nonneg hy.le hc.le) (sq_nonneg (y - 2 * c))
  have hgap : (3 * c - y) * (8 * y^2) ≤ n := by
    linarith only [h, hn]
  have hdiv := (le_div_iff₀ hden).mpr hgap
  linarith only [hdiv]

theorem block_149 {y : ℝ} (hy : 0 < y) :
    60002 / 10000 < y + 1 - 1 / 149 + 149 / (8 * y^2) := by
  have h := block_lower_bound (c := 1669 / 1000) (n := 149) hy
    (by norm_num) (by norm_num)
  linarith only [h]

theorem block_300 {y : ℝ} (hy : 0 < y) :
    7 < y + 1 - 1 / 300 + 300 / (8 * y^2) := by
  have h := block_lower_bound (c := 21 / 10) (n := 300) hy
    (by norm_num) (by norm_num)
  linarith only [h]

end FE152




namespace FE152

section FiniteProjection

variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem energy_pos {x : E} (hx : x ≠ 0) : 0 < energy x := by
  rw [energy, real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)

theorem IsPool.unique {u p q : E} {V : Submodule ℝ E}
    (hp : IsPool u V p) (hq : IsPool u V q) : p = q := by
  have h₁ : inner ℝ p q = energy q := (hp.agrees q hq.mem).trans hq.calibrated
  have h₂ : inner ℝ p q = energy p :=
    (show inner ℝ p q = inner ℝ q p from real_inner_comm _ _).trans
      ((hq.agrees p hp.mem).trans hp.calibrated)
  by_contra h
  have hpos := energy_pos (sub_ne_zero.mpr h)
  rw [energy_sub] at hpos
  linarith only [h₁, h₂, hpos]

theorem IsPool.mono {u p q : E} {V W : Submodule ℝ E}
    (hp : IsPool u V p) (hq : IsPool u W q) (h : V ≤ W) :
    energy p ≤ energy q :=
  hp.min_energy (fun v hv => hq.agrees v (h hv))

theorem IsPool.dominates {u p x : E} {V : Submodule ℝ E}
    (hp : IsPool u V p) (hx : x ∈ V) (hc : inner ℝ u x = energy x) :
    energy x ≤ energy p := by
  have h := hp.compare hx 1
  rw [hc] at h
  linarith only [h]

/-- The information space revealed by the observed positions. -/
def rowSpan (x : I → E) (s : Finset I) : Submodule ℝ E :=
  Submodule.span ℝ (x '' (↑s : Set I))

theorem row_mem (x : I → E) {s : Finset I} {i : I} (hi : i ∈ s) :
    x i ∈ rowSpan x s :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem rowSpan_mono (x : I → E) {s t : Finset I} (hst : s ⊆ t) :
    rowSpan x s ≤ rowSpan x t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact row_mem x (hst hi)

theorem rowSpan_agree {x : I → E} {s : Finset I} {a b : E}
    (h : ∀ i ∈ s, inner ℝ a (x i) = inner ℝ b (x i)) :
    ∀ v ∈ rowSpan x s, inner ℝ a v = inner ℝ b v := by
  intro v hv
  unfold rowSpan at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨i, hi, rfl⟩ := hv
      exact h i hi
  | zero => simp
  | add v w _ _ hv hw => rw [inner_add_right, inner_add_right, hv, hw]
  | smul a v _ hv => rw [real_inner_smul_right, real_inner_smul_right, hv]

theorem rowSpan_perp {x : I → E} {s : Finset I} {a : E}
    (h : ∀ i ∈ s, inner ℝ a (x i) = 0) :
    ∀ v ∈ rowSpan x s, inner ℝ a v = 0 := by
  have he : ∀ i ∈ s, inner ℝ a (x i) = inner ℝ (0 : E) (x i) := by
    intro i hi
    rw [h i hi, inner_zero_left]
  intro v hv
  rw [rowSpan_agree he v hv, inner_zero_left]

/-- Finite projection by adjoining one orthogonal residual at a time.
The dependent-row case is included. -/
theorem exists_row_pool (x : I → E) (s : Finset I) :
    ∀ u : E, ∃ p : E, IsPool u (rowSpan x s) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro u
      refine ⟨0, (rowSpan x ∅).zero_mem, rowSpan_agree ?_⟩
      intro i hi
      simp at hi
  | @insert i s hi ih =>
      intro u
      obtain ⟨p, hp⟩ := ih u
      obtain ⟨q, hq⟩ := ih (x i)
      have hle : rowSpan x s ≤ rowSpan x (insert i s) :=
        rowSpan_mono x (Finset.subset_insert i s)
      by_cases hm : x i ∈ rowSpan x s
      · refine ⟨p, hle hp.mem, rowSpan_agree ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          exact hp.agrees _ hm
        · exact hp.agrees _ (row_mem x hj)
      let d := x i - q
      have hd : d ≠ 0 := by
        intro h
        have he : x i = q := sub_eq_zero.mp h
        apply hm
        rw [he]
        exact hq.mem
      have hperp : ∀ v ∈ rowSpan x s, inner ℝ d v = 0 := by
        intro v hv
        unfold d
        rw [inner_sub_left, hq.agrees v hv, sub_self]
      have hdi : inner ℝ d (x i) = energy d := by
        calc
          _ = inner ℝ d (x i - q) := by
            rw [inner_sub_right, hperp q hq.mem, sub_zero]
          _ = _ := rfl
      let a := (inner ℝ u (x i) - inner ℝ p (x i)) / energy d
      have hdm : d ∈ rowSpan x (insert i s) :=
        (rowSpan x (insert i s)).sub_mem
          (row_mem x (Finset.mem_insert_self i s)) (hle hq.mem)
      refine ⟨p + a • d, (rowSpan x (insert i s)).add_mem (hle hp.mem)
        ((rowSpan x (insert i s)).smul_mem a hdm), rowSpan_agree ?_⟩
      intro j hj
      rw [inner_add_left, real_inner_smul_left]
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        rw [hdi]
        unfold a
        rw [div_mul_cancel₀ _ (energy_pos hd).ne']
        ring
      · rw [hp.agrees _ (row_mem x hj), hperp _ (row_mem x hj)]
        ring

def poolRows (u : E) (x : I → E) (s : Finset I) : E :=
  Classical.choose (exists_row_pool x s u)

theorem poolRows_spec (u : E) (x : I → E) (s : Finset I) :
    IsPool u (rowSpan x s) (poolRows u x s) :=
  Classical.choose_spec (exists_row_pool x s u)

theorem poolRows_empty (u : E) (x : I → E) : poolRows u x ∅ = 0 := by
  refine (poolRows_spec u x ∅).unique ⟨(rowSpan x ∅).zero_mem, rowSpan_agree ?_⟩
  intro i hi
  simp at hi

theorem poolRows_one {u : E} {x : I → E} {s : Finset I} {i : I}
    (hi : i ∈ s) (hs : s.card ≤ 1) (hc : inner ℝ u (x i) = energy (x i)) :
    poolRows u x s = x i := by
  refine (poolRows_spec u x s).unique ⟨row_mem x hi, rowSpan_agree ?_⟩
  intro j hj
  have hji : j = i := Finset.card_le_one.mp hs j hj i hi
  subst j
  exact hc.symm

/-- Equal Gram data transport any linear combination together with its
inner products against the original rows and an extra comparison vector. -/
theorem transport_row {x : I → E} {y : I → F} {a : E} {b : F}
    (hg : ∀ i j, inner ℝ (x i) (x j) = inner ℝ (y i) (y j))
    (ha : ∀ i, inner ℝ a (x i) = inner ℝ b (y i))
    {s : Finset I} {p : E} (hp : p ∈ rowSpan x s) :
    ∃ q ∈ rowSpan y s, (∀ j, inner ℝ p (x j) = inner ℝ q (y j)) ∧
      inner ℝ a p = inner ℝ b q := by
  unfold rowSpan at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨i, hi, rfl⟩ := hp
      exact ⟨y i, row_mem y hi, hg i, ha i⟩
  | zero => exact ⟨0, (rowSpan y s).zero_mem, by simp, by simp⟩
  | add v w _ _ iv iw =>
      obtain ⟨v', hv', ev, lv⟩ := iv
      obtain ⟨w', hw', ew, lw⟩ := iw
      refine ⟨v' + w', (rowSpan y s).add_mem hv' hw', ?_, ?_⟩
      · intro j
        rw [inner_add_left, inner_add_left, ev j, ew j]
      · rw [inner_add_right, inner_add_right, lv, lw]
  | smul c v _ iv =>
      obtain ⟨v', hv', ev, lv⟩ := iv
      refine ⟨c • v', (rowSpan y s).smul_mem c hv', ?_, ?_⟩
      · intro j
        rw [real_inner_smul_left, real_inner_smul_left, ev j]
      · rw [real_inner_smul_right, real_inner_smul_right, lv]

theorem poolRows_transfer {x : I → E} {y : I → F} {u a : E} {v b : F}
    (hg : ∀ i j, inner ℝ (x i) (x j) = inner ℝ (y i) (y j))
    (hu : ∀ i, inner ℝ u (x i) = inner ℝ v (y i)) (s : Finset I)
    (ha : ∀ i, inner ℝ a (x i) = inner ℝ b (y i)) :
    inner ℝ a (poolRows u x s) = inner ℝ b (poolRows v y s) := by
  obtain ⟨q, hq, he, hl⟩ := transport_row hg ha (poolRows_spec u x s).mem
  have hpool : IsPool v (rowSpan y s) q := by
    refine ⟨hq, rowSpan_agree ?_⟩
    intro i hi
    exact (he i).symm.trans (((poolRows_spec u x s).agrees _
      (row_mem x hi)).trans (hu i))
  rw [hpool.unique (poolRows_spec v y s)] at hl
  exact hl

theorem poolRows_gram {x : I → E} {y : I → F} {u : E} {v : F}
    (hg : ∀ i j, inner ℝ (x i) (x j) = inner ℝ (y i) (y j))
    (hu : ∀ i, inner ℝ u (x i) = inner ℝ v (y i)) (s t : Finset I) :
    inner ℝ (poolRows u x s) (poolRows u x t) =
      inner ℝ (poolRows v y s) (poolRows v y t) := by
  apply poolRows_transfer hg hu t
  intro i
  calc
    _ = inner ℝ (x i) (poolRows u x s) := real_inner_comm _ _
    _ = inner ℝ (y i) (poolRows v y s) := poolRows_transfer hg hu s (hg i)
    _ = _ := real_inner_comm _ _

end FiniteProjection

section PrivateCoordinates

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A whole cohort of mutually orthogonal private coordinates, orthogonal
also to every statistic available in the preceding group. -/
structure PrivateBatch (u : E) (V : Submodule ℝ E) (e : I → E) : Prop where
  fresh : ∀ i, Fresh u V (e i)
  ortho : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = 0

variable {u : E} {V : Submodule ℝ E} {e : I → E}

theorem PrivateBatch.entry [DecidableEq I] (hb : PrivateBatch u V e) (i j : I) :
    inner ℝ (e i) (e j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    exact (hb.fresh i).unit_energy
  · rw [if_neg h, hb.ortho i j h]

theorem PrivateBatch.weighted (hb : PrivateBatch u V e) (s : Finset I) (a : I → ℝ) :
    (∀ v ∈ V, inner ℝ (∑ i ∈ s, a i • e i) v = 0) ∧
    (∀ i ∈ s, inner ℝ (∑ j ∈ s, a j • e j) (e i) = a i) ∧
    energy (∑ i ∈ s, a i • e i) = ∑ i ∈ s, (a i)^2 := by
  have hcomp : ∀ i ∈ s, inner ℝ (∑ j ∈ s, a j • e j) (e i) = a i := by
    intro i hi
    rw [sum_inner, Finset.sum_eq_single_of_mem i hi]
    · rw [real_inner_smul_left,
        show inner ℝ (e i) (e i) = 1 from (hb.fresh i).unit_energy, mul_one]
    · intro j _ hji
      rw [real_inner_smul_left, hb.ortho j i hji, mul_zero]
  refine ⟨?_, hcomp, ?_⟩
  · intro v hv
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro i _
    rw [real_inner_smul_left, (hb.fresh i).perp v hv, mul_zero]
  · unfold energy
    rw [inner_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [real_inner_smul_right, hcomp i hi, pow_two]

theorem PrivateBatch.initial (hb : PrivateBatch u V e) (s : Finset I) :
    energy (poolRows u e s) = (s.card : ℝ) := by
  obtain ⟨_, hcomp, he⟩ := hb.weighted s (fun _ => 1)
  have hp : IsPool u (rowSpan e s) (∑ i ∈ s, (1 : ℝ) • e i) := by
    constructor
    · exact (rowSpan e s).sum_mem
        (fun i hi => (rowSpan e s).smul_mem _ (row_mem e hi))
    · apply rowSpan_agree
      intro i hi
      exact (hcomp i hi).trans (hb.fresh i).loading.symm
  rw [(poolRows_spec u e s).unique hp, he]
  simp

/-- Match arbitrary target loadings by correcting a comparison vector in
one distinct coordinate per successor. -/
theorem PrivateBatch.upper (hb : PrivateBatch u V e) {s : Finset I} {y : I → E}
    (hy : ∀ i ∈ s, y i ∈ V) {v p : E}
    (hp : IsPool v (rowSpan (fun i => y i + e i) s) p) {w : E} (hw : w ∈ V) :
    energy p ≤ energy w +
      ∑ i ∈ s, (inner ℝ v (y i + e i) - inner ℝ w (y i))^2 := by
  let a := fun i => inner ℝ v (y i + e i) - inner ℝ w (y i)
  obtain ⟨hV, hE, he⟩ := hb.weighted s a
  calc
    energy p ≤ energy ((∑ i ∈ s, a i • e i) + w) := by
      apply hp.min_energy
      apply rowSpan_agree
      intro i hi
      have hwe : inner ℝ w (e i) = 0 :=
        (show inner ℝ w (e i) = inner ℝ (e i) w from real_inner_comm _ _).trans
          ((hb.fresh i).perp w hw)
      change inner ℝ ((∑ j ∈ s, a j • e j) + w) (y i + e i) =
        inner ℝ v (y i + e i)
      rw [inner_add_left, inner_add_right, inner_add_right,
        hV _ (hy i hi), hE i hi, hwe]
      dsimp only [a]
      ring
    _ = _ := by
      rw [energy_add, he, hV w hw, mul_zero, add_zero, add_comm]

/-- The closed-group information inequality, for every real choice of d. -/
theorem PrivateBatch.growth (hb : PrivateBatch u V e) {s : Finset I} {y : I → E}
    (hy : ∀ i ∈ s, y i ∈ V) (hc : ∀ i ∈ s, inner ℝ u (y i) = energy (y i))
    {z p : E} (hz : IsPool u V z)
    (hp : IsPool u (rowSpan (fun i => y i + e i) s) p) (d : ℝ) :
    energy p ≤ (1 + d)^2 * energy z + ∑ i ∈ s, (1 - d * energy (y i))^2 := by
  apply le_trans (hb.upper hy hp (V.smul_mem (1 + d) hz.mem))
  apply le_of_eq
  rw [energy_smul]
  apply congrArg (fun k : ℝ => (1 + d)^2 * energy z + k)
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [inner_add_right, (hb.fresh i).loading, real_inner_smul_left,
    hz.agrees _ (hy i hi), hc i hi]
  ring

/-- A bound on the extra information in pooling relative to any member.
It uses only count differences and squared distances among rows. -/
theorem PrivateBatch.surplus (hb : PrivateBatch u V e) {s : Finset I} {y : I → E}
    (hy : ∀ i ∈ s, y i ∈ V) {p : E}
    (hp : IsPool u (rowSpan (fun i => y i + e i) s) p)
    (hc : ∀ i ∈ s, inner ℝ u (y i + e i) = energy (y i + e i))
    {j : I} (hj : j ∈ s) :
    energy p - energy (y j + e j) ≤
      ∑ i ∈ s, ((energy (y i + e i) - energy (y j + e j) +
        energy ((y i + e i) - (y j + e j))) / 2)^2 := by
  let x := fun i => y i + e i
  have hq : IsPool (u - x j) (rowSpan x s) (p - x j) := by
    refine ⟨(rowSpan x s).sub_mem hp.mem (row_mem x hj), ?_⟩
    intro w hw
    rw [inner_sub_left, inner_sub_left, hp.agrees w hw]
  have hd : energy (p - x j) = energy p - energy (x j) := by
    have hpj : inner ℝ p (x j) = energy (x j) :=
      (hp.agrees _ (row_mem x hj)).trans (hc j hj)
    rw [energy_sub, hpj]
    ring
  change energy p - energy (x j) ≤
    ∑ i ∈ s, ((energy (x i) - energy (x j) + energy (x i - x j)) / 2)^2
  rw [← hd]
  apply le_trans (hb.upper hy hq V.zero_mem)
  have hz : energy (0 : E) = 0 := by simp [energy]
  rw [hz, zero_add]
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro i hi
  change (inner ℝ (u - x j) (x i) - inner ℝ (0 : E) (y i))^2 =
    ((energy (x i) - energy (x j) + energy (x i - x j)) / 2)^2
  have heq : inner ℝ u (x i) = energy (x i) := hc i hi
  have hcomm : inner ℝ (x j) (x i) = inner ℝ (x i) (x j) := real_inner_comm _ _
  rw [inner_sub_left, inner_zero_left, heq, hcomm, energy_sub]
  ring

end PrivateCoordinates

section Network

variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Coordinates through last index T. No conditions are imposed on the
padding after T. -/
structure SignalFrame (u : E) (e : ℕ → I → E) (T : ℕ) : Prop where
  atTime : ∀ t, t ≤ T → PrivateBatch u ⊥ (e t)
  past : ∀ s t, s < t → t ≤ T → ∀ i j, inner ℝ (e t i) (e s j) = 0

/-- Deterministic recursive statistics for the observation schedule S.
Every update uses only the specified preceding rows and the private unit. -/
def networkRows (S : Schedule I) (u : E) (e : ℕ → I → E) : ℕ → I → E
  | 0 => e 0
  | t + 1 => fun i => poolRows u (networkRows S u e t) (S t i) + e (t + 1) i

variable {u : E} {e : ℕ → I → E} {T : ℕ}

theorem SignalFrame.future (hf : SignalFrame u e T) (S : Schedule I)
    {t k : ℕ} (htk : t < k) (hk : k ≤ T) (i j : I) :
    inner ℝ (e k i) (networkRows S u e t j) = 0 := by
  induction t generalizing j with
  | zero =>
      rw [networkRows]
      exact hf.past 0 k htk hk i j
  | succ t ih =>
      have h := rowSpan_perp (x := networkRows S u e t) (s := S t j) (a := e k i)
        (fun m _ => ih (lt_trans (Nat.lt_succ_self t) htk) m)
      rw [networkRows, inner_add_right, h _ (poolRows_spec u _ _).mem,
        hf.past _ _ htk hk i j, zero_add]

theorem SignalFrame.batch (hf : SignalFrame u e T) (S : Schedule I)
    {t : ℕ} (ht : t + 1 ≤ T) (s : Finset I) :
    PrivateBatch u (rowSpan (networkRows S u e t) s) (e (t + 1)) := by
  refine ⟨?_, (hf.atTime _ ht).ortho⟩
  intro i
  have h := (hf.atTime _ ht).fresh i
  refine ⟨h.unit_energy, h.loading, rowSpan_perp ?_⟩
  intro j _
  exact hf.future S (Nat.lt_succ_self t) ht i j

theorem SignalFrame.calibrated (hf : SignalFrame u e T) (S : Schedule I)
    {t : ℕ} (ht : t ≤ T) (i : I) :
    inner ℝ u (networkRows S u e t i) = energy (networkRows S u e t i) := by
  cases t with
  | zero =>
      rw [networkRows]
      exact ((hf.atTime 0 ht).fresh i).loading.trans
        ((hf.atTime 0 ht).fresh i).unit_energy.symm
  | succ t =>
      rw [networkRows]
      exact ((poolRows_spec u (networkRows S u e t) (S t i)).with_private
        ((hf.batch S ht (S t i)).fresh i)).calibrated

theorem SignalFrame.edge (hf : SignalFrame u e T) (S : Schedule I)
    {t : ℕ} (ht : t + 1 ≤ T) {i j : I} (hj : j ∈ S t i) :
    energy (networkRows S u e (t + 1) i - networkRows S u e t j) =
      energy (networkRows S u e (t + 1) i) - energy (networkRows S u e t j) ∧
    energy (networkRows S u e t j) + 1 ≤ energy (networkRows S u e (t + 1) i) := by
  rw [networkRows]
  exact (poolRows_spec u (networkRows S u e t) (S t i)).edge
    ((hf.batch S ht (S t i)).fresh i) (row_mem _ hj)
    (hf.calibrated S (Nat.le_of_succ_le ht) j)

theorem SignalFrame.next_inner (hf : SignalFrame u e T) (S : Schedule I)
    {t : ℕ} (ht : t + 1 ≤ T) (i j : I) :
    inner ℝ (networkRows S u e (t + 1) i) (networkRows S u e (t + 1) j) =
      inner ℝ (poolRows u (networkRows S u e t) (S t i))
        (poolRows u (networkRows S u e t) (S t j)) +
      inner ℝ (e (t + 1) i) (e (t + 1) j) := by
  let y := fun a => poolRows u (networkRows S u e t) (S t a)
  have hperp : ∀ a b, inner ℝ (e (t + 1) a) (y b) = 0 := by
    intro a b
    exact ((hf.batch S ht (S t b)).fresh a).perp _ (poolRows_spec u _ _).mem
  have hz : inner ℝ (y i) (e (t + 1) j) = 0 :=
    (show inner ℝ (y i) (e (t + 1) j) = inner ℝ (e (t + 1) j) (y i)
      from real_inner_comm _ _).trans (hperp j i)
  rw [networkRows]
  change inner ℝ (y i + e (t + 1) i) (y j + e (t + 1) j) =
    inner ℝ (y i) (y j) + inner ℝ (e (t + 1) i) (e (t + 1) j)
  rw [inner_add_left, inner_add_right, inner_add_right, hperp i j, hz]
  ring

/-- The entire Gram matrix at a date is invariant under extending the
finite history or changing its orthonormal realization. -/
theorem SignalFrame.row_gram {v : F} {f : ℕ → I → F} {U : ℕ}
    (hf : SignalFrame u e T) (hg : SignalFrame v f U) (S : Schedule I)
    {t : ℕ} (ht : t ≤ T) (ht' : t ≤ U) (i j : I) :
    inner ℝ (networkRows S u e t i) (networkRows S u e t j) =
      inner ℝ (networkRows S v f t i) (networkRows S v f t j) := by
  classical
  induction t generalizing i j with
  | zero =>
      rw [networkRows, networkRows, (hf.atTime _ ht).entry, (hg.atTime _ ht').entry]
  | succ t ih =>
      have ht₀ := Nat.le_of_succ_le ht
      have ht₁ := Nat.le_of_succ_le ht'
      have h := ih ht₀ ht₁
      have hc : ∀ a, inner ℝ u (networkRows S u e t a) =
          inner ℝ v (networkRows S v f t a) := by
        intro a
        exact (hf.calibrated S ht₀ a).trans
          ((h a a).trans (hg.calibrated S ht₁ a).symm)
      rw [hf.next_inner S ht i j, hg.next_inner S ht' i j,
        (hf.atTime _ ht).entry, (hg.atTime _ ht').entry,
        poolRows_gram h hc (S t i) (S t j)]

theorem SignalFrame.pool_energy_eq {v : F} {f : ℕ → I → F} {U : ℕ}
    (hf : SignalFrame u e T) (hg : SignalFrame v f U) (S : Schedule I)
    {t : ℕ} (ht : t ≤ T) (ht' : t ≤ U) (s : Finset I) :
    energy (poolRows u (networkRows S u e t) s) =
      energy (poolRows v (networkRows S v f t) s) := by
  have h := hf.row_gram hg S ht ht'
  have hc : ∀ a, inner ℝ u (networkRows S u e t a) =
      inner ℝ v (networkRows S v f t a) := by
    intro a
    exact (hf.calibrated S ht a).trans
      ((h a a).trans (hg.calibrated S ht' a).symm)
  exact poolRows_gram h hc s s

end Network

section History

abbrev SignalIndex (I : Type*) (T : ℕ) := Fin (T + 1) × I

abbrev History (I : Type*) [Fintype I] (T : ℕ) :=
  EuclideanSpace ℝ (SignalIndex I T)

variable (I : Type*) [Fintype I] [DecidableEq I] (T : ℕ)

def atom (a : SignalIndex I T) : History I T :=
  EuclideanSpace.basisFun (SignalIndex I T) ℝ a

theorem atom_dot (a b : SignalIndex I T) :
    inner ℝ (atom I T a) (atom I T b) = if a = b then 1 else 0 := by
  exact orthonormal_iff_ite.mp
    (EuclideanSpace.basisFun (SignalIndex I T) ℝ).orthonormal a b

def stateVector : History I T := ∑ a : SignalIndex I T, atom I T a

def privateVector (t : ℕ) (i : I) : History I T :=
  if ht : t ≤ T then atom I T (⟨t, Nat.lt_succ_of_le ht⟩, i) else 0

theorem state_atom (a : SignalIndex I T) :
    inner ℝ (stateVector I T) (atom I T a) = 1 := by
  rw [stateVector, sum_inner]
  simp [atom_dot]

/-- A concrete finite frame with one coordinate per private signal. -/
theorem history_frame : SignalFrame (stateVector I T) (privateVector I T) T := by
  constructor
  · intro t ht
    constructor
    · intro i
      constructor
      · rw [energy, privateVector, dif_pos ht, atom_dot, if_pos rfl]
      · simp [privateVector, ht, state_atom]
      · intro v hv
        have hv₀ : v = 0 := by simpa using hv
        rw [hv₀, inner_zero_right]
    · intro i j hij
      simp [privateVector, ht, atom_dot, hij]
  · intro s t hst ht i j
    have hs : s ≤ T := le_trans hst.le ht
    simp [privateVector, hs, ht, atom_dot, Fin.ext_iff, hst.ne']

end History

section Counts

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Geometric count at index t, corresponding to economic generation t+1. -/
def rowCount (S : Schedule I) (t : ℕ) (i : I) : ℝ :=
  energy (networkRows S (stateVector I t) (privateVector I t) t i)

def pooledCount (S : Schedule I) (t : ℕ) (s : Finset I) : ℝ :=
  energy (poolRows (stateVector I t)
    (networkRows S (stateVector I t) (privateVector I t) t) s)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E} {e : ℕ → I → E} {T : ℕ}

theorem SignalFrame.rowCount_eq (hf : SignalFrame u e T) (S : Schedule I)
    {t : ℕ} (ht : t ≤ T) (i : I) :
    rowCount S t i = energy (networkRows S u e t i) :=
  (history_frame I t).row_gram hf S (le_refl t) ht i i

theorem SignalFrame.pooledCount_eq (hf : SignalFrame u e T) (S : Schedule I)
    {t : ℕ} (ht : t ≤ T) (s : Finset I) :
    pooledCount S t s = energy (poolRows u (networkRows S u e t) s) :=
  (history_frame I t).pool_energy_eq hf S (le_refl t) ht s

theorem rowCount_zero (S : Schedule I) (i : I) : rowCount S 0 i = 1 := by
  rw [rowCount, networkRows]
  exact (((history_frame I 0).atTime 0 (le_refl 0)).fresh i).unit_energy

theorem pooledCount_zero (S : Schedule I) (s : Finset I) :
    pooledCount S 0 s = (s.card : ℝ) := by
  rw [pooledCount, networkRows]
  exact ((history_frame I 0).atTime 0 (le_refl 0)).initial s

theorem pooledCount_empty (S : Schedule I) (t : ℕ) : pooledCount S t ∅ = 0 := by
  rw [pooledCount, poolRows_empty]
  simp [energy]

theorem pooledCount_mono (S : Schedule I) (t : ℕ) {s r : Finset I} (h : s ⊆ r) :
    pooledCount S t s ≤ pooledCount S t r := by
  unfold pooledCount
  exact (poolRows_spec _ _ s).mono (poolRows_spec _ _ r) (rowSpan_mono _ h)

theorem row_le_pool (S : Schedule I) (t : ℕ) {s : Finset I} {i : I} (hi : i ∈ s) :
    rowCount S t i ≤ pooledCount S t s := by
  unfold rowCount pooledCount
  exact (poolRows_spec _ _ s).dominates (row_mem _ hi)
    ((history_frame I t).calibrated S (le_refl t) i)

theorem rowCount_step (S : Schedule I) (t : ℕ) (i : I) :
    rowCount S (t + 1) i = pooledCount S t (S t i) + 1 := by
  have hf := history_frame I (t + 1)
  rw [hf.rowCount_eq S (le_refl (t + 1)) i,
    hf.pooledCount_eq S (Nat.le_succ t) (S t i), networkRows]
  exact (poolRows_spec _ _ _).private_energy
    ((hf.batch S (le_refl (t + 1)) (S t i)).fresh i)

theorem count_edge (S : Schedule I) (t : ℕ) {i j : I} (hj : j ∈ S t i) :
    rowCount S t j + 1 ≤ rowCount S (t + 1) i := by
  rw [rowCount_step]
  linarith only [row_le_pool S t hj]

/-- Inequality (7) for arbitrary deterministic schedules and any two
successive groups satisfying predecessor closure. -/
theorem pooledGrowth (S : Schedule I) (t : ℕ) (old new : Finset I)
    (closed : ∀ i ∈ new, S t i ⊆ old) (d : ℝ) :
    pooledCount S (t + 1) new ≤ (1 + d)^2 * pooledCount S t old +
      ∑ i ∈ new, (1 - d * (rowCount S (t + 1) i - 1))^2 := by
  let u := stateVector I (t + 1)
  let e := privateVector I (t + 1)
  let x := networkRows S u e t
  let y := fun i => poolRows u x (S t i)
  have hf : SignalFrame u e (t + 1) := history_frame I (t + 1)
  have hy : ∀ i ∈ new, y i ∈ rowSpan x old := by
    intro i hi
    exact rowSpan_mono x (closed i hi) (poolRows_spec u x (S t i)).mem
  have hc : ∀ i ∈ new, inner ℝ u (y i) = energy (y i) := by
    intro i _
    exact (poolRows_spec u x (S t i)).calibrated
  have hcount : ∀ i, rowCount S (t + 1) i - 1 = energy (y i) := by
    intro i
    rw [rowCount_step, add_sub_cancel_right]
    exact hf.pooledCount_eq S (Nat.le_succ t) (S t i)
  rw [hf.pooledCount_eq S (le_refl (t + 1)) new, networkRows,
    hf.pooledCount_eq S (Nat.le_succ t) old]
  simp only [hcount]
  exact (hf.batch S (le_refl (t + 1)) old).growth hy hc (poolRows_spec u x old)
    (poolRows_spec u (fun i => y i + e (t + 1) i) new) d

theorem pooledGrowth_coarse (S : Schedule I) (t : ℕ) (old new : Finset I)
    (closed : ∀ i ∈ new, S t i ⊆ old) :
    pooledCount S (t + 1) new ≤ pooledCount S t old + (new.card : ℝ) := by
  simpa using pooledGrowth S t old new closed 0

theorem pooledCount_univ_bound (S : Schedule I) (t : ℕ) :
    pooledCount S t Finset.univ ≤ ((t : ℝ) + 1) * (Fintype.card I : ℝ) := by
  induction t with
  | zero => simp [pooledCount_zero]
  | succ t ih =>
      have h := pooledGrowth_coarse S t Finset.univ Finset.univ
        (fun i _ => Finset.subset_univ (S t i))
      rw [Finset.card_univ] at h
      rw [Nat.cast_succ]
      linarith only [h, ih]

theorem rowCount_bound (S : Schedule I) (t : ℕ) (i : I) :
    rowCount S t i ≤ 1 + (t : ℝ) * (Fintype.card I : ℝ) := by
  cases t with
  | zero => simp [rowCount_zero]
  | succ t =>
      have h := (pooledCount_mono S t (Finset.subset_univ (S t i))).trans
        (pooledCount_univ_bound S t)
      rw [rowCount_step, Nat.cast_succ]
      linarith only [h]

/-- Even time-varying lists cannot beat one signal per generation if
no agent ever observes more than one predecessor. -/
theorem at_most_one_bound (S : Schedule I) (hs : ∀ t i, (S t i).card ≤ 1)
    (t : ℕ) (i : I) : rowCount S t i ≤ (t : ℝ) + 1 := by
  induction t generalizing i with
  | zero => simp [rowCount_zero]
  | succ t ih =>
      rw [rowCount_step, Nat.cast_succ]
      by_cases h : (S t i).Nonempty
      · obtain ⟨j, hj⟩ := h
        have he : pooledCount S t (S t i) = rowCount S t j := by
          unfold pooledCount rowCount
          rw [poolRows_one hj (hs t i)
            ((history_frame I t).calibrated S (le_refl t) j)]
        rw [he]
        linarith only [ih j]
      · rw [Finset.not_nonempty_iff_eq_empty.mp h, pooledCount_empty]
        linarith only [Nat.cast_nonneg (α := ℝ) t]

end Counts

end FE152



namespace FE152

section TeamAverages

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The equally weighted statistic from one team of size n. -/
def teamMean (n : ℝ) (s : Finset I) (x : I → E) : E :=
  ∑ i ∈ s, (1 / n) • x i

theorem team_weights {n : ℝ} (hn : 0 < n) {s : Finset I}
    (hs : (s.card : ℝ) = n) : (∑ _i ∈ s, (1 / n)) = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul, hs, ← mul_div_assoc, mul_one, div_self hn.ne']

theorem teamMean_mem (n : ℝ) (s : Finset I) (x : I → E) {V : Submodule ℝ E}
    (hx : ∀ i ∈ s, x i ∈ V) : teamMean n s x ∈ V :=
  V.sum_mem (fun i hi => V.smul_mem _ (hx i hi))

theorem teamMean_add (n : ℝ) (s : Finset I) (x y : I → E) :
    teamMean n s (fun i => x i + y i) = teamMean n s x + teamMean n s y := by
  simp only [teamMean, smul_add, Finset.sum_add_distrib]

theorem teamMean_const {n : ℝ} (hn : 0 < n) {s : Finset I}
    (hs : (s.card : ℝ) = n) {x : I → E} {p : E} (hx : ∀ i ∈ s, x i = p) :
    teamMean n s x = p := by
  calc
    teamMean n s x = ∑ _i ∈ s, (1 / n) • p := by
      unfold teamMean
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hx i hi]
    _ = (∑ _i ∈ s, (1 / n)) • p := by rw [Finset.sum_smul]
    _ = p := by rw [team_weights hn hs, one_smul]

variable {u : E} {V : Submodule ℝ E} {e : I → E}

theorem PrivateBatch.mean_stats (hb : PrivateBatch u V e)
    {n : ℝ} (hn : 0 < n) {s : Finset I} (hs : (s.card : ℝ) = n) :
    (∀ v ∈ V, inner ℝ (teamMean n s e) v = 0) ∧
    inner ℝ u (teamMean n s e) = 1 ∧ energy (teamMean n s e) = 1 / n := by
  obtain ⟨hv, _, he⟩ := hb.weighted s (fun _ => 1 / n)
  refine ⟨hv, ?_, ?_⟩
  · rw [teamMean, inner_sum]
    refine Eq.trans ?_ (team_weights hn hs)
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [real_inner_smul_right, (hb.fresh i).loading, mul_one]
  · rw [teamMean, he]
    calc
      (∑ _i ∈ s, (1 / n)^2) = (∑ _i ∈ s, (1 / n)) * (1 / n) := by
        simp only [Finset.sum_mul, pow_two]
      _ = 1 / n := by rw [team_weights hn hs, one_mul]

theorem PrivateBatch.mean_ortho (hb : PrivateBatch u V e) (n : ℝ)
    {s r : Finset I} (hd : ∀ j ∈ r, j ∉ s) :
    inner ℝ (teamMean n s e) (teamMean n r e) = 0 := by
  unfold teamMean
  rw [sum_inner]
  refine Finset.sum_eq_zero ?_
  intro i hi
  rw [real_inner_smul_left, inner_sum]
  suffices h : (∑ j ∈ r, inner ℝ (e i) ((1 / n) • e j)) = 0 by rw [h, mul_zero]
  refine Finset.sum_eq_zero ?_
  intro j hj
  have hij : i ≠ j := by
    intro he
    subst i
    exact hd j hj hi
  rw [real_inner_smul_right, hb.ortho i j hij, mul_zero]

/-- Exact projection after all members of a team inherit a common old row. -/
theorem PrivateBatch.broadcast (hb : PrivateBatch u V e)
    {n : ℝ} (hn : 0 < n) {s : Finset I} (hs : (s.card : ℝ) = n)
    {p : E} (hp : p ∈ V) (hc : inner ℝ u p = energy p)
    {y : I → E} (hy : ∀ i ∈ s, y i = p) :
    poolRows u (fun i => y i + e i) s =
      ((energy p + 1) / (energy p + 1 / n)) • (p + teamMean n s e) := by
  have hden : 0 < energy p + 1 / n :=
    add_pos_of_nonneg_of_pos (energy_nonneg p) (one_div_pos.mpr hn)
  have hm : teamMean n s (fun i => y i + e i) = p + teamMean n s e := by
    rw [teamMean_add, teamMean_const hn hs hy]
  have hfp : inner ℝ (teamMean n s e) p = 0 := (hb.mean_stats hn hs).1 p hp
  apply (poolRows_spec u (fun i => y i + e i) s).unique
  constructor
  · apply Submodule.smul_mem
    rw [← hm]
    exact teamMean_mem n s _ (fun i hi => row_mem _ hi)
  · apply rowSpan_agree
    intro i hi
    have hpe : inner ℝ p (e i) = 0 :=
      (show inner ℝ p (e i) = inner ℝ (e i) p from real_inner_comm _ _).trans
        ((hb.fresh i).perp p hp)
    have hfe : inner ℝ (teamMean n s e) (e i) = 1 / n :=
      (hb.weighted s (fun _ => 1 / n)).2.1 i hi
    simp only [hy i hi, real_inner_smul_left, inner_add_left, inner_add_right,
      hpe, hfp, hfe, hc, (hb.fresh i).loading, zero_add, add_zero]
    rw [← mul_add]
    exact div_mul_cancel₀ (energy p + 1) hden.ne'

end TeamAverages

/-- Growth of the pooled count in a team with a common inherited statistic. -/
theorem broadcast_factor {n Q : ℝ} (hn : 1 ≤ n) (hq : n ≤ Q) :
    let b := (Q + 1) / (Q + 1 / n)
    1 ≤ b ∧ Q + (2 - 1 / n) ≤ b^2 * (Q + 1 / n) ∧
      b^2 * (Q + 1 / n) ≤ Q + 2 := by
  let b := (Q + 1) / (Q + 1 / n)
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hd : 0 < 1 / n := one_div_pos.mpr hn0
  have hd1 : 1 / n ≤ 1 := (div_le_iff₀ hn0).mpr (by simpa using hn)
  have hden : 0 < Q + 1 / n := add_pos (lt_of_lt_of_le hn0 hq) hd
  have hb : b * (Q + 1 / n) = Q + 1 := div_mul_cancel₀ _ hden.ne'
  have hid : b^2 * (Q + 1 / n) - (Q + (2 - 1 / n)) =
      (1 - 1 / n)^2 / (Q + 1 / n) := by
    apply (eq_div_iff hden.ne').mpr
    have ht : b^2 * (Q + 1 / n) * (Q + 1 / n) = (Q + 1)^2 := by
      rw [mul_assoc, ← pow_two, ← mul_pow, hb]
    rw [sub_mul, ht]
    ring
  have hsq : (1 - 1 / n)^2 ≤ 1 := by
    rw [pow_two]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hd1) (sub_le_self _ hd.le)).trans
      (sub_le_self _ hd.le)
  have hlarge : 1 ≤ (1 / n) * (Q + 1 / n) := by
    calc
      1 = (1 / n) * n := (div_mul_cancel₀ _ hn0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hq.trans (le_add_of_nonneg_right hd.le)) hd.le
  have hupper : (1 - 1 / n)^2 / (Q + 1 / n) ≤ 1 / n :=
    (div_le_iff₀ hden).mpr (hsq.trans hlarge)
  have hlower := div_nonneg (sq_nonneg (1 - 1 / n)) hden.le
  change 1 ≤ b ∧ Q + (2 - 1 / n) ≤ b^2 * (Q + 1 / n) ∧
    b^2 * (Q + 1 / n) ≤ Q + 2
  refine ⟨(le_div_iff₀ hden).mpr ?_, ?_, ?_⟩
  · linarith only [hd1]
  · linarith only [hid, hlower]
  · linarith only [hid, hupper]

section SplitGeometry

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- During a block, a is the first team's average and p is the second
team's pooled row. The last field tracks a rescaling that cancels the
inherited history while keeping the fresh energy small. -/
structure SplitInfo (u a p : E) (n R j : ℝ) : Prop where
  cal : inner ℝ u p = energy p
  load : inner ℝ u a = R + j
  low : R + (2 - 1 / n) * j ≤ energy p
  high : energy p ≤ R + 2 * j
  cross : (inner ℝ a p)^2 ≤ R * energy p
  near : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ energy (a - c • p) ≤ 2 * j * (1 / n)

variable {u a p f g : E} {n R j : ℝ} {V : Submodule ℝ E}

theorem SplitInfo.initial (hc : inner ℝ u p = energy p) (n : ℝ) :
    SplitInfo u p p n (energy p) 0 := by
  refine ⟨hc, ?_, ?_, ?_, ?_, 1, zero_le_one, le_rfl, ?_⟩
  · simpa using hc
  · simp
  · simp
  · exact (pow_two (inner ℝ p p)).le
  · simp [energy]

theorem SplitInfo.ge (hs : SplitInfo u a p n R j) (hn : 1 ≤ n)
    (hR : n ≤ R) (hj : 0 ≤ j) : n ≤ energy p := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hd : 1 / n ≤ 1 := (div_le_iff₀ hn0).mpr (by simpa using hn)
  have hstep : 0 ≤ 2 - 1 / n := by linarith only [hd]
  exact hR.trans ((le_add_of_nonneg_right (mul_nonneg hstep hj)).trans hs.low)

/-- The rescaled contrast grows by at most two team-average private
energies in one step, even when the second team amplifies its statistic. -/
theorem contrast_step {b : ℝ} (hn : 0 < n) (hb : 1 ≤ b)
    (ha : a ∈ V) (hp : p ∈ V)
    (hf : ∀ v ∈ V, inner ℝ f v = 0) (hg : ∀ v ∈ V, inner ℝ g v = 0)
    (hff : energy f = 1 / n) (hgg : energy g = 1 / n) (hfg : inner ℝ f g = 0)
    (hnear : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ energy (a - c • p) ≤ 2 * j * (1 / n)) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
      energy (a + f - d • (b • (p + g))) ≤ 2 * (j + 1) * (1 / n) := by
  obtain ⟨c, hc0, hc1, hclose⟩ := hnear
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hmem : a - c • p ∈ V := V.sub_mem ha (V.smul_mem c hp)
  have hperp : inner ℝ (a - c • p) (f - c • g) = 0 := by
    calc
      _ = inner ℝ (f - c • g) (a - c • p) := real_inner_comm _ _
      _ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, hf _ hmem, hg _ hmem]
        ring
  have hc2 : c^2 ≤ 1 := by
    rw [pow_two]
    exact (mul_le_of_le_one_right hc0 hc1).trans hc1
  have hmul := mul_le_mul_of_nonneg_right hc2 (one_div_pos.mpr hn).le
  refine ⟨c / b, div_nonneg hc0 hb0.le, (div_le_iff₀ hb0).mpr ?_, ?_⟩
  · simpa using hc1.trans hb
  · rw [smul_smul, div_mul_cancel₀ _ hb0.ne', smul_add, add_sub_add_comm,
      energy_add, hperp, energy_sub f, energy_smul, hff, hgg,
      real_inner_smul_right, hfg]
    linarith only [hclose, hmul]

/-- One block step using only the preceding rows. Reindexing the first
team is handled separately, so the old rows y can include any matching. -/
theorem PrivateBatch.split_step {e y : I → E} (hb : PrivateBatch u V e)
    {s r : Finset I} (hn : 1 ≤ n) (hR : n ≤ R) (hj : 0 ≤ j)
    (hsize : (s.card : ℝ) = n) (hrsize : (r.card : ℝ) = n)
    (hd : ∀ i ∈ r, i ∉ s) (hy : ∀ i, y i ∈ V) (hp : p ∈ V)
    (hyr : ∀ i ∈ r, y i = p) (hs : SplitInfo u (teamMean n s y) p n R j) :
    SplitInfo u (teamMean n s (fun i => y i + e i))
      (poolRows u (fun i => y i + e i) r) n R (j + 1) := by
  let a := teamMean n s y
  let f := teamMean n s e
  let g := teamMean n r e
  let b := (energy p + 1) / (energy p + 1 / n)
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hR0 : 0 ≤ R := hn0.le.trans hR
  have ha : a ∈ V := teamMean_mem n s y (fun i _ => hy i)
  have hf : (∀ v ∈ V, inner ℝ f v = 0) ∧ inner ℝ u f = 1 ∧ energy f = 1 / n :=
    hb.mean_stats hn0 hsize
  have hg : (∀ v ∈ V, inner ℝ g v = 0) ∧ inner ℝ u g = 1 ∧ energy g = 1 / n :=
    hb.mean_stats hn0 hrsize
  have hfg : inner ℝ f g = 0 := hb.mean_ortho n hd
  have hpg : inner ℝ p g = 0 :=
    (show inner ℝ p g = inner ℝ g p from real_inner_comm _ _).trans (hg.1 p hp)
  have hag : inner ℝ a g = 0 :=
    (show inner ℝ a g = inner ℝ g a from real_inner_comm _ _).trans (hg.1 a ha)
  have hform : poolRows u (fun i => y i + e i) r = b • (p + g) :=
    hb.broadcast hn0 hrsize hp hs.cal hyr
  have hcal := (poolRows_spec u (fun i => y i + e i) r).calibrated
  rw [hform] at hcal
  have hq : energy (b • (p + g)) = b^2 * (energy p + 1 / n) := by
    rw [energy_smul, energy_add, hg.2.2, hpg, mul_zero, add_zero]
  obtain ⟨hb1, hlo, hhi⟩ : 1 ≤ b ∧
      energy p + (2 - 1 / n) ≤ b^2 * (energy p + 1 / n) ∧
      b^2 * (energy p + 1 / n) ≤ energy p + 2 :=
    broadcast_factor hn (hs.ge hn hR hj)
  rw [hform, teamMean_add]
  change SplitInfo u (a + f) (b • (p + g)) n R (j + 1)
  refine ⟨hcal, ?_, ?_, ?_, ?_, ?_⟩
  · have hload : inner ℝ u a = R + j := hs.load
    rw [inner_add_right, hload, hf.2.1, add_assoc]
  · rw [hq]
    linarith only [hs.low, hlo]
  · rw [hq]
    linarith only [hs.high, hhi]
  · rw [hq]
    simp only [real_inner_smul_right, inner_add_left, inner_add_right,
      hag, hf.1 p hp, hfg, mul_zero, add_zero]
    rw [mul_pow]
    have hcross : (inner ℝ a p)^2 ≤ R * (energy p + 1 / n) :=
      hs.cross.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (one_div_pos.mpr hn0).le) hR0)
    calc
      _ ≤ b^2 * (R * (energy p + 1 / n)) :=
        mul_le_mul_of_nonneg_left hcross (sq_nonneg b)
      _ = _ := by ring
  · exact contrast_step hn0 hb1 ha hp hf.1 hg.1 hf.2.2 hg.2.2 hfg hs.near

end SplitGeometry

/-- Scalar part of the recovery argument. The quadratic comparison is
valid for all signed weights k. Its explicit test weight avoids any
division by the norm of the contrast. -/
theorem split_bonus {n R j C D Q P : ℝ} (hn : 0 < n) (hR : 0 ≤ R) (hj : 0 < j)
    (hQ : R + (2 - 1 / n) * j ≤ Q) (hC : C^2 ≤ R * (R + 2 * j))
    (hD : D ≤ 2 * j * (1 / n))
    (h : ∀ k : ℝ, 2 * k * (R + j - C) - k^2 * D ≤ P - Q) :
    1 + R / j + 1 - 1 / n + n / (8 * (1 + R / j)^2) ≤ P / j := by
  let y := 1 + R / j
  have hy : 0 < y := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hR hj.le)
  have hyj : y * j = R + j := by
    unfold y
    rw [add_mul, one_mul, div_mul_cancel₀ _ hj.ne', add_comm]
  have hgap : j / (2 * y) ≤ R + j - C := by
    have hden : 0 < 2 * (R + j) :=
      mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hR hj)
    have he : j / (2 * y) = j^2 / (2 * (R + j)) := by
      rw [← hyj]
      field_simp [hy.ne', hj.ne'] <;> ring
    rw [he]
    apply (div_le_iff₀ hden).mpr
    linarith only [sq_nonneg (R + j - C), hC]
  let k := n / (4 * y)
  have hk : 0 < k := div_pos hn (mul_pos (by norm_num) hy)
  have htest : 2 * k * (j / (2 * y)) - k^2 * (2 * j * (1 / n)) =
      (n / (8 * y^2)) * j := by
    unfold k
    field_simp [hn.ne', hy.ne'] <;> ring
  have hgain : (n / (8 * y^2)) * j ≤ P - Q := by
    rw [← htest]
    apply le_trans _ (h k)
    exact sub_le_sub (mul_le_mul_of_nonneg_left hgap (mul_nonneg (by norm_num) hk.le))
      (mul_le_mul_of_nonneg_left hD (sq_nonneg k))
  apply (le_div_iff₀ hj).mpr
  change (y + 1 - 1 / n + n / (8 * y^2)) * j ≤ P
  linarith only [hgain, hQ, hyj]

section SplitPooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The full cohort can test a contrast between the two team summaries.
The old common evidence is retained through the calibrated row p. -/
theorem SplitInfo.pooled {u a p z : E} {V : Submodule ℝ E} {n R j : ℝ}
    (hs : SplitInfo u a p n R j) (hn : 1 ≤ n) (hR : n ≤ R) (hj : 0 < j)
    (hz : IsPool u V z) (ha : a ∈ V) (hp : p ∈ V) :
    n ≤ energy z ∧
    1 + R / j + 1 - 1 / n + n / (8 * (1 + R / j)^2) ≤ energy z / j := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hR0 : 0 ≤ R := hn0.le.trans hR
  refine ⟨(hs.ge hn hR hj.le).trans (hz.dominates hp hs.cal), ?_⟩
  obtain ⟨c, _, _, hd⟩ := hs.near
  have hc : (inner ℝ a p)^2 ≤ R * (R + 2 * j) :=
    hs.cross.trans (mul_le_mul_of_nonneg_left hs.high hR0)
  apply split_bonus hn0 hR0 hj hs.low hc hd
  intro k
  have hzero : inner ℝ (z - p) p = 0 := by
    rw [inner_sub_left, hz.agrees p hp, hs.cal]
    exact sub_self _
  have hwa : inner ℝ (z - p) (a - c • p) = R + j - inner ℝ a p := by
    rw [inner_sub_right, real_inner_smul_right, hzero, inner_sub_left,
      hz.agrees a ha, hs.load,
      show inner ℝ p a = inner ℝ a p from real_inner_comm _ _]
    ring
  have hquad := energy_nonneg ((z - p) - k • (a - c • p))
  rw [energy_sub, energy_smul, real_inner_smul_right, hwa, energy_sub z,
    hz.agrees p hp, hs.cal] at hquad
  linarith only [hquad]

end SplitPooling

/-- A reset at index t means the entire cohort in economic generation
t+1 is observed by the next generation. -/
def ResetDate (t : ℕ) : Prop := ∃ k : ℕ, t + 1 = 2^k

theorem ResetDate.interior {t j : ℕ} (ht : ResetDate t) (hj : 0 < j)
    (hjt : j < t + 1) : ¬ ResetDate (t + j) := by
  obtain ⟨k, hk⟩ := ht
  rintro ⟨m, hm⟩
  by_cases hmk : m ≤ k
  · have hh : (2 : ℕ)^m ≤ 2^k := Nat.pow_le_pow_right (by decide) hmk
    omega
  · have hkm : k + 1 ≤ m := by omega
    have hh : (2 : ℕ)^(k + 1) ≤ 2^m := Nat.pow_le_pow_right (by decide) hkm
    rw [pow_succ] at hh
    omega

theorem reset_cover (m : ℕ) (hm : 0 < m) :
    ∃ t j : ℕ, ResetDate t ∧ 0 < j ∧ j ≤ t + 1 ∧ m = t + j := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hz : m = 0
      · subst m
        exact ⟨0, 1, ⟨0, rfl⟩, by decide, by decide, rfl⟩
      obtain ⟨t, j, ht, hj, hjt, he⟩ := ih (by omega)
      by_cases hend : j = t + 1
      · have hnext : ResetDate m := by
          obtain ⟨k, hk⟩ := ht
          refine ⟨k + 1, ?_⟩
          rw [pow_succ]
          omega
        exact ⟨m, 1, hnext, by decide, by omega, rfl⟩
      · exact ⟨t, j + 1, ht, by omega, by omega, by omega⟩

/-- Two disjoint equally large teams. The matching on the first team
may be any permutation, including a cyclic predecessor matching. -/
structure Teams (I : Type*) where
  left : Finset I
  right : Finset I
  same : right.card = left.card
  separate : ∀ i ∈ right, i ∉ left
  route : I → I
  perm : Set.BijOn route (↑left : Set I) (↑left : Set I)

section TeamSchedule

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Teams.reindex (D : Teams I) (n : ℝ) {x y : I → E}
    (hy : ∀ i ∈ D.left, y i = x (D.route i)) :
    teamMean n D.left y = teamMean n D.left x := by
  unfold teamMean
  refine Finset.sum_bij (fun i _ => D.route i) ?_ ?_ ?_ ?_
  · intro i hi
    exact D.perm.1 hi
  · intro i hi j hj he
    exact D.perm.2.1 hi hj he
  · intro j hj
    obtain ⟨i, hi, he⟩ := D.perm.2.2 hj
    exact ⟨i, hi, he⟩
  · intro i hi
    rw [hy i hi]

variable [Fintype I] [DecidableEq I]

def Teams.lists (D : Teams I) : Schedule I := by
  classical
  exact fun t i => if ResetDate t then Finset.univ else
    if i ∈ D.left then {D.route i} else D.right

theorem Teams.lists_nonempty (D : Teams I) (hr : D.right.Nonempty) (t : ℕ) (i : I) :
    (D.lists t i).Nonempty := by
  by_cases ht : ResetDate t
  · obtain ⟨j, _⟩ := hr
    exact ⟨j, by simp [Teams.lists, ht]⟩
  by_cases hi : i ∈ D.left
  · exact ⟨D.route i, by simp [Teams.lists, ht, hi]⟩
  · simpa [Teams.lists, ht, hi] using hr

/-- At every date of a block, every position keeps at least the initial
pooled count plus one new signal per intervening generation. -/
theorem Teams.individual (D : Teams I) (hr : D.right.Nonempty)
    {t : ℕ} (ht : ResetDate t) (j : ℕ) (hj : 0 < j) (i : I) :
    pooledCount D.lists t Finset.univ + (j : ℝ) ≤ rowCount D.lists (t + j) i := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
      by_cases hz : j = 0
      · subst j
        simp [rowCount_step, Teams.lists, ht]
      obtain ⟨k, hk⟩ := D.lists_nonempty hr (t + j) i
      have he := count_edge D.lists (t + j) hk
      rw [Nat.cast_succ, ← Nat.add_assoc t j 1]
      linarith only [ih (by omega) k, he]

/-- Induction in a single finite history. The first step shares the
previous whole-cohort pool. Subsequent steps use the two distinct lists. -/
theorem SignalFrame.split_block {u : E} {e : ℕ → I → E} {T : ℕ}
    (hf : SignalFrame u e T) (D : Teams I) {n : ℝ}
    (hsize : (D.left.card : ℝ) = n) (hn : 1 ≤ n)
    {t : ℕ} (ht : ResetDate t) (hR : n ≤ pooledCount D.lists t Finset.univ)
    {j : ℕ} (hj : 0 < j) (hjt : j ≤ t + 1) (hT : t + j ≤ T) :
    SplitInfo u (teamMean n D.left (networkRows D.lists u e (t + j)))
      (poolRows u (networkRows D.lists u e (t + j)) D.right)
      n (pooledCount D.lists t Finset.univ) (j : ℝ) := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hrsize : (D.right.card : ℝ) = n := by rw [D.same, hsize]
  induction j with
  | zero => omega
  | succ j ih =>
      have htj : t + j ≤ T := by omega
      let x := networkRows D.lists u e (t + j)
      let y := fun i => poolRows u x (D.lists (t + j) i)
      have hy : ∀ i, y i ∈ rowSpan x Finset.univ := by
        intro i
        exact rowSpan_mono x (Finset.subset_univ (D.lists (t + j) i))
          (poolRows_spec u x _).mem
      obtain ⟨p, hp, hyr, hs⟩ : ∃ p ∈ rowSpan x Finset.univ,
          (∀ i ∈ D.right, y i = p) ∧
          SplitInfo u (teamMean n D.left y) p n
            (pooledCount D.lists t Finset.univ) (j : ℝ) := by
        by_cases hjz : j = 0
        · let p := poolRows u x Finset.univ
          have hstart : ResetDate (t + j) := by simpa [hjz] using ht
          have hreset : ∀ i, y i = p := by
            intro i
            simp [y, p, Teams.lists, hstart]
          have hp0 : pooledCount D.lists t Finset.univ = energy p := by
            dsimp only [p, x]
            rw [hjz, Nat.add_zero]
            exact hf.pooledCount_eq D.lists (by omega) _
          refine ⟨p, (poolRows_spec u x Finset.univ).mem, fun i _ => hreset i, ?_⟩
          have hm : teamMean n D.left y = p :=
            teamMean_const hn0 hsize (fun i _ => hreset i)
          have hj0 : (j : ℝ) = 0 := by simp [hjz]
          rw [hm, hp0, hj0]
          exact SplitInfo.initial (poolRows_spec u x Finset.univ).calibrated n
        · have hno : ¬ ResetDate (t + j) := ht.interior (by omega) (by omega)
          have hleft : ∀ i ∈ D.left, y i = x (D.route i) := by
            intro i hi
            have he : D.lists (t + j) i = {D.route i} := by
              simp [Teams.lists, hno, hi]
            unfold y
            rw [he]
            exact poolRows_one (Finset.mem_singleton_self _) (by simp)
              (hf.calibrated D.lists htj _)
          refine ⟨poolRows u x D.right,
            rowSpan_mono x (Finset.subset_univ D.right) (poolRows_spec u x D.right).mem,
            ?_, ?_⟩
          · intro i hi
            simp [y, Teams.lists, hno, D.separate i hi]
          · rw [D.reindex n hleft]
            exact ih (by omega) (by omega) htj
      have hb := hf.batch D.lists (show t + j + 1 ≤ T from hT) Finset.univ
      rw [Nat.cast_succ, ← Nat.add_assoc t j 1, networkRows]
      exact hb.split_step hn hR (Nat.cast_nonneg j) hsize hrsize D.separate hy hp hyr hs

/-- At the endpoint, both summaries are available in the whole cohort's
span. This is the normalized block gain used by both numerical examples. -/
theorem Teams.block_gain (D : Teams I) {n : ℝ}
    (hsize : (D.left.card : ℝ) = n) (hn : 1 ≤ n)
    {t : ℕ} (ht : ResetDate t) (hR : n ≤ pooledCount D.lists t Finset.univ) :
    n ≤ pooledCount D.lists (t + (t + 1)) Finset.univ ∧
    1 + pooledCount D.lists t Finset.univ / ((t + 1 : ℕ) : ℝ) + 1 - 1 / n +
      n / (8 * (1 + pooledCount D.lists t Finset.univ / ((t + 1 : ℕ) : ℝ))^2) ≤
      pooledCount D.lists (t + (t + 1)) Finset.univ / ((t + 1 : ℕ) : ℝ) := by
  let T := t + (t + 1)
  let u := stateVector I T
  let e := privateVector I T
  let x := networkRows D.lists u e T
  have hf : SignalFrame u e T := history_frame I T
  have hs := hf.split_block D hsize hn ht hR (Nat.succ_pos t) (le_refl (t + 1))
    (le_refl T)
  have ha : teamMean n D.left x ∈ rowSpan x Finset.univ :=
    teamMean_mem n D.left x (fun i _ => row_mem x (Finset.mem_univ i))
  have hp : poolRows u x D.right ∈ rowSpan x Finset.univ :=
    rowSpan_mono x (Finset.subset_univ D.right) (poolRows_spec u x D.right).mem
  have hj : 0 < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
  exact hs.pooled hn hR hj (poolRows_spec u x Finset.univ) ha hp

/-- Renewal of the pooled invariant at every power of two. -/
theorem Teams.at_resets (D : Teams I) {n c : ℝ}
    (hsize : (D.left.card : ℝ) = n) (hn : 1 ≤ n) (hcn : c ≤ n)
    (gain : ∀ y : ℝ, 0 < y → 2 * c ≤ y + 1 - 1 / n + n / (8 * y^2))
    {t : ℕ} (ht : ResetDate t) :
    n ≤ pooledCount D.lists t Finset.univ ∧
      c * ((t : ℝ) + 1) ≤ pooledCount D.lists t Finset.univ := by
  obtain ⟨k, hk⟩ := ht
  induction k generalizing t with
  | zero =>
      rw [pow_zero] at hk
      have ht0 : t = 0 := by omega
      subst t
      have hK : n ≤ (Fintype.card I : ℝ) := by
        rw [← hsize]
        exact Nat.cast_le.mpr (Finset.card_le_univ D.left)
      rw [pooledCount_zero, Finset.card_univ]
      exact ⟨hK, by simpa using hcn.trans hK⟩
  | succ k ih =>
      have hpow : 0 < (2 : ℕ)^k := pow_pos (by decide) _
      let q : ℕ := 2^k - 1
      have hq : q + 1 = 2^k := by unfold q; omega
      rw [pow_succ] at hk
      have he : t = q + (q + 1) := by omega
      obtain ⟨hold, _⟩ := ih hq
      obtain ⟨hnext, hbonus⟩ := D.block_gain hsize hn ⟨k, hq⟩ hold
      have hpos : 0 < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos q)
      have hge : 0 ≤ pooledCount D.lists q Finset.univ :=
        (zero_le_one.trans hn).trans hold
      have hc := gain _ (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hge hpos.le))
      have hratio := (le_div_iff₀ hpos).mp (hc.trans hbonus)
      rw [he]
      refine ⟨hnext, ?_⟩
      rw [Nat.cast_add, Nat.cast_succ]
      rw [Nat.cast_succ] at hratio
      linarith only [hratio]

/-- Uniform geometric rate at every recurring position after initialization. -/
theorem Teams.uniform (D : Teams I) {n c : ℝ}
    (hsize : (D.left.card : ℝ) = n) (hn : 1 ≤ n) (hc : 1 ≤ c) (hcn : c ≤ n)
    (gain : ∀ y : ℝ, 0 < y → 2 * c ≤ y + 1 - 1 / n + n / (8 * y^2))
    (m : ℕ) (hm : 0 < m) (i : I) :
    (c + 1) / 2 ≤ rowCount D.lists m i / ((m : ℝ) + 1) := by
  have hrsize : (0 : ℝ) < (D.right.card : ℝ) := by
    rw [D.same, hsize]
    exact lt_of_lt_of_le zero_lt_one hn
  have hr : D.right.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hrsize)
  obtain ⟨t, j, ht, hj, hjt, rfl⟩ := reset_cover m hm
  have hpool := (D.at_resets hsize hn hcn gain ht).2
  have hind := D.individual hr ht j hj i
  have hjle : (j : ℝ) ≤ (t : ℝ) + 1 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr hjt
  have hprod := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hjle)
  have hden : 0 < ((t + j : ℕ) : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  apply (le_div_iff₀ hden).mpr
  rw [Nat.cast_add]
  linarith only [hpool, hind, hprod]

end TeamSchedule

section ConcreteTeams

def firstGroup (n : ℕ) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.image Sum.inl

def secondGroup (n : ℕ) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.image Sum.inr

theorem firstGroup_card (n : ℕ) : (firstGroup n).card = n := by
  unfold firstGroup
  rw [Finset.card_image_of_injective _ (by intro i j h; exact Sum.inl.inj h)]
  simp

theorem secondGroup_card (n : ℕ) : (secondGroup n).card = n := by
  unfold secondGroup
  rw [Finset.card_image_of_injective _ (by intro i j h; exact Sum.inr.inj h)]
  simp

def twoTeams (n : ℕ) (σ : Equiv.Perm (Fin n)) : Teams (Fin n ⊕ Fin n) where
  left := firstGroup n
  right := secondGroup n
  same := (secondGroup_card n).trans (firstGroup_card n).symm
  separate := by
    intro i hi h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, he⟩ := Finset.mem_image.mp h
    cases he
  route := Sum.map σ id
  perm := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change x ∈ firstGroup n at hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨σ i, Finset.mem_univ _, rfl⟩
    · intro x hx y hy he
      change x ∈ firstGroup n at hx
      change y ∈ firstGroup n at hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      have h : (Sum.inl (σ i) : Fin n ⊕ Fin n) = Sum.inl (σ j) := he
      rw [σ.injective (Sum.inl.inj h)]
    · intro x hx
      change x ∈ firstGroup n at hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨Sum.inl (σ.symm i), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨σ.symm i, Finset.mem_univ _, rfl⟩
      · change (Sum.inl (σ (σ.symm i)) : Fin n ⊕ Fin n) = Sum.inl i
        rw [σ.apply_symm_apply]

/-- The 298-position row-count guarantee, with no asymptotic slack. -/
theorem geometric_298 (σ : Equiv.Perm (Fin 149)) :
    Fintype.card (Fin 149 ⊕ Fin 149) = 298 ∧
    ∀ t : ℕ, 0 < t → ∀ i : Fin 149 ⊕ Fin 149,
      200005 / 100000 ≤ rowCount (twoTeams 149 σ).lists t i / ((t : ℝ) + 1) := by
  constructor
  · norm_num [Fintype.card_sum]
  intro t ht i
  have hsize : ((twoTeams 149 σ).left.card : ℝ) = 149 := by
    change ((firstGroup 149).card : ℝ) = 149
    rw [firstGroup_card]
    norm_num
  have h := (twoTeams 149 σ).uniform (c := 30001 / 10000) hsize
    (by norm_num) (by norm_num) (by norm_num)
    (by intro y hy; linarith only [block_149 hy]) t ht i
  linarith only [h]

/-- The 600-position row-count guarantee for the same family of schedules. -/
theorem geometric_600 (σ : Equiv.Perm (Fin 300)) :
    Fintype.card (Fin 300 ⊕ Fin 300) = 600 ∧
    ∀ t : ℕ, 0 < t → ∀ i : Fin 300 ⊕ Fin 300,
      9 / 4 ≤ rowCount (twoTeams 300 σ).lists t i / ((t : ℝ) + 1) := by
  constructor
  · norm_num [Fintype.card_sum]
  intro t ht i
  have hsize : ((twoTeams 300 σ).left.card : ℝ) = 300 := by
    change ((firstGroup 300).card : ℝ) = 300
    rw [firstGroup_card]
    norm_num
  have h := (twoTeams 300 σ).uniform (c := 7 / 2) hsize
    (by norm_num) (by norm_num) (by norm_num)
    (by intro y hy; linarith only [block_300 hy]) t ht i
  linarith only [h]

end ConcreteTeams

end FE152



namespace FE152

section BayesianReports

/-- Posterior reporting as a function of the scalar Gaussian statistic. -/
def posteriorReport (P : Parameters) (z : ℝ) : ℝ :=
  P.prior * Real.exp (2 * z / P.sigma^2) /
    (P.prior * Real.exp (2 * z / P.sigma^2) + (1 - P.prior))

/-- Reported log odds with the prior log odds removed. -/
def logEvidence (P : Parameters) (a : ℝ) : ℝ :=
  Real.log (a / (1 - a)) - Real.log (P.prior / (1 - P.prior))

def decodeReport (P : Parameters) (a : ℝ) : ℝ :=
  logEvidence P a * P.sigma^2 / 2

theorem posteriorReport_interior (P : Parameters) (z : ℝ) :
    posteriorReport P z ∈ Set.Ioo (0 : ℝ) 1 := by
  let w := P.prior * Real.exp (2 * z / P.sigma^2)
  have hw : 0 < w := mul_pos P.prior_pos (Real.exp_pos _)
  have hb : 0 < 1 - P.prior := sub_pos.mpr P.prior_lt_one
  have hd := add_pos hw hb
  change w / (w + (1 - P.prior)) ∈ Set.Ioo (0 : ℝ) 1
  refine ⟨div_pos hw hd, (div_lt_iff₀ hd).mpr ?_⟩
  rw [one_mul]
  exact lt_add_of_pos_right _ hb

theorem binary_odds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / (a + b)) / (1 - a / (a + b)) = a / b := by
  have hd := add_pos ha hb
  have he : 1 - a / (a + b) = b / (a + b) := by
    field_simp [hd.ne'] <;> ring
  rw [he]
  field_simp [hd.ne', hb.ne'] <;> ring

theorem posteriorReport_logEvidence (P : Parameters) (z : ℝ) :
    logEvidence P (posteriorReport P z) = 2 * z / P.sigma^2 := by
  have hb : 0 < 1 - P.prior := sub_pos.mpr P.prior_lt_one
  have he : P.prior * Real.exp (2 * z / P.sigma^2) / (1 - P.prior) =
      P.prior / (1 - P.prior) * Real.exp (2 * z / P.sigma^2) := by ring
  unfold logEvidence posteriorReport
  rw [binary_odds (mul_pos P.prior_pos (Real.exp_pos _)) hb, he,
    Real.log_mul (div_pos P.prior_pos hb).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem decode_posteriorReport (P : Parameters) (z : ℝ) :
    decodeReport P (posteriorReport P z) = z := by
  rw [decodeReport, posteriorReport_logEvidence,
    div_mul_cancel₀ _ (pow_pos P.sigma_pos 2).ne']
  ring

theorem posteriorReport_injective (P : Parameters) :
    Function.Injective (posteriorReport P) := by
  intro x y h
  have he := congrArg (decodeReport P) h
  simpa only [decode_posteriorReport] using he

/-- Binary Bayes update from the two state-conditional likelihoods. -/
def binaryBayes (P : Parameters) (positive negative : ℝ) : ℝ :=
  P.prior * positive / (P.prior * positive + (1 - P.prior) * negative)

theorem binaryBayes_scaled (P : Parameters) (z : ℝ) {w : ℝ} (hw : 0 < w) :
    binaryBayes P (w * Real.exp (2 * z / P.sigma^2)) w = posteriorReport P z := by
  have he : P.prior * (w * Real.exp (2 * z / P.sigma^2)) =
      P.prior * Real.exp (2 * z / P.sigma^2) * w := by ring
  rw [binaryBayes, posteriorReport, he, ← add_mul]
  exact mul_div_mul_right _ _ hw.ne'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exponential factor in a spherical Gaussian density on the
observation subspace, with projected observation v and projected mean m. -/
def gaussianKernel (P : Parameters) (v m : E) : ℝ :=
  Real.exp (-energy (v - m) / (2 * P.sigma^2))

variable {u s v x e : E} {V : Submodule ℝ E}

/-- Cancellation of the Gaussian quadratic terms in the observation
subspace. Both the data and the state loading are projected. -/
theorem gaussian_likelihood_ratio (P : Parameters) (hx : IsPool u V x)
    (hv : IsPool s V v) :
    gaussianKernel P v x = gaussianKernel P v (-x) *
      Real.exp (2 * inner ℝ s x / P.sigma^2) := by
  rw [gaussianKernel, gaussianKernel, sub_neg_eq_add, energy_sub, energy_add,
    hv.agrees x hx.mem, ← Real.exp_add]
  apply congrArg Real.exp
  field_simp [(pow_pos P.sigma_pos 2).ne'] <;> ring

/-- Any common positive Gaussian density normalizer cancels from Bayes'
formula, for every admissible prior and standard deviation. -/
theorem gaussian_bayes (P : Parameters) (hx : IsPool u V x)
    (hv : IsPool s V v) {C : ℝ} (hC : 0 < C) :
    binaryBayes P (C * gaussianKernel P v x) (C * gaussianKernel P v (-x)) =
      posteriorReport P (inner ℝ s x) := by
  have hw : 0 < C * gaussianKernel P v (-x) := mul_pos hC (Real.exp_pos _)
  rw [gaussian_likelihood_ratio P hx hv, ← mul_assoc]
  exact binaryBayes_scaled P _ hw

/-- Projection of arbitrary realized data, including the privately
observed coordinate. Its coefficient is the realized private signal. -/
theorem IsPool.with_data (hv : IsPool s V v) (he : Fresh u V e) :
    IsPool s (V ⊔ Submodule.span ℝ ({e} : Set E)) (v + (inner ℝ s e) • e) := by
  constructor
  · exact Submodule.mem_sup.mpr ⟨v, hv.mem, (inner ℝ s e) • e,
      Submodule.mem_span_singleton.mpr ⟨inner ℝ s e, rfl⟩, rfl⟩
  · intro y hy
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hve : inner ℝ v e = 0 :=
      (show inner ℝ v e = inner ℝ e v from real_inner_comm _ _).trans (he.perp v hv.mem)
    have hee : inner ℝ e e = 1 := he.unit_energy
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hv.agrees w hw, he.perp w hw, hve, hee]
    ring

end BayesianReports

section NetworkInformation

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The information subspace includes the private coordinate and precisely
the preceding statistics selected by the deterministic observation list. -/
def informationSpace (S : Schedule I) (u : E) (e : ℕ → I → E) (t : ℕ) (i : I) :
    Submodule ℝ E :=
  rowSpan (networkRows S u e (t - 1)) (observations S t i) ⊔
    Submodule.span ℝ ({e t i} : Set E)

def projectedData (S : Schedule I) (u : E) (e : ℕ → I → E) (s : E) (t : ℕ) (i : I) : E :=
  poolRows s (networkRows S u e (t - 1)) (observations S t i) +
    (inner ℝ s (e t i)) • e t i

variable {u : E} {e : ℕ → I → E} {T : ℕ}

theorem SignalFrame.observation_fresh (hf : SignalFrame u e T) (S : Schedule I)
    {t : ℕ} (ht : t ≤ T) (i : I) :
    Fresh u (rowSpan (networkRows S u e (t - 1)) (observations S t i)) (e t i) := by
  have h := (hf.atTime t ht).fresh i
  refine ⟨h.unit_energy, h.loading, rowSpan_perp ?_⟩
  intro j hj
  cases t with
  | zero => simp [observations] at hj
  | succ t => exact hf.future S (Nat.lt_succ_self t) ht i j

theorem SignalFrame.information_pool (hf : SignalFrame u e T) (S : Schedule I)
    {t : ℕ} (ht : t ≤ T) (i : I) :
    IsPool u (informationSpace S u e t i) (networkRows S u e t i) := by
  have h := (poolRows_spec u (networkRows S u e (t - 1))
    (observations S t i)).with_private (hf.observation_fresh S ht i)
  cases t with
  | zero =>
      simp only [observations, poolRows_empty, zero_add] at h
      rw [networkRows]
      exact h
  | succ t =>
      rw [networkRows]
      exact h

theorem SignalFrame.data_pool (hf : SignalFrame u e T) (S : Schedule I)
    {t : ℕ} (ht : t ≤ T) (i : I) (s : E) :
    IsPool s (informationSpace S u e t i) (projectedData S u e s t i) :=
  (poolRows_spec s (networkRows S u e (t - 1))
    (observations S t i)).with_data (hf.observation_fresh S ht i)

/-- Two signal histories give the same projected observation exactly when
they give the same private signal and the same selected predecessor actions.
This equivalence includes generation one and dependent observation rows. -/
theorem SignalFrame.data_eq_iff (hf : SignalFrame u e T) (P : Parameters)
    (S : Schedule I) {t : ℕ} (ht : t ≤ T) (i : I) (s s' : E) :
    projectedData S u e s t i = projectedData S u e s' t i ↔
      inner ℝ s (e t i) = inner ℝ s' (e t i) ∧
      ∀ j ∈ observations S t i,
        posteriorReport P (inner ℝ s (networkRows S u e (t - 1) j)) =
        posteriorReport P (inner ℝ s' (networkRows S u e (t - 1) j)) := by
  let x := networkRows S u e (t - 1)
  let A := observations S t i
  let V := rowSpan x A
  let W := Submodule.span ℝ ({e t i} : Set E)
  have hs := hf.data_pool S ht i s
  have hs' := hf.data_pool S ht i s'
  constructor
  · intro h
    have hagree : ∀ v ∈ V ⊔ W, inner ℝ s v = inner ℝ s' v := by
      intro v hv
      rw [← hs.agrees v hv, ← hs'.agrees v hv, h]
    constructor
    · have hw : e t i ∈ W := Submodule.subset_span (Set.mem_singleton _)
      exact hagree _ ((le_sup_right : W ≤ V ⊔ W) hw)
    · intro j hj
      apply congrArg (posteriorReport P)
      exact hagree _ ((le_sup_left : V ≤ V ⊔ W) (row_mem x hj))
  · rintro ⟨he, hprev⟩
    have hold : ∀ v ∈ V, inner ℝ s v = inner ℝ s' v := by
      apply rowSpan_agree
      intro j hj
      exact posteriorReport_injective P (hprev j hj)
    apply hs.unique
    refine ⟨hs'.mem, ?_⟩
    intro w hw
    rw [hs'.agrees w hw]
    obtain ⟨v, hv, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [inner_add_right, real_inner_smul_right, hold v hv, he]

/-- Pointwise Bayes and the exact loss gap for the projected Gaussian
likelihoods. The distributional identification of these likelihoods is a
separate probability-law obligation. -/
theorem SignalFrame.network_bayes (hf : SignalFrame u e T) (P : Parameters)
    (S : Schedule I) {t : ℕ} (ht : t ≤ T) (i : I) (s : E) {C : ℝ} (hC : 0 < C) :
    let x := networkRows S u e t i
    let v := projectedData S u e s t i
    let q := binaryBayes P (C * gaussianKernel P v x) (C * gaussianKernel P v (-x))
    let a := posteriorReport P (inner ℝ s x)
    q = a ∧ a ∈ Set.Ioo (0 : ℝ) 1 ∧
      logEvidence P a = 2 * inner ℝ s x / P.sigma^2 ∧
      ∀ b : ℝ, loss q b = loss q a + (b - a)^2 := by
  have h := gaussian_bayes P (hf.information_pool S ht i) (hf.data_pool S ht i s) hC
  dsimp only
  rw [h]
  exact ⟨rfl, posteriorReport_interior P _, posteriorReport_logEvidence P _,
    fun b => loss_gap _ b⟩

end NetworkInformation

section LimitTools

open Filter
open scoped Topology

theorem generation_pos (t : ℕ) : 0 < (t : ℝ) + 1 :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

theorem real_card_one_le (I : Type*) [Fintype I] [Nonempty I] :
    (1 : ℝ) ≤ (Fintype.card I : ℝ) := by
  have h : ((1 : ℕ) : ℝ) ≤ (Fintype.card I : ℝ) := Nat.cast_le.mpr Fintype.card_pos
  simpa only [Nat.cast_one] using h

theorem reciprocal_generation_limit :
    Tendsto (fun t : ℕ => 1 / ((t : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- A uniform negative drift relative to the current average is impossible
for a nonnegative sequence. On each interval ending at twice the initial
economic date, its average would decrease by at least δ/2. -/
theorem no_persistent_deficit (P : ℕ → ℝ) (hP : ∀ t, 0 ≤ P t)
    {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hstep : ∀ t ≥ N, P (t + 1) ≤ P t + P t / ((t : ℝ) + 1) - δ) : False := by
  let f := fun t : ℕ => P t / ((t : ℝ) + 1)
  have hblock : ∀ n ≥ N, f (n + (n + 1)) ≤ f n - δ / 2 := by
    intro n hn
    have hline (k : ℕ) : P (n + k) ≤
        f n * (((n + k : ℕ) : ℝ) + 1) - (k : ℝ) * δ := by
      induction k with
      | zero =>
          rw [Nat.add_zero, Nat.cast_zero, zero_mul, sub_zero]
          exact (div_mul_cancel₀ (P n) (generation_pos n).ne').symm.le
      | succ k ih =>
          have hcomp : P (n + k) / (((n + k : ℕ) : ℝ) + 1) ≤ f n := by
            apply (div_le_iff₀ (generation_pos (n + k))).mpr
            exact ih.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hδ.le))
          have hnext := hstep (n + k) (by omega)
          rw [← Nat.add_assoc n k 1]
          simp only [Nat.cast_succ]
          linarith only [ih, hcomp, hnext]
    apply (div_le_iff₀ (generation_pos (n + (n + 1)))).mpr
    refine (hline (n + 1)).trans ?_
    simp only [Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)
  have descent (k : ℕ) : ∃ n ≥ N, f n ≤ f N - (k : ℝ) * (δ / 2) := by
    induction k with
    | zero => exact ⟨N, le_rfl, by simp⟩
    | succ k ih =>
        obtain ⟨n, hn, he⟩ := ih
        refine ⟨n + (n + 1), by omega, ?_⟩
        rw [Nat.cast_succ]
        linarith only [he, hblock n hn]
  obtain ⟨k, hk⟩ := exists_nat_gt (f N / (δ / 2))
  obtain ⟨n, _, hn⟩ := descent k
  have hnonneg : 0 ≤ f n := div_nonneg (hP n) (generation_pos n).le
  linarith only [hn, hnonneg, (div_lt_iff₀ (half_pos hδ)).mp hk]

theorem common_limit_sum {I : Type*} (s : Finset I) (f : I → ℕ → ℝ) (c : ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 c)) :
    Tendsto (fun t => ∑ i ∈ s, f i t) atTop (𝓝 ((s.card : ℝ) * c)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact tendsto_const_nhds
  | @insert i s hi ih =>
      have he : ((insert i s).card : ℝ) * c = c + (s.card : ℝ) * c := by
        rw [show (insert i s).card = s.card + 1 by simp [hi], Nat.cast_succ]
        ring
      simp only [Finset.sum_insert hi, he]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Scalar coefficient on the current rate after subtracting its average
from the upper bound for the next pooled increment. -/
def driftCoeff (a : ℝ) (t : ℕ) : ℝ :=
  2 * a + a^2 * (1 / ((t : ℝ) + 1)) - 1

theorem driftCoeff_limit (a : ℝ) :
    Tendsto (driftCoeff a) atTop (𝓝 (2 * a - 1)) := by
  have h : Tendsto (driftCoeff a) atTop (𝓝 (2 * a + a^2 * 0 - 1)) := by
    unfold driftCoeff
    exact (tendsto_const_nhds.add
      (tendsto_const_nhds.mul reciprocal_generation_limit)).sub tendsto_const_nhds
  simpa only [mul_zero, add_zero] using h

/-- Above the benchmark, the closed-group inequality admits a coefficient
with strictly negative limiting drift. -/
theorem choose_drift {K m c : ℝ} (hK : 1 ≤ K) (hm : m ≤ K)
    (hc : 2 - 1 / K < c) :
    ∃ a : ℝ, 2 * a - 1 < 0 ∧ (2 * a - 1) * c + m * (1 - a * c)^2 < 0 := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hb : 0 < 1 / K := one_div_pos.mpr hk
  have hb1 : 1 / K ≤ 1 := (div_le_iff₀ hk).mpr (by simpa using hK)
  have hc0 : 0 < c := by linarith only [hc, hb1]
  let a := (1 - 1 / K) / c
  have ha : a * c = 1 - 1 / K := div_mul_cancel₀ _ hc0.ne'
  have he : 1 - a * c = 1 / K := by linarith only [ha]
  have hpen : K * (1 - a * c)^2 = 1 / K := by
    rw [he]
    field_simp [hk.ne'] <;> ring
  refine ⟨a, ?_, ?_⟩
  · by_contra h
    have hmul := mul_nonneg (le_of_not_gt h) hc0.le
    linarith only [hmul, ha, hb, hc]
  · have hmul := mul_le_mul_of_nonneg_right hm (sq_nonneg (1 - a * c))
    linarith only [hmul, hpen, ha, hc]

end LimitTools

section ConvergentPositions

open Filter
open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

def rowRate (S : Schedule I) (i : I) (t : ℕ) : ℝ :=
  rowCount S t i / ((t : ℝ) + 1)

def inheritedRate (S : Schedule I) (i : I) (t : ℕ) : ℝ :=
  (rowCount S (t + 1) i - 1) / ((t : ℝ) + 1)

theorem inheritedRate_limit {S : Schedule I} {i : I} {c : ℝ}
    (h : Tendsto (rowRate S i) atTop (𝓝 c)) :
    Tendsto (inheritedRate S i) atTop (𝓝 c) := by
  have hshift : Tendsto (fun t : ℕ => t + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact (eventually_ge_atTop b).mono (fun n hn => hn.trans (Nat.le_succ n))
  have hs : Tendsto (fun t : ℕ => rowRate S i (t + 1)) atTop (𝓝 c) := h.comp hshift
  have hl : Tendsto (fun t : ℕ => rowRate S i (t + 1) * (1 + 1 / ((t : ℝ) + 1)) -
      1 / ((t : ℝ) + 1)) atTop (𝓝 (c * (1 + 0) - 0)) :=
    (hs.mul (tendsto_const_nhds.add reciprocal_generation_limit)).sub
      reciprocal_generation_limit
  rw [add_zero, mul_one, sub_zero] at hl
  refine hl.congr' (Eventually.of_forall ?_)
  intro t
  change rowRate S i (t + 1) * (1 + 1 / ((t : ℝ) + 1)) - 1 / ((t : ℝ) + 1) =
    inheritedRate S i t
  unfold rowRate inheritedRate
  rw [Nat.cast_succ]
  have ht := generation_pos t
  have ht' := add_pos ht zero_lt_one
  field_simp [ht.ne', ht'.ne'] <;> ring

/-- A position with a strictly greater limiting rate eventually cannot
be a predecessor of any minimum-rate position. -/
theorem minimum_group_closed (S : Schedule I) (l : I → ℝ)
    (hl : ∀ i, Tendsto (rowRate S i) atTop (𝓝 (l i)))
    (a : I) (hmin : ∀ i, l a ≤ l i) (s : Finset I)
    (hs : ∀ i, i ∈ s ↔ l i = l a) :
    ∀ᶠ t in atTop, ∀ i ∈ s, S t i ⊆ s := by
  have hall : ∀ᶠ t in atTop, ∀ i j : I, i ∈ s → j ∈ S t i → j ∈ s := by
    refine eventually_all.mpr ?_
    intro i
    refine eventually_all.mpr ?_
    intro j
    by_cases hij : l i < l j
    · have hneg : ∀ᶠ t in atTop, inheritedRate S i t - rowRate S j t < 0 :=
        ((inheritedRate_limit (hl i)).sub (hl j)).eventually
          (Iio_mem_nhds (sub_neg.mpr hij))
      refine hneg.mono ?_
      intro t ht _ hj
      have he : rowRate S j t ≤ inheritedRate S i t := by
        unfold rowRate inheritedRate
        apply div_le_div_of_nonneg_right _ (generation_pos t).le
        linarith only [count_edge S t hj]
      exact False.elim ((not_lt_of_ge (sub_nonneg.mpr he)) ht)
    · refine Eventually.of_forall ?_
      intro t hi _
      exact (hs j).mpr (le_antisymm ((le_of_not_gt hij).trans ((hs i).mp hi).le)
        (hmin j))
  exact hall.mono (fun _ ht i hi j hj => ht i j hi hj)

/-- A finite-date drift bound. A negative coefficient permits replacing
the current pooled rate by the rate of just one chosen member. -/
theorem pooled_drift (S : Schedule I) (t : ℕ) (s : Finset I)
    (closed : ∀ j ∈ s, S t j ⊆ s) {i : I} (hi : i ∈ s)
    (a : ℝ) (ha : driftCoeff a t ≤ 0) :
    pooledCount S (t + 1) s ≤
      pooledCount S t s + pooledCount S t s / ((t : ℝ) + 1) +
      (driftCoeff a t * rowRate S i t +
        ∑ j ∈ s, (1 - a * inheritedRate S j t)^2) := by
  have hm := mul_le_mul_of_nonpos_left
    (div_le_div_of_nonneg_right (row_le_pool S t hi) (generation_pos t).le) ha
  have hsum : (∑ j ∈ s, (1 - a / ((t : ℝ) + 1) * (rowCount S (t + 1) j - 1))^2) =
      ∑ j ∈ s, (1 - a * inheritedRate S j t)^2 := by
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [inheritedRate, div_eq_mul_inv]
    ring
  calc
    _ ≤ _ := pooledGrowth S t s s closed (a / ((t : ℝ) + 1))
    _ = pooledCount S t s + pooledCount S t s / ((t : ℝ) + 1) +
        (driftCoeff a t * (pooledCount S t s / ((t : ℝ) + 1)) +
          ∑ j ∈ s, (1 - a * inheritedRate S j t)^2) := by
      rw [hsum]
      simp only [driftCoeff, div_eq_mul_inv]
      ring
    _ ≤ _ := add_le_add le_rfl (add_le_add hm le_rfl)

/-- Arbitrary deterministic time variation is allowed. If each recurring
position has an ordinary limiting rate, a minimizing position has limiting
rate at most 2 - 1/K. -/
theorem convergent_position_bound [Nonempty I] (S : Schedule I) (l : I → ℝ)
    (hl : ∀ i, Tendsto (rowRate S i) atTop (𝓝 (l i))) :
    ∃ i, (∀ j, l i ≤ l j) ∧ l i ≤ benchmark (Fintype.card I) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset I) l
    Finset.univ_nonempty
  have hmin : ∀ j, l i ≤ l j := fun j => hi j (Finset.mem_univ _)
  refine ⟨i, hmin, ?_⟩
  by_contra h
  have hc : 2 - 1 / (Fintype.card I : ℝ) < l i := lt_of_not_ge h
  let s := Finset.univ.filter (fun j => l j = l i)
  have hs : ∀ j, j ∈ s ↔ l j = l i := by intro j; simp [s]
  have his : i ∈ s := (hs i).mpr rfl
  have hclosed := minimum_group_closed S l hl i hmin s hs
  have hcard : (s.card : ℝ) ≤ (Fintype.card I : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_univ s)
  obtain ⟨a, ha, hbad⟩ := choose_drift (real_card_one_le I) hcard hc
  let L := (2 * a - 1) * l i + (s.card : ℝ) * (1 - a * l i)^2
  have hL : L < 0 := hbad
  have hsum : Tendsto (fun t => ∑ j ∈ s, (1 - a * inheritedRate S j t)^2)
      atTop (𝓝 ((s.card : ℝ) * (1 - a * l i)^2)) := by
    refine common_limit_sum s (fun j t => (1 - a * inheritedRate S j t)^2)
      ((1 - a * l i)^2) ?_
    intro j hj
    have hjlim := inheritedRate_limit (hl j)
    rw [(hs j).mp hj] at hjlim
    have ht : Tendsto (fun t => 1 - a * inheritedRate S j t) atTop
        (𝓝 (1 - a * l i)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hjlim)
    exact ht.pow 2
  have hlim : Tendsto (fun t => driftCoeff a t * rowRate S i t +
      ∑ j ∈ s, (1 - a * inheritedRate S j t)^2) atTop (𝓝 L) :=
    ((driftCoeff_limit a).mul (hl i)).add hsum
  have hneg : ∀ᶠ t in atTop, driftCoeff a t < 0 :=
    (driftCoeff_limit a).eventually (Iio_mem_nhds ha)
  have hsmall : ∀ᶠ t in atTop, driftCoeff a t * rowRate S i t +
      (∑ j ∈ s, (1 - a * inheritedRate S j t)^2) < L / 2 :=
    hlim.eventually (Iio_mem_nhds (show L < L / 2 by linarith only [hL]))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hclosed.and (hneg.and hsmall))
  have hP (t : ℕ) : 0 ≤ pooledCount S t s := by
    unfold pooledCount
    exact energy_nonneg _
  refine no_persistent_deficit (fun t => pooledCount S t s) hP
    (δ := -(L / 2)) (by linarith only [hL]) (N := N) ?_
  intro t ht
  obtain ⟨hcl, hcoeff, hlt⟩ := hN t ht
  have hbound := pooled_drift S t s hcl his a hcoeff.le
  rw [sub_neg_eq_add]
  exact hbound.trans (add_le_add le_rfl hlt.le)

end ConvergentPositions

section Asymmetry

open Filter
open scoped Topology

def AsymmetricAt {I : Type*} (S : Schedule I) (t : ℕ) : Prop :=
  ∃ i j, j ∈ S t i ∧ i ∉ S t j

theorem asymmetric_matching {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n)
    (hk : σ (σ k) ≠ k) {t : ℕ} (ht : ¬ ResetDate t) :
    AsymmetricAt (twoTeams n σ).lists t := by
  have step (i : Fin n) :
      (twoTeams n σ).lists t (Sum.inl i) = {Sum.inl (σ i)} := by
    have hleft : Sum.inl i ∈ (twoTeams n σ).left :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hroute : (twoTeams n σ).route (Sum.inl i) = Sum.inl (σ i) := rfl
    simp [Teams.lists, ht, hleft, hroute]
  refine ⟨Sum.inl k, Sum.inl (σ k), ?_, ?_⟩
  · simp only [step, Finset.mem_singleton]
  · intro h
    rw [step] at h
    exact hk (Sum.inl.inj (Finset.mem_singleton.mp h)).symm

/-- An explicit three-cycle makes the matching genuinely directed. Its
uniform lower bound is incompatible with convergence at every position. -/
theorem asymmetric_geometric_example :
    ∃ S : Schedule (Fin 149 ⊕ Fin 149),
      (∀ N : ℕ, ∃ t ≥ N, AsymmetricAt S t) ∧
      (∀ t : ℕ, 0 < t → ∀ i, 200005 / 100000 ≤ rowRate S i t) ∧
      ¬ ∃ l : (Fin 149 ⊕ Fin 149) → ℝ,
        ∀ i, Tendsto (rowRate S i) atTop (𝓝 (l i)) := by
  let σ : Equiv.Perm (Fin 149) :=
    (Equiv.swap (0 : Fin 149) 1).trans (Equiv.swap 1 2)
  have hσ : σ (σ 0) ≠ 0 := by unfold σ; decide
  have hbound := (geometric_298 σ).2
  refine ⟨(twoTeams 149 σ).lists, ?_, hbound, ?_⟩
  · intro N
    by_cases h : ResetDate (N + 1)
    · exact ⟨N + 1 + 1, by omega, asymmetric_matching σ 0 hσ
        (h.interior (j := 1) (by decide) (by omega))⟩
    · exact ⟨N + 1, by omega, asymmetric_matching σ 0 hσ h⟩
  · rintro ⟨l, hl⟩
    obtain ⟨i, _, hi⟩ := convergent_position_bound (twoTeams 149 σ).lists l hl
    rw [(geometric_298 σ).1] at hi
    have hlt : l i < 200005 / 100000 :=
      hi.trans_lt (by norm_num [benchmark])
    have hev : ∀ᶠ t in atTop, rowRate (twoTeams 149 σ).lists i t < 200005 / 100000 :=
      (hl i).eventually (Iio_mem_nhds hlt)
    obtain ⟨t, ht, ht1⟩ := (hev.and (eventually_ge_atTop (1 : ℕ))).exists
    exact (not_lt_of_ge (hbound t ht1 i)) ht

end Asymmetry

section WalkGeometry

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A directed observation walk, indexed by its starting date and length. -/
inductive Walk (S : Schedule I) (t : ℕ) (i : I) : ℕ → I → Prop where
  | here : Walk S t i 0 i
  | step {d : ℕ} {j k : I} (prev : Walk S t i d j)
      (edge : j ∈ S (t + d) k) : Walk S t i (d + 1) k

theorem energy_path_step {a b c : E} {d : ℝ} (hd : 0 < d)
    (hab : energy (b - a) ≤ d * (energy b - energy a))
    (hbc : energy (c - b) = energy c - energy b) :
    energy (c - a) ≤ (d + 1) * (energy c - energy a) := by
  have h := energy_nonneg ((b - a) - d • (c - b))
  rw [energy_sub, energy_smul, real_inner_smul_right] at h
  have hle := mul_le_mul_of_nonneg_left hab (add_pos hd zero_lt_one).le
  have he : c - a = (b - a) + (c - b) := by abel
  rw [he, energy_add]
  rw [hbc] at h ⊢
  apply le_of_mul_le_mul_left _ hd
  linarith only [h, hle]

theorem energy_from_common (a b z : E) :
    energy (a - b) ≤ 2 * energy (z - a) + 2 * energy (z - b) := by
  have he : a - b = (z - b) - (z - a) := by abel
  have hn := energy_nonneg ((z - b) + (z - a))
  rw [energy_add] at hn
  rw [he, energy_sub]
  linarith only [hn]

variable {u : E} {e : ℕ → I → E} {T : ℕ}

/-- Squared displacement along a walk of length d is at most d times
its count increase. This proof uses a weighted square at each step. -/
theorem SignalFrame.walk_distance (hf : SignalFrame u e T) (S : Schedule I)
    {t d : ℕ} {i j : I} (hw : Walk S t i d j) (ht : t + d ≤ T) :
    energy (networkRows S u e (t + d) j - networkRows S u e t i) ≤
      (d : ℝ) * (energy (networkRows S u e (t + d) j) -
        energy (networkRows S u e t i)) := by
  induction hw with
  | here => simp [energy]
  | @step d j k prev he ih =>
      have hlast := (hf.edge S (t := t + d) ht he).1
      rw [← Nat.add_assoc t d 1, Nat.cast_succ]
      by_cases hz : d = 0
      · subst d
        cases prev
        simpa using hlast.le
      · exact energy_path_step (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
          (ih (by omega)) hlast

variable [Fintype I] [DecidableEq I]

theorem Walk.gain {S : Schedule I} {t d : ℕ} {i j : I} (hw : Walk S t i d j) :
    rowCount S t i + (d : ℝ) ≤ rowCount S (t + d) j := by
  induction hw with
  | here => simp
  | @step d j k prev he ih =>
      rw [← Nat.add_assoc t d 1, Nat.cast_succ]
      linarith only [ih, count_edge S (t + d) he]

/-- Apply the private-coordinate surplus inequality in a common finite
history, so distances can be bounded using later observation walks. -/
theorem SignalFrame.pool_surplus (hf : SignalFrame u e T) (S : Schedule I)
    {t : ℕ} (ht : t ≤ T) {s : Finset I} {j : I} (hj : j ∈ s) :
    pooledCount S t s - rowCount S t j ≤
      ∑ i ∈ s, ((rowCount S t i - rowCount S t j +
        energy (networkRows S u e t i - networkRows S u e t j)) / 2)^2 := by
  obtain ⟨V, y, hb, hy, hx⟩ : ∃ V : Submodule ℝ E, ∃ y : I → E,
      PrivateBatch u V (e t) ∧ (∀ i ∈ s, y i ∈ V) ∧
      networkRows S u e t = (fun i => y i + e t i) := by
    cases t with
    | zero =>
        refine ⟨⊥, fun _ => 0, hf.atTime 0 ht, fun _ _ => Submodule.zero_mem _, ?_⟩
        funext i
        rw [networkRows, zero_add]
    | succ t =>
        refine ⟨rowSpan (networkRows S u e t) Finset.univ,
          fun i => poolRows u (networkRows S u e t) (S t i),
          hf.batch S ht Finset.univ, ?_, ?_⟩
        · intro i _
          exact rowSpan_mono _ (Finset.subset_univ (S t i))
            (poolRows_spec u (networkRows S u e t) (S t i)).mem
        · rw [networkRows]
  have hc : ∀ i ∈ s, inner ℝ u (networkRows S u e t i) =
      energy (networkRows S u e t i) := fun i _ => hf.calibrated S ht i
  simp only [hf.pooledCount_eq S ht, hf.rowCount_eq S ht, hx]
  simp only [hx] at hc
  exact hb.surplus hy (poolRows_spec u (fun i => y i + e t i) s) hc hj

/-- Common-endpoint pooling bound. The member j can be any group member.
The count-width condition follows from the endpoint gain assumptions. -/
theorem pooling_common_endpoint (S : Schedule I) (t d : ℕ) (s : Finset I)
    {j k : I} (hj : j ∈ s) {H : ℝ} (hH : 0 ≤ H)
    (hw : ∀ i ∈ s, Walk S t i d k)
    (hg : ∀ i ∈ s, rowCount S (t + d) k - rowCount S t i ≤ H) :
    0 ≤ pooledCount S t s - rowCount S t j ∧
    pooledCount S t s - rowCount S t j ≤
      (Fintype.card I : ℝ) * (1 + 4 * (d : ℝ))^2 * H^2 / 4 := by
  let u := stateVector I (t + d)
  let e := privateVector I (t + d)
  let x := networkRows S u e t
  let z := networkRows S u e (t + d) k
  have hf : SignalFrame u e (t + d) := history_frame I (t + d)
  have ht : t ≤ t + d := by omega
  have hdist (i : I) (hi : i ∈ s) : energy (z - x i) ≤ (d : ℝ) * H := by
    have h := hf.walk_distance S (hw i hi) (le_refl (t + d))
    rw [← hf.rowCount_eq S (le_refl (t + d)) k, ← hf.rowCount_eq S ht i] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hg i hi) (Nat.cast_nonneg _))
  have hlo (i : I) (hi : i ∈ s) : rowCount S t i ≤ rowCount S (t + d) k :=
    (le_add_of_nonneg_right (Nat.cast_nonneg d)).trans (hw i hi).gain
  let B : ℝ := (1 + 4 * (d : ℝ)) * H / 2
  refine ⟨sub_nonneg.mpr (row_le_pool S t hj), ?_⟩
  apply le_trans (hf.pool_surplus S ht hj)
  calc
    _ ≤ ∑ _i ∈ s, B^2 := by
      refine Finset.sum_le_sum ?_
      intro i hi
      let w := (rowCount S t i - rowCount S t j + energy (x i - x j)) / 2
      change w^2 ≤ B^2
      have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hH
      have hpair : energy (x i - x j) ≤ 4 * (d : ℝ) * H := by
        linarith only [energy_from_common (x i) (x j) z, hdist i hi, hdist j hj]
      have hu : w ≤ B := by
        dsimp only [w, B]
        linarith only [hpair, hg j hj, hlo i hi]
      have hl : -B ≤ w := by
        dsimp only [w, B]
        linarith only [energy_nonneg (x i - x j), hm, hg i hi, hlo j hj]
      linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
    _ = (s.card : ℝ) * B^2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card I : ℝ) * B^2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ s)) (sq_nonneg B)
    _ = _ := by unfold B; ring

end WalkGeometry

section RefinedGrowth

/-- A uniform bound on one summand of the closed-group comparison. -/
theorem comparison_error {R b c H : ℝ} (hR : 0 < R) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hcR : c ≤ R) (hnear : R - c ≤ H) :
    (1 - (1 - b) / R * c)^2 ≤ b^2 + 2 * (H / R) := by
  let d := (1 - b) / R
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hb1) hR.le
  have hd1 : d ≤ 1 / R := div_le_div_of_nonneg_right (sub_le_self _ hb0) hR.le
  have hdr : d * R = 1 - b := div_mul_cancel₀ _ hR.ne'
  have hlo : 0 ≤ 1 - d * c - b := by
    linarith only [hdr, mul_le_mul_of_nonneg_left hcR hd]
  have hu : 1 - d * c - b ≤ H / R := by
    calc
      _ = d * (R - c) := by rw [mul_sub, hdr]; ring
      _ ≤ 1 / R * (R - c) := mul_le_mul_of_nonneg_right hd1 (sub_nonneg.mpr hcR)
      _ = (R - c) / R := by ring
      _ ≤ H / R := div_le_div_of_nonneg_right hnear hR.le
  have hsum : 1 - d * c + b ≤ 2 := by linarith only [hb1, mul_nonneg hd hc]
  change (1 - d * c)^2 ≤ b^2 + 2 * (H / R)
  linarith only [hu, mul_le_mul_of_nonneg_left hsum hlo]

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- An explicit finite-date version of the asymptotic pooled growth bound.
The error is controlled by the gap between the old pool and the inherited
counts, with a common denominator equal to the old pooled count. -/
theorem pooledGrowth_near (S : Schedule I) (t : ℕ) (old new : Finset I)
    (closed : ∀ i ∈ new, S t i ⊆ old) (hR : 0 < pooledCount S t old)
    {H : ℝ} (hH : 0 ≤ H)
    (hnear : ∀ i ∈ new, pooledCount S t old - (rowCount S (t + 1) i - 1) ≤ H) :
    pooledCount S (t + 1) new ≤ pooledCount S t old + benchmark (Fintype.card I) +
      (1 + 2 * (Fintype.card I : ℝ) * H) / pooledCount S t old := by
  let K : ℝ := Fintype.card I
  let R := pooledCount S t old
  let b := 1 / K
  let d := (1 - b) / R
  have hK : 1 ≤ K := real_card_one_le I
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hr : 0 < R := hR
  have hb0 : 0 ≤ b := (one_div_pos.mpr hk).le
  have hb1 : b ≤ 1 := (div_le_iff₀ hk).mpr (by simpa using hK)
  have hdR : d * R = 1 - b := div_mul_cancel₀ _ hr.ne'
  have hsq : d^2 * R ≤ 1 / R := by
    apply (le_div_iff₀ hr).mpr
    rw [mul_assoc, ← pow_two, ← mul_pow, hdR, pow_two]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hb1) (sub_le_self _ hb0)).trans
      (sub_le_self _ hb0)
  have hlinear : K * b^2 = b := by
    have hkb : K * b = 1 := by
      unfold b
      rw [← mul_div_assoc, mul_one, div_self hk.ne']
    rw [pow_two, ← mul_assoc, hkb, one_mul]
  have hs : (∑ i ∈ new, (1 - d * (rowCount S (t + 1) i - 1))^2) ≤
      K * (b^2 + 2 * (H / R)) := by
    calc
      _ ≤ ∑ _i ∈ new, (b^2 + 2 * (H / R)) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hn := hnear i hi
        rw [rowCount_step, add_sub_cancel_right] at hn ⊢
        have hc : 0 ≤ pooledCount S t (S t i) := by
          unfold pooledCount
          exact energy_nonneg _
        exact comparison_error hr hb0 hb1 hc (pooledCount_mono S t (closed i hi)) hn
      _ = (new.card : ℝ) * (b^2 + 2 * (H / R)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ new))
        (add_nonneg (sq_nonneg b) (mul_nonneg (by norm_num) (div_nonneg hH hr.le)))
  apply (pooledGrowth S t old new closed d).trans
  calc
    _ ≤ (1 + d)^2 * R + K * (b^2 + 2 * (H / R)) := add_le_add le_rfl hs
    _ ≤ R + (2 - b) + (1 / R + K * (2 * (H / R))) := by
      linarith only [hsq, hdR, hlinear]
    _ = _ := by
      change R + (2 - b) + (1 / R + K * (2 * (H / R))) =
        R + (2 - b) + (1 + 2 * K * H) / R
      ring

end RefinedGrowth

/-- A linear upper envelope gives arbitrarily late dates with simultaneous
forward increment bounds at every horizon. Maximizing the penalized count
on a sufficiently long finite interval avoids subsequence extraction. -/
theorem late_linear_support (m : ℕ → ℝ) (K : ℝ)
    (hm : ∀ t, m t ≤ K * ((t : ℝ) + 1)) (N : ℕ) :
    ∃ t ≥ N, ∀ j : ℕ, m (t + j) ≤ m t + (K + 1) * (j : ℝ) := by
  let f := fun n : ℕ => m n - (K + 1) * (n : ℝ)
  obtain ⟨B, hB⟩ := exists_nat_gt (K - f N)
  have hzero : 0 ∈ Finset.range (B + 1) := Finset.mem_range.mpr (Nat.succ_pos B)
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.range (B + 1))
    (fun j => f (N + j)) ⟨0, hzero⟩
  have hmax : f N ≤ f (N + a) := ha 0 hzero
  refine ⟨N + a, by omega, ?_⟩
  intro j
  suffices h : f (N + a + j) ≤ f (N + a) by
    unfold f at h
    rw [Nat.cast_add] at h
    linarith only [h]
  by_cases hj : a + j ≤ B
  · rw [Nat.add_assoc]
    exact ha (a + j) (Finset.mem_range.mpr (by omega))
  · have hlt : (B : ℝ) < ((N + a + j : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    apply le_trans _ hmax
    change m (N + a + j) - (K + 1) * ((N + a + j : ℕ) : ℝ) ≤ f N
    linarith only [hB, hlt, hm (N + a + j)]

end FE152



namespace FE152

section AncestorSets

variable {I : Type*}

theorem walk_zero_iff {S : Schedule I} {t : ℕ} {i j : I} :
    Walk S t i 0 j ↔ i = j := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Walk.here

theorem walk_succ_iff {S : Schedule I} {t d : ℕ} {i j : I} :
    Walk S t i (d + 1) j ↔ ∃ k, Walk S t i d k ∧ k ∈ S (t + d) j := by
  constructor
  · intro h
    cases h with
    | step hprev he => exact ⟨_, hprev, he⟩
  · rintro ⟨k, hprev, he⟩
    exact Walk.step hprev he

theorem walk_one_iff {S : Schedule I} {t : ℕ} {i j : I} :
    Walk S t i 1 j ↔ i ∈ S t j := by
  change Walk S t i (0 + 1) j ↔ _
  rw [walk_succ_iff]
  simp [walk_zero_iff]

theorem walk_add_iff (S : Schedule I) (t m n : ℕ) (i j : I) :
    Walk S t i (m + n) j ↔
      ∃ k, Walk S t i m k ∧ Walk S (t + m) k n j := by
  induction n generalizing j with
  | zero => simp [walk_zero_iff]
  | succ n ih =>
      rw [← Nat.add_assoc m n 1, walk_succ_iff]
      constructor
      · rintro ⟨l, hil, hlj⟩
        obtain ⟨k, hik, hkl⟩ := (ih l).mp hil
        refine ⟨k, hik, Walk.step hkl ?_⟩
        rw [Nat.add_assoc t m n]
        exact hlj
      · rintro ⟨k, hik, hkj⟩
        obtain ⟨l, hkl, hlj⟩ := walk_succ_iff.mp hkj
        refine ⟨l, (ih l).mpr ⟨k, hik, hkl⟩, ?_⟩
        rw [← Nat.add_assoc t m n]
        exact hlj

/-- An integral number of calendar periods leaves every list unchanged. -/
theorem PeriodicLists.shift {S : Schedule I} {b : ℕ} (hp : PeriodicLists S b)
    {r : ℕ} (hr : b ∣ r) (t : ℕ) (i : I) : S (r + t) i = S t i := by
  obtain ⟨n, rfl⟩ := hr
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.mul_succ, show b * n + b + t = b * n + t + b by omega, hp.2, ih]

theorem PeriodicLists.walk_shift {S : Schedule I} {b : ℕ} (hp : PeriodicLists S b)
    {r : ℕ} (hr : b ∣ r) (d : ℕ) (i j : I) :
    Walk S r i d j ↔ Walk S 0 i d j := by
  induction d generalizing j with
  | zero => simp only [walk_zero_iff]
  | succ d ih =>
      rw [walk_succ_iff, walk_succ_iff, Nat.zero_add, hp.shift hr]
      exact exists_congr (fun k => and_congr (ih k) Iff.rfl)

variable [Fintype I]

/-- All positions at date t that have an observation walk of length d
into the specified endpoint group. -/
def ancestors (S : Schedule I) (t d : ℕ) (A : Finset I) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ j ∈ A, Walk S t i d j)

theorem mem_ancestors {S : Schedule I} {t d : ℕ} {A : Finset I} {i : I} :
    i ∈ ancestors S t d A ↔ ∃ j ∈ A, Walk S t i d j := by
  classical
  simp [ancestors]

theorem ancestors_zero (S : Schedule I) (t : ℕ) (A : Finset I) :
    ancestors S t 0 A = A := by
  ext i
  simp [mem_ancestors, walk_zero_iff]

theorem ancestors_add (S : Schedule I) (t m n : ℕ) (A : Finset I) :
    ancestors S t (m + n) A = ancestors S t m (ancestors S (t + m) n A) := by
  ext i
  rw [mem_ancestors, mem_ancestors]
  constructor
  · rintro ⟨j, hj, hij⟩
    obtain ⟨k, hik, hkj⟩ := (walk_add_iff S t m n i j).mp hij
    exact ⟨k, mem_ancestors.mpr ⟨j, hj, hkj⟩, hik⟩
  · rintro ⟨k, hk, hik⟩
    obtain ⟨j, hj, hkj⟩ := mem_ancestors.mp hk
    exact ⟨j, hj, (walk_add_iff S t m n i j).mpr ⟨k, hik, hkj⟩⟩

theorem mem_ancestors_step {S : Schedule I} {t d : ℕ} {A : Finset I} {i : I} :
    i ∈ ancestors S t (d + 1) A ↔
      ∃ j ∈ ancestors S (t + 1) d A, i ∈ S t j := by
  rw [Nat.add_comm d 1, ancestors_add, mem_ancestors]
  simp only [walk_one_iff]

theorem ancestors_closed (S : Schedule I) (t d : ℕ) (A : Finset I) :
    ∀ j ∈ ancestors S (t + 1) d A, S t j ⊆ ancestors S t (d + 1) A := by
  intro j hj i hi
  exact mem_ancestors_step.mpr ⟨j, hj, hi⟩

theorem ancestors_nonempty (S : Schedule I) {A : Finset I} (hA : A.Nonempty)
    (t d : ℕ) (hprev : ∀ r ≥ t, ∀ i, (S r i).Nonempty) :
    (ancestors S t d A).Nonempty := by
  induction d generalizing t with
  | zero => rw [ancestors_zero]; exact hA
  | succ d ih =>
      obtain ⟨j, hj⟩ := ih (t + 1) (fun r hr i => hprev r (by omega) i)
      obtain ⟨i, hi⟩ := hprev t le_rfl j
      exact ⟨i, mem_ancestors_step.mpr ⟨j, hj, hi⟩⟩

theorem PeriodicLists.anc_zero {S : Schedule I} {b : ℕ} (hp : PeriodicLists S b)
    {r : ℕ} (hr : b ∣ r) (d : ℕ) (A : Finset I) :
    ancestors S r d A = ancestors S 0 d A := by
  ext i
  rw [mem_ancestors, mem_ancestors]
  exact exists_congr (fun j => and_congr Iff.rfl (hp.walk_shift hr d i j))

variable [DecidableEq I]

/-- The coarse bound can be iterated backwards from an arbitrary group,
including through dates at which some predecessor lists are empty. -/
theorem ancestors_coarse (S : Schedule I) (A : Finset I) (t n : ℕ) :
    pooledCount S (t + n) A ≤ pooledCount S t (ancestors S t n A) +
      (n : ℝ) * (Fintype.card I : ℝ) := by
  induction n generalizing t with
  | zero => simp [ancestors_zero]
  | succ n ih =>
      have h := pooledGrowth_coarse S t (ancestors S t (n + 1) A)
        (ancestors S (t + 1) n A) (ancestors_closed S t n A)
      have hc : ((ancestors S (t + 1) n A).card : ℝ) ≤ (Fintype.card I : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_univ _)
      rw [show t + (n + 1) = t + 1 + n by omega, Nat.cast_succ]
      linarith only [h, hc, ih (t + 1)]

end AncestorSets

/-- A uniform bound for pooled surplus over a common lower count M when
all rows lead to a count at most M+H within D steps. -/
def poolCap (K D : ℕ) (H : ℝ) : ℝ :=
  H + (K : ℝ) * (1 + 4 * (D : ℝ))^2 * H^2 / 4

theorem benchmark_ge_one (I : Type*) [Fintype I] [Nonempty I] :
    1 ≤ benchmark (Fintype.card I) := by
  have hK := real_card_one_le I
  have hk : 0 < (Fintype.card I : ℝ) := lt_of_lt_of_le zero_lt_one hK
  have h : 1 / (Fintype.card I : ℝ) ≤ 1 :=
    (div_le_iff₀ hk).mpr (by simpa using hK)
  unfold benchmark
  linarith only [h]

section AncestorGrowth

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem pool_le_cap (S : Schedule I) {t d D : ℕ} (hd : d ≤ D)
    {A : Finset I} (hA : A.Nonempty) {M H : ℝ} (hH : 0 ≤ H)
    (hlo : ∀ i ∈ A, M ≤ rowCount S t i) {k : I}
    (hw : ∀ i ∈ A, Walk S t i d k) (hhi : rowCount S (t + d) k ≤ M + H) :
    pooledCount S t A ≤ M + poolCap (Fintype.card I) D H := by
  obtain ⟨j, hj⟩ := hA
  have hg (i : I) (hi : i ∈ A) : rowCount S (t + d) k - rowCount S t i ≤ H := by
    linarith only [hlo i hi, hhi]
  have hpool := (pooling_common_endpoint S t d A hj hH hw hg).2
  have hrow : rowCount S t j ≤ M + H :=
    (le_add_of_nonneg_right (Nat.cast_nonneg d)).trans ((hw j hj).gain.trans hhi)
  have hd' : (d : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hd
  have hsq : (1 + 4 * (d : ℝ))^2 ≤ (1 + 4 * (D : ℝ))^2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self (by linarith only [Nat.cast_nonneg (α := ℝ) d])
      (by linarith only [hd'])
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) (Fintype.card I)))
    (sq_nonneg H)
  unfold poolCap
  linarith only [hpool, hrow, hmul]

variable [Nonempty I]

/-- An explicit threshold for a closed group to have pooled growth at most
beta plus epsilon. All inherited rows contain a predecessor above M. -/
theorem growth_of_cap (S : Schedule I) (t : ℕ) (old new : Finset I)
    (closed : ∀ i ∈ new, S t i ⊆ old) (hprev : ∀ i, (S t i).Nonempty)
    (hne : old.Nonempty) {M B ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε)
    (hl : ∀ i ∈ old, M ≤ rowCount S t i)
    (hu : pooledCount S t old ≤ M + B)
    (hsmall : 1 + 2 * (Fintype.card I : ℝ) * B ≤ ε * M) :
    pooledCount S (t + 1) new ≤ pooledCount S t old +
      (benchmark (Fintype.card I) + ε) := by
  obtain ⟨j, hj⟩ := hne
  have hMR := (hl j hj).trans (row_le_pool S t hj)
  have hR : 0 < pooledCount S t old := lt_of_lt_of_le hM hMR
  have hB : 0 ≤ B := by linarith only [hMR, hu]
  have hnear (i : I) (hi : i ∈ new) :
      pooledCount S t old - (rowCount S (t + 1) i - 1) ≤ B := by
    obtain ⟨l, hli⟩ := hprev i
    have hlo := hl l (closed i hi hli)
    linarith only [hu, hlo, count_edge S t hli]
  have h := pooledGrowth_near S t old new closed hR hB hnear
  have he : (1 + 2 * (Fintype.card I : ℝ) * B) / pooledCount S t old ≤ ε :=
    (div_le_iff₀ hR).mpr (hsmall.trans (mul_le_mul_of_nonneg_left hMR hε))
  linarith only [h, he]

/-- Follow all ancestors of A back n dates. The members of A may themselves
have another d steps to a common endpoint. The threshold uses a uniform
bound D on the total walk length. -/
theorem ancestry_growth (S : Schedule I) {D d : ℕ} {A : Finset I} (hA : A.Nonempty)
    {M H ε : ℝ} (hM : 0 < M) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hsmall : 1 + 2 * (Fintype.card I : ℝ) * poolCap (Fintype.card I) D H ≤ ε * M)
    {k : I} (t n : ℕ) (hd : n + d ≤ D)
    (hprev : ∀ r ≥ t, ∀ i, (S r i).Nonempty)
    (hlo : ∀ i ∈ ancestors S t n A, M ≤ rowCount S t i)
    (hw : ∀ i ∈ A, Walk S (t + n) i d k)
    (hend : rowCount S (t + n + d) k ≤ M + H) :
    pooledCount S (t + n) A ≤ pooledCount S t (ancestors S t n A) +
      (n : ℝ) * (benchmark (Fintype.card I) + ε) := by
  induction n generalizing t with
  | zero => simp [ancestors_zero]
  | succ n ih =>
      let old := ancestors S t (n + 1) A
      let new := ancestors S (t + 1) n A
      have hclosed : ∀ i ∈ new, S t i ⊆ old := ancestors_closed S t n A
      have hne : old.Nonempty := ancestors_nonempty S hA t (n + 1) hprev
      have hwalk (i : I) (hi : i ∈ old) : Walk S t i (n + 1 + d) k := by
        obtain ⟨j, hj, hij⟩ := mem_ancestors.mp hi
        exact (walk_add_iff S t (n + 1) d i k).mpr ⟨j, hij, hw j hj⟩
      have hu : pooledCount S t old ≤ M + poolCap (Fintype.card I) D H := by
        apply pool_le_cap S hd hne hH hlo hwalk
        rw [← Nat.add_assoc t (n + 1) d]
        exact hend
      have hstep := growth_of_cap S t old new hclosed (hprev t le_rfl)
        hne hM hε hlo hu hsmall
      have hnext (i : I) (hi : i ∈ new) : M ≤ rowCount S (t + 1) i := by
        obtain ⟨j, hj⟩ := hprev t le_rfl i
        have hrow := hlo j (hclosed i hi hj)
        linarith only [hrow, count_edge S t hj]
      have he : t + (n + 1) = t + 1 + n := by omega
      have htail : pooledCount S (t + 1 + n) A ≤ pooledCount S (t + 1) new +
          (n : ℝ) * (benchmark (Fintype.card I) + ε) :=
        ih (t + 1) (by omega) (fun r hr i => hprev r (by omega) i) hnext
          (by rw [← he]; exact hw) (by rw [← he]; exact hend)
      rw [he, Nat.cast_succ]
      change pooledCount S (t + 1 + n) A ≤ pooledCount S t old +
        ((n : ℝ) + 1) * (benchmark (Fintype.card I) + ε)
      linarith only [hstep, htail]

end AncestorGrowth

section MinimumCounts

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- A deterministic choice of a position attaining the cohort minimum. -/
def minPos (S : Schedule I) (t : ℕ) : I :=
  Classical.choose (Finset.exists_min_image (Finset.univ : Finset I)
    (rowCount S t) Finset.univ_nonempty)

def minCount (S : Schedule I) (t : ℕ) : ℝ := rowCount S t (minPos S t)

def minimumRate (S : Schedule I) (t : ℕ) : ℝ := minCount S t / ((t : ℝ) + 1)

theorem minCount_le (S : Schedule I) (t : ℕ) (i : I) :
    minCount S t ≤ rowCount S t i :=
  (Classical.choose_spec (Finset.exists_min_image (Finset.univ : Finset I)
    (rowCount S t) Finset.univ_nonempty)).2 i (Finset.mem_univ i)

theorem minCount_nonneg (S : Schedule I) (t : ℕ) : 0 ≤ minCount S t := by
  unfold minCount rowCount
  exact energy_nonneg _

theorem minCount_upper (S : Schedule I) (t : ℕ) :
    minCount S t ≤ (Fintype.card I : ℝ) * ((t : ℝ) + 1) := by
  rw [mul_comm]
  exact (row_le_pool S t (Finset.mem_univ (minPos S t))).trans
    (pooledCount_univ_bound S t)

theorem minimumRate_le (S : Schedule I) (t : ℕ) (i : I) :
    minimumRate S t ≤ rowRate S i t :=
  div_le_div_of_nonneg_right (minCount_le S t i) (generation_pos t).le

theorem minCount_forces_lists (S : Schedule I) {t : ℕ}
    (h : 1 < minCount S (t + 1)) (i : I) : (S t i).Nonempty := by
  by_contra hn
  have he := minCount_le S (t + 1) i
  rw [rowCount_step, Finset.not_nonempty_iff_eq_empty.mp hn, pooledCount_empty] at he
  linarith only [he, h]

theorem minCount_mono_from (S : Schedule I) {t r : ℕ} (htr : t ≤ r)
    (hprev : ∀ u ≥ t, ∀ i, (S u i).Nonempty) : minCount S t ≤ minCount S r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htr
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
      obtain ⟨j, hj⟩ := hprev (t + d) (by omega) (minPos S (t + d + 1))
      have he : rowCount S (t + d) j + 1 ≤ minCount S (t + d + 1) :=
        count_edge S (t + d) hj
      rw [← Nat.add_assoc t d 1]
      linarith only [he, ih (by omega), minCount_le S (t + d) j]

end MinimumCounts

section WindowArithmetic

/-- Iterating a common lower bound on every sufficiently late window. -/
theorem iterate_window (m : ℕ → ℝ) {b N : ℕ} {c : ℝ}
    (h : ∀ t ≥ N, m t + c * (b : ℝ) ≤ m (t + b))
    (t : ℕ) (ht : N ≤ t) (k : ℕ) :
    m t + c * ((k * b : ℕ) : ℝ) ≤ m (t + k * b) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hs := h (t + k * b) (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc t (k * b) b, Nat.cast_add]
      linarith only [ih, hs]

theorem window_large (m : ℕ → ℝ) (hm : ∀ t, 0 ≤ m t) {b N : ℕ} {c : ℝ}
    (hb : 0 < b) (hc : 0 < c)
    (h : ∀ t ≥ N, m t + c * (b : ℝ) ≤ m (t + b)) (C : ℝ) :
    ∃ N' : ℕ, ∀ t ≥ N', C < m t := by
  have hp : 0 < c * (b : ℝ) := mul_pos hc (Nat.cast_pos.mpr hb)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / (c * (b : ℝ)))
  refine ⟨N + k * b, ?_⟩
  intro t ht
  let s := t - k * b
  have hs : N ≤ s := by unfold s; omega
  have he : s + k * b = t := by unfold s; omega
  have hh := iterate_window m h s hs k
  rw [he, Nat.cast_mul] at hh
  linarith only [hm s, hh, (div_lt_iff₀ hp).mp hk]

/-- A finite family of real numbers cannot meet every successive disjoint
band at all sufficiently late good dates. Removing one family member
only requires two disjoint bands, so no compactification is necessary. -/
theorem finite_band_obstruction {J : Type*} (V : Finset J)
    (f : ℕ → J → ℝ) (good : ℕ → Prop) (hgood : ∀ N : ℕ, ∃ t ≥ N, good t)
    (h : ∀ C : ℝ, ∃ B : ℝ, ∃ N : ℕ, ∀ t ≥ N, good t →
      ∃ j ∈ V, C < f t j ∧ f t j ≤ B) : False := by
  classical
  induction V using Finset.induction_on with
  | empty =>
      obtain ⟨B, N, hN⟩ := h 0
      obtain ⟨t, ht, hg⟩ := hgood N
      obtain ⟨j, hj, _⟩ := hN t ht hg
      simp at hj
  | @insert i V hi ih =>
      apply ih
      intro C
      obtain ⟨B, N, hN⟩ := h C
      obtain ⟨D, M, hM⟩ := h B
      refine ⟨max B D, max N M, ?_⟩
      intro t ht hg
      obtain ⟨j, hj, hjl, hju⟩ := hN t ((le_max_left _ _).trans ht) hg
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        obtain ⟨k, hk, hkl, hku⟩ := hM t ((le_max_right _ _).trans ht) hg
        rcases Finset.mem_insert.mp hk with hki | hk
        · subst k
          exact False.elim ((not_lt_of_ge hju) hkl)
        · exact ⟨k, hk, (hjl.trans_le hju).trans hkl, hku.trans (le_max_right _ _)⟩
      · exact ⟨j, hj, hjl, hju.trans (le_max_left _ _)⟩

end WindowArithmetic

section WindowObstruction

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- At a date of simultaneous forward control, sustained window growth
above the benchmark would force a pooled surplus in a bounded band above
any prescribed C. The horizon used to obtain the band is a multiple of b. -/
theorem window_surplus_band (S : Schedule I) {b N : ℕ} {c : ℝ}
    (hb : 0 < b) (hc : benchmark (Fintype.card I) < c)
    (h : ∀ t ≥ N, minCount S t + c * (b : ℝ) ≤ minCount S (t + b))
    (C : ℝ) :
    ∃ B : ℝ, ∃ L : ℕ, ∀ t ≥ L,
      (∀ j : ℕ, minCount S (t + j) ≤ minCount S t +
        ((Fintype.card I : ℝ) + 1) * (j : ℝ)) →
      ∃ A ∈ (Finset.univ : Finset I).powerset,
        C < pooledCount S t A - minCount S t ∧
          pooledCount S t A - minCount S t ≤ B := by
  let K : ℝ := Fintype.card I
  let ε := (c - benchmark (Fintype.card I)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hc)
  have hc0 : 0 < c := by linarith only [hc, benchmark_ge_one I]
  have hkb : 0 < ε * (b : ℝ) := mul_pos hε (Nat.cast_pos.mpr hb)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / (ε * (b : ℝ)))
  let d := k * b
  have hgain : C < ε * (d : ℝ) := by
    unfold d
    rw [Nat.cast_mul]
    linarith only [(div_lt_iff₀ hkb).mp hk]
  let H := (K + 1) * (d : ℝ)
  have hH : 0 ≤ H := mul_nonneg (generation_pos (Fintype.card I)).le
    (Nat.cast_nonneg _)
  let B := poolCap (Fintype.card I) d H
  obtain ⟨N', hbig⟩ := window_large (minCount S) (minCount_nonneg S) hb hc0 h
    (max 1 ((1 + 2 * K * B) / ε))
  refine ⟨B, max N N', ?_⟩
  intro t ht hsupport
  have htN := (le_max_left N N').trans ht
  have htN' := (le_max_right N N').trans ht
  have hM : 1 < minCount S t := lt_of_le_of_lt (le_max_left _ _) (hbig t htN')
  have hM0 : 0 < minCount S t := zero_lt_one.trans hM
  have hsmall : 1 + 2 * K * B ≤ ε * minCount S t := by
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp ((le_max_right _ _).trans (hbig t htN').le)
  have hprev (r : ℕ) (hr : t ≤ r) (i : I) : (S r i).Nonempty := by
    apply minCount_forces_lists S _ i
    exact lt_of_le_of_lt (le_max_left _ _) (hbig (r + 1) (by omega))
  let i := minPos S (t + d)
  let A : Finset I := {i}
  let old := ancestors S t d A
  have hA : A.Nonempty := ⟨i, Finset.mem_singleton_self _⟩
  have hold : old.Nonempty := ancestors_nonempty S hA t d hprev
  have hlo (j : I) (_hj : j ∈ old) : minCount S t ≤ rowCount S t j :=
    minCount_le S t j
  have he : rowCount S (t + d) i ≤ minCount S t + H := hsupport d
  have hw (j : I) (hj : j ∈ old) : Walk S t j d i := by
    obtain ⟨q, hq, hjq⟩ := mem_ancestors.mp hj
    have hqi : q = i := Finset.mem_singleton.mp hq
    subst q
    exact hjq
  have hcap : pooledCount S t old ≤ minCount S t + B :=
    pool_le_cap S (le_refl d) hold hH hlo hw he
  have hlast (j : I) (hj : j ∈ A) : Walk S (t + d) j 0 i := by
    have hji : j = i := Finset.mem_singleton.mp hj
    subst j
    exact Walk.here
  have hpool : pooledCount S (t + d) A ≤ pooledCount S t old +
      (d : ℝ) * (benchmark (Fintype.card I) + ε) :=
    ancestry_growth S (D := d) (d := 0) hA hM0 hH hε.le hsmall
      (k := i) t d (le_refl d) hprev hlo hlast he
  have hm : minCount S (t + d) ≤ pooledCount S (t + d) A :=
    row_le_pool S (t + d) (Finset.mem_singleton_self i)
  have hiter : minCount S t + c * (d : ℝ) ≤ minCount S (t + d) :=
    iterate_window (minCount S) h t htN k
  have hid : c * (d : ℝ) = (d : ℝ) * (benchmark (Fintype.card I) + ε) +
      ε * (d : ℝ) := by unfold ε; ring
  refine ⟨old, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
  · linarith only [hgain, hid, hpool, hm, hiter]
  · linarith only [hcap]

/-- For every fixed positive window and every strict excess over the
benchmark, there are arbitrarily late windows below that proposed rate. -/
theorem fixed_window_frequent (S : Schedule I) (b : ℕ) (hb : 0 < b)
    (c : ℝ) (hc : benchmark (Fintype.card I) < c) (N : ℕ) :
    ∃ t ≥ N, (minCount S (t + b) - minCount S t) / (b : ℝ) < c := by
  by_contra hn
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have h (t : ℕ) (ht : N ≤ t) : minCount S t + c * (b : ℝ) ≤ minCount S (t + b) := by
    have he : c ≤ (minCount S (t + b) - minCount S t) / (b : ℝ) :=
      le_of_not_gt (fun hlt => hn ⟨t, ht, hlt⟩)
    linarith only [(le_div_iff₀ hb').mp he]
  exact finite_band_obstruction (Finset.univ : Finset I).powerset
    (fun t A => pooledCount S t A - minCount S t)
    (fun t => ∀ j : ℕ, minCount S (t + j) ≤ minCount S t +
      ((Fintype.card I : ℝ) + 1) * (j : ℝ))
    (late_linear_support (minCount S) (Fintype.card I : ℝ) (minCount_upper S))
    (window_surplus_band S hb hc h)

end WindowObstruction

section FinitePeriod

/-- Pigeonhole for a sequence of subsets, proved using the finite powerset. -/
theorem repeat_finset {J : Type*} [Fintype J] (f : ℕ → Finset J) :
    ∃ n m : ℕ, n < m ∧ f n = f m := by
  classical
  by_contra h
  have hinj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | he | hgt
    · exact False.elim (h ⟨a, b, hlt, hab⟩)
    · exact he
    · exact False.elim (h ⟨b, a, hgt, hab.symm⟩)
  let U := (Finset.univ : Finset J).powerset
  have hsub : (Finset.range (U.card + 1)).image f ⊆ U := by
    intro x _
    exact Finset.mem_powerset.mpr (Finset.subset_univ x)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle
  exact Nat.not_succ_le_self _ hle

variable {I : Type*} [Fintype I] {S : Schedule I} {b : ℕ}

/-- Repetition of a finite reachability relation yields a positive duration
D divisible by the calendar period whose predecessor map is idempotent. -/
theorem PeriodicLists.idempotent_duration (hp : PeriodicLists S b) :
    ∃ D : ℕ, 0 < D ∧ b ∣ D ∧
      ∀ A : Finset I, ancestors S 0 (D + D) A = ancestors S 0 D A := by
  classical
  let rel := fun n : ℕ => (Finset.univ : Finset (I × I)).filter
    (fun p => Walk S 0 p.1 (n * b) p.2)
  obtain ⟨n, m, hnm, he⟩ := repeat_finset rel
  have hrep (i j : I) : Walk S 0 i (n * b) j ↔ Walk S 0 i (m * b) j := by
    have hh : (i, j) ∈ rel n ↔ (i, j) ∈ rel m := by rw [he]
    simpa only [rel, Finset.mem_filter, Finset.mem_univ, true_and] using hh
  let N := n * b
  let P := (m - n) * b
  have hP0 : 0 < P := Nat.mul_pos (Nat.sub_pos_of_lt hnm) hp.1
  have hN : b ∣ N := ⟨n, Nat.mul_comm _ _⟩
  have hP : b ∣ P := ⟨m - n, Nat.mul_comm _ _⟩
  have hNP : N + P = m * b := by
    unfold N P
    rw [← Nat.add_mul, show n + (m - n) = m by omega]
  have h0 (A : Finset I) : ancestors S 0 (N + P) A = ancestors S 0 N A := by
    rw [hNP]
    unfold N
    ext i
    rw [mem_ancestors, mem_ancestors]
    simp only [hrep]
  have hper (x : ℕ) (hx : N ≤ x) (A : Finset I) :
      ancestors S 0 (x + P) A = ancestors S 0 x A := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [show N + r + P = N + P + r by omega,
      ancestors_add S 0 (N + P) r A, ancestors_add S 0 N r A]
    simp only [Nat.zero_add]
    rw [hp.anc_zero (dvd_add hN hP), hp.anc_zero hN, h0]
  let D := (N + 1) * P
  have hD : 0 < D := Nat.mul_pos (Nat.succ_pos _) hP0
  have hDN : N ≤ D := by
    have hmul := Nat.mul_le_mul_left (N + 1) (show 1 ≤ P from hP0)
    rw [Nat.mul_one] at hmul
    exact (Nat.le_succ _).trans hmul
  have hbD : b ∣ D := by
    refine ⟨(N + 1) * (m - n), ?_⟩
    unfold D P
    ring
  have hiter (A : Finset I) (r : ℕ) :
      ancestors S 0 (D + r * P) A = ancestors S 0 D A := by
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Nat.succ_mul r P, ← Nat.add_assoc, hper _ (by omega), ih]
  exact ⟨D, hD, hbD, fun A => hiter A (N + 1)⟩

/-- A group at one recurring calendar phase, closed under D-step ancestry,
with a walk from every member to every other member after D steps. -/
structure PeriodicGroup (S : Schedule I) (b D : ℕ) (A : Finset I) : Prop where
  pos : 0 < D
  aligned : b ∣ D
  members : A.Nonempty
  closed : ∀ t, b ∣ t → ancestors S t D A = A
  connected : ∀ t, b ∣ t → ∀ i ∈ A, ∀ j ∈ A, Walk S t i D j

variable [DecidableEq I] [Nonempty I]

theorem PeriodicLists.group (hp : PeriodicLists S b)
    (hne : ∀ t i, (S t i).Nonempty) :
    ∃ D : ℕ, ∃ A : Finset I, PeriodicGroup S b D A := by
  obtain ⟨D, hD, hbD, hid⟩ := hp.idempotent_duration
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image (Finset.univ : Finset I)
    (fun i => (ancestors S 0 D {i}).card) Finset.univ_nonempty
  let A := ancestors S 0 D {v}
  have hA : A.Nonempty := ancestors_nonempty S (Finset.singleton_nonempty v)
    0 D (fun t _ i => hne t i)
  have heA : ancestors S 0 D A = A := by
    have h := hid {v}
    rw [ancestors_add S 0 D D, Nat.zero_add, hp.anc_zero hbD] at h
    exact h
  have hreach (i : I) (hi : i ∈ A) (j : I) (hj : j ∈ A) : Walk S 0 i D j := by
    have hsub : ancestors S 0 D {j} ⊆ A := by
      intro k hk
      obtain ⟨l, hl, hkl⟩ := mem_ancestors.mp hk
      have hlj : l = j := Finset.mem_singleton.mp hl
      subst l
      rw [← heA]
      exact mem_ancestors.mpr ⟨j, hj, hkl⟩
    have he : ancestors S 0 D {j} = A :=
      Finset.eq_of_subset_of_card_le hsub (hv j (Finset.mem_univ _))
    have him : i ∈ ancestors S 0 D {j} := by rw [he]; exact hi
    obtain ⟨l, hl, hil⟩ := mem_ancestors.mp him
    have hlj : l = j := Finset.mem_singleton.mp hl
    subst l
    exact hil
  refine ⟨D, A, hD, hbD, hA, ?_, ?_⟩
  · intro t ht
    rw [hp.anc_zero ht, heA]
  · intro t ht i hi j hj
    exact (hp.walk_shift ht D i j).mpr (hreach i hi j hj)

end FinitePeriod

section PeriodicArithmetic

/-- An affine bound on increments separated by D propagates from a finite
initial interval. The same constant works at every allowed phase shift. -/
theorem affine_on_multiples (f : ℕ → ℝ) {b D N : ℕ} (hD : 0 < D)
    (hbD : b ∣ D) (s : ℝ)
    (h : ∀ t ≥ N, b ∣ t → f (t + D) ≤ f t + (D : ℝ) * s) :
    ∃ C : ℝ, ∀ t : ℕ, b ∣ t → f t ≤ C + (t : ℝ) * s := by
  let g := fun t : ℕ => f t - (t : ℝ) * s
  have hne : (Finset.range (N + D)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image (Finset.range (N + D)) g hne
  refine ⟨g w, ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      intro ht
      by_cases hs : t < N + D
      · have hbase : f t - (t : ℝ) * s ≤ g w := hw t (Finset.mem_range.mpr hs)
        linarith only [hbase]
      · let u := t - D
        have he : u + D = t := by unfold u; omega
        have hu : b ∣ u := Nat.dvd_sub ht hbD
        have huN : N ≤ u := by unfold u; omega
        have hih := ih u (by unfold u; omega) hu
        have hstep := h u huN hu
        rw [← he, Nat.cast_add]
        linarith only [hih, hstep]

end PeriodicArithmetic

section PeriodicBound

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  {S : Schedule I} {b D : ℕ} {A : Finset I}

theorem rowCount_floor (S : Schedule I) (hne : ∀ t i, (S t i).Nonempty)
    (t : ℕ) (i : I) : (t : ℝ) + 1 ≤ rowCount S t i := by
  induction t generalizing i with
  | zero => simp [rowCount_zero]
  | succ t ih =>
      obtain ⟨j, hj⟩ := hne t i
      rw [Nat.cast_succ]
      linarith only [ih j, count_edge S t hj]

/-- A block with a bounded three-block count increase has refined growth.
For the other blocks the coarse growth bound is paid for by the increase
of a single recurring position. -/
theorem PeriodicGroup.block (G : PeriodicGroup S b D A)
    (hne : ∀ t i, (S t i).Nonempty) {a : I} (ha : a ∈ A)
    {ε H : ℝ} (hε : 0 < ε) (hH : 0 ≤ H)
    (hbad : (D : ℝ) * (Fintype.card I : ℝ) ≤ ε * H)
    {t : ℕ} (ht : b ∣ t)
    (hsmall : 1 + 2 * (Fintype.card I : ℝ) * poolCap (Fintype.card I) (D + D) H ≤
      ε * ((t : ℝ) + 1)) :
    pooledCount S (t + D + D) A ≤ pooledCount S (t + D) A +
      (D : ℝ) * (benchmark (Fintype.card I) + ε) +
      ε * (rowCount S (t + D + D + D) a - rowCount S t a) := by
  have ht' : b ∣ t + D := dvd_add ht G.aligned
  have ht'' : b ∣ t + D + D := dvd_add ht' G.aligned
  have hmin (i : I) (hi : i ∈ A) : rowCount S t a ≤ rowCount S (t + D) i :=
    (le_add_of_nonneg_right (Nat.cast_nonneg D)).trans
      (G.connected t ht a ha i hi).gain
  have hmid : rowCount S (t + D) a ≤ rowCount S (t + D + D) a :=
    (le_add_of_nonneg_right (Nat.cast_nonneg D)).trans
      (G.connected _ ht' a ha a ha).gain
  have hlate : rowCount S (t + D + D) a ≤ rowCount S (t + D + D + D) a :=
    (le_add_of_nonneg_right (Nat.cast_nonneg D)).trans
      (G.connected _ ht'' a ha a ha).gain
  have hdiff := sub_nonneg.mpr (((hmin a ha).trans hmid).trans hlate)
  by_cases hgood : rowCount S (t + D + D + D) a ≤ rowCount S t a + H
  · have hstart : ∀ i ∈ ancestors S (t + D) D A,
        rowCount S t a ≤ rowCount S (t + D) i := by
      rw [G.closed _ ht']
      exact hmin
    have hfloor := rowCount_floor S hne t a
    have hM : 0 < rowCount S t a := lt_of_lt_of_le (generation_pos t) hfloor
    have hsmall' := hsmall.trans (mul_le_mul_of_nonneg_left hfloor hε.le)
    have h := ancestry_growth S (D := D + D) (d := D) G.members hM hH hε.le
      hsmall' (k := a) (t + D) D (le_refl _) (fun r _ i => hne r i) hstart
      (fun j hj => G.connected _ ht'' j hj a ha) hgood
    rw [G.closed _ ht'] at h
    exact h.trans (le_add_of_nonneg_right (mul_nonneg hε.le hdiff))
  · have h := ancestors_coarse S A (t + D) D
    rw [G.closed _ ht'] at h
    have hgap : H ≤ rowCount S (t + D + D + D) a - rowCount S t a := by
      linarith only [lt_of_not_ge hgood]
    have hb := hbad.trans (mul_le_mul_of_nonneg_left hgap hε.le)
    have hβ : 0 ≤ (D : ℝ) * (benchmark (Fintype.card I) + ε) :=
      mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (zero_le_one.trans (benchmark_ge_one I)) hε.le)
    linarith only [h, hb, hβ]

/-- The three consecutive individual counts telescope the exceptional-block
charge while keeping a single moving pooled count. -/
def periodicPotential (S : Schedule I) (D : ℕ) (A : Finset I) (a : I) (ε : ℝ)
    (t : ℕ) : ℝ :=
  pooledCount S (t + D) A - ε *
    (rowCount S t a + rowCount S (t + D) a + rowCount S (t + D + D) a)

theorem PeriodicGroup.upper (G : PeriodicGroup S b D A)
    (hne : ∀ t i, (S t i).Nonempty) {a : I} (ha : a ∈ A)
    (c : ℝ) (hc : benchmark (Fintype.card I) < c) :
    ∃ N : ℕ, ∀ t ≥ N, b ∣ t → rowRate S a t ≤ c := by
  let K : ℝ := Fintype.card I
  let β := benchmark (Fintype.card I)
  let ε := (c - β) / (2 + 3 * K)
  have hK : 1 ≤ K := real_card_one_le I
  have hden : 0 < 2 + 3 * K := by linarith only [hK]
  have hε : 0 < ε := div_pos (sub_pos.mpr hc) hden
  have heq : ε * (2 + 3 * K) = c - β := div_mul_cancel₀ _ hden.ne'
  let H := ((D : ℝ) * K) / ε
  have hH : 0 ≤ H := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hK)) hε.le
  have hbad : (D : ℝ) * K ≤ ε * H := by
    unfold H
    rw [mul_comm ε, div_mul_cancel₀ _ hε.ne']
  let B := 1 + 2 * K * poolCap (Fintype.card I) (D + D) H
  obtain ⟨N, hN⟩ := exists_nat_gt (B / ε)
  let f := periodicPotential S D A a ε
  have hstep (t : ℕ) (hnt : N ≤ t) (ht : b ∣ t) :
      f (t + D) ≤ f t + (D : ℝ) * (β + ε) := by
    have hcast : (N : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hnt
    have hbt : B / ε ≤ (t : ℝ) + 1 :=
      hN.le.trans (hcast.trans (le_add_of_nonneg_right zero_le_one))
    have hsmall : B ≤ ε * ((t : ℝ) + 1) := by
      rw [mul_comm ε]
      exact (div_le_iff₀ hε).mp hbt
    have hblock := G.block hne ha hε hH hbad ht hsmall
    unfold f periodicPotential β
    linarith only [hblock]
  obtain ⟨C, hC⟩ := affine_on_multiples f G.pos G.aligned (β + ε) hstep
  obtain ⟨T, hT⟩ := exists_nat_gt ((C + ε * (3 + 3 * (D : ℝ) * K)) / ε)
  refine ⟨T, ?_⟩
  intro t ht hbt
  have hsum : rowCount S t a + rowCount S (t + D) a + rowCount S (t + D + D) a ≤
      3 + 3 * (D : ℝ) * K + 3 * (t : ℝ) * K := by
    have h1 := rowCount_bound S (t + D) a
    have h2 := rowCount_bound S (t + D + D) a
    simp only [Nat.cast_add] at h1 h2
    unfold K
    linarith only [rowCount_bound S t a, h1, h2]
  have hrow : rowCount S t a ≤ pooledCount S (t + D) A :=
    (le_add_of_nonneg_right (Nat.cast_nonneg D)).trans
      ((G.connected t hbt a ha a ha).gain.trans (row_le_pool S (t + D) ha))
  have hpotential : pooledCount S (t + D) A - ε *
      (rowCount S t a + rowCount S (t + D) a + rowCount S (t + D + D) a) ≤
      C + (t : ℝ) * (β + ε) := hC t hbt
  have hct : C + ε * (3 + 3 * (D : ℝ) * K) ≤ ε * (t : ℝ) := by
    rw [mul_comm ε (t : ℝ)]
    exact (div_le_iff₀ hε).mp (hT.le.trans (Nat.cast_le.mpr ht))
  have htc : (t : ℝ) * (ε * (2 + 3 * K)) = (t : ℝ) * (c - β) := by rw [heq]
  have hcpos : 0 ≤ c := (zero_le_one.trans (benchmark_ge_one I)).trans hc.le
  unfold rowRate
  apply (div_le_iff₀ (generation_pos t)).mpr
  linarith only [hpotential, hrow, hct, htc, mul_le_mul_of_nonneg_left hsum hε.le, hcpos]

/-- The phase is the generation index modulo b. All occurrences of the
chosen phase are covered, even when D is a strict multiple of b. -/
theorem periodic_upper (S : Schedule I) (b : ℕ) (hp : PeriodicLists S b) :
    ∃ r < b, ∃ i : I, ∀ c : ℝ, benchmark (Fintype.card I) < c →
      ∃ N : ℕ, ∀ n ≥ N, rowRate S i (r + b * n) ≤ c := by
  classical
  by_cases hempty : ∃ t i, S t i = ∅
  · obtain ⟨t, i, hi⟩ := hempty
    let r := (t + 1) % b
    let q := (t + 1) / b
    have hq : r + b * q = t + 1 := Nat.mod_add_div _ _
    refine ⟨r, Nat.mod_lt _ hp.1, i, ?_⟩
    intro c hc
    refine ⟨q, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have he : r + b * (q + k) = b * k + t + 1 := by
      rw [Nat.mul_add, ← Nat.add_assoc, hq]
      omega
    have hlist : S (b * k + t) i = ∅ :=
      (hp.shift (show b ∣ b * k from ⟨k, rfl⟩) t i).trans hi
    rw [he, rowRate, rowCount_step, hlist, pooledCount_empty, zero_add]
    have hle : 1 / (((b * k + t + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (generation_pos _)).mpr
      rw [one_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact hle.trans ((benchmark_ge_one I).trans hc.le)
  · have hne (t : ℕ) (i : I) : (S t i).Nonempty := by
      by_contra h
      exact hempty ⟨t, i, Finset.not_nonempty_iff_eq_empty.mp h⟩
    obtain ⟨D, A, G⟩ := hp.group hne
    obtain ⟨a, ha⟩ := G.members
    refine ⟨0, hp.1, a, ?_⟩
    intro c hc
    obtain ⟨N, hN⟩ := G.upper hne ha c hc
    refine ⟨N, ?_⟩
    intro n hn
    have hbn : n ≤ b * n := by
      have hh := Nat.mul_le_mul_right n (show 1 ≤ b from hp.1)
      simpa only [Nat.one_mul] using hh
    rw [Nat.zero_add]
    exact hN _ (hn.trans hbn) ⟨n, rfl⟩

theorem fixed_upper (S : Schedule I) (hs : FixedLists S) :
    ∃ i : I, ∀ c : ℝ, benchmark (Fintype.card I) < c →
      ∃ N : ℕ, ∀ n ≥ N, rowRate S i n ≤ c := by
  have hp : PeriodicLists S 1 := ⟨Nat.zero_lt_one,
    fun t i => (hs (t + 1) i).trans (hs t i).symm⟩
  obtain ⟨r, hr, i, hi⟩ := periodic_upper S 1 hp
  have hr0 : r = 0 := by omega
  subst r
  exact ⟨i, by simpa using hi⟩

end PeriodicBound

section RealRateLimits

open Filter

/-- This direction also covers functions with no eventual lower bound.
For real-valued liminf the empty supremum is zero. -/
theorem liminf_le_from_tails (f : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ c : ℝ, (∀ᶠ n in atTop, c ≤ f n) → c ≤ b) :
    liminf f atTop ≤ b := by
  let A : Set ℝ := {c | ∀ᶠ n in atTop, c ≤ f n}
  change sSup A ≤ b
  by_cases hA : A.Nonempty
  · exact csSup_le hA (fun c hc => h c hc)
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, Real.sSup_empty]
    exact hb

theorem le_liminf_from_tail (f : ℕ → ℝ) {R c : ℝ} (hu : ∀ n, f n ≤ R)
    (h : ∀ᶠ n in atTop, c ≤ f n) : c ≤ liminf f atTop := by
  let A : Set ℝ := {a | ∀ᶠ n in atTop, a ≤ f n}
  change c ≤ sSup A
  have hbd : BddAbove A := by
    refine ⟨R, ?_⟩
    intro a ha
    have he : ∀ᶠ n in atTop, a ≤ f n := ha
    obtain ⟨n, hn⟩ := he.exists
    exact hn.trans (hu n)
  exact le_csSup hbd h

theorem tail_from_lt_liminf (f : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : c < liminf f atTop) : ∀ᶠ n in atTop, c ≤ f n := by
  by_contra hn
  apply (not_le_of_gt h)
  apply liminf_le_from_tails f hc
  intro a ha
  by_contra hac
  exact hn (ha.mono (fun _ he => (lt_of_not_ge hac).le.trans he))

theorem limsup_le_from_tails (f : ℕ → ℝ) {b : ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ c : ℝ, b < c → ∃ N : ℕ, ∀ n ≥ N, f n ≤ c) :
    limsup f atTop ≤ b := by
  let A : Set ℝ := {c | ∀ᶠ n in atTop, f n ≤ c}
  change sInf A ≤ b
  have hbd : BddBelow A := by
    refine ⟨0, ?_⟩
    intro a ha
    have he : ∀ᶠ n in atTop, f n ≤ a := ha
    obtain ⟨n, hn⟩ := he.exists
    exact (hf n).trans hn
  by_contra hn
  obtain ⟨c, hbc, hcs⟩ := exists_between (lt_of_not_ge hn)
  have hc : c ∈ A := eventually_atTop.2 (h c hbc)
  exact (not_lt_of_ge (csInf_le hbd hc)) hcs

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem rowRate_nonneg (S : Schedule I) (i : I) (t : ℕ) : 0 ≤ rowRate S i t := by
  unfold rowRate rowCount
  exact div_nonneg (energy_nonneg _) (generation_pos t).le

theorem rowRate_le_card (S : Schedule I) (i : I) (t : ℕ) :
    rowRate S i t ≤ (Fintype.card I : ℝ) := by
  apply (div_le_iff₀ (generation_pos t)).mpr
  rw [mul_comm]
  exact (row_le_pool S t (Finset.mem_univ i)).trans (pooledCount_univ_bound S t)

variable [Nonempty I]

/-- The literal fixed-window liminf assertion with the economic
one-generation time unit and an arbitrary positive integer window. -/
theorem fixed_window_liminf (S : Schedule I) (b : ℕ) (hb : 0 < b) :
    liminf (fun t => (minCount S (t + b) - minCount S t) / (b : ℝ)) atTop ≤
      benchmark (Fintype.card I) := by
  apply liminf_le_from_tails _ (zero_le_one.trans (benchmark_ge_one I))
  intro c he
  by_contra h
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  obtain ⟨t, ht, hlt⟩ := fixed_window_frequent S b hb c (lt_of_not_ge h) N
  exact (not_lt_of_ge (hN t ht)) hlt

/-- Ordinary fixed lists need no convergence assumption on individual rates. -/
theorem fixed_lists_limsup (S : Schedule I) (hs : FixedLists S) :
    ∃ i, limsup (rowRate S i) atTop ≤ benchmark (Fintype.card I) := by
  obtain ⟨i, hi⟩ := fixed_upper S hs
  exact ⟨i, limsup_le_from_tails _ (rowRate_nonneg S i) hi⟩

/-- One position and one calendar phase obey the same bound throughout
a periodic schedule. -/
theorem periodic_lists_limsup (S : Schedule I) (b : ℕ) (hp : PeriodicLists S b) :
    ∃ r < b, ∃ i, limsup (fun n : ℕ => rowRate S i (r + b * n)) atTop ≤
      benchmark (Fintype.card I) := by
  obtain ⟨r, hr, i, hi⟩ := periodic_upper S b hp
  exact ⟨r, hr, i, limsup_le_from_tails _ (fun n => rowRate_nonneg S i (r + b * n)) hi⟩

/-- Finiteness permits a single strictly positive margin above two for all
positions, even when the position attaining the current minimum changes. -/
theorem every_position_iff_minimum (S : Schedule I) :
    (∀ i, 2 < liminf (rowRate S i) atTop) ↔ 2 < liminf (minimumRate S) atTop := by
  have hu (t : ℕ) : minimumRate S t ≤ (Fintype.card I : ℝ) :=
    (div_le_iff₀ (generation_pos t)).mpr (minCount_upper S t)
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset I)
      (fun j => liminf (rowRate S j) atTop) Finset.univ_nonempty
    obtain ⟨c, hc, hci⟩ := exists_between (h i)
    have hc0 : 0 ≤ c := by linarith only [hc]
    have hall : ∀ᶠ t in atTop, ∀ j, c ≤ rowRate S j t := by
      apply eventually_all.mpr
      intro j
      exact tail_from_lt_liminf _ hc0 (hci.trans_le (hi j (Finset.mem_univ _)))
    have htail : ∀ᶠ t in atTop, c ≤ minimumRate S t :=
      hall.mono (fun t ht => ht (minPos S t))
    exact hc.trans_le (le_liminf_from_tail (minimumRate S) hu htail)
  · intro h i
    obtain ⟨c, hc, hcm⟩ := exists_between h
    have hc0 : 0 ≤ c := by linarith only [hc]
    have htail := tail_from_lt_liminf (minimumRate S) hc0 hcm
    exact hc.trans_le (le_liminf_from_tail (rowRate S i) (rowRate_le_card S i)
      (htail.mono (fun t ht => ht.trans (minimumRate_le S t i))))

open scoped Topology

/-- The directed 298-position example has a lower asymptotic rate above
two at each position and at the cohort minimum. At least one recurring
position has no ordinary rate limit. -/
theorem asymmetric_geometric_lower_rates :
    ∃ S : Schedule (Fin 149 ⊕ Fin 149),
      (∀ N : ℕ, ∃ t ≥ N, AsymmetricAt S t) ∧
      (∀ i, 200005 / 100000 ≤ liminf (rowRate S i) atTop) ∧
      2 < liminf (minimumRate S) atTop ∧
      ¬ ∃ l : (Fin 149 ⊕ Fin 149) → ℝ,
        ∀ i, Tendsto (rowRate S i) atTop (𝓝 (l i)) := by
  obtain ⟨S, hasym, hrate, hn⟩ := asymmetric_geometric_example
  have hlim (i : Fin 149 ⊕ Fin 149) : 200005 / 100000 ≤ liminf (rowRate S i) atTop := by
    apply le_liminf_from_tail (rowRate S i) (rowRate_le_card S i)
    exact (eventually_ge_atTop (1 : ℕ)).mono (fun t ht => hrate t ht i)
  refine ⟨S, hasym, hlim, (every_position_iff_minimum S).mp ?_, hn⟩
  intro i
  exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < 200005 / 100000) (hlim i)

end RealRateLimits

end FE152



namespace FE152

section FullObservation

open Filter
open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem rowCount_positive (S : Schedule I) (t : ℕ) (i : I) :
    0 < rowCount S t i := by
  cases t with
  | zero => rw [rowCount_zero]; exact zero_lt_one
  | succ t =>
      rw [rowCount_step]
      apply add_pos_of_nonneg_of_pos _ zero_lt_one
      unfold pooledCount
      exact energy_nonneg _

/-- Two positions or fewer cannot achieve the proposed strict lower rate,
regardless of how the observation lists change. -/
theorem small_cohort_bound (S : Schedule I) (hK : Fintype.card I ≤ 2)
    (i : I) (t : ℕ) : rowRate S i t ≤ 2 := by
  apply (rowRate_le_card S i t).trans
  have h : (Fintype.card I : ℝ) ≤ ((2 : ℕ) : ℝ) := Nat.cast_le.mpr hK
  simpa using h

/-- The fixed schedule in which every position observes the entire
preceding cohort. -/
def fullSchedule (I : Type*) [Fintype I] : Schedule I := fun _ _ => Finset.univ

theorem fullSchedule_fixed (I : Type*) [Fintype I] : FixedLists (fullSchedule I) :=
  fun _ _ => rfl

theorem fullSchedule_same (i j : I) (t : ℕ) :
    rowRate (fullSchedule I) i t = rowRate (fullSchedule I) j t := by
  cases t with
  | zero => simp [rowRate, rowCount_zero]
  | succ t => simp [rowRate, rowCount_step, fullSchedule]

variable [Nonempty I]

/-- Exact pooled recurrence for full observation, obtained from the
private-coordinate projection rather than from independence of actions. -/
theorem fullSchedule_pool_step (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (t : ℕ) :
    pooledCount (fullSchedule I) (t + 1) Finset.univ =
      ((pooledCount (fullSchedule I) t Finset.univ + 1) /
        (pooledCount (fullSchedule I) t Finset.univ + 1 / (Fintype.card I : ℝ)))^2 *
        (pooledCount (fullSchedule I) t Finset.univ + 1 / (Fintype.card I : ℝ)) := by
  let S := fullSchedule I
  let K : ℝ := Fintype.card I
  let u := stateVector I (t + 1)
  let e := privateVector I (t + 1)
  let x := networkRows S u e t
  let p := poolRows u x Finset.univ
  let f := teamMean K Finset.univ (e (t + 1))
  have hf : SignalFrame u e (t + 1) := history_frame I (t + 1)
  have hb : PrivateBatch u (rowSpan x Finset.univ) (e (t + 1)) :=
    hf.batch S (le_refl (t + 1)) Finset.univ
  have hp : IsPool u (rowSpan x Finset.univ) p := poolRows_spec u x Finset.univ
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (real_card_one_le I)
  have hsize : ((Finset.univ : Finset I).card : ℝ) = K := by
    rw [Finset.card_univ]
  have hmean : (∀ v ∈ rowSpan x Finset.univ, inner ℝ f v = 0) ∧
      inner ℝ u f = 1 ∧ energy f = 1 / K := hb.mean_stats hK hsize
  have hperp : inner ℝ p f = 0 :=
    (show inner ℝ p f = inner ℝ f p from real_inner_comm _ _).trans (hmean.1 p hp.mem)
  have hform : poolRows u (networkRows S u e (t + 1)) Finset.univ =
      ((energy p + 1) / (energy p + 1 / K)) • (p + f) := by
    rw [networkRows]
    exact hb.broadcast (y := fun i => poolRows u x (S t i)) hK hsize hp.mem
      hp.calibrated (fun _ _ => rfl)
  have hnow : pooledCount S t Finset.univ = energy p :=
    hf.pooledCount_eq S (Nat.le_succ t) Finset.univ
  change pooledCount S (t + 1) Finset.univ =
    ((pooledCount S t Finset.univ + 1) / (pooledCount S t Finset.univ + 1 / K))^2 *
      (pooledCount S t Finset.univ + 1 / K)
  rw [hf.pooledCount_eq S (le_refl (t + 1)) Finset.univ, hnow, hform,
    energy_smul, energy_add, hmean.2.2, hperp, mul_zero, add_zero]

theorem fullSchedule_pool_lower (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (t : ℕ) :
    (Fintype.card I : ℝ) + (t : ℝ) * benchmark (Fintype.card I) ≤
      pooledCount (fullSchedule I) t Finset.univ := by
  induction t with
  | zero => simp [pooledCount_zero]
  | succ t ih =>
      have hnonneg : 0 ≤ (t : ℝ) * benchmark (Fintype.card I) :=
        mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (benchmark_ge_one I))
      have hR : (Fintype.card I : ℝ) ≤ pooledCount (fullSchedule I) t Finset.univ :=
        (le_add_of_nonneg_right hnonneg).trans ih
      have h := (broadcast_factor (real_card_one_le I) hR).2.1
      rw [fullSchedule_pool_step, Nat.cast_succ]
      unfold benchmark at ih ⊢
      linarith only [ih, h]

/-- The fixed-list upper bound is attained simultaneously at every
position by full observation. -/
theorem fullSchedule_sharp (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (i : I) : Tendsto (rowRate (fullSchedule I) i) atTop
      (𝓝 (benchmark (Fintype.card I))) := by
  let S := fullSchedule I
  let β := benchmark (Fintype.card I)
  have hlo (t : ℕ) : (t : ℝ) * β - β + 1 ≤ rowCount S t i := by
    cases t with
    | zero =>
        rw [rowCount_zero, Nat.cast_zero, zero_mul]
        have hβ : 1 ≤ β := benchmark_ge_one I
        linarith only [hβ]
    | succ t =>
        have h := fullSchedule_pool_lower I t
        rw [rowCount_step, Nat.cast_succ]
        change ((t : ℝ) + 1) * β - β + 1 ≤ pooledCount (fullSchedule I) t Finset.univ + 1
        unfold β
        linarith only [h, Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  obtain ⟨a, ha⟩ := fixed_upper S (fullSchedule_fixed I)
  apply tendsto_order.2
  constructor
  · intro c hc
    have hd : 0 < β - c := sub_pos.mpr hc
    obtain ⟨N, hN⟩ := exists_nat_gt ((β + c) / (β - c))
    refine (eventually_ge_atTop N).mono ?_
    intro t ht
    have hh : β + c < (t : ℝ) * (β - c) :=
      (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr ht))
    change c < rowCount S t i / ((t : ℝ) + 1)
    apply (lt_div_iff₀ (generation_pos t)).mpr
    linarith only [hh, hlo t]
  · intro c hc
    obtain ⟨d, hd, hdc⟩ := exists_between hc
    obtain ⟨N, hN⟩ := ha d hd
    refine (eventually_ge_atTop N).mono ?_
    intro t ht
    rw [fullSchedule_same i a t]
    exact (hN t ht).trans_lt hdc

end FullObservation

open MeasureTheory
open scoped ENNReal NNReal

section ProductGaussian

/-- The signal variance as a nonnegative real for Mathlib's Gaussian law. -/
def privateVariance (P : Parameters) : ℝ≥0 := ⟨P.sigma^2, sq_nonneg _⟩

theorem privateVariance_pos (P : Parameters) : 0 < privateVariance P := by
  change (0 : ℝ) < P.sigma^2
  exact pow_pos P.sigma_pos _

/-- Lebesgue mass of a centered Gaussian kernel. Using the defining
integral avoids a dependency on the closed-form Gaussian integral. -/
def kernelMass (c : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-c * x^2))

theorem kernelMass_pos {c : ℝ} (hc : 0 < c) : 0 < kernelMass c := by
  let a := ENNReal.ofReal (Real.exp (-c))
  have ha : 0 < a := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have he : (∫⁻ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun _ => a) x) = a := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  apply ha.trans_le
  rw [← he]
  unfold kernelMass
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
    have hx2 : x^2 ≤ 1 := by
      rw [pow_two]
      exact (mul_le_of_le_one_right hx.1 hx.2).trans hx.2
    have hcmp := mul_le_mul_of_nonpos_left hx2 (neg_nonpos.mpr hc.le)
    rw [mul_one] at hcmp
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hcmp)
  · simp [hx]

/-- On each pair of unit intervals at distance n from zero, the
Gaussian kernel is bounded by exp(-c)^n. The resulting geometric series
has finite mass for every positive precision c. -/
theorem kernelMass_ne_top {c : ℝ} (hc : 0 < c) : kernelMass c ≠ ⊤ := by
  let q := Real.exp (-c)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  let B : ℕ → Set ℝ := fun n =>
    Set.Icc (n : ℝ) ((n : ℝ) + 1) ∪ Set.Icc (-((n : ℝ) + 1)) (-(n : ℝ))
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_Icc.union measurableSet_Icc
  have hvol (n : ℕ) : volume (B n) ≤ ENNReal.ofReal (2 : ℝ) := by
    unfold B
    apply le_trans (measure_union_le _ _)
    rw [Real.volume_Icc, Real.volume_Icc,
      show (n : ℝ) + 1 - (n : ℝ) = 1 by ring,
      show -(n : ℝ) - (-((n : ℝ) + 1)) = 1 by ring,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  let g : ℕ → ℝ → ℝ≥0∞ := fun n =>
    (B n).indicator (fun _ => ENNReal.ofReal (q^n))
  have hgm (n : ℕ) : Measurable (g n) := measurable_const.indicator (hB n)
  have hpoint (x : ℝ) : ENNReal.ofReal (Real.exp (-c * x^2)) ≤ ∑' n, g n x := by
    let n := ⌊|x|⌋₊
    have hlo : (n : ℝ) ≤ |x| := Nat.floor_le (abs_nonneg x)
    have hhi : |x| < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hx : x ∈ B n := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h] at hlo hhi
        exact Or.inl ⟨hlo, hhi.le⟩
      · rw [abs_of_nonpos h] at hlo hhi
        exact Or.inr ⟨by linarith only [hhi], by linarith only [hlo]⟩
    have hn2 : (n : ℝ) ≤ x^2 := by
      by_cases hz : n = 0
      · rw [hz, Nat.cast_zero]
        exact sq_nonneg _
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have hh : ((1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.pos_of_ne_zero hz)
        simpa only [Nat.cast_one] using hh
      have hh := mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) n) hlo
      rw [← pow_two, ← pow_two, sq_abs] at hh
      linarith only [hh, mul_le_mul_of_nonneg_left hn1 (Nat.cast_nonneg (α := ℝ) n)]
    calc
      _ ≤ g n x := by
        unfold g
        rw [Set.indicator_of_mem hx]
        apply ENNReal.ofReal_le_ofReal
        unfold q
        rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_comm (n : ℝ)]
        exact mul_le_mul_of_nonpos_left hn2 (neg_nonpos.mpr hc.le)
      _ ≤ ∑' m, g m x := le_tsum (fun m : ℕ => g m x) n
  have hterm (n : ℕ) : (∫⁻ x : ℝ, g n x) ≤ ENNReal.ofReal (q^n * 2) := by
    unfold g
    rw [lintegral_indicator (hB n), setLIntegral_const,
      ENNReal.ofReal_mul (pow_nonneg hq0 n)]
    exact mul_le_mul_of_nonneg_left (hvol n) bot_le
  have hsum : Summable (fun n : ℕ => q^n * 2) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_right (2 : ℝ)
  have hnon (n : ℕ) : 0 ≤ q^n * 2 := mul_nonneg (pow_nonneg hq0 n) (by norm_num)
  apply ne_of_lt
  calc
    kernelMass c ≤ ∫⁻ x : ℝ, ∑' n, g n x := lintegral_mono hpoint
    _ = ∑' n, ∫⁻ x : ℝ, g n x :=
      lintegral_tsum (fun n => (hgm n).aemeasurable)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (q^n * 2) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' n : ℕ, q^n * 2) :=
      (ENNReal.ofReal_tsum_of_nonneg hnon hsum).symm
    _ < ⊤ := by simp

/-- The unique normalizing multiplier for the Gaussian kernel with
variance parameter sigma squared. -/
def normalFactor (P : Parameters) : ℝ :=
  ((kernelMass ((2 * P.sigma^2)⁻¹))⁻¹).toReal

def privateDensity (P : Parameters) (θ x : ℝ) : ℝ :=
  normalFactor P * Real.exp (-(x - θ)^2 / (2 * P.sigma^2))

def privatePDF (P : Parameters) (θ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (privateDensity P θ x)

theorem privateDensity_nonneg (P : Parameters) (θ x : ℝ) :
    0 ≤ privateDensity P θ x :=
  mul_nonneg (show 0 ≤ normalFactor P from ENNReal.toReal_nonneg) (Real.exp_pos _).le

theorem privatePDF_measurable (P : Parameters) (θ : ℝ) :
    Measurable (privatePDF P θ) := by
  unfold privatePDF privateDensity
  fun_prop

/-- The private Gaussian law with mean θ and variance sigma squared,
defined directly by its Lebesgue density. -/
def privateLaw (P : Parameters) (θ : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity (privatePDF P θ)

theorem translate_scalar_integral (f : ℝ → ℝ≥0∞) (a : ℝ) :
    (∫⁻ t, f (t + a)) = ∫⁻ t, f t := by
  rw [lintegral_add_right_eq_self]

/-- Normalization follows from positive finite kernel mass and translation
invariance of Lebesgue measure for every admissible standard deviation. -/
theorem privatePDF_unit (P : Parameters) (θ : ℝ) :
    (∫⁻ x, privatePDF P θ x) = 1 := by
  let c : ℝ := (2 * P.sigma^2)⁻¹
  let f : ℝ → ℝ := fun x => Real.exp (-c * x^2)
  have hv : 0 < P.sigma^2 := pow_pos P.sigma_pos _
  have hc : 0 < c := inv_pos.mpr (mul_pos (by norm_num) hv)
  have hfactor : 0 ≤ normalFactor P := ENNReal.toReal_nonneg
  have hnorm : ENNReal.ofReal (normalFactor P) = (kernelMass c)⁻¹ :=
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (kernelMass_pos hc).ne')
  have hmass : (∫⁻ x : ℝ, ENNReal.ofReal (f x)) = kernelMass c := rfl
  have he (x : ℝ) : privatePDF P θ x = ENNReal.ofReal (normalFactor P) *
      ENNReal.ofReal (f (x + -θ)) := by
    have harg : -(x - θ)^2 / (2 * P.sigma^2) = -c * (x + -θ)^2 := by
      unfold c
      rw [div_eq_mul_inv, sub_eq_add_neg]
      ring
    rw [privatePDF, privateDensity, ENNReal.ofReal_mul hfactor, harg]
    <;> rfl
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (f (x + -θ))) := by
    unfold f
    fun_prop
  have hshift : (∫⁻ x : ℝ, ENNReal.ofReal (f (x + -θ))) =
      ∫⁻ x : ℝ, ENNReal.ofReal (f x) :=
    translate_scalar_integral (fun x => ENNReal.ofReal (f x)) (-θ)
  simp only [he]
  rw [lintegral_const_mul _ hm, hshift, hmass, hnorm]
  exact ENNReal.inv_mul_cancel (kernelMass_pos hc).ne' (kernelMass_ne_top hc)

theorem privateLaw_probability (P : Parameters) (θ : ℝ) :
    IsProbabilityMeasure (privateLaw P θ) := by
  constructor
  rw [privateLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact privatePDF_unit P θ

theorem privatePDF_test (P : Parameters) (θ : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ x, g x ∂privateLaw P θ) =
      ∫⁻ x, privatePDF P θ x * g x := by
  unfold privateLaw
  apply lintegral_withDensity_eq_lintegral_mul
  · exact privatePDF_measurable P θ
  · exact hg

variable {J : Type*} [Fintype J]

/-- Conditional joint density on any finite set of signal coordinates. -/
def jointDensity (P : Parameters) (θ : ℝ) (s : J → ℝ) : ℝ :=
  ∏ a, privateDensity P θ (s a)

def jointPDF (P : Parameters) (θ : ℝ) (s : J → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (jointDensity P θ s)

theorem jointDensity_nonneg (P : Parameters) (θ : ℝ) (s : J → ℝ) :
    0 ≤ jointDensity P θ s :=
  Finset.prod_nonneg (fun _ _ => privateDensity_nonneg _ _ _)

theorem jointPDF_product (P : Parameters) (θ : ℝ) (s : J → ℝ) :
    jointPDF P θ s = ∏ a, privatePDF P θ (s a) := by
  classical
  have he (A : Finset J) : ENNReal.ofReal (∏ a ∈ A, privateDensity P θ (s a)) =
      ∏ a ∈ A, privatePDF P θ (s a) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi,
          ENNReal.ofReal_mul (privateDensity_nonneg P θ (s i)), ih]
        <;> rfl
  exact he Finset.univ

theorem measurable_coordinate_subproduct (g : J → ℝ → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) (A : Finset J) :
    Measurable (fun s : J → ℝ => ∏ i ∈ A, g i (s i)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact measurable_const
  | @insert i A hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((hg i).comp (measurable_pi_apply i)).mul ih

theorem measurable_coordinate_product (g : J → ℝ → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    Measurable (fun s : J → ℝ => ∏ i, g i (s i)) :=
  measurable_coordinate_subproduct g hg Finset.univ

theorem jointPDF_measurable (P : Parameters) (θ : ℝ) :
    Measurable (fun s : J → ℝ => jointPDF P θ s) := by
  simp only [jointPDF_product]
  exact measurable_coordinate_product (fun _ : J => privatePDF P θ)
    (fun _ => privatePDF_measurable P θ)

/-- The conditional law used throughout is the product of the private
Gaussian densities relative to finite product Lebesgue measure. -/
def signalLaw (P : Parameters) (θ : ℝ) (J : Type*) [Fintype J] : Measure (J → ℝ) :=
  volume.withDensity (fun s => jointPDF P θ s)

theorem signalLaw_test (P : Parameters) (θ : ℝ) {g : (J → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ s, g s ∂signalLaw P θ J) = ∫⁻ s, jointPDF P θ s * g s := by
  unfold signalLaw
  apply lintegral_withDensity_eq_lintegral_mul
  · exact jointPDF_measurable P θ
  · exact hg

theorem translate_integral (f : (J → ℝ) → ℝ≥0∞) (v : J → ℝ) :
    (∫⁻ s, f (s + v)) = ∫⁻ s, f s := by
  rw [lintegral_add_right_eq_self]

/-- Tonelli and translation invariance implement a shear of the product
of a finite signal space and one auxiliary real coordinate. -/
theorem translated_fubini (A B : (J → ℝ) → ℝ → ℝ≥0∞) (v : J → ℝ)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (he : ∀ s t, A (s + t • v) t = B s t) :
    (∫⁻ s, ∫⁻ t, A s t) = ∫⁻ s, ∫⁻ t, B s t := by
  have hm (t : ℝ) : (∫⁻ s, A s t) = ∫⁻ s, B s t := by
    calc
      _ = ∫⁻ s, A (s + t • v) t :=
        (translate_integral (fun s => A s t) (t • v)).symm
      _ = _ := lintegral_congr (fun s => he s t)
  calc
    _ = ∫⁻ t, ∫⁻ s, A s t := lintegral_lintegral_swap hA.aemeasurable
    _ = ∫⁻ t, ∫⁻ s, B s t := lintegral_congr hm
    _ = _ := by
      symm
      exact lintegral_lintegral_swap hB.aemeasurable

/-- A reference density used only for factoring finite product integrals. -/
def unitBand (x : ℝ) : ℝ≥0∞ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) x

theorem unitBand_measurable : Measurable unitBand :=
  measurable_const.indicator measurableSet_Icc

theorem unitBand_reflect (x : ℝ) : (∫⁻ t, unitBand (x - t)) = 1 := by
  have he : (fun t : ℝ => unitBand (x - t)) =
      (Set.Icc (x - 1) x).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext t
    have hm : x - t ∈ Set.Icc (0 : ℝ) 1 ↔ t ∈ Set.Icc (x - 1) x := by
      simp only [Set.mem_Icc]
      constructor
      · rintro ⟨hl, hu⟩
        exact ⟨by linarith only [hu], by linarith only [hl]⟩
      · rintro ⟨hl, hu⟩
        exact ⟨by linarith only [hu], by linarith only [hl]⟩
    by_cases ht : t ∈ Set.Icc (x - 1) x
    · simp [unitBand, ht, hm.mpr ht]
    · simp [unitBand, ht, mt hm.mp ht]
  rw [he, lintegral_indicator measurableSet_Icc, setLIntegral_const,
    Real.volume_Icc, show x - (x - 1) = 1 by ring, ENNReal.ofReal_one, mul_one]

/-- The reference product is the indicator of the unit cube, whose
product Lebesgue measure equals one in every finite dimension. -/
theorem unitBand_product (J : Type*) [Fintype J] :
    (∫⁻ s : J → ℝ, ∏ i, unitBand (s i)) = 1 := by
  classical
  let C : Set (J → ℝ) := Set.univ.pi (fun _ : J => Set.Icc (0 : ℝ) 1)
  have hm (s : J → ℝ) : s ∈ C ↔ ∀ i : J, s i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩
  have hC : MeasurableSet C := by
    have he : C = ⋂ i : J, (fun s : J → ℝ => s i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext s
      simp only [hm, Set.mem_iInter, Set.mem_preimage]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    exact (measurable_pi_apply i) measurableSet_Icc
  have hvol : volume C = 1 := by
    change Measure.pi (fun _ : J => (volume : Measure ℝ))
      (Set.univ.pi (fun _ : J => Set.Icc (0 : ℝ) 1)) = 1
    rw [Measure.pi_pi]
    simp [Real.volume_Icc]
  have he : (fun s : J → ℝ => ∏ i, unitBand (s i)) =
      C.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext s
    change (∏ i, unitBand (s i)) = C.indicator (fun _ => (1 : ℝ≥0∞)) s
    by_cases hs : s ∈ C
    · rw [Set.indicator_of_mem hs]
      refine Finset.prod_eq_one ?_
      intro i _
      rw [unitBand, Set.indicator_of_mem ((hm s).mp hs i)]
    · obtain ⟨i, hi⟩ := not_forall.mp (mt (hm s).mpr hs)
      have hz : unitBand (s i) = 0 := by simp [unitBand, hi]
      have hpr : (∏ j, unitBand (s j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hz
      rw [hpr]
      simp [hs]
  rw [he, lintegral_indicator hC, setLIntegral_const, hvol, one_mul]

/-- Replace one reference coordinate by an arbitrary nonnegative density.
The remaining factor is invariant along that coordinate. This argument
also permits infinite integrals and zero factors. -/
theorem coordinate_factor (i : J) (v : J → ℝ) (hv : v i = 1)
    (W : (J → ℝ) → ℝ≥0∞) (hW : Measurable W)
    (hWv : ∀ s : J → ℝ, ∀ t : ℝ, W (s + t • v) = W s)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s, f (s i) * W s) = (∫⁻ t, f t) * (∫⁻ s, unitBand (s i) * W s) := by
  let A := fun (s : J → ℝ) (t : ℝ) => f (s i) * W s * unitBand (s i - t)
  let B := fun (s : J → ℝ) (t : ℝ) => f (t + s i) * (unitBand (s i) * W s)
  have hX : Measurable (fun p : (J → ℝ) × ℝ => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hA : Measurable (Function.uncurry A) := by
    change Measurable (fun p : (J → ℝ) × ℝ =>
      f (p.1 i) * W p.1 * unitBand (p.1 i - p.2))
    exact ((hf.comp hX).mul (hW.comp measurable_fst)).mul
      (unitBand_measurable.comp (hX.sub measurable_snd))
  have hB : Measurable (Function.uncurry B) := by
    change Measurable (fun p : (J → ℝ) × ℝ =>
      f (p.2 + p.1 i) * (unitBand (p.1 i) * W p.1))
    exact (hf.comp (measurable_snd.add hX)).mul
      ((unitBand_measurable.comp hX).mul (hW.comp measurable_fst))
  have hfirst (s : J → ℝ) : (∫⁻ t, A s t) = f (s i) * W s := by
    have hm : Measurable (fun t : ℝ => unitBand (s i - t)) :=
      unitBand_measurable.comp (measurable_const.sub measurable_id)
    unfold A
    rw [lintegral_const_mul _ hm, unitBand_reflect, mul_one]
  have hmiddle (s : J → ℝ) (t : ℝ) : A (s + t • v) t = B s t := by
    have hshift : (s + t • v) i = s i + t := by simp [hv]
    unfold A B
    rw [hWv, hshift, add_sub_cancel_right, add_comm (s i) t, mul_assoc, mul_comm (W s)]
  have hlast (s : J → ℝ) : (∫⁻ t, B s t) =
      (∫⁻ t, f t) * (unitBand (s i) * W s) := by
    have hm : Measurable (fun t : ℝ => f (t + s i)) :=
      hf.comp (measurable_id.add measurable_const)
    unfold B
    rw [lintegral_mul_const _ hm, translate_scalar_integral f (s i)]
  have hG : Measurable (fun s : J → ℝ => unitBand (s i) * W s) :=
    (unitBand_measurable.comp (measurable_pi_apply i)).mul hW
  calc
    _ = ∫⁻ s, ∫⁻ t, A s t := lintegral_congr (fun s => (hfirst s).symm)
    _ = ∫⁻ s, ∫⁻ t, B s t := translated_fubini A B v hA hB hmiddle
    _ = ∫⁻ s, (∫⁻ t, f t) * (unitBand (s i) * W s) := lintegral_congr hlast
    _ = _ := by rw [lintegral_const_mul _ hG]

/-- Factorization against finite product Lebesgue measure, proved by
replacing unit-interval factors one coordinate at a time. -/
theorem lintegral_coordinate_product (f : J → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ s : J → ℝ, ∏ i, f i (s i)) = ∏ i, ∫⁻ x, f i x := by
  classical
  let g := fun (A : Finset J) (i : J) => if i ∈ A then f i else unitBand
  have hg (A : Finset J) (i : J) : Measurable (g A i) := by
    by_cases hi : i ∈ A
    · simpa only [g, if_pos hi] using hf i
    · simpa only [g, if_neg hi] using unitBand_measurable
  have hprod (A : Finset J) : (∫⁻ s : J → ℝ, ∏ i, g A i (s i)) =
      ∏ i ∈ A, ∫⁻ x, f i x := by
    induction A using Finset.induction_on with
    | empty => simpa [g] using unitBand_product J
    | @insert i A hi ih =>
        let E := (Finset.univ : Finset J).erase i
        let W := fun s : J → ℝ => ∏ j ∈ E, g A j (s j)
        let v : J → ℝ := fun j => if j = i then 1 else 0
        have hW : Measurable W := measurable_coordinate_subproduct (g A) (hg A) E
        have hWv (s : J → ℝ) (t : ℝ) : W (s + t • v) = W s := by
          unfold W
          refine Finset.prod_congr rfl ?_
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [v, hji]
        have he (D : Finset J) (hD : ∀ j : J, j ≠ i → g D j = g A j)
            (s : J → ℝ) : (∏ j, g D j (s j)) = g D i (s i) * W s := by
          have hu : insert i E = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
          have heW : (∏ j ∈ E, g D j (s j)) = W s := by
            unfold W
            refine Finset.prod_congr rfl ?_
            intro j hj
            rw [hD j (Finset.mem_erase.mp hj).1]
          calc
            _ = ∏ j ∈ insert i E, g D j (s j) := by rw [hu]
            _ = _ := by rw [Finset.prod_insert (show i ∉ E by simp [E]), heW]
        have hn (j : J) (hj : j ≠ i) : g (insert i A) j = g A j := by
          simp [g, hj]
        have hnew (s : J → ℝ) : (∏ j, g (insert i A) j (s j)) = f i (s i) * W s := by
          rw [he (insert i A) hn s]
          simp [g]
        have hold (s : J → ℝ) : (∏ j, g A j (s j)) = unitBand (s i) * W s := by
          rw [he A (fun _ _ => rfl) s]
          simp [g, hi]
        simp only [hold] at ih
        simp only [hnew, Finset.prod_insert hi]
        rw [coordinate_factor i v (by simp [v]) W hW hWv (f i) (hf i), ih]
  simpa [g] using hprod Finset.univ

/-- Product testing states conditional independence, including the precise
one-coordinate Gaussian laws. Indicator functions give the rectangle law. -/
theorem signalLaw_independent (P : Parameters) (θ : ℝ) (g : J → ℝ → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    (∫⁻ s, (∏ i, g i (s i)) ∂signalLaw P θ J) =
      ∏ i, ∫⁻ x, g i x ∂privateLaw P θ := by
  let f := fun i : J => fun x : ℝ => privatePDF P θ x * g i x
  have hf (i : J) : Measurable (f i) := (privatePDF_measurable P θ).mul (hg i)
  have hprod := lintegral_coordinate_product f hf
  have he (i : J) := privatePDF_test P θ (hg i)
  rw [signalLaw_test P θ (measurable_coordinate_product g hg)]
  simp only [he, jointPDF_product]
  simpa only [f, Finset.prod_mul_distrib] using hprod

theorem signalLaw_probability (P : Parameters) (θ : ℝ) (J : Type*) [Fintype J] :
    IsProbabilityMeasure (signalLaw P θ J) := by
  letI : IsProbabilityMeasure (privateLaw P θ) := privateLaw_probability P θ
  constructor
  have h := signalLaw_independent P θ (fun _ : J => fun _ => 1)
    (fun _ => measurable_const)
  simpa using h

theorem jointPDF_unit (P : Parameters) (θ : ℝ) (J : Type*) [Fintype J] :
    (∫⁻ s : J → ℝ, jointPDF P θ s) = 1 := by
  have h := (signalLaw_probability P θ J).measure_univ
  unfold signalLaw at h
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h

end ProductGaussian

section TranslationCalculus

variable {J : Type*} [Fintype J]

/-- A translation argument for extracting a one-dimensional marginal.
The auxiliary integral has mass one. Translating along v exchanges its
scalar density with the density in the L direction of the vector law. -/
theorem extract_scalar_density (F : (J → ℝ) → ℝ≥0∞) (f : ℝ → ℝ≥0∞)
    (L : (J → ℝ) → ℝ) (v : J → ℝ)
    (hF : Measurable F) (hf : Measurable f) (hL : Measurable L)
    (hF1 : (∫⁻ s, F s) = 1) (hf1 : (∫⁻ t, f t) = 1)
    (hstep : ∀ s t, L (s + t • v) = t + L s)
    (hexchange : ∀ s t, F (s + t • v) * f (t - L (s + t • v)) =
      F s * f (t + L s))
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ s, F s * g (L s)) = ∫⁻ t, f t * g t := by
  let A := fun (s : J → ℝ) (t : ℝ) => F s * g (L s) * f (t - L s)
  let B := fun (s : J → ℝ) (t : ℝ) => F s * (f (t + L s) * g (t + L s))
  have hA : Measurable (Function.uncurry A) := by
    change Measurable (fun p : (J → ℝ) × ℝ =>
      F p.1 * g (L p.1) * f (p.2 - L p.1))
    exact ((hF.comp measurable_fst).mul (hg.comp (hL.comp measurable_fst))).mul
      (hf.comp (measurable_snd.sub (hL.comp measurable_fst)))
  have hB : Measurable (Function.uncurry B) := by
    change Measurable (fun p : (J → ℝ) × ℝ =>
      F p.1 * (f (p.2 + L p.1) * g (p.2 + L p.1)))
    have hm : Measurable (fun p : (J → ℝ) × ℝ => p.2 + L p.1) :=
      measurable_snd.add (hL.comp measurable_fst)
    exact (hF.comp measurable_fst).mul ((hf.comp hm).mul (hg.comp hm))
  have hfirst (s : J → ℝ) : (∫⁻ t, A s t) = F s * g (L s) := by
    have hm : Measurable (fun t : ℝ => f (t - L s)) :=
      hf.comp (measurable_id.sub measurable_const)
    have hu : (∫⁻ t, f (t - L s)) = 1 := by
      simp only [sub_eq_add_neg]
      exact (translate_scalar_integral f (-L s)).trans hf1
    unfold A
    rw [lintegral_const_mul _ hm, hu, mul_one]
  have hmiddle (s : J → ℝ) (t : ℝ) : A (s + t • v) t = B s t := by
    unfold A B
    rw [mul_right_comm, hexchange s t, hstep, mul_assoc]
  have hlast (s : J → ℝ) : (∫⁻ t, B s t) = F s * (∫⁻ t, f t * g t) := by
    have hm : Measurable (fun t : ℝ => f (t + L s) * g (t + L s)) :=
      (hf.mul hg).comp (measurable_id.add measurable_const)
    unfold B
    rw [lintegral_const_mul _ hm]
    exact congrArg (fun x => F s * x) (translate_scalar_integral (fun t => f t * g t) (L s))
  calc
    _ = ∫⁻ s, ∫⁻ t, A s t := lintegral_congr (fun s => (hfirst s).symm)
    _ = ∫⁻ s, ∫⁻ t, B s t := translated_fubini A B v hA hB hmiddle
    _ = ∫⁻ s, F s * (∫⁻ t, f t * g t) := lintegral_congr hlast
    _ = _ := by rw [lintegral_mul_const _ hF, hF1, one_mul]

end TranslationCalculus

section SignalCoordinates

abbrev Sample (I : Type*) (T : ℕ) := SignalIndex I T → ℝ

variable (I : Type*) [Fintype I] [DecidableEq I] (T : ℕ)

/-- Assemble a raw finite signal sample in the orthonormal history frame. -/
def assemble (s : Sample I T) : History I T :=
  ∑ a, s a • atom I T a

def coordinates (x : History I T) : Sample I T := fun a => inner ℝ x (atom I T a)

theorem assemble_add (s r : Sample I T) :
    assemble I T (s + r) = assemble I T s + assemble I T r := by
  simp only [assemble, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem assemble_smul (c : ℝ) (s : Sample I T) :
    assemble I T (c • s) = c • assemble I T s := by
  simp only [assemble, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem assemble_coordinate (s : Sample I T) (a : SignalIndex I T) :
    inner ℝ (assemble I T s) (atom I T a) = s a := by
  rw [assemble, sum_inner]
  simp [real_inner_smul_left, atom_dot]

theorem assemble_coordinates (x : History I T) :
    assemble I T (coordinates I T x) = x := by
  have htop : rowSpan (atom I T) Finset.univ = ⊤ := by
    rw [rowSpan, Finset.coe_univ, Set.image_univ]
    exact (EuclideanSpace.basisFun (SignalIndex I T) ℝ).toBasis.span_eq
  have hp : IsPool x (rowSpan (atom I T) Finset.univ)
      (assemble I T (coordinates I T x)) := by
    constructor
    · exact (rowSpan (atom I T) Finset.univ).sum_mem (fun a ha =>
        (rowSpan (atom I T) Finset.univ).smul_mem _ (row_mem (atom I T) ha))
    · apply rowSpan_agree
      intro a _
      exact assemble_coordinate I T (coordinates I T x) a
  apply hp.unique
  constructor
  · rw [htop]; exact Submodule.mem_top
  · exact fun _ _ => rfl

theorem inner_assemble (x : History I T) (s : Sample I T) :
    inner ℝ x (assemble I T s) = ∑ a, s a * inner ℝ x (atom I T a) := by
  rw [assemble, inner_sum]
  simp only [real_inner_smul_right]

theorem assemble_energy (s : Sample I T) :
    energy (assemble I T s) = ∑ a, (s a)^2 := by
  rw [energy, inner_assemble]
  simp only [assemble_coordinate, pow_two]

theorem assemble_continuous : Continuous (assemble I T) := by
  unfold assemble
  fun_prop

theorem reading_measurable (x : History I T) :
    Measurable (fun s : Sample I T => inner ℝ (assemble I T s) x) := by
  have h : Continuous (fun s : Sample I T => inner ℝ (assemble I T s) x) := by
    have hc := assemble_continuous I T
    fun_prop
  exact h.measurable

theorem assemble_center (θ : ℝ) (s : Sample I T) :
    assemble I T s - θ • stateVector I T = assemble I T (fun a => s a - θ) := by
  simp only [assemble, stateVector, Finset.smul_sum, sub_smul, Finset.sum_sub_distrib]

/-- The spherical Gaussian formula follows from the independent private
densities in the actual private-signal coordinates. -/
theorem jointDensity_kernel (P : Parameters) (θ : ℝ) (s : Sample I T) :
    jointDensity P θ s = (normalFactor P)^(Fintype.card (SignalIndex I T)) *
      gaussianKernel P (assemble I T s) (θ • stateVector I T) := by
  unfold jointDensity privateDensity gaussianKernel
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    assemble_center, assemble_energy]

end SignalCoordinates

section GaussianGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translating the state loading in its unobserved direction leaves the
observed likelihood ratio, without requiring a density for dependent rows. -/
theorem hidden_kernel_shift (P : Parameters) {u x : E}
    (hc : inner ℝ u x = energy x) (s : E) :
    gaussianKernel P (s + (2 : ℝ) • (u - x)) u = gaussianKernel P s (-u) *
      Real.exp (2 * inner ℝ s x / P.sigma^2) := by
  have hsub : s + (2 : ℝ) • (u - x) - u = s + u - (2 : ℝ) • x := by
    rw [two_smul, two_smul]
    abel
  unfold gaussianKernel
  rw [hsub, sub_neg_eq_add, energy_sub, energy_smul, real_inner_smul_right,
    inner_add_left, hc, ← Real.exp_add]
  apply congrArg Real.exp
  field_simp [(pow_pos P.sigma_pos 2).ne'] <;> ring

/-- The scalar normal density exchanged by translation along a unit vector. -/
theorem kernel_exchange (P : Parameters) (s m v : E) (hv : energy v = 1) (t : ℝ) :
    gaussianKernel P (s + t • v) m *
        privateDensity P 0 (t - (t + inner ℝ (s - m) v)) =
      gaussianKernel P s m * privateDensity P 0 (t + inner ℝ (s - m) v) := by
  have hd : s + t • v - m = s - m + t • v := by abel
  have he : -energy (s + t • v - m) / (2 * P.sigma^2) +
      -((t - (t + inner ℝ (s - m) v)) - 0)^2 / (2 * P.sigma^2) =
      -energy (s - m) / (2 * P.sigma^2) +
      -((t + inner ℝ (s - m) v) - 0)^2 / (2 * P.sigma^2) := by
    rw [hd, energy_add, energy_smul, hv, real_inner_smul_right]
    ring
  have hmul (a b : ℝ) : Real.exp a * (normalFactor P * Real.exp b) =
      normalFactor P * Real.exp (a + b) := by
    rw [Real.exp_add]
    ring
  unfold gaussianKernel privateDensity
  rw [hmul, hmul, he]

end GaussianGeometry

section GaussianMarginals

variable (I : Type*) [Fintype I] [DecidableEq I] (T : ℕ)

def centeredReading (θ : ℝ) (v : History I T) (s : Sample I T) : ℝ :=
  inner ℝ (assemble I T s - θ • stateVector I T) v

theorem centeredReading_measurable (θ : ℝ) (v : History I T) :
    Measurable (centeredReading I T θ v) := by
  unfold centeredReading
  simp only [inner_sub_left]
  exact (reading_measurable I T v).sub measurable_const

theorem centeredReading_step (θ : ℝ) (v : History I T) (hv : energy v = 1)
    (s : Sample I T) (t : ℝ) :
    centeredReading I T θ v (s + t • coordinates I T v) =
      t + centeredReading I T θ v s := by
  have hunit : inner ℝ v v = 1 := hv
  unfold centeredReading
  rw [assemble_add, assemble_smul, assemble_coordinates, inner_sub_left,
    inner_add_left, real_inner_smul_left, hunit, inner_sub_left]
  ring

theorem jointPDF_exchange (P : Parameters) (θ : ℝ) (v : History I T)
    (hv : energy v = 1) (s : Sample I T) (t : ℝ) :
    jointPDF P θ (s + t • coordinates I T v) *
        privatePDF P 0 (t - centeredReading I T θ v (s + t • coordinates I T v)) =
      jointPDF P θ s * privatePDF P 0 (t + centeredReading I T θ v s) := by
  rw [centeredReading_step I T θ v hv]
  unfold jointPDF privatePDF
  rw [← ENNReal.ofReal_mul (jointDensity_nonneg P θ (s + t • coordinates I T v)),
    ← ENNReal.ofReal_mul (jointDensity_nonneg P θ s)]
  apply congrArg ENNReal.ofReal
  rw [jointDensity_kernel, jointDensity_kernel, assemble_add, assemble_smul,
    assemble_coordinates, mul_assoc, mul_assoc]
  exact congrArg (fun z => (normalFactor P)^(Fintype.card (SignalIndex I T)) * z)
    (kernel_exchange P (assemble I T s) (θ • stateVector I T) v hv t)

/-- Every unit direction of the centered, independent Gaussian history has
the one-dimensional centered private-signal law. -/
theorem unit_reading_law (P : Parameters) (θ : ℝ) (v : History I T)
    (hv : energy v = 1) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ s, g (centeredReading I T θ v s) ∂signalLaw P θ (SignalIndex I T)) =
      ∫⁻ z, g z ∂privateLaw P 0 := by
  rw [signalLaw_test P θ (g := fun s => g (centeredReading I T θ v s))
      (hg.comp (centeredReading_measurable I T θ v)), privatePDF_test P 0 hg]
  exact extract_scalar_density (fun s : Sample I T => jointPDF P θ s)
    (privatePDF P 0) (centeredReading I T θ v) (coordinates I T v)
    (jointPDF_measurable P θ) (privatePDF_measurable P 0)
    (centeredReading_measurable I T θ v) (jointPDF_unit P θ (SignalIndex I T))
    (privatePDF_unit P 0) (centeredReading_step I T θ v hv)
    (jointPDF_exchange I T P θ v hv) g hg

/-- The conditional distribution of a calibrated statistic, expressed
against every nonnegative measurable test function. -/
theorem calibrated_reading_law (P : Parameters) (θ : ℝ) (x : History I T)
    (hc : inner ℝ (stateVector I T) x = energy x) (hx : 0 < energy x)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ s, g (inner ℝ (assemble I T s) x) ∂signalLaw P θ (SignalIndex I T)) =
      ∫⁻ z, g (θ * energy x + Real.sqrt (energy x) * z)
        ∂privateLaw P 0 := by
  let a := Real.sqrt (energy x)
  let v := a⁻¹ • x
  have ha : 0 < a := Real.sqrt_pos.mpr hx
  have ha2 : a^2 = energy x := Real.sq_sqrt hx.le
  have hv : energy v = 1 := by
    unfold v
    rw [energy_smul, ← ha2, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]
  have hav : a • v = x := by
    unfold v
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hs (s : Sample I T) : θ * energy x + a * centeredReading I T θ v s =
      inner ℝ (assemble I T s) x := by
    unfold centeredReading
    rw [← real_inner_smul_right, hav, inner_sub_left, real_inner_smul_left, hc]
    ring
  have hm : Measurable (fun z : ℝ => g (θ * energy x + a * z)) :=
    hg.comp (measurable_const.add (measurable_const.mul measurable_id))
  have h := unit_reading_law I T P θ v hv _ hm
  simp only [hs] at h
  exact h

end GaussianMarginals

section EffectiveLaw

/-- The real-count extension of the distribution of log likelihood ratios
from independent Gaussian signals. The centered innovation has variance
sigma squared, so the statistic before scaling has variance r sigma squared. -/
def countLaw (P : Parameters) (θ r : ℝ) : Measure ℝ :=
  (privateLaw P 0).map
    (fun z => 2 * (θ * r + Real.sqrt r * z) / P.sigma^2)

theorem map_eq_from_tests {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y}
    {f : X → Z} {k : Y → Z} (hf : Measurable f) (hk : Measurable k)
    (h : ∀ g : Z → ℝ≥0∞, Measurable g →
      (∫⁻ x, g (f x) ∂μ) = ∫⁻ y, g (k y) ∂ν) :
    μ.map f = ν.map k := by
  apply Measure.ext
  intro A hA
  let g : Z → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hA
  have he (ρ : Measure Z) : (∫⁻ z, g z ∂ρ) = ρ A := by
    unfold g
    rw [lintegral_indicator hA]
    simp
  rw [← he (μ.map f), ← he (ν.map k), lintegral_map hg hf, lintegral_map hg hk]
  exact h g hg

variable (I : Type*) [Fintype I] [DecidableEq I] (T : ℕ)

theorem calibrated_evidence_law (P : Parameters) (θ : ℝ) (x : History I T)
    (hc : inner ℝ (stateVector I T) x = energy x) (hx : 0 < energy x) :
    (signalLaw P θ (SignalIndex I T)).map
        (fun s => 2 * inner ℝ (assemble I T s) x / P.sigma^2) =
      countLaw P θ (energy x) := by
  unfold countLaw
  apply map_eq_from_tests
  · exact (measurable_const.mul (reading_measurable I T x)).div_const _
  · fun_prop
  · intro g hg
    have hm : Measurable (fun z : ℝ => g (2 * z / P.sigma^2)) := by
      apply hg.comp
      fun_prop
    exact calibrated_reading_law I T P θ x hc hx _ hm

/-- At integer counts this is exactly the law of the sum of the private
log likelihood ratios of the indicated independent Gaussian sample. -/
theorem independent_evidence_law [Nonempty I] (P : Parameters) (θ : ℝ) :
    (signalLaw P θ (SignalIndex I T)).map
        (fun s => 2 * (∑ a, s a) / P.sigma^2) =
      countLaw P θ (Fintype.card (SignalIndex I T) : ℝ) := by
  let u := stateVector I T
  have hsum (x : History I T) : inner ℝ x u = ∑ a, inner ℝ x (atom I T a) := by
    unfold u stateVector
    rw [inner_sum]
  have hu : energy u = (Fintype.card (SignalIndex I T) : ℝ) := by
    rw [energy, hsum]
    simp [u, state_atom]
  have hx : 0 < energy u := by
    rw [hu]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have h := calibrated_evidence_law I T P θ u rfl hx
  simp only [hsum, assemble_coordinate, hu] at h
  exact h

end EffectiveLaw

section ObservablePosterior

/-- The observation variable has its own measurable space. A Bayes rule
must be a measurable strategy on those observations, with values in the
action set. The balance identity is the conditional posterior identity in
integrated form for every measurable test of the observation variable. -/
structure IsBayesRule (P : Parameters) {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (obs : (J → ℝ) → Ω) (a : (J → ℝ) → ℝ) : Prop where
  observable : Measurable obs
  strategy : ∃ f : Ω → ℝ, Measurable f ∧ (∀ o, f o ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ s, f (obs s) = a s
  balance : ∀ g : Ω → ℝ≥0∞, Measurable g →
    (∫⁻ s, ENNReal.ofReal (P.prior * (1 - a s)) * g (obs s) ∂signalLaw P 1 J) =
      ∫⁻ s, ENNReal.ofReal ((1 - P.prior) * a s) * g (obs s) ∂signalLaw P (-1) J

theorem posteriorReport_measurable (P : Parameters) : Measurable (posteriorReport P) := by
  unfold posteriorReport
  fun_prop

theorem decodeReport_measurable (P : Parameters) : Measurable (decodeReport P) := by
  unfold decodeReport logEvidence
  fun_prop

theorem posterior_balance_scalar (P : Parameters) (z w : ℝ) :
    (w * Real.exp (2 * z / P.sigma^2)) * (P.prior * (1 - posteriorReport P z)) =
      w * ((1 - P.prior) * posteriorReport P z) := by
  have hd : 0 < P.prior * Real.exp (2 * z / P.sigma^2) + (1 - P.prior) :=
    add_pos (mul_pos P.prior_pos (Real.exp_pos _)) (sub_pos.mpr P.prior_lt_one)
  have hq : posteriorReport P z *
      (P.prior * Real.exp (2 * z / P.sigma^2) + (1 - P.prior)) =
      P.prior * Real.exp (2 * z / P.sigma^2) := by
    rw [posteriorReport, div_mul_cancel₀ _ hd.ne']
  have he := congrArg (fun x : ℝ => w * x) hq
  linarith only [he]

/-- Bayes' rule by translation within observation fibers. The only
change of variables is a translation of the raw private signal sample. -/
theorem bayes_rule_of_shift (P : Parameters) {J Ω : Type*} [Fintype J]
    [MeasurableSpace Ω] (obs : (J → ℝ) → Ω) (a : (J → ℝ) → ℝ)
    (hobs : Measurable obs)
    (hstrategy : ∃ f : Ω → ℝ, Measurable f ∧ (∀ o, f o ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ s, f (obs s) = a s)
    (v : J → ℝ) (hhidden : ∀ s, obs (s + v) = obs s)
    (z : (J → ℝ) → ℝ) (ha : ∀ s, a s = posteriorReport P (z s))
    (hdensity : ∀ s, jointDensity P 1 (s + v) = jointDensity P (-1) s *
      Real.exp (2 * z s / P.sigma^2)) : IsBayesRule P obs a := by
  refine ⟨hobs, hstrategy, ?_⟩
  obtain ⟨f, hf, _, he⟩ := hstrategy
  have hma : Measurable a := by
    have h : a = f ∘ obs := funext (fun s => (he s).symm)
    rw [h]
    exact hf.comp hobs
  have hsame (s : J → ℝ) : a (s + v) = a s := by
    rw [← he, hhidden, he]
  have hweight (s : J → ℝ) :
      jointPDF P 1 (s + v) * ENNReal.ofReal (P.prior * (1 - a s)) =
        jointPDF P (-1) s * ENNReal.ofReal ((1 - P.prior) * a s) := by
    unfold jointPDF
    rw [← ENNReal.ofReal_mul (jointDensity_nonneg P 1 (s + v)),
      ← ENNReal.ofReal_mul (jointDensity_nonneg P (-1) s), hdensity, ha]
    exact congrArg ENNReal.ofReal (posterior_balance_scalar P (z s) (jointDensity P (-1) s))
  intro g hg
  have hm1 : Measurable (fun s => ENNReal.ofReal (P.prior * (1 - a s)) * g (obs s)) := by
    fun_prop
  have hm2 : Measurable (fun s => ENNReal.ofReal ((1 - P.prior) * a s) * g (obs s)) := by
    fun_prop
  rw [signalLaw_test P 1 hm1, signalLaw_test P (-1) hm2]
  let F := fun s => jointPDF P 1 s * (ENNReal.ofReal (P.prior * (1 - a s)) * g (obs s))
  calc
    _ = ∫⁻ s, F (s + v) := (translate_integral F v).symm
    _ = _ := by
      apply lintegral_congr
      intro s
      unfold F
      rw [hsame, hhidden, ← mul_assoc, hweight, mul_assoc]

end ObservablePosterior

section EconomicHistory

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A profile on the finite history through T. Its actual dependence on
private samples is limited by the specified observation schedule. -/
def historyAction (P : Parameters) (S : Schedule I) (T t : ℕ) (i : I)
    (s : Sample I T) : ℝ :=
  posteriorReport P (inner ℝ (assemble I T s)
    (networkRows S (stateVector I T) (privateVector I T) t i))

/-- The first component is the private signal. The second records the
observed predecessor actions and a fixed zero in every unobserved slot. -/
def historyView (P : Parameters) (S : Schedule I) (T t : ℕ) (i : I)
    (s : Sample I T) : ℝ × (I → ℝ) :=
  (inner ℝ (assemble I T s) (privateVector I T t i),
    fun j => if j ∈ observations S t i then historyAction P S T (t - 1) j s else 0)

theorem historyView_private (P : Parameters) (S : Schedule I) {T t : ℕ}
    (ht : t ≤ T) (i : I) (s : Sample I T) :
    (historyView P S T t i s).1 = s (⟨t, Nat.lt_succ_of_le ht⟩, i) := by
  simp only [historyView, privateVector, dif_pos ht, assemble_coordinate]

theorem historyAction_measurable (P : Parameters) (S : Schedule I) (T t : ℕ) (i : I) :
    Measurable (historyAction P S T t i) :=
  (posteriorReport_measurable P).comp (reading_measurable I T _)

theorem historyView_measurable (P : Parameters) (S : Schedule I) (T t : ℕ) (i : I) :
    Measurable (historyView P S T t i) := by
  unfold historyView
  apply Measurable.prodMk
  · exact reading_measurable I T _
  · apply measurable_pi_lambda
    intro j
    by_cases hj : j ∈ observations S t i
    · simp only [if_pos hj]
      exact historyAction_measurable P S T (t - 1) j
    · simp only [if_neg hj]
      exact measurable_const

/-- Recover every linear statistic in the agent's information subspace
by a measurable function of exactly the private signal and observed reports. -/
theorem historyView_recovers (P : Parameters) (S : Schedule I) (T t : ℕ) (i : I)
    (x : History I T)
    (hx : x ∈ informationSpace S (stateVector I T) (privateVector I T) t i) :
    ∃ f : ℝ × (I → ℝ) → ℝ, Measurable f ∧
      ∀ s, f (historyView P S T t i s) = inner ℝ (assemble I T s) x := by
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  clear hx
  have hold : ∃ f : ℝ × (I → ℝ) → ℝ, Measurable f ∧
      ∀ s, f (historyView P S T t i s) = inner ℝ (assemble I T s) v := by
    unfold rowSpan at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
        obtain ⟨j, hj, rfl⟩ := hv
        have hj' : j ∈ observations S t i := hj
        refine ⟨fun o => decodeReport P (o.2 j),
          (decodeReport_measurable P).comp ((measurable_pi_apply j).comp measurable_snd), ?_⟩
        intro s
        simp only [historyView, if_pos hj', historyAction, decode_posteriorReport]
    | zero =>
        exact ⟨fun _ => 0, measurable_const, fun s => (inner_zero_right _).symm⟩
    | add v w _ _ iv iw =>
        obtain ⟨f, hf, he⟩ := iv
        obtain ⟨g, hg, he'⟩ := iw
        refine ⟨fun o => f o + g o, hf.add hg, ?_⟩
        intro s
        simp only [he, he', inner_add_right]
    | smul c v _ iv =>
        obtain ⟨f, hf, he⟩ := iv
        refine ⟨fun o => c * f o, measurable_const.mul hf, ?_⟩
        intro s
        simp only [he, real_inner_smul_right]
  obtain ⟨f, hf, he⟩ := hold
  refine ⟨fun o => f o + a * o.1, hf.add (measurable_const.mul measurable_fst), ?_⟩
  intro s
  change f (historyView P S T t i s) + a * inner ℝ (assemble I T s) (privateVector I T t i) =
    inner ℝ (assemble I T s) (v + a • privateVector I T t i)
  rw [he, inner_add_right, real_inner_smul_right]

theorem historyAction_strategy (P : Parameters) (S : Schedule I) {T t : ℕ}
    (ht : t ≤ T) (i : I) :
    ∃ f : ℝ × (I → ℝ) → ℝ, Measurable f ∧ (∀ o, f o ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ s, f (historyView P S T t i s) = historyAction P S T t i s := by
  have hx := ((history_frame I T).information_pool S ht i).mem
  obtain ⟨f, hf, he⟩ := historyView_recovers P S T t i _ hx
  refine ⟨fun o => posteriorReport P (f o), (posteriorReport_measurable P).comp hf, ?_, ?_⟩
  · intro o
    have h := posteriorReport_interior P (f o)
    exact ⟨h.1.le, h.2.le⟩
  · intro s
    exact congrArg (posteriorReport P) (he s)

/-- The translation from the negative-state sample to the corresponding
positive-state sample changes only the hidden component of the state loading. -/
def hiddenShift (S : Schedule I) (T t : ℕ) (i : I) : Sample I T :=
  coordinates I T ((2 : ℝ) • (stateVector I T -
    networkRows S (stateVector I T) (privateVector I T) t i))

theorem hiddenShift_view (P : Parameters) (S : Schedule I) {T t : ℕ}
    (ht : t ≤ T) (i : I) (s : Sample I T) :
    historyView P S T t i (s + hiddenShift S T t i) = historyView P S T t i s := by
  let u := stateVector I T
  let e := privateVector I T
  let V := rowSpan (networkRows S u e (t - 1)) (observations S t i)
  let W := Submodule.span ℝ ({e t i} : Set (History I T))
  have hp : IsPool u (V ⊔ W) (networkRows S u e t i) :=
    (history_frame I T).information_pool S ht i
  have hi (v : History I T) (hv : v ∈ V ⊔ W) :
      inner ℝ (assemble I T (s + hiddenShift S T t i)) v =
        inner ℝ (assemble I T s) v := by
    rw [assemble_add, hiddenShift, assemble_coordinates, inner_add_left,
      real_inner_smul_left, inner_sub_left, hp.agrees v hv, sub_self, mul_zero, add_zero]
  apply Prod.ext
  · have he : e t i ∈ W := Submodule.subset_span (Set.mem_singleton _)
    exact hi _ ((le_sup_right : W ≤ V ⊔ W) he)
  · funext j
    by_cases hj : j ∈ observations S t i
    · have hjv : networkRows S u e (t - 1) j ∈ V := row_mem _ hj
      have he := hi _ ((le_sup_left : V ≤ V ⊔ W) hjv)
      simp only [historyView, if_pos hj, historyAction]
      exact congrArg (posteriorReport P) he
    · simp only [historyView, if_neg hj]

theorem hiddenShift_density (P : Parameters) (S : Schedule I) {T t : ℕ}
    (ht : t ≤ T) (i : I) (s : Sample I T) :
    jointDensity P 1 (s + hiddenShift S T t i) = jointDensity P (-1) s *
      Real.exp (2 * inner ℝ (assemble I T s)
        (networkRows S (stateVector I T) (privateVector I T) t i) / P.sigma^2) := by
  have hc := (history_frame I T).calibrated S ht i
  rw [jointDensity_kernel I T, jointDensity_kernel I T, assemble_add,
    hiddenShift, assemble_coordinates, one_smul, neg_one_smul,
    hidden_kernel_shift P hc, mul_assoc]

/-- Bayesian rationality for the actual induced observation variable and
both product Gaussian state laws, for every finite history and schedule. -/
theorem historyAction_bayesian (P : Parameters) (S : Schedule I) {T t : ℕ}
    (ht : t ≤ T) (i : I) :
    IsBayesRule P (historyView P S T t i) (historyAction P S T t i) := by
  exact bayes_rule_of_shift P _ _ (historyView_measurable P S T t i)
    (historyAction_strategy P S ht i) (hiddenShift S T t i)
    (hiddenShift_view P S ht i)
    (fun s => inner ℝ (assemble I T s)
      (networkRows S (stateVector I T) (privateVector I T) t i))
    (fun _ => rfl) (hiddenShift_density P S ht i)

/-- Private and social information yield a unique squared-error optimum.
The same report is the posterior in the integrated conditional-law sense. -/
theorem historyAction_optimal (P : Parameters) (S : Schedule I) {T t : ℕ}
    (ht : t ≤ T) (i : I) :
    IsBayesRule P (historyView P S T t i) (historyAction P S T t i) ∧
    ∀ s, historyAction P S T t i s ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ b ∈ Set.Icc (0 : ℝ) 1, b ≠ historyAction P S T t i s →
        loss (historyAction P S T t i s) (historyAction P S T t i s) <
          loss (historyAction P S T t i s) b := by
  refine ⟨historyAction_bayesian P S ht i, ?_⟩
  intro s
  refine ⟨posteriorReport_interior P _, ?_⟩
  intro b _ hne
  rw [loss_gap (historyAction P S T t i s) b]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

/-- The effective count obtained from the distribution of reported
log odds agrees exactly with the recursively constructed geometric count.
The result holds jointly for every horizon containing the agent. -/
theorem historyAction_evidence_law (P : Parameters) (S : Schedule I) {T t : ℕ}
    (ht : t ≤ T) (i : I) (θ : ℝ) :
    (signalLaw P θ (SignalIndex I T)).map
        (fun s => logEvidence P (historyAction P S T t i s)) =
      countLaw P θ (rowCount S t i) := by
  let x := networkRows S (stateVector I T) (privateVector I T) t i
  have hf := history_frame I T
  have hc : inner ℝ (stateVector I T) x = energy x := hf.calibrated S ht i
  have he : rowCount S t i = energy x := hf.rowCount_eq S ht i
  have hx : 0 < energy x := he ▸ rowCount_positive S t i
  rw [he]
  simp only [historyAction, posteriorReport_logEvidence]
  exact calibrated_evidence_law I T P θ x hc hx

/-- An explicit economic certificate for one schedule. The prior, noise,
private coordinates, predecessor reports, feasible reports, best responses
and the conditional distribution of net log odds are all retained. -/
def BayesianSchedule (P : Parameters) (S : Schedule I) : Prop :=
  ∀ T t : ℕ, t ≤ T → ∀ i : I,
    IsBayesRule P (historyView P S T t i) (historyAction P S T t i) ∧
    (∀ s, historyAction P S T t i s ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ b ∈ Set.Icc (0 : ℝ) 1, b ≠ historyAction P S T t i s →
        loss (historyAction P S T t i s) (historyAction P S T t i s) <
          loss (historyAction P S T t i s) b) ∧
    ∀ θ : ℝ, θ = -1 ∨ θ = 1 →
      (signalLaw P θ (SignalIndex I T)).map
          (fun s => logEvidence P (historyAction P S T t i s)) =
        countLaw P θ (rowCount S t i)

theorem every_schedule_bayesian (P : Parameters) (S : Schedule I) :
    BayesianSchedule P S := by
  intro T t ht i
  obtain ⟨hb, ho⟩ := historyAction_optimal P S ht i
  exact ⟨hb, ho, fun θ _ => historyAction_evidence_law P S ht i θ⟩

end EconomicHistory

section EconomicExamples

open Filter
open scoped Topology

/-- A single deterministic 298-position schedule works independently of
the prior and signal variance. The recurring asymmetric transitions are
explicit, and the guarantee applies from economic generation two. -/
theorem economic_298 :
    ∃ S : Schedule (Fin 149 ⊕ Fin 149),
      (∀ P : Parameters, BayesianSchedule P S) ∧
      (∀ N : ℕ, ∃ t ≥ N, AsymmetricAt S t) ∧
      (∀ t : ℕ, 0 < t → ∀ i, 200005 / 100000 ≤ rowRate S i t) ∧
      (∀ i, 2 < liminf (rowRate S i) atTop) ∧
      2 < liminf (minimumRate S) atTop ∧
      ¬ ∃ l : (Fin 149 ⊕ Fin 149) → ℝ,
        ∀ i, Tendsto (rowRate S i) atTop (𝓝 (l i)) := by
  obtain ⟨S, ha, hr, hn⟩ := asymmetric_geometric_example
  have hl (i : Fin 149 ⊕ Fin 149) : 2 < liminf (rowRate S i) atTop := by
    have htail : ∀ᶠ t in atTop, 200005 / 100000 ≤ rowRate S i t :=
      (eventually_ge_atTop (1 : ℕ)).mono (fun t ht => hr t ht i)
    exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < 200005 / 100000)
      (le_liminf_from_tail (rowRate S i) (rowRate_le_card S i) htail)
  exact ⟨S, fun P => every_schedule_bayesian P S, ha, hr, hl,
    (every_position_iff_minimum S).mp hl, hn⟩

theorem economic_600 :
    ∃ S : Schedule (Fin 300 ⊕ Fin 300),
      (∀ P : Parameters, BayesianSchedule P S) ∧
      ∀ t : ℕ, 0 < t → ∀ i, 9 / 4 ≤ rowRate S i t := by
  let σ := Equiv.refl (Fin 300)
  exact ⟨(twoTeams 300 σ).lists, fun P => every_schedule_bayesian P _,
    (geometric_600 σ).2⟩

end EconomicExamples

end FE152








namespace FE152

/-- Scalar data of one family of rows in the two-observation construction.
The common count is q, the off-diagonal inner product is q - g, and a
rescales each row so that the inherited common statistic has coefficient one. -/
structure BranchState where
  q : ℝ
  g : ℝ
  a : ℝ

namespace BranchState

def start (R : ℝ) : BranchState := ⟨R + 1, 1, 1⟩

def factor (X : BranchState) : ℝ := X.q / (X.q - X.g / 2)

/-- In pairs both agents use the same two parents. In triples the two
parent lists of distinct agents overlap in exactly one position. -/
def advance (X : BranchState) (triple : Bool) : BranchState :=
  ⟨X.factor * X.q + 1, if triple then 1 + X.factor^2 * X.g / 4 else 1,
    X.a / X.factor⟩

def loading (X : BranchState) : ℝ := X.a * X.q

def spread (X : BranchState) (R : ℝ) : ℝ := X.a^2 * X.q - R

def run (R : ℝ) (triple : Bool) : ℕ → BranchState
  | 0 => start R
  | j + 1 => (run R triple j).advance triple

structure Admissible (X : BranchState) : Prop where
  q_pos : 0 < X.q
  g_nonneg : 0 ≤ X.g
  denom_pos : 0 < X.q - X.g / 2
  a_pos : 0 < X.a
  a_le : X.a ≤ 1

structure Ready (X : BranchState) (R : ℝ) : Prop where
  a_pos : 0 < X.a
  a_le : X.a ≤ 1
  spread_nonneg : 0 ≤ X.spread R

/-- The index j counts the updates after the first common observation,
so the total elapsed time in this part of the block is j+1. -/
structure LocalBounds (X : BranchState) (R j : ℝ) : Prop where
  ready : X.Ready R
  q_lo : R ≤ X.q
  q_hi : X.q ≤ R + 3 * (j + 1)
  g_lo : 1 ≤ X.g
  g_hi : X.g ≤ 81 / 50
  deficit : R * (1 - X.a) ≤ j
  spread_le : X.spread R ≤ j + 1

variable {X Y : BranchState} {R j : ℝ}

theorem Admissible.factor_eq (hv : X.Admissible) :
    X.factor * (X.q - X.g / 2) = X.q :=
  div_mul_cancel₀ _ hv.denom_pos.ne'

theorem Admissible.factor_ge (hv : X.Admissible) : 1 ≤ X.factor := by
  unfold factor
  apply (le_div_iff₀ hv.denom_pos).mpr
  linarith only [hv.g_nonneg]

theorem Admissible.factor_pos (hv : X.Admissible) : 0 < X.factor :=
  lt_of_lt_of_le zero_lt_one hv.factor_ge

theorem Admissible.cancel (hv : X.Admissible) (m : Bool) :
    (X.advance m).a * X.factor = X.a :=
  div_mul_cancel₀ _ hv.factor_pos.ne'

theorem Admissible.scale_pos (hv : X.Admissible) (m : Bool) :
    0 < (X.advance m).a := div_pos hv.a_pos hv.factor_pos

theorem Admissible.contract (hv : X.Admissible) (m : Bool) :
    (X.advance m).a ≤ X.a := by
  change X.a / X.factor ≤ X.a
  apply (div_le_iff₀ hv.factor_pos).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hv.factor_ge hv.a_pos.le

/-- Exact loss of normalized weight on the common history. -/
theorem Admissible.loss_id (hv : X.Admissible) (m : Bool) :
    2 * X.q * (X.a - (X.advance m).a) = X.a * X.g := by
  have h : (X.advance m).a * X.q = X.a * (X.q - X.g / 2) := by
    calc
      _ = (X.advance m).a * (X.factor * (X.q - X.g / 2)) := by
        rw [hv.factor_eq]
      _ = _ := by rw [← mul_assoc, hv.cancel m]
  linarith only [h]

theorem Admissible.loading_step (hv : X.Admissible) (m : Bool) :
    (X.advance m).loading = X.loading + (X.advance m).a := by
  change (X.advance m).a * (X.factor * X.q + 1) =
    X.a * X.q + (X.advance m).a
  rw [mul_add, ← mul_assoc, hv.cancel m, mul_one]

theorem Admissible.spread_step (hv : X.Admissible) (m : Bool) (R : ℝ) :
    (X.advance m).spread R = X.spread R + (X.advance m).a^2 - X.a^2 * X.g / 2 := by
  have hx (Z : BranchState) : Z.spread R = Z.a * Z.loading - R := by
    unfold spread loading
    ring
  have hl := congrArg (fun w : ℝ => X.a * w) (hv.loss_id m)
  rw [hx (X.advance m), hx X, hv.loading_step m]
  unfold loading
  linarith only [hl]

theorem LocalBounds.valid (hs : X.LocalBounds R j) (hR : 10 ≤ R) :
    X.Admissible := by
  refine ⟨?_, ?_, ?_, hs.ready.a_pos, hs.ready.a_le⟩
  · linarith only [hs.q_lo, hR]
  · linarith only [hs.g_lo]
  · linarith only [hs.q_lo, hs.g_hi, hR]

theorem LocalBounds.factor_le (hs : X.LocalBounds R j) (hR : 10 ≤ R) :
    X.factor ≤ 10 / 9 := by
  unfold factor
  apply (div_le_iff₀ (hs.valid hR).denom_pos).mpr
  linarith only [hs.q_lo, hs.g_hi, hR]

theorem LocalBounds.loss_cap (hs : X.LocalBounds R j) (hR : 10 ≤ R) (m : Bool) :
    R * (X.a - (X.advance m).a) ≤ X.g / 2 := by
  have hv := hs.valid hR
  have hq := mul_le_mul_of_nonneg_right hs.q_lo (sub_nonneg.mpr (hv.contract m))
  have hg := mul_le_mul_of_nonneg_right hv.a_le hv.g_nonneg
  linarith only [hq, hg, hv.loss_id m]

theorem LocalBounds.triple_gap (hs : X.LocalBounds R j) (hR : 10 ≤ R) :
    5 / 4 ≤ (X.advance true).g := by
  have hv := hs.valid hR
  have hf : 1 ≤ X.factor^2 := by
    rw [pow_two]
    simpa only [one_mul] using mul_self_le_mul_self zero_le_one hv.factor_ge
  have hh := mul_le_mul hf hs.g_lo zero_le_one (sq_nonneg X.factor)
  change 5 / 4 ≤ 1 + X.factor^2 * X.g / 4
  linarith only [hh]

/-- After the first update a triple loses at least 19/(36R) of its
normalized weight, while a pair loses at most 1/(2R). -/
theorem LocalBounds.triple_loss (hs : X.LocalBounds R j) (hR : 10 ≤ R)
    (hj : 24 * (j + 1) ≤ R) (hg : 5 / 4 ≤ X.g) :
    19 / 36 ≤ R * (X.a - (X.advance true).a) := by
  have hv := hs.valid hR
  have ha : 23 / 24 ≤ X.a := by
    apply le_of_mul_le_mul_left _ (show 0 < R by linarith only [hR])
    linarith only [hs.deficit, hj]
  have hq : X.q ≤ 9 / 8 * R := by linarith only [hs.q_hi, hj]
  have hl := mul_le_mul ha hg (by norm_num) hv.a_pos.le
  have hu := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr (hv.contract true))
  linarith only [hl, hu, hv.loss_id true]

/-- Both recursions preserve the bounds. The slightly tighter upper bound
81/50 on the gap also proves nonnegativity of the normalized fresh energy. -/
theorem LocalBounds.step (hs : X.LocalBounds R j) (hR : 10 ≤ R) (m : Bool) :
    (X.advance m).LocalBounds R (j + 1) := by
  have hv := hs.valid hR
  have hf := hs.factor_le hR
  have hf2 : X.factor^2 ≤ (10 / 9 : ℝ)^2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self hv.factor_pos.le hf
  have hfg := mul_le_mul hf hs.g_hi hv.g_nonneg (by norm_num)
  have h2 : X.factor^2 * X.g ≤ 2 := by
    have h := mul_le_mul hf2 hs.g_hi hv.g_nonneg (sq_nonneg (10 / 9 : ℝ))
    linarith only [h]
  have h2n := mul_nonneg (sq_nonneg X.factor) hv.g_nonneg
  have hq : (X.advance m).q = X.q + 1 + X.factor * X.g / 2 := by
    change X.factor * X.q + 1 = X.q + 1 + X.factor * X.g / 2
    linarith only [hv.factor_eq]
  have hg : 1 ≤ (X.advance m).g ∧ (X.advance m).g ≤ 81 / 50 := by
    cases m with
    | false => norm_num [advance]
    | true =>
        change 1 ≤ 1 + X.factor^2 * X.g / 4 ∧
          1 + X.factor^2 * X.g / 4 ≤ 81 / 50
        constructor <;> linarith only [h2, h2n]
  have ha := hv.scale_pos m
  have ha1 := (hv.contract m).trans hv.a_le
  have ha2 : (X.advance m).a^2 ≤ 1 := by
    rw [pow_two]
    exact (mul_le_of_le_one_right ha.le ha1).trans ha1
  have hmul : (X.advance m).a^2 * (X.factor^2 * X.g) = X.a^2 * X.g := by
    rw [← mul_assoc, ← mul_pow, hv.cancel m]
  have hscale := mul_le_mul_of_nonneg_left h2 (sq_nonneg (X.advance m).a)
  rw [hmul] at hscale
  have hready : (X.advance m).Ready R := by
    refine ⟨ha, ha1, ?_⟩
    rw [hv.spread_step]
    linarith only [hs.ready.spread_nonneg, hscale]
  refine ⟨hready, ?_, ?_, hg.1, hg.2, ?_, ?_⟩
  · rw [hq]
    linarith only [hs.q_lo, mul_nonneg hv.factor_pos.le hv.g_nonneg]
  · rw [hq]
    linarith only [hs.q_hi, hfg]
  · linarith only [hs.deficit, hs.loss_cap hR m, hs.g_hi]
  · rw [hv.spread_step]
    linarith only [hs.spread_le, ha2, mul_nonneg (sq_nonneg X.a) hv.g_nonneg]

theorem start_bounds (R : ℝ) : (start R).LocalBounds R 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [start, spread] <;> linarith

theorem run_bounds (hR : 10 ≤ R) (m : Bool) (n : ℕ) :
    (run R m n).LocalBounds R (n : ℝ) := by
  induction n with
  | zero => rw [run, Nat.cast_zero]; exact start_bounds R
  | succ n ih => rw [run, Nat.cast_succ]; exact ih.step hR m

/-- The accumulated separation of normalized loadings. Directly tracking
the two weight losses avoids expanding products of all earlier factors. -/
theorem separation (hR : 10 ≤ R) (n : ℕ) (hlen : 24 * ((n : ℝ) + 1) ≤ R) :
    (n : ℝ) / 36 ≤ R * ((run R false (n + 1)).a - (run R true (n + 1)).a) ∧
    (n : ℝ) * ((n : ℝ) + 1) / 72 ≤
      R * ((run R false (n + 1)).loading - (run R true (n + 1)).loading) := by
  induction n with
  | zero =>
      have ha : (run R false (0 + 1)).a = (run R true (0 + 1)).a := rfl
      have hl : (run R false (0 + 1)).loading = (run R true (0 + 1)).loading := rfl
      rw [ha, hl]
      norm_num
  | succ n ih =>
      rw [Nat.cast_succ] at hlen ⊢
      obtain ⟨ha, hu⟩ := ih (by linarith only [hlen])
      let p := run R false (n + 1)
      let q := run R true (n + 1)
      have hp : p.LocalBounds R ((n : ℝ) + 1) := by
        rw [← Nat.cast_succ]
        exact run_bounds hR false (n + 1)
      have hq : q.LocalBounds R ((n : ℝ) + 1) := by
        rw [← Nat.cast_succ]
        exact run_bounds hR true (n + 1)
      have hgp : p.g = 1 := rfl
      have hgq : 5 / 4 ≤ q.g := (run_bounds hR true n).triple_gap hR
      have hpu := hp.loss_cap hR false
      rw [hgp] at hpu
      have hql := hq.triple_loss hR hlen hgq
      change (n : ℝ) / 36 ≤ R * (p.a - q.a) at ha
      change (n : ℝ) * ((n : ℝ) + 1) / 72 ≤ R * (p.loading - q.loading) at hu
      have hnext : ((n : ℝ) + 1) / 36 ≤
          R * ((p.advance false).a - (q.advance true).a) := by
        linarith only [ha, hpu, hql]
      refine ⟨hnext, ?_⟩
      change ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) / 72 ≤
        R * ((p.advance false).loading - (q.advance true).loading)
      rw [(hp.valid hR).loading_step, (hq.valid hR).loading_step]
      linarith only [hu, hnext]

/-- A binary merger uses two rows from distinct branches of the same type.
Their common normalized inner product is R. -/
def mergeInput (X : BranchState) (R : ℝ) : BranchState :=
  ⟨X.q, X.q - R / X.a^2, X.a⟩

def merge (X : BranchState) (R : ℝ) : BranchState :=
  (X.mergeInput R).advance false

def gather (X : BranchState) (R : ℝ) : ℕ → BranchState
  | 0 => X
  | k + 1 => (gather X R k).merge R

theorem Ready.merge_valid (hs : X.Ready R) (hR : 0 < R) :
    (X.mergeInput R).Admissible := by
  have ha := pow_pos hs.a_pos 2
  have hl : R / X.a^2 ≤ X.q := by
    apply (div_le_iff₀ ha).mpr
    have hn := hs.spread_nonneg
    unfold spread at hn
    linarith only [hn]
  have hr := div_pos hR ha
  refine ⟨hr.trans_le hl, sub_nonneg.mpr hl, ?_, hs.a_pos, hs.a_le⟩
  change 0 < X.q - (X.q - R / X.a^2) / 2
  linarith only [hl, hr]

theorem Ready.merge_gap (hs : X.Ready R) {w : ℝ} (hw : X.a * X.a * w = R) :
    w = (X.mergeInput R).q - (X.mergeInput R).g := by
  have he : w = R / X.a^2 := by
    apply (eq_div_iff (pow_pos hs.a_pos 2).ne').mpr
    linarith only [hw]
  change w = X.q - (X.q - R / X.a^2)
  rw [he, sub_sub_cancel]

/-- Each merger adds at most one normalized unit of loading and halves
the excess of the normalized fresh energy over two. -/
theorem Ready.merge_step (hs : X.Ready R) (hR : 0 < R) :
    (X.merge R).Ready R ∧ X.loading ≤ (X.merge R).loading ∧
    (X.merge R).loading ≤ X.loading + 1 ∧
    2 * ((X.merge R).spread R - 2) ≤ X.spread R - 2 := by
  have hv := hs.merge_valid hR
  have ha : 0 < (X.merge R).a := hv.scale_pos false
  have ha1 : (X.merge R).a ≤ 1 := (hv.contract false).trans hv.a_le
  have ha2 : (X.merge R).a^2 ≤ 1 := by
    rw [pow_two]
    exact (mul_le_of_le_one_right ha.le ha1).trans ha1
  have hl : (X.merge R).loading = X.loading + (X.merge R).a := hv.loading_step false
  have hm : X.a^2 * (X.q - R / X.a^2) = X.spread R := by
    unfold spread
    rw [mul_sub, mul_comm (X.a^2) (R / X.a^2), div_mul_cancel₀ _ (pow_pos hs.a_pos 2).ne']
  have he := hv.spread_step false R
  change (X.merge R).spread R = X.spread R + (X.merge R).a^2 -
    X.a^2 * (X.q - R / X.a^2) / 2 at he
  rw [hm] at he
  refine ⟨⟨ha, ha1, ?_⟩, ?_, ?_, ?_⟩
  · linarith only [he, hs.spread_nonneg, sq_nonneg (X.merge R).a]
  · linarith only [hl, ha]
  · linarith only [hl, ha1]
  · linarith only [he, ha2]

theorem Ready.gather_bounds (hs : X.Ready R) (hR : 0 < R) (h : ℕ) :
    (X.gather R h).Ready R ∧ X.loading ≤ (X.gather R h).loading ∧
    (X.gather R h).loading ≤ X.loading + (h : ℝ) ∧
    (2 : ℝ)^h * ((X.gather R h).spread R - 2) ≤ X.spread R := by
  induction h with
  | zero =>
      rw [gather, Nat.cast_zero, add_zero, pow_zero, one_mul]
      exact ⟨hs, le_rfl, le_rfl, sub_le_self _ (by norm_num)⟩
  | succ h ih =>
      obtain ⟨hi, hlo, hhi, hV⟩ := ih
      obtain ⟨hn, hl, hu, hv⟩ := hi.merge_step hR
      rw [gather, Nat.cast_succ, pow_succ]
      refine ⟨hn, hlo.trans hl, ?_, ?_⟩
      · linarith only [hhi, hu]
      · rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hv (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) h)).trans hV

/-- The fixed width parameter h gives 2^h branches of each type. -/
structure Width (d : ℝ) (h : ℕ) : Prop where
  large : 24 ≤ d
  base : 6 * d ≤ (2 : ℝ)^h
  delay : 576 * d^2 * (h : ℝ) ≤ (2 : ℝ)^h
  size : 18 * (576 * d^2)^2 ≤ (2 : ℝ)^h

theorem dyadic_square (k : ℕ) : (((k + 4 : ℕ) : ℝ))^2 ≤ (2 : ℝ)^(k + 4) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have he : k + 1 + 4 = k + 4 + 1 := by omega
      have h4 : (4 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by
        rw [Nat.cast_add]
        norm_num <;> linarith only [Nat.cast_nonneg (α := ℝ) k]
      rw [he, Nat.cast_succ, pow_succ (2 : ℝ) (k + 4)]
      linarith only [ih, h4, sq_nonneg (((k + 4 : ℕ) : ℝ) - 2)]

theorem width_exists {d : ℝ} (hd : 24 ≤ d) : ∃ h : ℕ, Width d h := by
  let C := 576 * d^2
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (sq_nonneg _)
  obtain ⟨k, hk⟩ := exists_nat_gt (6 * d + C + 18 * C^2)
  let h := k + 4
  have hkh : (k : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr (by unfold h; omega)
  have h6 : 6 * d ≤ (h : ℝ) := by linarith only [hk, hkh, hC, sq_nonneg C]
  have hC1 : C ≤ (h : ℝ) := by linarith only [hk, hkh, hd, sq_nonneg C]
  have hC2 : 18 * C^2 ≤ (h : ℝ) := by linarith only [hk, hkh, hd, hC]
  have h1 : 1 ≤ (h : ℝ) := by linarith only [hd, h6]
  have hs : (h : ℝ)^2 ≤ (2 : ℝ)^h := dyadic_square k
  have hb : (h : ℝ) ≤ (2 : ℝ)^h := by
    apply le_trans _ hs
    rw [pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) h)
  refine ⟨h, hd, h6.trans hb, ?_, hC2.trans hb⟩
  apply le_trans _ hs
  rw [pow_two (h : ℝ)]
  exact mul_le_mul_of_nonneg_right hC1 (Nat.cast_nonneg _)

variable {d : ℝ} {h n : ℕ}

/-- The working interval has n+2 generations, followed by h merger
generations. Its length is determined by R before any signals are realized. -/
theorem Width.rounds (hw : Width d h) (hB : (2 : ℝ)^h ≤ R) :
    ∃ n : ℕ, d * ((n : ℝ) + 2) ≤ R ∧ R ≤ 2 * d * (n : ℝ) ∧
      d * ((n : ℝ) + 2 + (h : ℝ)) ≤ 2 * R := by
  have hd := hw.large
  have hd0 : 0 < d := by linarith only [hd]
  have h6 := hw.base.trans hB
  have hR : 0 < R := by linarith only [h6, hd]
  let L := ⌊R / d⌋₊
  have hL : (L : ℝ) ≤ R / d := Nat.floor_le (div_nonneg hR.le hd0.le)
  have hu : R / d < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL2 : 2 ≤ L := by
    by_contra hn
    have hle : (L : ℝ) ≤ ((1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_one] at hle
    have hr6 : (6 : ℝ) ≤ R / d := (le_div_iff₀ hd0).mpr h6
    linarith only [hr6, hle, hu]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hL2
  have hc : (L : ℝ) = (n : ℝ) + 2 := by
    rw [hn, Nat.cast_add]
    norm_num <;> ring
  have hlen : d * ((n : ℝ) + 2) ≤ R := by
    rw [← hc, mul_comm]
    exact (le_div_iff₀ hd0).mp hL
  have hmin : R ≤ 2 * d * (n : ℝ) := by
    rw [hc] at hu
    linarith only [h6, (div_lt_iff₀ hd0).mp hu]
  have hdC : d ≤ 576 * d^2 := by
    linarith only [hd, mul_le_mul_of_nonneg_left hd hd0.le]
  have hh := (mul_le_mul_of_nonneg_right hdC (Nat.cast_nonneg (α := ℝ) h)).trans
    (hw.delay.trans hB)
  exact ⟨n, hlen, hmin, by linarith only [hlen, hh]⟩

def root (R : ℝ) (m : Bool) (n h : ℕ) : BranchState :=
  (run R m (n + 1)).gather R h

/-- These inequalities suffice to recover at least 3R from the two roots
using a signed comparison of their normalized statistics. -/
structure Separated (P Q : BranchState) (R C : ℝ) : Prop where
  first : P.Ready R
  second : Q.Ready R
  signal : R ≤ C * (P.loading - Q.loading)
  noise : 3 * C^2 * (P.spread R + Q.spread R) ≤ R

theorem Width.separated (hw : Width d h) (hB : (2 : ℝ)^h ≤ R)
    (hlen : d * ((n : ℝ) + 2) ≤ R) (hmin : R ≤ 2 * d * (n : ℝ)) :
    Separated (root R false n h) (root R true n h) R (576 * d^2) := by
  have hR : 10 ≤ R := by linarith only [hw.large, hw.base.trans hB]
  have hR0 : 0 < R := by linarith only [hR]
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have h24 := (mul_le_mul_of_nonneg_right hw.large
    (show 0 ≤ (n : ℝ) + 2 by linarith only [hn0])).trans hlen
  have hsize : (n : ℝ) + 1 + 1 ≤ R := by linarith only [h24, hn0]
  let p := run R false (n + 1)
  let q := run R true (n + 1)
  have hp : p.LocalBounds R ((n : ℝ) + 1) := by
    rw [← Nat.cast_succ]
    exact run_bounds hR false (n + 1)
  have hq : q.LocalBounds R ((n : ℝ) + 1) := by
    rw [← Nat.cast_succ]
    exact run_bounds hR true (n + 1)
  have hgap : (n : ℝ) * ((n : ℝ) + 1) / 72 ≤ R * (p.loading - q.loading) :=
    (separation hR n (by linarith only [h24])).2
  have hsq : R^2 ≤ (2 * d * (n : ℝ))^2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self hR0.le hmin
  have hpq : R ≤ 288 * d^2 * (p.loading - q.loading) := by
    apply le_of_mul_le_mul_left _ hR0
    linarith only [hsq, mul_le_mul_of_nonneg_left hgap (sq_nonneg d),
      mul_nonneg (sq_nonneg d) hn0]
  obtain ⟨hp', hpl, _, hpv⟩ := hp.ready.gather_bounds hR0 h
  obtain ⟨hq', _, hqu, hqv⟩ := hq.ready.gather_bounds hR0 h
  refine ⟨hp', hq', ?_, ?_⟩
  · have hshift : p.loading - q.loading ≤
        (p.gather R h).loading - (q.gather R h).loading + (h : ℝ) := by
      linarith only [hpl, hqu]
    have hC : 0 ≤ 576 * d^2 := mul_nonneg (by norm_num) (sq_nonneg _)
    change R ≤ 576 * d^2 * ((p.gather R h).loading - (q.gather R h).loading)
    linarith only [hpq, mul_le_mul_of_nonneg_left hshift hC, hw.delay.trans hB]
  · let V := (p.gather R h).spread R + (q.gather R h).spread R
    have hV : 0 ≤ V := add_nonneg hp'.spread_nonneg hq'.spread_nonneg
    have hv : (2 : ℝ)^h * V ≤ 6 * R := by
      unfold V
      linarith only [hpv, hqv, hp.spread_le, hq.spread_le, hsize, hB]
    have hscale := mul_le_mul_of_nonneg_right hw.size hV
    change 3 * (576 * d^2)^2 * V ≤ R
    linarith only [hscale, hv]

end BranchState

namespace BranchState

section PairGeometry

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X Y : BranchState} {R C : ℝ}

/-- The actual old statistic obtained from two equal-count parents. -/
def mix (X : BranchState) (x y : E) : E := (X.factor / 2) • (x + y)

theorem mix_comm (X : BranchState) (x y : E) : X.mix x y = X.mix y x := by
  unfold mix
  rw [add_comm]

theorem Admissible.project_pair [DecidableEq I] (hv : X.Admissible)
    {u : E} {x : I → E} {i j : I}
    (hi : energy (x i) = X.q) (hj : energy (x j) = X.q)
    (hij : inner ℝ (x i) (x j) = X.q - X.g)
    (hci : inner ℝ u (x i) = X.q) (hcj : inner ℝ u (x j) = X.q) :
    poolRows u x {i, j} = X.mix (x i) (x j) := by
  have hii : inner ℝ (x i) (x i) = X.q := hi
  have hjj : inner ℝ (x j) (x j) = X.q := hj
  have hji : inner ℝ (x j) (x i) = X.q - X.g :=
    (show inner ℝ (x j) (x i) = inner ℝ (x i) (x j) from real_inner_comm _ _).trans hij
  apply (poolRows_spec u x {i, j}).unique
  constructor
  · exact (rowSpan x {i, j}).smul_mem _ ((rowSpan x {i, j}).add_mem
      (row_mem x (Finset.mem_insert_self i _))
      (row_mem x (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))))
  · apply rowSpan_agree
    intro k hk
    rcases Finset.mem_insert.mp hk with he | he
    · subst k
      rw [mix, real_inner_smul_left, inner_add_left, hii, hji, hci]
      linarith only [hv.factor_eq]
    · have he' : k = j := Finset.mem_singleton.mp he
      subst k
      rw [mix, real_inner_smul_left, inner_add_left, hij, hjj, hcj]
      linarith only [hv.factor_eq]

theorem mix_inner (X Y : BranchState) (x y z w : E) :
    inner ℝ (X.mix x y) (Y.mix z w) = X.factor / 2 * (Y.factor / 2 *
      (inner ℝ x z + inner ℝ y z + (inner ℝ x w + inner ℝ y w))) := by
  rw [mix, mix, real_inner_smul_left, real_inner_smul_right,
    inner_add_right, inner_add_left, inner_add_left]

/-- The shared parent contributes its diagonal inner product to the
cross term between two different triple updates. -/
theorem Admissible.overlap (hv : X.Admissible) {x y z : E}
    (hx : energy x = X.q) (hxy : inner ℝ x y = X.q - X.g)
    (hxz : inner ℝ x z = X.q - X.g) (hyz : inner ℝ y z = X.q - X.g) :
    inner ℝ (X.mix x y) (X.mix x z) =
      (X.advance true).q - (X.advance true).g := by
  have hxx : inner ℝ x x = X.q := hx
  have hyx : inner ℝ y x = X.q - X.g :=
    (show inner ℝ y x = inner ℝ x y from real_inner_comm _ _).trans hxy
  rw [mix_inner, hxx, hyx, hxz, hyz]
  change _ = X.factor * X.q + 1 - (1 + X.factor^2 * X.g / 4)
  have h := congrArg (fun t : ℝ => X.factor * t) hv.factor_eq
  linarith only [h]

/-- Distinct branches share exactly the inherited normalized inner
product. The identity is preserved by pooling two parents in each branch. -/
theorem mix_cross (hx : X.Admissible) (hy : Y.Admissible) (m n : Bool)
    {x y z w : E}
    (h00 : X.a * Y.a * inner ℝ x z = R) (h10 : X.a * Y.a * inner ℝ y z = R)
    (h01 : X.a * Y.a * inner ℝ x w = R) (h11 : X.a * Y.a * inner ℝ y w = R) :
    (X.advance m).a * (Y.advance n).a * inner ℝ (X.mix x y) (Y.mix z w) = R := by
  rw [mix_inner]
  calc
    _ = ((X.advance m).a * X.factor) * ((Y.advance n).a * Y.factor) *
        (inner ℝ x z + inner ℝ y z + (inner ℝ x w + inner ℝ y w)) / 4 := by ring
    _ = _ := by
      rw [hx.cancel m, hy.cancel n]
      linarith only [h00, h10, h01, h11]

/-- Test the signed contrast of the normalized roots directly in the
available span. No division by its squared norm is required. -/
theorem Separated.recover (hs : Separated X Y R C)
    {u x y z : E} {V : Submodule ℝ E} (hz : IsPool u V z)
    (hx : x ∈ V) (hy : y ∈ V)
    (hcx : inner ℝ u x = energy x) (hcy : inner ℝ u y = energy y)
    (hex : energy x = X.q) (hey : energy y = Y.q)
    (hxy : X.a * Y.a * inner ℝ x y = R) : 3 * R ≤ energy z := by
  let w := X.a • x - Y.a • y
  have hw : w ∈ V := V.sub_mem (V.smul_mem _ hx) (V.smul_mem _ hy)
  have hl : inner ℝ u w = X.loading - Y.loading := by
    unfold w loading
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hcx, hcy, hex, hey]
  have hd : energy w = X.spread R + Y.spread R := by
    unfold w spread
    rw [energy_sub, energy_smul, energy_smul, real_inner_smul_left,
      real_inner_smul_right, hex, hey]
    linarith only [hxy]
  have hcmp := hz.compare hw (3 * C)
  rw [hl, hd] at hcmp
  linarith only [hcmp, hs.signal, hs.noise]

end PairGeometry

end BranchState

section TwoParentNetwork

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The off-diagonal data needed in addition to the individual counts. -/
def rowDot (S : Schedule I) (t : ℕ) (i j : I) : ℝ :=
  inner ℝ (networkRows S (stateVector I t) (privateVector I t) t i)
    (networkRows S (stateVector I t) (privateVector I t) t j)

theorem rowDot_self (S : Schedule I) (t : ℕ) (i : I) :
    rowDot S t i i = rowCount S t i := rfl

theorem rowDot_comm (S : Schedule I) (t : ℕ) (i j : I) :
    rowDot S t i j = rowDot S t j i := real_inner_comm _ _

variable {u : E} {e : ℕ → I → E} {T : ℕ}

theorem SignalFrame.rowDot_eq (hf : SignalFrame u e T) (S : Schedule I)
    {t : ℕ} (ht : t ≤ T) (i j : I) :
    rowDot S t i j = inner ℝ (networkRows S u e t i) (networkRows S u e t j) :=
  (history_frame I t).row_gram hf S (le_refl t) ht i j

theorem SignalFrame.next_dot (hf : SignalFrame u e T) (S : Schedule I)
    {t : ℕ} (ht : t + 1 ≤ T) {i j : I} (hij : i ≠ j) :
    rowDot S (t + 1) i j =
      inner ℝ (poolRows u (networkRows S u e t) (S t i))
        (poolRows u (networkRows S u e t) (S t j)) := by
  rw [hf.rowDot_eq S ht, hf.next_inner S ht, (hf.atTime _ ht).ortho i j hij, add_zero]

theorem shared_rowDot (S : Schedule I) (t : ℕ) {i j : I} (hij : i ≠ j)
    (hl : S t i = S t j) : rowDot S (t + 1) i j = pooledCount S t (S t i) := by
  have hf := history_frame I (t + 1)
  rw [hf.next_dot S (le_refl (t + 1)) hij, ← hl, hf.pooledCount_eq S (Nat.le_succ t)]
  <;> rfl

/-- The common first observation initializes every branch and every
cross-branch inner product, irrespective of the pre-block history. -/
theorem common_start (S : Schedule I) (t : ℕ) (L : Finset I)
    (hall : ∀ i, S t i = L) :
    (∀ i, rowCount S (t + 1) i = (BranchState.start (pooledCount S t L)).q) ∧
    (∀ i j, i ≠ j → rowDot S (t + 1) i j = pooledCount S t L) := by
  constructor
  · intro i
    rw [rowCount_step, hall i]
    <;> rfl
  · intro i j hij
    rw [shared_rowDot S t hij ((hall i).trans (hall j).symm), hall i]

/-- Two distinct observed parents and the precise Gram conditions on
these parents at the preceding generation. -/
structure PairStep (S : Schedule I) (t : ℕ) (X : BranchState) (i a b : I) : Prop where
  list_eq : S t i = {a, b}
  distinct : a ≠ b
  left_count : rowCount S t a = X.q
  right_count : rowCount S t b = X.q
  off_diag : rowDot S t a b = X.q - X.g

variable {S : Schedule I} {t : ℕ} {X Y : BranchState} {i j a b c l : I}

theorem PairStep.card (hs : PairStep S t X i a b) : (S t i).card = 2 := by
  rw [hs.list_eq]
  simp [hs.distinct]

theorem PairStep.flip (hs : PairStep S t X i a b) : PairStep S t X i b a := by
  refine ⟨?_, hs.distinct.symm, hs.right_count, hs.left_count,
    (rowDot_comm S t b a).trans hs.off_diag⟩
  rw [hs.list_eq]
  ext k
  simp [or_comm]

theorem PairStep.projected (hs : PairStep S t X i a b) (hv : X.Admissible)
    (hf : SignalFrame u e T) (ht : t ≤ T) :
    poolRows u (networkRows S u e t) (S t i) =
      X.mix (networkRows S u e t a) (networkRows S u e t b) := by
  have he1 := (hf.rowCount_eq S ht a).symm.trans hs.left_count
  have he2 := (hf.rowCount_eq S ht b).symm.trans hs.right_count
  have hcross := (hf.rowDot_eq S ht a b).symm.trans hs.off_diag
  rw [hs.list_eq]
  exact hv.project_pair he1 he2 hcross ((hf.calibrated S ht a).trans he1)
    ((hf.calibrated S ht b).trans he2)

/-- The actual individual Bayesian row count follows the scalar recurrence. -/
theorem PairStep.count (hs : PairStep S t X i a b) (hv : X.Admissible) (m : Bool) :
    rowCount S (t + 1) i = (X.advance m).q := by
  let v := stateVector I t
  let f := privateVector I t
  let x := networkRows S v f t
  have hf : SignalFrame v f t := history_frame I t
  have he : poolRows v x (S t i) = X.mix (x a) (x b) :=
    hs.projected hv hf (le_refl t)
  have ha : inner ℝ v (x a) = X.q := (hf.calibrated S (le_refl t) a).trans hs.left_count
  have hb : inner ℝ v (x b) = X.q := (hf.calibrated S (le_refl t) b).trans hs.right_count
  rw [rowCount_step]
  change energy (poolRows v x (S t i)) + 1 = X.factor * X.q + 1
  rw [← (poolRows_spec v x (S t i)).calibrated, he, BranchState.mix,
    real_inner_smul_right, inner_add_right, ha, hb]
  ring

/-- Repeated identical lists give a gap of exactly one. -/
theorem PairStep.same (hs : PairStep S t X i a b) (hs' : PairStep S t X j a b)
    (hv : X.Admissible) (hij : i ≠ j) :
    rowDot S (t + 1) i j = (X.advance false).q - (X.advance false).g := by
  have he := hs.count hv false
  rw [rowCount_step] at he
  rw [shared_rowDot S t hij (hs.list_eq.trans hs'.list_eq.symm)]
  change pooledCount S t (S t i) = (X.advance false).q - 1
  linarith only [he]

/-- Two lists sharing just their first parent implement the triple update. -/
theorem PairStep.overlap (hs : PairStep S t X i a b) (hs' : PairStep S t X j a c)
    (hv : X.Admissible) (hij : i ≠ j) (hbc : rowDot S t b c = X.q - X.g) :
    rowDot S (t + 1) i j = (X.advance true).q - (X.advance true).g := by
  have hf := history_frame I (t + 1)
  have ht := Nat.le_succ t
  rw [hf.next_dot S (le_refl (t + 1)) hij, hs.projected hv hf ht, hs'.projected hv hf ht]
  exact hv.overlap ((hf.rowCount_eq S ht a).symm.trans hs.left_count)
    ((hf.rowDot_eq S ht a b).symm.trans hs.off_diag)
    ((hf.rowDot_eq S ht a c).symm.trans hs'.off_diag)
    ((hf.rowDot_eq S ht b c).symm.trans hbc)

/-- Propagation of the normalized common inner product across the two
actual observation lists, including distinct fresh private coordinates. -/
theorem PairStep.cross (hs : PairStep S t X i a b) (hs' : PairStep S t Y j c l)
    (hx : X.Admissible) (hy : Y.Admissible) (hij : i ≠ j) (m n : Bool) {R : ℝ}
    (h00 : X.a * Y.a * rowDot S t a c = R) (h10 : X.a * Y.a * rowDot S t b c = R)
    (h01 : X.a * Y.a * rowDot S t a l = R) (h11 : X.a * Y.a * rowDot S t b l = R) :
    (X.advance m).a * (Y.advance n).a * rowDot S (t + 1) i j = R := by
  have hf := history_frame I (t + 1)
  have ht := Nat.le_succ t
  rw [hf.next_dot S (le_refl (t + 1)) hij, hs.projected hx hf ht, hs'.projected hy hf ht]
  apply BranchState.mix_cross hx hy m n
  · rw [← hf.rowDot_eq S ht]; exact h00
  · rw [← hf.rowDot_eq S ht]; exact h10
  · rw [← hf.rowDot_eq S ht]; exact h01
  · rw [← hf.rowDot_eq S ht]; exact h11

/-- Two roots meeting the proved separation bounds are an observation
list of cardinality exactly two whose pool has at least tripled. -/
theorem BranchState.Separated.pool_gain {R C : ℝ} (hs : BranchState.Separated X Y R C)
    (hij : i ≠ j) (hi : rowCount S t i = X.q) (hj : rowCount S t j = Y.q)
    (hcross : X.a * Y.a * rowDot S t i j = R) :
    ({i, j} : Finset I).card = 2 ∧ 3 * R ≤ pooledCount S t {i, j} := by
  let v := stateVector I t
  let f := privateVector I t
  let x := networkRows S v f t
  have hf : SignalFrame v f t := history_frame I t
  have hxi : x i ∈ rowSpan x {i, j} := row_mem x (by simp)
  have hxj : x j ∈ rowSpan x {i, j} := row_mem x (by simp)
  refine ⟨by simp [hij], ?_⟩
  exact hs.recover (poolRows_spec v x {i, j}) hxi hxj
    (hf.calibrated S (le_refl t) i) (hf.calibrated S (le_refl t) j) hi hj hcross

end TwoParentNetwork

end FE152



namespace FE152

namespace BinaryForest

/-- Every transition of the schedule uses exactly two distinct parents. -/
def Two {I : Type*} (S : Schedule I) : Prop := ∀ t i, (S t i).card = 2

/-- Agreement on all transitions strictly before a given date. -/
def SamePast {I : Type*} (S U : Schedule I) (t : ℕ) : Prop :=
  ∀ r < t, S r = U r

section ScheduleExtensions

variable {I : Type*} {S U W : Schedule I} {t r : ℕ}

theorem SamePast.trans (hp : SamePast S U t) (hq : SamePast U W r) (hle : t ≤ r) :
    SamePast S W t :=
  fun k hk => (hp k hk).trans (hq k (lt_of_lt_of_le hk hle))

/-- Install one round of lists and keep it on the unused tail. Later
extensions may replace that tail without changing the earlier history. -/
theorem install (hs : Two S) (t : ℕ) (L : I → Finset I)
    (hL : ∀ i, (L i).card = 2) :
    ∃ U : Schedule I, SamePast S U t ∧ Two U ∧ ∀ r ≥ t, U r = L := by
  let U : Schedule I := fun r => if r < t then S r else L
  refine ⟨U, ?_, ?_, ?_⟩
  · intro r hr
    simp [U, hr]
  · intro r i
    by_cases hr : r < t
    · simpa only [U, if_pos hr] using hs r i
    · simpa only [U, if_neg hr] using hL i
  · intro r hr
    simp [U, Nat.not_lt.mpr hr]

variable [DecidableEq I]

/-- Extend the active mergers to every position. Each unused position
copies the observation list of one active position. -/
theorem fill_round {J : Type*} (loc : J ↪ I) (j₀ : J) (a b : J → I)
    (hab : ∀ j, a j ≠ b j) :
    ∃ L : I → Finset I, (∀ i, (L i).card = 2) ∧
      ∀ j, L (loc j) = {a j, b j} := by
  classical
  have hex (i : I) : ∃ j : J, ∀ k, loc k = i → j = k := by
    by_cases h : ∃ k, loc k = i
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, fun l hl => loc.injective (hk.trans hl.symm)⟩
    · exact ⟨j₀, fun k hk => False.elim (h ⟨k, hk⟩)⟩
  let pick := fun i => Classical.choose (hex i)
  have hp (j : J) : pick (loc j) = j := Classical.choose_spec (hex (loc j)) j rfl
  refine ⟨fun i => {a (pick i), b (pick i)}, ?_, ?_⟩
  · intro i
    simp [hab (pick i)]
  · intro j
    simp only [hp]

variable [Fintype I]

theorem SamePast.rows (hp : SamePast S U t) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (e : ℕ → I → E) (hr : r ≤ t) :
    networkRows U u e r = networkRows S u e r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      funext i
      rw [networkRows, networkRows, ih (Nat.le_of_succ_le hr), hp r hr]

theorem SamePast.count (hp : SamePast S U t) (hr : r ≤ t) (i : I) :
    rowCount U r i = rowCount S r i := by
  unfold rowCount
  rw [hp.rows (stateVector I r) (privateVector I r) hr]

theorem SamePast.dot (hp : SamePast S U t) (hr : r ≤ t) (i j : I) :
    rowDot U r i j = rowDot S r i j := by
  unfold rowDot
  rw [hp.rows (stateVector I r) (privateVector I r) hr]

theorem SamePast.pool (hp : SamePast S U t) (hr : r ≤ t) (A : Finset I) :
    pooledCount U r A = pooledCount S r A := by
  unfold pooledCount
  rw [hp.rows (stateVector I r) (privateVector I r) hr]

/-- After a common observation, all subsequent positions retain at least
that much information. This includes positions unused by the merger trees. -/
theorem Two.propagate (hs : Two S) {A : Finset I} (hc : ∀ i, S t i = A)
    (hr : t < r) (i : I) : pooledCount S t A ≤ rowCount S r i := by
  have hall (k : ℕ) : ∀ j, pooledCount S t A ≤ rowCount S (t + 1 + k) j := by
    induction k with
    | zero =>
        intro j
        rw [Nat.add_zero, rowCount_step, hc j]
        exact le_add_of_nonneg_right zero_le_one
    | succ k ih =>
        intro j
        have hcard : 0 < (S (t + 1 + k) j).card := by
          rw [hs (t + 1 + k) j]
          decide
        obtain ⟨l, hl⟩ := Finset.card_pos.mp hcard
        rw [← Nat.add_assoc (t + 1) k 1]
        exact (ih l).trans ((le_add_of_nonneg_right zero_le_one).trans
          (count_edge S (t + 1 + k) hl))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show t + 1 ≤ r from hr)
  exact hall k i

theorem common_asymmetric (hK : 2 < Fintype.card I) {A : Finset I}
    (hA : A.card = 2) (hc : ∀ i, S t i = A) : AsymmetricAt S t := by
  have hex : ∃ i, i ∉ A := by
    by_contra h
    have hsub : Finset.univ ⊆ A := by
      intro i _
      by_contra hi
      exact h ⟨i, hi⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, hA] at hle
    exact (not_le_of_gt hK) hle
  obtain ⟨i, hi⟩ := hex
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < A.card by rw [hA]; decide)
  exact ⟨i, j, by rw [hc]; exact hj, by rw [hc]; exact hi⟩

end ScheduleExtensions

/-- There are 2^h addresses at a level with h merger rounds remaining. -/
abbrev Addr (h : ℕ) := Fin (2^h)

def firstAddr (h : ℕ) : Addr h := ⟨0, pow_pos (by decide) h⟩

def tip (h : ℕ) (m : Bool) : Bool × Addr h := (m, firstAddr h)

theorem tip_ne (h : ℕ) : tip h false ≠ tip h true := by
  intro he
  have hbad : false = true := congrArg Prod.fst he
  cases hbad

/-- The two children of each active address belong to the same tree.
The first component distinguishes the eventual pair and triple roots. -/
def child {h : ℕ} (p : Bool × Addr h) (b : Bool) : Bool × Addr (h + 1) :=
  (p.1, ⟨2 * p.2.val + (if b then 1 else 0), by
    have hp : p.2.val < 2^h := p.2.isLt
    rw [pow_succ]
    cases b <;> simp <;> omega⟩)

theorem child_eq {h : ℕ} {p q : Bool × Addr h} {b c : Bool}
    (he : child p b = child q c) : p = q ∧ b = c := by
  have htag := congrArg (fun z : Bool × Addr (h + 1) => z.1) he
  have hm : p.1 = q.1 := htag
  have hv := congrArg (fun z : Bool × Addr (h + 1) => z.2.val) he
  change 2 * p.2.val + (if b then 1 else 0) =
    2 * q.2.val + (if c then 1 else 0) at hv
  have hh : p.2.val = q.2.val ∧ b = c := by
    cases b <;> cases c <;> simp at hv ⊢ <;> omega
  exact ⟨Prod.ext hm (Fin.ext hh.1), hh.2⟩

section MergerLevels

variable {I : Type*} [Fintype I] [DecidableEq I] {h t : ℕ}
  {S U : Schedule I} {R : ℝ} {X : Bool → BranchState}

def shrink (loc : (Bool × Addr (h + 1)) ↪ I) : (Bool × Addr h) ↪ I where
  toFun p := loc (child p false)
  inj' := by
    intro p q he
    exact (child_eq (loc.injective he)).1

def roots (loc : (Bool × Addr h) ↪ I) : Finset I :=
  {loc (tip h false), loc (tip h true)}

theorem roots_card (loc : (Bool × Addr h) ↪ I) : (roots loc).card = 2 := by
  have hn : loc (tip h false) ≠ loc (tip h true) := loc.injective.ne (tip_ne h)
  simp [roots, hn]

/-- Each level keeps one active row at each address. Rows in different
branches have normalized inner product R, even across tree types. -/
structure Level (S : Schedule I) (t : ℕ) (R : ℝ) (X : Bool → BranchState)
    (loc : (Bool × Addr h) ↪ I) : Prop where
  count : ∀ p, rowCount S t (loc p) = (X p.1).q
  cross : ∀ p q, p ≠ q →
    (X p.1).a * (X q.1).a * rowDot S t (loc p) (loc q) = R

variable {loc : (Bool × Addr h) ↪ I}

theorem Level.move (hl : Level S t R X loc) (hp : SamePast S U t) :
    Level U t R X loc := by
  constructor
  · intro p
    rw [hp.count le_rfl]
    exact hl.count p
  · intro p q hn
    rw [hp.dot le_rfl]
    exact hl.cross p q hn

theorem Level.recover {C : ℝ} (hl : Level S t R X loc)
    (hs : BranchState.Separated (X false) (X true) R C) :
    3 * R ≤ pooledCount S t (roots loc) := by
  exact (hs.pool_gain (loc.injective.ne (tip_ne h)) (hl.count (tip h false))
    (hl.count (tip h true)) (hl.cross _ _ (tip_ne h))).2

/-- Merge every sibling pair simultaneously. The injection of active
positions shrinks by a factor of two while the economic cohort stays fixed. -/
theorem Level.reduce_one {k : ℕ} {ρ : (Bool × Addr (k + 1)) ↪ I}
    (hl : Level S t R X ρ) (hs : Two S)
    (hv : ∀ m, (X m).Ready R ∧ ((X m).mergeInput R).Admissible) :
    ∃ U : Schedule I, SamePast S U t ∧ Two U ∧
      ∃ ρ' : (Bool × Addr k) ↪ I,
        Level U (t + 1) R (fun m => (X m).merge R) ρ' := by
  let a := fun p : Bool × Addr k => ρ (child p false)
  let b := fun p : Bool × Addr k => ρ (child p true)
  have hab (p : Bool × Addr k) : a p ≠ b p := by
    intro he
    have hbad : false = true := (child_eq (ρ.injective he)).2
    cases hbad
  obtain ⟨L, hL, hlist⟩ := fill_round (shrink ρ) (tip k false) a b hab
  obtain ⟨U, hp, htwo, he⟩ := install hs t L hL
  have hold := hl.move hp
  have hpair (p : Bool × Addr k) :
      PairStep U t ((X p.1).mergeInput R) (shrink ρ p) (a p) (b p) := by
    refine ⟨?_, hab p, hold.count (child p false), hold.count (child p true), ?_⟩
    · rw [he t le_rfl]
      exact hlist p
    · apply (hv p.1).1.merge_gap
      exact hold.cross (child p false) (child p true)
        (fun h => hab p (congrArg ρ h))
  refine ⟨U, hp, htwo, shrink ρ, ?_, ?_⟩
  · intro p
    exact (hpair p).count (hv p.1).2 false
  · intro p q hpq
    have hcross (b c : Bool) : (X p.1).a * (X q.1).a *
        rowDot U t (ρ (child p b)) (ρ (child q c)) = R :=
      hold.cross _ _ (fun h => hpq (child_eq h).1)
    exact (hpair p).cross (hpair q) (hv p.1).2 (hv q.1).2
      ((shrink ρ).injective.ne hpq) false false
      (hcross false false) (hcross true false) (hcross false true) (hcross true true)

/-- Iterate the merger with a level index j that records the number of
rounds already completed. The construction works for any initial Gram data
satisfying the explicitly stated scalar validity conditions. -/
theorem gather_levels (R : ℝ) (X : Bool → BranchState)
    (hv : ∀ j : ℕ, ∀ m, ((X m).gather R j).Ready R ∧
      (((X m).gather R j).mergeInput R).Admissible) (k : ℕ) :
    ∀ (S : Schedule I) (t j : ℕ) (ρ : (Bool × Addr k) ↪ I), Two S →
      Level S t R (fun m => (X m).gather R j) ρ →
      ∃ U : Schedule I, SamePast S U t ∧ Two U ∧
        ∃ ρ' : (Bool × Addr 0) ↪ I,
          Level U (t + k) R (fun m => (X m).gather R (j + k)) ρ' := by
  induction k with
  | zero =>
      intro S t j ρ hs hl
      exact ⟨S, fun _ _ => rfl, hs, ρ, hl⟩
  | succ k ih =>
      intro S t j ρ hs hl
      obtain ⟨U, hp, hu, ρ₁, hl₁⟩ := hl.reduce_one hs (hv j)
      obtain ⟨W, hq, hw, ρ₂, hl₂⟩ := ih U (t + 1) (j + 1) ρ₁ hu hl₁
      rw [show t + (k + 1) = t + 1 + k by omega,
        show j + (k + 1) = j + 1 + k by omega]
      exact ⟨W, hp.trans hq (Nat.le_succ t), hw, ρ₂, hl₂⟩

end MergerLevels

/-- Independent trees use the same merger equations with zero inherited
inner product. This supplies initialization without a positive-R hypothesis. -/
theorem zero_merge_valid {X : BranchState} (hq : 0 < X.q)
    (ha : 0 < X.a) (ha1 : X.a ≤ 1) :
    X.Ready 0 ∧ (X.mergeInput 0).Admissible := by
  have hg : (X.mergeInput 0).g = X.q := by simp [BranchState.mergeInput]
  have he : (X.mergeInput 0).q = X.q := rfl
  refine ⟨⟨ha, ha1, ?_⟩, hq, ?_, ?_, ha, ha1⟩
  · unfold BranchState.spread
    rw [sub_zero]
    exact mul_nonneg (sq_nonneg _) hq.le
  · rw [hg]
    exact hq.le
  · rw [he, hg]
    linarith only [hq]

theorem zero_levels (j : ℕ) :
    (2 : ℝ)^j ≤ ((BranchState.start 0).gather 0 j).q ∧
    ((BranchState.start 0).gather 0 j).Ready 0 ∧
    (((BranchState.start 0).gather 0 j).mergeInput 0).Admissible := by
  induction j with
  | zero =>
      refine ⟨by norm_num [BranchState.gather, BranchState.start], ?_⟩
      exact zero_merge_valid (X := BranchState.start 0)
        (by norm_num [BranchState.start]) (by norm_num [BranchState.start])
        (by norm_num [BranchState.start])
  | succ j ih =>
      let x := (BranchState.start 0).gather 0 j
      have hv : (x.mergeInput 0).Admissible := ih.2.2
      have hprev : (2 : ℝ)^j ≤ x.q := ih.1
      have hg : (x.mergeInput 0).g = x.q := by simp [BranchState.mergeInput]
      have hf : (x.mergeInput 0).factor * (x.q - (x.mergeInput 0).g / 2) = x.q :=
        hv.factor_eq
      rw [hg] at hf
      have hq : (2 : ℝ)^(j + 1) ≤ (x.merge 0).q := by
        change (2 : ℝ)^(j + 1) ≤ (x.mergeInput 0).factor * x.q + 1
        rw [pow_succ]
        linarith only [hprev, hf]
      have hq0 : 0 < (x.merge 0).q := lt_of_lt_of_le (pow_pos (by norm_num) _) hq
      exact ⟨hq, zero_merge_valid hq0 (hv.scale_pos false)
        ((hv.contract false).trans hv.a_le)⟩

section Initialization

variable {I : Type*} [Fintype I] [DecidableEq I] {h : ℕ}

/-- Two disjoint trees, each with 2^h private leaves, give two distinct
roots at index h. All other agents also receive lists of size two. -/
theorem initial_roots (loc : (Bool × Addr h) ↪ I) :
    ∃ S : Schedule I, Two S ∧ ∃ A : Finset I, A.card = 2 ∧
      (2 : ℝ)^h ≤ pooledCount S h A := by
  let S : Schedule I := fun _ _ => roots loc
  have hs : Two S := fun _ _ => roots_card loc
  have hl : Level S 0 0 (fun _ => BranchState.start 0) loc := by
    constructor
    · intro p
      simp [rowCount_zero, BranchState.start]
    · intro p q hpq
      have hd : rowDot S 0 (loc p) (loc q) = 0 :=
        ((history_frame I 0).atTime 0 le_rfl).ortho _ _ (loc.injective.ne hpq)
      rw [hd, mul_zero]
  obtain ⟨U, _, hu, ρ, he⟩ := gather_levels 0 (fun _ => BranchState.start 0)
    (fun j _ => (zero_levels j).2) h S 0 0 loc hs hl
  simp only [Nat.zero_add] at he
  have hc : rowCount U h (ρ (tip 0 false)) =
      ((BranchState.start 0).gather 0 h).q := he.count (tip 0 false)
  have hm : ρ (tip 0 false) ∈ roots ρ := Finset.mem_insert_self _ _
  exact ⟨U, hu, roots ρ, roots_card ρ,
    (zero_levels h).1.trans (hc.symm.le.trans (row_le_pool U h hm))⟩

end Initialization

/-- The five slots at each address consist of a pair and a triple.
Slots zero and one observe both pair members. Each other slot observes
the two triple members different from itself. -/
def familyOf (i : Fin 5) : Bool := decide (2 ≤ i.val)

def leftSlot (i : Fin 5) : Fin 5 :=
  if i.val < 2 then 0 else if i.val = 2 then 3 else 2

def rightSlot (i : Fin 5) : Fin 5 :=
  if i.val < 2 then 1 else if i.val = 4 then 3 else 4

def sharedSlot (i j : Fin 5) : Fin 5 :=
  if i ≠ 2 ∧ j ≠ 2 then 2 else if i ≠ 3 ∧ j ≠ 3 then 3 else 4

def representative (m : Bool) : Fin 5 := if m then 2 else 0

theorem representatives : ∀ m, familyOf (representative m) = m := by decide

theorem parent_rule : ∀ i : Fin 5, leftSlot i ≠ rightSlot i ∧
    familyOf (leftSlot i) = familyOf i ∧ familyOf (rightSlot i) = familyOf i := by
  decide

theorem pair_rule : ∀ i : Fin 5, familyOf i = false →
    leftSlot i = 0 ∧ rightSlot i = 1 := by decide

theorem shared_symm : ∀ i j : Fin 5, sharedSlot i j = sharedSlot j i := by decide

theorem triple_rule : ∀ i j : Fin 5, familyOf i = true → familyOf j = true → i ≠ j →
    (leftSlot i = sharedSlot i j ∧ rightSlot i = j) ∨
    (leftSlot i = j ∧ rightSlot i = sharedSlot i j) := by decide

section LocalGroups

variable {I : Type*} [Fintype I] [DecidableEq I] {h t : ℕ}
  {S : Schedule I} {R : ℝ} {X : Bool → BranchState}

/-- The injection permits arbitrary extra positions in the fixed cohort. -/
abbrev Sites (h : ℕ) := Addr h × Fin 5

def leaders (σ : Sites h ↪ I) : (Bool × Addr h) ↪ I where
  toFun p := σ (p.2, representative p.1)
  inj' := by
    intro p q he
    have hw : (p.2, representative p.1) = (q.2, representative q.1) := σ.injective he
    have hm := congrArg (fun z : Sites h => familyOf z.2) hw
    have heq : p.1 = q.1 := by simpa only [representatives] using hm
    exact Prod.ext heq (congrArg Prod.fst hw)

theorem slot_ne (σ : Sites h ↪ I) (a : Addr h) {i j : Fin 5} (hij : i ≠ j) :
    σ (a, i) ≠ σ (a, j) := by
  intro he
  exact hij (congrArg Prod.snd (σ.injective he))

theorem branch_ne (σ : Sites h ↪ I) {a b : Addr h} {i j : Fin 5}
    (hd : a ≠ b ∨ familyOf i ≠ familyOf j) : σ (a, i) ≠ σ (b, j) := by
  intro he
  have hab : a = b := congrArg Prod.fst (σ.injective he)
  have hij : i = j := congrArg Prod.snd (σ.injective he)
  rcases hd with hd | hd
  · exact hd hab
  · exact hd (congrArg familyOf hij)

/-- Gram data during the working part of a block. Within a group the
common off-diagonal is q-g. Across groups only the inherited statistic
contributes to normalized inner products. -/
structure Packet (S : Schedule I) (t : ℕ) (R : ℝ) (X : Bool → BranchState)
    (σ : Sites h ↪ I) : Prop where
  count : ∀ a i, rowCount S t (σ (a, i)) = (X (familyOf i)).q
  within : ∀ a i j, i ≠ j → familyOf i = familyOf j →
    rowDot S t (σ (a, i)) (σ (a, j)) = (X (familyOf i)).q - (X (familyOf i)).g
  cross : ∀ a b i j, a ≠ b ∨ familyOf i ≠ familyOf j →
    (X (familyOf i)).a * (X (familyOf j)).a * rowDot S t (σ (a, i)) (σ (b, j)) = R

variable {σ : Sites h ↪ I}

theorem packet_reset (σ : Sites h ↪ I) {A : Finset I} (hc : ∀ i, S t i = A) :
    Packet S (t + 1) (pooledCount S t A)
      (fun _ => BranchState.start (pooledCount S t A)) σ := by
  obtain ⟨hcount, hdot⟩ := common_start S t A hc
  constructor
  · intro a i
    exact hcount _
  · intro a i j hij _
    change rowDot S (t + 1) (σ (a, i)) (σ (a, j)) = pooledCount S t A + 1 - 1
    rw [add_sub_cancel_right]
    exact hdot _ _ (slot_ne σ a hij)
  · intro a b i j hd
    simp only [BranchState.start, one_mul]
    exact hdot _ _ (branch_ne σ hd)

/-- Realize the scalar updates in a single economic transition. The two
orientations of a triple's parent list give the same observed finset. -/
theorem Packet.step (p : Packet S t R X σ) (hv : ∀ m, (X m).Admissible)
    (hroute : ∀ a i, S t (σ (a, i)) = {σ (a, leftSlot i), σ (a, rightSlot i)}) :
    Packet S (t + 1) R (fun m => (X m).advance m) σ := by
  have hs (a : Addr h) (i : Fin 5) : PairStep S t (X (familyOf i)) (σ (a, i))
      (σ (a, leftSlot i)) (σ (a, rightSlot i)) := by
    obtain ⟨hne, hl, hr⟩ := parent_rule i
    have hleft := p.count a (leftSlot i)
    have hright := p.count a (rightSlot i)
    have hdot := p.within a (leftSlot i) (rightSlot i) hne (hl.trans hr.symm)
    rw [hl] at hleft hdot
    rw [hr] at hright
    exact ⟨hroute a i, slot_ne σ a hne, hleft, hright, hdot⟩
  constructor
  · intro a i
    exact (hs a i).count (hv _) (familyOf i)
  · intro a i j hij he
    have hne := slot_ne σ a hij
    by_cases hi : familyOf i = false
    · have hj := he.symm.trans hi
      have hsi := hs a i
      have hsj := hs a j
      rw [hi, (pair_rule i hi).1, (pair_rule i hi).2] at hsi
      rw [hj, (pair_rule j hj).1, (pair_rule j hj).2] at hsj
      rw [hi]
      exact hsi.same hsj (hv false) hne
    · have hi' : familyOf i = true := by
        cases h : familyOf i with
        | false => exact False.elim (hi h)
        | true => rfl
      have hj := he.symm.trans hi'
      have htri (r s : Fin 5) (hr : familyOf r = true) (hs' : familyOf s = true)
          (hrs : r ≠ s) : PairStep S t (X true) (σ (a, r))
            (σ (a, sharedSlot r s)) (σ (a, s)) := by
        have hh := hs a r
        rw [hr] at hh
        rcases triple_rule r s hr hs' hrs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [h₁, h₂] at hh
          exact hh
        · rw [h₁, h₂] at hh
          exact hh.flip
      have hsi := htri i j hi' hj hij
      have hsj := htri j i hj hi' hij.symm
      rw [shared_symm j i] at hsj
      have hbc := p.within a j i hij.symm he.symm
      rw [hj] at hbc
      rw [hi']
      exact hsi.overlap hsj (hv true) hne hbc
  · intro a b i j hd
    have hcross (r s : Fin 5) (hr : familyOf r = familyOf i)
        (hs' : familyOf s = familyOf j) :
        (X (familyOf i)).a * (X (familyOf j)).a *
          rowDot S t (σ (a, r)) (σ (b, s)) = R := by
      have hh := p.cross a b r s (by rw [hr, hs']; exact hd)
      rw [hr, hs'] at hh
      exact hh
    exact (hs a i).cross (hs b j) (hv _) (hv _) (branch_ne σ hd)
      (familyOf i) (familyOf j)
      (hcross _ _ (parent_rule i).2.1 (parent_rule j).2.1)
      (hcross _ _ (parent_rule i).2.2 (parent_rule j).2.1)
      (hcross _ _ (parent_rule i).2.1 (parent_rule j).2.2)
      (hcross _ _ (parent_rule i).2.2 (parent_rule j).2.2)

/-- Select one representative per group as a leaf of its merger tree. -/
theorem Packet.select (p : Packet S t R X σ) : Level S t R X (leaders σ) := by
  constructor
  · intro a
    have hc := p.count a.2 (representative a.1)
    rw [representatives] at hc
    exact hc
  · intro a b hab
    have hd : a.2 ≠ b.2 ∨ familyOf (representative a.1) ≠
        familyOf (representative b.1) := by
      rw [representatives, representatives]
      by_cases he : a.2 = b.2
      · exact Or.inr (fun h => hab (Prod.ext h he))
      · exact Or.inl he
    have hc := p.cross a.2 b.2 (representative a.1) (representative b.1) hd
    rw [representatives, representatives] at hc
    exact hc

/-- Install a common first round followed by the pair and triple lists.
The working length is chosen before any private signals are realized. -/
theorem working_rounds (σ : Sites h ↪ I) (hs : Two S) (t : ℕ) (A : Finset I)
    (hA : A.card = 2) (hR : 10 ≤ pooledCount S t A) (j : ℕ) :
    ∃ U : Schedule I, SamePast S U t ∧ Two U ∧ (∀ i, U t i = A) ∧
      Level U (t + 1 + j) (pooledCount S t A)
        (fun m => BranchState.run (pooledCount S t A) m j) (leaders σ) := by
  obtain ⟨F, hF, hf⟩ := fill_round σ (firstAddr h, 0)
    (fun p => σ (p.1, leftSlot p.2)) (fun p => σ (p.1, rightSlot p.2))
    (fun p => slot_ne σ p.1 (parent_rule p.2).1)
  obtain ⟨V, hp, hv, hfirst⟩ := install hs t (fun _ => A) (fun _ => hA)
  obtain ⟨U, hq, hu, htail⟩ := install hv (t + 1) F hF
  have hpast := hp.trans hq (Nat.le_succ t)
  have hc (i : I) : U t i = A := by
    rw [← hq t (Nat.lt_succ_self t), hfirst t le_rfl]
  have hstart := packet_reset σ hc
  rw [hpast.pool (le_refl t)] at hstart
  have hrun (k : ℕ) : Packet U (t + 1 + k) (pooledCount S t A)
      (fun m => BranchState.run (pooledCount S t A) m k) σ := by
    induction k with
    | zero => exact hstart
    | succ k ih =>
        have hroute (a : Addr h) (i : Fin 5) : U (t + 1 + k) (σ (a, i)) =
            {σ (a, leftSlot i), σ (a, rightSlot i)} := by
          rw [htail (t + 1 + k) (by omega)]
          exact hf (a, i)
        exact ih.step (fun m => (BranchState.run_bounds hR m k).valid hR) hroute
  exact ⟨U, hpast, hu, hc, (hrun j).select⟩

/-- A complete block renews the two-root pool with at least a factor of
three. The previous schedule is preserved through its boundary date. -/
theorem grow_roots {d : ℝ} (hw : BranchState.Width d h) (σ : Sites h ↪ I)
    (hs : Two S) (t : ℕ) (A : Finset I) (hA : A.card = 2)
    (hB : (2 : ℝ)^h ≤ pooledCount S t A) (n : ℕ)
    (hlen : d * ((n : ℝ) + 2) ≤ pooledCount S t A)
    (hmin : pooledCount S t A ≤ 2 * d * (n : ℝ)) :
    ∃ U : Schedule I, SamePast S U t ∧ Two U ∧ (∀ i, U t i = A) ∧
      ∃ B : Finset I, B.card = 2 ∧
        3 * pooledCount S t A ≤ pooledCount U (t + 1 + (n + 1) + h) B := by
  let R := pooledCount S t A
  let X := fun m => BranchState.run R m (n + 1)
  have hR : 10 ≤ R := by
    unfold R
    linarith only [hw.large, hw.base.trans hB]
  have hR0 : 0 < R := by linarith only [hR]
  obtain ⟨V, hp, hv, hc, hl⟩ := working_rounds σ hs t A hA hR (n + 1)
  have hok (j : ℕ) (m : Bool) : ((X m).gather R j).Ready R ∧
      (((X m).gather R j).mergeInput R).Admissible := by
    have hready : (X m).Ready R := (BranchState.run_bounds hR m (n + 1)).ready
    have hg := (hready.gather_bounds hR0 j).1
    exact ⟨hg, hg.merge_valid hR0⟩
  obtain ⟨U, hq, hu, ρ, hfinal⟩ := gather_levels R X hok h V
    (t + 1 + (n + 1)) 0 (leaders σ) hv hl
  simp only [Nat.zero_add] at hfinal
  have hshare (i : I) : U t i = A := by
    rw [← hq t (by omega)]
    exact hc i
  have hsep := hw.separated hB hlen hmin
  have hgain : 3 * R ≤ pooledCount U (t + 1 + (n + 1) + h) (roots ρ) :=
    hfinal.recover hsep
  exact ⟨U, hp.trans hq (by omega), hu, hshare, roots ρ, roots_card ρ, hgain⟩

end LocalGroups

section InfiniteConstruction

/-- A boundary stores only deterministic objects. In particular the
choice of the next duration depends on the projection coefficients. -/
structure Boundary (I : Type*) [Fintype I] [DecidableEq I] (d : ℝ) (h : ℕ) where
  plan : Schedule I
  time : ℕ
  designated : Finset I
  two : Two plan
  card : designated.card = 2
  base : (2 : ℝ)^h ≤ pooledCount plan time designated
  ahead : d * ((time : ℝ) + 1) ≤ pooledCount plan time designated

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℝ} {h : ℕ}

structure Next (A B : Boundary I d h) : Prop where
  later : A.time < B.time
  past : SamePast A.plan B.plan A.time
  share : ∀ i, B.plan A.time i = A.designated
  budget : d * ((B.time : ℝ) + 1) ≤ 3 * pooledCount A.plan A.time A.designated

theorem first_boundary (hw : BranchState.Width d h) (σ : Sites h ↪ I) :
    Nonempty (Boundary I d h) := by
  obtain ⟨S, hs, A, hA, hb⟩ := initial_roots (leaders σ)
  have hd : 0 ≤ d := by linarith only [hw.large]
  have hcoeff : 2 * d ≤ 576 * d^2 := by
    linarith only [hw.large, mul_le_mul_of_nonneg_left hw.large hd]
  have hh := (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg (α := ℝ) h)).trans
    hw.delay
  have ht : d * ((h : ℝ) + 1) ≤ (2 : ℝ)^h := by
    linarith only [hh, hw.base, hw.large]
  exact ⟨⟨S, h, A, hs, hA, hb, ht.trans hb⟩⟩

theorem next_boundary (hw : BranchState.Width d h) (σ : Sites h ↪ I)
    (A : Boundary I d h) : ∃ B : Boundary I d h, Next A B := by
  obtain ⟨n, hlen, hmin, hdelay⟩ := hw.rounds A.base
  obtain ⟨U, hp, hu, hc, L, hL, hgain⟩ :=
    grow_roots hw σ A.two A.time A.designated A.card A.base n hlen hmin
  let T := A.time + 1 + (n + 1) + h
  have hlater : A.time < T := by unfold T; omega
  have hbudget : d * ((T : ℝ) + 1) ≤
      3 * pooledCount A.plan A.time A.designated := by
    unfold T
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [A.ahead, hdelay]
  have hR : 0 ≤ pooledCount A.plan A.time A.designated :=
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) h).trans A.base
  have hb : (2 : ℝ)^h ≤ pooledCount U T L := by
    apply le_trans _ hgain
    linarith only [A.base, hR]
  let B : Boundary I d h := ⟨U, T, L, hu, hL, hb, hbudget.trans hgain⟩
  exact ⟨B, hlater, hp, hc, hbudget⟩

/-- The renewal budget controls every date inside a block, including its
last merger and every unused position. -/
theorem Next.rate {A B : Boundary I d h} (hs : Next A B) (hd : 0 ≤ d)
    {t : ℕ} (hlo : A.time < t) (hhi : t ≤ B.time) (i : I) :
    d / 3 ≤ rowRate B.plan i t := by
  have hc := B.two.propagate hs.share hlo i
  rw [hs.past.pool (le_refl A.time)] at hc
  have ht : (t : ℝ) ≤ (B.time : ℝ) := Nat.cast_le.mpr hhi
  unfold rowRate
  apply (le_div_iff₀ (generation_pos t)).mpr
  linarith only [hc, hs.budget, mul_le_mul_of_nonneg_left ht hd]

/-- Take the diagonal of the successively extended schedules. Strictly
increasing boundary dates and agreement of prefixes make each transition
permanent after a finite number of extensions. -/
theorem schedule_of_chain (A : ℕ → Boundary I d h)
    (hn : ∀ n, Next (A n) (A (n + 1))) (hd : 0 ≤ d) (hK : 2 < Fintype.card I) :
    ∃ S : Schedule I, Two S ∧ (∀ N : ℕ, ∃ t ≥ N, AsymmetricAt S t) ∧
      ∃ N : ℕ, ∀ t ≥ N, ∀ i, d / 3 ≤ rowRate S i t := by
  let S : Schedule I := fun r => (A (r + 1)).plan r
  have htime (n : ℕ) : n ≤ (A n).time := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        have hh := (hn n).later
        omega
  have hstable (n k : ℕ) : (A n).time ≤ (A (n + k)).time ∧
      SamePast (A n).plan (A (n + k)).plan (A n).time := by
    induction k with
    | zero => exact ⟨le_rfl, fun _ _ => rfl⟩
    | succ k ih =>
        have hh := hn (n + k)
        rw [← Nat.add_assoc n k 1]
        exact ⟨ih.1.trans hh.later.le, ih.2.trans hh.past ih.1⟩
  have hpres (n m : ℕ) (hle : n ≤ m) : SamePast (A n).plan (A m).plan (A n).time := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (hstable n k).2
  have hp (n : ℕ) : SamePast (A n).plan S (A n).time := by
    intro r hr
    change (A n).plan r = (A (r + 1)).plan r
    by_cases hle : n ≤ r + 1
    · exact hpres n (r + 1) hle r hr
    · have hh := htime (r + 1)
      exact (hpres (r + 1) n (by omega) r (by omega)).symm
  have hcover (t : ℕ) : (A 0).time < t →
      ∃ n, (A n).time < t ∧ t ≤ (A (n + 1)).time := by
    induction t with
    | zero => intro ht; omega
    | succ t ih =>
        intro ht
        by_cases h : (A 0).time < t
        · obtain ⟨n, hlo, hhi⟩ := ih h
          by_cases hnext : t < (A (n + 1)).time
          · exact ⟨n, by omega, hnext⟩
          · have hh := (hn (n + 1)).later
            exact ⟨n + 1, by omega, by omega⟩
        · have hh := (hn 0).later
          exact ⟨0, ht, by omega⟩
  refine ⟨S, fun r i => (A (r + 1)).two r i, ?_, (A 0).time + 1, ?_⟩
  · intro N
    refine ⟨(A N).time, htime N, ?_⟩
    apply common_asymmetric hK (A N).card
    intro i
    rw [← hp (N + 1) _ (hn N).later]
    exact (hn N).share i
  · intro t ht i
    obtain ⟨n, hlo, hhi⟩ := hcover t ht
    have hr := (hn n).rate hd hlo hhi i
    unfold rowRate at hr ⊢
    rw [(hp (n + 1)).count hhi]
    exact hr

/-- The infinite, deterministic, fixed-cohort construction. -/
theorem schedule_at_width (hw : BranchState.Width d h) (σ : Sites h ↪ I)
    (hK : 2 < Fintype.card I) :
    ∃ S : Schedule I, Two S ∧ (∀ N : ℕ, ∃ t ≥ N, AsymmetricAt S t) ∧
      ∃ N : ℕ, ∀ t ≥ N, ∀ i, d / 3 ≤ rowRate S i t := by
  obtain ⟨A₀⟩ := first_boundary hw σ
  have hex (A : Boundary I d h) : ∃ B : Boundary I d h, Next A B :=
    next_boundary hw σ A
  let A : ℕ → Boundary I d h := Nat.rec (motive := fun _ => Boundary I d h)
    A₀ (fun _ a => Classical.choose (hex a))
  have hn (n : ℕ) : Next (A n) (A (n + 1)) := Classical.choose_spec (hex (A n))
  exact schedule_of_chain A hn (by linarith only [hw.large]) hK

end InfiniteConstruction

/-- Embed all active positions into an arbitrary sufficiently large finite
cohort. No extra position needs a shorter observation list. -/
def placeSites {J : Type*} [Fintype J] {K : ℕ} (hc : Fintype.card J ≤ K) : J ↪ Fin K where
  toFun j := ⟨(Fintype.equivFin J j).val, lt_of_lt_of_le (Fintype.equivFin J j).isLt hc⟩
  inj' := by
    intro i j hij
    apply (Fintype.equivFin J).injective
    apply Fin.ext
    exact congrArg (fun x : Fin K => x.val) hij

end BinaryForest

open Filter

/-- For every real target, every sufficiently large fixed cohort admits
one deterministic schedule with exactly two predecessors after the first
generation. It works for all admissible priors and noise parameters. The
strict lower rate applies to every recurring position. -/
theorem economic_two_observations (target : ℝ) :
    ∃ h : ℕ, ∀ K : ℕ, 2^h * 5 ≤ K → ∃ S : Schedule (Fin K),
      (∀ P : Parameters, BayesianSchedule P S) ∧
      (∀ t i, (S t i).card = 2) ∧
      (∀ N : ℕ, ∃ t ≥ N, AsymmetricAt S t) ∧
      (∃ N : ℕ, ∀ t ≥ N, ∀ i, target + 1 ≤ rowRate S i t) ∧
      ∀ i, target < liminf (rowRate S i) atTop := by
  let d := max 24 (3 * (target + 1))
  have hd : 24 ≤ d := le_max_left _ _
  have ht : 3 * (target + 1) ≤ d := le_max_right _ _
  obtain ⟨h, hw⟩ := BranchState.width_exists hd
  refine ⟨h, ?_⟩
  intro K hK
  have hcard : Fintype.card (BinaryForest.Sites h) ≤ K := by
    simpa only [BinaryForest.Sites, BinaryForest.Addr, Fintype.card_prod,
      Fintype.card_fin] using hK
  have hbig : 2 < Fintype.card (Fin K) := by
    rw [Fintype.card_fin]
    have hp : 0 < (2 : ℕ)^h := pow_pos (by decide) _
    omega
  obtain ⟨S, hs, ha, N, hN⟩ := BinaryForest.schedule_at_width hw
    (BinaryForest.placeSites hcard) hbig
  have hall (t : ℕ) (hnt : N ≤ t) (i : Fin K) : target + 1 ≤ rowRate S i t := by
    linarith only [ht, hN t hnt i]
  refine ⟨S, fun P => every_schedule_bayesian P S, hs, ha, ⟨N, hall⟩, ?_⟩
  intro i
  have htail : ∀ᶠ t in atTop, target + 1 ≤ rowRate S i t :=
    (eventually_ge_atTop N).mono (fun t hn => hall t hn i)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one)
    (le_liminf_from_tail (rowRate S i) (rowRate_le_card S i) htail)

end FE152



namespace FE152

open Filter MeasureTheory
open scoped ENNReal

section GaussianRestrictions

variable {J L : Type*}

/-- Read a specified subcollection of the private signal coordinates. -/
def pullSample (ι : J ↪ L) (s : L → ℝ) : J → ℝ := fun j => s (ι j)

theorem pullSample_measurable (ι : J ↪ L) : Measurable (pullSample ι) := by
  apply Measurable.of_eval
  intro j
  exact measurable_pi_apply (ι j)

/-- A translation of the selected coordinates can be implemented without
changing a single unselected coordinate. -/
theorem pullSample_translation (ι : J ↪ L) (t : J → ℝ) :
    ∃ v : L → ℝ, (∀ s, pullSample ι (s + v) = t + pullSample ι s) ∧
      ∀ l, (∀ j, ι j ≠ l) → v l = 0 := by
  classical
  let v : L → ℝ := fun l =>
    if h : ∃ j, ι j = l then t (Classical.choose h) else 0
  have hv (j : J) : v (ι j) = t j := by
    have he : ∃ k, ι k = ι j := ⟨j, rfl⟩
    unfold v
    rw [dif_pos he, ι.injective (Classical.choose_spec he)]
  refine ⟨v, ?_, ?_⟩
  · intro s
    funext j
    simp only [pullSample, Pi.add_apply, hv, add_comm]
  · intro l hl
    have hn : ¬ ∃ j, ι j = l := by
      rintro ⟨j, hj⟩
      exact hl j hj
    unfold v
    rw [dif_neg hn]

variable [Fintype J] [Fintype L]

/-- Exchanging the selected factors between two copies of the joint
product density preserves their product. -/
theorem jointPDF_subsample_exchange (P : Parameters) (θ : ℝ) (ι : J ↪ L)
    (s r : L → ℝ) (hfix : ∀ l, (∀ j, ι j ≠ l) → r l = s l) :
    jointPDF P θ r * jointPDF P θ (pullSample ι s) =
      jointPDF P θ s * jointPDF P θ (pullSample ι r) := by
  classical
  let E := (Finset.univ : Finset J).image ι
  have hfac (x : L → ℝ) : jointPDF P θ (pullSample ι x) =
      ∏ i : L, if i ∈ E then privatePDF P θ (x i) else 1 := by
    have hf : (Finset.univ : Finset L).filter (fun i => i ∈ E) = E := by
      ext l
      simp
    rw [jointPDF_product, ← Finset.prod_filter, hf]
    unfold E
    rw [Finset.prod_image (fun _ _ _ _ he => ι.injective he)]
    <;> rfl
  rw [hfac s, hfac r, jointPDF_product, jointPDF_product,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  by_cases hi : i ∈ E
  · simp only [if_pos hi, mul_comm]
  · have hne (j : J) : ι j ≠ i := fun he =>
      hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, he⟩)
    rw [hfix i hne]

theorem jointPDF_reflection (P : Parameters) (θ : ℝ) (s : J → ℝ) :
    jointPDF P θ ((fun _ : J => 2 * θ) - s) = jointPDF P θ s := by
  rw [jointPDF_product, jointPDF_product]
  refine Finset.prod_congr rfl ?_
  intro j _
  have he : (2 * θ - s j - θ)^2 = (s j - θ)^2 := by ring
  simp only [privatePDF, privateDensity, Pi.sub_apply, he]

/-- The specified Gaussian product laws are consistent under every
coordinate restriction. The change of variables uses only translations
and the reflection symmetry of the selected Gaussian factors. -/
theorem signalLaw_subsample (P : Parameters) (θ : ℝ) (ι : J ↪ L) :
    (signalLaw P θ L).map (pullSample ι) = signalLaw P θ J := by
  let pr := pullSample ι
  let c : J → ℝ := fun _ => 2 * θ
  let F := fun s : L → ℝ => jointPDF P θ s
  let f := fun t : J → ℝ => jointPDF P θ t
  have hpr : Measurable pr := pullSample_measurable ι
  have hF : Measurable F := jointPDF_measurable P θ
  have hf : Measurable f := jointPDF_measurable P θ
  have hF1 : (∫⁻ s, F s) = 1 := jointPDF_unit P θ L
  have hf1 : (∫⁻ t, f t) = 1 := jointPDF_unit P θ J
  have madd (w : J → ℝ) : Measurable (fun t : J → ℝ => t + w) := by
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply j).add measurable_const
  have htest (g : (J → ℝ) → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ s, g (pr s) ∂signalLaw P θ L) = ∫⁻ t, g t ∂signalLaw P θ J := by
    rw [signalLaw_test P θ (g := fun s => g (pr s)) (hg.comp hpr),
      signalLaw_test P θ hg]
    let A := fun (s : L → ℝ) (t : J → ℝ) => F s * g (pr s) * f (t + (c - pr s))
    let B := fun (s : L → ℝ) (t : J → ℝ) => F s * (f (t + pr s) * g (t + pr s))
    have hcoord (j : J) : Measurable (fun p : (L → ℝ) × (J → ℝ) => pr p.1 j) :=
      (measurable_pi_apply j).comp (hpr.comp measurable_fst)
    have hA : Measurable (Function.uncurry A) := by
      have hm : Measurable (fun p : (L → ℝ) × (J → ℝ) => p.2 + (c - pr p.1)) := by
        apply Measurable.of_eval
        intro j
        exact ((measurable_pi_apply j).comp measurable_snd).add
          (measurable_const.sub (hcoord j))
      change Measurable (fun p : (L → ℝ) × (J → ℝ) =>
        F p.1 * g (pr p.1) * f (p.2 + (c - pr p.1)))
      exact ((hF.comp measurable_fst).mul (hg.comp (hpr.comp measurable_fst))).mul
        (hf.comp hm)
    have hB : Measurable (Function.uncurry B) := by
      have hm : Measurable (fun p : (L → ℝ) × (J → ℝ) => p.2 + pr p.1) := by
        apply Measurable.of_eval
        intro j
        exact ((measurable_pi_apply j).comp measurable_snd).add (hcoord j)
      change Measurable (fun p : (L → ℝ) × (J → ℝ) =>
        F p.1 * (f (p.2 + pr p.1) * g (p.2 + pr p.1)))
      exact (hF.comp measurable_fst).mul ((hf.comp hm).mul (hg.comp hm))
    have hfirst (s : L → ℝ) : (∫⁻ t, A s t) = F s * g (pr s) := by
      have hm : Measurable (fun t : J → ℝ => f (t + (c - pr s))) :=
        hf.comp (madd _)
      unfold A
      rw [lintegral_const_mul _ hm, translate_integral f (c - pr s), hf1, mul_one]
    have hmiddle (t : J → ℝ) : (∫⁻ s, A s t) = ∫⁻ s, B s t := by
      obtain ⟨v, hv, hfix⟩ := pullSample_translation ι t
      calc
        _ = ∫⁻ s, A (s + v) t := (translate_integral (fun s => A s t) v).symm
        _ = _ := by
          apply lintegral_congr
          intro s
          have hs : pr (s + v) = t + pr s := hv s
          have hex : F (s + v) * f (pr s) = F s * f (t + pr s) := by
            rw [← hs]
            apply jointPDF_subsample_exchange P θ ι s (s + v)
            intro l hl
            rw [Pi.add_apply, hfix l hl, add_zero]
          have hsym : f (c - pr s) = f (pr s) := jointPDF_reflection P θ (pr s)
          have he : t + (c - (t + pr s)) = c - pr s := by abel
          unfold A B
          rw [hs, he, hsym, mul_right_comm, hex, mul_assoc]
    have hlast (s : L → ℝ) : (∫⁻ t, B s t) = F s * (∫⁻ t, f t * g t) := by
      have hm : Measurable (fun t : J → ℝ => f (t + pr s) * g (t + pr s)) :=
        (hf.mul hg).comp (madd _)
      unfold B
      rw [lintegral_const_mul _ hm]
      exact congrArg (fun x => F s * x) (translate_integral (fun t => f t * g t) (pr s))
    calc
      _ = ∫⁻ s, ∫⁻ t, A s t := lintegral_congr (fun s => (hfirst s).symm)
      _ = ∫⁻ t, ∫⁻ s, A s t := lintegral_lintegral_swap hA.aemeasurable
      _ = ∫⁻ t, ∫⁻ s, B s t := lintegral_congr hmiddle
      _ = ∫⁻ s, ∫⁻ t, B s t := by
        symm
        exact lintegral_lintegral_swap hB.aemeasurable
      _ = ∫⁻ s, F s * (∫⁻ t, f t * g t) := lintegral_congr hlast
      _ = ∫⁻ t, f t * g t := by rw [lintegral_mul_const _ hF, hF1, one_mul]
  have he : (signalLaw P θ L).map pr = (signalLaw P θ J).map id :=
    map_eq_from_tests hpr measurable_id htest
  rw [Measure.map_id] at he
  exact he

end GaussianRestrictions

section HorizonConsistency

variable {I : Type*} {T U t : ℕ}

/-- The date and position of a private signal are unchanged when a
finite history is extended. -/
def earlierIndex (h : T ≤ U) : SignalIndex I T ↪ SignalIndex I U where
  toFun a := (⟨a.1.val, by have ha := a.1.isLt; omega⟩, a.2)
  inj' := by
    intro a b hab
    have htime := congrArg (fun z : SignalIndex I U => z.1.val) hab
    have hpos := congrArg (fun z : SignalIndex I U => z.2) hab
    exact Prod.ext (Fin.ext htime) hpos

def prefixSample (h : T ≤ U) (s : Sample I U) : Sample I T :=
  pullSample (earlierIndex h) s

variable [Fintype I] [DecidableEq I]

theorem prefixSample_law (P : Parameters) (θ : ℝ) (h : T ≤ U) :
    (signalLaw P θ (SignalIndex I U)).map (prefixSample (I := I) h) =
      signalLaw P θ (SignalIndex I T) :=
  signalLaw_subsample P θ (earlierIndex (I := I) h)

theorem prefix_private (h : T ≤ U) (s : Sample I U) (ht : t ≤ T) (i : I) :
    inner ℝ (assemble I T (prefixSample h s)) (privateVector I T t i) =
      inner ℝ (assemble I U s) (privateVector I U t i) := by
  rw [privateVector, dif_pos ht, privateVector, dif_pos (ht.trans h),
    assemble_coordinate, assemble_coordinate]
  <;> rfl

/-- Gram transport also transports realized statistics. The induction
uses only private signals through the agent's own generation. -/
theorem prefix_row_reading (h : T ≤ U) (S : Schedule I) (s : Sample I U)
    (ht : t ≤ T) (i : I) :
    inner ℝ (assemble I T (prefixSample h s))
        (networkRows S (stateVector I T) (privateVector I T) t i) =
      inner ℝ (assemble I U s)
        (networkRows S (stateVector I U) (privateVector I U) t i) := by
  induction t generalizing i with
  | zero =>
      rw [networkRows, networkRows]
      exact prefix_private h s ht i
  | succ t ih =>
      have hT := Nat.le_of_succ_le ht
      have hU := hT.trans h
      have hf := history_frame I T
      have hg := history_frame I U
      have hr := hf.row_gram hg S hT hU
      have hc (j : I) : inner ℝ (stateVector I T)
          (networkRows S (stateVector I T) (privateVector I T) t j) =
          inner ℝ (stateVector I U)
          (networkRows S (stateVector I U) (privateVector I U) t j) :=
        (hf.calibrated S hT j).trans ((hr j j).trans (hg.calibrated S hU j).symm)
      rw [networkRows, networkRows, inner_add_right, inner_add_right,
        poolRows_transfer hr hc (S t i) (ih hT), prefix_private h s ht i]

theorem historyAction_prefix (P : Parameters) (S : Schedule I) (h : T ≤ U)
    (ht : t ≤ T) (i : I) (s : Sample I U) :
    historyAction P S T t i (prefixSample h s) = historyAction P S U t i s :=
  congrArg (posteriorReport P) (prefix_row_reading h S s ht i)

theorem historyView_prefix (P : Parameters) (S : Schedule I) (h : T ≤ U)
    (ht : t ≤ T) (i : I) (s : Sample I U) :
    historyView P S T t i (prefixSample h s) = historyView P S U t i s := by
  apply Prod.ext
  · exact prefix_private h s ht i
  · funext j
    have hp : t - 1 ≤ T := (Nat.sub_le _ _).trans ht
    simp only [historyView, historyAction_prefix P S h hp j s]

/-- One measurable strategy for each economic agent implements the
reports simultaneously on every horizon containing that agent. -/
theorem horizon_independent_strategy (P : Parameters) (S : Schedule I) :
    ∃ f : ℕ → I → (ℝ × (I → ℝ)) → ℝ,
      ∀ t i, Measurable (f t i) ∧ (∀ o, f t i o ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ U, t ≤ U → ∀ s : Sample I U,
          f t i (historyView P S U t i s) = historyAction P S U t i s := by
  let f := fun t : ℕ => fun i : I =>
    Classical.choose (historyAction_strategy P S (le_refl t) i)
  refine ⟨f, ?_⟩
  intro t i
  obtain ⟨hf, ha, he⟩ := Classical.choose_spec (historyAction_strategy P S (le_refl t) i)
  refine ⟨hf, ha, ?_⟩
  intro U ht s
  have hh := he (prefixSample ht s)
  rw [historyView_prefix P S ht (le_refl t) i s,
    historyAction_prefix P S ht (le_refl t) i s] at hh
  exact hh

end HorizonConsistency

section CountIdentification

theorem normalFactor_pos (P : Parameters) : 0 < normalFactor P := by
  have hc : 0 < (2 * P.sigma^2)⁻¹ :=
    inv_pos.mpr (mul_pos (by norm_num) (pow_pos P.sigma_pos _))
  unfold normalFactor
  exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (kernelMass_ne_top hc))
    (ENNReal.inv_ne_top.mpr (kernelMass_pos hc).ne')

/-- Every nonempty interval on the negative half-line has positive mass
under the centered private Gaussian. -/
theorem privateLaw_negative_interval (P : Parameters) {a b : ℝ}
    (hab : a < b) (hb : b ≤ 0) : 0 < privateLaw P 0 (Set.Ioo a b) := by
  let w := privatePDF P 0 a
  have hw : 0 < w := ENNReal.ofReal_pos.mpr
    (mul_pos (normalFactor_pos P) (Real.exp_pos _))
  have hv : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [privateLaw, withDensity_apply _ measurableSet_Ioo]
  calc
    0 < w * volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo] at hv ⊢
      unfold w privatePDF at hw ⊢
      rw [← ENNReal.ofReal_mul (privateDensity_nonneg P 0 a)]
      exact ENNReal.ofReal_pos.mpr
        (mul_pos (ENNReal.ofReal_pos.mp hw) (ENNReal.ofReal_pos.mp hv))
    _ = ∫⁻ _x : ℝ in Set.Ioo a b, w := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in Set.Ioo a b, privatePDF P 0 x := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        have hx0 : x ≤ 0 := hx.2.le.trans hb
        have hsq : x^2 ≤ a^2 := by
          have hh := mul_self_le_mul_self (neg_nonneg.mpr hx0) (neg_le_neg hx.1.le)
          linarith only [hh]
        change ENNReal.ofReal (privateDensity P 0 a) ≤ ENNReal.ofReal (privateDensity P 0 x)
        apply ENNReal.ofReal_le_ofReal
        simp only [privateDensity, sub_zero]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg hsq)
            (mul_nonneg (by norm_num) (sq_nonneg P.sigma)))) (normalFactor_pos P).le
      · simp [hx]

/-- In the positive state, positive net log odds become strictly more
likely as the real effective count increases. This includes count zero. -/
theorem countLaw_strict (P : Parameters) {r q : ℝ} (hr : 0 ≤ r) (hrq : r < q) :
    countLaw P 1 r (Set.Ioi 0) < countLaw P 1 q (Set.Ioi 0) := by
  let G := fun v z : ℝ => 2 * (1 * v + Real.sqrt v * z) / P.sigma^2
  let A := fun v : ℝ => G v ⁻¹' Set.Ioi (0 : ℝ)
  let D := Set.Ioi (-Real.sqrt r)
  let E := Set.Ioo (-Real.sqrt q) (-Real.sqrt r)
  let μ := privateLaw P 0
  letI : IsProbabilityMeasure μ := privateLaw_probability P 0
  have hq : 0 < q := hr.trans_lt hrq
  have hlt := Real.sqrt_lt_sqrt hr hrq
  have hG (v : ℝ) : Measurable (G v) := by unfold G; fun_prop
  have hmeasure (v : ℝ) : countLaw P 1 v (Set.Ioi 0) = μ (A v) :=
    Measure.map_apply (hG v) measurableSet_Ioi
  have test (v z : ℝ) (hv : 0 ≤ v) : z ∈ A v ↔ 0 < Real.sqrt v * (Real.sqrt v + z) := by
    change 0 < 2 * (1 * v + Real.sqrt v * z) / P.sigma^2 ↔ _
    rw [lt_div_iff₀ (pow_pos P.sigma_pos 2), zero_mul, one_mul,
      mul_add (Real.sqrt v), ← pow_two, Real.sq_sqrt hv]
    constructor <;> intro h <;> linarith only [h]
  have hsub : A r ⊆ D := by
    intro z hz
    have hprod := (test r z hr).mp hz
    change -Real.sqrt r < z
    by_contra hn
    have hs : Real.sqrt r + z ≤ 0 := by linarith only [le_of_not_gt hn]
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hs)) hprod
  have hsub' : D ∪ E ⊆ A q := by
    intro z hz
    have hx : -Real.sqrt q < z := by
      rcases hz with hz | hz
      · exact (neg_lt_neg hlt).trans hz
      · exact hz.1
    exact (test q z hq.le).mpr (mul_pos (Real.sqrt_pos.mpr hq) (by linarith only [hx]))
  have hdis : Disjoint D E := by
    apply Set.disjoint_left.mpr
    intro z hz he
    exact (not_lt_of_ge he.2.le) hz
  have hpos : 0 < μ E := privateLaw_negative_interval P (neg_lt_neg hlt)
    (neg_nonpos.mpr (Real.sqrt_nonneg _))
  have hstrict : μ D < μ (D ∪ E) := by
    rw [measure_union hdis (show MeasurableSet E from measurableSet_Ioo)]
    by_contra hn
    have hl := ENNReal.toReal_mono (measure_ne_top μ D) (le_of_not_gt hn)
    rw [ENNReal.toReal_add (measure_ne_top μ D) (measure_ne_top μ E)] at hl
    linarith only [hl, ENNReal.toReal_pos hpos.ne' (measure_ne_top μ E)]
  rw [hmeasure r, hmeasure q]
  exact (measure_mono hsub).trans_lt (hstrict.trans_le (measure_mono hsub'))

theorem countLaw_unique (P : Parameters) {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q)
    (he : countLaw P 1 r = countLaw P 1 q) : r = q := by
  have h := congrArg (fun μ : Measure ℝ => μ (Set.Ioi 0)) he
  rcases lt_trichotomy r q with hlt | heq | hgt
  · exact False.elim ((countLaw_strict P hr hlt).ne h)
  · exact heq
  · exact False.elim ((countLaw_strict P hq hgt).ne h.symm)

/-- The distributional definition of an effective count, without any
reference to the Euclidean construction of the reports. -/
def EffectiveCount (P : Parameters) {J : Type*} [Fintype J]
    (a : (J → ℝ) → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ θ : ℝ, θ = -1 ∨ θ = 1 →
    (signalLaw P θ J).map (fun s => logEvidence P (a s)) = countLaw P θ r

theorem EffectiveCount.unique {P : Parameters} {J : Type*} [Fintype J]
    {a : (J → ℝ) → ℝ} {r q : ℝ} (hr : EffectiveCount P a r)
    (hq : EffectiveCount P a q) : r = q :=
  countLaw_unique P hr.1 hq.1 ((hr.2 1 (Or.inr rfl)).symm.trans (hq.2 1 (Or.inr rfl)))

end CountIdentification

section PosteriorUniqueness

variable {X : Type*} [MeasurableSpace X]

/-- Nonnegative testing of a state-weighted posterior identity. -/
def weightedTerm (f w : X → ℝ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (f x) * ENNReal.ofReal (w x)

theorem weightedTerm_split (f g w : X → ℝ) {p : ℝ} (hp : 0 < p)
    (hf : ∀ x, 0 ≤ f x) (he : ∀ x, g x = f x + p * w x) (x : X) :
    weightedTerm f w x + weightedTerm (fun y => p * w y) w x = weightedTerm g w x := by
  unfold weightedTerm
  by_cases hx : 0 ≤ w x
  · rw [← add_mul, ← ENNReal.ofReal_add (hf x) (mul_nonneg hp.le hx), he x]
  · rw [ENNReal.ofReal_eq_zero.mpr (lt_of_not_ge hx).le]
    simp

/-- If the integral cannot increase after adding a strictly positive
multiple of the positive part of w squared, then w is nonpositive almost
surely. Finiteness is derived from feasibility and the probability law. -/
theorem weightedTerm_nonpos (μ : Measure X) [IsProbabilityMeasure μ]
    (f g w : X → ℝ) {p : ℝ} (hp : 0 < p) (hf : Measurable f) (hw : Measurable w)
    (hfb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hwb : ∀ x, w x ≤ 1)
    (he : ∀ x, g x = f x + p * w x)
    (hi : (∫⁻ x, weightedTerm g w x ∂μ) ≤ ∫⁻ x, weightedTerm f w x ∂μ) :
    ∀ᵐ x ∂μ, w x ≤ 0 := by
  let d := weightedTerm (fun y => p * w y) w
  have hfm : Measurable (weightedTerm f w) := by unfold weightedTerm; fun_prop
  have hdm : Measurable d := by unfold d weightedTerm; fun_prop
  have hfin : (∫⁻ x, weightedTerm f w x ∂μ) ≠ ⊤ := by
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _x : X, (1 : ℝ≥0∞) ∂μ := by
        apply lintegral_mono
        intro x
        calc
          _ ≤ ENNReal.ofReal (1 : ℝ) * ENNReal.ofReal (1 : ℝ) :=
            mul_le_mul (ENNReal.ofReal_le_ofReal (hfb x).2)
              (ENNReal.ofReal_le_ofReal (hwb x)) bot_le bot_le
          _ = 1 := by simp
      _ < ⊤ := by simp
  have hsum : (∫⁻ x, weightedTerm f w x ∂μ) + (∫⁻ x, d x ∂μ) ≤
      ∫⁻ x, weightedTerm f w x ∂μ := by
    rw [← lintegral_add_left hfm]
    apply le_trans _ hi
    apply le_of_eq
    apply lintegral_congr
    intro x
    exact weightedTerm_split f g w hp (fun y => (hfb y).1) he x
  have hdfin : (∫⁻ x, d x ∂μ) ≠ ⊤ := by
    intro ht
    apply hfin
    apply le_antisymm le_top
    calc
      ⊤ = ∫⁻ x, d x ∂μ := ht.symm
      _ ≤ _ := (le_add_of_nonneg_left bot_le).trans hsum
  have hzero : (∫⁻ x, d x ∂μ) = 0 := by
    have hreal := ENNReal.toReal_mono hfin hsum
    rw [ENNReal.toReal_add hfin hdfin] at hreal
    by_contra hn
    linarith only [hreal, ENNReal.toReal_pos hn hdfin]
  have hae : ∀ᵐ x ∂μ, d x = 0 := (lintegral_eq_zero_iff hdm).mp hzero
  refine hae.mono ?_
  intro x hx
  by_contra hn
  have hpos := lt_of_not_ge hn
  have hd : 0 < d x := by
    change 0 < ENNReal.ofReal (p * w x) * ENNReal.ofReal (w x)
    rw [← ENNReal.ofReal_mul (mul_pos hp hpos).le]
    exact ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hp hpos) hpos)
  exact hd.ne' hx

def TestBalance (P : Parameters) (μ ν : Measure X) (a w : X → ℝ) : Prop :=
  (∫⁻ x, weightedTerm (fun y => P.prior * (1 - a y)) w x ∂μ) =
    ∫⁻ x, weightedTerm (fun y => (1 - P.prior) * a y) w x ∂ν

/-- Comparing two reports with the common test (a-b) positive part
orders the reports almost surely in both states. -/
theorem balanced_order (P : Parameters) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hfa : ∀ x, a x ∈ Set.Icc (0 : ℝ) 1) (hfb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1)
    (hae : TestBalance P μ ν a (fun x => a x - b x))
    (hbe : TestBalance P μ ν b (fun x => a x - b x)) :
    (∀ᵐ x ∂μ, a x ≤ b x) ∧ (∀ᵐ x ∂ν, a x ≤ b x) := by
  let w := fun x => a x - b x
  let f := fun x => P.prior * (1 - a x)
  let g := fun x => P.prior * (1 - b x)
  let v := fun x => (1 - P.prior) * b x
  let u := fun x => (1 - P.prior) * a x
  have hp := P.prior_pos
  have hn := sub_pos.mpr P.prior_lt_one
  have hw : Measurable w := ha.sub hb
  have hf : Measurable f := measurable_const.mul (measurable_const.sub ha)
  have hv : Measurable v := measurable_const.mul hb
  have hw1 (x : X) : w x ≤ 1 := (sub_le_self _ (hfb x).1).trans (hfa x).2
  have hbf (x : X) : f x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hp.le (sub_nonneg.mpr (hfa x).2),
      (mul_le_of_le_one_right hp.le (sub_le_self _ (hfa x).1)).trans P.prior_lt_one.le⟩
  have hbv (x : X) : v x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hn.le (hfb x).1,
      (mul_le_of_le_one_right hn.le (hfb x).2).trans (sub_le_self _ hp.le)⟩
  have hg (x : X) : g x = f x + P.prior * w x := by unfold g f w; ring
  have hu (x : X) : u x = v x + (1 - P.prior) * w x := by unfold u v w; ring
  change (∫⁻ x, weightedTerm f w x ∂μ) = ∫⁻ x, weightedTerm u w x ∂ν at hae
  change (∫⁻ x, weightedTerm g w x ∂μ) = ∫⁻ x, weightedTerm v w x ∂ν at hbe
  have hμ : ∀ᵐ x ∂μ, w x ≤ 0 := by
    refine weightedTerm_nonpos μ f g w hp hf hw hbf hw1 hg ?_
    rw [hbe, hae]
    apply lintegral_mono
    intro x
    exact (le_add_of_nonneg_right bot_le).trans
      (weightedTerm_split v u w hn (fun y => (hbv y).1) hu x).le
  have hν : ∀ᵐ x ∂ν, w x ≤ 0 := by
    refine weightedTerm_nonpos ν v u w hn hv hw hbv hw1 hu ?_
    rw [← hae, ← hbe]
    apply lintegral_mono
    intro x
    exact (le_add_of_nonneg_right bot_le).trans
      (weightedTerm_split f g w hp (fun y => (hbf y).1) hg x).le
  exact ⟨hμ.mono (fun _ hx => sub_nonpos.mp hx), hν.mono (fun _ hx => sub_nonpos.mp hx)⟩

variable {J Ω : Type*} [Fintype J] [MeasurableSpace Ω] {P : Parameters}
  {obs obs' : (J → ℝ) → Ω} {a b : (J → ℝ) → ℝ}

theorem IsBayesRule.weighted (ha : IsBayesRule P obs a) {w : (J → ℝ) → ℝ}
    (k : Ω → ℝ) (hk : Measurable k)
    (hμ : ∀ᵐ s ∂signalLaw P 1 J, k (obs s) = w s)
    (hν : ∀ᵐ s ∂signalLaw P (-1) J, k (obs s) = w s) :
    TestBalance P (signalLaw P 1 J) (signalLaw P (-1) J) a w := by
  have hm : Measurable (fun o => ENNReal.ofReal (k o)) := by fun_prop
  unfold TestBalance weightedTerm
  calc
    _ = ∫⁻ s, ENNReal.ofReal (P.prior * (1 - a s)) * ENNReal.ofReal (k (obs s))
        ∂signalLaw P 1 J := by
      apply lintegral_congr_ae
      refine hμ.mono ?_
      intro s hs
      exact congrArg (fun r : ℝ => ENNReal.ofReal (P.prior * (1 - a s)) *
        ENNReal.ofReal r) hs.symm
    _ = ∫⁻ s, ENNReal.ofReal ((1 - P.prior) * a s) * ENNReal.ofReal (k (obs s))
        ∂signalLaw P (-1) J := ha.balance _ hm
    _ = _ := by
      apply lintegral_congr_ae
      refine hν.mono ?_
      intro s hs
      exact congrArg (fun r : ℝ => ENNReal.ofReal ((1 - P.prior) * a s) *
        ENNReal.ofReal r) hs

theorem IsBayesRule.ordered (ha : IsBayesRule P obs a) (hb : IsBayesRule P obs' b)
    (hμ : ∀ᵐ s ∂signalLaw P 1 J, obs s = obs' s)
    (hν : ∀ᵐ s ∂signalLaw P (-1) J, obs s = obs' s) :
    (∀ᵐ s ∂signalLaw P 1 J, a s ≤ b s) ∧ (∀ᵐ s ∂signalLaw P (-1) J, a s ≤ b s) := by
  obtain ⟨f, hf, hfa, hfe⟩ := ha.strategy
  obtain ⟨g, hg, hga, hge⟩ := hb.strategy
  have hma : Measurable a := by
    have he : a = f ∘ obs := funext (fun s => (hfe s).symm)
    rw [he]
    exact hf.comp ha.observable
  have hmb : Measurable b := by
    have he : b = g ∘ obs' := funext (fun s => (hge s).symm)
    rw [he]
    exact hg.comp hb.observable
  have hva (s : J → ℝ) : a s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hfe s]
    exact hfa _
  have hvb (s : J → ℝ) : b s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hge s]
    exact hga _
  let w := fun s => a s - b s
  let k := fun o => f o - g o
  have hk : Measurable k := hf.sub hg
  have hw1 (s : J → ℝ) (he : obs s = obs' s) : k (obs s) = w s := by
    unfold k w
    rw [hfe s, he, hge s]
  have hw2 (s : J → ℝ) (he : obs s = obs' s) : k (obs' s) = w s := by
    rw [← he]
    exact hw1 s he
  letI : IsProbabilityMeasure (signalLaw P 1 J) := signalLaw_probability P 1 J
  letI : IsProbabilityMeasure (signalLaw P (-1) J) := signalLaw_probability P (-1) J
  exact balanced_order P (signalLaw P 1 J) (signalLaw P (-1) J) a b hma hmb hva hvb
    (ha.weighted k hk (hμ.mono hw1) (hν.mono hw1))
    (hb.weighted k hk (hμ.mono hw2) (hν.mono hw2))

/-- Posterior reports are unique under each state law, even when the
observation variables agree only almost surely. -/
theorem IsBayesRule.unique_ae (ha : IsBayesRule P obs a) (hb : IsBayesRule P obs' b)
    (hμ : ∀ᵐ s ∂signalLaw P 1 J, obs s = obs' s)
    (hν : ∀ᵐ s ∂signalLaw P (-1) J, obs s = obs' s) :
    ∀ θ : ℝ, θ = -1 ∨ θ = 1 → ∀ᵐ s ∂signalLaw P θ J, a s = b s := by
  obtain ⟨hp, hn⟩ := ha.ordered hb hμ hν
  obtain ⟨hp', hn'⟩ := hb.ordered ha (hμ.mono (fun _ h => h.symm))
    (hν.mono (fun _ h => h.symm))
  intro θ hθ
  rcases hθ with rfl | rfl
  · exact (hn.and hn').mono (fun _ h => le_antisymm h.1 h.2)
  · exact (hp.and hp').mono (fun _ h => le_antisymm h.1 h.2)

end PosteriorUniqueness

section ArbitraryProfiles

abbrev ActionProfile (I : Type*) (T : ℕ) := ℕ → I → Sample I T → ℝ

variable {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}

/-- The actual observations induced by an arbitrary action profile. -/
def profileView (S : Schedule I) (A : ActionProfile I T) (t : ℕ) (i : I)
    (s : Sample I T) : ℝ × (I → ℝ) :=
  (inner ℝ (assemble I T s) (privateVector I T t i),
    fun j => if j ∈ observations S t i then A (t - 1) j s else 0)

/-- This condition uses the private signal, observed actions, feasible
strategies and posterior balance under the primitive conditional laws.
It does not impose a linear form or a count recursion on the strategies. -/
def PosteriorProfile (P : Parameters) (S : Schedule I) (A : ActionProfile I T) : Prop :=
  ∀ t : ℕ, t ≤ T → ∀ i, IsBayesRule P (profileView S A t i) (A t i)

theorem canonical_profile (P : Parameters) (S : Schedule I) (T : ℕ) :
    PosteriorProfile P S (historyAction P S T) :=
  fun _ ht i => historyAction_bayesian P S ht i

variable {P : Parameters} {S : Schedule I} {A : ActionProfile I T}

/-- Sequential induction identifies every Bayesian profile almost surely
under both conditional laws, including arbitrary choices on null events. -/
theorem PosteriorProfile.actions (h : PosteriorProfile P S A) {t : ℕ} (ht : t ≤ T)
    (i : I) : ∀ θ : ℝ, θ = -1 ∨ θ = 1 →
      ∀ᵐ s ∂signalLaw P θ (SignalIndex I T), A t i s = historyAction P S T t i s := by
  induction t generalizing i with
  | zero =>
      have hv (θ : ℝ) : ∀ᵐ s ∂signalLaw P θ (SignalIndex I T),
          profileView S A 0 i s = historyView P S T 0 i s := by
        refine Eventually.of_forall ?_
        intro s
        simp [profileView, historyView, observations]
      exact (h 0 ht i).unique_ae (historyAction_bayesian P S ht i) (hv 1) (hv (-1))
  | succ t ih =>
      have hv (θ : ℝ) (hθ : θ = -1 ∨ θ = 1) :
          ∀ᵐ s ∂signalLaw P θ (SignalIndex I T),
            profileView S A (t + 1) i s = historyView P S T (t + 1) i s := by
        have hp : ∀ᵐ s ∂signalLaw P θ (SignalIndex I T),
            ∀ j, A t j s = historyAction P S T t j s :=
          eventually_all.mpr (fun j => ih (Nat.le_of_succ_le ht) j θ hθ)
        refine hp.mono ?_
        intro s hs
        simp only [profileView, historyView, Nat.add_sub_cancel, hs]
      exact (h (t + 1) ht i).unique_ae (historyAction_bayesian P S ht i)
        (hv 1 (Or.inr rfl)) (hv (-1) (Or.inl rfl))

/-- The distributional effective count of any Bayesian action is exactly
the row count used in all the rate theorems. -/
theorem PosteriorProfile.effective (h : PosteriorProfile P S A) {t : ℕ} (ht : t ≤ T)
    (i : I) : EffectiveCount P (A t i) (rowCount S t i) := by
  refine ⟨(rowCount_positive S t i).le, ?_⟩
  intro θ hθ
  apply Eq.trans _ (historyAction_evidence_law P S ht i θ)
  apply Measure.map_congr
  exact (h.actions ht i θ hθ).mono (fun _ he => congrArg (logEvidence P) he)

theorem PosteriorProfile.effective_iff (h : PosteriorProfile P S A) {t : ℕ}
    (ht : t ≤ T) (i : I) (r : ℝ) :
    EffectiveCount P (A t i) r ↔ r = rowCount S t i := by
  constructor
  · intro hr
    exact hr.unique (h.effective ht i)
  · intro hr
    rw [hr]
    exact h.effective ht i

end ArbitraryProfiles

end FE152



namespace FE152

open Filter MeasureTheory
open scoped ENNReal Topology

section OptimalReplies

/-- A feasible measurable strategy is optimal when it minimizes conditional
squared loss almost surely under both state laws. The posterior used to
evaluate loss is specified independently of the strategy being tested. -/
def IsOptimalReply (P : Parameters) {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (obs : (J → ℝ) → Ω) (a : (J → ℝ) → ℝ) : Prop :=
  (∃ f : Ω → ℝ, Measurable f ∧ (∀ o, f o ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ s, f (obs s) = a s) ∧
  ∃ q : (J → ℝ) → ℝ, IsBayesRule P obs q ∧
    ∀ θ : ℝ, θ = -1 ∨ θ = 1 →
      ∀ᵐ s ∂signalLaw P θ J, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        loss (q s) (a s) ≤ loss (q s) b

/-- Strict quadratic loss forces posterior reporting, allowing arbitrary
feasible choices on null observations. Conversely the posterior itself
minimizes conditional loss at every observation. -/
theorem optimal_reply_iff (P : Parameters) {J Ω : Type*} [Fintype J]
    [MeasurableSpace Ω] (obs : (J → ℝ) → Ω) (a : (J → ℝ) → ℝ) :
    IsOptimalReply P obs a ↔ IsBayesRule P obs a := by
  constructor
  · rintro ⟨hstrat, q, hq, hopt⟩
    have hfeas (s : J → ℝ) : q s ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨f, _, hf, he⟩ := hq.strategy
      rw [← he s]
      exact hf _
    have heq (θ : ℝ) (hθ : θ = -1 ∨ θ = 1) :
        ∀ᵐ s ∂signalLaw P θ J, a s = q s := by
      refine (hopt θ hθ).mono ?_
      intro s hs
      have hh := hs (q s) (hfeas s)
      rw [loss_gap (q s) (a s)] at hh
      by_contra hn
      linarith only [hh, sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
    refine ⟨hq.observable, hstrat, ?_⟩
    intro g hg
    refine Eq.trans ?_ ((hq.balance g hg).trans ?_)
    · apply lintegral_congr_ae
      refine (heq 1 (Or.inr rfl)).mono ?_
      intro s hs
      exact congrArg (fun r : ℝ => ENNReal.ofReal (P.prior * (1 - r)) * g (obs s)) hs
    · apply lintegral_congr_ae
      refine (heq (-1) (Or.inl rfl)).mono ?_
      intro s hs
      exact congrArg (fun r : ℝ => ENNReal.ofReal ((1 - P.prior) * r) * g (obs s)) hs.symm
  · intro ha
    refine ⟨ha.strategy, a, ha, ?_⟩
    intro θ _
    refine Eventually.of_forall ?_
    intro s b _
    rw [loss_gap (a s) b]
    exact le_add_of_nonneg_right (sq_nonneg _)

variable {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}

/-- The economic profile condition uses only own signals, the selected
previous actions, feasible strategies, and conditional loss minimization. -/
def OptimalProfile (P : Parameters) (S : Schedule I) (A : ActionProfile I T) : Prop :=
  ∀ t : ℕ, t ≤ T → ∀ i, IsOptimalReply P (profileView S A t i) (A t i)

theorem optimal_profile_iff (P : Parameters) (S : Schedule I) (A : ActionProfile I T) :
    OptimalProfile P S A ↔ PosteriorProfile P S A := by
  constructor
  · intro h t ht i
    exact (optimal_reply_iff P _ _).mp (h t ht i)
  · intro h t ht i
    exact (optimal_reply_iff P _ _).mpr (h t ht i)

/-- The log likelihood ratio of a single primitive Gaussian signal. -/
theorem private_log_likelihood (P : Parameters) (x : ℝ) :
    Real.log (privateDensity P 1 x / privateDensity P (-1) x) =
      2 * x / P.sigma^2 := by
  have hp (θ : ℝ) : 0 < privateDensity P θ x :=
    mul_pos (normalFactor_pos P) (Real.exp_pos _)
  rw [Real.log_div (hp 1).ne' (hp (-1)).ne']
  unfold privateDensity
  rw [Real.log_mul (normalFactor_pos P).ne' (Real.exp_pos _).ne',
    Real.log_mul (normalFactor_pos P).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  field_simp [(pow_pos P.sigma_pos 2).ne'] <;> ring

/-- A count path described entirely in terms of distributions of optimal
reports. No projection coefficients occur in this definition. -/
def EconomicCounts (P : Parameters) (S : Schedule I) (r : ℕ → I → ℝ) : Prop :=
  ∀ T : ℕ, ∃ A : ActionProfile I T, OptimalProfile P S A ∧
    ∀ t : ℕ, t ≤ T → ∀ i, EffectiveCount P (A t i) (r t i)

/-- Existence and identification of the entire economic count path. -/
theorem economic_counts_iff (P : Parameters) (S : Schedule I) (r : ℕ → I → ℝ) :
    EconomicCounts P S r ↔ r = rowCount S := by
  constructor
  · intro h
    funext t i
    obtain ⟨A, ho, he⟩ := h t
    have hp := (optimal_profile_iff P S A).mp ho
    exact (hp.effective_iff (le_refl t) i (r t i)).mp (he t (le_refl t) i)
  · intro he
    rw [he]
    intro T
    have hp := canonical_profile P S T
    exact ⟨historyAction P S T, (optimal_profile_iff P S _).mpr hp,
      fun t ht i => hp.effective ht i⟩

/-- Economic interpretation of the numerical rates, valid simultaneously
for all finite horizons. The signal laws restrict consistently, and one
strategy per agent implements the canonical actions on every horizon. -/
structure EconomicLaws (P : Parameters) (S : Schedule I) : Prop where
  signals : ∀ (θ : ℝ) (T : ℕ),
    IsProbabilityMeasure (privateLaw P θ) ∧
    IsProbabilityMeasure (signalLaw P θ (SignalIndex I T)) ∧
    ∀ g : SignalIndex I T → ℝ → ℝ≥0∞, (∀ j, Measurable (g j)) →
      (∫⁻ s, (∏ j, g j (s j)) ∂signalLaw P θ (SignalIndex I T)) =
        ∏ j, ∫⁻ x, g j x ∂privateLaw P θ
  restrictions : ∀ (θ : ℝ) (T U : ℕ) (h : T ≤ U),
    (signalLaw P θ (SignalIndex I U)).map (prefixSample (I := I) h) =
      signalLaw P θ (SignalIndex I T)
  integerCounts : ∀ (T : ℕ) (θ : ℝ),
    (signalLaw P θ (SignalIndex I T)).map
      (fun s => ∑ j, Real.log (privateDensity P 1 (s j) / privateDensity P (-1) (s j))) =
      countLaw P θ (Fintype.card (SignalIndex I T) : ℝ)
  commonStrategy : ∃ f : ℕ → I → (ℝ × (I → ℝ)) → ℝ,
    ∀ t i, Measurable (f t i) ∧ (∀ o, f t i o ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ U, t ≤ U → ∀ s : Sample I U,
        f t i (historyView P S U t i s) = historyAction P S U t i s
  reporting : BayesianSchedule P S
  existence : ∀ T : ℕ, OptimalProfile P S (historyAction P S T)
  identification : ∀ (T : ℕ) (A : ActionProfile I T), OptimalProfile P S A →
    ∀ t : ℕ, t ≤ T → ∀ i,
      (∀ θ : ℝ, θ = -1 ∨ θ = 1 → ∀ᵐ s ∂signalLaw P θ (SignalIndex I T),
        A t i s = historyAction P S T t i s) ∧
      ∀ r : ℝ, EffectiveCount P (A t i) r ↔ r = rowCount S t i
  countPath : ∀ r : ℕ → I → ℝ, EconomicCounts P S r ↔ r = rowCount S

theorem economic_laws [Nonempty I] (P : Parameters) (S : Schedule I) : EconomicLaws P S := by
  refine ⟨?_, ?_, ?_, horizon_independent_strategy P S, every_schedule_bayesian P S,
    ?_, ?_, economic_counts_iff P S⟩
  · intro θ T
    exact ⟨privateLaw_probability P θ, signalLaw_probability P θ (SignalIndex I T),
      fun g hg => signalLaw_independent P θ g hg⟩
  · intro θ T U h
    exact prefixSample_law (I := I) P θ h
  · intro T θ
    have he (s : Sample I T) :
        (∑ j, Real.log (privateDensity P 1 (s j) / privateDensity P (-1) (s j))) =
          2 * (∑ j, s j) / P.sigma^2 := by
      simp only [private_log_likelihood, ← Finset.sum_div, ← Finset.mul_sum]
    simp only [he]
    exact independent_evidence_law I T P θ
  · intro T
    exact (optimal_profile_iff P S _).mpr (canonical_profile P S T)
  · intro T A ho t ht i
    have hp := (optimal_profile_iff P S A).mp ho
    exact ⟨hp.actions ht i, hp.effective_iff ht i⟩

end OptimalReplies

section Listener

/-- Relabeling a list of observed statistics preserves its projection. -/
theorem poolRows_image_eq {I J E : Type*} [DecidableEq J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (x : J → E) (s : Finset I) (f : I → J) :
    poolRows u x (s.image f) = poolRows u (fun i => x (f i)) s := by
  have he : rowSpan x (s.image f) = rowSpan (fun i => x (f i)) s := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact row_mem (fun i => x (f i)) hi
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact row_mem x (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hp := poolRows_spec u x (s.image f)
  rw [he] at hp
  exact hp.unique (poolRows_spec u (fun i => x (f i)) s)

variable {I : Type*} [DecidableEq I]

/-- Add a position observing k alone. No original agent observes it. -/
def addListener (S : Schedule I) (k : I) : Schedule (I ⊕ Fin 1) :=
  fun t i => match i with
    | Sum.inl j => (S t j).image Sum.inl
    | Sum.inr _ => {Sum.inl k}

theorem addListener_directed (S : Schedule I) (k : I) (t : ℕ) :
    AsymmetricAt (addListener S k) t := by
  refine ⟨Sum.inr 0, Sum.inl k, ?_, ?_⟩
  · exact Finset.mem_singleton_self _
  · intro h
    change (Sum.inr 0 : I ⊕ Fin 1) ∈ (S t k).image Sum.inl at h
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
    cases he

variable [Fintype I]

/-- Restrict the larger signal frame to the original positions. Their
statistics and effective counts are unchanged by the extra position. -/
theorem addListener_count (S : Schedule I) (k : I) (t : ℕ) (i : I) :
    rowCount (addListener S k) t (Sum.inl i) = rowCount S t i := by
  let u := stateVector (I ⊕ Fin 1) t
  let e := privateVector (I ⊕ Fin 1) t
  let f := fun (r : ℕ) (j : I) => e r (Sum.inl j)
  have hf : SignalFrame u e t := history_frame (I ⊕ Fin 1) t
  have hg : SignalFrame u f t := by
    constructor
    · intro r hr
      constructor
      · intro j
        exact (hf.atTime r hr).fresh (Sum.inl j)
      · intro j l hjl
        exact (hf.atTime r hr).ortho (Sum.inl j) (Sum.inl l)
          (fun h => hjl (Sum.inl.inj h))
    · intro r q hrq hq j l
      exact hf.past r q hrq hq (Sum.inl j) (Sum.inl l)
  have hr (r : ℕ) : (fun j : I => networkRows (addListener S k) u e r (Sum.inl j)) =
      networkRows S u f r := by
    induction r with
    | zero => rfl
    | succ r ih =>
        funext j
        have hlist : addListener S k r (Sum.inl j) = (S r j).image Sum.inl := rfl
        change networkRows (addListener S k) u e (r + 1) (Sum.inl j) =
          networkRows S u f (r + 1) j
        rw [networkRows, networkRows]
        change poolRows u (networkRows (addListener S k) u e r)
            (addListener S k r (Sum.inl j)) + f (r + 1) j =
          poolRows u (networkRows S u f r) (S r j) + f (r + 1) j
        rw [hlist, poolRows_image_eq, ih]
  rw [hf.rowCount_eq (addListener S k) (le_refl t), hg.rowCount_eq S (le_refl t)]
  exact congrArg energy (congrFun (hr t) i)

/-- One period of delay does not reduce an eventual uniform lower rate
in the limit. The added position receives its own fresh signal as well. -/
theorem addListener_lower (S : Schedule I) (k : I) {N : ℕ} {c : ℝ}
    (hc : ∀ t ≥ N, ∀ j, c ≤ rowRate S j t) (i : I ⊕ Fin 1) :
    c ≤ liminf (rowRate (addListener S k) i) atTop := by
  cases i with
  | inl j =>
      apply le_liminf_from_tail _ (rowRate_le_card (addListener S k) (Sum.inl j))
      refine (eventually_ge_atTop N).mono ?_
      intro t ht
      rw [rowRate, addListener_count]
      exact hc t ht j
  | inr j =>
      by_contra hn
      obtain ⟨d, hd, hdc⟩ := exists_between (lt_of_not_ge hn)
      obtain ⟨B, hB⟩ := exists_nat_gt ((d - 1) / (c - d))
      apply not_le_of_gt hd
      apply le_liminf_from_tail _ (rowRate_le_card (addListener S k) (Sum.inr j))
      refine (eventually_ge_atTop (N + B + 1)).mono ?_
      intro t ht
      cases t with
      | zero => omega
      | succ t =>
          have hb : (B : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (by omega)
          have hprod := (div_lt_iff₀ (sub_pos.mpr hdc)).mp (hB.trans_le hb)
          have he : Sum.inl k ∈ addListener S k t (Sum.inr j) :=
            Finset.mem_singleton_self _
          have hnext := count_edge (addListener S k) t he
          rw [addListener_count] at hnext
          have hbase : c * ((t : ℝ) + 1) ≤ rowCount S t k :=
            (le_div_iff₀ (generation_pos t)).mp (hc t (by omega) k)
          unfold rowRate
          apply (le_div_iff₀ (generation_pos (t + 1))).mpr
          rw [Nat.cast_succ]
          linarith only [hprod, hnext, hbase, hdc]

/-- Under the stricter interpretation, the observation matrix can be
asymmetric at every transition, with the same asymptotic guarantee. -/
theorem economic_299 :
    ∃ S : Schedule ((Fin 149 ⊕ Fin 149) ⊕ Fin 1),
      (∀ P : Parameters, BayesianSchedule P S) ∧
      (∀ t : ℕ, AsymmetricAt S t) ∧
      ∀ i, 200005 / 100000 ≤ liminf (rowRate S i) atTop := by
  obtain ⟨S, _, _, hr, _, _, _⟩ := economic_298
  let k : Fin 149 ⊕ Fin 149 := Sum.inl 0
  exact ⟨addListener S k, fun P => every_schedule_bayesian P _,
    addListener_directed S k, addListener_lower S k (N := 1) hr⟩

end Listener

section RateInterpretations

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The numerical lower rate of the cohort minimum equals the smallest
of the individual lower rates, including when the minimizing position moves. -/
theorem minimum_liminf_eq (S : Schedule I) :
    ∃ i, liminf (rowRate S i) atTop = liminf (minimumRate S) atTop ∧
      ∀ j, liminf (rowRate S i) atTop ≤ liminf (rowRate S j) atTop := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset I)
    (fun j => liminf (rowRate S j) atTop) Finset.univ_nonempty
  have hm (j : I) : liminf (rowRate S i) atTop ≤ liminf (rowRate S j) atTop :=
    hi j (Finset.mem_univ j)
  have hu (t : ℕ) : minimumRate S t ≤ (Fintype.card I : ℝ) :=
    rowRate_le_card S (minPos S t) t
  have h0 : 0 ≤ liminf (minimumRate S) atTop := by
    apply le_liminf_from_tail _ hu
    exact Eventually.of_forall (fun t => rowRate_nonneg S (minPos S t) t)
  have hi0 : 0 ≤ liminf (rowRate S i) atTop :=
    le_liminf_from_tail _ (rowRate_le_card S i) (Eventually.of_forall (rowRate_nonneg S i))
  refine ⟨i, le_antisymm ?_ ?_, hm⟩
  · by_contra hn
    obtain ⟨c, hc, hci⟩ := exists_between (lt_of_not_ge hn)
    have he : ∀ᶠ t in atTop, ∀ j, c ≤ rowRate S j t := by
      apply eventually_all.mpr
      intro j
      exact tail_from_lt_liminf _ (h0.trans hc.le) (hci.trans_le (hm j))
    have htail : ∀ᶠ t in atTop, c ≤ minimumRate S t :=
      he.mono (fun t ht => ht (minPos S t))
    exact (not_le_of_gt hc) (le_liminf_from_tail _ hu htail)
  · apply liminf_le_from_tails _ hi0
    intro c he
    exact le_liminf_from_tail _ (rowRate_le_card S i)
      (he.mono (fun t ht => ht.trans (minimumRate_le S t i)))

/-- A recurring phase obstruction also bounds the lower rate of the
corresponding position along the entire sequence of dates. -/
theorem periodic_lower_obstruction (S : Schedule I) (b : ℕ) (hp : PeriodicLists S b) :
    ∃ i, liminf (rowRate S i) atTop ≤ benchmark (Fintype.card I) := by
  obtain ⟨r, _, i, hi⟩ := periodic_upper S b hp
  refine ⟨i, ?_⟩
  by_contra hn
  obtain ⟨x, hx, hxl⟩ := exists_between (lt_of_not_ge hn)
  obtain ⟨y, hy, hyx⟩ := exists_between hx
  have hx0 : 0 ≤ x := (zero_le_one.trans (benchmark_ge_one I)).trans hx.le
  obtain ⟨M, hM⟩ := eventually_atTop.1 (tail_from_lt_liminf (rowRate S i) hx0 hxl)
  obtain ⟨N, hN⟩ := hi y hy
  have hm : M ≤ r + b * (M + N) := by
    have hh := Nat.mul_le_mul_right (M + N) (show 1 ≤ b from hp.1)
    rw [Nat.one_mul] at hh
    omega
  exact (not_le_of_gt hyx) ((hM _ hm).trans (hN (M + N) (by omega)))

end RateInterpretations

/-- The larger numerical example can also use a genuinely directed
matching at each transition inside a block. -/
theorem directed_600 :
    ∃ S : Schedule (Fin 300 ⊕ Fin 300),
      (∀ P : Parameters, BayesianSchedule P S) ∧
      (∀ N : ℕ, ∃ t ≥ N, AsymmetricAt S t) ∧
      ∀ t : ℕ, 0 < t → ∀ i, 9 / 4 ≤ rowRate S i t := by
  let σ : Equiv.Perm (Fin 300) :=
    (Equiv.swap (0 : Fin 300) 1).trans (Equiv.swap 1 2)
  have hσ : σ (σ 0) ≠ 0 := by unfold σ; decide
  refine ⟨(twoTeams 300 σ).lists, fun P => every_schedule_bayesian P _,
    ?_, (geometric_600 σ).2⟩
  intro N
  by_cases h : ResetDate (N + 1)
  · exact ⟨N + 1 + 1, by omega, asymmetric_matching σ 0 hσ
      (h.interior (j := 1) (by decide) (by omega))⟩
  · exact ⟨N + 1, by omega, asymmetric_matching σ 0 hσ h⟩

end FE152

open FE152 Filter
open scoped Topology

/-- FE-152, motivated by Aggregative Efficiency of Bayesian Learning in
Networks, page 15. Generation one has index zero. All rates divide by the
number of economic generations. The economic identification applies to
arbitrary optimal profiles and every admissible prior and signal noise.
The positive conclusions use lower asymptotic rates. The ordinary-limit
obstruction requires convergence at every recurring position. -/
theorem resolution :
    (Fintype.card (Fin 149 ⊕ Fin 149) = 298 ∧
      Fintype.card (Fin 300 ⊕ Fin 300) = 600 ∧
      Fintype.card ((Fin 149 ⊕ Fin 149) ⊕ Fin 1) = 299) ∧
    (∃ S : Schedule (Fin 149 ⊕ Fin 149),
      (∀ P : Parameters, BayesianSchedule P S) ∧
      (∀ N : ℕ, ∃ t ≥ N, AsymmetricAt S t) ∧
      (∀ t : ℕ, 0 < t → ∀ i, 200005 / 100000 ≤ rowRate S i t) ∧
      (∀ i, 2 < liminf (rowRate S i) atTop) ∧
      2 < liminf (minimumRate S) atTop ∧
      ¬ ∃ l : (Fin 149 ⊕ Fin 149) → ℝ,
        ∀ i, Tendsto (rowRate S i) atTop (𝓝 (l i))) ∧
    (∃ S : Schedule (Fin 300 ⊕ Fin 300),
      (∀ P : Parameters, BayesianSchedule P S) ∧
      (∀ N : ℕ, ∃ t ≥ N, AsymmetricAt S t) ∧
      ∀ t : ℕ, 0 < t → ∀ i, 9 / 4 ≤ rowRate S i t) ∧
    (∃ S : Schedule ((Fin 149 ⊕ Fin 149) ⊕ Fin 1),
      (∀ P : Parameters, BayesianSchedule P S) ∧
      (∀ t : ℕ, AsymmetricAt S t) ∧
      ∀ i, 200005 / 100000 ≤ liminf (rowRate S i) atTop) ∧
    (∀ target : ℝ, ∃ h : ℕ, ∀ K : ℕ, 2^h * 5 ≤ K → ∃ S : Schedule (Fin K),
      (∀ P : Parameters, BayesianSchedule P S) ∧
      (∀ t i, (S t i).card = 2) ∧
      (∀ N : ℕ, ∃ t ≥ N, AsymmetricAt S t) ∧
      (∃ N : ℕ, ∀ t ≥ N, ∀ i, target + 1 ≤ rowRate S i t) ∧
      ∀ i, target < liminf (rowRate S i) atTop) ∧
    (∀ (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (S : Schedule I),
      (∀ P : Parameters, EconomicLaws P S) ∧
      benchmark (Fintype.card I) < 2 ∧
      (∃ i, liminf (rowRate S i) atTop = liminf (minimumRate S) atTop ∧
        ∀ j, liminf (rowRate S i) atTop ≤ liminf (rowRate S j) atTop) ∧
      ((∀ i, 2 < liminf (rowRate S i) atTop) ↔ 2 < liminf (minimumRate S) atTop) ∧
      (FixedLists S → ∃ i, limsup (rowRate S i) atTop ≤ benchmark (Fintype.card I)) ∧
      (∀ b : ℕ, PeriodicLists S b → ∃ r < b, ∃ i,
        limsup (fun n : ℕ => rowRate S i (r + b * n)) atTop ≤ benchmark (Fintype.card I)) ∧
      (∀ b : ℕ, PeriodicLists S b → ∃ i,
        liminf (rowRate S i) atTop ≤ benchmark (Fintype.card I)) ∧
      (∀ l : I → ℝ, (∀ i, Tendsto (rowRate S i) atTop (𝓝 (l i))) →
        ∃ i, (∀ j, l i ≤ l j) ∧ l i ≤ benchmark (Fintype.card I)) ∧
      (∀ b : ℕ, 0 < b →
        liminf (fun t => (minCount S (t + b) - minCount S t) / (b : ℝ)) atTop ≤
          benchmark (Fintype.card I)) ∧
      (∀ b : ℕ, 0 < b → ∀ c : ℝ, benchmark (Fintype.card I) < c →
        ∀ N : ℕ, ∃ t ≥ N, (minCount S (t + b) - minCount S t) / (b : ℝ) < c) ∧
      (∀ t i, rowCount S t i ≤ 1 + (t : ℝ) * (Fintype.card I : ℝ)) ∧
      ((∀ t i, (S t i).card ≤ 1) → ∀ t i, rowCount S t i ≤ (t : ℝ) + 1) ∧
      (Fintype.card I ≤ 2 → ∀ i t, rowRate S i t ≤ 2)) ∧
    (∀ (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I],
      FixedLists (fullSchedule I) ∧ ∀ i,
        Tendsto (rowRate (fullSchedule I) i) atTop (𝓝 (benchmark (Fintype.card I)))) := by
  refine ⟨?_, economic_298, directed_600, economic_299, economic_two_observations, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> norm_num [Fintype.card_sum]
  · intro I hfin hdec hne S
    have hK : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hβ : benchmark (Fintype.card I) < 2 :=
      sub_lt_self _ (one_div_pos.mpr hK)
    exact ⟨fun P => economic_laws P S, hβ, minimum_liminf_eq S,
      every_position_iff_minimum S, fixed_lists_limsup S, periodic_lists_limsup S,
      periodic_lower_obstruction S, convergent_position_bound S,
      fixed_window_liminf S, fixed_window_frequent S, rowCount_bound S,
      at_most_one_bound S, small_cohort_bound S⟩
  · intro I hfin hdec hne
    exact ⟨fullSchedule_fixed I, fullSchedule_sharp I⟩

#print axioms resolution

