
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
FE-207. Sum basic equilibrium under unrestricted single-edge swaps.
The diameter question is attributed to Alon, Demaine, Hajiaghayi and
Leighton (2013), page 3.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace FE207

open scoped Classical

noncomputable section

/-- A simple undirected graph, represented by a symmetric irreflexive
    adjacency relation. Edges have unit length in `Walk` below. -/
structure SimpleGraph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ ⦃x y : V⦄, Adj x y → Adj y x
  loopless : ∀ x : V, ¬ Adj x x

variable {V : Type*}

/-- A walk of exactly the indicated number of unit edges. -/
inductive Walk (R : V → V → Prop) : V → V → ℕ → Prop where
  | nil (x : V) : Walk R x x 0
  | cons {x y z : V} {m : ℕ} (e : R x y) (p : Walk R y z m) :
      Walk R x z (m + 1)

abbrev Reach (R : V → V → Prop) (x y : V) : Prop :=
  ∃ m, Walk R x y m

/-- The natural-valued minimum is used for reachable pairs. The extended
    distance below handles the unreachable case. -/
def hops (R : V → V → Prop) (x y : V) : ℕ :=
  if h : Reach R x y then Nat.find h else 0

variable {R : V → V → Prop} {x y t : V} {m : ℕ}

theorem walk_hops (h : Reach R x y) : Walk R x y (hops R x y) := by
  rw [hops, dite_eq_left h]
  exact Nat.find_spec h

theorem hops_le (p : Walk R x y m) : hops R x y ≤ m := by
  have h : Reach R x y := ⟨m, p⟩
  rw [hops, dite_eq_left h]
  exact Nat.find_min' h p

def distance (R : V → V → Prop) (x y : V) : WithTop ℕ :=
  if Reach R x y then ↑(hops R x y) else ⊤

def cost [Fintype V] (R : V → V → Prop) (x : V) : WithTop ℕ :=
  ∑ t : V, distance R x t

def Connected (G : SimpleGraph V) : Prop :=
  ∀ x y, Reach G.Adj x y

/-- Both orientations of the unordered edge are included. -/
def edge (a b x y : V) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def cut (G : SimpleGraph V) (u v x y : V) : Prop :=
  G.Adj x y ∧ ¬edge u v x y

/-- The relation used to evaluate the entire simultaneous swap. -/
def swapped (G : SimpleGraph V) (u v w x y : V) : Prop :=
  cut G u v x y ∨ edge u w x y

def Legal (G : SimpleGraph V) (u v w : V) : Prop :=
  G.Adj u v ∧ w ≠ u ∧ ¬G.Adj u w

def Equilibrium [Fintype V] (G : SimpleGraph V) : Prop :=
  Connected G ∧ ∀ u v w, Legal G u v w →
    cost G.Adj u ≤ cost (swapped G u v w) u

/-- The pairwise formulation of the proposed diameter bound. -/
def PolylogDiameter : Prop :=
  ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      2 ≤ Fintype.card V → Equilibrium G →
      ∀ x y : V, (hops G.Adj x y : ℝ) ≤
        A * (Real.log (Fintype.card V : ℝ)) ^ C

variable {G : SimpleGraph V} {u v w : V}

theorem walk_of_cut (p : Walk (cut G u v) x t m) :
    Walk G.Adj x t m := by
  induction p with
  | nil => exact Walk.nil _
  | cons e _ ih => exact Walk.cons e.1 ih

/-- Splitting at the last use of the new edge works even for walks with
    repeated vertices or repeated traversals of the new edge. -/
theorem split_swapped_walk (p : Walk (swapped G u v w) x t m) :
    Walk (cut G u v) x t m ∨
    (∃ k, k < m ∧ Walk (cut G u v) u t k) ∨
    (∃ k, k < m ∧ Walk (cut G u v) w t k) := by
  induction p with
  | nil => exact Or.inl (Walk.nil _)
  | cons e _ ih =>
    rcases ih with hp | ⟨k, hk, hq⟩ | ⟨k, hk, hq⟩
    · rcases e with he | ⟨_, he⟩ | ⟨_, he⟩
      · exact Or.inl (Walk.cons he hp)
      · rw [he] at hp
        exact Or.inr (Or.inr ⟨_, Nat.lt_succ_self _, hp⟩)
      · rw [he] at hp
        exact Or.inr (Or.inl ⟨_, Nat.lt_succ_self _, hp⟩)
    · exact Or.inr (Or.inl ⟨k, Nat.lt_succ_of_le hk.le, hq⟩)
    · exact Or.inr (Or.inr ⟨k, Nat.lt_succ_of_le hk.le, hq⟩)

/-- A walk from the swapping endpoint either admits an equally short
    walk avoiding the deleted edge, or costs at least one plus the old
    distance from the proposed new neighbor. -/
theorem swapped_walk_bound (p : Walk (swapped G u v w) u t m) :
    (∃ k, k ≤ m ∧ Walk (cut G u v) u t k) ∨
    hops G.Adj w t + 1 ≤ m := by
  rcases split_swapped_walk p with hp | ⟨k, hk, hq⟩ | ⟨k, hk, hq⟩
  · exact Or.inl ⟨m, le_rfl, hp⟩
  · exact Or.inl ⟨k, hk.le, hq⟩
  · right
    have h := hops_le (walk_of_cut hq)
    omega

variable {D B E L : ℕ}

/-- A target outside the two consecutive distance levels. -/
def OffBand (G : SimpleGraph V) (D : ℕ) (x t : V) : Prop :=
  hops G.Adj x t + 1 < D ∨ D < hops G.Adj x t

/-- A target at distance D for which deleting the edge blocks every
    shortest walk and the replacement endpoint is at least D away. -/
def Witness (G : SimpleGraph V) (D : ℕ) (u v w t : V) : Prop :=
  hops G.Adj u t = D ∧ D ≤ hops G.Adj w t ∧
    ¬Walk (cut G u v) u t D

/-- The proposed first-edge property supplies the deletion condition. -/
theorem blocks_of_first_edge (hD : 0 < D)
    (hfirst : ∀ y m, G.Adj u y → Walk G.Adj y t m → m + 1 = D → y = v) :
    ¬Walk (cut G u v) u t D := by
  intro p
  cases p with
  | nil => omega
  | cons e q =>
    exact e.2 (Or.inl ⟨rfl, hfirst _ _ e.1 (walk_of_cut q) rfl⟩)

theorem witness_loss (h : Witness G D u v w t)
    (p : Walk (swapped G u v w) u t m) :
    hops G.Adj u t + 1 ≤ m := by
  rcases h with ⟨hu, hw, hcut⟩
  rcases swapped_walk_bound p with ⟨k, hk, hq⟩ | hw'
  · have hmin := hops_le (walk_of_cut hq)
    have hne : k ≠ D := by
      intro he
      subst k
      exact hcut hq
    omega
  · omega

theorem no_saving_in_band (hu : ¬OffBand G D u t)
    (hw : ¬OffBand G D w t) (p : Walk (swapped G u v w) u t m) :
    hops G.Adj u t ≤ m := by
  unfold OffBand at hu hw
  rcases swapped_walk_bound p with ⟨k, hk, hq⟩ | hw'
  · exact (hops_le (walk_of_cut hq)).trans hk
  · omega

/-- Charge at most B for each exceptional distance, and credit one for
    each witness. This pointwise comparison permits overlapping sets. -/
theorem pointwise_comparison (hB : hops G.Adj u t ≤ B)
    (p : Walk (swapped G u v w) u t m) :
    hops G.Adj u t + (if Witness G D u v w t then 1 else 0) ≤
      m + (if OffBand G D u t then B else 0) +
        (if OffBand G D w t then B else 0) := by
  by_cases h : Witness G D u v w t
  · rw [ite_eq_left h]
    have hl := witness_loss h p
    omega
  · rw [ite_eq_right h]
    by_cases hu : OffBand G D u t
    · rw [ite_eq_left hu]
      omega
    · by_cases hw : OffBand G D w t
      · rw [ite_eq_left hw]
        omega
      · have hn := no_saving_in_band hu hw p
        rw [ite_eq_right hu, ite_eq_right hw]
        omega

variable [Fintype V]

def tally (P : V → Prop) : ℕ :=
  (Finset.univ.filter P).card

/-- Keep the decision procedure used by the counting function fixed
    when applying membership lemmas to concrete predicates. -/
def counted (P : V → Prop) : Finset V := Finset.univ.filter P

theorem tally_counted (P : V → Prop) : tally P = (counted P).card := rfl

/-- Counting is independent of the chosen enumeration of a finite type. -/
theorem tally_change_instance {α : Type*} {f g : Fintype α} {P : α → Prop}
    {m : ℕ} (h : m ≤ @tally α f P) : m ≤ @tally α g P := by
  have he : f = g := Subsingleton.elim _ _
  subst g
  exact h

theorem mem_counted {P : V → Prop} {a : V} : a ∈ counted P ↔ P a := by
  simp [counted]

theorem sum_test (P : V → Prop) (c : ℕ) :
    (∑ t : V, if P t then c else 0) = tally P * c := by
  rw [← Finset.sum_filter]
  simp [tally, Finset.sum_const]

theorem cost_of_reachable (h : ∀ t, Reach R x t) :
    cost R x = ↑(∑ t : V, hops R x t) := by
  have hd (t : V) : distance R x t = ↑(hops R x t) := by
    rw [distance, ite_eq_left (h t)]
  unfold cost
  simp only [hd]
  generalize (Finset.univ : Finset V) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih] <;> rfl

theorem cost_of_unreachable (h : ¬Reach R x t) : cost R x = ⊤ := by
  have hd : distance R x t = ⊤ := by rw [distance, ite_eq_right h]
  unfold cost
  rw [← Finset.add_sum_erase Finset.univ (distance R x) (Finset.mem_univ t), hd]
    <;> simp

/-- The deterministic counting criterion for one deviation, including
    all deviations that disconnect the swapping vertex from a target. -/
theorem no_gain_of_counts (hc : Connected G)
    (hB : ∀ t, hops G.Adj u t ≤ B)
    (hbudget : tally (OffBand G D u) * B + tally (OffBand G D w) * B ≤
      tally (Witness G D u v w)) :
    cost G.Adj u ≤ cost (swapped G u v w) u := by
  by_cases ha : ∀ t, Reach (swapped G u v w) u t
  · have hs := Finset.sum_le_sum (s := (Finset.univ : Finset V))
      (fun t _ => pointwise_comparison (D := D) (hB t) (walk_hops (ha t)))
    simp only [Finset.sum_add_distrib, sum_test, Nat.mul_one] at hs
    have hnat : (∑ t : V, hops G.Adj u t) ≤
        ∑ t : V, hops (swapped G u v w) u t := by
      omega
    rw [cost_of_reachable (hc u), cost_of_reachable ha]
    apply WithTop.coe_le_coe.mpr
    simpa using hnat
  · obtain ⟨t, ht⟩ := not_forall.mp ha
    rw [cost_of_unreachable ht]
    exact le_top

/-- Finite, uniform numerical hypotheses sufficient for equilibrium.
    The graph construction must establish these for every legal swap. -/
structure Certificate (G : SimpleGraph V) (D B E L : ℕ) : Prop where
  cap : ∀ x t, hops G.Adj x t ≤ B
  exceptional : ∀ x, tally (OffBand G D x) ≤ E
  many : ∀ u v w, Legal G u v w → L ≤ tally (Witness G D u v w)
  dominates : E * B + E * B ≤ L

theorem equilibrium_of_certificate (hc : Connected G)
    (h : Certificate G D B E L) : Equilibrium G := by
  refine ⟨hc, ?_⟩
  intro u v w hs
  apply no_gain_of_counts (D := D) (B := B) hc (h.cap u)
  exact (Nat.add_le_add (Nat.mul_le_mul_right B (h.exceptional u))
    (Nat.mul_le_mul_right B (h.exceptional w))).trans
      (h.dominates.trans (h.many u v w hs))

theorem far_pair_of_certificate (h : Certificate G D B E L)
    (hL : 0 < L) (hs : Legal G u v w) :
    ∃ t : V, hops G.Adj u t = D := by
  have hp := lt_of_lt_of_le hL (h.many u v w hs)
  unfold tally at hp
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hp
  exact ⟨t, (Finset.mem_filter.mp ht).2.1⟩

end

end FE207



namespace FE207

open scoped Classical

noncomputable section

/-! Integer versions of the counting estimates. The scale Q can be
    rounded up. The constants a, b and c bound the diameter, the
    exceptional fraction and the reciprocal witness fraction. -/

structure ScaledCounts {V : Type*} [Fintype V] (G : SimpleGraph V)
    (D k q Q a b c : ℕ) : Prop where
  connected : Connected G
  depth : 3 ≤ D
  q_pos : 0 < q
  Q_pos : 0 < Q
  c_pos : 0 < c
  sparse : b * Q ^ 2 < k
  budget : 2 * a * b * c * Q ^ 4 ≤ q
  cap : ∀ x t, hops G.Adj x t ≤ a * Q
  exceptional : ∀ x, tally (OffBand G D x) * k ≤
    b * Q ^ 2 * Fintype.card V
  many : ∀ u v w, Legal G u v w → q * Fintype.card V ≤
    c * Q * k * tally (Witness G D u v w)

section Counts

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable {D k q Q a b c : ℕ}

/-- A legal deviation exists because the band includes a target
    at distance at least two from any chosen source. -/
theorem ScaledCounts.legal (h : ScaledCounts G D k q Q a b c)
    (hn : 0 < Fintype.card V) : ∃ u v w, Legal G u v w := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hn
  obtain ⟨w, hw⟩ : ∃ w, ¬ OffBand G D u w := by
    by_contra hh
    have hall : ∀ t, OffBand G D u t := by
      intro t
      by_contra ht
      exact hh ⟨t, ht⟩
    have htally : tally (OffBand G D u) = Fintype.card V := by
      simp [tally, hall]
    have hu := h.exceptional u
    rw [htally, Nat.mul_comm (Fintype.card V) k] at hu
    exact (not_lt_of_ge hu) (Nat.mul_lt_mul_of_pos_right h.sparse hn)
  have hd : 2 ≤ hops G.Adj u w := by
    have hdepth := h.depth
    unfold OffBand at hw
    omega
  have hne : w ≠ u := by
    intro he
    subst w
    have hz := hops_le (Walk.nil (R := G.Adj) u)
    omega
  have hnon : ¬G.Adj u w := by
    intro e
    have ho := hops_le (Walk.cons e (Walk.nil w))
    omega
  obtain ⟨m, p⟩ := h.connected u w
  cases p with
  | nil => exact (hne rfl).elim
  | cons e _ => exact ⟨_, _, _, e, hne, hnon⟩

/-- Clear the denominators in the two uniform counting estimates.
    Rounding the exceptional count down preserves its upper bound. -/
theorem ScaledCounts.certificate (h : ScaledCounts G D k q Q a b c)
    (hn : 0 < Fintype.card V) :
    ∃ E L : ℕ, 0 < L ∧ Certificate G D (a * Q) E L := by
  let E := b * Q ^ 2 * Fintype.card V / k
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) h.sparse
  have hE : E * k ≤ b * Q ^ 2 * Fintype.card V :=
    Nat.div_mul_le_self _ _
  refine ⟨E, max 1 (E * (a * Q) + E * (a * Q)), ?_, ?_⟩
  · exact le_max_left (1 : ℕ) _
  refine ⟨h.cap, ?_, ?_, le_max_right _ _⟩
  · intro x
    exact (Nat.le_div_iff_mul_le hk).mpr (h.exceptional x)
  intro u v w hs
  have hw := h.many u v w hs
  apply max_le
  · by_contra hzero
    have hz : tally (Witness G D u v w) = 0 := by omega
    rw [hz, Nat.mul_zero] at hw
    exact (not_lt_of_ge hw) (Nat.mul_pos h.q_pos hn)
  · have hfactor := Nat.mul_pos (Nat.mul_pos h.c_pos h.Q_pos) hk
    apply Nat.le_of_mul_le_mul_left _ hfactor
    calc
      c * Q * k * (E * (a * Q) + E * (a * Q)) =
          2 * a * c * Q ^ 2 * (E * k) := by ring
      _ ≤ 2 * a * c * Q ^ 2 * (b * Q ^ 2 * Fintype.card V) :=
        Nat.mul_le_mul_left _ hE
      _ = 2 * a * b * c * Q ^ 4 * Fintype.card V := by ring
      _ ≤ q * Fintype.card V := Nat.mul_le_mul_right _ h.budget
      _ ≤ _ := hw

theorem ScaledCounts.equilibrium_and_distance
    (h : ScaledCounts G D k q Q a b c) (hn : 0 < Fintype.card V) :
    Equilibrium G ∧ ∃ x t : V, hops G.Adj x t = D := by
  obtain ⟨E, L, hL, cert⟩ := h.certificate hn
  obtain ⟨u, v, w, hs⟩ := h.legal hn
  exact ⟨equilibrium_of_certificate h.connected cert,
    u, far_pair_of_certificate cert hL hs⟩

end Counts

/-- The proposed lower bound eventually exceeds every fixed positive
    real power of the natural logarithm, including its prefactor. -/
theorem growth_gap {A C γ : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hγ : 0 < γ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      A * (Real.log (n : ℝ)) ^ C <
        Real.exp (γ * Real.sqrt (Real.log (n : ℝ))) := by
  let T := max 1 ((A + 4 * C) / γ)
  have hT : 1 ≤ T := le_max_left _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (T ^ 4))
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro n hn
  have hn' : N ≤ n := (le_max_right 2 N).trans hn
  have hnexp : Real.exp (T ^ 4) < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr hn')
  have hnpos : 0 < (n : ℝ) := (Real.exp_pos _).trans hnexp
  have hlog : T ^ 4 < Real.log (n : ℝ) := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log hnpos]
    exact hnexp
  have hy : 0 < Real.log (n : ℝ) :=
    lt_of_le_of_lt (pow_nonneg (zero_le_one.trans hT) 4) hlog
  let r := Real.sqrt (Real.sqrt (Real.log (n : ℝ)))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = Real.sqrt (Real.log (n : ℝ)) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = Real.log (n : ℝ) := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = _ := by rw [hrsq, Real.sq_sqrt hy.le]
  have hTr : T < r := by
    by_contra h
    have hle := pow_le_pow_left₀ hr0 (le_of_not_gt h) 4
    rw [hr4] at hle
    exact (not_lt_of_ge hle) hlog
  have h1 : 1 ≤ r := hT.trans hTr.le
  have hr : 0 < r := zero_lt_one.trans_le h1
  have hcoef : A + 4 * C < γ * r := by
    rw [mul_comm γ r]
    exact (div_lt_iff₀ hγ).mp
      (lt_of_le_of_lt (le_max_right 1 ((A + 4 * C) / γ)) hTr)
  have hlr : Real.log r ≤ r :=
    (Real.log_le_sub_one_of_pos hr).trans (sub_le_self _ zero_le_one)
  have hll : Real.log (Real.log (n : ℝ)) ≤ 4 * r := by
    calc
      _ = (4 : ℝ) * Real.log r := by
        rw [← hr4]
        norm_num [Real.log_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlr (by norm_num)
  have hla : Real.log A ≤ A * r := by
    calc
      _ ≤ A - 1 := Real.log_le_sub_one_of_pos hA
      _ ≤ A := sub_le_self _ zero_le_one
      _ ≤ _ := le_mul_of_one_le_right hA.le h1
  have hp := Real.rpow_pos_of_pos hy C
  rw [← Real.exp_log (mul_pos hA hp), Real.exp_lt_exp,
    Real.log_mul hA.ne' hp.ne', Real.log_rpow hy]
  calc
    _ ≤ A * r + C * (4 * r) :=
      add_le_add hla (mul_le_mul_of_nonneg_left hll hC.le)
    _ = (A + 4 * C) * r := by ring
    _ < γ * r * r := mul_lt_mul_of_pos_right hcoef hr
    _ = γ * Real.sqrt (Real.log (n : ℝ)) := by
      rw [mul_assoc, ← pow_two, hrsq]

/-- The remaining construction goal is explicit in the hypothesis.
    This reduction does not assert existence of the required graphs. -/
theorem refute_of_scaled_family {γ : ℝ} (hγ : 0 < γ)
    (family : ∀ N : ℕ, ∃ (W : Type) (f : Fintype W) (H : SimpleGraph W)
        (d k q Q a b c : ℕ),
        N ≤ @Fintype.card W f ∧ @ScaledCounts W f H d k q Q a b c ∧
        Real.exp (γ * Real.sqrt (Real.log ((@Fintype.card W f : ℕ) : ℝ))) ≤
          (d : ℝ)) :
    ¬PolylogDiameter := by
  rintro ⟨A, C, hA, hC, hpoly⟩
  obtain ⟨N, hN, hgap⟩ := growth_gap hA hC hγ
  obtain ⟨W, f, H, d, k, q, Q, a, b, c, hn, hs, hd⟩ := family N
  letI : Fintype W := f
  have hn2 : 2 ≤ Fintype.card W := hN.trans hn
  have hnpos : 0 < Fintype.card W := by omega
  obtain ⟨heq, x, t, hxt⟩ := hs.equilibrium_and_distance hnpos
  have hub := hpoly W H hn2 heq x t
  rw [hxt] at hub
  exact (not_lt_of_ge (hd.trans hub)) (hgap _ hn)

/-! The finite-field part of the base construction. The incidence
    equation works over an arbitrary field. Finiteness is needed later
    for the fiber counts and the sampling argument. -/

namespace Base

variable {K : Type*} [Field K]

def Incident (x y : K × K) : Prop := x.2 + y.2 = x.1 * y.1

theorem Incident.flip {x y : K × K} (h : Incident x y) : Incident y x := by
  unfold Incident at h ⊢
  rw [add_comm, mul_comm]
  exact h

/-- A point has at most one incident point in a given fiber. -/
theorem eq_of_fiber {x y z : K × K} (hf : x.1 = y.1)
    (hx : Incident x z) (hy : Incident y z) : x = y := by
  unfold Incident at hx hy
  have he : x.2 + z.2 = y.2 + z.2 := by rw [hx, hy, hf]
  exact Prod.ext hf (add_right_cancel he)

/-- The incidence equation has a solution in every fiber. -/
theorem incident_in_fiber (x : K × K) (a : K) :
    ∃! y : K × K, y.1 = a ∧ Incident x y := by
  let y : K × K := (a, x.1 * a - x.2)
  have hy : Incident x y := by
    change x.2 + (x.1 * a - x.2) = x.1 * a
    ring
  refine ⟨y, ⟨rfl, hy⟩, ?_⟩
  rintro z ⟨hz, hi⟩
  exact eq_of_fiber hz hi.flip hy.flip

/-- Subtracting the two incidence equations determines the first
    coordinate of a common point. -/
theorem common_exists {x y : K × K} (hf : x.1 ≠ y.1) :
    ∃ z : K × K, Incident x z ∧ Incident y z := by
  let a := (x.2 - y.2) / (x.1 - y.1)
  have he : (x.1 - y.1) * a = x.2 - y.2 := by
    dsimp [a]
    rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hf)]
  refine ⟨(a, x.1 * a - x.2), ?_, ?_⟩
  · change x.2 + (x.1 * a - x.2) = x.1 * a
    ring
  · change y.2 + (x.1 * a - x.2) = y.1 * a
    calc
      _ = y.1 * a + ((x.1 - y.1) * a - (x.2 - y.2)) := by ring
      _ = _ := by rw [he, sub_self, add_zero]

theorem common_unique {x y z w : K × K} (hne : x ≠ y)
    (hxz : Incident x z) (hyz : Incident y z)
    (hxw : Incident x w) (hyw : Incident y w) : z = w := by
  have hdiff : x.1 ≠ y.1 := fun hf => hne (eq_of_fiber hf hxz hyz)
  refine eq_of_fiber ?_ hxz.flip hxw.flip
  apply mul_left_cancel₀ (sub_ne_zero.mpr hdiff)
  unfold Incident at hxz hyz hxw hyw
  rw [sub_mul, sub_mul, ← hxz, ← hyz, ← hxw, ← hyw]
  ring

/-- A layer consists of all field points and one extra vertex for
    each selected fiber. -/
abbrev Layer (S : Set K) := (K × K) ⊕ {a : K // a ∈ S}

def layerAdj {S : Set K} : Layer S → Layer S → Prop
  | .inl x, .inl y => x ≠ y ∧ Incident x y
  | .inl x, .inr a => x.1 = a.val
  | .inr a, .inl x => x.1 = a.val
  | .inr _, .inr _ => False

def layerGraph (S : Set K) : SimpleGraph (Layer S) where
  Adj := layerAdj
  symm := by
    rintro (x | a) (y | b) h
    · change x ≠ y ∧ Incident x y at h
      exact ⟨Ne.symm h.1, h.2.flip⟩
    · exact h
    · exact h
    · exact h
  loopless := by
    rintro (x | a) h
    · change x ≠ x ∧ Incident x x at h
      exact h.1 rfl
    · exact h

/-- The common-neighbor bound holds even when all points are counted,
    so it also bounds the number of common port neighbors. -/
theorem common_point_unique {S : Set K} {x y : Layer S} {p r : K × K}
    (hne : x ≠ y)
    (hxp : layerAdj x (.inl p)) (hyp : layerAdj y (.inl p))
    (hxr : layerAdj x (.inl r)) (hyr : layerAdj y (.inl r)) : p = r := by
  rcases x with x | a <;> rcases y with y | b
  · exact common_unique (fun he => hne (congrArg Sum.inl he))
      hxp.2 hyp.2 hxr.2 hyr.2
  · have hf : p.1 = r.1 := (show p.1 = b.val from hyp).trans
      (show r.1 = b.val from hyr).symm
    exact eq_of_fiber hf (Incident.flip hxp.2) (Incident.flip hxr.2)
  · have hf : p.1 = r.1 := (show p.1 = a.val from hxp).trans
      (show r.1 = a.val from hxr).symm
    exact eq_of_fiber hf (Incident.flip hyp.2) (Incident.flip hyr.2)
  · have he : a.val = b.val := (show p.1 = a.val from hxp).symm.trans
      (show p.1 = b.val from hyp)
    exact (hne (congrArg Sum.inr (Subtype.ext he))).elim

/-- For a port and a distinct nonadjacent point of its layer, exactly
    one intermediate vertex gives a two-edge walk. -/
theorem port_two_step (S : Set K) {x y : K × K} (hx : x.1 ∈ S)
    (hne : x ≠ y) (hno : ¬(layerGraph S).Adj (.inl x) (.inl y)) :
    ∃! z : Layer S, (layerGraph S).Adj (.inl x) z ∧
      (layerGraph S).Adj z (.inl y) := by
  by_cases hf : x.1 = y.1
  · let a : {a : K // a ∈ S} := ⟨x.1, hx⟩
    refine ⟨.inr a, ⟨rfl, hf.symm⟩, ?_⟩
    rintro (p | b) ⟨hp, hq⟩
    · exact (hne (eq_of_fiber hf hp.2 (Incident.flip hq.2))).elim
    · have hb : b = a := Subtype.ext (show x.1 = b.val from hp).symm
      exact congrArg Sum.inr hb
  · obtain ⟨p, hxp, hyp⟩ := common_exists hf
    have hxne : x ≠ p := by
      intro he
      subst p
      exact hno ⟨hne, hyp.flip⟩
    have hyne : p ≠ y := by
      intro he
      subst p
      exact hno ⟨hne, hxp⟩
    refine ⟨.inl p, ⟨⟨hxne, hxp⟩, ⟨hyne, hyp.flip⟩⟩, ?_⟩
    rintro (r | b) ⟨hx', hy'⟩
    · exact congrArg Sum.inl
        (common_unique hne hx'.2 (Incident.flip hy'.2) hxp hyp)
    · exact (hf ((show x.1 = b.val from hx').trans
        (show y.1 = b.val from hy').symm)).elim

end Base

end

end FE207



namespace FE207

open scoped Classical

noncomputable section

section WalkFacts

variable {V W : Type*} {R : V → V → Prop} {G : SimpleGraph V}
variable {x y z : V} {m n : ℕ}

theorem Walk.zero_iff : Walk R x y 0 ↔ x = y := by
  constructor
  · intro p
    cases p
    rfl
  · rintro rfl
    exact Walk.nil _

theorem Walk.one_iff : Walk R x y 1 ↔ R x y := by
  constructor
  · intro p
    cases p with
    | cons e q =>
      cases q
      exact e
  · intro e
    exact Walk.cons e (Walk.nil _)

theorem Walk.two_iff : Walk R x y 2 ↔ ∃ a, R x a ∧ R a y := by
  constructor
  · intro p
    cases p with
    | cons e q => exact ⟨_, e, Walk.one_iff.mp q⟩
  · rintro ⟨a, e, f⟩
    exact Walk.cons e (Walk.one_iff.mpr f)

theorem Walk.join (p : Walk R x y m) (q : Walk R y z n) :
    Walk R x z (m + n) := by
  induction p with
  | nil => simpa only [Nat.zero_add] using q
  | cons e _ ih =>
    rw [Nat.add_right_comm]
    exact Walk.cons e (ih q)

theorem Walk.reversed (p : Walk G.Adj x y m) : Walk G.Adj y x m := by
  induction p with
  | nil => exact Walk.nil _
  | cons e _ ih =>
    exact ih.join (Walk.cons (G.symm e) (Walk.nil _))

theorem hops_lt_one_iff (h : Reach R x y) :
    hops R x y < 1 ↔ x = y := by
  constructor
  · intro hlt
    have p := walk_hops h
    have he : hops R x y = 0 := by omega
    rw [he] at p
    exact Walk.zero_iff.mp p
  · intro he
    have hl := hops_le (R := R) (Walk.zero_iff.mpr he)
    omega

theorem hops_lt_two_iff (h : Reach R x y) :
    hops R x y < 2 ↔ x = y ∨ R x y := by
  constructor
  · intro hlt
    have p := walk_hops h
    rcases (show hops R x y = 0 ∨ hops R x y = 1 by omega) with he | he
    · rw [he] at p
      exact Or.inl (Walk.zero_iff.mp p)
    · rw [he] at p
      exact Or.inr (Walk.one_iff.mp p)
  · rintro (he | e)
    · have hl := hops_le (R := R) (Walk.zero_iff.mpr he)
      omega
    · have hl := hops_le (Walk.one_iff.mpr e)
      omega

/-- Project each edge of a graph along a vertex map. The separation
    condition makes the projected graph loopless. -/
def projectGraph (G : SimpleGraph V) (f : V → W)
    (sep : ∀ a b, G.Adj a b → f a ≠ f b) : SimpleGraph W where
  Adj a b := ∃ x y, f x = a ∧ f y = b ∧ G.Adj x y
  symm := by
    rintro a b ⟨x, y, hx, hy, e⟩
    exact ⟨y, x, hy, hx, G.symm e⟩
  loopless := by
    rintro a ⟨x, y, hx, hy, e⟩
    exact sep x y e (hx.trans hy.symm)

/-- Every actual walk projects with exactly its original length. -/
theorem project_walk (f : V → W)
    (sep : ∀ a b, G.Adj a b → f a ≠ f b)
    (p : Walk G.Adj x y m) :
    Walk (projectGraph G f sep).Adj (f x) (f y) m := by
  induction p with
  | nil => exact Walk.nil _
  | @cons a b c k e _ ih =>
    exact Walk.cons (y := f b) ⟨a, b, rfl, rfl, e⟩ ih

theorem project_connected (f : V → W)
    (sep : ∀ a b, G.Adj a b → f a ≠ f b)
    (hs : Function.Surjective f) (hc : Connected G) :
    Connected (projectGraph G f sep) := by
  intro a b
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  obtain ⟨m, p⟩ := hc x y
  exact ⟨m, project_walk f sep p⟩

end WalkFacts

section CountingFacts

variable {α : Type*}

/-- At most one element of the first set can be missing from the second. -/
theorem card_le_add_one_of_misses (s t : Finset α)
    (h : ∀ i ∈ s, i ∉ t → ∀ j ∈ s, j ∉ t → i = j) :
    s.card ≤ t.card + 1 := by
  by_cases he : ∃ i ∈ s, i ∉ t
  · obtain ⟨i, hi, hni⟩ := he
    have hs : s ⊆ insert i t := by
      intro j hj
      by_cases ht : j ∈ t
      · exact Finset.mem_insert.mpr (Or.inr ht)
      · exact Finset.mem_insert.mpr (Or.inl (h j hj ht i hi hni))
    exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
  · have hs : s ⊆ t := by
      intro i hi
      by_contra ht
      exact he ⟨i, hi, ht⟩
    exact Nat.le_succ_of_le (Finset.card_le_card hs)

/-- A union bound for a cover indexed by the two bits. -/
theorem card_le_bool_cover {s : Finset α} (t : Bool → Finset α) {n : ℕ}
    (hc : ∀ i ∈ s, ∃ b, i ∈ t b)
    (ht : ∀ b, (t b).card ≤ n) : s.card ≤ 2 * n := by
  have hs : s ⊆ t false ∪ t true := by
    intro i hi
    obtain ⟨b, hb⟩ := hc i hi
    cases b with
    | false => exact Finset.mem_union.mpr (Or.inl hb)
    | true => exact Finset.mem_union.mpr (Or.inr hb)
  rw [two_mul]
  exact (Finset.card_le_card hs).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (ht false) (ht true)))

end CountingFacts

namespace Base

variable {K : Type*} [Field K] {S : Set K}

/-- The set of ports within a layer, before assigning their labels. -/
abbrev Label (S : Set K) := ↥S × K

abbrev Vertex (S : Set K) := Bool × Layer S

def coord (p : Label S) : K × K := (p.1.val, p.2)

def port (p : Label S) : Layer S := .inl (coord p)

def node (b : Bool) (p : Label S) : Vertex S := (b, port p)

theorem coord_injective : Function.Injective (coord (S := S)) := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (Subtype.ext h₁) h₂

theorem port_injective : Function.Injective (port (S := S)) := by
  intro p q h
  exact coord_injective (Sum.inl.inj h)

/-- Ordinary vertices comprise the points in unselected fibers and
    the extra vertices attached to selected fibers. -/
def Ordinary : Layer S → Prop
  | .inl x => x.1 ∉ S
  | .inr _ => True

theorem ordinary_iff (x : Layer S) :
    Ordinary x ↔ ∀ p : Label S, x ≠ port p := by
  constructor
  · intro h p he
    subst x
    exact (show (coord p).1 ∉ S from h) p.1.property
  · intro h
    rcases x with x | a
    · intro hx
      exact h (⟨x.1, hx⟩, x.2) rfl
    · exact True.intro

theorem exists_port_of_not_ordinary {x : Layer S} (h : ¬Ordinary x) :
    ∃ p : Label S, x = port p := by
  by_contra hn
  exact h ((ordinary_iff x).mpr (fun p hp => hn ⟨p, hp⟩))

/-- The cross-layer edges prescribed in the candidate construction. -/
def crossAdj : Layer S → Layer S → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x.1 ∉ S
  | .inr _, .inr _ => True
  | _, _ => False

theorem cross_flip {x y : Layer S} (h : crossAdj x y) : crossAdj y x := by
  rcases x with x | a <;> rcases y with y | b
  · change x.1 = y.1 ∧ x.1 ∉ S at h
    exact ⟨h.1.symm, fun hy => h.2 (h.1.symm ▸ hy)⟩
  · exact False.elim h
  · exact False.elim h
  · exact True.intro

theorem cross_ordinary {x y : Layer S} (h : crossAdj x y) : Ordinary x := by
  rcases x with x | a <;> rcases y with y | b
  · exact h.2
  · exact False.elim h
  · exact True.intro
  · exact True.intro

def graph (S : Set K) : SimpleGraph (Vertex S) where
  Adj x y :=
    (x.1 = y.1 ∧ (layerGraph S).Adj x.2 y.2) ∨
    (x.1 ≠ y.1 ∧ crossAdj x.2 y.2)
  symm := by
    rintro x y (⟨hb, e⟩ | ⟨hb, e⟩)
    · exact Or.inl ⟨hb.symm, (layerGraph S).symm e⟩
    · exact Or.inr ⟨Ne.symm hb, cross_flip e⟩
  loopless := by
    rintro x (⟨_, e⟩ | ⟨hb, _⟩)
    · exact (layerGraph S).loopless _ e
    · exact hb rfl

/-- A port has no neighbors in the other layer. -/
theorem adj_node_iff {x : Vertex S} {b : Bool} {p : Label S} :
    (graph S).Adj x (node b p) ↔
      x.1 = b ∧ (layerGraph S).Adj x.2 (port p) := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h
    · exact ((ordinary_iff (port p)).mp
        (cross_ordinary (cross_flip h)) p rfl).elim
  · exact fun h => Or.inl h

/-- The unique two-step route in the layer, now including a source
    that is an extra fiber vertex. -/
theorem layer_via_port {x : Layer S} {p : Label S}
    (hne : x ≠ port p) (hno : ¬(layerGraph S).Adj x (port p)) :
    ∃! z : Layer S, (layerGraph S).Adj x z ∧
      (layerGraph S).Adj z (port p) := by
  rcases x with y | a
  · obtain ⟨z, ⟨hpz, hzy⟩, hu⟩ :=
      port_two_step S (x := coord p) (y := y) p.1.property
        (fun he => hne (congrArg Sum.inl he.symm))
        (fun e => hno ((layerGraph S).symm e))
    refine ⟨z, ⟨(layerGraph S).symm hzy, (layerGraph S).symm hpz⟩, ?_⟩
    rintro r ⟨hyr, hrp⟩
    exact hu r ⟨(layerGraph S).symm hrp, (layerGraph S).symm hyr⟩
  · have hdiff : (coord p).1 ≠ a.val := fun he => hno he
    obtain ⟨r, ⟨hfr, hir⟩, hu⟩ := incident_in_fiber (coord p) a.val
    have hrne : r ≠ coord p := by
      intro he
      subst r
      exact hdiff hfr
    refine ⟨.inl r, ⟨hfr, ⟨hrne, hir.flip⟩⟩, ?_⟩
    rintro (z | b) ⟨hxz, hzp⟩
    · exact congrArg Sum.inl (hu z ⟨hxz, Incident.flip hzp.2⟩)
    · exact False.elim hxz

/-- The unique intermediate vertex in the destination layer for a
    source that is ordinary in the opposite layer. -/
theorem cross_via_port {x : Layer S} (ho : Ordinary x) (p : Label S) :
    ∃! z : Layer S, crossAdj x z ∧ (layerGraph S).Adj z (port p) := by
  rcases x with y | a
  · change y.1 ∉ S at ho
    obtain ⟨r, ⟨hfr, hir⟩, hu⟩ := incident_in_fiber (coord p) y.1
    have hrne : r ≠ coord p := by
      intro he
      subst r
      apply ho
      rw [← hfr]
      exact p.1.property
    refine ⟨.inl r, ⟨⟨hfr.symm, ho⟩, ⟨hrne, hir.flip⟩⟩, ?_⟩
    rintro (z | b) ⟨hxz, hzp⟩
    · exact congrArg Sum.inl (hu z ⟨hxz.1.symm, Incident.flip hzp.2⟩)
    · exact False.elim hxz
  · refine ⟨.inr p.1, ⟨True.intro, rfl⟩, ?_⟩
    rintro (z | b) ⟨hxz, hzp⟩
    · exact False.elim hxz
    · exact congrArg Sum.inr
        (Subtype.ext (show p.1.val = b.val from hzp).symm)

/-- Both possible kinds of two-step routes to an actual port have a
    unique intermediate vertex when no shorter route is available. -/
theorem via_node {x : Vertex S} {b : Bool} {p : Label S}
    (ha : x.1 = b ∨ Ordinary x.2) (hne : x ≠ node b p)
    (hno : ¬(graph S).Adj x (node b p)) :
    ∃! z : Vertex S, (graph S).Adj x z ∧ (graph S).Adj z (node b p) := by
  by_cases hb : x.1 = b
  · have hne' : x.2 ≠ port p := fun he => hne (Prod.ext hb he)
    have hno' : ¬(layerGraph S).Adj x.2 (port p) :=
      fun e => hno (adj_node_iff.mpr ⟨hb, e⟩)
    obtain ⟨z, ⟨hxz, hzp⟩, hu⟩ := layer_via_port hne' hno'
    refine ⟨(b, z), ⟨Or.inl ⟨hb, hxz⟩, Or.inl ⟨rfl, hzp⟩⟩, ?_⟩
    rintro y ⟨hxy, hyp⟩
    obtain ⟨hyb, hy⟩ := adj_node_iff.mp hyp
    refine Prod.ext hyb (hu y.2 ⟨?_, hy⟩)
    rcases hxy with h | h
    · exact h.2
    · exact (h.1 (hb.trans hyb.symm)).elim
  · obtain ⟨z, ⟨hxz, hzp⟩, hu⟩ := cross_via_port (ha.resolve_left hb) p
    refine ⟨(b, z), ⟨Or.inr ⟨hb, hxz⟩, Or.inl ⟨rfl, hzp⟩⟩, ?_⟩
    rintro y ⟨hxy, hyp⟩
    obtain ⟨hyb, hy⟩ := adj_node_iff.mp hyp
    refine Prod.ext hyb (hu y.2 ⟨?_, hy⟩)
    rcases hxy with h | h
    · exact (hb (h.1.trans hyb)).elim
    · exact h.2

/-- Exact accessibility criterion for the base radius. In particular
    opposite-layer ports cannot reach one another in two steps. -/
theorem to_node_two_iff {x : Vertex S} {b : Bool} {p : Label S} :
    (∃ m, m ≤ 2 ∧ Walk (graph S).Adj x (node b p) m) ↔
      x.1 = b ∨ Ordinary x.2 := by
  constructor
  · rintro ⟨m, hm, hw⟩
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl (congrArg Prod.fst (Walk.zero_iff.mp hw))
    · exact Or.inl (adj_node_iff.mp (Walk.one_iff.mp hw)).1
    · obtain ⟨z, hxz, hzp⟩ := Walk.two_iff.mp hw
      have hz := (adj_node_iff.mp hzp).1
      rcases hxz with h | h
      · exact Or.inl (h.1.trans hz)
      · exact Or.inr (cross_ordinary h.2)
  · intro ha
    by_cases he : x = node b p
    · exact ⟨0, by omega, Walk.zero_iff.mpr he⟩
    by_cases e : (graph S).Adj x (node b p)
    · exact ⟨1, by omega, Walk.one_iff.mpr e⟩
    obtain ⟨z, hz, _⟩ := via_node ha he e
    exact ⟨2, le_rfl, Walk.two_iff.mpr ⟨z, hz⟩⟩

theorem opposite_ports {b c : Bool} (hbc : b ≠ c) (p q : Label S)
    {m : ℕ} (hm : m ≤ 2) :
    ¬Walk (graph S).Adj (node b p) (node c q) m := by
  intro hw
  rcases to_node_two_iff.mp ⟨m, hm, hw⟩ with he | ho
  · exact hbc he
  · exact (ordinary_iff (port p)).mp ho p rfl

/-- In the remaining case the two extra fiber vertices give a route
    of length three between the opposite-layer ports. -/
theorem to_node_three (x : Vertex S) (b : Bool) (p : Label S) :
    ∃ m, m ≤ 3 ∧ Walk (graph S).Adj x (node b p) m := by
  by_cases ha : x.1 = b ∨ Ordinary x.2
  · obtain ⟨m, hm, hw⟩ :=
      (to_node_two_iff (x := x) (b := b) (p := p)).mpr ha
    exact ⟨m, by omega, hw⟩
  have hb : x.1 ≠ b := fun he => ha (Or.inl he)
  have ho : ¬Ordinary x.2 := fun h => ha (Or.inr h)
  obtain ⟨q, hq⟩ := exists_port_of_not_ordinary ho
  have e₁ : (graph S).Adj x (x.1, .inr q.1) := by
    refine Or.inl ⟨rfl, ?_⟩
    change (layerGraph S).Adj x.2 (.inr q.1)
    rw [hq]
    rfl
  have e₂ : (graph S).Adj (x.1, .inr q.1) (b, .inr p.1) :=
    Or.inr ⟨hb, True.intro⟩
  have e₃ : (graph S).Adj (b, .inr p.1) (node b p) := Or.inl ⟨rfl, rfl⟩
  exact ⟨3, le_rfl, Walk.cons e₁ (Walk.cons e₂ (Walk.cons e₃ (Walk.nil _)))⟩

/-- A uniform absolute diameter cap for the two-layer base piece. -/
theorem walk_five (hs : S.Nonempty) (x y : Vertex S) :
    ∃ m, m ≤ 5 ∧ Walk (graph S).Adj x y m := by
  obtain ⟨a, ha⟩ := hs
  let p : Label S := (⟨a, ha⟩, 0)
  obtain ⟨m, hm, hx⟩ := (to_node_two_iff (x := x) (b := x.1) (p := p)).mpr
    (Or.inl rfl)
  obtain ⟨n, hn, hy⟩ := to_node_three y x.1 p
  exact ⟨m + n, by omega, hx.join (Walk.reversed (G := graph S) hy)⟩

theorem connected (hs : S.Nonempty) : Connected (graph S) := by
  intro x y
  obtain ⟨m, _, hw⟩ := walk_five hs x y
  exact ⟨m, hw⟩

theorem diameter_cap (hs : S.Nonempty) (x y : Vertex S) :
    hops (graph S).Adj x y ≤ 5 := by
  obtain ⟨m, hm, hw⟩ := walk_five hs x y
  exact (hops_le hw).trans hm

section FiniteLayer

variable [Fintype K]

theorem label_card (S : Set K) :
    Fintype.card (Label S) = Fintype.card ↥S * Fintype.card K := by
  simp only [Label, Fintype.card_prod]

theorem vertex_card (S : Set K) :
    Fintype.card (Vertex S) =
      2 * (Fintype.card K * Fintype.card K + Fintype.card ↥S) := by
  simp only [Vertex, Layer, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]

def neighbors (x : Layer S) : Finset (Label S) :=
  Finset.univ.filter (fun p => (layerGraph S).Adj x (port p))

theorem mem_neighbors {x : Layer S} {p : Label S} :
    p ∈ neighbors x ↔ (layerGraph S).Adj x (port p) := by
  simp [neighbors]

/-- There is exactly one incident point per selected fiber before
    removing loops. At most one of these points is the source itself. -/
theorem point_neighbors (S : Set K) (x : K × K) :
    Fintype.card ↥S ≤ (neighbors (S := S) (.inl x)).card + 1 ∧
      (neighbors (S := S) (.inl x)).card ≤ Fintype.card ↥S := by
  let f : ↥S → Label S := fun a => (a, x.1 * a.val - x.2)
  let t : Finset (Label S) := Finset.univ.image f
  have hf : Function.Injective f := by
    intro a b h
    exact congrArg Prod.fst h
  have ht : t.card = Fintype.card ↥S := by
    unfold t
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  have hinc : ∀ p ∈ t, Incident x (coord p) := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    change x.2 + (x.1 * a.val - x.2) = x.1 * a.val
    ring
  have hsub : neighbors (S := S) (.inl x) ⊆ t := by
    intro p hp
    have hi : Incident x (coord p) := (mem_neighbors.mp hp).2
    change x.2 + p.2 = x.1 * p.1.val at hi
    refine Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, ?_⟩
    refine Prod.ext rfl ?_
    change x.1 * p.1.val - x.2 = p.2
    rw [← hi]
    ring
  have hmiss : ∀ p ∈ t, p ∉ neighbors (S := S) (.inl x) → x = coord p := by
    intro p hp hn
    by_contra he
    exact hn (mem_neighbors.mpr ⟨he, hinc p hp⟩)
  have hlo := card_le_add_one_of_misses t (neighbors (S := S) (.inl x))
    (fun i hi hni j hj hnj =>
      coord_injective ((hmiss i hi hni).symm.trans (hmiss j hj hnj)))
  have hup := Finset.card_le_card hsub
  rw [ht] at hlo hup
  exact ⟨hlo, hup⟩

theorem fiber_neighbors (a : ↥S) :
    (neighbors (S := S) (.inr a)).card = Fintype.card K := by
  let f : K → Label S := fun b => (a, b)
  have hf : Function.Injective f := by
    intro b c h
    exact congrArg Prod.snd h
  have he : neighbors (S := S) (.inr a) = Finset.univ.image f := by
    ext p
    rw [mem_neighbors, Finset.mem_image]
    constructor
    · intro hp
      have hpa : p.1 = a := Subtype.ext hp
      exact ⟨p.2, Finset.mem_univ _, Prod.ext hpa.symm rfl⟩
    · rintro ⟨b, _, rfl⟩
      rfl
  rw [he, Finset.card_image_of_injective _ hf, Finset.card_univ]

theorem neighbor_bounds (x : Layer S) :
    Fintype.card ↥S ≤ (neighbors x).card + 1 ∧
      (neighbors x).card ≤ Fintype.card K := by
  have hsk : Fintype.card ↥S ≤ Fintype.card K :=
    Fintype.card_le_of_injective (fun a : ↥S => a.val) Subtype.val_injective
  rcases x with x | a
  · obtain ⟨hl, hu⟩ := point_neighbors S x
    exact ⟨hl, hu.trans hsk⟩
  · rw [fiber_neighbors]
    exact ⟨Nat.le_succ_of_le hsk, le_rfl⟩

end FiniteLayer

/-! The two permutations below are independent parameters. No special
    alignment between the two copies of the incidence graph is assumed. -/

variable {J : Type*}

def boundary (σ : Bool → J ≃ Label S) (b : Bool) (j : J) : Vertex S :=
  node b (σ b j)

theorem boundary_injective (σ : Bool → J ≃ Label S) (b : Bool) :
    Function.Injective (boundary σ b) := by
  intro i j h
  exact (σ b).injective (port_injective (congrArg Prod.snd h))

theorem boundary_of_not_ordinary (σ : Bool → J ≃ Label S) (x : Vertex S)
    (h : ¬Ordinary x.2) : ∃ j, x = boundary σ x.1 j := by
  obtain ⟨p, hp⟩ := exists_port_of_not_ordinary h
  refine ⟨(σ x.1).symm p, Prod.ext rfl ?_⟩
  change x.2 = port (σ x.1 ((σ x.1).symm p))
  rw [Equiv.apply_symm_apply]
  exact hp

/-- Each scalar label identifies the two boundary ports. Ordinary
    vertices remain separate. -/
abbrev Scalar (S : Set K) (J : Type*) := J ⊕ {x : Vertex S // Ordinary x.2}

def collapse (σ : Bool → J ≃ Label S) (x : Vertex S) : Scalar S J :=
  if h : Ordinary x.2 then .inr ⟨x, h⟩
  else .inl (Classical.choose (boundary_of_not_ordinary σ x h))

theorem collapse_ordinary (σ : Bool → J ≃ Label S) {x : Vertex S}
    (h : Ordinary x.2) : collapse σ x = .inr ⟨x, h⟩ := by
  rw [collapse, dite_eq_left h]

theorem collapse_boundary (σ : Bool → J ≃ Label S) (b : Bool) (j : J) :
    collapse σ (boundary σ b j) = .inl j := by
  have hn : ¬Ordinary (boundary σ b j).2 :=
    fun h => (ordinary_iff _).mp h (σ b j) rfl
  rw [collapse, dite_eq_right hn]
  exact congrArg Sum.inl ((boundary_injective σ b)
    (Classical.choose_spec (boundary_of_not_ordinary σ (boundary σ b j) hn)).symm)

/-- Using either representative of an ordinary scalar vertex returns
    that ordinary vertex. For a label the bit selects the actual port. -/
def representative (σ : Bool → J ≃ Label S) (b : Bool) :
    Scalar S J → Vertex S
  | .inl j => boundary σ b j
  | .inr x => x.val

theorem collapse_representative (σ : Bool → J ≃ Label S) (b : Bool)
    (a : Scalar S J) : collapse σ (representative σ b a) = a := by
  rcases a with j | x
  · exact collapse_boundary σ b j
  · exact collapse_ordinary σ x.property

theorem representative_self (σ : Bool → J ≃ Label S) (x : Vertex S) :
    representative σ x.1 (collapse σ x) = x := by
  by_cases ho : Ordinary x.2
  · rw [collapse_ordinary σ ho]
    rfl
  · rw [collapse, dite_eq_right ho]
    exact (Classical.choose_spec (boundary_of_not_ordinary σ x ho)).symm

theorem eq_boundary_of_collapse (σ : Bool → J ≃ Label S)
    {x : Vertex S} {j : J} (h : collapse σ x = .inl j) :
    x = boundary σ x.1 j := by
  have he := representative_self σ x
  rw [h] at he
  exact he.symm

theorem collapse_surjective (σ : Bool → J ≃ Label S) :
    Function.Surjective (collapse σ) := by
  intro a
  exact ⟨representative σ false a, collapse_representative σ false a⟩

/-- No actual edge acquires equal endpoints when the ports are paired. -/
theorem collapse_separates (σ : Bool → J ≃ Label S) :
    ∀ x y, (graph S).Adj x y → collapse σ x ≠ collapse σ y := by
  intro x y e he
  have hx := representative_self σ x
  have hy := representative_self σ y
  rw [he] at hx
  have hxy : x = y := by
    cases h : collapse σ y with
    | inl j =>
      rw [h] at hx hy
      change boundary σ y.1 j = y at hy
      have e' : (graph S).Adj x (boundary σ y.1 j) := by
        rw [hy]
        exact e
      have hb : x.1 = y.1 := (adj_node_iff.mp e').1
      rw [hb] at hx
      exact hx.symm.trans hy
    | inr o =>
      rw [h] at hx hy
      exact hx.symm.trans hy
  rw [hxy] at e
  exact (graph S).loopless _ e

def scalarGraph (σ : Bool → J ≃ Label S) : SimpleGraph (Scalar S J) :=
  projectGraph (graph S) (collapse σ) (collapse_separates σ)

theorem scalar_connected (σ : Bool → J ≃ Label S) (hs : S.Nonempty) :
    Connected (scalarGraph σ) :=
  project_connected (collapse σ) (collapse_separates σ)
    (collapse_surjective σ) (connected hs)

theorem scalar_walk (σ : Bool → J ≃ Label S) {x y : Vertex S} {m : ℕ}
    (p : Walk (graph S).Adj x y m) :
    Walk (scalarGraph σ).Adj (collapse σ x) (collapse σ y) m :=
  project_walk (collapse σ) (collapse_separates σ) p

theorem scalar_walk_to_label (σ : Bool → J ≃ Label S) {x : Vertex S}
    {b : Bool} {j : J} {m : ℕ}
    (p : Walk (graph S).Adj x (boundary σ b j) m) :
    Walk (scalarGraph σ).Adj (collapse σ x) (.inl j) m := by
  have hw := scalar_walk σ p
  rw [collapse_boundary] at hw
  exact hw

theorem scalar_two (σ : Bool → J ≃ Label S) (x : Vertex S) (j : J) :
    ∃ m, m ≤ 2 ∧ Walk (scalarGraph σ).Adj (collapse σ x) (.inl j) m := by
  obtain ⟨m, hm, hw⟩ := (to_node_two_iff (x := x) (b := x.1)
    (p := σ x.1 j)).mpr (Or.inl rfl)
  exact ⟨m, hm, scalar_walk_to_label σ (b := x.1) (j := j) hw⟩

theorem scalar_reach_label (σ : Bool → J ≃ Label S) (x : Vertex S) (j : J) :
    Reach (scalarGraph σ).Adj (collapse σ x) (.inl j) := by
  obtain ⟨m, _, hw⟩ := scalar_two σ x j
  exact ⟨m, hw⟩

theorem scalar_cap (σ : Bool → J ≃ Label S) (x : Vertex S) (j : J) :
    hops (scalarGraph σ).Adj (collapse σ x) (.inl j) ≤ 2 := by
  obtain ⟨m, hm, hw⟩ := scalar_two σ x j
  exact (hops_le hw).trans hm

/-- At scalar distance two, every accessible output bit admits exactly
    one two-edge route. This applies to either output for an ordinary
    source and only to the unchanged bit for a port source. -/
theorem unique_at_scalar_two (σ : Bool → J ≃ Label S) {x : Vertex S}
    {j : J} (b : Bool)
    (hd : hops (scalarGraph σ).Adj (collapse σ x) (.inl j) = 2) :
    (∃! z : Vertex S, (graph S).Adj x z ∧
      (graph S).Adj z (boundary σ b j)) ↔ x.1 = b ∨ Ordinary x.2 := by
  constructor
  · rintro ⟨z, hz, _⟩
    exact (to_node_two_iff (x := x) (b := b) (p := σ b j)).mp
      ⟨2, le_rfl, Walk.two_iff.mpr ⟨z, hz⟩⟩
  · intro ha
    have hlower : ∀ m, Walk (graph S).Adj x (boundary σ b j) m → 2 ≤ m := by
      intro m p
      have hl := hops_le (scalar_walk_to_label σ p)
      rw [hd] at hl
      exact hl
    apply via_node ha
    · intro he
      have hl := hlower 0 (Walk.zero_iff.mpr he)
      omega
    · intro e
      have hl := hlower 1 (Walk.one_iff.mpr e)
      omega

section FinitePlacement

variable [Fintype K]

/-- Positions of ports actually adjacent to the source, with the
    permutation belonging to the source's layer. -/
def near (σ : Bool → J ≃ Label S) (x : Vertex S) : Finset J :=
  (neighbors x.2).image (σ x.1).symm

theorem mem_near (σ : Bool → J ≃ Label S) {x : Vertex S} {j : J} :
    j ∈ near σ x ↔ (graph S).Adj x (boundary σ x.1 j) := by
  rw [near, Finset.mem_image, boundary, adj_node_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Equiv.apply_symm_apply]
    exact ⟨rfl, mem_neighbors.mp hp⟩
  · rintro ⟨_, h⟩
    exact ⟨σ x.1 j, mem_neighbors.mpr h, Equiv.symm_apply_apply _ _⟩

theorem near_bounds (σ : Bool → J ≃ Label S) (x : Vertex S) :
    Fintype.card ↥S ≤ (near σ x).card + 1 ∧
      (near σ x).card ≤ Fintype.card K := by
  rw [near, Finset.card_image_of_injective _ (σ x.1).symm.injective]
  exact neighbor_bounds x.2

/-- Distinct sources in one layer share at most one actual adjacent
    port position, for every placement of the ports. -/
theorem near_inter (σ : Bool → J ≃ Label S) {x y : Vertex S}
    (hb : x.1 = y.1) (hne : x ≠ y) :
    (near σ x ∩ near σ y).card ≤ 1 := by
  have hxy : x.2 ≠ y.2 := fun he => hne (Prod.ext hb he)
  have hit : ∀ j ∈ near σ x ∩ near σ y,
      layerAdj x.2 (.inl (coord (σ x.1 j))) ∧
      layerAdj y.2 (.inl (coord (σ x.1 j))) := by
    intro j hj
    obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hj
    have hy' := (adj_node_iff.mp ((mem_near σ).mp hy)).2
    change (layerGraph S).Adj y.2 (port (σ y.1 j)) at hy'
    rw [← hb] at hy'
    exact ⟨(adj_node_iff.mp ((mem_near σ).mp hx)).2, hy'⟩
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hxi, hyi⟩ := hit i hi
  obtain ⟨hxj, hyj⟩ := hit j hj
  exact (σ x.1).injective (coord_injective
    (common_point_unique hxy hxi hyi hxj hyj))

/-- The initial list for an oriented edge consists of the adjacent
    ports of its second endpoint. After removing scalar shortcuts, the
    corresponding output forces that edge as the first step. -/
theorem forced_first (σ : Bool → J ≃ Label S) {x y : Vertex S} {j : J}
    (e : (graph S).Adj x y) (hj : j ∈ near σ y)
    (hd : hops (scalarGraph σ).Adj (collapse σ x) (.inl j) = 2) :
    ∀ z m, (graph S).Adj x z →
      Walk (graph S).Adj z (boundary σ y.1 j) m → m + 1 = 2 → z = y := by
  have f := (mem_near σ).mp hj
  have ha : x.1 = y.1 ∨ Ordinary x.2 :=
    (to_node_two_iff (x := x) (b := y.1) (p := σ y.1 j)).mp
      ⟨2, le_rfl, Walk.two_iff.mpr ⟨y, e, f⟩⟩
  obtain ⟨r, _, hu⟩ := (unique_at_scalar_two σ y.1 hd).mpr ha
  intro z m hxz hw hm
  have he : m = 1 := by omega
  subst m
  exact (hu z ⟨hxz, Walk.one_iff.mp hw⟩).trans (hu y ⟨e, f⟩).symm

/-- Scalar adjacency to a label is witnessed by actual adjacency
    from one of the representatives of the source. -/
theorem scalar_adj_label_iff (σ : Bool → J ≃ Label S)
    {a : Scalar S J} {j : J} :
    (scalarGraph σ).Adj a (.inl j) ↔
      ∃ y : Vertex S, collapse σ y = a ∧ j ∈ near σ y := by
  constructor
  · rintro ⟨x, y, hx, hy, e⟩
    have he := eq_boundary_of_collapse σ hy
    have e' : (graph S).Adj x (boundary σ y.1 j) := by
      rw [← he]
      exact e
    have hb : x.1 = y.1 := (adj_node_iff.mp e').1
    refine ⟨x, hx, (mem_near σ).mpr ?_⟩
    rw [hb]
    exact e'
  · rintro ⟨y, hy, hj⟩
    exact ⟨y, boundary σ y.1 j, hy, collapse_boundary σ y.1 j,
      (mem_near σ).mp hj⟩

/-- A cover of the closed neighborhood of an actual port. The cover
    may include the point itself twice before duplicates are removed. -/
def portBall (b : Bool) (p : Label S) : Finset (Vertex S) :=
  insert (node b p) (insert (b, .inr p.1)
    (Finset.univ.image (fun a : K =>
      ((b, .inl (a, a * p.1.val - p.2)) : Vertex S))))

theorem portBall_card (b : Bool) (p : Label S) :
    (portBall b p).card ≤ Fintype.card K + 2 := by
  unfold portBall
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)

theorem mem_portBall_of_adj {x : Vertex S} {b : Bool} {p : Label S}
    (e : (graph S).Adj x (node b p)) : x ∈ portBall b p := by
  rcases x with ⟨c, z⟩
  obtain ⟨hc, hz⟩ := adj_node_iff.mp e
  change c = b at hc
  subst c
  rw [portBall, Finset.mem_insert, Finset.mem_insert]
  right
  rcases z with r | a
  · right
    have hi : r.2 + p.2 = r.1 * p.1.val := hz.2
    refine Finset.mem_image.mpr ⟨r.1, Finset.mem_univ _, ?_⟩
    rw [← hi, add_sub_cancel_right]
  · left
    have ha : p.1 = a := Subtype.ext hz
    rw [ha]

/-- At most two actual sources project to a given scalar label. -/
theorem very_short_column (σ : Bool → J ≃ Label S) (j : J) :
    tally (fun x : Vertex S =>
      hops (scalarGraph σ).Adj (collapse σ x) (.inl j) < 1) ≤ 2 := by
  rw [tally_counted]
  refine card_le_bool_cover (fun b => {boundary σ b j}) (n := 1) ?_ ?_
  · intro x hx
    rw [mem_counted] at hx
    have he := (hops_lt_one_iff (scalar_reach_label σ x j)).mp hx
    exact ⟨x.1, Finset.mem_singleton.mpr (eq_boundary_of_collapse σ he)⟩
  · intro b
    exact le_of_eq (Finset.card_singleton _)

/-- Column bound at radius two. Distances are measured in the scalar
    graph while the count is over actual vertices. -/
theorem short_column (σ : Bool → J ≃ Label S) (j : J) :
    tally (fun x : Vertex S =>
      hops (scalarGraph σ).Adj (collapse σ x) (.inl j) < 2) ≤
        2 * (2 * (Fintype.card K + 2)) := by
  let t : Bool → Finset (Vertex S) := fun b => portBall b (σ b j)
  let U := t false ∪ t true
  have hu : U.card ≤ 2 * (Fintype.card K + 2) := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (portBall_card false (σ false j))
        (portBall_card true (σ true j)))
  have hin : ∀ b y, y ∈ t b → y ∈ U := by
    intro b y hy
    cases b with
    | false => exact Finset.mem_union.mpr (Or.inl hy)
    | true => exact Finset.mem_union.mpr (Or.inr hy)
  have hlift : ∀ x : Vertex S,
      hops (scalarGraph σ).Adj (collapse σ x) (.inl j) < 2 →
      ∃ y ∈ U, collapse σ y = collapse σ x := by
    intro x hx
    rcases (hops_lt_two_iff (scalar_reach_label σ x j)).mp hx with he | e
    · refine ⟨boundary σ false j, hin false _ ?_,
        (collapse_boundary σ false j).trans he.symm⟩
      exact Finset.mem_insert_self _ _
    · obtain ⟨y, hy, hj⟩ := (scalar_adj_label_iff σ).mp e
      exact ⟨y, hin y.1 _ (mem_portBall_of_adj ((mem_near σ).mp hj)), hy⟩
  rw [tally_counted]
  refine card_le_bool_cover
    (fun b => U.image (fun y => representative σ b (collapse σ y))) ?_ ?_
  · intro x hx
    rw [mem_counted] at hx
    obtain ⟨y, hy, he⟩ := hlift x hx
    refine ⟨x.1, Finset.mem_image.mpr ⟨y, hy, ?_⟩⟩
    rw [he, representative_self]
  · intro b
    exact Finset.card_image_le.trans hu

variable [Fintype J]

/-- A source can coincide with at most one scalar label. -/
theorem very_short_row (σ : Bool → J ≃ Label S) (x : Vertex S) :
    tally (fun j : J =>
      hops (scalarGraph σ).Adj (collapse σ x) (.inl j) < 1) ≤ 1 := by
  rw [tally_counted]
  apply Finset.card_le_one.mpr
  intro i hi j hj
  rw [mem_counted] at hi hj
  have hei := (hops_lt_one_iff (scalar_reach_label σ x i)).mp hi
  have hej := (hops_lt_one_iff (scalar_reach_label σ x j)).mp hj
  exact Sum.inl.inj (hei.symm.trans hej)

/-- Short scalar rows are covered by the two actual adjacent-port
    lists, with a possible extra label for the source itself. -/
theorem short_row (σ : Bool → J ≃ Label S) (x : Vertex S) :
    tally (fun j : J =>
      hops (scalarGraph σ).Adj (collapse σ x) (.inl j) < 2) ≤
        2 * Fintype.card K + 1 := by
  let U : Finset J := Finset.univ.filter
    (fun j => (scalarGraph σ).Adj (collapse σ x) (.inl j))
  have hu : U.card ≤ 2 * Fintype.card K := by
    refine card_le_bool_cover
      (fun b => near σ (representative σ b (collapse σ x))) ?_ ?_
    · intro j hj
      obtain ⟨y, hy, hn⟩ := (scalar_adj_label_iff σ).mp
        (Finset.mem_filter.mp hj).2
      refine ⟨y.1, ?_⟩
      rw [← hy, representative_self]
      exact hn
    · intro b
      exact (near_bounds σ _).2
  have hmiss : ∀ j : J,
      hops (scalarGraph σ).Adj (collapse σ x) (.inl j) < 2 →
      j ∉ U → collapse σ x = .inl j := by
    intro j hj hn
    exact ((hops_lt_two_iff (scalar_reach_label σ x j)).mp hj).resolve_right
      (fun e => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩))
  rw [tally_counted]
  apply le_trans _ (Nat.add_le_add hu (Nat.le_refl 1))
  apply card_le_add_one_of_misses
  intro i hi hni j hj hnj
  rw [mem_counted] at hi hj
  exact Sum.inl.inj ((hmiss i hi hni).symm.trans (hmiss j hj hnj))

end FinitePlacement

end Base

end

end FE207



namespace FE207

open scoped Classical

noncomputable section

/-! A recursive assembly uses one child for each index. In child i,
    position i is reserved for the new outer boundary. Position j for
    j different from i is identified with position i in child j.
    The actual construction uses Bool and bit reversal. Its scalar
    counterpart uses Unit. -/

structure Assembly (I : Type*) (V : Type*) (B : Type*) where
  child : I → SimpleGraph V
  port : I → I → B → V
  sepPort : ∀ {i j l : I} {b c : B},
    port i j b = port i l c → j = l ∧ b = c
  flip : B → B
  twice : ∀ b, flip (flip b) = b

namespace Assembly

variable {I : Type*} {V : Type*} {B : Type*}

section Gluing

variable (A : Assembly I V B)

/-- Equality of local representatives, including the prescribed
    matches between distinct children. -/
def paired (x y : I × V) : Prop :=
  x = y ∨ (x.1 ≠ y.1 ∧ ∃ b,
    x.2 = A.port x.1 y.1 b ∧ y.2 = A.port y.1 x.1 (A.flip b))

theorem paired_symm {x y : I × V} (h : A.paired x y) : A.paired y x := by
  rcases h with he | ⟨hne, b, hx, hy⟩
  · exact Or.inl he.symm
  · refine Or.inr ⟨Ne.symm hne, A.flip b, hy, ?_⟩
    rw [A.twice]
    exact hx

/-- A chain of two nontrivial matches returns to the original local
    representative. This prevents additional identifications. -/
theorem paired_trans {x y z : I × V} (h : A.paired x y)
    (k : A.paired y z) : A.paired x z := by
  rcases h with he | ⟨hne, b, hx, hy⟩
  · subst y
    exact k
  rcases k with he | ⟨_, c, hy', hz⟩
  · subst z
    exact Or.inr ⟨hne, b, hx, hy⟩
  obtain ⟨hi, hb⟩ := A.sepPort (hy.symm.trans hy')
  left
  refine Prod.ext hi ?_
  rw [hx, hz, ← hb, A.twice, hi]

def gluing : Setoid (I × V) where
  r := A.paired
  iseqv := by
    constructor
    · intro x
      exact Or.inl rfl
    · intro x y h
      exact A.paired_symm h
    · intro x y z h k
      exact A.paired_trans h k

abbrev Node := Quotient A.gluing

def inc (i : I) (x : V) : A.Node := Quotient.mk A.gluing (i, x)

theorem inc_eq {i j : I} {x y : V} :
    A.inc i x = A.inc j y ↔ A.paired (i, x) (j, y) := by
  change Quotient.mk A.gluing (i, x) = Quotient.mk A.gluing (j, y) ↔ _
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

theorem cover : Function.Surjective (fun p : I × V => A.inc p.1 p.2) := by
  intro z
  obtain ⟨p, hp⟩ := Quotient.exists_rep z
  exact ⟨p, hp⟩

def nodeFintype [Fintype I] [Fintype V] : Fintype A.Node :=
  Fintype.ofSurjective (fun p : I × V => A.inc p.1 p.2) A.cover

theorem node_card_le [Fintype I] [Fintype V] [Fintype A.Node] :
    Fintype.card A.Node ≤ Fintype.card I * Fintype.card V := by
  have h := Fintype.card_le_of_surjective _ A.cover
  rw [Fintype.card_prod] at h
  exact h

theorem inc_injective (i : I) : Function.Injective (A.inc i) := by
  intro x y h
  rcases A.inc_eq.mp h with he | ⟨hne, _⟩
  · have hs := congrArg Prod.snd he
    exact hs
  · exact (hne rfl).elim

theorem meet {i j : I} {x y : V} (hne : i ≠ j)
    (h : A.inc i x = A.inc j y) :
    ∃ b, x = A.port i j b ∧ y = A.port j i (A.flip b) := by
  rcases A.inc_eq.mp h with he | ⟨_, hm⟩
  · have hf := congrArg Prod.fst he
    exact (hne hf).elim
  · exact hm

theorem junction {i j : I} (hne : i ≠ j) (b : B) :
    A.inc i (A.port i j b) = A.inc j (A.port j i (A.flip b)) := by
  exact A.inc_eq.mpr (Or.inr ⟨hne, b, rfl, rfl⟩)

/-- Every vertex lies in at most two children. -/
theorem two_children {i j l : I} {x y z : V}
    (hij : i ≠ j) (hil : i ≠ l)
    (hy : A.inc i x = A.inc j y) (hz : A.inc i x = A.inc l z) : j = l := by
  obtain ⟨b, hb, _⟩ := A.meet hij hy
  obtain ⟨c, hc, _⟩ := A.meet hil hz
  exact (A.sepPort (hb.symm.trans hc)).1

def outer (i : I) (b : B) : A.Node := A.inc i (A.port i i b)

/-- Outer ports have exactly one local representative. -/
theorem outer_preimage {i j : I} {x : V} {b : B}
    (h : A.inc i x = A.outer j b) : i = j ∧ x = A.port j j b := by
  change A.inc i x = A.inc j (A.port j j b) at h
  by_cases he : i = j
  · subst j
    exact ⟨rfl, A.inc_injective i h⟩
  obtain ⟨c, _, hc⟩ := A.meet he h
  exact (he (A.sepPort hc).1.symm).elim

theorem outer_injective {i j : I} {b c : B}
    (h : A.outer i b = A.outer j c) : i = j ∧ b = c := by
  change A.inc i (A.port i i b) = A.outer j c at h
  obtain ⟨he, hp⟩ := A.outer_preimage h
  subst j
  exact ⟨rfl, (A.sepPort hp).2⟩

/-- All edges are images of individual child edges. -/
def graph : SimpleGraph A.Node where
  Adj a b := ∃ i x y, A.inc i x = a ∧ A.inc i y = b ∧ (A.child i).Adj x y
  symm := by
    rintro a b ⟨i, x, y, hx, hy, e⟩
    exact ⟨i, y, x, hy, hx, (A.child i).symm e⟩
  loopless := by
    rintro a ⟨i, x, y, hx, hy, e⟩
    have he := A.inc_injective i (hx.trans hy.symm)
    subst y
    exact (A.child i).loopless _ e

theorem inc_adj {i : I} {x y : V} (e : (A.child i).Adj x y) :
    A.graph.Adj (A.inc i x) (A.inc i y) :=
  ⟨i, x, y, rfl, rfl, e⟩

/-- Two representatives of an edge must be in the same child when
    different bits of one label are nonadjacent. -/
theorem edge_child_unique
    (hs : ∀ i j b c, ¬(A.child i).Adj (A.port i j b) (A.port i j c))
    {i j : I} {x y z w : V} (e : (A.child i).Adj x y)
    (hx : A.inc i x = A.inc j z) (hy : A.inc i y = A.inc j w) : i = j := by
  by_contra hne
  obtain ⟨b, hb, _⟩ := A.meet hne hx
  obtain ⟨c, hc, _⟩ := A.meet hne hy
  rw [hb, hc] at e
  exact hs i j b c e

theorem inc_walk {i : I} {x y : V} {m : ℕ}
    (p : Walk (A.child i).Adj x y m) :
    Walk A.graph.Adj (A.inc i x) (A.inc i y) m := by
  induction p with
  | nil => exact Walk.nil _
  | @cons a b c n e _ ih =>
    exact Walk.cons (y := A.inc i b) (A.inc_adj e) ih

/-- The child diameter cap doubles at most. -/
theorem assemble_cap [Nonempty B] {M : ℕ}
    (h : ∀ i x y, ∃ m, m ≤ M ∧ Walk (A.child i).Adj x y m)
    (a b : A.Node) : ∃ m, m ≤ 2 * M ∧ Walk A.graph.Adj a b m := by
  obtain ⟨⟨i, x⟩, hx⟩ := A.cover a
  obtain ⟨⟨j, y⟩, hy⟩ := A.cover b
  change A.inc i x = a at hx
  change A.inc j y = b at hy
  subst a
  subst b
  by_cases he : i = j
  · subst j
    obtain ⟨m, hm, p⟩ := h i x y
    exact ⟨m, by omega, A.inc_walk p⟩
  obtain ⟨d⟩ := ‹Nonempty B›
  obtain ⟨m, hm, p⟩ := h i x (A.port i j d)
  obtain ⟨n, hn, q⟩ := h j (A.port j i (A.flip d)) y
  have p' := A.inc_walk p
  rw [A.junction he d] at p'
  exact ⟨m + n, by omega, p'.join (A.inc_walk q)⟩

theorem assemble_connected [Nonempty B] {M : ℕ}
    (h : ∀ i x y, ∃ m, m ≤ M ∧ Walk (A.child i).Adj x y m) :
    Connected A.graph := by
  intro a b
  obtain ⟨m, _, p⟩ := A.assemble_cap h a b
  exact ⟨m, p⟩

/-- A uniform choice of output for a child transition. -/
def Transmits (T : B → B) (R : ℕ) : Prop :=
  ∀ i j l, j ≠ l → ∀ b, ∃ m, m ≤ R ∧
    Walk (A.child i).Adj (A.port i j b) (A.port i l (T b)) m

theorem transmit {T : B → B} {R : ℕ} (h : A.Transmits T R)
    {i j : I} (hij : i ≠ j) (b : B) :
    ∃ m, m ≤ 2 * R ∧ Walk A.graph.Adj (A.outer i b)
      (A.outer j (T (A.flip (T b)))) m := by
  obtain ⟨m, hm, p⟩ := h i i j hij b
  obtain ⟨n, hn, q⟩ := h j i j hij (A.flip (T b))
  have p' := A.inc_walk p
  rw [A.junction hij (T b)] at p'
  exact ⟨m + n, by omega, p'.join (A.inc_walk q)⟩

/-- Both possible child protocols give the same parent protocol. -/
theorem transmit_flip {T : B → B} {R : ℕ} (h : A.Transmits T R)
    (ht : T = id ∨ T = A.flip) {i j : I} (hij : i ≠ j) (b : B) :
    ∃ m, m ≤ 2 * R ∧ Walk A.graph.Adj (A.outer i b)
      (A.outer j (A.flip b)) m := by
  obtain ⟨m, hm, p⟩ := A.transmit h hij b
  have he : T (A.flip (T b)) = A.flip b := by
    rcases ht with ht | ht
    · subst T
      rfl
    · subst T
      exact A.twice (A.flip b)
  rw [he] at p
  exact ⟨m, hm, p⟩

/-- A positive walk starting with an edge of a specified child. -/
def Leads (i : I) (x : V) (t : A.Node) (m : ℕ) : Prop :=
  ∃ y n, (A.child i).Adj x y ∧ Walk A.graph.Adj (A.inc i y) t n ∧ m = n + 1

theorem leads_walk {i : I} {x : V} {t : A.Node} {m : ℕ}
    (h : A.Leads i x t m) : Walk A.graph.Adj (A.inc i x) t m := by
  obtain ⟨y, n, e, p, rfl⟩ := h
  exact Walk.cons (A.inc_adj e) p

theorem start_child {a t : A.Node} {m : ℕ}
    (p : Walk A.graph.Adj a t m) (hm : 0 < m) :
    ∃ i x, A.inc i x = a ∧ A.Leads i x t m := by
  cases p with
  | nil => omega
  | cons e q =>
    obtain ⟨i, x, y, hx, hy, f⟩ := e
    refine ⟨i, x, hx, y, _, f, ?_, rfl⟩
    rw [hy]
    exact q

theorem outer_leads {i j : I} {b c : B} {m : ℕ} (hij : i ≠ j)
    (p : Walk A.graph.Adj (A.outer i b) (A.outer j c) m) :
    A.Leads i (A.port i i b) (A.outer j c) m := by
  have hm : 0 < m := by
    by_contra hn
    have hz : m = 0 := by omega
    subst m
    exact hij (A.outer_injective (Walk.zero_iff.mp p)).1
  obtain ⟨l, x, hx, h⟩ := A.start_child p hm
  obtain ⟨he, hx'⟩ := A.outer_preimage hx
  subst l
  rw [hx'] at h
  exact h

/-- Split at the first edge outside the designated child. The first
    segment can initially have length zero at a shared source. -/
theorem decompose {a t : A.Node} {m : ℕ} (p : Walk A.graph.Adj a t m)
    {i : I} {x : V} (hx : A.inc i x = a) :
    (∃ y, A.inc i y = t ∧ Walk (A.child i).Adj x y m) ∨
    (∃ j b r s, i ≠ j ∧ m = r + s ∧
      Walk (A.child i).Adj x (A.port i j b) r ∧
      A.Leads j (A.port j i (A.flip b)) t s) := by
  induction p generalizing i x with
  | nil => exact Or.inl ⟨x, hx, Walk.nil _⟩
  | @cons a c t n e p ih =>
    obtain ⟨j, y, z, hy, hz, f⟩ := e
    have he := hx.trans hy.symm
    by_cases hij : i = j
    · subst j
      have hxy := A.inc_injective i he
      subst y
      rcases ih (i := i) (x := z) hz with ⟨w, hw, q⟩ |
        ⟨l, b, r, s, hil, hn, q, hlead⟩
      · exact Or.inl ⟨w, hw, Walk.cons f q⟩
      · exact Or.inr ⟨l, b, r + 1, s, hil, by omega, Walk.cons f q, hlead⟩
    · obtain ⟨b, hx', hy'⟩ := A.meet hij he
      subst x
      subst y
      refine Or.inr ⟨j, b, 0, n + 1, hij, (Nat.zero_add _).symm,
        Walk.nil _, z, n, f, ?_, rfl⟩
      rw [hz]
      exact p

/-- After fixing the first edge, the initial segment is positive. -/
theorem leads_cases {i j : I} {x : V} {c : B} {m : ℕ}
    (h : A.Leads i x (A.outer j c) m) :
    (i = j ∧ Walk (A.child i).Adj x (A.port i i c) m) ∨
    (∃ l b r s, i ≠ l ∧ 0 < r ∧ m = r + s ∧
      Walk (A.child i).Adj x (A.port i l b) r ∧
      A.Leads l (A.port l i (A.flip b)) (A.outer j c) s) := by
  obtain ⟨y, n, e, p, rfl⟩ := h
  rcases A.decompose p (i := i) (x := y) rfl with ⟨z, hz, q⟩ |
    ⟨l, b, r, s, hil, hn, q, hlead⟩
  · obtain ⟨he, hz'⟩ := A.outer_preimage hz
    subst j
    subst z
    exact Or.inl ⟨rfl, Walk.cons e q⟩
  · exact Or.inr ⟨l, b, r + 1, s, hil, Nat.succ_pos _, by omega,
      Walk.cons e q, hlead⟩

end Gluing

/-! Compatibility of assembly with scalar projection. -/

variable {W : Type*} {C : Type*}

structure Projection (A : Assembly I V B) (S : Assembly I W C) where
  f : I → V → W
  bit : B → C
  port_map : ∀ i j b, f i (A.port i j b) = S.port i j (bit b)
  flip_map : ∀ b, bit (A.flip b) = S.flip (bit b)
  map_edge : ∀ {i x y}, (A.child i).Adj x y → (S.child i).Adj (f i x) (f i y)

namespace Projection

variable {A : Assembly I V B} {S : Assembly I W C} (F : Projection A S)

def send : A.Node → S.Node :=
  Quotient.lift (fun p : I × V => S.inc p.1 (F.f p.1 p.2)) (by
    intro x y h
    change A.paired x y at h
    rcases h with he | ⟨hne, b, hx, hy⟩
    · subst y
      rfl
    · change S.inc x.1 (F.f x.1 x.2) = S.inc y.1 (F.f y.1 y.2)
      rw [hx, hy, F.port_map, F.port_map, F.flip_map]
      exact S.junction hne (F.bit b))

theorem send_inc (i : I) (x : V) :
    F.send (A.inc i x) = S.inc i (F.f i x) := rfl

theorem send_outer (i : I) (b : B) :
    F.send (A.outer i b) = S.outer i (F.bit b) := by
  unfold outer
  rw [F.send_inc, F.port_map]

theorem send_adj {x y : A.Node} (h : A.graph.Adj x y) :
    S.graph.Adj (F.send x) (F.send y) := by
  obtain ⟨i, u, v, rfl, rfl, e⟩ := h
  exact S.inc_adj (F.map_edge e)

theorem send_walk {x y : A.Node} {m : ℕ} (p : Walk A.graph.Adj x y m) :
    Walk S.graph.Adj (F.send x) (F.send y) m := by
  induction p with
  | nil => exact Walk.nil _
  | cons e _ ih => exact Walk.cons (F.send_adj e) ih

theorem send_surjective (h : ∀ i, Function.Surjective (F.f i)) :
    Function.Surjective F.send := by
  intro y
  obtain ⟨⟨i, z⟩, hz⟩ := S.cover y
  obtain ⟨x, rfl⟩ := h i z
  exact ⟨A.inc i x, hz⟩

/-- If every child scalar edge is the projection of an actual edge,
    the same holds in the parent. -/
theorem send_adj_iff
    (h : ∀ i a b, (S.child i).Adj a b →
      ∃ x y, F.f i x = a ∧ F.f i y = b ∧ (A.child i).Adj x y)
    {a b : S.Node} : S.graph.Adj a b ↔
      ∃ x y, F.send x = a ∧ F.send y = b ∧ A.graph.Adj x y := by
  constructor
  · rintro ⟨i, u, v, hu, hv, e⟩
    obtain ⟨x, y, hx, hy, f⟩ := h i u v e
    refine ⟨A.inc i x, A.inc i y, ?_, ?_, A.inc_adj f⟩
    · rw [F.send_inc, hx, hu]
    · rw [F.send_inc, hy, hv]
  · rintro ⟨x, y, rfl, rfl, e⟩
    exact F.send_adj e

end Projection

/-! Scalar route classification. The lower bounds are written with
    additions so that they apply to natural numbers without truncation. -/

section ScalarRoutes

variable (A : Assembly I V Unit)

def Segment (i a b : I) (m : ℕ) : Prop :=
  Walk (A.child i).Adj (A.port i a ()) (A.port i b ()) m

def Separated (R : ℕ) : Prop :=
  ∀ i a b, a ≠ b → ∀ m, A.Segment i a b m → R ≤ m + 1

/-- For each pair of children, at least one of the two transitions
    to the reserved label has no shortcut. -/
def Oriented (R : ℕ) : Prop :=
  ∀ i j, i ≠ j →
    (∀ m, A.Segment i i j m → R ≤ m) ∨
    (∀ n, A.Segment j j i n → R ≤ n)

def Optimal (i : I) (x : V) (j : I) (m : ℕ) : Prop :=
  A.Leads i x (A.outer j ()) m ∧
    m ≤ hops A.graph.Adj (A.inc i x) (A.outer j ())

theorem junction_unit {i j : I} (hne : i ≠ j) :
    A.inc i (A.port i j ()) = A.inc j (A.port j i ()) := by
  have he : A.flip () = () := Subsingleton.elim _ _
  simpa only [he] using A.junction hne ()

/-- A positive initial segment of a shortest walk cannot return to
    its starting junction. The remaining walk is again shortest. -/
theorem optimal_suffix {i l j : I} {x : V} {r s : ℕ}
    (hil : i ≠ l) (hr : 0 < r)
    (p : Walk (A.child i).Adj x (A.port i l ()) r)
    (ht : A.Leads l (A.port l i ()) (A.outer j ()) s)
    (hmin : r + s ≤ hops A.graph.Adj (A.inc i x) (A.outer j ())) :
    x ≠ A.port i l () ∧ A.Optimal l (A.port l i ()) j s := by
  have q := A.leads_walk ht
  have p' := A.inc_walk p
  rw [A.junction_unit hil] at p'
  have hreach : Reach A.graph.Adj (A.inc l (A.port l i ())) (A.outer j ()) :=
    ⟨s, q⟩
  have htail : s ≤ hops A.graph.Adj (A.inc l (A.port l i ())) (A.outer j ()) := by
    have hbound := hmin.trans (hops_le (p'.join (walk_hops hreach)))
    omega
  have hx : x ≠ A.port i l () := by
    intro hx
    have heq : A.inc i x = A.inc l (A.port l i ()) :=
      (congrArg (A.inc i) hx).trans (A.junction_unit hil)
    rw [heq] at hmin
    have hbound := hmin.trans (hops_le q)
    omega
  exact ⟨hx, ht, htail⟩

/-- The first change of child in an optimal walk. -/
theorem optimal_cases {i j : I} {x : V} {m : ℕ}
    (h : A.Optimal i x j m) :
    (i = j ∧ Walk (A.child i).Adj x (A.port i i ()) m) ∨
    (∃ l r s, i ≠ l ∧ x ≠ A.port i l () ∧ 0 < r ∧ m = r + s ∧
      Walk (A.child i).Adj x (A.port i l ()) r ∧
      A.Optimal l (A.port l i ()) j s) := by
  obtain ⟨hlead, hmin⟩ := h
  rcases A.leads_cases hlead with hd | ⟨l, b, r, s, hil, hr, hm, p, hg⟩
  · exact Or.inl hd
  cases b
  have he : A.flip () = () := Subsingleton.elim _ _
  have ht : A.Leads l (A.port l i ()) (A.outer j ()) s := by
    simpa only [he] using hg
  obtain ⟨hx, hopt⟩ := A.optimal_suffix hil hr p ht (by
    rw [← hm]
    exact hmin)
  exact Or.inr ⟨l, r, s, hil, hx, hr, hm, p, hopt⟩

/-- On entry from label a, any subsequent exit uses a different
    label. This is where scalar separation becomes applicable. -/
theorem entry_cases {R : ℕ} (hs : A.Separated R)
    {a i j : I} {m : ℕ} (h : A.Optimal i (A.port i a ()) j m) :
    (i = j ∧ A.Segment i a i m) ∨
    (∃ l r s, i ≠ l ∧ a ≠ l ∧ m = r + s ∧ R ≤ r + 1 ∧
      A.Segment i a l r ∧ A.Optimal l (A.port l i ()) j s) := by
  rcases A.optimal_cases h with hd | ⟨l, r, s, hil, hx, _, hm, p, ht⟩
  · exact Or.inl hd
  have hal : a ≠ l := by
    intro he
    subst l
    exact hx rfl
  exact Or.inr ⟨l, r, s, hil, hal, hm, hs i a l hal r p, p, ht⟩

theorem entry_bound {R : ℕ} (hs : A.Separated R)
    {a i j : I} {m : ℕ} (hai : a ≠ i)
    (h : A.Optimal i (A.port i a ()) j m) : R ≤ m + 1 := by
  rcases A.entry_cases hs h with ⟨_, p⟩ | ⟨l, r, s, _, _, he, hr, _, _⟩
  · exact hs i a i hai m p
  · omega

theorem entry_dichotomy {R : ℕ} (hs : A.Separated R)
    {a i j : I} {m : ℕ} (h : A.Optimal i (A.port i a ()) j m) :
    (i = j ∧ A.Segment i a i m) ∨ 2 * R ≤ m + 2 := by
  rcases A.entry_cases hs h with hd | ⟨l, r, s, hil, _, he, hr, _, ht⟩
  · exact Or.inl hd
  · right
    have hlast := A.entry_bound hs hil ht
    omega

/-- All shortest scalar walks to an outer label. The last alternative
    charges at least three intervening or final child segments in
    addition to the positive initial segment. -/
theorem route_cases {R : ℕ} (hs : A.Separated R)
    {i j : I} {x : V} {m : ℕ} (h : A.Optimal i x j m) :
    (i = j ∧ Walk (A.child i).Adj x (A.port i i ()) m) ∨
    (∃ r s, i ≠ j ∧ 0 < r ∧ m = r + s ∧ R ≤ s + 1 ∧
      Walk (A.child i).Adj x (A.port i j ()) r ∧ A.Segment j i j s) ∨
    (∃ l r s t, i ≠ l ∧ l ≠ j ∧ i ≠ j ∧ 0 < r ∧ m = r + s + t ∧
      R ≤ s + 1 ∧ R ≤ t + 1 ∧
      Walk (A.child i).Adj x (A.port i l ()) r ∧
      A.Segment l i j s ∧ A.Segment j l j t) ∨
    (∃ l r, i ≠ l ∧ 0 < r ∧ r + 3 * R ≤ m + 3 ∧
      Walk (A.child i).Adj x (A.port i l ()) r) := by
  rcases A.optimal_cases h with hd | ⟨l, r, n, hil, _, hr, he, p, h'⟩
  · exact Or.inl hd
  rcases A.entry_cases hs h' with ⟨hlj, q⟩ |
    ⟨k, s, t, hlk, hik, hen, hs', q, h''⟩
  · subst l
    exact Or.inr (Or.inl ⟨r, n, hil, hr, he, hs j i j hil n q, p, q⟩)
  rcases A.entry_dichotomy hs h'' with ⟨hkj, z⟩ | hlong
  · subst k
    exact Or.inr (Or.inr (Or.inl ⟨l, r, s, t, hil, hlk, hik, hr,
      by omega, hs', hs j l j hlk t z, p, q, z⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨l, r, hil, hr, by omega, p⟩))

/-- Separation propagates to the doubled radius. -/
theorem combined_separation {R : ℕ} (hR : 2 ≤ R)
    (hs : A.Separated R) (ho : A.Oriented R)
    {i j : I} (hij : i ≠ j) {n : ℕ}
    (p : Walk A.graph.Adj (A.outer i ()) (A.outer j ()) n) :
    2 * R ≤ n + 1 := by
  let m := hops A.graph.Adj (A.outer i ()) (A.outer j ())
  have hmn : m ≤ n := hops_le p
  have hp : Walk A.graph.Adj (A.outer i ()) (A.outer j ()) m :=
    walk_hops ⟨n, p⟩
  have hopt : A.Optimal i (A.port i i ()) j m :=
    ⟨A.outer_leads hij hp, le_rfl⟩
  rcases A.route_cases hs hopt with ⟨he, _⟩ |
    ⟨r, s, _, _, hm, hlast, q, z⟩ |
    ⟨l, r, s, t, hil, _, _, _, hm, hs', ht, q, _, _⟩ |
    ⟨l, r, hil, _, hlong, q⟩
  · exact (hij he).elim
  · have hfirst := hs i i j hij r q
    rcases ho i j hij with hor | hor
    · have hfull := hor r q
      omega
    · have hfull := hor s (Walk.reversed (G := A.child j) z)
      omega
  · have hfirst := hs i i l hil r q
    omega
  · have hfirst := hs i i l hil r q
    omega

/-- A short nondirect route must start at distance one from its
    first junction and use two segments of exactly R minus one. -/
theorem short_route {R : ℕ} (hR : 2 ≤ R) (hs : A.Separated R)
    {i j : I} {x : V} {m : ℕ} (hij : i ≠ j)
    (h : A.Optimal i x j m) (hm : m < 2 * R) :
    (∃ r s, m = r + s ∧ (r < R ∨ s < R) ∧
      Walk (A.child i).Adj x (A.port i j ()) r ∧ A.Segment j i j s) ∨
    (m + 1 = 2 * R ∧ ∃ l, i ≠ l ∧ l ≠ j ∧
      (A.child i).Adj x (A.port i l ()) ∧
      A.Segment l i j (R - 1) ∧ A.Segment j l j (R - 1)) := by
  rcases A.route_cases hs h with ⟨he, _⟩ |
    ⟨r, s, _, _, he, _, p, q⟩ |
    ⟨l, r, s, t, hil, hlj, _, hr, he, hs', ht, p, q, z⟩ |
    ⟨l, r, _, hr, hlong, _⟩
  · exact (hij he).elim
  · exact Or.inl ⟨r, s, he, by omega, p, q⟩
  · have er : r = 1 := by omega
    have es : s = R - 1 := by omega
    have et : t = R - 1 := by omega
    have em : m + 1 = 2 * R := by omega
    rw [er] at p
    rw [es] at q
    rw [et] at z
    exact Or.inr ⟨em, l, hil, hlj, Walk.one_iff.mp p, q, z⟩
  · omega

/-- For R at least four, a nondirect tie can have only two changes.
    Its first segment has length at most two. -/
theorem short_or_tied {R : ℕ} (hR : 4 ≤ R) (hs : A.Separated R)
    {i j : I} {x : V} {m : ℕ} (hij : i ≠ j)
    (h : A.Optimal i x j m) (hm : m ≤ 2 * R) :
    (∃ r s, m = r + s ∧ Walk (A.child i).Adj x (A.port i j ()) r ∧
      A.Segment j i j s) ∨
    (∃ l r s t, i ≠ l ∧ l ≠ j ∧ 0 < r ∧ r ≤ 2 ∧ m = r + s + t ∧
      (s < R ∨ t < R) ∧ (r = 2 → s < R ∧ t < R) ∧
      Walk (A.child i).Adj x (A.port i l ()) r ∧
      A.Segment l i j s ∧ A.Segment j l j t) := by
  rcases A.route_cases hs h with ⟨he, _⟩ |
    ⟨r, s, _, _, he, _, p, q⟩ |
    ⟨l, r, s, t, hil, hlj, _, hr, he, hs', ht, p, q, z⟩ |
    ⟨l, r, _, hr, hlong, _⟩
  · exact (hij he).elim
  · exact Or.inl ⟨r, s, he, p, q⟩
  · exact Or.inr ⟨l, r, s, t, hil, hlj, hr, by omega, he,
      by omega, by omega, p, q, z⟩
  · omega

end ScalarRoutes

end Assembly

namespace Base

variable {K : Type*} [Field K] {S : Set K} {I : Type*}

/-- The concrete first assembly allows independent permutations in
    the two layers of every child. -/
def actualJoin (σ : I → Bool → I ≃ Label S) : Assembly I (Vertex S) Bool where
  child := fun _ => graph S
  port := fun i j b => boundary (σ i) b j
  sepPort := by
    intro i j l b c h
    have hb : b = c := by
      have he := congrArg Prod.fst h
      exact he
    subst c
    exact ⟨boundary_injective (σ i) b h, rfl⟩
  flip := Bool.not
  twice := by
    intro b
    cases b <;> rfl

def scalarJoin (σ : I → Bool → I ≃ Label S) :
    Assembly I (Scalar S I) Unit where
  child := fun i => scalarGraph (σ i)
  port := fun _ j _ => .inl j
  sepPort := by
    intro i j l b c h
    exact ⟨Sum.inl.inj h, Subsingleton.elim _ _⟩
  flip := id
  twice := fun _ => rfl

def joinProjection (σ : I → Bool → I ≃ Label S) :
    Assembly.Projection (actualJoin σ) (scalarJoin σ) where
  f := fun i => collapse (σ i)
  bit := fun _ => ()
  port_map := by
    intro i j b
    exact collapse_boundary (σ i) b j
  flip_map := fun _ => rfl
  map_edge := by
    intro i x y e
    exact ⟨x, y, rfl, rfl, e⟩

theorem join_projection_surjective (σ : I → Bool → I ≃ Label S) :
    Function.Surjective (joinProjection σ).send := by
  apply (joinProjection σ).send_surjective
  intro i
  exact collapse_surjective (σ i)

theorem join_scalar_edges (σ : I → Bool → I ≃ Label S)
    {a b : (scalarJoin σ).Node} :
    (scalarJoin σ).graph.Adj a b ↔
      ∃ x y, (joinProjection σ).send x = a ∧ (joinProjection σ).send y = b ∧
        (actualJoin σ).graph.Adj x y := by
  apply (joinProjection σ).send_adj_iff
  intro i u v e
  exact e

theorem join_cap (σ : I → Bool → I ≃ Label S) (hs : S.Nonempty)
    (x y : (actualJoin σ).Node) :
    ∃ m, m ≤ 10 ∧ Walk (actualJoin σ).graph.Adj x y m := by
  exact (actualJoin σ).assemble_cap (M := 5) (fun _ => walk_five hs) x y

theorem join_connected (σ : I → Bool → I ≃ Label S) (hs : S.Nonempty) :
    Connected (actualJoin σ).graph :=
  (actualJoin σ).assemble_connected (M := 5) (fun _ => walk_five hs)

theorem base_transmits (σ : I → Bool → I ≃ Label S) :
    (actualJoin σ).Transmits id 2 := by
  intro i j l _ b
  exact (to_node_two_iff (x := boundary (σ i) b j) (b := b)
    (p := σ i b l)).mpr (Or.inl rfl)

theorem join_transmits (σ : I → Bool → I ≃ Label S)
    {i j : I} (hij : i ≠ j) (b : Bool) :
    ∃ m, m ≤ 4 ∧ Walk (actualJoin σ).graph.Adj
      ((actualJoin σ).outer i b) ((actualJoin σ).outer j (!b)) m := by
  exact (actualJoin σ).transmit (base_transmits σ) hij b

theorem base_separated (σ : I → Bool → I ≃ Label S) :
    (scalarJoin σ).Separated 2 := by
  intro i a b hab m p
  by_contra h
  have hz : m = 0 := by omega
  subst m
  change Walk (scalarGraph (σ i)).Adj (.inl a) (.inl b) 0 at p
  exact hab (Sum.inl.inj (Walk.zero_iff.mp p))

/-- The finite placement restriction needed for separation at the
    first assembly. It excludes simultaneous reserved-label shortcuts
    in opposite directions. -/
def NoOppositeShortcuts (σ : I → Bool → I ≃ Label S) : Prop :=
  ∀ i j, i ≠ j → ¬((scalarGraph (σ i)).Adj (.inl i) (.inl j) ∧
    (scalarGraph (σ j)).Adj (.inl j) (.inl i))

theorem base_oriented (σ : I → Bool → I ≃ Label S)
    (ho : NoOppositeShortcuts σ) : (scalarJoin σ).Oriented 2 := by
  have hfull : ∀ i j : I, i ≠ j →
      ¬(scalarGraph (σ i)).Adj (.inl i) (.inl j) →
      ∀ m, (scalarJoin σ).Segment i i j m → 2 ≤ m := by
    intro i j hij hn m p
    have hlow := base_separated σ i i j hij m p
    by_contra h
    have he : m = 1 := by omega
    subst m
    change Walk (scalarGraph (σ i)).Adj (.inl i) (.inl j) 1 at p
    exact hn (Walk.one_iff.mp p)
  intro i j hij
  by_cases he : (scalarGraph (σ i)).Adj (.inl i) (.inl j)
  · exact Or.inr (hfull j i (Ne.symm hij) (fun e => ho i j hij ⟨he, e⟩))
  · exact Or.inl (hfull i j hij he)

/-- The first scalar piece has distance at least three between
    distinct outer labels for every placement satisfying the rule. -/
theorem join_separation (σ : I → Bool → I ≃ Label S)
    (ho : NoOppositeShortcuts σ) {i j : I} (hij : i ≠ j) {m : ℕ}
    (p : Walk (scalarJoin σ).graph.Adj
      ((scalarJoin σ).outer i ()) ((scalarJoin σ).outer j ()) m) : 3 ≤ m := by
  have h := (scalarJoin σ).combined_separation (R := 2) (by omega)
    (base_separated σ) (base_oriented σ ho) hij p
  omega

end Base

end

end FE207



namespace FE207

open scoped Classical

noncomputable section

/-! Directed first-edge requirements and the bit information carried
    by actual walks. All distances here are lengths of walks in the
    indicated graph. -/

variable {V : Type*} {B : Type*}

def Within (G : SimpleGraph V) (R : ℕ) (x y : V) : Prop :=
  ∃ m, m ≤ R ∧ Walk G.Adj x y m

def FirstStep (G : SimpleGraph V) (R : ℕ) (x y t : V) : Prop :=
  ∀ z m, G.Adj x z → Walk G.Adj z t m → m + 1 = R → z = y

theorem FirstStep.blocks {G : SimpleGraph V} {R : ℕ} {x y t : V}
    (h : FirstStep G R x y t) (hR : 0 < R) :
    ¬Walk (cut G x y) x t R :=
  blocks_of_first_edge hR h

def BitRule (G : SimpleGraph V) (R : ℕ) (p q : B → V) (T : B → B) : Prop :=
  ∀ b c, Within G R (p b) (q c) → c = T b

def Flexible (G : SimpleGraph V) (R : ℕ) (p q : B → V) : Prop :=
  ∀ b c, Within G R (p b) (q c)

theorem Within.reverse {G : SimpleGraph V} {R : ℕ} {x y : V}
    (h : Within G R x y) : Within G R y x := by
  obtain ⟨m, hm, p⟩ := h
  exact ⟨m, hm, Walk.reversed (G := G) p⟩

theorem Flexible.reverse {G : SimpleGraph V} {R : ℕ} {p q : B → V}
    (h : Flexible G R p q) : Flexible G R q p := by
  intro b c
  exact (h c b).reverse

theorem BitRule.reverse {G : SimpleGraph V} {R : ℕ} {p q : B → V}
    {T : B → B} (h : BitRule G R p q T) (ht : ∀ b, T (T b) = b) :
    BitRule G R q p T := by
  intro b c hw
  have he := h c b hw.reverse
  rw [he, ht]

namespace Assembly

variable {I W : Type*}

section ActualRoutes

variable (A : Assembly I V B)

theorem flip_injective : Function.Injective A.flip := by
  intro b c h
  have he := congrArg A.flip h
  rw [A.twice, A.twice] at he
  exact he

/-- The actual output at the junction is b. Its input in the final
    child is the flipped bit. Both walks have the child radius cap. -/
def Via (R : ℕ) (i : I) (x : V) (j : I) (c b : B) : Prop :=
  Within (A.child i) R x (A.port i j b) ∧
    Within (A.child j) R (A.port j i (A.flip b)) (A.port j j c)

theorem within_of_via {R : ℕ} {i j : I} {x : V} {b c : B}
    (hij : i ≠ j) (h : A.Via R i x j c b) :
    Within A.graph (2 * R) (A.inc i x) (A.outer j c) := by
  obtain ⟨⟨r, hr, p⟩, ⟨s, hs, q⟩⟩ := h
  have p' := A.inc_walk p
  rw [A.junction hij b] at p'
  exact ⟨r + s, by omega, p'.join (A.inc_walk q)⟩

/-- Transmission from any child port whose label differs from the
    destination, including a port shared with another starting child. -/
theorem port_route {R : ℕ} {T : B → B} (h : A.Transmits T R)
    (ht : T = id ∨ T = A.flip) {i a j : I} (haj : a ≠ j)
    (hij : i ≠ j) (b : B) :
    Within A.graph (2 * R) (A.inc i (A.port i a b)) (A.outer j (A.flip b)) := by
  have he : T (A.flip (T b)) = A.flip b := by
    rcases ht with ht | ht
    · subst T
      rfl
    · subst T
      exact A.twice (A.flip b)
  rw [← he]
  exact A.within_of_via (b := T b) hij
    ⟨h i a j haj b, h j i j hij (A.flip (T b))⟩

/-- The two starts at a junction jointly give every output whenever
    the two possible bits are b and its flip. -/
theorem junction_access {R : ℕ} {T : B → B} (h : A.Transmits T R)
    (ht : T = id ∨ T = A.flip) {i a j : I} (hia : i ≠ a)
    (hij : i ≠ j) (haj : a ≠ j) (b : B)
    (hbits : ∀ c, c = b ∨ c = A.flip b) :
    ∀ c, Within A.graph (2 * R) (A.inc i (A.port i a b)) (A.outer j c) := by
  intro c
  rcases hbits c with he | he
  · subst c
    rw [A.junction hia b]
    have hp := A.port_route h ht hij haj (A.flip b)
    rw [A.twice] at hp
    exact hp
  · subst c
    exact A.port_route h ht haj hij b

/-- Both outputs in the starting child suffice to access both outputs
    after a transmitting final segment. -/
theorem extend_access {R : ℕ} {T : B → B} (h : A.Transmits T R)
    (ht : Function.Surjective T) {i j : I} (hij : i ≠ j) {x : V}
    (hx : ∀ b, Within (A.child i) R x (A.port i j b)) :
    ∀ c, Within A.graph (2 * R) (A.inc i x) (A.outer j c) := by
  intro c
  obtain ⟨d, hd⟩ := ht c
  subst c
  apply A.within_of_via (b := A.flip d) hij
  refine ⟨hx _, ?_⟩
  rw [A.twice]
  exact h j i j hij d

theorem flexible_first {R : ℕ} {T : B → B} (h : A.Transmits T R)
    (ht : Function.Surjective T) {i j : I} (hij : i ≠ j)
    (hf : Flexible (A.child i) R (A.port i i) (A.port i j)) :
    Flexible A.graph (2 * R) (A.outer i) (A.outer j) := by
  intro b c
  exact A.extend_access h ht hij (hf b) c

theorem flexible_last {R : ℕ} {T : B → B} (h : A.Transmits T R)
    {i j : I} (hij : i ≠ j)
    (hf : Flexible (A.child j) R (A.port j i) (A.port j j)) :
    Flexible A.graph (2 * R) (A.outer i) (A.outer j) := by
  intro b c
  exact A.within_of_via (b := T b) hij
    ⟨h i i j hij b, hf (A.flip (T b)) c⟩

end ActualRoutes

/-! Detour exclusions. The first two changes of child are recorded
    explicitly. The remaining optimal suffix includes the possibility
    of arbitrarily many further changes. -/

section Exclusions

variable (S : Assembly I W Unit)

def NoDetour (R : ℕ) (i : I) (x : W) (j : I) : Prop :=
  ∀ l k r s t, i ≠ l → l ≠ k → i ≠ k → 0 < r →
    Walk (S.child i).Adj x (S.port i l ()) r →
    S.Segment l i k s → S.Optimal k (S.port k l ()) j t →
    r + s + t ≤ 2 * R → False

structure Clear (R : ℕ) (i : I) (x : W) (j : I) : Prop where
  distinct : i ≠ j
  first_full : ∀ r, Walk (S.child i).Adj x (S.port i j ()) r → R ≤ r
  last_full : ∀ s, S.Segment j i j s → R ≤ s
  detour : S.NoDetour R i x j

/-- At radius at least four, it suffices to inspect the labels within
    two steps of the source. A surviving candidate has neither a short
    middle segment nor a short final segment from any such label. -/
theorem no_detour_large {R : ℕ} (hR : 4 ≤ R) (hs : S.Separated R)
    {i j : I} {x : W}
    (avoid : ∀ l, i ≠ l → l ≠ j →
      Within (S.child i) 2 x (S.port i l ()) →
      (∀ s, S.Segment l i j s → R ≤ s) ∧
      (∀ t, S.Segment j l j t → R ≤ t)) :
    S.NoDetour R i x j := by
  intro l k r s t hil hlk hik hr p q htail hcap
  have hs' := hs l i k hik s q
  rcases S.entry_dichotomy hs htail with ⟨he, z⟩ | hlong
  · subst k
    have ht := hs j l j hlk t z
    have hr' : r ≤ 2 := by omega
    obtain ⟨hmid, hend⟩ := avoid l hil hlk ⟨r, hr', p⟩
    have h₁ := hmid s q
    have h₂ := hend t z
    omega
  · omega

/-- Distinct outer labels need no additional detour tests once the
    child radius is at least four. -/
theorem outer_clear {R : ℕ} (hR : 4 ≤ R) (hs : S.Separated R)
    {i j : I} (hij : i ≠ j)
    (hfirst : ∀ r, S.Segment i i j r → R ≤ r)
    (hlast : ∀ s, S.Segment j i j s → R ≤ s) :
    S.Clear R i (S.port i i ()) j := by
  refine ⟨hij, hfirst, hlast, ?_⟩
  apply S.no_detour_large hR hs
  intro l hil _ hw
  obtain ⟨r, hr, p⟩ := hw
  have hlow := hs i i l hil r p
  omega

/-- The first assembly has radius-two children. The first test removes
    entrances reached in two steps. The second excludes a short last
    segment after any remaining possible entrance in three steps. -/
theorem no_detour_two (hs : S.Separated 2) {i j : I} {x : W}
    (early : ∀ l, i ≠ l → l ≠ j →
      (S.child i).Adj x (S.port i l ()) → ¬S.Segment l i j 1)
    (late : ∀ k, k ≠ j →
      ((S.child i).Adj x (S.port i k ()) ∨ S.Segment k i j 1 ∨
        ∃ l, i ≠ l ∧ l ≠ k ∧ (S.child i).Adj x (S.port i l ()) ∧
          S.Segment l i k 1 ∧ S.Segment k l j 1) →
      ¬S.Segment j k j 1) :
    S.NoDetour 2 i x j := by
  intro l k r s t hil hlk hik hr p q htail hcap
  have hs' := hs l i k hik s q
  rcases S.entry_cases hs htail with ⟨he, z⟩ |
    ⟨d, a, b, hkd, hld, ht, ha, z, hnext⟩
  · subst k
    have ht := hs j l j hlk t z
    by_cases her : r = 1
    · subst r
      have e := Walk.one_iff.mp p
      by_cases hes : s = 1
      · subst s
        exact early l hil hlk e q
      · have het : t = 1 := by omega
        subst t
        exact late l hlk (Or.inl e) z
    · have hes : s = 1 := by omega
      have het : t = 1 := by omega
      subst s
      subst t
      exact late l hlk (Or.inr (Or.inl q)) z
  · have hb := S.entry_bound hs hkd hnext
    have her : r = 1 := by omega
    have hes : s = 1 := by omega
    have hea : a = 1 := by omega
    have heb : b = 1 := by omega
    subst r
    subst s
    subst a
    subst b
    rcases S.entry_dichotomy hs hnext with ⟨he, w⟩ | hlong
    · subst d
      exact late k hkd (Or.inr (Or.inr
        ⟨l, hil, hlk, Walk.one_iff.mp p, q, z⟩)) w
    · omega

/-- Every possible starting representation is checked. This covers a
    scalar source at a junction even when the shortest walk chooses
    the other child. -/
theorem clear_lower {R : ℕ} {a : S.Node} {j : I}
    (h : ∀ i x, S.inc i x = a → S.Clear R i x j)
    {m : ℕ} (p : Walk S.graph.Adj a (S.outer j ()) m) : 2 * R ≤ m := by
  let d := hops S.graph.Adj a (S.outer j ())
  have hdm : d ≤ m := hops_le p
  have pw : Walk S.graph.Adj a (S.outer j ()) d := walk_hops ⟨m, p⟩
  have hd : 0 < d := by
    by_contra hn
    have hz : d = 0 := by omega
    rw [hz] at pw
    have he := Walk.zero_iff.mp pw
    exact (h j (S.port j j ()) he.symm).distinct rfl
  obtain ⟨i, x, hx, hlead⟩ := S.start_child pw hd
  have hc := h i x hx
  have hopt : S.Optimal i x j d := by
    refine ⟨hlead, ?_⟩
    rw [hx]
  by_contra hn
  rcases S.optimal_cases hopt with ⟨he, _⟩ |
    ⟨l, r, n, hil, _, hr, hd', q, htail⟩
  · exact hc.distinct he
  rcases S.optimal_cases htail with ⟨he, z⟩ |
    ⟨k, s, t, hlk, hne, _, hn', z, hnext⟩
  · subst l
    have h₁ := hc.first_full r q
    have h₂ := hc.last_full n z
    omega
  · have hik : i ≠ k := by
      intro he
      subst k
      exact hne rfl
    exact hc.detour l k r s t hil hlk hik hr q z hnext (by omega)

end Exclusions

namespace Projection

variable {A : Assembly I V B} {S : Assembly I W Unit}
variable (F : Projection A S)

theorem unit_bit (b : B) : F.bit b = () := Subsingleton.elim _ _

theorem port_unit (i j : I) (b : B) :
    F.f i (A.port i j b) = S.port i j () := by
  rw [F.port_map, F.unit_bit]

theorem outer_unit (i : I) (b : B) :
    F.send (A.outer i b) = S.outer i () := by
  rw [F.send_outer, F.unit_bit]

/-- No ordinary vertex of a child maps to a boundary label. -/
def ReflectsPorts : Prop :=
  ∀ i x j, F.f i x = S.port i j () → ∃ b, x = A.port i j b

/-- Scalar starting children lift to actual starting children. This
    assertion needs reflection of ports as well as edge projection. -/
theorem lift_start (hf : F.ReflectsPorts) {i : I} {z : W} {a : A.Node}
    (h : S.inc i z = F.send a) :
    ∃ x, A.inc i x = a ∧ F.f i x = z := by
  obtain ⟨⟨g, u⟩, hu⟩ := A.cover a
  change A.inc g u = a at hu
  subst a
  rw [F.send_inc] at h
  by_cases he : i = g
  · subst g
    exact ⟨u, rfl, (S.inc_injective i h).symm⟩
  obtain ⟨b, hz, hv⟩ := S.meet he h
  cases b
  have heflip : S.flip () = () := Subsingleton.elim _ _
  rw [heflip] at hv
  obtain ⟨d, hd⟩ := hf g u i hv
  subst u
  exact ⟨A.port i g (A.flip d), (A.junction (Ne.symm he) d).symm,
    (F.port_unit i g (A.flip d)).trans hz.symm⟩

/-- Reflection of the outer ports propagates through the quotient. -/
theorem reflect_outer (hf : F.ReflectsPorts) {a : A.Node} {j : I}
    (h : F.send a = S.outer j ()) : ∃ b, a = A.outer j b := by
  obtain ⟨⟨i, x⟩, hx⟩ := A.cover a
  change A.inc i x = a at hx
  subst a
  rw [F.send_inc] at h
  obtain ⟨he, hp⟩ := S.outer_preimage h
  subst i
  obtain ⟨b, hb⟩ := hf j x j hp
  subst x
  exact ⟨b, rfl⟩

def Ready (R : ℕ) (a : A.Node) (j : I) : Prop :=
  ∀ i x, S.inc i x = F.send a → S.Clear R i x j

theorem ready_of_starts (hf : F.ReflectsPorts) {R : ℕ} {a : A.Node} {j : I}
    (h : ∀ i x, A.inc i x = a → S.Clear R i (F.f i x) j) :
    F.Ready R a j := by
  intro i z hz
  obtain ⟨x, hx, he⟩ := F.lift_start hf hz
  subst z
  exact h i x hx

theorem ready_outer {R : ℕ} {i j : I} {b : B}
    (h : S.Clear R i (S.port i i ()) j) : F.Ready R (A.outer i b) j := by
  intro l x hx
  rw [F.outer_unit] at hx
  obtain ⟨he, hp⟩ := S.outer_preimage hx
  subst l
  subst x
  exact h

theorem map_local {i : I} {x y : V} {m : ℕ}
    (p : Walk (A.child i).Adj x y m) :
    Walk (S.child i).Adj (F.f i x) (F.f i y) m := by
  induction p with
  | nil => exact Walk.nil _
  | cons e _ ih => exact Walk.cons (F.map_edge e) ih

theorem map_to_port {i j : I} {x : V} {b : B} {m : ℕ}
    (p : Walk (A.child i).Adj x (A.port i j b) m) :
    Walk (S.child i).Adj (F.f i x) (S.port i j ()) m := by
  have hp := F.map_local p
  rw [F.port_unit] at hp
  exact hp

include F in
theorem map_segment {i a j : I} {b c : B} {m : ℕ}
    (p : Walk (A.child i).Adj (A.port i a b) (A.port i j c) m) :
    S.Segment i a j m := by
  have hp := F.map_to_port p
  rw [F.port_unit] at hp
  exact hp

include F in
theorem map_leads {i a j : I} {b c : B} {m : ℕ}
    (h : A.Leads i (A.port i a b) (A.outer j c) m) :
    S.Leads i (S.port i a ()) (S.outer j ()) m := by
  obtain ⟨y, n, e, p, hm⟩ := h
  have e' := F.map_edge e
  rw [F.port_unit] at e'
  have p' := F.send_walk p
  rw [F.send_inc, F.outer_unit] at p'
  exact ⟨F.f i y, n, e', p', hm⟩

/-- Decomposition retaining the actual first neighbor y. In the second
    case the first two changes have been made and the suffix projects
    to an optimal scalar walk. -/
theorem marked_cases {i j : I} {x y : V} {c : B} {m : ℕ}
    (hij : i ≠ j) (e : (A.child i).Adj x y)
    (p : Walk A.graph.Adj (A.inc i y) (A.outer j c) m)
    (hmin : m + 1 ≤ hops S.graph.Adj (S.inc i (F.f i x)) (S.outer j ())) :
    (∃ b r s, m = r + s ∧
      Walk (A.child i).Adj y (A.port i j b) r ∧
      Walk (A.child j).Adj (A.port j i (A.flip b)) (A.port j j c) s) ∨
    (∃ l k b r s t, i ≠ l ∧ l ≠ k ∧ i ≠ k ∧ m = r + s + t ∧
      Walk (A.child i).Adj y (A.port i l b) r ∧
      S.Segment l i k s ∧ S.Optimal k (S.port k l ()) j t) := by
  rcases A.decompose p (i := i) (x := y) rfl with ⟨z, hz, _⟩ |
    ⟨l, b, r, n, hil, hm, q, ht⟩
  · exact (hij (A.outer_preimage hz).1).elim
  have q' := F.map_to_port (Walk.cons e q)
  have ht' := F.map_leads ht
  have htail := (S.optimal_suffix hil (Nat.succ_pos r) q' ht' (by omega)).2
  rcases A.leads_cases ht with ⟨he, z⟩ |
    ⟨k, d, s, t, hlk, hs, hn, z, hnext⟩
  · subst l
    exact Or.inl ⟨b, r, n, hm, q, z⟩
  · have z' : Walk (S.child l).Adj (S.port l i ()) (S.port l k ()) s :=
      F.map_segment z
    have hbound := htail.2
    obtain ⟨hne, ho⟩ := S.optimal_suffix hlk hs z' (F.map_leads hnext)
      (by omega)
    have hik : i ≠ k := by
      intro he
      subst k
      exact hne rfl
    exact Or.inr ⟨l, k, b, r, s, t, hil, hlk, hik, by omega, q, z', ho⟩

/-- The actual short-route test used for overlap bounds. After very
    short scalar destinations have been removed, a short first segment
    must be an actual walk. In the nondirect case the marked neighbor
    itself must be an actual port at the first junction. -/
theorem marked_short {R : ℕ} (hR : 2 ≤ R) (hs : S.Separated R)
    {i j : I} {x y : V} {c : B} {m : ℕ}
    (hij : i ≠ j) (e : (A.child i).Adj x y)
    (p : Walk A.graph.Adj (A.inc i y) (A.outer j c) m)
    (hm : m + 1 < 2 * R)
    (hlow : 2 * R ≤ hops S.graph.Adj (S.inc i (F.f i x)) (S.outer j ()) + 1) :
    (∃ b r, r + 1 < R ∧ Walk (A.child i).Adj y (A.port i j b) r) ∨
    (∃ s, s < R ∧ S.Segment j i j s) ∨
    (∃ l b, i ≠ l ∧ l ≠ j ∧ y = A.port i l b ∧
      S.Segment l i j (R - 1) ∧ S.Segment j l j (R - 1)) := by
  rcases F.marked_cases hij e p (by omega) with ⟨b, r, s, he, q, z⟩ |
    ⟨l, k, b, r, s, t, hil, hlk, hik, he, q, z, htail⟩
  · by_cases hr : r + 1 < R
    · exact Or.inl ⟨b, r, hr, q⟩
    · exact Or.inr (Or.inl ⟨s, by omega, F.map_segment z⟩)
  · have hs' := hs l i k hik s z
    rcases S.entry_dichotomy hs htail with ⟨hkj, w⟩ | hlong
    · subst k
      have ht := hs j l j hlk t w
      have er : r = 0 := by omega
      have es : s = R - 1 := by omega
      have et : t = R - 1 := by omega
      rw [er] at q
      rw [es] at z
      rw [et] at w
      exact Or.inr (Or.inr ⟨l, b, hil, hlk, Walk.zero_iff.mp q, z, w⟩)
    · omega

/-- At a retained destination every actual walk within the doubled
    radius is direct, has full length, and has two full segments. The
    first edge is kept explicitly for the forcing argument. -/
theorem marked_direct {R : ℕ} {i j : I} {x y : V} {c : B} {m : ℕ}
    (h : F.Ready R (A.inc i x) j) (e : (A.child i).Adj x y)
    (p : Walk A.graph.Adj (A.inc i y) (A.outer j c) m)
    (hm : m + 1 ≤ 2 * R) :
    m + 1 = 2 * R ∧ ∃ b r, r + 1 = R ∧
      Walk (A.child i).Adj y (A.port i j b) r ∧
      Walk (A.child j).Adj (A.port j i (A.flip b)) (A.port j j c) R := by
  have hc := h i (F.f i x) (F.send_inc i x).symm
  have pw := F.send_walk (Walk.cons (A.inc_adj e) p)
  rw [F.outer_unit] at pw
  have hrch : Reach S.graph.Adj (F.send (A.inc i x)) (S.outer j ()) :=
    ⟨m + 1, pw⟩
  have hlower := S.clear_lower (R := R) (a := F.send (A.inc i x))
    (j := j) h (walk_hops hrch)
  rw [F.send_inc] at hlower
  have hmin := hm.trans hlower
  rcases F.marked_cases hc.distinct e p hmin with ⟨b, r, s, he, q, z⟩ |
    ⟨l, k, b, r, s, t, hil, hlk, hik, he, q, z, htail⟩
  · have hr := hc.first_full (r + 1) (F.map_to_port (Walk.cons e q))
    have hs := hc.last_full s (F.map_segment z)
    have es : s = R := by omega
    subst s
    exact ⟨by omega, b, r, by omega, q, z⟩
  · exact (hc.detour l k (r + 1) s t hil hlk hik (Nat.succ_pos r)
      (F.map_to_port (Walk.cons e q)) z htail (by omega)).elim

/-- An unmarked actual route within the radius has a direct
    representation with the actual bit at the junction. -/
theorem direct_via {R : ℕ} {a : A.Node} {j : I} {c : B}
    (h : F.Ready R a j) (hw : Within A.graph (2 * R) a (A.outer j c)) :
    ∃ i x b, A.inc i x = a ∧ A.Via R i x j c b := by
  obtain ⟨m, hm, p⟩ := hw
  have hpos : 0 < m := by
    by_contra hn
    have hz : m = 0 := by omega
    subst m
    have he := Walk.zero_iff.mp p
    have ha : S.inc j (S.port j j ()) = F.send a := by
      rw [he, F.outer_unit]
      rfl
    exact (h j (S.port j j ()) ha).distinct rfl
  obtain ⟨i, x, hx, y, n, e, q, he⟩ := A.start_child p hpos
  subst a
  subst m
  obtain ⟨_, b, r, hr, z, w⟩ := F.marked_direct h e q hm
  exact ⟨i, x, b, rfl, ⟨r + 1, hr.le, Walk.cons e z⟩, ⟨R, le_rfl, w⟩⟩

/-- A full accessible destination has exactly the claimed scalar
    distance. This is the scalar-distance requirement of a retained
    first-edge list. -/
theorem full_scalar_distance {R : ℕ} {a : A.Node} {j : I} {c : B}
    (h : F.Ready R a j) (hw : Within A.graph (2 * R) a (A.outer j c)) :
    hops S.graph.Adj (F.send a) (S.outer j ()) = 2 * R := by
  obtain ⟨m, hm, p⟩ := hw
  have q := F.send_walk p
  rw [F.outer_unit] at q
  have hr : Reach S.graph.Adj (F.send a) (S.outer j ()) := ⟨m, q⟩
  exact Nat.le_antisymm ((hops_le q).trans hm)
    (S.clear_lower (R := R) (a := F.send a) (j := j) h (walk_hops hr))

/-- If a direct route to the specified output must start in g and use
    bit d there, the forced first edge of that child survives. -/
theorem first_of_unique {R : ℕ} {g j : I} {u v : V} {c d : B}
    (h : F.Ready R (A.inc g u) j)
    (hf : FirstStep (A.child g) R u v (A.port g j d))
    (unique : ∀ i x b, A.inc i x = A.inc g u → A.Via R i x j c b →
      i = g ∧ b = d) :
    FirstStep A.graph (2 * R) (A.inc g u) (A.inc g v) (A.outer j c) := by
  intro z m e p hm
  obtain ⟨i, x, y, hx, hy, ex⟩ := e
  rw [← hy] at p
  have hready : F.Ready R (A.inc i x) j := by
    rw [hx]
    exact h
  obtain ⟨_, b, r, hr, q, w⟩ := F.marked_direct hready ex p hm.le
  have hvia : A.Via R i x j c b :=
    ⟨⟨r + 1, hr.le, Walk.cons ex q⟩, ⟨R, le_rfl, w⟩⟩
  obtain ⟨hi, hb⟩ := unique i x b hx hvia
  subst i
  subst b
  have hxu := A.inc_injective g hx
  subst x
  exact hy.symm.trans (congrArg (A.inc g) (hf y r ex q hr))

/-- For a source with a single starting child the last transition
    uniquely identifies the required child output. -/
theorem first_at_single {R : ℕ} {g j : I} {u v : V} {d : B} {T : B → B}
    (ht : Function.Injective T) (h : F.Ready R (A.inc g u) j)
    (alone : ∀ i x, A.inc i x = A.inc g u → i = g)
    (hend : BitRule (A.child j) R (A.port j g) (A.port j j) T)
    (hf : FirstStep (A.child g) R u v (A.port g j d)) :
    FirstStep A.graph (2 * R) (A.inc g u) (A.inc g v)
      (A.outer j (T (A.flip d))) := by
  apply F.first_of_unique h hf
  intro i x b hx hv
  have hi := alone i x hx
  subst i
  have he := hend _ _ hv.2
  exact ⟨rfl, A.flip_injective (ht he.symm)⟩

/-- A junction source has a second starting child. Its initial bit is
    flipped. The transmitting rule there and in the destination child
    excludes the competing output. -/
theorem first_at_join {R : ℕ} {g a j : I} {v : V} {b : B} {T : B → B}
    (hga : g ≠ a) (hbit : b ≠ A.flip b) (ht : Function.Injective T)
    (h : F.Ready R (A.inc g (A.port g a b)) j)
    (halt : BitRule (A.child a) R (A.port a g) (A.port a j) T)
    (hend : ∀ i, i = g ∨ i = a →
      BitRule (A.child j) R (A.port j i) (A.port j j) T)
    (hf : FirstStep (A.child g) R (A.port g a b) v (A.port g j (T b))) :
    FirstStep A.graph (2 * R) (A.inc g (A.port g a b)) (A.inc g v)
      (A.outer j (T (A.flip (T b)))) := by
  apply F.first_of_unique h hf
  intro i x c hx hv
  by_cases hi : i = g
  · subst i
    have he := hend g (Or.inl rfl) _ _ hv.2
    exact ⟨rfl, A.flip_injective (ht he.symm)⟩
  · obtain ⟨d, hd, hx'⟩ := A.meet (Ne.symm hi) hx.symm
    obtain ⟨hai, hbd⟩ := A.sepPort hd
    subst i
    subst d
    subst x
    have he := hend a (Or.inr rfl) _ _ hv.2
    have hc : T b = c := A.flip_injective (ht he)
    have hc' : c = T (A.flip b) := halt _ _ hv.1
    exact (hbit (ht (hc.trans hc'))).elim

/-- At an outer port the first segment alone can force the edge for
    either final output. This permits a flexible second segment in the
    last assembly of the proposed construction. -/
theorem first_at_outer {R : ℕ} {g j : I} {v : V} {b : B} {T : B → B}
    (h : F.Ready R (A.outer g b) j)
    (hstart : BitRule (A.child g) R (A.port g g) (A.port g j) T)
    (hf : FirstStep (A.child g) R (A.port g g b) v (A.port g j (T b)))
    (c : B) :
    FirstStep A.graph (2 * R) (A.outer g b) (A.inc g v) (A.outer j c) := by
  apply F.first_of_unique (u := A.port g g b) h hf
  intro i x d hx hv
  obtain ⟨hi, hx'⟩ := A.outer_preimage (j := g) (b := b) hx
  subst i
  subst x
  exact ⟨rfl, hstart _ _ hv.1⟩

include F in
/-- Two full transitions with unique outputs give a unique output in
    the parent, provided the scalar detour tests have succeeded. -/
theorem outer_rule {R : ℕ} {i j : I} {T U : B → B}
    (h : S.Clear R i (S.port i i ()) j)
    (hfirst : BitRule (A.child i) R (A.port i i) (A.port i j) T)
    (hlast : BitRule (A.child j) R (A.port j i) (A.port j j) U) :
    BitRule A.graph (2 * R) (A.outer i) (A.outer j)
      (fun b => U (A.flip (T b))) := by
  intro b c hw
  obtain ⟨g, x, d, hx, hv⟩ := F.direct_via (F.ready_outer (b := b) h) hw
  obtain ⟨hg, hx'⟩ := A.outer_preimage hx
  subst g
  subst x
  have hd := hfirst _ _ hv.1
  have hc := hlast _ _ hv.2
  rw [hd] at hc
  exact hc

end Projection

end Assembly

namespace Base

variable {K : Type*} [Field K] {S : Set K} {I : Type*}

theorem join_reflects_ports (σ : I → Bool → I ≃ Label S) :
    (joinProjection σ).ReflectsPorts := by
  intro i x j h
  change collapse (σ i) x = .inl j at h
  exact ⟨x.1, eq_boundary_of_collapse (σ i) h⟩

/-- The identity transmission rule in a base layer also excludes all
    other outputs at radius two, independently of the permutations. -/
theorem base_bit_rule (σ : I → Bool → I ≃ Label S) (i a j : I) :
    BitRule ((actualJoin σ).child i) 2
      ((actualJoin σ).port i a) ((actualJoin σ).port i j) id := by
  intro b c hw
  obtain ⟨m, hm, p⟩ := hw
  by_contra hne
  have hbc : b ≠ c := fun he => hne he.symm
  exact opposite_ports hbc (σ i b a) (σ i c j) hm p

theorem base_join_access (σ : I → Bool → I ≃ Label S)
    {i a j : I} (hia : i ≠ a) (hij : i ≠ j) (haj : a ≠ j) (b c : Bool) :
    Within (actualJoin σ).graph 4
      ((actualJoin σ).inc i ((actualJoin σ).port i a b))
      ((actualJoin σ).outer j c) := by
  apply (actualJoin σ).junction_access (base_transmits σ) (Or.inl rfl)
    hia hij haj b _ c
  intro d
  change d = b ∨ d = (!b)
  cases b <;> cases d <;> simp

theorem base_ordinary_access (σ : I → Bool → I ≃ Label S)
    {i j : I} (hij : i ≠ j) {x : Vertex S} (ho : Ordinary x.2) (c : Bool) :
    Within (actualJoin σ).graph 4 ((actualJoin σ).inc i x)
      ((actualJoin σ).outer j c) := by
  apply (actualJoin σ).extend_access (base_transmits σ)
    (fun d => ⟨d, rfl⟩) hij _ c
  intro b
  exact (to_node_two_iff (x := x) (b := b) (p := σ i b j)).mpr (Or.inr ho)

/-- A base edge yields a forced first edge in the first assembly on
    every adjacent-port position that passes all scalar route tests.
    No assumption of equilibrium of a child is used. -/
theorem join_forced_first [Fintype K] (σ : I → Bool → I ≃ Label S)
    {g j : I} {x y : Vertex S} (e : (graph S).Adj x y)
    (hj : j ∈ near (σ g) y)
    (h : (joinProjection σ).Ready 2 ((actualJoin σ).inc g x) j) :
    FirstStep (actualJoin σ).graph 4 ((actualJoin σ).inc g x)
      ((actualJoin σ).inc g y) ((actualJoin σ).outer j (!y.1)) := by
  have hc := h g ((joinProjection σ).f g x)
    ((joinProjection σ).send_inc g x).symm
  have hd : hops (scalarGraph (σ g)).Adj (collapse (σ g) x) (.inl j) = 2 := by
    apply Nat.le_antisymm (scalar_cap (σ g) x j)
    exact hc.first_full _ (walk_hops (scalar_reach_label (σ g) x j))
  have hf : FirstStep ((actualJoin σ).child g) 2 x y
      ((actualJoin σ).port g j y.1) := forced_first (σ g) e hj hd
  by_cases hu : ∃ a b, g ≠ a ∧ x = (actualJoin σ).port g a b
  · obtain ⟨a, b, hga, hx⟩ := hu
    subst x
    have hb : y.1 = b := (adj_node_iff.mp ((graph S).symm e)).1
    rw [hb] at hf ⊢
    have hneq : b ≠ (actualJoin σ).flip b := by
      change b ≠ (!b)
      cases b <;> simp
    exact (joinProjection σ).first_at_join (T := id) hga hneq
      (fun _ _ he => he) h (base_bit_rule σ a g j)
      (fun i _ => base_bit_rule σ j i j) hf
  · have alone : ∀ i z, (actualJoin σ).inc i z = (actualJoin σ).inc g x → i = g := by
      intro i z hz
      by_contra hi
      obtain ⟨b, hx, _⟩ := (actualJoin σ).meet (Ne.symm hi) hz.symm
      exact hu ⟨i, b, Ne.symm hi, hx⟩
    exact (joinProjection σ).first_at_single (T := id)
      (fun _ _ he => he) h alone (base_bit_rule σ j g j) hf

end Base

end

end FE207



namespace FE207

open scoped Classical

noncomputable section

/-! Counting by covers. All cardinalities count actual vertices unless
    the underlying type is explicitly a scalar vertex type. -/

section TallyLemmas

variable {α β : Type*} [Fintype α] [Fintype β]

theorem tally_as_sum (P : α → Prop) :
    tally P = ∑ x : α, if P x then (1 : ℕ) else 0 := by
  rw [sum_test, Nat.mul_one]

theorem tally_mono {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    tally P ≤ tally Q := by
  rw [tally_counted, tally_counted]
  apply Finset.card_le_card
  intro x hx
  rw [mem_counted] at hx ⊢
  exact h x hx

theorem tally_le_card (P : α → Prop) : tally P ≤ Fintype.card α := by
  rw [tally_counted]
  exact (Finset.card_le_univ _)

theorem tally_le_one {P : α → Prop}
    (h : ∀ x y, P x → P y → x = y) : tally P ≤ 1 := by
  rw [tally_counted]
  apply Finset.card_le_one.mpr
  intro x hx y hy
  rw [mem_counted] at hx hy
  exact h x y hx hy

theorem tally_or_le (P Q : α → Prop) :
    tally (fun x => P x ∨ Q x) ≤ tally P + tally Q := by
  have hs : counted (fun x => P x ∨ Q x) ⊆ counted P ∪ counted Q := by
    intro x hx
    rw [mem_counted] at hx
    rw [Finset.mem_union, mem_counted, mem_counted]
    exact hx
  rw [tally_counted, tally_counted, tally_counted]
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem tally_comm (P : α → β → Prop) :
    (∑ x : α, tally (P x)) = ∑ y : β, tally (fun x => P x y) := by
  simp only [tally_as_sum]
  rw [Finset.sum_comm]

/-- Each counted object has a representative in the indicated set.
    Duplicated representatives are harmless for this upper bound. -/
theorem tally_image_le {P : α → Prop} {Q : β → Prop} (f : β → α)
    (h : ∀ x, P x → ∃ y, f y = x ∧ Q y) : tally P ≤ tally Q := by
  have hs : counted P ⊆ (counted Q).image f := by
    intro x hx
    rw [mem_counted] at hx
    obtain ⟨y, hy, hq⟩ := h x hx
    exact Finset.mem_image.mpr ⟨y, mem_counted.mpr hq, hy⟩
  rw [tally_counted, tally_counted]
  exact (Finset.card_le_card hs).trans Finset.card_image_le

/-- A cover by at most `tally T` sets of size at most n. The sets may
    overlap and the covering index may depend on the object. -/
theorem tally_cover {P : α → Prop} {n : ℕ} (T : β → Prop)
    (Q : β → α → Prop)
    (h : ∀ x, P x → ∃ i, T i ∧ Q i x)
    (hb : ∀ i, T i → tally (Q i) ≤ n) :
    tally P ≤ tally T * n := by
  let U : β → α → Prop := fun i x => T i ∧ Q i x
  calc
    tally P ≤ ∑ x : α, tally (fun i => U i x) := by
      rw [tally_as_sum P]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : P x
      · rw [ite_eq_left hx, tally_counted]
        obtain ⟨i, hi, hq⟩ := h x hx
        exact Finset.card_pos.mpr ⟨i, mem_counted.mpr ⟨hi, hq⟩⟩
      · rw [ite_eq_right hx]
        exact Nat.zero_le _
    _ = ∑ i : β, tally (U i) := (tally_comm U).symm
    _ ≤ ∑ i : β, if T i then n else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : T i
      · rw [ite_eq_left hi]
        exact (tally_mono (P := U i) (Q := Q i)
          (fun _ hx => hx.2)).trans (hb i hi)
      · rw [ite_eq_right hi]
        simp [tally, U, hi]
    _ = tally T * n := sum_test T n

/-- Count pairs whose first coordinate lies in a small set and whose
    second-coordinate fibers are uniformly bounded. -/
theorem tally_mask_bound {P : α × β → Prop} {b n : ℕ} (T : α → Prop)
    (ht : tally T ≤ b) (h : ∀ i x, P (i, x) → T i)
    (hb : ∀ i, tally (fun x => P (i, x)) ≤ n) :
    tally P ≤ b * n := by
  let Q : α → α × β → Prop := fun i z => z.1 = i ∧ P z
  refine le_trans (tally_cover (P := P) (n := n) T Q ?_ ?_)
    (Nat.mul_le_mul_right n ht)
  · rintro ⟨i, x⟩ hx
    exact ⟨i, h i x hx, rfl, hx⟩
  · intro i _
    refine le_trans (tally_image_le (P := Q i)
      (Q := fun x : β => P (i, x)) (fun x => (i, x)) ?_) (hb i)
    rintro ⟨j, x⟩ ⟨he, hx⟩
    change j = i at he
    subst j
    exact ⟨x, rfl, hx⟩

theorem tally_matrix_bound {P : α × β → Prop} {n : ℕ}
    (hb : ∀ i, tally (fun x => P (i, x)) ≤ n) :
    tally P ≤ Fintype.card α * n := by
  exact tally_mask_bound (P := P) (fun _ : α => True)
    (tally_le_card _) (fun _ _ _ => True.intro) hb

theorem tally_fixed_index (j : α) :
    tally (fun p : α × β => p.1 = j) ≤ Fintype.card β := by
  refine le_trans (tally_image_le (Q := fun _ : β => True)
    (fun x => (j, x)) ?_) (tally_le_card _)
  rintro ⟨i, x⟩ hi
  change i = j at hi
  subst i
  exact ⟨x, rfl, True.intro⟩

end TallyLemmas

/-- An actual walk strictly below the specified threshold. This
    formulation also works without any connectivity hypothesis. -/
def Shorter {V : Type*} (G : SimpleGraph V) (r : ℕ) (x y : V) : Prop :=
  ∃ m, m < r ∧ Walk G.Adj x y m

theorem shorter_iff_hops {V : Type*} {G : SimpleGraph V} {x y : V} {r : ℕ}
    (h : Reach G.Adj x y) : Shorter G r x y ↔ hops G.Adj x y < r := by
  constructor
  · rintro ⟨m, hm, p⟩
    exact lt_of_le_of_lt (hops_le p) hm
  · intro hd
    exact ⟨_, hd, walk_hops h⟩

theorem Shorter.reverse {V : Type*} {G : SimpleGraph V} {x y : V} {r : ℕ}
    (h : Shorter G r x y) : Shorter G r y x := by
  obtain ⟨m, hm, p⟩ := h
  exact ⟨m, hm, Walk.reversed (G := G) p⟩

namespace Assembly

variable {I V W B : Type*}

section Multiplicity

variable (A : Assembly I V B)

theorem pair_eq_of_index {p z : I × V} (h : p.1 = z.1)
    (he : A.inc p.1 p.2 = A.inc z.1 z.2) : p = z := by
  rw [← h] at he
  exact Prod.ext h (A.inc_injective _ he)

variable [Fintype I] [Fintype V]

/-- There are at most two local representatives, even when the number
    of children is large. -/
theorem start_count (a : A.Node) :
    tally (fun p : I × V => A.inc p.1 p.2 = a) ≤ 2 := by
  obtain ⟨p, hp⟩ := A.cover a
  change A.inc p.1 p.2 = a at hp
  let T := counted (fun z : I × V => A.inc z.1 z.2 = a)
  have hne : ∀ z ∈ T, z ∉ ({p} : Finset (I × V)) → p.1 ≠ z.1 := by
    intro z hz hn he
    have hz' : A.inc z.1 z.2 = a :=
      (mem_counted (P := fun q : I × V => A.inc q.1 q.2 = a) (a := z)).mp hz
    have hzp := A.pair_eq_of_index he (hp.trans hz'.symm)
    exact hn (Finset.mem_singleton.mpr hzp.symm)
  have hmiss : T.card ≤ ({p} : Finset (I × V)).card + 1 := by
    apply card_le_add_one_of_misses
    intro x hx hnx y hy hny
    have hx' : A.inc x.1 x.2 = a :=
      (mem_counted (P := fun q : I × V => A.inc q.1 q.2 = a) (a := x)).mp hx
    have hy' : A.inc y.1 y.2 = a :=
      (mem_counted (P := fun q : I × V => A.inc q.1 q.2 = a) (a := y)).mp hy
    have hij := A.two_children (hne x hx hnx) (hne y hy hny)
      (hp.trans hx'.symm) (hp.trans hy'.symm)
    exact A.pair_eq_of_index hij (hx'.trans hy'.symm)
  rw [tally_counted]
  simpa only [Finset.card_singleton] using hmiss

/-- Size lost by identifying vertices is bounded by the same factor
    that controls the number of possible starting representations. -/
theorem node_card_lower [Fintype A.Node] :
    Fintype.card I * Fintype.card V ≤ 2 * Fintype.card A.Node := by
  let U : I × V → A.Node → Prop := fun p a => A.inc p.1 p.2 = a
  calc
    Fintype.card I * Fintype.card V = ∑ _ : I × V, (1 : ℕ) := by
      simp [Fintype.card_prod]
    _ ≤ ∑ p : I × V, tally (U p) := by
      apply Finset.sum_le_sum
      intro p _
      rw [tally_counted]
      exact Finset.card_pos.mpr ⟨A.inc p.1 p.2, mem_counted.mpr rfl⟩
    _ = ∑ a : A.Node, tally (fun p => U p a) := tally_comm U
    _ ≤ ∑ _ : A.Node, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro a _
      exact A.start_count a
    _ = 2 * Fintype.card A.Node := by simp [Nat.mul_comm]

/-- A union bound over the starting representations of a fixed
    vertex. This will be used for both rows and overlap counts. -/
theorem tally_starts {α : Type*} [Fintype α] {P : α → Prop} {n : ℕ}
    (a : A.Node) (Q : I → V → α → Prop)
    (h : ∀ j, P j → ∃ i x, A.inc i x = a ∧ Q i x j)
    (hb : ∀ i x, A.inc i x = a → tally (Q i x) ≤ n) :
    tally P ≤ 2 * n := by
  let T : I × V → Prop := fun z => A.inc z.1 z.2 = a
  refine le_trans (tally_cover (P := P) (n := n) T
    (fun z => Q z.1 z.2) ?_ ?_) (Nat.mul_le_mul_right n (A.start_count a))
  · intro j hj
    obtain ⟨i, x, hx, hq⟩ := h j hj
    exact ⟨(i, x), hx, hq⟩
  · rintro ⟨i, x⟩ hx
    exact hb i x hx

end Multiplicity

section ShortPredicates

variable (S : Assembly I W Unit)

/-- A short transition between two positions in a child. -/
def Link (R : ℕ) (i a b : I) : Prop :=
  Shorter (S.child i) R (S.port i a ()) (S.port i b ())

theorem link_reverse {R : ℕ} {i a b : I} (h : S.Link R i a b) :
    S.Link R i b a := Shorter.reverse h

/-- For fixed i, the set of destinations j for which position i is
    short from the reserved label in child j. -/
def InShort (R : ℕ) (i j : I) : Prop := S.Link R j j i

end ShortPredicates

section ActualPredicates

variable (A : Assembly I V B)

def localActual (R : ℕ) (i : I) (x : V) (j : I) : Prop :=
  ∃ b, Shorter (A.child i) R x (A.port i j b)

def parentActual (R : ℕ) (a : A.Node) (j : I) : Prop :=
  ∃ b, Shorter A.graph R a (A.outer j b)

/-- The nondirect alternative for a short actual route retains the
    actual first edge. In particular the opposite bit at a scalar
    vertex cannot silently supply this edge. -/
def actualBypass (S : Assembly I W Unit) (R : ℕ) (i : I) (x : V) (j : I) : Prop :=
  ∃ l b, (A.child i).Adj x (A.port i l b) ∧
    S.Link R l i j ∧ S.InShort R l j

end ActualPredicates

namespace Projection

variable {A : Assembly I V B} {S : Assembly I W Unit} (F : Projection A S)

/-- Child and parent scalar tests, parametrized by actual sources. -/
def localShort (R : ℕ) (i : I) (x : V) (j : I) : Prop :=
  Shorter (S.child i) R (F.f i x) (S.port i j ())

def parentShort (R : ℕ) (a : A.Node) (j : I) : Prop :=
  Shorter S.graph R (F.send a) (S.outer j ())

theorem actual_implies_local {R : ℕ} {i j : I} {x : V}
    (h : A.localActual R i x j) : F.localShort R i x j := by
  obtain ⟨b, m, hm, p⟩ := h
  exact ⟨m, hm, F.map_to_port p⟩

/-- The nondirect short alternative in the scalar route classification. -/
def Bypass (R : ℕ) (i : I) (x : V) (j : I) : Prop :=
  ∃ l, F.localShort 2 i x l ∧ S.Link R l i j ∧ S.InShort R l j

def Cause (R : ℕ) (i : I) (x : V) (j : I) : Prop :=
  i = j ∨ F.localShort R i x j ∨ S.InShort R i j ∨ F.Bypass R i x j

def DeepCause (R : ℕ) (i : I) (x : V) (j : I) : Prop :=
  i = j ∨ F.localShort (R - 1) i x j ∨
    (F.localShort R i x j ∧ S.InShort R i j)

/-- A shortest scalar route selects a genuine actual starting child.
    A very short route must have a very short first segment or two
    short segments. The nondirect alternative cannot be very short. -/
theorem causes {R : ℕ} (hf : F.ReflectsPorts) (hR : 2 ≤ R)
    (hs : S.Separated R) {a : A.Node} {j : I}
    (h : F.parentShort (2 * R) a j) :
    ∃ i x, A.inc i x = a ∧ F.Cause R i x j ∧
      (F.parentShort (2 * R - 1) a j → F.DeepCause R i x j) := by
  obtain ⟨m, hm, p⟩ := h
  let d := hops S.graph.Adj (F.send a) (S.outer j ())
  have hd : d < 2 * R := lt_of_le_of_lt (hops_le p) hm
  have pd : Walk S.graph.Adj (F.send a) (S.outer j ()) d :=
    walk_hops ⟨m, p⟩
  have hv : F.parentShort (2 * R - 1) a j → d < 2 * R - 1 := by
    rintro ⟨n, hn, q⟩
    exact lt_of_le_of_lt (hops_le q) hn
  by_cases hz : d = 0
  · rw [hz] at pd
    have he := Walk.zero_iff.mp pd
    obtain ⟨x, hx, _⟩ := F.lift_start hf (i := j)
      (z := S.port j j ()) (a := a) he.symm
    exact ⟨j, x, hx, Or.inl rfl, fun _ => Or.inl rfl⟩
  obtain ⟨i, z, hz', hl⟩ := S.start_child pd (by omega)
  obtain ⟨x, hx, hfx⟩ := F.lift_start hf hz'
  subst z
  by_cases hij : i = j
  · exact ⟨i, x, hx, Or.inl hij, fun _ => Or.inl hij⟩
  have hopt : S.Optimal i (F.f i x) j d := by
    refine ⟨hl, ?_⟩
    rw [hz']
  rcases S.short_route hR hs hij hopt hd with
    ⟨r, s, he, hshort, q, w⟩ | ⟨he, l, _, _, e, q, w⟩
  · have hlast : s < R → S.InShort R i j := by
      intro hs'
      exact S.link_reverse (R := R) (i := j) (a := i) (b := j) ⟨s, hs', w⟩
    refine ⟨i, x, hx, ?_, ?_⟩
    · rcases hshort with hr | ht
      · exact Or.inr (Or.inl ⟨r, hr, q⟩)
      · exact Or.inr (Or.inr (Or.inl (hlast ht)))
    · intro hdeep
      have hv' := hv hdeep
      have hsep := hs j i j hij s w
      by_cases hr : r < R - 1
      · exact Or.inr (Or.inl ⟨r, hr, q⟩)
      · exact Or.inr (Or.inr ⟨⟨r, by omega, q⟩, hlast (by omega)⟩)
  · refine ⟨i, x, hx, Or.inr (Or.inr (Or.inr ?_)), ?_⟩
    · refine ⟨l, ⟨1, by omega, Walk.one_iff.mpr e⟩,
        ⟨R - 1, by omega, q⟩, ?_⟩
      exact S.link_reverse (R := R) (i := j) (a := l) (b := j)
        ⟨R - 1, by omega, w⟩
    · intro hdeep
      have hv' := hv hdeep
      omega

theorem deep_causes {R : ℕ} (hf : F.ReflectsPorts) (hR : 2 ≤ R)
    (hs : S.Separated R) {a : A.Node} {j : I}
    (h : F.parentShort (2 * R - 1) a j) :
    ∃ i x, A.inc i x = a ∧ F.DeepCause R i x j := by
  obtain ⟨m, hm, p⟩ := h
  obtain ⟨i, x, hx, _, ht⟩ := F.causes hf hR hs (a := a) (j := j)
    ⟨m, by omega, p⟩
  exact ⟨i, x, hx, ht ⟨m, hm, p⟩⟩

/-- The corresponding test for a replacement endpoint. A scalar
    shortcut of two or more units is charged separately. Otherwise
    the actual short walk projects to an optimal scalar walk. -/
theorem actual_causes {R : ℕ} (hR : 2 ≤ R) (hs : S.Separated R)
    {a : A.Node} {j : I} (h : A.parentActual (2 * R) a j) :
    F.parentShort (2 * R - 1) a j ∨
    ∃ i x, A.inc i x = a ∧
      (i = j ∨ A.localActual R i x j ∨ S.InShort R i j ∨
        A.actualBypass S R i x j) := by
  by_cases hv : F.parentShort (2 * R - 1) a j
  · exact Or.inl hv
  right
  obtain ⟨c, m, hm, p⟩ := h
  by_cases hz : m = 0
  · subst m
    have he := Walk.zero_iff.mp p
    exact ⟨j, A.port j j c, he.symm, Or.inl rfl⟩
  obtain ⟨i, x, hx, y, n, e, q, he⟩ := A.start_child p (by omega)
  subst a
  subst m
  refine ⟨i, x, rfl, ?_⟩
  by_cases hij : i = j
  · exact Or.inl hij
  have sp := F.send_walk (Walk.cons (A.inc_adj e) q)
  rw [F.send_inc, F.outer_unit] at sp
  let d := hops S.graph.Adj (S.inc i (F.f i x)) (S.outer j ())
  have hl : 2 * R ≤ d + 1 := by
    by_contra hn
    apply hv
    unfold parentShort
    rw [F.send_inc]
    exact ⟨d, by omega, walk_hops ⟨n + 1, sp⟩⟩
  rcases F.marked_short hR hs hij e q hm hl with
    ⟨b, r, hr, z⟩ | ⟨s, ht, z⟩ | ⟨l, b, _, _, hy, z, w⟩
  · exact Or.inr (Or.inl ⟨b, r + 1, hr, Walk.cons e z⟩)
  · exact Or.inr (Or.inr (Or.inl
      (S.link_reverse (R := R) (i := j) (a := i) (b := j) ⟨s, ht, z⟩)))
  · subst y
    refine Or.inr (Or.inr (Or.inr ⟨l, b, e, ⟨R - 1, by omega, z⟩, ?_⟩))
    exact S.link_reverse (R := R) (i := j) (a := l) (b := j)
      ⟨R - 1, by omega, w⟩

section RowCounts

variable [Fintype I]

/-- The scalar transition bound follows from the row bound by choosing
    any actual representative of the input port. -/
theorem link_bound [Nonempty B] {R b : ℕ}
    (hrow : ∀ i x, tally (F.localShort R i x) ≤ b) :
    ∀ i a, tally (S.Link R i a) ≤ b := by
  intro i a
  obtain ⟨c⟩ := ‹Nonempty B›
  refine le_trans (tally_mono (Q := F.localShort R i (A.port i a c)) ?_)
    (hrow i (A.port i a c))
  intro j hj
  unfold localShort
  rw [F.port_unit]
  exact hj

/-- Separation by at least three prevents one source being within
    one step of two different labels. -/
theorem one_near {R : ℕ} (hR : 4 ≤ R) (hs : S.Separated R)
    (i : I) (x : V) : tally (F.localShort 2 i x) ≤ 1 := by
  apply tally_le_one
  intro a b ha hb
  obtain ⟨m, hm, p⟩ := ha
  obtain ⟨n, hn, q⟩ := hb
  by_contra hab
  have w := (Walk.reversed (G := S.child i) p).join q
  have hlow := hs i a b hab (m + n) w
  omega

/-- For child radius at least four, the nondirect routes add no more
    than a single short transition row per starting child. -/
theorem bypass_large {R b : ℕ} (hR : 4 ≤ R) (hs : S.Separated R)
    (hlink : ∀ i a, tally (S.Link R i a) ≤ b) (i : I) (x : V) :
    tally (F.Bypass R i x) ≤ b := by
  refine le_trans (tally_cover (P := F.Bypass R i x) (n := b)
    (F.localShort 2 i x) (fun l => S.Link R l i) ?_ ?_) ?_
  · rintro j ⟨l, hl, hmid, _⟩
    exact ⟨l, hl, hmid⟩
  · intro l _
    exact hlink l i
  · have h := Nat.mul_le_mul_right b (F.one_near hR hs i x)
    simpa only [one_mul] using h

include F in
/-- On a specified list, the last short segment alone controls the
    nondirect contributions for large radii. -/
theorem actual_bypass_large {R e : ℕ} (hR : 4 ≤ R) (hs : S.Separated R)
    (L : I → Prop)
    (hend : ∀ l, tally (fun j => L j ∧ S.InShort R l j) ≤ e)
    (i : I) (x : V) :
    tally (fun j => L j ∧ A.actualBypass S R i x j) ≤ e := by
  refine le_trans (tally_cover (n := e) (F.localShort 2 i x)
    (fun l j => L j ∧ S.InShort R l j) ?_ ?_) ?_
  · rintro j ⟨hj, l, b, hxy, _, hlast⟩
    have hp := F.map_to_port (Walk.one_iff.mpr hxy)
    exact ⟨l, ⟨1, by omega, hp⟩, hj, hlast⟩
  · intro l _
    exact hend l
  · have h := Nat.mul_le_mul_right e (F.one_near hR hs i x)
    simpa only [one_mul] using h

variable [Fintype V]

/-- The row recurrence separates the random incoming-position tests
    from the deterministic path classification. -/
theorem short_row_count {R b t e : ℕ} (hf : F.ReflectsPorts)
    (hR : 2 ≤ R) (hs : S.Separated R)
    (hrow : ∀ i x, tally (F.localShort R i x) ≤ b)
    (hin : ∀ i, tally (S.InShort R i) ≤ t)
    (hvia : ∀ i x, tally (F.Bypass R i x) ≤ e) (a : A.Node) :
    tally (F.parentShort (2 * R) a) ≤ 2 * (1 + (b + (t + e))) := by
  refine A.tally_starts a (F.Cause R) ?_ ?_
  · intro j hj
    obtain ⟨i, x, hx, hc, _⟩ := F.causes hf hR hs hj
    exact ⟨i, x, hx, hc⟩
  · intro i x _
    unfold Cause
    refine (tally_or_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact tally_le_one (fun _ _ ha hb => ha.symm.trans hb)
    · refine (tally_or_le _ _).trans (Nat.add_le_add (hrow i x) ?_)
      exact (tally_or_le _ _).trans (Nat.add_le_add (hin i) (hvia i x))

theorem very_short_row_count {R v e : ℕ} (hf : F.ReflectsPorts)
    (hR : 2 ≤ R) (hs : S.Separated R)
    (hrow : ∀ i x, tally (F.localShort (R - 1) i x) ≤ v)
    (hinter : ∀ i x, tally (fun j =>
      F.localShort R i x j ∧ S.InShort R i j) ≤ e) (a : A.Node) :
    tally (F.parentShort (2 * R - 1) a) ≤ 2 * (1 + (v + e)) := by
  refine A.tally_starts a (F.DeepCause R) ?_ ?_
  · intro j hj
    exact F.deep_causes hf hR hs hj
  · intro i x _
    unfold DeepCause
    refine (tally_or_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact tally_le_one (fun _ _ ha hb => ha.symm.trans hb)
    · exact (tally_or_le _ _).trans
        (Nat.add_le_add (hrow i x) (hinter i x))

/-- The overlap test applies to any fixed list. The local-actual
    hypothesis can use the inherited overlap bound in the edge's
    child and scalar intersections in every other child. -/
theorem actual_overlap {R v d e t : ℕ} (hR : 2 ≤ R) (hs : S.Separated R)
    (a : A.Node) (L : I → Prop)
    (hv : tally (F.parentShort (2 * R - 1) a) ≤ v)
    (hlocal : ∀ i x, A.inc i x = a →
      tally (fun j => L j ∧ A.localActual R i x j) ≤ d)
    (hend : ∀ i, tally (fun j => L j ∧ S.InShort R i j) ≤ e)
    (hvia : ∀ i x, A.inc i x = a →
      tally (fun j => L j ∧ A.actualBypass S R i x j) ≤ t) :
    tally (fun j => L j ∧ A.parentActual (2 * R) a j) ≤
      v + 2 * (1 + (d + (e + t))) := by
  let Q : I → V → I → Prop := fun i x j =>
    i = j ∨ (L j ∧ A.localActual R i x j) ∨
      (L j ∧ S.InShort R i j) ∨ (L j ∧ A.actualBypass S R i x j)
  let P : I → Prop := fun j => ∃ i x, A.inc i x = a ∧ Q i x j
  have hsub : ∀ j, L j ∧ A.parentActual (2 * R) a j →
      F.parentShort (2 * R - 1) a j ∨ P j := by
    rintro j ⟨hj, hp⟩
    rcases F.actual_causes hR hs hp with hdeep | ⟨i, x, hx, hc⟩
    · exact Or.inl hdeep
    · refine Or.inr ⟨i, x, hx, ?_⟩
      rcases hc with he | hfirst | hlast | hb
      · exact Or.inl he
      · exact Or.inr (Or.inl ⟨hj, hfirst⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hj, hlast⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hj, hb⟩))
  refine (tally_mono hsub).trans ((tally_or_le _ _).trans
    (Nat.add_le_add hv ?_))
  refine A.tally_starts a Q (fun _ hj => hj) ?_
  intro i x hx
  unfold Q
  refine (tally_or_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact tally_le_one (fun _ _ ha hb => ha.symm.trans hb)
  · refine (tally_or_le _ _).trans (Nat.add_le_add (hlocal i x hx) ?_)
    exact (tally_or_le _ _).trans
      (Nat.add_le_add (hend i) (hvia i x hx))

end RowCounts

section ColumnCounts

variable [Fintype I] [Fintype V]

/-- For a fixed destination, each nondirect route first selects one
    of the short incoming positions of that destination. The middle
    transition leaves at most b choices of starting child, and the
    initial step leaves at most u sources within each such child. -/
theorem bypass_column_count {R b u : ℕ}
    (hlink : ∀ i a, tally (S.Link R i a) ≤ b)
    (hnear : ∀ i l, tally (fun x => F.localShort 2 i x l) ≤ u)
    (j : I) :
    tally (fun p : I × V => F.Bypass R p.1 p.2 j) ≤ b * (b * u) := by
  let T : I → Prop := fun l => S.InShort R l j
  let Q : I → I × V → Prop := fun l p =>
    S.Link R l j p.1 ∧ F.localShort 2 p.1 p.2 l
  have ht : tally T ≤ b := hlink j j
  refine le_trans (tally_cover (n := b * u) T Q ?_ ?_)
    (Nat.mul_le_mul_right _ ht)
  · rintro ⟨i, x⟩ ⟨l, hfirst, hmid, hlast⟩
    exact ⟨l, hlast, S.link_reverse hmid, hfirst⟩
  · intro l _
    refine tally_mask_bound (P := Q l) (S.Link R l j) (hlink l j) ?_ ?_
    · intro i x hx
      exact hx.1
    · intro i
      refine le_trans (tally_mono ?_) (hnear i l)
      intro x hx
      exact hx.2

variable [Fintype A.Node]

/-- Absolute short-column bound before dividing by parent order. The
    first term charges the entire destination child, including joins. -/
theorem short_column_count {R b d u : ℕ} (hf : F.ReflectsPorts)
    (hR : 2 ≤ R) (hs : S.Separated R)
    (hlink : ∀ i a, tally (S.Link R i a) ≤ b)
    (hcol : ∀ i j, tally (fun x => F.localShort R i x j) ≤ d)
    (hnear : ∀ i l, tally (fun x => F.localShort 2 i x l) ≤ u)
    (j : I) :
    tally (fun a => F.parentShort (2 * R) a j) ≤
      Fintype.card V + (Fintype.card I * d +
        (b * Fintype.card V + b * (b * u))) := by
  refine le_trans (tally_image_le
    (Q := fun p : I × V => F.Cause R p.1 p.2 j)
    (fun p : I × V => A.inc p.1 p.2) ?_) ?_
  · intro a ha
    obtain ⟨i, x, hx, hc, _⟩ := F.causes hf hR hs ha
    exact ⟨(i, x), hx, hc⟩
  · unfold Cause
    refine (tally_or_le _ _).trans
      (Nat.add_le_add (tally_fixed_index j) ?_)
    refine (tally_or_le _ _).trans (Nat.add_le_add ?_ ?_)
    · apply tally_matrix_bound
      intro i
      exact hcol i j
    · refine (tally_or_le _ _).trans
        (Nat.add_le_add ?_ (F.bypass_column_count hlink hnear j))
      have ht : tally (fun i => S.InShort R i j) ≤ b := hlink j j
      refine tally_mask_bound (fun i => S.InShort R i j) ht ?_ ?_
      · intro i x hx
        exact hx
      · intro i
        exact tally_le_card _

/-- The very short column has no nondirect contribution. Short last
    segments are charged only together with short first segments. -/
theorem very_short_column_count {R b d v : ℕ} (hf : F.ReflectsPorts)
    (hR : 2 ≤ R) (hs : S.Separated R)
    (hlink : ∀ i a, tally (S.Link R i a) ≤ b)
    (hcol : ∀ i j, tally (fun x => F.localShort R i x j) ≤ d)
    (hdeep : ∀ i j, tally (fun x => F.localShort (R - 1) i x j) ≤ v)
    (j : I) :
    tally (fun a => F.parentShort (2 * R - 1) a j) ≤
      Fintype.card V + (Fintype.card I * v + b * d) := by
  refine le_trans (tally_image_le
    (Q := fun p : I × V => F.DeepCause R p.1 p.2 j)
    (fun p : I × V => A.inc p.1 p.2) ?_) ?_
  · intro a ha
    obtain ⟨i, x, hx, hc⟩ := F.deep_causes hf hR hs ha
    exact ⟨(i, x), hx, hc⟩
  · unfold DeepCause
    refine (tally_or_le _ _).trans
      (Nat.add_le_add (tally_fixed_index j) ?_)
    refine (tally_or_le _ _).trans (Nat.add_le_add ?_ ?_)
    · apply tally_matrix_bound
      intro i
      exact hdeep i j
    · have ht : tally (fun i => S.InShort R i j) ≤ b := hlink j j
      refine tally_mask_bound (fun i => S.InShort R i j) ht ?_ ?_
      · intro i x hx
        exact hx.2
      · intro i
        refine le_trans (tally_mono ?_) (hcol i j)
        intro x hx
        exact hx.1

end ColumnCounts

end Projection

end Assembly

/-! Integer normalization of the column estimates. -/

section ColumnArithmetic

theorem scale_card_bound {k n m s d : ℕ} (hn : k * n ≤ 2 * m)
    (hs : s ≤ d * n) : s * k ≤ 2 * d * m := by
  calc
    s * k ≤ d * n * k := Nat.mul_le_mul_right k hs
    _ = d * (k * n) := by ring
    _ ≤ d * (2 * m) := Nat.mul_le_mul_left d hn
    _ = 2 * d * m := by ring

theorem div_scaled_bound {k n e b u : ℕ} (hk : 0 < k)
    (he : b * u ≤ e * k) : b * (u * n / k) ≤ e * n := by
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    k * (b * (u * n / k)) = b * (u * n / k * k) := by ring
    _ ≤ b * (u * n) := Nat.mul_le_mul_left b (Nat.div_mul_le_self _ _)
    _ = b * u * n := by ring
    _ ≤ e * k * n := Nat.mul_le_mul_right n he
    _ = k * (e * n) := by ring

end ColumnArithmetic

namespace Assembly.Projection

variable {I V W B : Type*} {A : Assembly I V B} {S : Assembly I W Unit}
variable (F : Projection A S)
variable [Fintype I] [Fintype V] [Fintype A.Node] [Nonempty B]

/-- A denominator-free form of the short column recurrence. Here e
    can be any integer upper bound on b squared times u divided by k.
    At the first assembly one can take u equal to b. At larger radii
    the very short column bound controls u. -/
theorem scaled_short_column {R b u e : ℕ} (hf : F.ReflectsPorts)
    (hk : 0 < Fintype.card I) (hR : 2 ≤ R) (hs : S.Separated R)
    (hrow : ∀ i x, tally (F.localShort R i x) ≤ b)
    (hcol : ∀ i j, tally (fun x => F.localShort R i x j) * Fintype.card I ≤
      b * Fintype.card V)
    (hnear : ∀ i l, tally (fun x => F.localShort 2 i x l) * Fintype.card I ≤
      u * Fintype.card V)
    (he : b * b * u ≤ e * Fintype.card I) (j : I) :
    tally (fun a => F.parentShort (2 * R) a j) * Fintype.card I ≤
      2 * (1 + 2 * b + e) * Fintype.card A.Node := by
  let n := Fintype.card V
  let k := Fintype.card I
  have hc : ∀ i j, tally (fun x => F.localShort R i x j) ≤ b * n / k := by
    intro i l
    exact (Nat.le_div_iff_mul_le hk).mpr (hcol i l)
  have hu : ∀ i j, tally (fun x => F.localShort 2 i x j) ≤ u * n / k := by
    intro i l
    exact (Nat.le_div_iff_mul_le hk).mpr (hnear i l)
  have hcount := F.short_column_count hf hR hs (F.link_bound hrow) hc hu j
  have hd : k * (b * n / k) ≤ b * n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have ht : b * (b * (u * n / k)) ≤ e * n := by
    rw [← Nat.mul_assoc]
    exact div_scaled_bound hk he
  apply scale_card_bound A.node_card_lower
  calc
    _ ≤ n + (k * (b * n / k) + (b * n + b * (b * (u * n / k)))) := hcount
    _ ≤ n + (b * n + (b * n + e * n)) :=
      Nat.add_le_add le_rfl (Nat.add_le_add hd (Nat.add_le_add le_rfl ht))
    _ = (1 + 2 * b + e) * n := by ring

/-- The analogous very short column estimate has the error term
    b squared divided by k. -/
theorem scaled_very_short_column {R b v e : ℕ} (hf : F.ReflectsPorts)
    (hk : 0 < Fintype.card I) (hR : 2 ≤ R) (hs : S.Separated R)
    (hrow : ∀ i x, tally (F.localShort R i x) ≤ b)
    (hcol : ∀ i j, tally (fun x => F.localShort R i x j) * Fintype.card I ≤
      b * Fintype.card V)
    (hdeep : ∀ i j, tally (fun x => F.localShort (R - 1) i x j) * Fintype.card I ≤
      v * Fintype.card V)
    (he : b * b ≤ e * Fintype.card I) (j : I) :
    tally (fun a => F.parentShort (2 * R - 1) a j) * Fintype.card I ≤
      2 * (1 + v + e) * Fintype.card A.Node := by
  let n := Fintype.card V
  let k := Fintype.card I
  have hc : ∀ i j, tally (fun x => F.localShort R i x j) ≤ b * n / k := by
    intro i l
    exact (Nat.le_div_iff_mul_le hk).mpr (hcol i l)
  have hv : ∀ i j, tally (fun x => F.localShort (R - 1) i x j) ≤ v * n / k := by
    intro i l
    exact (Nat.le_div_iff_mul_le hk).mpr (hdeep i l)
  have hcount := F.very_short_column_count hf hR hs (F.link_bound hrow) hc hv j
  have hd : k * (v * n / k) ≤ v * n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have ht : b * (b * n / k) ≤ e * n := div_scaled_bound hk he
  apply scale_card_bound A.node_card_lower
  calc
    _ ≤ n + (k * (v * n / k) + b * (b * n / k)) := hcount
    _ ≤ n + (v * n + e * n) := Nat.add_le_add le_rfl (Nat.add_le_add hd ht)
    _ = (1 + v + e) * n := by ring

/-- At larger radii every source within one step of a label is
    already counted by the very short column. -/
theorem near_column_from_deep {R v : ℕ} (hR : 4 ≤ R)
    (hdeep : ∀ i j, tally (fun x => F.localShort (R - 1) i x j) * Fintype.card I ≤
      v * Fintype.card V) :
    ∀ i j, tally (fun x => F.localShort 2 i x j) * Fintype.card I ≤
      v * Fintype.card V := by
  intro i j
  refine le_trans (Nat.mul_le_mul_right _ (tally_mono ?_)) (hdeep i j)
  rintro x ⟨m, hm, p⟩
  exact ⟨m, by omega, p⟩

end Assembly.Projection

namespace Base

variable {K : Type*} [Field K] {S : Set K} {I : Type*}

/-- Relate the recursive scalar predicate to the base distance. -/
theorem base_local_iff (σ : I → Bool → I ≃ Label S)
    (i : I) (x : Vertex S) (j : I) (r : ℕ) :
    (joinProjection σ).localShort r i x j ↔
      hops (scalarGraph (σ i)).Adj (collapse (σ i) x) (.inl j) < r := by
  exact shorter_iff_hops (G := scalarGraph (σ i)) (r := r)
    (scalar_reach_label (σ i) x j)

variable [Fintype K]

/-- For an actual base source, short access means coincidence with
    the chosen port or membership in that source's own layer list. -/
theorem base_actual_short_iff (σ : I → Bool → I ≃ Label S)
    (i : I) (x : Vertex S) (j : I) :
    (actualJoin σ).localActual 2 i x j ↔
      x = boundary (σ i) x.1 j ∨ j ∈ near (σ i) x := by
  constructor
  · rintro ⟨b, m, hm, p⟩
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · have he : x = boundary (σ i) b j := Walk.zero_iff.mp p
      have hb : x.1 = b := congrArg Prod.fst he
      subst b
      exact Or.inl he
    · have e : (graph S).Adj x (boundary (σ i) b j) := Walk.one_iff.mp p
      have hb : x.1 = b := (adj_node_iff.mp e).1
      subst b
      exact Or.inr ((mem_near (σ i)).mpr e)
  · rintro (he | hj)
    · exact ⟨x.1, 0, by omega, Walk.zero_iff.mpr he⟩
    · exact ⟨x.1, 1, by omega, Walk.one_iff.mpr ((mem_near (σ i)).mp hj)⟩

/-- The concrete base columns supply both absolute child bounds for
    the first application of the recurrence. -/
theorem base_local_columns (σ : I → Bool → I ≃ Label S) (i j : I) :
    tally (fun x => (joinProjection σ).localShort 2 i x j) ≤
      2 * (2 * (Fintype.card K + 2)) ∧
    tally (fun x => (joinProjection σ).localShort 1 i x j) ≤ 2 := by
  constructor
  · refine le_trans (tally_mono ?_) (short_column (σ i) j)
    intro x hx
    exact (base_local_iff σ i x j 2).mp hx
  · refine le_trans (tally_mono ?_) (very_short_column (σ i) j)
    intro x hx
    exact (base_local_iff σ i x j 1).mp hx

variable [Fintype I]

theorem base_local_rows (σ : I → Bool → I ≃ Label S) (i : I) (x : Vertex S) :
    tally ((joinProjection σ).localShort 2 i x) ≤ 2 * Fintype.card K + 1 ∧
    tally ((joinProjection σ).localShort 1 i x) ≤ 1 := by
  constructor
  · refine le_trans (tally_mono ?_) (short_row (σ i) x)
    intro j hj
    exact (base_local_iff σ i x j 2).mp hj
  · refine le_trans (tally_mono ?_) (very_short_row (σ i) x)
    intro j hj
    exact (base_local_iff σ i x j 1).mp hj

/-- The first assembly's short and very short column bounds hold for
    every placement, without independence or an orientation assumption. -/
theorem first_column_bounds (σ : I → Bool → I ≃ Label S)
    [Fintype (actualJoin σ).Node] (j : I) :
    let q := Fintype.card K
    let k := Fintype.card I
    let n := Fintype.card (Vertex S)
    let b := 2 * q + 1
    let d := 2 * (2 * (q + 2))
    tally (fun a => (joinProjection σ).parentShort 4 a j) ≤
      n + (k * d + (b * n + b * (b * d))) ∧
    tally (fun a => (joinProjection σ).parentShort 3 a j) ≤
      n + (k * 2 + b * d) := by
  have hrow := fun i x => (base_local_rows σ i x).1
  have hlink := (joinProjection σ).link_bound hrow
  have hcol := fun i l => (base_local_columns σ i l).1
  have hdeep := fun i l => (base_local_columns σ i l).2
  constructor
  · exact (joinProjection σ).short_column_count (join_reflects_ports σ)
      (R := 2) (by omega) (base_separated σ) hlink hcol hcol j
  · exact (joinProjection σ).very_short_column_count (join_reflects_ports σ)
      (R := 2) (by omega) (base_separated σ) hlink hcol hdeep j

end Base

end

end FE207



namespace FE207

open scoped Classical

noncomputable section

/-! Two-bit access and its propagation through assemblies. -/

section AdditionalCounting

variable {α : Type*} [Fintype α]

theorem tally_index_eq (i : α) : tally (fun j => i = j) ≤ 1 := by
  apply tally_le_one
  intro x y hx hy
  exact hx.symm.trans hy

theorem tally_zero_of_none {P : α → Prop} (h : ∀ x, ¬P x) :
    tally P = 0 := by
  simp [tally, h]

theorem tally_reindex (P : α → Prop) (e : α ≃ α) :
    tally (fun x => P (e x)) = tally P := by
  apply Nat.le_antisymm
  · apply tally_image_le (Q := P) e.symm
    intro x hx
    exact ⟨e x, e.symm_apply_apply x, hx⟩
  · apply tally_image_le (Q := fun x => P (e x)) e
    intro x hx
    refine ⟨e.symm x, e.apply_symm_apply x, ?_⟩
    rw [e.apply_symm_apply]
    exact hx

end AdditionalCounting

variable {I V W B : Type*}

/-- A failure of full access is charged only for a source that is
    not an outer port. A port can have a prescribed unique output. -/
def AccessMiss (G : SimpleGraph V) (p : I → B → V) (R : ℕ)
    (x : V) (j : I) : Prop :=
  (∀ l b, x ≠ p l b) ∧ ¬(∀ b, Within G R x (p j b))

namespace Assembly

section Access

variable (A : Assembly I V B)

def localMiss (R : ℕ) (i : I) (x : V) (j : I) : Prop :=
  AccessMiss (A.child i) (A.port i) R x j

def parentMiss (R : ℕ) (a : A.Node) (j : I) : Prop :=
  AccessMiss A.graph A.outer R a j

theorem protocol_surjective {T : B → B} (ht : T = id ∨ T = A.flip) :
    Function.Surjective T := by
  intro b
  rcases ht with ht | ht
  · subst T
    exact ⟨b, rfl⟩
  · subst T
    exact ⟨A.flip b, A.twice b⟩

/-- A junction source can lose access only toward one of its two
    containing children. An outer port is excluded by definition. -/
theorem miss_port {R : ℕ} {T : B → B} (h : A.Transmits T R)
    (ht : T = id ∨ T = A.flip)
    (hb : ∀ b c, c = b ∨ c = A.flip b)
    {i l j : I} {b : B}
    (hm : A.parentMiss (2 * R) (A.inc i (A.port i l b)) j) :
    i = j ∨ l = j := by
  by_cases hil : i = l
  · subst l
    exact (hm.1 i b rfl).elim
  by_cases hij : i = j
  · exact Or.inl hij
  by_cases hlj : l = j
  · exact Or.inr hlj
  exact (hm.2 (A.junction_access h ht hil hij hlj b (hb b))).elim

/-- At a source internal to a child, propagate its access exceptions
    and charge that child's own index once. -/
theorem miss_internal {R : ℕ} {T : B → B} (h : A.Transmits T R)
    (ht : T = id ∨ T = A.flip) {i j : I} {x : V}
    (hx : ∀ l b, x ≠ A.port i l b)
    (hm : A.parentMiss (2 * R) (A.inc i x) j) :
    i = j ∨ A.localMiss R i x j := by
  by_cases hij : i = j
  · exact Or.inl hij
  right
  refine ⟨hx, ?_⟩
  intro hall
  exact hm.2 (A.extend_access h (A.protocol_surjective ht) hij hall)

/-- For a column count a junction failure can always be represented
    in the destination child itself. -/
theorem miss_causes {R : ℕ} {T : B → B} (h : A.Transmits T R)
    (ht : T = id ∨ T = A.flip)
    (hb : ∀ b c, c = b ∨ c = A.flip b)
    {a : A.Node} {j : I} (hm : A.parentMiss (2 * R) a j) :
    ∃ i x, A.inc i x = a ∧ (i = j ∨ A.localMiss R i x j) := by
  obtain ⟨⟨i, x⟩, hx⟩ := A.cover a
  change A.inc i x = a at hx
  subst a
  by_cases hp : ∃ l b, x = A.port i l b
  · obtain ⟨l, b, he⟩ := hp
    subst x
    rcases A.miss_port h ht hb hm with hij | hlj
    · exact ⟨i, _, rfl, Or.inl hij⟩
    · subst l
      by_cases hij : i = j
      · exact ⟨i, _, rfl, Or.inl hij⟩
      exact ⟨j, A.port j i (A.flip b), (A.junction hij b).symm, Or.inl rfl⟩
  · have hn : ∀ l b, x ≠ A.port i l b := fun l b he => hp ⟨l, b, he⟩
    exact ⟨i, x, rfl, A.miss_internal h ht hn hm⟩

variable [Fintype I]

/-- The row allowance grows by at most two per assembly, independently
    of the number of children and the placements of the labels. -/
theorem miss_row_count {R r : ℕ} {T : B → B} (h : A.Transmits T R)
    (ht : T = id ∨ T = A.flip)
    (hb : ∀ b c, c = b ∨ c = A.flip b)
    (hrow : ∀ i x, tally (A.localMiss R i x) ≤ r) (a : A.Node) :
    tally (A.parentMiss (2 * R) a) ≤ r + 2 := by
  obtain ⟨⟨i, x⟩, hx⟩ := A.cover a
  change A.inc i x = a at hx
  subst a
  by_cases hp : ∃ l b, x = A.port i l b
  · obtain ⟨l, b, he⟩ := hp
    subst x
    have hsub : ∀ j, A.parentMiss (2 * R) (A.inc i (A.port i l b)) j →
        i = j ∨ l = j := fun _ hj => A.miss_port h ht hb hj
    have hcount := (tally_mono hsub).trans ((tally_or_le _ _).trans
      (Nat.add_le_add (tally_index_eq i) (tally_index_eq l)))
    exact hcount.trans (by omega)
  · have hn : ∀ l b, x ≠ A.port i l b := fun l b he => hp ⟨l, b, he⟩
    have hsub : ∀ j, A.parentMiss (2 * R) (A.inc i x) j →
        i = j ∨ A.localMiss R i x j := fun _ hj => A.miss_internal h ht hn hj
    have hcount := (tally_mono hsub).trans ((tally_or_le _ _).trans
      (Nat.add_le_add (tally_index_eq i) (hrow i x)))
    exact hcount.trans (by omega)

variable [Fintype V] [Fintype A.Node]

/-- Absolute column count for failures of full access. -/
theorem miss_column_count {R d : ℕ} {T : B → B} (h : A.Transmits T R)
    (ht : T = id ∨ T = A.flip)
    (hb : ∀ b c, c = b ∨ c = A.flip b)
    (hcol : ∀ i j, tally (fun x => A.localMiss R i x j) ≤ d) (j : I) :
    tally (fun a => A.parentMiss (2 * R) a j) ≤
      Fintype.card V + Fintype.card I * d := by
  refine le_trans (tally_image_le
    (Q := fun p : I × V => p.1 = j ∨ A.localMiss R p.1 p.2 j)
    (fun p : I × V => A.inc p.1 p.2) ?_) ?_
  · intro a ha
    obtain ⟨i, x, hx, hc⟩ := A.miss_causes h ht hb ha
    exact ⟨(i, x), hx, hc⟩
  · refine (tally_or_le _ _).trans
      (Nat.add_le_add (tally_fixed_index j) ?_)
    apply tally_matrix_bound
    intro i
    exact hcol i j

/-- Column count with the denominator kept explicit. The factor two
    accounts for the possible identification of child vertices. -/
theorem scaled_miss_column {R d : ℕ} {T : B → B} (h : A.Transmits T R)
    (ht : T = id ∨ T = A.flip)
    (hb : ∀ b c, c = b ∨ c = A.flip b)
    (hk : 0 < Fintype.card I)
    (hcol : ∀ i j, tally (fun x => A.localMiss R i x j) * Fintype.card I ≤
      d * Fintype.card V) (j : I) :
    tally (fun a => A.parentMiss (2 * R) a j) * Fintype.card I ≤
      2 * (1 + d) * Fintype.card A.Node := by
  let n := Fintype.card V
  let k := Fintype.card I
  have hc : ∀ i l, tally (fun x => A.localMiss R i x l) ≤ d * n / k := by
    intro i l
    exact (Nat.le_div_iff_mul_le hk).mpr (hcol i l)
  have hcount := A.miss_column_count h ht hb hc j
  have hd : k * (d * n / k) ≤ d * n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  apply scale_card_bound A.node_card_lower
  calc
    _ ≤ n + k * (d * n / k) := hcount
    _ ≤ n + d * n := Nat.add_le_add le_rfl hd
    _ = (1 + d) * n := by ring

end Access

/-! A short route to an outer label stays in its own child when the
    child separation is at least three. This yields a bound on the
    union of the radius-two neighborhoods of all outer labels. -/

section BoundaryNeighborhood

variable (S : Assembly I W Unit)

theorem near_outer_in_child {R : ℕ} (hR : 4 ≤ R) (hs : S.Separated R)
    {a : S.Node} {j : I} {m : ℕ}
    (p : Walk S.graph.Adj a (S.outer j ()) m) (hm : m ≤ 2) :
    ∃ x, S.inc j x = a ∧ Walk (S.child j).Adj x (S.port j j ()) m := by
  have q := Walk.reversed (G := S.graph) p
  rcases S.decompose q (i := j) (x := S.port j j ()) rfl with
    ⟨x, hx, w⟩ | ⟨l, b, r, s, hjl, he, w, _⟩
  · exact ⟨x, hx, Walk.reversed (G := S.child j) w⟩
  · cases b
    have hlow := hs j j l hjl r w
    omega

end BoundaryNeighborhood

namespace Projection

variable {A : Assembly I V B} {S : Assembly I W Unit} (F : Projection A S)

theorem near_boundary_lift {R : ℕ} (hf : F.ReflectsPorts)
    (hR : 4 ≤ R) (hs : S.Separated R) {a : A.Node} {j : I}
    (h : F.parentShort 3 a j) :
    ∃ x, A.inc j x = a ∧ F.localShort (R - 1) j x j := by
  obtain ⟨m, hm, p⟩ := h
  obtain ⟨z, hz, q⟩ := S.near_outer_in_child hR hs p (by omega)
  obtain ⟨x, hx, he⟩ := F.lift_start hf hz
  subst z
  exact ⟨x, hx, m, by omega, q⟩

/-- The entire boundary neighborhood is bounded using one very short
    column from each child. This avoids losing a factor equal to the
    number of boundary labels in a union of parent column estimates. -/
theorem scaled_near_boundary [Fintype I] [Fintype V] [Fintype A.Node]
    {R v : ℕ} (hf : F.ReflectsPorts) (hk : 0 < Fintype.card I)
    (hR : 4 ≤ R) (hs : S.Separated R)
    (hdeep : ∀ i j, tally (fun x => F.localShort (R - 1) i x j) *
      Fintype.card I ≤ v * Fintype.card V) :
    tally (fun a => ∃ j, F.parentShort 3 a j) * Fintype.card I ≤
      2 * v * Fintype.card A.Node := by
  let P : I × V → Prop := fun z => F.localShort (R - 1) z.1 z.2 z.1
  let n := Fintype.card V
  let k := Fintype.card I
  have hp : tally P ≤ k * (v * n / k) := by
    apply tally_matrix_bound
    intro i
    exact (Nat.le_div_iff_mul_le hk).mpr (hdeep i i)
  have hd : k * (v * n / k) ≤ v * n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  apply scale_card_bound A.node_card_lower
  refine le_trans (tally_image_le (Q := P)
    (fun z : I × V => A.inc z.1 z.2) ?_) (hp.trans hd)
  rintro a ⟨j, hj⟩
  obtain ⟨x, hx, hnear⟩ := F.near_boundary_lift hf hR hs hj
  exact ⟨(j, x), hx, hnear⟩

end Projection

end Assembly

/-! Pieces carry the actual graph, the scalar graph, their boundary
    maps and the exact relation between their edges. The recursive
    constructor below builds both quotients from the same children. -/

structure Piece (I V W : Type*) where
  graph : SimpleGraph V
  scalar : SimpleGraph W
  port : I → Bool → V
  label : I → W
  proj : V → W
  ports : ∀ {i j : I} {b c : Bool}, port i b = port j c → i = j ∧ b = c
  labels : Function.Injective label
  at_port : ∀ i b, proj (port i b) = label i
  from_label : ∀ x i, proj x = label i → ∃ b, x = port i b
  onto : Function.Surjective proj
  edges : ∀ a b, scalar.Adj a b ↔
    ∃ x y, proj x = a ∧ proj y = b ∧ graph.Adj x y

namespace Piece

variable {I V W : Type*}

section PieceFacts

variable (P : Piece I V W)

theorem proj_adj {x y : V} (e : P.graph.Adj x y) :
    P.scalar.Adj (P.proj x) (P.proj y) :=
  (P.edges _ _).mpr ⟨x, y, rfl, rfl, e⟩

theorem proj_walk {x y : V} {m : ℕ} (p : Walk P.graph.Adj x y m) :
    Walk P.scalar.Adj (P.proj x) (P.proj y) m := by
  induction p with
  | nil => exact Walk.nil _
  | cons e _ ih => exact Walk.cons (P.proj_adj e) ih

theorem no_edge_within_label (i : I) (b c : Bool) :
    ¬P.graph.Adj (P.port i b) (P.port i c) := by
  intro e
  have h := P.proj_adj e
  rw [P.at_port, P.at_port] at h
  exact P.scalar.loopless _ h

/-- The radius, diameter cap and transmitted bit are independent
    parameters. A child need not itself be an equilibrium. -/
structure Geometry (R D : ℕ) (T : Bool → Bool) : Prop where
  cap : ∀ x y, Within P.graph D x y
  transmit : ∀ i j, i ≠ j → ∀ b,
    Within P.graph R (P.port i b) (P.port j (T b))
  separated : ∀ i j, i ≠ j → ∀ m,
    Walk P.scalar.Adj (P.label i) (P.label j) m → R ≤ m + 1

theorem connected {R D : ℕ} {T : Bool → Bool} (h : P.Geometry R D T) :
    Connected P.graph := by
  intro x y
  obtain ⟨m, _, p⟩ := h.cap x y
  exact ⟨m, p⟩

theorem scalar_connected {R D : ℕ} {T : Bool → Bool}
    (h : P.Geometry R D T) : Connected P.scalar := by
  intro a b
  obtain ⟨x, rfl⟩ := P.onto a
  obtain ⟨y, rfl⟩ := P.onto b
  obtain ⟨m, p⟩ := P.connected h x y
  exact ⟨m, P.proj_walk p⟩

def Short (R : ℕ) (x : V) (j : I) : Prop :=
  Shorter P.scalar R (P.proj x) (P.label j)

def ActualShort (R : ℕ) (x : V) (j : I) : Prop :=
  ∃ b, Shorter P.graph R x (P.port j b)

def Miss (R : ℕ) (x : V) (j : I) : Prop :=
  AccessMiss P.graph P.port R x j

def Clean (R : ℕ) (T : Bool → Bool) (i j : I) : Prop :=
  (∀ m, Walk P.scalar.Adj (P.label i) (P.label j) m → R ≤ m) ∧
    BitRule P.graph R (P.port i) (P.port j) T

def Flex (R : ℕ) (i j : I) : Prop :=
  Flexible P.graph R (P.port i) (P.port j)

theorem actual_short_implies_short {R : ℕ} {x : V} {j : I}
    (h : P.ActualShort R x j) : P.Short R x j := by
  obtain ⟨b, m, hm, p⟩ := h
  have q := P.proj_walk p
  rw [P.at_port] at q
  exact ⟨m, hm, q⟩

theorem clean_reverse {R : ℕ} {T : Bool → Bool} {i j : I}
    (h : P.Clean R T i j) (ht : ∀ b, T (T b) = b) :
    P.Clean R T j i := by
  refine ⟨?_, h.2.reverse ht⟩
  intro m p
  exact h.1 m (Walk.reversed (G := P.scalar) p)

theorem flex_reverse {R : ℕ} {i j : I} (h : P.Flex R i j) :
    P.Flex R j i := Flexible.reverse h

/-- The two sampling pools for clean and flexible transitions are
    disjoint, even before removing short scalar transitions. -/
theorem clean_not_flex {R : ℕ} {T : Bool → Bool} {i j : I}
    (h : P.Clean R T i j) : ¬P.Flex R i j := by
  intro hf
  have he : true = false := (h.2 false true (hf false true)).trans
    (h.2 false false (hf false false)).symm
  cases he

theorem clean_distance {R D : ℕ} {T : Bool → Bool} {i j : I}
    (hg : P.Geometry R D T) (hij : i ≠ j) (h : P.Clean R T i j) :
    hops P.scalar.Adj (P.label i) (P.label j) = R := by
  obtain ⟨m, hm, p⟩ := hg.transmit i j hij false
  have q := P.proj_walk p
  rw [P.at_port, P.at_port] at q
  exact Nat.le_antisymm ((hops_le q).trans hm)
    (h.1 _ (walk_hops ⟨m, q⟩))

/-- Relabeling changes only the names of the boundary positions. -/
def reindex (e : I ≃ I) : Piece I V W where
  graph := P.graph
  scalar := P.scalar
  port := fun i => P.port (e i)
  label := fun i => P.label (e i)
  proj := P.proj
  ports := by
    intro i j b c h
    obtain ⟨he, hb⟩ := P.ports h
    exact ⟨e.injective he, hb⟩
  labels := fun _ _ h => e.injective (P.labels h)
  at_port := fun i b => P.at_port (e i) b
  from_label := fun x i h => P.from_label x (e i) h
  onto := P.onto
  edges := P.edges

theorem geometry_reindex {R D : ℕ} {T : Bool → Bool}
    (h : P.Geometry R D T) (e : I ≃ I) :
    (P.reindex e).Geometry R D T := by
  refine ⟨h.cap, ?_, ?_⟩
  · intro i j hij b
    exact h.transmit (e i) (e j) (fun he => hij (e.injective he)) b
  · intro i j hij m p
    exact h.separated (e i) (e j) (fun he => hij (e.injective he)) m p

theorem miss_reindex (e : I ≃ I) (R : ℕ) (x : V) (j : I) :
    (P.reindex e).Miss R x j ↔ P.Miss R x (e j) := by
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    intro l b
    obtain ⟨i, rfl⟩ := e.surjective l
    exact h.1 i b
  · intro h
    exact ⟨fun l b => h.1 (e l) b, h.2⟩

variable [Fintype I] [Fintype V]

/-- Uniform integer bounds for the three exceptional sets. The last
    two parameters separately bound rows and normalized columns of
    failures of full access. -/
structure Bounds (R b v r d : ℕ) : Prop where
  shortRow : ∀ x, tally (P.Short R x) ≤ b
  deepRow : ∀ x, tally (P.Short (R - 1) x) ≤ v
  shortCol : ∀ j, tally (fun x => P.Short R x j) * Fintype.card I ≤
    b * Fintype.card V
  deepCol : ∀ j, tally (fun x => P.Short (R - 1) x j) * Fintype.card I ≤
    v * Fintype.card V
  missRow : ∀ x, tally (P.Miss R x) ≤ r
  missCol : ∀ j, tally (fun x => P.Miss R x j) * Fintype.card I ≤
    d * Fintype.card V

theorem bounds_reindex {R b v r d : ℕ} (h : P.Bounds R b v r d)
    (e : I ≃ I) : (P.reindex e).Bounds R b v r d := by
  constructor
  · intro x
    exact (le_of_eq (tally_reindex (P.Short R x) e)).trans (h.shortRow x)
  · intro x
    exact (le_of_eq (tally_reindex (P.Short (R - 1) x) e)).trans (h.deepRow x)
  · intro j
    exact h.shortCol (e j)
  · intro j
    exact h.deepCol (e j)
  · intro x
    refine le_trans (tally_mono (Q := fun j => P.Miss R x (e j)) ?_)
      ((le_of_eq (tally_reindex (P.Miss R x) e)).trans (h.missRow x))
    intro j hj
    exact (P.miss_reindex e R x j).mp hj
  · intro j
    refine le_trans (Nat.mul_le_mul_right _ (tally_mono ?_)) (h.missCol (e j))
    intro x hx
    exact (P.miss_reindex e R x j).mp hx

end PieceFacts

/-! The recursive construction. Each child has already been relabeled
    so that its own index is the reserved position. -/

section Combine

variable (C : I → Piece I V W)

def actual : Assembly I V Bool where
  child := fun i => (C i).graph
  port := fun i => (C i).port
  sepPort := by
    intro i j l b c h
    exact (C i).ports h
  flip := Bool.not
  twice := by
    intro b
    cases b <;> rfl

def shadows : Assembly I W Unit where
  child := fun i => (C i).scalar
  port := fun i j _ => (C i).label j
  sepPort := by
    intro i j l b c h
    exact ⟨(C i).labels h, Subsingleton.elim _ _⟩
  flip := id
  twice := fun _ => rfl

def projection : Assembly.Projection (actual C) (shadows C) where
  f := fun i => (C i).proj
  bit := fun _ => ()
  port_map := fun i j b => (C i).at_port j b
  flip_map := fun _ => rfl
  map_edge := by
    intro i x y h
    exact (C i).proj_adj h

theorem reflects : (projection C).ReflectsPorts := by
  intro i x j h
  exact (C i).from_label x j h

def combine : Piece I (actual C).Node (shadows C).Node where
  graph := (actual C).graph
  scalar := (shadows C).graph
  port := (actual C).outer
  label := fun i => (shadows C).outer i ()
  proj := (projection C).send
  ports := by
    intro i j b c h
    exact (actual C).outer_injective h
  labels := by
    intro i j h
    exact ((shadows C).outer_injective h).1
  at_port := fun i b => (projection C).outer_unit i b
  from_label := by
    intro x i h
    exact (projection C).reflect_outer (reflects C) h
  onto := (projection C).send_surjective (fun i => (C i).onto)
  edges := by
    intro a b
    apply (projection C).send_adj_iff
    intro i u v h
    exact ((C i).edges u v).mp h

theorem child_transmits {R D : ℕ} {T : Bool → Bool}
    (h : ∀ i, (C i).Geometry R D T) : (actual C).Transmits T R := by
  intro i a j haj b
  exact (h i).transmit a j haj b

theorem child_separated {R D : ℕ} {T : Bool → Bool}
    (h : ∀ i, (C i).Geometry R D T) : (shadows C).Separated R := by
  intro i a j haj m p
  exact (h i).separated a j haj m p

theorem bit_cases (b c : Bool) : c = b ∨ c = (actual C).flip b := by
  change c = b ∨ c = (!b)
  cases b <;> cases c <;> simp

/-- The orientation restriction is the only placement hypothesis
    needed to propagate the separation and diameter estimates. -/
theorem combine_geometry {R D : ℕ} {T : Bool → Bool}
    (hR : 2 ≤ R) (ht : T = id ∨ T = Bool.not)
    (hg : ∀ i, (C i).Geometry R D T)
    (ho : (shadows C).Oriented R) :
    (combine C).Geometry (2 * R) (2 * D) Bool.not := by
  constructor
  · intro x y
    exact (actual C).assemble_cap (M := D) (fun i => (hg i).cap) x y
  · intro i j hij b
    exact (actual C).transmit_flip (child_transmits C hg) ht hij b
  · intro i j hij m p
    exact (shadows C).combined_separation hR (child_separated C hg) ho hij p

/-- A flexible transition in either child supplies both parent outputs. -/
theorem combine_flex {R D : ℕ} {T : Bool → Bool}
    (ht : T = id ∨ T = Bool.not) (hg : ∀ i, (C i).Geometry R D T)
    {i j : I} (hij : i ≠ j)
    (h : (C i).Flex R i j ∨ (C j).Flex R i j) :
    (combine C).Flex (2 * R) i j := by
  have htr := child_transmits C hg
  rcases h with h | h
  · exact (actual C).flexible_first htr
      ((actual C).protocol_surjective ht) hij h
  · exact (actual C).flexible_last htr hij h

/-- The scalar detour test and the two child bit rules suffice for a
    clean parent transition. This version also applies at radius two. -/
theorem clean_of_clear {R : ℕ} {T : Bool → Bool} {i j : I}
    (ht : T = id ∨ T = Bool.not)
    (hc : (shadows C).Clear R i ((shadows C).port i i ()) j)
    (hi : BitRule (C i).graph R ((C i).port i) ((C i).port j) T)
    (hj : BitRule (C j).graph R ((C j).port i) ((C j).port j) T) :
    (combine C).Clean (2 * R) Bool.not i j := by
  constructor
  · intro m p
    refine (shadows C).clear_lower (R := R)
      (a := (shadows C).outer i ()) (j := j) ?_ p
    intro l x hx
    obtain ⟨he, hp⟩ := (shadows C).outer_preimage hx
    subst l
    subst x
    exact hc
  · have hrule := (projection C).outer_rule (T := T) (U := T) hc hi hj
    intro b c p
    have he : c = T (Bool.not (T b)) := hrule b c p
    rcases ht with ht | ht
    · subst T
      exact he
    · subst T
      cases b <;> exact he

/-- Starting at radius four, two clean child transitions automatically
    exclude every competing detour at the doubled radius. -/
theorem combine_clean {R D : ℕ} {T : Bool → Bool}
    (hR : 4 ≤ R) (ht : T = id ∨ T = Bool.not)
    (hg : ∀ i, (C i).Geometry R D T) {i j : I} (hij : i ≠ j)
    (hi : (C i).Clean R T i j) (hj : (C j).Clean R T i j) :
    (combine C).Clean (2 * R) Bool.not i j := by
  have hc := (shadows C).outer_clear hR (child_separated C hg) hij hi.1 hj.1
  exact clean_of_clear C ht hc hi.2 hj.2

variable [Fintype I] [Fintype V] [Fintype (actual C).Node]

/-- Simultaneous recurrence for all six row and column estimates.
    The parameters t, z and w bound incoming shortcuts, double hits
    and bypasses. The other error allowances clear the denominators
    in the deterministic column counts. -/
theorem combine_bounds {R D b v r d u t z w s e : ℕ} {T : Bool → Bool}
    (hk : 0 < Fintype.card I) (hR : 2 ≤ R) (ht : T = id ∨ T = Bool.not)
    (hg : ∀ i, (C i).Geometry R D T)
    (hb : ∀ i, (C i).Bounds R b v r d)
    (hin : ∀ i, tally ((shadows C).InShort R i) ≤ t)
    (hinter : ∀ i x, tally (fun j => (projection C).localShort R i x j ∧
      (shadows C).InShort R i j) ≤ z)
    (hvia : ∀ i x, tally ((projection C).Bypass R i x) ≤ w)
    (hnear : ∀ i l, tally (fun x => (projection C).localShort 2 i x l) *
      Fintype.card I ≤ u * Fintype.card V)
    (hs : b * b * u ≤ s * Fintype.card I)
    (he : b * b ≤ e * Fintype.card I) :
    (combine C).Bounds (2 * R)
      (max (2 * (1 + (b + (t + w)))) (2 * (1 + 2 * b + s)))
      (max (2 * (1 + (v + z))) (2 * (1 + v + e)))
      (r + 2) (2 * (1 + d)) := by
  have hf := reflects C
  have hsep := child_separated C hg
  have htr := child_transmits C hg
  have hrow : ∀ i x, tally ((projection C).localShort R i x) ≤ b :=
    fun i x => (hb i).shortRow x
  have hdeepRow : ∀ i x, tally ((projection C).localShort (R - 1) i x) ≤ v :=
    fun i x => (hb i).deepRow x
  have hcol : ∀ i j, tally (fun x => (projection C).localShort R i x j) *
      Fintype.card I ≤ b * Fintype.card V := fun i j => (hb i).shortCol j
  have hdeep : ∀ i j, tally (fun x => (projection C).localShort (R - 1) i x j) *
      Fintype.card I ≤ v * Fintype.card V := fun i j => (hb i).deepCol j
  have hmrow : ∀ i x, tally ((actual C).localMiss R i x) ≤ r :=
    fun i x => (hb i).missRow x
  have hmcol : ∀ i j, tally (fun x => (actual C).localMiss R i x j) *
      Fintype.card I ≤ d * Fintype.card V := fun i j => (hb i).missCol j
  constructor
  · intro a
    exact ((projection C).short_row_count hf hR hsep hrow hin hvia a).trans
      (le_max_left _ _)
  · intro a
    exact ((projection C).very_short_row_count hf hR hsep hdeepRow hinter a).trans
      (le_max_left _ _)
  · intro j
    exact ((projection C).scaled_short_column hf hk hR hsep hrow hcol hnear hs j).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))
  · intro j
    exact ((projection C).scaled_very_short_column hf hk hR hsep hrow hcol hdeep he j).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))
  · intro a
    exact (actual C).miss_row_count htr ht (bit_cases C) hmrow a
  · intro j
    exact (actual C).scaled_miss_column htr ht (bit_cases C) hk hmcol j

/-- After the first assembly the bypass bound and the near-column
    bound are consequences of separation. Only the incoming-position
    and intersection tests remain as placement estimates here. -/
theorem combine_bounds_large {R D b v r d t z e : ℕ} {T : Bool → Bool}
    (hk : 0 < Fintype.card I) (hR : 4 ≤ R) (ht : T = id ∨ T = Bool.not)
    (hg : ∀ i, (C i).Geometry R D T)
    (hb : ∀ i, (C i).Bounds R b v r d)
    (hin : ∀ i, tally ((shadows C).InShort R i) ≤ t)
    (hinter : ∀ i x, tally (fun j => (projection C).localShort R i x j ∧
      (shadows C).InShort R i j) ≤ z)
    (he : b * b ≤ e * Fintype.card I) :
    (combine C).Bounds (2 * R)
      (max (2 * (1 + (b + (t + b)))) (2 * (1 + 2 * b + e * v)))
      (max (2 * (1 + (v + z))) (2 * (1 + v + e)))
      (r + 2) (2 * (1 + d)) := by
  have hsep := child_separated C hg
  have hrow : ∀ i x, tally ((projection C).localShort R i x) ≤ b :=
    fun i x => (hb i).shortRow x
  have hdeep : ∀ i j, tally (fun x => (projection C).localShort (R - 1) i x j) *
      Fintype.card I ≤ v * Fintype.card V := fun i j => (hb i).deepCol j
  have hvia := (projection C).bypass_large hR hsep ((projection C).link_bound hrow)
  have hnear := (projection C).near_column_from_deep hR hdeep
  have hs : b * b * v ≤ e * v * Fintype.card I := by
    calc
      _ ≤ e * Fintype.card I * v := Nat.mul_le_mul_right v he
      _ = _ := by ring
  exact combine_bounds C hk (by omega) ht hg hb hin hinter hvia hnear hs he

/-- The neighborhood estimate expressed directly on the constructed
    parent piece, with a single exceptional set for all outer labels. -/
theorem combine_near_boundary {R D b v r d : ℕ} {T : Bool → Bool}
    (hk : 0 < Fintype.card I) (hR : 4 ≤ R)
    (hg : ∀ i, (C i).Geometry R D T)
    (hb : ∀ i, (C i).Bounds R b v r d) :
    tally (fun a => ∃ j, (combine C).Short 3 a j) * Fintype.card I ≤
      2 * v * Fintype.card (actual C).Node := by
  exact (projection C).scaled_near_boundary (reflects C) hk hR
    (child_separated C hg) (fun i j => (hb i).deepCol j)

end Combine

end Piece

namespace Base

variable {K : Type*} [Field K] {S : Set K} {I : Type*}

/-- The concrete incidence construction as an input to the general
    recursive assembly. The permutations of the two layers may differ. -/
def piece (σ : Bool → I ≃ Label S) : Piece I (Vertex S) (Scalar S I) where
  graph := graph S
  scalar := scalarGraph σ
  port := fun i b => boundary σ b i
  label := fun i => .inl i
  proj := collapse σ
  ports := by
    intro i j b c h
    have he : b = c := congrArg Prod.fst h
    subst c
    exact ⟨boundary_injective σ b h, rfl⟩
  labels := by
    intro i j h
    exact Sum.inl.inj h
  at_port := fun i b => collapse_boundary σ b i
  from_label := by
    intro x i h
    exact ⟨x.1, eq_boundary_of_collapse σ h⟩
  onto := collapse_surjective σ
  edges := fun _ _ => Iff.rfl

theorem piece_geometry (σ : Bool → I ≃ Label S) (hs : S.Nonempty) :
    (piece σ).Geometry 2 5 id := by
  constructor
  · intro x y
    exact walk_five hs x y
  · intro i j _ b
    exact (to_node_two_iff (x := boundary σ b i) (b := b)
      (p := σ b j)).mpr (Or.inl rfl)
  · intro i j hij m p
    by_contra hn
    have hz : m = 0 := by omega
    subst m
    exact hij ((piece σ).labels (Walk.zero_iff.mp p))

theorem piece_no_miss (σ : Bool → I ≃ Label S) (x : Vertex S) (j : I) :
    ¬(piece σ).Miss 2 x j := by
  intro h
  have ho : Ordinary x.2 := by
    by_contra hn
    obtain ⟨i, he⟩ := boundary_of_not_ordinary σ x hn
    exact h.1 i x.1 he
  apply h.2
  intro b
  exact (to_node_two_iff (x := x) (b := b) (p := σ b j)).mpr (Or.inr ho)

theorem piece_short_iff (σ : Bool → I ≃ Label S) (R : ℕ)
    (x : Vertex S) (j : I) :
    (piece σ).Short R x j ↔
      hops (scalarGraph σ).Adj (collapse σ x) (.inl j) < R :=
  shorter_iff_hops (G := scalarGraph σ) (r := R)
    (scalar_reach_label σ x j)

/-- At the first assembly the abstract construction agrees with the
    explicit two-layer construction used in the first-edge lemmas. -/
theorem piece_join_geometry (σ : I → Bool → I ≃ Label S)
    (hs : S.Nonempty) (ho : NoOppositeShortcuts σ) :
    (Piece.combine (fun i => piece (σ i))).Geometry 4 10 Bool.not := by
  exact Piece.combine_geometry (fun i => piece (σ i)) (R := 2) (D := 5)
    (T := id) (by omega) (Or.inl rfl) (fun i => piece_geometry (σ i) hs)
    (base_oriented σ ho)

variable [Fintype K] [Fintype I]

def baseB (K : Type*) [Fintype K] : ℕ := 2 * (2 * (Fintype.card K + 2))

/-- All six estimates hold at height zero. The chosen common bound for
    the short rows and columns is intentionally rounded upward. -/
theorem piece_bounds (σ : Bool → I ≃ Label S) :
    (piece σ).Bounds 2 (baseB K) 2 0 0 := by
  have hk : Fintype.card I ≤ Fintype.card (Vertex S) :=
    Fintype.card_le_of_injective _ (boundary_injective σ false)
  constructor
  · intro x
    refine le_trans (tally_mono ?_) ((short_row σ x).trans ?_)
    · intro j hj
      exact (piece_short_iff σ 2 x j).mp hj
    · unfold baseB
      omega
  · intro x
    refine le_trans (tally_mono ?_) ((very_short_row σ x).trans ?_)
    · intro j hj
      exact (piece_short_iff σ 1 x j).mp hj
    · omega
  · intro j
    apply Nat.mul_le_mul _ hk
    refine le_trans (tally_mono ?_) (short_column σ j)
    intro x hx
    exact (piece_short_iff σ 2 x j).mp hx
  · intro j
    apply Nat.mul_le_mul _ hk
    refine le_trans (tally_mono ?_) (very_short_column σ j)
    intro x hx
    exact (piece_short_iff σ 1 x j).mp hx
  · intro x
    exact le_of_eq (tally_zero_of_none (P := (piece σ).Miss 2 x)
      (piece_no_miss σ x))
  · intro j
    have he := tally_zero_of_none (P := fun x => (piece σ).Miss 2 x j)
      (fun x => piece_no_miss σ x j)
    rw [he]
    simp

/-- Integer arithmetic for k = floor(q/2) times q. The estimate is
    uniform, including the rounding of the selected fiber count. -/
theorem base_square_allowance (σ : Bool → I ≃ Label S)
    (hq : 2 ≤ Fintype.card K)
    (hp : Fintype.card ↥S = Fintype.card K / 2) :
    baseB K * baseB K ≤ 432 * Fintype.card I := by
  let q := Fintype.card K
  have hcard : Fintype.card I = Fintype.card ↥S * q := by
    exact (Fintype.card_congr (σ false)).trans (label_card S)
  have hq' : q ≤ 3 * Fintype.card ↥S := by
    unfold q
    omega
  have hratio : q * q ≤ 3 * Fintype.card I := by
    calc
      _ ≤ 3 * Fintype.card ↥S * q := Nat.mul_le_mul_right q hq'
      _ = _ := by rw [hcard, Nat.mul_assoc]
  have hb : baseB K ≤ 12 * q := by
    unfold baseB q
    omega
  calc
    _ ≤ 12 * q * (12 * q) := Nat.mul_le_mul hb hb
    _ = 144 * (q * q) := by ring
    _ ≤ 144 * (3 * Fintype.card I) := Nat.mul_le_mul_left 144 hratio
    _ = _ := by ring

/-- The first assembly needs a separate bypass estimate. Its three
    placement bounds are explicit hypotheses of this deterministic
    reduction. The uniform column error follows from the base sizes. -/
theorem first_piece_bounds (σ : I → Bool → I ≃ Label S)
    [Fintype (Piece.actual (fun i => piece (σ i))).Node]
    {t z w : ℕ} (hs : S.Nonempty) (hk : 0 < Fintype.card I)
    (hq : 2 ≤ Fintype.card K)
    (hp : Fintype.card ↥S = Fintype.card K / 2)
    (hin : ∀ i, tally ((scalarJoin σ).InShort 2 i) ≤ t)
    (hinter : ∀ i x, tally (fun j => (joinProjection σ).localShort 2 i x j ∧
      (scalarJoin σ).InShort 2 i j) ≤ z)
    (hvia : ∀ i x, tally ((joinProjection σ).Bypass 2 i x) ≤ w) :
    (Piece.combine (fun i => piece (σ i))).Bounds 4
      (max (2 * (1 + (baseB K + (t + w))))
        (2 * (1 + 2 * baseB K + 432 * baseB K)))
      (max (2 * (1 + (2 + z))) (2 * (1 + 2 + 432))) 2 2 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hk
  have he := base_square_allowance (σ i) hq hp
  have hu : ∀ a j, tally (fun x => (joinProjection σ).localShort 2 a x j) *
      Fintype.card I ≤ baseB K * Fintype.card (Vertex S) := by
    intro a j
    exact (piece_bounds (σ a)).shortCol j
  have he' : baseB K * baseB K * baseB K ≤
      432 * baseB K * Fintype.card I := by
    calc
      _ ≤ 432 * Fintype.card I * baseB K := Nat.mul_le_mul_right _ he
      _ = _ := by ring
  exact Piece.combine_bounds (fun a => piece (σ a))
    (R := 2) (D := 5) (T := id) (u := baseB K)
    (s := 432 * baseB K) (e := 432) hk (by omega) (Or.inl rfl)
    (fun a => piece_geometry (σ a) hs) (fun a => piece_bounds (σ a))
    hin hinter hvia hu he' he

end Base

end

end FE207



namespace FE207

open scoped Classical

noncomputable section

/-! First-edge lists. Each destination carries both its scalar lower
    bound and the actual first-edge requirement. For a boundary source
    the destination must also be a clean transition. -/

section ListCounting

variable {α : Type*} [Fintype α]

theorem tally_prune {P Q : α → Prop} {m n : ℕ}
    (hp : m + n ≤ tally P) (hq : tally (fun j => P j ∧ Q j) ≤ n) :
    m ≤ tally (fun j => P j ∧ ¬Q j) := by
  have hs : ∀ j, P j → (P j ∧ ¬Q j) ∨ (P j ∧ Q j) := by
    intro j hj
    by_cases h : Q j
    · exact Or.inr ⟨hj, h⟩
    · exact Or.inl ⟨hj, h⟩
  have h := (tally_mono hs).trans (tally_or_le _ _)
  omega

theorem tally_inter_or (L P Q : α → Prop) :
    tally (fun j => L j ∧ (P j ∨ Q j)) ≤
      tally (fun j => L j ∧ P j) + tally (fun j => L j ∧ Q j) := by
  refine le_trans (tally_mono ?_) (tally_or_le _ _)
  rintro j ⟨hj, hp | hq⟩
  · exact Or.inl ⟨hj, hp⟩
  · exact Or.inr ⟨hj, hq⟩

end ListCounting

variable {I V W : Type*}

/-- If a walk of the required positive length exists, at most one
    first neighbor can be forced on every walk of that length. -/
theorem FirstStep.unique {G : SimpleGraph V} {R : ℕ} {x y z t : V}
    (hy : FirstStep G R x y t) (hz : FirstStep G R x z t)
    (hR : 0 < R) (p : Walk G.Adj x t R) : y = z := by
  cases p with
  | nil => omega
  | cons e q => exact (hy _ _ e q rfl).symm.trans (hz _ _ e q rfl)

namespace Piece

section Entries

variable (P : Piece I V W)

def Interior (x : V) : Prop := ∀ i b, x ≠ P.port i b

def Entry (R : ℕ) (T : Bool → Bool) (x y : V) (j : I) : Prop :=
  ¬P.Short R x j ∧
  ((P.Interior x ∧ (∀ b, Within P.graph R x (P.port j b)) ∧
      ∃ b, FirstStep P.graph R x y (P.port j b)) ∨
    ∃ i b, x = P.port i b ∧ P.Clean R T i j ∧
      FirstStep P.graph R x y (P.port j (T b)))

/-- The stronger condition used for external junctions in the last
    assembly. Either output is available and forces the given edge. -/
def BothEntry (R : ℕ) (x y : V) (j : I) : Prop :=
  ¬P.Short R x j ∧ ∀ b, Within P.graph R x (P.port j b) ∧
    FirstStep P.graph R x y (P.port j b)

theorem not_short_port_iff {R : ℕ} {i j : I} {b : Bool} :
    (¬P.Short R (P.port i b) j) ↔
      ∀ m, Walk P.scalar.Adj (P.label i) (P.label j) m → R ≤ m := by
  unfold Short
  rw [P.at_port]
  constructor
  · intro h m p
    by_contra hn
    exact h ⟨m, by omega, p⟩
  · rintro h ⟨m, hm, p⟩
    exact (not_lt_of_ge (h m p)) hm

theorem entry_at_port {R : ℕ} {T : Bool → Bool} {i j : I} {b : Bool}
    {y : V} (h : P.Entry R T (P.port i b) y j) :
    P.Clean R T i j ∧
      FirstStep P.graph R (P.port i b) y (P.port j (T b)) := by
  rcases h.2 with ⟨hi, _⟩ | ⟨a, c, he, hc, hf⟩
  · exact (hi i b rfl).elim
  · obtain ⟨ha, hb⟩ := P.ports he
    subst a
    subst c
    exact ⟨hc, hf⟩

theorem entry_at_interior {R : ℕ} {T : Bool → Bool} {j : I} {x y : V}
    (h : P.Entry R T x y j) (hx : P.Interior x) :
    (∀ b, Within P.graph R x (P.port j b)) ∧
      ∃ b, FirstStep P.graph R x y (P.port j b) := by
  rcases h.2 with ⟨_, ha, hf⟩ | ⟨i, b, he, _⟩
  · exact ⟨ha, hf⟩
  · exact (hx i b he).elim

/-- A retained entry has the exact scalar distance, including when its
    actual source is a boundary port. -/
theorem entry_distance {R D : ℕ} {T : Bool → Bool} {x y : V} {j : I}
    (hR : 0 < R) (hg : P.Geometry R D T) (h : P.Entry R T x y j) :
    hops P.scalar.Adj (P.proj x) (P.label j) = R := by
  have hw : ∃ b, Within P.graph R x (P.port j b) := by
    rcases h.2 with ⟨_, ha, _⟩ | ⟨i, b, he, hc, _⟩
    · exact ⟨false, ha false⟩
    · have hij : i ≠ j := by
        intro hij
        subst j
        have hl := hc.1 0 (Walk.nil _)
        omega
      subst x
      exact ⟨T b, hg.transmit i j hij b⟩
  obtain ⟨b, m, hm, p⟩ := hw
  have q := P.proj_walk p
  rw [P.at_port] at q
  refine Nat.le_antisymm ((hops_le q).trans hm) ?_
  by_contra hn
  exact h.1 ⟨_, Nat.lt_of_not_ge hn, walk_hops ⟨m, q⟩⟩

theorem both_entry_distance {R : ℕ} {x y : V} {j : I}
    (h : P.BothEntry R x y j) :
    hops P.scalar.Adj (P.proj x) (P.label j) = R := by
  obtain ⟨m, hm, p⟩ := (h.2 false).1
  have q := P.proj_walk p
  rw [P.at_port] at q
  refine Nat.le_antisymm ((hops_le q).trans hm) ?_
  by_contra hn
  exact h.1 ⟨_, Nat.lt_of_not_ge hn, walk_hops ⟨m, q⟩⟩

theorem entry_reindex {R : ℕ} {T : Bool → Bool} {x y : V} {j : I}
    (e : I ≃ I) (h : P.Entry R T x y (e j)) :
    (P.reindex e).Entry R T x y j := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨hi, ha, hf⟩ | ⟨i, b, he, hc, hf⟩
  · exact Or.inl ⟨fun l c => hi (e l) c, ha, hf⟩
  · obtain ⟨a, rfl⟩ := e.surjective i
    exact Or.inr ⟨a, b, he, hc, hf⟩

variable [Fintype I]

/-- The exclusion is on the actual second endpoint. A different
    representative of its scalar vertex remains subject to this bound. -/
def Overlap (R H : ℕ) (y : V) (L : I → Prop) : Prop :=
  ∀ z, z ≠ y → tally (fun j => L j ∧ P.ActualShort R z j) ≤ H

structure GoodList (R : ℕ) (T : Bool → Bool) (lo hi H : ℕ)
    (x y : V) (L : I → Prop) : Prop where
  lower : lo ≤ tally L
  upper : tally L ≤ hi
  entries : ∀ j, L j → P.Entry R T x y j
  overlap : P.Overlap R H y L

def Listed (R : ℕ) (T : Bool → Bool) (lo hi H : ℕ) : Prop :=
  ∀ x y, P.graph.Adj x y → ∃ L : I → Prop, P.GoodList R T lo hi H x y L

theorem overlap_subset {R H : ℕ} {y : V} {L M : I → Prop}
    (h : P.Overlap R H y L) (hm : ∀ j, M j → L j) : P.Overlap R H y M := by
  intro z hz
  refine le_trans (tally_mono ?_) (h z hz)
  rintro j ⟨hj, hs⟩
  exact ⟨hm j hj, hs⟩

theorem good_list_reindex {R lo hi H : ℕ} {T : Bool → Bool}
    {x y : V} {L : I → Prop} (e : I ≃ I)
    (h : P.GoodList R T lo hi H x y L) :
    (P.reindex e).GoodList R T lo hi H x y (fun j => L (e j)) := by
  constructor
  · rw [tally_reindex]
    exact h.lower
  · rw [tally_reindex]
    exact h.upper
  · intro j hj
    exact P.entry_reindex e (h.entries (e j) hj)
  · intro z hz
    exact (le_of_eq (tally_reindex (fun j => L j ∧ P.ActualShort R z j) e)).trans
      (h.overlap z hz)

theorem listed_reindex {R lo hi H : ℕ} {T : Bool → Bool}
    (h : P.Listed R T lo hi H) (e : I ≃ I) :
    (P.reindex e).Listed R T lo hi H := by
  intro x y hxy
  obtain ⟨L, hL⟩ := h x y hxy
  exact ⟨_, P.good_list_reindex e hL⟩

/-- At a port, two entries pointing to the same destination force the
    same first edge. Transmission supplies the nonvacuous walk. -/
theorem entry_port_unique {R D : ℕ} {T : Bool → Bool} {i j : I}
    {b : Bool} {y z : V} (hR : 0 < R) (hg : P.Geometry R D T)
    (hy : P.Entry R T (P.port i b) y j)
    (hz : P.Entry R T (P.port i b) z j) : y = z := by
  obtain ⟨hc, hf⟩ := P.entry_at_port hy
  have hij : i ≠ j := by
    intro he
    subst j
    have hl := hc.1 0 (Walk.nil _)
    omega
  obtain ⟨m, hm, p⟩ := hg.transmit i j hij b
  have q := P.proj_walk p
  rw [P.at_port, P.at_port] at q
  have he := Nat.le_antisymm hm (hc.1 m q)
  subst m
  exact hf.unique (P.entry_at_port hz).2 hR p

/-- Double counting the forced first edges at one fixed bit gives a
    lower bound on the entire clean row. -/
theorem clean_row_of_lists [Fintype V] {R D lo hi H : ℕ} {T : Bool → Bool}
    (hR : 0 < R) (hg : P.Geometry R D T) (hl : P.Listed R T lo hi H)
    (i : I) (b : Bool) :
    tally (P.graph.Adj (P.port i b)) * lo ≤ tally (P.Clean R T i) := by
  let x := P.port i b
  let U : V → I → Prop := fun y j => P.graph.Adj x y ∧ P.Entry R T x y j
  calc
    tally (P.graph.Adj (P.port i b)) * lo =
        ∑ y : V, if P.graph.Adj x y then lo else 0 := (sum_test _ _).symm
    _ ≤ ∑ y : V, tally (U y) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases e : P.graph.Adj x y
      · rw [ite_eq_left e]
        obtain ⟨L, hL⟩ := hl x y e
        refine hL.lower.trans (tally_mono ?_)
        intro j hj
        exact ⟨e, hL.entries j hj⟩
      · rw [ite_eq_right e]
        exact Nat.zero_le _
    _ = ∑ j : I, tally (fun y => U y j) := tally_comm U
    _ ≤ ∑ j : I, if P.Clean R T i j then 1 else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hc : P.Clean R T i j
      · rw [ite_eq_left hc]
        apply tally_le_one
        intro y z hy hz
        exact P.entry_port_unique hR hg hy.2 hz.2
      · rw [ite_eq_right hc]
        apply le_of_eq
        apply tally_zero_of_none
        intro y hy
        exact hc (P.entry_at_port hy.2).1
    _ = tally (P.Clean R T i) := by rw [sum_test, Nat.mul_one]

end Entries

/-! Propagation of an individual entry through an assembly. -/

section EntryAssembly

variable (C : I → Piece I V W)

theorem interior_of_not_reserved {g : I} {x : V}
    (h : ∀ b, x ≠ (C g).port g b) :
    (combine C).Interior ((actual C).inc g x) := by
  intro i b he
  obtain ⟨hi, hx⟩ := (actual C).outer_preimage he
  subst i
  exact h b hx

theorem ready_not_short {R : ℕ} {a : (actual C).Node} {j : I}
    (h : (projection C).Ready R a j) : ¬(combine C).Short (2 * R) a j := by
  rintro ⟨m, hm, p⟩
  have hl := (shadows C).clear_lower (R := R) (a := (projection C).send a)
    (j := j) h p
  omega

/-- Actual output restrictions for all possible starts. They apply to
    the first assembly as well, where the child protocol is identity. -/
def OutputRules (R : ℕ) (T : Bool → Bool) (g : I) (x : V) (j : I) : Prop :=
  ∀ i z, (actual C).inc i z = (actual C).inc g x →
    BitRule (C j).graph R ((C j).port i) ((C j).port j) T ∧
    (i ≠ g → BitRule (C i).graph R ((C i).port g) ((C i).port j) T)

/-- A child entry survives when all scalar route tests and the actual
    output restrictions hold. The proof distinguishes an interior
    source, a reserved port and a port newly identified at a join. -/
theorem combine_entry {R : ℕ} {T : Bool → Bool} {g j : I} {x y : V}
    (ht : T = id ∨ T = Bool.not) (htr : (actual C).Transmits T R)
    (he : (C g).Entry R T x y j)
    (hready : (projection C).Ready R ((actual C).inc g x) j)
    (hrules : OutputRules C R T g x j) :
    (combine C).Entry (2 * R) Bool.not ((actual C).inc g x)
      ((actual C).inc g y) j := by
  have hti : Function.Injective T := by
    rcases ht with h | h
    · rw [h]
      exact fun _ _ e => e
    · rw [h]
      exact (actual C).flip_injective
  have hgj := (hready g ((projection C).f g x)
    ((projection C).send_inc g x).symm).distinct
  have hend := (hrules g x rfl).1
  refine ⟨ready_not_short C hready, ?_⟩
  rcases he.2 with ⟨hi, ha, d, hf⟩ | ⟨a, b, hx, hc, hf⟩
  · have alone : ∀ i z, (actual C).inc i z = (actual C).inc g x → i = g := by
      intro i z hz
      by_contra hn
      obtain ⟨b, hx, _⟩ := (actual C).meet (Ne.symm hn) hz.symm
      exact hi i b hx
    refine Or.inl ⟨interior_of_not_reserved C (fun b => hi g b), ?_, ?_⟩
    · exact (actual C).extend_access htr ((actual C).protocol_surjective ht)
        hgj ha
    · exact ⟨T ((actual C).flip d), (projection C).first_at_single
        (g := g) (j := j) (u := x) (v := y) (d := d) hti hready alone hend hf⟩
  · subst x
    by_cases hga : g = a
    · subst a
      have hclear : (shadows C).Clear R g ((shadows C).port g g ()) j :=
        hready g ((shadows C).port g g ()) ((projection C).outer_unit g b).symm
      refine Or.inr ⟨g, b, rfl, clean_of_clear C ht hclear hc.2 hend, ?_⟩
      exact (projection C).first_at_outer (g := g) (j := j) (b := b)
        (v := y) (T := T) hready hc.2 hf (!b)
    · have hor := ((actual C).junction hga b).symm
      have har := hrules a ((actual C).port a g ((actual C).flip b)) hor
      have hajo : (shadows C).inc a
          ((projection C).f a ((actual C).port a g ((actual C).flip b))) =
          (projection C).send ((actual C).inc g ((C g).port a b)) := by
        exact ((projection C).send_inc a
          ((actual C).port a g ((actual C).flip b))).symm.trans
          (congrArg (projection C).send hor)
      have haj := (hready a _ hajo).distinct
      have hne : b ≠ (actual C).flip b := by
        change b ≠ (!b)
        cases b <;> simp
      have hn : ∀ c, (C g).port a b ≠ (C g).port g c := by
        intro c e
        exact hga ((C g).ports e).1.symm
      refine Or.inl ⟨interior_of_not_reserved C hn, ?_, ?_⟩
      · exact (actual C).junction_access htr ht hga hgj haj b (bit_cases C b)
      · refine ⟨T ((actual C).flip (T b)), ?_⟩
        apply (projection C).first_at_join (g := g) (a := a) (j := j)
          (v := y) (b := b) hga hne hti hready (har.2 (Ne.symm hga)) _ hf
        intro i hi
        rcases hi with hi | hi
        · subst i
          exact hend
        · subst i
          exact har.1

/-- At a reserved port, a flexible full-length last transition makes
    both outputs available while preserving the required first edge. -/
theorem combine_both_entry {R D : ℕ} {T : Bool → Bool} {g j : I}
    {b : Bool} {y : V} (hR : 4 ≤ R) (hg : ∀ i, (C i).Geometry R D T)
    (hgj : g ≠ j) (he : (C g).Entry R T ((C g).port g b) y j)
    (hflex : (C j).Flex R g j)
    (hfull : ∀ m, Walk (C j).scalar.Adj ((C j).label g) ((C j).label j) m →
      R ≤ m) :
    (combine C).BothEntry (2 * R) ((combine C).port g b)
      ((actual C).inc g y) j := by
  obtain ⟨hc, hf⟩ := (C g).entry_at_port he
  have hclear := (shadows C).outer_clear hR (child_separated C hg) hgj hc.1 hfull
  have hr := (projection C).ready_outer (b := b) hclear
  have ha := (actual C).flexible_last (child_transmits C hg) hgj hflex
  refine ⟨ready_not_short C hr, ?_⟩
  intro c
  exact ⟨ha b c, (projection C).first_at_outer (g := g) (j := j)
    (b := b) (v := y) (T := T) hr hc.2 hf c⟩

/-- Two adjacent transitions followed by a transmitting transition
    supply the other output at the first assembly. The direct route
    already supplies the complemented output. -/
theorem flex_of_two_steps (htr : (actual C).Transmits id 2)
    {d j : I} (hdj : d ≠ j)
    (h : ∀ b, ∃ l, d ≠ l ∧ l ≠ j ∧
      (C d).graph.Adj ((C d).port d b) ((C d).port l b) ∧
      (C l).graph.Adj ((C l).port d (!b)) ((C l).port j (!b))) :
    (combine C).Flex 4 d j := by
  intro b c
  rcases bit_cases C b c with he | he
  · subst c
    obtain ⟨l, hdl, hlj, e, f⟩ := h b
    have p : Walk (actual C).graph.Adj ((actual C).outer d b)
        ((actual C).inc d ((actual C).port d l b)) 1 :=
      (actual C).inc_walk (i := d) (x := (actual C).port d d b)
        (y := (actual C).port d l b) (Walk.one_iff.mpr e)
    have q : Walk (actual C).graph.Adj
        ((actual C).inc l ((actual C).port l d ((actual C).flip b)))
        ((actual C).inc l ((actual C).port l j ((actual C).flip b))) 1 :=
      (actual C).inc_walk (i := l) (x := (actual C).port l d ((actual C).flip b))
        (y := (actual C).port l j ((actual C).flip b)) (Walk.one_iff.mpr f)
    rw [(actual C).junction hdl b] at p
    rw [(actual C).junction hlj ((actual C).flip b), (actual C).twice] at q
    obtain ⟨m, hm, z⟩ := htr j l j hlj b
    exact ⟨1 + (1 + m), by omega, p.join (q.join ((actual C).inc_walk z))⟩
  · subst c
    exact (actual C).transmit htr hdj b

end EntryAssembly

/-! Retention at child radius at least four. The initial selection
    uses the clean pools. A separate count bounds the positions lost
    to nondirect routes. -/

section Retention

variable (C : I → Piece I V W)

/-- The clean transitions tested after selecting a child list. -/
def Pass (R : ℕ) (T : Bool → Bool) (g : I) (x : V) (j : I) : Prop :=
  ∀ i z, (actual C).inc i z = (actual C).inc g x →
    i ≠ j ∧ (C j).Clean R T i j ∧ (i ≠ g → (C i).Clean R T g j)

theorem pass_rules {R : ℕ} {T : Bool → Bool} {g j : I} {x : V}
    (h : Pass C R T g x j) : OutputRules C R T g x j := by
  intro i z hz
  obtain ⟨_, he, ha⟩ := h i z hz
  exact ⟨he.2, fun hi => (ha hi).2⟩

/-- Only intermediate children different from the edge's own child
    need a separate intersection estimate. -/
def Obstruction (R : ℕ) (g i : I) (x : V) (j : I) : Prop :=
  ∃ l, l ≠ g ∧ (C i).Short 3 x l ∧
    ((shadows C).Link R l i j ∨ (shadows C).InShort R l j)

def AtRisk (R : ℕ) (g : I) (x : V) (j : I) : Prop :=
  ∃ i z, (actual C).inc i z = (actual C).inc g x ∧ Obstruction C R g i z j

/-- The possible return to child g from a second starting child is
    handled by the original child entry, without an independence test
    against that same child. -/
theorem ready_of_pass {R : ℕ} {T : Bool → Bool} {g j : I} {x y : V}
    (hR : 4 ≤ R) (hs : (shadows C).Separated R)
    (he : (C g).Entry R T x y j) (hp : Pass C R T g x j)
    (hn : ¬AtRisk C R g x j) :
    (projection C).Ready R ((actual C).inc g x) j := by
  apply (projection C).ready_of_starts (reflects C)
  intro i z hz
  obtain ⟨hij, hend, halt⟩ := hp i z hz
  refine ⟨hij, ?_, hend.1, ?_⟩
  · intro m p
    by_cases hi : i = g
    · subst i
      have hzx := (actual C).inc_injective g hz
      subst z
      by_contra hlow
      exact he.1 ⟨m, by omega, p⟩
    · obtain ⟨b, hzb, _⟩ := (actual C).meet hi hz
      change z = (C i).port g b at hzb
      change Walk (C i).scalar.Adj ((C i).proj z) ((C i).label j) m at p
      rw [hzb, (C i).at_port] at p
      exact (halt hi).1 m p
  · apply (shadows C).no_detour_large hR hs
    intro l hil _ hw
    by_cases hlg : l = g
    · subst l
      obtain ⟨b, _, hx⟩ := (actual C).meet hil hz
      change x = (C g).port i ((actual C).flip b) at hx
      have hfull := he.1
      rw [hx] at hfull
      exact ⟨((C g).not_short_port_iff).mp hfull, (hp g x rfl).2.1.1⟩
    · obtain ⟨m, hm, p⟩ := hw
      have hnear : (C i).Short 3 z l := ⟨m, by omega, p⟩
      have havoid : ¬((shadows C).Link R l i j ∨ (shadows C).InShort R l j) :=
        fun h => hn ⟨i, z, hz, l, hlg, hnear, h⟩
      constructor
      · intro s q
        by_contra hlow
        exact havoid (Or.inl ⟨s, by omega, q⟩)
      · intro t q
        by_contra hlow
        exact havoid (Or.inr ((shadows C).link_reverse
          (R := R) (i := j) (a := l) (b := j) ⟨t, by omega, q⟩))

variable [Fintype I]

/-- These are the two intersection estimates required on the image of
    the child list before making any retention tests. -/
structure SparseOn (R z : ℕ) (g : I) (L : I → Prop) : Prop where
  other : ∀ i, i ≠ g → ∀ x,
    tally (fun j => L j ∧ (C i).Short R x j) ≤ z
  incoming : ∀ i, tally (fun j => L j ∧ (shadows C).InShort R i j) ≤ z

theorem sparse_link {R z : ℕ} {g l : I} {L : I → Prop}
    (h : SparseOn C R z g L) (hl : l ≠ g) (i : I) :
    tally (fun j => L j ∧ (shadows C).Link R l i j) ≤ z := by
  refine le_trans (tally_mono ?_) (h.other l hl ((C l).port i false))
  rintro j ⟨hj, hp⟩
  refine ⟨hj, ?_⟩
  unfold Short
  rw [(C l).at_port]
  exact hp

/-- Count all detour exclusions for one starting representation. -/
theorem obstruction_count {R v z : ℕ} {g : I} {L : I → Prop}
    (hR : 4 ≤ R) (h : SparseOn C R z g L)
    (hdeep : ∀ i x, tally ((C i).Short (R - 1) x) ≤ v) (i : I) (x : V) :
    tally (fun j => L j ∧ Obstruction C R g i x j) ≤ v * (z + z) := by
  let U : I → Prop := fun l => l ≠ g ∧ (C i).Short 3 x l
  let Q : I → I → Prop := fun l j => L j ∧
    ((shadows C).Link R l i j ∨ (shadows C).InShort R l j)
  have hu : tally U ≤ v := by
    refine le_trans (tally_mono ?_) (hdeep i x)
    rintro l ⟨_, m, hm, p⟩
    exact ⟨m, by omega, p⟩
  refine le_trans (tally_cover (n := z + z) U Q ?_ ?_)
    (Nat.mul_le_mul_right _ hu)
  · rintro j ⟨hj, l, hl, hnear, hbad⟩
    exact ⟨l, ⟨hl, hnear⟩, hj, hbad⟩
  · intro l hl
    exact (tally_inter_or L ((shadows C).Link R l i)
      ((shadows C).InShort R l)).trans
        (Nat.add_le_add (sparse_link C h hl.1 i) (h.incoming l))

variable [Fintype V]

theorem risk_count {R v z : ℕ} {g : I} {L : I → Prop}
    (hR : 4 ≤ R) (h : SparseOn C R z g L)
    (hdeep : ∀ i x, tally ((C i).Short (R - 1) x) ≤ v) (x : V) :
    tally (fun j => L j ∧ AtRisk C R g x j) ≤ 2 * (v * (z + z)) := by
  refine (actual C).tally_starts ((actual C).inc g x)
    (fun i w j => L j ∧ Obstruction C R g i w j) ?_ ?_
  · rintro j ⟨hj, i, w, hw, hbad⟩
    exact ⟨i, w, hw, hj, hbad⟩
  · intro i w _
    exact obstruction_count C hR h hdeep i w

/-- The inherited overlap allowance is charged once. A second start
    is controlled by the other-child estimates. The distinction is
    important when the actual replacement shares a scalar image with
    the old neighbor. -/
theorem combine_overlap {R H z d : ℕ} {g : I} {y : V} {L : I → Prop}
    (hR : 4 ≤ R) (hs : (shadows C).Separated R)
    (hchild : (C g).Overlap R H y L) (h : SparseOn C R z g L)
    (hv : ∀ a, tally ((combine C).Short (2 * R - 1) a) ≤ d) :
    (combine C).Overlap (2 * R) (H + d + 2 + 6 * z) ((actual C).inc g y) L := by
  intro a ha
  let U : I → Prop := fun j => ∃ x, (actual C).inc g x = a ∧
    (C g).ActualShort R x j
  let M : I → Prop := fun j => L j ∧ ¬U j
  have hu : tally (fun j => L j ∧ U j) ≤ H := by
    by_cases hp : ∃ x, (actual C).inc g x = a
    · obtain ⟨x, hx⟩ := hp
      have hxy : x ≠ y := by
        intro he
        subst x
        exact ha hx.symm
      refine le_trans (tally_mono ?_) (hchild x hxy)
      rintro j ⟨hj, w, hw, hshort⟩
      have he := (actual C).inc_injective g (hw.trans hx.symm)
      subst w
      exact ⟨hj, hshort⟩
    · have hzero : ∀ j, ¬(L j ∧ U j) := by
        rintro j ⟨_, x, hx, _⟩
        exact hp ⟨x, hx⟩
      rw [tally_zero_of_none hzero]
      exact Nat.zero_le _
  have hlocal : ∀ i x, (actual C).inc i x = a →
      tally (fun j => M j ∧ (actual C).localActual R i x j) ≤ z := by
    intro i x hx
    by_cases hi : i = g
    · subst i
      have hzero : ∀ j, ¬(M j ∧ (actual C).localActual R g x j) := by
        rintro j ⟨⟨_, hn⟩, hshort⟩
        exact hn ⟨x, hx, hshort⟩
      rw [tally_zero_of_none hzero]
      exact Nat.zero_le _
    · refine le_trans (tally_mono ?_) (h.other i hi x)
      rintro j ⟨hm, hshort⟩
      exact ⟨hm.1, (C i).actual_short_implies_short hshort⟩
  have hend : ∀ i, tally (fun j => M j ∧ (shadows C).InShort R i j) ≤ z := by
    intro i
    refine le_trans (tally_mono ?_) (h.incoming i)
    rintro j ⟨hm, hp⟩
    exact ⟨hm.1, hp⟩
  have hvia := (projection C).actual_bypass_large hR hs M hend
  have hm := (projection C).actual_overlap (R := R) (by omega) hs a M (hv a)
    hlocal hend (fun i x _ => hvia i x)
  have hsub : ∀ j, L j ∧ (combine C).ActualShort (2 * R) a j →
      (L j ∧ U j) ∨ (M j ∧ (actual C).parentActual (2 * R) a j) := by
    rintro j ⟨hj, hp⟩
    by_cases hj' : U j
    · exact Or.inl ⟨hj, hj'⟩
    · exact Or.inr ⟨⟨hj, hj'⟩, hp⟩
  refine (tally_mono hsub).trans ((tally_or_le _ _).trans
    ((Nat.add_le_add hu hm).trans ?_))
  omega

/-- A finite retention theorem for one oriented edge. Only the number
    passing the clean-transition tests is assumed. Every detour loss
    is bounded here and every retained entry is verified. -/
theorem combine_good_list {R D old lo hi H v z d : ℕ} {T : Bool → Bool}
    {g : I} {x y : V} {L : I → Prop}
    (hR : 4 ≤ R) (ht : T = id ∨ T = Bool.not)
    (hg : ∀ i, (C i).Geometry R D T)
    (hdeep : ∀ i w, tally ((C i).Short (R - 1) w) ≤ v)
    (hv : ∀ a, tally ((combine C).Short (2 * R - 1) a) ≤ d)
    (hL : (C g).GoodList R T old hi H x y L)
    (h : SparseOn C R z g L)
    (hkeep : lo + 2 * (v * (z + z)) ≤
      tally (fun j => L j ∧ Pass C R T g x j)) :
    ∃ M : I → Prop, (∀ j, M j → L j) ∧
      (combine C).GoodList (2 * R) Bool.not lo hi (H + d + 2 + 6 * z)
        ((actual C).inc g x) ((actual C).inc g y) M := by
  let M : I → Prop := fun j => (L j ∧ Pass C R T g x j) ∧ ¬AtRisk C R g x j
  have hsub : ∀ j, M j → L j := fun _ hj => hj.1.1
  have hs := child_separated C hg
  refine ⟨M, hsub, ?_, (tally_mono hsub).trans hL.upper, ?_, ?_⟩
  · apply tally_prune (Q := AtRisk C R g x) hkeep
    refine le_trans (tally_mono ?_) (risk_count C hR h hdeep x)
    rintro j ⟨⟨hj, _⟩, hr⟩
    exact ⟨hj, hr⟩
  · rintro j ⟨⟨hj, hp⟩, hn⟩
    have he := hL.entries j hj
    exact combine_entry C ht (child_transmits C hg) he
      (ready_of_pass C hR hs he hp hn) (pass_rules C hp)
  · exact (combine C).overlap_subset (combine_overlap C hR hs hL.overlap h hv) hsub

/-- Simultaneous deterministic induction step for every oriented edge.
    The hypotheses on the placements refer only to child lists and to
    their pre-pruning intersection and retention counts. -/
theorem combine_listed {R D old lo hi H v z d : ℕ} {T : Bool → Bool}
    (hR : 4 ≤ R) (ht : T = id ∨ T = Bool.not)
    (hg : ∀ i, (C i).Geometry R D T)
    (hdeep : ∀ i w, tally ((C i).Short (R - 1) w) ≤ v)
    (hv : ∀ a, tally ((combine C).Short (2 * R - 1) a) ≤ d)
    (hplace : ∀ g x y, (C g).graph.Adj x y → ∃ L : I → Prop,
      (C g).GoodList R T old hi H x y L ∧ SparseOn C R z g L ∧
      lo + 2 * (v * (z + z)) ≤ tally (fun j => L j ∧ Pass C R T g x j)) :
    (combine C).Listed (2 * R) Bool.not lo hi (H + d + 2 + 6 * z) := by
  intro a b e
  obtain ⟨g, x, y, hx, hy, he⟩ := e
  subst a
  subst b
  obtain ⟨L, hL, h, hk⟩ := hplace g x y he
  obtain ⟨M, _, hM⟩ := combine_good_list C hR ht hg hdeep hv hL h hk
  exact ⟨M, hM⟩

end Retention

end Piece

namespace Base

variable {K : Type*} [Field K] {S : Set K} {I : Type*}

/-- The first assembly can obtain flexibility through two one-edge
    transitions in the specified layers, followed by a base route of
    length at most two. -/
theorem first_flexible (σ : I → Bool → I ≃ Label S) {d j : I} (hdj : d ≠ j)
    (h : ∀ b, ∃ l, d ≠ l ∧ l ≠ j ∧
      (graph S).Adj (boundary (σ d) b d) (boundary (σ d) b l) ∧
      (graph S).Adj (boundary (σ l) (!b) d) (boundary (σ l) (!b) j)) :
    (Piece.combine (fun i => piece (σ i))).Flex 4 d j := by
  exact Piece.flex_of_two_steps (fun i => piece (σ i)) (base_transmits σ) hdj h

variable [Fintype K]

/-- Before assembling, an adjacent-port position with full scalar
    distance gives a valid child entry. No condition on the relative
    permutation of the two layers is required. -/
theorem piece_entry (σ : Bool → I ≃ Label S) {x y : Vertex S} {j : I}
    (e : (graph S).Adj x y) (hj : j ∈ near σ y)
    (hn : ¬(piece σ).Short 2 x j) : (piece σ).Entry 2 id x y j := by
  have hd : hops (scalarGraph σ).Adj (collapse σ x) (.inl j) = 2 := by
    refine Nat.le_antisymm (scalar_cap σ x j) ?_
    by_contra h
    exact hn ((piece_short_iff σ 2 x j).mpr (by omega))
  have hf : FirstStep (graph S) 2 x y (boundary σ y.1 j) :=
    forced_first σ e hj hd
  refine ⟨hn, ?_⟩
  by_cases ho : Ordinary x.2
  · refine Or.inl ⟨?_, ?_, y.1, hf⟩
    · intro i b he
      exact (ordinary_iff _).mp ho (σ b i) (congrArg Prod.snd he)
    · intro b
      exact (to_node_two_iff (x := x) (b := b) (p := σ b j)).mpr (Or.inr ho)
  · obtain ⟨i, hx⟩ := boundary_of_not_ordinary σ x ho
    have hy : y.1 = x.1 := by
      have e' : (graph S).Adj y (boundary σ x.1 i) := by
        rw [← hx]
        exact (graph S).symm e
      exact (adj_node_iff.mp e').1
    have hlab : (piece σ).proj x = (piece σ).label i :=
      (congrArg (piece σ).proj hx).trans ((piece σ).at_port i x.1)
    refine Or.inr ⟨i, x.1, hx, ⟨?_, ?_⟩, ?_⟩
    · intro m p
      by_contra hlow
      apply hn
      unfold Piece.Short
      rw [hlab]
      exact ⟨m, by omega, p⟩
    · intro b c hw
      obtain ⟨m, hm, p⟩ := hw
      by_contra hne
      have hbc : b ≠ c := fun he => hne he.symm
      exact opposite_ports hbc (σ b i) (σ c j) hm p
    · rw [hy] at hf
      exact hf

/-- Preliminary list after the scalar route exclusions at height one. -/
def initialList (σ : I → Bool → I ≃ Label S) (g : I) (x y : Vertex S)
    (j : I) : Prop :=
  j ∈ near (σ g) y ∧ (joinProjection σ).Ready 2 ((actualJoin σ).inc g x) j

theorem first_entry (σ : I → Bool → I ≃ Label S) {g j : I} {x y : Vertex S}
    (e : (graph S).Adj x y) (hj : initialList σ g x y j) :
    (Piece.combine (fun i => piece (σ i))).Entry 4 Bool.not
      ((actualJoin σ).inc g x) ((actualJoin σ).inc g y) j := by
  have hc := hj.2 g ((joinProjection σ).f g x)
    ((joinProjection σ).send_inc g x).symm
  have hn : ¬(piece (σ g)).Short 2 x j := by
    rintro ⟨m, hm, p⟩
    exact (not_lt_of_ge (hc.first_full m p)) hm
  have he := piece_entry (σ g) e hj.1 hn
  refine Piece.combine_entry (fun i => piece (σ i)) (R := 2) (T := id)
    (g := g) (j := j) (x := x) (y := y) (Or.inl rfl) (base_transmits σ)
    he hj.2 ?_
  intro i z _
  exact ⟨base_bit_rule σ j i j, fun _ => base_bit_rule σ i g j⟩

variable [Fintype I]

theorem near_tally (σ : Bool → I ≃ Label S) (x : Vertex S) :
    tally (fun j => j ∈ near σ x) = (near σ x).card := by
  have he : counted (fun j => j ∈ near σ x) = near σ x := by
    ext j
    rw [mem_counted]
  rw [tally_counted, he]

theorem near_inter_tally (σ : Bool → I ≃ Label S) {x y : Vertex S}
    (hb : x.1 = y.1) (hne : x ≠ y) :
    tally (fun j => j ∈ near σ x ∧ j ∈ near σ y) ≤ 1 := by
  rw [tally_counted]
  refine le_trans (Finset.card_le_card ?_) (near_inter σ hb hne)
  intro j hj
  rw [mem_counted] at hj
  exact Finset.mem_inter.mpr hj

/-- Actual short first segments at height zero consist of at most one
    coincident position and the intersection of the two neighbor lists. -/
theorem base_actual_intersection (σ : I → Bool → I ≃ Label S)
    {L : I → Prop} {z : ℕ} (i : I) (x : Vertex S)
    (h : tally (fun j => L j ∧ j ∈ near (σ i) x) ≤ z) :
    tally (fun j => L j ∧ (actualJoin σ).localActual 2 i x j) ≤ 1 + z := by
  let P : I → Prop := fun j => x = boundary (σ i) x.1 j
  have hp : tally P ≤ 1 := by
    apply tally_le_one
    intro j l hj hl
    exact boundary_injective (σ i) x.1 (hj.symm.trans hl)
  have hsub : ∀ j, L j ∧ (actualJoin σ).localActual 2 i x j →
      P j ∨ (L j ∧ j ∈ near (σ i) x) := by
    rintro j ⟨hj, he⟩
    rcases (base_actual_short_iff σ i x j).mp he with h₁ | h₂
    · exact Or.inl h₁
    · exact Or.inr ⟨hj, h₂⟩
  exact (tally_mono hsub).trans ((tally_or_le _ _).trans (Nat.add_le_add hp h))

/-- The first list theorem uses actual neighbor intersections across
    independent layers, the last-segment count and the special
    radius-two bypass count. Within one layer the intersection estimate
    is proved by the incidence equations. -/
theorem first_good_list (σ : I → Bool → I ≃ Label S) {g : I} {x y : Vertex S}
    {lo z d t : ℕ} (e : (graph S).Adj x y) (hz : 1 ≤ z)
    (hkeep : lo ≤ tally (initialList σ g x y))
    (hv : ∀ a, tally ((joinProjection σ).parentShort 3 a) ≤ d)
    (hcross : ∀ i (w : Vertex S), i ≠ g ∨ w.1 ≠ y.1 →
      tally (fun j => j ∈ near (σ g) y ∧ j ∈ near (σ i) w) ≤ z)
    (hend : ∀ i, tally (fun j => j ∈ near (σ g) y ∧
      (scalarJoin σ).InShort 2 i j) ≤ z)
    (hvia : ∀ i w, (actualJoin σ).inc i w ≠ (actualJoin σ).inc g y →
      tally (fun j => j ∈ near (σ g) y ∧
        (actualJoin σ).actualBypass (scalarJoin σ) 2 i w j) ≤ t) :
    (Piece.combine (fun i => piece (σ i))).GoodList 4 Bool.not lo (Fintype.card K)
      (d + 2 * (1 + ((1 + z) + (z + t))))
      ((actualJoin σ).inc g x) ((actualJoin σ).inc g y) (initialList σ g x y) := by
  let L : I → Prop := fun j => j ∈ near (σ g) y
  have hsub : ∀ j, initialList σ g x y j → L j := fun _ h => h.1
  refine ⟨hkeep, ?_, fun _ hj => first_entry σ e hj, ?_⟩
  · refine (tally_mono hsub).trans ?_
    exact (le_of_eq (near_tally (σ g) y)).trans (near_bounds (σ g) y).2
  · intro a ha
    have hlocal : ∀ i w, (actualJoin σ).inc i w = a →
        tally (fun j => L j ∧ (actualJoin σ).localActual 2 i w j) ≤ 1 + z := by
      intro i w hw
      apply base_actual_intersection σ i w
      by_cases hi : i = g
      · subst i
        by_cases hb : w.1 = y.1
        · have hne : y ≠ w := by
            intro he
            subst w
            exact ha hw.symm
          exact (near_inter_tally (σ g) hb.symm hne).trans hz
        · exact hcross g w (Or.inr hb)
      · exact hcross i w (Or.inl hi)
    have hbypass : ∀ i w, (actualJoin σ).inc i w = a →
        tally (fun j => L j ∧ (actualJoin σ).actualBypass (scalarJoin σ) 2 i w j) ≤ t := by
      intro i w hw
      exact hvia i w (fun h => ha (hw.symm.trans h))
    have hbound := (joinProjection σ).actual_overlap (R := 2) (by omega)
      (base_separated σ) a L (hv a) hlocal hend hbypass
    refine le_trans (tally_mono ?_) hbound
    rintro j ⟨hj, hp⟩
    exact ⟨hsub j hj, hp⟩

/-- The degree at an outer port of the first assembly is at least the
    number of its adjacent ports in its original base layer. -/
theorem first_port_degree (σ : I → Bool → I ≃ Label S)
    [Fintype (actualJoin σ).Node] (i : I) (b : Bool) :
    Fintype.card ↥S - 1 ≤
      tally ((actualJoin σ).graph.Adj ((actualJoin σ).outer i b)) := by
  let x := boundary (σ i) b i
  let f : I → (actualJoin σ).Node := fun j =>
    (actualJoin σ).inc i (boundary (σ i) x.1 j)
  have hf : Function.Injective f := by
    intro a c h
    exact boundary_injective (σ i) x.1 ((actualJoin σ).inc_injective i h)
  have hsub : (near (σ i) x).image f ⊆
      counted ((actualJoin σ).graph.Adj ((actualJoin σ).outer i b)) := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    rw [mem_counted]
    exact (actualJoin σ).inc_adj (i := i) (x := x)
      (y := boundary (σ i) x.1 j) ((mem_near (σ i)).mp hj)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf] at hcard
  rw [tally_counted]
  have hl := (near_bounds (σ i) x).1
  omega

/-- At height one, lists of length lo for all oriented edges give at
    least (p-1) times lo clean destinations in every row. -/
theorem first_clean_count (σ : I → Bool → I ≃ Label S)
    [Fintype (actualJoin σ).Node] {lo hi H : ℕ}
    (hs : S.Nonempty) (ho : NoOppositeShortcuts σ)
    (hl : (Piece.combine (fun i => piece (σ i))).Listed 4 Bool.not lo hi H)
    (i : I) :
    (Fintype.card ↥S - 1) * lo ≤
      tally ((Piece.combine (fun a => piece (σ a))).Clean 4 Bool.not i) := by
  have hd := first_port_degree σ i false
  have hc := (Piece.combine (fun a => piece (σ a))).clean_row_of_lists
    (R := 4) (D := 10) (T := Bool.not) (by omega)
    (piece_join_geometry σ hs ho) hl i false
  refine le_trans ?_ hc
  exact Nat.mul_le_mul_right lo (tally_change_instance hd)

end Base

end

end FE207



namespace FE207

open scoped Classical

noncomputable section

/-! Final gluing. A region has two copies. The labeling in each region
    bijects the other regions with the boundary labels of its copies.
    The value of pos on the diagonal is never used for a junction. -/

structure Regions (J I V W : Type*) where
  part : J → Bool → Piece I V W
  pos : J → J → I
  other : J → I → J
  other_ne : ∀ i l, i ≠ other i l
  pos_other : ∀ i l, pos i (other i l) = l
  other_pos : ∀ i j, i ≠ j → other i (pos i j) = j

namespace Regions

variable {J I V W : Type*} (N : Regions J I V W)

section QuotientConstruction

theorem pos_injective {i j l : J} (hij : i ≠ j) (hil : i ≠ l)
    (h : N.pos i j = N.pos i l) : j = l := by
  exact (N.other_pos i j hij).symm.trans
    ((congrArg (N.other i) h).trans (N.other_pos i l hil))

def port (i : J) (a : Bool) (j : J) (b : Bool) : V :=
  (N.part i a).port (N.pos i j) b

theorem port_injective {i j l : J} {a b c : Bool}
    (hij : i ≠ j) (hil : i ≠ l)
    (h : N.port i a j b = N.port i a l c) : j = l ∧ b = c := by
  obtain ⟨hp, hb⟩ := (N.part i a).ports h
  exact ⟨N.pos_injective hij hil hp, hb⟩

/-- The two bit coordinates are transposed at every external junction. -/
def paired (x y : J × Bool × V) : Prop :=
  x = y ∨ (x.1 ≠ y.1 ∧
    x.2.2 = N.port x.1 x.2.1 y.1 y.2.1 ∧
    y.2.2 = N.port y.1 y.2.1 x.1 x.2.1)

theorem paired_symm {x y : J × Bool × V} (h : N.paired x y) :
    N.paired y x := by
  rcases h with he | ⟨hne, hx, hy⟩
  · exact Or.inl he.symm
  · exact Or.inr ⟨Ne.symm hne, hy, hx⟩

theorem paired_trans {x y z : J × Bool × V} (h : N.paired x y)
    (k : N.paired y z) : N.paired x z := by
  rcases h with he | ⟨hxy, hx, hy⟩
  · subst y
    exact k
  rcases k with he | ⟨hyz, hy', hz⟩
  · subst z
    exact Or.inr ⟨hxy, hx, hy⟩
  obtain ⟨hi, ha⟩ := N.port_injective (Ne.symm hxy) hyz (hy.symm.trans hy')
  left
  refine Prod.ext hi (Prod.ext ha ?_)
  rw [hx, hz, hi, ha]

def gluing : Setoid (J × Bool × V) where
  r := N.paired
  iseqv := by
    constructor
    · intro x
      exact Or.inl rfl
    · intro x y h
      exact N.paired_symm h
    · intro x y z h k
      exact N.paired_trans h k

abbrev Node := Quotient N.gluing

def inc (i : J) (a : Bool) (x : V) : N.Node :=
  Quotient.mk N.gluing (i, a, x)

theorem inc_eq {i j : J} {a b : Bool} {x y : V} :
    N.inc i a x = N.inc j b y ↔ N.paired (i, a, x) (j, b, y) := by
  change Quotient.mk N.gluing (i, a, x) = Quotient.mk N.gluing (j, b, y) ↔ _
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

theorem cover : Function.Surjective
    (fun p : J × Bool × V => N.inc p.1 p.2.1 p.2.2) := by
  intro z
  obtain ⟨p, hp⟩ := Quotient.exists_rep z
  exact ⟨p, hp⟩

theorem node_card_le [Fintype J] [Fintype V] [Fintype N.Node] :
    Fintype.card N.Node ≤ Fintype.card J * (2 * Fintype.card V) := by
  have h := Fintype.card_le_of_surjective _ N.cover
  simpa only [Fintype.card_prod, Fintype.card_bool] using h

theorem same_region {i : J} {a b : Bool} {x y : V}
    (h : N.inc i a x = N.inc i b y) : a = b ∧ x = y := by
  rcases N.inc_eq.mp h with he | ⟨hne, _⟩
  · have h' := congrArg Prod.snd he
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  · exact (hne rfl).elim

theorem inc_injective (i : J) (a : Bool) : Function.Injective (N.inc i a) := by
  intro x y h
  exact (N.same_region h).2

theorem meet {i j : J} {a b : Bool} {x y : V} (hij : i ≠ j)
    (h : N.inc i a x = N.inc j b y) :
    x = N.port i a j b ∧ y = N.port j b i a := by
  rcases N.inc_eq.mp h with he | ⟨_, hx, hy⟩
  · exact (hij (congrArg Prod.fst he)).elim
  · exact ⟨hx, hy⟩

theorem junction {i j : J} (hij : i ≠ j) (a b : Bool) :
    N.inc i a (N.port i a j b) = N.inc j b (N.port j b i a) :=
  N.inc_eq.mpr (Or.inr ⟨hij, rfl, rfl⟩)

/-- Internal targets have exactly one representative. -/
theorem interior_preimage {i j : J} {a d : Bool} {x t : V}
    (ht : (N.part j d).Interior t) (h : N.inc i a x = N.inc j d t) :
    i = j ∧ a = d ∧ x = t := by
  by_cases hij : i = j
  · subst i
    exact ⟨rfl, N.same_region h⟩
  · exact (ht (N.pos j i) a (N.meet hij h).2).elim

/-- There are exactly the two possible starts at an external junction. -/
theorem port_preimage {i l k : J} {a b c : Bool} {x : V}
    (hil : i ≠ l)
    (h : N.inc k c x = N.inc i a (N.port i a l b)) :
    (k = i ∧ c = a ∧ x = N.port i a l b) ∨
    (k = l ∧ c = b ∧ x = N.port l b i a) := by
  by_cases hki : k = i
  · subst k
    exact Or.inl ⟨rfl, N.same_region h⟩
  obtain ⟨hp, hx⟩ := N.meet (Ne.symm hki) h.symm
  obtain ⟨hlk, hbc⟩ := N.port_injective hil (Ne.symm hki) hp
  subst k
  subst c
  exact Or.inr ⟨rfl, rfl, hx⟩

def graph : SimpleGraph N.Node where
  Adj u v := ∃ i a x y, N.inc i a x = u ∧ N.inc i a y = v ∧
    (N.part i a).graph.Adj x y
  symm := by
    rintro u v ⟨i, a, x, y, hx, hy, e⟩
    exact ⟨i, a, y, x, hy, hx, (N.part i a).graph.symm e⟩
  loopless := by
    rintro u ⟨i, a, x, y, hx, hy, e⟩
    have he := N.inc_injective i a (hx.trans hy.symm)
    subst y
    exact (N.part i a).graph.loopless _ e

theorem inc_adj {i : J} {a : Bool} {x y : V}
    (e : (N.part i a).graph.Adj x y) :
    N.graph.Adj (N.inc i a x) (N.inc i a y) :=
  ⟨i, a, x, y, rfl, rfl, e⟩

theorem inc_walk {i : J} {a : Bool} {x y : V} {m : ℕ}
    (p : Walk (N.part i a).graph.Adj x y m) :
    Walk N.graph.Adj (N.inc i a x) (N.inc i a y) m := by
  induction p with
  | nil => exact Walk.nil _
  | @cons x y z n e _ ih =>
    exact Walk.cons (N.inc_adj (i := i) (a := a) e) ih

/-- An edge cannot belong to two different copies. Distinct regions'
    specified copies meet at a single vertex. -/
theorem edge_copy_unique {i j : J} {a b : Bool} {x y z w : V}
    (e : (N.part i a).graph.Adj x y)
    (hx : N.inc i a x = N.inc j b z) (hy : N.inc i a y = N.inc j b w) :
    i = j ∧ a = b := by
  by_cases hij : i = j
  · subst j
    exact ⟨rfl, (N.same_region hx).1⟩
  have hxy := (N.meet hij hx).1.trans (N.meet hij hy).1.symm
  subst y
  exact ((N.part i a).graph.loopless _ e).elim

end QuotientConstruction

section UpperDistances

def Geometry (M D : ℕ) : Prop :=
  ∀ i a, (N.part i a).Geometry M D Bool.not

/-- The bit required at the exit is the target copy's first bit.
    The entry bit in that copy is the source copy's first bit. -/
theorem via {i j : J} {a d : Bool} {x t : V} {R : ℕ} (hij : i ≠ j)
    (hx : Within (N.part i a).graph R x (N.port i a j d))
    (ht : Within (N.part j d).graph R t (N.port j d i a)) :
    Within N.graph (2 * R) (N.inc i a x) (N.inc j d t) := by
  obtain ⟨m, hm, p⟩ := hx
  obtain ⟨n, hn, q⟩ := ht.reverse
  have p' := N.inc_walk (i := i) (a := a) p
  rw [N.junction hij a d] at p'
  exact ⟨m + n, by omega, p'.join (N.inc_walk (i := j) (a := d) q)⟩

theorem cross_cap {M D : ℕ} (hg : N.Geometry M D)
    {i j : J} (hij : i ≠ j) (a d : Bool) (x t : V) :
    Within N.graph (2 * D) (N.inc i a x) (N.inc j d t) := by
  exact N.via hij ((hg i a).cap x _) ((hg j d).cap t _)

/-- Going through a second region suffices even for two different
    copies of the same region. -/
theorem cap [Nonempty I] {M D : ℕ} (hg : N.Geometry M D) (u v : N.Node) :
    Within N.graph (3 * D) u v := by
  obtain ⟨⟨i, a, x⟩, hu⟩ := N.cover u
  obtain ⟨⟨j, d, t⟩, hv⟩ := N.cover v
  change N.inc i a x = u at hu
  change N.inc j d t = v at hv
  subst u
  subst v
  by_cases hij : i = j
  · subst j
    obtain ⟨r⟩ := ‹Nonempty I›
    let l := N.other i r
    have hil : i ≠ l := N.other_ne i r
    obtain ⟨m, hm, p⟩ := (hg i a).cap x (N.port i a l false)
    have p' := N.inc_walk (i := i) (a := a) p
    rw [N.junction hil a false] at p'
    obtain ⟨n, hn, q⟩ := N.cross_cap hg (Ne.symm hil) false d
      (N.port l false i a) t
    exact ⟨m + n, by omega, p'.join q⟩
  · obtain ⟨n, hn, p⟩ := N.cross_cap hg hij a d x t
    exact ⟨n, by omega, p⟩

theorem connected [Nonempty I] {M D : ℕ} (hg : N.Geometry M D) :
    Connected N.graph := by
  intro u v
  obtain ⟨n, _, p⟩ := N.cap hg u v
  exact ⟨n, p⟩

theorem access_of_no_miss {i j : J} {a : Bool} {x : V} {M : ℕ}
    (hx : (N.part i a).Interior x)
    (hn : ¬(N.part i a).Miss M x (N.pos i j)) (b : Bool) :
    Within (N.part i a).graph M x (N.port i a j b) := by
  by_contra hb
  exact hn ⟨hx, fun h => hb (h b)⟩

theorem internal_upper {i j : J} {a d : Bool} {x t : V} {M : ℕ}
    (hij : i ≠ j) (hx : (N.part i a).Interior x)
    (ht : (N.part j d).Interior t)
    (hm : ¬(N.part i a).Miss M x (N.pos i j))
    (hn : ¬(N.part j d).Miss M t (N.pos j i)) :
    Within N.graph (2 * M) (N.inc i a x) (N.inc j d t) := by
  exact N.via hij (N.access_of_no_miss hx hm d) (N.access_of_no_miss ht hn a)

/-- The schedule must supply flexibility in at least one of the two
    starting copies of an external source. -/
theorem external_upper {i l j : J} {a b d : Bool} {t : V} {M : ℕ}
    (hil : i ≠ l) (hij : i ≠ j) (hlj : l ≠ j)
    (ht : (N.part j d).Interior t)
    (hi : ¬(N.part j d).Miss M t (N.pos j i))
    (hl : ¬(N.part j d).Miss M t (N.pos j l))
    (hf : (N.part i a).Flex M (N.pos i l) (N.pos i j) ∨
      (N.part l b).Flex M (N.pos l i) (N.pos l j)) :
    Within N.graph (2 * M) (N.inc i a (N.port i a l b)) (N.inc j d t) := by
  rcases hf with hf | hf
  · exact N.via hij (hf b d) (N.access_of_no_miss ht hi a)
  · rw [N.junction hil a b]
    exact N.via hlj (hf a d) (N.access_of_no_miss ht hl b)

end UpperDistances

/-! Positive initial segments. The first edge remains in the specified
    copy when the source is an external junction. -/

section PathDecomposition

def Leads (i : J) (a : Bool) (x : V) (t : N.Node) (m : ℕ) : Prop :=
  ∃ y n, (N.part i a).graph.Adj x y ∧
    Walk N.graph.Adj (N.inc i a y) t n ∧ m = n + 1

theorem leads_walk {i : J} {a : Bool} {x : V} {t : N.Node} {m : ℕ}
    (h : N.Leads i a x t m) : Walk N.graph.Adj (N.inc i a x) t m := by
  obtain ⟨y, n, e, p, rfl⟩ := h
  exact Walk.cons (N.inc_adj (i := i) (a := a) e) p

theorem start_walk {u t : N.Node} {m : ℕ}
    (p : Walk N.graph.Adj u t m) (hm : 0 < m) :
    ∃ i a x, N.inc i a x = u ∧ N.Leads i a x t m := by
  cases p with
  | nil => omega
  | cons e q =>
    obtain ⟨i, a, x, y, hx, hy, f⟩ := e
    refine ⟨i, a, x, hx, y, _, f, ?_, rfl⟩
    rw [hy]
    exact q

/-- Split a walk at its first edge outside a chosen copy. The initial
    segment can be empty if the starting vertex is already a junction. -/
theorem decompose {u t : N.Node} {m : ℕ} (p : Walk N.graph.Adj u t m)
    {i : J} {a : Bool} {x : V} (hx : N.inc i a x = u) :
    (∃ y, N.inc i a y = t ∧ Walk (N.part i a).graph.Adj x y m) ∨
    (∃ l b r s, i ≠ l ∧ m = r + s ∧
      Walk (N.part i a).graph.Adj x (N.port i a l b) r ∧
      N.Leads l b (N.port l b i a) t s) := by
  induction p generalizing i a x with
  | nil => exact Or.inl ⟨x, hx, Walk.nil _⟩
  | @cons u v t n e p ih =>
    obtain ⟨j, b, y, z, hy, hz, f⟩ := e
    have he := hx.trans hy.symm
    by_cases hij : i = j
    · subst j
      obtain ⟨hab, hxy⟩ := N.same_region he
      subst b
      subst y
      rcases ih (i := i) (a := a) (x := z) hz with
        ⟨w, hw, q⟩ | ⟨l, c, r, s, hil, hn, q, hl⟩
      · exact Or.inl ⟨w, hw, Walk.cons f q⟩
      · exact Or.inr ⟨l, c, r + 1, s, hil, by omega, Walk.cons f q, hl⟩
    · obtain ⟨hx', hy'⟩ := N.meet hij he
      subst x
      subst y
      refine Or.inr ⟨j, b, 0, n + 1, hij, (Nat.zero_add _).symm,
        Walk.nil _, z, n, f, ?_, rfl⟩
      rw [hz]
      exact p

theorem exit_cases {i j : J} {a d : Bool} {y t : V} {m : ℕ}
    (ht : (N.part j d).Interior t) (hij : i ≠ j)
    (p : Walk N.graph.Adj (N.inc i a y) (N.inc j d t) m) :
    ∃ l b r s, i ≠ l ∧ m = r + s ∧
      Walk (N.part i a).graph.Adj y (N.port i a l b) r ∧
      N.Leads l b (N.port l b i a) (N.inc j d t) s := by
  rcases N.decompose p (i := i) (a := a) (x := y) rfl with
    ⟨z, hz, _⟩ | he
  · exact (hij (N.interior_preimage ht hz).1).elim
  · exact he

theorem leads_cases {i j : J} {a d : Bool} {x t : V} {m : ℕ}
    (ht : (N.part j d).Interior t)
    (h : N.Leads i a x (N.inc j d t) m) :
    (i = j ∧ a = d ∧ Walk (N.part i a).graph.Adj x t m) ∨
    (∃ l b r s, i ≠ l ∧ 0 < r ∧ m = r + s ∧
      Walk (N.part i a).graph.Adj x (N.port i a l b) r ∧
      N.Leads l b (N.port l b i a) (N.inc j d t) s) := by
  obtain ⟨y, n, e, p, rfl⟩ := h
  rcases N.decompose p (i := i) (a := a) (x := y) rfl with
    ⟨z, hz, q⟩ | ⟨l, b, r, s, hil, hn, q, hl⟩
  · obtain ⟨hij, had, hzt⟩ := N.interior_preimage ht hz
    subst z
    exact Or.inl ⟨hij, had, Walk.cons e q⟩
  · exact Or.inr ⟨l, b, r + 1, s, hil, Nat.succ_pos _, by omega,
      Walk.cons e q, hl⟩

end PathDecomposition

/-! Bounds on the final segment and on movement between junctions.
    These bounds concern arbitrary walks, including walks with repeated
    changes between the same two regions. -/

section RouteCosts

def Remote (j : J) (d : Bool) (t : V) : Prop :=
  (N.part j d).Interior t ∧
  ∀ i, i ≠ j → ∀ b m,
    Walk (N.part j d).graph.Adj (N.port j d i b) t m → 3 ≤ m

theorem start_bound {i j : J} {a b : Bool} {x : V} {R m : ℕ}
    (h : ¬(N.part i a).Short R x (N.pos i j))
    (p : Walk (N.part i a).graph.Adj x (N.port i a j b) m) : R ≤ m := by
  by_contra hn
  exact h ((N.part i a).actual_short_implies_short ⟨b, m, by omega, p⟩)

theorem finish_bound {i j : J} {a d : Bool} {t : V} {R m : ℕ}
    (h : ¬(N.part j d).Short R t (N.pos j i))
    (p : Walk (N.part j d).graph.Adj (N.port j d i a) t m) : R ≤ m := by
  exact N.start_bound h (Walk.reversed (G := (N.part j d).graph) p)

/-- The one boundary-neighborhood exclusion is sufficient for every
    possible final junction. -/
theorem remote_of_avoid {j : J} {d : Bool} {t : V}
    (h : ¬∃ l, (N.part j d).Short 3 t l) : N.Remote j d t := by
  constructor
  · intro l b he
    subst t
    apply h
    refine ⟨l, 0, by omega, ?_⟩
    rw [(N.part j d).at_port]
    exact Walk.nil _
  · intro i _ b m p
    exact N.finish_bound (i := i) (j := j) (R := 3)
      (fun hs => h ⟨N.pos j i, hs⟩) p

/-- Any walk from any external junction to a remote target pays at
    least three edges, regardless of its earlier copy changes. -/
theorem remote_lower {i l j : J} {a b d : Bool} {t : V} {m : ℕ}
    (ht : N.Remote j d t) (hil : i ≠ l)
    (p : Walk N.graph.Adj (N.inc i a (N.port i a l b)) (N.inc j d t) m) :
    3 ≤ m := by
  have q := Walk.reversed (G := N.graph) p
  rcases N.decompose q (i := j) (a := d) (x := t) rfl with
    ⟨x, hx, w⟩ | ⟨k, c, r, s, hjk, he, w, _⟩
  · rcases N.port_preimage hil hx with ⟨hji, hda, hxp⟩ | ⟨hjl, hdb, hxp⟩
    · subst j
      subst d
      subst x
      exact ht.2 l (Ne.symm hil) b m (Walk.reversed (G := (N.part i a).graph) w)
    · subst j
      subst d
      subst x
      exact ht.2 i hil a m (Walk.reversed (G := (N.part l b).graph) w)
  · have hl := ht.2 k (Ne.symm hjk) c r
      (Walk.reversed (G := (N.part j d).graph) w)
    omega

/-- Returning to the same pair costs at least two edges. A transition
    to a different pair costs at least M minus one by scalar separation. -/
theorem step_cost {M D : ℕ} (hg : N.Geometry M D)
    {i l k : J} {a b c : Bool} {r : ℕ}
    (hil : i ≠ l) (hik : i ≠ k) (hr : 0 < r)
    (p : Walk (N.part i a).graph.Adj (N.port i a l b) (N.port i a k c) r) :
    (k = l → 2 ≤ r) ∧ (k ≠ l → M ≤ r + 1) := by
  constructor
  · intro he
    subst k
    by_contra hn
    have er : r = 1 := by omega
    subst r
    exact (N.part i a).no_edge_within_label (N.pos i l) b c (Walk.one_iff.mp p)
  · intro hkl
    have hne : N.pos i l ≠ N.pos i k :=
      fun e => hkl (N.pos_injective hil hik e).symm
    have q := (N.part i a).proj_walk p
    unfold port at q
    rw [(N.part i a).at_port, (N.part i a).at_port] at q
    exact (hg i a).separated _ _ hne r q

/-- A suffix of length at most M plus one starting at a junction cannot
    visit a different pair of regions. If it does not finish in its
    current copy, it pays at least two extra edges before the final
    approach. Induction handles arbitrarily many repeated crossings. -/
theorem approach {M D : ℕ} (hg : N.Geometry M D)
    {j : J} {d : Bool} {t : V} (ht : N.Remote j d t) :
    ∀ n : ℕ, ∀ (i l : J) (a b : Bool), i ≠ l →
      N.Leads i a (N.port i a l b) (N.inc j d t) n → n ≤ M + 1 →
      (i = j ∧ a = d ∧
        Walk (N.part j d).graph.Adj (N.port j d l b) t n) ∨
      (∃ g c s, ((i = j ∧ g = l) ∨ (l = j ∧ g = i)) ∧ s + 2 ≤ n ∧
        Walk (N.part j d).graph.Adj (N.port j d g c) t s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i l a b hil hl hn
    rcases N.leads_cases ht.1 hl with ⟨hij, had, p⟩ |
      ⟨k, c, r, s, hik, hr, he, p, hnext⟩
    · subst i
      subst a
      exact Or.inl ⟨rfl, rfl, p⟩
    · have hd := N.step_cost hg hil hik hr p
      by_cases hkl : k = l
      · subst k
        have hr' := hd.1 rfl
        rcases ih s (by omega) l i c a (Ne.symm hil) hnext (by omega) with
          ⟨hlj, _, w⟩ | ⟨g, e, u, hpair, hu, w⟩
        · exact Or.inr ⟨i, a, s, Or.inr ⟨hlj, rfl⟩, by omega, w⟩
        · exact Or.inr ⟨g, e, u, hpair.elim Or.inr Or.inl, by omega, w⟩
      · have hmid := hd.2 hkl
        have htail := N.remote_lower ht (Ne.symm hik) (N.leads_walk hnext)
        omega

theorem approach_target {M D : ℕ} (hg : N.Geometry M D)
    {i j : J} {a b d : Bool} {t : V} {n : ℕ}
    (ht : N.Remote j d t) (hij : i ≠ j)
    (h : N.Leads j b (N.port j b i a) (N.inc j d t) n) (hn : n ≤ M + 1) :
    (b = d ∧ Walk (N.part j d).graph.Adj (N.port j d i a) t n) ∨
    (∃ c s, s + 2 ≤ n ∧ Walk (N.part j d).graph.Adj (N.port j d i c) t s) := by
  rcases N.approach hg ht n j i b a (Ne.symm hij) h hn with
    ⟨_, hb, p⟩ | ⟨g, c, s, hp, hs, p⟩
  · exact Or.inl ⟨hb, p⟩
  · rcases hp with ⟨_, hgi⟩ | ⟨he, _⟩
    · subst g
      exact Or.inr ⟨c, s, hs, p⟩
    · exact (hij he).elim

/-- Starting on a pair outside the target region, any walk within
    twice the radius either goes directly through its designated first
    copy, or pays for a repeated crossing. The direct case retains the
    actual first neighbor and the actual target bit. -/
theorem marked_crossing {M D : ℕ} (hg : N.Geometry M D)
    {j : J} {d : Bool} {t : V} (ht : N.Remote j d t) :
    ∀ m : ℕ, ∀ (i l : J) (a b : Bool) (y : V),
      i ≠ l → i ≠ j → l ≠ j →
      (N.part i a).graph.Adj (N.port i a l b) y →
      Walk N.graph.Adj (N.inc i a y) (N.inc j d t) m → m + 1 ≤ 2 * M →
      (∃ r s, m = r + s ∧ M ≤ r + 2 ∧
        Walk (N.part i a).graph.Adj y (N.port i a j d) r ∧
        Walk (N.part j d).graph.Adj (N.port j d i a) t s) ∨
      (∃ k c s, (k = i ∨ k = l) ∧ M + s ≤ m ∧
        Walk (N.part j d).graph.Adj (N.port j d k c) t s) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i l a b y hil hij hlj e p hm
    obtain ⟨k, c, r, s, hik, he, q, hnext⟩ := N.exit_cases ht.1 hij p
    have hd := N.step_cost hg hil hik (Nat.succ_pos r) (Walk.cons e q)
    by_cases hkl : k = l
    · subst k
      have hr := hd.1 rfl
      obtain ⟨z, n, ez, w, hs⟩ := hnext
      rcases ih n (by omega) l i c a z (Ne.symm hil) hlj hij ez w
          (by omega) with
        ⟨u, v, hn, hu, _, pv⟩ | ⟨g, f, v, hp, hv, pv⟩
      · exact Or.inr ⟨l, c, v, Or.inr rfl, by omega, pv⟩
      · exact Or.inr ⟨g, f, v, hp.elim Or.inr Or.inl, by omega, pv⟩
    · have hr := hd.2 hkl
      rcases N.approach hg ht s k i c a (Ne.symm hik) hnext (by omega) with
        ⟨hkj, hcd, w⟩ | ⟨g, f, u, hp, hu, w⟩
      · subst k
        subst c
        exact Or.inl ⟨r, s, he, by omega, q, w⟩
      · rcases hp with ⟨_, hgi⟩ | ⟨he', _⟩
        · subst g
          exact Or.inr ⟨i, f, u, Or.inl rfl, by omega, w⟩
        · exact (hij he').elim

/-- The unmarked version is used after the first junction reached
    from an internal source. -/
theorem crossing_cases {M D : ℕ} (hg : N.Geometry M D)
    {i l j : J} {a b d : Bool} {t : V} {n : ℕ}
    (ht : N.Remote j d t) (hil : i ≠ l) (hij : i ≠ j) (hlj : l ≠ j)
    (h : N.Leads i a (N.port i a l b) (N.inc j d t) n) (hn : n ≤ 2 * M) :
    (∃ r s, n = r + s ∧ M ≤ r + 1 ∧
      Walk (N.part i a).graph.Adj (N.port i a l b) (N.port i a j d) r ∧
      Walk (N.part j d).graph.Adj (N.port j d i a) t s) ∨
    (∃ k c s, (k = i ∨ k = l) ∧ M + 1 + s ≤ n ∧
      Walk (N.part j d).graph.Adj (N.port j d k c) t s) := by
  obtain ⟨y, m, e, p, he⟩ := h
  rcases N.marked_crossing hg ht m i l a b y hil hij hlj e p (by omega) with
    ⟨r, s, hm, hr, q, w⟩ | ⟨k, c, s, hk, hs, w⟩
  · exact Or.inl ⟨r + 1, s, by omega, by omega, Walk.cons e q, w⟩
  · exact Or.inr ⟨k, c, s, hk, by omega, w⟩

end RouteCosts

/-! The same classification gives an exceptional-distance test with
    allowance one and a witness test with allowance zero. -/

section FinalRoutes

/-- A potentially tying detour must start with an actual edge to a
    junction and then use a short scalar transition in its next copy. -/
def Tie (M : ℕ) (i : J) (a : Bool) (x : V) (j : J) : Prop :=
  ∃ l b, i ≠ l ∧ l ≠ j ∧ (N.part i a).graph.Adj x (N.port i a l b) ∧
    (N.part l b).Short M (N.port l b i a) (N.pos l j)

structure RouteBounds (M z : ℕ) (i : J) (a : Bool) (x : V)
    (j : J) (d : Bool) (t : V) : Prop where
  distinct : i ≠ j
  initial : ¬(N.part i a).Short (M - 1) x (N.pos i j)
  finalLeg : ¬(N.part j d).Short (M - z) t (N.pos j i)
  middle : ∀ l, i ≠ l → l ≠ j →
    (N.part i a).Short (M - 1) x (N.pos i l) →
    ¬(N.part j d).Short (M - z) t (N.pos j l)

/-- Preserve the first edge of every direct walk. For a nondirect
    walk the lower bound includes the possible one-unit allowance.
    With zero allowance an equality requires the explicit tie test. -/
theorem marked_route {M D z : ℕ} (hg : N.Geometry M D)
    {i j : J} {a d : Bool} {x y t : V} {m : ℕ}
    (ht : N.Remote j d t) (hz : z ≤ 1)
    (hb : N.RouteBounds M z i a x j d t)
    (e : (N.part i a).graph.Adj x y)
    (p : Walk N.graph.Adj (N.inc i a y) (N.inc j d t) m)
    (hm : m + 1 ≤ 2 * M) :
    (∃ r s, m = r + s ∧
      Walk (N.part i a).graph.Adj y (N.port i a j d) r ∧
      Walk (N.part j d).graph.Adj (N.port j d i a) t s) ∨
    (2 * M ≤ m + 1 + z ∧ (z = 0 → N.Tie M i a x j)) := by
  obtain ⟨l, b, r, n, hil, he, q, hn⟩ := N.exit_cases ht.1 hb.distinct p
  have qx := Walk.cons e q
  by_cases hlj : l = j
  · subst l
    have hfirst := N.start_bound hb.initial qx
    rcases N.approach_target hg ht hb.distinct hn (by omega) with
      ⟨hbd, w⟩ | ⟨c, s, hs, w⟩
    · subst b
      exact Or.inl ⟨r, n, he, q, w⟩
    · have hlast := N.finish_bound hb.finalLeg w
      exact Or.inr ⟨by omega, fun hzero => by omega⟩
  · rcases N.crossing_cases hg ht (Ne.symm hil) hlj hb.distinct hn
        (by omega) with
      ⟨k, s, hn', hk, u, w⟩ | ⟨g, c, s, hgi, hs, w⟩
    · have hs := ht.2 l hlj b s w
      have hnear : (N.part i a).Short (M - 1) x (N.pos i l) :=
        (N.part i a).actual_short_implies_short ⟨b, r + 1, by omega, qx⟩
      have hlast := N.finish_bound (hb.middle l hil hlj hnear) w
      refine Or.inr ⟨by omega, ?_⟩
      intro hzero
      have er : r = 0 := by omega
      subst r
      have hey := Walk.zero_iff.mp q
      rw [hey] at e
      exact ⟨l, b, hil, hlj, e,
        (N.part l b).actual_short_implies_short ⟨d, k, by omega, u⟩⟩
    · have hgj : g ≠ j := by
        rcases hgi with hgl | hgi'
        · subst g
          exact hlj
        · subst g
          exact hb.distinct
      have hremote := ht.2 g hgj c s w
      have hnear : (N.part i a).Short (M - 1) x (N.pos i l) :=
        (N.part i a).actual_short_implies_short ⟨b, r + 1, by omega, qx⟩
      have hlast : M - z ≤ s := by
        rcases hgi with hgl | hgi'
        · subst g
          exact N.finish_bound (hb.middle l hil hlj hnear) w
        · subst g
          exact N.finish_bound hb.finalLeg w
      omega

/-- A junction source cannot have an adjacent junction of its own
    pair, and separation excludes all other adjacent junctions. -/
theorem no_tie_port {M D : ℕ} (hM : 4 ≤ M) (hg : N.Geometry M D)
    {i l j : J} {a b : Bool} (hil : i ≠ l) :
    ¬N.Tie M i a (N.port i a l b) j := by
  rintro ⟨k, c, hik, _, e, _⟩
  have h := N.step_cost hg hil hik (r := 1) (by omega) (Walk.one_iff.mpr e)
  by_cases hkl : k = l
  · have hh := h.1 hkl
    omega
  · have hh := h.2 hkl
    omega

/-- For a source at a junction, only the other start can contribute
    to the intermediate-region test. -/
theorem port_bounds {M D : ℕ} (hg : N.Geometry M D)
    {i l j : J} {a b d : Bool} {t : V} (hil : i ≠ l) (hij : i ≠ j)
    (hf : ¬(N.part i a).Short M (N.port i a l b) (N.pos i j))
    (hi : ¬(N.part j d).Short M t (N.pos j i))
    (hl : ¬(N.part j d).Short M t (N.pos j l)) :
    N.RouteBounds M 0 i a (N.port i a l b) j d t := by
  refine ⟨hij, ?_, hi, ?_⟩
  · rintro ⟨m, hm, p⟩
    exact hf ⟨m, by omega, p⟩
  · intro k hik _ hshort
    by_cases hkl : k = l
    · subst k
      exact hl
    · obtain ⟨m, hm, p⟩ := hshort
      unfold port at p
      rw [(N.part i a).at_port] at p
      have hne : N.pos i l ≠ N.pos i k :=
        fun he => hkl (N.pos_injective hil hik he).symm
      have hs := (hg i a).separated _ _ hne m p
      omega

/-- A single lower-distance theorem for all starting representations.
    For zero allowance the initial lower bound is on actual walks.
    For allowance one, a full final segment also suffices. -/
theorem no_shorter {M D z : ℕ} (hg : N.Geometry M D)
    {j : J} {d : Bool} {t : V} {u : N.Node}
    (ht : N.Remote j d t) (hz : z ≤ 1)
    (h : ∀ i a x, N.inc i a x = u →
      N.RouteBounds M z i a x j d t ∧
      (¬(N.part i a).ActualShort M x (N.pos i j) ∨
        (z = 1 ∧ ¬(N.part j d).Short M t (N.pos j i)))) :
    ¬Shorter N.graph (2 * M - z) u (N.inc j d t) := by
  rintro ⟨n, hn, p⟩
  by_cases hn0 : n = 0
  · subst n
    have he := Walk.zero_iff.mp p
    exact (h j d t he.symm).1.distinct rfl
  obtain ⟨i, a, x, hx, y, m, e, q, he⟩ := N.start_walk p (by omega)
  obtain ⟨hb, hor⟩ := h i a x hx
  rcases N.marked_route hg ht hz hb e q (by omega) with
    ⟨r, s, hm, w, v⟩ | ⟨hl, _⟩
  · have hfirst := N.start_bound hb.initial (Walk.cons e w)
    have hlast := N.finish_bound hb.finalLeg v
    rcases hor with ha | ⟨hz', ht'⟩
    · have hlow : M ≤ r + 1 := by
        by_contra hh
        exact ha ⟨d, r + 1, by omega, Walk.cons e w⟩
      omega
    · have hlow := N.finish_bound ht' v
      omega
  · omega

end FinalRoutes

end Regions

/-! A forced target is independent of the replacement vertex. The
    replacement's lower-distance test is imposed separately. -/

def Required {V : Type*} (G : SimpleGraph V) (D : ℕ) (u v t : V) : Prop :=
  Within G D u t ∧ ¬Shorter G D u t ∧ FirstStep G D u v t

theorem Required.witness {V : Type*} {G : SimpleGraph V} {D : ℕ}
    {u v w t : V} (h : Required G D u v t) (hc : Connected G)
    (hD : 0 < D) (hw : ¬Shorter G D w t) : Witness G D u v w t := by
  obtain ⟨m, hm, p⟩ := h.1
  have hu : D ≤ hops G.Adj u t := by
    by_contra hn
    exact h.2.1 ⟨_, by omega, walk_hops (hc u t)⟩
  have hw' : D ≤ hops G.Adj w t := by
    by_contra hn
    exact hw ⟨_, by omega, walk_hops (hc w t)⟩
  exact ⟨Nat.le_antisymm ((hops_le p).trans hm) hu, hw', h.2.2.blocks hD⟩

namespace Regions

variable {J I V W : Type*} (N : Regions J I V W)

/-- For the specified output, every possible starting copy supplies
    either a forced local edge or an impossible local route. -/
structure ForcingRoute (M : ℕ) (i : J) (a : Bool) (x : V) (v : N.Node)
    (j : J) (d : Bool) (t : V) : Prop where
  bounds : N.RouteBounds M 0 i a x j d t
  noTie : ¬N.Tie M i a x j
  full : ¬(N.part i a).Short M x (N.pos i j)
  first : ∀ y r, (N.part i a).graph.Adj x y →
    Walk (N.part i a).graph.Adj y (N.port i a j d) r →
    r + 1 = M → N.inc i a y = v

theorem required_of_starts {M D : ℕ} (hg : N.Geometry M D)
    {j : J} {d : Bool} {t : V} {u v : N.Node}
    (ht : N.Remote j d t)
    (hw : Within N.graph (2 * M) u (N.inc j d t))
    (h : ∀ i a x, N.inc i a x = u → N.ForcingRoute M i a x v j d t) :
    Required N.graph (2 * M) u v (N.inc j d t) := by
  refine ⟨hw, ?_, ?_⟩
  · apply N.no_shorter (z := 0) hg ht (by omega)
    intro i a x hx
    have hi := h i a x hx
    exact ⟨hi.bounds, Or.inl (fun ha =>
      hi.full ((N.part i a).actual_short_implies_short ha))⟩
  · intro z m e p hm
    obtain ⟨i, a, x, y, hx, hy, ex⟩ := e
    rw [← hy] at p
    have hi := h i a x hx
    rcases N.marked_route hg ht (by omega) hi.bounds ex p hm.le with
      ⟨r, s, he, q, w⟩ | ⟨_, htie⟩
    · have hfirst := N.start_bound hi.full (Walk.cons ex q)
      have hlast := N.finish_bound hi.bounds.finalLeg w
      exact hy.symm.trans (hi.first y r ex q (by omega))
    · exact (hi.noTie (htie rfl)).elim

/-- An internal edge-list entry forces a global first edge for targets
    in the copy selected by its specified output bit. -/
theorem internal_required {M D : ℕ} (hg : N.Geometry M D)
    {i j : J} {a d : Bool} {x y t : V}
    (hx : (N.part i a).Interior x) (ht : N.Remote j d t)
    (he : (N.part i a).Entry M Bool.not x y (N.pos i j))
    (hf : FirstStep (N.part i a).graph M x y (N.port i a j d))
    (hb : N.RouteBounds M 0 i a x j d t)
    (hn : ¬N.Tie M i a x j)
    (ha : Within (N.part j d).graph M t (N.port j d i a)) :
    Required N.graph (2 * M) (N.inc i a x) (N.inc i a y) (N.inc j d t) := by
  have hstart := ((N.part i a).entry_at_interior he hx).1 d
  have hw := N.via (i := i) (j := j) (a := a) (d := d) (x := x)
    hb.distinct hstart ha
  apply N.required_of_starts hg ht hw
  intro k c z hz
  obtain ⟨hki, hca, hzx⟩ := N.interior_preimage hx hz
  subst k
  subst c
  subst z
  refine ⟨hb, hn, he.1, ?_⟩
  intro w r e p hr
  exact congrArg (N.inc i a) (hf w r e p hr)

/-- At an external junction, the edge copy provides both outputs.
    The other starting copy has a clean transition. Choosing the
    opposite output eliminates that other start on every shortest walk. -/
theorem external_required {M D : ℕ} (hM : 4 ≤ M) (hg : N.Geometry M D)
    {i l j : J} {a b d : Bool} {y t : V}
    (hil : i ≠ l) (hij : i ≠ j) (hlj : l ≠ j)
    (ht : N.Remote j d t)
    (he : (N.part i a).BothEntry M (N.port i a l b) y (N.pos i j))
    (hc : (N.part l b).Clean M Bool.not (N.pos l i) (N.pos l j))
    (hd : d ≠ (!a))
    (hi : ¬(N.part j d).Short M t (N.pos j i))
    (hl : ¬(N.part j d).Short M t (N.pos j l))
    (ha : Within (N.part j d).graph M t (N.port j d i a)) :
    Required N.graph (2 * M) (N.inc i a (N.port i a l b))
      (N.inc i a y) (N.inc j d t) := by
  have hw := N.via (i := i) (j := j) (a := a) (d := d)
    (x := N.port i a l b) hij (he.2 d).1 ha
  apply N.required_of_starts hg ht hw
  intro k c x hx
  rcases N.port_preimage hil hx with ⟨hki, hca, hxp⟩ | ⟨hkl, hcb, hxp⟩
  · subst k
    subst c
    subst x
    refine ⟨N.port_bounds hg hil hij he.1 hi hl,
      N.no_tie_port hM hg hil, he.1, ?_⟩
    intro w r e p hr
    exact congrArg (N.inc i a) ((he.2 d).2 w r e p hr)
  · subst k
    subst c
    subst x
    have hfull : ¬(N.part l b).Short M (N.port l b i a) (N.pos l j) :=
      ((N.part l b).not_short_port_iff (R := M) (i := N.pos l i)
        (j := N.pos l j) (b := a)).mpr hc.1
    refine ⟨N.port_bounds hg (Ne.symm hil) hlj hfull hl hi,
      N.no_tie_port hM hg (Ne.symm hil), hfull, ?_⟩
    intro w r e p hr
    have hv : Within (N.part l b).graph M (N.port l b i a) (N.port l b j d) :=
      ⟨r + 1, hr.le, Walk.cons e p⟩
    exact (hd (hc.2 a d hv)).elim

/-- The replacement may have either one or two starts. Its actual
    distance to the destination label is tested in every starting
    copy, even if a different vertex has the same scalar image. -/
theorem witness_of_replacement [Nonempty I] {M D : ℕ} (hM : 0 < M)
    (hg : N.Geometry M D) {j : J} {d : Bool} {t : V} {u v w : N.Node}
    (ht : N.Remote j d t)
    (hu : Required N.graph (2 * M) u v (N.inc j d t))
    (hw : ∀ i a x, N.inc i a x = w →
      N.RouteBounds M 0 i a x j d t ∧
      ¬(N.part i a).ActualShort M x (N.pos i j)) :
    Witness N.graph (2 * M) u v w (N.inc j d t) := by
  apply hu.witness (N.connected hg) (by omega)
  apply N.no_shorter (z := 0) hg ht (by omega)
  intro i a x hx
  obtain ⟨hb, hn⟩ := hw i a x hx
  exact ⟨hb, Or.inl hn⟩

/-- The lower half of the two-level distance estimate. For each
    starting representation, failure of the direct route test requires
    two short segments or a very short segment. -/
theorem lower_band [Nonempty I] {M D : ℕ} (hg : N.Geometry M D)
    {j : J} {d : Bool} {t : V} {u : N.Node} (ht : N.Remote j d t)
    (h : ∀ i a x, N.inc i a x = u →
      N.RouteBounds M 1 i a x j d t ∧
      ¬((N.part i a).Short M x (N.pos i j) ∧
        (N.part j d).Short M t (N.pos j i))) :
    2 * M ≤ hops N.graph.Adj u (N.inc j d t) + 1 := by
  have hn : ¬Shorter N.graph (2 * M - 1) u (N.inc j d t) := by
    apply N.no_shorter hg ht (by omega)
    intro i a x hx
    obtain ⟨hb, hnot⟩ := h i a x hx
    refine ⟨hb, ?_⟩
    by_cases ha : (N.part i a).ActualShort M x (N.pos i j)
    · exact Or.inr ⟨rfl, fun hf =>
        hnot ⟨(N.part i a).actual_short_implies_short ha, hf⟩⟩
    · exact Or.inl ha
  by_contra hlow
  exact hn ⟨_, by omega, walk_hops (N.connected hg u (N.inc j d t))⟩

end Regions

end

end FE207



namespace FE207

open scoped Classical

noncomputable section

/-! Counting the final distance exceptions and first-edge witnesses.
    The counts below retain the distinction between scalar shortcuts
    and actual shortcuts at a replacement vertex. -/

section MoreCounting

variable {α β : Type*} [Fintype α] [Fintype β]

theorem tally_true (α : Type*) [Fintype α] :
    tally (fun _ : α => True) = Fintype.card α := by
  simp [tally]

theorem tally_embed {P : α → Prop} {Q : β → Prop} (f : α → β)
    (hf : Function.Injective f) (h : ∀ x, P x → Q (f x)) :
    tally P ≤ tally Q := by
  have hs : (counted P).image f ⊆ counted Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact mem_counted.mpr (h x (mem_counted.mp hx))
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hf] at hc
  exact hc

theorem tally_bool_exists (P : Bool → α → Prop) {n : ℕ}
    (h : ∀ b, tally (P b) ≤ n) :
    tally (fun x => ∃ b, P b x) ≤ 2 * n := by
  have ht : tally (fun _ : Bool => True) = 2 := by
    rw [tally_true, Fintype.card_bool]
  refine le_trans (tally_cover (n := n) (fun _ : Bool => True) P ?_ ?_) ?_
  · rintro x ⟨b, hb⟩
    exact ⟨b, True.intro, hb⟩
  · intro b _
    exact h b
  · rw [ht]

theorem tally_survivors {P Q : α → Prop} {n : ℕ}
    (h : ∀ x, ¬Q x → P x) (hq : tally Q ≤ n) :
    Fintype.card α - n ≤ tally P := by
  have hs : ∀ x : α, True → P x ∨ Q x := by
    intro x _
    by_cases hx : Q x
    · exact Or.inr hx
    · exact Or.inl (h x hx)
  have hc := (tally_mono hs).trans (tally_or_le _ _)
  rw [tally_true] at hc
  omega

/-- The sets indexed by successful destinations are disjoint. This
    lower bound counts each target only once. -/
theorem tally_disjoint_lower (L : α → Prop) (P : α → β → Prop)
    (Q : β → Prop) {n : ℕ}
    (hl : ∀ i, L i → n ≤ tally (P i))
    (hsub : ∀ i x, P i x → Q x)
    (huniq : ∀ i j x, P i x → P j x → i = j) :
    tally L * n ≤ tally Q := by
  calc
    tally L * n = ∑ i : α, if L i then n else 0 := (sum_test L n).symm
    _ ≤ ∑ i : α, tally (P i) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : L i
      · rw [ite_eq_left hi]
        exact hl i hi
      · rw [ite_eq_right hi]
        exact Nat.zero_le _
    _ = ∑ x : β, tally (fun i => P i x) := tally_comm P
    _ ≤ ∑ x : β, if Q x then 1 else 0 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : Q x
      · rw [ite_eq_left hx]
        exact tally_le_one (fun i j hi hj => huniq i j x hi hj)
      · rw [ite_eq_right hx]
        exact le_of_eq (tally_zero_of_none (fun i hi => hx (hsub i x hi)))
    _ = tally Q := by rw [sum_test, Nat.mul_one]

end MoreCounting

namespace Regions

variable {J I V W : Type*} (N : Regions J I V W)

section RegionCounting

/-- A predicate on local labels, transported to the other regions.
    The value of pos on the diagonal has no effect on this set. -/
def places (i : J) (P : I → Prop) (j : J) : Prop :=
  i ≠ j ∧ P (N.pos i j)

/-- Every source is either uniquely internal or on a specified pair
    of regions. The second case records both bits. -/
theorem source_cases (u : N.Node) :
    (∃ i a x, N.inc i a x = u ∧ (N.part i a).Interior x) ∨
    (∃ i l a b, i ≠ l ∧ N.inc i a (N.port i a l b) = u) := by
  obtain ⟨⟨i, a, x⟩, hx⟩ := N.cover u
  change N.inc i a x = u at hx
  by_cases hp : ∃ r b, x = (N.part i a).port r b
  · obtain ⟨r, b, he⟩ := hp
    refine Or.inr ⟨i, N.other i r, a, b, N.other_ne i r, ?_⟩
    unfold port
    rw [N.pos_other, ← he]
    exact hx
  · exact Or.inl ⟨i, a, x, hx, fun r b h => hp ⟨r, b, h⟩⟩

variable [Fintype J] [Fintype I]

theorem places_count (i : J) (P : I → Prop) :
    tally (N.places i P) = tally P := by
  apply Nat.le_antisymm
  · apply tally_image_le (Q := P) (N.other i)
    intro j hj
    exact ⟨N.pos i j, N.other_pos i j hj.1, hj.2⟩
  · apply tally_image_le (Q := N.places i P) (N.pos i)
    intro r hr
    refine ⟨N.other i r, N.pos_other i r, N.other_ne i r, ?_⟩
    rw [N.pos_other]
    exact hr

include N in
theorem region_card_bounds (i : J) :
    Fintype.card I ≤ Fintype.card J ∧
    Fintype.card J ≤ 1 + Fintype.card I := by
  constructor
  · apply Fintype.card_le_of_injective (N.other i)
    intro r s he
    have h := congrArg (N.pos i) he
    rw [N.pos_other, N.pos_other] at h
    exact h
  · have hs : ∀ j : J, True → i = j ∨ N.places i (fun _ => True) j := by
      intro j _
      by_cases h : i = j
      · exact Or.inl h
      · exact Or.inr ⟨h, True.intro⟩
    have h := (tally_mono hs).trans ((tally_or_le _ _).trans
      (Nat.add_le_add (tally_index_eq i) (le_of_eq (N.places_count i _))))
    rw [tally_true, tally_true] at h
    exact h

variable [Fintype V]

def nodeFintype : Fintype N.Node :=
  Fintype.ofSurjective (fun p : J × Bool × V => N.inc p.1 p.2.1 p.2.2) N.cover

/-- A target has one representative when internal and two when it is
    a junction. In particular the bound is independent of graph order. -/
theorem start_count (u : N.Node) :
    tally (fun p : J × Bool × V => N.inc p.1 p.2.1 p.2.2 = u) ≤ 2 := by
  rcases N.source_cases u with ⟨i, a, x, hx, hi⟩ | ⟨i, l, a, b, hil, hx⟩
  · subst u
    refine le_trans (tally_le_one ?_) (by omega)
    rintro ⟨j, c, y⟩ ⟨k, d, z⟩ hy hz
    obtain ⟨hji, hca, hyx⟩ := N.interior_preimage hi hy
    obtain ⟨hki, hda, hzx⟩ := N.interior_preimage hi hz
    exact Prod.ext (hji.trans hki.symm)
      (Prod.ext (hca.trans hda.symm) (hyx.trans hzx.symm))
  · subst u
    let p : J × Bool × V := (i, a, N.port i a l b)
    let q : J × Bool × V := (l, b, N.port l b i a)
    have hs : ∀ z : J × Bool × V,
        N.inc z.1 z.2.1 z.2.2 = N.inc i a (N.port i a l b) →
        p = z ∨ q = z := by
      rintro ⟨k, c, y⟩ hy
      rcases N.port_preimage hil hy with ⟨hki, hca, he⟩ | ⟨hkl, hcb, he⟩
      · exact Or.inl (Prod.ext hki.symm (Prod.ext hca.symm he.symm))
      · exact Or.inr (Prod.ext hkl.symm (Prod.ext hcb.symm he.symm))
    exact (tally_mono hs).trans ((tally_or_le _ _).trans
      (Nat.add_le_add (tally_index_eq p) (tally_index_eq q)))

/-- A union bound over the actual starting representations. -/
theorem tally_starts {α : Type*} [Fintype α] {P : α → Prop} {n : ℕ}
    (u : N.Node) (Q : J → Bool → V → α → Prop)
    (h : ∀ x, P x → ∃ i a z, N.inc i a z = u ∧ Q i a z x)
    (hb : ∀ i a z, N.inc i a z = u → tally (Q i a z) ≤ n) :
    tally P ≤ 2 * n := by
  let T : J × Bool × V → Prop := fun p => N.inc p.1 p.2.1 p.2.2 = u
  refine le_trans (tally_cover (n := n) T
    (fun p => Q p.1 p.2.1 p.2.2) ?_ ?_)
    (Nat.mul_le_mul_right n (N.start_count u))
  · intro x hx
    obtain ⟨i, a, z, hz, hq⟩ := h x hx
    exact ⟨(i, a, z), hz, hq⟩
  · rintro ⟨i, a, z⟩ hz
    exact hb i a z hz

variable [Fintype N.Node]

theorem node_card_lower :
    Fintype.card J * Fintype.card V ≤ Fintype.card N.Node := by
  let P : J × Bool × V → Prop := fun _ => True
  let T : N.Node → Prop := fun _ => True
  let Q : N.Node → J × Bool × V → Prop :=
    fun u p => N.inc p.1 p.2.1 p.2.2 = u
  have h : tally P ≤ tally T * 2 := by
    apply tally_cover T Q
    · intro p _
      exact ⟨N.inc p.1 p.2.1 p.2.2, True.intro, rfl⟩
    · intro u _
      exact N.start_count u
  unfold P T at h
  rw [tally_true, tally_true, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool] at h
  have he : Fintype.card J * (2 * Fintype.card V) =
      2 * (Fintype.card J * Fintype.card V) := by ring
  rw [he] at h
  omega

/-- Count targets separately for the two possible copy bits. Counting
    all representatives is valid for this upper bound. -/
theorem tally_targets {P : N.Node → Prop} {n : ℕ}
    (h : ∀ d, tally (fun p : J × V => P (N.inc p.1 d p.2)) ≤ n) :
    tally P ≤ 2 * n := by
  let Q : Bool → N.Node → Prop := fun d u =>
    ∃ j t, N.inc j d t = u ∧ P u
  have hs : ∀ u, P u → ∃ d, Q d u := by
    intro u hu
    obtain ⟨⟨j, d, t⟩, he⟩ := N.cover u
    exact ⟨d, j, t, he, hu⟩
  refine (tally_mono hs).trans (tally_bool_exists Q ?_)
  intro d
  refine le_trans (tally_image_le
    (Q := fun p : J × V => P (N.inc p.1 d p.2))
    (fun p : J × V => N.inc p.1 d p.2) ?_) (h d)
  rintro u ⟨j, t, he, hu⟩
  subst u
  exact ⟨(j, t), rfl, hu⟩

end RegionCounting

/-! Absolute local row and column estimates. The conversion from the
    normalized bounds of Piece is given below. -/

section LocalEstimates

variable [Fintype I] [Fintype V]

structure Estimates (M b v r B E D U : ℕ) : Prop where
  shortRow : ∀ i a x, tally ((N.part i a).Short M x) ≤ b
  deepRow : ∀ i a x, tally ((N.part i a).Short (M - 1) x) ≤ v
  missRow : ∀ i a x, tally ((N.part i a).Miss M x) ≤ r
  shortCol : ∀ i a l, tally (fun x => (N.part i a).Short M x l) ≤ B
  deepCol : ∀ i a l, tally (fun x => (N.part i a).Short (M - 1) x l) ≤ E
  missCol : ∀ i a l, tally (fun x => (N.part i a).Miss M x l) ≤ D
  boundary : ∀ i a, tally (fun x => ∃ l, (N.part i a).Short 3 x l) ≤ U

theorem estimates_of_bounds {M b v r d u : ℕ}
    (hk : 0 < Fintype.card I)
    (hp : ∀ i a, (N.part i a).Bounds M b v r d)
    (hu : ∀ i a, tally (fun x => ∃ l, (N.part i a).Short 3 x l) *
      Fintype.card I ≤ u * Fintype.card V) :
    N.Estimates M b v r (b * Fintype.card V / Fintype.card I)
      (v * Fintype.card V / Fintype.card I)
      (d * Fintype.card V / Fintype.card I)
      (u * Fintype.card V / Fintype.card I) := by
  constructor
  · exact fun i a => (hp i a).shortRow
  · exact fun i a => (hp i a).deepRow
  · exact fun i a => (hp i a).missRow
  · exact fun i a l => (Nat.le_div_iff_mul_le hk).mpr ((hp i a).shortCol l)
  · exact fun i a l => (Nat.le_div_iff_mul_le hk).mpr ((hp i a).deepCol l)
  · exact fun i a l => (Nat.le_div_iff_mul_le hk).mpr ((hp i a).missCol l)
  · exact fun i a => (Nat.le_div_iff_mul_le hk).mpr (hu i a)

end LocalEstimates

section FinalExclusions

/-- The final segment must be long from the starting region and from
    every region that is very short from the source. -/
def FinalFail (M R : ℕ) (i : J) (a : Bool) (x : V)
    (j : J) (d : Bool) (t : V) : Prop :=
  (N.part j d).Short R t (N.pos j i) ∨
    ∃ l, N.places i ((N.part i a).Short (M - 1) x) l ∧
      (N.part j d).Short R t (N.pos j l)

theorem route_bounds_of_avoid {M z : ℕ} {i j : J} {a d : Bool} {x t : V}
    (hij : i ≠ j) (hi : ¬(N.part i a).Short (M - 1) x (N.pos i j))
    (hf : ¬N.FinalFail M (M - z) i a x j d t) :
    N.RouteBounds M z i a x j d t := by
  refine ⟨hij, hi, fun h => hf (Or.inl h), ?_⟩
  intro l hil _ hl ht
  exact hf (Or.inr ⟨l, ⟨hil, hl⟩, ht⟩)

/-- Each source selects at most v intermediate regions, independently
    of the final target. Each of these costs one target column. -/
theorem final_fail_count [Fintype J] [Fintype I] [Fintype V]
    {M R v B : ℕ} (i : J) (a : Bool) (x : V) (j : J) (d : Bool)
    (hv : tally ((N.part i a).Short (M - 1) x) ≤ v)
    (hc : ∀ l, tally (fun t => (N.part j d).Short R t l) ≤ B) :
    tally (N.FinalFail M R i a x j d) ≤ B + v * B := by
  let L := N.places i ((N.part i a).Short (M - 1) x)
  have hl : tally L ≤ v := (le_of_eq (N.places_count i _)).trans hv
  unfold FinalFail
  refine (tally_or_le _ _).trans (Nat.add_le_add (hc _) ?_)
  refine le_trans (tally_cover (n := B) L
    (fun l t => (N.part j d).Short R t (N.pos j l)) ?_ ?_)
    (Nat.mul_le_mul_right B hl)
  · intro t ht
    exact ht
  · intro l _
    exact hc _

/-- This is the flexibility consequence needed from the schedule on
    triples. The two starts may have different copy bits. -/
def FlexCover (M : ℕ) : Prop :=
  ∀ i l j a b, i ≠ l → i ≠ j → l ≠ j →
    (N.part i a).Flex M (N.pos i l) (N.pos i j) ∨
    (N.part l b).Flex M (N.pos l i) (N.pos l j)

def BadSource (M : ℕ) (i : J) (a : Bool) (x : V) (j : J) : Prop :=
  i = j ∨ N.places i ((N.part i a).Short (M - 1) x) j ∨
    N.places i ((N.part i a).Miss M x) j

def BandFailure (M : ℕ) (i : J) (a : Bool) (x : V)
    (j : J) (d : Bool) (t : V) : Prop :=
  N.BadSource M i a x j ∨
    (N.FinalFail M (M - 1) i a x j d t ∨
      (N.part j d).Miss M t (N.pos j i)) ∨
    (N.places i ((N.part i a).Short M x) j ∧
      (N.part j d).Short M t (N.pos j i))

/-- The complement of the counted exceptions supplies both the lower
    distance tests and the two access tests for a direct upper route. -/
theorem band_tests {M : ℕ} {i j : J} {a d : Bool} {x t : V}
    (h : ¬N.BandFailure M i a x j d t) :
    N.RouteBounds M 1 i a x j d t ∧
    ¬((N.part i a).Short M x (N.pos i j) ∧
      (N.part j d).Short M t (N.pos j i)) ∧
    ¬(N.part i a).Miss M x (N.pos i j) ∧
    ¬(N.part j d).Miss M t (N.pos j i) := by
  have hij : i ≠ j := fun e => h (Or.inl (Or.inl e))
  have hi : ¬(N.part i a).Short (M - 1) x (N.pos i j) := by
    intro hs
    exact h (Or.inl (Or.inr (Or.inl ⟨hij, hs⟩)))
  refine ⟨N.route_bounds_of_avoid hij hi ?_, ?_, ?_, ?_⟩
  · exact fun hf => h (Or.inr (Or.inl (Or.inl hf)))
  · rintro ⟨hs, ht⟩
    exact h (Or.inr (Or.inr ⟨⟨hij, hs⟩, ht⟩))
  · exact fun hm => h (Or.inl (Or.inr (Or.inr ⟨hij, hm⟩)))
  · exact fun hm => h (Or.inr (Or.inl (Or.inr hm)))

/-- All off-band pairs are covered by the boundary neighborhood or by
    a failed test in an actual starting representation. -/
theorem off_band_failure [Nonempty I] {M D : ℕ} (hg : N.Geometry M D)
    (hf : N.FlexCover M) {u : N.Node} {j : J} {d : Bool} {t : V}
    (ho : OffBand N.graph (2 * M) u (N.inc j d t)) :
    (∃ l, (N.part j d).Short 3 t l) ∨
      ∃ i a x, N.inc i a x = u ∧ N.BandFailure M i a x j d t := by
  by_cases hb : ∃ l, (N.part j d).Short 3 t l
  · exact Or.inl hb
  right
  by_contra hn
  have ht := N.remote_of_avoid hb
  have hgood : ∀ i a x, N.inc i a x = u → ¬N.BandFailure M i a x j d t :=
    fun i a x hx h => hn ⟨i, a, x, hx, h⟩
  have hlow := N.lower_band hg (u := u) ht (by
    intro i a x hx
    have h := N.band_tests (hgood i a x hx)
    exact ⟨h.1, h.2.1⟩)
  have hupper : Within N.graph (2 * M) u (N.inc j d t) := by
    rcases N.source_cases u with ⟨i, a, x, hx, hi⟩ | ⟨i, l, a, b, hil, hx⟩
    · have h := N.band_tests (hgood i a x hx)
      rw [← hx]
      exact N.internal_upper h.1.distinct hi ht.1 h.2.2.1 h.2.2.2
    · have hy := (N.junction hil a b).symm.trans hx
      have h := N.band_tests (hgood i a _ hx)
      have h' := N.band_tests (hgood l b _ hy)
      rw [← hx]
      exact N.external_upper hil h.1.distinct h'.1.distinct ht.1
        h.2.2.2 h'.2.2.2 (hf i l j a b hil h.1.distinct h'.1.distinct)
  obtain ⟨m, hm, p⟩ := hupper
  have hhigh := (hops_le p).trans hm
  unfold OffBand at ho
  omega

end FinalExclusions

section BandCounting

variable [Fintype J] [Fintype I] [Fintype V]
variable {M b v r B E D U : ℕ}

theorem bad_source_count (h : N.Estimates M b v r B E D U)
    (i : J) (a : Bool) (x : V) :
    tally (N.BadSource M i a x) ≤ 1 + (v + r) := by
  unfold BadSource
  refine (tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq i) ?_)
  refine (tally_or_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [N.places_count]
    exact h.deepRow i a x
  · rw [N.places_count]
    exact h.missRow i a x

/-- For one source representation and one target copy bit, charge the
    source exceptions, final-column exceptions and double shortcuts
    separately. The double shortcut term is the product b times B. -/
theorem band_failure_count (h : N.Estimates M b v r B E D U)
    (i : J) (a : Bool) (x : V) (d : Bool) :
    tally (fun p : J × V => N.BandFailure M i a x p.1 d p.2) ≤
      (1 + (v + r)) * Fintype.card V +
        (Fintype.card J * (E + v * E + D) + b * B) := by
  unfold BandFailure
  refine (tally_or_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine tally_mask_bound (N.BadSource M i a x)
      (N.bad_source_count h i a x) ?_ ?_
    · intro j t hj
      exact hj
    · intro j
      exact tally_le_card _
  · refine (tally_or_le _ _).trans (Nat.add_le_add ?_ ?_)
    · apply tally_matrix_bound
      intro j
      exact (tally_or_le _ _).trans (Nat.add_le_add
        (N.final_fail_count i a x j d (h.deepRow i a x) (h.deepCol j d))
        (h.missCol j d (N.pos j i)))
    · have hl : tally (N.places i ((N.part i a).Short M x)) ≤ b := by
        rw [N.places_count]
        exact h.shortRow i a x
      refine tally_mask_bound _ hl ?_ ?_
      · intro j t hj
        exact hj.1
      · intro j
        refine le_trans (tally_mono ?_) (h.shortCol j d (N.pos j i))
        intro t ht
        exact ht.2

variable [Fintype N.Node]

/-- The global absolute count for the exceptional distance pairs of a
    fixed source. No distributional assumption on the graph is made. -/
theorem off_band_count [Nonempty I] {A : ℕ} (hg : N.Geometry M A)
    (hf : N.FlexCover M) (h : N.Estimates M b v r B E D U) (u : N.Node) :
    tally (OffBand N.graph (2 * M) u) ≤
      2 * (Fintype.card J * U +
        2 * ((1 + (v + r)) * Fintype.card V +
          (Fintype.card J * (E + v * E + D) + b * B))) := by
  apply N.tally_targets
  intro d
  let P : J × V → Prop := fun p => ∃ l, (N.part p.1 d).Short 3 p.2 l
  let Q : J × V → Prop := fun p => ∃ i a x, N.inc i a x = u ∧
    N.BandFailure M i a x p.1 d p.2
  have hs : ∀ p : J × V, OffBand N.graph (2 * M) u (N.inc p.1 d p.2) →
      P p ∨ Q p := by
    intro p hp
    exact N.off_band_failure hg hf hp
  refine (tally_mono hs).trans ((tally_or_le _ _).trans (Nat.add_le_add ?_ ?_))
  · apply tally_matrix_bound
    intro j
    exact h.boundary j d
  · refine N.tally_starts u
      (fun i a x p => N.BandFailure M i a x p.1 d p.2) ?_ ?_
    · intro p hp
      exact hp
    · intro i a x _
      exact N.band_failure_count h i a x d

end BandCounting

/-! Edge lists and replacement exclusions at the final gluing. -/

section FinalLists

/-- Internal sources use an ordinary entry. An external source needs
    both forced outputs in the edge copy and a clean transition in its
    other copy. The entry excludes the other starting region. -/
def Destination (M : ℕ) (i : J) (a : Bool) (x y : V) (j : J) : Prop :=
  ((N.part i a).Interior x ∧
    (N.part i a).Entry M Bool.not x y (N.pos i j)) ∨
  ∃ l b, i ≠ l ∧ l ≠ j ∧ x = N.port i a l b ∧
    (N.part i a).BothEntry M (N.port i a l b) y (N.pos i j) ∧
    (N.part l b).Clean M Bool.not (N.pos l i) (N.pos l j)

/-- The list is indexed in the edge copy. Other-copy intersections
    are tested using the common region names, with diagonals omitted. -/
structure EdgeList [Fintype J] [Fintype I] (M lo H : ℕ)
    (i : J) (a : Bool) (x y : V) (L : I → Prop) : Prop where
  lower : lo ≤ tally L
  entries : ∀ j, N.places i L j → N.Destination M i a x y j
  overlap : (N.part i a).Overlap M H y L
  other : ∀ k c z, k ≠ i ∨ c ≠ a →
    tally (fun j => N.places i L j ∧
      N.places k ((N.part k c).Short M z) j) ≤ H

def Lists [Fintype J] [Fintype I] (M lo H : ℕ) : Prop :=
  ∀ i a x y, (N.part i a).graph.Adj x y →
    ∃ L : I → Prop, N.EdgeList M lo H i a x y L

/-- A replacement can invalidate a destination at any of its starts.
    Its actual short access is tested in addition to its very short
    scalar access. -/
def ReplacementBad (M : ℕ) (w : N.Node) (j : J) : Prop :=
  ∃ k c z, N.inc k c z = w ∧
    (k = j ∨ N.places k ((N.part k c).Short (M - 1) z) j ∨
      N.places k ((N.part k c).ActualShort M z) j)

/-- Failure of a final approach test in any starting copy. -/
def FinalFrom (M : ℕ) (u : N.Node) (j : J) (d : Bool) (t : V) : Prop :=
  ∃ i a x, N.inc i a x = u ∧ N.FinalFail M M i a x j d t

/-- The exceptional targets inside a chosen copy. -/
def TargetBad (M : ℕ) (u w : N.Node) (i j : J) (d : Bool) (t : V) : Prop :=
  (∃ l, (N.part j d).Short 3 t l) ∨
    (N.part j d).Miss M t (N.pos j i) ∨
    N.FinalFrom M u j d t ∨ N.FinalFrom M w j d t

/-- A destination fixes its target copy before the individual target
    is chosen. All surviving targets in that copy require the edge. -/
theorem destination_forces {M A : ℕ} (hM : 4 ≤ M) (hg : N.Geometry M A)
    {i j : J} {a : Bool} {x y : V} (hij : i ≠ j)
    (he : N.Destination M i a x y j) (hn : ¬N.Tie M i a x j) :
    ∃ d, ∀ t, N.Remote j d t → ¬(N.part j d).Miss M t (N.pos j i) →
      ¬N.FinalFrom M (N.inc i a x) j d t →
      Required N.graph (2 * M) (N.inc i a x) (N.inc i a y) (N.inc j d t) := by
  rcases he with ⟨hx, he⟩ | ⟨l, b, hil, hlj, hx, he, hc⟩
  · obtain ⟨d, hd⟩ := ((N.part i a).entry_at_interior he hx).2
    refine ⟨d, ?_⟩
    intro t ht hm hf
    have hfirst : ¬(N.part i a).Short (M - 1) x (N.pos i j) := by
      rintro ⟨m, hlt, p⟩
      exact he.1 ⟨m, by omega, p⟩
    have hb : N.RouteBounds M 0 i a x j d t := by
      apply N.route_bounds_of_avoid hij hfirst
      intro h
      exact hf ⟨i, a, x, rfl, h⟩
    exact N.internal_required hg hx ht he hd hb hn
      (N.access_of_no_miss ht.1 hm a)
  · subst x
    refine ⟨a, ?_⟩
    intro t ht hm hf
    have hi : ¬(N.part j a).Short M t (N.pos j i) := by
      intro hs
      exact hf ⟨i, a, N.port i a l b, rfl, Or.inl hs⟩
    have hl : ¬(N.part j a).Short M t (N.pos j l) := by
      intro hs
      exact hf ⟨l, b, N.port l b i a, (N.junction hil a b).symm, Or.inl hs⟩
    have hd : a ≠ (!a) := by cases a <;> simp
    exact N.external_required hM hg hil hij hlj ht he hc hd hi hl
      (N.access_of_no_miss ht.1 hm a)

/-- Once the destination survives the replacement and tie exclusions,
    one fixed copy contains a witness at every nonexceptional target. -/
theorem destination_witnesses [Nonempty I] {M A : ℕ}
    (hM : 4 ≤ M) (hg : N.Geometry M A) {i j : J} {a : Bool} {x y : V}
    {w : N.Node} (hij : i ≠ j) (he : N.Destination M i a x y j)
    (hn : ¬N.Tie M i a x j) (hw : ¬N.ReplacementBad M w j) :
    ∃ d, ∀ t, ¬N.TargetBad M (N.inc i a x) w i j d t →
      (N.part j d).Interior t ∧
      Witness N.graph (2 * M) (N.inc i a x) (N.inc i a y) w (N.inc j d t) := by
  obtain ⟨d, hd⟩ := N.destination_forces hM hg hij he hn
  refine ⟨d, ?_⟩
  intro t ht
  have hr : N.Remote j d t := N.remote_of_avoid (fun h => ht (Or.inl h))
  have hm : ¬(N.part j d).Miss M t (N.pos j i) :=
    fun h => ht (Or.inr (Or.inl h))
  have hu : ¬N.FinalFrom M (N.inc i a x) j d t :=
    fun h => ht (Or.inr (Or.inr (Or.inl h)))
  have hv : ¬N.FinalFrom M w j d t :=
    fun h => ht (Or.inr (Or.inr (Or.inr h)))
  refine ⟨hr.1, N.witness_of_replacement (M := M) (by omega) hg hr
    (hd t hr hm hu) ?_⟩
  intro k c z hz
  have hkj : k ≠ j := fun h => hw ⟨k, c, z, hz, Or.inl h⟩
  have hi : ¬(N.part k c).Short (M - 1) z (N.pos k j) := by
    intro h
    exact hw ⟨k, c, z, hz, Or.inr (Or.inl ⟨hkj, h⟩)⟩
  refine ⟨N.route_bounds_of_avoid hkj hi ?_, ?_⟩
  · exact fun h => hv ⟨k, c, z, hz, h⟩
  · exact fun h => hw ⟨k, c, z, hz, Or.inr (Or.inr ⟨hkj, h⟩)⟩

end FinalLists

section WitnessCounting

variable [Fintype J] [Fintype I] [Fintype V]
variable {M A b v r B E D U lo H : ℕ}

/-- For a fixed source, at most one other region can have an adjacent
    junction. This follows from separation inside the source copy. -/
theorem adjacent_region_count (hM : 4 ≤ M) (hg : N.Geometry M A)
    (i : J) (a : Bool) (x : V) :
    tally (fun l => i ≠ l ∧ ∃ c,
      (N.part i a).graph.Adj x (N.port i a l c)) ≤ 1 := by
  apply tally_le_one
  rintro l k ⟨hil, c, e⟩ ⟨hik, d, f⟩
  have p : Walk (N.part i a).graph.Adj (N.port i a l c)
      (N.port i a k d) 2 :=
    Walk.two_iff.mpr ⟨x, (N.part i a).graph.symm e, f⟩
  have h := N.step_cost hg hil hik (r := 2) (by omega) p
  by_contra hne
  have hl := h.2 (Ne.symm hne)
  omega

/-- The tie exclusion uses only the two copies of the at most one
    adjacent region. These are different from the edge's own copy. -/
theorem tie_count (hM : 4 ≤ M) (hg : N.Geometry M A)
    {i : J} {a : Bool} {x y : V} {L : I → Prop}
    (hl : N.EdgeList M lo H i a x y L) :
    tally (fun j => N.places i L j ∧ N.Tie M i a x j) ≤ 2 * H := by
  let T : J → Prop := fun l => i ≠ l ∧ ∃ c,
    (N.part i a).graph.Adj x (N.port i a l c)
  let Q : J → Bool → J → Prop := fun l c j =>
    N.places i L j ∧ N.places l ((N.part l c).Short M (N.port l c i a)) j
  refine le_trans (tally_cover (n := 2 * H) T
    (fun l j => ∃ c, Q l c j) ?_ ?_) ?_
  · rintro j ⟨hj, l, c, hil, hlj, e, hs⟩
    exact ⟨l, ⟨hil, c, e⟩, c, hj, hlj, hs⟩
  · intro l ht
    apply tally_bool_exists (Q l)
    intro c
    exact hl.other l c (N.port l c i a) (Or.inl (Ne.symm ht.1))
  · have h := Nat.mul_le_mul_right (2 * H) (N.adjacent_region_count hM hg i a x)
    simpa only [one_mul] using h

/-- In the edge copy the inherited overlap applies to the actual
    replacement. In every other copy a scalar intersection suffices. -/
theorem replacement_intersection {i k : J} {a c : Bool} {x y z : V}
    {L : I → Prop} (hl : N.EdgeList M lo H i a x y L)
    (hne : N.inc k c z ≠ N.inc i a y) :
    tally (fun j => N.places i L j ∧
      N.places k ((N.part k c).ActualShort M z) j) ≤ H := by
  by_cases he : k = i ∧ c = a
  · obtain ⟨hki, hca⟩ := he
    subst k
    subst c
    have hzy : z ≠ y := by
      intro h
      subst z
      exact hne rfl
    refine le_trans (tally_mono
      (Q := N.places i (fun l => L l ∧ (N.part i a).ActualShort M z l)) ?_) ?_
    · rintro j ⟨hj, hs⟩
      exact ⟨hj.1, hj.2, hs.2⟩
    · rw [N.places_count]
      exact hl.overlap z hzy
  · have hdiff : k ≠ i ∨ c ≠ a := by
      by_cases hki : k = i
      · exact Or.inr (fun hca => he ⟨hki, hca⟩)
      · exact Or.inl hki
    refine le_trans (tally_mono ?_) (hl.other k c z hdiff)
    rintro j ⟨hj, hk, hs⟩
    exact ⟨hj, hk, (N.part k c).actual_short_implies_short hs⟩

theorem replacement_bad_count (h : N.Estimates M b v r B E D U)
    {i : J} {a : Bool} {x y : V} {L : I → Prop} {w : N.Node}
    (hl : N.EdgeList M lo H i a x y L) (hw : w ≠ N.inc i a y) :
    tally (fun j => N.places i L j ∧ N.ReplacementBad M w j) ≤
      2 * (1 + (v + H)) := by
  let Q : J → Bool → V → J → Prop := fun k c z j =>
    k = j ∨ N.places k ((N.part k c).Short (M - 1) z) j ∨
      (N.places i L j ∧ N.places k ((N.part k c).ActualShort M z) j)
  refine N.tally_starts w Q ?_ ?_
  · rintro j ⟨hj, k, c, z, hz, hbad⟩
    refine ⟨k, c, z, hz, ?_⟩
    rcases hbad with he | hd | ha
    · exact Or.inl he
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr ⟨hj, ha⟩)
  · intro k c z hz
    unfold Q
    refine (tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq k) ?_)
    refine (tally_or_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [N.places_count]
      exact h.deepRow k c z
    · exact N.replacement_intersection hl (fun he => hw (hz.symm.trans he))

/-- Surviving destinations may depend on the replacement vertex. The
    graph, the local list and its intersection bounds are fixed first. -/
theorem surviving_destinations {s : ℕ} (hM : 4 ≤ M) (hg : N.Geometry M A)
    (h : N.Estimates M b v r B E D U)
    {i : J} {a : Bool} {x y : V} {L : I → Prop} {w : N.Node}
    (hl : N.EdgeList M lo H i a x y L) (hw : w ≠ N.inc i a y)
    (hs : s + (2 * H + 2 * (1 + (v + H))) ≤ lo) :
    s ≤ tally (fun j => N.places i L j ∧
      ¬(N.Tie M i a x j ∨ N.ReplacementBad M w j)) := by
  apply tally_prune (n := 2 * H + 2 * (1 + (v + H)))
  · rw [N.places_count]
    exact hs.trans hl.lower
  · exact (tally_inter_or _ _ _).trans (Nat.add_le_add
      (N.tie_count hM hg hl) (N.replacement_bad_count h hl hw))

theorem final_from_count (h : N.Estimates M b v r B E D U)
    (u : N.Node) (j : J) (d : Bool) :
    tally (N.FinalFrom M u j d) ≤ 2 * (B + v * B) := by
  refine N.tally_starts u (fun i a x => N.FinalFail M M i a x j d) ?_ ?_
  · intro t ht
    exact ht
  · intro i a x _
    exact N.final_fail_count i a x j d (h.deepRow i a x) (h.shortCol j d)

/-- The target loss in each selected copy is independent of the list
    length. This count includes the exclusions for both endpoints. -/
theorem target_bad_count (h : N.Estimates M b v r B E D U)
    (u w : N.Node) (i j : J) (d : Bool) :
    tally (N.TargetBad M u w i j d) ≤ U + D + 4 * (B + v * B) := by
  unfold TargetBad
  refine le_trans ((tally_or_le _ _).trans
    (Nat.add_le_add (h.boundary j d) ((tally_or_le _ _).trans
      (Nat.add_le_add (h.missCol j d (N.pos j i)) ((tally_or_le _ _).trans
        (Nat.add_le_add (N.final_from_count h u j d)
          (N.final_from_count h w j d))))))) ?_
  omega

/-- An internal target belongs to a unique region. -/
def LivesIn (j : J) (u : N.Node) : Prop :=
  ∃ d t, N.inc j d t = u ∧ (N.part j d).Interior t

theorem lives_unique {j k : J} {u : N.Node}
    (hj : N.LivesIn j u) (hk : N.LivesIn k u) : j = k := by
  obtain ⟨d, t, ht, _⟩ := hj
  obtain ⟨c, z, hz, hi⟩ := hk
  exact (N.interior_preimage hi (ht.trans hz.symm)).1

variable [Fintype N.Node] [Nonempty I]

/-- A fixed surviving destination contributes all but the explicitly
    bounded target exceptions in one of its two copies. -/
theorem witnesses_in_region (hM : 4 ≤ M) (hg : N.Geometry M A)
    (h : N.Estimates M b v r B E D U) {i j : J} {a : Bool} {x y : V}
    {w : N.Node} (hij : i ≠ j) (he : N.Destination M i a x y j)
    (hn : ¬N.Tie M i a x j) (hw : ¬N.ReplacementBad M w j) :
    Fintype.card V - (U + D + 4 * (B + v * B)) ≤
      tally (fun t => N.LivesIn j t ∧
        Witness N.graph (2 * M) (N.inc i a x) (N.inc i a y) w t) := by
  obtain ⟨d, hd⟩ := N.destination_witnesses hM hg hij he hn hw
  let P : V → Prop := fun t => ¬N.TargetBad M (N.inc i a x) w i j d t
  have hp : Fintype.card V - (U + D + 4 * (B + v * B)) ≤ tally P :=
    tally_survivors (fun _ hnot => hnot)
      (N.target_bad_count h (N.inc i a x) w i j d)
  refine hp.trans (tally_embed (N.inc j d) (N.inc_injective j d) ?_)
  intro t ht
  obtain ⟨hi, hwit⟩ := hd t ht
  exact ⟨⟨d, t, rfl, hi⟩, hwit⟩

/-- The global witness count for every legal replacement, including a
    replacement at an external junction or at the opposite scalar bit. -/
theorem witness_count {s : ℕ} (hM : 4 ≤ M) (hg : N.Geometry M A)
    (h : N.Estimates M b v r B E D U) (hl : N.Lists M lo H)
    (hs : s + (2 * H + 2 * (1 + (v + H))) ≤ lo)
    {u y w : N.Node} (he : Legal N.graph u y w) :
    s * (Fintype.card V - (U + D + 4 * (B + v * B))) ≤
      tally (Witness N.graph (2 * M) u y w) := by
  have hwy : w ≠ y := by
    intro heq
    subst w
    exact he.2.2 he.1
  obtain ⟨i, a, x, z, hx, hz, e⟩ := he.1
  subst u
  subst y
  obtain ⟨L, hL⟩ := hl i a x z e
  let K : J → Prop := fun j => N.places i L j ∧
    ¬(N.Tie M i a x j ∨ N.ReplacementBad M w j)
  let Q := Witness N.graph (2 * M) (N.inc i a x) (N.inc i a z) w
  let P : J → N.Node → Prop := fun j t => N.LivesIn j t ∧ Q t
  have hk : s ≤ tally K := N.surviving_destinations hM hg h hL hwy hs
  refine le_trans (Nat.mul_le_mul_right _ hk)
    (tally_disjoint_lower K P Q ?_ ?_ ?_)
  · rintro j ⟨hj, hn⟩
    exact N.witnesses_in_region hM hg h hj.1 (hL.entries j hj)
      (fun ht => hn (Or.inl ht)) (fun hw => hn (Or.inr hw))
  · intro j t ht
    exact ht.2
  · intro j k t hj hk'
    exact N.lives_unique hj.1 hk'.1

end WitnessCounting

end Regions

/-! Normalization of the final counts. All rounding is in the direction
    justified by the respective upper or lower bound. -/

section FinalArithmetic

/-- A coefficient for the total exceptional fraction, before imposing
    the uniform growth bounds on the parameters. -/
def bandCost (v r d u e : ℕ) : ℕ :=
  2 * (u + 2 * ((1 + (v + r)) + ((v + v * v + d) + e)))

theorem scale_band_total {k j n m b v r d u e s : ℕ}
    (hk : 0 < k) (hkj : k ≤ j) (hn : j * n ≤ m)
    (he : b * b ≤ e * k)
    (hs : s ≤ 2 * (j * (u * n / k) +
      2 * ((1 + (v + r)) * n +
        (j * (v * n / k + v * (v * n / k) + d * n / k) + b * (b * n / k))))) :
    s * k ≤ bandCost v r d u e * m := by
  have hu : j * (u * n / k) * k ≤ u * (j * n) := by
    calc
      _ = j * (u * n / k * k) := by ring
      _ ≤ j * (u * n) := Nat.mul_le_mul_left j (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  have hsource : (1 + (v + r)) * n * k ≤ (1 + (v + r)) * (j * n) := by
    calc
      _ = (1 + (v + r)) * (k * n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hkj)
  have hcol : (v * n / k + v * (v * n / k) + d * n / k) * k ≤
      (v + v * v + d) * n := by
    calc
      _ = v * n / k * k + v * (v * n / k * k) + d * n / k * k := by ring
      _ ≤ v * n + v * (v * n) + d * n := Nat.add_le_add
        (Nat.add_le_add (Nat.div_mul_le_self _ _)
          (Nat.mul_le_mul_left v (Nat.div_mul_le_self _ _)))
        (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  have hfinal : j * (v * n / k + v * (v * n / k) + d * n / k) * k ≤
      (v + v * v + d) * (j * n) := by
    calc
      _ = j * ((v * n / k + v * (v * n / k) + d * n / k) * k) := by ring
      _ ≤ j * ((v + v * v + d) * n) := Nat.mul_le_mul_left j hcol
      _ = _ := by ring
  have hdouble : b * (b * n / k) * k ≤ e * (j * n) := by
    calc
      _ ≤ e * n * k := Nat.mul_le_mul_right k (div_scaled_bound hk he)
      _ ≤ e * n * j := Nat.mul_le_mul_left _ hkj
      _ = _ := by ring
  calc
    s * k ≤ 2 * (j * (u * n / k) +
        2 * ((1 + (v + r)) * n +
          (j * (v * n / k + v * (v * n / k) + d * n / k) + b * (b * n / k)))) * k :=
      Nat.mul_le_mul_right k hs
    _ = 2 * (j * (u * n / k) * k +
        2 * ((1 + (v + r)) * n * k +
          (j * (v * n / k + v * (v * n / k) + d * n / k) * k +
            b * (b * n / k) * k))) := by ring
    _ ≤ 2 * (u * (j * n) + 2 * ((1 + (v + r)) * (j * n) +
        ((v + v * v + d) * (j * n) + e * (j * n)))) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add hu (Nat.mul_le_mul_left 2
        (Nat.add_le_add hsource (Nat.add_le_add hfinal hdouble))))
    _ = bandCost v r d u e * (j * n) := by unfold bandCost; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hn

/-- If the sum of the scaled exclusion allowances is at most one
    half, at least half the targets in a chosen copy survive. -/
theorem half_targets {k n b v d u : ℕ} (hk : 0 < k)
    (h : 2 * (u + d + 4 * (b + v * b)) ≤ k) :
    n ≤ 2 * (n - (u * n / k + d * n / k +
      4 * (b * n / k + v * (b * n / k)))) := by
  have hcount : 2 * (u * n / k + d * n / k +
      4 * (b * n / k + v * (b * n / k))) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ = 2 * (u * n / k * k + d * n / k * k +
          4 * (b * n / k * k + v * (b * n / k * k))) := by ring
      _ ≤ 2 * (u * n + d * n + 4 * (b * n + v * (b * n))) := by
        exact Nat.mul_le_mul_left 2 (Nat.add_le_add
          (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _))
          (Nat.mul_le_mul_left 4 (Nat.add_le_add (Nat.div_mul_le_self _ _)
            (Nat.mul_le_mul_left v (Nat.div_mul_le_self _ _)))))
      _ = 2 * (u + d + 4 * (b + v * b)) * n := by ring
      _ ≤ k * n := Nat.mul_le_mul_right n h
  omega

/-- The factor eight accounts for at most twice as many regions as
    labels, two copies per region and a surviving half-copy. -/
theorem scale_witness_total {q c Q k j n m s t w : ℕ}
    (hq : q ≤ c * Q * s) (hj : j ≤ 2 * k)
    (hm : m ≤ j * (2 * n)) (hn : n ≤ 2 * t) (hw : s * t ≤ w) :
    q * m ≤ (8 * c) * Q * k * w := by
  calc
    q * m ≤ (c * Q * s) * ((2 * k) * (2 * (2 * t))) :=
      Nat.mul_le_mul hq (hm.trans (Nat.mul_le_mul hj (Nat.mul_le_mul_left 2 hn)))
    _ = (8 * c) * Q * k * (s * t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hw

end FinalArithmetic

namespace Regions

variable {J I V W : Type*} (N : Regions J I V W)
variable [Fintype J] [Fintype I] [Fintype V] [Fintype N.Node]

/-- Deterministic reduction from a family of final pieces and their
    finite placement estimates to the economic equilibrium criterion.
    All hypotheses concern the pieces, their placements or integer
    parameter inequalities. -/
theorem scaled_counts [Nonempty I] [Nonempty J]
    {M A b v r d u e lo H s q Q α β c : ℕ}
    (hk : 0 < Fintype.card I) (hM : 4 ≤ M)
    (hg : N.Geometry M A) (hf : N.FlexCover M)
    (hp : ∀ i a, (N.part i a).Bounds M b v r d)
    (hu : ∀ i a, tally (fun x => ∃ l, (N.part i a).Short 3 x l) *
      Fintype.card I ≤ u * Fintype.card V)
    (hl : N.Lists M lo H)
    (he : b * b ≤ e * Fintype.card I)
    (hs : s + (2 * H + 2 * (1 + (v + H))) ≤ lo)
    (ht : 2 * (u + d + 4 * (b + v * b)) ≤ Fintype.card I)
    (hq : 0 < q) (hQ : 0 < Q) (hc : 0 < c)
    (hlabels : q ≤ c * Q * s)
    (hcap : 3 * A ≤ α * Q)
    (hband : bandCost v r d u e ≤ β * Q ^ 2)
    (hsparse : β * Q ^ 2 < Fintype.card I)
    (hbudget : 2 * α * β * (8 * c) * Q ^ 4 ≤ q) :
    ScaledCounts N.graph (2 * M) (Fintype.card I) q Q α β (8 * c) := by
  obtain ⟨i⟩ := ‹Nonempty J›
  obtain ⟨hkj, hj⟩ := N.region_card_bounds i
  have hest := N.estimates_of_bounds hk hp hu
  refine ⟨N.connected hg, by omega, hq, hQ, by omega, hsparse, hbudget,
    ?_, ?_, ?_⟩
  · intro x t
    obtain ⟨m, hm, p⟩ := N.cap hg x t
    exact (hops_le p).trans (hm.trans hcap)
  · intro x
    have hcount := N.off_band_count hg hf hest x
    exact (scale_band_total hk hkj N.node_card_lower he hcount).trans
      (Nat.mul_le_mul_right _ hband)
  · intro x y w hlegal
    have hw := N.witness_count hM hg hest hl hs hlegal
    have hj' : Fintype.card J ≤ 2 * Fintype.card I := by omega
    exact scale_witness_total hlabels hj' N.node_card_le
      (half_targets (n := Fintype.card V) hk ht) hw

end Regions

end

end FE207



namespace FE207

open scoped Classical

noncomputable section

/-! Transporting copies of a piece. The permutations used for the last
    assembly vary with the region, the copy, and the child. We keep the
    underlying port maps fixed by transporting each child graph along a
    permutation of its vertices. This also fixes the carrier of the
    quotient used to assemble each copy. -/

section PermutationExtension

variable {α β : Type*}

def permuteImage (f : α → β) (e : α ≃ α) (x : β) : β :=
  if h : ∃ a, f a = x then f (e (Classical.choose h)) else x

theorem permuteImage_on (f : α → β) (hf : Function.Injective f)
    (e : α ≃ α) (a : α) : permuteImage f e (f a) = f (e a) := by
  have h : ∃ b, f b = f a := ⟨a, rfl⟩
  rw [permuteImage, dite_eq_left h, hf (Classical.choose_spec h)]

theorem permuteImage_off (f : α → β) (e : α ≃ α) {x : β}
    (h : ¬∃ a, f a = x) : permuteImage f e x = x := by
  rw [permuteImage, dite_eq_right h]

theorem permuteImage_inverse (f : α → β) (hf : Function.Injective f)
    (e : α ≃ α) (x : β) :
    permuteImage f e.symm (permuteImage f e x) = x := by
  by_cases h : ∃ a, f a = x
  · obtain ⟨a, rfl⟩ := h
    rw [permuteImage_on f hf, permuteImage_on f hf, e.symm_apply_apply]
  · rw [permuteImage_off f e h, permuteImage_off f e.symm h]

/-- Extend a permutation of an embedded set by fixing its complement. -/
def extendPerm (f : α → β) (hf : Function.Injective f) (e : α ≃ α) : β ≃ β where
  toFun := permuteImage f e
  invFun := permuteImage f e.symm
  left_inv := permuteImage_inverse f hf e
  right_inv := permuteImage_inverse f hf e.symm

theorem extendPerm_on (f : α → β) (hf : Function.Injective f)
    (e : α ≃ α) (a : α) : extendPerm f hf e (f a) = f (e a) :=
  permuteImage_on f hf e a

theorem extendPerm_off (f : α → β) (hf : Function.Injective f)
    (e : α ≃ α) {x : β} (h : ¬∃ a, f a = x) :
    extendPerm f hf e x = x := permuteImage_off f e h

def permuteLabels (e : α ≃ α) : (α × Bool) ≃ (α × Bool) where
  toFun := fun z => (e z.1, z.2)
  invFun := fun z => (e.symm z.1, z.2)
  left_inv := by
    rintro ⟨a, b⟩
    exact Prod.ext (e.symm_apply_apply a) rfl
  right_inv := by
    rintro ⟨a, b⟩
    exact Prod.ext (e.apply_symm_apply a) rfl

theorem tally_transfer [Fintype α] (e : α ≃ α) {P Q : α → Prop}
    (h : ∀ x, P x → Q (e x)) : tally P ≤ tally Q := by
  refine le_trans (tally_mono (Q := fun x => Q (e x)) h) ?_
  exact le_of_eq (tally_reindex Q e)

end PermutationExtension

section PullGraphs

variable {V W : Type*}

theorem walk_along {R : V → V → Prop} {S : W → W → Prop}
    (f : V → W) (hf : ∀ x y, R x y → S (f x) (f y))
    {x y : V} {m : ℕ} (p : Walk R x y m) : Walk S (f x) (f y) m := by
  induction p with
  | nil => exact Walk.nil _
  | cons e _ ih => exact Walk.cons (hf _ _ e) ih

def pullGraph (G : SimpleGraph V) (e : V ≃ V) : SimpleGraph V where
  Adj x y := G.Adj (e x) (e y)
  symm := by
    intro x y h
    exact G.symm h
  loopless := fun x => G.loopless (e x)

/-- Relabeling preserves every walk length, in both directions. -/
theorem pull_walk (G : SimpleGraph V) (e : V ≃ V)
    {x y : V} {m : ℕ} :
    Walk (pullGraph G e).Adj x y m ↔ Walk G.Adj (e x) (e y) m := by
  constructor
  · intro p
    exact walk_along (R := (pullGraph G e).Adj) (S := G.Adj)
      e (fun _ _ h => h) p
  · intro p
    have hf : ∀ a b, G.Adj a b → (pullGraph G e).Adj (e.symm a) (e.symm b) := by
      intro a b h
      change G.Adj (e (e.symm a)) (e (e.symm b))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact h
    have q := walk_along e.symm hf p
    rw [e.symm_apply_apply, e.symm_apply_apply] at q
    exact q

theorem pull_within (G : SimpleGraph V) (e : V ≃ V)
    {R : ℕ} {x y : V} :
    Within (pullGraph G e) R x y ↔ Within G R (e x) (e y) := by
  constructor
  · rintro ⟨m, hm, p⟩
    exact ⟨m, hm, (pull_walk G e).mp p⟩
  · rintro ⟨m, hm, p⟩
    exact ⟨m, hm, (pull_walk G e).mpr p⟩

theorem pull_shorter (G : SimpleGraph V) (e : V ≃ V)
    {R : ℕ} {x y : V} :
    Shorter (pullGraph G e) R x y ↔ Shorter G R (e x) (e y) := by
  constructor
  · rintro ⟨m, hm, p⟩
    exact ⟨m, hm, (pull_walk G e).mp p⟩
  · rintro ⟨m, hm, p⟩
    exact ⟨m, hm, (pull_walk G e).mpr p⟩

theorem pull_first (G : SimpleGraph V) (e : V ≃ V)
    {R : ℕ} {x y t : V} (h : FirstStep G R (e x) (e y) (e t)) :
    FirstStep (pullGraph G e) R x y t := by
  intro z m hz p hm
  exact e.injective (h (e z) m hz ((pull_walk G e).mp p) hm)

end PullGraphs

namespace Piece

variable {I V W : Type*}

section FixedPorts

variable (P : Piece I V W)

theorem port_pair_injective :
    Function.Injective (fun z : I × Bool => P.port z.1 z.2) := by
  intro z w h
  exact Prod.ext (P.ports h).1 (P.ports h).2

def turn (e : I ≃ I) : V ≃ V :=
  extendPerm (fun z : I × Bool => P.port z.1 z.2) P.port_pair_injective
    (permuteLabels e)

def turnLabel (e : I ≃ I) : W ≃ W := extendPerm P.label P.labels e

theorem turn_port (e : I ≃ I) (i : I) (b : Bool) :
    P.turn e (P.port i b) = P.port (e i) b := by
  exact extendPerm_on (fun z : I × Bool => P.port z.1 z.2)
    P.port_pair_injective (permuteLabels e) (i, b)

theorem turn_label (e : I ≃ I) (i : I) :
    P.turnLabel e (P.label i) = P.label (e i) :=
  extendPerm_on P.label P.labels e i

theorem turn_interior (e : I ≃ I) {x : V} (hx : P.Interior x) :
    P.turn e x = x := by
  unfold turn
  apply extendPerm_off
  rintro ⟨z, hz⟩
  exact hx z.1 z.2 hz.symm

/-- The scalar and actual relabelings commute with projection,
    including on the ordinary vertices fixed by both relabelings. -/
theorem turn_project (e : I ≃ I) (x : V) :
    P.turnLabel e (P.proj x) = P.proj (P.turn e x) := by
  by_cases hx : ∃ i b, x = P.port i b
  · obtain ⟨i, b, he⟩ := hx
    subst x
    rw [P.at_port, P.turn_label, P.turn_port, P.at_port]
  · have hi : P.Interior x := fun i b he => hx ⟨i, b, he⟩
    rw [P.turn_interior e hi]
    unfold turnLabel
    apply extendPerm_off
    rintro ⟨i, he⟩
    obtain ⟨b, hb⟩ := P.from_label x i he.symm
    exact hi i b hb

/-- A placed copy has the same named ports and projection function as
    the original piece. Its edges are transported by the permutation.
    Thus position i has the old role of position e i. -/
def placed (e : I ≃ I) : Piece I V W where
  graph := pullGraph P.graph (P.turn e)
  scalar := pullGraph P.scalar (P.turnLabel e)
  port := P.port
  label := P.label
  proj := P.proj
  ports := P.ports
  labels := P.labels
  at_port := P.at_port
  from_label := P.from_label
  onto := P.onto
  edges := by
    intro a b
    change P.scalar.Adj (P.turnLabel e a) (P.turnLabel e b) ↔
      ∃ x y, P.proj x = a ∧ P.proj y = b ∧
        P.graph.Adj (P.turn e x) (P.turn e y)
    rw [P.edges]
    constructor
    · rintro ⟨u, v, hu, hv, h⟩
      obtain ⟨x, rfl⟩ := (P.turn e).surjective u
      obtain ⟨y, rfl⟩ := (P.turn e).surjective v
      exact ⟨x, y,
        (P.turnLabel e).injective ((P.turn_project e x).trans hu),
        (P.turnLabel e).injective ((P.turn_project e y).trans hv), h⟩
    · rintro ⟨x, y, rfl, rfl, h⟩
      exact ⟨P.turn e x, P.turn e y, (P.turn_project e x).symm,
        (P.turn_project e y).symm, h⟩

theorem placed_short (e : I ≃ I) (R : ℕ) (x : V) (j : I) :
    (P.placed e).Short R x j ↔ P.Short R (P.turn e x) (e j) := by
  change Shorter (pullGraph P.scalar (P.turnLabel e)) R (P.proj x) (P.label j) ↔
    Shorter P.scalar R (P.proj (P.turn e x)) (P.label (e j))
  rw [pull_shorter, P.turn_project, P.turn_label]

theorem placed_actual_short (e : I ≃ I) (R : ℕ) (x : V) (j : I) :
    (P.placed e).ActualShort R x j ↔ P.ActualShort R (P.turn e x) (e j) := by
  change (∃ b, Shorter (pullGraph P.graph (P.turn e)) R x (P.port j b)) ↔
    ∃ b, Shorter P.graph R (P.turn e x) (P.port (e j) b)
  simp only [pull_shorter, P.turn_port]

theorem placed_within (e : I ≃ I) (R : ℕ) (x : V) (j : I) (b : Bool) :
    Within (P.placed e).graph R x ((P.placed e).port j b) ↔
      Within P.graph R (P.turn e x) (P.port (e j) b) := by
  change Within (pullGraph P.graph (P.turn e)) R x (P.port j b) ↔ _
  rw [pull_within, P.turn_port]

theorem placed_pair_within (e : I ≃ I) (R : ℕ) (i j : I) (b c : Bool) :
    Within (P.placed e).graph R ((P.placed e).port i b) ((P.placed e).port j c) ↔
      Within P.graph R (P.port (e i) b) (P.port (e j) c) := by
  change Within (pullGraph P.graph (P.turn e)) R (P.port i b) (P.port j c) ↔ _
  rw [pull_within, P.turn_port, P.turn_port]

theorem placed_segment (e : I ≃ I) (i j : I) (m : ℕ) :
    Walk (P.placed e).scalar.Adj ((P.placed e).label i) ((P.placed e).label j) m ↔
      Walk P.scalar.Adj (P.label (e i)) (P.label (e j)) m := by
  change Walk (pullGraph P.scalar (P.turnLabel e)).Adj (P.label i) (P.label j) m ↔ _
  rw [pull_walk, P.turn_label, P.turn_label]

theorem placed_clean (e : I ≃ I) (R : ℕ) (T : Bool → Bool) (i j : I) :
    (P.placed e).Clean R T i j ↔ P.Clean R T (e i) (e j) := by
  unfold Clean BitRule
  simp only [P.placed_segment, P.placed_pair_within]

theorem placed_flex (e : I ≃ I) (R : ℕ) (i j : I) :
    (P.placed e).Flex R i j ↔ P.Flex R (e i) (e j) := by
  unfold Flex Flexible
  simp only [P.placed_pair_within]

theorem placed_interior (e : I ≃ I) (x : V) :
    (P.placed e).Interior x ↔ P.Interior (P.turn e x) := by
  constructor
  · intro h j b he
    obtain ⟨i, rfl⟩ := e.surjective j
    exact h i b ((P.turn e).injective (he.trans (P.turn_port e i b).symm))
  · intro h j b he
    exact h (e j) b ((congrArg (P.turn e) he).trans (P.turn_port e j b))

theorem placed_miss (e : I ≃ I) (R : ℕ) (x : V) (j : I) :
    (P.placed e).Miss R x j ↔ P.Miss R (P.turn e x) (e j) := by
  constructor
  · intro h
    refine ⟨(P.placed_interior e x).mp h.1, ?_⟩
    intro ha
    exact h.2 (fun b => (P.placed_within e R x j b).mpr (ha b))
  · intro h
    refine ⟨(P.placed_interior e x).mpr h.1, ?_⟩
    intro ha
    exact h.2 (fun b => (P.placed_within e R x j b).mp (ha b))

theorem placed_geometry {R D : ℕ} {T : Bool → Bool}
    (h : P.Geometry R D T) (e : I ≃ I) : (P.placed e).Geometry R D T := by
  constructor
  · intro x y
    exact (pull_within P.graph (P.turn e)).mpr (h.cap _ _)
  · intro i j hij b
    exact (P.placed_pair_within e R i j b (T b)).mpr
      (h.transmit (e i) (e j) (fun he => hij (e.injective he)) b)
  · intro i j hij m p
    exact h.separated (e i) (e j) (fun he => hij (e.injective he)) m
      ((P.placed_segment e i j m).mp p)

theorem placed_first (e : I ≃ I) {R : ℕ} {x y : V} {j : I} {b : Bool}
    (h : FirstStep P.graph R (P.turn e x) (P.turn e y) (P.port (e j) b)) :
    FirstStep (P.placed e).graph R x y ((P.placed e).port j b) := by
  change FirstStep (pullGraph P.graph (P.turn e)) R x y (P.port j b)
  apply pull_first
  rw [P.turn_port]
  exact h

/-- Transport an individual forced entry, retaining the distinction
    between a port source and an interior source. -/
theorem placed_entry (e : I ≃ I) {R : ℕ} {T : Bool → Bool}
    {x y : V} {j : I}
    (h : P.Entry R T (P.turn e x) (P.turn e y) (e j)) :
    (P.placed e).Entry R T x y j := by
  refine ⟨fun hs => h.1 ((P.placed_short e R x j).mp hs), ?_⟩
  rcases h.2 with ⟨hi, ha, b, hf⟩ | ⟨i, b, hx, hc, hf⟩
  · exact Or.inl ⟨(P.placed_interior e x).mpr hi,
      fun c => (P.placed_within e R x j c).mpr (ha c), b,
      P.placed_first e hf⟩
  · obtain ⟨l, rfl⟩ := e.surjective i
    have he : x = P.port l b := (P.turn e).injective
      (hx.trans (P.turn_port e l b).symm)
    exact Or.inr ⟨l, b, he, (P.placed_clean e R T l j).mpr hc,
      P.placed_first e hf⟩

variable [Fintype I]

theorem placed_good_list (e : I ≃ I) {R lo hi H : ℕ} {T : Bool → Bool}
    {x y : V} {L : I → Prop}
    (h : P.GoodList R T lo hi H (P.turn e x) (P.turn e y) L) :
    (P.placed e).GoodList R T lo hi H x y (fun j => L (e j)) := by
  constructor
  · rw [tally_reindex]
    exact h.lower
  · rw [tally_reindex]
    exact h.upper
  · intro j hj
    exact P.placed_entry e (h.entries (e j) hj)
  · intro z hz
    have hne : P.turn e z ≠ P.turn e y :=
      fun he => hz ((P.turn e).injective he)
    refine le_trans (tally_transfer e ?_) (h.overlap _ hne)
    rintro j ⟨hj, hs⟩
    exact ⟨hj, (P.placed_actual_short e R z j).mp hs⟩

theorem placed_listed (e : I ≃ I) {R lo hi H : ℕ} {T : Bool → Bool}
    (h : P.Listed R T lo hi H) : (P.placed e).Listed R T lo hi H := by
  intro x y hxy
  obtain ⟨L, hL⟩ := h (P.turn e x) (P.turn e y) hxy
  exact ⟨_, P.placed_good_list e (x := x) (y := y) hL⟩

theorem placed_row (e : I ≃ I) {R b : ℕ}
    (h : ∀ x, tally (P.Short R x) ≤ b) (x : V) :
    tally ((P.placed e).Short R x) ≤ b := by
  refine le_trans (tally_transfer e ?_) (h (P.turn e x))
  intro j hj
  exact (P.placed_short e R x j).mp hj

variable [Fintype V]

/-- All row and column allowances survive independently in each
    placed copy. The column proof permutes the actual source type. -/
theorem placed_bounds (e : I ≃ I) {R b v r d : ℕ}
    (h : P.Bounds R b v r d) : (P.placed e).Bounds R b v r d := by
  constructor
  · exact P.placed_row e h.shortRow
  · exact P.placed_row e h.deepRow
  · intro j
    refine le_trans (Nat.mul_le_mul_right _ (tally_transfer (P.turn e) ?_))
      (h.shortCol (e j))
    intro x hx
    exact (P.placed_short e R x j).mp hx
  · intro j
    refine le_trans (Nat.mul_le_mul_right _ (tally_transfer (P.turn e) ?_))
      (h.deepCol (e j))
    intro x hx
    exact (P.placed_short e (R - 1) x j).mp hx
  · intro x
    refine le_trans (tally_transfer e ?_) (h.missRow (P.turn e x))
    intro j hj
    exact (P.placed_miss e R x j).mp hj
  · intro j
    refine le_trans (Nat.mul_le_mul_right _ (tally_transfer (P.turn e) ?_))
      (h.missCol (e j))
    intro x hx
    exact (P.placed_miss e R x j).mp hx

end FixedPorts

/-! One assembly of independently placed copies of a common piece. -/

section SameCarrier

variable (P : Piece I V W)

def rows (σ : I → I ≃ I) (i : I) : Piece I V W := P.placed (σ i)

abbrev Joined := (actual (fun _ : I => P)).Node

abbrev JoinedScalar := (shadows (fun _ : I => P)).Node

/-- The carriers do not depend on the placement. Both gluing setoids
    depend only on the ports, labels and the fixed bit involution. -/
def build (σ : I → I ≃ I) : Piece I P.Joined P.JoinedScalar :=
  combine (P.rows σ)

abbrev joinedFintype [Fintype I] [Fintype V] : Fintype P.Joined :=
  (actual (fun _ : I => P)).nodeFintype

theorem row_geometry {R D : ℕ} {T : Bool → Bool}
    (h : P.Geometry R D T) (σ : I → I ≃ I) (i : I) :
    (P.rows σ i).Geometry R D T := P.placed_geometry h (σ i)

theorem build_geometry {R D : ℕ} {T : Bool → Bool}
    (hR : 2 ≤ R) (ht : T = id ∨ T = Bool.not)
    (hg : P.Geometry R D T) (σ : I → I ≃ I)
    (ho : (shadows (P.rows σ)).Oriented R) :
    (P.build σ).Geometry (2 * R) (2 * D) Bool.not :=
  combine_geometry (P.rows σ) hR ht (P.row_geometry hg σ) ho

variable [Fintype I]

/-- The two row tests left after the deterministic large-radius
    bypass bound, together with the orientation constraint. -/
structure PlacementTests (σ : I → I ≃ I) (R t z : ℕ) : Prop where
  oriented : (shadows (P.rows σ)).Oriented R
  incoming : ∀ i, tally ((shadows (P.rows σ)).InShort R i) ≤ t
  intersection : ∀ i x, tally (fun j =>
    (projection (P.rows σ)).localShort R i x j ∧
      (shadows (P.rows σ)).InShort R i j) ≤ z

def nextShort (b v t e : ℕ) : ℕ :=
  max (2 * (1 + (b + (t + b)))) (2 * (1 + 2 * b + e * v))

def nextDeep (v z e : ℕ) : ℕ :=
  max (2 * (1 + (v + z))) (2 * (1 + v + e))

def nextOverlap (H d z : ℕ) : ℕ := H + d + 2 + 6 * z

variable [Fintype V]

theorem row_bounds {R b v r d : ℕ} (h : P.Bounds R b v r d)
    (σ : I → I ≃ I) (i : I) :
    (P.rows σ i).Bounds R b v r d := P.placed_bounds (σ i) h

variable [f : Fintype P.Joined]

theorem joined_card_upper :
    Fintype.card P.Joined ≤ Fintype.card I * Fintype.card V := by
  exact (actual (fun _ : I => P)).node_card_le

theorem joined_card_lower :
    Fintype.card I * Fintype.card V ≤ 2 * Fintype.card P.Joined := by
  exact (actual (fun _ : I => P)).node_card_lower

/-- The new estimates include the entire radius-two neighborhood of
    the outer labels, which is needed when a copy is used in a region. -/
theorem build_bounds {R D b v r d t z e : ℕ} {T : Bool → Bool}
    (hk : 0 < Fintype.card I) (hR : 4 ≤ R)
    (ht : T = id ∨ T = Bool.not) (hg : P.Geometry R D T)
    (hb : P.Bounds R b v r d) (σ : I → I ≃ I)
    (hp : P.PlacementTests σ R t z) (he : b * b ≤ e * Fintype.card I) :
    (P.build σ).Bounds (2 * R) (nextShort b v t e) (nextDeep v z e)
      (r + 2) (2 * (1 + d)) ∧
    tally (fun x => ∃ j, (P.build σ).Short 3 x j) * Fintype.card I ≤
      2 * v * Fintype.card P.Joined := by
  letI : Fintype (actual (P.rows σ)).Node := f
  have hg' := P.row_geometry hg σ
  have hb' := P.row_bounds hb σ
  exact ⟨combine_bounds_large (P.rows σ) hk hR ht hg' hb' hp.incoming
      hp.intersection he,
    combine_near_boundary (P.rows σ) hk hR hg' hb'⟩

end SameCarrier

/-! Tests of individual segments, in the direction from the reserved
    label in the corresponding child. -/

section PairTests

variable (C : I → Piece I V W)

def DoubleClean (R : ℕ) (i j : I) : Prop :=
  i ≠ j ∧ (C i).Clean R Bool.not i j ∧ (C j).Clean R Bool.not j i

def OneFlexible (R : ℕ) (i j : I) : Prop :=
  (C i).Flex R i j ∨ (C j).Flex R j i

def FullFlexible (R : ℕ) (i j : I) : Prop :=
  (C i).Flex R i j ∧
    ∀ m, Walk (C i).scalar.Adj ((C i).label i) ((C i).label j) m → R ≤ m

theorem clean_of_double {R D : ℕ} (hR : 4 ≤ R)
    (hg : ∀ i, (C i).Geometry R D Bool.not)
    {i j : I} (h : DoubleClean C R i j) :
    (combine C).Clean (2 * R) Bool.not i j := by
  have ht : ∀ b : Bool, (!(!b)) = b := by
    intro b
    cases b <;> rfl
  exact combine_clean C hR (Or.inr rfl) hg h.1 h.2.1
    ((C j).clean_reverse h.2.2 ht)

theorem flex_of_one {R D : ℕ}
    (hg : ∀ i, (C i).Geometry R D Bool.not)
    {i j : I} (hij : i ≠ j) (h : OneFlexible C R i j) :
    (combine C).Flex (2 * R) i j := by
  apply combine_flex C (T := Bool.not) (Or.inr rfl) hg hij
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ((C j).flex_reverse h)

/-- The prescribed flexible position in the last child provides both
    outputs while the prescribed first edge is retained in the first. -/
theorem both_of_full_flexible {R D : ℕ} (hR : 4 ≤ R)
    (hg : ∀ i, (C i).Geometry R D Bool.not)
    {g j : I} {b : Bool} {y : V} (hgj : g ≠ j)
    (he : (C g).Entry R Bool.not ((C g).port g b) y j)
    (hp : FullFlexible C R j g) :
    (combine C).BothEntry (2 * R) ((combine C).port g b)
      ((actual C).inc g y) j := by
  apply combine_both_entry C hR hg hgj he ((C j).flex_reverse hp.1)
  intro m p
  exact hp.2 m (Walk.reversed (G := (C j).scalar) p)

end PairTests

end Piece

/-! Indexing and assembly of the last regions. A separate indexing
    structure allows the same names to be used before the independent
    copies of the final piece have been chosen. -/

structure RegionIndex (J I : Type*) where
  pos : J → J → I
  other : J → I → J
  other_ne : ∀ i l, i ≠ other i l
  pos_other : ∀ i l, pos i (other i l) = l
  other_pos : ∀ i j, i ≠ j → other i (pos i j) = j

namespace RegionIndex

variable {J I V W : Type*}

/-- Add a single region. In an old region its own unused name is
    assigned to the added region. In the added region the old names
    are unchanged. The parameter o supplies the unused diagonal value. -/
def addOne (o : I) : RegionIndex (I ⊕ Unit) I where
  pos := fun i j => Sum.elim id (fun _ => Sum.elim id (fun _ => o) i) j
  other := fun i l => if i = Sum.inl l then Sum.inr () else Sum.inl l
  other_ne := by
    intro i l
    by_cases h : i = Sum.inl l
    · subst i
      simp
    · rw [if_neg h]
      exact h
  pos_other := by
    intro i l
    by_cases h : i = Sum.inl l
    · subst i
      rw [if_pos rfl]
      rfl
    · rw [if_neg h]
      rfl
  other_pos := by
    intro i j hij
    cases j with
    | inl l =>
      change (if i = Sum.inl l then Sum.inr () else Sum.inl l) = Sum.inl l
      exact if_neg hij
    | inr u =>
      cases u
      cases i with
      | inl l =>
        change (if (Sum.inl l : I ⊕ Unit) = Sum.inl l then
          Sum.inr () else Sum.inl l) = Sum.inr ()
        exact if_pos rfl
      | inr u =>
        cases u
        exact (hij rfl).elim

theorem addOne_card (I : Type*) [Fintype I] :
    Fintype.card (I ⊕ Unit) = Fintype.card I + 1 := by
  simp [Fintype.card_sum]

variable (F : RegionIndex J I)

theorem other_injective (i : J) : Function.Injective (F.other i) := by
  intro l k h
  have he := congrArg (F.pos i) h
  rw [F.pos_other, F.pos_other] at he
  exact he

theorem pos_injective {i j l : J} (hij : i ≠ j) (hil : i ≠ l)
    (h : F.pos i j = F.pos i l) : j = l := by
  exact (F.other_pos i j hij).symm.trans
    ((congrArg (F.other i) h).trans (F.other_pos i l hil))

def fill (parts : J → Bool → Piece I V W) : Regions J I V W where
  part := parts
  pos := F.pos
  other := F.other
  other_ne := F.other_ne
  pos_other := F.pos_other
  other_pos := F.other_pos

variable (P : Piece I V W) (σ : J → Bool → I → I ≃ I)

/-- Every copy has its own full array of child placements. The common
    carriers make this a concrete instance of the transposed gluing. -/
def grid : Regions J I P.Joined P.JoinedScalar :=
  F.fill (fun i a => P.build (σ i a))

abbrev gridFintype [Fintype J] [Fintype I] [Fintype V] :
    Fintype (F.grid P σ).Node := by
  letI : Fintype P.Joined := P.joinedFintype
  exact (F.grid P σ).nodeFintype

/-- The first schedule condition only asks for a flexible segment in
    one of the two starting regions of each external source. -/
def TripleFlex (R : ℕ) : Prop :=
  ∀ i l j a b, i ≠ l → i ≠ j → l ≠ j →
    Piece.OneFlexible (P.rows (σ i a)) R (F.pos i l) (F.pos i j) ∨
    Piece.OneFlexible (P.rows (σ l b)) R (F.pos l i) (F.pos l j)

theorem grid_flex {R D : ℕ} (hg : P.Geometry R D Bool.not)
    (h : F.TripleFlex P σ R) : (F.grid P σ).FlexCover (2 * R) := by
  intro i l j a b hil hij hlj
  rcases h i l j a b hil hij hlj with hi | hl
  · have hne : F.pos i l ≠ F.pos i j :=
      fun he => hlj (F.pos_injective hil hij he)
    exact Or.inl (Piece.flex_of_one (P.rows (σ i a))
      (P.row_geometry hg (σ i a)) hne hi)
  · have hne : F.pos l i ≠ F.pos l j :=
      fun he => hij (F.pos_injective (Ne.symm hil) hlj he)
    exact Or.inr (Piece.flex_of_one (P.rows (σ l b))
      (P.row_geometry hg (σ l b)) hne hl)

/-- A retained position for a source on an external junction. In its
    edge copy the last child is flexible at full scalar distance. In
    its other starting copy both children make clean transitions. -/
def ExternalTest (R : ℕ) (i : J) (a : Bool) (g : I) (b : Bool) (j : I) : Prop :=
  g ≠ j ∧ Piece.FullFlexible (P.rows (σ i a)) R j g ∧
    Piece.DoubleClean (P.rows (σ (F.other i g) b)) R
      (F.pos (F.other i g) i) (F.pos (F.other i g) (F.other i j))

/-- The external transition test supplies the exact final destination
    predicate used in the global witness count. -/
theorem external_destination {R D : ℕ} (hR : 4 ≤ R)
    (hg : P.Geometry R D Bool.not) {i j : J} {a b : Bool} {g : I} {y : V}
    (hij : i ≠ j)
    (he : (P.rows (σ i a) g).Entry R Bool.not
      ((P.rows (σ i a) g).port g b) y (F.pos i j))
    (ht : F.ExternalTest P σ R i a g b (F.pos i j)) :
    (F.grid P σ).Destination (2 * R) i a
      ((Piece.actual (P.rows (σ i a))).inc g ((P.rows (σ i a) g).port g b))
      ((Piece.actual (P.rows (σ i a))).inc g y) j := by
  obtain ⟨hgj, hflex, hclean⟩ := ht
  rw [F.other_pos i j hij] at hclean
  let l := F.other i g
  have hil : i ≠ l := F.other_ne i g
  have hpos : F.pos i l = g := F.pos_other i g
  have hlj : l ≠ j := by
    intro heq
    have h' := congrArg (F.pos i) heq
    exact hgj (hpos.symm.trans h')
  have hboth := Piece.both_of_full_flexible (P.rows (σ i a)) hR
    (P.row_geometry hg (σ i a)) hgj he hflex
  have hc := Piece.clean_of_double (P.rows (σ l b)) hR
    (P.row_geometry hg (σ l b)) hclean
  refine Or.inr ⟨l, b, hil, hlj, ?_, ?_, hc⟩
  · change (P.build (σ i a)).port g b = (P.build (σ i a)).port (F.pos i l) b
    rw [hpos]
  · change (P.build (σ i a)).BothEntry (2 * R)
      ((P.build (σ i a)).port (F.pos i l) b)
      ((Piece.actual (P.rows (σ i a))).inc g y) (F.pos i j)
    rw [hpos]
    exact hboth

end RegionIndex

namespace Regions

variable {J I V W : Type*} (N : Regions J I V W)
variable [Fintype J]

/-- Intersection control on the unpruned image of a child list. This
    can be checked before any destination or detour tests. -/
def OtherIntersections (M z : ℕ) (i : J) (a : Bool) (L : I → Prop) : Prop :=
  ∀ k c x, k ≠ i ∨ c ≠ a →
    tally (fun j => N.places i L j ∧
      N.places k ((N.part k c).Short M x) j) ≤ z

theorem other_intersections_subset {M z H : ℕ} {i : J} {a : Bool}
    {L U : I → Prop} (h : N.OtherIntersections M z i a L)
    (hs : ∀ j, U j → L j) (hz : z ≤ H) :
    N.OtherIntersections M H i a U := by
  intro k c x hd
  refine le_trans (tally_mono ?_) ((h k c x hd).trans hz)
  rintro j ⟨hj, hx⟩
  exact ⟨⟨hj.1, hs _ hj.2⟩, hx⟩

end Regions

namespace RegionIndex

variable {J I V W : Type*} (F : RegionIndex J I)
variable (P : Piece I V W) (σ : J → Bool → I → I ≃ I)
variable [Fintype J] [Fintype I]

/-- The remaining tests on each oriented child edge. The first three
    conjuncts concern its original list. The last two count successful
    positions before pruning, separately for the two source types. -/
def FinalTests (R old lo hi H v z : ℕ) : Prop :=
  ∀ i a g x y, (P.rows (σ i a) g).graph.Adj x y → ∃ L : I → Prop,
    (P.rows (σ i a) g).GoodList R Bool.not old hi H x y L ∧
    Piece.SparseOn (P.rows (σ i a)) R z g L ∧
    (F.grid P σ).OtherIntersections (2 * R) z i a L ∧
    ((∀ b, x ≠ (P.rows (σ i a) g).port g b) →
      lo + 2 * (v * (z + z)) ≤ tally (fun j => L j ∧
        Piece.Pass (P.rows (σ i a)) R Bool.not g x j)) ∧
    (∀ b, x = (P.rows (σ i a) g).port g b →
      lo ≤ tally (fun j => L j ∧ F.ExternalTest P σ R i a g b j))

variable [Fintype V]

/-- An edge entry retained in the interior case yields a final
    destination because the source is not a reserved port. -/
theorem internal_destination {R : ℕ} {i j : J} {a : Bool} {g : I} {x y : V}
    (hi : ∀ b, x ≠ (P.rows (σ i a) g).port g b)
    (he : (P.build (σ i a)).Entry (2 * R) Bool.not
      ((Piece.actual (P.rows (σ i a))).inc g x)
      ((Piece.actual (P.rows (σ i a))).inc g y) (F.pos i j)) :
    (F.grid P σ).Destination (2 * R) i a
      ((Piece.actual (P.rows (σ i a))).inc g x)
      ((Piece.actual (P.rows (σ i a))).inc g y) j := by
  exact Or.inl ⟨Piece.interior_of_not_reserved (P.rows (σ i a)) hi, he⟩

/-- The complete deterministic last-list induction. Every edge of
    every copy is covered by a child edge. The external case needs no
    detour pruning because its first segment starts at an outer label.
    The same overlap proof applies in both cases. -/
theorem grid_lists {R D old lo hi H v z d : ℕ}
    (hR : 4 ≤ R) (hg : P.Geometry R D Bool.not)
    (hdeep : ∀ x, tally (P.Short (R - 1) x) ≤ v)
    (hv : ∀ i a x, tally ((P.build (σ i a)).Short (2 * R - 1) x) ≤ d)
    (ht : F.FinalTests P σ R old lo hi H v z) :
    (F.grid P σ).Lists (2 * R) lo (Piece.nextOverlap H d z) := by
  intro i a u w e
  change (Piece.actual (P.rows (σ i a))).graph.Adj u w at e
  obtain ⟨g, x, y, hx, hy, hxy⟩ := e
  subst u
  subst w
  obtain ⟨L, hL, hs, hother, hkeep, hext⟩ := ht i a g x y hxy
  let C := P.rows (σ i a)
  have hgeo : ∀ l, (C l).Geometry R D Bool.not := P.row_geometry hg (σ i a)
  have hchild : ∀ l x, tally ((C l).Short (R - 1) x) ≤ v := by
    intro l x
    exact P.placed_row (σ i a l) hdeep x
  have hparent : ∀ x, tally ((Piece.combine C).Short (2 * R - 1) x) ≤ d :=
    hv i a
  have hz : z ≤ Piece.nextOverlap H d z := by
    unfold Piece.nextOverlap
    omega
  by_cases hp : ∃ b, x = (C g).port g b
  · obtain ⟨b, hb⟩ := hp
    subst x
    let U : I → Prop := fun j => L j ∧ F.ExternalTest P σ R i a g b j
    have hsub : ∀ j, U j → L j := fun _ hj => hj.1
    have hover := Piece.combine_overlap C hR (Piece.child_separated C hgeo)
      hL.overlap hs hparent
    have hother' := (F.grid P σ).other_intersections_subset hother hsub hz
    refine ⟨U, hext b rfl, ?_, (Piece.combine C).overlap_subset hover hsub,
      hother'⟩
    intro j hj
    have hu : U (F.pos i j) := hj.2
    exact F.external_destination P σ hR hg hj.1 (hL.entries _ hu.1) hu.2
  · have hi' : ∀ b, x ≠ (C g).port g b := fun b he => hp ⟨b, he⟩
    obtain ⟨U, hsub, hU⟩ := Piece.combine_good_list C hR (Or.inr rfl)
      hgeo hchild hparent hL hs (hkeep hi')
    have hother' := (F.grid P σ).other_intersections_subset hother hsub hz
    refine ⟨U, hU.lower, ?_, hU.overlap, hother'⟩
    intro j hj
    exact F.internal_destination P σ hi' (hU.entries _ hj.2)

variable [f : Fintype P.Joined]

/-- Simultaneous delivery of the final geometry, the two-bit coverage,
    the normalized local estimates and the lists needed by the global
    distance counting argument. The placement tests are still explicit
    hypotheses and are independent of the replacement vertex. -/
theorem grid_controls {R D b v r d t z e old lo hi H : ℕ}
    (hk : 0 < Fintype.card I) (hR : 4 ≤ R)
    (hg : P.Geometry R D Bool.not) (hb : P.Bounds R b v r d)
    (hp : ∀ i a, P.PlacementTests (σ i a) R t z)
    (he : b * b ≤ e * Fintype.card I)
    (hf : F.TripleFlex P σ R) (ht : F.FinalTests P σ R old lo hi H v z) :
    (F.grid P σ).Geometry (2 * R) (2 * D) ∧
    (F.grid P σ).FlexCover (2 * R) ∧
    (∀ i a, ((F.grid P σ).part i a).Bounds (2 * R)
      (Piece.nextShort b v t e) (Piece.nextDeep v z e) (r + 2) (2 * (1 + d))) ∧
    (∀ i a, tally (fun x => ∃ j, ((F.grid P σ).part i a).Short 3 x j) *
      Fintype.card I ≤ 2 * v * Fintype.card P.Joined) ∧
    (F.grid P σ).Lists (2 * R) lo (Piece.nextOverlap H (Piece.nextDeep v z e) z) := by
  have hbounds := fun i a => P.build_bounds hk hR (Or.inr rfl) hg hb
    (σ i a) (hp i a) he
  refine ⟨?_, F.grid_flex P σ hg hf, ?_, ?_, ?_⟩
  · intro i a
    exact P.build_geometry (by omega) (Or.inr rfl) hg (σ i a) (hp i a).oriented
  · intro i a
    exact (hbounds i a).1
  · intro i a
    exact (hbounds i a).2
  · exact F.grid_lists P σ hR hg hb.deepRow
      (fun i a => (hbounds i a).1.deepRow) ht

end RegionIndex

end

end FE207



namespace FE207

open scoped Classical

noncomputable section

/-! Numerical allowances for the recursive construction. All these
    estimates use natural numbers, including the lengths of the lists.
    The large constants leave room for the placement estimates. -/

section NaturalBounds

theorem le_power_of_positive {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    a ≤ a ^ n := by
  simpa only [pow_one] using (Nat.pow_le_pow_right ha hn)

theorem le_left_factor {a b : ℕ} (ha : 1 ≤ a) : b ≤ a * b := by
  simpa only [one_mul] using Nat.mul_le_mul_right b ha

theorem le_right_factor {a b : ℕ} (hb : 1 ≤ b) : a ≤ a * b := by
  simpa only [mul_one] using Nat.mul_le_mul_left a hb

theorem div_lower_twice {a q : ℕ} (ha : 0 < a) (hq : a ≤ q) :
    q ≤ 2 * a * (q / a) := by
  have hd : 1 ≤ q / a := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    simpa only [one_mul] using hq
  have hm := Nat.mod_lt q ha
  have he := Nat.mod_add_div q a
  have hl : a ≤ a * (q / a) := le_right_factor hd
  rw [Nat.mul_assoc]
  omega

theorem div_antitone_denominator {q a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    q / b ≤ q / a := by
  apply (Nat.le_div_iff_mul_le ha).mpr
  exact (Nat.mul_le_mul_left _ hab).trans (Nat.div_mul_le_self _ _)

theorem pow_dominates_index {K : ℕ} (hK : 2 ≤ K) (n : ℕ) :
    n + 1 ≤ K ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul ih hK
    omega

end NaturalBounds

/-- The three global numerical requirements on scale, field order and
    number of boundary labels. -/
structure Room (q k Q : ℕ) : Prop where
  positive : 1 ≤ Q
  large : 16384 * Q ^ 4 ≤ q
  square : q * q ≤ 3 * k

namespace Room

variable {q k Q : ℕ} (h : Room q k Q)

include h in
theorem mass : 16384 * Q ^ 2 ≤ q := by
  exact (Nat.mul_le_mul_left 16384
    (Nat.pow_le_pow_right h.positive (show 2 ≤ 4 by omega))).trans h.large

include h in
theorem cube_mass : 16384 * Q ^ 3 ≤ q := by
  exact (Nat.mul_le_mul_left 16384
    (Nat.pow_le_pow_right h.positive (show 3 ≤ 4 by omega))).trans h.large

include h in
theorem scale_le : Q ≤ q := by
  have h₁ := le_power_of_positive h.positive (show 1 ≤ 2 by omega)
  have h₂ := h.mass
  omega

include h in
theorem q_positive : 0 < q := by
  have h₁ := h.positive
  have h₂ := h.scale_le
  omega

include h in
theorem labels_positive : 0 < k := by
  have hp := Nat.mul_pos h.q_positive h.q_positive
  have hs := h.square
  omega

include h in
theorem square_scaled (a : ℕ) :
    a * q * (a * q) ≤ 3 * a ^ 2 * k := by
  calc
    _ = a ^ 2 * (q * q) := by ring
    _ ≤ a ^ 2 * (3 * k) := Nat.mul_le_mul_left _ h.square
    _ = _ := by ring

include h in
theorem square_allowance {a : ℕ} (ha : 3 ≤ a) :
    a * q * (a * q) ≤ a ^ 3 * k := by
  have h₁ : 3 * a ^ 2 ≤ a ^ 3 := by
    calc
      _ ≤ a * a ^ 2 := Nat.mul_le_mul_right _ ha
      _ = _ := by ring
  exact (h.square_scaled a).trans (Nat.mul_le_mul_right k h₁)

include h in
theorem label_mass : 16384 * (Q ^ 2 * q) ≤ 3 * k := by
  calc
    _ = 16384 * Q ^ 2 * q := by ring
    _ ≤ q * q := Nat.mul_le_mul_right q h.mass
    _ ≤ _ := h.square

include h in
theorem sparse : 40 * Q ^ 2 < k := by
  have h₁ : Q ^ 2 ≤ Q ^ 2 * q := le_right_factor h.q_positive
  have h₂ := h.label_mass
  have h₃ := le_power_of_positive h.positive (show 1 ≤ 2 by omega)
  have h₄ := h.positive
  omega

include h in
/-- Even after charging all the final-approach failures for both the
    source and the replacement, at least half a chosen copy remains. -/
theorem target_budget :
    2 * (2 * Q + Q + 4 * (Q * q + Q * (Q * q))) ≤ k := by
  have hsq := le_power_of_positive h.positive (show 1 ≤ 2 by omega)
  have h₁ : Q * q ≤ Q ^ 2 * q := Nat.mul_le_mul_right q hsq
  have h₂ : Q ≤ Q * q := le_right_factor h.q_positive
  have h₃ : Q * (Q * q) = Q ^ 2 * q := by ring
  have h₄ := h.label_mass
  omega

include h in
theorem band_budget : bandCost Q Q Q (2 * Q) (3 * Q ^ 2) ≤ 40 * Q ^ 2 := by
  have h₁ := le_power_of_positive h.positive (show 1 ≤ 2 by omega)
  have h₂ := h.positive
  have he : bandCost Q Q Q (2 * Q) (3 * Q ^ 2) =
      4 + 20 * Q + 16 * Q ^ 2 := by
    unfold bandCost
    ring
  omega

include h in
/-- The loss of destinations to ties and to the proposed new neighbor
    is absorbed before converting the surviving count to a fraction. -/
theorem surviving_budget {lo : ℕ} (hl : q ≤ 2 * Q * lo) :
    ∃ s : ℕ, s + (2 * Q + 2 * (1 + (Q + Q))) ≤ lo ∧ q ≤ 4 * Q * s := by
  let loss := 2 * Q + 2 * (1 + (Q + Q))
  have hsq := le_power_of_positive h.positive (show 1 ≤ 2 by omega)
  have hm := h.mass
  have he : 4 * Q * loss = 24 * Q ^ 2 + 8 * Q := by
    unfold loss
    ring
  have hsmall : 4 * Q * loss ≤ q := by omega
  have hhalf : 2 * Q * loss ≤ q := by
    have hh : 4 * Q * loss = 2 * (2 * Q * loss) := by ring
    omega
  have hpos : 0 < 2 * Q := by
    have hp := h.positive
    omega
  have hle : loss ≤ lo := Nat.le_of_mul_le_mul_left (hhalf.trans hl) hpos
  refine ⟨lo - loss, le_of_eq (Nat.sub_add_cancel hle), ?_⟩
  have hd : 4 * Q * (lo - loss) + 4 * Q * loss = 4 * Q * lo := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have htwice : 4 * Q * lo = 2 * (2 * Q * lo) := by ring
  omega

end Room

namespace Piece

variable {I V W : Type*} (P : Piece I V W)

theorem relax_geometry {R A D : ℕ} {T : Bool → Bool}
    (h : P.Geometry R A T) (hd : A ≤ D) : P.Geometry R D T := by
  refine ⟨?_, h.transmit, h.separated⟩
  intro x y
  obtain ⟨m, hm, p⟩ := h.cap x y
  exact ⟨m, hm.trans hd, p⟩

variable [Fintype I]

theorem relax_good_list {R lo hi H lo' hi' H' : ℕ} {T : Bool → Bool}
    {x y : V} {L : I → Prop} (h : P.GoodList R T lo hi H x y L)
    (hl : lo' ≤ lo) (hu : hi ≤ hi') (ho : H ≤ H') :
    P.GoodList R T lo' hi' H' x y L := by
  refine ⟨hl.trans h.lower, h.upper.trans hu, h.entries, ?_⟩
  intro z hz
  exact (h.overlap z hz).trans ho

theorem relax_listed {R lo hi H lo' hi' H' : ℕ} {T : Bool → Bool}
    (h : P.Listed R T lo hi H) (hl : lo' ≤ lo) (hu : hi ≤ hi') (ho : H ≤ H') :
    P.Listed R T lo' hi' H' := by
  intro x y e
  obtain ⟨L, hL⟩ := h x y e
  exact ⟨L, P.relax_good_list hL hl hu ho⟩

variable [Fintype V]

theorem relax_bounds {R b v r d b' v' r' d' : ℕ}
    (h : P.Bounds R b v r d) (hb : b ≤ b') (hv : v ≤ v')
    (hr : r ≤ r') (hd : d ≤ d') : P.Bounds R b' v' r' d' := by
  constructor
  · intro x
    exact (h.shortRow x).trans hb
  · intro x
    exact (h.deepRow x).trans hv
  · intro j
    exact (h.shortCol j).trans (Nat.mul_le_mul_right _ hb)
  · intro j
    exact (h.deepCol j).trans (Nat.mul_le_mul_right _ hv)
  · intro x
    exact (h.missRow x).trans hr
  · intro j
    exact (h.missCol j).trans (Nat.mul_le_mul_right _ hd)

end Piece

namespace Regions

variable {J I V W : Type*} (N : Regions J I V W)
variable [Fintype J] [Fintype I]

theorem relax_lists {M lo H lo' H' : ℕ} (h : N.Lists M lo H)
    (hl : lo' ≤ lo) (ho : H ≤ H') : N.Lists M lo' H' := by
  intro i a x y e
  obtain ⟨L, he⟩ := h i a x y e
  refine ⟨L, hl.trans he.lower, he.entries, ?_, ?_⟩
  · intro z hz
    exact (he.overlap z hz).trans ho
  · intro k c z hdiff
    exact (he.other k c z hdiff).trans ho

variable [Fintype V] [Fintype N.Node] [Nonempty I] [Nonempty J]

/-- Uniform parameter reduction. The constants are independent of the
    order, the height, the edge orientation and the replacement vertex. -/
theorem uniform_counts {q Q M A lo : ℕ}
    (hr : Room q (Fintype.card I) Q) (hM : 4 ≤ M) (hA : A ≤ Q)
    (hg : N.Geometry M A) (hf : N.FlexCover M)
    (hp : ∀ i a, (N.part i a).Bounds M (Q * q) Q Q Q)
    (hu : ∀ i a, tally (fun x => ∃ l, (N.part i a).Short 3 x l) *
      Fintype.card I ≤ 2 * Q * Fintype.card V)
    (hl : N.Lists M lo Q) (hlo : q ≤ 2 * Q * lo) :
    ScaledCounts N.graph (2 * M) (Fintype.card I) q Q 3 40 32 := by
  obtain ⟨s, hs, hlabels⟩ := hr.surviving_budget hlo
  refine N.scaled_counts (q := q) (Q := Q) (α := 3) (β := 40) (c := 4)
    (e := 3 * Q ^ 2) (s := s) hr.labels_positive hM hg hf hp hu hl
    (hr.square_scaled Q) hs hr.target_budget hr.q_positive hr.positive
    (by omega) hlabels (Nat.mul_le_mul_left 3 hA) hr.band_budget hr.sparse ?_
  have hh := hr.large
  omega

end Regions

/-! A common set of allowances for all heights. The scale a grows by
    the fixed multiplier K. It bounds short rows after multiplication
    by q, and its cube bounds the other exceptional counts. -/

structure Rates where
  seed : ℕ
  rows : ℕ
  c : ℕ
  K : ℕ
  seed_pos : 0 < seed
  c_pos : 0 < c
  seed_le : seed ≤ K
  rows_le : 4 * seed ≤ rows
  rate : 16 * c ≤ K
  large : 65536 ≤ K

def radius (n : ℕ) : ℕ := 4 * 2 ^ n

theorem radius_zero : radius 0 = 4 := by simp [radius]

theorem radius_succ (n : ℕ) : radius (n + 1) = 2 * radius n := by
  unfold radius
  rw [pow_succ]
  ring

theorem radius_four (n : ℕ) : 4 ≤ radius n := by
  have h : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  unfold radius
  omega

/-- Conditions needed at an individual induction step. -/
structure Window (r : Rates) (a Q : ℕ) : Prop where
  start : 3 ≤ a
  endScale : (r.K * a) ^ 3 ≤ Q

namespace Window

variable {r : Rates} {a Q q k : ℕ} (h : Window r a Q)

include h in
theorem scale : a ≤ r.K * a := by
  have hk := r.large
  exact le_left_factor (by omega)

include h in
theorem next_le : r.K * a ≤ Q := by
  have hp := h.start
  have hl := h.scale
  exact (le_power_of_positive (by omega : 1 ≤ r.K * a)
    (show 1 ≤ 3 by omega)).trans h.endScale

include h in
theorem cube_le : a ^ 3 ≤ Q := by
  exact (Nat.pow_le_pow_left h.scale 3).trans h.endScale

include h in
theorem cap : 2 * a ≤ r.K * a := by
  have hk := r.large
  exact Nat.mul_le_mul_right a (by omega)

include h in
theorem cube_growth : 16 * a ^ 3 ≤ (r.K * a) ^ 3 := by
  have hk := r.large
  have hl := le_power_of_positive (by omega : 1 ≤ r.K) (show 1 ≤ 3 by omega)
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (by omega)

include h in
theorem next_short (hr : Room q k Q) :
    Piece.nextShort (a * q) (a ^ 3) (r.c * (a * q)) (a ^ 3) ≤
      r.K * a * q := by
  have ha := h.start
  have hq := hr.q_positive
  have hp := Nat.mul_pos (show 0 < a by omega) hq
  have hc : a * q ≤ r.c * (a * q) := le_left_factor r.c_pos
  have hrate : 16 * (r.c * (a * q)) ≤ r.K * a * q := by
    calc
      _ = 16 * r.c * (a * q) := by ring
      _ ≤ r.K * (a * q) := Nat.mul_le_mul_right _ r.rate
      _ = _ := by ring
  have hv : a ^ 3 * a ^ 3 ≤ a * q := by
    have hs := hr.mass
    have hl : Q ^ 2 ≤ q := by omega
    calc
      _ ≤ Q * Q := Nat.mul_le_mul h.cube_le h.cube_le
      _ = Q ^ 2 := by ring
      _ ≤ q := hl
      _ ≤ _ := le_left_factor (by omega)
  unfold Piece.nextShort
  exact max_le (by omega) (by omega)

include h in
theorem next_small :
    Piece.nextDeep (a ^ 3) (a ^ 3) (a ^ 3) ≤ (r.K * a) ^ 3 ∧
    a ^ 3 + 2 ≤ (r.K * a) ^ 3 ∧
    2 * (1 + a ^ 3) ≤ (r.K * a) ^ 3 ∧
    Piece.nextOverlap (a ^ 3) (Piece.nextDeep (a ^ 3) (a ^ 3) (a ^ 3))
      (a ^ 3) ≤ (r.K * a) ^ 3 := by
  have ha := h.start
  have hpos := le_power_of_positive (by omega : 1 ≤ a) (show 1 ≤ 3 by omega)
  have hv := h.cube_growth
  have hd : Piece.nextDeep (a ^ 3) (a ^ 3) (a ^ 3) ≤ 6 * a ^ 3 := by
    unfold Piece.nextDeep
    exact max_le (by omega) (by omega)
  unfold Piece.nextOverlap
  omega

include h in
/-- A constant fraction of the child list suffices before detour
    pruning. This accounts for the integral quotient at both heights. -/
theorem retention (hr : Room q k Q) {hits : ℕ}
    (hh : q / a ≤ r.c * hits) :
    q / (r.K * a) + 2 * (a ^ 3 * (a ^ 3 + a ^ 3)) ≤ hits := by
  have ha := h.start
  have hle := h.scale.trans (h.next_le.trans hr.scale_le)
  have hq := div_lower_twice (by omega : 0 < a) hle
  have hc := r.c_pos
  have hpos : 0 < 2 * a * r.c := Nat.mul_pos (by omega) hc
  have hbig : q ≤ 2 * a * r.c * hits := by
    calc
      _ ≤ 2 * a * (q / a) := hq
      _ ≤ 2 * a * (r.c * hits) := Nat.mul_le_mul_left _ hh
      _ = _ := by ring
  have hfactor : 4 * a * r.c ≤ r.K * a := by
    have hrate := Nat.mul_le_mul_right a r.rate
    have he : 16 * r.c * a = 4 * (4 * a * r.c) := by ring
    omega
  have hfirst : 2 * (2 * a * r.c * (q / (r.K * a))) ≤ q := by
    calc
      _ = 4 * a * r.c * (q / (r.K * a)) := by ring
      _ ≤ r.K * a * (q / (r.K * a)) := Nat.mul_le_mul_right _ hfactor
      _ = q / (r.K * a) * (r.K * a) := Nat.mul_comm _ _
      _ ≤ q := Nat.div_mul_le_self _ _
  have hca : r.c * a ≤ Q := by
    have hk := r.rate
    exact (Nat.mul_le_mul_right a (show r.c ≤ r.K by omega)).trans h.next_le
  have hsecond : 2 * (2 * a * r.c * (2 * (a ^ 3 * (a ^ 3 + a ^ 3)))) ≤ q := by
    calc
      _ = 16 * ((r.c * a) * (a ^ 3 * a ^ 3)) := by ring
      _ ≤ 16 * (Q * (Q * Q)) := Nat.mul_le_mul_left 16
        (Nat.mul_le_mul hca (Nat.mul_le_mul h.cube_le h.cube_le))
      _ = 16 * Q ^ 3 := by ring
      _ ≤ q := by
        have hmass := hr.cube_mass
        omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [Nat.mul_add]
  omega

include h in
theorem next_length (hr : Room q k Q) :
    q ≤ 2 * Q * (q / (r.K * a)) := by
  have ha := h.start
  have hscale := h.scale
  have hp : 0 < r.K * a := by omega
  exact (div_lower_twice hp (h.next_le.trans hr.scale_le)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h.next_le))

end Window

/-! The clean-row and designated-row supply needed for future sampling.
    The designated row has a different initial requirement. At all
    subsequent heights the same strong requirement is preserved. -/

structure Supply {I : Type*} [Fintype I] (r : Rates) (n : ℕ) (o : I)
    (clean : I → I → Prop) (flex : I → Prop) : Prop where
  rows : ∀ i, Fintype.card I ≤ r.rows * tally (clean i)
  designated : Fintype.card I ≤
    (if n = 0 then 4 * r.seed else 64 * r.seed) * tally (clean o)
  flexible : (if n = 0 then 1 else 3) * Fintype.card I ≤
    (if n = 0 then r.seed else 4) * tally flex

namespace Supply

variable {I : Type*} [Fintype I] {r : Rates} {n : ℕ} {o : I}
variable {C C' : I → I → Prop} {F F' : I → Prop}

theorem enlarge (h : Supply r n o C F)
    (hc : ∀ i j, C i j → C' i j) (hf : ∀ j, F j → F' j) :
    Supply r n o C' F' := by
  constructor
  · intro i
    exact (h.rows i).trans (Nat.mul_le_mul_left _ (tally_mono (hc i)))
  · exact h.designated.trans (Nat.mul_le_mul_left _ (tally_mono (hc o)))
  · exact h.flexible.trans (Nat.mul_le_mul_left _ (tally_mono hf))

end Supply

namespace Piece

variable {I V W : Type*} (P : Piece I V W) [Fintype I]

def Supplied (r : Rates) (n : ℕ) (o : I) : Prop :=
  Supply r n o (P.Clean (radius n) Bool.not) (P.Flex (radius n) o)

/-- The induction invariant includes the actual graph order. The
    scalar graph order is unnecessary because projection is onto. -/
structure Stage [Fintype V] (q a n : ℕ) : Prop where
  geometry : P.Geometry (radius n) a Bool.not
  bounds : P.Bounds (radius n) (a * q) (a ^ 3) (a ^ 3) (a ^ 3)
  listed : P.Listed (radius n) Bool.not (q / a) q (a ^ 3)
  order : Fintype.card V ≤ q ^ (2 * n + 6)

/-- All the intermediate placement hypotheses refer to one array of
    permutations. The edge tests precede detour pruning. The two pool
    tests refer only to pairs of child transitions. -/
structure IntermediateTests (r : Rates) (q a n : ℕ) (σ : I → I ≃ I)
    (o : I) : Prop where
  position : P.PlacementTests σ (radius n) (r.c * (a * q)) (a ^ 3)
  edge : ∀ g x y, (P.rows σ g).graph.Adj x y → ∃ L : I → Prop,
    (P.rows σ g).GoodList (radius n) Bool.not (q / a) q (a ^ 3) x y L ∧
    SparseOn (P.rows σ) (radius n) (a ^ 3) g L ∧
    q / a ≤ r.c * tally (fun j => L j ∧
      Pass (P.rows σ) (radius n) Bool.not g x j)
  pools : Supply r (n + 1) o (DoubleClean (P.rows σ) (radius n))
    (fun j => o ≠ j ∧ OneFlexible (P.rows σ) (radius n) o j)

variable [Fintype V]

/-- The geometry and every local counting estimate propagate with
    the common allowances. No list hypothesis is needed here. -/
theorem uniform_build [f : Fintype P.Joined] {r : Rates} {q a n Q : ℕ}
    (hr : Room q (Fintype.card I) Q) (hw : Window r a Q)
    (h : P.Stage q a n) (σ : I → I ≃ I)
    (hp : P.PlacementTests σ (radius n) (r.c * (a * q)) (a ^ 3)) :
    (P.build σ).Geometry (2 * radius n) (r.K * a) Bool.not ∧
    (P.build σ).Bounds (2 * radius n) (r.K * a * q)
      ((r.K * a) ^ 3) ((r.K * a) ^ 3) ((r.K * a) ^ 3) ∧
    tally (fun x => ∃ j, (P.build σ).Short 3 x j) * Fintype.card I ≤
      2 * a ^ 3 * Fintype.card P.Joined := by
  have hR := radius_four n
  have he := hr.square_allowance hw.start
  obtain ⟨hb, hn⟩ := P.build_bounds hr.labels_positive hR (Or.inr rfl)
    h.geometry h.bounds σ hp he
  obtain ⟨hv, hm, hd, _⟩ := hw.next_small
  exact ⟨(P.build σ).relax_geometry
      (P.build_geometry (by omega) (Or.inr rfl) h.geometry σ hp.oriented) hw.cap,
    (P.build σ).relax_bounds hb (hw.next_short hr) hv hm hd, hn⟩

/-- Induction step for the clean and flexible pools. The lower bounds
    on the tested double-clean and one-flexible pairs can be checked
    without constructing the parent graph. -/
theorem build_supply {r : Rates} {q a n : ℕ} {σ : I → I ≃ I} {o : I}
    (h : P.Stage q a n) (hp : P.IntermediateTests r q a n σ o) :
    (P.build σ).Supplied r (n + 1) o := by
  unfold Supplied
  rw [radius_succ]
  have hg := P.row_geometry h.geometry σ
  refine hp.pools.enlarge ?_ ?_
  · intro i j hc
    exact clean_of_double (P.rows σ) (radius_four n) hg hc
  · rintro j ⟨hne, hf⟩
    exact flex_of_one (P.rows σ) hg hne hf

/-- One complete intermediate induction step, including retention,
    overlap, and the order bound. -/
theorem build_stage [f : Fintype P.Joined] {r : Rates} {q a n Q : ℕ}
    {σ : I → I ≃ I} {o : I}
    (hr : Room q (Fintype.card I) Q) (hw : Window r a Q)
    (hk : Fintype.card I ≤ q ^ 2)
    (h : P.Stage q a n) (hp : P.IntermediateTests r q a n σ o) :
    (P.build σ).Stage q (r.K * a) (n + 1) ∧
      (P.build σ).Supplied r (n + 1) o := by
  obtain ⟨hg, hb, _⟩ := P.uniform_build hr hw h σ hp.position
  have hR := radius_four n
  let C := P.rows σ
  have hgeo : ∀ i, (C i).Geometry (radius n) a Bool.not :=
    P.row_geometry h.geometry σ
  have hchild : ∀ i x, tally ((C i).Short (radius n - 1) x) ≤ a ^ 3 := by
    intro i x
    exact P.placed_row (σ i) h.bounds.deepRow x
  have hparent : ∀ x, tally ((combine C).Short (2 * radius n - 1) x) ≤
      nextDeep (a ^ 3) (a ^ 3) (a ^ 3) := by
    have hraw := P.build_bounds hr.labels_positive hR (Or.inr rfl)
      h.geometry h.bounds σ hp.position (hr.square_allowance hw.start)
    exact hraw.1.deepRow
  have hlisted : (combine C).Listed (2 * radius n) Bool.not
      (q / (r.K * a)) q
      (nextOverlap (a ^ 3) (nextDeep (a ^ 3) (a ^ 3) (a ^ 3)) (a ^ 3)) := by
    apply combine_listed C (old := q / a) (H := a ^ 3) (z := a ^ 3)
      hR (Or.inr rfl) hgeo hchild hparent
    intro g x y e
    obtain ⟨L, hL, hs, hkeep⟩ := hp.edge g x y e
    exact ⟨L, hL, hs, hw.retention hr hkeep⟩
  refine ⟨?_, P.build_supply h hp⟩
  constructor
  · rw [radius_succ]
    exact hg
  · rw [radius_succ]
    exact hb
  · rw [radius_succ]
    exact (combine C).relax_listed hlisted le_rfl le_rfl hw.next_small.2.2.2
  · calc
      Fintype.card P.Joined ≤ Fintype.card I * Fintype.card V := P.joined_card_upper
      _ ≤ q ^ 2 * q ^ (2 * n + 6) := Nat.mul_le_mul hk h.order
      _ = q ^ (2 * (n + 1) + 6) := by
        rw [← pow_add]
        congr 1
        omega

end Piece

/-! The initial finite tests. They are stated for the independent
    placements of the two layers, before the first quotient is formed.
    The incidence-graph lemmas above verify the same-layer part. -/

namespace Base

variable {F : Type*} [Field F] [Fintype F] {S : Set F}
variable {I : Type*} [Fintype I]

def FlexTrial (σ : I → Bool → I ≃ Label S) (o j : I) : Prop :=
  o ≠ j ∧ ∀ b, ∃ l, o ≠ l ∧ l ≠ j ∧
    (graph S).Adj (boundary (σ o) b o) (boundary (σ o) b l) ∧
    (graph S).Adj (boundary (σ l) (!b) o) (boundary (σ l) (!b) j)

structure FirstTests (r : Rates) (X : ℕ) (σ : I → Bool → I ≃ Label S)
    (o : I) : Prop where
  oriented : NoOppositeShortcuts σ
  incoming : ∀ i, tally ((scalarJoin σ).InShort 2 i) ≤ X * Fintype.card F / 8
  intersection : ∀ i x, tally (fun j => (joinProjection σ).localShort 2 i x j ∧
    (scalarJoin σ).InShort 2 i j) ≤ X
  bypass : ∀ i x, tally ((joinProjection σ).Bypass 2 i x) ≤ X * Fintype.card F / 8
  keep : ∀ g x y, (graph S).Adj x y →
    Fintype.card F / r.seed ≤ tally (initialList σ g x y)
  cross : ∀ g (y : Vertex S) i (w : Vertex S), i ≠ g ∨ w.1 ≠ y.1 →
    tally (fun j => j ∈ near (σ g) y ∧ j ∈ near (σ i) w) ≤ X
  last : ∀ g (y : Vertex S) i, tally (fun j => j ∈ near (σ g) y ∧
    (scalarJoin σ).InShort 2 i j) ≤ X
  actual : ∀ g (y : Vertex S) i w,
    (actualJoin σ).inc i w ≠ (actualJoin σ).inc g y →
    tally (fun j => j ∈ near (σ g) y ∧
      (actualJoin σ).actualBypass (scalarJoin σ) 2 i w j) ≤ X
  flex : Fintype.card I ≤ r.seed * tally (FlexTrial σ o)

/-- The first list estimate has a constant-factor length, before the
    larger induction allowance is used. This stronger bound supplies
    the initial clean pool. -/
theorem first_lists_of_tests {r : Rates} {X : ℕ}
    {σ : I → Bool → I ≃ Label S} {o : I} (hX : 1 ≤ X)
    (h : FirstTests r X σ o)
    (hv : ∀ a, tally ((joinProjection σ).parentShort 3 a) ≤ 4 * X) :
    (Piece.combine (fun i => piece (σ i))).Listed 4 Bool.not
      (Fintype.card F / r.seed) (Fintype.card F)
      (4 * X + 2 * (1 + ((1 + X) + (X + X)))) := by
  intro u v e
  change (actualJoin σ).graph.Adj u v at e
  obtain ⟨g, x, y, hx, hy, he⟩ := e
  subst u
  subst v
  exact ⟨initialList σ g x y, first_good_list σ he hX (h.keep g x y he)
    hv (h.cross g y) (h.last g y) (h.actual g y)⟩

/-- Scaling the first clean-row count. With at least two selected
    fibers, losing the possible loop costs at most a factor of two. -/
theorem seed_clean_arithmetic {q p k s t : ℕ} (hs : 0 < s) (hsq : s ≤ q)
    (hp : 2 ≤ p) (hk : k = p * q) (ht : (p - 1) * (q / s) ≤ t) :
    k ≤ 4 * s * t := by
  have hp' : p ≤ 2 * (p - 1) := by omega
  calc
    k = p * q := hk
    _ ≤ (2 * (p - 1)) * (2 * s * (q / s)) :=
      Nat.mul_le_mul hp' (div_lower_twice hs hsq)
    _ = 4 * s * ((p - 1) * (q / s)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht

/-- A field of order q with half its fibers selected has k between
    q squared divided by three and q squared. -/
theorem label_scale (σ : Bool → I ≃ Label S) (hq : 2 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2) :
    Fintype.card F * Fintype.card F ≤ 3 * Fintype.card I ∧
    Fintype.card I ≤ Fintype.card F ^ 2 ∧
    Fintype.card F ≤ Fintype.card I := by
  have he : Fintype.card I = Fintype.card ↥S * Fintype.card F :=
    (Fintype.card_congr (σ false)).trans (label_card S)
  have hlow : Fintype.card F ≤ 3 * Fintype.card ↥S := by omega
  have hhigh : Fintype.card ↥S ≤ Fintype.card F := by omega
  have hpos : 1 ≤ Fintype.card ↥S := by omega
  rw [he]
  refine ⟨?_, ?_, le_left_factor hpos⟩
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hlow
  · rw [pow_two]
    exact Nat.mul_le_mul_right _ hhigh

/-- An absolute order upper bound for the first piece. -/
theorem first_size (σ : I → Bool → I ≃ Label S)
    [Fintype (actualJoin σ).Node] (hq : 2 ≤ Fintype.card F)
    (hk : Fintype.card I ≤ Fintype.card F ^ 2) :
    Fintype.card (actualJoin σ).Node ≤ Fintype.card F ^ 6 := by
  let q := Fintype.card F
  have hsk : Fintype.card ↥S ≤ q :=
    Fintype.card_le_of_injective (fun a : ↥S => a.val) Subtype.val_injective
  have hq' : 2 ≤ q := hq
  have hsq : q ≤ q * q := le_right_factor (by omega)
  have hfour : 4 ≤ q ^ 2 := by
    have ht := Nat.mul_le_mul hq' hq'
    rw [pow_two]
    omega
  have hn : Fintype.card (Vertex S) ≤ q ^ 4 := by
    rw [vertex_card]
    change 2 * (q * q + Fintype.card ↥S) ≤ q ^ 4
    calc
      _ ≤ 4 * (q * q) := by omega
      _ ≤ q ^ 2 * (q * q) := Nat.mul_le_mul_right _ hfour
      _ = _ := by ring
  calc
    _ ≤ Fintype.card I * Fintype.card (Vertex S) := (actualJoin σ).node_card_le
    _ ≤ q ^ 2 * q ^ 4 := Nat.mul_le_mul hk hn
    _ = _ := by unfold q; ring

/-- Package the initial estimates on an arbitrary finite carrier before
    specializing to the quotient of the first assembly. -/
theorem stage_zero_of_bounds {U W : Type*} [Fintype U]
    (P : Piece I U W) {q X : ℕ}
    (hg : P.Geometry 4 X Bool.not)
    (hb : P.Bounds 4 (X * q) (X ^ 3) (X ^ 3) (X ^ 3))
    (hl : P.Listed 4 Bool.not (q / X) q (X ^ 3))
    (hn : Fintype.card U ≤ q ^ 6) : P.Stage q X 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [radius_zero]
    exact hg
  · rw [radius_zero]
    exact hb
  · rw [radius_zero]
    exact hl
  · simpa using hn

/-- Simultaneous initialization of the quantitative invariant and the
    sampling pools from finite first-assembly tests. -/
theorem first_stage {r : Rates} {X : ℕ} {σ : I → Bool → I ≃ Label S} {o : I}
    [f : Fintype (actualJoin σ).Node]
    (hX : r.K ≤ X) (hXq : X ≤ Fintype.card F)
    (hs : S.Nonempty) (hp : Fintype.card ↥S = Fintype.card F / 2)
    (h : FirstTests r X σ o) :
    letI : Fintype (Piece.actual (fun i => piece (σ i))).Node := f
    (Piece.combine (fun i => piece (σ i))).Stage (Fintype.card F) X 0 ∧
    (Piece.combine (fun i => piece (σ i))).Supplied r 0 o := by
  letI : Fintype (Piece.actual (fun i => piece (σ i))).Node := f
  let P := Piece.combine (fun i => piece (σ i))
  let q := Fintype.card F
  have hlarge := r.large
  have hX' : 65536 ≤ X := hlarge.trans hX
  have hq : 2 ≤ Fintype.card F := by omega
  have hq' : 2 ≤ q := hq
  have hp' : 2 ≤ Fintype.card ↥S := by omega
  obtain ⟨_, hk, hqk⟩ := label_scale (σ o) hq hp
  have hkpos : 0 < Fintype.card I := by omega
  have hraw := first_piece_bounds σ hs hkpos hq hp h.incoming h.intersection h.bypass
  have hb : baseB F ≤ 12 * q := by
    unfold baseB q
    omega
  have hproduct : 65536 * q ≤ X * q := Nat.mul_le_mul_right q hX'
  have hshort : max (2 * (1 + (baseB F + (X * q / 8 + X * q / 8))))
      (2 * (1 + 2 * baseB F + 432 * baseB F)) ≤ X * q := by
    exact max_le (by omega) (by omega)
  have hdeep : max (2 * (1 + (2 + X))) (2 * (1 + 2 + 432)) ≤ 4 * X :=
    max_le (by omega) (by omega)
  have hv : ∀ a, tally ((joinProjection σ).parentShort 3 a) ≤ 4 * X := by
    intro a
    exact (hraw.deepRow a).trans hdeep
  have hl := first_lists_of_tests (by omega) h hv
  have hcube : 65536 * X ≤ X ^ 3 := by
    have hsq := le_power_of_positive (by omega : 1 ≤ X) (show 1 ≤ 2 by omega)
    calc
      _ ≤ X ^ 2 * X := Nat.mul_le_mul_right X (hX'.trans hsq)
      _ = _ := by ring
  have hseed : r.seed ≤ X := r.seed_le.trans hX
  have hseedq := hseed.trans hXq
  have hclean : ∀ i, Fintype.card I ≤ 4 * r.seed * tally (P.Clean 4 Bool.not i) := by
    intro i
    have hc := first_clean_count σ hs h.oriented hl i
    have he : Fintype.card I = Fintype.card ↥S * Fintype.card F :=
      (Fintype.card_congr (σ o false)).trans (label_card S)
    exact seed_clean_arithmetic r.seed_pos hseedq hp' he hc
  constructor
  · refine stage_zero_of_bounds (q := q) (X := X) P ?_ ?_ ?_ ?_
    · exact P.relax_geometry (piece_join_geometry σ hs h.oriented) (by omega)
    · exact P.relax_bounds hraw hshort (hdeep.trans (by omega)) (by omega) (by omega)
    · exact P.relax_listed hl (div_antitone_denominator r.seed_pos hseed)
        le_rfl (by omega)
    · exact first_size σ hq hk
  · unfold Piece.Supplied
    rw [radius_zero]
    constructor
    · intro i
      exact (hclean i).trans (Nat.mul_le_mul_right _ r.rows_le)
    · simpa only [ite_true] using hclean o
    · have hsub : ∀ j, FlexTrial σ o j → P.Flex 4 o j := by
        rintro j ⟨hne, htrial⟩
        exact first_flexible σ hne htrial
      have hf := h.flex.trans (Nat.mul_le_mul_left r.seed (tally_mono hsub))
      simpa using hf

end Base

/-! The last placement uses different arrays in different copies. The
    following tests keep the pre-pruning retention fraction explicit. -/

namespace RegionIndex

variable {J I V W : Type*} (F : RegionIndex J I)
variable (P : Piece I V W) (σ : J → Bool → I → I ≃ I)
variable [Fintype J] [Fintype I]

structure ClosingTests (r : Rates) (q a n : ℕ) : Prop where
  position : ∀ i b, P.PlacementTests (σ i b) (radius n)
    (r.c * (a * q)) (a ^ 3)
  cover : F.TripleFlex P σ (radius n)
  edge : ∀ i b g x y, (P.rows (σ i b) g).graph.Adj x y → ∃ L : I → Prop,
    (P.rows (σ i b) g).GoodList (radius n) Bool.not (q / a) q (a ^ 3) x y L ∧
    Piece.SparseOn (P.rows (σ i b)) (radius n) (a ^ 3) g L ∧
    (F.grid P σ).OtherIntersections (2 * radius n) (a ^ 3) i b L ∧
    ((∀ c, x ≠ (P.rows (σ i b) g).port g c) →
      q / a ≤ r.c * tally (fun j => L j ∧
        Piece.Pass (P.rows (σ i b)) (radius n) Bool.not g x j)) ∧
    (∀ c, x = (P.rows (σ i b) g).port g c →
      q / a ≤ r.c * tally (fun j => L j ∧
        F.ExternalTest P σ (radius n) i b g c j))

/-- The numerical retention margin also works for the external tests,
    which in fact do not require detour pruning. -/
theorem closing_final_tests {r : Rates} {q a n Q : ℕ}
    (hr : Room q (Fintype.card I) Q) (hw : Window r a Q)
    (h : F.ClosingTests P σ r q a n) :
    F.FinalTests P σ (radius n) (q / a) (q / (r.K * a)) q
      (a ^ 3) (a ^ 3) (a ^ 3) := by
  intro i b g x y e
  obtain ⟨L, hL, hs, ho, hi, he⟩ := h.edge i b g x y e
  refine ⟨L, hL, hs, ho, ?_, ?_⟩
  · intro hx
    exact hw.retention hr (hi hx)
  · intro c hx
    have hh := hw.retention hr (he c hx)
    omega

variable [Fintype V] [f : Fintype P.Joined]

/-- The final placement tests imply the complete list and distance
    estimates with the universal allowances Q and Q times q. -/
theorem closing_controls {r : Rates} {q a n Q : ℕ}
    (hr : Room q (Fintype.card I) Q) (hw : Window r a Q)
    (h : P.Stage q a n) (ht : F.ClosingTests P σ r q a n) :
    (F.grid P σ).Geometry (2 * radius n) (2 * a) ∧
    (F.grid P σ).FlexCover (2 * radius n) ∧
    (∀ i b, ((F.grid P σ).part i b).Bounds (2 * radius n) (Q * q) Q Q Q) ∧
    (∀ i b, tally (fun x => ∃ j, ((F.grid P σ).part i b).Short 3 x j) *
      Fintype.card I ≤ 2 * Q * Fintype.card P.Joined) ∧
    (F.grid P σ).Lists (2 * radius n) (q / (r.K * a)) Q := by
  have he := hr.square_allowance hw.start
  obtain ⟨hg, hf, hb, hn, hl⟩ := F.grid_controls P σ hr.labels_positive
    (radius_four n) h.geometry h.bounds ht.position he ht.cover
    (F.closing_final_tests P σ hr hw ht)
  obtain ⟨hv, hm, hd, ho⟩ := hw.next_small
  have hshort := (hw.next_short hr).trans (Nat.mul_le_mul_right q hw.next_le)
  refine ⟨hg, hf, ?_, ?_, ?_⟩
  · intro i b
    exact ((F.grid P σ).part i b).relax_bounds (hb i b) hshort
      (hv.trans hw.endScale) (hm.trans hw.endScale) (hd.trans hw.endScale)
  · intro i b
    exact (hn i b).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hw.cube_le))
  · exact (F.grid P σ).relax_lists hl le_rfl (ho.trans hw.endScale)

variable [Fintype (F.grid P σ).Node] [Nonempty I] [Nonempty J]

/-- The quantitative conclusion of the complete deterministic graph
    construction, conditional only on the finite placement tests. -/
theorem closing_counts {r : Rates} {q a n Q : ℕ}
    (hr : Room q (Fintype.card I) Q) (hw : Window r a Q)
    (h : P.Stage q a n) (ht : F.ClosingTests P σ r q a n) :
    ScaledCounts (F.grid P σ).graph (2 * (2 * radius n))
      (Fintype.card I) q Q 3 40 32 := by
  obtain ⟨hg, hf, hb, hn, hl⟩ := F.closing_controls P σ hr hw h ht
  have hR := radius_four n
  exact (F.grid P σ).uniform_counts hr (by omega) (hw.cap.trans hw.next_le)
    hg hf hb hn hl (hw.next_length hr)

/-- The lower order bound follows already from the distinct ports of a
    single copy. The upper bound counts all representatives before the
    last two quotients. -/
theorem closing_order {q a n : ℕ} (hq : 2 ≤ q)
    (hk : Fintype.card I ≤ q ^ 2) (h : P.Stage q a n) :
    Fintype.card I ≤ Fintype.card (F.grid P σ).Node ∧
    Fintype.card (F.grid P σ).Node ≤ q ^ (6 * (n + 2)) := by
  obtain ⟨i⟩ := ‹Nonempty J›
  let N := F.grid P σ
  constructor
  · apply Fintype.card_le_of_injective
      (fun j => N.inc i false ((N.part i false).port j false))
    intro j l he
    exact ((N.part i false).ports (N.inc_injective i false he)).1
  · have hJ := (N.region_card_bounds i).2
    have hq2 : 1 ≤ q ^ 2 := by
      have h' := le_power_of_positive (by omega : 1 ≤ q) (show 1 ≤ 2 by omega)
      omega
    have hj : Fintype.card J ≤ q ^ 3 := by
      calc
        _ ≤ 2 * q ^ 2 := by omega
        _ ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq
        _ = _ := by ring
    have hh : Fintype.card P.Joined ≤ q ^ 2 * q ^ (2 * n + 6) :=
      P.joined_card_upper.trans (Nat.mul_le_mul hk h.order)
    calc
      _ ≤ Fintype.card J * (2 * Fintype.card P.Joined) := N.node_card_le
      _ ≤ q ^ 3 * (q * (q ^ 2 * q ^ (2 * n + 6))) :=
        Nat.mul_le_mul hj (Nat.mul_le_mul hq hh)
      _ = q ^ (2 * n + 12) := by
        rw [pow_add q (2 * n) 6, pow_add q (2 * n) 12]
        ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end RegionIndex

/-! Iterating the deterministic part of the construction. The two
    placement problems have finite carriers at each step. The quantified
    propositions below state the outstanding existence obligations. -/

namespace Construction

variable {I : Type} [Fintype I]

def scale (r : Rates) (X n : ℕ) : ℕ := r.K ^ n * X

theorem scale_zero (r : Rates) (X : ℕ) : scale r X 0 = X := by
  simp [scale]

theorem scale_succ (r : Rates) (X n : ℕ) :
    scale r X (n + 1) = r.K * scale r X n := by
  unfold scale
  rw [pow_succ]
  ring

/-- X is exponential in the requested height. Q is its sixth power.
    This gives room for every step, including the closing step. -/
theorem all_windows (r : Rates) (l : ℕ) {n : ℕ} (hn : n ≤ l) :
    Window r (scale r (r.K ^ (l + 2)) n) ((r.K ^ (l + 2)) ^ 6) := by
  let X := r.K ^ (l + 2)
  have hk := r.large
  have hk' : 1 ≤ r.K := by omega
  have hX : r.K ≤ X := le_power_of_positive hk' (by omega)
  have hpow : 1 ≤ r.K ^ n := Nat.one_le_pow n r.K (by omega)
  have hscale : X ≤ scale r X n := le_left_factor hpow
  constructor
  · change 3 ≤ scale r X n
    omega
  · change (r.K * scale r X n) ^ 3 ≤ X ^ 6
    have hp : r.K ^ (n + 1) ≤ X := Nat.pow_le_pow_right hk' (by omega)
    have hu : r.K * scale r X n ≤ X ^ 2 := by
      rw [← scale_succ, scale, pow_two]
      exact Nat.mul_le_mul_right X hp
    calc
      _ ≤ (X ^ 2) ^ 3 := Nat.pow_le_pow_left hu 3
      _ = _ := by ring

/-- The order interval X^120 through X^240 is deliberately wider
    than necessary. No assertion about the existence of placements is
    implicit in the interval. -/
theorem room_of_interval (r : Rates) {X q k : ℕ}
    (hX : r.K ≤ X) (hq : X ^ 120 ≤ q) (hk : q * q ≤ 3 * k) :
    Room q k (X ^ 6) := by
  have hlarge := r.large
  have hXpos : 1 ≤ X := by omega
  have hQ := le_power_of_positive hXpos (show 1 ≤ 6 by omega)
  refine ⟨by omega, ?_, hk⟩
  calc
    16384 * (X ^ 6) ^ 4 ≤ X ^ 6 * (X ^ 6) ^ 4 :=
      Nat.mul_le_mul_right _ (by omega)
    _ = X ^ 30 := by ring
    _ ≤ X ^ 120 := Nat.pow_le_pow_right hXpos (by omega)
    _ ≤ _ := hq

/-- An existential package allows the graph and scalar vertex types to
    change at each assembly. The label type stays fixed. -/
def HasStage (I : Type) [Fintype I] (r : Rates) (q X n : ℕ) : Prop :=
  ∃ (V W : Type) (f : Fintype V) (P : Piece I V W) (o : I),
    letI : Fintype V := f
    P.Stage q (scale r X n) n ∧ P.Supplied r n o

/-- The intermediate permutation existence problem. The hypotheses
    include the size, geometry, inherited lists and both sampling pools.
    Every tested count is on a particular finite placement. -/
def CanAdvance (I : Type) [Fintype I] (r : Rates) (q X l : ℕ) : Prop :=
  ∀ (V W : Type) [Fintype V] (P : Piece I V W) (n : ℕ) (o : I), n < l →
    P.Stage q (scale r X n) n → P.Supplied r n o →
    ∃ (σ : I → I ≃ I) (o' : I), P.IntermediateTests r q (scale r X n) n σ o'

/-- The last permutation and triple-schedule existence problem. -/
def CanClose (I : Type) [Fintype I] (r : Rates) (q X l : ℕ) : Prop :=
  ∀ (V W : Type) [Fintype V] (P : Piece I V W) (o : I),
    P.Stage q (scale r X l) l → P.Supplied r l o →
    ∃ σ : (I ⊕ Unit) → Bool → I → I ≃ I,
      (RegionIndex.addOne o).ClosingTests P σ r q (scale r X l) l

/-- Iterate the certified induction step through all intermediate
    heights. Each parent receives its actual finite quotient carrier. -/
theorem iterate {r : Rates} {q X Q l : ℕ}
    (hr : Room q (Fintype.card I) Q) (hk : Fintype.card I ≤ q ^ 2)
    (hw : ∀ n, n ≤ l → Window r (scale r X n) Q)
    (hstart : HasStage I r q X 0) (hnext : CanAdvance I r q X l) :
    HasStage I r q X l := by
  have hall : ∀ n, n ≤ l → HasStage I r q X n := by
    intro n
    induction n with
    | zero => exact fun _ => hstart
    | succ n ih =>
      intro hn
      obtain ⟨V, W, f, P, o, hs, hp⟩ := ih (by omega)
      letI : Fintype V := f
      obtain ⟨σ, o', ht⟩ := hnext V W P n o (by omega) hs hp
      letI : Fintype P.Joined := P.joinedFintype
      obtain ⟨hs', hp'⟩ := P.build_stage hr (hw n (by omega)) hk hs ht
      refine ⟨P.Joined, P.JoinedScalar, P.joinedFintype, P.build σ, o', ?_, hp'⟩
      rw [scale_succ]
      exact hs'
  exact hall l le_rfl

/-- The final product includes explicit size and distance parameters.
    Its equilibrium is a consequence of the already proved count
    comparison for every legal simultaneous edge swap. -/
def HasProduct (q k Q l : ℕ) : Prop :=
  ∃ (Y : Type) (f : Fintype Y) (G : SimpleGraph Y),
    k ≤ @Fintype.card Y f ∧ @Fintype.card Y f ≤ q ^ (6 * (l + 2)) ∧
    @ScaledCounts Y f G (2 * (2 * radius l)) k q Q 3 40 32

theorem close {r : Rates} {q X Q l : ℕ}
    (hr : Room q (Fintype.card I) Q) (hq : 2 ≤ q)
    (hk : Fintype.card I ≤ q ^ 2) (hw : Window r (scale r X l) Q)
    (hs : HasStage I r q X l) (hc : CanClose I r q X l) :
    HasProduct q (Fintype.card I) Q l := by
  obtain ⟨V, W, f, P, o, hstage, hp⟩ := hs
  letI : Fintype V := f
  letI : Nonempty I := ⟨o⟩
  letI : Nonempty (I ⊕ Unit) := ⟨Sum.inr ()⟩
  obtain ⟨σ, ht⟩ := hc V W P o hstage hp
  let F := RegionIndex.addOne o
  let N := F.grid P σ
  letI : Fintype P.Joined := P.joinedFintype
  letI : Fintype N.Node := N.nodeFintype
  have hcounts := F.closing_counts P σ hr hw hstage ht
  have horder := F.closing_order P σ hq hk hstage
  exact ⟨N.Node, inferInstance, N.graph, horder.1, horder.2, hcounts⟩

/-- All outstanding finite existence tests for one height and field.
    In particular this does not postulate an equilibrium or a diameter
    bound of either sign. -/
structure FieldTests (r : Rates) (l : ℕ) (F : Type) [Field F] [Fintype F]
    (S : Set F) : Prop where
  height : 1 ≤ l
  selected : Fintype.card ↥S = Fintype.card F / 2
  lower : (r.K ^ (l + 2)) ^ 120 ≤ Fintype.card F
  upper : Fintype.card F ≤ (r.K ^ (l + 2)) ^ 240
  first : ∃ (σ : Base.Label S → Bool → Base.Label S ≃ Base.Label S)
    (o : Base.Label S), Base.FirstTests r (r.K ^ (l + 2)) σ o
  advance : CanAdvance (Base.Label S) r (Fintype.card F) (r.K ^ (l + 2)) l
  last : CanClose (Base.Label S) r (Fintype.card F) (r.K ^ (l + 2)) l

/-- This theorem connects all stages of the graph construction to the
    original cost comparison without any asymptotic notation. -/
theorem product_of_field_tests {r : Rates} {l : ℕ} {F : Type}
    [Field F] [Fintype F] {S : Set F} (h : FieldTests r l F S) :
    HasProduct (Fintype.card F) (Fintype.card (Base.Label S))
      ((r.K ^ (l + 2)) ^ 6) l ∧ l ≤ Fintype.card (Base.Label S) := by
  let X := r.K ^ (l + 2)
  let Q := X ^ 6
  let q := Fintype.card F
  let k := Fintype.card (Base.Label S)
  have hklarge := r.large
  have hkpos : 1 ≤ r.K := by omega
  have hX : r.K ≤ X := le_power_of_positive hkpos (by omega)
  have hXpos : 1 ≤ X := by omega
  have hXq : X ≤ q :=
    (le_power_of_positive hXpos (show 1 ≤ 120 by omega)).trans h.lower
  have hq : 2 ≤ Fintype.card F := by
    change 2 ≤ q
    omega
  obtain ⟨σ, o, hf⟩ := h.first
  have hs : S.Nonempty := ⟨o.1.val, o.1.property⟩
  obtain ⟨hsq, hku, hqk⟩ := Base.label_scale (σ o) hq h.selected
  have hr : Room q k Q := room_of_interval r hX h.lower hsq
  have hstart : HasStage (Base.Label S) r q X 0 := by
    letI : Fintype (Base.actualJoin σ).Node := (Base.actualJoin σ).nodeFintype
    obtain ⟨hstage, hp⟩ := Base.first_stage hX hXq hs h.selected hf
    refine ⟨(Base.actualJoin σ).Node, (Base.scalarJoin σ).Node,
      (Base.actualJoin σ).nodeFintype,
      Piece.combine (fun i => Base.piece (σ i)), o, ?_, hp⟩
    rw [scale_zero]
    exact hstage
  have hw : ∀ n, n ≤ l → Window r (scale r X n) Q := by
    intro n hn
    exact all_windows r l hn
  have hfinal := iterate hr hku hw hstart h.advance
  have hprod := close hr hq hku (hw l le_rfl) hfinal h.last
  have hi : l + 2 + 1 ≤ X := pow_dominates_index (by omega) (l + 2)
  have hlow : l ≤ Fintype.card F := by
    change l ≤ q
    omega
  exact ⟨hprod, hlow.trans hqk⟩

end Construction

/-! The quantitative asymptotic comparison. The logarithm of the
    constructed order is at most a constant times the square of the
    height, while the forced distance doubles at each height. -/

namespace Rates

variable (r : Rates)

def logCoefficient : ℝ := 1440 * Real.log (r.K : ℝ) + 1

def exponent : ℝ := Real.log 2 / r.logCoefficient

theorem logCoefficient_one : 1 ≤ r.logCoefficient := by
  have hk := r.large
  have hk' : (1 : ℝ) ≤ (r.K : ℝ) := by
    exact_mod_cast (show 1 ≤ r.K by omega)
  have hlog := Real.log_nonneg hk'
  unfold logCoefficient
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) hlog)

theorem exponent_pos : 0 < r.exponent := by
  have hc := r.logCoefficient_one
  exact div_pos (Real.log_pos (by norm_num)) (zero_lt_one.trans_le hc)

/-- Convert the order estimate for the final graph to a single power
    of the fixed rate K. -/
theorem order_power {l q n : ℕ} (hq : q ≤ (r.K ^ (l + 2)) ^ 240)
    (hn : n ≤ q ^ (6 * (l + 2))) :
    n ≤ r.K ^ (1440 * (l + 2) ^ 2) := by
  calc
    n ≤ q ^ (6 * (l + 2)) := hn
    _ ≤ ((r.K ^ (l + 2)) ^ 240) ^ (6 * (l + 2)) :=
      Nat.pow_le_pow_left hq _
    _ = _ := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring

theorem sqrt_log_bound {l n : ℕ} (hn : 0 < n)
    (hu : n ≤ r.K ^ (1440 * (l + 2) ^ 2)) :
    Real.sqrt (Real.log (n : ℝ)) ≤ r.logCoefficient * ((l + 2 : ℕ) : ℝ) := by
  let t := l + 2
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc := r.logCoefficient_one
  have hc0 : 0 ≤ r.logCoefficient := zero_le_one.trans hc
  have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
  have hlog : Real.log (n : ℝ) ≤
      (1440 * Real.log (r.K : ℝ)) * (t : ℝ) ^ 2 := by
    have hu' : (n : ℝ) ≤ ((r.K ^ (1440 * t ^ 2) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hu
    have hl := Real.log_le_log hn' hu'
    rw [Nat.cast_pow, Real.log_pow] at hl
    push_cast at hl
    calc
      _ ≤ (1440 * (t : ℝ) ^ 2) * Real.log (r.K : ℝ) := hl
      _ = _ := by ring
  have hcoef : 1440 * Real.log (r.K : ℝ) ≤ r.logCoefficient ^ 2 := by
    calc
      _ ≤ r.logCoefficient := by
        unfold logCoefficient
        exact le_add_of_nonneg_right zero_le_one
      _ ≤ r.logCoefficient * r.logCoefficient := le_mul_of_one_le_right hc0 hc
      _ = _ := by ring
  have hs : Real.log (n : ℝ) ≤ (r.logCoefficient * (t : ℝ)) ^ 2 := by
    rw [mul_pow]
    exact hlog.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  have hroot := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (mul_nonneg hc0 ht)] at hroot
  exact hroot

/-- An explicit universal exponential lower bound follows from the
    finite order and height inequalities. -/
theorem diameter_growth {l q n : ℕ} (hn : 0 < n)
    (hq : q ≤ (r.K ^ (l + 2)) ^ 240) (hu : n ≤ q ^ (6 * (l + 2))) :
    Real.exp (r.exponent * Real.sqrt (Real.log (n : ℝ))) ≤
      ((2 * (2 * radius l) : ℕ) : ℝ) := by
  let t := l + 2
  have hs := r.sqrt_log_bound hn (r.order_power hq hu)
  have hc : 0 < r.logCoefficient := zero_lt_one.trans_le r.logCoefficient_one
  have hpow : 2 ^ t ≤ 2 * (2 * radius l) := by
    unfold t radius
    rw [pow_add]
    omega
  have hcast : ((2 ^ t : ℕ) : ℝ) ≤ ((2 * (2 * radius l) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hpow
  calc
    _ ≤ Real.exp (r.exponent * (r.logCoefficient * (t : ℝ))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs r.exponent_pos.le)
    _ = Real.exp ((t : ℝ) * Real.log 2) := by
      unfold exponent
      rw [← mul_assoc, div_mul_cancel₀ _ hc.ne', mul_comm]
    _ = ((2 ^ t : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.log_pow,
        Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) t)]
    _ ≤ _ := hcast

end Rates

namespace Construction

/-- Unbounded finite placement instances are the remaining construction
    obligation. This proposition contains no cost or equilibrium
    predicate and no conclusion about graph diameters. -/
def UnboundedTests (r : Rates) : Prop :=
  ∀ N : ℕ, ∃ (l : ℕ) (F : Type) (f : Field F) (g : Fintype F) (S : Set F),
    N ≤ l ∧ @FieldTests r l F f g S

/-- Conditional end-to-end reduction. An actual proof of the finite
    placement existence assertion is required before this yields a
    resolution of the diameter question. -/
theorem refute_of_finite_tests (r : Rates) (h : UnboundedTests r) :
    ¬PolylogDiameter := by
  apply refute_of_scaled_family r.exponent_pos
  intro N
  obtain ⟨l, F, f, g, S, hn, ht⟩ := h (max 1 N)
  letI : Field F := f
  letI : Fintype F := g
  obtain ⟨hp, hl⟩ := product_of_field_tests ht
  obtain ⟨Y, fy, G, hlow, hu, hc⟩ := hp
  have hmin : max 1 N ≤ @Fintype.card Y fy := hn.trans (hl.trans hlow)
  have hpos : 0 < @Fintype.card Y fy := by omega
  refine ⟨Y, fy, G, 2 * (2 * radius l), Fintype.card (Base.Label S),
    Fintype.card F, (r.K ^ (l + 2)) ^ 6, 3, 40, 32,
    (le_max_right 1 N).trans hmin, hc, ?_⟩
  exact r.diameter_growth hpos ht.upper hu

end Construction

end

end FE207



namespace FE207

open scoped Classical

noncomputable section

/-! Choice of the field and the selected fibers. The fairly broad
    interval in the quantitative reduction permits an elementary use
    of the infinitude of primes. No estimate on prime gaps is needed. -/

namespace Construction

theorem prime_window (r : Rates) (N : ℕ) :
    ∃ l p : ℕ, N ≤ l ∧ Nat.Prime p ∧
      (r.K ^ (l + 2)) ^ 120 ≤ p ∧ p ≤ (r.K ^ (l + 2)) ^ 240 := by
  let B : ℕ → ℕ := fun l => (r.K ^ (l + 2)) ^ 120
  have hlarge := r.large
  have hk : 2 ≤ r.K := by omega
  have hk' : 1 ≤ r.K := by omega
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (B N)
  have hmono : ∀ a b : ℕ, a ≤ b → B a ≤ B b := by
    intro a b hab
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hk' (Nat.add_le_add_right hab 2)) 120
  have hex : ∃ m : ℕ, p < B m := by
    refine ⟨p, ?_⟩
    have ht := pow_dominates_index hk (p + 2)
    have hpos : 1 ≤ r.K ^ (p + 2) := by omega
    have hbig := le_power_of_positive hpos (show 1 ≤ 120 by omega)
    unfold B
    omega
  let m := Nat.find hex
  have hcut : p < B m := Nat.find_spec hex
  have hNm : N < m := by
    by_contra hn
    exact (not_lt_of_ge ((hmono m N (by omega)).trans hp)) hcut
  have hprev : B (m - 1) ≤ p := by
    exact le_of_not_gt (Nat.find_min hex (show m - 1 < Nat.find hex by
      change m - 1 < m
      omega))
  refine ⟨m - 1, p, by omega, hprime, hprev, hcut.le.trans ?_⟩
  unfold B
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hk' (by omega)

/-- Select exactly the requested number of elements from a finite set. -/
theorem subset_of_size {α : Type*} {n : ℕ} (s : Finset α) :
    n ≤ s.card → ∃ t : Finset α, t ⊆ s ∧ t.card = n := by
  induction s using Finset.induction_on with
  | empty =>
    intro hn
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    rw [Finset.card_empty] at hn ⊢
    omega
  | @insert i s hi ih =>
    intro hn
    by_cases hs : n ≤ s.card
    · obtain ⟨t, ht, he⟩ := ih hs
      refine ⟨t, ?_, he⟩
      intro x hx
      exact Finset.mem_insert_of_mem (ht hx)
    · refine ⟨insert i s, fun _ h => h, ?_⟩
      rw [Finset.card_insert_of_notMem hi] at hn ⊢
      omega

theorem half_fibers (F : Type) [Fintype F] :
    ∃ S : Set F, Fintype.card ↥S = Fintype.card F / 2 := by
  have h : Fintype.card F / 2 ≤ (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨s, _, hs⟩ := subset_of_size (Finset.univ : Finset F) h
  let S : Set F := ↑s
  have transport {f g : Fintype ↥s}
      (hcard : @Fintype.card ↥s f = Fintype.card F / 2) :
      @Fintype.card ↥s g = Fintype.card F / 2 := by
    have he : f = g := Subsingleton.elim _ _
    subst g
    exact hcard
  exact ⟨S, transport ((Fintype.card_coe s).trans hs)⟩

/-- The three remaining placement assertions over a fixed field.
    The field choice, the size interval and the fiber count are handled
    independently of these assertions. -/
structure PlacementGoals (r : Rates) (l : ℕ) (F : Type) [Field F]
    [Fintype F] (S : Set F) : Prop where
  first : ∃ (σ : Base.Label S → Bool → Base.Label S ≃ Base.Label S)
    (o : Base.Label S), Base.FirstTests r (r.K ^ (l + 2)) σ o
  advance : CanAdvance (Base.Label S) r (Fintype.card F) (r.K ^ (l + 2)) l
  last : CanClose (Base.Label S) r (Fintype.card F) (r.K ^ (l + 2)) l

/-- Nonzero residues modulo a prime have multiplicative inverses.
    This uses the modular inverse and gcd identity from ZMod.Basic. -/
theorem residue_mul_inv {p : ℕ} [hp : Fact (Nat.Prime p)]
    (x : ZMod p) (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  have hc : Nat.Coprime x.val p := by
    apply Nat.Coprime.symm
    apply hp.out.coprime_iff_not_dvd.mpr
    intro hd
    apply hx
    rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
    exact hd
  rw [ZMod.mul_inv_eq_gcd]
  simp only [hc.gcd_eq_one, Nat.cast_one]

/-- Equip the prime residue ring with its field operations locally,
    without requiring the separate finite-field library module. -/
local instance residueField (p : ℕ) [hp : Fact (Nat.Prime p)] :
    Field (ZMod p) := by
  letI : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have hz : (0 : ZMod p)⁻¹ = 0 := by rw [ZMod.inv_zero]
  exact
    { (inferInstance : CommRing (ZMod p)), (inferInstance : Nontrivial (ZMod p)) with
      inv := fun x : ZMod p => x⁻¹
      inv_zero := hz
      mul_inv_cancel := fun x hx => residue_mul_inv x hx
      nnqsmul := fun q x => (q.num : ZMod p) * (q.den : ZMod p)⁻¹ * x
      qsmul := fun q x => (q.num : ZMod p) * (q.den : ZMod p)⁻¹ * x }

/-- It suffices to solve the finite placement problems uniformly for
    all sufficiently large heights in prime residue fields. -/
theorem unbounded_of_prime_placements (r : Rates) (L : ℕ)
    (h : ∀ (l p : ℕ) [Fact (Nat.Prime p)], L ≤ l → 1 ≤ l →
      (r.K ^ (l + 2)) ^ 120 ≤ p → p ≤ (r.K ^ (l + 2)) ^ 240 →
      ∀ S : Set (ZMod p), Fintype.card ↥S = Fintype.card (ZMod p) / 2 →
        PlacementGoals r l (ZMod p) S) : UnboundedTests r := by
  intro N
  obtain ⟨l, p, hl, hp, hlo, hhi⟩ := prime_window r (max (max N L) 1)
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨S, hs⟩ := half_fibers (ZMod p)
  have hn : N ≤ l := (le_max_left N L).trans ((le_max_left _ _).trans hl)
  have hL : L ≤ l := (le_max_right N L).trans ((le_max_left _ _).trans hl)
  have hl' : 1 ≤ l := (le_max_right _ _).trans hl
  have ht := h l p hL hl' hlo hhi S hs
  refine ⟨l, ZMod p, inferInstance, inferInstance, S, hn, hl', hs, ?_, ?_,
    ht.first, ht.advance, ht.last⟩
  · rw [ZMod.card]
    exact hlo
  · rw [ZMod.card]
    exact hhi

end Construction

/-! Finite sampling by counting reversible moves. All counts are over
    explicitly specified finite sets. The conditioning predicate may
    describe an arbitrary collection of previously revealed matches. -/

namespace Sampling

section Counting

variable {α β Ω : Type*} [Fintype α] [Fintype β] [Fintype Ω]

theorem tally_equiv (e : α ≃ β) (P : β → Prop) :
    tally (fun x => P (e x)) = tally P := by
  apply Nat.le_antisymm
  · exact tally_embed e e.injective (fun _ h => h)
  · apply tally_embed e.symm e.symm.injective
    intro x hx
    rw [e.apply_symm_apply]
    exact hx

theorem exists_of_tally_pos {P : α → Prop} (h : 0 < tally P) :
    ∃ x, P x := by
  rw [tally_counted] at h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  exact ⟨x, mem_counted.mp hx⟩

theorem tally_pos_of_exists {P : α → Prop} (h : ∃ x, P x) :
    0 < tally P := by
  obtain ⟨x, hx⟩ := h
  rw [tally_counted]
  exact Finset.card_pos.mpr ⟨x, mem_counted.mpr hx⟩

theorem sum_lower (P : Ω → Prop) (R : Ω → α → Prop) {n : ℕ}
    (h : ∀ w, P w → n ≤ tally (R w)) :
    tally P * n ≤ ∑ w : Ω, tally (R w) := by
  rw [← sum_test]
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : P w
  · rw [ite_eq_left hw]
    exact h w hw
  · rw [ite_eq_right hw]
    exact Nat.zero_le _

theorem sum_upper (P : Ω → Prop) (R : Ω → α → Prop) {n : ℕ}
    (hs : ∀ w i, R w i → P w) (h : ∀ w, P w → tally (R w) ≤ n) :
    (∑ w : Ω, tally (R w)) ≤ tally P * n := by
  rw [← sum_test]
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : P w
  · rw [ite_eq_left hw]
    exact h w hw
  · rw [ite_eq_right hw]
    exact le_of_eq (tally_zero_of_none (fun i hi => hw (hs w i hi)))

/-- Count moves in both directions. The same move index is used for
    the inverse, so there is no assumption of independent trials. -/
theorem reversible_count (f : α → Ω → Ω)
    (hf : ∀ i w, f i (f i w) = w) {P Q : Ω → Prop} {a b : ℕ}
    (hl : ∀ w, P w → a ≤ tally (fun i => Q (f i w)))
    (hu : ∀ w, Q w → tally (fun i => P (f i w)) ≤ b) :
    tally P * a ≤ tally Q * b := by
  let R : Ω → α → Prop := fun w i => P w ∧ Q (f i w)
  let S : Ω → α → Prop := fun w i => Q w ∧ P (f i w)
  calc
    _ ≤ ∑ w : Ω, tally (R w) := by
      apply sum_lower P R
      intro w hw
      exact (hl w hw).trans (tally_mono (fun _ hi => ⟨hw, hi⟩))
    _ = ∑ i : α, tally (fun w => R w i) := tally_comm R
    _ ≤ ∑ i : α, tally (fun w => S w i) := by
      apply Finset.sum_le_sum
      intro i _
      have hinj : Function.Injective (f i) := by
        intro x y h
        have he := congrArg (f i) h
        rw [hf, hf] at he
        exact he
      apply tally_embed (f i) hinj
      rintro w ⟨hw, hq⟩
      refine ⟨hq, ?_⟩
      rw [hf]
      exact hw
    _ = ∑ w : Ω, tally (S w) := (tally_comm S).symm
    _ ≤ _ := by
      apply sum_upper Q S (fun _ _ h => h.1)
      intro w hw
      exact (tally_mono (P := S w) (Q := fun i => P (f i w))
        (fun _ hi => hi.2)).trans (hu w hw)

/-- A finite union bound in a form that directly gives existence of
    a simultaneous successful outcome. -/
theorem simultaneous {P : Ω → Prop} (bad : α → Ω → Prop)
    (b : α → ℕ)
    (hb : ∀ i, tally (fun w => P w ∧ bad i w) ≤ b i)
    (hbudget : (∑ i : α, b i) < tally P) :
    ∃ w, P w ∧ ∀ i, ¬bad i w := by
  by_contra hn
  let R : Ω → α → Prop := fun w i => P w ∧ bad i w
  have hc : tally P * 1 ≤ ∑ w : Ω, tally (R w) := by
    apply sum_lower P R
    intro w hw
    apply tally_pos_of_exists
    by_contra he
    exact hn ⟨w, hw, fun i hi => he ⟨i, hw, hi⟩⟩
  rw [Nat.mul_one, tally_comm R] at hc
  have hu : (∑ i : α, tally (fun w => R w i)) ≤ ∑ i : α, b i := by
    apply Finset.sum_le_sum
    intro i _
    exact hb i
  exact (not_lt_of_ge (hc.trans hu)) hbudget

end Counting

section Exchanges

variable {I L : Type*}

/-- Exchange two positions of a bijection. The label type need not
    coincide with the position type. -/
def switchAt (i j : I) (σ : I ≃ L) : I ≃ L := (Equiv.swap i j).trans σ

theorem switch_left (i j : I) (σ : I ≃ L) : switchAt i j σ i = σ j := by
  change σ (Equiv.swap i j i) = σ j
  rw [Equiv.swap_apply_left]

theorem switch_right (i j : I) (σ : I ≃ L) : switchAt i j σ j = σ i := by
  change σ (Equiv.swap i j j) = σ i
  rw [Equiv.swap_apply_right]

theorem switch_other {i j k : I} (hi : k ≠ i) (hj : k ≠ j) (σ : I ≃ L) :
    switchAt i j σ k = σ k := by
  change σ (Equiv.swap i j k) = σ k
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem switch_twice (i j : I) (σ : I ≃ L) :
    switchAt i j (switchAt i j σ) = σ := by
  ext k
  by_cases hki : k = i
  · subst k
    rw [switch_left, switch_right]
  by_cases hkj : k = j
  · subst k
    rw [switch_right, switch_left]
  rw [switch_other hki hkj, switch_other hki hkj]

def Agrees (D : I → Prop) (σ τ : I ≃ L) : Prop :=
  ∀ i, D i → σ i = τ i

theorem agrees_switch {D : I → Prop} {σ τ : I ≃ L} {i j : I}
    (h : Agrees D σ τ) (hi : ¬D i) (hj : ¬D j) :
    Agrees D (switchAt i j σ) τ := by
  intro k hk
  have hki : k ≠ i := fun he => hi (he ▸ hk)
  have hkj : k ≠ j := fun he => hj (he ▸ hk)
  rw [switch_other hki hkj]
  exact h k hk

end Exchanges

/-- An unprescribed position accepts every regular label. Short labels
    require an outgoing position. Each prescribed position draws from
    its specified pool of regular labels. -/
structure Plan (I L : Type*) where
  free : I → Prop
  outgoing : I → Prop
  short : L → Prop
  pool : I → L → Prop
  outgoing_free : ∀ i, outgoing i → free i
  pool_regular : ∀ i b, ¬free i → pool i b → ¬short b

namespace Plan

variable {I L : Type*} (A : Plan I L)

def Allows (i : I) (b : L) : Prop :=
  (A.free i ∧ (A.short b → A.outgoing i)) ∨
    (¬A.free i ∧ A.pool i b)

def Fits (σ : I ≃ L) : Prop := ∀ i, A.Allows i (σ i)

theorem allows_free {i : I} {b : L} (hi : A.free i) (hb : ¬A.short b) :
    A.Allows i b := Or.inl ⟨hi, fun h => (hb h).elim⟩

theorem allows_outgoing {i : I} (hi : A.outgoing i) (b : L) :
    A.Allows i b := Or.inl ⟨A.outgoing_free i hi, fun _ => hi⟩

theorem allows_short {i : I} {b : L} (h : A.Allows i b) (hs : A.short b) :
    A.outgoing i := by
  rcases h with ⟨_, ho⟩ | ⟨hn, hp⟩
  · exact ho hs
  · exact (A.pool_regular i b hn hp hs).elim

theorem allows_prescribed {i : I} {b : L} (h : A.Allows i b)
    (hi : ¬A.free i) : A.pool i b := by
  rcases h with ⟨hf, _⟩ | ⟨_, hp⟩
  · exact (hi hf).elim
  · exact hp

theorem fits_switch {σ : I ≃ L} (h : A.Fits σ) {i j : I}
    (hi : A.Allows i (σ j)) (hj : A.Allows j (σ i)) :
    A.Fits (switchAt i j σ) := by
  intro k
  by_cases hki : k = i
  · subst k
    rw [switch_left]
    exact hi
  by_cases hkj : k = j
  · subst k
    rw [switch_right]
    exact hj
  rw [switch_other hki hkj]
  exact h k

/-- Every fitting permutation in the event may be modified at any two
    unexposed positions whenever the new assignments are legal. -/
structure Stable (D : I → Prop) (P : (I ≃ L) → Prop) : Prop where
  valid : ∀ σ, P σ → A.Fits σ
  closed : ∀ σ, P σ → ∀ i j, ¬D i → ¬D j →
    A.Allows i (σ j) → A.Allows j (σ i) → P (switchAt i j σ)

theorem stable_fits (D : I → Prop) (τ : I ≃ L) :
    A.Stable D (fun σ => A.Fits σ ∧ Agrees D σ τ) := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro σ ⟨hf, ha⟩ i j hi hj h₁ h₂
  exact ⟨A.fits_switch hf h₁ h₂, agrees_switch ha hi hj⟩

/-- Conditions observed at additional positions can be arbitrary
    label predicates. In particular they can specify hits or misses. -/
theorem stable_observe {D : I → Prop} {P : (I ≃ L) → Prop}
    (h : A.Stable D P) (E : I → Prop) (T : I → L → Prop) :
    A.Stable (fun i => D i ∨ E i)
      (fun σ => P σ ∧ ∀ i, E i → T i (σ i)) := by
  refine ⟨fun σ hp => h.valid σ hp.1, ?_⟩
  rintro σ ⟨hp, ht⟩ i j hi hj h₁ h₂
  refine ⟨h.closed σ hp i j (fun hd => hi (Or.inl hd))
    (fun hd => hj (Or.inl hd)) h₁ h₂, ?_⟩
  intro k hk
  have hki : k ≠ i := fun he => hi (Or.inr (he ▸ hk))
  have hkj : k ≠ j := fun he => hj (Or.inr (he ▸ hk))
  rw [switch_other hki hkj]
  exact ht k hk

/-- Other prescribed positions that could consume a label from i's
    pool. This definition also handles overlapping pools. -/
def crowd (i j : I) : Prop :=
  ¬A.free j ∧ ∃ b, A.pool i b ∧ A.pool j b

def ClearSlot (D : I → Prop) (σ : I ≃ L) (j : I) : Prop :=
  A.outgoing j ∧ ¬(D j ∨ A.short (σ j))

def PoolSlot (D : I → Prop) (σ : I ≃ L) (i j : I) : Prop :=
  A.pool i (σ j) ∧ ¬(D j ∨ A.crowd i j)

def Trade (D : I → Prop) (σ : I ≃ L) (i j : I) : Prop :=
  ¬D j ∧ A.free j ∧ ¬A.short (σ j) ∧
    A.Allows i (σ j) ∧ A.Allows j (σ i)

variable [Fintype I] [Fintype L]

/-- The slack is measured after charging every exposed position.
    Unused capacity in the pools and among outgoing positions is kept
    separately because the two legal-assignment rules differ. -/
structure Capacity (D : I → Prop) (s : ℕ) : Prop where
  outgoing : s + (tally D + tally A.short) ≤ tally A.outgoing
  pools : ∀ i, ¬A.free i →
    s + (tally D + tally (A.crowd i)) ≤ tally (A.pool i)

theorem capacity_mono {D E : I → Prop} {s t : ℕ}
    (h : A.Capacity E s) (hsub : ∀ i, D i → E i) (ht : t ≤ s) :
    A.Capacity D t := by
  have hd := tally_mono hsub
  constructor
  · exact (Nat.add_le_add ht (Nat.add_le_add hd le_rfl)).trans h.outgoing
  · intro i hi
    exact (Nat.add_le_add ht (Nat.add_le_add hd le_rfl)).trans (h.pools i hi)

theorem clear_slots {D : I → Prop} {s : ℕ} (h : A.Capacity D s)
    (σ : I ≃ L) : s ≤ tally (A.ClearSlot D σ) := by
  unfold ClearSlot
  apply tally_prune h.outgoing
  have hu := tally_or_le D (fun j => A.short (σ j))
  rw [tally_equiv σ A.short] at hu
  refine le_trans (tally_mono ?_) hu
  intro j hj
  exact hj.2

theorem pool_slots {D : I → Prop} {s : ℕ} (h : A.Capacity D s)
    (σ : I ≃ L) (i : I) (hi : ¬A.free i) :
    s ≤ tally (A.PoolSlot D σ i) := by
  unfold PoolSlot
  have hp : s + (tally D + tally (A.crowd i)) ≤
      tally (fun j => A.pool i (σ j)) := by
    rw [tally_equiv σ (A.pool i)]
    exact h.pools i hi
  apply tally_prune hp
  refine le_trans (tally_mono ?_) (tally_or_le D (A.crowd i))
  intro j hj
  exact hj.2

/-- Every unexposed position has many permissible exchange partners.
    Prescribed positions exchange with free holders of their pool's
    regular labels. Free positions can use regular outgoing holders. -/
theorem trades {D : I → Prop} {s : ℕ} (h : A.Capacity D s)
    {σ : I ≃ L} (hf : A.Fits σ) (i : I) :
    s ≤ tally (A.Trade D σ i) := by
  by_cases hi : A.free i
  · refine (A.clear_slots h σ).trans (tally_mono ?_)
    rintro j ⟨ho, hn⟩
    have hreg : ¬A.short (σ j) := fun hs => hn (Or.inr hs)
    exact ⟨fun hd => hn (Or.inl hd), A.outgoing_free j ho, hreg,
      A.allows_free hi hreg, A.allows_outgoing ho _⟩
  · refine (A.pool_slots h σ i hi).trans (tally_mono ?_)
    rintro j ⟨hp, hn⟩
    have hj : A.free j := by
      by_contra hnj
      exact hn (Or.inr ⟨hnj, σ j, hp, A.allows_prescribed (hf j) hnj⟩)
    have hreg := A.pool_regular i (σ i) hi (A.allows_prescribed (hf i) hi)
    exact ⟨fun hd => hn (Or.inl hd), hj, A.pool_regular i (σ j) hi hp,
      Or.inr ⟨hi, hp⟩, A.allows_free hj hreg⟩

/-! Nonemptiness of the admissible permutation space. First move every
    short label to an outgoing position. Then repair the prescribed
    positions using their pool slack. Neither step changes a pinned
    match. -/

theorem arrange_short {D : I → Prop} (h : A.Capacity D 1) (τ : I ≃ L)
    (hp : ∀ i, D i → A.Allows i (τ i)) :
    ∃ σ : I ≃ L, Agrees D σ τ ∧ ∀ i, A.short (σ i) → A.outgoing i := by
  have aux : ∀ t : Finset I, ∃ σ : I ≃ L, Agrees D σ τ ∧
      ∀ i ∈ t, A.short (σ i) → A.outgoing i := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨τ, fun _ _ => rfl, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i t hi ih =>
      obtain ⟨σ, ha, hs⟩ := ih
      by_cases hok : A.short (σ i) → A.outgoing i
      · refine ⟨σ, ha, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with he | ht
        · subst j
          exact hok
        · exact hs j ht
      have hd : ¬D i := by
        intro hdi
        apply hok
        rw [ha i hdi]
        exact A.allows_short (hp i hdi)
      obtain ⟨j, ho, hn⟩ := exists_of_tally_pos (A.clear_slots h σ)
      have hdj : ¬D j := fun hdj => hn (Or.inl hdj)
      have hreg : ¬A.short (σ j) := fun hsj => hn (Or.inr hsj)
      refine ⟨switchAt i j σ, agrees_switch ha hd hdj, ?_⟩
      intro k hk hsk
      by_cases hki : k = i
      · subst k
        rw [switch_left] at hsk
        exact (hreg hsk).elim
      by_cases hkj : k = j
      · subst k
        exact ho
      rw [switch_other hki hkj] at hsk
      exact hs k ((Finset.mem_insert.mp hk).resolve_left hki) hsk
  obtain ⟨σ, ha, hs⟩ := aux Finset.univ
  exact ⟨σ, ha, fun i => hs i (Finset.mem_univ _)⟩

theorem arrange {D : I → Prop} (h : A.Capacity D 1) (τ : I ≃ L)
    (hp : ∀ i, D i → A.Allows i (τ i)) :
    ∃ σ : I ≃ L, A.Fits σ ∧ Agrees D σ τ := by
  obtain ⟨σ₀, h₀, hs₀⟩ := A.arrange_short h τ hp
  have aux : ∀ t : Finset I, ∃ σ : I ≃ L, Agrees D σ τ ∧
      (∀ i, A.short (σ i) → A.outgoing i) ∧ ∀ i ∈ t, A.Allows i (σ i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨σ₀, h₀, hs₀, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i t hi ih =>
      obtain ⟨σ, ha, hs, ht⟩ := ih
      by_cases hok : A.Allows i (σ i)
      · refine ⟨σ, ha, hs, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with he | hj'
        · subst j
          exact hok
        · exact ht j hj'
      have hfi : ¬A.free i := fun hf => hok (Or.inl ⟨hf, hs i⟩)
      have hdi : ¬D i := by
        intro hd
        apply hok
        rw [ha i hd]
        exact hp i hd
      have hri : ¬A.short (σ i) := fun hsi => hfi (A.outgoing_free i (hs i hsi))
      obtain ⟨j, hpool, hn⟩ := exists_of_tally_pos (A.pool_slots h σ i hfi)
      have hdj : ¬D j := fun hd => hn (Or.inl hd)
      have hrj := A.pool_regular i (σ j) hfi hpool
      refine ⟨switchAt i j σ, agrees_switch ha hdi hdj, ?_, ?_⟩
      · intro k hsk
        by_cases hki : k = i
        · subst k
          rw [switch_left] at hsk
          exact (hrj hsk).elim
        by_cases hkj : k = j
        · subst k
          rw [switch_right] at hsk
          exact (hri hsk).elim
        rw [switch_other hki hkj] at hsk
        exact hs k hsk
      · intro k hk
        by_cases hki : k = i
        · subst k
          rw [switch_left]
          exact Or.inr ⟨hfi, hpool⟩
        have hkt := (Finset.mem_insert.mp hk).resolve_left hki
        by_cases hkj : k = j
        · subst k
          rw [switch_right]
          have hfj : A.free j := by
            by_contra hnj
            exact hn (Or.inr ⟨hnj, σ j, hpool, A.allows_prescribed (ht j hkt) hnj⟩)
          exact A.allows_free hfj hri
        rw [switch_other hki hkj]
        exact ht k hkt
  obtain ⟨σ, ha, _, hf⟩ := aux Finset.univ
  exact ⟨σ, fun i => hf i (Finset.mem_univ i), ha⟩

end Plan

/-! Conditional match estimates. The lower bound uses three reversible
    moves. The first supplies a regular label at the query position.
    The second prepares a label accepted by the current holder of the
    desired label. The third realizes the requested match. -/

def Available {I L : Type*} (D : I → Prop) (b : L) (σ : I ≃ L) : Prop :=
  ¬∃ i, D i ∧ σ i = b

namespace Plan

variable {I L : Type*} (A : Plan I L)

theorem stable_available {D : I → Prop} {P : (I ≃ L) → Prop}
    (h : A.Stable D P) (b : L) :
    A.Stable D (fun σ => P σ ∧ Available D b σ) := by
  refine ⟨fun σ hp => h.valid σ hp.1, ?_⟩
  rintro σ ⟨hp, hb⟩ i j hi hj h₁ h₂
  refine ⟨h.closed σ hp i j hi hj h₁ h₂, ?_⟩
  rintro ⟨k, hk, he⟩
  have hki : k ≠ i := fun e => hi (e ▸ hk)
  have hkj : k ≠ j := fun e => hj (e ▸ hk)
  rw [switch_other hki hkj] at he
  exact hb ⟨k, hk, he⟩

variable [Fintype I] [Fintype L] [Fintype (I ≃ L)]

/-- The conditional upper estimate is valid even at a prescribed
    position and for an arbitrary target label set. -/
theorem upper_match {D : I → Prop} {P : (I ≃ L) → Prop} {s : ℕ}
    (h : A.Stable D P) (hc : A.Capacity D s) {i : I} (hi : ¬D i)
    (T : L → Prop) :
    tally (fun σ => P σ ∧ T (σ i)) * s ≤ tally P * tally T := by
  apply reversible_count (switchAt i) (switch_twice i)
  · rintro σ ⟨hp, _⟩
    refine (A.trades hc (h.valid σ hp) i).trans (tally_mono ?_)
    rintro j ⟨hd, _, _, h₁, h₂⟩
    exact h.closed σ hp i j hi hd h₁ h₂
  · intro σ _
    apply tally_embed σ σ.injective
    rintro j ⟨_, ht⟩
    rw [switch_left] at ht
    exact ht

/-- A reversible move with at least s choices at every source has
    at most the full number of positions as its inverse multiplicity. -/
theorem switch_mass (i : I) {P Q : (I ≃ L) → Prop} {s : ℕ}
    (h : ∀ σ, P σ → s ≤ tally (fun j => Q (switchAt i j σ))) :
    tally P * s ≤ tally Q * Fintype.card I := by
  exact reversible_count (switchAt i) (switch_twice i) h
    (fun _ _ => tally_le_card _)

/-- Uniform conditional lower estimate for one eligible, unexposed
    label at a free position. All denominators are cleared. -/
theorem lower_match {D : I → Prop} {P : (I ≃ L) → Prop} {s : ℕ}
    (h : A.Stable D P) (hc : A.Capacity D s) {i : I} {b : L}
    (hi : ¬D i) (hfree : A.free i) (hb : A.Allows i b)
    (hav : ∀ σ, P σ → Available D b σ) :
    tally P * (s * s) ≤
      tally (fun σ => P σ ∧ σ i = b) * (Fintype.card I ^ 3) := by
  let U : (I ≃ L) → Prop := fun σ => P σ ∧ ¬A.short (σ i)
  let V : (I ≃ L) → Prop := fun σ => P σ ∧
    ∃ k, ¬D k ∧ σ k = b ∧ A.Allows k (σ i)
  let W : (I ≃ L) → Prop := fun σ => P σ ∧ σ i = b
  let n := Fintype.card I
  have h₁ : tally P * s ≤ tally U * n := by
    apply switch_mass i
    intro σ hp
    refine (A.trades hc (h.valid σ hp) i).trans (tally_mono ?_)
    rintro j ⟨hd, _, hreg, h₁, h₂⟩
    refine ⟨h.closed σ hp i j hi hd h₁ h₂, ?_⟩
    rw [switch_left]
    exact hreg
  have h₂ : tally U * s ≤ tally V * n := by
    apply switch_mass i
    rintro σ ⟨hp, hreg⟩
    let k := σ.symm b
    have hk : σ k = b := σ.apply_symm_apply b
    have hdk : ¬D k := fun hd => hav σ hp ⟨k, hd, hk⟩
    refine (A.trades hc (h.valid σ hp) k).trans (tally_mono ?_)
    rintro j ⟨hdj, hfj, hrj, hkj, _⟩
    have hnew := h.closed σ hp i j hi hdj
      (A.allows_free hfree hrj) (A.allows_free hfj hreg)
    refine ⟨hnew, ?_⟩
    by_cases hki : k = i
    · refine ⟨j, hdj, ?_, ?_⟩
      · rw [switch_right, ← hki]
        exact hk
      · rw [switch_left]
        exact h.valid σ hp j
    by_cases hkj' : k = j
    · subst j
      refine ⟨i, hi, ?_, ?_⟩
      · rw [switch_left]
        exact hk
      · rw [switch_left, hk]
        exact hb
    refine ⟨k, hdk, ?_, ?_⟩
    · rw [switch_other hki hkj']
      exact hk
    · rw [switch_left]
      exact hkj
  have h₃ : tally V * 1 ≤ tally W * n := by
    apply switch_mass i
    rintro σ ⟨hp, k, hdk, hk, hallow⟩
    apply tally_pos_of_exists
    refine ⟨k, ?_, ?_⟩
    · exact h.closed σ hp i k hi hdk (by rw [hk]; exact hb) hallow
    · rw [switch_left, hk]
  rw [Nat.mul_one] at h₃
  change tally P * (s * s) ≤ tally W * n ^ 3
  calc
    _ = tally P * s * s := by ring
    _ ≤ tally U * n * s := Nat.mul_le_mul_right s h₁
    _ = tally U * s * n := by ring
    _ ≤ tally V * n * n := Nat.mul_le_mul_right n h₂
    _ ≤ tally W * n * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n h₃)
    _ = _ := by ring

/-- Aggregate the lower bound over all available target labels. The
    target set may have lost labels to the previous observations, and
    the surviving labels may depend on the permutation. -/
theorem lower_set {D : I → Prop} {P : (I ≃ L) → Prop} {s m : ℕ}
    (h : A.Stable D P) (hc : A.Capacity D s) {i : I}
    (hi : ¬D i) (hfree : A.free i) (T : L → Prop)
    (hb : ∀ b, T b → A.Allows i b)
    (hav : ∀ σ, P σ → m ≤ tally (fun b => T b ∧ Available D b σ)) :
    tally P * (m * (s * s)) ≤
      tally (fun σ => P σ ∧ T (σ i)) * (Fintype.card I ^ 3) := by
  let U : L → (I ≃ L) → Prop := fun b σ => T b ∧ P σ ∧ Available D b σ
  let V : L → (I ≃ L) → Prop := fun b σ => P σ ∧ T b ∧ σ i = b
  have hu : tally P * m ≤ ∑ b : L, tally (U b) := by
    rw [tally_comm U]
    apply sum_lower P (fun σ b => U b σ)
    intro σ hp
    refine (hav σ hp).trans (tally_mono ?_)
    rintro b ⟨ht, ha⟩
    exact ⟨ht, hp, ha⟩
  have hv : (∑ b : L, tally (V b)) ≤ tally (fun σ => P σ ∧ T (σ i)) := by
    rw [tally_comm V]
    have hu' : (∑ σ : I ≃ L, tally (fun b => V b σ)) ≤
        tally (fun σ => P σ ∧ T (σ i)) * 1 := by
      apply sum_upper (fun σ => P σ ∧ T (σ i)) (fun σ b => V b σ)
      · rintro σ b ⟨hp, ht, he⟩
        exact ⟨hp, he.symm ▸ ht⟩
      · intro σ _
        apply tally_le_one
        rintro b c ⟨_, _, hb'⟩ ⟨_, _, hc'⟩
        exact hb'.symm.trans hc'
    simpa only [Nat.mul_one] using hu'
  have hpoint : ∀ b : L, tally (U b) * (s * s) ≤
      tally (V b) * (Fintype.card I ^ 3) := by
    intro b
    by_cases ht : T b
    · have hst := A.stable_available h b
      have hm := A.lower_match hst hc hi hfree (hb b ht) (fun _ hp => hp.2)
      refine le_trans (Nat.mul_le_mul_right _ (tally_mono ?_))
        (hm.trans (Nat.mul_le_mul_right _ (tally_mono ?_)))
      · intro σ hp
        exact hp.2
      · rintro σ ⟨hp, he⟩
        exact ⟨hp.1, ht, he⟩
    · have hz : tally (U b) = 0 := tally_zero_of_none (fun _ hp => ht hp.1)
      rw [hz, Nat.zero_mul]
      exact Nat.zero_le _
  calc
    _ = tally P * m * (s * s) := by ring
    _ ≤ (∑ b : L, tally (U b)) * (s * s) := Nat.mul_le_mul_right _ hu
    _ = ∑ b : L, tally (U b) * (s * s) := Finset.sum_mul _ _ _
    _ ≤ ∑ b : L, tally (V b) * (Fintype.card I ^ 3) := by
      exact Finset.sum_le_sum (fun b _ => hpoint b)
    _ = (∑ b : L, tally (V b)) * (Fintype.card I ^ 3) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hv

end Plan

/-! Exponential counting bounds. The history used in these estimates
    is the event that a specified subset of the tests have succeeded.
    A product expansion therefore needs only intersections of positive
    observations. Applying the same argument to failures gives a lower
    tail estimate. -/

section ExponentialCounts

variable {I Ω : Type*} [Fintype Ω]

def prior (P : Ω → Prop) (H : I → Ω → Prop) (t : Finset I) (w : Ω) : Prop :=
  P w ∧ ∀ i ∈ t, H i w

def hits (H : I → Ω → Prop) (t : Finset I) (w : Ω) : ℕ :=
  (t.filter (fun i => H i w)).card

def moment (P : Ω → Prop) (H : I → Ω → Prop) (t : Finset I) : ℝ :=
  ∑ w : Ω, if P w then (2 : ℝ) ^ hits H t w else 0

theorem prior_empty (P : Ω → Prop) (H : I → Ω → Prop) :
    prior P H ∅ = P := by
  funext w
  simp [prior]

theorem prior_insert (P : Ω → Prop) (H : I → Ω → Prop) (i : I) (t : Finset I) :
    prior P H (insert i t) = prior (fun w => P w ∧ H i w) H t := by
  funext w
  simp [prior, and_assoc]

theorem hits_insert_yes (H : I → Ω → Prop) {i : I} {t : Finset I}
    (hi : i ∉ t) {w : Ω} (hw : H i w) :
    hits H (insert i t) w = hits H t w + 1 := by
  have hn : i ∉ t.filter (fun j => H j w) := by
    intro h
    exact hi (Finset.mem_filter.mp h).1
  simp [hits, Finset.filter_insert, hw, hn]

theorem hits_insert_no (H : I → Ω → Prop) {i : I} {t : Finset I}
    {w : Ω} (hw : ¬H i w) : hits H (insert i t) w = hits H t w := by
  simp [hits, Finset.filter_insert, hw]

theorem hits_complement (H : I → Ω → Prop) (t : Finset I) (w : Ω) :
    hits H t w + hits (fun i v => ¬H i v) t w = t.card := by
  induction t using Finset.induction_on with
  | empty => simp [hits]
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    by_cases h : H i w
    · rw [hits_insert_yes H hi h,
        hits_insert_no (fun i v => ¬H i v) (not_not.mpr h)]
      omega
    · rw [hits_insert_no H h, hits_insert_yes (fun i v => ¬H i v) hi h]
      omega

theorem real_test_sum (P : Ω → Prop) (c : ℝ) :
    (tally P : ℝ) * c = ∑ w : Ω, if P w then c else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const]
  simp [tally]

theorem tally_split (P Q : Ω → Prop) :
    tally (fun w => P w ∧ Q w) + tally (fun w => P w ∧ ¬Q w) = tally P := by
  rw [tally_as_sum, tally_as_sum, tally_as_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hp : P w <;> by_cases hq : Q w <;> simp [hp, hq]

theorem moment_empty (P : Ω → Prop) (H : I → Ω → Prop) :
    moment P H ∅ = (tally P : ℝ) := by
  simpa [moment, hits] using (real_test_sum P 1).symm

/-- Adding a test doubles precisely the weights of outcomes passing it. -/
theorem moment_insert (P : Ω → Prop) (H : I → Ω → Prop) {i : I} {t : Finset I}
    (hi : i ∉ t) :
    moment P H (insert i t) = moment P H t + moment (fun w => P w ∧ H i w) H t := by
  unfold moment
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hp : P w
  · by_cases hh : H i w
    · rw [hits_insert_yes H hi hh]
      simp [hp, hh, pow_succ, mul_two]
    · rw [hits_insert_no H hh]
      simp [hp, hh]
  · simp [hp]

/-- A bound on the increment in total weight on every intersection
    of earlier positive tests. This is an absolute cardinality
    inequality and remains meaningful for an empty history event. -/
def Steps (P : Ω → Prop) (H : I → Ω → Prop) (s : Finset I)
    (c : ℝ) (g : I → ℝ) : Prop :=
  ∀ i ∈ s, ∀ t ⊆ s, i ∉ t →
    (tally (prior P H t) : ℝ) +
      (tally (fun w => prior P H t w ∧ H i w) : ℝ) ≤
        (tally (prior P H t) : ℝ) * (c * Real.exp (g i))

theorem moment_bound (P : Ω → Prop) (H : I → Ω → Prop) (s : Finset I)
    {c : ℝ} (hc : 0 ≤ c) (g : I → ℝ) (h : Steps P H s c g) :
    moment P H s ≤ (tally P : ℝ) * (c ^ s.card * Real.exp (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp [moment_empty]
  | @insert a s ha ih =>
    have hrest : Steps P H s c g := by
      intro i hi t ht hn
      exact h i (Finset.mem_insert_of_mem hi) t
        (fun _ hj => Finset.mem_insert_of_mem (ht hj)) hn
    have hnext : Steps (fun w => P w ∧ H a w) H s c g := by
      intro i hi t ht hn
      have hia : i ≠ a := fun he => ha (he ▸ hi)
      have hsub : insert a t ⊆ insert a s := by
        intro j hj
        rcases Finset.mem_insert.mp hj with he | hj'
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert_of_mem (ht hj')
      have hn' : i ∉ insert a t := by
        intro hj
        exact hn ((Finset.mem_insert.mp hj).resolve_left hia)
      have hx := h i (Finset.mem_insert_of_mem hi) (insert a t) hsub hn'
      rw [prior_insert] at hx
      exact hx
    have hfirst := h a (Finset.mem_insert_self _ _) ∅
      (Finset.empty_subset _) (Finset.notMem_empty a)
    rw [prior_empty] at hfirst
    have h₁ := ih P hrest
    have h₂ := ih (fun w => P w ∧ H a w) hnext
    have hnon : 0 ≤ c ^ s.card * Real.exp (∑ i ∈ s, g i) :=
      mul_nonneg (pow_nonneg hc _) (Real.exp_pos _).le
    rw [moment_insert P H ha, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha, pow_succ, Real.exp_add]
    calc
      _ ≤ (tally P : ℝ) * (c ^ s.card * Real.exp (∑ i ∈ s, g i)) +
          (tally (fun w => P w ∧ H a w) : ℝ) *
            (c ^ s.card * Real.exp (∑ i ∈ s, g i)) := add_le_add h₁ h₂
      _ = ((tally P : ℝ) + (tally (fun w => P w ∧ H a w) : ℝ)) *
          (c ^ s.card * Real.exp (∑ i ∈ s, g i)) := by ring
      _ ≤ ((tally P : ℝ) * (c * Real.exp (g a))) *
          (c ^ s.card * Real.exp (∑ i ∈ s, g i)) :=
        mul_le_mul_of_nonneg_right hfirst hnon
      _ = _ := by ring

/-- Exponential upper tail for tests with arbitrary conditional upper
    bounds p i. It is sufficient to condition on positive observations. -/
theorem upper_tail (P : Ω → Prop) (H : I → Ω → Prop) (s : Finset I)
    (p : I → ℝ) (m : ℕ)
    (h : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t →
      (tally (fun w => prior P H t w ∧ H i w) : ℝ) ≤
        (tally (prior P H t) : ℝ) * p i) :
    (tally (fun w => P w ∧ m ≤ hits H s w) : ℝ) ≤
      (tally P : ℝ) * Real.exp ((∑ i ∈ s, p i) - (m : ℝ) * Real.log 2) := by
  have hstep : Steps P H s 1 p := by
    intro i hi t ht hn
    have hh := h i hi t ht hn
    have he : 1 + p i ≤ (1 : ℝ) * Real.exp (p i) := by
      rw [one_mul, add_comm]
      exact Real.add_one_le_exp _
    calc
      _ ≤ (tally (prior P H t) : ℝ) + (tally (prior P H t) : ℝ) * p i :=
        add_le_add le_rfl hh
      _ = (tally (prior P H t) : ℝ) * (1 + p i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  have hm := moment_bound P H s (by norm_num : (0 : ℝ) ≤ 1) p hstep
  rw [one_pow, one_mul] at hm
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _),
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  refine le_trans ?_ hm
  rw [real_test_sum]
  unfold moment
  apply Finset.sum_le_sum
  intro w _
  by_cases hp : P w
  · rw [ite_eq_left hp]
    by_cases hh : m ≤ hits H s w
    · rw [ite_eq_left (And.intro hp hh)]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hh
    · have hn : ¬(P w ∧ m ≤ hits H s w) := fun he => hh he.2
      rw [ite_eq_right hn]
      exact (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  · simp [hp]

/-- The lower tail requires only histories of failures. With a fixed
    positive lower hit probability the exponent is negative for a
    sufficiently small positive fraction of successes. -/
theorem lower_tail (P : Ω → Prop) (H : I → Ω → Prop) (s : Finset I)
    (p : I → ℝ) (m : ℕ)
    (h : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t →
      (tally (prior P (fun j w => ¬H j w) t) : ℝ) * p i ≤
        (tally (fun w => prior P (fun j w => ¬H j w) t w ∧ H i w) : ℝ)) :
    (tally (fun w => P w ∧ hits H s w ≤ m) : ℝ) ≤
      (tally P : ℝ) * Real.exp ((∑ i ∈ s, -(p i / 2)) + (m : ℝ) * Real.log 2) := by
  let F : I → Ω → Prop := fun j w => ¬H j w
  let g : I → ℝ := fun i => -(p i / 2)
  have hstep : Steps P F s 2 g := by
    intro i hi t ht hn
    let B := prior P F t
    have hb : (tally B : ℝ) * p i ≤ (tally (fun w => B w ∧ H i w) : ℝ) :=
      h i hi t ht hn
    have he : (tally (fun w => B w ∧ H i w) : ℝ) +
        (tally (fun w => B w ∧ F i w) : ℝ) = (tally B : ℝ) := by
      exact_mod_cast tally_split B (H i)
    have hexp : 2 - p i ≤ 2 * Real.exp (g i) := by
      have hx := Real.add_one_le_exp (g i)
      calc
        _ = 2 * (g i + 1) := by unfold g; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hx (by norm_num)
    change (tally B : ℝ) + (tally (fun w => B w ∧ F i w) : ℝ) ≤
      (tally B : ℝ) * (2 * Real.exp (g i))
    calc
      _ = (tally B : ℝ) * 2 - (tally (fun w => B w ∧ H i w) : ℝ) := by
        rw [← he]
        ring
      _ ≤ (tally B : ℝ) * 2 - (tally B : ℝ) * p i :=
        sub_le_sub_left hb _
      _ = (tally B : ℝ) * (2 - p i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
  have hu := moment_bound P F s (by norm_num : (0 : ℝ) ≤ 2) g hstep
  have hpos : 0 < (2 : ℝ) ^ s.card := pow_pos (by norm_num) _
  have hmark : (tally (fun w => P w ∧ hits H s w ≤ m) : ℝ) *
      (2 : ℝ) ^ s.card ≤ moment P F s * (2 : ℝ) ^ m := by
    rw [real_test_sum]
    unfold moment
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro w _
    by_cases hp : P w
    · rw [ite_eq_left hp]
      by_cases hh : hits H s w ≤ m
      · rw [ite_eq_left (And.intro hp hh), ← pow_add]
        have he : hits H s w + hits F s w = s.card := hits_complement H s w
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      · have hn : ¬(P w ∧ hits H s w ≤ m) := fun he => hh he.2
        rw [ite_eq_right hn]
        exact mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
    · simp [hp]
  have hmul := hmark.trans (mul_le_mul_of_nonneg_right hu
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m))
  have hfinal : (tally (fun w => P w ∧ hits H s w ≤ m) : ℝ) * (2 : ℝ) ^ s.card ≤
      ((tally P : ℝ) * Real.exp ((∑ i ∈ s, g i) + (m : ℝ) * Real.log 2)) *
        (2 : ℝ) ^ s.card := by
    refine hmul.trans (le_of_eq ?_)
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  exact le_of_mul_le_mul_right hfinal hpos

end ExponentialCounts

/-! Applying the counting estimates to actual observations of a random
    allowed bijection. The total event is a finite set of permutations,
    and its cardinality is the denominator of every bound. -/

namespace Plan

variable {I L : Type*} (A : Plan I L)
variable [Fintype I] [Fintype L] [Fintype (I ≃ L)]

def query (T : I → L → Prop) (i : I) (σ : I ≃ L) : Prop := T i (σ i)

/-- Uniform upper tail for a family of position tests, with a
    potentially different target label set at each position. -/
theorem query_upper {D : I → Prop} {P : (I ≃ L) → Prop} {s : ℕ}
    (h : A.Stable D P) (t : Finset I)
    (hc : A.Capacity (fun i => D i ∨ i ∈ t) s) (hs : 0 < s)
    (hd : ∀ i ∈ t, ¬D i) (T : I → L → Prop) (m : ℕ) :
    (tally (fun σ => P σ ∧ m ≤ hits (query T) t σ) : ℝ) ≤
      (tally P : ℝ) * Real.exp
        ((∑ i ∈ t, (tally (T i) : ℝ) / (s : ℝ)) - (m : ℝ) * Real.log 2) := by
  apply upper_tail P (query T) t (fun i => (tally (T i) : ℝ) / (s : ℝ)) m
  intro i hi u hu hn
  let E : I → Prop := fun j => D j ∨ j ∈ u
  have hst : A.Stable E (prior P (query T) u) :=
    A.stable_observe h (fun j => j ∈ u) T
  have hcap : A.Capacity E s := by
    apply A.capacity_mono hc _ le_rfl
    intro j hj
    exact hj.elim Or.inl (fun hju => Or.inr (hu hju))
  have hne : ¬E i := fun h' => h'.elim (hd i hi) hn
  have hbound := A.upper_match hst hcap hne (T i)
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hs)]
  exact_mod_cast hbound

/-- On a history of misses of one fixed target set, every available
    target label stays available. No loss proportional to the number
    of earlier misses is needed in this lower estimate. -/
theorem available_after_misses {D : I → Prop} {P : (I ≃ L) → Prop}
    {T : L → Prop} {m : ℕ}
    (hm : m + tally D ≤ tally T) (u : Finset I) (σ : I ≃ L)
    (hp : prior P (fun i τ => ¬T (τ i)) u σ) :
    m ≤ tally (fun b => T b ∧ Available (fun i => D i ∨ i ∈ u) b σ) := by
  unfold Available
  apply tally_prune hm
  apply tally_image_le (Q := D) σ
  rintro b ⟨hb, i, hi, he⟩
  refine ⟨i, he, ?_⟩
  rcases hi with hd | hu
  · exact hd
  · exact (hp.2 i hu (he.symm ▸ hb)).elim

/-- A fixed set of eligible labels hits a sufficiently large set of
    free positions with an exponential lower-tail estimate. All
    previous observations in this application are failures. -/
theorem query_lower {D : I → Prop} {P : (I ≃ L) → Prop} {s n : ℕ}
    (h : A.Stable D P) (t : Finset I)
    (hc : A.Capacity (fun i => D i ∨ i ∈ t) s)
    (hk : 0 < Fintype.card I)
    (hd : ∀ i ∈ t, ¬D i) (hf : ∀ i ∈ t, A.free i)
    (T : L → Prop) (hn : n + tally D ≤ tally T)
    (ha : ∀ i ∈ t, ∀ b, T b → A.Allows i b) (m : ℕ) :
    let p : ℝ := ((n * (s * s) : ℕ) : ℝ) / ((Fintype.card I ^ 3 : ℕ) : ℝ)
    (tally (fun σ => P σ ∧ hits (fun i τ => T (τ i)) t σ ≤ m) : ℝ) ≤
      (tally P : ℝ) * Real.exp
        ((∑ _i ∈ t, -(p / 2)) + (m : ℝ) * Real.log 2) := by
  let p : ℝ := ((n * (s * s) : ℕ) : ℝ) / ((Fintype.card I ^ 3 : ℕ) : ℝ)
  apply lower_tail P (fun i τ => T (τ i)) t (fun _ => p) m
  intro i hi u hu hni
  let E : I → Prop := fun j => D j ∨ j ∈ u
  let Q := prior P (fun j τ => ¬T (τ j)) u
  have hst : A.Stable E Q :=
    A.stable_observe h (fun j => j ∈ u) (fun _ b => ¬T b)
  have hcap : A.Capacity E s := by
    apply A.capacity_mono hc _ le_rfl
    intro j hj
    exact hj.elim Or.inl (fun hju => Or.inr (hu hju))
  have hne : ¬E i := fun h' => h'.elim (hd i hi) hni
  have hbound := A.lower_set hst hcap hne (hf i hi) T (ha i hi)
    (m := n) (fun σ hp => available_after_misses hn u σ hp)
  have hpos : 0 < ((Fintype.card I ^ 3 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos hk _)
  change (tally Q : ℝ) * p ≤ (tally (fun σ => Q σ ∧ T (σ i)) : ℝ)
  unfold p
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  exact_mod_cast hbound

end Plan

/-! A deterministic orientation with sufficiently many outgoing slots
    at each position. The construction works for both even and odd
    cardinality, and leaves some pairs unoriented when desired. -/

section CyclicOrientation

variable {I : Type*} [Fintype I]

theorem directed_slots (d : ℕ) (hd : 2 * d < Fintype.card I) :
    ∃ U : I → I → Prop, (∀ i, d ≤ tally (U i)) ∧
      ∀ i j, U i j → ¬U j i := by
  let k := Fintype.card I
  let e := Fintype.equivFin I
  let U : I → I → Prop := fun i j => ∃ t : Fin d,
    (e j).val = (e i).val + (t.val + 1) ∨
      (e j).val + k = (e i).val + (t.val + 1)
  have hd' : 2 * d < k := hd
  refine ⟨U, ?_, ?_⟩
  · intro i
    let next : Fin d → Fin k := fun t =>
      if h : (e i).val + (t.val + 1) < k then
        ⟨(e i).val + (t.val + 1), h⟩
      else ⟨(e i).val + (t.val + 1) - k, by
        have hi : (e i).val < k := (e i).isLt
        have ht := t.isLt
        omega⟩
    have hn : ∀ t : Fin d,
        (next t).val = (e i).val + (t.val + 1) ∨
        (next t).val + k = (e i).val + (t.val + 1) := by
      intro t
      unfold next
      split
      · exact Or.inl rfl
      · right
        dsimp
        omega
    have hinj : Function.Injective next := by
      intro t u he
      have hval := congrArg Fin.val he
      have ht := t.isLt
      have hu := u.isLt
      apply Fin.ext
      rcases hn t with h | h <;> rcases hn u with h' | h' <;> omega
    let f : Fin d → I := fun t => e.symm (next t)
    have hf : Function.Injective f := e.symm.injective.comp hinj
    have hcount : tally (fun _ : Fin d => True) ≤ tally (U i) := by
      apply tally_embed f hf
      intro t _
      refine ⟨t, ?_⟩
      unfold f
      rw [e.apply_symm_apply]
      exact hn t
    simpa only [tally_true, Fintype.card_fin] using hcount
  · rintro i j ⟨t, ht⟩ ⟨u, hu⟩
    have h₁ := t.isLt
    have h₂ := u.isLt
    rcases ht with ht | ht <;> rcases hu with hu | hu <;> omega

end CyclicOrientation

/-- The first assembly has no prescribed pools. -/
def shortPlan {I L : Type*} (out : I → Prop) (short : L → Prop) : Plan I L where
  free := fun _ => True
  outgoing := out
  short := short
  pool := fun _ _ => False
  outgoing_free := fun _ _ => True.intro
  pool_regular := fun _ _ _ h => False.elim h

end Sampling

/-! Instantiating the orientation and the sampling space for the
    incidence layers of the first assembly. The reserved port in child
    i is chosen to have the original name i in each layer. -/

namespace Base

open Sampling

variable {F : Type*} [Field F] [Fintype F] {S : Set F}

def reservedNear (i j : Label S) : Prop :=
  (layerGraph S).Adj (port i) (port j)

theorem reserved_near_count (i : Label S) :
    tally (reservedNear i) ≤ Fintype.card F := by
  have he : counted (reservedNear i) = neighbors (port i) := by
    ext j
    rw [mem_counted, mem_neighbors]
    rfl
  rw [tally_counted, he]
  exact (neighbor_bounds (port i)).2

def LayerPlacement (U : Label S → Label S → Prop) (i : Label S)
    (σ : Label S ≃ Label S) : Prop :=
  σ i = i ∧ ∀ j, reservedNear i (σ j) → U i j

theorem layer_capacity (U : Label S → Label S → Prop)
    (hU : ∀ i, Fintype.card (Label S) / 3 ≤ tally (U i))
    (hq : 12 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    (i : Label S) (D : Label S → Prop)
    (hd : tally D ≤ Fintype.card (Label S) / 12) :
    (shortPlan (U i) (reservedNear i)).Capacity D (Fintype.card (Label S) / 16) := by
  let q := Fintype.card F
  let k := Fintype.card (Label S)
  have hq' : 12 ≤ q := hq
  have hp' : 6 ≤ Fintype.card ↥S := by omega
  have hk : 6 * q ≤ k := by
    unfold k q
    rw [label_card]
    exact Nat.mul_le_mul_right _ hp'
  have hn : tally (reservedNear i) ≤ q := reserved_near_count i
  have hu : k / 3 ≤ tally (U i) := hU i
  have hd' : tally D ≤ k / 12 := hd
  constructor
  · change k / 16 + (tally D + tally (reservedNear i)) ≤ tally (U i)
    omega
  · intro j hj
    exact (hj True.intro).elim

/-- Legal placements of a layer exist and fix its reserved port.
    The proof uses the finite repair construction above. -/
theorem layer_placement_exists (U : Label S → Label S → Prop)
    (hU : ∀ i, Fintype.card (Label S) / 3 ≤ tally (U i))
    (hq : 12 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2) (i : Label S) :
    ∃ σ : Label S ≃ Label S, LayerPlacement U i σ := by
  let D : Label S → Prop := fun j => i = j
  let A := shortPlan (U i) (reservedNear i)
  have hp' : 6 ≤ Fintype.card ↥S := by omega
  have hk : 72 ≤ Fintype.card (Label S) := by
    rw [label_card]
    exact Nat.mul_le_mul hp' hq
  have hd : tally D ≤ Fintype.card (Label S) / 12 :=
    (tally_index_eq i).trans (by omega)
  have hcap : A.Capacity D 1 := A.capacity_mono (layer_capacity U hU hq hp i D hd)
    (fun _ h => h) (by omega)
  have hfixed : ∀ j, D j → A.Allows j ((Equiv.refl (Label S)) j) := by
    intro j hj
    change i = j at hj
    subst j
    exact A.allows_free True.intro ((layerGraph S).loopless (port i))
  obtain ⟨σ, hf, ha⟩ := A.arrange hcap (Equiv.refl _) hfixed
  refine ⟨σ, ha i rfl, ?_⟩
  intro j hj
  exact A.allows_short (hf j) hj

/-- The orientation restriction applies to scalar adjacency, even
    though the permutations in the two layers can be different. -/
theorem orientation_of_layer_placements (U : Label S → Label S → Prop)
    (hU : ∀ i j, U i j → ¬U j i)
    (σ : Label S → Bool → Label S ≃ Label S)
    (h : ∀ i b, LayerPlacement U i (σ i b)) : NoOppositeShortcuts σ := by
  have hdir : ∀ i j, (scalarGraph (σ i)).Adj (.inl i) (.inl j) → U i j := by
    intro i j he
    obtain ⟨x, hx, hj⟩ := (scalar_adj_label_iff (σ i)).mp he
    have hxb := eq_boundary_of_collapse (σ i) hx
    have hport : x.2 = port i := by
      have hx' := congrArg Prod.snd hxb
      change x.2 = port (σ i x.1 i) at hx'
      rw [(h i x.1).1] at hx'
      exact hx'
    have hl : (layerGraph S).Adj x.2 (port (σ i x.1 j)) :=
      (adj_node_iff.mp ((mem_near (σ i)).mp hj)).2
    rw [hport] at hl
    exact (h i x.1).2 j hl
  rintro i j _ ⟨he, hf⟩
  exact hU i j (hdir i j he) (hdir j i hf)

/-- An unconditional first-assembly existence result. The cyclic
    orientation gives enough outgoing positions in every child, so the
    resulting scalar boundary labels have separation at least three. -/
theorem oriented_first_assembly (S : Set F) (hq : 12 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2) :
    ∃ σ : Label S → Bool → Label S ≃ Label S,
      NoOppositeShortcuts σ ∧
      ∀ i j, i ≠ j → ∀ m,
        Walk (scalarJoin σ).graph.Adj ((scalarJoin σ).outer i ())
          ((scalarJoin σ).outer j ()) m → 3 ≤ m := by
  have hp' : 6 ≤ Fintype.card ↥S := by omega
  have hk : 72 ≤ Fintype.card (Label S) := by
    rw [label_card]
    exact Nat.mul_le_mul hp' hq
  obtain ⟨U, hcount, hdir⟩ := directed_slots (I := Label S)
    (Fintype.card (Label S) / 3) (by omega)
  have hex := layer_placement_exists U hcount hq hp
  let σ : Label S → Bool → Label S ≃ Label S :=
    fun i _ => Classical.choose (hex i)
  have hσ : ∀ i b, LayerPlacement U i (σ i b) :=
    fun i _ => Classical.choose_spec (hex i)
  have ho := orientation_of_layer_placements U hdir σ hσ
  exact ⟨σ, ho, fun _ _ hij _ hw => join_separation σ ho hij hw⟩

end Base

end

end FE207









namespace FE207

open scoped Classical

noncomputable section

/-! Counting conditional events in finite arrays. An observation of a
    coordinate is implemented by replacing just that coordinate. The
    other coordinates may satisfy arbitrary additional restrictions. -/

namespace Sampling

section FiniteEnumerations

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Enumerate maps by successively specifying their values on a finite
    set. A supplied map handles the empty-domain case as well. -/
theorem arrows_finite (f₀ : α → β) : Nonempty (Fintype (α → β)) := by
  have aux : ∀ s : Finset α, ∃ T : Finset (α → β),
      ∀ g : α → β, ∃ f ∈ T, ∀ i ∈ s, f i = g i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨{f₀}, ?_⟩
      intro g
      exact ⟨f₀, Finset.mem_singleton_self _, fun i hi =>
        (Finset.notMem_empty i hi).elim⟩
    | @insert a s ha ih =>
      obtain ⟨T, hT⟩ := ih
      let put : ((α → β) × β) → α → β := fun p i =>
        if i = a then p.2 else p.1 i
      refine ⟨(T.product (Finset.univ : Finset β)).image put, ?_⟩
      intro g
      obtain ⟨f, hf, he⟩ := hT g
      refine ⟨put (f, g a), Finset.mem_image.mpr ⟨(f, g a),
        Finset.mem_product.mpr ⟨hf, Finset.mem_univ _⟩, rfl⟩, ?_⟩
      intro i hi
      change (if i = a then g a else f i) = g i
      by_cases hia : i = a
      · subst i
        exact ite_eq_left rfl
      · rw [ite_eq_right hia]
        exact he i ((Finset.mem_insert.mp hi).resolve_left hia)
  obtain ⟨T, hT⟩ := aux Finset.univ
  refine ⟨⟨T, ?_⟩⟩
  intro g
  obtain ⟨f, hf, he⟩ := hT g
  have hfg : f = g := funext (fun i => he i (Finset.mem_univ i))
  subst g
  exact hf

theorem permutations_finite (α : Type*) [Fintype α] :
    Nonempty (Fintype (α ≃ α)) := by
  letI : Fintype (α → α) := Classical.choice (arrows_finite (@id α))
  refine ⟨Fintype.ofInjective (fun e : α ≃ α => (e : α → α)) ?_⟩
  intro e f he
  exact Equiv.ext (fun a => congrFun he a)

end FiniteEnumerations

section Slices

variable {Ω α : Type*} [Fintype Ω] [Fintype α]

/-- Partition an event by the value of a finite observation. -/
theorem sum_slices (P : Ω → Prop) (f : Ω → α) :
    (∑ i : α, tally (fun w => P w ∧ f w = i)) = tally P := by
  rw [← tally_comm (fun w i => P w ∧ f w = i), tally_as_sum P]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hp : P w
  · rw [ite_eq_left hp]
    apply Nat.le_antisymm
    · exact tally_le_one (fun _ _ hi hj => hi.2.symm.trans hj.2)
    · exact tally_pos_of_exists ⟨f w, hp, rfl⟩
  · rw [ite_eq_right hp]
    exact tally_zero_of_none (fun _ h => hp h.1)

/-- Conditional counting inequalities add over a partition, including
    fibers with no admissible outcomes. -/
theorem combine_slices {P Q : Ω → Prop} {a b : ℕ} (f : Ω → α)
    (h : ∀ i, tally (fun w => P w ∧ f w = i) * a ≤
      tally (fun w => Q w ∧ f w = i) * b) :
    tally P * a ≤ tally Q * b := by
  rw [← sum_slices P f, ← sum_slices Q f, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem combine_real_slices {P Q : Ω → Prop} {a b : ℝ} (f : Ω → α)
    (h : ∀ i, (tally (fun w => P w ∧ f w = i) : ℝ) * a ≤
      (tally (fun w => Q w ∧ f w = i) : ℝ) * b) :
    (tally P : ℝ) * a ≤ (tally Q : ℝ) * b := by
  rw [← sum_slices P f, ← sum_slices Q f, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => h i)

end Slices

/-- A coordinate that can be independently replaced. -/
structure Slot (Ω α : Type*) where
  get : Ω → α
  put : Ω → α → Ω
  get_put : ∀ w z, get (put w z) = z
  put_get : ∀ w, put w (get w) = w
  put_put : ∀ w z t, put (put w z) t = put w t

namespace Slot

variable {Ω α ι κ : Type*}

def cell (i : ι) (b : κ) : Slot (ι → κ → α) α where
  get := fun w => w i b
  put := fun w z j c => if j = i ∧ c = b then z else w j c
  get_put := by
    intro w z
    simp
  put_get := by
    intro w
    funext j c
    by_cases h : j = i ∧ c = b
    · obtain ⟨hj, hc⟩ := h
      subst j
      subst c
      simp
    · exact ite_eq_right h
  put_put := by
    intro w z t
    funext j c
    by_cases h : j = i ∧ c = b <;> simp [h]

theorem cell_self (i : ι) (b : κ) (w : ι → κ → α) (z : α) :
    (cell i b).put w z i b = z := (cell i b).get_put w z

theorem cell_other {i j : ι} {b c : κ} (h : j ≠ i ∨ c ≠ b)
    (w : ι → κ → α) (z : α) : (cell i b).put w z j c = w j c := by
  change (if j = i ∧ c = b then z else w j c) = w j c
  exact ite_eq_right (fun he => h.elim (fun hn => hn he.1) (fun hn => hn he.2))

variable (s : Slot Ω α)

theorem put_injective (w : Ω) : Function.Injective (s.put w) := by
  intro x y he
  have h := congrArg s.get he
  rw [s.get_put, s.get_put] at h
  exact h

variable [Fintype Ω] [Fintype α]

/-- Fix the complementary coordinates by replacing the observed one
    with a common reference value. Each fiber is then enumerated
    exactly once by the possible values of the observed coordinate. -/
theorem slice_count (base : α) (P : Ω → Prop) (w : Ω) :
    tally (fun v => P v ∧ s.put v base = s.put w base) =
      tally (fun z => P (s.put w z)) := by
  apply Nat.le_antisymm
  · apply tally_image_le (s.put w)
    rintro v ⟨hp, he⟩
    have hv : s.put w (s.get v) = v := by
      rw [← s.put_put w base (s.get v), ← he, s.put_put, s.put_get]
    refine ⟨s.get v, hv, ?_⟩
    rw [hv]
    exact hp
  · apply tally_embed (s.put w) (s.put_injective w)
    intro z hz
    exact ⟨hz, s.put_put w z base⟩

theorem ratio {P Q : Ω → Prop} {a b : ℕ} (base : α)
    (h : ∀ w, P w → tally (fun z => P (s.put w z)) * a ≤
      tally (fun z => Q (s.put w z)) * b) :
    tally P * a ≤ tally Q * b := by
  apply combine_slices (fun w => s.put w base)
  intro u
  by_cases he : ∃ w, P w ∧ s.put w base = u
  · obtain ⟨w, hp, rfl⟩ := he
    rw [s.slice_count base P w, s.slice_count base Q w]
    exact h w hp
  · have hz : tally (fun w => P w ∧ s.put w base = u) = 0 :=
      tally_zero_of_none (fun w hw => he ⟨w, hw⟩)
    rw [hz, Nat.zero_mul]
    exact Nat.zero_le _

/-- Lift a lower bound on a local hit count to a full array. The
    conditioning event may examine all other coordinates. -/
theorem test_lower {P : Ω → Prop} {D H : α → Prop} {a b : ℕ} (base : α)
    (h : tally D * a ≤ tally (fun z => D z ∧ H z) * b)
    (hd : ∀ w, P w → D (s.get w))
    (keep : ∀ w, P w → ∀ z, D z → P (s.put w z)) :
    tally P * a ≤ tally (fun w => P w ∧ H (s.get w)) * b := by
  apply s.ratio base
  intro w hw
  have hu : tally (fun z => P (s.put w z)) ≤ tally D := by
    apply tally_mono
    intro z hz
    have h' := hd _ hz
    rw [s.get_put] at h'
    exact h'
  refine (Nat.mul_le_mul_right _ hu).trans
    (h.trans (Nat.mul_le_mul_right _ (tally_mono ?_)))
  rintro z ⟨hz, hh⟩
  refine ⟨keep w hw z hz, ?_⟩
  rw [s.get_put]
  exact hh

/-- The corresponding upper bound for a local hit. -/
theorem test_upper {P : Ω → Prop} {D H : α → Prop} {a b : ℕ} (base : α)
    (h : tally (fun z => D z ∧ H z) * a ≤ tally D * b)
    (hd : ∀ w, P w → D (s.get w))
    (keep : ∀ w, P w → ∀ z, D z → P (s.put w z)) :
    tally (fun w => P w ∧ H (s.get w)) * a ≤ tally P * b := by
  apply s.ratio base
  rintro w ⟨hw, _⟩
  refine le_trans (Nat.mul_le_mul_right _ (tally_mono ?_))
    (h.trans (Nat.mul_le_mul_right _ (tally_mono (keep w hw))))
  rintro z ⟨hp, hh⟩
  have hz := hd _ hp
  rw [s.get_put] at hz hh
  exact ⟨hz, hh⟩

end Slot

/-! A lower bound for the union of a collection of trials. It is
    enough to condition each trial on failure of the others. Counting
    outcomes with exactly one success prevents overcounting. -/

section Chances

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

def Waiting (P : Ω → Prop) (G H : Ω → ι → Prop) (i : ι) (w : Ω) : Prop :=
  P w ∧ G w i ∧ ∀ j, j ≠ i → G w j → ¬H w j

theorem chance_count (P : Ω → Prop) (G H : Ω → ι → Prop)
    {m n c : ℕ} (hm : 0 < m) (hn : n ≤ c * m)
    (hG : ∀ w, P w → m ≤ tally (G w))
    (hstep : ∀ i, tally (Waiting P G H i) ≤
      tally (fun w => Waiting P G H i w ∧ H w i) * n) :
    tally P ≤ tally (fun w => P w ∧ ∃ i, G w i ∧ H w i) * (c + 1) := by
  let E : Ω → Prop := fun w => ∃ i, G w i ∧ H w i
  let T : Ω → ι → Prop := fun w i => Waiting P G H i w
  let D : Ω → ι → Prop := fun w i => Waiting P G H i w ∧ H w i
  have hu : (∑ w : Ω, tally (D w)) ≤ tally (fun w => P w ∧ E w) * 1 := by
    apply sum_upper (fun w => P w ∧ E w) D
    · rintro w i ⟨⟨hp, hg, _⟩, hh⟩
      exact ⟨hp, i, hg, hh⟩
    · intro w _
      apply tally_le_one
      intro i j hi hj
      by_contra hne
      exact hi.1.2.2 j (Ne.symm hne) hj.1.2.1 hj.2
  rw [Nat.mul_one] at hu
  have hl : tally (fun w => P w ∧ ¬E w) * m ≤
      tally (fun w => P w ∧ E w) * c * m := by
    calc
      _ ≤ ∑ w : Ω, tally (T w) := by
        apply sum_lower (fun w => P w ∧ ¬E w) T
        rintro w ⟨hp, he⟩
        refine (hG w hp).trans (tally_mono ?_)
        intro i hi
        exact ⟨hp, hi, fun j _ hj hh => he ⟨j, hj, hh⟩⟩
      _ = ∑ i : ι, tally (fun w => T w i) := tally_comm T
      _ ≤ ∑ i : ι, tally (fun w => D w i) * n := by
        apply Finset.sum_le_sum
        intro i _
        exact hstep i
      _ = (∑ w : Ω, tally (D w)) * n := by
        rw [← Finset.sum_mul, tally_comm D]
      _ ≤ tally (fun w => P w ∧ E w) * (c * m) := Nat.mul_le_mul hu hn
      _ = _ := by ring
  have hmiss : tally (fun w => P w ∧ ¬E w) ≤
      tally (fun w => P w ∧ E w) * c := by
    apply Nat.le_of_mul_le_mul_left _ hm
    simpa only [Nat.mul_comm m] using hl
  have hsplit := tally_split P E
  change tally P ≤ tally (fun w => P w ∧ E w) * (c + 1)
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- A lower bound on every column gives a dense row outside any
    sufficiently small exceptional event. The diagonal is omitted. -/
theorem dense_outside (P E : Ω → Prop) (H : Ω → ι → Prop)
    (o : ι) {c : ℕ} (hk : 2 ≤ Fintype.card ι)
    (hcol : ∀ i, o ≠ i → tally P ≤ tally (fun w => P w ∧ H w i) * c)
    (hbad : tally (fun w => P w ∧ ¬E w) * (4 * c) < tally P) :
    ∃ w, P w ∧ E w ∧ Fintype.card ι ≤ 4 * c * tally (H w) := by
  let k := Fintype.card ι
  let V : ι → Prop := fun i => o ≠ i
  let B : Ω → Prop := fun w => P w ∧ ¬E w
  let K : ι → Ω → Prop := fun i w => P w ∧ H w i
  let T := ∑ i : ι, tally (K i)
  have hV : k ≤ 2 * tally V := by
    have h : Fintype.card ι - 1 ≤ tally V :=
      tally_survivors (P := V) (Q := fun i => o = i)
        (fun _ hi => hi) (tally_index_eq o)
    unfold k
    omega
  have hT : tally V * tally P ≤ T * c := by
    unfold T
    rw [← sum_test V (tally P), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : V i
    · rw [ite_eq_left hi]
      exact hcol i hi
    · rw [ite_eq_right hi]
      exact Nat.zero_le _
  have hbig : tally P * k ≤ 2 * (T * c) := by
    calc
      _ ≤ tally P * (2 * tally V) := Nat.mul_le_mul_left _ hV
      _ = 2 * (tally V * tally P) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 hT
  by_contra hn
  have ht : T * (4 * c) ≤ tally P * k + tally B * (4 * c * k) := by
    unfold T
    rw [tally_comm K, Finset.sum_mul, ← sum_test P k,
      ← sum_test B (4 * c * k), ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    by_cases hp : P w
    · rw [ite_eq_left hp]
      by_cases he : E w
      · have hm : tally (fun i => K i w) ≤ tally (H w) :=
          tally_mono (fun _ hi => hi.2)
        have hn' : ¬k ≤ 4 * c * tally (H w) :=
          fun hh => hn ⟨w, hp, he, hh⟩
        have hh := Nat.mul_le_mul_right (4 * c) hm
        rw [Nat.mul_comm (tally (H w))] at hh
        omega
      · have hw : B w := ⟨hp, he⟩
        rw [ite_eq_left hw]
        have hbound : tally (fun i => K i w) * (4 * c) ≤ 4 * c * k := by
          rw [Nat.mul_comm (4 * c) k]
          exact Nat.mul_le_mul_right _ (tally_le_card _)
        omega
    · have hz : tally (fun i => K i w) = 0 :=
        tally_zero_of_none (fun _ hi => hp hi.1)
      rw [hz, Nat.zero_mul]
      exact Nat.zero_le _
  have hr : tally B * (4 * c) < tally P := hbad
  have hk' : 0 < k := by unfold k; omega
  have hh := Nat.mul_lt_mul_of_pos_right hr hk'
  rw [Nat.mul_assoc (tally B)] at hh
  have heq : T * (4 * c) = 2 * (2 * (T * c)) := by ring
  omega

end Chances

end Sampling

namespace Base

open Sampling

variable {F : Type*} [Field F] [Fintype F] {S : Set F}

abbrev LayerPerm (S : Set F) := Label S ≃ Label S
abbrev LayerArray (S : Set F) := Label S → Bool → LayerPerm S

def Admissible (U : Label S → Label S → Prop) (σ : LayerArray S) : Prop :=
  ∀ i b, LayerPlacement U i (σ i b)

theorem admissible_change {U : Label S → Label S → Prop}
    {σ : LayerArray S} (h : Admissible U σ) {l : Label S}
    {τ : LayerPerm S} (ht : LayerPlacement U l τ) (b : Bool) :
    Admissible U ((Slot.cell l b).put σ τ) := by
  intro k c
  by_cases hkl : k = l
  · subst k
    by_cases hcb : c = b
    · subst c
      rw [Slot.cell_self]
      exact ht
    · rw [Slot.cell_other (Or.inr hcb)]
      exact h l c
  · rw [Slot.cell_other (Or.inl hkl)]
    exact h k c

theorem reserved_near_lower (x : Label S) :
    Fintype.card ↥S ≤ tally (reservedNear x) + 1 := by
  have he : counted (reservedNear x) = neighbors (port x) := by
    ext j
    rw [mem_counted, mem_neighbors]
    rfl
  rw [tally_counted, he]
  exact (neighbor_bounds (port x)).1

theorem reserved_intersection {x y : Label S} (hne : x ≠ y) :
    tally (fun z => reservedNear x z ∧ reservedNear y z) ≤ 1 := by
  apply tally_le_one
  rintro p q ⟨hxp, hyp⟩ ⟨hxq, hyq⟩
  have he : port x ≠ port y := fun h => hne (port_injective h)
  exact coord_injective (common_point_unique (p := coord p) (r := coord q)
    he hxp hyp hxq hyq)

/-- A revealed port at position o and the pinned port at l are the
    only observations of this layer needed for the flexibility trial. -/
theorem link_stable (U : Label S → Label S → Prop) (l o z : Label S) :
    (shortPlan (U l) (reservedNear l)).Stable (fun i => l = i ∨ o = i)
      (fun τ => LayerPlacement U l τ ∧ τ o = z) := by
  let A := shortPlan (U l) (reservedNear l)
  have hf : ∀ τ, LayerPlacement U l τ → A.Fits τ := by
    intro τ h k
    exact Or.inl ⟨True.intro, h.2 k⟩
  refine ⟨fun τ h => hf τ h.1, ?_⟩
  rintro τ ⟨hp, hz⟩ i j hi hj a b
  have hnew := A.fits_switch (hf τ hp) a b
  refine ⟨⟨?_, fun k hk => A.allows_short (hnew k) hk⟩, ?_⟩
  · have hli : l ≠ i := fun h => hi (Or.inl h)
    have hlj : l ≠ j := fun h => hj (Or.inl h)
    rw [switch_other hli hlj]
    exact hp.1
  · have hoi : o ≠ i := fun h => hi (Or.inr h)
    have hoj : o ≠ j := fun h => hj (Or.inr h)
    rw [switch_other hoi hoj]
    exact hz

/-- Clear the denominators in the conditional lower match estimate. -/
theorem link_arithmetic {q k : ℕ} (hq : 24 ≤ q) (hk : 32 ≤ k)
    (hkq : k ≤ q * q) :
    k ^ 3 ≤ 8192 * q * (q / 4 * (k / 16 * (k / 16))) := by
  have hq' : q ≤ 8 * (q / 4) := by omega
  have hk' : k ≤ 32 * (k / 16) := by omega
  calc
    _ = k * (k * k) := by ring
    _ ≤ (q * (8 * (q / 4))) * ((32 * (k / 16)) * (32 * (k / 16))) :=
      Nat.mul_le_mul (hkq.trans (Nat.mul_le_mul_left q hq'))
        (Nat.mul_le_mul hk' hk')
    _ = _ := by ring

section FlexCounts

variable [Fintype (LayerPerm S)]

/-- For two distinct nonreserved positions in one admissible layer,
    adjacency has conditional probability at least 1/(8192 q). The
    available regular neighbors are counted after revealing the first
    position. This bound holds for any outgoing orientation with the
    required number of slots. -/
theorem link_mass (U : Label S → Label S → Prop)
    (hU : ∀ i, Fintype.card (Label S) / 3 ≤ tally (U i))
    (hq : 24 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    {o l j : Label S} (hol : o ≠ l) (hlj : l ≠ j) (hoj : o ≠ j) :
    tally (LayerPlacement U l) ≤
      tally (fun τ => LayerPlacement U l τ ∧ reservedNear (τ o) (τ j)) *
        (8192 * Fintype.card F) := by
  let A := shortPlan (U l) (reservedNear l)
  let D : Label S → Prop := fun i => l = i ∨ o = i
  let q := Fintype.card F
  let k := Fintype.card (Label S)
  let m := q / 4 * (k / 16 * (k / 16))
  have hq' : 24 ≤ q := hq
  have hp' : 12 ≤ Fintype.card ↥S := by omega
  have hk : 32 ≤ k := by
    have hl := Nat.mul_le_mul hp' hq
    unfold k
    rw [label_card]
    omega
  have hkq : k ≤ q * q := by
    unfold k q
    rw [label_card]
    exact Nat.mul_le_mul_right _ (by omega)
  have hD : tally D ≤ 2 :=
    (tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq l) (tally_index_eq o))
  have hc : A.Capacity D (k / 16) := layer_capacity U hU (by omega) hp l D
    (hD.trans (show 2 ≤ k / 12 by omega))
  have hj : ¬D j := fun h => h.elim hlj hoj
  have hm : 0 < m := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hnum : k ^ 3 ≤ 8192 * q * m := link_arithmetic hq' hk hkq
  suffices h : tally (LayerPlacement U l) * 1 ≤
      tally (fun τ => LayerPlacement U l τ ∧ reservedNear (τ o) (τ j)) *
        (8192 * q) by simpa only [Nat.mul_one] using h
  apply combine_slices (fun τ : LayerPerm S => τ o)
  intro z
  let P : LayerPerm S → Prop := fun τ => LayerPlacement U l τ ∧ τ o = z
  let Q : LayerPerm S → Prop := fun τ =>
    (LayerPlacement U l τ ∧ reservedNear (τ o) (τ j)) ∧ τ o = z
  change tally P * 1 ≤ tally Q * (8192 * q)
  rw [Nat.mul_one]
  by_cases hz : z = l
  · have hnone : ∀ τ, ¬P τ := by
      rintro τ ⟨ht, ho⟩
      exact hol (τ.injective ((ho.trans hz).trans ht.1.symm))
    rw [tally_zero_of_none hnone]
    exact Nat.zero_le _
  let T : Label S → Prop := fun b => reservedNear z b ∧ ¬reservedNear l b
  have ht : q / 4 + tally D ≤ tally T := by
    have hl := reserved_near_lower z
    have hpq : Fintype.card ↥S = q / 2 := hp
    unfold T
    apply tally_prune (n := 1) _ (reserved_intersection hz)
    omega
  have hav : ∀ τ : LayerPerm S, P τ →
      q / 4 ≤ tally (fun b => T b ∧ Available D b τ) := by
    intro τ _
    unfold Available
    apply tally_prune ht
    apply tally_image_le (Q := D) τ
    rintro b ⟨_, i, hi, he⟩
    exact ⟨i, he, hi⟩
  have hst : A.Stable D P := link_stable U l o z
  have h := A.lower_set hst hc hj True.intro T
    (fun _ hb => A.allows_free True.intro hb.2) hav
  have hsub : tally (fun τ : LayerPerm S => P τ ∧ T (τ j)) ≤ tally Q := by
    apply tally_mono
    rintro τ ⟨⟨hτ, hτo⟩, hnear, _⟩
    refine ⟨⟨hτ, ?_⟩, hτo⟩
    rw [hτo]
    exact hnear
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    m * tally P = tally P * m := Nat.mul_comm _ _
    _ ≤ tally (fun τ : LayerPerm S => P τ ∧ T (τ j)) * k ^ 3 := h
    _ ≤ tally Q * (8192 * q * m) := Nat.mul_le_mul hsub hnum
    _ = m * (tally Q * (8192 * q)) := by ring

end FlexCounts

/-- Eligible first junctions in the designated child. -/
def Gate (o j : Label S) (b : Bool) (σ : LayerArray S) (l : Label S) : Prop :=
  o ≠ l ∧ l ≠ j ∧ reservedNear (σ o b o) (σ o b l)

/-- A successful second step in the opposite layer of child l. -/
def Follow (o j : Label S) (b : Bool) (σ : LayerArray S) (l : Label S) : Prop :=
  reservedNear (σ l (!b) o) (σ l (!b) j)

def Through (o j : Label S) (b : Bool) (σ : LayerArray S) : Prop :=
  ∃ l, Gate o j b σ l ∧ Follow o j b σ l

theorem gate_count (hq : 24 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    (o j : Label S) (b : Bool) (σ : LayerArray S) :
    Fintype.card F / 4 ≤ tally (Gate o j b σ) := by
  let L : Label S → Prop := fun l => reservedNear (σ o b o) (σ o b l)
  let D : Label S → Prop := fun l => o = l ∨ j = l
  have hl : Fintype.card ↥S ≤ tally L + 1 := by
    unfold L
    rw [tally_reindex (reservedNear (σ o b o)) (σ o b)]
    exact reserved_near_lower _
  have hd : tally D ≤ 2 :=
    (tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq o) (tally_index_eq j))
  have hlo : Fintype.card F / 4 ≤ tally (fun l => L l ∧ ¬D l) := by
    apply tally_prune (n := 2)
    · omega
    · refine le_trans (tally_mono ?_) hd
      exact fun _ h => h.2
  refine hlo.trans (tally_mono ?_)
  rintro l ⟨hl', hn⟩
  exact ⟨fun he => hn (Or.inl he), fun he => hn (Or.inr he.symm), hl'⟩

theorem through_trial {o j : Label S} {σ : LayerArray S} (hoj : o ≠ j)
    (h₀ : Through o j false σ) (h₁ : Through o j true σ) :
    FlexTrial σ o j := by
  refine ⟨hoj, ?_⟩
  intro b
  have h : Through o j b σ := by
    cases b with
    | false => exact h₀
    | true => exact h₁
  obtain ⟨l, ⟨hol, hlj, hfirst⟩, hnext⟩ := h
  exact ⟨l, hol, hlj, Or.inl ⟨rfl, hfirst⟩, Or.inl ⟨rfl, hnext⟩⟩

/-- The probability denominator for success of both bit trials. -/
def flexCost : ℕ := 65537 * 65537

section ArrayCounts

variable [Fintype (LayerPerm S)] [Fintype (LayerArray S)]

/-- A fixed positive fraction of the admissible arrays supplies a
    two-step entrance for one bit. The extra event P may already
    require success for the other input bit. -/
theorem through_mass (U : Label S → Label S → Prop)
    (hU : ∀ i, Fintype.card (Label S) / 3 ≤ tally (U i))
    (hq : 24 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    {o j : Label S} (hoj : o ≠ j) (b : Bool) (P : LayerArray S → Prop)
    (hvalid : ∀ σ, P σ → Admissible U σ)
    (hkeep : ∀ l, o ≠ l → l ≠ j → ∀ σ, P σ → ∀ τ, LayerPlacement U l τ →
      P ((Slot.cell l (!b)).put σ τ)) :
    tally P ≤ tally (fun σ => P σ ∧ Through o j b σ) * 65537 := by
  refine chance_count P (Gate o j b) (Follow o j b)
    (m := Fintype.card F / 4) (n := 8192 * Fintype.card F) (c := 65536)
    (by omega) (by omega) (fun σ _ => gate_count hq hp o j b σ) ?_
  intro l
  let W := Waiting P (Gate o j b) (Follow o j b) l
  by_cases hex : ∃ σ, W σ
  · obtain ⟨σ₀, h₀⟩ := hex
    have hol := h₀.2.1.1
    have hlj := h₀.2.1.2.1
    let s := Slot.cell (α := LayerPerm S) l (!b)
    let T : LayerPerm S → Prop := fun τ => reservedNear (τ o) (τ j)
    have hd : ∀ σ, W σ → LayerPlacement U l (s.get σ) :=
      fun σ hw => hvalid σ hw.1 l (!b)
    have hk : ∀ σ, W σ → ∀ τ, LayerPlacement U l τ → W (s.put σ τ) := by
      intro σ hw τ ht
      have hstart : s.put σ τ o b = σ o b :=
        Slot.cell_other (Or.inl hol) σ τ
      refine ⟨hkeep l hol hlj σ hw.1 τ ht, ?_, ?_⟩
      · unfold Gate
        rw [hstart]
        exact hw.2.1
      · intro k hkl hg hh
        have hnext : s.put σ τ k (!b) = σ k (!b) :=
          Slot.cell_other (Or.inl hkl) σ τ
        apply hw.2.2 k hkl
        · unfold Gate at hg
          rw [hstart] at hg
          exact hg
        · unfold Follow at hh
          rw [hnext] at hh
          exact hh
    have hl : tally (LayerPlacement U l) * 1 ≤
        tally (fun τ => LayerPlacement U l τ ∧ T τ) *
          (8192 * Fintype.card F) := by
      rw [Nat.mul_one]
      exact link_mass U hU hq hp hol hlj hoj
    have h := s.test_lower (P := W) (D := LayerPlacement U l) (H := T)
      (Equiv.refl _) hl hd hk
    rw [Nat.mul_one] at h
    exact h
  · have hz : tally W = 0 := tally_zero_of_none (fun σ h => hex ⟨σ, h⟩)
    change tally W ≤ _
    rw [hz]
    exact Nat.zero_le _

/-- The two input bits use disjoint intermediate-layer coordinates.
    The second application retains the first successful entrance. -/
theorem trial_mass (U : Label S → Label S → Prop)
    (hU : ∀ i, Fintype.card (Label S) / 3 ≤ tally (U i))
    (hq : 24 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    {o j : Label S} (hoj : o ≠ j) :
    tally (Admissible U) ≤
      tally (fun σ => Admissible U σ ∧ FlexTrial σ o j) * flexCost := by
  let P : LayerArray S → Prop := fun σ => Admissible U σ ∧ Through o j false σ
  have h₀ : tally (Admissible U) ≤ tally P * 65537 := by
    apply through_mass U hU hq hp hoj false (Admissible U) (fun _ h => h)
    intro l _ _ σ h τ ht
    exact admissible_change h ht _
  have h₁ : tally P ≤ tally (fun σ => P σ ∧ Through o j true σ) * 65537 := by
    apply through_mass U hU hq hp hoj true P (fun _ h => h.1)
    intro l hol _ σ h τ ht
    refine ⟨admissible_change h.1 ht _, ?_⟩
    obtain ⟨k, hg, hh⟩ := h.2
    refine ⟨k, ?_, ?_⟩
    · have he : (Slot.cell l (!true)).put σ τ o false = σ o false :=
        Slot.cell_other (Or.inl hol) σ τ
      unfold Gate
      rw [he]
      exact hg
    · have hbits : (!false) ≠ (!true) := by simp
      have he : (Slot.cell l (!true)).put σ τ k (!false) = σ k (!false) :=
        Slot.cell_other (Or.inr hbits) σ τ
      unfold Follow
      rw [he]
      exact hh
  refine h₀.trans ((Nat.mul_le_mul_right 65537 h₁).trans ?_)
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ (tally_mono ?_)
  rintro σ ⟨⟨ha, hf⟩, ht⟩
  exact ⟨ha, through_trial hoj hf ht⟩

/-- Flexibility can be imposed simultaneously with any event whose
    failure count is less than the displayed absolute fraction. -/
theorem choose_flexible (U : Label S → Label S → Prop)
    (hU : ∀ i, Fintype.card (Label S) / 3 ≤ tally (U i))
    (hq : 24 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    (o : Label S) (E : LayerArray S → Prop)
    (hbad : tally (fun σ => Admissible U σ ∧ ¬E σ) * (4 * flexCost) <
      tally (Admissible U)) :
    ∃ σ, Admissible U σ ∧ E σ ∧
      Fintype.card (Label S) ≤ 4 * flexCost * tally (FlexTrial σ o) := by
  have hk : 2 ≤ Fintype.card (Label S) := by
    rw [label_card]
    have h := Nat.mul_le_mul (show 12 ≤ Fintype.card ↥S by omega) hq
    omega
  exact dense_outside (Admissible U) E (fun σ => FlexTrial σ o) o hk
    (fun _ hoj => trial_mass U hU hq hp hoj) hbad

end ArrayCounts

/-- Unconditional existence of a first assembly with scalar separation
    and a designated row containing a constant fraction of genuinely
    flexible transitions. The choice covers both input bits. -/
theorem oriented_flexible_first (S : Set F) (hq : 24 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2) (o : Label S) :
    ∃ σ : LayerArray S, NoOppositeShortcuts σ ∧
      (Piece.combine (fun i => piece (σ i))).Geometry 4 10 Bool.not ∧
      Fintype.card (Label S) ≤ 4 * flexCost *
        tally ((Piece.combine (fun i => piece (σ i))).Flex 4 o) := by
  letI : Fintype (LayerPerm S) := Classical.choice (permutations_finite (Label S))
  letI : Fintype (Bool → LayerPerm S) :=
    Classical.choice (arrows_finite (fun _ : Bool => Equiv.refl (Label S)))
  letI : Fintype (LayerArray S) := Classical.choice (arrows_finite
    (fun (_ : Label S) (_ : Bool) => Equiv.refl (Label S)))
  have hk : 72 ≤ Fintype.card (Label S) := by
    rw [label_card]
    have h := Nat.mul_le_mul (show 12 ≤ Fintype.card ↥S by omega) hq
    omega
  obtain ⟨U, hU, hdir⟩ := directed_slots (I := Label S)
    (Fintype.card (Label S) / 3) (by omega)
  have hex := layer_placement_exists U hU (by omega) hp
  let τ : LayerArray S := fun i _ => Classical.choose (hex i)
  have hτ : Admissible U τ := fun i _ => Classical.choose_spec (hex i)
  have hpos : 0 < tally (Admissible U) := tally_pos_of_exists ⟨τ, hτ⟩
  have hbad : tally (fun σ => Admissible U σ ∧ ¬True) * (4 * flexCost) <
      tally (Admissible U) := by
    have hz : tally (fun σ => Admissible U σ ∧ ¬True) = 0 :=
      tally_zero_of_none (fun _ h => h.2 True.intro)
    rw [hz, Nat.zero_mul]
    exact hpos
  obtain ⟨σ, ha, _, hcount⟩ := choose_flexible U hU hq hp o (fun _ => True) hbad
  have ho := orientation_of_layer_placements U hdir σ ha
  have hs : S.Nonempty := ⟨o.1.val, o.1.property⟩
  refine ⟨σ, ho, piece_join_geometry σ hs ho, ?_⟩
  refine hcount.trans (Nat.mul_le_mul_left _ (tally_mono ?_))
  rintro j ⟨hoj, htrial⟩
  exact first_flexible σ hoj htrial

/-! Several first-assembly tests follow from a single uniform bound on
    intersections of a neighbor list with the incoming short positions.
    The arguments are deterministic and allow arbitrary placements. -/

section InitialReductions

variable {I : Type*} [Fintype I]

/-- Every destination occurs in at least p minus one of the port
    neighbor lists of a fixed layer. -/
theorem port_list_multiplicity (σ : Bool → I ≃ Label S) (j : I) :
    Fintype.card ↥S - 1 ≤
      tally (fun a => j ∈ near σ (boundary σ false a)) := by
  have hl : Fintype.card ↥S - 1 ≤
      tally (fun a => a ∈ near σ (boundary σ false j)) := by
    rw [near_tally]
    have h := (near_bounds σ (boundary σ false j)).1
    omega
  refine hl.trans (tally_mono ?_)
  intro a ha
  exact (mem_near σ).mpr ((graph S).symm ((mem_near σ).mp ha))

/-- Double count a set of destinations against all the port neighbor
    lists in one layer. This turns the listwise estimate into the
    required bound on the number of incoming short positions. -/
theorem incoming_of_list_hits (σ : Bool → I ≃ Label S)
    (hp : 2 ≤ Fintype.card ↥S) (T : I → Prop) {z : ℕ}
    (h : ∀ y, tally (fun j => j ∈ near σ y ∧ T j) ≤ z) :
    tally T ≤ 2 * Fintype.card F * z := by
  let R : I → I → Prop := fun a j => j ∈ near σ (boundary σ false a) ∧ T j
  have hu : (∑ a : I, tally (R a)) ≤ Fintype.card I * z := by
    calc
      _ ≤ ∑ _a : I, z := by
        apply Finset.sum_le_sum
        intro a _
        exact h (boundary σ false a)
      _ = _ := by simp
  have hl : tally T * (Fintype.card ↥S - 1) ≤
      ∑ j : I, tally (fun a => R a j) := by
    apply sum_lower T (fun j a => R a j)
    intro j hj
    refine (port_list_multiplicity σ j).trans (tally_mono ?_)
    intro a ha
    exact ⟨ha, hj⟩
  rw [← tally_comm R] at hl
  have he : Fintype.card I = Fintype.card ↥S * Fintype.card F :=
    (Fintype.card_congr (σ false)).trans (label_card S)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card ↥S - 1 by omega)
  calc
    _ = tally T * (Fintype.card ↥S - 1) := Nat.mul_comm _ _
    _ ≤ Fintype.card I * z := hl.trans hu
    _ = Fintype.card ↥S * Fintype.card F * z := by rw [he]
    _ ≤ (2 * (Fintype.card ↥S - 1)) * Fintype.card F * z :=
      Nat.mul_le_mul_right z (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

/-- A scalar short row consists of a possible coincidence and the
    neighbor lists of at most two actual representatives. -/
theorem row_hits_of_list_hits (σ : I → Bool → I ≃ Label S)
    (i : I) (x : Vertex S) (T : I → Prop) {z : ℕ}
    (h : ∀ y, tally (fun j => j ∈ near (σ i) y ∧ T j) ≤ z) :
    tally (fun j => (joinProjection σ).localShort 2 i x j ∧ T j) ≤
      1 + 2 * z := by
  let Q : Bool → I → Prop := fun b j =>
    j ∈ near (σ i) (representative (σ i) b (collapse (σ i) x)) ∧ T j
  have hs : ∀ j, (joinProjection σ).localShort 2 i x j ∧ T j →
      (joinProjection σ).localShort 1 i x j ∨ ∃ b, Q b j := by
    rintro j ⟨hj, ht⟩
    have hd := (base_local_iff σ i x j 2).mp hj
    have hr := scalar_reach_label (σ i) x j
    rcases (hops_lt_two_iff hr).mp hd with he | e
    · exact Or.inl ((base_local_iff σ i x j 1).mpr ((hops_lt_one_iff hr).mpr he))
    · obtain ⟨y, hy, hn⟩ := (scalar_adj_label_iff (σ i)).mp e
      refine Or.inr ⟨y.1, ?_, ht⟩
      rw [← hy, representative_self]
      exact hn
  refine (tally_mono hs).trans ((tally_or_le _ _).trans
    (Nat.add_le_add (base_local_rows σ i x).2 ?_))
  exact tally_bool_exists Q (fun b => h (representative (σ i) b (collapse (σ i) x)))

/-- In a scalar bypass the middle and last transitions form exactly
    one of the row intersections already being tested. Sum over the
    possible first junctions. This bounds all short bypasses without
    a separate probabilistic estimate for each row. -/
theorem bypass_of_row_hits (σ : I → Bool → I ≃ Label S) {z : ℕ}
    (h : ∀ i x, tally (fun j => (joinProjection σ).localShort 2 i x j ∧
      (scalarJoin σ).InShort 2 i j) ≤ z) (i : I) (x : Vertex S) :
    tally ((joinProjection σ).Bypass 2 i x) ≤ (2 * Fintype.card F + 1) * z := by
  let Q : I → I → Prop := fun l j =>
    (scalarJoin σ).Link 2 l i j ∧ (scalarJoin σ).InShort 2 l j
  refine le_trans (tally_cover (n := z) ((joinProjection σ).localShort 2 i x)
    Q ?_ ?_) (Nat.mul_le_mul_right z (base_local_rows σ i x).1)
  · intro j hj
    exact hj
  · intro l _
    refine le_trans (tally_mono ?_) (h l (boundary (σ l) false i))
    rintro j ⟨hl, ht⟩
    refine ⟨?_, ht⟩
    change Shorter (scalarGraph (σ l)) 2
      (collapse (σ l) (boundary (σ l) false i)) (.inl j)
    rw [collapse_boundary]
    exact hl

end InitialReductions

/-- Four families of tests left for the high-probability part of the
    first assembly. The incoming intersection allowance z is smaller
    than the common allowance X by a fixed factor. -/
structure CoreTests (r : Rates) (X z : ℕ) (σ : LayerArray S) : Prop where
  keep : ∀ g x y, (graph S).Adj x y →
    Fintype.card F / r.seed ≤ tally (initialList σ g x y)
  cross : ∀ g (y : Vertex S) i (w : Vertex S), i ≠ g ∨ w.1 ≠ y.1 →
    tally (fun j => j ∈ near (σ g) y ∧ j ∈ near (σ i) w) ≤ X
  last : ∀ g (y : Vertex S) i, tally (fun j => j ∈ near (σ g) y ∧
    (scalarJoin σ).InShort 2 i j) ≤ z
  actual : ∀ g (y : Vertex S) i w,
    (actualJoin σ).inc i w ≠ (actualJoin σ).inc g y →
    tally (fun j => j ∈ near (σ g) y ∧
      (actualJoin σ).actualBypass (scalarJoin σ) 2 i w j) ≤ X

/-- Recover every original first-assembly test from the four smaller
    families, the orientation rule and the flexible trial count. -/
theorem first_tests_of_core {r : Rates} {X z : ℕ} {σ : LayerArray S}
    {o : Label S} (hq : 24 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    (hz : 64 * (z + 1) ≤ X) (ho : NoOppositeShortcuts σ)
    (h : CoreTests r X z σ)
    (hf : Fintype.card (Label S) ≤ r.seed * tally (FlexTrial σ o)) :
    FirstTests r X σ o := by
  let q := Fintype.card F
  have hq' : 24 ≤ q := hq
  have hp' : 2 ≤ Fintype.card ↥S := by omega
  have hi : ∀ i x, tally (fun j => (joinProjection σ).localShort 2 i x j ∧
      (scalarJoin σ).InShort 2 i j) ≤ 1 + 2 * z := by
    intro i x
    exact row_hits_of_list_hits σ i x ((scalarJoin σ).InShort 2 i)
      (fun y => h.last i y i)
  refine ⟨ho, ?_, ?_, ?_, h.keep, h.cross, ?_, h.actual, hf⟩
  · intro i
    have hu := incoming_of_list_hits (σ i) hp' ((scalarJoin σ).InShort 2 i)
      (fun y => h.last i y i)
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 8)).mpr
    calc
      _ ≤ 2 * q * z * 8 := Nat.mul_le_mul_right 8 hu
      _ = 16 * z * q := by ring
      _ ≤ X * q := Nat.mul_le_mul_right q (by omega)
  · intro i x
    exact (hi i x).trans (by omega)
  · intro i x
    have hu := bypass_of_row_hits σ hi i x
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 8)).mpr
    calc
      _ ≤ (2 * q + 1) * (1 + 2 * z) * 8 := Nat.mul_le_mul_right 8 hu
      _ ≤ (3 * q) * (1 + 2 * z) * 8 := Nat.mul_le_mul_right 8
        (Nat.mul_le_mul_right _ (by omega))
      _ = (24 + 48 * z) * q := by ring
      _ ≤ X * q := Nat.mul_le_mul_right q (by omega)
  · intro g y i
    exact (h.last g y i).trans (by omega)

/-- A single explicit exceptional-event budget suffices for the
    remaining first-assembly existence proof. The flexibility event is
    already accounted for by the finite counting argument. -/
theorem first_of_rare_core [Fintype (LayerPerm S)] [Fintype (LayerArray S)]
    (U : Label S → Label S → Prop)
    (hU : ∀ i, Fintype.card (Label S) / 3 ≤ tally (U i))
    (hdir : ∀ i j, U i j → ¬U j i)
    (hq : 24 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    (o : Label S) {r : Rates} {X z : ℕ}
    (hseed : 4 * flexCost ≤ r.seed) (hz : 64 * (z + 1) ≤ X)
    (hbad : tally (fun σ => Admissible U σ ∧ ¬CoreTests r X z σ) *
      (4 * flexCost) < tally (Admissible U)) :
    ∃ σ : LayerArray S, FirstTests r X σ o := by
  obtain ⟨σ, ha, hc, hf⟩ := choose_flexible U hU hq hp o (CoreTests r X z) hbad
  have ho := orientation_of_layer_placements U hdir σ ha
  exact ⟨σ, first_tests_of_core hq hp hz ho hc
    (hf.trans (Nat.mul_le_mul_right _ hseed))⟩

end Base

end

end FE207


namespace FE207

open scoped Classical

noncomputable section

/-! Relative error estimates by counting. The denominator is never
    divided out, so the estimates also apply to empty slices. -/

namespace Sampling

section ErrorBounds

variable {Ω ι : Type*} [Fintype Ω]

def Scarce (P : Ω → Prop) (D n : ℕ) (E : Ω → Prop) : Prop :=
  tally (fun w => P w ∧ E w) * D ≤ tally P * n

variable {P E B : Ω → Prop} {D n m : ℕ}

theorem Scarce.restrictEvent (h : Scarce P D n E)
    (hs : ∀ w, P w → B w → E w) : Scarce P D n B := by
  refine le_trans (Nat.mul_le_mul_right D (tally_mono ?_)) h
  rintro w ⟨hp, hb⟩
  exact ⟨hp, hs w hp hb⟩

theorem Scarce.weaken (h : Scarce P D n E) {d : ℕ}
    (hd : d ≤ D) (hn : n ≤ m) : Scarce P d m E := by
  exact (Nat.mul_le_mul_left _ hd).trans (Nat.le_trans h (Nat.mul_le_mul_left _ hn))

theorem Scarce.union (h : Scarce P D n E) (k : Scarce P D m B) :
    Scarce P D (n + m) (fun w => E w ∨ B w) := by
  unfold Scarce
  have hu : tally (fun w => P w ∧ (E w ∨ B w)) ≤
      tally (fun w => P w ∧ E w) + tally (fun w => P w ∧ B w) := by
    refine le_trans (tally_mono ?_) (tally_or_le _ _)
    rintro w ⟨hp, he | hb⟩
    · exact Or.inl ⟨hp, he⟩
    · exact Or.inr ⟨hp, hb⟩
  refine le_trans (Nat.mul_le_mul_right D hu) ?_
  rw [Nat.add_mul, Nat.mul_add]
  exact Nat.add_le_add h k

theorem scarce_impossible (h : ∀ w, P w → ¬E w) : Scarce P D n E := by
  have hz : tally (fun w => P w ∧ E w) = 0 :=
    tally_zero_of_none (fun w hw => h w hw.1 hw.2)
  unfold Scarce
  rw [hz, Nat.zero_mul]
  exact Nat.zero_le _

/-- Sum over a specified subset of the indices. The resulting bound
    charges only the indices belonging to that subset. -/
theorem scarce_mask [Fintype ι] (T : ι → Prop) (H : ι → Ω → Prop)
    (h : ∀ i, T i → Scarce P D n (H i)) :
    Scarce P D (tally T * n) (fun w => ∃ i, T i ∧ H i w) := by
  let R : Ω → ι → Prop := fun w i => P w ∧ T i ∧ H i w
  let Q : Ω → Prop := fun w => P w ∧ ∃ i, T i ∧ H i w
  have hl : tally Q * 1 ≤ ∑ w : Ω, tally (R w) := by
    apply sum_lower Q R
    rintro w ⟨hp, i, hi, hh⟩
    exact tally_pos_of_exists ⟨i, hp, hi, hh⟩
  rw [Nat.mul_one, tally_comm R] at hl
  change tally Q * D ≤ _
  calc
    _ ≤ (∑ i : ι, tally (fun w => R w i)) * D := Nat.mul_le_mul_right _ hl
    _ = ∑ i : ι, tally (fun w => R w i) * D := Finset.sum_mul _ _ _
    _ ≤ ∑ i : ι, if T i then tally P * n else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : T i
      · rw [ite_eq_left hi]
        refine le_trans (Nat.mul_le_mul_right D (tally_mono ?_)) (h i hi)
        intro w hw
        exact ⟨hw.1, hw.2.2⟩
      · have hz : tally (fun w => R w i) = 0 :=
          tally_zero_of_none (fun _ hw => hi hw.2.1)
        rw [hz, Nat.zero_mul]
        exact Nat.zero_le _
    _ = _ := by rw [sum_test]; ring

theorem scarce_exists [Fintype ι] (H : ι → Ω → Prop)
    (h : ∀ i, Scarce P D n (H i)) :
    Scarce P D (Fintype.card ι * n) (fun w => ∃ i, H i w) := by
  have hs := scarce_mask (fun _ : ι => True) H (fun i _ => h i)
  rw [tally_true] at hs
  apply hs.restrictEvent
  rintro w _ ⟨i, hi⟩
  exact ⟨i, True.intro, hi⟩

theorem scarce_forall [Fintype ι] (H : ι → Ω → Prop)
    (h : ∀ i, Scarce P D n (fun w => ¬H i w)) :
    Scarce P D (Fintype.card ι * n) (fun w => ¬∀ i, H i w) := by
  apply (scarce_exists (fun i w => ¬H i w) h).restrictEvent
  exact fun _ _ hn => not_forall.mp hn

/-- Fix an arbitrary observation, including a function-valued one.
    Only the range on the finite sample space needs an enumeration. -/
theorem scarce_fibers {α : Type*} (f : Ω → α)
    (h : ∀ w, P w → Scarce (fun v => P v ∧ f v = f w) D n E) :
    Scarce P D n E := by
  let g : Ω → Set.range f := fun w => ⟨f w, w, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨z, w, rfl⟩
    exact ⟨w, rfl⟩
  letI : Fintype (Set.range f) := Fintype.ofSurjective g hg
  unfold Scarce
  apply combine_slices g
  intro z
  by_cases hex : ∃ w, P w ∧ g w = z
  · obtain ⟨w, hw, rfl⟩ := hex
    have he : ∀ v, g v = g w ↔ f v = f w := by
      intro v
      exact ⟨fun hv => congrArg Subtype.val hv, fun hv => Subtype.ext hv⟩
    refine le_trans (Nat.mul_le_mul_right D (tally_mono ?_))
      (Nat.le_trans (h w hw) (Nat.mul_le_mul_right n (tally_mono ?_)))
    · rintro v ⟨⟨hp, hb⟩, hv⟩
      exact ⟨⟨hp, (he v).mp hv⟩, hb⟩
    · rintro v ⟨hp, hv⟩
      exact ⟨hp, (he v).mpr hv⟩
  · have hz : tally (fun v => (P v ∧ E v) ∧ g v = z) = 0 :=
      tally_zero_of_none (fun v hv => hex ⟨v, hv.1.1, hv.2⟩)
    rw [hz, Nat.zero_mul]
    exact Nat.zero_le _

theorem Slot.scarce {α : Type*} [Fintype α] (s : Slot Ω α) (base : α)
    (h : ∀ w, P w → Scarce (fun z => P (s.put w z)) D n
      (fun z => E (s.put w z))) : Scarce P D n E := by
  unfold Scarce
  apply s.ratio base
  intro w hw
  exact h w hw.1

/-- A local bad event may depend on fixed complementary coordinates. -/
theorem Slot.local_bad {α : Type*} [Fintype α] (s : Slot Ω α)
    (base : α) (L : α → Prop) (H : Ω → α → Prop)
    (hd : ∀ w, P w → L (s.get w))
    (keep : ∀ w, P w → ∀ z, L z → P (s.put w z))
    (bad : ∀ w, P w → Scarce L D n (H w))
    (sub : ∀ w, P w → ∀ z, L z → E (s.put w z) → H w z) :
    Scarce P D n E := by
  apply s.scarce base
  intro w hw
  refine le_trans (Nat.mul_le_mul_right D (tally_mono ?_))
    (Nat.le_trans (bad w hw) (Nat.mul_le_mul_right n (tally_mono (keep w hw))))
  rintro z ⟨hp, he⟩
  have hz := hd _ hp
  rw [s.get_put] at hz
  exact ⟨hz, sub w hw z hz he⟩

theorem hits_counted [Fintype ι] (H : ι → Ω → Prop) (T : ι → Prop) (w : Ω) :
    hits H (counted T) w = tally (fun i => T i ∧ H i w) := by
  rw [hits, tally_counted]
  congr 1
  ext i
  rw [Finset.mem_filter, mem_counted, mem_counted]

theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_inv] at h
  linarith only [h]

/-- The exponential tail gives a dyadic denominator usable in all
    finite union bounds without rounding probabilities. -/
theorem scarce_of_exp {x : ℝ} {d : ℕ}
    (h : (tally (fun w => P w ∧ E w) : ℝ) ≤ (tally P : ℝ) * Real.exp x)
    (hx : x + (d : ℝ) * Real.log 2 ≤ 0) : Scarce P (2 ^ d) 1 E := by
  have hl : (tally (fun w => P w ∧ E w) : ℝ) * (2 : ℝ) ^ d ≤ (tally P : ℝ) := by
    calc
      _ ≤ (tally P : ℝ) * Real.exp x * (2 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num) _)
      _ = (tally P : ℝ) * Real.exp (x + (d : ℝ) * Real.log 2) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          mul_assoc]
      _ ≤ (tally P : ℝ) * Real.exp 0 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (Nat.cast_nonneg _)
      _ = _ := by rw [Real.exp_zero, mul_one]
  unfold Scarce
  rw [Nat.mul_one]
  exact_mod_cast hl

/-- Varying conditional hit bounds with a common denominator. -/
theorem scarce_upper (P : Ω → Prop) (H : ι → Ω → Prop) (t : Finset ι)
    (a : ι → ℕ) {b d : ℕ} (hb : 0 < b) (hm : (∑ i ∈ t, a i) ≤ d * b)
    (hs : ∀ i ∈ t, ∀ u ⊆ t, i ∉ u →
      Scarce (prior P H u) b (a i) (H i)) :
    Scarce P (2 ^ d) 1 (fun w => 3 * d ≤ hits H t w) := by
  let p : ι → ℝ := fun i => (a i : ℝ) / (b : ℝ)
  have hp : (∑ i ∈ t, p i) ≤ (d : ℝ) := by
    unfold p
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast hm
  apply scarce_of_exp (x := (∑ i ∈ t, p i) - ((3 * d : ℕ) : ℝ) * Real.log 2)
  · apply upper_tail P H t p (3 * d)
    intro i hi u hu hn
    unfold p
    rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hb)]
    have h := hs i hi u hu hn
    unfold Scarce at h
    exact_mod_cast h
  · have hl := mul_le_mul_of_nonneg_left half_le_log_two
      (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    push_cast
    linarith only [hp, hl]

theorem scarce_upper_const (P : Ω → Prop) (H : ι → Ω → Prop) (t : Finset ι)
    {a b d : ℕ} (hb : 0 < b) (hm : t.card * a ≤ d * b)
    (hs : ∀ i ∈ t, ∀ u ⊆ t, i ∉ u → Scarce (prior P H u) b a (H i)) :
    Scarce P (2 ^ d) 1 (fun w => 3 * d ≤ hits H t w) := by
  apply scarce_upper P H t (fun _ => a) hb _ hs
  simpa using hm

end ErrorBounds

/-! The following row test is for an array with two independently
    replaceable entries in each row. Earlier tests may have involved
    both entries, but only in other rows. -/

section TwoCells

variable {ι α : Type*} [Fintype ι] [Fintype α] [Fintype (ι → Bool → α)]

theorem two_cell_weighted (P : (ι → Bool → α) → Prop) (base : α)
    (T : ι → Prop) (L H : ι → Bool → α → Prop)
    (a : ι → ℕ) {b d : ℕ} (hb : 0 < b)
    (hm : (∑ i ∈ counted T, 2 * a i) ≤ d * b)
    (localBound : ∀ i, T i → ∀ c, Scarce (L i c) b (a i) (H i c))
    (valid : ∀ w, P w → ∀ i, T i → ∀ c, L i c (w i c))
    (keep : ∀ w, P w → ∀ i, T i → ∀ c z, L i c z →
      P ((Slot.cell i c).put w z)) :
    Scarce P (2 ^ d) 1 (fun w => 3 * d ≤
      tally (fun i => T i ∧ ∃ c, H i c (w i c))) := by
  let E : ι → (ι → Bool → α) → Prop := fun i w => ∃ c, H i c (w i c)
  have hu : Scarce P (2 ^ d) 1 (fun w => 3 * d ≤ hits E (counted T) w) := by
    apply scarce_upper P E (counted T) (fun i => 2 * a i) hb hm
    intro i hi u hu hn
    have hti := mem_counted.mp hi
    let Q := prior P E u
    have hbit : ∀ c, Scarce Q b (a i) (fun w => H i c (w i c)) := by
      intro c
      let s := Slot.cell (α := α) i c
      unfold Scarce
      apply s.test_upper (P := Q) (D := L i c) (H := H i c) base (localBound i hti c)
      · intro w hw
        exact valid w hw.1 i hti c
      · intro w hw z hz
        refine ⟨keep w hw.1 i hti c z hz, ?_⟩
        intro j hj
        obtain ⟨c', hc'⟩ := hw.2 j hj
        have hji : j ≠ i := fun he => hn (he ▸ hj)
        refine ⟨c', ?_⟩
        have he : s.put w z j c' = w j c' := Slot.cell_other (Or.inl hji) w z
        rw [he]
        exact hc'
    have h := scarce_exists (P := Q) (D := b) (n := a i)
      (fun c (w : ι → Bool → α) => H i c (w i c)) hbit
    rw [Fintype.card_bool] at h
    exact h
  apply hu.restrictEvent
  intro w _ hw
  rw [hits_counted]
  exact hw

theorem two_cell_tail (P : (ι → Bool → α) → Prop) (base : α)
    (T : ι → Prop) (L H : ι → Bool → α → Prop)
    {a b d : ℕ} (hb : 0 < b) (hm : tally T * (2 * a) ≤ d * b)
    (localBound : ∀ i, T i → ∀ c, Scarce (L i c) b a (H i c))
    (valid : ∀ w, P w → ∀ i, T i → ∀ c, L i c (w i c))
    (keep : ∀ w, P w → ∀ i, T i → ∀ c z, L i c z →
      P ((Slot.cell i c).put w z)) :
    Scarce P (2 ^ d) 1 (fun w => 3 * d ≤
      tally (fun i => T i ∧ ∃ c, H i c (w i c))) := by
  apply two_cell_weighted P base T L H (fun _ => a) hb _ localBound valid keep
  rw [Finset.sum_const, smul_eq_mul]
  exact hm

end TwoCells

namespace Plan

variable {I L : Type*} [Fintype I] [Fintype L] [Fintype (I ≃ L)] (A : Plan I L)

/-- A dyadic upper tail for intersections with an arbitrary fixed
    label set. All observed positions are included in the capacity. -/
theorem intersection_tail {D : I → Prop} {P : (I ≃ L) → Prop}
    {s d : ℕ} (h : A.Stable D P) (T : I → Prop) (H : L → Prop)
    (hc : A.Capacity (fun j => D j ∨ T j) s) (hs : 0 < s)
    (hd : ∀ i, T i → ¬D i) (hm : tally T * tally H ≤ d * s) :
    Scarce P (2 ^ d) 1 (fun σ => 3 * d ≤ tally (fun i => T i ∧ H (σ i))) := by
  let E : I → (I ≃ L) → Prop := fun i σ => H (σ i)
  have hu : Scarce P (2 ^ d) 1 (fun σ => 3 * d ≤ hits E (counted T) σ) := by
    apply scarce_upper_const P E (counted T) hs hm
    intro i hi u hu hn
    let F : I → Prop := fun j => D j ∨ j ∈ u
    have hf : A.Stable F (prior P E u) :=
      A.stable_observe h (fun j => j ∈ u) (fun _ b => H b)
    have hcap : A.Capacity F s := by
      apply A.capacity_mono hc _ le_rfl
      intro j hj
      exact hj.elim Or.inl (fun he => Or.inr (mem_counted.mp (hu he)))
    have hne : ¬F i := fun he => he.elim (hd i (mem_counted.mp hi)) hn
    exact A.upper_match hf hcap hne H
  apply hu.restrictEvent
  intro σ _ hσ
  rw [hits_counted]
  exact hσ

end Plan

end Sampling

namespace Base

open Sampling

variable {F : Type*} [Field F] [Fintype F] {S : Set F}

def Touch (x : Layer S) (l : Label S) : Prop := (layerGraph S).Adj x (port l)

theorem touch_count (x : Layer S) : tally (Touch x) ≤ Fintype.card F := by
  have he : counted (Touch x) = neighbors x := by
    ext j
    rw [mem_counted, mem_neighbors]
    rfl
  rw [tally_counted, he]
  exact (neighbor_bounds x).2

theorem near_touch (σ : Bool → Label S ≃ Label S) (x : Vertex S) (j : Label S) :
    j ∈ near σ x ↔ Touch x.2 (σ x.1 j) := by
  rw [mem_near, boundary, adj_node_iff]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem near_size (σ : Bool → Label S ≃ Label S) (x : Vertex S) :
    tally (fun j => j ∈ near σ x) ≤ Fintype.card F := by
  rw [near_tally]
  exact (near_bounds σ x).2

/-- A nondiagonal short scalar transition is an actual adjacency in
    at least one of the two independent layers. -/
theorem link_layer {σ : LayerArray S} {l i j : Label S} (hij : i ≠ j)
    (h : (scalarJoin σ).Link 2 l i j) :
    ∃ b, reservedNear (σ l b i) (σ l b j) := by
  obtain ⟨m, hm, p⟩ := h
  change Walk (scalarGraph (σ l)).Adj (.inl i) (.inl j) m at p
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exact (hij (Sum.inl.inj (Walk.zero_iff.mp p))).elim
  obtain ⟨x, hx, hj⟩ := (scalar_adj_label_iff (σ l)).mp (Walk.one_iff.mp p)
  have he : x.2 = port (σ l x.1 i) :=
    congrArg Prod.snd (eq_boundary_of_collapse (σ l) hx)
  have ht := (near_touch (σ l) x j).mp hj
  rw [he] at ht
  exact ⟨x.1, ht⟩

theorem layer_stable (U : Label S → Label S → Prop) (l : Label S) :
    (shortPlan (U l) (reservedNear l)).Stable (fun i => l = i)
      (LayerPlacement U l) := by
  let A := shortPlan (U l) (reservedNear l)
  have hf : ∀ τ, LayerPlacement U l τ → A.Fits τ := by
    intro τ h k
    exact Or.inl ⟨True.intro, h.2 k⟩
  refine ⟨hf, ?_⟩
  intro τ hp i j hi hj h₁ h₂
  have hn := A.fits_switch (hf τ hp) h₁ h₂
  refine ⟨?_, fun k hk => A.allows_short (hn k) hk⟩
  rw [switch_other hi hj]
  exact hp.1

/-- A common denominator for all the match tests in a base layer. -/
def slack (S : Set F) : ℕ := Fintype.card (Label S) / 16

structure LayerRoom (U : Label S → Label S → Prop) : Prop where
  capacity : ∀ i D, tally D ≤ Fintype.card (Label S) / 12 →
    (shortPlan (U i) (reservedNear i)).Capacity D (slack S)
  limit : Fintype.card F + 3 ≤ Fintype.card (Label S) / 12
  positive : 0 < slack S
  mass : Fintype.card F * Fintype.card F ≤ 96 * slack S

theorem layer_room {U : Label S → Label S → Prop}
    (hU : ∀ i, Fintype.card (Label S) / 3 ≤ tally (U i))
    (hq : 64 ≤ Fintype.card F)
    (hp : Fintype.card ↥S = Fintype.card F / 2) :
    LayerRoom U := by
  have hk : 32 * Fintype.card F ≤ Fintype.card (Label S) := by
    rw [label_card]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsq : Fintype.card F * Fintype.card F ≤ 3 * Fintype.card (Label S) := by
    rw [label_card, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  constructor
  · intro i D hd
    exact layer_capacity U hU (by omega) hp i D hd
  · omega
  · unfold slack
    omega
  · unfold slack
    omega

theorem LayerRoom.mean {U : Label S → Label S → Prop} (h : LayerRoom U)
    {m t d : ℕ} (hm : m ≤ Fintype.card F) (hd : 192 * t ≤ d) :
    m * (2 * (t * Fintype.card F)) ≤ d * slack S := by
  calc
    _ ≤ Fintype.card F * (2 * (t * Fintype.card F)) := Nat.mul_le_mul_right _ hm
    _ = 2 * t * (Fintype.card F * Fintype.card F) := by ring
    _ ≤ 2 * t * (96 * slack S) := Nat.mul_le_mul_left _ h.mass
    _ = 192 * t * slack S := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hd

section SingleLayer

variable [Fintype (LayerPerm S)] {U : Label S → Label S → Prop}

/-- A pinned source or a previously revealed source can be used.
    Only the tested destination must be distinct from both. -/
theorem layer_link_upper (hr : LayerRoom U)
    {l i j : Label S} (hlj : l ≠ j) (hij : i ≠ j) :
    Scarce (LayerPlacement U l) (slack S) (Fintype.card F)
      (fun τ => reservedNear (τ i) (τ j)) := by
  let D : Label S → Prop := fun k => l = k ∨ i = k
  let A := shortPlan (U l) (reservedNear l)
  have hD : tally D ≤ 2 :=
    (tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq l) (tally_index_eq i))
  have hc : A.Capacity D (slack S) := hr.capacity l D
    (hD.trans ((show 2 ≤ Fintype.card F + 3 by omega).trans hr.limit))
  have hj : ¬D j := fun h => h.elim hlj hij
  unfold Scarce
  apply combine_slices (fun τ : LayerPerm S => τ i)
  intro z
  have h := A.upper_match (link_stable U l i z) hc hj (reservedNear z)
  refine le_trans (Nat.mul_le_mul_right _ (tally_mono ?_))
    (h.trans (Nat.mul_le_mul_left _ (reserved_near_count z)))
  rintro τ ⟨⟨hp, he⟩, hz⟩
  rw [hz] at he
  exact ⟨⟨hp, hz⟩, he⟩

/-- An arbitrary small mask of positions, even one containing the
    reserved position, meets a fixed neighbor row in few places. -/
theorem layer_intersection (hr : LayerRoom U) {d : ℕ} (hd : 96 ≤ d)
    (i : Label S) (x : Layer S) (T : Label S → Prop)
    (ht : tally T ≤ Fintype.card F) :
    Scarce (LayerPlacement U i) (2 ^ d) 1
      (fun τ => 1 + 3 * d < tally (fun j => T j ∧ Touch x (τ j))) := by
  let A := shortPlan (U i) (reservedNear i)
  let E : Label S → Prop := fun j => T j ∧ i ≠ j
  have he : tally E ≤ Fintype.card F := (tally_mono (P := E) (Q := T)
    (fun _ h => h.1)).trans ht
  have hc : A.Capacity (fun j => i = j ∨ E j) (slack S) := by
    apply hr.capacity
    have h := (tally_or_le (fun j => i = j) E).trans
      (Nat.add_le_add (tally_index_eq i) he)
    exact h.trans ((show 1 + Fintype.card F ≤ Fintype.card F + 3 by omega).trans hr.limit)
  have hm : tally E * tally (Touch x) ≤ d * slack S :=
    (Nat.mul_le_mul he (touch_count x)).trans
      (hr.mass.trans (Nat.mul_le_mul_right _ hd))
  have h := A.intersection_tail (layer_stable U i) E (Touch x) hc hr.positive
    (fun _ hj => hj.2) hm
  apply h.restrictEvent
  intro τ _ hbad
  have hs : ∀ j, T j ∧ Touch x (τ j) → i = j ∨ (E j ∧ Touch x (τ j)) := by
    rintro j ⟨hj, ha⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr ⟨⟨hj, hij⟩, ha⟩
  have hu := (tally_mono hs).trans ((tally_or_le _ _).trans
    (Nat.add_le_add (tally_index_eq i) le_rfl))
  omega

end SingleLayer

section ArrayTails

variable [Fintype (LayerPerm S)] [Fintype (LayerArray S)]
variable {U : Label S → Label S → Prop}

/-- Cross-child and opposite-layer intersections, by changing just
    one layer while the other neighbor list stays fixed. -/
theorem cross_tail (hr : LayerRoom U) {d : ℕ} (hd : 96 ≤ d)
    (g : Label S) (y : Vertex S) (i : Label S) (w : Vertex S)
    (hdiff : i ≠ g ∨ w.1 ≠ y.1) :
    Scarce (Admissible U) (2 ^ d) 1 (fun σ =>
      1 + 3 * d < tally (fun j => j ∈ near (σ g) y ∧ j ∈ near (σ i) w)) := by
  let s := Slot.cell (α := LayerPerm S) i w.1
  let H : LayerArray S → LayerPerm S → Prop := fun σ τ =>
    1 + 3 * d < tally (fun j => j ∈ near (σ g) y ∧ Touch w.2 (τ j))
  apply s.local_bad (Equiv.refl _) (LayerPlacement U i) H
  · intro σ hσ
    exact hσ i w.1
  · intro σ hσ τ ht
    exact admissible_change hσ ht w.1
  · intro σ _
    exact layer_intersection hr hd i w.2 _ (near_size (σ g) y)
  · intro σ _ τ _ he
    have hg : s.put σ τ g y.1 = σ g y.1 :=
      Slot.cell_other (hdiff.imp Ne.symm Ne.symm) σ τ
    have hi : s.put σ τ i w.1 = τ := Slot.cell_self i w.1 σ τ
    refine lt_of_lt_of_le he (tally_mono ?_)
    intro j hj
    have h₁ := (near_touch _ y j).mp hj.1
    have h₂ := (near_touch _ w j).mp hj.2
    rw [hg] at h₁
    rw [hi] at h₂
    exact ⟨(near_touch _ y j).mpr h₁, h₂⟩

/-- Fix a set of possible entrance labels for every destination. The
    bound charges the union over those labels and both input layers.
    Positions equal to the destination itself are excluded. -/
theorem incoming_fixed (hr : LayerRoom U)
    (P : LayerArray S → Prop) (T : Label S → Prop)
    (L : Label S → Label S → Prop) {m d : ℕ}
    (hd : 192 * m ≤ d) (ht : tally T ≤ Fintype.card F)
    (hl : ∀ j, T j → tally (L j) ≤ m)
    (valid : ∀ σ, P σ → Admissible U σ)
    (keep : ∀ σ, P σ → ∀ j, T j → ∀ b τ, LayerPlacement U j τ →
      P ((Slot.cell j b).put σ τ)) :
    Scarce P (2 ^ d) 1 (fun σ => 3 * d ≤ tally (fun j =>
      T j ∧ ∃ l, L j l ∧ l ≠ j ∧ (scalarJoin σ).InShort 2 l j)) := by
  let H : Label S → Bool → LayerPerm S → Prop :=
    fun j _ τ => ∃ l, L j l ∧ l ≠ j ∧ reservedNear (τ j) (τ l)
  have hlocal : ∀ j, T j → ∀ b, Scarce (LayerPlacement U j) (slack S)
      (m * Fintype.card F) (H j b) := by
    intro j hj b
    have h := scarce_mask (P := LayerPlacement U j) (D := slack S)
      (n := Fintype.card F) (L j)
      (fun l τ => l ≠ j ∧ reservedNear (τ j) (τ l)) (by
        intro l _
        by_cases hlj : l = j
        · exact scarce_impossible (fun _ _ hh => hh.1 hlj)
        · apply (layer_link_upper hr (l := j) (Ne.symm hlj) (Ne.symm hlj)).restrictEvent
          exact fun _ _ hh => hh.2)
    exact h.weaken le_rfl (Nat.mul_le_mul_right _ (hl j hj))
  have hu := two_cell_tail P (Equiv.refl _) T (fun j _ => LayerPlacement U j) H
    hr.positive (hr.mean ht hd) hlocal (fun σ hσ j _ b => valid σ hσ j b) keep
  apply hu.restrictEvent
  intro σ _ hs
  refine hs.trans (tally_mono ?_)
  rintro j ⟨hj, l, hl', hlj, hin⟩
  have hx : ∃ b, reservedNear (σ j b j) (σ j b l) :=
    link_layer (σ := σ) (l := j) (Ne.symm hlj) hin
  obtain ⟨b, hb⟩ := hx
  exact ⟨hj, b, l, hl', hlj, hb⟩

/-- The mask and the entrance sets may themselves be observations of
    the array, provided they are unchanged by resampling any tested
    destination. We condition on their joint value. -/
theorem incoming_adaptive (hr : LayerRoom U)
    (T : LayerArray S → Label S → Prop)
    (L : LayerArray S → Label S → Label S → Prop) {m d : ℕ}
    (hd : 192 * m ≤ d)
    (ht : ∀ σ, tally (T σ) ≤ Fintype.card F)
    (hl : ∀ σ j, T σ j → tally (L σ j) ≤ m)
    (stable : ∀ σ j, T σ j → ∀ b τ,
      T ((Slot.cell j b).put σ τ) = T σ ∧ L ((Slot.cell j b).put σ τ) = L σ) :
    Scarce (Admissible U) (2 ^ d) 1 (fun σ => 3 * d ≤ tally (fun j =>
      T σ j ∧ ∃ l, L σ j l ∧ l ≠ j ∧ (scalarJoin σ).InShort 2 l j)) := by
  let f := fun σ => (T σ, L σ)
  apply scarce_fibers f
  intro σ _
  let P : LayerArray S → Prop := fun v => Admissible U v ∧ f v = f σ
  have he : ∀ v, P v → T v = T σ ∧ L v = L σ := by
    intro v hv
    exact ⟨congrArg Prod.fst hv.2, congrArg Prod.snd hv.2⟩
  have keep : ∀ v, P v → ∀ j, T σ j → ∀ b τ, LayerPlacement U j τ →
      P ((Slot.cell j b).put v τ) := by
    intro v hv j hj b τ ht'
    have hj' : T v j := by rw [(he v hv).1]; exact hj
    obtain ⟨h₁, h₂⟩ := stable v j hj' b τ
    refine ⟨admissible_change hv.1 ht' b, Eq.trans ?_ hv.2⟩
    exact Prod.ext h₁ h₂
  have hu := incoming_fixed hr P (T σ) (L σ) hd (ht σ) (hl σ)
    (fun _ h => h.1) keep
  apply hu.restrictEvent
  intro v hv hb
  rw [(he v hv).1, (he v hv).2] at hb
  exact hb

/-- Intersections of any one list with the incoming short positions.
    The list's own child and the diagonal cost at most two positions. -/
theorem last_tail (hr : LayerRoom U) {d : ℕ} (hd : 192 ≤ d)
    (g : Label S) (y : Vertex S) (i : Label S) :
    Scarce (Admissible U) (2 ^ d) 1 (fun σ =>
      2 + 3 * d < tally (fun j => j ∈ near (σ g) y ∧
        (scalarJoin σ).InShort 2 i j)) := by
  let T : LayerArray S → Label S → Prop := fun σ j => j ∈ near (σ g) y ∧ g ≠ j
  let L : LayerArray S → Label S → Label S → Prop := fun _ _ l => i = l
  have ht : ∀ σ, tally (T σ) ≤ Fintype.card F := by
    intro σ
    refine le_trans (tally_mono ?_) (near_size (σ g) y)
    exact fun _ h => h.1
  have h := incoming_adaptive hr T L (m := 1) (d := d) (by omega) ht
    (fun _ _ _ => tally_index_eq i) (by
      intro σ j hj b τ
      refine ⟨?_, rfl⟩
      have he : (Slot.cell j b).put σ τ g = σ g := by
        funext c
        exact Slot.cell_other (Or.inl hj.2) σ τ
      unfold T
      rw [he])
  apply h.restrictEvent
  intro σ _ hb
  let E : Label S → Prop := fun j =>
    T σ j ∧ ∃ l, L σ j l ∧ l ≠ j ∧ (scalarJoin σ).InShort 2 l j
  have hsub : ∀ j, j ∈ near (σ g) y ∧ (scalarJoin σ).InShort 2 i j →
      g = j ∨ i = j ∨ E j := by
    rintro j ⟨hj, hn⟩
    by_cases hgj : g = j
    · exact Or.inl hgj
    by_cases hij : i = j
    · exact Or.inr (Or.inl hij)
    exact Or.inr (Or.inr ⟨⟨hj, hgj⟩, i, rfl, hij, hn⟩)
  have hu := (tally_mono hsub).trans ((tally_or_le _ _).trans
    (Nat.add_le_add (tally_index_eq g)
      ((tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq i) le_rfl))))
  change 3 * d ≤ tally E
  omega

end ArrayTails

/-! Candidate intermediate children for a short actual bypass. Their
    definition uses the actual neighbors in the starting layer. -/

def Entrances (i : Label S) (w : Vertex S) (σ : LayerArray S)
    (j l : Label S) : Prop :=
  l ∈ near (σ i) w ∧ l ≠ j ∧ (scalarJoin σ).Link 2 l i j

/-- The first junction of an actual bypass must be an actual adjacent
    port. The diagonal case is charged to that same neighbor list. -/
theorem bypass_entrance {i j : Label S} {w : Vertex S} {σ : LayerArray S}
    (h : (actualJoin σ).actualBypass (scalarJoin σ) 2 i w j)
    (hn : j ∉ near (σ i) w) :
    ∃ l, Entrances i w σ j l ∧ l ≠ j ∧ (scalarJoin σ).InShort 2 l j := by
  obtain ⟨l, b, e, hm, hf⟩ := h
  change (graph S).Adj w (boundary (σ i) b l) at e
  have hb : w.1 = b := (adj_node_iff.mp e).1
  subst b
  have hl := (mem_near (σ i)).mpr e
  have hlj : l ≠ j := by
    intro he
    subst l
    exact hn hl
  exact ⟨l, ⟨hl, hlj, hm⟩, hlj, hf⟩

/-- Resampling a destination outside the first-neighbor list changes
    none of the entrance sets, even those for the other destinations. -/
theorem entrances_fixed (i : Label S) (w : Vertex S) (σ : LayerArray S)
    {j : Label S} (hij : i ≠ j) (hn : j ∉ near (σ i) w)
    (b : Bool) (τ : LayerPerm S) :
    Entrances i w ((Slot.cell j b).put σ τ) = Entrances i w σ := by
  have hi : (Slot.cell j b).put σ τ i = σ i := by
    funext c
    exact Slot.cell_other (Or.inl hij) σ τ
  funext k l
  apply propext
  unfold Entrances
  rw [hi]
  by_cases hl : l ∈ near (σ i) w
  · have hlj : l ≠ j := by
      intro he
      subst l
      exact hn hl
    have he : (Slot.cell j b).put σ τ l = σ l := by
      funext c
      exact Slot.cell_other (Or.inl hlj) σ τ
    have hlink : (scalarJoin ((Slot.cell j b).put σ τ)).Link 2 l i k =
        (scalarJoin σ).Link 2 l i k := by
      change Shorter (scalarGraph ((Slot.cell j b).put σ τ l)) 2 (.inl i) (.inl k) =
        Shorter (scalarGraph (σ l)) 2 (.inl i) (.inl k)
      rw [he]
    rw [hlink]
  · exact ⟨fun h => (hl h.1).elim, fun h => (hl h.1).elim⟩

def Testable (g : Label S) (y : Vertex S) (i : Label S) (w : Vertex S)
    (m : ℕ) (σ : LayerArray S) (j : Label S) : Prop :=
  j ∈ near (σ g) y ∧ g ≠ j ∧ i ≠ j ∧ j ∉ near (σ i) w ∧
    tally (Entrances i w σ j) ≤ m

theorem testable_fixed (g : Label S) (y : Vertex S) (i : Label S) (w : Vertex S)
    (m : ℕ) (σ : LayerArray S) (j : Label S) (hj : Testable g y i w m σ j)
    (b : Bool) (τ : LayerPerm S) :
    Testable g y i w m ((Slot.cell j b).put σ τ) = Testable g y i w m σ ∧
    Entrances i w ((Slot.cell j b).put σ τ) = Entrances i w σ := by
  have hg : (Slot.cell j b).put σ τ g = σ g := by
    funext c
    exact Slot.cell_other (Or.inl hj.2.1) σ τ
  have hi : (Slot.cell j b).put σ τ i = σ i := by
    funext c
    exact Slot.cell_other (Or.inl hj.2.2.1) σ τ
  have he := entrances_fixed i w σ hj.2.2.1 hj.2.2.2.1 b τ
  refine ⟨?_, he⟩
  funext k
  unfold Testable
  rw [hg, hi, he]

section BypassTails

variable [Fintype (LayerPerm S)] [Fintype (LayerArray S)]
variable {U : Label S → Label S → Prop}

/-- Conditional on the starting row, every other candidate child
    contributes an adjacency test on two specified, distinct positions.
    The possible candidate equal to the starting row costs one. -/
theorem entrance_tail (hr : LayerRoom U) {d : ℕ} (hd : 192 ≤ d)
    (i : Label S) (w : Vertex S) (j : Label S) (hij : i ≠ j) :
    Scarce (Admissible U) (2 ^ d) 1
      (fun σ => 1 + 3 * d < tally (Entrances i w σ j)) := by
  apply scarce_fibers (fun σ : LayerArray S => σ i)
  intro σ _
  let P : LayerArray S → Prop := fun v => Admissible U v ∧ v i = σ i
  let T : Label S → Prop := fun l => l ∈ near (σ i) w ∧ i ≠ l ∧ l ≠ j
  let H : Label S → Bool → LayerPerm S → Prop :=
    fun _ _ τ => reservedNear (τ i) (τ j)
  have ht : tally T ≤ Fintype.card F := by
    refine le_trans (tally_mono ?_) (near_size (σ i) w)
    exact fun _ h => h.1
  have hm : tally T * (2 * Fintype.card F) ≤ d * slack S := by
    simpa only [Nat.one_mul] using hr.mean (t := 1) (d := d) ht (by omega)
  have hlocal : ∀ l, T l → ∀ c,
      Scarce (LayerPlacement U l) (slack S) (Fintype.card F) (H l c) :=
    fun _ hl _ => layer_link_upper hr hl.2.2 hij
  have hkeep : ∀ v, P v → ∀ l, T l → ∀ b τ, LayerPlacement U l τ →
      P ((Slot.cell l b).put v τ) := by
    intro v hv l hl b τ hτ
    refine ⟨admissible_change hv.1 hτ b, ?_⟩
    funext c
    rw [Slot.cell_other (Or.inl hl.2.1), hv.2]
  have hu := two_cell_tail P (Equiv.refl _) T (fun l _ => LayerPlacement U l)
    H hr.positive hm hlocal (fun v hv l _ b => hv.1 l b) hkeep
  apply hu.restrictEvent
  intro v hv hb
  let E : Label S → Prop := fun l => T l ∧ ∃ c, H l c (v l c)
  have hsub : ∀ l, Entrances i w v j l → i = l ∨ E l := by
    rintro l ⟨hl, hlj, he⟩
    by_cases hil : i = l
    · exact Or.inl hil
    rw [hv.2] at hl
    exact Or.inr ⟨⟨hl, hil, hlj⟩, link_layer (σ := v) (l := l) hij he⟩
  have hc := (tally_mono hsub).trans ((tally_or_le _ _).trans
    (Nat.add_le_add (tally_index_eq i) le_rfl))
  change 3 * d ≤ tally E
  omega

/-- Final shortness, restricted to destinations whose entrance set is
    small. No conditioning on a global success event is used. -/
theorem bypass_final_tail (hr : LayerRoom U) (d : ℕ)
    (g : Label S) (y : Vertex S) (i : Label S) (w : Vertex S) :
    Scarce (Admissible U) (2 ^ d) 1 (fun σ =>
      3 * (192 * (1 + 3 * d)) ≤ tally (fun j =>
        Testable g y i w (1 + 3 * d) σ j ∧
          (actualJoin σ).actualBypass (scalarJoin σ) 2 i w j)) := by
  let T := Testable g y i w (1 + 3 * d)
  have ht : ∀ σ, tally (T σ) ≤ Fintype.card F := by
    intro σ
    refine le_trans (tally_mono ?_) (near_size (σ g) y)
    exact fun _ h => h.1
  have hu := incoming_adaptive hr T (Entrances i w)
    (m := 1 + 3 * d) le_rfl ht (fun _ _ h => h.2.2.2.2)
    (testable_fixed g y i w (1 + 3 * d))
  have hpow : 2 ^ d ≤ (2 : ℕ) ^ (192 * (1 + 3 * d)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  apply (hu.weaken hpow le_rfl).restrictEvent
  intro σ _ hs
  refine hs.trans (tally_mono ?_)
  rintro j ⟨hj, hb⟩
  exact ⟨hj, bypass_entrance hb hj.2.2.2.1⟩

end BypassTails

/-- The only possible sources of additional bypass hits are the two
    named children and the direct intersection. -/
theorem bypass_from_tests {d : ℕ} (hd : 192 ≤ d)
    (g : Label S) (y : Vertex S) (i : Label S) (w : Vertex S) (σ : LayerArray S)
    (hc : tally (fun j => j ∈ near (σ g) y ∧ j ∈ near (σ i) w) ≤ 1 + 3 * d)
    (he : ∀ j, i ≠ j → tally (Entrances i w σ j) ≤ 1 + 3 * d)
    (hf : tally (fun j => Testable g y i w (1 + 3 * d) σ j ∧
      (actualJoin σ).actualBypass (scalarJoin σ) 2 i w j) <
        3 * (192 * (1 + 3 * d))) :
    tally (fun j => j ∈ near (σ g) y ∧
      (actualJoin σ).actualBypass (scalarJoin σ) 2 i w j) ≤ 4096 * d := by
  let B := (actualJoin σ).actualBypass (scalarJoin σ) 2 i w
  let T := Testable g y i w (1 + 3 * d) σ
  have hsub : ∀ j, j ∈ near (σ g) y ∧ B j →
      (g = j ∨ i = j) ∨ (j ∈ near (σ g) y ∧ j ∈ near (σ i) w) ∨ (T j ∧ B j) := by
    rintro j ⟨hj, hb⟩
    by_cases hgj : g = j
    · exact Or.inl (Or.inl hgj)
    by_cases hij : i = j
    · exact Or.inl (Or.inr hij)
    by_cases hw : j ∈ near (σ i) w
    · exact Or.inr (Or.inl ⟨hj, hw⟩)
    exact Or.inr (Or.inr ⟨⟨hj, hgj, hij, hw, he j hij⟩, hb⟩)
  have hu := (tally_mono hsub).trans ((tally_or_le _ _).trans
    (Nat.add_le_add ((tally_or_le _ _).trans
      (Nat.add_le_add (tally_index_eq g) (tally_index_eq i)))
      ((tally_or_le _ _).trans (Nat.add_le_add hc hf.le))))
  exact hu.trans (by omega)

/-- All intersection tests for a pair of local representatives.
    The equality exception uses the actual quotient. -/
def PairTests (d : ℕ) (g : Label S) (y : Vertex S)
    (i : Label S) (w : Vertex S) (σ : LayerArray S) : Prop :=
  (i ≠ g ∨ w.1 ≠ y.1 →
    tally (fun j => j ∈ near (σ g) y ∧ j ∈ near (σ i) w) ≤ 1 + 3 * d) ∧
  tally (fun j => j ∈ near (σ g) y ∧ (scalarJoin σ).InShort 2 i j) ≤
    2 + 3 * d ∧
  ((actualJoin σ).inc i w ≠ (actualJoin σ).inc g y →
    tally (fun j => j ∈ near (σ g) y ∧
      (actualJoin σ).actualBypass (scalarJoin σ) 2 i w j) ≤ 4096 * d)

def AllPairs (d : ℕ) (σ : LayerArray S) : Prop :=
  ∀ g y i w, PairTests d g y i w σ

section JoinedTails

variable [Fintype (LayerPerm S)] [Fintype (LayerArray S)]
variable {U : Label S → Label S → Prop}

theorem pair_tail (hr : LayerRoom U) {d : ℕ} (hd : 192 ≤ d)
    (g : Label S) (y : Vertex S) (i : Label S) (w : Vertex S) :
    Scarce (Admissible U) (2 ^ d) (Fintype.card (Label S) + 3)
      (fun σ => ¬PairTests d g y i w σ) := by
  let C : LayerArray S → Prop := fun σ =>
    (i ≠ g ∨ w.1 ≠ y.1) ∧
      1 + 3 * d < tally (fun j => j ∈ near (σ g) y ∧ j ∈ near (σ i) w)
  let E : Label S → LayerArray S → Prop := fun j σ =>
    i ≠ j ∧ 1 + 3 * d < tally (Entrances i w σ j)
  have hC : Scarce (Admissible U) (2 ^ d) 1 C := by
    by_cases h : i ≠ g ∨ w.1 ≠ y.1
    · exact (cross_tail hr (by omega : 96 ≤ d) g y i w h).restrictEvent
        (fun _ _ hc => hc.2)
    · exact scarce_impossible (fun _ _ hc => h hc.1)
  have hE : ∀ j, Scarce (Admissible U) (2 ^ d) 1 (E j) := by
    intro j
    by_cases hij : i = j
    · exact scarce_impossible (fun _ _ he => he.1 hij)
    · exact (entrance_tail hr hd i w j hij).restrictEvent (fun _ _ he => he.2)
  have hu := (scarce_exists E hE).union
    (hC.union ((last_tail hr hd g y i).union (bypass_final_tail hr d g y i w)))
  apply (hu.weaken le_rfl (by omega : Fintype.card (Label S) * 1 +
    (1 + (1 + 1)) ≤ Fintype.card (Label S) + 3)).restrictEvent
  intro σ _ hbad
  by_contra hn
  have hcross : i ≠ g ∨ w.1 ≠ y.1 →
      tally (fun j => j ∈ near (σ g) y ∧ j ∈ near (σ i) w) ≤ 1 + 3 * d := by
    intro hdif
    exact le_of_not_gt (fun h => hn (Or.inr (Or.inl ⟨hdif, h⟩)))
  apply hbad
  refine ⟨hcross, le_of_not_gt (fun h => hn (Or.inr (Or.inr (Or.inl h)))), ?_⟩
  intro hne
  apply bypass_from_tests hd g y i w σ
  · by_cases hi : i = g
    · subst i
      by_cases hb : w.1 = y.1
      · have hyw : y ≠ w := by
          intro he
          subst w
          exact hne rfl
        exact Nat.le_trans (near_inter_tally (σ g) hb.symm hyw)
          (le_add_of_nonneg_right (Nat.zero_le (3 * d)))
      · exact hcross (Or.inr hb)
    · exact hcross (Or.inl hi)
  · intro j hij
    exact le_of_not_gt (fun h => hn (Or.inl ⟨j, hij, h⟩))
  · exact lt_of_not_ge (fun h => hn (Or.inr (Or.inr (Or.inr h))))

theorem all_pairs_tail (hr : LayerRoom U) {d : ℕ} (hd : 192 ≤ d) :
    let k := Fintype.card (Label S)
    let n := Fintype.card (Vertex S)
    Scarce (Admissible U) (2 ^ d) (k * (n * (k * (n * (k + 3)))))
      (fun σ => ¬AllPairs d σ) := by
  let H := PairTests (S := S) d
  have h₁ := fun g y i => scarce_forall (H g y i) (pair_tail hr hd g y i)
  have h₂ := fun g y => scarce_forall (fun i σ => ∀ w, H g y i w σ) (h₁ g y)
  have h₃ := fun g => scarce_forall (fun y σ => ∀ i w, H g y i w σ) (h₂ g)
  exact scarce_forall (fun g σ => ∀ y i w, H g y i w σ) h₃

end JoinedTails

/-- Polynomial cost of the union bound. The factor 8 times flexCost
    reserves half of the total error allowance for retention. -/
theorem pair_cost (S : Set F) (hq : 65537 ≤ Fintype.card F) :
    let q := Fintype.card F
    let k := Fintype.card (Label S)
    let n := Fintype.card (Vertex S)
    k * (n * (k * (n * (k + 3)))) * (8 * flexCost) ≤ q ^ 18 := by
  let q := Fintype.card F
  let k := Fintype.card (Label S)
  let n := Fintype.card (Vertex S)
  have hp : Fintype.card ↥S ≤ q :=
    Fintype.card_le_of_injective (fun a : ↥S => a.val) Subtype.val_injective
  have hq' : 65537 ≤ q := hq
  have hk : k ≤ q ^ 2 := by
    unfold k
    rw [label_card, pow_two]
    exact Nat.mul_le_mul_right q hp
  have hq2 : q ≤ q ^ 2 := le_power_of_positive (by omega) (by omega)
  have hn : n ≤ q ^ 4 := by
    have he : n = 2 * (q ^ 2 + Fintype.card ↥S) := by
      rw [pow_two]
      exact vertex_card S
    calc
      _ ≤ 4 * q ^ 2 := by omega
      _ ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hk' : k + 3 ≤ q ^ 3 := by
    calc
      _ ≤ 2 * q ^ 2 := by omega
      _ ≤ q * q ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hc : 8 * flexCost ≤ q ^ 3 := by
    calc
      _ ≤ q * (q * q) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hq' hq')
      _ = _ := by ring
  calc
    _ ≤ q ^ 2 * (q ^ 4 * (q ^ 2 * (q ^ 4 * q ^ 3))) * q ^ 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul hk (Nat.mul_le_mul hn
        (Nat.mul_le_mul hk (Nat.mul_le_mul hn hk')))) hc
    _ = _ := by ring

/-- At every sufficiently large scale, the three families of
    intersection estimates fit inside half the available error budget. -/
theorem all_pairs_budget [Fintype (LayerPerm S)] [Fintype (LayerArray S)]
    {U : Label S → Label S → Prop} (hr : LayerRoom U)
    {d : ℕ} (hd : 192 ≤ d) (hq : 65537 ≤ Fintype.card F)
    (hsize : Fintype.card F ^ 18 < 2 ^ d) (hpos : 0 < tally (Admissible U)) :
    tally (fun σ => Admissible U σ ∧ ¬AllPairs d σ) * (8 * flexCost) <
      tally (Admissible U) := by
  let n := Fintype.card (Vertex S)
  let k := Fintype.card (Label S)
  let c := k * (n * (k * (n * (k + 3))))
  let b := tally (fun σ => Admissible U σ ∧ ¬AllPairs d σ)
  have hu : b * 2 ^ d ≤ tally (Admissible U) * c := all_pairs_tail hr hd
  have hc : c * (8 * flexCost) < 2 ^ d := (pair_cost S hq).trans_lt hsize
  by_contra hn
  have hh : tally (Admissible U) ≤ b * (8 * flexCost) := le_of_not_gt hn
  apply not_lt_of_ge (Nat.mul_le_mul_right (2 ^ d) hh)
  calc
    _ = b * 2 ^ d * (8 * flexCost) := by ring
    _ ≤ tally (Admissible U) * c * (8 * flexCost) :=
      Nat.mul_le_mul_right _ hu
    _ = tally (Admissible U) * (c * (8 * flexCost)) := Nat.mul_assoc _ _ _
    _ < _ := Nat.mul_lt_mul_of_pos_left hc hpos

end Base

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Construction

/-- The chosen dyadic tail scale dominates the entire polynomial
    union bound uniformly over the prime interval. -/
theorem first_tail_room (r : Rates) {l q : ℕ} (hl : 1 ≤ l)
    (hlo : (r.K ^ (l + 2)) ^ 120 ≤ q) (hhi : q ≤ (r.K ^ (l + 2)) ^ 240) :
    let X := r.K ^ (l + 2)
    65537 ≤ q ∧ 192 ≤ X / 4096 ∧ q ^ 18 < 2 ^ (X / 4096) := by
  let X := r.K ^ (l + 2)
  have hk := r.large
  have hk' : 1 ≤ r.K := by omega
  have hsq : 65536 * 65536 ≤ r.K ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hk hk
  have hX : r.K ^ 2 ≤ X := Nat.pow_le_pow_right hk' (by omega)
  have hXq : X ≤ q :=
    (le_power_of_positive (by omega : 1 ≤ X) (show 1 ≤ 120 by omega)).trans hlo
  have hindex : r.K * (l + 2) ≤ 3 * r.K ^ l := by
    have hl' := pow_dominates_index (by omega : 2 ≤ r.K) (l - 1)
    calc
      _ ≤ r.K * (3 * r.K ^ (l - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * r.K ^ (l - 1 + 1) := by rw [pow_succ]; ring
      _ = _ := by rw [Nat.sub_add_cancel hl]
  have hpos : 1 ≤ r.K ^ l := Nat.one_le_pow l r.K (by omega)
  have hd : r.K * (l + 2) * 240 * 18 + 1 ≤ X / 4096 := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 4096)).mpr
    calc
      _ ≤ (3 * r.K ^ l * 240 * 18 + r.K ^ l) * 4096 :=
        Nat.mul_le_mul_right 4096 (Nat.add_le_add
          (Nat.mul_le_mul_right 18 (Nat.mul_le_mul_right 240 hindex)) hpos)
      _ = r.K ^ l * ((3 * 240 * 18 + 1) * 4096) := by ring
      _ ≤ r.K ^ l * (65536 * 65536) :=
        Nat.mul_le_mul_left _ (by norm_num)
      _ ≤ r.K ^ l * r.K ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = X := (pow_add _ _ _).symm
  have hpow : r.K ≤ 2 ^ r.K :=
    (Nat.le_succ _).trans (pow_dominates_index (show 2 ≤ 2 by omega) r.K)
  change 65537 ≤ q ∧ 192 ≤ X / 4096 ∧ q ^ 18 < 2 ^ (X / 4096)
  refine ⟨by omega, by omega, ?_⟩
  calc
    q ^ 18 ≤ ((r.K ^ (l + 2)) ^ 240) ^ 18 := Nat.pow_le_pow_left hhi _
    _ ≤ (((2 ^ r.K) ^ (l + 2)) ^ 240) ^ 18 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left hpow _) _) _
    _ = 2 ^ (r.K * (l + 2) * 240 * 18) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ < 2 ^ (r.K * (l + 2) * 240 * 18 + 1) := by
      rw [pow_succ]
      have hh : 1 ≤ 2 ^ (r.K * (l + 2) * 240 * 18) :=
        Nat.one_le_pow _ 2 (by omega)
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hd

end Construction

namespace Base

open Sampling

variable {F : Type*} [Field F] [Fintype F] {S : Set F}

/-- The number of neighboring positions surviving the scalar detour
    exclusions is the remaining first-assembly test. -/
def Retained (r : Rates) (σ : LayerArray S) : Prop :=
  ∀ g x y, (graph S).Adj x y →
    Fintype.card F / r.seed ≤ tally (initialList σ g x y)

theorem core_of_pairs {r : Rates} {X d : ℕ} {σ : LayerArray S}
    (hd : 192 ≤ d) (hX : 4096 * d ≤ X)
    (h : AllPairs d σ) (hk : Retained r σ) : CoreTests r X (2 + 3 * d) σ := by
  refine ⟨hk, ?_, ?_, ?_⟩
  · intro g y i w hdiff
    exact ((h g y i w).1 hdiff).trans (by omega)
  · intro g y i
    exact (h g y i y).2.1
  · intro g y i w hne
    exact ((h g y i w).2.2 hne).trans hX

section AssemblyChoice

variable [Fintype (LayerPerm S)] [Fintype (LayerArray S)]
variable {U : Label S → Label S → Prop}

theorem admissible_positive
    (hU : ∀ i, Fintype.card (Label S) / 3 ≤ tally (U i))
    (hq : 12 ≤ Fintype.card F) (hp : Fintype.card ↥S = Fintype.card F / 2) :
    0 < tally (Admissible U) := by
  have hex := layer_placement_exists U hU hq hp
  exact tally_pos_of_exists ⟨fun i _ => Classical.choose (hex i),
    fun i _ => Classical.choose_spec (hex i)⟩

/-- Simultaneous first-assembly existence conditional just on
    retention, with half the failure budget available to that test. -/
theorem first_of_rare_retention
    (hU : ∀ i, Fintype.card (Label S) / 3 ≤ tally (U i))
    (hdir : ∀ i j, U i j → ¬U j i)
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    (o : Label S) {r : Rates} {l : ℕ} (hl : 1 ≤ l)
    (hlo : (r.K ^ (l + 2)) ^ 120 ≤ Fintype.card F)
    (hhi : Fintype.card F ≤ (r.K ^ (l + 2)) ^ 240)
    (hseed : 4 * flexCost ≤ r.seed)
    (hbad : tally (fun σ => Admissible U σ ∧ AllPairs (r.K ^ (l + 2) / 4096) σ ∧
      ¬Retained r σ) * (8 * flexCost) < tally (Admissible U)) :
    ∃ σ : LayerArray S, FirstTests r (r.K ^ (l + 2)) σ o := by
  let X := r.K ^ (l + 2)
  let d := X / 4096
  obtain ⟨hq, hd, hs⟩ := Construction.first_tail_room r hl hlo hhi
  have hd' : 192 ≤ d := hd
  have hX : 4096 * d ≤ X := by unfold d; omega
  have hpos := admissible_positive hU (by omega) hp
  have hpairs := all_pairs_budget (layer_room hU (by omega) hp) hd hq hs hpos
  have hsub : ∀ σ, Admissible U σ ∧ ¬CoreTests r X (2 + 3 * d) σ →
      (Admissible U σ ∧ ¬AllPairs d σ) ∨ (Admissible U σ ∧ AllPairs d σ ∧ ¬Retained r σ) := by
    rintro σ ⟨ha, hn⟩
    by_cases he : AllPairs d σ
    · exact Or.inr ⟨ha, he, fun hk => hn (core_of_pairs hd' hX he hk)⟩
    · exact Or.inl ⟨ha, he⟩
  have hc := (tally_mono hsub).trans (tally_or_le _ _)
  apply first_of_rare_core U hU hdir (by omega) hp o (z := 2 + 3 * d)
    hseed (by change 64 * (2 + 3 * d + 1) ≤ X; omega)
  change tally (fun σ => Admissible U σ ∧ ¬CoreTests r X (2 + 3 * d) σ) *
    (4 * flexCost) < tally (Admissible U)
  change tally (fun σ => Admissible U σ ∧ ¬AllPairs d σ) * (8 * flexCost) <
    tally (Admissible U) at hpairs
  have htwice (a : ℕ) : a * (8 * flexCost) = 2 * (a * (4 * flexCost)) := by ring
  change tally (fun σ => Admissible U σ ∧ AllPairs d σ ∧ ¬Retained r σ) *
    (8 * flexCost) < tally (Admissible U) at hbad
  rw [htwice] at hpairs hbad
  refine lt_of_le_of_lt (Nat.mul_le_mul_right (4 * flexCost) hc) ?_
  rw [Nat.add_mul]
  omega

end AssemblyChoice

/-- Simultaneous control of cross-layer intersections, incoming
    shortcuts, actual bypasses, separation and flexibility. -/
theorem first_pair_controls (r : Rates) {l : ℕ} (hl : 1 ≤ l)
    (hlo : (r.K ^ (l + 2)) ^ 120 ≤ Fintype.card F)
    (hhi : Fintype.card F ≤ (r.K ^ (l + 2)) ^ 240)
    (hp : Fintype.card ↥S = Fintype.card F / 2) (o : Label S) :
    ∃ σ : LayerArray S, NoOppositeShortcuts σ ∧
      AllPairs (r.K ^ (l + 2) / 4096) σ ∧
      Fintype.card (Label S) ≤ 4 * flexCost * tally (FlexTrial σ o) := by
  letI : Fintype (LayerPerm S) := Classical.choice (permutations_finite (Label S))
  letI : Fintype (Bool → LayerPerm S) :=
    Classical.choice (arrows_finite (fun _ : Bool => Equiv.refl (Label S)))
  letI : Fintype (LayerArray S) := Classical.choice (arrows_finite
    (fun (_ : Label S) (_ : Bool) => Equiv.refl (Label S)))
  obtain ⟨hq, hd, hs⟩ := Construction.first_tail_room r hl hlo hhi
  have hk : 2 ≤ Fintype.card (Label S) := by
    rw [label_card]
    exact le_trans (show 2 ≤ 1 * Fintype.card F by omega)
      (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨U, hU, hdir⟩ := directed_slots (I := Label S)
    (Fintype.card (Label S) / 3) (by omega)
  have hpos := admissible_positive hU (by omega) hp
  have hb := all_pairs_budget (layer_room hU (by omega) hp) hd hq hs hpos
  have hle : 4 * flexCost ≤ 8 * flexCost := by omega
  obtain ⟨σ, ha, hpair, hf⟩ := choose_flexible U hU (by omega) hp o
    (AllPairs (r.K ^ (l + 2) / 4096))
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hb)
  exact ⟨σ, orientation_of_layer_placements U hdir σ ha, hpair, hf⟩

end Base

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

/-! Retention by successive avoidance. A candidate survives a block
    when all blockers fail. The bound is valid after conditioning on
    failures of earlier candidates, as long as the individual blocker
    estimates remain valid under those observations. -/

namespace Sampling

section Avoidance

variable {Ω ι κ : Type*} [Fintype Ω]

theorem prior_add (P : Ω → Prop) (H : ι → Ω → Prop) (i : ι) (t : Finset ι) :
    prior P H (insert i t) = fun w => prior P H t w ∧ H i w := by
  funext w
  simp [prior, and_left_comm, and_comm]

/-- When the conditional failure probability is at most a/b ≤ 1/2,
    losing the failures costs a factor at most exp(2a/b). -/
theorem one_avoid {P H : Ω → Prop} {a b : ℕ}
    (hb : 0 < b) (ha : 2 * a ≤ b) (h : Scarce P b a H) :
    (tally P : ℝ) ≤ (tally (fun w => P w ∧ ¬H w) : ℝ) *
      Real.exp (2 * (a : ℝ) / (b : ℝ)) := by
  let x := tally (fun w => P w ∧ H w)
  let y := tally (fun w => P w ∧ ¬H w)
  have he : x + y = tally P := tally_split P H
  have h₁ : x * b ≤ x * a + y * a := by
    rw [← Nat.add_mul, he]
    exact h
  have h₂ : 2 * (x * a) ≤ x * b := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 x, Nat.mul_assoc]
    exact Nat.mul_le_mul_left x ha
  have h₃ : x * b ≤ y * (2 * a) := by
    have hh : y * (2 * a) = 2 * (y * a) := by ring
    omega
  have h₄ : (x : ℝ) ≤ (y : ℝ) * (2 * (a : ℝ) / (b : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast h₃
  change (tally P : ℝ) ≤ (y : ℝ) * _
  rw [← he, Nat.cast_add]
  calc
    _ ≤ (y : ℝ) * (2 * (a : ℝ) / (b : ℝ)) + y := add_le_add h₄ le_rfl
    _ = (y : ℝ) * (2 * (a : ℝ) / (b : ℝ) + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)

/-- Even when the sum of the individual upper bounds exceeds one,
    sequential avoidance gives a positive lower bound. -/
theorem avoid_many (P : Ω → Prop) (H : ι → Ω → Prop) (t : Finset ι)
    {a b c : ℕ} (hb : 0 < b) (ha : 2 * a ≤ b)
    (hm : 4 * t.card * a ≤ c * b)
    (hs : ∀ i ∈ t, ∀ u ⊆ t, i ∉ u →
      Scarce (prior P (fun k w => ¬H k w) u) b a (H i)) :
    tally P ≤ tally (prior P (fun k w => ¬H k w) t) * 2 ^ c := by
  let F : ι → Ω → Prop := fun k w => ¬H k w
  let x : ℝ := 2 * (a : ℝ) / (b : ℝ)
  have aux : ∀ s ⊆ t, (tally P : ℝ) ≤
      (tally (prior P F s) : ℝ) * Real.exp ((s.card : ℝ) * x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [prior_empty]
    | @insert i s hi ih =>
      intro hsub
      have hit := hsub (Finset.mem_insert_self _ _)
      have hst : s ⊆ t := fun _ hj => hsub (Finset.mem_insert_of_mem hj)
      have h₁ : (tally (prior P F s) : ℝ) ≤
          (tally (prior P F (insert i s)) : ℝ) * Real.exp x := by
        rw [prior_add]
        exact one_avoid hb ha (hs i hit s hst hi)
      refine (ih hst).trans ((mul_le_mul_of_nonneg_right h₁
        (Real.exp_pos _).le).trans (le_of_eq ?_))
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, Real.exp_add]
      ring
  have hscale : (t.card : ℝ) * x ≤ (c : ℝ) / 2 := by
    unfold x
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hb)]
    have hm' : 4 * (t.card : ℝ) * (a : ℝ) ≤ (c : ℝ) * (b : ℝ) := by
      exact_mod_cast hm
    linarith only [hm']
  have he : (t.card : ℝ) * x ≤ (c : ℝ) * Real.log 2 := by
    refine hscale.trans ?_
    rw [div_eq_mul_inv]
    have hh := half_le_log_two
    rw [one_div] at hh
    exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  have hu := (aux t (fun _ h => h)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Nat.cast_nonneg _))
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hu
  change tally P ≤ tally (prior P F t) * 2 ^ c
  exact_mod_cast hu

/-- Convert a uniform lower mass ratio into an integer lower tail.
    Only observations of failure enter the hypothesis. -/
theorem scarce_lower_const (P : Ω → Prop) (H : ι → Ω → Prop) (t : Finset ι)
    {c d m : ℕ} (hc : 0 < c) (hm : 2 * c * (m + d) ≤ t.card)
    (h : ∀ i ∈ t, ∀ u ⊆ t, i ∉ u →
      tally (prior P (fun j w => ¬H j w) u) ≤
        tally (fun w => prior P (fun j v => ¬H j v) u w ∧ H i w) * c) :
    Scarce P (2 ^ d) 1 (fun w => hits H t w ≤ m) := by
  let p : ℝ := 1 / (c : ℝ)
  have htail := lower_tail P H t (fun _ => p) m (by
    intro i hi u hu hn
    unfold p
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (Nat.cast_pos.mpr hc)]
    exact_mod_cast h i hi u hu hn)
  apply scarce_of_exp htail
  rw [Finset.sum_const, nsmul_eq_mul]
  have hbound : ((m : ℝ) + d) * 2 ≤ (t.card : ℝ) * p := by
    unfold p
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (Nat.cast_pos.mpr hc)]
    have hm' : 2 * (c : ℝ) * ((m : ℝ) + d) ≤ (t.card : ℝ) := by
      exact_mod_cast hm
    linarith only [hm']
  have hlog : Real.log 2 ≤ 1 := by
    have h' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h']
  have hlog' := mul_le_mul_of_nonneg_left hlog
    (add_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg d) : (0 : ℝ) ≤ _)
  linarith only [hbound, hlog']

def survives (L : ι → Finset κ) (B : ι → κ → Ω → Prop) (i : ι) (w : Ω) : Prop :=
  ∀ k ∈ L i, ¬B i k w

/-- Two nested observations. The outer history consists of failed
    candidates, and the inner one consists of already avoided blockers
    for the current candidate. -/
def exposure (P : Ω → Prop) (L : ι → Finset κ) (B : ι → κ → Ω → Prop)
    (t : Finset ι) (i : ι) (u : Finset κ) : Ω → Prop :=
  prior (prior P (fun j w => ¬survives L B j w) t) (fun k w => ¬B i k w) u

theorem survival_tail (P : Ω → Prop) (T : Finset ι)
    (L : ι → Finset κ) (B : ι → κ → Ω → Prop)
    {a b c d m : ℕ} (hb : 0 < b) (ha : 2 * a ≤ b)
    (hm : 2 * 2 ^ c * (m + d) ≤ T.card)
    (ht : ∀ i ∈ T, 4 * (L i).card * a ≤ c * b)
    (hs : ∀ i ∈ T, ∀ t ⊆ T, i ∉ t → ∀ k ∈ L i, ∀ u ⊆ L i, k ∉ u →
      Scarce (exposure P L B t i u) b a (B i k)) :
    Scarce P (2 ^ d) 1 (fun w => hits (survives L B) T w ≤ m) := by
  apply scarce_lower_const P (survives L B) T (pow_pos (by omega : (0 : ℕ) < 2) c) hm
  intro i hi t hsub hn
  exact avoid_many (prior P (fun j w => ¬survives L B j w) t) (B i) (L i)
    hb ha (ht i hi) (hs i hi t hsub hn)

end Avoidance

end Sampling

namespace Base

open Sampling

variable {F : Type*} [Field F] [Fintype F] {S : Set F}
variable {U : Label S → Label S → Prop}

/-- A conditional sample permits changes in the indicated layers
    outside the positions that have already been observed. -/
structure Changeable (U : Label S → Label S → Prop) (P : LayerArray S → Prop)
    (l : Label S) (D : Label S → Prop) : Prop where
  valid : ∀ σ, P σ → Admissible U σ
  pin : D l
  change : ∀ σ, P σ → ∀ b τ, LayerPlacement U l τ → Agrees D τ (σ l b) →
    P ((Slot.cell l b).put σ τ)

theorem Changeable.fix {P : LayerArray S → Prop} {l : Label S}
    {D : Label S → Prop} (h : Changeable U P l D)
    (i : Label S) (hi : D i) (c : Bool) (x : Label S) :
    Changeable U (fun σ => P σ ∧ σ l c i = x) l D := by
  refine ⟨fun σ hσ => h.valid σ hσ.1, h.pin, ?_⟩
  rintro σ ⟨hp, he⟩ b τ ht ha
  refine ⟨h.change σ hp b τ ht ha, ?_⟩
  by_cases hc : c = b
  · subst c
    rw [Slot.cell_self, ha i hi, he]
  · rw [Slot.cell_other (Or.inr hc)]
    exact he

/-- Conditioning the complementary coordinates of a changeable
    event produces a stable event on the observed permutation. -/
theorem Changeable.stable {P : LayerArray S → Prop} {l : Label S}
    {D : Label S → Prop} (h : Changeable U P l D) (b : Bool) (σ : LayerArray S) :
    (shortPlan (U l) (reservedNear l)).Stable D
      (fun τ => P ((Slot.cell l b).put σ τ)) := by
  let s := Slot.cell (α := LayerPerm S) l b
  let A := shortPlan (U l) (reservedNear l)
  have hv : ∀ τ, P (s.put σ τ) → LayerPlacement U l τ := by
    intro τ hp
    have ht := h.valid _ hp l b
    have he : s.put σ τ l b = τ := Slot.cell_self l b σ τ
    rw [he] at ht
    exact ht
  have hf : ∀ τ, P (s.put σ τ) → A.Fits τ := by
    intro τ hp i
    exact Or.inl ⟨True.intro, (hv τ hp).2 i⟩
  refine ⟨hf, ?_⟩
  intro τ hp i j hi hj h₁ h₂
  have hfit := A.fits_switch (hf τ hp) h₁ h₂
  have ha : Agrees D (switchAt i j τ) τ :=
    agrees_switch (fun _ _ => rfl) hi hj
  have hnew : LayerPlacement U l (switchAt i j τ) :=
    ⟨(ha l h.pin).trans (hv τ hp).1, fun k hk => A.allows_short (hfit k) hk⟩
  have he : s.put σ τ l b = τ := Slot.cell_self l b σ τ
  have hw := h.change (s.put σ τ) hp b (switchAt i j τ) hnew (by rw [he]; exact ha)
  change P (s.put (s.put σ τ) (switchAt i j τ)) at hw
  rw [s.put_put] at hw
  exact hw

section ObservedProbabilities

variable [Fintype (LayerPerm S)] [Fintype (LayerArray S)]
variable {P : LayerArray S → Prop} {l : Label S} {D : Label S → Prop}

theorem observed_upper (h : Changeable U P l D) (hr : LayerRoom U)
    (hd : tally D ≤ Fintype.card (Label S) / 12)
    {j : Label S} (hj : ¬D j) (b : Bool) (T : Label S → Prop) :
    Scarce P (slack S) (tally T) (fun σ => T (σ l b j)) := by
  let s := Slot.cell (α := LayerPerm S) l b
  apply s.scarce (Equiv.refl _)
  intro σ _
  have ht := (shortPlan (U l) (reservedNear l)).upper_match
    (h.stable b σ) (hr.capacity l D hd) hj T
  unfold Scarce
  change tally (fun τ => P ((Slot.cell l b).put σ τ) ∧
      T ((Slot.cell l b).put σ τ l b j)) * slack S ≤ _
  simp only [Slot.cell_self]
  exact ht

/-- Upper bound for a link out of any one observed position. -/
theorem observed_link (h : Changeable U P l D) (hr : LayerRoom U)
    (hd : tally D ≤ Fintype.card (Label S) / 12)
    {i j : Label S} (hi : D i) (hj : ¬D j) (b : Bool) :
    Scarce P (slack S) (Fintype.card F)
      (fun σ => reservedNear (σ l b i) (σ l b j)) := by
  unfold Scarce
  apply combine_slices (fun σ : LayerArray S => σ l b i)
  intro x
  have hx := observed_upper (h.fix i hi b x) hr hd hj b (reservedNear x)
  refine le_trans (Nat.mul_le_mul_right _ (tally_mono ?_))
    (Nat.le_trans hx (Nat.mul_le_mul_left _ (reserved_near_count x)))
  rintro σ ⟨⟨hp, hl⟩, he⟩
  rw [he] at hl
  exact ⟨⟨hp, he⟩, hl⟩

/-- In one intermediate child, a blocker uses either layer and one
    of the starting indices. -/
def Blocks (A : Label S → Prop) (j l : Label S) (σ : LayerArray S) : Prop :=
  ∃ b i, A i ∧ reservedNear (σ l b i) (σ l b j)

theorem observed_blocks (h : Changeable U P l D) (hr : LayerRoom U)
    (hd : tally D ≤ Fintype.card (Label S) / 12)
    {j : Label S} (hj : ¬D j) (A : Label S → Prop)
    (ha : tally A ≤ 2) (hsub : ∀ i, A i → D i) :
    Scarce P (slack S) (4 * Fintype.card F) (Blocks A j l) := by
  let H : Bool → Label S → LayerArray S → Prop :=
    fun b i σ => reservedNear (σ l b i) (σ l b j)
  have hu := scarce_exists (fun b σ => ∃ i, A i ∧ H b i σ)
    (fun b => scarce_mask A (H b)
      (fun i hi => observed_link h hr hd (hsub i hi) hj b))
  rw [Fintype.card_bool] at hu
  apply hu.weaken le_rfl
  have hle := Nat.mul_le_mul_right (Fintype.card F) ha
  omega

end ObservedProbabilities

/-- Every layer in a chosen set is entirely unobserved conditional
    on the event P. -/
structure Untouched (U : Label S → Label S → Prop) (P : LayerArray S → Prop)
    (L : Finset (Label S)) : Prop where
  valid : ∀ σ, P σ → Admissible U σ
  change : ∀ σ, P σ → ∀ l ∈ L, ∀ b τ, LayerPlacement U l τ →
    P ((Slot.cell l b).put σ τ)

/-- Resampling one intermediate layer while fixing the start
    positions and previous destinations preserves their observations. -/
theorem early_change {P : LayerArray S → Prop} {L : Finset (Label S)}
    (h : Untouched U P L) (A : Label S → Prop) (t : Finset (Label S))
    (j l : Label S) (hl : l ∈ L) (u : Finset (Label S)) (hn : l ∉ u) :
    Changeable U (exposure P (fun _ => L) (Blocks A) t j u) l
      (fun i => l = i ∨ A i ∨ i ∈ t) := by
  refine ⟨fun σ hσ => h.valid σ hσ.1.1, Or.inl rfl, ?_⟩
  intro σ hσ b τ ht ha
  let v := (Slot.cell l b).put σ τ
  have he : ∀ k c i, (k ≠ l ∨ A i ∨ i ∈ t) → v k c i = σ k c i := by
    intro k c i hki
    by_cases hkl : k = l
    · subst k
      by_cases hcb : c = b
      · subst c
        unfold v
        rw [Slot.cell_self]
        exact ha i (Or.inr (hki.resolve_left (fun hne => hne rfl)))
      · unfold v
        rw [Slot.cell_other (Or.inr hcb)]
    · unfold v
      rw [Slot.cell_other (Or.inl hkl)]
  refine ⟨⟨h.change σ hσ.1.1 l hl b τ ht, ?_⟩, ?_⟩
  · intro a hat hs
    apply hσ.1.2 a hat
    intro k hk
    rintro ⟨c, i, hi, hb⟩
    apply hs k hk
    refine ⟨c, i, hi, ?_⟩
    change reservedNear (v k c i) (v k c a)
    rw [he k c i (Or.inr (Or.inl hi)), he k c a (Or.inr (Or.inr hat))]
    exact hb
  · intro k hk
    rintro ⟨c, i, hi, hb⟩
    have hkl : k ≠ l := fun hh => hn (hh ▸ hk)
    apply hσ.2 k hk
    refine ⟨c, i, hi, ?_⟩
    change reservedNear (v k c i) (v k c j) at hb
    rw [he k c i (Or.inl hkl), he k c j (Or.inl hkl)] at hb
    exact hb

/-- The entire family of early deletions has an exponential lower
    tail. Intersections of earlier failures suffice. -/
theorem early_survival [Fintype (LayerPerm S)] [Fintype (LayerArray S)]
    (hr : LayerRoom U) {P : LayerArray S → Prop}
    (T L : Finset (Label S)) (A : Label S → Prop)
    {d m c : ℕ} (hq : 768 ≤ Fintype.card F)
    (h : Untouched U P L) (ha : tally A ≤ 2)
    (ht : T.card ≤ Fintype.card F) (hl : L.card ≤ 6 * Fintype.card F)
    (hdis : ∀ j ∈ T, j ∉ L ∧ ¬A j)
    (hc : 9216 ≤ c) (hm : 2 * 2 ^ c * (m + d) ≤ T.card) :
    Scarce P (2 ^ d) 1 (fun σ =>
      hits (survives (fun _ => L) (Blocks A)) T σ ≤ m) := by
  have hhalf : 2 * (4 * Fintype.card F) ≤ slack S := by
    have hh := Nat.mul_le_mul_right (Fintype.card F) hq
    have hmass := hr.mass
    omega
  apply survival_tail P T (fun _ => L) (Blocks A) hr.positive hhalf hm
  · intro j _
    calc
      _ ≤ 4 * (6 * Fintype.card F) * (4 * Fintype.card F) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
      _ = 96 * (Fintype.card F * Fintype.card F) := by ring
      _ ≤ 96 * (96 * slack S) := Nat.mul_le_mul_left 96 hr.mass
      _ = 9216 * slack S := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  · intro j hj t hsub hjt l hl' u _ hlu
    have hchg := early_change h A t j l hl' u hlu
    let D : Label S → Prop := fun i => l = i ∨ A i ∨ i ∈ t
    have hcard : tally (fun i => i ∈ t) = t.card := by
      rw [tally_counted]
      congr 1
      ext i
      rw [mem_counted]
    have hd : tally D ≤ Fintype.card (Label S) / 12 := by
      have hu := (tally_or_le (fun i => l = i) (fun i => A i ∨ i ∈ t)).trans
        (Nat.add_le_add (tally_index_eq l)
          ((tally_or_le _ _).trans (Nat.add_le_add ha (le_of_eq hcard))))
      exact hu.trans ((show 1 + (2 + t.card) ≤ Fintype.card F + 3 by
        have H := Finset.card_le_card hsub
        omega).trans hr.limit)
    have hj' : ¬D j := by
      rintro (he | hA | hin)
      · exact (hdis j hj).1 (he ▸ hl')
      · exact (hdis j hj).2 hA
      · exact hjt hin
    exact observed_blocks hchg hr hd hj' A ha (fun _ hi => Or.inr (Or.inl hi))

/-- A short final approach from entrance i in destination j. -/
def LastBlock (j i : Label S) (σ : LayerArray S) : Prop :=
  ∃ b, reservedNear (σ j b j) (σ j b i)

/-- Within the current destination only the previously inspected
    entrances and the reserved port need be fixed. -/
theorem late_change {P : LayerArray S → Prop} {T : Finset (Label S)}
    (h : Untouched U P T) (L : Label S → Finset (Label S))
    (t : Finset (Label S)) {j : Label S} (hj : j ∈ T) (hn : j ∉ t)
    (u : Finset (Label S)) :
    Changeable U (exposure P L LastBlock t j u) j (fun i => j = i ∨ i ∈ u) := by
  refine ⟨fun σ hσ => h.valid σ hσ.1.1, Or.inl rfl, ?_⟩
  intro σ hσ b τ ht ha
  let v := (Slot.cell j b).put σ τ
  refine ⟨⟨h.change σ hσ.1.1 j hj b τ ht, ?_⟩, ?_⟩
  · intro k hk hs
    have hkj : k ≠ j := fun he => hn (he ▸ hk)
    apply hσ.1.2 k hk
    intro l hl
    rintro ⟨c, hc⟩
    apply hs l hl
    refine ⟨c, ?_⟩
    have he : v k c = σ k c := Slot.cell_other (Or.inl hkj) σ τ
    change reservedNear (v k c k) (v k c l)
    rw [he]
    exact hc
  · intro k hk
    rintro ⟨c, hc⟩
    apply hσ.2 k hk
    refine ⟨c, ?_⟩
    by_cases he : c = b
    · subst c
      rw [Slot.cell_self, ha j (Or.inl rfl), ha k (Or.inr hk)] at hc
      exact hc
    · rw [Slot.cell_other (Or.inr he)] at hc
      exact hc

/-- Independent destination rows suffice for the final avoidance
    test. The forbidden sets may differ by destination. -/
theorem late_survival [Fintype (LayerPerm S)] [Fintype (LayerArray S)]
    (hr : LayerRoom U) {P : LayerArray S → Prop} (T : Finset (Label S))
    (L : Label S → Finset (Label S)) {d m c : ℕ}
    (hq : 768 ≤ Fintype.card F) (h : Untouched U P T)
    (hdis : ∀ j ∈ T, j ∉ L j)
    (hsize : ∀ j ∈ T, 1 + (L j).card ≤ Fintype.card (Label S) / 12)
    (hc : ∀ j ∈ T, 4 * (L j).card * (2 * Fintype.card F) ≤ c * slack S)
    (hm : 2 * 2 ^ c * (m + d) ≤ T.card) :
    Scarce P (2 ^ d) 1 (fun σ => hits (survives L LastBlock) T σ ≤ m) := by
  have hhalf : 2 * (2 * Fintype.card F) ≤ slack S := by
    have hh := Nat.mul_le_mul_right (Fintype.card F) hq
    have hmass := hr.mass
    omega
  apply survival_tail P T L LastBlock hr.positive hhalf hm hc
  intro j hj t _ hn k hk u hu hku
  have hchg := late_change h L t hj hn u
  let D : Label S → Prop := fun i => j = i ∨ i ∈ u
  have hcard : tally (fun i => i ∈ u) = u.card := by
    rw [tally_counted]
    congr 1
    ext i
    rw [mem_counted]
  have hd : tally D ≤ Fintype.card (Label S) / 12 := by
    refine (tally_or_le _ _).trans (le_trans ?_ (hsize j hj))
    exact Nat.add_le_add (tally_index_eq j) ((le_of_eq hcard).trans
      (Finset.card_le_card hu))
  have hk' : ¬D k := by
    rintro (he | he)
    · subst k
      exact hdis j hj hk
    · exact hku he
  have hb := scarce_exists
    (fun b (σ : LayerArray S) => reservedNear (σ j b j) (σ j b k))
    (fun b => observed_link hchg hr hd (i := j) (Or.inl rfl) hk' b)
  rw [Fintype.card_bool] at hb
  exact hb

/-- Avoiding every last blocker gives a full final segment. -/
theorem full_last {j k : Label S} {σ : LayerArray S}
    (hkj : k ≠ j) (h : ¬LastBlock j k σ) :
    ∀ m, (scalarJoin σ).Segment j k j m → 2 ≤ m := by
  intro m p
  by_contra hn
  have he : (scalarJoin σ).Link 2 j j k :=
    ⟨m, by omega, Walk.reversed (G := (scalarJoin σ).child j) p⟩
  exact h (link_layer (σ := σ) (l := j) (Ne.symm hkj) he)

/-- The forbidden entrances consist of the start, possible one-step
    exits, one-step middle transitions and two consecutive one-step
    middle transitions after a one-step exit. -/
def EntranceCover (σ : LayerArray S) (i : Label S) (x : Vertex S) (j : Label S)
    (L K : Finset (Label S)) : Prop :=
  i ∈ K ∧
  (∀ l, i ≠ l → l ≠ j →
    (scalarGraph (σ i)).Adj (collapse (σ i) x) (.inl l) → l ∈ L) ∧
  ∀ k, k ≠ j →
    ((scalarGraph (σ i)).Adj (collapse (σ i) x) (.inl k) ∨
      (scalarJoin σ).Segment k i j 1 ∨
      ∃ l, i ≠ l ∧ l ≠ k ∧
        (scalarGraph (σ i)).Adj (collapse (σ i) x) (.inl l) ∧
        (scalarJoin σ).Segment l i k 1 ∧ (scalarJoin σ).Segment k l j 1) →
    k ∈ K

/-- Both successive avoidance tests together with the elementary
    start and first-segment tests imply the original scalar route
    condition for a neighbor position. -/
theorem initial_of_survival {σ : LayerArray S} {g j : Label S} {x y : Vertex S}
    {A : Label S → Prop} {L : Finset (Label S)}
    {K : Label S → Finset (Label S)}
    (hne : j ∈ near (σ g) y)
    (hstart : ∀ i w, (actualJoin σ).inc i w = (actualJoin σ).inc g x →
      A i ∧ i ≠ j ∧ ¬Shorter (scalarGraph (σ i)) 2 (collapse (σ i) w) (.inl j) ∧
        EntranceCover σ i w j L (K j))
    (hearly : survives (fun _ => L) (Blocks A) j σ)
    (hlate : survives K LastBlock j σ) : initialList σ g x y j := by
  refine ⟨hne, (joinProjection σ).ready_of_starts (join_reflects_ports σ) ?_⟩
  intro i w hw
  obtain ⟨ha, hij, hfirst, hi, hl, hk⟩ := hstart i w hw
  refine ⟨hij, ?_, full_last hij (hlate i hi), ?_⟩
  · intro m p
    by_contra hn
    exact hfirst ⟨m, by omega, p⟩
  · apply (scalarJoin σ).no_detour_two (base_separated σ)
    · intro l hil hlj e hlink
      have hp : (scalarJoin σ).Link 2 l i j := ⟨1, by omega, hlink⟩
      obtain ⟨b, hb⟩ := link_layer hij hp
      exact hearly l (hl l hil hlj e) ⟨b, i, ha, hb⟩
    · intro k hkj hor p
      have hfull := full_last hkj (hlate k (hk k hkj hor)) 1 p
      omega

end Base

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Base

open Sampling

variable {F : Type*} [Field F] [Fintype F] {S : Set F}

/-- It suffices to estimate retention for one fixed local edge. There
    is room for k times (k + 3) dyadic error terms per edge. -/
theorem retention_budget [Fintype (LayerArray S)]
    {U : Label S → Label S → Prop} {r : Rates} {d : ℕ}
    (hq : 65537 ≤ Fintype.card F)
    (hs : Fintype.card F ^ 18 < 2 ^ d) (hp : 0 < tally (Admissible U))
    (he : ∀ g x y, (graph S).Adj x y →
      Scarce (Admissible U) (2 ^ d)
        (Fintype.card (Label S) * (Fintype.card (Label S) + 3))
        (fun σ => AllPairs d σ ∧ tally (initialList σ g x y) < Fintype.card F / r.seed)) :
    tally (fun σ => Admissible U σ ∧ AllPairs d σ ∧ ¬Retained r σ) * (8 * flexCost) <
      tally (Admissible U) := by
  let k := Fintype.card (Label S)
  let n := Fintype.card (Vertex S)
  let H : Label S → Vertex S → Vertex S → LayerArray S → Prop :=
    fun g x y σ => (graph S).Adj x y → AllPairs d σ →
      Fintype.card F / r.seed ≤ tally (initialList σ g x y)
  have hh : ∀ g x y, Scarce (Admissible U) (2 ^ d) (k * (k + 3))
      (fun σ => ¬H g x y σ) := by
    intro g x y
    by_cases hxy : (graph S).Adj x y
    · apply (he g x y hxy).restrictEvent
      intro σ _ hn
      have hpair : AllPairs d σ := by
        by_contra hn'
        exact hn (fun _ hp' => (hn' hp').elim)
      exact ⟨hpair, lt_of_not_ge (fun h => hn (fun _ _ => h))⟩
    · exact scarce_impossible (fun _ _ hn => hn (fun h => (hxy h).elim))
  have h₁ := fun g x => scarce_forall (H g x) (hh g x)
  have h₂ := fun g => scarce_forall (fun x σ => ∀ y, H g x y σ) (h₁ g)
  let b := tally (fun σ => Admissible U σ ∧ AllPairs d σ ∧ ¬Retained r σ)
  let c := k * (n * (k * (n * (k + 3))))
  have hu : b * 2 ^ d ≤ tally (Admissible U) * c := by
    have hc : k * (n * (n * (k * (k + 3)))) = c := by unfold c; ring
    rw [← hc]
    change Scarce (Admissible U) (2 ^ d) (k * (n * (n * (k * (k + 3)))))
      (fun σ => AllPairs d σ ∧ ¬Retained r σ)
    apply (scarce_forall (fun g σ => ∀ x y, H g x y σ) h₂).restrictEvent
    rintro σ _ ⟨hpair, hn⟩ h
    exact hn (fun g x y e => h g x y e hpair)
  have hcost : c * (8 * flexCost) < 2 ^ d := (pair_cost S hq).trans_lt hs
  by_contra hn
  have hb : tally (Admissible U) ≤ b * (8 * flexCost) := le_of_not_gt hn
  apply not_lt_of_ge (Nat.mul_le_mul_right (2 ^ d) hb)
  calc
    _ = b * 2 ^ d * (8 * flexCost) := by ring
    _ ≤ tally (Admissible U) * c * (8 * flexCost) := Nat.mul_le_mul_right _ hu
    _ = tally (Admissible U) * (c * (8 * flexCost)) := Nat.mul_assoc _ _ _
    _ < _ := Nat.mul_lt_mul_of_pos_left hcost hp

end Base

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Base

open Sampling

variable {F : Type*} [Field F] [Fintype F] {S : Set F}
variable {U : Label S → Label S → Prop}

theorem mask_card (L : Finset (Label S)) :
    tally (fun i => i ∈ L) = L.card := by
  rw [tally_counted]
  congr 1
  ext i
  rw [mem_counted]

/-- In any row a label has at most twice the field size in scalar
    neighbors, including the neighbors of both its representatives. -/
theorem scalar_degree (σ : LayerArray S) (i a : Label S) :
    tally (fun k => (scalarJoin σ).Segment i a k 1) ≤ 2 * Fintype.card F := by
  let H : Bool → Label S → Prop := fun b k => reservedNear (σ i b a) (σ i b k)
  refine le_trans (tally_mono ?_) (tally_bool_exists H ?_)
  · intro k hk
    have hne : a ≠ k := by
      intro he
      subst k
      exact ((scalarJoin σ).child i).loopless _ (Walk.one_iff.mp hk)
    exact link_layer (σ := σ) (l := i) hne ⟨1, by omega, hk⟩
  · intro b
    unfold H
    rw [tally_equiv (σ i b) (reservedNear (σ i b a))]
    exact reserved_near_count _

/-- When the last intermediate child is k, the incoming index is a
    start or an early exit l admitting a one-step transition to k. -/
def PredIndex (A : Label S → Prop) (L : Finset (Label S)) (σ : LayerArray S)
    (k i : Label S) : Prop :=
  A i ∨ (i ∈ L ∧ ∃ a, A a ∧ (scalarJoin σ).Segment i a k 1)

/-- Sum over the possible last intermediate children, interchanging
    that sum with the count of one-step transitions from each exit. -/
theorem pred_sum (A : Label S → Prop) (L : Finset (Label S)) (σ : LayerArray S)
    (ha : tally A ≤ 2) (hl : L.card ≤ 6 * Fintype.card F) :
    (∑ k, tally (PredIndex A L σ k)) ≤ 26 * (Fintype.card F * Fintype.card F) := by
  let q := Fintype.card F
  let R : Label S → Label S → Prop := fun i k =>
    i ∈ L ∧ ∃ a, A a ∧ (scalarJoin σ).Segment i a k 1
  have hcard : Fintype.card (Label S) ≤ q * q := by
    rw [label_card]
    exact Nat.mul_le_mul_right q
      (Fintype.card_le_of_injective (fun i : ↥S => i.val) Subtype.val_injective)
  have hr : (∑ i, tally (R i)) ≤ L.card * (2 * (2 * q)) := by
    rw [← mask_card L]
    apply sum_upper (fun i => i ∈ L) R (fun _ _ h => h.1)
    intro i _
    refine le_trans (tally_cover (n := 2 * q) A
      (fun a k => (scalarJoin σ).Segment i a k 1) ?_ ?_) (Nat.mul_le_mul_right _ ha)
    · intro k hk
      exact hk.2
    · exact fun a _ => scalar_degree σ i a
  calc
    _ ≤ ∑ k : Label S, (2 + tally (fun i => R i k)) := by
      apply Finset.sum_le_sum
      intro k _
      exact (tally_or_le A (fun i => R i k)).trans (Nat.add_le_add ha le_rfl)
    _ = Fintype.card (Label S) * 2 + ∑ i, tally (R i) := by
      rw [Finset.sum_add_distrib, ← tally_comm R]
      simp
    _ ≤ q * q * 2 + 6 * q * (2 * (2 * q)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hcard) (hr.trans (Nat.mul_le_mul_right _ hl))
    _ = _ := by unfold q; ring

def FreshRow (A : Label S → Prop) (L T : Finset (Label S)) (k : Label S) : Prop :=
  ¬A k ∧ k ∉ L ∧ k ∉ T

def ViaFresh (A : Label S → Prop) (L T : Finset (Label S)) (j : Label S)
    (σ : LayerArray S) (k : Label S) : Prop :=
  FreshRow A L T k ∧ ∃ b i, PredIndex A L σ k i ∧ reservedNear (σ k b i) (σ k b j)

/-- All starts, candidates and early exits are charged outright.
    Outside them, test only the relevant pairs in each row. -/
def finalSet (A : Label S → Prop) (L T : Finset (Label S)) (σ : LayerArray S)
    (j : Label S) : Finset (Label S) :=
  counted (fun k => k ≠ j ∧ (¬FreshRow A L T k ∨ ViaFresh A L T j σ k))

theorem final_size {A : Label S → Prop} {L T : Finset (Label S)}
    (ha : tally A ≤ 2) (hl : L.card ≤ 6 * Fintype.card F)
    (ht : T.card ≤ Fintype.card F) {σ : LayerArray S} {j : Label S}
    (hv : tally (ViaFresh A L T j σ) < 3 * (5000 * Fintype.card F)) :
    (finalSet A L T σ j).card ≤ 15010 * Fintype.card F := by
  have hu : tally (fun k => ¬FreshRow A L T k) ≤ 2 + (L.card + T.card) := by
    refine le_trans (tally_mono ?_) ((tally_or_le A (fun k => k ∈ L ∨ k ∈ T)).trans
      (Nat.add_le_add ha ((tally_or_le _ _).trans
        (Nat.add_le_add (le_of_eq (mask_card L)) (le_of_eq (mask_card T))))))
    intro k hk
    by_contra hn
    exact hk ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr (Or.inl h)),
      fun h => hn (Or.inr (Or.inr h))⟩
  unfold finalSet
  rw [← tally_counted]
  refine le_trans (tally_mono ?_) ((tally_or_le (fun k => ¬FreshRow A L T k)
    (ViaFresh A L T j σ)).trans ((Nat.add_le_add hu hv.le).trans (by omega)))
  intro k hk
  exact hk.2

theorem pred_fixed (A : Label S → Prop) (L : Finset (Label S)) (σ : LayerArray S)
    {l : Label S} (hl : l ∉ L) (b : Bool) (τ : LayerPerm S) :
    PredIndex A L ((Slot.cell l b).put σ τ) = PredIndex A L σ := by
  funext k i
  by_cases hi : i ∈ L
  · have hil : i ≠ l := fun he => hl (he ▸ hi)
    have he : (Slot.cell l b).put σ τ i = σ i := by
      funext c
      exact Slot.cell_other (Or.inl hil) σ τ
    have hs : ∀ a, (scalarJoin ((Slot.cell l b).put σ τ)).Segment i a k 1 =
        (scalarJoin σ).Segment i a k 1 := by
      intro a
      change Walk (scalarGraph ((Slot.cell l b).put σ τ i)).Adj (.inl a) (.inl k) 1 =
        Walk (scalarGraph (σ i)).Adj (.inl a) (.inl k) 1
      rw [he]
    simp only [PredIndex, hs]
  · simp [PredIndex, hi]

/-- The whole family of forbidden sets stays fixed when a candidate
    destination row is resampled. -/
theorem final_fixed (A : Label S → Prop) (L T : Finset (Label S)) (σ : LayerArray S)
    {l : Label S} (hl : l ∉ L) (hlt : l ∈ T) (b : Bool) (τ : LayerPerm S) :
    finalSet A L T ((Slot.cell l b).put σ τ) = finalSet A L T σ := by
  funext j
  ext k
  unfold finalSet
  rw [mem_counted, mem_counted]
  by_cases hf : FreshRow A L T k
  · have hkl : k ≠ l := fun he => hf.2.2 (he.symm ▸ hlt)
    have he : (Slot.cell l b).put σ τ k = σ k := by
      funext c
      exact Slot.cell_other (Or.inl hkl) σ τ
    unfold ViaFresh
    rw [pred_fixed A L σ hl, he]
  · simp [hf]

theorem final_cover {A : Label S → Prop} {L T : Finset (Label S)}
    {σ : LayerArray S} {i j : Label S} {x : Vertex S}
    (hi : A i) (hj : ¬A j) (_hlj : j ∉ L)
    (hexit : ∀ l, i ≠ l → l ≠ j →
      (scalarGraph (σ i)).Adj (collapse (σ i) x) (.inl l) → l ∈ L) :
    EntranceCover σ i x j L (finalSet A L T σ j) := by
  have hij : i ≠ j := fun he => hj (he ▸ hi)
  refine ⟨mem_counted.mpr ⟨hij, Or.inl (fun h => h.1 hi)⟩, hexit, ?_⟩
  intro k hkj hor
  refine mem_counted.mpr ⟨hkj, ?_⟩
  by_cases hf : FreshRow A L T k
  · have hik : i ≠ k := fun he => hf.1 (he ▸ hi)
    right
    refine ⟨hf, ?_⟩
    rcases hor with e | p | ⟨l, hil, hlk, e, p, q⟩
    · exact (hf.2.1 (hexit k hik hkj e)).elim
    · obtain ⟨b, hb⟩ := link_layer (σ := σ) (l := k) hij ⟨1, by omega, p⟩
      exact ⟨b, i, Or.inl hi, hb⟩
    · by_cases hlj' : l = j
      · subst l
        exact (((scalarJoin σ).child k).loopless _ (Walk.one_iff.mp q)).elim
      obtain ⟨b, hb⟩ := link_layer (σ := σ) (l := k) hlj' ⟨1, by omega, q⟩
      exact ⟨b, l, Or.inr ⟨hexit l hil hlj' e, i, hi, p⟩, hb⟩
  · exact Or.inl hf

section CoverTails

variable [Fintype (LayerPerm S)] [Fintype (LayerArray S)]

set_option maxHeartbeats 800000 in
/-- For fixed possible predecessors, the weighted sum of the local
    error numerators is small, even if a few rows have many tests. -/
theorem fresh_fixed_tail (hr : LayerRoom U)
    {P : LayerArray S → Prop} {A : Label S → Prop} {L T : Finset (Label S)}
    (h : Untouched U P (counted (FreshRow A L T)))
    (R : Label S → Label S → Prop)
    (hs : (∑ k, tally (R k)) ≤ 26 * (Fintype.card F * Fintype.card F))
    {j : Label S} (hj : j ∈ T) (hn : ∀ k, ¬R k j) :
    Scarce P (2 ^ (5000 * Fintype.card F)) 1 (fun σ =>
      3 * (5000 * Fintype.card F) ≤ tally (fun k => FreshRow A L T k ∧
        ∃ b i, R k i ∧ reservedNear (σ k b i) (σ k b j))) := by
  let q := Fintype.card F
  let H : Label S → Bool → LayerPerm S → Prop :=
    fun k _ τ => ∃ i, R k i ∧ reservedNear (τ i) (τ j)
  let a : Label S → ℕ := fun k => tally (R k) * q
  have hm : (∑ k ∈ counted (FreshRow A L T), 2 * a k) ≤
      5000 * q * slack S := by
    calc
      _ ≤ ∑ k : Label S, 2 * a k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
      _ = 2 * ((∑ k, tally (R k)) * q) := by
        unfold a
        rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ 2 * ((26 * (96 * slack S)) * q) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _
          (hs.trans (Nat.mul_le_mul_left _ hr.mass)))
      _ = 4992 * q * slack S := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  apply two_cell_weighted P (Equiv.refl _) (FreshRow A L T)
    (fun k _ => LayerPlacement U k) H a hr.positive hm
  · intro k hk b
    have hkj : k ≠ j := fun he => hk.2.2 (he.symm ▸ hj)
    exact scarce_mask (P := LayerPlacement U k) (D := slack S)
      (n := Fintype.card F) (R k)
      (fun i (τ : LayerPerm S) => reservedNear (τ i) (τ j)) (by
        intro i hi
        have hij : i ≠ j := fun he => hn k (he ▸ hi)
        exact layer_link_upper hr hkj hij)
  · exact fun σ hp i _ b => h.valid σ hp i b
  · exact fun σ hp i hi => h.change σ hp i (mem_counted.mpr hi)

/-- Reveal the early rows to determine the possible predecessors.
    None of the rows in the weighted estimate is thereby revealed. -/
theorem final_size_tail (hr : LayerRoom U)
    {P : LayerArray S → Prop} {A : Label S → Prop} {L T : Finset (Label S)}
    (h : Untouched U P (counted (FreshRow A L T)))
    (ha : tally A ≤ 2) (hl : L.card ≤ 6 * Fintype.card F)
    (ht : T.card ≤ Fintype.card F) {j : Label S} (hj : j ∈ T)
    (hjA : ¬A j) (hjL : j ∉ L) :
    Scarce P (2 ^ (5000 * Fintype.card F)) 1 (fun σ =>
      15010 * Fintype.card F < (finalSet A L T σ j).card) := by
  apply scarce_fibers (PredIndex A L)
  intro σ _
  let Q : LayerArray S → Prop := fun v => P v ∧ PredIndex A L v = PredIndex A L σ
  have hu : Untouched U Q (counted (FreshRow A L T)) := by
    refine ⟨fun v hv => h.valid v hv.1, ?_⟩
    intro v hv k hk b τ hτ
    exact ⟨h.change v hv.1 k hk b τ hτ,
      (pred_fixed A L v (mem_counted.mp hk).2.1 b τ).trans hv.2⟩
  have hn : ∀ k, ¬PredIndex A L σ k j := by
    intro k hk
    exact hk.elim hjA (fun hh => hjL hh.1)
  have hb := fresh_fixed_tail hr hu (PredIndex A L σ) (pred_sum A L σ ha hl) hj hn
  apply hb.restrictEvent
  intro v hv he
  rw [← hv.2]
  exact le_of_not_gt (fun hh => (not_lt_of_ge (final_size ha hl ht
    (σ := v) (j := j) hh)) he)

end CoverTails

end Base

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Base

open Sampling

variable {F : Type*} [Field F] [Fintype F] {S : Set F}
variable {U : Label S → Label S → Prop}

def earlySet (A : Label S → Prop) (L T : Finset (Label S)) (σ : LayerArray S) :
    Finset (Label S) :=
  T.filter (fun j => survives (fun _ => L) (Blocks A) j σ)

theorem early_fixed (A : Label S → Prop) (L T : Finset (Label S)) (σ : LayerArray S)
    {k : Label S} (hk : k ∉ L) (b : Bool) (τ : LayerPerm S) :
    earlySet A L T ((Slot.cell k b).put σ τ) = earlySet A L T σ := by
  have he : ∀ j l, l ∈ L →
      Blocks A j l ((Slot.cell k b).put σ τ) = Blocks A j l σ := by
    intro j l hl
    have hlk : l ≠ k := fun hh => hk (hh ▸ hl)
    have hh : (Slot.cell k b).put σ τ l = σ l := by
      funext c
      exact Slot.cell_other (Or.inl hlk) σ τ
    unfold Blocks
    rw [hh]
  apply Finset.ext
  intro j
  unfold earlySet
  constructor
  · intro hj
    obtain ⟨hjt, hs⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hjt, ?_⟩
    intro l hl
    rw [← he j l hl]
    exact hs l hl
  · intro hj
    obtain ⟨hjt, hs⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hjt, ?_⟩
    intro l hl
    rw [he j l hl]
    exact hs l hl

/-- Data needed after observing the starting children of a local edge.
    The rows outside those children are still available for sampling. -/
structure Prepared (U : Label S → Label S → Prop) (P : LayerArray S → Prop)
    (g : Label S) (x y : Vertex S) (A : Label S → Prop)
    (L T : Finset (Label S)) : Prop where
  untouched : Untouched U P (counted (fun k => ¬A k))
  starts : tally A ≤ 2
  exits : L.card ≤ 6 * Fintype.card F
  candidates : T.card ≤ Fintype.card F
  enough : Fintype.card F ≤ 4 * T.card
  disjoint : ∀ j ∈ T, j ∉ L ∧ ¬A j
  outside : ∀ i ∈ L, ¬A i
  neighbor : ∀ σ, P σ → ∀ j ∈ T, j ∈ near (σ g) y
  start : ∀ σ, P σ → ∀ i w, (actualJoin σ).inc i w = (actualJoin σ).inc g x →
    A i ∧ (∀ j ∈ T, ¬Shorter (scalarGraph (σ i)) 2 (collapse (σ i) w) (.inl j)) ∧
    ∀ l, i ≠ l → (scalarGraph (σ i)).Adj (collapse (σ i) w) (.inl l) → l ∈ L

namespace Prepared

variable {P : LayerArray S → Prop} {g : Label S} {x y : Vertex S}
variable {A : Label S → Prop} {L T : Finset (Label S)}
variable (h : Prepared U P g x y A L T)
include h

theorem early_free : Untouched U P L :=
  ⟨h.untouched.valid, fun σ hσ i hi =>
    h.untouched.change σ hσ i (mem_counted.mpr (h.outside i hi))⟩

theorem fresh_free : Untouched U P (counted (FreshRow A L T)) :=
  ⟨h.untouched.valid, fun σ hσ i hi =>
    h.untouched.change σ hσ i (mem_counted.mpr (mem_counted.mp hi).1)⟩

/-- The final observation includes all retained candidates and all
    forbidden sets, as a single value. -/
theorem late_free (σ : LayerArray S) :
    Untouched U (fun v => P v ∧
      (earlySet A L T v, finalSet A L T v) = (earlySet A L T σ, finalSet A L T σ))
      (earlySet A L T σ) := by
  refine ⟨fun v hv => h.untouched.valid v hv.1, ?_⟩
  intro v hv k hk b τ ht
  have hkt : k ∈ T := (Finset.mem_filter.mp hk).1
  obtain ⟨hkl, hka⟩ := h.disjoint k hkt
  refine ⟨h.untouched.change v hv.1 k (mem_counted.mpr hka) b τ ht, ?_⟩
  rw [early_fixed A L T v hkl, final_fixed A L T v hkl hkt]
  exact hv.2

theorem retained_count (σ : LayerArray S) (hp : P σ) :
    hits (survives (finalSet A L T σ) LastBlock) (earlySet A L T σ) σ ≤
      tally (initialList σ g x y) := by
  rw [hits, tally_counted]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj', hlate⟩ := Finset.mem_filter.mp hj
  obtain ⟨hjt, hearly⟩ := Finset.mem_filter.mp hj'
  obtain ⟨hjl, hja⟩ := h.disjoint j hjt
  apply mem_counted.mpr
  refine initial_of_survival (h.neighbor σ hp j hjt) ?_ hearly hlate
  intro i w hw
  obtain ⟨hi, hs, he⟩ := h.start σ hp i w hw
  exact ⟨hi, fun hij => hja (hij ▸ hi), hs j hjt,
    final_cover hi hja hjl (fun l hil _ => he l hil)⟩

variable [Fintype (LayerPerm S)] [Fintype (LayerArray S)]

/-- Apply the final avoidance bound only to fibers with enough early
    survivors and small forbidden sets. The other fibers are charged
    to their own error events. -/
theorem final_tail (hr : LayerRoom U) {c d m : ℕ}
    (hq : 768 ≤ Fintype.card F)
    (hroom : 1 + 15010 * Fintype.card F ≤ Fintype.card (Label S) / 12)
    (hc : 8 * 15010 * 96 ≤ c) :
    Scarce P (2 ^ d) 1 (fun σ =>
      2 * 2 ^ c * (m + d) ≤ (earlySet A L T σ).card ∧
      (∀ j ∈ T, (finalSet A L T σ j).card ≤ 15010 * Fintype.card F) ∧
      tally (initialList σ g x y) < m) := by
  let f := fun σ => (earlySet A L T σ, finalSet A L T σ)
  apply scarce_fibers f
  intro σ _
  let Q : LayerArray S → Prop := fun v => P v ∧ f v = f σ
  have he : ∀ v, Q v → earlySet A L T v = earlySet A L T σ ∧
      finalSet A L T v = finalSet A L T σ := by
    intro v hv
    exact ⟨congrArg Prod.fst hv.2, congrArg Prod.snd hv.2⟩
  by_cases hn : 2 * 2 ^ c * (m + d) ≤ (earlySet A L T σ).card
  · by_cases hs : ∀ j ∈ T, (finalSet A L T σ j).card ≤ 15010 * Fintype.card F
    · have hd : ∀ j ∈ earlySet A L T σ, j ∉ finalSet A L T σ j := by
        intro j _ hj
        exact (mem_counted.mp hj).1 rfl
      have hk : ∀ j ∈ earlySet A L T σ,
          (finalSet A L T σ j).card ≤ 15010 * Fintype.card F :=
        fun j hj => hs j (Finset.mem_filter.mp hj).1
      have hb := late_survival hr (earlySet A L T σ) (finalSet A L T σ)
        hq (h.late_free σ) hd (fun j hj =>
          (Nat.add_le_add le_rfl (hk j hj)).trans hroom) (c := c) (by
            intro j hj
            calc
              _ ≤ 4 * (15010 * Fintype.card F) * (2 * Fintype.card F) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hk j hj))
              _ = 8 * 15010 * (Fintype.card F * Fintype.card F) := by ring
              _ ≤ 8 * 15010 * (96 * slack S) := Nat.mul_le_mul_left _ hr.mass
              _ = 8 * 15010 * 96 * slack S := by ring
              _ ≤ _ := Nat.mul_le_mul_right _ hc) hn
      apply hb.restrictEvent
      intro v hv hv'
      rw [← (he v hv).1, ← (he v hv).2]
      exact (h.retained_count v hv.1).trans hv'.2.2.le
    · apply scarce_impossible
      intro v hv hv'
      apply hs
      rw [← (he v hv).2]
      exact hv'.2.1
  · apply scarce_impossible
    intro v hv hv'
    apply hn
    rw [← (he v hv).1]
    exact hv'.1

/-- Cost of retaining the required number of positions for a fixed
    edge after revealing its one or two starting children. -/
theorem tail (hr : LayerRoom U) {c e d m : ℕ}
    (hq : 768 ≤ Fintype.card F)
    (hroom : 1 + 15010 * Fintype.card F ≤ Fintype.card (Label S) / 12)
    (hc : 8 * 15010 * 96 ≤ c) (he : 9216 ≤ e)
    (hd : d ≤ 5000 * Fintype.card F)
    (hm : 4 * (2 * 2 ^ e * (2 * 2 ^ c * (m + d) + d)) ≤ Fintype.card F) :
    Scarce P (2 ^ d) (Fintype.card (Label S) + 2)
      (fun σ => tally (initialList σ g x y) < m) := by
  let M := 2 * 2 ^ c * (m + d)
  have hs : 2 * 2 ^ e * (M + d) ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4)
    exact hm.trans h.enough
  have h₁ : Scarce P (2 ^ d) 1 (fun σ => (earlySet A L T σ).card ≤ M) :=
    early_survival hr T L A hq h.early_free h.starts h.candidates h.exits h.disjoint he hs
  let E : Label S → LayerArray S → Prop := fun j σ =>
    j ∈ T ∧ 15010 * Fintype.card F < (finalSet A L T σ j).card
  have h₂ : ∀ j, Scarce P (2 ^ d) 1 (E j) := by
    intro j
    by_cases hj : j ∈ T
    · have htail := final_size_tail hr h.fresh_free h.starts h.exits h.candidates hj
        (h.disjoint j hj).2 (h.disjoint j hj).1
      have hpow : 2 ^ d ≤ (2 : ℕ) ^ (5000 * Fintype.card F) :=
        Nat.pow_le_pow_right (by omega) hd
      exact (htail.weaken hpow le_rfl).restrictEvent (fun _ _ hh => hh.2)
    · exact scarce_impossible (fun _ _ hh => hj hh.1)
  have h₃ := h.final_tail hr (d := d) (m := m) hq hroom hc
  have htot := (scarce_exists E h₂).union (h₁.union h₃)
  apply (htot.weaken le_rfl (by omega :
    Fintype.card (Label S) * 1 + (1 + 1) ≤ Fintype.card (Label S) + 2)).restrictEvent
  intro σ _ hbad
  by_cases hu : ∃ j, E j σ
  · exact Or.inl hu
  right
  by_cases hearly : (earlySet A L T σ).card ≤ M
  · exact Or.inl hearly
  exact Or.inr ⟨(lt_of_not_ge hearly).le, fun j hj =>
    le_of_not_gt (fun hh => hu ⟨j, hj, hh⟩), hbad⟩

end Prepared

end Base

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Base

open Sampling

variable {F : Type*} [Field F] [Fintype F] {S : Set F}
variable {U : Label S → Label S → Prop}

/-- Start indices may coincide, so an ordinary source uses a repeated
    index. At a junction both local representatives are included. -/
def StartsAt (σ : LayerArray S) (g : Label S) (x : Vertex S) (i : Label S)
    (w : Vertex S) : Prop := (actualJoin σ).inc i w = (actualJoin σ).inc g x

def Two (g a i : Label S) : Prop := g = i ∨ a = i

def Anchored (σ : LayerArray S) (g : Label S) (x : Vertex S) (a : Label S) : Prop :=
  ∀ i, Two g a i ↔ ∃ w, StartsAt σ g x i w

theorem two_count (g a : Label S) : tally (Two g a) ≤ 2 :=
  (tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq g) (tally_index_eq a))

theorem has_anchor (σ : LayerArray S) (g : Label S) (x : Vertex S) :
    ∃ a, Anchored σ g x a := by
  by_cases ht : ∃ a w, g ≠ a ∧ StartsAt σ g x a w
  · obtain ⟨a, w, hga, hw⟩ := ht
    refine ⟨a, ?_⟩
    intro i
    constructor
    · rintro (he | he)
      · subst i
        exact ⟨x, rfl⟩
      · subst i
        exact ⟨w, hw⟩
    · rintro ⟨v, hv⟩
      by_cases hgi : g = i
      · exact Or.inl hgi
      exact Or.inr ((actualJoin σ).two_children hga hgi (Eq.symm hw) (Eq.symm hv))
  · refine ⟨g, ?_⟩
    intro i
    constructor
    · intro hi
      have he : g = i := hi.elim id id
      subst i
      exact ⟨x, rfl⟩
    · rintro ⟨w, hw⟩
      exact Or.inl (Classical.byContradiction (fun hgi => ht ⟨i, w, hgi, hw⟩))

/-- A second starting child is determined by the port name in the
    first child. Changing rows outside the starts preserves the full
    local representatives of the source. -/
theorem anchor_transfer {σ v : LayerArray S} {g a : Label S} {x : Vertex S}
    (ha : Anchored σ g x a) (hv : (v g, v a) = (σ g, σ a))
    {i : Label S} {w : Vertex S} (hw : StartsAt v g x i w) :
    Two g a i ∧ v i = σ i ∧ StartsAt σ g x i w := by
  have hg : v g = σ g := congrArg Prod.fst hv
  have he : ∀ k, Two g a k → v k = σ k := by
    rintro k (h | h)
    · subst k
      exact hg
    · subst k
      exact congrArg Prod.snd hv
  by_cases hgi : g = i
  · subst i
    have hwx := (actualJoin v).inc_injective g hw
    subst w
    exact ⟨Or.inl rfl, hg, rfl⟩
  obtain ⟨b, hx, hw'⟩ := (actualJoin v).meet hgi (Eq.symm hw)
  change x = boundary (v g) b i at hx
  rw [hg] at hx
  have hj : (actualJoin σ).inc g x =
      (actualJoin σ).inc i (boundary (σ i) (!b) g) := by
    rw [hx]
    exact (actualJoin σ).junction hgi b
  have hi := (ha i).mpr ⟨_, hj.symm⟩
  change w = boundary (v i) (!b) g at hw'
  rw [he i hi] at hw'
  refine ⟨hi, he i hi, ?_⟩
  rw [hw']
  exact hj.symm

def OneExit (σ : LayerArray S) (g : Label S) (x : Vertex S) (i k : Label S) : Prop :=
  ∃ w, StartsAt σ g x i w ∧
    (scalarGraph (σ i)).Adj (collapse (σ i) w) (.inl k)

def exitRows (σ : LayerArray S) (g a : Label S) (x : Vertex S) : Finset (Label S) :=
  counted (fun k => ¬Two g a k ∧ ∃ i, Two g a i ∧ OneExit σ g x i k)

def options (σ : LayerArray S) (g a : Label S) (x y : Vertex S) : Finset (Label S) :=
  counted (fun j => j ∈ near (σ g) y ∧ ¬(Two g a j ∨ j ∈ exitRows σ g a x))

theorem exit_origin {σ : LayerArray S} {g i k : Label S} {x w : Vertex S}
    (hw : StartsAt σ g x i w) (he : OneExit σ g x i k) :
    (scalarGraph (σ i)).Adj (collapse (σ i) w) (.inl k) := by
  obtain ⟨v, hv, e⟩ := he
  have heq : v = w := (actualJoin σ).inc_injective i (Eq.trans hv (Eq.symm hw))
  subst v
  exact e

theorem exit_count {σ : LayerArray S} {g a : Label S} {x : Vertex S}
    (ha : Anchored σ g x a) :
    (exitRows σ g a x).card ≤ 6 * Fintype.card F := by
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  unfold exitRows
  rw [← tally_counted]
  refine le_trans (tally_cover (n := 2 * Fintype.card F + 1) (Two g a)
    (OneExit σ g x) (fun _ h => h.2) ?_)
    ((Nat.mul_le_mul_right _ (two_count g a)).trans (by omega))
  intro i hi
  obtain ⟨w, hw⟩ := (ha i).mp hi
  refine le_trans (tally_mono ?_) (short_row (σ i) w)
  intro k hk
  exact (hops_lt_two_iff (scalar_reach_label (σ i) w k)).mpr
    (Or.inr (exit_origin hw hk))

theorem no_exit_to_start {σ : LayerArray S} {g a i k : Label S} {x w : Vertex S}
    (ha : Anchored σ g x a) (hw : StartsAt σ g x i w) (hik : i ≠ k)
    (he : (scalarGraph (σ i)).Adj (collapse (σ i) w) (.inl k)) :
    ¬Two g a k := by
  intro hk
  obtain ⟨v, hv⟩ := (ha k).mp hk
  obtain ⟨b, hb, _⟩ := (actualJoin σ).meet hik (Eq.trans hw (Eq.symm hv))
  change w = boundary (σ i) b k at hb
  rw [hb, collapse_boundary] at he
  exact (scalarGraph (σ i)).loopless _ he

/-- Coincidence with the destination label would put the source in
    the destination child. An adjacency would put the destination in
    the set of early exits. -/
theorem full_initial {σ : LayerArray S} {g a i j : Label S} {x w : Vertex S}
    (ha : Anchored σ g x a) (hw : StartsAt σ g x i w)
    (hn : ¬(Two g a j ∨ j ∈ exitRows σ g a x)) :
    ¬Shorter (scalarGraph (σ i)) 2 (collapse (σ i) w) (.inl j) := by
  have hi := (ha i).mpr ⟨w, hw⟩
  have hij : i ≠ j := fun he => hn (Or.inl (he ▸ hi))
  rintro ⟨m, hm, p⟩
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · have hb := eq_boundary_of_collapse (σ i) (Walk.zero_iff.mp p)
    have he : (actualJoin σ).inc i w =
        (actualJoin σ).inc j (boundary (σ j) (!w.1) i) := by
      rw [hb]
      exact (actualJoin σ).junction hij w.1
    exact hn (Or.inl ((ha j).mpr ⟨_, he.symm.trans hw⟩))
  · exact hn (Or.inr (mem_counted.mpr ⟨fun h => hn (Or.inl h), i, hi,
      w, hw, Walk.one_iff.mp p⟩))

/-- The scalar representatives of the source in the edge's own row
    are both distinct from its neighbor. This is essential for using
    the deterministic within-layer intersection bound. -/
theorem exit_overlap {σ : LayerArray S} {d : ℕ} {g i : Label S} {x y w : Vertex S}
    (hp : AllPairs d σ) (e : (graph S).Adj x y) (hw : StartsAt σ g x i w) :
    tally (fun j => j ∈ near (σ g) y ∧ OneExit σ g x i j) ≤ 2 * (1 + 3 * d) := by
  let z := fun b => representative (σ i) b (collapse (σ i) w)
  let Q : Bool → Label S → Prop := fun b j =>
    j ∈ near (σ g) y ∧ j ∈ near (σ i) (z b)
  refine le_trans (tally_mono ?_) (tally_bool_exists Q (n := 1 + 3 * d) ?_)
  · rintro j ⟨hj, ho⟩
    obtain ⟨v, hv, hh⟩ := (scalar_adj_label_iff (σ i)).mp (exit_origin hw ho)
    refine ⟨v.1, hj, ?_⟩
    unfold z
    rw [← hv, representative_self]
    exact hh
  · intro b
    by_cases hgi : i = g
    · subst i
      by_cases hb : (z b).1 = y.1
      · have hxy := (actualJoin σ).inc_injective g hw
        have hne : y ≠ z b := by
          intro he
          apply collapse_separates (σ g) x y e
          rw [he]
          unfold z
          rw [collapse_representative, hxy]
        exact (near_inter_tally (σ g) hb.symm hne).trans
          (show 1 ≤ 1 + 3 * d by omega)
      · exact (hp g y g (z b)).1 (Or.inr hb)
    · exact (hp g y i (z b)).1 (Or.inl hgi)

/-- At least a quarter of a field size worth of candidates remain
    after the immediate exclusions. -/
theorem options_size {σ : LayerArray S} {d : ℕ} {g a : Label S} {x y : Vertex S}
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    (hq : 128 * (d + 1) ≤ Fintype.card F)
    (h : AllPairs d σ) (e : (graph S).Adj x y) (ha : Anchored σ g x a) :
    Fintype.card F ≤ 4 * (options σ g a x y).card := by
  let E : Label S → Prop := fun j => Two g a j ∨ j ∈ exitRows σ g a x
  let N : Label S → Prop := fun j => j ∈ near (σ g) y
  have h₁ : tally (fun j => N j ∧ j ∈ exitRows σ g a x) ≤ 2 * (2 * (1 + 3 * d)) := by
    refine le_trans (tally_cover (n := 2 * (1 + 3 * d)) (Two g a)
      (fun i j => N j ∧ OneExit σ g x i j) ?_ ?_) (Nat.mul_le_mul_right _ (two_count g a))
    · rintro j ⟨hj, he⟩
      obtain ⟨i, hi, ho⟩ := (mem_counted.mp he).2
      exact ⟨i, hi, hj, ho⟩
    · intro i hi
      obtain ⟨w, hw⟩ := (ha i).mp hi
      exact exit_overlap h e hw
  have h₂ : tally (fun j => N j ∧ E j) ≤ 2 + 2 * (2 * (1 + 3 * d)) := by
    refine le_trans (tally_mono ?_) ((tally_or_le (Two g a)
      (fun j => N j ∧ j ∈ exitRows σ g a x)).trans (Nat.add_le_add (two_count g a) h₁))
    rintro j ⟨hj, hi | he⟩
    · exact Or.inl hi
    · exact Or.inr ⟨hj, he⟩
  have h₃ : Fintype.card ↥S ≤ tally N + 1 := by
    unfold N
    rw [near_tally]
    exact (near_bounds (σ g) y).1
  have h₄ := tally_split N E
  change Fintype.card F ≤ 4 * tally (fun j => N j ∧ ¬E j)
  omega

/-- With the start rows fixed, every placement in the fiber has the
    same candidate and exit sets. The pair bounds are needed only at
    a single representative of the fiber. -/
theorem prepare {σ : LayerArray S} {d : ℕ} {g a : Label S} {x y : Vertex S}
    (U : Label S → Label S → Prop)
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    (hq : 128 * (d + 1) ≤ Fintype.card F)
    (h : AllPairs d σ) (e : (graph S).Adj x y) (ha : Anchored σ g x a) :
    Prepared U (fun v => Admissible U v ∧ (v g, v a) = (σ g, σ a))
      g x y (Two g a) (exitRows σ g a x) (options σ g a x y) := by
  refine ⟨?_, two_count g a, exit_count ha, ?_, options_size hp hq h e ha, ?_, ?_,
    ?_, ?_⟩
  · refine ⟨fun _ hv => hv.1, ?_⟩
    intro v hv i hi b τ ht
    have hn : ¬Two g a i :=
      (mem_counted (P := fun k : Label S => ¬Two g a k) (a := i)).mp hi
    have hg : (Slot.cell i b).put v τ g = v g := by
      funext c
      exact Slot.cell_other (Or.inl (fun he => hn (Or.inl he))) v τ
    have ha' : (Slot.cell i b).put v τ a = v a := by
      funext c
      exact Slot.cell_other (Or.inl (fun he => hn (Or.inr he))) v τ
    refine ⟨admissible_change hv.1 ht b, ?_⟩
    rw [hg, ha', hv.2]
  · unfold options
    rw [← tally_counted]
    refine le_trans (tally_mono ?_) (near_size (σ g) y)
    exact fun _ hj => hj.1
  · intro j hj
    have hn := (mem_counted.mp hj).2
    exact ⟨fun he => hn (Or.inr he), fun he => hn (Or.inl he)⟩
  · exact fun _ hi => (mem_counted.mp hi).1
  · intro v hv j hj
    have hg : v g = σ g := congrArg Prod.fst hv.2
    rw [hg]
    exact (mem_counted.mp hj).1
  · intro v hv i w hw
    obtain ⟨hi, he, hw'⟩ := anchor_transfer ha hv.2 hw
    rw [he]
    refine ⟨hi, ?_, ?_⟩
    · intro j hj
      exact full_initial ha hw' (mem_counted.mp hj).2
    · intro k hik hadj
      exact mem_counted.mpr ⟨no_exit_to_start ha hw' hik hadj, i, hi, w, hw', hadj⟩

end Base

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Base

open Sampling

variable {F : Type*} [Field F] [Fintype F] {S : Set F}
variable {U : Label S → Label S → Prop}

/-- Sum over the possible second starts. A fiber of the two starting
    rows either has no relevant outcomes or admits a single common
    preparation. The global pair event is never conditioned on during
    resampling of intermediate or destination rows. -/
theorem edge_retention [Fintype (LayerPerm S)] [Fintype (LayerArray S)]
    (hr : LayerRoom U) {c e d m : ℕ}
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    (hq : 768 ≤ Fintype.card F)
    (hd : 128 * (d + 1) ≤ Fintype.card F)
    (hroom : 1 + 15010 * Fintype.card F ≤ Fintype.card (Label S) / 12)
    (hc : 8 * 15010 * 96 ≤ c) (he : 9216 ≤ e)
    (hm : 4 * (2 * 2 ^ e * (2 * 2 ^ c * (m + d) + d)) ≤ Fintype.card F)
    (g : Label S) (x y : Vertex S) (hxy : (graph S).Adj x y) :
    Scarce (Admissible U) (2 ^ d)
      (Fintype.card (Label S) * (Fintype.card (Label S) + 3))
      (fun σ => AllPairs d σ ∧ tally (initialList σ g x y) < m) := by
  let E : Label S → LayerArray S → Prop := fun a σ =>
    AllPairs d σ ∧ Anchored σ g x a ∧ tally (initialList σ g x y) < m
  have hE : ∀ a, Scarce (Admissible U) (2 ^ d) (Fintype.card (Label S) + 2)
      (E a) := by
    intro a
    apply scarce_fibers (fun σ : LayerArray S => (σ g, σ a))
    intro σ _
    by_cases hv : ∃ v : LayerArray S, (v g, v a) = (σ g, σ a) ∧
        AllPairs d v ∧ Anchored v g x a
    · obtain ⟨v, hv, hpairs, ha⟩ := hv
      have h := prepare U hp hd hpairs hxy ha
      rw [← hv]
      exact (h.tail hr hq hroom hc he (by omega) hm).restrictEvent
        (fun _ _ hbad => hbad.2.2)
    · apply scarce_impossible
      rintro v ⟨_, heq⟩ ⟨hpair, ha, _⟩
      exact hv ⟨v, heq, hpair, ha⟩
  have hn := Nat.mul_le_mul_left (Fintype.card (Label S))
    (show Fintype.card (Label S) + 2 ≤ Fintype.card (Label S) + 3 by omega)
  apply ((scarce_exists E hE).weaken le_rfl hn).restrictEvent
  rintro σ _ ⟨hpairs, hbad⟩
  obtain ⟨a, ha⟩ := has_anchor σ g x
  exact ⟨a, hpairs, ha, hbad⟩

/-- The two fixed avoidance costs can be absorbed in the initial
    reciprocal retention rate. No parameter here depends on height. -/
def SeedRoom (r : Rates) : Prop :=
  4 * flexCost ≤ r.seed ∧
    ∃ c e : ℕ, 8 * 15010 * 96 ≤ c ∧ 9216 ≤ e ∧
      40 * (2 ^ e * 2 ^ c) ≤ r.seed

theorem retention_arithmetic {c e d s q : ℕ}
    (hs : 40 * (2 ^ e * 2 ^ c) ≤ s) (hd : d ≤ q / s) :
    4 * (2 * 2 ^ e * (2 * 2 ^ c * (q / s + d) + d)) ≤ q := by
  have hle : d ≤ 2 ^ c * (q / s) :=
    hd.trans (le_left_factor (Nat.one_le_pow c 2 (by omega)))
  calc
    _ ≤ 4 * (2 * 2 ^ e * (2 * 2 ^ c * (q / s + q / s) + 2 ^ c * (q / s))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hd)) hle))
    _ = 40 * (2 ^ e * 2 ^ c) * (q / s) := by ring
    _ ≤ s * (q / s) := Nat.mul_le_mul_right _ hs
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _

/-- First placement, including the tests for all directed local edges
    and for all possible replacement vertices. -/
theorem first_tests_exists {r : Rates} (hseed : SeedRoom r)
    {l : ℕ} (hl : 1 ≤ l)
    (hlo : (r.K ^ (l + 2)) ^ 120 ≤ Fintype.card F)
    (hhi : Fintype.card F ≤ (r.K ^ (l + 2)) ^ 240)
    (hp : Fintype.card ↥S = Fintype.card F / 2) :
    ∃ (σ : LayerArray S) (o : Label S), FirstTests r (r.K ^ (l + 2)) σ o := by
  letI : Fintype (LayerPerm S) := Classical.choice (permutations_finite (Label S))
  letI : Fintype (Bool → LayerPerm S) :=
    Classical.choice (arrows_finite (fun _ : Bool => Equiv.refl (Label S)))
  letI : Fintype (LayerArray S) := Classical.choice (arrows_finite
    (fun (_ : Label S) (_ : Bool) => Equiv.refl (Label S)))
  let X := r.K ^ (l + 2)
  let d := X / 4096
  obtain ⟨hflex, c, e, hc, he, hs⟩ := hseed
  obtain ⟨hq, _, htail⟩ := Construction.first_tail_room r hl hlo hhi
  have hlarge := r.large
  have hX : r.K ≤ X := le_power_of_positive (by omega) (by omega)
  have hX2 : X * X ≤ Fintype.card F := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_right (by omega : 1 ≤ X) (show 2 ≤ 120 by omega)).trans hlo
  have hq' : 400000 ≤ Fintype.card F := by
    have hX' : 65536 ≤ X := hlarge.trans hX
    exact (show 400000 ≤ 65536 * 65536 by omega).trans
      ((Nat.mul_le_mul hX' hX').trans hX2)
  have hqX : X ≤ Fintype.card F := (le_right_factor (by omega)).trans hX2
  have hd : 128 * (d + 1) ≤ Fintype.card F := by unfold d; omega
  have hk : 200000 * Fintype.card F ≤ Fintype.card (Label S) := by
    rw [label_card]
    exact Nat.mul_le_mul_right _ (by omega)
  have hroom : 1 + 15010 * Fintype.card F ≤ Fintype.card (Label S) / 12 := by omega
  have hm : d ≤ Fintype.card F / r.seed := by
    apply (Nat.le_div_iff_mul_le r.seed_pos).mpr
    exact (Nat.mul_le_mul (show d ≤ X by unfold d; omega)
      (r.seed_le.trans hX)).trans hX2
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Label S) by omega)
  obtain ⟨U, hU, hdir⟩ := directed_slots (I := Label S)
    (Fintype.card (Label S) / 3) (by omega)
  have hr := layer_room hU (by omega) hp
  have hpos := admissible_positive hU (by omega) hp
  have hbad := retention_budget (r := r) (d := d) hq htail hpos
    (edge_retention hr hp (by omega) hd hroom hc he (retention_arithmetic hs hm))
  obtain ⟨σ, hσ⟩ := first_of_rare_retention hU hdir hp o hl hlo hhi hflex hbad
  exact ⟨σ, o, hσ⟩

end Base

namespace Construction

/-- A reduction to the intermediate and closing placement problems.
    The base placement tests follow from the numerical lower bounds
    on the fixed rates and the stated field interval. -/
theorem placement_goals_of_later {r : Rates} (hs : Base.SeedRoom r)
    {l : ℕ} {F : Type} [Field F] [Fintype F] {S : Set F} (hl : 1 ≤ l)
    (hlo : (r.K ^ (l + 2)) ^ 120 ≤ Fintype.card F)
    (hhi : Fintype.card F ≤ (r.K ^ (l + 2)) ^ 240)
    (hp : Fintype.card ↥S = Fintype.card F / 2)
    (ha : CanAdvance (Base.Label S) r (Fintype.card F) (r.K ^ (l + 2)) l)
    (hc : CanClose (Base.Label S) r (Fintype.card F) (r.K ^ (l + 2)) l) :
    PlacementGoals r l F S :=
  ⟨Base.first_tests_exists hs hl hlo hhi hp, ha, hc⟩

theorem refute_of_later_placements (r : Rates) (hs : Base.SeedRoom r) (L : ℕ)
    (h : ∀ (l : ℕ) (F : Type) [Field F] [Fintype F] (S : Set F), L ≤ l → 1 ≤ l →
      (r.K ^ (l + 2)) ^ 120 ≤ Fintype.card F →
      Fintype.card F ≤ (r.K ^ (l + 2)) ^ 240 →
      Fintype.card ↥S = Fintype.card F / 2 →
      CanAdvance (Base.Label S) r (Fintype.card F) (r.K ^ (l + 2)) l ∧
      CanClose (Base.Label S) r (Fintype.card F) (r.K ^ (l + 2)) l) :
    ¬PolylogDiameter := by
  apply refute_of_finite_tests r
  apply unbounded_of_prime_placements r L
  intro l p inst hL hl hlo hhi S hp
  letI : Field (ZMod p) := residueField p
  have hlo' : (r.K ^ (l + 2)) ^ 120 ≤ Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact hlo
  have hhi' : Fintype.card (ZMod p) ≤ (r.K ^ (l + 2)) ^ 240 := by
    rw [ZMod.card]
    exact hhi
  obtain ⟨ha, hc⟩ := h l (ZMod p) S hL hl hlo' hhi' hp
  exact placement_goals_of_later hs hl hlo' hhi' hp ha hc

end Construction

end

end FE207




namespace FE207

open scoped Classical

noncomputable section

open Sampling

/-- Counting distinct partners before transport prevents loss of the
    reserved position at successive levels. -/
theorem distinct_partners_transfer {I : Type*} [Fintype I] {o d : I}
    (e : I ≃ I) (hd : e d = o) (P Q : I → Prop)
    (h : ∀ j, d ≠ j → P (e j) → Q j) :
    tally (fun i => o ≠ i ∧ P i) ≤ tally (fun j => d ≠ j ∧ Q j) := by
  rw [← tally_equiv e (fun i => o ≠ i ∧ P i)]
  apply tally_mono
  rintro j ⟨hn, hp⟩
  have hdj : d ≠ j := by
    intro he
    subst j
    exact hn hd.symm
  exact ⟨hdj, h j hdj hp⟩

namespace Base

variable {F : Type*} [Field F] [Fintype F] {S : Set F}

/-- The first placement already gives the stronger count excluding
    the designated label itself. -/
theorem first_distinct_partners {r : Rates} {X : ℕ} {σ : LayerArray S}
    {o : Label S} (h : FirstTests r X σ o) :
    Fintype.card (Label S) ≤ r.seed * tally (fun j => o ≠ j ∧
      (Piece.combine (fun i => piece (σ i))).Flex 4 o j) := by
  obtain ⟨_, _, _, _, _, _, _, _, hf⟩ := h
  refine hf.trans (Nat.mul_le_mul_left _ (tally_mono ?_))
  rintro j ⟨hoj, htrial⟩
  exact ⟨hoj, first_flexible σ hoj htrial⟩

end Base

namespace Sampling

section Rows

variable {I α : Type*}

/-- A coordinate of a single array of choices. -/
def rowSlot (i : I) : Slot (I → α) α where
  get := fun v => v i
  put := fun v a j => if j = i then a else v j
  get_put := by
    intro v a
    simp
  put_get := by
    intro v
    funext j
    by_cases h : j = i <;> simp [h]
  put_put := by
    intro v a b
    funext j
    by_cases h : j = i <;> simp [h]

theorem rowSlot_same (i : I) (v : I → α) (a : α) :
    (rowSlot i).put v a i = a := (rowSlot i).get_put v a

theorem rowSlot_other {i j : I} (h : j ≠ i) (v : I → α) (a : α) :
    (rowSlot i).put v a j = v j := by
  change (if j = i then a else v j) = v j
  rw [ite_eq_right h]

variable [Fintype I] [Fintype α] [Fintype (I → α)]

/-- A product sample can be restricted by observations of some rows.
    Every row in the mask remains freely replaceable. -/
def RowsFree (P : (I → α) → Prop) (L : I → α → Prop) (T : I → Prop) : Prop :=
  ∀ v, P v → ∀ i, T i → L i (v i) ∧
    ∀ z, L i z → P ((rowSlot i).put v z)

theorem rows_upper (P : (I → α) → Prop) (L H : I → α → Prop) (T : I → Prop)
    (base : α) {a b d : ℕ} (hb : 0 < b) (hm : tally T * a ≤ d * b)
    (hf : RowsFree P L T) (hl : ∀ i, T i → Scarce (L i) b a (H i)) :
    Scarce P (2 ^ d) 1 (fun v => 3 * d ≤ tally (fun i => T i ∧ H i (v i))) := by
  let E : I → (I → α) → Prop := fun i v => H i (v i)
  have hu : Scarce P (2 ^ d) 1 (fun v => 3 * d ≤ hits E (counted T) v) := by
    apply scarce_upper_const P E (counted T) hb hm
    intro i hi t _ hn
    have hti := mem_counted.mp hi
    let Q := prior P E t
    unfold Scarce
    apply (rowSlot i).test_upper (P := Q) (D := L i) (H := H i) base (hl i hti)
    · exact fun v hv => (hf v hv.1 i hti).1
    · intro v hv z hz
      refine ⟨(hf v hv.1 i hti).2 z hz, ?_⟩
      intro j hj
      have hji : j ≠ i := fun he => hn (he ▸ hj)
      unfold E
      rw [rowSlot_other hji]
      exact hv.2 j hj
  apply hu.restrictEvent
  intro v _ he
  rw [hits_counted]
  exact he

theorem rows_lower (P : (I → α) → Prop) (L H : I → α → Prop) (T : I → Prop)
    (base : α) {c d m : ℕ} (hc : 0 < c) (hm : 2 * c * (m + d) ≤ tally T)
    (hf : RowsFree P L T)
    (hl : ∀ i, T i → tally (L i) ≤ tally (fun z => L i z ∧ H i z) * c) :
    Scarce P (2 ^ d) 1 (fun v => tally (fun i => T i ∧ H i (v i)) ≤ m) := by
  let E : I → (I → α) → Prop := fun i v => H i (v i)
  have hu : Scarce P (2 ^ d) 1 (fun v => hits E (counted T) v ≤ m) := by
    apply scarce_lower_const P E (counted T) hc hm
    intro i hi t _ hn
    have hti := mem_counted.mp hi
    let Q := prior P (fun j v => ¬E j v) t
    have hkeep : ∀ v, Q v → ∀ z, L i z → Q ((rowSlot i).put v z) := by
      intro v hv z hz
      refine ⟨(hf v hv.1 i hti).2 z hz, ?_⟩
      intro j hj
      have hji : j ≠ i := fun he => hn (he ▸ hj)
      unfold E
      rw [rowSlot_other hji]
      exact hv.2 j hj
    have hmass : tally (L i) * 1 ≤ tally (fun z => L i z ∧ H i z) * c := by
      rw [Nat.mul_one]
      exact hl i hti
    have h := (rowSlot i).test_lower (P := Q) (D := L i) (H := H i) base hmass
      (fun v hv => (hf v hv.1 i hti).1) hkeep
    rw [Nat.mul_one] at h
    exact h
  apply hu.restrictEvent
  intro v _ he
  rw [hits_counted]
  exact he

/-- An adaptive mask may be revealed first if changing a selected
    row preserves the entire mask. -/
theorem rows_adaptive_lower (L H : I → α → Prop) (T : (I → α) → I → Prop)
    (base : α) {c d m : ℕ} (hc : 0 < c)
    (stable : ∀ v i, T v i → ∀ z, T ((rowSlot i).put v z) = T v)
    (hl : ∀ v i, T v i → tally (L i) ≤ tally (fun z => L i z ∧ H i z) * c) :
    Scarce (fun v => ∀ i, L i (v i)) (2 ^ d) 1 (fun v =>
      2 * c * (m + d) ≤ tally (T v) ∧ tally (fun i => T v i ∧ H i (v i)) ≤ m) := by
  apply scarce_fibers T
  intro v _
  let Q : (I → α) → Prop := fun w => (∀ i, L i (w i)) ∧ T w = T v
  have hf : RowsFree Q L (T v) := by
    intro w hw i hi
    refine ⟨hw.1 i, ?_⟩
    intro z hz
    have hi' : T w i := by rw [hw.2]; exact hi
    refine ⟨?_, (stable w i hi' z).trans hw.2⟩
    intro j
    by_cases hji : j = i
    · subst j
      rw [rowSlot_same]
      exact hz
    · rw [rowSlot_other hji]
      exact hw.1 j
  by_cases hm : 2 * c * (m + d) ≤ tally (T v)
  · apply (rows_lower Q L H (T v) base hc hm hf (hl v)).restrictEvent
    intro w hw hbad
    rw [← hw.2]
    exact hbad.2
  · apply scarce_impossible
    intro w hw hbad
    apply hm
    rw [← hw.2]
    exact hbad.1

end Rows

namespace Plan

variable {I : Type*} [Fintype I] [Fintype (I ≃ I)] (A : Plan I I)

/-- A dyadic version of the free-position lower tail. The hit set
    may be much smaller than the number of positions tested. -/
theorem query_few {D : I → Prop} {P : (I ≃ I) → Prop} {s n m d : ℕ}
    (h : A.Stable D P) (t : Finset I)
    (hc : A.Capacity (fun i => D i ∨ i ∈ t) s) (hk : 0 < Fintype.card I)
    (hd : ∀ i ∈ t, ¬D i) (hf : ∀ i ∈ t, A.free i)
    (H : I → Prop) (hn : n + tally D ≤ tally H)
    (ha : ∀ i ∈ t, ∀ b, H b → A.Allows i b)
    (hm : 2 * Fintype.card I ^ 3 * (m + d) ≤ t.card * (n * (s * s))) :
    Scarce P (2 ^ d) 1
      (fun τ => hits (fun i (v : I ≃ I) => H (v i)) t τ ≤ m) := by
  let a := n * (s * s)
  let b := Fintype.card I ^ 3
  let p : ℝ := (a : ℝ) / (b : ℝ)
  have hb : 0 < b := pow_pos hk 3
  have htail := A.query_lower h t hc hk hd hf H hn ha m
  apply scarce_of_exp htail
  rw [Finset.sum_const, nsmul_eq_mul]
  have hbound : ((m : ℝ) + d) * 2 ≤ (t.card : ℝ) * p := by
    unfold p
    rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hb)]
    have hm' : 2 * (b : ℝ) * ((m : ℝ) + d) ≤ (t.card : ℝ) * (a : ℝ) := by
      exact_mod_cast (show 2 * b * (m + d) ≤ t.card * a from hm)
    linarith only [hm']
  have hlog : Real.log 2 ≤ 1 := by
    have h' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h']
  have hlog' := mul_le_mul_of_nonneg_left hlog
    (add_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg d) : (0 : ℝ) ≤ _)
  change (t.card : ℝ) * (-(p / 2)) + (m : ℝ) * Real.log 2 +
    (d : ℝ) * Real.log 2 ≤ 0
  linarith only [hbound, hlog']

end Plan

/-- One permutation per child. The common reserve is placed in the
    position named by that child. -/
abbrev Deck (I : Type*) := I → I ≃ I

/-- The slack s is a fraction of the number of labels. The integer c
    bounds the reciprocal success probability of a free match. -/
structure Batch (I : Type*) [Fintype I] where
  pin : I
  rule : I → Plan I I
  clean : I → I → Prop
  s : ℕ
  c : ℕ
  pos : 0 < s
  cost_pos : 0 < c
  cubic : Fintype.card I ^ 3 ≤ c * (s * (s * s))
  pin_ok : ∀ i, (rule i).Allows i pin
  cap : ∀ i D, tally D ≤ s + 2 → (rule i).Capacity D s
  rich : ∀ i a, s + 2 ≤ tally (fun b => clean a b ∧ ¬(rule i).short b)

namespace Batch

variable {I : Type*} [Fintype I] (A : Batch I)

def Row (i : I) (τ : I ≃ I) : Prop := (A.rule i).Fits τ ∧ τ i = A.pin

def Sample (σ : Deck I) : Prop := ∀ i, A.Row i (σ i)

include A in
theorem order_pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨A.pin⟩

theorem pinned_cap (i : I) : (A.rule i).Capacity (fun k => i = k) A.s :=
  A.cap i _ ((tally_index_eq i).trans (by omega))

theorem row_exists (i : I) : ∃ τ, A.Row i τ := by
  let D : I → Prop := fun k => i = k
  have hc : (A.rule i).Capacity D 1 :=
    (A.rule i).capacity_mono (A.pinned_cap i) (fun _ h => h) A.pos
  have hp : ∀ j, D j → (A.rule i).Allows j (Equiv.swap i A.pin j) := by
    intro j hj
    change i = j at hj
    subst j
    rw [Equiv.swap_apply_left]
    exact A.pin_ok i
  obtain ⟨τ, hf, he⟩ := (A.rule i).arrange hc (Equiv.swap i A.pin) hp
  refine ⟨τ, hf, ?_⟩
  rw [he i rfl, Equiv.swap_apply_left]

theorem sample_exists : ∃ σ, A.Sample σ :=
  ⟨fun i => Classical.choose (A.row_exists i),
    fun i => Classical.choose_spec (A.row_exists i)⟩

theorem replace {σ : Deck I} (h : A.Sample σ) {i : I} {τ : I ≃ I}
    (ht : A.Row i τ) : A.Sample ((rowSlot i).put σ τ) := by
  intro j
  by_cases he : j = i
  · subst j
    rw [rowSlot_same]
    exact ht
  · rw [rowSlot_other he]
    exact h j

theorem stable (i : I) : (A.rule i).Stable (fun k => i = k) (A.Row i) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro τ h j l hj hl hj' hl'
  refine ⟨(A.rule i).fits_switch h.1 hj' hl', ?_⟩
  rw [switch_other hj hl]
  exact h.2

/-- A clean last segment may be prescribed or sampled from a free
    position. -/
def Eligible (i j : I) : Prop :=
  (A.rule i).free j ∨ ∀ b, (A.rule i).Allows j b → A.clean A.pin b

def Joint (g a : I) (τ : I ≃ I) : Prop :=
  A.clean A.pin (τ g) ∧ A.clean A.pin (τ a)

def Site (g a j : I) : Prop :=
  g ≠ j ∧ a ≠ j ∧ (A.rule g).outgoing j ∧ (A.rule a).free j ∧
    A.Eligible j g ∧ A.Eligible j a

def Route (g a h : I) (σ : Deck I) (j : I) : Prop :=
  g ≠ j ∧ a ≠ j ∧ A.Joint g a (σ j) ∧ (a ≠ g → A.clean h (σ a j))

def need (d m : ℕ) : ℕ := 2 * A.c * (m + d)

def needPair (d m : ℕ) : ℕ := 2 * (A.c * A.c) * (m + d)

def listFloor (d m : ℕ) : ℕ := A.need d (A.need d (A.needPair d m)) + 1

theorem le_need (d m : ℕ) : m ≤ A.need d m := by
  have hc := A.cost_pos
  unfold need
  exact (Nat.le_add_right m d).trans (le_left_factor (by omega))

theorem capacity_mask (i : I) (t : Finset I) (ht : t.card ≤ A.s) :
    (A.rule i).Capacity (fun k => i = k ∨ k ∈ t) A.s := by
  have he : tally (fun k => k ∈ t) = t.card := by
    rw [tally_counted]
    congr 1
    ext j
    rw [mem_counted]
  apply A.cap
  exact (tally_or_le _ _).trans
    ((Nat.add_le_add (tally_index_eq i) (le_of_eq he)).trans (by omega))

section SingleRow

variable [Fintype (I ≃ I)]

/-- Condition on the pin and possibly a match already made in the
    same row. At least s of the clean nonshort labels are still unused. -/
theorem clean_mass {i j : I} {D : I → Prop} {P : (I ≃ I) → Prop}
    (h : (A.rule i).Stable D P) (hd : tally D ≤ 2)
    (hj : ¬D j) (hel : A.Eligible i j) :
    tally P ≤ tally (fun τ => P τ ∧ A.clean A.pin (τ j)) * A.c := by
  rcases hel with hf | hforce
  · let H : I → Prop := fun b => A.clean A.pin b ∧ ¬(A.rule i).short b
    have hc := A.cap i D (by omega)
    have hm : tally P * (A.s * (A.s * A.s)) ≤
        tally (fun τ => P τ ∧ H (τ j)) * Fintype.card I ^ 3 := by
      apply (A.rule i).lower_set h hc hj hf H (fun _ hb =>
        (A.rule i).allows_free hf hb.2)
      intro τ _
      let Used : I → Prop := fun b => ∃ k, D k ∧ τ k = b
      have hu : tally (fun b => H b ∧ Used b) ≤ 2 := by
        rw [← tally_equiv τ (fun b => H b ∧ Used b)]
        refine le_trans (tally_mono ?_) hd
        rintro k ⟨_, l, hl, he⟩
        exact (τ.injective he) ▸ hl
      have hsplit := tally_split H Used
      have hrich : A.s + 2 ≤ tally H := A.rich i A.pin
      have hav : A.s ≤ tally (fun b => H b ∧ ¬Used b) := by omega
      exact hav
    have ht : tally (fun τ => P τ ∧ H (τ j)) ≤
        tally (fun τ => P τ ∧ A.clean A.pin (τ j)) :=
      tally_mono (fun _ hτ => ⟨hτ.1, hτ.2.1⟩)
    have hpos := Nat.mul_pos A.pos (Nat.mul_pos A.pos A.pos)
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [Nat.mul_comm _ (tally P)]
    exact hm.trans ((Nat.mul_le_mul ht A.cubic).trans (le_of_eq (by ring)))
  · refine le_trans (tally_mono ?_) (le_right_factor A.cost_pos)
    intro τ hτ
    exact ⟨hτ, hforce _ (h.1 τ hτ j)⟩

/-- Two clean final segments, including coincident starts. -/
theorem joint_mass {i g a : I} (hg : g ≠ i) (ha : a ≠ i)
    (eg : A.Eligible i g) (ea : A.Eligible i a) :
    tally (A.Row i) ≤ tally (fun τ => A.Row i τ ∧ A.Joint g a τ) * (A.c * A.c) := by
  let P : (I ≃ I) → Prop := fun τ => A.Row i τ ∧ A.clean A.pin (τ g)
  let D : I → Prop := fun k => i = k ∨ g = k
  have h₁ : tally (A.Row i) ≤ tally P * A.c :=
    A.clean_mass (A.stable i) ((tally_index_eq i).trans (by omega)) (Ne.symm hg) eg
  have h₂ : tally P ≤ tally (fun τ => P τ ∧ A.clean A.pin (τ a)) * A.c := by
    by_cases hga : g = a
    · subst a
      refine le_trans (tally_mono ?_) (le_right_factor A.cost_pos)
      exact fun _ hτ => ⟨hτ, hτ.2⟩
    have hs : (A.rule i).Stable D P := by
      refine ⟨fun _ h => h.1.1, ?_⟩
      intro τ h k l hk hl he hf
      have hik : i ≠ k := fun h' => hk (Or.inl h')
      have hil : i ≠ l := fun h' => hl (Or.inl h')
      have hgk : g ≠ k := fun h' => hk (Or.inr h')
      have hgl : g ≠ l := fun h' => hl (Or.inr h')
      refine ⟨⟨(A.rule i).fits_switch h.1.1 he hf, ?_⟩, ?_⟩
      · rw [switch_other hik hil]
        exact h.1.2
      · rw [switch_other hgk hgl]
        exact h.2
    have hD : tally D ≤ 2 :=
      (tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq i) (tally_index_eq g))
    exact A.clean_mass hs hD (fun h => h.elim (Ne.symm ha) hga) ea
  refine h₁.trans ((Nat.mul_le_mul_right _ h₂).trans ?_)
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ (tally_mono ?_)
  rintro τ ⟨⟨hr, hg'⟩, ha'⟩
  exact ⟨hr, hg', ha'⟩

/-- A small list of labels hits many specified free outgoing
    positions, even if the list consists entirely of short labels. -/
theorem outgoing_few (i : I) (T L : I → Prop) {d m : ℕ}
    (ht : A.s ≤ tally T) (ho : ∀ j, T j → i ≠ j ∧ (A.rule i).outgoing j)
    (hl : A.need d m + 1 ≤ tally L) :
    Scarce (A.Row i) (2 ^ d) 1 (fun τ => tally (fun j => T j ∧ L (τ j)) ≤ m) := by
  obtain ⟨t, hsub, ht'⟩ := Construction.subset_of_size (counted T) ht
  have he : ∀ j ∈ t, i ≠ j ∧ (A.rule i).outgoing j :=
    fun j hj => ho j (mem_counted.mp (hsub hj))
  have hm : 2 * Fintype.card I ^ 3 * (m + d) ≤
      t.card * (A.need d m * (A.s * A.s)) := by
    rw [ht']
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 A.cubic)).trans
      (le_of_eq (by unfold need; ring))
  have hf : ∀ j ∈ t, (A.rule i).free j := by
    intro j hj
    apply (A.rule i).outgoing_free
    exact (he j hj).2
  have ha : ∀ j ∈ t, ∀ b, L b → (A.rule i).Allows j b := by
    intro j hj b _
    apply (A.rule i).allows_outgoing
    exact (he j hj).2
  have hu := (A.rule i).query_few (A.stable i) t (A.capacity_mask i t ht'.le)
    A.order_pos (fun j hj => (he j hj).1) hf L
    ((Nat.add_le_add le_rfl (tally_index_eq i)).trans hl) ha hm
  apply hu.restrictEvent
  intro τ _ hb
  refine le_trans ?_ hb
  rw [hits, tally_counted]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hjt, hL⟩ := Finset.mem_filter.mp hj
  exact mem_counted.mpr ⟨mem_counted.mp (hsub hjt), hL⟩

/-- In the other starting child we can fix the name h of the
    entrance in advance and take a union over its possible values. -/
theorem clean_few (i h : I) (T : I → Prop) {d m : ℕ}
    (ht : A.need d m ≤ tally T) (hs : tally T ≤ A.s)
    (hf : ∀ j, T j → i ≠ j ∧ (A.rule i).free j) :
    Scarce (A.Row i) (2 ^ d) 1
      (fun τ => tally (fun j => T j ∧ A.clean h (τ j)) ≤ m) := by
  let H : I → Prop := fun b => A.clean h b ∧ ¬(A.rule i).short b
  have hh : A.s + tally (fun j => i = j) ≤ tally H :=
    (Nat.add_le_add le_rfl ((tally_index_eq i).trans (by omega))).trans (A.rich i h)
  have hm : 2 * Fintype.card I ^ 3 * (m + d) ≤
      (counted T).card * (A.s * (A.s * A.s)) := by
    calc
      _ ≤ 2 * (A.c * (A.s * (A.s * A.s))) * (m + d) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ A.cubic)
      _ = A.need d m * (A.s * (A.s * A.s)) := by unfold need; ring
      _ ≤ _ := Nat.mul_le_mul_right _ ht
  have hu := (A.rule i).query_few (A.stable i) (counted T)
    (A.capacity_mask i _ hs) A.order_pos
    (fun j hj => (hf j (mem_counted.mp hj)).1)
    (fun j hj => (hf j (mem_counted.mp hj)).2) H hh
    (fun j hj _ hb => (A.rule i).allows_free (hf j (mem_counted.mp hj)).2 hb.2) hm
  apply hu.restrictEvent
  intro τ _ hb
  rw [hits_counted]
  refine le_trans (tally_mono ?_) hb
  exact fun _ hj => ⟨hj.1, hj.2.1⟩

/-- A fixed mask may include the pinned position. Only that position
    is charged outside the intersection tail. -/
theorem intersection_few (i : I) (T H : I → Prop) {d : ℕ}
    (ht : tally T ≤ A.s) (hm : tally T * tally H ≤ d * A.s) :
    Scarce (A.Row i) (2 ^ d) 1 (fun τ =>
      1 + 3 * d < tally (fun j => T j ∧ H (τ j))) := by
  let E : I → Prop := fun j => T j ∧ i ≠ j
  have he : tally E ≤ tally T := tally_mono (fun _ h => h.1)
  have hc : (A.rule i).Capacity (fun j => i = j ∨ E j) A.s := by
    apply A.cap
    have h := he.trans ht
    exact (tally_or_le _ _).trans
      ((Nat.add_le_add (tally_index_eq i) h).trans (by omega))
  have hu := (A.rule i).intersection_tail (A.stable i) E H hc A.pos
    (fun _ h => h.2) ((Nat.mul_le_mul_right _ he).trans hm)
  apply hu.restrictEvent
  intro τ _ hb
  have hs : ∀ j, T j ∧ H (τ j) → i = j ∨ E j ∧ H (τ j) := by
    rintro j ⟨hj, hh⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr ⟨⟨hj, hij⟩, hh⟩
  have hh := (tally_mono hs).trans ((tally_or_le _ _).trans
    (Nat.add_le_add (tally_index_eq i) le_rfl))
  omega

end SingleRow

section Arrays

variable [Fintype (I ≃ I)] [Fintype (Deck I)]

theorem positive : 0 < tally A.Sample := tally_pos_of_exists A.sample_exists

/-- A mask computed from row g is independent of a different row i. -/
theorem cross_few {g i : I} (hig : i ≠ g) (T : (I ≃ I) → I → Prop)
    (H : I → Prop) {d : ℕ} (ht : ∀ τ, tally (T τ) ≤ A.s)
    (hm : ∀ τ, tally (T τ) * tally H ≤ d * A.s) :
    Scarce A.Sample (2 ^ d) 1 (fun σ =>
      1 + 3 * d < tally (fun j => T (σ g) j ∧ H (σ i j))) := by
  let E : Deck I → (I ≃ I) → Prop := fun σ τ =>
    1 + 3 * d < tally (fun j => T (σ g) j ∧ H (τ j))
  apply (rowSlot i).local_bad (Equiv.refl _) (A.Row i) E
  · exact fun σ hσ => hσ i
  · exact fun σ hσ τ hτ => A.replace hσ hτ
  · exact fun σ _ => A.intersection_few i (T (σ g)) H (ht _) (hm _)
  · intro σ _ τ _ h
    rw [rowSlot_other (Ne.symm hig), rowSlot_same] at h
    exact h

/-- The incoming short positions at i are determined by the match
    at i in each destination row. A mask may depend on all of row g.
    The rows g and i cost at most two additional positions. -/
theorem incoming_few (g i : I) (T : (I ≃ I) → I → Prop)
    (H : I → Prop) {d : ℕ} (hm : ∀ τ, tally (T τ) * tally H ≤ d * A.s) :
    Scarce A.Sample (2 ^ d) 1 (fun σ =>
      2 + 3 * d < tally (fun j => T (σ g) j ∧ H (σ j i))) := by
  apply scarce_fibers (fun σ : Deck I => σ g)
  intro σ _
  let Q : Deck I → Prop := fun v => A.Sample v ∧ v g = σ g
  let M : I → Prop := fun j => T (σ g) j ∧ g ≠ j ∧ i ≠ j
  have he : tally M ≤ tally (T (σ g)) := tally_mono (fun _ h => h.1)
  have hf : RowsFree Q A.Row M := by
    intro v hv j hj
    refine ⟨hv.1 j, ?_⟩
    intro τ ht
    exact ⟨A.replace hv.1 ht, (rowSlot_other hj.2.1 v τ).trans hv.2⟩
  let K : I → (I ≃ I) → Prop := fun _ τ => H (τ i)
  have hl : ∀ j, M j → Scarce (A.Row j) A.s (tally H) (K j) := by
    intro j hj
    exact (A.rule j).upper_match (A.stable j) (A.pinned_cap j) (Ne.symm hj.2.2) H
  have hu := rows_upper Q A.Row K M (Equiv.refl _) A.pos
    ((Nat.mul_le_mul_right _ he).trans (hm _)) hf hl
  apply hu.restrictEvent
  intro v hv hb
  rw [hv.2] at hb
  have hs : ∀ j, T (σ g) j ∧ H (v j i) →
      g = j ∨ i = j ∨ M j ∧ K j (v j) := by
    rintro j ⟨hj, hh⟩
    by_cases hgj : g = j
    · exact Or.inl hgj
    by_cases hij : i = j
    · exact Or.inr (Or.inl hij)
    exact Or.inr (Or.inr ⟨⟨hj, hgj, hij⟩, hh⟩)
  have hh := (tally_mono hs).trans ((tally_or_le _ _).trans
    (Nat.add_le_add (tally_index_eq g) ((tally_or_le _ _).trans
      (Nat.add_le_add (tally_index_eq i) le_rfl))))
  omega

theorem column_few (i : I) (H : I → Prop) {d : ℕ}
    (hm : Fintype.card I * tally H ≤ d * A.s) :
    Scarce A.Sample (2 ^ d) 1 (fun σ =>
      2 + 3 * d < tally (fun j => H (σ j i))) := by
  have h := A.incoming_few i i (fun _ _ => True) H (d := d) (by
    intro τ
    rw [tally_true]
    exact hm)
  apply h.restrictEvent
  intro σ _ hb
  exact lt_of_lt_of_le hb (tally_mono (fun _ hj => ⟨True.intro, hj⟩))

/-- First expose only the child containing the edge. This also
    applies to the closing lists with prescribed final behavior. -/
theorem outgoing_tail (g : I) (T L : I → Prop) {d m : ℕ}
    (ht : A.s ≤ tally T) (ho : ∀ j, T j → g ≠ j ∧ (A.rule g).outgoing j)
    (hl : A.need d m + 1 ≤ tally L) :
    Scarce A.Sample (2 ^ d) 1
      (fun σ => tally (fun j => T j ∧ L (σ g j)) ≤ m) := by
  let H : Deck I → (I ≃ I) → Prop := fun _ τ =>
    tally (fun j => T j ∧ L (τ j)) ≤ m
  apply (rowSlot g).local_bad (Equiv.refl _) (A.Row g) H
  · exact fun _ h => h g
  · exact fun _ h _ ht' => A.replace h ht'
  · exact fun _ _ => A.outgoing_few g T L ht ho hl
  · intro σ _ τ _ hb
    rw [rowSlot_same] at hb
    exact hb

set_option maxHeartbeats 800000 in
/-- Simultaneous costs of the three exposures for one edge list.
    The first exposure sends the list to eligible outgoing positions.
    The second enforces the clean transition at a possible second
    start. The third enforces both clean last segments. -/
theorem retention_tail (g a h : I) (L : I → Prop) {d m : ℕ}
    (ht : A.s ≤ tally (A.Site g a))
    (hl : A.listFloor d m ≤ tally L) (hs : tally L ≤ A.s) :
    Scarce A.Sample (2 ^ d) 3 (fun σ =>
      tally (fun j => L (σ g j) ∧ A.Route g a h σ j) ≤ m) := by
  let N := A.needPair d m
  let f := A.need d N
  let S : Deck I → I → Prop := fun σ j => A.Site g a j ∧ L (σ g j)
  let T : Deck I → I → Prop := fun σ j =>
    S σ j ∧ (a ≠ g → A.clean h (σ a j))
  have h₁ : Scarce A.Sample (2 ^ d) 1 (fun σ => tally (S σ) ≤ f) :=
    A.outgoing_tail g (A.Site g a) L ht (fun _ hj => ⟨hj.1, hj.2.2.1⟩) hl
  have h₂ : Scarce A.Sample (2 ^ d) 1
      (fun σ => f < tally (S σ) ∧ tally (T σ) ≤ N) := by
    by_cases hag : a = g
    · apply scarce_impossible
      intro σ _ hb
      have he : tally (S σ) ≤ tally (T σ) :=
        tally_mono (fun _ hj => ⟨hj, fun hn => (hn hag).elim⟩)
      exact (not_lt_of_ge ((he.trans hb.2).trans (A.le_need d N))) hb.1
    let B : Deck I → (I ≃ I) → Prop := fun σ τ =>
      f < tally (S σ) ∧ tally (fun j => S σ j ∧ A.clean h (τ j)) ≤ N
    apply (rowSlot a).local_bad (Equiv.refl _) (A.Row a) B
    · exact fun _ hσ => hσ a
    · exact fun _ hσ _ hτ => A.replace hσ hτ
    · intro σ _
      by_cases hsize : f < tally (S σ)
      · have hcap : tally (S σ) ≤ A.s := by
          refine le_trans ?_ hs
          rw [← tally_equiv (σ g) L]
          exact tally_mono (fun _ hj => hj.2)
        have hfree : ∀ j, S σ j → a ≠ j ∧ (A.rule a).free j :=
          fun _ hj => ⟨hj.1.2.1, hj.1.2.2.2.1⟩
        exact (A.clean_few a h (S σ) (d := d) (m := N) hsize.le hcap hfree).restrictEvent
          (fun _ _ hb => hb.2)
      · exact scarce_impossible (fun _ _ hb => hsize hb.1)
    · intro σ _ τ _ hb
      have he : S ((rowSlot a).put σ τ) = S σ := by
        unfold S
        rw [rowSlot_other (Ne.symm hag)]
      unfold T at hb
      rw [he, rowSlot_same] at hb
      refine ⟨hb.1, le_trans (tally_mono ?_) hb.2⟩
      exact fun _ hj => ⟨hj.1, fun _ => hj.2⟩
  have hstable : ∀ σ j, T σ j → ∀ τ, T ((rowSlot j).put σ τ) = T σ := by
    intro σ j hj τ
    have hsite := hj.1.1
    unfold T S
    rw [rowSlot_other hsite.1, rowSlot_other hsite.2.1]
  have h₃ : Scarce A.Sample (2 ^ d) 1 (fun σ => N ≤ tally (T σ) ∧
      tally (fun j => T σ j ∧ A.Joint g a (σ j)) ≤ m) := by
    apply rows_adaptive_lower A.Row (fun _ => A.Joint g a) T (Equiv.refl _)
      (Nat.mul_pos A.cost_pos A.cost_pos) hstable
    intro σ j hj
    obtain ⟨hgj, haj, _, _, eg, ea⟩ := hj.1.1
    exact A.joint_mass hgj haj eg ea
  apply (h₁.union (h₂.union h₃)).restrictEvent
  intro σ _ hb
  by_cases hS : tally (S σ) ≤ f
  · exact Or.inl hS
  right
  by_cases hT : tally (T σ) ≤ N
  · exact Or.inl ⟨lt_of_not_ge hS, hT⟩
  refine Or.inr ⟨(lt_of_not_ge hT).le, le_trans (tally_mono ?_) hb⟩
  rintro j ⟨⟨⟨hsite, hL⟩, ha⟩, hj⟩
  exact ⟨hL, hsite.1, hsite.2.1, hj, ha⟩

end Arrays

end Batch

section Combine

variable {Ω : Type*} [Fintype Ω] {P B C : Ω → Prop} {D x y : ℕ}

theorem scarce_joint (h : Scarce P D x (fun w => ¬B w))
    (k : Scarce P D y (fun w => ¬C w)) :
    Scarce P D (x + y) (fun w => ¬(B w ∧ C w)) := by
  apply (h.union k).restrictEvent
  intro w _ hn
  by_cases hb : B w
  · exact Or.inr (fun hc => hn ⟨hb, hc⟩)
  · exact Or.inl hb

theorem scarce_success (h : Scarce P D x (fun w => ¬B w))
    (hp : 0 < tally P) (hx : x < D) : ∃ w, P w ∧ B w := by
  by_contra hn
  have hm : tally P ≤ tally (fun w => P w ∧ ¬B w) :=
    tally_mono (fun w hw => ⟨hw, fun hb => hn ⟨w, hw, hb⟩⟩)
  exact (not_lt_of_ge ((Nat.mul_le_mul_right D hm).trans h))
    (Nat.mul_lt_mul_of_pos_left hx hp)

end Combine

namespace Batch

variable {I X E : Type*} [Fintype I] (A : Batch I)

/-- X indexes short rows of the child before placement. E indexes
    the lists of its oriented edges. The extra outgoing mask W is
    available for the prescribed transitions at the final assembly. -/
structure Controls (R : X → I → Prop) (L : E → I → Prop) (H : I → Prop)
    (W : I → I → Prop) (u z m : ℕ) (σ : Deck I) : Prop where
  incoming : ∀ i, tally (fun j => H (σ j i)) ≤ u
  overlap : ∀ g x, tally (fun j => R x (σ g j) ∧ H (σ j g)) ≤ z
  other : ∀ g e i x, i ≠ g → tally (fun j => L e (σ g j) ∧ R x (σ i j)) ≤ z
  last : ∀ g e i, tally (fun j => L e (σ g j) ∧ H (σ j i)) ≤ z
  routed : ∀ g a h e, m < tally (fun j => L e (σ g j) ∧ A.Route g a h σ j)
  extra : ∀ g e, m < tally (fun j => W g j ∧ L e (σ g j))

/-- Numerical hypotheses for the six tests. H is the short row of
    the reserved label. Different exponents may be used for the full
    incoming columns and the intersections. -/
structure Room (R : X → I → Prop) (L : E → I → Prop) (H : I → Prop)
    (W : I → I → Prop) (p z d m : ℕ) : Prop where
  col : Fintype.card I * tally H ≤ p * A.s
  diag : ∀ x, tally (R x) * tally H ≤ z * A.s
  cross : ∀ e x, tally (L e) * tally (R x) ≤ z * A.s
  last : ∀ e, tally (L e) * tally H ≤ z * A.s
  lower : ∀ e, A.listFloor d m ≤ tally (L e)
  upper : ∀ e, tally (L e) ≤ A.s
  sites : ∀ g a, A.s ≤ tally (A.Site g a)
  extra : ∀ g, A.s ≤ tally (W g)
  out : ∀ g j, W g j → g ≠ j ∧ (A.rule g).outgoing j
  first : d ≤ p
  second : d ≤ z

def charge (k x e : ℕ) : ℕ :=
  k * 1 + (k * (x * 1) + (k * (e * (k * (x * 1))) +
    (k * (e * (k * 1)) + (k * (k * (k * (e * 3))) + k * (e * 1)))))

theorem charge_bound {k x e M : ℕ} (hM : 2 ≤ M) (hk : k ≤ M) (hx : x ≤ M)
    (he : e ≤ M) : charge k x e ≤ M ^ 7 := by
  have hp : 1 ≤ M := by omega
  have h₁ : k * 1 ≤ M ^ 4 := by
    rw [Nat.mul_one]
    exact hk.trans (le_power_of_positive hp (by omega))
  have h₂ (n : ℕ) (hn : n ≤ M) : k * (n * 1) ≤ M ^ 4 := by
    rw [Nat.mul_one]
    refine (Nat.mul_le_mul hk hn).trans ?_
    rw [← pow_two]
    exact Nat.pow_le_pow_right hp (by omega)
  have h₃ : k * (e * (k * 1)) ≤ M ^ 4 := by
    rw [Nat.mul_one]
    refine (Nat.mul_le_mul hk (Nat.mul_le_mul he hk)).trans ?_
    calc
      _ = M ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hp (by omega)
  have h₄ : k * (e * (k * (x * 1))) ≤ M ^ 4 := by
    rw [Nat.mul_one]
    exact (Nat.mul_le_mul hk (Nat.mul_le_mul he (Nat.mul_le_mul hk hx))).trans
      (le_of_eq (by ring))
  have h₅ : k * (k * (k * (e * 3))) ≤ M ^ 4 * 3 := by
    exact (Nat.mul_le_mul hk (Nat.mul_le_mul hk (Nat.mul_le_mul hk
      (Nat.mul_le_mul_right 3 he)))).trans (le_of_eq (by ring))
  have h₆ : 8 ≤ M ^ 3 := Nat.pow_le_pow_left hM 3
  calc
    _ ≤ M ^ 4 * 8 := by
      unfold charge
      have h' := h₂ x hx
      have h'' := h₂ e he
      omega
    _ ≤ M ^ 4 * M ^ 3 := Nat.mul_le_mul_left _ h₆
    _ = _ := by ring

section Uniform

variable [Fintype X] [Fintype E] [Fintype (I ≃ I)] [Fintype (Deck I)]
variable {R : X → I → Prop} {L : E → I → Prop} {H : I → Prop}
variable {W : I → I → Prop} {p z d m : ℕ}

theorem overlap_tail (hr : A.Room R L H W p z d m) (g : I) (x : X) :
    Scarce A.Sample (2 ^ d) 1 (fun σ =>
      ¬tally (fun j => R x (σ g j) ∧ H (σ j g)) ≤ 2 + 3 * z) := by
  have hu := A.incoming_few g g (fun τ j => R x (τ j)) H (d := z) (by
    intro τ
    rw [tally_equiv τ (R x)]
    exact hr.diag x)
  exact (hu.weaken (Nat.pow_le_pow_right (by omega) hr.second) le_rfl).restrictEvent
    (fun _ _ hn => lt_of_not_ge hn)

theorem other_tail (hr : A.Room R L H W p z d m) (g : I) (e : E) (i : I) (x : X) :
    Scarce A.Sample (2 ^ d) 1 (fun σ =>
      ¬(i ≠ g → tally (fun j => L e (σ g j) ∧ R x (σ i j)) ≤ 2 + 3 * z)) := by
  by_cases hig : i = g
  · exact scarce_impossible (fun _ _ hn => hn (fun h => (h hig).elim))
  have hu := A.cross_few hig (fun τ j => L e (τ j)) (R x) (d := z) (by
    intro τ
    rw [tally_equiv τ (L e)]
    exact hr.upper e) (by
    intro τ
    rw [tally_equiv τ (L e)]
    exact hr.cross e x)
  apply (hu.weaken (Nat.pow_le_pow_right (by omega) hr.second) le_rfl).restrictEvent
  intro σ _ hn
  have h : 2 + 3 * z < tally (fun j => L e (σ g j) ∧ R x (σ i j)) :=
    lt_of_not_ge (fun hh => hn (fun _ => hh))
  omega

theorem last_tail (hr : A.Room R L H W p z d m) (g : I) (e : E) (i : I) :
    Scarce A.Sample (2 ^ d) 1 (fun σ =>
      ¬tally (fun j => L e (σ g j) ∧ H (σ j i)) ≤ 2 + 3 * z) := by
  have hu := A.incoming_few g i (fun τ j => L e (τ j)) H (d := z) (by
    intro τ
    rw [tally_equiv τ (L e)]
    exact hr.last e)
  exact (hu.weaken (Nat.pow_le_pow_right (by omega) hr.second) le_rfl).restrictEvent
    (fun _ _ hn => lt_of_not_ge hn)

theorem route_tail (hr : A.Room R L H W p z d m) (g a h : I) (e : E) :
    Scarce A.Sample (2 ^ d) 3 (fun σ =>
      ¬m < tally (fun j => L e (σ g j) ∧ A.Route g a h σ j)) := by
  exact (A.retention_tail g a h (L e) (hr.sites g a) (hr.lower e)
    (hr.upper e)).restrictEvent (fun _ _ hn => le_of_not_gt hn)

theorem extra_tail (hr : A.Room R L H W p z d m) (g : I) (e : E) :
    Scarce A.Sample (2 ^ d) 1 (fun σ =>
      ¬m < tally (fun j => W g j ∧ L e (σ g j))) := by
  have h₀ : m ≤ A.needPair d m := by
    have hpos := Nat.mul_pos A.cost_pos A.cost_pos
    unfold needPair
    exact (Nat.le_add_right m d).trans (le_left_factor (by omega))
  have h₁ : m ≤ A.need d (A.needPair d m) := h₀.trans (A.le_need _ _)
  have h₂ : A.need d m + 1 ≤ tally (L e) := by
    refine le_trans ?_ (hr.lower e)
    unfold listFloor need
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add h₁ le_rfl)) le_rfl
  exact (A.outgoing_tail g (W g) (L e) (hr.extra g) (hr.out g) h₂).restrictEvent
    (fun _ _ hn => le_of_not_gt hn)

set_option maxHeartbeats 800000 in
/-- One union bound for the whole placed child family. In particular
    the possible entrance label h is universally quantified before a
    source or a deviation is selected. -/
theorem controls_tail (hr : A.Room R L H W p z d m) :
    Scarce A.Sample (2 ^ d) (charge (Fintype.card I) (Fintype.card X) (Fintype.card E))
      (fun σ => ¬A.Controls R L H W (2 + 3 * p) (2 + 3 * z) m σ) := by
  let C : I → Deck I → Prop := fun i σ => tally (fun j => H (σ j i)) ≤ 2 + 3 * p
  let B : I → X → Deck I → Prop := fun g x σ =>
    tally (fun j => R x (σ g j) ∧ H (σ j g)) ≤ 2 + 3 * z
  let O : I → E → I → X → Deck I → Prop := fun g e i x σ =>
    i ≠ g → tally (fun j => L e (σ g j) ∧ R x (σ i j)) ≤ 2 + 3 * z
  let J : I → E → I → Deck I → Prop := fun g e i σ =>
    tally (fun j => L e (σ g j) ∧ H (σ j i)) ≤ 2 + 3 * z
  let F : I → I → I → E → Deck I → Prop := fun g a h e σ =>
    m < tally (fun j => L e (σ g j) ∧ A.Route g a h σ j)
  let Y : I → E → Deck I → Prop := fun g e σ =>
    m < tally (fun j => W g j ∧ L e (σ g j))
  have hcol : ∀ i, Scarce A.Sample (2 ^ d) 1 (fun σ => ¬C i σ) := by
    intro i
    have hu := A.column_few i H hr.col
    exact (hu.weaken (Nat.pow_le_pow_right (by omega) hr.first) le_rfl).restrictEvent
      (fun _ _ hn => lt_of_not_ge hn)
  have hC := scarce_forall C hcol
  have hB := scarce_forall (fun g σ => ∀ x, B g x σ)
    (fun g => scarce_forall (B g) (A.overlap_tail hr g))
  have hO := scarce_forall (fun g σ => ∀ e i x, O g e i x σ)
    (fun g => scarce_forall (fun e σ => ∀ i x, O g e i x σ)
      (fun e => scarce_forall (fun i σ => ∀ x, O g e i x σ)
        (fun i => scarce_forall (O g e i) (A.other_tail hr g e i))))
  have hJ := scarce_forall (fun g σ => ∀ e i, J g e i σ)
    (fun g => scarce_forall (fun e σ => ∀ i, J g e i σ)
      (fun e => scarce_forall (J g e) (A.last_tail hr g e)))
  have hF := scarce_forall (fun g σ => ∀ a h e, F g a h e σ)
    (fun g => scarce_forall (fun a σ => ∀ h e, F g a h e σ)
      (fun a => scarce_forall (fun h σ => ∀ e, F g a h e σ)
        (fun h => scarce_forall (F g a h) (A.route_tail hr g a h))))
  have hY := scarce_forall (fun g σ => ∀ e, Y g e σ)
    (fun g => scarce_forall (Y g) (A.extra_tail hr g))
  have htot := scarce_joint hC (scarce_joint hB (scarce_joint hO
    (scarce_joint hJ (scarce_joint hF hY))))
  apply htot.restrictEvent
  rintro σ _ hn ⟨hc, hb, ho, hj, hf, hy⟩
  exact hn ⟨hc, hb, ho, hj, hf, hy⟩

end Uniform

/-- The probability space is local to this proof. The conclusion
    quantifies over actual permutations and gives deterministic counts. -/
theorem choose [Fintype X] [Fintype E]
    {R : X → I → Prop} {L : E → I → Prop} {H : I → Prop}
    {W : I → I → Prop} {p z d m M : ℕ}
    (hr : A.Room R L H W p z d m)
    (hM : 2 ≤ M) (hi : Fintype.card I ≤ M) (hx : Fintype.card X ≤ M)
    (he : Fintype.card E ≤ M) (hcost : M ^ 7 < 2 ^ d) :
    ∃ σ, A.Sample σ ∧ A.Controls R L H W (2 + 3 * p) (2 + 3 * z) m σ := by
  letI : Fintype (I ≃ I) := Classical.choice (permutations_finite I)
  letI : Fintype (Deck I) := Classical.choice (arrows_finite (fun _ : I => Equiv.refl I))
  exact scarce_success (A.controls_tail hr) A.positive
    ((charge_bound hM hi hx he).trans_lt hcost)

/-- Substitute the sampled name of a junction for the fixed entrance
    parameter, then pass from two named starts to all representatives. -/
theorem routed_all {R : X → I → Prop} {L : E → I → Prop}
    {H : I → Prop} {W : I → I → Prop} {u z m : ℕ} {σ : Deck I}
    (h : A.Controls R L H W u z m σ)
    (g a : I) (e : E) (S : I → Prop) (hs : ∀ i, S i → i = g ∨ i = a) :
    m < tally (fun j => L e (σ g j) ∧ ∀ i, S i →
      i ≠ j ∧ A.clean A.pin (σ j i) ∧ (i ≠ g → A.clean (σ i g) (σ i j))) := by
  refine lt_of_lt_of_le (h.routed g a (σ a g) e) (tally_mono ?_)
  rintro j ⟨hL, hgj, haj, ⟨hg, ha⟩, hsecond⟩
  refine ⟨hL, ?_⟩
  intro i hi
  rcases hs i hi with he | he
  · subst i
    exact ⟨hgj, hg, fun hn => (hn rfl).elim⟩
  · subst i
    exact ⟨haj, ha, hsecond⟩

end Batch

end Sampling

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling.Batch

variable {I X E : Type*} [Fintype I]

/-- Rounding down the available fraction of the positions loses at
    most a factor of two when computing the common inverse hit rate. -/
theorem slack_cube {k C : ℕ} (hC : 0 < C) (hk : C ≤ k) :
    k ^ 3 ≤ (2 * C) ^ 3 * (k / C * (k / C * (k / C))) := by
  have hs : 1 ≤ k / C := (Nat.le_div_iff_mul_le hC).mpr (by simpa using hk)
  have hsmall : C ≤ C * (k / C) := le_right_factor hs
  have hmod := Nat.mod_lt k hC
  have hdiv := Nat.mod_add_div k C
  have hu : k ≤ 2 * C * (k / C) := by
    rw [Nat.mul_assoc]
    omega
  exact (Nat.pow_le_pow_left hu 3).trans (le_of_eq (by ring))

/-- Sufficient deterministic pool sizes. When considering a
    prescribed position, count only other prescriptions competing
    for labels in the same pool. -/
def ofPools (pin : I) (rule : I → Plan I I) (clean : I → I → Prop)
    (C : ℕ) (hC : 0 < C) (hk : C ≤ Fintype.card I)
    (hp : ∀ i, (rule i).Allows i pin)
    (ho : ∀ i, 2 * (Fintype.card I / C) + 2 + tally (rule i).short ≤
      tally (rule i).outgoing)
    (hpool : ∀ i j, ¬(rule i).free j →
      2 * (Fintype.card I / C) + 2 + tally ((rule i).crowd j) ≤
        tally ((rule i).pool j))
    (hr : ∀ i a, Fintype.card I / C + 2 + tally (rule i).short ≤ tally (clean a)) :
    Batch I where
  pin := pin
  rule := rule
  clean := clean
  s := Fintype.card I / C
  c := (2 * C) ^ 3
  pos := (Nat.le_div_iff_mul_le hC).mpr (by simpa using hk)
  cost_pos := pow_pos (by omega) _
  cubic := slack_cube hC hk
  pin_ok := hp
  cap := by
    intro i D hd
    constructor
    · apply le_trans _ (ho i)
      omega
    · intro j hj
      apply le_trans _ (hpool i j hj)
      omega
  rich := by
    intro i a
    have hs := tally_split (clean a) (rule i).short
    have hl := hr i a
    have hu : tally (fun b => clean a b ∧ (rule i).short b) ≤ tally (rule i).short :=
      tally_mono (fun _ h => h.2)
    omega

variable (A : Batch I)

/-- The three exposures require a single constant loss in the list
    size, independent of the number of children and of the height. -/
theorem listFloor_bound (d m : ℕ) :
    A.listFloor d m ≤ 14 * A.c ^ 4 * (m + d) + 1 := by
  have hc : 1 ≤ A.c := A.cost_pos
  have hc₁ : A.c ≤ A.c ^ 4 := le_power_of_positive hc (by omega)
  have hc₂ : A.c ^ 2 ≤ A.c ^ 4 := Nat.pow_le_pow_right hc (by omega)
  have hd := Nat.le_add_left d m
  calc
    _ = 8 * A.c ^ 4 * (m + d) + 4 * A.c ^ 2 * d + 2 * A.c * d + 1 := by
      unfold listFloor need needPair
      ring
    _ ≤ 8 * A.c ^ 4 * (m + d) + 4 * A.c ^ 4 * (m + d) +
        2 * A.c ^ 4 * (m + d) + 1 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc₂) hd))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc₁) hd)) le_rfl
    _ = _ := by ring

/-- The same row bound pays for all types of intersection. -/
theorem room_of_uniform {R : X → I → Prop} {L : E → I → Prop}
    {H : I → Prop} {W : I → I → Prop} {B p z d m : ℕ}
    (hB : B ≤ A.s) (hp : Fintype.card I * B ≤ p * A.s)
    (hz : B * B ≤ z * A.s) (hdp : d ≤ p) (hdz : d ≤ z)
    (hr : ∀ x, tally (R x) ≤ B) (hh : tally H ≤ B)
    (hl : ∀ e, 14 * A.c ^ 4 * (m + d) + 1 ≤ tally (L e))
    (hu : ∀ e, tally (L e) ≤ B)
    (ht : ∀ g a, A.s ≤ tally (A.Site g a))
    (hw : ∀ g, A.s ≤ tally (W g))
    (ho : ∀ g j, W g j → g ≠ j ∧ (A.rule g).outgoing j) :
    A.Room R L H W p z d m :=
  ⟨(Nat.mul_le_mul_left _ hh).trans hp,
    fun x => (Nat.mul_le_mul (hr x) hh).trans hz,
    fun e x => (Nat.mul_le_mul (hu e) (hr x)).trans hz,
    fun e => (Nat.mul_le_mul (hu e) hh).trans hz,
    fun e => (A.listFloor_bound d m).trans (hl e),
    fun e => (hu e).trans hB, ht, hw, ho, hdp, hdz⟩

/-- At an intermediate stage the extra mask can be the same one
    used by a source with just one starting child. -/
theorem default_mask (g j : I) (h : A.Site g g j) :
    g ≠ j ∧ (A.rule g).outgoing j := ⟨h.1, h.2.2.1⟩

/-- An asymmetric choice of outgoing positions forces orientation of
    any scalar assembly whose short transitions are marked in the plans. -/
theorem scalar_orientation {V : Type*} (S : Assembly I V Unit)
    {σ : Deck I} (hσ : A.Sample σ) {R : ℕ}
    (hdir : ∀ i j, (A.rule i).outgoing j → ¬(A.rule j).outgoing i)
    (hshort : ∀ i j, i ≠ j → ∀ n, S.Segment i i j n → n < R →
      (A.rule i).short (σ i j)) : S.Oriented R := by
  have ho : ∀ i j, i ≠ j → ∀ n, S.Segment i i j n → n < R →
      (A.rule i).outgoing j := by
    intro i j hij n p hn
    exact (A.rule i).allows_short ((hσ i).1 j) (hshort i j hij n p hn)
  intro i j hij
  by_cases hi : (A.rule i).outgoing j
  · right
    intro n p
    exact le_of_not_gt (fun hn => hdir i j hi (ho j i (Ne.symm hij) n p hn))
  · left
    intro n p
    exact le_of_not_gt (fun hn => hi (ho i j hij n p hn))

/-- Convert the two-index test to a count valid simultaneously for
    every representative of an actual source in the glued graph. -/
theorem routed_representatives {V B : Type*} (G : Assembly I V B)
    {R : X → I → Prop} {L : E → I → Prop} {H : I → Prop}
    {W : I → I → Prop} {u z m : ℕ} {σ : Deck I}
    (h : A.Controls R L H W u z m σ) (g : I) (x : V) (e : E) :
    m < tally (fun j => L e (σ g j) ∧
      ∀ i w, G.inc i w = G.inc g x →
        i ≠ j ∧ A.clean A.pin (σ j i) ∧ (i ≠ g → A.clean (σ i g) (σ i j))) := by
  let U : I → Prop := fun i => ∃ w, G.inc i w = G.inc g x
  obtain ⟨a, ha⟩ : ∃ a, ∀ i, U i → i = g ∨ i = a := by
    by_cases hex : ∃ a, g ≠ a ∧ U a
    · obtain ⟨a, hga, w, hw⟩ := hex
      refine ⟨a, ?_⟩
      rintro i ⟨v, hv⟩
      by_cases hig : i = g
      · exact Or.inl hig
      exact Or.inr (G.two_children (Ne.symm hig) hga hv.symm hw.symm)
    · refine ⟨g, ?_⟩
      intro i hi
      by_cases hig : i = g
      · exact Or.inl hig
      exact (hex ⟨i, Ne.symm hig, hi⟩).elim
  refine lt_of_lt_of_le (A.routed_all h g a e U ha) (tally_mono ?_)
  rintro j ⟨hl, hj⟩
  exact ⟨hl, fun i w hw => hj i ⟨w, hw⟩⟩

end Sampling.Batch

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling.Batch

variable {J I X E B : Type*} [Fintype I]

/-- Each copy has its own prescription schedule. All deterministic
    choices of schedules are made before sampling the permutations. -/
def Cohort (A : J → Batch I) (v : J → Deck I) : Prop :=
  ∀ c, (A c).Sample (v c)

theorem cohort_replace {A : J → Batch I} {v : J → Deck I} (hv : Cohort A v)
    {c : J} {τ : Deck I} (ht : (A c).Sample τ) :
    Cohort A ((rowSlot c).put v τ) := by
  intro b
  by_cases hbc : b = c
  · subst b
    rw [rowSlot_same]
    exact ht
  · rw [rowSlot_other hbc]
    exact hv b

section Product

variable [Fintype (I ≃ I)] [Fintype (Deck I)] [Fintype (J → Deck I)]

theorem lift_copy {A : J → Batch I} (c : J) {D n : ℕ} {F : Deck I → Prop}
    (h : Scarce (A c).Sample D n F) :
    Scarce (Cohort A) D n (fun v => F (v c)) := by
  apply (rowSlot c).local_bad (fun _ => Equiv.refl I) (A c).Sample (fun _ => F)
  · exact fun _ hv => hv c
  · exact fun _ hv _ ht => cohort_replace hv ht
  · exact fun _ _ => h
  · intro v _ τ _ hb
    rw [rowSlot_same] at hb
    exact hb

/-- The mask may depend on the entire other copy. In particular it
    can encode a scalar distance in that copy after matching labels by
    region name. The list is the unpruned image in the first copy. -/
theorem between_tail (A : J → Batch I) (c b : J) (g : I)
    (T : Deck I → I → Prop) (L : I → Prop) {z d : ℕ} (hd : d ≤ z)
    (ht : b ≠ c → ∀ τ, tally (T τ) ≤ (A c).s)
    (hm : b ≠ c → ∀ τ, tally (T τ) * tally L ≤ z * (A c).s) :
    Scarce (Cohort A) (2 ^ d) 1 (fun v =>
      ¬(b ≠ c → tally (fun j => T (v b) j ∧ L (v c g j)) ≤ 1 + 3 * z)) := by
  by_cases hbc : b = c
  · exact scarce_impossible (fun _ _ hn => hn (fun h => (h hbc).elim))
  let F : (J → Deck I) → Deck I → Prop := fun v τ =>
    1 + 3 * z < tally (fun j => T (v b) j ∧ L (τ g j))
  apply (rowSlot c).local_bad (fun _ => Equiv.refl I) (A c).Sample F
  · exact fun _ hv => hv c
  · exact fun _ hv _ hτ => cohort_replace hv hτ
  · intro v _
    let H : Deck I → (I ≃ I) → Prop := fun _ π =>
      1 + 3 * z < tally (fun j => T (v b) j ∧ L (π j))
    apply (rowSlot g).local_bad (Equiv.refl I) ((A c).Row g) H
    · exact fun _ h => h g
    · exact fun _ h _ hπ => (A c).replace h hπ
    · intro τ _
      have hu := (A c).intersection_few g (T (v b)) L (ht hbc _) (hm hbc _)
      exact hu.weaken (Nat.pow_le_pow_right (by omega) hd) le_rfl
    · intro τ _ π _ he
      unfold F at he
      rw [rowSlot_same] at he
      exact he
  · intro v _ τ _ hn
    rw [rowSlot_other hbc, rowSlot_same] at hn
    exact lt_of_not_ge (fun he => hn (fun _ => he))

end Product

theorem family_charge {k x e r b M : ℕ} (hM : 2 ≤ M)
    (hk : k ≤ M) (hx : x ≤ M) (he : e ≤ M) (hr : r ≤ M) (hb : b ≤ M) :
    r * charge k x e + r * (r * (b * (k * (e * 1)))) ≤ M ^ 9 := by
  have h₁ : r * charge k x e ≤ M ^ 8 :=
    (Nat.mul_le_mul hr (charge_bound hM hk hx he)).trans (le_of_eq (by ring))
  have h₂ : r * (r * (b * (k * (e * 1)))) ≤ M ^ 8 := by
    rw [Nat.mul_one]
    calc
      _ ≤ M * (M * (M * (M * M))) :=
        Nat.mul_le_mul hr (Nat.mul_le_mul hr
          (Nat.mul_le_mul hb (Nat.mul_le_mul hk he)))
      _ = M ^ 5 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ 2 * M ^ 8 := by omega
    _ ≤ M * M ^ 8 := Nat.mul_le_mul_right _ hM
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- A single choice of all copies meets all within-copy tests and all
    between-copy intersection tests. The short masks may be indexed by
    local representatives, even when the quotient depends on the array. -/
theorem choose_copies [Fintype J] [Fintype X] [Fintype E] [Fintype B]
    (A : J → Batch I) (R : X → I → Prop) (L : E → I → Prop) (H : I → Prop)
    (Y : J → I → I → Prop) (T : J → J → B → Deck I → I → Prop)
    {p z d m M : ℕ} (hd : d ≤ z)
    (room : ∀ c, (A c).Room R L H (Y c) p z d m)
    (ht : ∀ c b, b ≠ c → ∀ x τ, tally (T c b x τ) ≤ (A c).s)
    (hm : ∀ c b, b ≠ c → ∀ x e τ, tally (T c b x τ) * tally (L e) ≤ z * (A c).s)
    (hM : 2 ≤ M) (hi : Fintype.card I ≤ M) (hx : Fintype.card X ≤ M)
    (he : Fintype.card E ≤ M) (hj : Fintype.card J ≤ M) (hb : Fintype.card B ≤ M)
    (hcost : M ^ 9 < 2 ^ d) :
    ∃ v, Cohort A v ∧
      (∀ c, (A c).Controls R L H (Y c) (2 + 3 * p) (2 + 3 * z) m (v c)) ∧
      ∀ c b x g e, b ≠ c →
        tally (fun j => T c b x (v b) j ∧ L e (v c g j)) ≤ 1 + 3 * z := by
  letI : Fintype (I ≃ I) := Classical.choice (permutations_finite I)
  letI : Fintype (Deck I) := Classical.choice (arrows_finite (fun _ : I => Equiv.refl I))
  letI : Fintype (J → Deck I) :=
    Classical.choice (arrows_finite (fun (_ : J) (_ : I) => Equiv.refl I))
  let C : J → (J → Deck I) → Prop := fun c v =>
    (A c).Controls R L H (Y c) (2 + 3 * p) (2 + 3 * z) m (v c)
  let Q : J → J → B → I → E → (J → Deck I) → Prop := fun c b x g e v =>
    b ≠ c → tally (fun j => T c b x (v b) j ∧ L e (v c g j)) ≤ 1 + 3 * z
  have hc : ∀ c, Scarce (Cohort A) (2 ^ d)
      (charge (Fintype.card I) (Fintype.card X) (Fintype.card E))
      (fun v => ¬C c v) := by
    intro c
    exact lift_copy (A := A) c ((A c).controls_tail (room c))
  have hq : ∀ c b x g e, Scarce (Cohort A) (2 ^ d) 1 (fun v => ¬Q c b x g e v) := by
    intro c b x g e
    exact between_tail A c b g (T c b x) (L e) hd
      (fun hn => ht c b hn x) (fun hn => hm c b hn x e)
  have h₁ := fun c b x g => scarce_forall (Q c b x g) (hq c b x g)
  have h₂ := fun c b x => scarce_forall (fun g v => ∀ e, Q c b x g e v) (h₁ c b x)
  have h₃ := fun c b => scarce_forall (fun x v => ∀ g e, Q c b x g e v) (h₂ c b)
  have h₄ := fun c => scarce_forall (fun b v => ∀ x g e, Q c b x g e v) (h₃ c)
  have h₅ := scarce_forall (fun c v => ∀ b x g e, Q c b x g e v) h₄
  have hgood := scarce_joint (scarce_forall C hc) h₅
  have hp : 0 < tally (Cohort A) := tally_pos_of_exists
    ⟨fun c => Classical.choose (A c).sample_exists,
      fun c => Classical.choose_spec (A c).sample_exists⟩
  exact scarce_success hgood hp ((family_charge hM hi hx he hj hb).trans_lt hcost)

end Sampling.Batch

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling.Batch

variable {I V W E : Type*} [Fintype I] [Fintype V]
variable (A : Batch I) (P : Piece I V W)
variable {σ : Deck I} {ρ u z m : ℕ} {L : E → I → Prop} {Y : I → I → Prop}

/-- Translate a short final scalar segment back to the child's
    original coordinates. The pinned position has the same name in
    every copy. -/
theorem placed_incoming (hσ : A.Sample σ) {i j : I}
    (h : (Piece.shadows (P.rows σ)).InShort ρ i j) :
    P.Short ρ (P.port A.pin false) (σ j i) := by
  have hs : (P.placed (σ j)).Short ρ ((P.placed (σ j)).port j false) i := by
    unfold Piece.Short
    rw [(P.placed (σ j)).at_port]
    exact h
  rw [P.placed_short] at hs
  change P.Short ρ (P.turn (σ j) (P.port j false)) (σ j i) at hs
  rw [P.turn_port, (hσ j).2] at hs
  exact hs

theorem placed_tests (hσ : A.Sample σ)
    (h : A.Controls (P.Short ρ) L (P.Short ρ (P.port A.pin false)) Y u z m σ)
    (hdir : ∀ i j, (A.rule i).outgoing j → ¬(A.rule j).outgoing i)
    (hshort : ∀ i b, A.pin ≠ b → P.Short ρ (P.port A.pin false) b →
      (A.rule i).short b) :
    P.PlacementTests σ ρ u z := by
  refine ⟨?_, ?_, ?_⟩
  · apply A.scalar_orientation (Piece.shadows (P.rows σ)) hσ hdir
    intro i j hij n p hn
    have he : A.pin ≠ σ i j := fun he =>
      hij ((σ i).injective ((hσ i).2.trans he))
    exact hshort i _ he (A.placed_incoming P hσ (i := j) (j := i) ⟨n, hn, p⟩)
  · intro i
    refine le_trans (tally_mono ?_) (h.incoming i)
    exact fun _ hj => A.placed_incoming P hσ hj
  · intro i x
    refine le_trans (tally_mono ?_) (h.overlap i (P.turn (σ i) x))
    rintro j ⟨hs, hj⟩
    refine ⟨?_, A.placed_incoming P hσ hj⟩
    change (P.placed (σ i)).Short ρ x j at hs
    rw [P.placed_short] at hs
    exact hs

theorem placed_sparse (hσ : A.Sample σ)
    (h : A.Controls (P.Short ρ) L (P.Short ρ (P.port A.pin false)) Y u z m σ)
    (g : I) (e : E) :
    Piece.SparseOn (P.rows σ) ρ z g (fun j => L e (σ g j)) := by
  constructor
  · intro i hig x
    refine le_trans (tally_mono ?_) (h.other g e i (P.turn (σ i) x) hig)
    rintro j ⟨hl, hs⟩
    change (P.placed (σ i)).Short ρ x j at hs
    rw [P.placed_short] at hs
    exact ⟨hl, hs⟩
  · intro i
    refine le_trans (tally_mono ?_) (h.last g e i)
    exact fun _ hj => ⟨hj.1, A.placed_incoming P hσ hj.2⟩

/-- Pass covers every actual start, including a different local
    starting vertex in a second child. -/
theorem placed_pass (hσ : A.Sample σ)
    (h : A.Controls (P.Short ρ) L (P.Short ρ (P.port A.pin false)) Y u z m σ)
    (hc : ∀ i j, A.clean i j →
      P.Clean ρ Bool.not i j ∧ P.Clean ρ Bool.not j i)
    (g : I) (x : V) (e : E) :
    m < tally (fun j => L e (σ g j) ∧ Piece.Pass (P.rows σ) ρ Bool.not g x j) := by
  have hr := A.routed_representatives (Piece.actual (P.rows σ)) h g x e
  refine lt_of_lt_of_le hr (tally_mono ?_)
  rintro j ⟨hl, hj⟩
  refine ⟨hl, ?_⟩
  intro i w hw
  obtain ⟨hij, hfinal, hother⟩ := hj i w hw
  refine ⟨hij, ?_, ?_⟩
  · change (P.placed (σ j)).Clean ρ Bool.not i j
    rw [P.placed_clean, (hσ j).2]
    exact (hc _ _ hfinal).2
  · intro hig
    change (P.placed (σ i)).Clean ρ Bool.not g j
    rw [P.placed_clean]
    exact (hc _ _ (hother hig)).1

/-- One placement works for every short row, every supplied list,
    every starting child and every local source. -/
theorem choose_for_piece [Fintype E] {p d M : ℕ}
    (hr : A.Room (P.Short ρ) L (P.Short ρ (P.port A.pin false)) Y p z d m)
    (hdir : ∀ i j, (A.rule i).outgoing j → ¬(A.rule j).outgoing i)
    (hshort : ∀ i b, A.pin ≠ b → P.Short ρ (P.port A.pin false) b →
      (A.rule i).short b)
    (hc : ∀ i j, A.clean i j →
      P.Clean ρ Bool.not i j ∧ P.Clean ρ Bool.not j i)
    (hM : 2 ≤ M) (hi : Fintype.card I ≤ M) (hx : Fintype.card V ≤ M)
    (he : Fintype.card E ≤ M) (hcost : M ^ 7 < 2 ^ d) :
    ∃ σ : Deck I, A.Sample σ ∧ P.PlacementTests σ ρ (2 + 3 * p) (2 + 3 * z) ∧
      (∀ g e, Piece.SparseOn (P.rows σ) ρ (2 + 3 * z) g (fun j => L e (σ g j))) ∧
      (∀ g x e, m < tally (fun j =>
        L e (σ g j) ∧ Piece.Pass (P.rows σ) ρ Bool.not g x j)) ∧
      (∀ g e, m < tally (fun j => Y g j ∧ L e (σ g j))) := by
  obtain ⟨σ, hσ, h⟩ := A.choose hr hM hi hx he hcost
  exact ⟨σ, hσ, A.placed_tests P hσ h hdir hshort, A.placed_sparse P hσ h,
    A.placed_pass P hσ h hc, h.extra⟩

end Sampling.Batch

end

end FE207


namespace FE207

open scoped Classical

noncomputable section

namespace Sampling.Middle

variable {I : Type*} [Fintype I]

/-- Losing at most one position from a count. -/
theorem miss_one (P Q : I → Prop) (i : I)
    (h : ∀ j, P j → i ≠ j → Q j) : tally P ≤ 1 + tally Q := by
  refine le_trans (tally_mono ?_) ((tally_or_le (fun j => i = j) Q).trans
    (Nat.add_le_add (tally_index_eq i) le_rfl))
  intro j hj
  by_cases he : i = j
  · exact Or.inl he
  · exact Or.inr (h j hj he)

theorem gain_one (P Q : I → Prop) (i : I) (hn : ¬P i) (hi : Q i)
    (h : ∀ j, P j → Q j) : tally P + 1 ≤ tally Q := by
  have he : i ∉ counted P := fun hp => hn (mem_counted.mp hp)
  rw [tally_counted, tally_counted, ← Finset.card_insert_of_notMem he]
  apply Finset.card_le_card
  intro j hj
  apply mem_counted.mpr
  rcases Finset.mem_insert.mp hj with heq | hj'
  · subst j
    exact hi
  · exact h j (mem_counted.mp hj')

/-- Symmetrizing a set of cyclic translations gives a symmetric mask
    with all row counts between t and 2t. The diagonal may be present. -/
theorem symmetric_mask {t : ℕ} (hk : 0 < Fintype.card I) (ht : t ≤ Fintype.card I) :
    ∃ R : I → I → Prop, (∀ i j, R i j → R j i) ∧
      ∀ i, t ≤ tally (R i) ∧ tally (R i) ≤ 2 * t := by
  letI : NeZero (Fintype.card I) := ⟨hk.ne'⟩
  let e : I ≃ ZMod (Fintype.card I) :=
    Fintype.equivOfCardEq (ZMod.card (Fintype.card I)).symm
  obtain ⟨T, _, hT⟩ := Construction.subset_of_size (Finset.univ : Finset I)
    (show t ≤ (Finset.univ : Finset I).card by rw [Finset.card_univ]; exact ht)
  let M : I → Prop := fun b => b ∈ T
  have he : tally M = t := by
    have h : counted M = T := by
      ext b
      rw [mem_counted]
    rw [tally_counted, h, hT]
  let f : I → I ≃ I := fun i =>
    { toFun := fun j => e.symm (e j - e i)
      invFun := fun j => e.symm (e j + e i)
      left_inv := by intro j; simp
      right_inv := by intro j; simp }
  let g : I → I ≃ I := fun i =>
    { toFun := fun j => e.symm (e i - e j)
      invFun := fun j => e.symm (e i - e j)
      left_inv := by intro j; simp
      right_inv := by intro j; simp }
  refine ⟨fun i j => M (f i j) ∨ M (g i j), fun _ _ h => h.symm, ?_⟩
  intro i
  constructor
  · rw [← he, ← tally_equiv (f i) M]
    exact tally_mono (fun _ h => Or.inl h)
  · refine (tally_or_le _ _).trans ?_
    rw [tally_equiv (f i) M, tally_equiv (g i) M, he, two_mul]

/-- All children have many outgoing positions inside one small set.
    Inside that set use directed slots. Outside it use the entire set. -/
theorem directed_core (hk : 128 ≤ Fintype.card I) :
    ∃ (D : I → Prop) (U : I → I → Prop), tally D = Fintype.card I / 8 ∧
      (∀ i, Fintype.card I / 32 ≤ tally (U i)) ∧
      (∀ i j, U i j → D j) ∧ ∀ i j, U i j → ¬U j i := by
  let k := Fintype.card I
  obtain ⟨T, _, hT⟩ := Construction.subset_of_size (Finset.univ : Finset I)
    (show k / 8 ≤ (Finset.univ : Finset I).card by rw [Finset.card_univ]; unfold k; omega)
  have hcard : Fintype.card ↥T = k / 8 := by rw [Fintype.card_coe, hT]
  have hk' : 128 ≤ k := hk
  obtain ⟨V, hv, hd⟩ := directed_slots (I := ↥T) (k / 32) (by omega)
  let D : I → Prop := fun i => i ∈ T
  let U : I → I → Prop := fun i j => ∃ hj : j ∈ T, ∀ hi : i ∈ T, V ⟨i, hi⟩ ⟨j, hj⟩
  have hD : tally D = k / 8 := by
    have he : counted D = T := by ext i; rw [mem_counted]
    rw [tally_counted, he, hT]
  refine ⟨D, U, hD, ?_, by rintro _ _ ⟨hj, _⟩; exact hj, ?_⟩
  · intro i
    by_cases hi : i ∈ T
    · let a : ↥T := ⟨i, hi⟩
      have hs : (counted (V a)).image (fun x : ↥T => x.val) ⊆ counted (U i) := by
        intro j hj
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
        exact mem_counted.mpr ⟨b.property, fun _ => mem_counted.mp hb⟩
      have hle := Finset.card_le_card hs
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
      exact (hv a).trans hle
    · refine le_trans (show k / 32 ≤ tally D by omega) (tally_mono ?_)
      exact fun j hj => ⟨hj, fun h => (hi h).elim⟩
  · rintro i j ⟨hj, hu⟩ ⟨hi, hw⟩
    exact hd _ _ (hu hi) (hw hj)

structure Layout (o : I) (t : ℕ) where
  tag : I
  other : o ≠ tag
  R : I → I → Prop
  sym : ∀ i j, R i j → R j i
  degree : ∀ i, t ≤ tally (R i) ∧ tally (R i) ≤ 2 * t
  D : I → Prop
  U : I → I → Prop
  size : tally D = Fintype.card I / 8
  enough : ∀ i, Fintype.card I / 32 ≤ tally (U i)
  into : ∀ i j, U i j → D j
  dir : ∀ i j, U i j → ¬U j i

theorem layout_exists (o : I) {t : ℕ} (hk : 128 ≤ Fintype.card I)
    (ht : t ≤ Fintype.card I) : Nonempty (Layout o t) := by
  obtain ⟨a, ha⟩ : ∃ a, o ≠ a := by
    by_contra hn
    have h : tally (fun _ : I => True) ≤ 1 :=
      le_trans (tally_mono (fun i _ =>
        Classical.byContradiction (fun he => hn ⟨i, he⟩))) (tally_index_eq o)
    rw [tally_true] at h
    omega
  obtain ⟨R, hs, hd⟩ := symmetric_mask (by omega : 0 < Fintype.card I) ht
  obtain ⟨D, U, he, hv, hu, hdir⟩ := directed_core hk
  exact ⟨⟨a, ha, R, hs, hd, D, U, he, hv, hu, hdir⟩⟩

end Sampling.Middle

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling.Middle

variable {I : Type*} [Fintype I] {r : Rates} {n t : ℕ} {o : I}
variable {C : I → I → Prop} {F : I → Prop}

def price (r : Rates) (n : ℕ) : ℕ :=
  if n = 0 then 32 * r.seed else 512 * r.seed

structure Abundant (r : Rates) (n : ℕ) (o : I) (C : I → I → Prop)
    (F : I → Prop) (t : ℕ) : Prop where
  minimum : 4 ≤ t
  small : 4096 * t ≤ Fintype.card I
  rows : Fintype.card I ≤ r.rows * (t - 2)
  first : n = 0 → Fintype.card I ≤ 64 * r.seed * (t - 1)
  clean : 8 * t ≤ tally (C o)
  flex : 8 * t ≤ tally F
  nextClean : n ≠ 0 → Fintype.card I ≤ 64 * r.seed * tally (C o)
  nextFlex : n ≠ 0 → 3 * Fintype.card I ≤ 4 * tally F

theorem available (hs : 128 ≤ r.seed) (hr : 2048 * r.seed ≤ r.rows)
    (hk : r.rows ≤ Fintype.card I) (hp : Supply r n o C F) :
    Abundant r n o C F (Fintype.card I / price r n) := by
  let k := Fintype.card I
  let p := price r n
  let t := k / p
  have hbounds : 4096 ≤ p ∧ 4 * p ≤ r.rows := by
    unfold p price
    split <;> omega
  have hpos : 0 < p := by omega
  have ht : 4 ≤ t := (Nat.le_div_iff_mul_le hpos).mpr (hbounds.2.trans hk)
  have hlow : p * t ≤ k := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hhigh : k ≤ p * (t + 1) := by
    have hmod := Nat.mod_lt k hpos
    have he := Nat.mod_add_div k p
    change k % p + p * t = k at he
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hsmall : 4096 * t ≤ k := (Nat.mul_le_mul_right _ hbounds.1).trans hlow
  have hrows : k ≤ r.rows * (t - 2) := by
    calc
      _ ≤ p * (t + 1) := hhigh
      _ ≤ p * (4 * (t - 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * p * (t - 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hbounds.2
  obtain ⟨_, hc, hf⟩ := hp
  refine ⟨ht, hsmall, hrows, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn
    have he : p = 32 * r.seed := by simp [p, price, hn]
    calc
      _ ≤ p * (t + 1) := hhigh
      _ ≤ p * (2 * (t - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [he]; ring
  · by_cases hn : n = 0
    · rw [ite_eq_left hn] at hc
      have he : p = 32 * r.seed := by simp [p, price, hn]
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4 * r.seed)
      exact le_trans (le_of_eq (show 4 * r.seed * (8 * t) = p * t by rw [he]; ring))
        (hlow.trans hc)
    · rw [ite_eq_right hn] at hc
      have he : p = 512 * r.seed := by simp [p, price, hn]
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 64 * r.seed)
      exact le_trans (le_of_eq (show 64 * r.seed * (8 * t) = p * t by rw [he]; ring))
        (hlow.trans hc)
  · by_cases hn : n = 0
    · simp only [ite_eq_left hn, one_mul] at hf
      have he : p = 32 * r.seed := by simp [p, price, hn]
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < r.seed)
      refine le_trans ?_ (hlow.trans hf)
      rw [he, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · simp only [ite_eq_right hn] at hf
      change 3 * k ≤ 4 * tally F at hf
      change 8 * t ≤ tally F
      omega
  · intro hn
    simpa only [ite_eq_right hn] using hc
  · intro hn
    simpa only [ite_eq_right hn] using hf

/-- Removing the reserved label can cost one flexible partner. -/
def deficit (o : I) (F : I → Prop) : Prop :=
  4 * tally (fun j => o ≠ j ∧ F j) < 3 * Fintype.card I

def spare (r : Rates) (o : I) (C : I → I → Prop) : Prop :=
  Fintype.card I ≤ 64 * r.seed * (tally (C o) - 1)

def bonus (r : Rates) (o : I) (C : I → I → Prop) (F : I → Prop) (b : I) : Prop :=
  ¬F b ∧ (C o b → spare r o C)

/-- The additional flexible position can come from a nonclean label
    whenever losing a clean label would violate the next quota. -/
theorem bonus_many (h : Abundant r n o C F t) (hd : deficit o F) :
    8 * t ≤ tally (bonus r o C F) := by
  have hsmall := h.small
  have hmin := h.minimum
  have hu := miss_one F (fun j => o ≠ j ∧ F j) o (fun _ hf hn => ⟨hn, hf⟩)
  unfold deficit at hd
  have hs : 4 * tally F < 3 * Fintype.card I + 4 := by omega
  by_cases hb : spare r o C
  · have hc : Fintype.card I ≤ tally F + tally (bonus r o C F) := by
      rw [← (show tally (fun _ : I => True) = Fintype.card I by rw [tally_true])]
      refine le_trans (tally_mono ?_) (tally_or_le _ _)
      intro j _
      by_cases hf : F j
      · exact Or.inl hf
      · exact Or.inr ⟨hf, fun _ => hb⟩
    omega
  · have hn : 64 * (tally (C o) - 1) < Fintype.card I := by
      have hh : 64 ≤ 64 * r.seed := le_right_factor r.seed_pos
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hh) (lt_of_not_ge hb)
    have hc : Fintype.card I ≤ tally F + (tally (C o) + tally (bonus r o C F)) := by
      rw [← (show tally (fun _ : I => True) = Fintype.card I by rw [tally_true])]
      refine le_trans (tally_mono ?_) ((tally_or_le F (fun j => C o j ∨ bonus r o C F j)).trans
        (Nat.add_le_add le_rfl (tally_or_le _ _)))
      intro j _
      by_cases hf : F j
      · exact Or.inl hf
      by_cases hj : C o j
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr ⟨hf, fun h' => (hj h').elim⟩)
    omega

end Sampling.Middle

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling

/-- A schedule fixes which positions draw from a prescribed pool.
    All pools are filtered to remove short labels before sampling. -/
def scheduled {I : Type*} (U H M : I → Prop) (K : I → I → Prop) : Plan I I where
  free := fun j => ¬M j
  outgoing := fun j => U j ∧ ¬M j
  short := H
  pool := fun j b => K j b ∧ ¬H b
  outgoing_free := fun _ h => h.2
  pool_regular := fun _ _ _ h => h.2

theorem scheduled_match {I : Type*} {U H M : I → Prop} {K : I → I → Prop}
    {j b : I} (h : (scheduled U H M K).Allows j b) (hm : M j) : K j b := by
  rcases h with h | h
  · exact (h.1 hm).elim
  · exact h.2.1

theorem scheduled_crowd {I : Type*} [Fintype I]
    (U H M : I → Prop) (K : I → I → Prop) (j : I) :
    tally ((scheduled U H M K).crowd j) ≤ tally M := by
  apply tally_mono
  intro k hk
  by_contra hn
  exact hk.1 hn

namespace Middle.Layout

variable {I : Type*} [Fintype I] {o : I} {t : ℕ} (D : Layout o t)

/-- At the first intermediate assembly most children prescribe
    flexibility at the column o. Subsequently all but at most one
    prescribe cleanliness there. -/
def sendFlex (n : ℕ) (F : I → Prop) (i : I) : Prop :=
  (n = 0 ∧ ¬D.D i ∧ ¬D.R o i) ∨ (n ≠ 0 ∧ deficit o F ∧ i = D.tag)

def lock (n : ℕ) (F : I → Prop) (i j : I) : Prop :=
  i ≠ j ∧ ((i ≠ o ∧ (j = o ∨ D.R i j)) ∨
    (i = o ∧ ((n = 0 ∧ D.R i j) ∨ (n ≠ 0 ∧ deficit o F ∧ j = D.tag))))

def offer (r : Rates) (n : ℕ) (C : I → I → Prop) (F : I → Prop) (i j : I) : I → Prop :=
  if i = o ∧ n ≠ 0 then bonus r o C F
  else if j = o ∧ D.sendFlex n F i then F else C o

def rules (r : Rates) (n : ℕ) (C : I → I → Prop) (F H : I → Prop) (i : I) : Plan I I :=
  scheduled (D.U i) H (D.lock n F i) (D.offer r n C F i)

variable {r : Rates} {n : ℕ} {C : I → I → Prop} {F H : I → Prop}

theorem offer_size (h : Abundant r n o C F t) {i j : I} (hm : D.lock n F i j) :
    8 * t ≤ tally (D.offer r n C F i j) := by
  unfold offer
  split
  · rename_i hi
    have hd : deficit o F := by
      rcases hm.2 with h' | ⟨_, h' | h'⟩
      · exact (h'.1 hi.1).elim
      · exact (hi.2 h'.1).elim
      · exact h'.2.1
    exact bonus_many h hd
  · split
    · exact h.flex
    · exact h.clean

theorem locked_count (n : ℕ) (F : I → Prop) (i : I) :
    tally (D.lock n F i) ≤ 2 * t + (1 + 1) := by
  refine le_trans (tally_mono ?_) ((tally_or_le (D.R i)
    (fun j => o = j ∨ D.tag = j)).trans (Nat.add_le_add (D.degree i).2
      ((tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq o) (tally_index_eq D.tag)))))
  rintro j ⟨_, ⟨_, he | hr⟩ | ⟨_, ⟨_, hr⟩ | ⟨_, _, he⟩⟩⟩
  · exact Or.inr (Or.inl he.symm)
  · exact Or.inl hr
  · exact Or.inl hr
  · exact Or.inr (Or.inr he.symm)

/-- Keep the outgoing positions useful for both possible starts. -/
def sites (g a j : I) : Prop :=
  D.U g j ∧ ¬(o = j ∨ D.tag = j ∨ g = j ∨ a = j ∨ D.R g j ∨ D.R a j)

theorem site_count {s : ℕ} (hmin : 4 ≤ t) (hk : 4096 * t ≤ Fintype.card I)
    (hs : s ≤ t) (g a : I) : 6 * s ≤ tally (D.sites g a) := by
  let B := fun j => o = j ∨ D.tag = j ∨ g = j ∨ a = j ∨ D.R g j ∨ D.R a j
  have hu : tally B ≤ 1 + (1 + (1 + (1 + (2 * t + 2 * t)))) := by
    refine (tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq o) ?_)
    refine (tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq D.tag) ?_)
    refine (tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq g) ?_)
    refine (tally_or_le _ _).trans (Nat.add_le_add (tally_index_eq a) ?_)
    exact (tally_or_le _ _).trans (Nat.add_le_add (D.degree g).2 (D.degree a).2)
  have hx : tally (fun j => D.U g j ∧ B j) ≤ tally B := tally_mono (fun _ h => h.2)
  have he := tally_split (D.U g) B
  have hv := D.enough g
  change 6 * s ≤ tally (fun j => D.U g j ∧ ¬B j)
  omega

theorem site_free {g a j : I} (h : D.sites g a j) (n : ℕ) (F : I → Prop) :
    g ≠ j ∧ a ≠ j ∧ ¬D.lock n F g j ∧ ¬D.lock n F a j := by
  have ho : o ≠ j := fun he => h.2 (Or.inl he)
  have ht : D.tag ≠ j := fun he => h.2 (Or.inr (Or.inl he))
  have hg : g ≠ j := fun he => h.2 (Or.inr (Or.inr (Or.inl he)))
  have ha : a ≠ j := fun he => h.2 (Or.inr (Or.inr (Or.inr (Or.inl he))))
  have hn : ¬(D.R g j ∨ D.R a j) := fun he =>
    h.2 (Or.inr (Or.inr (Or.inr (Or.inr he))))
  have hf : ∀ i, ¬D.R i j → ¬D.lock n F i j := by
    rintro i hi ⟨_, ⟨_, he | hr⟩ | ⟨_, ⟨_, hr⟩ | ⟨_, _, he⟩⟩⟩
    · exact ho he.symm
    · exact hi hr
    · exact hi hr
    · exact ht he.symm
  exact ⟨hg, ha, hf g (fun hr => hn (Or.inl hr)), hf a (fun hr => hn (Or.inr hr))⟩

theorem incoming_clean {g a j : I} (h : D.sites g a j) (r : Rates) (n : ℕ)
    (C : I → I → Prop) (F : I → Prop) (i : I) :
    D.offer r n C F j i = C o := by
  have hjo : j ≠ o := fun he => h.2 (Or.inl he.symm)
  have hf : ¬D.sendFlex n F j := by
    rintro (⟨_, hn, _⟩ | ⟨_, _, he⟩)
    · exact hn (D.into g j h.1)
    · exact h.2 (Or.inr (Or.inl he.symm))
  simp [offer, hjo, hf]

theorem pool_capacity {s : ℕ} (h : Abundant r n o C F t) (hs : s ≤ t)
    (hh : tally H ≤ s) (i j : I) (hj : ¬(D.rules r n C F H i).free j) :
    2 * s + 2 + tally ((D.rules r n C F H i).crowd j) ≤
      tally ((D.rules r n C F H i).pool j) := by
  have hm : D.lock n F i j := Classical.byContradiction hj
  let K := D.offer r n C F i j
  have hv : 8 * t ≤ tally K := D.offer_size h hm
  have hu := (scheduled_crowd (D.U i) H (D.lock n F i)
    (D.offer r n C F i) j).trans (D.locked_count n F i)
  have hw : tally (fun b => K b ∧ H b) ≤ s :=
    le_trans (tally_mono (fun _ h' => h'.2)) hh
  have he := tally_split K H
  have ht := h.minimum
  refine le_trans (Nat.add_le_add le_rfl hu) ?_
  change 2 * s + 2 + (2 * t + (1 + 1)) ≤ tally (fun b => K b ∧ ¬H b)
  omega

end Middle.Layout

end Sampling

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling.Middle

variable {I : Type*} [Fintype I] {o : I} {r : Rates} {n t : ℕ}
variable {C : I → I → Prop} {F H : I → Prop} {σ : Deck I}

def clearPair (o : I) (C : I → I → Prop) (σ : Deck I) (i j : I) : Prop :=
  i ≠ j ∧ C o (σ i j) ∧ C o (σ j i)

def varying (o : I) (F : I → Prop) (σ : Deck I) (j : I) : Prop :=
  o ≠ j ∧ (F (σ o j) ∨ F (σ j o))

namespace Layout

variable (D : Layout o t)

structure Realized (r : Rates) (n : ℕ) (C : I → I → Prop) (F : I → Prop)
    (σ : Deck I) : Prop where
  pin : ∀ i, σ i i = o
  assigned : ∀ i j, D.lock n F i j → D.offer r n C F i j (σ i j)

variable {D}

theorem Realized.other_clean (h : D.Realized r n C F σ) {i j : I}
    (hi : i ≠ o) (hj : j ≠ o) (hij : i ≠ j) (hr : D.R i j) :
    C o (σ i j) := by
  have hv := h.assigned i j ⟨hij, Or.inl ⟨hi, Or.inr hr⟩⟩
  simpa [offer, hi, hj] using hv

theorem Realized.others (h : D.Realized r n C F σ) {i : I} (hi : i ≠ o) :
    t - 2 ≤ tally (clearPair o C σ i) := by
  have hl : tally (D.R i) ≤ 1 + 1 + tally (clearPair o C σ i) := by
    refine le_trans (tally_mono ?_) ((tally_or_le (fun j => i = j ∨ o = j)
      (clearPair o C σ i)).trans (Nat.add_le_add ((tally_or_le _ _).trans
        (Nat.add_le_add (tally_index_eq i) (tally_index_eq o))) le_rfl))
    intro j hr
    by_cases hij : i = j
    · exact Or.inl (Or.inl hij)
    by_cases hjo : j = o
    · exact Or.inl (Or.inr hjo.symm)
    exact Or.inr ⟨hij, h.other_clean hi hjo hij hr,
      h.other_clean hjo hi (Ne.symm hij) (D.sym i j hr)⟩
  have ht := (D.degree i).1
  omega

theorem Realized.column (h : D.Realized r n C F σ) {j : I} (hj : o ≠ j) :
    (D.sendFlex n F j → F (σ j o)) ∧ (¬D.sendFlex n F j → C o (σ j o)) := by
  have he := h.assigned j o ⟨Ne.symm hj, Or.inl ⟨Ne.symm hj, Or.inl rfl⟩⟩
  constructor
  · intro hf
    simpa [offer, Ne.symm hj, hf] using he
  · intro hf
    simpa [offer, Ne.symm hj, hf] using he

theorem Realized.first_clean (h : D.Realized r n C F σ) (hn : n = 0) :
    t - 1 ≤ tally (clearPair o C σ o) := by
  have hle : tally (D.R o) ≤ 1 + tally (clearPair o C σ o) := by
    apply miss_one _ _ o
    intro j hj hoj
    have he := h.assigned o j ⟨hoj, Or.inr ⟨rfl, Or.inl ⟨hn, hj⟩⟩⟩
    refine ⟨hoj, ?_, (h.column hoj).2 ?_⟩
    · simpa [offer, hn, Ne.symm hoj] using he
    · rintro (⟨_, _, h'⟩ | ⟨h', _⟩)
      · exact h' hj
      · exact h' hn
  have hl := (D.degree o).1
  omega

theorem Realized.first_flex (h : D.Realized r n C F σ) (hn : n = 0)
    (hq : Abundant r n o C F t) :
    3 * Fintype.card I ≤ 4 * tally (varying o F σ) := by
  have he : Fintype.card I ≤ 1 + (tally D.D + (tally (D.R o) + tally (varying o F σ))) := by
    have h₁ : tally (fun _ : I => True) ≤
        1 + (tally D.D + (tally (D.R o) + tally (varying o F σ))) := by
      refine le_trans (tally_mono ?_) ((tally_or_le (fun j => o = j)
        (fun j => D.D j ∨ D.R o j ∨ varying o F σ j)).trans
          (Nat.add_le_add (tally_index_eq o) ((tally_or_le _ _).trans
            (Nat.add_le_add le_rfl (tally_or_le _ _)))))
      intro j _
      by_cases hoj : o = j
      · exact Or.inl hoj
      by_cases hd : D.D j
      · exact Or.inr (Or.inl hd)
      by_cases hr : D.R o j
      · exact Or.inr (Or.inr (Or.inl hr))
      exact Or.inr (Or.inr (Or.inr ⟨hoj, Or.inr
        ((h.column hoj).1 (Or.inl ⟨hn, hd, hr⟩))⟩))
    rwa [tally_true] at h₁
  have hsize := D.size
  have hdeg := (D.degree o).2
  have hmin := hq.minimum
  have hsmall := hq.small
  omega

theorem Realized.new_label (h : D.Realized r n C F σ) (hn : n ≠ 0)
    (hd : deficit o F) : bonus r o C F (σ o D.tag) := by
  have he := h.assigned o D.tag ⟨D.other, Or.inr ⟨rfl, Or.inr ⟨hn, hd, rfl⟩⟩⟩
  simpa [offer, hn] using he

/-- The exceptional new assignment can only remove a clean
    transition if the old row has room for that loss. -/
theorem Realized.keep_clean (h : D.Realized r n C F σ) (hn : n ≠ 0)
    (hq : Abundant r n o C F t) (hir : ¬C o o) :
    Fintype.card I ≤ 64 * r.seed * tally (clearPair o C σ o) := by
  let P := fun j => C o (σ o j)
  have he : tally P = tally (C o) := tally_equiv (σ o) (C o)
  have hstep : ∀ j, P j → ¬D.sendFlex n F j → clearPair o C σ o j := by
    intro j hj hf
    have hoj : o ≠ j := by
      intro heq
      subst j
      unfold P at hj
      rw [h.pin o] at hj
      exact hir hj
    exact ⟨hoj, hj, (h.column hoj).2 hf⟩
  by_cases hs : spare r o C
  · have hl : tally P ≤ 1 + tally (clearPair o C σ o) := by
      apply miss_one _ _ D.tag
      intro j hj ht
      apply hstep j hj
      rintro (⟨hz, _⟩ | ⟨_, _, ht'⟩)
      · exact hn hz
      · exact ht ht'.symm
    rw [he] at hl
    unfold spare at hs
    exact hs.trans (Nat.mul_le_mul_left _ (by omega))
  · refine (hq.nextClean hn).trans (Nat.mul_le_mul_left _ ?_)
    rw [← he]
    apply tally_mono
    intro j hj
    apply hstep j hj
    rintro (⟨hz, _⟩ | ⟨_, hd, hjt⟩)
    · exact hn hz
    · subst j
      exact hs ((h.new_label hn hd).2 hj)

/-- The new partner lies outside the transferred set, so this
    argument incurs no cumulative loss in the flexible fraction. -/
theorem Realized.keep_flex (h : D.Realized r n C F σ) (hn : n ≠ 0)
    (hq : Abundant r n o C F t) :
    3 * Fintype.card I ≤ 4 * tally (varying o F σ) := by
  let P := fun j => o ≠ σ o j ∧ F (σ o j)
  have he : tally P = tally (fun j => o ≠ j ∧ F j) :=
    tally_equiv (σ o) (fun j => o ≠ j ∧ F j)
  have hsub : ∀ j, P j → varying o F σ j := by
    rintro j ⟨h₁, h₂⟩
    refine ⟨?_, Or.inl h₂⟩
    intro heq
    subst j
    exact h₁ (h.pin o).symm
  by_cases hd : deficit o F
  · have ht : varying o F σ D.tag :=
      ⟨D.other, Or.inr ((h.column D.other).1 (Or.inr ⟨hn, hd, rfl⟩))⟩
    have hg := gain_one P (varying o F σ) D.tag
      (fun h' => (h.new_label hn hd).1 h'.2) ht hsub
    rw [he] at hg
    have hl := miss_one F (fun j => o ≠ j ∧ F j) o (fun _ hf hj => ⟨hj, hf⟩)
    exact (hq.nextFlex hn).trans (Nat.mul_le_mul_left _ (by omega))
  · unfold deficit at hd
    refine le_trans (le_of_not_gt hd) (Nat.mul_le_mul_left 4 ?_)
    rw [← he]
    exact tally_mono hsub

theorem Realized.next (h : D.Realized r n C F σ)
    (hq : Abundant r n o C F t) (hir : ¬C o o) (hr : 2048 * r.seed ≤ r.rows) :
    Supply r (n + 1) o (clearPair o C σ) (varying o F σ) := by
  have hc : Fintype.card I ≤ 64 * r.seed * tally (clearPair o C σ o) := by
    by_cases hn : n = 0
    · exact (hq.first hn).trans (Nat.mul_le_mul_left _ (h.first_clean hn))
    · exact h.keep_clean hn hq hir
  have hf : 3 * Fintype.card I ≤ 4 * tally (varying o F σ) := by
    by_cases hn : n = 0
    · exact h.first_flex hn hq
    · exact h.keep_flex hn hq
  refine ⟨?_, by simpa using hc, by simpa using hf⟩
  intro i
  by_cases hi : i = o
  · subst i
    exact hc.trans (Nat.mul_le_mul_right _ (by omega))
  · exact hq.rows.trans (Nat.mul_le_mul_left _ (h.others hi))

end Layout

end Sampling.Middle

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling

variable {I : Type*} [Fintype I]

/-- Requirements shared by the intermediate and final batches. -/
structure Aligned (A : Batch I) (o : I) (C : I → I → Prop) (H : I → Prop)
    (b : ℕ) : Prop where
  pin : A.pin = o
  clean : A.clean = C
  slots : A.s = Fintype.card I / b
  rate : A.c = (2 * b) ^ 3
  short : ∀ i, (A.rule i).short = H
  dir : ∀ i j, (A.rule i).outgoing j → ¬(A.rule j).outgoing i
  sites : ∀ g a, A.s ≤ tally (A.Site g a)

namespace Middle

variable {r : Rates} {o : I} {C : I → I → Prop} {F H : I → Prop}
variable {b n : ℕ}

theorem rich_rows (hp : Supply r n o C F) (hc : 8 * r.rows ≤ b)
    (hk : b ≤ Fintype.card I) (hb : 0 < b)
    (hh : tally H ≤ Fintype.card I / b) (i : I) :
    Fintype.card I / b + 2 + tally H ≤ tally (C i) := by
  let s := Fintype.card I / b
  have hs : 1 ≤ s := (Nat.le_div_iff_mul_le hb).mpr (by simpa using hk)
  have hr := r.rows_le
  have hs' := r.seed_pos
  have hrow : 0 < r.rows := by omega
  have hmul : b * s ≤ Fintype.card I := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have h₁ : 8 * s ≤ tally (C i) := by
    apply Nat.le_of_mul_le_mul_left _ hrow
    calc
      _ = 8 * r.rows * s := by ring
      _ ≤ b * s := Nat.mul_le_mul_right _ hc
      _ ≤ Fintype.card I := hmul
      _ ≤ _ := hp.rows i
  change tally H ≤ s at hh
  change s + 2 + tally H ≤ tally (C i)
  omega

set_option maxHeartbeats 800000 in
/-- The reciprocal sampling rate is independent of the stage. -/
theorem batch_exists (hs : 128 ≤ r.seed) (hr : 2048 * r.seed ≤ r.rows)
    (hc : 8 * r.rows ≤ b) (hk : b ≤ Fintype.card I)
    (hp : Supply r n o C F) (hir : ¬C o o) (ho : ¬H o)
    (hh : tally H ≤ Fintype.card I / b) :
    ∃ A : Batch I, Aligned A o C H b ∧
      ∀ σ, A.Sample σ → Supply r (n + 1) o (clearPair o C σ) (varying o F σ) := by
  let t := Fintype.card I / price r n
  let s := Fintype.card I / b
  have hb : 0 < b := by omega
  have hq : Abundant r n o C F t := available hs hr (by omega) hp
  have ht : s ≤ t := by
    have ha : 0 < price r n ∧ price r n ≤ b := by unfold price; split <;> omega
    apply (Nat.le_div_iff_mul_le ha.1).mpr
    exact (Nat.mul_le_mul_left _ ha.2).trans (Nat.div_mul_le_self _ _)
  obtain ⟨D⟩ := layout_exists o (t := t) (by omega) (by have h := hq.small; omega)
  let rule := D.rules r n C F H
  have hpin : ∀ i, (rule i).Allows i o := by
    intro i
    exact Or.inl ⟨fun h => h.1 rfl, fun h => (ho h).elim⟩
  have hout : ∀ i, 2 * s + 2 + tally (rule i).short ≤ tally (rule i).outgoing := by
    intro i
    have hle : 6 * s ≤ tally (rule i).outgoing := by
      refine (D.site_count hq.minimum hq.small ht i i).trans (tally_mono ?_)
      intro j hj
      exact ⟨hj.1, (D.site_free hj n F).2.2.1⟩
    change 2 * s + 2 + tally H ≤ _
    have hpos : 1 ≤ s := (Nat.le_div_iff_mul_le hb).mpr (by simpa using hk)
    change tally H ≤ s at hh
    omega
  let A := Batch.ofPools o rule C b hb hk hpin hout
    (D.pool_capacity hq ht hh) (fun _ => rich_rows hp hc hk hb hh)
  refine ⟨A, ⟨rfl, rfl, rfl, rfl, fun _ => rfl, ?_, ?_⟩, ?_⟩
  · exact fun i j hij hji => D.dir i j hij.1 hji.1
  · intro g a
    have hle := D.site_count hq.minimum hq.small ht g a
    refine le_trans (show s ≤ 6 * s by omega) (hle.trans (tally_mono ?_))
    intro j hj
    obtain ⟨hgj, haj, hg, ha⟩ := D.site_free hj n F
    have hel : ∀ i, A.Eligible j i := by
      intro i
      by_cases hm : D.lock n F j i
      · right
        intro u hu
        have h' : D.offer r n C F j i u :=
          scheduled_match (U := D.U j) (H := H) (M := D.lock n F j)
            (K := D.offer r n C F j) hu hm
        rw [D.incoming_clean hj] at h'
        exact h'
      · exact Or.inl hm
    exact ⟨hgj, haj, ⟨hj.1, hg⟩, ha, hel g, hel a⟩
  · intro σ hσ
    have hreal : D.Realized r n C F σ := by
      refine ⟨fun i => (hσ i).2, ?_⟩
      intro i j hm
      exact scheduled_match (U := D.U i) (H := H) ((hσ i).1 j) hm
    exact hreal.next hq hir hr

end Middle

end Sampling

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling

/-- The sampling denominator b is fixed before choosing a field or a
    height. The cost r.c covers the three successive exposures. -/
structure RateRoom (r : Rates) (b : ℕ) : Prop where
  seed : 128 ≤ r.seed
  rows : 2048 * r.seed ≤ r.rows
  slots : 8 * r.rows ≤ b
  cost : 28 * ((2 * b) ^ 3) ^ 4 + 1 ≤ r.c
  col : 6 * b + 2 ≤ r.c

namespace RateRoom

variable {r : Rates} {b : ℕ}

theorem pos (h : RateRoom r b) : 0 < b := by
  have hs := h.seed
  have hr := h.rows
  have hh := h.slots
  omega

theorem order (h : RateRoom r b) : 18 * b + 2 ≤ r.K := by
  have h₁ := h.col
  have h₂ := r.rate
  omega

end RateRoom

def colScale (b a q : ℕ) := 2 * b * (a * q)
def intScale (b a : ℕ) := 6 * b * a ^ 2

/-- These inequalities also cover the comparison with a short row in
    another copy after its final doubling. -/
structure Numeric (r : Rates) (b k a q : ℕ) : Prop where
  size : b ≤ k
  small : r.K * a * q ≤ k / b
  row : a * q ≤ k / b
  col : k * (a * q) ≤ colScale b a q * (k / b)
  pair : (a * q) * (a * q) ≤ intScale b a * (k / b)
  mixed : (r.K * a * q) * q ≤ intScale b a * (k / b)
  col_min : a ^ 2 ≤ colScale b a q
  int_min : a ^ 2 ≤ intScale b a
  col_max : 2 + 3 * colScale b a q ≤ r.c * (a * q)
  int_max : 2 + 3 * intScale b a ≤ a ^ 3
  list : 14 * ((2 * b) ^ 3) ^ 4 * (q / a / r.c + a ^ 2) + 1 ≤ q / a

set_option maxHeartbeats 800000 in
theorem numeric {r : Rates} {b k a q : ℕ} (h : RateRoom r b)
    (ha : r.K ≤ a) (hlo : a ^ 4 ≤ q) (hk : q * q ≤ 3 * k) :
    Numeric r b k a q := by
  have hb := h.pos
  have hba := h.order.trans ha
  have hlarge := r.large
  have ha' : 1 ≤ a := by omega
  have haq : a ≤ q := (le_power_of_positive ha' (by omega : 1 ≤ 4)).trans hlo
  have hq : 1 ≤ q := by omega
  have hk' : q ≤ 3 * k := (le_left_factor hq).trans hk
  have hbk : b ≤ k := by omega
  let s := k / b
  have hs : 1 ≤ s := (Nat.le_div_iff_mul_le hb).mpr (by simpa using hbk)
  have hks : k ≤ 2 * b * s := by
    have hres := Nat.mod_lt k hb
    have hd := Nat.mod_add_div k b
    change k % b + b * s = k at hd
    have hl : b ≤ b * s := le_right_factor hs
    rw [Nat.mul_assoc]
    omega
  have hsmall : r.K * a * q ≤ k / b := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 3)
    calc
      _ = 3 * b * r.K * a * q := by ring
      _ ≤ a * a * a * q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) ha))
      _ = a ^ 3 * q := by ring
      _ ≤ q * q := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right ha'
        (by omega : 3 ≤ 4)).trans hlo)
      _ ≤ _ := hk
  have hp : (a * q) * (a * q) ≤ intScale b a * s := by
    calc
      _ = a ^ 2 * (q * q) := by ring
      _ ≤ a ^ 2 * (3 * (2 * b * s)) :=
        Nat.mul_le_mul_left _ (hk.trans (Nat.mul_le_mul_left _ hks))
      _ = _ := by unfold intScale; ring
  have hc := r.rate
  have hc' := r.c_pos
  have hdiv : a ^ 2 ≤ q / a / r.c := by
    apply (Nat.le_div_iff_mul_le hc').mpr
    apply (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr
    calc
      _ ≤ a ^ 2 * a * a :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = a ^ 4 := by ring
      _ ≤ _ := hlo
  refine ⟨hbk, hsmall, ?_, ?_, hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right q (le_left_factor
      (by omega : 1 ≤ r.K))).trans hsmall
  · exact (Nat.mul_le_mul_right (a * q) hks).trans (le_of_eq (by unfold colScale; ring))
  · refine le_trans ?_ hp
    exact (Nat.mul_le_mul_right q (Nat.mul_le_mul_right q
      (Nat.mul_le_mul_right a ha))).trans (le_of_eq (by ring))
  · rw [pow_two]
    exact (Nat.mul_le_mul_left a haq).trans (le_left_factor (by omega : 1 ≤ 2 * b))
  · exact le_left_factor (by omega : 1 ≤ 6 * b)
  · have hpos : 1 ≤ a * q := Nat.mul_le_mul ha' hq
    calc
      _ ≤ 2 * (a * q) + 3 * colScale b a q :=
        Nat.add_le_add (by omega) le_rfl
      _ = (6 * b + 2) * (a * q) := by unfold colScale; ring
      _ ≤ _ := Nat.mul_le_mul_right _ h.col
  · have hpos : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 2 * a ^ 2 + 3 * intScale b a := Nat.add_le_add (by omega) le_rfl
      _ = (18 * b + 2) * a ^ 2 := by unfold intScale; ring
      _ ≤ a * a ^ 2 := Nat.mul_le_mul_right _ hba
      _ = _ := by ring
  · let m := q / a / r.c
    have hm : 1 ≤ m := (Nat.one_le_pow 2 a (by omega)).trans hdiv
    calc
      _ ≤ 14 * ((2 * b) ^ 3) ^ 4 * (m + m) + m :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hdiv)) hm
      _ = (28 * ((2 * b) ^ 3) ^ 4 + 1) * m := by ring
      _ ≤ r.c * m := Nat.mul_le_mul_right _ h.cost
      _ = m * r.c := Nat.mul_comm _ _
      _ ≤ _ := Nat.div_mul_le_self _ _

theorem quota_of_lt {r : Rates} {q a m : ℕ} (h : q / a / r.c < m) :
    q / a ≤ r.c * m := by
  have hh := (Nat.div_lt_iff_lt_mul r.c_pos).mp h
  rw [Nat.mul_comm]
  exact hh.le

end Sampling

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Construction

open Sampling

/-- One envelope for the numbers of vertices, edges and copies in
    all the tests up through the final height. -/
def envelope (q l : ℕ) := q ^ (4 * l + 16)

theorem scale_interval (r : Rates) {n l q : ℕ} (hn : n ≤ l)
    (hlo : (r.K ^ (l + 2)) ^ 120 ≤ q) :
    let a := scale r (r.K ^ (l + 2)) n
    r.K ≤ a ∧ a ^ 4 ≤ q := by
  let X := r.K ^ (l + 2)
  have hlarge := r.large
  have hK : 1 ≤ r.K := by omega
  have hX : r.K ≤ X := le_power_of_positive hK (by omega)
  have hlow : 1 ≤ r.K ^ n := Nat.one_le_pow _ _ (by omega)
  have hup : r.K ^ n ≤ X := Nat.pow_le_pow_right hK (by omega)
  change r.K ≤ r.K ^ n * X ∧ (r.K ^ n * X) ^ 4 ≤ q
  refine ⟨hX.trans (le_left_factor hlow), ?_⟩
  calc
    _ ≤ (X * X) ^ 4 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hup) _
    _ = X ^ 8 := by ring
    _ ≤ X ^ 120 := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := hlo

theorem envelope_tail (r : Rates) {n l q : ℕ}
    (hhi : q ≤ (r.K ^ (l + 2)) ^ 240) :
    envelope q l ^ 9 < 2 ^ (scale r (r.K ^ (l + 2)) n ^ 2) := by
  have hk := r.large
  have hk' : 1 ≤ r.K := by omega
  have h₀ := pow_dominates_index (by omega : 2 ≤ r.K) l
  have h₁ : l + 2 ≤ 2 * r.K ^ l := by omega
  have h₂ : 4 * l + 16 ≤ 16 * r.K ^ l := by omega
  have h₃ : 69120 * r.K < r.K ^ 4 := by
    have hh : 69120 < r.K ^ 3 :=
      lt_of_lt_of_le (by norm_num : 69120 < (65536 : ℕ) ^ 3) (Nat.pow_le_pow_left hk 3)
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
    exact Nat.mul_lt_mul_of_pos_right hh hk'
  have he : r.K * (l + 2) * 240 * (4 * l + 16) * 9 <
      scale r (r.K ^ (l + 2)) n ^ 2 := by
    calc
      _ ≤ r.K * (2 * r.K ^ l) * 240 * (16 * r.K ^ l) * 9 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)) h₂)
      _ = 69120 * r.K * (r.K ^ l * r.K ^ l) := by ring
      _ < r.K ^ 4 * (r.K ^ l * r.K ^ l) :=
        Nat.mul_lt_mul_of_pos_right h₃ (Nat.mul_pos (pow_pos hk' _) (pow_pos hk' _))
      _ = (r.K ^ (l + 2)) ^ 2 := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_left (le_left_factor (Nat.one_le_pow n r.K hk')) 2
  have hpow : r.K ≤ 2 ^ r.K :=
    (Nat.le_succ _).trans (pow_dominates_index (by omega : 2 ≤ 2) r.K)
  calc
    _ ≤ ((((2 ^ r.K) ^ (l + 2)) ^ 240) ^ (4 * l + 16)) ^ 9 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (hhi.trans
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left hpow _) _)) _) _
    _ = 2 ^ (r.K * (l + 2) * 240 * (4 * l + 16) * 9) := by
      simp only [← pow_mul, Nat.mul_assoc]
    _ < 2 ^ (r.K * (l + 2) * 240 * (4 * l + 16) * 9 + 1) := by
      rw [pow_succ]
      have hpos : 1 ≤ 2 ^ (r.K * (l + 2) * 240 * (4 * l + 16) * 9) :=
        Nat.one_le_pow _ 2 (by omega)
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) he

theorem envelope_sizes {q l n k v : ℕ} (hq : 4 ≤ q) (hn : n ≤ l)
    (hk : k ≤ q * q) (hv : v ≤ q ^ (2 * n + 6)) :
    2 ≤ envelope q l ∧ k ≤ envelope q l ∧ v ≤ envelope q l ∧
      v * v ≤ envelope q l ∧ (k + 1) * 2 ≤ envelope q l ∧
      k * v ≤ envelope q l := by
  have hq' : 1 ≤ q := by omega
  have hq2 : q ≤ q ^ 2 := le_power_of_positive hq' (by omega)
  have hk' : k ≤ q ^ 2 := by rw [pow_two]; exact hk
  have h₂ : q ^ 2 ≤ envelope q l := Nat.pow_le_pow_right hq' (by omega)
  refine ⟨by omega, hk'.trans h₂, hv.trans (Nat.pow_le_pow_right hq' (by omega)),
    ?_, ?_, ?_⟩
  · refine (Nat.mul_le_mul hv hv).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hq' (by omega)
  · calc
      _ ≤ q ^ 2 * 4 := by omega
      _ ≤ q ^ 2 * q := Nat.mul_le_mul_left _ hq
      _ = q ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hq' (by omega)
  · refine (Nat.mul_le_mul hk' hv).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hq' (by omega)

end Construction

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling

namespace Batch

variable {I X E : Type*} [Fintype I] {A : Batch I}
variable {R : X → I → Prop} {L : E → I → Prop} {H : I → Prop}
variable {Y : I → I → Prop} {u z m : ℕ} {σ : Deck I}

theorem widen_controls {u' z' : ℕ} (h : A.Controls R L H Y u z m σ)
    (hu : u ≤ u') (hz : z ≤ z') : A.Controls R L H Y u' z' m σ :=
  ⟨fun i => (h.incoming i).trans hu,
    fun i x => (h.overlap i x).trans hz,
    fun g e i x hi => (h.other g e i x hi).trans hz,
    fun g e i => (h.last g e i).trans hz,
    h.routed, h.extra⟩

end Batch

namespace Aligned

variable {I V W : Type} [Fintype I] [Fintype V] {A : Batch I}
variable {o : I} {b a q n : ℕ} {r : Rates} (P : Piece I V W)

def shortMask (o : I) (n : ℕ) (j : I) : Prop :=
  o ≠ j ∧ P.Short (radius n) (P.port o false) j

abbrev AgreesWith (A : Batch I) (o : I) (b n : ℕ) : Prop :=
  Aligned A o (P.Clean (radius n) Bool.not) (shortMask P o n) b

theorem directions (h : AgreesWith P A o b n) :
    ∀ i j, A.clean i j →
      P.Clean (radius n) Bool.not i j ∧ P.Clean (radius n) Bool.not j i := by
  intro i j hc
  rw [h.clean] at hc
  refine ⟨hc, ?_, ?_⟩
  · intro m p
    exact hc.1 m (Walk.reversed (G := P.scalar) p)
  · intro u v hp
    have he : u = !v := hc.2 v u hp.reverse
    rw [he]
    cases v <;> rfl

theorem sends_short (h : AgreesWith P A o b n) (i j : I) (hn : A.pin ≠ j)
    (hp : P.Short (radius n) (P.port A.pin false) j) : (A.rule i).short j := by
  rw [h.short i]
  rw [h.pin] at hn hp
  exact ⟨hn, hp⟩

abbrev Arc := {p : V × V // P.graph.Adj p.1 p.2}

def Lists (q a n : ℕ) (L : Arc P → I → Prop) : Prop :=
  ∀ e, P.GoodList (radius n) Bool.not (q / a) q (a ^ 3) e.val.1 e.val.2 (L e)

theorem arc_bound : Fintype.card (Arc P) ≤ Fintype.card V * Fintype.card V := by
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective (fun e : Arc P => e.val) Subtype.val_injective

theorem lists_exist (h : P.Stage q a n) : ∃ L, Lists P q a n L := by
  have he : ∀ e : Arc P, ∃ L,
      P.GoodList (radius n) Bool.not (q / a) q (a ^ 3) e.val.1 e.val.2 L :=
    fun e => h.listed e.val.1 e.val.2 e.property
  exact ⟨fun e => Classical.choose (he e), fun e => Classical.choose_spec (he e)⟩

variable {L : Arc P → I → Prop} {Y : I → I → Prop} {σ : Deck I}

theorem stage_room (h : AgreesWith P A o b n) (hnum : Numeric r b (Fintype.card I) a q)
    (ha : 1 ≤ a) (ht : P.Stage q a n) (hl : Lists P q a n L)
    (hy : ∀ g, A.s ≤ tally (Y g))
    (ho : ∀ g j, Y g j → g ≠ j ∧ (A.rule g).outgoing j) :
    A.Room (P.Short (radius n)) L (P.Short (radius n) (P.port A.pin false))
      Y (colScale b a q) (intScale b a) (a ^ 2) (q / a / r.c) := by
  have hs : ∀ x, tally (P.Short (radius n) x) ≤ a * q := ht.bounds.shortRow
  refine A.room_of_uniform (B := a * q) ?_ ?_ ?_ hnum.col_min hnum.int_min
    hs (hs _) ?_ ?_ h.sites hy ho
  · rw [h.slots]
    exact hnum.row
  · rw [h.slots]
    exact hnum.col
  · rw [h.slots]
    exact hnum.pair
  · intro e
    rw [h.rate]
    exact hnum.list.trans (hl e).lower
  · intro e
    exact (hl e).upper.trans (le_left_factor ha)

/-- Transport the old list for an actual edge in a placed child. -/
theorem edge_tests (h : AgreesWith P A o b n) (hl : Lists P q a n L)
    (hσ : A.Sample σ)
    (hc : A.Controls (P.Short (radius n)) L (P.Short (radius n) (P.port A.pin false))
      Y (r.c * (a * q)) (a ^ 3) (q / a / r.c) σ)
    (g : I) (x y : V) (he : (P.rows σ g).graph.Adj x y) :
    ∃ T : I → Prop,
      (P.rows σ g).GoodList (radius n) Bool.not (q / a) q (a ^ 3) x y T ∧
      Piece.SparseOn (P.rows σ) (radius n) (a ^ 3) g T ∧
      q / a ≤ r.c * tally (fun j => T j ∧ Piece.Pass (P.rows σ) (radius n) Bool.not g x j) := by
  let e : Arc P := ⟨(P.turn (σ g) x, P.turn (σ g) y), he⟩
  refine ⟨fun j => L e (σ g j), ?_, A.placed_sparse P hσ hc g e,
    quota_of_lt (A.placed_pass P hσ hc (directions P h) g x e)⟩
  exact P.placed_good_list (σ g) (x := x) (y := y) (hl e)

end Aligned

namespace Middle

variable {I V W : Type} [Fintype I] [Fintype V] {o : I} {r : Rates}
variable {q a b n : ℕ} {σ : Deck I} (P : Piece I V W)

/-- Translate the schedule's counts through the relabeling maps. -/
theorem placed_pools (hpin : ∀ i, σ i i = o)
    (hp : Supply r (n + 1) o (clearPair o (P.Clean (radius n) Bool.not) σ)
      (varying o (P.Flex (radius n) o) σ)) :
    Supply r (n + 1) o (Piece.DoubleClean (P.rows σ) (radius n))
      (fun j => o ≠ j ∧ Piece.OneFlexible (P.rows σ) (radius n) o j) := by
  have hclean (i : I) : tally (clearPair o (P.Clean (radius n) Bool.not) σ i) ≤
      tally (Piece.DoubleClean (P.rows σ) (radius n) i) := by
    apply tally_mono
    rintro j ⟨hij, hi, hj⟩
    refine ⟨hij, ?_, ?_⟩
    · change (P.placed (σ i)).Clean (radius n) Bool.not i j
      rw [P.placed_clean, hpin i]
      exact hi
    · change (P.placed (σ j)).Clean (radius n) Bool.not j i
      rw [P.placed_clean, hpin j]
      exact hj
  have hflex : tally (varying o (P.Flex (radius n) o) σ) ≤
      tally (fun j => o ≠ j ∧ Piece.OneFlexible (P.rows σ) (radius n) o j) := by
    apply tally_mono
    rintro j ⟨hoj, h⟩
    refine ⟨hoj, ?_⟩
    rcases h with h | h
    · left
      change (P.placed (σ o)).Flex (radius n) o j
      rw [P.placed_flex, hpin o]
      exact h
    · right
      change (P.placed (σ j)).Flex (radius n) j o
      rw [P.placed_flex, hpin j]
      exact h
  obtain ⟨hrows, hd, hf⟩ := hp
  exact ⟨fun i => (hrows i).trans (Nat.mul_le_mul_left _ (hclean i)),
    hd.trans (Nat.mul_le_mul_left _ (hclean o)), hf.trans (Nat.mul_le_mul_left _ hflex)⟩

set_option maxHeartbeats 800000 in
theorem choose_intermediate {M : ℕ} (hr : RateRoom r b)
    (hnum : Numeric r b (Fintype.card I) a q) (ha : 1 ≤ a)
    (ht : P.Stage q a n) (hp : P.Supplied r n o)
    (hM : 2 ≤ M) (hi : Fintype.card I ≤ M) (hv : Fintype.card V ≤ M)
    (he : Fintype.card V * Fintype.card V ≤ M) (hcost : M ^ 7 < 2 ^ (a ^ 2)) :
    ∃ σ, P.IntermediateTests r q a n σ o := by
  let H := Aligned.shortMask P o n
  have hH : tally H ≤ Fintype.card I / b := by
    refine le_trans (tally_mono ?_) ((ht.bounds.shortRow (P.port o false)).trans hnum.row)
    exact fun _ hj => hj.2
  have hir : ¬P.Clean (radius n) Bool.not o o := by
    intro h
    have he' : radius n ≤ 0 := h.1 _ (Walk.nil _)
    have hR := radius_four n
    omega
  obtain ⟨A, hA, hy⟩ := batch_exists hr.seed hr.rows hr.slots hnum.size
    (C := P.Clean (radius n) Bool.not) (F := P.Flex (radius n) o)
    (n := n) (H := H) hp hir (fun ho => ho.1 rfl) hH
  obtain ⟨L, hL⟩ := Aligned.lists_exist P ht
  have hroom := Aligned.stage_room P hA hnum ha ht hL (Y := fun g => A.Site g g)
    (fun g => hA.sites g g) A.default_mask
  obtain ⟨σ, hσ, htest⟩ := A.choose hroom hM hi hv ((Aligned.arc_bound P).trans he) hcost
  have hw := Batch.widen_controls htest hnum.col_max hnum.int_max
  have hpin : ∀ i, σ i i = o := fun i => (hσ i).2.trans hA.pin
  refine ⟨σ, A.placed_tests P hσ hw hA.dir (Aligned.sends_short P hA),
    Aligned.edge_tests P hA hL hσ hw, placed_pools P hpin (hy σ hσ)⟩

end Middle

end Sampling

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Construction

open Sampling

/-- The size and tail inequalities depend on cardinalities alone. -/
theorem advance_of_rates {I : Type} [Fintype I] {r : Rates} {b l q : ℕ}
    (hr : RateRoom r b) (hk : Fintype.card I = q / 2 * q)
    (hlo : (r.K ^ (l + 2)) ^ 120 ≤ q) (hhi : q ≤ (r.K ^ (l + 2)) ^ 240) :
    CanAdvance I r q (r.K ^ (l + 2)) l := by
  intro V W inst P n o hn ht hp
  let a := scale r (r.K ^ (l + 2)) n
  obtain ⟨ha, haq⟩ := scale_interval r hn.le hlo
  have hlarge := r.large
  have ha' : 1 ≤ a := by change r.K ≤ a at ha; omega
  have hq : 4 ≤ q := by
    have hv : a ≤ q := (le_power_of_positive ha' (by omega : 1 ≤ 4)).trans haq
    change r.K ≤ a at ha
    omega
  have hsq : q * q ≤ 3 * Fintype.card I := by
    rw [hk, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hu : Fintype.card I ≤ q * q := by rw [hk]; exact Nat.mul_le_mul_right _ (by omega)
  have hnum := numeric hr ha haq hsq
  obtain ⟨hM, hi, hv, he, _, _⟩ := envelope_sizes hq hn.le hu ht.order
  have hh : envelope q l ^ 7 < 2 ^ (a ^ 2) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 1 ≤ envelope q l)
      (by omega : 7 ≤ 9)) (envelope_tail r (n := n) hhi)
  obtain ⟨σ, hσ⟩ := Middle.choose_intermediate P hr hnum ha' ht hp hM hi hv he hh
  exact ⟨σ, o, hσ⟩

/-- Keep the large exponent parameters symbolic while constructing
    the rates so arithmetic normalization never needs their expansions. -/
theorem rates_from_costs (B : ℕ → ℕ → ℕ) {c₀ e₀ : ℕ}
    (hc₀ : 8 * 15010 * 96 ≤ c₀) (he₀ : 9216 ≤ e₀) :
    ∃ (r : Rates) (b : ℕ), Base.SeedRoom r ∧ RateRoom r b ∧ B r.seed r.rows ≤ b := by
  let s := 128 + 4 * Base.flexCost + 40 * (2 ^ e₀ * 2 ^ c₀)
  let p := 2048 * s
  let b := 8 * p + B s p
  let c := 28 * ((2 * b) ^ 3) ^ 4 + 1 + (6 * b + 2)
  let k := 65536 + s + 16 * c
  have hs : 128 ≤ s := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hps : 2048 * s ≤ p := le_rfl
  have hb : 8 * p ≤ b := Nat.le_add_right _ _
  have hc : 6 * b + 2 ≤ c := Nat.le_add_left _ _
  have hk : 65536 + s + 16 * c = k := rfl
  let r : Rates :=
    { seed := s
      rows := p
      c := c
      K := k
      seed_pos := by omega
      c_pos := by omega
      seed_le := by omega
      rows_le := by omega
      rate := by omega
      large := by omega }
  have hf : 4 * Base.flexCost ≤ s := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have ht : 40 * (2 ^ e₀ * 2 ^ c₀) ≤ s := Nat.le_add_left _ _
  refine ⟨r, b, ⟨hf, c₀, e₀, hc₀, he₀, ht⟩, ?_, Nat.le_add_left _ _⟩
  exact ⟨hs, hps, hb, Nat.le_add_right _ _, hc⟩

theorem fixed_rates (B : ℕ → ℕ → ℕ) :
    ∃ (r : Rates) (b : ℕ), Base.SeedRoom r ∧ RateRoom r b ∧ B r.seed r.rows ≤ b :=
  rates_from_costs B (c₀ := 8 * 15010 * 96) (e₀ := 9216) le_rfl le_rfl

/-- The remaining construction target is the simultaneous placement
    in the final copies, including the region triple conditions. -/
theorem refute_of_closing {r : Rates} {b : ℕ} (hs : Base.SeedRoom r) (hr : RateRoom r b)
    (L : ℕ)
    (h : ∀ (l : ℕ) (F : Type) [Field F] [Fintype F] (S : Set F), L ≤ l → 1 ≤ l →
      (r.K ^ (l + 2)) ^ 120 ≤ Fintype.card F →
      Fintype.card F ≤ (r.K ^ (l + 2)) ^ 240 →
      Fintype.card ↥S = Fintype.card F / 2 →
      CanClose (Base.Label S) r (Fintype.card F) (r.K ^ (l + 2)) l) :
    ¬PolylogDiameter := by
  apply refute_of_later_placements r hs L
  intro l F inst fin S hL hl hlo hhi hp
  exact ⟨advance_of_rates hr (by rw [Base.label_card, hp]) hlo hhi,
    h l F S hL hl hlo hhi hp⟩

end Construction

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling

section Probes

variable {I J α : Type*} [Fintype I] [Fintype α] [Fintype (J → α)]

/-- Lift a one-coordinate count to an event invariant under arbitrary
    changes in that coordinate. -/
theorem free_mass (a : α) (P : (J → α) → Prop) (i : J) (H : α → Prop)
    {c : ℕ} (h : Fintype.card α ≤ tally H * c)
    (hp : ∀ v, P v → ∀ x, P ((rowSlot i).put v x)) :
    tally P ≤ tally (fun v => P v ∧ H (v i)) * c := by
  have hh : tally (fun _ : α => True) * 1 ≤ tally (fun x => True ∧ H x) * c := by
    simp only [tally_true, true_and, Nat.mul_one]
    exact h
  have hl := (rowSlot i).test_lower (P := P) (D := fun _ => True) (H := H) a hh
    (fun _ _ => True.intro) (fun v hv x _ => hp v hv x)
  rw [Nat.mul_one] at hl
  exact hl

theorem free_pair (a : α) (P : (J → α) → Prop) (i j : J) (H K : α → Prop)
    {c e : ℕ} (he : 1 ≤ e) (h : Fintype.card α ≤ tally H * c)
    (k : Fintype.card α ≤ tally K * e) (same : i = j → ∀ x, H x → K x)
    (hp : ∀ v, P v → ∀ l, l = i ∨ l = j → ∀ x, P ((rowSlot l).put v x)) :
    tally P ≤ tally (fun v => P v ∧ H (v i) ∧ K (v j)) * (c * e) := by
  let Q := fun v => P v ∧ H (v i)
  have h₁ : tally P ≤ tally Q * c := free_mass a P i H h
    (fun v hv => hp v hv i (Or.inl rfl))
  have h₂ : tally Q ≤ tally (fun v => P v ∧ H (v i) ∧ K (v j)) * e := by
    by_cases hij : i = j
    · subst j
      refine le_trans (tally_mono ?_) (le_right_factor he)
      exact fun v hv => ⟨hv.1, hv.2, same rfl _ hv.2⟩
    have hkeep : ∀ v, Q v → ∀ x, Q ((rowSlot j).put v x) := by
      intro v hv x
      refine ⟨hp v hv.1 j (Or.inr rfl) x, ?_⟩
      rw [rowSlot_other hij]
      exact hv.2
    refine (free_mass a Q j K k hkeep).trans (Nat.mul_le_mul_right _ (tally_mono ?_))
    exact fun _ hv => ⟨hv.1.1, hv.1.2, hv.2⟩
  exact h₁.trans ((Nat.mul_le_mul_right _ h₂).trans (le_of_eq (by ring)))

/-- A test may read the same coordinate twice. Different tests in the
    mask read disjoint sets of coordinates. -/
def SeparateKeys (T : I → Prop) (f g : I → J) : Prop :=
  ∀ i, T i → ∀ j, T j → i ≠ j → ∀ l, l = f i ∨ l = g i → f j ≠ l ∧ g j ≠ l

theorem probes_lower (a : α) (T : I → Prop) (f g : I → J) (H K : I → α → Prop)
    {c e d m : ℕ} (hc : 0 < c) (he : 0 < e) (hm : 2 * (c * e) * (m + d) ≤ tally T)
    (hsep : SeparateKeys T f g)
    (hh : ∀ i, T i → Fintype.card α ≤ tally (H i) * c)
    (hk : ∀ i, T i → Fintype.card α ≤ tally (K i) * e)
    (hsame : ∀ i, T i → f i = g i → ∀ x, H i x → K i x) :
    Scarce (fun _ : J → α => True) (2 ^ d) 1 (fun v =>
      tally (fun i => T i ∧ H i (v (f i)) ∧ K i (v (g i))) ≤ m) := by
  let E := fun i (v : J → α) => H i (v (f i)) ∧ K i (v (g i))
  have hu : Scarce (fun _ : J → α => True) (2 ^ d) 1
      (fun v => hits E (counted T) v ≤ m) := by
    apply scarce_lower_const _ _ _ (Nat.mul_pos hc he) hm
    intro i hi t hsub hn
    have hti := mem_counted.mp hi
    apply free_pair a _ (f i) (g i) (H i) (K i) he (hh i hti) (hk i hti) (hsame i hti)
    intro v hv l hl x
    refine ⟨True.intro, ?_⟩
    intro j hj
    have hne : i ≠ j := fun heq => hn (heq.symm ▸ hj)
    obtain ⟨hf, hg⟩ := hsep i hti j (mem_counted.mp (hsub hj)) hne l hl
    unfold E
    rw [rowSlot_other hf, rowSlot_other hg]
    exact hv.2 j hj
  apply hu.restrictEvent
  intro v _ hb
  rw [hits_counted]
  exact hb

theorem probes_upper (a : α) (T : I → Prop) (f : I → J) (H : α → Prop)
    {b n d : ℕ} (hb : 0 < b) (hm : tally T * n ≤ d * b)
    (hsep : SeparateKeys T f f) (hh : tally H * b ≤ Fintype.card α * n) :
    Scarce (fun _ : J → α => True) (2 ^ d) 1 (fun v =>
      3 * d ≤ tally (fun i => T i ∧ H (v (f i)))) := by
  let E := fun i (v : J → α) => H (v (f i))
  have hu : Scarce (fun _ : J → α => True) (2 ^ d) 1
      (fun v => 3 * d ≤ hits E (counted T) v) := by
    apply scarce_upper_const _ _ _ hb hm
    intro i hi t hsub hn
    let Q := prior (fun _ : J → α => True) E t
    have hl : Scarce (fun _ : α => True) b n H := by
      unfold Scarce
      simp only [true_and, tally_true]
      exact hh
    unfold Scarce
    apply (rowSlot (f i)).test_upper (P := Q) (D := fun _ => True) (H := H) a hl
    · exact fun _ _ => True.intro
    · intro v hv x _
      refine ⟨True.intro, ?_⟩
      intro j hj
      have hne : i ≠ j := fun heq => hn (heq.symm ▸ hj)
      have he := hsep i (mem_counted.mp hi) j (mem_counted.mp (hsub hj))
        hne (f i) (Or.inl rfl)
      unfold E
      rw [rowSlot_other he.1]
      exact hv.2 j hj
  apply hu.restrictEvent
  intro v _ hb
  rw [hits_counted]
  exact hb

end Probes

end Sampling

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling.Triples

variable {I J : Type*} {p : ℕ}

/-- A single coordinate for an unordered triple. -/
def key (i g j : J) : Finset J := {i, g, j}

theorem key_left (i g j : J) : key i g j = key g i j := by
  ext x
  simp [key, or_left_comm, or_assoc, or_comm]

theorem key_right (i g j : J) : key i g j = key i j g := by
  ext x
  simp [key, or_left_comm, or_assoc, or_comm]

def numbering (t : Finset J) (h : t.card = 3) : ↥t ≃ Fin 3 :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, h, Fintype.card_fin])

def index (t : Finset J) (x : J) : Fin 3 :=
  if h : t.card = 3 then
    if hx : x ∈ t then numbering t h ⟨x, hx⟩ else 0
  else 0

theorem index_ne {i g j : J} (hig : i ≠ g) (hij : i ≠ j) (hgj : g ≠ j) :
    index (key i g j) i ≠ index (key i g j) g := by
  have hcard : (key i g j).card = 3 := by
    unfold key
    rw [Finset.card_insert_of_notMem (show i ∉ ({g, j} : Finset J) by simp [hig, hij]),
      Finset.card_insert_of_notMem (show g ∉ ({j} : Finset J) by simp [hgj]),
      Finset.card_singleton]
  have hi : i ∈ key i g j := by simp [key]
  have hg : g ∈ key i g j := by simp [key]
  intro h
  unfold index at h
  simp only [dite_eq_left hcard, dite_eq_left hi, dite_eq_left hg] at h
  exact hig (congrArg Subtype.val ((numbering _ hcard).injective h))

abbrev Ticket (p : ℕ) := Fin 3 × Fin p
abbrev Draw (J : Type*) (p : ℕ) := Finset J → Ticket p

def marked (x : Ticket p) : Prop := x.2.val = 0
def openAt (i : Fin 3) (x : Ticket p) : Prop := x.1 = i ∧ ¬marked x
def cleanAt (i : Fin 3) (x : Ticket p) : Prop := x.1 = i ∧ marked x

theorem ticket_card (p : ℕ) : Fintype.card (Ticket p) = 3 * p := by
  simp only [Ticket, Fintype.card_prod, Fintype.card_fin]

theorem marked_card (hp : 0 < p) :
    tally (marked (p := p)) * p ≤ Fintype.card (Ticket p) * 1 := by
  let z : Fin p := ⟨0, hp⟩
  have hs : counted (marked (p := p)) ⊆
      Finset.univ.image (fun a : Fin 3 => (a, z)) := by
    intro x hx
    have hm : marked x := (mem_counted (P := marked (p := p)) (a := x)).mp hx
    have he : x.2 = z := Fin.ext (show x.2.val = 0 from hm)
    exact Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, Prod.ext rfl he.symm⟩
  have hh := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hh
  rw [ticket_card, Nat.mul_one, tally_counted]
  exact Nat.mul_le_mul_right _ hh

theorem open_mass (hp : 2 ≤ p) (i : Fin 3) :
    Fintype.card (Ticket p) ≤ tally (openAt (p := p) i) * 6 := by
  let z : Fin p := ⟨0, by omega⟩
  let f := fun a : Fin p => (i, a)
  have hf : Function.Injective f := fun _ _ he => congrArg Prod.snd he
  have hs : Finset.univ.image f ⊆ insert (i, z) (counted (openAt (p := p) i)) := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases ha : a.val = 0
    · exact Finset.mem_insert.mpr (Or.inl (Prod.ext rfl (Fin.ext ha)))
    · exact Finset.mem_insert.mpr (Or.inr (mem_counted.mpr ⟨rfl, ha⟩))
  have hh := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at hh
  rw [ticket_card, tally_counted]
  omega

theorem clean_mass (hp : 0 < p) (i : Fin 3) :
    Fintype.card (Ticket p) ≤ tally (cleanAt (p := p) i) * (3 * p) := by
  have hh : 0 < tally (cleanAt (p := p) i) :=
    tally_pos_of_exists ⟨(i, ⟨0, hp⟩), rfl, rfl⟩
  rw [ticket_card]
  exact le_left_factor hh

def exempt (v : Draw J p) (i g j : J) : Prop :=
  (v (key i g j)).1 = index (key i g j) i

def blue (v : Draw J p) (i g j : J) : Prop := marked (v (key i g j))

theorem exempt_symm (v : Draw J p) (i g j : J) : exempt v i g j ↔ exempt v i j g := by
  unfold exempt
  rw [key_right i g j]

theorem blue_symm (v : Draw J p) (i g j : J) : blue v i g j ↔ blue v i j g := by
  unfold blue
  rw [key_right i g j]

theorem unique_exemption (v : Draw J p) {i g j : J}
    (hig : i ≠ g) (hij : i ≠ j) (hgj : g ≠ j) :
    exempt v i g j → ¬exempt v g i j := by
  intro hi hg
  unfold exempt at hi hg
  rw [key_left g i j] at hg
  exact index_ne hig hij hgj (hi.symm.trans hg)

/-- All labels in a copy name distinct regions outside that copy. -/
structure Names (I J : Type*) where
  atLabel : J → I → J
  distinct : ∀ i, Function.Injective (atLabel i)
  outside : ∀ i g, i ≠ atLabel i g

namespace Names

variable (N : Names I J)

def cell (i : J) (g j : I) : Finset J := key i (N.atLabel i g) (N.atLabel i j)

theorem cell_ne {i : J} {g a j l : I} (hjl : j ≠ l) (_hgj : g ≠ j) (haj : a ≠ j) :
    N.cell i g j ≠ N.cell i a l := by
  intro h
  have hm : N.atLabel i j ∈ N.cell i g j := by simp [cell, key]
  rw [h] at hm
  simp only [cell, key, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with he | he | he
  · exact N.outside i j he.symm
  · exact haj (N.distinct i he).symm
  · exact hjl (N.distinct i he)

theorem separate (i : J) (g a : I) (T : I → Prop)
    (h : ∀ j, T j → g ≠ j ∧ a ≠ j) :
    SeparateKeys T (N.cell i g) (N.cell i a) := by
  intro j hj l hl hne u hu
  obtain ⟨hg, ha⟩ := h l hl
  rcases hu with rfl | rfl
  · exact ⟨N.cell_ne (Ne.symm hne) hg hg, N.cell_ne (Ne.symm hne) ha hg⟩
  · exact ⟨N.cell_ne (Ne.symm hne) hg ha, N.cell_ne (Ne.symm hne) ha ha⟩

end Names

end Sampling.Triples

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling.Triples

variable {I J : Type*} [Fintype I] {p s d : ℕ}

/-- Numerical room for the three families of tests on triples. -/
structure Space (k p s d : ℕ) : Prop where
  colors : 2 ≤ p
  small : d ≤ s
  high : k ≤ 512 * s * p
  inside : 2 * (6 * 6) * (s + d) + 2 ≤ k / 3
  outside : 2 * (3 * p * 1) * (s + d) + 2 ≤ k / 3

theorem triple_space {b k : ℕ} (hb : 1024 ≤ b) (hk : b ≤ k)
    (hd : d ≤ k / b) : Space k (b / 128) (k / b) d := by
  let s := k / b
  let p := b / 128
  have hpos : 0 < b := by omega
  have hs : 1 ≤ s := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hk)
  have hp : 2 ≤ p := by unfold p; omega
  have hb' : 128 * p ≤ b ∧ b ≤ 256 * p := by unfold p; omega
  have hlow : b * s ≤ k := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hu : k ≤ 2 * b * s := by
    have he := Nat.mod_add_div k b
    change k % b + b * s = k at he
    have hm := Nat.mod_lt k hpos
    have hbs : b ≤ b * s := le_right_factor hs
    rw [Nat.mul_assoc]
    omega
  have hk' : 1024 * s ≤ k := (Nat.mul_le_mul_right _ hb).trans hlow
  have hpk : 128 * p * s ≤ k := (Nat.mul_le_mul_right _ hb'.1).trans hlow
  change d ≤ s at hd
  refine ⟨hp, hd, ?_, ?_, ?_⟩
  · refine hu.trans ((Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 hb'.2)).trans ?_)
    change 2 * (256 * p) * s ≤ 512 * s * p
    exact le_of_eq (by ring)
  · change 2 * (6 * 6) * (s + d) + 2 ≤ k / 3
    omega
  · have hh : 2 * (3 * p * 1) * (s + d) ≤ 12 * (p * s) := by
      refine (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hd)).trans (le_of_eq ?_)
      ring
    rw [Nat.mul_assoc] at hpk
    change 2 * (3 * p * 1) * (s + d) + 2 ≤ k / 3
    omega

namespace Names

variable (N : Names I J) (U : I → I → Prop)

def Light (s : ℕ) (i : J) (g : I) (v : Draw J p) : Prop :=
  tally (fun j => g ≠ j ∧ marked (v (N.cell i g j))) ≤ 1536 * s

def Inside (i : J) (g a : I) (v : Draw J p) (j : I) : Prop :=
  (U g j ∧ g ≠ j ∧ a ≠ j) ∧ openAt (index (N.cell i g j) i) (v (N.cell i g j)) ∧
    openAt (index (N.cell i a j) i) (v (N.cell i a j))

def Outside (i : J) (g : I) (v : Draw J p) (j : I) : Prop :=
  (U g j ∧ g ≠ j) ∧ cleanAt (index (N.cell i g j) (N.atLabel i g)) (v (N.cell i g j))

structure Balanced (s : ℕ) (v : Draw J p) : Prop where
  light : ∀ i g, N.Light s i g v
  internal : ∀ i g a, s ≤ tally (N.Inside U i g a v)
  external : ∀ i g, s ≤ tally (N.Outside U i g v)

section Tails

variable [Fintype (Draw J p)]

theorem light_tail (h : Space (Fintype.card I) p s d) (i : J) (g : I) :
    Scarce (fun _ : Draw J p => True) (2 ^ d) 1 (fun v => ¬N.Light s i g v) := by
  let T := fun j => g ≠ j
  have ht : tally T ≤ Fintype.card I := Finset.card_le_univ (counted T)
  have hp : 0 < p := lt_of_lt_of_le (by omega : 0 < 2) h.colors
  let a : Ticket p := (0, ⟨0, hp⟩)
  have hcost : tally T * 1 ≤ 512 * s * p := by rw [Nat.mul_one]; exact ht.trans h.high
  have hu := probes_upper a T (N.cell i g) marked hp hcost
    (N.separate i g g T (fun _ hj => ⟨hj, hj⟩)) (marked_card hp)
  have hd : d ≤ 512 * s := h.small.trans (le_left_factor (by omega : 1 ≤ 512))
  apply (hu.weaken (Nat.pow_le_pow_right (by omega) hd) le_rfl).restrictEvent
  intro v _ hn
  unfold Light at hn
  unfold T
  omega

theorem inside_tail (h : Space (Fintype.card I) p s d)
    (hu : ∀ g, Fintype.card I / 3 ≤ tally (U g)) (i : J) (g a : I) :
    Scarce (fun _ : Draw J p => True) (2 ^ d) 1
      (fun v => ¬s ≤ tally (N.Inside U i g a v)) := by
  let T := fun j => U g j ∧ g ≠ j ∧ a ≠ j
  have ht : tally (U g) ≤ 1 + 1 + tally T := by
    refine le_trans (tally_mono ?_) ((tally_or_le (fun j => g = j ∨ a = j) T).trans
      (Nat.add_le_add ((tally_or_le _ _).trans
        (Nat.add_le_add (tally_index_eq g) (tally_index_eq a))) le_rfl))
    intro j hj
    by_cases he : g = j ∨ a = j
    · exact Or.inl he
    exact Or.inr ⟨hj, fun h' => he (Or.inl h'), fun h' => he (Or.inr h')⟩
  have hm : 2 * (6 * 6) * (s + d) ≤ tally T := by
    have hb := h.inside.trans (hu g)
    omega
  let z : Ticket p := (0, ⟨0, lt_of_lt_of_le (by omega : 0 < 2) h.colors⟩)
  let H := fun l j => openAt (p := p) (index (N.cell i l j) i)
  have hb := probes_lower z T (N.cell i g) (N.cell i a) (H g) (H a)
    (by omega : 0 < 6) (by omega : 0 < 6) hm
    (N.separate i g a T (fun _ hj => hj.2))
    (fun _ _ => open_mass h.colors _) (fun _ _ => open_mass h.colors _) (by
      intro j _ he x hx
      unfold H at hx ⊢
      rw [← he]
      exact hx)
  exact hb.restrictEvent (fun _ _ hn => (lt_of_not_ge hn).le)

theorem outside_tail (h : Space (Fintype.card I) p s d)
    (hu : ∀ g, Fintype.card I / 3 ≤ tally (U g)) (i : J) (g : I) :
    Scarce (fun _ : Draw J p => True) (2 ^ d) 1
      (fun v => ¬s ≤ tally (N.Outside U i g v)) := by
  let T := fun j => U g j ∧ g ≠ j
  have ht : tally (U g) ≤ 1 + tally T :=
    Middle.miss_one (U g) T g (fun _ hj hn => ⟨hj, hn⟩)
  have hm : 2 * (3 * p * 1) * (s + d) ≤ tally T := by
    have hb := h.outside.trans (hu g)
    omega
  have hp : 0 < p := lt_of_lt_of_le (by omega : 0 < 2) h.colors
  let z : Ticket p := (0, ⟨0, hp⟩)
  let H := fun j => cleanAt (p := p) (index (N.cell i g j) (N.atLabel i g))
  have hb := probes_lower z T (N.cell i g) (N.cell i g) H (fun _ _ => True)
    (by omega : 0 < 3 * p) (by omega : 0 < 1) hm
    (N.separate i g g T (fun _ hj => ⟨hj.2, hj.2⟩))
    (fun _ _ => clean_mass hp _) (by intro j _; rw [tally_true, Nat.mul_one])
    (fun _ _ _ _ _ => True.intro)
  apply hb.restrictEvent
  intro v _ hn
  refine le_trans (tally_mono ?_) (lt_of_not_ge hn).le
  exact fun _ hj => ⟨hj.1, hj.2.1⟩

end Tails

set_option maxHeartbeats 800000 in
theorem draw_exists [Fintype J] {M : ℕ} (h : Space (Fintype.card I) p s d)
    (hu : ∀ g, Fintype.card I / 3 ≤ tally (U g))
    (hM : 2 ≤ M) (hi : Fintype.card I ≤ M) (hj : Fintype.card J ≤ M)
    (ht : M ^ 9 < 2 ^ d) : ∃ v : Draw J p, N.Balanced U s v := by
  have hp : 0 < p := lt_of_lt_of_le (by omega : 0 < 2) h.colors
  let z : Ticket p := (0, ⟨0, hp⟩)
  letI : Fintype (J → Bool) := Classical.choice (arrows_finite (fun _ : J => false))
  let χ : Finset J → J → Bool := fun t j => decide (j ∈ t)
  have hχ : Function.Injective χ := by
    intro u w he
    ext j
    constructor
    · intro hj'
      have he' : χ u j = true := decide_eq_true hj'
      rw [he] at he'
      exact of_decide_eq_true he'
    · intro hj'
      have he' : χ w j = true := decide_eq_true hj'
      rw [← he] at he'
      exact of_decide_eq_true he'
  letI : Fintype (Finset J) := Fintype.ofInjective χ hχ
  letI : Fintype (Draw J p) := Classical.choice (arrows_finite (fun _ : Finset J => z))
  let L := fun i g (v : Draw J p) => N.Light s i g v
  let A := fun i g a (v : Draw J p) => s ≤ tally (N.Inside U i g a v)
  let B := fun i g (v : Draw J p) => s ≤ tally (N.Outside U i g v)
  have hL := scarce_forall (fun i v => ∀ g, L i g v)
    (fun i => scarce_forall (L i) (N.light_tail h i))
  have hA := scarce_forall (fun i v => ∀ g a, A i g a v)
    (fun i => scarce_forall (fun g v => ∀ a, A i g a v)
      (fun g => scarce_forall (A i g) (N.inside_tail U h hu i g)))
  have hB := scarce_forall (fun i v => ∀ g, B i g v)
    (fun i => scarce_forall (B i) (N.outside_tail U h hu i))
  have hbound : Fintype.card J * (Fintype.card I * 1) ≤ M ^ 3 := by
    rw [Nat.mul_one]
    refine (Nat.mul_le_mul hj hi).trans ?_
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h₃ : Fintype.card J * (Fintype.card I * (Fintype.card I * 1)) ≤ M ^ 3 := by
    rw [Nat.mul_one]
    exact (Nat.mul_le_mul hj (Nat.mul_le_mul hi hi)).trans (le_of_eq (by ring))
  have hcost : M ^ 3 + (M ^ 3 + M ^ 3) < 2 ^ d := by
    apply lt_of_le_of_lt _ ht
    have hh : 3 ≤ M ^ 6 := (show 3 ≤ (2 : ℕ) ^ 6 by omega).trans (Nat.pow_le_pow_left hM _)
    exact le_trans (le_of_eq (show M ^ 3 + (M ^ 3 + M ^ 3) = M ^ 3 * 3 by ring))
      ((Nat.mul_le_mul_left _ hh).trans (le_of_eq (by ring)))
  have hz : 0 < tally (fun _ : Draw J p => True) :=
    tally_pos_of_exists ⟨fun _ => z, True.intro⟩
  obtain ⟨v, _, hl, ha, hb⟩ := scarce_success (scarce_joint hL (scarce_joint hA hB)) hz
    (lt_of_le_of_lt (Nat.add_le_add hbound (Nat.add_le_add h₃ hbound)) hcost)
  exact ⟨v, hl, ha, hb⟩

end Names

end Sampling.Triples

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling.Triples.Names

variable {I J : Type*} [Fintype I] {p s n : ℕ} {o : I}
variable {C : I → I → Prop} {F H : I → Prop}

variable (N : Names I J) (U : I → I → Prop) (v : Draw J p)

def blank (i : J) (g j : I) : Prop :=
  exempt v i (N.atLabel i g) (N.atLabel i j)

def white (i : J) (g j : I) : Prop :=
  N.blank v i g j ∧ marked (v (N.cell i g j))

/-- In a nonexempt region every direction outside U is prescribed
    flexible. Asymmetry of U ensures at least one such direction. -/
def lock (i : J) (g j : I) : Prop :=
  g ≠ j ∧ (N.white v i g j ∨ (¬N.blank v i g j ∧ ¬U g j))

def offer (o : I) (C : I → I → Prop) (F : I → Prop) (i : J) (g j : I) : I → Prop :=
  if N.white v i g j then C o else F

def scheme (o : I) (C : I → I → Prop) (F H : I → Prop) (i : J) (g : I) : Plan I I :=
  scheduled (U g) H (N.lock U v i g) (N.offer v o C F i g)

theorem blank_rev (i : J) (g j : I) : N.blank v i g j ↔ N.blank v i j g :=
  exempt_symm _ _ _ _

theorem white_rev (i : J) (g j : I) : N.white v i g j ↔ N.white v i j g := by
  unfold white
  rw [N.blank_rev v i g j]
  unfold cell
  rw [key_right i (N.atLabel i g) (N.atLabel i j)]

theorem unlocked {i : J} {g j : I}
    (h : openAt (index (N.cell i g j) i) (v (N.cell i g j))) :
    ¬N.lock U v i g j ∧ ¬N.lock U v i j g := by
  have hb : N.blank v i g j := h.1
  have hw : ¬N.white v i g j := fun hw => h.2 hw.2
  constructor
  · rintro ⟨_, hw' | h'⟩
    · exact hw hw'
    · exact h'.1 hb
  · rintro ⟨_, hw' | h'⟩
    · exact hw ((N.white_rev v i g j).mpr hw')
    · exact h'.1 ((N.blank_rev v i g j).mp hb)

theorem external_free {i : J} {g j : I} (h : N.Outside U i g v j) :
    g ≠ j ∧ U g j ∧ ¬N.blank v i g j ∧ ¬N.lock U v i g j := by
  have hn : N.atLabel i g ≠ N.atLabel i j := fun he => h.1.2 (N.distinct _ he)
  have hb : ¬N.blank v i g j := fun he =>
    index_ne (N.outside i g) (N.outside i j) hn (Eq.trans (Eq.symm he) h.2.1)
  refine ⟨h.1.2, h.1.1, hb, ?_⟩
  rintro ⟨_, hw | h'⟩
  · exact hb hw.1
  · exact h'.2 h.1.1

theorem external_white {i : J} {g j a b : I} (h : N.Outside U i g v j)
    (ha : N.atLabel (N.atLabel i g) a = i)
    (hb : N.atLabel (N.atLabel i g) b = N.atLabel i j) :
    N.white v (N.atLabel i g) a b := by
  unfold white blank exempt cell
  rw [ha, hb, key_left (N.atLabel i g) i (N.atLabel i j)]
  exact h.2

variable {N U v}

theorem Balanced.free_count (h : N.Balanced U s v)
    (hu : ∀ g, Fintype.card I / 3 ≤ tally (U g)) (i : J) (g : I) :
    Fintype.card I / 3 ≤ 1536 * s + tally (fun j => U g j ∧ ¬N.lock U v i g j) := by
  refine (hu g).trans ((tally_mono ?_).trans ((tally_or_le _ _).trans
    (Nat.add_le_add (h.light i g) le_rfl)))
  intro j hj
  by_cases hm : N.lock U v i g j
  · rcases hm with ⟨hn, hw | hh⟩
    · exact Or.inl ⟨hn, hw.2⟩
    · exact (hh.2 hj).elim
  · exact Or.inr ⟨hj, hm⟩

theorem Balanced.lock_count (h : N.Balanced U s v)
    (hu : ∀ g, Fintype.card I / 3 ≤ tally (U g)) (i : J) (g : I) :
    tally (N.lock U v i g) + Fintype.card I / 3 ≤ Fintype.card I + 1536 * s := by
  let M := N.lock U v i g
  let T := fun j => U g j ∧ ¬M j
  have hdisj : Disjoint (counted M) (counted T) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    have ht : T j := (mem_counted (P := T)).mp hj'
    exact ht.2 ((mem_counted (P := M)).mp hj)
  have hsum : tally M + tally T ≤ Fintype.card I := by
    rw [tally_counted, tally_counted, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hl : Fintype.card I / 3 ≤ 1536 * s + tally T := h.free_count hu i g
  change tally M + Fintype.card I / 3 ≤ Fintype.card I + 1536 * s
  omega

theorem Balanced.white_crowd (h : N.Balanced U s v)
    (hcf : ∀ b, C o b → ¬F b) {i : J} {g j : I} (hj : N.white v i g j) :
    tally ((N.scheme U v o C F H i g).crowd j) ≤ 1536 * s := by
  refine le_trans (tally_mono ?_) (h.light i g)
  intro l hl
  have hm : N.lock U v i g l := Classical.byContradiction hl.1
  obtain ⟨b, hb, hb'⟩ := hl.2
  have hc : N.offer v o C F i g j b := hb.1
  have hd : N.offer v o C F i g l b := hb'.1
  by_cases hw : N.white v i g l
  · exact ⟨hm.1, hw.2⟩
  unfold offer at hc hd
  rw [ite_eq_left hj] at hc
  rw [ite_eq_right hw] at hd
  exact (hcf b hc hd).elim

theorem Balanced.pools {r : Rates} (h : N.Balanced U s v)
    (hu : ∀ g, Fintype.card I / 3 ≤ tally (U g))
    (hp : Supply r n o C F) (hn : n ≠ 0) (hs : 1 ≤ s)
    (hl : 262144 * r.seed * s ≤ Fintype.card I)
    (hH : tally H ≤ s) (hcf : ∀ b, C o b → ¬F b)
    (i : J) (g j : I) :
    2 * s + 2 + tally ((N.scheme U v o C F H i g).crowd j) ≤
      tally ((N.scheme U v o C F H i g).pool j) := by
  let M := N.lock U v i g
  let B := N.offer v o C F i g
  let A := N.scheme U v o C F H i g
  have hhigh : tally (fun b => B j b ∧ H b) ≤ s :=
    le_trans (tally_mono (fun _ h' => h'.2)) hH
  have hsplit := tally_split (B j) H
  have hgoal : 2 * s + 2 + tally (A.crowd j) + s ≤ tally (B j) := by
    obtain ⟨_, hd, hf⟩ := hp
    simp only [ite_eq_right hn] at hd hf
    have hseed := r.seed_pos
    by_cases hw : N.white v i g j
    · have hh : tally (A.crowd j) ≤ 1536 * s := h.white_crowd hcf hw
      have hc : 4096 * s ≤ tally (C o) := by
        apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 64 * r.seed)
        exact le_trans (le_of_eq (show 64 * r.seed * (4096 * s) =
          262144 * r.seed * s by ring)) (hl.trans hd)
      have he : B j = C o := by simp [B, offer, hw]
      rw [he]
      omega
    · have hh : tally (A.crowd j) ≤ tally M := scheduled_crowd (U g) H M B j
      have hc : tally M + Fintype.card I / 3 ≤ Fintype.card I + 1536 * s :=
        h.lock_count hu i g
      have hk : 262144 * s ≤ Fintype.card I :=
        (Nat.mul_le_mul_right _ (le_right_factor hseed)).trans hl
      have he : B j = F := by simp [B, offer, hw]
      rw [he]
      omega
  change 2 * s + 2 + tally (A.crowd j) ≤ tally (fun b => B j b ∧ ¬H b)
  omega

end Sampling.Triples.Names

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling.Triples

variable {I J : Type*} [Fintype I] {o : I} {r : Rates} {b n p s : ℕ}
variable {C : I → I → Prop} {F H : I → Prop}

/-- The same masks are used in both copies of each region. -/
def Strong (F H : I → Prop) (σ : Deck I) (g j : I) : Prop :=
  F (σ g j) ∧ ¬H (σ g j)

structure Closing (N : Names I J) (o : I) (C : I → I → Prop) (F H : I → Prop)
    (b : ℕ) (A : J → Batch I) (Y : J → I → I → Prop) : Prop where
  aligned : ∀ i, Aligned (A i) o C H b
  extra : ∀ i g, (A i).s ≤ tally (Y i g)
  out : ∀ i g j, Y i g j → g ≠ j ∧ ((A i).rule g).outgoing j
  cover : ∀ i g j a l, g ≠ j → N.atLabel (N.atLabel i g) a = i →
    N.atLabel (N.atLabel i g) l = N.atLabel i j →
    ∀ σ τ, (A i).Sample σ → (A (N.atLabel i g)).Sample τ →
      (Strong F H σ g j ∨ Strong F H σ j g) ∨
        (Strong F H τ a l ∨ Strong F H τ l a)
  outer : ∀ i g j a l, Y i g j → N.atLabel (N.atLabel i g) a = i →
    N.atLabel (N.atLabel i g) l = N.atLabel i j →
    ∀ σ τ, (A i).Sample σ → (A (N.atLabel i g)).Sample τ →
      Strong F H σ j g ∧ Middle.clearPair o C τ a l

namespace Names

variable {N : Names I J} {U : I → I → Prop} {v : Draw J p}

theorem forced_clean {i : J} {σ : Deck I} {g j : I}
    (h : ∀ l, (N.scheme U v o C F H i l).Fits (σ l))
    (hg : g ≠ j) (hw : N.white v i g j) : C o (σ g j) := by
  have hm : N.lock U v i g j := ⟨hg, Or.inl hw⟩
  have ht : N.offer v o C F i g j (σ g j) :=
    scheduled_match (U := U g) (H := H) (h g j) hm
  simpa [offer, hw] using ht

theorem forced_flex {i : J} {σ : Deck I} {g j : I}
    (h : ∀ l, (N.scheme U v o C F H i l).Fits (σ l))
    (hg : g ≠ j) (hb : ¬N.blank v i g j) (hu : ¬U g j) :
    Strong F H σ g j := by
  have hm : N.lock U v i g j := ⟨hg, Or.inr ⟨hb, hu⟩⟩
  have hw : ¬N.white v i g j := fun hw => hb hw.1
  rcases h g j with h' | h'
  · exact (h'.1 hm).elim
  · have ht : N.offer v o C F i g j (σ g j) := h'.2.1
    exact ⟨by simpa [offer, hw] using ht, h'.2.2⟩

theorem forced_pair {i : J} {σ : Deck I} {g j : I}
    (h : ∀ l, (N.scheme U v o C F H i l).Fits (σ l))
    (hd : ∀ x y, U x y → ¬U y x) (hg : g ≠ j) (hb : ¬N.blank v i g j) :
    Strong F H σ g j ∨ Strong F H σ j g := by
  by_cases hu : U g j
  · exact Or.inr (forced_flex h (Ne.symm hg)
      (fun he => hb ((N.blank_rev v i g j).mpr he)) (hd _ _ hu))
  · exact Or.inl (forced_flex h hg hb hu)

set_option maxHeartbeats 1000000 in
theorem Balanced.schedule (h : N.Balanced U (Fintype.card I / b) v)
    (hr : RateRoom r b) (hb : 262144 * r.seed ≤ b) (hk : b ≤ Fintype.card I)
    (hu : ∀ g, Fintype.card I / 3 ≤ tally (U g)) (hd : ∀ x y, U x y → ¬U y x)
    (hp : Supply r n o C F) (hn : n ≠ 0) (ho : ¬H o)
    (hh : tally H ≤ Fintype.card I / b) (hcf : ∀ x, C o x → ¬F x) :
    ∃ A Y, Closing N o C F H b A Y := by
  let s := Fintype.card I / b
  have hs : 1 ≤ s := (Nat.le_div_iff_mul_le hr.pos).mpr (by simpa using hk)
  have hl : 262144 * r.seed * s ≤ Fintype.card I := by
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hlarge : 262144 * s ≤ Fintype.card I :=
    (Nat.mul_le_mul_right _ (le_right_factor r.seed_pos)).trans hl
  let R := N.scheme U v o C F H
  have hpin : ∀ i g, (R i g).Allows g o :=
    fun _ _ => Or.inl ⟨fun hw => hw.1 rfl, fun hh' => (ho hh').elim⟩
  have hout : ∀ i g, 2 * s + 2 + tally (R i g).short ≤ tally (R i g).outgoing := by
    intro i g
    have hv := h.free_count hu i g
    change 2 * s + 2 + tally H ≤ tally (fun j => U g j ∧ ¬N.lock U v i g j)
    change Fintype.card I / 3 ≤ 1536 * s + _ at hv
    change tally H ≤ s at hh
    omega
  let A := fun i => Batch.ofPools o (R i) C b hr.pos hk (hpin i) (hout i)
    (fun g j _ => h.pools hu hp hn hs hl hh hcf i g j)
    (fun _ => Middle.rich_rows hp hr.slots hk hr.pos hh)
  let Y := fun i g => N.Outside U i g v
  have hfit : ∀ i σ, (A i).Sample σ → ∀ l, (N.scheme U v o C F H i l).Fits (σ l) :=
    fun _ _ hσ l => (hσ l).1
  refine ⟨A, Y, ?_, h.external, ?_, ?_, ?_⟩
  · intro i
    refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, ?_, ?_⟩
    · exact fun g j hgj hjg => hd g j hgj.1 hjg.1
    · intro g a
      refine (h.internal i g a).trans (tally_mono ?_)
      rintro j ⟨⟨hU, hg, ha⟩, h₁, h₂⟩
      obtain ⟨hg₁, hg₂⟩ := N.unlocked U v h₁
      obtain ⟨ha₁, ha₂⟩ := N.unlocked U v h₂
      exact ⟨hg, ha, ⟨hU, hg₁⟩, ha₁, Or.inl hg₂, Or.inl ha₂⟩
  · intro i g j hj
    obtain ⟨hg, hU, _, hh'⟩ := N.external_free U v hj
    exact ⟨hg, hU, hh'⟩
  · intro i g j a l hgj ha hj σ τ hσ hτ
    by_cases he : N.blank v i g j
    · right
      have hal : a ≠ l := by
        intro heq
        subst l
        exact N.outside i j (ha.symm.trans hj)
      refine forced_pair (hfit _ _ hτ) hd hal ?_
      unfold blank
      rw [ha, hj]
      exact unique_exemption v (N.outside i g) (N.outside i j)
        (fun he' => hgj (N.distinct i he')) he
    · exact Or.inl (forced_pair (hfit _ _ hσ) hd hgj he)
  · intro i g j a l hy ha hj σ τ hσ hτ
    obtain ⟨hg, hu', hblank, _⟩ := N.external_free U v hy
    have hw := N.external_white U v hy ha hj
    have hal : a ≠ l := by
      intro heq
      subst l
      exact N.outside i j (ha.symm.trans hj)
    exact ⟨forced_flex (hfit _ _ hσ) (Ne.symm hg)
      (fun he => hblank ((N.blank_rev v i g j).mpr he)) (hd _ _ hu'),
      hal, forced_clean (hfit _ _ hτ) hal hw,
      forced_clean (hfit _ _ hτ) (Ne.symm hal) ((N.white_rev v _ _ _).mp hw)⟩

theorem closing_exists [Fintype J] (N : Names I J)
    (hr : RateRoom r b) (hb : 262144 * r.seed ≤ b) (hk : b ≤ Fintype.card I)
    (hp : Supply r n o C F) (hn : n ≠ 0) (ho : ¬H o)
    (hh : tally H ≤ Fintype.card I / b) (hcf : ∀ x, C o x → ¬F x)
    {M d : ℕ} (hM : 2 ≤ M) (hi : Fintype.card I ≤ M) (hj : Fintype.card J ≤ M)
    (hd : d ≤ Fintype.card I / b) (ht : M ^ 9 < 2 ^ d) :
    ∃ A Y, Closing N o C F H b A Y := by
  have hs := r.seed_pos
  have hspace := triple_space (by omega : 1024 ≤ b) hk hd
  obtain ⟨U, hu, hdir⟩ := directed_slots (I := I) (Fintype.card I / 3) (by omega)
  obtain ⟨v, hv⟩ := N.draw_exists U hspace hu hM hi hj ht
  exact hv.schedule hr hb hk hu hdir hp hn ho hh hcf

end Names

end Sampling.Triples

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Sampling.Triples

open Aligned

variable {I J V W : Type} [Fintype I] [Fintype J] [Fintype V]

/-- Tests indexed by local representatives of the opposite copy. -/
abbrev Tests (I J V : Type) :=
  (J × Bool) → (J × Bool) → (I × V) → Deck I → I → Prop

structure Selected (N : Names I J) (P : Piece I V W) (o : I) (r : Rates)
    (b q a n : ℕ) (T : Tests I J V) (A : J → Batch I) (Y : J → I → I → Prop)
    (L : Arc P → I → Prop) (v : J × Bool → Deck I) : Prop where
  schedule : Closing N o (P.Clean (radius n) Bool.not) (P.Flex (radius n) o)
    (shortMask P o n) b A Y
  lists : Lists P q a n L
  sample : ∀ c : J × Bool, (A c.1).Sample (v c)
  controls : ∀ c : J × Bool, (A c.1).Controls (P.Short (radius n)) L
    (P.Short (radius n) (P.port (A c.1).pin false)) (Y c.1)
    (r.c * (a * q)) (a ^ 3) (q / a / r.c) (v c)
  cross : ∀ c d x g e, d ≠ c → tally (T c d x (v d)) ≤ r.K * a * q →
    tally (fun j => T c d x (v d) j ∧ L e (v c g j)) ≤ a ^ 3

set_option maxHeartbeats 1000000 in
/-- Select every final copy at once. Truncation makes the mask bound
    uniform over all outcomes of an independently sampled copy. -/
theorem select_all (N : Names I J) (P : Piece I V W) (o : I) {r : Rates}
    {b q a n M : ℕ} (T : Tests I J V) (hr : RateRoom r b)
    (hb : 262144 * r.seed ≤ b) (hnum : Numeric r b (Fintype.card I) a q)
    (ha : r.K ≤ a) (hq : a ≤ q) (hn : n ≠ 0) (ht : P.Stage q a n) (hp : P.Supplied r n o)
    (hM : 2 ≤ M) (hi : Fintype.card I ≤ M) (hv : Fintype.card V ≤ M)
    (he : Fintype.card V * Fintype.card V ≤ M) (hj : Fintype.card J * 2 ≤ M)
    (hx : Fintype.card I * Fintype.card V ≤ M) (hcost : M ^ 9 < 2 ^ (a ^ 2)) :
    ∃ A Y L v, Selected N P o r b q a n T A Y L v := by
  have hlarge := r.large
  have ha' : 1 ≤ a := by omega
  have hd : a ^ 2 ≤ Fintype.card I / b := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left a hq).trans hnum.row
  have hh : tally (shortMask P o n) ≤ Fintype.card I / b := by
    refine le_trans (tally_mono ?_) ((ht.bounds.shortRow (P.port o false)).trans hnum.row)
    exact fun _ hj' => hj'.2
  have hcf : ∀ x, P.Clean (radius n) Bool.not o x → ¬P.Flex (radius n) o x := by
    intro x hc hf
    have he' : false = !false := hc.2 false false (hf false false)
    cases he'
  obtain ⟨A, Y, h⟩ := N.closing_exists hr hb hnum.size
    (C := P.Clean (radius n) Bool.not) (F := P.Flex (radius n) o)
    (H := shortMask P o n) hp hn (fun h' => h'.1 rfl) hh hcf hM hi (by omega) hd hcost
  obtain ⟨L, hL⟩ := lists_exist P ht
  let T' : Tests I J V := fun c d x τ j =>
    tally (T c d x τ) ≤ r.K * a * q ∧ T c d x τ j
  have hT (c d : J × Bool) (x : I × V) (τ : Deck I) :
      tally (T' c d x τ) ≤ r.K * a * q := by
    by_cases hh' : tally (T c d x τ) ≤ r.K * a * q
    · exact le_trans (tally_mono (fun _ h' => h'.2)) hh'
    · have hz : counted (T' c d x τ) = ∅ := by
        ext j
        rw [mem_counted]
        simp [T', hh']
      rw [tally_counted, hz, Finset.card_empty]
      exact Nat.zero_le _
  have hs : ∀ c, (A c).pin = o := fun c => (h.aligned c).pin
  let H := P.Short (radius n) (P.port o false)
  have hroom (c : J × Bool) :
      (A c.1).Room (P.Short (radius n)) L H (Y c.1)
        (colScale b a q) (intScale b a) (a ^ 2) (q / a / r.c) := by
    have hw := stage_room P (h.aligned c.1) hnum ha' ht hL (h.extra c.1) (h.out c.1)
    rw [hs c.1] at hw
    exact hw
  have hJ : Fintype.card (J × Bool) ≤ M := by
    rw [Fintype.card_prod, Fintype.card_bool]
    exact hj
  have hX : Fintype.card (I × V) ≤ M := by rw [Fintype.card_prod]; exact hx
  obtain ⟨v, hv', hw, hm⟩ := Batch.choose_copies
    (fun c : J × Bool => A c.1) (P.Short (radius n)) L H (fun c => Y c.1) T'
    hnum.int_min hroom (by
      intro c d _ x τ
      rw [(h.aligned c.1).slots]
      exact (hT c d x τ).trans hnum.small) (by
      intro c d _ x e τ
      rw [(h.aligned c.1).slots]
      exact (Nat.mul_le_mul (hT c d x τ) (hL e).upper).trans hnum.mixed)
    hM hi hv ((arc_bound P).trans he) hJ hX hcost
  refine ⟨A, Y, L, v, h, hL, hv', ?_, ?_⟩
  · intro c
    rw [hs c.1]
    exact Batch.widen_controls (hw c) hnum.col_max hnum.int_max
  · intro c d x g e hdc ht'
    refine le_trans (tally_mono ?_) ((hm c d x g e hdc).trans ?_)
    · exact fun _ h' => ⟨⟨ht', h'.1⟩, h'.2⟩
    · have hh' := hnum.int_max
      omega

end Sampling.Triples

end

end FE207

namespace FE207

open scoped Classical

noncomputable section

namespace Construction

open Sampling Sampling.Triples

theorem compatible_rates :
    ∃ (r : Rates) (b : ℕ), Base.SeedRoom r ∧ RateRoom r b ∧ 262144 * r.seed ≤ b :=
  fixed_rates (fun seed _ => 262144 * seed)

/-- The field interval pays for all tests at the final height. -/
theorem final_selections {I V W : Type} [Fintype I] [Fintype V]
    {r : Rates} {b q l : ℕ} (hr : RateRoom r b) (hb : 262144 * r.seed ≤ b)
    (hk : Fintype.card I = q / 2 * q) (hl : 1 ≤ l)
    (hlo : (r.K ^ (l + 2)) ^ 120 ≤ q) (hhi : q ≤ (r.K ^ (l + 2)) ^ 240)
    (P : Piece I V W) (o : I) (ht : P.Stage q (scale r (r.K ^ (l + 2)) l) l)
    (hp : P.Supplied r l o) (N : Names I (I ⊕ Unit)) (T : Tests I (I ⊕ Unit) V) :
    ∃ A Y L v, Selected N P o r b q (scale r (r.K ^ (l + 2)) l) l T A Y L v := by
  let a := scale r (r.K ^ (l + 2)) l
  obtain ⟨ha, haq⟩ := scale_interval r (le_refl l) hlo
  change r.K ≤ a at ha
  have hlarge := r.large
  have hqa : a ≤ q := (le_power_of_positive (by omega : 1 ≤ a)
    (by omega : 1 ≤ 4)).trans haq
  have hq : 4 ≤ q := by omega
  have hsq : q * q ≤ 3 * Fintype.card I := by
    rw [hk, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hu : Fintype.card I ≤ q * q := by rw [hk]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨hM, hi, hv, he, hj, hx⟩ := envelope_sizes hq (le_refl l) hu ht.order
  have hj' : Fintype.card (I ⊕ Unit) * 2 ≤ envelope q l := by
    simpa [Fintype.card_sum] using hj
  exact select_all N P o T hr hb (numeric hr ha haq hsq) ha hqa (by omega) ht hp
    hM hi hv he hj' hx (envelope_tail r hhi)

end Construction

end

end FE207


namespace FE207

open scoped Classical

noncomputable section

namespace Sampling.Triples

variable {I J V W : Type} [Fintype I] [Fintype J] [Fintype V]

/-- Use the same assignment of labels to regions in the triple
    experiment and in the graph. -/
def fromIndex (F : RegionIndex J I) : Names I J where
  atLabel := F.other
  distinct := by
    intro i g j he
    have h := congrArg (F.pos i) he
    simpa only [F.pos_other] using h
  outside := F.other_ne

def copyRows (v : J × Bool → Deck I) (i : J) (c : Bool) : Deck I := v (i, c)

theorem return_region (F : RegionIndex J I) {i j : J} (h : i ≠ j) :
    F.other i (F.pos i j) = j := by
  apply F.other_pos
  exact h

theorem different_positions (F : RegionIndex J I) {i l j : J}
    (hil : i ≠ l) (hij : i ≠ j) (hlj : l ≠ j) :
    F.pos i l ≠ F.pos i j := by
  intro he
  exact hlj ((return_region F hil).symm.trans
    ((congrArg (F.other i) he).trans (return_region F hij)))

/-- Pull a row in region k back to the labels used in region i.
    Region k itself is excluded because it has no label in k. -/
def rowMask (F : RegionIndex J I) (i k : J) (H : I → Prop) (j : I) : Prop :=
  k ≠ F.other i j ∧ H (F.pos k (F.other i j))

theorem rowMask_count (F : RegionIndex J I) (i k : J) (H : I → Prop) :
    tally (rowMask F i k H) ≤ tally H := by
  let f := fun l => F.pos i (F.other k l)
  have hs : counted (rowMask F i k H) ⊆ (counted H).image f := by
    intro j hj
    obtain ⟨hne, hh⟩ := (mem_counted (P := rowMask F i k H)).mp hj
    refine Finset.mem_image.mpr ⟨F.pos k (F.other i j), mem_counted.mpr hh, ?_⟩
    unfold f
    rw [return_region F hne, F.pos_other]
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem rowMask_transfer (F : RegionIndex J I) (i k : J) (T H : I → Prop) :
    tally (fun j => (i ≠ j ∧ T (F.pos i j)) ∧ (k ≠ j ∧ H (F.pos k j))) ≤
      tally (fun j => rowMask F i k H j ∧ T j) := by
  let D := fun j => (i ≠ j ∧ T (F.pos i j)) ∧ (k ≠ j ∧ H (F.pos k j))
  let B := fun j => rowMask F i k H j ∧ T j
  have hs : counted D ⊆ (counted B).image (F.other i) := by
    intro j hj
    obtain ⟨⟨hij, ht⟩, hh⟩ := (mem_counted (P := D)).mp hj
    refine Finset.mem_image.mpr ⟨F.pos i j, mem_counted.mpr ?_, return_region F hij⟩
    refine ⟨?_, ht⟩
    unfold rowMask
    rw [return_region F hij]
    exact hh
  exact (Finset.card_le_card hs).trans Finset.card_image_le

/-- The mask depends only on the other copy. A local representative
    indexes every source, including sources with two representatives. -/
def testRows (F : RegionIndex J I) (P : Piece I V W) (n : ℕ) : Tests I J V :=
  fun c d x τ => rowMask F c.1 d.1
    ((P.build τ).Short (2 * radius n) ((Piece.actual (P.rows τ)).inc x.1 x.2))

/-- On a chosen array every row used by a comparison is below the
    cutoff used in the simultaneous sampling argument. -/
def MasksFit (F : RegionIndex J I) (P : Piece I V W) (n B : ℕ)
    (v : J × Bool → Deck I) : Prop :=
  ∀ c d x, tally (testRows F P n c d x (v d)) ≤ B

/-- The exclusion of short labels in the prescribed pool ensures
    that the flexible transition uses the full scalar distance. -/
theorem full_of_strong (P : Piece I V W) {o g j : I} {σ : Deck I} {n : ℕ}
    (hpin : σ g g = o) (hne : g ≠ j)
    (h : Strong (P.Flex (radius n) o) (Aligned.shortMask P o n) σ g j) :
    Piece.FullFlexible (P.rows σ) (radius n) g j := by
  refine ⟨?_, ?_⟩
  · change (P.placed (σ g)).Flex (radius n) g j
    rw [P.placed_flex, hpin]
    exact h.1
  · intro m p
    by_contra hn
    have hs : (P.placed (σ g)).Short (radius n) ((P.placed (σ g)).port g false) j := by
      unfold Piece.Short
      rw [(P.placed (σ g)).at_port]
      exact ⟨m, lt_of_not_ge hn, p⟩
    rw [P.placed_short] at hs
    change P.Short (radius n) (P.turn (σ g) (P.port g false)) (σ g j) at hs
    rw [P.turn_port, hpin] at hs
    exact h.2 ⟨fun he => hne ((σ g).injective (hpin.trans he)), hs⟩

theorem one_of_strong (P : Piece I V W) {o g j : I} {σ : Deck I} {n : ℕ}
    (hpin : ∀ i, σ i i = o) (hne : g ≠ j)
    (h : Strong (P.Flex (radius n) o) (Aligned.shortMask P o n) σ g j ∨
      Strong (P.Flex (radius n) o) (Aligned.shortMask P o n) σ j g) :
    Piece.OneFlexible (P.rows σ) (radius n) g j := by
  rcases h with hg | hj
  · exact Or.inl (full_of_strong P (hpin g) hne hg).1
  · exact Or.inr (full_of_strong P (hpin j) (Ne.symm hne) hj).1

theorem double_of_pair (P : Piece I V W) {o g j : I} {σ : Deck I} {n : ℕ}
    (hpin : ∀ i, σ i i = o)
    (h : Middle.clearPair o (P.Clean (radius n) Bool.not) σ g j) :
    Piece.DoubleClean (P.rows σ) (radius n) g j := by
  refine ⟨h.1, ?_, ?_⟩
  · change (P.placed (σ g)).Clean (radius n) Bool.not g j
    rw [P.placed_clean, hpin g]
    exact h.2.1
  · change (P.placed (σ j)).Clean (radius n) Bool.not j g
    rw [P.placed_clean, hpin j]
    exact h.2.2

namespace Selected

variable {F : RegionIndex J I} {P : Piece I V W} {o : I} {r : Rates}
variable {b q a n : ℕ} {A : J → Batch I} {Y : J → I → I → Prop}
variable {L : Aligned.Arc P → I → Prop} {v : J × Bool → Deck I}
variable (h : Selected (fromIndex F) P o r b q a n (testRows F P n) A Y L v)

include h

theorem position (i : J) (c : Bool) :
    P.PlacementTests (v (i, c)) (radius n) (r.c * (a * q)) (a ^ 3) :=
  (A i).placed_tests P (h.sample (i, c)) (h.controls (i, c))
    (h.schedule.aligned i).dir (Aligned.sends_short P (h.schedule.aligned i))

theorem pin_eq (i : J) (c : Bool) (g : I) : v (i, c) g g = o :=
  ((h.sample (i, c) g).2).trans (h.schedule.aligned i).pin

/-- A single draw for each unordered triple works for every choice
    of the two starting copies at a junction. -/
theorem triple_cover : F.TripleFlex P (copyRows v) (radius n) := by
  intro i l j c d hil hij hlj
  have hne := different_positions F hil hij hlj
  have h₁ : (fromIndex F).atLabel i (F.pos i l) = l := return_region F hil
  have h₂ : (fromIndex F).atLabel i (F.pos i j) = j := return_region F hij
  have hc := h.schedule.cover i (F.pos i l) (F.pos i j) (F.pos l i) (F.pos l j) hne
  rw [h₁, h₂] at hc
  rcases hc (return_region F (Ne.symm hil)) (return_region F hlj)
      (v (i, c)) (v (l, d)) (h.sample (i, c)) (h.sample (l, d)) with hi | hl
  · exact Or.inl (one_of_strong P (h.pin_eq i c) hne hi)
  · exact Or.inr (one_of_strong P (h.pin_eq l d)
      (different_positions F (Ne.symm hil) hlj hij) hl)

/-- The forcing segment is followed by a flexible segment. The
    other starting region has two clean segments. -/
theorem external (i : J) (c : Bool) (g : I) (d : Bool) (j : I) (hy : Y i g j) :
    F.ExternalTest P (copyRows v) (radius n) i c g d j := by
  have hgj := (h.schedule.out i g j hy).1
  have hgi : F.other i g ≠ i := Ne.symm ((fromIndex F).outside i g)
  have hn : F.other i g ≠ F.other i j := fun he => hgj ((fromIndex F).distinct i he)
  obtain ⟨hs, hc⟩ := h.schedule.outer i g j
    (F.pos (F.other i g) i) (F.pos (F.other i g) (F.other i j)) hy
    (return_region F hgi) (return_region F hn)
    (v (i, c)) (v (F.other i g, d)) (h.sample (i, c)) (h.sample (F.other i g, d))
  exact ⟨hgj, full_of_strong P (h.pin_eq i c j) (Ne.symm hgj) hs,
    double_of_pair P (h.pin_eq (F.other i g) d) hc⟩

set_option maxHeartbeats 800000 in
/-- Compare the edge list with a row in a distinct copy by
    choosing a local representative of the source there. -/
theorem other_intersections (hfit : MasksFit F P n (r.K * a * q) v)
    (i : J) (c : Bool) (g : I) (e : Aligned.Arc P) :
    (F.grid P (copyRows v)).OtherIntersections (2 * radius n) (a ^ 3) i c
      (fun j => L e (v (i, c) g j)) := by
  intro k d x hdiff
  have hne : (k, d) ≠ (i, c) := by
    intro he
    rcases hdiff with hk | hd
    · exact hk (congrArg Prod.fst he)
    · exact hd (congrArg Prod.snd he)
  let G := Piece.actual (P.rows (v (k, d)))
  obtain ⟨⟨l, y⟩, hx⟩ := G.cover x
  change G.inc l y = x at hx
  subst x
  let H := (P.build (v (k, d))).Short (2 * radius n) (G.inc l y)
  exact (rowMask_transfer F i k (fun j => L e (v (i, c) g j)) H).trans
    (h.cross (i, c) (k, d) (l, y) g e hne (hfit (i, c) (k, d) (l, y)))

set_option maxHeartbeats 1000000 in
/-- Each oriented edge uses one unpruned list for the overlap bounds
    and both kinds of retention test. -/
theorem closing_tests (hfit : MasksFit F P n (r.K * a * q) v) :
    F.ClosingTests P (copyRows v) r q a n := by
  refine ⟨h.position, h.triple_cover, ?_⟩
  intro i c g x y he
  let σ := v (i, c)
  let e : Aligned.Arc P := ⟨(P.turn (σ g) x, P.turn (σ g) y), he⟩
  have hs := h.sample (i, c)
  have hc := h.controls (i, c)
  refine ⟨fun j => L e (σ g j), ?_, ?_, ?_, ?_, ?_⟩
  · exact P.placed_good_list (σ g) (x := x) (y := y) (h.lists e)
  · exact (A i).placed_sparse P hs hc g e
  · exact h.other_intersections hfit i c g e
  · intro _
    exact quota_of_lt (r := r) (q := q) (a := a)
      ((A i).placed_pass P hs hc (Aligned.directions P (h.schedule.aligned i)) g x e)
  · intro d _
    apply quota_of_lt (r := r) (q := q) (a := a)
    refine lt_of_lt_of_le (hc.extra g e) (tally_mono ?_)
    rintro j ⟨hy, hl⟩
    exact ⟨hl, h.external i c g d j hy⟩

end Selected

end Sampling.Triples

namespace Construction

open Sampling Sampling.Triples

set_option maxHeartbeats 800000 in
/-- Close the last doubling at the same scale as the intermediate
    steps. The chosen permutations are fixed for all deviations. -/
theorem close_of_rates {I : Type} [Fintype I] {r : Rates} {b l q : ℕ}
    (hr : RateRoom r b) (hb : 262144 * r.seed ≤ b)
    (hk : Fintype.card I = q / 2 * q) (hl : 1 ≤ l)
    (hlo : (r.K ^ (l + 2)) ^ 120 ≤ q) (hhi : q ≤ (r.K ^ (l + 2)) ^ 240) :
    CanClose I r q (r.K ^ (l + 2)) l := by
  intro V W inst P o ht hp
  let F := RegionIndex.addOne o
  obtain ⟨A, Y, L, v, h⟩ := final_selections hr hb hk hl hlo hhi P o ht hp
    (fromIndex F) (testRows F P l)
  have hlarge := r.large
  have hK : 1 ≤ r.K := by omega
  have hX : r.K ≤ r.K ^ (l + 2) := le_power_of_positive hK (by omega)
  have hq : 4 ≤ q := by
    have hXq := (le_power_of_positive (hK.trans hX) (by omega : 1 ≤ 120)).trans hlo
    omega
  have hsq : q * q ≤ 3 * Fintype.card I := by
    rw [hk, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hroom := room_of_interval r hX hlo hsq
  have hw := all_windows r l (le_refl l)
  refine ⟨copyRows v, h.closing_tests ?_⟩
  intro c d x
  letI : Fintype P.Joined := (Piece.actual (fun _ : I => P)).nodeFintype
  have hu := (P.uniform_build hroom hw ht (v d) (h.position d.1 d.2)).2.1
  let z := (Piece.actual (P.rows (v d))).inc x.1 x.2
  exact (rowMask_count F c.1 d.1 ((P.build (v d)).Short (2 * radius l) z)).trans
    (hu.shortRow z)

end Construction

/-- A shortest walk has suffixes realizing all smaller distances
    to the same target. This gives a bound uniform in the graph. -/
theorem hops_le_card_via_suffix {V : Type*} [Fintype V] {R : V → V → Prop}
    {x y : V} (h : Reach R x y) : hops R x y ≤ Fintype.card V := by
  have lengths {v w : V} {m : ℕ} (p : Walk R v w m) :
      m ≤ hops R v w → ∀ l, l ≤ m → ∃ u, hops R u w = l := by
    induction p with
    | nil v =>
      intro _ l hl
      have hz := hops_le (Walk.nil (R := R) v)
      exact ⟨v, by omega⟩
    | @cons v u w n e p ih =>
      intro hmin l hl
      by_cases hln : l ≤ n
      · have hu : Reach R u w := ⟨n, p⟩
        have hh := hops_le (Walk.cons e (walk_hops hu))
        exact ih (by omega) l hln
      · have hv := hops_le (Walk.cons e p)
        exact ⟨v, by omega⟩
  have hs : Finset.range (hops R x y) ⊆ Finset.univ.image (fun u => hops R u y) := by
    intro l hl
    obtain ⟨u, hu⟩ := lengths (walk_hops h) le_rfl l (Finset.mem_range.mp hl).le
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩
  have hh := (Finset.card_le_card hs).trans Finset.card_image_le
  rwa [Finset.card_range, Finset.card_univ] at hh

end

end FE207

open scoped Classical in
/-- There is no universal positive prefactor and positive real
    exponent bounding all sum basic equilibrium diameters. -/
theorem resolution : ¬FE207.PolylogDiameter := by
  obtain ⟨r, b, hs, hr, hb⟩ := FE207.Construction.compatible_rates
  apply FE207.Construction.refute_of_closing hs hr 1
  intro l F inst fin S _ hl hlo hhi hp
  exact FE207.Construction.close_of_rates hr hb
    (by rw [FE207.Base.label_card, hp]) hl hlo hhi

open FE207 in
/-- Even if a threshold N is allowed in the proposed asymptotic
    bound, a counterexample exists at or above N. -/
theorem arbitrarily_large_counterexamples (A C : ℝ) (hA : 0 < A) (hC : 0 < C) (N : ℕ) :
    ∃ (V : Type) (f : Fintype V) (G : FE207.SimpleGraph V) (x y : V),
      2 ≤ @Fintype.card V f ∧ N ≤ @Fintype.card V f ∧ @Equilibrium V f G ∧
      A * (Real.log ((@Fintype.card V f : ℕ) : ℝ)) ^ C < (hops G.Adj x y : ℝ) := by
  by_contra hnone
  apply resolution
  let d := (Real.log (2 : ℝ)) ^ C
  have hd : 0 < d := Real.rpow_pos_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) C
  let B := max A ((N : ℝ) / d)
  have hB : A ≤ B := le_max_left _ _
  refine ⟨B, C, hA.trans_le hB, hC, ?_⟩
  intro V f G hn he x y
  have h₂ : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact le_trans (le_of_eq (show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num))
      (Nat.cast_le.mpr hn)
  have hg : d ≤ (Real.log (Fintype.card V : ℝ)) ^ C :=
    Real.rpow_le_rpow (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
      (Real.log_le_log (by norm_num : (0 : ℝ) < 2) h₂) hC.le
  by_cases hN : N ≤ Fintype.card V
  · have hu : (hops G.Adj x y : ℝ) ≤ A * (Real.log (Fintype.card V : ℝ)) ^ C :=
      le_of_not_gt (fun ht => hnone ⟨V, f, G, x, y, hn, hN, he, ht⟩)
    exact hu.trans (mul_le_mul_of_nonneg_right hB (hd.le.trans hg))
  · calc
      _ ≤ (N : ℝ) := Nat.cast_le.mpr
        ((hops_le_card_via_suffix (he.1 x y)).trans (lt_of_not_ge hN).le)
      _ ≤ B * d := (div_le_iff₀ hd).mp (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (hA.trans_le hB).le

#print axioms resolution
