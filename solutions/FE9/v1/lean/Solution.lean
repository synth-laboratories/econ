
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology
open scoped Classical

noncomputable section

namespace NetworkLearning

/-- A countably infinite connected undirected simple graph with finite degrees. -/
structure Network (V : Type*) where
  countablyInfinite : Nonempty (V ≃ ℕ)
  neighbors : V → Finset V
  symmetric : ∀ x y : V, y ∈ neighbors x → x ∈ neighbors y
  loopless : ∀ x : V, x ∉ neighbors x
  connected : ∀ x y : V,
    Relation.ReflTransGen (fun u v : V => v ∈ neighbors u) x y

variable {V : Type*}

/-- The probability of precisely the subset S of a finite set A being selected,
when the individual inclusion probability is b. Used on subsets of A. -/
def atom (b : ℝ) (A S : Finset V) : ℝ :=
  b ^ S.card * (1 - b) ^ (A.card - S.card)

/-- Finite product probability of a predicate on the selected subset. -/
def mass (b : ℝ) (A : Finset V) (P : Finset V → Prop) : ℝ :=
  ∑ S ∈ A.powerset, if P S then atom b A S else 0

/-- Equal prior odds. The selected vertices are the L-signals, with inclusion
probabilities 1-p under H and p under L. -/
def posterior (p : ℝ) (A S : Finset V) : ℝ :=
  atom (1 - p) A S / (atom (1 - p) A S + atom p A S)

theorem atom_nonneg {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (A S : Finset V) : 0 ≤ atom b A S := by
  unfold atom
  exact mul_nonneg (pow_nonneg hb _) (pow_nonneg (sub_nonneg.mpr hb') _)

theorem posterior_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A S : Finset V) : 0 ≤ posterior p A S := by
  have hh := atom_nonneg (sub_nonneg.mpr hp') (sub_le_self 1 hp) A S
  have hl := atom_nonneg hp hp' A S
  exact div_nonneg hh (add_nonneg hh hl)

theorem mass_mono {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (A : Finset V) {P Q : Finset V → Prop}
    (h : ∀ S ∈ A.powerset, P S → Q S) : mass b A P ≤ mass b A Q := by
  unfold mass
  apply Finset.sum_le_sum
  intro S hS
  by_cases hP : P S
  · simp [hP, h S hS hP]
  · by_cases hQ : Q S
    · rw [ite_eq_right hP, ite_eq_left hQ]
      exact atom_nonneg hb hb' A S
    · simp [hP, hQ]

theorem mass_zero_of_empty (A : Finset V) (P : Finset V → Prop)
    (h : P ∅) : mass 0 A P = 1 := by
  unfold mass
  rw [Finset.sum_eq_single (∅ : Finset V)]
  · simp [h, atom]
  · intro S _ hS
    have hn : S.card ≠ 0 := by
      intro he
      exact hS (Finset.card_eq_zero.mp he)
    simp [atom, zero_pow hn]
  · simp

theorem posterior_perfect {A : Finset V} (hA : A.Nonempty) :
    posterior 1 A ∅ = 1 := by
  have hn : A.card ≠ 0 := (Finset.card_pos.mpr hA).ne'
  simp [posterior, atom, zero_pow hn]

/-- A decreasing sequence of predicates stabilizes on any given finite domain.
No global bound on stabilization times is required. -/
theorem finite_cut {α : Type*} (A : Finset α) (D : ℕ → α → Prop)
    (hd : ∀ m n : ℕ, m ≤ n → ∀ a, D n a → D m a) :
    ∃ k : ℕ, ∀ a ∈ A, D k a → ∀ n, D n a := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a A ha ih =>
    obtain ⟨k, hk⟩ := ih
    have hex : ∃ l : ℕ, D l a → ∀ n, D n a := by
      by_cases hall : ∀ n, D n a
      · exact ⟨0, fun _ => hall⟩
      · obtain ⟨l, hl⟩ := not_forall.mp hall
        exact ⟨l, fun h => False.elim (hl h)⟩
    obtain ⟨l, hl⟩ := hex
    refine ⟨max k l, ?_⟩
    intro b hb h
    rcases Finset.mem_insert.mp hb with he | hm
    · subst b
      exact hl (hd l (max k l) (le_max_right k l) a h)
    · exact hk b hm (hd k (max k l) (le_max_left k l) b h)

/-- Events are predicates of the labeled finite set of observed L-signals.
Only subsets of the observer's ball enter their probabilities. -/
abbrev Family (V : Type*) := V → Finset V → Prop

namespace Network

/-- Closed balls for the shortest-path metric, by the number of edges allowed. -/
def ball (G : Network V) : ℕ → V → Finset V
  | 0 => fun x => {x}
  | r + 1 => fun x => G.ball r x ∪ (G.neighbors x).biUnion (G.ball r)

def shell (G : Network V) (r : ℕ) (x : V) : Finset V :=
  G.ball (r + 1) x \ G.ball r x

theorem self_mem_ball (G : Network V) (r : ℕ) (x : V) :
    x ∈ G.ball r x := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    rw [ball]
    exact Finset.mem_union.mpr (Or.inl ih)

theorem neighbor_ball_subset (G : Network V) (r : ℕ) {x y : V}
    (hy : y ∈ G.neighbors x) : G.ball r y ⊆ G.ball (r + 1) x := by
  intro z hz
  rw [ball]
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩))

/-- The observation associated with a global configuration of L-signals. -/
def observe (G : Network V) (r : ℕ) (x : V) (L : Set V) : Finset V :=
  (G.ball r x).filter (fun z => z ∈ L)

/-- A single assignment on the additional sphere supplies every neighbor's
observation, preserving all overlaps between observations. -/
theorem neighbor_observation (G : Network V) (r : ℕ) {x y : V}
    (hy : y ∈ G.neighbors x) (L : Set V) :
    (G.observe r x L ∪ (G.shell r x).filter (fun z => z ∈ L)) ∩ G.ball r y =
      G.observe r y L := by
  apply Finset.ext
  intro z
  simp only [observe, shell, Finset.mem_inter, Finset.mem_union,
    Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨h, hz⟩
    rcases h with h | h
    · exact ⟨hz, h.2⟩
    · exact ⟨hz, h.2⟩
  · rintro ⟨hz, hl⟩
    refine ⟨?_, hz⟩
    by_cases hx : z ∈ G.ball r x
    · exact Or.inl ⟨hx, hl⟩
    · exact Or.inr ⟨⟨G.neighbor_ball_subset r hy hz, hx⟩, hl⟩

/-- The joint event for all immediate neighbors, evaluated on one common R. -/
def allNeighbors (G : Network V) (r : ℕ) (F : Family V) (x : V)
    (S R : Finset V) : Prop :=
  ∀ y ∈ G.neighbors x, F y ((S ∪ R) ∩ G.ball r y)

/-- Given H and the observation S, signals on the disjoint shell independently
select L with probability 1-p. The threshold is on the joint event with H. -/
def step (G : Network V) (p q : ℝ) (r : ℕ) (F : Family V) : Family V :=
  fun x S => q ≤ posterior p (G.ball r x) S *
    mass (1 - p) (G.shell r x) (G.allNeighbors r F x S)

def stage (G : Network V) (p q : ℝ) (r : ℕ) : ℕ → Family V
  | 0 => fun _ _ => True
  | n + 1 => G.step p q r (G.stage p q r n)

def common (G : Network V) (p q : ℝ) (r : ℕ) : Family V :=
  fun x S => ∀ n : ℕ, G.stage p q r n x S

/-- Network common learning, with a fixed precision and pointwise convergence
at each vertex for every fixed threshold. -/
def learns (G : Network V) (p : ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∀ x : V,
    Tendsto (fun r : ℕ => mass (1 - p) (G.ball r x) (G.common p q r x))
      atTop (𝓝 1)

theorem step_mono (G : Network V) {p q t : ℝ} {r : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hqt : q ≤ t)
    {F J : Family V} (hj : ∀ x S, J x S → F x S) :
    ∀ x S, G.step p t r J x S → G.step p q r F x S := by
  intro x S h
  unfold step at h ⊢
  refine (hqt.trans h).trans (mul_le_mul_of_nonneg_left ?_ (posterior_nonneg hp hp' _ _))
  apply mass_mono (sub_nonneg.mpr hp') (sub_le_self 1 hp)
  intro R _ hR y hy
  exact hj y _ (hR y hy)

theorem stage_down (G : Network V) {p q : ℝ} {r : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    ∀ x S, G.stage p q r (n + 1) x S → G.stage p q r n x S := by
  induction n with
  | zero => exact fun _ _ _ => True.intro
  | succ n ih =>
    exact G.step_mono (r := r) hp hp' (le_refl q) ih

theorem stage_antitone (G : Network V) {p q : ℝ} {r : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    ∀ x S, G.stage p q r n x S → G.stage p q r m x S := by
  induction hmn with
  | refl => exact fun _ _ h => h
  | step _ ih =>
    intro x S hs
    exact ih x S (G.stage_down hp hp' _ x S hs)

theorem stage_threshold (G : Network V) {p q t : ℝ} {r : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hqt : q ≤ t) (n : ℕ) :
    ∀ x S, G.stage p t r n x S → G.stage p q r n x S := by
  induction n with
  | zero => exact fun _ _ _ => True.intro
  | succ n ih => exact G.step_mono (r := r) hp hp' hqt ih

theorem common_threshold (G : Network V) {p q t : ℝ} {r : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hqt : q ≤ t) (x : V) (S : Finset V) :
    G.common p t r x S → G.common p q r x S := by
  intro h n
  exact G.stage_threshold hp hp' hqt n x S (h n)

/-- At a fixed observer and radius there is a common finite depth that decides
all feasible observations. -/
theorem common_at_finite_stage (G : Network V) {p q : ℝ} {r : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (x : V) :
    ∃ n : ℕ, ∀ S ∈ (G.ball r x).powerset,
      G.common p q r x S ↔ G.stage p q r n x S := by
  obtain ⟨n, hn⟩ := finite_cut (G.ball r x).powerset
    (fun k S => G.stage p q r k x S)
    (fun _ _ h S => G.stage_antitone hp hp' h x S)
  exact ⟨n, fun S hS => ⟨fun h => h n, hn S hS⟩⟩

/-- The intersection over depths is a fixed point of the joint probability
operator, even though stabilization depths need not be uniform in the graph. -/
theorem common_fixed (G : Network V) {p q : ℝ} {r : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (x : V) (S : Finset V) :
    G.common p q r x S ↔ G.step p q r (G.common p q r) x S := by
  constructor
  · intro hc
    let D : ℕ → Finset V → Prop := fun n =>
      G.allNeighbors r (G.stage p q r n) x S
    have hd : ∀ m n : ℕ, m ≤ n → ∀ R, D n R → D m R := by
      intro m n hmn R hR y hy
      exact G.stage_antitone hp hp' hmn y _ (hR y hy)
    obtain ⟨n, hn⟩ := finite_cut (G.shell r x).powerset D hd
    have h : G.step p q r (G.stage p q r n) x S := hc (n + 1)
    unfold step at h ⊢
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (posterior_nonneg hp hp' _ _))
    apply mass_mono (sub_nonneg.mpr hp') (sub_le_self 1 hp)
    intro R hR hs y hy k
    exact hn R hR hs k y hy
  · intro h n
    cases n with
    | zero => exact True.intro
    | succ n =>
      have hsub : ∀ y T, G.common p q r y T → G.stage p q r n y T :=
        fun _ _ hc => hc n
      exact G.step_mono (r := r) hp hp' (le_refl q) hsub x S h

/-- Every family contained in its image is contained in the intersection.
Together with common_fixed this proves greatestness. -/
theorem postfixed_le_common (G : Network V) {p q : ℝ} {r : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (F : Family V)
    (hf : ∀ x S, F x S → G.step p q r F x S) :
    ∀ x S, F x S → G.common p q r x S := by
  intro x S h n
  induction n generalizing x S with
  | zero => exact True.intro
  | succ n ih =>
    exact G.step_mono (r := r) hp hp' (le_refl q) ih x S (hf x S h)

/-- At perfect precision, only the all-H observation matters conditional on H. -/
theorem perfect_stage (G : Network V) {q : ℝ} (hq : q < 1) (r n : ℕ) :
    ∀ x : V, G.stage 1 q r n x ∅ := by
  induction n with
  | zero => exact fun _ => True.intro
  | succ n ih =>
    intro x
    have he : G.allNeighbors r (G.stage 1 q r n) x ∅ ∅ := by
      intro y _
      simpa using ih y
    have hb : (G.ball r x).Nonempty := ⟨x, G.self_mem_ball r x⟩
    change G.step 1 q r (G.stage 1 q r n) x ∅
    unfold step
    rw [posterior_perfect hb, sub_self, mass_zero_of_empty (G.shell r x) _ he, one_mul]
    exact hq.le

theorem learns_perfect (G : Network V) : G.learns 1 := by
  intro q _ hq x
  have h : (fun r : ℕ => mass (1 - (1 : ℝ)) (G.ball r x) (G.common 1 q r x)) =
      (fun _ : ℕ => (1 : ℝ)) := by
    funext r
    rw [sub_self]
    apply mass_zero_of_empty
    intro n
    exact G.perfect_stage hq r n x
  rw [h]
  exact tendsto_const_nhds

end Network



/-! ## Finite product laws and marginalization -/

theorem mass_nonneg {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (A : Finset V) (P : Finset V → Prop) : 0 ≤ mass b A P := by
  unfold mass
  apply Finset.sum_nonneg
  intro S _
  split
  · exact atom_nonneg hb hb' A S
  · exact le_refl 0

theorem posterior_le_one {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A S : Finset V) : posterior p A S ≤ 1 := by
  have hh := atom_nonneg (sub_nonneg.mpr hp') (sub_le_self 1 hp) A S
  have hl := atom_nonneg hp hp' A S
  unfold posterior
  by_cases h : atom (1 - p) A S + atom p A S = 0
  · simp [h]
  · have hpos := lt_of_le_of_ne (add_nonneg hh hl) (Ne.symm h)
    exact (div_le_one hpos).mpr (le_add_of_nonneg_right hl)

theorem recover_left {A B S R : Finset V} (hd : Disjoint A B)
    (hs : S ⊆ A) (hr : R ⊆ B) : (S ∪ R) ∩ A = S := by
  ext z
  rw [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hz | hz, ha⟩
    · exact hz
    · exact False.elim (Finset.disjoint_left.mp hd ha (hr hz))
  · intro hz
    exact ⟨Or.inl hz, hs hz⟩

theorem atom_union (b : ℝ) {A B S R : Finset V} (hd : Disjoint A B)
    (hs : S ⊆ A) (hr : R ⊆ B) :
    atom b (A ∪ B) (S ∪ R) = atom b A S * atom b B R := by
  have hd' : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp hd (hs hz) (hr hz')
  have hsc := Finset.card_le_card hs
  have hrc := Finset.card_le_card hr
  have he : A.card + B.card - (S.card + R.card) =
      A.card - S.card + (B.card - R.card) := by omega
  unfold atom
  rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hd',
    he, pow_add, pow_add]
  ring

/-- Independence on disjoint finite sets, with the full assignment recovered
from its two restrictions. -/
theorem mass_disjoint_union (b : ℝ) {A B : Finset V} (hd : Disjoint A B)
    (P : Finset V → Prop) :
    mass b (A ∪ B) P = ∑ S ∈ A.powerset,
      atom b A S * mass b B (fun R => P (S ∪ R)) := by
  have hinv : ∀ w ∈ A.powerset ×ˢ B.powerset,
      ((w.1 ∪ w.2) ∩ A, (w.1 ∪ w.2) ∩ B) = w := by
    rintro ⟨S, R⟩ hw
    obtain ⟨hs, hr⟩ := Finset.mem_product.mp hw
    have hs' := Finset.mem_powerset.mp hs
    have hr' := Finset.mem_powerset.mp hr
    refine Prod.ext (recover_left hd hs' hr') ?_
    change (S ∪ R) ∩ B = R
    rw [Finset.union_comm]
    exact recover_left hd.symm hr' hs'
  calc
    mass b (A ∪ B) P = ∑ w ∈ A.powerset ×ˢ B.powerset,
        atom b A w.1 * (if P (w.1 ∪ w.2) then atom b B w.2 else 0) := by
      symm
      unfold mass
      refine Finset.sum_bij (fun w _ => w.1 ∪ w.2) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨hs, hr⟩ := Finset.mem_product.mp hw
        apply Finset.mem_powerset.mpr
        intro z hz
        rcases Finset.mem_union.mp hz with hz | hz
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_powerset.mp hs hz))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_powerset.mp hr hz))
      · intro w hw u hu he
        change w.1 ∪ w.2 = u.1 ∪ u.2 at he
        rw [← hinv w hw, ← hinv u hu, he]
      · intro T hT
        refine ⟨(T ∩ A, T ∩ B), Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr (fun _ hz => (Finset.mem_inter.mp hz).2),
           Finset.mem_powerset.mpr (fun _ hz => (Finset.mem_inter.mp hz).2)⟩, ?_⟩
        change (T ∩ A) ∪ (T ∩ B) = T
        ext z
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        · intro hz
          rcases Finset.mem_union.mp (Finset.mem_powerset.mp hT hz) with ha | hb
          · exact Or.inl ⟨hz, ha⟩
          · exact Or.inr ⟨hz, hb⟩
      · intro w hw
        obtain ⟨hs, hr⟩ := Finset.mem_product.mp hw
        have he := atom_union b hd (Finset.mem_powerset.mp hs)
          (Finset.mem_powerset.mp hr)
        by_cases h : P (w.1 ∪ w.2) <;> simp [h, he]
    _ = _ := by
      rw [Finset.sum_product]
      simp only [mass, Finset.mul_sum]

theorem mass_total (b : ℝ) (A : Finset V) : mass b A (fun _ => True) = 1 := by
  induction A using Finset.induction_on with
  | empty => simp [mass, atom]
  | @insert x A hx ih =>
    have hd : Disjoint ({x} : Finset V) A := by simp [hx]
    have hpow : ({x} : Finset V).powerset = {∅, {x}} := by
      ext S
      rw [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hs
        by_cases h : x ∈ S
        · exact Or.inr (Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr h))
        · left
          apply Finset.eq_empty_of_forall_notMem
          intro z hz
          have he : z = x := Finset.mem_singleton.mp (hs hz)
          exact h (he ▸ hz)
      · rintro (rfl | rfl) <;> simp
    rw [show insert x A = ({x} : Finset V) ∪ A by simp,
      mass_disjoint_union b hd, hpow]
    simp [ih, atom]

theorem mass_le_one {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (A : Finset V) (P : Finset V → Prop) : mass b A P ≤ 1 := by
  exact (mass_mono hb hb' A (P := P) (Q := fun _ => True)
    (fun _ _ _ => True.intro)).trans (mass_total b A).le

theorem mass_compl (b : ℝ) (A : Finset V) (P : Finset V → Prop) :
    mass b A (fun S => ¬ P S) = 1 - mass b A P := by
  have he : mass b A P + mass b A (fun S => ¬ P S) = mass b A (fun _ => True) := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : P S <;> simp [h]
  rw [mass_total] at he
  linarith only [he]

/-- Forgetting coordinates outside A preserves the product law on A. -/
theorem mass_restrict (b : ℝ) {A B : Finset V} (h : A ⊆ B)
    (P : Finset V → Prop) :
    mass b B (fun T => P (T ∩ A)) = mass b A P := by
  have hd : Disjoint A (B \ A) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (Finset.mem_sdiff.mp hz').2 hz
  have he : A ∪ (B \ A) = B := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases ha : z ∈ A
    · simp [ha, h ha]
    · simp [ha]
  rw [← he, mass_disjoint_union b hd]
  conv_rhs => unfold mass
  apply Finset.sum_congr rfl
  intro S hs
  have hc : mass b (B \ A) (fun R => P ((S ∪ R) ∩ A)) =
      mass b (B \ A) (fun _ => P S) := by
    unfold mass
    apply Finset.sum_congr rfl
    intro R hr
    simp only [recover_left hd (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp hr)]
  rw [hc]
  by_cases hp : P S
  · simp [hp, mass_total]
  · simp [hp, mass]

theorem mass_marginal (b : ℝ) {A B C : Finset V} (hd : Disjoint A B)
    (hc : C ⊆ A ∪ B) (P : Finset V → Prop) :
    mass b C P = ∑ S ∈ A.powerset, atom b A S *
      mass b B (fun R => P ((S ∪ R) ∩ C)) := by
  exact (mass_restrict b hc P).symm.trans (mass_disjoint_union b hd _)

namespace Network

theorem ball_subset_next (G : Network V) (r : ℕ) (x : V) :
    G.ball r x ⊆ G.ball (r + 1) x := by
  intro z hz
  rw [ball]
  exact Finset.mem_union.mpr (Or.inl hz)

theorem ball_extend (G : Network V) (r : ℕ) {x y z : V}
    (hy : y ∈ G.ball r x) (hz : z ∈ G.neighbors y) :
    z ∈ G.ball (r + 1) x := by
  induction r generalizing x with
  | zero =>
    simp [ball] at hy
    subst y
    exact G.neighbor_ball_subset 0 hz (G.self_mem_ball 0 z)
  | succ r ih =>
    rw [ball] at hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact G.ball_subset_next (r + 1) x (ih hy)
    · obtain ⟨u, hu, hy⟩ := Finset.mem_biUnion.mp hy
      exact G.neighbor_ball_subset (r + 1) hu (ih hy)

theorem shell_nonempty (G : Network V) (r : ℕ) (x : V) :
    (G.shell r x).Nonempty := by
  by_contra h
  have hsub : G.ball (r + 1) x ⊆ G.ball r x := by
    intro z hz
    by_contra hn
    exact h ⟨z, Finset.mem_sdiff.mpr ⟨hz, hn⟩⟩
  have hall : ∀ y : V, y ∈ G.ball r x := by
    intro y
    have hpath := G.connected x y
    induction hpath with
    | refl => exact G.self_mem_ball r x
    | tail _ hz ih => exact hsub (G.ball_extend r ih hz)
  obtain ⟨e⟩ := G.countablyInfinite
  let m := (G.ball r x).sup (fun z => e z)
  have hle : e (e.symm (m + 1)) ≤ m :=
    Finset.le_sup (f := fun z => e z) (hall (e.symm (m + 1)))
  rw [Equiv.apply_symm_apply] at hle
  omega

theorem ball_shell_disjoint (G : Network V) (r : ℕ) (x : V) :
    Disjoint (G.ball r x) (G.shell r x) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  exact (Finset.mem_sdiff.mp hz').2 hz

theorem neighbor_ball_in_union (G : Network V) (r : ℕ) {x y : V}
    (hy : y ∈ G.neighbors x) : G.ball r y ⊆ G.ball r x ∪ G.shell r x := by
  intro z hz
  apply Finset.mem_union.mpr
  by_cases hx : z ∈ G.ball r x
  · exact Or.inl hx
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨G.neighbor_ball_subset r hy hz, hx⟩)

theorem common_bounds (G : Network V) {p q : ℝ} {r : ℕ} {x : V} {S : Finset V}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : G.common p q r x S) :
    q ≤ posterior p (G.ball r x) S ∧
    q ≤ mass (1 - p) (G.shell r x) (G.allNeighbors r (G.common p q r) x S) := by
  have h := (G.common_fixed hp hp' x S).mp hc
  unfold step at h
  have hb := sub_nonneg.mpr hp'
  have hb' := sub_le_self 1 hp
  exact ⟨h.trans (mul_le_of_le_one_right (posterior_nonneg hp hp' _ _)
      (mass_le_one hb hb' _ _)),
    h.trans (mul_le_of_le_one_left (mass_nonneg hb hb' _ _)
      (posterior_le_one hp hp' _ _))⟩

/-- A stronger success threshold at x gives a quantitative lower bound at y.
The expectation is taken under H and uses one common shell assignment. -/
theorem edge_bound (G : Network V) {p q t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hqt : q ≤ t) (r : ℕ) {x y : V} (hy : y ∈ G.neighbors x) :
    t * mass (1 - p) (G.ball r x) (G.common p t r x) ≤
      mass (1 - p) (G.ball r y) (G.common p q r y) := by
  have hb := sub_nonneg.mpr hp'
  have hb' := sub_le_self 1 hp
  rw [mass_marginal (1 - p) (G.ball_shell_disjoint r x)
    (G.neighbor_ball_in_union r hy) (G.common p q r y)]
  conv_lhs =>
    arg 2
    unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases hx : G.common p t r x S
  · rw [ite_eq_left hx, mul_comm t]
    apply mul_le_mul_of_nonneg_left _ (atom_nonneg hb hb' _ _)
    refine (G.common_bounds hp hp' hx).2.trans (mass_mono hb hb' _ ?_)
    intro R _ hR
    exact G.common_threshold hp hp' hqt y _ (hR y hy)
  · rw [ite_eq_right hx, mul_zero]
    exact mul_nonneg (atom_nonneg hb hb' _ _) (mass_nonneg hb hb' _ _)

def learnsAt (G : Network V) (p : ℝ) (x : V) : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 →
    Tendsto (fun r : ℕ => mass (1 - p) (G.ball r x) (G.common p q r x))
      atTop (𝓝 1)

theorem learnsAt_neighbor (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x y : V} (hy : y ∈ G.neighbors x) (hx : G.learnsAt p x) :
    G.learnsAt p y := by
  intro q hq hq'
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hq' ha)
    have hqt : q < t := lt_of_le_of_lt (le_max_left q a) ht
    have hat : a < t := lt_of_le_of_lt (le_max_right q a) ht
    have hlim : Tendsto (fun r : ℕ =>
        t * mass (1 - p) (G.ball r x) (G.common p t r x)) atTop (𝓝 t) := by
      simpa only [mul_one] using (hx t (hq.trans hqt) ht').const_mul t
    exact ((tendsto_order.mp hlim).1 a hat).mono fun r hr =>
      lt_of_lt_of_le hr (G.edge_bound hp hp' hqt.le r hy)
  · intro a ha
    exact Filter.Eventually.of_forall fun _ => lt_of_le_of_lt
      (mass_le_one (sub_nonneg.mpr hp') (sub_le_self 1 hp) _ _) ha

/-- Connectivity makes the choice of the tested origin immaterial. -/
theorem learns_iff_at (G : Network V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (o : V) : G.learns p ↔ G.learnsAt p o := by
  constructor
  · exact fun h q hq hq' => h q hq hq' o
  · intro ho q hq hq' x
    have hx : G.learnsAt p x := by
      have hpath := G.connected o x
      induction hpath with
      | refl => exact ho
      | tail _ hy ih => exact G.learnsAt_neighbor hp hp' hy ih
    exact hx q hq hq'

end Network

/-! ## The posterior and an integer demand cutoff -/

def odds (p : ℝ) : ℝ := p / (1 - p)

def cutoff (p : ℝ) (K : ℕ) : ℝ := odds p ^ K / (odds p ^ K + 1)

theorem odds_gt_one {p : ℝ} (hp : 1 / 2 < p) (hp' : p < 1) :
    1 < odds p := by
  unfold odds
  exact (lt_div_iff₀ (sub_pos.mpr hp')).mpr (by linarith)

theorem cutoff_lt_one {p : ℝ} (hp : 1 / 2 < p) (hp' : p < 1) (K : ℕ) :
    cutoff p K < 1 := by
  have h : 0 < odds p := zero_lt_one.trans (odds_gt_one hp hp')
  unfold cutoff
  apply (div_lt_iff₀ (add_pos (pow_pos h K) zero_lt_one)).mpr
  linarith

theorem eventually_cutoff {p t : ℝ} (hp : 1 / 2 < p) (hp' : p < 1) (ht : t < 1) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K → t ≤ cutoff p K := by
  have h := odds_gt_one hp hp'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (t / (1 - t)) h
  refine ⟨N, ?_⟩
  intro K hK
  have hle : t / (1 - t) ≤ odds p ^ K := hN.le.trans (pow_le_pow_right₀ h.le hK)
  have hh := (div_le_iff₀ (sub_pos.mpr ht)).mp hle
  unfold cutoff
  apply (le_div_iff₀ (add_pos (pow_pos (zero_lt_one.trans h) K) zero_lt_one)).mpr
  linarith only [hh]

/-- The posterior cutoff is exactly the integer excess-of-H cutoff. -/
theorem posterior_le_cutoff_iff {p : ℝ} (hp : 1 / 2 < p) (hp' : p < 1)
    {A S : Finset V} (hs : S ⊆ A) (K : ℕ) :
    posterior p A S ≤ cutoff p K ↔ A.card ≤ 2 * S.card + K := by
  have h := odds_gt_one hp hp'
  have h0 : 0 < odds p := zero_lt_one.trans h
  have hb : 0 < 1 - p := sub_pos.mpr hp'
  have hn := Finset.card_le_card hs
  have hpow : ∀ i j : ℕ, i + j = A.card →
      p ^ i * (1 - p) ^ j = (1 - p) ^ A.card * odds p ^ i := by
    intro i j hij
    have ho : (1 - p) * odds p = p := by
      unfold odds
      rw [mul_comm]
      exact div_mul_cancel₀ _ hb.ne'
    calc
      p ^ i * (1 - p) ^ j = ((1 - p) * odds p) ^ i * (1 - p) ^ j := by rw [ho]
      _ = (1 - p) ^ A.card * odds p ^ i := by
        rw [← hij, pow_add, mul_pow]
        ring
  have hh : atom (1 - p) A S = (1 - p) ^ A.card * odds p ^ (A.card - S.card) := by
    rw [atom, show 1 - (1 - p) = p by ring, mul_comm]
    exact hpow _ _ (by omega)
  have hl : atom p A S = (1 - p) ^ A.card * odds p ^ S.card := by
    exact hpow _ _ (by omega)
  have hr : posterior p A S = odds p ^ (A.card - S.card) /
      (odds p ^ (A.card - S.card) + odds p ^ S.card) := by
    rw [posterior, hh, hl, ← mul_add]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hb.ne')
  have hm : StrictMono (fun i : ℕ => odds p ^ i) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos h0 i) h
  have hc : odds p ^ (A.card - S.card) ≤ odds p ^ K * odds p ^ S.card ↔
      A.card ≤ 2 * S.card + K := by
    rw [← pow_add]
    exact hm.le_iff_le.trans (by omega)
  rw [hr, cutoff, div_le_div_iff₀ (add_pos (pow_pos h0 _) (pow_pos h0 _))
    (add_pos (pow_pos h0 _) zero_lt_one), ← hc]
  constructor <;> intro he <;> linarith only [he]

/-! ## Finite trees of walks

The tree is encoded inductively from the leaves upward. Its second index is
the union of demands that must still be supplied at its root. A fork takes
finitely many pairs of a neighboring label and a child demand set. Two
children with the same pair impose exactly the same covering requirement.
The charge on an edge is the part of the child's demand outside the parent's
ball. The remaining part is passed up one more edge. Consequently a demand
stops at the last entry into the successive balls viewed from the leaf.
-/

abbrev Cover (V : Type*) := Finset V → (Finset V → Prop) → Prop

def Upward (P : Finset V → Prop) : Prop :=
  ∀ S T : Finset V, S ⊆ T → P S → P T

def hits (A : Finset V) (I : Finset (V × Finset V)) (R : Finset V) : Prop :=
  ∃ w ∈ I, w.2 \ A ⊆ R

def retained (A : Finset V) (I : Finset (V × Finset V)) : Finset V :=
  A ∩ I.biUnion (fun w => w.2)

def sourceHits (I : Finset (Finset V)) (R : Finset V) : Prop :=
  ∃ D ∈ I, D ⊆ R

theorem hits_upward (A : Finset V) (I : Finset (V × Finset V)) :
    Upward (hits A I) := by
  intro S T hst h
  obtain ⟨w, hw, hs⟩ := h
  exact ⟨w, hw, hs.trans hst⟩

theorem sourceHits_upward (I : Finset (Finset V)) : Upward (sourceHits I) := by
  intro S T hst h
  obtain ⟨D, hd, hs⟩ := h
  exact ⟨D, hd, hs.trans hst⟩

theorem child_demand_subset {A S R : Finset V} {I : Finset (V × Finset V)}
    {w : V × Finset V} (hw : w ∈ I) (hs : retained A I ⊆ S)
    (hr : w.2 \ A ⊆ R) : w.2 ⊆ S ∪ R := by
  intro z hz
  apply Finset.mem_union.mpr
  by_cases ha : z ∈ A
  · exact Or.inl (hs (Finset.mem_inter.mpr
      ⟨ha, Finset.mem_biUnion.mpr ⟨w, hw, hz⟩⟩))
  · exact Or.inr (hr (Finset.mem_sdiff.mpr ⟨hz, ha⟩))

/-- A uniform lower bound on the product polynomial of every accepted cover. -/
def CoverSound (b δ : ℝ) (c : Cover V) : Prop :=
  ∀ A : Finset V, A.Nonempty → ∀ P : Finset V → Prop, Upward P →
    c A P → δ ≤ mass b A P

/-- Every increasing family of sufficiently large product polynomial is accepted. -/
def CoverRich (b η : ℝ) (c : Cover V) : Prop :=
  ∀ A : Finset V, A.Nonempty → ∀ P : Finset V → Prop, Upward P →
    η ≤ mass b A P → c A P

namespace Network

inductive WalkTree (G : Network V) (r K : ℕ) (c : Cover V) : V → Finset V → Prop where
  | leaf {x : V} {D : Finset V} (inside : D ⊆ G.ball r x)
      (size : D.card = ((G.ball r x).card + 1 - K) / 2) :
      WalkTree G r K c x D
  | fork {x : V} (I : Finset (V × Finset V))
      (near : ∀ w ∈ I, w.1 ∈ G.neighbors x)
      (children : ∀ w ∈ I, WalkTree G r K c w.1 w.2)
      (covered : c (G.shell r x) (hits (G.ball r x) I)) :
      WalkTree G r K c x (retained (G.ball r x) I)

def obstruction (G : Network V) (r K : ℕ) (c : Cover V) (o : V) : Prop :=
  ∃ I : Finset (Finset V), (∀ D ∈ I, G.WalkTree r K c o D) ∧
    c (G.ball r o) (sourceHits I)

variable {p q δ η : ℝ} {r K : ℕ} {c : Cover V}

theorem WalkTree.subset {G : Network V} {x : V} {D : Finset V}
    (h : G.WalkTree r K c x D) : D ⊆ G.ball r x := by
  cases h with
  | leaf hd _ => exact hd
  | fork _ _ _ _ => exact fun _ hz => (Finset.mem_inter.mp hz).1

/-- Upward tree induction. A sufficiently high fixed threshold rules out
success whenever the observation contains the demands of the subtree. -/
theorem tree_excludes_common (G : Network V) (hp : 1 / 2 < p) (hp' : p < 1)
    (hsound : CoverSound (1 - p) δ c) (hcut : cutoff p K < q)
    (hq : 1 - δ < q) {x : V} {D : Finset V} (ht : G.WalkTree r K c x D) :
    ∀ S : Finset V, S ⊆ G.ball r x → D ⊆ S → ¬ G.common p q r x S := by
  have hp0 : 0 ≤ p := by linarith
  have hb := sub_nonneg.mpr hp'.le
  have hb' := sub_le_self 1 hp0
  induction ht with
  | @leaf x D hd hsize =>
    intro S hs hds hcommon
    have hcard := Finset.card_le_card hds
    have hpost := (posterior_le_cutoff_iff hp hp' hs K).mpr (by omega)
    exact (not_le_of_gt hcut) ((G.common_bounds hp0 hp'.le hcommon).1.trans hpost)
  | @fork x I hn ht hc ih =>
    intro S _ hs hcommon
    let P := G.allNeighbors r (G.common p q r) x S
    have hlow : q ≤ mass (1 - p) (G.shell r x) P :=
      (G.common_bounds hp0 hp'.le hcommon).2
    have hm : δ ≤ mass (1 - p) (G.shell r x) (fun R => ¬ P R) := by
      refine (hsound _ (G.shell_nonempty r x) _ (hits_upward _ _) hc).trans
        (mass_mono hb hb' _ ?_)
      intro R _ hhit hgood
      obtain ⟨w, hw, hr⟩ := hhit
      apply ih w hw ((S ∪ R) ∩ G.ball r w.1)
        (fun _ hz => (Finset.mem_inter.mp hz).2) _ (hgood w.1 (hn w hw))
      intro z hz
      exact Finset.mem_inter.mpr
        ⟨child_demand_subset hw hs hr hz, (ht w hw).subset hz⟩
    rw [mass_compl] at hm
    linarith only [hm, hlow, hq]

theorem obstruction_bound (G : Network V) (hp : 1 / 2 < p) (hp' : p < 1)
    (hsound : CoverSound (1 - p) δ c) (hcut : cutoff p K < q)
    (hq : 1 - δ < q) {o : V} (ho : G.obstruction r K c o) :
    mass (1 - p) (G.ball r o) (G.common p q r o) ≤ 1 - δ := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨I, hi, hc⟩ := ho
  have hm : δ ≤ mass (1 - p) (G.ball r o) (fun S => ¬ G.common p q r o S) := by
    refine (hsound _ ⟨o, G.self_mem_ball r o⟩ _ (sourceHits_upward I) hc).trans
      (mass_mono (sub_nonneg.mpr hp'.le) (sub_le_self 1 hp0) _ ?_)
    intro S hs hhit
    obtain ⟨D, hd, hds⟩ := hhit
    exact G.tree_excludes_common hp hp' hsound hcut hq (hi D hd) S
      (Finset.mem_powerset.mp hs) hds
  rw [mass_compl] at hm
  linarith only [hm]

theorem subset_of_size (S : Finset V) :
    ∀ k : ℕ, k ≤ S.card → ∃ D : Finset V, D ⊆ S ∧ D.card = k := by
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    simp at hk
    exact ⟨∅, by simp, by simp [hk]⟩
  | @insert z S hz ih =>
    intro k hk
    cases k with
    | zero => exact ⟨∅, Finset.empty_subset _, rfl⟩
    | succ k =>
      rw [Finset.card_insert_of_notMem hz] at hk
      obtain ⟨D, hd, hcard⟩ := ih k (Nat.le_of_succ_le_succ hk)
      refine ⟨insert z D, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with he | hm
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert.mpr (Or.inr (hd hm))
      · rw [Finset.card_insert_of_notMem (fun hm => hz (hd hm)), hcard]

/-- Downward construction from failure at a given finite depth. The finite
child list contains all available neighboring subtrees whose retained demands
are contained in S. This makes the cover increasing without any assumption
about monotonicity of the original economic predicate. -/
theorem failed_stage_tree (G : Network V) (hp : 1 / 2 < p) (hp' : p < 1)
    (hrich : CoverRich (1 - p) η c) (hcut : q + η ≤ cutoff p K) (n : ℕ) :
    ∀ (x : V) (S : Finset V), S ⊆ G.ball r x → ¬ G.stage p q r n x S →
      ∃ D : Finset V, D ⊆ S ∧ G.WalkTree r K c x D := by
  have hp0 : 0 ≤ p := by linarith
  have hb := sub_nonneg.mpr hp'.le
  have hb' := sub_le_self 1 hp0
  induction n with
  | zero =>
    intro x S _ hf
    exact False.elim (hf True.intro)
  | succ n ih =>
    intro x S hs hf
    by_cases hsmall : (G.ball r x).card ≤ 2 * S.card + K
    · have hsize : ((G.ball r x).card + 1 - K) / 2 ≤ S.card := by omega
      obtain ⟨D, hd, hcard⟩ := subset_of_size S _ hsize
      exact ⟨D, hd, WalkTree.leaf (hd.trans hs) hcard⟩
    · let P := G.allNeighbors r (G.stage p q r n) x S
      have hstep : posterior p (G.ball r x) S * mass (1 - p) (G.shell r x) P < q :=
        lt_of_not_ge hf
      have hpost : cutoff p K < posterior p (G.ball r x) S := by
        exact lt_of_not_ge (fun h => hsmall ((posterior_le_cutoff_iff hp hp' hs K).mp h))
      have hmass : η ≤ mass (1 - p) (G.shell r x) (fun R => ¬ P R) := by
        rw [mass_compl]
        have hm := mul_le_of_le_one_right
          (sub_nonneg.mpr (posterior_le_one hp0 hp'.le (G.ball r x) S))
          (mass_le_one hb hb' (G.shell r x) P)
        linarith only [hstep, hpost, hcut, hm]
      let I := ((G.neighbors x) ×ˢ (G.ball (r + 1) x).powerset).filter
        (fun w => G.WalkTree r K c w.1 w.2 ∧ w.2 ∩ G.ball r x ⊆ S)
      have hI : ∀ w : V × Finset V, w ∈ I ↔
          (w.1 ∈ G.neighbors x ∧ w.2 ⊆ G.ball (r + 1) x) ∧
          G.WalkTree r K c w.1 w.2 ∧ w.2 ∩ G.ball r x ⊆ S := by
        intro w
        simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      refine ⟨retained (G.ball r x) I, ?_, WalkTree.fork I
        (fun w hw => ((hI w).mp hw).1.1)
        (fun w hw => ((hI w).mp hw).2.1) ?_⟩
      · intro z hz
        obtain ⟨ha, hi⟩ := Finset.mem_inter.mp hz
        obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hi
        exact ((hI w).mp hw).2.2 (Finset.mem_inter.mpr ⟨hzw, ha⟩)
      · refine hrich _ (G.shell_nonempty r x) _ (hits_upward _ _)
          (hmass.trans (mass_mono hb hb' _ ?_))
        intro R hR hbad
        change ¬ ∀ y ∈ G.neighbors x,
          G.stage p q r n y ((S ∪ R) ∩ G.ball r y) at hbad
        obtain ⟨y, hy'⟩ := not_forall.mp hbad
        obtain ⟨hy, hybad⟩ := not_imp.mp hy'
        obtain ⟨D, hd, ht⟩ := ih y ((S ∪ R) ∩ G.ball r y)
          (fun _ hz => (Finset.mem_inter.mp hz).2) hybad
        have hsub : D ⊆ S ∪ R := fun _ hz => (Finset.mem_inter.mp (hd hz)).1
        refine ⟨(y, D), (hI (y, D)).mpr ⟨⟨hy,
          ht.subset.trans (G.neighbor_ball_subset r hy)⟩, ht, ?_⟩, ?_⟩
        · intro z hz
          obtain ⟨hzd, hza⟩ := Finset.mem_inter.mp hz
          rcases Finset.mem_union.mp (hsub hzd) with hzs | hzr
          · exact hzs
          · exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_powerset.mp hR hzr)).2 hza)
        · intro z hz
          obtain ⟨hzd, hza⟩ := Finset.mem_sdiff.mp hz
          exact (Finset.mem_union.mp (hsub hzd)).resolve_left (fun hzs => hza (hs hzs))

/-- Local stabilization supplies a common finite depth for all the source
children. There is no uniform restriction on the resulting tree height. -/
theorem obstruction_of_low_mass (G : Network V) (hp : 1 / 2 < p) (hp' : p < 1)
    (hrich : CoverRich (1 - p) η c) (hcut : q + η ≤ cutoff p K) {o : V}
    (hlow : mass (1 - p) (G.ball r o) (G.common p q r o) ≤ 1 - η) :
    G.obstruction r K c o := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨n, hn⟩ := G.common_at_finite_stage (q := q) (r := r) hp0 hp'.le o
  let I := (G.ball r o).powerset.filter (G.WalkTree r K c o)
  refine ⟨I, (fun D hd => (Finset.mem_filter.mp hd).2),
    hrich _ ⟨o, G.self_mem_ball r o⟩ _ (sourceHits_upward I) ?_⟩
  have hm : η ≤ mass (1 - p) (G.ball r o) (fun S => ¬ G.common p q r o S) := by
    rw [mass_compl]
    linarith only [hlow]
  refine hm.trans (mass_mono (sub_nonneg.mpr hp'.le) (sub_le_self 1 hp0) _ ?_)
  intro S hs hbad
  obtain ⟨D, hd, ht⟩ := G.failed_stage_tree hp hp' hrich hcut n o S
    (Finset.mem_powerset.mp hs) (fun h => hbad ((hn S hs).mpr h))
  exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht.subset, ht⟩, hd⟩

/-- Abstract reduction to finite walk trees. The two hypotheses on the cover
rule are exclusively finite-set inequalities, uniform over the size of the
ambient set. They contain no graph, belief event or learning conclusion. -/
theorem learns_iff_no_obstructions (G : Network V) (hp : 1 / 2 < p) (hp' : p < 1)
    (o : V) (tests : ℕ → Cover V)
    (hsound : ∀ k : ℕ, 0 < k → ∃ d : ℝ, 0 < d ∧ CoverSound (1 - p) d (tests k))
    (hrich : ∀ e : ℝ, 0 < e → ∀ N : ℕ, ∃ k : ℕ,
      0 < k ∧ N ≤ k ∧ CoverRich (1 - p) e (tests k)) :
    G.learns p ↔ ∀ k : ℕ, 0 < k →
      ∀ᶠ r : ℕ in atTop, ¬ G.obstruction r k (tests k) o := by
  have hp0 : 0 ≤ p := by linarith
  rw [G.learns_iff_at hp0 hp'.le o]
  constructor
  · intro h k hk
    obtain ⟨d, hd, hs⟩ := hsound k hk
    have hmax : max (max 0 (cutoff p k)) (1 - d) < 1 :=
      max_lt (max_lt zero_lt_one (cutoff_lt_one hp hp' k)) (by linarith)
    obtain ⟨t, ht, ht'⟩ := exists_between hmax
    obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp ht
    obtain ⟨ht₀, htcut⟩ := max_lt_iff.mp ht₁
    exact ((tendsto_order.mp (h t ht₀ ht')).1 (1 - d) (by linarith)).mono
      fun r hr ho => (not_le_of_gt hr) (G.obstruction_bound hp hp' hs htcut ht₂ ho)
  · intro avoid t ht ht'
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      let e := min (1 - a) ((1 - t) / 2)
      have he : 0 < e := lt_min (by linarith) (by linarith)
      have het : e ≤ (1 - t) / 2 := min_le_right _ _
      have hea : e ≤ 1 - a := min_le_left _ _
      have hte : t + e < 1 := by linarith
      obtain ⟨N, hN⟩ := eventually_cutoff hp hp' hte
      obtain ⟨k, hk, hnk, hr⟩ := hrich e he N
      refine (avoid k hk).mono ?_
      intro r hav
      apply lt_of_not_ge
      intro hlow
      apply hav
      exact G.obstruction_of_low_mass hp hp' hr (hN k hnk)
        (hlow.trans (by linarith only [hea]))
    · intro a ha
      exact Filter.Eventually.of_forall fun _ => lt_of_le_of_lt
        (mass_le_one (sub_nonneg.mpr hp'.le) (sub_le_self 1 hp0) _ _) ha

end Network

/-- A direct polynomial covering rule. Its inputs are a finite set, a family
of subsets determined by the charge sets, and the fixed numerical parameter b.
The candidate's single-layer rule needs additional uniform counting bounds. -/
def polynomialCover (b : ℝ) (K : ℕ) : Cover V :=
  fun A P => 1 / (K : ℝ) ≤ ∑ S ∈ A.powerset,
    if P S then b ^ S.card * (1 - b) ^ (A.card - S.card) else 0

namespace Network

/-- An intermediate combinatorial characterization using the entire covering
polynomial. Both finite-set estimates for this version follow directly. -/
theorem learns_iff_polynomial (G : Network V) {p : ℝ} (hp : 1 / 2 < p)
    (hp' : p < 1) (o : V) :
    G.learns p ↔ ∀ K : ℕ, 0 < K → ∀ᶠ r : ℕ in atTop,
      ¬ G.obstruction r K (polynomialCover (1 - p) K) o := by
  apply G.learns_iff_no_obstructions hp hp' o (polynomialCover (1 - p))
  · intro K hK
    have hpos : 0 < (K : ℝ) := by exact_mod_cast hK
    refine ⟨1 / (K : ℝ), div_pos zero_lt_one hpos, ?_⟩
    intro A _ P _ h
    exact h
  · intro e he N
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / e)
    let K := max N k
    have hkn : k ≤ K := le_max_right _ _
    have hK : 1 / e < (K : ℝ) := hk.trans_le (by exact_mod_cast hkn)
    have hpos : 0 < (K : ℝ) := (div_pos zero_lt_one he).trans hK
    have hpos' : 0 < K := by exact_mod_cast hpos
    have hle : 1 / (K : ℝ) ≤ e := by
      apply (div_le_iff₀ hpos).mpr
      rw [mul_comm]
      exact ((div_lt_iff₀ he).mp hK).le
    refine ⟨K, hpos', le_max_left _ _, ?_⟩
    intro A _ P _ hm
    exact hle.trans hm

end Network


/-! ## Counting on a single cardinality layer -/

/-- The proportion of the j-subsets of A satisfying P. -/
def layer (A : Finset V) (P : Finset V → Prop) (j : ℕ) : ℝ :=
  (((A.powersetCard j).filter P).card : ℝ) / ((A.powersetCard j).card : ℝ)

theorem layer_den_pos {A : Finset V} {j : ℕ} (hj : j ≤ A.card) :
    0 < ((A.powersetCard j).card : ℝ) := by
  rw [Finset.card_powersetCard]
  exact_mod_cast Nat.choose_pos hj

theorem layer_nonneg (A : Finset V) (P : Finset V → Prop) (j : ℕ) :
    0 ≤ layer A P j := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem layer_le_one (A : Finset V) (P : Finset V → Prop) {j : ℕ}
    (hj : j ≤ A.card) : layer A P j ≤ 1 := by
  apply (div_le_one (layer_den_pos hj)).mpr
  exact_mod_cast Finset.card_le_card (Finset.filter_subset P (A.powersetCard j))

theorem full_layer (A : Finset V) (P : Finset V → Prop) (h : P A) :
    layer A P A.card = 1 := by
  have he : A.powersetCard A.card = {A} := by
    ext S
    rw [Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hc⟩
      exact Finset.eq_of_subset_of_card_le hs hc.ge
    · rintro rfl
      exact ⟨Finset.Subset.refl _, rfl⟩
  have hf : ({A} : Finset (Finset V)).filter P = {A} := by
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    exact Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h⟩)
  rw [layer, he, hf]
  simp

/-- Numbers of extensions of a prescribed j-subset to a k-subset. -/
theorem count_extensions {A S : Finset V} {j k : ℕ}
    (hs : S ⊆ A) (hc : S.card = j) (hjk : j ≤ k) :
    ((A.powersetCard k).filter (fun T => S ⊆ T)).card =
      (A.card - j).choose (k - j) := by
  have hsd : (A \ S).card = A.card - j := by
    rw [Finset.card_sdiff_of_subset hs, hc]
  have hback : ∀ T : Finset V, S ⊆ T → S ∪ (T \ S) = T := by
    intro T ht
    ext x
    by_cases hx : x ∈ S
    · simp [hx, ht hx]
    · simp [hx]
  rw [← hsd, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun T _ => T \ S) ?_ ?_ ?_
  · intro T hT
    obtain ⟨ht, hst⟩ := Finset.mem_filter.mp hT
    obtain ⟨hta, htc⟩ := Finset.mem_powersetCard.mp ht
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro z hz
      obtain ⟨hzT, hzs⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_sdiff.mpr ⟨hta hzT, hzs⟩
    · rw [Finset.card_sdiff_of_subset hst, htc, hc]
  · intro T hT U hU he
    change T \ S = U \ S at he
    calc
      T = S ∪ (T \ S) := (hback T (Finset.mem_filter.mp hT).2).symm
      _ = S ∪ (U \ S) := by rw [he]
      _ = U := hback U (Finset.mem_filter.mp hU).2
  · intro R hR
    obtain ⟨hr, hrc⟩ := Finset.mem_powersetCard.mp hR
    have hd : Disjoint S R := by
      apply Finset.disjoint_left.mpr
      intro z hzs hzr
      exact (Finset.mem_sdiff.mp (hr hzr)).2 hzs
    refine ⟨S ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hzs | hzr
      · exact hs hzs
      · exact (Finset.mem_sdiff.mp (hr hzr)).1
    · rw [Finset.card_union_of_disjoint hd, hc, hrc]
      omega
    · exact fun _ hz => Finset.mem_union.mpr (Or.inl hz)
    · ext z
      by_cases hz : z ∈ S
      · have hn : z ∉ R := fun hzr => Finset.disjoint_left.mp hd hz hzr
        simp [hz, hn]
      · simp [hz]

/-- Incidences ordered by inclusion between two families of subsets. -/
def links (U W : Finset (Finset V)) : ℕ :=
  ∑ S ∈ U, ∑ T ∈ W, if S ⊆ T then (1 : ℕ) else 0

theorem links_left (A : Finset V) (U : Finset (Finset V)) (j k : ℕ)
    (hjk : j ≤ k) (hu : U ⊆ A.powersetCard j) :
    links U (A.powersetCard k) = U.card * (A.card - j).choose (k - j) := by
  calc
    _ = ∑ _S ∈ U, (A.card - j).choose (k - j) := by
      unfold links
      apply Finset.sum_congr rfl
      intro S hS
      obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp (hu hS)
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact count_extensions hs hc hjk
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

theorem links_right (A : Finset V) (W : Finset (Finset V)) (j k : ℕ)
    (hw : W ⊆ A.powersetCard k) :
    links (A.powersetCard j) W = W.card * k.choose j := by
  unfold links
  rw [Finset.sum_comm]
  calc
    _ = ∑ _T ∈ W, k.choose j := by
      apply Finset.sum_congr rfl
      intro T hT
      obtain ⟨ht, hc⟩ := Finset.mem_powersetCard.mp (hw hT)
      have he : (A.powersetCard j).filter (fun S => S ⊆ T) = T.powersetCard j := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.2⟩,
          fun h => ⟨⟨h.1.trans ht, h.2⟩, h.1⟩⟩
      rw [← Finset.sum_filter, he, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_powersetCard, hc]
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

theorem links_filter (U W : Finset (Finset V)) {P : Finset V → Prop}
    (hp : Upward P) : links (U.filter P) W ≤ links U (W.filter P) := by
  unfold links
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro S _
  rw [Finset.sum_filter]
  by_cases hs : P S
  · rw [ite_eq_left hs]
    apply Finset.sum_le_sum
    intro T _
    by_cases hst : S ⊆ T
    · simp [hst, hp S T hst hs]
    · simp [hst]
  · rw [ite_eq_right hs]
    exact Nat.zero_le _

/-- Double counting gives monotonicity of the fraction on the layers. -/
theorem layer_mono (A : Finset V) {P : Finset V → Prop} (hp : Upward P)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ A.card) :
    layer A P j ≤ layer A P k := by
  let U := A.powersetCard j
  let W := A.powersetCard k
  have he : U.card * (A.card - j).choose (k - j) = W.card * k.choose j :=
    (links_left A U j k hjk (Finset.Subset.refl _)).symm.trans
      (links_right A W j k (Finset.Subset.refl _))
  have hlinks : (U.filter P).card * (A.card - j).choose (k - j) ≤
      (W.filter P).card * k.choose j := by
    rw [← links_left A (U.filter P) j k hjk (Finset.filter_subset P U),
      ← links_right A (W.filter P) j k (Finset.filter_subset P W)]
    exact links_filter U W hp
  have hnat : (U.filter P).card * W.card ≤ (W.filter P).card * U.card := by
    apply le_of_mul_le_mul_right _ (Nat.choose_pos hjk)
    calc
      _ = (U.filter P).card * (W.card * k.choose j) := by rw [Nat.mul_assoc]
      _ = ((U.filter P).card * (A.card - j).choose (k - j)) * U.card := by
        rw [← he]
        ac_rfl
      _ ≤ ((W.filter P).card * k.choose j) * U.card :=
        Nat.mul_le_mul_right U.card hlinks
      _ = _ := by ac_rfl
  apply (div_le_div_iff₀ (layer_den_pos (hjk.trans hk)) (layer_den_pos hk)).mpr
  exact_mod_cast hnat

theorem sum_by_card (A : Finset V) (f : Finset V → ℝ) :
    (∑ S ∈ A.powerset, f S) =
      ∑ j ∈ Finset.range (A.card + 1), ∑ S ∈ A.powersetCard j, f S := by
  calc
    _ = ∑ S ∈ A.powerset, ∑ j ∈ Finset.range (A.card + 1),
        if S.card = j then f S else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
      simp [Finset.mem_range, Nat.lt_succ_of_le hc]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have he : A.powerset.filter (fun S => S.card = j) = A.powersetCard j := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      rw [← Finset.sum_filter, he]

/-- Conditional on the cardinality, all subsets of that cardinality have
identical product weights. -/
theorem mass_as_layer (b : ℝ) (A : Finset V) (P : Finset V → Prop) :
    mass b A P = ∑ S ∈ A.powerset, atom b A S * layer A P S.card := by
  unfold mass
  rw [sum_by_card A, sum_by_card A]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ A.card := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  let w := b ^ j * (1 - b) ^ (A.card - j)
  have hw : ∀ S ∈ A.powersetCard j, atom b A S = w := by
    intro S hS
    unfold atom
    rw [(Finset.mem_powersetCard.mp hS).2]
  calc
    _ = ∑ _S ∈ (A.powersetCard j).filter P, w := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S hS
      rw [hw S hS]
    _ = ∑ _S ∈ A.powersetCard j, w * layer A P j := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, layer]
      have hn := (layer_den_pos hj').ne'
      field_simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [hw S hS, (Finset.mem_powersetCard.mp hS).2]

theorem mass_one_layer (A : Finset V) (P : Finset V → Prop) :
    mass 1 A P = layer A P A.card := by
  rw [mass_as_layer, Finset.sum_eq_single A]
  · simp [atom]
  · intro S hS hne
    have hlt : S.card < A.card := by
      apply lt_of_not_ge
      intro hge
      exact hne (Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hS) hge)
    have hn : A.card - S.card ≠ 0 := by omega
    simp [atom, zero_pow hn]
  · simp

/-! ## Uniform finite-set moment bounds -/

theorem atom_sum (b : ℝ) (A : Finset V) :
    (∑ S ∈ A.powerset, atom b A S) = 1 := by
  simpa [mass] using mass_total b A

/-- Separate the two possibilities at the added coordinate. -/
theorem cardinal_split (b : ℝ) {A : Finset V} {x : V} (hx : x ∉ A)
    (F : ℝ → ℝ) :
    (∑ S ∈ (insert x A).powerset, atom b (insert x A) S * F (S.card : ℝ)) =
      ∑ S ∈ A.powerset, atom b A S *
        ((1 - b) * F (S.card : ℝ) + b * F ((S.card : ℝ) + 1)) := by
  let addX : Finset V → Finset V := fun S => insert x S
  have hn : ∀ S ∈ A.powerset, x ∉ S := by
    intro S hS hxs
    exact hx (Finset.mem_powerset.mp hS hxs)
  have hunion : (insert x A).powerset = A.powerset ∪ A.powerset.image addX := by
    ext S
    rw [Finset.mem_powerset, Finset.mem_union, Finset.mem_powerset, Finset.mem_image]
    constructor
    · intro hs
      by_cases hxs : x ∈ S
      · right
        refine ⟨S.erase x, Finset.mem_powerset.mpr ?_, ?_⟩
        · intro z hz
          obtain ⟨hne, hzs⟩ := Finset.mem_erase.mp hz
          exact (Finset.mem_insert.mp (hs hzs)).resolve_left hne
        · exact Finset.insert_erase hxs
      · left
        intro z hz
        rcases Finset.mem_insert.mp (hs hz) with he | hm
        · subst z
          exact False.elim (hxs hz)
        · exact hm
    · rintro (hs | ⟨T, hT, rfl⟩)
      · exact fun _ hz => Finset.mem_insert.mpr (Or.inr (hs hz))
      · intro z hz
        rcases Finset.mem_insert.mp hz with he | hm
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_powerset.mp hT hm))
  have hd : Disjoint A.powerset (A.powerset.image addX) := by
    apply Finset.disjoint_left.mpr
    intro S hS hI
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hI
    exact hn _ hS (Finset.mem_insert_self _ _)
  have hi : Set.InjOn addX (↑A.powerset : Set (Finset V)) := by
    intro S hS T hT he
    ext z
    by_cases hz : z = x
    · subst z
      simp [hn S hS, hn T hT]
    · have he' := Finset.ext_iff.mp he z
      simpa only [addX, Finset.mem_insert, hz, false_or] using he'
  rw [hunion, Finset.sum_union hd, Finset.sum_image hi, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
  have h₁ : A.card + 1 - S.card = A.card - S.card + 1 := by omega
  have h₂ : A.card + 1 - (S.card + 1) = A.card - S.card := by omega
  simp only [addX, atom, Finset.card_insert_of_notMem hx,
    Finset.card_insert_of_notMem (hn S hS), h₁, h₂, Nat.cast_add, Nat.cast_one,
    pow_succ]
  ring

theorem cardinal_variance (b : ℝ) (A : Finset V) :
    (∑ S ∈ A.powerset, atom b A S * ((S.card : ℝ) - b * A.card) ^ 2) =
      (A.card : ℝ) * b * (1 - b) := by
  induction A using Finset.induction_on with
  | empty => simp [atom]
  | @insert x A hx ih =>
    rw [cardinal_split b hx (fun z => (z - b * ((insert x A).card : ℝ)) ^ 2)]
    simp only [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    calc
      _ = ∑ S ∈ A.powerset,
          (atom b A S * ((S.card : ℝ) - b * A.card) ^ 2 +
           atom b A S * (b * (1 - b))) := by
        apply Finset.sum_congr rfl
        intro S _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ih, ← Finset.sum_mul, atom_sum]
        ring

theorem variance_bound (b : ℝ) (A : Finset V) :
    (∑ S ∈ A.powerset, atom b A S * ((S.card : ℝ) - b * A.card) ^ 2) ≤
      (A.card : ℝ) / 4 := by
  rw [cardinal_variance]
  have h : b * (1 - b) ≤ (1 : ℝ) / 4 := by
    nlinarith [sq_nonneg (b - 1 / 2)]
  have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) A.card)
  linarith only [hm]

/-- An affine pointwise estimate with a quadratic remainder can be integrated
on any finite product space. The coefficient u can have either sign. -/
theorem integrate_layer_upper {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (A : Finset V) (P : Finset V → Prop) (u v : ℝ)
    (h : ∀ n : ℕ, n ≤ A.card → u * layer A P n ≤
      v + ((n : ℝ) - b * A.card) ^ 2) :
    u * mass b A P ≤ v + (A.card : ℝ) / 4 := by
  rw [mass_as_layer, Finset.mul_sum]
  calc
    _ ≤ ∑ S ∈ A.powerset, (atom b A S * v +
        atom b A S * ((S.card : ℝ) - b * A.card) ^ 2) := by
      apply Finset.sum_le_sum
      intro S hS
      rw [mul_left_comm u, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (h S.card (Finset.card_le_card (Finset.mem_powerset.mp hS)))
        (atom_nonneg hb hb' _ _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, atom_sum, one_mul]
      exact add_le_add (le_refl _) (variance_bound b A)

/-- Product expansion with arbitrary nonnegative or signed coordinate weights
whose sum is nonzero. -/
theorem weighted_product (A : Finset V) (x y : ℝ) (h : x + y ≠ 0) :
    (∑ S ∈ A.powerset, x ^ S.card * y ^ (A.card - S.card)) =
      (x + y) ^ A.card := by
  have hc : 1 - x / (x + y) = y / (x + y) := by
    rw [← div_self h, ← sub_div, add_sub_cancel_left]
  calc
    _ = ∑ S ∈ A.powerset, atom (x / (x + y)) A S * (x + y) ^ A.card := by
      apply Finset.sum_congr rfl
      intro S hS
      have hn := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [atom, hc, div_pow, div_pow, div_mul_div_comm, ← pow_add,
        Nat.add_sub_of_le hn, div_mul_cancel₀ _ (pow_ne_zero _ h)]
    _ = _ := by rw [← Finset.sum_mul, atom_sum, one_mul]

/-- A constant independent of the size of the underlying set. -/
def tiltBound (b : ℝ) (K : ℕ) : ℝ :=
  Real.exp (((K : ℝ) + 1) ^ 2 / (b * (1 - b)))

theorem tiltBound_pos (b : ℝ) (K : ℕ) : 0 < tiltBound b K :=
  Real.exp_pos _

/-- The second moment of the density for a changed inclusion probability.
The change is allowed to reach the endpoint t = 1. -/
theorem squared_density_bound {b t : ℝ} (hb : 0 < b) (hb' : b < 1)
    (A : Finset V) (K : ℕ)
    (hshift : (A.card : ℝ) * (t - b) ^ 2 ≤ ((K : ℝ) + 1) ^ 2) :
    (∑ S ∈ A.powerset, (atom t A S) ^ 2 / atom b A S) ≤ tiltBound b K := by
  have hb1 := sub_pos.mpr hb'
  have hd := mul_pos hb hb1
  let z := (t - b) ^ 2 / (b * (1 - b))
  have hz : 0 ≤ z := div_nonneg (sq_nonneg _) hd.le
  have he : t ^ 2 / b + (1 - t) ^ 2 / (1 - b) = 1 + z := by
    unfold z
    field_simp
    ring
  have hpos : 0 < t ^ 2 / b + (1 - t) ^ 2 / (1 - b) := by
    rw [he]
    exact add_pos_of_pos_of_nonneg zero_lt_one hz
  calc
    _ = ∑ S ∈ A.powerset,
        (t ^ 2 / b) ^ S.card * ((1 - t) ^ 2 / (1 - b)) ^ (A.card - S.card) := by
      apply Finset.sum_congr rfl
      intro S _
      simp only [atom, mul_pow, div_pow, div_mul_div_comm, ← pow_mul, Nat.mul_comm 2]
    _ = (1 + z) ^ A.card := by
      rw [weighted_product A _ _ hpos.ne', he]
    _ ≤ (Real.exp z) ^ A.card := by
      have hle : 1 + z ≤ Real.exp z := by
        rw [add_comm]
        exact Real.add_one_le_exp z
      exact pow_le_pow_left₀ (add_nonneg zero_le_one hz) hle _
    _ = Real.exp ((A.card : ℝ) * z) := by rw [Real.exp_nat_mul]
    _ ≤ tiltBound b K := by
      apply Real.exp_le_exp.mpr
      unfold z
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hshift hd.le

/-- A pointwise square inequality transfers a lower bound under the changed
law back to the original inclusion probability. -/
theorem transfer_bound {b t : ℝ} (hb : 0 < b) (hb' : b < 1)
    (A : Finset V) (P : Finset V → Prop) (K : ℕ) (c : ℝ)
    (hshift : (A.card : ℝ) * (t - b) ^ 2 ≤ ((K : ℝ) + 1) ^ 2) :
    2 * c * mass t A P ≤ c ^ 2 * mass b A P + tiltBound b K := by
  refine le_trans ?_ (add_le_add (le_refl _)
    (squared_density_bound hb hb' A K hshift))
  unfold mass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  have hw : 0 < atom b A S :=
    mul_pos (pow_pos hb _) (pow_pos (sub_pos.mpr hb') _)
  by_cases hp : P S
  · simp only [ite_eq_left hp]
    have hs : 2 * c * atom t A S - c ^ 2 * atom b A S ≤
        (atom t A S) ^ 2 / atom b A S := by
      apply (le_div_iff₀ hw).mpr
      nlinarith only [sq_nonneg (c * atom b A S - atom t A S)]
    linarith only [hs]
  · simp only [ite_eq_right hp, mul_zero, zero_add]
    exact div_nonneg (sq_nonneg _) hw.le

theorem transfer_lower {b t d : ℝ} (hb : 0 < b) (hb' : b < 1)
    (A : Finset V) (P : Finset V → Prop) (K : ℕ) (hd : 0 < d)
    (hshift : (A.card : ℝ) * (t - b) ^ 2 ≤ ((K : ℝ) + 1) ^ 2)
    (hlow : d ≤ mass t A P) :
    tiltBound b K / (tiltBound b K / d) ^ 2 ≤ mass b A P := by
  let c := tiltBound b K / d
  have hc : 0 < c := div_pos (tiltBound_pos b K) hd
  have he : c * d = tiltBound b K := div_mul_cancel₀ _ hd.ne'
  have h₁ := transfer_bound hb hb' A P K c hshift
  have h₂ := mul_le_mul_of_nonneg_left hlow hc.le
  apply (div_le_iff₀ (pow_pos hc 2)).mpr
  change tiltBound b K ≤ mass b A P * c ^ 2
  linarith only [h₁, h₂, he]

/-! ## The strict layer test and its two uniform estimates -/

/-- Existence of a layer whose fraction is at least 1/K and whose score is
strictly below b. This form handles an integer boundary without rounding. -/
def layerCover (b : ℝ) (K : ℕ) : Cover V :=
  fun A P => ∃ j : ℕ, j ≤ A.card ∧
    (j : ℝ) < b * A.card + (K : ℝ) * Real.sqrt A.card ∧
    1 / (K : ℝ) ≤ layer A P j

/-- If every layer below the strict size bound has small fraction, its
product weight is at most 2/K, uniformly over all nonempty finite sets. -/
theorem mass_le_of_no_layer {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    {K : ℕ} (hK : 0 < K) (A : Finset V) (ha : A.Nonempty)
    (P : Finset V → Prop) (hno : ¬ layerCover b K A P) :
    mass b A P ≤ 2 / (K : ℝ) := by
  let m : ℝ := A.card
  let u := (K : ℝ) ^ 2 * m
  have hm : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hk1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K from hK)
  have hu : 0 < u := mul_pos (pow_pos hk _) hm
  have hi : u * mass b A P ≤ u * (1 / (K : ℝ)) + m / 4 := by
    apply integrate_layer_upper hb hb' A P u (u * (1 / (K : ℝ)))
    intro n hn
    by_cases hs : (n : ℝ) < b * m + (K : ℝ) * Real.sqrt m
    · have hr : layer A P n < 1 / (K : ℝ) := by
        apply lt_of_not_ge
        intro hge
        exact hno ⟨n, hn, hs, hge⟩
      exact (mul_le_mul_of_nonneg_left hr.le hu.le).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · have hbig : (K : ℝ) * Real.sqrt m ≤ (n : ℝ) - b * m := by
        linarith only [le_of_not_gt hs]
      have hsquare : u ≤ ((n : ℝ) - b * m) ^ 2 := by
        calc
          u = ((K : ℝ) * Real.sqrt m) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hm.le]
          _ ≤ _ := pow_le_pow_left₀
            (mul_nonneg hk.le (Real.sqrt_nonneg m)) hbig 2
      exact ((mul_le_of_le_one_right hu.le (layer_le_one A P hn)).trans hsquare).trans
        (le_add_of_nonneg_left (mul_nonneg hu.le (div_nonneg zero_le_one hk.le)))
  have huK : u = (K : ℝ) * ((K : ℝ) * m) := by
    unfold u
    ring
  have hmul : ∀ x : ℝ, u * (x / (K : ℝ)) = x * ((K : ℝ) * m) := by
    intro x
    rw [huK, mul_comm ((K : ℝ) * ((K : ℝ) * m)), ← mul_assoc,
      div_mul_cancel₀ _ hk.ne']
  apply le_of_mul_le_mul_left _ hu
  refine hi.trans ?_
  rw [hmul, hmul]
  linarith only [mul_le_mul_of_nonneg_right hk1 hm.le, hm]

theorem layerCover_rich {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (e : ℝ) (he : 0 < e) (N : ℕ) :
    ∃ K : ℕ, 0 < K ∧ N ≤ K ∧ CoverRich (V := V) b e (layerCover b K) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / e)
  let K := max N k
  have hkK : k ≤ K := le_max_right _ _
  have hK : 2 / e < (K : ℝ) := hk.trans_le (by exact_mod_cast hkK)
  have hpos : 0 < (K : ℝ) := (div_pos (by norm_num) he).trans hK
  have hpos' : 0 < K := Nat.cast_pos.mp hpos
  have hsmall : 2 / (K : ℝ) < e := by
    apply (div_lt_iff₀ hpos).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp hK
  refine ⟨K, hpos', le_max_left _ _, ?_⟩
  intro A ha P _ hm
  by_contra hn
  exact (not_le_of_gt hsmall) (hm.trans (mass_le_of_no_layer hb hb' hpos' A ha P hn))

/-- Under a law with mean at least one square root of the cardinality above
j, a large j-layer forces a uniformly positive product weight. -/
theorem mass_lower_of_mean {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {K j : ℕ} (hK : 0 < K) (A : Finset V) (ha : A.Nonempty)
    (P : Finset V → Prop) (hp : Upward P)
    (hmean : (j : ℝ) + Real.sqrt A.card ≤ t * A.card)
    (hr : 1 / (K : ℝ) ≤ layer A P j) :
    1 / (2 * (K : ℝ)) ≤ mass t A P := by
  let m : ℝ := A.card
  have hm : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hi : (-(K : ℝ) * m) * mass t A P ≤ -m + m / 4 := by
    apply integrate_layer_upper ht ht' A P (-(K : ℝ) * m) (-m)
    intro n hn
    by_cases hj : j ≤ n
    · have hrate := (div_le_iff₀ hk).mp (hr.trans (layer_mono A hp hj hn))
      have hprod := mul_le_mul_of_nonneg_left hrate hm.le
      linarith only [hprod, sq_nonneg ((n : ℝ) - t * m)]
    · have hnj : (n : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (le_of_not_ge hj)
      have hs : Real.sqrt m ≤ t * m - (n : ℝ) := by
        change (j : ℝ) + Real.sqrt m ≤ t * m at hmean
        linarith only [hmean, hnj]
      have hw := pow_le_pow_left₀ (Real.sqrt_nonneg m) hs 2
      rw [Real.sq_sqrt hm.le] at hw
      have hprod := mul_nonneg (mul_nonneg hk.le hm.le) (layer_nonneg A P n)
      nlinarith only [hw, hprod]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hk)).mpr
  apply le_of_mul_le_mul_right _ hm
  linarith only [hi, hm]

/-- Choose the changed inclusion probability, capped at one. The endpoint
case is covered by the unique full subset. -/
theorem layer_shift {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    {K : ℕ} (hK : 0 < K) (A : Finset V) (ha : A.Nonempty)
    (P : Finset V → Prop) (hp : Upward P) (hc : layerCover b K A P) :
    ∃ t : ℝ, (A.card : ℝ) * (t - b) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 ∧
      1 / (2 * (K : ℝ)) ≤ mass t A P := by
  obtain ⟨j, hj, hsize, hr⟩ := hc
  let m : ℝ := A.card
  have hm : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  let t := b + ((K : ℝ) + 1) / Real.sqrt m
  have ht : 0 < t := add_pos hb (div_pos (add_pos hk zero_lt_one) hs)
  have hshift : (t - b) * Real.sqrt m = (K : ℝ) + 1 := by
    unfold t
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hs.ne']
  have hsquare : m * (t - b) ^ 2 = ((K : ℝ) + 1) ^ 2 := by
    calc
      _ = ((t - b) * Real.sqrt m) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm.le, mul_comm]
      _ = _ := by rw [hshift]
  by_cases ht1 : t ≤ 1
  · refine ⟨t, hsquare.le, mass_lower_of_mean ht.le ht1 hK A ha P hp ?_ hr⟩
    have hmul : (t - b) * m = ((K : ℝ) + 1) * Real.sqrt m := by
      calc
        _ = ((t - b) * Real.sqrt m) * Real.sqrt m := by
          rw [mul_assoc, ← sq, Real.sq_sqrt hm.le]
        _ = _ := by rw [hshift]
    change (j : ℝ) < b * m + (K : ℝ) * Real.sqrt m at hsize
    change (j : ℝ) + Real.sqrt m ≤ t * m
    linarith only [hmul, hsize]
  · refine ⟨1, ?_, ?_⟩
    · have hle : 1 - b ≤ t - b := by
        linarith only [le_of_not_ge ht1]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hb'.le) hle 2) hm.le).trans hsquare.le
    · rw [mass_one_layer]
      have hden : (K : ℝ) ≤ 2 * (K : ℝ) := by linarith
      exact (one_div_le_one_div_of_le hk hden).trans (hr.trans (layer_mono A hp hj le_rfl))

theorem layerCover_sound {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (K : ℕ) (hK : 0 < K) :
    ∃ d : ℝ, 0 < d ∧ CoverSound (V := V) b d (layerCover b K) := by
  let d := 1 / (2 * (K : ℝ))
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hd : 0 < d := div_pos zero_lt_one (mul_pos (by norm_num) hk)
  have hz := tiltBound_pos b K
  refine ⟨tiltBound b K / (tiltBound b K / d) ^ 2,
    div_pos hz (pow_pos (div_pos hz hd) 2), ?_⟩
  intro A ha P hp hc
  obtain ⟨t, hs, hm⟩ := layer_shift hb hb' hK A ha P hp hc
  exact transfer_lower hb hb' A P K hd hs hm

namespace Network

/-- The forbidden-tree characterization using strict layer scores. -/
theorem learns_iff_layers (G : Network V) {p : ℝ} (hp : 1 / 2 < p)
    (hp' : p < 1) (o : V) :
    G.learns p ↔ ∀ K : ℕ, 0 < K → ∀ᶠ r : ℕ in atTop,
      ¬ G.obstruction r K (layerCover (1 - p) K) o := by
  have hb : 0 < 1 - p := sub_pos.mpr hp'
  have hb' : 1 - p < 1 := by linarith
  exact G.learns_iff_no_obstructions hp hp' o (layerCover (1 - p))
    (layerCover_sound hb hb') (layerCover_rich hb.le hb'.le)

end Network

/-! ## The graph invariant as an infimum of finite tree scores -/

/-- Cost of a cardinality layer at a finite set of sites. -/
def layerScore (A : Finset V) (K j : ℕ) : ℝ :=
  ((j : ℝ) - (K : ℝ) * Real.sqrt A.card) / (A.card : ℝ)

/-- A bound on a node's cost, expressed without any precision parameter.
Choosing the least eligible j minimizes this score. -/
def scoreCover (s : ℝ) (K : ℕ) : Cover V :=
  fun A P => ∃ j : ℕ, j ≤ A.card ∧ layerScore A K j ≤ s ∧
    1 / (K : ℝ) ≤ layer A P j

theorem scoreCover_mono {s t : ℝ} {K : ℕ} (hst : s ≤ t)
    (A : Finset V) (_ha : A.Nonempty) (P : Finset V → Prop) :
    scoreCover s K A P → scoreCover t K A P := by
  rintro ⟨j, hj, hs, hr⟩
  exact ⟨j, hj, hs.trans hst, hr⟩

theorem layer_to_score {b : ℝ} {K : ℕ} {A : Finset V} {P : Finset V → Prop}
    (ha : A.Nonempty) (hc : layerCover b K A P) :
    ∃ s : ℝ, s < b ∧ scoreCover s K A P := by
  obtain ⟨j, hj, hsize, hr⟩ := hc
  have hm : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
  refine ⟨layerScore A K j, ?_, j, hj, le_rfl, hr⟩
  apply (div_lt_iff₀ hm).mpr
  linarith only [hsize]

theorem score_to_layer {s b : ℝ} {K : ℕ} (hs : s < b)
    (A : Finset V) (ha : A.Nonempty) (P : Finset V → Prop) :
    scoreCover s K A P → layerCover b K A P := by
  rintro ⟨j, hj, hcost, hr⟩
  have hm : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
  have hlt := (div_lt_iff₀ hm).mp (lt_of_le_of_lt hcost hs)
  refine ⟨j, hj, ?_, hr⟩
  linarith only [hlt]

/-- Given a strict upper bound for each member of a finite family, there is
one strict upper bound that works for the entire family and the parent. -/
theorem finite_witness {ι : Type*} (I : Finset ι) {b d : ℝ} (hd : d < b)
    (P : ι → ℝ → Prop)
    (hmono : ∀ i s t, s ≤ t → P i s → P i t)
    (hex : ∀ i ∈ I, ∃ v : ℝ, v < b ∧ P i v) :
    ∃ t : ℝ, t < b ∧ d ≤ t ∧ ∀ i ∈ I, P i t := by
  induction I using Finset.induction_on with
  | empty => exact ⟨d, hd, le_rfl, by simp⟩
  | @insert a I ha ih =>
    obtain ⟨u, hu, hpu⟩ := hex a (Finset.mem_insert_self _ _)
    obtain ⟨v, hv, hdv, hpv⟩ := ih (fun i hi => hex i (Finset.mem_insert.mpr (Or.inr hi)))
    refine ⟨max u v, max_lt hu hv, hdv.trans (le_max_right _ _), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with he | hm
    · subst i
      exact hmono a u _ (le_max_left _ _) hpu
    · exact hmono i v _ (le_max_right _ _) (hpv i hm)

namespace Network

variable {r K : ℕ} {b : ℝ} {c c' : Cover V}

theorem WalkTree.change {G : Network V} {x : V} {D : Finset V}
    (ht : G.WalkTree r K c x D)
    (him : ∀ A : Finset V, A.Nonempty → ∀ P : Finset V → Prop, c A P → c' A P) :
    G.WalkTree r K c' x D := by
  induction ht with
  | leaf hd hs => exact WalkTree.leaf hd hs
  | @fork x I hn _ hc ih =>
    exact WalkTree.fork I hn ih (him _ (G.shell_nonempty r x) _ hc)

theorem obstruction_change (G : Network V) {o : V}
    (him : ∀ A : Finset V, A.Nonempty → ∀ P : Finset V → Prop, c A P → c' A P)
    (ho : G.obstruction r K c o) : G.obstruction r K c' o := by
  obtain ⟨I, hi, hc⟩ := ho
  exact ⟨I, fun D hd => (hi D hd).change him,
    him _ ⟨o, G.self_mem_ball r o⟩ _ hc⟩

theorem tree_to_score (G : Network V) {x : V} {D : Finset V}
    (ht : G.WalkTree r K (layerCover b K) x D) :
    ∃ s : ℝ, s < b ∧ G.WalkTree r K (scoreCover s K) x D := by
  induction ht with
  | leaf hd hs => exact ⟨b - 1, by linarith, WalkTree.leaf hd hs⟩
  | @fork x I hn _ hc ih =>
    obtain ⟨u, hu, huc⟩ := layer_to_score (G.shell_nonempty r x) hc
    obtain ⟨s, hs, hus, hchildren⟩ := finite_witness I hu
      (fun w z => G.WalkTree r K (scoreCover z K) w.1 w.2)
      (fun _ _ _ hvz hw => hw.change (scoreCover_mono hvz)) ih
    exact ⟨s, hs, WalkTree.fork I hn hchildren
      (scoreCover_mono hus _ (G.shell_nonempty r x) _ huc)⟩

/-- The set of feasible bounds on the maximum score of a finite tree. -/
def scoreSet (G : Network V) (o : V) (r K : ℕ) : Set ℝ :=
  {s | G.obstruction r K (scoreCover s K) o}

/-- The invariant is defined entirely by graph balls, finite demands and
counts of subsets. The precision is absent from its definition. -/
def graphNumber (G : Network V) (o : V) (r K : ℕ) : ℝ :=
  sInf (G.scoreSet o r K)

theorem obstruction_iff_score (G : Network V) (o : V) :
    G.obstruction r K (layerCover b K) o ↔
      ∃ s ∈ G.scoreSet o r K, s < b := by
  constructor
  · rintro ⟨I, hi, hc⟩
    have ha : (G.ball r o).Nonempty := ⟨o, G.self_mem_ball r o⟩
    obtain ⟨u, hu, huc⟩ := layer_to_score ha hc
    obtain ⟨s, hs, hus, hchildren⟩ := finite_witness I hu
      (fun D z => G.WalkTree r K (scoreCover z K) o D)
      (fun _ _ _ hvz hw => hw.change (scoreCover_mono hvz))
      (fun D hd => G.tree_to_score (hi D hd))
    exact ⟨s, ⟨I, hchildren, scoreCover_mono hus _ ha _ huc⟩, hs⟩
  · rintro ⟨s, hs, hsb⟩
    exact G.obstruction_change (score_to_layer hsb) hs

theorem scoreSet_nonempty (G : Network V) (o : V) (r : ℕ) (hK : 0 < K) :
    (G.scoreSet o r K).Nonempty := by
  let A := G.ball r o
  have hsize : (A.card + 1 - K) / 2 ≤ A.card := by omega
  obtain ⟨D, hd, hcard⟩ := subset_of_size A _ hsize
  have ht : G.WalkTree r K (scoreCover (layerScore A K A.card) K) o D :=
    WalkTree.leaf hd hcard
  have hhit : sourceHits {D} A := ⟨D, Finset.mem_singleton_self _, hd⟩
  have hk : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K from hK)
  refine ⟨layerScore A K A.card, {D}, ?_, A.card, le_rfl, le_rfl, ?_⟩
  · intro E he
    have he' := Finset.mem_singleton.mp he
    subst E
    exact ht
  · rw [full_layer A _ hhit]
    exact (div_le_one (zero_lt_one.trans_le hk)).mpr hk

theorem scoreSet_bddBelow (G : Network V) (o : V) (r K : ℕ) :
    BddBelow (G.scoreSet o r K) := by
  let A := G.ball r o
  refine ⟨layerScore A K 0, ?_⟩
  intro s hs
  change G.obstruction r K (scoreCover s K) o at hs
  obtain ⟨I, _, j, _, hcost, _⟩ := hs
  refine le_trans ?_ hcost
  unfold layerScore
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Nat.cast_zero]
  exact sub_le_sub (Nat.cast_nonneg j) le_rfl

theorem graphNumber_bound_iff (G : Network V) (o : V) (hK : 0 < K) :
    b ≤ G.graphNumber o r K ↔ ¬ G.obstruction r K (layerCover b K) o := by
  rw [G.obstruction_iff_score]
  unfold graphNumber
  constructor
  · intro h he
    obtain ⟨s, hs, hsb⟩ := he
    exact (not_le_of_gt hsb) (h.trans (csInf_le (G.scoreSet_bddBelow o r K) hs))
  · intro h
    apply le_csInf (G.scoreSet_nonempty o r hK)
    intro s hs
    exact le_of_not_gt (fun hsb => h ⟨s, hs, hsb⟩)

/-- The eventual lower bound on the precision-independent graph numbers. -/
def graphCondition (G : Network V) (p : ℝ) (o : V) : Prop :=
  ∀ K : ℕ, 0 < K → ∃ R : ℕ, ∀ r : ℕ, R ≤ r → 1 - p ≤ G.graphNumber o r K

theorem learns_iff_graphCondition (G : Network V) {p : ℝ}
    (hp : 1 / 2 < p) (hp' : p < 1) (o : V) :
    G.learns p ↔ G.graphCondition p o := by
  rw [G.learns_iff_layers hp hp' o]
  constructor
  · intro h K hK
    obtain ⟨R, hR⟩ := eventually_atTop.mp (h K hK)
    exact ⟨R, fun r hr => (G.graphNumber_bound_iff o hK).mpr (hR r hr)⟩
  · intro h K hK
    obtain ⟨R, hR⟩ := h K hK
    exact eventually_atTop.mpr ⟨R, fun r hr =>
      (G.graphNumber_bound_iff o hK).mp (hR r hr)⟩

/-- A graph that learns at an imperfect precision also learns at every
higher allowed precision, with the graph held fixed. -/
theorem learns_mono_precision (G : Network V) {p t : ℝ}
    (hp : 1 / 2 < p) (hpt : p ≤ t) (ht : t ≤ 1) (h : G.learns p) :
    G.learns t := by
  rcases ht.eq_or_lt with he | ht'
  · rw [he]
    exact G.learns_perfect
  · obtain ⟨e⟩ := G.countablyInfinite
    let o := e.symm 0
    have hg := (G.learns_iff_graphCondition hp (hpt.trans_lt ht') o).mp h
    apply (G.learns_iff_graphCondition (hp.trans_le hpt) ht' o).mpr
    intro K hK
    obtain ⟨R, hR⟩ := hg K hK
    refine ⟨R, fun r hr => le_trans ?_ (hR r hr)⟩
    linarith only [hpt]

end Network
end NetworkLearning
end



/-! ## Verification of the finite-dimensional Bayesian model

The economic primitives follow the July 2026 model in Sections 2 and 3,
Definition 1, of Olga Rospuskova, Omer Tamuz and Jake Zhang,
Local Global Games and Network Common Learning.

The threshold is applied once to H jointly with every immediate neighbor's
preceding event. The finite-dimensional laws suffice because the observation
and all the neighboring observation events use a single finite union of balls.
-/

noncomputable section

namespace NetworkLearning

variable {V : Type*}

inductive WorldState where
  | H
  | L

/-- The equiprobable state and the conditionally independent symmetric
signals on a finite set U. The selected subset contains exactly the L-signals. -/
def jointMass (p : ℝ) (U : Finset V)
    (E : WorldState → Finset V → Prop) : ℝ :=
  (1 / 2 : ℝ) * (mass (1 - p) U (E WorldState.H) + mass p U (E WorldState.L))

/-- Fixing the observed coordinates leaves the disjoint coordinates with
exactly their original product law, conditional on the state. -/
theorem mass_reveal (b : ℝ) {A B S : Finset V} (hd : Disjoint A B)
    (hs : S ⊆ A) (P : Finset V → Prop) :
    mass b (A ∪ B) (fun T => T ∩ A = S ∧ P T) =
      atom b A S * mass b B (fun R => P (S ∪ R)) := by
  rw [mass_disjoint_union b hd, Finset.sum_eq_single S]
  · have he : mass b B (fun R => (S ∪ R) ∩ A = S ∧ P (S ∪ R)) =
        mass b B (fun R => P (S ∪ R)) := by
      unfold mass
      apply Finset.sum_congr rfl
      intro R hr
      simp [recover_left hd hs (Finset.mem_powerset.mp hr)]
    rw [he]
  · intro T ht hne
    have he : mass b B (fun R => (T ∪ R) ∩ A = S ∧ P (T ∪ R)) = 0 := by
      unfold mass
      apply Finset.sum_eq_zero
      intro R hr
      simp [recover_left hd (Finset.mem_powerset.mp ht)
        (Finset.mem_powerset.mp hr), hne]
    rw [he, mul_zero]
  · intro hn
    exact False.elim (hn (Finset.mem_powerset.mpr hs))

/-- The unconditional probability of a labeled observation. -/
theorem observation_prior (p : ℝ) {A B S : Finset V} (hd : Disjoint A B)
    (hs : S ⊆ A) :
    jointMass p (A ∪ B) (fun _ T => T ∩ A = S) =
      (1 / 2 : ℝ) * (atom (1 - p) A S + atom p A S) := by
  have ho (b : ℝ) : mass b (A ∪ B) (fun T => T ∩ A = S) = atom b A S := by
    simpa only [and_true, mass_total, mul_one] using
      mass_reveal b hd hs (fun _ => True)
  rw [jointMass, ho (1 - p), ho p]

/-- Every observation is feasible at imperfect precision. At perfect
precision the all-H observation remains feasible. -/
theorem observation_prior_pos {p : ℝ} (hp : 1 / 2 < p) (hp' : p ≤ 1)
    {A B S : Finset V} (hd : Disjoint A B) (hs : S ⊆ A)
    (hsupport : p < 1 ∨ S = ∅) :
    0 < jointMass p (A ∪ B) (fun _ T => T ∩ A = S) := by
  rw [observation_prior p hd hs]
  have hp0 : 0 < p := by linarith
  have hh : 0 < atom (1 - p) A S := by
    unfold atom
    rw [show 1 - (1 - p) = p by ring]
    refine mul_pos ?_ (pow_pos hp0 _)
    rcases hsupport with h | h
    · exact pow_pos (sub_pos.mpr h) _
    · simp [h]
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hh
    (atom_nonneg hp0.le hp' A S))

/-- Bayes' rule for H jointly with an arbitrary event on the finite union.
The denominator is positive on the observations covered by the preceding lemma. -/
theorem conditional_high (p : ℝ) {A B S : Finset V} (hd : Disjoint A B)
    (hs : S ⊆ A) (P : Finset V → Prop) :
    jointMass p (A ∪ B) (fun θ T => θ = WorldState.H ∧ T ∩ A = S ∧ P T) /
      jointMass p (A ∪ B) (fun _ T => T ∩ A = S) =
      posterior p A S * mass (1 - p) B (fun R => P (S ∪ R)) := by
  have hh : mass (1 - p) (A ∪ B)
      (fun T => WorldState.H = WorldState.H ∧ T ∩ A = S ∧ P T) =
      atom (1 - p) A S * mass (1 - p) B (fun R => P (S ∪ R)) := by
    simpa using mass_reveal (1 - p) hd hs P
  have hl : mass p (A ∪ B)
      (fun T => WorldState.L = WorldState.H ∧ T ∩ A = S ∧ P T) = 0 := by
    have hn : WorldState.L ≠ WorldState.H := by
      intro h
      cases h
    simp [mass, hn]
  rw [observation_prior p hd hs, jointMass, hh, hl, add_zero,
    mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0), posterior]
  simp only [div_eq_mul_inv]
  ring

/-- The operator used throughout the proof is precisely the conditional
joint-event operator. Every neighbor reads its own restriction of the same
signal configuration. -/
theorem Network.step_iff_joint (G : Network V) (p q : ℝ) (r : ℕ)
    (F : Family V) (x : V) {S : Finset V} (hs : S ⊆ G.ball r x) :
    G.step p q r F x S ↔
      q ≤ jointMass p (G.ball r x ∪ G.shell r x)
          (fun θ T => θ = WorldState.H ∧ T ∩ G.ball r x = S ∧
            ∀ y ∈ G.neighbors x, F y (T ∩ G.ball r y)) /
        jointMass p (G.ball r x ∪ G.shell r x)
          (fun _ T => T ∩ G.ball r x = S) := by
  change (q ≤ posterior p (G.ball r x) S *
    mass (1 - p) (G.shell r x)
      (fun R => ∀ y ∈ G.neighbors x, F y ((S ∪ R) ∩ G.ball r y))) ↔ _
  rw [conditional_high p (G.ball_shell_disjoint r x) hs
    (fun T => ∀ y ∈ G.neighbors x, F y (T ∩ G.ball r y))]

end NetworkLearning
end

/-- Network common learning at every allowed fixed precision. For imperfect
signals the exact criterion is the eventual lower bound on the graph numbers
at any chosen origin. These numbers use only finite balls, walks, demands and
subset counts. Equality is included in the eventual lower bound. Perfect
signals give learning on every network. -/
theorem resolution {V : Type*} (G : NetworkLearning.Network V)
    (p : ℝ) (hp : 1 / 2 < p) (hp' : p ≤ 1) (o : V) :
    G.learns p ↔ p = 1 ∨ (p < 1 ∧ ∀ K : ℕ, 0 < K →
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r → 1 - p ≤ G.graphNumber o r K) := by
  rcases hp'.eq_or_lt with he | hlt
  · subst p
    exact ⟨fun _ => Or.inl rfl, fun _ => G.learns_perfect⟩
  · have h := G.learns_iff_graphCondition hp hlt o
    constructor
    · intro hl
      exact Or.inr ⟨hlt, h.mp hl⟩
    · rintro (he | ⟨_, hg⟩)
      · exact False.elim (hlt.ne he)
      · exact h.mpr hg

#print axioms resolution
