
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators Classical

noncomputable section

namespace Leakage

variable {X Y : Type} [Fintype X]

/-- Unnormalized weight of an event in a finite sample space. -/
def mass (w : X → ℝ) (P : X → Prop) : ℝ :=
  ∑ x, if P x then w x else 0

/-- Weight of the observations producing a particular letter. -/
def fiber (w : X → ℝ) (f : X → Y) (y : Y) : ℝ :=
  mass w (fun x => f x = y)

lemma sum_fiber_mul [Fintype Y] (w : X → ℝ) (f : X → Y) (g : Y → ℝ) :
    (∑ y, fiber w f y * g y) = ∑ x, w x * g (f x) := by
  unfold fiber mass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

lemma sum_fiber [Fintype Y] (w : X → ℝ) (f : X → Y) :
    (∑ y, fiber w f y) = ∑ x, w x := by
  simpa using (sum_fiber_mul w f (fun _ => 1))

/-- Two independent samples from an unnormalized binary marginal agree
    with weight at least half the square of its total weight. -/
lemma binary_collision [Fintype Y] (w : X → ℝ) (f : X → Y)
    (hY : Fintype.card Y ≤ 2) :
    (∑ x, w x) ^ 2 ≤ 2 * ∑ x, w x * fiber w f (f x) := by
  let q := ∑ x, w x
  have hc : (Fintype.card Y : ℝ) ≤ 2 := by exact_mod_cast hY
  have h : (∑ y, (4 * q) * fiber w f y) ≤
      ∑ y, (q ^ 2 + 4 * (fiber w f y * fiber w f y)) := by
    refine Finset.sum_le_sum ?_
    intro y _
    nlinarith [sq_nonneg (q - 2 * fiber w f y)]
  rw [← Finset.mul_sum, sum_fiber, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, sum_fiber_mul w f (fiber w f)] at h
  dsimp [q] at h
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (∑ x, w x))]

/-- Coordinatewise collision bound, allowing a different alphabet at
    every vertex and arbitrary correlations between coordinates. -/
lemma binary_collision_sum {V : Type} [Fintype V]
    {A : V → Type} [∀ v, Fintype (A v)]
    (w : X → ℝ) (z : ∀ v, X → A v)
    (hA : ∀ v, Fintype.card (A v) ≤ 2) :
    (Fintype.card V : ℝ) * (∑ x, w x) ^ 2 ≤
      2 * ∑ x, w x * ∑ v, fiber w (z v) (z v x) := by
  have h : (∑ _v : V, (∑ x, w x) ^ 2) ≤
      ∑ v : V, 2 * ∑ x, w x * fiber w (z v) (z v x) := by
    exact Finset.sum_le_sum fun v _ => binary_collision w (z v) (hA v)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_comm] at h
  simpa only [Finset.mul_sum] using h

/-- In a triangle the number of matching vertices is at most one plus
    the number of edges with two matching endpoints. -/
lemma triple_matches (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (P Q R : X → Prop) :
    mass w P + mass w Q + mass w R ≤
      (∑ x, w x) + mass w (fun x => P x ∧ Q x) +
        mass w (fun x => Q x ∧ R x) + mass w (fun x => R x ∧ P x) := by
  unfold mass
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> by_cases hr : R x <;>
    simp [hp, hq, hr] <;> linarith [hw x]




/-- Restrict a weight to an event without renormalizing. -/
def cut (w : X → ℝ) (P : X → Prop) (x : X) : ℝ :=
  if P x then w x else 0

omit [Fintype X] in
lemma cut_nonneg {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (P : X → Prop) (x : X) : 0 ≤ cut w P x := by
  by_cases h : P x <;> simp [cut, h, hw x]

lemma mass_nonneg {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (P : X → Prop) : 0 ≤ mass w P := by
  unfold mass
  exact Finset.sum_nonneg fun x _ => cut_nonneg hw P x

lemma mass_mono {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {P Q : X → Prop} (h : ∀ x, P x → Q x) : mass w P ≤ mass w Q := by
  unfold mass
  refine Finset.sum_le_sum ?_
  intro x _
  by_cases hp : P x
  · simp [hp, h x hp]
  · by_cases hq : Q x <;> simp [hp, hq, hw x]

lemma mass_cut (w : X → ℝ) (P Q : X → Prop) :
    mass (cut w P) Q = mass w (fun x => P x ∧ Q x) := by
  unfold mass
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [cut, hp, hq]

/-- Summing the triangle inequality along an order-three permutation.
    Each vertex and each directed edge occurs three times. -/
lemma cycle_bound {V : Type} [Fintype V] {A : V → Type}
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (z : ∀ v, X → A v)
    (x : X) (e : V ≃ V) (he : ∀ v, e (e (e v)) = v)
    {α H : ℝ} (ha : 0 ≤ α)
    (h : ∀ v, α * mass w (fun y =>
      z v y = z v x ∧ z (e v) y = z (e v) x) ≤ H) :
    3 * α * (∑ v, fiber w (z v) (z v x)) ≤
      (Fintype.card V : ℝ) * (α * (∑ y, w y) + 3 * H) := by
  let F : V → ℝ := fun v => fiber w (z v) (z v x)
  have local_bound (v : V) :
      α * (F v + F (e v) + F (e (e v))) ≤ α * (∑ y, w y) + 3 * H := by
    have h3 := h (e (e v))
    rw [he v] at h3
    have hm := triple_matches w hw
      (fun y => z v y = z v x)
      (fun y => z (e v) y = z (e v) x)
      (fun y => z (e (e v)) y = z (e (e v)) x)
    dsimp only [F, fiber]
    linarith only [mul_le_mul_of_nonneg_left hm ha, h v, h (e v), h3]
  have htot : (∑ v, α * (F v + F (e v) + F (e (e v)))) ≤
      ∑ _v : V, (α * (∑ y, w y) + 3 * H) :=
    Finset.sum_le_sum fun v _ => local_bound v
  have h2 : (∑ v, F (e (e v))) = ∑ v, F (e v) :=
    Equiv.sum_comp e (fun v => F (e v))
  have h1 : (∑ v, F (e v)) = ∑ v, F v := Equiv.sum_comp e F
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    h2, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  change 3 * α * (∑ v, F v) ≤ _
  linarith only [htot]

/-- The winning permutation may depend arbitrarily on the first sample.
    No independence between the coordinates of a single sample is used. -/
lemma selected_collision_bound {V : Type} [Fintype V] [Nonempty V]
    {A : V → Type} [∀ v, Fintype (A v)]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (z : ∀ v, X → A v)
    (hA : ∀ v, Fintype.card (A v) ≤ 2)
    {α H : ℝ} (ha : 0 ≤ α) (hH : 0 ≤ H)
    (hwin : ∀ x, 0 < w x → ∃ e : V ≃ V,
      (∀ v, e (e (e v)) = v) ∧
      ∀ v, α * mass w (fun y =>
        z v y = z v x ∧ z (e v) y = z (e v) x) ≤ H) :
    α * (∑ x, w x) ≤ 6 * H := by
  let q : ℝ := ∑ x, w x
  let r : ℝ := Fintype.card V
  let F : X → ℝ := fun x => ∑ v, fiber w (z v) (z v x)
  have hr : 0 < r := by
    dsimp only [r]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hq : 0 ≤ q := Finset.sum_nonneg fun x _ => hw x
  rcases hq.eq_or_lt with hzero | hpos
  · change α * q ≤ 6 * H
    rw [← hzero, mul_zero]
    exact mul_nonneg (by norm_num) hH
  have hi (x : X) :
      3 * α * (w x * F x) ≤ w x * (r * (α * q + 3 * H)) := by
    rcases (hw x).eq_or_lt with hzero | hx
    · simp [← hzero]
    obtain ⟨e, he, h⟩ := hwin x hx
    have hk : 3 * α * F x ≤ r * (α * q + 3 * H) :=
      cycle_bound w hw z x e he ha h
    rw [mul_left_comm (3 * α) (w x) (F x)]
    exact mul_le_mul_of_nonneg_left hk (hw x)
  have htot : (∑ x, 3 * α * (w x * F x)) ≤
      ∑ x, w x * (r * (α * q + 3 * H)) :=
    Finset.sum_le_sum fun x _ => hi x
  rw [← Finset.mul_sum, ← Finset.sum_mul] at htot
  have hu : 3 * α * (∑ x, w x * F x) ≤ q * (r * (α * q + 3 * H)) := htot
  have hb : r * q ^ 2 ≤ 2 * ∑ x, w x * F x := binary_collision_sum w z hA
  change α * q ≤ 6 * H
  apply le_of_mul_le_mul_left _ (mul_pos hr hpos)
  linarith only [mul_le_mul_of_nonneg_left hb ha, hu]

/-- A target sees the full target tuple and two auxiliary letters. -/
def pairCell {T V : Type} {A : V → Type}
    (M : X → T) (z : ∀ v, X → A v) (x : X) (u v : V) (y : X) : Prop :=
  M y = M x ∧ z u y = z u x ∧ z v y = z v x

/-- Charge all successful state-zero profiles to the state-one mass of
    their respective target tuples. The posterior inequalities concern
    complete observation cells, including unsuccessful profiles. -/
lemma charge_success {T V : Type} [Fintype T] [Fintype V] [Nonempty V]
    {A : V → Type} [∀ v, Fintype (A v)]
    (w₀ w₁ : X → ℝ) (hw₀ : ∀ x, 0 ≤ w₀ x) (hw₁ : ∀ x, 0 ≤ w₁ x)
    (M : X → T) (z : ∀ v, X → A v) (W : X → Prop)
    (hA : ∀ v, Fintype.card (A v) ≤ 2)
    {α : ℝ} (ha : 0 ≤ α)
    (hwin : ∀ x, W x → ∃ e : V ≃ V,
      (∀ v, e (e (e v)) = v) ∧
      ∀ v, α * mass w₀ (pairCell M z x v (e v)) ≤
        mass w₁ (pairCell M z x v (e v))) :
    α * mass w₀ W ≤ 6 * (∑ x, w₁ x) := by
  let a : X → ℝ := cut w₀ W
  have hk (t : T) : α * fiber a M t ≤ 6 * fiber w₁ M t := by
    let w : X → ℝ := cut a (fun y => M y = t)
    have hw : ∀ x, 0 ≤ w x := cut_nonneg (cut_nonneg hw₀ W) (fun y => M y = t)
    change α * (∑ x, w x) ≤ 6 * fiber w₁ M t
    refine selected_collision_bound w hw z hA ha
      (mass_nonneg hw₁ (fun y => M y = t)) ?_
    intro x hx
    have ht : M x = t := by
      by_contra h
      simp [w, cut, h] at hx
    have hW : W x := by
      by_contra h
      simp [w, a, cut, h] at hx
    obtain ⟨e, he, h⟩ := hwin x hW
    refine ⟨e, he, ?_⟩
    intro v
    have sub0 : mass w (fun y =>
        z v y = z v x ∧ z (e v) y = z (e v) x) ≤
        mass w₀ (pairCell M z x v (e v)) := by
      dsimp only [w, a]
      rw [mass_cut, mass_cut]
      apply mass_mono hw₀
      intro y hy
      exact ⟨hy.2.1.trans ht.symm, hy.2.2⟩
    have sub1 : mass w₁ (pairCell M z x v (e v)) ≤ fiber w₁ M t := by
      unfold fiber
      apply mass_mono hw₁
      intro y hy
      exact hy.1.trans ht
    exact (mul_le_mul_of_nonneg_left sub0 ha).trans ((h v).trans sub1)
  have ht : (∑ t, α * fiber a M t) ≤ ∑ t, 6 * fiber w₁ M t :=
    Finset.sum_le_sum fun t _ => hk t
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_fiber, sum_fiber] at ht
  exact ht

/-! The finite economic model. A scheme uses a finite space of atoms
with two laws and arbitrary receiver-specific maps to finite alphabets.
This permits every joint law of original letters by taking the atoms to
be message profiles. Multiple atoms may also give the same profile. -/

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nn : ∀ x, 0 ≤ w x
  total : (∑ x, w x) = 1

def Law.avg (p : Law X) (u : X → ℝ) : ℝ := ∑ x, p.w x * u x

lemma Law.avg_le (p : Law X) (u : X → ℝ) (c : ℝ) (h : ∀ x, u x ≤ c) :
    p.avg u ≤ c := by
  calc
    p.avg u ≤ ∑ x, p.w x * c :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nn x)
    _ = c := by rw [← Finset.sum_mul, p.total, one_mul]

def unitLaw : Law Unit where
  w := fun _ => 1
  nn := fun _ => zero_le_one
  total := by simp

structure Scheme (N : Type) where
  Ω : Type
  [finiteΩ : Fintype Ω]
  letters : N → Type
  [finiteLetters : ∀ i, Fintype (letters i)]
  send : ∀ i, Ω → letters i
  low : Law Ω
  high : Law Ω

attribute [instance] Scheme.finiteΩ Scheme.finiteLetters

variable {N : Type}

def Scheme.fits (s : Scheme N) (b : ℕ) : Prop :=
  ∀ i, Fintype.card (s.letters i) ≤ b

def silent (N : Type) : Scheme N where
  Ω := Unit
  letters := fun _ => Unit
  send := fun _ _ => ()
  low := unitLaw
  high := unitLaw

/-- A finite graph draw is independent of the state and private messages.
    Its incoming sets specify the original messages revealed to each receiver. -/
structure Problem (N : Type) where
  prior : ℝ
  prior_pos : 0 < prior
  prior_lt : prior < 1
  threshold : N → ℝ
  threshold_nn : ∀ i, 0 ≤ threshold i
  threshold_le : ∀ i, threshold i ≤ 1 - prior
  G : Type
  [finiteG : Fintype G]
  graphLaw : Law G
  incoming : G → N → Set N
  noLoop : ∀ g i, i ∉ incoming g i
  value : Set N → ℝ
  mono : Monotone value
  empty : value ∅ = 0

attribute [instance] Problem.finiteG

/-- The receiver's own message and the original letters of its incoming
    neighbors agree. No realized actions or forwarded messages appear. -/
def Problem.messageCell (I : Problem N) (s : Scheme N)
    (i : N) (g : I.G) (x y : s.Ω) : Prop :=
  s.send i y = s.send i x ∧
    ∀ j ∈ I.incoming g i, s.send j y = s.send j x

/-- Independence factors the observation likelihood into the probability
    of the observed neighbor identities and the probability of the letters. -/
def Problem.likelihood (I : Problem N) (s : Scheme N)
    (i : N) (g : I.G) (x : s.Ω) (w : s.Ω → ℝ) : ℝ :=
  mass I.graphLaw.w (fun g' => I.incoming g' i = I.incoming g i) *
    mass w (I.messageCell s i g x)

/-- Cross-multiplied posterior test, with adoption at ties. Null
    observations are assigned adoption and have zero expected weight. -/
def Problem.adopters (I : Problem N) (s : Scheme N)
    (g : I.G) (x : s.Ω) : Set N :=
  {i | (1 - I.prior) * I.likelihood s i g x s.low.w ≤
    I.threshold i * ((1 - I.prior) * I.likelihood s i g x s.low.w +
      I.prior * I.likelihood s i g x s.high.w)}

lemma Problem.posterior_rule (I : Problem N) (s : Scheme N)
    (g : I.G) (x : s.Ω) (i : N)
    (hp : 0 < (1 - I.prior) * I.likelihood s i g x s.low.w +
      I.prior * I.likelihood s i g x s.high.w) :
    i ∈ I.adopters s g x ↔
      ((1 - I.prior) * I.likelihood s i g x s.low.w) /
        ((1 - I.prior) * I.likelihood s i g x s.low.w +
          I.prior * I.likelihood s i g x s.high.w) ≤ I.threshold i := by
  exact (div_le_iff₀ hp).symm

def Problem.statePay (I : Problem N) (s : Scheme N) (p : Law s.Ω) : ℝ :=
  I.graphLaw.avg (fun g => p.avg (fun x => I.value (I.adopters s g x)))

def Problem.pay (I : Problem N) (s : Scheme N) : ℝ :=
  (1 - I.prior) * I.statePay s s.low + I.prior * I.statePay s s.high

def Problem.U (I : Problem N) (b : ℕ) : ℝ :=
  sSup {u : ℝ | ∃ s : Scheme N, s.fits b ∧ I.pay s = u}

def Problem.Ustar (I : Problem N) : ℝ :=
  sSup {u : ℝ | ∃ s : Scheme N, I.pay s = u}

lemma Problem.statePay_le (I : Problem N) (s : Scheme N) (p : Law s.Ω) :
    I.statePay s p ≤ I.value Set.univ := by
  unfold statePay
  apply Law.avg_le
  intro g
  apply Law.avg_le
  intro x
  exact I.mono (Set.subset_univ _)

lemma Problem.pay_le (I : Problem N) (s : Scheme N) :
    I.pay s ≤ I.value Set.univ := by
  unfold pay
  have hl := mul_le_mul_of_nonneg_left (I.statePay_le s s.low)
    (sub_nonneg.mpr I.prior_lt.le)
  have hh := mul_le_mul_of_nonneg_left (I.statePay_le s s.high) I.prior_pos.le
  linarith only [hl, hh]

lemma Problem.le_Ustar (I : Problem N) (s : Scheme N) : I.pay s ≤ I.Ustar := by
  unfold Ustar
  refine le_csSup ?_ ⟨s, rfl⟩
  refine ⟨I.value Set.univ, ?_⟩
  rintro u ⟨t, rfl⟩
  exact I.pay_le t

lemma Problem.U_two_le (I : Problem N) (C : ℝ)
    (h : ∀ s : Scheme N, s.fits 2 → I.pay s ≤ C) : I.U 2 ≤ C := by
  unfold U
  apply csSup_le
  · refine ⟨I.pay (silent N), silent N, ?_, rfl⟩
    intro i
    change Fintype.card Unit ≤ 2
    simp
  · rintro u ⟨s, hs, rfl⟩
    exact h s hs

/-! A ternary grid with one direction per coordinate. The permutation at
coordinate j rotates every other coordinate, keeping j fixed. -/

namespace Grid

abbrev Vertex (D : Type) := D → Fin 3

def rotate (a : Fin 3) : Fin 3 := if a = 0 then 1 else if a = 1 then 2 else 0

lemma rotate_ne : ∀ a : Fin 3, rotate a ≠ a := by decide

lemma rotate_three : ∀ a : Fin 3, rotate (rotate (rotate a)) = a := by decide

variable {D : Type}

def shift (j : D) (v : Vertex D) (k : D) : Fin 3 :=
  if k = j then v k else rotate (v k)

lemma shift_three (j : D) (v : Vertex D) :
    shift j (shift j (shift j v)) = v := by
  funext k
  by_cases h : k = j <;> simp [shift, h, rotate_three]

def turn (j : D) : Vertex D ≃ Vertex D where
  toFun := shift j
  invFun := fun v => shift j (shift j v)
  left_inv := shift_three j
  right_inv := shift_three j

lemma turn_three (j : D) (v : Vertex D) :
    turn j (turn j (turn j v)) = v := shift_three j v

lemma turn_agree (j k : D) (v : Vertex D) :
    (turn j v) k = v k ↔ k = j := by
  change shift j v k = v k ↔ k = j
  by_cases h : k = j <;> simp [shift, h, rotate_ne]

end Grid




/-- In particular, any two joint laws on the original message profiles
    are schemes in the finite-atom representation. -/
def schemeOfLaws [Fintype N] (A : N → Type) [∀ i, Fintype (A i)]
    (p₀ p₁ : Law (∀ i, A i)) : Scheme N where
  Ω := ∀ i, A i
  letters := A
  send := fun i x => x i
  low := p₀
  high := p₁

lemma card_real_pos (A : Type) [Fintype A] [Nonempty A] :
    0 < (Fintype.card A : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)

lemma mass_point (w : X → ℝ) (a : X) : mass w (fun x => x = a) = w a := by
  unfold mass
  rw [Finset.sum_eq_single a]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

lemma Law.mass_le_one (p : Law X) (P : X → Prop) : mass p.w P ≤ 1 := by
  calc
    mass p.w P ≤ ∑ x, p.w x := by
      unfold mass
      refine Finset.sum_le_sum ?_
      intro x _
      by_cases hx : P x <;> simp [hx, p.nn x]
    _ = 1 := p.total

lemma Law.mass_all (p : Law X) (P : X → Prop) (h : ∀ x, P x) :
    mass p.w P = 1 := by
  simp [mass, h, p.total]

lemma unit_avg (f : Unit → ℝ) : unitLaw.avg f = f () := by
  simp [Law.avg, unitLaw]

/-- Push a uniform finite draw through an arbitrary map. -/
def Law.uniformImage {A B : Type} [Fintype A] [Nonempty A] [Fintype B]
    (f : A → B) : Law B where
  w := fiber (fun _ : A => 1 / (Fintype.card A : ℝ)) f
  nn := fun y => mass_nonneg
    (fun _ : A => (div_pos zero_lt_one (card_real_pos A)).le) (fun x => f x = y)
  total := by
    rw [sum_fiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_div_assoc, mul_one, div_self (card_real_pos A).ne']

lemma Law.uniformImage_mass {A B : Type} [Fintype A] [Nonempty A] [Fintype B]
    (f : A → B) (P : B → Prop) :
    mass (Law.uniformImage f).w P =
      mass (fun _ : A => 1 / (Fintype.card A : ℝ)) (fun x => P (f x)) := by
  have h := sum_fiber_mul (fun _ : A => 1 / (Fintype.card A : ℝ)) f
    (fun y => if P y then (1 : ℝ) else 0)
  simpa only [Law.uniformImage, mass, mul_ite, mul_one, mul_zero] using h

lemma Problem.le_U (I : Problem N) (s : Scheme N) {b : ℕ} (hb : s.fits b) :
    I.pay s ≤ I.U b := by
  unfold U
  refine le_csSup ?_ ⟨s, hb, rfl⟩
  refine ⟨I.value Set.univ, ?_⟩
  rintro u ⟨t, _, rfl⟩
  exact I.pay_le t

lemma Problem.Ustar_le (I : Problem N) : I.Ustar ≤ I.value Set.univ := by
  unfold Ustar
  apply csSup_le
  · exact ⟨I.pay (silent N), silent N, rfl⟩
  · rintro u ⟨s, rfl⟩
    exact I.pay_le s

lemma Problem.U_le_star (I : Problem N) {b : ℕ} (hb : 1 ≤ b) :
    I.U b ≤ I.Ustar := by
  unfold U
  apply csSup_le
  · refine ⟨I.pay (silent N), silent N, ?_, rfl⟩
    intro i
    change Fintype.card Unit ≤ b
    simpa using hb
  · rintro u ⟨s, _, rfl⟩
    exact I.le_Ustar s

namespace Grid

abbrev Target (D : Type) := D × Vertex D
abbrev Receiver (D : Type) := Vertex D ⊕ Target D

variable {D : Type} {a : ℝ}

/-- All other target letters leak to each target, along with the two
    auxiliary endpoint letters. Auxiliary receivers have no incoming arcs. -/
def neighbors : Receiver D → Set (Receiver D)
  | .inl _ => ∅
  | .inr t => {i | i ≠ Sum.inr t ∧
      ((∃ u : Target D, i = Sum.inr u) ∨
        i = Sum.inl t.2 ∨ i = Sum.inl (turn t.1 t.2))}

lemma no_self (i : Receiver D) : i ∉ neighbors i := by
  cases i <;> simp [neighbors]

/-- A whole direction of adopting targets earns one. -/
def wins (S : Set (Receiver D)) : Prop :=
  ∃ j : D, ∀ v : Vertex D, Sum.inr (j, v) ∈ S

def prize (S : Set (Receiver D)) : ℝ := if wins S then 1 else 0

lemma prize_mono : Monotone (prize (D := D)) := by
  intro S T hST
  by_cases hs : wins S
  · have ht : wins T := by
      obtain ⟨j, hj⟩ := hs
      exact ⟨j, fun v => hST (hj v)⟩
    simp [prize, hs, ht]
  · by_cases ht : wins T <;> simp [prize, hs, ht]

lemma prize_empty : prize (∅ : Set (Receiver D)) = 0 := by
  have h : ¬ wins (∅ : Set (Receiver D)) := by
    rintro ⟨j, hj⟩
    exact hj (fun _ => 0)
  simp [prize, h]

lemma rate_pos (ha : 1 ≤ a) : 0 < 1 / (a + 1) :=
  div_pos zero_lt_one (by linarith)

lemma rate_half (ha : 1 ≤ a) : 1 / (a + 1) ≤ (1 : ℝ) / 2 := by
  apply (div_le_iff₀ (by linarith : 0 < a + 1)).mpr
  linarith

lemma rate_identity (ha : 1 ≤ a) :
    1 - 1 / (a + 1) = 1 / (a + 1) * a := by
  have hp : 0 < a + 1 := by linarith
  have h := div_mul_cancel₀ (1 : ℝ) hp.ne'
  rw [mul_add, mul_one] at h
  linarith only [h]

/-- The prior is 1/(a+1), so the common threshold 1/2 is feasible
    and gives likelihood test a times the low mass ≤ the high mass. -/
def game (D : Type) (ha : 1 ≤ a) : Problem (Receiver D) where
  prior := 1 / (a + 1)
  prior_pos := rate_pos ha
  prior_lt := by linarith only [rate_half ha]
  threshold := fun _ => 1 / 2
  threshold_nn := fun _ => by norm_num
  threshold_le := fun _ => by linarith only [rate_half ha]
  G := Unit
  graphLaw := unitLaw
  incoming := fun _ => neighbors
  noLoop := fun _ i => no_self i
  value := prize
  mono := prize_mono
  empty := prize_empty

lemma half_test (ha : 1 ≤ a) (u v : ℝ) :
    (1 - 1 / (a + 1)) * u ≤
      (1 / 2 : ℝ) * ((1 - 1 / (a + 1)) * u + 1 / (a + 1) * v) ↔
      a * u ≤ v := by
  rw [rate_identity ha]
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ (rate_pos ha)
    linarith only [h]
  · intro h
    linarith only [mul_le_mul_of_nonneg_left h (rate_pos ha).le]

def targetTuple (s : Scheme (Receiver D)) (x : s.Ω) :
    ∀ t : Target D, s.letters (Sum.inr t) :=
  fun t => s.send (Sum.inr t) x

def targetView (s : Scheme (Receiver D)) (x : s.Ω) (j : D) (v : Vertex D) :
    s.Ω → Prop :=
  pairCell (A := fun u : Vertex D => s.letters (Sum.inl u))
    (targetTuple s) (fun u => s.send (Sum.inl u)) x v (turn j v)

/-- The own letter supplies the missing entry of the full target tuple.
    The equivalence holds for every scheme, including correlated ones. -/
lemma message_cell (ha : 1 ≤ a) (s : Scheme (Receiver D))
    (x : s.Ω) (j : D) (v : Vertex D) :
    (game D ha).messageCell s (Sum.inr (j, v)) () x = targetView s x j v := by
  funext y
  apply propext
  constructor
  · rintro ⟨hown, hseen⟩
    refine ⟨?_, ?_, ?_⟩
    · funext t
      by_cases ht : t = (j, v)
      · subst t
        exact hown
      · refine hseen (Sum.inr t) ?_
        exact ⟨by simp [ht], Or.inl ⟨t, rfl⟩⟩
    · refine hseen (Sum.inl v) ?_
      exact ⟨by simp, Or.inr (Or.inl rfl)⟩
    · refine hseen (Sum.inl (turn j v)) ?_
      exact ⟨by simp, Or.inr (Or.inr rfl)⟩
  · rintro ⟨ht, hu, hv⟩
    refine ⟨congrFun ht (j, v), ?_⟩
    intro i hi
    rcases hi.2 with ⟨t, rfl⟩ | rfl | rfl
    · exact congrFun ht t
    · exact hu
    · exact hv

lemma target_likelihood (ha : 1 ≤ a) (s : Scheme (Receiver D))
    (x : s.Ω) (j : D) (v : Vertex D) (w : s.Ω → ℝ) :
    (game D ha).likelihood s (Sum.inr (j, v)) () x w =
      mass w (targetView s x j v) := by
  unfold Problem.likelihood
  rw [message_cell ha s x j v]
  have hg := (game D ha).graphLaw.mass_all
    (fun g => (game D ha).incoming g (Sum.inr (j, v)) =
      (game D ha).incoming () (Sum.inr (j, v))) (fun _ => rfl)
  exact (congrArg (fun r : ℝ => r * mass w (targetView s x j v)) hg).trans
    (one_mul _)

lemma target_rule (ha : 1 ≤ a) (s : Scheme (Receiver D))
    (x : s.Ω) (j : D) (v : Vertex D) :
    Sum.inr (j, v) ∈ (game D ha).adopters s () x ↔
      a * mass s.low.w (targetView s x j v) ≤ mass s.high.w (targetView s x j v) := by
  simp only [Problem.adopters, Set.mem_ofPred_eq, target_likelihood]
  exact half_test ha _ _

lemma state_mass (ha : 1 ≤ a) (s : Scheme (Receiver D)) (p : Law s.Ω) :
    (game D ha).statePay s p =
      mass p.w (fun x => wins ((game D ha).adopters s () x)) := by
  change unitLaw.avg (fun g : Unit => p.avg (fun x =>
    prize ((game D ha).adopters s g x))) = _
  rw [unit_avg]
  simp only [Law.avg, prize, mass, mul_ite, mul_one, mul_zero]

/-- The binary collision argument applies after conditioning on the
    complete tuple of actual target messages. -/
lemma binary_state_zero [Fintype D] (ha : 1 ≤ a)
    (s : Scheme (Receiver D)) (hs : s.fits 2) :
    a * (game D ha).statePay s s.low ≤ 6 := by
  let W : s.Ω → Prop := fun x => wins ((game D ha).adopters s () x)
  let _ : Nonempty (Vertex D) := ⟨fun _ => 0⟩
  have hW : a * mass s.low.w W ≤ 6 * (∑ x, s.high.w x) := by
    refine charge_success (A := fun v : Vertex D => s.letters (Sum.inl v))
      s.low.w s.high.w s.low.nn s.high.nn (targetTuple s)
      (fun v => s.send (Sum.inl v)) W (fun v => hs (Sum.inl v))
      (by linarith only [ha]) ?_
    intro x hx
    obtain ⟨j, hj⟩ := hx
    refine ⟨turn j, turn_three j, ?_⟩
    intro v
    exact (target_rule ha s x j v).mp (hj v)
  rw [s.high.total, mul_one] at hW
  rw [state_mass]
  exact hW

lemma binary_upper [Fintype D] (ha : 1 ≤ a) :
    (game D ha).U 2 ≤ 7 * (1 / (a + 1)) := by
  apply Problem.U_two_le
  intro s hs
  have hl := binary_state_zero ha s hs
  have hh : (game D ha).statePay s s.high ≤ 1 := by
    rw [state_mass]
    exact s.high.mass_le_one _
  unfold Problem.pay
  change (1 - 1 / (a + 1)) * (game D ha).statePay s s.low +
    1 / (a + 1) * (game D ha).statePay s s.high ≤ _
  rw [rate_identity ha, mul_assoc, ← mul_add, mul_comm (7 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hl, hh]) (rate_pos ha).le

/-! A three-letter scheme. The two state laws have disjoint sets of
atoms. In state zero a uniform direction k sends each vertex its kth
coordinate. In state one a uniform common ternary letter is sent.
The coordinate unchanged by turn j is precisely j. -/

def shade (v : Vertex D) : D ⊕ Fin 3 → Fin 3
  | .inl k => v k
  | .inr c => c

def letter (i : Receiver D) (x : D ⊕ Fin 3) : Fin 3 :=
  match i with
  | .inl v => shade v x
  | .inr _ => 0

def three (D : Type) [Fintype D] [Nonempty D] : Scheme (Receiver D) where
  Ω := D ⊕ Fin 3
  letters := fun _ => Fin 3
  send := letter
  low := Law.uniformImage (fun j : D => (Sum.inl j : D ⊕ Fin 3))
  high := Law.uniformImage (fun c : Fin 3 => (Sum.inr c : D ⊕ Fin 3))

lemma three_fits (D : Type) [Fintype D] [Nonempty D] : (three D).fits 3 := by
  intro i
  change Fintype.card (Fin 3) ≤ 3
  simp

variable [Fintype D] [Nonempty D]

lemma three_view (x y : D ⊕ Fin 3) (j : D) (v : Vertex D) :
    targetView (three D) x j v y ↔
      shade v y = shade v x ∧ shade (turn j v) y = shade (turn j v) x := by
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    funext t
    rfl

/-- An agreeing observation in state zero is possible only for draw j. -/
lemma low_mass (x : D ⊕ Fin 3) (j : D) (v : Vertex D)
    (he : shade (turn j v) x = shade v x) :
    mass (three D).low.w (targetView (three D) x j v) ≤
      1 / (Fintype.card D : ℝ) := by
  let P : D ⊕ Fin 3 → Prop := targetView (three D) x j v
  let w : D → ℝ := fun _ => 1 / (Fintype.card D : ℝ)
  calc
    mass (three D).low.w (targetView (three D) x j v) =
        mass w (fun k => P (Sum.inl k)) :=
      Law.uniformImage_mass (fun k : D => (Sum.inl k : D ⊕ Fin 3)) P
    _ ≤ mass w (fun k => k = j) := by
      refine mass_mono (w := w) (fun _ => (div_pos zero_lt_one (card_real_pos D)).le) ?_
      intro k hk
      obtain ⟨h₁, h₂⟩ := (three_view x (Sum.inl k) j v).mp hk
      exact (turn_agree j k v).mp (h₂.trans (he.trans h₁.symm))
    _ = _ := mass_point w j

/-- Every agreeing observation contains the corresponding common-letter
    atom of state one. -/
lemma high_mass (x : D ⊕ Fin 3) (j : D) (v : Vertex D)
    (he : shade (turn j v) x = shade v x) :
    (1 : ℝ) / 3 ≤ mass (three D).high.w (targetView (three D) x j v) := by
  let P : D ⊕ Fin 3 → Prop := targetView (three D) x j v
  let w : Fin 3 → ℝ := fun _ => 1 / (Fintype.card (Fin 3) : ℝ)
  calc
    (1 : ℝ) / 3 = mass w (fun c => c = shade v x) := by
      rw [mass_point]
      norm_num [w]
    _ ≤ mass w (fun c => P (Sum.inr c)) := by
      refine mass_mono (w := w)
        (fun _ => (div_pos zero_lt_one (card_real_pos (Fin 3))).le) ?_
      intro c hc
      exact (three_view x (Sum.inr c) j v).mpr ⟨hc, hc.trans he.symm⟩
    _ = mass (three D).high.w (targetView (three D) x j v) :=
      (Law.uniformImage_mass (fun c : Fin 3 => (Sum.inr c : D ⊕ Fin 3)) P).symm

lemma shade_adopts (ha : 1 ≤ a) (hD : 3 * a ≤ (Fintype.card D : ℝ))
    (x : D ⊕ Fin 3) (j : D) (v : Vertex D)
    (he : shade (turn j v) x = shade v x) :
    Sum.inr (j, v) ∈ (game D ha).adopters (three D) () x := by
  refine (target_rule ha (three D) x j v).mpr ?_
  have hu : a * (1 / (Fintype.card D : ℝ)) ≤ 1 / 3 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (card_real_pos D)]
    linarith only [hD]
  have ha' : 0 ≤ a := by linarith only [ha]
  exact (mul_le_mul_of_nonneg_left (low_mass x j v he) ha').trans
    (hu.trans (high_mass x j v he))

lemma three_wins (ha : 1 ≤ a) (hD : 3 * a ≤ (Fintype.card D : ℝ))
    (x : D ⊕ Fin 3) : wins ((game D ha).adopters (three D) () x) := by
  cases x with
  | inl j =>
    exact ⟨j, fun v => shade_adopts ha hD (Sum.inl j) j v
      ((turn_agree j j v).mpr rfl)⟩
  | inr c =>
    obtain ⟨j⟩ := (inferInstance : Nonempty D)
    exact ⟨j, fun v => shade_adopts ha hD (Sum.inr c) j v rfl⟩

lemma three_pay (ha : 1 ≤ a) (hD : 3 * a ≤ (Fintype.card D : ℝ)) :
    (game D ha).pay (three D) = 1 := by
  have h (p : Law (three D).Ω) : (game D ha).statePay (three D) p = 1 := by
    rw [state_mass]
    exact Law.mass_all p _ (fun x => three_wins ha hD x)
  simp only [Problem.pay, h]
  ring

lemma three_optimal (ha : 1 ≤ a) (hD : 3 * a ≤ (Fintype.card D : ℝ)) :
    (game D ha).U 3 = 1 ∧ (game D ha).Ustar = 1 := by
  have h : (game D ha).Ustar ≤ 1 := by
    refine (Problem.Ustar_le _).trans ?_
    change prize (Set.univ : Set (Receiver D)) ≤ 1
    unfold prize
    split <;> norm_num
  have hb := (game D ha).le_U (three D) (three_fits D)
  rw [three_pay ha hD] at hb
  have hc : (game D ha).U 3 ≤ (game D ha).Ustar :=
    (game D ha).U_le_star (by decide)
  exact ⟨le_antisymm (hc.trans h) hb, le_antisymm h (hb.trans hc)⟩

end Grid

end Leakage

end



/-- There is no uniform positive approximation fraction for two original
    messages per receiver. The receiver type ranges over every nonempty
    finite population, and the problem includes arbitrary independent
    graph laws, feasible thresholds, priors and monotone sender values. -/
theorem resolution :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (N : Type) [Fintype N] [Nonempty N] (I : Leakage.Problem N),
        c * I.Ustar ≤ I.U 2 := by
  rintro ⟨c, hc, hall⟩
  let a : ℝ := 1 + 7 / c
  have ha : 1 ≤ a := by
    change 1 ≤ 1 + 7 / c
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) hc.le)
  have hsmall : 7 * (1 / (a + 1)) < c := by
    have hp : 0 < a + 1 := by linarith only [ha]
    have hca : 7 / c < a + 1 := by
      dsimp only [a]
      linarith only [hc]
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hp, mul_comm c]
    exact (div_lt_iff₀ hc).mp hca
  obtain ⟨d, hd⟩ := exists_nat_gt (3 * a)
  have hd0 : 0 < d := by
    have h : (0 : ℝ) < (d : ℝ) := by linarith only [ha, hd]
    exact_mod_cast h
  let _ : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  have hD : 3 * a ≤ (Fintype.card (Fin d) : ℝ) := by
    rw [Fintype.card_fin]
    exact hd.le
  have hopt := (Leakage.Grid.three_optimal (D := Fin d) ha hD).2
  have hub := Leakage.Grid.binary_upper (D := Fin d) ha
  let _ : Nonempty (Leakage.Grid.Receiver (Fin d)) :=
    ⟨Sum.inl (fun _ => 0)⟩
  have hlo := hall (Leakage.Grid.Receiver (Fin d))
    (Leakage.Grid.game (Fin d) ha)
  rw [hopt, mul_one] at hlo
  exact (not_le_of_gt hsmall) (hlo.trans hub)

#print axioms resolution
