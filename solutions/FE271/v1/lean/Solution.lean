
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.IntermediateValue

open Filter Topology
open scoped BigOperators

noncomputable section
namespace RatioEG

variable {A B : Type} [Fintype A] [Fintype B]

abbrev Profile (A B : Type) := (A → ℝ) × (B → ℝ)

def Simplex (x : A → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

def Feasible (z : Profile A B) : Prop := Simplex z.1 ∧ Simplex z.2

def Stopping (ζ : ℝ) (S : A → B → ℝ) : Prop :=
  ∀ i j, ζ ≤ S i j ∧ S i j ≤ 1

def dot (x f : A → ℝ) : ℝ := ∑ i, x i * f i

def act (M : A → B → ℝ) (y : B → ℝ) (i : A) : ℝ := dot y (M i)

def dual (M : A → B → ℝ) (x : A → ℝ) (j : B) : ℝ :=
  dot x (fun i => M i j)

def mixed (M : A → B → ℝ) (x : A → ℝ) (y : B → ℝ) : ℝ :=
  dot x (act M y)

theorem simplex_lower {x f : A → ℝ} {c : ℝ} (hx : Simplex x)
    (hf : ∀ i, c ≤ f i) : c ≤ dot x f := by
  unfold dot
  calc
    c = (∑ i, x i) * c := by rw [hx.2, one_mul]
    _ = ∑ i, x i * c := by rw [Finset.sum_mul]
    _ ≤ ∑ i, x i * f i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hx.1 i)

theorem mixed_lower {M : A → B → ℝ} {x : A → ℝ} {y : B → ℝ} {c : ℝ}
    (hx : Simplex x) (hy : Simplex y) (hM : ∀ i j, c ≤ M i j) :
    c ≤ mixed M x y := by
  unfold mixed
  apply simplex_lower hx
  intro i
  exact simplex_lower hy (hM i)

theorem denominator_pos {S : A → B → ℝ} {ζ : ℝ} {z : Profile A B}
    (hζ : 0 < ζ) (hS : Stopping ζ S) (hz : Feasible z) :
    0 < mixed S z.1 z.2 :=
  lt_of_lt_of_le hζ (mixed_lower hz.1 hz.2 (fun i j => (hS i j).1))

def value (R S : A → B → ℝ) (z : Profile A B) : ℝ :=
  mixed R z.1 z.2 / mixed S z.1 z.2

def Saddle (R S : A → B → ℝ) (z : Profile A B) : Prop :=
  Feasible z ∧
  (∀ y : B → ℝ, Simplex y → value R S (z.1, y) ≤ value R S z) ∧
  (∀ x : A → ℝ, Simplex x → value R S z ≤ value R S (x, z.2))

/-- The two ambient quotient-rule gradients, with the maximizing block negated. -/
def signedGrad (R S : A → B → ℝ) (z : Profile A B) : Profile A B :=
  ((fun i => (act R z.2 i - value R S z * act S z.2 i) / mixed S z.1 z.2),
   (fun j => (value R S z * dual S z.1 j - dual R z.1 j) / mixed S z.1 z.2))

/-- Variational characterization of Euclidean projection onto a simplex. -/
def Projects (a b : A → ℝ) : Prop :=
  Simplex b ∧ ∀ s : A → ℝ, Simplex s → ∑ i, (a i - b i) * (s i - b i) ≤ 0

theorem projects_self {a : A → ℝ} (ha : Simplex a) : Projects a a := by
  refine ⟨ha, ?_⟩
  intro s _
  simp

theorem projects_shift {a b : A → ℝ} (h : Projects a b) (c : ℝ) :
    Projects (fun i => a i + c) b := by
  refine ⟨h.1, ?_⟩
  intro s hs
  calc
    (∑ i, (a i + c - b i) * (s i - b i)) =
        ∑ i, ((a i - b i) * (s i - b i) + c * (s i - b i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        hs.2, h.1.2, sub_self, mul_zero, add_zero]
      exact h.2 s hs

theorem projects_unique {a b d : A → ℝ} (hb : Projects a b) (hd : Projects a d) :
    b = d := by
  have h : (∑ i, (b i - d i) ^ 2) ≤ 0 := by
    calc
      (∑ i, (b i - d i) ^ 2) =
          (∑ i, (a i - b i) * (d i - b i)) +
          (∑ i, (a i - d i) * (b i - d i)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ 0 := add_nonpos (hb.2 d hd.1) (hd.2 b hb.1)
  funext i
  have hi : (b i - d i) ^ 2 ≤ ∑ j, (b j - d j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (b j - d j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  by_contra hne
  exact (not_lt_of_ge (hi.trans h)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

/-- Both projections have the same base, while the gradient evaluation point varies. -/
def Query (R S : A → B → ℝ) (η : ℝ) (base eval out : Profile A B) : Prop :=
  Projects (fun i => base.1 i - η * (signedGrad R S eval).1 i) out.1 ∧
  Projects (fun j => base.2 j - η * (signedGrad R S eval).2 j) out.2

def Step (R S : A → B → ℝ) (η : ℝ) (z z' : Profile A B) : Prop :=
  ∃ u : Profile A B, Query R S η z z u ∧ Query R S η z u z'

def Orbit (R S : A → B → ℝ) (η : ℝ) (z₀ : Profile A B)
    (p : ℕ → Profile A B) : Prop :=
  p 0 = z₀ ∧ ∀ t : ℕ, Step R S η (p t) (p (t + 1))

theorem query_unique {R S : A → B → ℝ} {η : ℝ} {z u v w : Profile A B}
    (hv : Query R S η z u v) (hw : Query R S η z u w) : v = w :=
  Prod.ext (projects_unique hv.1 hw.1) (projects_unique hv.2 hw.2)

theorem step_unique {R S : A → B → ℝ} {η : ℝ} {z v w : Profile A B}
    (hv : Step R S η z v) (hw : Step R S η z w) : v = w := by
  obtain ⟨u, hu, hv'⟩ := hv
  obtain ⟨u', hu', hw'⟩ := hw
  have he : u = u' := query_unique hu hu'
  subst u'
  exact query_unique hv' hw'

theorem orbit_unique {R S : A → B → ℝ} {η : ℝ} {z₀ : Profile A B}
    {p q : ℕ → Profile A B} (hp : Orbit R S η z₀ p) (hq : Orbit R S η z₀ q) :
    p = q := by
  funext t
  induction t with
  | zero => exact hp.1.trans hq.1.symm
  | succ t ih =>
    have ht := hp.2 t
    rw [ih] at ht
    exact step_unique ht (hq.2 t)

def distSq (z s : Profile A B) : ℝ :=
  (∑ i, (z.1 i - s.1 i) ^ 2) + (∑ j, (z.2 j - s.2 j) ^ 2)

def ConvergesTo (p : ℕ → Profile A B) (s : Profile A B) : Prop :=
  Tendsto (fun t => distSq (p t) s) atTop (𝓝 0)

def CommonStep (R S : A → B → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ z₀ : Profile A B, Feasible z₀ →
    ∃ (p : ℕ → Profile A B) (s : Profile A B),
      Orbit R S η z₀ p ∧ Saddle R S s ∧ ConvergesTo p s

def UniversalGuarantee : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B],
    ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → ∀ R S : A → B → ℝ, Stopping ζ S → CommonStep R S

end RatioEG
end


noncomputable section
namespace RatioEG.Four

abbrev Vec := Fin 4 → ℝ
abbrev State := Profile (Fin 4) (Fin 4)

def fast : Vec := fun i =>
  if i.val = 0 then 3 else if i.val = 1 then 1 else if i.val = 2 then -1 else -3

def low : Vec := fun i =>
  if i.val = 0 then -1 else if i.val = 1 then 3 else if i.val = 2 then -3 else 1

def high : Vec := fun i =>
  if i.val = 0 then 3 else if i.val = 1 then -3 else if i.val = 2 then -3 else 3
def center : Vec := fun _ => 1 / 4

def R (a e : ℝ) (i j : Fin 4) : ℝ :=
  (fast i * fast j / 10 + e / 20 *
    (low i * low j + 5 / 3 * high i * high j)) / (1 + 6 * a)

def S (a : ℝ) (i _j : Fin 4) : ℝ :=
  (1 + a * (low i + high i)) / (1 + 6 * a)

def lin (e : ℝ) (x : Vec) (i : Fin 4) : ℝ :=
  fast i * dot x fast / 10 + e / 20 *
    (low i * dot x low + 5 / 3 * high i * dot x high)

def form (e : ℝ) (x y : Vec) : ℝ :=
  dot x fast * dot y fast / 10 + e / 20 *
    (dot x low * dot y low + 5 / 3 * dot x high * dot y high)

def den (a : ℝ) (x : Vec) : ℝ := 1 + a * (dot x low + dot x high)

theorem contrast_bounds (i : Fin 4) :
    -6 ≤ low i + high i ∧ low i + high i ≤ 6 := by
  fin_cases i <;> norm_num [low, high]

theorem stopping {a ζ : ℝ} (ha : 0 ≤ a) (hb : 12 * a ≤ 1 - ζ) :
    Stopping ζ (S a) := by
  intro i j
  have hc : 0 < 1 + 6 * a := by positivity
  have hz : ζ ≤ 1 := by linarith
  have hl := mul_le_mul_of_nonneg_left (contrast_bounds i).1 ha
  have hu := mul_le_mul_of_nonneg_left (contrast_bounds i).2 ha
  unfold S
  constructor
  · apply (le_div_iff₀ hc).2
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hz)]
  · apply (div_le_iff₀ hc).2
    linarith

theorem act_R (a e : ℝ) (y : Vec) (i : Fin 4) :
    act (R a e) y i = lin e y i / (1 + 6 * a) := by
  simp only [act, R, lin, dot, Fin.sum_univ_four]
  ring

theorem dual_R (a e : ℝ) (x : Vec) (j : Fin 4) :
    dual (R a e) x j = lin e x j / (1 + 6 * a) := by
  simp only [dual, R, lin, dot, Fin.sum_univ_four]
  ring

theorem act_S (a : ℝ) {y : Vec} (hy : Simplex y) (i : Fin 4) :
    act (S a) y i = (1 + a * (low i + high i)) / (1 + 6 * a) := by
  unfold act dot S
  rw [← Finset.sum_mul, hy.2, one_mul]

theorem dual_S (a : ℝ) {x : Vec} (hx : Simplex x) (j : Fin 4) :
    dual (S a) x j = den a x / (1 + 6 * a) := by
  calc
    dual (S a) x j = ((∑ i, x i) + a * (dot x low + dot x high)) /
        (1 + 6 * a) := by
      simp only [dual, S, dot, Fin.sum_univ_four]
      ring
    _ = _ := by rw [hx.2]; rfl

theorem mixed_R (a e : ℝ) (x y : Vec) :
    mixed (R a e) x y = form e x y / (1 + 6 * a) := by
  simp only [mixed, dot, Fin.sum_univ_four, act_R, form, lin]
  ring

theorem mixed_S (a : ℝ) {x y : Vec} (hx : Simplex x) (hy : Simplex y) :
    mixed (S a) x y = den a x / (1 + 6 * a) := by
  rw [← dual_S a hx 0]
  simp only [mixed, dual, dot, act_S a hy, S]

theorem den_pos {a ζ : ℝ} (ha : 0 ≤ a) (hz : 0 < ζ) (hs : Stopping ζ (S a))
    {x : Vec} (hx : Simplex x) : 0 < den a x := by
  have hd := denominator_pos (z := (x, x)) hz hs ⟨hx, hx⟩
  change 0 < mixed (S a) x x at hd
  rw [mixed_S a hx hx] at hd
  have hc : 0 < 1 + 6 * a := by positivity
  simpa using (lt_div_iff₀ hc).mp hd

theorem value_eq {a : ℝ} (ha : 0 ≤ a) (e : ℝ) {x y : Vec}
    (hx : Simplex x) (hy : Simplex y) :
    value (R a e) (S a) (x, y) = form e x y / den a x := by
  have hc : 0 < 1 + 6 * a := by positivity
  change mixed (R a e) x y / mixed (S a) x y = _
  rw [mixed_R, mixed_S a hx hy, div_div_eq_mul_div, div_mul_cancel₀ _ hc.ne']

theorem center_simplex : Simplex center := by
  constructor
  · intro i
    norm_num [center]
  · norm_num [center, Fin.sum_univ_four]

theorem center_fast : dot center fast = 0 := by
  norm_num [dot, center, fast, Fin.sum_univ_four]

theorem center_low : dot center low = 0 := by
  norm_num [dot, center, low, Fin.sum_univ_four]

theorem center_high : dot center high = 0 := by
  norm_num [dot, center, high, Fin.sum_univ_four]

theorem center_left (a e : ℝ) (y : Vec) : value (R a e) (S a) (center, y) = 0 := by
  simp [value, mixed_R, form, center_fast, center_low, center_high]

theorem center_right (a e : ℝ) (x : Vec) : value (R a e) (S a) (x, center) = 0 := by
  simp [value, mixed_R, form, center_fast, center_low, center_high]

theorem center_saddle (a e : ℝ) : Saddle (R a e) (S a) (center, center) := by
  refine ⟨⟨center_simplex, center_simplex⟩, ?_, ?_⟩
  · intro y _
    simp [center_left]
  · intro x _
    simp [center_right]

/-- A feasible deviation whose three contrasts are minus one third of the original ones. -/
def opposite (y : Vec) : Vec := fun i => (1 - y i) / 3

theorem opposite_simplex {y : Vec} (hy : Simplex y) : Simplex (opposite y) := by
  constructor
  · intro i
    have hi : y i ≤ ∑ j, y j :=
      Finset.single_le_sum (f := y) (fun j _ => hy.1 j) (Finset.mem_univ i)
    rw [hy.2] at hi
    exact div_nonneg (sub_nonneg.mpr hi) (by norm_num)
  · have h := hy.2
    simp only [opposite, Fin.sum_univ_four] at h ⊢
    linarith

theorem opposite_dot (y f : Vec) (hf : dot center f = 0) :
    dot (opposite y) f = -(dot y f) / 3 := by
  simp only [dot, center, opposite, Fin.sum_univ_four] at hf ⊢
  linarith

theorem opposite_form (e : ℝ) (y : Vec) :
    form e (opposite y) y = -(form e y y) / 3 := by
  unfold form
  rw [opposite_dot y fast center_fast, opposite_dot y low center_low,
    opposite_dot y high center_high]
  ring

theorem form_nonpos_center {e : ℝ} (he : 0 < e) {x : Vec} (hx : Simplex x)
    (h : form e x x ≤ 0) : x = center := by
  unfold form at h
  have hs : 0 ≤ dot x low * dot x low + 5 / 3 * dot x high * dot x high := by
    nlinarith [sq_nonneg (dot x low), sq_nonneg (dot x high)]
  have he' : 0 < e / 20 := by positivity
  have hslow := mul_nonneg he'.le hs
  have hz : ∀ b : ℝ, b ^ 2 ≤ 0 → b = 0 := by
    intro b hb
    by_contra hn
    exact (not_lt_of_ge hb) (sq_pos_of_ne_zero hn)
  have hf : dot x fast = 0 := hz _ (by linarith only [h, hslow])
  have hzero : e / 20 * (dot x low * dot x low + 5 / 3 * dot x high * dot x high) = 0 := by
    rw [hf] at h
    linarith only [h, hslow]
  have hsum := (mul_eq_zero.mp hzero).resolve_left he'.ne'
  have hl : dot x low = 0 := hz _ (by linarith only [hsum, sq_nonneg (dot x high)])
  have hh : dot x high = 0 := hz _ (by linarith only [hsum, sq_nonneg (dot x low)])
  have hu := hx.2
  norm_num [dot, fast, low, high, Fin.sum_univ_four] at hf hl hh hu
  funext i
  fin_cases i <;> norm_num [center] <;> linarith

theorem saddle_unique {a e ζ : ℝ} (ha : 0 ≤ a) (he : 0 < e) (hz : 0 < ζ)
    (hs : Stopping ζ (S a)) {z : State} (h : Saddle (R a e) (S a) z) :
    z = (center, center) := by
  obtain ⟨x, y⟩ := z
  have hx : Simplex x := h.1.1
  have hy : Simplex y := h.1.2
  have hv : value (R a e) (S a) (x, y) = 0 := by
    apply le_antisymm
    · exact (h.2.2 center center_simplex).trans_eq (center_left a e y)
    · exact (center_right a e x).symm.trans_le (h.2.1 center center_simplex)
  have hxx : value (R a e) (S a) (x, x) ≤ value (R a e) (S a) (x, y) := h.2.1 x hx
  have hyy : value (R a e) (S a) (x, y) ≤ value (R a e) (S a) (opposite y, y) :=
    h.2.2 _ (opposite_simplex hy)
  rw [hv, value_eq ha e hx hx, div_le_iff₀ (den_pos ha hz hs hx)] at hxx
  rw [hv, value_eq ha e (opposite_simplex hy) hy,
    le_div_iff₀ (den_pos ha hz hs (opposite_simplex hy)), opposite_form] at hyy
  exact Prod.ext (form_nonpos_center he hx (by linarith only [hxx]))
    (form_nonpos_center he hy (by linarith only [hyy]))

def SeparatedOrbit (a e η : ℝ) : Prop :=
  ∃ p : ℕ → State, Feasible (p 0) ∧ Orbit (R a e) (S a) η (p 0) p ∧
    ∃ d : ℝ, 0 < d ∧ ∀ t, d ≤ distSq (p t) (center, center)

theorem common_fails {a e ζ : ℝ} (ha : 0 ≤ a) (he : 0 < e) (hz : 0 < ζ)
    (hs : Stopping ζ (S a)) (hbad : ∀ η : ℝ, 0 < η → SeparatedOrbit a e η) :
    ¬ CommonStep (R a e) (S a) := by
  rintro ⟨η, hη, hall⟩
  obtain ⟨p, hp, hop, d, hd, hsep⟩ := hbad η hη
  obtain ⟨q, s, hoq, hsat, hc⟩ := hall (p 0) hp
  have hq := orbit_unique hoq hop
  have hs' := saddle_unique ha he hz hs hsat
  rw [hq, hs'] at hc
  unfold ConvergesTo at hc
  obtain ⟨t, ht⟩ := (hc.eventually (gt_mem_nhds hd)).exists
  exact (not_lt_of_ge (hsep t)) ht

end RatioEG.Four
end



noncomputable section
namespace RatioEG.Four

/-- The representative of the signed gradient after removing constant shifts. -/
def gx (a e : ℝ) (x y : Vec) (i : Fin 4) : ℝ :=
  (lin e y i - a * (form e x y / den a x) * (low i + high i)) / den a x

def gy (a e : ℝ) (x : Vec) (j : Fin 4) : ℝ :=
  -lin e x j / den a x

theorem grad_x {a : ℝ} (ha : 0 ≤ a) (e : ℝ) {x y : Vec}
    (hx : Simplex x) (hy : Simplex y) (i : Fin 4) :
    (signedGrad (R a e) (S a) (x, y)).1 i =
      gx a e x y i - (form e x y / den a x) / den a x := by
  have hc : 0 < 1 + 6 * a := by positivity
  change (act (R a e) y i - value (R a e) (S a) (x, y) * act (S a) y i) /
    mixed (S a) x y = _
  rw [act_R, act_S a hy, value_eq ha e hx hy, mixed_S a hx hy,
    div_div_eq_mul_div, sub_mul, div_mul_cancel₀ _ hc.ne', mul_assoc,
    div_mul_cancel₀ _ hc.ne']
  unfold gx
  ring

theorem grad_y {a : ℝ} (ha : 0 ≤ a) (e : ℝ) {x y : Vec}
    (hx : Simplex x) (hy : Simplex y) (hd : 0 < den a x) (j : Fin 4) :
    (signedGrad (R a e) (S a) (x, y)).2 j =
      gy a e x j + form e x y / den a x := by
  have hc : 0 < 1 + 6 * a := by positivity
  change (value (R a e) (S a) (x, y) * dual (S a) x j - dual (R a e) x j) /
    mixed (S a) x y = _
  rw [dual_S a hx, dual_R, value_eq ha e hx hy, mixed_S a hx hy,
    div_div_eq_mul_div, sub_mul, mul_assoc, div_mul_cancel₀ _ hc.ne',
    div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hd.ne']
  unfold gy
  ring

theorem reduced_query {a e η : ℝ} (ha : 0 ≤ a) {base out : State} {x y : Vec}
    (hx : Simplex x) (hy : Simplex y) (hd : 0 < den a x)
    (px : Projects (fun i => base.1 i - η * gx a e x y i) out.1)
    (py : Projects (fun j => base.2 j - η * gy a e x j) out.2) :
    Query (R a e) (S a) η base (x, y) out := by
  have fx : (fun i => base.1 i - η * (signedGrad (R a e) (S a) (x, y)).1 i) =
      (fun i => (base.1 i - η * gx a e x y i) +
        η * ((form e x y / den a x) / den a x)) := by
    funext i
    rw [grad_x ha e hx hy]
    ring
  have fy : (fun j => base.2 j - η * (signedGrad (R a e) (S a) (x, y)).2 j) =
      (fun j => (base.2 j - η * gy a e x j) + (-η) * (form e x y / den a x)) := by
    funext j
    rw [grad_y ha e hx hy hd]
    ring
  unfold Query
  rw [fx, fy]
  exact ⟨projects_shift px _, projects_shift py _⟩

def vertex (i : Fin 4) : Vec := fun j => if j = i then 1 else 0

theorem vertex_simplex (i : Fin 4) : Simplex (vertex i) := by
  constructor
  · intro j
    by_cases h : j = i <;> simp [vertex, h]
  · simp [vertex]

theorem vertex_dot (i : Fin 4) (f : Vec) : dot (vertex i) f = f i := by
  simp [dot, vertex, ite_mul]

theorem vertex_projects {v : Vec} {i : Fin 4}
    (h : ∀ j, j ≠ i → v j + 1 ≤ v i) : Projects v (vertex i) := by
  refine ⟨vertex_simplex i, ?_⟩
  intro s hs
  have hi : ∀ j, v j - vertex i j ≤ v i - 1 := by
    intro j
    by_cases hj : j = i
    · simp [vertex, hj]
    · rw [show vertex i j = 0 by simp [vertex, hj], sub_zero]
      linarith only [h j hj]
  have hm : (∑ j, (v j - vertex i j) * s j) ≤ ∑ j, (v i - 1) * s j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j) (hs.1 j)
  rw [← Finset.mul_sum, hs.2, mul_one] at hm
  calc
    (∑ j, (v j - vertex i j) * (s j - vertex i j)) =
        (∑ j, (v j - vertex i j) * s j) -
          dot (vertex i) (fun j => v j - vertex i j) := by
      unfold dot
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ 0 := by
      rw [vertex_dot, show vertex i i = 1 by simp [vertex]]
      exact sub_nonpos.mpr hm

theorem vertex_of_gap {b f : Vec} {η : ℝ} {i : Fin 4}
    (hb : Simplex b) (hη : 4 ≤ η) (gap : ∀ j, j ≠ i → 1 / 2 ≤ f j - f i) :
    Projects (fun j => b j - η * f j) (vertex i) := by
  apply vertex_projects
  intro j hj
  have hbj : b j ≤ ∑ k, b k :=
    Finset.single_le_sum (f := b) (fun k _ => hb.1 k) (Finset.mem_univ j)
  rw [hb.2] at hbj
  have hm := mul_le_mul hη (gap j hj) (by norm_num) (by linarith only [hη])
  linarith only [hm, hbj, hb.1 i]

structure SizeBounds (a e : ℝ) : Prop where
  apos : 0 < a
  ale : a ≤ 1 / 1000
  epos : 0 < e
  ele : e ≤ 1 / 1000

variable {a e : ℝ}

theorem vertex_den_bounds (h : SizeBounds a e) (i : Fin 4) :
    99 / 100 ≤ den a (vertex i) ∧ den a (vertex i) ≤ 101 / 100 := by
  have hl := mul_le_mul_of_nonneg_left (contrast_bounds i).1 h.apos.le
  have hu := mul_le_mul_of_nonneg_left (contrast_bounds i).2 h.apos.le
  simp only [den, vertex_dot]
  constructor <;> linarith only [hl, hu, h.ale]

theorem vertex_lin_error (h : SizeBounds a e) (i j : Fin 4) :
    |lin e (vertex j) i - fast i * fast j / 10| ≤ 1 / 500 := by
  have hc : |low i * low j + 5 / 3 * high i * high j| ≤ 24 := by
    fin_cases i <;> fin_cases j <;> norm_num [low, high]
  have he : |e / 20| ≤ 1 / 20000 := by
    rw [abs_of_pos (div_pos h.epos (by norm_num : (0 : ℝ) < 20))]
    linarith only [h.ele]
  simp only [lin, vertex_dot, add_sub_cancel_left, abs_mul]
  exact (mul_le_mul he hc (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem vertex_lin_bound (h : SizeBounds a e) (i j : Fin 4) :
    |lin e (vertex j) i| ≤ 91 / 100 := by
  have hf : |fast i * fast j / 10| ≤ 9 / 10 := by
    fin_cases i <;> fin_cases j <;> norm_num [fast]
  have hm := abs_le.mp (vertex_lin_error h i j)
  have hn := abs_le.mp hf
  apply abs_le.mpr
  constructor <;> linarith only [hm.1, hm.2, hn.1, hn.2]

theorem reward_bound (h : SizeBounds a e) (i j : Fin 4) : |R a e i j| < 1 := by
  have hc : 0 < 1 + 6 * a := by linarith only [h.apos]
  have hh : R a e i j = lin e (vertex j) i / (1 + 6 * a) := by
    simp only [R, lin, vertex_dot]
  rw [hh, abs_div, abs_of_pos hc, div_lt_iff₀ hc]
  linarith only [vertex_lin_bound h i j, h.apos]

theorem vertex_ratio_bound (h : SizeBounds a e) (i j : Fin 4) :
    |form e (vertex i) (vertex j) / den a (vertex i)| ≤ 1 := by
  have hd : 0 < den a (vertex i) := by linarith only [(vertex_den_bounds h i).1]
  have hh : form e (vertex i) (vertex j) = lin e (vertex j) i := by
    simp only [form, lin, vertex_dot]
  rw [hh, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
  linarith only [vertex_lin_bound h i j, (vertex_den_bounds h i).1]

theorem vertex_x_error (h : SizeBounds a e) (i j k : Fin 4) :
    |(lin e (vertex j) k - a * (form e (vertex i) (vertex j) / den a (vertex i)) *
      (low k + high k)) - fast k * fast j / 10| ≤ 1 / 100 := by
  have hc : |a * (form e (vertex i) (vertex j) / den a (vertex i)) *
      (low k + high k)| ≤ 6 / 1000 := by
    rw [abs_mul, abs_mul, abs_of_pos h.apos]
    have hm := mul_le_mul h.ale (vertex_ratio_bound h i j) (abs_nonneg _) (by norm_num)
    have hn : |low k + high k| ≤ 6 := abs_le.mpr (contrast_bounds k)
    exact (mul_le_mul hm hn (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hm := abs_le.mp (vertex_lin_error h k j)
  have hn := abs_le.mp hc
  apply abs_le.mpr
  constructor <;> linarith only [hm.1, hm.2, hn.1, hn.2]

theorem vertex_y_error (h : SizeBounds a e) (i k : Fin 4) :
    |(-lin e (vertex i) k) - (-(fast k * fast i / 10))| ≤ 1 / 100 := by
  have hm := abs_le.mp (vertex_lin_error h k i)
  apply abs_le.mpr
  constructor <;> linarith only [hm.1, hm.2]

theorem divided_gap {d r s u v : ℝ} (hd : 0 < d) (hd' : d ≤ 101 / 100)
    (hr : |r - u| ≤ 1 / 100) (hs : |s - v| ≤ 1 / 100) (hg : 3 / 5 ≤ u - v) :
    1 / 2 ≤ r / d - s / d := by
  rw [← sub_div, le_div_iff₀ hd]
  linarith only [hd', (abs_le.mp hr).1, (abs_le.mp hs).2, hg]

def swapEnd (i : Fin 4) : Fin 4 := if i = 0 then 3 else 0

theorem swapEnd_mem (i : Fin 4) : swapEnd i = 0 ∨ swapEnd i = 3 := by
  by_cases hi : i = 0 <;> simp [swapEnd, hi]

theorem fast_x_gap {j : Fin 4} (hj : j = 0 ∨ j = 3) (k : Fin 4)
    (hk : k ≠ swapEnd j) :
    3 / 5 ≤ fast k * fast j / 10 - fast (swapEnd j) * fast j / 10 := by
  rcases hj with rfl | rfl <;> fin_cases k <;>
    first | exact False.elim (hk rfl) | norm_num [fast, swapEnd]

theorem fast_y_gap {i : Fin 4} (hi : i = 0 ∨ i = 3) (k : Fin 4) (hk : k ≠ i) :
    3 / 5 ≤ -(fast k * fast i / 10) - (-(fast i * fast i / 10)) := by
  rcases hi with rfl | rfl <;> fin_cases k <;>
    first | exact False.elim (hk rfl) | norm_num [fast]

/-- A query at any of the four extreme pairs has a base-independent output. -/
theorem corner_query {η : ℝ} (h : SizeBounds a e) (hη : 4 ≤ η)
    {base : State} (hb : Feasible base) {i j : Fin 4}
    (hi : i = 0 ∨ i = 3) (hj : j = 0 ∨ j = 3) :
    Query (R a e) (S a) η base (vertex i, vertex j) (vertex (swapEnd j), vertex i) := by
  have hd : 0 < den a (vertex i) := by linarith only [(vertex_den_bounds h i).1]
  refine reduced_query h.apos.le (vertex_simplex i) (vertex_simplex j) hd ?_ ?_
  · refine vertex_of_gap hb.1 hη ?_
    intro k hk
    exact divided_gap hd (vertex_den_bounds h i).2 (vertex_x_error h i j k)
      (vertex_x_error h i j (swapEnd j)) (fast_x_gap hj k hk)
  · refine vertex_of_gap hb.2 hη ?_
    intro k hk
    exact divided_gap hd (vertex_den_bounds h i).2 (vertex_y_error h i k)
      (vertex_y_error h i i) (fast_y_gap hi k hk)

def corners (i : Fin 4) : State := (vertex i, vertex i)

theorem corner_step {η : ℝ} (h : SizeBounds a e) (hη : 4 ≤ η)
    {i : Fin 4} (hi : i = 0 ∨ i = 3) :
    Step (R a e) (S a) η (corners i) (corners (swapEnd i)) := by
  have hb : Feasible (corners i) := ⟨vertex_simplex i, vertex_simplex i⟩
  exact ⟨(vertex (swapEnd i), vertex i), corner_query h hη hb hi hi,
    corner_query h hη hb (swapEnd_mem i) hi⟩

def cornerIndex : ℕ → Fin 4
  | 0 => 0
  | t + 1 => swapEnd (cornerIndex t)

theorem cornerIndex_mem (t : ℕ) : cornerIndex t = 0 ∨ cornerIndex t = 3 := by
  cases t with
  | zero => exact Or.inl rfl
  | succ t => exact swapEnd_mem (cornerIndex t)

theorem corner_dist (i : Fin 4) : distSq (corners i) (center, center) = 3 / 2 := by
  fin_cases i <;> norm_num [distSq, corners, vertex, center, Fin.sum_univ_four]

theorem large_separated {η : ℝ} (h : SizeBounds a e) (hη : 4 ≤ η) :
    SeparatedOrbit a e η := by
  let p : ℕ → State := fun t => corners (cornerIndex t)
  have hp : Feasible (p 0) := ⟨vertex_simplex (cornerIndex 0), vertex_simplex (cornerIndex 0)⟩
  refine ⟨p, hp, ⟨rfl, ?_⟩, 3 / 2, by norm_num, ?_⟩
  · intro t
    exact corner_step h hη (cornerIndex_mem t)
  · intro t
    exact (corner_dist (cornerIndex t)).ge

theorem fails_of_small_separation {ζ : ℝ} (h : SizeBounds a e) (hz : 0 < ζ)
    (ha : 12 * a ≤ 1 - ζ)
    (hbad : ∀ η : ℝ, 0 < η → η < 4 → SeparatedOrbit a e η) :
    ¬ CommonStep (R a e) (S a) := by
  apply common_fails h.apos.le h.epos hz (stopping h.apos.le ha)
  intro η hη
  rcases lt_or_ge η 4 with hs | hl
  · exact hbad η hη hs
  · exact large_separated h hl

end RatioEG.Four
end



noncomputable section
namespace RatioEG.Four

/-- Each pair consists of a minimizing and a maximizing coordinate.
The first pair has frequency one and the second has frequency three. -/
abbrev Osc := (ℝ × ℝ) × (ℝ × ℝ)

def magSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

theorem magSq_nonneg (p : ℝ × ℝ) : 0 ≤ magSq p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem osc_norm_le (z : Osc) (b : ℝ) :
    ‖z‖ ≤ b ↔ (|z.1.1| ≤ b ∧ |z.1.2| ≤ b) ∧
      (|z.2.1| ≤ b ∧ |z.2.2| ≤ b) := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]

def oscDen (r : ℝ) (z : Osc) : ℝ := 1 + r * (z.1.1 + z.2.1)

def oscNum (z : Osc) : ℝ := z.1.1 * z.1.2 + 5 / 3 * (z.2.1 * z.2.2)

/-- Clipping extends the coordinate map continuously outside its working region. -/
def oscInv (r : ℝ) (z : Osc) : ℝ := (max (1 / 2) (oscDen r z))⁻¹

def spin (z : Osc) : Osc := ((-z.1.2, z.1.1), (-(3 * z.2.2), 3 * z.2.1))

def pulse (z : Osc) : Osc := ((oscNum z, 0), (9 / 5 * oscNum z, 0))

def oscField (r : ℝ) (z : Osc) : Osc :=
  oscInv r z • (spin z + (r * oscInv r z) • pulse z)

def oscQuery (r : ℝ) (b z : Osc) : Osc := b + (r ^ 2 / 10) • oscField r z

def oscNext (r : ℝ) (z : Osc) : Osc := oscQuery r z (oscQuery r z z)

theorem oscQuery_eq (r : ℝ) (b z : Osc) :
    oscQuery r b z =
      ((b.1.1 + r ^ 2 / 10 * (oscInv r z *
          (-z.1.2 + r * oscInv r z * oscNum z)),
        b.1.2 + r ^ 2 / 10 * (oscInv r z *
          (z.1.1 + r * oscInv r z * 0))),
       (b.2.1 + r ^ 2 / 10 * (oscInv r z *
          (-(3 * z.2.2) + r * oscInv r z * (9 / 5 * oscNum z))),
        b.2.2 + r ^ 2 / 10 * (oscInv r z *
          (3 * z.2.1 + r * oscInv r z * 0)))) := rfl

theorem oscDen_lower {r : ℝ} {z : Osc} (hr : 0 < r) (hr' : r ≤ 1 / 20)
    (hz : ‖z‖ ≤ 4) : 1 / 2 ≤ oscDen r z := by
  have h := (osc_norm_le z 4).mp hz
  have hs : -8 ≤ z.1.1 + z.2.1 := by
    linarith only [(abs_le.mp h.1.1).1, (abs_le.mp h.2.1).1]
  have hm := mul_le_mul_of_nonneg_left hs hr.le
  unfold oscDen
  linarith only [hm, hr']

theorem oscInv_bound (r : ℝ) (z : Osc) : |oscInv r z| ≤ 2 := by
  have hl : (1 : ℝ) / 2 ≤ max (1 / 2) (oscDen r z) := le_max_left _ _
  have hp : 0 < max (1 / 2) (oscDen r z) := by linarith only [hl]
  unfold oscInv
  rw [abs_of_pos (inv_pos.mpr hp), inv_eq_one_div, div_le_iff₀ hp]
  linarith only [hl]

theorem oscNum_bound {z : Osc} (hz : ‖z‖ ≤ 4) : |oscNum z| ≤ 48 := by
  have h := (osc_norm_le z 4).mp hz
  have h1 := mul_le_mul h.1.1 h.1.2 (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul h.2.1 h.2.2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h1 h2
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  unfold oscNum
  apply abs_le.mpr
  constructor <;> linarith only [h3.1, h3.2, h4.1, h4.2]

theorem spin_bound {z : Osc} (hz : ‖z‖ ≤ 4) : ‖spin z‖ ≤ 12 := by
  have h := (osc_norm_le z 4).mp hz
  apply (osc_norm_le _ _).mpr
  change (|-z.1.2| ≤ 12 ∧ |z.1.1| ≤ 12) ∧
    (|-(3 * z.2.2)| ≤ 12 ∧ |3 * z.2.1| ≤ 12)
  simp only [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  exact ⟨⟨by linarith only [h.1.2], by linarith only [h.1.1]⟩,
    ⟨by linarith only [h.2.2], by linarith only [h.2.1]⟩⟩

theorem pulse_bound {z : Osc} (hz : ‖z‖ ≤ 4) : ‖pulse z‖ ≤ 100 := by
  have h := oscNum_bound hz
  apply (osc_norm_le _ _).mpr
  change (|oscNum z| ≤ 100 ∧ |(0 : ℝ)| ≤ 100) ∧
    (|9 / 5 * oscNum z| ≤ 100 ∧ |(0 : ℝ)| ≤ 100)
  refine ⟨⟨h.trans (by norm_num), by norm_num⟩, ⟨?_, by norm_num⟩⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 5)]
  linarith only [h]

theorem oscField_bound {r : ℝ} {z : Osc} (hr : 0 < r) (hr' : r ≤ 1 / 20)
    (hz : ‖z‖ ≤ 4) : ‖oscField r z‖ ≤ 224 := by
  have hi := oscInv_bound r z
  have hm : |r * oscInv r z| ≤ 1 := by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_mul hr' hi (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hp : ‖(r * oscInv r z) • pulse z‖ ≤ 100 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hm (pulse_bound hz) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hs : ‖spin z + (r * oscInv r z) • pulse z‖ ≤ 112 := by
    apply (norm_add_le _ _).trans
    linarith only [spin_bound hz, hp]
  unfold oscField
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul hi hs (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem oscQuery_bound {r : ℝ} {b z : Osc} (hr : 0 < r) (hr' : r ≤ 1 / 20)
    (hb : ‖b‖ ≤ 3) (hz : ‖z‖ ≤ 4) : ‖oscQuery r b z‖ ≤ 4 := by
  have hr2 := mul_le_mul hr' hr' hr.le (by norm_num)
  have hs : r ^ 2 / 10 ≤ 1 / 1000 := by linarith only [hr2]
  have hm := mul_le_mul hs (oscField_bound hr hr' hz) (norm_nonneg _) (by norm_num)
  unfold oscQuery
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / 10)]
  linarith only [hb, hm]

/-- The scale c is the ratio of the coordinate scale r to the stopping parameter a. -/
def slowMix (c u v : ℝ) : Vec := fun i =>
  1 / 4 + c * (u * low i / 20 + v * high i / 36)

def slowState (c : ℝ) (z : Osc) : State :=
  (slowMix c z.1.1 z.2.1, slowMix c z.1.2 z.2.2)

theorem slowMix_simplex {c u v : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 10)
    (hu : |u| ≤ 4) (hv : |v| ≤ 4) : Simplex (slowMix c u v) := by
  have hu' : |c * u| ≤ 1 / 10 * 4 := by
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul hc' hu (abs_nonneg _) (by norm_num)
  have hv' : |c * v| ≤ 1 / 10 * 4 := by
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul hc' hv (abs_nonneg _) (by norm_num)
  have h1 := abs_le.mp hu'
  have h2 := abs_le.mp hv'
  constructor
  · intro i
    fin_cases i <;> norm_num [slowMix, low, high] <;>
      linarith only [h1.1, h1.2, h2.1, h2.2]
  · norm_num [slowMix, low, high, Fin.sum_univ_four]
    ring

theorem slow_feasible {c : ℝ} {z : Osc} (hc : 0 < c) (hc' : c ≤ 1 / 10)
    (hz : ‖z‖ ≤ 4) : Feasible (slowState c z) := by
  have h := (osc_norm_le z 4).mp hz
  exact ⟨slowMix_simplex hc hc' h.1.1 h.2.1, slowMix_simplex hc hc' h.1.2 h.2.2⟩

theorem slowMix_fast (c u v : ℝ) : dot (slowMix c u v) fast = 0 := by
  norm_num [dot, slowMix, fast, low, high, Fin.sum_univ_four]
  ring

theorem slowMix_low (c u v : ℝ) : dot (slowMix c u v) low = c * u := by
  norm_num [dot, slowMix, low, high, Fin.sum_univ_four]
  ring

theorem slowMix_high (c u v : ℝ) : dot (slowMix c u v) high = c * v := by
  norm_num [dot, slowMix, low, high, Fin.sum_univ_four]
  ring

theorem slow_lin (e c u v : ℝ) (i : Fin 4) :
    lin e (slowMix c u v) i = e * c * (u * low i / 20 + v * high i / 12) := by
  unfold lin
  rw [slowMix_fast, slowMix_low, slowMix_high]
  ring

theorem slow_form (e c : ℝ) (z : Osc) :
    form e (slowState c z).1 (slowState c z).2 = e * c ^ 2 / 20 * oscNum z := by
  simp only [form, slowState, slowMix_fast, slowMix_low, slowMix_high, oscNum]
  ring

theorem slow_den {a c r : ℝ} (har : a * c = r) (z : Osc) :
    den a (slowState c z).1 = oscDen r z := by
  rw [← har]
  simp only [den, slowState, slowMix_low, slowMix_high, oscDen]
  ring

theorem slowMix_dist (c u v : ℝ) :
    (∑ i, (slowMix c u v i - center i) ^ 2) = c ^ 2 * (u ^ 2 / 20 + v ^ 2 / 36) := by
  norm_num [slowMix, center, low, high, Fin.sum_univ_four]
  ring

theorem slow_dist (c : ℝ) (z : Osc) :
    distSq (slowState c z) (center, center) =
      c ^ 2 * (magSq z.1 / 20 + magSq z.2 / 36) := by
  simp only [distSq, slowState, slowMix_dist, magSq]
  ring

theorem slow_x {a e η c r : ℝ} (har : a * c = r) (ht : r ^ 2 / 10 = η * e)
    (b : Osc) {z : Osc} (hd : 1 / 2 ≤ oscDen r z) (i : Fin 4) :
    (slowState c b).1 i - η * gx a e (slowState c z).1 (slowState c z).2 i =
      (slowState c (oscQuery r b z)).1 i := by
  unfold gx
  rw [slow_form, slow_den har, oscQuery_eq, ht, oscInv, max_eq_right hd, ← har]
  simp only [slowState, slow_lin]
  simp only [slowMix]
  ring

theorem slow_y {a e η c r : ℝ} (har : a * c = r) (ht : r ^ 2 / 10 = η * e)
    (b : Osc) {z : Osc} (hd : 1 / 2 ≤ oscDen r z) (j : Fin 4) :
    (slowState c b).2 j - η * gy a e (slowState c z).1 j =
      (slowState c (oscQuery r b z)).2 j := by
  unfold gy
  rw [slow_den har, oscQuery_eq, ht, oscInv, max_eq_right hd]
  simp only [slowState, slow_lin]
  simp only [slowMix]
  ring

theorem slow_query {a e η c r : ℝ} (ha : 0 < a) (har : a * c = r)
    (ht : r ^ 2 / 10 = η * e) {b z : Osc} (hd : 1 / 2 ≤ oscDen r z)
    (hz : Feasible (slowState c z)) (hout : Feasible (slowState c (oscQuery r b z))) :
    Query (R a e) (S a) η (slowState c b) (slowState c z)
      (slowState c (oscQuery r b z)) := by
  have hd' : 0 < den a (slowState c z).1 := by
    rw [slow_den har]
    linarith only [hd]
  have fx : (fun i => (slowState c b).1 i - η *
      gx a e (slowState c z).1 (slowState c z).2 i) =
      (slowState c (oscQuery r b z)).1 := funext (slow_x har ht b hd)
  have fy : (fun j => (slowState c b).2 j - η * gy a e (slowState c z).1 j) =
      (slowState c (oscQuery r b z)).2 := funext (slow_y har ht b hd)
  refine reduced_query ha.le hz.1 hz.2 hd' ?_ ?_
  · exact (congrArg (fun v => Projects v (slowState c (oscQuery r b z)).1) fx).mpr
      (projects_self hout.1)
  · exact (congrArg (fun v => Projects v (slowState c (oscQuery r b z)).2) fy).mpr
      (projects_self hout.2)

/-- Both queries of the normalized recursion coincide with the projected game queries. -/
theorem slow_step {a e η c r : ℝ} (ha : 0 < a) (har : a * c = r)
    (ht : r ^ 2 / 10 = η * e) (hc : 0 < c) (hc' : c ≤ 1 / 10)
    (hr : 0 < r) (hr' : r ≤ 1 / 20) {z : Osc} (hz : ‖z‖ ≤ 3) :
    Step (R a e) (S a) η (slowState c z) (slowState c (oscNext r z)) := by
  let u := oscQuery r z z
  have hz4 : ‖z‖ ≤ 4 := hz.trans (by norm_num)
  have hu : ‖u‖ ≤ 4 := oscQuery_bound hr hr' hz hz4
  have hv : ‖oscQuery r z u‖ ≤ 4 := oscQuery_bound hr hr' hz hu
  refine ⟨slowState c u, ?_, ?_⟩
  · exact slow_query ha har ht (b := z) (z := z) (oscDen_lower hr hr' hz4)
      (slow_feasible hc hc' hz4) (slow_feasible hc hc' hu)
  · exact slow_query ha har ht (b := z) (z := u) (oscDen_lower hr hr' hu)
      (slow_feasible hc hc' hu) (slow_feasible hc hc' hv)

/-- The remaining dynamical assertion at an individual normalized scale. -/
def OscTrapped (r : ℝ) : Prop :=
  ∃ q : ℕ → Osc, (∀ n, q (n + 1) = oscNext r (q n)) ∧
    ∀ n, ‖q n‖ ≤ 3 ∧ 1 / 4 ≤ magSq (q n).1

theorem slow_separated {a e η r : ℝ} (ha : 0 < a) (ht : r ^ 2 / 10 = η * e)
    (hr : 0 < r) (hr' : r ≤ 1 / 20) (hra : r ≤ a / 10) (h : OscTrapped r) :
    SeparatedOrbit a e η := by
  let c := r / a
  have hc : 0 < c := div_pos hr ha
  have hc' : c ≤ 1 / 10 := by
    apply (div_le_iff₀ ha).mpr
    linarith only [hra]
  have har : a * c = r := by
    dsimp [c]
    rw [mul_comm, div_mul_cancel₀ _ ha.ne']
  obtain ⟨q, hq, hb⟩ := h
  let p : ℕ → State := fun n => slowState c (q n)
  have hp : Feasible (p 0) := slow_feasible hc hc' ((hb 0).1.trans (by norm_num))
  refine ⟨p, hp, ⟨rfl, ?_⟩, c ^ 2 / 80, by positivity, ?_⟩
  · intro n
    change Step (R a e) (S a) η (slowState c (q n)) (slowState c (q (n + 1)))
    rw [hq n]
    exact slow_step ha har ht hc hc' hr hr' (hb n).1
  · intro n
    change c ^ 2 / 80 ≤ distSq (slowState c (q n)) (center, center)
    rw [slow_dist]
    have hk : 1 / 80 ≤ magSq (q n).1 / 20 + magSq (q n).2 / 36 := by
      linarith only [(hb n).2, magSq_nonneg (q n).2]
    linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg c)]

/-- A uniform neighborhood of zero in normalized scale suffices. In particular,
its radius can be chosen before the payoff parameter and the step size. -/
theorem separation_of_trapping
    (htrap : ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → OscTrapped r)
    {ζ : ℝ} (hz : 0 < ζ) (hz' : ζ < 1) :
    ∃ a e : ℚ, SizeBounds a e ∧ Stopping ζ (S a) ∧
      (∀ i j, |R a e i j| < 1) ∧ ∀ η : ℝ, 0 < η → SeparatedOrbit a e η := by
  obtain ⟨δ, hd, hδ⟩ := htrap
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn
    (show (0 : ℝ) < (1 - ζ) / 1000 by linarith only [hz'])
  have ha1 : (a : ℝ) ≤ 1 / 1000 := by linarith only [ha', hz]
  have hstop : 12 * (a : ℝ) ≤ 1 - ζ := by linarith only [ha, ha']
  let b : ℝ := min δ ((a : ℝ) / 10)
  have hb : 0 < b := lt_min hd (div_pos ha (by norm_num))
  have hba : b ≤ (a : ℝ) / 10 := min_le_right _ _
  have hbd : b ≤ δ := min_le_left _ _
  have hb' : b ≤ 1 / 20 := by linarith only [hba, ha1]
  obtain ⟨e, he, he'⟩ := exists_rat_btwn (show (0 : ℝ) < b ^ 2 / 100 by positivity)
  have hb2 := mul_le_mul hb' hb' hb.le (by norm_num)
  have he1 : (e : ℝ) ≤ 1 / 1000 := by linarith only [he', hb2]
  have hs : SizeBounds a e := ⟨ha, ha1, he, he1⟩
  refine ⟨a, e, hs, stopping ha.le hstop, reward_bound hs, ?_⟩
  intro η hη
  by_cases hbig : 4 ≤ η
  · exact large_separated hs hbig
  have hη' : η < 4 := lt_of_not_ge hbig
  let r : ℝ := Real.sqrt (10 * η * (e : ℝ))
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 10 * η * (e : ℝ) := Real.sq_sqrt (by positivity)
  have hrb : r < b := by
    have hm := mul_lt_mul_of_pos_right hη' he
    have hlt : r ^ 2 < b ^ 2 := by linarith only [hr2, hm, he', he]
    by_contra hn
    have hbr : b ≤ r := le_of_not_gt hn
    have hbb := mul_le_mul hbr hbr hb.le hr.le
    linarith only [hlt, hbb]
  exact slow_separated ha (by linarith only [hr2]) hr (hrb.le.trans hb')
    (hrb.le.trans hba) (hδ r hr (hrb.trans_le hbd))

theorem fails_of_trapping
    (htrap : ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → OscTrapped r)
    {ζ : ℝ} (hz : 0 < ζ) (hz' : ζ < 1) :
    ∃ a e : ℚ, SizeBounds a e ∧ Stopping ζ (S a) ∧
      (∀ i j, |R a e i j| < 1) ∧ ¬ CommonStep (R a e) (S a) := by
  obtain ⟨a, e, h, hs, hr, hsep⟩ := separation_of_trapping htrap hz hz'
  exact ⟨a, e, h, hs, hr, common_fails h.apos.le h.epos hz hs hsep⟩

end RatioEG.Four
end


noncomputable section
namespace RatioEG.Four

/-- A finite prefix can be extended by checking its final index separately. -/
theorem before_succ (P : ℕ → Prop) (n : ℕ) :
    (∀ k < n + 1, P k) ↔ (∀ k < n, P k) ∧ P n := by
  constructor
  · intro h
    exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩
  · rintro ⟨h, hn⟩ k hk
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl | he
    · exact h k hl
    · subst k
      exact hn

/-- An upper exit witnessed by finitely many strict inequalities. -/
def exitSet (c : ℝ) (f : ℕ → ℝ → ℝ) : Set ℝ :=
  {u | ∃ n : ℕ, c < f n u ∧ ∀ k < n, -c < f k u}

theorem exitSet_open (c : ℝ) {f : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (f n)) :
    IsOpen (exitSet c f) := by
  have hfinite (n : ℕ) : IsOpen {u : ℝ | ∀ k < n, -c < f k u} := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : {u : ℝ | ∀ k < n + 1, -c < f k u} =
          {u : ℝ | ∀ k < n, -c < f k u} ∩ {u : ℝ | -c < f n u} := by
        apply Set.ext
        intro u
        exact before_succ (fun k => -c < f k u) n
      rw [he]
      exact ih.inter (isOpen_lt continuous_const (hf n))
  have he : exitSet c f = ⋃ n : ℕ, ({u : ℝ | c < f n u} ∩
      {u : ℝ | ∀ k < n, -c < f k u}) := by
    apply Set.ext
    intro u
    simp only [exitSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [he]
  exact isOpen_iUnion fun n => (isOpen_lt continuous_const (hf n)).inter (hfinite n)

/-- Connectedness supplies a single parameter which admits neither strict exit.
The two implications allow previous touches of the same side of the interval. -/
theorem path_no_exit {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    {f : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (f n))
    (hl : f 0 a < -c) (hr : c < f 0 b) :
    ∃ u ∈ Set.Icc a b,
      (∀ n : ℕ, (∀ k < n, f k u < c) → -c ≤ f n u) ∧
      (∀ n : ℕ, (∀ k < n, -c < f k u) → f n u ≤ c) := by
  let g : ℕ → ℝ → ℝ := fun n u => -f n u
  have hg : ∀ n, Continuous (g n) := fun n => (hf n).neg
  by_contra h
  have cover : Set.Icc a b ⊆ exitSet c f ∪ exitSet c g := by
    intro u hu
    by_cases hp : u ∈ exitSet c f
    · exact Or.inl hp
    right
    by_contra hn
    refine h ⟨u, hu, ?_, ?_⟩
    · intro n prev
      by_contra hbad
      apply hn
      refine ⟨n, ?_, ?_⟩
      · change c < -f n u
        linarith only [hbad]
      · intro k hk
        exact neg_lt_neg (prev k hk)
    · intro n prev
      by_contra hbad
      exact hp ⟨n, lt_of_not_ge hbad, prev⟩
  have rightMem : (Set.Icc a b ∩ exitSet c f).Nonempty :=
    ⟨b, ⟨hab, le_rfl⟩, 0, hr, by simp⟩
  have leftMem : (Set.Icc a b ∩ exitSet c g).Nonempty := by
    refine ⟨a, ⟨le_rfl, hab⟩, 0, ?_, by simp⟩
    change c < -f 0 a
    linarith only [hl]
  have hi : IsPreconnected (Set.Icc a b) := isPreconnected_Icc
  obtain ⟨u, hu⟩ := hi _ _ (exitSet_open c hf) (exitSet_open c hg)
    cover rightMem leftMem
  simp only [Set.mem_inter_iff] at hu
  obtain ⟨_, ⟨n, hn, hprev⟩, ⟨m, hm, gprev⟩⟩ := hu
  dsimp [g] at hm gprev
  rcases lt_trichotomy n m with hnm | he | hmn
  · linarith only [hn, gprev n hnm]
  · subst m
    linarith only [hn, hm, hc]
  · linarith only [hm, hprev m hmn]

theorem continuous_oscInv (r : ℝ) : Continuous (oscInv r) := by
  have hd : Continuous (fun z : Osc => max (1 / 2) (oscDen r z)) := by
    unfold oscDen
    fun_prop
  exact hd.inv₀ (fun z => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (le_max_left _ (oscDen r z))).ne')

theorem continuous_oscField (r : ℝ) : Continuous (oscField r) := by
  have hi := continuous_oscInv r
  have hs : Continuous spin := by
    unfold spin
    fun_prop
  have hp : Continuous pulse := by
    unfold pulse oscNum
    fun_prop
  have hr : Continuous (fun _ : Osc => r) := continuous_const
  exact hi.smul (hs.add ((hr.mul hi).smul hp))

theorem continuous_oscNext (r : ℝ) : Continuous (oscNext r) := by
  have hf := continuous_oscField r
  have ht : Continuous (fun _ : Osc => r ^ 2 / 10) := continuous_const
  have hu : Continuous (fun z : Osc => oscQuery r z z) :=
    continuous_id.add (ht.smul hf)
  exact continuous_id.add (ht.smul (hf.comp hu))

def oscRun (r : ℝ) : ℕ → Osc → Osc
  | 0 => id
  | n + 1 => fun z => oscNext r (oscRun r n z)

theorem continuous_oscRun (r : ℝ) (n : ℕ) : Continuous (oscRun r n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (continuous_oscNext r).comp ih

/-- A one-step exit certificate implies the infinite-horizon dynamical assertion.
The auxiliary predicate contains every constraint except the exit coordinate. -/
theorem osc_trapped_of_exit {r c a b : ℝ} (hc : 0 < c) (hab : a ≤ b)
    {γ : ℝ → Osc} (hγ : Continuous γ) {X : Osc → ℝ} (hX : Continuous X)
    (P : Osc → Prop) (hinit : ∀ u ∈ Set.Icc a b, P (γ u))
    (hl : X (γ a) < -c) (hr : c < X (γ b))
    (hstep : ∀ z : Osc, P z → |X z| ≤ c →
      (‖z‖ ≤ 3 ∧ 1 / 4 ≤ magSq z.1) ∧ P (oscNext r z) ∧
      (X z = -c → X (oscNext r z) < -c) ∧
      (X z = c → c < X (oscNext r z))) : OscTrapped r := by
  let q : ℕ → ℝ → Osc := fun n u => oscRun r n (γ u)
  let f : ℕ → ℝ → ℝ := fun n u => X (q n u)
  have hf : ∀ n, Continuous (f n) := fun n =>
    hX.comp ((continuous_oscRun r n).comp hγ)
  obtain ⟨u, hu, hlo, hhi⟩ := path_no_exit hab hc hf hl hr
  have hold (n : ℕ) : P (q n u) ∧ ∀ k < n, |f k u| < c := by
    induction n with
    | zero => exact ⟨hinit u hu, by simp⟩
    | succ n ih =>
      have pl : ∀ k < n, -c < f k u := fun k hk => (abs_lt.mp (ih.2 k hk)).1
      have pu : ∀ k < n, f k u < c := fun k hk => (abs_lt.mp (ih.2 k hk)).2
      have hx : |f n u| ≤ c := abs_le.mpr ⟨hlo n pu, hhi n pl⟩
      obtain ⟨_, hp, hdown, hup⟩ := hstep (q n u) ih.1 hx
      refine ⟨hp, (before_succ (fun k => |f k u| < c) n).mpr
        ⟨ih.2, abs_lt.mpr ⟨?_, ?_⟩⟩⟩
      · by_contra hn
        have he : f n u = -c := le_antisymm (le_of_not_gt hn) (hlo n pu)
        have ht : f n u < c := by linarith only [he, hc]
        have hu' := hlo (n + 1) ((before_succ (fun k => f k u < c) n).mpr ⟨pu, ht⟩)
        exact (not_lt_of_ge hu') (hdown he)
      · by_contra hn
        have he : f n u = c := le_antisymm (hhi n pl) (le_of_not_gt hn)
        have ht : -c < f n u := by linarith only [he, hc]
        have hl' := hhi (n + 1) ((before_succ (fun k => -c < f k u) n).mpr ⟨pl, ht⟩)
        exact (not_lt_of_ge hl') (hup he)
  refine ⟨fun n => q n u, fun _ => rfl, ?_⟩
  intro n
  have hn := (hold (n + 1)).2 n (Nat.lt_succ_self n)
  exact (hstep (q n u) (hold n).1 hn.le).1

/-- The two real components of -i times the cubed conjugate of the first
oscillator multiplied by the second oscillator. -/
def phaseK (z : Osc) : ℝ :=
  (z.1.1 ^ 3 - 3 * z.1.1 * z.1.2 ^ 2) * z.2.2 +
  (z.1.2 ^ 3 - 3 * z.1.1 ^ 2 * z.1.2) * z.2.1

def phaseJ (z : Osc) : ℝ :=
  (z.1.2 ^ 3 - 3 * z.1.1 ^ 2 * z.1.2) * z.2.2 -
  (z.1.1 ^ 3 - 3 * z.1.1 * z.1.2 ^ 2) * z.2.1

def devX (z : Osc) : ℝ := 11 * magSq z.1 + magSq z.2 - 12

def devY (z : Osc) : ℝ := magSq z.2 - magSq z.1

def driftX (z : Osc) : ℝ := 20 * phaseK z - 11 * magSq z.1 - 9 * magSq z.2

def driftY (z : Osc) : ℝ := 8 * phaseK z + magSq z.1 - 9 * magSq z.2

def driftJ (z : Osc) : ℝ := -6 * phaseJ z + 5 / 2 * devY z * phaseK z

theorem phase_identity (z : Osc) :
    phaseK z ^ 2 + phaseJ z ^ 2 = magSq z.1 ^ 3 * magSq z.2 := by
  unfold phaseK phaseJ magSq
  ring

def boxRad : ℝ := 1 / 10000

theorem boxRad_pos : 0 < boxRad := by norm_num [boxRad]

theorem square_of_abs_bound {x c : ℝ} (h : |x| ≤ c) : x ^ 2 ≤ c ^ 2 := by
  have h1 := sub_nonneg.mpr (abs_le.mp h).2
  have h2 : 0 ≤ c + x := by linarith only [(abs_le.mp h).1]
  linarith only [mul_nonneg h1 h2]

/-- The square identity gives a quadratic error without differentiating a square root. -/
theorem phase_linear {i j k l : ℝ}
    (hi : |i - 1| ≤ boxRad) (hj : |j - 1| ≤ boxRad)
    (hd : |j - i| ≤ boxRad) (hl : |l| ≤ boxRad)
    (hk : 1 / 2 ≤ k) (hid : k ^ 2 + l ^ 2 = i ^ 3 * j) :
    |k - (1 + (3 * (i - 1) + (j - 1)) / 2)| ≤ boxRad / 100 := by
  have hi' := abs_le.mp hi
  have hj' := abs_le.mp hj
  have hs : boxRad ≤ 1 / 10 := by norm_num [boxRad]
  have ha : 9 / 10 ≤ i := by linarith only [hi'.1, hs]
  have ha' : 9 / 10 ≤ (i + j) / 2 := by linarith only [hi'.1, hj'.1, hs]
  let b := i * (i + j) / 2
  have hb : 1 / 2 ≤ b := by
    have hm := mul_le_mul ha ha' (by norm_num) (by linarith only [ha])
    dsimp [b]
    linarith only [hm]
  have hi2 : i ^ 2 ≤ 4 := by
    have h : |i| ≤ 2 := abs_le.mpr ⟨by linarith only [ha], by linarith only [hi'.2, hs]⟩
    linarith only [square_of_abs_bound h]
  have he : b ^ 2 - k ^ 2 = i ^ 2 * (j - i) ^ 2 / 4 + l ^ 2 := by
    dsimp [b]
    linarith only [hid]
  have hnon : 0 ≤ b ^ 2 - k ^ 2 := by
    rw [he]
    positivity
  have hbound : b ^ 2 - k ^ 2 ≤ 2 * boxRad ^ 2 := by
    have hm := mul_le_mul hi2 (square_of_abs_bound hd) (sq_nonneg _) (by norm_num)
    linarith only [hm, square_of_abs_bound hl, he]
  have hlo : 0 ≤ b - k := by
    by_contra hn
    have h1 : 0 < k - b := by linarith only [hn]
    have h2 : 0 < k + b := by linarith only [hk, hb]
    linarith only [mul_pos h1 h2, hnon]
  have hhi : b - k ≤ 2 * boxRad ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ b + k by linarith only [hb, hk]) hlo
    linarith only [hm, hbound]
  have ht : |(i - 1) + (j - 1)| ≤ 2 * boxRad := by
    apply abs_le.mpr
    constructor <;> linarith only [hi'.1, hi'.2, hj'.1, hj'.2]
  have hm := mul_le_mul hi ht (abs_nonneg _) boxRad_pos.le
  rw [← abs_mul] at hm
  simp only [b, boxRad] at hlo hhi hm ⊢
  apply abs_le.mpr
  constructor <;> linarith only [hlo, hhi, (abs_le.mp hm).1, (abs_le.mp hm).2]

theorem pair_small {p : ℝ × ℝ} (h : magSq p ≤ 2) :
    |p.1| ≤ 2 ∧ |p.2| ≤ 2 := by
  have bound (x : ℝ) (hx : x ^ 2 ≤ 2) : |x| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith only [hx, sq_nonneg (x + 1), sq_nonneg (x - 1)]
  unfold magSq at h
  exact ⟨bound _ (by linarith only [h, sq_nonneg p.2]),
    bound _ (by linarith only [h, sq_nonneg p.1])⟩

structure TrapBox (z : Osc) : Prop where
  k : 1 / 2 ≤ phaseK z
  x : |devX z| ≤ boxRad
  y : |devY z| ≤ boxRad
  j : |phaseJ z| ≤ boxRad

structure BoxSigns (z : Osc) : Prop where
  small : ‖z‖ < 3
  away : 1 / 4 < magSq z.1
  positive : 1 / 2 < phaseK z
  xlo : devX z = -boxRad → driftX z < 0
  xhi : devX z = boxRad → 0 < driftX z
  ylo : devY z = -boxRad → 0 < driftY z
  yhi : devY z = boxRad → driftY z < 0
  jlo : phaseJ z = -boxRad → 0 < driftJ z
  jhi : phaseJ z = boxRad → driftJ z < 0

/-- Strict signs at every face of the limiting box. Only X points outward. -/
theorem limiting_box_signs {z : Osc} (h : TrapBox z) : BoxSigns z := by
  have hx := abs_le.mp h.x
  have hy := abs_le.mp h.y
  unfold devX at hx
  unfold devY at hy
  have hi : |magSq z.1 - 1| ≤ boxRad := by
    apply abs_le.mpr
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]
  have hj : |magSq z.2 - 1| ≤ boxRad := by
    apply abs_le.mpr
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]
  have he := abs_le.mp (phase_linear hi hj h.y h.j h.k (phase_identity z))
  have hi' := abs_le.mp hi
  have hj' := abs_le.mp hj
  have hs : boxRad ≤ 1 / 10 := by norm_num [boxRad]
  have hki : 1 / 2 < phaseK z := by linarith only [he.1, hi'.1, hj'.1, hs]
  have hku : phaseK z < 2 := by linarith only [he.2, hi'.2, hj'.2, hs]
  have hn : ‖z‖ ≤ 2 := by
    apply (osc_norm_le z 2).mpr
    exact ⟨pair_small (by linarith only [hi'.2, hs]),
      pair_small (by linarith only [hj'.2, hs])⟩
  have hyk : |devY z * phaseK z| ≤ boxRad * 2 := by
    rw [abs_mul, abs_of_pos (show 0 < phaseK z by linarith only [hki])]
    exact mul_le_mul h.y hku.le (by linarith only [hki]) boxRad_pos.le
  refine ⟨by linarith only [hn], by linarith only [hi'.1, hs], hki,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hh
    unfold devX at hh
    unfold driftX
    linarith only [hh, hy.1, he.2, boxRad_pos]
  · intro hh
    unfold devX at hh
    unfold driftX
    linarith only [hh, hy.2, he.1, boxRad_pos]
  · intro hh
    unfold devY at hh
    unfold driftY
    linarith only [hh, hx.1, he.1, boxRad_pos]
  · intro hh
    unfold devY at hh
    unfold driftY
    linarith only [hh, hx.2, he.2, boxRad_pos]
  · intro hh
    unfold driftJ
    linarith only [hh, (abs_le.mp hyk).1, boxRad_pos]
  · intro hh
    unfold driftJ
    linarith only [hh, (abs_le.mp hyk).2, boxRad_pos]

/-- A path transverse to the exit faces at scale zero. -/
def entry (s : ℝ) : Osc := ((s, 0), (0, s))

theorem continuous_entry : Continuous entry := by
  unfold entry
  fun_prop

theorem entry_side {s : ℝ} (hs : s ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) :
    ‖entry s‖ < 3 ∧ 1 / 2 < phaseK (entry s) ∧
      |devY (entry s)| < boxRad ∧ |phaseJ (entry s)| < boxRad := by
  have ha : |s| ≤ 2 := abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  have hn : ‖entry s‖ ≤ 2 := by
    apply (osc_norm_le _ _).mpr
    exact ⟨⟨ha, by norm_num [entry]⟩, ⟨by norm_num [entry], ha⟩⟩
  have h2 := mul_le_mul hs.1 hs.1 (by norm_num) (by linarith only [hs.1])
  have h4 := mul_le_mul h2 h2 (by norm_num) (by linarith only [h2])
  have hy : devY (entry s) = 0 := by simp [devY, entry, magSq]
  have hj : phaseJ (entry s) = 0 := by simp [phaseJ, entry]
  refine ⟨by linarith only [hn], ?_, ?_, ?_⟩
  · simp only [phaseK, entry]
    linarith only [h4]
  · rw [hy, abs_zero]
    exact boxRad_pos
  · rw [hj, abs_zero]
    exact boxRad_pos

theorem entry_left : devX (entry (9 / 10)) < -boxRad := by
  norm_num [devX, magSq, entry, boxRad]

theorem entry_right : boxRad < devX (entry (11 / 10)) := by
  norm_num [devX, magSq, entry, boxRad]

open Set in
/-- Compactness turns local strict inequalities into a common neighborhood of zero. -/
theorem uniform_at_zero {T : Type*} [TopologicalSpace T] {s : Set T}
    (hs : IsCompact s) (p : ℝ × T → Prop)
    (hp : ∀ z ∈ s, ∀ᶠ w in 𝓝 ((0 : ℝ), z), p w) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ s, p (r, z) := by
  have ht : ({0} : Set ℝ) ×ˢ s ⊆ interior {w | p w} := by
    rintro ⟨r, z⟩ ⟨hr, hz⟩
    change r = (0 : ℝ) at hr
    subst r
    exact mem_interior_iff_mem_nhds.mpr (hp z hz)
  obtain ⟨u, v, hu, _, h0, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior ht
  have hu0 : (0 : ℝ) ∈ u := h0 (Set.mem_singleton 0)
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ u := hu.mem_nhds hu0
  exact he.mono fun r hr z hz =>
    interior_subset (huv (show (r, z) ∈ u ×ˢ v from ⟨hr, hv hz⟩))

theorem near_closed_imp {T : Type*} [TopologicalSpace T] {x : T}
    {p q : T → Prop} (hp : IsClosed {w | p w})
    (hq : p x → ∀ᶠ y in 𝓝 x, q y) : ∀ᶠ y in 𝓝 x, p y → q y := by
  by_cases hx : p x
  · exact (hq hx).mono fun _ hy _ => hy
  · have he : ∀ᶠ y in 𝓝 x, ¬p y := hp.isOpen_compl.mem_nhds hx
    exact he.mono fun _ hy hy' => False.elim (hy hy')

end RatioEG.Four
end



noncomputable section
namespace RatioEG.Four

abbrev Param := ℝ × Osc

def tick (r : ℝ) : ℝ := r ^ 2 / 10

def advance (w : Param) : Param := (w.1, oscNext w.1 w.2)

theorem advance_zero (z : Osc) : advance (0, z) = (0, z) := by
  simp [advance, oscNext, oscQuery]

theorem continuous_spin : Continuous spin := by
  unfold spin
  fun_prop

theorem continuous_pulse : Continuous pulse := by
  unfold pulse oscNum
  fun_prop

theorem continuous_tick : Continuous tick := by
  unfold tick
  fun_prop

theorem continuous_joint_inv : Continuous (fun w : Param => oscInv w.1 w.2) := by
  have hd : Continuous (fun w : Param => max (1 / 2) (oscDen w.1 w.2)) := by
    unfold oscDen
    fun_prop
  exact hd.inv₀ fun w => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (le_max_left _ (oscDen w.1 w.2))).ne'

theorem continuous_joint_field : Continuous (fun w : Param => oscField w.1 w.2) := by
  have hi := continuous_joint_inv
  have hs : Continuous (fun w : Param => spin w.2) := continuous_spin.comp continuous_snd
  have hp : Continuous (fun w : Param => pulse w.2) := continuous_pulse.comp continuous_snd
  exact hi.smul (hs.add ((continuous_fst.mul hi).smul hp))

def predict (w : Param) : Param := (w.1, oscQuery w.1 w.2 w.2)

theorem continuous_predict : Continuous predict := by
  have ht : Continuous (fun w : Param => tick w.1) := continuous_tick.comp continuous_fst
  exact continuous_fst.prodMk (continuous_snd.add (ht.smul continuous_joint_field))

def firstField (w : Param) : Osc := oscField w.1 w.2

def secondField : Param → Osc := firstField ∘ predict

theorem continuous_firstField : Continuous firstField := continuous_joint_field

theorem continuous_secondField : Continuous secondField :=
  continuous_firstField.comp continuous_predict

set_option maxHeartbeats 1000000 in
theorem continuous_advance : Continuous advance := by
  have ht : Continuous (fun w : Param => tick w.1) := continuous_tick.comp continuous_fst
  change Continuous (fun w : Param => (w.1, w.2 + tick w.1 • secondField w))
  exact continuous_fst.prodMk (continuous_snd.add (ht.smul continuous_secondField))

theorem continuous_magSq : Continuous magSq := by
  unfold magSq
  fun_prop

theorem continuous_phaseK : Continuous phaseK := by
  unfold phaseK
  fun_prop

theorem continuous_phaseJ : Continuous phaseJ := by
  unfold phaseJ
  fun_prop

theorem continuous_devX : Continuous devX := by
  unfold devX magSq
  fun_prop

theorem continuous_devY : Continuous devY := by
  unfold devY magSq
  fun_prop

theorem near_upper {T : Type*} [TopologicalSpace T] {f : T → ℝ} {x : T} {a : ℝ}
    (hf : Continuous f) (h : f x < a) : ∀ᶠ y in 𝓝 x, f y < a :=
  hf.continuousAt.eventually (gt_mem_nhds h)

theorem near_lower {T : Type*} [TopologicalSpace T] {f : T → ℝ} {x : T} {a : ℝ}
    (hf : Continuous f) (h : a < f x) : ∀ᶠ y in 𝓝 x, a < f y :=
  hf.continuousAt.eventually (lt_mem_nhds h)

def adjust (f g : Param → ℝ) (w : Param) : ℝ :=
  f w + tick w.1 ^ 2 * g w

theorem adjust_zero (f g : Param → ℝ) (z : Osc) : adjust f g (0, z) = f (0, z) := by
  simp [adjust, tick]

/-- At a stable face the sign controls the step. In the interior continuity suffices. -/
theorem near_inward {f g : Param → ℝ} (hf : Continuous f) (hg : Continuous g)
    {z : Osc} {b : ℝ} (h : |f (0, z)| ≤ b)
    (hl : f (0, z) = -b → 0 < g (0, z))
    (hu : f (0, z) = b → g (0, z) < 0) :
    ∀ᶠ w in 𝓝 ((0 : ℝ), z), |f w| ≤ b → |adjust f g w| ≤ b := by
  have ha : Continuous (adjust f g) := by
    unfold adjust tick
    fun_prop
  have hlo : ∀ᶠ w in 𝓝 ((0 : ℝ), z), -b ≤ f w → -b ≤ adjust f g w := by
    rcases (abs_le.mp h).1.eq_or_lt with he | ht
    · filter_upwards [near_lower hg (hl he.symm)] with w hw
      intro hw'
      unfold adjust
      exact hw'.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hw.le))
    · have hh : -b < adjust f g (0, z) := by rw [adjust_zero]; exact ht
      exact (near_lower ha hh).mono fun _ hw _ => hw.le
  have hhi : ∀ᶠ w in 𝓝 ((0 : ℝ), z), f w ≤ b → adjust f g w ≤ b := by
    rcases (abs_le.mp h).2.eq_or_lt with he | ht
    · filter_upwards [near_upper hg (hu he)] with w hw
      intro hw'
      unfold adjust
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (sq_nonneg _) hw.le)).trans hw'
    · have hh : adjust f g (0, z) < b := by rw [adjust_zero]; exact ht
      exact (near_upper ha hh).mono fun _ hw _ => hw.le
  filter_upwards [hlo, hhi] with w hw hw'
  intro hb
  exact abs_le.mpr ⟨hw (abs_le.mp hb).1, hw' (abs_le.mp hb).2⟩

theorem near_outward {f g : Param → ℝ} (hf : Continuous f) (hg : Continuous g)
    {z : Osc} {b : ℝ}
    (hl : f (0, z) = -b → g (0, z) < 0)
    (hu : f (0, z) = b → 0 < g (0, z)) :
    ∀ᶠ w in 𝓝 ((0 : ℝ), z), 0 < w.1 →
      (f w = -b → adjust f g w < -b) ∧ (f w = b → b < adjust f g w) := by
  have hlo : ∀ᶠ w in 𝓝 ((0 : ℝ), z), f w = -b → g w < 0 :=
    near_closed_imp (p := fun w => f w = -b) (q := fun w => g w < 0)
      (isClosed_eq hf continuous_const) (fun h => near_upper hg (hl h))
  have hhi : ∀ᶠ w in 𝓝 ((0 : ℝ), z), f w = b → 0 < g w :=
    near_closed_imp (p := fun w => f w = b) (q := fun w => 0 < g w)
      (isClosed_eq hf continuous_const) (fun h => near_lower hg (hu h))
  filter_upwards [hlo, hhi] with w hw hw'
  intro hr
  have ht : 0 < tick w.1 ^ 2 := by unfold tick; positivity
  constructor
  · intro he
    unfold adjust
    linarith only [he, mul_neg_of_pos_of_neg ht (hw he)]
  · intro he
    unfold adjust
    linarith only [he, mul_pos ht (hw' he)]

/-- A drift is represented by a continuous function even at scale zero.
The asserted identity at positive scales concerns the actual two-query map. -/
def ScaledDrift (C : Param → Osc) (f d : Osc → ℝ) : Prop :=
  ∃ g : Param → ℝ, Continuous g ∧ (∀ z, g (0, z) = d z) ∧
    ∀ w : Param, 0 < w.1 → w.1 ≤ 1 / 20 → ‖w.2‖ ≤ 3 →
      f (C (advance w)) = adjust (f ∘ C) g w

structure DriftChart (C : Param → Osc) : Prop where
  cont : Continuous C
  zero : ∀ z, C (0, z) = z
  x : ScaledDrift C devX driftX
  y : ScaledDrift C devY driftY
  j : ScaledDrift C phaseJ driftJ

def InSides (z v : Osc) : Prop :=
  ‖z‖ ≤ 3 ∧ 1 / 2 ≤ phaseK v ∧ |devY v| ≤ boxRad ∧ |phaseJ v| ≤ boxRad

def StepClaims (C : Param → Osc) (w : Param) : Prop :=
  0 < w.1 → w.1 ≤ 1 / 20 →
    (‖w.2‖ ≤ 3 ∧ 1 / 4 ≤ magSq w.2.1) ∧
    InSides (advance w).2 (C (advance w)) ∧
    (devX (C w) = -boxRad → devX (C (advance w)) < -boxRad) ∧
    (devX (C w) = boxRad → boxRad < devX (C (advance w)))

theorem closed_sides_box {C : Param → Osc} (hc : Continuous C) :
    IsClosed {w : Param | InSides w.2 (C w) ∧ |devX (C w)| ≤ boxRad} := by
  have hn : Continuous (fun w : Param => ‖w.2‖) := continuous_snd.norm
  have hk : Continuous (fun w => phaseK (C w)) := continuous_phaseK.comp hc
  have hy : Continuous (fun w => |devY (C w)|) := (continuous_devY.comp hc).abs
  have hj : Continuous (fun w => |phaseJ (C w)|) := (continuous_phaseJ.comp hc).abs
  have hx : Continuous (fun w => |devX (C w)|) := (continuous_devX.comp hc).abs
  have hs : IsClosed {w : Param | InSides w.2 (C w)} := by
    exact (isClosed_le hn continuous_const).inter
      ((isClosed_le continuous_const hk).inter
        ((isClosed_le hy continuous_const).inter (isClosed_le hj continuous_const)))
  exact hs.inter (isClosed_le hx continuous_const)

/-- Strict inequalities on the limiting box give a local one-step certificate. -/
theorem near_step_claims {C : Param → Osc} (h : DriftChart C) (z : Osc) :
    ∀ᶠ w in 𝓝 ((0 : ℝ), z),
      (InSides w.2 (C w) ∧ |devX (C w)| ≤ boxRad) → StepClaims C w := by
  by_cases h0 : InSides z (C (0, z)) ∧ |devX (C (0, z))| ≤ boxRad
  case neg =>
    exact near_closed_imp (p := fun w : Param => InSides w.2 (C w) ∧
      |devX (C w)| ≤ boxRad) (q := StepClaims C) (closed_sides_box h.cont)
      (fun hx => False.elim (h0 hx))
  rw [h.zero] at h0
  have hb : TrapBox z := ⟨h0.1.2.1, h0.2, h0.1.2.2.1, h0.1.2.2.2⟩
  have hs := limiting_box_signs hb
  obtain ⟨dx, hdx, hx0, hxstep⟩ := h.x
  obtain ⟨dy, hdy, hy0, hystep⟩ := h.y
  obtain ⟨dj, hdj, hj0, hjstep⟩ := h.j
  have hn : ∀ᶠ w in 𝓝 ((0 : ℝ), z), ‖(advance w).2‖ < 3 := by
    refine near_upper (f := fun w => ‖(advance w).2‖) continuous_advance.snd.norm ?_
    rw [advance_zero]
    exact hs.small
  have hk : ∀ᶠ w in 𝓝 ((0 : ℝ), z), 1 / 2 < phaseK (C (advance w)) := by
    refine near_lower (f := fun w => phaseK (C (advance w)))
      (continuous_phaseK.comp (h.cont.comp continuous_advance)) ?_
    rw [advance_zero, h.zero]
    exact hs.positive
  have ha : ∀ᶠ w in 𝓝 ((0 : ℝ), z), 1 / 4 < magSq w.2.1 := by
    exact near_lower (f := fun w : Param => magSq w.2.1)
      (continuous_magSq.comp continuous_snd.fst) hs.away
  have hy : ∀ᶠ w in 𝓝 ((0 : ℝ), z), |devY (C w)| ≤ boxRad →
      |adjust (devY ∘ C) dy w| ≤ boxRad := by
    refine near_inward (continuous_devY.comp h.cont) hdy ?_ ?_ ?_
    · simpa only [Function.comp_apply, h.zero] using hb.y
    · intro he
      rw [hy0]
      exact hs.ylo (by simpa only [Function.comp_apply, h.zero] using he)
    · intro he
      rw [hy0]
      exact hs.yhi (by simpa only [Function.comp_apply, h.zero] using he)
  have hj : ∀ᶠ w in 𝓝 ((0 : ℝ), z), |phaseJ (C w)| ≤ boxRad →
      |adjust (phaseJ ∘ C) dj w| ≤ boxRad := by
    refine near_inward (continuous_phaseJ.comp h.cont) hdj ?_ ?_ ?_
    · simpa only [Function.comp_apply, h.zero] using hb.j
    · intro he
      rw [hj0]
      exact hs.jlo (by simpa only [Function.comp_apply, h.zero] using he)
    · intro he
      rw [hj0]
      exact hs.jhi (by simpa only [Function.comp_apply, h.zero] using he)
  have hx : ∀ᶠ w in 𝓝 ((0 : ℝ), z), 0 < w.1 →
      (devX (C w) = -boxRad → adjust (devX ∘ C) dx w < -boxRad) ∧
      (devX (C w) = boxRad → boxRad < adjust (devX ∘ C) dx w) := by
    refine near_outward (continuous_devX.comp h.cont) hdx ?_ ?_
    · intro he
      rw [hx0]
      exact hs.xlo (by simpa only [Function.comp_apply, h.zero] using he)
    · intro he
      rw [hx0]
      exact hs.xhi (by simpa only [Function.comp_apply, h.zero] using he)
  filter_upwards [hn, hk, ha, hy, hj, hx] with w hn' hk' ha' hy' hj' hx'
  intro hw hr hr'
  refine ⟨⟨hw.1.1, ha'.le⟩, ⟨hn'.le, hk'.le, ?_, ?_⟩, ?_⟩
  · rw [hystep w hr hr' hw.1.1]
    exact hy' hw.1.2.2.1
  · rw [hjstep w hr hr' hw.1.1]
    exact hj' hw.1.2.2.2
  · rw [hxstep w hr hr' hw.1.1]
    exact hx' hr

theorem near_entry_sides {C : Param → Osc} (h : DriftChart C)
    {s : ℝ} (hs : s ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) :
    ∀ᶠ w in 𝓝 ((0 : ℝ), s), InSides (entry w.2) (C (w.1, entry w.2)) := by
  have he := entry_side hs
  let v : ℝ × ℝ → Osc := fun w => C (w.1, entry w.2)
  have hv : Continuous v := h.cont.comp
    (continuous_fst.prodMk (continuous_entry.comp continuous_snd))
  have hv0 : v (0, s) = entry s := h.zero _
  have hn : ∀ᶠ w in 𝓝 ((0 : ℝ), s), ‖entry w.2‖ < 3 :=
    near_upper (f := fun w : ℝ × ℝ => ‖entry w.2‖)
      (continuous_entry.comp continuous_snd).norm he.1
  have hk : ∀ᶠ w in 𝓝 ((0 : ℝ), s), 1 / 2 < phaseK (v w) := by
    refine near_lower (f := fun w => phaseK (v w)) (continuous_phaseK.comp hv) ?_
    rw [hv0]
    exact he.2.1
  have hy : ∀ᶠ w in 𝓝 ((0 : ℝ), s), |devY (v w)| < boxRad := by
    refine near_upper (f := fun w => |devY (v w)|) (continuous_devY.comp hv).abs ?_
    rw [hv0]
    exact he.2.2.1
  have hj : ∀ᶠ w in 𝓝 ((0 : ℝ), s), |phaseJ (v w)| < boxRad := by
    refine near_upper (f := fun w => |phaseJ (v w)|) (continuous_phaseJ.comp hv).abs ?_
    rw [hv0]
    exact he.2.2.2
  filter_upwards [hn, hk, hy, hj] with w hw hk' hy' hj'
  exact ⟨hw.le, hk'.le, hy'.le, hj'.le⟩

/-- A continuous extension of the three scaled changes suffices uniformly for
all sufficiently small positive scales. No error is summed over time. -/
theorem trapping_of_chart {C : Param → Osc} (h : DriftChart C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → OscTrapped r := by
  have hstep := uniform_at_zero (isCompact_closedBall (0 : Osc) 3)
    (fun w : Param => (InSides w.2 (C w) ∧ |devX (C w)| ≤ boxRad) → StepClaims C w)
    (fun z _ => near_step_claims h z)
  have hinit := uniform_at_zero
    (s := Set.Icc (9 / 10 : ℝ) (11 / 10)) isCompact_Icc
    (fun w : ℝ × ℝ => InSides (entry w.2) (C (w.1, entry w.2)))
    (fun _ hs => near_entry_sides h hs)
  have hl : ∀ᶠ r : ℝ in 𝓝 0, devX (C (r, entry (9 / 10))) < -boxRad := by
    refine near_upper (f := fun r => devX (C (r, entry (9 / 10))))
      (continuous_devX.comp (h.cont.comp (continuous_id.prodMk continuous_const))) ?_
    rw [h.zero]
    exact entry_left
  have hr : ∀ᶠ r : ℝ in 𝓝 0, boxRad < devX (C (r, entry (11 / 10))) := by
    refine near_lower (f := fun r => devX (C (r, entry (11 / 10))))
      (continuous_devX.comp (h.cont.comp (continuous_id.prodMk continuous_const))) ?_
    rw [h.zero]
    exact entry_right
  have hall : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → OscTrapped r := by
    filter_upwards [hstep, hinit, hl, hr, gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20)]
      with r hstep' hinit' hl' hr' hrsmall
    intro hrpos
    have hX : Continuous (fun z : Osc => devX (C (r, z))) :=
      continuous_devX.comp (h.cont.comp (continuous_const.prodMk continuous_id))
    refine osc_trapped_of_exit (r := r) (a := 9 / 10) (b := 11 / 10)
      boxRad_pos (by norm_num) continuous_entry hX
      (fun z => InSides z (C (r, z))) hinit' hl' hr' ?_
    intro z hz hx
    have hmem : z ∈ Metric.closedBall (0 : Osc) 3 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.1
    exact hstep' z hmem ⟨hz, hx⟩ hrpos hrsmall.le
  change {r : ℝ | 0 < r → OscTrapped r} ∈ 𝓝 0 at hall
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨δ, hd, ?_⟩
  intro r hrpos hrlt
  have hm : r ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hrpos]
    exact hrlt
  exact hδ hm hrpos

end RatioEG.Four
end


noncomputable section
namespace RatioEG.Four

/-- The resonant cubic in real oscillator coordinates. -/
def resonant (z : Osc) : Osc :=
  let a := z.1.1
  let b := z.1.2
  let c := z.2.1
  let d := z.2.2
  ((-magSq z.1 * b / 12 + ((a ^ 2 - b ^ 2) * d - 2 * a * b * c) / 20,
    magSq z.1 * a / 12 - ((a ^ 2 - b ^ 2) * c + 2 * a * b * d) / 20),
   (9 / 20 * (b ^ 3 - 3 * a ^ 2 * b) - magSq z.2 * d / 4,
    9 / 20 * (a ^ 3 - 3 * a * b ^ 2) + magSq z.2 * c / 4))

def normalVel (z : Osc) : Osc := spin (spin z) + (10 : ℝ) • resonant z

/-- The speed multiplying the common rotation may depend on the predictor.
Only its limit matters for the invariant polynomials. -/
structure NormalForm (C : Param → Osc) (speed : Param → ℝ) (E : Param → Osc) : Prop where
  cont : Continuous C
  zero : ∀ z, C (0, z) = z
  speed_cont : Continuous speed
  speed_zero : ∀ z, speed (0, z) = 1
  err_cont : Continuous E
  err_zero : ∀ z, E (0, z) = normalVel z
  step : ∀ w : Param, 0 < w.1 → w.1 ≤ 1 / 20 → ‖w.2‖ ≤ 3 →
    C (advance w) = C w + tick w.1 • (speed w • spin (C w) + tick w.1 • E w)

/-- Exact finite Taylor identities produce a continuous scaled change. -/
theorem scaled_of_normal {C : Param → Osc} {speed : Param → ℝ} {E : Param → Osc}
    (h : NormalForm C speed E) (f d : Osc → ℝ) (linF : Osc → Osc → ℝ)
    (tailF : Osc → Osc → ℝ → ℝ)
    (hl : Continuous (fun p : Osc × Osc => linF p.1 p.2))
    (ht : Continuous (fun p : (Osc × Osc) × ℝ => tailF p.1.1 p.1.2 p.2))
    (hexp : ∀ (z v : Osc) (t : ℝ),
      f (z + t • v) = f z + t * linF z v + t ^ 2 * tailF z v t)
    (hrot : ∀ (z v : Osc) (a t : ℝ),
      linF z (a • spin z + t • v) = t * linF z v)
    (hlim : ∀ z : Osc, linF z (normalVel z) + tailF z (spin z) 0 = d z) :
    ScaledDrift C f d := by
  let v : Param → Osc := fun w => speed w • spin (C w) + tick w.1 • E w
  have htick : Continuous (fun w : Param => tick w.1) := continuous_tick.comp continuous_fst
  have hv : Continuous v := (h.speed_cont.smul (continuous_spin.comp h.cont)).add
    (htick.smul h.err_cont)
  let g : Param → ℝ := fun w => linF (C w) (E w) + tailF (C w) (v w) (tick w.1)
  have hg : Continuous g := (hl.comp (h.cont.prodMk h.err_cont)).add
    (ht.comp ((h.cont.prodMk hv).prodMk htick))
  refine ⟨g, hg, ?_, ?_⟩
  · intro z
    have hv0 : v (0, z) = spin z := by
      simp [v, h.zero, h.speed_zero, tick]
    have ht0 : tick 0 = 0 := by norm_num [tick]
    simp only [g, h.zero, h.err_zero, hv0, ht0]
    exact hlim z
  · intro w hr hr' hz
    rw [h.step w hr hr' hz, hexp, hrot]
    simp only [adjust, Function.comp_apply, g, v]
    ring

theorem move_eq (z v : Osc) (t : ℝ) :
    z + t • v = ((z.1.1 + t * v.1.1, z.1.2 + t * v.1.2),
      (z.2.1 + t * v.2.1, z.2.2 + t * v.2.2)) := rfl

theorem spin_move_eq (z v : Osc) (a t : ℝ) :
    a • spin z + t • v =
      ((a * (-z.1.2) + t * v.1.1, a * z.1.1 + t * v.1.2),
       (a * (-(3 * z.2.2)) + t * v.2.1, a * (3 * z.2.1) + t * v.2.2)) := rfl

def pairDot (z v : ℝ × ℝ) : ℝ := z.1 * v.1 + z.2 * v.2

def slopeX (z v : Osc) : ℝ := 2 * (11 * pairDot z.1 v.1 + pairDot z.2 v.2)

def tailX (_z v : Osc) (_t : ℝ) : ℝ := 11 * magSq v.1 + magSq v.2

def slopeY (z v : Osc) : ℝ := 2 * (pairDot z.2 v.2 - pairDot z.1 v.1)

def tailY (_z v : Osc) (_t : ℝ) : ℝ := magSq v.2 - magSq v.1

theorem scaled_X {C : Param → Osc} {speed : Param → ℝ} {E : Param → Osc}
    (h : NormalForm C speed E) : ScaledDrift C devX driftX := by
  refine scaled_of_normal h devX driftX slopeX tailX ?_ ?_ ?_ ?_ ?_
  · unfold slopeX pairDot
    fun_prop
  · unfold tailX magSq
    fun_prop
  · intro z v t
    rw [move_eq]
    simp only [devX, slopeX, pairDot, tailX, magSq]
    ring
  · intro z v a t
    rw [spin_move_eq]
    simp only [slopeX, pairDot]
    ring
  · intro z
    unfold normalVel
    rw [move_eq]
    simp only [slopeX, pairDot, tailX, spin, resonant, driftX, phaseK, magSq]
    ring

theorem scaled_Y {C : Param → Osc} {speed : Param → ℝ} {E : Param → Osc}
    (h : NormalForm C speed E) : ScaledDrift C devY driftY := by
  refine scaled_of_normal h devY driftY slopeY tailY ?_ ?_ ?_ ?_ ?_
  · unfold slopeY pairDot
    fun_prop
  · unfold tailY magSq
    fun_prop
  · intro z v t
    rw [move_eq]
    simp only [devY, slopeY, pairDot, tailY, magSq]
    ring
  · intro z v a t
    rw [spin_move_eq]
    simp only [slopeY, pairDot]
    ring
  · intro z
    unfold normalVel
    rw [move_eq]
    simp only [slopeY, pairDot, tailY, spin, resonant, driftY, phaseK, magSq]
    ring

/-- First variations of the real and imaginary parts of the cubed conjugate. -/
def cubeRealD (z v : ℝ × ℝ) : ℝ :=
  3 * z.1 ^ 2 * v.1 - 3 * z.2 ^ 2 * v.1 - 6 * z.1 * z.2 * v.2

def cubeImagD (z v : ℝ × ℝ) : ℝ :=
  3 * z.2 ^ 2 * v.2 - 3 * z.1 ^ 2 * v.2 - 6 * z.1 * z.2 * v.1

def slopeJ (z v : Osc) : ℝ :=
  cubeImagD z.1 v.1 * z.2.2 + (z.1.2 ^ 3 - 3 * z.1.1 ^ 2 * z.1.2) * v.2.2 -
  cubeRealD z.1 v.1 * z.2.1 - (z.1.1 ^ 3 - 3 * z.1.1 * z.1.2 ^ 2) * v.2.1

def tailJ (z v : Osc) (t : ℝ) : ℝ :=
  cubeImagD v.1 z.1 * z.2.2 + cubeImagD z.1 v.1 * v.2.2 -
  cubeRealD v.1 z.1 * z.2.1 - cubeRealD z.1 v.1 * v.2.1 +
  t * slopeJ v z + t ^ 2 * phaseJ v

set_option maxHeartbeats 1000000 in
theorem scaled_J {C : Param → Osc} {speed : Param → ℝ} {E : Param → Osc}
    (h : NormalForm C speed E) : ScaledDrift C phaseJ driftJ := by
  refine scaled_of_normal h phaseJ driftJ slopeJ tailJ ?_ ?_ ?_ ?_ ?_
  · unfold slopeJ cubeImagD cubeRealD
    fun_prop
  · unfold tailJ slopeJ cubeImagD cubeRealD phaseJ
    fun_prop
  · intro z v t
    rw [move_eq]
    simp only [phaseJ, slopeJ, tailJ, cubeImagD, cubeRealD]
    ring
  · intro z v a t
    rw [spin_move_eq]
    simp only [slopeJ, cubeImagD, cubeRealD]
    ring
  · intro z
    unfold normalVel
    rw [move_eq]
    simp only [slopeJ, tailJ, cubeImagD, cubeRealD, spin, resonant,
      driftJ, devY, phaseK, phaseJ, magSq]
    ring

theorem chart_of_normal {C : Param → Osc} {speed : Param → ℝ} {E : Param → Osc}
    (h : NormalForm C speed E) : DriftChart C :=
  ⟨h.cont, h.zero, scaled_X h, scaled_Y h, scaled_J h⟩

theorem fails_of_normal {C : Param → Osc} {speed : Param → ℝ} {E : Param → Osc}
    (h : NormalForm C speed E) {ζ : ℝ} (hz : 0 < ζ) (hz' : ζ < 1) :
    ∃ a e : ℚ, SizeBounds a e ∧ Stopping ζ (S a) ∧
      (∀ i j, |R a e i j| < 1) ∧ ¬ CommonStep (R a e) (S a) :=
  fails_of_trapping (trapping_of_chart (chart_of_normal h)) hz hz'

end RatioEG.Four
end



noncomputable section
namespace RatioEG.Four

set_option maxHeartbeats 1600000

theorem osc_ext {x y : Osc} (ha : x.1.1 = y.1.1) (hb : x.1.2 = y.1.2)
    (hc : x.2.1 = y.2.1) (hd : x.2.2 = y.2.2) : x = y :=
  Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)

theorem osc_add (x y : Osc) : x + y =
    ((x.1.1 + y.1.1, x.1.2 + y.1.2), (x.2.1 + y.2.1, x.2.2 + y.2.2)) := rfl

theorem osc_sub (x y : Osc) : x - y =
    ((x.1.1 - y.1.1, x.1.2 - y.1.2), (x.2.1 - y.2.1, x.2.2 - y.2.2)) := rfl

theorem osc_scale (s : ℝ) (x : Osc) : s • x =
    ((s * x.1.1, s * x.1.2), (s * x.2.1, s * x.2.2)) := rfl

def oscOffset (z : Osc) : ℝ := z.1.1 + z.2.1

/-- Polarization of the quadratic change of coordinates. -/
def slopeQuad (x y : Osc) : Osc :=
  let p := x.1.1 * y.1.1 - x.1.2 * y.1.2
  let q := x.2.1 * y.2.1 - x.2.2 * y.2.2
  let u := x.1.1 * y.1.2 + x.1.2 * y.1.1
  let v := x.2.1 * y.2.2 + x.2.2 * y.2.1
  ((2 * p / 3 + 2 * q / 7, u / 3 + v / 21),
   (-18 * p / 25 + 2 * q / 3, -27 * u / 25 + v / 3))

def quadPart (z : Osc) : Osc := (1 / 2 : ℝ) • slopeQuad z z

/-- A trilinear representation of a cubic correction. Its diagonal is the
cubic polynomial and its three first variations give the derivative. -/
def threeForm (x y z : Osc) : Osc :=
  let a := x.1.1
  let b := x.1.2
  let c := x.2.1
  let d := x.2.2
  let aa := y.1.1 * z.1.1
  let ab := y.1.1 * z.1.2
  let ac := y.1.1 * z.2.1
  let ad := y.1.1 * z.2.2
  let bb := y.1.2 * z.1.2
  let bc := y.1.2 * z.2.1
  let bd := y.1.2 * z.2.2
  let cc := y.2.1 * z.2.1
  let cd := y.2.1 * z.2.2
  let dd := y.2.2 * z.2.2
  ((-a * aa / 12 + 41 * a * bd / 420 + 5 * a * dd / 48 -
      5 * b * cd / 144 - 23 * c * cc / 224 - 3 * c * dd / 224,
    -a * ad / 21 + 13 * a * bc / 140 - 5 * a * cd / 144 -
      b * bb / 12 + b * bd / 21 + 5 * b * cc / 48 -
      23 * c * cd / 672 - 9 * d * dd / 224),
   (-3 * a * aa / 100 + 3 * a * ac / 80 + 9 * a * bd / 80 -
      369 * a * cc / 800 + 369 * a * dd / 800 - 21 * b * cd / 400 - c * cc / 12,
    9 * a * ab / 25 + 9 * a * bc / 80 - 171 * a * cd / 400 +
      3 * b * bb / 20 + 3 * b * bd / 80 - 81 * b * cc / 800 +
      81 * b * dd / 800 - d * dd / 12))

def cubicPart (z : Osc) : Osc := threeForm z z z

def slopeCube (z v : Osc) : Osc :=
  threeForm v z z + threeForm z v z + threeForm z z v

def cubeChange (z v : Osc) (t : ℝ) : Osc :=
  slopeCube z v + t • (slopeCube v z + t • cubicPart v)

def pulseChange (z v : Osc) (t : ℝ) : Osc :=
  pulse (z + v) - pulse z - pulse v + t • pulse v

theorem spin_expand (z v : Osc) (t : ℝ) :
    spin (z + t • v) = spin z + t • spin v := by
  apply osc_ext <;> simp only [spin, osc_add, osc_scale] <;> ring

theorem pulse_expand (z v : Osc) (t : ℝ) :
    pulse (z + t • v) = pulse z + t • pulseChange z v t := by
  apply osc_ext <;>
    simp only [pulseChange, pulse, oscNum, osc_add, osc_sub, osc_scale] <;> ring

theorem quad_expand (z v : Osc) (t : ℝ) :
    quadPart (z + t • v) = quadPart z + t • (slopeQuad z v + t • quadPart v) := by
  apply osc_ext <;> simp only [quadPart, slopeQuad, osc_add, osc_scale] <;> ring

set_option maxHeartbeats 6000000 in
theorem cubic_expand (z v : Osc) (t : ℝ) :
    cubicPart (z + t • v) = cubicPart z + t • cubeChange z v t := by
  apply osc_ext <;>
    simp only [cubeChange, slopeCube, cubicPart, threeForm, osc_add, osc_scale] <;> ring

/-- The quadratic term cancels the nonrotating perturbation of first order in r. -/
theorem quad_spin (z b : Osc) (s r : ℝ) :
    slopeQuad z (s • spin z + r • b) =
      s • (spin (quadPart z) - pulse z) + r • slopeQuad z b := by
  apply osc_ext <;>
    simp only [quadPart, slopeQuad, spin, pulse, oscNum, osc_add, osc_sub, osc_scale] <;>
    ring

set_option maxHeartbeats 6000000 in
/-- The cubic homological identity. All four components are real polynomial
identities, including the term from the stopping denominator. -/
theorem cubic_balance (z : Osc) :
    slopeQuad z (pulse z) - oscOffset z • pulse z +
      slopeCube z (spin z) - spin (cubicPart z) = resonant z := by
  apply osc_ext <;>
    simp only [slopeQuad, pulse, oscNum, oscOffset, slopeCube, cubicPart, threeForm,
      spin, resonant, magSq, osc_add, osc_sub, osc_scale] <;> ring

def normalChart (w : Param) : Osc :=
  w.2 + w.1 • quadPart w.2 + w.1 ^ 2 • cubicPart w.2

theorem normalChart_zero (z : Osc) : normalChart (0, z) = z := by
  simp [normalChart]

theorem normalChart_spin (r : ℝ) (z : Osc) :
    spin (normalChart (r, z)) =
      spin z + r • spin (quadPart z) + r ^ 2 • spin (cubicPart z) := by
  simp only [normalChart, spin_expand]

theorem normalChart_expand (r : ℝ) (z u : Osc) (t : ℝ) :
    normalChart (r, z + t • u) = normalChart (r, z) + t •
      (u + r • (slopeQuad z u + t • quadPart u) + r ^ 2 • cubeChange z u t) := by
  simp only [normalChart, quad_expand, cubic_expand]
  apply osc_ext <;> simp only [osc_add, osc_scale] <;> ring

/-- The predictor is z + tick r times v. The scalar s is its inverse denominator. -/
def correction (r s : ℝ) (z v : Osc) : Osc :=
  s • ((r / 10) • spin v + s • pulse (z + tick r • v))

def kickTerm (r s : ℝ) (z v : Osc) : Osc :=
  s • spin v + (r * s ^ 2) • pulseChange z v (tick r) -
    (10 * s ^ 2 * oscOffset (z + tick r • v)) • pulse z

def chartRemainder (r s : ℝ) (z v u : Osc) : Osc :=
  kickTerm r s z v + (10 : ℝ) • slopeQuad z (correction r s z v) +
    r • quadPart u + (10 : ℝ) • (cubeChange z u (tick r) - s • spin (cubicPart z))

theorem split_field (r s : ℝ) (z v : Osc) :
    s • (spin (z + tick r • v) + (r * s) • pulse (z + tick r • v)) =
      s • spin z + r • correction r s z v := by
  rw [spin_expand]
  unfold correction
  apply osc_ext <;> simp only [osc_add, osc_scale, tick] <;> ring

theorem inverse_scalar_identity {r s b : ℝ} (h : s * (1 + r * b) = 1) :
    r * s ^ 2 = r * s - tick r * (10 * s ^ 2 * b) := by
  have hm : r * s * (s * (1 + r * b)) = r * s * 1 :=
    congrArg (fun q : ℝ => r * s * q) h
  unfold tick
  linarith only [hm]

theorem correction_identity (r s : ℝ) (z v : Osc)
    (hi : s * (1 + r * oscOffset (z + tick r • v)) = 1) :
    r • correction r s z v = (r * s) • pulse z + tick r • kickTerm r s z v := by
  have he := inverse_scalar_identity hi
  unfold correction kickTerm
  rw [pulse_expand z v (tick r)]
  calc
    _ = (r * s ^ 2) • pulse z + tick r •
        (s • spin v + (r * s ^ 2) • pulseChange z v (tick r)) := by
      apply osc_ext <;> simp only [osc_add, osc_scale, tick] <;> ring
    _ = _ := by
      rw [he]
      apply osc_ext <;> simp only [osc_add, osc_sub, osc_scale] <;> ring

theorem combine_velocity (r s : ℝ) (u du a b c p k d f g : Osc)
    (hu : u = s • a + ((r * s) • p + tick r • k))
    (hd : du = s • (b - p) + r • d) :
    u + r • (du + tick r • f) + r ^ 2 • g =
      s • (a + r • b + r ^ 2 • c) +
      tick r • (k + (10 : ℝ) • d + r • f + (10 : ℝ) • (g - s • c)) := by
  rw [hu, hd]
  apply osc_ext <;> simp only [osc_add, osc_sub, osc_scale, tick] <;> ring

/-- The exact two-query update in the polynomial chart. No asymptotic
remainder estimate is needed after the continuous quotient is exhibited. -/
theorem normal_update (r s : ℝ) (z v u : Osc)
    (hi : s * (1 + r * oscOffset (z + tick r • v)) = 1)
    (hu : u = s • (spin (z + tick r • v) + (r * s) • pulse (z + tick r • v))) :
    normalChart (r, z + tick r • u) = normalChart (r, z) + tick r •
      (s • spin (normalChart (r, z)) + tick r • chartRemainder r s z v u) := by
  have hu1 : u = s • spin z + r • correction r s z v :=
    hu.trans (split_field r s z v)
  have hu2 : u = s • spin z + ((r * s) • pulse z + tick r • kickTerm r s z v) := by
    rw [hu1, correction_identity r s z v hi]
  have hd : slopeQuad z u = s • (spin (quadPart z) - pulse z) +
      r • slopeQuad z (correction r s z v) := by
    rw [hu1, quad_spin]
  rw [normalChart_expand, normalChart_spin]
  apply congrArg (fun x : Osc => normalChart (r, z) + tick r • x)
  exact combine_velocity r s u (slopeQuad z u) (spin z) (spin (quadPart z))
    (spin (cubicPart z)) (pulse z) (kickTerm r s z v)
    (slopeQuad z (correction r s z v)) (quadPart u) (cubeChange z u (tick r)) hu2 hd

theorem correction_zero (z v : Osc) : correction 0 1 z v = pulse z := by
  simp [correction, tick]

theorem kickTerm_zero (z v : Osc) :
    kickTerm 0 1 z v = spin v - (10 * oscOffset z) • pulse z := by
  simp [kickTerm, tick]

theorem chartRemainder_zero (z : Osc) :
    chartRemainder 0 1 z (spin z) (spin z) = normalVel z := by
  have ht : tick 0 = 0 := by norm_num [tick]
  have hs : cubeChange z (spin z) 0 = slopeCube z (spin z) := by simp [cubeChange]
  rw [chartRemainder, kickTerm_zero, correction_zero, ht, hs, normalVel, ← cubic_balance]
  apply osc_ext <;> simp only [osc_add, osc_sub, osc_scale] <;> ring

section Continuity

variable {T : Type*} [TopologicalSpace T]

theorem continuous_oscOffset : Continuous oscOffset := by
  unfold oscOffset
  fun_prop

theorem continuous_slopeQuad {x y : T → Osc} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun w => slopeQuad (x w) (y w)) := by
  simp only [slopeQuad]
  fun_prop

theorem continuous_quadPart : Continuous quadPart := by
  have h : Continuous (fun _ : Osc => (1 / 2 : ℝ)) := continuous_const
  exact h.smul (continuous_slopeQuad (x := id) (y := id) continuous_id continuous_id)

set_option maxHeartbeats 4000000 in
theorem continuous_threeForm {x y z : T → Osc} (hx : Continuous x)
    (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun w => threeForm (x w) (y w) (z w)) := by
  simp only [threeForm]
  fun_prop

theorem continuous_cubicPart : Continuous cubicPart := by
  exact continuous_threeForm (x := id) (y := id) (z := id)
    continuous_id continuous_id continuous_id

theorem continuous_slopeCube {z v : T → Osc} (hz : Continuous z) (hv : Continuous v) :
    Continuous (fun w => slopeCube (z w) (v w)) := by
  exact ((continuous_threeForm hv hz hz).add (continuous_threeForm hz hv hz)).add
    (continuous_threeForm hz hz hv)

theorem continuous_cubeChange {z v : T → Osc} {t : T → ℝ}
    (hz : Continuous z) (hv : Continuous v) (ht : Continuous t) :
    Continuous (fun w => cubeChange (z w) (v w) (t w)) := by
  exact (continuous_slopeCube hz hv).add
    (ht.smul ((continuous_slopeCube hv hz).add (ht.smul (continuous_cubicPart.comp hv))))

theorem continuous_pulseChange {z v : T → Osc} {t : T → ℝ}
    (hz : Continuous z) (hv : Continuous v) (ht : Continuous t) :
    Continuous (fun w => pulseChange (z w) (v w) (t w)) := by
  exact (((continuous_pulse.comp (hz.add hv)).sub (continuous_pulse.comp hz)).sub
    (continuous_pulse.comp hv)).add (ht.smul (continuous_pulse.comp hv))

theorem continuous_normalChart : Continuous normalChart := by
  have hr : Continuous (fun w : Param => w.1) := continuous_fst
  have hz : Continuous (fun w : Param => w.2) := continuous_snd
  have hr2 : Continuous (fun w : Param => w.1 ^ 2) := by fun_prop
  exact (hz.add (hr.smul (continuous_quadPart.comp hz))).add
    (hr2.smul (continuous_cubicPart.comp hz))

theorem continuous_correction {r s : T → ℝ} {z v : T → Osc}
    (hr : Continuous r) (hs : Continuous s) (hz : Continuous z) (hv : Continuous v) :
    Continuous (fun w => correction (r w) (s w) (z w) (v w)) := by
  have ht := continuous_tick.comp hr
  have hd : Continuous (fun w => r w / 10) := by fun_prop
  exact hs.smul ((hd.smul (continuous_spin.comp hv)).add
    (hs.smul (continuous_pulse.comp (hz.add (ht.smul hv)))))

theorem continuous_kickTerm {r s : T → ℝ} {z v : T → Osc}
    (hr : Continuous r) (hs : Continuous s) (hz : Continuous z) (hv : Continuous v) :
    Continuous (fun w => kickTerm (r w) (s w) (z w) (v w)) := by
  have ht := continuous_tick.comp hr
  have h1 : Continuous (fun w => r w * s w ^ 2) := by fun_prop
  have h2 : Continuous (fun w => 10 * s w ^ 2) := by fun_prop
  have h3 := continuous_oscOffset.comp (hz.add (ht.smul hv))
  exact ((hs.smul (continuous_spin.comp hv)).add
    (h1.smul (continuous_pulseChange hz hv ht))).sub
    ((h2.mul h3).smul (continuous_pulse.comp hz))

theorem continuous_chartRemainder {r s : T → ℝ} {z v u : T → Osc}
    (hr : Continuous r) (hs : Continuous s) (hz : Continuous z)
    (hv : Continuous v) (hu : Continuous u) :
    Continuous (fun w => chartRemainder (r w) (s w) (z w) (v w) (u w)) := by
  have ht := continuous_tick.comp hr
  have hb := continuous_correction hr hs hz hv
  have hk := continuous_kickTerm hr hs hz hv
  have hc : Continuous (fun _ : T => (10 : ℝ)) := continuous_const
  exact ((hk.add (hc.smul (continuous_slopeQuad hz hb))).add
    (hr.smul (continuous_quadPart.comp hu))).add
    (hc.smul ((continuous_cubeChange hz hu ht).sub
      (hs.smul (continuous_spin.comp (continuous_cubicPart.comp hz)))))

end Continuity

def chartSpeed (w : Param) : ℝ := oscInv w.1 (predict w).2

def chartErr (w : Param) : Osc :=
  chartRemainder w.1 (chartSpeed w) w.2 (firstField w) (secondField w)

theorem continuous_chartSpeed : Continuous chartSpeed := by
  exact continuous_joint_inv.comp continuous_predict

theorem continuous_chartErr : Continuous chartErr := by
  exact continuous_chartRemainder continuous_fst continuous_chartSpeed continuous_snd
    continuous_firstField continuous_secondField

theorem oscInv_zero (z : Osc) : oscInv 0 z = 1 := by
  have h : max (1 / 2 : ℝ) 1 = 1 := max_eq_right (by norm_num)
  simp only [oscInv, oscDen, zero_mul, add_zero, h, inv_one]

theorem predict_zero (z : Osc) : predict (0, z) = (0, z) := by
  simp [predict, oscQuery]

theorem firstField_zero (z : Osc) : firstField (0, z) = spin z := by
  simp [firstField, oscField, oscInv_zero]

theorem secondField_zero (z : Osc) : secondField (0, z) = spin z := by
  rw [secondField, Function.comp_apply, predict_zero, firstField_zero]

theorem chartSpeed_zero (z : Osc) : chartSpeed (0, z) = 1 := by
  exact oscInv_zero (predict (0, z)).2

theorem chartErr_zero (z : Osc) : chartErr (0, z) = normalVel z := by
  simp only [chartErr, chartSpeed_zero, firstField_zero, secondField_zero]
  exact chartRemainder_zero z

theorem predict_snd (w : Param) :
    (predict w).2 = w.2 + tick w.1 • firstField w := rfl

theorem advance_as_field (w : Param) :
    advance w = (w.1, w.2 + tick w.1 • secondField w) := rfl

theorem secondField_repr (w : Param) :
    secondField w = chartSpeed w •
      (spin (predict w).2 + (w.1 * chartSpeed w) • pulse (predict w).2) := rfl

/-- The predictor stays in the region where clipping leaves the exact
stopping denominator unchanged. -/
theorem chartSpeed_inverse (w : Param) (hr : 0 < w.1) (hr' : w.1 ≤ 1 / 20)
    (hz : ‖w.2‖ ≤ 3) :
    chartSpeed w * (1 + w.1 * oscOffset (predict w).2) = 1 := by
  have hz4 : ‖w.2‖ ≤ 4 := hz.trans (by norm_num)
  have hp : ‖(predict w).2‖ ≤ 4 := oscQuery_bound hr hr' hz hz4
  have hd := oscDen_lower hr hr' hp
  have hd' : 0 < oscDen w.1 (predict w).2 := by linarith only [hd]
  change (max (1 / 2) (oscDen w.1 (predict w).2))⁻¹ * oscDen w.1 (predict w).2 = 1
  rw [max_eq_right hd]
  exact inv_mul_cancel₀ hd'.ne'

/-- A concrete continuous normal form for the actual simultaneous recursion. -/
theorem concrete_normal : NormalForm normalChart chartSpeed chartErr := by
  refine ⟨continuous_normalChart, normalChart_zero, continuous_chartSpeed,
    chartSpeed_zero, continuous_chartErr, chartErr_zero, ?_⟩
  intro w hr hr' hz
  have hi := chartSpeed_inverse w hr hr' hz
  have hu := secondField_repr w
  rw [predict_snd] at hi hu
  rw [advance_as_field]
  exact normal_update w.1 (chartSpeed w) w.2 (firstField w) (secondField w) hi hu

theorem rational_counterexamples {ζ : ℝ} (hz : 0 < ζ) (hz' : ζ < 1) :
    ∃ a e : ℚ, SizeBounds a e ∧ Stopping ζ (S a) ∧
      (∀ i j, |R a e i j| < 1) ∧ ¬ CommonStep (R a e) (S a) :=
  fails_of_normal concrete_normal hz hz'

end RatioEG.Four
end



noncomputable section
namespace RatioEG

variable {A : Type} [Fintype A]

/-- Squared Euclidean distance along a segment between two strategies. -/
theorem segment_sq (a b s : A → ℝ) (t : ℝ) :
    (∑ i, (a i - ((1 - t) * b i + t * s i)) ^ 2) =
      (∑ i, (a i - b i) ^ 2) + t * (t * (∑ i, (s i - b i) ^ 2) -
        2 * (∑ i, (a i - b i) * (s i - b i))) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The variational predicate used in both queries is exactly Euclidean
nearest-point projection on the probability simplex. -/
theorem projects_iff_min {a b : A → ℝ} :
    Projects a b ↔ Simplex b ∧ ∀ s : A → ℝ, Simplex s →
      (∑ i, (a i - b i) ^ 2) ≤ ∑ i, (a i - s i) ^ 2 := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro s hs
    have he := segment_sq a b s 1
    simp only [sub_self, zero_mul, zero_add, one_mul] at he
    have hd : 0 ≤ ∑ i, (s i - b i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [he, hd, h.2 s hs]
  · rintro ⟨hb, hmin⟩
    refine ⟨hb, ?_⟩
    intro s hs
    let c := ∑ i, (a i - b i) * (s i - b i)
    let d := ∑ i, (s i - b i) ^ 2
    change c ≤ 0
    by_contra hn
    have hc : 0 < c := lt_of_not_ge hn
    have hd : 0 ≤ d := by
      dsimp only [d]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp : 0 < c + d := by linarith only [hc, hd]
    let t := c / (c + d)
    have ht : 0 < t := div_pos hc hp
    have ht1 : t ≤ 1 := by
      change c / (c + d) ≤ 1
      rw [div_le_iff₀ hp]
      linarith only [hd]
    have htm : t * (c + d) = c := div_mul_cancel₀ _ hp.ne'
    let v : A → ℝ := fun i => (1 - t) * b i + t * s i
    have hv : Simplex v := by
      constructor
      · intro i
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hb.1 i))
          (mul_nonneg ht.le (hs.1 i))
      · dsimp only [v]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb.2, hs.2]
        ring
    have he : (∑ i, (a i - v i) ^ 2) =
        (∑ i, (a i - b i) ^ 2) + t * (t * d - 2 * c) :=
      segment_sq a b s t
    have hneg : t * d - 2 * c < 0 := by
      linarith only [htm, mul_pos ht hc, hc]
    linarith only [hmin v hv, he, mul_neg_of_pos_of_neg ht hneg]

end RatioEG
end

noncomputable section
namespace RatioEG.Four

/-- The game is selected before the common step. For every positive step,
an actual feasible orbit stays a positive squared distance from the unique saddle. -/
theorem separated_counterexamples {ζ : ℝ} (hz : 0 < ζ) (hz' : ζ < 1) :
    ∃ a e : ℚ, SizeBounds a e ∧ Stopping ζ (S a) ∧
      (∀ i j, |R a e i j| < 1) ∧
      (∀ z : State, Saddle (R a e) (S a) z ↔ z = (center, center)) ∧
      ∀ η : ℝ, 0 < η → SeparatedOrbit a e η := by
  obtain ⟨a, e, h, hs, hr, hsep⟩ :=
    separation_of_trapping (trapping_of_chart (chart_of_normal concrete_normal)) hz hz'
  refine ⟨a, e, h, hs, hr, ?_, hsep⟩
  intro z
  constructor
  · intro hsat
    exact saddle_unique h.apos.le h.epos hz hs hsat
  · intro heq
    rw [heq]
    exact center_saddle _ _

end RatioEG.Four
end

/-- The universal common-step last-iterate convergence guarantee is false.
Here the denominator records stopping probabilities. -/
theorem resolution : ¬ RatioEG.UniversalGuarantee := by
  intro hall
  have hζ : (0 : ℝ) < 1 / 2 := by norm_num
  have hζ' : (1 : ℝ) / 2 < 1 := by norm_num
  obtain ⟨a, e, _, hs, _, hbad⟩ := RatioEG.Four.rational_counterexamples hζ hζ'
  exact hbad (hall (Fin 4) (Fin 4) (1 / 2) hζ hζ'.le
    (RatioEG.Four.R a e) (RatioEG.Four.S a) hs)

#print axioms resolution
