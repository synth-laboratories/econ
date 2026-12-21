
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace FE222

/-- Coefficients above `d` are ignored when evaluating a degree-`d` game. -/
def latency (d : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), a k * x ^ k

/-- The resource contribution to the potential. -/
def energy (d : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), a k * x ^ (k + 1)

/-- Marginal bounds that require no division by a load or a cost. -/
theorem power_marginal (k : ℕ) {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) :
    w * (x + w) ^ k ≤ (x + w) ^ (k + 1) - x ^ (k + 1) ∧
    (x + w) ^ (k + 1) - x ^ (k + 1) ≤ ((k : ℝ) + 1) * w * (x + w) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : (x + w) ^ (k.succ + 1) - x ^ (k.succ + 1) =
        w * (x + w) ^ (k + 1) + x * ((x + w) ^ (k + 1) - x ^ (k + 1)) := by
      rw [pow_succ (x + w) (k + 1), pow_succ x (k + 1)]
      ring
    have hd : 0 ≤ (x + w) ^ (k + 1) - x ^ (k + 1) :=
      le_trans (by positivity) ih.1
    rw [hid]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hx hd)
    · calc
        _ ≤ w * (x + w) ^ (k + 1) +
            (x + w) * (((k : ℝ) + 1) * w * (x + w) ^ k) :=
          add_le_add le_rfl (mul_le_mul (le_add_of_nonneg_right hw) ih.2 hd (add_nonneg hx hw))
        _ = _ := by
          rw [Nat.cast_succ, pow_succ (x + w) k]
          ring

theorem polynomial_marginal (d : ℕ) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) :
    w * latency d a (x + w) ≤ energy d a (x + w) - energy d a x ∧
    energy d a (x + w) - energy d a x ≤ ((d : ℝ) + 1) * w * latency d a (x + w) := by
  unfold latency energy
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro k hk
    have h := mul_le_mul_of_nonneg_left (power_marginal k hx hw).1 (ha k)
    linarith only [h]
  · apply Finset.sum_le_sum
    intro k hk
    have hkd : (k : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    have hc : ((k : ℝ) + 1) * w * (x + w) ^ k ≤
        ((d : ℝ) + 1) * w * (x + w) ^ k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add hkd le_rfl) hw) (by positivity)
    have h := mul_le_mul_of_nonneg_left ((power_marginal k hx hw).2.trans hc) (ha k)
    linarith only [h]

/-- A game on arbitrary player and resource types. Finiteness and nonemptiness
are imposed in the universal quantifier below. Empty actions are allowed. -/
structure Game (I E : Type) where
  weight : I → ℝ
  weight_pos : ∀ i, 0 < weight i
  strategies : I → Set (Finset E)
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  coeff : E → ℕ → ℝ
  coeff_nonneg : ∀ e k, 0 ≤ coeff e k

namespace Game

variable {I E : Type} (G : Game I E)

def Feasible (s : I → Finset E) : Prop := ∀ i, s i ∈ G.strategies i

variable [Fintype I] [DecidableEq E]

def load (s : I → Finset E) (e : E) : ℝ :=
  ∑ i, if e ∈ s i then G.weight i else 0

def toll (d : ℕ) (s : I → Finset E) (i : I) (e : E) : ℝ :=
  if e ∈ s i then latency d (G.coeff e) (G.load s e) else 0

variable [Fintype E]

def cost (d : ℕ) (s : I → Finset E) (i : I) : ℝ :=
  ∑ e, G.toll d s i e

def potential (d : ℕ) (s : I → Finset E) : ℝ :=
  ∑ e, energy d (G.coeff e) (G.load s e)

variable [DecidableEq I]

/-- The same feasible profile must meet all the unilateral deviation tests. -/
def IsApprox (d : ℕ) (α : ℝ) (s : I → Finset E) : Prop :=
  G.Feasible s ∧ ∀ i t, t ∈ G.strategies i →
    G.cost d s i ≤ α * G.cost d (Function.update s i t) i

def rest (s : I → Finset E) (i : I) (e : E) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, if e ∈ s j then G.weight j else 0

theorem rest_nonneg (s : I → Finset E) (i : I) (e : E) : 0 ≤ G.rest s i e := by
  unfold rest
  apply Finset.sum_nonneg
  intro j hj
  split
  · exact (G.weight_pos j).le
  · exact le_rfl

theorem load_split (s : I → Finset E) (i : I) (e : E) :
    G.load s e = G.rest s i e + (if e ∈ s i then G.weight i else 0) := by
  unfold load rest
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]

theorem load_update (s : I → Finset E) (i : I) (t : Finset E) (e : E) :
    G.load (Function.update s i t) e = G.rest s i e + (if e ∈ t then G.weight i else 0) := by
  rw [G.load_split _ i e, Function.update_self]
  congr 1
  unfold rest
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem resource_change (d : ℕ) (s : I → Finset E) (i : I) (t : Finset E) (e : E) :
    energy d (G.coeff e) (G.load (Function.update s i t) e) -
        energy d (G.coeff e) (G.load s e) ≤
      ((d : ℝ) + 1) * G.weight i * G.toll d (Function.update s i t) i e -
        G.weight i * G.toll d s i e := by
  have h := polynomial_marginal d (G.coeff e) (G.coeff_nonneg e)
    (G.rest_nonneg s i e) (G.weight_pos i).le
  unfold toll
  rw [G.load_update s i t e, G.load_split s i e, Function.update_self]
  by_cases hs : e ∈ s i <;> by_cases ht : e ∈ t
  · simp only [if_pos hs, if_pos ht, sub_self, sub_nonneg]
    exact h.1.trans h.2
  · simp only [if_pos hs, if_neg ht, add_zero, mul_zero, zero_sub]
    linarith only [h.1]
  · simpa only [if_neg hs, if_pos ht, add_zero, mul_zero, sub_zero] using h.2
  · simp [hs, ht]

theorem approx_of_min (d : ℕ) (s : I → Finset E) (hs : G.Feasible s)
    (hmin : ∀ u, G.Feasible u → G.potential d s ≤ G.potential d u) :
    G.IsApprox d ((d : ℝ) + 1) s := by
  refine ⟨hs, ?_⟩
  intro i t ht
  have hu : G.Feasible (Function.update s i t) := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact ht
    · rw [Function.update_of_ne hj]
      exact hs j
  have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ => G.resource_change d s i t e)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at h
  change G.potential d (Function.update s i t) - G.potential d s ≤
    ((d : ℝ) + 1) * G.weight i * G.cost d (Function.update s i t) i -
      G.weight i * G.cost d s i at h
  apply le_of_mul_le_mul_left _ (G.weight_pos i)
  linarith only [h, hmin _ hu]

theorem exists_approx (d : ℕ) : ∃ s, G.IsApprox d ((d : ℝ) + 1) s := by
  classical
  let F : Finset (I → Finset E) := Finset.univ.filter G.Feasible
  have hn : F.Nonempty := by
    let s : I → Finset E := fun i => Classical.choose (G.strategies_nonempty i)
    have hs : G.Feasible s := fun i => Classical.choose_spec (G.strategies_nonempty i)
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  obtain ⟨s, hs, hm⟩ := Finset.exists_min_image F (G.potential d) hn
  refine ⟨s, G.approx_of_min d s (Finset.mem_filter.mp hs).2 ?_⟩
  intro u hu
  exact hm u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

end Game

/-- Universality includes all finite sizes, positive real weights, and nonempty
strategy families. No bound on weight ratios is imposed. -/
def Universal (d : ℕ) (α : ℝ) : Prop :=
  1 ≤ α ∧ ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [Nonempty I] [Nonempty E] (G : Game I E), ∃ s, G.IsApprox d α s

theorem universal_upper (d : ℕ) : Universal d ((d : ℝ) + 1) := by
  constructor
  · exact le_add_of_nonneg_left (Nat.cast_nonneg d)
  · intro I E fi fe di de ni ne G
    exact G.exists_approx d

/-- The least universal factor, with attainment proved below. -/
def leastFactor (d : ℕ) : ℝ := sInf {α : ℝ | Universal d α}

theorem universal_closed (d : ℕ) : IsClosed {α : ℝ | Universal d α} := by
  apply isClosed_of_closure_subset
  intro α hα
  constructor
  · have hsub : {β : ℝ | Universal d β} ⊆ Set.Ici (1 : ℝ) := fun _ h => h.1
    exact closure_minimal hsub isClosed_Ici hα
  · intro I E fi fe di de ni ne G
    let K (s : I → Finset E) := {β : ℝ | G.IsApprox d β s}
    have hk : ∀ s, IsClosed (K s) := by
      intro s
      by_cases hs : G.Feasible s
      · apply isClosed_of_closure_subset
        intro r hr
        refine ⟨hs, ?_⟩
        intro i t ht
        have hc : IsClosed {b : ℝ | G.cost d s i ≤ b * G.cost d (Function.update s i t) i} :=
          isClosed_le continuous_const (continuous_id.mul continuous_const)
        have hsub : K s ⊆ {b : ℝ | G.cost d s i ≤ b * G.cost d (Function.update s i t) i} :=
          fun _ hx => hx.2 i t ht
        exact closure_minimal hsub hc hr
      · have he : K s = ∅ := by
          ext r
          simp [K, Game.IsApprox, hs]
        rw [he]
        exact isClosed_empty
    have hc : IsClosed (⋃ s, K s) := by
      apply isClosed_iUnion_of_finite
      exact hk
    have hsub : {b : ℝ | Universal d b} ⊆ ⋃ s, K s := by
      intro b hb
      exact Set.mem_iUnion.mpr (hb.2 I E G)
    exact Set.mem_iUnion.mp (closure_minimal hsub hc hα)

theorem leastFactor_isLeast (d : ℕ) : IsLeast {α : ℝ | Universal d α} (leastFactor d) := by
  have hn : {α : ℝ | Universal d α}.Nonempty := ⟨(d : ℝ) + 1, universal_upper d⟩
  have hb : BddBelow {α : ℝ | Universal d α} := ⟨1, fun _ h => h.1⟩
  exact ⟨(universal_closed d).csInf_mem hn hb, fun _ h => csInf_le hb h⟩

theorem leastFactor_upper (d : ℕ) : leastFactor d ≤ (d : ℝ) + 1 :=
  (leastFactor_isLeast d).2 (universal_upper d)

end FE222



namespace FE222.Lower

/- A representation of binary-choice games by nonnegative monomial resources.
Each possible incidence rule is a resource. Identical rules can be combined
by adding their coefficients. -/

abbrev Bits (I : Type) := I → Bool
abbrev Rule (I : Type) := I → Bool → Bool
abbrev Charges (I : Type) := Bits I → I → ℝ

section Representation

variable {I : Type} [Fintype I] [DecidableEq I]

def flow (w : I → ℝ) (r : Rule I) (s : Bits I) : ℝ :=
  ∑ i, if r i (s i) then w i else 0

def raw (d : ℕ) (w : I → ℝ) (r : Rule I) (s : Bits I) (i : I) : ℝ :=
  if r i (s i) then (flow w r s) ^ d else 0

def Built (d : ℕ) (w : I → ℝ) (C : Charges I) : Prop :=
  ∃ a : Rule I → ℝ, (∀ r, 0 ≤ a r) ∧
    ∀ s i, C s i = ∑ r, a r * raw d w r s i

variable {d : ℕ} {w : I → ℝ} {P Q : Charges I}

theorem Built.congr (hp : Built d w P) (h : ∀ s i, P s i = Q s i) : Built d w Q := by
  have he : P = Q := funext fun s => funext (h s)
  rw [← he]
  exact hp

theorem Built.zero : Built d w (fun _ _ => 0) := by
  refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
  intro s i
  simp

theorem Built.atom (r : Rule I) {a : ℝ} (ha : 0 ≤ a) :
    Built d w (fun s i => a * raw d w r s i) := by
  classical
  refine ⟨fun z => if z = r then a else 0, ?_, ?_⟩
  · intro z
    by_cases hz : z = r <;> simp [hz, ha]
  · intro s i
    simp [ite_mul]

theorem Built.add (hp : Built d w P) (hq : Built d w Q) :
    Built d w (fun s i => P s i + Q s i) := by
  obtain ⟨a, ha, he⟩ := hp
  obtain ⟨b, hb, hf⟩ := hq
  refine ⟨fun r => a r + b r, fun r => add_nonneg (ha r) (hb r), ?_⟩
  intro s i
  change P s i + Q s i = ∑ r, (a r + b r) * raw d w r s i
  rw [he, hf, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun r _ => (add_mul _ _ _).symm)

theorem Built.sum {J : Type} [Fintype J] {C : J → Charges I}
    (h : ∀ j, Built d w (C j)) : Built d w (fun s i => ∑ j, C j s i) := by
  unfold Built at h
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice h
  refine ⟨fun r => ∑ j, a j r, fun r => Finset.sum_nonneg (fun j _ => (ha j).1 r), ?_⟩
  intro s i
  calc
    _ = ∑ j, ∑ r, a j r * raw d w r s i :=
      Finset.sum_congr rfl (fun j _ => (ha j).2 s i)
    _ = ∑ r, ∑ j, a j r * raw d w r s i := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]

/-- Universal approximability applies to any system of charges built from
these resources, with no injectivity requirement on players' action maps. -/
theorem Built.equilibrium [Nonempty I] {α : ℝ} (h : Built d w P)
    (hw : ∀ i, 0 < w i) (hu : Universal d α) :
    ∃ s : Bits I, ∀ i b, P s i ≤ α * P (Function.update s i b) i := by
  classical
  obtain ⟨a, ha, he⟩ := h
  let act (i : I) (b : Bool) : Finset (Rule I) := Finset.univ.filter (fun r => r i b = true)
  let G : Game I (Rule I) := {
    weight := w
    weight_pos := hw
    strategies := fun i => Set.range (act i)
    strategies_nonempty := fun i => ⟨act i false, false, rfl⟩
    coeff := fun r k => if k = d then a r else 0
    coeff_nonneg := by
      intro r k
      split
      · exact ha r
      · exact le_rfl }
  have hc (s : Bits I) (i : I) : G.cost d (fun j => act j (s j)) i = P s i := by
    rw [he]
    unfold Game.cost
    apply Finset.sum_congr rfl
    intro r hr
    have hl : G.load (fun j => act j (s j)) r = flow w r s := by
      unfold Game.load flow
      apply Finset.sum_congr rfl
      intro j hj
      simp [act, G]
    have hm (x : ℝ) : latency d (G.coeff r) x = a r * x ^ d := by
      simp [latency, G, ite_mul]
    unfold Game.toll
    rw [hl, hm]
    simp [act, raw, mul_ite]
  obtain ⟨z, hz⟩ := hu.2 I (Rule I) G
  have hchoice : ∀ i, ∃ b : Bool, act i b = z i := hz.1
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice hchoice
  have hs' : (fun j => act j (s j)) = z := funext hs
  refine ⟨s, ?_⟩
  intro i b
  have hu' : (fun j => act j (Function.update s i b j)) =
      Function.update z i (act i b) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj, hs j]
  rw [← hc s i, ← hc (Function.update s i b) i, hs', hu']
  exact hz.2 i _ ⟨b, rfl⟩

/-- A charge incurred by one specified player. -/
def atPlayer (u : I) (x : ℝ) (i : I) : ℝ := if i = u then x else 0

variable {J : Type} [Fintype J]

/-- A resource with one distinguished user and a family of other users.
The tag maps the other users' bits to the resource index. -/
def accept (u : I) (v : J → I) (tag : Bool → Bool) (b : Bool) : Rule I :=
  fun i a => decide ((i = u ∧ a = b) ∨ ((∃ j, i = v j) ∧ tag a = b))

theorem accept_split (u : I) (v : J → I) (hv : Function.Injective v)
    (hne : ∀ j, v j ≠ u) (tag : Bool → Bool) (b : Bool) (x : I → ℝ)
    (s : Bits I) (i : I) :
    (if accept u v tag b i (s i) then x i else 0) =
      atPlayer u (if s u = b then x u else 0) i +
      ∑ j, atPlayer (v j) (if tag (s (v j)) = b then x (v j) else 0) i := by
  by_cases hi : ∃ j, i = v j
  · obtain ⟨j, rfl⟩ := hi
    rw [Finset.sum_eq_single j]
    · have hex : ∃ k, v j = v k := ⟨j, rfl⟩
      simp [accept, atPlayer, hne j, hex]
    · intro k hk hkj
      have hneq : v j ≠ v k := fun he => hkj (hv he).symm
      simp [atPlayer, hneq]
    · simp
  · have hi' : ∀ j, i ≠ v j := fun j hj => hi ⟨j, hj⟩
    by_cases hu : i = u
    · subst i
      simp [accept, atPlayer, hi, hi']
    · simp [accept, atPlayer, hi, hi', hu]

theorem accept_flow (w : I → ℝ) (u : I) (v : J → I) (hv : Function.Injective v)
    (hne : ∀ j, v j ≠ u) (tag : Bool → Bool) (b : Bool) (s : Bits I) :
    flow w (accept u v tag b) s =
      (if s u = b then w u else 0) +
      ∑ j, if tag (s (v j)) = b then w (v j) else 0 := by
  unfold flow
  simp_rw [accept_split u v hv hne tag b w s]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp [atPlayer]

def rate (d : ℕ) (w : I → ℝ) (u : I) (v : J → I) (tag : Bool → Bool)
    (a z : ℝ) (b : Bool) (s : Bits I) : ℝ :=
  a * (((if s u = b then w u else 0) +
    ∑ j, if tag (s (v j)) = b then w (v j) else 0) / z) ^ d

def oneSide (d : ℕ) (w : I → ℝ) (u : I) (v : J → I) (tag : Bool → Bool)
    (a z : ℝ) (b : Bool) (s : Bits I) (i : I) : ℝ :=
  atPlayer u (if s u = b then rate d w u v tag a z b s else 0) i +
    ∑ j, atPlayer (v j) (if tag (s (v j)) = b then rate d w u v tag a z b s else 0) i

def bothSides (d : ℕ) (w : I → ℝ) (u : I) (v : J → I) (tag : Bool → Bool)
    (a z : ℝ) (s : Bits I) (i : I) : ℝ :=
  atPlayer u (rate d w u v tag a z (s u) s) i +
    ∑ j, atPlayer (v j) (rate d w u v tag a z (tag (s (v j))) s) i

theorem built_oneSide (u : I) (v : J → I) (hv : Function.Injective v)
    (hne : ∀ j, v j ≠ u) (tag : Bool → Bool) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (b : Bool) : Built d w (oneSide d w u v tag a z b) := by
  refine (Built.atom (d := d) (w := w) (accept u v tag b)
    (div_nonneg ha (pow_nonneg hz d))).congr ?_
  intro s i
  have hprice : a / z ^ d * (flow w (accept u v tag b) s) ^ d =
      rate d w u v tag a z b s := by
    rw [accept_flow w u v hv hne tag b s]
    unfold rate
    rw [div_pow]
    ring
  unfold raw oneSide
  rw [mul_ite, mul_zero, hprice]
  exact accept_split u v hv hne tag b (fun _ => rate d w u v tag a z b s) s i

theorem built_bothSides (u : I) (v : J → I) (hv : Function.Injective v)
    (hne : ∀ j, v j ≠ u) (tag : Bool → Bool) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    Built d w (bothSides d w u v tag a z) := by
  have h : ∀ b, Built d w (oneSide d w u v tag a z b) :=
    built_oneSide u v hv hne tag ha hz
  refine (Built.sum h).congr ?_
  intro s i
  unfold oneSide bothSides
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hi : i = u <;> simp [atPlayer, hi]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hi : i = v j <;> simp [atPlayer, hi]

end Representation

/- Quantitative estimates for the ordered lists. The width is d and the
parent has 2d times the weight of one child. -/

def eps (d : ℕ) : ℝ := (3 / 4 : ℝ) ^ d

def curve (d a : ℕ) : ℝ := (((2 : ℝ) * d + a) / (3 * d)) ^ d

def rank {d : ℕ} (c : Bool) (j : Fin d) : ℕ :=
  if c then d - (j.val + 1) else j.val

def g {d : ℕ} (j : Fin d) : ℝ := eps (rank false j) + eps (rank true j)

def mass (d : ℕ) : ℝ := ∑ j : Fin d, g j

theorem eps_pos (d : ℕ) : 0 < eps d := by unfold eps; positivity

theorem eps_anti {m n : ℕ} (h : m ≤ n) : eps n ≤ eps m := by
  unfold eps
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem rank_lt {d : ℕ} (c : Bool) (j : Fin d) : rank c j < d := by
  have hj : j.val < d := j.isLt
  cases c <;> simp [rank] <;> omega

theorem rank_injective {d : ℕ} (c : Bool) : Function.Injective (@rank d c) := by
  intro j k he
  apply Fin.ext
  cases c <;> simp [rank] at he <;> omega

theorem rank_flip {d : ℕ} (c : Bool) (j k : Fin d) :
    rank (!c) j < rank (!c) k ↔ rank c k < rank c j := by
  cases c <;> simp [rank] <;> omega

theorem g_pos {d : ℕ} (j : Fin d) : 0 < g j :=
  add_pos (eps_pos _) (eps_pos _)

theorem side_le_g {d : ℕ} (c : Bool) (j : Fin d) : eps (rank c j) ≤ g j := by
  cases c
  · exact le_add_of_nonneg_right (eps_pos _).le
  · exact le_add_of_nonneg_left (eps_pos _).le

theorem eps_le_g {d : ℕ} (j : Fin d) : eps d ≤ g j :=
  (eps_anti (rank_lt false j).le).trans (side_le_g false j)

theorem eps_sum (n : ℕ) : (∑ k ∈ Finset.range n, eps k) + 4 * eps n = 4 := by
  unfold eps
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith only [ih]

theorem side_sum (d : ℕ) (c : Bool) : (∑ j : Fin d, eps (rank c j)) ≤ 4 := by
  calc
    _ = ∑ k ∈ (Finset.univ : Finset (Fin d)).image (rank c), eps k := by
      rw [Finset.sum_image (rank_injective c).injOn]
    _ ≤ ∑ k ∈ Finset.range d, eps k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (rank_lt c j)
      · intro k hk hnk
        exact (eps_pos _).le
    _ ≤ 4 := by linarith only [eps_sum d, eps_pos d]

theorem mass_le (d : ℕ) : mass d ≤ 8 := by
  unfold mass g
  rw [Finset.sum_add_distrib]
  linarith only [side_sum d false, side_sum d true]

theorem mass_pos {d : ℕ} (hd : 0 < d) : 0 < mass d := by
  let j : Fin d := ⟨0, hd⟩
  exact (g_pos j).trans_le (Finset.single_le_sum (f := g)
    (fun k _ => (g_pos k).le) (Finset.mem_univ j))

/-- The two exponential error terms needed for a linear lower bound. -/
theorem small (d : ℕ) (hd : 16 ≤ d) :
    (d : ℝ) * eps d ≤ 1 ∧ (d : ℝ) ^ 2 * (1 / 2 : ℝ) ^ d ≤ eps d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [eps]
  | succ d hd ih =>
    have hd' : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    constructor
    · have ht : ((d : ℝ) + 1) * (3 / 4) ≤ d := by linarith
      have he : eps (d + 1) = eps d * (3 / 4) := pow_succ _ _
      rw [Nat.cast_succ, he]
      linarith only [ih.1, mul_le_mul_of_nonneg_right ht (eps_pos d).le]
    · have ht : ((d : ℝ) + 1) ^ 2 * (1 / 2) ≤ (d : ℝ) ^ 2 * (3 / 4) := by
        nlinarith only [hd', sq_nonneg ((d : ℝ) - 16)]
      have he : eps (d + 1) = eps d * (3 / 4) := pow_succ _ _
      rw [Nat.cast_succ, he, pow_succ (1 / 2 : ℝ) d]
      have hp : 0 ≤ (1 / 2 : ℝ) ^ d := by positivity
      linarith only [ih.2, mul_le_mul_of_nonneg_right ht hp]

theorem alpha_eps {d : ℕ} (hd : 16 ≤ d) {α : ℝ} (hα : 128 * α ≤ (d : ℝ)) :
    α * eps d ≤ 1 / 4 := by
  linarith only [(small d hd).1, mul_le_mul_of_nonneg_right hα (eps_pos d).le]

theorem curve_nonneg (d a : ℕ) : 0 ≤ curve d a := by unfold curve; positivity

theorem curve_mono {d a b : ℕ} (h : a ≤ b) : curve d a ≤ curve d b := by
  unfold curve
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.mpr h)) (by positivity)

theorem curve_full {d : ℕ} (hd : 0 < d) : curve d d = 1 := by
  unfold curve
  have he : (2 : ℝ) * d + d = 3 * d := by ring
  rw [he, div_self (by positivity : (3 : ℝ) * d ≠ 0), one_pow]

theorem bernoulli_scaled (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (x + n) * x ^ n ≤ x * (x + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ x n, pow_succ (x + 1) n]
    have hp : 0 ≤ (n : ℝ) * x ^ n := by positivity
    have hx' : 0 ≤ x + 1 := by positivity
    linarith only [hp, mul_le_mul_of_nonneg_right ih hx']

theorem curve_step {d a : ℕ} (ha : a < d) : curve d a ≤ (3 / 4) * curve d (a + 1) := by
  let x : ℝ := 2 * d + a
  have hd : 0 < d := by omega
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 3 * d := by
    have ha' : (a : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr ha.le
    unfold x
    linarith
  have ht : x ^ d ≤ (3 / 4) * (x + 1) ^ d := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [bernoulli_scaled d hx.le,
      mul_le_mul_of_nonneg_right hx' (pow_nonneg hx.le d)]
  unfold curve
  rw [Nat.cast_succ, ← add_assoc, div_pow, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht (by positivity)

theorem curve_tail {d : ℕ} (hd : 0 < d) (a n : ℕ) (he : a + n = d) :
    curve d a ≤ eps n := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.add_zero] at he
    subst a
    rw [curve_full hd]
    simp [eps]
  | succ n ih =>
    calc
      _ ≤ (3 / 4) * curve d (a + 1) := curve_step (by omega)
      _ ≤ (3 / 4) * eps n := mul_le_mul_of_nonneg_left (ih (a + 1) (by omega)) (by norm_num)
      _ = eps (n + 1) := (pow_succ' _ _).symm

theorem curve_alone {d : ℕ} (hd : 0 < d) : curve d 0 ≤ eps d :=
  curve_tail hd 0 d (Nat.zero_add d)

theorem curve_rank {d : ℕ} (c : Bool) (j : Fin d) :
    curve d (rank c j + 1) ≤ g j := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have he : rank c j + 1 + rank (!c) j = d := by
    cases c <;> simp [rank] <;> omega
  exact (curve_tail hd _ _ he).trans (side_le_g (!c) j)

/- Pair charges and the first wrong member argument. -/

def count {d : ℕ} (c : Bool) (b : Bits (Fin d)) : ℕ :=
  (Finset.univ.filter (fun k => b k ≠ c)).card

def duel {d : ℕ} (A : ℝ) (b : Bits (Fin d)) (j k : Fin d) : ℝ :=
  if rank (b j) j < rank (b j) k then
    (if b k = b j then (d : ℝ) * A * (1 / 2 : ℝ) ^ d else (d : ℝ) * A)
  else 0

def fight {d : ℕ} (A : ℝ) (b : Bits (Fin d)) (j : Fin d) : ℝ :=
  ∑ k, duel A b j k

def scale {d : ℕ} (A : ℝ) (j : Fin d) : ℝ := A * ((d : ℝ) / 4) * g j

theorem count_le {d : ℕ} (c : Bool) (b : Bits (Fin d)) : count c b ≤ d := by
  unfold count
  simpa using Finset.card_le_card (Finset.filter_subset (fun k => b k ≠ c) Finset.univ)

theorem count_after {d : ℕ} (c : Bool) (b : Bits (Fin d)) (j : Fin d)
    (hl : ∀ k, rank c j < rank c k → b k = c) :
    count c (Function.update b j (!c)) ≤ rank c j + 1 := by
  let S := Finset.univ.filter (fun k => Function.update b j (!c) k ≠ c)
  have hsub : S.image (rank c) ⊆ Finset.range (rank c j + 1) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_range.mpr
    by_contra! hle
    have hlt : rank c j < rank c k := by omega
    have hne : k ≠ j := by
      intro hk'
      subst k
      exact (lt_irrefl _) hlt
    have h := (Finset.mem_filter.mp hk).2
    rw [Function.update_of_ne hne] at h
    exact h (hl k hlt)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (rank_injective c), Finset.card_range] at hc
  exact hc

theorem duel_nonneg {d : ℕ} {A : ℝ} (ha : 0 ≤ A) (b : Bits (Fin d)) (j k : Fin d) :
    0 ≤ duel A b j k := by
  unfold duel
  split
  · split <;> positivity
  · exact le_rfl

theorem fight_nonneg {d : ℕ} {A : ℝ} (ha : 0 ≤ A) (b : Bits (Fin d)) (j : Fin d) :
    0 ≤ fight A b j := Finset.sum_nonneg (fun k _ => duel_nonneg ha b j k)

theorem flip_of_ne {x y : Bool} (h : x ≠ y) : x = (!y) := by
  cases x <;> cases y <;> simp_all

/-- At the first member on c, all pairs used after the switch have just one user. -/
theorem fight_after {d : ℕ} (hd : 16 ≤ d) {A : ℝ} (ha : 0 ≤ A)
    (c : Bool) (b : Bits (Fin d)) (j : Fin d)
    (hmin : ∀ k, b k = c → rank c j ≤ rank c k) :
    fight A (Function.update b j (!c)) j ≤ A * g j := by
  have hterm (k : Fin d) : duel A (Function.update b j (!c)) j k ≤
      (d : ℝ) * A * (1 / 2 : ℝ) ^ d := by
    unfold duel
    rw [Function.update_self]
    by_cases h : rank (!c) j < rank (!c) k
    · have hk := (rank_flip c j k).mp h
      have hne : k ≠ j := by
        intro he
        subst k
        exact (lt_irrefl _) hk
      have hb : b k ≠ c := fun he => (not_le.mpr hk) (hmin k he)
      simp [h, Function.update_of_ne hne, flip_of_ne hb]
    · simp only [h, ↓reduceIte]
      positivity
  calc
    _ ≤ ∑ _k : Fin d, (d : ℝ) * A * (1 / 2 : ℝ) ^ d := Finset.sum_le_sum (fun k _ => hterm k)
    _ = A * ((d : ℝ) ^ 2 * (1 / 2 : ℝ) ^ d) := by simp; ring
    _ ≤ A * g j := mul_le_mul_of_nonneg_left ((small d hd).2.trans (eps_le_g j)) ha

/-- If a later member has already switched, the old pair charge covers even
the maximum possible extra incoming list cost. Otherwise the rank suffices. -/
theorem curve_guard {d : ℕ} {A : ℝ} (ha : 0 ≤ A) (c : Bool) (b : Bits (Fin d))
    (j : Fin d) (hj : b j = c) :
    (d : ℝ) * A * curve d (count c (Function.update b j (!c))) ≤
      (d : ℝ) * A * g j + fight A b j := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hda : 0 ≤ (d : ℝ) * A := by positivity
  by_cases h : ∃ k, rank c j < rank c k ∧ b k ≠ c
  · obtain ⟨k, hl, hk⟩ := h
    have hp : (d : ℝ) * A ≤ fight A b j := by
      have hs := Finset.single_le_sum (f := duel A b j)
        (fun l _ => duel_nonneg ha b j l) (Finset.mem_univ k)
      have he : duel A b j k = (d : ℝ) * A := by simp [duel, hj, hl, hk]
      rw [he] at hs
      exact hs
    have hc : curve d (count c (Function.update b j (!c))) ≤ 1 :=
      (curve_mono (count_le _ _)).trans_eq (curve_full hd)
    exact (mul_le_of_le_one_right hda hc).trans (hp.trans
      (le_add_of_nonneg_left (mul_nonneg hda (g_pos j).le)))
  · have hl : ∀ k, rank c j < rank c k → b k = c := by
      intro k hk
      by_contra hn
      exact h ⟨k, hk, hn⟩
    have hc := (curve_mono (d := d) (count_after c b j hl)).trans (curve_rank c j)
    exact (mul_le_mul_of_nonneg_left hc hda).trans
      (le_add_of_nonneg_right (fight_nonneg ha b j))

/-- Local incentive test. The two cost bounds concern the same fixed profile
and a deviation of just the selected member. -/
theorem force_list {d : ℕ} (hd : 16 ≤ d) {α A : ℝ} (hα0 : 0 ≤ α)
    (hα : 128 * α ≤ (d : ℝ)) (ha : 0 < A) (c : Bool) (b : Bits (Fin d))
    (old new : Fin d → ℝ) (stable : ∀ j, old j ≤ α * new j)
    (before : ∀ j, b j = c → scale A j + fight A b j ≤ old j)
    (after : ∀ j, b j = c → new j ≤ eps d * scale A j +
      8 * A * curve d (count c (Function.update b j (!c))) +
      fight A (Function.update b j (!c)) j) :
    ∀ j, b j ≠ c := by
  intro i hi
  let S := Finset.univ.filter (fun j => b j = c)
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨j, hj, hm⟩ := Finset.exists_min_image S (rank c) hS
  have hj' : b j = c := (Finset.mem_filter.mp hj).2
  have hmin : ∀ k, b k = c → rank c j ≤ rank c k :=
    fun k hk => hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  let u := Function.update b j (!c)
  let z := curve d (count c u)
  have hg := g_pos j
  have hd0 : 0 < d := by omega
  have hp : 0 < scale A j := by unfold scale; positivity
  have hown : α * (eps d * scale A j) ≤ scale A j / 4 := by
    linarith only [mul_le_mul_of_nonneg_right (alpha_eps hd hα) hp.le]
  have hpair : α * fight A u j ≤ scale A j / 4 := by
    have hf : fight A u j ≤ A * g j := fight_after hd ha.le c b j hmin
    have h16 : 16 * α ≤ (d : ℝ) := by linarith only [hα, hα0]
    unfold scale
    linarith only [mul_le_mul_of_nonneg_left hf hα0,
      mul_le_mul_of_nonneg_right h16 (mul_nonneg ha.le hg.le)]
  have hin : α * (8 * A * z) ≤ scale A j / 4 + fight A b j := by
    have hz : 0 ≤ z := curve_nonneg _ _
    have hc : (d : ℝ) * A * z ≤ (d : ℝ) * A * g j + fight A b j :=
      curve_guard ha.le c b j hj'
    unfold scale
    linarith only [hc, fight_nonneg ha.le b j,
      mul_le_mul_of_nonneg_right hα (mul_nonneg ha.le hz)]
  have hn : new j ≤ eps d * scale A j + 8 * A * z + fight A u j := after j hj'
  linarith only [before j hj', stable j, hp, hown, hpair, hin,
    mul_le_mul_of_nonneg_left hn hα0]

/-- Root contradiction once every row has been forced off the root bit.
There are d^d chains and the terminal cost scales have grown by (d/4)^d. -/
theorem root_clash {d : ℕ} (hd : 16 ≤ d) {α old new : ℝ}
    (hα0 : 0 ≤ α) (hα : 128 * α ≤ (d : ℝ))
    (stable : old ≤ α * new)
    (before : (d : ℝ) ^ d * mass d ≤ old)
    (after : new ≤ (d : ℝ) ^ d * mass d * eps d +
      ((d : ℝ) / 4) ^ d * mass d * (2 : ℝ) ^ d) : False := by
  have hd0 : 0 < d := by omega
  have hm := mass_pos hd0
  let R := (d : ℝ) ^ d * mass d
  have hr : 0 < R := by unfold R; positivity
  have he : ((d : ℝ) / 4) ^ d * (2 : ℝ) ^ d = (d : ℝ) ^ d * (1 / 2 : ℝ) ^ d := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  have ht : ((d : ℝ) / 4) ^ d * mass d * (2 : ℝ) ^ d ≤ R * eps d := by
    calc
      _ = (((d : ℝ) / 4) ^ d * (2 : ℝ) ^ d) * mass d := by ring
      _ = R * (1 / 2 : ℝ) ^ d := by rw [he]; unfold R; ring
      _ ≤ R * eps d := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) d) hr.le
  change R ≤ old at before
  change new ≤ R * eps d + ((d : ℝ) / 4) ^ d * mass d * (2 : ℝ) ^ d at after
  have hn : new ≤ 2 * R * eps d := by linarith only [after, ht]
  linarith only [stable, before, hr, mul_le_mul_of_nonneg_left hn hα0,
    mul_le_mul_of_nonneg_right (alpha_eps hd hα) hr.le]

end FE222.Lower



namespace FE222.Lower

/- Realization of the ordered pair charges and the shared list resources. -/

section Assembly

variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ} {w : I → ℝ}

theorem Built.mul_const {P : Charges I} (hp : Built d w P) {a : ℝ} (ha : 0 ≤ a) :
    Built d w (fun s i => a * P s i) := by
  obtain ⟨b, hb, he⟩ := hp
  refine ⟨fun r => a * b r, fun r => mul_nonneg ha (hb r), ?_⟩
  intro s i
  change a * P s i = ∑ r, (a * b r) * raw d w r s i
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  exact (mul_assoc _ _ _).symm

/-- The two payments on the resource of a pair of positions. -/
def pairBill (A : ℝ) (v : Fin d → I) (j k : Fin d) (s : Bits I) (i : I) : ℝ :=
  atPlayer (v j) (duel A (s ∘ v) j k) i +
    atPlayer (v k) (duel A (s ∘ v) k j) i

theorem built_pairBill_lt {A W : ℝ} (v : Fin d → I) (hv : Function.Injective v)
    (hw : ∀ j, w (v j) = W) (hW : 0 < W) (ha : 0 ≤ A)
    {j k : Fin d} (hlt : j.val < k.val) : Built d w (pairBill A v j k) := by
  have hi : Function.Injective (fun _ : Unit => v k) :=
    fun _ _ _ => Subsingleton.elim _ _
  have hne : ∀ _ : Unit, v k ≠ v j := by
    intro t he
    exact (ne_of_gt hlt) (congrArg Fin.val (hv he))
  have hf : rank false j < rank false k := hlt
  have hr : rank true k < rank true j := (rank_flip false k j).mpr hf
  have hs : W / (2 * W) = 1 / 2 := by
    apply (div_eq_iff (by positivity : 2 * W ≠ 0)).2
    ring
  have hh : (W + W) / (2 * W) = 1 := by
    rw [← two_mul, div_self (by positivity)]
  refine (built_oneSide (d := d) (w := w) (v j) (fun _ : Unit => v k) hi hne
    Bool.not (a := (d : ℝ) * A) (z := 2 * W) (by positivity) (by positivity)
    false).congr ?_
  intro s i
  cases hj : s (v j) <;> cases hk : s (v k) <;>
    simp [pairBill, oneSide, rate, duel, hw, hj, hk, hs, hh, hf, hr,
      not_lt.mpr hf.le, not_lt.mpr hr.le]

theorem built_pairBill {A W : ℝ} (v : Fin d → I) (hv : Function.Injective v)
    (hw : ∀ j, w (v j) = W) (hW : 0 < W) (ha : 0 ≤ A)
    (j k : Fin d) : Built d w (pairBill A v j k) := by
  rcases lt_trichotomy j.val k.val with h | h | h
  · exact built_pairBill_lt v hv hw hW ha h
  · have he : j = k := Fin.ext h
    subst k
    refine (Built.zero (d := d) (w := w)).congr ?_
    intro s i
    simp [pairBill, duel, atPlayer]
  · refine (built_pairBill_lt v hv hw hW ha h).congr ?_
    intro s i
    exact add_comm _ _

/-- Averaging over the two orders of each pair counts each pair once. -/
theorem built_fight {A W : ℝ} (v : Fin d → I) (hv : Function.Injective v)
    (hw : ∀ j, w (v j) = W) (hW : 0 < W) (ha : 0 ≤ A) :
    Built d w (fun s i => ∑ j, atPlayer (v j) (fight A (s ∘ v) j) i) := by
  have he : ∀ j k, Built d w (pairBill A v j k) := built_pairBill v hv hw hW ha
  have hsum := Built.sum (fun j => Built.sum (he j))
  refine (hsum.mul_const (a := 1 / 2) (by norm_num)).congr ?_
  intro s i
  let p (j k : Fin d) : ℝ := atPlayer (v j) (duel A (s ∘ v) j k) i
  have hrow (j : Fin d) : atPlayer (v j) (fight A (s ∘ v) j) i = ∑ k, p j k := by
    by_cases h : i = v j <;> simp [p, atPlayer, fight, h]
  have hswap : (∑ j, ∑ k, p k j) = ∑ k, ∑ j, p k j := Finset.sum_comm
  change (1 / 2 : ℝ) * (∑ j, ∑ k, (p j k + p k j)) =
    ∑ j, atPlayer (v j) (fight A (s ∘ v) j) i
  simp_rw [hrow, Finset.sum_add_distrib]
  rw [hswap]
  ring

/-- A parent contributes 2d units of load when present. Each member of the
row contributes one unit on the resource indexed by its opposite bit. -/
def listPrice (a : ℝ) (r c : Bool) (t : Bits (Fin d)) : ℝ :=
  a * (((if r = c then (2 : ℝ) * d else 0) + (count c t : ℝ)) / (3 * d)) ^ d

def parentCost (A : ℝ) (p t : Bits (Fin d)) (k : Fin d) : ℝ :=
  A * g k * curve d (count (p k) t)

def memberCost (A : ℝ) (p t : Bits (Fin d)) (j : Fin d) : ℝ :=
  (∑ k, listPrice (A * g k) (p k) (!(t j)) t) + fight A t j

theorem listPrice_nonneg {a : ℝ} (ha : 0 ≤ a) (r c : Bool) (t : Bits (Fin d)) :
    0 ≤ listPrice a r c t := by
  by_cases h : r = c <;> simp only [listPrice, h, ↓reduceIte] <;> positivity

theorem listPrice_le {a : ℝ} (ha : 0 ≤ a) (r c : Bool) (t : Bits (Fin d)) :
    listPrice a r c t ≤ a * curve d (count c t) := by
  by_cases h : r = c
  · simp [listPrice, curve, h]
  · simp only [listPrice, curve, h, ↓reduceIte, zero_add]
    apply mul_le_mul_of_nonneg_left _ ha
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem member_bounds {A : ℝ} (ha : 0 ≤ A) (p t : Bits (Fin d)) (j : Fin d) :
    fight A t j ≤ memberCost A p t j ∧
    memberCost A p t j ≤ 8 * A * curve d (count (!(t j)) t) + fight A t j := by
  unfold memberCost
  constructor
  · exact le_add_of_nonneg_left (Finset.sum_nonneg (fun k _ =>
      listPrice_nonneg (mul_nonneg ha (g_pos k).le) (p k) (!(t j)) t))
  · apply add_le_add _ le_rfl
    calc
      _ ≤ ∑ k : Fin d, A * g k * curve d (count (!(t j)) t) :=
        Finset.sum_le_sum (fun k _ =>
          listPrice_le (mul_nonneg ha (g_pos k).le) (p k) (!(t j)) t)
      _ = A * mass d * curve d (count (!(t j)) t) := by
        unfold mass
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (curve_nonneg _ _)
        linarith only [mul_le_mul_of_nonneg_left (mass_le d) ha]

theorem parent_full (A : ℝ) (p t : Bits (Fin d)) (k : Fin d)
    (h : ∀ j, t j ≠ p k) : parentCost A p t k = A * g k := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have he : count (p k) t = d := by simp [count, h]
  rw [parentCost, he, curve_full hd, mul_one]

theorem parent_alone {A : ℝ} (ha : 0 ≤ A) (p t : Bits (Fin d)) (k : Fin d)
    (h : ∀ j, t j = p k) : parentCost A p t k ≤ eps d * (A * g k) := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have he : count (p k) t = 0 := by simp [count, h]
  rw [parentCost, he, mul_comm (eps d)]
  exact mul_le_mul_of_nonneg_left (curve_alone hd) (mul_nonneg ha (g_pos k).le)

theorem rate_list {W : ℝ} (u : I) (v : Fin d → I) (hW : 0 < W)
    (hu : w u = 2 * (d : ℝ) * W) (hw : ∀ j, w (v j) = W)
    (a : ℝ) (c : Bool) (s : Bits I) :
    rate d w u v Bool.not a (3 * (d : ℝ) * W) c s =
      listPrice a (s u) c (s ∘ v) := by
  have hs : (∑ j, if (!(s (v j))) = c then w (v j) else 0) =
      (count c (s ∘ v) : ℝ) * W := by
    calc
      _ = ∑ j, if (s ∘ v) j ≠ c then W else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.comp_apply, hw j]
        cases h : s (v j) <;> cases c <;> simp
      _ = _ := by
        unfold count
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hi : (if s u = c then 2 * (d : ℝ) * W else 0) =
      (if s u = c then 2 * (d : ℝ) else 0) * W := by
    rw [ite_mul, zero_mul]
  unfold rate listPrice
  rw [hs, hu, hi, ← add_mul, mul_div_mul_right _ _ hW.ne']

/-- The distinguished users need not be distinct. This permits all the
first-row resources of a chain to use the same root. -/
def rowCost (A : ℝ) (u v : Fin d → I) (s : Bits I) (i : I) : ℝ :=
  (∑ k, atPlayer (u k) (parentCost A (s ∘ u) (s ∘ v) k) i) +
    ∑ j, atPlayer (v j) (memberCost A (s ∘ u) (s ∘ v) j) i

theorem built_row {A W : ℝ} (u v : Fin d → I) (hv : Function.Injective v)
    (hne : ∀ k j, v j ≠ u k) (hW : 0 < W) (ha : 0 ≤ A)
    (hu : ∀ k, w (u k) = 2 * (d : ℝ) * W) (hw : ∀ j, w (v j) = W) :
    Built d w (rowCost A u v) := by
  let L (k : Fin d) := bothSides d w (u k) v Bool.not (A * g k) (3 * (d : ℝ) * W)
  have hl (k : Fin d) : Built d w (L k) :=
    built_bothSides (d := d) (w := w) (u k) v hv (hne k) Bool.not
      (mul_nonneg ha (g_pos k).le) (show 0 ≤ 3 * (d : ℝ) * W by positivity)
  refine ((Built.sum hl).add (built_fight v hv hw hW ha)).congr ?_
  intro s i
  have hL (k : Fin d) : L k s i =
      atPlayer (u k) (parentCost A (s ∘ u) (s ∘ v) k) i +
        ∑ j, atPlayer (v j)
          (listPrice (A * g k) (s (u k)) (!(s (v j))) (s ∘ v)) i := by
    have he : listPrice (A * g k) (s (u k)) (s (u k)) (s ∘ v) =
        parentCost A (s ∘ u) (s ∘ v) k := by
      simp [listPrice, parentCost, curve]
    simp only [L, bothSides, rate_list (u k) v hW (hu k) hw, he]
  change (∑ k, L k s i) + (∑ j, atPlayer (v j) (fight A (s ∘ v) j) i) =
    rowCost A u v s i
  simp_rw [hL]
  rw [Finset.sum_add_distrib, Finset.sum_comm, add_assoc]
  unfold rowCost
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i = v j <;> simp [atPlayer, h, memberCost]

/-- Bounds on a resource shared by a unit-weight root and a group of
terminal players of total weight at most one half. -/
theorem terminal_bounds {K : Type} [Fintype K] (u : I) (v : K → I)
    (hu : w u = 1) (hw : ∀ k, 0 ≤ w (v k)) (ht : (∑ k, w (v k)) ≤ 1 / 2)
    {a : ℝ} (ha : 0 ≤ a) (c : Bool) (s : Bits I) :
    0 ≤ rate d w u v id a 1 c s ∧
    rate d w u v id a 1 c s ≤ a * (2 : ℝ) ^ d ∧
    (s u = c → a ≤ rate d w u v id a 1 c s) ∧
    (s u ≠ c → rate d w u v id a 1 c s ≤ eps d * a) := by
  let L : ℝ := ∑ k, if s (v k) = c then w (v k) else 0
  have h0 : 0 ≤ L := by
    unfold L
    apply Finset.sum_nonneg
    intro k hk
    by_cases h : s (v k) = c <;> simp [h, hw k]
  have h1 : L ≤ 1 / 2 := by
    apply le_trans _ ht
    unfold L
    apply Finset.sum_le_sum
    intro k hk
    by_cases h : s (v k) = c <;> simp [h, hw k]
  have he : rate d w u v id a 1 c s =
      a * ((if s u = c then (1 : ℝ) else 0) + L) ^ d := by
    simp [rate, L, hu]
  rw [he]
  have hx : 0 ≤ (if s u = c then (1 : ℝ) else 0) := by split <;> norm_num
  have hy : (if s u = c then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
  refine ⟨mul_nonneg ha (pow_nonneg (add_nonneg hx h0) d), ?_, ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ ha
    apply pow_le_pow_left₀ (add_nonneg hx h0)
    linarith only [hy, h1]
  · intro hc
    simp only [hc, ↓reduceIte]
    have hp : (1 : ℝ) ^ d ≤ (1 + L) ^ d :=
      pow_le_pow_left₀ zero_le_one (le_add_of_nonneg_right h0) d
    rw [one_pow] at hp
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp ha
  · intro hc
    simp only [hc, ↓reduceIte, zero_add]
    rw [mul_comm (eps d) a]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0
      (show L ≤ 3 / 4 by linarith only [h1]) d) ha

/-- Lift the first-wrong-member test to the actual unilateral update on
all players. The outside cost will come from a next row or a terminal group. -/
theorem force_row {A α : ℝ} (hd : 16 ≤ d) (hα0 : 0 ≤ α)
    (hα : 128 * α ≤ (d : ℝ)) (ha : 0 < A)
    (u v : Fin d → I) (hv : Function.Injective v) (c : Bool)
    (s : Bits I) (P : Charges I) (outside : Bits I → Fin d → ℝ)
    (stable : ∀ i b, P s i ≤ α * P (Function.update s i b) i)
    (costs : ∀ z j, P z (v j) = outside z j + memberCost A (z ∘ u) (z ∘ v) j)
    (before : ∀ j, s (v j) = c → scale A j ≤ outside s j)
    (after : ∀ j, s (v j) = c →
      outside (Function.update s (v j) (!c)) j ≤ eps d * scale A j) :
    ∀ j, s (v j) ≠ c := by
  let q (j : Fin d) := Function.update s (v j) (!c)
  refine force_list hd hα0 hα ha c (s ∘ v) (fun j => P s (v j))
    (fun j => P (q j) (v j)) (fun j => stable (v j) (!c)) ?_ ?_
  · intro j hj
    change scale A j + fight A (s ∘ v) j ≤ P s (v j)
    rw [costs]
    exact add_le_add (before j hj) (member_bounds ha.le (s ∘ u) (s ∘ v) j).1
  · intro j hj
    change P (q j) (v j) ≤ _
    have he : q j ∘ v = Function.update (s ∘ v) j (!c) := by
      funext k
      by_cases hn : k = j
      · subst k
        simp [q]
      · have hn' : v k ≠ v j := fun e => hn (hv e)
        simp [q, hn, hn']
    have hm := (member_bounds ha.le (q j ∘ u) (q j ∘ v) j).2
    have hc : (!((q j ∘ v) j)) = c := by simp [q]
    rw [hc] at hm
    rw [costs, add_assoc (eps d * scale A j), ← he]
    exact add_le_add (after j hj) hm

/-- One backward step along a chain of rows. -/
theorem force_from_next {A α : ℝ} (hd : 16 ≤ d) (hα0 : 0 ≤ α)
    (hα : 128 * α ≤ (d : ℝ)) (ha : 0 < A)
    (u v v' : Fin d → I) (hv : Function.Injective v) (hsep : ∀ k j, v' k ≠ v j)
    (c : Bool) (s : Bits I) (P : Charges I)
    (stable : ∀ i b, P s i ≤ α * P (Function.update s i b) i)
    (costs : ∀ z j, P z (v j) =
      parentCost (A * ((d : ℝ) / 4)) (z ∘ v) (z ∘ v') j +
        memberCost A (z ∘ u) (z ∘ v) j)
    (forced : ∀ k, s (v' k) ≠ c) : ∀ j, s (v j) ≠ c := by
  refine force_row hd hα0 hα ha u v hv c s P
    (fun z j => parentCost (A * ((d : ℝ) / 4)) (z ∘ v) (z ∘ v') j)
    stable costs ?_ ?_
  · intro j hj
    have h : ∀ k, (s ∘ v') k ≠ (s ∘ v) j := by
      intro k
      simp only [Function.comp_apply, hj]
      exact forced k
    exact (parent_full (A * ((d : ℝ) / 4)) (s ∘ v) (s ∘ v') j h).ge
  · intro j hj
    let z := Function.update s (v j) (!c)
    have h : ∀ k, (z ∘ v') k = (z ∘ v) j := by
      intro k
      simp only [Function.comp_apply, z, Function.update_self, Function.update_of_ne (hsep k j)]
      exact flip_of_ne (forced k)
    exact parent_alone (A := A * ((d : ℝ) / 4)) (by positivity) (z ∘ v) (z ∘ v') j h

/-- The terminal group forces the last row off the root bit. -/
theorem force_terminal {K : Type} [Fintype K] {A α : ℝ}
    (hd : 16 ≤ d) (hα0 : 0 ≤ α) (hα : 128 * α ≤ (d : ℝ)) (ha : 0 < A)
    (u : Fin d → I) (v : K → Fin d → I) (r : K) (hv : Function.Injective (v r))
    (root : I) (hne : ∀ j, root ≠ v r j)
    (hr : w root = 1) (hw : ∀ k j, 0 ≤ w (v k j))
    (ht : ∀ j, (∑ k, w (v k j)) ≤ 1 / 2)
    (s : Bits I) (P : Charges I)
    (stable : ∀ i b, P s i ≤ α * P (Function.update s i b) i)
    (costs : ∀ z j, P z (v r j) =
      rate d w root (fun k => v k j) id (scale A j) 1 (z (v r j)) z +
        memberCost A (z ∘ u) (z ∘ v r) j) : ∀ j, s (v r j) ≠ s root := by
  have hscale (j : Fin d) : 0 ≤ scale A j := by
    have hg := g_pos j
    unfold scale
    positivity
  have hb (j : Fin d) (z : Bits I) :=
    terminal_bounds (d := d) root (fun k => v k j) hr (fun k => hw k j) (ht j)
      (hscale j) (z (v r j)) z
  refine force_row hd hα0 hα ha u (v r) hv (s root) s P
    (fun z j => rate d w root (fun k => v k j) id (scale A j) 1 (z (v r j)) z)
    stable costs ?_ ?_
  · intro j hj
    exact (hb j s).2.2.1 hj.symm
  · intro j hj
    let z := Function.update s (v r j) (!(s root))
    have hn : z root ≠ z (v r j) := by
      simp only [z, Function.update_self, Function.update_of_ne (hne j)]
      cases s root <;> simp
    exact (hb j z).2.2.2 hn

end Assembly

end FE222.Lower



namespace FE222.Lower

/- There are d^d copies of a chain consisting of d rows of d players.
The level number runs upward from the terminal row, numbered zero.
At level d all copies meet the same root. -/

theorem Built.range_sum {I : Type} [Fintype I] [DecidableEq I]
    {d : ℕ} {w : I → ℝ} (n : ℕ) (C : ℕ → Charges I)
    (h : ∀ t < n, Built d w (C t)) :
    Built d w (fun s i => ∑ t ∈ Finset.range n, C t s i) := by
  induction n with
  | zero =>
    refine (Built.zero (d := d) (w := w)).congr ?_
    intro s i
    simp
  | succ n ih =>
    have hn := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
    refine (hn.add (h n (Nat.lt_succ_self n))).congr ?_
    intro s i
    exact (Finset.sum_range_succ (fun t => C t s i) n).symm

abbrev ChainId (d : ℕ) := Fin (d ^ d)

abbrev Person (d : ℕ) := Option (Fin d × ChainId d × Fin d)

theorem chain_card (d : ℕ) : Fintype.card (ChainId d) = d ^ d :=
  Fintype.card_fin _

def vertex {d : ℕ} (t : ℕ) (r : ChainId d) (j : Fin d) : Person d :=
  if h : t < d then some ((⟨t, h⟩ : Fin d), r, j) else none

theorem vertex_top {d : ℕ} (r : ChainId d) (j : Fin d) :
    vertex d r j = none := by simp [vertex]

theorem vertex_ne {d t : ℕ} (ht : t < d) (r : ChainId d) (j : Fin d) :
    vertex t r j ≠ none := by simp [vertex, ht]

theorem vertex_eq_iff {d t l : ℕ} (ht : t < d) (r q : ChainId d) (j k : Fin d) :
    vertex t r j = vertex l q k ↔ t = l ∧ r = q ∧ j = k := by
  by_cases hl : l < d
  · simp [vertex, ht, hl, Fin.ext_iff]
  · have hn : t ≠ l := by omega
    simp [vertex, ht, hl, hn]

theorem vertex_inj {d t : ℕ} (ht : t < d) (r : ChainId d) :
    Function.Injective (vertex t r) := by
  intro j k he
  exact ((vertex_eq_iff (l := t) ht r r j k).mp he).2.2

theorem vertex_sep {d t : ℕ} (ht : t < d) (r : ChainId d) (j k : Fin d) :
    vertex t r j ≠ vertex (t + 1) r k := by
  intro he
  have hx := ((vertex_eq_iff (l := t + 1) ht r r j k).mp he).1
  omega

/-- Each parent weighs 2d times as much as one member of the next row. -/
def playerWeight (d : ℕ) : Person d → ℝ
  | none => 1
  | some p => (1 / (2 * (d : ℝ))) ^ (d - p.1.val)

theorem playerWeight_pos {d : ℕ} (hd : 0 < d) (i : Person d) :
    0 < playerWeight d i := by
  cases i with
  | none => exact zero_lt_one
  | some p =>
    change (0 : ℝ) < (1 / (2 * (d : ℝ))) ^ (d - p.1.val)
    positivity

theorem vertex_weight {d : ℕ} (t : ℕ) (r : ChainId d) (j : Fin d) :
    playerWeight d (vertex t r j) = (1 / (2 * (d : ℝ))) ^ (d - t) := by
  by_cases ht : t < d
  · simp [vertex, ht, playerWeight]
  · simp [vertex, ht, playerWeight, Nat.sub_eq_zero_of_le (le_of_not_gt ht)]

theorem weight_step {d t : ℕ} (ht : t < d) (r : ChainId d) (k : Fin d) :
    playerWeight d (vertex (t + 1) r k) =
      2 * (d : ℝ) * (1 / (2 * (d : ℝ))) ^ (d - t) := by
  have hd : 0 < d := by omega
  have hw : (2 : ℝ) * d ≠ 0 := by positivity
  have he : d - t = d - (t + 1) + 1 := by omega
  rw [vertex_weight, he, pow_succ', ← mul_assoc, ← mul_div_assoc,
    mul_one, div_self hw, one_mul]

/-- All terminal players at a fixed position have total weight 2^(-d). -/
theorem leaf_weight_sum {d : ℕ} (hd : 0 < d) (j : Fin d) :
    (∑ r : ChainId d, playerWeight d (vertex 0 r j)) ≤ 1 / 2 := by
  have he : (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 := by
    rw [← mul_div_assoc, mul_one]
    apply (div_eq_iff (by positivity : (2 : ℝ) * d ≠ 0)).2
    ring
  simp only [vertex_weight, Nat.sub_zero, Finset.sum_const, Finset.card_univ,
    chain_card, nsmul_eq_mul, Nat.cast_pow]
  rw [← mul_pow, he]
  exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (show 1 ≤ d by omega)).trans_eq (pow_one _)

/-- A row's incoming scale. The first row below the root has unit scale. -/
def rowScale (d t : ℕ) : ℝ := ((d : ℝ) / 4) ^ (d - (t + 1))

theorem rowScale_pos {d : ℕ} (hd : 0 < d) (t : ℕ) : 0 < rowScale d t := by
  unfold rowScale
  positivity

theorem rowScale_step {d t : ℕ} (ht : t + 1 < d) :
    rowScale d t = rowScale d (t + 1) * ((d : ℝ) / 4) := by
  unfold rowScale
  rw [show d - (t + 1) = d - (t + 1 + 1) + 1 by omega, pow_succ]

theorem rowScale_top (d : ℕ) : rowScale d (d - 1) = 1 := by
  unfold rowScale
  rw [show d - (d - 1 + 1) = 0 by omega, pow_zero]

theorem leaf_scale_eq {d : ℕ} (hd : 0 < d) (j : Fin d) :
    scale (rowScale d 0) j = ((d : ℝ) / 4) ^ d * g j := by
  unfold scale rowScale
  rw [← pow_succ, show d - (0 + 1) + 1 = d by omega]

theorem leaf_scale_pos {d : ℕ} (hd : 0 < d) (j : Fin d) :
    0 < scale (rowScale d 0) j := by
  rw [leaf_scale_eq hd]
  have hg := g_pos j
  positivity

/- Allocate a family of charges to a level. At the root every index
refers to the same player, so the charges there are added. -/

def distribute (d t : ℕ) (F : ChainId d → Fin d → ℝ) (i : Person d) : ℝ :=
  ∑ r : ChainId d, ∑ j : Fin d, atPlayer (vertex t r j) (F r j) i

theorem distribute_vertex {d t : ℕ} (ht : t < d) (l : ℕ)
    (F : ChainId d → Fin d → ℝ) (r : ChainId d) (j : Fin d) :
    distribute d l F (vertex t r j) = if t = l then F r j else 0 := by
  unfold distribute
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single j]
    · simp [atPlayer, vertex_eq_iff (l := l) ht]
    · intro k hk hkj
      have hn : vertex t r j ≠ vertex l r k := fun he =>
        hkj ((vertex_eq_iff (l := l) ht r r j k).mp he).2.2.symm
      simp [atPlayer, hn]
    · simp
  · intro q hq hqr
    apply Finset.sum_eq_zero
    intro k hk
    have hn : vertex t r j ≠ vertex l q k := fun he =>
      hqr ((vertex_eq_iff (l := l) ht r q j k).mp he).2.1.symm
    simp [atPlayer, hn]
  · simp

theorem distribute_root (d t : ℕ) (F : ChainId d → Fin d → ℝ) :
    distribute d t F none = if t < d then 0 else ∑ r, ∑ j, F r j := by
  by_cases h : t < d <;> simp [distribute, atPlayer, vertex, h]

def rowOut (d t : ℕ) (s : Bits (Person d)) (r : ChainId d) (k : Fin d) : ℝ :=
  parentCost (rowScale d t) (s ∘ vertex (t + 1) r) (s ∘ vertex t r) k

def rowIn (d t : ℕ) (s : Bits (Person d)) (r : ChainId d) (j : Fin d) : ℝ :=
  memberCost (rowScale d t) (s ∘ vertex (t + 1) r) (s ∘ vertex t r) j

theorem built_level {d t : ℕ} (ht : t < d) :
    Built d (playerWeight d) (fun s i =>
      distribute d (t + 1) (rowOut d t s) i + distribute d t (rowIn d t s) i) := by
  have hd : 0 < d := by omega
  have h (r : ChainId d) : Built d (playerWeight d)
      (rowCost (rowScale d t) (vertex (t + 1) r) (vertex t r)) :=
    built_row (w := playerWeight d) (W := (1 / (2 * (d : ℝ))) ^ (d - t))
      (vertex (t + 1) r) (vertex t r) (vertex_inj ht r)
      (fun k j => vertex_sep ht r j k) (by positivity) (rowScale_pos hd t).le
      (weight_step ht r) (vertex_weight t r)
  refine (Built.sum h).congr ?_
  intro s i
  simp only [rowCost, distribute, rowOut, rowIn, Finset.sum_add_distrib]

/-- The root and all terminal players in position j use the same bit-indexed
resource. Its coefficient is the terminal player's outgoing scale. -/
def terminalPrice (d : ℕ) (s : Bits (Person d)) (j : Fin d) (b : Bool) : ℝ :=
  rate d (playerWeight d) none (fun r : ChainId d => vertex 0 r j) id
    (scale (rowScale d 0) j) 1 b s

def links (d : ℕ) (s : Bits (Person d)) (i : Person d) : ℝ :=
  (∑ j : Fin d, atPlayer (none : Person d) (terminalPrice d s j (s none)) i) +
    distribute d 0 (fun r j => terminalPrice d s j (s (vertex 0 r j))) i

theorem built_links {d : ℕ} (hd : 0 < d) : Built d (playerWeight d) (links d) := by
  have h (j : Fin d) : Built d (playerWeight d)
      (bothSides d (playerWeight d) none (fun r : ChainId d => vertex 0 r j) id
        (scale (rowScale d 0) j) 1) := by
    have hi : Function.Injective (fun r : ChainId d => vertex 0 r j) := by
      intro r q he
      exact ((vertex_eq_iff (l := 0) hd r q j j).mp he).2.1
    exact built_bothSides (w := playerWeight d) none
      (fun r : ChainId d => vertex 0 r j) hi (fun r => vertex_ne hd r j) id
      (leaf_scale_pos hd j).le zero_le_one
  refine (Built.sum h).congr ?_
  intro s i
  unfold bothSides links distribute terminalPrice
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- All payments in the finite binary-choice construction. -/
def totalCost (d : ℕ) (s : Bits (Person d)) (i : Person d) : ℝ :=
  ((∑ t ∈ Finset.range d, distribute d (t + 1) (rowOut d t s) i) +
    ∑ t ∈ Finset.range d, distribute d t (rowIn d t s) i) + links d s i

theorem built_total {d : ℕ} (hd : 0 < d) :
    Built d (playerWeight d) (totalCost d) := by
  let C : ℕ → Charges (Person d) := fun t s i =>
    distribute d (t + 1) (rowOut d t s) i + distribute d t (rowIn d t s) i
  have h : Built d (playerWeight d)
      (fun s i => ∑ t ∈ Finset.range d, C t s i) :=
    Built.range_sum d C (fun t ht => built_level ht)
  refine (h.add (built_links hd)).congr ?_
  intro s i
  simp only [C, totalCost, Finset.sum_add_distrib]

/- Exact evaluation at every kind of player, valid at both the original
profile and every unilateral deviation. -/

theorem total_vertex {d t : ℕ} (ht : t < d) (s : Bits (Person d))
    (r : ChainId d) (j : Fin d) :
    totalCost d s (vertex t r j) =
      (∑ l ∈ Finset.range d, if t = l + 1 then rowOut d l s r j else 0) +
      rowIn d t s r j +
      (if t = 0 then terminalPrice d s j (s (vertex 0 r j)) else 0) := by
  simp [totalCost, links, distribute_vertex ht, atPlayer, vertex_ne ht r j, ht]

theorem total_leaf {d : ℕ} (hd : 0 < d) (s : Bits (Person d))
    (r : ChainId d) (j : Fin d) :
    totalCost d s (vertex 0 r j) =
      terminalPrice d s j (s (vertex 0 r j)) + rowIn d 0 s r j := by
  rw [total_vertex hd]
  have hn (l : ℕ) : (0 : ℕ) ≠ l + 1 := by omega
  simpa [hn] using add_comm (rowIn d 0 s r j) (terminalPrice d s j (s (vertex 0 r j)))

theorem total_internal {d t : ℕ} (ht : t + 1 < d) (s : Bits (Person d))
    (r : ChainId d) (j : Fin d) :
    totalCost d s (vertex (t + 1) r j) =
      rowOut d t s r j + rowIn d (t + 1) s r j := by
  rw [total_vertex ht]
  have ht' : t < d := by omega
  have he (l : ℕ) : t + 1 = l + 1 ↔ t = l := by omega
  simp [he, ht']

theorem total_root {d : ℕ} (hd : 0 < d) (s : Bits (Person d)) :
    totalCost d s none =
      (∑ r : ChainId d, ∑ k : Fin d, rowOut d (d - 1) s r k) +
      ∑ j : Fin d, terminalPrice d s j (s none) := by
  have hp : (∑ t ∈ Finset.range d, distribute d (t + 1) (rowOut d t s) none) =
      ∑ r : ChainId d, ∑ k : Fin d, rowOut d (d - 1) s r k := by
    rw [Finset.sum_eq_single (d - 1)]
    · have hn : ¬d - 1 + 1 < d := by omega
      simp only [distribute_root, hn, ↓reduceIte]
    · intro l hl hne
      have hlt : l < d := Finset.mem_range.mp hl
      have h' : l + 1 < d := by omega
      simp only [distribute_root, h', ↓reduceIte]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  have hm : (∑ t ∈ Finset.range d, distribute d t (rowIn d t s) none) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have hlt := Finset.mem_range.mp ht
    simp only [distribute_root, hlt, ↓reduceIte]
  unfold totalCost links
  rw [hp, hm, distribute_root]
  simp [atPlayer, hd]

/-- When the first row differs from the root, its list resources are full. -/
theorem first_full {d : ℕ} (hd : 0 < d) (s : Bits (Person d))
    (forced : ∀ (r : ChainId d) (j : Fin d), s (vertex (d - 1) r j) ≠ s none) :
    (∑ r : ChainId d, ∑ k : Fin d, rowOut d (d - 1) s r k) =
      (d : ℝ) ^ d * mass d := by
  have he : d - 1 + 1 = d := by omega
  have hrow (r : ChainId d) (k : Fin d) : rowOut d (d - 1) s r k = g k := by
    have ha : ∀ j : Fin d, (s ∘ vertex (d - 1) r) j ≠
        (s ∘ vertex (d - 1 + 1) r) k := by
      intro j
      simp only [Function.comp_apply, he, vertex_top]
      exact forced r j
    unfold rowOut
    rw [rowScale_top, parent_full 1 (s ∘ vertex (d - 1 + 1) r)
      (s ∘ vertex (d - 1) r) k ha, one_mul]
  simp only [hrow, Finset.sum_const, Finset.card_univ, chain_card,
    nsmul_eq_mul, Nat.cast_pow, mass]

/-- After the root switches to the first row's bit, the root is alone on
its list resources. -/
theorem first_alone {d : ℕ} (hd : 0 < d) (s : Bits (Person d))
    (matched : ∀ (r : ChainId d) (j : Fin d), s (vertex (d - 1) r j) = s none) :
    (∑ r : ChainId d, ∑ k : Fin d, rowOut d (d - 1) s r k) ≤
      (d : ℝ) ^ d * mass d * eps d := by
  have he : d - 1 + 1 = d := by omega
  have hrow (r : ChainId d) (k : Fin d) : rowOut d (d - 1) s r k ≤ eps d * g k := by
    have ha : ∀ j : Fin d, (s ∘ vertex (d - 1) r) j =
        (s ∘ vertex (d - 1 + 1) r) k := by
      intro j
      simp only [Function.comp_apply, he, vertex_top]
      exact matched r j
    unfold rowOut
    rw [rowScale_top]
    simpa only [one_mul] using parent_alone (A := 1) zero_le_one
      (s ∘ vertex (d - 1 + 1) r) (s ∘ vertex (d - 1) r) k ha
  calc
    _ ≤ ∑ _r : ChainId d, ∑ k : Fin d, eps d * g k :=
      Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun k _ => hrow r k))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, chain_card, nsmul_eq_mul,
        Nat.cast_pow, ← Finset.mul_sum]
      unfold mass
      ring

theorem root_terminal {d : ℕ} (hd : 0 < d) (s : Bits (Person d)) :
    0 ≤ (∑ j : Fin d, terminalPrice d s j (s none)) ∧
    (∑ j : Fin d, terminalPrice d s j (s none)) ≤
      ((d : ℝ) / 4) ^ d * mass d * (2 : ℝ) ^ d := by
  have h (j : Fin d) := terminal_bounds (d := d) (w := playerWeight d)
    (none : Person d) (fun r : ChainId d => vertex 0 r j) rfl
    (fun r => (playerWeight_pos hd _).le) (leaf_weight_sum hd j)
    (leaf_scale_pos hd j).le (s none) s
  constructor
  · exact Finset.sum_nonneg (fun j _ => (h j).1)
  · calc
      _ ≤ ∑ j : Fin d, scale (rowScale d 0) j * (2 : ℝ) ^ d :=
        Finset.sum_le_sum (fun j _ => (h j).2.1)
      _ = _ := by
        simp only [leaf_scale_eq hd, mass, Finset.mul_sum, Finset.sum_mul]

/-- In one fixed purported equilibrium the terminal row is forced first.
Induction then forces every higher row away from the root bit. -/
theorem force_chain {d : ℕ} (hd : 16 ≤ d) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : 128 * α ≤ (d : ℝ)) (s : Bits (Person d))
    (stable : ∀ i b, totalCost d s i ≤ α * totalCost d (Function.update s i b) i)
    (r : ChainId d) (t : ℕ) (ht : t < d) :
    ∀ j : Fin d, s (vertex t r j) ≠ s none := by
  have hd0 : 0 < d := by omega
  induction t with
  | zero =>
    exact force_terminal (w := playerWeight d) hd hα0 hα (rowScale_pos hd0 0)
      (vertex 1 r) (vertex (d := d) 0) r (vertex_inj hd0 r)
      none (fun j => (vertex_ne hd0 r j).symm) rfl
      (fun k j => (playerWeight_pos hd0 _).le) (leaf_weight_sum hd0)
      s (totalCost d) stable (fun z j => total_leaf hd0 z r j)
  | succ t ih =>
    have ht0 : t < d := by omega
    refine force_from_next hd hα0 hα (rowScale_pos hd0 (t + 1))
      (vertex (t + 1 + 1) r) (vertex (t + 1) r) (vertex t r)
      (vertex_inj ht r) (vertex_sep ht0 r) (s none) s (totalCost d)
      stable ?_ (ih ht0)
    intro z j
    rw [total_internal ht]
    unfold rowOut rowIn
    rw [rowScale_step ht]

/-- The construction contradicts universality for every factor at most d/128.
All strategy choices and deviations are evaluated in the same finite game. -/
theorem impossible {d : ℕ} (hd : 16 ≤ d) {α : ℝ}
    (hα : 128 * α ≤ (d : ℝ)) (hu : Universal d α) : False := by
  have hd0 : 0 < d := by omega
  have hα0 : 0 ≤ α := zero_le_one.trans hu.1
  obtain ⟨s, hs⟩ := (built_total hd0).equilibrium (playerWeight_pos hd0) hu
  have forced (r : ChainId d) (j : Fin d) : s (vertex (d - 1) r j) ≠ s none :=
    force_chain hd hα0 hα s hs r (d - 1) (by omega) j
  let z := Function.update s none (!(s none))
  have matched (r : ChainId d) (j : Fin d) : z (vertex (d - 1) r j) = z none := by
    have hn : vertex (d - 1) r j ≠ none := vertex_ne (by omega) r j
    simp only [z, Function.update_self, Function.update_of_ne hn]
    exact flip_of_ne (forced r j)
  have hbefore : (d : ℝ) ^ d * mass d ≤ totalCost d s none := by
    rw [total_root hd0, first_full hd0 s forced]
    exact le_add_of_nonneg_right (root_terminal hd0 s).1
  have hafter : totalCost d z none ≤ (d : ℝ) ^ d * mass d * eps d +
      ((d : ℝ) / 4) ^ d * mass d * (2 : ℝ) ^ d := by
    rw [total_root hd0]
    exact add_le_add (first_alone hd0 z matched) (root_terminal hd0 z).2
  exact root_clash hd hα0 hα (hs none (!(s none))) hbefore hafter

end FE222.Lower

namespace FE222

theorem leastFactor_linear_lower {d : ℕ} (hd : 16 ≤ d) :
    (d : ℝ) / 128 < leastFactor d := by
  by_contra! h
  have hh : 128 * leastFactor d ≤ (d : ℝ) := by linarith only [h]
  exact Lower.impossible hd hh (leastFactor_isLeast d).1

end FE222

/-- The least universal approximation factor exists at every degree and
has asymptotic order Θ(d), expressed by eventual positive constant bounds.
Universality quantifies over all finite weighted atomic congestion games
in the statement, including games with zero costs and empty actions. -/
theorem resolution :
    (∀ d : ℕ, IsLeast {α : ℝ | FE222.Universal d α} (FE222.leastFactor d)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      c * (d : ℝ) ≤ FE222.leastFactor d ∧ FE222.leastFactor d ≤ C * (d : ℝ)) := by
  refine ⟨FE222.leastFactor_isLeast, 1 / 128, 2, by norm_num, by norm_num, 16, ?_⟩
  intro d hd
  have hd' : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  constructor
  · linarith only [FE222.leastFactor_linear_lower hd]
  · linarith only [hd', FE222.leastFactor_upper d]

#print axioms resolution
