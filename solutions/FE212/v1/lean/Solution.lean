
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FE212
noncomputable section

open Relation

/-- The two gains cannot both reach the prescribed threshold. -/
theorem incompatible_gains (s r : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : 17 / 64 ≤ s * r) (hb : 17 / 64 ≤ (1-s) * (1-r)) : False := by
  have hu : s * (1-s) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (s - 1 / 2)]
  rcases le_total r (1-s) with h | h
  · have hm := mul_le_mul_of_nonneg_left h hs
    linarith
  · have hr : 1-r ≤ s := by linarith
    have hm := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hs')
    linarith

/-- This also handles a first player whose support is the singleton {1}. -/
theorem obstruction (x y s r : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 ≤ s ∧ s ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
    (hc : x = 0 ∨ y = 0)
    (h₁ : x < 1 → 0 ≤ s * r - 17 / 64 - y)
    (h₂ : y < 1 → 0 ≤ (1-s) * (1-r) - 17 / 64 - x) : False := by
  have ha : s * r ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hr.2 hs.1
    linarith [hs.2]
  have hb : (1-s) * (1-r) ≤ 1 := by
    have hm := mul_nonneg (sub_nonneg.mpr hs.2) hr.1
    linarith [hs.1]
  have hx' : x < 1 := by
    rcases hc with h | h
    · linarith
    · have hd := h₂ (by linarith)
      linarith
  have hy' : y < 1 := by
    have hd := h₁ hx'
    linarith
  apply incompatible_gains s r hs.1 hs.2
  · linarith [h₁ hx']
  · linarith [h₂ hy']

inductive Player where
  | x | y | s | q | r
  deriving DecidableEq

instance : Fintype Player where
  elems := {.x, .y, .s, .q, .r}
  complete i := by cases i <;> simp

abbrev Vertex := Player → Bool
abbrev Shares := Player → ℝ
abbrev Game := Player → Vertex → ℝ

def vertex (x y s q r : Bool) : Vertex
  | .x => x
  | .y => y
  | .s => s
  | .q => q
  | .r => r

def cube : Set Shares := {p | ∀ i, 0 ≤ p i ∧ p i ≤ 1}

def mass (p : Shares) (i : Player) (a : Bool) : ℝ :=
  if a then p i else 1 - p i

def avg (t : ℝ) (f : Bool → ℝ) : ℝ :=
  (1-t) * f false + t * f true

@[simp] theorem avg_const (t z : ℝ) : avg t (fun _ => z) = z := by
  unfold avg
  ring

/-- Independent product expectation, forcing the focal player's action.
Averaging over the overwritten coordinate has no effect. -/
def expected (u : Game) (p : Shares) (i : Player) (a : Bool) : ℝ :=
  avg (p .x) fun x =>
  avg (p .y) fun y =>
  avg (p .s) fun s =>
  avg (p .q) fun q =>
  avg (p .r) fun r =>
    u i (Function.update (vertex x y s q r) i a)

/-- Replicator right-hand side for either action, including at the boundary. -/
def drift (u : Game) (p : Shares) (i : Player) (a : Bool) : ℝ :=
  mass p i a * (expected u p i a - avg (p i) (expected u p i))

def Edge (u : Game) (v w : Vertex) : Prop :=
  ∃ i, v i ≠ w i ∧ (∀ j, j ≠ i → v j = w j) ∧ u i v ≤ u i w

/-- Nonempty, strongly connected and closed under all response edges.
Closure implies maximality among strongly connected sets. -/
def IsSink (u : Game) (S : Set Vertex) : Prop :=
  S.Nonempty ∧
  (∀ v ∈ S, ∀ w ∈ S, ReflTransGen (Edge u) v w) ∧
  (∀ v ∈ S, ∀ w, Edge u v w → w ∈ S)

def content (S : Set Vertex) : Set Shares :=
  {p | p ∈ cube ∧ ∀ v : Vertex, (∀ i, 0 < mass p i (v i)) → v ∈ S}

def face (B : Player → Set Bool) : Set Shares :=
  {p | p ∈ cube ∧ ∀ i a, 0 < mass p i a → a ∈ B i}

/-- Equality of the support and the entire restricted argmin, for every player. -/
def LocalSource (u : Game) (S : Set Vertex) (p : Shares) : Prop :=
  p ∈ content S ∧ ∃ B : Player → Set Bool,
    (∀ i, (B i).Nonempty) ∧ p ∈ face B ∧ ¬ (face B ⊆ content S) ∧
    ∀ i a, 0 < mass p i a ↔
      a ∈ B i ∧ ∀ b ∈ B i, expected u p i a ≤ expected u p i b

def bit (a : Bool) : ℝ := if a then 1 else 0

def gain (p : Shares) : Player → ℝ
  | .x => p .s * p .r - 17 / 64 - p .y
  | .y => (1-p .s) * (1-p .r) - 17 / 64 - p .x
  | .s => 2 * p .q - 1
  | .q => 1 - 2 * p .s
  | .r => 2 * p .q - 1

/-- Fixed normal-form payoffs, evaluated on pure profiles only. -/
def game (i : Player) (v : Vertex) : ℝ :=
  if v i then gain (fun j => bit (v j)) i else 0

set_option maxHeartbeats 800000 in
theorem expected_game (p : Shares) (i : Player) (a : Bool) :
    expected game p i a = if a then gain p i else 0 := by
  cases i <;> cases a <;>
    simp [expected, game, gain, vertex, bit] <;>
    simp [avg] <;> ring

theorem drift_game (p : Shares) (i : Player) (a : Bool) :
    drift game p i a =
      if a then p i * (1-p i) * gain p i else -(p i * (1-p i) * gain p i) := by
  cases a <;> simp [drift, mass, avg, expected_game] <;> ring

def sink : Set Vertex := {v | v .x = false ∨ v .y = false}

theorem mem_content_iff (p : Shares) :
    p ∈ content sink ↔ p ∈ cube ∧ (p .x = 0 ∨ p .y = 0) := by
  constructor
  · rintro ⟨hp, hall⟩
    refine ⟨hp, ?_⟩
    let v : Vertex := fun i => if 0 < p i then true else false
    have hs : ∀ i, 0 < mass p i (v i) := by
      intro i
      by_cases h : 0 < p i
      · simp [v, mass, h]
      · have hz : p i = 0 := le_antisymm (le_of_not_gt h) (hp i).1
        simp [v, mass, hz]
    have hv : v .x = false ∨ v .y = false := hall v hs
    have hz (i : Player) (hi : v i = false) : p i = 0 := by
      refine le_antisymm (le_of_not_gt ?_) (hp i).1
      intro h
      simp [v, h] at hi
    exact hv.imp (hz .x) (hz .y)
  · rintro ⟨hp, hc⟩
    refine ⟨hp, ?_⟩
    intro v hv
    have hz (i : Player) (hi : p i = 0) : v i = false := by
      have hvi := hv i
      cases he : v i with
      | false => rfl
      | true => simp [mass, he, hi] at hvi
    exact hc.imp (hz .x) (hz .y)

theorem extending_face (B : Player → Set Bool) (h : ¬ (face B ⊆ content sink)) :
    true ∈ B .x ∧ true ∈ B .y := by
  constructor
  · by_contra ha
    apply h
    intro p hp
    refine (mem_content_iff p).mpr ⟨hp.1, Or.inl ?_⟩
    exact le_antisymm (le_of_not_gt fun hpos => ha (hp.2 .x true hpos)) (hp.1 .x).1
  · by_contra ha
    apply h
    intro p hp
    refine (mem_content_iff p).mpr ⟨hp.1, Or.inr ?_⟩
    exact le_antisymm (le_of_not_gt fun hpos => ha (hp.2 .y true hpos)) (hp.1 .y).1

theorem no_local_source (p : Shares) : ¬ LocalSource game sink p := by
  rintro ⟨hc, B, _, _, hout, hmin⟩
  obtain ⟨hp, hzero⟩ := (mem_content_iff p).mp hc
  obtain ⟨hx, hy⟩ := extending_face B hout
  have hd (i : Player) (hi : true ∈ B i) (hlt : p i < 1) : 0 ≤ gain p i := by
    have hz : 0 < mass p i false := sub_pos.mpr hlt
    have he := ((hmin i false).mp hz).2 true hi
    simpa [expected_game] using he
  exact obstruction (p .x) (p .y) (p .s) (p .r) (hp .x).1 (hp .y).1
    (hp .s) (hp .r) hzero (hd .x hx) (hd .y hy)

theorem sink_closed (v : Vertex) (hv : v ∈ sink) (w : Vertex)
    (he : Edge game v w) : w ∈ sink := by
  obtain ⟨i, _, hsame, hpay⟩ := he
  by_contra hw
  change ¬ (w .x = false ∨ w .y = false) at hw
  have wx : w .x = true := by
    cases h : w .x
    · exact (hw (Or.inl h)).elim
    · rfl
  have wy : w .y = true := by
    cases h : w .y
    · exact (hw (Or.inr h)).elim
    · rfl
  change v .x = false ∨ v .y = false at hv
  rcases hv with vx | vy
  · have hi : i = .x := by
      by_contra hn
      have hf := hsame .x (Ne.symm hn)
      simp [vx, wx] at hf
    subst i
    cases hs : w .s <;> cases hr : w .r <;>
      norm_num [game, gain, bit, vx, wx, wy, hs, hr] at hpay
  · have hi : i = .y := by
      by_contra hn
      have hf := hsame .y (Ne.symm hn)
      simp [vy, wy] at hf
    subst i
    cases hs : w .s <;> cases hr : w .r <;>
      norm_num [game, gain, bit, vy, wx, wy, hs, hr] at hpay

abbrev Walk := ReflTransGen (Edge game)

theorem turn_q (x y s r : Bool) :
    Walk (vertex x y s s r) (vertex x y s (!s) r) := by
  refine ReflTransGen.single ⟨.q, ?_, ?_, ?_⟩
  · cases s <;> simp [vertex]
  · intro j hj
    cases j <;> first | rfl | exact (hj rfl).elim
  · cases s <;> norm_num [game, gain, bit, vertex]

theorem turn_s (x y q r : Bool) :
    Walk (vertex x y (!q) q r) (vertex x y q q r) := by
  refine ReflTransGen.single ⟨.s, ?_, ?_, ?_⟩
  · cases q <;> simp [vertex]
  · intro j hj
    cases j <;> first | rfl | exact (hj rfl).elim
  · cases q <;> norm_num [game, gain, bit, vertex]

theorem turn_r (x y s q : Bool) :
    Walk (vertex x y s q (!q)) (vertex x y s q q) := by
  refine ReflTransGen.single ⟨.r, ?_, ?_, ?_⟩
  · cases q <;> simp [vertex]
  · intro j hj
    cases j <;> first | rfl | exact (hj rfl).elim
  · cases q <;> norm_num [game, gain, bit, vertex]

theorem cycle_paths (x y s q r : Bool) :
    Walk (vertex x y false false r) (vertex x y s q r) ∧
    Walk (vertex x y s q r) (vertex x y false false r) := by
  have a := turn_q x y false r
  have b := turn_s x y true r
  have c := turn_q x y true r
  have d := turn_s x y false r
  cases s <;> cases q
  · exact ⟨ReflTransGen.refl, ReflTransGen.refl⟩
  · exact ⟨a, b.trans (c.trans d)⟩
  · exact ⟨a.trans (b.trans c), d⟩
  · exact ⟨a.trans b, c.trans d⟩

def base (x y : Bool) : Vertex := vertex x y false false false

theorem control_paths (x y s q r : Bool) :
    Walk (base x y) (vertex x y s q r) ∧ Walk (vertex x y s q r) (base x y) := by
  have up : Walk (base x y) (vertex x y false false true) :=
    (cycle_paths x y false true false).1.trans
      ((turn_r x y false true).trans (cycle_paths x y false true true).2)
  cases r
  · exact cycle_paths x y s q false
  · exact ⟨up.trans (cycle_paths x y s q true).1,
      (cycle_paths x y s q true).2.trans (turn_r x y false false)⟩

theorem base_paths (x y : Bool) (h : x = false ∨ y = false) :
    Walk (base false false) (base x y) ∧ Walk (base x y) (base false false) := by
  have xu : Walk (vertex false false true false true)
      (vertex true false true false true) := by
    refine ReflTransGen.single ⟨.x, by simp [vertex], ?_, ?_⟩
    · intro j hj
      cases j <;> first | rfl | exact (hj rfl).elim
    · norm_num [game, gain, vertex, bit]
  have xd : Walk (base true false) (base false false) := by
    refine ReflTransGen.single ⟨.x, by simp [base, vertex], ?_, ?_⟩
    · intro j hj
      cases j <;> first | rfl | exact (hj rfl).elim
    · norm_num [game, gain, base, vertex, bit]
  have yu : Walk (base false false) (base false true) := by
    refine ReflTransGen.single ⟨.y, by simp [base, vertex], ?_, ?_⟩
    · intro j hj
      cases j <;> first | rfl | exact (hj rfl).elim
    · norm_num [game, gain, base, vertex, bit]
  have yd : Walk (vertex false true true false true)
      (vertex false false true false true) := by
    refine ReflTransGen.single ⟨.y, by simp [vertex], ?_, ?_⟩
    · intro j hj
      cases j <;> first | rfl | exact (hj rfl).elim
    · norm_num [game, gain, vertex, bit]
  cases x <;> cases y
  · exact ⟨ReflTransGen.refl, ReflTransGen.refl⟩
  · exact ⟨yu, (control_paths false true true false true).1.trans
      (yd.trans (control_paths false false true false true).2)⟩
  · exact ⟨(control_paths false false true false true).1.trans
      (xu.trans (control_paths true false true false true).2), xd⟩
  · simp at h

theorem hub_paths (v : Vertex) (hv : v ∈ sink) :
    Walk (base false false) v ∧ Walk v (base false false) := by
  have a := base_paths (v .x) (v .y) hv
  have b := control_paths (v .x) (v .y) (v .s) (v .q) (v .r)
  have he : vertex (v .x) (v .y) (v .s) (v .q) (v .r) = v := by
    funext i
    cases i <;> rfl
  rw [he] at b
  exact ⟨a.1.trans b.1, b.2.trans a.2⟩

theorem sink_is_sink : IsSink game sink := by
  refine ⟨⟨base false false, Or.inl rfl⟩, ?_, sink_closed⟩
  intro v hv w hw
  exact (hub_paths v hv).2.trans (hub_paths w hw).1



theorem walk_mem {S : Set Vertex} (hS : IsSink game S) {v w : Vertex}
    (hv : v ∈ S) (h : Walk v w) : w ∈ S := by
  induction h with
  | refl => exact hv
  | tail _ e ih => exact hS.2.2 _ ih _ e

theorem sink_unique (S : Set Vertex) (hS : IsSink game S) : S = sink := by
  obtain ⟨v, hv⟩ := hS.1
  have meet : ∃ w ∈ S, w ∈ sink := by
    by_cases hin : v ∈ sink
    · exact ⟨v, hv, hin⟩
    change ¬ (v .x = false ∨ v .y = false) at hin
    have vx : v .x = true := by
      cases h : v .x
      · exact (hin (Or.inl h)).elim
      · rfl
    have vy : v .y = true := by
      cases h : v .y
      · exact (hin (Or.inr h)).elim
      · rfl
    let w : Vertex := Function.update v .x false
    have wx : w .x = false := by simp [w]
    have he : Edge game v w := by
      refine ⟨.x, by simp [vx, wx], ?_, ?_⟩
      · intro j hj
        simp [w, hj]
      · cases hs : v .s <;> cases hr : v .r <;>
          norm_num [game, gain, bit, vx, vy, wx, hs, hr]
    exact ⟨w, hS.2.2 v hv w he, Or.inl wx⟩
  obtain ⟨w, hw, hw'⟩ := meet
  apply Set.Subset.antisymm
  · intro a ha
    exact walk_mem sink_is_sink hw' (hS.2.1 w hw a ha)
  · intro a ha
    exact walk_mem hS hw (sink_is_sink.2.1 w hw' a ha)

/-- Open sup-norm proximity to a set in the five binary share coordinates. -/
def CloseTo (C : Set Shares) (p : Shares) (ε : ℝ) : Prop :=
  ∃ q ∈ C, ∀ i, |p i - q i| < ε

theorem close_content_iff {p : Shares} (hp : p ∈ cube) (ε : ℝ) :
    CloseTo (content sink) p ε ↔ min (p .x) (p .y) < ε := by
  constructor
  · rintro ⟨q, hq, h⟩
    rcases ((mem_content_iff q).mp hq).2 with hx | hy
    · have hh := h .x
      rw [hx, sub_zero, abs_of_nonneg (hp .x).1] at hh
      exact lt_of_le_of_lt (min_le_left _ _) hh
    · have hh := h .y
      rw [hy, sub_zero, abs_of_nonneg (hp .y).1] at hh
      exact lt_of_le_of_lt (min_le_right _ _) hh
  · intro h
    have aux (i : Player) (hi : p i < ε) (hi' : i = .x ∨ i = .y) :
        CloseTo (content sink) p ε := by
      let q : Shares := Function.update p i 0
      have hqi : q i = 0 := by simp [q]
      have hqj (j : Player) (hj : j ≠ i) : q j = p j := by simp [q, hj]
      have hq : q ∈ cube := by
        intro j
        by_cases hj : j = i
        · rw [hj, hqi]
          exact ⟨le_rfl, zero_le_one⟩
        · rw [hqj j hj]
          exact hp j
      refine ⟨q, (mem_content_iff q).mpr ⟨hq, ?_⟩, ?_⟩
      · rcases hi' with e | e
        · left
          rw [← e]
          exact hqi
        · right
          rw [← e]
          exact hqi
      · intro j
        by_cases hj : j = i
        · rw [hj, hqi, sub_zero, abs_of_nonneg (hp i).1]
          exact hi
        · rw [hqj j hj, sub_self, abs_zero]
          exact lt_of_le_of_lt (hp i).1 hi
    rcases le_total (p .x) (p .y) with hxy | hyx
    · rw [min_eq_left hxy] at h
      exact aux .x h (Or.inl rfl)
    · rw [min_eq_right hyx] at h
      exact aux .y h (Or.inr rfl)

theorem compact_cube : IsCompact cube := by
  have he : cube = Set.Icc (0 : Shares) (fun _ => (1 : ℝ)) := by
    apply Set.ext
    intro p
    constructor
    · intro hp
      exact ⟨fun i => (hp i).1, fun i => (hp i).2⟩
    · rintro ⟨h₀, h₁⟩ i
      exact ⟨h₀ i, h₁ i⟩
  rw [he]
  exact isCompact_Icc

/-- Compactness gives a common strip inside every open neighborhood of C. -/
theorem neighborhood_strip (U : Set Shares) (hU : IsOpen U)
    (hc : content sink ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ cube, p .x < δ → p ∈ U := by
  have hk : IsCompact (cube \ U) := compact_cube.inter_right hU.isClosed_compl
  by_cases hn : (cube \ U).Nonempty
  · obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn hn (continuous_apply Player.x).continuousOn
    have hpos : 0 < a .x := by
      apply lt_of_le_of_ne (ha.1 .x).1
      intro he
      exact ha.2 (hc ((mem_content_iff a).mpr ⟨ha.1, Or.inl he.symm⟩))
    refine ⟨a .x, hpos, ?_⟩
    intro p hp hlt
    by_contra hout
    exact (not_le_of_gt hlt) (hmin (show p ∈ cube \ U from ⟨hp, hout⟩))
  · refine ⟨1, zero_lt_one, ?_⟩
    intro p hp _
    by_contra hout
    exact hn ⟨p, hp, hout⟩

section ScalarCalculus
open Filter Topology

/-- The ordinary real difference quotient. -/
def realSlope (f : ℝ → ℝ) (x y : ℝ) : ℝ := (f y - f x) / (y-x)

/-- The two-sided real derivative, defined by its punctured-neighborhood limit. -/
structure HasDerivAt (f : ℝ → ℝ) (d x : ℝ) : Prop where
  lim : Tendsto (realSlope f x) (𝓝[≠] x) (𝓝 d)

variable {f g : ℝ → ℝ} {d e x : ℝ}

theorem fill_limit (h : Tendsto f (𝓝[≠] x) (𝓝 d)) (he : f x = d) :
    Tendsto f (𝓝 x) (𝓝 d) := by
  intro s hs
  have hh : ∀ᶠ y in 𝓝[≠] x, f y ∈ s := h hs
  rw [eventually_nhdsWithin_iff] at hh
  change ∀ᶠ y in 𝓝 x, f y ∈ s
  refine hh.mono ?_
  intro y hy
  by_cases hxy : y = x
  · rw [hxy, he]
    exact mem_of_mem_nhds hs
  · exact hy hxy

theorem HasDerivAt.continuousAt (h : HasDerivAt f d x) : ContinuousAt f x := by
  have hid : Tendsto (fun y : ℝ => y) (𝓝[≠] x) (𝓝 x) :=
    continuous_id.continuousWithinAt
  have hx : Tendsto (fun _ : ℝ => x) (𝓝[≠] x) (𝓝 x) := tendsto_const_nhds
  have hc : Tendsto (fun _ : ℝ => f x) (𝓝[≠] x) (𝓝 (f x)) := tendsto_const_nhds
  have hl := (h.lim.mul (hid.sub hx)).add hc
  rw [sub_self, mul_zero, zero_add] at hl
  have hne : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  refine fill_limit (hl.congr' (hne.mono ?_)) rfl
  intro y hy
  change (f y - f x) / (y-x) * (y-x) + f x = f y
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hy), sub_add_cancel]

theorem scalar_const_deriv (c t : ℝ) : HasDerivAt (fun _ => c) 0 t := by
  constructor
  have hh : realSlope (fun _ => c) t = fun _ => 0 := by
    funext y
    simp [realSlope]
  rw [hh]
  exact tendsto_const_nhds

theorem hasDerivAt_id' (t : ℝ) : HasDerivAt (fun y => y) 1 t := by
  constructor
  have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] t) (𝓝 1) := tendsto_const_nhds
  have hne : ∀ᶠ y in 𝓝[≠] t, y ≠ t := self_mem_nhdsWithin
  refine hc.congr' (hne.mono ?_)
  intro y hy
  exact (div_self (sub_ne_zero.mpr hy)).symm

theorem HasDerivAt.add (hf : HasDerivAt f d x) (hg : HasDerivAt g e x) :
    HasDerivAt (fun y => f y + g y) (d+e) x := by
  constructor
  refine (hf.lim.add hg.lim).congr' (Eventually.of_forall ?_)
  intro y
  change (f y - f x)/(y-x) + (g y - g x)/(y-x) =
    (f y + g y - (f x + g x))/(y-x)
  ring

theorem HasDerivAt.sub (hf : HasDerivAt f d x) (hg : HasDerivAt g e x) :
    HasDerivAt (fun y => f y - g y) (d-e) x := by
  constructor
  refine (hf.lim.sub hg.lim).congr' (Eventually.of_forall ?_)
  intro y
  change (f y - f x)/(y-x) - (g y - g x)/(y-x) =
    (f y - g y - (f x - g x))/(y-x)
  ring

theorem HasDerivAt.mul (hf : HasDerivAt f d x) (hg : HasDerivAt g e x) :
    HasDerivAt (fun y => f y * g y) (d * g x + f x * e) x := by
  constructor
  have hg' : Tendsto g (𝓝[≠] x) (𝓝 (g x)) := hg.continuousAt.continuousWithinAt
  have hc : Tendsto (fun _ : ℝ => f x) (𝓝[≠] x) (𝓝 (f x)) := tendsto_const_nhds
  refine ((hf.lim.mul hg').add (hc.mul hg.lim)).congr' (Eventually.of_forall ?_)
  intro y
  change (f y - f x)/(y-x) * g y + f x * ((g y - g x)/(y-x)) =
    (f y * g y - f x * g x)/(y-x)
  ring

theorem HasDerivAt.neg (hf : HasDerivAt f d x) :
    HasDerivAt (fun y => -f y) (-d) x := by
  simpa only [zero_sub] using (scalar_const_deriv 0 x).sub hf

theorem HasDerivAt.add_const (hf : HasDerivAt f d x) (c : ℝ) :
    HasDerivAt (fun y => f y + c) d x := by
  simpa only [add_zero] using hf.add (scalar_const_deriv c x)

theorem HasDerivAt.sub_const (hf : HasDerivAt f d x) (c : ℝ) :
    HasDerivAt (fun y => f y - c) d x := by
  simpa only [sub_zero] using hf.sub (scalar_const_deriv c x)

theorem HasDerivAt.const_sub (hf : HasDerivAt f d x) (c : ℝ) :
    HasDerivAt (fun y => c - f y) (-d) x := by
  simpa only [zero_sub] using (scalar_const_deriv c x).sub hf

theorem HasDerivAt.mul_const (hf : HasDerivAt f d x) (c : ℝ) :
    HasDerivAt (fun y => f y * c) (d*c) x := by
  simpa only [mul_zero, add_zero] using hf.mul (scalar_const_deriv c x)

theorem HasDerivAt.const_mul (hf : HasDerivAt f d x) (c : ℝ) :
    HasDerivAt (fun y => c * f y) (c*d) x := by
  simpa only [zero_mul, zero_add] using (scalar_const_deriv c x).mul hf

/-- Filling the outer quotient at its center handles repeated inner values. -/
theorem HasDerivAt.comp (t : ℝ) (hf : HasDerivAt f d (g t))
    (hg : HasDerivAt g e t) : HasDerivAt (f ∘ g) (d*e) t := by
  let D : ℝ → ℝ := fun y => if y = g t then d else realSlope f (g t) y
  have hD : Tendsto D (𝓝 (g t)) (𝓝 d) := by
    refine fill_limit ?_ (by simp [D])
    have hne : ∀ᶠ y in 𝓝[≠] (g t), y ≠ g t := self_mem_nhdsWithin
    refine hf.lim.congr' (hne.mono ?_)
    intro y hy
    simp only [D, ite_eq_right hy]
  have hg' : Tendsto g (𝓝[≠] t) (𝓝 (g t)) := hg.continuousAt.continuousWithinAt
  constructor
  refine ((hD.comp hg').mul hg.lim).congr' (Eventually.of_forall ?_)
  intro y
  change D (g y) * ((g y - g t)/(y-t)) = (f (g y) - f (g t))/(y-t)
  by_cases he : g y = g t
  · simp [he]
  · have hval : D (g y) = (f (g y) - f (g t))/(g y - g t) := by
      simp only [D, ite_eq_right he, realSlope]
    rw [hval, ← mul_div_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr he)]

end ScalarCalculus

/-- A complete trajectory, with the replicator equation imposed on both actions. -/
def Solution (u : Game) (P : ℝ → Shares) : Prop :=
  (∀ t, P t ∈ cube) ∧
  ∀ t i a, HasDerivAt (fun s => mass (P s) i a) (drift u (P t) i a) t

def Invariant (u : Game) (C : Set Shares) : Prop :=
  ∀ P, Solution u P → ∀ a b : ℝ, P a ∈ C → P b ∈ C

/-- The open ambient set U represents its relative intersection with the cube.
The waiting time is chosen before the initial state and trajectory. -/
def UniformlyAttracts (u : Game) (C : Set Shares) : Prop :=
  ∃ U : Set Shares, IsOpen U ∧ C ⊆ U ∧
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
      ∀ P, Solution u P → P 0 ∈ U → ∀ t : ℝ, T ≤ t → CloseTo C (P t) ε

def Attractor (u : Game) (C : Set Shares) : Prop :=
  Invariant u C ∧ UniformlyAttracts u C

theorem Solution.shift {u : Game} {P : ℝ → Shares} (h : Solution u P) (s : ℝ) :
    Solution u (fun t => P (t+s)) := by
  refine ⟨fun t => h.1 (t+s), ?_⟩
  intro t i a
  have hd := (h.2 (t+s) i a).comp t ((hasDerivAt_id' t).add_const s)
  simpa only [Function.comp_def, mul_one, one_mul] using hd

/-- A scalar derivative lower bound with an explicit derivative witness. -/
def Rate (f : ℝ → ℝ) (m t : ℝ) : Prop :=
  ∃ d : ℝ, HasDerivAt f d t ∧ m ≤ d

open Filter Topology in
/-- A secant bound from the derivative limit and compactness. -/
theorem secant_lower {f : ℝ → ℝ} {a b m : ℝ} (hf : Continuous f)
    (hab : a ≤ b) (h : ∀ t ∈ Set.Ioo a b, Rate f m t) :
    m * (b-a) ≤ f b - f a := by
  rcases hab.eq_or_lt with e | e
  · subst b
    simp
  have take_right (x : ℝ) (hxb : x < b) (p : ℝ → Prop)
      (hp : ∀ᶠ y in 𝓝[≠] x, p y) : ∃ y : ℝ, x < y ∧ y < b ∧ p y := by
    have hl : 𝓝[>] x ≤ 𝓝[≠] x := nhdsWithin_mono x (by
      intro y hy
      exact ne_of_gt (show x < y from hy))
    have h₁ : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
    have h₂ : ∀ᶠ y in 𝓝[>] x, y < b :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxb)
    exact (h₁.and (h₂.and (hp.filter_mono hl))).exists
  by_contra hn
  have hs : (f b - f a) / (b-a) < m :=
    (div_lt_iff₀ (sub_pos.mpr e)).mpr (lt_of_not_ge hn)
  obtain ⟨k, hsk, hkm⟩ := exists_between hs
  let g : ℝ → ℝ := fun t => f t - k*t
  have hg : Continuous g := hf.sub (continuous_const.mul continuous_id)
  have hba : g b < g a := by
    have hk := (div_lt_iff₀ (sub_pos.mpr e)).mp hsk
    dsimp only [g]
    linarith
  have hga : Tendsto g (𝓝[≠] a) (𝓝 (g a)) :=
    hg.continuousAt.continuousWithinAt
  have hnear : ∀ᶠ v in 𝓝 (g a), g b < v := Ioi_mem_nhds hba
  obtain ⟨c, hac, hcb, hgc⟩ := take_right a e (fun y => g b < g y)
    (hga.eventually hnear)
  have hne : (Set.Icc c b).Nonempty := ⟨c, le_rfl, hcb.le⟩
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg.continuousOn
  have hct : g c ≤ g t := hmax (show c ∈ Set.Icc c b from ⟨le_rfl, hcb.le⟩)
  have htb : t < b := by
    apply lt_of_le_of_ne ht.2
    intro heq
    rw [heq] at hct
    exact (not_le_of_gt hgc) hct
  obtain ⟨d, hd, hmd⟩ := h t ⟨lt_of_lt_of_le hac ht.1, htb⟩
  have hkd : k < d := lt_of_lt_of_le hkm hmd
  have hlim := hd.lim
  have hdnear : ∀ᶠ v in 𝓝 d, k < v := Ioi_mem_nhds hkd
  obtain ⟨y, hty, hyb, hsy⟩ := take_right t htb (fun y => k < realSlope f t y)
    (hlim.eventually hdnear)
  rw [realSlope] at hsy
  have hinc := (lt_div_iff₀ (sub_pos.mpr hty)).mp hsy
  have hyt : g y ≤ g t :=
    hmax (show y ∈ Set.Icc c b from ⟨ht.1.trans hty.le, hyb.le⟩)
  dsimp only [g] at hyt
  linarith

theorem rate_nondec {f : ℝ → ℝ} (h : ∀ t, Rate f 0 t) : Monotone f := by
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨_, hd, _⟩ := h t
    exact hd.continuousAt
  intro a b hab
  have hh := secant_lower hf hab (fun t _ => h t)
  linarith

open Filter Topology in
/-- The exponential secant slope lies between the two endpoint values.
This gives its derivative using only the elementary exponential bounds. -/
theorem exp_slope_deriv (x : ℝ) : HasDerivAt Real.exp (Real.exp x) x := by
  have tangent (a b : ℝ) : Real.exp a * (b-a) ≤ Real.exp b - Real.exp a := by
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a))
      (Real.exp_pos a).le
    rw [← Real.exp_add, show a + (b-a) = b by ring] at hm
    linarith
  have bounds (y : ℝ) (hy : y ≠ x) :
      min (Real.exp y) (Real.exp x) ≤ realSlope Real.exp x y ∧
      realSlope Real.exp x y ≤ max (Real.exp y) (Real.exp x) := by
    unfold realSlope
    have hlo := tangent x y
    have hhi : Real.exp y - Real.exp x ≤ Real.exp y * (y-x) := by
      linarith only [tangent y x]
    rcases lt_or_gt_of_ne hy with h | h
    · have hn := sub_neg.mpr h
      exact ⟨(min_le_left _ _).trans ((le_div_iff_of_neg hn).mpr hhi),
        ((div_le_iff_of_neg hn).mpr hlo).trans (le_max_right _ _)⟩
    · have hp := sub_pos.mpr h
      exact ⟨(min_le_right _ _).trans ((le_div_iff₀ hp).mpr hlo),
        ((div_le_iff₀ hp).mpr hhi).trans (le_max_left _ _)⟩
  have ht : Tendsto Real.exp (𝓝[≠] x) (𝓝 (Real.exp x)) :=
    Real.continuous_exp.continuousWithinAt
  have hc : Tendsto (fun _ : ℝ => Real.exp x) (𝓝[≠] x) (𝓝 (Real.exp x)) :=
    tendsto_const_nhds
  have hl := ht.min hc
  have hu := ht.max hc
  rw [min_self] at hl
  rw [max_self] at hu
  have hne : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  constructor
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hne.mono fun y hy => (bounds y hy).1)
    (hne.mono fun y hy => (bounds y hy).2)

theorem exp_chain {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun u => Real.exp (f u)) (Real.exp (f t) * d) t := by
  simpa only [Function.comp_def, mul_comm] using (exp_slope_deriv (f t)).comp t h

/-- Multiplicative growth with bounded per-capita rates preserves zeros in
both directions of time. -/
theorem zero_persists {f : ℝ → ℝ} (hn : ∀ t, 0 ≤ f t)
    (hd : ∀ t, ∃ d : ℝ, HasDerivAt f d t ∧ -(2*f t) ≤ d ∧ d ≤ 2*f t)
    {a : ℝ} (ha : f a = 0) (b : ℝ) : f b = 0 := by
  have hplus : ∀ t, Rate (fun u => f u * Real.exp (2*u)) 0 t := by
    intro t
    obtain ⟨d, h, hlo, _⟩ := hd t
    have he := exp_chain ((hasDerivAt_id' t).const_mul (2 : ℝ))
    refine ⟨_, h.mul he, ?_⟩
    have hm := mul_nonneg (show 0 ≤ d + 2*f t by linarith) (Real.exp_pos (2*t)).le
    linarith
  have hminus : ∀ t, Rate (fun u => -(f u * Real.exp (-2*u))) 0 t := by
    intro t
    obtain ⟨d, h, _, hhi⟩ := hd t
    have he := exp_chain ((hasDerivAt_id' t).const_mul (-2 : ℝ))
    refine ⟨_, (h.mul he).neg, ?_⟩
    have hm := mul_nonneg (show 0 ≤ 2*f t - d by linarith) (Real.exp_pos (-2*t)).le
    linarith
  apply le_antisymm _ (hn b)
  apply le_of_not_gt
  intro hb
  rcases le_total a b with hab | hba
  · have h := rate_nondec hminus hab
    change -(f a * Real.exp (-2*a)) ≤ -(f b * Real.exp (-2*b)) at h
    rw [ha, zero_mul] at h
    linarith [mul_pos hb (Real.exp_pos (-2*b))]
  · have h := rate_nondec hplus hba
    change f b * Real.exp (2*b) ≤ f a * Real.exp (2*a) at h
    rw [ha, zero_mul] at h
    linarith [mul_pos hb (Real.exp_pos (2*b))]

theorem gain_bounds {p : Shares} (hp : p ∈ cube) (i : Player) :
    -2 ≤ gain p i ∧ gain p i ≤ 2 := by
  have aux (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
      0 ≤ a*b ∧ a*b ≤ 1 := by
    refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
    linarith [mul_le_mul_of_nonneg_left hb.2 ha.1, ha.2]
  have hu := aux (p .s) (p .r) (hp .s) (hp .r)
  have hv := aux (1-p .s) (1-p .r)
    ⟨sub_nonneg.mpr (hp .s).2, by linarith [(hp .s).1]⟩
    ⟨sub_nonneg.mpr (hp .r).2, by linarith [(hp .r).1]⟩
  cases i <;> simp only [gain] <;> constructor <;>
    linarith [(hp .x).1, (hp .x).2, (hp .y).1, (hp .y).2,
      (hp .s).1, (hp .s).2, (hp .q).1, (hp .q).2, hu.1, hu.2, hv.1, hv.2]

theorem coordinate_zero {P : ℝ → Shares} (h : Solution game P) (i : Player)
    {a : ℝ} (ha : P a i = 0) (b : ℝ) : P b i = 0 := by
  refine zero_persists (f := fun t => P t i) (fun t => (h.1 t i).1) ?_ ha b
  intro t
  have hd : HasDerivAt (fun s => P s i) (P t i * (1-P t i) * gain (P t) i) t := by
    have he := h.2 t i true
    rw [drift_game] at he
    exact he
  have hn := mul_nonneg (h.1 t i).1 (sub_nonneg.mpr (h.1 t i).2)
  have hu : P t i * (1-P t i) ≤ P t i := by nlinarith [sq_nonneg (P t i)]
  obtain ⟨hl, hr⟩ := gain_bounds (h.1 t) i
  refine ⟨_, hd, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hl hn]
  · linarith [mul_le_mul_of_nonneg_left hr hn]

theorem content_invariant : Invariant game (content sink) := by
  intro P h a b ha
  refine (mem_content_iff (P b)).mpr ⟨h.1 b, ?_⟩
  rcases ((mem_content_iff (P a)).mp ha).2 with hx | hy
  · exact Or.inl (coordinate_zero h .x hx b)
  · exact Or.inr (coordinate_zero h .y hy b)

/-- Interior shares parameterized by their log odds. -/
def sigmoid (a : ℝ) : ℝ := Real.exp a / (1 + Real.exp a)

def mix (a : Shares) : Shares := fun i => sigmoid (a i)

theorem sigmoid_bounds (a : ℝ) : 0 < sigmoid a ∧ sigmoid a < 1 := by
  have he := Real.exp_pos a
  have hp : 0 < 1 + Real.exp a := by linarith
  unfold sigmoid
  exact ⟨div_pos he hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

theorem sigmoid_le_exp (a : ℝ) : sigmoid a ≤ Real.exp a := by
  have hp : 0 < 1 + Real.exp a := by linarith [Real.exp_pos a]
  unfold sigmoid
  apply (div_le_iff₀ hp).mpr
  nlinarith [sq_nonneg (Real.exp a)]

theorem mix_cube (a : Shares) : mix a ∈ cube := by
  intro i
  exact ⟨(sigmoid_bounds (a i)).1.le, (sigmoid_bounds (a i)).2.le⟩

theorem deriv_value {f : ℝ → ℝ} {d e t : ℝ} (h : HasDerivAt f d t)
    (he : d = e) : HasDerivAt f e t := by
  rw [← he]
  exact h

open Filter Topology in
theorem sigmoid_deriv {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun u => sigmoid (f u)) (sigmoid (f t) * (1-sigmoid (f t)) * d) t := by
  have he := exp_chain h
  have hp (u : ℝ) : 0 < 1 + Real.exp (f u) := by linarith [Real.exp_pos (f u)]
  have hc : Tendsto (fun u => Real.exp (f u)) (𝓝[≠] t) (𝓝 (Real.exp (f t))) :=
    he.continuousAt.continuousWithinAt
  have hden : Tendsto (fun u => (1 + Real.exp (f u)) * (1 + Real.exp (f t)))
      (𝓝[≠] t) (𝓝 ((1 + Real.exp (f t)) * (1 + Real.exp (f t)))) :=
    (tendsto_const_nhds.add hc).mul tendsto_const_nhds
  have hlim := he.lim.div hden
    (mul_pos (hp t) (hp t)).ne'
  have hsig : HasDerivAt (fun u => sigmoid (f u))
      (Real.exp (f t) * d / ((1 + Real.exp (f t)) * (1 + Real.exp (f t)))) t := by
    constructor
    have hne : ∀ᶠ u in 𝓝[≠] t, u ≠ t := self_mem_nhdsWithin
    refine hlim.congr' (hne.mono ?_)
    intro u hu
    change realSlope (fun v => Real.exp (f v)) t u /
        ((1 + Real.exp (f u)) * (1 + Real.exp (f t))) =
      realSlope (fun v => sigmoid (f v)) t u
    have h₁ := (hp u).ne'
    have h₂ := (hp t).ne'
    have h₃ := sub_ne_zero.mpr hu
    simp only [realSlope, sigmoid]
    field_simp
    ring
  refine deriv_value hsig ?_
  have hn := (hp t).ne'
  unfold sigmoid
  field_simp
  ring

/-- The unconstrained differential equation in log-odds coordinates. -/
def LogPath (a : ℝ → Shares) : Prop :=
  ∀ t i, HasDerivAt (fun u => a u i) (gain (mix (a t)) i) t

theorem mix_deriv {a : ℝ → Shares} (ha : LogPath a) (t : ℝ) (i : Player) :
    HasDerivAt (fun u => mix (a u) i)
      (mix (a t) i * (1-mix (a t) i) * gain (mix (a t)) i) t :=
  sigmoid_deriv (ha t i)

theorem mix_solves {a : ℝ → Shares} (ha : LogPath a) :
    Solution game (fun t => mix (a t)) := by
  refine ⟨fun t => mix_cube (a t), ?_⟩
  intro t i b
  rw [drift_game]
  cases b
  · simpa only [mass, Bool.false_eq_true, ite_false] using (mix_deriv ha t i).const_sub 1
  · exact mix_deriv ha t i

def z (a : Shares) : ℝ := mix a .s - 1/2

def w (a : Shares) : ℝ := mix a .q - 1/2

def energy (a : Shares) : ℝ := (1/4 - z a * z a) * (1/4 - w a * w a)

theorem oscillator_derivs {a : ℝ → Shares} (ha : LogPath a) (t : ℝ) :
    HasDerivAt (fun u => z (a u)) (2 * (1/4-z (a t)^2) * w (a t)) t ∧
    HasDerivAt (fun u => w (a u)) (-2 * (1/4-w (a t)^2) * z (a t)) t := by
  constructor
  · refine deriv_value ((mix_deriv ha t .s).sub_const (1/2 : ℝ)) ?_
    simp only [gain, z, w]
    ring
  · refine deriv_value ((mix_deriv ha t .q).sub_const (1/2 : ℝ)) ?_
    simp only [gain, z, w]
    ring

theorem energy_deriv {a : ℝ → Shares} (ha : LogPath a) (t : ℝ) :
    HasDerivAt (fun u => energy (a u)) 0 t := by
  obtain ⟨hz, hw⟩ := oscillator_derivs ha t
  refine deriv_value (((hz.mul hz).const_sub (1/4 : ℝ)).mul
    ((hw.mul hw).const_sub (1/4 : ℝ))) ?_
  ring

theorem flat_constant {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 := by
  have hf : Monotone f := rate_nondec (fun u => ⟨0, h u, le_rfl⟩)
  have hg : Monotone (fun u => -f u) := by
    apply rate_nondec
    intro u
    exact ⟨-0, (h u).neg, by norm_num⟩
  rcases le_total t 0 with ht | ht
  · exact le_antisymm (hf ht) (neg_le_neg_iff.mp (hg ht))
  · exact le_antisymm (neg_le_neg_iff.mp (hg ht)) (hf ht)

structure OscBounds (a : Shares) : Prop where
  sync : mix a .r = mix a .s
  radius : 1/16 ≤ z a ^ 2 + w a ^ 2
  crossLo : -(1/16) ≤ z a * w a
  crossHi : z a * w a ≤ 1/16
  qLo : 1/4 ≤ mix a .q
  qHi : mix a .q ≤ 3/4

theorem bounds_of_energy (a : Shares) (hsync : mix a .r = mix a .s)
    (he : energy a = 3/64) : OscBounds a := by
  have hc : (1/4-z a^2) * (1/4-w a^2) = 3/64 := by
    simpa only [energy, sq] using he
  have hz : 0 ≤ 1/4-z a^2 := by
    have hs := mix_cube a .s
    unfold z
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have hw : 0 ≤ 1/4-w a^2 := by
    have hq := mix_cube a .q
    unfold w
    nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]
  have hz2 : z a ^ 2 ≤ 1/16 := by
    nlinarith only [hc, mul_nonneg hz (sq_nonneg (w a))]
  have hw2 : w a ^ 2 ≤ 1/16 := by
    nlinarith only [hc, mul_nonneg hw (sq_nonneg (z a))]
  have hwLo : -(1/4) ≤ w a := by
    linarith only [hw2, sq_nonneg (w a + 1/4)]
  have hwHi : w a ≤ 1/4 := by
    linarith only [hw2, sq_nonneg (w a - 1/4)]
  refine ⟨hsync, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hc, sq_nonneg (z a * w a)]
  · linarith only [hz2, hw2, sq_nonneg (z a + w a)]
  · linarith only [hz2, hw2, sq_nonneg (z a - w a)]
  · unfold w at hwLo
    linarith
  · unfold w at hwHi
    linarith

theorem oscillator_bounds {a : ℝ → Shares} (ha : LogPath a)
    (hs : a 0 .r = a 0 .s) (he : energy (a 0) = 3/64) (t : ℝ) :
    OscBounds (a t) := by
  have hd : ∀ u, HasDerivAt (fun v => a v .r - a v .s) 0 u := by
    intro u
    simpa only [gain, sub_self] using (ha u .r).sub (ha u .s)
  have hsync : a t .r = a t .s := by
    have hh := flat_constant hd t
    change a t .r - a t .s = a 0 .r - a 0 .s at hh
    linarith
  apply bounds_of_energy
  · unfold mix
    rw [hsync]
  · exact (flat_constant (energy_deriv ha) t).trans he

/-- W + R/2 and W - R/2, respectively, in the candidate's notation. -/
def correctedX (a : Shares) : ℝ := a .x + a .q / 2 + z a * w a

def correctedY (a : Shares) : ℝ := a .y - a .q / 2 + z a * w a

theorem corrected_derivs {a : ℝ → Shares} (ha : LogPath a) (t : ℝ)
    (hb : OscBounds (a t)) :
    HasDerivAt (fun u => correctedX (a u))
      ((z (a t)^2+w (a t)^2)/2 - 1/64 - mix (a t) .y) t ∧
    HasDerivAt (fun u => correctedY (a u))
      ((z (a t)^2+w (a t)^2)/2 - 1/64 - mix (a t) .x) t := by
  obtain ⟨hz, hw⟩ := oscillator_derivs ha t
  have hp : HasDerivAt (fun u => z (a u) * w (a u))
      ((w (a t)^2-z (a t)^2)/2) t := by
    refine deriv_value (hz.mul hw) ?_
    ring
  have hq : HasDerivAt (fun u => a u .q / 2) (gain (mix (a t)) .q / 2) t := by
    simp only [div_eq_mul_inv]
    exact (ha t .q).mul_const _
  constructor
  · refine deriv_value (((ha t .x).add hq).add hp) ?_
    simp only [gain, hb.sync, z, w]
    ring
  · refine deriv_value (((ha t .y).sub hq).add hp) ?_
    simp only [gain, hb.sync, z, w]
    ring

def level : ℝ := -Real.log 160

def seed : Shares
  | .x => level
  | .y => level
  | .s => Real.log 3
  | .q => 0
  | .r => Real.log 3

theorem exp_level : Real.exp level = 1/160 := by
  unfold level
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 160), one_div]

theorem seed_bounds {a : ℝ → Shares} (ha : LogPath a) (h₀ : a 0 = seed)
    (t : ℝ) : OscBounds (a t) := by
  apply oscillator_bounds ha
  · simp only [h₀, seed]
  · rw [h₀]
    norm_num [energy, z, w, mix, sigmoid, seed,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]

theorem half_exp_bounds (b : ℝ) (hlo : 1/4 ≤ sigmoid b) (hhi : sigmoid b ≤ 3/4) :
    Real.exp (b/2) ≤ 2 ∧ Real.exp (-(b/2)) ≤ 2 := by
  have hp : 0 < 1 + Real.exp b := by linarith [Real.exp_pos b]
  unfold sigmoid at hlo hhi
  have h₁ := (le_div_iff₀ hp).mp hlo
  have h₂ := (div_le_iff₀ hp).mp hhi
  have he : Real.exp b ≤ 3 := by linarith
  have hn : Real.exp (-b) ≤ 3 := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos b)).mpr
    linarith
  have aux (v : ℝ) (h : Real.exp (v+v) ≤ 3) : Real.exp v ≤ 2 := by
    rw [Real.exp_add] at h
    nlinarith [sq_nonneg (Real.exp v - 2)]
  constructor
  · apply aux
    rw [show b/2+b/2 = b by ring]
    exact he
  · apply aux
    rw [show -(b/2) + -(b/2) = -b by ring]
    exact hn

theorem small_sigmoid {u d : ℝ} (hd : Real.exp d ≤ 2)
    (hu : u ≤ level + 1/8 + d) : sigmoid u ≤ 1/70 := by
  have he : Real.exp (1/8) ≤ 8/7 := by
    have h := Real.add_one_le_exp (-(1/8))
    rw [Real.exp_neg, ← one_div] at h
    have hm := (le_div_iff₀ (Real.exp_pos (1/8))).mp h
    linarith
  calc
    sigmoid u ≤ Real.exp u := sigmoid_le_exp u
    _ ≤ Real.exp (level + 1/8 + d) := Real.exp_le_exp.mpr hu
    _ = 1/160 * Real.exp (1/8) * Real.exp d := by
      rw [Real.exp_add, Real.exp_add, exp_level]
    _ ≤ 1/160 * (8/7) * 2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hd
        (Real.exp_pos d).le (by norm_num)
    _ = 1/70 := by norm_num

theorem small_shares {a : Shares} (hb : OscBounds a)
    (hx : correctedX a ≤ level + 1/16) (hy : correctedY a ≤ level + 1/16) :
    mix a .x ≤ 1/70 ∧ mix a .y ≤ 1/70 := by
  obtain ⟨hp, hn⟩ := half_exp_bounds (a .q) hb.qLo hb.qHi
  unfold correctedX at hx
  unfold correctedY at hy
  constructor
  · apply small_sigmoid hn
    linarith [hb.crossLo]
  · apply small_sigmoid hp
    linarith [hb.crossLo]

/-- A two-function backward barrier. The last time outside the open box
would contradict the derivative estimates on the remaining interval. -/
theorem backward_box (f g : ℝ → ℝ) (b : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : f 0 < b) (hg₀ : g 0 < b)
    (hd : ∀ t, f t ≤ b → g t ≤ b → Rate f (1/1024) t ∧ Rate g (1/1024) t) :
    ∀ t ≤ (0 : ℝ), f t ≤ f 0 + 1/1024*t ∧ g t ≤ g 0 + 1/1024*t := by
  have step (a : ℝ) (ha : a ≤ 0)
      (hw : ∀ u ∈ Set.Ioo a 0, f u ≤ b ∧ g u ≤ b) :
      f a ≤ f 0 + 1/1024*a ∧ g a ≤ g 0 + 1/1024*a := by
    have hh (u : ℝ) (hu : u ∈ Set.Ioo a 0) := hd u (hw u hu).1 (hw u hu).2
    have hx := secant_lower hf ha (fun u hu => (hh u hu).1)
    have hy := secant_lower hg ha (fun u hu => (hh u hu).2)
    constructor <;> linarith
  have good (a : ℝ) (ha : a ≤ 0) : f a ≤ b ∧ g a ≤ b := by
    by_contra hn
    have hbad : b ≤ f a ∨ b ≤ g a := by
      by_cases h : f a ≤ b
      · exact Or.inr (lt_of_not_ge (fun h' => hn ⟨h, h'⟩)).le
      · exact Or.inl (lt_of_not_ge h).le
    let D := Set.Icc a 0 ∩ {u : ℝ | b ≤ f u ∨ b ≤ g u}
    have hclosed : IsClosed {u : ℝ | b ≤ f u ∨ b ≤ g u} :=
      (isClosed_le continuous_const hf).union (isClosed_le continuous_const hg)
    have hcomp : IsCompact D := isCompact_Icc.inter_right hclosed
    have hne : D.Nonempty := ⟨a, ⟨le_rfl, ha⟩, hbad⟩
    obtain ⟨s, hs, hmax⟩ := hcomp.exists_isMaxOn hne continuous_id.continuousOn
    have hs₀ : s ≤ 0 := hs.1.2
    have hw (u : ℝ) (hu : u ∈ Set.Ioo s 0) : f u ≤ b ∧ g u ≤ b := by
      have hu' : u ∈ Set.Icc a 0 := ⟨hs.1.1.trans hu.1.le, hu.2.le⟩
      have hno (h : b ≤ f u ∨ b ≤ g u) : False :=
        (not_le_of_gt hu.1) (hmax (show u ∈ D from ⟨hu', h⟩))
      exact ⟨le_of_not_gt (fun h => hno (Or.inl h.le)),
        le_of_not_gt (fun h => hno (Or.inr h.le))⟩
    obtain ⟨hfx, hgy⟩ := step s hs₀ hw
    rcases hs.2 with h | h
    · linarith
    · linarith
  intro t ht
  exact step t ht (fun u hu => good u hu.2.le)

theorem backward_growth {a : ℝ → Shares} (ha : LogPath a) (h₀ : a 0 = seed)
    (t : ℝ) (ht : t ≤ 0) :
    correctedX (a t) ≤ level + 1/1024*t ∧
    correctedY (a t) ≤ level + 1/1024*t := by
  let f := fun u => correctedX (a u)
  let g := fun u => correctedY (a u)
  have hb (u : ℝ) := seed_bounds ha h₀ u
  have dd (u : ℝ) := corrected_derivs ha u (hb u)
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun u => (dd u).1.continuousAt
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun u => (dd u).2.continuousAt
  have hf₀ : f 0 = level := by
    norm_num [f, h₀, correctedX, seed, w, mix, sigmoid]
  have hg₀ : g 0 = level := by
    norm_num [g, h₀, correctedY, seed, w, mix, sigmoid]
  have hd (u : ℝ) (hx : f u ≤ level + 1/16) (hy : g u ≤ level + 1/16) :
      Rate f (1/1024) u ∧ Rate g (1/1024) u := by
    obtain ⟨hsx, hsy⟩ := small_shares (hb u) hx hy
    obtain ⟨dx, dy⟩ := dd u
    refine ⟨⟨_, dx, ?_⟩, ⟨_, dy, ?_⟩⟩
    · linarith [(hb u).radius]
    · linarith [(hb u).radius]
  have h := backward_box f g (level + 1/16) hf hg (by linarith) (by linarith) hd t ht
  rw [hf₀, hg₀] at h
  exact h

/-- Arbitrarily early points on the specified orbit have arbitrarily small
first share. No assertion about existence of that orbit is made here. -/
theorem early_small {a : ℝ → Shares} (ha : LogPath a) (h₀ : a 0 = seed)
    (δ : ℝ) (hδ : 0 < δ) (T : ℝ) :
    ∃ t : ℝ, T ≤ -t ∧ mix (a t) .x < δ := by
  let L := 1024 * (Real.log δ - level - Real.log 2 - 1)
  let t := min 0 (min (-T) L)
  have ht : t ≤ 0 := min_le_left _ _
  have hm : t ≤ min (-T) L := min_le_right _ _
  have htT : t ≤ -T := hm.trans (min_le_left _ _)
  have htL : t ≤ L := hm.trans (min_le_right _ _)
  have hb := seed_bounds ha h₀ t
  have hq := (half_exp_bounds (a t .q) hb.qLo hb.qHi).2
  have hlog : -(a t .q / 2) ≤ Real.log 2 := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact hq
  have hx := (backward_growth ha h₀ t ht).1
  unfold correctedX at hx
  unfold L at htL
  have ha' : a t .x < Real.log δ := by linarith [hb.crossLo]
  refine ⟨t, by linarith, ?_⟩
  apply lt_of_le_of_lt (sigmoid_le_exp (a t .x))
  have he := Real.exp_lt_exp.mpr ha'
  rw [Real.exp_log hδ] at he
  exact he

theorem late_escape {a : ℝ → Shares} (ha : LogPath a) (h₀ : a 0 = seed)
    (U : Set Shares) (hU : IsOpen U) (hc : content sink ⊆ U) (T : ℝ) :
    ∃ P, Solution game P ∧ P 0 ∈ U ∧
      ∃ t : ℝ, T ≤ t ∧ ¬ CloseTo (content sink) (P t) (1/161) := by
  obtain ⟨δ, hδ, hstrip⟩ := neighborhood_strip U hU hc
  obtain ⟨s, hs, hx⟩ := early_small ha h₀ δ hδ T
  let P : ℝ → Shares := fun t => mix (a (t+s))
  have hP : Solution game P := (mix_solves ha).shift s
  refine ⟨P, hP, ?_, -s, hs, ?_⟩
  · apply hstrip (P 0) (hP.1 0)
    simpa [P] using hx
  · intro hclose
    have he : P (-s) = mix seed := by simp [P, h₀]
    rw [he] at hclose
    have hlt := (close_content_iff (mix_cube seed) (1/161)).mp hclose
    norm_num [mix, seed, sigmoid, exp_level] at hlt

theorem excludes_uniform {a : ℝ → Shares} (ha : LogPath a) (h₀ : a 0 = seed) :
    ¬ UniformlyAttracts game (content sink) := by
  rintro ⟨U, hU, hc, hu⟩
  obtain ⟨T, _, hT⟩ := hu (1/161) (by norm_num)
  obtain ⟨P, hP, hp, t, ht, hout⟩ := late_escape ha h₀ U hU hc T
  exact hout (hT P hP hp t ht)

end
end FE212































namespace FE212
noncomputable section

/-- Uniform bounds used to construct complete trajectories in unconstrained coordinates. -/
structure ControlledField (F : Shares → Shares) : Prop where
  bound : ∀ p i, |F p i| ≤ 2
  lip : ∀ p q : Shares, ∀ d : ℝ, (∀ i, |q i - p i| ≤ d) →
    ∀ i, |F q i - F p i| ≤ 4*d

/-- The first-order expansion has a quadratic error, even across several Euler steps. -/
structure Chord (F : Shares → Shares) (s t : ℝ) (p q : Shares) : Prop where
  speed : ∀ i, |q i - p i| ≤ 2*|t-s|
  error : ∀ i, |q i - p i - (t-s)*F p i| ≤ 8*|t-s|^2

theorem Chord.refl (F : Shares → Shares) (s : ℝ) (p : Shares) :
    Chord F s s p p := by
  constructor <;> intro i <;> simp

theorem Chord.join {F : Shares → Shares} {s t u : ℝ} {p q r : Shares}
    (h₁ : Chord F s t p q) (h₂ : Chord F t u q r) (hF : ControlledField F)
    (ho : (s ≤ t ∧ t ≤ u) ∨ (u ≤ t ∧ t ≤ s)) : Chord F s u p r := by
  have hlen : |u-s| = |t-s| + |u-t| := by
    rcases ho with ⟨hst, htu⟩ | ⟨hut, hts⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (hst.trans htu)),
        abs_of_nonneg (sub_nonneg.mpr hst), abs_of_nonneg (sub_nonneg.mpr htu)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (hut.trans hts)),
        abs_of_nonpos (sub_nonpos.mpr hts), abs_of_nonpos (sub_nonpos.mpr hut)]
      ring
  constructor
  · intro i
    rw [show r i - p i = (q i - p i) + (r i - q i) by ring, hlen, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (h₁.speed i) (h₂.speed i))
  · intro i
    have hm : |(u-t)*(F q i - F p i)| ≤ |u-t| * (4*(2*|t-s|)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hF.lip p q _ h₁.speed i) (abs_nonneg _)
    rw [show r i - p i - (u-s)*F p i =
      (q i - p i - (t-s)*F p i) + (r i - q i - (u-t)*F q i) +
        (u-t)*(F q i - F p i) by ring]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans
      (add_le_add (h₁.error i) (h₂.error i))) hm).trans ?_
    rw [hlen]
    linarith only [mul_nonneg (abs_nonneg (t-s)) (abs_nonneg (u-t))]

theorem euler_chords {F : Shares → Shares} (hF : ControlledField F)
    (s t : ℝ) (p : Shares) :
    ∃ q : Shares, Chord F s t p q ∧ Chord F t s q p := by
  let q : Shares := fun i => p i + (t-s)*F p i
  have hv (i : Player) : |q i - p i| ≤ 2*|t-s| := by
    rw [show q i - p i = (t-s)*F p i by dsimp only [q]; ring, abs_mul,
      mul_comm (2 : ℝ) |t-s|]
    exact mul_le_mul_of_nonneg_left (hF.bound p i) (abs_nonneg _)
  refine ⟨q, ⟨hv, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i
    rw [show q i - p i - (t-s)*F p i = 0 by dsimp only [q]; ring, abs_zero]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  · intro i
    rw [abs_sub_comm (p i) (q i), abs_sub_comm s t]
    exact hv i
  · intro i
    rw [show p i - q i - (s-t)*F q i = (t-s)*(F q i - F p i) by
      dsimp only [q]
      ring, abs_mul, abs_sub_comm s t]
    refine (mul_le_mul_of_nonneg_left (hF.lip p q _ hv i) (abs_nonneg (t-s))).trans ?_
    exact le_of_eq (by ring)

/-- A finite collection of requested time points can be interpolated by taking
Euler steps outward from time zero. The estimates hold for all ordered pairs. -/
theorem finite_chords {F : Shares → Shares} (hF : ControlledField F) (b : Shares)
    (s : Finset ℝ) (hs : 0 ∈ s) :
    ∃ a : ℝ → Shares, a 0 = b ∧ ∀ v ∈ s, ∀ w ∈ s, Chord F v w (a v) (a w) := by
  classical
  revert hs
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    obtain ⟨t, ht, hfar⟩ := Finset.exists_max_image s (fun v : ℝ => |v|) ⟨0, hs⟩
    by_cases ht₀ : t = 0
    · subst t
      have hz (v : ℝ) (hv : v ∈ s) : v = 0 := by
        have hh : |v| ≤ |(0 : ℝ)| := hfar v hv
        rw [abs_zero] at hh
        exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
      refine ⟨fun _ => b, rfl, ?_⟩
      intro v hv w hw
      rw [hz v hv, hz w hw]
      exact Chord.refl F 0 b
    have hzero : (0 : ℝ) ∈ s.erase t := Finset.mem_erase.mpr ⟨Ne.symm ht₀, hs⟩
    obtain ⟨a, ha, hpairs⟩ := ih (s.erase t) (Finset.erase_ssubset ht) hzero
    obtain ⟨u, hu, hnear⟩ := Finset.exists_min_image (s.erase t)
      (fun v : ℝ => |v-t|) ⟨0, hzero⟩
    have hbetween (v : ℝ) (hv : v ∈ s.erase t) :
        (v ≤ u ∧ u ≤ t) ∨ (t ≤ u ∧ u ≤ v) := by
      have h₁ : |u| ≤ |t| := hfar u (Finset.mem_erase.mp hu).2
      have h₂ : |v| ≤ |t| := hfar v (Finset.mem_erase.mp hv).2
      have h₃ : |u-t| ≤ |v-t| := hnear v hv
      rcases le_total 0 t with hpos | hneg
      · rw [abs_of_nonneg hpos] at h₁ h₂
        have hut := (abs_le.mp h₁).2
        have hvt := (abs_le.mp h₂).2
        rw [abs_of_nonpos (sub_nonpos.mpr hut), abs_of_nonpos (sub_nonpos.mpr hvt)] at h₃
        exact Or.inl ⟨by linarith, hut⟩
      · rw [abs_of_nonpos hneg] at h₁ h₂
        have htu : t ≤ u := by linarith only [(abs_le.mp h₁).1]
        have htv : t ≤ v := by linarith only [(abs_le.mp h₂).1]
        rw [abs_of_nonneg (sub_nonneg.mpr htu), abs_of_nonneg (sub_nonneg.mpr htv)] at h₃
        exact Or.inr ⟨htu, by linarith⟩
    obtain ⟨q, hforward, hreverse⟩ := euler_chords hF u t (a u)
    let c : ℝ → Shares := Function.update a t q
    have hct : c t = q := by simp [c]
    have hca (v : ℝ) (hv : v ∈ s.erase t) : c v = a v := by
      have hvt := (Finset.mem_erase.mp hv).1
      simp [c, hvt]
    refine ⟨c, (hca 0 hzero).trans ha, ?_⟩
    intro v hv w hw
    by_cases hvt : v = t
    · subst v
      by_cases hwt : w = t
      · subst w
        exact Chord.refl F t (c t)
      · have hw' : w ∈ s.erase t := Finset.mem_erase.mpr ⟨hwt, hw⟩
        rw [hct, hca w hw']
        exact hreverse.join (hpairs u hu w hw') hF (or_comm.mp (hbetween w hw'))
    · have hv' : v ∈ s.erase t := Finset.mem_erase.mpr ⟨hvt, hv⟩
      by_cases hwt : w = t
      · subst w
        rw [hca v hv', hct]
        exact (hpairs v hv' u hu).join hforward hF (hbetween v hv')
      · have hw' : w ∈ s.erase t := Finset.mem_erase.mpr ⟨hwt, hw⟩
        rw [hca v hv', hca w hw']
        exact hpairs v hv' w hw'

open Filter Topology in
/-- A trajectory satisfying every quadratic estimate solves the differential equation. -/
theorem deriv_of_chords {F : Shares → Shares} {a : ℝ → Shares}
    (h : ∀ s t, Chord F s t (a s) (a t)) (s : ℝ) (i : Player) :
    HasDerivAt (fun t => a t i) (F (a s) i) s := by
  let d := F (a s) i
  let g := fun t => a t i
  have hlim : Tendsto (fun t : ℝ => 8*|t-s|) (𝓝[≠] s) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[≠] s) (𝓝 s) :=
      continuous_id.continuousWithinAt
    have hc : Tendsto (fun _ : ℝ => s) (𝓝[≠] s) (𝓝 s) := tendsto_const_nhds
    have he : Tendsto (fun _ : ℝ => (8 : ℝ)) (𝓝[≠] s) (𝓝 8) := tendsto_const_nhds
    simpa only [sub_self, abs_zero, mul_zero] using he.mul (hid.sub hc).abs
  have hc : Tendsto (fun _ : ℝ => d) (𝓝[≠] s) (𝓝 d) := tendsto_const_nhds
  have hlo := hc.sub hlim
  have hhi := hc.add hlim
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  have hb : ∀ᶠ t in 𝓝[≠] s, d - 8*|t-s| ≤ realSlope g s t ∧
      realSlope g s t ≤ d + 8*|t-s| := by
    have hne : ∀ᶠ t in 𝓝[≠] s, t ≠ s := self_mem_nhdsWithin
    refine hne.mono ?_
    intro t ht
    have hn := sub_ne_zero.mpr ht
    have herr : |realSlope g s t - d| ≤ 8*|t-s| := by
      have heq : realSlope g s t - d =
          (a t i - a s i - (t-s)*F (a s) i)/(t-s) := by
        change (a t i - a s i)/(t-s) - F (a s) i = _
        apply (eq_div_iff hn).mpr
        rw [sub_mul, div_mul_cancel₀ _ hn]
        ring
      rw [heq, abs_div]
      apply (div_le_iff₀ (abs_pos.mpr hn)).mpr
      exact ((h s t).error i).trans (le_of_eq (by ring))
    obtain ⟨hl, hu⟩ := abs_le.mp herr
    constructor <;> linarith
  constructor
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hb.mono fun _ ht => ht.1) (hb.mono fun _ ht => ht.2)

/-- The constraint at a fixed pair of times is closed in the product topology. -/
theorem closed_chord_request {F : Shares → Shares}
    (hc : ∀ i, Continuous (fun p => F p i)) (b : Shares) (s t : ℝ) :
    IsClosed {a : ℝ → Shares | a 0 = b ∧ Chord F s t (a s) (a t)} := by
  let A (i : Player) := {a : ℝ → Shares | |a t i - a s i| ≤ 2*|t-s|}
  let B (i : Player) := {a : ℝ → Shares |
    |a t i - a s i - (t-s)*F (a s) i| ≤ 8*|t-s|^2}
  have he : {a : ℝ → Shares | a 0 = b ∧ Chord F s t (a s) (a t)} =
      {a : ℝ → Shares | a 0 = b} ∩ ((⋂ i, A i) ∩ ⋂ i, B i) := by
    apply Set.ext
    intro a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, A, B]
    exact ⟨fun h => ⟨h.1, h.2.speed, h.2.error⟩,
      fun h => ⟨h.1, ⟨h.2.1, h.2.2⟩⟩⟩
  have ev (v : ℝ) (i : Player) : Continuous (fun a : ℝ → Shares => a v i) :=
    (continuous_apply i).comp (continuous_apply v)
  have hA (i : Player) : IsClosed (A i) :=
    isClosed_le ((ev t i).sub (ev s i)).abs continuous_const
  have hB (i : Player) : IsClosed (B i) := by
    have hd : Continuous (fun a : ℝ → Shares => (t-s)*F (a s) i) :=
      continuous_const.mul ((hc i).comp (continuous_apply s))
    exact isClosed_le (((ev t i).sub (ev s i)).sub hd).abs continuous_const
  rw [he]
  exact (isClosed_eq (continuous_apply 0) continuous_const).inter
    ((isClosed_iInter hA).inter (isClosed_iInter hB))

/-- Compactness of the product of bounded coordinate intervals realizes every
pairwise estimate simultaneously, on the entire real time axis. -/
theorem global_chords {F : Shares → Shares} (hF : ControlledField F)
    (hc : ∀ i, Continuous (fun p => F p i)) (b : Shares) :
    ∃ a : ℝ → Shares, a 0 = b ∧ ∀ s t, Chord F s t (a s) (a t) := by
  classical
  let K : Set (ℝ → Shares) := Set.Icc (fun t i => b i - 2*|t|)
    (fun t i => b i + 2*|t|)
  have hk : IsCompact K := isCompact_Icc
  let C (st : ℝ × ℝ) := {a : ℝ → Shares |
    a 0 = b ∧ Chord F st.1 st.2 (a st.1) (a st.2)}
  have hclosed (st : ℝ × ℝ) : IsClosed (C st) := closed_chord_request hc b st.1 st.2
  by_contra hn
  have hcover : K ⊆ ⋃ st : ℝ × ℝ, (C st)ᶜ := by
    intro a _
    by_contra hout
    have hall (st : ℝ × ℝ) : a ∈ C st := by
      by_contra hmiss
      exact hout (Set.mem_iUnion.mpr ⟨st, hmiss⟩)
    exact hn ⟨a, (hall (0,0)).1, fun s t => (hall (s,t)).2⟩
  obtain ⟨u, hu⟩ := hk.elim_finite_subcover (fun st => (C st)ᶜ)
    (fun st => (hclosed st).isOpen_compl) hcover
  let r : Finset ℝ := insert 0 ((u.image Prod.fst) ∪ (u.image Prod.snd))
  have hzero : (0 : ℝ) ∈ r := Finset.mem_insert_self _ _
  obtain ⟨a, ha₀, ha⟩ := finite_chords hF b r hzero
  let p : ℝ → Shares := fun t => if t ∈ r then a t else b
  have hp (t : ℝ) (ht : t ∈ r) : p t = a t := by simp [p, ht]
  have hb (t : ℝ) (i : Player) : |p t i - b i| ≤ 2*|t| := by
    by_cases ht : t ∈ r
    · rw [hp t ht]
      have hv := (ha 0 hzero t ht).speed i
      simpa only [ha₀, sub_zero] using hv
    · have he : p t = b := by simp [p, ht]
      rw [he, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (abs_nonneg _)
  have hpK : p ∈ K := by
    constructor
    · intro t i
      change b i - 2*|t| ≤ p t i
      linarith only [(abs_le.mp (hb t i)).1]
    · intro t i
      change p t i ≤ b i + 2*|t|
      linarith only [(abs_le.mp (hb t i)).2]
  obtain ⟨st, hst⟩ := Set.mem_iUnion.mp (hu hpK)
  obtain ⟨hst', hbad⟩ := Set.mem_iUnion.mp hst
  have hs : st.1 ∈ r := Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
    (Or.inl (Finset.mem_image.mpr ⟨st, hst', rfl⟩))))
  have ht : st.2 ∈ r := Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
    (Or.inr (Finset.mem_image.mpr ⟨st, hst', rfl⟩))))
  have hgood : p ∈ C st := by
    change p 0 = b ∧ Chord F st.1 st.2 (p st.1) (p st.2)
    rw [hp 0 hzero, hp st.1 hs, hp st.2 ht]
    exact ⟨ha₀, ha st.1 hs st.2 ht⟩
  exact hbad hgood

theorem controlled_global_solution {F : Shares → Shares} (hF : ControlledField F)
    (hc : ∀ i, Continuous (fun p => F p i)) (b : Shares) :
    ∃ a : ℝ → Shares, a 0 = b ∧ ∀ t i, HasDerivAt (fun v => a v i) (F (a t) i) t := by
  obtain ⟨a, ha, hh⟩ := global_chords hF hc b
  exact ⟨a, ha, deriv_of_chords hh⟩

end
end FE212


namespace FE212
noncomputable section

theorem sigmoid_slope (t : ℝ) :
    HasDerivAt sigmoid (sigmoid t * (1-sigmoid t) * 1) t :=
  sigmoid_deriv (hasDerivAt_id' t)

theorem continuous_sigmoid : Continuous sigmoid :=
  continuous_iff_continuousAt.mpr fun t => (sigmoid_slope t).continuousAt

theorem sigmoid_mono : Monotone sigmoid := by
  apply rate_nondec
  intro t
  refine ⟨_, sigmoid_slope t, ?_⟩
  rw [mul_one]
  exact mul_nonneg (sigmoid_bounds t).1.le (sub_nonneg.mpr (sigmoid_bounds t).2.le)

theorem sigmoid_lip (a b : ℝ) : |sigmoid b - sigmoid a| ≤ |b-a| := by
  have hm : Monotone (fun u => u - sigmoid u) := by
    apply rate_nondec
    intro t
    refine ⟨_, (hasDerivAt_id' t).sub (sigmoid_slope t), ?_⟩
    linarith only [sq_nonneg (sigmoid t - 1/2)]
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (sigmoid_mono h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    have hh : a - sigmoid a ≤ b - sigmoid b := hm h
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (sigmoid_mono h)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    have hh : b - sigmoid b ≤ a - sigmoid a := hm h
    linarith

theorem unit_complement {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) :
    0 ≤ 1-a ∧ 1-a ≤ 1 := ⟨sub_nonneg.mpr ha.2, by linarith [ha.1]⟩

theorem complement_change {a b d : ℝ} (h : |a-b| ≤ d) :
    |(1-a)-(1-b)| ≤ d := by
  rw [show (1-a)-(1-b) = b-a by ring, abs_sub_comm]
  exact h

theorem product_change {a b c d r s : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1)
    (hac : |a-c| ≤ r) (hbd : |b-d| ≤ s) : |a*b-c*d| ≤ r+s := by
  rw [show a*b-c*d = (a-c)*d + a*(b-d) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hd.1]
    have h := mul_le_mul_of_nonneg_left hd.2 (abs_nonneg (a-c))
    rw [mul_one] at h
    exact h.trans hac
  · rw [abs_mul, abs_of_nonneg ha.1]
    have h := mul_le_mul_of_nonneg_right ha.2 (abs_nonneg (b-d))
    rw [one_mul] at h
    exact h.trans hbd

theorem gain_change {p q : Shares} (hp : p ∈ cube) (hq : q ∈ cube)
    (d : ℝ) (h : ∀ i, |q i - p i| ≤ d) (i : Player) :
    |gain q i - gain p i| ≤ 4*d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans (h .x)
  have hu := abs_le.mp (product_change (hq .s) (hp .r) (h .s) (h .r))
  have hv := abs_le.mp (product_change (unit_complement (hq .s))
    (unit_complement (hp .r)) (complement_change (h .s)) (complement_change (h .r)))
  have hx := abs_le.mp (h .x)
  have hy := abs_le.mp (h .y)
  have hs := abs_le.mp (h .s)
  have hq' := abs_le.mp (h .q)
  cases i <;> simp only [gain] <;> apply abs_le.mpr <;> constructor <;>
    linarith only [hd, hu.1, hu.2, hv.1, hv.2, hx.1, hx.2, hy.1, hy.2,
      hs.1, hs.2, hq'.1, hq'.2]

theorem gain_continuous {M : Shares → Shares}
    (hc : ∀ i, Continuous (fun v => M v i)) (i : Player) :
    Continuous (fun v => gain (M v) i) := by
  cases i <;> simp only [gain]
  · exact (((hc .s).mul (hc .r)).sub continuous_const).sub (hc .y)
  · exact (((continuous_const.sub (hc .s)).mul
      (continuous_const.sub (hc .r))).sub continuous_const).sub (hc .x)
  · exact (continuous_const.mul (hc .q)).sub continuous_const
  · exact continuous_const.sub (continuous_const.mul (hc .s))
  · exact (continuous_const.mul (hc .q)).sub continuous_const

/-- A coordinate map into the cube with coordinatewise Lipschitz constant one
turns the payoff differences into a globally controlled field. -/
theorem chart_path (M : Shares → Shares) (hm : ∀ v, M v ∈ cube)
    (hc : ∀ i, Continuous (fun v => M v i))
    (hl : ∀ p q i, |M q i - M p i| ≤ |q i - p i|) (b : Shares) :
    ∃ a : ℝ → Shares, a 0 = b ∧
      ∀ t i, HasDerivAt (fun u => a u i) (gain (M (a t)) i) t := by
  have hF : ControlledField (fun p => gain (M p)) := by
    constructor
    · intro p i
      exact abs_le.mpr (gain_bounds (hm p) i)
    · intro p q d h i
      exact gain_change (hm p) (hm q) d (fun j => (hl p q j).trans (h j)) i
  exact controlled_global_solution hF (gain_continuous hc) b

theorem complete_log_path (b : Shares) : ∃ a : ℝ → Shares, a 0 = b ∧ LogPath a := by
  exact chart_path mix mix_cube (fun i => continuous_sigmoid.comp (continuous_apply i))
    (fun p q i => sigmoid_lip (p i) (q i)) b

/-- The seed trajectory exists for all real times, so the escape argument
requires no additional ODE hypothesis. -/
theorem uniform_failure : ¬ UniformlyAttracts game (content sink) := by
  obtain ⟨a, h₀, ha⟩ := complete_log_path seed
  exact excludes_uniform ha h₀

theorem exact_content_not_attractor : ¬ Attractor game (content sink) :=
  fun h => uniform_failure h.2

/-- The chosen finite game already refutes the uniform-attraction implication. -/
theorem uniform_counterexample :
    IsSink game sink ∧ Invariant game (content sink) ∧
    ¬ Attractor game (content sink) ∧ ¬ ∃ p, LocalSource game sink p := by
  refine ⟨sink_is_sink, content_invariant, exact_content_not_attractor, ?_⟩
  rintro ⟨p, hp⟩
  exact no_local_source p hp

/-- At pure coordinates the chart is constant. The auxiliary real coordinate
therefore has no effect on that player's probabilities. -/
def supportChart (p v : Shares) : Shares := fun i =>
  if p i = 0 ∨ p i = 1 then p i else sigmoid (v i)

def chartStart (p : Shares) : Shares := fun i => Real.log (p i / (1-p i))

theorem supportChart_start {p : Shares} (hp : p ∈ cube) :
    supportChart p (chartStart p) = p := by
  funext i
  by_cases hi : p i = 0 ∨ p i = 1
  · simp only [supportChart, ite_eq_left hi]
  · have h₀ : 0 < p i := lt_of_le_of_ne (hp i).1
      (fun h => hi (Or.inl h.symm))
    have h₁ : p i < 1 := lt_of_le_of_ne (hp i).2 (fun h => hi (Or.inr h))
    have hu := sub_pos.mpr h₁
    have hr := div_pos h₀ hu
    simp only [supportChart, ite_eq_right hi, chartStart, sigmoid, Real.exp_log hr]
    apply (div_eq_iff (show 1 + p i / (1-p i) ≠ 0 by linarith)).mpr
    linarith only [div_mul_cancel₀ (p i) hu.ne']

theorem supportChart_cube {p : Shares} (hp : p ∈ cube) (v : Shares) :
    supportChart p v ∈ cube := by
  intro i
  by_cases hi : p i = 0 ∨ p i = 1
  · simpa only [supportChart, ite_eq_left hi] using hp i
  · simp only [supportChart, ite_eq_right hi]
    exact ⟨(sigmoid_bounds (v i)).1.le, (sigmoid_bounds (v i)).2.le⟩

theorem supportChart_continuous (p : Shares) (i : Player) :
    Continuous (fun v => supportChart p v i) := by
  by_cases hi : p i = 0 ∨ p i = 1
  · simp only [supportChart, ite_eq_left hi]
    exact continuous_const
  · simp only [supportChart, ite_eq_right hi]
    exact continuous_sigmoid.comp (continuous_apply i)

theorem supportChart_lip (p v u : Shares) (i : Player) :
    |supportChart p u i - supportChart p v i| ≤ |u i - v i| := by
  by_cases hi : p i = 0 ∨ p i = 1
  · simp only [supportChart, ite_eq_left hi, sub_self, abs_zero]
    exact abs_nonneg _
  · simp only [supportChart, ite_eq_right hi]
    exact sigmoid_lip (v i) (u i)

def velocity (p : Shares) : Shares := fun i => p i * (1-p i) * gain p i

theorem solution_coordinate {P : ℝ → Shares} (hP : Solution game P)
    (t : ℝ) (i : Player) :
    HasDerivAt (fun u => P u i) (velocity (P t) i) t := by
  have hd := hP.2 t i true
  rw [drift_game] at hd
  exact hd

theorem solution_of_coordinates {P : ℝ → Shares} (hp : ∀ t, P t ∈ cube)
    (hd : ∀ t i, HasDerivAt (fun u => P u i) (velocity (P t) i) t) :
    Solution game P := by
  refine ⟨hp, ?_⟩
  intro t i a
  rw [drift_game]
  cases a
  · simpa only [mass, Bool.false_eq_true, ite_false, velocity] using (hd t i).const_sub 1
  · exact hd t i

/-- Existence on the whole cube, including every boundary support pattern. -/
theorem replicator_exists (p : Shares) (hp : p ∈ cube) :
    ∃ P : ℝ → Shares, P 0 = p ∧ Solution game P := by
  obtain ⟨a, ha, hd⟩ := chart_path (supportChart p) (supportChart_cube hp)
    (supportChart_continuous p) (supportChart_lip p) (chartStart p)
  let P : ℝ → Shares := fun t => supportChart p (a t)
  refine ⟨P, ?_, solution_of_coordinates (fun t => supportChart_cube hp (a t)) ?_⟩
  · change supportChart p (a 0) = p
    rw [ha, supportChart_start hp]
  · intro t i
    by_cases hi : p i = 0 ∨ p i = 1
    · have hz : p i * (1-p i) = 0 := by
        rcases hi with h | h <;> simp [h]
      simpa only [P, velocity, supportChart, ite_eq_left hi, hz, zero_mul] using
        scalar_const_deriv (p i) t
    · simpa only [P, velocity, supportChart, ite_eq_right hi] using
        sigmoid_deriv (hd t i)

theorem velocity_change {p q : Shares} (hp : p ∈ cube) (hq : q ∈ cube)
    (d : ℝ) (h : ∀ i, |q i - p i| ≤ d) (i : Player) :
    |velocity q i - velocity p i| ≤ 8*d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans (h i)
  have hm := product_change (hq i) (unit_complement (hp i)) (h i)
    (complement_change (h i))
  have hu : |p i * (1-p i)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2))]
    linarith only [sq_nonneg (p i - 1/2)]
  have hx := mul_le_mul hm (abs_le.mpr (gain_bounds hq i))
    (abs_nonneg _) (add_nonneg hd hd)
  have hy := mul_le_mul hu (gain_change hp hq d h i) (abs_nonneg _) zero_le_one
  rw [show velocity q i - velocity p i =
      (q i * (1-q i) - p i * (1-p i)) * gain q i +
      p i * (1-p i) * (gain q i - gain p i) by unfold velocity; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add hx hy).trans (le_of_eq (by ring))

/-- The first contact with an exponential envelope is impossible. The two
secant inequalities control the positive and negative deviations separately. -/
theorem deviation_forward {D V : ℝ → Shares}
    (hd : ∀ t i, HasDerivAt (fun u => D u i) (V t i) t)
    (hv : ∀ t (d : ℝ), (∀ i, |D t i| ≤ d) → ∀ i, |V t i| ≤ 8*d)
    {δ : ℝ} (h₀ : ∀ i, |D 0 i| < δ) {t : ℝ} (ht : 0 ≤ t) (i : Player) :
    |D t i| < δ * Real.exp (8*t) := by
  let B := fun u : ℝ => δ * Real.exp (8*u)
  have hB (u : ℝ) : HasDerivAt B (8*B u) u := by
    refine deriv_value ((exp_chain ((hasDerivAt_id' u).const_mul 8)).const_mul δ) ?_
    dsimp only [B]
    ring
  have hcB : Continuous B := continuous_iff_continuousAt.mpr fun u => (hB u).continuousAt
  have hc (j : Player) : Continuous (fun u => D u j) :=
    continuous_iff_continuousAt.mpr fun u => (hd u j).continuousAt
  let Bad : Set ℝ := ⋃ j : Player, {u : ℝ | B u ≤ |D u j|}
  have hclosed : IsClosed Bad :=
    isClosed_iUnion_of_finite fun j => isClosed_le hcB (hc j).abs
  let K := Set.Icc 0 t ∩ Bad
  have hk : IsCompact K := isCompact_Icc.inter_right hclosed
  apply lt_of_not_ge
  intro hbad
  have hne : K.Nonempty :=
    ⟨t, ⟨ht, le_rfl⟩, Set.mem_iUnion.mpr ⟨i, hbad⟩⟩
  obtain ⟨s, hs, hmin⟩ := hk.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hs.2
  change B s ≤ |D s j| at hj
  have hvel (r : ℝ) (hr : r ∈ Set.Ioo 0 s) : |V r j| ≤ 8*B r := by
    refine hv r (B r) ?_ j
    intro k
    apply le_of_not_gt
    intro hviolate
    have hrK : r ∈ K := ⟨⟨hr.1.le, hr.2.le.trans hs.1.2⟩,
      Set.mem_iUnion.mpr ⟨k, hviolate.le⟩⟩
    exact (not_le_of_gt hr.2) (hmin hrK)
  have hplus : 0 * (s-0) ≤ (B s + D s j) - (B 0 + D 0 j) := by
    refine secant_lower (hcB.add (hc j)) hs.1.1 ?_
    intro r hr
    refine ⟨_, (hB r).add (hd r j), ?_⟩
    linarith only [(abs_le.mp (hvel r hr)).1]
  have hminus : 0 * (s-0) ≤ (B s - D s j) - (B 0 - D 0 j) := by
    refine secant_lower (hcB.sub (hc j)) hs.1.1 ?_
    intro r hr
    exact ⟨_, (hB r).sub (hd r j), sub_nonneg.mpr (abs_le.mp (hvel r hr)).2⟩
  have he : B 0 = δ := by simp [B]
  have hstart := abs_lt.mp (h₀ j)
  have hstrict : |D s j| < B s := by
    apply abs_lt.mpr
    constructor <;> linarith only [hplus, hminus, he, hstart.1, hstart.2]
  exact (not_le_of_gt hstrict) hj

theorem deviation_all {D V : ℝ → Shares}
    (hd : ∀ t i, HasDerivAt (fun u => D u i) (V t i) t)
    (hv : ∀ t (d : ℝ), (∀ i, |D t i| ≤ d) → ∀ i, |V t i| ≤ 8*d)
    {δ : ℝ} (h₀ : ∀ i, |D 0 i| < δ) (t : ℝ) (i : Player) :
    |D t i| < δ * Real.exp (8*|t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact deviation_forward hd hv h₀ ht i
  · have hd' (u : ℝ) (j : Player) :
        HasDerivAt (fun v => D (-v) j) (-(V (-u) j)) u := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (hd (-u) j).comp u (hasDerivAt_id' u).neg
    have hv' (u d : ℝ) (h : ∀ j, |D (-u) j| ≤ d) (j : Player) :
        |-(V (-u) j)| ≤ 8*d := by
      rw [abs_neg]
      exact hv (-u) d h j
    have h₀' (j : Player) : |D (-0) j| < δ := by simpa using h₀ j
    rw [abs_of_nonpos ht]
    simpa only [neg_neg] using deviation_forward
      (D := fun u => D (-u)) (V := fun u j => -(V (-u) j)) hd' hv' h₀'
      (neg_nonneg.mpr ht) i

theorem solution_dependence {P Q : ℝ → Shares} (hP : Solution game P)
    (hQ : Solution game Q) {δ : ℝ} (h₀ : ∀ i, |Q 0 i - P 0 i| < δ)
    (t : ℝ) (i : Player) : |Q t i - P t i| < δ * Real.exp (8*|t|) := by
  refine deviation_all (D := fun u j => Q u j - P u j)
    (V := fun u j => velocity (Q u) j - velocity (P u) j)
    (fun u j => (solution_coordinate hQ u j).sub (solution_coordinate hP u j))
    ?_ h₀ t i
  intro u d h j
  exact velocity_change (hP.1 u) (hQ.1 u) d h j

theorem replicator_unique {P Q : ℝ → Shares} (hP : Solution game P)
    (hQ : Solution game Q) (he : Q 0 = P 0) : Q = P := by
  funext t i
  by_contra hn
  let δ := |Q t i - P t i| / Real.exp (8*|t|)
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (Real.exp_pos _)
  have h₀ (j : Player) : |Q 0 j - P 0 j| < δ := by
    rw [he, sub_self, abs_zero]
    exact hδ
  have hh := solution_dependence hP hQ h₀ t i
  dsimp only [δ] at hh
  rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hh
  exact lt_irrefl _ hh

theorem replicator_wellposed (p : Shares) (hp : p ∈ cube) :
    ∃! P : ℝ → Shares, P 0 = p ∧ Solution game P := by
  obtain ⟨P, he, hP⟩ := replicator_exists p hp
  refine ⟨P, ⟨he, hP⟩, ?_⟩
  rintro Q ⟨he', hQ⟩
  exact replicator_unique hP hQ (he'.trans he.symm)

theorem log_path_dependence {a b : ℝ → Shares} (ha : LogPath a) (hb : LogPath b)
    {δ : ℝ} (h₀ : ∀ i, |b 0 i - a 0 i| < δ) (t : ℝ) (i : Player) :
    |b t i - a t i| < δ * Real.exp (8*|t|) := by
  refine deviation_all (D := fun u j => b u j - a u j)
    (V := fun u j => gain (mix (b u)) j - gain (mix (a u)) j)
    (fun u j => (hb u j).sub (ha u j)) ?_ h₀ t i
  intro u d h j
  have hd : 0 ≤ d := (abs_nonneg _).trans (h j)
  have hmix (k : Player) : |mix (b u) k - mix (a u) k| ≤ d :=
    (sigmoid_lip (a u k) (b u k)).trans (h k)
  exact (gain_change (mix_cube (a u)) (mix_cube (b u)) d hmix j).trans
    (by linarith only [hd])

/-- The quantities W and R in log-odds coordinates. -/
def meanCorrected (a : Shares) : ℝ := (correctedX a + correctedY a) * (1/2)

def imbalance (a : Shares) : ℝ := correctedX a - correctedY a

def window : ℝ := Real.log 3

theorem window_pos : 0 < window := Real.log_pos (by norm_num)

theorem exp_window : Real.exp window = 3 := Real.exp_log (by norm_num)

theorem meanCorrected_eq (a : Shares) :
    meanCorrected a = (a .x + a .y)/2 + z a * w a := by
  unfold meanCorrected correctedX correctedY
  ring

theorem imbalance_eq (a : Shares) : imbalance a = a .x - a .y + a .q := by
  unfold imbalance correctedX correctedY
  ring

theorem mean_imbalance_derivs {a : ℝ → Shares} (ha : LogPath a)
    (t : ℝ) (hb : OscBounds (a t)) :
    HasDerivAt (fun u => meanCorrected (a u))
      ((z (a t)^2 + w (a t)^2)/2 - 1/64 - (mix (a t) .x + mix (a t) .y)/2) t ∧
    HasDerivAt (fun u => imbalance (a u)) (mix (a t) .x - mix (a t) .y) t := by
  obtain ⟨hx, hy⟩ := corrected_derivs ha t hb
  constructor
  · refine deriv_value ((hx.add hy).mul_const (1/2 : ℝ)) ?_
    ring
  · refine deriv_value (hx.sub hy) ?_
    ring

theorem q_window {a : Shares} (hb : OscBounds a) :
    -window ≤ a .q ∧ a .q ≤ window := by
  have hp : 0 < 1 + Real.exp (a .q) := by linarith [Real.exp_pos (a .q)]
  have hl : 1/4 ≤ Real.exp (a .q) / (1 + Real.exp (a .q)) := hb.qLo
  have hu : Real.exp (a .q) / (1 + Real.exp (a .q)) ≤ 3/4 := hb.qHi
  constructor
  · apply Real.exp_le_exp.mp
    rw [Real.exp_neg, exp_window]
    linarith only [(le_div_iff₀ hp).mp hl]
  · apply Real.exp_le_exp.mp
    rw [exp_window]
    linarith only [(div_le_iff₀ hp).mp hu]

/-- A scalar quantity with nonnegative derivative above a threshold cannot
return to the threshold from strictly above. -/
theorem high_persists {f : ℝ → ℝ} {k s t : ℝ} (hf : Continuous f)
    (hd : ∀ u, k < f u → Rate f 0 u) (hst : s ≤ t) (hs : k < f s) : k < f t := by
  apply lt_of_not_ge
  intro ht
  let A := Set.Icc s t ∩ {u : ℝ | f u ≤ k}
  have hk : IsCompact A := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  have hn : A.Nonempty := ⟨t, ⟨hst, le_rfl⟩, ht⟩
  obtain ⟨b, hb, hmin⟩ := hk.exists_isMinOn hn continuous_id.continuousOn
  have hgood (u : ℝ) (hu : u ∈ Set.Ioo s b) : k < f u := by
    apply lt_of_not_ge
    intro hbad
    have huA : u ∈ A := ⟨⟨hu.1.le, hu.2.le.trans hb.1.2⟩, hbad⟩
    exact (not_le_of_gt hu.2) (hmin huA)
  have hsec := secant_lower hf hb.1.1 (fun u hu => hd u (hgood u hu))
  have hbk : f b ≤ k := hb.2
  linarith

set_option maxHeartbeats 800000 in
theorem imbalance_persists {a : ℝ → Shares} (ha : LogPath a)
    (hb : ∀ t, OscBounds (a t)) {s t : ℝ} (hst : s ≤ t) :
    (window < imbalance (a s) → window < imbalance (a t)) ∧
    (window < -imbalance (a s) → window < -imbalance (a t)) := by
  have hd (u : ℝ) := (mean_imbalance_derivs ha u (hb u)).2
  have hc : Continuous (fun u => imbalance (a u)) :=
    continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have hpos (u : ℝ) (hu : window < imbalance (a u)) :
      Rate (fun v => imbalance (a v)) 0 u := by
    rw [imbalance_eq] at hu
    have hxy : a u .y ≤ a u .x := by
      linarith only [hu, (q_window (hb u)).2]
    have hm : mix (a u) .y ≤ mix (a u) .x := sigmoid_mono hxy
    exact ⟨mix (a u) .x - mix (a u) .y, hd u, sub_nonneg.mpr hm⟩
  have hneg (u : ℝ) (hu : window < -imbalance (a u)) :
      Rate (fun v => -imbalance (a v)) 0 u := by
    rw [imbalance_eq] at hu
    have hxy : a u .x ≤ a u .y := by
      linarith only [hu, (q_window (hb u)).1]
    have hm : mix (a u) .x ≤ mix (a u) .y := sigmoid_mono hxy
    exact ⟨-(mix (a u) .x - mix (a u) .y), (hd u).neg,
      neg_nonneg.mpr (sub_nonpos.mpr hm)⟩
  have hnc : Continuous (fun u => -imbalance (a u)) := hc.neg
  constructor
  · intro hs
    exact high_persists (f := fun u => imbalance (a u))
      (k := window) (s := s) (t := t) hc hpos hst hs
  · intro hs
    exact high_persists (f := fun u => -imbalance (a u))
      (k := window) (s := s) (t := t) hnc hneg hst hs

/-- Continuous variation of the first pair's initial log odds. -/
def trial (l : ℝ) : Shares
  | .x => level + l
  | .y => level - l
  | .s => Real.log 3
  | .q => 0
  | .r => Real.log 3

theorem trial_continuity {A : ℝ → ℝ → Shares}
    (h₀ : ∀ l, A l 0 = trial l) (ha : ∀ l, LogPath (A l)) (t : ℝ) (i : Player) :
    Continuous (fun l => A l t i) := by
  apply continuous_iff_continuousAt.mpr
  intro l
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let δ := ε / Real.exp (8*|t|)
  have hδ : 0 < δ := div_pos hε (Real.exp_pos _)
  refine ⟨δ, hδ, ?_⟩
  intro l' hll
  rw [Real.dist_eq] at hll ⊢
  have hinit (j : Player) : |A l' 0 j - A l 0 j| < δ := by
    rw [h₀ l', h₀ l]
    cases j
    · rw [show trial l' .x - trial l .x = l'-l by simp only [trial]; ring]
      exact hll
    · rw [show trial l' .y - trial l .y = l-l' by simp only [trial]; ring,
        abs_sub_comm]
      exact hll
    · simpa only [trial, sub_self, abs_zero] using hδ
    · simpa only [trial, sub_self, abs_zero] using hδ
    · simpa only [trial, sub_self, abs_zero] using hδ
  have hh := log_path_dependence (ha l) (ha l') hinit t i
  dsimp only [δ] at hh
  rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hh
  exact hh

theorem open_threshold_hit (H : ℝ → ℝ → ℝ)
    (hc : ∀ t, Continuous (fun l => H l t)) :
    IsOpen {l : ℝ | ∃ t : ℝ, 0 ≤ t ∧ window < H l t} := by
  have he : {l : ℝ | ∃ t : ℝ, 0 ≤ t ∧ window < H l t} =
      ⋃ t : ℝ, ⋃ (_ : 0 ≤ t), {l : ℝ | window < H l t} := by
    ext l
    simp
  rw [he]
  exact isOpen_iUnion fun t => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (hc t)

/-- Connectedness selects a single complete trajectory whose imbalance stays
in the window in both directions of time. -/
theorem shooting_path :
    ∃ a : ℝ → Shares, LogPath a ∧ (∀ t, OscBounds (a t)) ∧
      meanCorrected (a 0) = level ∧ ∀ t, |imbalance (a t)| ≤ window := by
  let A : ℝ → ℝ → Shares := fun l => Classical.choose (complete_log_path (trial l))
  have h₀ (l : ℝ) : A l 0 = trial l :=
    (Classical.choose_spec (complete_log_path (trial l))).1
  have ha (l : ℝ) : LogPath (A l) :=
    (Classical.choose_spec (complete_log_path (trial l))).2
  have hb (l t : ℝ) : OscBounds (A l t) := by
    apply oscillator_bounds (ha l)
    · rw [h₀ l]
      rfl
    · rw [h₀ l]
      norm_num [energy, z, w, mix, sigmoid, trial,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hinit (l : ℝ) : meanCorrected (A l 0) = level ∧ imbalance (A l 0) = 2*l := by
    rw [h₀ l, meanCorrected_eq, imbalance_eq]
    constructor <;> norm_num [trial, w, mix, sigmoid] <;> ring
  have hc (t : ℝ) : Continuous (fun l => imbalance (A l t)) := by
    simp only [imbalance_eq]
    exact ((trial_continuity h₀ ha t .x).sub (trial_continuity h₀ ha t .y)).add
      (trial_continuity h₀ ha t .q)
  let E := {l : ℝ | ∃ t : ℝ, 0 ≤ t ∧ window < imbalance (A l t)}
  let F := {l : ℝ | ∃ t : ℝ, 0 ≤ t ∧ window < -imbalance (A l t)}
  have he : IsOpen E := open_threshold_hit (fun l t => imbalance (A l t)) hc
  have hf : IsOpen F := open_threshold_hit (fun l t => -imbalance (A l t))
    (fun t => (hc t).neg)
  have hdis (l : ℝ) (hl : l ∈ E) (hl' : l ∈ F) : False := by
    obtain ⟨s, _, hs⟩ := hl
    obtain ⟨t, _, ht⟩ := hl'
    rcases le_total s t with h | h
    · have hh := (imbalance_persists (ha l) (hb l) h).1 hs
      linarith [window_pos]
    · have hh := (imbalance_persists (ha l) (hb l) h).2 ht
      linarith [window_pos]
  have hleft : (Set.Icc (-window) window ∩ F).Nonempty := by
    refine ⟨-window, ⟨le_rfl, by linarith [window_pos]⟩, 0, le_rfl, ?_⟩
    rw [(hinit (-window)).2]
    linarith [window_pos]
  have hright : (Set.Icc (-window) window ∩ E).Nonempty := by
    refine ⟨window, ⟨by linarith [window_pos], le_rfl⟩, 0, le_rfl, ?_⟩
    rw [(hinit window).2]
    linarith [window_pos]
  have hex : ∃ l ∈ Set.Icc (-window) window, l ∉ E ∪ F := by
    by_contra hn
    have hcover : Set.Icc (-window) window ⊆ E ∪ F := by
      intro l hl
      by_contra hout
      exact hn ⟨l, hl, hout⟩
    have hpc : IsPreconnected (Set.Icc (-window) window) := isPreconnected_Icc
    obtain ⟨l, _, h₁, h₂⟩ := hpc E F he hf hcover hright hleft
    exact hdis l h₁ h₂
  obtain ⟨l, _, hout⟩ := hex
  refine ⟨A l, ha l, hb l, (hinit l).1, ?_⟩
  intro t
  obtain ⟨hup, hdn⟩ := imbalance_persists (ha l) (hb l) (le_max_left t 0)
  apply abs_le.mpr
  constructor
  · apply le_of_not_gt
    intro h
    exact hout (Or.inr ⟨max t 0, le_max_right _ _, hdn (by linarith)⟩)
  · apply le_of_not_gt
    intro h
    exact hout (Or.inl ⟨max t 0, le_max_right _ _, hup h⟩)

end
end FE212



namespace FE212
noncomputable section

/-- The imbalance window bounds each log odds' deviation from the mean. -/
theorem balanced_offsets {a : Shares} (hb : OscBounds a)
    (hi : |imbalance a| ≤ window) :
    |a .x - (meanCorrected a - z a * w a)| ≤ window ∧
    |a .y - (meanCorrected a - z a * w a)| ≤ window := by
  rw [meanCorrected_eq]
  rw [imbalance_eq] at hi
  obtain ⟨hl, hu⟩ := abs_le.mp hi
  obtain ⟨hql, hqu⟩ := q_window hb
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [hl, hu, hql, hqu]

theorem exp_level_upper : Real.exp (level + 1/8) ≤ 1/140 := by
  have h := Real.add_one_le_exp (-(1/8))
  rw [Real.exp_neg, ← one_div] at h
  have hm := (le_div_iff₀ (Real.exp_pos (1/8))).mp h
  rw [Real.exp_add, exp_level]
  linarith only [hm]

/-- A little slack above the initial level permits a strict backward barrier.
One of the two log odds is at most their mean. -/
theorem balanced_small {a : Shares} (hb : OscBounds a)
    (hi : |imbalance a| ≤ window) (hw : meanCorrected a ≤ level + 1/16) :
    mix a .x + mix a .y ≤ 1/35 := by
  obtain ⟨hx, hy⟩ := balanced_offsets hb hi
  let m := meanCorrected a - z a * w a
  have hm : m ≤ level + 1/8 := by
    dsimp only [m]
    linarith only [hw, hb.crossLo]
  have hmid : m = (a .x + a .y)/2 := by
    dsimp only [m]
    rw [meanCorrected_eq]
    ring
  have lower_half (v : ℝ) (hv : v ≤ m) : sigmoid v ≤ 1/140 := by
    exact (sigmoid_le_exp v).trans
      ((Real.exp_le_exp.mpr (hv.trans hm)).trans exp_level_upper)
  have either_half (v : ℝ) (hv : |v - m| ≤ window) : sigmoid v ≤ 3/140 := by
    have hu : v ≤ level + 1/8 + window := by
      linarith only [hm, (abs_le.mp hv).2]
    refine (sigmoid_le_exp v).trans ((Real.exp_le_exp.mpr hu).trans ?_)
    rw [Real.exp_add, exp_window]
    linarith only [exp_level_upper]
  change sigmoid (a .x) + sigmoid (a .y) ≤ 1/35
  rcases le_total (a .x) (a .y) with h | h
  · have hs := lower_half (a .x) (by linarith only [hmid, h])
    linarith only [hs, either_half (a .y) hy]
  · have hs := lower_half (a .y) (by linarith only [hmid, h])
    linarith only [hs, either_half (a .x) hx]

/-- At or above the initial corrected mean, both odds are at least 1/512. -/
theorem balanced_far {a : Shares} (hb : OscBounds a)
    (hi : |imbalance a| ≤ window) (hw : level ≤ meanCorrected a) :
    1/513 ≤ min (mix a .x) (mix a .y) := by
  obtain ⟨hx, hy⟩ := balanced_offsets hb hi
  have hbase : 3/512 ≤ Real.exp (level + (-(1/16))) := by
    rw [Real.exp_add, exp_level]
    linarith only [Real.add_one_le_exp (-(1/16))]
  have each (v : ℝ) (hv : |v - (meanCorrected a - z a * w a)| ≤ window) :
      1/513 ≤ sigmoid v := by
    have he : level + (-(1/16)) ≤ v + window := by
      linarith only [hw, hb.crossHi, (abs_le.mp hv).1]
    have ho := hbase.trans (Real.exp_le_exp.mpr he)
    rw [Real.exp_add, exp_window] at ho
    have hp : 0 < 1 + Real.exp v := by linarith only [Real.exp_pos v]
    unfold sigmoid
    apply (le_div_iff₀ hp).mpr
    linarith only [ho]
  exact le_min (each (a .x) hx) (each (a .y) hy)

set_option maxHeartbeats 800000 in
/-- The selected trajectory decays backward and stays above its initial
corrected mean forward. The same positive derivative estimate proves both. -/
theorem balanced_barriers {a : ℝ → Shares} (ha : LogPath a)
    (hb : ∀ t, OscBounds (a t)) (h₀ : meanCorrected (a 0) = level)
    (hi : ∀ t, |imbalance (a t)| ≤ window) :
    (∀ t ≤ (0 : ℝ), meanCorrected (a t) ≤ level + 1/1024*t) ∧
    (∀ t : ℝ, 0 ≤ t → level ≤ meanCorrected (a t)) := by
  let f := fun u => meanCorrected (a u)
  have hd (u : ℝ) := (mean_imbalance_derivs ha u (hb u)).1
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have hzero : f 0 = level := h₀
  have hr (u : ℝ) (hu : f u ≤ level + 1/16) : Rate f (1/1024) u := by
    have hsmall := balanced_small (hb u) (hi u) hu
    refine ⟨_, hd u, ?_⟩
    linarith only [(hb u).radius, hsmall]
  have hstart : f 0 < level + 1/16 := by linarith only [hzero]
  constructor
  · intro t ht
    have h := (backward_box f f (level + 1/16) hc hc hstart hstart
      (fun u h _ => ⟨hr u h, hr u h⟩) t ht).1
    rw [hzero] at h
    exact h
  · intro t ht
    change level ≤ f t
    apply le_of_not_gt
    intro hbad
    let S := Set.Icc 0 t ∩ {u : ℝ | level ≤ f u}
    have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hc)
    have hn : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, le_of_eq hzero.symm⟩
    obtain ⟨s, hs, hmax⟩ := hk.exists_isMaxOn hn continuous_id.continuousOn
    have hsmall (u : ℝ) (hu : u ∈ Set.Ioo s t) : f u ≤ level + 1/16 := by
      have hlt : f u < level := by
        apply lt_of_not_ge
        intro hge
        have hum : u ∈ S := ⟨⟨hs.1.1.trans hu.1.le, hu.2.le⟩, hge⟩
        exact (not_le_of_gt hu.1) (hmax hum)
      linarith only [hlt]
    have hsec := secant_lower (m := 1/1024) hc hs.1.2
      (fun u hu => hr u (hsmall u hu))
    have hsl : level ≤ f s := hs.2
    linarith only [hs.1.2, hsec, hsl, hbad]

theorem balanced_early {a : ℝ → Shares} (hb : ∀ t, OscBounds (a t))
    (hi : ∀ t, |imbalance (a t)| ≤ window)
    (hw : ∀ t ≤ (0 : ℝ), meanCorrected (a t) ≤ level + 1/1024*t)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ s ≤ (0 : ℝ), ∀ t ≤ s, mix (a t) .x < δ ∧ mix (a t) .y < δ := by
  let c := 1024 * (Real.log δ - level - window - 1)
  refine ⟨min 0 c, min_le_left _ _, ?_⟩
  intro t ht
  have ht₀ : t ≤ 0 := ht.trans (min_le_left _ _)
  have htc : t ≤ c := ht.trans (min_le_right _ _)
  dsimp only [c] at htc
  have hv (v : ℝ)
      (h : |v - (meanCorrected (a t) - z (a t) * w (a t))| ≤ window) :
      sigmoid v < δ := by
    have hlt : v < Real.log δ := by
      linarith only [(abs_le.mp h).2, htc, hw t ht₀, (hb t).crossLo]
    have he := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_log hδ] at he
    exact lt_of_le_of_lt (sigmoid_le_exp v) he
  obtain ⟨hx, hy⟩ := balanced_offsets (hb t) (hi t)
  exact ⟨hv (a t .x) hx, hv (a t .y) hy⟩

/-- A complete interior replicator orbit approaches the exact content in
negative time and remains at distance at least 1/513 in positive time. -/
theorem two_sided_orbit :
    ∃ P : ℝ → Shares, Solution game P ∧
      (∀ t i, 0 < P t i ∧ P t i < 1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ s ≤ (0 : ℝ), ∀ t ≤ s,
        P t .x < ε ∧ P t .y < ε ∧ CloseTo (content sink) (P t) ε) ∧
      (∀ t : ℝ, 0 ≤ t → 1/513 ≤ min (P t .x) (P t .y)) := by
  obtain ⟨a, ha, hb, hzero, hi⟩ := shooting_path
  obtain ⟨hback, hfwd⟩ := balanced_barriers ha hb hzero hi
  refine ⟨fun t => mix (a t), mix_solves ha, fun t i => sigmoid_bounds (a t i), ?_, ?_⟩
  · intro ε hε
    obtain ⟨s, hs, hh⟩ := balanced_early hb hi hback ε hε
    refine ⟨s, hs, ?_⟩
    intro t ht
    obtain ⟨hx, hy⟩ := hh t ht
    exact ⟨hx, hy, (close_content_iff (mix_cube (a t)) ε).mpr
      (lt_of_le_of_lt (min_le_left _ _) hx)⟩
  · intro t ht
    exact balanced_far (hb t) (hi t) (hfwd t ht)

/-- For each neighborhood, a single initial state suffices for all later
horizons. The initial state and every subsequent state are interior. -/
theorem persistent_escape (U : Set Shares) (hU : IsOpen U) (hc : content sink ⊆ U) :
    ∃ P : ℝ → Shares, Solution game P ∧ P 0 ∈ U ∧
      (∀ t i, 0 < P t i ∧ P t i < 1) ∧
      ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ¬ CloseTo (content sink) (P t) (1/513) := by
  obtain ⟨P, hP, hi, hearly, hlate⟩ := two_sided_orbit
  obtain ⟨δ, hδ, hstrip⟩ := neighborhood_strip U hU hc
  obtain ⟨s, hs, hu⟩ := hearly δ hδ
  refine ⟨fun t => P (t+s), hP.shift s, ?_, fun t i => hi (t+s) i,
    -s, neg_nonneg.mpr hs, ?_⟩
  · change P (0+s) ∈ U
    rw [zero_add]
    exact hstrip (P s) (hP.1 s) (hu s le_rfl).1
  · intro t ht hclose
    have hfar := hlate (t+s) (by linarith only [ht])
    exact (not_lt_of_ge hfar)
      ((close_content_iff (hP.1 (t+s)) (1/513)).mp hclose)

/-- The alternative pointwise interpretation allows the waiting time to
vary with the initial state, while retaining a common neighborhood. -/
def PointwiseAttracts (u : Game) (C : Set Shares) : Prop :=
  ∃ U : Set Shares, IsOpen U ∧ C ⊆ U ∧
    ∀ P, Solution u P → P 0 ∈ U →
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
        ∀ t : ℝ, T ≤ t → CloseTo C (P t) ε

theorem pointwise_failure : ¬ PointwiseAttracts game (content sink) := by
  rintro ⟨U, hU, hc, hu⟩
  obtain ⟨P, hP, hp, _, T, _, hT⟩ := persistent_escape U hU hc
  obtain ⟨s, _, hs⟩ := hu P hP hp (1/513) (by norm_num)
  exact hT (max T s) (le_max_left _ _) (hs (max T s) (le_max_right _ _))

end
end FE212

open FE212 in
/-- Five binary populations suffice to disprove the proposed implication.
The exact content is invariant, fails both forms of attraction, and contains
no local source on any extending product face, including mixed sources. -/
theorem resolution :
    ∃ (u : Game) (S : Set Vertex),
      IsSink u S ∧
      (∀ T, IsSink u T → T = S) ∧
      (∀ p ∈ cube, ∃! P : ℝ → Shares, P 0 = p ∧ Solution u P) ∧
      Invariant u (content S) ∧
      ¬ Attractor u (content S) ∧
      ¬ PointwiseAttracts u (content S) ∧
      (¬ ∃ p, LocalSource u S p) ∧
      (∀ U : Set Shares, IsOpen U → content S ⊆ U →
        ∃ P : ℝ → Shares, Solution u P ∧ P 0 ∈ U ∧
          (∀ t i, 0 < P t i ∧ P t i < 1) ∧
          ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t →
            ¬ CloseTo (content S) (P t) (1/513)) := by
  exact ⟨game, sink, sink_is_sink, sink_unique, replicator_wellposed,
    content_invariant, exact_content_not_attractor, pointwise_failure,
    uniform_counterexample.2.2.2, persistent_escape⟩

#print axioms resolution
