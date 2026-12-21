
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory

noncomputable section

namespace FE209

abbrev Coord := ↥(Set.Icc (0 : ℝ) 1)
abbrev A := Coord × Coord
abbrev B := Coord × Coord × Coord
abbrev State := Fin 2
abbrev V := State → ℝ

def lo : Coord := ⟨0, le_rfl, zero_le_one⟩
def hi : Coord := ⟨1, zero_le_one, le_rfl⟩

def tent (b x : ℝ) : ℝ := max 0 (min (x - b / 2) (b - x))

lemma tent_nonneg (b x : ℝ) : 0 ≤ tent b x := le_max_left _ _

lemma tent_at_zero {b : ℝ} (hb : 0 ≤ b) : tent b 0 = 0 := by
  unfold tent
  exact max_eq_left ((min_le_left _ _).trans (by linarith))

lemma tent_at_one {b : ℝ} (hb : b ≤ 1) : tent b 1 = 0 := by
  unfold tent
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma tent_mem {b x : ℝ} (hb : b ≤ 1) (hx : 0 ≤ x) :
    tent b x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tent_nonneg _ _, max_le zero_le_one ?_⟩
  exact (min_le_right _ _).trans (by linarith)

lemma box_mul {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : x * y ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

def rawU (x r b y p : ℝ) : ℝ :=
  (1 - r) * tent b (x / 2) - tent b x - r * x * (x - y) + p * r

def rawSlope (x r y p : ℝ) : ℝ := r * (x - y) - p / 2

def H (t : ℝ) (a : A) (c : B) : ℝ :=
  (1 - a.2.val) * tent c.1.val (a.1.val / 2) - tent c.1.val a.1.val +
    a.2.val * (a.1.val - c.2.1.val) * (t - a.1.val) +
    c.2.2.val * (a.2.val - t / 2)

lemma rawU_bounds {x r b y p : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    -3 ≤ rawU x r b y p ∧ rawU x r b y p ≤ 3 := by
  have hcr : 1 - r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
  have h₁ := box_mul hcr (tent_mem hb.2 (div_nonneg hx.1 (by norm_num : (0 : ℝ) ≤ 2)))
  have h₂ := tent_mem hb.2 hx.1
  have h₃ := box_mul (box_mul hr hx) hx
  have h₄ := box_mul (box_mul hr hx) hy
  have h₅ := box_mul hp hr
  unfold rawU
  rw [mul_sub (r * x)]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2,
    h₄.1, h₄.2, h₅.1, h₅.2]

lemma rawSlope_bounds {x r y p : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    -(3 / 2) ≤ rawSlope x r y p ∧ rawSlope x r y p ≤ 3 / 2 := by
  have h₁ := box_mul hr hx
  have h₂ := box_mul hr hy
  unfold rawSlope
  rw [mul_sub]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hp.1, hp.2]

/-- Both states use the same compact action cubes. The primitives have no continuation argument. -/
def reward (s : State) (a : A) (c : B) : ℝ :=
  if s = 0 then
    1 / 2 + rawU a.1.val a.2.val c.1.val c.2.1.val c.2.2.val / 6
  else 1 / 2

def transition (s : State) (a : A) (c : B) (j : State) : ℝ :=
  if s = 0 then
    if j = 0 then 1 / 2 - rawSlope a.1.val a.2.val c.2.1.val c.2.2.val / 6
    else 1 / 2 + rawSlope a.1.val a.2.val c.2.1.val c.2.2.val / 6
  else 1 / 2

lemma reward_bounds (s : State) (a : A) (c : B) :
    reward s a c ∈ Set.Icc (0 : ℝ) 1 := by
  have h := rawU_bounds a.1.property a.2.property c.1.property c.2.1.property c.2.2.property
  unfold reward
  split_ifs <;> constructor <;> linarith [h.1, h.2]

lemma transition_bounds (s : State) (a : A) (c : B) (j : State) :
    transition s a c j ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  have h := rawSlope_bounds a.1.property a.2.property c.2.1.property c.2.2.property
  unfold transition
  split_ifs <;> constructor <;> linarith [h.1, h.2]

lemma transition_total (s : State) (a : A) (c : B) :
    ∑ j : State, transition s a c j = 1 := by
  by_cases hs : s = 0 <;> simp [Fin.sum_univ_two, transition, hs]
  ring

lemma continuous_reward (s : State) :
    Continuous (fun ac : A × B => reward s ac.1 ac.2) := by
  by_cases hs : s = 0
  · simp only [reward, ite_eq_left hs, rawU, tent]
    fun_prop
  · simp only [reward, ite_eq_right hs]
    fun_prop

lemma continuous_transition (s j : State) :
    Continuous (fun ac : A × B => transition s ac.1 ac.2 j) := by
  by_cases hs : s = 0
  · by_cases hj : j = 0
    · simp only [transition, ite_eq_left hs, ite_eq_left hj, rawSlope]
      fun_prop
    · simp only [transition, ite_eq_left hs, ite_eq_right hj, rawSlope]
      fun_prop
  · simp only [transition, ite_eq_right hs]
    fun_prop

def stage (s : State) (v : V) (a : A) (c : B) : ℝ :=
  reward s a c + ∑ j : State, transition s a c j * v j

def baseline (v : V) : ℝ := (1 + v 0 + v 1) / 2

lemma stage_eq (s : State) (v : V) (a : A) (c : B) :
    stage s v a c = baseline v + (if s = 0 then H (v 1 - v 0) a c / 6 else 0) := by
  by_cases hs : s = 0 <;>
    simp [stage, reward, transition, Fin.sum_univ_two, hs, baseline, H, rawU, rawSlope] <;>
    ring

/-- All probability measures on the given measurable space. -/
abbrev MixedAction (X : Type*) [MeasurableSpace X] :=
  {μ : Measure X // IsProbabilityMeasure μ}

instance mixedAction_probability {X : Type*} [MeasurableSpace X] (μ : MixedAction X) :
    IsProbabilityMeasure μ.val := μ.property

/-- Independent Borel probability measures, with no restriction on support. -/
def mixed (s : State) (v : V) (μ : MixedAction A) (ν : MixedAction B) : ℝ :=
  ∫ ac : A × B, stage s v ac.1 ac.2 ∂(μ.val.prod ν.val)

/-- Matching attained guarantees against all mixed deviations. -/
def IsValue (s : State) (v : V) (z : ℝ) : Prop :=
  (∃ μ : MixedAction A, ∀ ν : MixedAction B, z ≤ mixed s v μ ν) ∧
  (∃ ν : MixedAction B, ∀ μ : MixedAction A, mixed s v μ ν ≤ z)

def IsShapley (T : V → V) : Prop := ∀ v s, IsValue s v (T v s)

lemma IsValue.unique {s : State} {v : V} {z w : ℝ}
    (hz : IsValue s v z) (hw : IsValue s v w) : z = w := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := hz
  obtain ⟨⟨μ', hμ'⟩, ⟨ν', hν'⟩⟩ := hw
  exact le_antisymm ((hμ ν').trans (hν' μ)) ((hμ' ν).trans (hν μ'))

def q (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

@[simp] lemma q_zero : q 0 = 1 := by simp [q]

lemma q_succ (n : ℕ) : q (n + 1) = q n / 2 := by
  unfold q
  rw [pow_succ]
  ring

lemma q_pos (n : ℕ) : 0 < q n := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n

lemma q_mem (n : ℕ) : q n ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(q_pos n).le, ?_⟩
  induction n with
  | zero => exact q_zero.le
  | succ n ih => rw [q_succ]; linarith

lemma q_mass (n : ℕ) : ((n : ℝ) + 1) * q n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, q_succ]
    linarith [(q_mem n).2]

def halveAction (k : ℕ) : A := (⟨q k, q_mem k⟩, lo)
def returnAction (k : ℕ) : A := (⟨q k, q_mem k⟩, hi)
def idle : A := (lo, lo)

def pathSum (n : ℕ) (f : A → ℝ) : ℝ :=
  (∑ k ∈ Finset.range n, f (halveAction k)) + f (returnAction n)

lemma sum_halves (n : ℕ) (t : ℝ) (c : B) :
    (∑ k ∈ Finset.range n, H t (halveAction k) c) =
      tent c.1.val (q n) - (n : ℝ) * c.2.2.val * t / 2 := by
  induction n with
  | zero => simp [tent_at_one c.1.property.2]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, q_succ, Nat.cast_succ]
    simp only [H, halveAction, lo]
    ring

/-- The tent contribution cancels for every opponent action, including at the endpoints. -/
lemma pathSum_H (n : ℕ) (t : ℝ) (c : B) :
    pathSum n (fun a => H t a c) =
      (q n - c.2.1.val) * (t - q n) +
        c.2.2.val * (1 - ((n : ℝ) + 1) * t / 2) := by
  unfold pathSum
  rw [sum_halves]
  simp only [H, returnAction, hi]
  ring

lemma idle_H (t : ℝ) (c : B) : H t idle c = -c.2.2.val * t / 2 := by
  simp [H, idle, lo, tent_at_zero c.1.property.1]
  ring






lemma compact_actions : IsCompact (Set.univ : Set A) ∧ IsCompact (Set.univ : Set B) :=
  ⟨isCompact_univ, isCompact_univ⟩

lemma continuous_H (t : ℝ) : Continuous (fun ac : A × B => H t ac.1 ac.2) := by
  unfold H tent
  fun_prop

/-- A nonnegative weighted sum, realized by a measure of the specified mass.
The integration formula applies to every real test function on the action space. -/
def Weights (X : Type*) [MeasurableSpace X] (m : ℝ) (E : (X → ℝ) → ℝ) : Prop :=
  0 ≤ m ∧ ∃ μ : Measure X, μ Set.univ = ENNReal.ofReal m ∧
    ∀ f : X → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) = E f

section WeightedMeasures

variable {X : Type*} [MeasurableSpace X] {m n : ℝ} {E F : (X → ℝ) → ℝ}

lemma Weights.empty : Weights X 0 (fun _ => 0) := by
  refine ⟨le_rfl, 0, by simp, ?_⟩
  intro f
  simp

lemma Weights.point [MeasurableSingletonClass X] (x : X) :
    Weights X 1 (fun f => f x) := by
  refine ⟨zero_le_one, Measure.dirac x, by simp, ?_⟩
  intro f
  exact ⟨integrable_dirac (by simp), by simp⟩

lemma Weights.add (h : Weights X m E) (k : Weights X n F) :
    Weights X (m + n) (fun f => E f + F f) := by
  obtain ⟨hm, μ, hμ, hf⟩ := h
  obtain ⟨hn, ν, hν, hg⟩ := k
  refine ⟨add_nonneg hm hn, μ + ν, ?_, ?_⟩
  · rw [Measure.add_apply, hμ, hν, ENNReal.ofReal_add hm hn]
  · intro f
    obtain ⟨hi, he⟩ := hf f
    obtain ⟨hj, hd⟩ := hg f
    refine ⟨hi.add_measure hj, ?_⟩
    rw [integral_add_measure hi hj, he, hd]

lemma Weights.scale (h : Weights X m E) {w : ℝ} (hw : 0 ≤ w) :
    Weights X (w * m) (fun f => w * E f) := by
  obtain ⟨hm, μ, hμ, hf⟩ := h
  refine ⟨mul_nonneg hw hm, ENNReal.ofReal w • μ, ?_, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, hμ, ENNReal.ofReal_mul hw]
  · intro f
    obtain ⟨hi, he⟩ := hf f
    refine ⟨hi.smul_measure (by simp : ENNReal.ofReal w ≠ ⊤), ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_ofReal hw, smul_eq_mul, he]

lemma Weights.sum_range [MeasurableSingletonClass X] (a : ℕ → X) (k : ℕ) :
    Weights X (k : ℝ) (fun f => ∑ i ∈ Finset.range k, f (a i)) := by
  induction k with
  | zero => simpa using (Weights.empty (X := X))
  | succ k ih =>
    simpa only [Nat.cast_succ, Finset.sum_range_succ] using
      ih.add (Weights.point (a k))

lemma Weights.prob (h : Weights X 1 E) :
    ∃ μ : MixedAction X, ∀ f : X → ℝ, (∫ x, f x ∂μ.val) = E f := by
  obtain ⟨_, μ, hm, hf⟩ := h
  have hμ : IsProbabilityMeasure μ := ⟨by simpa using hm⟩
  exact ⟨⟨μ, hμ⟩, fun f => (hf f).2⟩

end WeightedMeasures

lemma weights_path (n : ℕ) : Weights A ((n : ℝ) + 1) (pathSum n) :=
  (Weights.sum_range halveAction n).add (Weights.point (returnAction n))

/-- Both guarantees here use genuine Borel probabilities against pure deviations. -/
def Secures (t z : ℝ) : Prop :=
  (∃ μ : MixedAction A, ∀ c : B, z ≤ ∫ a, H t a c ∂μ.val) ∧
  (∃ ν : MixedAction B, ∀ a : A, (∫ c, H t a c ∂ν.val) ≤ z)

lemma secures_pure {t z : ℝ} (a : A) (c : B)
    (ha : ∀ d : B, z ≤ H t a d) (hc : ∀ e : A, H t e c ≤ z) :
    Secures t z := by
  obtain ⟨μ, hμ⟩ := (Weights.point a).prob
  obtain ⟨ν, hν⟩ := (Weights.point c).prob
  constructor
  · refine ⟨μ, ?_⟩
    intro d
    rw [hμ (fun e => H t e d)]
    exact ha d
  · refine ⟨ν, ?_⟩
    intro e
    rw [hν (fun d => H t e d)]
    exact hc e

/-- Interval number n has lower endpoint q (n+1) and upper endpoint q n. -/
def loss (n : ℕ) (t : ℝ) : ℝ := (t - q (n + 1)) * (q n - t)

lemma path_funding (n : ℕ) {t : ℝ} (hl : q (n + 1) ≤ t) (hu : t ≤ q n) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = t / 2 ∧
      α * (t - q (n + 1)) = β * (q n - t) ∧
      α * ((n : ℝ) + 2) + β * ((n : ℝ) + 1) ≤ 1 := by
  have hd : 0 < q n - q (n + 1) := by
    rw [q_succ]
    linarith [q_pos n]
  let θ := (t - q (n + 1)) / (q n - q (n + 1))
  have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hθ₁ : θ ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : θ * (q n - q (n + 1)) = t - q (n + 1) := div_mul_cancel₀ _ hd.ne'
  have ht : 0 ≤ t / 2 := div_nonneg ((q_pos (n + 1)).le.trans hl) (by norm_num)
  let α := t / 2 * (1 - θ)
  let β := t / 2 * θ
  have ha : 0 ≤ α := mul_nonneg ht (sub_nonneg.mpr hθ₁)
  have hb : 0 ≤ β := mul_nonneg ht hθ₀
  have hab : α + β = t / 2 := by unfold α β; ring
  have hbudget : t / 2 * ((n : ℝ) + 2) ≤ 1 := by
    have hm := q_mass (n + 1)
    rw [Nat.cast_succ, q_succ] at hm
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmul := mul_le_mul_of_nonneg_right hu (show 0 ≤ (n : ℝ) + 2 by linarith)
    linarith only [hm, hmul]
  refine ⟨α, β, ha, hb, hab, ?_, ?_⟩
  · calc
      α * (t - q (n + 1)) = β * (q n - t) +
          t / 2 * (t - q (n + 1) - θ * (q n - q (n + 1))) := by
            unfold α β
            ring
      _ = _ := by rw [he]; ring
  · calc
      α * ((n : ℝ) + 2) + β * ((n : ℝ) + 1) =
          (α + β) * ((n : ℝ) + 2) - β := by ring
      _ ≤ 1 := by rw [hab]; linarith only [hbudget, hb]

lemma two_returns (α β l u y t : ℝ) (hs : α + β = t / 2)
    (hb : α * (t - l) = β * (u - t)) :
    α * ((l - y) * (t - l)) + β * ((u - y) * (t - u)) =
      -(t / 2) * ((t - l) * (u - t)) := by
  calc
    _ = -(α + β) * ((t - l) * (u - t)) +
        (α * (t - l) - β * (u - t)) * (l + u - t - y) := by ring
    _ = _ := by rw [hs, hb]; ring

/-- The maximizer equalizes all pure opponent actions on the entire interval. -/
lemma row_equalizer (n : ℕ) {t : ℝ} (hl : q (n + 1) ≤ t) (hu : t ≤ q n) :
    ∃ μ : MixedAction A, ∀ c : B, (∫ a, H t a c ∂μ.val) = -(t / 2) * loss n t := by
  obtain ⟨α, β, ha, hb, hs, hbal, hcost⟩ := path_funding n hl hu
  let w := 1 - (α * ((n : ℝ) + 2) + β * ((n : ℝ) + 1))
  have hw : 0 ≤ w := sub_nonneg.mpr hcost
  have hp := weights_path (n + 1)
  rw [Nat.cast_succ, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hp
  have hW := ((hp.scale ha).add ((weights_path n).scale hb)).add
    ((Weights.point idle).scale hw)
  have hnorm : α * ((n : ℝ) + 2) + β * ((n : ℝ) + 1) + w * 1 = 1 := by
    unfold w
    ring
  rw [hnorm] at hW
  obtain ⟨μ, hμ⟩ := hW.prob
  refine ⟨μ, ?_⟩
  intro c
  rw [hμ (fun a => H t a c)]
  rw [pathSum_H, pathSum_H, idle_H, Nat.cast_succ]
  calc
    _ = (α * ((q (n + 1) - c.2.1.val) * (t - q (n + 1))) +
          β * ((q n - c.2.1.val) * (t - q n))) +
          c.2.2.val * (α + β - t / 2) := by unfold w; ring
    _ = _ := by
      rw [two_returns α β (q (n + 1)) (q n) c.2.1.val t hs hbal, hs]
      unfold loss
      ring

lemma tent_half (b x : ℝ) : tent (b / 2) (x / 2) = tent b x / 2 := by
  have hmin : min (x / 2 - b / 2 / 2) (b / 2 - x / 2) =
      min (x - b / 2) (b - x) / 2 := by
    rcases le_total (x - b / 2) (b - x) with h | h
    · rw [min_eq_left (by linarith : x / 2 - b / 2 / 2 ≤ b / 2 - x / 2),
        min_eq_left h]
      ring
    · rw [min_eq_right (by linarith : b / 2 - x / 2 ≤ x / 2 - b / 2 / 2),
        min_eq_right h]
      ring
  unfold tent
  rw [hmin]
  rcases le_total 0 (min (x - b / 2) (b - x)) with h | h
  · rw [max_eq_right (div_nonneg h (by norm_num : (0 : ℝ) ≤ 2)), max_eq_right h]
  · rw [max_eq_left (by linarith : min (x - b / 2) (b - x) / 2 ≤ 0), max_eq_left h]
    ring

lemma tent_one_half {x : ℝ} (hx : x ≤ 1) : tent 1 (x / 2) = 0 := by
  unfold tent
  exact max_eq_left ((min_le_left _ _).trans (by linarith))

lemma tent_zero_parameter {x : ℝ} (hx : 0 ≤ x) : tent 0 x = 0 := by
  unfold tent
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

def tentTotal (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, tent (q k) x

lemma tentTotal_succ (n : ℕ) (x : ℝ) :
    tentTotal (n + 1) x = tentTotal n x + tent (q n) x := by
  unfold tentTotal
  rw [Finset.sum_range_succ]

lemma tentTotal_nonneg (n : ℕ) (x : ℝ) : 0 ≤ tentTotal n x :=
  Finset.sum_nonneg (fun _ _ => tent_nonneg _ _)

lemma tentTotal_half (n : ℕ) {x : ℝ} (hx : x ≤ 1) :
    tentTotal (n + 1) (x / 2) = tentTotal n x / 2 := by
  induction n with
  | zero => simp [tentTotal, tent_one_half hx]
  | succ n ih =>
    rw [tentTotal_succ (n + 1), ih, tentTotal_succ n x, q_succ, tent_half]
    ring

lemma tentTotal_contract (n : ℕ) {x : ℝ} (hx : x ≤ 1) :
    tentTotal (n + 1) (x / 2) ≤ tentTotal (n + 1) x := by
  rw [tentTotal_half n hx, tentTotal_succ]
  linarith [tentTotal_nonneg n x, tent_nonneg (q n) x]

lemma quadratic_tent (l u x : ℝ) (hl : 0 ≤ l) (hu : u = 2 * l) :
    (x - l) * (u - x) ≤ l * tent u x := by
  have hn := mul_nonneg hl (tent_nonneg u x)
  rcases le_total x l with hxl | hlx
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxl)
      (sub_nonneg.mpr (by linarith : x ≤ u))).trans hn
  rcases le_total u x with hux | hxu
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlx)
      (sub_nonpos.mpr hux)).trans hn
  have ht : tent u x = min (x - l) (u - x) := by
    unfold tent
    rw [show u / 2 = l by linarith,
      max_eq_right (le_min (sub_nonneg.mpr hlx) (sub_nonneg.mpr hxu))]
  rw [ht]
  rcases le_total (x - l) (u - x) with h | h
  · rw [min_eq_left h, mul_comm l]
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hlx)
  · rw [min_eq_right h]
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hxu)

lemma tentTotal_dominates (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 1) * ((x - q (n + 1)) * (q n - x)) ≤ tentTotal (n + 1) x := by
  have hm := q_mass (n + 1)
  rw [Nat.cast_succ] at hm
  have hcost : ((n : ℝ) + 1) * q (n + 1) ≤ 1 := by
    linarith [q_pos (n + 1)]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hq := quadratic_tent (q (n + 1)) (q n) x (q_pos (n + 1)).le
    (by rw [q_succ]; ring)
  calc
    _ ≤ ((n : ℝ) + 1) * (q (n + 1) * tent (q n) x) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    _ ≤ tent (q n) x := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (tent_nonneg _ _) hcost
    _ ≤ tentTotal (n + 1) x := by
      rw [tentTotal_succ]
      exact le_add_of_nonneg_left (tentTotal_nonneg n x)

def columnAt (y p : Coord) (k : ℕ) : B := (⟨q k, q_mem k⟩, y, p)

lemma column_total (n : ℕ) (t : ℝ) (a : A) (y p : Coord) :
    (∑ k ∈ Finset.range n, H t a (columnAt y p k)) =
      (1 - a.2.val) * tentTotal n (a.1.val / 2) - tentTotal n a.1.val +
      (n : ℝ) * (a.2.val * (a.1.val - y.val) * (t - a.1.val) +
        p.val * (a.2.val - t / 2)) := by
  induction n with
  | zero => simp [tentTotal]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, tentTotal_succ, tentTotal_succ, Nat.cast_succ]
    simp only [H, columnAt]
    ring

lemma column_estimate (n : ℕ) (t : ℝ) (a : A) (y p : Coord)
    (hy : y.val = q (n + 1) + q n - t) (hp : p.val = loss n t) :
    (∑ k ∈ Finset.range (n + 1), H t a (columnAt y p k)) ≤
      ((n : ℝ) + 1) * (-(t / 2) * loss n t) := by
  rw [column_total, Nat.cast_succ, hy, hp]
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a.2.property.2)
    (sub_nonpos.mpr (tentTotal_contract n a.1.property.2))
  have h₂ := mul_nonpos_of_nonneg_of_nonpos a.2.property.1
    (sub_nonpos.mpr (tentTotal_dominates n a.1.val))
  calc
    _ = ((n : ℝ) + 1) * (-(t / 2) * loss n t) +
        (1 - a.2.val) * (tentTotal (n + 1) (a.1.val / 2) - tentTotal (n + 1) a.1.val) +
        a.2.val * (((n : ℝ) + 1) * ((a.1.val - q (n + 1)) * (q n - a.1.val)) -
          tentTotal (n + 1) a.1.val) := by unfold loss; ring
    _ ≤ _ := by linarith only [h₁, h₂]

/-- The minimizing probability is uniform over the first n+1 tent parameters. -/
lemma column_guarantee (n : ℕ) {t : ℝ} (hl : q (n + 1) ≤ t) (hu : t ≤ q n) :
    ∃ ν : MixedAction B, ∀ a : A, (∫ c, H t a c ∂ν.val) ≤ -(t / 2) * loss n t := by
  have hy : q (n + 1) + q n - t ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [(q_mem (n + 1)).1, (q_mem n).2]
  have hp : loss n t ∈ Set.Icc (0 : ℝ) 1 := by
    unfold loss
    apply box_mul
    · exact ⟨sub_nonneg.mpr hl, by linarith [(q_mem n).2, (q_mem (n + 1)).1]⟩
    · exact ⟨sub_nonneg.mpr hu, by linarith [(q_mem n).2, (q_mem (n + 1)).1]⟩
  let y : Coord := ⟨q (n + 1) + q n - t, hy⟩
  let p : Coord := ⟨loss n t, hp⟩
  have hn : 0 < (n : ℝ) + 1 := by
    have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hw := (Weights.sum_range (columnAt y p) (n + 1)).scale (inv_pos.mpr hn).le
  rw [Nat.cast_succ, inv_mul_cancel₀ hn.ne'] at hw
  obtain ⟨ν, hν⟩ := hw.prob
  refine ⟨ν, ?_⟩
  intro a
  rw [hν (fun c => H t a c)]
  have he := mul_le_mul_of_nonneg_left (column_estimate n t a y p rfl rfl)
    (inv_pos.mpr hn).le
  rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul] at he
  exact he

lemma secures_interval (n : ℕ) {t : ℝ} (hl : q (n + 1) ≤ t) (hu : t ≤ q n) :
    Secures t (-(t / 2) * loss n t) := by
  obtain ⟨μ, hμ⟩ := row_equalizer n hl hu
  exact ⟨⟨μ, fun c => (hμ c).ge⟩, column_guarantee n hl hu⟩

lemma secures_nonpos {t : ℝ} (ht : t ≤ 0) : Secures t 0 := by
  refine secures_pure idle (lo, lo, lo) ?_ ?_
  · intro c
    rw [idle_H]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr c.2.2.property.1) ht) (by norm_num)
  · intro a
    have hx := a.1.property.1
    have hh : 0 ≤ a.1.val / 2 := div_nonneg hx (by norm_num)
    simp only [H, lo, tent_zero_parameter hx, tent_zero_parameter hh,
      mul_zero, sub_zero, zero_mul, add_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg a.2.property.1 hx)
      (sub_nonpos.mpr (ht.trans hx))

lemma secures_large {t : ℝ} (ht : 1 ≤ t) : Secures t (min 0 (1 - t / 2)) := by
  have hrow : ∀ c : B, min 0 (1 - t / 2) ≤ H t (hi, hi) c := by
    intro c
    simp only [H, hi, sub_self, zero_mul, tent_at_one c.1.property.2,
      zero_add, one_mul]
    have hterm := mul_nonneg (sub_nonneg.mpr c.2.1.property.2) (sub_nonneg.mpr ht)
    refine le_trans ?_ (le_add_of_nonneg_left hterm)
    rcases le_total 0 (1 - t / 2) with h | h
    · exact (min_le_left _ _).trans (mul_nonneg c.2.2.property.1 h)
    · refine (min_le_right _ _).trans ?_
      have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr c.2.2.property.2) h
      linarith only [hh]
  have hcol : ∀ (p : Coord) (a : A), H t a (lo, hi, p) ≤ p.val * (1 - t / 2) := by
    intro p a
    have hx := a.1.property.1
    have hh : 0 ≤ a.1.val / 2 := div_nonneg hx (by norm_num)
    simp only [H, lo, hi, tent_zero_parameter hx, tent_zero_parameter hh,
      mul_zero, sub_zero, zero_add]
    have h₁ := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos a.2.property.1 (sub_nonpos.mpr a.1.property.2))
      (sub_nonneg.mpr (a.1.property.2.trans ht))
    have h₂ := mul_le_mul_of_nonneg_left
      (show a.2.val - t / 2 ≤ 1 - t / 2 by linarith [a.2.property.2]) p.property.1
    linarith only [h₁, h₂]
  rcases le_total 0 (1 - t / 2) with h | h
  · refine secures_pure (hi, hi) (lo, hi, lo) hrow ?_
    intro a
    simpa only [lo, zero_mul, min_eq_left h] using hcol lo a
  · refine secures_pure (hi, hi) (lo, hi, hi) hrow ?_
    intro a
    simpa only [hi, one_mul, min_eq_right h] using hcol hi a

lemma covering_interval {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    ∃ n : ℕ, q (n + 1) ≤ t ∧ t ≤ q n := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / t)
  have hlt : 1 < (m : ℝ) * t := (div_lt_iff₀ ht).mp hm
  have hsmall : q m < t := by
    by_contra h
    have hle := mul_le_mul_of_nonneg_left (le_of_not_gt h)
      (show 0 ≤ (m : ℝ) from Nat.cast_nonneg m)
    linarith only [hle, hlt, q_mass m, q_pos m]
  clear hm hlt
  induction m with
  | zero =>
    rw [q_zero] at hsmall
    exact False.elim ((not_lt_of_ge ht₁) hsmall)
  | succ m ih =>
    rcases le_or_gt t (q m) with h | h
    · exact ⟨m, hsmall.le, h⟩
    · exact ih h

lemma exists_secures (t : ℝ) : ∃ z : ℝ, Secures t z := by
  rcases le_or_gt t 0 with h | h
  · exact ⟨0, secures_nonpos h⟩
  rcases le_total 1 t with hu | hu
  · exact ⟨_, secures_large hu⟩
  obtain ⟨n, hl, hn⟩ := covering_interval h hu
  exact ⟨_, secures_interval n hl hn⟩

lemma secures_dyadic (n : ℕ) : Secures (q n) 0 := by
  have hl : q (n + 1) ≤ q n := by rw [q_succ]; linarith [q_pos n]
  simpa [loss] using secures_interval n hl le_rfl

lemma interval_strict_loss (n : ℕ) {t : ℝ} (hl : q (n + 1) < t) (hu : t < q n) :
    -(t / 2) * loss n t < 0 := by
  have ht : 0 < t := (q_pos (n + 1)).trans hl
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos ht (by norm_num)))
    (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu))



/-- Expected auxiliary payoff under independent, unrestricted probability measures. -/
def auxiliaryMixed (t : ℝ) (μ : MixedAction A) (ν : MixedAction B) : ℝ :=
  ∫ ac : A × B, H t ac.1 ac.2 ∂(μ.val.prod ν.val)

lemma integrable_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const (μ := μ) C).mono' hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x => hC x (Set.mem_univ x))

lemma integrable_H (t : ℝ) (μ : MixedAction A) (ν : MixedAction B) :
    Integrable (fun ac : A × B => H t ac.1 ac.2) (μ.val.prod ν.val) := by
  exact integrable_continuous_compact (continuous_H t)

section CompactExpectations

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
  [CompactSpace X] [CompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  {f : X × Y → ℝ}

lemma mean_slice_integrable (ν : MixedAction Y) (hf : Continuous f) (x : X) :
    Integrable (fun y : Y => f (x, y)) ν.val := by
  have hc : Continuous (fun y : Y => f (x, y)) :=
    hf.comp (show Continuous (fun y : Y => (x, y)) by fun_prop)
  exact integrable_continuous_compact hc

lemma continuous_mean (ν : MixedAction Y) (hf : Continuous f) :
    Continuous (fun x : X => ∫ y, f (x, y) ∂ν.val) := by
  have hu := CompactSpace.uniformContinuous_of_continuous hf
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro d hd
  have hb (y : Y) : |f (d, y) - f (x, y)| < ε / 2 := by
    have hdist : dist (d, y) (x, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hd
    have he : dist (f (d, y)) (f (x, y)) < ε / 2 := hnear hdist
    rwa [Real.dist_eq] at he
  have hi := mean_slice_integrable ν hf
  have hj : Integrable (fun y : Y => f (d, y) - f (x, y)) ν.val :=
    (hi d).sub (hi x)
  rw [Real.dist_eq, ← integral_sub (hi d) (hi x)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply abs_le.mpr
  constructor
  · have hl : (fun _ : Y => -(ε / 2)) ≤ (fun y : Y => f (d, y) - f (x, y)) :=
      fun y => (abs_lt.mp (hb y)).1.le
    simpa using integral_mono (integrable_const (-(ε / 2))) hj hl
  · have hr : (fun y : Y => f (d, y) - f (x, y)) ≤ (fun _ : Y => ε / 2) :=
      fun y => (abs_lt.mp (hb y)).2.le
    simpa using integral_mono hj (integrable_const (ε / 2)) hr

lemma continuous_mean_swap (μ : MixedAction X) (hf : Continuous f) :
    Continuous (fun y : Y => ∫ x, f (x, y) ∂μ.val) := by
  have hs : Continuous (fun p : Y × X => f (p.2, p.1)) :=
    hf.comp (show Continuous (fun p : Y × X => (p.2, p.1)) by fun_prop)
  exact continuous_mean μ hs

/-- Tonelli's formula specialized to continuous nonnegative real payoffs. -/
lemma compact_expectation_nonneg (μ : MixedAction X) (ν : MixedAction Y)
    (hf : Continuous f) (hn : ∀ p, 0 ≤ f p) :
    (∫ p, f p ∂(μ.val.prod ν.val)) = ∫ x, ∫ y, f (x, y) ∂ν.val ∂μ.val := by
  have hm : Measurable (fun p => ENNReal.ofReal (f p)) :=
    hf.measurable.ennreal_ofReal
  have hL : (∫ p, f p ∂(μ.val.prod ν.val)) =
      (∫⁻ p, ENNReal.ofReal (f p) ∂(μ.val.prod ν.val)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
      hf.aestronglyMeasurable
  have ht : (∫⁻ p, ENNReal.ofReal (f p) ∂(μ.val.prod ν.val)) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν.val ∂μ.val := by
    exact lintegral_prod _ hm.aemeasurable
  have hi (x : X) : (∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν.val) =
      ENNReal.ofReal (∫ y, f (x, y) ∂ν.val) := by
    exact (ofReal_integral_eq_lintegral_ofReal (mean_slice_integrable ν hf x)
      (Filter.Eventually.of_forall (fun y => hn (x, y)))).symm
  have hpos (x : X) : 0 ≤ ∫ y, f (x, y) ∂ν.val :=
    integral_nonneg (fun y => hn (x, y))
  rw [hL, ht]
  simp only [hi]
  exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hpos)
    (continuous_mean ν hf).aestronglyMeasurable).symm

/-- A constant shift reduces bounded signed payoffs to nonnegative ones. -/
lemma compact_expectation (μ : MixedAction X) (ν : MixedAction Y)
    (hf : Continuous f) :
    (∫ p, f p ∂(μ.val.prod ν.val)) = ∫ x, ∫ y, f (x, y) ∂ν.val ∂μ.val := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hn (p : X × Y) : 0 ≤ f p + C := by
    have hb : |f p| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC p (Set.mem_univ p)
    linarith only [(abs_le.mp hb).1]
  have hc : Continuous (fun p => f p + C) := hf.add continuous_const
  have he := compact_expectation_nonneg μ ν hc hn
  have hadd (x : X) : (∫ y, f (x, y) + C ∂ν.val) =
      (∫ y, f (x, y) ∂ν.val) + C := by
    rw [integral_add (mean_slice_integrable ν hf x) (integrable_const C)]
    simp
  have hi : Integrable f (μ.val.prod ν.val) := integrable_continuous_compact hf
  have hj : Integrable (fun x : X => ∫ y, f (x, y) ∂ν.val) μ.val :=
    integrable_continuous_compact (continuous_mean ν hf)
  simp only [hadd] at he
  rw [integral_add hi (integrable_const C), integral_add hj (integrable_const C)] at he
  simpa using he

lemma compact_expectation_rev (μ : MixedAction X) (ν : MixedAction Y)
    (hf : Continuous f) :
    (∫ p, f p ∂(μ.val.prod ν.val)) = ∫ y, ∫ x, f (x, y) ∂μ.val ∂ν.val := by
  have hc : Continuous (fun p : Y × X => f (p.2, p.1)) :=
    hf.comp (show Continuous (fun p : Y × X => (p.2, p.1)) by fun_prop)
  have he := compact_expectation ν μ hc
  have hs : (μ.val.prod ν.val).map (Prod.swap : X × Y → Y × X) =
      ν.val.prod μ.val := by
    rw [Measure.prod_swap]
  have hm : Measurable (Prod.swap : X × Y → Y × X) := measurable_swap
  rw [← hs, integral_map hm.aemeasurable hc.aestronglyMeasurable] at he
  exact he

end CompactExpectations

lemma auxiliary_lower {t z : ℝ} {μ : MixedAction A}
    (h : ∀ c : B, z ≤ ∫ a, H t a c ∂μ.val) (ν : MixedAction B) :
    z ≤ auxiliaryMixed t μ ν := by
  unfold auxiliaryMixed
  rw [compact_expectation_rev μ ν (continuous_H t)]
  have hj : Integrable (fun c : B => ∫ a, H t a c ∂μ.val) ν.val :=
    integrable_continuous_compact (continuous_mean_swap μ (continuous_H t))
  simpa using integral_mono (integrable_const z) hj h

lemma auxiliary_upper {t z : ℝ} {ν : MixedAction B}
    (h : ∀ a : A, (∫ c, H t a c ∂ν.val) ≤ z) (μ : MixedAction A) :
    auxiliaryMixed t μ ν ≤ z := by
  unfold auxiliaryMixed
  rw [compact_expectation μ ν (continuous_H t)]
  have hj : Integrable (fun a : A => ∫ c, H t a c ∂ν.val) μ.val :=
    integrable_continuous_compact (continuous_mean ν (continuous_H t))
  simpa using integral_mono hj (integrable_const z) h

lemma mixed_eq (s : State) (v : V) (μ : MixedAction A) (ν : MixedAction B) :
    mixed s v μ ν = baseline v +
      (if s = 0 then auxiliaryMixed (v 1 - v 0) μ ν / 6 else 0) := by
  have hi := integrable_H (v 1 - v 0) μ ν
  unfold mixed auxiliaryMixed
  simp only [stage_eq]
  by_cases hs : s = 0
  · simp only [ite_eq_left hs, div_eq_mul_inv]
    rw [integral_add (integrable_const (baseline v)) (hi.mul_const (6 : ℝ)⁻¹),
      integral_mul_const]
    simp
  · simp [hs]

/-- Fubini lifts both pure-deviation guarantees to the mixed stage game. -/
lemma Secures.isValue {v : V} {z : ℝ} (h : Secures (v 1 - v 0) z) (s : State) :
    IsValue s v (baseline v + (if s = 0 then z / 6 else 0)) := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := h
  constructor
  · refine ⟨μ, ?_⟩
    intro d
    rw [mixed_eq]
    by_cases hs : s = 0
    · simp only [ite_eq_left hs]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (auxiliary_lower hμ d) (by norm_num))
    · simp [hs]
  · refine ⟨ν, ?_⟩
    intro e
    rw [mixed_eq]
    by_cases hs : s = 0
    · simp only [ite_eq_left hs]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (auxiliary_upper hν e) (by norm_num))
    · simp [hs]

lemma exists_shapley : ∃ T : V → V, IsShapley T := by
  let z : V → ℝ := fun v => (exists_secures (v 1 - v 0)).choose
  have hz : ∀ v : V, Secures (v 1 - v 0) (z v) :=
    fun v => (exists_secures (v 1 - v 0)).choose_spec
  refine ⟨fun v s => baseline v + (if s = 0 then z v / 6 else 0), ?_⟩
  intro v s
  exact Secures.isValue (v := v) (hz v) s

lemma IsShapley.unique {T U : V → V} (hT : IsShapley T) (hU : IsShapley U) :
    T = U := by
  funext v s
  exact (hT v s).unique (hU v s)

lemma IsShapley.eval {T : V → V} (hT : IsShapley T) (v : V) {z : ℝ}
    (hz : Secures (v 1 - v 0) z) (s : State) :
    T v s = baseline v + (if s = 0 then z / 6 else 0) :=
  (hT v s).unique (Secures.isValue (v := v) hz s)

/-- The literal attained max-min, including existence of a minimum for each row mixture. -/
def IsMaxMin (s : State) (v : V) (z : ℝ) : Prop :=
  ∃ w : MixedAction A → ℝ,
    (∀ μ, IsLeast (Set.range (mixed s v μ)) (w μ)) ∧ IsGreatest (Set.range w) z

def IsMaxMinOperator (T : V → V) : Prop := ∀ v s, IsMaxMin s v (T v s)

lemma continuous_stage (s : State) (v : V) :
    Continuous (fun ac : A × B => stage s v ac.1 ac.2) := by
  by_cases hs : s = 0
  · simp only [stage_eq, ite_eq_left hs]
    exact continuous_const.add ((continuous_H (v 1 - v 0)).div_const 6)
  · simp only [stage_eq, ite_eq_right hs, add_zero]
    exact continuous_const

def againstColumn (s : State) (v : V) (μ : MixedAction A) (c : B) : ℝ :=
  ∫ a, stage s v a c ∂μ.val

lemma continuous_againstColumn (s : State) (v : V) (μ : MixedAction A) :
    Continuous (againstColumn s v μ) := by
  exact continuous_mean_swap μ (continuous_stage s v)

lemma mixed_by_column (s : State) (v : V) (μ : MixedAction A) (ν : MixedAction B) :
    mixed s v μ ν = ∫ c, againstColumn s v μ c ∂ν.val := by
  unfold mixed againstColumn
  exact compact_expectation_rev μ ν (continuous_stage s v)

lemma exists_minimum (s : State) (v : V) (μ : MixedAction A) :
    ∃ w : ℝ, IsLeast (Set.range (mixed s v μ)) w := by
  have hc := continuous_againstColumn s v μ
  have hne : (Set.univ : Set B).Nonempty := ⟨(lo, lo, lo), Set.mem_univ _⟩
  obtain ⟨c, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hc.continuousOn
  obtain ⟨ν, hν⟩ := (Weights.point c).prob
  refine ⟨againstColumn s v μ c, ⟨ν, ?_⟩, ?_⟩
  · rw [mixed_by_column]
    exact hν (againstColumn s v μ)
  · rintro _ ⟨d, rfl⟩
    rw [mixed_by_column]
    have hi : Integrable (againstColumn s v μ) d.val := by
      exact integrable_continuous_compact hc
    have hp : (fun _ : B => againstColumn s v μ c) ≤ againstColumn s v μ :=
      fun e => hmin (Set.mem_univ e)
    simpa using integral_mono (integrable_const (againstColumn s v μ c)) hi hp

lemma IsValue.isMaxMin {s : State} {v : V} {z : ℝ} (hz : IsValue s v z) :
    IsMaxMin s v z := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := hz
  let w : MixedAction A → ℝ := fun e => (exists_minimum s v e).choose
  have hw : ∀ e, IsLeast (Set.range (mixed s v e)) (w e) :=
    fun e => (exists_minimum s v e).choose_spec
  have hup : ∀ e, w e ≤ z := by
    intro e
    have hm : mixed s v e ν ∈ Set.range (mixed s v e) := ⟨ν, rfl⟩
    exact ((hw e).2 hm).trans (hν e)
  refine ⟨w, hw, ⟨μ, le_antisymm (hup μ) ?_⟩, ?_⟩
  · obtain ⟨d, hd⟩ := (hw μ).1
    exact (hμ d).trans hd.le
  · rintro _ ⟨e, rfl⟩
    exact hup e

lemma IsMaxMin.unique {s : State} {v : V} {z z' : ℝ} (hz : IsMaxMin s v z)
    (hz' : IsMaxMin s v z') : z = z' := by
  obtain ⟨w, hw, hm⟩ := hz
  obtain ⟨w', hw', hm'⟩ := hz'
  have he : w = w' := funext (fun μ => (hw μ).unique (hw' μ))
  subst w'
  exact hm.unique hm'

lemma maxMinOperator_iff (T : V → V) : IsMaxMinOperator T ↔ IsShapley T := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := exists_shapley
    intro v s
    rw [(h v s).unique (hU v s).isMaxMin]
    exact hU v s
  · exact fun h v s => (h v s).isMaxMin

/-- The slice uses every real continuation difference, independently of game histories. -/
def axis (t : ℝ) : V := fun s => if s = 0 then 0 else t

@[simp] lemma axis_zero (t : ℝ) : axis t 0 = 0 := by simp [axis]
@[simp] lemma axis_one (t : ℝ) : axis t 1 = t := by simp [axis]

lemma IsShapley.axis_gap {T : V → V} (hT : IsShapley T) {t z : ℝ}
    (hz : Secures t z) : T (axis t) 0 - T (axis t) 1 = z / 6 := by
  have h : Secures (axis t 1 - axis t 0) z := by simpa using hz
  rw [hT.eval (axis t) h 0, hT.eval (axis t) h 1]
  simp

lemma IsShapley.coincidence_iff {T : V → V} (hT : IsShapley T) (t : ℝ) :
    (0 < t ∧ t ≤ 1 ∧ T (axis t) 0 = T (axis t) 1) ↔ t ∈ Set.range q := by
  constructor
  · rintro ⟨ht, ht₁, he⟩
    obtain ⟨n, hl, hu⟩ := covering_interval ht ht₁
    rcases eq_or_lt_of_le hl with h | h
    · exact ⟨n + 1, h⟩
    rcases eq_or_lt_of_le hu with h' | h'
    · exact ⟨n, h'.symm⟩
    have hg := hT.axis_gap (secures_interval n hl hu)
    have hn := interval_strict_loss n h h'
    exfalso
    linarith only [hg, hn, he]
  · rintro ⟨n, rfl⟩
    refine ⟨q_pos n, (q_mem n).2, ?_⟩
    have hg := hT.axis_gap (secures_dyadic n)
    linarith only [hg]

lemma q_strictAnti : StrictAnti q := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [q_succ]
  linarith [q_pos n]

lemma gap_not_dyadic (n : ℕ) {t : ℝ} (hl : q (n + 1) < t) (hu : t < q n) :
    t ∉ Set.range q := by
  rintro ⟨m, rfl⟩
  rcases le_or_gt m n with h | h
  · exact (not_lt_of_ge (q_strictAnti.antitone h)) hu
  · exact (not_lt_of_ge (q_strictAnti.antitone (Nat.succ_le_of_lt h))) hl

/-- A finite union of order-convex subsets of the real line, including singletons. -/
def FiniteIntervals (X : Set ℝ) : Prop :=
  ∃ F : Set (Set ℝ), F.Finite ∧
    (∀ I ∈ F, ∀ a ∈ I, ∀ b ∈ I, ∀ t : ℝ, a ≤ t → t ≤ b → t ∈ I) ∧
    ∀ t : ℝ, t ∈ X ↔ ∃ I ∈ F, t ∈ I

lemma dyadic_not_finiteIntervals : ¬ FiniteIntervals (Set.range q) := by
  rintro ⟨F, hfin, hconv, hcover⟩
  have hex : ∀ n : ℕ, ∃ I ∈ F, q n ∈ I :=
    fun n => (hcover (q n)).mp ⟨n, rfl⟩
  let f : ℕ → Set ℝ := fun n => (hex n).choose
  have hf : ∀ n, f n ∈ F ∧ q n ∈ f n := fun n => (hex n).choose_spec
  have hne : ∀ n m : ℕ, n < m → f n ≠ f m := by
    intro n m hnm he
    have hm := (hf m).2
    rw [← he] at hm
    let t := (q n + q (n + 1)) / 2
    have hd : q (n + 1) < q n := q_strictAnti (Nat.lt_succ_self n)
    have hl : q (n + 1) < t := by unfold t; linarith only [hd]
    have hu : t < q n := by unfold t; linarith only [hd]
    have hmt : q m ≤ t := (q_strictAnti.antitone (Nat.succ_le_of_lt hnm)).trans hl.le
    have ht := hconv (f n) (hf n).1 (q m) hm (q n) (hf n).2 t hmt hu.le
    exact gap_not_dyadic n hl hu ((hcover t).mpr ⟨f n, (hf n).1, ht⟩)
  have hinj : Function.Injective f := by
    intro n m he
    rcases lt_trichotomy n m with h | h | h
    · exact False.elim (hne n m h he)
    · exact h
    · exact False.elim (hne m n h he.symm)
  apply Set.infinite_range_of_injective hinj
  apply hfin.subset
  rintro _ ⟨n, rfl⟩
  exact (hf n).1

/-- Polynomial terms with arbitrary real parameters, on finite tuples of variables. -/
inductive RealTerm {ι : Type} : ((ι → ℝ) → ℝ) → Prop where
  | coord (i : ι) : RealTerm (fun x : ι → ℝ => x i)
  | param (r : ℝ) : RealTerm (fun _ : ι → ℝ => r)
  | add {f g : (ι → ℝ) → ℝ} (hf : RealTerm f) (hg : RealTerm g) :
      RealTerm (fun x => f x + g x)
  | sub {f g : (ι → ℝ) → ℝ} (hf : RealTerm f) (hg : RealTerm g) :
      RealTerm (fun x => f x - g x)
  | mul {f g : (ι → ℝ) → ℝ} (hf : RealTerm f) (hg : RealTerm g) :
      RealTerm (fun x => f x * g x)

def newVar {ι : Type} (x : ι → ℝ) (z : ℝ) : Option ι → ℝ
  | none => z
  | some i => x i

/-- Extensional presentation of a real ordered-field expansion by its definable
relations in all finite arities. Parameters, Boolean operations, polynomial
substitution and existential projection are included. -/
structure RealExpansion where
  Defines : ∀ {ι : Type} [Finite ι], ((ι → ℝ) → Prop) → Prop
  atom_le : ∀ {ι : Type} [Finite ι] {f g : (ι → ℝ) → ℝ},
    RealTerm f → RealTerm g → Defines (fun x => f x ≤ g x)
  inter : ∀ {ι : Type} [Finite ι] {P Q : (ι → ℝ) → Prop},
    Defines P → Defines Q → Defines (fun x => P x ∧ Q x)
  compl : ∀ {ι : Type} [Finite ι] {P : (ι → ℝ) → Prop},
    Defines P → Defines (fun x => ¬ P x)
  pullback : ∀ {ι κ : Type} [Finite ι] [Finite κ] {P : (ι → ℝ) → Prop}
    (f : (κ → ℝ) → ι → ℝ), Defines P → (∀ i, RealTerm (fun x => f x i)) →
      Defines (fun x => P (f x))
  project : ∀ {ι : Type} [Finite ι] {P : (Option ι → ℝ) → Prop},
    Defines P → Defines (fun x : ι → ℝ => ∃ z : ℝ, P (newVar x z))

def RealExpansion.OMinimal (R : RealExpansion) : Prop :=
  ∀ P : (Unit → ℝ) → Prop, R.Defines P → FiniteIntervals {t : ℝ | P (fun _ => t)}

def RealExpansion.Extends (R S : RealExpansion) : Prop :=
  ∀ {ι : Type} [Finite ι] {P : (ι → ℝ) → Prop}, S.Defines P → R.Defines P

/-- False indexes the continuation coordinates and true indexes the output coordinates. -/
def operatorGraph (T : V → V) (w : Bool × State → ℝ) : Prop :=
  ∀ s, T (fun j => w (false, j)) s = w (true, s)

def graphProbe (u : Option Unit → ℝ) (i : Bool × State) : ℝ :=
  if i.1 then u none else axis (u (some ())) i.2

lemma graphProbe_term (i : Bool × State) :
    RealTerm (fun u : Option Unit → ℝ => graphProbe u i) := by
  rcases i with ⟨b, s⟩
  cases b
  · change RealTerm (fun u : Option Unit → ℝ => axis (u (some ())) s)
    by_cases hs : s = 0
    · simp only [axis, ite_eq_left hs]
      exact RealTerm.param 0
    · simp only [axis, ite_eq_right hs]
      exact RealTerm.coord (some ())
  · exact RealTerm.coord none

lemma graphProbe_iff (T : V → V) (t : ℝ) :
    (∃ z : ℝ, operatorGraph T (graphProbe (newVar (fun _ : Unit => t) z))) ↔
      T (axis t) 0 = T (axis t) 1 := by
  change (∃ z : ℝ, ∀ s, T (axis t) s = z) ↔ _
  constructor
  · rintro ⟨z, hz⟩
    exact (hz 0).trans (hz 1).symm
  · intro h
    refine ⟨T (axis t) 1, ?_⟩
    rw [Fin.forall_fin_two]
    exact ⟨h, rfl⟩

/-- The graph test excludes even expansions chosen after the game and operator. -/
lemma graph_impossible {T : V → V} (hT : IsMaxMinOperator T)
    (R : RealExpansion) (hR : R.OMinimal) : ¬ R.Defines (operatorGraph T) := by
  intro hG
  have hs := (maxMinOperator_iff T).mp hT
  have hp := R.project (R.pullback graphProbe hG graphProbe_term)
  have hl : R.Defines (fun x : Unit → ℝ => ¬ x () ≤ 0) :=
    R.compl (R.atom_le (RealTerm.coord ()) (RealTerm.param 0))
  have hu : R.Defines (fun x : Unit → ℝ => x () ≤ 1) :=
    R.atom_le (RealTerm.coord ()) (RealTerm.param 1)
  have hfin := hR _ (R.inter hl (R.inter hu hp))
  have he : {t : ℝ | (¬ t ≤ 0) ∧ t ≤ 1 ∧
      ∃ z : ℝ, operatorGraph T (graphProbe (newVar (fun _ : Unit => t) z))} =
      Set.range q := by
    ext t
    simp only [Set.mem_ofPred_eq, not_le, graphProbe_iff]
    exact hs.coincidence_iff t
  apply dyadic_not_finiteIntervals
  rw [← he]
  exact hfin








/-- A function can be substituted into a predicate whenever every polynomial
term can be substituted into it. This permits finite case distinctions. -/
def ByTerms (R : RealExpansion) {ι : Type} [Finite ι]
    (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ P : (ι → ℝ) → ℝ → Prop,
    (∀ u : (ι → ℝ) → ℝ, RealTerm u → R.Defines (fun x => P x (u x))) →
      R.Defines (fun x => P x (f x))

namespace ByTerms

variable {ι : Type} [Finite ι] {R : RealExpansion} {f g : (ι → ℝ) → ℝ}

lemma ofTerm (R : RealExpansion) (h : RealTerm f) : ByTerms R f :=
  fun _ H => H f h

lemma coord (R : RealExpansion) (i : ι) : ByTerms R (fun x : ι → ℝ => x i) :=
  ofTerm R (RealTerm.coord i)

lemma const (R : RealExpansion) (c : ℝ) : ByTerms R (fun _ : ι → ℝ => c) :=
  ofTerm R (RealTerm.param c)

lemma combine (hf : ByTerms R f) (hg : ByTerms R g) (op : ℝ → ℝ → ℝ)
    (hop : ∀ u v : (ι → ℝ) → ℝ, RealTerm u → RealTerm v →
      RealTerm (fun x => op (u x) (v x))) :
    ByTerms R (fun x => op (f x) (g x)) := by
  intro P H
  refine hf (fun x r => P x (op r (g x))) ?_
  intro u hu
  refine hg (fun x s => P x (op (u x) s)) ?_
  intro v hv
  exact H _ (hop u v hu hv)

lemma add (hf : ByTerms R f) (hg : ByTerms R g) :
    ByTerms R (fun x => f x + g x) :=
  hf.combine hg (· + ·) (fun _ _ hu hv => RealTerm.add hu hv)

lemma sub (hf : ByTerms R f) (hg : ByTerms R g) :
    ByTerms R (fun x => f x - g x) :=
  hf.combine hg (· - ·) (fun _ _ hu hv => RealTerm.sub hu hv)

lemma mul (hf : ByTerms R f) (hg : ByTerms R g) :
    ByTerms R (fun x => f x * g x) :=
  hf.combine hg (· * ·) (fun _ _ hu hv => RealTerm.mul hu hv)

lemma divConst (hf : ByTerms R f) (c : ℝ) : ByTerms R (fun x => f x / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const R c⁻¹)

lemma le (hf : ByTerms R f) (hg : ByTerms R g) :
    R.Defines (fun x => f x ≤ g x) := by
  refine hf (fun x r => r ≤ g x) ?_
  intro u hu
  refine hg (fun x s => u x ≤ s) ?_
  intro v hv
  exact R.atom_le hu hv

lemma eq (hf : ByTerms R f) (hg : ByTerms R g) :
    R.Defines (fun x => f x = g x) := by
  have he : (fun x => f x = g x) = (fun x => f x ≤ g x ∧ g x ≤ f x) := by
    funext x
    apply propext
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  rw [he]
  exact R.inter (hf.le hg) (hg.le hf)

lemma branch (hf : ByTerms R f) (hg : ByTerms R g) {D : (ι → ℝ) → Prop}
    (hD : R.Defines D) {k : (ι → ℝ) → ℝ}
    (yes : ∀ x, D x → k x = f x) (no : ∀ x, ¬ D x → k x = g x) :
    ByTerms R k := by
  intro P H
  have he : (fun x => P x (k x)) =
      (fun x => (¬ (D x ∧ ¬ P x (f x))) ∧ ¬ (¬ D x ∧ ¬ P x (g x))) := by
    funext x
    by_cases h : D x
    · simp [h, yes x h]
    · simp [h, no x h]
  rw [he]
  exact R.inter (R.compl (R.inter hD (R.compl (hf P H))))
    (R.compl (R.inter (R.compl hD) (R.compl (hg P H))))

lemma min (hf : ByTerms R f) (hg : ByTerms R g) :
    ByTerms R (fun x => min (f x) (g x)) := by
  refine hf.branch hg (hf.le hg) ?_ ?_
  · intro x h
    exact min_eq_left h
  · intro x h
    exact min_eq_right (lt_of_not_ge h).le

lemma max (hf : ByTerms R f) (hg : ByTerms R g) :
    ByTerms R (fun x => max (f x) (g x)) := by
  refine hf.branch hg (hg.le hf) ?_ ?_
  · intro x h
    exact max_eq_left h
  · intro x h
    exact max_eq_right (lt_of_not_ge h).le

lemma unit_mem (hf : ByTerms R f) :
    R.Defines (fun x => f x ∈ Set.Icc (0 : ℝ) 1) :=
  R.inter ((const R 0).le hf) (hf.le (const R 1))

lemma tentFn {b x : (ι → ℝ) → ℝ} (hb : ByTerms R b) (hx : ByTerms R x) :
    ByTerms R (fun w => tent (b w) (x w)) :=
  (const R 0).max ((hx.sub (hb.divConst 2)).min (hb.sub hx))

lemma rawUFn {x r b y p : (ι → ℝ) → ℝ}
    (hx : ByTerms R x) (hr : ByTerms R r) (hb : ByTerms R b)
    (hy : ByTerms R y) (hp : ByTerms R p) :
    ByTerms R (fun w => rawU (x w) (r w) (b w) (y w) (p w)) := by
  have ht := ((const R 1).sub hr).mul (hb.tentFn (hx.divConst 2))
  have hxy := (hr.mul hx).mul (hx.sub hy)
  exact ((ht.sub (hb.tentFn hx)).sub hxy).add (hp.mul hr)

lemma rawSlopeFn {x r y p : (ι → ℝ) → ℝ}
    (hx : ByTerms R x) (hr : ByTerms R r) (hy : ByTerms R y) (hp : ByTerms R p) :
    ByTerms R (fun w => rawSlope (x w) (r w) (y w) (p w)) :=
  (hr.mul (hx.sub hy)).sub (hp.divConst 2)

end ByTerms

/-- The real-coordinate images of the two actual action spaces. -/
def rowCube (w : Fin 2 → ℝ) : Prop :=
  ∃ a : A, w 0 = a.1.val ∧ w 1 = a.2.val

def columnCube (w : Fin 3 → ℝ) : Prop :=
  ∃ c : B, w 0 = c.1.val ∧ w 1 = c.2.1.val ∧ w 2 = c.2.2.val

/-- The coordinates are x, r, b, y, p and the value of the primitive. -/
def primitiveGraph (F : A → B → ℝ) (w : Fin 6 → ℝ) : Prop :=
  ∃ a : A, ∃ c : B, w 0 = a.1.val ∧ w 1 = a.2.val ∧
    w 2 = c.1.val ∧ w 3 = c.2.1.val ∧ w 4 = c.2.2.val ∧ w 5 = F a c

namespace RealExpansion

lemma unitCoord (R : RealExpansion) (n : ℕ) (i : Fin n) :
    R.Defines (fun w : Fin n → ℝ => w i ∈ Set.Icc (0 : ℝ) 1) :=
  (ByTerms.coord R i).unit_mem

lemma defines_rowCube (R : RealExpansion) : R.Defines rowCube := by
  have he : rowCube = (fun w : Fin 2 → ℝ =>
      w 0 ∈ Set.Icc (0 : ℝ) 1 ∧ w 1 ∈ Set.Icc (0 : ℝ) 1) := by
    funext w
    apply propext
    constructor
    · rintro ⟨a, h0, h1⟩
      rw [h0, h1]
      exact ⟨a.1.property, a.2.property⟩
    · rintro ⟨h0, h1⟩
      exact ⟨(⟨w 0, h0⟩, ⟨w 1, h1⟩), rfl, rfl⟩
  rw [he]
  exact R.inter (R.unitCoord 2 0) (R.unitCoord 2 1)

lemma defines_columnCube (R : RealExpansion) : R.Defines columnCube := by
  have he : columnCube = (fun w : Fin 3 → ℝ =>
      w 0 ∈ Set.Icc (0 : ℝ) 1 ∧ w 1 ∈ Set.Icc (0 : ℝ) 1 ∧
      w 2 ∈ Set.Icc (0 : ℝ) 1) := by
    funext w
    apply propext
    constructor
    · rintro ⟨c, h0, h1, h2⟩
      rw [h0, h1, h2]
      exact ⟨c.1.property, c.2.1.property, c.2.2.property⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨(⟨w 0, h0⟩, ⟨w 1, h1⟩, ⟨w 2, h2⟩), rfl, rfl, rfl⟩
  rw [he]
  exact R.inter (R.unitCoord 3 0) (R.inter (R.unitCoord 3 1) (R.unitCoord 3 2))

lemma defines_primitive (R : RealExpansion) (F : A → B → ℝ)
    (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ a : A, ∀ c : B,
      F a c = G a.1.val a.2.val c.1.val c.2.1.val c.2.2.val)
    (hG : ByTerms R (fun w : Fin 6 → ℝ => G (w 0) (w 1) (w 2) (w 3) (w 4))) :
    R.Defines (primitiveGraph F) := by
  have he : primitiveGraph F = (fun w : Fin 6 → ℝ =>
      w 0 ∈ Set.Icc (0 : ℝ) 1 ∧ w 1 ∈ Set.Icc (0 : ℝ) 1 ∧
      w 2 ∈ Set.Icc (0 : ℝ) 1 ∧ w 3 ∈ Set.Icc (0 : ℝ) 1 ∧
      w 4 ∈ Set.Icc (0 : ℝ) 1 ∧ w 5 = G (w 0) (w 1) (w 2) (w 3) (w 4)) := by
    funext w
    apply propext
    constructor
    · rintro ⟨a, c, h0, h1, h2, h3, h4, h5⟩
      rw [h0, h1, h2, h3, h4, h5]
      exact ⟨a.1.property, a.2.property, c.1.property, c.2.1.property,
        c.2.2.property, hF a c⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      let a : A := (⟨w 0, h0⟩, ⟨w 1, h1⟩)
      let c : B := (⟨w 2, h2⟩, ⟨w 3, h3⟩, ⟨w 4, h4⟩)
      exact ⟨a, c, rfl, rfl, rfl, rfl, rfl, h5.trans (hF a c).symm⟩
  rw [he]
  exact R.inter (R.unitCoord 6 0) (R.inter (R.unitCoord 6 1)
    (R.inter (R.unitCoord 6 2) (R.inter (R.unitCoord 6 3)
      (R.inter (R.unitCoord 6 4) ((ByTerms.coord R (5 : Fin 6)).eq hG)))))

lemma defines_reward (R : RealExpansion) (s : State) :
    R.Defines (primitiveGraph (reward s)) := by
  refine R.defines_primitive (reward s)
    (fun x r b y p => if s = 0 then 1 / 2 + rawU x r b y p / 6 else 1 / 2)
    (fun _ _ => rfl) ?_
  have hv (i : Fin 6) := ByTerms.coord R i
  have hu := ByTerms.rawUFn (hv 0) (hv 1) (hv 2) (hv 3) (hv 4)
  by_cases hs : s = 0
  · simp only [ite_eq_left hs]
    exact (ByTerms.const R (1 / 2)).add (hu.divConst 6)
  · simp only [ite_eq_right hs]
    exact ByTerms.const R (1 / 2)

lemma defines_transition (R : RealExpansion) (s j : State) :
    R.Defines (primitiveGraph (fun a c => transition s a c j)) := by
  refine R.defines_primitive (fun a c => transition s a c j)
    (fun x r _ y p => if s = 0 then
      if j = 0 then 1 / 2 - rawSlope x r y p / 6 else 1 / 2 + rawSlope x r y p / 6
      else 1 / 2) (fun _ _ => rfl) ?_
  have hv (i : Fin 6) := ByTerms.coord R i
  have hh := (ByTerms.rawSlopeFn (hv 0) (hv 1) (hv 3) (hv 4)).divConst 6
  by_cases hs : s = 0
  · by_cases hj : j = 0
    · simp only [ite_eq_left hs, ite_eq_left hj]
      exact (ByTerms.const R (1 / 2)).sub hh
    · simp only [ite_eq_left hs, ite_eq_right hj]
      exact (ByTerms.const R (1 / 2)).add hh
  · simp only [ite_eq_right hs]
    exact ByTerms.const R (1 / 2)

end RealExpansion

/-- All the pilot conditions on the fixed two-state game, with the stronger
numerical bounds on rewards and transition probabilities included. -/
def AdmissibleGame (R : RealExpansion) : Prop :=
  Finite State ∧ Nonempty A ∧ Nonempty B ∧
  IsCompact (Set.univ : Set A) ∧ IsCompact (Set.univ : Set B) ∧
  R.Defines rowCube ∧ R.Defines columnCube ∧
  (∀ s : State, Continuous (fun ac : A × B => reward s ac.1 ac.2)) ∧
  (∀ s j : State, Continuous (fun ac : A × B => transition s ac.1 ac.2 j)) ∧
  (∀ s : State, R.Defines (primitiveGraph (reward s))) ∧
  (∀ s j : State, R.Defines (primitiveGraph (fun a c => transition s a c j))) ∧
  (∀ s a c, reward s a c ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ s a c j, transition s a c j ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) ∧
  (∀ s a c j, 0 ≤ transition s a c j) ∧
  (∀ s a c, ∑ j : State, transition s a c j = 1)

lemma admissible_game (R : RealExpansion) : AdmissibleGame R := by
  refine ⟨inferInstance, ⟨idle⟩, ⟨(lo, lo, lo)⟩, compact_actions.1, compact_actions.2,
    R.defines_rowCube, R.defines_columnCube, continuous_reward, continuous_transition,
    R.defines_reward, R.defines_transition, reward_bounds, transition_bounds, ?_,
    transition_total⟩
  intro s a c j
  exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 4) (transition_bounds s a c j).1

/-- The same primitives work over every base structure. The extension can depend
on the game, and the quantifier over operators still requires its entire graph. -/
lemma counterexample_over (R : RealExpansion) :
    AdmissibleGame R ∧ (∃! T : V → V, IsMaxMinOperator T) ∧
    ¬ (∃ S : RealExpansion, S.Extends R ∧ S.OMinimal ∧
      ∃ T : V → V, IsMaxMinOperator T ∧ S.Defines (operatorGraph T)) := by
  refine ⟨admissible_game R, ?_, ?_⟩
  · obtain ⟨T, hT⟩ := exists_shapley
    refine ⟨T, (maxMinOperator_iff T).mpr hT, ?_⟩
    intro U hU
    exact ((maxMinOperator_iff U).mp hU).unique hT
  · rintro ⟨S, _, hS, T, hT, hG⟩
    exact graph_impossible hT S hS hG

/-- Optimality refers to the attained mixed max-min value of the actual game. -/
def IsOptimalRow (s : State) (v : V) (μ : MixedAction A) : Prop :=
  ∃ z : ℝ, IsMaxMin s v z ∧ ∀ ν : MixedAction B, z ≤ mixed s v μ ν

lemma dyadic_maxMin (n : ℕ) :
    IsMaxMin 0 (axis (q n)) (baseline (axis (q n))) := by
  have hs : Secures (axis (q n) 1 - axis (q n) 0) 0 := by
    simpa using secures_dyadic n
  simpa using (Secures.isValue (v := axis (q n)) hs 0).isMaxMin

lemma mixed_axis_zero (t : ℝ) (μ : MixedAction A) (ν : MixedAction B) :
    mixed 0 (axis t) μ ν = baseline (axis t) + auxiliaryMixed t μ ν / 6 := by
  rw [mixed_eq]
  simp

lemma dyadic_optimal_iff (n : ℕ) (μ : MixedAction A) :
    IsOptimalRow 0 (axis (q n)) μ ↔ ∀ c : B, 0 ≤ ∫ a, H (q n) a c ∂μ.val := by
  constructor
  · rintro ⟨z, hz, hμ⟩ c
    obtain ⟨ν, hν⟩ := (Weights.point c).prob
    have h := hμ ν
    rw [hz.unique (dyadic_maxMin n), mixed_axis_zero] at h
    unfold auxiliaryMixed at h
    rw [compact_expectation_rev μ ν (continuous_H (q n)),
      hν (fun d => ∫ a, H (q n) a d ∂μ.val)] at h
    linarith only [h]
  · intro h
    refine ⟨_, dyadic_maxMin n, ?_⟩
    intro ν
    rw [mixed_axis_zero]
    exact le_add_of_nonneg_right (div_nonneg (auxiliary_lower h ν) (by norm_num))

/-- The uniform distribution on the n halvings and the return is optimal.
The identity for every test function also records the exact finite mixture. -/
lemma uniform_path_optimal (n : ℕ) :
    ∃ μ : MixedAction A, IsOptimalRow 0 (axis (q n)) μ ∧
      ∀ f : A → ℝ, Integrable f μ.val ∧
        (∫ a, f a ∂μ.val) = ((n : ℝ) + 1)⁻¹ * pathSum n f := by
  have hn : 0 < (n : ℝ) + 1 := by
    have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hw := (weights_path n).scale (inv_pos.mpr hn).le
  rw [inv_mul_cancel₀ hn.ne'] at hw
  obtain ⟨_, μ, hm, hf⟩ := hw
  have hp : IsProbabilityMeasure μ := ⟨by simpa using hm⟩
  refine ⟨⟨μ, hp⟩, ?_, hf⟩
  apply (dyadic_optimal_iff n _).mpr
  intro c
  change 0 ≤ ∫ a, H (q n) a c ∂μ
  rw [(hf (fun a => H (q n) a c)).2]
  change 0 ≤ ((n : ℝ) + 1)⁻¹ * pathSum n (fun a => H (q n) a c)
  rw [pathSum_H]
  simp only [sub_self, mul_zero, zero_add]
  exact mul_nonneg (inv_pos.mpr hn).le (mul_nonneg c.2.2.property.1
    (by linarith only [q_mass n]))



/-- The positive regions of these tents are the disjoint intervals used to
count the number of actions required by an optimal row probability. -/
def bandTent (k : ℕ) (a : A) : ℝ := tent (4 * q k / 3) a.1.val

lemma bandTent_nonneg (k : ℕ) (a : A) : 0 ≤ bandTent k a :=
  tent_nonneg _ _

lemma bandTent_integrable (k : ℕ) (μ : MixedAction A) :
    Integrable (bandTent k) μ.val := by
  apply integrable_continuous_compact
  unfold bandTent tent
  fun_prop

/-- A pure column test converts a pointwise payoff estimate into a comparison
of expectations under any optimal Borel probability. -/
lemma optimal_test {n : ℕ} {μ : MixedAction A}
    (hμ : IsOptimalRow 0 (axis (q n)) μ) (c : B) {f g : A → ℝ}
    (hf : Integrable f μ.val) (hg : Integrable g μ.val)
    (h : ∀ a : A, H (q n) a c ≤ f a - g a) :
    (∫ a, g a ∂μ.val) ≤ ∫ a, f a ∂μ.val := by
  have hc : Continuous (fun a : A => H (q n) a c) := by
    unfold H tent
    fun_prop
  have hi : Integrable (fun a : A => H (q n) a c) μ.val :=
    integrable_continuous_compact hc
  have he := ((dyadic_optimal_iff n μ).mp hμ c).trans
    (integral_mono hi (hf.sub hg) h)
  change 0 ≤ ∫ a, f a - g a ∂μ.val at he
  rw [integral_sub hf hg] at he
  exact sub_nonneg.mp he

/-- A small positive price forces positive expected tent height in the last
band. The price is the square of one third of the continuation difference. -/
lemma band_mean_last {n : ℕ} {μ : MixedAction A}
    (hμ : IsOptimalRow 0 (axis (q n)) μ) :
    0 < ∫ a, bandTent n a ∂μ.val := by
  have ht : 0 < q n / 3 := div_pos (q_pos n) (by norm_num)
  have hm : q n / 3 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht.le, by linarith [(q_mem n).2]⟩
  let p : Coord := ⟨(q n / 3) * (q n / 3), box_mul hm hm⟩
  let y : Coord := ⟨q n, q_mem n⟩
  have hp : 0 < p.val := mul_pos ht ht
  have hcost : 0 < p.val * (q n / 2) :=
    mul_pos hp (div_pos (q_pos n) (by norm_num))
  have htest (a : A) : H (q n) a (lo, y, p) ≤
      bandTent n a - p.val * (q n / 2) := by
    have hquad := quadratic_tent (2 * q n / 3) (4 * q n / 3) a.1.val
      (by linarith [q_pos n]) (by ring)
    have hbound : (a.1.val - 2 * q n / 3) * (4 * q n / 3 - a.1.val) ≤
        bandTent n a :=
      hquad.trans (mul_le_of_le_one_left (tent_nonneg _ _)
        (by linarith [(q_mem n).2]))
    have hscaled := (mul_le_mul_of_nonneg_left hbound a.2.property.1).trans
      (mul_le_of_le_one_left (bandTent_nonneg n a) a.2.property.2)
    have hx := a.1.property.1
    have hh : 0 ≤ a.1.val / 2 := div_nonneg hx (by norm_num)
    simp only [H, lo, y, tent_zero_parameter hx, tent_zero_parameter hh,
      mul_zero, sub_zero, zero_add]
    calc
      _ = a.2.val * ((a.1.val - 2 * q n / 3) * (4 * q n / 3 - a.1.val)) -
          p.val * (q n / 2) := by
            simp only [p]
            ring
      _ ≤ _ := sub_le_sub hscaled le_rfl
  have hle : p.val * (q n / 2) ≤ ∫ a, bandTent n a ∂μ.val := by
    simpa using optimal_test hμ (lo, y, p) (bandTent_integrable n μ)
      (integrable_const (p.val * (q n / 2))) htest
  exact hcost.trans_le hle

/-- Testing with the next tent transports the lower bound to earlier bands. -/
lemma band_mean_step {n : ℕ} {μ : MixedAction A}
    (hμ : IsOptimalRow 0 (axis (q n)) μ) (k : ℕ) :
    (∫ a, bandTent (k + 1) a ∂μ.val) ≤ ∫ a, bandTent k a ∂μ.val := by
  have hb : 4 * q (k + 1) / 3 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [q_succ]
    constructor <;> linarith [(q_mem k).1, (q_mem k).2]
  let b : Coord := ⟨4 * q (k + 1) / 3, hb⟩
  let y : Coord := ⟨q n, q_mem n⟩
  refine optimal_test hμ (b, y, lo) (bandTent_integrable k μ)
    (bandTent_integrable (k + 1) μ) ?_
  intro a
  have ht : tent b.val (a.1.val / 2) = bandTent k a / 2 := by
    change tent (4 * q (k + 1) / 3) (a.1.val / 2) = tent (4 * q k / 3) a.1.val / 2
    rw [show 4 * q (k + 1) / 3 = 4 * q k / 3 / 2 by rw [q_succ]; ring, tent_half]
  have h₁ : (1 - a.2.val) * tent b.val (a.1.val / 2) ≤ bandTent k a := by
    refine (mul_le_of_le_one_left (tent_nonneg _ _) (sub_le_self 1 a.2.property.1)).trans ?_
    rw [ht]
    linarith [bandTent_nonneg k a]
  have h₂ : a.2.val * (a.1.val - q n) * (q n - a.1.val) ≤ 0 := by
    linarith only [mul_nonneg a.2.property.1 (sq_nonneg (a.1.val - q n))]
  simp only [H, lo, y, zero_mul, add_zero]
  have he : tent b.val a.1.val = bandTent (k + 1) a := rfl
  rw [he]
  exact le_trans (add_le_of_nonpos_right h₂) (sub_le_sub h₁ le_rfl)

lemma band_mean_positive {n : ℕ} {μ : MixedAction A}
    (hμ : IsOptimalRow 0 (axis (q n)) μ) {k : ℕ} (hk : k ≤ n) :
    0 < ∫ a, bandTent k a ∂μ.val := by
  have ha : Antitone (fun i : ℕ => ∫ a, bandTent i a ∂μ.val) := by
    apply antitone_nat_of_succ_le
    intro i
    exact band_mean_step hμ i
  exact lt_of_lt_of_le (band_mean_last hμ) (ha hk)

lemma band_location {k : ℕ} {a : A} (h : 0 < bandTent k a) :
    2 * q k / 3 < a.1.val ∧ a.1.val < 4 * q k / 3 := by
  unfold bandTent tent at h
  have hm := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  obtain ⟨hl, hu⟩ := lt_min_iff.mp hm
  constructor <;> linarith only [hl, hu]

lemma band_index_unique {i j : ℕ} {a : A}
    (hi : 0 < bandTent i a) (hj : 0 < bandTent j a) : i = j := by
  have hle : ∀ k l : ℕ, 0 < bandTent k a → 0 < bandTent l a → k ≤ l := by
    intro k l hk hl
    by_contra h
    have hq := q_strictAnti.antitone (Nat.succ_le_of_lt (lt_of_not_ge h))
    rw [q_succ] at hq
    linarith only [hq, (band_location hk).2, (band_location hl).1]
  exact le_antisymm (hle i j hi hj) (hle j i hj hi)

/-- Every full-measure set of an optimal probability contains at least n+1
separate actions. This applies without any discrete-support hypothesis. -/
lemma optimal_distinct_actions {n : ℕ} {μ : MixedAction A}
    (hμ : IsOptimalRow 0 (axis (q n)) μ) (E : Set A)
    (hE : ∀ᵐ a ∂μ.val, a ∈ E) :
    ∃ f : Fin (n + 1) → ↥E, Function.Injective f := by
  have hex (i : Fin (n + 1)) : ∃ a : ↥E, 0 < bandTent i.val a.val := by
    by_contra hn
    have hle : bandTent i.val ≤ᵐ[μ.val] (fun _ : A => (0 : ℝ)) := by
      refine Filter.Eventually.mono hE ?_
      intro a ha
      exact le_of_not_gt (fun h => hn ⟨⟨a, ha⟩, h⟩)
    have hz : (∫ a, bandTent i.val a ∂μ.val) ≤ 0 := by
      simpa using integral_mono_ae (bandTent_integrable i.val μ)
        (integrable_const (0 : ℝ)) hle
    exact (not_lt_of_ge hz) (band_mean_positive hμ (Nat.le_of_lt_succ i.isLt))
  let f : Fin (n + 1) → ↥E := fun i => (hex i).choose
  have hf (i : Fin (n + 1)) : 0 < bandTent i.val (f i).val := (hex i).choose_spec
  refine ⟨f, ?_⟩
  intro i j he
  have h := hf i
  rw [he] at h
  exact Fin.ext (band_index_unique h (hf j))

lemma optimal_support_lower {n : ℕ} {μ : MixedAction A}
    (hμ : IsOptimalRow 0 (axis (q n)) μ) (F : Finset A)
    (hF : ∀ᵐ a ∂μ.val, a ∈ F) : n + 1 ≤ F.card := by
  obtain ⟨f, hf⟩ := optimal_distinct_actions hμ (F : Set A) hF
  simpa using Fintype.card_le_of_injective f hf

/-- Sizes of finite sets carrying all the mass of an optimal row strategy. -/
def optimalSupportSizes (n : ℕ) : Set ℕ :=
  {m | ∃ μ : MixedAction A, IsOptimalRow 0 (axis (q n)) μ ∧
    ∃ F : Finset A, F.card = m ∧ ∀ᵐ a ∂μ.val, a ∈ F}

lemma sharp_support (n : ℕ) : IsLeast (optimalSupportSizes n) (n + 1) := by
  classical
  constructor
  · obtain ⟨μ, hμ, hf⟩ := uniform_path_optimal n
    let F : Finset A := insert (returnAction n) ((Finset.range n).image halveAction)
    have hcard : F.card ≤ n + 1 := by
      have h : ((Finset.range n).image halveAction).card ≤ (Finset.range n).card :=
        Finset.card_image_le
      rw [Finset.card_range] at h
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h 1)
    let f : A → ℝ := fun a => if a ∈ F then 0 else 1
    have hrow : ∀ i ∈ Finset.range n, f (halveAction i) = 0 := by
      intro i hi
      have hm : halveAction i ∈ F :=
        Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      simp [f, hm]
    have hret : returnAction n ∈ F := Finset.mem_insert_self _ _
    have hpath : pathSum n f = 0 := by
      unfold pathSum
      rw [Finset.sum_eq_zero hrow, zero_add]
      simp [f, hret]
    have hint : (∫ a, f a ∂μ.val) = 0 := by
      rw [(hf f).2, hpath, mul_zero]
    have hnn : 0 ≤ f := by
      intro a
      change 0 ≤ (if a ∈ F then (0 : ℝ) else 1)
      split <;> norm_num
    have hzero : f =ᵐ[μ.val] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn (hf f).1).mp hint
    have hfull : ∀ᵐ a ∂μ.val, a ∈ F := by
      refine Filter.Eventually.mono hzero ?_
      intro a ha
      change f a = 0 at ha
      by_contra h
      simp [f, h] at ha
    exact ⟨μ, hμ, F, le_antisymm hcard (optimal_support_lower hμ F hfull), hfull⟩
  · rintro _ ⟨μ, hμ, F, rfl, hF⟩
    exact optimal_support_lower hμ F hF

/-- The intersection of all definability systems is the smallest expansion
in this presentation of the ordered field with real parameters. -/
def orderedField : RealExpansion where
  Defines := by
    intro ι hι P
    exact ∀ R : RealExpansion, R.Defines P
  atom_le := by
    intro ι hι f g hf hg R
    exact R.atom_le hf hg
  inter := by
    intro ι hι P Q hP hQ R
    exact R.inter (hP R) (hQ R)
  compl := by
    intro ι hι P hP R
    exact R.compl (hP R)
  pullback := by
    intro ι κ hι hκ P f hP hf R
    exact R.pullback f (hP R) hf
  project := by
    intro ι hι P hP R
    exact R.project (hP R)

lemma extends_orderedField (R : RealExpansion) : R.Extends orderedField := by
  intro ι hι P hP
  exact hP R

lemma orderedField_ominimal_iff :
    orderedField.OMinimal ↔ ∃ R : RealExpansion, R.OMinimal := by
  constructor
  · exact fun h => ⟨orderedField, h⟩
  · rintro ⟨R, hR⟩ P hP
    exact hR P (extends_orderedField R hP)



namespace QE

/-- Both weak comparisons distinguish the three possible signs. -/
def SameSign (a b : ℝ) : Prop := (a ≤ 0 ↔ b ≤ 0) ∧ (0 ≤ a ↔ 0 ≤ b)

lemma SameSign.refl (a : ℝ) : SameSign a a := ⟨Iff.rfl, Iff.rfl⟩

lemma SameSign.symm {a b : ℝ} (h : SameSign a b) : SameSign b a :=
  ⟨h.1.symm, h.2.symm⟩

lemma SameSign.trans {a b c : ℝ} (h : SameSign a b) (k : SameSign b c) :
    SameSign a c := ⟨h.1.trans k.1, h.2.trans k.2⟩

lemma SameSign.scale (a : ℝ) {b : ℝ} (hb : 0 < b) : SameSign a (a * b) := by
  constructor
  · exact ⟨fun ha => mul_nonpos_of_nonpos_of_nonneg ha hb.le,
      fun h => le_of_not_gt (fun ha => (not_lt_of_ge h) (mul_pos ha hb))⟩
  · exact ⟨fun ha => mul_nonneg ha hb.le,
      fun h => le_of_not_gt (fun ha => (not_lt_of_ge h) (mul_neg_of_neg_of_pos ha hb))⟩

/-- A finite list of polynomial sign comparisons suffices for this implication
between two tuples of real parameters. -/
def Determined {ι : Type} (R : (ι → ℝ) → (ι → ℝ) → Prop) : Prop :=
  ∃ S : Set ((ι → ℝ) → ℝ), S.Finite ∧ (∀ f ∈ S, RealTerm f) ∧
    ∀ x y, (∀ f ∈ S, SameSign (f x) (f y)) → R x y

def QFree {ι : Type} (P : (ι → ℝ) → Prop) : Prop :=
  Determined (fun x y => P x ↔ P y)

section BooleanClosure

variable {ι κ : Type} {R T : (ι → ℝ) → (ι → ℝ) → Prop}
  {P Q : (ι → ℝ) → Prop}

lemma Determined.sign {f : (ι → ℝ) → ℝ} (hf : RealTerm f) :
    Determined (fun x y => SameSign (f x) (f y)) := by
  refine ⟨{f}, Set.finite_singleton f, ?_, ?_⟩
  · intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact hf
  · intro x y h
    exact h f (Set.mem_singleton f)

lemma Determined.weaken (hR : Determined R) (h : ∀ x y, R x y → T x y) :
    Determined T := by
  obtain ⟨S, hS, hf, hc⟩ := hR
  exact ⟨S, hS, hf, fun x y he => h x y (hc x y he)⟩

lemma Determined.both (hR : Determined R) (hT : Determined T) :
    Determined (fun x y => R x y ∧ T x y) := by
  obtain ⟨S, hS, hf, hc⟩ := hR
  obtain ⟨U, hU, hg, hd⟩ := hT
  refine ⟨S ∪ U, hS.union hU, ?_, ?_⟩
  · intro f h
    exact h.elim (hf f) (hg f)
  · intro x y h
    exact ⟨hc x y (fun f hf' => h f (Or.inl hf')),
      hd x y (fun f hf' => h f (Or.inr hf'))⟩

lemma QFree.atom_le {f g : (ι → ℝ) → ℝ} (hf : RealTerm f) (hg : RealTerm g) :
    QFree (fun x => f x ≤ g x) := by
  unfold QFree
  apply (Determined.sign (hf.sub hg)).weaken
  intro x y h
  simpa only [sub_nonpos] using h.1

lemma QFree.inter (hP : QFree P) (hQ : QFree Q) :
    QFree (fun x => P x ∧ Q x) := by
  unfold QFree at *
  apply (hP.both hQ).weaken
  intro x y h
  exact and_congr h.1 h.2

lemma QFree.compl (hP : QFree P) : QFree (fun x => ¬ P x) := by
  unfold QFree at *
  exact hP.weaken (fun _ _ h => not_congr h)

lemma term_substitution {f : (ι → ℝ) → ℝ} (hf : RealTerm f)
    (g : (κ → ℝ) → ι → ℝ) (hg : ∀ i, RealTerm (fun x => g x i)) :
    RealTerm (fun x => f (g x)) := by
  induction hf with
  | coord i => exact hg i
  | param r => exact RealTerm.param r
  | add _ _ ih ik => exact ih.add ik
  | sub _ _ ih ik => exact ih.sub ik
  | mul _ _ ih ik => exact ih.mul ik

lemma QFree.pullback (g : (κ → ℝ) → ι → ℝ) (hP : QFree P)
    (hg : ∀ i, RealTerm (fun x => g x i)) : QFree (fun x => P (g x)) := by
  obtain ⟨S, hS, hf, hc⟩ := hP
  let sub : ((ι → ℝ) → ℝ) → (κ → ℝ) → ℝ := fun f x => f (g x)
  refine ⟨sub '' S, hS.image sub, ?_, ?_⟩
  · rintro _ ⟨f, h, rfl⟩
    exact term_substitution (hf f h) g hg
  · intro x y h
    exact hc (g x) (g y) (fun f h' => h (sub f) ⟨f, h', rfl⟩)

end BooleanClosure

/-- Only nonzero polynomials need cuts at their roots. -/
def activeRoots (f : ℝ → ℝ) : Set ℝ := {r | f r = 0 ∧ ∃ t, f t ≠ 0}

lemma diagonal_polynomial {ι : Type} {f : (ι → ℝ) → ℝ} (hf : RealTerm f) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, f (fun _ => t) = p.eval t := by
  induction hf with
  | coord i => exact ⟨Polynomial.X, by intro t; simp⟩
  | param r => exact ⟨Polynomial.C r, by intro t; simp⟩
  | add _ _ ih ik =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ik
    exact ⟨p + q, by intro t; simp only [hp t, hq t, Polynomial.eval_add]⟩
  | sub _ _ ih ik =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ik
    exact ⟨p - q, by intro t; simp only [hp t, hq t, Polynomial.eval_sub]⟩
  | mul _ _ ih ik =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ik
    exact ⟨p * q, by intro t; simp only [hp t, hq t, Polynomial.eval_mul]⟩

lemma diagonal_continuous {ι : Type} {f : (ι → ℝ) → ℝ} (hf : RealTerm f) :
    Continuous (fun t : ℝ => f (fun _ => t)) := by
  induction hf with
  | coord i => exact continuous_id
  | param r => exact continuous_const
  | add _ _ ih ik => exact ih.add ik
  | sub _ _ ih ik => exact ih.sub ik
  | mul _ _ ih ik => exact ih.mul ik

lemma diagonal_finite_roots {ι : Type} {f : (ι → ℝ) → ℝ} (hf : RealTerm f) :
    (activeRoots (fun t : ℝ => f (fun _ => t))).Finite := by
  classical
  obtain ⟨p, hp⟩ := diagonal_polynomial hf
  by_cases hz : p = 0
  · refine Set.finite_empty.subset ?_
    rintro _ ⟨_, t, ht⟩
    exact False.elim (ht ((hp t).trans (by rw [hz, Polynomial.eval_zero])))
  · refine p.roots.toFinset.finite_toSet.subset ?_
    intro t ht
    change t ∈ p.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hz]
    change p.eval t = 0
    exact (hp t).symm.trans ht.1

lemma same_sign_between_cuts_le {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) (hc : ∀ r ∈ activeRoots f, SameSign (a - r) (b - r)) :
    SameSign (f a) (f b) := by
  rcases eq_or_lt_of_le hab with he | hlt
  · subst b
    exact SameSign.refl _
  by_cases hn : ∃ t, f t ≠ 0
  · have hzero (r : ℝ) (hr : r ∈ Set.Icc a b) (hz : f r = 0) : False := by
      have hs := hc r ⟨hz, hn⟩
      have hbr : b ≤ r := sub_nonpos.mp (hs.1.mp (sub_nonpos.mpr hr.1))
      have hra : r ≤ a := sub_nonneg.mp (hs.2.mpr (sub_nonneg.mpr hr.2))
      exact (not_lt_of_ge (hbr.trans hra)) hlt
    have h₁ : ¬ (f a ≤ 0 ∧ 0 ≤ f b) := by
      intro h
      obtain ⟨r, hr, hz⟩ := intermediate_value_Icc hab hf.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from h)
      exact hzero r hr hz
    have h₂ : ¬ (f b ≤ 0 ∧ 0 ≤ f a) := by
      intro h
      obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' hab hf.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f b) (f a) from h)
      exact hzero r hr hz
    exact ⟨⟨fun ha => le_of_not_gt (fun hb => h₁ ⟨ha, hb.le⟩),
      fun hb => le_of_not_gt (fun ha => h₂ ⟨hb, ha.le⟩)⟩,
      ⟨fun ha => le_of_not_gt (fun hb => h₂ ⟨hb.le, ha⟩),
      fun hb => le_of_not_gt (fun ha => h₁ ⟨ha.le, hb⟩)⟩⟩
  · have hz (t : ℝ) : f t = 0 := by
      by_contra h
      exact hn ⟨t, h⟩
    rw [hz a, hz b]
    exact SameSign.refl _

lemma same_sign_between_cuts {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hc : ∀ r ∈ activeRoots f, SameSign (a - r) (b - r)) :
    SameSign (f a) (f b) := by
  rcases le_total a b with h | h
  · exact same_sign_between_cuts_le hf h hc
  · exact (same_sign_between_cuts_le hf h (fun r hr => (hc r hr).symm)).symm

lemma decide_compare_iff (P Q : Prop) [Decidable P] [Decidable Q] :
    decide P = decide Q ↔ (P ↔ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

/-- The comparisons with a finite set of cuts give finitely many convex cells.
Two weak comparisons retain singleton cells at the cuts. -/
lemma finiteIntervals_of_cuts {P : ℝ → Prop} (D : Set ℝ) (hD : D.Finite)
    (hp : ∀ a b : ℝ, (∀ r ∈ D, SameSign (a - r) (b - r)) → (P a ↔ P b)) :
    FiniteIntervals {t | P t} := by
  classical
  letI : Finite ↥D := hD
  let code : ℝ → ↥D → Bool × Bool := fun t r =>
    (decide (t ≤ r.val), decide (r.val ≤ t))
  have hcode (a b : ℝ) : code a = code b ↔
      ∀ r ∈ D, SameSign (a - r) (b - r) := by
    constructor
    · intro h r hr
      have he := congrFun h ⟨r, hr⟩
      simpa only [code, Prod.mk.injEq, decide_compare_iff, SameSign,
        sub_nonpos, sub_nonneg] using he
    · intro h
      funext r
      simpa only [code, Prod.mk.injEq, decide_compare_iff, SameSign,
        sub_nonpos, sub_nonneg] using h r.val r.property
  let cell : (↥D → Bool × Bool) → Set ℝ := fun w => {t | code t = w}
  let used : Set (↥D → Bool × Bool) := {w | ∃ t : ℝ, P t ∧ code t = w}
  refine ⟨cell '' used, (Set.toFinite used).image cell, ?_, ?_⟩
  · rintro _ ⟨w, _, rfl⟩ a ha b hb t hat htb
    change code a = w at ha
    change code b = w at hb
    change code t = w
    refine Eq.trans ((hcode t a).mpr ?_) ha
    intro r hr
    have h := (hcode a b).mp (ha.trans hb.symm) r hr
    simp only [SameSign, sub_nonpos, sub_nonneg] at h ⊢
    exact ⟨⟨fun htr => hat.trans htr, fun har => htb.trans (h.1.mp har)⟩,
      ⟨fun hrt => h.2.mpr (hrt.trans htb), fun hra => hra.trans hat⟩⟩
  · intro t
    constructor
    · intro ht
      exact ⟨cell (code t), ⟨code t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, ⟨u, hu, he⟩, rfl⟩, ht⟩
      change code t = w at ht
      exact (hp u t ((hcode u t).mp (he.trans ht.symm))).mp hu

lemma QFree.unary {P : (Unit → ℝ) → Prop} (hP : QFree P) :
    FiniteIntervals {t : ℝ | P (fun _ => t)} := by
  obtain ⟨S, hS, hf, hc⟩ := hP
  let D := ⋃ f ∈ S, activeRoots (fun t : ℝ => f (fun _ => t))
  have hD : D.Finite := hS.biUnion (fun f h => diagonal_finite_roots (hf f h))
  refine finiteIntervals_of_cuts D hD ?_
  intro a b h
  apply hc (fun _ => a) (fun _ => b)
  intro f hfs
  refine same_sign_between_cuts (diagonal_continuous (hf f hfs)) ?_
  intro r hr
  exact h r (Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨hfs, hr⟩⟩)

/-- Polynomial coefficient functions on the parameter tuple form a subring. -/
def coefficientRing (ι : Type) : Subring ((ι → ℝ) → ℝ) where
  carrier := {f | RealTerm f}
  zero_mem' := RealTerm.param 0
  one_mem' := RealTerm.param 1
  add_mem' := by
    intro f g hf hg
    exact RealTerm.add hf hg
  mul_mem' := by
    intro f g hf hg
    exact RealTerm.mul hf hg
  neg_mem' := by
    intro f hf
    change RealTerm (fun x => -f x)
    simpa only [zero_sub] using RealTerm.sub (RealTerm.param 0) hf

abbrev ParamPoly (ι : Type) := Polynomial ↥(coefficientRing ι)

def atParam {ι : Type} (x : ι → ℝ) : ↥(coefficientRing ι) →+* ℝ where
  toFun c := c.val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def peval {ι : Type} (x : ι → ℝ) (t : ℝ) : ParamPoly ι →+* ℝ :=
  (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (atParam x))

lemma peval_X {ι : Type} (x : ι → ℝ) (t : ℝ) :
    peval x t Polynomial.X = t := by
  change Polynomial.eval t ((Polynomial.X : ParamPoly ι).map (atParam x)) = t
  rw [Polynomial.map_X, Polynomial.eval_X]

lemma peval_C {ι : Type} (x : ι → ℝ) (t : ℝ) (c : ↥(coefficientRing ι)) :
    peval x t (Polynomial.C c) = c.val x := by
  change Polynomial.eval t ((Polynomial.C c).map (atParam x)) = c.val x
  rw [Polynomial.map_C, Polynomial.eval_C] <;> rfl

/-- A rational parametrization of the whole real line by the open unit interval. -/
def chart (t : ℝ) : ℝ := (t + t - 1) / (t * (1 - t))

lemma chart_surjective (z : ℝ) : ∃ t ∈ Set.Ioo (0 : ℝ) 1, chart t = z := by
  let f : ℝ → ℝ := fun t => t + t - 1 - z * (t * (1 - t))
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < 0 := by norm_num [f]
  have h₁ : 0 < f 1 := by norm_num [f]
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hf.continuousOn (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨h₀.le, h₁.le⟩)
  have hl : 0 < t := lt_of_le_of_ne ht.1 (by
    intro he
    subst t
    exact h₀.ne hz)
  have hu : t < 1 := lt_of_le_of_ne ht.2 (by
    intro he
    subst t
    exact h₁.ne' hz)
  refine ⟨t, ⟨hl, hu⟩, ?_⟩
  unfold chart
  apply (div_eq_iff (mul_pos hl (sub_pos.mpr hu)).ne').mpr
  exact sub_eq_zero.mp hz

/-- Clearing the denominator of a term after substituting the chart preserves
its sign. A separate positive denominator is allowed for each term. -/
lemma chart_fraction {ι : Type} {f : (Option ι → ℝ) → ℝ} (hf : RealTerm f) :
    ∃ p d : ParamPoly ι, ∀ (x : ι → ℝ) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
      0 < peval x t d ∧ f (newVar x (chart t)) * peval x t d = peval x t p := by
  induction hf with
  | coord i =>
    cases i with
    | none =>
      refine ⟨Polynomial.X + Polynomial.X - 1, Polynomial.X * (1 - Polynomial.X), ?_⟩
      intro x t ht
      simp only [newVar, map_mul, map_sub, map_add, map_one, peval_X]
      have hp := mul_pos ht.1 (sub_pos.mpr ht.2)
      exact ⟨hp, div_mul_cancel₀ _ hp.ne'⟩
    | some i =>
      refine ⟨Polynomial.C (⟨fun x => x i, RealTerm.coord i⟩ : ↥(coefficientRing ι)),
        1, ?_⟩
      intro x t ht
      rw [map_one, mul_one, peval_C]
      exact ⟨zero_lt_one, rfl⟩
  | param r =>
    refine ⟨Polynomial.C (⟨fun _ => r, RealTerm.param r⟩ : ↥(coefficientRing ι)),
      1, ?_⟩
    intro x t ht
    rw [map_one, mul_one, peval_C]
    exact ⟨zero_lt_one, rfl⟩
  | add _ _ ih ik =>
    obtain ⟨p, d, hpd⟩ := ih
    obtain ⟨q, e, hqe⟩ := ik
    refine ⟨p * e + q * d, d * e, ?_⟩
    intro x t ht
    obtain ⟨hd, hp⟩ := hpd x t ht
    obtain ⟨he, hq⟩ := hqe x t ht
    simp only [map_mul, map_add]
    refine ⟨mul_pos hd he, ?_⟩
    rw [← hp, ← hq]
    ring
  | sub _ _ ih ik =>
    obtain ⟨p, d, hpd⟩ := ih
    obtain ⟨q, e, hqe⟩ := ik
    refine ⟨p * e - q * d, d * e, ?_⟩
    intro x t ht
    obtain ⟨hd, hp⟩ := hpd x t ht
    obtain ⟨he, hq⟩ := hqe x t ht
    simp only [map_mul, map_sub]
    refine ⟨mul_pos hd he, ?_⟩
    rw [← hp, ← hq]
    ring
  | mul _ _ ih ik =>
    obtain ⟨p, d, hpd⟩ := ih
    obtain ⟨q, e, hqe⟩ := ik
    refine ⟨p * q, d * e, ?_⟩
    intro x t ht
    obtain ⟨hd, hp⟩ := hpd x t ht
    obtain ⟨he, hq⟩ := hqe x t ht
    simp only [map_mul]
    refine ⟨mul_pos hd he, ?_⟩
    rw [← hp, ← hq]
    ring

lemma chart_sign {ι : Type} {f : (Option ι → ℝ) → ℝ} (hf : RealTerm f) :
    ∃ p : ParamPoly ι, ∀ (x : ι → ℝ) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
      SameSign (f (newVar x (chart t))) (peval x t p) := by
  obtain ⟨p, d, h⟩ := chart_fraction hf
  refine ⟨p, ?_⟩
  intro x t ht
  obtain ⟨hd, he⟩ := h x t ht
  rw [← he]
  exact SameSign.scale _ hd

/-- The remaining elimination problem concerns finite families of univariate
polynomials with polynomial parameter coefficients. -/
def OpenTransfer {ι : Type} (S : Set (ParamPoly ι)) : Prop :=
  Determined (fun x y => ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u ∈ Set.Ioo (0 : ℝ) 1,
    ∀ p ∈ S, SameSign (peval x t p) (peval y u p))

/-- Reduction of unrestricted real existential projection to sign transfer
on the open unit interval. The same finite tests work in both directions. -/
lemma QFree.project_from_transfer {ι : Type} {P : (Option ι → ℝ) → Prop}
    (hP : QFree P) (transfer : ∀ S : Set (ParamPoly ι), S.Finite → OpenTransfer S) :
    QFree (fun x : ι → ℝ => ∃ z : ℝ, P (newVar x z)) := by
  classical
  obtain ⟨S, hS, hf, hc⟩ := hP
  letI : Finite ↥S := hS
  let F : ↥S → ParamPoly ι := fun i => (chart_sign (hf i.val i.property)).choose
  have hF (i : ↥S) (x : ι → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      SameSign (i.val (newVar x (chart t))) (peval x t (F i)) :=
    (chart_sign (hf i.val i.property)).choose_spec x t ht
  obtain ⟨D, hD, hd, hmove⟩ := transfer (Set.range F) (Set.finite_range F)
  have move (x y : ι → ℝ) (he : ∀ f ∈ D, SameSign (f x) (f y))
      (hx : ∃ z : ℝ, P (newVar x z)) : ∃ z : ℝ, P (newVar y z) := by
    obtain ⟨z, hz⟩ := hx
    obtain ⟨t, ht, hzt⟩ := chart_surjective z
    rw [← hzt] at hz
    obtain ⟨u, hu, hs⟩ := hmove x y he t ht
    refine ⟨chart u, (hc (newVar x (chart t)) (newVar y (chart u)) ?_).mp hz⟩
    intro f hfs
    let i : ↥S := ⟨f, hfs⟩
    exact (hF i x t ht).trans ((hs (F i) ⟨i, rfl⟩).trans (hF i y u hu).symm)
  refine ⟨D, hD, hd, ?_⟩
  intro x y he
  exact ⟨move x y he, move y x (fun f h => (he f h).symm)⟩

end QE


namespace QE

open Polynomial

variable {ι : Type}

lemma SameSign.zero_iff {a b : ℝ} (h : SameSign a b) : a = 0 ↔ b = 0 := by
  constructor
  · intro ha
    exact le_antisymm (h.1.mp ha.le) (h.2.mp ha.ge)
  · intro hb
    exact le_antisymm (h.1.mpr hb.le) (h.2.mpr hb.ge)

lemma peval_degree_zero {p : ParamPoly ι} (hp : p.natDegree = 0)
    (x : ι → ℝ) (t : ℝ) : peval x t p = (p.coeff 0).val x := by
  have he : p = Polynomial.C (p.coeff 0) := by
    apply Polynomial.ext
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have hk : p.natDegree < k + 1 := by rw [hp]; exact Nat.succ_pos _
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      simp
  calc
    peval x t p = peval x t (Polynomial.C (p.coeff 0)) := congrArg (peval x t) he
    _ = _ := peval_C x t _

lemma peval_realTerm (p : ParamPoly ι) (t : ℝ) :
    RealTerm (fun x : ι → ℝ => peval x t p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, peval_X, peval_C]
    have ha : RealTerm a.val := a.property
    exact ha.mul (RealTerm.param (t ^ n))

/-- Cancellation at the degree bound is sufficient even over a coefficient
ring with zero divisors. -/
lemma degree_drop {p : ParamPoly ι} {n : ℕ} (hn : 0 < n)
    (hp : p.natDegree ≤ n) (hc : p.coeff n = 0) : p.natDegree < n := by
  refine lt_of_le_of_ne hp ?_
  intro he
  have hz : p = 0 := by
    apply Polynomial.leadingCoeff_eq_zero.mp
    change p.coeff p.natDegree = 0
    rw [he, hc]
  rw [hz, Polynomial.natDegree_zero] at he
  exact hn.ne he

/-- Removing the leading monomial strictly lowers positive degree. -/
lemma split_leading (q : ParamPoly ι) (hq : 0 < q.natDegree) :
    ∃ r : ParamPoly ι, r.natDegree < q.natDegree ∧
      q = r + Polynomial.C q.leadingCoeff * Polynomial.X ^ q.natDegree := by
  refine ⟨q - Polynomial.C q.leadingCoeff * Polynomial.X ^ q.natDegree, ?_, ?_⟩
  · have hd : (Polynomial.C q.leadingCoeff * Polynomial.X ^ q.natDegree).natDegree ≤
        q.natDegree := by
      refine le_trans (b := (Polynomial.X ^ q.natDegree : ParamPoly ι).natDegree) ?_ ?_
      · apply Polynomial.natDegree_C_mul_le
      · rw [Polynomial.natDegree_X_pow]
    refine degree_drop hq ?_ ?_
    · refine le_trans ?_ (max_le le_rfl hd)
      apply Polynomial.natDegree_sub_le
    · have hx : (Polynomial.X ^ q.natDegree : ParamPoly ι).coeff q.natDegree = 1 := by
        simp
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hx, mul_one]
      change q.leadingCoeff - q.leadingCoeff = 0
      exact sub_self _
  · exact (sub_add_cancel _ _).symm

/-- When specialization kills the leading coefficient, the truncated
polynomial has exactly the same specialized values. -/
lemma strip_leading (q : ParamPoly ι) (hq : 0 < q.natDegree) :
    ∃ r : ParamPoly ι, r.natDegree < q.natDegree ∧
      ∀ (x : ι → ℝ) (t : ℝ), q.leadingCoeff.val x = 0 →
        peval x t r = peval x t q := by
  obtain ⟨r, hr, he⟩ := split_leading q hq
  refine ⟨r, hr, ?_⟩
  intro x t hx
  have h := congrArg (peval x t) he
  simpa only [map_add, map_mul, peval_C, hx, zero_mul, add_zero] using h.symm

/-- One pseudo-division step. The second multiplication by the leading
coefficient ensures that the factor at any root is a square. -/
lemma cancel_leading (p q : ParamPoly ι) (hp : 0 < p.natDegree)
    (hq : q.natDegree ≤ p.natDegree) :
    ∃ r : ParamPoly ι, r.natDegree < p.natDegree ∧
      ∀ (x : ι → ℝ) (t : ℝ), peval x t q = 0 →
        peval x t r = peval x t p * (q.leadingCoeff.val x) ^ 2 := by
  let k := p.natDegree - q.natDegree
  have hk : q.natDegree + k = p.natDegree := by
    unfold k
    rw [Nat.add_comm, Nat.sub_add_cancel hq]
  let r := Polynomial.C q.leadingCoeff * p -
    Polynomial.C p.leadingCoeff * (q * Polynomial.X ^ k)
  have hs : (q * Polynomial.X ^ k).natDegree ≤ p.natDegree := by
    refine le_trans (b := q.natDegree + (Polynomial.X ^ k : ParamPoly ι).natDegree) ?_ ?_
    · apply Polynomial.natDegree_mul_le
    · rw [Polynomial.natDegree_X_pow, hk]
  have hd₁ : (Polynomial.C q.leadingCoeff * p).natDegree ≤ p.natDegree := by
    apply Polynomial.natDegree_C_mul_le
  have hd₂ : (Polynomial.C p.leadingCoeff * (q * Polynomial.X ^ k)).natDegree ≤
      p.natDegree := by
    refine le_trans ?_ hs
    apply Polynomial.natDegree_C_mul_le
  have hcoeff : (q * Polynomial.X ^ k).coeff p.natDegree = q.leadingCoeff := by
    rw [← hk, Polynomial.coeff_mul_X_pow] <;> rfl
  have hr : r.natDegree < p.natDegree := by
    unfold r
    refine degree_drop hp ?_ ?_
    · refine le_trans ?_ (max_le hd₁ hd₂)
      apply Polynomial.natDegree_sub_le
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hcoeff]
      change q.leadingCoeff * p.leadingCoeff - p.leadingCoeff * q.leadingCoeff = 0
      rw [mul_comm, sub_self]
  refine ⟨Polynomial.C q.leadingCoeff * r, ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ hr
    apply Polynomial.natDegree_C_mul_le
  · intro x t ht
    simp only [r, map_mul, map_sub, peval_C, ht, zero_mul, mul_zero, sub_zero]
    ring

/-- A lower-degree sign representative of p at roots of q, valid whenever
the leading coefficient of q survives specialization. -/
lemma root_remainder (p q : ParamPoly ι) (hq : 0 < q.natDegree) :
    ∃ r : ParamPoly ι, r.natDegree < q.natDegree ∧
      ∀ (x : ι → ℝ) (t : ℝ), peval x t q = 0 → q.leadingCoeff.val x ≠ 0 →
        SameSign (peval x t p) (peval x t r) := by
  suffices aux : ∀ n : ℕ, ∀ f : ParamPoly ι, f.natDegree ≤ n →
      ∃ r : ParamPoly ι, r.natDegree < q.natDegree ∧
        ∀ (x : ι → ℝ) (t : ℝ), peval x t q = 0 → q.leadingCoeff.val x ≠ 0 →
          SameSign (peval x t f) (peval x t r) from aux _ p le_rfl
  intro n
  induction n with
  | zero =>
    intro f hf
    exact ⟨f, lt_of_le_of_lt hf hq, fun _ _ _ _ => SameSign.refl _⟩
  | succ n ih =>
    intro f hf
    rcases lt_or_ge f.natDegree q.natDegree with h | h
    · exact ⟨f, h, fun _ _ _ _ => SameSign.refl _⟩
    obtain ⟨g, hg, he⟩ := cancel_leading f q (hq.trans_le h) h
    obtain ⟨r, hr, hs⟩ := ih g (Nat.le_of_lt_succ (hg.trans_le hf))
    refine ⟨r, hr, ?_⟩
    intro x t hz hn
    refine SameSign.trans ?_ (hs x t hz hn)
    rw [he x t hz]
    exact SameSign.scale _ (sq_pos_of_ne_zero hn)

/-- Agreement of all the signs in a finite family at two specialized points. -/
def Matches (S : Set (ParamPoly ι)) (x y : ι → ℝ) (t u : ℝ) : Prop :=
  ∀ p ∈ S, SameSign (peval x t p) (peval y u p)

lemma Matches.restrict {S W : Set (ParamPoly ι)} {x y : ι → ℝ} {t u : ℝ}
    (h : Matches W x y t u) (hs : S ⊆ W) : Matches S x y t u :=
  fun p hp => h p (hs hp)

lemma Matches.insert {S : Set (ParamPoly ι)} {p : ParamPoly ι}
    {x y : ι → ℝ} {t u : ℝ} (h : Matches S x y t u)
    (hp : SameSign (peval x t p) (peval y u p)) : Matches (insert p S) x y t u := by
  intro q hq
  rcases Set.mem_insert_iff.mp hq with he | he
  · subst q
    exact hp
  · exact h q he

def Marked (S : Set (ParamPoly ι)) (x : ι → ℝ) (t : ℝ) : Prop :=
  ∃ q ∈ S, t ∈ activeRoots (fun z => peval x z q)

/-- The operation D will be instantiated by formal differentiation. Only
its degree decrease is needed for the finite algebraic construction. -/
def Descends (D : ParamPoly ι → ParamPoly ι) : Prop :=
  ∀ q, 0 < q.natDegree → (D q).natDegree < q.natDegree

structure Prepared (D : ParamPoly ι → ParamPoly ι) (p : ParamPoly ι)
    (S : Set (ParamPoly ι)) : Prop where
  derived : ∀ q ∈ S, 0 < q.natDegree → D q ∈ S
  at_root : ∀ (x y : ι → ℝ) (t u : ℝ), Matches S x y t u → Marked S x t →
    SameSign (peval x t p) (peval y u p)

structure Hull (D : ParamPoly ι → ParamPoly ι) (p q : ParamPoly ι)
    (S : Set (ParamPoly ι)) : Prop where
  finite : S.Finite
  contains : q ∈ S
  lower : ∀ r ∈ S, r = q ∨ r.natDegree < q.natDegree
  prepared : Prepared D p S

lemma collect_hulls {D : ParamPoly ι → ParamPoly ι} {p : ParamPoly ι}
    (E : Set (ParamPoly ι)) (hE : E.Finite)
    (h : ∀ q ∈ E, ∃ S, Hull D p q S) :
    ∃ W : Set (ParamPoly ι), W.Finite ∧ E ⊆ W ∧
      (∀ r ∈ W, ∃ q ∈ E, r = q ∨ r.natDegree < q.natDegree) ∧ Prepared D p W := by
  classical
  letI : Finite ↥E := hE
  let F : ↥E → Set (ParamPoly ι) := fun q => (h q.val q.property).choose
  have hF (q : ↥E) : Hull D p q.val (F q) := (h q.val q.property).choose_spec
  let W := ⋃ q : ↥E, F q
  have hsub (q : ↥E) : F q ⊆ W := fun _ hr => Set.mem_iUnion.mpr ⟨q, hr⟩
  have hfin : W.Finite := Set.finite_iUnion (fun q => (hF q).finite)
  refine ⟨W, hfin, ?_, ?_, ?_⟩
  · intro q hq
    exact hsub ⟨q, hq⟩ (hF ⟨q, hq⟩).contains
  · intro r hr
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hr
    exact ⟨q.val, q.property, (hF q).lower r hq⟩
  · constructor
    · intro r hr hd
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hr
      exact hsub q ((hF q).prepared.derived r hq hd)
    · rintro x y t u hm ⟨r, hr, hz⟩
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hr
      exact (hF q).prepared.at_root x y t u (hm.restrict (hsub q)) ⟨r, hq, hz⟩

lemma constant_hull (D : ParamPoly ι → ParamPoly ι) (p q : ParamPoly ι)
    (hq : q.natDegree = 0) : Hull D p q {q} := by
  refine ⟨Set.finite_singleton q, Set.mem_singleton q, ?_, ?_⟩
  · intro r hr
    exact Or.inl (Set.mem_singleton_iff.mp hr)
  · constructor
    · intro r hr hd
      have he := Set.mem_singleton_iff.mp hr
      rw [he, hq] at hd
      exact False.elim (lt_irrefl _ hd)
    · rintro x y t u hm ⟨r, hr, hz, v, hv⟩
      have he := Set.mem_singleton_iff.mp hr
      subst r
      have hh : peval x v q = peval x t q := by
        rw [peval_degree_zero hq, peval_degree_zero hq]
      exact False.elim (hv (hh.trans hz))

/-- Closing a single polynomial under derivatives, leading truncations and
root remainders only adds polynomials of strictly smaller degree. -/
lemma exists_hull (D : ParamPoly ι → ParamPoly ι) (hD : Descends D)
    (p q : ParamPoly ι) : ∃ S, Hull D p q S := by
  classical
  suffices aux : ∀ n : ℕ, ∀ a : ParamPoly ι, a.natDegree ≤ n →
      ∃ S, Hull D p a S from aux _ q le_rfl
  intro n
  induction n with
  | zero =>
    intro a ha
    exact ⟨{a}, constant_hull D p a (Nat.eq_zero_of_le_zero ha)⟩
  | succ n ih =>
    intro a ha
    by_cases hz : a.natDegree = 0
    · exact ⟨{a}, constant_hull D p a hz⟩
    have hd := Nat.pos_of_ne_zero hz
    obtain ⟨l, hl, hel⟩ := strip_leading a hd
    obtain ⟨r, hr, her⟩ := root_remainder p a hd
    let K : Set (ParamPoly ι) := {D a, l, r, Polynomial.C a.leadingCoeff}
    have hK : K.Finite := by
      exact (((Set.finite_singleton (Polynomial.C a.leadingCoeff)).insert r).insert l).insert (D a)
    have hlow : ∀ b ∈ K, b.natDegree < a.natDegree := by
      intro b hb
      simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with he | he | he | he
      · rw [he]; exact hD a hd
      · rw [he]; exact hl
      · rw [he]; exact hr
      · rw [he, Polynomial.natDegree_C]; exact hd
    have hk : ∀ b ∈ K, ∃ S, Hull D p b S := by
      intro b hb
      exact ih b (Nat.le_of_lt_succ ((hlow b hb).trans_le ha))
    obtain ⟨W, hW, hKW, hbound, hprep⟩ := collect_hulls K hK hk
    have hwlow : ∀ b ∈ W, b.natDegree < a.natDegree := by
      intro b hb
      obtain ⟨c, hc, he⟩ := hbound b hb
      rcases he with he | he
      · rw [he]; exact hlow c hc
      · exact he.trans (hlow c hc)
    have hDmem : D a ∈ W := hKW (by simp [K])
    have hlmem : l ∈ W := hKW (by simp [K])
    have hrmem : r ∈ W := hKW (by simp [K])
    have hcmem : Polynomial.C a.leadingCoeff ∈ W := hKW (by simp [K])
    refine ⟨insert a W, hW.insert a, Set.mem_insert a W, ?_, ?_⟩
    · intro b hb
      rcases Set.mem_insert_iff.mp hb with he | he
      · exact Or.inl he
      · exact Or.inr (hwlow b he)
    · constructor
      · intro b hb hd'
        rcases Set.mem_insert_iff.mp hb with he | he
        · subst b
          exact Set.mem_insert_of_mem _ hDmem
        · exact Set.mem_insert_of_mem _ (hprep.derived b he hd')
      · rintro x y t u hm ⟨b, hb, hroot⟩
        have hmW : Matches W x y t u := hm.restrict (Set.subset_insert _ _)
        rcases Set.mem_insert_iff.mp hb with he | he
        · subst b
          by_cases hc : a.leadingCoeff.val x = 0
          · apply hprep.at_root x y t u hmW
            obtain ⟨hzero, v, hv⟩ := hroot
            refine ⟨l, hlmem, (hel x t hc).trans hzero, v, ?_⟩
            exact fun h => hv ((hel x v hc).symm.trans h)
          · have hcoeff : SameSign (a.leadingCoeff.val x) (a.leadingCoeff.val y) := by
              simpa only [peval_C] using hmW (Polynomial.C a.leadingCoeff) hcmem
            have hcy : a.leadingCoeff.val y ≠ 0 :=
              fun h => hc (hcoeff.zero_iff.mpr h)
            have hzy : peval y u a = 0 :=
              (hm a (Set.mem_insert a W)).zero_iff.mp hroot.1
            exact (her x t hroot.1 hc).trans
              ((hmW r hrmem).trans (her y u hzy hcy).symm)
        · exact hprep.at_root x y t u hmW ⟨b, he, hroot⟩

lemma finite_markers (S : Set (ParamPoly ι)) (hS : S.Finite) (x : ι → ℝ) :
    {t : ℝ | Marked S x t}.Finite := by
  classical
  have hf (p : ParamPoly ι) : (activeRoots (fun t => peval x t p)).Finite := by
    let r := p.map (atParam x)
    have he (t : ℝ) : peval x t p = r.eval t := rfl
    by_cases hz : r = 0
    · refine Set.finite_empty.subset ?_
      rintro _ ⟨_, t, ht⟩
      exact False.elim (ht ((he t).trans (by rw [hz, Polynomial.eval_zero])))
    · refine r.roots.toFinset.finite_toSet.subset ?_
      intro t ht
      change t ∈ r.roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hz]
      change r.eval t = 0
      exact (he t).symm.trans ht.1
  refine (hS.biUnion (fun p _ => hf p)).subset ?_
  rintro t ⟨p, hp, ht⟩
  exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, ht⟩⟩

/-- Every unmarked point of the open unit interval lies in a gap bounded
by marked points or by the two fixed endpoints. -/
lemma enclosing_gap (S : Set (ParamPoly ι)) (hS : S.Finite) (x : ι → ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hn : ¬ Marked S x t) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
      (a = 0 ∨ Marked S x a) ∧ (b = 1 ∨ Marked S x b) ∧
      ∀ z ∈ Set.Ioo a b, ¬ Marked S x z := by
  let L := insert (0 : ℝ) ({z : ℝ | Marked S x z} ∩ Set.Ico 0 t)
  let U := insert (1 : ℝ) ({z : ℝ | Marked S x z} ∩ Set.Ioc t 1)
  have hfin := finite_markers S hS x
  have hL : L.Finite := by
    have h : ({z : ℝ | Marked S x z} ∩ Set.Ico 0 t).Finite :=
      hfin.subset (fun _ hz => hz.1)
    exact h.insert 0
  have hU : U.Finite := by
    have h : ({z : ℝ | Marked S x z} ∩ Set.Ioc t 1).Finite :=
      hfin.subset (fun _ hz => hz.1)
    exact h.insert 1
  have hLn : L.Nonempty := ⟨0, Set.mem_insert _ _⟩
  have hUn : U.Nonempty := ⟨1, Set.mem_insert _ _⟩
  obtain ⟨a, ha, hmax⟩ := hL.isCompact.exists_isMaxOn hLn
    (continuous_id : Continuous (fun z : ℝ => z)).continuousOn
  obtain ⟨b, hb, hmin⟩ := hU.isCompact.exists_isMinOn hUn
    (continuous_id : Continuous (fun z : ℝ => z)).continuousOn
  have hal : a ∈ Set.Ico 0 t ∧ (a = 0 ∨ Marked S x a) := by
    rcases Set.mem_insert_iff.mp ha with he | he
    · subst a
      exact ⟨⟨le_rfl, ht.1⟩, Or.inl rfl⟩
    · exact ⟨he.2, Or.inr he.1⟩
  have hbu : b ∈ Set.Ioc t 1 ∧ (b = 1 ∨ Marked S x b) := by
    rcases Set.mem_insert_iff.mp hb with he | he
    · subst b
      exact ⟨⟨ht.2, le_rfl⟩, Or.inl rfl⟩
    · exact ⟨he.2, Or.inr he.1⟩
  refine ⟨a, b, hal.1.1, hal.1.2, hbu.1.1, hbu.1.2, hal.2, hbu.2, ?_⟩
  intro z hz hm
  rcases lt_trichotomy z t with h | h | h
  · have hmem : z ∈ L := Set.mem_insert_of_mem _
      ⟨hm, hal.1.1.trans hz.1.le, h⟩
    exact (not_lt_of_ge (show z ≤ a from hmax hmem)) hz.1
  · subst z
    exact hn hm
  · have hmem : z ∈ U := Set.mem_insert_of_mem _
      ⟨hm, h, hz.2.le.trans hbu.1.2⟩
    exact (not_lt_of_ge (show b ≤ z from hmin hmem)) hz.2

lemma endpoint_tests (S : Set (ParamPoly ι)) (hS : S.Finite) (t : ℝ) :
    Determined (fun x y => Matches S x y t t) := by
  let ev : ParamPoly ι → (ι → ℝ) → ℝ := fun p x => peval x t p
  refine ⟨ev '' S, hS.image ev, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact peval_realTerm p t
  · intro x y h p hp
    exact h (ev p) ⟨p, hp, rfl⟩

lemma OpenTransfer.empty : OpenTransfer (∅ : Set (ParamPoly ι)) := by
  refine ⟨∅, Set.finite_empty, ?_, ?_⟩
  · intro f hf
    exact False.elim hf
  · intro x y h t ht
    exact ⟨t, ht, fun p hp => False.elim hp⟩

lemma OpenTransfer.mono {S W : Set (ParamPoly ι)} (h : OpenTransfer W)
    (hs : S ⊆ W) : OpenTransfer S := by
  unfold OpenTransfer at *
  apply h.weaken
  intro x y hm t ht
  obtain ⟨u, hu, he⟩ := hm t ht
  exact ⟨u, hu, fun p hp => he p (hs hp)⟩

lemma OpenTransfer.insert_constant {S : Set (ParamPoly ι)} (h : OpenTransfer S)
    {p : ParamPoly ι} (hp : p.natDegree = 0) : OpenTransfer (insert p S) := by
  unfold OpenTransfer at *
  have hc : RealTerm (p.coeff 0).val := (p.coeff 0).property
  apply (h.both (Determined.sign hc)).weaken
  intro x y hm t ht
  obtain ⟨u, hu, he⟩ := hm.1 t ht
  have hw : Matches S x y t u := he
  refine ⟨u, hu, hw.insert ?_⟩
  rw [peval_degree_zero hp, peval_degree_zero hp]
  exact hm.2

/-- The remaining analytic assertion is local to one root-free gap. The
images of its endpoints have matching signs, including the new polynomial.
There is no assumption that the endpoint images are in increasing order. -/
def GapRule (D : ParamPoly ι → ParamPoly ι) : Prop :=
  ∀ (p : ParamPoly ι) (S : Set (ParamPoly ι)), 0 < p.natDegree → D p ∈ S →
    Prepared D p S → ∀ (x y : ι → ℝ) (a t b c d : ℝ),
    0 ≤ a → a < t → t < b → b ≤ 1 → c ∈ Set.Icc (0 : ℝ) 1 →
    d ∈ Set.Icc (0 : ℝ) 1 → (a = 0 ∧ c = 0 ∨ Marked S x a) →
    (b = 1 ∧ d = 1 ∨ Marked S x b) →
    (∀ z ∈ Set.Ioo a b, ¬ Marked S x z) →
    Matches (insert p S) x y a c → Matches (insert p S) x y b d →
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, Matches (insert p S) x y t u

/-- The lower-family transfer handles marked points directly. Only the
unmarked case invokes the local gap rule. -/
lemma transfer_insert {D : ParamPoly ι → ParamPoly ι} (hg : GapRule D)
    (p : ParamPoly ι) (S : Set (ParamPoly ι)) (hS : S.Finite)
    (hp : 0 < p.natDegree) (hd : D p ∈ S) (hr : Prepared D p S)
    (hs : OpenTransfer S) : OpenTransfer (insert p S) := by
  have h₀ := endpoint_tests (insert p S) (hS.insert p) 0
  have h₁ := endpoint_tests (insert p S) (hS.insert p) 1
  unfold OpenTransfer at hs ⊢
  apply (hs.both (h₀.both h₁)).weaken
  intro x y h t ht
  have hmark (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hm : Marked S x z) :
      ∃ w ∈ Set.Ioo (0 : ℝ) 1, Matches (insert p S) x y z w := by
    obtain ⟨w, hw, he⟩ := h.1 z hz
    have he' : Matches S x y z w := he
    exact ⟨w, hw, he'.insert (hr.at_root x y z w he' hm)⟩
  by_cases hm : Marked S x t
  · exact hmark t ht hm
  obtain ⟨a, b, ha, hat, htb, hb, hleft, hright, hgap⟩ := enclosing_gap S hS x ht hm
  have hc : ∃ c ∈ Set.Icc (0 : ℝ) 1,
      (a = 0 ∧ c = 0 ∨ Marked S x a) ∧ Matches (insert p S) x y a c := by
    rcases hleft with he | he
    · subst a
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl ⟨rfl, rfl⟩, h.2.1⟩
    · rcases eq_or_lt_of_le ha with hz | hz
      · rw [← hz]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl ⟨rfl, rfl⟩, h.2.1⟩
      · obtain ⟨c, hc, hmatch⟩ := hmark a ⟨hz, hat.trans ht.2⟩ he
        exact ⟨c, ⟨hc.1.le, hc.2.le⟩, Or.inr he, hmatch⟩
  have hd' : ∃ d ∈ Set.Icc (0 : ℝ) 1,
      (b = 1 ∧ d = 1 ∨ Marked S x b) ∧ Matches (insert p S) x y b d := by
    rcases hright with he | he
    · subst b
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inl ⟨rfl, rfl⟩, h.2.2⟩
    · rcases eq_or_lt_of_le hb with hz | hz
      · rw [hz]
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inl ⟨rfl, rfl⟩, h.2.2⟩
      · obtain ⟨d, hd'', hmatch⟩ := hmark b ⟨ht.1.trans htb, hz⟩ he
        exact ⟨d, ⟨hd''.1.le, hd''.2.le⟩, Or.inr he, hmatch⟩
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := hc
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := hd'
  exact hg p S hp hd hr x y a t b c d ha hat htb hb hc₁ hd₁ hc₂ hd₂ hgap hc₃ hd₃

/-- Outer induction lowers the degree bound. Inner induction removes one
polynomial at the current degree while allowing arbitrary finite families
of smaller-degree polynomials to be added. -/
lemma transfer_by_degree (D : ParamPoly ι → ParamPoly ι) (hD : Descends D)
    (hg : GapRule D) (n : ℕ) : ∀ S : Set (ParamPoly ι), S.Finite →
      (∀ p ∈ S, p.natDegree < n) → OpenTransfer S := by
  classical
  induction n with
  | zero =>
    intro S hS hb
    apply OpenTransfer.empty.mono
    intro p hp
    exact False.elim (Nat.not_lt_zero _ (hb p hp))
  | succ n ih =>
    intro S hS hb
    have aux : ∀ F : Set (ParamPoly ι), F.Finite →
        (∀ p ∈ F, p.natDegree < n + 1) →
        ∀ E : Set (ParamPoly ι), E.Finite → (∀ p ∈ E, p.natDegree < n) →
          OpenTransfer (F ∪ E) := by
      intro F hF
      induction F, hF using Set.Finite.induction_on with
      | empty =>
        intro h E hE hlow
        simpa only [Set.empty_union] using ih E hE hlow
      | @insert p F hp hF hi =>
        intro h E hE hlow
        have hFbound : ∀ q ∈ F, q.natDegree < n + 1 :=
          fun q hq => h q (Set.mem_insert_of_mem _ hq)
        have hpb : p.natDegree ≤ n := Nat.le_of_lt_succ (h p (Set.mem_insert _ _))
        have heq : insert p F ∪ E = insert p (F ∪ E) := by
          ext r
          simp only [Set.mem_union, Set.mem_insert_iff, or_assoc]
        rw [heq]
        by_cases hz : p.natDegree = 0
        · exact (hi hFbound E hE hlow).insert_constant hz
        have hpos := Nat.pos_of_ne_zero hz
        let K := insert (D p) (F ∪ E)
        have hK : K.Finite := (hF.union hE).insert _
        obtain ⟨W, hW, hKW, hbound, hprep⟩ :=
          collect_hulls K hK (fun q _ => exists_hull D hD p q)
        have hFW : F ⊆ W := fun q hq => hKW (Set.mem_insert_of_mem _ (Or.inl hq))
        have hEW : E ⊆ W := fun q hq => hKW (Set.mem_insert_of_mem _ (Or.inr hq))
        have hsmall : ∀ r ∈ W \ F, r.natDegree < n := by
          intro r hr
          obtain ⟨q, hq, he⟩ := hbound r hr.1
          have hq' : q ∈ F ∨ q.natDegree < n := by
            rcases Set.mem_insert_iff.mp hq with hdp | hfe
            · rw [hdp]
              exact Or.inr ((hD p hpos).trans_le hpb)
            · rcases hfe with hf | he'
              · exact Or.inl hf
              · exact Or.inr (hlow q he')
          rcases hq' with hf | hdq
          · rcases he with he | he
            · exact False.elim (hr.2 (he.symm ▸ hf))
            · exact he.trans_le (Nat.le_of_lt_succ (hFbound q hf))
          · rcases he with he | he
            · rw [he]; exact hdq
            · exact he.trans hdq
        have hdecomp : F ∪ (W \ F) = W := by
          ext r
          constructor
          · rintro (hr | hr)
            · exact hFW hr
            · exact hr.1
          · intro hr
            by_cases hf : r ∈ F
            · exact Or.inl hf
            · exact Or.inr ⟨hr, hf⟩
        have hw : OpenTransfer W := by
          have hfin : (W \ F).Finite := hW.subset (fun _ hr => hr.1)
          have hall := hi hFbound (W \ F) hfin hsmall
          rw [hdecomp] at hall
          exact hall
        have hin := transfer_insert hg p W hW hpos (hKW (Set.mem_insert _ _)) hprep hw
        apply hin.mono
        intro r hr
        rcases Set.mem_insert_iff.mp hr with he | he
        · exact Set.mem_insert_iff.mpr (Or.inl he)
        · exact Set.mem_insert_of_mem _ (he.elim (fun hf => hFW hf) (fun h' => hEW h'))
    have hnone : ∀ p ∈ (∅ : Set (ParamPoly ι)), p.natDegree < n := by
      intro p hp
      exact False.elim hp
    simpa only [Set.union_empty] using aux S hS hb ∅ Set.finite_empty hnone

lemma transfer_of_gap_rule (D : ParamPoly ι → ParamPoly ι) (hD : Descends D)
    (hg : GapRule D) (S : Set (ParamPoly ι)) (hS : S.Finite) : OpenTransfer S := by
  obtain ⟨n, hn⟩ := (hS.image (fun p : ParamPoly ι => p.natDegree)).bddAbove
  apply transfer_by_degree D hD hg (n + 1) S hS
  intro p hp
  exact Nat.lt_succ_of_le (hn ⟨p, hp, rfl⟩)

/-- The quantifier-free sign predicates form a real expansion once the
projection theorem is established in all finite arities. -/
def signExpansion (ht : ∀ (κ : Type) (S : Set (ParamPoly κ)), S.Finite → OpenTransfer S) :
    RealExpansion where
  Defines := by
    intro κ hκ P
    exact QFree P
  atom_le := by
    intro κ hκ f g hf hg
    exact QFree.atom_le hf hg
  inter := by
    intro κ hκ P Q hP hQ
    exact QFree.inter hP hQ
  compl := by
    intro κ hκ P hP
    exact QFree.compl hP
  pullback := by
    intro κ τ hκ hτ P f hP hf
    exact QFree.pullback f hP hf
  project := by
    intro κ hκ P hP
    exact QFree.project_from_transfer hP (ht κ)

lemma orderedField_ominimal_of_gap_rules
    (h : ∀ κ : Type, ∃ D : ParamPoly κ → ParamPoly κ, Descends D ∧ GapRule D) :
    orderedField.OMinimal := by
  have ht : ∀ (κ : Type) (S : Set (ParamPoly κ)), S.Finite → OpenTransfer S := by
    intro κ S hS
    obtain ⟨D, hD, hg⟩ := h κ
    exact transfer_of_gap_rule D hD hg S hS
  apply orderedField_ominimal_iff.mpr
  refine ⟨signExpansion ht, ?_⟩
  intro P hP
  exact QFree.unary hP

end QE


namespace QE

open Polynomial

variable {ι : Type}

/-- Difference factorization with a polynomial giving the diagonal value.
It also works when a specialization lowers the degree. -/
def DiffData (p d : ParamPoly ι) : Prop :=
  ∀ (x : ι → ℝ) (t : ℝ), ∃ g : ℝ → ℝ, Continuous g ∧ g t = peval x t d ∧
    ∀ z, peval x z p - peval x t p = (z - t) * g z

lemma DiffData.add {p q d e : ParamPoly ι} (hp : DiffData p d) (hq : DiffData q e) :
    DiffData (p + q) (d + e) := by
  intro x t
  obtain ⟨g, hg, hgt, hg'⟩ := hp x t
  obtain ⟨k, hk, hkt, hk'⟩ := hq x t
  refine ⟨fun z => g z + k z, hg.add hk, ?_, ?_⟩
  · simp only [map_add, hgt, hkt]
  · intro z
    simp only [map_add]
    rw [mul_add, ← hg' z, ← hk' z]
    ring

lemma diff_constant {p : ParamPoly ι} (hp : p.natDegree = 0) : DiffData p 0 := by
  intro x t
  refine ⟨fun _ => 0, continuous_const, (map_zero (peval x t)).symm, ?_⟩
  intro z
  simp only [peval_degree_zero hp, sub_self, mul_zero]

lemma diff_monomial (r : ↥(coefficientRing ι)) (n : ℕ) :
    ∃ d : ParamPoly ι, d.natDegree ≤ n ∧
      DiffData (Polynomial.C r * Polynomial.X ^ (n + 1)) d := by
  induction n with
  | zero =>
    refine ⟨Polynomial.C r, by simp, ?_⟩
    intro x t
    refine ⟨fun _ => r.val x, continuous_const, (peval_C x t r).symm, ?_⟩
    intro z
    simp only [Nat.zero_add, pow_one, map_mul, peval_C, peval_X]
    ring
  | succ n ih =>
    obtain ⟨d, hd, hp⟩ := ih
    let p : ParamPoly ι := Polynomial.C r * Polynomial.X ^ (n + 1)
    have hdx : (d * Polynomial.X).natDegree ≤ n + 1 := by
      have hx : (Polynomial.X : ParamPoly ι).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_X]
      refine le_trans ?_ (Nat.add_le_add hd hx)
      apply Polynomial.natDegree_mul_le
    have hpx : p.natDegree ≤ n + 1 := by
      unfold p
      refine le_trans (b := (Polynomial.X ^ (n + 1) : ParamPoly ι).natDegree) ?_ ?_
      · apply Polynomial.natDegree_C_mul_le
      · rw [Polynomial.natDegree_X_pow]
    refine ⟨d * Polynomial.X + p, le_trans ?_ (max_le hdx hpx), ?_⟩
    · apply Polynomial.natDegree_add_le
    · have hmul : Polynomial.C r * Polynomial.X ^ (n + 1 + 1) = p * Polynomial.X := by
        rw [pow_succ _ (n + 1), ← mul_assoc]
      rw [hmul]
      intro x t
      obtain ⟨g, hg, hgt, he⟩ := hp x t
      refine ⟨fun z => g z * z + peval x t p, (hg.mul continuous_id).add continuous_const,
        ?_, ?_⟩
      · simp only [map_add, map_mul, peval_X, hgt]
      · intro z
        have hz : peval x z p - peval x t p = (z - t) * g z := he z
        rw [map_mul (peval x z) p Polynomial.X, map_mul (peval x t) p Polynomial.X,
          peval_X, peval_X]
        calc
          _ = (peval x z p - peval x t p) * z + (z - t) * peval x t p := by ring
          _ = _ := by rw [hz]; ring

lemma diff_exists (p : ParamPoly ι) :
    ∃ d : ParamPoly ι, d.natDegree ≤ p.natDegree - 1 ∧ DiffData p d := by
  suffices aux : ∀ n : ℕ, ∀ f : ParamPoly ι, f.natDegree ≤ n →
      ∃ d : ParamPoly ι, d.natDegree ≤ f.natDegree - 1 ∧ DiffData f d from
    aux _ p le_rfl
  intro n
  induction n with
  | zero =>
    intro f hf
    exact ⟨0, by simp, diff_constant (Nat.eq_zero_of_le_zero hf)⟩
  | succ n ih =>
    intro f hf
    by_cases hz : f.natDegree = 0
    · exact ⟨0, by simp, diff_constant hz⟩
    have hpos := Nat.pos_of_ne_zero hz
    obtain ⟨r, hr, he⟩ := split_leading f hpos
    obtain ⟨d, hd, hrd⟩ := ih r (Nat.le_of_lt_succ (hr.trans_le hf))
    have hk : f.natDegree - 1 + 1 = f.natDegree := Nat.sub_add_cancel hpos
    obtain ⟨e, hedeg, hme⟩ := diff_monomial f.leadingCoeff (f.natDegree - 1)
    rw [hk] at hme
    have hdr : d.natDegree ≤ f.natDegree - 1 := by
      rw [← hk] at hr
      exact (hd.trans (Nat.sub_le _ _)).trans (Nat.le_of_lt_succ hr)
    refine ⟨d + e, le_trans ?_ (max_le hdr hedeg), ?_⟩
    · apply Polynomial.natDegree_add_le
    · rw [he]
      exact hrd.add hme

lemma peval_cont (p : ParamPoly ι) (x : ι → ℝ) :
    Continuous (fun t => peval x t p) := by
  obtain ⟨d, _, hd⟩ := diff_exists p
  obtain ⟨g, hg, _, he⟩ := hd x 0
  have h : (fun t => peval x t p) = fun t => (t - 0) * g t + peval x 0 p := by
    funext t
    exact sub_eq_iff_eq_add.mp (he t)
  rw [h]
  exact ((continuous_id.sub continuous_const).mul hg).add continuous_const

/-- Rolle's argument needs only the continuous difference factor. -/
lemma flat_at_max {a b t : ℝ} {f g : ℝ → ℝ} (ht : t ∈ Set.Ioo a b)
    (hg : Continuous g) (he : ∀ z, f z - f t = (z - t) * g z)
    (hm : ∀ z ∈ Set.Icc a b, f z ≤ f t) : g t = 0 := by
  by_contra hn
  obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.mp hg t |g t| (abs_pos.mpr hn)
  have hw (z : ℝ) (hz : |z - t| < δ) : |g z - g t| < |g t| := by
    rw [← Real.dist_eq] at hz ⊢
    apply hc
    exact hz
  rcases lt_or_gt_of_ne hn with h | h
  · have hl : max a (t - δ) < t := max_lt_iff.mpr ⟨ht.1, by linarith⟩
    obtain ⟨z, hz, hzt⟩ := exists_between hl
    obtain ⟨haz, hnear⟩ := max_lt_iff.mp hz
    have hv := hw z (abs_lt.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_neg h] at hv
    have hgz : g z < 0 := by linarith only [(abs_lt.mp hv).2]
    have hp : 0 < f z - f t := by
      rw [he]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hzt) hgz
    exact (not_lt_of_ge (hm z ⟨haz.le, (hzt.trans ht.2).le⟩)) (sub_pos.mp hp)
  · have hu : t < min b (t + δ) := lt_min_iff.mpr ⟨ht.2, by linarith⟩
    obtain ⟨z, htz, hz⟩ := exists_between hu
    obtain ⟨hzb, hnear⟩ := lt_min_iff.mp hz
    have hv := hw z (abs_lt.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_pos h] at hv
    have hgz : 0 < g z := by linarith only [(abs_lt.mp hv).1]
    have hp : 0 < f z - f t := by
      rw [he]
      exact mul_pos (sub_pos.mpr htz) hgz
    exact (not_lt_of_ge (hm z ⟨(ht.1.trans htz).le, hzb.le⟩)) (sub_pos.mp hp)

lemma interior_extreme {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous f) (he : f a = f b) :
    ∃ t ∈ Set.Ioo a b, (∀ z ∈ Set.Icc a b, f z ≤ f t) ∨
      (∀ z ∈ Set.Icc a b, f t ≤ f z) := by
  have hn : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn hn hf.continuousOn
  obtain ⟨d, hd, hmin⟩ := isCompact_Icc.exists_isMinOn hn hf.continuousOn
  have hi (z : ℝ) (hz : z ∈ Set.Icc a b) (hne : f z ≠ f a) : z ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hz.1 (fun h => hne (congrArg f h.symm)),
      lt_of_le_of_ne hz.2 (fun h => hne ((congrArg f h).trans he.symm))⟩
  by_cases h : f c = f a
  · by_cases k : f d = f a
    · obtain ⟨t, hat, htb⟩ := exists_between hab
      have hdt : f d ≤ f t := hmin (show t ∈ Set.Icc a b from ⟨hat.le, htb.le⟩)
      refine ⟨t, ⟨hat, htb⟩, Or.inl ?_⟩
      intro z hz
      exact (show f z ≤ f c from hmax hz).trans ((h.trans k.symm).le.trans hdt)
    · exact ⟨d, hi d hd k, Or.inr (fun _ hz => hmin hz)⟩
  · exact ⟨c, hi c hc h, Or.inl (fun _ hz => hmax hz)⟩

/-- Every secant increment has the sign of a differentiated polynomial
at some point strictly between its endpoints. -/
def Secants (D : ParamPoly ι → ParamPoly ι) : Prop :=
  ∀ (p : ParamPoly ι) (x : ι → ℝ) (a b : ℝ), a < b →
    ∃ t ∈ Set.Ioo a b, SameSign (peval x t (D p)) (peval x b p - peval x a p)

lemma exists_secants (κ : Type) :
    ∃ D : ParamPoly κ → ParamPoly κ, Descends D ∧ Secants D := by
  let D : ParamPoly κ → ParamPoly κ := fun p => (diff_exists p).choose
  have hD (p : ParamPoly κ) : (D p).natDegree ≤ p.natDegree - 1 ∧ DiffData p (D p) :=
    (diff_exists p).choose_spec
  refine ⟨D, fun p hp => lt_of_le_of_lt (hD p).1 (Nat.sub_lt hp (Nat.succ_pos 0)), ?_⟩
  intro p x a b hab
  let m := (peval x b p - peval x a p) / (b - a)
  let f := fun z => peval x z p - m * z
  have hmul : m * (b - a) = peval x b p - peval x a p :=
    div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  have hc : Continuous f := (peval_cont p x).sub (continuous_const.mul continuous_id)
  have he : f a = f b := by unfold f; linarith only [hmul]
  obtain ⟨t, ht, hm⟩ := interior_extreme hab hc he
  obtain ⟨g, hg, hgt, hz⟩ := (hD p).2 x t
  have hd (z : ℝ) : f z - f t = (z - t) * (g z - m) := by
    calc
      _ = peval x z p - peval x t p - (z - t) * m := by unfold f; ring
      _ = _ := by rw [hz]; ring
  have hv : g t - m = 0 := by
    rcases hm with h | h
    · exact flat_at_max (f := f) (g := fun z => g z - m) ht (hg.sub continuous_const) hd h
    · have hneg (z : ℝ) : -f z - -f t = (z - t) * (m - g z) := by
        linarith only [hd z]
      have hw := flat_at_max (f := fun z => -f z) (g := fun z => m - g z) ht
        (continuous_const.sub hg) hneg (fun z h' => neg_le_neg (h z h'))
      exact sub_eq_zero.mpr (sub_eq_zero.mp hw).symm
  refine ⟨t, ht, ?_⟩
  rw [← hgt, sub_eq_zero.mp hv, ← hmul]
  exact SameSign.scale m (sub_pos.mpr hab)

lemma SameSign.positive {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : SameSign u v :=
  ⟨iff_of_false (not_le.mpr hu) (not_le.mpr hv), iff_of_true hu.le hv.le⟩

lemma SameSign.negative {u v : ℝ} (hu : u < 0) (hv : v < 0) : SameSign u v :=
  ⟨iff_of_true hu.le hv.le, iff_of_false (not_le.mpr hu) (not_le.mpr hv)⟩

def Compatible (l r : ℝ) : Prop := (l ≤ 0 ∧ r ≤ 0) ∨ (0 ≤ l ∧ 0 ≤ r)

lemma Compatible.transfer {l r c d : ℝ} (h : Compatible l r)
    (hl : SameSign l c) (hr : SameSign r d) : Compatible c d := by
  rcases h with h | h
  · exact Or.inl ⟨hl.1.mp h.1, hr.1.mp h.2⟩
  · exact Or.inr ⟨hl.2.mp h.1, hr.2.mp h.2⟩

def Straddles (l m r : ℝ) : Prop := (l < m ∧ m < r) ∨ (r < m ∧ m < l)

lemma not_compatible {l r : ℝ} (h : ¬ Compatible l r) : Straddles l 0 r := by
  rcases le_total l 0 with hl | hl
  · have hr : 0 < r := lt_of_not_ge (fun hr => h (Or.inl ⟨hl, hr⟩))
    exact Or.inl ⟨lt_of_not_ge (fun he => h (Or.inr ⟨he, hr.le⟩)), hr⟩
  · have hr : r < 0 := lt_of_not_ge (fun hr => h (Or.inr ⟨hl, hr⟩))
    exact Or.inr ⟨hr, lt_of_not_ge (fun he => h (Or.inl ⟨he, hr.le⟩))⟩

lemma inside_value {a b v : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hab : a < b)
    (h : Straddles (f a) v (f b)) : ∃ t ∈ Set.Ioo a b, f t = v := by
  have hex : ∃ t ∈ Set.Icc a b, f t = v := by
    rcases h with h | h
    · exact intermediate_value_Icc hab.le hf.continuousOn
        (show v ∈ Set.Icc (f a) (f b) from ⟨h.1.le, h.2.le⟩)
    · exact intermediate_value_Icc' hab.le hf.continuousOn
        (show v ∈ Set.Icc (f b) (f a) from ⟨h.1.le, h.2.le⟩)
  obtain ⟨t, ht, he⟩ := hex
  have hne : f a ≠ v ∧ f b ≠ v := by
    rcases h with h | h
    · exact ⟨h.1.ne, h.2.ne'⟩
    · exact ⟨h.2.ne', h.1.ne⟩
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun ha => hne.1 ((congrArg f ha).trans he)),
    lt_of_le_of_ne ht.2 (fun hb => hne.2 ((congrArg f hb.symm).trans he))⟩, he⟩

lemma inside_sign {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hab : a < b)
    (h : ¬ Compatible (f a) (f b)) (v : ℝ) :
    ∃ t ∈ Set.Ioo a b, SameSign v (f t) := by
  have pick (l r : ℝ) (hl : l < 0) (hr : 0 < r) :
      ∃ w : ℝ, (l < w ∧ w < r) ∧ SameSign v w := by
    rcases lt_trichotomy v 0 with hv | hv | hv
    · exact ⟨l / 2, ⟨by linarith, by linarith⟩, SameSign.negative hv (by linarith)⟩
    · exact ⟨0, ⟨hl, hr⟩, by rw [hv]; exact SameSign.refl _⟩
    · exact ⟨r / 2, ⟨by linarith, by linarith⟩, SameSign.positive hv (by linarith)⟩
  have hw : ∃ w : ℝ, Straddles (f a) w (f b) ∧ SameSign v w := by
    rcases not_compatible h with h' | h'
    · obtain ⟨w, h₁, h₂⟩ := pick _ _ h'.1 h'.2
      exact ⟨w, Or.inl h₁, h₂⟩
    · obtain ⟨w, h₁, h₂⟩ := pick _ _ h'.1 h'.2
      exact ⟨w, Or.inr h₁, h₂⟩
  obtain ⟨w, hw₁, hw₂⟩ := hw
  obtain ⟨t, ht, he⟩ := inside_value hf hab hw₁
  exact ⟨t, ht, by rw [he]; exact hw₂⟩

/-- The two successive increments have the same sign, including the case
where both vanish. -/
def Mid (l m r : ℝ) : Prop := SameSign (m - l) (r - m)

lemma Mid.rev {l m r : ℝ} (h : Mid l m r) : Mid r m l := by
  simp only [Mid, SameSign, sub_nonpos, sub_nonneg] at h ⊢
  exact ⟨h.2.symm, h.1.symm⟩

lemma Mid.signs {l m r : ℝ} (h : Mid l m r) (hc : Compatible l r) :
    (m ≤ 0 ↔ l ≤ 0 ∧ r ≤ 0) ∧ (0 ≤ m ↔ 0 ≤ l ∧ 0 ≤ r) := by
  simp only [Mid, SameSign, sub_nonpos, sub_nonneg] at h
  constructor
  · constructor
    · intro hm
      rcases hc with h' | h'
      · exact h'
      · exact ⟨(h.2.mpr (hm.trans h'.2)).trans hm, (h.1.mp (hm.trans h'.1)).trans hm⟩
    · rintro ⟨hl, hr⟩
      rcases le_total m l with hml | hlm
      · exact hml.trans hl
      · exact (h.2.mp hlm).trans hr
  · constructor
    · intro hm
      rcases hc with h' | h'
      · exact ⟨hm.trans (h.1.mpr (h'.2.trans hm)), hm.trans (h.2.mp (h'.1.trans hm))⟩
      · exact h'
    · rintro ⟨hl, hr⟩
      rcases le_total l m with hlm | hml
      · exact hl.trans hlm
      · exact hr.trans (h.1.mp hml)

lemma Mid.match_sign {l m r c u d : ℝ} (h : Mid l m r) (k : Mid c u d)
    (hc : Compatible l r) (hl : SameSign l c) (hr : SameSign r d) : SameSign m u := by
  have h₁ := h.signs hc
  have h₂ := k.signs (hc.transfer hl hr)
  exact ⟨h₁.1.trans ((and_congr hl.1 hr.1).trans h₂.1.symm),
    h₁.2.trans ((and_congr hl.2 hr.2).trans h₂.2.symm)⟩

lemma reversed_increments {l r c d : ℝ} (hl : SameSign l c) (hr : SameSign r d)
    (h : SameSign (r - l) (c - d)) : SameSign l r := by
  simp only [SameSign, sub_nonpos, sub_nonneg] at h
  rcases le_total r l with he | he
  · have hcd := h.1.mp he
    exact ⟨⟨fun h' => he.trans h', fun h' => hl.1.mpr (hcd.trans (hr.1.mp h'))⟩,
      ⟨fun h' => hr.2.mpr ((hl.2.mp h').trans hcd), fun h' => h'.trans he⟩⟩
  · have hdc := h.2.mp he
    exact ⟨⟨fun h' => hr.1.mpr (hdc.trans (hl.1.mp h')), fun h' => he.trans h'⟩,
      ⟨fun h' => h'.trans he, fun h' => hl.2.mpr ((hr.2.mp h').trans hdc)⟩⟩

section Gaps

variable {S : Set (ParamPoly ι)} {x y : ι → ℝ} {a b c d : ℝ}
    {D : ParamPoly ι → ParamPoly ι} {p q : ParamPoly ι}

lemma gap_endpoints (hab : a < b) (hg : ∀ z ∈ Set.Ioo a b, ¬ Marked S x z)
    (hq : q ∈ S) : Compatible (peval x a q) (peval x b q) := by
  by_contra h
  obtain ⟨t, ht, he⟩ := inside_value (peval_cont q x) hab (not_compatible h)
  refine hg t ht ⟨q, hq, he, a, ?_⟩
  rcases not_compatible h with k | k
  · exact k.1.ne
  · exact k.2.ne'

lemma gap_sign (hg : ∀ z ∈ Set.Ioo a b, ¬ Marked S x z)
    (hq : q ∈ S) {t u : ℝ} (ht : t ∈ Set.Ioo a b) (hu : u ∈ Set.Ioo a b) :
    SameSign (peval x t q) (peval x u q) := by
  apply same_sign_between_cuts (peval_cont q x)
  intro r hr
  rcases le_or_gt r a with h | h
  · exact SameSign.positive (sub_pos.mpr (h.trans_lt ht.1)) (sub_pos.mpr (h.trans_lt hu.1))
  rcases le_or_gt b r with k | k
  · exact SameSign.negative (sub_neg.mpr (ht.2.trans_le k)) (sub_neg.mpr (hu.2.trans_le k))
  exact False.elim (hg r ⟨h, k⟩ ⟨q, hq, hr⟩)

lemma mid_of_slopes (hs : Secants D) {v t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hv : ∀ z ∈ Set.Ioo a b, SameSign v (peval x z (D q))) :
    Mid (peval x a q) (peval x t q) (peval x b q) := by
  obtain ⟨l, hl, h₁⟩ := hs q x a t ht.1
  obtain ⟨r, hr, h₂⟩ := hs q x t b ht.2
  have hL := hv l ⟨hl.1, hl.2.trans ht.2⟩
  have hR := hv r ⟨ht.1.trans hr.1, hr.2⟩
  exact (hL.trans h₁).symm.trans (hR.trans h₂)

lemma match_midpoints (hs : Secants D)
    (hg : ∀ z ∈ Set.Ioo a b, ¬ Marked S x z) (hd : D q ∈ S)
    (hder : ∀ z ∈ Set.Ioo a b, ∀ w ∈ Set.Ioo c d,
      SameSign (peval x z (D q)) (peval y w (D q)))
    {t u : ℝ} (ht : t ∈ Set.Ioo a b) (hu : u ∈ Set.Ioo c d) :
    Mid (peval x a q) (peval x t q) (peval x b q) ∧
    Mid (peval y c q) (peval y u q) (peval y d q) := by
  exact ⟨mid_of_slopes (q := q) (x := x) (v := peval x t (D q)) hs ht
      (fun _ hz => gap_sign hg hd ht hz),
    mid_of_slopes (q := q) (x := y) (v := peval x t (D q)) hs hu (hder t ht)⟩

/-- Before proving endpoint order, allow either correspondence. Signs in
the old family agree everywhere in the two open intervals. -/
lemma old_signs (hD : Descends D) (hs : Secants D) (hp : Prepared D p S)
    (hg : ∀ z ∈ Set.Ioo a b, ¬ Marked S x z)
    (he : (Matches S x y a c ∧ Matches S x y b d) ∨
          (Matches S x y a d ∧ Matches S x y b c)) :
    ∀ t ∈ Set.Ioo a b, ∀ u ∈ Set.Ioo c d, Matches S x y t u := by
  have aux : ∀ n : ℕ, ∀ q ∈ S, q.natDegree ≤ n →
      ∀ t ∈ Set.Ioo a b, ∀ u ∈ Set.Ioo c d,
        SameSign (peval x t q) (peval y u q) := by
    have base (q : ParamPoly ι) (hq : q ∈ S) (hz : q.natDegree = 0) (t u : ℝ) :
        SameSign (peval x t q) (peval y u q) := by
      rcases he with h | h
      · simpa only [peval_degree_zero hz] using h.1 q hq
      · simpa only [peval_degree_zero hz] using h.1 q hq
    intro n
    induction n with
    | zero =>
      intro q hq hn t ht u hu
      exact base q hq (Nat.eq_zero_of_le_zero hn) t u
    | succ n ih =>
      intro q hq hn t ht u hu
      by_cases hz : q.natDegree = 0
      · exact base q hq hz t u
      have hpos := Nat.pos_of_ne_zero hz
      have hd := hp.derived q hq hpos
      have hlow := Nat.le_of_lt_succ ((hD q hpos).trans_le hn)
      obtain ⟨hx, hy⟩ := match_midpoints (q := q) (y := y) hs hg hd
        (ih (D q) hd hlow) ht hu
      have hc := gap_endpoints (ht.1.trans ht.2) hg hq
      rcases he with h | h
      · exact hx.match_sign hy hc (h.1 q hq) (h.2 q hq)
      · exact hx.match_sign hy.rev hc (h.1 q hq) (h.2 q hq)
  intro t ht u hu q hq
  exact aux _ q hq le_rfl t ht u hu

/-- Two endpoint zeros force an interior zero of the derivative. In a gap
this derivative must vanish identically, so the original specialization
vanishes identically as well. -/
lemma zeros_force_zero (hs : Secants D) (hp : Prepared D p S)
    (hab : a < b) (hg : ∀ z ∈ Set.Ioo a b, ¬ Marked S x z) (hq : q ∈ S)
    (ha : peval x a q = 0) (hb : peval x b q = 0) :
    ∀ v : ℝ, peval x v q = 0 := by
  by_cases hz : q.natDegree = 0
  · intro v
    simpa only [peval_degree_zero hz] using ha
  have hd := hp.derived q hq (Nat.pos_of_ne_zero hz)
  obtain ⟨t, ht, hsign⟩ := hs q x a b hab
  have hzero := hsign.zero_iff.mpr (sub_eq_zero.mpr (hb.trans ha.symm))
  have hall (w : ℝ) : peval x w (D q) = 0 := by
    by_contra hn
    exact hg t ht ⟨D q, hd, hzero, w, hn⟩
  have eq (u v : ℝ) (huv : u < v) : peval x v q = peval x u q := by
    obtain ⟨w, _, he⟩ := hs q x u v huv
    exact sub_eq_zero.mp (he.zero_iff.mp (hall w))
  intro v
  rcases lt_trichotomy a v with h | h | h
  · exact (eq a v h).trans ha
  · rw [← h]; exact ha
  · exact (eq v a h).symm.trans ha

/-- Reversing or collapsing the matched endpoints would preserve every old
sign across the gap. A marked endpoint rules that out. When neither
endpoint is marked, their prescribed images are zero and one. -/
lemma ordered_ends (hD : Descends D) (hs : Secants D) (hp : Prepared D p S)
    (hab : a < b) (hg : ∀ z ∈ Set.Ioo a b, ¬ Marked S x z)
    (hl : a = 0 ∧ c = 0 ∨ Marked S x a) (hr : b = 1 ∧ d = 1 ∨ Marked S x b)
    (ha : Matches S x y a c) (hb : Matches S x y b d) : c < d := by
  by_contra hn
  have agree (q : ParamPoly ι) (hq : q ∈ S) :
      SameSign (peval x a q) (peval x b q) := by
    rcases eq_or_lt_of_le (le_of_not_gt hn) with he | he
    · have h := hb q hq
      rw [he] at h
      exact (ha q hq).trans h.symm
    by_cases hz : q.natDegree = 0
    · rw [peval_degree_zero hz, peval_degree_zero hz]
      exact SameSign.refl _
    obtain ⟨z, hz', h₁⟩ := hs q x a b hab
    obtain ⟨w, hw, h₂⟩ := hs q y d c he
    have hswap : (Matches S x y a d ∧ Matches S x y b c) ∨
        (Matches S x y a c ∧ Matches S x y b d) := Or.inr ⟨ha, hb⟩
    have hsign := old_signs hD hs hp hg hswap z hz' w hw (D q)
      (hp.derived q hq (Nat.pos_of_ne_zero hz))
    exact reversed_increments (ha q hq) (hb q hq) (h₁.symm.trans (hsign.trans h₂))
  rcases hl with hl | ⟨q, hq, hzero, v, hv⟩
  · rcases hr with hr | ⟨q, hq, hzero, v, hv⟩
    · exact hn (by rw [hl.2, hr.2]; exact zero_lt_one)
    · exact hv (zeros_force_zero hs hp hab hg hq ((agree q hq).zero_iff.mpr hzero) hzero v)
  · exact hv (zeros_force_zero hs hp hab hg hq hzero ((agree q hq).zero_iff.mp hzero) v)

/-- If the new polynomial's endpoint signs are compatible, its interior
sign follows from the derivative comparison. Opposite signs instead give
all three signs by the intermediate value theorem. -/
lemma secants_gap_rule (hD : Descends D) (hs : Secants D) : GapRule D := by
  intro p S hpos hd hp x y a t b c d ha hat htb hb hc hd' hl hr hg hleft hright
  have ht : t ∈ Set.Ioo a b := ⟨hat, htb⟩
  have hl' : Matches S x y a c := hleft.restrict (Set.subset_insert _ _)
  have hr' : Matches S x y b d := hright.restrict (Set.subset_insert _ _)
  have hcd := ordered_ends hD hs hp (hat.trans htb) hg hl hr hl' hr'
  have hm := old_signs (c := c) (d := d) (y := y) hD hs hp hg (Or.inl ⟨hl', hr'⟩)
  have hpl := hleft p (Set.mem_insert _ _)
  have hpr := hright p (Set.mem_insert _ _)
  have hex : ∃ u ∈ Set.Ioo c d, SameSign (peval x t p) (peval y u p) := by
    by_cases h : Compatible (peval x a p) (peval x b p)
    · obtain ⟨u, hcu, hud⟩ := exists_between hcd
      have hu : u ∈ Set.Ioo c d := ⟨hcu, hud⟩
      obtain ⟨hx, hy⟩ := match_midpoints (q := p) (y := y) hs hg hd
        (fun z hz w hw => hm z hz w hw (D p) hd) ht hu
      exact ⟨u, hu, hx.match_sign hy h hpl hpr⟩
    · exact inside_sign (peval_cont p y) hcd
        (fun h' => h (h'.transfer hpl.symm hpr.symm)) (peval x t p)
  obtain ⟨u, hu, hsign⟩ := hex
  exact ⟨u, ⟨hc.1.trans_lt hu.1, hu.2.trans_le hd'.2⟩, (hm t ht u hu).insert hsign⟩

end Gaps

lemma orderedField_ominimal : orderedField.OMinimal := by
  apply orderedField_ominimal_of_gap_rules
  intro κ
  obtain ⟨D, hD, hs⟩ := exists_secants κ
  exact ⟨D, hD, secants_gap_rule hD hs⟩

end QE

end FE209

open FE209

/-- Negative answer to the pilot question of Bolte, Gaubert and Vigeral.
There is an o-minimal base for the fixed primitives. The same game works
over every o-minimal base, and its attained mixed operator has no definable
graph in any o-minimal extension. -/
theorem resolution :
    orderedField.OMinimal ∧
    (∀ R : RealExpansion, R.OMinimal →
      AdmissibleGame R ∧ (∃! T : V → V, IsMaxMinOperator T) ∧
      ¬ (∃ S : RealExpansion, S.Extends R ∧ S.OMinimal ∧
        ∃ T : V → V, IsMaxMinOperator T ∧ S.Defines (operatorGraph T))) ∧
    (∀ T : V → V, IsMaxMinOperator T →
      ∀ t : ℝ, (0 < t ∧ t ≤ 1 ∧ T (axis t) 0 = T (axis t) 1) ↔ t ∈ Set.range FE209.q) ∧
    (∀ n : ℕ, IsLeast (optimalSupportSizes n) (n + 1)) := by
  exact ⟨FE209.QE.orderedField_ominimal, fun R _ => counterexample_over R,
    fun T hT => ((maxMinOperator_iff T).mp hT).coincidence_iff, sharp_support⟩

#print axioms resolution

end
