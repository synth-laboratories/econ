
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

open MeasureTheory

namespace FE262

abbrev Action := Set.Icc (0 : ℝ) 1
abbrev Agent := Set.Icc (0 : ℝ) 1

def a0 : Action := ⟨0, le_rfl, zero_le_one⟩
def a1 : Action := ⟨1, zero_le_one, le_rfl⟩

/-- The mass at action 1 is q. The initial law will be law (1/2). -/
def law (q : ℝ) : Measure Action :=
  ENNReal.ofReal (1 - q) • Measure.dirac a0 +
  ENNReal.ofReal q • Measure.dirac a1

/-- The population statistic will be the mass at action 1 at type 0,
clipped to [0,1/2] to extend the payoff to signed measures. -/
def clip (s : ℝ) : ℝ := max 0 (min s (1 / 2))

theorem clip_mem (s : ℝ) : clip s ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem clip_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) : clip s = s := by
  unfold clip
  rw [min_eq_left hs.2, max_eq_right hs.1]

def gap (q : ℝ) : ℝ := 4 * q * (1 - 2 * q)

def valueAt (q x : ℝ) : ℝ := 2 - gap q * x

/-- A fixed polynomial payoff, independent of the discount. -/
def payoffAt (q x : ℝ) : ℝ := valueAt q x - (1 - 2 * q) ^ 2 * x ^ 2

def meanAt (q : ℝ) : ℝ := (1 - q) * valueAt q 0 + q * valueAt q 1

def denominator (q δ x : ℝ) : ℝ := δ - valueAt q x + meanAt q

def branchDiscount (q : ℝ) : ℝ := 8 * (1 - q) * q ^ 2

/-- The balanced law works at every positive discount. The second
branch has its discount determined by its mass at action 1. -/
structure Branch (q δ : ℝ) : Prop where
  pos : 0 < q
  half : q ≤ 1 / 2
  discount_pos : 0 < δ
  link : q = 1 / 2 ∨ δ = branchDiscount q

theorem small_branches (d : ℝ) (hd : 0 < d) :
    ∃ δ q : ℝ, 0 < δ ∧ δ < d ∧ q < 1 / 2 ∧ Branch q δ ∧ Branch (1 / 2) δ := by
  let q : ℝ := min (1 / 4) (d / 8)
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have hquarter : q ≤ 1 / 4 := min_le_left _ _
  have hsmall : q ≤ d / 8 := min_le_right _ _
  have hhalf : q < 1 / 2 := by linarith
  have hp : 0 < 1 - q := by linarith
  have hδ : 0 < branchDiscount q := by
    unfold branchDiscount
    positivity
  have hlt : branchDiscount q < d := by
    calc
      branchDiscount q ≤ 8 * q ^ 2 := by
        unfold branchDiscount
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg q)
      _ < d := by nlinarith [mul_pos hq hp]
  exact ⟨branchDiscount q, q, hδ, hlt, hhalf,
    ⟨hq, hhalf.le, hδ, Or.inr rfl⟩,
    ⟨by norm_num, le_rfl, hδ, Or.inl rfl⟩⟩

theorem gap_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 ≤ gap q := by
  unfold gap
  exact mul_nonneg (mul_nonneg (by norm_num) hq.1) (by linarith [hq.2])

theorem gap_le (q : ℝ) : gap q ≤ 1 := by
  unfold gap
  nlinarith [sq_nonneg (4 * q - 1)]

theorem scalar_bounds {q x : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    payoffAt q x ∈ Set.Icc (0 : ℝ) 4 ∧ valueAt q x ∈ Set.Icc (0 : ℝ) 4 := by
  have hg := gap_nonneg hq
  have h₁ := mul_nonneg hg hx.1
  have h₂ := mul_le_mul_of_nonneg_left hx.2 hg
  have h₃ := gap_le q
  have h₄ := mul_nonneg (sq_nonneg (1 - 2 * q)) (sq_nonneg x)
  have ha : (1 - 2 * q) ^ 2 ≤ 1 := by
    nlinarith [hq.1, mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]
  have hb : x ^ 2 ≤ 1 := by
    nlinarith [hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have h₅ := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  unfold payoffAt valueAt
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem ratio_of_product {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : a = b * c) : 0 < c ∧ a / c = b := by
  have hc : 0 < c := by
    by_contra h
    have hn := mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt h)
    linarith
  exact ⟨hc, (div_eq_iff hc.ne').2 he⟩

theorem left_density {q δ : ℝ} (h : Branch q δ) :
    0 < denominator q δ 0 ∧ δ / denominator q δ 0 = 2 * (1 - q) := by
  refine ratio_of_product h.discount_pos (by linarith [h.half]) ?_
  rcases h.link with he | he <;> rw [he] <;>
    simp only [denominator, meanAt, valueAt, gap, branchDiscount] <;> ring

theorem right_density {q δ : ℝ} (h : Branch q δ) :
    0 < denominator q δ 1 ∧ δ / denominator q δ 1 = 2 * q := by
  refine ratio_of_product h.discount_pos (by linarith [h.pos]) ?_
  rcases h.link with he | he <;> rw [he] <;>
    simp only [denominator, meanAt, valueAt, gap, branchDiscount] <;> ring

theorem denominator_pos {q δ x : ℝ} (h : Branch q δ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < denominator q δ x := by
  have hzero := (left_density h).1
  have hg := gap_nonneg (q := q) ⟨h.pos.le, h.half⟩
  have hn := mul_nonneg hg hx.1
  unfold denominator valueAt at hzero ⊢
  linarith

/-- The value equation holds at every action, including all actions
outside the support of the initial law. -/
theorem scalar_value_equation {q δ x : ℝ} (h : Branch q δ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    valueAt q x = payoffAt q x + (1 / (2 * δ)) *
      ((1 - q) * (max (valueAt q 0 - valueAt q x) 0) ^ 2 +
        q * (max (valueAt q 1 - valueAt q x) 0) ^ 2) := by
  have hg := gap_nonneg (q := q) ⟨h.pos.le, h.half⟩
  have hzero : valueAt q 0 - valueAt q x = gap q * x := by
    unfold valueAt
    ring
  have hone : valueAt q 1 - valueAt q x ≤ 0 := by
    unfold valueAt
    linarith [mul_le_mul_of_nonneg_left hx.2 hg]
  rw [hzero, max_eq_left (mul_nonneg hg hx.1), max_eq_right hone]
  have hc : (1 - q) * (gap q * x) ^ 2 + q * (0 : ℝ) ^ 2 =
      2 * δ * ((1 - 2 * q) ^ 2 * x ^ 2) := by
    rcases h.link with he | he <;> rw [he] <;>
      simp only [gap, branchDiscount] <;> ring
  have hd : 2 * δ ≠ 0 := ne_of_gt (mul_pos (by norm_num) h.discount_pos)
  rw [hc, ← mul_assoc, one_div, inv_mul_cancel₀ hd, one_mul]
  unfold payoffAt
  ring

end FE262


namespace FE262

theorem half_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) :=
  ⟨by norm_num, le_rfl⟩

theorem law_probability {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsProbabilityMeasure (law q) := by
  have hp : 0 ≤ 1 - q := by linarith [hq.2]
  constructor
  simp only [law, add_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp hq.1, sub_add_cancel, ENNReal.ofReal_one]

private theorem integrable_atom (a : Action) (w : ℝ) (f : Action → ℝ) :
    Integrable f (ENNReal.ofReal w • Measure.dirac a) := by
  have hf : Integrable f (Measure.dirac a) := by
    apply integrable_dirac
    simp
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem integrable_law (q : ℝ) (f : Action → ℝ) : Integrable f (law q) := by
  exact (integrable_atom a0 (1 - q) f).add_measure (integrable_atom a1 q f)

theorem law_integral {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (f : Action → ℝ) :
    (∫ x, f x ∂(law q)) = (1 - q) * f a0 + q * f a1 := by
  have hp : 0 ≤ 1 - q := by linarith [hq.2]
  unfold law
  rw [integral_add_measure (integrable_atom a0 (1 - q) f) (integrable_atom a1 q f)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal hq.1, smul_eq_mul]

theorem law_mass {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (E : Set Action) (hE : MeasurableSet E) :
    (law q E).toReal = (1 - q) * E.indicator (fun _ => (1 : ℝ)) a0 +
      q * E.indicator (fun _ => (1 : ℝ)) a1 := by
  rw [← law_integral hq (E.indicator (fun _ => (1 : ℝ))), integral_indicator hE,
    setIntegral_const, smul_eq_mul, mul_one]
  rfl

/-- The literal density identity on every Borel set. -/
theorem law_density {q δ : ℝ} (h : Branch q δ)
    (E : Set Action) (hE : MeasurableSet E) :
    (law q E).toReal = ∫ x in E, δ / denominator q δ x.val ∂(law (1 / 2)) := by
  have hq : q ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨h.pos.le, h.half⟩
  have hl : δ / denominator q δ a0.val = 2 * (1 - q) := (left_density h).2
  have hr : δ / denominator q δ a1.val = 2 * q := (right_density h).2
  rw [law_mass hq E hE, ← integral_indicator hE, law_integral half_mem]
  by_cases h0 : a0 ∈ E <;> by_cases h1 : a1 ∈ E <;>
    simp [Set.indicator, h0, h1, hl, hr] <;> ring

/-- All bounded Borel tests used in the total variation norm. -/
structure BorelTest where
  fn : Action → ℝ
  meas : Measurable fn
  bound : ∀ x, |fn x| ≤ 1

/-- The indicator of the singleton containing action 1. -/
def massTest : BorelTest where
  fn := ({a1} : Set Action).indicator (fun _ => (1 : ℝ))
  meas := measurable_const.indicator (measurableSet_singleton a1)
  bound := by
    intro x
    by_cases h : x = a1 <;> simp [Set.indicator, h]

theorem massTest_law {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (∫ x, massTest.fn x ∂(law q)) = q := by
  have hne : a0 ≠ a1 := by
    intro h
    have he : (0 : ℝ) = 1 := congrArg (fun x : Action => x.val) h
    exact zero_ne_one he
  rw [law_integral hq]
  simp [massTest, hne]

/-- Total variation distance in the convention with tests bounded by one. -/
def tvDistance (μ ν : Measure Action) : ℝ :=
  sSup (Set.range fun f : BorelTest =>
    |(∫ x, f.fn x ∂μ) - (∫ x, f.fn x ∂ν)|)

theorem tvDistance_self_le (μ : Measure Action) : tvDistance μ μ ≤ 0 := by
  unfold tvDistance
  refine csSup_le ⟨_, massTest, rfl⟩ ?_
  rintro _ ⟨f, rfl⟩
  simp

/-- Probability laws indexed continuously in total variation by the type. -/
structure Profile where
  lawAt : Agent → Measure Action
  probability : ∀ y, IsProbabilityMeasure (lawAt y)
  continuousTV : ∀ y : Agent, ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∀ v : Agent, |v.val - y.val| < η →
      tvDistance (lawAt v) (lawAt y) < ε

/-- A signed measure is represented extensionally by its integrals against
all bounded Borel tests, with a difference of two finite positive measures
witnessing that representation. The bound is uniform over types and tests.
No regularity in the type variable is imposed on the signed ball. -/
structure SignedBall where
  eval : Agent → BorelTest → ℝ
  signed : ∀ v, ∃ μ ν : Measure Action, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    ∀ f : BorelTest, eval v f = (∫ x, f.fn x ∂μ) - (∫ x, f.fn x ∂ν)
  bound : ∀ v f, |eval v f| ≤ 2

/-- The supremum of the total variation distances over all types. -/
def familyTV (m n : SignedBall) : ℝ :=
  sSup (Set.range fun p : Agent × BorelTest =>
    |m.eval p.1 p.2 - n.eval p.1 p.2|)

theorem test_le_familyTV (m n : SignedBall) (v : Agent) (f : BorelTest) :
    |m.eval v f - n.eval v f| ≤ familyTV m n := by
  unfold familyTV
  refine le_csSup ?_ ⟨(v, f), rfl⟩
  refine ⟨4, ?_⟩
  rintro _ ⟨⟨w, g⟩, rfl⟩
  change |m.eval w g - n.eval w g| ≤ 4
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp (m.bound w g)
  obtain ⟨hn₁, hn₂⟩ := abs_le.mp (n.bound w g)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem test_probability_bound (μ : Measure Action) [IsProbabilityMeasure μ]
    (f : BorelTest) : |(∫ x, f.fn x ∂μ)| ≤ 1 := by
  have hb : ∀ᵐ x ∂μ, ‖f.fn x‖ ≤ (1 : ℝ) := by
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact f.bound x
  simpa [Real.norm_eq_abs] using (norm_integral_le_of_norm_le_const hb)

/-- Every admissible profile is in the signed ball. -/
def Profile.population (m : Profile) : SignedBall where
  eval := fun v f => ∫ x, f.fn x ∂(m.lawAt v)
  signed := by
    intro v
    let _ : IsProbabilityMeasure (m.lawAt v) := m.probability v
    refine ⟨m.lawAt v, 0, inferInstance, inferInstance, ?_⟩
    intro f
    simp
  bound := by
    intro v f
    let _ : IsProbabilityMeasure (m.lawAt v) := m.probability v
    exact (test_probability_bound (m.lawAt v) f).trans (by norm_num)

def constantProfile (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) : Profile where
  lawAt := fun _ => law q
  probability := fun _ => law_probability hq
  continuousTV := by
    intro y ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro v _
    exact lt_of_le_of_lt (tvDistance_self_le (law q)) hε

/-- Economic primitives are chosen before the discount. -/
structure Primitives where
  initial : Profile
  M : ℝ
  positive : 0 < M
  U : Action → Agent → SignedBall → ℝ
  bounds : ∀ x y ν, U x y ν ∈ Set.Icc (0 : ℝ) M
  modulus : ∃ ω : ℝ → ℝ, Continuous ω ∧ Monotone ω ∧ ω 0 = 0 ∧
    ∀ (x z : Action) (y v : Agent) (ν : SignedBall),
      |U x y ν - U z v ν| ≤ ω (max |x.val - z.val| |y.val - v.val|)
  lipschitz : ∃ L : ℝ, 0 ≤ L ∧
    ∀ (x : Action) (y : Agent) (m n : SignedBall),
      |U x y m - U x y n| ≤ L * familyTV m n

def average (m : Profile) (Φ : Action → Agent → ℝ) (y : Agent) : ℝ :=
  ∫ z, Φ z y ∂(m.lawAt y)

/-- The two stationary equations, including the literal integrable density
and its almost everywhere positivity requirement. -/
structure Solution (g : Primitives) (δ : ℝ) (m : Profile)
    (Φ : Action → Agent → ℝ) : Prop where
  discount_pos : 0 < δ
  continuous : Continuous (fun p : Action × Agent => Φ p.1 p.2)
  bounds : ∀ x y, Φ x y ∈ Set.Icc (0 : ℝ) g.M
  positive_denominator : ∀ y, ∀ᵐ x ∂(g.initial.lawAt y),
    0 < δ - Φ x y + average m Φ y
  density_integrable : ∀ y,
    Integrable (fun x => δ / (δ - Φ x y + average m Φ y)) (g.initial.lawAt y)
  mass_equation : ∀ y (E : Set Action), MeasurableSet E →
    (m.lawAt y E).toReal =
      ∫ x in E, δ / (δ - Φ x y + average m Φ y) ∂(g.initial.lawAt y)
  value_equation : ∀ x y,
    Φ x y = g.U x y m.population + (1 / (2 * δ)) *
      (∫ z, (max (Φ z y - Φ x y) 0) ^ 2 ∂(m.lawAt y))

/-- The original at-most-one assertion with a primitive-dependent threshold. -/
def EventualUniqueness : Prop :=
  ∀ g : Primitives, ∃ d : ℝ, 0 < d ∧
    ∀ δ : ℝ, 0 < δ → δ < d →
    ∀ (m n : Profile) (Φ Ψ : Action → Agent → ℝ),
      Solution g δ m Φ → Solution g δ n Ψ →
      (∀ y, m.lawAt y = n.lawAt y) ∧ (∀ x y, Φ x y = Ψ x y)

private theorem clip_one_way (s t : ℝ) : clip s - clip t ≤ |s - t| := by
  by_cases ht : t ≤ 1 / 2
  · have hs : clip s ≤ max 0 s := max_le_max le_rfl (min_le_left _ _)
    have ht' : t ≤ clip t := by
      unfold clip
      rw [min_eq_left ht]
      exact le_max_right _ _
    have hb : max 0 s ≤ clip t + |s - t| := by
      refine max_le (add_nonneg (clip_mem t).1 (abs_nonneg _)) ?_
      linarith [le_abs_self (s - t)]
    linarith
  · have he : clip t = 1 / 2 := by
      unfold clip
      rw [min_eq_right (lt_of_not_ge ht).le,
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [(clip_mem s).2, abs_nonneg (s - t)]

theorem clip_lipschitz (s t : ℝ) : |clip s - clip t| ≤ |s - t| := by
  have h := clip_one_way t s
  rw [abs_sub_comm t s] at h
  exact abs_le.mpr ⟨by linarith, clip_one_way s t⟩

theorem payoff_action_lipschitz {q x z : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |payoffAt q x - payoffAt q z| ≤ 3 * |x - z| := by
  have ha : (1 - 2 * q) ^ 2 ≤ 1 := by
    nlinarith [hq.1, mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]
  have hp := mul_nonneg (sq_nonneg (1 - 2 * q)) (add_nonneg hx.1 hz.1)
  have hb := mul_le_mul ha (add_le_add hx.2 hz.2)
    (add_nonneg hx.1 hz.1) (by norm_num : (0 : ℝ) ≤ 1)
  have hc : gap q + (1 - 2 * q) ^ 2 * (x + z) ≤ 3 := by
    linarith [gap_le q]
  have he : payoffAt q x - payoffAt q z =
      (gap q + (1 - 2 * q) ^ 2 * (x + z)) * (z - x) := by
    unfold payoffAt valueAt
    ring
  rw [he, abs_mul, abs_of_nonneg (add_nonneg (gap_nonneg hq) hp), abs_sub_comm z x]
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

theorem payoff_statistic_lipschitz {q r x : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2)) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |payoffAt q x - payoffAt r x| ≤ 8 * |q - r| := by
  have ha : |8 * (q + r) - 4| ≤ 4 := by
    exact abs_le.mpr ⟨by linarith [hq.1, hr.1], by linarith [hq.2, hr.2]⟩
  have hb : |4 - 4 * (q + r)| ≤ 4 := by
    exact abs_le.mpr ⟨by linarith [hq.2, hr.2], by linarith [hq.1, hr.1]⟩
  have hx₁ : |x| ≤ 1 := by
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have hx₂ : |x ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hc : |(8 * (q + r) - 4) * x + (4 - 4 * (q + r)) * x ^ 2| ≤ 8 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul ha hx₁ (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 4)
    have h₂ := mul_le_mul hb hx₂ (abs_nonneg (x ^ 2)) (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have he : payoffAt q x - payoffAt r x =
      ((8 * (q + r) - 4) * x + (4 - 4 * (q + r)) * x ^ 2) * (q - r) := by
    unfold payoffAt valueAt gap
    ring
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

/-- The counterexample uses the same two initial atoms and the same
polynomial utility at every discount. -/
def fixedGame : Primitives where
  initial := constantProfile (1 / 2) half_mem
  M := 4
  positive := by norm_num
  U := fun x _ ν => payoffAt (clip (ν.eval a0 massTest)) x.val
  bounds := by
    intro x y ν
    exact (scalar_bounds (clip_mem (ν.eval a0 massTest)) x.property).1
  modulus := by
    refine ⟨fun t : ℝ => 3 * t, continuous_const.mul continuous_id, ?_, by norm_num, ?_⟩
    · intro a b hab
      exact mul_le_mul_of_nonneg_left hab (by norm_num)
    · intro x z y v ν
      exact (payoff_action_lipschitz (clip_mem (ν.eval a0 massTest))
        x.property z.property).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  lipschitz := by
    refine ⟨8, by norm_num, ?_⟩
    intro x y m n
    have hs := (clip_lipschitz (m.eval a0 massTest) (n.eval a0 massTest)).trans
      (test_le_familyTV m n a0 massTest)
    exact (payoff_statistic_lipschitz (clip_mem (m.eval a0 massTest))
      (clip_mem (n.eval a0 massTest)) x.property).trans
        (mul_le_mul_of_nonneg_left hs (by norm_num))

def candidateValue (q : ℝ) (x : Action) (_y : Agent) : ℝ := valueAt q x.val

theorem candidate_continuous (q : ℝ) :
    Continuous (fun p : Action × Agent => candidateValue q p.1 p.2) := by
  have hx : Continuous (fun p : Action × Agent => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  change Continuous (fun p : Action × Agent => (2 : ℝ) - gap q * p.1.val)
  exact continuous_const.sub (continuous_const.mul hx)

theorem candidate_average {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (y : Agent) :
    average (constantProfile q hq) (candidateValue q) y = meanAt q := by
  change (∫ z, valueAt q z.val ∂(law q)) = meanAt q
  rw [law_integral hq]
  rfl

theorem candidate_utility {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (x : Action) (y : Agent) :
    fixedGame.U x y (constantProfile q hq).population = payoffAt q x.val := by
  change payoffAt (clip (∫ z, massTest.fn z ∂(law q))) x.val = payoffAt q x.val
  rw [massTest_law hq, clip_eq hq]

/-- Each scalar branch gives a genuine stationary pair on the whole action
and type square. -/
theorem branch_solution {q δ : ℝ} (h : Branch q δ) :
    Solution fixedGame δ (constantProfile q ⟨h.pos.le, h.half⟩) (candidateValue q) := by
  have hq : q ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨h.pos.le, h.half⟩
  refine ⟨h.discount_pos, candidate_continuous q, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact (scalar_bounds hq x.property).2
  · intro y
    rw [candidate_average hq y]
    exact Filter.Eventually.of_forall fun x : Action => denominator_pos h x.property
  · intro y
    rw [candidate_average hq y]
    exact integrable_law (1 / 2) (fun x => δ / denominator q δ x.val)
  · intro y E hE
    rw [candidate_average hq y]
    exact law_density h E hE
  · intro x y
    rw [candidate_utility hq x y]
    change valueAt q x.val = payoffAt q x.val + (1 / (2 * δ)) *
      (∫ z, (max (valueAt q z.val - valueAt q x.val) 0) ^ 2 ∂(law q))
    rw [law_integral hq]
    exact scalar_value_equation h x.property

theorem distinct_laws {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hlt : q < 1 / 2) : law q ≠ law (1 / 2) := by
  intro he
  have h := massTest_law hq
  rw [he, massTest_law half_mem] at h
  exact hlt.ne h.symm

end FE262

open FE262

/-- A single fixed game has distinct stationary pairs at arbitrarily
small positive discounts. -/
theorem resolution : ¬ EventualUniqueness := by
  intro hu
  obtain ⟨d, hd, huniq⟩ := hu fixedGame
  obtain ⟨δ, q, hδ, hlt, hhalf, hq, hb⟩ := small_branches d hd
  have he := (huniq δ hδ hlt _ _ _ _ (branch_solution hq) (branch_solution hb)).1 a0
  change law q = law (1 / 2) at he
  exact distinct_laws ⟨hq.pos.le, hq.half⟩ hhalf he

#print axioms resolution

