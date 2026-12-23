import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Probability.Kernel.Representation
import Mathlib.Tactic.Choose
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Lattice


open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace FE229

noncomputable section

abbrev Price := Set.Icc (0 : ℝ) 1
abbrev Cube (n : ℕ) := Fin n → Price
abbrev Label (n : ℕ) := Fin (n + 1)
abbrev Market (n : ℕ) := Cube n × Cube n
abbrev Outcome (n : ℕ) := Market n × Label n

variable {n : ℕ}

def amount (p : Price) : ℝ := p.val
@[simp] lemma amount_nonneg (p : Price) : 0 ≤ amount p := p.property.1
@[simp] lemma amount_le_one (p : Price) : amount p ≤ 1 := p.property.2
@[fun_prop] lemma continuous_amount : Continuous amount := continuous_subtype_val

def outside (n : ℕ) : Label n := 0
def firm (i : Fin n) : Label n := i.succ

@[simp] lemma outside_ne_firm (i : Fin n) : outside n ≠ firm i := by
  intro h
  have := congrArg Fin.val h
  simp [outside, firm] at this

@[simp] lemma firm_inj {i j : Fin n} : firm i = firm j ↔ i = j := by
  simp [firm]

lemma label_cases (w : Label n) : w = outside n ∨ ∃ i, w = firm i := by
  refine Fin.cases ?_ (fun i ↦ ?_) w
  · exact Or.inl rfl
  · exact Or.inr ⟨i, rfl⟩

def value (x : Cube n) (w : Label n) : ℝ :=
  Fin.cases 0 (fun i ↦ amount (x i)) w

def utility (y : Market n) (w : Label n) : ℝ :=
  Fin.cases 0 (fun i ↦ amount (y.1 i) - amount (y.2 i)) w

@[simp] lemma value_outside (x : Cube n) : value x (outside n) = 0 := rfl
@[simp] lemma value_firm (x : Cube n) (i : Fin n) : value x (firm i) = amount (x i) := rfl
@[simp] lemma utility_outside (y : Market n) : utility y (outside n) = 0 := rfl
@[simp] lemma utility_firm (y : Market n) (i : Fin n) :
    utility y (firm i) = amount (y.1 i) - amount (y.2 i) := rfl

private def finiteMax {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :=
  s.sup' hs f

private lemma le_finiteMax {ι : Type*} {s : Finset ι} {hs : s.Nonempty} {f : ι → ℝ}
    {i : ι} (hi : i ∈ s) : f i ≤ finiteMax s hs f := Finset.le_sup' f hi

private lemma finiteMax_le {ι : Type*} {s : Finset ι} {hs : s.Nonempty} {f : ι → ℝ}
    {b : ℝ} (hb : ∀ i ∈ s, f i ≤ b) : finiteMax s hs f ≤ b :=
  Finset.sup'_le _ _ hb

private lemma continuous_finiteMax {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ finiteMax s hs (fun i ↦ f i x)) :=
  Continuous.finset_sup'_apply hs hf

private lemma abs_sub_finiteMax {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) {e : ℝ} (he : ∀ i ∈ s, |f i - g i| ≤ e) :
    |finiteMax s hs f - finiteMax s hs g| ≤ e := by
  rw [abs_le]
  constructor
  · have h : finiteMax s hs g ≤ finiteMax s hs f + e := finiteMax_le fun i hi ↦ by
      have h₁ := (abs_le.mp (he i hi)).1
      have h₂ : f i ≤ finiteMax s hs f := le_finiteMax hi
      linarith
    linarith
  · have h : finiteMax s hs f ≤ finiteMax s hs g + e := finiteMax_le fun i hi ↦ by
      have h₁ := (abs_le.mp (he i hi)).2
      have h₂ : g i ≤ finiteMax s hs g := le_finiteMax hi
      linarith
    linarith

private def rivals (i : Fin n) : Finset (Label n) := Finset.univ.erase (firm i)

private lemma mem_rivals (i : Fin n) (w : Label n) : w ∈ rivals i ↔ w ≠ firm i := by
  simp [rivals]

private lemma rivals_nonempty (i : Fin n) : (rivals i).Nonempty :=
  ⟨outside n, (mem_rivals i _).2 (outside_ne_firm i)⟩

def consumer (y : Market n) : ℝ :=
  finiteMax Finset.univ Finset.univ_nonempty (utility y)

def competing (i : Fin n) (y : Market n) : ℝ :=
  finiteMax (rivals i) (rivals_nonempty i) (utility y)

def threshold (i : Fin n) (y : Market n) : ℝ :=
  amount (y.1 i) - competing i y

def revenue (i : Fin n) (v : Outcome n) : ℝ :=
  if v.2 = firm i then amount (v.1.2 i) else 0

def producer (v : Outcome n) : ℝ :=
  Fin.cases 0 (fun i ↦ amount (v.1.2 i)) v.2

def gap (v : Outcome n) : ℝ := consumer v.1 - utility v.1 v.2

lemma utility_le_consumer (y : Market n) (w : Label n) : utility y w ≤ consumer y :=
  le_finiteMax (Finset.mem_univ w)

lemma gap_nonneg (v : Outcome n) : 0 ≤ gap v :=
  sub_nonneg.mpr (utility_le_consumer v.1 v.2)

lemma revenue_bounds (i : Fin n) (v : Outcome n) :
    0 ≤ revenue i v ∧ revenue i v ≤ 1 := by
  unfold revenue
  split <;> simp

lemma consumer_bounds (y : Market n) : 0 ≤ consumer y ∧ consumer y ≤ 1 := by
  constructor
  · simpa using utility_le_consumer y (outside n)
  · apply finiteMax_le
    intro w _
    rcases label_cases w with h | ⟨i, h⟩
    · simp [h]
    · rw [h, utility_firm]
      linarith [amount_le_one (y.1 i), amount_nonneg (y.2 i)]

lemma producer_eq_sum (v : Outcome n) : producer v = ∑ i, revenue i v := by
  rcases label_cases v.2 with h | ⟨i, h⟩
  · simp only [producer, revenue, h, outside_ne_firm, if_false, Finset.sum_const_zero]
    rfl
  · simp [producer, revenue, h, firm_inj, firm]

@[fun_prop] lemma continuous_utility (w : Label n) :
    Continuous (fun y : Market n ↦ utility y w) := by
  rcases label_cases w with h | ⟨i, h⟩
  · simpa only [h, utility_outside] using
      (continuous_const : Continuous (fun _ : Market n ↦ (0 : ℝ)))
  · simp only [h, utility_firm]
    fun_prop

@[fun_prop] lemma continuous_consumer : Continuous (consumer : Market n → ℝ) :=
  continuous_finiteMax _ _ _ (fun i _ ↦ continuous_utility i)

@[fun_prop] lemma continuous_competing (i : Fin n) : Continuous (competing i) :=
  continuous_finiteMax _ _ _ (fun j _ ↦ continuous_utility j)

@[fun_prop] lemma continuous_threshold (i : Fin n) : Continuous (threshold i) := by
  unfold threshold
  fun_prop

@[fun_prop] lemma continuous_revenue (i : Fin n) : Continuous (revenue i) := by
  apply continuous_prod_of_discrete_right.mpr
  intro w
  by_cases h : w = firm i
  · simpa [revenue, h] using
      (show Continuous (fun y : Market n ↦ amount (y.2 i)) by fun_prop)
  · simpa only [revenue, h, if_false] using
      (continuous_const : Continuous (fun _ : Market n ↦ (0 : ℝ)))

@[fun_prop] lemma continuous_producer : Continuous (producer : Outcome n → ℝ) := by
  simp only [funext producer_eq_sum]
  exact continuous_finsetSum _ (fun i _ ↦ continuous_revenue i)

@[fun_prop] lemma continuous_gap : Continuous (gap : Outcome n → ℝ) := by
  apply continuous_prod_of_discrete_right.mpr
  intro w
  exact continuous_consumer.sub (continuous_utility w)

def clip (a : ℝ) : ℝ := min 1 (max 0 a)

lemma clip_bounds (a : ℝ) : 0 ≤ clip a ∧ clip a ≤ 1 := by
  constructor <;> simp [clip]

lemma abs_sub_max_const (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (max_le_max_left c h)), abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total c a with h₁ | h₁
    · rw [max_eq_right h₁, max_eq_right (h₁.trans h)]
    · rw [max_eq_left h₁]
      have hh : max c b ≤ c + (b - a) := max_le (by linarith) (by linarith)
      linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max_left c h)), abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_total c b with h₁ | h₁
    · rw [max_eq_right h₁, max_eq_right (h₁.trans h)]
    · rw [max_eq_left h₁]
      have hh : max c a ≤ c + (a - b) := max_le (by linarith) (by linarith)
      linarith

lemma abs_sub_clip (a b : ℝ) : |clip a - clip b| ≤ |a - b| := by
  have h₁ := abs_sub_max_const (-1) (-(max 0 a)) (-(max 0 b))
  have hh (x : ℝ) : max (-1) (-max 0 x) = -(clip x) := by
    unfold clip
    rcases le_total 1 (max 0 x) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
  rw [hh, hh, neg_sub_neg, neg_sub_neg, abs_sub_comm (clip b), abs_sub_comm (max 0 b)] at h₁
  exact h₁.trans (abs_sub_max_const 0 a b)

@[fun_prop] lemma continuous_clip : Continuous clip := by
  unfold clip
  fun_prop

def Efficient (choose : Market n → Label n) : Prop :=
  ∀ y, utility y (choose y) = consumer y ∧
    ∀ w, utility y w = consumer y → value y.1 w ≤ value y.1 (choose y)

def favorite (i : Fin n) : Set (Cube n) :=
  {x | ∀ j : Fin n, j ≠ i → amount (x j) < amount (x i)}

def uniqueFavorite (μ : ProbabilityMeasure (Cube n)) : Prop :=
  ∀ᵐ x ∂(μ : Measure (Cube n)), ∃ i, x ∈ favorite i

def lawDecomposition (μ : ProbabilityMeasure (Cube n)) : Prop :=
  ∃ (atomic ac : Measure (Cube n)) (D : Set (Cube n)),
    D.Countable ∧ atomic Dᶜ = 0 ∧ ac ≪ volume ∧ (μ : Measure (Cube n)) = atomic + ac

def aggregateIC (μ : ProbabilityMeasure (Cube n)) : Prop :=
  ∀ (i : Fin n) (p : Price),
    amount p < sSup ((fun x : Cube n ↦ amount (x i)) '' favorite i) →
      amount p * ((μ : Measure (Cube n)) {x | x ∉ favorite i ∧ amount p ≤ amount (x i)}).toReal ≤
        ∫ x in favorite i, max (amount (x i) - amount p) 0 ∂(μ : Measure (Cube n))

def W (μ : ProbabilityMeasure (Cube n)) : ℝ :=
  ∫ x, finiteMax Finset.univ Finset.univ_nonempty (value x) ∂(μ : Measure (Cube n))

def L (μ : ProbabilityMeasure (Cube n)) : ℝ :=
  ∑ i : Fin n, ⨆ p : Price,
    amount p * ((μ : Measure (Cube n))
      {x | amount p ≤ threshold i (x, fun _ ↦ ⟨0, by simp⟩)}).toReal

def U (μ : ProbabilityMeasure (Cube n)) : ℝ :=
  ∑ i : Fin n, ⨆ p : Price,
    amount p * ((μ : Measure (Cube n)) {x | amount p ≤ amount (x i)}).toReal

def RegionB (μ : ProbabilityMeasure (Cube n)) (c s : ℝ) : Prop :=
  0 ≤ c ∧ L μ ≤ s ∧ c + s ≤ W μ ∧
    (c, s) ∉ closure (convexHull ℝ ({(0, W μ), (W μ - L μ, L μ), (0, U μ)} : Set (ℝ × ℝ)))

end

end FE229


namespace FE229

noncomputable section

variable {n : ℕ}

def mesh (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

def gridSize (k : ℕ) : ℕ := 2 ^ k
abbrev Node (k : ℕ) := Fin (gridSize k + 1)
abbrev GridCube (n k : ℕ) := Fin n → Node k
abbrev GridOutcome (n k : ℕ) := GridCube n k × (GridCube n k × Label n)

lemma gridSize_pos (k : ℕ) : 0 < gridSize k := by unfold gridSize; positivity
lemma mesh_pos (k : ℕ) : 0 < mesh k := by unfold mesh; positivity

lemma mesh_eq (k : ℕ) : mesh k = 1 / (gridSize k : ℝ) := by
  simp [mesh, gridSize]

lemma mesh_tendsto : Tendsto mesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def quotient (m : ℕ) (j : Fin (m + 1)) : Price :=
  if h : m = 0 then ⟨0, by simp⟩ else
    ⟨(j.val : ℝ) / m, div_nonneg (by positivity) (by positivity),
      (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).2
        (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩

@[simp] lemma amount_quotient {m : ℕ} (hm : m ≠ 0) (j : Fin (m + 1)) :
    amount (quotient m j) = (j.val : ℝ) / m := by simp [quotient, hm, amount]

def nodePrice (k : ℕ) : Node k → Price := quotient (gridSize k)

lemma amount_node (k : ℕ) (j : Node k) :
    amount (nodePrice k j) = (j.val : ℝ) / (gridSize k : ℝ) :=
  amount_quotient (gridSize_pos k).ne' j

def round (k : ℕ) (z : Price) : Node k :=
  ⟨⌊(gridSize k : ℝ) * amount z⌋₊,
    Nat.lt_succ_of_le (Nat.floor_le_of_le (by
      simpa using mul_le_mul_of_nonneg_left (amount_le_one z) (by positivity : 0 ≤ (gridSize k : ℝ))))⟩

lemma round_bounds (k : ℕ) (z : Price) :
    0 ≤ amount z - amount (nodePrice k (round k z)) ∧
      amount z - amount (nodePrice k (round k z)) < mesh k := by
  rw [amount_node, mesh_eq]
  have hm : (0 : ℝ) < gridSize k := by exact_mod_cast gridSize_pos k
  have h₁ := Nat.floor_le (mul_nonneg hm.le (amount_nonneg z))
  have h₂ := Nat.lt_floor_add_one ((gridSize k : ℝ) * amount z)
  change 0 ≤ amount z - (⌊(gridSize k : ℝ) * amount z⌋₊ : ℝ) / (gridSize k : ℝ) ∧
    amount z - (⌊(gridSize k : ℝ) * amount z⌋₊ : ℝ) / (gridSize k : ℝ) < 1 / (gridSize k : ℝ)
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hm).2 (by linarith only [h₁, mul_comm (amount z) (gridSize k : ℝ)]))
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hm]
    linarith only [h₂, mul_comm (amount z) (gridSize k : ℝ)]

@[fun_prop] lemma measurable_round (k : ℕ) : Measurable (round k) := by
  apply measurable_to_countable'
  intro j
  have h : round k ⁻¹' {j} =
      (fun z : Price ↦ (gridSize k : ℝ) * amount z) ⁻¹'
        Ico (j.val : ℝ) ((j.val : ℝ) + 1) := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_Ico, Fin.ext_iff]
    exact Nat.floor_eq_iff (mul_nonneg (by positivity) (amount_nonneg z))
  rw [h]
  exact measurableSet_Ico.preimage (by fun_prop)

def stateGrid (k : ℕ) (x : Cube n) : GridCube n k := fun i ↦ round k (x i)
def gridState (k : ℕ) (x : GridCube n k) : Cube n := fun i ↦ nodePrice k (x i)
def outcomeGrid (k : ℕ) (v : Outcome n) : GridOutcome n k :=
  (stateGrid k v.1.1, stateGrid k v.1.2, v.2)
def gridOutcome (k : ℕ) (g : GridOutcome n k) : Outcome n :=
  ((gridState k g.1, gridState k g.2.1), g.2.2)

@[fun_prop] lemma measurable_stateGrid (k : ℕ) : Measurable (stateGrid k : Cube n → _) := by
  unfold stateGrid
  exact Measurable.of_eval (fun _ ↦ by fun_prop)

@[fun_prop] lemma measurable_gridState (k : ℕ) : Measurable (gridState k : GridCube n k → _) :=
  measurable_of_countable _

@[fun_prop] lemma measurable_outcomeGrid (k : ℕ) : Measurable (outcomeGrid k : Outcome n → _) := by
  unfold outcomeGrid
  fun_prop

@[fun_prop] lemma measurable_gridOutcome (k : ℕ) : Measurable (gridOutcome k : GridOutcome n k → _) :=
  measurable_of_countable _

def Hat (d : ℕ) (a : Node d) (z : Price) : ℝ :=
  max 0 (1 - (gridSize d : ℝ) * |amount z - amount (nodePrice d a)|)

lemma hat_bounds (d : ℕ) (a : Node d) (z : Price) : 0 ≤ Hat d a z ∧ Hat d a z ≤ 1 := by
  unfold Hat
  constructor
  · exact le_max_left _ _
  · apply max_le (by norm_num)
    linarith [mul_nonneg (show (0 : ℝ) ≤ gridSize d by positivity)
      (abs_nonneg (amount z - amount (nodePrice d a)))]

@[fun_prop] lemma continuous_hat (d : ℕ) (a : Node d) : Continuous (Hat d a) := by
  unfold Hat
  fun_prop

def deviationTest (i : Fin n) (q : Price) (b d : ℕ) (a : Node d) (v : Outcome n) : ℝ :=
  Hat d a (v.1.2 i) * (revenue i v - amount q * clip ((b : ℝ) * (threshold i v.1 - amount q)))

def testError (b d k : ℕ) : ℝ := ((gridSize d : ℝ) + 1 + 3 * (b : ℝ)) * mesh k

@[fun_prop] lemma continuous_deviationTest (i : Fin n) (q : Price) (b d : ℕ) (a : Node d) :
    Continuous (deviationTest i q b d a) := by
  unfold deviationTest
  fun_prop

def state (v : Outcome n) : Cube n := v.1.1

@[fun_prop] lemma continuous_state : Continuous (state : Outcome n → Cube n) := by
  unfold state
  fun_prop

def cellMass (μ : ProbabilityMeasure (Cube n)) (k : ℕ) (x : GridCube n k) : ℝ≥0 :=
  ((μ : Measure (Cube n)) (stateGrid k ⁻¹' {x})).toNNReal

def moment {ι : Type*} [Fintype ι] (l : ι → ℝ≥0) (f : ι → ℝ) : ℝ :=
  ∑ g, (l g : ℝ) * f g

-- The schedule uses positive numerators and denominators, and grows each index bound.
def FiniteTest (μ : ProbabilityMeasure (Cube n)) (c s : ℝ) (k : ℕ) : Prop :=
  ∃ l : GridOutcome n k → ℝ≥0,
    (∀ x, ∑ pw : GridCube n k × Label n, l (x, pw) = cellMass μ k x) ∧
    (∀ g, 4 * mesh k < gap (gridOutcome k g) → l g = 0) ∧
    |moment l (fun g ↦ consumer (gridOutcome k g).1) - c| ≤ 2 * mesh k ∧
    |moment l (fun g ↦ producer (gridOutcome k g)) - s| ≤ mesh k ∧
    ∀ (i : Fin n) (m : ℕ), 0 < m → m ≤ k →
      ∀ (j : Fin (m + 1)), 0 < j.val →
      ∀ (b d : ℕ), 0 < b → b ≤ k → d ≤ k → ∀ a : Node d,
        -testError b d k ≤ moment l (fun g ↦ deviationTest i (quotient m j) b d a (gridOutcome k g))

def Lifted (μ : ProbabilityMeasure (Cube n)) (ν : ProbabilityMeasure (Outcome n)) : Prop :=
  ν.map state = μ ∧
  (∀ᵐ v ∂(ν : Measure (Outcome n)), gap v = 0) ∧
  ∀ (i : Fin n) (m : ℕ), 0 < m → ∀ (j : Fin (m + 1)), 0 < j.val →
    ∀ (b : ℕ), 0 < b → ∀ (d : ℕ) (a : Node d),
      0 ≤ ∫ v, deviationTest i (quotient m j) b d a v ∂(ν : Measure (Outcome n))

def surplus (ν : ProbabilityMeasure (Outcome n)) : ℝ × ℝ :=
  (∫ v, consumer v.1 ∂(ν : Measure (Outcome n)),
   ∫ v, producer v ∂(ν : Measure (Outcome n)))

end

end FE229


namespace FE229

noncomputable section

variable {n : ℕ}

private def rounded (k : ℕ) (v : Outcome n) : Outcome n := gridOutcome k (outcomeGrid k v)

@[fun_prop] private lemma measurable_rounded (k : ℕ) : Measurable (rounded k : Outcome n → _) :=
  (measurable_gridOutcome k).comp (measurable_outcomeGrid k)

private lemma round_distance (k : ℕ) (z : Price) :
    |amount (nodePrice k (round k z)) - amount z| ≤ mesh k := by
  rw [abs_sub_comm, abs_of_nonneg (round_bounds k z).1]
  exact (round_bounds k z).2.le

private lemma utility_error (k : ℕ) (v : Outcome n) (w : Label n) :
    |utility (rounded k v).1 w - utility v.1 w| ≤ 2 * mesh k := by
  rcases label_cases w with rfl | ⟨i, rfl⟩
  · simp only [utility_outside, sub_self, abs_zero]
    linarith [mesh_pos k]
  · simp only [utility_firm]
    change |(amount (nodePrice k (round k (v.1.1 i))) -
      amount (nodePrice k (round k (v.1.2 i)))) - (amount (v.1.1 i) - amount (v.1.2 i))| ≤ _
    rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intros; ring]
    exact (abs_sub_le _ _ _).trans (by
      rw [sub_zero, zero_sub, abs_neg]
      linarith [round_distance k (v.1.1 i), round_distance k (v.1.2 i)])

private lemma consumer_error (k : ℕ) (v : Outcome n) :
    |consumer (rounded k v).1 - consumer v.1| ≤ 2 * mesh k :=
  abs_sub_finiteMax _ _ _ _ (fun w _ ↦ utility_error k v w)

private lemma threshold_error (k : ℕ) (v : Outcome n) (i : Fin n) :
    |threshold i (rounded k v).1 - threshold i v.1| ≤ 3 * mesh k := by
  have h : |competing i (rounded k v).1 - competing i v.1| ≤ 2 * mesh k :=
    abs_sub_finiteMax (rivals i) (rivals_nonempty i) _ _ (fun w _ ↦ utility_error k v w)
  change |(amount (nodePrice k (round k (v.1.1 i))) - competing i (rounded k v).1) -
    (amount (v.1.1 i) - competing i v.1)| ≤ _
  rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intros; ring]
  refine (abs_sub_le _ (0 : ℝ) _).trans ?_
  rw [sub_zero, zero_sub, abs_neg]
  exact (add_le_add (round_distance k (v.1.1 i)) h).trans_eq (by ring)

private lemma revenue_error (k : ℕ) (v : Outcome n) (i : Fin n) :
    |revenue i (rounded k v) - revenue i v| ≤ mesh k := by
  by_cases h : v.2 = firm i
  · simpa [revenue, rounded, outcomeGrid, gridOutcome, stateGrid, gridState, h] using
      round_distance k (v.1.2 i)
  · simp [revenue, rounded, outcomeGrid, gridOutcome, h, (mesh_pos k).le]

private lemma producer_error (k : ℕ) (v : Outcome n) :
    |producer (rounded k v) - producer v| ≤ mesh k := by
  rcases label_cases v.2 with h | ⟨i, h⟩
  · simp [producer, rounded, outcomeGrid, gridOutcome, h, outside, (mesh_pos k).le]
  · simpa [producer, rounded, outcomeGrid, gridOutcome, stateGrid, gridState, h, firm] using
      round_distance k (v.1.2 i)

private lemma gap_error (k : ℕ) (v : Outcome n) (hv : gap v = 0) :
    gap (rounded k v) ≤ 4 * mesh k := by
  have h₁ := (abs_le.mp (consumer_error k v)).2
  have h₂ := (abs_le.mp (utility_error k v v.2)).1
  change consumer v.1 - utility v.1 v.2 = 0 at hv
  change consumer (rounded k v).1 - utility (rounded k v).1 v.2 ≤ _
  linarith

private lemma hat_error (d : ℕ) (a : Node d) (z z' : Price) :
    |Hat d a z' - Hat d a z| ≤ (gridSize d : ℝ) * |amount z' - amount z| := by
  unfold Hat
  refine (abs_sub_max_const _ _ _).trans ?_
  rw [show ∀ u v D : ℝ, (1 - D * u) - (1 - D * v) = -(D * (u - v)) by intros; ring,
    abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ gridSize d)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := abs_abs_sub_abs_le_abs_sub (amount z' - amount (nodePrice d a))
    (amount z - amount (nodePrice d a))
  convert h using 2 <;> ring

private def testBracket (i : Fin n) (q : Price) (b : ℕ) (v : Outcome n) : ℝ :=
  revenue i v - amount q * clip ((b : ℝ) * (threshold i v.1 - amount q))

private lemma continuous_testBracket (i : Fin n) (q : Price) (b : ℕ) :
    Continuous (testBracket i q b) := by
  unfold testBracket
  fun_prop

private lemma bracket_bound (i : Fin n) (q : Price) (b : ℕ) (v : Outcome n) :
    |testBracket i q b v| ≤ 1 := by
  have hr := revenue_bounds i v
  have ht := clip_bounds ((b : ℝ) * (threshold i v.1 - amount q))
  have hp : 0 ≤ amount q * clip ((b : ℝ) * (threshold i v.1 - amount q)) ∧
      amount q * clip ((b : ℝ) * (threshold i v.1 - amount q)) ≤ 1 :=
    ⟨mul_nonneg (amount_nonneg q) ht.1, (mul_le_mul_of_nonneg_right (amount_le_one q) ht.1).trans (by simpa using ht.2)⟩
  exact abs_le.mpr ⟨by unfold testBracket; linarith, by unfold testBracket; linarith⟩

private lemma bracket_error (i : Fin n) (q : Price) (b k : ℕ) (v : Outcome n) :
    |testBracket i q b (rounded k v) - testBracket i q b v| ≤ (1 + 3 * (b : ℝ)) * mesh k := by
  let t' := (b : ℝ) * (threshold i (rounded k v).1 - amount q)
  let t := (b : ℝ) * (threshold i v.1 - amount q)
  have hclip : |clip t' - clip t| ≤ (b : ℝ) * (3 * mesh k) := by
    refine (abs_sub_clip t' t).trans ?_
    rw [show t' - t = (b : ℝ) * (threshold i (rounded k v).1 - threshold i v.1) by
      dsimp [t', t]; ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg b)]
    exact mul_le_mul_of_nonneg_left (threshold_error k v i) (Nat.cast_nonneg b)
  have hq : |amount q * (clip t' - clip t)| ≤ (b : ℝ) * (3 * mesh k) := by
    rw [abs_mul, abs_of_nonneg (amount_nonneg q)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (amount_le_one q)).trans hclip
  change |(revenue i (rounded k v) - amount q * clip t') -
    (revenue i v - amount q * clip t)| ≤ _
  rw [show ∀ r' r q a' a : ℝ, (r' - q * a') - (r - q * a) = (r' - r) - q * (a' - a) by
    intros; ring]
  refine (abs_sub_le _ (0 : ℝ) _).trans ?_
  rw [sub_zero, zero_sub, abs_neg]
  exact (add_le_add (revenue_error k v i) hq).trans_eq (by ring)

private lemma deviationTest_error (i : Fin n) (q : Price) (b d : ℕ) (a : Node d)
    (k : ℕ) (v : Outcome n) :
    |deviationTest i q b d a (rounded k v) - deviationTest i q b d a v| ≤ testError b d k := by
  let v' := rounded k v
  let A' := Hat d a (v'.1.2 i)
  let A := Hat d a (v.1.2 i)
  let B' := testBracket i q b v'
  let B := testBracket i q b v
  have hA : |A' - A| ≤ (gridSize d : ℝ) * mesh k :=
    (hat_error d a _ _).trans (mul_le_mul_of_nonneg_left (round_distance k (v.1.2 i)) (by positivity))
  have hB : |B| ≤ 1 := bracket_bound i q b v
  have hA' : |A'| ≤ 1 := by
    have h := hat_bounds d a (v'.1.2 i)
    exact (abs_of_nonneg h.1).trans_le h.2
  have hB' : |B' - B| ≤ (1 + 3 * (b : ℝ)) * mesh k := bracket_error i q b k v
  change |A' * B' - A * B| ≤ _
  rw [show A' * B' - A * B = (A' - A) * B + A' * (B' - B) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := (mul_le_of_le_one_right (abs_nonneg (A' - A)) hB).trans hA
  have h₂ := (mul_le_of_le_one_left (abs_nonneg (B' - B)) hA').trans hB'
  unfold testError
  linarith

private lemma integrable_bounded {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsFiniteMeasure ρ] {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    Integrable f ρ :=
  (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall (by simpa [Real.norm_eq_abs]))

private lemma integrable_compact {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y] [CompactSpace Y]
    {ρ : Measure X} [IsFiniteMeasure ρ] {f : Y → ℝ} (hf : Continuous f)
    {g : X → Y} (hg : Measurable g) : Integrable (f ∘ g) ρ := by
  let F := BoundedContinuousFunction.mkOfCompact (⟨f, hf⟩ : C(Y, ℝ))
  exact integrable_bounded (hf.measurable.comp hg) (M := ‖F‖)
    (fun x ↦ by
      rw [← Real.norm_eq_abs]
      exact F.norm_coe_le_norm (g x))

private lemma integral_error {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsProbabilityMeasure ρ] {f g : X → ℝ} {e : ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ)
    (he : ∀ᵐ x ∂ρ, |f x - g x| ≤ e) :
    |(∫ x, f x ∂ρ) - (∫ x, g x ∂ρ)| ≤ e := by
  rw [← integral_sub hf hg]
  exact (abs_integral_le_integral_abs).trans (by
    simpa [measureReal_def] using integral_mono_ae (hf.sub hg).abs (integrable_const e) he)

private def atomicLaw {ι : Type*} [MeasurableSpace ι] (l : ι → ℝ≥0) : Measure ι :=
  Measure.sum (fun g ↦ (l g : ℝ≥0∞) • Measure.dirac g)

private lemma atomicLaw_singleton {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (l : ι → ℝ≥0) (g : ι) : atomicLaw l {g} = (l g : ℝ≥0∞) :=
  Measure.sum_smul_dirac_singleton

private lemma atomicLaw_fst {A B : Type*} [Fintype A] [Fintype B] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (l : A × B → ℝ≥0) (x : A) :
    (atomicLaw l).map Prod.fst {x} = ((∑ y, l (x, y) : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [Measure.map_apply measurable_fst (measurableSet_singleton x)]
  simp only [atomicLaw, Measure.sum_apply _ (measurable_fst (measurableSet_singleton x)),
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply, Set.mem_preimage,
    Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, tsum_fintype,
    ENNReal.coe_finsetSum, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

private lemma atomicLaw_integral {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (l : ι → ℝ≥0) (f : ι → ℝ) :
    ∫ g, f g ∂atomicLaw l = moment l f := by
  classical
  unfold atomicLaw moment
  rw [integral_sum_dirac (fun _ ↦ ENNReal.coe_ne_top)]
  simp [tsum_fintype, smul_eq_mul]

private lemma rounded_law (ν : ProbabilityMeasure (Outcome n)) (k : ℕ) :
    let l := fun g ↦ ((ν : Measure (Outcome n)) (outcomeGrid k ⁻¹' {g})).toNNReal
    atomicLaw l = (ν : Measure (Outcome n)).map (outcomeGrid k) := by
  intro l
  apply Measure.ext_of_singleton
  intro g
  rw [atomicLaw_singleton, Measure.map_apply (measurable_outcomeGrid k) (measurableSet_singleton g)]
  exact ENNReal.coe_toNNReal (measure_ne_top _ _)

private lemma grid_marginal_iff (μ : ProbabilityMeasure (Cube n)) (k : ℕ)
    (l : GridOutcome n k → ℝ≥0) :
    (∀ x, ∑ pw : GridCube n k × Label n, l (x, pw) = cellMass μ k x) ↔
      (atomicLaw l).map Prod.fst = (μ : Measure (Cube n)).map (stateGrid k) := by
  rw [Measure.ext_iff_singleton]
  apply forall_congr'
  intro x
  rw [atomicLaw_fst, Measure.map_apply (measurable_stateGrid k) (measurableSet_singleton x)]
  unfold cellMass
  constructor
  · exact fun h ↦ by rw [h, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  · intro h
    exact (ENNReal.coe_inj.mp (h.trans (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm))

private lemma integral_rounding (ν : ProbabilityMeasure (Outcome n)) (k : ℕ)
    {f : Outcome n → ℝ} (hf : Measurable f) :
    let l := fun g ↦ ((ν : Measure (Outcome n)) (outcomeGrid k ⁻¹' {g})).toNNReal
    moment l (fun g ↦ f (gridOutcome k g)) = ∫ v, f (rounded k v) ∂(ν : Measure (Outcome n)) := by
  intro l
  rw [← atomicLaw_integral, rounded_law ν k]
  exact integral_map_of_stronglyMeasurable (measurable_outcomeGrid k)
    (hf.comp (measurable_gridOutcome k)).stronglyMeasurable

private lemma lifted_finite (μ : ProbabilityMeasure (Cube n))
    (ν : ProbabilityMeasure (Outcome n)) (hv : Lifted μ ν) (k : ℕ) :
    FiniteTest μ (surplus ν).1 (surplus ν).2 k := by
  classical
  let l := fun g ↦ ((ν : Measure (Outcome n)) (outcomeGrid k ⁻¹' {g})).toNNReal
  refine ⟨l, (grid_marginal_iff μ k l).2 ?_, ?_, ?_, ?_, ?_⟩
  · rw [show atomicLaw l = (ν : Measure (Outcome n)).map (outcomeGrid k) from rounded_law ν k,
      Measure.map_map measurable_fst (measurable_outcomeGrid k)]
    change (ν : Measure (Outcome n)).map (stateGrid k ∘ state) = _
    rw [← Measure.map_map (measurable_stateGrid k) continuous_state.measurable]
    exact congrArg (fun ρ : ProbabilityMeasure (Cube n) ↦
      (ρ : Measure (Cube n)).map (stateGrid k)) hv.1
  · intro g hg
    have hz : ∀ᵐ v ∂(ν : Measure (Outcome n)), v ∉ outcomeGrid k ⁻¹' {g} := by
      filter_upwards [hv.2.1] with v hgap
      intro he
      have he' : outcomeGrid k v = g := he
      have h := gap_error k v hgap
      unfold rounded at h
      rw [he'] at h
      exact (not_lt_of_ge h) hg
    have hzero : (ν : Measure (Outcome n)) (outcomeGrid k ⁻¹' {g}) = 0 := by
      exact (show (ν : Measure (Outcome n)) {v | v ∈ outcomeGrid k ⁻¹' {g}} = 0 from
        by simpa only [ae_iff, not_not] using hz)
    change ((ν : Measure (Outcome n)) (outcomeGrid k ⁻¹' {g})).toNNReal = 0
    rw [hzero, ENNReal.toNNReal_zero]
  · rw [integral_rounding ν k (show Measurable (fun v : Outcome n ↦ consumer v.1) by fun_prop)]
    exact integral_error (integrable_compact continuous_consumer
      (measurable_fst.comp (measurable_rounded k))) (integrable_compact continuous_consumer measurable_fst)
      (Eventually.of_forall (consumer_error k))
  · rw [integral_rounding ν k continuous_producer.measurable]
    exact integral_error (integrable_compact continuous_producer (measurable_rounded k))
      (integrable_compact continuous_producer measurable_id) (Eventually.of_forall (producer_error k))
  · intro i m hm _ j hj b d hb _ _ a
    let f := deviationTest i (quotient m j) b d a
    have hf : Continuous f := continuous_deviationTest _ _ _ _ _
    rw [integral_rounding ν k hf.measurable]
    have he := integral_error (ρ := (ν : Measure (Outcome n))) (integrable_compact hf (measurable_rounded k))
      (integrable_compact hf measurable_id)
      (Eventually.of_forall (deviationTest_error i (quotient m j) b d a k))
    have hab := (abs_le.mp he).1
    change -testError b d k ≤ (∫ v, f (rounded k v) ∂(ν : Measure (Outcome n))) -
      ∫ v, f v ∂(ν : Measure (Outcome n)) at hab
    have ht : 0 ≤ ∫ v, f v ∂(ν : Measure (Outcome n)) := hv.2.2 i m hm j hj b hb d a
    linarith only [hab, ht]

end

end FE229


namespace FE229

noncomputable section

variable {n : ℕ}

private lemma continuous_moment {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun ν : ProbabilityMeasure X ↦ ∫ x, f x ∂(ν : Measure X)) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨f, hf⟩ : C(X, ℝ))

private lemma tendsto_gridState (x : Cube n) :
    Tendsto (fun k ↦ gridState k (stateGrid k x)) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 mesh_tendsto ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hh : mesh k < ε := by
    have ht := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mesh_pos k).le] at ht
  apply lt_of_le_of_lt _ hh
  apply (dist_pi_le_iff (mesh_pos k).le).2
  intro i
  exact round_distance k (x i)

private lemma tendsto_rounded_marginal (μ : ProbabilityMeasure (Cube n)) :
    Tendsto (fun k ↦ μ.map (gridState k ∘ stateGrid k)) atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  have hm (k : ℕ) : Measurable (gridState k ∘ (stateGrid k : Cube n → _)) :=
    (measurable_gridState k).comp (measurable_stateGrid k)
  simp only [ProbabilityMeasure.toMeasure_map, integral_map_of_stronglyMeasurable (hm _)
    f.continuous.measurable.stronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
  · intro k
    exact (f.continuous.measurable.comp (hm k)).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact Eventually.of_forall fun x ↦ f.norm_coe_le_norm _
  · exact Eventually.of_forall fun x ↦ (f.continuous.tendsto x).comp (tendsto_gridState x)

private def gridProbability (μ : ProbabilityMeasure (Cube n)) (k : ℕ)
    (l : GridOutcome n k → ℝ≥0)
    (hl : ∀ x, ∑ pw : GridCube n k × Label n, l (x, pw) = cellMass μ k x) :
    ProbabilityMeasure (GridOutcome n k) :=
  ⟨atomicLaw l, ⟨by
    have hm := congrArg (fun ρ : Measure (GridCube n k) ↦ ρ univ)
      ((grid_marginal_iff μ k l).1 hl)
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,
      Measure.map_apply (measurable_stateGrid k) MeasurableSet.univ, preimage_univ, measure_univ]
      using hm⟩⟩

private lemma gridProbability_marginal (μ : ProbabilityMeasure (Cube n)) (k : ℕ)
    (l : GridOutcome n k → ℝ≥0) (hl) :
    ((gridProbability μ k l hl).map (gridOutcome k)).map state =
      μ.map (gridState k ∘ stateGrid k) := by
  apply Subtype.ext
  change ((atomicLaw l).map (gridOutcome k)).map state =
    (μ : Measure (Cube n)).map (gridState k ∘ stateGrid k)
  rw [Measure.map_map continuous_state.measurable (measurable_gridOutcome k)]
  change (atomicLaw l).map (gridState k ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_gridState k) measurable_fst,
    (grid_marginal_iff μ k l).1 hl,
    Measure.map_map (measurable_gridState k) (measurable_stateGrid k)]

private lemma gridProbability_moment (μ : ProbabilityMeasure (Cube n)) (k : ℕ)
    (l : GridOutcome n k → ℝ≥0) (hl) {f : Outcome n → ℝ} (hf : Measurable f) :
    ∫ v, f v ∂((gridProbability μ k l hl).map (gridOutcome k) : Measure (Outcome n)) =
      moment l (fun g ↦ f (gridOutcome k g)) := by
  change ∫ v, f v ∂(atomicLaw l).map (gridOutcome k) = _
  rw [integral_map_of_stronglyMeasurable (measurable_gridOutcome k) hf.stronglyMeasurable]
  exact atomicLaw_integral l _

private lemma grid_gap_moment (μ : ProbabilityMeasure (Cube n)) (k : ℕ)
    (l : GridOutcome n k → ℝ≥0) (hl)
    (hs : ∀ g, 4 * mesh k < gap (gridOutcome k g) → l g = 0) :
    ∫ v, gap v ∂((gridProbability μ k l hl).map (gridOutcome k) : Measure (Outcome n)) ≤
      4 * mesh k := by
  have hmass : moment l (fun _ ↦ (1 : ℝ)) = 1 := by
    rw [← gridProbability_moment μ k l hl measurable_const]
    simp [measureReal_def]
  rw [gridProbability_moment μ k l hl continuous_gap.measurable, ← mul_one (4 * mesh k), ← hmass]
  unfold moment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  by_cases h : 4 * mesh k < gap (gridOutcome k g)
  · simp [hs g h]
  · rw [mul_one, mul_comm (4 * mesh k)]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (NNReal.coe_nonneg _)

private lemma ae_gap_iff (ν : ProbabilityMeasure (Outcome n)) :
    (∀ᵐ v ∂(ν : Measure (Outcome n)), gap v = 0) ↔
      ∫ v, gap v ∂(ν : Measure (Outcome n)) = 0 :=
  (integral_eq_zero_iff_of_nonneg gap_nonneg (integrable_compact continuous_gap measurable_id)).symm

private lemma continuous_surplus : Continuous (surplus : ProbabilityMeasure (Outcome n) → ℝ × ℝ) :=
  (continuous_moment (continuous_consumer.comp continuous_fst)).prodMk
    (continuous_moment continuous_producer)

private lemma isClosed_lifted (μ : ProbabilityMeasure (Cube n)) :
    IsClosed {ν | Lifted μ ν} := by
  simp only [Lifted, ae_gap_iff, setOf_and]
  apply (isClosed_eq (ProbabilityMeasure.continuous_map continuous_state) continuous_const).inter
  apply (isClosed_eq (continuous_moment continuous_gap) continuous_const).inter
  simp only [setOf_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro m
  apply isClosed_iInter
  intro hm
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro hj
  apply isClosed_iInter
  intro b
  apply isClosed_iInter
  intro hb
  apply isClosed_iInter
  intro d
  apply isClosed_iInter
  intro a
  exact isClosed_le continuous_const (continuous_moment (continuous_deviationTest i (quotient m j) b d a))

private lemma finite_lifted (μ : ProbabilityMeasure (Cube n)) (c s : ℝ)
    (h : ∀ k, FiniteTest μ c s k) :
    ∃ ν, Lifted μ ν ∧ surplus ν = (c, s) := by
  classical
  choose l hl hg hc hs ht using h
  let ρ (k : ℕ) := (gridProbability μ k (l k) (hl k)).map (gridOutcome k)
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let ν := (u.map ρ).lim
  have hν : Tendsto ρ (u : Filter ℕ) (𝓝 ν) := (u.map ρ).le_nhds_lim
  have hm : ν.map state = μ := by
    apply tendsto_nhds_unique ((ProbabilityMeasure.continuous_map continuous_state).continuousAt.tendsto.comp hν)
    change Tendsto (fun k ↦ (ρ k).map state) (u : Filter ℕ) (𝓝 μ)
    simp only [ρ, gridProbability_marginal]
    exact (tendsto_rounded_marginal μ).mono_left hu
  have hz : ∫ v, gap v ∂(ν : Measure (Outcome n)) = 0 := by
    apply le_antisymm _ (integral_nonneg gap_nonneg)
    apply le_of_tendsto_of_tendsto
      ((continuous_moment continuous_gap).continuousAt.tendsto.comp hν)
      (show Tendsto (fun k ↦ 4 * mesh k) (u : Filter ℕ) (𝓝 0) by
        simpa using (mesh_tendsto.const_mul 4).mono_left hu)
    exact Eventually.of_forall fun k ↦ grid_gap_moment μ k (l k) (hl k) (hg k)
  refine ⟨ν, ⟨hm, (ae_gap_iff ν).2 hz, ?_⟩, ?_⟩
  · intro i m hm j hj b hb d a
    apply le_of_tendsto_of_tendsto
      (show Tendsto (fun k ↦ -testError b d k) (u : Filter ℕ) (𝓝 0) by
        simpa [testError] using
          ((mesh_tendsto.const_mul ((gridSize d : ℝ) + 1 + 3 * (b : ℝ))).neg.mono_left hu))
      ((continuous_moment (continuous_deviationTest i (quotient m j) b d a)).continuousAt.tendsto.comp hν)
    apply hu
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop b, eventually_ge_atTop d] with k hmk hbk hdk
    change -testError b d k ≤ ∫ v, deviationTest i (quotient m j) b d a v ∂(ρ k : Measure (Outcome n))
    rw [gridProbability_moment μ k (l k) (hl k) (continuous_deviationTest i (quotient m j) b d a).measurable]
    exact ht k i m hm hmk j hj b d hb hbk hdk a
  · apply Prod.ext
    · change (surplus ν).1 = c
      have hlim := ((continuous_moment (continuous_consumer.comp continuous_fst)).continuousAt.tendsto.comp hν).sub
        (tendsto_const_nhds (x := c))
      have ha := hlim.abs
      have hle : |(surplus ν).1 - c| ≤ 0 := le_of_tendsto_of_tendsto ha
          (by simpa using (mesh_tendsto.const_mul 2).mono_left hu)
          (Eventually.of_forall fun k ↦ by
            change |(∫ v, (consumer ∘ Prod.fst) v ∂(ρ k : Measure (Outcome n))) - c| ≤ _
            rw [gridProbability_moment μ k (l k) (hl k)
              (continuous_consumer.comp continuous_fst).measurable]
            exact hc k)
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
    · change (surplus ν).2 = s
      have hlim := ((continuous_moment continuous_producer).continuousAt.tendsto.comp hν).sub
        (tendsto_const_nhds (x := s))
      have hle : |(surplus ν).2 - s| ≤ 0 := le_of_tendsto_of_tendsto hlim.abs
          (mesh_tendsto.mono_left hu)
          (Eventually.of_forall fun k ↦ by
            change |(∫ v, producer v ∂(ρ k : Measure (Outcome n))) - s| ≤ _
            rw [gridProbability_moment μ k (l k) (hl k) continuous_producer.measurable]
            exact hs k)
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

end

end FE229


namespace FE229

noncomputable section

variable {n : ℕ}

private lemma clip_of_nonpos {x : ℝ} (hx : x ≤ 0) : clip x = 0 := by
  simp [clip, max_eq_left hx]

private lemma clip_of_one_le {x : ℝ} (hx : 1 ≤ x) : clip x = 1 := by
  unfold clip
  exact min_eq_left (hx.trans (le_max_right _ _))

private lemma clip_of_unit {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : clip x = x := by
  simp [clip, max_eq_right h₀, min_eq_right h₁]

private lemma clip_telescope (x : ℝ) :
    max 0 (1 - |x|) = clip (x + 1) - clip x := by
  by_cases h₀ : x ≤ 0
  · rw [abs_of_nonpos h₀, clip_of_nonpos h₀, sub_zero]
    by_cases h₁ : x + 1 ≤ 0
    · rw [clip_of_nonpos h₁, max_eq_left] <;> linarith
    · rw [clip_of_unit (le_of_not_ge h₁) (by linarith), max_eq_right] <;> linarith
  · have h₁ : 0 ≤ x := le_of_not_ge h₀
    rw [abs_of_nonneg h₁, clip_of_one_le (by linarith : 1 ≤ x + 1)]
    by_cases h₂ : x ≤ 1
    · rw [clip_of_unit h₁ h₂, max_eq_right (by linarith)]
    · rw [clip_of_one_le (le_of_not_ge h₂), max_eq_left (by linarith)]
      ring

private lemma sum_telescope (F : ℕ → ℝ) (N : ℕ) :
    (∑ j : Fin N, (F j.val - F (j.val + 1))) = F 0 - F N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

private lemma hat_scaled (d : ℕ) (a : Node d) (z : Price) :
    Hat d a z = max 0 (1 - |(gridSize d : ℝ) * amount z - (a.val : ℝ)|) := by
  unfold Hat
  rw [amount_node]
  have h : (gridSize d : ℝ) ≠ 0 := by exact_mod_cast (gridSize_pos d).ne'
  have he : (gridSize d : ℝ) * (amount z - (a.val : ℝ) / gridSize d) =
      (gridSize d : ℝ) * amount z - (a.val : ℝ) := by field_simp
  rw [← he, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ gridSize d)]

private lemma hat_partition (d : ℕ) (z : Price) : ∑ a : Node d, Hat d a z = 1 := by
  let D : ℝ := gridSize d
  let F (j : ℕ) := clip (D * amount z - (j : ℝ) + 1)
  calc
    _ = ∑ a : Node d, (F a.val - F (a.val + 1)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hat_scaled, clip_telescope]
      simp only [F, D, Nat.cast_add, Nat.cast_one]
      rw [show ∀ S J : ℝ, S - (J + 1) + 1 = S - J by intros; ring]
    _ = F 0 - F (gridSize d + 1) := sum_telescope F _
    _ = 1 := by
      simp only [F, Nat.cast_zero, Nat.cast_add, Nat.cast_one, sub_zero]
      have hD : 0 ≤ D := by dsimp [D]; positivity
      have h₁ := mul_nonneg hD (amount_nonneg z)
      have h₂ : D * amount z ≤ D := (mul_le_mul_of_nonneg_left (amount_le_one z) hD).trans_eq (mul_one D)
      have h₃ : 1 ≤ D * amount z + 1 := by linarith only [h₁]
      have h₄ : D * amount z - ((gridSize d : ℝ) + 1) + 1 ≤ 0 := by
        change D * amount z - (D + 1) + 1 ≤ 0
        linarith only [h₂]
      rw [clip_of_one_le h₃, clip_of_nonpos h₄, sub_zero]

private lemma hat_near (d : ℕ) (a : Node d) (z : Price) (h : Hat d a z ≠ 0) :
    dist (nodePrice d a) z < mesh d := by
  have hp : 0 < Hat d a z := lt_of_le_of_ne (hat_bounds d a z).1 (Ne.symm h)
  unfold Hat at hp
  have hh : (gridSize d : ℝ) * |amount z - amount (nodePrice d a)| < 1 := by
    by_contra! he
    rw [max_eq_left (by linarith)] at hp
    exact (lt_irrefl 0) hp
  change |amount (nodePrice d a) - amount z| < mesh d
  rw [abs_sub_comm, mesh_eq, lt_div_iff₀ (by exact_mod_cast gridSize_pos d)]
  simpa only [mul_comm] using hh

private def selected (K : Set Price) (d : ℕ) (a : Node d) : Prop :=
  ∃ z ∈ K, dist (nodePrice d a) z ≤ mesh d

private def localHat (K : Set Price) (d : ℕ) (a : Node d) (z : Price) : ℝ :=
  by classical exact if selected K d a then Hat d a z else 0

private def approximate (K : Set Price) (d : ℕ) (z : Price) : ℝ :=
  ∑ a : Node d, localHat K d a z

private lemma continuous_localHat (K : Set Price) (d : ℕ) (a : Node d) :
    Continuous (localHat K d a) := by
  change Continuous (fun z ↦ localHat K d a z)
  by_cases h : selected K d a
  · simpa only [localHat, h, if_true] using continuous_hat d a
  · simpa only [localHat, h, if_false] using
      (continuous_const : Continuous (fun _ : Price ↦ (0 : ℝ)))

private lemma continuous_approximate (K : Set Price) (d : ℕ) : Continuous (approximate K d) :=
  continuous_finsetSum _ (fun a _ ↦ continuous_localHat K d a)

private lemma localHat_bounds (K : Set Price) (d : ℕ) (a : Node d) (z : Price) :
    0 ≤ localHat K d a z ∧ localHat K d a z ≤ Hat d a z := by
  unfold localHat
  split
  · exact ⟨(hat_bounds d a z).1, le_rfl⟩
  · exact ⟨le_rfl, (hat_bounds d a z).1⟩

private lemma approximate_bounds (K : Set Price) (d : ℕ) (z : Price) :
    0 ≤ approximate K d z ∧ approximate K d z ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun a _ ↦ (localHat_bounds K d a z).1, ?_⟩
  rw [← hat_partition d z]
  exact Finset.sum_le_sum fun a _ ↦ (localHat_bounds K d a z).2

private lemma approximate_on (K : Set Price) {z : Price} (hz : z ∈ K) (d : ℕ) :
    approximate K d z = 1 := by
  unfold approximate
  rw [← hat_partition d z]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : Hat d a z = 0
  · simp [localHat, ha]
  · simp [localHat, show selected K d a from ⟨z, hz, (hat_near d a z ha).le⟩]

private lemma approximate_off (K : Set Price) (hK : IsClosed K) {z : Price} (hz : z ∉ K) :
    ∀ᶠ d in atTop, approximate K d z = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z hz
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 mesh_tendsto (ε / 2) (by linarith)
  filter_upwards [eventually_ge_atTop N] with d hd
  have hh := hN d hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mesh_pos d).le] at hh
  unfold approximate
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : Hat d a z = 0
  · simp [localHat, ha]
  · have hn : ¬ selected K d a := by
      rintro ⟨y, hy, hy'⟩
      have h' := dist_triangle y (nodePrice d a) z
      rw [dist_comm y (nodePrice d a)] at h'
      exact (hball (show y ∈ Metric.ball z ε from by
        rw [Metric.mem_ball]
        linarith [hat_near d a z ha])) hy
    simp [localHat, hn]

private lemma hat_localization {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsProbabilityMeasure ρ] {Z : X → Price} (hZ : Measurable Z)
    {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (h : ∀ (d : ℕ) (a : Node d), 0 ≤ ∫ x, Hat d a (Z x) * f x ∂ρ)
    {A : Set Price} (hA : MeasurableSet A) :
    0 ≤ ∫ x in Z ⁻¹' A, f x ∂ρ := by
  have hi : Integrable f ρ := integrable_bounded hf hb
  have compactTest (K : Set Price) (hK : IsClosed K) : 0 ≤ ∫ x in Z ⁻¹' K, f x ∂ρ := by
    rw [← integral_indicator (hZ hK.measurableSet)]
    have hlim : Tendsto (fun d ↦ ∫ x, approximate K d (Z x) * f x ∂ρ) atTop
        (𝓝 (∫ x, (Z ⁻¹' K).indicator f x ∂ρ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      · intro d
        exact (((continuous_approximate K d).measurable.comp hZ).mul hf).aestronglyMeasurable
      · exact integrable_const _
      · intro d
        apply Eventually.of_forall
        intro x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (approximate_bounds K d (Z x)).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (approximate_bounds K d (Z x)).2).trans (hb x)
      · apply Eventually.of_forall
        intro x
        by_cases hx : Z x ∈ K
        · have hx' : x ∈ Z ⁻¹' K := hx
          simp only [Set.indicator_of_mem hx', approximate_on K hx, one_mul]
          exact tendsto_const_nhds
        · rw [Set.indicator_of_notMem (show x ∉ Z ⁻¹' K from hx)]
          apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
          filter_upwards [approximate_off K hK hx] with d hd
          rw [hd, zero_mul]
    apply ge_of_tendsto' hlim
    intro d
    simp only [approximate, Finset.sum_mul]
    rw [integral_finsetSum]
    · apply Finset.sum_nonneg
      intro a _
      by_cases ha : selected K d a
      · simp only [localHat, ha, if_true]
        exact h d a
      · simp [localHat, ha]
    · intro a _
      apply integrable_bounded (((continuous_localHat K d a).measurable.comp hZ).mul hf) (M := 1)
      intro x
      have hloc := localHat_bounds K d a (Z x)
      change |localHat K d a (Z x) * f x| ≤ 1
      rw [abs_mul, abs_of_nonneg hloc.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hloc.2.trans (hat_bounds d a (Z x)).2)).trans (hb x)
  by_contra! hneg
  let ε := -(∫ x in Z ⁻¹' A, f x ∂ρ)
  have hε : 0 < ε := neg_pos.mpr hneg
  let η := ρ.map Z
  letI : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  obtain ⟨K, hKA, hK, he⟩ := hA.exists_isCompact_lt_add (μ := η) (measure_ne_top _ _)
    (ε := ENNReal.ofReal ε) ((ENNReal.ofReal_pos.mpr hε).ne')
  have hKm := hK.isClosed.measurableSet
  have hμ : η (A \ K) = η A - η K := measure_sdiff hKA hKm.nullMeasurableSet (measure_ne_top _ _)
  have hmass : (ρ (Z ⁻¹' (A \ K))).toReal < ε := by
    rw [← Measure.map_apply hZ (hA.diff hKm)]
    change (η (A \ K)).toReal < _
    rw [hμ, ENNReal.toReal_sub_of_le (measure_mono hKA) (measure_ne_top _ _)]
    have hend : η K + ENNReal.ofReal ε ≠ ∞ := ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
    have hc := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) hend).2 he
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hc
    linarith
  have hrestrict : |∫ x in Z ⁻¹' (A \ K), f x ∂ρ| ≤ (ρ (Z ⁻¹' (A \ K))).toReal := by
    have hh := norm_integral_le_of_norm_le_const (μ := ρ.restrict (Z ⁻¹' (A \ K)))
      (f := f) (Eventually.of_forall (fun x ↦ show ‖f x‖ ≤ 1 from hb x))
    simpa [Real.norm_eq_abs, measureReal_def, Measure.restrict_apply MeasurableSet.univ] using hh
  have hdiff := setIntegral_sdiff (hZ hKm) (hi.integrableOn (s := Z ⁻¹' A)) (preimage_mono hKA)
  rw [← preimage_sdiff] at hdiff
  have hpos := compactTest K hK.isClosed
  rw [hdiff] at hrestrict
  have hlow := (abs_le.mp hrestrict).1
  change (ρ (Z ⁻¹' A \ Z ⁻¹' K)).toReal < -(∫ x in Z ⁻¹' A, f x ∂ρ) at hmass
  rw [← preimage_sdiff] at hmass
  linarith only [hpos, hmass, hlow]

end

end FE229


namespace FE229

noncomputable section

variable {n : ℕ}

def recommendation (i : Fin n) (v : Outcome n) : Price := v.1.2 i

@[fun_prop] lemma continuous_recommendation (i : Fin n) : Continuous (recommendation i) := by
  unfold recommendation
  fun_prop

private def strictPay (i : Fin n) (f : Price → Price) (v : Outcome n) : ℝ :=
  if amount (f (recommendation i v)) < threshold i v.1 then amount (f (recommendation i v)) else 0

private def weakPay (i : Fin n) (f : Price → Price) (v : Outcome n) : ℝ :=
  if amount (f (recommendation i v)) ≤ threshold i v.1 then amount (f (recommendation i v)) else 0

private lemma measurable_strictPay (i : Fin n) {f : Price → Price} (hf : Measurable f) :
    Measurable (strictPay i f) :=
  Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

private lemma measurable_weakPay (i : Fin n) {f : Price → Price} (hf : Measurable f) :
    Measurable (weakPay i f) :=
  Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

private lemma strictPay_bounds (i : Fin n) (f : Price → Price) (v : Outcome n) :
    0 ≤ strictPay i f v ∧ strictPay i f v ≤ 1 := by
  unfold strictPay
  split <;> simp

private lemma weakPay_bounds (i : Fin n) (f : Price → Price) (v : Outcome n) :
    0 ≤ weakPay i f v ∧ weakPay i f v ≤ 1 := by
  unfold weakPay
  split <;> simp

private lemma integrable_unit {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsFiniteMeasure ρ] {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f ρ :=
  integrable_bounded hf (fun x ↦ (abs_of_nonneg (hb x).1).trans_le (hb x).2)

private lemma clip_limit (t : ℝ) :
    Tendsto (fun b : ℕ ↦ clip (((b + 1 : ℕ) : ℝ) * t)) atTop
      (𝓝 (if 0 < t then 1 else 0)) := by
  split_ifs with h
  · obtain ⟨B, hB⟩ := exists_nat_gt (1 / t)
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [eventually_ge_atTop B] with b hb
    symm
    apply clip_of_one_le
    apply (div_le_iff₀ h).1
    exact hB.le.trans (by exact_mod_cast (hb.trans (Nat.le_succ b)))
  · convert (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)) using 1
    funext b
    exact clip_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h))

private lemma strict_constant_IC (μ : ProbabilityMeasure (Cube n))
    {ν : ProbabilityMeasure (Outcome n)} (hν : Lifted μ ν)
    (i : Fin n) (m : ℕ) (hm : 0 < m) (j : Fin (m + 1))
    {A : Set Price} (hA : MeasurableSet A) :
    ∫ v in recommendation i ⁻¹' A, strictPay i (fun _ ↦ quotient m j) v ∂(ν : Measure (Outcome n)) ≤
      ∫ v in recommendation i ⁻¹' A, revenue i v ∂(ν : Measure (Outcome n)) := by
  classical
  by_cases hj : 0 < j.val
  · let ρ := (ν : Measure (Outcome n)).restrict (recommendation i ⁻¹' A)
    let q := quotient m j
    let D (b : ℕ) (v : Outcome n) := amount q * clip ((b : ℝ) * (threshold i v.1 - amount q))
    have hd (b : ℕ) : Continuous (D b) := by
      unfold D
      fun_prop
    have hdb (b : ℕ) (v : Outcome n) : 0 ≤ D b v ∧ D b v ≤ 1 := by
      have hcl := clip_bounds ((b : ℝ) * (threshold i v.1 - amount q))
      unfold D
      exact ⟨mul_nonneg (amount_nonneg q) hcl.1,
        (mul_le_mul_of_nonneg_right (amount_le_one q) hcl.1).trans (by simpa using hcl.2)⟩
    have hL : Tendsto (fun b : ℕ ↦ ∫ v, D (b + 1) v ∂ρ) atTop
        (𝓝 (∫ v, strictPay i (fun _ ↦ q) v ∂ρ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      · intro b
        exact (hd _).measurable.aestronglyMeasurable
      · exact integrable_const _
      · intro b
        exact Eventually.of_forall fun v ↦ (Real.norm_of_nonneg (hdb _ v).1).trans_le (hdb _ v).2
      · apply Eventually.of_forall
        intro v
        have ht := (clip_limit (threshold i v.1 - amount q)).const_mul (amount q)
        by_cases hw : amount q < threshold i v.1
        · simpa [D, strictPay, hw, sub_pos.mpr hw] using ht
        · simpa [D, strictPay, hw, not_lt] using ht
    apply le_of_tendsto' hL
    intro b
    have hn : 0 ≤ ∫ v, testBracket i q (b + 1) v ∂ρ :=
      hat_localization (continuous_recommendation i).measurable
        (show Measurable (testBracket i q (b + 1)) by
          unfold testBracket
          fun_prop)
        (bracket_bound i q (b + 1)) (hν.2.2 i m hm j hj (b + 1) (Nat.succ_pos b)) hA
    change 0 ≤ ∫ v, revenue i v - D (b + 1) v ∂ρ at hn
    rw [integral_sub (integrable_unit (continuous_revenue i).measurable (revenue_bounds i))
      (integrable_unit (hd _).measurable (hdb _))] at hn
    exact sub_nonneg.1 hn
  · have hq : amount (quotient m j) = 0 := by
      rw [amount_quotient hm.ne', Nat.eq_zero_of_not_pos hj, Nat.cast_zero, zero_div]
    have hzero (v : Outcome n) : strictPay i (fun _ ↦ quotient m j) v = 0 := by
      simp [strictPay, hq]
    simp only [hzero, integral_zero]
    exact integral_nonneg fun v ↦ (revenue_bounds i v).1

private def lowered (k : ℕ) (z : Price) : Price :=
  ⟨max 0 (amount z - mesh k), le_max_left _ _,
    max_le (by norm_num) (by linarith [amount_le_one z, mesh_pos k])⟩

private lemma measurable_lowered (k : ℕ) : Measurable (lowered k) := by
  apply Measurable.subtype_mk
  change Measurable (fun z : Price ↦ max 0 (amount z - mesh k))
  fun_prop

private def lowerNode (k : ℕ) (z : Price) : Node k := round k (lowered k z)

private lemma measurable_lowerNode (k : ℕ) : Measurable (lowerNode k) :=
  (measurable_round k).comp (measurable_lowered k)

private lemma lowerNode_le (k : ℕ) (z : Price) : amount (nodePrice k (lowerNode k z)) ≤ amount z := by
  refine (sub_nonneg.mp (round_bounds k (lowered k z)).1).trans ?_
  change max 0 (amount z - mesh k) ≤ amount z
  exact max_le (amount_nonneg z) (by linarith [mesh_pos k])

private lemma lowerNode_lt (k : ℕ) (z : Price) (hz : 0 < amount z) :
    amount (nodePrice k (lowerNode k z)) < amount z := by
  refine (sub_nonneg.mp (round_bounds k (lowered k z)).1).trans_lt ?_
  change max 0 (amount z - mesh k) < amount z
  exact max_lt hz (by linarith [mesh_pos k])

private lemma lowerNode_tendsto (z : Price) :
    Tendsto (fun k ↦ amount (nodePrice k (lowerNode k z))) atTop (𝓝 (amount z)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 mesh_tendsto (ε / 2) (by linarith)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hspace := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mesh_pos k).le] at hspace
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (lowerNode_le k z))]
  have h₁ : amount z - mesh k ≤ amount (lowered k z) := le_max_right _ _
  have h₂ := (round_bounds k (lowered k z)).2
  change amount (lowered k z) - amount (nodePrice k (lowerNode k z)) < mesh k at h₂
  linarith

private lemma strict_to_weak (i : Fin n) (f : Price → Price) (v : Outcome n) :
    Tendsto (fun k ↦ strictPay i (nodePrice k ∘ lowerNode k ∘ f) v) atTop
      (𝓝 (weakPay i f v)) := by
  let z := f (recommendation i v)
  have hlim := lowerNode_tendsto z
  by_cases hz : amount z = 0
  · have hzero (k : ℕ) : amount (nodePrice k (lowerNode k z)) = 0 :=
      le_antisymm ((lowerNode_le k z).trans_eq hz) (amount_nonneg _)
    simpa only [strictPay, weakPay, Function.comp_apply, ← show z = f (recommendation i v) by rfl,
      hzero, hz, ite_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  · by_cases ht : amount z ≤ threshold i v.1
    · have hall (k : ℕ) : amount (nodePrice k (lowerNode k z)) < threshold i v.1 :=
        (lowerNode_lt k z (lt_of_le_of_ne (amount_nonneg z) (Ne.symm hz))).trans_le ht
      simpa only [strictPay, weakPay, Function.comp_apply, ← show z = f (recommendation i v) by rfl,
        ht, hall, if_true] using hlim
    · change Tendsto (fun k ↦ if amount (nodePrice k (lowerNode k z)) < threshold i v.1
        then amount (nodePrice k (lowerNode k z)) else 0) atTop
        (𝓝 (if amount z ≤ threshold i v.1 then amount z else 0))
      rw [if_neg ht]
      apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
      filter_upwards [(tendsto_order.1 hlim).1 _ (lt_of_not_ge ht)] with k hk
      rw [if_neg (not_lt_of_ge hk.le)]

private lemma integral_finite_fibers {X J : Type*} [MeasurableSpace X] [MeasurableSpace J]
    [Fintype J] [MeasurableSingletonClass J] {ρ : Measure X}
    {g : X → J} (hg : Measurable g) {f : X → ℝ} (hf : Integrable f ρ) :
    ∫ x, f x ∂ρ = ∑ j, ∫ x in g ⁻¹' {j}, f x ∂ρ := by
  classical
  have he (x : X) : (∑ j : J, (g ⁻¹' {j}).indicator f x) = f x := by
    rw [Finset.sum_eq_single (g x)]
    · simp
    · intro j _ hj
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hj) _
    · simp
  simp_rw [← integral_indicator (hg (measurableSet_singleton _))]
  rw [← integral_finsetSum _ (fun j _ ↦ hf.indicator (hg (measurableSet_singleton j)))]
  simp_rw [he]

private lemma lifted_envelope (μ : ProbabilityMeasure (Cube n)) {ν : ProbabilityMeasure (Outcome n)}
    (hν : Lifted μ ν) (i : Fin n) {f : Price → Price} (hf : Measurable f) :
    ∫ v, weakPay i f v ∂(ν : Measure (Outcome n)) ≤ ∫ v, revenue i v ∂(ν : Measure (Outcome n)) := by
  let fK (k : ℕ) := nodePrice k ∘ lowerNode k ∘ f
  have hfK (k : ℕ) : Measurable (fK k) :=
    (measurable_of_countable (nodePrice k)).comp ((measurable_lowerNode k).comp hf)
  have hlim : Tendsto (fun k ↦ ∫ v, strictPay i (fK k) v ∂(ν : Measure (Outcome n))) atTop
      (𝓝 (∫ v, weakPay i f v ∂(ν : Measure (Outcome n)))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    · exact fun k ↦ (measurable_strictPay i (hfK k)).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      exact Eventually.of_forall fun v ↦
        (Real.norm_of_nonneg (strictPay_bounds i (fK k) v).1).trans_le (strictPay_bounds i (fK k) v).2
    · exact Eventually.of_forall (strict_to_weak i f)
  apply le_of_tendsto' hlim
  intro k
  let G := lowerNode k ∘ f
  have hG : Measurable G := (measurable_lowerNode k).comp hf
  let g := G ∘ recommendation i
  have hg : Measurable g := hG.comp (continuous_recommendation i).measurable
  rw [integral_finite_fibers hg (integrable_unit (measurable_strictPay i (hfK k))
    (strictPay_bounds i (fK k))),
    integral_finite_fibers hg (integrable_unit (continuous_revenue i).measurable (revenue_bounds i))]
  apply Finset.sum_le_sum
  intro j _
  have he : ∫ v in g ⁻¹' {j}, strictPay i (fK k) v ∂(ν : Measure (Outcome n)) =
      ∫ v in g ⁻¹' {j}, strictPay i (fun _ ↦ nodePrice k j) v ∂(ν : Measure (Outcome n)) := by
    apply setIntegral_congr_fun (hg (measurableSet_singleton j))
    intro v hv
    have h : lowerNode k (f (recommendation i v)) = j := hv
    simp [strictPay, fK, h]
  rw [he]
  exact strict_constant_IC μ hν i (gridSize k) (gridSize_pos k) j (hG (measurableSet_singleton j))

end

end FE229


namespace FE229

noncomputable section

variable {n : ℕ}

private lemma utility_le_competing (i : Fin n) (y : Market n) {w : Label n}
    (hw : w ≠ firm i) : utility y w ≤ competing i y :=
  le_finiteMax ((mem_rivals i w).2 hw)

private lemma competing_le_consumer (i : Fin n) (y : Market n) : competing i y ≤ consumer y :=
  finiteMax_le fun w _ ↦ utility_le_consumer y w

private lemma utility_max_iff (i : Fin n) (y : Market n) :
    utility y (firm i) = consumer y ↔ amount (y.2 i) ≤ threshold i y := by
  constructor
  · intro h
    have h₁ := competing_le_consumer i y
    rw [← h, utility_firm] at h₁
    unfold threshold
    linarith only [h₁]
  · intro h
    have h₁ : competing i y ≤ utility y (firm i) := by
      simp only [threshold] at h
      rw [utility_firm]
      linarith only [h]
    apply le_antisymm (utility_le_consumer _ _)
    apply finiteMax_le
    intro w _
    by_cases hw : w = firm i
    · simp [hw]
    · exact (utility_le_competing i y hw).trans h₁

def replacePrice (i : Fin n) (q : Price) (y : Market n) : Market n :=
  (y.1, Function.update y.2 i q)

@[fun_prop] lemma measurable_replacePrice (i : Fin n) :
    Measurable (fun t : Market n × Price ↦ replacePrice i t.2 t.1) := by
  unfold replacePrice
  exact (measurable_fst.comp measurable_fst).prodMk
    (measurable_update'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private lemma competing_replace (i : Fin n) (q : Price) (y : Market n) :
    competing i (replacePrice i q y) = competing i y := by
  have he (w : Label n) (hw : w ∈ rivals i) :
      utility (replacePrice i q y) w = utility y w := by
    rcases label_cases w with rfl | ⟨j, rfl⟩
    · rfl
    · have hj : j ≠ i := fun h ↦ (mem_rivals i _).1 hw (congrArg firm h)
      simp [replacePrice, Function.update_of_ne hj]
  apply le_antisymm
  · exact finiteMax_le fun w hw ↦ (he w hw).trans_le (le_finiteMax hw)
  · exact finiteMax_le fun w hw ↦ (he w hw).symm.trans_le (le_finiteMax hw)

private lemma threshold_replace (i : Fin n) (q : Price) (y : Market n) :
    threshold i (replacePrice i q y) = threshold i y := by
  unfold threshold
  rw [competing_replace]
  rfl

def choiceOutcome (choose : Market n → Label n) (y : Market n) : Outcome n :=
  (y, choose y)

@[fun_prop] lemma measurable_choiceOutcome {choose : Market n → Label n} (hc : Measurable choose) :
    Measurable (choiceOutcome choose) := measurable_id.prodMk hc

def profit (choose : Market n → Label n) (i : Fin n) (y : Market n) : ℝ :=
  revenue i (choiceOutcome choose y)

@[fun_prop] lemma measurable_profit {choose : Market n → Label n} (hc : Measurable choose) (i : Fin n) :
    Measurable (profit choose i) :=
  (continuous_revenue i).measurable.comp (measurable_choiceOutcome hc)

private lemma profit_le_weak {choose : Market n → Label n} (he : Efficient choose)
    (i : Fin n) (q : Price) (y : Market n) :
    profit choose i (replacePrice i q y) ≤ (if amount q ≤ threshold i y then amount q else 0) := by
  by_cases hc : choose (replacePrice i q y) = firm i
  · have h := (he (replacePrice i q y)).1
    rw [hc, utility_max_iff, threshold_replace] at h
    have ht : amount q ≤ threshold i y := by simpa [replacePrice] using h
    change (if choose (replacePrice i q y) = firm i then amount ((replacePrice i q y).2 i) else 0) ≤ _
    rw [if_pos hc, if_pos ht]
    simp [replacePrice]
  · simp [profit, revenue, choiceOutcome, hc]
    split <;> simp

private lemma profit_ge_clip {choose : Market n → Label n} (he : Efficient choose)
    (i : Fin n) (q : Price) (b : ℕ) (y : Market n) :
    amount q * clip ((b : ℝ) * (threshold i y - amount q)) ≤ profit choose i (replacePrice i q y) := by
  let t := replacePrice i q y
  by_cases hq : amount q < threshold i y
  · have hc : choose t = firm i := by
      by_contra h
      have h₁ := utility_le_competing i t h
      have h₂ := utility_le_consumer t (firm i)
      rw [← (he t).1] at h₂
      rw [utility_firm] at h₂
      change amount (y.1 i) - amount (Function.update y.2 i q i) ≤ _ at h₂
      rw [Function.update_self] at h₂
      rw [show competing i t = competing i y from competing_replace i q y] at h₁
      unfold threshold at hq
      linarith only [h₁, h₂, hq]
    have h : profit choose i t = amount q := by
      change (if choose t = firm i then amount (t.2 i) else 0) = _
      rw [if_pos hc]
      simp [t, replacePrice]
    rw [h]
    exact mul_le_of_le_one_right (amount_nonneg q) (clip_bounds _).2
  · rw [clip_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg b)
      (sub_nonpos.mpr (le_of_not_gt hq))), mul_zero]
    exact (revenue_bounds i _).1

abbrev Strategy := Price × Price → Price
abbrev Trial (n : ℕ) := Market n × Cube n

-- The second strategy argument is an independent private uniform draw.
abbrev randomSeeds (n : ℕ) : Measure (Cube n) :=
  Measure.pi fun _ : Fin n ↦ (volume : Measure Price)

def trialLaw (D : ProbabilityMeasure (Market n)) : ProbabilityMeasure (Trial n) :=
  ⟨(D : Measure (Market n)).prod (randomSeeds n), inferInstance⟩

def posted (profile : Fin n → Strategy) (t : Trial n) : Market n :=
  (t.1.1, fun i ↦ profile i (t.1.2 i, t.2 i))

def deviated (profile : Fin n → Strategy) (i : Fin n) (δ : Strategy) (t : Trial n) : Market n :=
  replacePrice i (δ (t.1.2 i, t.2 i)) (posted profile t)

private lemma measurable_trial_input (i : Fin n) :
    Measurable (fun t : Trial n ↦ (t.1.2 i, t.2 i)) := by fun_prop

private lemma measurable_posted {profile : Fin n → Strategy} (hProfile : ∀ i, Measurable (profile i)) :
    Measurable (posted profile) :=
  (measurable_fst.comp measurable_fst).prodMk (.of_eval fun i ↦ (hProfile i).comp (measurable_trial_input i))

private lemma measurable_deviated {profile : Fin n → Strategy} (hProfile : ∀ i, Measurable (profile i))
    (i : Fin n) {δ : Strategy} (hδ : Measurable δ) :
    Measurable (deviated profile i δ) :=
  (measurable_replacePrice i).comp ((measurable_posted hProfile).prodMk (hδ.comp (measurable_trial_input i)))

def BNE (choose : Market n → Label n) (D : ProbabilityMeasure (Market n))
    (profile : Fin n → Strategy) : Prop :=
  ∀ (i : Fin n) (δ : Strategy), Measurable δ →
    ∫ t, profit choose i (deviated profile i δ t) ∂(trialLaw D : Measure (Trial n)) ≤
      ∫ t, profit choose i (posted profile t) ∂(trialLaw D : Measure (Trial n))

def gameOutcome (choose : Market n → Label n) (D : ProbabilityMeasure (Market n))
    (profile : Fin n → Strategy) : ProbabilityMeasure (Outcome n) :=
  (trialLaw D).map (choiceOutcome choose ∘ posted profile)

def Implements (μ : ProbabilityMeasure (Cube n)) (choose : Market n → Label n)
    (target : ℝ × ℝ) : Prop :=
  ∃ (D : ProbabilityMeasure (Market n)) (profile : Fin n → Strategy),
    D.map Prod.fst = μ ∧ (∀ i, Measurable (profile i)) ∧ BNE choose D profile ∧
      surplus (gameOutcome choose D profile) = target

-- A private uniform draw represents each measurable mixed strategy.
private lemma mixed_strategy_representation
    (κ : ProbabilityTheory.Kernel Price Price) [ProbabilityTheory.IsMarkovKernel κ] :
    ∃ profile : Strategy, Measurable profile ∧
      ∀ z : Price, (volume : Measure Price).map (fun u ↦ profile (z, u)) = κ z := by
  obtain ⟨profile, hProfile, hκ⟩ := κ.exists_measurable_map_eq_unitInterval
  exact ⟨Function.uncurry profile, hProfile, hκ⟩

private lemma game_marginal (choose : Market n → Label n) (hc : Measurable choose)
    (D : ProbabilityMeasure (Market n)) {profile : Fin n → Strategy} (hProfile : ∀ i, Measurable (profile i)) :
    (gameOutcome choose D profile).map state = D.map Prod.fst := by
  apply Subtype.ext
  change (((D : Measure (Market n)).prod (randomSeeds n)).map (choiceOutcome choose ∘ posted profile)).map state = _
  rw [Measure.map_map continuous_state.measurable
    ((measurable_choiceOutcome hc).comp (measurable_posted hProfile))]
  change ((D : Measure (Market n)).prod (randomSeeds n)).map
    ((Prod.fst : Market n → Cube n) ∘ (Prod.fst : Trial n → Market n)) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul] <;> rfl

private lemma game_integral (choose : Market n → Label n) (hc : Measurable choose)
    (D : ProbabilityMeasure (Market n)) {profile : Fin n → Strategy} (hProfile : ∀ i, Measurable (profile i))
    {f : Outcome n → ℝ} (hf : Measurable f) :
    ∫ v, f v ∂(gameOutcome choose D profile : Measure (Outcome n)) =
      ∫ t, f (choiceOutcome choose (posted profile t)) ∂(trialLaw D : Measure (Trial n)) :=
  integral_map_of_stronglyMeasurable ((measurable_choiceOutcome hc).comp (measurable_posted hProfile))
    hf.stronglyMeasurable

private lemma bne_test (choose : Market n → Label n) (hc : Measurable choose) (he : Efficient choose)
    (D : ProbabilityMeasure (Market n)) {profile : Fin n → Strategy} (hm : ∀ i, Measurable (profile i))
    (hb : BNE choose D profile) (i : Fin n) (q : Price) (b d : ℕ) (a : Node d) :
    0 ≤ ∫ v, deviationTest i q b d a v ∂(gameOutcome choose D profile : Measure (Outcome n)) := by
  classical
  rw [game_integral choose hc D hm (continuous_deviationTest i q b d a).measurable]
  let ρ := (trialLaw D : Measure (Trial n))
  let L (t : Trial n) := testBracket i q b (choiceOutcome choose (posted profile t))
  let H (z : Price) : Price := ⟨Hat d a z, (hat_bounds d a z).1, (hat_bounds d a z).2⟩
  have hH : Measurable H := (continuous_hat d a).measurable.subtype_mk
  let Z (t : Trial n) := H (recommendation i (choiceOutcome choose (posted profile t)))
  have hZ : Measurable Z := hH.comp ((continuous_recommendation i).measurable.comp
    ((measurable_choiceOutcome hc).comp (measurable_posted hm)))
  have hL : Measurable L :=
    (continuous_testBracket i q b).measurable.comp
      ((measurable_choiceOutcome hc).comp (measurable_posted hm))
  let G (x : Trial n × Price) := if x.2 < Z x.1 then L x.1 else 0
  have hG : Measurable G := Measurable.ite
    (measurableSet_lt measurable_snd (hZ.comp measurable_fst)) (hL.comp measurable_fst) measurable_const
  have hGint : Integrable G (ρ.prod (volume : Measure Price)) :=
    integrable_bounded hG (M := 1) (fun x ↦ by
      unfold G
      split
      · exact bracket_bound i q b _
      · norm_num)
  have hsections (u : Price) : 0 ≤ ∫ t, G (t, u) ∂ρ := by
    let δ (x : Price × Price) := if u < H (profile i x) then q else profile i x
    have hδ : Measurable δ :=
      Measurable.ite (measurableSet_lt measurable_const (hH.comp (hm i))) measurable_const (hm i)
    let R (t : Trial n) := profit choose i (posted profile t)
    let P (t : Trial n) := profit choose i (deviated profile i δ t)
    have hR : Integrable R ρ := integrable_unit
      ((measurable_profit hc i).comp (measurable_posted hm)) (fun t ↦ revenue_bounds i _)
    have hP : Integrable P ρ := integrable_unit
      ((measurable_profit hc i).comp (measurable_deviated hm i hδ)) (fun t ↦ revenue_bounds i _)
    have hF : Integrable (fun t : Trial n ↦ G (t, u)) ρ :=
      integrable_bounded (hG.comp (measurable_id.prodMk measurable_const)) (M := 1) (fun t ↦ by
        unfold G
        split
        · exact bracket_bound i q b _
        · norm_num)
    calc
      0 ≤ (∫ t, R t ∂ρ) - (∫ t, P t ∂ρ) := sub_nonneg.mpr (hb i δ hδ)
      _ = ∫ t, R t - P t ∂ρ := (integral_sub hR hP).symm
      _ ≤ ∫ t, G (t, u) ∂ρ := by
        apply integral_mono (hR.sub hP) hF
        intro t
        have hEq : Z t = H (profile i (t.1.2 i, t.2 i)) := rfl
        change R t - P t ≤ (if u < Z t then L t else 0)
        by_cases h : u < Z t
        · have hδt : δ (t.1.2 i, t.2 i) = q := by simp [δ, ← hEq, h]
          rw [if_pos h]
          change R t - profit choose i (replacePrice i (δ (t.1.2 i, t.2 i)) (posted profile t)) ≤ L t
          rw [hδt]
          exact sub_le_sub_left (profit_ge_clip he i q b (posted profile t)) _
        · have hδt : δ (t.1.2 i, t.2 i) = profile i (t.1.2 i, t.2 i) := by simp [δ, ← hEq, h]
          rw [if_neg h]
          change R t - profit choose i (replacePrice i (δ (t.1.2 i, t.2 i)) (posted profile t)) ≤ 0
          rw [hδt]
          have hup : replacePrice i (profile i (t.1.2 i, t.2 i)) (posted profile t) = posted profile t := by
            simp [replacePrice, posted]
          rw [hup]
          exact sub_self _ |>.le
  have hproduct : 0 ≤ ∫ x, G x ∂ρ.prod (volume : Measure Price) := by
    rw [integral_prod_symm G hGint]
    exact integral_nonneg hsections
  rw [integral_prod G hGint] at hproduct
  have hinner (t : Trial n) : (∫ u : Price, G (t, u)) =
      Hat d a (recommendation i (choiceOutcome choose (posted profile t))) * L t := by
    change (∫ u : Price, (Iio (Z t)).indicator (fun _ ↦ L t) u) = _
    rw [integral_indicator measurableSet_Iio, integral_const]
    simp [measureReal_def, Measure.restrict_apply MeasurableSet.univ, unitInterval.volume_Iio,
      smul_eq_mul, Z, H, (hat_bounds d a (recommendation i (choiceOutcome choose (posted profile t)))).1]
  simp_rw [hinner] at hproduct
  exact hproduct

private lemma game_lifted (μ : ProbabilityMeasure (Cube n)) (choose : Market n → Label n)
    (hc : Measurable choose) (he : Efficient choose)
    (D : ProbabilityMeasure (Market n)) {profile : Fin n → Strategy}
    (hD : D.map Prod.fst = μ) (hProfile : ∀ i, Measurable (profile i)) (hb : BNE choose D profile) :
    Lifted μ (gameOutcome choose D profile) := by
  refine ⟨(game_marginal choose hc D hProfile).trans hD, ?_, ?_⟩
  · apply (ae_gap_iff _).2
    rw [game_integral choose hc D hProfile continuous_gap.measurable]
    have h (y : Market n) : gap (choiceOutcome choose y) = 0 := by
      unfold gap choiceOutcome
      exact sub_eq_zero.mpr (he y).1.symm
    simp_rw [h, integral_zero]
  · intro i m _ j _ b _ d a
    exact bne_test choose hc he D hProfile hb i (quotient m j) b d a

end

end FE229


namespace FE229

noncomputable section

variable {n : ℕ}

private lemma lifted_revenue_le (i : Fin n) (v : Outcome n) (hv : gap v = 0) :
    revenue i v ≤ weakPay i id v := by
  by_cases h : v.2 = firm i
  · have hmax : utility v.1 (firm i) = consumer v.1 := by
      rw [← h]
      exact (sub_eq_zero.mp hv).symm
    simp [revenue, weakPay, recommendation, h, (utility_max_iff i v.1).1 hmax]
  · simpa only [revenue, h, if_false] using (weakPay_bounds i id v).1

private lemma lifted_revenue_eq (μ : ProbabilityMeasure (Cube n)) {ν : ProbabilityMeasure (Outcome n)}
    (hν : Lifted μ ν) (i : Fin n) :
    revenue i =ᵐ[(ν : Measure (Outcome n))] weakPay i id := by
  have hle : revenue i ≤ᵐ[(ν : Measure (Outcome n))] weakPay i id :=
    hν.2.1.mono (lifted_revenue_le i)
  have hR := integrable_unit (ρ := (ν : Measure (Outcome n))) (continuous_revenue i).measurable (revenue_bounds i)
  have hW := integrable_unit (ρ := (ν : Measure (Outcome n))) (measurable_weakPay i measurable_id)
    (weakPay_bounds i id)
  exact (integral_eq_iff_of_ae_le hR hW hle).1
    (le_antisymm (integral_mono_ae hR hW hle) (lifted_envelope μ hν i measurable_id))

-- A positive-price utility maximizer must be the lifted label.
private lemma label_of_positive (v : Outcome n)
    (hv : ∀ i, revenue i v = weakPay i id v) (i : Fin n)
    (hp : 0 < amount (v.1.2 i)) (ht : amount (v.1.2 i) ≤ threshold i v.1) :
    v.2 = firm i := by
  by_contra h
  have hh := hv i
  change (if v.2 = firm i then amount (v.1.2 i) else 0) =
    (if amount (v.1.2 i) ≤ threshold i v.1 then amount (v.1.2 i) else 0) at hh
  rw [if_neg h, if_pos ht] at hh
  linarith only [hh, hp]

private lemma efficient_profit_eq (μ : ProbabilityMeasure (Cube n)) {ν : ProbabilityMeasure (Outcome n)}
    (hν : Lifted μ ν) {choose : Market n → Label n} (he : Efficient choose) :
    ∀ᵐ v ∂(ν : Measure (Outcome n)), ∀ i, profit choose i v.1 = revenue i v := by
  have hE : ∀ᵐ v ∂(ν : Measure (Outcome n)), ∀ i, revenue i v = weakPay i id v :=
    ae_all_iff.2 (lifted_revenue_eq μ hν)
  filter_upwards [hE] with v hv
  intro i
  by_cases ht : amount (v.1.2 i) ≤ threshold i v.1
  · have hr : revenue i v = amount (v.1.2 i) := by
      simpa [weakPay, recommendation, ht] using hv i
    rw [hr]
    by_cases hp : amount (v.1.2 i) = 0
    · simp [profit, revenue, choiceOutcome, hp]
    · have hpi := lt_of_le_of_ne (amount_nonneg (v.1.2 i)) (Ne.symm hp)
      have hiMax := (utility_max_iff i v.1).2 ht
      have hchosen : choose v.1 = firm i := by
        have hvmax := (he v.1).2 (firm i) hiMax
        rcases label_cases (choose v.1) with h | ⟨j, h⟩
        · simp only [h, value_outside, value_firm] at hvmax
          rw [utility_firm] at hiMax
          have hC := (consumer_bounds v.1).1
          linarith only [hvmax, hiMax, hC, hpi]
        · have hjMax := (he v.1).1
          rw [h] at hjMax
          simp only [h, value_firm] at hvmax
          have hprice : amount (v.1.2 i) ≤ amount (v.1.2 j) := by
            simp only [utility_firm] at hiMax hjMax
            linarith only [hiMax, hjMax, hvmax]
          have hlabeli := label_of_positive v hv i hpi ht
          have hlabelj := label_of_positive v hv j (hpi.trans_le hprice)
            ((utility_max_iff j v.1).1 hjMax)
          exact h.trans (hlabelj.symm.trans hlabeli)
      simp [profit, revenue, choiceOutcome, hchosen]
  · have hr : revenue i v = 0 := by simpa [weakPay, recommendation, ht] using hv i
    have hchosen : choose v.1 ≠ firm i := by
      intro h
      have hmax := (he v.1).1
      rw [h] at hmax
      exact ht ((utility_max_iff i v.1).1 hmax)
    rw [hr]
    simp [profit, revenue, choiceOutcome, hchosen]

private lemma pure_recommendation_IC (μ : ProbabilityMeasure (Cube n))
    {ν : ProbabilityMeasure (Outcome n)} (hν : Lifted μ ν)
    {choose : Market n → Label n} (hc : Measurable choose) (he : Efficient choose)
    (i : Fin n) {f : Price → Price} (hf : Measurable f) :
    let D := ν.map Prod.fst
    (∫ y, profit choose i (replacePrice i (f (y.2 i)) y) ∂(D : Measure (Market n))) ≤
      ∫ y, profit choose i y ∂(D : Measure (Market n)) := by
  intro D
  have hp : Measurable (fun y : Market n ↦ profit choose i (replacePrice i (f (y.2 i)) y)) :=
    (measurable_profit hc i).comp
      ((measurable_replacePrice i).comp (measurable_id.prodMk (hf.comp (by fun_prop))))
  change (∫ y, profit choose i (replacePrice i (f (y.2 i)) y) ∂
       (ν : Measure (Outcome n)).map Prod.fst) ≤
    ∫ y, profit choose i y ∂(ν : Measure (Outcome n)).map Prod.fst
  rw [integral_map_of_stronglyMeasurable measurable_fst hp.stronglyMeasurable,
    integral_map_of_stronglyMeasurable measurable_fst (measurable_profit hc i).stronglyMeasurable]
  calc
    _ ≤ ∫ v, weakPay i f v ∂(ν : Measure (Outcome n)) :=
      integral_mono (integrable_unit (hp.comp measurable_fst) (fun _ ↦ revenue_bounds i _))
        (integrable_unit (measurable_weakPay i hf) (weakPay_bounds i f))
        (fun v ↦ profit_le_weak he i (f (v.1.2 i)) v.1)
    _ ≤ ∫ v, revenue i v ∂(ν : Measure (Outcome n)) := lifted_envelope μ hν i hf
    _ = _ := integral_congr_ae ((efficient_profit_eq μ hν he).mono (fun v hv ↦ (hv i).symm))

def direct (_ : Fin n) : Strategy := Prod.fst

private lemma trial_integral_fst (D : ProbabilityMeasure (Market n)) {f : Market n → ℝ}
    (hf : Measurable f) :
    ∫ t, f t.1 ∂(trialLaw D : Measure (Trial n)) = ∫ y, f y ∂(D : Measure (Market n)) := by
  rw [← integral_map_of_stronglyMeasurable measurable_fst hf.stronglyMeasurable]
  change ∫ y, f y ∂(((D : Measure (Market n)).prod (randomSeeds n)).map Prod.fst) = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma product_average_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure X} {η : Measure Y} [IsFiniteMeasure ρ] [IsProbabilityMeasure η]
    {F : X × Y → ℝ} {r : ℝ} (hF : Integrable F (ρ.prod η))
    (h : ∀ u, ∫ x, F (x, u) ∂ρ ≤ r) :
    ∫ t, F t ∂ρ.prod η ≤ r := by
  rw [integral_prod_symm F hF]
  calc
    _ ≤ ∫ _ : Y, r ∂η := integral_mono hF.integral_prod_right (integrable_const r) h
    _ = r := by simp [measureReal_def]

private lemma direct_deviation_integrable (D : ProbabilityMeasure (Market n))
    {choose : Market n → Label n} (hc : Measurable choose)
    (i : Fin n) {δ : Strategy} (hδ : Measurable δ) :
    Integrable (fun t ↦ profit choose i (deviated direct i δ t))
      ((D : Measure (Market n)).prod (randomSeeds n)) := by
  have hd (j : Fin n) : Measurable (direct j) := measurable_fst
  exact integrable_unit ((measurable_profit hc i).comp (measurable_deviated hd i hδ))
    (fun _ ↦ revenue_bounds i _)

private lemma direct_deviated (i : Fin n) (δ : Strategy) (y : Market n) (u : Cube n) :
    deviated direct i δ (y, u) = replacePrice i (δ (y.2 i, u i)) y := rfl

set_option maxHeartbeats 1000000 in
private lemma direct_slice_IC (μ : ProbabilityMeasure (Cube n))
    {ν : ProbabilityMeasure (Outcome n)} (hν : Lifted μ ν)
    {choose : Market n → Label n} (hc : Measurable choose) (he : Efficient choose)
    (i : Fin n) {δ : Strategy} (hδ : Measurable δ) (u : Cube n) :
    let D : Measure (Market n) := ↑(ν.map Prod.fst)
    (∫ y, profit choose i (deviated direct i δ (y, u)) ∂D) ≤
      ∫ y, profit choose i y ∂D := by
  intro D
  have hf : Measurable (fun a : Price ↦ δ (a, u i)) :=
    hδ.comp (measurable_id.prodMk measurable_const)
  simp only [direct_deviated]
  exact pure_recommendation_IC (f := fun a : Price ↦ δ (a, u i)) μ hν hc he i hf

set_option maxHeartbeats 1000000 in
private lemma direct_BNE (μ : ProbabilityMeasure (Cube n))
    {ν : ProbabilityMeasure (Outcome n)} (hν : Lifted μ ν)
    {choose : Market n → Label n} (hc : Measurable choose) (he : Efficient choose) :
    BNE choose (ν.map Prod.fst) direct := by
  intro i δ hδ
  let D : ProbabilityMeasure (Market n) := ν.map Prod.fst
  let F (t : Trial n) : ℝ := profit choose i (deviated direct i δ t)
  let r := ∫ y, profit choose i y ∂(D : Measure (Market n))
  have hf : Integrable F ((D : Measure (Market n)).prod (randomSeeds n)) :=
    direct_deviation_integrable D hc i hδ
  have hs (u : Cube n) : (∫ y, F (y, u) ∂(D : Measure (Market n))) ≤ r :=
    direct_slice_IC μ hν hc he i hδ u
  have h := product_average_le (ρ := (D : Measure (Market n))) (η := randomSeeds n)
    (F := F) (r := r) hf hs
  have heq : (∫ t : Trial n, profit choose i (posted direct t) ∂(trialLaw D : Measure (Trial n))) = r :=
    trial_integral_fst D (measurable_profit hc i)
  exact h.trans_eq heq.symm


private lemma direct_law {choose : Market n → Label n} (hc : Measurable choose)
    (D : ProbabilityMeasure (Market n)) :
    gameOutcome choose D direct = D.map (choiceOutcome choose) := by
  apply Subtype.ext
  change (((D : Measure (Market n)).prod (randomSeeds n)).map (choiceOutcome choose ∘ Prod.fst)) =
    (D : Measure (Market n)).map (choiceOutcome choose)
  rw [← Measure.map_map (measurable_choiceOutcome hc) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

private lemma direct_surplus (μ : ProbabilityMeasure (Cube n))
    {ν : ProbabilityMeasure (Outcome n)} (hν : Lifted μ ν)
    {choose : Market n → Label n} (hc : Measurable choose) (he : Efficient choose) :
    surplus (gameOutcome choose (ν.map Prod.fst) direct) = surplus ν := by
  rw [direct_law hc]
  have hI {f : Outcome n → ℝ} (hf : Measurable f) :
      ∫ v, f v ∂(((ν.map Prod.fst).map (choiceOutcome choose)) : Measure (Outcome n)) =
        ∫ v, f (choiceOutcome choose v.1) ∂(ν : Measure (Outcome n)) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map_of_stronglyMeasurable
      (measurable_choiceOutcome hc) hf.stronglyMeasurable, ProbabilityMeasure.toMeasure_map]
    exact integral_map_of_stronglyMeasurable measurable_fst
      (hf.comp (measurable_choiceOutcome hc)).stronglyMeasurable
  apply Prod.ext
  · exact hI (continuous_consumer.comp continuous_fst).measurable
  · change (∫ v, producer v ∂(((ν.map Prod.fst).map (choiceOutcome choose)) : Measure (Outcome n))) =
      ∫ v, producer v ∂(ν : Measure (Outcome n))
    rw [hI continuous_producer.measurable]
    apply integral_congr_ae
    filter_upwards [efficient_profit_eq μ hν he] with v hv
    rw [producer_eq_sum, producer_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hv i

private lemma lifted_implementation (μ : ProbabilityMeasure (Cube n))
    {ν : ProbabilityMeasure (Outcome n)} (hν : Lifted μ ν)
    {choose : Market n → Label n} (hc : Measurable choose) (he : Efficient choose) :
    Implements μ choose (surplus ν) := by
  refine ⟨ν.map Prod.fst, direct, ?_, (fun _ ↦ measurable_fst), direct_BNE μ hν hc he,
    direct_surplus μ hν hc he⟩
  have h : (ν.map Prod.fst).map Prod.fst = ν.map state := by
    apply Subtype.ext
    exact Measure.map_map measurable_fst measurable_fst
  exact h.trans hν.1

private lemma implementation_lifted (μ : ProbabilityMeasure (Cube n))
    {choose : Market n → Label n} (hc : Measurable choose) (he : Efficient choose)
    {target : ℝ × ℝ} (h : Implements μ choose target) :
    ∃ ν, Lifted μ ν ∧ surplus ν = target := by
  obtain ⟨D, profile, hD, hProfile, hb, htarget⟩ := h
  exact ⟨gameOutcome choose D profile, game_lifted μ choose hc he D hD hProfile hb, htarget⟩

private lemma attainable_closed (μ : ProbabilityMeasure (Cube n))
    {choose : Market n → Label n} (hc : Measurable choose) (he : Efficient choose) :
    IsClosed {target | Implements μ choose target} := by
  have hset : {target | Implements μ choose target} = surplus '' {ν | Lifted μ ν} := by
    ext target
    constructor
    · exact implementation_lifted μ hc he
    · rintro ⟨ν, hν, rfl⟩
      exact lifted_implementation μ hν hc he
  rw [hset]
  exact ((isClosed_lifted μ).isCompact.image continuous_surplus).isClosed

/-- The finite tests characterize exact implementation and closure at a target in Region B. -/
theorem resolution {n : ℕ} (_hn : 2 ≤ n) (μ : ProbabilityMeasure (Cube n))
    (_hdecomp : lawDecomposition μ) (_hfavorite : uniqueFavorite μ) (_haggregate : aggregateIC μ)
    (choose : Market n → Label n) (hc : Measurable choose) (he : Efficient choose)
    (c s : ℝ) (_hB : RegionB μ c s) :
    (Implements μ choose (c, s) ↔ ∀ k : ℕ, FiniteTest μ c s k) ∧
      ((c, s) ∈ closure {target | Implements μ choose target} ↔ Implements μ choose (c, s)) := by
  constructor
  · constructor
    · intro h k
      obtain ⟨ν, hν, hsurplus⟩ := implementation_lifted μ hc he h
      have ht := lifted_finite μ ν hν k
      rwa [hsurplus] at ht
    · intro h
      obtain ⟨ν, hν, hsurplus⟩ := finite_lifted μ c s h
      rw [← hsurplus]
      exact lifted_implementation μ hν hc he
  · rw [(attainable_closed μ hc he).closure_eq]
    rfl

end

end FE229

#print axioms FE229.resolution
