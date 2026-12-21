
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory

noncomputable section

namespace Payoff

/-- All Borel probability laws of real-valued payoffs. -/
abbrev Law := {μ : Measure ℝ // IsProbabilityMeasure μ}

instance law_isProbabilityMeasure (μ : Law) :
    IsProbabilityMeasure (μ : Measure ℝ) := μ.property

/-- The pushforward of the independent product law under addition. -/
def independentSum (μ ν : Law) : Law :=
  ⟨Measure.map (fun p : ℝ × ℝ => p.1 + p.2)
      ((μ : Measure ℝ).prod (ν : Measure ℝ)),
    ⟨by
      have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) :=
        measurable_fst.add measurable_snd
      rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

/-- Finiteness is enforced by the real codomain. No regularity of A is required. -/
def NonzeroStatisticExists : Prop :=
  ∃ A : Law → ℝ, (∀ μ, 0 ≤ A μ) ∧
    (∀ μ ν, A (independentSum μ ν) = A μ + A ν) ∧
    ∃ ρ, 0 < A ρ

/-- A single law dominates every member of a sequence after adding noise.
The noise and the extra independent summand can depend on the index. -/
def CommonBound : Prop :=
  ∀ ν : ℕ → Law, ∃ ρ : Law, ∀ n : ℕ, ∃ η ξ : Law,
    independentSum ρ ξ = independentSum (independentSum (ν n) η) ξ

/-- Only cancellation of finite statistic values is needed here. -/
theorem le_of_noisy_factorization (A : Law → ℝ)
    (h0 : ∀ μ, 0 ≤ A μ)
    (hadd : ∀ μ ν, A (independentSum μ ν) = A μ + A ν)
    {ρ ν η ξ : Law}
    (h : independentSum ρ ξ = independentSum (independentSum ν η) ξ) :
    A ν ≤ A ρ := by
  have e := congrArg A h
  rw [hadd ρ ξ, hadd (independentSum ν η) ξ, hadd ν η] at e
  calc
    A ν ≤ A ν + A η := le_add_of_nonneg_right (h0 η)
    _ = A ρ := (add_right_cancel e).symm

/-- The law of the sum of n + 1 independent copies of the given payoff. -/
def copies (μ : Law) : ℕ → Law
  | 0 => μ
  | n + 1 => independentSum (copies μ n) μ

theorem copies_value (A : Law → ℝ)
    (hadd : ∀ μ ν, A (independentSum μ ν) = A μ + A ν)
    (μ : Law) (n : ℕ) : A (copies μ n) = A μ + (n : ℝ) * A μ := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, hadd, ih, Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- A common upper bound on the noisy factorizations of convolution powers
forces the statistic to vanish at every law. -/
theorem vanishes_of_commonBound (hb : CommonBound) (A : Law → ℝ)
    (h0 : ∀ μ, 0 ≤ A μ)
    (hadd : ∀ μ ν, A (independentSum μ ν) = A μ + A ν)
    (μ : Law) : A μ = 0 := by
  apply le_antisymm _ (h0 μ)
  apply le_of_not_gt
  intro hpos
  obtain ⟨ρ, hρ⟩ := hb (copies μ)
  obtain ⟨n, hn⟩ := exists_nat_gt (A ρ / A μ)
  obtain ⟨η, ξ, heq⟩ := hρ n
  have hu : (n : ℝ) * A μ ≤ A ρ := by
    calc
      (n : ℝ) * A μ ≤ A μ + (n : ℝ) * A μ := le_add_of_nonneg_left (h0 μ)
      _ = A (copies μ n) := (copies_value A hadd μ n).symm
      _ ≤ A ρ := le_of_noisy_factorization A h0 hadd heq
  exact (not_lt_of_ge hu) ((div_lt_iff₀ hpos).mp hn)

theorem noStatistic_of_commonBound (hb : CommonBound) : ¬ NonzeroStatisticExists := by
  rintro ⟨A, h0, hadd, ρ, hρ⟩
  exact hρ.ne' (vanishes_of_commonBound hb A h0 hadd ρ)

end Payoff



open scoped ENNReal

namespace Payoff

/-- Convolution of positive measures, including measures of mass below one. -/
def lawConv (μ ν : Measure ℝ) : Measure ℝ :=
  Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν)

local infixl:70 " ⋆ₘ " => lawConv

private theorem sumPair_measurable :
    Measurable (fun p : ℝ × ℝ => p.1 + p.2) :=
  measurable_fst.add measurable_snd

theorem lintegral_lawConv (μ ν : Measure ℝ) [SFinite ν]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(μ ⋆ₘ ν)) = ∫⁻ x, ∫⁻ y, f (x + y) ∂ν ∂μ := by
  unfold lawConv
  rw [lintegral_map hf sumPair_measurable]
  exact lintegral_prod _ (hf.comp sumPair_measurable).aemeasurable

theorem lawConv_mass (μ ν : Measure ℝ) [SFinite ν] :
    (μ ⋆ₘ ν) Set.univ = μ Set.univ * ν Set.univ := by
  simpa only [lintegral_const, one_mul, mul_one, mul_comm] using
    (lintegral_lawConv μ ν (f := fun _ => 1) measurable_const)

instance lawConv_finite (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (μ ⋆ₘ ν) :=
  ⟨by
    rw [lawConv_mass]
    exact ENNReal.mul_lt_top (measure_lt_top μ _) (measure_lt_top ν _)⟩

private theorem measure_ext_lintegral {μ ν : Measure ℝ}
    (h : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂μ) = ∫⁻ x, f x ∂ν) : μ = ν := by
  apply Measure.ext
  intro s hs
  simpa [lintegral_indicator hs] using
    h (s.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hs)

theorem lawConv_comm (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    μ ⋆ₘ ν = ν ⋆ₘ μ := by
  apply measure_ext_lintegral
  intro f hf
  rw [lintegral_lawConv μ ν hf, lintegral_lawConv ν μ hf,
    lintegral_lintegral_swap]
  · simp only [add_comm]
  · exact (hf.comp sumPair_measurable).aemeasurable

theorem lawConv_assoc (μ ν κ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure κ] :
    μ ⋆ₘ ν ⋆ₘ κ = μ ⋆ₘ (ν ⋆ₘ κ) := by
  apply measure_ext_lintegral
  intro f hf
  have hg : Measurable (fun x : ℝ => ∫⁻ z, f (x + z) ∂κ) := by
    apply Measurable.lintegral_prod_right
    exact hf.comp sumPair_measurable
  rw [lintegral_lawConv (μ ⋆ₘ ν) κ hf, lintegral_lawConv μ ν hg,
    lintegral_lawConv μ (ν ⋆ₘ κ) hf]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hfx : Measurable (fun y : ℝ => f (x + y)) :=
    hf.comp (measurable_const.add measurable_id)
  dsimp only
  rw [lintegral_lawConv ν κ hfx]
  simp only [add_assoc]

theorem lawConv_swap (μ ν κ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure κ] :
    μ ⋆ₘ ν ⋆ₘ κ = μ ⋆ₘ κ ⋆ₘ ν := by
  rw [lawConv_assoc μ ν κ, lawConv_assoc μ κ ν, lawConv_comm ν κ]

theorem lawConv_add (μ ν κ : Measure ℝ) [IsFiniteMeasure κ] :
    (μ + ν) ⋆ₘ κ = μ ⋆ₘ κ + ν ⋆ₘ κ := by
  apply measure_ext_lintegral
  intro f hf
  rw [lintegral_lawConv (μ + ν) κ hf, lintegral_add_measure,
    lintegral_add_measure, lintegral_lawConv μ κ hf, lintegral_lawConv ν κ hf]

theorem lawConv_add_right (μ ν κ : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure κ] :
    μ ⋆ₘ (ν + κ) = μ ⋆ₘ ν + μ ⋆ₘ κ := by
  rw [lawConv_comm μ (ν + κ), lawConv_add, lawConv_comm ν μ, lawConv_comm κ μ]

theorem lawConv_smul (a : ℝ≥0∞) (μ ν : Measure ℝ) [IsFiniteMeasure ν] :
    (a • μ) ⋆ₘ ν = a • (μ ⋆ₘ ν) := by
  apply measure_ext_lintegral
  intro f hf
  rw [lintegral_lawConv (a • μ) ν hf, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_lawConv μ ν hf]

theorem lawConv_sum (μ : ℕ → Measure ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measure.sum μ ⋆ₘ ν = Measure.sum (fun n => μ n ⋆ₘ ν) := by
  apply measure_ext_lintegral
  intro f hf
  rw [lintegral_lawConv (Measure.sum μ) ν hf, lintegral_sum_measure,
    lintegral_sum_measure]
  exact tsum_congr fun n => (lintegral_lawConv (μ n) ν hf).symm

theorem lawConv_dirac (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measure.dirac 0 ⋆ₘ μ = μ := by
  apply measure_ext_lintegral
  intro f hf
  rw [lintegral_lawConv (Measure.dirac 0) μ hf, lintegral_dirac]
  simp only [zero_add]

private theorem mass_cancel {a b c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : a + c = b + c) : a = b := by
  simpa only [ENNReal.add_sub_cancel_right hc] using
    congrArg (fun z : ℝ≥0∞ => z - c) h

private theorem measure_add_cancel {μ ν κ : Measure ℝ} [IsFiniteMeasure κ]
    (h : μ + κ = ν + κ) : μ = ν := by
  apply Measure.ext
  intro s hs
  apply mass_cancel (measure_ne_top κ s)
  simpa only [add_apply] using congrArg (fun m : Measure ℝ => m s) h

/-- Start with M and successively convolve with T. -/
def iterConv (M T : Measure ℝ) : ℕ → Measure ℝ
  | 0 => M
  | n + 1 => iterConv M T n ⋆ₘ T

/-- The positive series M + M*T + M*T*T + ... . -/
def renewal (M T : Measure ℝ) : Measure ℝ := Measure.sum (iterConv M T)

set_option maxHeartbeats 2000000 in
private theorem ennreal_split_first (u : ℕ → ℝ≥0∞) :
    (∑' n, u n) = u 0 + ∑' n, u (n + 1) := by
  have hs (n : ℕ) : (∑ k ∈ Finset.range (n + 1), u k) =
      u 0 + ∑ k ∈ Finset.range n, u (k + 1) := by
    rw [Finset.sum_range_succ']
    ac_rfl
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · apply iSup_le
    intro n
    cases n with
    | zero => simp
    | succ n =>
      exact (hs n).le.trans (le_iSup
        (fun m : ℕ => u 0 + ∑ k ∈ Finset.range m, u (k + 1)) n)
  · refine iSup_le fun n => ?_
    exact (hs n).symm.le.trans (le_iSup
      (fun m : ℕ => ∑ k ∈ Finset.range m, u k) (n + 1))

set_option maxHeartbeats 2000000 in
/-- Split a measure series using its initial term and its successor terms.
Keeping the sequence abstract avoids unfolding convolution inside the sum. -/
private theorem sum_measure_recurrence (m : ℕ → Measure ℝ)
    (a : Measure ℝ) (g : ℕ → Measure ℝ)
    (hzero : m 0 = a) (hsucc : ∀ n : ℕ, m (n + 1) = g n) :
    Measure.sum m = a + Measure.sum g := by
  apply Measure.ext
  intro s hs
  rw [Measure.sum_apply _ hs, add_apply, Measure.sum_apply _ hs]
  calc
    (∑' n, m n s) = m 0 s + ∑' n, m (n + 1) s :=
      ennreal_split_first (fun n => m n s)
    _ = a s + ∑' n, g n s := by
      rw [hzero]
      apply congrArg (fun b : ℝ≥0∞ => a s + b)
      apply tsum_congr
      intro n
      exact congrArg (fun μ : Measure ℝ => μ s) (hsucc n)

set_option maxHeartbeats 800000 in
theorem renewal_eq (M T : Measure ℝ) [IsFiniteMeasure T] :
    renewal M T = M + renewal M T ⋆ₘ T := by
  unfold renewal
  rw [lawConv_sum]
  refine sum_measure_recurrence (iterConv M T) M
    (fun n => iterConv M T n ⋆ₘ T) ?_ ?_
  · rw [iterConv]
  · intro n
    rw [iterConv]

theorem renewal_mass (M T : Measure ℝ) [IsFiniteMeasure T] :
    renewal M T Set.univ = M Set.univ * (1 - T Set.univ)⁻¹ := by
  have h (n : ℕ) : iterConv M T n Set.univ = M Set.univ * T Set.univ ^ n := by
    induction n with
    | zero => simp [iterConv]
    | succ n ih => rw [iterConv, lawConv_mass, ih, pow_succ, mul_assoc]
  rw [renewal, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

private theorem finite_small {T : Measure ℝ} (hT : T Set.univ < 1) :
    IsFiniteMeasure T := ⟨hT.trans ENNReal.one_lt_top⟩

private theorem one_sub_ne_top (x : ℝ≥0∞) : 1 - x ≠ ∞ :=
  (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne

private theorem ratio_lt_one {x y : ℝ≥0∞} (h : x + y < 1) :
    x * (1 - y)⁻¹ < 1 := by
  have hx : x < 1 - y :=
    lt_of_not_ge fun h' => h.not_ge (tsub_le_iff_right.mp h')
  have hp : (0 : ℝ≥0∞) < 1 - y := lt_of_le_of_lt bot_le hx
  apply lt_of_not_ge
  intro ge
  have e : 1 * (1 - y) ≤ x * (1 - y)⁻¹ * (1 - y) :=
    mul_le_mul_of_nonneg_right ge bot_le
  rw [one_mul, mul_assoc, ENNReal.inv_mul_cancel hp.ne' (one_sub_ne_top y),
    mul_one] at e
  exact hx.not_ge e

/-- Unnormalized geometric convolution series, starting at the identity. -/
def visits (T : Measure ℝ) : Measure ℝ := renewal (Measure.dirac 0) T

theorem visits_mass (T : Measure ℝ) [IsFiniteMeasure T] :
    visits T Set.univ = (1 - T Set.univ)⁻¹ := by
  rw [visits, renewal_mass, measure_univ, one_mul]

private theorem visits_finite {T : Measure ℝ} (hT : T Set.univ < 1) :
    IsFiniteMeasure (visits T) := by
  let : IsFiniteMeasure T := finite_small hT
  refine ⟨?_⟩
  rw [visits_mass, lt_top_iff_ne_top]
  exact fun h => (tsub_pos_of_lt hT).ne' (ENNReal.inv_eq_top.mp h)

/-- Normalize the geometric series to a genuine payoff law. -/
def geometricLaw (T : Measure ℝ) (hT : T Set.univ < 1) : Law :=
  ⟨(1 - T Set.univ) • visits T, ⟨by
    let : IsFiniteMeasure T := finite_small hT
    rw [smul_apply, smul_eq_mul, visits_mass]
    exact ENNReal.mul_inv_cancel (tsub_pos_of_lt hT).ne' (one_sub_ne_top _)⟩⟩

theorem visits_action (T X : Measure ℝ) [IsFiniteMeasure T] [IsFiniteMeasure X] :
    visits T ⋆ₘ X = X + visits T ⋆ₘ (T ⋆ₘ X) := by
  calc
    _ = (Measure.dirac 0 + visits T ⋆ₘ T) ⋆ₘ X :=
      congrArg (fun m => m ⋆ₘ X) (renewal_eq (Measure.dirac 0) T)
    _ = _ := by rw [lawConv_add, lawConv_dirac, lawConv_assoc]

private theorem visits_pair (V T X : Measure ℝ)
    [IsFiniteMeasure V] [IsFiniteMeasure T] [IsFiniteMeasure X]
    [IsFiniteMeasure (visits T)] :
    V ⋆ₘ visits T ⋆ₘ X = V ⋆ₘ X + V ⋆ₘ visits T ⋆ₘ (T ⋆ₘ X) := by
  rw [lawConv_assoc V (visits T) X, visits_action T X,
    lawConv_add_right, lawConv_assoc V (visits T) (T ⋆ₘ X)]

/-- Transfer an equality of positive measures through two geometric series.
Only addition of finite measures is cancelled. -/
theorem visits_transfer {S T X Y : Measure ℝ}
    [IsFiniteMeasure X] [IsFiniteMeasure Y]
    (hS : S Set.univ < 1) (hT : T Set.univ < 1)
    (he : S ⋆ₘ X + Y = T ⋆ₘ Y + X) :
    visits T ⋆ₘ X = visits S ⋆ₘ Y := by
  let : IsFiniteMeasure S := finite_small hS
  let : IsFiniteMeasure T := finite_small hT
  let : IsFiniteMeasure (visits S) := visits_finite hS
  let : IsFiniteMeasure (visits T) := visits_finite hT
  have hx := visits_pair (visits T) S X
  have hy := visits_pair (visits S) T Y
  rw [lawConv_comm (visits S) (visits T)] at hy
  let H := visits T ⋆ₘ visits S
  have hh : H ⋆ₘ (S ⋆ₘ X) + H ⋆ₘ Y = H ⋆ₘ (T ⋆ₘ Y) + H ⋆ₘ X := by
    rw [← lawConv_add_right, ← lawConv_add_right, he]
  dsimp only [H] at hh
  rw [hx, hy] at hh
  apply measure_add_cancel (κ := H ⋆ₘ (S ⋆ₘ X) + H ⋆ₘ (T ⋆ₘ Y))
  simpa only [H, add_assoc, add_left_comm, add_comm] using hh.symm

/-- A positive-measure transfer identity yields the required noisy
factorization. Taking masses ensures identical normalization. -/
theorem factor_of_transfer (ξ ν : Law) {S T : Measure ℝ}
    (hT : T Set.univ < 1)
    (he : S ⋆ₘ (ξ : Measure ℝ) + (ν : Measure ℝ) ⋆ₘ (ξ : Measure ℝ) =
      T ⋆ₘ ((ν : Measure ℝ) ⋆ₘ (ξ : Measure ℝ)) + (ξ : Measure ℝ)) :
    ∃ η : Law, independentSum (geometricLaw T hT) ξ =
      independentSum (independentSum ν η) ξ := by
  have hm : S Set.univ = T Set.univ := by
    apply mass_cancel ENNReal.one_ne_top
    simpa only [add_apply, lawConv_mass, measure_univ, mul_one] using
      congrArg (fun m : Measure ℝ => m Set.univ) he
  have hS : S Set.univ < 1 := lt_of_eq_of_lt hm hT
  refine ⟨geometricLaw S hS, ?_⟩
  apply Subtype.ext
  change (geometricLaw T hT : Measure ℝ) ⋆ₘ (ξ : Measure ℝ) =
    (ν : Measure ℝ) ⋆ₘ (geometricLaw S hS : Measure ℝ) ⋆ₘ (ξ : Measure ℝ)
  rw [lawConv_comm (ν : Measure ℝ) (geometricLaw S hS : Measure ℝ), lawConv_assoc]
  change ((1 - T Set.univ) • visits T) ⋆ₘ (ξ : Measure ℝ) =
    ((1 - S Set.univ) • visits S) ⋆ₘ ((ν : Measure ℝ) ⋆ₘ (ξ : Measure ℝ))
  rw [lawConv_smul, lawConv_smul, hm, visits_transfer hS hT he]

/-- Represent a small signed correction by its two positive parts P and N.
All the displayed equalities are exact equalities of positive measures. -/
def SmallCorrections : Prop :=
  ∀ ν : Law, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ (ξ : Law) (P N : Measure ℝ), (P + N) Set.univ ≤ ε ∧
      P ⋆ₘ (ξ : Measure ℝ) + (ξ : Measure ℝ) =
        N ⋆ₘ (ξ : Measure ℝ) + (ν : Measure ℝ) ⋆ₘ (ξ : Measure ℝ)

/-- The positivity step. B contains both correction parts, and W contains
all the other contributions. This construction uses no signed measures. -/
private theorem positive_transfer {P N W B T X Y : Measure ℝ}
    [IsFiniteMeasure B] [IsFiniteMeasure T] [IsFiniteMeasure X] [IsFiniteMeasure Y]
    (hb : B = P + N + W) (ht : T = B + T ⋆ₘ B)
    (hc : P ⋆ₘ X + X = N ⋆ₘ X + Y) :
    ∃ S : Measure ℝ, S ⋆ₘ X + Y = T ⋆ₘ Y + X := by
  have hC : (N + N + W) ⋆ₘ X + Y = B ⋆ₘ X + X := by
    simp only [hb, lawConv_add]
    calc
      _ = (N ⋆ₘ X + Y) + (N ⋆ₘ X + W ⋆ₘ X) := by ac_rfl
      _ = (P ⋆ₘ X + X) + (N ⋆ₘ X + W ⋆ₘ X) := by rw [hc]
      _ = _ := by ac_rfl
  have hD : (P + P + W) ⋆ₘ X + X = B ⋆ₘ X + Y := by
    simp only [hb, lawConv_add]
    calc
      _ = (P ⋆ₘ X + X) + (P ⋆ₘ X + W ⋆ₘ X) := by ac_rfl
      _ = (N ⋆ₘ X + Y) + (P ⋆ₘ X + W ⋆ₘ X) := by rw [hc]
      _ = _ := by ac_rfl
  have tx : X ⋆ₘ T = B ⋆ₘ X + B ⋆ₘ X ⋆ₘ T := by
    calc
      _ = T ⋆ₘ X := lawConv_comm X T
      _ = (B + T ⋆ₘ B) ⋆ₘ X := congrArg (fun m => m ⋆ₘ X) ht
      _ = _ := by rw [lawConv_add, lawConv_comm T B, lawConv_swap B T X]
  have hE : B ⋆ₘ X + (P + P + W) ⋆ₘ X ⋆ₘ T = T ⋆ₘ Y := by
    apply measure_add_cancel (κ := B ⋆ₘ X ⋆ₘ T)
    calc
      _ = (P + P + W) ⋆ₘ X ⋆ₘ T + (B ⋆ₘ X + B ⋆ₘ X ⋆ₘ T) := by ac_rfl
      _ = _ := by rw [← tx, ← lawConv_add, hD, lawConv_add, lawConv_comm Y T, add_comm]
  refine ⟨(N + N + W) + (P + P + W) ⋆ₘ T, ?_⟩
  rw [lawConv_add, lawConv_swap (P + P + W) T X, ← hE]
  calc
    _ = ((N + N + W) ⋆ₘ X + Y) + (P + P + W) ⋆ₘ X ⋆ₘ T := by ac_rfl
    _ = _ := by rw [hC]; ac_rfl

private theorem split_sum_at (m : ℕ → Measure ℝ) (n : ℕ) :
    ∃ W : Measure ℝ, Measure.sum m = m n + W := by
  let g : ℕ → Measure ℝ := fun k => if k = n then 0 else m k
  refine ⟨Measure.sum g, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.sum_apply _ hs, add_apply, Measure.sum_apply _ hs]
  calc
    (∑' k, m k s) = ∑' k, ((if k = n then m n s else 0) + g k s) := by
      apply tsum_congr
      intro k
      by_cases hk : k = n <;> simp [g, hk]
    _ = _ := by
      rw [tsum_add, tsum_eq_single n]
      · simp
      · intro k hk
        simp [hk]

private theorem correction_budgets :
    ∃ ε : ℕ → ℝ≥0∞, (∀ n, 0 < ε n) ∧
      (∑' n, ε n) + (∑' n, ε n) < 1 := by
  let a := ENNReal.ofReal (1 / 4)
  have ha : 0 < a := ENNReal.ofReal_pos.mpr (by norm_num)
  have h3 : a + a + a < 1 := by
    have hq : (0 : ℝ) ≤ 1 / 4 := by norm_num
    dsimp only [a]
    rw [← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_add (add_nonneg hq hq) hq,
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)
  refine ⟨fun n => a * a ^ n, fun n =>
    pos_iff_ne_zero.mpr (mul_ne_zero ha.ne' (pow_ne_zero n ha.ne')), ?_⟩
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← add_mul]
  exact ratio_lt_one h3

/-- From individually arbitrarily small corrections, construct one common
law for an arbitrary countable sequence of payoff distributions. -/
theorem commonBound_of_smallCorrections (hs : SmallCorrections) : CommonBound := by
  intro ν
  obtain ⟨ε, hε, hsum⟩ := correction_budgets
  choose ξ P N hp using fun n : ℕ => hs (ν n) (ε n) (hε n)
  let f : ℕ → Measure ℝ := fun n => P n + N n
  let B := Measure.sum f
  have hB : B Set.univ ≤ ∑' n, ε n := by
    unfold B
    rw [Measure.sum_apply _ MeasurableSet.univ]
    exact tsum_le_tsum fun n => (hp n).1
  have hB₂ : B Set.univ + B Set.univ < 1 :=
    lt_of_le_of_lt (add_le_add hB hB) hsum
  have hB₁ : B Set.univ < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (show 0 ≤ B Set.univ from bot_le)) hB₂
  let : IsFiniteMeasure B := finite_small hB₁
  let T := renewal B B
  have hT : T Set.univ < 1 := by
    unfold T
    rw [renewal_mass]
    exact ratio_lt_one hB₂
  let : IsFiniteMeasure T := finite_small hT
  refine ⟨geometricLaw T hT, fun n => ?_⟩
  obtain ⟨W, hW⟩ := split_sum_at f n
  obtain ⟨S, hS⟩ := positive_transfer (P := P n) (N := N n) (W := W)
    (B := B) (T := T) (X := (ξ n : Measure ℝ))
    (Y := (ν n : Measure ℝ) ⋆ₘ (ξ n : Measure ℝ))
    hW (renewal_eq B B) (hp n).2
  obtain ⟨η, heq⟩ := factor_of_transfer (ξ n) (ν n) hT hS
  exact ⟨η, ξ n, heq⟩

theorem noStatistic_of_smallCorrections (hs : SmallCorrections) :
    ¬ NonzeroStatisticExists :=
  noStatistic_of_commonBound (commonBound_of_smallCorrections hs)

end Payoff






open Filter
open scoped Topology

namespace Payoff

local infixl:70 " ⋆ₘ " => lawConv

/-- Rescaling the monetary units of a payoff. -/
def scaleMeasure (c : ℝ) (M : Measure ℝ) : Measure ℝ :=
  M.map (fun x => c * x)

private theorem scale_measurable (c : ℝ) :
    Measurable (fun x : ℝ => c * x) :=
  measurable_const.mul measurable_id

theorem scaleMeasure_mass (c : ℝ) (M : Measure ℝ) :
    scaleMeasure c M Set.univ = M Set.univ := by
  rw [scaleMeasure, Measure.map_apply (scale_measurable c) MeasurableSet.univ,
    Set.preimage_univ]

instance scaleMeasure_finite (c : ℝ) (M : Measure ℝ) [IsFiniteMeasure M] :
    IsFiniteMeasure (scaleMeasure c M) :=
  ⟨by rw [scaleMeasure_mass]; exact measure_lt_top M _⟩

theorem lintegral_scaleMeasure (c : ℝ) (M : Measure ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(scaleMeasure c M)) = ∫⁻ x, f (c * x) ∂M :=
  lintegral_map hf (scale_measurable c)

theorem scaleMeasure_add (c : ℝ) (M N : Measure ℝ) :
    scaleMeasure c (M + N) = scaleMeasure c M + scaleMeasure c N := by
  apply Measure.ext
  intro s hs
  simp only [scaleMeasure, Measure.map_apply (scale_measurable c) hs, add_apply]

theorem unscale_measure {c : ℝ} (hc : c ≠ 0) (M : Measure ℝ) :
    scaleMeasure c⁻¹ (scaleMeasure c M) = M := by
  apply measure_ext_lintegral
  intro f hf
  have hg : Measurable (fun x : ℝ => f (c⁻¹ * x)) :=
    hf.comp (scale_measurable c⁻¹)
  rw [lintegral_scaleMeasure _ _ hf, lintegral_scaleMeasure _ _ hg]
  simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem scaleMeasure_lawConv (c : ℝ) (M N : Measure ℝ) [IsFiniteMeasure N] :
    scaleMeasure c (M ⋆ₘ N) = scaleMeasure c M ⋆ₘ scaleMeasure c N := by
  apply measure_ext_lintegral
  intro f hf
  have hg : Measurable (fun z : ℝ => f (c * z)) :=
    hf.comp (scale_measurable c)
  have hi : Measurable (fun x : ℝ => ∫⁻ y, f (x + y) ∂(scaleMeasure c N)) := by
    apply Measurable.lintegral_prod_right
    exact hf.comp sumPair_measurable
  rw [lintegral_scaleMeasure c (M ⋆ₘ N) hf, lintegral_lawConv M N hg,
    lintegral_lawConv (scaleMeasure c M) (scaleMeasure c N) hf,
    lintegral_scaleMeasure c M hi]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hh : Measurable (fun y : ℝ => f (c * x + y)) :=
    hf.comp (measurable_const.add measurable_id)
  rw [lintegral_scaleMeasure c N hh]
  simp only [mul_add]

/-- A positive scale tending to zero, chosen independently of the payoff law. -/
def shrinkFactor (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem shrinkFactor_ne_zero (n : ℕ) : shrinkFactor n ≠ 0 := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  exact div_ne_zero one_ne_zero hp.ne'

theorem shrinkFactor_tendsto : Tendsto shrinkFactor atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The discrepancy caused by a small independent payoff can be represented
by two positive measures whose combined mass tends to zero. -/
def ShiftErrors (M : Measure ℝ) : Prop :=
  ∀ ν : Law, ∃ P N : ℕ → Measure ℝ,
    (∀ n, P n + M = N n + scaleMeasure (shrinkFactor n) (ν : Measure ℝ) ⋆ₘ M) ∧
    Tendsto (fun n => (P n + N n) Set.univ) atTop (𝓝 0)

set_option maxHeartbeats 800000 in
/-- Subtract the two discrepancies by rearranging positive measures. -/
private theorem kernel_correction {U V X μ p q r s : Measure ℝ}
    [IsFiniteMeasure U] [IsFiniteMeasure V] [IsFiniteMeasure X] [IsFiniteMeasure μ]
    (hk : U ⋆ₘ X = V ⋆ₘ X + X)
    (hu : p + U = q + μ ⋆ₘ U) (hv : r + V = s + μ ⋆ₘ V) :
    (p + s) ⋆ₘ X + X = (q + r) ⋆ₘ X + μ ⋆ₘ X := by
  have hu' : (p + U) ⋆ₘ X = (q + μ ⋆ₘ U) ⋆ₘ X :=
    congrArg (fun m : Measure ℝ => m ⋆ₘ X) hu
  have hv' : (r + V) ⋆ₘ X = (s + μ ⋆ₘ V) ⋆ₘ X :=
    congrArg (fun m : Measure ℝ => m ⋆ₘ X) hv
  rw [lawConv_add, lawConv_add, lawConv_assoc μ U X, hk, lawConv_add_right] at hu'
  rw [lawConv_add, lawConv_add, lawConv_assoc μ V X] at hv'
  rw [lawConv_add, lawConv_add]
  apply measure_add_cancel (κ := V ⋆ₘ X + μ ⋆ₘ (V ⋆ₘ X))
  calc
    _ = p ⋆ₘ X + (V ⋆ₘ X + X) + (s ⋆ₘ X + μ ⋆ₘ (V ⋆ₘ X)) := by ac_rfl
    _ = _ := by rw [hu', ← hv']; ac_rfl

set_option maxHeartbeats 1000000 in
/-- One fixed exact kernel identity suffices. Rescaling back to the original
units leaves the target payoff law unchanged and preserves error masses. -/
theorem smallCorrections_of_shiftErrors (ξ : Law) (U V : Measure ℝ)
    [IsFiniteMeasure U] [IsFiniteMeasure V]
    (hk : U ⋆ₘ (ξ : Measure ℝ) = V ⋆ₘ (ξ : Measure ℝ) + (ξ : Measure ℝ))
    (hU : ShiftErrors U) (hV : ShiftErrors V) : SmallCorrections := by
  intro ν ε hε
  obtain ⟨p, q, hp, lp⟩ := hU ν
  obtain ⟨r, s, hr, lr⟩ := hV ν
  have hl : Tendsto (fun n => (p n + q n) Set.univ + (r n + s n) Set.univ)
      atTop (𝓝 0) := by
    simpa only [zero_add] using lp.add lr
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hl).2 ε hε).exists
  let ζ : Law := ⟨scaleMeasure (shrinkFactor n)⁻¹ (ξ : Measure ℝ),
    ⟨by rw [scaleMeasure_mass, measure_univ]⟩⟩
  refine ⟨ζ, scaleMeasure (shrinkFactor n)⁻¹ (p n + s n),
    scaleMeasure (shrinkFactor n)⁻¹ (q n + r n), ?_, ?_⟩
  · rw [add_apply, scaleMeasure_mass, scaleMeasure_mass]
    apply le_of_eq_of_le _ hn.le
    simp only [add_apply]
    ac_rfl
  · have he := kernel_correction hk (hp n) (hr n)
    have h := congrArg (scaleMeasure (shrinkFactor n)⁻¹) he
    rw [scaleMeasure_add, scaleMeasure_add, scaleMeasure_lawConv,
      scaleMeasure_lawConv, scaleMeasure_lawConv,
      unscale_measure (shrinkFactor_ne_zero n)] at h
    exact h

/-- A common part approaching the full finite mass leaves a vanishing residual. -/
private theorem residual_mass_zero {a : ℝ≥0∞} (ha : a ≠ ∞)
    {b r : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 a))
    (he : ∀ n, b n + r n = a) : Tendsto r atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => ((not_le_of_gt hx) bot_le).elim, ?_⟩
  intro ε hε
  have hlt : a < a + ε := by
    apply lt_of_le_of_ne (le_add_of_nonneg_right (show 0 ≤ ε from bot_le))
    intro h
    apply hε.ne
    apply mass_cancel ha
    rw [zero_add, add_comm ε a]
    exact h
  have ht : Tendsto (fun n => b n + ε) atTop (𝓝 (a + ε)) :=
    hb.add tendsto_const_nhds
  refine ((tendsto_order.mp ht).1 a hlt).mono ?_
  intro n hn
  apply lt_of_not_ge
  intro h
  exact (not_le_of_gt hn) ((add_le_add le_rfl h).trans (he n).le)

/-- A density on the product of an arbitrary payoff law with Lebesgue
measure, projected onto the second coordinate. -/
private def mixDensity (ν : Law) (g : ℝ × ℝ → ℝ≥0∞) : Measure ℝ :=
  Measure.map Prod.snd (((ν : Measure ℝ).prod volume).withDensity g)

private theorem mixDensity_mass (ν : Law) (g : ℝ × ℝ → ℝ≥0∞) :
    mixDensity ν g Set.univ = ∫⁻ z, g z ∂((ν : Measure ℝ).prod volume) := by
  rw [mixDensity, Measure.map_apply measurable_snd MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

private theorem mixDensity_add (ν : Law) {b d u : ℝ × ℝ → ℝ≥0∞}
    (hb : Measurable b) (he : ∀ z, b z + d z = u z) :
    mixDensity ν b + mixDensity ν d = mixDensity ν u := by
  apply Measure.ext
  intro s hs
  have hs' : MeasurableSet (Prod.snd ⁻¹' s : Set (ℝ × ℝ)) := measurable_snd hs
  simp only [mixDensity, add_apply, Measure.map_apply measurable_snd hs,
    withDensity_apply _ hs']
  rw [← lintegral_add_left hb]
  simp only [he]

private theorem lintegral_mixDensity (ν : Law) {g : ℝ × ℝ → ℝ≥0∞}
    (hg : Measurable g) {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ z, k z ∂(mixDensity ν g)) =
      ∫⁻ y, ∫⁻ x : ℝ, g (y, x) * k x ∂volume ∂(ν : Measure ℝ) := by
  have hk' : Measurable (fun z : ℝ × ℝ => k z.2) := hk.comp measurable_snd
  rw [mixDensity, lintegral_map hk measurable_snd,
    lintegral_withDensity_eq_lintegral_mul _ hg hk']
  exact lintegral_prod (fun z : ℝ × ℝ => g z * k z.2)
    (hg.mul hk').aemeasurable

private theorem mixDensity_base (ν : Law) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    mixDensity ν (fun z => f z.2) = (volume : Measure ℝ).withDensity f := by
  apply measure_ext_lintegral
  intro k hk
  have h : Measurable (fun z : ℝ × ℝ => f z.2) := hf.comp measurable_snd
  rw [lintegral_mixDensity ν h hk, lintegral_withDensity_eq_lintegral_mul _ hf hk]
  simp only [lintegral_const, measure_univ, mul_one]
  rfl

set_option maxHeartbeats 800000 in
private theorem mixDensity_shift (ν : Law) (c : ℝ) {f : ℝ → ℝ≥0∞}
    [IsFiniteMeasure ((volume : Measure ℝ).withDensity f)] (hf : Measurable f) :
    mixDensity ν (fun z => f (z.2 - c * z.1)) =
      scaleMeasure c (ν : Measure ℝ) ⋆ₘ ((volume : Measure ℝ).withDensity f) := by
  apply measure_ext_lintegral
  intro k hk
  have h : Measurable (fun z : ℝ × ℝ => f (z.2 - c * z.1)) :=
    hf.comp (measurable_snd.sub (measurable_const.mul measurable_fst))
  have hi : Measurable (fun x : ℝ =>
      ∫⁻ y, k (x + y) ∂((volume : Measure ℝ).withDensity f)) := by
    apply Measurable.lintegral_prod_right
    exact hk.comp sumPair_measurable
  rw [lintegral_mixDensity ν h hk, lintegral_lawConv _ _ hk,
    lintegral_scaleMeasure c _ hi]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hadd : Measurable (fun x : ℝ => c * y + x) :=
    measurable_const.add measurable_id
  have hk' : Measurable (fun x : ℝ => k (c * y + x)) := hk.comp hadd
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hk']
  let g := fun x : ℝ => f (x - c * y) * k x
  have hg : Measurable g := (hf.comp (measurable_id.sub measurable_const)).mul hk
  have he := lintegral_map (μ := (volume : Measure ℝ)) hg hadd
  rw [(measurePreserving_add_left (volume : Measure ℝ) (c * y)).map_eq] at he
  simp only [g, add_sub_cancel_left] at he
  exact he

/-- The minimum converges even where the density is assigned value zero.
This permits a removable singularity at the origin without changing its law. -/
private theorem min_shift_tendsto {f : ℝ → ℝ≥0∞}
    (hc : ∀ x, f x ≠ 0 → ContinuousAt f x) (x y : ℝ) :
    Tendsto (fun n => min (f (x - shrinkFactor n * y)) (f x)) atTop (𝓝 (f x)) := by
  by_cases hz : f x = 0
  · have he (n : ℕ) : min (f (x - shrinkFactor n * y)) (f x) = f x :=
      min_eq_right (hz.le.trans bot_le)
    simp only [he]
    exact tendsto_const_nhds
  · have hx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
    have hxy : Tendsto (fun n => x - shrinkFactor n * y) atTop (𝓝 x) := by
      simpa only [zero_mul, sub_zero] using hx.sub (shrinkFactor_tendsto.mul_const y)
    have hu : Tendsto (fun n => f (x - shrinkFactor n * y)) atTop (𝓝 (f x)) :=
      (hc x hz).tendsto.comp hxy
    have hb : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)) := tendsto_const_nhds
    simpa only [min_self] using hu.min hb

set_option maxHeartbeats 2000000 in
/-- Arbitrary payoff tails are allowed. The overlap is dominated by the
original density on the product space, independently of the first coordinate. -/
theorem shiftErrors_withDensity {f : ℝ → ℝ≥0∞}
    [IsFiniteMeasure ((volume : Measure ℝ).withDensity f)]
    (hf : Measurable f) (hc : ∀ x, f x ≠ 0 → ContinuousAt f x) :
    ShiftErrors ((volume : Measure ℝ).withDensity f) := by
  intro ν
  let M := (volume : Measure ℝ).withDensity f
  let b := fun z : ℝ × ℝ => f z.2
  let u := fun (n : ℕ) (z : ℝ × ℝ) => f (z.2 - shrinkFactor n * z.1)
  let w := fun (n : ℕ) (z : ℝ × ℝ) => min (u n z) (b z)
  have hb : Measurable b := hf.comp measurable_snd
  have hu (n : ℕ) : Measurable (u n) :=
    hf.comp (measurable_snd.sub (measurable_const.mul measurable_fst))
  have hw (n : ℕ) : Measurable (w n) := (hu n).min hb
  let R := fun n => mixDensity ν (w n)
  let P := fun n => mixDensity ν (fun z => u n z - w n z)
  let N := fun n => mixDensity ν (fun z => b z - w n z)
  have hbase : mixDensity ν b = M := mixDensity_base ν hf
  have hp (n : ℕ) : R n + P n = scaleMeasure (shrinkFactor n) (ν : Measure ℝ) ⋆ₘ M := by
    refine Eq.trans (mixDensity_add ν (d := fun z => u n z - w n z)
      (u := u n) (hw n) ?_) (mixDensity_shift ν (shrinkFactor n) hf)
    intro z
    exact add_tsub_cancel_of_le (min_le_left _ _)
  have hn (n : ℕ) : R n + N n = M := by
    refine Eq.trans (mixDensity_add ν (d := fun z => b z - w n z)
      (u := b) (hw n) ?_) hbase
    intro z
    exact add_tsub_cancel_of_le (min_le_right _ _)
  refine ⟨P, N, ?_, ?_⟩
  · intro n
    calc
      _ = P n + (R n + N n) := congrArg (fun m => P n + m) (hn n).symm
      _ = N n + (R n + P n) := by ac_rfl
      _ = _ := by rw [hp]
  · have hm : (∫⁻ z, b z ∂((ν : Measure ℝ).prod volume)) = M Set.univ := by
      rw [← mixDensity_mass ν b, hbase]
    have hR : Tendsto (fun n => R n Set.univ) atTop (𝓝 (M Set.univ)) := by
      simp only [R, mixDensity_mass]
      rw [← hm]
      refine tendsto_lintegral_of_dominated_convergence b hw
        (fun n => ae_of_all _ fun z => min_le_right _ _) ?_ ?_
      · rw [hm]
        exact measure_ne_top M _
      · exact ae_of_all _ fun z => min_shift_tendsto hc z.2 z.1
    have hP : Tendsto (fun n => P n Set.univ) atTop (𝓝 0) := by
      apply residual_mass_zero (measure_ne_top M _) hR
      intro n
      simpa only [add_apply, lawConv_mass, scaleMeasure_mass, measure_univ, one_mul] using
        congrArg (fun m : Measure ℝ => m Set.univ) (hp n)
    have hN : Tendsto (fun n => N n Set.univ) atTop (𝓝 0) := by
      apply residual_mass_zero (measure_ne_top M _) hR
      intro n
      simpa only [add_apply] using congrArg (fun m : Measure ℝ => m Set.univ) (hn n)
    simpa only [add_apply, zero_add] using hP.add hN

end Payoff



namespace Payoff

local infixl:70 " ⋆ₘ " => lawConv

/-- The unnormalized cosine weight. Its value at zero is immaterial. -/
def waveWeight (s x : ℝ) : ℝ := (1 - Real.cos (s * x)) / x ^ 2

private theorem waveWeight_nonneg (s x : ℝ) : 0 ≤ waveWeight s x :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)

private theorem waveWeight_measurable (s : ℝ) : Measurable (waveWeight s) := by
  have h : Continuous (fun x : ℝ => 1 - Real.cos (s * x)) :=
    continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have h' : Continuous (fun x : ℝ => x ^ 2) := continuous_id.pow 2
  exact h.measurable.div h'.measurable

private theorem waveWeight_continuousAt (s : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (waveWeight s) x := by
  have h : Continuous (fun y : ℝ => 1 - Real.cos (s * y)) :=
    continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have h' : Continuous (fun y : ℝ => y ^ 2) := continuous_id.pow 2
  exact h.continuousAt.div h'.continuousAt (pow_ne_zero 2 hx)

private theorem waveWeight_le_sq (s x : ℝ) : waveWeight s x ≤ s ^ 2 := by
  by_cases hx : x = 0
  · simpa [waveWeight, hx] using sq_nonneg s
  rw [waveWeight, div_le_iff₀ (sq_pos_of_ne_zero hx), ← mul_pow]
  have hc : 1 - (s * x) ^ 2 / 2 ≤ Real.cos (s * x) :=
    Real.one_sub_sq_div_two_le_cos
  linarith [sq_nonneg (s * x)]

private theorem waveWeight_le_tail (s x : ℝ) : waveWeight s x ≤ 2 / x ^ 2 := by
  unfold waveWeight
  apply div_le_div_of_nonneg_right _ (sq_nonneg x)
  linarith [Real.neg_one_le_cos (s * x)]

private theorem waveTail_integrable :
    Integrable ((Set.Ioi (1 : ℝ)).indicator (fun x : ℝ => 2 / x ^ 2)) := by
  have hr : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have he : (fun x : ℝ => 2 / x ^ 2) = (fun x : ℝ => 2 * x ^ (-2 : ℝ)) := by
    funext x
    rw [show (-2 : ℝ) = Int.cast (-2 : ℤ) by norm_num,
      Real.rpow_intCast, zpow_neg, div_eq_mul_inv]
    norm_num
  rw [he]
  have h2 : IntegrableOn (fun x : ℝ => 2 * x ^ (-2 : ℝ)) (Set.Ioi 1) :=
    hr.const_mul (2 : ℝ)
  exact h2.integrable_indicator measurableSet_Ioi

set_option maxHeartbeats 800000 in
/-- A bounded central interval and two inverse-square tails suffice for
integrability at every frequency. -/
theorem waveWeight_integrable (s : ℝ) : Integrable (waveWeight s) := by
  let c := (Set.Icc (-1 : ℝ) 1).indicator (fun _ => s ^ 2)
  let g := (Set.Ioi (1 : ℝ)).indicator (fun x : ℝ => 2 / x ^ 2)
  have hi : IntegrableOn (fun _ : ℝ => s ^ 2) (Set.Icc (-1) 1) :=
    continuous_const.integrableOn_Icc
  have hc : Integrable c := hi.integrable_indicator measurableSet_Icc
  have hg : Integrable g := waveTail_integrable
  have hg' : Integrable (fun x : ℝ => g (-x)) := by
    have hnonneg (x : ℝ) : 0 ≤ g x := by
      by_cases hx : x ∈ Set.Ioi (1 : ℝ)
      · simp only [g, Set.indicator_of_mem hx]
        exact div_nonneg (by norm_num) (sq_nonneg x)
      · simp only [g, Set.indicator_of_notMem hx, le_refl]
    have hpos : 0 < ∫ x : ℝ, g x := by
      apply (integral_pos_iff_support_of_nonneg hnonneg hg).mpr
      have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Function.support g := by
        intro x hx
        have hi : x ∈ Set.Ioi (1 : ℝ) := hx.1
        change g x ≠ 0
        simp only [g, Set.indicator_of_mem hi]
        exact (div_pos (by norm_num : (0 : ℝ) < 2)
          (pow_pos (lt_trans zero_lt_one hx.1) 2)).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      norm_num
    by_contra h
    have hz : (∫ x : ℝ, g (-x)) = 0 := integral_undef h
    rw [integral_neg_eq_self] at hz
    exact hpos.ne' hz
  refine ((hc.add hg).add hg').mono' (waveWeight_measurable s).aestronglyMeasurable ?_
  refine ae_of_all _ (fun x => ?_)
  change ‖waveWeight s x‖ ≤ c x + g x + g (-x)
  rw [Real.norm_eq_abs, abs_of_nonneg (waveWeight_nonneg s x)]
  by_cases hr : 1 < x
  · have hl : ¬ 1 < -x := by linarith
    simpa [c, g, Set.indicator, hr, not_le.mpr hr, hl] using waveWeight_le_tail s x
  by_cases hl : 1 < -x
  · have hx : ¬ -1 ≤ x := by linarith
    simpa [c, g, Set.indicator, hr, hl, hx, neg_sq] using waveWeight_le_tail s x
  · have hx : -1 ≤ x := by linarith
    simpa [c, g, Set.indicator, hr, hl, hx, le_of_not_gt hr] using waveWeight_le_sq s x

/-- A common normalization for all frequencies. -/
def waveConstant : ℝ := ∫ x : ℝ, waveWeight 1 x

theorem waveConstant_pos : 0 < waveConstant := by
  have hp : 0 < waveWeight 1 Real.pi := by
    rw [waveWeight, one_mul, Real.cos_pi]
    exact div_pos (by norm_num) (pow_pos Real.pi_pos 2)
  have hs : Function.support (waveWeight 1) ∈ 𝓝 Real.pi := by
    have hc := (waveWeight_continuousAt 1 Real.pi_pos.ne').tendsto
    refine Filter.mem_of_superset (hc (Ioi_mem_nhds hp)) ?_
    intro x hx
    exact (show 0 < waveWeight 1 x from hx).ne'
  apply (integral_pos_iff_support_of_nonneg (waveWeight_nonneg 1)
    (waveWeight_integrable 1)).mpr
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hsub : Set.Ioo (Real.pi - r) (Real.pi + r) ⊆
      Function.support (waveWeight 1) := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos]
  linarith

/-- Scaling the Lebesgue integral also handles negative frequencies. -/
theorem integral_waveWeight (s : ℝ) :
    (∫ x : ℝ, waveWeight s x) = |s| * waveConstant := by
  by_cases hs : s = 0
  · simp [hs, waveWeight]
  have he (x : ℝ) : waveWeight s x = s ^ 2 * waveWeight 1 (s * x) := by
    simp only [waveWeight, one_mul, mul_pow]
    rw [← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hs)]
  calc
    _ = ∫ x : ℝ, s ^ 2 * waveWeight 1 (s * x) :=
      integral_congr_ae (ae_of_all _ he)
    _ = s ^ 2 * (|s|⁻¹ * waveConstant) := by
      simp only [integral_const_mul, Measure.integral_comp_mul_left,
        abs_inv, smul_eq_mul, waveConstant]
    _ = _ := by
      rw [← sq_abs s, sq, mul_assoc, mul_inv_cancel_left₀ (abs_ne_zero.mpr hs)]

/-- The real transform of the weight divided by the common normalization. -/
def tent (s t : ℝ) : ℝ := (|t + s| + |t - s|) / 2 - |t|

private theorem waveWeight_modulate (s t x : ℝ) :
    Real.cos (t * x) * waveWeight s x =
      (1 / 2 : ℝ) * (waveWeight (t + s) x + waveWeight (t - s) x) - waveWeight t x := by
  simp only [waveWeight, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

theorem integral_waveWeight_cos (s t : ℝ) :
    (∫ x : ℝ, Real.cos (t * x) * waveWeight s x) = tent s t * waveConstant := by
  simp_rw [waveWeight_modulate s t]
  have hi : Integrable (fun x => waveWeight (t + s) x + waveWeight (t - s) x) :=
    (waveWeight_integrable (t + s)).add (waveWeight_integrable (t - s))
  rw [integral_sub (hi.const_mul (1 / 2 : ℝ)) (waveWeight_integrable t),
    integral_const_mul,
    integral_add (waveWeight_integrable (t + s)) (waveWeight_integrable (t - s)),
    integral_waveWeight, integral_waveWeight, integral_waveWeight]
  unfold tent
  ring

theorem integral_waveWeight_sin (s t : ℝ) :
    (∫ x : ℝ, Real.sin (t * x) * waveWeight s x) = 0 := by
  let f := fun x : ℝ => Real.sin (t * x) * waveWeight s x
  have he (x : ℝ) : f (-x) = -f x := by
    simp [f, waveWeight, mul_neg]
  have hn : (∫ x : ℝ, f (-x)) = ∫ x : ℝ, f x := by
    rw [integral_neg_eq_self]
  simp_rw [he, integral_neg] at hn
  change (∫ x : ℝ, f x) = 0
  linarith

/-- Frequency one gives the noise law. Frequency two gives a positive
measure of mass two, using exactly the same normalization. -/
def tentDensity (s x : ℝ) : ℝ := waveConstant⁻¹ * waveWeight s x

def tentMeasure (s : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (tentDensity s x))

private theorem tentDensity_nonneg (s x : ℝ) : 0 ≤ tentDensity s x :=
  mul_nonneg (inv_nonneg.mpr waveConstant_pos.le) (waveWeight_nonneg s x)

private theorem tentDensity_measurable (s : ℝ) : Measurable (tentDensity s) :=
  measurable_const.mul (waveWeight_measurable s)

private theorem tentDensity_integrable (s : ℝ) : Integrable (tentDensity s) :=
  (waveWeight_integrable s).const_mul waveConstant⁻¹

private theorem integral_tentDensity (s : ℝ) : (∫ x, tentDensity s x) = |s| := by
  unfold tentDensity
  rw [integral_const_mul, integral_waveWeight, mul_comm |s| waveConstant,
    inv_mul_cancel_left₀ waveConstant_pos.ne']

theorem tentMeasure_mass (s : ℝ) : tentMeasure s Set.univ = ENNReal.ofReal |s| := by
  rw [tentMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (tentDensity_integrable s)
      (ae_of_all _ (tentDensity_nonneg s)), integral_tentDensity]

instance tentMeasure_finite (s : ℝ) : IsFiniteMeasure (tentMeasure s) :=
  ⟨by rw [tentMeasure_mass]; exact ENNReal.ofReal_lt_top⟩

def tentLaw : Law :=
  ⟨tentMeasure 1, ⟨by rw [tentMeasure_mass, abs_one, ENNReal.ofReal_one]⟩⟩

theorem shiftErrors_tentMeasure (s : ℝ) : ShiftErrors (tentMeasure s) := by
  refine @shiftErrors_withDensity (fun x => ENNReal.ofReal (tentDensity s x))
    (tentMeasure_finite s) (tentDensity_measurable s).ennreal_ofReal ?_
  intro x hx
  have h : x ≠ 0 := by
    intro he
    apply hx
    simp [he, tentDensity, waveWeight]
  have hc : ContinuousAt (tentDensity s) x :=
    continuousAt_const.mul (waveWeight_continuousAt s h)
  exact (ENNReal.continuous_ofReal.tendsto _).comp hc.tendsto

private theorem integral_tentMeasure (s : ℝ) (g : ℝ → ℝ) :
    (∫ x, g x ∂tentMeasure s) = waveConstant⁻¹ * ∫ x, g x * waveWeight s x := by
  rw [tentMeasure, integral_withDensity_eq_integral_toReal_smul
    (tentDensity_measurable s).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (ENNReal.ofReal (tentDensity s x)).toReal • g x =
    waveConstant⁻¹ * (g x * waveWeight s x)
  rw [ENNReal.toReal_ofReal (tentDensity_nonneg s x), smul_eq_mul]
  unfold tentDensity
  ring

theorem integral_tentMeasure_cos (s t : ℝ) :
    (∫ x, Real.cos (t * x) ∂tentMeasure s) = tent s t := by
  rw [integral_tentMeasure, integral_waveWeight_cos, mul_comm (tent s t) waveConstant,
    inv_mul_cancel_left₀ waveConstant_pos.ne']

theorem integral_tentMeasure_sin (s t : ℝ) :
    (∫ x, Real.sin (t * x) ∂tentMeasure s) = 0 := by
  rw [integral_tentMeasure, integral_waveWeight_sin, mul_zero]

private theorem tent_two_on_band {t : ℝ} (h : -1 ≤ t) (h' : t ≤ 1) :
    tent 2 t = tent 1 t + 1 := by
  unfold tent
  rw [abs_of_nonneg (by linarith : 0 ≤ t + 2),
    abs_of_nonpos (by linarith : t - 2 ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ t + 1),
    abs_of_nonpos (by linarith : t - 1 ≤ 0)]
  ring

/-- The frequency-two transform is one plus the frequency-one transform
wherever the latter is nonzero. -/
theorem tent_identity (t : ℝ) :
    tent 2 t * tent 1 t = tent 1 t * tent 1 t + tent 1 t := by
  rcases le_total t (-1) with h | h
  · have hz : tent 1 t = 0 := by
      rw [tent, abs_of_nonpos (by linarith : t + 1 ≤ 0),
        abs_of_nonpos (by linarith : t - 1 ≤ 0), abs_of_nonpos (by linarith : t ≤ 0)]
      ring
    simp [hz]
  rcases le_total 1 t with h' | h'
  · have hz : tent 1 t = 0 := by
      rw [tent, abs_of_nonneg (by linarith : 0 ≤ t + 1),
        abs_of_nonneg (by linarith : 0 ≤ t - 1), abs_of_nonneg (by linarith : 0 ≤ t)]
      ring
    simp [hz]
  · rw [tent_two_on_band h h', add_mul, one_mul]

/-- The complex exponential test function for finite real payoff measures. -/
def phase (t x : ℝ) : ℂ := Complex.exp ((↑(t * x) : ℂ) * Complex.I)

def payoffTransform (M : Measure ℝ) (t : ℝ) : ℂ := ∫ x, phase t x ∂M

private theorem phase_continuous (t : ℝ) : Continuous (phase t) := by
  have h : Continuous (fun x : ℝ => t * x) := continuous_const.mul continuous_id
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp h).mul continuous_const)

private theorem phase_integrable (M : Measure ℝ) [IsFiniteMeasure M] (t : ℝ) :
    Integrable (phase t) M := by
  refine (integrable_const (μ := M) (1 : ℝ)).mono'
    (phase_continuous t).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by simp [phase, Complex.norm_exp]

private theorem phase_add (t x y : ℝ) : phase t (x + y) = phase t x * phase t y := by
  simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem payoffTransform_add (M N : Measure ℝ) [IsFiniteMeasure M] [IsFiniteMeasure N]
    (t : ℝ) : payoffTransform (M + N) t = payoffTransform M t + payoffTransform N t :=
  integral_add_measure (phase_integrable M t) (phase_integrable N t)

theorem payoffTransform_lawConv (M N : Measure ℝ) [IsFiniteMeasure M] [IsFiniteMeasure N]
    (t : ℝ) : payoffTransform (M ⋆ₘ N) t = payoffTransform M t * payoffTransform N t := by
  unfold payoffTransform lawConv
  rw [integral_map sumPair_measurable.aemeasurable
    (phase_continuous t).aestronglyMeasurable]
  simp_rw [phase_add]
  exact integral_prod_mul (phase t) (phase t)

theorem payoffTransform_tentMeasure (s t : ℝ) :
    payoffTransform (tentMeasure s) t = (tent s t : ℂ) := by
  have hr (x : ℝ) : (phase t x).re = Real.cos (t * x) := by
    simp [phase, Complex.exp_re]
  have hi (x : ℝ) : (phase t x).im = Real.sin (t * x) := by
    simp [phase, Complex.exp_im]
  unfold payoffTransform
  apply Complex.ext
  · rw [Complex.ofReal_re]
    have hre : (∫ x, phase t x ∂tentMeasure s).re =
        ∫ x, (phase t x).re ∂tentMeasure s :=
      (integral_re (phase_integrable (tentMeasure s) t)).symm
    rw [hre]
    simp_rw [hr]
    exact integral_tentMeasure_cos s t
  · rw [Complex.ofReal_im]
    have him : (∫ x, phase t x ∂tentMeasure s).im =
        ∫ x, (phase t x).im ∂tentMeasure s :=
      (integral_im (phase_integrable (tentMeasure s) t)).symm
    rw [him]
    simp_rw [hi]
    exact integral_tentMeasure_sin s t

/-- Both sides of the desired positive-measure identity have identical
complex transforms at every real frequency. -/
theorem payoffTransform_kernel (t : ℝ) :
    payoffTransform (tentMeasure 2 ⋆ₘ tentMeasure 1) t =
      payoffTransform (tentMeasure 1 ⋆ₘ tentMeasure 1 + tentMeasure 1) t := by
  simp only [payoffTransform_add, payoffTransform_lawConv, payoffTransform_tentMeasure]
  simpa only [Complex.ofReal_mul, Complex.ofReal_add] using
    congrArg (fun y : ℝ => (y : ℂ)) (tent_identity t)

end Payoff



namespace Payoff

local infixl:70 " ⋆ₘ " => lawConv

private abbrev frequencyBand : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioc 0 1)

private theorem frequencyBand_mem :
    ∀ᵐ t ∂frequencyBand, t ∈ Set.Ioc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

/-- The cosine integral supplies the value at the removable singularity. -/
private def bandProfile (x : ℝ) : ℝ :=
  waveConstant⁻¹ * ∫ t, (1 - t) * Real.cos (t * x) ∂frequencyBand

set_option maxHeartbeats 1000000 in
private theorem bandProfile_eq {x : ℝ} (hx : x ≠ 0) :
    bandProfile x = tentDensity 1 x := by
  let g := fun t : ℝ => (1 - t) * x * Real.sin (t * x) - Real.cos (t * x)
  have hd (t : ℝ) :
      HasDerivAt g (x ^ 2 * ((1 - t) * Real.cos (t * x))) t := by
    have ha := (hasDerivAt_id' t).mul_const x
    have hb := ((hasDerivAt_id' t).const_sub (1 : ℝ)).mul_const x
    unfold g
    convert (hb.mul ha.sin).sub ha.cos using 1
    ring
  have hc : Continuous (fun t : ℝ => x ^ 2 * ((1 - t) * Real.cos (t * x))) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => hd t) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one),
    integral_const_mul] at he
  simp only [g, sub_self, zero_mul, one_mul, mul_zero, Real.sin_zero,
    Real.cos_zero] at he
  unfold bandProfile tentDensity waveWeight
  apply congrArg (fun a : ℝ => waveConstant⁻¹ * a)
  rw [one_mul, eq_div_iff (pow_ne_zero 2 hx), mul_comm]
  exact he.trans (by ring)

private theorem bandProfile_measurable : Measurable bandProfile := by
  have he : bandProfile = fun x => if x = 0 then bandProfile 0 else tentDensity 1 x := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · simp only [ite_eq_right hx, bandProfile_eq hx]
  rw [he]
  exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
    (tentDensity_measurable 1)

private theorem bandProfile_nonneg (x : ℝ) : 0 ≤ bandProfile x := by
  by_cases hx : x = 0
  · subst x
    unfold bandProfile
    refine mul_nonneg (inv_nonneg.mpr waveConstant_pos.le) (integral_nonneg_of_ae ?_)
    refine frequencyBand_mem.mono fun t ht => ?_
    change (0 : ℝ) ≤ (1 - t) * Real.cos (t * 0)
    rw [mul_zero, Real.cos_zero, mul_one]
    exact sub_nonneg.mpr ht.2
  rw [bandProfile_eq hx]
  exact tentDensity_nonneg 1 x

private theorem bandProfile_measure :
    (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (bandProfile x)) =
      tentMeasure 1 := by
  have hn : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  unfold tentMeasure
  apply withDensity_congr_ae
  exact hn.mono fun x hx => congrArg ENNReal.ofReal (bandProfile_eq hx)

/-- Absolute integrability for the exchange of the payoff and frequency
integrals. The bound depends only on frequency. -/
private theorem band_fubini_integrable (M : Measure ℝ) [IsFiniteMeasure M] (x : ℝ) :
    Integrable (fun z : ℝ × ℝ => (1 - z.2) * Real.cos (z.2 * (x - z.1)))
      (M.prod frequencyBand) := by
  have hcc : IntegrableOn (fun t : ℝ => |1 - t|) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id).abs.integrableOn_Icc
  have ht : Integrable (fun t : ℝ => |1 - t|) frequencyBand :=
    hcc.mono_set Set.Ioc_subset_Icc_self
  have hc : Continuous (fun z : ℝ × ℝ => (1 - z.2) * Real.cos (z.2 * (x - z.1))) :=
    (continuous_const.sub continuous_snd).mul
      (Real.continuous_cos.comp (continuous_snd.mul (continuous_const.sub continuous_fst)))
  refine ((integrable_const (μ := M) (1 : ℝ)).mul_prod ht).mono'
    hc.aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  change ‖(1 - z.2) * Real.cos (z.2 * (x - z.1))‖ ≤ 1 * |1 - z.2|
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

set_option maxHeartbeats 1000000 in
private theorem bandProfile_mix (M : Measure ℝ) [IsFiniteMeasure M] (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (bandProfile (x - y)) ∂M) =
      ENNReal.ofReal (waveConstant⁻¹ * ∫ t, (1 - t) *
        (∫ y, Real.cos (t * (x - y)) ∂M) ∂frequencyBand) := by
  have hi := band_fubini_integrable M x
  have hj : Integrable (fun y => bandProfile (x - y)) M :=
    hi.integral_prod_left.const_mul waveConstant⁻¹
  have he : (∫ y, ∫ t, (1 - t) * Real.cos (t * (x - y)) ∂frequencyBand ∂M) =
      ∫ t, ∫ y, (1 - t) * Real.cos (t * (x - y)) ∂M ∂frequencyBand :=
    integral_integral_swap hi
  rw [← ofReal_integral_eq_lintegral_ofReal hj
    (ae_of_all _ fun y => bandProfile_nonneg (x - y))]
  unfold bandProfile
  rw [integral_const_mul, he]
  simp_rw [integral_const_mul]

set_option maxHeartbeats 1200000 in
/-- Translation of Lebesgue measure gives the convolution density on every
Borel set, including sets of infinite Lebesgue measure. -/
private theorem lawConv_tent_apply (M : Measure ℝ) [IsFiniteMeasure M]
    {s : Set ℝ} (hs : MeasurableSet s) :
    (M ⋆ₘ tentMeasure 1) s =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (bandProfile (x - y)) ∂M
        ∂((volume : Measure ℝ).restrict s) := by
  rw [lawConv, Measure.map_apply sumPair_measurable hs,
    Measure.prod_apply (sumPair_measurable hs), lintegral_lintegral_swap]
  · refine lintegral_congr_ae (ae_of_all _ fun y => ?_)
    have hadd : Measurable (fun x : ℝ => y + x) := measurable_const.add measurable_id
    have hg : Measurable (fun x : ℝ => ENNReal.ofReal (bandProfile (x - y))) :=
      (bandProfile_measurable.comp (measurable_id.sub measurable_const)).ennreal_ofReal
    change tentMeasure 1 ((fun x => y + x) ⁻¹' s) =
      ∫⁻ x, ENNReal.ofReal (bandProfile (x - y)) ∂((volume : Measure ℝ).restrict s)
    rw [← bandProfile_measure, withDensity_apply _ (hadd hs),
      ← lintegral_indicator (hadd hs), ← lintegral_indicator hs]
    have he := lintegral_map (μ := (volume : Measure ℝ)) (hg.indicator hs) hadd
    rw [(measurePreserving_add_left (volume : Measure ℝ) y).map_eq] at he
    refine Eq.trans ?_ he.symm
    refine lintegral_congr_ae (ae_of_all _ fun a => ?_)
    by_cases ha : y + a ∈ s
    · have ha' : a ∈ (fun x : ℝ => y + x) ⁻¹' s := ha
      simp only [Set.indicator_of_mem ha', Set.indicator_of_mem ha, add_sub_cancel_left]
    · have ha' : a ∉ (fun x : ℝ => y + x) ⁻¹' s := ha
      simp only [Set.indicator_of_notMem ha', Set.indicator_of_notMem ha]
  · have hg : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (bandProfile (z.1 - z.2))) :=
      (bandProfile_measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
    exact hg.aemeasurable

/-- Agreement of the shifted cosine integrals on the frequency band suffices
for equality after convolution with the noise law. -/
private theorem same_band_convolution (M N : Measure ℝ)
    [IsFiniteMeasure M] [IsFiniteMeasure N]
    (h : ∀ x t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 →
      (∫ y, Real.cos (t * (x - y)) ∂M) = ∫ y, Real.cos (t * (x - y)) ∂N) :
    M ⋆ₘ tentMeasure 1 = N ⋆ₘ tentMeasure 1 := by
  apply Measure.ext
  intro s hs
  rw [lawConv_tent_apply M hs, lawConv_tent_apply N hs]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [bandProfile_mix]
  apply congrArg ENNReal.ofReal
  apply congrArg (fun a : ℝ => waveConstant⁻¹ * a)
  exact integral_congr_ae (frequencyBand_mem.mono fun t ht =>
    congrArg (fun a : ℝ => (1 - t) * a) (h x t ht))

private theorem integrable_unit_bound (M : Measure ℝ) [IsFiniteMeasure M]
    {f : ℝ → ℝ} (hc : Continuous f) (hb : ∀ y, |f y| ≤ 1) : Integrable f M := by
  refine (integrable_const (μ := M) (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
  exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hb y

private theorem integral_shifted_cos (s t x : ℝ) :
    (∫ y, Real.cos (t * (x - y)) ∂tentMeasure s) = Real.cos (t * x) * tent s t := by
  have hm : Continuous (fun y : ℝ => t * y) := continuous_const.mul continuous_id
  have hc : Integrable (fun y => Real.cos (t * y)) (tentMeasure s) :=
    integrable_unit_bound _ (Real.continuous_cos.comp hm) (fun _ => Real.abs_cos_le_one _)
  have hs : Integrable (fun y => Real.sin (t * y)) (tentMeasure s) :=
    integrable_unit_bound _ (Real.continuous_sin.comp hm) (fun _ => Real.abs_sin_le_one _)
  simp_rw [mul_sub t x, Real.cos_sub]
  rw [integral_add (hc.const_mul (Real.cos (t * x))) (hs.const_mul (Real.sin (t * x))),
    integral_const_mul, integral_const_mul, integral_tentMeasure_cos,
    integral_tentMeasure_sin, mul_zero, add_zero]

/-- The exact kernel identity follows by the bounded-frequency cosine
representation, without a general characteristic-function uniqueness theorem. -/
theorem tentMeasure_kernel :
    tentMeasure 2 ⋆ₘ tentMeasure 1 =
      tentMeasure 1 ⋆ₘ tentMeasure 1 + tentMeasure 1 := by
  calc
    _ = (tentMeasure 1 + Measure.dirac 0) ⋆ₘ tentMeasure 1 := by
      apply same_band_convolution
      intro x t ht
      have hf (M : Measure ℝ) [IsFiniteMeasure M] :
          Integrable (fun y => Real.cos (t * (x - y))) M :=
        integrable_unit_bound M (Real.continuous_cos.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))
          (fun _ => Real.abs_cos_le_one _)
      have hlow : -1 ≤ t := by linarith [ht.1]
      rw [integral_add_measure (hf (tentMeasure 1)) (hf (Measure.dirac 0)),
        integral_dirac, sub_zero, integral_shifted_cos, integral_shifted_cos,
        tent_two_on_band hlow ht.2, mul_add, mul_one]
    _ = _ := by rw [lawConv_add, lawConv_dirac]

/-- Every payoff law admits arbitrarily small corrections after independent
noise, with no integrability requirement on the payoff. -/
theorem smallCorrections : SmallCorrections :=
  smallCorrections_of_shiftErrors tentLaw (tentMeasure 2) (tentMeasure 1)
    tentMeasure_kernel (shiftErrors_tentMeasure 2) (shiftErrors_tentMeasure 1)

/-- A simultaneous noisy factorization exists for every sequence of laws. -/
theorem commonBound : CommonBound :=
  commonBound_of_smallCorrections smallCorrections

/-- The zero statistic is the unique everywhere finite nonnegative additive
statistic on the full space of real payoff laws. -/
theorem nonnegative_additive_iff_zero (A : Law → ℝ) :
    ((∀ μ, 0 ≤ A μ) ∧
      (∀ μ ν, A (independentSum μ ν) = A μ + A ν)) ↔
      A = (fun _ => 0) := by
  constructor
  · rintro ⟨h0, hadd⟩
    funext μ
    exact vanishes_of_commonBound commonBound A h0 hadd μ
  · intro h
    simp [h]

end Payoff

/-- FE-248, the full-domain question attributed to Fritz, Mu and Tamuz
(2026, §7). No finite nonnegative statistic on all Borel probability laws
of real payoffs can be additive under independent sums and strictly positive
at even one law. -/
theorem resolution :
    ¬ ∃ A : Payoff.Law → ℝ, (∀ μ, 0 ≤ A μ) ∧
      (∀ μ ν, A (Payoff.independentSum μ ν) = A μ + A ν) ∧
      ∃ ρ, 0 < A ρ :=
  Payoff.noStatistic_of_smallCorrections Payoff.smallCorrections

#print axioms resolution









