
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace FE251

/-- Unnormalized full-information value, target/report-mean covariance,
    and centered report-mean second moment. -/
structure Moments where
  V : ℝ
  p : ℝ
  b : ℝ

namespace Moments

/-- Excess value of the linear coefficient d over the requested guarantee r. -/
def surplus (m : Moments) (r d : ℝ) : ℝ :=
  2 * d * m.p - d ^ 2 * m.b - r * m.V

def disc (m : Moments) (r : ℝ) : ℝ := m.p ^ 2 - m.b * (r * m.V)

def lower (m : Moments) (r : ℝ) : ℝ :=
  (m.p - Real.sqrt (m.disc r)) / m.b

def upper (m : Moments) (r : ℝ) : ℝ :=
  (m.p + Real.sqrt (m.disc r)) / m.b

theorem scaled_surplus (m : Moments) (r d : ℝ) :
    m.b * m.surplus r d = m.disc r - (m.b * d - m.p) ^ 2 := by
  unfold surplus disc
  ring

theorem surplus_nonneg_iff (m : Moments) (r d : ℝ)
    (hb : 0 < m.b) (hΔ : 0 ≤ m.disc r) :
    0 ≤ m.surplus r d ↔ m.lower r ≤ d ∧ d ≤ m.upper r := by
  have hs := m.scaled_surplus r d
  rw [← Real.sq_sqrt hΔ] at hs
  unfold lower upper
  rw [div_le_iff₀ hb, le_div_iff₀ hb, ← mul_nonneg_iff_of_pos_left hb,
    hs, sub_nonneg, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- A weighted sum of two linear-rule surpluses is maximized at any
    coefficient where the weighted first-order terms cancel. -/
theorem weighted_max (a b : Moments) (r u v x d : ℝ)
    (ha : 0 ≤ a.b) (hb : 0 ≤ b.b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : u * (a.p - a.b * x) + v * (b.p - b.b * x) = 0) :
    u * a.surplus r d + v * b.surplus r d ≤
      u * a.surplus r x + v * b.surplus r x := by
  calc
    _ = u * a.surplus r x + v * b.surplus r x -
        (u * a.b + v * b.b) * (d - x) ^ 2 +
        2 * (d - x) * (u * (a.p - a.b * x) + v * (b.p - b.b * x)) := by
          unfold surplus
          ring
    _ ≤ _ := by
      rw [hx, mul_zero, add_zero]
      exact sub_le_self _ (mul_nonneg
        (add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb)) (sq_nonneg _))

/-- Disjoint coefficient intervals would give a nonnegative weighting
    on which every coefficient fails. -/
theorem intervals_overlap (a b : Moments) (r : ℝ)
    (ha : 0 < a.b) (hb : 0 < b.b)
    (hΔa : 0 ≤ a.disc r) (hΔb : 0 ≤ b.disc r)
    (hmix : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ∃ d : ℝ, 0 ≤ u * a.surplus r d + v * b.surplus r d) :
    b.lower r ≤ a.upper r := by
  by_contra h
  have hlt : a.upper r < b.lower r := lt_of_not_ge h
  let x := (a.upper r + b.lower r) / 2
  have h₁ : a.upper r < x := by dsimp [x]; linarith
  have h₂ : x < b.lower r := by dsimp [x]; linarith
  have h₃ : a.p + Real.sqrt (a.disc r) < x * a.b :=
    (div_lt_iff₀ ha).mp h₁
  have h₄ : x * b.b < b.p - Real.sqrt (b.disc r) :=
    (lt_div_iff₀ hb).mp h₂
  have hu : 0 < b.p - b.b * x := by
    linarith only [h₄, Real.sqrt_nonneg (b.disc r)]
  have hv : 0 < a.b * x - a.p := by
    linarith only [h₃, Real.sqrt_nonneg (a.disc r)]
  have hna : a.surplus r x < 0 := by
    apply lt_of_not_ge
    intro hax
    exact (not_le.mpr h₁) ((a.surplus_nonneg_iff r x ha hΔa).mp hax).2
  have hnb : b.surplus r x < 0 := by
    apply lt_of_not_ge
    intro hbx
    exact (not_le.mpr h₂) ((b.surplus_nonneg_iff r x hb hΔb).mp hbx).1
  obtain ⟨d, hd⟩ := hmix _ _ hu.le hv.le
  have hmax := weighted_max a b r _ _ x d ha.le hb.le hu.le hv.le (by ring)
  exact (not_lt_of_ge (hd.trans hmax))
    (add_neg (mul_neg_of_pos_of_neg hu hna) (mul_neg_of_pos_of_neg hv hnb))

/-- Scalar minimax reduction for an arbitrary, possibly infinite collection
    of moment triples. The coefficient is chosen once for the whole set. -/
theorem common_coefficient (S : Set Moments) (r : ℝ)
    (hb : ∀ m ∈ S, 0 < m.b)
    (hmix : ∀ a ∈ S, ∀ b ∈ S, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ∃ d : ℝ, 0 ≤ u * a.surplus r d + v * b.surplus r d) :
    ∃ d : ℝ, ∀ m ∈ S, 0 ≤ m.surplus r d := by
  by_cases hS : S.Nonempty
  · have hΔ : ∀ m ∈ S, 0 ≤ m.disc r := by
      intro m hm
      obtain ⟨d, hd⟩ := hmix m hm m hm 1 0 zero_le_one le_rfl
      simp only [one_mul, zero_mul, add_zero] at hd
      have hmul := mul_nonneg (hb m hm).le hd
      rw [scaled_surplus] at hmul
      exact (sq_nonneg _).trans (sub_nonneg.mp hmul)
    let L : Set ℝ := (fun m : Moments => m.lower r) '' S
    obtain ⟨m₀, hm₀⟩ := hS
    have hne : L.Nonempty := ⟨m₀.lower r, m₀, hm₀, rfl⟩
    have hup : ∀ m ∈ S, m.upper r ∈ upperBounds L := by
      intro m hm y hy
      obtain ⟨n, hn, rfl⟩ := hy
      exact intervals_overlap m n r (hb m hm) (hb n hn)
        (hΔ m hm) (hΔ n hn) (hmix m hm n hn)
    have hbd : BddAbove L := ⟨m₀.upper r, hup m₀ hm₀⟩
    refine ⟨sSup L, ?_⟩
    intro m hm
    apply (m.surplus_nonneg_iff r _ (hb m hm) (hΔ m hm)).mpr
    exact ⟨le_csSup hbd ⟨m, hm, rfl⟩, csSup_le hne (hup m hm)⟩
  · exact ⟨0, fun m hm => False.elim (hS ⟨m, hm⟩)⟩

end Moments
end FE251


namespace FE251

open MeasureTheory

universe u

namespace Moments

/-- Zero second moment is harmless when the corresponding covariance vanishes. -/
theorem common_coefficient_nonneg (S : Set Moments) (r : ℝ)
    (hb : ∀ m ∈ S, 0 ≤ m.b)
    (hz : ∀ m ∈ S, m.b = 0 → m.p = 0)
    (hmix : ∀ a ∈ S, ∀ b ∈ S, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ∃ d : ℝ, 0 ≤ u * a.surplus r d + v * b.surplus r d) :
    ∃ d : ℝ, ∀ m ∈ S, 0 ≤ m.surplus r d := by
  let T : Set Moments := {m ∈ S | 0 < m.b}
  obtain ⟨d, hd⟩ := common_coefficient T r (fun _ hm => hm.2)
    (fun a ha b hb' => hmix a ha.1 b hb'.1)
  refine ⟨d, ?_⟩
  intro m hm
  rcases lt_or_eq_of_le (hb m hm) with h | h
  · exact hd m ⟨hm, h⟩
  · obtain ⟨d', hd'⟩ := hmix m hm m hm 1 0 zero_le_one le_rfl
    have hp := hz m hm h.symm
    simpa only [surplus, hp, h.symm, mul_zero, zero_mul, one_mul, add_zero] using hd'

end Moments

abbrev Coalition (k : ℕ) := Finset (Fin k)

/-- The rule has access to the prior and the ordered vector of reports. -/
abbrev Rule (k : ℕ) := ℝ × (Fin k → ℝ) → ℝ

def linearRule (k : ℕ) (d : ℝ) : Rule k :=
  fun a => a.1 + d * ((∑ i, a.2 i) / (k : ℝ) - a.1)

theorem linearRule_measurable (k : ℕ) (d : ℝ) :
    Measurable (linearRule k d) := by
  have hc : Continuous (linearRule k d) := by
    unfold linearRule
    fun_prop
  exact hc.measurable

/-- The L² characterization of conditional expectation. We quantify over
    versions explicitly. The residual is orthogonal to every square-integrable
    variable measurable in the conditioning field. -/
structure IsConditionalMean {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) (Y X : Ω → ℝ) : Prop where
  sq : MemLp X 2 P
  observable : Measurable[m] X
  orthogonal : ∀ Z : Ω → ℝ, Measurable[m] Z → MemLp Z 2 P →
    (∫ ω, (Y ω - X ω) * Z ω ∂P) = 0

/-- Each signal is represented by its generated sub-σ-algebra. This permits
    arbitrary signal spaces and signals carrying more information than reports.
    The two families of conditional means are supplied with their defining
    projection identities, with no restrictions on the underlying law. -/
structure Law (k : ℕ) where
  Ω : Type u
  [ambient : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  target : Ω → ℝ
  target_sq : MemLp target 2 P
  signal : Fin k → MeasurableSpace Ω
  signal_le : ∀ i, signal i ≤ ambient
  fore : Coalition k → Ω → ℝ
  fore_mean : ∀ A : Coalition k,
    IsConditionalMean P (⨆ i ∈ A, signal i) target (fore A)
  project : Coalition k → Coalition k → Ω → ℝ
  project_mean : ∀ A B : Coalition k,
    IsConditionalMean P (⨆ i ∈ A, signal i) (fore B) (project A B)

attribute [instance] Law.ambient Law.prob

namespace Law

variable {k : ℕ} (W : Law.{u} k)

/-- Pooling signals takes the join of their generated fields. -/
@[instance_reducible] def info (A : Coalition k) : MeasurableSpace W.Ω :=
  ⨆ i ∈ A, W.signal i

theorem info_le (A : Coalition k) : W.info A ≤ W.ambient := by
  exact iSup₂_le fun i _ => W.signal_le i

theorem info_mono {A B : Coalition k} (h : A ⊆ B) : W.info A ≤ W.info B := by
  unfold info
  exact iSup₂_le fun i hi => le_iSup₂_of_le i (h hi) le_rfl

@[simp] theorem info_empty : W.info ∅ = ⊥ := by
  simp [info]

@[simp] theorem info_singleton (i : Fin k) : W.info {i} = W.signal i := by
  simp [info]

def prior : ℝ := ∫ ω, W.target ω ∂W.P

def D (A B : Coalition k) : ℝ :=
  ∫ ω, (W.fore B ω - W.project A B ω) ^ 2 ∂W.P

/-- All pairs of coalitions are tested, including incomparable and overlapping
    coalitions and indices already in either coalition. -/
def Admissible : Prop :=
  ∀ (A B : Coalition k) (i : Fin k),
    W.D (insert i A) (insert i B) ≤ W.D A B

def reports (ω : W.Ω) (i : Fin k) : ℝ := W.fore {i} ω

def predict (g : Rule k) (ω : W.Ω) : ℝ := g (W.prior, W.reports ω)

def center (ω : W.Ω) : ℝ :=
  (∑ i, W.reports ω i) / (k : ℝ) - W.prior

def loss (X : W.Ω → ℝ) : ℝ :=
  ∫ ω, (W.target ω - X ω) ^ 2 ∂W.P

def value (X : W.Ω → ℝ) : ℝ :=
  W.loss (fun _ => W.prior) - W.loss X

/-- The finite-loss clause prevents a nonintegrable squared loss from
    receiving the default value of the real-valued Bochner integral. -/
def Achieves (g : Rule k) (r : ℝ) : Prop :=
  MemLp (W.predict g) 2 W.P ∧
    r * W.value (W.fore Finset.univ) ≤ W.value (W.predict g)

theorem finite_loss_iff (X : W.Ω → ℝ) :
    MemLp X 2 W.P ↔ MemLp (W.target - X) 2 W.P := by
  constructor
  · intro h
    exact W.target_sq.sub h
  · intro h
    simpa only [sub_sub_cancel] using W.target_sq.sub h

def moments : Moments where
  V := W.value (W.fore Finset.univ)
  p := ∫ ω, (W.target ω - W.prior) * W.center ω ∂W.P
  b := ∫ ω, W.center ω ^ 2 ∂W.P

theorem fore_sq (A : Coalition k) : MemLp (W.fore A) 2 W.P :=
  (W.fore_mean A).sq

private theorem sum_sq {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type} (f : ι → Ω → ℝ)
    (hf : ∀ i, MemLp (f i) 2 P) (s : Finset ι) :
    MemLp (fun ω => ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact memLp_const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem center_sq : MemLp W.center 2 W.P := by
  have hs : MemLp (fun ω => ∑ i : Fin k, W.reports ω i) 2 W.P :=
    sum_sq (fun i ω => W.reports ω i) (fun i => W.fore_sq {i}) Finset.univ
  unfold center
  simp only [div_eq_inv_mul]
  exact (hs.const_smul ((k : ℝ)⁻¹)).sub (memLp_const W.prior)

theorem linear_sq (d : ℝ) : MemLp (W.predict (linearRule k d)) 2 W.P := by
  change MemLp (fun ω => W.prior + d * W.center ω) 2 W.P
  exact (memLp_const W.prior).add (W.center_sq.const_smul d)

private theorem integrableSquare {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℝ} (hT : MemLp T 2 P) : Integrable (fun ω => T ω ^ 2) P := by
  simp only [pow_two]
  exact hT.integrable_mul hT

/-- Expansion of an actual expected squared-loss difference. -/
theorem quadratic_gain {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {T Z : Ω → ℝ} (hT : MemLp T 2 P) (hZ : MemLp Z 2 P) (d : ℝ) :
    (∫ ω, T ω ^ 2 ∂P) - (∫ ω, (T ω - d * Z ω) ^ 2 ∂P) =
      2 * d * (∫ ω, T ω * Z ω ∂P) - d ^ 2 * (∫ ω, Z ω ^ 2 ∂P) := by
  have hTZ : Integrable (fun ω => T ω * Z ω) P := hT.integrable_mul hZ
  have h₁ := hTZ.const_mul (2 * d)
  have h₂ := (integrableSquare hZ).const_mul (d ^ 2)
  have he : (fun ω => (T ω - d * Z ω) ^ 2) =
      fun ω => T ω ^ 2 - 2 * d * (T ω * Z ω) + d ^ 2 * Z ω ^ 2 := by
    funext ω
    ring
  have hsub : Integrable (fun ω => T ω ^ 2 - 2 * d * (T ω * Z ω)) P :=
    (integrableSquare hT).sub h₁
  rw [he, integral_add hsub h₂, integral_sub (integrableSquare hT) h₁,
    integral_const_mul, integral_const_mul]
  ring

theorem linear_value (d : ℝ) :
    W.value (W.predict (linearRule k d)) =
      2 * d * W.moments.p - d ^ 2 * W.moments.b := by
  have hT : MemLp (fun ω => W.target ω - W.prior) 2 W.P :=
    W.target_sq.sub (memLp_const W.prior)
  change (∫ ω, (W.target ω - W.prior) ^ 2 ∂W.P) -
    (∫ ω, (W.target ω - (W.prior + d * W.center ω)) ^ 2 ∂W.P) = _
  have he : ∀ ω, W.target ω - (W.prior + d * W.center ω) =
      W.target ω - W.prior - d * W.center ω := by
    intro ω
    ring
  simp only [he]
  exact quadratic_gain hT W.center_sq d

theorem linear_achieves (r d : ℝ) :
    W.Achieves (linearRule k d) r ↔ 0 ≤ W.moments.surplus r d := by
  unfold Achieves
  rw [and_iff_right (W.linear_sq d), W.linear_value, Moments.surplus, sub_nonneg]
  rfl

theorem b_nonneg : 0 ≤ W.moments.b := by
  exact integral_nonneg fun _ => sq_nonneg _

theorem p_zero_of_b_zero (hb : W.moments.b = 0) : W.moments.p = 0 := by
  have hn : 0 ≤ (fun ω => W.center ω ^ 2) := fun _ => sq_nonneg _
  have hz := (integral_eq_zero_iff_of_nonneg hn (integrableSquare W.center_sq)).mp hb
  change (∫ ω, (W.target ω - W.prior) * W.center ω ∂W.P) = 0
  calc
    _ = ∫ _ : W.Ω, (0 : ℝ) ∂W.P := by
      apply integral_congr_ae
      filter_upwards [hz] with ω hω
      change W.center ω ^ 2 = 0 at hω
      rw [sq_eq_zero_iff.mp hω, mul_zero]
    _ = 0 := by simp

end Law

/-- A single rule is fixed before quantifying over all admissible laws. -/
def Guarantees {k : ℕ} (g : Rule k) (r : ℝ) : Prop :=
  ∀ W : Law.{u} k, W.Admissible → W.Achieves g r

def allRates (k : ℕ) : Set ℝ :=
  {r | ∃ g : Rule k, Measurable g ∧ Guarantees.{u} g r}

def linearRates (k : ℕ) : Set ℝ :=
  {r | ∃ d : ℝ, Guarantees.{u} (linearRule k d) r}

theorem linear_subset (k : ℕ) : linearRates.{u} k ⊆ allRates.{u} k := by
  rintro r ⟨d, hd⟩
  exact ⟨linearRule k d, linearRule_measurable k d, hd⟩

/-- Reduction of the uniform economic guarantee to weighted tests of two laws.
    The weights need not sum to one. No positive benchmark is required. -/
theorem linear_of_pair_tests {k : ℕ} {r : ℝ}
    (htest : ∀ W Z : Law.{u} k, W.Admissible → Z.Admissible →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∃ d : ℝ,
        0 ≤ a * W.moments.surplus r d + b * Z.moments.surplus r d) :
    r ∈ linearRates.{u} k := by
  let S : Set Moments :=
    {m | ∃ W : Law.{u} k, W.Admissible ∧ W.moments = m}
  have hb : ∀ m ∈ S, 0 ≤ m.b := by
    rintro _ ⟨W, _, rfl⟩
    exact W.b_nonneg
  have hz : ∀ m ∈ S, m.b = 0 → m.p = 0 := by
    rintro _ ⟨W, _, rfl⟩
    exact W.p_zero_of_b_zero
  have hmix : ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∃ d : ℝ, 0 ≤ a * x.surplus r d + b * y.surplus r d := by
    rintro _ ⟨W, hW, rfl⟩ _ ⟨Z, hZ, rfl⟩
    exact htest W Z hW hZ
  obtain ⟨d, hd⟩ := Moments.common_coefficient_nonneg S r hb hz hmix
  refine ⟨d, ?_⟩
  intro W hW
  exact (W.linear_achieves r d).mpr (hd _ ⟨W, hW, rfl⟩)

end FE251





namespace FE251

open MeasureTheory

universe u

/-- An observable real variable is constant on each fiber of the observation. -/
theorem observable_eq_of_fiber {Ω : Type u} {E : Type*} [mE : MeasurableSpace E]
    {f : Ω → E} {Z : Ω → ℝ}
    (hZ : Measurable[MeasurableSpace.comap f mE] Z)
    {ω η : Ω} (h : f ω = f η) : Z ω = Z η := by
  obtain ⟨s, _, hs⟩ := hZ (measurableSet_singleton (Z η))
  have hη : η ∈ Z ⁻¹' {Z η} := rfl
  change ω ∈ Z ⁻¹' {Z η}
  rw [← hs] at hη ⊢
  change f ω ∈ s
  rw [h]
  exact hη

namespace IsConditionalMean

variable {Ω : Type u} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {P : Measure Ω} {Y X Z : Ω → ℝ}

/-- The exact squared-loss decomposition against any observable L² estimate. -/
theorem pythagoras (h : IsConditionalMean P m Y X) (hY : MemLp Y 2 P)
    (hm : Measurable[m] Z) (hZ : MemLp Z 2 P) :
    (∫ ω, (Y ω - Z ω) ^ 2 ∂P) =
      (∫ ω, (Y ω - X ω) ^ 2 ∂P) + (∫ ω, (Z ω - X ω) ^ 2 ∂P) := by
  have hr : MemLp (fun ω => Y ω - X ω) 2 P := hY.sub h.sq
  have hd : MemLp (fun ω => Z ω - X ω) 2 P := hZ.sub h.sq
  have hor : (∫ ω, (Y ω - X ω) * (Z ω - X ω) ∂P) = 0 :=
    h.orthogonal _ (hm.sub h.observable) hd
  have he : ∀ ω, Y ω - X ω - (Z ω - X ω) = Y ω - Z ω := by
    intro ω
    ring
  have hg := Law.quadratic_gain hr hd 1
  simp only [one_mul, he, hor, mul_zero, one_pow, zero_sub] at hg
  linarith only [hg]

/-- Testing the projection identity against the constant one preserves the prior. -/
theorem integral_eq [IsProbabilityMeasure P] (h : IsConditionalMean P m Y X)
    (hY : MemLp Y 2 P) : (∫ ω, X ω ∂P) = ∫ ω, Y ω ∂P := by
  have ho := h.orthogonal (fun _ => 1) measurable_const (memLp_const _)
  simp only [mul_one] at ho
  rw [integral_sub (hY.integrable (by norm_num)) (h.sq.integrable (by norm_num))] at ho
  exact (sub_eq_zero.mp ho).symm

/-- With the trivial information field the conditional mean is the prior. -/
theorem bot_eq [IsProbabilityMeasure P] (h : IsConditionalMean P ⊥ Y X)
    (hY : MemLp Y 2 P) (ω : Ω) : X ω = ∫ η, Y η ∂P := by
  have he : X = fun _ => X ω := by
    funext η
    have hx : Measurable[MeasurableSpace.comap (fun _ : Ω => ()) ⊤] X :=
      measurable_iff_comap_le.mpr
        ((measurable_iff_comap_le.mp h.observable).trans bot_le)
    exact observable_eq_of_fiber (mE := ⊤) (f := fun _ : Ω => ())
      (ω := η) (η := ω) hx rfl
  calc
    X ω = ∫ _ : Ω, X ω ∂P := by simp
    _ = ∫ η, X η ∂P := by rw [he]
    _ = _ := h.integral_eq hY

end IsConditionalMean

namespace Law

variable {k : ℕ} (W : Law.{u} k)

theorem fore_empty (ω : W.Ω) : W.fore ∅ ω = W.prior := by
  have h : IsConditionalMean W.P (W.info ∅) W.target (W.fore ∅) :=
    W.fore_mean ∅
  rw [W.info_empty] at h
  exact h.bot_eq W.target_sq ω

theorem project_empty (B : Coalition k) (ω : W.Ω) :
    W.project ∅ B ω = W.prior := by
  have h : IsConditionalMean W.P (W.info ∅) (W.fore B) (W.project ∅ B) :=
    W.project_mean ∅ B
  rw [W.info_empty] at h
  exact (h.bot_eq (W.fore_sq B) ω).trans ((W.fore_mean B).integral_eq W.target_sq)

/-- The additional value of a conditional mean equals the squared distance
    from the alternative estimate, in original units. -/
theorem value_gap {m : MeasurableSpace W.Ω} {X Z : W.Ω → ℝ} :
    letI : MeasurableSpace W.Ω := W.ambient
    IsConditionalMean W.P m W.target X → Measurable[m] Z → MemLp Z 2 W.P →
      W.value X - W.value Z = ∫ ω, (Z ω - X ω) ^ 2 ∂W.P := by
  letI : MeasurableSpace W.Ω := W.ambient
  refine fun hX hm hZ => ?_
  have he := hX.pythagoras W.target_sq hm hZ
  change W.loss Z = W.loss X + (∫ ω, (Z ω - X ω) ^ 2 ∂W.P) at he
  unfold value
  rw [he]
  ring

theorem fore_value (A : Coalition k) :
    W.value (W.fore A) = ∫ ω, (W.fore A ω - W.prior) ^ 2 ∂W.P := by
  have hg := W.value_gap (W.fore_mean A) (Z := fun _ => W.prior)
    measurable_const (memLp_const _)
  have hz : W.value (fun _ => W.prior) = 0 := by simp [value]
  rw [hz, sub_zero] at hg
  rw [hg]
  apply integral_congr_ae
  filter_upwards with ω
  ring

theorem benchmark_nonneg : 0 ≤ W.moments.V := by
  change 0 ≤ W.value (W.fore Finset.univ)
  rw [W.fore_value]
  exact integral_nonneg fun _ => sq_nonneg _

/-- The information available to the aggregator is generated by the prior
    and the vector of individual conditional means. -/
@[instance_reducible] def reportInfo : MeasurableSpace W.Ω :=
  MeasurableSpace.comap (fun ω => (W.prior, W.reports ω)) inferInstance

theorem predict_measurable {g : Rule k} (hg : Measurable g) :
    Measurable[W.reportInfo] (W.predict g) := by
  have hi : Measurable[W.reportInfo] (fun ω => (W.prior, W.reports ω)) :=
    measurable_iff_comap_le.mpr le_rfl
  exact hg.comp hi

/-- On a law with linear regression on the reports, every guarantee met by
    a measurable rule is also met on that law by the regression coefficient. -/
theorem linear_achieves_of_conditional {d r : ℝ} {g : Rule k}
    (hx : IsConditionalMean W.P W.reportInfo W.target (W.predict (linearRule k d)))
    (hg : Measurable g) (ha : W.Achieves g r) :
    W.Achieves (linearRule k d) r := by
  have hgap := W.value_gap hx (W.predict_measurable hg) ha.1
  have hn : 0 ≤ W.value (W.predict (linearRule k d)) - W.value (W.predict g) := by
    rw [hgap]
    exact integral_nonneg fun _ => sq_nonneg _
  exact ⟨W.linear_sq d, ha.2.trans (sub_nonneg.mp hn)⟩

end Law

theorem zero_mem_linearRates (k : ℕ) : (0 : ℝ) ∈ linearRates.{u} k := by
  refine ⟨0, ?_⟩
  intro W _
  apply (W.linear_achieves 0 0).mpr
  simp [Moments.surplus]

/-- A matching admissible law may scale all three weighted moments by the
    same positive factor. This suffices for the two-law minimax test. -/
theorem pair_test_of_matching_law {k : ℕ} {g : Rule k} {r : ℝ}
    (hg : Measurable g) (hr : Guarantees.{u} g r)
    (W Z U : Law.{u} k) (a b c d : ℝ) (hc : 0 < c) (hU : U.Admissible)
    (hV : U.moments.V = c * (a * W.moments.V + b * Z.moments.V))
    (hp : U.moments.p = c * (a * W.moments.p + b * Z.moments.p))
    (hb : U.moments.b = c * (a * W.moments.b + b * Z.moments.b))
    (hx : IsConditionalMean U.P U.reportInfo U.target (U.predict (linearRule k d))) :
    0 ≤ a * W.moments.surplus r d + b * Z.moments.surplus r d := by
  have hs := (U.linear_achieves r d).mp
    (U.linear_achieves_of_conditional hx hg (hr U hU))
  have he : U.moments.surplus r d =
      c * (a * W.moments.surplus r d + b * Z.moments.surplus r d) := by
    unfold Moments.surplus
    rw [hV, hp, hb]
    ring
  rw [he] at hs
  exact (mul_nonneg_iff_of_pos_left hc).mp hs

end FE251




namespace FE251

open MeasureTheory
universe u v

/-- The algebraic properties of the real inner product used by the finite
    representation. These require no choice of a norm on an abstract module. -/
class RealForm (E : Type v) [AddCommGroup E] [Module ℝ E] where
  dot : E → E → ℝ
  symm : ∀ x y, dot x y = dot y x
  add_left : ∀ x y z, dot (x + y) z = dot x z + dot y z
  smul_left : ∀ (c : ℝ) (x y : E), dot (c • x) y = c * dot x y
  nonneg : ∀ x, 0 ≤ dot x x
  definite : ∀ x, dot x x = 0 → x = 0

namespace RealForm

instance subspace {E : Type v} [AddCommGroup E] [Module ℝ E] [RealForm E]
    (S : Submodule ℝ E) : RealForm S where
  dot x y := RealForm.dot (x : E) (y : E)
  symm x y := RealForm.symm (x : E) (y : E)
  add_left x y z := RealForm.add_left (x : E) (y : E) (z : E)
  smul_left c x y := RealForm.smul_left c (x : E) (y : E)
  nonneg x := RealForm.nonneg (x : E)
  definite x hx := Subtype.ext (RealForm.definite (x : E) hx)

/-- Expected products give a positive definite real inner product on L².
    Definiteness uses equality almost everywhere in the Lp quotient. -/
instance lp {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} :
    RealForm (Lp ℝ 2 P) where
  dot F G := ∫ ω, F ω * G ω ∂P
  symm F G := by
    change (∫ ω, F ω * G ω ∂P) = ∫ ω, G ω * F ω ∂P
    apply integral_congr_ae
    filter_upwards with ω
    exact mul_comm _ _
  add_left F G H := by
    change (∫ ω, (F + G) ω * H ω ∂P) =
      (∫ ω, F ω * H ω ∂P) + (∫ ω, G ω * H ω ∂P)
    have h₁ : Integrable (fun ω => F ω * H ω) P :=
      (Lp.memLp F).integrable_mul (Lp.memLp H)
    have h₂ : Integrable (fun ω => G ω * H ω) P :=
      (Lp.memLp G).integrable_mul (Lp.memLp H)
    have ha : ⇑(F + G) =ᵐ[P] (⇑F + ⇑G) := by
      apply Lp.coeFn_add
    rw [← integral_add h₁ h₂]
    apply integral_congr_ae
    filter_upwards [ha] with ω hω
    change (F + G) ω = F ω + G ω at hω
    rw [hω, add_mul]
  smul_left c F G := by
    change (∫ ω, (c • F) ω * G ω ∂P) = c * (∫ ω, F ω * G ω ∂P)
    have hs : ⇑(c • F) =ᵐ[P] (c • ⇑F) := by
      apply Lp.coeFn_smul
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hs] with ω hω
    change (c • F) ω = c * F ω at hω
    rw [hω, mul_assoc]
  nonneg F := by
    exact integral_nonneg fun ω => mul_self_nonneg (F ω)
  definite F h := by
    have hn : 0 ≤ (fun ω => F ω * F ω) := fun _ => mul_self_nonneg _
    have hi : Integrable (fun ω => F ω * F ω) P :=
      (Lp.memLp F).integrable_mul (Lp.memLp F)
    have he := (integral_eq_zero_iff_of_nonneg hn hi).mp h
    have hz : ⇑(0 : Lp ℝ 2 P) =ᵐ[P] (fun _ => (0 : ℝ)) := by
      apply Lp.coeFn_zero
    apply Lp.ext
    filter_upwards [he, hz] with ω hω hzero
    change F ω * F ω = 0 at hω
    rw [hzero]
    exact sq_eq_zero_iff.mp ((pow_two (F ω)).trans hω)

end RealForm

open RealForm (dot)

/-- A vector representation of the target and both levels of conditional
    means. The label `none` denotes the target and `some B` denotes the
    forecast of coalition B. -/
structure Diagram (k : ℕ) (E : Type v) where
  target : E
  obs : Coalition k → Option (Coalition k) → E

namespace Diagram

variable {k : ℕ} {E : Type v} [AddCommGroup E] [Module ℝ E]
  [RealForm E] (F : Diagram k E)

def source : Option (Coalition k) → E
  | none => F.target
  | some B => F.obs B none

def residual (A : Coalition k) (q : Option (Coalition k)) : E :=
  F.source q - F.obs A q

def distance (A B : Coalition k) : ℝ :=
  dot (F.residual A (some B)) (F.residual A (some B))

def mean : E := (k : ℝ)⁻¹ • ∑ i : Fin k, F.obs {i} none

def moments : Moments where
  V := dot (F.obs Finset.univ none) (F.obs Finset.univ none)
  p := dot F.target F.mean
  b := dot F.mean F.mean

/-- The residual must be orthogonal to every observation available in
    a subcoalition, including observations of other forecasts. -/
structure Valid : Prop where
  empty_obs : ∀ q, F.obs ∅ q = 0
  orthogonal : ∀ (A : Coalition k) (q : Option (Coalition k))
    (C : Coalition k) (s : Option (Coalition k)), C ⊆ A →
      dot (F.residual A q) (F.obs C s) = 0
  decreasing : ∀ (A B : Coalition k) (i : Fin k),
    F.distance (insert i A) (insert i B) ≤ F.distance A B

/-- The potentially infinite-dimensional ambient space only contributes
    a finite list of vectors to the projection constraints. -/
def entries : Option (Coalition k × Option (Coalition k)) → E
  | none => F.target
  | some (A, q) => F.obs A q

def space : Submodule ℝ E := Submodule.span ℝ (Set.range F.entries)

instance finite_space : FiniteDimensional ℝ F.space :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range F.entries)

def trim : Diagram k F.space where
  target := ⟨F.target, by
    apply Submodule.subset_span
    exact ⟨none, rfl⟩⟩
  obs := fun A q => ⟨F.obs A q, by
    apply Submodule.subset_span
    exact ⟨some (A, q), rfl⟩⟩

theorem trim_distance (A B : Coalition k) :
    F.trim.distance A B = F.distance A B := by
  rfl

theorem trim_valid (h : F.Valid) : F.trim.Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro q
    apply Subtype.ext
    exact h.empty_obs q
  · intro A q C s hCA
    cases q with
    | none => exact h.orthogonal A none C s hCA
    | some B => exact h.orthogonal A (some B) C s hCA
  · intro A B i
    rw [F.trim_distance, F.trim_distance]
    exact h.decreasing A B i

theorem trim_mean : (F.trim.mean : E) = F.mean := by
  change F.space.subtype F.trim.mean = F.mean
  rw [mean, map_smul, map_sum] <;> rfl

theorem trim_moments : F.trim.moments = F.moments := by
  exact congrArg (fun x : E => Moments.mk F.moments.V (dot F.target x) (dot x x))
    F.trim_mean

end Diagram

/-- Evaluate an L² inner product using any almost-everywhere representatives. -/
private theorem lp_pair {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : Lp ℝ 2 P} {f g : Ω → ℝ}
    (hf : ⇑F =ᵐ[P] f) (hg : ⇑G =ᵐ[P] g) :
    dot F G = ∫ ω, f ω * g ω ∂P := by
  change (∫ ω, F ω * G ω ∂P) = _
  apply integral_congr_ae
  filter_upwards [hf, hg] with ω hF hG
  rw [hF, hG]

private theorem lp_square {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Lp ℝ 2 P} {f : Ω → ℝ} (hf : ⇑F =ᵐ[P] f) :
    dot F F = ∫ ω, f ω ^ 2 ∂P := by
  simpa only [pow_two] using lp_pair hf hf

private theorem lp_sum_ae {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type} (s : Finset ι) (F : ι → Lp ℝ 2 P) (f : ι → Ω → ℝ)
    (h : ∀ i, ⇑(F i) =ᵐ[P] f i) :
    ⇑(∑ i ∈ s, F i) =ᵐ[P] (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Lp.coeFn_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have ha : ⇑(F i + ∑ j ∈ s, F j) =ᵐ[P]
        (⇑(F i) + ⇑(∑ j ∈ s, F j)) := by
      apply Lp.coeFn_add
    filter_upwards [ha, h i, ih] with ω hω hiω hsω
    change _ = F i ω + (∑ j ∈ s, F j) ω at hω
    rw [hω, hiω, hsω]

namespace Law

variable {k : ℕ} (W : Law.{u} k)

def raw : Option (Coalition k) → W.Ω → ℝ
  | none => W.target
  | some B => W.fore B

def fitted (A : Coalition k) : Option (Coalition k) → W.Ω → ℝ
  | none => W.fore A
  | some B => W.project A B

theorem fitted_mean (A : Coalition k) (q : Option (Coalition k)) :
    IsConditionalMean W.P (W.info A) (W.raw q) (W.fitted A q) := by
  cases q with
  | none => exact W.fore_mean A
  | some B => exact W.project_mean A B

theorem fitted_empty (q : Option (Coalition k)) (ω : W.Ω) :
    W.fitted ∅ q ω = W.prior := by
  cases q with
  | none => exact W.fore_empty ω
  | some B => exact W.project_empty B ω

/-- Center a square-integrable variable using the prior of the original law. -/
def centeredVec (X : W.Ω → ℝ) (hX : MemLp X 2 W.P) : Lp ℝ 2 W.P :=
  let h : MemLp (fun ω => X ω - W.prior) 2 W.P :=
    hX.sub (memLp_const W.prior)
  h.toLp _

theorem centeredVec_ae (X : W.Ω → ℝ) (hX : MemLp X 2 W.P) :
    ⇑(W.centeredVec X hX) =ᵐ[W.P] (fun ω => X ω - W.prior) := by
  unfold centeredVec
  apply MemLp.coeFn_toLp

def diagram : Diagram k (Lp ℝ 2 W.P) where
  target := W.centeredVec W.target W.target_sq
  obs := fun A q => W.centeredVec (W.fitted A q) (W.fitted_mean A q).sq

theorem diagram_target_ae :
    ⇑(W.diagram.target) =ᵐ[W.P] (fun ω => W.target ω - W.prior) :=
  W.centeredVec_ae W.target W.target_sq

theorem diagram_obs_ae (A : Coalition k) (q : Option (Coalition k)) :
    ⇑(W.diagram.obs A q) =ᵐ[W.P] (fun ω => W.fitted A q ω - W.prior) :=
  W.centeredVec_ae (W.fitted A q) (W.fitted_mean A q).sq

theorem diagram_source_ae (q : Option (Coalition k)) :
    ⇑(W.diagram.source q) =ᵐ[W.P] (fun ω => W.raw q ω - W.prior) := by
  cases q with
  | none => exact W.diagram_target_ae
  | some B => exact W.diagram_obs_ae B none

theorem diagram_residual_ae (A : Coalition k) (q : Option (Coalition k)) :
    ⇑(W.diagram.residual A q) =ᵐ[W.P] (fun ω => W.raw q ω - W.fitted A q ω) := by
  have hs : ⇑(W.diagram.residual A q) =ᵐ[W.P]
      (⇑(W.diagram.source q) - ⇑(W.diagram.obs A q)) := by
    unfold Diagram.residual
    apply Lp.coeFn_sub
  filter_upwards [hs, W.diagram_source_ae q, W.diagram_obs_ae A q] with ω h h₁ h₂
  change _ = W.diagram.source q ω - W.diagram.obs A q ω at h
  rw [h, h₁, h₂]
  ring

theorem diagram_distance (A B : Coalition k) :
    W.diagram.distance A B = W.D A B := by
  exact lp_square (W.diagram_residual_ae A (some B))

/-- Every admissible law supplies the full family of projection constraints.
    This uses all the original comparisons, with no nesting assumption on A,B. -/
theorem diagram_valid (hW : W.Admissible) : W.diagram.Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro q
    apply Lp.ext
    have hz : ⇑(0 : Lp ℝ 2 W.P) =ᵐ[W.P] (fun _ => (0 : ℝ)) := by
      apply Lp.coeFn_zero
    filter_upwards [W.diagram_obs_ae ∅ q, hz] with ω hω hzero
    rw [hω, hzero, W.fitted_empty, sub_self]
  · intro A q C s hCA
    rw [lp_pair (W.diagram_residual_ae A q) (W.diagram_obs_ae C s)]
    have ho := W.fitted_mean C s
    have hm : Measurable[W.info A] (fun ω => W.fitted C s ω - W.prior) :=
      (ho.observable.mono (W.info_mono hCA) le_rfl).sub measurable_const
    exact (W.fitted_mean A q).orthogonal _ hm
      (ho.sq.sub (memLp_const W.prior))
  · intro A B i
    rw [W.diagram_distance, W.diagram_distance]
    exact hW A B i

/-- The vector average represents the actual centered average of the reports. -/
theorem diagram_mean_ae (hk : 0 < k) :
    ⇑(W.diagram.mean) =ᵐ[W.P] W.center := by
  let U : Fin k → Lp ℝ 2 W.P := fun i => W.diagram.obs {i} none
  have hU : ∀ i, ⇑(U i) =ᵐ[W.P] (fun ω => W.reports ω i - W.prior) :=
    fun i => W.diagram_obs_ae {i} none
  have hs := lp_sum_ae Finset.univ U (fun i ω => W.reports ω i - W.prior) hU
  have ht : ⇑(W.diagram.mean) =ᵐ[W.P] ((k : ℝ)⁻¹ • ⇑(∑ i, U i)) := by
    change ⇑((k : ℝ)⁻¹ • ∑ i, U i) =ᵐ[W.P] _
    apply Lp.coeFn_smul
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  filter_upwards [ht, hs] with ω htω hsω
  change W.diagram.mean ω = (k : ℝ)⁻¹ * (∑ i, U i) ω at htω
  change (∑ i, U i) ω = ∑ i, (W.reports ω i - W.prior) at hsω
  rw [htω, hsω, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hk',
    one_mul, center, div_eq_inv_mul]

theorem diagram_moments (hk : 0 < k) : W.diagram.moments = W.moments := by
  have hV : dot (W.diagram.obs Finset.univ none) (W.diagram.obs Finset.univ none) =
      W.value (W.fore Finset.univ) := by
    rw [W.fore_value]
    exact lp_square (W.diagram_obs_ae Finset.univ none)
  unfold Diagram.moments
  rw [hV, lp_pair W.diagram_target_ae (W.diagram_mean_ae hk),
    lp_square (W.diagram_mean_ae hk)] <;> rfl

/-- An exact finite-dimensional representation in the original units.
    Neither a positive benchmark nor a bound on the signal space is needed. -/
theorem finite_representation (hk : 0 < k) (hW : W.Admissible) :
    FiniteDimensional ℝ W.diagram.space ∧ W.diagram.trim.Valid ∧
      W.diagram.trim.moments = W.moments ∧
      ∀ A B, W.diagram.trim.distance A B = W.D A B := by
  refine ⟨inferInstance, W.diagram.trim_valid (W.diagram_valid hW),
    W.diagram.trim_moments.trans (W.diagram_moments hk), ?_⟩
  intro A B
  exact (W.diagram.trim_distance A B).trans (W.diagram_distance A B)

end Law
end FE251





namespace FE251

universe u v w

namespace Moments

def scale (m : Moments) (c : ℝ) : Moments :=
  ⟨c * m.V, c * m.p, c * m.b⟩

def combine (m n : Moments) (a b : ℝ) : Moments :=
  ⟨a * m.V + b * n.V, a * m.p + b * n.p, a * m.b + b * n.b⟩

theorem surplus_scale (m : Moments) (c r d : ℝ) :
    (m.scale c).surplus r d = c * m.surplus r d := by
  simp only [surplus, scale]
  ring

theorem surplus_combine (m n : Moments) (a b r d : ℝ) :
    (m.combine n a b).surplus r d = a * m.surplus r d + b * n.surplus r d := by
  simp only [surplus, combine]
  ring

end Moments

namespace RealForm

variable {E : Type v} [AddCommGroup E] [Module ℝ E] [RealForm E]

theorem smul_right (c : ℝ) (x y : E) : dot x (c • y) = c * dot x y := by
  rw [RealForm.symm x (c • y), RealForm.smul_left, RealForm.symm y x]

theorem add_right (x y z : E) : dot x (y + z) = dot x y + dot x z := by
  rw [RealForm.symm x (y + z), RealForm.add_left,
    RealForm.symm y x, RealForm.symm z x]

theorem sub_left (x y z : E) : dot (x - y) z = dot x z - dot y z := by
  have h := RealForm.add_left (x - y) y z
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem zero_right (x : E) : dot x (0 : E) = 0 := by
  simpa using smul_right 0 x x

theorem sum_right {ι : Type*} (x : E) (s : Finset ι) (f : ι → E) :
    dot x (∑ i ∈ s, f i) = ∑ i ∈ s, dot x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_right]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_right, ih]

theorem sqrt_dot {a : ℝ} (ha : 0 ≤ a) (x y : E) :
    dot (Real.sqrt a • x) (Real.sqrt a • y) = a * dot x y := by
  rw [RealForm.smul_left, smul_right, ← mul_assoc, ← pow_two, Real.sq_sqrt ha]

/-- The direct sum uses the sum of inner products, so that squared norms
    and inner products add across the two components. -/
instance pair {H : Type w} [AddCommGroup H] [Module ℝ H] [RealForm H] :
    RealForm (E × H) where
  dot x y := RealForm.dot x.1 y.1 + RealForm.dot x.2 y.2
  symm x y := congrArg₂ (· + ·) (RealForm.symm x.1 y.1) (RealForm.symm x.2 y.2)
  add_left x y z := by
    change dot (x.1 + y.1) z.1 + dot (x.2 + y.2) z.2 =
      (dot x.1 z.1 + dot x.2 z.2) + (dot y.1 z.1 + dot y.2 z.2)
    rw [RealForm.add_left, RealForm.add_left, add_add_add_comm]
  smul_left c x y := by
    change dot (c • x.1) y.1 + dot (c • x.2) y.2 =
      c * (dot x.1 y.1 + dot x.2 y.2)
    rw [RealForm.smul_left, RealForm.smul_left, mul_add]
  nonneg x := add_nonneg (RealForm.nonneg x.1) (RealForm.nonneg x.2)
  definite x h := by
    change dot x.1 x.1 + dot x.2 x.2 = 0 at h
    have h₁ := RealForm.nonneg x.1
    have h₂ := RealForm.nonneg x.2
    apply Prod.ext
    · exact RealForm.definite x.1 (by linarith only [h, h₁, h₂])
    · exact RealForm.definite x.2 (by linarith only [h, h₁, h₂])

theorem weighted_pair_dot {H : Type w} [AddCommGroup H] [Module ℝ H]
    [RealForm H] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x x' : E) (y y' : H) :
    dot (Real.sqrt a • x, Real.sqrt b • y) (Real.sqrt a • x', Real.sqrt b • y') =
      a * dot x x' + b * dot y y' := by
  exact congrArg₂ (· + ·) (sqrt_dot ha x x') (sqrt_dot hb y y')

/-- A finite orthogonal direct sum indexed by an arbitrary finite type. -/
instance finiteFamily {ι : Type} [Fintype ι] : RealForm (ι → E) where
  dot f g := ∑ i, RealForm.dot (f i) (g i)
  symm f g := Finset.sum_congr rfl (fun i _ => RealForm.symm (f i) (g i))
  add_left f g h := by
    change (∑ i, dot (f i + g i) (h i)) =
      (∑ i, dot (f i) (h i)) + ∑ i, dot (g i) (h i)
    simp only [RealForm.add_left, Finset.sum_add_distrib]
  smul_left c f g := by
    change (∑ i, dot (c • f i) (g i)) = c * ∑ i, dot (f i) (g i)
    simp only [RealForm.smul_left, Finset.mul_sum]
  nonneg f := Finset.sum_nonneg fun i _ => RealForm.nonneg (f i)
  definite f h := by
    change (∑ i, dot (f i) (f i)) = 0 at h
    funext i
    apply RealForm.definite
    have hi := Finset.single_le_sum (f := fun j => dot (f j) (f j))
      (fun j _ => RealForm.nonneg (f j)) (Finset.mem_univ i)
    exact le_antisymm (hi.trans_eq h) (RealForm.nonneg _)

theorem dot_functions {ι : Type} [Fintype ι] (f g : ι → E) :
    dot f g = ∑ i, dot (f i) (g i) := rfl

end RealForm

open RealForm (dot)

namespace Diagram

variable {k : ℕ} {E : Type v} [AddCommGroup E] [Module ℝ E]
  [RealForm E] (F : Diagram k E)

/-- The normal equations for regression on the individual report vectors. -/
def Regression (d : ℝ) : Prop :=
  ∀ i : Fin k, dot (F.target - d • F.mean) (F.obs {i} none) = 0

theorem trim_regression {d : ℝ} (h : F.Regression d) : F.trim.Regression d := by
  intro i
  change dot (F.target - d • (F.trim.mean : E)) (F.obs {i} none) = 0
  rw [F.trim_mean]
  exact h i

/-- Regression on the report average also handles a zero average vector. -/
theorem mean_normal :
    dot (F.target - (F.moments.p / F.moments.b) • F.mean) F.mean = 0 := by
  by_cases h : F.moments.b = 0
  · have hm : F.mean = 0 := RealForm.definite F.mean h
    rw [hm, RealForm.zero_right]
  · rw [RealForm.sub_left, RealForm.smul_left]
    change F.moments.p - F.moments.p / F.moments.b * F.moments.b = 0
    rw [div_mul_cancel₀ _ h, sub_self]

theorem dot_mean_of_const (hk : 0 < k) (x : E) (i : Fin k)
    (hc : ∀ j : Fin k, dot x (F.obs {j} none) = dot x (F.obs {i} none)) :
    dot x F.mean = dot x (F.obs {i} none) := by
  have hs : (∑ j : Fin k, dot x (F.obs {j} none)) =
      ∑ _j : Fin k, dot x (F.obs {i} none) :=
    Finset.sum_congr rfl (fun j _ => hc j)
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  rw [mean, RealForm.smul_right, RealForm.sum_right, hs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hk', one_mul]

section Combine

variable {H : Type w} [AddCommGroup H] [Module ℝ H] [RealForm H]
  (G : Diagram k H)

/-- Orthogonally combine two diagrams, with unrestricted nonnegative
    weights on their second moments. -/
def combine (a b : ℝ) : Diagram k (E × H) where
  target := (Real.sqrt a • F.target, Real.sqrt b • G.target)
  obs := fun A q => (Real.sqrt a • F.obs A q, Real.sqrt b • G.obs A q)

theorem combine_residual (a b : ℝ) (A : Coalition k) (q : Option (Coalition k)) :
    (F.combine G a b).residual A q =
      (Real.sqrt a • F.residual A q, Real.sqrt b • G.residual A q) := by
  cases q <;> simp only [residual, source, combine, smul_sub] <;> rfl

theorem combine_mean (a b : ℝ) :
    (F.combine G a b).mean = (Real.sqrt a • F.mean, Real.sqrt b • G.mean) := by
  apply Prod.ext
  · change (LinearMap.fst ℝ E H) (F.combine G a b).mean = Real.sqrt a • F.mean
    rw [mean, map_smul, map_sum]
    change (k : ℝ)⁻¹ • (∑ i : Fin k, Real.sqrt a • F.obs {i} none) = _
    rw [← Finset.smul_sum, smul_comm] <;> rfl
  · change (LinearMap.snd ℝ E H) (F.combine G a b).mean = Real.sqrt b • G.mean
    rw [mean, map_smul, map_sum]
    change (k : ℝ)⁻¹ • (∑ i : Fin k, Real.sqrt b • G.obs {i} none) = _
    rw [← Finset.smul_sum, smul_comm] <;> rfl

theorem combine_distance {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A B : Coalition k) :
    (F.combine G a b).distance A B = a * F.distance A B + b * G.distance A B := by
  unfold distance
  rw [F.combine_residual, RealForm.weighted_pair_dot ha hb]

theorem combine_moments {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (F.combine G a b).moments = F.moments.combine G.moments a b := by
  unfold moments
  rw [F.combine_mean]
  simp only [combine, Moments.combine, RealForm.weighted_pair_dot ha hb]

theorem combine_valid {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : F.Valid) (hG : G.Valid) : (F.combine G a b).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro q
    change (Real.sqrt a • F.obs ∅ q, Real.sqrt b • G.obs ∅ q) = ((0 : E), (0 : H))
    rw [hF.empty_obs, hG.empty_obs, smul_zero, smul_zero]
  · intro A q C s hCA
    rw [F.combine_residual]
    change dot (Real.sqrt a • F.residual A q, Real.sqrt b • G.residual A q)
      (Real.sqrt a • F.obs C s, Real.sqrt b • G.obs C s) = 0
    rw [RealForm.weighted_pair_dot ha hb, hF.orthogonal A q C s hCA,
      hG.orthogonal A q C s hCA, mul_zero, mul_zero, add_zero]
  · intro A B i
    rw [F.combine_distance G ha hb, F.combine_distance G ha hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (hF.decreasing A B i) ha)
      (mul_le_mul_of_nonneg_left (hG.decreasing A B i) hb)

end Combine

/-- Relabeling applies the same permutation to each coalition index. -/
def renameCoalition (σ : Equiv.Perm (Fin k)) (A : Coalition k) : Coalition k :=
  A.map σ.toEmbedding

theorem rename_empty (σ : Equiv.Perm (Fin k)) : renameCoalition σ ∅ = ∅ := by
  simp [renameCoalition]

theorem rename_insert (σ : Equiv.Perm (Fin k)) (i : Fin k) (A : Coalition k) :
    renameCoalition σ (insert i A) = insert (σ i) (renameCoalition σ A) := by
  unfold renameCoalition
  rw [Finset.map_insert] <;> rfl

theorem rename_singleton (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    renameCoalition σ {i} = {σ i} := by
  unfold renameCoalition
  rw [Finset.map_singleton] <;> rfl

theorem rename_univ (σ : Equiv.Perm (Fin k)) :
    renameCoalition σ Finset.univ = Finset.univ := by
  unfold renameCoalition
  apply Finset.eq_univ_of_forall
  intro i
  exact Finset.mem_map.mpr ⟨σ.symm i, Finset.mem_univ _, σ.apply_symm_apply i⟩

theorem rename_mono (σ : Equiv.Perm (Fin k)) {A B : Coalition k} (h : A ⊆ B) :
    renameCoalition σ A ⊆ renameCoalition σ B := by
  unfold renameCoalition
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact Finset.mem_map.mpr ⟨j, h hj, rfl⟩

/-- Take the orthogonal direct sum over all relabelings. The construction
    symmetrizes the Gram data before any probability law is constructed. -/
def orbit : Diagram k (Equiv.Perm (Fin k) → E) where
  target := fun _ => F.target
  obs := fun A q σ => F.obs (renameCoalition σ A) (q.map (renameCoalition σ))

theorem orbit_residual (A : Coalition k) (q : Option (Coalition k))
    (σ : Equiv.Perm (Fin k)) :
    F.orbit.residual A q σ = F.residual (renameCoalition σ A)
      (q.map (renameCoalition σ)) := by
  cases q <;> rfl

theorem orbit_singleton (i : Fin k) (σ : Equiv.Perm (Fin k)) :
    F.orbit.obs {i} none σ = F.obs {σ i} none := by
  change F.obs (renameCoalition σ {i}) none = _
  rw [rename_singleton]

theorem orbit_mean_apply (σ : Equiv.Perm (Fin k)) : F.orbit.mean σ = F.mean := by
  unfold mean
  rw [Pi.smul_apply, Finset.sum_apply]
  simp only [orbit_singleton]
  exact congrArg (fun z : E => (k : ℝ)⁻¹ • z)
    (Equiv.sum_comp σ (fun i => F.obs {i} none))

section Orbit

variable [Fintype (Equiv.Perm (Fin k))]

theorem orbit_distance (A B : Coalition k) :
    F.orbit.distance A B = ∑ σ : Equiv.Perm (Fin k),
      F.distance (renameCoalition σ A) (renameCoalition σ B) := by
  unfold distance
  rw [RealForm.dot_functions]
  simp only [orbit_residual, Option.map_some]

theorem orbit_valid (h : F.Valid) : F.orbit.Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro q
    funext σ
    change F.obs (renameCoalition σ ∅) (q.map (renameCoalition σ)) = 0
    rw [rename_empty, h.empty_obs]
  · intro A q C s hCA
    rw [RealForm.dot_functions]
    apply Finset.sum_eq_zero
    intro σ _
    rw [orbit_residual]
    exact h.orthogonal _ _ (renameCoalition σ C) (s.map (renameCoalition σ))
      (rename_mono σ hCA)
  · intro A B i
    rw [F.orbit_distance, F.orbit_distance]
    apply Finset.sum_le_sum
    intro σ _
    rw [rename_insert, rename_insert]
    exact h.decreasing _ _ _

theorem orbit_moments :
    F.orbit.moments = F.moments.scale (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
  have htop : F.orbit.obs Finset.univ none = fun _ => F.obs Finset.univ none := by
    funext σ
    change F.obs (renameCoalition σ Finset.univ) none = _
    rw [rename_univ]
  have ht : F.orbit.target = fun _ => F.target := rfl
  have hm : F.orbit.mean = fun _ => F.mean := funext F.orbit_mean_apply
  unfold moments
  rw [htop, ht, hm]
  simp only [RealForm.dot_functions, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Moments.scale]

private theorem permutation_sum_constant (f : Fin k → ℝ) (i j : Fin k) :
    (∑ σ : Equiv.Perm (Fin k), f (σ i)) =
      ∑ σ : Equiv.Perm (Fin k), f (σ j) := by
  let τ : Equiv.Perm (Fin k) := Equiv.swap j i
  let e : Equiv.Perm (Equiv.Perm (Fin k)) :=
    { toFun := fun σ => τ.trans σ
      invFun := fun σ => τ.symm.trans σ
      left_inv := fun σ => Equiv.ext fun x => congrArg σ (τ.apply_symm_apply x)
      right_inv := fun σ => Equiv.ext fun x => congrArg σ (τ.symm_apply_apply x) }
  have h := Equiv.sum_comp e (fun σ => f (σ j))
  change (∑ σ : Equiv.Perm (Fin k), f (σ (τ j))) = _ at h
  rw [show τ j = i from Equiv.swap_apply_left j i] at h
  exact h

/-- On the symmetrized diagram the regression on the average satisfies
    all individual normal equations, even for singular report covariance. -/
theorem orbit_regression (hk : 0 < k) :
    F.orbit.Regression (F.orbit.moments.p / F.orbit.moments.b) := by
  let d := F.orbit.moments.p / F.orbit.moments.b
  let x := F.orbit.target - d • F.orbit.mean
  have hc : ∀ σ, x σ = F.target - d • F.mean := by
    intro σ
    change F.target - d • F.orbit.mean σ = _
    rw [orbit_mean_apply]
  intro i
  change dot x (F.orbit.obs {i} none) = 0
  have hx : dot x F.orbit.mean = 0 := F.orbit.mean_normal
  rw [← hx]
  symm
  apply F.orbit.dot_mean_of_const hk x i
  intro j
  simp only [RealForm.dot_functions, hc, orbit_singleton]
  exact permutation_sum_constant
    (fun l => dot (F.target - d • F.mean) (F.obs {l} none)) j i

end Orbit
end Diagram

/-- It suffices to test the linear surplus on finite-dimensional valid
    diagrams whose individual report normal equations hold. This reduction
    retains all original laws and all nonnegative weights in the minimax test. -/
theorem linear_of_diagram_tests {k : ℕ} (hk : 0 < k) {r : ℝ}
    (htest : ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [RealForm E]
      [FiniteDimensional ℝ E] (F : Diagram k E) (d : ℝ),
      F.Valid → F.Regression d → 0 ≤ F.moments.surplus r d) :
    r ∈ linearRates.{u} k := by
  apply linear_of_pair_tests
  intro W Z hW hZ a b ha hb
  classical
  letI : Fintype (Equiv.Perm (Fin k)) := Fintype.ofInjective
    (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k))
    (by intro σ τ h; exact Equiv.ext (congrFun h))
  let G := W.diagram.combine Z.diagram a b
  have hG : G.Valid := W.diagram.combine_valid Z.diagram ha hb
    (W.diagram_valid hW) (Z.diagram_valid hZ)
  let d := G.orbit.moments.p / G.orbit.moments.b
  refine ⟨d, ?_⟩
  have hs := htest G.orbit.space G.orbit.trim d
    (G.orbit.trim_valid (G.orbit_valid hG))
    (G.orbit.trim_regression (G.orbit_regression hk))
  rw [G.orbit.trim_moments, G.orbit_moments, Moments.surplus_scale] at hs
  have hc : 0 < (Fintype.card (Equiv.Perm (Fin k)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩)
  have hs' := (mul_nonneg_iff_of_pos_left hc).mp hs
  have hm : G.moments = W.moments.combine Z.moments a b := by
    unfold G
    rw [W.diagram.combine_moments Z.diagram ha hb,
      W.diagram_moments hk, Z.diagram_moments hk]
  rw [hm, Moments.surplus_combine] at hs'
  exact hs'

/-- The outstanding realization step is isolated here. A positive common
    covariance scale is sufficient. The resulting conclusion compares the
    entire sets of achievable real guarantees, including their endpoints. -/
theorem rates_eq_of_realization {k : ℕ} (hk : 0 < k)
    (hrealize : ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [RealForm E]
      [FiniteDimensional ℝ E] (F : Diagram k E) (d : ℝ),
      F.Valid → F.Regression d → ∃ (W : Law.{u} k) (c : ℝ),
        0 < c ∧ W.Admissible ∧ W.moments = F.moments.scale c ∧
        IsConditionalMean W.P W.reportInfo W.target (W.predict (linearRule k d))) :
    allRates.{u} k = linearRates.{u} k := by
  refine Set.Subset.antisymm ?_ (linear_subset k)
  rintro r ⟨g, hg, hr⟩
  apply linear_of_diagram_tests hk
  intro E hA hM hR hD F d hF hd
  obtain ⟨W, c, hc, hW, hm, hx⟩ := hrealize E F d hF hd
  have ht := (W.linear_achieves r d).mp
    (W.linear_achieves_of_conditional hx hg (hr W hW))
  rw [hm, Moments.surplus_scale] at ht
  exact (mul_nonneg_iff_of_pos_left hc).mp ht

end FE251



namespace FE251

open MeasureTheory
open RealForm (dot)
open scoped ENNReal

universe u v w

/-- A measure-preserving change of variables that negates an integrable
    function makes its expectation vanish. -/
theorem integral_zero_of_flip {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f P) {τ : Ω → Ω}
    (ht : MeasurePreserving τ P P) (hneg : ∀ ω, f (τ ω) = -f ω) :
    (∫ ω, f ω ∂P) = 0 := by
  have hm : AEStronglyMeasurable f (P.map τ) := by
    rw [ht.map_eq]
    exact hf.aestronglyMeasurable
  have he := integral_map ht.measurable.aemeasurable hm
  rw [ht.map_eq] at he
  simp only [hneg, integral_neg] at he
  linarith only [he]

/-- The joint information from a list of signals. -/
@[instance_reducible] def pooled {k : ℕ} {Ω : Type u} {U : Type w}
    [mU : MeasurableSpace U] (s : Fin k → Ω → U) (A : Coalition k) :
    MeasurableSpace Ω :=
  ⨆ i ∈ A, MeasurableSpace.comap (s i) mU

theorem pooled_measurable {k : ℕ} {Ω : Type u} {U : Type w}
    [MeasurableSpace U] (s : Fin k → Ω → U) {A : Coalition k}
    {i : Fin k} (hi : i ∈ A) : Measurable[pooled s A] (s i) := by
  unfold pooled
  exact measurable_iff_comap_le.mpr (le_iSup₂_of_le i hi le_rfl)

/-- A transformation preserving every signal in a coalition preserves
    every real estimate measurable in the pooled information. -/
theorem pooled_fiber {k : ℕ} {Ω : Type u} {U : Type w} [MeasurableSpace U]
    (s : Fin k → Ω → U) (A : Coalition k) {Z : Ω → ℝ}
    (hZ : Measurable[pooled s A] Z) {ω η : Ω}
    (h : ∀ i ∈ A, s i ω = s i η) : Z ω = Z η := by
  let f : Ω → (↥A → U) := fun x i => s i.1 x
  have hf : Measurable[MeasurableSpace.comap f inferInstance] f :=
    measurable_iff_comap_le.mpr le_rfl
  have hj : pooled s A ≤ MeasurableSpace.comap f inferInstance := by
    unfold pooled
    refine iSup₂_le fun i hi => ?_
    have hm : Measurable[MeasurableSpace.comap f inferInstance]
        (fun x => f x ⟨i, hi⟩) :=
      (measurable_pi_apply (⟨i, hi⟩ : ↥A)).comp hf
    exact measurable_iff_comap_le.mp hm
  exact observable_eq_of_fiber (f := f) (hZ.mono hj le_rfl)
    (funext fun i => h i.1 i.2)

/-- A linear family of random variables with isotropic second moments.
    Reflection in any direction negates that coordinate and fixes all
    perpendicular coordinates simultaneously. -/
structure SymmetricSample (E : Type v) [AddCommGroup E] [Module ℝ E]
    [RealForm E] {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) where
  X : E →ₗ[ℝ] (Ω → ℝ)
  measurable : ∀ x, Measurable (X x)
  sq : ∀ x, MemLp (X x) 2 P
  c : ℝ
  c_pos : 0 < c
  product : ∀ x y, (∫ ω, X x ω * X y ω ∂P) = c * dot x y
  flip : ∀ x, ∃ τ : Ω → Ω, MeasurePreserving τ P P ∧
    (∀ ω, X x (τ ω) = -X x ω) ∧
    ∀ y, dot x y = 0 → ∀ ω, X y (τ ω) = X y ω

namespace SymmetricSample

variable {E : Type v} [AddCommGroup E] [Module ℝ E] [RealForm E]
  {Ω : Type u} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {P : Measure Ω} (R : SymmetricSample E P)

theorem centered [IsProbabilityMeasure P] (x : E) :
    (∫ ω, R.X x ω ∂P) = 0 := by
  obtain ⟨τ, ht, hn, _⟩ := R.flip x
  exact integral_zero_of_flip ((R.sq x).integrable (by norm_num)) ht hn

theorem square (x : E) : (∫ ω, R.X x ω ^ 2 ∂P) = R.c * dot x x := by
  simpa only [pow_two] using R.product x x

/-- A reflection of the residual that leaves the conditioning information
    fixed proves the projection identity against all observable L² tests. -/
theorem conditional (y x : E)
    (hx : Measurable[m] (R.X x))
    (hflip : ∃ τ : Ω → Ω, MeasurePreserving τ P P ∧
      (∀ ω, R.X (y - x) (τ ω) = -R.X (y - x) ω) ∧
      ∀ Z : Ω → ℝ, Measurable[m] Z → ∀ ω, Z (τ ω) = Z ω) :
    IsConditionalMean P m (R.X y) (R.X x) := by
  refine ⟨R.sq x, hx, ?_⟩
  intro Z hZ hZ₂
  obtain ⟨τ, ht, hn, hfix⟩ := hflip
  simp only [map_sub, Pi.sub_apply] at hn
  have hi : Integrable (fun ω => (R.X y ω - R.X x ω) * Z ω) P :=
    ((R.sq y).sub (R.sq x)).integrable_mul hZ₂
  apply integral_zero_of_flip hi ht
  intro ω
  rw [hn, hfix Z hZ, neg_mul]

end SymmetricSample

/-- The public and private parts of the signals must permit recovery of
    the assigned coordinates. For each coalition a reflection orthogonal
    to all its assigned coordinates must preserve its individual signals. -/
structure Sharing {k : ℕ} {E : Type v} [AddCommGroup E] [Module ℝ E]
    [RealForm E] {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Type w} [MeasurableSpace U] (R : SymmetricSample E P)
    (F : Diagram k E) (s : Fin k → Ω → U) : Prop where
  measurable : ∀ i, Measurable (s i)
  recover : ∀ A q, Measurable[pooled s A] (R.X (F.obs A q))
  preserve : ∀ (A : Coalition k) (x : E),
    (∀ C q, C ⊆ A → dot x (F.obs C q) = 0) →
    ∃ τ : Ω → Ω, MeasurePreserving τ P P ∧
      (∀ ω, R.X x (τ ω) = -R.X x ω) ∧
      ∀ i ∈ A, ∀ ω, s i (τ ω) = s i ω

namespace Sharing

variable {k : ℕ} {E : Type v} [AddCommGroup E] [Module ℝ E] [RealForm E]
  {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {U : Type w} [mU : MeasurableSpace U] {R : SymmetricSample E P}
  {F : Diagram k E} {s : Fin k → Ω → U}

theorem conditional (hs : Sharing R F s) (hF : F.Valid)
    (A : Coalition k) (q : Option (Coalition k)) :
    IsConditionalMean P (pooled s A) (R.X (F.source q)) (R.X (F.obs A q)) := by
  apply R.conditional _ _ (hs.recover A q)
  obtain ⟨τ, ht, hn, hfix⟩ := hs.preserve A (F.residual A q)
    (fun C t hCA => hF.orthogonal A q C t hCA)
  refine ⟨τ, ht, hn, ?_⟩
  intro Z hZ ω
  exact pooled_fiber s A hZ (fun i hi => hfix i hi ω)

variable [IsProbabilityMeasure P]

/-- Construct a law using the very same individual signals for every
    conditioning operation, including the second projections. -/
def law (hs : Sharing R F s) (hF : F.Valid) : Law.{u} k where
  Ω := Ω
  ambient := mΩ
  P := P
  prob := inferInstance
  target := R.X F.target
  target_sq := R.sq F.target
  signal := fun i => MeasurableSpace.comap (s i) mU
  signal_le := fun i => measurable_iff_comap_le.mp (hs.measurable i)
  fore := fun A => R.X (F.obs A none)
  fore_mean := fun A => hs.conditional hF A none
  project := fun A B => R.X (F.obs A (some B))
  project_mean := fun A B => hs.conditional hF A (some B)

variable (hs : Sharing R F s) (hF : F.Valid)

theorem law_prior : (hs.law hF).prior = 0 := R.centered F.target

theorem law_center : (hs.law hF).center = R.X F.mean := by
  change (fun ω : Ω => (∑ i : Fin k, R.X (F.obs {i} none) ω) / (k : ℝ) -
    (hs.law hF).prior) = R.X F.mean
  funext ω
  rw [hs.law_prior hF, sub_zero, Diagram.mean, map_smul, map_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_inv_mul]

theorem law_distance (A B : Coalition k) :
    (hs.law hF).D A B = R.c * F.distance A B := by
  change (∫ ω, (R.X (F.obs B none) ω - R.X (F.obs A (some B)) ω) ^ 2 ∂P) =
    R.c * dot (F.obs B none - F.obs A (some B)) (F.obs B none - F.obs A (some B))
  rw [← R.square]
  simp only [map_sub, Pi.sub_apply]

theorem law_admissible : (hs.law hF).Admissible := by
  intro A B i
  rw [hs.law_distance hF, hs.law_distance hF]
  exact mul_le_mul_of_nonneg_left (hF.decreasing A B i) R.c_pos.le

theorem law_moments : (hs.law hF).moments = F.moments.scale R.c := by
  have hV : (hs.law hF).value ((hs.law hF).fore Finset.univ) = R.c * F.moments.V := by
    rw [(hs.law hF).fore_value, hs.law_prior hF]
    simp only [sub_zero]
    exact R.square (F.obs Finset.univ none)
  unfold Law.moments
  rw [hV, hs.law_center hF, hs.law_prior hF]
  simp only [sub_zero]
  exact congrArg₂ (fun p b => Moments.mk (R.c * F.moments.V) p b)
    (R.product F.target F.mean) (R.square F.mean)

/-- For the reports alone the base reflection fixes every coordinate by
    the individual normal equations. No knowledge of the signals is used
    by the competing estimate. -/
theorem law_regression {d : ℝ} (hd : F.Regression d) :
    IsConditionalMean (hs.law hF).P (hs.law hF).reportInfo (hs.law hF).target
      ((hs.law hF).predict (linearRule k d)) := by
  let W := hs.law hF
  have hp : W.predict (linearRule k d) = R.X (d • F.mean) := by
    change (fun ω : Ω => W.prior + d * W.center ω) = R.X (d • F.mean)
    funext ω
    rw [show W.prior = 0 from hs.law_prior hF,
      show W.center = R.X F.mean from hs.law_center hF, zero_add,
      map_smul, Pi.smul_apply, smul_eq_mul]
  change IsConditionalMean P W.reportInfo (R.X F.target) (W.predict (linearRule k d))
  rw [hp]
  refine R.conditional (m := W.reportInfo) F.target (d • F.mean) ?_ ?_
  · have hm := W.predict_measurable (linearRule_measurable k d)
    rw [hp] at hm
    exact hm
  · obtain ⟨τ, ht, hn, hfix⟩ := R.flip (F.target - d • F.mean)
    refine ⟨τ, ht, hn, ?_⟩
    intro Z hZ ω
    exact observable_eq_of_fiber
      (f := fun a : Ω => (W.prior, fun i : Fin k => R.X (F.obs {i} none) a))
      (Z := Z) (ω := τ ω) (η := ω) hZ
      (Prod.ext rfl (funext fun i => hfix (F.obs {i} none) (hd i) ω))

include hs hF in
theorem realizes {d : ℝ} (hd : F.Regression d) :
    ∃ (W : Law.{u} k) (c : ℝ), 0 < c ∧ W.Admissible ∧
      W.moments = F.moments.scale c ∧
      IsConditionalMean W.P W.reportInfo W.target (W.predict (linearRule k d)) := by
  exact ⟨hs.law hF, R.c, R.c_pos, hs.law_admissible hF,
    hs.law_moments hF, hs.law_regression hF hd⟩

end Sharing

/-- A probability-preserving transformation of the base can be accompanied
    by a different probability-preserving transformation of the noise at
    each base point. This permits shifts depending on the entire base state. -/
theorem skew_preserving {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [SFinite P] {B : Type w} [MeasurableSpace B] {Q : Measure B}
    [SFinite Q] {τ : Ω → Ω} (ht : MeasurePreserving τ P P)
    (f : Ω → B → B) (hf : Measurable (fun a : Ω × B => f a.1 a.2))
    (hq : ∀ x, MeasurePreserving (f x) Q Q) :
    MeasurePreserving (fun a : Ω × B => (τ a.1, f a.1 a.2))
      (P.prod Q) (P.prod Q) := by
  let T : Ω × B → Ω × B := fun a => (τ a.1, f a.1 a.2)
  have hT : Measurable T := (ht.measurable.comp measurable_fst).prodMk hf
  refine ⟨hT, ?_⟩
  change (P.prod Q).map T = P.prod Q
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hT hs, Measure.prod_apply (hT hs), Measure.prod_apply hs]
  let g : Ω → ℝ≥0∞ := fun x => Q (Prod.mk x ⁻¹' s)
  have hg : Measurable g := measurable_measure_prodMk_left hs
  have he : (∫⁻ x, g (τ x) ∂P) = ∫⁻ x, g x ∂P := by
    rw [← lintegral_map hg ht.measurable, ht.map_eq]
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro x
  have hm : Measurable (Prod.mk (τ x) : B → Ω × B) :=
    measurable_const.prodMk measurable_id
  have hp : Q.map (f x) (Prod.mk (τ x) ⁻¹' s) =
      Q (f x ⁻¹' (Prod.mk (τ x) ⁻¹' s)) :=
    Measure.map_apply (hq x).measurable (hm hs)
  rw [(hq x).map_eq] at hp
  exact hp.symm

namespace SymmetricSample

variable {E : Type v} [AddCommGroup E] [Module ℝ E] [RealForm E]
  {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (R : SymmetricSample E P) {B : Type w} [MeasurableSpace B]

/-- Adjoining independent noise preserves the covariance scale and the
    unmasked coordinate reflections. -/
def withNoise (Q : Measure B) [IsProbabilityMeasure Q] :
    SymmetricSample E (P.prod Q) where
  X :=
    { toFun := fun x a => R.X x a.1
      map_add' := by
        intro x y
        funext a
        change R.X (x + y) a.1 = R.X x a.1 + R.X y a.1
        rw [map_add, Pi.add_apply]
      map_smul' := by
        intro c x
        funext a
        change R.X (c • x) a.1 = c • R.X x a.1
        rw [map_smul, Pi.smul_apply] }
  measurable := fun x => (R.measurable x).comp measurable_fst
  sq := by
    intro x
    have hf : MeasurePreserving (Prod.fst : Ω × B → Ω) (P.prod Q) P :=
      measurePreserving_fst
    exact (R.sq x).comp_measurePreserving hf
  c := R.c
  c_pos := R.c_pos
  product := by
    intro x y
    have hf : MeasurePreserving (Prod.fst : Ω × B → Ω) (P.prod Q) P :=
      measurePreserving_fst
    have hm : AEStronglyMeasurable (fun ω => R.X x ω * R.X y ω)
        ((P.prod Q).map Prod.fst) := by
      rw [hf.map_eq]
      exact ((R.sq x).integrable_mul (R.sq y)).aestronglyMeasurable
    have he := integral_map hf.measurable.aemeasurable hm
    rw [hf.map_eq] at he
    exact he.symm.trans (R.product x y)
  flip := by
    intro x
    obtain ⟨τ, ht, hn, hfix⟩ := R.flip x
    refine ⟨fun a => (τ a.1, a.2), ?_, fun a => hn a.1,
      fun y hy a => hfix y hy a.1⟩
    exact skew_preserving ht (fun _ => id) measurable_snd
      (fun _ => ⟨measurable_id, Measure.map_id⟩)

end SymmetricSample

namespace SharedSignal

/-- There is one label for each assigned projection, including forecasts. -/
abbrev Index (k : ℕ) := Coalition k × Option (Coalition k)
abbrev Noise (k : ℕ) (G : Type) := Index k → Fin k → G

variable {k : ℕ} {G : Type} [AddCommGroup G]

/-- Each expert receives the entire list of masked entries and its own
    column of masks. Only members of a label contribute to its mask sum. -/
def send (s : Index k → G) (z : Noise k G) (i : Fin k) :
    (Index k → G) × (Index k → G) :=
  ⟨fun p => s p + ∑ j ∈ p.1, z p j, fun p => z p i⟩

theorem decode (s : Index k → G) (z : Noise k G) (p : Index k) (i : Fin k) :
    (send s z i).1 p - (∑ j ∈ p.1, (send s z j).2 p) = s p := by
  simp [send]

private theorem missing (C A : Coalition k) (h : ¬ C ⊆ A) :
    ∃ i, i ∈ C ∧ i ∉ A := by
  by_contra hn
  apply h
  intro i hi
  by_contra ha
  exact hn ⟨i, hi, ha⟩

/-- For an incomplete label put its entire correction on a single member
    outside the coalition. Complete labels require no correction. -/
def shift (A : Coalition k) (δ : Index k → G) : Noise k G :=
  fun p j => if h : p.1 ⊆ A then 0 else
    if j = Classical.choose (missing p.1 A h) then δ p else 0

theorem shift_private (A : Coalition k) (δ : Index k → G) (p : Index k)
    {i : Fin k} (hi : i ∈ A) : shift A δ p i = 0 := by
  unfold shift
  split
  · rfl
  · rename_i h
    apply if_neg
    intro he
    exact (Classical.choose_spec (missing p.1 A h)).2 (he ▸ hi)

theorem shift_total (A : Coalition k) (δ : Index k → G) (p : Index k)
    (hδ : p.1 ⊆ A → δ p = 0) :
    (∑ i ∈ p.1, shift A δ p i) = δ p := by
  by_cases h : p.1 ⊆ A
  · simp [shift, h, hδ h]
  · let j := Classical.choose (missing p.1 A h)
    have hj : j ∈ p.1 := (Classical.choose_spec (missing p.1 A h)).1
    simp only [shift, dif_neg h]
    change (∑ i ∈ p.1, if i = j then δ p else 0) = δ p
    simp [hj]

/-- Simultaneous preservation of the public list and every private mask
    held by the coalition, even with repeated or overlapping labels. -/
theorem send_fixed (A : Coalition k) (s t : Index k → G) (z : Noise k G)
    (hst : ∀ p, p.1 ⊆ A → s p = t p) {i : Fin k} (hi : i ∈ A) :
    send t (z + shift A (s - t)) i = send s z i := by
  apply Prod.ext
  · funext p
    change t p + (∑ j ∈ p.1, (z p j + shift A (s - t) p j)) =
      s p + ∑ j ∈ p.1, z p j
    have hd : p.1 ⊆ A → (s - t) p = 0 := fun h => sub_eq_zero.mpr (hst p h)
    rw [Finset.sum_add_distrib, shift_total A (s - t) p hd, Pi.sub_apply,
      add_comm (∑ j ∈ p.1, z p j) (s p - t p), ← add_assoc,
      add_comm (t p) (s p - t p), sub_add_cancel]
  · funext p
    change z p i + shift A (s - t) p i = z p i
    rw [shift_private A (s - t) p hi, add_zero]

variable [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableSub₂ G]

private theorem measurable_total {I : Type*} {Ω : Type u} [m : MeasurableSpace Ω]
    (a : Finset I) (f : I → Ω → G) (hf : ∀ i ∈ a, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ a, f i x) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i a hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

theorem measurable_send {Ω : Type u} [MeasurableSpace Ω]
    {s : Ω → Index k → G} {z : Ω → Noise k G}
    (hs : Measurable s) (hz : Measurable z) (i : Fin k) :
    Measurable (fun ω => send (s ω) (z ω) i) := by
  unfold send
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro p
    refine ((measurable_pi_apply p).comp hs).add ?_
    exact measurable_total p.1 (fun j ω => z ω p j)
      (fun j _ => (measurable_pi_apply j).comp ((measurable_pi_apply p).comp hz))
  · apply measurable_pi_lambda
    intro p
    exact (measurable_pi_apply i).comp ((measurable_pi_apply p).comp hz)

theorem measurable_shift {Ω : Type u} [MeasurableSpace Ω]
    (A : Coalition k) {s t : Ω → Index k → G}
    (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun ω => shift A (s ω - t ω)) := by
  apply measurable_pi_lambda
  intro p
  apply measurable_pi_lambda
  intro j
  by_cases h : p.1 ⊆ A
  · simp only [shift, dif_pos h]
    exact measurable_const
  · simp only [shift, dif_neg h]
    by_cases hj : j = Classical.choose (missing p.1 A h)
    · simp only [if_pos hj, Pi.sub_apply]
      exact ((measurable_pi_apply p).comp hs).sub ((measurable_pi_apply p).comp ht)
    · simp only [if_neg hj]
      exact measurable_const

/-- A complete nonempty coalition can measurably recover its own entry. -/
theorem recover {Ω : Type u} (s : Ω → Index k → G) (z : Ω → Noise k G)
    (p : Index k) (hp : p.1.Nonempty) :
    Measurable[pooled (fun i ω => send (s ω) (z ω) i) p.1] (fun ω => s ω p) := by
  let f : Fin k → Ω → (Index k → G) × (Index k → G) :=
    fun i ω => send (s ω) (z ω) i
  obtain ⟨i, hi⟩ := hp
  have hm : Measurable[pooled f p.1] (fun ω => (f i ω).1 p) :=
    (measurable_pi_apply p).comp (measurable_fst.comp (pooled_measurable f hi))
  have hn : Measurable[pooled f p.1] (fun ω => ∑ j ∈ p.1, (f j ω).2 p) := by
    apply measurable_total (m := pooled f p.1) p.1 (fun j ω => (f j ω).2 p)
    intro j hj
    exact (measurable_pi_apply p).comp (measurable_snd.comp (pooled_measurable f hj))
  have he : (fun ω => (f i ω).1 p - ∑ j ∈ p.1, (f j ω).2 p) =
      (fun ω => s ω p) := funext fun ω => decode (s ω) (z ω) p i
  rw [← he]
  exact hm.sub hn

/-- A measurable scalar encoding in a group with translation-invariant
    probability suffices to implement every valid diagram. The product
    law uses a single common noise array for all coalitions. -/
theorem sharing_exists {E : Type v} [AddCommGroup E] [Module ℝ E] [RealForm E]
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : SymmetricSample E P) (F : Diagram k E) (hF : F.Valid)
    (enc : ℝ → G) (dec : G → ℝ) (he : Measurable enc) (hd : Measurable dec)
    (hl : Function.LeftInverse dec enc) (Q : Measure (Noise k G))
    [IsProbabilityMeasure Q]
    (hQ : ∀ b : Noise k G, MeasurePreserving (fun z => z + b) Q Q) :
    ∃ s : Fin k → Ω × Noise k G → (Index k → G) × (Index k → G),
      Sharing (R.withNoise Q) F s := by
  let g : Ω → Index k → G := fun ω p => enc (R.X (F.obs p.1 p.2) ω)
  have hg : Measurable g := by
    apply measurable_pi_lambda
    intro p
    exact he.comp (R.measurable (F.obs p.1 p.2))
  let s : Fin k → Ω × Noise k G → (Index k → G) × (Index k → G) :=
    fun i a => send (g a.1) a.2 i
  refine ⟨s, ⟨?_, ?_, ?_⟩⟩
  · intro i
    exact measurable_send (hg.comp measurable_fst) measurable_snd i
  · intro A q
    by_cases ha : A = ∅
    · subst A
      rw [hF.empty_obs, map_zero]
      exact measurable_const
    · have hp : (A, q).1.Nonempty := Finset.nonempty_iff_ne_empty.mpr ha
      have hr := recover (fun a : Ω × Noise k G => g a.1)
        (fun a => a.2) (A, q) hp
      have hm := hd.comp hr
      have heq : (dec ∘ (fun a : Ω × Noise k G => g a.1 (A, q))) =
          (R.withNoise Q).X (F.obs A q) := by
        funext a
        exact hl (R.X (F.obs A q) a.1)
      rw [heq] at hm
      exact hm
  · intro A x hx
    obtain ⟨τ, ht, hn, hfix⟩ := R.flip x
    let b : Ω → Noise k G := fun ω => shift A (g ω - g (τ ω))
    have hb : Measurable b := measurable_shift A hg (hg.comp ht.measurable)
    have hφ : Measurable (fun a : Ω × Noise k G => a.2 + b a.1) := by
      apply measurable_pi_lambda
      intro p
      apply measurable_pi_lambda
      intro i
      exact ((measurable_pi_apply i).comp
        ((measurable_pi_apply p).comp measurable_snd)).add
        ((measurable_pi_apply i).comp
          ((measurable_pi_apply p).comp (hb.comp measurable_fst)))
    refine ⟨fun a => (τ a.1, a.2 + b a.1),
      skew_preserving ht (fun ω z => z + b ω) hφ (fun ω => hQ (b ω)),
      fun a => hn a.1, ?_⟩
    intro i hi a
    refine send_fixed A (g a.1) (g (τ a.1)) a.2 ?_ hi
    intro p hsub
    exact congrArg enc (hfix (F.obs p.1 p.2) (hx p.1 p.2 hsub) a.1).symm

end SharedSignal
end FE251




namespace FE251

open MeasureTheory
open scoped ENNReal

universe u v w

namespace SharedSignal

/-- Two rational cuts encode the positive and negative parts separately. -/
abbrev Code (B : Type) := (ℚ → B) × (ℚ → B)

section Cuts

variable {B : Type} [Zero B] [DecidableEq B] (t : B)

def cut (x : ℝ) (q : ℚ) : B := if (q : ℝ) < x then t else 0

def cutSize (z : ℚ → B) : ℝ≥0∞ :=
  ⨆ q : ℚ, if z q = t then ENNReal.ofReal (q : ℝ) else 0

def cutEncode (x : ℝ) : Code B := (cut t x, cut t (-x))

def cutDecode (z : Code B) : ℝ :=
  (cutSize t z.1).toReal - (cutSize t z.2).toReal

/-- Density of the rationals is sufficient for exact recovery, including
    at zero. No boundedness assumption on the original coordinate is used. -/
theorem cutSize_cut (ht : t ≠ 0) (x : ℝ) :
    (cutSize t (cut t x)).toReal = max x 0 := by
  have hu : cutSize t (cut t x) ≤ ENNReal.ofReal (max x 0) := by
    unfold cutSize
    apply iSup_le
    intro q
    by_cases h : (q : ℝ) < x
    · rw [cut, if_pos h, if_pos (rfl : t = t)]
      exact ENNReal.ofReal_le_ofReal (h.le.trans (le_max_left _ _))
    · rw [cut, if_neg h, if_neg (Ne.symm ht)]
      exact bot_le
  have hn : cutSize t (cut t x) ≠ ∞ :=
    ne_of_lt (hu.trans_lt ENNReal.ofReal_lt_top)
  apply le_antisymm
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
    rwa [ENNReal.toReal_ofReal (le_max_right x 0)] at h
  · refine max_le ?_ ENNReal.toReal_nonneg
    by_contra h
    obtain ⟨q, hq, hqx⟩ := exists_rat_btwn (lt_of_not_ge h)
    have hl : ENNReal.ofReal (q : ℝ) ≤ cutSize t (cut t x) := by
      unfold cutSize
      refine le_iSup_of_le q ?_
      rw [cut, if_pos hqx, if_pos (rfl : t = t)]
    have he := ENNReal.toReal_mono hn hl
    rw [ENNReal.toReal_ofReal (ENNReal.toReal_nonneg.trans hq.le)] at he
    exact hq.not_ge he

theorem cutDecode_encode (ht : t ≠ 0) :
    Function.LeftInverse (cutDecode t) (cutEncode t) := by
  intro x
  change (cutSize t (cut t x)).toReal - (cutSize t (cut t (-x))).toReal = x
  rw [cutSize_cut t ht, cutSize_cut t ht]
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

variable [MeasurableSpace B] [MeasurableSingletonClass B]

theorem cut_measurable : Measurable (cut t) := by
  apply Measurable.of_eval
  intro q
  have hq : MeasurableSet {x : ℝ | (q : ℝ) < x} := measurableSet_Ioi
  exact Measurable.ite hq measurable_const measurable_const

theorem cutSize_measurable : Measurable (cutSize t) := by
  unfold cutSize
  apply Measurable.iSup
  intro q
  have hq : MeasurableSet {z : ℚ → B | z q = t} := by
    have he : Measurable (fun z : ℚ → B => z q) := measurable_pi_apply q
    change MeasurableSet ((fun z : ℚ → B => z q) ⁻¹' ({t} : Set B))
    exact he (measurableSet_singleton t)
  exact Measurable.ite hq measurable_const measurable_const

theorem cutEncode_measurable : Measurable (cutEncode t) := by
  exact (cut_measurable t).prodMk ((cut_measurable t).comp measurable_id.neg)

theorem cutDecode_measurable : Measurable (cutDecode t) := by
  exact ((cutSize_measurable t).comp measurable_fst).ennreal_toReal.sub
    ((cutSize_measurable t).comp measurable_snd).ennreal_toReal

end Cuts

/-- Normalized Haar measure on a compact additive group provides a single
    probability law invariant under every possible mask correction. -/
theorem mask_probability (H : Type) [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [T2Space H] [CompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] :
    ∃ Q : Measure H, IsProbabilityMeasure Q ∧
      ∀ b : H, MeasurePreserving (fun z => z + b) Q Q := by
  let K : TopologicalSpace.PositiveCompacts H :=
    ⟨⟨Set.univ, isCompact_univ⟩, by
      change (interior (Set.univ : Set H)).Nonempty
      rw [interior_univ]
      exact Set.univ_nonempty⟩
  let Q : Measure H := Measure.addHaarMeasure K
  have hQ : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    change Measure.addHaarMeasure K (K : Set H) = 1
    exact Measure.addHaarMeasure_self
  refine ⟨Q, hQ, ?_⟩
  intro b
  have he : (fun z : H => z + b) = fun z => b + z := funext fun z => add_comm z b
  rw [he]
  exact measurePreserving_add_left Q b

/-- Transport Haar probability to a measurable group by a surjective
    measurable homomorphism. This also works for the identity map when
    the target is equipped with the coordinate product σ-algebra. -/
theorem mask_probability_image (H : Type) [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [T2Space H] [CompactSpace H]
    [SecondCountableTopology H] {G : Type} [AddCommGroup G] [MeasurableSpace G]
    (f : H → G) (hf : Measurable[borel H] f) (hs : Function.Surjective f)
    (ha : ∀ x y, f (x + y) = f x + f y)
    (ht : ∀ b : G, Measurable (fun z : G => z + b)) :
    ∃ Q : Measure G, IsProbabilityMeasure Q ∧
      ∀ b : G, MeasurePreserving (fun z => z + b) Q Q := by
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  obtain ⟨P, hP, hinv⟩ := mask_probability H
  letI : IsProbabilityMeasure P := hP
  refine ⟨P.map f, ⟨?_⟩, ?_⟩
  · rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · intro b
    obtain ⟨a, rfl⟩ := hs b
    have he : (fun z : G => z + f a) ∘ f = f ∘ (fun z : H => z + a) :=
      funext fun z => (ha z a).symm
    refine ⟨ht (f a), ?_⟩
    rw [Measure.map_map (ht (f a)) hf, he,
      ← Measure.map_map hf (hinv a).measurable, (hinv a).map_eq]

/-- Each coordinate of a continuous array is Borel measurable. This
    proves measurability into the product structure directly. -/
private theorem measurable_noise_of_continuous {k : ℕ} {Ω B : Type}
    [TopologicalSpace Ω] [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    (f : Ω → Noise k (Code B)) (hf : Continuous f) : Measurable[borel Ω] f := by
  letI : MeasurableSpace Ω := borel Ω
  letI : BorelSpace Ω := ⟨rfl⟩
  apply Measurable.of_eval
  intro p
  apply Measurable.of_eval
  intro i
  have hi : Continuous (fun x : Ω => f x p i) :=
    (continuous_apply i).comp ((continuous_apply p).comp hf)
  change Measurable (fun x : Ω => ((f x p i).1, (f x p i).2))
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro q
    exact ((continuous_apply q).comp hi.fst).measurable
  · apply Measurable.of_eval
    intro q
    exact ((continuous_apply q).comp hi.snd).measurable

private theorem measurable_code_op {B : Type} [Finite B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (op : B → B → B) :
    Measurable (fun z : Code B × Code B =>
      ((fun q : ℚ => op (z.1.1 q) (z.2.1 q)),
       (fun q : ℚ => op (z.1.2 q) (z.2.2 q)))) := by
  have hop : Measurable (fun z : B × B => op z.1 z.2) := measurable_of_countable _
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro q
    have h₁ : Measurable (fun z : Code B × Code B => z.1.1 q) :=
      (measurable_pi_apply q).comp (measurable_fst.comp measurable_fst)
    have h₂ : Measurable (fun z : Code B × Code B => z.2.1 q) :=
      (measurable_pi_apply q).comp (measurable_fst.comp measurable_snd)
    exact hop.comp (h₁.prodMk h₂)
  · apply Measurable.of_eval
    intro q
    have h₁ : Measurable (fun z : Code B × Code B => z.1.2 q) :=
      (measurable_pi_apply q).comp (measurable_snd.comp measurable_fst)
    have h₂ : Measurable (fun z : Code B × Code B => z.2.2 q) :=
      (measurable_pi_apply q).comp (measurable_snd.comp measurable_snd)
    exact hop.comp (h₁.prodMk h₂)

private theorem measurable_noise_translate {k : ℕ} {G : Type} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] (b : Noise k G) :
    Measurable (fun z : Noise k G => z + b) := by
  apply Measurable.of_eval
  intro p
  apply Measurable.of_eval
  intro i
  have hm : Measurable (fun z : Noise k G => z p i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply p)
  change Measurable (fun z : Noise k G => z p i + b p i)
  exact hm.add measurable_const

/-- The countable collection of binary coordinates is a compact group.
    Using Haar probability on the entire array handles all labels jointly. -/
theorem realize_with_bit {k : ℕ} {B : Type} [AddCommGroup B] [Finite B]
    (t : B) (ht : t ≠ 0)
    {E : Type v} [AddCommGroup E] [Module ℝ E] [RealForm E]
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : SymmetricSample E P) (F : Diagram k E) (hF : F.Valid)
    {d : ℝ} (hd : F.Regression d) :
    ∃ (W : Law.{u} k) (c : ℝ), 0 < c ∧ W.Admissible ∧
      W.moments = F.moments.scale c ∧
      IsConditionalMean W.P W.reportInfo W.target (W.predict (linearRule k d)) := by
  classical
  letI : TopologicalSpace B := ⊥
  letI : DiscreteTopology B := ⟨rfl⟩
  letI : MeasurableSpace B := borel B
  letI : BorelSpace B := ⟨rfl⟩
  letI : IsTopologicalAddGroup B :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  letI : MeasurableAdd₂ (Code B) :=
    ⟨measurable_code_op (fun x y : B => x + y)⟩
  letI : MeasurableSub₂ (Code B) :=
    ⟨measurable_code_op (fun x y : B => x - y)⟩
  obtain ⟨Q, hQ, hinv⟩ := mask_probability_image (Noise k (Code B))
    (id : Noise k (Code B) → Noise k (Code B))
    (measurable_noise_of_continuous (k := k) (B := B) id continuous_id)
    (fun z => ⟨z, rfl⟩) (fun _ _ => rfl) measurable_noise_translate
  letI : IsProbabilityMeasure Q := hQ
  obtain ⟨s, hs⟩ := sharing_exists R F hF (cutEncode t) (cutDecode t)
    (cutEncode_measurable t) (cutDecode_measurable t) (cutDecode_encode t ht) Q hinv
  exact hs.realizes hF hd

end SharedSignal

/-- This reduction leaves only the construction of a reflection-invariant
    isotropic sample in each finite-dimensional real inner product space. -/
theorem rates_eq_of_samples {k : ℕ} (hk : 0 < k)
    (hs : ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [RealForm E]
      [FiniteDimensional ℝ E],
      ∃ (Ω : Type u) (m : MeasurableSpace Ω),
        letI := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧ Nonempty (SymmetricSample E P)) :
    allRates.{u} k = linearRates.{u} k := by
  apply rates_eq_of_realization hk
  intro E hA hM hR hD F d hF hd
  obtain ⟨Ω, m, P, hP, ⟨R⟩⟩ := hs E
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure P := hP
  exact SharedSignal.realize_with_bit (1 : ZMod 2) one_ne_zero R F hF hd

namespace RealForm

variable {E : Type v} [AddCommGroup E] [Module ℝ E] [RealForm E]

theorem dot_sub_add_self (x y : E) :
    dot (x - y) (x + y) = dot x x - dot y y := by
  rw [sub_left, add_right, add_right, RealForm.symm y x]
  ring

/-- A linear map preserving orthogonality and positive squared lengths
    multiplies every inner product by the same strictly positive constant.
    The zero-dimensional space is included. -/
theorem orthogonal_scale {H : Type w} [AddCommGroup H] [Module ℝ H] [RealForm H]
    (f : E →ₗ[ℝ] H)
    (hpos : ∀ x : E, x ≠ 0 → 0 < dot (f x) (f x))
    (ho : ∀ x y : E, dot x y = 0 → dot (f x) (f y) = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : E, dot (f x) (f y) = c * dot x y := by
  by_cases he : ∃ e : E, e ≠ 0
  · obtain ⟨e, he⟩ := he
    have hepos : 0 < dot e e :=
      lt_of_le_of_ne (RealForm.nonneg e) (fun h => he (RealForm.definite e h.symm))
    have hsq : ∀ x : E, dot (f x) (f x) = dot (f e) (f e) / dot e e * dot x x := by
      intro x
      have hn := div_nonneg (RealForm.nonneg x) hepos.le
      let a := Real.sqrt (dot x x / dot e e)
      have ha : dot (a • e) (a • e) = dot x x :=
        (sqrt_dot hn e e).trans (div_mul_cancel₀ _ hepos.ne')
      have hx : dot (x - a • e) (x + a • e) = 0 := by
        rw [dot_sub_add_self, ha, sub_self]
      have hy := ho _ _ hx
      rw [map_sub, map_add, map_smul, dot_sub_add_self, sub_eq_zero] at hy
      have hb : dot (a • f e) (a • f e) = dot x x / dot e e * dot (f e) (f e) :=
        sqrt_dot hn (f e) (f e)
      rw [hy, hb]
      ring
    refine ⟨dot (f e) (f e) / dot e e, div_pos (hpos e he) hepos, ?_⟩
    intro x y
    have hsum := hsq (x + y)
    rw [map_add, RealForm.add_left, add_right, add_right, RealForm.symm (f y) (f x),
      RealForm.add_left, add_right, add_right, RealForm.symm y x, hsq x, hsq y] at hsum
    linarith only [hsum]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x y
    have hy : y = 0 := Classical.byContradiction fun h => he ⟨y, h⟩
    rw [hy, map_zero, zero_right, zero_right, mul_zero]

end RealForm

open RealForm (dot)

namespace SymmetricSample

/-- Reflections alone give the required covariance identities once each
    nonzero coordinate has strictly positive second moment. -/
theorem exists_of_flips {E : Type v} [AddCommGroup E] [Module ℝ E] [RealForm E]
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    (X : E →ₗ[ℝ] (Ω → ℝ)) (hm : ∀ x, Measurable (X x))
    (hsq : ∀ x, MemLp (X x) 2 P)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ∫ ω, X x ω ^ 2 ∂P)
    (hflip : ∀ x, ∃ τ : Ω → Ω, MeasurePreserving τ P P ∧
      (∀ ω, X x (τ ω) = -X x ω) ∧
      ∀ y, dot x y = 0 → ∀ ω, X y (τ ω) = X y ω) :
    Nonempty (SymmetricSample E P) := by
  let g : E → Lp ℝ 2 P := fun x => (hsq x).toLp (X x)
  have hg (x : E) : ⇑(g x) =ᵐ[P] X x := by
    unfold g
    apply MemLp.coeFn_toLp
  let L : E →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := g
      map_add' := by
        intro x y
        change g (x + y) = g x + g y
        have ha : ⇑(g x + g y) =ᵐ[P] (⇑(g x) + ⇑(g y)) := by
          apply Lp.coeFn_add
        apply Lp.ext
        filter_upwards [hg (x + y), ha, hg x, hg y] with ω hxy haω hx hy
        simp only [hxy, haω, map_add, Pi.add_apply, hx, hy]
      map_smul' := by
        intro a x
        change g (a • x) = a • g x
        have ha : ⇑(a • g x) =ᵐ[P] (a • ⇑(g x)) := by
          apply Lp.coeFn_smul
        apply Lp.ext
        filter_upwards [hg (a • x), ha, hg x] with ω hax haω hx
        simp only [hax, haω, map_smul, Pi.smul_apply, hx] }
  have hprod (x y : E) : dot (L x) (L y) = ∫ ω, X x ω * X y ω ∂P :=
    lp_pair (hg x) (hg y)
  have hlpos (x : E) (hx : x ≠ 0) : 0 < dot (L x) (L x) := by
    rw [hprod]
    simpa only [pow_two] using hpos x hx
  have hlorth (x y : E) (hxy : dot x y = 0) : dot (L x) (L y) = 0 := by
    rw [hprod]
    obtain ⟨τ, ht, hn, hfix⟩ := hflip x
    have hi : Integrable (fun ω => X x ω * X y ω) P :=
      (hsq x).integrable_mul (hsq y)
    apply integral_zero_of_flip hi ht
    intro ω
    rw [hn, hfix y hxy, neg_mul]
  obtain ⟨c, hc, hscale⟩ := RealForm.orthogonal_scale L hlpos hlorth
  exact ⟨⟨X, hm, hsq, c, hc, fun x y => (hprod x y).symm.trans (hscale x y), hflip⟩⟩

end SymmetricSample
end FE251





namespace FE251

open MeasureTheory Metric
open RealForm (dot)

universe u

/-- An additive involution preserving a symmetric set of Haar mass one
    preserves the probability obtained by restricting Haar measure to it.
    Three elementary changes of variables give the product transformation
    `(x,y) ↦ (-T x,T y)`. Testing rectangles then removes the first copy. -/
theorem involution_restrict_preserving {E : Type u} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    (H : Measure E) [SFinite H]
    (hH : ∀ b : E, MeasurePreserving (fun z => z + b) H H)
    (T : E →ₗ[ℝ] E) (hm : Measurable T) (hi : Function.Involutive T)
    (B : Set E) (hB : MeasurableSet B) (hone : H B = 1)
    (hplus : ∀ z : E, T z ∈ B ↔ z ∈ B)
    (hminus : ∀ z : E, -T z ∈ B ↔ z ∈ B) :
    MeasurePreserving T (H.restrict B) (H.restrict B) := by
  let S (f : E → E) (p : E × E) : E × E := (p.2, p.1 + f p.2)
  have hswap : MeasurePreserving (Prod.swap : E × E → E × E)
      (H.prod H) (H.prod H) := by
    refine ⟨measurable_snd.prodMk measurable_fst, ?_⟩
    rw [Measure.prod_swap]
  have hS : ∀ f : E → E, Measurable f →
      MeasurePreserving (S f) (H.prod H) (H.prod H) := by
    intro f hf
    have h := skew_preserving (P := H) (Q := H) (τ := id)
      ⟨measurable_id, Measure.map_id⟩ (fun x y => y + f x)
      (measurable_snd.add (hf.comp measurable_fst)) (fun x => hH (f x))
    exact h.comp hswap
  let D : E × E → E × E := fun p => (-T p.1, T p.2)
  have hD : MeasurePreserving D (H.prod H) (H.prod H) := by
    have hcancel (x y : E) : y + -T (x + T y) = -T x := by
      rw [map_add, hi y, ← sub_eq_add_neg, sub_eq_iff_eq_add,
        ← add_assoc, neg_add_cancel, zero_add]
    have he : S T ∘ S (fun x => -T x) ∘ S T = D := by
      funext p
      change (p.2 + -T (p.1 + T p.2),
        p.1 + T p.2 + T (p.2 + -T (p.1 + T p.2))) = (-T p.1, T p.2)
      rw [hcancel, map_neg, hi p.1, add_comm p.1 (T p.2), add_assoc,
        add_neg_cancel, add_zero]
    rw [← he]
    exact (hS T hm).comp ((hS (fun x => -T x) hm.neg).comp (hS T hm))
  have hrect (s : Set E) (hs : MeasurableSet s) : H (T ⁻¹' s) = H s := by
    have hp : D ⁻¹' (Set.prod B s) = Set.prod B (T ⁻¹' s) := by
      ext p
      change (-T p.1 ∈ B ∧ T p.2 ∈ s) ↔ (p.1 ∈ B ∧ T p.2 ∈ s)
      rw [hminus]
    have hr : (H.prod H).map D (Set.prod B s) =
        H.prod H (D ⁻¹' (Set.prod B s)) :=
      Measure.map_apply hD.measurable (hB.prod hs)
    rw [hD.map_eq, hp] at hr
    change (H.prod H) (B ×ˢ s) = (H.prod H) (B ×ˢ (T ⁻¹' s)) at hr
    rw [Measure.prod_prod, Measure.prod_prod, hone, one_mul, one_mul] at hr
    exact hr.symm
  have hpre : T ⁻¹' B = B := Set.ext fun z => hplus z
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs),
    Measure.restrict_apply hs, ← hrect _ (hs.inter hB), Set.preimage_inter, hpre]

namespace RealForm

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [RealForm E]

/-- Regard the given positive definite form as an inner product core.
    This allows its associated norm to be installed locally. -/
@[instance_reducible] def innerCore : InnerProductSpace.Core ℝ E where
  inner := dot
  conj_inner_symm := by
    intro x y
    exact RealForm.symm (E := E) _ _
  re_inner_nonneg := fun x => RealForm.nonneg x
  definite := fun x hx => RealForm.definite x hx
  add_left := fun x y z => RealForm.add_left x y z
  smul_left := by
    intro x y c
    exact RealForm.smul_left (E := E) _ _ _

def probe (x : E) : E →ₗ[ℝ] ℝ where
  toFun := dot x
  map_add' := fun y z => RealForm.add_right x y z
  map_smul' := fun a y => RealForm.smul_right a x y

def readout : E →ₗ[ℝ] (E → ℝ) where
  toFun := fun x z => dot x z
  map_add' := fun x y => funext fun z => RealForm.add_left x y z
  map_smul' := fun a x => funext fun z => RealForm.smul_left a x z

/-- Reflection normal to `x`. At zero the formula gives the identity. -/
def mirror (x : E) : E →ₗ[ℝ] E :=
  LinearMap.id - ((2 / dot x x) • probe x).smulRight x

theorem mirror_apply (x z : E) :
    mirror x z = z - (2 / dot x x * dot x z) • x := rfl

theorem dot_mirror (x y z : E) :
    dot y (mirror x z) = dot y z - (2 / dot x x * dot x z) * dot y x := by
  rw [mirror_apply, RealForm.symm y (_ - _), sub_left, RealForm.smul_left,
    RealForm.symm z y, RealForm.symm x y]

theorem mirror_neg (x z : E) : dot x (mirror x z) = -dot x z := by
  by_cases hx : dot x x = 0
  · have hz : dot x z = 0 := by
      rw [RealForm.definite x hx, RealForm.symm, zero_right]
    rw [dot_mirror, hz, mul_zero, zero_mul, sub_zero, neg_zero]
  · have he : 2 / dot x x * dot x z * dot x x = 2 * dot x z := by
      rw [mul_right_comm, div_mul_cancel₀ _ hx]
    rw [dot_mirror, he]
    ring

theorem mirror_fix (x y : E) (h : dot x y = 0) (z : E) :
    dot y (mirror x z) = dot y z := by
  rw [dot_mirror, RealForm.symm y x, h, mul_zero, sub_zero]

theorem mirror_involutive (x : E) : Function.Involutive (mirror x) := by
  intro z
  rw [mirror_apply x (mirror x z), mirror_neg, mul_neg, neg_smul,
    sub_neg_eq_add, mirror_apply x z, sub_add_cancel]

theorem mirror_square (x z : E) :
    dot (mirror x z) (mirror x z) = dot z z := by
  calc
    _ = dot (z - (2 / dot x x * dot x z) • x) (mirror x z) := rfl
    _ = _ := by
      rw [sub_left, RealForm.smul_left, mirror_neg, dot_mirror, RealForm.symm z x]
      ring

end RealForm

namespace SymmetricSample

/-- Every nonzero linear coordinate has strictly positive second moment
    under the restriction to the unit ball of a measure positive on opens. -/
theorem positive_direction {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [RealForm E] [MeasurableSpace E] [BorelSpace E]
    (H : Measure E) [Measure.IsOpenPosMeasure H]
    (x : E) (hx : x ≠ 0) (hc : Continuous (dot x))
    (hsq : MemLp (dot x) 2 (H.restrict (closedBall (0 : E) 1))) :
    0 < ∫ z, dot x z ^ 2 ∂(H.restrict (closedBall (0 : E) 1)) := by
  let B := closedBall (0 : E) 1
  have hi : Integrable (fun z => dot x z ^ 2) (H.restrict B) := by
    simp only [pow_two]
    exact hsq.integrable_mul hsq
  have hn : 0 ≤ (fun z => dot x z ^ 2) := fun _ => sq_nonneg _
  refine lt_of_le_of_ne (integral_nonneg hn) ?_
  intro he
  have hz : ∀ᵐ z ∂(H.restrict B), dot x z = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp he.symm] with z hz
    exact sq_eq_zero_iff.mp hz
  let U : Set E := {z | dot x z ≠ 0}
  have hu : IsOpen U :=
    (isClosed_eq hc (show Continuous (fun _ : E => (0 : ℝ)) from
      continuous_const)).isOpen_compl
  have hnull : H.restrict B U = 0 := ae_iff.mp hz
  have hopen : IsOpen (ball (0 : E) 1 ∩ U) := isOpen_ball.inter hu
  have hne : (ball (0 : E) 1 ∩ U).Nonempty := by
    let a := ‖x‖ + 1
    have ha : 0 < a := add_pos_of_nonneg_of_pos (norm_nonneg x) zero_lt_one
    refine ⟨a⁻¹ • x, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul, div_lt_iff₀ ha, one_mul]
      exact lt_add_of_pos_right _ zero_lt_one
    · change dot x (a⁻¹ • x) ≠ 0
      rw [RealForm.smul_right]
      exact mul_ne_zero (inv_ne_zero ha.ne') (fun h => hx (RealForm.definite x h))
  have hsub : ball (0 : E) 1 ∩ U ⊆ B :=
    fun _ hz => ball_subset_closedBall hz.1
  have hzero : H.restrict B (ball (0 : E) 1 ∩ U) = 0 :=
    measure_mono_null Set.inter_subset_right hnull
  rw [Measure.restrict_apply hopen.measurableSet,
    Set.inter_eq_self_of_subset_left hsub] at hzero
  exact (hopen.measure_pos H hne).ne' hzero

/-- Haar measure normalized on the closed unit ball supplies the required
    sample. The proof uses no choice of coordinates or Gaussian density. -/
theorem ball_sample {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [RealForm E] [MeasurableSpace E] [BorelSpace E]
    (hnorm : ∀ z : E, dot z z = ‖z‖ ^ 2) :
    ∃ P : Measure E, IsProbabilityMeasure P ∧ Nonempty (SymmetricSample E P) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let B := closedBall (0 : E) 1
  have hcomp : IsCompact B := isCompact_closedBall _ _
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  let K : TopologicalSpace.PositiveCompacts E :=
    ⟨⟨B, hcomp⟩, by
      change (interior B).Nonempty
      exact ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩⟩
  let H : Measure E := Measure.addHaarMeasure K
  have hone : H B = 1 := by
    change Measure.addHaarMeasure K (K : Set E) = 1
    exact Measure.addHaarMeasure_self
  let P := H.restrict B
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    change H.restrict B Set.univ = 1
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hone]
  letI : IsProbabilityMeasure P := hP
  have htrans (b : E) : MeasurePreserving (fun z => z + b) H H := by
    rw [show (fun z : E => z + b) = fun z => b + z from funext fun z => add_comm z b]
    exact measurePreserving_add_left H b
  have hc (x : E) : Continuous (dot x) :=
    (RealForm.probe x).continuous_of_finiteDimensional
  have hsq (x : E) : MemLp (dot x) 2 P := by
    obtain ⟨C, hC⟩ := (hcomp.image (hc x).norm).bddAbove
    refine MemLp.of_bound (hc x).measurable.aestronglyMeasurable C ?_
    have ha : ∀ᵐ z ∂P, z ∈ B := ae_restrict_mem hB
    filter_upwards [ha] with z hz
    exact hC ⟨z, hz, rfl⟩
  refine ⟨P, hP, exists_of_flips (RealForm.readout (E := E))
    (fun x => (hc x).measurable) hsq ?_ ?_⟩
  · intro x hx
    exact positive_direction H x hx (hc x) (hsq x)
  · intro x
    have he (z : E) : ‖RealForm.mirror x z‖ = ‖z‖ := by
      have hs := RealForm.mirror_square x z
      rw [hnorm, hnorm] at hs
      have hr := congrArg Real.sqrt hs
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hr
    have hm : Measurable (RealForm.mirror x) :=
      (RealForm.mirror x).continuous_of_finiteDimensional.measurable
    have hp : MeasurePreserving (RealForm.mirror x) P P := by
      refine involution_restrict_preserving H htrans (RealForm.mirror x) hm
        (RealForm.mirror_involutive x) B hB hone ?_ ?_
      · intro z
        simp only [B, mem_closedBall, dist_zero_right, he]
      · intro z
        simp only [B, mem_closedBall, dist_zero_right, norm_neg, he]
    exact ⟨RealForm.mirror x, hp, RealForm.mirror_neg x,
      fun y hy => RealForm.mirror_fix x y hy⟩

end SymmetricSample

/-- Install the norm induced by the finite-dimensional real form solely
    for the ball construction. The original module remains unchanged. -/
theorem symmetric_sample_exists (E : Type u) [AddCommGroup E] [Module ℝ E]
    [RealForm E] [FiniteDimensional ℝ E] :
    ∃ (Ω : Type u) (m : MeasurableSpace Ω),
      letI := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧ Nonempty (SymmetricSample E P) := by
  let core := RealForm.innerCore (E := E)
  letI : NormedAddCommGroup E := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore core.toCore
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hn (z : E) : dot z z = ‖z‖ ^ 2 := by
    change inner ℝ z z = ‖z‖ ^ 2
    exact real_inner_self_eq_norm_sq z
  refine ⟨E, borel E, ?_⟩
  exact SymmetricSample.ball_sample hn

/-- Equality of achievable real rates, including every endpoint that is
    attained, for every positive number of experts. -/
theorem attainable_rates_eq (k : ℕ) (hk : 0 < k) :
    allRates.{u} k = linearRates.{u} k := by
  apply rates_eq_of_samples hk
  intro E hA hM hR hD
  exact symmetric_sample_exists E

end FE251




namespace FE251

open MeasureTheory
open RealForm (dot)

universe u

namespace Diagram

variable {k : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E] [RealForm E]

/-- Each valid diagram with individual regression equations tests every
    achievable rate. Trimming permits an arbitrary ambient dimension. -/
theorem surplus_of_rate (F : Diagram k E) {r d : ℝ} (hF : F.Valid)
    (hd : F.Regression d) (hr : r ∈ allRates.{u} k) :
    0 ≤ F.moments.surplus r d := by
  obtain ⟨g, hg, hgr⟩ := hr
  obtain ⟨Ω, m, P, hP, ⟨R⟩⟩ := symmetric_sample_exists F.space
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure P := hP
  obtain ⟨W, c, hc, hW, hm, hx⟩ :=
    SharedSignal.realize_with_bit (1 : ZMod 2) one_ne_zero R F.trim
      (F.trim_valid hF) (F.trim_regression hd)
  have ht := (W.linear_achieves r d).mp
    (W.linear_achieves_of_conditional hx hg (hgr W hW))
  rw [hm, F.trim_moments, Moments.surplus_scale] at ht
  exact (mul_nonneg_iff_of_pos_left hc).mp ht

/-- All experts observing the same unit target gives an upper bound of one.
    The second projections are specified for every pair of coalitions. -/
theorem unanimous_bound (hk : 0 < k) (x : E) (hx : dot x x = 1)
    {r : ℝ} (hr : r ∈ allRates.{u} k) : r ≤ 1 := by
  let f : Option (Coalition k) → E := fun q =>
    match q with
    | none => x
    | some B => if B = ∅ then 0 else x
  let F : Diagram k E := ⟨x, fun A q => if A = ∅ then 0 else f q⟩
  have hn (A : Coalition k) (q : Option (Coalition k)) (hA : A ≠ ∅) :
      F.residual A q = 0 := by
    cases q <;> simp [residual, source, F, f, hA]
  have hzero (q : Option (Coalition k)) : F.obs ∅ q = 0 := by
    simp [F]
  have hF : F.Valid := by
    refine ⟨hzero, ?_, ?_⟩
    · intro A q C s hCA
      by_cases hA : A = ∅
      · have hC : C = ∅ := by
          subst A
          exact le_antisymm hCA (Finset.empty_subset C)
        rw [hC, hzero, RealForm.zero_right]
      · rw [hn A q hA, RealForm.symm, RealForm.zero_right]
    · intro A B j
      unfold distance
      rw [hn (insert j A) (some (insert j B)) (by simp), RealForm.zero_right]
      exact RealForm.nonneg _
  let i : Fin k := ⟨0, hk⟩
  have hfull : (Finset.univ : Coalition k) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨i, Finset.mem_univ i⟩
  have htop : F.obs Finset.univ none = x := by
    simp [F, f, hfull]
  have hsingle (j : Fin k) : F.obs {j} none = x := by
    simp [F, f]
  have hm (y : E) : dot y F.mean = dot y x := by
    have hc (j : Fin k) : dot y (F.obs {j} none) = dot y (F.obs {i} none) := by
      simp only [hsingle]
    rw [F.dot_mean_of_const hk y i hc, hsingle]
  have hd : F.Regression 1 := by
    intro j
    rw [one_smul, RealForm.sub_left, hsingle, RealForm.symm F.mean x, hm]
    exact sub_self (dot x x)
  have hV : F.moments.V = 1 := by
    change dot (F.obs Finset.univ none) (F.obs Finset.univ none) = 1
    rw [htop, hx]
  have hp : F.moments.p = 1 := (hm x).trans hx
  have hb : F.moments.b = 1 := by
    change dot F.mean F.mean = 1
    rw [hm, RealForm.symm F.mean x, hm, hx]
  have ht := F.surplus_of_rate hF hd hr
  rw [Moments.surplus, hV, hp, hb] at ht
  linarith only [ht]

private theorem double_cross_le (x y : E) :
    2 * dot x y ≤ dot x x + dot y y := by
  have hn := RealForm.nonneg (x - y)
  rw [RealForm.sub_left, RealForm.symm x (x - y), RealForm.symm y (x - y),
    RealForm.sub_left, RealForm.sub_left, RealForm.symm y x] at hn
  linarith only [hn]

private theorem dot_mean_upper (F : Diagram k E) (hk : 0 < k) (y : E) (c : ℝ)
    (h : ∀ i : Fin k, dot y (F.obs {i} none) ≤ c) : dot y F.mean ≤ c := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [mean, RealForm.smul_right, RealForm.sum_right, ← div_eq_inv_mul,
    div_le_iff₀ hk']
  calc
    _ ≤ ∑ _j : Fin k, c := Finset.sum_le_sum fun i _ => h i
    _ = c * (k : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- The report-average variance is at most its covariance with the target,
    which is at most the full-information value. -/
theorem moment_bounds (F : Diagram k E) (hk : 0 < k) (hF : F.Valid) :
    0 ≤ F.moments.b ∧ F.moments.b ≤ F.moments.p ∧
      F.moments.p ≤ F.moments.V := by
  have hn (A : Coalition k) (i : Fin k) (hi : i ∈ A) :
      dot F.target (F.obs {i} none) = dot (F.obs A none) (F.obs {i} none) := by
    have hor := hF.orthogonal A none {i} none (Finset.singleton_subset_iff.mpr hi)
    change dot (F.target - F.obs A none) (F.obs {i} none) = 0 at hor
    rwa [RealForm.sub_left, sub_eq_zero] at hor
  have hs (i : Fin k) : dot F.target (F.obs {i} none) =
      dot (F.obs {i} none) (F.obs {i} none) := hn {i} i (by simp)
  refine ⟨RealForm.nonneg F.mean, ?_, ?_⟩
  · have hm : dot ((2 : ℝ) • F.mean - F.target) F.mean ≤ dot F.mean F.mean := by
      apply dot_mean_upper F hk
      intro i
      rw [RealForm.sub_left, RealForm.smul_left, hs i]
      linarith only [double_cross_le F.mean (F.obs {i} none)]
    rw [RealForm.sub_left, RealForm.smul_left] at hm
    change dot F.mean F.mean ≤ dot F.target F.mean
    linarith only [hm]
  · change dot F.target F.mean ≤ dot (F.obs Finset.univ none) (F.obs Finset.univ none)
    apply dot_mean_upper F hk
    intro i
    have hf := hn Finset.univ i (Finset.mem_univ i)
    linarith only [hf, hs i, double_cross_le (F.obs Finset.univ none) (F.obs {i} none)]

end Diagram

/-- A one-dimensional real form in the same universe as the quantified laws. -/
theorem rate_le_one {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hr : r ∈ allRates.{u} k) : r ≤ 1 := by
  let I := ULift.{u} Unit
  let o : I := ULift.up ()
  letI : RealForm (I → ℝ) :=
    { dot := fun x y => x o * y o
      symm := fun x y => mul_comm (x o) (y o)
      add_left := fun x y z => add_mul (x o) (y o) (z o)
      smul_left := fun a x y => mul_assoc a (x o) (y o)
      nonneg := fun x => mul_self_nonneg (x o)
      definite := by
        intro x hx
        change x o * x o = 0 at hx
        funext i
        change x i = 0
        rw [Subsingleton.elim i o]
        exact sq_eq_zero_iff.mp ((pow_two (x o)).trans hx) }
  exact Diagram.unanimous_bound hk (fun _ : I => (1 : ℝ)) (one_mul (1 : ℝ)) hr

theorem allRates_bounded {k : ℕ} (hk : 0 < k) :
    BddAbove (allRates.{u} k) :=
  ⟨1, fun _ hr => rate_le_one hk hr⟩

/-- Even coefficients outside the usual extremization range have a real
    lower guarantee. The argument includes zero full-information value. -/
theorem linear_finite_floor {k : ℕ} (hk : 0 < k) (d : ℝ) :
    Guarantees.{u} (linearRule k d) (min 0 (2 * d - d ^ 2)) := by
  intro W hW
  apply (W.linear_achieves _ _).mpr
  have hm := W.diagram.moment_bounds hk (W.diagram_valid hW)
  rw [W.diagram_moments hk] at hm
  obtain ⟨h0, h1, h2⟩ := hm
  rw [Moments.surplus, sub_nonneg]
  calc
    _ ≤ min 0 (2 * d - d ^ 2) * W.moments.p :=
      mul_le_mul_of_nonpos_left h2 (min_le_left _ _)
    _ ≤ (2 * d - d ^ 2) * W.moments.p :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (h0.trans h1)
    _ ≤ _ := by
      rw [sub_mul]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg d)) _

private theorem sup_mul_le_of_forall {S : Set ℝ} (hne : S.Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (h : ∀ s ∈ S, s * a ≤ b) :
    sSup S * a ≤ b := by
  rcases lt_or_eq_of_le ha with hp | he
  · apply (le_div_iff₀ hp).mp
    exact csSup_le hne (fun s hs => (le_div_iff₀ hp).mpr (h s hs))
  · obtain ⟨s, hs⟩ := hne
    simpa only [← he, mul_zero] using h s hs

/-- Taking the supremum commutes with each fixed diagram test. The scalar
    minimax reduction then selects a single coefficient at the endpoint. -/
theorem sup_rate_linear {k : ℕ} (hk : 0 < k) :
    sSup (allRates.{u} k) ∈ linearRates.{u} k := by
  apply linear_of_diagram_tests hk
  intro E hA hM hR hD F d hF hd
  have hne : (allRates.{u} k).Nonempty :=
    ⟨0, linear_subset k (zero_mem_linearRates k)⟩
  have hv : 0 ≤ F.moments.V := RealForm.nonneg (F.obs Finset.univ none)
  rw [Moments.surplus, sub_nonneg]
  apply sup_mul_le_of_forall hne hv
  intro r hr
  have hs := F.surplus_of_rate hF hd hr
  rwa [Moments.surplus, sub_nonneg] at hs

/-- The real lower rates of one fixed rule. An empty set represents the
    absence of any real guarantee. -/
def ruleRates {k : ℕ} (g : Rule k) : Set ℝ :=
  {r | Guarantees.{u} g r}

/-- The guarantee of a rule is its greatest uniform lower rate. -/
def IsRuleGuarantee {k : ℕ} (g : Rule k) (r : ℝ) : Prop :=
  IsGreatest (ruleRates.{u} g) r

/-- Every measurable rule admitting a real lower rate has a greatest one. -/
theorem greatest_rule_rate {k : ℕ} (hk : 0 < k) {g : Rule k}
    (hg : Measurable g) (hne : (ruleRates.{u} g).Nonempty) :
    IsRuleGuarantee.{u} g (sSup (ruleRates.{u} g)) := by
  have hb : BddAbove (ruleRates.{u} g) := by
    refine ⟨1, ?_⟩
    intro r hr
    exact rate_le_one.{u} hk ⟨g, hg, hr⟩
  refine ⟨?_, fun _ hr => le_csSup hb hr⟩
  change Guarantees.{u} g (sSup (ruleRates.{u} g))
  intro W hW
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr⟩ := hne
    change Guarantees.{u} g r at hr
    exact (hr W hW).1
  · apply sup_mul_le_of_forall hne W.benchmark_nonneg
    intro r hr
    change Guarantees.{u} g r at hr
    exact (hr W hW).2

theorem linear_has_guarantee {k : ℕ} (hk : 0 < k) (d : ℝ) :
    IsRuleGuarantee.{u} (linearRule k d) (sSup (ruleRates.{u} (linearRule k d))) :=
  greatest_rule_rate hk (linearRule_measurable k d) ⟨_, linear_finite_floor hk d⟩

/-- The optimization sets consist of actual greatest guarantees. Rules
    having no real guarantee cannot raise either nonempty supremum. -/
def measurableGuarantees (k : ℕ) : Set ℝ :=
  {r | ∃ g : Rule k, Measurable g ∧ IsRuleGuarantee.{u} g r}

def linearGuarantees (k : ℕ) : Set ℝ :=
  {r | ∃ d : ℝ, IsRuleGuarantee.{u} (linearRule k d) r}

end FE251

open FE251

universe u

/-- FE-251. For every number of experts at least three, the supremum of
    the greatest guarantees of all measurable rules equals that of fixed
    linear extremizations. One coefficient attains this common optimum.
    The competing rule receives exactly the prior and the ordered reports.
    Admissibility tests every pair of coalitions and every expert. -/
theorem resolution (k : ℕ) (hk : 3 ≤ k) :
    sSup (measurableGuarantees.{u} k) = sSup (linearGuarantees.{u} k) ∧
    ∃ d : ℝ, IsRuleGuarantee.{u} (linearRule k d)
        (sSup (measurableGuarantees.{u} k)) ∧
      ∀ (g : Rule k) (r : ℝ), Measurable g → Guarantees.{u} g r →
        r ≤ sSup (measurableGuarantees.{u} k) := by
  have hk' : 0 < k := lt_of_lt_of_le (by norm_num : 0 < (3 : ℕ)) hk
  let R := sSup (allRates.{u} k)
  obtain ⟨d, hd⟩ := sup_rate_linear.{u} hk'
  have hall : ∀ (g : Rule k) (r : ℝ), Measurable g → Guarantees.{u} g r → r ≤ R := by
    intro g r hg hgr
    exact le_csSup (allRates_bounded.{u} hk') ⟨g, hg, hgr⟩
  have hbest : IsRuleGuarantee.{u} (linearRule k d) R :=
    ⟨hd, fun r hr => hall _ r (linearRule_measurable k d) hr⟩
  have hm : IsGreatest (measurableGuarantees.{u} k) R := by
    refine ⟨⟨linearRule k d, linearRule_measurable k d, hbest⟩, ?_⟩
    rintro r ⟨g, hg, hgr⟩
    exact hall g r hg hgr.1
  have hl : IsGreatest (linearGuarantees.{u} k) R := by
    refine ⟨⟨d, hbest⟩, ?_⟩
    rintro r ⟨e, he⟩
    exact hall _ r (linearRule_measurable k e) he.1
  have hsup {S : Set ℝ} (h : IsGreatest S R) : sSup S = R := by
    have hne : S.Nonempty := ⟨R, h.1⟩
    have hb : BddAbove S := ⟨R, h.2⟩
    exact le_antisymm (csSup_le hne h.2) (le_csSup hb h.1)
  rw [hsup hm, hsup hl]
  exact ⟨rfl, d, hbest, hall⟩

#print axioms resolution
