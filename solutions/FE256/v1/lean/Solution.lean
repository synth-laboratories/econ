
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Zhu's two-arc posterior law

Theodore Zhu, *Some Problems on the Convex Geometry of Probability Measures*
(UC Berkeley dissertation, 2022), §3.7, pp. 64–65, equations (3.137)–(3.145).

The uniform first marginal specifies the target law. The coherent laws in a
decomposition may have different marginals and different witnessing models.
The construction below also preserves the prior probability of one half.
-/

open Set

noncomputable section
namespace Zhu

/-- The upper and lower branches in the sampling rule. -/
def upper (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

def lower (x : ℝ) : ℝ := 1 - upper (1 - x)

theorem reflect_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 - x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

theorem upper_nonneg (x : ℝ) : 0 ≤ upper x := Real.sqrt_nonneg _

theorem upper_sq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    upper x ^ 2 = 1 - x ^ 2 := by
  unfold upper
  apply Real.sq_sqrt
  nlinarith [hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

theorem upper_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    upper x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨upper_nonneg x, ?_⟩
  nlinarith [upper_sq hx, sq_nonneg x]

theorem lower_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    lower x ∈ Icc (0 : ℝ) 1 :=
  reflect_mem (upper_mem (reflect_mem hx))

theorem upper_upper {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    upper (upper x) = x := by
  change Real.sqrt (1 - upper x ^ 2) = x
  rw [upper_sq hx, sub_sub_cancel, Real.sqrt_sq hx.1]

theorem lower_lower {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    lower (lower x) = x := by
  unfold lower
  rw [sub_sub_cancel, upper_upper (reflect_mem hx), sub_sub_cancel]

theorem upper_anti : AntitoneOn upper (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold upper
  apply Real.sqrt_le_sqrt
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hy.1 hx.1)]

theorem lower_anti : AntitoneOn lower (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  exact sub_le_sub_left (upper_anti (reflect_mem hy) (reflect_mem hx)
    (sub_le_sub_left hxy 1)) 1

theorem upper_le_iff {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : upper x ≤ s ↔ upper s ≤ x := by
  constructor
  · intro h
    simpa only [upper_upper hx] using upper_anti (upper_mem hx) hs h
  · intro h
    simpa only [upper_upper hs] using upper_anti (upper_mem hs) hx h

theorem lower_le_iff {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : lower x ≤ s ↔ lower s ≤ x := by
  constructor
  · intro h
    simpa only [lower_lower hx] using lower_anti (lower_mem hx) hs h
  · intro h
    simpa only [lower_lower hs] using lower_anti (lower_mem hs) hx h

theorem continuous_upper : Continuous upper := by
  unfold upper
  fun_prop

theorem continuous_lower : Continuous lower := by
  unfold lower
  exact continuous_const.sub (continuous_upper.comp (continuous_const.sub continuous_id))

/-- An invariant band for the upper involution. On the unit interval this
is precisely the open interval from 3/5 to 4/5. -/
def band : Set ℝ := {x | 3 / 5 < x ∧ 3 / 5 < upper x}

/-- Inverse of the increasing map x ↦ upper (1-x) on the unit interval. -/
def stepDown (x : ℝ) : ℝ := 1 - upper x

def reaches : Set ℝ := {x | ∃ n : ℕ, stepDown^[n] x ∈ band}

/-- A common signal event, using natural iterates and reflection to cover
both directions of the orbit. -/
def commonSet : Set ℝ := {x | x ∈ reaches ∨ 1 - x ∈ reaches}

theorem stepDown_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    stepDown x ≤ x := by
  unfold stepDown
  by_contra h
  have hlt : upper x < 1 - x := by linarith
  have hp : 0 < (1 - x - upper x) * (1 - x + upper x) :=
    mul_pos (sub_pos.mpr hlt) (by linarith [upper_nonneg x])
  nlinarith [upper_sq hx, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

theorem upper_band {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    upper x ∈ band ↔ x ∈ band := by
  change (3 / 5 < upper x ∧ 3 / 5 < upper (upper x)) ↔
    (3 / 5 < x ∧ 3 / 5 < upper x)
  rw [upper_upper hx]
  exact and_comm

theorem reaches_iff (x : ℝ) :
    x ∈ reaches ↔ x ∈ band ∨ stepDown x ∈ reaches := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n =>
      rw [Function.iterate_succ_apply] at hn
      exact Or.inr ⟨n, hn⟩
  · rintro (h | ⟨n, hn⟩)
    · exact ⟨0, h⟩
    · refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hn

theorem reflect_common (x : ℝ) : 1 - x ∈ commonSet ↔ x ∈ commonSet := by
  change (1 - x ∈ reaches ∨ 1 - (1 - x) ∈ reaches) ↔
    (x ∈ reaches ∨ 1 - x ∈ reaches)
  rw [sub_sub_cancel]
  exact or_comm

theorem upper_common {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    upper x ∈ commonSet ↔ x ∈ commonSet := by
  have he : stepDown (upper x) = 1 - x := by
    unfold stepDown
    rw [upper_upper hx]
  change (upper x ∈ reaches ∨ stepDown x ∈ reaches) ↔
    (x ∈ reaches ∨ 1 - x ∈ reaches)
  rw [reaches_iff (upper x), he, upper_band hx, reaches_iff x]
  rw [or_assoc, or_assoc]
  exact or_congr Iff.rfl or_comm

theorem lower_common {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    lower x ∈ commonSet ↔ x ∈ commonSet := by
  unfold lower
  rw [reflect_common, upper_common (reflect_mem hx), reflect_common]

theorem isOpen_band : IsOpen band := by
  have h₁ : IsOpen {x : ℝ | 3 / 5 < x} := isOpen_lt continuous_const continuous_id
  have h₂ : IsOpen {x : ℝ | 3 / 5 < upper x} := isOpen_lt continuous_const continuous_upper
  exact h₁.inter h₂

theorem isOpen_reaches : IsOpen reaches := by
  have hs : Continuous stepDown := continuous_const.sub continuous_upper
  have he : reaches = ⋃ n : ℕ, (stepDown^[n]) ⁻¹' band := by
    ext x
    simp only [reaches, mem_ofPred_eq, mem_iUnion, mem_preimage]
  rw [he]
  exact isOpen_iUnion (fun n => isOpen_band.preimage (hs.iterate n))

theorem isOpen_commonSet : IsOpen commonSet := by
  have hr : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
  exact isOpen_reaches.union (isOpen_reaches.preimage hr)

theorem commonSet_contains : Ioo (3 / 5 : ℝ) (4 / 5) ⊆ commonSet := by
  intro x hx
  have hi : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hb : x ∈ band := by
    refine ⟨hx.1, ?_⟩
    by_contra h
    have hu : upper x ≤ 3 / 5 := le_of_not_gt h
    have h₁ : 0 < (4 / 5 - x) * (4 / 5 + x) :=
      mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1])
    have h₂ : 0 ≤ (3 / 5 - upper x) * (3 / 5 + upper x) :=
      mul_nonneg (sub_nonneg.mpr hu) (by linarith [upper_nonneg x])
    nlinarith [upper_sq hi]
  exact Or.inl ⟨0, hb⟩

theorem reaches_gt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : x ∈ reaches) :
    3 / 5 < x := by
  have aux : ∀ n : ℕ, ∀ z ∈ Icc (0 : ℝ) 1,
      stepDown^[n] z ∈ band → 3 / 5 < z := by
    intro n
    induction n with
    | zero =>
      intro z _ hz
      change 3 / 5 < z ∧ 3 / 5 < upper z at hz
      exact hz.1
    | succ n ih =>
      intro z hz hh
      rw [Function.iterate_succ_apply] at hh
      exact lt_of_lt_of_le (ih (stepDown z) (reflect_mem (upper_mem hz)) hh)
        (stepDown_le hz)
  obtain ⟨n, hn⟩ := h
  exact aux n x hx hn

theorem commonSet_gap : Ioo (1 / 2 : ℝ) (3 / 5) ⊆ commonSetᶜ := by
  intro x hx
  have hi : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  intro h
  rcases h with h | h
  · linarith [reaches_gt hi h, hx.2]
  · linarith [reaches_gt (reflect_mem hi) h, hx.1]

end Zhu
end



open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Zhu

/-- A version of the conditional probability of the event A given G.
The last field is the defining integral identity on every information event.
The reports are real-valued and belong to the unit interval almost surely. -/
structure IsPosterior {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) (G : MeasurableSpace Ω) (Z : Ω → ℝ) : Prop where
  info : G ≤ m
  observes : Measurable[G] Z
  bounded : ∀ᵐ ω ∂P, Z ω ∈ Icc (0 : ℝ) 1
  calibration : ∀ D : Set Ω, MeasurableSet[G] D →
    (∫⁻ ω in D, ENNReal.ofReal (Z ω) ∂P) = P (D ∩ A)

theorem IsPosterior.measurable {Ω : Type*} {G : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {P : Measure Ω} {A : Set Ω} {Z : Ω → ℝ}
    (h : IsPosterior P A G Z) : Measurable[m] Z :=
  h.observes.mono h.info le_rfl

/-- A witnessing probability space, event, information fields and reports.
The two observers need not have ordered information. -/
def Realizes (Ω : Type*) [m : MeasurableSpace Ω] (μ : Measure (ℝ × ℝ)) : Prop :=
  ∃ (P : Measure Ω) (A : Set Ω) (X Y : Ω → ℝ),
    IsProbabilityMeasure P ∧ MeasurableSet A ∧
    (∃ G : MeasurableSpace Ω, @IsPosterior Ω m P A G X) ∧
    (∃ H : MeasurableSpace Ω, @IsPosterior Ω m P A H Y) ∧
    μ = P.map (fun ω => (X ω, Y ω))

/-- Borel laws on the real plane supported on the unit square through
posterior reports. All witnesses, including the prior P A, may vary. -/
def Coherent (μ : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
  ∃ (Ω : Type) (m : MeasurableSpace Ω), @Realizes Ω m μ

def mixture (t : ℝ) (ν ρ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal t • ν + ENNReal.ofReal (1 - t) • ρ

/-- Extremality in the full set of coherent laws, with no constraints
on the marginal distributions or on the component priors. -/
def Extreme (μ : Measure (ℝ × ℝ)) : Prop :=
  Coherent μ ∧ ∀ (ν ρ : Measure (ℝ × ℝ)) (t : ℝ),
    Coherent ν → Coherent ρ → 0 < t → t < 1 →
    μ = mixture t ν ρ → ν = μ ∧ ρ = μ

/-- The real-plane representation of a coherent law assigns zero mass
outside the unit square. -/
theorem Coherent.unit_square {μ : Measure (ℝ × ℝ)} (h : Coherent μ) :
    μ ({z : ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1}ᶜ) = 0 := by
  obtain ⟨Ω, m, hR⟩ := h.2
  obtain ⟨P, A, X, Y, _, _, ⟨G, hX⟩, ⟨H, hY⟩, hμ⟩ := hR
  let _ : MeasurableSpace Ω := m
  have hf : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Icc (0 : ℝ) 1) :=
    measurable_fst measurableSet_Icc
  have hs : MeasurableSet ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Icc (0 : ℝ) 1) :=
    measurable_snd measurableSet_Icc
  have hsq : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧
      z.2 ∈ Icc (0 : ℝ) 1} := hf.inter hs
  have hb : ∀ᵐ ω ∂P, X ω ∈ Icc (0 : ℝ) 1 ∧ Y ω ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hX.bounded, hY.bounded] with ω hx hy
    exact ⟨hx, hy⟩
  rw [hμ, Measure.map_apply (hX.measurable.prodMk hY.measurable) hsq.compl]
  exact ae_iff.mp hb

theorem coherent_of_posteriors {Ω : Type} {G H : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω}
    {X Y : Ω → ℝ} (hA : MeasurableSet[m] A)
    (hX : IsPosterior P A G X) (hY : IsPosterior P A H Y) :
    Coherent (P.map (fun ω => (X ω, Y ω))) := by
  refine ⟨⟨?_⟩, Ω, m, P, A, X, Y, inferInstance, hA, ⟨G, hX⟩, ⟨H, hY⟩, rfl⟩
  rw [Measure.map_apply (hX.measurable.prodMk hY.measurable) MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- Lebesgue probability on the unit interval. -/
def uniform : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance uniform_probability : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Icc]

theorem uniform_ae : ∀ᵐ x ∂uniform, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

/-- The two branch measures before pushing forward to the graphs. -/
def hitMass : Measure ℝ := uniform.withDensity (fun x => ENNReal.ofReal x)

def missMass : Measure ℝ := uniform.withDensity (fun x => ENNReal.ofReal (1 - x))

theorem measurable_weight : Measurable (fun x : ℝ => ENNReal.ofReal x) :=
  measurable_id.ennreal_ofReal

theorem mass_sum (B : Set ℝ) (hB : MeasurableSet B) :
    hitMass B + missMass B = uniform B := by
  rw [hitMass, missMass, withDensity_apply _ hB, withDensity_apply _ hB,
    ← lintegral_add_left measurable_weight]
  calc
    _ = ∫⁻ _ : ℝ in B, (1 : ℝ≥0∞) ∂uniform := by
      apply lintegral_congr_ae
      have hb : ∀ᵐ x ∂uniform.restrict B, x ∈ Icc (0 : ℝ) 1 :=
        ae_restrict_of_ae uniform_ae
      filter_upwards [hb] with x hx
      rw [← ENNReal.ofReal_add hx.1 (sub_nonneg.mpr hx.2),
        show x + (1 - x) = 1 by linarith, ENNReal.ofReal_one]
    _ = uniform B := by simp

theorem mass_sum_measure : hitMass + missMass = uniform := by
  ext B hB
  rw [add_apply, mass_sum B hB]

theorem common_mass_positive :
    uniform commonSet ≠ 0 ∧ uniform commonSetᶜ ≠ 0 := by
  have h₁ : Ioo (3 / 5 : ℝ) (4 / 5) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h₂ : Ioo (1 / 2 : ℝ) (3 / 5) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  constructor
  · rw [uniform, Measure.restrict_apply isOpen_commonSet.measurableSet]
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (measure_mono (subset_inter commonSet_contains h₁))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  · rw [uniform, Measure.restrict_apply isOpen_commonSet.measurableSet.compl]
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (measure_mono (subset_inter commonSet_gap h₂))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)

/-- Marginal and event-weighted marginal identities imply the posterior
identity for the information generated by the report. -/
theorem posterior_of_maps {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Set Ω} {Z : Ω → ℝ} (hZ : Measurable Z)
    (h₀ : P.map Z = uniform) (h₁ : (P.restrict A).map Z = hitMass) :
    IsPosterior P A (MeasurableSpace.comap Z inferInstance) Z := by
  constructor
  · rintro D ⟨B, hB, rfl⟩
    exact hZ hB
  · intro B hB
    exact ⟨B, hB, rfl⟩
  · rw [ae_iff]
    change P (Z ⁻¹' (Icc (0 : ℝ) 1)ᶜ) = 0
    rw [← Measure.map_apply hZ measurableSet_Icc.compl, h₀]
    exact ae_iff.mp uniform_ae
  · rintro D ⟨B, hB, rfl⟩
    calc
      (∫⁻ ω in Z ⁻¹' B, ENNReal.ofReal (Z ω) ∂P) =
          ∫⁻ x in B, ENNReal.ofReal x ∂P.map Z := by
        rw [← lintegral_indicator (hZ hB), ← lintegral_indicator hB]
        exact (lintegral_map (measurable_weight.indicator hB) hZ).symm
      _ = hitMass B := by rw [h₀, hitMass, withDensity_apply _ hB]
      _ = P ((Z ⁻¹' B) ∩ A) := by
        rw [← h₁, Measure.map_apply hZ hB, Measure.restrict_apply (hZ hB)]

/-- The Boolean tag records occurrence of the event whose posterior is reported. -/
def tag (b : Bool) (x : ℝ) : ℝ × Bool := (x, b)

def success : Set (ℝ × Bool) := {ω | ω.2 = true}

def firstReport (ω : ℝ × Bool) : ℝ := ω.1

def secondReport (ω : ℝ × Bool) : ℝ :=
  if ω.2 = true then upper ω.1 else lower ω.1

def sample : Measure (ℝ × Bool) :=
  hitMass.map (tag true) + missMass.map (tag false)

/-- The joint law specified by the two-arc sampling rule. -/
def target : Measure (ℝ × ℝ) :=
  sample.map (fun ω => (firstReport ω, secondReport ω))

theorem measurable_tag (b : Bool) : Measurable (tag b) :=
  measurable_id.prodMk measurable_const

theorem measurable_success : MeasurableSet success :=
  measurable_snd (measurableSet_singleton true)

theorem measurable_first : Measurable firstReport := measurable_fst

theorem measurable_second : Measurable secondReport := by
  exact Measurable.ite measurable_success
    (continuous_upper.measurable.comp measurable_fst)
    (continuous_lower.measurable.comp measurable_fst)

theorem measurable_pair : Measurable (fun ω => (firstReport ω, secondReport ω)) :=
  measurable_first.prodMk measurable_second

theorem sample_apply {D : Set (ℝ × Bool)} (hD : MeasurableSet D) :
    sample D = hitMass (tag true ⁻¹' D) + missMass (tag false ⁻¹' D) := by
  rw [sample, add_apply, Measure.map_apply (measurable_tag true) hD,
    Measure.map_apply (measurable_tag false) hD]

theorem sample_inter_success {D : Set (ℝ × Bool)} (hD : MeasurableSet D) :
    sample (D ∩ success) = hitMass (tag true ⁻¹' D) := by
  have ht : tag true ⁻¹' (D ∩ success) = tag true ⁻¹' D := by
    ext x
    simp [tag, success]
  have hf : tag false ⁻¹' (D ∩ success) = ∅ := by
    ext x
    simp [tag, success]
  rw [sample_apply (hD.inter measurable_success), ht, hf, measure_empty, add_zero]

/-- Explicit graph formula on every Borel test set. Intersection of the
branches causes their masses to add, including at the endpoints. -/
theorem target_apply {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
    target D = hitMass ((fun x => (x, upper x)) ⁻¹' D) +
      missMass ((fun x => (x, lower x)) ⁻¹' D) := by
  rw [target, Measure.map_apply measurable_pair hD]
  exact sample_apply (measurable_pair hD)

theorem first_law : sample.map firstReport = uniform := by
  ext B hB
  rw [Measure.map_apply measurable_first hB, sample_apply (measurable_first hB)]
  exact mass_sum B hB

instance sample_probability : IsProbabilityMeasure sample := by
  constructor
  have h : sample.map firstReport univ = 1 := by rw [first_law, measure_univ]
  rw [Measure.map_apply measurable_first MeasurableSet.univ, preimage_univ] at h
  exact h

theorem first_success_law : (sample.restrict success).map firstReport = hitMass := by
  ext B hB
  rw [Measure.map_apply measurable_first hB, Measure.restrict_apply (measurable_first hB),
    sample_inter_success (measurable_first hB)]
  rfl

theorem first_posterior :
    IsPosterior sample success (MeasurableSpace.comap firstReport inferInstance) firstReport :=
  posterior_of_maps measurable_first first_law first_success_law

theorem second_posterior_of_invariance
    (hu : hitMass.map upper = hitMass) (hl : missMass.map lower = missMass) :
    IsPosterior sample success (MeasurableSpace.comap secondReport inferInstance) secondReport := by
  apply posterior_of_maps measurable_second
  · ext B hB
    rw [Measure.map_apply measurable_second hB, sample_apply (measurable_second hB)]
    change hitMass (upper ⁻¹' B) + missMass (lower ⁻¹' B) = uniform B
    rw [← Measure.map_apply continuous_upper.measurable hB,
      ← Measure.map_apply continuous_lower.measurable hB, hu, hl, mass_sum B hB]
  · ext B hB
    rw [Measure.map_apply measurable_second hB,
      Measure.restrict_apply (measurable_second hB),
      sample_inter_success (measurable_second hB)]
    change hitMass (upper ⁻¹' B) = hitMass B
    rw [← Measure.map_apply continuous_upper.measurable hB, hu]

theorem target_coherent_of_invariance
    (hu : hitMass.map upper = hitMass) (hl : missMass.map lower = missMass) :
    Coherent target :=
  coherent_of_posteriors (P := sample) (X := firstReport) (Y := secondReport)
    measurable_success first_posterior (second_posterior_of_invariance hu hl)

/-- Both observers recognize the splitting event almost surely under the
sampling measure. The real-valued extensions of the arcs outside the
unit interval have no bearing on this equality. -/
theorem common_event_ae :
    firstReport ⁻¹' commonSet =ᵐ[sample] secondReport ⁻¹' commonSet := by
  filter_upwards [first_posterior.bounded] with ω hω
  change firstReport ω ∈ commonSet ↔ secondReport ω ∈ commonSet
  unfold secondReport
  split
  · exact (upper_common hω).symm
  · exact (lower_common hω).symm

/-- Normalized restriction to a conditioning event. -/
def conditioned {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (K : Set Ω) : Measure Ω :=
  (P K)⁻¹ • P.restrict K

theorem conditioned_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Set Ω} (hk : P K ≠ 0) :
    IsProbabilityMeasure (conditioned P K) := by
  constructor
  rw [conditioned, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hk (measure_ne_top P K)]

/-- Conditioning on an event in an observer's information field preserves
that observer's posterior. -/
theorem IsPosterior.condition {Ω : Type*} {G : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {P : Measure Ω} {A K : Set Ω} {Z : Ω → ℝ}
    (h : IsPosterior P A G Z) (hA : MeasurableSet[m] A) (hK : MeasurableSet[G] K) :
    IsPosterior (conditioned P K) A G Z := by
  refine ⟨h.info, h.observes, ?_, ?_⟩
  · have hb : ∀ᵐ ω ∂P.restrict K, Z ω ∈ Icc (0 : ℝ) 1 :=
      ae_restrict_of_ae h.bounded
    rw [ae_iff] at hb ⊢
    simp only [conditioned, smul_apply, hb, smul_zero]
  · intro D hD
    have hD' : MeasurableSet[m] D := h.info D hD
    have hDK : MeasurableSet[G] (D ∩ K) := by
      let _ : MeasurableSpace Ω := G
      exact MeasurableSet.inter hD hK
    simp only [conditioned, Measure.restrict_smul, lintegral_smul_measure,
      Measure.restrict_restrict hD', h.calibration (D ∩ K) hDK,
      smul_apply, smul_eq_mul, Measure.restrict_apply (hD'.inter hA),
      Set.inter_right_comm D K A]

end Zhu
end




noncomputable section
namespace Zhu

theorem measurable_sub_id (c : ℝ) : Measurable (fun x : ℝ => c - x) :=
  (show Continuous (fun x : ℝ => c - x) from continuous_const.sub continuous_id).measurable

/-- Reflection preserves Lebesgue measure restricted to any closed interval. -/
theorem reflect_interval (a b : ℝ) :
    (volume.restrict (Icc a b)).map (fun x => a + b - x) =
      volume.restrict (Icc a b) := by
  have hr := measurable_sub_id (a + b)
  have hfin : IsFiniteMeasure (volume.restrict (Icc a b)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  apply Measure.ext_of_Iic
  intro s
  have h₁ : (fun x : ℝ => a + b - x) ⁻¹' Iic s ∩ Icc a b =
      Icc (a + b - min b s) b := by
    ext x
    change (a + b - x ≤ s ∧ a ≤ x ∧ x ≤ b) ↔
      a + b - min b s ≤ x ∧ x ≤ b
    constructor
    · rintro ⟨h, hx, hy⟩
      have h' : a + b - x ≤ min b s := le_min (by linarith) h
      exact ⟨by linarith, hy⟩
    · rintro ⟨h, hy⟩
      have h' : a + b - x ≤ min b s := by linarith
      exact ⟨h'.trans (min_le_right _ _), by linarith [h'.trans (min_le_left _ _)], hy⟩
  have h₂ : Iic s ∩ Icc a b = Icc a (min b s) := by
    ext x
    change (x ≤ s ∧ a ≤ x ∧ x ≤ b) ↔ a ≤ x ∧ x ≤ min b s
    exact ⟨fun h => ⟨h.2.1, le_min h.2.2 h.1⟩,
      fun h => ⟨h.2.trans (min_le_right _ _), h.1, h.2.trans (min_le_left _ _)⟩⟩
  rw [Measure.map_apply hr measurableSet_Iic, Measure.restrict_apply (hr measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic, h₁, h₂, Real.volume_Icc, Real.volume_Icc,
    show b - (a + b - min b s) = min b s - a by linarith]

/-- Pairing each point with its reflection computes the weighted interval
mass without passing from nonnegative integrals to signed integrals. -/
theorem twice_hit_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    2 * hitMass (Icc a b) = ENNReal.ofReal (b ^ 2 - a ^ 2) := by
  have hr := measurable_sub_id (a + b)
  have he : (∫⁻ x in Icc a b, ENNReal.ofReal x) =
      ∫⁻ x in Icc a b, ENNReal.ofReal (a + b - x) := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal x ∂((volume.restrict (Icc a b)).map
          (fun x : ℝ => a + b - x)) := by rw [reflect_interval]
      _ = _ := lintegral_map measurable_weight hr
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hc : 0 ≤ a + b := by linarith
  rw [two_mul, hitMass, withDensity_apply _ measurableSet_Icc, uniform,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub]
  calc
    _ = (∫⁻ x in Icc a b, ENNReal.ofReal x) +
        (∫⁻ x in Icc a b, ENNReal.ofReal (a + b - x)) :=
      congrArg (fun z : ℝ≥0∞ => (∫⁻ x in Icc a b, ENNReal.ofReal x) + z) he
    _ = ∫⁻ _ in Icc a b, ENNReal.ofReal (a + b) := by
      rw [← lintegral_add_left measurable_weight]
      apply lintegral_congr_ae
      have hm : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ Icc a b :=
        ae_restrict_mem measurableSet_Icc
      filter_upwards [hm] with x hx
      rw [← ENNReal.ofReal_add (ha.trans hx.1) (show 0 ≤ a + b - x by linarith [hx.2]),
        show x + (a + b - x) = a + b by linarith]
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        ← ENNReal.ofReal_mul hc,
        show (a + b) * (b - a) = b ^ 2 - a ^ 2 by nlinarith]

theorem hit_le_uniform (B : Set ℝ) : hitMass B ≤ uniform B := by
  rw [← mass_sum_measure, add_apply]
  exact le_add_of_nonneg_right zero_le

theorem hit_interval_upper {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    hitMass (Icc (upper s) 1) = hitMass (Icc 0 s) := by
  have he : 2 * hitMass (Icc (upper s) 1) = 2 * hitMass (Icc 0 s) := by
    rw [twice_hit_interval (upper_mem hs).1 (upper_mem hs).2 le_rfl,
      twice_hit_interval le_rfl hs.1 hs.2, upper_sq hs]
    simp
  have hc : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have he' := congrArg (fun z : ℝ≥0∞ => (2 : ℝ≥0∞)⁻¹ * z) he
  simpa only [← mul_assoc, hc, one_mul] using he'

/-- The decreasing upper arc preserves the success-weighted marginal. -/
theorem upper_invariant : hitMass.map upper = hitMass := by
  have hfin : IsFiniteMeasure hitMass :=
    ⟨lt_of_le_of_lt (hit_le_uniform univ) (measure_lt_top uniform univ)⟩
  have hm : ∀ᵐ x ∂hitMass, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact le_antisymm (le_trans (hit_le_uniform _) (le_of_eq (ae_iff.mp uniform_ae)))
      zero_le
  apply Measure.ext_of_Iic
  intro s
  rw [Measure.map_apply continuous_upper.measurable measurableSet_Iic]
  by_cases h₀ : 0 ≤ s
  · by_cases h₁ : s ≤ 1
    · have hs : s ∈ Icc (0 : ℝ) 1 := ⟨h₀, h₁⟩
      calc
        _ = hitMass (Icc (upper s) 1) := by
          apply measure_congr
          filter_upwards [hm] with x hx
          change upper x ≤ s ↔ upper s ≤ x ∧ x ≤ 1
          rw [upper_le_iff hx hs]
          exact ⟨fun h => ⟨h, hx.2⟩, fun h => h.1⟩
        _ = hitMass (Icc 0 s) := hit_interval_upper hs
        _ = hitMass (Iic s) := by
          apply measure_congr
          filter_upwards [hm] with x hx
          change (0 ≤ x ∧ x ≤ s) ↔ x ≤ s
          exact ⟨fun h => h.2, fun h => ⟨hx.1, h⟩⟩
    · have hs : 1 ≤ s := by linarith
      apply measure_congr
      filter_upwards [hm] with x hx
      change upper x ≤ s ↔ x ≤ s
      exact iff_of_true ((upper_mem hx).2.trans hs) (hx.2.trans hs)
  · apply measure_congr
    filter_upwards [hm] with x hx
    change upper x ≤ s ↔ x ≤ s
    exact iff_of_false (fun h => h₀ ((upper_mem hx).1.trans h))
      (fun h => h₀ (hx.1.trans h))

theorem uniform_reflected : uniform.map (fun x => 1 - x) = uniform := by
  simpa only [uniform, zero_add] using reflect_interval 0 1

/-- Reflection exchanges the two branch weights. -/
theorem reflected_hit : hitMass.map (fun x => 1 - x) = missMass := by
  have hr := measurable_sub_id 1
  ext B hB
  rw [Measure.map_apply hr hB, hitMass, withDensity_apply _ (hr hB),
    missMass, withDensity_apply _ hB]
  calc
    _ = ∫⁻ x in B, ENNReal.ofReal (1 - x) ∂(uniform.map (fun x => 1 - x)) := by
      rw [← lintegral_indicator (hr hB), ← lintegral_indicator hB,
        lintegral_map (hr.ennreal_ofReal.indicator hB) hr]
      apply lintegral_congr_ae
      refine Filter.Eventually.of_forall (fun x => ?_)
      classical
      by_cases hx : 1 - x ∈ B
      · have hx' : x ∈ (fun y : ℝ => 1 - y) ⁻¹' B := hx
        simp only [Set.indicator, ite_eq_left hx', ite_eq_left hx, sub_sub_cancel]
      · have hx' : x ∉ (fun y : ℝ => 1 - y) ⁻¹' B := hx
        simp only [Set.indicator, ite_eq_right hx', ite_eq_right hx]
    _ = _ := by rw [uniform_reflected]

/-- On a reflection-invariant set, the success and failure branches have
identical mass. Each has half of the uniform mass of the set. -/
theorem hit_of_reflection {B : Set ℝ} (hB : MeasurableSet B)
    (hr : ∀ x : ℝ, 1 - x ∈ B ↔ x ∈ B) :
    hitMass B = (2 : ℝ≥0∞)⁻¹ * uniform B := by
  have hpre : (fun x : ℝ => 1 - x) ⁻¹' B = B := by
    ext x
    exact hr x
  have hm : missMass B = hitMass B := by
    rw [← reflected_hit, Measure.map_apply (measurable_sub_id 1) hB, hpre]
  have hh : 2 * hitMass B = uniform B := by
    rw [two_mul, ← mass_sum B hB, hm]
  have hc : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [← hh, ← mul_assoc, hc, one_mul]

/-- The conditional model retains prior one half whenever the first
report is restricted to a positive-mass reflection-invariant set. -/
theorem conditioned_prior {B : Set ℝ} (hB : MeasurableSet B)
    (hp : uniform B ≠ 0) (hr : ∀ x : ℝ, 1 - x ∈ B ↔ x ∈ B) :
    conditioned sample (firstReport ⁻¹' B) success = (2 : ℝ≥0∞)⁻¹ := by
  rw [conditioned, smul_apply, smul_eq_mul, Measure.restrict_apply measurable_success,
    inter_comm success, sample_inter_success (measurable_first hB),
    ← Measure.map_apply measurable_first hB, first_law]
  change (uniform B)⁻¹ * hitMass B = (2 : ℝ≥0∞)⁻¹
  rw [hit_of_reflection hB hr, mul_left_comm,
    ENNReal.inv_mul_cancel hp (measure_ne_top uniform B), mul_one]

/-- The original model and the two models witnessing the decomposition
all give the underlying event probability one half. -/
theorem split_priors :
    sample success = (2 : ℝ≥0∞)⁻¹ ∧
    conditioned sample (firstReport ⁻¹' commonSet) success = (2 : ℝ≥0∞)⁻¹ ∧
    conditioned sample (firstReport ⁻¹' commonSetᶜ) success = (2 : ℝ≥0∞)⁻¹ := by
  have hB := isOpen_commonSet.measurableSet
  obtain ⟨hp, hq⟩ := common_mass_positive
  refine ⟨?_, conditioned_prior hB hp reflect_common,
    conditioned_prior hB.compl hq (fun x => not_congr (reflect_common x))⟩
  have he := sample_inter_success (D := univ) MeasurableSet.univ
  have hr : ∀ x : ℝ, 1 - x ∈ (univ : Set ℝ) ↔ x ∈ (univ : Set ℝ) := by
    intro x
    exact iff_of_true (mem_univ _) (mem_univ _)
  rw [univ_inter, preimage_univ, hit_of_reflection MeasurableSet.univ hr,
    measure_univ, mul_one] at he
  exact he

/-- Conjugating the upper arc by reflection gives the lower arc. -/
theorem lower_invariant : missMass.map lower = missMass := by
  have hr := measurable_sub_id 1
  have he : lower ∘ (fun x : ℝ => 1 - x) = (fun x : ℝ => 1 - x) ∘ upper := by
    funext x
    simp only [Function.comp_apply, lower, sub_sub_cancel]
  rw [← reflected_hit, Measure.map_map continuous_lower.measurable hr, he,
    ← Measure.map_map hr continuous_upper.measurable, upper_invariant]

theorem second_posterior :
    IsPosterior sample success (MeasurableSpace.comap secondReport inferInstance) secondReport :=
  second_posterior_of_invariance upper_invariant lower_invariant

theorem target_coherent : Coherent target :=
  target_coherent_of_invariance upper_invariant lower_invariant

/-- Almost-sure equality of the conditioning events gives the same
normalized restriction, allowing each observer to use their own event. -/
theorem conditioned_congr {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K L : Set Ω} (he : K =ᵐ[P] L) :
    conditioned P K = conditioned P L := by
  unfold conditioned
  rw [measure_congr he, Measure.restrict_congr_set he]

def component (B : Set ℝ) : Measure (ℝ × ℝ) :=
  (conditioned sample (firstReport ⁻¹' B)).map
    (fun ω => (firstReport ω, secondReport ω))

theorem component_coherent {B : Set ℝ} (hB : MeasurableSet B)
    (hp : uniform B ≠ 0)
    (he : firstReport ⁻¹' B =ᵐ[sample] secondReport ⁻¹' B) :
    Coherent (component B) := by
  have hk : sample (firstReport ⁻¹' B) ≠ 0 := by
    rw [← Measure.map_apply measurable_first hB, first_law]
    exact hp
  have hprob : IsProbabilityMeasure (conditioned sample (firstReport ⁻¹' B)) :=
    conditioned_probability hk
  have hx := first_posterior.condition (K := firstReport ⁻¹' B)
    measurable_success ⟨B, hB, rfl⟩
  have hy := second_posterior.condition (K := secondReport ⁻¹' B)
    measurable_success ⟨B, hB, rfl⟩
  rw [← conditioned_congr he] at hy
  exact coherent_of_posteriors (P := conditioned sample (firstReport ⁻¹' B))
    (X := firstReport) (Y := secondReport) measurable_success hx hy

theorem target_first {B : Set ℝ} (hB : MeasurableSet B) :
    target (Prod.fst ⁻¹' B) = uniform B := by
  rw [target, Measure.map_apply measurable_pair (measurable_fst hB)]
  change sample (firstReport ⁻¹' B) = uniform B
  rw [← Measure.map_apply measurable_first hB, first_law]

theorem component_apply {B : Set ℝ} (hB : MeasurableSet B)
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
    component B D = (uniform B)⁻¹ * target (D ∩ Prod.fst ⁻¹' B) := by
  have he : (fun ω => (firstReport ω, secondReport ω)) ⁻¹' (D ∩ Prod.fst ⁻¹' B) =
      (fun ω => (firstReport ω, secondReport ω)) ⁻¹' D ∩ firstReport ⁻¹' B := rfl
  rw [component, Measure.map_apply measurable_pair hD, conditioned, smul_apply,
    smul_eq_mul, Measure.restrict_apply (measurable_pair hD),
    ← Measure.map_apply measurable_first hB, first_law, target,
    Measure.map_apply measurable_pair (hD.inter (measurable_fst hB)), he]

theorem uniform_split {B : Set ℝ} (hB : MeasurableSet B) :
    (uniform B).toReal + (uniform Bᶜ).toReal = 1 := by
  have hd : Disjoint B Bᶜ := by
    rw [Set.disjoint_left]
    intro x hx hn
    exact hn hx
  rw [← ENNReal.toReal_add (measure_ne_top uniform B) (measure_ne_top uniform Bᶜ),
    ← measure_union hd hB.compl, union_compl_self, measure_univ, ENNReal.toReal_one]

/-- Total probability for the two normalized restrictions. -/
theorem target_split {B : Set ℝ} (hB : MeasurableSet B)
    (hp : uniform B ≠ 0) (hq : uniform Bᶜ ≠ 0) :
    target = mixture (uniform B).toReal (component B) (component Bᶜ) := by
  have hcomp : 1 - (uniform B).toReal = (uniform Bᶜ).toReal := by
    linarith [uniform_split hB]
  ext D hD
  simp only [mixture, hcomp, ENNReal.ofReal_toReal (measure_ne_top uniform B),
    ENNReal.ofReal_toReal (measure_ne_top uniform Bᶜ), add_apply, smul_apply,
    smul_eq_mul, component_apply hB hD, component_apply hB.compl hD, ← mul_assoc,
    ENNReal.mul_inv_cancel hp (measure_ne_top uniform B),
    ENNReal.mul_inv_cancel hq (measure_ne_top uniform Bᶜ), one_mul]
  exact (measure_inter_add_sdiff D (measurable_fst hB)).symm

/-- Explicit coherent components separated by a Borel event in the first
coordinate. The mixing weight is strictly between zero and one. -/
theorem separated_components :
    ∃ (ν ρ : Measure (ℝ × ℝ)) (t : ℝ) (D : Set (ℝ × ℝ)),
      Coherent ν ∧ Coherent ρ ∧ 0 < t ∧ t < 1 ∧
      target = mixture t ν ρ ∧ MeasurableSet D ∧ ν D = 1 ∧ ρ D = 0 := by
  have hB := isOpen_commonSet.measurableSet
  obtain ⟨hp, hq⟩ := common_mass_positive
  have hc : firstReport ⁻¹' commonSetᶜ =ᵐ[sample] secondReport ⁻¹' commonSetᶜ := by
    filter_upwards [common_event_ae] with ω hω
    change firstReport ω ∈ commonSet ↔ secondReport ω ∈ commonSet at hω
    change firstReport ω ∉ commonSet ↔ secondReport ω ∉ commonSet
    exact not_congr hω
  have ht := ENNReal.toReal_pos hp (measure_ne_top uniform commonSet)
  have ht' := ENNReal.toReal_pos hq (measure_ne_top uniform commonSetᶜ)
  refine ⟨component commonSet, component commonSetᶜ, (uniform commonSet).toReal,
    Prod.fst ⁻¹' commonSet, component_coherent hB hp common_event_ae,
    component_coherent hB.compl hq hc, ht, ?_, target_split hB hp hq,
    measurable_fst hB, ?_, ?_⟩
  · linarith [uniform_split hB]
  · rw [component_apply hB (measurable_fst hB), inter_self, target_first hB,
      ENNReal.inv_mul_cancel hp (measure_ne_top uniform commonSet)]
  · rw [component_apply hB.compl (measurable_fst hB), ← preimage_inter,
      inter_compl_self, preimage_empty, measure_empty, mul_zero]

/-- Zhu's specified law is coherent and fails extremality when the
component marginals and priors are unrestricted. -/
theorem resolution : Coherent target ∧ ¬ Extreme target := by
  refine ⟨target_coherent, ?_⟩
  intro h
  obtain ⟨ν, ρ, t, D, hν, hρ, ht, ht', hm, _, hn, hr⟩ := separated_components
  obtain ⟨he, hf⟩ := h.2 ν ρ t hν hρ ht ht' hm
  have hcontr : (1 : ℝ≥0∞) = 0 := by rw [← hn, ← hr, he, hf]
  exact one_ne_zero hcontr

#print axioms resolution

end Zhu
end



