import Solution
import Mathlib.MeasureTheory.Integral.Layercake

/-! Absolute-moment formulation of Axiom 4 in The Cost of Information. -/
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace FE001

private theorem probReal_le_one {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {s : Set S} : μ.real s ≤ 1 := by
  simp

private theorem event_bound {S : Type*} [MeasurableSpace S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set S} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ totalVariation μ ν := by
  refine le_csSup ?_ ⟨s, hs, rfl⟩
  refine ⟨1, ?_⟩
  rintro x ⟨t, _, rfl⟩
  change |μ.real t - ν.real t| ≤ 1
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans probReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans probReal_le_one⟩

private theorem layer {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {f : S → ℝ} (hf : Measurable f)
    (h : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ) = ∫ t in Ioc (0:ℝ) 1, μ.real {x | t < f x} := by
  have hi : Integrable f μ := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]; exact (h x).2)
  rw [hi.integral_eq_integral_meas_lt (.of_forall fun x => (h x).1)]
  have eq : Ioc (0:ℝ) 1 = Iic 1 ∩ Ioi 0 := by ext; simp [and_comm]
  rw [eq, ← Measure.restrict_restrict measurableSet_Iic]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have he : {x | t < f x} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, notMem_empty, iff_false]
    exact not_lt.mpr ((h x).2.trans (le_of_not_ge ht))
  rw [he, measureReal_empty]

private theorem tv_test {S : Type*} [MeasurableSpace S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : S → ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ totalVariation μ ν := by
  let g (ρ : Measure S) (t : ℝ) := ρ.real {x | t < f x}
  have hi (ρ : Measure S) [IsProbabilityMeasure ρ] :
      IntegrableOn (g ρ) (Ioc 0 1) volume := by
    have hm : Measurable (g ρ) := by
      apply Measurable.ennreal_toReal
      exact Antitone.measurable (fun _ _ hst => measure_mono (fun _ hx => lt_of_le_of_lt hst hx))
    refine (integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne).mono' hm.aestronglyMeasurable ?_
    exact .of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g ρ t from measureReal_nonneg)]
      exact probReal_le_one
  rw [layer μ hf h, layer ν hf h, ← integral_sub (hi μ) (hi ν)]
  refine abs_integral_le_integral_abs.trans ?_
  have hb := integral_mono (μ := volume.restrict (Ioc (0:ℝ) 1))
    (((hi μ).integrable.sub (hi ν).integrable).abs)
    (integrableOn_const (C := totalVariation μ ν) measure_Ioc_lt_top.ne)
    (fun t => event_bound μ ν (measurableSet_lt measurable_const hf))
  simpa only [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one,
    one_smul, Pi.sub_apply] using hb

variable {ι : Type*} [Fintype ι]

def absMoment (X : Experiment ι) (i : ι) (a : ι → ℕ) : ℝ :=
  ∫ s, |rowMonomial (logVector X.law s i) a| ∂(X.law i)

private def negWeight (x : ℝ) := Real.exp x * max (-x) 0

private theorem negWeight_range (x : ℝ) : negWeight x ∈ Icc (0:ℝ) 1 := by
  have hp := Real.exp_pos x
  refine ⟨mul_nonneg hp.le (le_max_right _ _), ?_⟩
  rw [negWeight, ← le_div_iff₀' hp, one_div, ← Real.exp_neg]
  exact max_le (by linarith [Real.add_one_le_exp (-x)]) (Real.exp_pos _).le

private def testLL (i k : ι) (v : ι → ι → ℝ) := negWeight (v i k)

omit [Fintype ι] in
private theorem testLL_meas (i k : ι) : Measurable (testLL i k) := by
  unfold testLL negWeight
  fun_prop

private theorem kl_split (X : Experiment ι) (i k : ι) :
    kl X i k = absMoment X i (oneAt k) - 2 * ∫ v, testLL i k v ∂logLaw X k := by
  let L := fun s => logVector X.law s i k
  have he : (∫ s, max (-L s) 0 ∂X.law i) = ∫ v, testLL i k v ∂logLaw X k := by
    rw [logLaw, integral_map (measurable_logVector X.law).aemeasurable
      (testLL_meas i k).aestronglyMeasurable]
    conv_lhs => rw [← X.withDensity_likelihood i k]
    rw [integral_withDensity_eq_integral_toReal_smul (X.measurable_likelihood i k)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [Experiment.likelihood, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      smul_eq_mul, testLL, negWeight, L]
  have hi : Integrable L (X.law i) := integrable_logRatio X i i k
  have hn : Integrable (fun s => max (-L s) 0) (X.law i) := by
    have hm : Measurable L := X.measurableLog i k
    refine hi.norm.mono' (hm.neg.max measurable_const).aestronglyMeasurable ?_
    exact .of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _)
  simp only [absMoment, rowMonomial_oneAt, ← he, kl]
  rw [← integral_const_mul, ← integral_sub hi.abs (hn.const_mul 2)]
  apply integral_congr_ae
  filter_upwards with s
  change L s = |L s| - 2 * max (-L s) 0
  rcases le_total 0 (L s) with hs | hs
  · rw [abs_of_nonneg hs, max_eq_right (neg_nonpos.mpr hs)]; ring
  · rw [abs_of_nonpos hs, max_eq_left (neg_nonneg.mpr hs)]; ring

variable [Nonempty ι]

/-- Axiom 4 distance, with absolute values inside the moment integrals. -/
def paperDistance (N : ℕ) (X Y : Experiment ι) : ℝ :=
  finiteMax (fun i : ι => totalVariation (logLaw X i) (logLaw Y i)) +
    finiteMax (fun i : ι => finiteMax (fun a : ι → Fin (N + 1) =>
      |absMoment X i (fun k => (a k).val) - absMoment Y i (fun k => (a k).val)|))

theorem absMoment_diff_le_paperDistance (N : ℕ) (X Y : Experiment ι) (i : ι)
    (a : ι → ℕ) (ha : ∀ k, a k ≤ N) :
    |absMoment X i a - absMoment Y i a| ≤ paperDistance N X Y := by
  let b : ι → Fin (N + 1) := fun k => ⟨a k, Nat.lt_succ_of_le (ha k)⟩
  let g (j : ι) (c : ι → Fin (N + 1)) :=
    |absMoment X j (fun k => (c k).val) - absMoment Y j (fun k => (c k).val)|
  have hm : g i b ≤ finiteMax (fun j => finiteMax (g j)) :=
    (le_finiteMax (g i) b).trans (le_finiteMax (fun j => finiteMax (g j)) i)
  have ht : 0 ≤ finiteMax (fun j => totalVariation (logLaw X j) (logLaw Y j)) :=
    (totalVariation_nonneg (logLaw X i) (logLaw Y i)).trans
      (le_finiteMax (fun j => totalVariation (logLaw X j) (logLaw Y j)) i)
  exact hm.trans (le_add_of_nonneg_left ht)

theorem paperDistance_nonneg (N : ℕ) (X Y : Experiment ι) : 0 ≤ paperDistance N X Y := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (abs_nonneg _).trans
    (absMoment_diff_le_paperDistance N X Y i (fun _ => 0) (fun _ => Nat.zero_le N))

theorem kl_diff_paper (N : ℕ) (hN : 0 < N) (X Y : Experiment ι) (i k : ι) :
    |kl X i k - kl Y i k| ≤ 3 * paperDistance N X Y := by
  have ha : ∀ j, oneAt k j ≤ N := by
    intro j
    unfold oneAt
    split
    · exact hN
    · exact Nat.zero_le N
  have hm := absMoment_diff_le_paperDistance N X Y i (oneAt k) ha
  have ht : totalVariation (logLaw X k) (logLaw Y k) ≤ paperDistance N X Y := by
    refine (le_finiteMax (fun j => totalVariation (logLaw X j) (logLaw Y j)) k).trans ?_
    apply le_add_of_nonneg_right
    apply le_of_not_gt
    intro h
    unfold finiteMax at h
    simp only [Finset.sup'_lt_iff] at h
    exact (abs_nonneg _).not_gt (h k (Finset.mem_univ k) (fun _ => 0) (Finset.mem_univ _))
  have hv := (tv_test (logLaw X k) (logLaw Y k) (testLL_meas i k)
    (fun v => negWeight_range (v i k))).trans ht
  rw [kl_split X, kl_split Y]
  rw [abs_le] at hm hv ⊢
  constructor <;> linarith only [hm.1, hm.2, hv.1, hv.2]

def PaperUniformFor (N : ℕ) (C : Experiment ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ X Y, paperDistance N X Y < δ → |C X - C Y| < ε

theorem klCost_paper_bound {β : ι → ι → ℝ}
    (hβ : ∀ i k, i ≠ k → 0 ≤ β i k) (N : ℕ) (hN : 0 < N)
    (X Y : Experiment ι) :
    |klCost β X - klCost β Y| ≤ betaMass β * (3 * paperDistance N X Y) := by
  unfold klCost betaMass
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun k hk => ?_
  have hb := hβ i k (Ne.symm (Finset.mem_erase.mp hk).1)
  rw [← mul_sub, abs_mul, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (kl_diff_paper N hN X Y i k) hb

theorem paperUniform_of_kl {C : Experiment ι → ℝ} {β : ι → ι → ℝ}
    (hβ : ∀ i k, i ≠ k → 0 ≤ β i k)
    (hrep : ∀ X, C X = klCost β X) (N : ℕ) (hN : 0 < N) :
    PaperUniformFor N C := by
  intro ε hε
  have hp : 0 < 3 * betaMass β + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (betaMass_nonneg hβ)) zero_lt_one
  refine ⟨ε / (3 * betaMass β + 1), div_pos hε hp, ?_⟩
  intro X Y hd
  have hsmall := (lt_div_iff₀ hp).mp hd
  have hd0 := paperDistance_nonneg N X Y
  rw [hrep X, hrep Y]
  refine lt_of_le_of_lt (klCost_paper_bound hβ N hN X Y) ?_
  linarith only [hsmall, hd0]

/-- On the full domain, the first absolute-moment order suffices. -/
theorem paper_resolution (C : Experiment ι → ℝ) (hC : CostAxioms C) :
    PaperUniformFor 1 C := by
  obtain ⟨β, hβ, hrep⟩ := hC.kl_representation
  exact paperUniform_of_kl hβ hrep 1 Nat.one_pos

#print axioms paper_resolution
end FE001
end
