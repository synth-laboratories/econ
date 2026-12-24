import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.HausdorffDistance

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FE279

/-!
Section 1: Simplex, Probability Laws, Weak Topology, Support, and Borel Structure
-/

/-- The probability simplex on a finite state space `Θ` as a subset of `Θ → ℝ`. -/
def Simplex (Θ : Type*) [Fintype Θ] : Set (Θ → ℝ) :=
  { p | (∀ θ, 0 ≤ p θ) ∧ ∑ θ, p θ = 1 }

/-- The probability simplex equipped with the relative Euclidean topology. -/
abbrev P (Θ : Type*) [Fintype Θ] := Simplex Θ

/-- Probability measures on a measurable space `X`. -/
abbrev ProbLaw (X : Type*) [MeasurableSpace X] :=
  { μ : Measure X // IsProbabilityMeasure μ }

instance {X : Type*} [MeasurableSpace X] (μ : ProbLaw X) : IsProbabilityMeasure μ.1 := μ.2

/-- The Dirac point mass as a probability law. -/
noncomputable def diracLaw {X : Type*} [MeasurableSpace X] (x : X) : ProbLaw X :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

/-- Pushforward of a probability law along a measurable map. -/
noncomputable def mapLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbLaw X) (f : X → Y) : ProbLaw Y :=
  ⟨μ.1.map f, inferInstance⟩

/-- Closed topological support of a measure. -/
def measSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) : Set X :=
  { x | ∀ U ∈ 𝓝 x, 0 < μ U }

lemma isClosed_measSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) :
    IsClosed (measSupport μ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_compl_iff, measSupport, mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero] at hx
  rcases hx with ⟨U, hU, hμU⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hxV⟩
  refine mem_nhds_iff.mpr ⟨V, ?_, hVopen, hxV⟩
  intro y hyV
  simp only [mem_compl_iff, measSupport, mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero]
  exact ⟨V, hVopen.mem_nhds hyV, le_antisymm ((measure_mono hVU).trans hμU.le) bot_le⟩

lemma measSupport_subset_of_isClosed {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {K : Set X} (hK : IsClosed K) (hμ : μ Kᶜ = 0) :
    measSupport μ ⊆ K := by
  intro x hx
  by_contra hxK
  have hpos := hx Kᶜ (hK.isOpen_compl.mem_nhds hxK)
  rw [hμ] at hpos
  exact lt_irrefl 0 hpos

lemma measSupport_mem_ae {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) :
    measSupport μ ∈ ae μ := by
  rw [mem_ae_iff]
  have hcompl : (measSupport μ)ᶜ = ⋃₀ { U : Set X | IsOpen U ∧ μ U = 0 } := by
    ext x
    simp only [mem_compl_iff, measSupport, mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero,
      mem_sUnion]
    constructor
    · rintro ⟨U, hU, hμU⟩
      rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hxV⟩
      exact ⟨V, ⟨hVopen, le_antisymm ((measure_mono hVU).trans hμU.le) bot_le⟩, hxV⟩
    · rintro ⟨U, ⟨hUopen, hμU⟩, hxU⟩
      exact ⟨U, hUopen.mem_nhds hxU, hμU⟩
  rw [hcompl]
  rcases TopologicalSpace.isOpen_sUnion_countable { U : Set X | IsOpen U ∧ μ U = 0 }
    (fun _ hU => hU.1) with ⟨S, hS_count, hS_sub, hS_eq⟩
  rw [← hS_eq, sUnion_eq_biUnion]
  exact (measure_biUnion_null_iff hS_count).mpr fun U hU => (hS_sub hU).2

section BasicSpaces

variable {Θ : Type*} [Fintype Θ]

lemma convex_simplex : Convex ℝ (Simplex Θ) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun θ => add_nonneg (mul_nonneg ha (hp.1 θ)) (mul_nonneg hb (hq.1 θ)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

lemma isClosed_simplex : IsClosed (Simplex Θ) := by
  have h1 : IsClosed { p : Θ → ℝ | ∀ θ, 0 ≤ p θ } := by
    have : { p : Θ → ℝ | ∀ θ, 0 ≤ p θ } = ⋂ θ, { p : Θ → ℝ | 0 ≤ p θ } := by
      ext p; simp
    rw [this]
    exact isClosed_iInter fun θ => isClosed_le continuous_const (continuous_apply θ)
  have h2 : IsClosed { p : Θ → ℝ | ∑ θ, p θ = 1 } :=
    isClosed_eq (continuous_finsetSum _ fun θ _ => continuous_apply θ) continuous_const
  exact h1.inter h2

lemma mem_Icc_of_mem_simplex {p : Θ → ℝ} (hp : p ∈ Simplex Θ) (θ : Θ) :
    p θ ∈ Icc (0 : ℝ) 1 :=
  ⟨hp.1 θ, hp.2 ▸ Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ θ)⟩

lemma simplex_subset_Icc : Simplex Θ ⊆ Icc (0 : Θ → ℝ) 1 := by
  intro p hp
  exact ⟨fun θ => (mem_Icc_of_mem_simplex hp θ).1, fun θ => (mem_Icc_of_mem_simplex hp θ).2⟩

lemma isCompact_simplex : IsCompact (Simplex Θ) :=
  IsCompact.of_isClosed_subset isCompact_Icc isClosed_simplex simplex_subset_Icc

instance instCompactSpaceP : CompactSpace (P Θ) :=
  isCompact_iff_compactSpace.mp isCompact_simplex

/-- Borel probability laws on `P Θ`. -/
abbrev R (Θ : Type*) [Fintype Θ] := ProbLaw (P Θ)

/-- The weak topology on `R Θ`, induced by integration against all continuous functions `C(P Θ, ℝ)`. -/
instance instTopologicalSpaceR : TopologicalSpace (R Θ) :=
  TopologicalSpace.induced
    (fun (μ : R Θ) (f : C(P Θ, ℝ)) => ∫ q : P Θ, f q ∂μ.1)
    Pi.topologicalSpace

lemma continuous_integral_continuousMap (f : C(P Θ, ℝ)) :
    Continuous (fun μ : R Θ => ∫ q : P Θ, f q ∂μ.1) := by
  let Φ : R Θ → C(P Θ, ℝ) → ℝ := fun μ g => ∫ q : P Θ, g q ∂μ.1
  have hΦ : Continuous Φ := continuous_induced_dom
  exact (continuous_apply f).comp hΦ

/-- Coordinate function on `P Θ` as a continuous map. -/
def coordMap (θ : Θ) : C(P Θ, ℝ) :=
  ⟨fun q => q.1 θ, (continuous_apply θ).comp continuous_subtype_val⟩

/-- Rational polynomial test functions on `P Θ`, indexed by the countable type `List (ℚ × (Θ → ℕ))`. -/
def evalPoly (L : List (ℚ × (Θ → ℕ))) : C(P Θ, ℝ) :=
  (L.map fun t => (t.1 : ℝ) • ∏ θ : Θ, (coordMap θ) ^ (t.2 θ)).sum

lemma evalPoly_nil : evalPoly (Θ := Θ) [] = 0 := rfl

lemma evalPoly_append (L₁ L₂ : List (ℚ × (Θ → ℕ))) :
    evalPoly (L₁ ++ L₂) = evalPoly L₁ + evalPoly L₂ := by
  simp [evalPoly]

lemma evalPoly_smul_rat (r : ℚ) (L : List (ℚ × (Θ → ℕ))) :
    evalPoly (L.map fun t => (r * t.1, t.2)) = (r : ℝ) • evalPoly L := by
  induction L with
  | nil => simp [evalPoly]
  | cons a L ih =>
    simp only [evalPoly, List.map_cons, List.sum_cons, Rat.cast_mul, mul_smul] at ih ⊢
    rw [smul_add, ih]

lemma evalPoly_mul (L₁ L₂ : List (ℚ × (Θ → ℕ))) :
    ∃ L₃ : List (ℚ × (Θ → ℕ)), evalPoly L₃ = evalPoly L₁ * evalPoly L₂ := by
  induction L₁ with
  | nil =>
    exact ⟨[], by simp [evalPoly]⟩
  | cons a L₁ ih =>
    rcases ih with ⟨L_rest, h_rest⟩
    let L_head : List (ℚ × (Θ → ℕ)) :=
      L₂.map fun b => (a.1 * b.1, fun θ => a.2 θ + b.2 θ)
    have h_head : evalPoly L_head =
        ((a.1 : ℝ) • ∏ θ : Θ, (coordMap θ) ^ (a.2 θ)) * evalPoly L₂ := by
      clear h_rest L_rest L₁
      induction L₂ with
      | nil => simp [L_head, evalPoly]
      | cons b L₂ ih₂ =>
        simp only [L_head, evalPoly, List.map_cons, List.sum_cons] at ih₂ ⊢
        rw [mul_add, ← ih₂]
        congr 1
        ext q
        simp only [ContinuousMap.coe_smul, ContinuousMap.coe_mul, Pi.smul_apply, Pi.mul_apply,
          smul_eq_mul, ContinuousMap.prod_apply, ContinuousMap.pow_apply, Rat.cast_mul]
        have hprod : ∏ θ : Θ, (coordMap θ q) ^ (a.2 θ + b.2 θ) =
            (∏ θ : Θ, (coordMap θ q) ^ (a.2 θ)) * (∏ θ : Θ, (coordMap θ q) ^ (b.2 θ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun θ _ => pow_add _ _ _
        rw [hprod]
        ring
    refine ⟨L_head ++ L_rest, ?_⟩
    rw [evalPoly_append, h_head, h_rest]
    simp only [evalPoly, List.map_cons, List.sum_cons, add_mul]

/-- The countable family of rational polynomials is uniformly dense in `C(P Θ, ℝ)`. -/
lemma denseRange_evalPoly : DenseRange (evalPoly (Θ := Θ)) := by
  let S : Set C(P Θ, ℝ) := Set.range (evalPoly (Θ := Θ))
  let K : Set C(P Θ, ℝ) := closure S
  have h0 : (0 : C(P Θ, ℝ)) ∈ S := ⟨[], evalPoly_nil⟩
  have h1 : (1 : C(P Θ, ℝ)) ∈ S := ⟨[(1, fun _ => 0)], by simp [evalPoly]⟩
  have hadd_S : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S := by
    rintro _ ⟨L₁, rfl⟩ _ ⟨L₂, rfl⟩
    exact ⟨L₁ ++ L₂, evalPoly_append L₁ L₂⟩
  have hmul_S : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S := by
    rintro _ ⟨L₁, rfl⟩ _ ⟨L₂, rfl⟩
    exact evalPoly_mul L₁ L₂
  have hsmul_rat : ∀ (r : ℚ), ∀ f ∈ S, (r : ℝ) • f ∈ S := by
    rintro r _ ⟨L, rfl⟩
    exact ⟨L.map fun t => (r * t.1, t.2), evalPoly_smul_rat r L⟩
  have hadd_K : ∀ f ∈ K, ∀ g ∈ K, f + g ∈ K := by
    intro f hf g hg
    have hmem : (f, g) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hf, hg⟩
    have hmap := image_closure_subset_closure_image (f := fun p : C(P Θ, ℝ) × C(P Θ, ℝ) => p.1 + p.2)
      continuous_add (s := S ×ˢ S)
    have himg : f + g ∈ (fun p : C(P Θ, ℝ) × C(P Θ, ℝ) => p.1 + p.2) '' closure (S ×ˢ S) :=
      ⟨(f, g), hmem, rfl⟩
    refine closure_mono (fun y hy => ?_) (hmap himg)
    rcases hy with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hadd_S u hu v hv
  have hmul_K : ∀ f ∈ K, ∀ g ∈ K, f * g ∈ K := by
    intro f hf g hg
    have hmem : (f, g) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hf, hg⟩
    have hmap := image_closure_subset_closure_image (f := fun p : C(P Θ, ℝ) × C(P Θ, ℝ) => p.1 * p.2)
      continuous_mul (s := S ×ˢ S)
    have himg : f * g ∈ (fun p : C(P Θ, ℝ) × C(P Θ, ℝ) => p.1 * p.2) '' closure (S ×ˢ S) :=
      ⟨(f, g), hmem, rfl⟩
    refine closure_mono (fun y hy => ?_) (hmap himg)
    rcases hy with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hmul_S u hu v hv
  have hsmul_K : ∀ (c : ℝ), ∀ f ∈ K, c • f ∈ K := by
    intro c f hf
    have hrat_dense : Dense (Set.range (Rat.cast : ℚ → ℝ)) := Rat.denseRange_cast
    have hc : c ∈ closure (Set.range (Rat.cast : ℚ → ℝ)) := hrat_dense c
    have hmem : (c, f) ∈ closure ((Set.range (Rat.cast : ℚ → ℝ)) ×ˢ S) := by
      rw [closure_prod_eq]; exact ⟨hc, hf⟩
    have hmap := image_closure_subset_closure_image (f := fun p : ℝ × C(P Θ, ℝ) => p.1 • p.2)
      continuous_smul (s := (Set.range (Rat.cast : ℚ → ℝ)) ×ˢ S)
    have himg : c • f ∈ (fun p : ℝ × C(P Θ, ℝ) => p.1 • p.2) ''
        closure ((Set.range (Rat.cast : ℚ → ℝ)) ×ˢ S) := ⟨(c, f), hmem, rfl⟩
    refine closure_mono (fun y hy => ?_) (hmap himg)
    rcases hy with ⟨⟨_, u⟩, ⟨⟨r, rfl⟩, hu⟩, rfl⟩
    exact hsmul_rat r u hu
  let A : Subalgebra ℝ C(P Θ, ℝ) :=
    { carrier := K
      mul_mem' := fun {f g} hf hg => hmul_K f hf g hg
      one_mem' := subset_closure h1
      add_mem' := fun {f g} hf hg => hadd_K f hf g hg
      zero_mem' := subset_closure h0
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact hsmul_K r 1 (subset_closure h1) }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : ∃ θ : Θ, x.1 θ ≠ y.1 θ := by
      by_contra h
      push Not at h
      exact hxy (Subtype.ext (funext h))
    rcases hne with ⟨θ, hθ⟩
    classical
    have hcoord_mem : coordMap θ ∈ A := by
      apply subset_closure
      refine ⟨[(1, fun i => if i = θ then 1 else 0)], ?_⟩
      ext q
      simp only [evalPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Rat.cast_one, one_smul, ContinuousMap.prod_apply, ContinuousMap.pow_apply]
      have hprod : ∏ i : Θ, (coordMap i q) ^ (if i = θ then 1 else 0) = coordMap θ q := by
        rw [Finset.prod_eq_single θ]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ θ) h
      exact hprod
    exact ⟨coordMap θ, ⟨coordMap θ, hcoord_mem, rfl⟩, hθ⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  intro f
  have hf : f ∈ (A.topologicalClosure : Set C(P Θ, ℝ)) := by rw [htop]; trivial
  rw [Subalgebra.topologicalClosure_coe] at hf
  simpa [A, K, closure_closure] using hf

/-- The countable-coordinate evaluation map `R Θ → (List (ℚ × (Θ → ℕ)) → ℝ)`. -/
def evalCountable (μ : R Θ) (L : List (ℚ × (Θ → ℕ))) : ℝ :=
  ∫ q : P Θ, evalPoly L q ∂μ.1

lemma isInducing_evalCountable : IsInducing (evalCountable (Θ := Θ)) := by
  rw [isInducing_iff_nhds]
  intro μ
  apply le_antisymm
  · rw [← tendsto_iff_comap, tendsto_pi_nhds]
    intro L
    exact (continuous_integral_continuousMap (evalPoly L)).continuousAt
  · have hnhds : 𝓝 μ = comap (fun (ν : R Θ) (f : C(P Θ, ℝ)) => ∫ q : P Θ, f q ∂ν.1)
        (𝓝 (fun f : C(P Θ, ℝ) => ∫ q : P Θ, f q ∂μ.1)) := nhds_induced _ _
    rw [hnhds, ← tendsto_iff_comap, tendsto_pi_nhds]
    intro f
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    rcases Metric.denseRange_iff.mp (denseRange_evalPoly (Θ := Θ)) f (ε / 3) hε3 with ⟨L, hL⟩
    have hball : { ν : R Θ | dist (evalCountable ν L) (evalCountable μ L) < ε / 3 } ∈
        comap (evalCountable (Θ := Θ)) (𝓝 (evalCountable μ)) := by
      refine mem_comap.mpr ⟨(fun g : List (ℚ × (Θ → ℕ)) → ℝ => g L) ⁻¹'
        Metric.ball (evalCountable μ L) (ε / 3), ?_, fun _ h => h⟩
      exact (continuous_apply L).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε3)
    filter_upwards [hball] with ν hν
    have hbound : ∀ (ρ : R Θ), |∫ q : P Θ, f q ∂ρ.1 - ∫ q : P Θ, evalPoly L q ∂ρ.1| ≤ ε / 3 := by
      intro ρ
      have hf_int : Integrable (fun q : P Θ => f q) ρ.1 :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hL_int : Integrable (fun q : P Θ => evalPoly L q) ρ.1 :=
        (evalPoly L).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hf_int hL_int]
      have habs : |∫ q : P Θ, (f q - evalPoly L q) ∂ρ.1| ≤
          ∫ q : P Θ, |f q - evalPoly L q| ∂ρ.1 := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun q : P Θ => f q - evalPoly L q)
      refine habs.trans ?_
      have hpt : ∀ q : P Θ, |f q - evalPoly L q| ≤ ε / 3 := by
        intro q
        have h1 : dist (f q) (evalPoly L q) ≤ dist f (evalPoly L) :=
          ContinuousMap.dist_apply_le_dist q
        rw [Real.dist_eq] at h1
        exact h1.trans hL.le
      have hmono := integral_mono (hf_int.sub hL_int).abs (integrable_const (ε / 3)) hpt
      simpa using hmono
    rw [Real.dist_eq] at hν ⊢
    have h1 := hbound ν
    have h2 := hbound μ
    have htri : |∫ q : P Θ, f q ∂ν.1 - ∫ q : P Θ, f q ∂μ.1| ≤
        |∫ q : P Θ, f q ∂ν.1 - ∫ q : P Θ, evalPoly L q ∂ν.1| +
        |evalCountable ν L - evalCountable μ L| +
        |∫ q : P Θ, f q ∂μ.1 - ∫ q : P Θ, evalPoly L q ∂μ.1| := by
      calc |∫ q : P Θ, f q ∂ν.1 - ∫ q : P Θ, f q ∂μ.1|
          = |(∫ q : P Θ, f q ∂ν.1 - evalCountable ν L) + (evalCountable ν L - evalCountable μ L) -
              (∫ q : P Θ, f q ∂μ.1 - evalCountable μ L)| := by ring_nf
        _ ≤ |(∫ q : P Θ, f q ∂ν.1 - evalCountable ν L) + (evalCountable ν L - evalCountable μ L)| +
              |∫ q : P Θ, f q ∂μ.1 - evalCountable μ L| := abs_sub _ _
        _ ≤ |∫ q : P Θ, f q ∂ν.1 - evalCountable ν L| + |evalCountable ν L - evalCountable μ L| +
              |∫ q : P Θ, f q ∂μ.1 - evalCountable μ L| := by linarith [abs_add_le (∫ q : P Θ, f q ∂ν.1 - evalCountable ν L) (evalCountable ν L - evalCountable μ L)]
    linarith

instance instSecondCountableTopologyR : SecondCountableTopology (R Θ) :=
  isInducing_evalCountable.secondCountableTopology

/-- Decreasing continuous approximation `max(0, 1 - (n+1) dist(q, K))` of the indicator of a closed set `K`. -/
def approxClosed (K : Set (P Θ)) (n : ℕ) : C(P Θ, ℝ) :=
  ⟨fun q => max (0 : ℝ) (1 - ((n : ℝ) + 1) * Metric.infDist q K),
    continuous_const.max
      (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K)))⟩

lemma tendsto_integral_approxClosed (μ : R Θ) {K : Set (P Θ)} (hK : IsClosed K) (hKne : K.Nonempty) :
    Tendsto (fun n : ℕ => ∫ q : P Θ, approxClosed K n q ∂μ.1) atTop (𝓝 (μ.1.real K)) := by
  have h_ind : ∫ q : P Θ, K.indicator (1 : P Θ → ℝ) q ∂μ.1 = μ.1.real K := by
    rw [integral_indicator_one hK.measurableSet]
  rw [← h_ind]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (approxClosed K n).continuous.aestronglyMeasurable)
    (integrable_const (1 : ℝ)) (fun n => ae_of_all _ fun q => ?_) (ae_of_all _ fun q => ?_)
  · dsimp only [approxClosed, ContinuousMap.coe_mk]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    refine max_le zero_le_one ?_
    have hnn : 0 ≤ ((n : ℝ) + 1) * Metric.infDist q K :=
      mul_nonneg (by positivity) Metric.infDist_nonneg
    linarith
  · by_cases hq : q ∈ K
    · simp only [approxClosed, ContinuousMap.coe_mk, Set.indicator_of_mem hq, Pi.one_apply]
      have hd : Metric.infDist q K = 0 := (hK.mem_iff_infDist_zero hKne).mp hq
      simp [hd]
    · simp only [approxClosed, ContinuousMap.coe_mk, Set.indicator_of_notMem hq]
      have hd_pos : 0 < Metric.infDist q K :=
        lt_of_le_of_ne Metric.infDist_nonneg
          (Ne.symm (mt (hK.mem_iff_infDist_zero hKne).mpr hq))
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist q K)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      apply max_eq_left
      have h1 : 1 / Metric.infDist q K < (n : ℝ) + 1 := by
        have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have h2 : 1 < ((n : ℝ) + 1) * Metric.infDist q K := (div_lt_iff₀ hd_pos).mp h1
      linarith

lemma eq_of_forall_integral_continuous_eq {μ ν : R Θ}
    (h : ∀ f : C(P Θ, ℝ), ∫ q : P Θ, f q ∂μ.1 = ∫ q : P Θ, f q ∂ν.1) : μ = ν := by
  apply Subtype.ext
  have hclosed : ∀ K : Set (P Θ), IsClosed K → μ.1 K = ν.1 K := by
    intro K hK
    by_cases hKne : K.Nonempty
    · have h1 := tendsto_integral_approxClosed μ hK hKne
      have h2 := tendsto_integral_approxClosed ν hK hKne
      have heq_seq : (fun n => ∫ q : P Θ, approxClosed K n q ∂μ.1) =
          (fun n => ∫ q : P Θ, approxClosed K n q ∂ν.1) :=
        funext fun n => h (approxClosed K n)
      rw [heq_seq] at h1
      have hreal : μ.1.real K = ν.1.real K := tendsto_nhds_unique h1 h2
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ.1 K),
        ← ENNReal.ofReal_toReal (measure_ne_top ν.1 K)]
      exact congrArg ENNReal.ofReal hreal
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne]; simp
  refine Measure.ext_of_generateFrom_of_iUnion (C := { K : Set (P Θ) | IsClosed K })
    (B := fun _ : ℕ => Set.univ) ?_ isPiSystem_isClosed (Set.iUnion_const Set.univ)
    (fun _ => isClosed_univ) (fun _ => measure_ne_top _ _) (fun K hK => hclosed K hK)
  rw [BorelSpace.measurable_eq (α := P Θ), borel_eq_generateFrom_isClosed]

lemma injective_evalCountable : Function.Injective (evalCountable (Θ := Θ)) := by
  intro μ ν hμν
  apply eq_of_forall_integral_continuous_eq
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  rcases Metric.denseRange_iff.mp (denseRange_evalPoly (Θ := Θ)) f (ε / 2) hε2 with ⟨L, hL⟩
  have heqL : ∫ q : P Θ, evalPoly L q ∂μ.1 = ∫ q : P Θ, evalPoly L q ∂ν.1 := congrFun hμν L
  have hbound : ∀ (ρ : R Θ), |∫ q : P Θ, f q ∂ρ.1 - ∫ q : P Θ, evalPoly L q ∂ρ.1| ≤ ε / 2 := by
    intro ρ
    have hf_int : Integrable (fun q : P Θ => f q) ρ.1 :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hL_int : Integrable (fun q : P Θ => evalPoly L q) ρ.1 :=
      (evalPoly L).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hf_int hL_int]
    have habs : |∫ q : P Θ, (f q - evalPoly L q) ∂ρ.1| ≤
        ∫ q : P Θ, |f q - evalPoly L q| ∂ρ.1 := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun q : P Θ => f q - evalPoly L q)
    refine habs.trans ?_
    have hpt : ∀ q : P Θ, |f q - evalPoly L q| ≤ ε / 2 := by
      intro q
      have h1 : dist (f q) (evalPoly L q) ≤ dist f (evalPoly L) :=
        ContinuousMap.dist_apply_le_dist q
      rw [Real.dist_eq] at h1
      exact h1.trans hL.le
    have hmono := integral_mono (hf_int.sub hL_int).abs (integrable_const (ε / 2)) hpt
    simpa using hmono
  rw [Real.dist_eq]
  have h1 := hbound μ
  have h2 := hbound ν
  have htri : |∫ q : P Θ, f q ∂μ.1 - ∫ q : P Θ, f q ∂ν.1| ≤
      |∫ q : P Θ, f q ∂μ.1 - ∫ q : P Θ, evalPoly L q ∂μ.1| +
      |∫ q : P Θ, f q ∂ν.1 - ∫ q : P Θ, evalPoly L q ∂ν.1| := by
    calc |∫ q : P Θ, f q ∂μ.1 - ∫ q : P Θ, f q ∂ν.1|
        = |(∫ q : P Θ, f q ∂μ.1 - ∫ q : P Θ, evalPoly L q ∂μ.1) -
            (∫ q : P Θ, f q ∂ν.1 - ∫ q : P Θ, evalPoly L q ∂ν.1)| := by rw [heqL]; ring_nf
      _ ≤ _ := abs_sub _ _
  linarith

lemma isEmbedding_evalCountable : IsEmbedding (evalCountable (Θ := Θ)) :=
  ⟨isInducing_evalCountable, injective_evalCountable⟩

instance instT2SpaceR : T2Space (R Θ) :=
  isEmbedding_evalCountable.t2Space

lemma measurable_integral_continuousMap (f : C(P Θ, ℝ)) :
    Measurable (fun μ : R Θ => ∫ q : P Θ, f q ∂μ.1) := by
  let C : ℝ := ‖f‖
  have hnn : ∀ q : P Θ, 0 ≤ f q + C := by
    intro q
    have h : |f q| ≤ C := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f q
    linarith [(abs_le.mp h).1]
  have h_eq : (fun μ : R Θ => ∫ q : P Θ, f q ∂μ.1) =
      fun μ : R Θ => (∫⁻ q : P Θ, ENNReal.ofReal (f q + C) ∂μ.1).toReal - C := by
    funext μ
    have hf_int : Integrable (fun q : P Θ => f q) μ.1 :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : ∫ q : P Θ, (f q + C) ∂μ.1 = (∫ q : P Θ, f q ∂μ.1) + C := by
      rw [integral_add hf_int (integrable_const C)]; simp
    have h2 : ∫ q : P Θ, (f q + C) ∂μ.1 =
        (∫⁻ q : P Θ, ENNReal.ofReal (f q + C) ∂μ.1).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn)
        (f.continuous.add continuous_const).aestronglyMeasurable
    linarith
  rw [h_eq]
  have hmeas_g : Measurable (fun q : P Θ => ENNReal.ofReal (f q + C)) :=
    ENNReal.measurable_ofReal.comp (f.continuous.add continuous_const).measurable
  exact (ENNReal.measurable_toReal.comp
    ((Measure.measurable_lintegral hmeas_g).comp measurable_subtype_coe)).sub measurable_const

lemma borel_le_giry_R : borel (R Θ) ≤ (inferInstance : MeasurableSpace (R Θ)) := by
  rw [borel]
  refine MeasurableSpace.generateFrom_le fun U hU => ?_
  rcases isInducing_evalCountable.isOpen_iff.mp hU with ⟨V, hV, rfl⟩
  have hmeas_eval : Measurable (evalCountable (Θ := Θ)) :=
    Measurable.of_eval fun L => measurable_integral_continuousMap (evalPoly L)
  exact hV.measurableSet.preimage hmeas_eval

lemma giry_le_borel_R : (inferInstance : MeasurableSpace (R Θ)) ≤ borel (R Θ) := by
  let mB : MeasurableSpace (R Θ) := borel (R Θ)
  have h_opens : @OpensMeasurableSpace (R Θ) _ mB := ⟨le_rfl⟩
  have h_val : @Measurable (R Θ) (Measure (P Θ)) mB _ Subtype.val := by
    refine @Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (R Θ) (P Θ) mB _
      Subtype.val (fun ρ => ρ.2) { K : Set (P Θ) | IsClosed K } ?_ isPiSystem_isClosed ?_
    · rw [BorelSpace.measurable_eq (α := P Θ), borel_eq_generateFrom_isClosed]
    · intro K hK
      by_cases hKne : K.Nonempty
      · have hmeas_real : @Measurable (R Θ) ℝ mB _ (fun ρ : R Θ => ρ.1.real K) := by
          let _ : MeasurableSpace (R Θ) := mB
          have _ : OpensMeasurableSpace (R Θ) := h_opens
          refine measurable_of_tendsto_metrizable
            (f := fun n (ρ : R Θ) => ∫ q : P Θ, approxClosed K n q ∂ρ.1)
            (g := fun ρ : R Θ => ρ.1.real K) ?_ ?_
          · intro n
            exact (continuous_integral_continuousMap (approxClosed K n)).measurable
          · exact tendsto_pi_nhds.mpr fun ρ => tendsto_integral_approxClosed ρ hK hKne
        have h_eq : (fun ρ : R Θ => ρ.1 K) = fun ρ : R Θ => ENNReal.ofReal (ρ.1.real K) := by
          funext ρ
          exact (ENNReal.ofReal_toReal (measure_ne_top ρ.1 K)).symm
        rw [h_eq]
        exact ENNReal.measurable_ofReal.comp hmeas_real
      · have hKemp : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
        subst hKemp
        simp only [measure_empty]
        let _ : MeasurableSpace (R Θ) := mB
        exact measurable_const
  exact MeasurableSpace.comap_le_iff_le_map.mpr h_val

/-- The Giry sigma-algebra on `R Θ` equals the Borel sigma-algebra of the weak topology. -/
instance instBorelSpaceR : BorelSpace (R Θ) :=
  ⟨le_antisymm giry_le_borel_R borel_le_giry_R⟩

/-- The set of Dirac point masses in `R Θ`. -/
def T (Θ : Type*) [Fintype Θ] : Set (R Θ) :=
  Set.range (diracLaw : P Θ → R Θ)

/-!
Section 2: Barycenter, Support, `hFun`, and the Benchmark Cost `M`
-/

lemma integrable_coord (π : R Θ) (θ : Θ) :
    Integrable (fun q : P Θ => q.1 θ) π.1 :=
  (coordMap θ).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The mean belief (barycenter) of a law `π ∈ R Θ`. -/
noncomputable def bary (π : R Θ) : P Θ :=
  ⟨fun θ => ∫ q : P Θ, q.1 θ ∂π.1,
    ⟨fun θ => integral_nonneg fun q => q.2.1 θ, by
      rw [← integral_finsetSum _ fun θ _ => integrable_coord π θ]
      have hsum : (fun q : P Θ => ∑ θ : Θ, q.1 θ) = fun _ => (1 : ℝ) := by
        funext q; exact q.2.2
      rw [hsum, integral_const]
      simp⟩⟩

lemma bary_apply (π : R Θ) (θ : Θ) :
    (bary π).1 θ = ∫ q : P Θ, q.1 θ ∂π.1 := rfl

lemma continuous_bary : Continuous (bary (Θ := Θ)) := by
  refine Continuous.subtype_mk (continuous_pi fun θ => ?_) _
  exact continuous_integral_continuousMap (coordMap θ)

lemma measurable_bary : Measurable (bary (Θ := Θ)) :=
  continuous_bary.measurable

lemma bary_diracLaw (p : P Θ) : bary (diracLaw p) = p := by
  apply Subtype.ext
  funext θ
  rw [bary_apply, diracLaw, integral_dirac]

/-- The support of a belief `p ∈ P Θ` (set of states with strictly positive probability). -/
noncomputable def suppP (p : P Θ) : Finset Θ := by
  classical exact Finset.univ.filter (fun θ => 0 < p.1 θ)

lemma mem_suppP {p : P Θ} {θ : Θ} : θ ∈ suppP p ↔ 0 < p.1 θ := by
  classical simp [suppP]

lemma notMem_suppP_iff {p : P Θ} {θ : Θ} : θ ∉ suppP p ↔ p.1 θ = 0 := by
  rw [mem_suppP]
  constructor
  · intro h; exact le_antisymm (not_lt.mp h) (p.2.1 θ)
  · intro h; linarith

lemma suppP_nonempty (p : P Θ) : (suppP p).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ θ : Θ, p.1 θ = 0 := fun θ => notMem_suppP_iff.mp (h ▸ Finset.notMem_empty θ)
  have hsum : ∑ θ : Θ, p.1 θ = 0 := Finset.sum_eq_zero fun θ _ => hzero θ
  linarith [p.2.2]

lemma sum_suppP_eq_one (p : P Θ) : ∑ θ ∈ suppP p, p.1 θ = 1 := by
  rw [← p.2.2]
  exact Finset.sum_subset (Finset.subset_univ _) fun θ _ hθ => notMem_suppP_iff.mp hθ

/-- The pointwise integrand `h_p(q) = 1 - min_{θ ∈ supp(p)} q(θ) / p(θ)`. -/
noncomputable def hFun (p : P Θ) (q : Θ → ℝ) : ℝ :=
  1 - (suppP p).inf' (suppP_nonempty p) (fun θ => q θ / p.1 θ)

lemma inf'_ratio_nonneg (p q : P Θ) :
    0 ≤ (suppP p).inf' (suppP_nonempty p) (fun θ => q.1 θ / p.1 θ) := by
  rw [Finset.le_inf'_iff]
  intro θ hθ
  exact div_nonneg (q.2.1 θ) (le_of_lt (mem_suppP.mp hθ))

lemma inf'_ratio_le_one (p q : P Θ) :
    (suppP p).inf' (suppP_nonempty p) (fun θ => q.1 θ / p.1 θ) ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h_gt : ∀ θ ∈ suppP p, p.1 θ < q.1 θ := by
    intro θ hθ
    have h1 : 1 < q.1 θ / p.1 θ :=
      lt_of_lt_of_le hlt (Finset.inf'_le (fun i => q.1 i / p.1 i) hθ)
    exact (one_lt_div (mem_suppP.mp hθ)).mp h1
  have hsum_lt : ∑ θ ∈ suppP p, p.1 θ < ∑ θ ∈ suppP p, q.1 θ :=
    Finset.sum_lt_sum_of_nonempty (suppP_nonempty p) h_gt
  have hsum_le : ∑ θ ∈ suppP p, q.1 θ ≤ ∑ θ : Θ, q.1 θ :=
    Finset.sum_le_univ_sum_of_nonneg fun θ => q.2.1 θ
  linarith [sum_suppP_eq_one p, q.2.2]

lemma hFun_nonneg (p q : P Θ) : 0 ≤ hFun p q.1 := by
  unfold hFun; linarith [inf'_ratio_le_one p q]

lemma hFun_le_one (p q : P Θ) : hFun p q.1 ≤ 1 := by
  unfold hFun; linarith [inf'_ratio_nonneg p q]

lemma hFun_self (p : P Θ) : hFun p p.1 = 0 := by
  unfold hFun
  have h1 : (suppP p).inf' (suppP_nonempty p) (fun θ => p.1 θ / p.1 θ) = 1 := by
    apply le_antisymm (inf'_ratio_le_one p p)
    rw [Finset.le_inf'_iff]
    intro θ hθ
    rw [div_self (ne_of_gt (mem_suppP.mp hθ))]
  linarith

lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have h_eq : (fun x => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (fun i => f i x)) =
        fun x => min (f a x) (t.inf' ht (fun i => f i x)) := by
      funext x
      exact Finset.inf'_cons (f := fun i => f i x) ht
    rw [h_eq]
    exact (hf a (Finset.mem_cons_self a t)).min
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

lemma continuous_hFun (p : P Θ) : Continuous (hFun p) := by
  unfold hFun
  refine continuous_const.sub (continuous_finset_inf' (suppP_nonempty p) fun θ _ => ?_)
  exact (continuous_apply (A := fun _ : Θ => ℝ) θ).div_const (p.1 θ)

lemma convexOn_hFun (p : P Θ) : ConvexOn ℝ (Simplex Θ) (hFun p) := by
  refine ⟨convex_simplex, fun x _ y _ a b ha hb hab => ?_⟩
  unfold hFun
  simp only [smul_eq_mul]
  have hinf :
      a * (suppP p).inf' (suppP_nonempty p) (fun θ => x θ / p.1 θ) +
      b * (suppP p).inf' (suppP_nonempty p) (fun θ => y θ / p.1 θ) ≤
      (suppP p).inf' (suppP_nonempty p) (fun θ => (a • x + b • y) θ / p.1 θ) := by
    rw [Finset.le_inf'_iff]
    intro θ hθ
    have h1 : (suppP p).inf' (suppP_nonempty p) (fun i => x i / p.1 i) ≤ x θ / p.1 θ :=
      Finset.inf'_le (fun i => x i / p.1 i) hθ
    have h2 : (suppP p).inf' (suppP_nonempty p) (fun i => y i / p.1 i) ≤ y θ / p.1 θ :=
      Finset.inf'_le (fun i => y i / p.1 i) hθ
    have h3 : (a • x + b • y) θ / p.1 θ = a * (x θ / p.1 θ) + b * (y θ / p.1 θ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h3]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  nlinarith

lemma integrable_hFun (p : P Θ) (π : R Θ) :
    Integrable (fun q : P Θ => hFun p q.1) π.1 := by
  have hcont : Continuous (fun q : P Θ => hFun p q.1) :=
    (continuous_hFun p).comp continuous_subtype_val
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The benchmark cost `M(π) = ∫ h_{b(π)}(q) dπ(q)`. -/
noncomputable def M (π : R Θ) : ℝ :=
  ∫ q : P Θ, hFun (bary π) q.1 ∂π.1

lemma M_nonneg (π : R Θ) : 0 ≤ M π :=
  integral_nonneg fun q => hFun_nonneg (bary π) q

lemma M_le_one (π : R Θ) : M π ≤ 1 := by
  have h := integral_mono (integrable_hFun (bary π) π) (integrable_const (1 : ℝ))
    (fun q => hFun_le_one (bary π) q)
  simpa [M] using h

lemma M_diracLaw (p : P Θ) : M (diracLaw p) = 0 := by
  unfold M
  rw [bary_diracLaw, diracLaw, integral_dirac, hFun_self]

/-!
Section 3: Two-Round Sequential Operator `Ψ` and Face Confinement
-/

/-- First-round belief law `α_Λ = b_# Λ`. -/
noncomputable def alpha (Λ : ProbLaw (R Θ)) : R Θ :=
  mapLaw Λ (bary (Θ := Θ))

/-- Terminal mixture law `β_Λ = ∫ ρ dΛ(ρ)`. -/
noncomputable def beta (Λ : ProbLaw (R Θ)) : R Θ :=
  ⟨Λ.1.bind (fun ρ : R Θ => ρ.1), by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ measurable_subtype_coe.aemeasurable]
    simp⟩

lemma integral_beta_of_nonneg_bounded (Λ : ProbLaw (R Θ)) {f : P Θ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ q, 0 ≤ f q) {C : ℝ} (hf_le : ∀ q, f q ≤ C) :
    ∫ q, f q ∂(beta Λ).1 = ∫ ρ, (∫ q, f q ∂ρ.1) ∂Λ.1 := by
  have h1 : ∫ q, f q ∂(beta Λ).1 = (∫⁻ q, ENNReal.ofReal (f q) ∂(beta Λ).1).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_meas.aestronglyMeasurable
  rw [h1]
  have hbind : ∫⁻ q, ENNReal.ofReal (f q) ∂(beta Λ).1 =
      ∫⁻ ρ, (∫⁻ q, ENNReal.ofReal (f q) ∂ρ.1) ∂Λ.1 :=
    Measure.lintegral_bind measurable_subtype_coe.aemeasurable
      (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable
  rw [hbind]
  have h_fin : ∀ ρ : R Θ, ∫⁻ q, ENNReal.ofReal (f q) ∂ρ.1 < ∞ := by
    intro ρ
    calc ∫⁻ q, ENNReal.ofReal (f q) ∂ρ.1
        ≤ ∫⁻ _, ENNReal.ofReal C ∂ρ.1 :=
          lintegral_mono fun q => ENNReal.ofReal_le_ofReal (hf_le q)
      _ = ENNReal.ofReal C := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  have h_lmeas : Measurable (fun ρ : R Θ => ∫⁻ q, ENNReal.ofReal (f q) ∂ρ.1) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf_meas)).comp
      measurable_subtype_coe
  rw [← integral_toReal h_lmeas.aemeasurable (ae_of_all _ h_fin)]
  refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_meas.aestronglyMeasurable).symm

lemma integrable_inner_integral_of_nonneg_bounded (Λ : ProbLaw (R Θ)) {f : P Θ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ q, 0 ≤ f q) {C : ℝ} (hf_le : ∀ q, f q ≤ C) :
    Integrable (fun ρ : R Θ => ∫ q, f q ∂ρ.1) Λ.1 := by
  have h_lmeas : Measurable (fun ρ : R Θ => ∫⁻ q, ENNReal.ofReal (f q) ∂ρ.1) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf_meas)).comp
      measurable_subtype_coe
  have h_eq : (fun ρ : R Θ => ∫ q, f q ∂ρ.1) =
      fun ρ : R Θ => (∫⁻ q, ENNReal.ofReal (f q) ∂ρ.1).toReal := by
    funext ρ
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_meas.aestronglyMeasurable
  rw [h_eq]
  refine Integrable.of_bound (ENNReal.measurable_toReal.comp h_lmeas).aestronglyMeasurable (max C 0)
    (ae_of_all _ fun ρ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have h_le : ∫⁻ q, ENNReal.ofReal (f q) ∂ρ.1 ≤ ENNReal.ofReal (max C 0) := by
    calc ∫⁻ q, ENNReal.ofReal (f q) ∂ρ.1
        ≤ ∫⁻ _, ENNReal.ofReal (max C 0) ∂ρ.1 :=
          lintegral_mono fun q => ENNReal.ofReal_le_ofReal ((hf_le q).trans (le_max_left C 0))
      _ = ENNReal.ofReal (max C 0) := by simp
  calc (∫⁻ q, ENNReal.ofReal (f q) ∂ρ.1).toReal
      ≤ (ENNReal.ofReal (max C 0)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le
    _ = max C 0 := ENNReal.toReal_ofReal (le_max_right C 0)

lemma bary_alpha_eq_bary_beta (Λ : ProbLaw (R Θ)) :
    bary (alpha Λ) = bary (beta Λ) := by
  apply Subtype.ext
  funext θ
  rw [bary_apply, bary_apply, alpha, mapLaw]
  have hcont : Continuous (fun q : P Θ => q.1 θ) := (coordMap θ).continuous
  rw [integral_map measurable_bary.aemeasurable hcont.aestronglyMeasurable]
  rw [integral_beta_of_nonneg_bounded Λ hcont.measurable (fun q => q.2.1 θ)
    (fun q => (mem_Icc_of_mem_simplex q.2 θ).2)]
  rfl

lemma ae_suppP_bary_subset (Λ : ProbLaw (R Θ)) :
    ∀ᵐ ρ ∂Λ.1, suppP (bary ρ) ⊆ suppP (bary (beta Λ)) := by
  have hcoord : ∀ θ : Θ, θ ∉ suppP (bary (beta Λ)) → ∀ᵐ ρ ∂Λ.1, (bary ρ).1 θ = 0 := by
    intro θ hθ
    have hzero : (bary (beta Λ)).1 θ = 0 := notMem_suppP_iff.mp hθ
    have hcont : Continuous (fun q : P Θ => q.1 θ) := (coordMap θ).continuous
    have hint_eq : ∫ ρ : R Θ, (bary ρ).1 θ ∂Λ.1 = 0 := by
      rw [← hzero, bary_apply]
      exact (integral_beta_of_nonneg_bounded Λ hcont.measurable (fun q => q.2.1 θ)
        (fun q => (mem_Icc_of_mem_simplex q.2 θ).2)).symm
    have hint : Integrable (fun ρ : R Θ => (bary ρ).1 θ) Λ.1 :=
      Integrable.of_bound ((coordMap θ).continuous.comp continuous_bary).measurable.aestronglyMeasurable
        1 (ae_of_all _ fun ρ => by
          rw [Real.norm_eq_abs, abs_of_nonneg ((bary ρ).2.1 θ)]
          exact (mem_Icc_of_mem_simplex (bary ρ).2 θ).2)
    exact (integral_eq_zero_iff_of_nonneg (fun ρ => (bary ρ).2.1 θ) hint).mp hint_eq
  have hall : ∀ᵐ ρ ∂Λ.1, ∀ θ : Θ, θ ∉ suppP (bary (beta Λ)) → (bary ρ).1 θ = 0 := by
    rw [ae_all_iff]
    intro θ
    by_cases hθ : θ ∈ suppP (bary (beta Λ))
    · exact ae_of_all _ fun _ h => absurd hθ h
    · exact (hcoord θ hθ).mono fun ρ hρ _ => hρ
  refine hall.mono fun ρ hρ θ hθ => ?_
  by_contra hnot
  have h0 : (bary ρ).1 θ = 0 := hρ θ hnot
  have hpos : 0 < (bary ρ).1 θ := mem_suppP.mp hθ
  linarith

/-- Mean-preserving spread order: `β` is a mean-preserving spread of `π`. -/
def MPS (π β : R Θ) : Prop :=
  bary β = bary π ∧
  ∀ φ : (Θ → ℝ) → ℝ, ContinuousOn φ (Simplex Θ) → ConvexOn ℝ (Simplex Θ) φ →
    ∫ q : P Θ, φ q.1 ∂π.1 ≤ ∫ q : P Θ, φ q.1 ∂β.1

/-- Admissible two-round laws `Λ` for `π`: `supp(Λ) \ T` finite and `β_Λ` is an MPS of `π`. -/
def Adm (π : R Θ) : Set (ProbLaw (R Θ)) :=
  { Λ | (measSupport Λ.1 \ T Θ).Finite ∧ MPS π (beta Λ) }

/-- The two-round Bellman operator `Ψ`. -/
noncomputable def Psi (D : R Θ → ℝ) (π : R Θ) : ℝ :=
  sInf ((fun Λ => D (alpha Λ) + ∫ ρ, D ρ ∂Λ.1) '' Adm π)

lemma beta_diracLaw (π : R Θ) : beta (diracLaw π) = π := by
  apply Subtype.ext
  simp only [beta, diracLaw, Measure.bind]
  rw [Measure.map_dirac' measurable_subtype_coe π, Measure.join_dirac]

lemma alpha_diracLaw (π : R Θ) : alpha (diracLaw π) = diracLaw (bary π) := by
  apply Subtype.ext
  simp only [alpha, mapLaw, diracLaw]
  exact Measure.map_dirac' measurable_bary π

lemma diracLaw_mem_Adm (π : R Θ) : diracLaw π ∈ Adm π := by
  refine ⟨?_, ?_⟩
  · have hsub : measSupport (diracLaw π).1 ⊆ {π} := by
      refine measSupport_subset_of_isClosed isClosed_singleton ?_
      simp [diracLaw]
    exact (Set.finite_singleton π).subset (sdiff_subset.trans hsub)
  · rw [beta_diracLaw]
    exact ⟨rfl, fun _ _ _ => le_rfl⟩

/-- Any function vanishing on `T Θ` is integrable against any law `Λ` with `supp(Λ) \ T` finite. -/
lemma integrable_of_vanish_on_T {D : R Θ → ℝ} (hT : ∀ ρ ∈ T Θ, D ρ = 0)
    {Λ : ProbLaw (R Θ)} (hfin : (measSupport Λ.1 \ T Θ).Finite) :
    Integrable D Λ.1 := by
  let S : Finset (R Θ) := hfin.toFinset
  let f : R Θ → ℝ := fun ρ => ∑ ρ' ∈ S, Set.indicator {ρ'} (fun _ => D ρ') ρ
  have hf_meas : Measurable f := by
    refine Finset.measurable_sum S fun ρ' _ => ?_
    exact measurable_const.indicator (measurableSet_singleton ρ')
  have hf_bdd : ∀ ρ : R Θ, ‖f ρ‖ ≤ ∑ ρ' ∈ S, |D ρ'| := by
    intro ρ
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ' _ => ?_)
    by_cases h : ρ = ρ'
    · subst h; simp
    · simp [Set.indicator_of_notMem, h]
  have hf_int : Integrable f Λ.1 :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (∑ ρ' ∈ S, |D ρ'|) (ae_of_all _ hf_bdd)
  have h_ae : f =ᵐ[Λ.1] D := by
    filter_upwards [measSupport_mem_ae Λ.1] with ρ hρ
    by_cases hρT : ρ ∈ T Θ
    · rw [hT ρ hρT]
      refine Finset.sum_eq_zero fun ρ' hρ' => ?_
      have hne : ρ ≠ ρ' := by
        intro heq
        subst heq
        exact ((hfin.mem_toFinset).mp hρ').2 hρT
      simp [Set.indicator_of_notMem, hne]
    · have hρS : ρ ∈ S := hfin.mem_toFinset.mpr ⟨hρ, hρT⟩
      have hsum : f ρ = Set.indicator {ρ} (fun _ => D ρ) ρ := by
        refine Finset.sum_eq_single ρ (fun ρ' _ hne => ?_) (fun h => absurd hρS h)
        simp [Set.indicator_of_notMem, Ne.symm hne]
      simpa [Set.indicator_of_mem] using hsum
  exact hf_int.congr h_ae

/-!
Section 4: Polish-Signal Experiments, Bayesian Posteriors, and Meet-Deficit Identity
-/

/-- A Polish-signal statistical experiment on finite state space `Θ`. -/
structure Experiment.{u} (Θ : Type*) [Fintype Θ] where
  S : Type u
  [topSpace : TopologicalSpace S]
  [polishSpace : PolishSpace S]
  [measSpace : MeasurableSpace S]
  [borelSpace : BorelSpace S]
  σ : Θ → ProbLaw S

attribute [instance] Experiment.topSpace Experiment.polishSpace
  Experiment.measSpace Experiment.borelSpace

/-- The marginal signal measure `μ_p = ∑ θ, p(θ) σ_θ`. -/
noncomputable def marginalMeasure {Θ : Type*} [Fintype Θ] (e : Experiment.{u} Θ) (p : P Θ) :
    Measure e.S :=
  ∑ θ : Θ, ENNReal.ofReal (p.1 θ) • (e.σ θ).1

instance isProbabilityMeasure_marginalMeasure {Θ : Type*} [Fintype Θ]
    (e : Experiment.{u} Θ) (p : P Θ) : IsProbabilityMeasure (marginalMeasure e p) := by
  refine ⟨?_⟩
  simp only [marginalMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun θ _ => p.2.1 θ, p.2.2, ENNReal.ofReal_one]

/-- The marginal signal law as a `ProbLaw`. -/
noncomputable def marginal {Θ : Type*} [Fintype Θ] (e : Experiment.{u} Θ) (p : P Θ) :
    ProbLaw e.S :=
  ⟨marginalMeasure e p, inferInstance⟩

/-- Bayes' rule characterization of a Bayesian posterior map `q : S → P Θ`. -/
def IsBayesianPosterior {Θ : Type*} [Fintype Θ] (e : Experiment.{u} Θ) (p : P Θ)
    (q : e.S → P Θ) : Prop :=
  Measurable q ∧
  ∀ (B : Set e.S), MeasurableSet B → ∀ θ : Θ,
    ∫ s in B, (q s).1 θ ∂(marginalMeasure e p) = p.1 θ * (e.σ θ).1.real B

section RadonNikodymPosterior

/-- Dominating finite measure `ν_F = ∑_{θ ∈ F} σ_θ` depending only on `(e, F)`. -/
noncomputable def domMeasure (e : Experiment.{u} Θ) (F : Finset Θ) : Measure e.S :=
  ∑ θ ∈ F, (e.σ θ).1

instance isFiniteMeasure_domMeasure (e : Experiment.{u} Θ) (F : Finset Θ) :
    IsFiniteMeasure (domMeasure e F) := by
  unfold domMeasure
  infer_instance

lemma le_domMeasure (e : Experiment.{u} Θ) {F : Finset Θ} {θ : Θ} (hθ : θ ∈ F) :
    (e.σ θ).1 ≤ domMeasure e F := by
  unfold domMeasure
  exact Finset.single_le_sum (f := fun i => (e.σ i).1) (fun i _ => bot_le) hθ

lemma withDensity_finset_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    μ.withDensity (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.withDensity (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h_eq : (fun x => ∑ i ∈ insert a t, f i x) = f a + (fun x => ∑ i ∈ t, f i x) := by
      funext x; exact Finset.sum_insert ha
    rw [h_eq, Finset.sum_insert ha, withDensity_add_left hfa, ih hft]

/-- Raw Radon-Nikodym densities `g₀ θ = (dσ_θ / dν_F).toReal` on `F`. -/
noncomputable def rawDensity (e : Experiment.{u} Θ) (F : Finset Θ) (θ : Θ) (s : e.S) : ℝ := by
  classical
  exact if θ ∈ F then ((e.σ θ).1.rnDeriv (domMeasure e F) s).toReal else 0

lemma measurable_rawDensity (e : Experiment.{u} Θ) (F : Finset Θ) (θ : Θ) :
    Measurable (rawDensity e F θ) := by
  classical
  unfold rawDensity
  split_ifs
  · exact ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  · exact measurable_const

lemma rawDensity_nonneg (e : Experiment.{u} Θ) (F : Finset Θ) (θ : Θ) (s : e.S) :
    0 ≤ rawDensity e F θ s := by
  classical
  unfold rawDensity
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

lemma withDensity_rawDensity (e : Experiment.{u} Θ) {F : Finset Θ} {θ : Θ} (hθ : θ ∈ F) :
    (domMeasure e F).withDensity (fun s => ENNReal.ofReal (rawDensity e F θ s)) = (e.σ θ).1 := by
  classical
  have hac : (e.σ θ).1 ≪ domMeasure e F :=
    Measure.absolutelyContinuous_of_le (le_domMeasure e hθ)
  have hlt : ∀ᵐ s ∂(domMeasure e F), (e.σ θ).1.rnDeriv (domMeasure e F) s < ∞ :=
    Measure.rnDeriv_lt_top _ _
  have h_ae : (fun s => ENNReal.ofReal (rawDensity e F θ s)) =ᵐ[domMeasure e F]
      (e.σ θ).1.rnDeriv (domMeasure e F) := by
    filter_upwards [hlt] with s hs
    simp [rawDensity, hθ, ENNReal.ofReal_toReal hs.ne]
  rw [withDensity_congr_ae h_ae]
  exact Measure.withDensity_rnDeriv_eq _ _ hac

lemma ae_sum_rawDensity_eq_one (e : Experiment.{u} Θ) (F : Finset Θ) :
    ∀ᵐ s ∂(domMeasure e F), ∑ θ ∈ F, rawDensity e F θ s = 1 := by
  have hm_each : ∀ θ ∈ F, Measurable (fun s => ENNReal.ofReal (rawDensity e F θ s)) :=
    fun θ _ => ENNReal.measurable_ofReal.comp (measurable_rawDensity e F θ)
  have hwd : (domMeasure e F).withDensity (fun s => ∑ θ ∈ F, ENNReal.ofReal (rawDensity e F θ s)) =
      (domMeasure e F).withDensity (1 : e.S → ℝ≥0∞) := by
    rw [withDensity_finset_sum _ _ (fun θ s => ENNReal.ofReal (rawDensity e F θ s)) hm_each]
    simp only [withDensity_one]
    exact Finset.sum_congr rfl fun θ hθ => withDensity_rawDensity e hθ
  have hm1 : AEMeasurable (fun s => ∑ θ ∈ F, ENNReal.ofReal (rawDensity e F θ s)) (domMeasure e F) :=
    (Finset.measurable_sum F hm_each).aemeasurable
  have h_ae := (withDensity_eq_iff_of_sigmaFinite hm1 aemeasurable_const).mp hwd
  filter_upwards [h_ae] with s hs
  have hsum_enn : ENNReal.ofReal (∑ θ ∈ F, rawDensity e F θ s) = ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_sum_of_nonneg fun θ _ => rawDensity_nonneg e F θ s, ENNReal.ofReal_one]
    exact hs
  exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun θ _ => rawDensity_nonneg e F θ s)
    zero_le_one).mp hsum_enn

/-- Everywhere-normalized Borel densities `g_θ` depending only on `(e, F)`. -/
noncomputable def canonDensity (e : Experiment.{u} Θ) (F : Finset Θ) (θ : Θ) (s : e.S) : ℝ := by
  classical
  exact if θ ∈ F then
    if ∑ i ∈ F, rawDensity e F i s = 1 then rawDensity e F θ s else (F.card : ℝ)⁻¹
  else 0

lemma measurable_canonDensity (e : Experiment.{u} Θ) (F : Finset Θ) (θ : Θ) :
    Measurable (canonDensity e F θ) := by
  classical
  unfold canonDensity
  split_ifs with hθ
  · have hsum_meas : Measurable (fun s : e.S => ∑ i ∈ F, rawDensity e F i s) :=
      Finset.measurable_sum F fun i _ => measurable_rawDensity e F i
    have hset : MeasurableSet { s : e.S | ∑ i ∈ F, rawDensity e F i s = 1 } :=
      (measurableSet_singleton (1 : ℝ)).preimage hsum_meas
    exact Measurable.ite hset (measurable_rawDensity e F θ) measurable_const
  · exact measurable_const

lemma canonDensity_nonneg (e : Experiment.{u} Θ) (F : Finset Θ) (θ : Θ) (s : e.S) :
    0 ≤ canonDensity e F θ s := by
  classical
  unfold canonDensity
  split_ifs
  · exact rawDensity_nonneg e F θ s
  · positivity
  · exact le_rfl

lemma sum_canonDensity_eq_one (e : Experiment.{u} Θ) {F : Finset Θ} (hF : F.Nonempty) (s : e.S) :
    ∑ θ ∈ F, canonDensity e F θ s = 1 := by
  classical
  by_cases h : ∑ i ∈ F, rawDensity e F i s = 1
  · calc ∑ θ ∈ F, canonDensity e F θ s
        = ∑ θ ∈ F, rawDensity e F θ s := Finset.sum_congr rfl fun θ hθ => by simp [canonDensity, hθ, h]
      _ = 1 := h
  · have hcard : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero hF)
    calc ∑ θ ∈ F, canonDensity e F θ s
        = ∑ _θ ∈ F, (F.card : ℝ)⁻¹ := Finset.sum_congr rfl fun θ hθ => by simp [canonDensity, hθ, h]
      _ = (F.card : ℝ) * (F.card : ℝ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ hcard

lemma canonDensity_ae_eq_rawDensity (e : Experiment.{u} Θ) (F : Finset Θ) (θ : Θ) :
    canonDensity e F θ =ᵐ[domMeasure e F] rawDensity e F θ := by
  classical
  filter_upwards [ae_sum_rawDensity_eq_one e F] with s hs
  unfold canonDensity
  by_cases hθ : θ ∈ F
  · simp [hθ, hs]
  · simp [hθ, rawDensity]

lemma withDensity_canonDensity (e : Experiment.{u} Θ) {F : Finset Θ} {θ : Θ} (hθ : θ ∈ F) :
    (domMeasure e F).withDensity (fun s => ENNReal.ofReal (canonDensity e F θ s)) = (e.σ θ).1 := by
  have h_ae : (fun s => ENNReal.ofReal (canonDensity e F θ s)) =ᵐ[domMeasure e F]
      (fun s => ENNReal.ofReal (rawDensity e F θ s)) :=
    (canonDensity_ae_eq_rawDensity e F θ).mono fun s hs => by simp [hs]
  rw [withDensity_congr_ae h_ae]
  exact withDensity_rawDensity e hθ

/-- Normalizing factor `Z_p(s) = ∑_{θ ∈ supp(p)} p(θ) g_θ(s)`, strictly positive everywhere. -/
noncomputable def Zfun (e : Experiment.{u} Θ) (p : P Θ) (s : e.S) : ℝ :=
  ∑ θ ∈ suppP p, p.1 θ * canonDensity e (suppP p) θ s

lemma measurable_Zfun (e : Experiment.{u} Θ) (p : P Θ) : Measurable (Zfun e p) :=
  Finset.measurable_sum _ fun θ _ => measurable_const.mul (measurable_canonDensity e (suppP p) θ)

lemma Zfun_pos (e : Experiment.{u} Θ) (p : P Θ) (s : e.S) : 0 < Zfun e p s := by
  let pmin := (suppP p).inf' (suppP_nonempty p) (fun θ => p.1 θ)
  have hpmin : 0 < pmin := by
    rw [Finset.lt_inf'_iff]
    intro θ hθ
    exact mem_suppP.mp hθ
  have hle : pmin ≤ Zfun e p s := by
    calc pmin = pmin * ∑ θ ∈ suppP p, canonDensity e (suppP p) θ s := by
            rw [sum_canonDensity_eq_one e (suppP_nonempty p) s, mul_one]
      _ = ∑ θ ∈ suppP p, pmin * canonDensity e (suppP p) θ s := Finset.mul_sum _ _ _
      _ ≤ ∑ θ ∈ suppP p, p.1 θ * canonDensity e (suppP p) θ s := by
            refine Finset.sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_right ?_
              (canonDensity_nonneg e (suppP p) θ s)
            exact Finset.inf'_le (fun i => p.1 i) hθ
  exact lt_of_lt_of_le hpmin hle

lemma marginalMeasure_eq_withDensity_Zfun (e : Experiment.{u} Θ) (p : P Θ) :
    marginalMeasure e p =
      (domMeasure e (suppP p)).withDensity (fun s => ENNReal.ofReal (Zfun e p s)) := by
  have h1 : marginalMeasure e p =
      ∑ θ ∈ suppP p, ENNReal.ofReal (p.1 θ) • (e.σ θ).1 := by
    unfold marginalMeasure
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun θ _ hθ => ?_
    rw [notMem_suppP_iff.mp hθ, ENNReal.ofReal_zero, zero_smul]
  rw [h1]
  have h2 : ∑ θ ∈ suppP p, ENNReal.ofReal (p.1 θ) • (e.σ θ).1 =
      ∑ θ ∈ suppP p, (domMeasure e (suppP p)).withDensity
        (fun s => ENNReal.ofReal (p.1 θ * canonDensity e (suppP p) θ s)) := by
    refine Finset.sum_congr rfl fun θ hθ => ?_
    have hm_g : Measurable (fun s => ENNReal.ofReal (canonDensity e (suppP p) θ s)) :=
      ENNReal.measurable_ofReal.comp (measurable_canonDensity e (suppP p) θ)
    rw [← withDensity_canonDensity e hθ, ← withDensity_smul (ENNReal.ofReal (p.1 θ)) hm_g]
    congr 1
    funext s
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (p.2.1 θ)]
  have hm_prod : ∀ θ ∈ suppP p,
      Measurable (fun s => ENNReal.ofReal (p.1 θ * canonDensity e (suppP p) θ s)) :=
    fun θ _ => ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_canonDensity e (suppP p) θ))
  rw [h2, ← withDensity_finset_sum _ _
    (fun θ s => ENNReal.ofReal (p.1 θ * canonDensity e (suppP p) θ s)) hm_prod]
  congr 1
  funext s
  exact (ENNReal.ofReal_sum_of_nonneg fun θ _ =>
    mul_nonneg (p.2.1 θ) (canonDensity_nonneg e (suppP p) θ s)).symm

/-- Canonical Bayesian posterior map constructed from Radon-Nikodym densities. -/
noncomputable def canonPosterior (e : Experiment.{u} Θ) (p : P Θ) (s : e.S) : P Θ := by
  classical
  refine ⟨fun θ => if θ ∈ suppP p then p.1 θ * canonDensity e (suppP p) θ s / Zfun e p s else 0,
    ⟨fun θ => ?_, ?_⟩⟩
  · dsimp only
    split_ifs
    · exact div_nonneg (mul_nonneg (p.2.1 θ) (canonDensity_nonneg e (suppP p) θ s))
        (le_of_lt (Zfun_pos e p s))
    · exact le_rfl
  · rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
    exact div_self (ne_of_gt (Zfun_pos e p s))

lemma measurable_canonPosterior (e : Experiment.{u} Θ) (p : P Θ) :
    Measurable (canonPosterior e p) := by
  classical
  refine Measurable.subtype_mk
    (Measurable.of_eval (f := fun s : e.S => (canonPosterior e p s).1) fun θ => ?_)
  by_cases hθ : θ ∈ suppP p
  · simp only [canonPosterior, hθ, ↓reduceIte]
    exact (measurable_const.mul (measurable_canonDensity e (suppP p) θ)).div (measurable_Zfun e p)
  · simp only [canonPosterior, hθ, ↓reduceIte]
    exact measurable_const

lemma isBayesianPosterior_canonPosterior (e : Experiment.{u} Θ) (p : P Θ) :
    IsBayesianPosterior e p (canonPosterior e p) := by
  classical
  refine ⟨measurable_canonPosterior e p, fun B hB θ => ?_⟩
  by_cases hθ : θ ∈ suppP p
  · rw [marginalMeasure_eq_withDensity_Zfun e p]
    have hmZ : Measurable (fun s => ENNReal.ofReal (Zfun e p s)) :=
      ENNReal.measurable_ofReal.comp (measurable_Zfun e p)
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hmZ
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun s => (canonPosterior e p s).1 θ) hB]
    have hsimp : ∀ s : e.S,
        (ENNReal.ofReal (Zfun e p s)).toReal • (canonPosterior e p s).1 θ =
          p.1 θ * canonDensity e (suppP p) θ s := by
      intro s
      simp only [canonPosterior, hθ, ↓reduceIte, smul_eq_mul,
        ENNReal.toReal_ofReal (le_of_lt (Zfun_pos e p s))]
      exact mul_div_cancel₀ _ (ne_of_gt (Zfun_pos e p s))
    simp_rw [hsimp]
    rw [integral_const_mul]
    congr 1
    have h_meas_g : Measurable (canonDensity e (suppP p) θ) :=
      measurable_canonDensity e (suppP p) θ
    have h_nn_g : ∀ s, 0 ≤ canonDensity e (suppP p) θ s :=
      canonDensity_nonneg e (suppP p) θ
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h_nn_g) h_meas_g.aestronglyMeasurable]
    rw [← withDensity_apply _ hB, withDensity_canonDensity e hθ]
    rfl
  · have hp0 : p.1 θ = 0 := notMem_suppP_iff.mp hθ
    have hq0 : ∀ s : e.S, (canonPosterior e p s).1 θ = 0 := by
      intro s; simp [canonPosterior, hθ]
    simp [hp0, hq0]

lemma exists_bayesianPosterior (e : Experiment.{u} Θ) (p : P Θ) :
    ∃ q : e.S → P Θ, IsBayesianPosterior e p q :=
  ⟨canonPosterior e p, isBayesianPosterior_canonPosterior e p⟩

lemma bayesianPosterior_ae_eq {e : Experiment.{u} Θ} {p : P Θ} {q₁ q₂ : e.S → P Θ}
    (h₁ : IsBayesianPosterior e p q₁) (h₂ : IsBayesianPosterior e p q₂) :
    q₁ =ᵐ[marginalMeasure e p] q₂ := by
  have hcoord : ∀ θ : Θ, (fun s => (q₁ s).1 θ) =ᵐ[marginalMeasure e p] (fun s => (q₂ s).1 θ) := by
    intro θ
    have hm₁ : Measurable (fun s => (q₁ s).1 θ) :=
      (coordMap θ).continuous.measurable.comp h₁.1
    have hm₂ : Measurable (fun s => (q₂ s).1 θ) :=
      (coordMap θ).continuous.measurable.comp h₂.1
    have hi₁ : Integrable (fun s => (q₁ s).1 θ) (marginalMeasure e p) :=
      Integrable.of_bound hm₁.aestronglyMeasurable 1 (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((q₁ s).2.1 θ)]
        exact (mem_Icc_of_mem_simplex (q₁ s).2 θ).2)
    have hi₂ : Integrable (fun s => (q₂ s).1 θ) (marginalMeasure e p) :=
      Integrable.of_bound hm₂.aestronglyMeasurable 1 (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((q₂ s).2.1 θ)]
        exact (mem_Icc_of_mem_simplex (q₂ s).2 θ).2)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi₁ hi₂ fun B hB _ => ?_
    rw [h₁.2 B hB θ, h₂.2 B hB θ]
  have hall : ∀ᵐ s ∂(marginalMeasure e p), ∀ θ : Θ, (q₁ s).1 θ = (q₂ s).1 θ :=
    ae_all_iff.mpr hcoord
  exact hall.mono fun s hs => Subtype.ext (funext hs)

/-- The Bayesian posterior law `H(σ, p) ∈ R Θ`, uniquely characterized by Bayes' rule. -/
noncomputable def H (e : Experiment.{u} Θ) (p : P Θ) : R Θ :=
  mapLaw (marginal e p) (exists_bayesianPosterior e p).choose

lemma H_eq_map_of_isBayesianPosterior (e : Experiment.{u} Θ) (p : P Θ) {q : e.S → P Θ}
    (hq : IsBayesianPosterior e p q) :
    H e p = mapLaw (marginal e p) q := by
  apply Subtype.ext
  exact Measure.map_congr (bayesianPosterior_ae_eq (exists_bayesianPosterior e p).choose_spec hq)

lemma H_eq_map_canon (e : Experiment.{u} Θ) (p : P Θ) :
    H e p = mapLaw (marginal e p) (canonPosterior e p) :=
  H_eq_map_of_isBayesianPosterior e p (isBayesianPosterior_canonPosterior e p)

lemma bary_H (e : Experiment.{u} Θ) (p : P Θ) : bary (H e p) = p := by
  apply Subtype.ext
  funext θ
  rw [bary_apply, H_eq_map_canon, mapLaw]
  have hcont : Continuous (fun q : P Θ => q.1 θ) := (coordMap θ).continuous
  rw [integral_map (measurable_canonPosterior e p).aemeasurable hcont.aestronglyMeasurable]
  have hbayes := (isBayesianPosterior_canonPosterior e p).2 Set.univ MeasurableSet.univ θ
  rw [Measure.restrict_univ] at hbayes
  simpa [marginal, measureReal_def] using hbayes

lemma M_H_eq_meet_deficit (e : Experiment.{u} Θ) (p : P Θ) :
    M (H e p) =
      1 - ∫ s, (suppP p).inf' (suppP_nonempty p) (fun θ => canonDensity e (suppP p) θ s)
        ∂(domMeasure e (suppP p)) := by
  classical
  unfold M
  rw [bary_H, H_eq_map_canon, mapLaw]
  have hcont : Continuous (fun q : P Θ => hFun p q.1) :=
    (continuous_hFun p).comp continuous_subtype_val
  rw [integral_map (measurable_canonPosterior e p).aemeasurable hcont.aestronglyMeasurable]
  change ∫ s, (1 - (suppP p).inf' (suppP_nonempty p) (fun θ => (canonPosterior e p s).1 θ / p.1 θ))
      ∂(marginalMeasure e p) = _
  have hint_inf :
      Integrable (fun s => (suppP p).inf' (suppP_nonempty p)
        (fun θ => (canonPosterior e p s).1 θ / p.1 θ)) (marginalMeasure e p) := by
    have hcont_inf : Continuous (fun q : P Θ =>
        (suppP p).inf' (suppP_nonempty p) (fun θ => q.1 θ / p.1 θ)) :=
      continuous_finset_inf' (suppP_nonempty p) fun θ _ =>
        (coordMap θ).continuous.div_const (p.1 θ)
    refine Integrable.of_bound (hcont_inf.measurable.comp (measurable_canonPosterior e p)).aestronglyMeasurable
      1 (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (inf'_ratio_nonneg p (canonPosterior e p s))]
    exact inf'_ratio_le_one p (canonPosterior e p s)
  rw [integral_sub (integrable_const (1 : ℝ)) hint_inf]
  have hone : ∫ _ : e.S, (1 : ℝ) ∂(marginalMeasure e p) = 1 := by simp
  rw [hone]
  congr 1
  rw [marginalMeasure_eq_withDensity_Zfun e p]
  have hmZ : Measurable (fun s => ENNReal.ofReal (Zfun e p s)) :=
    ENNReal.measurable_ofReal.comp (measurable_Zfun e p)
  rw [integral_withDensity_eq_integral_toReal_smul hmZ
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  have hZ : 0 < Zfun e p s := Zfun_pos e p s
  rw [ENNReal.toReal_ofReal (le_of_lt hZ), smul_eq_mul]
  have hratio : ∀ θ ∈ suppP p,
      (canonPosterior e p s).1 θ / p.1 θ = canonDensity e (suppP p) θ s / Zfun e p s := by
    intro θ hθ
    simp only [canonPosterior, hθ, ↓reduceIte]
    have hp : p.1 θ ≠ 0 := ne_of_gt (mem_suppP.mp hθ)
    field_simp [hp, ne_of_gt hZ]
  have h_inf_eq :
      (suppP p).inf' (suppP_nonempty p) (fun θ => (canonPosterior e p s).1 θ / p.1 θ) =
        (suppP p).inf' (suppP_nonempty p) (fun θ => canonDensity e (suppP p) θ s / Zfun e p s) :=
    Finset.inf'_congr (suppP_nonempty p) rfl hratio
  rw [h_inf_eq]
  have h_mul_inf :
      Zfun e p s *
        (suppP p).inf' (suppP_nonempty p) (fun θ => canonDensity e (suppP p) θ s / Zfun e p s) =
        (suppP p).inf' (suppP_nonempty p) (fun θ => canonDensity e (suppP p) θ s) := by
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro θ hθ
      have hle := Finset.inf'_le (fun i => canonDensity e (suppP p) i s / Zfun e p s) hθ
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hZ)
      rwa [mul_div_cancel₀ _ (ne_of_gt hZ)] at hmul
    · rw [← div_le_iff₀' hZ, Finset.le_inf'_iff]
      intro θ hθ
      exact div_le_div_of_nonneg_right
        (Finset.inf'_le (fun i => canonDensity e (suppP p) i s) hθ) (le_of_lt hZ)
  exact h_mul_inf

end RadonNikodymPosterior

/-- Identical-support prior invariance for all Polish-signal experiments. -/
def PriorInvariant.{u} {Θ : Type*} [Fintype Θ] (C : R Θ → ℝ) : Prop :=
  ∀ (e : Experiment.{u} Θ) (p p' : P Θ), suppP p = suppP p' → C (H e p) = C (H e p')

/-!
Section 5: Face-Scaled Cost Family `C_face` and Pointwise Sequential Fixed Point
-/

/-- Face-scaled cost `C_λ(π) = λ_{supp(b(π))} M(π)`. -/
noncomputable def C_face (lam : Finset Θ → ℝ) (π : R Θ) : ℝ :=
  lam (suppP (bary π)) * M π

lemma C_face_nonneg {lam : Finset Θ → ℝ} (hlam : ∀ F, 0 ≤ lam F) (π : R Θ) :
    0 ≤ C_face lam π :=
  mul_nonneg (hlam _) (M_nonneg π)

lemma C_face_eq_zero_of_mem_T (lam : Finset Θ → ℝ) {π : R Θ} (hπ : π ∈ T Θ) :
    C_face lam π = 0 := by
  rcases hπ with ⟨p, rfl⟩
  simp [C_face, M_diracLaw]

lemma C_face_priorInvariant.{u} (lam : Finset Θ → ℝ) : PriorInvariant.{u} (C_face lam) := by
  intro e p p' hsupp
  unfold C_face
  rw [bary_H, bary_H, hsupp, M_H_eq_meet_deficit, M_H_eq_meet_deficit]
  congr 1
  simp only [hsupp]

/-- The key two-case pointwise branch inequality `(⋆)` for every `ρ` with `supp(b(ρ)) ⊆ supp(p)`. -/
lemma pointwise_branch_ineq {lam : Finset Θ → ℝ} (hlam : ∀ F, 0 ≤ lam F)
    (p : P Θ) (ρ : R Θ) (hsub : suppP (bary ρ) ⊆ suppP p) :
    lam (suppP p) * ∫ q : P Θ, hFun p q.1 ∂ρ.1 ≤
      lam (suppP p) * hFun p (bary ρ).1 + C_face lam ρ := by
  set F := suppP p
  set r := bary ρ
  set G := suppP r
  by_cases hGF : G = F
  · -- Case 1: `supp(b(ρ)) = supp(p)`
    unfold C_face
    change lam F * ∫ q : P Θ, hFun p q.1 ∂ρ.1 ≤ lam F * hFun p r.1 + lam G * M ρ
    rw [hGF, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hlam F)
    have hconst : hFun p r.1 = ∫ _ : P Θ, hFun p r.1 ∂ρ.1 := by simp
    rw [hconst, M, ← integral_add (integrable_const _) (integrable_hFun r ρ)]
    refine integral_mono (integrable_hFun p ρ)
      ((integrable_const _).add (integrable_hFun r ρ)) fun q => ?_
    set a := F.inf' (suppP_nonempty p) (fun θ => r.1 θ / p.1 θ)
    set u := G.inf' (suppP_nonempty r) (fun θ => q.1 θ / r.1 θ)
    have ha0 : 0 ≤ a := inf'_ratio_nonneg p r
    have ha1 : a ≤ 1 := inf'_ratio_le_one p r
    have hu0 : 0 ≤ u := inf'_ratio_nonneg r q
    have hu1 : u ≤ 1 := inf'_ratio_le_one r q
    have hau_le : a * u ≤ F.inf' (suppP_nonempty p) (fun θ => q.1 θ / p.1 θ) := by
      rw [Finset.le_inf'_iff]
      intro θ hθF
      have hθG : θ ∈ G := hGF.symm ▸ hθF
      have ha_le : a ≤ r.1 θ / p.1 θ := Finset.inf'_le (fun i => r.1 i / p.1 i) hθF
      have hu_le : u ≤ q.1 θ / r.1 θ := Finset.inf'_le (fun i => q.1 i / r.1 i) hθG
      have hrpos : 0 < r.1 θ := mem_suppP.mp hθG
      calc a * u ≤ (r.1 θ / p.1 θ) * (q.1 θ / r.1 θ) :=
            mul_le_mul ha_le hu_le hu0 (div_nonneg (r.2.1 θ) (le_of_lt (mem_suppP.mp hθF)))
        _ = q.1 θ / p.1 θ := by field_simp [ne_of_gt hrpos]
    change 1 - F.inf' (suppP_nonempty p) (fun θ => q.1 θ / p.1 θ) ≤ (1 - a) + (1 - u)
    nlinarith
  · -- Case 2: `supp(b(ρ)) ⊊ supp(p)`, so `h_p(b(ρ)) = 1`
    have hssub : G ⊂ F := ssubset_iff_subset_ne.mpr ⟨hsub, hGF⟩
    obtain ⟨θ₀, hθ₀F, hθ₀G⟩ := Finset.exists_of_ssubset hssub
    have hr0 : r.1 θ₀ = 0 := notMem_suppP_iff.mp hθ₀G
    have hinf0 : F.inf' (suppP_nonempty p) (fun θ => r.1 θ / p.1 θ) = 0 := by
      apply le_antisymm _ (inf'_ratio_nonneg p r)
      calc F.inf' (suppP_nonempty p) (fun θ => r.1 θ / p.1 θ)
          ≤ r.1 θ₀ / p.1 θ₀ := Finset.inf'_le (fun i => r.1 i / p.1 i) hθ₀F
        _ = 0 := by rw [hr0, zero_div]
    have hh1 : hFun p r.1 = 1 := by
      unfold hFun; change 1 - F.inf' (suppP_nonempty p) (fun θ => r.1 θ / p.1 θ) = 1
      linarith
    have hint_le1 : ∫ q : P Θ, hFun p q.1 ∂ρ.1 ≤ 1 := by
      have h := integral_mono (integrable_hFun p ρ) (integrable_const (1 : ℝ))
        (fun q => hFun_le_one p q)
      simpa using h
    have hCnn : 0 ≤ C_face lam ρ := C_face_nonneg hlam ρ
    rw [hh1, mul_one]
    nlinarith [hlam F]

/-- Every nonnegative face-scaled cost satisfies `Ψ(C_λ) = C_λ` pointwise on all of `R Θ`. -/
theorem Psi_C_face {lam : Finset Θ → ℝ} (hlam : ∀ F, 0 ≤ lam F) (π : R Θ) :
    Psi (C_face lam) π = C_face lam π := by
  apply le_antisymm
  · -- Upper bound: take `Λ = δ_π ∈ Adm π`
    have hbdd : BddBelow ((fun Λ => C_face lam (alpha Λ) + ∫ ρ, C_face lam ρ ∂Λ.1) '' Adm π) := by
      refine ⟨0, ?_⟩
      rintro y ⟨Λ, _, rfl⟩
      exact add_nonneg (C_face_nonneg hlam _)
        (integral_nonneg fun ρ => C_face_nonneg hlam ρ)
    refine (csInf_le hbdd ⟨diracLaw π, diracLaw_mem_Adm π, rfl⟩).trans_eq ?_
    dsimp only
    rw [alpha_diracLaw, C_face_eq_zero_of_mem_T lam ⟨bary π, rfl⟩, zero_add]
    simp [diracLaw, integral_dirac]
  · -- Lower bound: integrate `(⋆)` over any `Λ ∈ Adm π`
    have hne : ((fun Λ => C_face lam (alpha Λ) + ∫ ρ, C_face lam ρ ∂Λ.1) '' Adm π).Nonempty :=
      ⟨_, ⟨diracLaw π, diracLaw_mem_Adm π, rfl⟩⟩
    refine le_csInf hne ?_
    rintro y ⟨Λ, ⟨hfin, hmps⟩, rfl⟩
    set p := bary π
    have hb_beta : bary (beta Λ) = p := hmps.1
    have hb_alpha : bary (alpha Λ) = p := (bary_alpha_eq_bary_beta Λ).trans hb_beta
    have hcont_hp : Continuous (fun q : P Θ => hFun p q.1) :=
      (continuous_hFun p).comp continuous_subtype_val
    have hC_alpha : C_face lam (alpha Λ) =
        ∫ ρ : R Θ, lam (suppP p) * hFun p (bary ρ).1 ∂Λ.1 := by
      unfold C_face M
      rw [hb_alpha, alpha, mapLaw,
        integral_map measurable_bary.aemeasurable hcont_hp.aestronglyMeasurable,
        integral_const_mul]
    have hint1 : Integrable (fun ρ : R Θ => lam (suppP p) * hFun p (bary ρ).1) Λ.1 := by
      refine Integrable.of_bound
        (continuous_const.mul (hcont_hp.comp continuous_bary)).measurable.aestronglyMeasurable
        (lam (suppP p)) (ae_of_all _ fun ρ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hlam (suppP p)) (hFun_nonneg p (bary ρ)))]
      calc lam (suppP p) * hFun p (bary ρ).1 ≤ lam (suppP p) * 1 :=
            mul_le_mul_of_nonneg_left (hFun_le_one p (bary ρ)) (hlam (suppP p))
        _ = lam (suppP p) := mul_one _
    have hint2 : Integrable (C_face lam) Λ.1 :=
      integrable_of_vanish_on_T (fun ρ hρ => C_face_eq_zero_of_mem_T lam hρ) hfin
    have hint_rhs : Integrable (fun ρ : R Θ =>
        lam (suppP p) * ∫ q : P Θ, hFun p q.1 ∂ρ.1) Λ.1 :=
      (integrable_inner_integral_of_nonneg_bounded Λ hcont_hp.measurable
        (fun q => hFun_nonneg p q) (fun q => hFun_le_one p q)).const_mul _
    have hae_sub : ∀ᵐ ρ ∂Λ.1, suppP (bary ρ) ⊆ suppP p := by
      simpa [hb_beta] using ae_suppP_bary_subset Λ
    calc C_face lam π
        = lam (suppP p) * ∫ q : P Θ, hFun p q.1 ∂π.1 := rfl
      _ ≤ lam (suppP p) * ∫ q : P Θ, hFun p q.1 ∂(beta Λ).1 :=
          mul_le_mul_of_nonneg_left
            (hmps.2 (hFun p) (continuous_hFun p).continuousOn (convexOn_hFun p))
            (hlam (suppP p))
      _ = lam (suppP p) * ∫ ρ : R Θ, (∫ q : P Θ, hFun p q.1 ∂ρ.1) ∂Λ.1 := by
          rw [integral_beta_of_nonneg_bounded Λ hcont_hp.measurable
            (fun q => hFun_nonneg p q) (fun q => hFun_le_one p q)]
      _ = ∫ ρ : R Θ, (lam (suppP p) * ∫ q : P Θ, hFun p q.1 ∂ρ.1) ∂Λ.1 :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ ρ : R Θ, (lam (suppP p) * hFun p (bary ρ).1 + C_face lam ρ) ∂Λ.1 :=
          integral_mono_ae hint_rhs (hint1.add hint2)
            (hae_sub.mono fun ρ hρ => pointwise_branch_ineq hlam p ρ hρ)
      _ = (∫ ρ : R Θ, lam (suppP p) * hFun p (bary ρ).1 ∂Λ.1) +
            ∫ ρ : R Θ, C_face lam ρ ∂Λ.1 :=
          integral_add hint1 hint2
      _ = C_face lam (alpha Λ) + ∫ ρ : R Θ, C_face lam ρ ∂Λ.1 := by
          rw [hC_alpha]

end BasicSpaces

/-!
Section 6: Concrete Witness `C_star` on `Θ = Fin 3` and Non-Proportionality to `M`
-/

/-- The face-scale weights on `Fin 3`: `2` on the interior, `1` on edges, `0` on vertices. -/
def lamStar (F : Finset (Fin 3)) : ℝ :=
  if F.card = 3 then 2 else if F.card = 2 then 1 else 0

lemma lamStar_nonneg (F : Finset (Fin 3)) : 0 ≤ lamStar F := by
  unfold lamStar; split_ifs <;> norm_num

/-- The flagship witness cost `C*` on `Θ = Fin 3`. -/
noncomputable def C_star : R (Fin 3) → ℝ := C_face lamStar

/-- Vertices `e_i` of the 2-simplex `P (Fin 3)`. -/
def vertex (i : Fin 3) : P (Fin 3) :=
  ⟨fun j => if j = i then 1 else 0,
    ⟨fun j => by dsimp only; split_ifs <;> norm_num, by simp⟩⟩

/-- Full-revelation law at the uniform interior prior on `Fin 3`. -/
noncomputable def pi3Measure : Measure (P (Fin 3)) :=
  ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (vertex 0) +
  ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (vertex 1) +
  ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (vertex 2)

instance isProbabilityMeasure_pi3Measure : IsProbabilityMeasure pi3Measure := by
  refine ⟨?_⟩
  simp only [pi3Measure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

noncomputable def pi3 : R (Fin 3) := ⟨pi3Measure, inferInstance⟩

/-- Full-revelation law at the uniform edge prior on `{0, 1} ⊆ Fin 3`. -/
noncomputable def pi2Measure : Measure (P (Fin 3)) :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (vertex 0) +
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (vertex 1)

instance isProbabilityMeasure_pi2Measure : IsProbabilityMeasure pi2Measure := by
  refine ⟨?_⟩
  simp only [pi2Measure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

noncomputable def pi2 : R (Fin 3) := ⟨pi2Measure, inferInstance⟩

lemma integral_pi3 {f : P (Fin 3) → ℝ} (hf : Integrable f pi3Measure) :
    ∫ q, f q ∂pi3Measure = (1 / 3 : ℝ) * f (vertex 0) + (1 / 3 : ℝ) * f (vertex 1) +
      (1 / 3 : ℝ) * f (vertex 2) := by
  have h1 : Integrable f (ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (vertex 0)) :=
    hf.mono_measure ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))
  have h2 : Integrable f (ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (vertex 1)) :=
    hf.mono_measure ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl))
  have h3 : Integrable f (ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (vertex 2)) :=
    hf.mono_measure (Measure.le_add_left le_rfl)
  rw [pi3Measure, integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]

lemma integral_pi2 {f : P (Fin 3) → ℝ} (hf : Integrable f pi2Measure) :
    ∫ q, f q ∂pi2Measure = (1 / 2 : ℝ) * f (vertex 0) + (1 / 2 : ℝ) * f (vertex 1) := by
  have h1 : Integrable f (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (vertex 0)) :=
    hf.mono_measure (Measure.le_add_right le_rfl)
  have h2 : Integrable f (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (vertex 1)) :=
    hf.mono_measure (Measure.le_add_left le_rfl)
  rw [pi2Measure, integral_add_measure h1 h2]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]

lemma bary_pi3 (θ : Fin 3) : (bary pi3).1 θ = 1 / 3 := by
  rw [bary_apply]
  change ∫ q : P (Fin 3), q.1 θ ∂pi3Measure = 1 / 3
  rw [integral_pi3 (integrable_coord pi3 θ)]
  fin_cases θ <;> simp [vertex]

lemma suppP_bary_pi3 : suppP (bary pi3) = Finset.univ := by
  ext θ
  rw [mem_suppP, bary_pi3]
  simp

lemma M_pi3 : M pi3 = 1 := by
  unfold M
  change ∫ q : P (Fin 3), hFun (bary pi3) q.1 ∂pi3Measure = 1
  rw [integral_pi3 (integrable_hFun (bary pi3) pi3)]
  have hv : ∀ i : Fin 3, hFun (bary pi3) (vertex i).1 = 1 := by
    intro i
    have hinf0 : (suppP (bary pi3)).inf' (suppP_nonempty (bary pi3))
        (fun θ => (vertex i).1 θ / (bary pi3).1 θ) = 0 := by
      apply le_antisymm _ (inf'_ratio_nonneg (bary pi3) (vertex i))
      have hex : ∃ j : Fin 3, j ≠ i := by
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      rcases hex with ⟨j, hji⟩
      have hj : j ∈ suppP (bary pi3) := by rw [suppP_bary_pi3]; exact Finset.mem_univ j
      calc (suppP (bary pi3)).inf' (suppP_nonempty (bary pi3))
              (fun θ => (vertex i).1 θ / (bary pi3).1 θ)
          ≤ (vertex i).1 j / (bary pi3).1 j :=
            Finset.inf'_le (fun θ => (vertex i).1 θ / (bary pi3).1 θ) hj
        _ = 0 := by simp [vertex, hji]
    unfold hFun
    linarith
  rw [hv 0, hv 1, hv 2]
  norm_num

lemma C_star_pi3 : C_star pi3 = 2 := by
  unfold C_star C_face
  rw [suppP_bary_pi3, M_pi3, lamStar]
  simp

lemma bary_pi2 (θ : Fin 3) : (bary pi2).1 θ = if θ = 2 then 0 else 1 / 2 := by
  rw [bary_apply]
  change ∫ q : P (Fin 3), q.1 θ ∂pi2Measure = if θ = 2 then 0 else 1 / 2
  rw [integral_pi2 (integrable_coord pi2 θ)]
  fin_cases θ <;> simp [vertex]

lemma suppP_bary_pi2 : suppP (bary pi2) = ({0, 1} : Finset (Fin 3)) := by
  ext θ
  rw [mem_suppP, bary_pi2]
  fin_cases θ <;> norm_num

lemma M_pi2 : M pi2 = 1 := by
  unfold M
  change ∫ q : P (Fin 3), hFun (bary pi2) q.1 ∂pi2Measure = 1
  rw [integral_pi2 (integrable_hFun (bary pi2) pi2)]
  have hv0 : hFun (bary pi2) (vertex 0).1 = 1 := by
    have hinf0 : (suppP (bary pi2)).inf' (suppP_nonempty (bary pi2))
        (fun θ => (vertex 0).1 θ / (bary pi2).1 θ) = 0 := by
      apply le_antisymm _ (inf'_ratio_nonneg (bary pi2) (vertex 0))
      have h1 : (1 : Fin 3) ∈ suppP (bary pi2) := by rw [suppP_bary_pi2]; simp
      calc (suppP (bary pi2)).inf' (suppP_nonempty (bary pi2))
              (fun θ => (vertex 0).1 θ / (bary pi2).1 θ)
          ≤ (vertex 0).1 1 / (bary pi2).1 1 :=
            Finset.inf'_le (fun θ => (vertex 0).1 θ / (bary pi2).1 θ) h1
        _ = 0 := by simp [vertex]
    unfold hFun; linarith
  have hv1 : hFun (bary pi2) (vertex 1).1 = 1 := by
    have hinf0 : (suppP (bary pi2)).inf' (suppP_nonempty (bary pi2))
        (fun θ => (vertex 1).1 θ / (bary pi2).1 θ) = 0 := by
      apply le_antisymm _ (inf'_ratio_nonneg (bary pi2) (vertex 1))
      have h0 : (0 : Fin 3) ∈ suppP (bary pi2) := by rw [suppP_bary_pi2]; simp
      calc (suppP (bary pi2)).inf' (suppP_nonempty (bary pi2))
              (fun θ => (vertex 1).1 θ / (bary pi2).1 θ)
          ≤ (vertex 1).1 0 / (bary pi2).1 0 :=
            Finset.inf'_le (fun θ => (vertex 1).1 θ / (bary pi2).1 θ) h0
        _ = 0 := by simp [vertex]
    unfold hFun; linarith
  rw [hv0, hv1]
  norm_num

lemma C_star_pi2 : C_star pi2 = 1 := by
  unfold C_star C_face
  rw [suppP_bary_pi2, M_pi2, lamStar]
  simp

lemma C_star_not_proportional_to_M :
    ¬ ∃ lam : ℝ, 0 < lam ∧ ∀ π : R (Fin 3), C_star π = lam * M π := by
  rintro ⟨lam, _, h⟩
  have h3 := h pi3
  have h2 := h pi2
  rw [C_star_pi3, M_pi3, mul_one] at h3
  rw [C_star_pi2, M_pi2, mul_one] at h2
  linarith

/-!
Section 7: Headline Theorem: Affirmative Resolution of FE-279
-/

/-- **FE-279**: There exists a finite state set `Θ` with `|Θ| ≥ 2` and a finite nonnegative cost
`C : R Θ → ℝ` vanishing on point masses `T Θ`, positive somewhere, satisfying the two-round
sequential fixed-point equation `Ψ(C) = C` pointwise on all of `R Θ`, and satisfying
identical-support prior invariance for all Polish-signal experiments, yet not of the form `λ M`
for any single `λ > 0`. -/
theorem fe279_proof.{u} :
    ∃ (Θ : Type) (_ : Fintype Θ),
      2 ≤ Fintype.card Θ ∧
      ∃ C : R Θ → ℝ,
        (∀ π, 0 ≤ C π) ∧
        (∀ π ∈ T Θ, C π = 0) ∧
        (∃ π, 0 < C π) ∧
        (∀ π, Psi C π = C π) ∧
        PriorInvariant.{u} C ∧
        ¬ ∃ lam : ℝ, 0 < lam ∧ ∀ π, C π = lam * M π := by
  refine ⟨Fin 3, inferInstance, by decide, C_star, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact C_face_nonneg lamStar_nonneg
  · exact fun π hπ => C_face_eq_zero_of_mem_T lamStar hπ
  · exact ⟨pi3, by rw [C_star_pi3]; norm_num⟩
  · exact Psi_C_face lamStar_nonneg
  · exact C_face_priorInvariant lamStar
  · exact C_star_not_proportional_to_M

end FE279

#print axioms FE279.fe279_proof
