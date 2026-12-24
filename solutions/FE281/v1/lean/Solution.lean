import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
FE-281: Does optimizing incremental learning twice change its cost?

Complete, self-contained formalization of the disproof of FE-281 (Theorem 2).
For every finite state space `Θ` with `2 ≤ Fintype.card Θ` (and explicitly for `Fin 2`),
we construct a direct cost `C : Cost Θ` vanishing on point masses and a two-point belief
distribution `π : Law Θ` such that:
* `I C π = 1 / 18`
* `I (I C) π = ⊤`
* hence `I (I C) π ≠ I C π`.
-/

noncomputable section

open scoped BigOperators Topology ENNReal NNReal
open MeasureTheory Set Filter TopologicalSpace

namespace FE281

section
open Classical

/-! ## Section 1: State space, simplex, laws, weak topology, and Borel structure -/

section CoreDefs

variable {Θ : Type*} [Fintype Θ]

/-- The probability simplex `P(Θ)` as a subset of `Θ → ℝ`. For finite `Θ`, the product
topology on `Θ → ℝ` coincides with the Euclidean topology. -/
def simplexSet (Θ : Type*) [Fintype Θ] : Set (Θ → ℝ) :=
  { p | (∀ θ, 0 ≤ p θ) ∧ ∑ θ, p θ = 1 }

/-- The probability simplex `P(Θ)` equipped with the relative Euclidean topology. -/
abbrev Simplex (Θ : Type*) [Fintype Θ] := simplexSet Θ

lemma simplex_nonneg (p : Simplex Θ) (θ : Θ) : 0 ≤ p.1 θ := p.2.1 θ

lemma simplex_sum_eq_one (p : Simplex Θ) : ∑ θ, p.1 θ = 1 := p.2.2

lemma simplex_le_one (p : Simplex Θ) (θ : Θ) : p.1 θ ≤ 1 := by
  rw [← p.2.2]
  exact Finset.single_le_sum (fun η _ => p.2.1 η) (Finset.mem_univ θ)

lemma isClosed_simplexSet (Θ : Type*) [Fintype Θ] : IsClosed (simplexSet Θ) := by
  have h1 : IsClosed { p : Θ → ℝ | ∀ θ, 0 ≤ p θ } := by
    have : { p : Θ → ℝ | ∀ θ, 0 ≤ p θ } = ⋂ θ, { p : Θ → ℝ | 0 ≤ p θ } := by
      ext p; simp
    rw [this]
    exact isClosed_iInter fun θ => isClosed_le continuous_const (continuous_apply θ)
  have h2 : IsClosed { p : Θ → ℝ | ∑ θ, p θ = 1 } :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

lemma isCompact_simplexSet (Θ : Type*) [Fintype Θ] : IsCompact (simplexSet Θ) := by
  have hsub : simplexSet Θ ⊆ Set.univ.pi (fun _ : Θ => Set.Icc (0 : ℝ) 1) := by
    intro p hp θ _
    exact ⟨hp.1 θ, hp.2 ▸ Finset.single_le_sum (fun η _ => hp.1 η) (Finset.mem_univ θ)⟩
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    (isClosed_simplexSet Θ) hsub

instance instCompactSpaceSimplex (Θ : Type*) [Fintype Θ] : CompactSpace (Simplex Θ) :=
  isCompact_iff_compactSpace.mp (isCompact_simplexSet Θ)

lemma convex_simplexSet (Θ : Type*) [Fintype Θ] : Convex ℝ (simplexSet Θ) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun θ => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hp.1 θ)) (mul_nonneg hb (hq.1 θ))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]
    linarith

/-- Borel probability laws on a measurable space `X`. -/
abbrev ProbLaw (X : Type*) [MeasurableSpace X] :=
  { μ : Measure X // IsProbabilityMeasure μ }

instance {X : Type*} [MeasurableSpace X] (μ : ProbLaw X) : IsProbabilityMeasure μ.1 := μ.2

/-- Dirac point mass as a probability law. -/
def diracLaw {X : Type*} [MeasurableSpace X] (x : X) : ProbLaw X :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

/-- Pushforward of a probability law along a measurable map. -/
def mapLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbLaw X) {f : X → Y} (hf : Measurable f) : ProbLaw Y :=
  ⟨μ.1.map f, ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

/-- Closed topological support of a measure. -/
def measureSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) : Set X :=
  { x : X | ∀ U : Set X, IsOpen U → x ∈ U → 0 < μ U }

lemma isClosed_measureSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : IsClosed (measureSupport μ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, measureSupport, Set.mem_ofPred_eq, not_forall, not_lt,
    nonpos_iff_eq_zero] at hx
  rcases hx with ⟨U, hUopen, hxU, hU0⟩
  refine Filter.mem_of_superset (hUopen.mem_nhds hxU) ?_
  intro y hy hyS
  exact (hyS U hUopen hy).ne' hU0

lemma measureSupport_subset_of_isClosed {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {F : Set X} (hF : IsClosed F) (hF0 : μ Fᶜ = 0) :
    measureSupport μ ⊆ F := by
  intro x hx
  by_contra hxF
  exact (hx Fᶜ hF.isOpen_compl hxF).ne' hF0

lemma measure_compl_measureSupport {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) :
    μ (measureSupport μ)ᶜ = 0 := by
  obtain ⟨B, hBcount, _, hBbasis⟩ := exists_countable_basis X
  have hcov : (measureSupport μ)ᶜ ⊆ ⋃ b ∈ { b ∈ B | μ b = 0 }, b := by
    intro x hx
    simp only [Set.mem_compl_iff, measureSupport, Set.mem_ofPred_eq, not_forall, not_lt,
      nonpos_iff_eq_zero] at hx
    rcases hx with ⟨U, hUopen, hxU, hU0⟩
    rcases hBbasis.exists_subset_of_mem_open hxU hUopen with ⟨b, hbB, hxb, hbU⟩
    exact Set.mem_biUnion ⟨hbB, le_antisymm ((measure_mono hbU).trans hU0.le) zero_le⟩ hxb
  refine le_antisymm ((measure_mono hcov).trans ?_) zero_le
  have hsubcount : ({ b ∈ B | μ b = 0 } : Set (Set X)).Countable :=
    hBcount.mono fun _ h => h.1
  calc μ (⋃ b ∈ { b ∈ B | μ b = 0 }, b)
      ≤ ∑' b : { b ∈ B | μ b = 0 }, μ b.1 := by
        rw [Set.biUnion_eq_iUnion]
        have : Countable { b ∈ B | μ b = 0 } := hsubcount.to_subtype
        exact measure_iUnion_le _
    _ = 0 := by simp [tsum_eq_zero_iff]

/-- The space `R(Θ)` of Borel probability laws on `P(Θ)`. -/
abbrev Law (Θ : Type*) [Fintype Θ] := ProbLaw (Simplex Θ)

/-- Weak topology on `R(Θ)`: coarsest topology making `ρ ↦ ∫ p, f p ∂ρ` continuous
for every continuous function `f : C(Simplex Θ, ℝ)`. -/
instance instTopologicalSpaceLaw (Θ : Type*) [Fintype Θ] : TopologicalSpace (Law Θ) :=
  ⨅ (f : C(Simplex Θ, ℝ)),
    TopologicalSpace.induced (fun ρ : Law Θ => ∫ p : Simplex Θ, f p ∂ρ.1) inferInstance

lemma continuous_integral_law (f : C(Simplex Θ, ℝ)) :
    Continuous (fun ρ : Law Θ => ∫ p : Simplex Θ, f p ∂ρ.1) := by
  rw [continuous_iff_le_induced]
  exact iInf_le _ f

lemma continuous_iff_forall_continuous_integral_law {X : Type*} [TopologicalSpace X]
    {g : X → Law Θ} :
    Continuous g ↔ ∀ f : C(Simplex Θ, ℝ), Continuous (fun x => ∫ p : Simplex Θ, f p ∂(g x).1) := by
  simp only [continuous_iff_le_induced, instTopologicalSpaceLaw, induced_iInf,
    induced_compose, le_iInf_iff]
  rfl

lemma integrable_continuous_simplex (π : Law Θ) {f : Simplex Θ → ℝ} (hf : Continuous f) :
    Integrable f π.1 :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Coordinate projection on `Simplex Θ` as a continuous map. -/
def simplexCoord (Θ : Type*) [Fintype Θ] (θ : Θ) : C(Simplex Θ, ℝ) :=
  ⟨fun p => p.1 θ, (continuous_apply θ).comp continuous_subtype_val⟩

/-- Rational multivariate polynomials evaluated on `Simplex Θ`. -/
def ratPoly (Θ : Type*) [Fintype Θ] (L : List (ℚ × (Θ → ℕ))) : C(Simplex Θ, ℝ) :=
  (L.map fun cm => (cm.1 : ℝ) • ∏ θ : Θ, (simplexCoord Θ θ) ^ (cm.2 θ)).sum

lemma ratPoly_append (L₁ L₂ : List (ℚ × (Θ → ℕ))) :
    ratPoly Θ (L₁ ++ L₂) = ratPoly Θ L₁ + ratPoly Θ L₂ := by
  simp [ratPoly, List.map_append, List.sum_append]

lemma ratPoly_mul (L₁ L₂ : List (ℚ × (Θ → ℕ))) :
    ratPoly Θ (L₁.flatMap fun cm₁ => L₂.map fun cm₂ => (cm₁.1 * cm₂.1, cm₁.2 + cm₂.2)) =
      ratPoly Θ L₁ * ratPoly Θ L₂ := by
  induction L₁ generalizing L₂ with
  | nil => simp [ratPoly]
  | cons a t ih =>
    simp only [List.flatMap_cons, ratPoly_append, ih]
    have hcons : ratPoly Θ (a :: t) = ratPoly Θ [a] + ratPoly Θ t := by
      simpa using ratPoly_append [a] t
    rw [hcons, add_mul]
    congr 1
    induction L₂ with
    | nil => simp [ratPoly]
    | cons b s ih2 =>
      simp only [List.map_cons]
      have hcons2 : ratPoly Θ (b :: s) = ratPoly Θ [b] + ratPoly Θ s := by
        simpa using ratPoly_append [b] s
      have hcons3 : ratPoly Θ ((a.1 * b.1, a.2 + b.2) ::
          (s.map fun cm₂ => (a.1 * cm₂.1, a.2 + cm₂.2))) =
          ratPoly Θ [(a.1 * b.1, a.2 + b.2)] +
            ratPoly Θ (s.map fun cm₂ => (a.1 * cm₂.1, a.2 + cm₂.2)) := by
        simpa using ratPoly_append [(a.1 * b.1, a.2 + b.2)]
          (s.map fun cm₂ => (a.1 * cm₂.1, a.2 + cm₂.2))
      rw [hcons2, mul_add, hcons3, ih2]
      congr 1
      ext p
      simp only [ratPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
        ContinuousMap.prod_apply, ContinuousMap.pow_apply, Pi.add_apply, Rat.cast_mul, pow_add,
        Finset.prod_mul_distrib]
      ring

lemma denseRange_ratPoly (Θ : Type*) [Fintype Θ] : DenseRange (ratPoly Θ) := by
  let S : Set C(Simplex Θ, ℝ) := Set.range (ratPoly Θ)
  let A : Subalgebra ℝ C(Simplex Θ, ℝ) :=
    { carrier := closure S
      mul_mem' := by
        intro f g hf hg
        have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
          rintro _ ⟨L₁, rfl⟩ _ ⟨L₂, rfl⟩
          exact ⟨_, ratPoly_mul L₁ L₂⟩
        have hmap : Set.MapsTo (fun p : C(Simplex Θ, ℝ) × C(Simplex Θ, ℝ) => p.1 * p.2)
            (S ×ˢ S) S := fun p hp => hmul p.1 hp.1 p.2 hp.2
        have hcl := hmap.closure continuous_mul
        rw [closure_prod_eq] at hcl
        exact hcl (Set.mk_mem_prod hf hg)
      one_mem' := by
        refine subset_closure ⟨[(1, 0)], ?_⟩
        ext p; simp [ratPoly]
      add_mem' := by
        intro f g hf hg
        have hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := by
          rintro _ ⟨L₁, rfl⟩ _ ⟨L₂, rfl⟩
          exact ⟨_, ratPoly_append L₁ L₂⟩
        have hmap : Set.MapsTo (fun p : C(Simplex Θ, ℝ) × C(Simplex Θ, ℝ) => p.1 + p.2)
            (S ×ˢ S) S := fun p hp => hadd p.1 hp.1 p.2 hp.2
        have hcl := hmap.closure continuous_add
        rw [closure_prod_eq] at hcl
        exact hcl (Set.mk_mem_prod hf hg)
      zero_mem' := by
        refine subset_closure ⟨[], ?_⟩
        ext p; simp [ratPoly]
      algebraMap_mem' := by
        intro r
        have hcont : Continuous (fun x : ℝ => (algebraMap ℝ C(Simplex Θ, ℝ)) x) := by
          rw [Metric.continuous_iff]
          intro x ε hε
          refine ⟨ε, hε, fun y hy => ?_⟩
          refine lt_of_le_of_lt ?_ hy
          exact (ContinuousMap.dist_le dist_nonneg).mpr fun p => le_rfl
        have hmem : ∀ q : ℚ, (algebraMap ℝ C(Simplex Θ, ℝ)) (q : ℝ) ∈ S := fun q => by
          refine ⟨[(q, 0)], ?_⟩
          ext p; simp [ratPoly]
        have hr : r ∈ closure (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast r
        have hcl : (algebraMap ℝ C(Simplex Θ, ℝ)) r ∈
            closure ((algebraMap ℝ C(Simplex Θ, ℝ)) '' Set.range ((↑) : ℚ → ℝ)) :=
          image_closure_subset_closure_image hcont ⟨r, hr, rfl⟩
        refine closure_mono ?_ hcl
        rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
        exact hmem q }
  have hsep : A.SeparatesPoints := by
    intro p q hpq
    have hne : ∃ θ : Θ, p.1 θ ≠ q.1 θ := by
      by_contra hall
      push Not at hall
      exact hpq (Subtype.ext (funext hall))
    rcases hne with ⟨θ, hθ⟩
    refine ⟨simplexCoord Θ θ, ⟨simplexCoord Θ θ, ?_, rfl⟩, hθ⟩
    refine subset_closure ⟨[(1, fun η => if η = θ then 1 else 0)], ?_⟩
    ext x
    simp only [ratPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Rat.cast_one, one_smul, ContinuousMap.prod_apply, ContinuousMap.pow_apply]
    rw [Finset.prod_eq_single θ]
    · simp
    · intro η _ hη; simp [hη]
    · intro h; exact False.elim (h (Finset.mem_univ θ))
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  intro f
  have hf : f ∈ (A.topologicalClosure : Set C(Simplex Θ, ℝ)) := by
    rw [htop]; trivial
  simpa [A, Subalgebra.topologicalClosure_coe, closure_closure] using hf

/-- Embedding of `Law Θ` into `List (ℚ × (Θ → ℕ)) → ℝ` via integration of rational polynomials. -/
def polyEmbed (Θ : Type*) [Fintype Θ] (ρ : Law Θ) (L : List (ℚ × (Θ → ℕ))) : ℝ :=
  ∫ p : Simplex Θ, ratPoly Θ L p ∂ρ.1

lemma topology_law_eq_induced_polyEmbed (Θ : Type*) [Fintype Θ] :
    instTopologicalSpaceLaw Θ =
      TopologicalSpace.induced (polyEmbed Θ) inferInstance := by
  refine le_antisymm ?_ ?_
  · rw [← continuous_iff_le_induced]
    exact continuous_pi fun L => continuous_integral_law (ratPoly Θ L)
  · simp only [instTopologicalSpaceLaw, le_iInf_iff]
    intro f
    rw [← continuous_iff_le_induced]
    let tInd : TopologicalSpace (Law Θ) := TopologicalSpace.induced (polyEmbed Θ) inferInstance
    change @Continuous (Law Θ) ℝ tInd inferInstance (fun ρ => ∫ p, f p ∂ρ.1)
    rw [@continuous_iff_continuousAt (Law Θ) ℝ tInd inferInstance]
    intro ρ₀
    change Tendsto (fun ρ : Law Θ => ∫ p, f p ∂ρ.1) (@nhds (Law Θ) tInd ρ₀)
      (𝓝 (∫ p, f p ∂ρ₀.1))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hdense := Metric.mem_closure_range_iff.mp (denseRange_ratPoly Θ f) (ε / 3) (by linarith)
    rcases hdense with ⟨L, hLf⟩
    have hbound : ∀ p : Simplex Θ, |f p - ratPoly Θ L p| < ε / 3 := fun p => by
      have h1 := ContinuousMap.norm_coe_le_norm (f - ratPoly Θ L) p
      rw [← dist_eq_norm] at h1
      simpa [Real.norm_eq_abs] using h1.trans_lt hLf
    let U : Set (Law Θ) := (fun ρ => polyEmbed Θ ρ L) ⁻¹' Metric.ball (polyEmbed Θ ρ₀ L) (ε / 3)
    have hUopen : IsOpen[tInd] U := by
      have hcont : @Continuous (Law Θ) ℝ tInd inferInstance (fun ρ => polyEmbed Θ ρ L) :=
        (continuous_apply L).comp (@continuous_induced_dom _ _ (polyEmbed Θ) inferInstance)
      exact Metric.isOpen_ball.preimage hcont
    have hρ₀U : ρ₀ ∈ U := by
      simp [U, Metric.mem_ball, show 0 < ε / 3 by linarith]
    refine Filter.mem_of_superset (hUopen.mem_nhds hρ₀U) ?_
    intro ρ hρU
    simp only [U, Set.mem_preimage, Metric.mem_ball, Real.dist_eq, polyEmbed] at hρU
    change dist (∫ p, f p ∂ρ.1) (∫ p, f p ∂ρ₀.1) < ε
    rw [Real.dist_eq]
    have hdiff_ρ : |∫ p, f p ∂ρ.1 - ∫ p, ratPoly Θ L p ∂ρ.1| ≤ ε / 3 := by
      rw [← integral_sub (integrable_continuous_simplex ρ f.continuous)
        (integrable_continuous_simplex ρ (ratPoly Θ L).continuous)]
      calc |∫ p, (f p - ratPoly Θ L p) ∂ρ.1|
          ≤ ∫ p, |f p - ratPoly Θ L p| ∂ρ.1 := abs_integral_le_integral_abs
        _ ≤ ∫ _, (ε / 3 : ℝ) ∂ρ.1 := by
            refine integral_mono
              ((integrable_continuous_simplex ρ f.continuous).sub
                (integrable_continuous_simplex ρ (ratPoly Θ L).continuous)).abs
              (integrable_const _) (fun p => (hbound p).le)
        _ = ε / 3 := by simp
    have hdiff_ρ₀ : |∫ p, ratPoly Θ L p ∂ρ₀.1 - ∫ p, f p ∂ρ₀.1| ≤ ε / 3 := by
      rw [abs_sub_comm, ← integral_sub (integrable_continuous_simplex ρ₀ f.continuous)
        (integrable_continuous_simplex ρ₀ (ratPoly Θ L).continuous)]
      calc |∫ p, (f p - ratPoly Θ L p) ∂ρ₀.1|
          ≤ ∫ p, |f p - ratPoly Θ L p| ∂ρ₀.1 := abs_integral_le_integral_abs
        _ ≤ ∫ _, (ε / 3 : ℝ) ∂ρ₀.1 := by
            refine integral_mono
              ((integrable_continuous_simplex ρ₀ f.continuous).sub
                (integrable_continuous_simplex ρ₀ (ratPoly Θ L).continuous)).abs
              (integrable_const _) (fun p => (hbound p).le)
        _ = ε / 3 := by simp
    have htri2 := abs_add_le
      (∫ p, ratPoly Θ L p ∂ρ.1 - ∫ p, ratPoly Θ L p ∂ρ₀.1)
      (∫ p, ratPoly Θ L p ∂ρ₀.1 - ∫ p, f p ∂ρ₀.1)
    have htri : |∫ p, f p ∂ρ.1 - ∫ p, f p ∂ρ₀.1| ≤
        |∫ p, f p ∂ρ.1 - ∫ p, ratPoly Θ L p ∂ρ.1| +
        |∫ p, ratPoly Θ L p ∂ρ.1 - ∫ p, ratPoly Θ L p ∂ρ₀.1| +
        |∫ p, ratPoly Θ L p ∂ρ₀.1 - ∫ p, f p ∂ρ₀.1| := by
      calc |∫ p, f p ∂ρ.1 - ∫ p, f p ∂ρ₀.1|
          = |(∫ p, f p ∂ρ.1 - ∫ p, ratPoly Θ L p ∂ρ.1) +
             ((∫ p, ratPoly Θ L p ∂ρ.1 - ∫ p, ratPoly Θ L p ∂ρ₀.1) +
              (∫ p, ratPoly Θ L p ∂ρ₀.1 - ∫ p, f p ∂ρ₀.1))| := by ring_nf
        _ ≤ |∫ p, f p ∂ρ.1 - ∫ p, ratPoly Θ L p ∂ρ.1| +
            |(∫ p, ratPoly Θ L p ∂ρ.1 - ∫ p, ratPoly Θ L p ∂ρ₀.1) +
             (∫ p, ratPoly Θ L p ∂ρ₀.1 - ∫ p, f p ∂ρ₀.1)| := abs_add_le _ _
        _ ≤ _ := by linarith
    linarith

instance instSecondCountableTopologyLaw (Θ : Type*) [Fintype Θ] :
    SecondCountableTopology (Law Θ) :=
  Topology.IsInducing.secondCountableTopology (f := polyEmbed Θ)
    ⟨topology_law_eq_induced_polyEmbed Θ⟩

/-- Continuous bump sequence approximating the indicator of a nonempty closed set `F` from above. -/
def closedApprox (F : Set (Simplex Θ)) (n : ℕ) : C(Simplex Θ, ℝ) :=
  ⟨fun p => max (1 - (n : ℝ) * Metric.infDist p F) 0,
    (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F))).max
      continuous_const⟩

lemma measure_closed_eq_iInf_integral {F : Set (Simplex Θ)} (hF : IsClosed F) (hFne : F.Nonempty)
    (ρ : Law Θ) :
    ρ.1 F = ⨅ n : ℕ, ENNReal.ofReal (∫ p : Simplex Θ, closedApprox F n p ∂ρ.1) := by
  have hbound : ∀ n p, ‖closedApprox F n p‖ ≤ (1 : ℝ) := fun n p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have hnn : 0 ≤ (n : ℝ) * Metric.infDist p F :=
      mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg
    exact max_le (sub_le_self 1 hnn) zero_le_one
  have htend_pt : ∀ p : Simplex Θ,
      Tendsto (fun n : ℕ => closedApprox F n p) atTop (𝓝 (F.indicator (1 : Simplex Θ → ℝ) p)) := by
    intro p
    by_cases hp : p ∈ F
    · have hd : Metric.infDist p F = 0 := Metric.infDist_zero_of_mem hp
      have hconst : (fun n : ℕ => closedApprox F n p) = fun _ => (1 : ℝ) := by
        funext n; simp [closedApprox, hd]
      rw [hconst, Set.indicator_of_mem hp]
      exact tendsto_const_nhds
    · have hd_pos : 0 < Metric.infDist p F :=
        lt_of_le_of_ne Metric.infDist_nonneg
          (Ne.symm fun h0 => hp ((hF.mem_iff_infDist_zero hFne).mpr h0))
      rw [Set.indicator_of_notMem hp]
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / Metric.infDist p F)) ?_
      intro n hn
      simp only [closedApprox, ContinuousMap.coe_mk, max_eq_right_iff]
      have h1 : 1 / Metric.infDist p F ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      have h2 : 1 ≤ (n : ℝ) * Metric.infDist p F := by
        rwa [div_le_iff₀ hd_pos] at h1
      linarith
  have htend_int : Tendsto (fun n : ℕ => ∫ p : Simplex Θ, closedApprox F n p ∂ρ.1)
      atTop (𝓝 (∫ p : Simplex Θ, F.indicator (1 : Simplex Θ → ℝ) p ∂ρ.1)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (closedApprox F n).continuous.aestronglyMeasurable)
      (integrable_const _)
      (fun n => Filter.Eventually.of_forall (hbound n))
      (Filter.Eventually.of_forall htend_pt)
  have hint_ind : ∫ p : Simplex Θ, F.indicator (1 : Simplex Θ → ℝ) p ∂ρ.1 = (ρ.1 F).toReal := by
    rw [integral_indicator_one hF.measurableSet]
    rfl
  rw [hint_ind] at htend_int
  have hanti : Antitone (fun n : ℕ => ∫ p : Simplex Θ, closedApprox F n p ∂ρ.1) := by
    intro m n hmn
    refine integral_mono (integrable_continuous_simplex ρ (closedApprox F n).continuous)
      (integrable_continuous_simplex ρ (closedApprox F m).continuous) ?_
    intro p
    simp only [closedApprox, ContinuousMap.coe_mk]
    refine max_le_max_right 0 ?_
    have hle : (m : ℝ) * Metric.infDist p F ≤ (n : ℝ) * Metric.infDist p F :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) Metric.infDist_nonneg
    linarith
  have hanti_enn : Antitone (fun n : ℕ => ENNReal.ofReal (∫ p, closedApprox F n p ∂ρ.1)) :=
    fun m n hmn => ENNReal.ofReal_le_ofReal (hanti hmn)
  have htend_enn : Tendsto (fun n : ℕ => ENNReal.ofReal (∫ p, closedApprox F n p ∂ρ.1))
      atTop (𝓝 (ρ.1 F)) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto (ρ.1 F).toReal).comp htend_int
    rwa [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
  exact tendsto_nhds_unique htend_enn (tendsto_atTop_iInf hanti_enn)

lemma law_eq_of_forall_integral_eq {μ ν : Law Θ}
    (h : ∀ f : C(Simplex Θ, ℝ), ∫ p, f p ∂μ.1 = ∫ p, f p ∂ν.1) : μ = ν := by
  have hclosed : ∀ F : Set (Simplex Θ), IsClosed F → μ.1 F = ν.1 F := by
    intro F hF
    by_cases hne : F.Nonempty
    · rw [measure_closed_eq_iInf_integral hF hne μ, measure_closed_eq_iInf_integral hF hne ν]
      congr 1; funext n; rw [h (closedApprox F n)]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  have hopen : ∀ U : Set (Simplex Θ), IsOpen U → μ.1 U = ν.1 U := by
    intro U hU
    have hcompl := hclosed Uᶜ hU.isClosed_compl
    have hμ : μ.1 U + μ.1 Uᶜ = 1 := by
      rw [measure_add_measure_compl hU.measurableSet, measure_univ]
    have hν : ν.1 U + ν.1 Uᶜ = 1 := by
      rw [measure_add_measure_compl hU.measurableSet, measure_univ]
    have hμ_eq : μ.1 U = 1 - μ.1 Uᶜ := by
      rw [← hμ, ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
    have hν_eq : ν.1 U = 1 - ν.1 Uᶜ := by
      rw [← hν, ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
    rw [hμ_eq, hν_eq, hcompl]
  apply Subtype.ext
  ext s hs
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => μ.1 t = ν.1 t)
    (s := { U : Set (Simplex Θ) | IsOpen U })
    (BorelSpace.measurable_eq (α := Simplex Θ))
    (fun _ hU _ hV _ => IsOpen.inter (by simpa using hU) (by simpa using hV)) ?_ ?_ ?_ ?_ s hs
  · simp
  · exact hopen
  · intro t ht hteq
    rw [measure_compl ht (measure_ne_top _ _), measure_compl ht (measure_ne_top _ _),
      measure_univ, measure_univ, hteq]
  · intro f hdisj hfm hf
    rw [measure_iUnion hdisj hfm, measure_iUnion hdisj hfm]
    congr 1; funext i; exact hf i

instance instT2SpaceLaw (Θ : Type*) [Fintype Θ] : T2Space (Law Θ) := by
  refine ⟨fun μ ν hne => ?_⟩
  have hex : ∃ f : C(Simplex Θ, ℝ), ∫ p, f p ∂μ.1 ≠ ∫ p, f p ∂ν.1 := by
    by_contra hall
    push Not at hall
    exact hne (law_eq_of_forall_integral_eq hall)
  rcases hex with ⟨f, hf⟩
  rcases t2_separation hf with ⟨u, v, hu, hv, hμu, hνv, hdisj⟩
  exact ⟨_, _, hu.preimage (continuous_integral_law f), hv.preimage (continuous_integral_law f),
    hμu, hνv, hdisj.preimage _⟩

/-- On the compact metrizable simplex `P(Θ)`, the Giry σ-algebra on `Law Θ`
coincides with the Borel σ-algebra of the weak topology. -/
instance instBorelSpaceLaw (Θ : Type*) [Fintype Θ] : BorelSpace (Law Θ) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · -- Direction 1: Giry ≤ borel (Law Θ)
    change MeasurableSpace.comap Subtype.val Measure.instMeasurableSpace ≤ borel (Law Θ)
    rw [Measure.instMeasurableSpace, MeasurableSpace.comap_iSup]
    refine iSup_le fun s => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hs => ?_
    rw [MeasurableSpace.comap_comp]
    refine @Measurable.comap_le (Law Θ) ℝ≥0∞ (borel (Law Θ)) inferInstance
      (fun ρ : Law Θ => ρ.1 s) ?_
    let : MeasurableSpace (Law Θ) := borel (Law Θ)
    have : BorelSpace (Law Θ) := ⟨rfl⟩
    have hclosed : ∀ F : Set (Simplex Θ), IsClosed F →
        Measurable (fun ρ : Law Θ => ρ.1 F) := by
      intro F hF
      by_cases hne : F.Nonempty
      · have heq : (fun ρ : Law Θ => ρ.1 F) =
            fun ρ : Law Θ => ⨅ n : ℕ, ENNReal.ofReal (∫ p, closedApprox F n p ∂ρ.1) := by
          funext ρ; exact measure_closed_eq_iInf_integral hF hne ρ
        rw [heq]
        exact Measurable.iInf fun n =>
          (ENNReal.continuous_ofReal.comp (continuous_integral_law (closedApprox F n))).measurable
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        simp
    refine MeasurableSpace.induction_on_inter
      (C := fun t _ => Measurable (fun ρ : Law Θ => ρ.1 t))
      (s := { U : Set (Simplex Θ) | IsOpen U })
      (BorelSpace.measurable_eq (α := Simplex Θ))
      (fun _ hU _ hV _ => IsOpen.inter (by simpa using hU) (by simpa using hV)) ?_ ?_ ?_ ?_ s hs
    · simp
    · intro U hU
      have heq : (fun ρ : Law Θ => ρ.1 U) = fun ρ : Law Θ => (1 : ℝ≥0∞) - ρ.1 Uᶜ := by
        funext ρ
        have hsum : ρ.1 U + ρ.1 Uᶜ = 1 := by
          rw [measure_add_measure_compl hU.measurableSet, measure_univ]
        rw [← hsum, ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
      rw [heq]
      exact measurable_const.sub (hclosed Uᶜ hU.isClosed_compl)
    · intro t ht htm
      have heq : (fun ρ : Law Θ => ρ.1 tᶜ) = fun ρ : Law Θ => (1 : ℝ≥0∞) - ρ.1 t := by
        funext ρ
        rw [measure_compl ht (measure_ne_top _ _), measure_univ]
      rw [heq]
      exact measurable_const.sub htm
    · intro f hdisj hfm hm
      have heq : (fun ρ : Law Θ => ρ.1 (⋃ i, f i)) =
          fun ρ : Law Θ => ⨆ s : Finset ℕ, ∑ i ∈ s, ρ.1 (f i) := by
        funext ρ
        rw [measure_iUnion hdisj hfm, tsum_eq_iSup_sum]
      rw [heq]
      exact Measurable.iSup fun s => Finset.measurable_sum s fun i _ => hm i
  · -- Direction 2: borel (Law Θ) ≤ Giry
    refine MeasurableSpace.generateFrom_le fun U hU => ?_
    have hUind : IsOpen[TopologicalSpace.induced (polyEmbed Θ) inferInstance] U := by
      rwa [← topology_law_eq_induced_polyEmbed Θ]
    rw [isOpen_induced_iff] at hUind
    rcases hUind with ⟨V, hVopen, rfl⟩
    have hembed_meas : Measurable (polyEmbed Θ) := by
      rw [measurable_pi_iff]
      intro L
      obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p : Simplex Θ, 0 ≤ ratPoly Θ L p + M := by
        by_cases hne : (Set.univ : Set (Simplex Θ)).Nonempty
        · obtain ⟨p₀, _, hp₀⟩ :=
            isCompact_univ.exists_isMinOn hne (ratPoly Θ L).continuous.continuousOn
          exact ⟨-ratPoly Θ L p₀, fun p => by
            have hle : ratPoly Θ L p₀ ≤ ratPoly Θ L p := hp₀ (Set.mem_univ p)
            linarith⟩
        · exact ⟨0, fun p => False.elim (hne ⟨p, Set.mem_univ p⟩)⟩
      have heq : (fun ρ : Law Θ => polyEmbed Θ ρ L) =
          fun ρ : Law Θ =>
            (∫⁻ p, ENNReal.ofReal (ratPoly Θ L p + M) ∂ρ.1).toReal - M := by
        funext ρ
        simp only [polyEmbed]
        have hg_cont : Continuous (fun p : Simplex Θ => ratPoly Θ L p + M) :=
          (ratPoly Θ L).continuous.add continuous_const
        have h1 : ∫ p, (ratPoly Θ L p + M) ∂ρ.1 = (∫ p, ratPoly Θ L p ∂ρ.1) + M := by
          rw [integral_add (integrable_continuous_simplex ρ (ratPoly Θ L).continuous)
            (integrable_const M), integral_const]
          simp
        have h2 : ENNReal.ofReal (∫ p, (ratPoly Θ L p + M) ∂ρ.1) =
            ∫⁻ p, ENNReal.ofReal (ratPoly Θ L p + M) ∂ρ.1 :=
          ofReal_integral_eq_lintegral_ofReal (integrable_continuous_simplex ρ hg_cont)
            (Filter.Eventually.of_forall hM)
        rw [← h2, ENNReal.toReal_ofReal (integral_nonneg hM), h1]
        ring
      rw [heq]
      have hfm : Measurable (fun p : Simplex Θ => ENNReal.ofReal (ratPoly Θ L p + M)) :=
        (ENNReal.continuous_ofReal.comp ((ratPoly Θ L).continuous.add continuous_const)).measurable
      exact ((Measure.measurable_lintegral hfm).comp measurable_subtype_coe).ennreal_toReal.sub
        measurable_const
    exact hembed_meas hVopen.measurableSet

/-- Point masses `T ⊆ R(Θ)`. -/
def PointMasses (Θ : Type*) [Fintype Θ] : Set (Law Θ) :=
  Set.range (diracLaw : Simplex Θ → Law Θ)

lemma diracLaw_mem_pointMasses (p : Simplex Θ) : diracLaw p ∈ PointMasses Θ :=
  ⟨p, rfl⟩

lemma continuous_diracLaw (Θ : Type*) [Fintype Θ] :
    Continuous (diracLaw : Simplex Θ → Law Θ) := by
  rw [continuous_iff_forall_continuous_integral_law]
  intro f
  have heq : (fun p : Simplex Θ => ∫ q, f q ∂(diracLaw p).1) = f := by
    funext p; simp [diracLaw]
  rw [heq]
  exact f.continuous

lemma isClosed_pointMasses (Θ : Type*) [Fintype Θ] : IsClosed (PointMasses Θ) := by
  have h := (isCompact_univ.image (continuous_diracLaw Θ)).isClosed
  simpa [PointMasses] using h

lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : ∀ u : Finset ι, (∀ i ∈ u, Integrable (f i) μ) →
        Integrable (fun x => ∑ i ∈ u, f i x) μ := by
      intro u
      induction u using Finset.induction_on with
      | empty => intro _; simp
      | insert b v hb ihv =>
        intro hfv
        simp_rw [Finset.sum_insert hb]
        exact (hfv b (Finset.mem_insert_self b v)).add
          (ihv fun i hi => hfv i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa (hsum_int t hft), ih hft]

/-- Mean belief (barycenter) `b(π) ∈ P(Θ)` of a law `π ∈ R(Θ)`. -/
def barycenter (π : Law Θ) : Simplex Θ :=
  ⟨fun θ => ∫ p : Simplex Θ, p.1 θ ∂π.1,
   ⟨fun θ => integral_nonneg fun p => p.2.1 θ, by
     have hint : ∀ θ ∈ (Finset.univ : Finset Θ), Integrable (fun p : Simplex Θ => p.1 θ) π.1 :=
       fun θ _ => integrable_continuous_simplex π ((continuous_apply θ).comp continuous_subtype_val)
     rw [← integral_finset_sum_real Finset.univ hint]
     have h1 : (fun p : Simplex Θ => ∑ θ : Θ, p.1 θ) = fun _ => (1 : ℝ) := by
       funext p; exact p.2.2
     rw [h1, integral_const]
     simp⟩⟩

@[simp]
lemma barycenter_apply (π : Law Θ) (θ : Θ) :
    (barycenter π).1 θ = ∫ p : Simplex Θ, p.1 θ ∂π.1 := rfl

lemma continuous_barycenter (Θ : Type*) [Fintype Θ] :
    Continuous (barycenter (Θ := Θ)) := by
  refine Continuous.subtype_mk (continuous_pi fun θ => ?_) _
  exact continuous_integral_law (simplexCoord Θ θ)

@[simp]
lemma barycenter_diracLaw (p : Simplex Θ) : barycenter (diracLaw p) = p := by
  ext θ
  simp [barycenter, diracLaw]

/-- Mixture (compound law) `β = ∫ ρ dΛ(ρ) ∈ R(Θ)` of a Borel probability law `Λ` on `R(Θ)`. -/
def mixture (Λ : ProbLaw (Law Θ)) : Law Θ :=
  ⟨Λ.1.bind Subtype.val, by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ measurable_subtype_coe.aemeasurable]
    simp [measure_univ]⟩

lemma mixture_apply (Λ : ProbLaw (Law Θ)) {A : Set (Simplex Θ)} (hA : MeasurableSet A) :
    (mixture Λ).1 A = ∫⁻ ρ : Law Θ, ρ.1 A ∂Λ.1 := by
  simp only [mixture]
  exact Measure.bind_apply hA measurable_subtype_coe.aemeasurable

lemma lintegral_mixture (Λ : ProbLaw (Law Θ)) {f : Simplex Θ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : Simplex Θ, f p ∂(mixture Λ).1 =
      ∫⁻ ρ : Law Θ, (∫⁻ p : Simplex Θ, f p ∂ρ.1) ∂Λ.1 := by
  simp only [mixture]
  exact Measure.lintegral_bind measurable_subtype_coe.aemeasurable hf.aemeasurable

lemma integrable_continuous_bounded_law (Λ : ProbLaw (Law Θ)) {F : Law Θ → ℝ}
    (hF_cont : Continuous F) {C : ℝ} (hF_bdd : ∀ ρ : Law Θ, |F ρ| ≤ C) :
    Integrable F Λ.1 :=
  Integrable.of_bound hF_cont.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ρ => by simpa [Real.norm_eq_abs] using hF_bdd ρ)

lemma integral_mixture (Λ : ProbLaw (Law Θ)) {f : Simplex Θ → ℝ} (hf : Continuous f) :
    ∫ p : Simplex Θ, f p ∂(mixture Λ).1 =
      ∫ ρ : Law Θ, (∫ p : Simplex Θ, f p ∂ρ.1) ∂Λ.1 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p : Simplex Θ, |f p| ≤ M := by
    by_cases hne : (Set.univ : Set (Simplex Θ)).Nonempty
    · obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn hne hf.abs.continuousOn
      exact ⟨|f p₀|, fun p => hp₀ (Set.mem_univ p)⟩
    · exact ⟨(0 : ℝ), fun p => False.elim (hne ⟨p, Set.mem_univ p⟩)⟩
  let g : Simplex Θ → ℝ := fun p => f p + M
  have hg_cont : Continuous g := hf.add continuous_const
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p => by linarith [(abs_le.mp (hM p)).1]
  have hg_bdd : ∀ p, |g p| ≤ 2 * M := fun p => by
    rw [abs_of_nonneg (hg_nonneg p)]; linarith [(abs_le.mp (hM p)).2]
  have hg_int : ∀ ρ : Law Θ, Integrable g ρ.1 :=
    fun ρ => integrable_continuous_simplex ρ hg_cont
  have hG_cont : Continuous (fun ρ : Law Θ => ∫ p, g p ∂ρ.1) :=
    continuous_integral_law ⟨g, hg_cont⟩
  have hG_nonneg : ∀ ρ : Law Θ, 0 ≤ ∫ p, g p ∂ρ.1 := fun ρ => integral_nonneg hg_nonneg
  have hG_bdd : ∀ ρ : Law Θ, |∫ p, g p ∂ρ.1| ≤ 2 * M := fun ρ => by
    calc |∫ p, g p ∂ρ.1|
        ≤ ∫ p, |g p| ∂ρ.1 := abs_integral_le_integral_abs
      _ ≤ ∫ _, (2 * M : ℝ) ∂ρ.1 := integral_mono (hg_int ρ).abs (integrable_const _) hg_bdd
      _ = 2 * M := by simp
  have hG_int : Integrable (fun ρ : Law Θ => ∫ p, g p ∂ρ.1) Λ.1 :=
    integrable_continuous_bounded_law Λ hG_cont hG_bdd
  have hlhs : ENNReal.ofReal (∫ p, g p ∂(mixture Λ).1) =
      ∫⁻ p, ENNReal.ofReal (g p) ∂(mixture Λ).1 :=
    ofReal_integral_eq_lintegral_ofReal (hg_int (mixture Λ)) (Filter.Eventually.of_forall hg_nonneg)
  have hrhs : ENNReal.ofReal (∫ ρ, (∫ p, g p ∂ρ.1) ∂Λ.1) =
      ∫⁻ ρ, ENNReal.ofReal (∫ p, g p ∂ρ.1) ∂Λ.1 :=
    ofReal_integral_eq_lintegral_ofReal hG_int (Filter.Eventually.of_forall hG_nonneg)
  have hinner : ∀ ρ : Law Θ, ENNReal.ofReal (∫ p, g p ∂ρ.1) =
      ∫⁻ p, ENNReal.ofReal (g p) ∂ρ.1 :=
    fun ρ => ofReal_integral_eq_lintegral_ofReal (hg_int ρ) (Filter.Eventually.of_forall hg_nonneg)
  have hbind : ∫⁻ p, ENNReal.ofReal (g p) ∂(mixture Λ).1 =
      ∫⁻ ρ, (∫⁻ p, ENNReal.ofReal (g p) ∂ρ.1) ∂Λ.1 :=
    lintegral_mixture Λ (ENNReal.continuous_ofReal.comp hg_cont).measurable
  have hEq_g : ∫ p, g p ∂(mixture Λ).1 = ∫ ρ, (∫ p, g p ∂ρ.1) ∂Λ.1 := by
    have hof : ENNReal.ofReal (∫ p, g p ∂(mixture Λ).1) =
        ENNReal.ofReal (∫ ρ, (∫ p, g p ∂ρ.1) ∂Λ.1) := by
      rw [hlhs, hbind, hrhs]
      congr 1; funext ρ; exact (hinner ρ).symm
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_nonneg)
      (integral_nonneg hG_nonneg)).mp hof
  have h1 : ∫ p, g p ∂(mixture Λ).1 = (∫ p, f p ∂(mixture Λ).1) + M := by
    simp only [g]
    rw [integral_add (integrable_continuous_simplex _ hf) (integrable_const M), integral_const]
    simp
  have hF_bdd : ∀ ρ : Law Θ, |∫ p, f p ∂ρ.1| ≤ M := fun ρ => by
    calc |∫ p, f p ∂ρ.1|
        ≤ ∫ p, |f p| ∂ρ.1 := abs_integral_le_integral_abs
      _ ≤ ∫ _, M ∂ρ.1 :=
          integral_mono (integrable_continuous_simplex ρ hf).abs (integrable_const _) hM
      _ = M := by simp
  have hF_int : Integrable (fun ρ : Law Θ => ∫ p, f p ∂ρ.1) Λ.1 :=
    integrable_continuous_bounded_law Λ (continuous_integral_law ⟨f, hf⟩) hF_bdd
  have h2 : ∫ ρ, (∫ p, g p ∂ρ.1) ∂Λ.1 = (∫ ρ, (∫ p, f p ∂ρ.1) ∂Λ.1) + M := by
    have hinner2 : (fun ρ : Law Θ => ∫ p, g p ∂ρ.1) =
        fun ρ : Law Θ => (∫ p, f p ∂ρ.1) + M := by
      funext ρ
      simp only [g]
      rw [integral_add (integrable_continuous_simplex ρ hf) (integrable_const M), integral_const]
      simp
    rw [hinner2, integral_add hF_int (integrable_const M), integral_const]
    simp
  linarith

/-- First-round law `α = b_# Λ ∈ R(Θ)`. -/
def firstRound (Λ : ProbLaw (Law Θ)) : Law Θ :=
  mapLaw Λ (continuous_barycenter Θ).measurable

lemma barycenter_mixture (Λ : ProbLaw (Law Θ)) :
    barycenter (mixture Λ) = barycenter (firstRound Λ) := by
  ext θ
  rw [barycenter_apply, barycenter_apply]
  have hcont : Continuous (fun p : Simplex Θ => p.1 θ) :=
    (continuous_apply θ).comp continuous_subtype_val
  rw [integral_mixture Λ hcont]
  have hmap : ∫ p : Simplex Θ, p.1 θ ∂(firstRound Λ).1 =
      ∫ ρ : Law Θ, (barycenter ρ).1 θ ∂Λ.1 := by
    simp only [firstRound, mapLaw]
    exact integral_map (continuous_barycenter Θ).measurable.aemeasurable
      hcont.aestronglyMeasurable
  rw [hmap]
  rfl

/-- Convexity of a real-valued function on the probability simplex `P(Θ)`. -/
def IsConvexOnSimplex (f : Simplex Θ → ℝ) : Prop :=
  ∀ (x y : Simplex Θ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
    f ⟨a • x.1 + b • y.1, convex_simplexSet Θ x.2 y.2 ha hb hab⟩ ≤ a * f x + b * f y

/-- Jensen's inequality on `Simplex Θ` for continuous convex functions. -/
lemma jensen_simplex {f : Simplex Θ → ℝ} (hf_cont : Continuous f)
    (hf_conv : IsConvexOnSimplex f) (ρ : Law Θ) :
    f (barycenter ρ) ≤ ∫ p : Simplex Θ, f p ∂ρ.1 := by
  let F : (Θ → ℝ) → ℝ := fun x => if hx : x ∈ simplexSet Θ then f ⟨x, hx⟩ else 0
  have hF_conv : ConvexOn ℝ (simplexSet Θ) F := by
    refine ⟨convex_simplexSet Θ, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy : a • x + b • y ∈ simplexSet Θ := convex_simplexSet Θ hx hy ha hb hab
    simp only [F, dite_eq_left, smul_eq_mul, hx, hy, hxy]
    exact hf_conv ⟨x, hx⟩ ⟨y, hy⟩ a b ha hb hab
  have hF_cont : ContinuousOn F (simplexSet Θ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (simplexSet Θ).domRestrict F = f := by
      funext p; simp [F, Set.domRestrict_apply, p.2]
    rw [hEq]
    exact hf_cont
  have hval_int : Integrable (fun p : Simplex Θ => p.1) ρ.1 :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFval_int : Integrable (F ∘ Subtype.val) ρ.1 := by
    have hEq : F ∘ Subtype.val = f := by
      funext p; simp [F, p.2]
    rw [hEq]
    exact integrable_continuous_simplex ρ hf_cont
  have hj := hF_conv.map_integral_le hF_cont (isClosed_simplexSet Θ)
    (Filter.Eventually.of_forall fun p : Simplex Θ => p.2) hval_int hFval_int
  have hint_eq : (∫ p : Simplex Θ, p.1 ∂ρ.1) = (barycenter ρ).1 := by
    ext θ
    rw [barycenter_apply]
    exact ((ContinuousLinearMap.proj (R := ℝ) θ).integral_comp_comm hval_int).symm
  have hcomp : (fun p : Simplex Θ => F p.1) = f := by
    funext p; simp [F, p.2]
  rw [hint_eq] at hj
  have hFb : F (barycenter ρ).1 = f (barycenter ρ) := by simp [F, (barycenter ρ).2]
  rw [hFb] at hj
  simpa [hcomp] using hj

/-- Mean-preserving spread order `β ⪰_MPS π` on `R(Θ)`. -/
def MPS (β π : Law Θ) : Prop :=
  barycenter β = barycenter π ∧
    ∀ f : Simplex Θ → ℝ, Continuous f → IsConvexOnSimplex f →
      ∫ p : Simplex Θ, f p ∂π.1 ≤ ∫ p : Simplex Θ, f p ∂β.1

lemma MPS.refl (π : Law Θ) : MPS π π := ⟨rfl, fun _ _ _ => le_rfl⟩

lemma MPS.trans {γ β π : Law Θ} (h1 : MPS γ β) (h2 : MPS β π) : MPS γ π :=
  ⟨h1.1.trans h2.1, fun f hfc hfv => (h2.2 f hfc hfv).trans (h1.2 f hfc hfv)⟩

/-- Direct costs `D : R(Θ) → [0, ∞]` vanishing on point masses `T`. -/
structure Cost (Θ : Type*) [Fintype Θ] where
  toFun : Law Θ → ℝ≥0∞
  zero_on_pointMasses : ∀ p : Simplex Θ, toFun (diracLaw p) = 0

instance : CoeFun (Cost Θ) (fun _ => Law Θ → ℝ≥0∞) := ⟨Cost.toFun⟩

@[ext]
lemma Cost.ext {D₁ D₂ : Cost Θ} (h : ∀ π, D₁ π = D₂ π) : D₁ = D₂ := by
  cases D₁; cases D₂; simp only [Cost.mk.injEq]; exact funext h

lemma Cost.zero_of_mem_pointMasses (D : Cost Θ) {ρ : Law Θ} (hρ : ρ ∈ PointMasses Θ) :
    D ρ = 0 := by
  rcases hρ with ⟨p, rfl⟩
  exact D.zero_on_pointMasses p

instance : LE (Cost Θ) := ⟨fun D₁ D₂ => ∀ π, D₁ π ≤ D₂ π⟩

/-- Admissible two-round laws `Λ` for target `π`: `supp(Λ) \ T` is finite and
the mixture `∫ ρ dΛ(ρ)` is a mean-preserving spread of `π`. -/
def Admissible (Λ : ProbLaw (Law Θ)) (π : Law Θ) : Prop :=
  (measureSupport Λ.1 \ PointMasses Θ).Finite ∧ MPS (mixture Λ) π

lemma mixture_diracLaw (ρ : Law Θ) : mixture (diracLaw ρ) = ρ := by
  apply Subtype.ext
  ext A hA
  rw [mixture_apply (diracLaw ρ) hA]
  simp only [diracLaw]
  exact lintegral_dirac' ρ ((Measure.measurable_coe hA).comp measurable_subtype_coe)

lemma mapLaw_diracLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (x : X) {f : X → Y} (hf : Measurable f) :
    mapLaw (diracLaw x) hf = diracLaw (f x) := by
  apply Subtype.ext
  simp only [mapLaw, diracLaw]
  exact Measure.map_dirac' hf x

lemma measureSupport_diracLaw_subset {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [T1Space X] [OpensMeasurableSpace X] (x : X) :
    measureSupport (diracLaw x).1 ⊆ {x} := by
  refine measureSupport_subset_of_isClosed isClosed_singleton ?_
  simp [diracLaw, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]

/-- The two-round optimization operator `Ψ`. -/
def Psi (D : Cost Θ) : Cost Θ where
  toFun π :=
    ⨅ (Λ : ProbLaw (Law Θ)) (_ : Admissible Λ π),
      D (firstRound Λ) + ∫⁻ ρ : Law Θ, D ρ ∂Λ.1
  zero_on_pointMasses p := by
    refine le_antisymm ?_ zero_le
    let Λ₀ : ProbLaw (Law Θ) := diracLaw (diracLaw p)
    have hadm : Admissible Λ₀ (diracLaw p) := by
      refine ⟨?_, ?_⟩
      · refine Set.Finite.subset Set.finite_empty ?_
        intro ρ ⟨hρs, hρT⟩
        have hsub := measureSupport_diracLaw_subset (diracLaw p) hρs
        simp only [Set.mem_singleton_iff] at hsub
        exact False.elim (hρT ⟨p, hsub.symm⟩)
      · rw [mixture_diracLaw]
        exact MPS.refl _
    calc ⨅ (Λ : ProbLaw (Law Θ)) (_ : Admissible Λ (diracLaw p)),
          D (firstRound Λ) + ∫⁻ ρ, D ρ ∂Λ.1
        ≤ D (firstRound Λ₀) + ∫⁻ ρ, D ρ ∂Λ₀.1 := iInf₂_le Λ₀ hadm
      _ = 0 := by
          have hmap : firstRound Λ₀ = diracLaw p := by
            rw [firstRound, mapLaw_diracLaw (diracLaw p) (continuous_barycenter Θ).measurable,
              barycenter_diracLaw]
          rw [hmap, D.zero_on_pointMasses p, zero_add]
          change ∫⁻ ρ : Law Θ, D ρ ∂Measure.dirac (diracLaw p) = 0
          rw [lintegral_dirac]
          exact D.zero_on_pointMasses p

/-- The iterated limit operator `Φ(D) = lim_{n → ∞} Ψ^n(D) = ⨅ n, Ψ^[n](D)`. -/
def Phi (D : Cost Θ) : Cost Θ where
  toFun π := ⨅ n : ℕ, (Psi^[n] D) π
  zero_on_pointMasses p := by
    refine le_antisymm ?_ zero_le
    exact (iInf_le (fun n : ℕ => (Psi^[n] D) (diracLaw p)) 0).trans
      (by simp [D.zero_on_pointMasses p])

/-- Feasible-prior set `B(D) = { b(π) | π ∉ T, D(π) < ∞ }`. -/
def feasiblePriors (D : Cost Θ) : Set (Simplex Θ) :=
  { q : Simplex Θ | ∃ π : Law Θ, π ∉ PointMasses Θ ∧ D π < ⊤ ∧ barycenter π = q }

/-- Relatively open covers `U` of a subset `s ⊆ P(Θ)`. -/
def IsOpenCover (s : Set (Simplex Θ)) (U : Set (Set (Simplex Θ))) : Prop :=
  (∀ u ∈ U, IsOpen u) ∧ s ⊆ ⋃₀ U

/-- Open-cover restriction `D_U`. -/
def restrictCover (D : Cost Θ) (U : Set (Set (Simplex Θ))) : Cost Θ where
  toFun π :=
    if π ∈ PointMasses Θ ∨ ∃ u ∈ U, measureSupport π.1 ⊆ u then D π else ⊤
  zero_on_pointMasses p := by
    simp [diracLaw_mem_pointMasses, D.zero_on_pointMasses]

/-- The incremental-learning cost operator `I(D)(π) = sup_U Φ(D_U)(π)`. -/
def I (D : Cost Θ) : Cost Θ where
  toFun π :=
    ⨆ (U : Set (Set (Simplex Θ))) (_ : IsOpenCover (feasiblePriors D) U),
      Phi (restrictCover D U) π
  zero_on_pointMasses p := by
    simp [Cost.zero_on_pointMasses]

end CoreDefs

/-! ## Section 2: Finite mixtures, monotonicity, feasible-prior preservation, and convex potentials -/

section StructuralLemmas

variable {Θ : Type*} [Fintype Θ]

lemma finset_sum_measure_apply {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

lemma lintegral_finset_sum_measure' {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

lemma integral_finset_sum_measure' {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (f : X → ℝ)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Integrable f (μ a) := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Integrable f (μ i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : ∀ u : Finset ι, (∀ i ∈ u, Integrable f (μ i)) →
        Integrable f (∑ i ∈ u, μ i) := by
      intro u
      induction u using Finset.induction_on with
      | empty => intro _; simp
      | insert b v hb ihv =>
        intro hfv
        rw [Finset.sum_insert hb]
        exact (hfv b (Finset.mem_insert_self b v)).add_measure
          (ihv fun i hi => hfv i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure hfa (hsum_int t hft), ih hft]

/-- Finite convex combination of Dirac point masses. -/
def finMix {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → X) : ProbLaw X :=
  ⟨∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (x i),
   ⟨by
     rw [finset_sum_measure_apply]
     simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
       Set.indicator_univ, Pi.one_apply, mul_one]
     rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]⟩⟩

lemma finMix_apply {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → X)
    (A : Set X) :
    (finMix w hw hsum x).1 A = ∑ i : ι, ENNReal.ofReal (w i) * Measure.dirac (x i) A := by
  simp only [finMix, finset_sum_measure_apply, smul_apply, smul_eq_mul]

lemma lintegral_finMix {ι X : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → X) (f : X → ℝ≥0∞) :
    ∫⁻ a, f a ∂(finMix w hw hsum x).1 = ∑ i : ι, ENNReal.ofReal (w i) * f (x i) := by
  simp only [finMix, lintegral_finset_sum_measure', lintegral_smul_measure, smul_eq_mul,
    lintegral_dirac]

lemma integral_finMix {ι X : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → X) (f : X → ℝ) :
    ∫ a, f a ∂(finMix w hw hsum x).1 = ∑ i : ι, w i * f (x i) := by
  simp only [finMix]
  have hint : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable f (ENNReal.ofReal (w i) • Measure.dirac (x i)) := fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finset_sum_measure' Finset.univ _ f hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul, integral_dirac]

lemma barycenter_finMix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → Simplex Θ) (θ : Θ) :
    (barycenter (finMix w hw hsum x)).1 θ = ∑ i : ι, w i * (x i).1 θ := by
  rw [barycenter_apply, integral_finMix]

lemma mapLaw_finMix {ι X Y : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → X)
    {f : X → Y} (hf : Measurable f) :
    mapLaw (finMix w hw hsum x) hf = finMix w hw hsum (f ∘ x) := by
  apply Subtype.ext
  ext A hA
  simp only [mapLaw, Measure.map_apply hf hA, finMix_apply w hw hsum x (f ⁻¹' A),
    finMix_apply w hw hsum (f ∘ x) A]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply' _ (hf hA), Measure.dirac_apply' _ hA]
  rfl

lemma mixture_finMix_apply {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (ρ : ι → Law Θ)
    {A : Set (Simplex Θ)} (hA : MeasurableSet A) :
    (mixture (finMix w hw hsum ρ)).1 A = ∑ i : ι, ENNReal.ofReal (w i) * (ρ i).1 A := by
  rw [mixture_apply _ hA, lintegral_finMix]

lemma measureSupport_finMix_subset {ι X : Type*} [Fintype ι] [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → X) :
    measureSupport (finMix w hw hsum x).1 ⊆ { a : X | ∃ i : ι, 0 < w i ∧ x i = a } := by
  let F : Set X := ((Finset.univ.filter fun i : ι => 0 < w i).image x : Finset X)
  have hFeq : F = { a : X | ∃ i : ι, 0 < w i ∧ x i = a } := by
    ext a; simp [F]
  rw [← hFeq]
  refine measureSupport_subset_of_isClosed (Finset.finite_toSet _).isClosed ?_
  rw [finMix_apply w hw hsum x Fᶜ]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hwi : 0 < w i
  · have hmem : x i ∈ F := by
      rw [hFeq]; exact ⟨i, hwi, rfl⟩
    rw [Measure.dirac_apply' _ (Finset.finite_toSet _).isClosed.isOpen_compl.measurableSet,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), mul_zero]
  · have hle : w i ≤ 0 := not_lt.mp hwi
    simp [ENNReal.ofReal_eq_zero.mpr hle]

lemma mem_measureSupport_finMix {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → X)
    {i : ι} (hwi : 0 < w i) :
    x i ∈ measureSupport (finMix w hw hsum x).1 := by
  intro U hU hxiU
  rw [finMix_apply w hw hsum x U]
  have hterm : ENNReal.ofReal (w i) * Measure.dirac (x i) U ≤
      ∑ j : ι, ENNReal.ofReal (w j) * Measure.dirac (x j) U :=
    Finset.single_le_sum (f := fun j => ENNReal.ofReal (w j) * Measure.dirac (x j) U)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  refine lt_of_lt_of_le ?_ hterm
  rw [Measure.dirac_apply' _ hU.measurableSet, Set.indicator_of_mem hxiU, Pi.one_apply, mul_one]
  exact ENNReal.ofReal_pos.mpr hwi

lemma finite_measureSupport_finMix {ι X : Type*} [Fintype ι] [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → X) :
    (measureSupport (finMix w hw hsum x).1).Finite := by
  refine ((Set.finite_range x).subset ?_)
  intro a ha
  rcases measureSupport_finMix_subset w hw hsum x ha with ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

/-! ### Monotonicity and basic operator properties -/

lemma psi_mono {D₁ D₂ : Cost Θ} (h : D₁ ≤ D₂) : Psi D₁ ≤ Psi D₂ := by
  intro π
  refine iInf₂_mono fun Λ _ => ?_
  exact add_le_add (h (firstRound Λ)) (lintegral_mono fun ρ => h ρ)

lemma psi_mps_le (D : Cost Θ) {β π : Law Θ} (h : MPS β π) : Psi D π ≤ D β := by
  let Λ : ProbLaw (Law Θ) := mapLaw β (continuous_diracLaw Θ).measurable
  have hΛ_compl_T : Λ.1 (PointMasses Θ)ᶜ = 0 := by
    simp only [Λ, mapLaw]
    rw [Measure.map_apply (continuous_diracLaw Θ).measurable (isClosed_pointMasses Θ).isOpen_compl.measurableSet]
    have hempty : diracLaw ⁻¹' (PointMasses Θ)ᶜ = ∅ := by
      ext p; simp [diracLaw_mem_pointMasses]
    rw [hempty, measure_empty]
  have hΛ_supp : measureSupport Λ.1 ⊆ PointMasses Θ :=
    measureSupport_subset_of_isClosed (isClosed_pointMasses Θ) hΛ_compl_T
  have hΛ_mix : mixture Λ = β := by
    apply Subtype.ext
    ext A hA
    rw [mixture_apply Λ hA]
    simp only [Λ, mapLaw]
    have hmeasA : Measurable (fun ρ : Law Θ => ρ.1 A) :=
      (Measure.measurable_coe hA).comp measurable_subtype_coe
    rw [lintegral_map hmeasA (continuous_diracLaw Θ).measurable]
    have heq : (fun p : Simplex Θ => (diracLaw p).1 A) = A.indicator (1 : Simplex Θ → ℝ≥0∞) := by
      funext p
      simp [diracLaw, Measure.dirac_apply' _ hA]
    rw [heq, lintegral_indicator_one hA]
  have hΛ_first : firstRound Λ = β := by
    apply Subtype.ext
    ext A hA
    simp only [firstRound, Λ, mapLaw]
    rw [Measure.map_apply (continuous_barycenter Θ).measurable hA,
      Measure.map_apply (continuous_diracLaw Θ).measurable
        ((continuous_barycenter Θ).measurable hA)]
    have hpre : diracLaw ⁻¹' (barycenter ⁻¹' A) = A := by
      ext p; simp [barycenter_diracLaw]
    rw [hpre]
  have hadm : Admissible Λ π := by
    refine ⟨?_, by rwa [hΛ_mix]⟩
    refine Set.Finite.subset Set.finite_empty ?_
    intro ρ ⟨hρs, hρT⟩
    exact False.elim (hρT (hΛ_supp hρs))
  have hlint : ∫⁻ ρ : Law Θ, D ρ ∂Λ.1 = 0 := by
    have hae : (fun ρ : Law Θ => D ρ) =ᵐ[Λ.1] (fun _ : Law Θ => (0 : ℝ≥0∞)) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine le_antisymm ((measure_mono ?_).trans hΛ_compl_T.le) zero_le
      intro ρ hρ
      simp only [Set.mem_ofPred_eq] at hρ
      intro hT
      exact hρ (D.zero_of_mem_pointMasses hT)
    rw [lintegral_congr_ae hae, lintegral_zero]
  calc Psi D π ≤ D (firstRound Λ) + ∫⁻ ρ : Law Θ, D ρ ∂Λ.1 := iInf₂_le Λ hadm
    _ = D β := by rw [hΛ_first, hlint, add_zero]

lemma psi_le_self (D : Cost Θ) : Psi D ≤ D :=
  fun π => psi_mps_le D (MPS.refl π)

lemma psi_iterate_mono {D₁ D₂ : Cost Θ} (h : D₁ ≤ D₂) (n : ℕ) : Psi^[n] D₁ ≤ Psi^[n] D₂ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact psi_mono ih

lemma psi_iterate_antitone (D : Cost Θ) (π : Law Θ) :
    Antitone (fun n : ℕ => (Psi^[n] D) π) := by
  refine antitone_nat_of_succ_le fun n => ?_
  simp only [Function.iterate_succ_apply']
  exact psi_le_self (Psi^[n] D) π

lemma tendsto_psi_iterate_phi (D : Cost Θ) (π : Law Θ) :
    Tendsto (fun n : ℕ => (Psi^[n] D) π) atTop (𝓝 (Phi D π)) :=
  tendsto_atTop_iInf (psi_iterate_antitone D π)

lemma phi_le_psi_iter (D : Cost Θ) (n : ℕ) (π : Law Θ) :
    Phi D π ≤ (Psi^[n] D) π :=
  iInf_le (fun k : ℕ => (Psi^[k] D) π) n

lemma phi_mono {D₁ D₂ : Cost Θ} (h : D₁ ≤ D₂) : Phi D₁ ≤ Phi D₂ :=
  fun π => iInf_mono fun n => psi_iterate_mono h n π

lemma phi_le_I (D : Cost Θ) {U : Set (Set (Simplex Θ))} (hU : IsOpenCover (feasiblePriors D) U)
    (π : Law Θ) : Phi (restrictCover D U) π ≤ I D π :=
  le_iSup₂ (f := fun U _ => Phi (restrictCover D U) π) U hU

lemma I_le_of_forall (D : Cost Θ) (π : Law Θ) (c : ℝ≥0∞)
    (h : ∀ U, IsOpenCover (feasiblePriors D) U → Phi (restrictCover D U) π ≤ c) :
    I D π ≤ c :=
  iSup₂_le h

/-! ### Theorem 1(1)–(2): Feasible-prior preservation -/

lemma law_eq_diracLaw_of_measure_compl_singleton_zero {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : ProbLaw X} {x : X} (h : μ.1 {x}ᶜ = 0) :
    μ = diracLaw x := by
  apply Subtype.ext
  ext A hA
  simp only [diracLaw]
  rw [Measure.dirac_apply' x hA]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    have hAc : μ.1 Aᶜ = 0 :=
      le_antisymm ((measure_mono (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx))).trans h.le)
        zero_le
    have hsum : μ.1 A + μ.1 Aᶜ = 1 := by
      rw [measure_add_measure_compl hA, measure_univ]
    simpa [hAc] using hsum
  · rw [Set.indicator_of_notMem hx]
    have hsub : A ⊆ {x}ᶜ := Set.subset_compl_singleton_iff.mpr hx
    exact le_antisymm ((measure_mono hsub).trans h.le) zero_le

lemma pos_measure_singleton_of_mem_support_diff_pointMasses
    {Λ : ProbLaw (Law Θ)} (hF : (measureSupport Λ.1 \ PointMasses Θ).Finite)
    {ρ : Law Θ} (hρ : ρ ∈ measureSupport Λ.1 \ PointMasses Θ) :
    0 < Λ.1 {ρ} := by
  let K : Set (Law Θ) := PointMasses Θ ∪ ((measureSupport Λ.1 \ PointMasses Θ) \ {ρ})
  have hKclosed : IsClosed K :=
    (isClosed_pointMasses Θ).union (hF.sdiff.isClosed)
  have hρnotK : ρ ∉ K := by
    rintro (hT | ⟨_, hne⟩)
    · exact hρ.2 hT
    · exact hne rfl
  have hpos : 0 < Λ.1 Kᶜ := hρ.1 Kᶜ hKclosed.isOpen_compl hρnotK
  have hsub : Kᶜ ⊆ {ρ} ∪ (measureSupport Λ.1)ᶜ := by
    intro ν hν
    by_cases hνs : ν ∈ measureSupport Λ.1
    · left
      by_contra hne
      have hνnotT : ν ∉ PointMasses Θ := fun hT => hν (Or.inl hT)
      exact hν (Or.inr ⟨⟨hνs, hνnotT⟩, hne⟩)
    · exact Or.inr hνs
  have hle : Λ.1 Kᶜ ≤ Λ.1 {ρ} := by
    calc Λ.1 Kᶜ ≤ Λ.1 ({ρ} ∪ (measureSupport Λ.1)ᶜ) := measure_mono hsub
      _ ≤ Λ.1 {ρ} + Λ.1 (measureSupport Λ.1)ᶜ := measure_union_le _ _
      _ = Λ.1 {ρ} := by rw [measure_compl_measureSupport Λ.1, add_zero]
  exact lt_of_lt_of_le hpos hle

lemma mul_le_lintegral_singleton (Λ : ProbLaw (Law Θ)) (D : Cost Θ) (ρ : Law Θ) :
    Λ.1 {ρ} * D ρ ≤ ∫⁻ r : Law Θ, D r ∂Λ.1 := by
  have hle : Set.indicator {ρ} (fun _ => D ρ) ≤ fun r => D r := by
    intro r
    by_cases hr : r = ρ
    · subst hr; simp
    · simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hr)]
  calc Λ.1 {ρ} * D ρ = D ρ * Λ.1 {ρ} := mul_comm _ _
    _ = ∫⁻ r : Law Θ, Set.indicator {ρ} (fun _ => D ρ) r ∂Λ.1 := by
        rw [lintegral_indicator_const (measurableSet_singleton ρ)]
    _ ≤ ∫⁻ r : Law Θ, D r ∂Λ.1 := lintegral_mono hle

lemma psi_eq_top_of_not_mem_feasiblePriors (D : Cost Θ) {q : Simplex Θ}
    (hq : q ∉ feasiblePriors D) {σ : Law Θ} (hσT : σ ∉ PointMasses Θ)
    (hσb : barycenter σ = q) :
    Psi D σ = ⊤ := by
  rw [eq_top_iff]
  refine le_iInf₂ fun Λ hadm => ?_
  rw [top_le_iff]
  by_contra hne
  have hlt : D (firstRound Λ) + ∫⁻ ρ : Law Θ, D ρ ∂Λ.1 < ⊤ := lt_top_iff_ne_top.mpr hne
  have hα_lt : D (firstRound Λ) < ⊤ := lt_of_le_of_lt le_self_add hlt
  have hint_lt : ∫⁻ ρ : Law Θ, D ρ ∂Λ.1 < ⊤ := lt_of_le_of_lt le_add_self hlt
  have hαb : barycenter (firstRound Λ) = q := by
    rw [← barycenter_mixture Λ, hadm.2.1, hσb]
  have hαT : firstRound Λ ∈ PointMasses Θ := by
    by_contra hnotT
    exact hq ⟨firstRound Λ, hnotT, hα_lt, hαb⟩
  rcases hαT with ⟨q', hq'⟩
  have hq'eq : q' = q := by
    rw [← hαb, ← hq', barycenter_diracLaw]
  have hαeq : firstRound Λ = diracLaw q := by rw [← hq', hq'eq]
  let Sq : Set (Law Θ) := barycenter ⁻¹' {q}
  have hSq_closed : IsClosed Sq := isClosed_singleton.preimage (continuous_barycenter Θ)
  have hΛ_Sq_compl : Λ.1 Sqᶜ = 0 := by
    have hpre : Sqᶜ = barycenter ⁻¹' {q}ᶜ := rfl
    rw [hpre, ← Measure.map_apply (continuous_barycenter Θ).measurable
      isClosed_singleton.isOpen_compl.measurableSet]
    change (firstRound Λ).1 {q}ᶜ = 0
    rw [hαeq]
    simp [diracLaw, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
  have hΛ_supp_Sq : measureSupport Λ.1 ⊆ Sq :=
    measureSupport_subset_of_isClosed hSq_closed hΛ_Sq_compl
  have hF_empty : measureSupport Λ.1 \ PointMasses Θ = ∅ := by
    ext ρ
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hρ
    have hρb : barycenter ρ = q := hΛ_supp_Sq hρ.1
    have hDtop : D ρ = ⊤ := by
      by_contra hDne
      exact hq ⟨ρ, hρ.2, lt_top_iff_ne_top.mpr hDne, hρb⟩
    have hpos : 0 < Λ.1 {ρ} := pos_measure_singleton_of_mem_support_diff_pointMasses hadm.1 hρ
    have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ r : Law Θ, D r ∂Λ.1 := by
      calc (⊤ : ℝ≥0∞) = Λ.1 {ρ} * ⊤ := (ENNReal.mul_top hpos.ne').symm
        _ = Λ.1 {ρ} * D ρ := by rw [hDtop]
        _ ≤ ∫⁻ r : Law Θ, D r ∂Λ.1 := mul_le_lintegral_singleton Λ D ρ
    exact (lt_of_le_of_lt htop hint_lt).false
  have hΛ_supp_sing : measureSupport Λ.1 ⊆ {diracLaw q} := by
    intro ρ hρs
    have hρT : ρ ∈ PointMasses Θ := by
      by_contra hnotT
      have : ρ ∈ (∅ : Set (Law Θ)) := hF_empty ▸ ⟨hρs, hnotT⟩
      exact this
    rcases hρT with ⟨p, rfl⟩
    have hpq : p = q := by
      have hb : barycenter (diracLaw p) = q := hΛ_supp_Sq hρs
      simpa [barycenter_diracLaw] using hb
    simp [hpq]
  have hΛ_compl_sing : Λ.1 {diracLaw q}ᶜ = 0 :=
    le_antisymm ((measure_mono (Set.compl_subset_compl.mpr hΛ_supp_sing)).trans
      (measure_compl_measureSupport Λ.1).le) zero_le
  have hΛ_eq : Λ = diracLaw (diracLaw q) :=
    law_eq_diracLaw_of_measure_compl_singleton_zero hΛ_compl_sing
  have hβ_eq : mixture Λ = diracLaw q := by
    rw [hΛ_eq, mixture_diracLaw]
  have hmps : MPS (diracLaw q) σ := hβ_eq ▸ hadm.2
  -- Apply `MPS` to the strictly convex quadratic `f(p) = ∑ θ, (p θ - q θ)^2`.
  let f : Simplex Θ → ℝ := fun p => ∑ θ : Θ, (p.1 θ - q.1 θ) ^ 2
  have hf_cont : Continuous f :=
    (by fun_prop : Continuous fun x : Θ → ℝ => ∑ θ : Θ, (x θ - q.1 θ) ^ 2).comp
      continuous_subtype_val
  have hf_conv : IsConvexOnSimplex f := by
    intro x y a b ha hb hab
    simp only [f, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun θ _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdiff : a * x.1 θ + b * y.1 θ - q.1 θ = a * (x.1 θ - q.1 θ) + b * (y.1 θ - q.1 θ) := by
      calc a * x.1 θ + b * y.1 θ - q.1 θ
          = a * x.1 θ + b * y.1 θ - (a + b) * q.1 θ := by rw [hab, one_mul]
        _ = a * (x.1 θ - q.1 θ) + b * (y.1 θ - q.1 θ) := by ring
    rw [hdiff]
    have hsq : 0 ≤ a * b * ((x.1 θ - q.1 θ) - (y.1 θ - q.1 θ)) ^ 2 := by positivity
    nlinarith [hab]
  have hle : ∫ p : Simplex Θ, f p ∂σ.1 ≤ ∫ p : Simplex Θ, f p ∂(diracLaw q).1 :=
    hmps.2 f hf_cont hf_conv
  have hdirac_zero : ∫ p : Simplex Θ, f p ∂(diracLaw q).1 = 0 := by
    simp [diracLaw, f]
  have hf_nonneg : ∀ p : Simplex Θ, 0 ≤ f p := fun p =>
    Finset.sum_nonneg fun θ _ => sq_nonneg _
  have hint_zero : ∫ p : Simplex Θ, f p ∂σ.1 = 0 :=
    le_antisymm (hle.trans hdirac_zero.le) (integral_nonneg hf_nonneg)
  have hae_zero : f =ᵐ[σ.1] 0 :=
    (integral_eq_zero_iff_of_nonneg hf_nonneg (integrable_continuous_simplex σ hf_cont)).mp hint_zero
  have hσ_compl : σ.1 {q}ᶜ = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae_zero
    refine le_antisymm ((measure_mono ?_).trans hae_zero.le) zero_le
    intro p hp
    simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    intro hfp
    have hall : ∀ θ : Θ, (p.1 θ - q.1 θ) ^ 2 = 0 := fun θ =>
      (Finset.sum_eq_zero_iff_of_nonneg fun η _ => sq_nonneg _).mp hfp θ (Finset.mem_univ θ)
    have hpq : p = q := by
      ext θ
      have := sq_eq_zero_iff.mp (hall θ)
      linarith
    exact hp hpq
  have hσ_eq : σ = diracLaw q := law_eq_diracLaw_of_measure_compl_singleton_zero hσ_compl
  exact hσT ⟨q, hσ_eq.symm⟩

lemma feasiblePriors_psi_subset (D : Cost Θ) :
    feasiblePriors (Psi D) ⊆ feasiblePriors D := by
  intro q ⟨σ, hσT, hσlt, hσb⟩
  by_contra hq
  have htop := psi_eq_top_of_not_mem_feasiblePriors D hq hσT hσb
  exact hσlt.ne htop

lemma feasiblePriors_psi_iter_subset (D : Cost Θ) (n : ℕ) :
    feasiblePriors (Psi^[n] D) ⊆ feasiblePriors D := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (feasiblePriors_psi_subset (Psi^[n] D)).trans ih

lemma feasiblePriors_phi_subset (D : Cost Θ) :
    feasiblePriors (Phi D) ⊆ feasiblePriors D := by
  intro q ⟨σ, hσT, hσlt, hσb⟩
  by_contra hq
  have hall : ∀ n : ℕ, (Psi^[n] D) σ = ⊤ := by
    intro n
    by_contra hne
    have hmem : q ∈ feasiblePriors (Psi^[n] D) := ⟨σ, hσT, lt_top_iff_ne_top.mpr hne, hσb⟩
    exact hq (feasiblePriors_psi_iter_subset D n hmem)
  have htop : Phi D σ = ⊤ := by
    simp [Phi, hall]
  exact hσlt.ne htop

lemma feasiblePriors_I_subset (C : Cost Θ) {U : Set (Set (Simplex Θ))}
    (hU : IsOpenCover (feasiblePriors C) U) :
    feasiblePriors (I C) ⊆ feasiblePriors (restrictCover C U) := by
  intro q ⟨σ, hσT, hσlt, hσb⟩
  have hphi_lt : Phi (restrictCover C U) σ < ⊤ :=
    lt_of_le_of_lt (phi_le_I C hU σ) hσlt
  exact feasiblePriors_phi_subset (restrictCover C U) ⟨σ, hσT, hphi_lt, hσb⟩

/-! ### Lemma 2: Convex-potential functionals `J_g` and infinite-cost barrier -/

/-- Real-valued convex potential `J_g(ρ) = ∫ g dρ - g(b(ρ))`. -/
def convexPotentialReal (g : Simplex Θ → ℝ) (ρ : Law Θ) : ℝ :=
  ∫ p : Simplex Θ, g p ∂ρ.1 - g (barycenter ρ)

lemma convexPotentialReal_nonneg {g : Simplex Θ → ℝ} (hg_cont : Continuous g)
    (hg_conv : IsConvexOnSimplex g) (ρ : Law Θ) :
    0 ≤ convexPotentialReal g ρ :=
  sub_nonneg.mpr (jensen_simplex hg_cont hg_conv ρ)

/-- Convex potential cost `J_g : Cost Θ`. -/
def convexPotential (g : Simplex Θ → ℝ) : Cost Θ where
  toFun ρ := ENNReal.ofReal (convexPotentialReal g ρ)
  zero_on_pointMasses p := by
    simp only [convexPotentialReal, barycenter_diracLaw]
    simp [diracLaw]

lemma continuous_convexPotentialReal {g : Simplex Θ → ℝ} (hg_cont : Continuous g) :
    Continuous (convexPotentialReal g) :=
  (continuous_integral_law ⟨g, hg_cont⟩).sub (hg_cont.comp (continuous_barycenter Θ))

lemma convexPotential_le_psi {g : Simplex Θ → ℝ} (hg_cont : Continuous g)
    (hg_conv : IsConvexOnSimplex g) :
    convexPotential g ≤ Psi (convexPotential g) := by
  intro π
  refine le_iInf₂ fun Λ hadm => ?_
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p : Simplex Θ, |g p| ≤ M := by
    by_cases hne : (Set.univ : Set (Simplex Θ)).Nonempty
    · obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn hne hg_cont.abs.continuousOn
      exact ⟨|g p₀|, fun p => hp₀ (Set.mem_univ p)⟩
    · exact ⟨(0 : ℝ), fun p => False.elim (hne ⟨p, Set.mem_univ p⟩)⟩
  have h1_bdd : ∀ ρ : Law Θ, |∫ p, g p ∂ρ.1| ≤ M := fun ρ => by
    calc |∫ p, g p ∂ρ.1|
        ≤ ∫ p, |g p| ∂ρ.1 := abs_integral_le_integral_abs
      _ ≤ ∫ _, M ∂ρ.1 :=
          integral_mono (integrable_continuous_simplex ρ hg_cont).abs (integrable_const _) hM
      _ = M := by simp
  have h2_bdd : ∀ ρ : Law Θ, |g (barycenter ρ)| ≤ M := fun ρ => hM (barycenter ρ)
  have h1_int : Integrable (fun ρ : Law Θ => ∫ p, g p ∂ρ.1) Λ.1 :=
    integrable_continuous_bounded_law Λ (continuous_integral_law ⟨g, hg_cont⟩) h1_bdd
  have h2_int : Integrable (fun ρ : Law Θ => g (barycenter ρ)) Λ.1 :=
    integrable_continuous_bounded_law Λ (hg_cont.comp (continuous_barycenter Θ)) h2_bdd
  have hJ_int : Integrable (convexPotentialReal g) Λ.1 := h1_int.sub h2_int
  have hlint : ∫⁻ ρ : Law Θ, convexPotential g ρ ∂Λ.1 =
      ENNReal.ofReal (∫ ρ : Law Θ, convexPotentialReal g ρ ∂Λ.1) :=
    (ofReal_integral_eq_lintegral_ofReal hJ_int
      (Filter.Eventually.of_forall (convexPotentialReal_nonneg hg_cont hg_conv))).symm
  have hα_int : ∫ q : Simplex Θ, g q ∂(firstRound Λ).1 =
      ∫ ρ : Law Θ, g (barycenter ρ) ∂Λ.1 := by
    simp only [firstRound, mapLaw]
    exact integral_map (continuous_barycenter Θ).measurable.aemeasurable
      hg_cont.aestronglyMeasurable
  have hsum_real : convexPotentialReal g (firstRound Λ) +
      ∫ ρ : Law Θ, convexPotentialReal g ρ ∂Λ.1 = convexPotentialReal g (mixture Λ) := by
    simp only [convexPotentialReal]
    rw [integral_sub h1_int h2_int, ← integral_mixture Λ hg_cont, hα_int,
      ← barycenter_mixture Λ]
    ring
  have hmps_real : convexPotentialReal g π ≤ convexPotentialReal g (mixture Λ) := by
    simp only [convexPotentialReal, hadm.2.1]
    linarith [hadm.2.2 g hg_cont hg_conv]
  rw [hlint]
  change ENNReal.ofReal (convexPotentialReal g π) ≤
    ENNReal.ofReal (convexPotentialReal g (firstRound Λ)) +
    ENNReal.ofReal (∫ ρ : Law Θ, convexPotentialReal g ρ ∂Λ.1)
  rw [← ENNReal.ofReal_add (convexPotentialReal_nonneg hg_cont hg_conv _)
    (integral_nonneg (convexPotentialReal_nonneg hg_cont hg_conv)), hsum_real]
  exact ENNReal.ofReal_le_ofReal hmps_real

lemma convexPotential_le_phi {g : Simplex Θ → ℝ} (hg_cont : Continuous g)
    (hg_conv : IsConvexOnSimplex g) {D : Cost Θ} (hD : convexPotential g ≤ D) :
    convexPotential g ≤ Phi D := by
  have hiter : ∀ n : ℕ, convexPotential g ≤ Psi^[n] D := by
    intro n
    induction n with
    | zero => exact hD
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact fun π => (convexPotential_le_psi hg_cont hg_conv π).trans (psi_mono ih π)
  intro π
  exact le_iInf fun n => hiter n π

lemma phi_eq_top_of_barrier {g : Simplex Θ → ℝ} (hg_cont : Continuous g)
    (hg_conv : IsConvexOnSimplex g) {D : Cost Θ}
    (hbarrier : ∀ ρ : Law Θ, D ρ < ⊤ → convexPotentialReal g ρ = 0)
    {π : Law Θ} (hpos : 0 < convexPotentialReal g π) :
    Phi D π = ⊤ := by
  by_contra hne
  let M : ℝ := ((Phi D π).toReal + 1) / convexPotentialReal g π
  have hM_nonneg : 0 ≤ M := by positivity
  let Mg : Simplex Θ → ℝ := fun p => M * g p
  have hMg_cont : Continuous Mg := continuous_const.mul hg_cont
  have hMg_conv : IsConvexOnSimplex Mg := by
    intro x y a b ha hb hab
    simp only [Mg]
    have hle := hg_conv x y a b ha hb hab
    nlinarith
  have hMg_pot : ∀ ρ : Law Θ, convexPotentialReal Mg ρ = M * convexPotentialReal g ρ := by
    intro ρ
    simp only [convexPotentialReal, Mg, integral_const_mul]
    ring
  have hle_D : convexPotential Mg ≤ D := by
    intro ρ
    by_cases htop : D ρ = ⊤
    · rw [htop]; exact le_top
    · have h0 : convexPotentialReal g ρ = 0 := hbarrier ρ (lt_top_iff_ne_top.mpr htop)
      change ENNReal.ofReal (convexPotentialReal Mg ρ) ≤ D ρ
      rw [hMg_pot ρ, h0, mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hphi := convexPotential_le_phi hMg_cont hMg_conv hle_D π
  change ENNReal.ofReal (convexPotentialReal Mg π) ≤ Phi D π at hphi
  rw [hMg_pot π] at hphi
  have hval : M * convexPotentialReal g π = (Phi D π).toReal + 1 :=
    div_mul_cancel₀ _ hpos.ne'
  rw [hval] at hphi
  have htoReal := ENNReal.toReal_mono hne hphi
  rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
  linarith

end StructuralLemmas

/-! ## Section 3: Finite-time absorbing random walk (Lemma 3) -/

section RandomWalk

/-- One-step transition kernel of the symmetric absorbing random walk on `{0, ..., N}`. -/
def walkStep (N : ℕ) (i j : Fin (N + 1)) : ℝ :=
  if i.val = 0 ∨ i.val = N then
    if j = i then 1 else 0
  else
    (if j.val + 1 = i.val then (1 / 2 : ℝ) else 0) +
    (if j.val = i.val + 1 then (1 / 2 : ℝ) else 0)

lemma walkStep_nonneg (N : ℕ) (i j : Fin (N + 1)) : 0 ≤ walkStep N i j := by
  unfold walkStep
  split_ifs <;> positivity

lemma walkStep_sum_mul (N : ℕ) (i : Fin (N + 1)) (φ : Fin (N + 1) → ℝ) :
    ∑ j : Fin (N + 1), walkStep N i j * φ j =
      if h : 0 < i.val ∧ i.val < N then
        (1 / 2 : ℝ) * φ ⟨i.val - 1, by omega⟩ + (1 / 2 : ℝ) * φ ⟨i.val + 1, by omega⟩
      else φ i := by
  unfold walkStep
  by_cases hbd : i.val = 0 ∨ i.val = N
  · have hnot : ¬ (0 < i.val ∧ i.val < N) := by omega
    simp only [hbd, hnot, ↓reduceIte, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  · have hint : 0 < i.val ∧ i.val < N := by omega
    simp only [hbd, hint, ↓reduceIte, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin (N + 1))]
      · have heq : (i.val - 1) + 1 = i.val := by omega
        simp [heq]
      · intro j _ hj
        have hne : j.val + 1 ≠ i.val := by
          intro heq
          apply hj
          apply Fin.ext
          dsimp
          omega
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin (N + 1))]
      · simp
      · intro j _ hj
        have hne : j.val ≠ i.val + 1 := by
          intro heq
          apply hj
          exact Fin.ext heq
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))

lemma walkStep_sum_eq_one (N : ℕ) (i : Fin (N + 1)) :
    ∑ j : Fin (N + 1), walkStep N i j = 1 := by
  have h := walkStep_sum_mul N i (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  split_ifs <;> ring

/-- Distribution after `n` steps of the absorbing walk starting at `j0`. -/
def walkProb (N j0 : ℕ) : ℕ → Fin (N + 1) → ℝ
  | 0, j => if j.val = j0 then 1 else 0
  | n + 1, j => ∑ i : Fin (N + 1), walkProb N j0 n i * walkStep N i j

lemma walkProb_nonneg (N j0 : ℕ) : ∀ (n : ℕ) (j : Fin (N + 1)), 0 ≤ walkProb N j0 n j
  | 0, j => by unfold walkProb; split_ifs <;> norm_num
  | n + 1, j => by
    unfold walkProb
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (walkProb_nonneg N j0 n i) (walkStep_nonneg N i j)

lemma walkProb_expectation (N j0 n : ℕ) (φ : Fin (N + 1) → ℝ) :
    ∑ j : Fin (N + 1), walkProb N j0 (n + 1) j * φ j =
      ∑ i : Fin (N + 1), walkProb N j0 n i *
        (if h : 0 < i.val ∧ i.val < N then
          (1 / 2 : ℝ) * φ ⟨i.val - 1, by omega⟩ + (1 / 2 : ℝ) * φ ⟨i.val + 1, by omega⟩
        else φ i) := by
  simp only [walkProb, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [walkStep_sum_mul]

lemma walkProb_sum_eq_one {N j0 : ℕ} (hj0 : j0 ≤ N) :
    ∀ n : ℕ, ∑ j : Fin (N + 1), walkProb N j0 n j = 1
  | 0 => by
    rw [Finset.sum_eq_single (⟨j0, by omega⟩ : Fin (N + 1))]
    · simp [walkProb]
    · intro j _ hj
      have hne : j.val ≠ j0 := fun heq => hj (Fin.ext heq)
      simp [walkProb, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | n + 1 => by
    have h := walkProb_expectation N j0 n (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h]
    have h1 : ∀ i : Fin (N + 1),
        (if _ : 0 < i.val ∧ i.val < N then (1 / 2 : ℝ) + (1 / 2 : ℝ) else 1) = 1 := by
      intro i; split_ifs <;> ring
    simp only [h1, mul_one]
    exact walkProb_sum_eq_one hj0 n

lemma walkProb_mean {N j0 : ℕ} (hj0 : j0 ≤ N) :
    ∀ n : ℕ, ∑ j : Fin (N + 1), walkProb N j0 n j * (j.val : ℝ) = (j0 : ℝ)
  | 0 => by
    rw [Finset.sum_eq_single (⟨j0, by omega⟩ : Fin (N + 1))]
    · simp [walkProb]
    · intro j _ hj
      have hne : j.val ≠ j0 := fun heq => hj (Fin.ext heq)
      simp [walkProb, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | n + 1 => by
    rw [walkProb_expectation N j0 n (fun j => (j.val : ℝ))]
    have hstep : ∀ i : Fin (N + 1),
        (if h : 0 < i.val ∧ i.val < N then
          (1 / 2 : ℝ) * ((i.val - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) * ((i.val + 1 : ℕ) : ℝ)
        else (i.val : ℝ)) = (i.val : ℝ) := by
      intro i
      split_ifs with h
      · rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_add, Nat.cast_one]
        ring
      · rfl
    simp only [hstep]
    exact walkProb_mean hj0 n

/-- Total mass remaining in the strict interior `{1, ..., N - 1}` after `n` steps. -/
def walkInterior (N j0 n : ℕ) : ℝ :=
  ∑ i : Fin (N + 1), if 0 < i.val ∧ i.val < N then walkProb N j0 n i else 0

lemma walkProb_second_moment_diff (N j0 n : ℕ) :
    ∑ j : Fin (N + 1), walkProb N j0 (n + 1) j * ((j.val : ℝ) ^ 2) -
      ∑ j : Fin (N + 1), walkProb N j0 n j * ((j.val : ℝ) ^ 2) =
      walkInterior N j0 n := by
  rw [walkProb_expectation N j0 n (fun j => (j.val : ℝ) ^ 2), ← Finset.sum_sub_distrib]
  unfold walkInterior
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_add, Nat.cast_one]
    ring
  · ring

lemma walkProb_zero_le_succ (N j0 n : ℕ) :
    walkProb N j0 n ⟨0, Nat.zero_lt_succ N⟩ ≤ walkProb N j0 (n + 1) ⟨0, Nat.zero_lt_succ N⟩ := by
  let z : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  change walkProb N j0 n z ≤ ∑ i : Fin (N + 1), walkProb N j0 n i * walkStep N i z
  have hterm : walkProb N j0 n z * walkStep N z z ≤
      ∑ i : Fin (N + 1), walkProb N j0 n i * walkStep N i z :=
    Finset.single_le_sum (fun i _ => mul_nonneg (walkProb_nonneg N j0 n i) (walkStep_nonneg N i z))
      (Finset.mem_univ z)
  have hstep : walkStep N z z = 1 := by simp [walkStep, z]
  simpa [hstep] using hterm

lemma walkProb_last_le_succ (N j0 n : ℕ) :
    walkProb N j0 n ⟨N, Nat.lt_succ_self N⟩ ≤ walkProb N j0 (n + 1) ⟨N, Nat.lt_succ_self N⟩ := by
  let top : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  change walkProb N j0 n top ≤ ∑ i : Fin (N + 1), walkProb N j0 n i * walkStep N i top
  have hterm : walkProb N j0 n top * walkStep N top top ≤
      ∑ i : Fin (N + 1), walkProb N j0 n i * walkStep N i top :=
    Finset.single_le_sum (fun i _ => mul_nonneg (walkProb_nonneg N j0 n i) (walkStep_nonneg N i top))
      (Finset.mem_univ top)
  have hstep : walkStep N top top = 1 := by simp [walkStep, top]
  simpa [hstep] using hterm

lemma walkInterior_eq_sub {N j0 : ℕ} (hN : 1 ≤ N) (hj0 : j0 ≤ N) (n : ℕ) :
    walkInterior N j0 n =
      1 - walkProb N j0 n ⟨0, Nat.zero_lt_succ N⟩ - walkProb N j0 n ⟨N, Nat.lt_succ_self N⟩ := by
  have hsplit : ∑ i : Fin (N + 1), walkProb N j0 n i =
      walkInterior N j0 n + walkProb N j0 n ⟨0, Nat.zero_lt_succ N⟩ +
        walkProb N j0 n ⟨N, Nat.lt_succ_self N⟩ := by
    have h0 : walkProb N j0 n ⟨0, Nat.zero_lt_succ N⟩ =
        ∑ i : Fin (N + 1), if i.val = 0 then walkProb N j0 n i else 0 := by
      rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1))]
      · simp
      · intro i _ hi
        have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hlast : walkProb N j0 n ⟨N, Nat.lt_succ_self N⟩ =
        ∑ i : Fin (N + 1), if i.val = N then walkProb N j0 n i else 0 := by
      rw [Finset.sum_eq_single (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))]
      · simp
      · intro i _ hi
        have hne : i.val ≠ N := fun h => hi (Fin.ext h)
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [h0, hlast, walkInterior, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0N : (0 : ℕ) ≠ N := by omega
    have hN0 : N ≠ 0 := by omega
    by_cases hiz : i.val = 0
    · simp [hiz, h0N]
    · by_cases hiN : i.val = N
      · simp [hiN, hN0]
      · have h1 : 0 < i.val ∧ i.val < N := by omega
        simp [hiz, hiN, h1]
  linarith [walkProb_sum_eq_one hj0 n, hsplit]

lemma walkInterior_antitone {N j0 : ℕ} (hN : 1 ≤ N) (hj0 : j0 ≤ N) :
    Antitone (walkInterior N j0) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [walkInterior_eq_sub hN hj0 n, walkInterior_eq_sub hN hj0 (n + 1)]
  linarith [walkProb_zero_le_succ N j0 n, walkProb_last_le_succ N j0 n]

lemma walkInterior_lt {N j0 : ℕ} (hN : 1 ≤ N) (hj0 : 1 ≤ j0) (hj0N : j0 < N)
    {K : ℕ} (hK : 1 ≤ K) :
    walkInterior N j0 K < (N : ℝ) ^ 2 / (K : ℝ) := by
  have hj0le : j0 ≤ N := hj0N.le
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hanti := walkInterior_antitone hN hj0le
  have hlower : (K : ℝ) * walkInterior N j0 K ≤ ∑ n ∈ Finset.range K, walkInterior N j0 n := by
    calc (K : ℝ) * walkInterior N j0 K
        = ∑ _ ∈ Finset.range K, walkInterior N j0 K := by simp
      _ ≤ ∑ n ∈ Finset.range K, walkInterior N j0 n := by
          refine Finset.sum_le_sum fun n hn => hanti (Finset.mem_range.mp hn).le
  have hteles : ∑ n ∈ Finset.range K, walkInterior N j0 n =
      (∑ j : Fin (N + 1), walkProb N j0 K j * ((j.val : ℝ) ^ 2)) -
        (∑ j : Fin (N + 1), walkProb N j0 0 j * ((j.val : ℝ) ^ 2)) := by
    have hcongr : ∑ n ∈ Finset.range K, walkInterior N j0 n =
        ∑ n ∈ Finset.range K,
          ((∑ j : Fin (N + 1), walkProb N j0 (n + 1) j * ((j.val : ℝ) ^ 2)) -
            (∑ j : Fin (N + 1), walkProb N j0 n j * ((j.val : ℝ) ^ 2))) :=
      Finset.sum_congr rfl fun n _ => (walkProb_second_moment_diff N j0 n).symm
    rw [hcongr]
    exact Finset.sum_range_sub (fun n => ∑ j : Fin (N + 1), walkProb N j0 n j * ((j.val : ℝ) ^ 2)) K
  have hinit : ∑ j : Fin (N + 1), walkProb N j0 0 j * ((j.val : ℝ) ^ 2) = (j0 : ℝ) ^ 2 := by
    unfold walkProb
    rw [Finset.sum_eq_single (⟨j0, by omega⟩ : Fin (N + 1))]
    · simp
    · intro j _ hj
      have hne : j.val ≠ j0 := fun heq => hj (Fin.ext heq)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hupper : ∑ j : Fin (N + 1), walkProb N j0 K j * ((j.val : ℝ) ^ 2) ≤ (N : ℝ) ^ 2 := by
    calc ∑ j : Fin (N + 1), walkProb N j0 K j * ((j.val : ℝ) ^ 2)
        ≤ ∑ j : Fin (N + 1), walkProb N j0 K j * ((N : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (walkProb_nonneg N j0 K j)
          have hle : (j.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
      _ = (∑ j : Fin (N + 1), walkProb N j0 K j) * ((N : ℝ) ^ 2) := by rw [← Finset.sum_mul]
      _ = (N : ℝ) ^ 2 := by rw [walkProb_sum_eq_one hj0le K, one_mul]
  have hj0pos : (0 : ℝ) < (j0 : ℝ) ^ 2 := by positivity
  have hprod : (K : ℝ) * walkInterior N j0 K < (N : ℝ) ^ 2 := by linarith
  exact (lt_div_iff₀' hKpos).mpr hprod

lemma walkProb_last_gt {N j0 : ℕ} (hN : 1 ≤ N) (hj0 : 1 ≤ j0) (hj0N : j0 < N)
    {K : ℕ} (hK : 1 ≤ K) :
    (j0 : ℝ) / (N : ℝ) - (N : ℝ) ^ 2 / (K : ℝ) < walkProb N j0 K ⟨N, Nat.lt_succ_self N⟩ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hmean := walkProb_mean hj0N.le K
  have hle : (j0 : ℝ) ≤
      (walkProb N j0 K ⟨N, Nat.lt_succ_self N⟩ + walkInterior N j0 K) * (N : ℝ) := by
    rw [← hmean, add_mul]
    have hlast : walkProb N j0 K ⟨N, Nat.lt_succ_self N⟩ * (N : ℝ) =
        ∑ j : Fin (N + 1), if j.val = N then walkProb N j0 K j * (N : ℝ) else 0 := by
      rw [Finset.sum_eq_single (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))]
      · simp
      · intro j _ hj
        have hne : j.val ≠ N := fun h => hj (Fin.ext h)
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hlast, walkInterior, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h0N : (0 : ℕ) ≠ N := by omega
    by_cases hjz : j.val = 0
    · simp [hjz, h0N]
    · by_cases hjN : j.val = N
      · simp [hjN]
      · have h1 : 0 < j.val ∧ j.val < N := by omega
        simp only [hjN, h1, ↓reduceIte, zero_add]
        refine mul_le_mul_of_nonneg_left ?_ (walkProb_nonneg N j0 K j)
        exact Nat.cast_le.mpr (by omega)
  have hdiv : (j0 : ℝ) / (N : ℝ) ≤ walkProb N j0 K ⟨N, Nat.lt_succ_self N⟩ + walkInterior N j0 K :=
    (div_le_iff₀ hNpos).mpr hle
  linarith [walkInterior_lt hN hj0 hj0N hK]

/-! ### Embedding the random walk on an edge `[e₂, e₁]` of `Simplex Θ` -/

variable {Θ : Type*} [Fintype Θ]

/-- Point `t • e₁ + (1 - t) • e₂` on the edge `[e₂, e₁]` of `Simplex Θ`. -/
def edgePoint (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Simplex Θ :=
  ⟨fun θ => if θ = θ₁ then t else if θ = θ₂ then 1 - t else 0,
   ⟨fun θ => by
      dsimp only
      split_ifs
      · exact ht.1
      · linarith [ht.2]
      · exact le_rfl,
    by
      have hsplit : ∑ θ : Θ, (if θ = θ₁ then t else if θ = θ₂ then 1 - t else 0) =
          (∑ θ : Θ, if θ = θ₁ then t else 0) + (∑ θ : Θ, if θ = θ₂ then 1 - t else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun θ _ => ?_
        by_cases h1 : θ = θ₁
        · subst h1; simp [hne]
        · by_cases h2 : θ = θ₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [hsplit]
      simp⟩⟩

@[simp]
lemma edgePoint_apply_fst (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (edgePoint θ₁ θ₂ hne t ht).1 θ₁ = t := by
  simp [edgePoint]

@[simp]
lemma edgePoint_apply_snd (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (edgePoint θ₁ θ₂ hne t ht).1 θ₂ = 1 - t := by
  simp [edgePoint, hne.symm]

lemma edgePoint_apply_other (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {θ : Θ} (h1 : θ ≠ θ₁) (h2 : θ ≠ θ₂) :
    (edgePoint θ₁ θ₂ hne t ht).1 θ = 0 := by
  simp [edgePoint, h1, h2]

lemma edgePoint_convex_comb (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂)
    {t₁ t₂ a b : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ⟨a • (edgePoint θ₁ θ₂ hne t₁ ht₁).1 + b • (edgePoint θ₁ θ₂ hne t₂ ht₂).1,
      convex_simplexSet Θ (edgePoint θ₁ θ₂ hne t₁ ht₁).2 (edgePoint θ₁ θ₂ hne t₂ ht₂).2
        ha hb hab⟩ =
      edgePoint θ₁ θ₂ hne (a * t₁ + b * t₂)
        ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩ := by
  ext θ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, edgePoint]
  split_ifs <;> linarith

lemma dist_edgePoint_le (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    dist (edgePoint θ₁ θ₂ hne t₁ ht₁) (edgePoint θ₁ θ₂ hne t₂ ht₂) ≤ |t₁ - t₂| := by
  change dist (edgePoint θ₁ θ₂ hne t₁ ht₁).1 (edgePoint θ₁ θ₂ hne t₂ ht₂).1 ≤ |t₁ - t₂|
  rw [dist_pi_le_iff (abs_nonneg _)]
  intro θ
  rw [Real.dist_eq]
  simp only [edgePoint]
  split_ifs
  · exact le_rfl
  · have : (1 - t₁) - (1 - t₂) = -(t₁ - t₂) := by ring
    rw [this, abs_neg]
  · simp

/-- Collinear grid points `q j = edgePoint (x0 + j * h)` on `[e₂, e₁]`. -/
def gridPoint (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (N : ℕ) (x0 h : ℝ)
    (hx : ∀ j : Fin (N + 1), x0 + (j.val : ℝ) * h ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin (N + 1)) : Simplex Θ :=
  edgePoint θ₁ θ₂ hne (x0 + (j.val : ℝ) * h) (hx j)

/-- Distribution of the walk on the grid after `n` steps. -/
def walkLaw (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (N j0 : ℕ) (hj0 : j0 ≤ N) (x0 h : ℝ)
    (hx : ∀ j : Fin (N + 1), x0 + (j.val : ℝ) * h ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : Law Θ :=
  finMix (walkProb N j0 n) (walkProb_nonneg N j0 n) (walkProb_sum_eq_one hj0 n)
    (gridPoint θ₁ θ₂ hne N x0 h hx)

/-- One-step kernel law `K(q_i)` on the grid. -/
def stepLaw (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (N : ℕ) (x0 h : ℝ)
    (hx : ∀ j : Fin (N + 1), x0 + (j.val : ℝ) * h ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin (N + 1)) : Law Θ :=
  finMix (walkStep N i) (walkStep_nonneg N i) (walkStep_sum_eq_one N i)
    (gridPoint θ₁ θ₂ hne N x0 h hx)

lemma stepLaw_eq_dirac_of_boundary (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (N : ℕ) (x0 h : ℝ)
    (hx : ∀ j : Fin (N + 1), x0 + (j.val : ℝ) * h ∈ Set.Icc (0 : ℝ) 1)
    {i : Fin (N + 1)} (hi : i.val = 0 ∨ i.val = N) :
    stepLaw θ₁ θ₂ hne N x0 h hx i = diracLaw (gridPoint θ₁ θ₂ hne N x0 h hx i) := by
  apply Subtype.ext
  ext A hA
  rw [stepLaw, finMix_apply]
  rw [Finset.sum_eq_single i]
  · have h1 : walkStep N i i = 1 := by
      unfold walkStep
      simp only [hi, ↓reduceIte]
    simp [h1, diracLaw]
  · intro j _ hj
    have h0 : walkStep N i j = 0 := by
      unfold walkStep
      simp only [hi, hj, ↓reduceIte]
    simp [h0]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

lemma barycenter_stepLaw (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (N : ℕ) (x0 h : ℝ)
    (hx : ∀ j : Fin (N + 1), x0 + (j.val : ℝ) * h ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin (N + 1)) :
    barycenter (stepLaw θ₁ θ₂ hne N x0 h hx i) = gridPoint θ₁ θ₂ hne N x0 h hx i := by
  ext θ
  rw [stepLaw, barycenter_finMix, walkStep_sum_mul]
  split_ifs with hint
  · simp only [gridPoint, edgePoint]
    rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_add, Nat.cast_one]
    split_ifs <;> ring
  · rfl

lemma walkLaw_zero (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (N j0 : ℕ) (hj0 : j0 ≤ N) (x0 h : ℝ)
    (hx : ∀ j : Fin (N + 1), x0 + (j.val : ℝ) * h ∈ Set.Icc (0 : ℝ) 1) :
    walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx 0 =
      diracLaw (gridPoint θ₁ θ₂ hne N x0 h hx ⟨j0, by omega⟩) := by
  apply Subtype.ext
  ext A hA
  rw [walkLaw, finMix_apply]
  rw [Finset.sum_eq_single (⟨j0, by omega⟩ : Fin (N + 1))]
  · simp [walkProb, diracLaw]
  · intro j _ hj
    have hne' : j.val ≠ j0 := fun heq => hj (Fin.ext heq)
    simp [walkProb, hne']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma barycenter_walkLaw (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (N j0 : ℕ) (hj0 : j0 ≤ N) (x0 h : ℝ)
    (hx : ∀ j : Fin (N + 1), x0 + (j.val : ℝ) * h ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    barycenter (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx n) =
      gridPoint θ₁ θ₂ hne N x0 h hx ⟨j0, by omega⟩ := by
  ext θ
  rw [walkLaw, barycenter_finMix]
  simp only [gridPoint, edgePoint]
  have hsum := walkProb_sum_eq_one hj0 n
  have hmean := walkProb_mean hj0 n
  split_ifs
  · calc ∑ j : Fin (N + 1), walkProb N j0 n j * (x0 + (j.val : ℝ) * h)
        = (∑ j : Fin (N + 1), walkProb N j0 n j) * x0 +
            (∑ j : Fin (N + 1), walkProb N j0 n j * (j.val : ℝ)) * h := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      _ = x0 + (j0 : ℝ) * h := by rw [hsum, hmean]; ring
  · calc ∑ j : Fin (N + 1), walkProb N j0 n j * (1 - (x0 + (j.val : ℝ) * h))
        = (∑ j : Fin (N + 1), walkProb N j0 n j) * (1 - x0) -
            (∑ j : Fin (N + 1), walkProb N j0 n j * (j.val : ℝ)) * h := by
          have : ∀ j : Fin (N + 1), walkProb N j0 n j * (1 - (x0 + (j.val : ℝ) * h)) =
              walkProb N j0 n j * (1 - x0) - walkProb N j0 n j * (j.val : ℝ) * h := by
            intro j; ring
          simp_rw [this, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = 1 - (x0 + (j0 : ℝ) * h) := by rw [hsum, hmean]; ring
  · simp

/-- Lemma 3(2): Cost bound under `Ψ^n` along the absorbing walk. -/
lemma psi_iter_walkLaw_le (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (N j0 : ℕ) (hj0 : j0 ≤ N) (x0 h : ℝ)
    (hx : ∀ j : Fin (N + 1), x0 + (j.val : ℝ) * h ∈ Set.Icc (0 : ℝ) 1)
    {D : Cost Θ} {G : Simplex Θ → ℝ} (hG_cont : Continuous G) (hG_conv : IsConvexOnSimplex G)
    (hstep_le : ∀ i : Fin (N + 1), 0 < i.val → i.val < N →
      D (stepLaw θ₁ θ₂ hne N x0 h hx i) ≤ convexPotential G (stepLaw θ₁ θ₂ hne N x0 h hx i)) :
    ∀ n : ℕ, (Psi^[n] D) (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx n) ≤
      convexPotential G (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx n) := by
  intro n
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, walkLaw_zero, D.zero_on_pointMasses]
    exact zero_le
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let q := gridPoint θ₁ θ₂ hne N x0 h hx
    let K := stepLaw θ₁ θ₂ hne N x0 h hx
    let Λn : ProbLaw (Law Θ) :=
      finMix (walkProb N j0 n) (walkProb_nonneg N j0 n) (walkProb_sum_eq_one hj0 n) K
    have hΛ_first : firstRound Λn = walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx n := by
      rw [firstRound, mapLaw_finMix]
      have hcomp : barycenter ∘ K = q := by
        funext i; exact barycenter_stepLaw θ₁ θ₂ hne N x0 h hx i
      rw [hcomp]
      rfl
    have hΛ_mix : mixture Λn = walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx (n + 1) := by
      apply Subtype.ext
      ext A hA
      rw [mixture_finMix_apply _ _ _ _ hA]
      rw [walkLaw, finMix_apply]
      simp_rw [K, stepLaw, finMix_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      congr 1
      simp only [walkProb]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (walkProb_nonneg N j0 n i) (walkStep_nonneg N i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (ENNReal.ofReal_mul (walkProb_nonneg N j0 n i)).symm
    have hadm : Admissible Λn (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx (n + 1)) := by
      refine ⟨(finite_measureSupport_finMix _ _ _ _).subset Set.sdiff_subset, ?_⟩
      rw [hΛ_mix]
      exact MPS.refl _
    have hPsi_le : Psi (Psi^[n] D) (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx (n + 1)) ≤
        (Psi^[n] D) (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx n) +
          ∑ i : Fin (N + 1), ENNReal.ofReal (walkProb N j0 n i) * (Psi^[n] D) (K i) := by
      calc Psi (Psi^[n] D) (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx (n + 1))
          ≤ (Psi^[n] D) (firstRound Λn) + ∫⁻ ρ : Law Θ, (Psi^[n] D) ρ ∂Λn.1 :=
            iInf₂_le Λn hadm
        _ = (Psi^[n] D) (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx n) +
              ∑ i : Fin (N + 1), ENNReal.ofReal (walkProb N j0 n i) * (Psi^[n] D) (K i) := by
            rw [hΛ_first, lintegral_finMix]
    have hiter_le_D : ∀ ρ : Law Θ, (Psi^[n] D) ρ ≤ D ρ := by
      intro ρ
      exact psi_iterate_antitone D ρ (Nat.zero_le n)
    have hstep_all : ∀ i : Fin (N + 1), (Psi^[n] D) (K i) ≤ convexPotential G (K i) := by
      intro i
      by_cases hbd : i.val = 0 ∨ i.val = N
      · rw [show K i = diracLaw (q i) from stepLaw_eq_dirac_of_boundary θ₁ θ₂ hne N x0 h hx hbd]
        rw [(Psi^[n] D).zero_on_pointMasses]
        exact zero_le
      · have hint : 0 < i.val ∧ i.val < N := by omega
        exact (hiter_le_D (K i)).trans (hstep_le i hint.1 hint.2)
    have hadd_real : convexPotentialReal G (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx n) +
        ∑ i : Fin (N + 1), walkProb N j0 n i * convexPotentialReal G (K i) =
        convexPotentialReal G (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx (n + 1)) := by
      have hK_bary : ∀ i : Fin (N + 1), barycenter (K i) = q i :=
        fun i => barycenter_stepLaw θ₁ θ₂ hne N x0 h hx i
      have hK_int : ∀ i : Fin (N + 1), ∫ p, G p ∂(K i).1 =
          ∑ j : Fin (N + 1), walkStep N i j * G (q j) :=
        fun i => integral_finMix _ _ _ _ G
      simp only [convexPotentialReal, barycenter_walkLaw, hK_bary, hK_int]
      simp only [walkLaw, integral_finMix]
      have hsub : ∑ i : Fin (N + 1), walkProb N j0 n i *
            ((∑ j : Fin (N + 1), walkStep N i j * G (q j)) - G (q i)) =
          (∑ j : Fin (N + 1), walkProb N j0 (n + 1) j * G (q j)) -
            (∑ i : Fin (N + 1), walkProb N j0 n i * G (q i)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [walkProb, Finset.sum_mul]
      change (∑ i, walkProb N j0 n i * G (q i) - G (q ⟨j0, by omega⟩)) +
        ∑ i, walkProb N j0 n i * ((∑ j, walkStep N i j * G (q j)) - G (q i)) =
        ∑ i, walkProb N j0 (n + 1) i * G (q i) - G (q ⟨j0, by omega⟩)
      rw [hsub]
      ring
    have hsum_enn : ∑ i : Fin (N + 1), ENNReal.ofReal (walkProb N j0 n i) * convexPotential G (K i) =
        ENNReal.ofReal (∑ i : Fin (N + 1), walkProb N j0 n i * convexPotentialReal G (K i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (walkProb_nonneg N j0 n i) (convexPotentialReal_nonneg hG_cont hG_conv (K i)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ENNReal.ofReal (walkProb N j0 n i) * ENNReal.ofReal (convexPotentialReal G (K i)) = _
      exact (ENNReal.ofReal_mul (walkProb_nonneg N j0 n i)).symm
    calc Psi (Psi^[n] D) (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx (n + 1))
        ≤ (Psi^[n] D) (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx n) +
            ∑ i : Fin (N + 1), ENNReal.ofReal (walkProb N j0 n i) * (Psi^[n] D) (K i) := hPsi_le
      _ ≤ convexPotential G (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx n) +
            ∑ i : Fin (N + 1), ENNReal.ofReal (walkProb N j0 n i) * convexPotential G (K i) := by
          refine add_le_add ih (Finset.sum_le_sum fun i _ => ?_)
          exact mul_le_mul_of_nonneg_left (hstep_all i) zero_le
      _ = ENNReal.ofReal (convexPotentialReal G (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx n)) +
            ENNReal.ofReal (∑ i : Fin (N + 1), walkProb N j0 n i * convexPotentialReal G (K i)) := by
          rw [hsum_enn]; rfl
      _ = ENNReal.ofReal (convexPotentialReal G (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx (n + 1))) := by
          rw [← ENNReal.ofReal_add (convexPotentialReal_nonneg hG_cont hG_conv _)
            (Finset.sum_nonneg fun i _ =>
              mul_nonneg (walkProb_nonneg N j0 n i) (convexPotentialReal_nonneg hG_cont hG_conv (K i))),
            hadd_real]

/-- Lemma 3(3): Exact MPS domination of a two-point target on `[e₂, e₁]` once
absorption mass at the upper endpoint reaches `lam`. -/
lemma walkLaw_mps_two_point (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) (N j0 K : ℕ) (hj0 : j0 ≤ N)
    (x0 h : ℝ) (_hh : 0 ≤ h)
    (hx : ∀ j : Fin (N + 1), x0 + (j.val : ℝ) * h ∈ Set.Icc (0 : ℝ) 1)
    {xA xB lam : ℝ} (hxA : xA ∈ Set.Icc (0 : ℝ) 1) (hxB : xB ∈ Set.Icc (0 : ℝ) 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hxAB : xA < xB) (hxBN : xB ≤ x0 + (N : ℝ) * h)
    (hmean_pi : (1 - lam) * xA + lam * xB = x0 + (j0 : ℝ) * h)
    (habs : lam ≤ walkProb N j0 K ⟨N, Nat.lt_succ_self N⟩) :
    MPS (walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx K)
      (finMix (fun b : Bool => if b then 1 - lam else lam)
        (fun b => by cases b <;> dsimp <;> linarith)
        (by simp)
        (fun b => if b then edgePoint θ₁ θ₂ hne xA hxA else edgePoint θ₁ θ₂ hne xB hxB)) := by
  let q := gridPoint θ₁ θ₂ hne N x0 h hx
  let π := finMix (fun b : Bool => if b then 1 - lam else lam)
    (fun b => by cases b <;> dsimp <;> linarith) (by simp)
    (fun b => if b then edgePoint θ₁ θ₂ hne xA hxA else edgePoint θ₁ θ₂ hne xB hxB)
  have h1ml : 0 < 1 - lam := by linarith
  have hb_pi : barycenter π = gridPoint θ₁ θ₂ hne N x0 h hx ⟨j0, by omega⟩ := by
    ext θ
    rw [barycenter_finMix]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, gridPoint, edgePoint]
    split_ifs <;> linarith
  refine ⟨by rw [barycenter_walkLaw, hb_pi], ?_⟩
  intro f hf_cont hf_conv
  let v : Fin (N + 1) → ℝ := fun j =>
    if j.val = N then (walkProb N j0 K j - lam) / (1 - lam)
    else walkProb N j0 K j / (1 - lam)
  have hv_nonneg : ∀ j : Fin (N + 1), 0 ≤ v j := by
    intro j
    simp only [v]
    split_ifs with hjN
    · have hjeq : j = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hjN
      rw [hjeq]
      exact div_nonneg (sub_nonneg.mpr habs) h1ml.le
    · exact div_nonneg (walkProb_nonneg N j0 K j) h1ml.le
  have hv_decomp : ∀ j : Fin (N + 1),
      walkProb N j0 K j = (if j.val = N then lam else 0) + (1 - lam) * v j := by
    intro j
    simp only [v]
    split_ifs <;> field_simp [h1ml.ne'] <;> ring
  have hv_sum : ∑ j : Fin (N + 1), v j = 1 := by
    have hsum1 := walkProb_sum_eq_one hj0 K
    have hsum_lam : ∑ j : Fin (N + 1), (if j.val = N then lam else 0) = lam := by
      rw [Finset.sum_eq_single (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))]
      · simp
      · intro j _ hj
        have hne' : j.val ≠ N := fun h => hj (Fin.ext h)
        simp [hne']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hcomb : ∑ j : Fin (N + 1), walkProb N j0 K j =
        (∑ j : Fin (N + 1), if j.val = N then lam else 0) +
          (1 - lam) * ∑ j : Fin (N + 1), v j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hv_decomp j
    rw [hsum1, hsum_lam] at hcomb
    nlinarith
  let ν : Law Θ := finMix v hv_nonneg hv_sum q
  let s : ℝ := ∑ j : Fin (N + 1), v j * (x0 + (j.val : ℝ) * h)
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hv_nonneg j) (hx j).1, ?_⟩
    calc s = ∑ j : Fin (N + 1), v j * (x0 + (j.val : ℝ) * h) := rfl
      _ ≤ ∑ j : Fin (N + 1), v j * 1 := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hx j).2 (hv_nonneg j)
      _ = 1 := by simp [hv_sum]
  have hb_ν : barycenter ν = edgePoint θ₁ θ₂ hne s hs_mem := by
    ext θ
    rw [barycenter_finMix]
    simp only [q, gridPoint, edgePoint]
    split_ifs
    · rfl
    · simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hv_sum]; rfl
    · simp
  have hmean_s : lam * (x0 + (N : ℝ) * h) + (1 - lam) * s = x0 + (j0 : ℝ) * h := by
    have hmeanK := walkProb_mean hj0 K
    have hcomb : ∑ j : Fin (N + 1), walkProb N j0 K j * (x0 + (j.val : ℝ) * h) =
        lam * (x0 + (N : ℝ) * h) + (1 - lam) * s := by
      have hlam_term : lam * (x0 + (N : ℝ) * h) =
          ∑ j : Fin (N + 1), (if j.val = N then lam else 0) * (x0 + (j.val : ℝ) * h) := by
        rw [Finset.sum_eq_single (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))]
        · simp
        · intro j _ hj
          have hne' : j.val ≠ N := fun h => hj (Fin.ext h)
          simp [hne']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hlam_term, show (1 - lam) * s = ∑ j : Fin (N + 1), ((1 - lam) * v j) * (x0 + (j.val : ℝ) * h) by
        simp only [s, Finset.mul_sum, mul_assoc], ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul, ← hv_decomp j]
    have hmean_x : ∑ j : Fin (N + 1), walkProb N j0 K j * (x0 + (j.val : ℝ) * h) =
        x0 + (j0 : ℝ) * h := by
      calc ∑ j : Fin (N + 1), walkProb N j0 K j * (x0 + (j.val : ℝ) * h)
          = (∑ j : Fin (N + 1), walkProb N j0 K j) * x0 +
              (∑ j : Fin (N + 1), walkProb N j0 K j * (j.val : ℝ)) * h := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
        _ = x0 + (j0 : ℝ) * h := by rw [walkProb_sum_eq_one hj0 K, hmeanK]; ring
    linarith
  have hs_le_xA : s ≤ xA := by nlinarith
  have hjensen : f (edgePoint θ₁ θ₂ hne s hs_mem) ≤ ∑ j : Fin (N + 1), v j * f (q j) := by
    have hj := jensen_simplex hf_cont hf_conv ν
    rw [hb_ν, show ∫ p, f p ∂ν.1 = ∑ j : Fin (N + 1), v j * f (q j) from integral_finMix _ _ _ _ f] at hj
    exact hj
  have hwalk_eq : ∫ p, f p ∂(walkLaw θ₁ θ₂ hne N j0 hj0 x0 h hx K).1 =
      lam * f (q ⟨N, Nat.lt_succ_self N⟩) + (1 - lam) * ∑ j : Fin (N + 1), v j * f (q j) := by
    rw [walkLaw, integral_finMix]
    have hlam_f : lam * f (q ⟨N, Nat.lt_succ_self N⟩) =
        ∑ j : Fin (N + 1), (if j.val = N then lam else 0) * f (q j) := by
      rw [Finset.sum_eq_single (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))]
      · simp
      · intro j _ hj
        have hne' : j.val ≠ N := fun h => hj (Fin.ext h)
        simp [hne']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hlam_f, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← add_mul, ← hv_decomp j]
  have hpi_eq : ∫ p, f p ∂π.1 =
      (1 - lam) * f (edgePoint θ₁ θ₂ hne xA hxA) + lam * f (edgePoint θ₁ θ₂ hne xB hxB) := by
    rw [integral_finMix]
    simp
  -- Two secant convexity inequalities from `IsConvexOnSimplex f`.
  have hsec1 : (xB - s) * f (edgePoint θ₁ θ₂ hne xA hxA) ≤
      (xB - xA) * f (edgePoint θ₁ θ₂ hne s hs_mem) +
        (xA - s) * f (edgePoint θ₁ θ₂ hne xB hxB) := by
    have hden : 0 < xB - s := by linarith
    let a1 : ℝ := (xB - xA) / (xB - s)
    let b1 : ℝ := (xA - s) / (xB - s)
    have ha1 : 0 ≤ a1 := div_nonneg (by linarith) hden.le
    have hb1 : 0 ≤ b1 := div_nonneg (by linarith) hden.le
    have hab1 : a1 + b1 = 1 := by simp only [a1, b1]; field_simp [hden.ne']; ring
    have hcomb1 := hf_conv (edgePoint θ₁ θ₂ hne s hs_mem) (edgePoint θ₁ θ₂ hne xB hxB)
      a1 b1 ha1 hb1 hab1
    rw [edgePoint_convex_comb θ₁ θ₂ hne hs_mem hxB ha1 hb1 hab1] at hcomb1
    have hval1 : a1 * s + b1 * xB = xA := by simp only [a1, b1]; field_simp [hden.ne']; ring
    have hpt1 : edgePoint θ₁ θ₂ hne (a1 * s + b1 * xB)
        ⟨by nlinarith [hs_mem.1, hxB.1], by nlinarith [hs_mem.2, hxB.2]⟩ =
        edgePoint θ₁ θ₂ hne xA hxA := by
      ext θ; simp [edgePoint, hval1]
    rw [hpt1] at hcomb1
    have hmul := mul_le_mul_of_nonneg_left hcomb1 hden.le
    simp only [a1, b1] at hmul
    have hsimp1 : (xB - s) * ((xB - xA) / (xB - s) * f (edgePoint θ₁ θ₂ hne s hs_mem) +
        (xA - s) / (xB - s) * f (edgePoint θ₁ θ₂ hne xB hxB)) =
        (xB - xA) * f (edgePoint θ₁ θ₂ hne s hs_mem) +
          (xA - s) * f (edgePoint θ₁ θ₂ hne xB hxB) := by
      field_simp [hden.ne']
    linarith
  have hsec2 : (x0 + (N : ℝ) * h - xA) * f (edgePoint θ₁ θ₂ hne xB hxB) ≤
      (x0 + (N : ℝ) * h - xB) * f (edgePoint θ₁ θ₂ hne xA hxA) +
        (xB - xA) * f (q ⟨N, Nat.lt_succ_self N⟩) := by
    let xN : ℝ := x0 + (N : ℝ) * h
    have hxN : xN ∈ Set.Icc (0 : ℝ) 1 := hx ⟨N, Nat.lt_succ_self N⟩
    have hden : 0 < xN - xA := by linarith
    let a2 : ℝ := (xN - xB) / (xN - xA)
    let b2 : ℝ := (xB - xA) / (xN - xA)
    have ha2 : 0 ≤ a2 := div_nonneg (by linarith) hden.le
    have hb2 : 0 ≤ b2 := div_nonneg (by linarith) hden.le
    have hab2 : a2 + b2 = 1 := by simp only [a2, b2]; field_simp [hden.ne']; ring
    have hcomb2 := hf_conv (edgePoint θ₁ θ₂ hne xA hxA) (edgePoint θ₁ θ₂ hne xN hxN)
      a2 b2 ha2 hb2 hab2
    rw [edgePoint_convex_comb θ₁ θ₂ hne hxA hxN ha2 hb2 hab2] at hcomb2
    have hval2 : a2 * xA + b2 * xN = xB := by simp only [a2, b2]; field_simp [hden.ne']; ring
    have hpt2 : edgePoint θ₁ θ₂ hne (a2 * xA + b2 * xN)
        ⟨by nlinarith [hxA.1, hxN.1], by nlinarith [hxA.2, hxN.2]⟩ =
        edgePoint θ₁ θ₂ hne xB hxB := by
      ext θ; simp [edgePoint, hval2]
    rw [hpt2] at hcomb2
    have hmul := mul_le_mul_of_nonneg_left hcomb2 hden.le
    simp only [a2, b2] at hmul
    have hsimp2 : (xN - xA) * ((xN - xB) / (xN - xA) * f (edgePoint θ₁ θ₂ hne xA hxA) +
        (xB - xA) / (xN - xA) * f (edgePoint θ₁ θ₂ hne xN hxN)) =
        (xN - xB) * f (edgePoint θ₁ θ₂ hne xA hxA) +
          (xB - xA) * f (edgePoint θ₁ θ₂ hne xN hxN) := by
      field_simp [hden.ne']
    have hqN : q ⟨N, Nat.lt_succ_self N⟩ = edgePoint θ₁ θ₂ hne xN hxN := rfl
    rw [hqN]
    linarith
  have hcombine : (1 - lam) * f (edgePoint θ₁ θ₂ hne xA hxA) +
      lam * f (edgePoint θ₁ θ₂ hne xB hxB) ≤
      (1 - lam) * f (edgePoint θ₁ θ₂ hne s hs_mem) +
        lam * f (q ⟨N, Nat.lt_succ_self N⟩) := by
    set fA := f (edgePoint θ₁ θ₂ hne xA hxA)
    set fB := f (edgePoint θ₁ θ₂ hne xB hxB)
    set fs := f (edgePoint θ₁ θ₂ hne s hs_mem)
    set fN := f (q ⟨N, Nat.lt_succ_self N⟩)
    set xN := x0 + (N : ℝ) * h
    have h1 := mul_le_mul_of_nonneg_left hsec1 h1ml.le
    have h2 := mul_le_mul_of_nonneg_left hsec2 hlam0.le
    have hbalance : (1 - lam) * (xA - s) = lam * (xN - xB) := by
      have : lam * xN + (1 - lam) * s = (1 - lam) * xA + lam * xB := hmean_s.trans hmean_pi.symm
      linarith
    have hdiff_eq :
        (xB - xA) * ((1 - lam) * fs + lam * fN - ((1 - lam) * fA + lam * fB)) =
        ((1 - lam) * ((xB - xA) * fs + (xA - s) * fB) - (1 - lam) * ((xB - s) * fA)) +
        (lam * ((xN - xB) * fA + (xB - xA) * fN) - lam * ((xN - xA) * fB)) +
        ((1 - lam) * (xA - s) - lam * (xN - xB)) * (fA - fB) := by ring
    have hkey : 0 ≤ (xB - xA) * ((1 - lam) * fs + lam * fN - ((1 - lam) * fA + lam * fB)) := by
      rw [hdiff_eq, hbalance, sub_self, zero_mul, add_zero]
      linarith [h1, h2]
    have hdx : 0 < xB - xA := by linarith
    have hnn : 0 ≤ (1 - lam) * fs + lam * fN - ((1 - lam) * fA + lam * fB) :=
      nonneg_of_mul_nonneg_right hkey hdx
    linarith
  rw [hpi_eq, hwalk_eq]
  have hmul_j : (1 - lam) * f (edgePoint θ₁ θ₂ hne s hs_mem) ≤
      (1 - lam) * ∑ j : Fin (N + 1), v j * f (q j) :=
    mul_le_mul_of_nonneg_left hjensen h1ml.le
  linarith

end RandomWalk

/-! ## Section 4: Theorem 2 counterexample and main disproof of FE-281 -/

section Counterexample

variable {Θ : Type*} [Fintype Θ]

/-- Vertex `e_θ = δ_θ ∈ P(Θ)`. -/
def vertex (θ : Θ) : Simplex Θ :=
  ⟨fun η => if η = θ then 1 else 0,
   ⟨fun η => by dsimp only; split_ifs <;> norm_num, by simp⟩⟩

@[simp]
lemma vertex_apply (θ η : Θ) : (vertex θ).1 η = if η = θ then 1 else 0 := rfl

lemma vertex_injective : Function.Injective (vertex (Θ := Θ)) := by
  intro θ₁ θ₂ h
  have h1 : (vertex θ₁).1 θ₁ = (vertex θ₂).1 θ₁ := congrArg (fun p : Simplex Θ => p.1 θ₁) h
  simp only [vertex_apply, ↓reduceIte] at h1
  by_contra hne
  simp [hne] at h1

/-- Opposite-face point `q̃ = 2 q - e_{θ₁} ∈ P(Θ)` for `q ∈ P(Θ)` with `q(θ₁) = 1 / 2`. -/
def qtilde (θ₁ : Θ) (q : Simplex Θ) (hq : q.1 θ₁ = 1 / 2) : Simplex Θ :=
  ⟨fun η => if η = θ₁ then 0 else 2 * q.1 η,
   ⟨fun η => by
      dsimp only
      split_ifs
      · exact le_rfl
      · linarith [q.2.1 η],
    by
      have hadd : (∑ η : Θ, if η = θ₁ then 0 else 2 * q.1 η) + 2 * q.1 θ₁ =
          ∑ η : Θ, 2 * q.1 η := by
        have hsing : 2 * q.1 θ₁ = ∑ η : Θ, if η = θ₁ then 2 * q.1 η else 0 := by simp
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun η _ => ?_
        split_ifs <;> ring
      have htot : ∑ η : Θ, 2 * q.1 η = 2 := by
        rw [← Finset.mul_sum, q.2.2]; ring
      linarith⟩⟩

/-- Big-jump two-point law `ρ*_q = (1/2) δ_{e₁} + (1/2) δ_{q̃}` with barycenter `q`. -/
def bigJump (θ₁ : Θ) (q : Simplex Θ) (hq : q.1 θ₁ = 1 / 2) : Law Θ :=
  finMix (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => by norm_num) (by simp)
    (fun b => if b then vertex θ₁ else qtilde θ₁ q hq)

lemma barycenter_bigJump (θ₁ : Θ) (q : Simplex Θ) (hq : q.1 θ₁ = 1 / 2) :
    barycenter (bigJump θ₁ q hq) = q := by
  ext η
  rw [bigJump, barycenter_finMix]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, vertex_apply, qtilde]
  split_ifs with h
  · subst h; linarith
  · ring

lemma vertex_mem_support_bigJump (θ₁ : Θ) (q : Simplex Θ) (hq : q.1 θ₁ = 1 / 2) :
    vertex θ₁ ∈ measureSupport (bigJump θ₁ q hq).1 := by
  unfold bigJump
  exact mem_measureSupport_finMix (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (by simp) (fun b => if b then vertex θ₁ else qtilde θ₁ q hq) (i := true) (by norm_num)

lemma bigJump_not_mem_pointMasses (θ₁ : Θ) (q : Simplex Θ) (hq : q.1 θ₁ = 1 / 2) :
    bigJump θ₁ q hq ∉ PointMasses Θ := by
  rintro ⟨p, hp⟩
  have h1 : vertex θ₁ ∈ measureSupport (diracLaw p).1 := by
    rw [hp]; exact vertex_mem_support_bigJump θ₁ q hq
  have h2 : qtilde θ₁ q hq ∈ measureSupport (diracLaw p).1 := by
    rw [hp]
    unfold bigJump
    exact mem_measureSupport_finMix (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => by norm_num)
      (by simp) (fun b => if b then vertex θ₁ else qtilde θ₁ q hq) (i := false)
      (by norm_num)
  have hp1 : vertex θ₁ = p := Set.mem_singleton_iff.mp (measureSupport_diracLaw_subset p h1)
  have hp2 : qtilde θ₁ q hq = p := Set.mem_singleton_iff.mp (measureSupport_diracLaw_subset p h2)
  have heq : (vertex θ₁).1 θ₁ = (qtilde θ₁ q hq).1 θ₁ := by rw [hp1, ← hp2]
  simp [vertex, qtilde] at heq

/-- Predicate identifying the big-jump family `S*` on `{ q(θ₁) = 1 / 2 }`. -/
def isBigJump (θ₁ : Θ) (ρ : Law Θ) : Prop :=
  ∃ (q : Simplex Θ) (hq : q.1 θ₁ = 1 / 2), ρ = bigJump θ₁ q hq

/-- Quadratic coordinate function `p ↦ (p(θ₁))^2` on `P(Θ)`. -/
def sqCoord (θ₁ : Θ) (p : Simplex Θ) : ℝ := (p.1 θ₁) ^ 2

lemma continuous_sqCoord (θ₁ : Θ) : Continuous (sqCoord (Θ := Θ) θ₁) :=
  ((continuous_apply θ₁).comp continuous_subtype_val).pow 2

lemma isConvexOnSimplex_sqCoord (θ₁ : Θ) : IsConvexOnSimplex (sqCoord (Θ := Θ) θ₁) := by
  intro x y a b ha hb hab
  simp only [sqCoord, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsq : 0 ≤ a * b * (x.1 θ₁ - y.1 θ₁) ^ 2 := by positivity
  nlinarith [hab]

/-- Primary disproof direct cost `C` of Theorem 2. -/
def C_counter (θ₁ : Θ) : Cost Θ where
  toFun ρ :=
    if ρ ∈ PointMasses Θ then 0
    else if (barycenter ρ).1 θ₁ ≠ 1 / 2 then convexPotential (sqCoord θ₁) ρ
    else if isBigJump θ₁ ρ then 1
    else ⊤
  zero_on_pointMasses p := by simp [diracLaw_mem_pointMasses]

/-- Primary disproof two-point target belief distribution `π = (2/3) δ_{q(1/4)} + (1/3) δ_{q(3/4)}`. -/
def π_counter (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) : Law Θ :=
  finMix
    (fun b : Bool => if b then (2 / 3 : ℝ) else 1 / 3)
    (fun b => by cases b <;> dsimp <;> norm_num)
    (by simp; norm_num)
    (fun b => if b then edgePoint θ₁ θ₂ hne (1 / 4) (by norm_num)
              else edgePoint θ₁ θ₂ hne (3 / 4) (by norm_num))

lemma barycenter_π_counter (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) :
    (barycenter (π_counter θ₁ θ₂ hne)).1 θ₁ = 5 / 12 := by
  rw [π_counter, barycenter_finMix]
  simp
  norm_num

lemma sqCoord_potential_π_counter (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) :
    convexPotentialReal (sqCoord θ₁) (π_counter θ₁ θ₂ hne) = 1 / 18 := by
  rw [convexPotentialReal, sqCoord, barycenter_π_counter, π_counter, integral_finMix]
  simp [sqCoord]
  norm_num

/-- Step 1 of Theorem 2: `B(C) = P \ { vertices }`. -/
lemma feasiblePriors_C_counter (θ₁ : Θ) :
    feasiblePriors (C_counter θ₁) = { q : Simplex Θ | ∀ θ : Θ, q ≠ vertex θ } := by
  ext q
  simp only [feasiblePriors, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ρ, hρT, -, hρb⟩ θ hq
    -- A law with barycenter at a vertex must be the Dirac mass at that vertex.
    have hint : ∫ p : Simplex Θ, (1 - p.1 θ) ∂ρ.1 = 0 := by
      have hsub : ∫ p : Simplex Θ, (1 - p.1 θ) ∂ρ.1 =
          (∫ _ : Simplex Θ, (1 : ℝ) ∂ρ.1) - ∫ p : Simplex Θ, p.1 θ ∂ρ.1 :=
        integral_sub (integrable_const _)
          (integrable_continuous_simplex ρ ((continuous_apply θ).comp continuous_subtype_val))
      rw [hsub, integral_const, ← barycenter_apply, hρb, hq]
      simp
    have hnn : ∀ p : Simplex Θ, 0 ≤ 1 - p.1 θ := fun p => by linarith [simplex_le_one p θ]
    have hcont : Continuous (fun p : Simplex Θ => 1 - p.1 θ) :=
      continuous_const.sub ((continuous_apply θ).comp continuous_subtype_val)
    have hae : (fun p : Simplex Θ => 1 - p.1 θ) =ᵐ[ρ.1] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn (integrable_continuous_simplex ρ hcont)).mp hint
    have hcompl : ρ.1 {vertex θ}ᶜ = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hae
      refine le_antisymm ((measure_mono ?_).trans hae.le) zero_le
      intro p hp
      simp only [Set.mem_ofPred_eq, Pi.zero_apply]
      intro h0
      have hpθ : p.1 θ = 1 := by linarith
      have hrest : ∑ η ∈ Finset.univ.erase θ, p.1 η = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun η => p.1 η) (Finset.mem_univ θ)
        linarith [p.2.2]
      have hother : ∀ η : Θ, η ≠ θ → p.1 η = 0 := fun η hη =>
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => p.2.1 x).mp hrest η
          (Finset.mem_erase.mpr ⟨hη, Finset.mem_univ η⟩)
      have hpeq : p = vertex θ := by
        ext η
        by_cases h : η = θ
        · subst h; simp [hpθ]
        · simp [h, hother η h]
      exact hp hpeq
    exact hρT ⟨vertex θ, (law_eq_diracLaw_of_measure_compl_singleton_zero hcompl).symm⟩
  · intro hnotvert
    by_cases hhalf : q.1 θ₁ = 1 / 2
    · refine ⟨bigJump θ₁ q hhalf, bigJump_not_mem_pointMasses θ₁ q hhalf, ?_,
        barycenter_bigJump θ₁ q hhalf⟩
      simp only [C_counter, bigJump_not_mem_pointMasses θ₁ q hhalf, barycenter_bigJump,
        hhalf, ne_eq, not_true_eq_false, ↓reduceIte]
      have hbj : isBigJump θ₁ (bigJump θ₁ q hhalf) := ⟨q, hhalf, rfl⟩
      simp [hbj]
    · -- Express `q` as a non-degenerate mixture of vertices.
      let ρ : Law Θ := finMix (fun θ => q.1 θ) q.2.1 q.2.2 vertex
      have hρb : barycenter ρ = q := by
        ext η
        rw [barycenter_finMix]
        rw [Finset.sum_eq_single η]
        · simp
        · intro θ _ hθ; simp [Ne.symm hθ]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ η))
      have hρT : ρ ∉ PointMasses Θ := by
        rintro ⟨p, hp⟩
        -- Since `q` is not a vertex, some coordinate satisfies `0 < q η < 1`, so there exist
        -- two distinct coordinates with strictly positive weight.
        have hex1 : ∃ η₁ : Θ, 0 < q.1 η₁ := by
          by_contra hall
          push Not at hall
          have h0 : ∑ η : Θ, q.1 η = 0 :=
            Finset.sum_eq_zero fun η _ => le_antisymm (hall η) (q.2.1 η)
          linarith [q.2.2]
        rcases hex1 with ⟨η₁, hη₁⟩
        have hlt1 : q.1 η₁ < 1 := by
          refine lt_of_le_of_ne (simplex_le_one q η₁) fun heq1 => ?_
          have hrest : ∑ η ∈ Finset.univ.erase η₁, q.1 η = 0 := by
            have hsplit := Finset.add_sum_erase Finset.univ (fun η => q.1 η) (Finset.mem_univ η₁)
            linarith [q.2.2]
          have hqeq : q = vertex η₁ := by
            ext η
            by_cases h : η = η₁
            · subst h; simp [heq1]
            · simp [h, (Finset.sum_eq_zero_iff_of_nonneg fun x _ => q.2.1 x).mp hrest η
                (Finset.mem_erase.mpr ⟨h, Finset.mem_univ η⟩)]
          exact hnotvert η₁ hqeq
        have hex2 : ∃ η₂ : Θ, η₂ ≠ η₁ ∧ 0 < q.1 η₂ := by
          by_contra hall
          push Not at hall
          have hrest : ∑ η ∈ Finset.univ.erase η₁, q.1 η = 0 :=
            Finset.sum_eq_zero fun η hη =>
              le_antisymm (hall η (Finset.mem_erase.mp hη).1) (q.2.1 η)
          have hsplit := Finset.add_sum_erase Finset.univ (fun η => q.1 η) (Finset.mem_univ η₁)
          linarith [q.2.2]
        rcases hex2 with ⟨η₂, hne12, hη₂⟩
        have hm1 : vertex η₁ ∈ measureSupport (diracLaw p).1 := by
          rw [hp]; exact mem_measureSupport_finMix _ _ _ vertex hη₁
        have hm2 : vertex η₂ ∈ measureSupport (diracLaw p).1 := by
          rw [hp]; exact mem_measureSupport_finMix _ _ _ vertex hη₂
        have heq1 : vertex η₁ = p := Set.mem_singleton_iff.mp (measureSupport_diracLaw_subset p hm1)
        have heq2 : vertex η₂ = p := Set.mem_singleton_iff.mp (measureSupport_diracLaw_subset p hm2)
        exact hne12 (vertex_injective (heq2.trans heq1.symm))
      refine ⟨ρ, hρT, ?_, hρb⟩
      simp only [C_counter, hρT, hρb, hhalf, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ENNReal.ofReal_lt_top

/-- Step 2 of Theorem 2: `B(I(C)) ⊆ { q | q(θ₁) ≠ 1 / 2 }` and `1/18 ≤ I(C)(π)`. -/
lemma step2_C_counter (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) :
    feasiblePriors (I (C_counter θ₁)) ⊆ { q : Simplex Θ | q.1 θ₁ ≠ 1 / 2 } ∧
      ENNReal.ofReal (1 / 18) ≤ I (C_counter θ₁) (π_counter θ₁ θ₂ hne) := by
  let U₀ : Set (Set (Simplex Θ)) := { { p : Simplex Θ | p ≠ vertex θ₁ } }
  have hU₀ : IsOpenCover (feasiblePriors (C_counter θ₁)) U₀ := by
    refine ⟨?_, ?_⟩
    · intro u hu
      rw [Set.mem_singleton_iff.mp hu]
      exact isClosed_singleton.isOpen_compl
    · intro q hq
      rw [feasiblePriors_C_counter] at hq
      exact Set.mem_sUnion.mpr ⟨{ p : Simplex Θ | p ≠ vertex θ₁ }, Set.mem_singleton _, hq θ₁⟩
  let D₀ : Cost Θ := restrictCover (C_counter θ₁) U₀
  have hkill : ∀ ρ : Law Θ, ρ ∉ PointMasses Θ → (barycenter ρ).1 θ₁ = 1 / 2 → D₀ ρ = ⊤ := by
    intro ρ hρT hρb
    by_cases hbj : isBigJump θ₁ ρ
    · rcases hbj with ⟨q, hq, rfl⟩
      simp only [D₀, restrictCover, hρT, false_or]
      have hnotcov : ¬ ∃ u ∈ U₀, measureSupport (bigJump θ₁ q hq).1 ⊆ u := by
        rintro ⟨u, hu, hsub⟩
        rw [Set.mem_singleton_iff.mp hu] at hsub
        exact hsub (vertex_mem_support_bigJump θ₁ q hq) rfl
      simp [hnotcov]
    · simp only [D₀, restrictCover]
      split_ifs
      · simp only [C_counter, hρT, hρb, hbj, ne_eq, not_true_eq_false, ↓reduceIte]
      · rfl
  have hBsub : feasiblePriors (I (C_counter θ₁)) ⊆ { q : Simplex Θ | q.1 θ₁ ≠ 1 / 2 } := by
    intro q hq
    rcases feasiblePriors_I_subset (C_counter θ₁) hU₀ hq with ⟨ρ, hρT, hρlt, rfl⟩
    intro heq
    exact hρlt.ne (hkill ρ hρT heq)
  have hD₀_ge : convexPotential (sqCoord θ₁) ≤ D₀ := by
    intro ρ
    by_cases hρT : ρ ∈ PointMasses Θ
    · rw [(convexPotential (sqCoord θ₁)).zero_of_mem_pointMasses hρT]; exact zero_le
    · by_cases hhalf : (barycenter ρ).1 θ₁ = 1 / 2
      · rw [hkill ρ hρT hhalf]; exact le_top
      · simp only [D₀, restrictCover]
        split_ifs
        · simp only [C_counter, hρT, hhalf, ne_eq, not_false_eq_true, ↓reduceIte]
          exact le_rfl
        · exact le_top
  have hlower : ENNReal.ofReal (1 / 18) ≤ I (C_counter θ₁) (π_counter θ₁ θ₂ hne) := by
    calc ENNReal.ofReal (1 / 18)
        = convexPotential (sqCoord θ₁) (π_counter θ₁ θ₂ hne) := by
          simp [convexPotential, sqCoord_potential_π_counter]
      _ ≤ Phi D₀ (π_counter θ₁ θ₂ hne) :=
          convexPotential_le_phi (continuous_sqCoord θ₁) (isConvexOnSimplex_sqCoord θ₁) hD₀_ge _
      _ ≤ I (C_counter θ₁) (π_counter θ₁ θ₂ hne) := phi_le_I (C_counter θ₁) hU₀ _
  exact ⟨hBsub, hlower⟩

/-- Step 3 of Theorem 2: `I(I(C))(π) = ⊤`. -/
lemma I_I_C_counter_eq_top (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) :
    I (I (C_counter θ₁)) (π_counter θ₁ θ₂ hne) = ⊤ := by
  let E : Cost Θ := I (C_counter θ₁)
  let V₁ : Set (Simplex Θ) := { p : Simplex Θ | p.1 θ₁ < 1 / 2 }
  let V₂ : Set (Simplex Θ) := { p : Simplex Θ | 1 / 2 < p.1 θ₁ }
  let V : Set (Set (Simplex Θ)) := { V₁, V₂ }
  have hV₁_open : IsOpen V₁ :=
    isOpen_lt ((continuous_apply θ₁).comp continuous_subtype_val) continuous_const
  have hV₂_open : IsOpen V₂ :=
    isOpen_lt continuous_const ((continuous_apply θ₁).comp continuous_subtype_val)
  have hVcov : IsOpenCover (feasiblePriors E) V := by
    refine ⟨?_, ?_⟩
    · intro u hu
      rcases hu with rfl | rfl
      · exact hV₁_open
      · exact hV₂_open
    · intro q hq
      have hne_half : q.1 θ₁ ≠ 1 / 2 := (step2_C_counter θ₁ θ₂ hne).1 hq
      rcases lt_or_gt_of_ne hne_half with hlt | hgt
      · exact Set.mem_sUnion.mpr ⟨V₁, Set.mem_insert _ _, hlt⟩
      · exact Set.mem_sUnion.mpr ⟨V₂, Set.mem_insert_of_mem _ (Set.mem_singleton _), hgt⟩
  let g : Simplex Θ → ℝ := fun p => max (p.1 θ₁ - 1 / 2) 0
  have hg_cont : Continuous g :=
    (((continuous_apply θ₁).comp continuous_subtype_val).sub continuous_const).max continuous_const
  have hg_conv : IsConvexOnSimplex g := by
    intro x y a b ha hb hab
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have haff : a * x.1 θ₁ + b * y.1 θ₁ - 1 / 2 =
        a * (x.1 θ₁ - 1 / 2) + b * (y.1 θ₁ - 1 / 2) := by
      calc a * x.1 θ₁ + b * y.1 θ₁ - 1 / 2
          = a * x.1 θ₁ + b * y.1 θ₁ - (a + b) * (1 / 2) := by rw [hab, one_mul]
        _ = a * (x.1 θ₁ - 1 / 2) + b * (y.1 θ₁ - 1 / 2) := by ring
    rw [haff]
    refine max_le ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  have hbarrier : ∀ ρ : Law Θ, restrictCover E V ρ < ⊤ → convexPotentialReal g ρ = 0 := by
    intro ρ hlt
    have hcond : ρ ∈ PointMasses Θ ∨ ∃ u ∈ V, measureSupport ρ.1 ⊆ u := by
      by_contra hnot
      have htop : restrictCover E V ρ = ⊤ := by simp [restrictCover, hnot]
      exact hlt.ne htop
    rcases hcond with ⟨p, rfl⟩ | ⟨u, hu, hsub⟩
    · simp only [convexPotentialReal, barycenter_diracLaw]; simp [diracLaw]
    · have hae_supp : ∀ᵐ p ∂ρ.1, p ∈ measureSupport ρ.1 := by
        rw [ae_iff]
        exact measure_compl_measureSupport ρ.1
      rcases hu with rfl | rfl
      · -- `supp ρ ⊆ V₁ = { p θ₁ < 1 / 2 }`
        have hae_lt : ∀ᵐ p ∂ρ.1, p.1 θ₁ < 1 / 2 := hae_supp.mono fun p hp => hsub hp
        have hae_g0 : (fun p : Simplex Θ => g p) =ᵐ[ρ.1] fun _ => (0 : ℝ) :=
          hae_lt.mono fun p hp => by simp only [g, max_eq_right_iff]; linarith
        have hint_g0 : ∫ p : Simplex Θ, g p ∂ρ.1 = 0 := by
          rw [integral_congr_ae hae_g0, integral_zero]
        have hb_le : (barycenter ρ).1 θ₁ ≤ 1 / 2 := by
          rw [barycenter_apply]
          have hle := integral_mono_ae
            (integrable_continuous_simplex ρ ((continuous_apply θ₁).comp continuous_subtype_val))
            (integrable_const (1 / 2 : ℝ))
            (hae_lt.mono fun p hp => hp.le)
          simpa using hle
        have hgb0 : g (barycenter ρ) = 0 := by
          simp only [g, max_eq_right_iff]; linarith
        rw [convexPotentialReal, hint_g0, hgb0, sub_self]
      · -- `supp ρ ⊆ V₂ = { 1 / 2 < p θ₁ }`
        have hae_gt : ∀ᵐ p ∂ρ.1, 1 / 2 < p.1 θ₁ := hae_supp.mono fun p hp => hsub hp
        have hae_gaff : (fun p : Simplex Θ => g p) =ᵐ[ρ.1] fun p => p.1 θ₁ - 1 / 2 :=
          hae_gt.mono fun p hp => by simp only [g, max_eq_left_iff]; linarith
        have hint_gaff : ∫ p : Simplex Θ, g p ∂ρ.1 = (barycenter ρ).1 θ₁ - 1 / 2 := by
          have hint1 : Integrable (fun p : Simplex Θ => p.1 θ₁) ρ.1 :=
            integrable_continuous_simplex ρ ((continuous_apply θ₁).comp continuous_subtype_val)
          rw [integral_congr_ae hae_gaff,
            integral_sub hint1 (integrable_const (1 / 2 : ℝ)), integral_const]
          simp [barycenter_apply]
        have hb_ge : 1 / 2 ≤ (barycenter ρ).1 θ₁ := by
          rw [barycenter_apply]
          have hge := integral_mono_ae
            (integrable_const (1 / 2 : ℝ))
            (integrable_continuous_simplex ρ ((continuous_apply θ₁).comp continuous_subtype_val))
            (hae_gt.mono fun p hp => hp.le)
          simpa using hge
        have hgb : g (barycenter ρ) = (barycenter ρ).1 θ₁ - 1 / 2 := by
          simp only [g, max_eq_left_iff]; linarith
        rw [convexPotentialReal, hint_gaff, hgb, sub_self]
  have hpos_pi : 0 < convexPotentialReal g (π_counter θ₁ θ₂ hne) := by
    have hgb : g (barycenter (π_counter θ₁ θ₂ hne)) = 0 := by
      simp only [g, barycenter_π_counter, max_eq_right_iff]; norm_num
    rw [convexPotentialReal, hgb, π_counter, integral_finMix]
    simp [g]
    norm_num
  have hphi_top : Phi (restrictCover E V) (π_counter θ₁ θ₂ hne) = ⊤ :=
    phi_eq_top_of_barrier hg_cont hg_conv hbarrier hpos_pi
  exact eq_top_iff.mpr (hphi_top ▸ phi_le_I E hVcov (π_counter θ₁ θ₂ hne))

/-- Grid-walk upper bound for a fixed open cover `U` with Lebesgue number `δ` on `[7/36, 29/36]`. -/
lemma phi_restrictCover_C_counter_le_eps (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂)
    (U : Set (Set (Simplex Θ))) {δ : ℝ} (hδ_pos : 0 < δ)
    (hlebesgue : ∀ t : Set.Icc (7 / 36 : ℝ) (29 / 36),
      ∃ u ∈ U, Metric.ball (edgePoint θ₁ θ₂ hne t.1 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩) δ ⊆ u)
    {ε : ℝ} (hε : 0 < ε) :
    Phi (restrictCover (C_counter θ₁) U) (π_counter θ₁ θ₂ hne) ≤
      ENNReal.ofReal (1 / 18 + ε) := by
  let r : ℝ := min δ ε
  have hr_pos : 0 < r := lt_min hδ_pos hε
  let M : ℕ := Nat.ceil (1 / (12 * r)) + 1
  have hM_ge1 : 1 ≤ M := by omega
  have hM_gt : 1 / (12 * r) < (M : ℝ) := by
    have h1 : 1 / (12 * r) ≤ (Nat.ceil (1 / (12 * r)) : ℝ) := Nat.le_ceil _
    have h2 : (M : ℝ) = (Nat.ceil (1 / (12 * r)) : ℝ) + 1 := by simp [M]
    linarith
  let h : ℝ := 1 / (6 * (2 * (M : ℝ) + 1))
  have hden_pos : (0 : ℝ) < 6 * (2 * (M : ℝ) + 1) := by positivity
  have hh_pos : 0 < h := div_pos zero_lt_one hden_pos
  have hh_lt_r : h < r := by
    rw [div_lt_iff₀ hden_pos]
    have h12 : 1 < 12 * r * (M : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 12 * r)).mp hM_gt
      linarith
    have h6r : 0 < 6 * r := by positivity
    have hEq : r * (6 * (2 * (M : ℝ) + 1)) = 12 * r * (M : ℝ) + 6 * r := by ring
    linarith
  have hh_lt_δ : h < δ := lt_of_lt_of_le hh_lt_r (min_le_left δ ε)
  have hh_lt_ε : h < ε := lt_of_lt_of_le hh_lt_r (min_le_right δ ε)
  have hh_le_18 : h ≤ 1 / 18 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 18)]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_ge1
    linarith
  let L : ℕ := 2 * M + 2
  let N : ℕ := 6 * M + 5
  let K : ℕ := 3 * N ^ 3
  have hN1 : 1 ≤ N := by omega
  have hL1 : 1 ≤ L := by omega
  have hLN : L < N := by omega
  have hK1 : 1 ≤ K := by
    have : 1 ≤ N ^ 3 := one_le_pow₀ hN1
    omega
  let x0 : ℝ := 1 / 4 - h
  have hxN_eq : x0 + (N : ℝ) * h = 3 / 4 + h := by
    simp only [x0, N, h]
    push_cast
    field_simp [hden_pos.ne']
    ring
  have hxL_eq : x0 + (L : ℝ) * h = 5 / 12 := by
    simp only [x0, L, h]
    push_cast
    field_simp [hden_pos.ne']
    ring
  have hx_seg : ∀ j : Fin (N + 1), x0 + (j.val : ℝ) * h ∈ Set.Icc (7 / 36 : ℝ) (29 / 36) := by
    intro j
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    have hjN : (j.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
    have hx0_ge : 7 / 36 ≤ x0 := by simp only [x0]; linarith
    refine ⟨?_, ?_⟩
    · linarith [mul_nonneg hj0 hh_pos.le]
    · linarith [mul_le_mul_of_nonneg_right hjN hh_pos.le]
  have hx_icc : ∀ j : Fin (N + 1), x0 + (j.val : ℝ) * h ∈ Set.Icc (0 : ℝ) 1 :=
    fun j => ⟨by linarith [(hx_seg j).1], by linarith [(hx_seg j).2]⟩
  have hx_ne_half : ∀ j : Fin (N + 1), x0 + (j.val : ℝ) * h ≠ 1 / 2 := by
    intro j heq
    have hmul : 4 * ((j.val : ℝ) - 1) = (12 * M + 6 : ℕ) := by
      simp only [x0, h] at heq
      have hstep1 : ((j.val : ℝ) - 1) / (6 * (2 * (M : ℝ) + 1)) = 1 / 4 := by
        have : 1 / 4 - 1 / (6 * (2 * (M : ℝ) + 1)) + (j.val : ℝ) * (1 / (6 * (2 * (M : ℝ) + 1))) =
            1 / 4 + ((j.val : ℝ) - 1) / (6 * (2 * (M : ℝ) + 1)) := by ring
        linarith
      have hstep2 : 4 * ((j.val : ℝ) - 1) = 6 * (2 * (M : ℝ) + 1) := by
        have := (div_eq_div_iff hden_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)).mp hstep1
        linarith
      push_cast
      linarith
    by_cases hjz : j.val = 0
    · rw [hjz] at hmul
      norm_num at hmul
      have hpos : (0 : ℝ) < ((12 * M + 6 : ℕ) : ℝ) := by positivity
      linarith
    · have hcast : ((4 * (j.val - 1) : ℕ) : ℝ) = ((12 * M + 6 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ j.val)]
        simpa using hmul
      have hnat : 4 * (j.val - 1) = 12 * M + 6 := Nat.cast_injective hcast
      omega
  have hstep_le : ∀ i : Fin (N + 1), 0 < i.val → i.val < N →
      restrictCover (C_counter θ₁) U (stepLaw θ₁ θ₂ hne N x0 h hx_icc i) ≤
        convexPotential (sqCoord θ₁) (stepLaw θ₁ θ₂ hne N x0 h hx_icc i) := by
    intro i hi0 hiN
    rcases hlebesgue ⟨x0 + (i.val : ℝ) * h, hx_seg i⟩ with ⟨u, huU, hball⟩
    have hsupp_sub : measureSupport (stepLaw θ₁ θ₂ hne N x0 h hx_icc i).1 ⊆ u := by
      intro p hp
      rcases measureSupport_finMix_subset _ _ _ _ hp with ⟨j, hstep_pos, rfl⟩
      apply hball
      rw [Metric.mem_ball]
      have hbd_not : ¬ (i.val = 0 ∨ i.val = N) := by omega
      have hstep_eq : walkStep N i j =
          (if j.val + 1 = i.val then (1 / 2 : ℝ) else 0) +
            (if j.val = i.val + 1 then (1 / 2 : ℝ) else 0) := by
        unfold walkStep
        simp only [hbd_not, ↓reduceIte]
      rw [hstep_eq] at hstep_pos
      have hdist_idx : j.val + 1 = i.val ∨ j.val = i.val + 1 := by
        by_contra hneither
        push Not at hneither
        simp [hneither.1, hneither.2] at hstep_pos
      have hdiff : |(x0 + (j.val : ℝ) * h) - (x0 + (i.val : ℝ) * h)| = h := by
        rcases hdist_idx with hlt | hgt
        · have hcast : (j.val : ℝ) + 1 = (i.val : ℝ) := by exact_mod_cast hlt
          have : (x0 + (j.val : ℝ) * h) - (x0 + (i.val : ℝ) * h) = -h := by
            rw [← hcast]; ring
          rw [this, abs_neg, abs_of_pos hh_pos]
        · have hcast : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hgt
          have : (x0 + (j.val : ℝ) * h) - (x0 + (i.val : ℝ) * h) = h := by
            rw [hcast]; ring
          rw [this, abs_of_pos hh_pos]
      exact (dist_edgePoint_le θ₁ θ₂ hne (hx_icc j) _).trans_lt (by rwa [hdiff])
    have hcov_step : restrictCover (C_counter θ₁) U (stepLaw θ₁ θ₂ hne N x0 h hx_icc i) =
        C_counter θ₁ (stepLaw θ₁ θ₂ hne N x0 h hx_icc i) := by
      have hex : stepLaw θ₁ θ₂ hne N x0 h hx_icc i ∈ PointMasses Θ ∨
          ∃ v ∈ U, measureSupport (stepLaw θ₁ θ₂ hne N x0 h hx_icc i).1 ⊆ v :=
        Or.inr ⟨u, huU, hsupp_sub⟩
      simp only [restrictCover, hex, ↓reduceIte]
    rw [hcov_step]
    by_cases hT : stepLaw θ₁ θ₂ hne N x0 h hx_icc i ∈ PointMasses Θ
    · simp only [C_counter, hT, ↓reduceIte]; exact zero_le
    · have hb_ne : (barycenter (stepLaw θ₁ θ₂ hne N x0 h hx_icc i)).1 θ₁ ≠ 1 / 2 := by
        rw [barycenter_stepLaw, gridPoint, edgePoint_apply_fst]
        exact hx_ne_half i
      simp only [C_counter, hT, hb_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact le_rfl
  have habs : (1 / 3 : ℝ) ≤ walkProb N L K ⟨N, Nat.lt_succ_self N⟩ := by
    have hgt := walkProb_last_gt hN1 hL1 hLN hK1
    have hexact : (L : ℝ) / (N : ℝ) - (N : ℝ) ^ 2 / (K : ℝ) = 1 / 3 := by
      simp only [L, N, K]
      push_cast
      have h6 : (0 : ℝ) < 6 * (M : ℝ) + 5 := by positivity
      field_simp [h6.ne']
      ring
    linarith
  have hmps : MPS (walkLaw θ₁ θ₂ hne N L hLN.le x0 h hx_icc K) (π_counter θ₁ θ₂ hne) := by
    have h13 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    have hpi_eq : π_counter θ₁ θ₂ hne =
        finMix (fun b : Bool => if b then 1 - (1 / 3 : ℝ) else 1 / 3)
          (fun b => by cases b <;> dsimp <;> norm_num) (by simp)
          (fun b => if b then edgePoint θ₁ θ₂ hne (1 / 4) (by norm_num)
                    else edgePoint θ₁ θ₂ hne (3 / 4) (by norm_num)) := by
      apply Subtype.ext; ext A _; simp only [π_counter, finMix_apply, h13]
    rw [hpi_eq]
    exact walkLaw_mps_two_point θ₁ θ₂ hne N L K hLN.le x0 h hh_pos.le hx_icc
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by rw [hxL_eq]; norm_num) habs
  have hpot_le : convexPotentialReal (sqCoord θ₁) (walkLaw θ₁ θ₂ hne N L hLN.le x0 h hx_icc K) ≤
      1 / 18 + ε := by
    rw [convexPotentialReal, sqCoord, barycenter_walkLaw, gridPoint, edgePoint_apply_fst, hxL_eq,
      walkLaw, integral_finMix]
    have hquad : ∀ j : Fin (N + 1),
        (x0 + (j.val : ℝ) * h) ^ 2 ≤
          (x0 + (3 / 4 + h)) * (x0 + (j.val : ℝ) * h) - x0 * (3 / 4 + h) := by
      intro j
      have hj0 : 0 ≤ (x0 + (j.val : ℝ) * h) - x0 := by
        have : 0 ≤ (j.val : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
        linarith
      have hjN : 0 ≤ (3 / 4 + h) - (x0 + (j.val : ℝ) * h) := by
        rw [← hxN_eq]
        have : (j.val : ℝ) * h ≤ (N : ℝ) * h :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh_pos.le
        linarith
      have hprod : 0 ≤ ((x0 + (j.val : ℝ) * h) - x0) * ((3 / 4 + h) - (x0 + (j.val : ℝ) * h)) :=
        mul_nonneg hj0 hjN
      have hexp : ((x0 + (j.val : ℝ) * h) - x0) * ((3 / 4 + h) - (x0 + (j.val : ℝ) * h)) =
          (x0 + (3 / 4 + h)) * (x0 + (j.val : ℝ) * h) - x0 * (3 / 4 + h) -
            (x0 + (j.val : ℝ) * h) ^ 2 := by ring
      linarith
    have hint_le : ∑ j : Fin (N + 1),
          walkProb N L K j * sqCoord θ₁ (gridPoint θ₁ θ₂ hne N x0 h hx_icc j) ≤
        (x0 + (3 / 4 + h)) * (5 / 12) - x0 * (3 / 4 + h) := by
      calc ∑ j : Fin (N + 1), walkProb N L K j * sqCoord θ₁ (gridPoint θ₁ θ₂ hne N x0 h hx_icc j)
          = ∑ j : Fin (N + 1), walkProb N L K j * (x0 + (j.val : ℝ) * h) ^ 2 := by
            simp only [sqCoord, gridPoint, edgePoint_apply_fst]
        _ ≤ ∑ j : Fin (N + 1), walkProb N L K j *
              ((x0 + (3 / 4 + h)) * (x0 + (j.val : ℝ) * h) - x0 * (3 / 4 + h)) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hquad j) (walkProb_nonneg N L K j)
        _ = (x0 + (3 / 4 + h)) *
              (∑ j : Fin (N + 1), walkProb N L K j * (x0 + (j.val : ℝ) * h)) -
              x0 * (3 / 4 + h) * (∑ j : Fin (N + 1), walkProb N L K j) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            rw [Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
        _ = (x0 + (3 / 4 + h)) * (5 / 12) - x0 * (3 / 4 + h) := by
            have hsumx : ∑ j : Fin (N + 1), walkProb N L K j * (x0 + (j.val : ℝ) * h) = 5 / 12 := by
              have h1 := walkProb_sum_eq_one hLN.le K
              have h2 := walkProb_mean hLN.le K
              calc ∑ j : Fin (N + 1), walkProb N L K j * (x0 + (j.val : ℝ) * h)
                  = (∑ j : Fin (N + 1), walkProb N L K j) * x0 +
                      (∑ j : Fin (N + 1), walkProb N L K j * (j.val : ℝ)) * h := by
                    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
                _ = x0 + (L : ℝ) * h := by rw [h1, h2]; ring
                _ = 5 / 12 := hxL_eq
            rw [hsumx, walkProb_sum_eq_one hLN.le K, mul_one]
    have halg : (x0 + (3 / 4 + h)) * (5 / 12) - x0 * (3 / 4 + h) - (5 / 12) ^ 2 =
        1 / 18 + h / 2 + h ^ 2 := by
      simp only [x0]; ring
    have hh2 : h ^ 2 ≤ h / 2 := by
      have h1 : h * h ≤ h * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
      rw [sq]
      linarith
    linarith
  calc Phi (restrictCover (C_counter θ₁) U) (π_counter θ₁ θ₂ hne)
      ≤ (Psi^[K + 1] (restrictCover (C_counter θ₁) U)) (π_counter θ₁ θ₂ hne) :=
        phi_le_psi_iter _ (K + 1) _
    _ = Psi (Psi^[K] (restrictCover (C_counter θ₁) U)) (π_counter θ₁ θ₂ hne) := by
        rw [Function.iterate_succ_apply']
    _ ≤ (Psi^[K] (restrictCover (C_counter θ₁) U)) (walkLaw θ₁ θ₂ hne N L hLN.le x0 h hx_icc K) :=
        psi_mps_le _ hmps
    _ ≤ convexPotential (sqCoord θ₁) (walkLaw θ₁ θ₂ hne N L hLN.le x0 h hx_icc K) :=
        psi_iter_walkLaw_le θ₁ θ₂ hne N L hLN.le x0 h hx_icc
          (continuous_sqCoord θ₁) (isConvexOnSimplex_sqCoord θ₁) hstep_le K
    _ ≤ ENNReal.ofReal (1 / 18 + ε) := ENNReal.ofReal_le_ofReal hpot_le

/-- Step 4 of Theorem 2: `I(C)(π) ≤ 1 / 18`. -/
lemma I_C_counter_le (θ₁ θ₂ : Θ) (hne : θ₁ ≠ θ₂) :
    I (C_counter θ₁) (π_counter θ₁ θ₂ hne) ≤ ENNReal.ofReal (1 / 18) := by
  refine I_le_of_forall (C_counter θ₁) (π_counter θ₁ θ₂ hne) _ fun U hU => ?_
  let segMap : Set.Icc (7 / 36 : ℝ) (29 / 36) → Simplex Θ :=
    fun t => edgePoint θ₁ θ₂ hne t.1 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hseg_cont : Continuous segMap := by
    refine Continuous.subtype_mk (continuous_pi fun θ => ?_) _
    change Continuous (fun t : Set.Icc (7 / 36 : ℝ) (29 / 36) =>
      if θ = θ₁ then t.1 else if θ = θ₂ then 1 - t.1 else 0)
    split_ifs
    · exact continuous_subtype_val
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_const
  let S : Set (Simplex Θ) := Set.range segMap
  have hS_compact : IsCompact S := isCompact_range hseg_cont
  have hS_sub_B : S ⊆ feasiblePriors (C_counter θ₁) := by
    rintro _ ⟨t, rfl⟩
    rw [feasiblePriors_C_counter]
    intro θ heq
    have h1 : (segMap t).1 θ₁ = (vertex θ).1 θ₁ := congrArg (fun p : Simplex Θ => p.1 θ₁) heq
    simp only [segMap, edgePoint_apply_fst, vertex_apply] at h1
    split_ifs at h1
    · linarith [t.2.2]
    · linarith [t.2.1]
  have hS_cov : S ⊆ ⋃₀ U := hS_sub_B.trans hU.2
  obtain ⟨δ, hδ_pos, hlebesgue⟩ := lebesgue_number_lemma_of_metric_sUnion hS_compact hU.1 hS_cov
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε_real : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  calc Phi (restrictCover (C_counter θ₁) U) (π_counter θ₁ θ₂ hne)
      ≤ ENNReal.ofReal (1 / 18 + (ε : ℝ)) :=
        phi_restrictCover_C_counter_le_eps θ₁ θ₂ hne U hδ_pos
          (fun t => hlebesgue (segMap t) ⟨t, rfl⟩) hε_real
    _ = ENNReal.ofReal (1 / 18) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (by norm_num) hε_real.le, ENNReal.ofReal_coe_nnreal]

lemma ofReal_one_div_eighteen : ENNReal.ofReal (1 / 18 : ℝ) = (1 / 18 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 18), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]

/-- **Theorem 2 (Primary disproof for every finite state space `|Θ| ≥ 2`).**
For any distinct states `θ₁ ≠ θ₂` in a finite type `Θ`, `I(C)(π) = 1 / 18` while
`I(I(C))(π) = ⊤`. -/
theorem theorem2_any_finite (Θ : Type*) [Fintype Θ] {θ₁ θ₂ : Θ} (hne : θ₁ ≠ θ₂) :
    I (C_counter θ₁) (π_counter θ₁ θ₂ hne) = (1 / 18 : ℝ≥0∞) ∧
      I (I (C_counter θ₁)) (π_counter θ₁ θ₂ hne) = ⊤ := by
  refine ⟨?_, I_I_C_counter_eq_top θ₁ θ₂ hne⟩
  rw [← ofReal_one_div_eighteen]
  exact le_antisymm (I_C_counter_le θ₁ θ₂ hne) (step2_C_counter θ₁ θ₂ hne).2

/-- Explicit specialization of Theorem 2 on `Θ = Fin 2`. -/
theorem theorem2_fin2 :
    I (C_counter (0 : Fin 2)) (π_counter (0 : Fin 2) 1 (by decide)) = (1 / 18 : ℝ≥0∞) ∧
      I (I (C_counter (0 : Fin 2))) (π_counter (0 : Fin 2) 1 (by decide)) = ⊤ :=
  theorem2_any_finite (Fin 2) (by decide)

/-- Universal existential disproof: for every finite state set `Θ` with `|Θ| ≥ 2`,
there exist a direct cost `C : Cost Θ` and a two-point law `π : Law Θ` with `I(I(C))(π) ≠ I(C)(π)`. -/
theorem fe281_disproof_forall (Θ : Type*) [Fintype Θ] (hΘ : 2 ≤ Fintype.card Θ) :
    ∃ (C : Cost Θ) (π : Law Θ), I (I C) π ≠ I C π := by
  have h1 : 1 < Fintype.card Θ := by omega
  rcases Fintype.one_lt_card_iff.mp h1 with ⟨θ₁, θ₂, hne⟩
  obtain ⟨hIC, hIIC⟩ := theorem2_any_finite Θ hne
  refine ⟨C_counter θ₁, π_counter θ₁ θ₂ hne, ?_⟩
  rw [hIC, hIIC]
  rw [← ofReal_one_div_eighteen]
  exact ENNReal.ofReal_lt_top.ne'

/-- **Headline disproof of FE-281**: It is FALSE that `I(I(C))(π) = I(C)(π)` holds for every
finite state set `Θ` with `|Θ| ≥ 2`, every direct cost `C` vanishing on `T`, and every `π ∈ R`. -/
theorem fe281_disproof :
    ¬ (∀ (Θ : Type) [Fintype Θ] (_ : 2 ≤ Fintype.card Θ) (C : Cost Θ) (π : Law Θ),
        I (I C) π = I C π) := by
  intro hall
  obtain ⟨hIC, hIIC⟩ := theorem2_fin2
  have heq := hall (Fin 2) (by decide) (C_counter (0 : Fin 2)) (π_counter (0 : Fin 2) 1 (by decide))
  rw [hIC, hIIC] at heq
  rw [← ofReal_one_div_eighteen] at heq
  exact ENNReal.ofReal_lt_top.ne' heq

end Counterexample

end
end FE281

#print axioms FE281.fe281_disproof
#print axioms FE281.fe281_disproof_forall
#print axioms FE281.theorem2_fin2
