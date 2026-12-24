import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
FE-265: Equal tail exponents and the efficiency of social learning

Constructive Lean 4 proof of Theorem 1 at tail exponent `α = 1`, settling the equal-exponent
question for misspecified sequential social learning:
- Model law `G_unif = Uniform(0, 1)` (density `1`).
- Inefficient true law `F_in` with density `1/2 + 3 q (1 - q)`, yielding `expectedWrongActions = ∞`.
- Efficient true law `F_eff` with density `3 (q^5 + (1 - q)^5)`, yielding `expectedWrongActions ≤ 42`.
All three laws are symmetric, atomless probability laws on `(0, 1)` with tail exponent `α = 1`,
and `F_in ≠ G_unif`, `F_eff ≠ G_unif`.
-/

namespace FE265

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Classical

/-! ## Section 1: Core model definitions -/

/-- A symmetric atomless probability law on `(0, 1)`.
On `ℝ`, `NullSingletonClass μ` (`∀ x, μ {x} = 0`) characterizes atomless Borel probability laws. -/
def IsSymmetricAtomlessLaw (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  NullSingletonClass μ ∧
  μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0 ∧
  μ.map (fun q : ℝ => 1 - q) = μ

/-- Tail exponent `α > 0`: `μ((0, x])` lies between strictly positive finite multiples
of `x ^ α` for all sufficiently small positive `x`. -/
def HasTailExponent (μ : Measure ℝ) (α : ℝ) : Prop :=
  0 < α ∧
  ∃ c₁ c₂ δ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < δ ∧
    ∀ x ∈ Set.Ioc (0 : ℝ) δ,
      ENNReal.ofReal (c₁ * x ^ α) ≤ μ (Set.Ioc 0 x) ∧
      μ (Set.Ioc 0 x) ≤ ENNReal.ofReal (c₂ * x ^ α)

/-- Conditional law of private posterior `q` given `θ = 1`: `2q dF(q)`. -/
noncomputable def condSignalLaw₁ (F : Measure ℝ) : Measure ℝ :=
  F.withDensity (fun q => ENNReal.ofReal (2 * q))

/-- Conditional law of private posterior `q` given `θ = 0`: `2(1 - q) dF(q)`. -/
noncomputable def condSignalLaw₀ (F : Measure ℝ) : Measure ℝ :=
  F.withDensity (fun q => ENNReal.ofReal (2 * (1 - q)))

/-- Likelihood of action `a` given state `θ` under model law `G` at threshold `x`.
Action `true` (1) corresponds to `q ≥ x` and action `false` (0) corresponds to `q < x`. -/
noncomputable def actionLikelihood (G : Measure ℝ) (a θ : Bool) (x : ℝ) : ℝ :=
  ((if θ then condSignalLaw₁ G else condSignalLaw₀ G) (if a then Set.Ici x else Set.Iio x)).toReal

/-- Threshold action rule: choose action `1` (`true`) iff `qVal ≥ x`. -/
noncomputable def decideAction (x qVal : ℝ) : Bool :=
  if x ≤ qVal then true else false

/-- One-step public odds update under model law `G` given current public odds `R`
and private signal `qVal`. -/
noncomputable def oddsStep (G : Measure ℝ) (R qVal : ℝ) : ℝ :=
  R * (actionLikelihood G (decideAction (1 - R / (1 + R)) qVal) true (1 - R / (1 + R)) /
       actionLikelihood G (decideAction (1 - R / (1 + R)) qVal) false (1 - R / (1 + R)))

/-- Public odds sequence `R_n`, starting from `R_0 = 1` (prior belief `p_0 = 1/2`). -/
noncomputable def oddsSeq (G : Measure ℝ) (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => oddsStep G (oddsSeq G q n) (q n)

/-- Public belief `p_n = R_n / (1 + R_n)` observed by agent `n` (`p_0 = 1/2`). -/
noncomputable def publicBelief (G : Measure ℝ) (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  oddsSeq G q n / (1 + oddsSeq G q n)

/-- Action chosen by agent `n`: `true` (1) iff `q_n ≥ 1 - p_n`. -/
noncomputable def actionSeq (G : Measure ℝ) (q : ℕ → ℝ) (n : ℕ) : Bool :=
  decideAction (1 - publicBelief G q n) (q n)

/-- Law of i.i.d. signal sequence `(q_n)_{n ∈ ℕ}` conditional on `θ = 1`. -/
noncomputable def signalLaw₁ (F : Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => condSignalLaw₁ F)

/-- Law of i.i.d. signal sequence `(q_n)_{n ∈ ℕ}` conditional on `θ = 0`. -/
noncomputable def signalLaw₀ (F : Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => condSignalLaw₀ F)

/-- Joint law of `(θ, (q_n)_{n ∈ ℕ})` with prior `P(θ = 1) = P(θ = 0) = 1/2`. -/
noncomputable def jointLaw (F : Measure ℝ) : Measure (Bool × (ℕ → ℝ)) :=
  (1 / 2 : ℝ≥0∞) • (signalLaw₁ F).map (fun q => (true, q)) +
  (1 / 2 : ℝ≥0∞) • (signalLaw₀ F).map (fun q => (false, q))

/-- Expected total number of incorrect actions `E[∑_{n=0}^∞ 1{a_n ≠ θ}]` in `ℝ≥0∞`. -/
noncomputable def expectedWrongActions (F G : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (∑' n : ℕ, if actionSeq G ω.2 n ≠ ω.1 then (1 : ℝ≥0∞) else 0) ∂(jointLaw F)

/-- Learning is efficient iff the expected total number of incorrect actions is finite. -/
def IsEfficient (F G : Measure ℝ) : Prop :=
  expectedWrongActions F G < ⊤

/-! ## Section 2: General properties of symmetric atomless laws -/

lemma measurable_ennreal_tsum_nat {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => ∑' n : ℕ, f n x) := by
  have heq : (fun x => ∑' n : ℕ, f n x) = fun x => ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n x := by
    ext x; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => hf n

lemma measurable_one_sub : Measurable (fun q : ℝ => 1 - q) :=
  measurable_const.sub measurable_id

lemma condSignalLaw₀_map_one_sub {F : Measure ℝ} (hF : IsSymmetricAtomlessLaw F) :
    (condSignalLaw₀ F).map (fun q : ℝ => 1 - q) = condSignalLaw₁ F := by
  ext s hs
  rw [Measure.map_apply measurable_one_sub hs, condSignalLaw₀, condSignalLaw₁,
    withDensity_apply _ (measurable_one_sub hs), withDensity_apply _ hs]
  have hmap : ∫⁻ q in s, ENNReal.ofReal (2 * q) ∂(F.map (fun q : ℝ => 1 - q)) =
      ∫⁻ q in (fun q : ℝ => 1 - q) ⁻¹' s, ENNReal.ofReal (2 * (1 - q)) ∂F :=
    setLIntegral_map hs (by fun_prop) measurable_one_sub
  rw [hF.2.2.2] at hmap
  exact hmap.symm

lemma condSignalLaw₁_map_one_sub {F : Measure ℝ} (hF : IsSymmetricAtomlessLaw F) :
    (condSignalLaw₁ F).map (fun q : ℝ => 1 - q) = condSignalLaw₀ F := by
  rw [← condSignalLaw₀_map_one_sub hF, Measure.map_map measurable_one_sub measurable_one_sub]
  have hcomp : (fun q : ℝ => 1 - q) ∘ (fun q : ℝ => 1 - q) = id := by
    ext q; simp
  rw [hcomp, Measure.map_id]

lemma isProbabilityMeasure_condSignalLaw₁ {F : Measure ℝ} (hF : IsSymmetricAtomlessLaw F) :
    IsProbabilityMeasure (condSignalLaw₁ F) := by
  have : IsProbabilityMeasure F := hF.1
  have hae : ∀ᵐ q ∂F, q ∈ Set.Ioo (0 : ℝ) 1 := ae_iff.mpr hF.2.2.1
  have hsum : condSignalLaw₁ F Set.univ + condSignalLaw₀ F Set.univ = 2 := by
    rw [condSignalLaw₁, condSignalLaw₀, withDensity_apply _ .univ, withDensity_apply _ .univ,
      Measure.restrict_univ, ← lintegral_add_left (by fun_prop)]
    have hcongr : (fun q => ENNReal.ofReal (2 * q) + ENNReal.ofReal (2 * (1 - q))) =ᵐ[F]
        (fun _ => (2 : ℝ≥0∞)) := by
      filter_upwards [hae] with q hq
      rw [← ENNReal.ofReal_add (by linarith [hq.1]) (by linarith [hq.2])]
      have : 2 * q + 2 * (1 - q) = 2 := by ring
      rw [this, ENNReal.ofReal_ofNat]
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
  have heq : condSignalLaw₀ F Set.univ = condSignalLaw₁ F Set.univ := by
    rw [← condSignalLaw₀_map_one_sub hF, Measure.map_apply measurable_one_sub .univ,
      Set.preimage_univ]
  rw [heq, ← two_mul] at hsum
  constructor
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2netop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact (ENNReal.mul_right_inj h2ne0 h2netop).mp (by simpa using hsum)

lemma isProbabilityMeasure_condSignalLaw₀ {F : Measure ℝ} (hF : IsSymmetricAtomlessLaw F) :
    IsProbabilityMeasure (condSignalLaw₀ F) := by
  have := isProbabilityMeasure_condSignalLaw₁ hF
  constructor
  rw [← condSignalLaw₁_map_one_sub hF, Measure.map_apply measurable_one_sub .univ,
    Set.preimage_univ, measure_univ]

lemma isProbabilityMeasure_signalLaw₁ {F : Measure ℝ} (hF : IsSymmetricAtomlessLaw F) :
    IsProbabilityMeasure (signalLaw₁ F) := by
  have := isProbabilityMeasure_condSignalLaw₁ hF
  unfold signalLaw₁
  infer_instance

lemma nullSingletonClass_condSignalLaw₁ {F : Measure ℝ} (hF : IsSymmetricAtomlessLaw F) :
    NullSingletonClass (condSignalLaw₁ F) := by
  have : NullSingletonClass F := hF.2.1
  constructor
  intro x
  rw [condSignalLaw₁, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero {x} _ (measure_singleton x)

lemma nullSingletonClass_condSignalLaw₀ {F : Measure ℝ} (hF : IsSymmetricAtomlessLaw F) :
    NullSingletonClass (condSignalLaw₀ F) := by
  have : NullSingletonClass F := hF.2.1
  constructor
  intro x
  rw [condSignalLaw₀, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero {x} _ (measure_singleton x)

lemma condSignalLaw₁_Iio_one_sub {F : Measure ℝ} (hF : IsSymmetricAtomlessLaw F) (x : ℝ) :
    condSignalLaw₁ F (Set.Iio (1 - x)) = 1 - condSignalLaw₀ F (Set.Iio x) := by
  have := isProbabilityMeasure_condSignalLaw₀ hF
  have := nullSingletonClass_condSignalLaw₀ hF
  rw [← condSignalLaw₀_map_one_sub hF, Measure.map_apply measurable_one_sub measurableSet_Iio]
  have hpre : (fun q : ℝ => 1 - q) ⁻¹' Set.Iio (1 - x) = Set.Ioi x := by
    ext q; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  rw [hpre, measure_congr (Ioi_ae_eq_Ici (μ := condSignalLaw₀ F) (a := x)),
    show Set.Ici x = (Set.Iio x)ᶜ from Set.compl_Iio.symm,
    measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ]

lemma actionLikelihood_one_sub {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G)
    (a θ : Bool) (x : ℝ) :
    actionLikelihood G (!a) θ (1 - x) = actionLikelihood G a (!θ) x := by
  have := nullSingletonClass_condSignalLaw₁ hG
  have := nullSingletonClass_condSignalLaw₀ hG
  have hpre_Ici : (fun q : ℝ => 1 - q) ⁻¹' Set.Ici (1 - x) = Set.Iic x := by
    ext q; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
  have hpre_Iio : (fun q : ℝ => 1 - q) ⁻¹' Set.Iio (1 - x) = Set.Ioi x := by
    ext q; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  cases a <;> cases θ <;> simp only [actionLikelihood, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true]
  · rw [← condSignalLaw₁_map_one_sub hG, Measure.map_apply measurable_one_sub measurableSet_Ici,
      hpre_Ici, measure_congr (Iio_ae_eq_Iic (μ := condSignalLaw₁ G) (a := x)).symm]
  · rw [← condSignalLaw₀_map_one_sub hG, Measure.map_apply measurable_one_sub measurableSet_Ici,
      hpre_Ici, measure_congr (Iio_ae_eq_Iic (μ := condSignalLaw₀ G) (a := x)).symm]
  · rw [← condSignalLaw₁_map_one_sub hG, Measure.map_apply measurable_one_sub measurableSet_Iio,
      hpre_Iio, measure_congr (Ioi_ae_eq_Ici (μ := condSignalLaw₁ G) (a := x))]
  · rw [← condSignalLaw₀_map_one_sub hG, Measure.map_apply measurable_one_sub measurableSet_Iio,
      hpre_Iio, measure_congr (Ioi_ae_eq_Ici (μ := condSignalLaw₀ G) (a := x))]

lemma measurable_actionLikelihood {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G) (a θ : Bool) :
    Measurable (actionLikelihood G a θ) := by
  have := isProbabilityMeasure_condSignalLaw₁ hG
  have := isProbabilityMeasure_condSignalLaw₀ hG
  unfold actionLikelihood
  cases a <;> cases θ <;> simp only [↓reduceIte, Bool.false_eq_true]
  · exact Monotone.measurable fun x y hxy =>
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iio_subset_Iio hxy))
  · exact Monotone.measurable fun x y hxy =>
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iio_subset_Iio hxy))
  · exact Antitone.measurable fun x y hxy =>
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ici_subset_Ici.mpr hxy))
  · exact Antitone.measurable fun x y hxy =>
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ici_subset_Ici.mpr hxy))

/-! ## Section 3: Coordinate dependence, measurability, and independence on `infinitePi` -/

/-- Pad a tuple on `Finset.range n` with zeros to a sequence `ℕ → ℝ`. -/
def padRange (n : ℕ) (u : ∀ _ : Finset.range n, ℝ) : ℕ → ℝ :=
  fun i => if h : i ∈ Finset.range n then u ⟨i, h⟩ else 0

lemma measurable_padRange (n : ℕ) : Measurable (padRange n) := by
  rw [measurable_pi_iff]
  intro i
  unfold padRange
  by_cases h : i ∈ Finset.range n
  · simp only [dite_eq_left h]
    exact measurable_pi_apply (⟨i, h⟩ : Finset.range n)
  · simp only [dite_eq_right h]
    exact measurable_const

lemma padRange_restrict_eq (n : ℕ) (q : ℕ → ℝ) {i : ℕ} (hi : i < n) :
    padRange n ((Finset.range n).restrict q) i = q i := by
  have hmem : i ∈ Finset.range n := Finset.mem_range.mpr hi
  simp [padRange, hmem, Finset.restrict]

/-- Predicate asserting that an event in `ℕ → ℝ` depends only on coordinates `< n`. -/
def dependsOnBefore (n : ℕ) (A : Set (ℕ → ℝ)) : Prop :=
  ∀ q₁ q₂, (∀ i < n, q₁ i = q₂ i) → (q₁ ∈ A ↔ q₂ ∈ A)

lemma dependsOnBefore_eq_preimage {n : ℕ} {A : Set (ℕ → ℝ)} (hdep : dependsOnBefore n A) :
    A = (Finset.range n).restrict ⁻¹' (padRange n ⁻¹' A) := by
  ext q
  simp only [Set.mem_preimage]
  exact hdep q (padRange n ((Finset.range n).restrict q))
    (fun i hi => (padRange_restrict_eq n q hi).symm)

lemma infinitePi_inter_dependsOnBefore_pi
    {μ : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {n : ℕ} {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) (hdep : dependsOnBefore n A)
    {u : Finset ℕ} (hu : ∀ i ∈ u, n ≤ i)
    {T : ℕ → Set ℝ} (hT : ∀ i ∈ u, MeasurableSet (T i)) :
    Measure.infinitePi μ (A ∩ Set.pi (u : Set ℕ) T) =
      Measure.infinitePi μ A * ∏ i ∈ u, μ i (T i) := by
  have hdisj : Disjoint (Finset.range n) u := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : i < n := Finset.mem_range.mp hi1
    have h2 : n ≤ i := hu i hi2
    omega
  have hcoord : iIndepFun (fun (i : ℕ) (q : ℕ → ℝ) => q i) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hind : IndepFun (Finset.range n).restrict u.restrict (Measure.infinitePi μ) :=
    hcoord.indepFun_finset (Finset.range n) u hdisj (fun i => measurable_pi_apply i)
  have hAeq : A = (Finset.range n).restrict ⁻¹' (padRange n ⁻¹' A) :=
    dependsOnBefore_eq_preimage hdep
  have hBeq : Set.pi (u : Set ℕ) T = u.restrict ⁻¹' (Set.univ.pi fun i : u => T i) := by
    ext q; simp [Finset.restrict]
  have hA' : MeasurableSet (padRange n ⁻¹' A) := measurable_padRange n hA
  have hB' : MeasurableSet (Set.univ.pi fun i : u => T i) :=
    MeasurableSet.univ_pi fun i => hT i.1 i.2
  rw [hAeq, hBeq, hind.measure_inter_preimage_eq_mul _ _ hA' hB', ← hAeq, ← hBeq,
    Measure.infinitePi_pi μ hT]

lemma infinitePi_measure_eq_of_dependsOnBefore
    {μ : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {n : ℕ} [NullSingletonClass (μ n)]
    {f : (ℕ → ℝ) → ℝ} (hf : Measurable f)
    (hdep : ∀ q₁ q₂, (∀ i < n, q₁ i = q₂ i) → f q₁ = f q₂) :
    Measure.infinitePi μ {q | q n = f q} = 0 := by
  have hdisj : Disjoint (Finset.range n) {n} := by simp
  have hcoord : iIndepFun (fun (i : ℕ) (q : ℕ → ℝ) => q i) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hind0 : IndepFun (Finset.range n).restrict ({n} : Finset ℕ).restrict (Measure.infinitePi μ) :=
    hcoord.indepFun_finset (Finset.range n) {n} hdisj (fun i => measurable_pi_apply i)
  have hf_eq : f = (f ∘ padRange n) ∘ (Finset.range n).restrict := by
    ext q
    exact hdep q (padRange n ((Finset.range n).restrict q))
      (fun i hi => (padRange_restrict_eq n q hi).symm)
  have hq_eq : (fun q : ℕ → ℝ => q n) = (fun v : ∀ _ : ({n} : Finset ℕ), ℝ => v ⟨n, by simp⟩) ∘
      ({n} : Finset ℕ).restrict := rfl
  have hind : IndepFun f (fun q : ℕ → ℝ => q n) (Measure.infinitePi μ) := by
    rw [hf_eq, hq_eq]
    exact hind0.comp (hf.comp (measurable_padRange n))
      (measurable_pi_apply (⟨n, by simp⟩ : ({n} : Finset ℕ)))
  have hmap := hind.map_prod_eq_prod_map_map hf.aemeasurable (measurable_pi_apply n).aemeasurable
  rw [Measure.infinitePi_map_eval] at hmap
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.2 = p.1} :=
    measurableSet_eq_fun measurable_snd measurable_fst
  have hpre : (fun q : ℕ → ℝ => (f q, q n)) ⁻¹' {p : ℝ × ℝ | p.2 = p.1} = {q | q n = f q} := rfl
  rw [← hpre, ← Measure.map_apply (hf.prodMk (measurable_pi_apply n)) hdiag, hmap,
    Measure.prod_apply hdiag]
  have hsec : ∀ x : ℝ, μ n (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = p.1}) = 0 := fun x => by
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = p.1} = {x} := by ext y; simp
    rw [this, measure_singleton]
  simp only [hsec, lintegral_zero]

lemma measurable_decideAction {f g : (ℕ → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun q => decideAction (f q) (g q)) := by
  unfold decideAction
  exact Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const

lemma measurable_oddsStep {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G) :
    Measurable (fun p : ℝ × ℝ => oddsStep G p.1 p.2) := by
  have hx : Measurable (fun p : ℝ × ℝ => 1 - p.1 / (1 + p.1)) :=
    measurable_const.sub (measurable_fst.div (measurable_const.add measurable_fst))
  have ha : MeasurableSet {p : ℝ × ℝ | 1 - p.1 / (1 + p.1) ≤ p.2} :=
    measurableSet_le hx measurable_snd
  have hlik : ∀ a θ : Bool,
      Measurable (fun p : ℝ × ℝ => actionLikelihood G a θ (1 - p.1 / (1 + p.1))) :=
    fun a θ => (measurable_actionLikelihood hG a θ).comp hx
  have heq : (fun p : ℝ × ℝ => oddsStep G p.1 p.2) = fun p =>
      if 1 - p.1 / (1 + p.1) ≤ p.2 then
        p.1 * (actionLikelihood G true true (1 - p.1 / (1 + p.1)) /
          actionLikelihood G true false (1 - p.1 / (1 + p.1)))
      else
        p.1 * (actionLikelihood G false true (1 - p.1 / (1 + p.1)) /
          actionLikelihood G false false (1 - p.1 / (1 + p.1))) := by
    ext p
    unfold oddsStep decideAction
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite ha
    (measurable_fst.mul ((hlik true true).div (hlik true false)))
    (measurable_fst.mul ((hlik false true).div (hlik false false)))

lemma measurable_oddsSeq {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G) (n : ℕ) :
    Measurable (fun q => oddsSeq G q n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have heq : (fun q : ℕ → ℝ => oddsSeq G q (n + 1)) =
          (fun p : ℝ × ℝ => oddsStep G p.1 p.2) ∘ (fun q => (oddsSeq G q n, q n)) := rfl
      rw [heq]
      exact (measurable_oddsStep hG).comp (ih.prodMk (measurable_pi_apply n))

lemma measurable_publicBelief {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G) (n : ℕ) :
    Measurable (fun q => publicBelief G q n) :=
  (measurable_oddsSeq hG n).div (measurable_const.add (measurable_oddsSeq hG n))

lemma measurable_actionSeq {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G) (n : ℕ) :
    Measurable (fun q => actionSeq G q n) :=
  measurable_decideAction (measurable_const.sub (measurable_publicBelief hG n))
    (measurable_pi_apply n)

lemma oddsSeq_congr (G : Measure ℝ) (n : ℕ) {q₁ q₂ : ℕ → ℝ} (h : ∀ i < n, q₁ i = q₂ i) :
    oddsSeq G q₁ n = oddsSeq G q₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [oddsSeq]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

lemma publicBelief_congr (G : Measure ℝ) (n : ℕ) {q₁ q₂ : ℕ → ℝ} (h : ∀ i < n, q₁ i = q₂ i) :
    publicBelief G q₁ n = publicBelief G q₂ n := by
  simp only [publicBelief, oddsSeq_congr G n h]

lemma actionSeq_congr (G : Measure ℝ) (n : ℕ) {q₁ q₂ : ℕ → ℝ} (h : ∀ i < n + 1, q₁ i = q₂ i) :
    actionSeq G q₁ n = actionSeq G q₂ n := by
  simp only [actionSeq, publicBelief_congr G n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
    h n (Nat.lt_succ_self n)]

/-! ## Section 4: Lemma 1 (State-symmetry reduction) -/

lemma threshold_eq_inv_one_add {R : ℝ} (hR : 0 < R) :
    1 - R / (1 + R) = 1 / (1 + R) := by
  have : 1 + R ≠ 0 := by linarith
  field_simp; ring

lemma oddsSeq_pos {G : Measure ℝ}
    (hG_pos : ∀ a θ x, x ∈ Set.Ioo (0 : ℝ) 1 → 0 < actionLikelihood G a θ x)
    (q : ℕ → ℝ) (n : ℕ) :
    0 < oddsSeq G q n := by
  induction n with
  | zero => simp [oddsSeq]
  | succ n ih =>
      rw [oddsSeq, oddsStep]
      have hx : 1 - oddsSeq G q n / (1 + oddsSeq G q n) ∈ Set.Ioo (0 : ℝ) 1 := by
        have h1 : 0 < 1 + oddsSeq G q n := by linarith
        rw [threshold_eq_inv_one_add ih]
        exact ⟨by positivity, (div_lt_one h1).mpr (by linarith)⟩
      exact mul_pos ih (div_pos (hG_pos _ true _ hx) (hG_pos _ false _ hx))

lemma reflection_coupling {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G)
    (hG_pos : ∀ a θ x, x ∈ Set.Ioo (0 : ℝ) 1 → 0 < actionLikelihood G a θ x)
    {q : ℕ → ℝ} (hnt : ∀ n, q n ≠ 1 - publicBelief G q n) :
    ∀ n, oddsSeq G (fun k => 1 - q k) n = (oddsSeq G q n)⁻¹ ∧
         actionSeq G (fun k => 1 - q k) n = !(actionSeq G q n) := by
  have hOdds : ∀ m, oddsSeq G (fun k => 1 - q k) m = (oddsSeq G q m)⁻¹ := by
    intro m
    induction m with
    | zero => simp [oddsSeq]
    | succ m ih =>
        have hRpos : 0 < oddsSeq G q m := oddsSeq_pos hG_pos q m
        have hne : q m ≠ 1 - oddsSeq G q m / (1 + oddsSeq G q m) := hnt m
        rw [oddsSeq, oddsStep, oddsSeq, oddsStep, ih]
        generalize oddsSeq G q m = R at hRpos hne ⊢
        have hRne : R ≠ 0 := hRpos.ne'
        have h1R : 0 < 1 + R := by linarith
        set x := 1 - R / (1 + R)
        have hx_eq : x = 1 / (1 + R) := threshold_eq_inv_one_add hRpos
        have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := by
          rw [hx_eq]
          exact ⟨by positivity, (div_lt_one h1R).mpr (by linarith)⟩
        have hx'_eq : 1 - R⁻¹ / (1 + R⁻¹) = 1 - x := by
          have h1 : 1 + R⁻¹ ≠ 0 := by positivity
          rw [hx_eq]
          field_simp
          ring
        have hact : decideAction (1 - x) (1 - q m) = !(decideAction x (q m)) := by
          unfold decideAction
          split_ifs with h1 h2 h2
          · exfalso; exact hne (by linarith)
          · rfl
          · rfl
          · exfalso; linarith
        rw [hx'_eq, hact, actionLikelihood_one_sub hG _ true x,
          actionLikelihood_one_sub hG _ false x]
        simp only [Bool.not_true, Bool.not_false]
        have hL1 : 0 < actionLikelihood G (decideAction x (q m)) true x := hG_pos _ true x hx_mem
        have hL0 : 0 < actionLikelihood G (decideAction x (q m)) false x := hG_pos _ false x hx_mem
        field_simp
  intro n
  refine ⟨hOdds n, ?_⟩
  have hRpos : 0 < oddsSeq G q n := oddsSeq_pos hG_pos q n
  have h1R : 0 < 1 + oddsSeq G q n := by linarith
  have hx'_eq : 1 - publicBelief G (fun k => 1 - q k) n = 1 - (1 - publicBelief G q n) := by
    simp only [publicBelief, hOdds n]
    have hRne : oddsSeq G q n ≠ 0 := hRpos.ne'
    have h1R' : 1 + (oddsSeq G q n)⁻¹ ≠ 0 := by positivity
    field_simp
    ring
  simp only [actionSeq, hx'_eq]
  have hne : q n ≠ 1 - publicBelief G q n := hnt n
  unfold decideAction
  split_ifs with h1 h2 h2
  · exfalso; exact hne (by linarith)
  · rfl
  · rfl
  · exfalso; linarith

lemma state_symmetry_reduction {F G : Measure ℝ}
    (hF : IsSymmetricAtomlessLaw F) (hG : IsSymmetricAtomlessLaw G)
    (hG_pos : ∀ a θ x, x ∈ Set.Ioo (0 : ℝ) 1 → 0 < actionLikelihood G a θ x) :
    expectedWrongActions F G =
      ∫⁻ q, (∑' n : ℕ, if actionSeq G q n = false then (1 : ℝ≥0∞) else 0) ∂(signalLaw₁ F) := by
  have := isProbabilityMeasure_condSignalLaw₁ hF
  have := isProbabilityMeasure_condSignalLaw₀ hF
  have := nullSingletonClass_condSignalLaw₀ hF
  have hmeas_sum : ∀ b : Bool, Measurable
      (fun q => ∑' n : ℕ, if actionSeq G q n = b then (1 : ℝ≥0∞) else 0) := fun b =>
    measurable_ennreal_tsum_nat fun n =>
      Measurable.ite (measurable_actionSeq hG n (measurableSet_singleton b))
        measurable_const measurable_const
  have hmeas_joint : Measurable
      (fun ω : Bool × (ℕ → ℝ) => ∑' n : ℕ, if actionSeq G ω.2 n ≠ ω.1 then (1 : ℝ≥0∞) else 0) := by
    refine measurable_ennreal_tsum_nat fun n => ?_
    have hset : MeasurableSet {ω : Bool × (ℕ → ℝ) | actionSeq G ω.2 n ≠ ω.1} :=
      (measurableSet_eq_fun ((measurable_actionSeq hG n).comp measurable_snd) measurable_fst).compl
    exact Measurable.ite hset measurable_const measurable_const
  have hunfold : expectedWrongActions F G =
      (1 / 2 : ℝ≥0∞) * ∫⁻ q, (∑' n : ℕ, if actionSeq G q n = false then (1 : ℝ≥0∞) else 0) ∂(signalLaw₁ F) +
      (1 / 2 : ℝ≥0∞) * ∫⁻ q, (∑' n : ℕ, if actionSeq G q n = true then (1 : ℝ≥0∞) else 0) ∂(signalLaw₀ F) := by
    unfold expectedWrongActions jointLaw
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      smul_eq_mul, smul_eq_mul,
      lintegral_map hmeas_joint (by fun_prop : Measurable (fun q : ℕ → ℝ => (true, q))),
      lintegral_map hmeas_joint (by fun_prop : Measurable (fun q : ℕ → ℝ => (false, q)))]
    have hb1 : ∀ b : Bool, (b ≠ true) ↔ (b = false) := by decide
    have hb0 : ∀ b : Bool, (b ≠ false) ↔ (b = true) := by decide
    simp only [hb1, hb0]
  have hnt_ae : ∀ᵐ q ∂(signalLaw₀ F), ∀ n, q n ≠ 1 - publicBelief G q n := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    simp only [not_not]
    exact infinitePi_measure_eq_of_dependsOnBefore
      (measurable_const.sub (measurable_publicBelief hG n))
      (fun q₁ q₂ h => by rw [publicBelief_congr G n h])
  have hsymm_eq :
      ∫⁻ q, (∑' n : ℕ, if actionSeq G q n = true then (1 : ℝ≥0∞) else 0) ∂(signalLaw₀ F) =
      ∫⁻ q, (∑' n : ℕ, if actionSeq G q n = false then (1 : ℝ≥0∞) else 0) ∂(signalLaw₁ F) := by
    have hcongr : (fun q => ∑' n : ℕ, if actionSeq G q n = true then (1 : ℝ≥0∞) else 0) =ᵐ[signalLaw₀ F]
        (fun q => ∑' n : ℕ, if actionSeq G (fun k => 1 - q k) n = false then (1 : ℝ≥0∞) else 0) := by
      filter_upwards [hnt_ae] with q hnt
      congr 1 with n
      have hact := (reflection_coupling hG hG_pos hnt n).2
      rw [hact]
      cases actionSeq G q n <;> simp
    rw [lintegral_congr_ae hcongr]
    have hmap : (signalLaw₀ F).map (fun q n => 1 - q n) = signalLaw₁ F := by
      unfold signalLaw₀ signalLaw₁
      rw [Measure.infinitePi_map_pi _ (fun _ => measurable_one_sub)]
      simp_rw [condSignalLaw₀_map_one_sub hF]
    have href_meas : Measurable (fun (q : ℕ → ℝ) n => 1 - q n) :=
      measurable_pi_iff.mpr fun n => measurable_one_sub.comp (measurable_pi_apply n)
    rw [← hmap, lintegral_map (hmeas_sum false) href_meas]
  rw [hunfold, hsymm_eq, ← add_mul]
  have hhalves : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    rw [one_div, ENNReal.inv_two_add_inv_two]
  rw [hhalves, one_mul]

/-! ## Section 5: Lemma 2 (Combinatorial wrong-run decomposition) -/

/-- First index `n ≥ k` satisfying `P`, or `⊤` if none exists. -/
noncomputable def firstFrom (P : ℕ → Prop) (k : ℕ) : ℕ∞ :=
  if h : ∃ n, k ≤ n ∧ P n then (Nat.find h : ℕ∞) else ⊤

/-- Lift `firstFrom` to `ℕ∞` lower bounds (mapping `⊤` to `⊤`). -/
noncomputable def firstFromENat (P : ℕ → Prop) : ℕ∞ → ℕ∞
  | ⊤ => ⊤
  | (k : ℕ) => firstFrom P k

@[simp] lemma firstFromENat_top (P : ℕ → Prop) : firstFromENat P ⊤ = ⊤ := rfl
@[simp] lemma firstFromENat_coe (P : ℕ → Prop) (k : ℕ) : firstFromENat P (k : ℕ∞) = firstFrom P k := rfl

lemma firstFrom_eq_coe_iff {P : ℕ → Prop} {k t : ℕ} :
    firstFrom P k = (t : ℕ∞) ↔ k ≤ t ∧ P t ∧ ∀ j, k ≤ j → j < t → ¬ P j := by
  unfold firstFrom
  split_ifs with h
  · constructor
    · intro ht
      have hEq : Nat.find h = t := by exact_mod_cast ht
      have hspec := Nat.find_spec h
      rw [hEq] at hspec
      refine ⟨hspec.1, hspec.2, fun j hkj hjt hPj => ?_⟩
      have hmin := Nat.find_min h (hEq.symm ▸ hjt)
      exact hmin ⟨hkj, hPj⟩
    · rintro ⟨hkt, hPt, hmin⟩
      have hle : Nat.find h ≤ t := Nat.find_min' h ⟨hkt, hPt⟩
      have hge : t ≤ Nat.find h := by
        by_contra hlt
        push Not at hlt
        have hspec := Nat.find_spec h
        exact hmin (Nat.find h) hspec.1 hlt hspec.2
      exact_mod_cast le_antisymm hle hge
  · constructor
    · intro htop; exact absurd htop (by simp)
    · rintro ⟨hkt, hPt, _⟩; exact absurd ⟨t, hkt, hPt⟩ h

lemma firstFrom_le_of_spec {P : ℕ → Prop} {k n : ℕ} (hkn : k ≤ n) (hPn : P n) :
    firstFrom P k ≤ (n : ℕ∞) := by
  have hex : ∃ m, k ≤ m ∧ P m := ⟨n, hkn, hPn⟩
  unfold firstFrom
  rw [dite_eq_left hex]
  exact_mod_cast Nat.find_min' hex ⟨hkn, hPn⟩

lemma le_firstFrom {P : ℕ → Prop} {k : ℕ} : (k : ℕ∞) ≤ firstFrom P k := by
  unfold firstFrom
  split_ifs with h
  · exact_mod_cast (Nat.find_spec h).1
  · exact le_top

lemma firstFromENat_eq_coe_iff {P : ℕ → Prop} {x : ℕ∞} {t : ℕ} :
    firstFromENat P x = (t : ℕ∞) ↔
      ∃ k : ℕ, x = (k : ℕ∞) ∧ k ≤ t ∧ P t ∧ ∀ j, k ≤ j → j < t → ¬ P j := by
  cases x with
  | top => simp
  | coe k =>
      simp only [firstFromENat_coe, firstFrom_eq_coe_iff, Nat.cast_inj, exists_eq_left']

lemma le_firstFromENat {P : ℕ → Prop} {x : ℕ∞} : x ≤ firstFromENat P x := by
  cases x with
  | top => simp
  | coe k => exact le_firstFrom

/-- Pairs `(τ_r, σ_r)` of start and end indices of the `r`-th maximal contiguous run of `false`. -/
noncomputable def runTimes (a : ℕ → Bool) : ℕ → ℕ∞ × ℕ∞
  | 0 =>
      let t := firstFrom (fun n => a n = false) 0
      (t, firstFromENat (fun n => a n = true) (t + 1))
  | r + 1 =>
      let prev := (runTimes a r).2
      let t := firstFromENat (fun n => a n = false) (prev + 1)
      (t, firstFromENat (fun n => a n = true) (t + 1))

noncomputable def tau (r : ℕ) (a : ℕ → Bool) : ℕ∞ := (runTimes a r).1
noncomputable def sigma (r : ℕ) (a : ℕ → Bool) : ℕ∞ := (runTimes a r).2

/-- Length of the `r`-th wrong run in `ℝ≥0∞`, expressed directly as its tail sum. -/
noncomputable def runLen (r : ℕ) (a : ℕ → Bool) : ℝ≥0∞ :=
  ∑' m : ℕ, if tau r a + (m : ℕ∞) < sigma r a then (1 : ℝ≥0∞) else 0

lemma tau_zero_eq_coe_iff {a : ℕ → Bool} {t : ℕ} :
    tau 0 a = (t : ℕ∞) ↔ a t = false ∧ ∀ j < t, a j = true := by
  simp only [tau, runTimes, firstFrom_eq_coe_iff, Nat.zero_le, true_and, forall_const]
  constructor
  · rintro ⟨ht, hmin⟩
    exact ⟨ht, fun j hj => by cases h : a j; exact absurd h (hmin j hj); rfl⟩
  · rintro ⟨ht, hmin⟩
    exact ⟨ht, fun j hj h => by rw [hmin j hj] at h; cases h⟩

lemma sigma_eq_coe_iff {r : ℕ} {a : ℕ → Bool} {u : ℕ} :
    sigma r a = (u : ℕ∞) ↔
      ∃ t : ℕ, t < u ∧ tau r a = (t : ℕ∞) ∧ a u = true ∧ ∀ j, t < j → j < u → a j = false := by
  have hdef : sigma r a = firstFromENat (fun n => a n = true) (tau r a + 1) := by
    cases r <;> rfl
  rw [hdef, firstFromENat_eq_coe_iff]
  constructor
  · rintro ⟨k, hk, hku, hau, hmin⟩
    cases htau : tau r a with
    | top => rw [htau] at hk; simp at hk
    | coe t =>
        rw [htau] at hk
        have hkeq : t + 1 = k := by exact_mod_cast hk
        refine ⟨t, by omega, rfl, hau, fun j htj hju => ?_⟩
        cases haj : a j
        · rfl
        · exact absurd haj (hmin j (by omega) hju)
  · rintro ⟨t, htu, htau, hau, hmin⟩
    refine ⟨t + 1, by rw [htau]; norm_cast, by omega, hau, fun j hj1 hj2 haj => ?_⟩
    have := hmin j (by omega) hj2
    rw [this] at haj
    cases haj

lemma tau_succ_eq_coe_iff {r : ℕ} {a : ℕ → Bool} {t : ℕ} :
    tau (r + 1) a = (t : ℕ∞) ↔
      ∃ u : ℕ, u < t ∧ sigma r a = (u : ℕ∞) ∧ a t = false ∧ ∀ j, u < j → j < t → a j = true := by
  have hdef : tau (r + 1) a = firstFromENat (fun n => a n = false) (sigma r a + 1) := rfl
  rw [hdef, firstFromENat_eq_coe_iff]
  constructor
  · rintro ⟨k, hk, hkt, hat, hmin⟩
    cases hsig : sigma r a with
    | top => rw [hsig] at hk; simp at hk
    | coe u =>
        rw [hsig] at hk
        have hkeq : u + 1 = k := by exact_mod_cast hk
        refine ⟨u, by omega, rfl, hat, fun j huj hjt => ?_⟩
        cases haj : a j
        · exact absurd haj (hmin j (by omega) hjt)
        · rfl
  · rintro ⟨u, hut, hsig, hat, hmin⟩
    refine ⟨u + 1, by rw [hsig]; norm_cast, by omega, hat, fun j hj1 hj2 haj => ?_⟩
    have := hmin j (by omega) hj2
    rw [this] at haj
    cases haj

lemma tau_add_one_le_sigma (r : ℕ) (a : ℕ → Bool) : tau r a + 1 ≤ sigma r a := by
  have hdef : sigma r a = firstFromENat (fun n => a n = true) (tau r a + 1) := by
    cases r <;> rfl
  rw [hdef]
  exact le_firstFromENat

lemma sigma_add_one_le_tau_succ (r : ℕ) (a : ℕ → Bool) : sigma r a + 1 ≤ tau (r + 1) a :=
  le_firstFromENat

lemma two_mul_le_tau (r : ℕ) (a : ℕ → Bool) : ((2 * r : ℕ) : ℕ∞) ≤ tau r a := by
  induction r with
  | zero => simp
  | succ r ih =>
      calc ((2 * (r + 1) : ℕ) : ℕ∞)
          = ((2 * r : ℕ) : ℕ∞) + 1 + 1 := by norm_cast
        _ ≤ tau r a + 1 + 1 := add_le_add (add_le_add ih le_rfl) le_rfl
        _ ≤ sigma r a + 1 := add_le_add (tau_add_one_le_sigma r a) le_rfl
        _ ≤ tau (r + 1) a := sigma_add_one_le_tau_succ r a

lemma sigma_lt_tau_of_lt {r₁ r₂ : ℕ} (h : r₁ < r₂) (a : ℕ → Bool) (hfin : sigma r₁ a ≠ ⊤) :
    sigma r₁ a < tau r₂ a := by
  have hstep : ∀ k : ℕ, sigma r₁ a + 1 ≤ tau (r₁ + 1 + k) a := by
    intro k
    induction k with
    | zero => simpa using sigma_add_one_le_tau_succ r₁ a
    | succ k ih =>
        calc sigma r₁ a + 1
            ≤ tau (r₁ + 1 + k) a := ih
          _ ≤ tau (r₁ + 1 + k) a + 1 := le_self_add
          _ ≤ sigma (r₁ + 1 + k) a := tau_add_one_le_sigma _ a
          _ ≤ sigma (r₁ + 1 + k) a + 1 := le_self_add
          _ ≤ tau (r₁ + 1 + k + 1) a := sigma_add_one_le_tau_succ _ a
  have hle : sigma r₁ a + 1 ≤ tau r₂ a := by
    have := hstep (r₂ - (r₁ + 1))
    rwa [show r₁ + 1 + (r₂ - (r₁ + 1)) = r₂ by omega] at this
  cases hsig : sigma r₁ a with
  | top => exact absurd hsig hfin
  | coe u =>
      rw [hsig] at hle
      have hlt : (u : ℕ∞) < (u : ℕ∞) + 1 := by norm_cast; omega
      exact lt_of_lt_of_le hlt hle

lemma action_false_of_tau_eq {r t : ℕ} {a : ℕ → Bool}
    (ht : tau r a = (t : ℕ∞)) : a t = false := by
  cases r with
  | zero => exact (tau_zero_eq_coe_iff.mp ht).1
  | succ r => exact (tau_succ_eq_coe_iff.mp ht).choose_spec.2.2.1

lemma action_false_of_in_run {r t m : ℕ} {a : ℕ → Bool}
    (ht : tau r a = (t : ℕ∞)) (hm : ((t + m : ℕ) : ℕ∞) < sigma r a) :
    a (t + m) = false := by
  by_cases hm0 : m = 0
  · subst hm0; simpa using action_false_of_tau_eq ht
  · by_contra hne
    have htrue : a (t + m) = true := by cases h : a (t + m); exact absurd h hne; rfl
    have hdef : sigma r a = firstFromENat (fun n => a n = true) (tau r a + 1) := by
      cases r <;> rfl
    rw [hdef, ht, show (t : ℕ∞) + 1 = ((t + 1 : ℕ) : ℕ∞) by norm_cast, firstFromENat_coe] at hm
    have hle : firstFrom (fun n => a n = true) (t + 1) ≤ ((t + m : ℕ) : ℕ∞) :=
      firstFrom_le_of_spec (by omega) htrue
    exact not_le_of_gt hm hle

lemma prev_action_true_of_tau_eq {r t : ℕ} {a : ℕ → Bool}
    (ht : tau r a = (t : ℕ∞)) (ht0 : 0 < t) :
    a (t - 1) = true := by
  cases r with
  | zero =>
      exact (tau_zero_eq_coe_iff.mp ht).2 (t - 1) (by omega)
  | succ r =>
      obtain ⟨u, hut, hsig, _, hmin⟩ := tau_succ_eq_coe_iff.mp ht
      by_cases heq : u = t - 1
      · rw [← heq]
        obtain ⟨_, _, _, hau, _⟩ := sigma_eq_coe_iff.mp hsig
        exact hau
      · exact hmin (t - 1) (by omega) (by omega)

lemma action_true_of_sigma_eq {r u : ℕ} {a : ℕ → Bool}
    (hu : sigma r a = (u : ℕ∞)) : a u = true :=
  (sigma_eq_coe_iff.mp hu).choose_spec.2.2.1

/-- Pathwise wrong-run decomposition (Lemma 2): the total number of `false` entries equals
the sum of lengths of all maximal contiguous `false`-runs. -/
lemma wrong_run_decomp (a : ℕ → Bool) :
    (∑' n : ℕ, if a n = false then (1 : ℝ≥0∞) else 0) = ∑' r : ℕ, runLen r a := by
  unfold runLen
  rw [← tsum_prod' (f := fun p : ℕ × ℕ => if tau p.1 a + (p.2 : ℕ∞) < sigma p.1 a then (1 : ℝ≥0∞) else 0)]
  let A := {n : ℕ // a n = false}
  let B := {p : ℕ × ℕ // tau p.1 a + (p.2 : ℕ∞) < sigma p.1 a}
  have hLHS : (∑' n : ℕ, if a n = false then (1 : ℝ≥0∞) else 0) = ∑' _ : A, (1 : ℝ≥0∞) := by
    change _ = ∑' _ : {n : ℕ | a n = false}, (1 : ℝ≥0∞)
    rw [tsum_subtype {n : ℕ | a n = false} (fun _ => (1 : ℝ≥0∞))]
    congr 1 with n
    simp [Set.indicator]
  have hRHS : (∑' p : ℕ × ℕ, if tau p.1 a + (p.2 : ℕ∞) < sigma p.1 a then (1 : ℝ≥0∞) else 0) =
      ∑' _ : B, (1 : ℝ≥0∞) := by
    change _ = ∑' _ : {p : ℕ × ℕ | tau p.1 a + (p.2 : ℕ∞) < sigma p.1 a}, (1 : ℝ≥0∞)
    rw [tsum_subtype {p : ℕ × ℕ | tau p.1 a + (p.2 : ℕ∞) < sigma p.1 a}
      (fun _ => (1 : ℝ≥0∞))]
    congr 1 with p
    simp [Set.indicator]
  rw [hLHS, hRHS]
  have htau_ne_top : ∀ p : B, tau p.1.1 a ≠ ⊤ := fun p htop => by
    have hp := p.2
    rw [htop] at hp
    simp at hp
  let toFun : B → A := fun p =>
    ⟨(tau p.1.1 a).toNat + p.1.2, by
      have ht : tau p.1.1 a = ((tau p.1.1 a).toNat : ℕ∞) := (ENat.natCast_toNat (htau_ne_top p)).symm
      have hm : (((tau p.1.1 a).toNat + p.1.2 : ℕ) : ℕ∞) < sigma p.1.1 a := by
        have hp := p.2
        rw [ht] at hp
        simpa [Nat.cast_add] using hp
      exact action_false_of_in_run ht hm⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · rintro ⟨⟨r₁, m₁⟩, hp₁⟩ ⟨⟨r₂, m₂⟩, hp₂⟩ heq
      have hval : (tau r₁ a).toNat + m₁ = (tau r₂ a).toNat + m₂ :=
        congrArg Subtype.val heq
      have hnotlt : ∀ r₁ (m₁ : ℕ) r₂ (m₂ : ℕ),
          tau r₁ a + (m₁ : ℕ∞) < sigma r₁ a →
          tau r₂ a + (m₂ : ℕ∞) < sigma r₂ a →
          (tau r₁ a).toNat + m₁ = (tau r₂ a).toNat + m₂ →
          ¬ r₁ < r₂ := by
        intro r₁ m₁ r₂ m₂ h1p h2p heq' hlt
        have ht₁ : tau r₁ a = ((tau r₁ a).toNat : ℕ∞) :=
          (ENat.natCast_toNat (htau_ne_top ⟨⟨r₁, m₁⟩, h1p⟩)).symm
        have ht₂ : tau r₂ a = ((tau r₂ a).toNat : ℕ∞) :=
          (ENat.natCast_toNat (htau_ne_top ⟨⟨r₂, m₂⟩, h2p⟩)).symm
        have hsig_ne : sigma r₁ a ≠ ⊤ := by
          intro htop
          have h2 : tau r₂ a = ⊤ := by
            have : ∀ k, sigma r₁ a ≤ tau (r₁ + 1 + k) a := by
              intro k
              induction k with
              | zero => exact le_trans le_self_add (sigma_add_one_le_tau_succ r₁ a)
              | succ k ih =>
                  exact le_trans ih (le_trans le_self_add
                    (le_trans (tau_add_one_le_sigma _ a)
                      (le_trans le_self_add (sigma_add_one_le_tau_succ _ a))))
            have hle := this (r₂ - (r₁ + 1))
            rw [show r₁ + 1 + (r₂ - (r₁ + 1)) = r₂ by omega, htop] at hle
            exact top_unique hle
          exact htau_ne_top ⟨⟨r₂, m₂⟩, h2p⟩ h2
        have hlt_sig : sigma r₁ a < tau r₂ a := sigma_lt_tau_of_lt hlt a hsig_ne
        have h1 : (((tau r₁ a).toNat + m₁ : ℕ) : ℕ∞) < sigma r₁ a := by
          rw [ht₁] at h1p; simpa [Nat.cast_add] using h1p
        have h2 : tau r₂ a ≤ (((tau r₂ a).toNat + m₂ : ℕ) : ℕ∞) := by
          nth_rw 1 [ht₂]; norm_cast; omega
        rw [heq'] at h1
        exact not_lt_of_ge h2 (lt_trans h1 hlt_sig)
      have hr : r₁ = r₂ := le_antisymm
        (not_lt.mp (hnotlt r₂ m₂ r₁ m₁ hp₂ hp₁ hval.symm))
        (not_lt.mp (hnotlt r₁ m₁ r₂ m₂ hp₁ hp₂ hval))
      subst hr
      have hm : m₁ = m₂ := by omega
      subst hm
      rfl
    · rintro ⟨n, han⟩
      have h0 : tau 0 a ≤ (n : ℕ∞) := by
        change firstFrom (fun k => a k = false) 0 ≤ (n : ℕ∞)
        exact firstFrom_le_of_spec (Nat.zero_le n) han
      have hbdd : ∀ r, tau r a ≤ (n : ℕ∞) → r ≤ n := fun r hr => by
        have h2 := le_trans (two_mul_le_tau r a) hr
        have h2' : 2 * r ≤ n := by exact_mod_cast h2
        omega
      let S : Finset ℕ := (Finset.range (n + 1)).filter (fun r => tau r a ≤ (n : ℕ∞))
      have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), h0⟩
      let r := S.max' ⟨0, h0S⟩
      have hrS : r ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      have hr_le : tau r a ≤ (n : ℕ∞) := (Finset.mem_filter.mp hrS).2
      have htau_ne : tau r a ≠ ⊤ := ne_top_of_le_ne_top (by simp) hr_le
      have ht : tau r a = ((tau r a).toNat : ℕ∞) := (ENat.natCast_toNat htau_ne).symm
      have ht_le_n : (tau r a).toNat ≤ n := by
        rw [ht] at hr_le; exact_mod_cast hr_le
      have hn_lt_sig : (n : ℕ∞) < sigma r a := by
        by_contra hnot
        push Not at hnot
        have hsig_ne : sigma r a ≠ ⊤ := ne_top_of_le_ne_top (by simp) hnot
        cases hsig : sigma r a with
        | top => exact hsig_ne hsig
        | coe u =>
            rw [hsig] at hnot
            have hun : u ≤ n := by exact_mod_cast hnot
            by_cases heq : u = n
            · subst heq
              have htrue := action_true_of_sigma_eq hsig
              rw [han] at htrue
              cases htrue
            · have hnext : tau (r + 1) a ≤ (n : ℕ∞) := by
                change firstFromENat (fun k => a k = false) (sigma r a + 1) ≤ (n : ℕ∞)
                rw [hsig, show (u : ℕ∞) + 1 = ((u + 1 : ℕ) : ℕ∞) by norm_cast, firstFromENat_coe]
                exact firstFrom_le_of_spec (by omega) han
              have hr1_le : r + 1 ≤ n := hbdd (r + 1) hnext
              have hr1S : r + 1 ∈ S :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnext⟩
              have hmax := Finset.le_max' S (r + 1) hr1S
              omega
      let m := n - (tau r a).toNat
      have hp : tau r a + (m : ℕ∞) < sigma r a := by
        rw [ht]
        have : ((tau r a).toNat : ℕ∞) + (m : ℕ∞) = (n : ℕ∞) := by
          norm_cast; omega
        rw [this]
        exact hn_lt_sig
      refine ⟨⟨(r, m), hp⟩, ?_⟩
      ext
      simp only [toFun]
      omega
  exact (Equiv.ofBijective toFun hbij).tsum_eq (fun _ => (1 : ℝ≥0∞)) |>.symm

lemma measurableSet_and_dependsOnBefore_tau_sigma {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G) :
    ∀ r : ℕ,
      (∀ t : ℕ, MeasurableSet {q | tau r (actionSeq G q) = (t : ℕ∞)} ∧
        dependsOnBefore (t + 1) {q | tau r (actionSeq G q) = (t : ℕ∞)}) ∧
      (∀ u : ℕ, MeasurableSet {q | sigma r (actionSeq G q) = (u : ℕ∞)} ∧
        dependsOnBefore (u + 1) {q | sigma r (actionSeq G q) = (u : ℕ∞)}) := by
  have hact_m : ∀ k b, MeasurableSet {q | actionSeq G q k = b} := fun k b =>
    measurable_actionSeq hG k (measurableSet_singleton b)
  intro r
  induction r with
  | zero =>
      have htau0 : ∀ t : ℕ,
          MeasurableSet {q | tau 0 (actionSeq G q) = (t : ℕ∞)} ∧
          dependsOnBefore (t + 1) {q | tau 0 (actionSeq G q) = (t : ℕ∞)} := by
        intro t
        have heq : {q | tau 0 (actionSeq G q) = (t : ℕ∞)} =
            {q | actionSeq G q t = false} ∩ ⋂ j ∈ Finset.range t, {q | actionSeq G q j = true} := by
          ext q; simp [tau_zero_eq_coe_iff]
        rw [heq]
        refine ⟨(hact_m t false).inter (Finset.measurableSet_biInter _ fun j _ => hact_m j true), ?_⟩
        intro q₁ q₂ h
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter₂, Finset.mem_range]
        rw [actionSeq_congr G t h]
        constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun j hj => ?_⟩
        · rw [← actionSeq_congr G j (fun i hi => h i (by omega))]; exact h2 j hj
        · rw [actionSeq_congr G j (fun i hi => h i (by omega))]; exact h2 j hj
      refine ⟨htau0, fun u => ?_⟩
      have heq : {q | sigma 0 (actionSeq G q) = (u : ℕ∞)} =
          ⋃ t ∈ Finset.range u,
            ({q | tau 0 (actionSeq G q) = (t : ℕ∞)} ∩ {q | actionSeq G q u = true} ∩
              ⋂ j ∈ Finset.Ioo t u, {q | actionSeq G q j = false}) := by
        ext q
        simp only [Set.mem_ofPred_eq, sigma_eq_coe_iff, Set.mem_iUnion₂, Finset.mem_range,
          Set.mem_inter_iff, Set.mem_iInter₂, Finset.mem_Ioo]
        constructor
        · rintro ⟨t, htu, h1, h2, h3⟩; exact ⟨t, htu, ⟨h1, h2⟩, fun j hj => h3 j hj.1 hj.2⟩
        · rintro ⟨t, htu, ⟨h1, h2⟩, h3⟩; exact ⟨t, htu, h1, h2, fun j h1' h2' => h3 j ⟨h1', h2'⟩⟩
      rw [heq]
      refine ⟨Finset.measurableSet_biUnion _ fun t _ =>
        (((htau0 t).1).inter (hact_m u true)).inter
          (Finset.measurableSet_biInter _ fun j _ => hact_m j false), ?_⟩
      intro q₁ q₂ h
      simp only [Set.mem_iUnion₂, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter₂, Finset.mem_Ioo]
      refine exists_congr fun t => exists_congr fun htu => ?_
      have h1 := (htau0 t).2 q₁ q₂ (fun i hi => h i (by omega))
      have h2 := actionSeq_congr G u h
      simp only [Set.mem_ofPred_eq] at h1
      rw [h1, h2]
      refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
      rw [actionSeq_congr G j (fun i hi => h i (by omega))]
  | succ r ih =>
      have htau_s : ∀ t : ℕ,
          MeasurableSet {q | tau (r + 1) (actionSeq G q) = (t : ℕ∞)} ∧
          dependsOnBefore (t + 1) {q | tau (r + 1) (actionSeq G q) = (t : ℕ∞)} := by
        intro t
        have heq : {q | tau (r + 1) (actionSeq G q) = (t : ℕ∞)} =
            ⋃ u ∈ Finset.range t,
              ({q | sigma r (actionSeq G q) = (u : ℕ∞)} ∩ {q | actionSeq G q t = false} ∩
                ⋂ j ∈ Finset.Ioo u t, {q | actionSeq G q j = true}) := by
          ext q
          simp only [Set.mem_ofPred_eq, tau_succ_eq_coe_iff, Set.mem_iUnion₂, Finset.mem_range,
            Set.mem_inter_iff, Set.mem_iInter₂, Finset.mem_Ioo]
          constructor
          · rintro ⟨u, hut, h1, h2, h3⟩; exact ⟨u, hut, ⟨h1, h2⟩, fun j hj => h3 j hj.1 hj.2⟩
          · rintro ⟨u, hut, ⟨h1, h2⟩, h3⟩; exact ⟨u, hut, h1, h2, fun j h1' h2' => h3 j ⟨h1', h2'⟩⟩
        rw [heq]
        refine ⟨Finset.measurableSet_biUnion _ fun u _ =>
          (((ih.2 u).1).inter (hact_m t false)).inter
            (Finset.measurableSet_biInter _ fun j _ => hact_m j true), ?_⟩
        intro q₁ q₂ h
        simp only [Set.mem_iUnion₂, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_iInter₂, Finset.mem_Ioo]
        refine exists_congr fun u => exists_congr fun hut => ?_
        have h1 := (ih.2 u).2 q₁ q₂ (fun i hi => h i (by omega))
        have h2 := actionSeq_congr G t h
        simp only [Set.mem_ofPred_eq] at h1
        rw [h1, h2]
        refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
        rw [actionSeq_congr G j (fun i hi => h i (by omega))]
      refine ⟨htau_s, fun u => ?_⟩
      have heq : {q | sigma (r + 1) (actionSeq G q) = (u : ℕ∞)} =
          ⋃ t ∈ Finset.range u,
            ({q | tau (r + 1) (actionSeq G q) = (t : ℕ∞)} ∩ {q | actionSeq G q u = true} ∩
              ⋂ j ∈ Finset.Ioo t u, {q | actionSeq G q j = false}) := by
        ext q
        simp only [Set.mem_ofPred_eq, sigma_eq_coe_iff, Set.mem_iUnion₂, Finset.mem_range,
          Set.mem_inter_iff, Set.mem_iInter₂, Finset.mem_Ioo]
        constructor
        · rintro ⟨t, htu, h1, h2, h3⟩; exact ⟨t, htu, ⟨h1, h2⟩, fun j hj => h3 j hj.1 hj.2⟩
        · rintro ⟨t, htu, ⟨h1, h2⟩, h3⟩; exact ⟨t, htu, h1, h2, fun j h1' h2' => h3 j ⟨h1', h2'⟩⟩
      rw [heq]
      refine ⟨Finset.measurableSet_biUnion _ fun t _ =>
        (((htau_s t).1).inter (hact_m u true)).inter
          (Finset.measurableSet_biInter _ fun j _ => hact_m j false), ?_⟩
      intro q₁ q₂ h
      simp only [Set.mem_iUnion₂, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter₂, Finset.mem_Ioo]
      refine exists_congr fun t => exists_congr fun htu => ?_
      have h1 := (htau_s t).2 q₁ q₂ (fun i hi => h i (by omega))
      have h2 := actionSeq_congr G u h
      simp only [Set.mem_ofPred_eq] at h1
      rw [h1, h2]
      refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
      rw [actionSeq_congr G j (fun i hi => h i (by omega))]

lemma measurableSet_tau_eq {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G) (r t : ℕ) :
    MeasurableSet {q | tau r (actionSeq G q) = (t : ℕ∞)} :=
  ((measurableSet_and_dependsOnBefore_tau_sigma hG r).1 t).1

lemma dependsOnBefore_tau_eq {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G) (r t : ℕ) :
    dependsOnBefore (t + 1) {q | tau r (actionSeq G q) = (t : ℕ∞)} :=
  ((measurableSet_and_dependsOnBefore_tau_sigma hG r).1 t).2

lemma measurableSet_sigma_eq {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G) (r u : ℕ) :
    MeasurableSet {q | sigma r (actionSeq G q) = (u : ℕ∞)} :=
  ((measurableSet_and_dependsOnBefore_tau_sigma hG r).2 u).1

lemma dependsOnBefore_sigma_eq {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G) (r u : ℕ) :
    dependsOnBefore (u + 1) {q | sigma r (actionSeq G q) = (u : ℕ∞)} :=
  ((measurableSet_and_dependsOnBefore_tau_sigma hG r).2 u).2

lemma measurableSet_tau_add_lt_sigma {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G) (r m : ℕ) :
    MeasurableSet {q | tau r (actionSeq G q) + (m : ℕ∞) < sigma r (actionSeq G q)} := by
  have heq : {q | tau r (actionSeq G q) + (m : ℕ∞) < sigma r (actionSeq G q)} =
      ⋃ t : ℕ, ({q | tau r (actionSeq G q) = (t : ℕ∞)} ∩
        (⋃ u ∈ Finset.range (t + m + 1), {q | sigma r (actionSeq G q) = (u : ℕ∞)})ᶜ) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
      Finset.mem_range, not_exists]
    constructor
    · intro hlt
      have hne : tau r (actionSeq G q) ≠ ⊤ := fun htop => by rw [htop] at hlt; simp at hlt
      cases ht : tau r (actionSeq G q) with
      | top => exact absurd ht hne
      | coe t =>
          refine ⟨t, rfl, fun u hu hsig => ?_⟩
          rw [ht, hsig] at hlt
          have : t + m < u := by exact_mod_cast hlt
          omega
    · rintro ⟨t, ht, hnsig⟩
      rw [ht]
      cases hsig : sigma r (actionSeq G q) with
      | top => simp
      | coe u =>
          have hge : t + m + 1 ≤ u := by
            by_contra hlt
            exact hnsig u (by omega) hsig
          exact_mod_cast (show t + m < u by omega)
  rw [heq]
  exact MeasurableSet.iUnion fun t =>
    (measurableSet_tau_eq hG r t).inter
      (Finset.measurableSet_biUnion _ fun u _ => measurableSet_sigma_eq hG r u).compl

lemma measurable_runLen {G : Measure ℝ} (hG : IsSymmetricAtomlessLaw G) (r : ℕ) :
    Measurable (fun q => runLen r (actionSeq G q)) :=
  measurable_ennreal_tsum_nat fun m =>
    Measurable.ite (measurableSet_tau_add_lt_sigma hG r m) measurable_const measurable_const

/-! ## Section 6: Polynomial density laws `G_unif`, `F_in`, `F_eff` and Lemma 3 -/

/-- Elementary power integral `∫ a..b, q^n = (b^{n+1} - a^{n+1}) / (n+1)`. -/
lemma integral_pow_eq (n : ℕ) (a b : ℝ) :
    ∫ q in a..b, q ^ n = (b ^ (n + 1) - a ^ (n + 1)) / ((n : ℝ) + 1) := by
  have hderiv : ∀ q ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => t ^ (n + 1) * ((n : ℝ) + 1)⁻¹) (q ^ n) q := fun q _ => by
    have h1 := HasDerivAt.mul (hasDerivAt_pow (n + 1) q) (hasDerivAt_const q ((n : ℝ) + 1)⁻¹)
    convert h1 using 1
    push_cast
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

lemma integral_one_sub_pow_eq (n : ℕ) (a b : ℝ) :
    ∫ q in a..b, (1 - q) ^ n = ((1 - a) ^ (n + 1) - (1 - b) ^ (n + 1)) / ((n : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => t ^ n) (1 : ℝ),
    integral_pow_eq]

lemma integral_cubic_eq (c₀ c₁ c₂ c₃ a b : ℝ) :
    ∫ q in a..b, (c₀ + c₁ * q + c₂ * q ^ 2 + c₃ * q ^ 3) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 +
        c₃ * (b ^ 4 - a ^ 4) / 4 := by
  have hci : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume a b :=
    fun _ hf => hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hci _ (by fun_prop)) (hci _ (by fun_prop)),
    intervalIntegral.integral_add (hci _ (by fun_prop)) (hci _ (by fun_prop)),
    intervalIntegral.integral_add (hci _ (by fun_prop)) (hci _ (by fun_prop)),
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have h1 : ∫ q in a..b, q = (b ^ 2 - a ^ 2) / 2 := by
    have h := integral_pow_eq 1 a b
    simp only [pow_one, Nat.cast_one] at h
    rw [h]; ring
  have h2 : ∫ q in a..b, q ^ 2 = (b ^ 3 - a ^ 3) / 3 := by
    have h := integral_pow_eq 2 a b
    norm_num at h
    exact h
  have h3 : ∫ q in a..b, q ^ 3 = (b ^ 4 - a ^ 4) / 4 := by
    have h := integral_pow_eq 3 a b
    norm_num at h
    exact h
  rw [h1, h2, h3, smul_eq_mul]
  ring

/-- Measure on `ℝ` with density `f` supported on `(0, 1)`. -/
noncomputable def densityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun q => ENNReal.ofReal (if q ∈ Set.Ioo (0 : ℝ) 1 then f q else 0))

lemma densityMeasure_Ioc {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f q)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    densityMeasure f (Set.Ioc a b) = ENNReal.ofReal (∫ q in a..b, f q) := by
  unfold densityMeasure
  rw [withDensity_apply _ measurableSet_Ioc]
  have hEq : ∫⁻ q in Set.Ioc a b, ENNReal.ofReal (if q ∈ Set.Ioo (0 : ℝ) 1 then f q else 0) ∂volume =
      ∫⁻ q in Set.Ioc a b, ENNReal.ofReal (f q) ∂volume := by
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    have hne1 : ∀ᵐ q ∂volume, q ≠ (1 : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne1] with q hq1 hqIoc
    have hmem : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hqIoc.1, lt_of_le_of_ne (le_trans hqIoc.2 hb) hq1⟩
    simp [hmem]
  rw [hEq, intervalIntegral.integral_of_le hab]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · exact hf_cont.integrableOn_Ioc
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun q hq =>
      hf_nn q ⟨le_trans ha (le_of_lt hq.1), le_trans hq.2 hb⟩

lemma densityMeasure_Iio {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f q)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    densityMeasure f (Set.Iio x) = ENNReal.ofReal (∫ q in (0 : ℝ)..x, f q) := by
  have h1 : densityMeasure f (Set.Iio x) = densityMeasure f (Set.Ioo 0 x) := by
    unfold densityMeasure
    rw [withDensity_apply _ measurableSet_Iio, withDensity_apply _ measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioo]
    congr 1 with q
    by_cases hq : q ∈ Set.Ioo (0 : ℝ) x
    · simp [Set.indicator, hq, hq.2]
    · by_cases hq2 : q ∈ Set.Iio x
      · have hnot : q ∉ Set.Ioo (0 : ℝ) 1 := by
          intro hm
          exact hq ⟨hm.1, hq2⟩
        simp [Set.indicator, hq, hq2, hnot]
      · simp [Set.indicator, hq, hq2]
  have h2 : densityMeasure f (Set.Ioo 0 x) = densityMeasure f (Set.Ioc 0 x) := by
    unfold densityMeasure
    rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioc,
      restrict_Ioo_eq_restrict_Ioc]
  rw [h1, h2, densityMeasure_Ioc hf_cont hf_nn le_rfl hx0 hx1]

lemma densityMeasure_Ici {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f q)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    densityMeasure f (Set.Ici x) = ENNReal.ofReal (∫ q in x..(1 : ℝ), f q) := by
  have h1 : densityMeasure f (Set.Ici x) = densityMeasure f (Set.Ioc x 1) := by
    unfold densityMeasure
    rw [withDensity_apply _ measurableSet_Ici, withDensity_apply _ measurableSet_Ioc,
      ← restrict_Ioo_eq_restrict_Ioc,
      ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ioo]
    have hae : ∀ᵐ q ∂volume, q ≠ x := by rw [ae_iff]; simp
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with q hqx
    by_cases hq : q ∈ Set.Ioo x 1
    · simp [Set.indicator, hq, le_of_lt hq.1]
    · by_cases hq2 : q ∈ Set.Ici x
      · have hnot : q ∉ Set.Ioo (0 : ℝ) 1 := by
          intro hm
          exact hq ⟨lt_of_le_of_ne hq2 (Ne.symm hqx), hm.2⟩
        simp [Set.indicator, hq, hq2, hnot]
      · simp [Set.indicator, hq, hq2]
  rw [h1, densityMeasure_Ioc hf_cont hf_nn hx0 hx1 le_rfl]

lemma condSignalLaw₁_densityMeasure {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f q) :
    condSignalLaw₁ (densityMeasure f) = densityMeasure (fun q => 2 * q * f q) := by
  unfold condSignalLaw₁ densityMeasure
  rw [← withDensity_mul]
  · congr 1 with q
    simp only [Pi.mul_apply]
    by_cases hq : q ∈ Set.Ioo (0 : ℝ) 1
    · simp only [hq, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (hf_nn q ⟨le_of_lt hq.1, le_of_lt hq.2⟩), mul_comm (f q)]
    · simp [hq]
  · exact (hf_cont.measurable.ite measurableSet_Ioo measurable_const).ennreal_ofReal
  · exact (measurable_const.mul measurable_id).ennreal_ofReal

lemma condSignalLaw₀_densityMeasure {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f q) :
    condSignalLaw₀ (densityMeasure f) = densityMeasure (fun q => 2 * (1 - q) * f q) := by
  unfold condSignalLaw₀ densityMeasure
  rw [← withDensity_mul]
  · congr 1 with q
    simp only [Pi.mul_apply]
    by_cases hq : q ∈ Set.Ioo (0 : ℝ) 1
    · simp only [hq, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (hf_nn q ⟨le_of_lt hq.1, le_of_lt hq.2⟩), mul_comm (f q)]
    · simp [hq]
  · exact (hf_cont.measurable.ite measurableSet_Ioo measurable_const).ennreal_ofReal
  · exact (measurable_const.mul measurable_one_sub).ennreal_ofReal

lemma volume_map_one_sub : (volume : Measure ℝ).map (fun q : ℝ => 1 - q) = volume := by
  have hcomp : (fun q : ℝ => 1 - q) = (fun q : ℝ => (1 : ℝ) + q) ∘ (fun q : ℝ => (-1 : ℝ) * q) := by
    ext q; simp [sub_eq_add_neg]
  rw [hcomp, ← Measure.map_map (measurable_const_add 1) (measurable_const_mul (-1))]
  have hneg : (volume : Measure ℝ).map (fun q : ℝ => (-1 : ℝ) * q) = volume := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul (-1)) hs,
      Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  rw [hneg, map_add_left_eq_self]

lemma isSymmetricAtomlessLaw_densityMeasure {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f q)
    (hf_symm : ∀ q, f (1 - q) = f q)
    (hf_int : ∫ q in (0 : ℝ)..1, f q = 1) :
    IsSymmetricAtomlessLaw (densityMeasure f) := by
  have hcompl : densityMeasure f (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    unfold densityMeasure
    rw [withDensity_apply _ measurableSet_Ioo.compl]
    have h0 : ∀ q ∈ (Set.Ioo (0 : ℝ) 1)ᶜ,
        ENNReal.ofReal (if q ∈ Set.Ioo (0 : ℝ) 1 then f q else 0) = 0 := fun q hq => by
      have hnot : q ∉ Set.Ioo (0 : ℝ) 1 := hq
      simp [hnot]
    rw [setLIntegral_congr_fun measurableSet_Ioo.compl h0, lintegral_zero]
  have hprob : IsProbabilityMeasure (densityMeasure f) := by
    constructor
    have h1 : densityMeasure f Set.univ = densityMeasure f (Set.Ioc 0 1) := by
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc 0 1 := Set.Ioo_subset_Ioc_self
      have hle1 : densityMeasure f (Set.Ioc 0 1) ≤ densityMeasure f Set.univ :=
        measure_mono (Set.subset_univ _)
      have hle2 : densityMeasure f Set.univ ≤ densityMeasure f (Set.Ioc 0 1) := by
        calc densityMeasure f Set.univ
            = densityMeasure f (Set.Ioo 0 1 ∪ (Set.Ioo 0 1)ᶜ) := by rw [Set.union_compl_self]
          _ ≤ densityMeasure f (Set.Ioo 0 1) + densityMeasure f (Set.Ioo 0 1)ᶜ :=
              measure_union_le _ _
          _ = densityMeasure f (Set.Ioo 0 1) := by rw [hcompl, add_zero]
          _ ≤ densityMeasure f (Set.Ioc 0 1) := measure_mono hsub
      exact le_antisymm hle2 hle1
    rw [h1, densityMeasure_Ioc hf_cont hf_nn le_rfl zero_le_one le_rfl, hf_int, ENNReal.ofReal_one]
  have hno : NullSingletonClass (densityMeasure f) := by
    constructor
    intro x
    unfold densityMeasure
    rw [withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero {x} _ Real.volume_singleton
  have hsymm : (densityMeasure f).map (fun q : ℝ => 1 - q) = densityMeasure f := by
    ext s hs
    rw [Measure.map_apply measurable_one_sub hs]
    unfold densityMeasure
    rw [withDensity_apply _ (measurable_one_sub hs), withDensity_apply _ hs]
    let g : ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (if q ∈ Set.Ioo (0 : ℝ) 1 then f q else 0)
    have hg_meas : Measurable g :=
      (hf_cont.measurable.ite measurableSet_Ioo measurable_const).ennreal_ofReal
    have hmap : ∫⁻ q in s, g q ∂(volume.map (fun q : ℝ => 1 - q)) =
        ∫⁻ q in (fun q : ℝ => 1 - q) ⁻¹' s, g (1 - q) ∂volume :=
      setLIntegral_map hs hg_meas measurable_one_sub
    rw [volume_map_one_sub] at hmap
    change ∫⁻ q in (fun q : ℝ => 1 - q) ⁻¹' s, g q ∂volume = ∫⁻ q in s, g q ∂volume
    rw [hmap]
    congr 1 with q
    have hiff : 1 - q ∈ Set.Ioo (0 : ℝ) 1 ↔ q ∈ Set.Ioo (0 : ℝ) 1 := by
      simp only [Set.mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [g, hiff, hf_symm q]
  exact ⟨hprob, hno, hcompl, hsymm⟩

/-- Model law `G_unif = Uniform(0, 1)`. -/
noncomputable def G_unif : Measure ℝ := densityMeasure (fun _ => 1)

/-- Inefficient true law `F_in` with density `1/2 + 3 q (1 - q)`. -/
noncomputable def F_in : Measure ℝ := densityMeasure (fun q => (1 / 2 : ℝ) + 3 * q * (1 - q))

/-- Efficient true law `F_eff` with density `3 (q^5 + (1 - q)^5)`. -/
noncomputable def F_eff : Measure ℝ := densityMeasure (fun q => 3 * (q ^ 5 + (1 - q) ^ 5))

lemma isSymmetricAtomlessLaw_G_unif : IsSymmetricAtomlessLaw G_unif := by
  refine isSymmetricAtomlessLaw_densityMeasure continuous_const
    (fun _ _ => by norm_num) (fun _ => rfl) ?_
  simp

lemma isSymmetricAtomlessLaw_F_in : IsSymmetricAtomlessLaw F_in := by
  refine isSymmetricAtomlessLaw_densityMeasure (by fun_prop)
    (fun q hq => by nlinarith [hq.1, hq.2]) (fun q => by ring) ?_
  have hfun : (fun q : ℝ => (1 / 2 : ℝ) + 3 * q * (1 - q)) =
      fun q : ℝ => (1 / 2 : ℝ) + 3 * q + (-3) * q ^ 2 + 0 * q ^ 3 := by ext q; ring
  rw [hfun, integral_cubic_eq]
  norm_num

lemma isSymmetricAtomlessLaw_F_eff : IsSymmetricAtomlessLaw F_eff := by
  refine isSymmetricAtomlessLaw_densityMeasure (by fun_prop)
    (fun q hq => by
      have h1 : 0 ≤ q ^ 5 := pow_nonneg hq.1 5
      have h2 : 0 ≤ (1 - q) ^ 5 := pow_nonneg (by linarith [hq.2]) 5
      linarith)
    (fun q => by ring) ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_pow_eq, integral_one_sub_pow_eq]
  norm_num

lemma hasTailExponent_G_unif : HasTailExponent G_unif 1 := by
  refine ⟨by norm_num, 1, 1, 1, by norm_num, le_rfl, by norm_num, fun x hx => ?_⟩
  rw [G_unif, densityMeasure_Ioc continuous_const (fun _ _ => by norm_num) le_rfl (le_of_lt hx.1) hx.2]
  simp [Real.rpow_one]

lemma hasTailExponent_F_in : HasTailExponent F_in 1 := by
  refine ⟨by norm_num, 1 / 2, 5 / 4, 1, by norm_num, by norm_num, by norm_num, fun x hx => ?_⟩
  rw [F_in, densityMeasure_Ioc (by fun_prop) (fun q hq => by nlinarith [hq.1, hq.2])
    le_rfl (le_of_lt hx.1) hx.2, Real.rpow_one]
  have hlo : 1 / 2 * x = ∫ _ in (0 : ℝ)..x, (1 / 2 : ℝ) := by simp; ring
  have hhi : 5 / 4 * x = ∫ _ in (0 : ℝ)..x, (5 / 4 : ℝ) := by simp; ring
  have hint : IntervalIntegrable (fun q : ℝ => (1 / 2 : ℝ) + 3 * q * (1 - q)) volume 0 x :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  constructor
  · rw [hlo]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_on (le_of_lt hx.1)
      intervalIntegrable_const hint fun q hq => by nlinarith [hq.1, hq.2, hx.2])
  · rw [hhi]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_on (le_of_lt hx.1)
      hint intervalIntegrable_const fun q _ => by
        have : 1 / 4 - q * (1 - q) = (q - 1 / 2) ^ 2 := by ring
        nlinarith [sq_nonneg (q - 1 / 2)])

lemma pow_five_le_self_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : u ^ 5 ≤ u := by
  have hident : u - u ^ 5 = u * (1 - u) * (1 + u + u ^ 2 + u ^ 3) := by ring
  have h1 : 0 ≤ 1 - u := by linarith
  have hpos : 0 ≤ u * (1 - u) * (1 + u + u ^ 2 + u ^ 3) := by positivity
  linarith

lemma hasTailExponent_F_eff : HasTailExponent F_eff 1 := by
  refine ⟨by norm_num, 3 / 16, 3, 1, by norm_num, by norm_num, by norm_num, fun x hx => ?_⟩
  rw [F_eff, densityMeasure_Ioc (by fun_prop)
    (fun q hq => by
      have h1 : 0 ≤ q ^ 5 := pow_nonneg hq.1 5
      have h2 : 0 ≤ (1 - q) ^ 5 := pow_nonneg (by linarith [hq.2]) 5
      linarith)
    le_rfl (le_of_lt hx.1) hx.2, Real.rpow_one]
  have hlo : 3 / 16 * x = ∫ _ in (0 : ℝ)..x, (3 / 16 : ℝ) := by simp; ring
  have hhi : 3 * x = ∫ _ in (0 : ℝ)..x, (3 : ℝ) := by simp; ring
  have hint : IntervalIntegrable (fun q : ℝ => 3 * (q ^ 5 + (1 - q) ^ 5)) volume 0 x :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  constructor
  · rw [hlo]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_on (le_of_lt hx.1)
      intervalIntegrable_const hint fun q _ => by
        have hid : 3 * (q ^ 5 + (1 - q) ^ 5) =
            3 / 16 + 15 / 2 * (q - 1 / 2) ^ 2 + 15 * (q - 1 / 2) ^ 4 := by ring
        rw [hid]
        have h1 : 0 ≤ (q - 1 / 2) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (q - 1 / 2) ^ 4 := by positivity
        linarith)
  · rw [hhi]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_on (le_of_lt hx.1)
      hint intervalIntegrable_const fun q hq => by
        have hq0 : 0 ≤ q := hq.1
        have hq1 : q ≤ 1 := le_trans hq.2 hx.2
        have hp1 : q ^ 5 ≤ q := pow_five_le_self_of_mem_Icc hq0 hq1
        have hp2 : (1 - q) ^ 5 ≤ 1 - q := pow_five_le_self_of_mem_Icc (by linarith) (by linarith)
        linarith)

lemma F_in_ne_G_unif : F_in ≠ G_unif := by
  intro heq
  have hG : G_unif (Set.Ioc 0 (1 / 4 : ℝ)) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [G_unif, densityMeasure_Ioc continuous_const (fun _ _ => by norm_num)
      le_rfl (by norm_num) (by norm_num)]
    simp
  have hF : F_in (Set.Ioc 0 (1 / 4 : ℝ)) = ENNReal.ofReal (13 / 64 : ℝ) := by
    rw [F_in, densityMeasure_Ioc (by fun_prop) (fun q hq => by nlinarith [hq.1, hq.2])
      le_rfl (by norm_num) (by norm_num)]
    have hfun : (fun q : ℝ => (1 / 2 : ℝ) + 3 * q * (1 - q)) =
        fun q : ℝ => (1 / 2 : ℝ) + 3 * q + (-3) * q ^ 2 + 0 * q ^ 3 := by ext q; ring
    rw [hfun, integral_cubic_eq]
    norm_num
  rw [heq] at hF
  have hval := hF.symm.trans hG
  have hreal : (13 / 64 : ℝ) = 1 / 4 :=
    (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp hval
  norm_num at hreal

lemma F_eff_ne_G_unif : F_eff ≠ G_unif := by
  intro heq
  have hG : G_unif (Set.Ioc 0 (1 / 4 : ℝ)) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [G_unif, densityMeasure_Ioc continuous_const (fun _ _ => by norm_num)
      le_rfl (by norm_num) (by norm_num)]
    simp
  have hF : F_eff (Set.Ioc 0 (1 / 4 : ℝ)) = ENNReal.ofReal (421 / 1024 : ℝ) := by
    rw [F_eff, densityMeasure_Ioc (by fun_prop)
      (fun q hq => by
        have h1 : 0 ≤ q ^ 5 := pow_nonneg hq.1 5
        have h2 : 0 ≤ (1 - q) ^ 5 := pow_nonneg (by linarith [hq.2]) 5
        linarith)
      le_rfl (by norm_num) (by norm_num)]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_pow_eq, integral_one_sub_pow_eq]
    norm_num
  rw [heq] at hF
  have hval := hF.symm.trans hG
  have hreal : (421 / 1024 : ℝ) = 1 / 4 :=
    (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp hval
  norm_num at hreal

/-! ### Exact likelihoods and Lemma 3 for `G_unif` -/

lemma actionLikelihood_G_unif_false_true {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    actionLikelihood G_unif false true x = x ^ 2 := by
  simp only [actionLikelihood, ↓reduceIte, Bool.false_eq_true, G_unif]
  rw [condSignalLaw₁_densityMeasure continuous_const (fun _ _ => by norm_num),
    densityMeasure_Iio (by fun_prop) (fun q hq => by nlinarith [hq.1]) hx0 hx1]
  have hfun : (fun q : ℝ => 2 * q * 1) = fun q : ℝ => 0 + 2 * q + 0 * q ^ 2 + 0 * q ^ 3 := by
    ext q; ring
  rw [hfun, integral_cubic_eq]
  have hEq : 0 * (x - 0) + 2 * (x ^ 2 - 0 ^ 2) / 2 + 0 * (x ^ 3 - 0 ^ 3) / 3 +
      0 * (x ^ 4 - 0 ^ 4) / 4 = x ^ 2 := by ring
  rw [hEq, ENNReal.toReal_ofReal (sq_nonneg x)]

lemma actionLikelihood_G_unif_false_false {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    actionLikelihood G_unif false false x = 2 * x - x ^ 2 := by
  simp only [actionLikelihood, ↓reduceIte, Bool.false_eq_true, G_unif]
  rw [condSignalLaw₀_densityMeasure continuous_const (fun _ _ => by norm_num),
    densityMeasure_Iio (by fun_prop) (fun q hq => by nlinarith [hq.2]) hx0 hx1]
  have hfun : (fun q : ℝ => 2 * (1 - q) * 1) =
      fun q : ℝ => 2 + (-2) * q + 0 * q ^ 2 + 0 * q ^ 3 := by ext q; ring
  rw [hfun, integral_cubic_eq]
  have hEq : 2 * (x - 0) + (-2) * (x ^ 2 - 0 ^ 2) / 2 + 0 * (x ^ 3 - 0 ^ 3) / 3 +
      0 * (x ^ 4 - 0 ^ 4) / 4 = 2 * x - x ^ 2 := by ring
  rw [hEq, ENNReal.toReal_ofReal (by nlinarith : 0 ≤ 2 * x - x ^ 2)]

lemma actionLikelihood_G_unif_true_true {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    actionLikelihood G_unif true true x = 1 - x ^ 2 := by
  simp only [actionLikelihood, ↓reduceIte, G_unif]
  rw [condSignalLaw₁_densityMeasure continuous_const (fun _ _ => by norm_num),
    densityMeasure_Ici (by fun_prop) (fun q hq => by nlinarith [hq.1]) hx0 hx1]
  have hfun : (fun q : ℝ => 2 * q * 1) = fun q : ℝ => 0 + 2 * q + 0 * q ^ 2 + 0 * q ^ 3 := by
    ext q; ring
  rw [hfun, integral_cubic_eq]
  have hEq : 0 * (1 - x) + 2 * (1 ^ 2 - x ^ 2) / 2 + 0 * (1 ^ 3 - x ^ 3) / 3 +
      0 * (1 ^ 4 - x ^ 4) / 4 = 1 - x ^ 2 := by ring
  rw [hEq, ENNReal.toReal_ofReal (by nlinarith : 0 ≤ 1 - x ^ 2)]

lemma actionLikelihood_G_unif_true_false {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    actionLikelihood G_unif true false x = (1 - x) ^ 2 := by
  simp only [actionLikelihood, ↓reduceIte, Bool.false_eq_true, G_unif]
  rw [condSignalLaw₀_densityMeasure continuous_const (fun _ _ => by norm_num),
    densityMeasure_Ici (by fun_prop) (fun q hq => by nlinarith [hq.2]) hx0 hx1]
  have hfun : (fun q : ℝ => 2 * (1 - q) * 1) =
      fun q : ℝ => 2 + (-2) * q + 0 * q ^ 2 + 0 * q ^ 3 := by ext q; ring
  rw [hfun, integral_cubic_eq]
  have hEq : 2 * (1 - x) + (-2) * (1 ^ 2 - x ^ 2) / 2 + 0 * (1 ^ 3 - x ^ 3) / 3 +
      0 * (1 ^ 4 - x ^ 4) / 4 = (1 - x) ^ 2 := by ring
  rw [hEq, ENNReal.toReal_ofReal (sq_nonneg (1 - x))]

lemma actionLikelihood_G_unif_pos (a θ : Bool) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < actionLikelihood G_unif a θ x := by
  have hx0 : 0 ≤ x := le_of_lt hx.1
  have hx1 : x ≤ 1 := le_of_lt hx.2
  have hxpos : 0 < x := hx.1
  have h1xpos : 0 < 1 - x := by linarith [hx.2]
  cases a <;> cases θ
  · rw [actionLikelihood_G_unif_false_false hx0 hx1]; nlinarith
  · rw [actionLikelihood_G_unif_false_true hx0 hx1]; positivity
  · rw [actionLikelihood_G_unif_true_false hx0 hx1]; positivity
  · rw [actionLikelihood_G_unif_true_true hx0 hx1]; nlinarith

lemma oddsSeq_G_unif_pos (q : ℕ → ℝ) (n : ℕ) : 0 < oddsSeq G_unif q n :=
  oddsSeq_pos (fun a θ _ hx => actionLikelihood_G_unif_pos a θ hx) q n

/-- Lemma 3 (true step): under `G_unif`, if `a_n = true` then `R_{n+1} = R_n + 2`. -/
lemma uniform_odds_step_true (q : ℕ → ℝ) (n : ℕ) (ha : actionSeq G_unif q n = true) :
    oddsSeq G_unif q (n + 1) = oddsSeq G_unif q n + 2 := by
  have hR : 0 < oddsSeq G_unif q n := oddsSeq_G_unif_pos q n
  have ha' : decideAction (1 - oddsSeq G_unif q n / (1 + oddsSeq G_unif q n)) (q n) = true := ha
  rw [oddsSeq, oddsStep, ha']
  generalize oddsSeq G_unif q n = R at hR ⊢
  set x := 1 - R / (1 + R)
  have hx_eq : x = 1 / (1 + R) := threshold_eq_inv_one_add hR
  have hx0 : 0 ≤ x := by rw [hx_eq]; positivity
  have hx1 : x ≤ 1 := by rw [hx_eq, div_le_one (by linarith)]; linarith
  rw [actionLikelihood_G_unif_true_true hx0 hx1, actionLikelihood_G_unif_true_false hx0 hx1, hx_eq]
  have h1R : 1 + R ≠ 0 := by linarith
  have hRne : R ≠ 0 := hR.ne'
  have hsub1 : 1 - 1 / (1 + R) = R / (1 + R) := by field_simp; ring
  have hsub2 : 1 - (1 / (1 + R)) ^ 2 = R * (R + 2) / (1 + R) ^ 2 := by field_simp; ring
  rw [hsub1, hsub2]
  field_simp

/-- Lemma 3 (false step): under `G_unif`, if `a_n = false` then `1/R_{n+1} = 1/R_n + 2`. -/
lemma uniform_odds_step_false (q : ℕ → ℝ) (n : ℕ) (ha : actionSeq G_unif q n = false) :
    (oddsSeq G_unif q (n + 1))⁻¹ = (oddsSeq G_unif q n)⁻¹ + 2 := by
  have hR : 0 < oddsSeq G_unif q n := oddsSeq_G_unif_pos q n
  have ha' : decideAction (1 - oddsSeq G_unif q n / (1 + oddsSeq G_unif q n)) (q n) = false := ha
  rw [oddsSeq, oddsStep, ha']
  generalize oddsSeq G_unif q n = R at hR ⊢
  set x := 1 - R / (1 + R)
  have hx_eq : x = 1 / (1 + R) := threshold_eq_inv_one_add hR
  have hx0 : 0 ≤ x := by rw [hx_eq]; positivity
  have hx1 : x ≤ 1 := by rw [hx_eq, div_le_one (by linarith)]; linarith
  rw [actionLikelihood_G_unif_false_true hx0 hx1, actionLikelihood_G_unif_false_false hx0 hx1, hx_eq]
  have h1R : 1 + R ≠ 0 := by linarith
  have hRne : R ≠ 0 := hR.ne'
  have h2R1 : 2 * R + 1 ≠ 0 := by linarith
  field_simp
  ring

lemma inv_odds_at_tau_le_three (q : ℕ → ℝ) {r t : ℕ}
    (ht : tau r (actionSeq G_unif q) = (t : ℕ∞)) :
    (oddsSeq G_unif q (t + 1))⁻¹ ≤ 3 := by
  have hat : actionSeq G_unif q t = false := action_false_of_tau_eq ht
  rw [uniform_odds_step_false q t hat]
  by_cases ht0 : t = 0
  · subst ht0; simp [oddsSeq]; norm_num
  · have hprev : actionSeq G_unif q (t - 1) = true :=
      prev_action_true_of_tau_eq ht (Nat.pos_of_ne_zero ht0)
    have hRt : oddsSeq G_unif q t = oddsSeq G_unif q (t - 1) + 2 := by
      have := uniform_odds_step_true q (t - 1) hprev
      rwa [show t - 1 + 1 = t by omega] at this
    have hRpos : 0 < oddsSeq G_unif q (t - 1) := oddsSeq_G_unif_pos q (t - 1)
    have hRt_gt : 2 < oddsSeq G_unif q t := by linarith
    have hinv_le : (oddsSeq G_unif q t)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; linarith
    linarith

lemma odds_at_sigma_gt_two (q : ℕ → ℝ) {r u : ℕ}
    (hu : sigma r (actionSeq G_unif q) = (u : ℕ∞)) :
    2 < oddsSeq G_unif q (u + 1) := by
  have hau : actionSeq G_unif q u = true := action_true_of_sigma_eq hu
  rw [uniform_odds_step_true q u hau]
  linarith [oddsSeq_G_unif_pos q u]

/-! ## Section 7: Part 1A — Inefficiency of `(F_in, G_unif)` -/

lemma condSignalLaw₁_F_in_half :
    condSignalLaw₁ F_in (Set.Iio (1 / 2 : ℝ)) = ENNReal.ofReal (9 / 32 : ℝ) := by
  rw [F_in, condSignalLaw₁_densityMeasure (by fun_prop) (fun q hq => by nlinarith [hq.1, hq.2]),
    densityMeasure_Iio (by fun_prop) (fun q hq => by
      have h1 : 0 ≤ 2 * q := by linarith [hq.1]
      have h2 : 0 ≤ (1 / 2 : ℝ) + 3 * q * (1 - q) := by nlinarith [hq.1, hq.2]
      exact mul_nonneg h1 h2) (by norm_num) (by norm_num)]
  have hfun : (fun q : ℝ => 2 * q * ((1 / 2 : ℝ) + 3 * q * (1 - q))) =
      fun q : ℝ => 0 + 1 * q + 6 * q ^ 2 + (-6) * q ^ 3 := by ext q; ring
  rw [hfun, integral_cubic_eq]
  norm_num

lemma condSignalLaw₀_F_in_le_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 4) :
    condSignalLaw₀ F_in (Set.Iio y) ≤ ENNReal.ofReal (2 * y) := by
  rw [F_in, condSignalLaw₀_densityMeasure (by fun_prop) (fun q hq => by nlinarith [hq.1, hq.2]),
    densityMeasure_Iio (by fun_prop) (fun q hq => by
      have h1 : 0 ≤ 2 * (1 - q) := by linarith [hq.2]
      have h2 : 0 ≤ (1 / 2 : ℝ) + 3 * q * (1 - q) := by nlinarith [hq.1, hq.2]
      exact mul_nonneg h1 h2) hy0 (by linarith)]
  have hfun : (fun q : ℝ => 2 * (1 - q) * ((1 / 2 : ℝ) + 3 * q * (1 - q))) =
      fun q : ℝ => 1 + 5 * q + (-12) * q ^ 2 + 6 * q ^ 3 := by ext q; ring
  rw [hfun, integral_cubic_eq]
  apply ENNReal.ofReal_le_ofReal
  have hident : 2 * y - (1 * (y - 0) + 5 * (y ^ 2 - 0 ^ 2) / 2 +
      (-12) * (y ^ 3 - 0 ^ 3) / 3 + 6 * (y ^ 4 - 0 ^ 4) / 4) =
      y * (1 - 5 / 2 * y) + y ^ 3 * (4 - 3 / 2 * y) := by ring
  have hge : 0 ≤ y * (1 - 5 / 2 * y) + y ^ 3 * (4 - 3 / 2 * y) := by
    have h1 : 0 ≤ 1 - 5 / 2 * y := by linarith
    have h2 : 0 ≤ 4 - 3 / 2 * y := by linarith
    have h3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    nlinarith
  linarith

lemma prod_range_telescoping_in (N : ℕ) :
    ∏ k ∈ Finset.range N, (((k : ℝ) + 1) / ((k : ℝ) + 2)) = 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.prod_range_succ, ih]
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

lemma all_false_eq_pi (N : ℕ) :
    {q : ℕ → ℝ | ∀ k ∈ Finset.range (N + 1), actionSeq G_unif q k = false} =
      Set.pi (Finset.range (N + 1) : Set ℕ)
        (fun k => Set.Iio (1 - 1 / (2 * (k : ℝ) + 2))) := by
  have hS : ∀ (q : ℕ → ℝ) (k : ℕ),
      (∀ j < k, actionSeq G_unif q j = false) →
      (oddsSeq G_unif q k)⁻¹ = 2 * (k : ℝ) + 1 := by
    intro q k
    induction k with
    | zero => intro _; simp [oddsSeq]
    | succ k ih =>
        intro hall
        rw [uniform_odds_step_false q k (hall k (Nat.lt_succ_self k)),
          ih (fun j hj => hall j (Nat.lt_succ_of_lt hj))]
        push_cast; ring
  have hthresh : ∀ (q : ℕ → ℝ) (k : ℕ),
      (∀ j < k, actionSeq G_unif q j = false) →
      1 - publicBelief G_unif q k = 1 - 1 / (2 * (k : ℝ) + 2) := by
    intro q k hall
    have hR : 0 < oddsSeq G_unif q k := oddsSeq_G_unif_pos q k
    have hinv : (oddsSeq G_unif q k)⁻¹ = 2 * (k : ℝ) + 1 := hS q k hall
    have h2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    simp only [publicBelief]
    have hReq : oddsSeq G_unif q k = (2 * (k : ℝ) + 1)⁻¹ := by
      rw [← hinv, inv_inv]
    rw [hReq]
    have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  ext q
  simp only [Set.mem_ofPred_eq, Finset.mem_range, Set.mem_pi, Finset.mem_coe, Set.mem_Iio]
  constructor
  · intro hall k hk
    have hact := hall k hk
    have hth := hthresh q k (fun j hj => hall j (by omega))
    unfold actionSeq decideAction at hact
    rw [hth] at hact
    by_contra hge
    push Not at hge
    simp only [hge, ↓reduceIte, Bool.true_eq_false] at hact
  · intro hpi k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        have hth := hthresh q k (fun j hj => ih j hj (by omega))
        unfold actionSeq decideAction
        rw [hth]
        have hlt : q k < 1 - 1 / (2 * (k : ℝ) + 2) := hpi k hk
        have hnot : ¬ (1 - 1 / (2 * (k : ℝ) + 2) ≤ q k) := not_le_of_gt hlt
        simp only [hnot, ↓reduceIte]

lemma prob_action_false_F_in_ge (N : ℕ) :
    ENNReal.ofReal (9 / 32 * (1 / ((N : ℝ) + 1))) ≤
      signalLaw₁ F_in {q | actionSeq G_unif q N = false} := by
  have := isProbabilityMeasure_condSignalLaw₁ isSymmetricAtomlessLaw_F_in
  have := isProbabilityMeasure_condSignalLaw₀ isSymmetricAtomlessLaw_F_in
  have hsub : {q : ℕ → ℝ | ∀ k ∈ Finset.range (N + 1), actionSeq G_unif q k = false} ⊆
      {q | actionSeq G_unif q N = false} :=
    fun q hq => hq N (Finset.mem_range.mpr (Nat.lt_succ_self N))
  refine le_trans ?_ (measure_mono hsub)
  rw [all_false_eq_pi N, signalLaw₁, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iio),
    Finset.prod_range_succ']
  have h0 : condSignalLaw₁ F_in (Set.Iio (1 - 1 / (2 * ((0 : ℕ) : ℝ) + 2))) =
      ENNReal.ofReal (9 / 32 : ℝ) := by
    have : (1 : ℝ) - 1 / (2 * ((0 : ℕ) : ℝ) + 2) = 1 / 2 := by norm_num
    rw [this, condSignalLaw₁_F_in_half]
  rw [h0, mul_comm]
  have hprod_ge : ENNReal.ofReal (1 / ((N : ℝ) + 1)) ≤
      ∏ k ∈ Finset.range N,
        condSignalLaw₁ F_in (Set.Iio (1 - 1 / (2 * (((k + 1 : ℕ) : ℝ)) + 2))) := by
    rw [← prod_range_telescoping_in N,
      ENNReal.ofReal_prod_of_nonneg (fun k _ => by positivity)]
    refine Finset.prod_le_prod fun k _ => ?_
    set y : ℝ := 1 / (2 * (((k + 1 : ℕ) : ℝ)) + 2)
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 / 4 := by
      change 1 / (2 * (((k + 1 : ℕ) : ℝ)) + 2) ≤ 1 / 4
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast; linarith
    rw [condSignalLaw₁_Iio_one_sub isSymmetricAtomlessLaw_F_in y]
    have hJ : condSignalLaw₀ F_in (Set.Iio y) ≤ ENNReal.ofReal (2 * y) :=
      condSignalLaw₀_F_in_le_two_mul hy0 hy1
    have hstep : 1 - ENNReal.ofReal (2 * y) ≤ 1 - condSignalLaw₀ F_in (Set.Iio y) :=
      tsub_le_tsub_left hJ 1
    refine le_trans ?_ hstep
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    change ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ 1 - 2 * (1 / (2 * (((k + 1 : ℕ) : ℝ)) + 2))
    push_cast
    have h1 : (k : ℝ) + 2 ≠ 0 := by positivity
    have h2 : 2 * ((k : ℝ) + 1) + 2 ≠ 0 := by positivity
    rw [le_iff_eq_or_lt]; left
    field_simp
    ring
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1))]
  gcongr

theorem expectedWrongActions_F_in_eq_top : expectedWrongActions F_in G_unif = ⊤ := by
  have := isProbabilityMeasure_condSignalLaw₁ isSymmetricAtomlessLaw_F_in
  rw [state_symmetry_reduction isSymmetricAtomlessLaw_F_in isSymmetricAtomlessLaw_G_unif
    (fun a θ _ hx => actionLikelihood_G_unif_pos a θ hx)]
  have hmeas : ∀ n : ℕ, MeasurableSet {q | actionSeq G_unif q n = false} := fun n =>
    measurable_actionSeq isSymmetricAtomlessLaw_G_unif n (measurableSet_singleton false)
  rw [lintegral_tsum (fun n => (Measurable.ite (hmeas n) measurable_const measurable_const).aemeasurable)]
  have hterm : ∀ n : ℕ,
      ∫⁻ q, (if actionSeq G_unif q n = false then (1 : ℝ≥0∞) else 0) ∂(signalLaw₁ F_in) =
        signalLaw₁ F_in {q | actionSeq G_unif q n = false} := fun n => by
    have hind : (fun q => if actionSeq G_unif q n = false then (1 : ℝ≥0∞) else 0) =
        Set.indicator {q | actionSeq G_unif q n = false} (fun _ => 1) := by
      ext q; simp [Set.indicator]
    rw [hind, lintegral_indicator (hmeas n), lintegral_const, Measure.restrict_apply .univ,
      Set.univ_inter, one_mul]
  simp_rw [hterm]
  rw [eq_top_iff]
  have hdiv : ∑' N : ℕ, ENNReal.ofReal (9 / 32 * (1 / ((N : ℝ) + 1))) = ⊤ := by
    have hblock : ∀ m : ℕ, (m : ℝ) / 2 ≤
        ∑ k ∈ Finset.range (2 ^ m), (1 / ((k : ℝ) + 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
          rw [hpow, Finset.sum_range_add]
          have htail : (1 / 2 : ℝ) ≤
              ∑ j ∈ Finset.range (2 ^ m), (1 / (((2 ^ m + j : ℕ) : ℝ) + 1)) := by
            calc (1 / 2 : ℝ)
                = ∑ _ ∈ Finset.range (2 ^ m), (1 / (2 * ((2 ^ m : ℕ) : ℝ))) := by
                    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                    have hpos : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
                    field_simp
              _ ≤ ∑ j ∈ Finset.range (2 ^ m), (1 / (((2 ^ m + j : ℕ) : ℝ) + 1)) := by
                    refine Finset.sum_le_sum fun j hj => ?_
                    have hj' : j < 2 ^ m := Finset.mem_range.mp hj
                    have hle : (((2 ^ m + j : ℕ) : ℝ) + 1) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
                      have : 2 ^ m + j + 1 ≤ 2 * 2 ^ m := by omega
                      exact_mod_cast this
                    exact one_div_le_one_div_of_le (by positivity) hle
          push_cast at htail ⊢
          linarith
    rw [eq_top_iff]
    by_contra hlt
    push Not at hlt
    set S := ∑' N : ℕ, ENNReal.ofReal (9 / 32 * (1 / ((N : ℝ) + 1)))
    have hSne : S ≠ ⊤ := ne_of_lt hlt
    obtain ⟨m, hm⟩ := exists_nat_gt (64 / 9 * S.toReal)
    have hsum_le : ENNReal.ofReal (9 / 32 * ((m : ℝ) / 2)) ≤ S := by
      calc ENNReal.ofReal (9 / 32 * ((m : ℝ) / 2))
          ≤ ENNReal.ofReal (9 / 32 * ∑ k ∈ Finset.range (2 ^ m), (1 / ((k : ℝ) + 1))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hblock m) (by norm_num))
        _ = ENNReal.ofReal (∑ k ∈ Finset.range (2 ^ m), (9 / 32 * (1 / ((k : ℝ) + 1)))) := by
            rw [Finset.mul_sum]
        _ = ∑ k ∈ Finset.range (2 ^ m), ENNReal.ofReal (9 / 32 * (1 / ((k : ℝ) + 1))) :=
            ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)
        _ ≤ S := sum_le_tsum (Finset.range (2 ^ m))
    have hreal := ENNReal.toReal_mono hSne hsum_le
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    linarith
  rw [← hdiv]
  exact tsum_le_tsum prob_action_false_F_in_ge

theorem not_isEfficient_F_in : ¬ IsEfficient F_in G_unif := by
  unfold IsEfficient
  rw [expectedWrongActions_F_in_eq_top]
  exact lt_irrefl ⊤

/-! ## Section 8: Part 1B — Efficiency of `(F_eff, G_unif)` -/

lemma condSignalLaw₀_F_eff_ge_bound {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ENNReal.ofReal (6 * y * (1 - 3 * y)) ≤ condSignalLaw₀ F_eff (Set.Iio y) := by
  rw [F_eff, condSignalLaw₀_densityMeasure (by fun_prop)
    (fun q hq => by
      have h1 : 0 ≤ q ^ 5 := pow_nonneg hq.1 5
      have h2 : 0 ≤ (1 - q) ^ 5 := pow_nonneg (by linarith [hq.2]) 5
      linarith),
    densityMeasure_Iio (by fun_prop)
      (fun q hq => by
        have h1 : 0 ≤ 2 * (1 - q) := by linarith [hq.2]
        have h2 : 0 ≤ 3 * (q ^ 5 + (1 - q) ^ 5) := by
          have ha : 0 ≤ q ^ 5 := pow_nonneg hq.1 5
          have hb : 0 ≤ (1 - q) ^ 5 := pow_nonneg (by linarith [hq.2]) 5
          linarith
        exact mul_nonneg h1 h2) hy0 hy1]
  apply ENNReal.ofReal_le_ofReal
  have hmono : ∫ q in (0 : ℝ)..y, 6 * (1 - q) ^ 6 ≤
      ∫ q in (0 : ℝ)..y, 2 * (1 - q) * (3 * (q ^ 5 + (1 - q) ^ 5)) := by
    refine intervalIntegral.integral_mono_on hy0
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun q hq => ?_
    have hq5 : 0 ≤ q ^ 5 := pow_nonneg hq.1 5
    have h1q : 0 ≤ 1 - q := by linarith [hq.2, hy1]
    have hdiff : 2 * (1 - q) * (3 * (q ^ 5 + (1 - q) ^ 5)) - 6 * (1 - q) ^ 6 =
        6 * (1 - q) * q ^ 5 := by ring
    nlinarith
  have hint : ∫ q in (0 : ℝ)..y, 6 * (1 - q) ^ 6 = 6 / 7 * (1 - (1 - y) ^ 7) := by
    rw [intervalIntegral.integral_const_mul, integral_one_sub_pow_eq]
    ring
  have hpoly : 6 * y * (1 - 3 * y) ≤ 6 / 7 * (1 - (1 - y) ^ 7) := by
    have hident : 6 / 7 * (1 - (1 - y) ^ 7) - 6 * y * (1 - 3 * y) =
        30 * y ^ 3 * (1 - y) + 6 * y ^ 5 * (3 - y) + 6 / 7 * y ^ 7 := by ring
    have h1 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    have h2 : 0 ≤ y ^ 5 := pow_nonneg hy0 5
    have h3 : 0 ≤ y ^ 7 := pow_nonneg hy0 7
    have h4 : 0 ≤ 1 - y := by linarith
    have h5 : 0 ≤ 3 - y := by linarith
    nlinarith
  linarith

lemma condSignalLaw₁_F_eff_wrong_step_le (k : ℕ) :
    condSignalLaw₁ F_eff (Set.Iio (1 - 1 / (2 * ((k + 3 : ℕ) : ℝ) + 4))) ≤
      ENNReal.ofReal (((k : ℝ) + 3) / ((k : ℝ) + 5)) := by
  set y : ℝ := 1 / (2 * ((k + 3 : ℕ) : ℝ) + 4)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 10 := by
    change 1 / (2 * ((k + 3 : ℕ) : ℝ) + 4) ≤ 1 / 10
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast; linarith
  rw [condSignalLaw₁_Iio_one_sub isSymmetricAtomlessLaw_F_eff y]
  have hJ : ENNReal.ofReal (6 * y * (1 - 3 * y)) ≤ condSignalLaw₀ F_eff (Set.Iio y) :=
    condSignalLaw₀_F_eff_ge_bound hy0 (by linarith)
  refine le_trans (tsub_le_tsub_left hJ 1) ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by nlinarith)]
  apply ENNReal.ofReal_le_ofReal
  have hbound : 2 / ((k : ℝ) + 5) ≤ 6 * y * (1 - 3 * y) := by
    have h1 : 2 / 3 ≤ 1 - 3 * y := by linarith
    have h2 : 4 * y = 2 / ((k : ℝ) + 5) := by
      change 4 * (1 / (2 * ((k + 3 : ℕ) : ℝ) + 4)) = 2 / ((k : ℝ) + 5)
      push_cast
      have : 2 * ((k : ℝ) + 3) + 4 ≠ 0 := by positivity
      have : (k : ℝ) + 5 ≠ 0 := by positivity
      field_simp; ring
    nlinarith
  have hEq : 1 - 2 / ((k : ℝ) + 5) = ((k : ℝ) + 3) / ((k : ℝ) + 5) := by
    have : (k : ℝ) + 5 ≠ 0 := by positivity
    field_simp; ring
  linarith

lemma prod_range_telescoping_eff (n : ℕ) :
    ∏ k ∈ Finset.range n, (((k : ℝ) + 3) / ((k : ℝ) + 5)) =
      12 / (((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      have h1 : (n : ℝ) + 3 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 4 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 5 ≠ 0 := by positivity
      field_simp
      ring

lemma condSignalLaw₁_F_eff_le_three_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    condSignalLaw₁ F_eff (Set.Iio x) ≤ ENNReal.ofReal (3 * x ^ 2) := by
  rw [F_eff, condSignalLaw₁_densityMeasure (by fun_prop)
    (fun q hq => by
      have h1 : 0 ≤ q ^ 5 := pow_nonneg hq.1 5
      have h2 : 0 ≤ (1 - q) ^ 5 := pow_nonneg (by linarith [hq.2]) 5
      linarith),
    densityMeasure_Iio (by fun_prop)
      (fun q hq => by
        have h1 : 0 ≤ 2 * q := by linarith [hq.1]
        have h2 : 0 ≤ 3 * (q ^ 5 + (1 - q) ^ 5) := by
          have ha : 0 ≤ q ^ 5 := pow_nonneg hq.1 5
          have hb : 0 ≤ (1 - q) ^ 5 := pow_nonneg (by linarith [hq.2]) 5
          linarith
        exact mul_nonneg h1 h2) hx0 hx1]
  apply ENNReal.ofReal_le_ofReal
  have hmono : ∫ q in (0 : ℝ)..x, 2 * q * (3 * (q ^ 5 + (1 - q) ^ 5)) ≤
      ∫ q in (0 : ℝ)..x, 6 * q := by
    refine intervalIntegral.integral_mono_on hx0
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun q hq => ?_
    have hq0 : 0 ≤ q := hq.1
    have hq1 : q ≤ 1 := le_trans hq.2 hx1
    have hp1 : q ^ 5 ≤ q := pow_five_le_self_of_mem_Icc hq0 hq1
    have hp2 : (1 - q) ^ 5 ≤ 1 - q := pow_five_le_self_of_mem_Icc (by linarith) (by linarith)
    nlinarith
  have hint : ∫ q in (0 : ℝ)..x, 6 * q = 3 * x ^ 2 := by
    have hfun : (fun q : ℝ => 6 * q) = fun q : ℝ => 0 + 6 * q + 0 * q ^ 2 + 0 * q ^ 3 := by
      ext q; ring
    rw [hfun, integral_cubic_eq]
    ring
  linarith

/-! ### Finite telescoping sums for Part 1B -/

lemma sum_range_wrong_run_tail (K : ℕ) :
    ∑ m ∈ Finset.range K, (12 / ((((m : ℝ) + 4) * ((m : ℝ) + 5)))) =
      3 - 12 / ((K : ℝ) + 4) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (K : ℝ) + 4 ≠ 0 := by positivity
      have h2 : (K : ℝ) + 5 ≠ 0 := by positivity
      field_simp
      ring

lemma tsum_wrong_run_tail_le_three :
    ∑' m : ℕ, ENNReal.ofReal (12 / ((((m : ℝ) + 4) * ((m : ℝ) + 5)))) ≤ 3 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun K => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity), sum_range_wrong_run_tail K]
  calc ENNReal.ofReal (3 - 12 / ((K : ℝ) + 4))
      ≤ ENNReal.ofReal 3 := ENNReal.ofReal_le_ofReal (by
        have : 0 ≤ 12 / ((K : ℝ) + 4) := by positivity
        linarith)
    _ = 3 := by simp

lemma sum_range_odd_telescoping (K : ℕ) :
    ∑ j ∈ Finset.range K, (3 / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5))) =
      1 / 2 - 3 / (2 * (2 * (K : ℝ) + 3)) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : 2 * (K : ℝ) + 3 ≠ 0 := by positivity
      have h2 : 2 * (K : ℝ) + 5 ≠ 0 := by positivity
      field_simp
      ring

lemma tsum_odd_sq_le_five_sixths :
    ∑' k : ℕ, ENNReal.ofReal (3 / (2 * (k : ℝ) + 3) ^ 2) ≤ ENNReal.ofReal (5 / 6 : ℝ) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun K => ?_
  cases K with
  | zero => simp
  | succ K =>
      rw [Finset.sum_range_succ',
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h0 : 3 / (2 * ((0 : ℕ) : ℝ) + 3) ^ 2 = 1 / 3 := by norm_num
      rw [h0]
      have hle : ∑ j ∈ Finset.range K, (3 / (2 * (((j + 1 : ℕ) : ℝ)) + 3) ^ 2) ≤
          ∑ j ∈ Finset.range K, (3 / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        push_cast
        have hpos1 : 0 < (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) := by positivity
        have hpos2 : 0 < (2 * ((j : ℝ) + 1) + 3) ^ 2 := by positivity
        rw [div_le_div_iff₀ hpos2 hpos1]
        nlinarith
      rw [sum_range_odd_telescoping K] at hle
      have hpos : 0 ≤ 3 / (2 * (2 * (K : ℝ) + 3)) := by positivity
      linarith

lemma sum_range_geom_five_sixths (K : ℕ) :
    ∑ r ∈ Finset.range K, (7 : ℝ) * (5 / 6 : ℝ) ^ r = 42 * (1 - (5 / 6 : ℝ) ^ K) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      ring

lemma tsum_geom_le_forty_two :
    ∑' r : ℕ, ENNReal.ofReal (7 * (5 / 6 : ℝ) ^ r) ≤ 42 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun K => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => by positivity), sum_range_geom_five_sixths K]
  calc ENNReal.ofReal (42 * (1 - (5 / 6 : ℝ) ^ K))
      ≤ ENNReal.ofReal 42 := ENNReal.ofReal_le_ofReal (by
        have : 0 ≤ (5 / 6 : ℝ) ^ K := by positivity
        linarith)
    _ = 42 := by simp

/-! ### Step 1: Uniform wrong-run length bound -/

lemma prob_wrong_run_tail_le (r t m : ℕ) (hm : 4 ≤ m) :
    signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞) ∧
        ((t + m : ℕ) : ℕ∞) < sigma r (actionSeq G_unif q)} ≤
      ENNReal.ofReal (12 / ((m : ℝ) * ((m : ℝ) + 1))) *
        signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} := by
  have := isProbabilityMeasure_condSignalLaw₁ isSymmetricAtomlessLaw_F_eff
  have := isProbabilityMeasure_condSignalLaw₀ isSymmetricAtomlessLaw_F_eff
  let u : Finset ℕ := Finset.Ico (t + 4) (t + 1 + m)
  let T : ℕ → Set ℝ := fun i => Set.Iio (1 - 1 / (2 * ((i - (t + 1) : ℕ) : ℝ) + 4))
  have hsub : {q | tau r (actionSeq G_unif q) = (t : ℕ∞) ∧
      ((t + m : ℕ) : ℕ∞) < sigma r (actionSeq G_unif q)} ⊆
      {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} ∩ Set.pi (u : Set ℕ) T := by
    rintro q ⟨ht, hsig⟩
    refine ⟨ht, fun i hi => ?_⟩
    simp only [Finset.mem_coe, u, Finset.mem_Ico] at hi
    set j := i - (t + 1)
    have hj_lt : j < m := by omega
    have hi_eq : t + 1 + j = i := by omega
    have hall_false : ∀ l < m, actionSeq G_unif q (t + 1 + l) = false := fun l hl => by
      have hlt : ((t + (1 + l) : ℕ) : ℕ∞) < sigma r (actionSeq G_unif q) :=
        lt_of_le_of_lt (by norm_cast; omega) hsig
      have := action_false_of_in_run ht hlt
      rwa [show t + (1 + l) = t + 1 + l by omega] at this
    have hS_le : ∀ l ≤ m, (oddsSeq G_unif q (t + 1 + l))⁻¹ ≤ 3 + 2 * (l : ℝ) := by
      intro l hl
      induction l with
      | zero =>
          simpa using inv_odds_at_tau_le_three q ht
      | succ l ihl =>
          have h1 : t + 1 + (l + 1) = (t + 1 + l) + 1 := by omega
          rw [h1, uniform_odds_step_false q (t + 1 + l) (hall_false l (by omega))]
          have := ihl (by omega)
          push_cast; linarith
    have hSj : (oddsSeq G_unif q (t + 1 + j))⁻¹ ≤ 3 + 2 * (j : ℝ) := hS_le j (le_of_lt hj_lt)
    have hRpos : 0 < oddsSeq G_unif q (t + 1 + j) := oddsSeq_G_unif_pos q (t + 1 + j)
    have hth_le : 1 - publicBelief G_unif q (t + 1 + j) ≤ 1 - 1 / (2 * (j : ℝ) + 4) := by
      simp only [publicBelief]
      have hpb : 1 / (2 * (j : ℝ) + 4) ≤ oddsSeq G_unif q (t + 1 + j) / (1 + oddsSeq G_unif q (t + 1 + j)) := by
        have h1 : 0 < 2 * (j : ℝ) + 4 := by positivity
        have h2 : 0 < 1 + oddsSeq G_unif q (t + 1 + j) := by linarith
        rw [div_le_div_iff₀ h1 h2]
        have hinv_mul : oddsSeq G_unif q (t + 1 + j) * (oddsSeq G_unif q (t + 1 + j))⁻¹ = 1 :=
          mul_inv_cancel₀ hRpos.ne'
        nlinarith
      linarith
    have hact_j : actionSeq G_unif q (t + 1 + j) = false := hall_false j hj_lt
    unfold actionSeq decideAction at hact_j
    have hlt_q : q (t + 1 + j) < 1 - publicBelief G_unif q (t + 1 + j) := by
      by_contra hge
      push Not at hge
      simp [hge] at hact_j
    change q i < 1 - 1 / (2 * ((j : ℕ) : ℝ) + 4)
    rw [← hi_eq]
    exact lt_of_lt_of_le hlt_q hth_le
  refine le_trans (measure_mono hsub) ?_
  rw [signalLaw₁,
    infinitePi_inter_dependsOnBefore_pi
      (measurableSet_tau_eq isSymmetricAtomlessLaw_G_unif r t)
      (dependsOnBefore_tau_eq isSymmetricAtomlessLaw_G_unif r t)
      (fun i hi => by simp only [u, Finset.mem_Ico] at hi; omega)
      (fun _ _ => measurableSet_Iio),
    mul_comm]
  gcongr
  have hprod_eq : ∏ i ∈ u, condSignalLaw₁ F_eff (T i) =
      ∏ k ∈ Finset.range (m - 3),
        condSignalLaw₁ F_eff (Set.Iio (1 - 1 / (2 * ((k + 3 : ℕ) : ℝ) + 4))) := by
    refine Finset.prod_nbij' (fun i => i - (t + 4)) (fun k => t + 4 + k) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [u, Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [u, Finset.mem_Ico]; omega
    · intro i hi; simp only [u, Finset.mem_Ico] at hi; omega
    · intro k _; omega
    · intro i hi
      simp only [u, Finset.mem_Ico] at hi
      have : i - (t + 1) = i - (t + 4) + 3 := by omega
      simp only [T, this]
  rw [hprod_eq]
  have htel : 12 / ((m : ℝ) * ((m : ℝ) + 1)) =
      ∏ k ∈ Finset.range (m - 3), (((k : ℝ) + 3) / ((k : ℝ) + 5)) := by
    rw [prod_range_telescoping_eff (m - 3)]
    have hm3 : ((m - 3 : ℕ) : ℝ) + 3 = (m : ℝ) := by
      have : m - 3 + 3 = m := by omega
      exact_mod_cast this
    have hm4 : ((m - 3 : ℕ) : ℝ) + 4 = (m : ℝ) + 1 := by
      have : m - 3 + 4 = m + 1 := by omega
      exact_mod_cast this
    rw [hm3, hm4]
  rw [htel, ENNReal.ofReal_prod_of_nonneg (fun k _ => by positivity)]
  exact Finset.prod_le_prod fun k _ => condSignalLaw₁_F_eff_wrong_step_le k

lemma prob_sigma_eq_top_of_tau_eq (r t : ℕ) :
    signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞) ∧
      sigma r (actionSeq G_unif q) = ⊤} = 0 := by
  have := isProbabilityMeasure_signalLaw₁ isSymmetricAtomlessLaw_F_eff
  set c := signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞) ∧
      sigma r (actionSeq G_unif q) = ⊤}
  have hle : ∀ m : ℕ, 4 ≤ m → c ≤ ENNReal.ofReal (12 / ((m : ℝ) * ((m : ℝ) + 1))) := fun m hm => by
    have hsub : {q | tau r (actionSeq G_unif q) = (t : ℕ∞) ∧ sigma r (actionSeq G_unif q) = ⊤} ⊆
        {q | tau r (actionSeq G_unif q) = (t : ℕ∞) ∧ ((t + m : ℕ) : ℕ∞) < sigma r (actionSeq G_unif q)} := by
      rintro q ⟨ht, htop⟩; exact ⟨ht, by rw [htop]; simp⟩
    calc c ≤ signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞) ∧
              ((t + m : ℕ) : ℕ∞) < sigma r (actionSeq G_unif q)} := measure_mono hsub
      _ ≤ ENNReal.ofReal (12 / ((m : ℝ) * ((m : ℝ) + 1))) *
            signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} :=
          prob_wrong_run_tail_le r t m hm
      _ ≤ ENNReal.ofReal (12 / ((m : ℝ) * ((m : ℝ) + 1))) * 1 := by
          gcongr; exact prob_le_one
      _ = ENNReal.ofReal (12 / ((m : ℝ) * ((m : ℝ) + 1))) := mul_one _
  have hc_ne_top : c ≠ ⊤ := measure_ne_top _ _
  by_contra hc_ne0
  have hpos : 0 < c.toReal := ENNReal.toReal_pos hc_ne0 hc_ne_top
  obtain ⟨m, hm⟩ := exists_nat_gt (12 / c.toReal)
  set M := max m 4
  have hM4 : 4 ≤ M := le_max_right m 4
  have hMle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle M hM4)
  rw [ENNReal.toReal_ofReal (by positivity)] at hMle
  have hMgt : 12 / c.toReal < (M : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 4)
  have h12 : 12 < (M : ℝ) * c.toReal := (div_lt_iff₀ hpos).mp hMgt
  have hMpos : 0 < (M : ℝ) := by positivity
  have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
  have hle2 : c.toReal * ((M : ℝ) * ((M : ℝ) + 1)) ≤ 12 :=
    (le_div_iff₀ (by positivity)).mp hMle
  nlinarith

lemma prob_sigma_lt_top_eq_prob_tau_lt_top (r : ℕ) :
    signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) < ⊤} =
      signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) < ⊤} := by
  have hsub : {q | sigma r (actionSeq G_unif q) < ⊤} ⊆
      {q | tau r (actionSeq G_unif q) < ⊤} := fun q hq =>
    lt_of_le_of_lt (le_trans le_self_add (tau_add_one_le_sigma r _)) hq
  have hdiff : {q | tau r (actionSeq G_unif q) < ⊤} \ {q | sigma r (actionSeq G_unif q) < ⊤} =
      ⋃ t : ℕ, {q | tau r (actionSeq G_unif q) = (t : ℕ∞) ∧ sigma r (actionSeq G_unif q) = ⊤} := by
    ext q
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt, top_le_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨ht, hsig⟩
      cases h : tau r (actionSeq G_unif q) with
      | top => rw [h] at ht; exact absurd ht (lt_irrefl _)
      | coe t => exact ⟨t, rfl, hsig⟩
    · rintro ⟨t, ht, hsig⟩
      exact ⟨by rw [ht]; simp, hsig⟩
  have hnull : signalLaw₁ F_eff ({q | tau r (actionSeq G_unif q) < ⊤} \
      {q | sigma r (actionSeq G_unif q) < ⊤}) = 0 := by
    rw [hdiff]
    exact measure_iUnion_null (prob_sigma_eq_top_of_tau_eq r)
  refine le_antisymm (measure_mono hsub) ?_
  have hcov : {q | tau r (actionSeq G_unif q) < ⊤} ⊆
      {q | sigma r (actionSeq G_unif q) < ⊤} ∪
        ({q | tau r (actionSeq G_unif q) < ⊤} \ {q | sigma r (actionSeq G_unif q) < ⊤}) := by
    intro q hq; by_cases h : q ∈ {q | sigma r (actionSeq G_unif q) < ⊤} <;> simp [hq, h]
  calc signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) < ⊤}
      ≤ signalLaw₁ F_eff ({q | sigma r (actionSeq G_unif q) < ⊤} ∪
          ({q | tau r (actionSeq G_unif q) < ⊤} \ {q | sigma r (actionSeq G_unif q) < ⊤})) :=
        measure_mono hcov
    _ ≤ signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) < ⊤} +
        signalLaw₁ F_eff ({q | tau r (actionSeq G_unif q) < ⊤} \
          {q | sigma r (actionSeq G_unif q) < ⊤}) := measure_union_le _ _
    _ = signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) < ⊤} := by rw [hnull, add_zero]

lemma lintegral_runLen_F_eff_le (r : ℕ) :
    ∫⁻ q, runLen r (actionSeq G_unif q) ∂(signalLaw₁ F_eff) ≤
      7 * signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) < ⊤} := by
  have hdisj : Pairwise (Function.onFun Disjoint fun t : ℕ => {q | tau r (actionSeq G_unif q) = (t : ℕ∞)}) := by
    intro t₁ t₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro q h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact hne (by exact_mod_cast h2)
  have hunion : {q | tau r (actionSeq G_unif q) < ⊤} =
      ⋃ t : ℕ, {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    cases h : tau r (actionSeq G_unif q) with
    | top => simp
    | coe t => exact ⟨fun _ => ⟨t, rfl⟩, fun _ => by simp⟩
  have hzero_top : ∀ q ∉ {q | tau r (actionSeq G_unif q) < ⊤},
      runLen r (actionSeq G_unif q) = 0 := fun q hq => by
    have htop : tau r (actionSeq G_unif q) = ⊤ := by
      simp only [Set.mem_ofPred_eq, not_lt, top_le_iff] at hq; exact hq
    simp [runLen, htop]
  have hmeas_lt : MeasurableSet {q | tau r (actionSeq G_unif q) < ⊤} := by
    rw [hunion]
    exact MeasurableSet.iUnion fun t => measurableSet_tau_eq isSymmetricAtomlessLaw_G_unif r t
  have hl_eq : ∫⁻ q, runLen r (actionSeq G_unif q) ∂(signalLaw₁ F_eff) =
      ∫⁻ q in {q | tau r (actionSeq G_unif q) < ⊤}, runLen r (actionSeq G_unif q) ∂(signalLaw₁ F_eff) := by
    rw [← lintegral_indicator hmeas_lt]
    congr 1 with q
    by_cases hq : q ∈ {q | tau r (actionSeq G_unif q) < ⊤}
    · simp [Set.indicator, hq]
    · simp [Set.indicator, hq, hzero_top q hq]
  rw [hl_eq, hunion,
    lintegral_iUnion (fun t => measurableSet_tau_eq isSymmetricAtomlessLaw_G_unif r t) hdisj,
    measure_iUnion hdisj (fun t => measurableSet_tau_eq isSymmetricAtomlessLaw_G_unif r t),
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun t => ?_
  have hset_eq : ∫⁻ q in {q | tau r (actionSeq G_unif q) = (t : ℕ∞)},
      runLen r (actionSeq G_unif q) ∂(signalLaw₁ F_eff) =
      ∑' m : ℕ, signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞) ∧
        ((t + m : ℕ) : ℕ∞) < sigma r (actionSeq G_unif q)} := by
    unfold runLen
    rw [lintegral_tsum (fun m =>
      (Measurable.ite (measurableSet_tau_add_lt_sigma isSymmetricAtomlessLaw_G_unif r m)
        measurable_const measurable_const).aemeasurable)]
    congr 1 with m
    have hmeas2 := measurableSet_tau_add_lt_sigma isSymmetricAtomlessLaw_G_unif r m
    have hind : (fun q => if tau r (actionSeq G_unif q) + (m : ℕ∞) < sigma r (actionSeq G_unif q)
        then (1 : ℝ≥0∞) else 0) =
        Set.indicator {q | tau r (actionSeq G_unif q) + (m : ℕ∞) < sigma r (actionSeq G_unif q)}
          (fun _ => 1) := by
      ext q; simp [Set.indicator]
    rw [hind, lintegral_indicator hmeas2, lintegral_const,
      Measure.restrict_restrict hmeas2, Measure.restrict_apply .univ, Set.univ_inter, one_mul]
    congr 1
    ext q
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hlt, ht⟩; refine ⟨ht, ?_⟩; rw [ht] at hlt; exact_mod_cast hlt
    · rintro ⟨ht, hlt⟩; refine ⟨?_, ht⟩; rw [ht]; exact_mod_cast hlt
  rw [hset_eq]
  let f : ℕ → ℝ≥0∞ := fun m => signalLaw₁ F_eff
    {q | tau r (actionSeq G_unif q) = (t : ℕ∞) ∧ ((t + m : ℕ) : ℕ∞) < sigma r (actionSeq G_unif q)}
  have hsplit : ∑' m : ℕ, f m = (∑ m ∈ Finset.range 4, f m) + ∑' m : ℕ, f (m + 4) := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun N => le_iSup_of_le N ?_
      calc ∑ m ∈ Finset.range N, f m
          ≤ ∑ m ∈ Finset.range (4 + N), f m :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        _ = (∑ m ∈ Finset.range 4, f m) + ∑ m ∈ Finset.range N, f (4 + m) :=
            Finset.sum_range_add f 4 N
        _ = (∑ m ∈ Finset.range 4, f m) + ∑ m ∈ Finset.range N, f (m + 4) := by
            congr 1; exact Finset.sum_congr rfl fun m _ => by rw [add_comm]
    · refine iSup_le fun N => le_iSup_of_le (4 + N) ?_
      rw [Finset.sum_range_add]
      exact le_of_eq (by congr 1; exact Finset.sum_congr rfl fun m _ => by rw [add_comm])
  change ∑' m : ℕ, f m ≤ _
  rw [hsplit]
  have hhead : ∑ m ∈ Finset.range 4, f m ≤ 4 * signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} := by
    calc ∑ m ∈ Finset.range 4, f m
        ≤ ∑ _ ∈ Finset.range 4, signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} :=
          Finset.sum_le_sum fun m _ => measure_mono (fun q hq => hq.1)
      _ = 4 * signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} := by simp
  have htail : ∑' m : ℕ, f (m + 4) ≤ 3 * signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} := by
    calc ∑' m : ℕ, f (m + 4)
        ≤ ∑' m : ℕ, ENNReal.ofReal (12 / ((((m : ℝ) + 4) * ((m : ℝ) + 5)))) *
            signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} := by
          refine tsum_le_tsum fun m => ?_
          have h := prob_wrong_run_tail_le r t (m + 4) (by omega)
          convert h using 3
          push_cast; ring
      _ = (∑' m : ℕ, ENNReal.ofReal (12 / ((((m : ℝ) + 4) * ((m : ℝ) + 5))))) *
            signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} := by
          rw [ENNReal.tsum_mul_right]
      _ ≤ 3 * signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} := by
          gcongr; exact tsum_wrong_run_tail_le_three
  calc (∑ m ∈ Finset.range 4, f m) + ∑' m : ℕ, f (m + 4)
      ≤ 4 * signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} +
        3 * signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} := add_le_add hhead htail
    _ = 7 * signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) = (t : ℕ∞)} := by
        rw [← add_mul]; norm_num

/-! ### Step 2: Uniform bound on starting another wrong run -/

lemma prob_tau_succ_of_sigma_eq_le (r u : ℕ) :
    signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) = (u : ℕ∞) ∧
        tau (r + 1) (actionSeq G_unif q) < ⊤} ≤
      ENNReal.ofReal (5 / 6 : ℝ) *
        signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) = (u : ℕ∞)} := by
  have := isProbabilityMeasure_condSignalLaw₁ isSymmetricAtomlessLaw_F_eff
  have hsub : {q | sigma r (actionSeq G_unif q) = (u : ℕ∞) ∧
      tau (r + 1) (actionSeq G_unif q) < ⊤} ⊆
      ⋃ k : ℕ, ({q | sigma r (actionSeq G_unif q) = (u : ℕ∞)} ∩
        Set.pi ({u + k + 1} : Finset ℕ) (fun _ => Set.Iio (1 / (2 * (k : ℝ) + 3)))) := by
    rintro q ⟨hsig, htau_lt⟩
    cases ht : tau (r + 1) (actionSeq G_unif q) with
    | top => rw [ht] at htau_lt; exact absurd htau_lt (lt_irrefl _)
    | coe t' =>
        obtain ⟨u', hu't, hsig', hat', htrue⟩ := tau_succ_eq_coe_iff.mp ht
        have hu_eq : u' = u := by rw [hsig] at hsig'; exact_mod_cast hsig'.symm
        subst u'
        refine Set.mem_iUnion.mpr ⟨t' - u - 1, hsig, ?_⟩
        simp only [Finset.coe_singleton, Set.singleton_pi, Set.mem_preimage, Set.mem_Iio]
        set k := t' - u - 1
        have ht'_eq : u + k + 1 = t' := by omega
        have hR_gt : ∀ i ≤ k, 2 + 2 * (i : ℝ) < oddsSeq G_unif q (u + 1 + i) := by
          intro i hi
          induction i with
          | zero =>
              simpa using odds_at_sigma_gt_two q hsig
          | succ i ihi =>
              have h1 : u + 1 + (i + 1) = (u + 1 + i) + 1 := by omega
              rw [h1, uniform_odds_step_true q (u + 1 + i) (htrue (u + 1 + i) (by omega) (by omega))]
              have := ihi (by omega)
              push_cast; linarith
        have hRk : 2 + 2 * (k : ℝ) < oddsSeq G_unif q (u + k + 1) := by
          have := hR_gt k le_rfl
          rwa [show u + 1 + k = u + k + 1 by omega] at this
        have hRpos : 0 < oddsSeq G_unif q (u + k + 1) := oddsSeq_G_unif_pos q (u + k + 1)
        have hth : 1 - publicBelief G_unif q (u + k + 1) < 1 / (2 * (k : ℝ) + 3) := by
          simp only [publicBelief]
          rw [threshold_eq_inv_one_add hRpos]
          exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hact : actionSeq G_unif q (u + k + 1) = false := by rw [ht'_eq]; exact hat'
        unfold actionSeq decideAction at hact
        have hlt_q : q (u + k + 1) < 1 - publicBelief G_unif q (u + k + 1) := by
          by_contra hge
          push Not at hge
          simp [hge] at hact
        exact lt_trans hlt_q hth
  calc signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) = (u : ℕ∞) ∧
          tau (r + 1) (actionSeq G_unif q) < ⊤}
      ≤ signalLaw₁ F_eff (⋃ k : ℕ, ({q | sigma r (actionSeq G_unif q) = (u : ℕ∞)} ∩
          Set.pi ({u + k + 1} : Finset ℕ) (fun _ => Set.Iio (1 / (2 * (k : ℝ) + 3))))) :=
        measure_mono hsub
    _ ≤ ∑' k : ℕ, signalLaw₁ F_eff ({q | sigma r (actionSeq G_unif q) = (u : ℕ∞)} ∩
          Set.pi ({u + k + 1} : Finset ℕ) (fun _ => Set.Iio (1 / (2 * (k : ℝ) + 3)))) :=
        measure_iUnion_le _
    _ = ∑' k : ℕ, (signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) = (u : ℕ∞)} *
          condSignalLaw₁ F_eff (Set.Iio (1 / (2 * (k : ℝ) + 3)))) := by
        congr 1 with k
        rw [signalLaw₁,
          infinitePi_inter_dependsOnBefore_pi
            (measurableSet_sigma_eq isSymmetricAtomlessLaw_G_unif r u)
            (dependsOnBefore_sigma_eq isSymmetricAtomlessLaw_G_unif r u)
            (fun i hi => by simp only [Finset.mem_singleton] at hi; omega)
            (fun _ _ => measurableSet_Iio),
          Finset.prod_singleton]
    _ = (∑' k : ℕ, condSignalLaw₁ F_eff (Set.Iio (1 / (2 * (k : ℝ) + 3)))) *
          signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) = (u : ℕ∞)} := by
        simp_rw [mul_comm (signalLaw₁ F_eff _)]
        rw [ENNReal.tsum_mul_right]
    _ ≤ (∑' k : ℕ, ENNReal.ofReal (3 / (2 * (k : ℝ) + 3) ^ 2)) *
          signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) = (u : ℕ∞)} := by
        have hsum_le : (∑' k : ℕ, condSignalLaw₁ F_eff (Set.Iio (1 / (2 * (k : ℝ) + 3)))) ≤
            ∑' k : ℕ, ENNReal.ofReal (3 / (2 * (k : ℝ) + 3) ^ 2) := by
          refine tsum_le_tsum fun k => ?_
          have h := condSignalLaw₁_F_eff_le_three_sq (x := 1 / (2 * (k : ℝ) + 3))
            (by positivity) (by rw [div_le_one (by positivity)]; linarith)
          convert h using 2
          have : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
          field_simp
        gcongr
    _ ≤ ENNReal.ofReal (5 / 6 : ℝ) *
          signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) = (u : ℕ∞)} := by
        gcongr; exact tsum_odd_sq_le_five_sixths

lemma prob_tau_succ_le (r : ℕ) :
    signalLaw₁ F_eff {q | tau (r + 1) (actionSeq G_unif q) < ⊤} ≤
      ENNReal.ofReal (5 / 6 : ℝ) *
        signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) < ⊤} := by
  have hdisj : Pairwise (Function.onFun Disjoint fun u : ℕ => {q | sigma r (actionSeq G_unif q) = (u : ℕ∞)}) := by
    intro u₁ u₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro q h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact hne (by exact_mod_cast h2)
  have hunion_sig : {q | sigma r (actionSeq G_unif q) < ⊤} =
      ⋃ u : ℕ, {q | sigma r (actionSeq G_unif q) = (u : ℕ∞)} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    cases h : sigma r (actionSeq G_unif q) with
    | top => simp
    | coe u => exact ⟨fun _ => ⟨u, rfl⟩, fun _ => by simp⟩
  have hunion_tau : {q | tau (r + 1) (actionSeq G_unif q) < ⊤} =
      ⋃ u : ℕ, {q | sigma r (actionSeq G_unif q) = (u : ℕ∞) ∧
        tau (r + 1) (actionSeq G_unif q) < ⊤} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hlt
      have hsig_lt : sigma r (actionSeq G_unif q) < ⊤ :=
        lt_of_le_of_lt (le_trans le_self_add (sigma_add_one_le_tau_succ r _)) hlt
      cases h : sigma r (actionSeq G_unif q) with
      | top => rw [h] at hsig_lt; exact absurd hsig_lt (lt_irrefl _)
      | coe u => exact ⟨u, rfl, hlt⟩
    · rintro ⟨_, _, hlt⟩; exact hlt
  calc signalLaw₁ F_eff {q | tau (r + 1) (actionSeq G_unif q) < ⊤}
      = signalLaw₁ F_eff (⋃ u : ℕ, {q | sigma r (actionSeq G_unif q) = (u : ℕ∞) ∧
          tau (r + 1) (actionSeq G_unif q) < ⊤}) := by rw [hunion_tau]
    _ ≤ ∑' u : ℕ, signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) = (u : ℕ∞) ∧
          tau (r + 1) (actionSeq G_unif q) < ⊤} := measure_iUnion_le _
    _ ≤ ∑' u : ℕ, (ENNReal.ofReal (5 / 6 : ℝ) *
          signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) = (u : ℕ∞)}) :=
        tsum_le_tsum (prob_tau_succ_of_sigma_eq_le r)
    _ = ENNReal.ofReal (5 / 6 : ℝ) *
          ∑' u : ℕ, signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) = (u : ℕ∞)} := by
        rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (5 / 6 : ℝ) * signalLaw₁ F_eff {q | sigma r (actionSeq G_unif q) < ⊤} := by
        rw [hunion_sig, measure_iUnion hdisj
          (fun u => measurableSet_sigma_eq isSymmetricAtomlessLaw_G_unif r u)]
    _ = ENNReal.ofReal (5 / 6 : ℝ) * signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) < ⊤} := by
        rw [prob_sigma_lt_top_eq_prob_tau_lt_top r]

lemma prob_tau_le_pow (r : ℕ) :
    signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) < ⊤} ≤
      ENNReal.ofReal ((5 / 6 : ℝ) ^ r) := by
  have := isProbabilityMeasure_signalLaw₁ isSymmetricAtomlessLaw_F_eff
  induction r with
  | zero =>
      simp only [pow_zero, ENNReal.ofReal_one]
      exact prob_le_one
  | succ r ih =>
      calc signalLaw₁ F_eff {q | tau (r + 1) (actionSeq G_unif q) < ⊤}
          ≤ ENNReal.ofReal (5 / 6 : ℝ) *
              signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) < ⊤} := prob_tau_succ_le r
        _ ≤ ENNReal.ofReal (5 / 6 : ℝ) * ENNReal.ofReal ((5 / 6 : ℝ) ^ r) := by gcongr
        _ = ENNReal.ofReal ((5 / 6 : ℝ) ^ (r + 1)) := by
            rw [← ENNReal.ofReal_mul (by norm_num), pow_succ']

/-! ### Step 3: Expected wrong actions under `(F_eff, G_unif)` is at most 42 -/

theorem expectedWrongActions_F_eff_le_42 : expectedWrongActions F_eff G_unif ≤ 42 := by
  rw [state_symmetry_reduction isSymmetricAtomlessLaw_F_eff isSymmetricAtomlessLaw_G_unif
    (fun a θ _ hx => actionLikelihood_G_unif_pos a θ hx)]
  have hdecomp : (fun q => ∑' n : ℕ, if actionSeq G_unif q n = false then (1 : ℝ≥0∞) else 0) =
      fun q => ∑' r : ℕ, runLen r (actionSeq G_unif q) := by
    ext q; exact wrong_run_decomp (actionSeq G_unif q)
  rw [hdecomp, lintegral_tsum (fun r =>
    (measurable_runLen isSymmetricAtomlessLaw_G_unif r).aemeasurable)]
  calc ∑' r : ℕ, ∫⁻ q, runLen r (actionSeq G_unif q) ∂(signalLaw₁ F_eff)
      ≤ ∑' r : ℕ, (7 * signalLaw₁ F_eff {q | tau r (actionSeq G_unif q) < ⊤}) :=
        tsum_le_tsum lintegral_runLen_F_eff_le
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (7 * (5 / 6 : ℝ) ^ r) := by
        refine tsum_le_tsum fun r => ?_
        rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 7 = (7 : ℝ≥0∞) by simp]
        have := prob_tau_le_pow r
        gcongr
    _ ≤ 42 := tsum_geom_le_forty_two

theorem isEfficient_F_eff : IsEfficient F_eff G_unif :=
  lt_of_le_of_lt expectedWrongActions_F_eff_le_42 (by norm_num)

/-! ## Section 9: Headline Theorem (FE-265) -/

/-- Main Theorem settling FE-265: there exists a single tail exponent `α > 0` (explicitly `α = 1`)
and two valid misspecified pairs `(F₁, G₁)` and `(F₂, G₂)` of symmetric atomless laws on `(0, 1)`,
all with tail exponent `α`, such that learning is efficient for `(F₁, G₁)` and inefficient for
`(F₂, G₂)`. -/
theorem fe265_main :
    ∃ α : ℝ, 0 < α ∧
      ∃ F₁ G₁ F₂ G₂ : Measure ℝ,
        IsSymmetricAtomlessLaw F₁ ∧
        IsSymmetricAtomlessLaw G₁ ∧
        F₁ ≠ G₁ ∧
        HasTailExponent F₁ α ∧
        HasTailExponent G₁ α ∧
        IsSymmetricAtomlessLaw F₂ ∧
        IsSymmetricAtomlessLaw G₂ ∧
        F₂ ≠ G₂ ∧
        HasTailExponent F₂ α ∧
        HasTailExponent G₂ α ∧
        IsEfficient F₁ G₁ ∧
        ¬ IsEfficient F₂ G₂ :=
  ⟨1, by norm_num, F_eff, G_unif, F_in, G_unif,
    isSymmetricAtomlessLaw_F_eff,
    isSymmetricAtomlessLaw_G_unif,
    F_eff_ne_G_unif,
    hasTailExponent_F_eff,
    hasTailExponent_G_unif,
    isSymmetricAtomlessLaw_F_in,
    isSymmetricAtomlessLaw_G_unif,
    F_in_ne_G_unif,
    hasTailExponent_F_in,
    hasTailExponent_G_unif,
    isEfficient_F_eff,
    not_isEfficient_F_in⟩

end FE265

#print axioms FE265.fe265_main
