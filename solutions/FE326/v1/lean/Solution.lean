import Mathlib.Analysis.Convex.Function
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Order.Compact
import EconCSLib.Math.LinearAlgebra.Farkas

open Finset Set MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace FE326

set_option Elab.async false
set_option linter.all false

/-!
FE-326: Complete Classification of Zero Value of Commitment in General Non-Normal Evidence Games

This file formalizes the Three-Regime Trichotomy and Proposition 4 resolving FE-326:
- **Model:** Finite type space `Θ`, finite effective message space `E`, nonempty evidence
  correspondence `M : Θ → Finset E`, full-support prior `μ : FullSupportPrior Θ`,
  Borel probability measures `ProbMeas A` over actions `A`, exact commitment value `V_commit`,
  exact mixed-sender / mixed-receiver PBE value `V_PBE` (with Bayes' rule on-path and arbitrary
  admissible off-path beliefs), and pure-sender PBE value `V_pure_PBE`.
- **Hierarchy:** `SatisfiesCall ⊂neq SatisfiesCSI ⊂neq IsNormal ⊂neq All` with explicit counterexamples.
- **Theorem 1 (Regime I):** Universal `V_commit = V_PBE` for all finite evidence structures
  (normal or non-normal) on `U_{1D-aff-conc}`, including arbitrary binary-action games (`A = Bool`)
  and 1D concave-receiver bidirectional affine-sender games.
- **Theorem 2 (Regime II):** Exact iff characterization `SatisfiesCSI` across all 5 Regime II
  preference classes (`U_SI` for `|A| ≥ 3`, `U_multi_proj`, `U_multi_SI_conc` for `d ≥ 2`,
  `U_1D_SI_quasi`, `U_1D_SD_mon`), with prior-quantifier invariance (`∀ μ ↔ ∃ μ`).
- **Theorem 3 (Regime III):** Exact iff characterization `SatisfiesCall` across both `U_all`
  (`|A| ≥ 3`) and `U_1D_quad_bias` (`A = [0, 1]`), with prior-quantifier invariance (`∀ μ ↔ ∃ μ`).
- **Proposition 4:** Pure-sender PBE gap on normal structures (including normal + grand message)
  and constructive pure-sender PBE equivalence on laminar structures.
-/

/-! ## Section 1: Finite Verifiable-Disclosure Evidence Game Model -/

/-- A finite verifiable-disclosure evidence structure `(Θ, E, M)` with nonempty available
message sets `M θ` and effective messages (`∀ e, ∃ θ, e ∈ M θ`). -/
structure EvidenceStruct (Θ E : Type*) [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] where
  M : Θ → Finset E
  nonempty_M : ∀ θ, (M θ).Nonempty
  effective : ∀ e, ∃ θ, e ∈ M θ

/-- Feasible type support `M⁻¹(e) = {θ ∈ Θ : e ∈ M θ}` of message `e`. -/
def EvidenceStruct.Minv {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (e : E) : Finset Θ :=
  Finset.univ.filter (fun θ => e ∈ S.M θ)

lemma EvidenceStruct.mem_Minv {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) {e : E} {θ : Θ} :
    θ ∈ S.Minv e ↔ e ∈ S.M θ := by
  simp [EvidenceStruct.Minv]

lemma EvidenceStruct.Minv_nonempty {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (e : E) :
    (S.Minv e).Nonempty := by
  obtain ⟨θ, hθ⟩ := S.effective e
  exact ⟨θ, S.mem_Minv.mpr hθ⟩

/-- A full-support prior `μ ∈ Δ°(Θ)` on a finite type space `Θ`. -/
structure FullSupportPrior (Θ : Type*) [Fintype Θ] where
  μ : Θ → ℝ
  pos : ∀ θ, 0 < μ θ
  sum_one : ∑ θ, μ θ = 1

lemma FullSupportPrior.nonneg {Θ : Type*} [Fintype Θ] (μ : FullSupportPrior Θ) (θ : Θ) :
    0 ≤ μ.μ θ :=
  (μ.pos θ).le

lemma FullSupportPrior.le_one {Θ : Type*} [Fintype Θ] (μ : FullSupportPrior Θ) (θ : Θ) :
    μ.μ θ ≤ 1 := by
  rw [← μ.sum_one]
  exact Finset.single_le_sum (fun θ' _ => μ.nonneg θ') (Finset.mem_univ θ)

/-- Uniform full-support prior on any nonempty finite type space `Θ`. -/
noncomputable def uniformPrior (Θ : Type*) [Fintype Θ] [Nonempty Θ] : FullSupportPrior Θ where
  μ := fun _ => (1 : ℝ) / (Fintype.card Θ : ℝ)
  pos := fun _ => by
    have hcard : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact div_pos one_pos hcard
  sum_one := by
    have hcard : (Fintype.card Θ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_inv_cancel₀ hcard]

/-- Probability measures `Δ(A)` on a measurable action space `A`. -/
abbrev ProbMeas (A : Type*) [MeasurableSpace A] :=
  { ν : Measure A // IsProbabilityMeasure ν }

instance {A : Type*} [MeasurableSpace A] (ν : ProbMeas A) : IsProbabilityMeasure ν.1 := ν.2

/-- Expected utility under a Borel probability measure `ν ∈ Δ(A)` via the exact
Lebesgue integral `E_ν[f] = (∫⁻ f⁺ dν).toReal - (∫⁻ f⁻ dν).toReal`. -/
noncomputable def expU {A : Type*} [MeasurableSpace A] (ν : ProbMeas A) (f : A → ℝ) : ℝ :=
  (∫⁻ a, ENNReal.ofReal (f a) ∂ν.1).toReal - (∫⁻ a, ENNReal.ofReal (-f a) ∂ν.1).toReal

/-- Bounded measurable real-valued function (hence Lebesgue-integrable w.r.t. every
Borel probability measure). -/
def Integrable {A : Type*} [MeasurableSpace A] (f : A → ℝ) (_ : Measure A) : Prop :=
  Measurable f ∧ ∃ B : ℝ, ∀ a, |f a| ≤ B

lemma integrable_const {A : Type*} [MeasurableSpace A] {μ : Measure A} (c : ℝ) :
    Integrable (fun _ => c) μ :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma Integrable.add {A : Type*} [MeasurableSpace A] {μ : Measure A} {f g : A → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun a => f a + g a) μ := by
  obtain ⟨B₁, hB₁⟩ := hf.2
  obtain ⟨B₂, hB₂⟩ := hg.2
  exact ⟨hf.1.add hg.1, B₁ + B₂, fun a => le_trans (abs_add_le _ _) (add_le_add (hB₁ a) (hB₂ a))⟩

lemma Integrable.sub {A : Type*} [MeasurableSpace A] {μ : Measure A} {f g : A → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun a => f a - g a) μ := by
  obtain ⟨B₁, hB₁⟩ := hf.2
  obtain ⟨B₂, hB₂⟩ := hg.2
  refine ⟨hf.1.sub hg.1, B₁ + B₂, fun a => ?_⟩
  dsimp only
  rw [sub_eq_add_neg]
  exact le_trans (abs_add_le _ _) (by rw [abs_neg]; exact add_le_add (hB₁ a) (hB₂ a))

lemma Integrable.const_mul {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℝ}
    (hf : Integrable f μ) (c : ℝ) :
    Integrable (fun a => c * f a) μ := by
  obtain ⟨B, hB⟩ := hf.2
  exact ⟨measurable_const.mul hf.1, |c| * B, fun a => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB a) (abs_nonneg c)⟩

/-- Point mass `δ_a ∈ Δ(A)`. -/
noncomputable def diracProb {A : Type*} [MeasurableSpace A] (a : A) : ProbMeas A :=
  ⟨Measure.dirac a, Measure.dirac.isProbabilityMeasure⟩

lemma expU_dirac {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (a : A) (f : A → ℝ) :
    expU (diracProb a) f = f a := by
  simp only [expU, diracProb, lintegral_dirac]
  by_cases h : 0 ≤ f a
  · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero, sub_zero]
  · push Not at h
    rw [ENNReal.ofReal_of_nonpos h.le, ENNReal.toReal_zero,
        ENNReal.toReal_ofReal (by linarith), zero_sub, neg_neg]

/-- Convex combination `p · ν₁ + (1 - p) · ν₂ ∈ Δ(A)`. -/
noncomputable def mixProb {A : Type*} [MeasurableSpace A]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ν₁ ν₂ : ProbMeas A) : ProbMeas A := by
  refine ⟨ENNReal.ofReal p • ν₁.1 + ENNReal.ofReal (1 - p) • ν₂.1, ⟨?_⟩⟩
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
  simp

lemma integrable_of_bounded_measurable {A : Type*} [MeasurableSpace A]
    (ν : ProbMeas A) {f : A → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ a, |f a| ≤ B) :
    Integrable f ν.1 :=
  ⟨hm, B, hb⟩

private lemma lintegral_ofReal_ne_top {A : Type*} [MeasurableSpace A]
    (ν : ProbMeas A) {f : A → ℝ} {B : ℝ} (hB : ∀ a, f a ≤ B) :
    ∫⁻ a, ENNReal.ofReal (f a) ∂ν.1 ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B)))
  calc ∫⁻ a, ENNReal.ofReal (f a) ∂ν.1
      ≤ ∫⁻ _, ENNReal.ofReal B ∂ν.1 := lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hB a)
    _ = ENNReal.ofReal B := by simp [lintegral_const]

lemma expU_mixProb {A : Type*} [MeasurableSpace A]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ν₁ ν₂ : ProbMeas A) {f : A → ℝ}
    (hf₁ : Integrable f ν₁.1) (hf₂ : Integrable f ν₂.1) :
    expU (mixProb p hp0 hp1 ν₁ ν₂) f = p * expU ν₁ f + (1 - p) * expU ν₂ f := by
  obtain ⟨B₁, hB₁⟩ := hf₁.2
  obtain ⟨B₂, hB₂⟩ := hf₂.2
  have hp1_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p : ∫⁻ a, ENNReal.ofReal (f a) ∂ν₁.1 ≠ ⊤ :=
    lintegral_ofReal_ne_top ν₁ fun a => le_trans (le_abs_self _) (hB₁ a)
  have h1n : ∫⁻ a, ENNReal.ofReal (-f a) ∂ν₁.1 ≠ ⊤ :=
    lintegral_ofReal_ne_top ν₁ fun a => le_trans (neg_le_abs _) (hB₁ a)
  have h2p : ∫⁻ a, ENNReal.ofReal (f a) ∂ν₂.1 ≠ ⊤ :=
    lintegral_ofReal_ne_top ν₂ fun a => le_trans (le_abs_self _) (hB₂ a)
  have h2n : ∫⁻ a, ENNReal.ofReal (-f a) ∂ν₂.1 ≠ ⊤ :=
    lintegral_ofReal_ne_top ν₂ fun a => le_trans (neg_le_abs _) (hB₂ a)
  simp only [expU, mixProb]
  rw [lintegral_add_measure, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_smul_measure]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1p)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2p),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1n)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2n),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hp1_nn]
  ring

lemma expU_const {A : Type*} [MeasurableSpace A] (ν : ProbMeas A) (c : ℝ) :
    expU ν (fun _ => c) = c := by
  simp only [expU, lintegral_const, measure_univ, mul_one]
  by_cases h : 0 ≤ c
  · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero, sub_zero]
  · push Not at h
    rw [ENNReal.ofReal_of_nonpos h.le, ENNReal.toReal_zero,
        ENNReal.toReal_ofReal (by linarith), zero_sub, neg_neg]

lemma expU_congr_ae {A : Type*} [MeasurableSpace A] (ν : ProbMeas A) {f g : A → ℝ}
    (h : f =ᵐ[ν.1] g) :
    expU ν f = expU ν g := by
  have hp : (fun a => ENNReal.ofReal (f a)) =ᵐ[ν.1] fun a => ENNReal.ofReal (g a) := by
    filter_upwards [h] with a ha; rw [ha]
  have hn : (fun a => ENNReal.ofReal (-f a)) =ᵐ[ν.1] fun a => ENNReal.ofReal (-g a) := by
    filter_upwards [h] with a ha; rw [ha]
  simp only [expU, lintegral_congr_ae hp, lintegral_congr_ae hn]

lemma expU_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : ProbMeas A) {φ : A → B} (hφ : Measurable φ) (hprob : IsProbabilityMeasure (ν.1.map φ))
    {f : B → ℝ} (hf : Measurable f) :
    expU ⟨ν.1.map φ, hprob⟩ f = expU ν (fun a => f (φ a)) := by
  simp only [expU]
  have hm1 : Measurable (fun b => ENNReal.ofReal (f b)) := ENNReal.measurable_ofReal.comp hf
  have hm2 : Measurable (fun b => ENNReal.ofReal (-f b)) := ENNReal.measurable_ofReal.comp hf.neg
  rw [lintegral_map hm1 hφ, lintegral_map hm2 hφ]

private lemma expU_eq_shift {A : Type*} [MeasurableSpace A] (ν : ProbMeas A) {f : A → ℝ}
    (hf : Integrable f ν.1) {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ a, -B ≤ f a) :
    expU ν f = (∫⁻ a, ENNReal.ofReal (f a + B) ∂ν.1).toReal - B := by
  obtain ⟨M, hM⟩ := hf.2
  have hpt : ∀ a, ENNReal.ofReal (f a + B) + ENNReal.ofReal (-f a) =
      ENNReal.ofReal (f a) + ENNReal.ofReal B := fun a => by
    have hnn : 0 ≤ f a + B := by linarith [hfb a]
    by_cases hx : 0 ≤ f a
    · rw [ENNReal.ofReal_of_nonpos (p := -f a) (by linarith), add_zero, ENNReal.ofReal_add hx hB]
    · push Not at hx
      rw [ENNReal.ofReal_of_nonpos (p := f a) hx.le, zero_add, ← ENNReal.ofReal_add hnn (by linarith)]
      congr 1; ring
  have hm_shift : Measurable (fun a => ENNReal.ofReal (f a + B)) :=
    ENNReal.measurable_ofReal.comp (hf.1.add measurable_const)
  have hm_f : Measurable (fun a => ENNReal.ofReal (f a)) :=
    ENNReal.measurable_ofReal.comp hf.1
  have h1 : ∫⁻ a, ENNReal.ofReal (f a + B) ∂ν.1 + ∫⁻ a, ENNReal.ofReal (-f a) ∂ν.1 =
      ∫⁻ a, ENNReal.ofReal (f a) ∂ν.1 + ENNReal.ofReal B := by
    rw [← lintegral_add_left hm_shift,
        ← show ∫⁻ _, ENNReal.ofReal B ∂ν.1 = ENNReal.ofReal B by simp [lintegral_const],
        ← lintegral_add_left hm_f]
    exact lintegral_congr hpt
  have hlt1 : ∫⁻ a, ENNReal.ofReal (f a + B) ∂ν.1 ≠ ⊤ :=
    lintegral_ofReal_ne_top ν (B := M + B) fun a => by linarith [le_trans (le_abs_self (f a)) (hM a)]
  have hlt2 : ∫⁻ a, ENNReal.ofReal (-f a) ∂ν.1 ≠ ⊤ :=
    lintegral_ofReal_ne_top ν (B := M) fun a => le_trans (neg_le_abs _) (hM a)
  have hlt3 : ∫⁻ a, ENNReal.ofReal (f a) ∂ν.1 ≠ ⊤ :=
    lintegral_ofReal_ne_top ν (B := M) fun a => le_trans (le_abs_self _) (hM a)
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add hlt1 hlt2, ENNReal.toReal_add hlt3 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hB] at h2
  unfold expU
  linarith

lemma expU_const_mul {A : Type*} [MeasurableSpace A] (ν : ProbMeas A) (c : ℝ) (f : A → ℝ) :
    expU ν (fun a => c * f a) = c * expU ν f := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hcp : 0 ≤ -c := by linarith
    have h1 : ∀ a, ENNReal.ofReal (c * f a) = ENNReal.ofReal (-c) * ENNReal.ofReal (-f a) := fun a => by
      rw [← ENNReal.ofReal_mul hcp]; congr 1; ring
    have h2 : ∀ a, ENNReal.ofReal (-(c * f a)) = ENNReal.ofReal (-c) * ENNReal.ofReal (f a) := fun a => by
      rw [← ENNReal.ofReal_mul hcp]; congr 1; ring
    simp only [expU, h1, h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hcp]
    ring
  · simp [expU]
  · have h1 : ∀ a, ENNReal.ofReal (c * f a) = ENNReal.ofReal c * ENNReal.ofReal (f a) := fun a =>
      ENNReal.ofReal_mul hc.le
    have h2 : ∀ a, ENNReal.ofReal (-(c * f a)) = ENNReal.ofReal c * ENNReal.ofReal (-f a) := fun a => by
      rw [← ENNReal.ofReal_mul hc.le]; congr 1; ring
    simp only [expU, h1, h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
    ring

lemma expU_add {A : Type*} [MeasurableSpace A] (ν : ProbMeas A) {f g : A → ℝ}
    (hf : Integrable f ν.1) (hg : Integrable g ν.1) :
    expU ν (fun a => f a + g a) = expU ν f + expU ν g := by
  obtain ⟨B₁, hB₁⟩ := hf.2
  obtain ⟨B₂, hB₂⟩ := hg.2
  set M₁ := max B₁ 0
  set M₂ := max B₂ 0
  have hM₁ : 0 ≤ M₁ := le_max_right _ _
  have hM₂ : 0 ≤ M₂ := le_max_right _ _
  have hf_lb : ∀ a, -M₁ ≤ f a := fun a => by
    have := neg_le_abs (f a); have := hB₁ a; have : B₁ ≤ M₁ := le_max_left _ _; linarith
  have hg_lb : ∀ a, -M₂ ≤ g a := fun a => by
    have := neg_le_abs (g a); have := hB₂ a; have : B₂ ≤ M₂ := le_max_left _ _; linarith
  have hfg_lb : ∀ a, -(M₁ + M₂) ≤ f a + g a := fun a => by linarith [hf_lb a, hg_lb a]
  rw [expU_eq_shift ν (hf.add hg) (add_nonneg hM₁ hM₂) hfg_lb,
      expU_eq_shift ν hf hM₁ hf_lb, expU_eq_shift ν hg hM₂ hg_lb]
  have hpt : ∀ a, ENNReal.ofReal ((f a + g a) + (M₁ + M₂)) =
      ENNReal.ofReal (f a + M₁) + ENNReal.ofReal (g a + M₂) := fun a => by
    rw [← ENNReal.ofReal_add (by linarith [hf_lb a]) (by linarith [hg_lb a])]
    congr 1; ring
  have hint1 : ∫⁻ a, ENNReal.ofReal (f a + M₁) ∂ν.1 ≠ ⊤ :=
    lintegral_ofReal_ne_top ν (B := B₁ + M₁) fun a => by linarith [le_trans (le_abs_self (f a)) (hB₁ a)]
  have hint2 : ∫⁻ a, ENNReal.ofReal (g a + M₂) ∂ν.1 ≠ ⊤ :=
    lintegral_ofReal_ne_top ν (B := B₂ + M₂) fun a => by linarith [le_trans (le_abs_self (g a)) (hB₂ a)]
  have hm1 : Measurable (fun a => ENNReal.ofReal (f a + M₁)) :=
    ENNReal.measurable_ofReal.comp (hf.1.add measurable_const)
  simp_rw [hpt]
  rw [lintegral_add_left hm1, ENNReal.toReal_add hint1 hint2]
  ring

lemma expU_sub {A : Type*} [MeasurableSpace A] (ν : ProbMeas A) {f g : A → ℝ}
    (hf : Integrable f ν.1) (hg : Integrable g ν.1) :
    expU ν (fun a => f a - g a) = expU ν f - expU ν g := by
  have h1 : (fun a => f a - g a) = fun a => f a + (-1) * g a := by funext a; ring
  rw [h1, expU_add ν hf (hg.const_mul (-1)), expU_const_mul]
  ring

lemma expU_mono {A : Type*} [MeasurableSpace A] (ν : ProbMeas A) {f g : A → ℝ}
    (hf : Integrable f ν.1) (hg : Integrable g ν.1) (h : ∀ a, f a ≤ g a) :
    expU ν f ≤ expU ν g := by
  obtain ⟨B₁, hB₁⟩ := hf.2
  obtain ⟨B₂, hB₂⟩ := hg.2
  set M := max (max B₁ B₂) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hf_lb : ∀ a, -M ≤ f a := fun a => by
    have := neg_le_abs (f a); have := hB₁ a; have : B₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _); linarith
  have hg_lb : ∀ a, -M ≤ g a := fun a => by
    have := neg_le_abs (g a); have := hB₂ a; have : B₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _); linarith
  rw [expU_eq_shift ν hf hM hf_lb, expU_eq_shift ν hg hM hg_lb]
  have htop : ∫⁻ a, ENNReal.ofReal (g a + M) ∂ν.1 ≠ ⊤ :=
    lintegral_ofReal_ne_top ν (B := B₂ + M) fun a => by linarith [le_trans (le_abs_self (g a)) (hB₂ a)]
  have hle : ∫⁻ a, ENNReal.ofReal (f a + M) ∂ν.1 ≤ ∫⁻ a, ENNReal.ofReal (g a + M) ∂ν.1 :=
    lintegral_mono fun a => ENNReal.ofReal_le_ofReal (by linarith [h a])
  linarith [ENNReal.toReal_mono htop hle]

lemma expU_le_const {A : Type*} [MeasurableSpace A] (ν : ProbMeas A) {f : A → ℝ}
    (hf : Integrable f ν.1) {C : ℝ} (h : ∀ a, f a ≤ C) :
    expU ν f ≤ C := by
  calc expU ν f ≤ expU ν (fun _ => C) := expU_mono ν hf (integrable_const C) h
    _ = C := expU_const ν C

lemma const_le_expU {A : Type*} [MeasurableSpace A] (ν : ProbMeas A) {f : A → ℝ}
    (hf : Integrable f ν.1) {C : ℝ} (h : ∀ a, C ≤ f a) :
    C ≤ expU ν f := by
  calc C = expU ν (fun _ => C) := (expU_const ν C).symm
    _ ≤ expU ν f := expU_mono ν (integrable_const C) hf h

/-- If `f a ≤ g a` everywhere and `E_ν[f] ≥ E_ν[g]`, then `f = g` `ν`-a.e. -/
lemma ae_eq_of_le_and_expU_ge {A : Type*} [MeasurableSpace A]
    (ν : ProbMeas A) {f g : A → ℝ} (hf : Integrable f ν.1) (hg : Integrable g ν.1)
    (hle : ∀ a, f a ≤ g a) (hge : expU ν g ≤ expU ν f) :
    f =ᵐ[ν.1] g := by
  have hnn : ∀ a, 0 ≤ g a - f a := fun a => sub_nonneg.mpr (hle a)
  have hint := hg.sub hf
  obtain ⟨B, hB⟩ := hint.2
  have htop : ∫⁻ a, ENNReal.ofReal (g a - f a) ∂ν.1 ≠ ⊤ :=
    lintegral_ofReal_ne_top ν fun a => le_trans (le_abs_self _) (hB a)
  have hsub0 : expU ν (fun a => g a - f a) = 0 := by
    have h1 := expU_sub ν hg hf
    have h2 : 0 ≤ expU ν (fun a => g a - f a) := const_le_expU ν hint hnn
    linarith
  have hneg0 : ∫⁻ a, ENNReal.ofReal (-(g a - f a)) ∂ν.1 = 0 := by
    have h0 : ∀ a, ENNReal.ofReal (-(g a - f a)) = 0 := fun a =>
      ENNReal.ofReal_of_nonpos (by linarith [hnn a])
    simp_rw [h0]
    simp
  have htoR0 : (∫⁻ a, ENNReal.ofReal (g a - f a) ∂ν.1).toReal = 0 := by
    unfold expU at hsub0
    rw [hneg0, ENNReal.toReal_zero, sub_zero] at hsub0
    exact hsub0
  have hlint0 : ∫⁻ a, ENNReal.ofReal (g a - f a) ∂ν.1 = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp htoR0 |>.resolve_right htop
  have hae : (fun a => ENNReal.ofReal (g a - f a)) =ᵐ[ν.1] 0 :=
    (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hint.1)).mp hlint0
  filter_upwards [hae] with a ha
  simp only [Pi.zero_apply] at ha
  have hle0 : g a - f a ≤ 0 := ENNReal.ofReal_eq_zero.mp ha
  linarith [hnn a]

/-- If `f ≤ f a₀` everywhere, `f < f a₀` off `a₀`, and `E_ν[f] ≥ f a₀`, then `ν` puts full
measure on `a₀`, so `E_ν[h] = h a₀` for every function `h`. -/
lemma expU_eq_of_unique_max {A : Type*} [MeasurableSpace A]
    (ν : ProbMeas A) {f : A → ℝ} (hf : Integrable f ν.1) {a₀ : A}
    (hmax : ∀ a, f a ≤ f a₀) (huniq : ∀ a, a ≠ a₀ → f a < f a₀)
    (hge : f a₀ ≤ expU ν f) (h : A → ℝ) :
    expU ν h = h a₀ := by
  have hae_f : f =ᵐ[ν.1] fun _ => f a₀ :=
    ae_eq_of_le_and_expU_ge ν hf (integrable_const (f a₀)) hmax (by rw [expU_const]; exact hge)
  have hh_ae : h =ᵐ[ν.1] fun _ => h a₀ := by
    filter_upwards [hae_f] with a ha
    have heq : a = a₀ := by
      by_contra hne; exact absurd ha (ne_of_lt (huniq a hne))
    rw [heq]
  rw [expU_congr_ae ν hh_ae, expU_const]

/-- Valid sender mixed strategy `σ : Θ → Δ(E)` supported on `M θ`. -/
def IsSenderStrategy {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (σ : Θ → E → ℝ) : Prop :=
  (∀ θ e, 0 ≤ σ θ e) ∧ (∀ θ, ∑ e, σ θ e = 1) ∧ (∀ θ e, e ∉ S.M θ → σ θ e = 0)

/-- Pure (deterministic) sender strategy. -/
def IsPureSenderStrategy {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (σ : Θ → E → ℝ) : Prop :=
  IsSenderStrategy S σ ∧ ∀ θ, ∃ e ∈ S.M θ, ∀ e', σ θ e' = if e' = e then 1 else 0

/-- Admissible belief system `β : E → Δ(Θ)` supported on `M⁻¹(e)`. -/
def IsAdmissibleBelief {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (β : E → Θ → ℝ) : Prop :=
  (∀ e θ, 0 ≤ β e θ) ∧ (∀ e, ∑ θ, β e θ = 1) ∧ (∀ e θ, e ∉ S.M θ → β e θ = 0)

/-- Sender sequential rationality (best response to `g : E → Δ(A)`). -/
def IsSenderBR {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    (S : EvidenceStruct Θ E) (uS : Θ → A → ℝ) (g : E → ProbMeas A) (σ : Θ → E → ℝ) : Prop :=
  IsSenderStrategy S σ ∧
  ∀ θ e, 0 < σ θ e → ∀ e' ∈ S.M θ, expU (g e') (uS θ) ≤ expU (g e) (uS θ)

/-- Commitment profile `(g, σ)` where `σ` is a sender best response to `g`. -/
abbrev IsCommitProfile {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    (S : EvidenceStruct Θ E) (uS : Θ → A → ℝ) (g : E → ProbMeas A) (σ : Θ → E → ℝ) : Prop :=
  IsSenderBR S uS g σ

/-- Expected receiver payoff under `(g, σ)`. -/
noncomputable def receiverPayoff {Θ E A : Type*} [Fintype Θ] [Fintype E] [MeasurableSpace A]
    (μ : FullSupportPrior Θ) (uR : Θ → A → ℝ) (g : E → ProbMeas A) (σ : Θ → E → ℝ) : ℝ :=
  ∑ θ, μ.μ θ * ∑ e, σ θ e * expU (g e) (uR θ)

/-- Exact Perfect Bayesian Equilibrium `(σ, g, β)` with mixed sender, mixed receiver,
Bayes' rule on-path, and arbitrary admissible off-path beliefs supported on `M⁻¹(e)`. -/
def IsPBE {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ) (uS uR : Θ → A → ℝ)
    (σ : Θ → E → ℝ) (g : E → ProbMeas A) (β : E → Θ → ℝ) : Prop :=
  IsSenderBR S uS g σ ∧
  IsAdmissibleBelief S β ∧
  (∀ e, 0 < ∑ θ, μ.μ θ * σ θ e →
    ∀ θ, β e θ = (μ.μ θ * σ θ e) / (∑ θ', μ.μ θ' * σ θ' e)) ∧
  (∀ e (ν : ProbMeas A),
    ∑ θ, β e θ * expU ν (uR θ) ≤ ∑ θ, β e θ * expU (g e) (uR θ))

/-- Pure-sender Perfect Bayesian Equilibrium. -/
def IsPurePBE {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ) (uS uR : Θ → A → ℝ)
    (σ : Θ → E → ℝ) (g : E → ProbMeas A) (β : E → Θ → ℝ) : Prop :=
  IsPBE S μ uS uR σ g β ∧ IsPureSenderStrategy S σ

/-- Commitment value `V_commit ∈ EReal`. -/
noncomputable def V_commit {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ) (uS uR : Θ → A → ℝ) : EReal :=
  sSup { v : EReal | ∃ g σ, IsCommitProfile S uS g σ ∧ v = (receiverPayoff μ uR g σ : EReal) }

/-- No-commitment PBE value `V_PBE ∈ EReal`. -/
noncomputable def V_PBE {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ) (uS uR : Θ → A → ℝ) : EReal :=
  sSup { v : EReal | ∃ σ g β, IsPBE S μ uS uR σ g β ∧ v = (receiverPayoff μ uR g σ : EReal) }

/-- Pure-sender PBE value `V_pure_PBE ∈ EReal` (`⊥ = -∞` if none exists). -/
noncomputable def V_pure_PBE {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ) (uS uR : Θ → A → ℝ) : EReal :=
  sSup { v : EReal | ∃ σ g β, IsPurePBE S μ uS uR σ g β ∧ v = (receiverPayoff μ uR g σ : EReal) }

lemma V_PBE_le_V_commit {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ) (uS uR : Θ → A → ℝ) :
    V_PBE S μ uS uR ≤ V_commit S μ uS uR := by
  apply sSup_le_sSup
  rintro v ⟨σ, g, β, hpbe, rfl⟩
  exact ⟨g, σ, hpbe.1, rfl⟩

lemma V_pure_PBE_le_V_PBE {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ) (uS uR : Θ → A → ℝ) :
    V_pure_PBE S μ uS uR ≤ V_PBE S μ uS uR := by
  apply sSup_le_sSup
  rintro v ⟨σ, g, β, hpbe, rfl⟩
  exact ⟨σ, g, β, hpbe.1, rfl⟩

lemma V_commit_eq_V_PBE_of_attained {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    {S : EvidenceStruct Θ E} {μ : FullSupportPrior Θ} {uS uR : Θ → A → ℝ}
    {σ : Θ → E → ℝ} {g : E → ProbMeas A} {β : E → Θ → ℝ}
    (hpbe : IsPBE S μ uS uR σ g β)
    (hopt : ∀ g' σ', IsCommitProfile S uS g' σ' →
      receiverPayoff μ uR g' σ' ≤ receiverPayoff μ uR g σ) :
    V_commit S μ uS uR = V_PBE S μ uS uR := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro v ⟨g', σ', hc', rfl⟩
    exact le_trans (EReal.coe_le_coe_iff.mpr (hopt g' σ' hc'))
      (le_sSup ⟨σ, g, β, hpbe, rfl⟩)
  · exact V_PBE_le_V_commit S μ uS uR

lemma V_PBE_lt_V_commit_of_gap {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    {S : EvidenceStruct Θ E} {μ : FullSupportPrior Θ} {uS uR : Θ → A → ℝ}
    {c p : ℝ} (hlt : p < c)
    (hcommit : ∃ g σ, IsCommitProfile S uS g σ ∧ c ≤ receiverPayoff μ uR g σ)
    (hpbe_ub : ∀ σ g β, IsPBE S μ uS uR σ g β → receiverPayoff μ uR g σ ≤ p) :
    V_PBE S μ uS uR < V_commit S μ uS uR := by
  have h1 : V_PBE S μ uS uR ≤ (p : EReal) := by
    refine sSup_le ?_
    rintro v ⟨σ, g, β, hpbe, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hpbe_ub σ g β hpbe)
  obtain ⟨g, σ, hc, hpay⟩ := hcommit
  have h2 : (c : EReal) ≤ V_commit S μ uS uR :=
    le_trans (EReal.coe_le_coe_iff.mpr hpay) (le_sSup ⟨g, σ, hc, rfl⟩)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) h2)

/-- Pure-strategy helper: sender strategy sending a deterministic message `f θ ∈ M θ`. -/
def pureStrat {Θ E : Type*} [DecidableEq E] (f : Θ → E) : Θ → E → ℝ :=
  fun θ e => if e = f θ then 1 else 0

lemma isPureSenderStrategy_pureStrat {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (f : Θ → E)
    (hf : ∀ θ, f θ ∈ S.M θ) :
    IsPureSenderStrategy S (pureStrat f) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro θ e; unfold pureStrat; split_ifs <;> norm_num
  · intro θ; simp [pureStrat]
  · intro θ e he; unfold pureStrat; split_ifs with h
    · exact absurd (h ▸ hf θ) he
    · rfl
  · intro θ; exact ⟨f θ, hf θ, fun _ => rfl⟩

lemma receiverPayoff_pureStrat {Θ E A : Type*} [Fintype Θ] [Fintype E] [DecidableEq E]
    [MeasurableSpace A] (μ : FullSupportPrior Θ) (uR : Θ → A → ℝ)
    (g : E → ProbMeas A) (f : Θ → E) :
    receiverPayoff μ uR g (pureStrat f) = ∑ θ, μ.μ θ * expU (g (f θ)) (uR θ) := by
  simp [receiverPayoff, pureStrat]

/-- Point-mass belief `δ_{θ₀}` supported on `M⁻¹(e)` when `e ∈ M θ₀`. -/
def pointBelief {Θ : Type*} [DecidableEq Θ] (θ₀ : Θ) : Θ → ℝ :=
  fun θ => if θ = θ₀ then 1 else 0

lemma sum_pointBelief {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (θ₀ : Θ) (f : Θ → ℝ) :
    ∑ θ, pointBelief θ₀ θ * f θ = f θ₀ := by
  simp [pointBelief]

/-! ## Section 2: Graph-Theoretic Predicates, Strict Hierarchy, and Structural Obstruction Lemma -/

/-- Two types are adjacent in the bipartite incidence graph `G_M` iff they share a message. -/
def EvidenceStruct.Adj {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (θ₁ θ₂ : Θ) : Prop :=
  ∃ e, e ∈ S.M θ₁ ∧ e ∈ S.M θ₂

/-- Connected-component equivalence relation on `Θ` in `G_M`. -/
def EvidenceStruct.SameComp {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) : Θ → Θ → Prop :=
  Relation.ReflTransGen S.Adj

lemma EvidenceStruct.sameComp_refl {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (θ : Θ) :
    S.SameComp θ θ :=
  Relation.ReflTransGen.refl

lemma EvidenceStruct.sameComp_symm {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) {θ₁ θ₂ : Θ}
    (h : S.SameComp θ₁ θ₂) : S.SameComp θ₂ θ₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, h1, h2⟩ := hab
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨e, h2, h1⟩) ih

lemma EvidenceStruct.sameComp_trans {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) {θ₁ θ₂ θ₃ : Θ}
    (h12 : S.SameComp θ₁ θ₂) (h23 : S.SameComp θ₂ θ₃) : S.SameComp θ₁ θ₃ :=
  Relation.ReflTransGen.trans h12 h23

/-- Type set `Θ_C` of the connected component containing `θ`. -/
noncomputable def EvidenceStruct.compTypes {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (θ : Θ) : Finset Θ :=
  by classical exact Finset.univ.filter (fun θ' => S.SameComp θ θ')

/-- Message set `E_C` of the connected component containing `θ`. -/
noncomputable def EvidenceStruct.compMsgs {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (θ : Θ) : Finset E :=
  (S.compTypes θ).biUnion S.M

lemma EvidenceStruct.mem_compTypes {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) {θ θ' : Θ} :
    θ' ∈ S.compTypes θ ↔ S.SameComp θ θ' := by
  classical simp [EvidenceStruct.compTypes]

lemma EvidenceStruct.self_mem_compTypes {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (θ : Θ) :
    θ ∈ S.compTypes θ :=
  S.mem_compTypes.mpr (S.sameComp_refl θ)

lemma EvidenceStruct.compTypes_eq_of_mem {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) {θ₁ θ₂ : Θ}
    (h : θ₂ ∈ S.compTypes θ₁) : S.compTypes θ₂ = S.compTypes θ₁ := by
  rw [S.mem_compTypes] at h
  ext θ
  simp only [S.mem_compTypes]
  exact ⟨fun h' => S.sameComp_trans h h', fun h' => S.sameComp_trans (S.sameComp_symm h) h'⟩

lemma EvidenceStruct.compMsgs_eq_of_mem {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) {θ₁ θ₂ : Θ}
    (h : θ₂ ∈ S.compTypes θ₁) : S.compMsgs θ₂ = S.compMsgs θ₁ := by
  simp [EvidenceStruct.compMsgs, S.compTypes_eq_of_mem h]

lemma EvidenceStruct.Minv_subset_compTypes {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) {θ : Θ} {e : E}
    (he : e ∈ S.compMsgs θ) : S.Minv e ⊆ S.compTypes θ := by
  intro θ' hθ'
  rw [EvidenceStruct.compMsgs, Finset.mem_biUnion] at he
  obtain ⟨θ₁, hθ₁, he₁⟩ := he
  rw [S.mem_Minv] at hθ'
  rw [S.mem_compTypes] at hθ₁ ⊢
  exact S.sameComp_trans hθ₁ (Relation.ReflTransGen.single ⟨e, he₁, hθ'⟩)

lemma EvidenceStruct.M_subset_compMsgs {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (θ : Θ) :
    S.M θ ⊆ S.compMsgs θ := by
  intro e he
  rw [EvidenceStruct.compMsgs, Finset.mem_biUnion]
  exact ⟨θ, S.self_mem_compTypes θ, he⟩

/-- Normality (matches `specs/326.md` verbatim). -/
def EvidenceStruct.IsNormal {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) : Prop :=
  ∀ θ, ∃ e ∈ S.M θ, ∀ θ', e ∈ S.M θ' → S.M θ ⊆ S.M θ'

/-- Laminarity: any two message supports are disjoint or nested. -/
def EvidenceStruct.IsLaminar {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) : Prop :=
  ∀ e₁ e₂ : E, Disjoint (S.Minv e₁) (S.Minv e₂) ∨ S.Minv e₁ ⊆ S.Minv e₂ ∨ S.Minv e₂ ⊆ S.Minv e₁

/-- Type `θ` possesses a fully revealing (singleton-support) message `e ∈ M θ`. -/
def EvidenceStruct.HasSingleton {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (θ : Θ) : Prop :=
  ∃ e ∈ S.M θ, S.Minv e = {θ}

/-- Condition `(C_SI)`: every connected component `C = (Θ_C, E_C)` of `G_M` satisfies either
`|E_C| = 1`, or every type `θ ∈ Θ_C` has a singleton-support message. -/
def EvidenceStruct.SatisfiesCSI {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) : Prop :=
  ∀ θ, (S.compMsgs θ).card = 1 ∨ S.HasSingleton θ

/-- Condition `(C_all)`: every connected component `C = (Θ_C, E_C)` of `G_M` satisfies
`|Θ_C| = 1` or `|E_C| = 1`. -/
def EvidenceStruct.SatisfiesCall {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) : Prop :=
  ∀ θ, (S.compTypes θ).card = 1 ∨ (S.compMsgs θ).card = 1

lemma EvidenceStruct.satisfiesCSI_iff_componentwise {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) :
    S.SatisfiesCSI ↔
      ∀ θ₀, (S.compMsgs θ₀).card = 1 ∨ ∀ θ ∈ S.compTypes θ₀, S.HasSingleton θ := by
  constructor
  · intro h θ₀
    by_cases h1 : (S.compMsgs θ₀).card = 1
    · exact Or.inl h1
    · right
      intro θ hθ
      rcases h θ with hc | hs
      · rw [S.compMsgs_eq_of_mem hθ] at hc; exact absurd hc h1
      · exact hs
  · intro h θ
    rcases h θ with h1 | hs
    · exact Or.inl h1
    · exact Or.inr (hs θ (S.self_mem_compTypes θ))

/-- Inclusion 1: `(C_all) → (C_SI)`. -/
theorem satisfiesCall_imp_satisfiesCSI {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] {S : EvidenceStruct Θ E}
    (h : S.SatisfiesCall) : S.SatisfiesCSI := by
  intro θ
  rcases h θ with ht | he
  · right
    obtain ⟨e, he⟩ := S.nonempty_M θ
    refine ⟨e, he, ?_⟩
    have hsub : S.Minv e ⊆ S.compTypes θ := S.Minv_subset_compTypes (S.M_subset_compMsgs θ he)
    have hself : θ ∈ S.compTypes θ := S.self_mem_compTypes θ
    have hct : S.compTypes θ = {θ} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ht
      rw [hx] at hself ⊢
      have : θ = x := Finset.mem_singleton.mp hself
      simp [this]
    ext θ'
    simp only [Finset.mem_singleton]
    constructor
    · intro h'; exact Finset.mem_singleton.mp (hct ▸ hsub h')
    · rintro rfl; exact S.mem_Minv.mpr he
  · exact Or.inl he

/-- Inclusion 2: `(C_SI) → Normal`. -/
theorem satisfiesCSI_imp_isNormal {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] {S : EvidenceStruct Θ E}
    (h : S.SatisfiesCSI) : S.IsNormal := by
  intro θ
  rcases h θ with he1 | ⟨e, he, hsing⟩
  · obtain ⟨e, he⟩ := S.nonempty_M θ
    have hcm : S.compMsgs θ = {e} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp he1
      have hmem : e ∈ S.compMsgs θ := S.M_subset_compMsgs θ he
      rw [hx] at hmem ⊢
      have : e = x := Finset.mem_singleton.mp hmem
      simp [this]
    refine ⟨e, he, fun θ' he' e' he'M => ?_⟩
    have : e' ∈ S.compMsgs θ := S.M_subset_compMsgs θ he'M
    rw [hcm, Finset.mem_singleton] at this
    rwa [this]
  · refine ⟨e, he, fun θ' he' => ?_⟩
    have hmem : θ' ∈ S.Minv e := S.mem_Minv.mpr he'
    rw [hsing, Finset.mem_singleton] at hmem
    rw [hmem]

/-- Explicit counterexample: 2-type full disclosure satisfies `(C_SI)` but violates `(C_all)`. -/
def exCSI_not_Call : EvidenceStruct (Fin 2) (Fin 3) where
  M
    | 0 => {0, 2}
    | 1 => {1, 2}
  nonempty_M
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
  effective
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩

lemma exCSI_not_Call_spec : exCSI_not_Call.SatisfiesCSI ∧ ¬ exCSI_not_Call.SatisfiesCall := by
  constructor
  · intro θ; right
    fin_cases θ
    · refine ⟨0, by decide, ?_⟩
      ext x; fin_cases x <;> simp [EvidenceStruct.Minv, exCSI_not_Call] <;> decide
    · refine ⟨1, by decide, ?_⟩
      ext x; fin_cases x <;> simp [EvidenceStruct.Minv, exCSI_not_Call] <;> decide
  · intro h
    have h01 : exCSI_not_Call.SameComp 0 1 :=
      Relation.ReflTransGen.single ⟨2, by decide, by decide⟩
    have ht : 2 ≤ (exCSI_not_Call.compTypes 0).card := by
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ exCSI_not_Call.compTypes 0 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [exCSI_not_Call.mem_compTypes]
        rcases hx with rfl | rfl
        · exact exCSI_not_Call.sameComp_refl 0
        · exact h01
      exact le_trans (by decide) (Finset.card_le_card hsub)
    have he : 2 ≤ (exCSI_not_Call.compMsgs 0).card := by
      have hsub : ({0, 2} : Finset (Fin 3)) ⊆ exCSI_not_Call.compMsgs 0 :=
        exCSI_not_Call.M_subset_compMsgs 0
      exact le_trans (by decide) (Finset.card_le_card hsub)
    rcases h 0 with h1 | h2 <;> omega

/-- Explicit counterexample: 2-type Dye structure is `Normal` but violates `(C_SI)`. -/
def exNormal_not_CSI : EvidenceStruct (Fin 2) (Fin 2) where
  M
    | 0 => {0, 1}
    | 1 => {1}
  nonempty_M
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
  effective
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩

lemma exNormal_not_CSI_spec : exNormal_not_CSI.IsNormal ∧ ¬ exNormal_not_CSI.SatisfiesCSI := by
  constructor
  · intro θ; fin_cases θ
    · refine ⟨0, by decide, fun θ' h' => ?_⟩
      fin_cases θ' <;> simp [exNormal_not_CSI] at h' ⊢
    · refine ⟨1, by decide, fun θ' h' => ?_⟩
      fin_cases θ' <;> simp [exNormal_not_CSI] at h' ⊢
  · intro h
    have h10 : exNormal_not_CSI.SameComp 1 0 :=
      Relation.ReflTransGen.single ⟨1, by decide, by decide⟩
    have he : 2 ≤ (exNormal_not_CSI.compMsgs 1).card := by
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ exNormal_not_CSI.compMsgs 1 := by
        intro e he
        rw [EvidenceStruct.compMsgs, Finset.mem_biUnion]
        exact ⟨0, exNormal_not_CSI.mem_compTypes.mpr h10, he⟩
      exact le_trans (by decide) (Finset.card_le_card hsub)
    rcases h 1 with hc | ⟨e, heM, hsing⟩
    · omega
    · have he1 : e = 1 := by simp [exNormal_not_CSI] at heM; exact heM
      subst he1
      have h0mem : (0 : Fin 2) ∈ exNormal_not_CSI.Minv 1 := by
        rw [exNormal_not_CSI.mem_Minv]; decide
      rw [hsing, Finset.mem_singleton] at h0mem
      exact absurd h0mem (by decide)

/-- Explicit counterexample: 3-type minimal non-normal structure (`{0,1}`, `{0,2}`). -/
def exAll_not_Normal : EvidenceStruct (Fin 3) (Fin 2) where
  M
    | 0 => {0, 1}
    | 1 => {0}
    | 2 => {1}
  nonempty_M
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩
  effective
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩

lemma exAll_not_Normal_spec : ¬ exAll_not_Normal.IsNormal := by
  intro h
  obtain ⟨e, he, hsub⟩ := h 0
  fin_cases e
  · have h1 := hsub 1 (by decide)
    have : (1 : Fin 2) ∈ exAll_not_Normal.M 1 := h1 (by decide)
    simp [exAll_not_Normal] at this
  · have h2 := hsub 2 (by decide)
    have : (0 : Fin 2) ∈ exAll_not_Normal.M 2 := h2 (by decide)
    simp [exAll_not_Normal] at this

/-- **Lemma 2.1 (Structural Obstruction Lemma).**
Every finite evidence structure violating `(C_SI)` admits a distinguished type `θ₀`,
nonempty proper subset `S₀ ⊂neq Θ` with `θ₀ ∈ S₀`, and nonempty proper subset `E₀ ⊂neq E`
with `E₀ ⊆ M θ₀` satisfying commitment separability and universal leakage on `M θ₀`. -/
theorem structural_obstruction {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (hnot : ¬ S.SatisfiesCSI) :
    ∃ (θ₀ : Θ) (S₀ : Finset Θ) (E₀ : Finset E),
      θ₀ ∈ S₀ ∧ S₀.Nonempty ∧ S₀ ≠ Finset.univ ∧
      E₀.Nonempty ∧ E₀ ≠ Finset.univ ∧ E₀ ⊆ S.M θ₀ ∧
      (∀ θ ∈ S₀, S.M θ = S.M θ₀) ∧
      (∀ θ ∈ S₀, (S.M θ ∩ E₀).Nonempty) ∧
      (∀ θ, θ ∉ S₀ → (S.M θ \ E₀).Nonempty) ∧
      (∀ e ∈ S.M θ₀, ∃ θ₁, θ₁ ∉ S₀ ∧ e ∈ S.M θ₁) := by
  classical
  unfold EvidenceStruct.SatisfiesCSI at hnot
  push Not at hnot
  obtain ⟨θ_bad, hcard_ne1, hns_bad⟩ := hnot
  have hcard_ge2 : 2 ≤ (S.compMsgs θ_bad).card := by
    have hpos : 1 ≤ (S.compMsgs θ_bad).card := by
      obtain ⟨e, he⟩ := S.nonempty_M θ_bad
      exact Finset.card_pos.mpr ⟨e, S.M_subset_compMsgs θ_bad he⟩
    omega
  let Θ_ns : Finset Θ := (S.compTypes θ_bad).filter (fun θ => ¬ S.HasSingleton θ)
  have hΘns_ne : Θ_ns.Nonempty :=
    ⟨θ_bad, Finset.mem_filter.mpr ⟨S.self_mem_compTypes θ_bad, hns_bad⟩⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := Finset.exists_min_image Θ_ns (fun θ => (S.M θ).card) hΘns_ne
  have hθ₀_comp : θ₀ ∈ S.compTypes θ_bad := (Finset.mem_filter.mp hθ₀_mem).1
  have hθ₀_ns : ¬ S.HasSingleton θ₀ := (Finset.mem_filter.mp hθ₀_mem).2
  let K₀ : Finset Θ := Finset.univ.filter (fun θ => S.M θ = S.M θ₀)
  have hθ₀_K₀ : θ₀ ∈ K₀ := by simp [K₀]
  -- Key claim: every θ ∉ K₀ has a message outside M θ₀.
  have h_out_K₀ : ∀ θ, θ ∉ K₀ → (S.M θ \ S.M θ₀).Nonempty := by
    intro θ hnotK
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
    obtain ⟨e, he⟩ := S.nonempty_M θ
    have he₀ : e ∈ S.M θ₀ := h_empty he
    have hθ_comp : θ ∈ S.compTypes θ_bad := by
      rw [S.mem_compTypes] at hθ₀_comp ⊢
      exact S.sameComp_trans hθ₀_comp (Relation.ReflTransGen.single ⟨e, he₀, he⟩)
    have hθ_ne : θ ≠ θ₀ := by
      rintro rfl; exact hnotK hθ₀_K₀
    have hθ_ns : ¬ S.HasSingleton θ := by
      rintro ⟨e', he', hsing⟩
      have h0mem : θ₀ ∈ S.Minv e' := S.mem_Minv.mpr (h_empty he')
      rw [hsing, Finset.mem_singleton] at h0mem
      exact hθ_ne h0mem.symm
    have hθ_in_ns : θ ∈ Θ_ns := Finset.mem_filter.mpr ⟨hθ_comp, hθ_ns⟩
    have hcard_le : (S.M θ₀).card ≤ (S.M θ).card := hθ₀_min θ hθ_in_ns
    have heq : S.M θ = S.M θ₀ := Finset.eq_of_subset_of_card_le h_empty hcard_le
    exact hnotK (by simp [K₀, heq])
  -- Case split on whether some e₁ ∈ M θ₀ has Minv e₁ ⊆ K₀.
  by_cases hcase : ∃ e₁ ∈ S.M θ₀, S.Minv e₁ ⊆ K₀
  · -- Case 2: S₀ = {θ₀}, E₀ = {e₁}
    obtain ⟨e₁, he₁, hMinv_sub⟩ := hcase
    -- There exists a clone θ₁ ∈ K₀ \ {θ₀} since θ₀ has no singleton message.
    have h_clone : ∃ θ₁, θ₁ ∈ K₀ ∧ θ₁ ≠ θ₀ := by
      by_contra hno
      push Not at hno
      apply hθ₀_ns
      refine ⟨e₁, he₁, ?_⟩
      ext θ
      simp only [Finset.mem_singleton]
      constructor
      · intro hθ; exact hno θ (hMinv_sub hθ)
      · rintro rfl; exact S.mem_Minv.mpr he₁
    obtain ⟨θ₁, hθ₁_K, hθ₁_ne⟩ := h_clone
    have hMθ₁ : S.M θ₁ = S.M θ₀ := (Finset.mem_filter.mp hθ₁_K).2
    -- There exists e₂ ∈ M θ₀ \ {e₁}; otherwise (K₀, {e₁}) is a 1-message component.
    have h_e2 : ∃ e₂ ∈ S.M θ₀, e₂ ≠ e₁ := by
      by_contra hno
      push Not at hno
      have hM_eq : S.M θ₀ = {e₁} := by
        ext e; simp only [Finset.mem_singleton]
        exact ⟨fun he => hno e he, fun h => h ▸ he₁⟩
      -- Show compMsgs θ₀ = {e₁}, contradicting |compMsgs θ_bad| ≥ 2.
      have hcomp_sub : S.compTypes θ₀ ⊆ K₀ := by
        intro θ hθ
        rw [S.mem_compTypes] at hθ
        induction hθ with
        | refl => exact hθ₀_K₀
        | @tail b c _ hab ih =>
          obtain ⟨e, he_a, he_b⟩ := hab
          have hMa : S.M b = {e₁} := by
            have := (Finset.mem_filter.mp ih).2
            rw [this, hM_eq]
          rw [hMa, Finset.mem_singleton] at he_a
          subst he_a
          exact hMinv_sub (S.mem_Minv.mpr he_b)
      have hcm : S.compMsgs θ₀ = {e₁} := by
        ext e; simp only [EvidenceStruct.compMsgs, Finset.mem_biUnion, Finset.mem_singleton]
        constructor
        · rintro ⟨θ, hθ, heM⟩
          have hMθ : S.M θ = {e₁} := by
            rw [(Finset.mem_filter.mp (hcomp_sub hθ)).2, hM_eq]
          rwa [hMθ, Finset.mem_singleton] at heM
        · rintro rfl
          exact ⟨θ₀, S.self_mem_compTypes θ₀, he₁⟩
      have hcm_bad : S.compMsgs θ_bad = {e₁} := by
        rw [← S.compMsgs_eq_of_mem hθ₀_comp, hcm]
      rw [hcm_bad] at hcard_ge2
      simp at hcard_ge2
    obtain ⟨e₂, he₂, he₂_ne⟩ := h_e2
    refine ⟨θ₀, {θ₀}, {e₁}, by simp, ⟨θ₀, by simp⟩, ?_, ⟨e₁, by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro huniv
      have : θ₁ ∈ ({θ₀} : Finset Θ) := by rw [huniv]; exact Finset.mem_univ θ₁
      exact hθ₁_ne (Finset.mem_singleton.mp this)
    · intro huniv
      have : e₂ ∈ ({e₁} : Finset E) := by rw [huniv]; exact Finset.mem_univ e₂
      exact he₂_ne (Finset.mem_singleton.mp this)
    · exact Finset.singleton_subset_iff.mpr he₁
    · intro θ hθ; rw [Finset.mem_singleton.mp hθ]
    · intro θ hθ; rw [Finset.mem_singleton.mp hθ]
      exact ⟨e₁, Finset.mem_inter.mpr ⟨he₁, by simp⟩⟩
    · intro θ hθ
      by_cases hK : θ ∈ K₀
      · have hMθ : S.M θ = S.M θ₀ := (Finset.mem_filter.mp hK).2
        exact ⟨e₂, Finset.mem_sdiff.mpr ⟨hMθ ▸ he₂, by simp [he₂_ne]⟩⟩
      · obtain ⟨e, he⟩ := h_out_K₀ θ hK
        rw [Finset.mem_sdiff] at he
        refine ⟨e, Finset.mem_sdiff.mpr ⟨he.1, ?_⟩⟩
        simp only [Finset.mem_singleton]
        rintro rfl
        exact he.2 he₁
    · intro e he
      exact ⟨θ₁, by simp [hθ₁_ne], hMθ₁ ▸ he⟩
  · -- Case 1: S₀ = K₀, E₀ = M θ₀
    push Not at hcase
    have h_leak : ∀ e ∈ S.M θ₀, ∃ θ₁, θ₁ ∉ K₀ ∧ e ∈ S.M θ₁ := by
      intro e he
      have hnsub := hcase e he
      rw [Finset.not_subset] at hnsub
      obtain ⟨θ₁, hθ₁_Minv, hθ₁_notK⟩ := hnsub
      exact ⟨θ₁, hθ₁_notK, S.mem_Minv.mp hθ₁_Minv⟩
    obtain ⟨e_any, he_any⟩ := S.nonempty_M θ₀
    obtain ⟨θ_out, hθ_out_notK, _⟩ := h_leak e_any he_any
    obtain ⟨e_out, he_out⟩ := h_out_K₀ θ_out hθ_out_notK
    refine ⟨θ₀, K₀, S.M θ₀, hθ₀_K₀, ⟨θ₀, hθ₀_K₀⟩, ?_, S.nonempty_M θ₀, ?_, Finset.Subset.rfl,
      ?_, ?_, ?_, h_leak⟩
    · intro huniv
      exact hθ_out_notK (huniv ▸ Finset.mem_univ θ_out)
    · intro huniv
      exact (Finset.mem_sdiff.mp he_out).2 (huniv ▸ Finset.mem_univ e_out)
    · intro θ hθ; exact (Finset.mem_filter.mp hθ).2
    · intro θ hθ
      have hMθ : S.M θ = S.M θ₀ := (Finset.mem_filter.mp hθ).2
      rw [hMθ, Finset.inter_self]
      exact S.nonempty_M θ₀
    · exact h_out_K₀

/-- **Averaging Principle (A):** Under any PBE, if `S₀` shares message set `M θ₀`, then
some message `e* ∈ M θ₀` is sent on-path and has posterior belief `β(S₀ | e*) ≥ μ(S₀) / |M θ₀|`. -/
theorem averaging_principle {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    {S : EvidenceStruct Θ E} {μ : FullSupportPrior Θ} {uS uR : Θ → A → ℝ}
    {σ : Θ → E → ℝ} {g : E → ProbMeas A} {β : E → Θ → ℝ}
    (hpbe : IsPBE S μ uS uR σ g β)
    {θ₀ : Θ} {S₀ : Finset Θ} (hS₀_ne : S₀.Nonempty) (hM_eq : ∀ θ ∈ S₀, S.M θ = S.M θ₀) :
    ∃ e ∈ S.M θ₀,
      0 < (∑ θ, μ.μ θ * σ θ e) ∧
      (∑ θ ∈ S₀, μ.μ θ) / ((S.M θ₀).card : ℝ) ≤ ∑ θ ∈ S₀, β e θ := by
  have hstrat := hpbe.1.1
  have hbayes := hpbe.2.2.1
  have hcard_pos : (0 : ℝ) < ((S.M θ₀).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (S.nonempty_M θ₀))
  have hμS₀_pos : 0 < ∑ θ ∈ S₀, μ.μ θ :=
    Finset.sum_pos (fun θ _ => μ.pos θ) hS₀_ne
  set δ : ℝ := (∑ θ ∈ S₀, μ.μ θ) / ((S.M θ₀).card : ℝ)
  have hδ_pos : 0 < δ := div_pos hμS₀_pos hcard_pos
  have hsum_eq : ∑ e ∈ S.M θ₀, ∑ θ ∈ S₀, μ.μ θ * σ θ e = ∑ θ ∈ S₀, μ.μ θ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ hθ => ?_
    rw [← Finset.mul_sum]
    have h1 : ∑ e ∈ S.M θ₀, σ θ e = 1 := by
      rw [← hstrat.2.1 θ]
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro e _ he
      exact hstrat.2.2 θ e (by rwa [hM_eq θ hθ])
    rw [h1, mul_one]
  -- By pigeonhole, some e ∈ M θ₀ receives mass ≥ δ from S₀.
  have hex : ∃ e ∈ S.M θ₀, δ ≤ ∑ θ ∈ S₀, μ.μ θ * σ θ e := by
    by_contra hno
    push Not at hno
    have hlt : ∑ e ∈ S.M θ₀, ∑ θ ∈ S₀, μ.μ θ * σ θ e < ∑ _e ∈ S.M θ₀, δ :=
      Finset.sum_lt_sum_of_nonempty (S.nonempty_M θ₀) hno
    rw [Finset.sum_const, nsmul_eq_mul, hsum_eq] at hlt
    have hcancel : ((S.M θ₀).card : ℝ) * δ = ∑ θ ∈ S₀, μ.μ θ :=
      mul_div_cancel₀ _ hcard_pos.ne'
    linarith
  obtain ⟨e, heM, he_ge⟩ := hex
  set p : ℝ := ∑ θ, μ.μ θ * σ θ e
  have hp_ge : ∑ θ ∈ S₀, μ.μ θ * σ θ e ≤ p :=
    Finset.sum_le_univ_sum_of_nonneg (fun θ => mul_nonneg (μ.nonneg θ) (hstrat.1 θ e))
  have hp_pos : 0 < p := lt_of_lt_of_le hδ_pos (le_trans he_ge hp_ge)
  have hp_le1 : p ≤ 1 := by
    calc p = ∑ θ, μ.μ θ * σ θ e := rfl
      _ ≤ ∑ θ, μ.μ θ * 1 := by
        refine Finset.sum_le_sum fun θ _ => ?_
        have hσ_le1 : σ θ e ≤ 1 := by
          rw [← hstrat.2.1 θ]
          exact Finset.single_le_sum (fun e' _ => hstrat.1 θ e') (Finset.mem_univ e)
        exact mul_le_mul_of_nonneg_left hσ_le1 (μ.nonneg θ)
      _ = 1 := by simp [μ.sum_one]
  refine ⟨e, heM, hp_pos, ?_⟩
  have hβ_sum : ∑ θ ∈ S₀, β e θ = (∑ θ ∈ S₀, μ.μ θ * σ θ e) / p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun θ _ => hbayes e hp_pos θ
  rw [hβ_sum]
  calc δ = δ / 1 := (div_one δ).symm
    _ ≤ (∑ θ ∈ S₀, μ.μ θ * σ θ e) / p := by
      rw [div_le_div_iff₀ zero_lt_one hp_pos]
      nlinarith

/-! ## Section 3: Theorem 1 (Regime I — Universal Zero Value of Commitment) -/

/-- Conic Farkas lemma over arbitrary finite index types `I, J`, derived directly from
`EconCSLib.LinearAlgebra.farkas_lemma`. -/
lemma conic_farkas {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : I → J → ℝ) (c : J → ℝ)
    (hdual : ∀ x : J → ℝ, (∀ i, 0 ≤ ∑ j, A i j * x j) → 0 ≤ ∑ j, c j * x j) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, ∑ i, u i * A i j = c j) := by
  let eJ := Fintype.equivFin J
  let A' : I → Fin (Fintype.card J) → ℝ := fun i k => A i (eJ.symm k)
  let c' : Fin (Fintype.card J) → ℝ := fun k => c (eJ.symm k)
  let b' : I → ℝ := fun _ => 0
  have hS : EconCSLib.LinearAlgebra.IsFeasible A' b' := by
    refine ⟨fun _ => 0, fun i => ?_⟩
    simp [EconCSLib.LinearAlgebra.rowEval, b']
  have hprimal : ∀ x' : Fin (Fintype.card J) → ℝ,
      (∀ i, b' i ≤ ∑ k, A' i k * x' k) → (0 : ℝ) ≤ ∑ k, c' k * x' k := by
    intro x' hx'
    let x : J → ℝ := fun j => x' (eJ j)
    have hsumA : ∀ i, ∑ j, A i j * x j = ∑ k, A' i k * x' k := fun i => by
      refine Fintype.sum_equiv eJ _ _ fun j => ?_
      simp [A', x]
    have hsumC : ∑ j, c j * x j = ∑ k, c' k * x' k := by
      refine Fintype.sum_equiv eJ _ _ fun j => ?_
      simp [c', x]
    rw [← hsumC]
    exact hdual x (fun i => by rw [hsumA i]; exact hx' i)
  obtain ⟨u, hu_nn, hu_eq, _⟩ :=
    (EconCSLib.LinearAlgebra.farkas_lemma A' b' c' 0 hS).mp hprimal
  refine ⟨u, hu_nn, fun j => ?_⟩
  have h := hu_eq (eJ j)
  simpa [A', c'] using h

/-- Secant slope `(h y - h x) / (y - x)`. -/
noncomputable def sec (h : ℝ → ℝ) (x y : ℝ) : ℝ := (h y - h x) / (y - x)

lemma sec_anti_of_concave {h : ℝ → ℝ} {lo hi x y z : ℝ}
    (hc : ConcaveOn ℝ (Set.Icc lo hi) h)
    (hx : x ∈ Set.Icc lo hi) (hz : z ∈ Set.Icc lo hi)
    (hxy : x < y) (hyz : y < z) :
    sec h x z ≤ sec h x y ∧ sec h y z ≤ sec h x z ∧ sec h y z ≤ sec h x y := by
  have hxz : 0 < z - x := by linarith
  have hxy0 : 0 < y - x := by linarith
  have hyz0 : 0 < z - y := by linarith
  set a : ℝ := (z - y) / (z - x)
  set b : ℝ := (y - x) / (z - x)
  have ha : 0 ≤ a := div_nonneg hyz0.le hxz.le
  have hb : 0 ≤ b := div_nonneg hxy0.le hxz.le
  have hab : a + b = 1 := by
    simp only [a, b]; rw [← add_div]; field_simp; ring
  have hy_eq : a * x + b * z = y := by
    simp only [a, b]; field_simp; ring
  have hineq := hc.2 hx hz ha hb hab
  simp only [smul_eq_mul, hy_eq] at hineq
  have hcross : (z - y) * h x + (y - x) * h z ≤ (z - x) * h y := by
    have h1 := mul_le_mul_of_nonneg_left hineq hxz.le
    have h2 : (z - x) * (a * h x + b * h z) = (z - y) * h x + (y - x) * h z := by
      simp only [a, b]; field_simp
    linarith
  have h1 : sec h x z ≤ sec h x y := by
    unfold sec
    rw [div_le_div_iff₀ hxz hxy0]
    nlinarith
  have h2 : sec h y z ≤ sec h x z := by
    unfold sec
    rw [div_le_div_iff₀ hyz0 hxz]
    nlinarith
  exact ⟨h1, h2, le_trans h2 h1⟩

/-- Interior left derivative `D⁻ h c` on `[lo, hi]`. -/
noncomputable def leftDeriv (h : ℝ → ℝ) (lo c : ℝ) : ℝ :=
  sInf ((fun x => sec h x c) '' Set.Ico lo c)

/-- Interior right derivative `D⁺ h c` on `[lo, hi]`. -/
noncomputable def rightDeriv (h : ℝ → ℝ) (hi c : ℝ) : ℝ :=
  sSup ((fun y => sec h c y) '' Set.Ioc c hi)

lemma leftDeriv_le_sec {h : ℝ → ℝ} {lo hi c x : ℝ}
    (hc : ConcaveOn ℝ (Set.Icc lo hi) h) (hlo : lo < c) (hhi : c < hi)
    (hx : x ∈ Set.Ico lo c) :
    leftDeriv h lo c ≤ sec h x c := by
  apply csInf_le
  · refine ⟨sec h c hi, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    exact (sec_anti_of_concave hc ⟨hx'.1, le_trans hx'.2.le hhi.le⟩ ⟨le_trans hlo.le hhi.le, le_rfl⟩
      hx'.2 hhi).2.2
  · exact ⟨x, hx, rfl⟩

lemma sec_le_rightDeriv {h : ℝ → ℝ} {lo hi c y : ℝ}
    (hc : ConcaveOn ℝ (Set.Icc lo hi) h) (hlo : lo < c) (hhi : c < hi)
    (hy : y ∈ Set.Ioc c hi) :
    sec h c y ≤ rightDeriv h hi c := by
  apply le_csSup
  · refine ⟨sec h lo c, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    exact (sec_anti_of_concave hc ⟨le_rfl, le_trans hlo.le hhi.le⟩ ⟨le_trans hlo.le hy'.1.le, hy'.2⟩
      hlo hy'.1).2.2
  · exact ⟨y, hy, rfl⟩

lemma rightDeriv_le_leftDeriv {h : ℝ → ℝ} {lo hi c : ℝ}
    (hc : ConcaveOn ℝ (Set.Icc lo hi) h) (hlo : lo < c) (hhi : c < hi) :
    rightDeriv h hi c ≤ leftDeriv h lo c := by
  have hneR : ((fun y => sec h c y) '' Set.Ioc c hi).Nonempty := ⟨sec h c hi, hi, ⟨hhi, le_rfl⟩, rfl⟩
  have hneL : ((fun x => sec h x c) '' Set.Ico lo c).Nonempty := ⟨sec h lo c, lo, ⟨le_rfl, hlo⟩, rfl⟩
  refine csSup_le hneR ?_
  rintro _ ⟨y, hy, rfl⟩
  refine le_csInf hneL ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (sec_anti_of_concave hc ⟨hx.1, le_trans hx.2.le hhi.le⟩
    ⟨le_trans hlo.le hy.1.le, hy.2⟩ hx.2 hy.1).2.2

/-- Every `d ∈ [D⁺ h c, D⁻ h c]` is a supergradient of concave `h` at `c ∈ (lo, hi)`. -/
lemma concave_supergrad {h : ℝ → ℝ} {lo hi c d y : ℝ}
    (hc : ConcaveOn ℝ (Set.Icc lo hi) h) (hlo : lo < c) (hhi : c < hi)
    (hdR : rightDeriv h hi c ≤ d) (hdL : d ≤ leftDeriv h lo c)
    (hy : y ∈ Set.Icc lo hi) :
    h y ≤ h c + d * (y - c) := by
  rcases lt_trichotomy y c with hlt | rfl | hgt
  · have hs : d ≤ sec h y c := le_trans hdL (leftDeriv_le_sec hc hlo hhi ⟨hy.1, hlt⟩)
    unfold sec at hs
    have hpos : 0 < c - y := sub_pos.mpr hlt
    rw [le_div_iff₀ hpos] at hs
    linarith
  · simp
  · have hs : sec h c y ≤ d := le_trans (sec_le_rightDeriv hc hlo hhi ⟨hgt, hy.2⟩) hdR
    unfold sec at hs
    have hpos : 0 < y - c := sub_pos.mpr hgt
    rw [div_le_iff₀ hpos] at hs
    linarith

/-- Elementary ε-δ right directional derivative bound at interior `c ∈ (lo, hi)`. -/
lemma concave_dir_deriv_interior {h : ℝ → ℝ} {lo hi c z ε : ℝ}
    (hc : ConcaveOn ℝ (Set.Icc lo hi) h) (hlo : lo < c) (hhi : c < hi) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      c + t * z ∈ Set.Icc lo hi ∧
      (if 0 ≤ z then rightDeriv h hi c * z else leftDeriv h lo c * z) - ε
        ≤ (h (c + t * z) - h c) / t := by
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · -- z < 0: use leftDeriv = sInf
    have hneg_pos : 0 < -z := neg_pos.mpr hz_neg
    have hneL : ((fun x => sec h x c) '' Set.Ico lo c).Nonempty := ⟨sec h lo c, lo, ⟨le_rfl, hlo⟩, rfl⟩
    have hlt : leftDeriv h lo c < leftDeriv h lo c + ε / (-z) := by
      have : 0 < ε / (-z) := div_pos hε hneg_pos
      linarith
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := (csInf_lt_iff
      ⟨sec h c hi, by
        rintro _ ⟨x', hx', rfl⟩
        exact (sec_anti_of_concave hc ⟨hx'.1, le_trans hx'.2.le hhi.le⟩
          ⟨le_trans hlo.le hhi.le, le_rfl⟩ hx'.2 hhi).2.2⟩ hneL).mp hlt
    have hδ_pos : 0 < (c - x₀) / (-z) := div_pos (sub_pos.mpr hx₀.2) hneg_pos
    refine ⟨(c - x₀) / (-z), hδ_pos, fun t ht0 htδ => ?_⟩
    have htz_lt : t * (-z) < c - x₀ := (lt_div_iff₀ hneg_pos).mp htδ
    have hct_gt : x₀ < c + t * z := by linarith
    have hct_lt : c + t * z < c := by nlinarith
    have hct_mem : c + t * z ∈ Set.Icc lo hi := ⟨by linarith [hx₀.1], by linarith⟩
    refine ⟨hct_mem, ?_⟩
    rw [if_neg (not_le.mpr hz_neg)]
    have hsec_le : sec h (c + t * z) c ≤ sec h x₀ c :=
      (sec_anti_of_concave hc ⟨hx₀.1, le_trans hx₀.2.le hhi.le⟩
        ⟨hlo.le, hhi.le⟩ hct_gt hct_lt).2.1
    have hsec_lt : sec h (c + t * z) c < leftDeriv h lo c + ε / (-z) := lt_of_le_of_lt hsec_le hx₀_lt
    have hrel : (h (c + t * z) - h c) / t = sec h (c + t * z) c * z := by
      unfold sec
      have ht_ne : t ≠ 0 := ht0.ne'
      have hz_ne : z ≠ 0 := hz_neg.ne
      field_simp
      ring
    rw [hrel]
    have hmul := mul_le_mul_of_nonpos_right hsec_lt.le hz_neg.le
    have heq : (leftDeriv h lo c + ε / (-z)) * z = leftDeriv h lo c * z - ε := by
      have hz_ne : z ≠ 0 := hz_neg.ne
      field_simp
      ring
    linarith
  · -- z = 0
    refine ⟨1, one_pos, fun t _ _ => ?_⟩
    simp only [mul_zero, add_zero, sub_self, zero_div, le_refl, ↓reduceIte]
    exact ⟨⟨hlo.le, hhi.le⟩, by linarith⟩
  · -- z > 0: use rightDeriv = sSup
    have hneR : ((fun y => sec h c y) '' Set.Ioc c hi).Nonempty := ⟨sec h c hi, hi, ⟨hhi, le_rfl⟩, rfl⟩
    have hlt : rightDeriv h hi c - ε / z < rightDeriv h hi c := by
      have : 0 < ε / z := div_pos hε hz_pos
      linarith
    obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀_gt⟩ := (lt_csSup_iff
      ⟨sec h lo c, by
        rintro _ ⟨y', hy', rfl⟩
        exact (sec_anti_of_concave hc ⟨le_rfl, le_trans hlo.le hhi.le⟩
          ⟨le_trans hlo.le hy'.1.le, hy'.2⟩ hlo hy'.1).2.2⟩ hneR).mp hlt
    have hδ_pos : 0 < (y₀ - c) / z := div_pos (sub_pos.mpr hy₀.1) hz_pos
    refine ⟨(y₀ - c) / z, hδ_pos, fun t ht0 htδ => ?_⟩
    have htz_lt : t * z < y₀ - c := (lt_div_iff₀ hz_pos).mp htδ
    have hct_gt : c < c + t * z := by nlinarith
    have hct_lt : c + t * z < y₀ := by linarith
    have hct_mem : c + t * z ∈ Set.Icc lo hi := ⟨by linarith, by linarith [hy₀.2]⟩
    refine ⟨hct_mem, ?_⟩
    rw [if_pos hz_pos.le]
    have hsec_ge : sec h c y₀ ≤ sec h c (c + t * z) :=
      (sec_anti_of_concave hc ⟨hlo.le, hhi.le⟩ ⟨le_trans hlo.le hy₀.1.le, hy₀.2⟩
        hct_gt hct_lt).1
    have hsec_gt : rightDeriv h hi c - ε / z < sec h c (c + t * z) := lt_of_lt_of_le hy₀_gt hsec_ge
    have hrel : (h (c + t * z) - h c) / t = sec h c (c + t * z) * z := by
      unfold sec
      have ht_ne : t ≠ 0 := ht0.ne'
      have hz_ne : z ≠ 0 := hz_pos.ne'
      field_simp
      ring
    rw [hrel]
    have hmul := mul_le_mul_of_nonneg_right hsec_gt.le hz_pos.le
    have heq : (rightDeriv h hi c - ε / z) * z = rightDeriv h hi c * z - ε := by
      have hz_ne : z ≠ 0 := hz_pos.ne'
      field_simp
    linarith

/-- Boundary supergradient & ε-δ directional derivative at `lo`. -/
lemma concave_supergrad_lo {h : ℝ → ℝ} {lo hi y : ℝ}
    (hbdd : BddAbove ((fun z => sec h lo z) '' Set.Ioc lo hi))
    (hy : y ∈ Set.Icc lo hi) :
    h y ≤ h lo + rightDeriv h hi lo * (y - lo) := by
  rcases eq_or_lt_of_le hy.1 with rfl | hgt
  · simp
  · have hs : sec h lo y ≤ rightDeriv h hi lo := le_csSup hbdd ⟨y, ⟨hgt, hy.2⟩, rfl⟩
    unfold sec at hs
    have hpos : 0 < y - lo := sub_pos.mpr hgt
    rw [div_le_iff₀ hpos] at hs
    linarith

lemma concave_dir_deriv_lo {h : ℝ → ℝ} {lo hi z ε : ℝ}
    (hc : ConcaveOn ℝ (Set.Icc lo hi) h) (hlo_hi : lo < hi)
    (hbdd : BddAbove ((fun y => sec h lo y) '' Set.Ioc lo hi))
    (hz : 0 ≤ z) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      lo + t * z ∈ Set.Icc lo hi ∧
      rightDeriv h hi lo * z - ε ≤ (h (lo + t * z) - h lo) / t := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · refine ⟨1, one_pos, fun t _ _ => ?_⟩
    simp only [mul_zero, add_zero, sub_self, zero_div]
    exact ⟨⟨le_rfl, hlo_hi.le⟩, by linarith⟩
  · have hneR : ((fun y => sec h lo y) '' Set.Ioc lo hi).Nonempty := ⟨sec h lo hi, hi, ⟨hlo_hi, le_rfl⟩, rfl⟩
    have hlt : rightDeriv h hi lo - ε / z < rightDeriv h hi lo := by
      have : 0 < ε / z := div_pos hε hz_pos
      linarith
    obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀_gt⟩ := (lt_csSup_iff hbdd hneR).mp hlt
    have hδ_pos : 0 < (y₀ - lo) / z := div_pos (sub_pos.mpr hy₀.1) hz_pos
    refine ⟨(y₀ - lo) / z, hδ_pos, fun t ht0 htδ => ?_⟩
    have htz_lt : t * z < y₀ - lo := (lt_div_iff₀ hz_pos).mp htδ
    have hct_gt : lo < lo + t * z := by nlinarith
    have hct_lt : lo + t * z < y₀ := by linarith
    refine ⟨⟨by linarith, by linarith [hy₀.2]⟩, ?_⟩
    have hsec_ge : sec h lo y₀ ≤ sec h lo (lo + t * z) :=
      (sec_anti_of_concave hc ⟨le_rfl, hlo_hi.le⟩ ⟨hy₀.1.le, hy₀.2⟩ hct_gt hct_lt).1
    have hsec_gt : rightDeriv h hi lo - ε / z < sec h lo (lo + t * z) := lt_of_lt_of_le hy₀_gt hsec_ge
    have hrel : (h (lo + t * z) - h lo) / t = sec h lo (lo + t * z) * z := by
      unfold sec
      have ht_ne : t ≠ 0 := ht0.ne'
      have hz_ne : z ≠ 0 := hz_pos.ne'
      field_simp
      ring
    rw [hrel]
    have hmul := mul_le_mul_of_nonneg_right hsec_gt.le hz_pos.le
    have heq : (rightDeriv h hi lo - ε / z) * z = rightDeriv h hi lo * z - ε := by
      have hz_ne : z ≠ 0 := hz_pos.ne'
      field_simp
    linarith

/-- Boundary supergradient & ε-δ directional derivative at `hi`. -/
lemma concave_supergrad_hi {h : ℝ → ℝ} {lo hi x : ℝ}
    (hbdd : BddBelow ((fun z => sec h z hi) '' Set.Ico lo hi))
    (hx : x ∈ Set.Icc lo hi) :
    h x ≤ h hi + leftDeriv h lo hi * (x - hi) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp
  · have hs : leftDeriv h lo hi ≤ sec h x hi := csInf_le hbdd ⟨x, ⟨hx.1, hlt⟩, rfl⟩
    unfold sec at hs
    have hpos : 0 < hi - x := sub_pos.mpr hlt
    rw [le_div_iff₀ hpos] at hs
    linarith

lemma concave_dir_deriv_hi {h : ℝ → ℝ} {lo hi z ε : ℝ}
    (hc : ConcaveOn ℝ (Set.Icc lo hi) h) (hlo_hi : lo < hi)
    (hbdd : BddBelow ((fun x => sec h x hi) '' Set.Ico lo hi))
    (hz : z ≤ 0) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      hi + t * z ∈ Set.Icc lo hi ∧
      leftDeriv h lo hi * z - ε ≤ (h (hi + t * z) - h hi) / t := by
  rcases eq_or_lt_of_le hz with rfl | hz_neg
  · refine ⟨1, one_pos, fun t _ _ => ?_⟩
    simp only [mul_zero, add_zero, sub_self, zero_div]
    exact ⟨⟨hlo_hi.le, le_rfl⟩, by linarith⟩
  · have hneg_pos : 0 < -z := neg_pos.mpr hz_neg
    have hneL : ((fun x => sec h x hi) '' Set.Ico lo hi).Nonempty := ⟨sec h lo hi, lo, ⟨le_rfl, hlo_hi⟩, rfl⟩
    have hlt : leftDeriv h lo hi < leftDeriv h lo hi + ε / (-z) := by
      have : 0 < ε / (-z) := div_pos hε hneg_pos
      linarith
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := (csInf_lt_iff hbdd hneL).mp hlt
    have hδ_pos : 0 < (hi - x₀) / (-z) := div_pos (sub_pos.mpr hx₀.2) hneg_pos
    refine ⟨(hi - x₀) / (-z), hδ_pos, fun t ht0 htδ => ?_⟩
    have htz_lt : t * (-z) < hi - x₀ := (lt_div_iff₀ hneg_pos).mp htδ
    have hct_gt : x₀ < hi + t * z := by linarith
    have hct_lt : hi + t * z < hi := by nlinarith
    refine ⟨⟨by linarith [hx₀.1], by linarith⟩, ?_⟩
    have hsec_le : sec h (hi + t * z) hi ≤ sec h x₀ hi :=
      (sec_anti_of_concave hc ⟨hx₀.1, hx₀.2.le⟩ ⟨hlo_hi.le, le_rfl⟩ hct_gt hct_lt).2.1
    have hsec_lt : sec h (hi + t * z) hi < leftDeriv h lo hi + ε / (-z) := lt_of_le_of_lt hsec_le hx₀_lt
    have hrel : (h (hi + t * z) - h hi) / t = sec h (hi + t * z) hi * z := by
      unfold sec
      have ht_ne : t ≠ 0 := ht0.ne'
      have hz_ne : z ≠ 0 := hz_neg.ne
      field_simp
      ring
    rw [hrel]
    have hmul := mul_le_mul_of_nonpos_right hsec_lt.le hz_neg.le
    have heq : (leftDeriv h lo hi + ε / (-z)) * z = leftDeriv h lo hi * z - ε := by
      have hz_ne : z ≠ 0 := hz_neg.ne
      field_simp
      ring
    linarith

/-- Jensen's inequality for arbitrary Borel probability measures `ν : ProbMeas A`,
continuous concave `h` on `[lo, hi]`, and measurable `φ : A → [lo, hi]`. -/
lemma jensen_concave_Icc {A : Type*} [MeasurableSpace A]
    (ν : ProbMeas A) {lo hi : ℝ} {φ : A → ℝ} {h : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ_mem : ∀ a, φ a ∈ Set.Icc lo hi)
    (hh_cont : ContinuousOn h (Set.Icc lo hi)) (hh_conc : ConcaveOn ℝ (Set.Icc lo hi) h) :
    expU ν (fun a => h (φ a)) ≤ h (expU ν φ) := by
  have hφ_int : Integrable φ ν.1 :=
    integrable_of_bounded_measurable ν hφ_meas (B := max |lo| |hi|) fun a => by
      have h1 := (hφ_mem a).1; have h2 := (hφ_mem a).2
      rw [abs_le]
      constructor
      · exact le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le lo])
      · exact le_trans h2 (le_trans (le_abs_self hi) (le_max_right _ _))
  -- Use ν.1 univ = 1 to get lo ≤ hi
  have hlo_hi : lo ≤ hi := by
    have h1 : lo ≤ expU ν φ := const_le_expU ν hφ_int (fun a => (hφ_mem a).1)
    have h2 : expU ν φ ≤ hi := expU_le_const ν hφ_int (fun a => (hφ_mem a).2)
    exact le_trans h1 h2
  have hx_mem : expU ν φ ∈ Set.Icc lo hi :=
    ⟨const_le_expU ν hφ_int (fun a => (hφ_mem a).1),
     expU_le_const ν hφ_int (fun a => (hφ_mem a).2)⟩
  -- Measurability & boundedness of h ∘ φ
  have hhφ_int : Integrable (fun a => h (φ a)) ν.1 := by
    obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn ⟨lo, le_rfl, hlo_hi⟩ hh_cont
    obtain ⟨x_min, _, hx_min⟩ := isCompact_Icc.exists_isMinOn ⟨lo, le_rfl, hlo_hi⟩ hh_cont
    -- Extend h to a continuous function on ℝ via clamping to [lo, hi]
    let clamp : ℝ → ℝ := fun x => min hi (max lo x)
    have hclamp_cont : Continuous clamp := continuous_const.min (continuous_const.max continuous_id)
    have hclamp_mem : ∀ x, clamp x ∈ Set.Icc lo hi := fun x => by
      simp only [clamp, Set.mem_Icc]
      exact ⟨le_min hlo_hi (le_max_left _ _), min_le_left _ _⟩
    have hcomp_cont : Continuous (fun x => h (clamp x)) :=
      hh_cont.comp_continuous hclamp_cont hclamp_mem
    have hcomp_eq : (fun a => h (φ a)) = (fun a => h (clamp (φ a))) := by
      funext a
      have h1 := (hφ_mem a).1; have h2 := (hφ_mem a).2
      simp [clamp, max_eq_right h1, min_eq_right h2]
    rw [hcomp_eq]
    refine integrable_of_bounded_measurable ν (hcomp_cont.measurable.comp hφ_meas)
      (B := max |h x_min| |h x_max|) fun a => ?_
    have hm := hclamp_mem (φ a)
    have hlo_b : h x_min ≤ h (clamp (φ a)) := hx_min hm
    have hhi_b : h (clamp (φ a)) ≤ h x_max := hx_max hm
    rw [abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (h x_min)])
    · exact le_trans hhi_b (le_trans (le_abs_self _) (le_max_right _ _))
  set x₀ := expU ν φ
  rcases eq_or_lt_of_le hx_mem.1 with h_eq_lo | h_gt_lo
  · -- x₀ = lo: φ = lo a.e.
    have hae : (fun _ => lo) =ᵐ[ν.1] φ :=
      ae_eq_of_le_and_expU_ge ν (integrable_const lo) hφ_int (fun a => (hφ_mem a).1)
        (by rw [expU_const]; exact h_eq_lo.ge)
    have hh_ae : (fun a => h (φ a)) =ᵐ[ν.1] fun _ => h lo := by
      filter_upwards [hae] with a ha; rw [← ha]
    rw [expU_congr_ae ν hh_ae, expU_const, h_eq_lo]
  · rcases eq_or_lt_of_le hx_mem.2 with h_eq_hi | h_lt_hi
    · -- x₀ = hi: φ = hi a.e.
      have hae : φ =ᵐ[ν.1] (fun _ => hi) :=
        ae_eq_of_le_and_expU_ge ν hφ_int (integrable_const hi) (fun a => (hφ_mem a).2)
          (by rw [expU_const]; exact h_eq_hi.ge)
      have hh_ae : (fun a => h (φ a)) =ᵐ[ν.1] fun _ => h hi := by
        filter_upwards [hae] with a ha; rw [ha]
      rw [expU_congr_ae ν hh_ae, expU_const, h_eq_hi]
    · -- Interior lo < x₀ < hi: supporting line at x₀
      set d := rightDeriv h hi x₀
      have hsup : ∀ a, h (φ a) ≤ h x₀ + d * (φ a - x₀) := fun a =>
        concave_supergrad hh_conc h_gt_lo h_lt_hi le_rfl
          (rightDeriv_le_leftDeriv hh_conc h_gt_lo h_lt_hi) (hφ_mem a)
      have hsub_int : Integrable (fun a => φ a - x₀) ν.1 := hφ_int.sub (integrable_const x₀)
      have hmul_int : Integrable (fun a => d * (φ a - x₀)) ν.1 := hsub_int.const_mul d
      have hint_rhs : Integrable (fun a => h x₀ + d * (φ a - x₀)) ν.1 :=
        (integrable_const (h x₀)).add hmul_int
      calc expU ν (fun a => h (φ a))
          ≤ expU ν (fun a => h x₀ + d * (φ a - x₀)) := expU_mono ν hhφ_int hint_rhs hsup
        _ = h x₀ + d * (expU ν φ - x₀) := by
          rw [expU_add ν (integrable_const (h x₀)) hmul_int,
              expU_const, expU_const_mul, expU_sub ν hφ_int (integrable_const x₀), expU_const]
        _ = h x₀ := by simp [x₀]

/-- **Regime I preference class `U_{1D-aff-conc}`** (matches `research.md` Theorem 1 verbatim). -/
structure InRegime1 {Θ A : Type*} [MeasurableSpace A]
    (uS uR : Θ → A → ℝ) where
  lo : ℝ
  hi : ℝ
  h_le : lo ≤ hi
  φ : A → ℝ
  hφ_meas : Measurable φ
  hφ_mem : ∀ a, φ a ∈ Set.Icc lo hi
  s : Θ → ℝ
  c : Θ → ℝ
  h_uS : ∀ θ a, uS θ a = s θ * φ a + c θ
  h_uR_meas : ∀ θ, Measurable (uR θ)
  h_uR_bdd : ∀ θ, ∃ B, ∀ a, |uR θ a| ≤ B
  h : Θ → ℝ → ℝ
  h_cont : ∀ θ, ContinuousOn (h θ) (Set.Icc lo hi)
  h_conc : ∀ θ, ConcaveOn ℝ (Set.Icc lo hi) (h θ)
  γ : ℝ → ProbMeas A
  hγ_φ : ∀ x ∈ Set.Icc lo hi, expU (γ x) φ = x
  hγ_uR : ∀ x ∈ Set.Icc lo hi, ∀ θ, expU (γ x) (uR θ) = h θ x
  h_ub : ∀ θ a, uR θ a ≤ h θ (φ a)

/-- Continuity of `Finset.sup'` and `Finset.inf'` of continuous functions. -/
lemma continuousOn_finset_sup' {X ι : Type*} [TopologicalSpace X] {s : Set X}
    (I : Finset ι) (hI : I.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x => I.sup' hI (fun i => f i x)) s := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfa : ContinuousOn (f a) s := hf a (Finset.mem_cons_self a t)
    have hft : ContinuousOn (fun x => t.sup' ht (fun i => f i x)) s :=
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have heq : (fun x => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun i => f i x)) =
        (fun x => (f a x) ⊔ (t.sup' ht (fun i => f i x))) := by
      funext x; exact Finset.sup'_cons ht (fun i => f i x)
    rw [heq]
    exact hfa.sup hft

lemma continuousOn_finset_inf' {X ι : Type*} [TopologicalSpace X] {s : Set X}
    (I : Finset ι) (hI : I.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x => I.inf' hI (fun i => f i x)) s := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfa : ContinuousOn (f a) s := hf a (Finset.mem_cons_self a t)
    have hft : ContinuousOn (fun x => t.inf' ht (fun i => f i x)) s :=
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have heq : (fun x => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (fun i => f i x)) =
        (fun x => (f a x) ⊓ (t.inf' ht (fun i => f i x))) := by
      funext x; exact Finset.inf'_cons ht (fun i => f i x)
    rw [heq]
    exact hfa.inf hft

lemma continuousOn_finset_sum' {X ι : Type*} [TopologicalSpace X] {s : Set X}
    (I : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Peak interval `[p_lo, p_hi]` of a continuous concave function on `[lo, hi]`, plus monotonicity
on `[lo, p_lo]` and antitonicity on `[p_hi, hi]`. -/
lemma concave_peak_interval {h : ℝ → ℝ} {lo hi : ℝ} (hle : lo ≤ hi)
    (hcont : ContinuousOn h (Set.Icc lo hi)) (hconc : ConcaveOn ℝ (Set.Icc lo hi) h) :
    ∃ p_lo p_hi : ℝ,
      lo ≤ p_lo ∧ p_lo ≤ p_hi ∧ p_hi ≤ hi ∧
      (∀ x ∈ Set.Icc p_lo p_hi, ∀ y ∈ Set.Icc lo hi, h y ≤ h x) ∧
      (∀ x ∈ Set.Icc lo hi, x < p_lo → h x < h p_lo) ∧
      (∀ x ∈ Set.Icc lo hi, p_hi < x → h x < h p_hi) ∧
      (∀ x y, lo ≤ x → x ≤ y → y ≤ p_lo → h x ≤ h y) ∧
      (∀ x y, p_hi ≤ x → x ≤ y → y ≤ hi → h y ≤ h x) := by
  obtain ⟨x_star, hx_star_mem, hx_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨lo, le_rfl, hle⟩ hcont
  set M := h x_star
  let P : Set ℝ := { x ∈ Set.Icc lo hi | h x = M }
  have hP_ne : P.Nonempty := ⟨x_star, hx_star_mem, rfl⟩
  have hP_closed : IsClosed P := by
    have h1 : P = Set.Icc lo hi ∩ (h ⁻¹' {M}) := rfl
    rw [h1]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hP_bddB : BddBelow P := ⟨lo, fun x hx => hx.1.1⟩
  have hP_bddA : BddAbove P := ⟨hi, fun x hx => hx.1.2⟩
  set p_lo := sInf P
  set p_hi := sSup P
  have hp_lo_mem : p_lo ∈ P := hP_closed.csInf_mem hP_ne hP_bddB
  have hp_hi_mem : p_hi ∈ P := hP_closed.csSup_mem hP_ne hP_bddA
  have hp_le : p_lo ≤ p_hi :=
    le_trans (csInf_le hP_bddB ⟨hx_star_mem, rfl⟩) (le_csSup hP_bddA ⟨hx_star_mem, rfl⟩)
  refine ⟨p_lo, p_hi, hp_lo_mem.1.1, hp_le, hp_hi_mem.1.2, ?_, ?_, ?_, ?_, ?_⟩
  · -- Every x ∈ [p_lo, p_hi] maximizes h on [lo, hi]
    intro x hx y hy
    have hM_le : M ≤ h x := by
      rcases eq_or_lt_of_le hp_le with h_eq | h_lt
      · have hx_eq : x = p_lo := le_antisymm (h_eq ▸ hx.2) hx.1
        rw [hx_eq, hp_lo_mem.2]
      · set t := (x - p_lo) / (p_hi - p_lo)
        have hpos : 0 < p_hi - p_lo := sub_pos.mpr h_lt
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
        have ht1 : 0 ≤ 1 - t := by
          rw [sub_nonneg]; exact (div_le_one hpos).mpr (by linarith [hx.2])
        have hcomb : (1 - t) * p_lo + t * p_hi = x := by
          simp only [t]; field_simp; ring
        have h2 := hconc.2 hp_lo_mem.1 hp_hi_mem.1 ht1 ht0 (by ring)
        simp only [smul_eq_mul, hcomb, hp_lo_mem.2, hp_hi_mem.2] at h2
        linarith
    exact le_trans (hx_star_max hy) hM_le
  · -- x < p_lo → h x < h p_lo
    intro x hx hlt
    have hleM : h x ≤ M := hx_star_max hx
    have hneM : h x ≠ M := fun heq => not_le_of_gt hlt (csInf_le hP_bddB ⟨hx, heq⟩)
    rw [hp_lo_mem.2]
    exact lt_of_le_of_ne hleM hneM
  · -- p_hi < x → h x < h p_hi
    intro x hx hgt
    have hleM : h x ≤ M := hx_star_max hx
    have hneM : h x ≠ M := fun heq => not_le_of_gt hgt (le_csSup hP_bddA ⟨hx, heq⟩)
    rw [hp_hi_mem.2]
    exact lt_of_le_of_ne hleM hneM
  · -- Monotone on [lo, p_lo]
    intro x y hlo_x hxy hy_p
    rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · exact le_rfl
    · rcases eq_or_lt_of_le hy_p with rfl | hy_lt
      · rw [hp_lo_mem.2]; exact hx_star_max ⟨hlo_x, le_trans hxy (le_trans hy_p hp_lo_mem.1.2)⟩
      · have hpos : 0 < p_lo - x := by linarith
        set t := (y - x) / (p_lo - x)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) hpos.le
        have ht1 : 0 ≤ 1 - t := by
          rw [sub_nonneg]; exact (div_le_one hpos).mpr (by linarith)
        have hcomb : (1 - t) * x + t * p_lo = y := by
          simp only [t]; field_simp; ring
        have hx_mem : x ∈ Set.Icc lo hi := ⟨hlo_x, le_trans hxy (le_trans hy_p hp_lo_mem.1.2)⟩
        have h2 := hconc.2 hx_mem hp_lo_mem.1 ht1 ht0 (by ring)
        simp only [smul_eq_mul, hcomb] at h2
        have hx_le : h x ≤ h p_lo := by rw [hp_lo_mem.2]; exact hx_star_max hx_mem
        nlinarith
  · -- Antitone on [p_hi, hi]
    intro x y hp_x hxy hy_hi
    rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · exact le_rfl
    · rcases eq_or_lt_of_le hp_x with rfl | hx_gt
      · rw [hp_hi_mem.2]; exact hx_star_max ⟨le_trans hp_hi_mem.1.1 (le_trans hp_x hxy), hy_hi⟩
      · have hpos : 0 < y - p_hi := by linarith
        set t := (y - x) / (y - p_hi)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) hpos.le
        have ht1 : 0 ≤ 1 - t := by
          rw [sub_nonneg]; exact (div_le_one hpos).mpr (by linarith)
        have hcomb : t * p_hi + (1 - t) * y = x := by
          simp only [t]; field_simp; ring
        have hy_mem : y ∈ Set.Icc lo hi := ⟨le_trans hp_hi_mem.1.1 (le_trans hp_x hxy), hy_hi⟩
        have h2 := hconc.2 hp_hi_mem.1 hy_mem ht0 ht1 (by ring)
        simp only [smul_eq_mul, hcomb] at h2
        have hy_le : h y ≤ h p_hi := by rw [hp_hi_mem.2]; exact hx_star_max hy_mem
        nlinarith

/-- Helper: `F` is continuous on the compact box `[lo, hi]^E`. -/
private lemma regime1_F_continuousOn {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E]
    (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ)
    {lo hi : ℝ} (s : Θ → ℝ) (h : Θ → ℝ → ℝ)
    (h_cont : ∀ θ, ContinuousOn (h θ) (Set.Icc lo hi)) :
    ContinuousOn (fun a : E → ℝ =>
      ∑ θ, μ.μ θ *
        (if 0 < s θ then h θ ((S.M θ).sup' (S.nonempty_M θ) a)
         else if s θ < 0 then h θ ((S.M θ).inf' (S.nonempty_M θ) a)
         else (S.M θ).sup' (S.nonempty_M θ) (fun e => h θ (a e))))
      (Set.univ.pi (fun _ : E => Set.Icc lo hi)) := by
  let box : Set (E → ℝ) := Set.univ.pi (fun _ : E => Set.Icc lo hi)
  refine continuousOn_finset_sum' Finset.univ _ fun θ _ => ?_
  have hterm : ContinuousOn (fun a : E → ℝ =>
      if 0 < s θ then h θ ((S.M θ).sup' (S.nonempty_M θ) a)
      else if s θ < 0 then h θ ((S.M θ).inf' (S.nonempty_M θ) a)
      else (S.M θ).sup' (S.nonempty_M θ) (fun e => h θ (a e))) box := by
    by_cases hsp : 0 < s θ
    · simp only [if_pos hsp]
      have hsup_cont : ContinuousOn (fun a : E → ℝ => (S.M θ).sup' (S.nonempty_M θ) (fun e => a e)) box :=
        continuousOn_finset_sup' (S.M θ) (S.nonempty_M θ) (fun e (a : E → ℝ) => a e)
          (fun e _ => (continuous_apply e).continuousOn)
      refine (h_cont θ).comp hsup_cont fun a ha => ?_
      refine ⟨?_, ?_⟩
      · obtain ⟨e, he⟩ := S.nonempty_M θ
        exact le_trans (ha e (Set.mem_univ e)).1 (Finset.le_sup' a he)
      · exact Finset.sup'_le _ _ fun e _ => (ha e (Set.mem_univ e)).2
    · by_cases hsn : s θ < 0
      · simp only [if_neg hsp, if_pos hsn]
        have hinf_cont : ContinuousOn (fun a : E → ℝ => (S.M θ).inf' (S.nonempty_M θ) (fun e => a e)) box :=
          continuousOn_finset_inf' (S.M θ) (S.nonempty_M θ) (fun e (a : E → ℝ) => a e)
            (fun e _ => (continuous_apply e).continuousOn)
        refine (h_cont θ).comp hinf_cont fun a ha => ?_
        refine ⟨?_, ?_⟩
        · exact Finset.le_inf' _ _ fun e _ => (ha e (Set.mem_univ e)).1
        · obtain ⟨e, he⟩ := S.nonempty_M θ
          exact le_trans (Finset.inf'_le a he) (ha e (Set.mem_univ e)).2
      · simp only [if_neg hsp, if_neg hsn]
        refine continuousOn_finset_sup' (S.M θ) (S.nonempty_M θ) (fun e (a : E → ℝ) => h θ (a e)) fun e _ => ?_
        exact (h_cont θ).comp (continuous_apply e).continuousOn (fun a ha => ha e (Set.mem_univ e))
  exact continuousOn_const.mul hterm

/-- Level-set Farkas helper for lower boundary `c = lo`. -/
private lemma regime1_level_lo {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E]
    {μ : FullSupportPrior Θ} {lo hi : ℝ} (hlo_hi : lo < hi)
    {s : Θ → ℝ} {h : Θ → ℝ → ℝ} (h_conc : ∀ θ, ConcaveOn ℝ (Set.Icc lo hi) (h θ))
    {m₀ : Θ → E} {Mstar : Θ → Finset E} (hMstar_ne : ∀ θ, (Mstar θ).Nonempty)
    (hMstar_s0 : ∀ θ, s θ = 0 → Mstar θ = {m₀ θ})
    {Θc : Finset Θ} {Ec : Finset E} {gap : ℝ} (hgap_pos : 0 < gap)
    (hΘc_ne' : Θc.Nonempty) (hMstar_Ec : ∀ θ ∈ Θc, Mstar θ ⊆ Ec)
    (h_perturb_lo : ∀ (v : E → ℝ) (t : ℝ), 0 < t →
      (∀ e ∈ Ec, lo + t * v e ∈ Set.Icc lo hi ∧ |t * v e| < gap / 2) →
      ∑ θ ∈ Θc, μ.μ θ *
        (h θ (lo + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) v
                        else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) v
                        else v (m₀ θ))) - h θ lo) ≤ 0) :
    ∃ σc : Θ → E → ℝ,
      (∀ θ ∈ Θc, ∀ e, 0 ≤ σc θ e) ∧
      (∀ θ ∈ Θc, ∑ e ∈ Mstar θ, σc θ e = 1) ∧
      (∀ θ ∈ Θc, ∀ e, e ∉ Mstar θ → σc θ e = 0) ∧
      (∀ e ∈ Ec, ∀ x ∈ Set.Icc lo hi,
        ∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ x ≤ ∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ lo) := by
  -- Step 3b.1: Prove BddAbove of sec (h θ) lo on (lo, hi] for every θ ∈ Θc.
  have hbdd : ∀ θ ∈ Θc, BddAbove ((fun y => sec (h θ) lo y) '' Set.Ioc lo hi) := by
    intro θ₁ hθ₁
    by_contra hnot_bdd
    rw [not_bddAbove_iff] at hnot_bdd
    -- Every θ ∈ Θc has lower bound sec (h θ) lo hi on all secants (lo, lo + t]
    let L : ℝ := ∑ θ ∈ Θc.erase θ₁, μ.μ θ * sec (h θ) lo hi
    let M_big : ℝ := (|L| + 1) / μ.μ θ₁
    obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hy₁_gt⟩ := hnot_bdd M_big
    -- Choose t > 0 small enough: t < min (y₁ - lo) (gap / 2)
    set t := min ((y₁ - lo) / 2) (gap / 4)
    have ht_pos : 0 < t := lt_min (by linarith [hy₁.1]) (by linarith)
    have ht_lt_y : lo + t < y₁ := by
      have : t ≤ (y₁ - lo) / 2 := min_le_left _ _
      linarith [hy₁.1]
    have ht_gap : t < gap / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hv_cond : ∀ e ∈ Ec, lo + t * (1 : ℝ) ∈ Set.Icc lo hi ∧ |t * (1 : ℝ)| < gap / 2 := fun _ _ => by
      rw [mul_one, abs_of_pos ht_pos]
      exact ⟨⟨by linarith, by linarith [hy₁.2]⟩, ht_gap⟩
    have hle0 := h_perturb_lo (fun _ => 1) t ht_pos hv_cond
    -- Simplify hle0: every θ ∈ Θc gets z = 1!
    have hsum_le0 : ∑ θ ∈ Θc, μ.μ θ * sec (h θ) lo (lo + t) ≤ 0 := by
      have hdiv := div_nonpos_of_nonpos_of_nonneg hle0 ht_pos.le
      rw [Finset.sum_div] at hdiv
      refine le_trans ?_ hdiv
      refine Finset.sum_le_sum fun θ hθ => ?_
      have hz1 : (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) (fun _ => (1 : ℝ))
                  else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) (fun _ => (1 : ℝ))
                  else (1 : ℝ)) = 1 := by simp
      rw [hz1, mul_one]
      unfold sec
      have : lo + t - lo = t := by ring
      rw [this, mul_div_assoc]
    -- Yet θ₁ contributes > |L| + 1 and the rest contribute ≥ L!
    have h1 : M_big < sec (h θ₁) lo (lo + t) := by
      have hge : sec (h θ₁) lo y₁ ≤ sec (h θ₁) lo (lo + t) :=
        (sec_anti_of_concave (h_conc θ₁) ⟨le_rfl, hlo_hi.le⟩ ⟨hy₁.1.le, hy₁.2⟩
          (by linarith) ht_lt_y).1
      exact lt_of_lt_of_le hy₁_gt hge
    have hrest : L ≤ ∑ θ ∈ Θc.erase θ₁, μ.μ θ * sec (h θ) lo (lo + t) := by
      refine Finset.sum_le_sum fun θ hθ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
      have hlt_hi : lo + t < hi := lt_of_lt_of_le ht_lt_y hy₁.2
      exact (sec_anti_of_concave (h_conc θ) ⟨le_rfl, hlo_hi.le⟩ ⟨hlo_hi.le, le_rfl⟩
        (by linarith) hlt_hi).1
    have hsplit : ∑ θ ∈ Θc, μ.μ θ * sec (h θ) lo (lo + t) =
        μ.μ θ₁ * sec (h θ₁) lo (lo + t) + ∑ θ ∈ Θc.erase θ₁, μ.μ θ * sec (h θ) lo (lo + t) :=
      (Finset.add_sum_erase _ _ hθ₁).symm
    have hμ1 : μ.μ θ₁ * M_big = |L| + 1 := mul_div_cancel₀ _ (μ.pos θ₁).ne'
    have hμ1_lt : |L| + 1 < μ.μ θ₁ * sec (h θ₁) lo (lo + t) := by
      rw [← hμ1]; exact mul_lt_mul_of_pos_left h1 (μ.pos θ₁)
    have hL_ge : -|L| ≤ L := neg_abs_le L
    linarith
  -- Step 3b.2: Apply conic_farkas at c = lo over I = (Θ × E) ⊕ E, J = Θ ⊕ E.
  let d_lo : Θ → ℝ := fun θ => rightDeriv (h θ) hi lo
  let A : (Θ × E) ⊕ E → Θ ⊕ E → ℝ
    | Sum.inl (θ', e'), Sum.inl θ =>
        if θ' ∈ Θc ∧ e' ∈ Mstar θ' ∧ θ' = θ then 1 else 0
    | Sum.inl (θ', e'), Sum.inr e =>
        if θ' ∈ Θc ∧ e' ∈ Mstar θ' ∧ e' = e then μ.μ θ' * d_lo θ' else 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr e', Sum.inr e =>
        if e' ∈ Ec ∧ e' = e then 1 else 0
  let c_vec : Θ ⊕ E → ℝ
    | Sum.inl θ => if θ ∈ Θc then 1 else 0
    | Sum.inr _ => 0
  have hdual : ∀ x : Θ ⊕ E → ℝ, (∀ i, 0 ≤ ∑ j, A i j * x j) → 0 ≤ ∑ j, c_vec j * x j := by
    intro x hx
    let lam : Θ → ℝ := fun θ => x (Sum.inl θ)
    let y : E → ℝ := fun e => x (Sum.inr e)
    have hy_nn : ∀ e ∈ Ec, 0 ≤ y e := fun e he => by
      have hrow := hx (Sum.inr e)
      rw [Fintype.sum_sum_type] at hrow
      have h1 : ∑ θ : Θ, A (Sum.inr e) (Sum.inl θ) * x (Sum.inl θ) = 0 := by simp [A]
      have h2 : ∑ e' : E, A (Sum.inr e) (Sum.inr e') * x (Sum.inr e') = y e := by
        simp [A, y, he]
      linarith
    have hlam_ge : ∀ θ ∈ Θc, ∀ e ∈ Mstar θ, -(μ.μ θ * d_lo θ * y e) ≤ lam θ := fun θ hθ e he => by
      have hrow := hx (Sum.inl (θ, e))
      rw [Fintype.sum_sum_type] at hrow
      have h1 : ∑ θ' : Θ, A (Sum.inl (θ, e)) (Sum.inl θ') * x (Sum.inl θ') = lam θ := by
        simp [A, lam, hθ, he]
      have h2 : ∑ e' : E, A (Sum.inl (θ, e)) (Sum.inr e') * x (Sum.inr e') = μ.μ θ * d_lo θ * y e := by
        simp [A, y, hθ, he]
      linarith
    let z_of : Θ → ℝ := fun θ =>
      if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) y
      else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) y
      else y (m₀ θ)
    have hz_nn : ∀ θ ∈ Θc, 0 ≤ z_of θ := fun θ hθ => by
      simp only [z_of]; split_ifs with hsp hsn
      · obtain ⟨e, he⟩ := hMstar_ne θ
        exact le_trans (hy_nn e (hMstar_Ec θ hθ he)) (Finset.le_sup' y he)
      · exact Finset.le_inf' _ _ fun e he => hy_nn e (hMstar_Ec θ hθ he)
      · have hs0 : s θ = 0 := le_antisymm (not_lt.mp hsp) (not_lt.mp hsn)
        exact hy_nn (m₀ θ) (hMstar_Ec θ hθ (by rw [hMstar_s0 θ hs0]; exact Finset.mem_singleton_self _))
    have hopt_deriv : ∑ θ ∈ Θc, μ.μ θ * (d_lo θ * z_of θ) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set ε := (∑ θ ∈ Θc, μ.μ θ * (d_lo θ * z_of θ)) / 2
      have hε : 0 < ε := half_pos hpos
      have hδθ : ∀ θ ∈ Θc, ∃ δ > 0, ∀ t, 0 < t → t < δ →
          d_lo θ * z_of θ - ε ≤ (h θ (lo + t * z_of θ) - h θ lo) / t := fun θ hθ => by
        obtain ⟨δ, hδ, hspec⟩ := concave_dir_deriv_lo (h_conc θ) hlo_hi (hbdd θ hθ) (hz_nn θ hθ) hε
        exact ⟨δ, hδ, fun t ht0 htδ => (hspec t ht0 htδ).2⟩
      let Ymax : ℝ := 1 + ∑ e ∈ Ec, y e
      have hYmax_pos : 0 < Ymax := by
        have : 0 ≤ ∑ e ∈ Ec, y e := Finset.sum_nonneg fun e he => hy_nn e he
        linarith
      have hy_le_Ymax : ∀ e ∈ Ec, y e ≤ Ymax := fun e he => by
        have : y e ≤ ∑ e' ∈ Ec, y e' := Finset.single_le_sum (fun e' he' => hy_nn e' he') he
        linarith
      let δ_min : ℝ := Θc.inf' hΘc_ne' (fun θ => if hθ : θ ∈ Θc then (hδθ θ hθ).choose else 1)
      have hδ_min_pos : 0 < δ_min := by
        obtain ⟨θ, hθ, heq⟩ := Finset.exists_mem_eq_inf' hΘc_ne'
          (fun θ => if hθ : θ ∈ Θc then (hδθ θ hθ).choose else 1)
        dsimp only [δ_min]
        rw [heq, dif_pos hθ]
        exact (hδθ θ hθ).choose_spec.1
      set t := min (δ_min / 2) (min ((hi - lo) / Ymax) (gap / (4 * Ymax)))
      have ht_pos : 0 < t := lt_min (by linarith) (lt_min (div_pos (sub_pos.mpr hlo_hi) hYmax_pos)
        (div_pos hgap_pos (by linarith)))
      have hv_cond : ∀ e ∈ Ec, lo + t * y e ∈ Set.Icc lo hi ∧ |t * y e| < gap / 2 := fun e he => by
        have hye0 := hy_nn e he
        have hyeM := hy_le_Ymax e he
        have ht1 : t ≤ (hi - lo) / Ymax := le_trans (min_le_right _ _) (min_le_left _ _)
        have ht2 : t ≤ gap / (4 * Ymax) := le_trans (min_le_right _ _) (min_le_right _ _)
        have hty_hi : t * y e ≤ hi - lo := by
          calc t * y e ≤ ((hi - lo) / Ymax) * Ymax :=
                mul_le_mul ht1 hyeM hye0 (div_nonneg (sub_nonneg.mpr hlo_hi.le) hYmax_pos.le)
            _ = hi - lo := div_mul_cancel₀ _ hYmax_pos.ne'
        have hty_gap : t * y e ≤ gap / 4 := by
          calc t * y e ≤ (gap / (4 * Ymax)) * Ymax :=
                mul_le_mul ht2 hyeM hye0 (div_nonneg hgap_pos.le (by linarith))
            _ = gap / 4 := by field_simp
        rw [abs_of_nonneg (mul_nonneg ht_pos.le hye0)]
        exact ⟨⟨by nlinarith, by linarith⟩, by linarith⟩
      have hle0 := h_perturb_lo y t ht_pos hv_cond
      have hdiv0 : ∑ θ ∈ Θc, μ.μ θ * ((h θ (lo + t * z_of θ) - h θ lo) / t) ≤ 0 := by
        have hd := div_nonpos_of_nonpos_of_nonneg hle0 ht_pos.le
        rw [Finset.sum_div] at hd
        refine le_trans ?_ hd
        refine Finset.sum_le_sum fun θ _ => by simp only [z_of, mul_div_assoc]; exact le_rfl
      have hlb : ∑ θ ∈ Θc, μ.μ θ * (d_lo θ * z_of θ - ε) ≤
          ∑ θ ∈ Θc, μ.μ θ * ((h θ (lo + t * z_of θ) - h θ lo) / t) := by
        refine Finset.sum_le_sum fun θ hθ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
        have ht_lt : t < (hδθ θ hθ).choose := by
          have h1 : t ≤ δ_min / 2 := min_le_left _ _
          have h2 : δ_min ≤ (hδθ θ hθ).choose := by
            have := Finset.inf'_le (fun θ' => if hθ' : θ' ∈ Θc then (hδθ θ' hθ').choose else 1) hθ
            rwa [dif_pos hθ] at this
          linarith
        exact (hδθ θ hθ).choose_spec.2 t ht_pos ht_lt
      have hμ_le1 : ∑ θ ∈ Θc, μ.μ θ ≤ 1 := by
        rw [← μ.sum_one]
        exact Finset.sum_le_univ_sum_of_nonneg μ.nonneg
      have hsum_sub : ∑ θ ∈ Θc, μ.μ θ * (d_lo θ * z_of θ - ε) =
          (∑ θ ∈ Θc, μ.μ θ * (d_lo θ * z_of θ)) - ε * ∑ θ ∈ Θc, μ.μ θ := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, mul_comm]
      have hε2 : ∑ θ ∈ Θc, μ.μ θ * (d_lo θ * z_of θ) = 2 * ε := by simp only [ε]; ring
      nlinarith
    have hlam_sum : ∑ j, c_vec j * x j = ∑ θ ∈ Θc, lam θ := by
      rw [Fintype.sum_sum_type]
      have h0 : ∑ e : E, c_vec (Sum.inr e) * x (Sum.inr e) = 0 := by simp [c_vec]
      rw [h0, add_zero]
      have h1 : ∑ θ : Θ, c_vec (Sum.inl θ) * x (Sum.inl θ) = ∑ θ : Θ, if θ ∈ Θc then lam θ else 0 :=
        Finset.sum_congr rfl fun θ _ => by simp [c_vec, lam]
      rw [h1, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun θ => θ ∈ Θc) = Θc := by ext θ; simp
      rw [hf]
    rw [hlam_sum]
    have hterm : ∀ θ ∈ Θc, -(μ.μ θ * (d_lo θ * z_of θ)) ≤ lam θ := fun θ hθ => by
      by_cases hd_nn : 0 ≤ d_lo θ
      · obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_inf' (hMstar_ne θ) y
        have hy_le : y e ≤ z_of θ := by
          simp only [z_of]; split_ifs with hsp hsn
          · exact Finset.le_sup' y he
          · rw [← heq]
          · have hs0 : s θ = 0 := le_antisymm (not_lt.mp hsp) (not_lt.mp hsn)
            have he_m0 : e = m₀ θ := by rw [hMstar_s0 θ hs0, Finset.mem_singleton] at he; exact he
            rw [he_m0]
        have h1 := hlam_ge θ hθ e he
        have h2 : μ.μ θ * d_lo θ * y e ≤ μ.μ θ * (d_lo θ * z_of θ) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_le hd_nn) (μ.nonneg θ)
        linarith
      · push Not at hd_nn
        obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup' (hMstar_ne θ) y
        have hy_ge : z_of θ ≤ y e := by
          simp only [z_of]; split_ifs with hsp hsn
          · rw [← heq]
          · exact Finset.inf'_le y he
          · have hs0 : s θ = 0 := le_antisymm (not_lt.mp hsp) (not_lt.mp hsn)
            have he_m0 : e = m₀ θ := by rw [hMstar_s0 θ hs0, Finset.mem_singleton] at he; exact he
            rw [he_m0]
        have h1 := hlam_ge θ hθ e he
        have h2 : μ.μ θ * d_lo θ * y e ≤ μ.μ θ * (d_lo θ * z_of θ) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left hy_ge hd_nn.le) (μ.nonneg θ)
        linarith
    have hsum_ge := Finset.sum_le_sum hterm
    rw [Finset.sum_neg_distrib] at hsum_ge
    linarith
  obtain ⟨u, hu_nn, hu_eq⟩ := conic_farkas A c_vec hdual
  let σc : Θ → E → ℝ := fun θ e =>
    if θ ∈ Θc ∧ e ∈ Mstar θ then u (Sum.inl (θ, e)) else 0
  refine ⟨σc, fun θ _ e => ?_, fun θ hθ => ?_, fun θ _ e he => ?_, fun e heEc x hx => ?_⟩
  · simp only [σc]; split_ifs
    · exact hu_nn _
    · exact le_rfl
  · have hcol := hu_eq (Sum.inl θ)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hcol
    have h0 : ∑ e' : E, u (Sum.inr e') * A (Sum.inr e') (Sum.inl θ) = 0 := by simp [A]
    rw [h0, add_zero] at hcol
    simp only [c_vec, if_pos hθ] at hcol
    rw [← hcol]
    have hre : ∑ θ' : Θ, ∑ e' : E, u (Sum.inl (θ', e')) * A (Sum.inl (θ', e')) (Sum.inl θ) =
        ∑ e' : E, if e' ∈ Mstar θ then u (Sum.inl (θ, e')) else 0 := by
      rw [Finset.sum_eq_single θ]
      · refine Finset.sum_congr rfl fun e' _ => by simp [A, hθ]
      · intro θ' _ hne; refine Finset.sum_eq_zero fun e' _ => by simp [A, hne]
      · intro h; exact absurd (Finset.mem_univ θ) h
    rw [hre]
    have hσ_eq : ∑ e' ∈ Mstar θ, σc θ e' = ∑ e' ∈ Mstar θ, u (Sum.inl (θ, e')) :=
      Finset.sum_congr rfl fun e' he' => by simp [σc, hθ, he']
    rw [hσ_eq]
    have hf : Finset.univ.filter (fun e' => e' ∈ Mstar θ) = Mstar θ := by ext e'; simp
    rw [← hf, Finset.sum_filter]
    simp [hf]
  · simp [σc, he]
  · have hcol := hu_eq (Sum.inr e)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hcol
    have hslack : ∑ e' : E, u (Sum.inr e') * A (Sum.inr e') (Sum.inr e) = u (Sum.inr e) := by
      rw [Finset.sum_eq_single e]
      · simp [A, heEc]
      · intro e' _ hne; simp [A, hne]
      · intro h; exact absurd (Finset.mem_univ e) h
    rw [hslack] at hcol
    simp only [c_vec] at hcol
    have hsum_d : ∑ θ ∈ Θc, μ.μ θ * σc θ e * d_lo θ =
        ∑ θ' : Θ, ∑ e' : E, u (Sum.inl (θ', e')) * A (Sum.inl (θ', e')) (Sum.inr e) := by
      have hinner : ∀ θ' : Θ,
          ∑ e' : E, u (Sum.inl (θ', e')) * A (Sum.inl (θ', e')) (Sum.inr e) =
          if θ' ∈ Θc then μ.μ θ' * σc θ' e * d_lo θ' else 0 := fun θ' => by
        rw [Finset.sum_eq_single e]
        · by_cases hθ' : θ' ∈ Θc <;> by_cases he' : e ∈ Mstar θ' <;>
            simp [A, σc, hθ', he'] <;> ring
        · intro e' _ hne; simp [A, hne]
        · intro h; exact absurd (Finset.mem_univ e) h
      simp_rw [hinner]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun θ' => θ' ∈ Θc) = Θc := by ext θ'; simp
      rw [hf]
    have hd_nonpos : ∑ θ ∈ Θc, μ.μ θ * σc θ e * d_lo θ ≤ 0 := by
      rw [hsum_d]; linarith [hu_nn (Sum.inr e)]
    have hsup_sum : ∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ x ≤
        ∑ θ ∈ Θc, μ.μ θ * σc θ e * (h θ lo + d_lo θ * (x - lo)) := by
      refine Finset.sum_le_sum fun θ hθ => ?_
      have hnn : 0 ≤ μ.μ θ * σc θ e := by
        refine mul_nonneg (μ.nonneg θ) ?_
        simp only [σc]; split_ifs
        · exact hu_nn _
        · exact le_rfl
      exact mul_le_mul_of_nonneg_left (concave_supergrad_lo (hbdd θ hθ) hx) hnn
    have hexpand : ∑ θ ∈ Θc, μ.μ θ * σc θ e * (h θ lo + d_lo θ * (x - lo)) =
        (∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ lo) +
        (∑ θ ∈ Θc, μ.μ θ * σc θ e * d_lo θ) * (x - lo) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ => by ring
    have hx_lo : 0 ≤ x - lo := sub_nonneg.mpr hx.1
    nlinarith

/-- Level-set Farkas helper for upper boundary `c = hi`. -/
private lemma regime1_level_hi {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E]
    {μ : FullSupportPrior Θ} {lo hi : ℝ} (hlo_hi : lo < hi)
    {s : Θ → ℝ} {h : Θ → ℝ → ℝ} (h_conc : ∀ θ, ConcaveOn ℝ (Set.Icc lo hi) (h θ))
    {m₀ : Θ → E} {Mstar : Θ → Finset E} (hMstar_ne : ∀ θ, (Mstar θ).Nonempty)
    (hMstar_s0 : ∀ θ, s θ = 0 → Mstar θ = {m₀ θ})
    {Θc : Finset Θ} {Ec : Finset E} {gap : ℝ} (hgap_pos : 0 < gap)
    (hΘc_ne' : Θc.Nonempty) (hMstar_Ec : ∀ θ ∈ Θc, Mstar θ ⊆ Ec)
    (h_perturb_hi : ∀ (v : E → ℝ) (t : ℝ), 0 < t →
      (∀ e ∈ Ec, hi + t * v e ∈ Set.Icc lo hi ∧ |t * v e| < gap / 2) →
      ∑ θ ∈ Θc, μ.μ θ *
        (h θ (hi + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) v
                        else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) v
                        else v (m₀ θ))) - h θ hi) ≤ 0) :
    ∃ σc : Θ → E → ℝ,
      (∀ θ ∈ Θc, ∀ e, 0 ≤ σc θ e) ∧
      (∀ θ ∈ Θc, ∑ e ∈ Mstar θ, σc θ e = 1) ∧
      (∀ θ ∈ Θc, ∀ e, e ∉ Mstar θ → σc θ e = 0) ∧
      (∀ e ∈ Ec, ∀ x ∈ Set.Icc lo hi,
        ∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ x ≤ ∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ hi) := by
  -- Step 3c.1: Prove BddBelow of sec (h θ) · hi on [lo, hi) for every θ ∈ Θc.
  have hbdd : ∀ θ ∈ Θc, BddBelow ((fun x => sec (h θ) x hi) '' Set.Ico lo hi) := by
    intro θ₁ hθ₁
    by_contra hnot_bdd
    rw [not_bddBelow_iff] at hnot_bdd
    let U : ℝ := ∑ θ ∈ Θc.erase θ₁, μ.μ θ * sec (h θ) lo hi
    let M_small : ℝ := -((|U| + 1) / μ.μ θ₁)
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_lt⟩ := hnot_bdd M_small
    set t := min ((hi - x₁) / 2) (gap / 4)
    have ht_pos : 0 < t := lt_min (by linarith [hx₁.2]) (by linarith)
    have ht_gt_x : x₁ < hi - t := by
      have : t ≤ (hi - x₁) / 2 := min_le_left _ _
      linarith [hx₁.2]
    have ht_gap : t < gap / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hv_cond : ∀ e ∈ Ec, hi + t * (-1 : ℝ) ∈ Set.Icc lo hi ∧ |t * (-1 : ℝ)| < gap / 2 := fun _ _ => by
      rw [mul_neg_one, abs_neg, abs_of_pos ht_pos]
      exact ⟨⟨by linarith [hx₁.1], by linarith⟩, ht_gap⟩
    have hle0 := h_perturb_hi (fun _ => -1) t ht_pos hv_cond
    have hsum_ge0 : 0 ≤ ∑ θ ∈ Θc, μ.μ θ * sec (h θ) (hi - t) hi := by
      have hdiv := div_nonpos_of_nonpos_of_nonneg hle0 ht_pos.le
      rw [Finset.sum_div] at hdiv
      have hneg : ∑ θ ∈ Θc, μ.μ θ * sec (h θ) (hi - t) hi =
          -(∑ θ ∈ Θc, (μ.μ θ * (h θ (hi + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) (fun _ => (-1 : ℝ))
            else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) (fun _ => (-1 : ℝ))
            else (-1 : ℝ))) - h θ hi)) / t) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun θ _ => ?_
        have hzm1 : (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) (fun _ => (-1 : ℝ))
                    else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) (fun _ => (-1 : ℝ))
                    else (-1 : ℝ)) = -1 := by simp
        rw [hzm1]
        unfold sec
        have : hi + t * -1 = hi - t := by ring
        have hden : hi - (hi - t) = t := by ring
        rw [this, hden]
        ring
      linarith
    have h1 : sec (h θ₁) (hi - t) hi < M_small := by
      have hle : sec (h θ₁) (hi - t) hi ≤ sec (h θ₁) x₁ hi :=
        (sec_anti_of_concave (h_conc θ₁) ⟨hx₁.1, hx₁.2.le⟩ ⟨hlo_hi.le, le_rfl⟩
          ht_gt_x (by linarith)).2.1
      exact lt_of_le_of_lt hle hx₁_lt
    have hrest : ∑ θ ∈ Θc.erase θ₁, μ.μ θ * sec (h θ) (hi - t) hi ≤ U := by
      refine Finset.sum_le_sum fun θ hθ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
      have hgt_lo : lo < hi - t := lt_of_le_of_lt hx₁.1 ht_gt_x
      exact (sec_anti_of_concave (h_conc θ) ⟨le_rfl, hlo_hi.le⟩ ⟨hlo_hi.le, le_rfl⟩
        hgt_lo (by linarith)).2.1
    have hsplit : ∑ θ ∈ Θc, μ.μ θ * sec (h θ) (hi - t) hi =
        μ.μ θ₁ * sec (h θ₁) (hi - t) hi + ∑ θ ∈ Θc.erase θ₁, μ.μ θ * sec (h θ) (hi - t) hi :=
      (Finset.add_sum_erase _ _ hθ₁).symm
    have hμ1 : μ.μ θ₁ * M_small = -(|U| + 1) := by
      simp only [M_small, mul_neg, mul_div_cancel₀ _ (μ.pos θ₁).ne']
    have hμ1_lt : μ.μ θ₁ * sec (h θ₁) (hi - t) hi < -(|U| + 1) := by
      rw [← hμ1]; exact mul_lt_mul_of_pos_left h1 (μ.pos θ₁)
    have hU_le : U ≤ |U| := le_abs_self U
    linarith
  -- Step 3c.2: Apply conic_farkas at c = hi.
  let d_hi : Θ → ℝ := fun θ => leftDeriv (h θ) lo hi
  let A : (Θ × E) ⊕ E → Θ ⊕ E → ℝ
    | Sum.inl (θ', e'), Sum.inl θ =>
        if θ' ∈ Θc ∧ e' ∈ Mstar θ' ∧ θ' = θ then 1 else 0
    | Sum.inl (θ', e'), Sum.inr e =>
        if θ' ∈ Θc ∧ e' ∈ Mstar θ' ∧ e' = e then μ.μ θ' * d_hi θ' else 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr e', Sum.inr e =>
        if e' ∈ Ec ∧ e' = e then -1 else 0
  let c_vec : Θ ⊕ E → ℝ
    | Sum.inl θ => if θ ∈ Θc then 1 else 0
    | Sum.inr _ => 0
  have hdual : ∀ x : Θ ⊕ E → ℝ, (∀ i, 0 ≤ ∑ j, A i j * x j) → 0 ≤ ∑ j, c_vec j * x j := by
    intro x hx
    let lam : Θ → ℝ := fun θ => x (Sum.inl θ)
    let y : E → ℝ := fun e => x (Sum.inr e)
    have hy_np : ∀ e ∈ Ec, y e ≤ 0 := fun e he => by
      have hrow := hx (Sum.inr e)
      rw [Fintype.sum_sum_type] at hrow
      have h1 : ∑ θ : Θ, A (Sum.inr e) (Sum.inl θ) * x (Sum.inl θ) = 0 := by simp [A]
      have h2 : ∑ e' : E, A (Sum.inr e) (Sum.inr e') * x (Sum.inr e') = -y e := by
        simp [A, y, he]
      linarith
    have hlam_ge : ∀ θ ∈ Θc, ∀ e ∈ Mstar θ, -(μ.μ θ * d_hi θ * y e) ≤ lam θ := fun θ hθ e he => by
      have hrow := hx (Sum.inl (θ, e))
      rw [Fintype.sum_sum_type] at hrow
      have h1 : ∑ θ' : Θ, A (Sum.inl (θ, e)) (Sum.inl θ') * x (Sum.inl θ') = lam θ := by
        simp [A, lam, hθ, he]
      have h2 : ∑ e' : E, A (Sum.inl (θ, e)) (Sum.inr e') * x (Sum.inr e') = μ.μ θ * d_hi θ * y e := by
        simp [A, y, hθ, he]
      linarith
    let z_of : Θ → ℝ := fun θ =>
      if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) y
      else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) y
      else y (m₀ θ)
    have hz_np : ∀ θ ∈ Θc, z_of θ ≤ 0 := fun θ hθ => by
      simp only [z_of]; split_ifs with hsp hsn
      · exact Finset.sup'_le _ _ fun e he => hy_np e (hMstar_Ec θ hθ he)
      · obtain ⟨e, he⟩ := hMstar_ne θ
        exact le_trans (Finset.inf'_le y he) (hy_np e (hMstar_Ec θ hθ he))
      · have hs0 : s θ = 0 := le_antisymm (not_lt.mp hsp) (not_lt.mp hsn)
        exact hy_np (m₀ θ) (hMstar_Ec θ hθ (by rw [hMstar_s0 θ hs0]; exact Finset.mem_singleton_self _))
    have hopt_deriv : ∑ θ ∈ Θc, μ.μ θ * (d_hi θ * z_of θ) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set ε := (∑ θ ∈ Θc, μ.μ θ * (d_hi θ * z_of θ)) / 2
      have hε : 0 < ε := half_pos hpos
      have hδθ : ∀ θ ∈ Θc, ∃ δ > 0, ∀ t, 0 < t → t < δ →
          d_hi θ * z_of θ - ε ≤ (h θ (hi + t * z_of θ) - h θ hi) / t := fun θ hθ => by
        obtain ⟨δ, hδ, hspec⟩ := concave_dir_deriv_hi (h_conc θ) hlo_hi (hbdd θ hθ) (hz_np θ hθ) hε
        exact ⟨δ, hδ, fun t ht0 htδ => (hspec t ht0 htδ).2⟩
      let Ymax : ℝ := 1 + ∑ e ∈ Ec, (-y e)
      have hYmax_pos : 0 < Ymax := by
        have : 0 ≤ ∑ e ∈ Ec, (-y e) := Finset.sum_nonneg fun e he => neg_nonneg.mpr (hy_np e he)
        linarith
      have hy_le_Ymax : ∀ e ∈ Ec, -y e ≤ Ymax := fun e he => by
        have : -y e ≤ ∑ e' ∈ Ec, (-y e') :=
          Finset.single_le_sum (fun e' he' => neg_nonneg.mpr (hy_np e' he')) he
        linarith
      let δ_min : ℝ := Θc.inf' hΘc_ne' (fun θ => if hθ : θ ∈ Θc then (hδθ θ hθ).choose else 1)
      have hδ_min_pos : 0 < δ_min := by
        obtain ⟨θ, hθ, heq⟩ := Finset.exists_mem_eq_inf' hΘc_ne'
          (fun θ => if hθ : θ ∈ Θc then (hδθ θ hθ).choose else 1)
        dsimp only [δ_min]
        rw [heq, dif_pos hθ]
        exact (hδθ θ hθ).choose_spec.1
      set t := min (δ_min / 2) (min ((hi - lo) / Ymax) (gap / (4 * Ymax)))
      have ht_pos : 0 < t := lt_min (by linarith) (lt_min (div_pos (sub_pos.mpr hlo_hi) hYmax_pos)
        (div_pos hgap_pos (by linarith)))
      have hv_cond : ∀ e ∈ Ec, hi + t * y e ∈ Set.Icc lo hi ∧ |t * y e| < gap / 2 := fun e he => by
        have hye0 : 0 ≤ -y e := neg_nonneg.mpr (hy_np e he)
        have hyeM := hy_le_Ymax e he
        have ht1 : t ≤ (hi - lo) / Ymax := le_trans (min_le_right _ _) (min_le_left _ _)
        have ht2 : t ≤ gap / (4 * Ymax) := le_trans (min_le_right _ _) (min_le_right _ _)
        have hty_hi : t * (-y e) ≤ hi - lo := by
          calc t * (-y e) ≤ ((hi - lo) / Ymax) * Ymax :=
                mul_le_mul ht1 hyeM hye0 (div_nonneg (sub_nonneg.mpr hlo_hi.le) hYmax_pos.le)
            _ = hi - lo := div_mul_cancel₀ _ hYmax_pos.ne'
        have hty_gap : t * (-y e) ≤ gap / 4 := by
          calc t * (-y e) ≤ (gap / (4 * Ymax)) * Ymax :=
                mul_le_mul ht2 hyeM hye0 (div_nonneg hgap_pos.le (by linarith))
            _ = gap / 4 := by field_simp
        have habs : |t * y e| = t * (-y e) := by
          rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hy_np e he))]; ring
        rw [habs]
        exact ⟨⟨by linarith, by nlinarith⟩, by linarith⟩
      have hle0 := h_perturb_hi y t ht_pos hv_cond
      have hdiv0 : ∑ θ ∈ Θc, μ.μ θ * ((h θ (hi + t * z_of θ) - h θ hi) / t) ≤ 0 := by
        have hd := div_nonpos_of_nonpos_of_nonneg hle0 ht_pos.le
        rw [Finset.sum_div] at hd
        refine le_trans ?_ hd
        refine Finset.sum_le_sum fun θ _ => by simp only [z_of, mul_div_assoc]; exact le_rfl
      have hlb : ∑ θ ∈ Θc, μ.μ θ * (d_hi θ * z_of θ - ε) ≤
          ∑ θ ∈ Θc, μ.μ θ * ((h θ (hi + t * z_of θ) - h θ hi) / t) := by
        refine Finset.sum_le_sum fun θ hθ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
        have ht_lt : t < (hδθ θ hθ).choose := by
          have h1 : t ≤ δ_min / 2 := min_le_left _ _
          have h2 : δ_min ≤ (hδθ θ hθ).choose := by
            have := Finset.inf'_le (fun θ' => if hθ' : θ' ∈ Θc then (hδθ θ' hθ').choose else 1) hθ
            rwa [dif_pos hθ] at this
          linarith
        exact (hδθ θ hθ).choose_spec.2 t ht_pos ht_lt
      have hμ_le1 : ∑ θ ∈ Θc, μ.μ θ ≤ 1 := by
        rw [← μ.sum_one]
        exact Finset.sum_le_univ_sum_of_nonneg μ.nonneg
      have hsum_sub : ∑ θ ∈ Θc, μ.μ θ * (d_hi θ * z_of θ - ε) =
          (∑ θ ∈ Θc, μ.μ θ * (d_hi θ * z_of θ)) - ε * ∑ θ ∈ Θc, μ.μ θ := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, mul_comm]
      have hε2 : ∑ θ ∈ Θc, μ.μ θ * (d_hi θ * z_of θ) = 2 * ε := by simp only [ε]; ring
      nlinarith
    have hlam_sum : ∑ j, c_vec j * x j = ∑ θ ∈ Θc, lam θ := by
      rw [Fintype.sum_sum_type]
      have h0 : ∑ e : E, c_vec (Sum.inr e) * x (Sum.inr e) = 0 := by simp [c_vec]
      rw [h0, add_zero]
      have h1 : ∑ θ : Θ, c_vec (Sum.inl θ) * x (Sum.inl θ) = ∑ θ : Θ, if θ ∈ Θc then lam θ else 0 :=
        Finset.sum_congr rfl fun θ _ => by simp [c_vec, lam]
      rw [h1, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun θ => θ ∈ Θc) = Θc := by ext θ; simp
      rw [hf]
    rw [hlam_sum]
    have hterm : ∀ θ ∈ Θc, -(μ.μ θ * (d_hi θ * z_of θ)) ≤ lam θ := fun θ hθ => by
      by_cases hd_nn : 0 ≤ d_hi θ
      · obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_inf' (hMstar_ne θ) y
        have hy_le : y e ≤ z_of θ := by
          simp only [z_of]; split_ifs with hsp hsn
          · exact Finset.le_sup' y he
          · rw [← heq]
          · have hs0 : s θ = 0 := le_antisymm (not_lt.mp hsp) (not_lt.mp hsn)
            have he_m0 : e = m₀ θ := by rw [hMstar_s0 θ hs0, Finset.mem_singleton] at he; exact he
            rw [he_m0]
        have h1 := hlam_ge θ hθ e he
        have h2 : μ.μ θ * d_hi θ * y e ≤ μ.μ θ * (d_hi θ * z_of θ) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_le hd_nn) (μ.nonneg θ)
        linarith
      · push Not at hd_nn
        obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup' (hMstar_ne θ) y
        have hy_ge : z_of θ ≤ y e := by
          simp only [z_of]; split_ifs with hsp hsn
          · rw [← heq]
          · exact Finset.inf'_le y he
          · have hs0 : s θ = 0 := le_antisymm (not_lt.mp hsp) (not_lt.mp hsn)
            have he_m0 : e = m₀ θ := by rw [hMstar_s0 θ hs0, Finset.mem_singleton] at he; exact he
            rw [he_m0]
        have h1 := hlam_ge θ hθ e he
        have h2 : μ.μ θ * d_hi θ * y e ≤ μ.μ θ * (d_hi θ * z_of θ) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left hy_ge hd_nn.le) (μ.nonneg θ)
        linarith
    have hsum_ge := Finset.sum_le_sum hterm
    rw [Finset.sum_neg_distrib] at hsum_ge
    linarith
  obtain ⟨u, hu_nn, hu_eq⟩ := conic_farkas A c_vec hdual
  let σc : Θ → E → ℝ := fun θ e =>
    if θ ∈ Θc ∧ e ∈ Mstar θ then u (Sum.inl (θ, e)) else 0
  refine ⟨σc, fun θ _ e => ?_, fun θ hθ => ?_, fun θ _ e he => ?_, fun e heEc x hx => ?_⟩
  · simp only [σc]; split_ifs
    · exact hu_nn _
    · exact le_rfl
  · have hcol := hu_eq (Sum.inl θ)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hcol
    have h0 : ∑ e' : E, u (Sum.inr e') * A (Sum.inr e') (Sum.inl θ) = 0 := by simp [A]
    rw [h0, add_zero] at hcol
    simp only [c_vec, if_pos hθ] at hcol
    rw [← hcol]
    have hre : ∑ θ' : Θ, ∑ e' : E, u (Sum.inl (θ', e')) * A (Sum.inl (θ', e')) (Sum.inl θ) =
        ∑ e' : E, if e' ∈ Mstar θ then u (Sum.inl (θ, e')) else 0 := by
      rw [Finset.sum_eq_single θ]
      · refine Finset.sum_congr rfl fun e' _ => by simp [A, hθ]
      · intro θ' _ hne; refine Finset.sum_eq_zero fun e' _ => by simp [A, hne]
      · intro h; exact absurd (Finset.mem_univ θ) h
    rw [hre]
    have hσ_eq : ∑ e' ∈ Mstar θ, σc θ e' = ∑ e' ∈ Mstar θ, u (Sum.inl (θ, e')) :=
      Finset.sum_congr rfl fun e' he' => by simp [σc, hθ, he']
    rw [hσ_eq]
    have hf : Finset.univ.filter (fun e' => e' ∈ Mstar θ) = Mstar θ := by ext e'; simp
    rw [← hf, Finset.sum_filter]
    simp [hf]
  · simp [σc, he]
  · have hcol := hu_eq (Sum.inr e)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hcol
    have hslack : ∑ e' : E, u (Sum.inr e') * A (Sum.inr e') (Sum.inr e) = -u (Sum.inr e) := by
      rw [Finset.sum_eq_single e]
      · simp [A, heEc]
      · intro e' _ hne; simp [A, hne]
      · intro h; exact absurd (Finset.mem_univ e) h
    rw [hslack] at hcol
    simp only [c_vec] at hcol
    have hsum_d : ∑ θ ∈ Θc, μ.μ θ * σc θ e * d_hi θ =
        ∑ θ' : Θ, ∑ e' : E, u (Sum.inl (θ', e')) * A (Sum.inl (θ', e')) (Sum.inr e) := by
      have hinner : ∀ θ' : Θ,
          ∑ e' : E, u (Sum.inl (θ', e')) * A (Sum.inl (θ', e')) (Sum.inr e) =
          if θ' ∈ Θc then μ.μ θ' * σc θ' e * d_hi θ' else 0 := fun θ' => by
        rw [Finset.sum_eq_single e]
        · by_cases hθ' : θ' ∈ Θc <;> by_cases he' : e ∈ Mstar θ' <;>
            simp [A, σc, hθ', he'] <;> ring
        · intro e' _ hne; simp [A, hne]
        · intro h; exact absurd (Finset.mem_univ e) h
      simp_rw [hinner]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun θ' => θ' ∈ Θc) = Θc := by ext θ'; simp
      rw [hf]
    have hd_nonneg : 0 ≤ ∑ θ ∈ Θc, μ.μ θ * σc θ e * d_hi θ := by
      rw [hsum_d]; linarith [hu_nn (Sum.inr e)]
    have hsup_sum : ∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ x ≤
        ∑ θ ∈ Θc, μ.μ θ * σc θ e * (h θ hi + d_hi θ * (x - hi)) := by
      refine Finset.sum_le_sum fun θ hθ => ?_
      have hnn : 0 ≤ μ.μ θ * σc θ e := by
        refine mul_nonneg (μ.nonneg θ) ?_
        simp only [σc]; split_ifs
        · exact hu_nn _
        · exact le_rfl
      exact mul_le_mul_of_nonneg_left (concave_supergrad_hi (hbdd θ hθ) hx) hnn
    have hexpand : ∑ θ ∈ Θc, μ.μ θ * σc θ e * (h θ hi + d_hi θ * (x - hi)) =
        (∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ hi) +
        (∑ θ ∈ Θc, μ.μ θ * σc θ e * d_hi θ) * (x - hi) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ => by ring
    have hx_hi : x - hi ≤ 0 := sub_nonpos.mpr hx.2
    nlinarith

/-- Level-set Farkas helper for interior level `lo < c < hi`. -/
private lemma regime1_level_interior {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E]
    {μ : FullSupportPrior Θ} {lo hi c : ℝ} (hlo_c : lo < c) (hc_hi : c < hi)
    {s : Θ → ℝ} {h : Θ → ℝ → ℝ} (h_conc : ∀ θ, ConcaveOn ℝ (Set.Icc lo hi) (h θ))
    {m₀ : Θ → E} {Mstar : Θ → Finset E} (hMstar_ne : ∀ θ, (Mstar θ).Nonempty)
    (hMstar_s0 : ∀ θ, s θ = 0 → Mstar θ = {m₀ θ})
    {Θc : Finset Θ} {Ec : Finset E} {gap : ℝ} (hgap_pos : 0 < gap)
    (hΘc_ne' : Θc.Nonempty) (hMstar_Ec : ∀ θ ∈ Θc, Mstar θ ⊆ Ec)
    (h_perturb_le : ∀ (v : E → ℝ) (t : ℝ), 0 < t →
      (∀ e ∈ Ec, c + t * v e ∈ Set.Icc lo hi ∧ |t * v e| < gap / 2) →
      ∑ θ ∈ Θc, μ.μ θ *
        (h θ (c + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) v
                       else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) v
                       else v (m₀ θ))) - h θ c) ≤ 0) :
    ∃ σc : Θ → E → ℝ,
      (∀ θ ∈ Θc, ∀ e, 0 ≤ σc θ e) ∧
      (∀ θ ∈ Θc, ∑ e ∈ Mstar θ, σc θ e = 1) ∧
      (∀ θ ∈ Θc, ∀ e, e ∉ Mstar θ → σc θ e = 0) ∧
      (∀ e ∈ Ec, ∀ x ∈ Set.Icc lo hi,
        ∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ x ≤ ∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ c) := by
  -- Decompose subgradient weight into α(θ,e) ≥ 0 (at D⁺) + β(θ,e) ≥ 0 (at D⁻) via conic_farkas!
  let dR : Θ → ℝ := fun θ => rightDeriv (h θ) hi c
  let dL : Θ → ℝ := fun θ => leftDeriv (h θ) lo c
  let A : (Θ × E) × Bool → Θ ⊕ E → ℝ
    | ((θ', e'), _), Sum.inl θ =>
        if θ' ∈ Θc ∧ e' ∈ Mstar θ' ∧ θ' = θ then 1 else 0
    | ((θ', e'), flag), Sum.inr e =>
        if θ' ∈ Θc ∧ e' ∈ Mstar θ' ∧ e' = e then
          μ.μ θ' * (if flag then dL θ' else dR θ')
        else 0
  let c_vec : Θ ⊕ E → ℝ
    | Sum.inl θ => if θ ∈ Θc then 1 else 0
    | Sum.inr _ => 0
  have hdual : ∀ x : Θ ⊕ E → ℝ, (∀ i, 0 ≤ ∑ j, A i j * x j) → 0 ≤ ∑ j, c_vec j * x j := by
    intro x hx
    let lam : Θ → ℝ := fun θ => x (Sum.inl θ)
    let y : E → ℝ := fun e => x (Sum.inr e)
    have hlam_R : ∀ θ ∈ Θc, ∀ e ∈ Mstar θ, -(μ.μ θ * dR θ * y e) ≤ lam θ := fun θ hθ e he => by
      have hrow := hx ((θ, e), false)
      rw [Fintype.sum_sum_type] at hrow
      have h1 : ∑ θ' : Θ, A ((θ, e), false) (Sum.inl θ') * x (Sum.inl θ') = lam θ := by
        simp [A, lam, hθ, he]
      have h2 : ∑ e' : E, A ((θ, e), false) (Sum.inr e') * x (Sum.inr e') = μ.μ θ * dR θ * y e := by
        simp [A, y, hθ, he]
      linarith
    have hlam_L : ∀ θ ∈ Θc, ∀ e ∈ Mstar θ, -(μ.μ θ * dL θ * y e) ≤ lam θ := fun θ hθ e he => by
      have hrow := hx ((θ, e), true)
      rw [Fintype.sum_sum_type] at hrow
      have h1 : ∑ θ' : Θ, A ((θ, e), true) (Sum.inl θ') * x (Sum.inl θ') = lam θ := by
        simp [A, lam, hθ, he]
      have h2 : ∑ e' : E, A ((θ, e), true) (Sum.inr e') * x (Sum.inr e') = μ.μ θ * dL θ * y e := by
        simp [A, y, hθ, he]
      linarith
    -- Perturb by a' e = c + t * y e on Ec!
    let z_of : Θ → ℝ := fun θ =>
      if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) y
      else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) y
      else y (m₀ θ)
    let dir_deriv : Θ → ℝ := fun θ =>
      if 0 ≤ z_of θ then dR θ * z_of θ else dL θ * z_of θ
    have hopt_deriv : ∑ θ ∈ Θc, μ.μ θ * dir_deriv θ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set ε := (∑ θ ∈ Θc, μ.μ θ * dir_deriv θ) / 2
      have hε : 0 < ε := half_pos hpos
      have hδθ : ∀ θ ∈ Θc, ∃ δ > 0, ∀ t, 0 < t → t < δ →
          dir_deriv θ - ε ≤ (h θ (c + t * z_of θ) - h θ c) / t := fun θ _ => by
        obtain ⟨δ, hδ, hspec⟩ := concave_dir_deriv_interior (h_conc θ) hlo_c hc_hi hε
        exact ⟨δ, hδ, fun t ht0 htδ => (hspec t ht0 htδ).2⟩
      let Ymax : ℝ := 1 + ∑ e ∈ Ec, |y e|
      have hYmax_pos : 0 < Ymax := by
        have : 0 ≤ ∑ e ∈ Ec, |y e| := Finset.sum_nonneg fun e _ => abs_nonneg _
        linarith
      have hy_le_Ymax : ∀ e ∈ Ec, |y e| ≤ Ymax := fun e he => by
        have : |y e| ≤ ∑ e' ∈ Ec, |y e'| :=
          Finset.single_le_sum (f := fun e' => |y e'|) (fun e' _ => abs_nonneg _) he
        linarith
      let δ_min : ℝ := Θc.inf' hΘc_ne' (fun θ => if hθ : θ ∈ Θc then (hδθ θ hθ).choose else 1)
      have hδ_min_pos : 0 < δ_min := by
        obtain ⟨θ, hθ, heq⟩ := Finset.exists_mem_eq_inf' hΘc_ne'
          (fun θ => if hθ : θ ∈ Θc then (hδθ θ hθ).choose else 1)
        dsimp only [δ_min]
        rw [heq, dif_pos hθ]
        exact (hδθ θ hθ).choose_spec.1
      set margin := min (c - lo) (hi - c)
      have hmargin_pos : 0 < margin := lt_min (sub_pos.mpr hlo_c) (sub_pos.mpr hc_hi)
      set t := min (δ_min / 2) (min (margin / Ymax) (gap / (4 * Ymax)))
      have ht_pos : 0 < t := lt_min (by linarith) (lt_min (div_pos hmargin_pos hYmax_pos)
        (div_pos hgap_pos (by linarith)))
      have hv_cond : ∀ e ∈ Ec, c + t * y e ∈ Set.Icc lo hi ∧ |t * y e| < gap / 2 := fun e he => by
        have hyeM := hy_le_Ymax e he
        have ht1 : t ≤ margin / Ymax := le_trans (min_le_right _ _) (min_le_left _ _)
        have ht2 : t ≤ gap / (4 * Ymax) := le_trans (min_le_right _ _) (min_le_right _ _)
        have hty_m : |t * y e| ≤ margin := by
          rw [abs_mul, abs_of_pos ht_pos]
          calc t * |y e| ≤ (margin / Ymax) * Ymax :=
                mul_le_mul ht1 hyeM (abs_nonneg _) (div_nonneg hmargin_pos.le hYmax_pos.le)
            _ = margin := div_mul_cancel₀ _ hYmax_pos.ne'
        have hty_g : |t * y e| ≤ gap / 4 := by
          rw [abs_mul, abs_of_pos ht_pos]
          calc t * |y e| ≤ (gap / (4 * Ymax)) * Ymax :=
                mul_le_mul ht2 hyeM (abs_nonneg _) (div_nonneg hgap_pos.le (by linarith))
            _ = gap / 4 := by field_simp
        have hmlo : margin ≤ c - lo := min_le_left _ _
        have hmhi : margin ≤ hi - c := min_le_right _ _
        have habs := abs_le.mp hty_m
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      have hle0 := h_perturb_le y t ht_pos hv_cond
      have hdiv0 : ∑ θ ∈ Θc, μ.μ θ * ((h θ (c + t * z_of θ) - h θ c) / t) ≤ 0 := by
        have hd := div_nonpos_of_nonpos_of_nonneg hle0 ht_pos.le
        rw [Finset.sum_div] at hd
        refine le_trans ?_ hd
        refine Finset.sum_le_sum fun θ _ => by simp only [z_of, mul_div_assoc]; exact le_rfl
      have hlb : ∑ θ ∈ Θc, μ.μ θ * (dir_deriv θ - ε) ≤
          ∑ θ ∈ Θc, μ.μ θ * ((h θ (c + t * z_of θ) - h θ c) / t) := by
        refine Finset.sum_le_sum fun θ hθ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
        have ht_lt : t < (hδθ θ hθ).choose := by
          have h1 : t ≤ δ_min / 2 := min_le_left _ _
          have h2 : δ_min ≤ (hδθ θ hθ).choose := by
            have := Finset.inf'_le (fun θ' => if hθ' : θ' ∈ Θc then (hδθ θ' hθ').choose else 1) hθ
            rwa [dif_pos hθ] at this
          linarith
        exact (hδθ θ hθ).choose_spec.2 t ht_pos ht_lt
      have hμ_le1 : ∑ θ ∈ Θc, μ.μ θ ≤ 1 := by
        rw [← μ.sum_one]
        exact Finset.sum_le_univ_sum_of_nonneg μ.nonneg
      have hsum_sub : ∑ θ ∈ Θc, μ.μ θ * (dir_deriv θ - ε) =
          (∑ θ ∈ Θc, μ.μ θ * dir_deriv θ) - ε * ∑ θ ∈ Θc, μ.μ θ := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, mul_comm]
      have hε2 : ∑ θ ∈ Θc, μ.μ θ * dir_deriv θ = 2 * ε := by simp only [ε]; ring
      nlinarith
    have hlam_sum : ∑ j, c_vec j * x j = ∑ θ ∈ Θc, lam θ := by
      rw [Fintype.sum_sum_type]
      have h0 : ∑ e : E, c_vec (Sum.inr e) * x (Sum.inr e) = 0 := by simp [c_vec]
      rw [h0, add_zero]
      have h1 : ∑ θ : Θ, c_vec (Sum.inl θ) * x (Sum.inl θ) = ∑ θ : Θ, if θ ∈ Θc then lam θ else 0 :=
        Finset.sum_congr rfl fun θ _ => by simp [c_vec, lam]
      rw [h1, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun θ => θ ∈ Θc) = Θc := by ext θ; simp
      rw [hf]
    rw [hlam_sum]
    -- For every θ ∈ Θc, show -(μ θ * dir_deriv θ) ≤ lam θ!
    -- Note: dir_deriv θ = d * z_of θ where d ∈ {dR θ, dL θ} and z_of θ = y e₀ for some e₀ ∈ Mstar θ!
    have hterm : ∀ θ ∈ Θc, -(μ.μ θ * dir_deriv θ) ≤ lam θ := fun θ hθ => by
      -- In fact z_of θ is literally y e₀ for some e₀ ∈ Mstar θ!
      have hex_e : ∃ e₀ ∈ Mstar θ, y e₀ = z_of θ := by
        simp only [z_of]; split_ifs with hsp hsn
        · obtain ⟨e₀, he₀, heq⟩ := Finset.exists_mem_eq_sup' (hMstar_ne θ) y
          exact ⟨e₀, he₀, heq.symm⟩
        · obtain ⟨e₀, he₀, heq⟩ := Finset.exists_mem_eq_inf' (hMstar_ne θ) y
          exact ⟨e₀, he₀, heq.symm⟩
        · have hs0 : s θ = 0 := le_antisymm (not_lt.mp hsp) (not_lt.mp hsn)
          exact ⟨m₀ θ, by rw [hMstar_s0 θ hs0]; exact Finset.mem_singleton_self _, rfl⟩
      obtain ⟨e₀, he₀, he₀_eq⟩ := hex_e
      simp only [dir_deriv]
      split_ifs
      · have h1 := hlam_R θ hθ e₀ he₀
        rw [he₀_eq] at h1
        linarith
      · have h1 := hlam_L θ hθ e₀ he₀
        rw [he₀_eq] at h1
        linarith
    have hsum_ge := Finset.sum_le_sum hterm
    rw [Finset.sum_neg_distrib] at hsum_ge
    linarith
  obtain ⟨u, hu_nn, hu_eq⟩ := conic_farkas A c_vec hdual
  let α : Θ → E → ℝ := fun θ e => if θ ∈ Θc ∧ e ∈ Mstar θ then u ((θ, e), false) else 0
  let γ_w : Θ → E → ℝ := fun θ e => if θ ∈ Θc ∧ e ∈ Mstar θ then u ((θ, e), true) else 0
  let σc : Θ → E → ℝ := fun θ e => α θ e + γ_w θ e
  refine ⟨σc, fun θ _ e => ?_, fun θ hθ => ?_, fun θ _ e he => ?_, fun e heEc x hx => ?_⟩
  · have h1 : 0 ≤ α θ e := by simp only [α]; split_ifs; exact hu_nn _; exact le_rfl
    have h2 : 0 ≤ γ_w θ e := by simp only [γ_w]; split_ifs; exact hu_nn _; exact le_rfl
    exact add_nonneg h1 h2
  · have hcol := hu_eq (Sum.inl θ)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hcol
    simp only [c_vec, if_pos hθ] at hcol
    rw [← hcol]
    have hre : ∑ θ' : Θ, ∑ e' : E, ∑ flag : Bool,
        u ((θ', e'), flag) * A ((θ', e'), flag) (Sum.inl θ) =
        ∑ e' : E, if e' ∈ Mstar θ then u ((θ, e'), false) + u ((θ, e'), true) else 0 := by
      rw [Finset.sum_eq_single θ]
      · refine Finset.sum_congr rfl fun e' _ => by
          rw [Fintype.sum_bool]
          by_cases he' : e' ∈ Mstar θ <;> simp [A, hθ, he', add_comm]
      · intro θ' _ hne; refine Finset.sum_eq_zero fun e' _ => by
          rw [Fintype.sum_bool]; simp [A, hne]
      · intro h; exact absurd (Finset.mem_univ θ) h
    rw [hre]
    have hσ_eq : ∑ e' ∈ Mstar θ, σc θ e' =
        ∑ e' ∈ Mstar θ, (u ((θ, e'), false) + u ((θ, e'), true)) :=
      Finset.sum_congr rfl fun e' he' => by simp [σc, α, γ_w, hθ, he']
    rw [hσ_eq]
    have hf : Finset.univ.filter (fun e' => e' ∈ Mstar θ) = Mstar θ := by ext e'; simp
    rw [← hf, Finset.sum_filter]
    simp [hf]
  · simp [σc, α, γ_w, he]
  · have hcol := hu_eq (Sum.inr e)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hcol
    simp only [c_vec] at hcol
    have hbal : ∑ θ ∈ Θc, μ.μ θ * (α θ e * dR θ + γ_w θ e * dL θ) = 0 := by
      rw [← hcol]
      have hinner : ∀ θ' : Θ,
          ∑ e' : E, ∑ flag : Bool, u ((θ', e'), flag) * A ((θ', e'), flag) (Sum.inr e) =
          if θ' ∈ Θc then μ.μ θ' * (α θ' e * dR θ' + γ_w θ' e * dL θ') else 0 := fun θ' => by
        rw [Finset.sum_eq_single e]
        · rw [Fintype.sum_bool]
          by_cases hθ' : θ' ∈ Θc <;> by_cases he' : e ∈ Mstar θ' <;>
            simp [A, α, γ_w, hθ', he'] <;> ring
        · intro e' _ hne; rw [Fintype.sum_bool]; simp [A, hne]
        · intro h; exact absurd (Finset.mem_univ e) h
      simp_rw [hinner]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun θ' => θ' ∈ Θc) = Θc := by ext θ'; simp
      rw [hf]
    have hsup_sum : ∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ x ≤
        ∑ θ ∈ Θc, (μ.μ θ * σc θ e * h θ c +
          μ.μ θ * (α θ e * dR θ + γ_w θ e * dL θ) * (x - c)) := by
      refine Finset.sum_le_sum fun θ hθ => ?_
      have hα_nn : 0 ≤ α θ e := by simp only [α]; split_ifs; exact hu_nn _; exact le_rfl
      have hγ_nn : 0 ≤ γ_w θ e := by simp only [γ_w]; split_ifs; exact hu_nn _; exact le_rfl
      have hsR : h θ x ≤ h θ c + dR θ * (x - c) :=
        concave_supergrad (h_conc θ) hlo_c hc_hi le_rfl
          (rightDeriv_le_leftDeriv (h_conc θ) hlo_c hc_hi) hx
      have hsL : h θ x ≤ h θ c + dL θ * (x - c) :=
        concave_supergrad (h_conc θ) hlo_c hc_hi
          (rightDeriv_le_leftDeriv (h_conc θ) hlo_c hc_hi) le_rfl hx
      have h1 := mul_le_mul_of_nonneg_left hsR (mul_nonneg (μ.nonneg θ) hα_nn)
      have h2 := mul_le_mul_of_nonneg_left hsL (mul_nonneg (μ.nonneg θ) hγ_nn)
      simp only [σc]
      linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hbal, zero_mul, add_zero] at hsup_sum
    exact hsup_sum

/-- Core 1D compact-interval theorem (Steps 1–4 of Theorem 1):
For ANY finite evidence structure `S`, ANY full-support prior `μ`, ANY bidirectional
`s : Θ → ℝ`, and ANY continuous concave `h : Θ → ℝ → ℝ` on `[lo, hi]`, there exist
`a* : E → [lo, hi]`, `σ`, and `β` forming an exact PBE of the 1D auxiliary game and
globally maximizing the commitment objective `F`. -/
private theorem regime1_1D_core {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E]
    (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ)
    {lo hi : ℝ} (hle : lo ≤ hi) (s : Θ → ℝ)
    (h : Θ → ℝ → ℝ)
    (h_cont : ∀ θ, ContinuousOn (h θ) (Set.Icc lo hi))
    (h_conc : ∀ θ, ConcaveOn ℝ (Set.Icc lo hi) (h θ)) :
    let F : (E → ℝ) → ℝ := fun a =>
      ∑ θ, μ.μ θ *
        (if 0 < s θ then h θ ((S.M θ).sup' (S.nonempty_M θ) a)
         else if s θ < 0 then h θ ((S.M θ).inf' (S.nonempty_M θ) a)
         else (S.M θ).sup' (S.nonempty_M θ) (fun e => h θ (a e)))
    ∃ (a : E → ℝ) (σ : Θ → E → ℝ) (β : E → Θ → ℝ),
      (∀ e, a e ∈ Set.Icc lo hi) ∧
      IsSenderStrategy S σ ∧
      (∀ θ e, 0 < σ θ e → ∀ e' ∈ S.M θ, s θ * a e' ≤ s θ * a e) ∧
      IsAdmissibleBelief S β ∧
      (∀ e, 0 < ∑ θ, μ.μ θ * σ θ e →
        ∀ θ, β e θ = (μ.μ θ * σ θ e) / (∑ θ', μ.μ θ' * σ θ' e)) ∧
      (∀ e, ∀ x ∈ Set.Icc lo hi, ∑ θ, β e θ * h θ x ≤ ∑ θ, β e θ * h θ (a e)) ∧
      (∑ θ, μ.μ θ * ∑ e, σ θ e * h θ (a e) = F a) ∧
      (∀ a' : E → ℝ, (∀ e, a' e ∈ Set.Icc lo hi) → F a' ≤ F a) := by
  intro F
  -- Degenerate case lo = hi: every action is lo.
  rcases eq_or_lt_of_le hle with rfl | hlo_hi
  · let f_pick : Θ → E := fun θ => (S.nonempty_M θ).choose
    have hf_mem : ∀ θ, f_pick θ ∈ S.M θ := fun θ => (S.nonempty_M θ).choose_spec
    let σ := pureStrat f_pick
    let β : E → Θ → ℝ := fun e =>
      if hp : 0 < ∑ θ, μ.μ θ * σ θ e then
        fun θ => (μ.μ θ * σ θ e) / (∑ θ', μ.μ θ' * σ θ' e)
      else pointBelief (S.Minv_nonempty e).choose
    refine ⟨fun _ => lo, σ, β, fun _ => ⟨le_rfl, le_rfl⟩,
      (isPureSenderStrategy_pureStrat S f_pick hf_mem).1,
      fun _ _ _ _ _ => le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun e θ => ?_, fun e => ?_, fun e θ he => ?_⟩
      · simp only [β]; split_ifs with hp
        · exact div_nonneg (mul_nonneg (μ.nonneg θ) ((isPureSenderStrategy_pureStrat S f_pick hf_mem).1.1 θ e)) hp.le
        · unfold pointBelief; split_ifs <;> norm_num
      · simp only [β]; split_ifs with hp
        · rw [← Finset.sum_div, div_self hp.ne']
        · simp [pointBelief]
      · simp only [β]; split_ifs with hp
        · have hσ0 : σ θ e = 0 := (isPureSenderStrategy_pureStrat S f_pick hf_mem).1.2.2 θ e he
          simp [hσ0]
        · unfold pointBelief; split_ifs with hθ
          · subst hθ
            exact absurd (S.mem_Minv.mp (S.Minv_nonempty e).choose_spec) he
          · rfl
    · intro e hp θ; simp [β, hp]
    · intro e x hx
      have hx_eq : x = lo := le_antisymm hx.2 hx.1
      rw [hx_eq]
    · simp only [σ, pureStrat, F]
      refine Finset.sum_congr rfl fun θ _ => ?_
      have hsup : (S.M θ).sup' (S.nonempty_M θ) (fun _ => lo) = lo := by simp
      have hinf : (S.M θ).inf' (S.nonempty_M θ) (fun _ => lo) = lo := by simp
      have hsuph : (S.M θ).sup' (S.nonempty_M θ) (fun _ => h θ lo) = h θ lo := by simp
      simp [hsup, hinf, hsuph]
    · intro a' ha'
      have ha'_eq : a' = fun _ => lo := funext fun e => le_antisymm (ha' e).2 (ha' e).1
      rw [ha'_eq]
  -- Non-degenerate case: lo < hi.
  -- Step 1: Existence of global maximizer a₀ of F on box = [lo, hi]^E.
  let box : Set (E → ℝ) := Set.univ.pi (fun _ => Set.Icc lo hi)
  have hbox_compact : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hbox_ne : box.Nonempty := ⟨fun _ => lo, fun _ _ => ⟨le_rfl, hlo_hi.le⟩⟩
  have hF_cont : ContinuousOn F box := regime1_F_continuousOn S μ s h h_cont
  obtain ⟨a₀, ha₀_box, ha₀_max⟩ := hbox_compact.exists_isMaxOn hbox_ne hF_cont
  -- Step 2: Peak intervals [p_lo θ, p_hi θ], credible ranges [r_lo e, r_hi e], Lemma 1.1 & Lemma 1.2.
  have hpeaks := fun θ => concave_peak_interval hlo_hi.le (h_cont θ) (h_conc θ)
  let p_lo : Θ → ℝ := fun θ => (hpeaks θ).choose
  let p_hi : Θ → ℝ := fun θ => (hpeaks θ).choose_spec.choose
  have hp_spec : ∀ θ,
      lo ≤ p_lo θ ∧ p_lo θ ≤ p_hi θ ∧ p_hi θ ≤ hi ∧
      (∀ x ∈ Set.Icc (p_lo θ) (p_hi θ), ∀ y ∈ Set.Icc lo hi, h θ y ≤ h θ x) ∧
      (∀ x ∈ Set.Icc lo hi, x < p_lo θ → h θ x < h θ (p_lo θ)) ∧
      (∀ x ∈ Set.Icc lo hi, p_hi θ < x → h θ x < h θ (p_hi θ)) ∧
      (∀ x y, lo ≤ x → x ≤ y → y ≤ p_lo θ → h θ x ≤ h θ y) ∧
      (∀ x y, p_hi θ ≤ x → x ≤ y → y ≤ hi → h θ y ≤ h θ x) :=
    fun θ => (hpeaks θ).choose_spec.choose_spec
  let r_lo : E → ℝ := fun e => (S.Minv e).inf' (S.Minv_nonempty e) p_lo
  let r_hi : E → ℝ := fun e => (S.Minv e).sup' (S.Minv_nonempty e) p_hi
  have hr_bounds : ∀ e, lo ≤ r_lo e ∧ r_lo e ≤ r_hi e ∧ r_hi e ≤ hi := fun e => by
    obtain ⟨θ, hθ⟩ := S.Minv_nonempty e
    refine ⟨Finset.le_inf' _ _ (fun θ' _ => (hp_spec θ').1), ?_,
      Finset.sup'_le _ _ (fun θ' _ => (hp_spec θ').2.2.1)⟩
    exact le_trans (Finset.inf'_le p_lo hθ) (le_trans (hp_spec θ).2.1 (Finset.le_sup' p_hi hθ))
  -- Lemma 1.1: Credible-range realizability.
  have h_credible : ∀ e, ∀ c ∈ Set.Icc (r_lo e) (r_hi e),
      ∃ βe : Θ → ℝ, (∀ θ, 0 ≤ βe θ) ∧ (∑ θ, βe θ = 1) ∧
        (∀ θ, e ∉ S.M θ → βe θ = 0) ∧
        (∀ x ∈ Set.Icc lo hi, ∑ θ, βe θ * h θ x ≤ ∑ θ, βe θ * h θ c) := by
    intro e c hc
    obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ := Finset.exists_mem_eq_inf' (S.Minv_nonempty e) p_lo
    obtain ⟨θ₂, hθ₂_mem, hθ₂_eq⟩ := Finset.exists_mem_eq_sup' (S.Minv_nonempty e) p_hi
    have hc_Icc : c ∈ Set.Icc lo hi := ⟨le_trans (hr_bounds e).1 hc.1, le_trans hc.2 (hr_bounds e).2.2⟩
    by_cases h1 : c ≤ p_hi θ₁
    · -- c ∈ [p_lo θ₁, p_hi θ₁]: take point belief δ_{θ₁}
      refine ⟨pointBelief θ₁, fun θ => by unfold pointBelief; split_ifs <;> norm_num,
        by simp [pointBelief], fun θ hnot => by
          unfold pointBelief; split_ifs with hθ
          · subst hθ; exact absurd (S.mem_Minv.mp hθ₁_mem) hnot
          · rfl,
        fun x hx => ?_⟩
      simp only [sum_pointBelief]
      exact (hp_spec θ₁).2.2.2.1 c ⟨by linarith [hc.1, hθ₁_eq], h1⟩ x hx
    · by_cases h2 : p_lo θ₂ ≤ c
      · -- c ∈ [p_lo θ₂, p_hi θ₂]: take point belief δ_{θ₂}
        refine ⟨pointBelief θ₂, fun θ => by unfold pointBelief; split_ifs <;> norm_num,
          by simp [pointBelief], fun θ hnot => by
            unfold pointBelief; split_ifs with hθ
            · subst hθ; exact absurd (S.mem_Minv.mp hθ₂_mem) hnot
            · rfl,
          fun x hx => ?_⟩
        simp only [sum_pointBelief]
        exact (hp_spec θ₂).2.2.2.1 c ⟨h2, by linarith [hc.2, hθ₂_eq]⟩ x hx
      · -- Strict interior: p_hi θ₁ < c < p_lo θ₂
        push Not at h1 h2
        have hlo_c : lo < c := lt_of_le_of_lt (le_trans (hp_spec θ₁).1 (hp_spec θ₁).2.1) h1
        have hc_hi : c < hi := lt_of_lt_of_le h2 (le_trans (hp_spec θ₂).2.1 (hp_spec θ₂).2.2.1)
        set d₁ := leftDeriv (h θ₁) lo c
        set d₂ := rightDeriv (h θ₂) hi c
        have hd₁_neg : d₁ < 0 := by
          have hsec : d₁ ≤ sec (h θ₁) (p_hi θ₁) c :=
            leftDeriv_le_sec (h_conc θ₁) hlo_c hc_hi ⟨le_trans (hp_spec θ₁).1 (hp_spec θ₁).2.1, h1⟩
          have hlt_val : h θ₁ c < h θ₁ (p_hi θ₁) := (hp_spec θ₁).2.2.2.2.2.1 c hc_Icc h1
          have hsec_neg : sec (h θ₁) (p_hi θ₁) c < 0 :=
            div_neg_of_neg_of_pos (sub_neg.mpr hlt_val) (sub_pos.mpr h1)
          exact lt_of_le_of_lt hsec hsec_neg
        have hd₂_pos : 0 < d₂ := by
          have hsec : sec (h θ₂) c (p_lo θ₂) ≤ d₂ :=
            sec_le_rightDeriv (h_conc θ₂) hlo_c hc_hi ⟨h2, le_trans (hp_spec θ₂).2.1 (hp_spec θ₂).2.2.1⟩
          have hlt_val : h θ₂ c < h θ₂ (p_lo θ₂) := (hp_spec θ₂).2.2.2.2.1 c hc_Icc h2
          have hsec_pos : 0 < sec (h θ₂) c (p_lo θ₂) :=
            div_pos (sub_pos.mpr hlt_val) (sub_pos.mpr h2)
          exact lt_of_lt_of_le hsec_pos hsec
        set lam := (-d₁) / (d₂ - d₁)
        have hdenom : 0 < d₂ - d₁ := by linarith
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hdenom.le
        have hlam1 : 0 ≤ 1 - lam := by
          rw [sub_nonneg]; exact (div_le_one hdenom).mpr (by linarith)
        have hbal : (1 - lam) * d₁ + lam * d₂ = 0 := by
          simp only [lam]; field_simp; ring
        let βe : Θ → ℝ := fun θ => (1 - lam) * pointBelief θ₁ θ + lam * pointBelief θ₂ θ
        refine ⟨βe, fun θ => ?_, ?_, fun θ hnot => ?_, fun x hx => ?_⟩
        · have hb1 : 0 ≤ pointBelief θ₁ θ := by unfold pointBelief; split_ifs <;> norm_num
          have hb2 : 0 ≤ pointBelief θ₂ θ := by unfold pointBelief; split_ifs <;> norm_num
          exact add_nonneg (mul_nonneg hlam1 hb1) (mul_nonneg hlam0 hb2)
        · simp only [βe, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hsum1 : ∑ θ : Θ, pointBelief θ₁ θ = 1 := by simp [pointBelief]
          have hsum2 : ∑ θ : Θ, pointBelief θ₂ θ = 1 := by simp [pointBelief]
          rw [hsum1, hsum2]; ring
        · have h10 : pointBelief θ₁ θ = 0 := by
            unfold pointBelief; split_ifs with hθ
            · subst hθ; exact absurd (S.mem_Minv.mp hθ₁_mem) hnot
            · rfl
          have h20 : pointBelief θ₂ θ = 0 := by
            unfold pointBelief; split_ifs with hθ
            · subst hθ; exact absurd (S.mem_Minv.mp hθ₂_mem) hnot
            · rfl
          simp [βe, h10, h20]
        · have hsum_eval : ∀ z, ∑ θ, βe θ * h θ z = (1 - lam) * h θ₁ z + lam * h θ₂ z := fun z => by
            simp only [βe, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_pointBelief]
          rw [hsum_eval x, hsum_eval c]
          have hs1 : h θ₁ x ≤ h θ₁ c + d₁ * (x - c) :=
            concave_supergrad (h_conc θ₁) hlo_c hc_hi
              (rightDeriv_le_leftDeriv (h_conc θ₁) hlo_c hc_hi) le_rfl hx
          have hs2 : h θ₂ x ≤ h θ₂ c + d₂ * (x - c) :=
            concave_supergrad (h_conc θ₂) hlo_c hc_hi
              le_rfl (rightDeriv_le_leftDeriv (h_conc θ₂) hlo_c hc_hi) hx
          have h1m := mul_le_mul_of_nonneg_left hs1 hlam1
          have h2m := mul_le_mul_of_nonneg_left hs2 hlam0
          have hbalx : ((1 - lam) * d₁ + lam * d₂) * (x - c) = 0 := by rw [hbal, zero_mul]
          linarith
  -- Lemma 1.2: Clamping preserves global optimality.
  let clampVal : E → ℝ → ℝ := fun e x => min (r_hi e) (max (r_lo e) x)
  have h_clamp_step : ∀ (a : E → ℝ) (e₀ : E), (∀ e, a e ∈ Set.Icc lo hi) →
      F a ≤ F (Function.update a e₀ (clampVal e₀ (a e₀))) := by
    intro a e₀ ha
    set c₀ := clampVal e₀ (a e₀)
    set a' := Function.update a e₀ c₀
    refine Finset.sum_le_sum fun θ _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
    by_cases he₀ : e₀ ∈ S.M θ
    · have hθ_Minv : θ ∈ S.Minv e₀ := S.mem_Minv.mpr he₀
      have hrlo_le : r_lo e₀ ≤ p_lo θ := Finset.inf'_le p_lo hθ_Minv
      have hphi_le : p_hi θ ≤ r_hi e₀ := Finset.le_sup' p_hi hθ_Minv
      by_cases hlow : a e₀ < r_lo e₀
      · have hc₀_eq : c₀ = r_lo e₀ := by
          simp only [c₀, clampVal, max_eq_left hlow.le, min_eq_right (hr_bounds e₀).2.1]
        have ha'_ge : ∀ e, a e ≤ a' e := fun e => by
          by_cases h : e = e₀
          · subst h; simp [a', hc₀_eq, hlow.le]
          · simp [a', h]
        have ha'_e₀ : a' e₀ = r_lo e₀ := by simp [a', hc₀_eq]
        split_ifs with hsp hsn
        · set m1 := (S.M θ).sup' (S.nonempty_M θ) a
          set m2 := (S.M θ).sup' (S.nonempty_M θ) a'
          have hm_le : m1 ≤ m2 := Finset.sup'_le _ _ fun e he => le_trans (ha'_ge e) (Finset.le_sup' a' he)
          by_cases hm1_lt : m1 < r_lo e₀
          · have hm2_le : m2 ≤ r_lo e₀ := by
              refine Finset.sup'_le _ _ fun e he => ?_
              by_cases h : e = e₀
              · subst h; simp [a', hc₀_eq]
              · simp only [a', Function.update_of_ne h]
                exact le_trans (Finset.le_sup' a he) hm1_lt.le
            have hm1_ge_lo : lo ≤ m1 := le_trans (ha e₀).1 (Finset.le_sup' a he₀)
            exact (hp_spec θ).2.2.2.2.2.2.1 m1 m2 hm1_ge_lo hm_le (le_trans hm2_le hrlo_le)
          · push Not at hm1_lt
            have hm2_le : m2 ≤ m1 := by
              refine Finset.sup'_le _ _ fun e he => ?_
              by_cases h : e = e₀
              · subst h; simp [a', hc₀_eq, hm1_lt]
              · simp only [a', Function.update_of_ne h]
                exact Finset.le_sup' a he
            rw [le_antisymm hm2_le hm_le]
        · set m1 := (S.M θ).inf' (S.nonempty_M θ) a
          set m2 := (S.M θ).inf' (S.nonempty_M θ) a'
          have hm_le : m1 ≤ m2 := Finset.le_inf' _ _ fun e he => le_trans (Finset.inf'_le a he) (ha'_ge e)
          have hm2_le : m2 ≤ r_lo e₀ := le_trans (Finset.inf'_le a' he₀) ha'_e₀.le
          have hm1_ge_lo : lo ≤ m1 := Finset.le_inf' _ _ fun e _ => (ha e).1
          exact (hp_spec θ).2.2.2.2.2.2.1 m1 m2 hm1_ge_lo hm_le (le_trans hm2_le hrlo_le)
        · refine Finset.sup'_le _ _ fun e he => ?_
          by_cases heq : e = e₀
          · rw [heq]
            have hmono : h θ (a e₀) ≤ h θ (a' e₀) := by
              rw [ha'_e₀]
              exact (hp_spec θ).2.2.2.2.2.2.1 (a e₀) (r_lo e₀) (ha e₀).1 hlow.le hrlo_le
            exact le_trans hmono (Finset.le_sup' (fun e' => h θ (a' e')) he₀)
          · have ha'_eq : a' e = a e := by simp [a', heq]
            rw [← ha'_eq]
            exact Finset.le_sup' (fun e' => h θ (a' e')) he
      · push Not at hlow
        by_cases hhigh : r_hi e₀ < a e₀
        · have hc₀_eq : c₀ = r_hi e₀ := by
            simp only [c₀, clampVal, max_eq_right hlow, min_eq_left hhigh.le]
          have ha'_le : ∀ e, a' e ≤ a e := fun e => by
            by_cases h : e = e₀
            · subst h; simp [a', hc₀_eq, hhigh.le]
            · simp [a', h]
          have ha'_e₀ : a' e₀ = r_hi e₀ := by simp [a', hc₀_eq]
          split_ifs with hsp hsn
          · set m1 := (S.M θ).sup' (S.nonempty_M θ) a
            set m2 := (S.M θ).sup' (S.nonempty_M θ) a'
            have hm_le : m2 ≤ m1 := Finset.sup'_le _ _ fun e he => le_trans (ha'_le e) (Finset.le_sup' a he)
            have hm2_ge : r_hi e₀ ≤ m2 := le_trans ha'_e₀.ge (Finset.le_sup' a' he₀)
            have hm1_le_hi : m1 ≤ hi := Finset.sup'_le _ _ fun e _ => (ha e).2
            exact (hp_spec θ).2.2.2.2.2.2.2 m2 m1 (le_trans hphi_le hm2_ge) hm_le hm1_le_hi
          · set m1 := (S.M θ).inf' (S.nonempty_M θ) a
            set m2 := (S.M θ).inf' (S.nonempty_M θ) a'
            have hm_le : m2 ≤ m1 := Finset.le_inf' _ _ fun e he => le_trans (Finset.inf'_le a' he) (ha'_le e)
            by_cases hm1_gt : r_hi e₀ < m1
            · have hm2_ge : r_hi e₀ ≤ m2 := by
                refine Finset.le_inf' _ _ fun e he => ?_
                by_cases h : e = e₀
                · subst h; simp [a', hc₀_eq]
                · simp only [a', Function.update_of_ne h]
                  exact le_trans hm1_gt.le (Finset.inf'_le a he)
              have hm1_le_hi : m1 ≤ hi := le_trans (Finset.inf'_le a he₀) (ha e₀).2
              exact (hp_spec θ).2.2.2.2.2.2.2 m2 m1 (le_trans hphi_le hm2_ge) hm_le hm1_le_hi
            · push Not at hm1_gt
              have hm2_ge : m1 ≤ m2 := by
                refine Finset.le_inf' _ _ fun e he => ?_
                by_cases h : e = e₀
                · subst h; simp [a', hc₀_eq, hm1_gt]
                · simp only [a', Function.update_of_ne h]
                  exact Finset.inf'_le a he
              rw [le_antisymm hm_le hm2_ge]
          · refine Finset.sup'_le _ _ fun e he => ?_
            by_cases heq : e = e₀
            · rw [heq]
              have hanti : h θ (a e₀) ≤ h θ (a' e₀) := by
                rw [ha'_e₀]
                exact (hp_spec θ).2.2.2.2.2.2.2 (r_hi e₀) (a e₀) hphi_le hhigh.le (ha e₀).2
              exact le_trans hanti (Finset.le_sup' (fun e' => h θ (a' e')) he₀)
            · have ha'_eq : a' e = a e := by simp [a', heq]
              rw [← ha'_eq]
              exact Finset.le_sup' (fun e' => h θ (a' e')) he
        · -- Already in [r_lo e₀, r_hi e₀]: unchanged
          push Not at hhigh
          have hc₀_eq : c₀ = a e₀ := by
            simp only [c₀, clampVal, max_eq_right hlow, min_eq_right hhigh]
          have ha'_eq : a' = a := by simp [a', hc₀_eq]
          rw [ha'_eq]
    · -- e₀ ∉ M θ: completely unaffected
      have heq_on : ∀ e ∈ S.M θ, a' e = a e := fun e he => by
        simp [a', Function.update, show e ≠ e₀ from fun h => he₀ (h ▸ he)]
      have hsup : (S.M θ).sup' (S.nonempty_M θ) a' = (S.M θ).sup' (S.nonempty_M θ) a :=
        Finset.sup'_congr (S.nonempty_M θ) rfl heq_on
      have hinf : (S.M θ).inf' (S.nonempty_M θ) a' = (S.M θ).inf' (S.nonempty_M θ) a :=
        Finset.inf'_congr (S.nonempty_M θ) rfl heq_on
      have hsuph : (S.M θ).sup' (S.nonempty_M θ) (fun e => h θ (a' e)) =
          (S.M θ).sup' (S.nonempty_M θ) (fun e => h θ (a e)) :=
        Finset.sup'_congr (S.nonempty_M θ) rfl (fun e he => by rw [heq_on e he])
      simp [hsup, hinf, hsuph]
  -- Apply clamping across all messages by induction on Finset E.
  have h_clamp_finset : ∀ (T : Finset E),
      let aT : E → ℝ := fun e => if e ∈ T then clampVal e (a₀ e) else a₀ e
      (∀ e, aT e ∈ Set.Icc lo hi) ∧ F a₀ ≤ F aT := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨fun e => ha₀_box e (Set.mem_univ e), le_rfl⟩
    | @insert e₀ T he₀ ih =>
      dsimp only at ih ⊢
      let aT : E → ℝ := fun e => if e ∈ T then clampVal e (a₀ e) else a₀ e
      have hupd : (fun e => if e ∈ insert e₀ T then clampVal e (a₀ e) else a₀ e) =
          Function.update aT e₀ (clampVal e₀ (aT e₀)) := by
        funext e
        by_cases he : e = e₀
        · subst he; simp [aT, he₀]
        · simp [aT, he]
      refine ⟨fun e => ?_, le_trans ih.2 (by rw [hupd]; exact h_clamp_step aT e₀ ih.1)⟩
      by_cases he : e = e₀
      · subst he
        simp only [Finset.mem_insert_self, ↓reduceIte, clampVal]
        exact ⟨le_trans (hr_bounds e).1 (le_min (hr_bounds e).2.1 (le_max_left _ _)),
               le_trans (min_le_left _ _) (hr_bounds e).2.2⟩
      · simp only [Finset.mem_insert, he, false_or]
        exact ih.1 e
  let astar : E → ℝ := fun e => clampVal e (a₀ e)
  have hastar_mem : ∀ e, astar e ∈ Set.Icc (r_lo e) (r_hi e) := fun e =>
    ⟨le_min (hr_bounds e).2.1 (le_max_left _ _), min_le_left _ _⟩
  have hastar_box : ∀ e, astar e ∈ Set.Icc lo hi := fun e =>
    ⟨le_trans (hr_bounds e).1 (hastar_mem e).1, le_trans (hastar_mem e).2 (hr_bounds e).2.2⟩
  have hastar_opt : ∀ a' : E → ℝ, (∀ e, a' e ∈ Set.Icc lo hi) → F a' ≤ F astar := by
    have hF_le : F a₀ ≤ F astar := by
      have h := (h_clamp_finset Finset.univ).2
      simpa [astar] using h
    intro a' ha'
    exact le_trans (ha₀_max (fun e _ => ha' e)) hF_le
  -- Step 3: Level-set Farkas construction of σ on each distinct level c.
  -- Fix one optimal message m₀ θ for each θ with s θ = 0.
  let m₀ : Θ → E := fun θ =>
    (Finset.exists_mem_eq_sup' (S.nonempty_M θ) (fun e => h θ (astar e))).choose
  have hm₀_mem : ∀ θ, m₀ θ ∈ S.M θ := fun θ =>
    (Finset.exists_mem_eq_sup' (S.nonempty_M θ) (fun e => h θ (astar e))).choose_spec.1
  have hm₀_eq : ∀ θ, h θ (astar (m₀ θ)) = (S.M θ).sup' (S.nonempty_M θ) (fun e => h θ (astar e)) :=
    fun θ => (Finset.exists_mem_eq_sup' (S.nonempty_M θ) (fun e => h θ (astar e))).choose_spec.2.symm
  let qstar : Θ → ℝ := fun θ =>
    if 0 < s θ then (S.M θ).sup' (S.nonempty_M θ) astar
    else if s θ < 0 then (S.M θ).inf' (S.nonempty_M θ) astar
    else astar (m₀ θ)
  let Mstar : Θ → Finset E := fun θ =>
    if s θ = 0 then {m₀ θ}
    else (S.M θ).filter (fun e => astar e = qstar θ)
  have hMstar_sub : ∀ θ, Mstar θ ⊆ S.M θ := fun θ => by
    simp only [Mstar]; split_ifs
    · exact Finset.singleton_subset_iff.mpr (hm₀_mem θ)
    · exact Finset.filter_subset _ _
  have hMstar_val : ∀ θ, ∀ e ∈ Mstar θ, astar e = qstar θ := fun θ e he => by
    simp only [Mstar] at he; split_ifs at he with hs0
    · rw [Finset.mem_singleton.mp he]
      simp [qstar, hs0]
    · exact (Finset.mem_filter.mp he).2
  have hMstar_ne : ∀ θ, (Mstar θ).Nonempty := fun θ => by
    simp only [Mstar]; split_ifs with hs0
    · exact ⟨m₀ θ, Finset.mem_singleton_self _⟩
    · rcases lt_or_gt_of_ne hs0 with hsn | hsp
      · obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_inf' (S.nonempty_M θ) astar
        exact ⟨e, Finset.mem_filter.mpr ⟨he, by simp [qstar, not_lt.mpr hsn.le, hsn, heq]⟩⟩
      · obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup' (S.nonempty_M θ) astar
        exact ⟨e, Finset.mem_filter.mpr ⟨he, by simp [qstar, hsp, heq]⟩⟩
  have hqstar_mem : ∀ θ, qstar θ ∈ Set.Icc lo hi := fun θ => by
    obtain ⟨e, he⟩ := hMstar_ne θ
    rw [← hMstar_val θ e he]
    exact hastar_box e
  have hF_astar : F astar = ∑ θ, μ.μ θ * h θ (qstar θ) := by
    refine Finset.sum_congr rfl fun θ _ => ?_
    congr 1
    simp only [qstar]
    split_ifs <;> try rfl
    exact (hm₀_eq θ).symm
  -- Level-set perturbation lemma: for any level c and any direction v : E → ℝ supported on E_c,
  -- for small enough t > 0, perturbing astar by t * v on E_c keeps types outside Θ_c unchanged
  -- and moves types in Θ_c by t * z_θ.
  have h_level_exists : ∀ c : ℝ,
      let Θc : Finset Θ := Finset.univ.filter (fun θ => qstar θ = c)
      let Ec : Finset E := Finset.univ.filter (fun e => astar e = c)
      Θc.Nonempty →
      ∃ σc : Θ → E → ℝ,
        (∀ θ ∈ Θc, ∀ e, 0 ≤ σc θ e) ∧
        (∀ θ ∈ Θc, ∑ e ∈ Mstar θ, σc θ e = 1) ∧
        (∀ θ ∈ Θc, ∀ e, e ∉ Mstar θ → σc θ e = 0) ∧
        (∀ e ∈ Ec, ∀ x ∈ Set.Icc lo hi,
          ∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ x ≤ ∑ θ ∈ Θc, μ.μ θ * σc θ e * h θ c) := by
    intro c Θc Ec hΘc_ne
    obtain ⟨θ_any, hθ_any⟩ := hΘc_ne
    have hc_Icc : c ∈ Set.Icc lo hi := (Finset.mem_filter.mp hθ_any).2 ▸ hqstar_mem θ_any
    have hMstar_Ec : ∀ θ ∈ Θc, Mstar θ ⊆ Ec := fun θ hθ e he => by
      simp only [Ec, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hMstar_val θ e he, (Finset.mem_filter.mp hθ).2]
    -- Minimum gap between c and any astar e ≠ c.
    let gap : ℝ :=
      if hne : (Finset.univ.filter (fun e => astar e ≠ c)).Nonempty then
        (Finset.univ.filter (fun e => astar e ≠ c)).inf' hne (fun e => |astar e - c|)
      else 1
    have hgap_pos : 0 < gap := by
      simp only [gap]; split_ifs with hne
      · obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_inf' hne (fun e => |astar e - c|)
        rw [heq]
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp he).2)
      · exact one_pos
    have hgap_le : ∀ e, astar e ≠ c → gap ≤ |astar e - c| := fun e he => by
      have hmem : e ∈ Finset.univ.filter (fun e' => astar e' ≠ c) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      have hne : (Finset.univ.filter (fun e' => astar e' ≠ c)).Nonempty := ⟨e, hmem⟩
      simp only [gap, dif_pos hne]
      exact Finset.inf'_le (fun e' => |astar e' - c|) hmem
    -- Key perturbation inequality for ANY direction v : E → ℝ.
    -- If for all e ∈ Ec, c + t * v e ∈ [lo, hi] and |t * v e| < gap / 2, then
    -- ∑ θ ∈ Θc, μ θ * (h θ (c + t * z_θ) - h θ c) ≤ 0!
    have h_perturb_le : ∀ (v : E → ℝ) (t : ℝ), 0 < t →
        (∀ e ∈ Ec, c + t * v e ∈ Set.Icc lo hi ∧ |t * v e| < gap / 2) →
        ∑ θ ∈ Θc, μ.μ θ *
          (h θ (c + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) v
                         else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) v
                         else v (m₀ θ))) - h θ c) ≤ 0 := by
      intro v t ht hv
      let a' : E → ℝ := fun e => if e ∈ Ec then c + t * v e else astar e
      have ha'_box : ∀ e, a' e ∈ Set.Icc lo hi := fun e => by
        simp only [a']; split_ifs with he
        · exact (hv e he).1
        · exact hastar_box e
      have hF_le : F a' ≤ F astar := hastar_opt a' ha'_box
      -- Bound F a' from below term-by-term!
      have hterm_ge : ∀ θ : Θ,
          μ.μ θ * (if θ ∈ Θc then
            h θ (c + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) v
                          else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) v
                          else v (m₀ θ)))
          else h θ (qstar θ)) ≤
          μ.μ θ *
            (if 0 < s θ then h θ ((S.M θ).sup' (S.nonempty_M θ) a')
             else if s θ < 0 then h θ ((S.M θ).inf' (S.nonempty_M θ) a')
             else (S.M θ).sup' (S.nonempty_M θ) (fun e => h θ (a' e))) := by
        intro θ
        refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
        by_cases hθc : θ ∈ Θc
        · rw [if_pos hθc]
          have hq_eq : qstar θ = c := (Finset.mem_filter.mp hθc).2
          split_ifs with hsp hsn
          · -- θ ∈ Θc ∩ Θ_+
            have hsup_eq : (S.M θ).sup' (S.nonempty_M θ) a' =
                c + t * (Mstar θ).sup' (hMstar_ne θ) v := by
              apply le_antisymm
              · refine Finset.sup'_le _ _ fun e he => ?_
                by_cases heM : e ∈ Mstar θ
                · have heEc : e ∈ Ec := hMstar_Ec θ hθc heM
                  simp only [a', if_pos heEc]
                  have hv_le : v e ≤ (Mstar θ).sup' (hMstar_ne θ) v := Finset.le_sup' v heM
                  nlinarith
                · have ha_lt : astar e < c := by
                    have hle_q : astar e ≤ qstar θ := by simp only [qstar, if_pos hsp]; exact Finset.le_sup' astar he
                    have hne_q : astar e ≠ qstar θ := fun heq => by
                      apply heM; simp only [Mstar, if_neg hsp.ne']; exact Finset.mem_filter.mpr ⟨he, heq⟩
                    rw [← hq_eq]; exact lt_of_le_of_ne hle_q hne_q
                  have heEc : e ∉ Ec := by simp [Ec, ha_lt.ne]
                  simp only [a', if_neg heEc]
                  have hgap_e : gap ≤ c - astar e := by
                    have := hgap_le e ha_lt.ne
                    rwa [abs_of_neg (sub_neg.mpr ha_lt), neg_sub] at this
                  obtain ⟨e₁, he₁⟩ := hMstar_ne θ
                  have hgap_1 := (hv e₁ (hMstar_Ec θ hθc he₁)).2
                  have hv1 : v e₁ ≤ (Mstar θ).sup' (hMstar_ne θ) v := Finset.le_sup' v he₁
                  have habs1 : -(gap / 2) < t * v e₁ := by linarith [(abs_lt.mp hgap_1).1]
                  nlinarith
              · obtain ⟨e₁, he₁, he₁_eq⟩ := Finset.exists_mem_eq_sup' (hMstar_ne θ) v
                have he₁Ec : e₁ ∈ Ec := hMstar_Ec θ hθc he₁
                have h1 : a' e₁ = c + t * (Mstar θ).sup' (hMstar_ne θ) v := by simp [a', he₁Ec, he₁_eq]
                rw [← h1]
                exact Finset.le_sup' a' (hMstar_sub θ he₁)
            rw [hsup_eq]
          · -- θ ∈ Θc ∩ Θ_-
            have hinf_eq : (S.M θ).inf' (S.nonempty_M θ) a' =
                c + t * (Mstar θ).inf' (hMstar_ne θ) v := by
              apply le_antisymm
              · obtain ⟨e₁, he₁, he₁_eq⟩ := Finset.exists_mem_eq_inf' (hMstar_ne θ) v
                have he₁Ec : e₁ ∈ Ec := hMstar_Ec θ hθc he₁
                have h1 : a' e₁ = c + t * (Mstar θ).inf' (hMstar_ne θ) v := by simp [a', he₁Ec, he₁_eq]
                rw [← h1]
                exact Finset.inf'_le a' (hMstar_sub θ he₁)
              · refine Finset.le_inf' _ _ fun e he => ?_
                by_cases heM : e ∈ Mstar θ
                · have heEc : e ∈ Ec := hMstar_Ec θ hθc heM
                  simp only [a', if_pos heEc]
                  have hv_ge : (Mstar θ).inf' (hMstar_ne θ) v ≤ v e := Finset.inf'_le v heM
                  nlinarith
                · have ha_gt : c < astar e := by
                    have hge_q : qstar θ ≤ astar e := by
                      simp only [qstar, if_neg hsp, if_pos hsn]; exact Finset.inf'_le astar he
                    have hne_q : astar e ≠ qstar θ := fun heq => by
                      apply heM; simp only [Mstar, if_neg hsn.ne]; exact Finset.mem_filter.mpr ⟨he, heq⟩
                    rw [← hq_eq]; exact lt_of_le_of_ne hge_q hne_q.symm
                  have heEc : e ∉ Ec := by simp [Ec, ha_gt.ne']
                  simp only [a', if_neg heEc]
                  have hgap_e : gap ≤ astar e - c := by
                    have := hgap_le e ha_gt.ne'
                    rwa [abs_of_pos (sub_pos.mpr ha_gt)] at this
                  obtain ⟨e₁, he₁⟩ := hMstar_ne θ
                  have hgap_1 := (hv e₁ (hMstar_Ec θ hθc he₁)).2
                  have hv1 : (Mstar θ).inf' (hMstar_ne θ) v ≤ v e₁ := Finset.inf'_le v he₁
                  have habs1 : t * v e₁ < gap / 2 := (abs_lt.mp hgap_1).2
                  nlinarith
            rw [hinf_eq]
          · -- θ ∈ Θc ∩ Θ_0: evaluate sup' at m₀ θ ∈ M θ
            have hs0 : s θ = 0 := le_antisymm (not_lt.mp hsp) (not_lt.mp hsn)
            have hm₀_Ec : m₀ θ ∈ Ec := by
              simp only [Ec, Finset.mem_filter, Finset.mem_univ, true_and]
              have : qstar θ = astar (m₀ θ) := by simp [qstar, hs0]
              linarith
            have h1 : a' (m₀ θ) = c + t * v (m₀ θ) := by simp [a', hm₀_Ec]
            rw [← h1]
            exact Finset.le_sup' (fun e => h θ (a' e)) (hm₀_mem θ)
        · -- θ ∉ Θc: qstar θ ≠ c, unchanged!
          rw [if_neg hθc]
          have hq_ne : qstar θ ≠ c := by
            intro heq; exact hθc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          split_ifs with hsp hsn
          · -- θ ∉ Θc, s θ > 0
            have hsup_eq : (S.M θ).sup' (S.nonempty_M θ) a' = qstar θ := by
              apply le_antisymm
              · refine Finset.sup'_le _ _ fun e he => ?_
                by_cases heEc : e ∈ Ec
                · have ha_c : astar e = c := (Finset.mem_filter.mp heEc).2
                  have hc_lt : c < qstar θ := by
                    have hle_q : astar e ≤ qstar θ := by simp only [qstar, if_pos hsp]; exact Finset.le_sup' astar he
                    exact lt_of_le_of_ne (ha_c ▸ hle_q) hq_ne.symm
                  obtain ⟨e_q, he_q⟩ := hMstar_ne θ
                  have ha_eq : astar e_q = qstar θ := hMstar_val θ e_q he_q
                  have hgap_q : gap ≤ qstar θ - c := by
                    have := hgap_le e_q (ha_eq.symm ▸ hq_ne)
                    rwa [ha_eq, abs_of_pos (sub_pos.mpr hc_lt)] at this
                  simp only [a', if_pos heEc]
                  linarith [(abs_lt.mp (hv e heEc).2).2]
                · simp only [a', if_neg heEc, qstar, if_pos hsp]
                  exact Finset.le_sup' astar he
              · obtain ⟨e_q, he_q⟩ := hMstar_ne θ
                have ha_eq : astar e_q = qstar θ := hMstar_val θ e_q he_q
                have heq_notEc : e_q ∉ Ec := by simp [Ec, ha_eq, hq_ne]
                have h1 : a' e_q = qstar θ := by simp [a', heq_notEc, ha_eq]
                rw [← h1]
                exact Finset.le_sup' a' (hMstar_sub θ he_q)
            rw [hsup_eq]
          · -- θ ∉ Θc, s θ < 0
            have hinf_eq : (S.M θ).inf' (S.nonempty_M θ) a' = qstar θ := by
              apply le_antisymm
              · obtain ⟨e_q, he_q⟩ := hMstar_ne θ
                have ha_eq : astar e_q = qstar θ := hMstar_val θ e_q he_q
                have heq_notEc : e_q ∉ Ec := by simp [Ec, ha_eq, hq_ne]
                have h1 : a' e_q = qstar θ := by simp [a', heq_notEc, ha_eq]
                rw [← h1]
                exact Finset.inf'_le a' (hMstar_sub θ he_q)
              · refine Finset.le_inf' _ _ fun e he => ?_
                by_cases heEc : e ∈ Ec
                · have ha_c : astar e = c := (Finset.mem_filter.mp heEc).2
                  have hq_lt : qstar θ < c := by
                    have hge_q : qstar θ ≤ astar e := by
                      simp only [qstar, if_neg hsp, if_pos hsn]; exact Finset.inf'_le astar he
                    exact lt_of_le_of_ne (ha_c ▸ hge_q) hq_ne
                  obtain ⟨e_q, he_q⟩ := hMstar_ne θ
                  have ha_eq : astar e_q = qstar θ := hMstar_val θ e_q he_q
                  have hgap_q : gap ≤ c - qstar θ := by
                    have := hgap_le e_q (ha_eq.symm ▸ hq_ne)
                    rwa [ha_eq, abs_of_neg (sub_neg.mpr hq_lt), neg_sub] at this
                  simp only [a', if_pos heEc]
                  linarith [(abs_lt.mp (hv e heEc).2).1]
                · simp only [a', if_neg heEc, qstar, if_neg hsp, if_pos hsn]
                  exact Finset.inf'_le astar he
            rw [hinf_eq]
          · -- θ ∉ Θc, s θ = 0
            have hs0 : s θ = 0 := le_antisymm (not_lt.mp hsp) (not_lt.mp hsn)
            have hm₀_notEc : m₀ θ ∉ Ec := by
              simp only [Ec, Finset.mem_filter, Finset.mem_univ, true_and]
              have : qstar θ = astar (m₀ θ) := by simp [qstar, hs0]
              rwa [← this]
            have h1 : a' (m₀ θ) = qstar θ := by simp [a', hm₀_notEc, qstar, hs0]
            rw [← h1]
            exact Finset.le_sup' (fun e => h θ (a' e)) (hm₀_mem θ)
      have hsum_le : ∑ θ, μ.μ θ * (if θ ∈ Θc then
          h θ (c + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) v
                        else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) v
                        else v (m₀ θ)))
        else h θ (qstar θ)) ≤ ∑ θ, μ.μ θ * h θ (qstar θ) := by
        rw [← hF_astar]
        exact le_trans (Finset.sum_le_sum fun θ _ => hterm_ge θ) hF_le
      have hsub_le : ∑ θ, (μ.μ θ * (if θ ∈ Θc then
          h θ (c + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) v
                        else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) v
                        else v (m₀ θ)))
        else h θ (qstar θ)) - μ.μ θ * h θ (qstar θ)) ≤ 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      have hfilter : ∑ θ ∈ Θc, μ.μ θ *
          (h θ (c + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) v
                         else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) v
                         else v (m₀ θ))) - h θ c) =
          ∑ θ, (μ.μ θ * (if θ ∈ Θc then
            h θ (c + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) v
                          else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) v
                          else v (m₀ θ)))
          else h θ (qstar θ)) - μ.μ θ * h θ (qstar θ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun θ => θ ∈ Θc)]
        have hzero : ∑ θ ∈ Finset.univ.filter (fun θ => θ ∉ Θc),
            (μ.μ θ * (if θ ∈ Θc then
              h θ (c + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) v
                            else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) v
                            else v (m₀ θ)))
            else h θ (qstar θ)) - μ.μ θ * h θ (qstar θ)) = 0 := by
          refine Finset.sum_eq_zero fun θ hθ => ?_
          have hn := (Finset.mem_filter.mp hθ).2
          simp [hn]
        rw [hzero, add_zero]
        have hf_eq : Finset.univ.filter (fun θ => θ ∈ Θc) = Θc := by ext θ; simp
        rw [hf_eq]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        have hqc : qstar θ = c := (Finset.mem_filter.mp hθ).2
        simp [hθ, hqc, mul_sub]
      linarith
    -- Now split into 3 exhaustive cases: Case 3a (interior), Case 3b (c = lo), Case 3c (c = hi).
    have hMstar_s0 : ∀ θ, s θ = 0 → Mstar θ = {m₀ θ} := fun θ hs0 => by simp [Mstar, hs0]
    rcases eq_or_lt_of_le hc_Icc.1 with hc_lo | hlo_c
    · have hc_eq : c = lo := hc_lo.symm
      have h_perturb_lo : ∀ (v : E → ℝ) (t : ℝ), 0 < t →
          (∀ e ∈ Ec, lo + t * v e ∈ Set.Icc lo hi ∧ |t * v e| < gap / 2) →
          ∑ θ ∈ Θc, μ.μ θ *
            (h θ (lo + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) v
                            else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) v
                            else v (m₀ θ))) - h θ lo) ≤ 0 := by
        simpa [hc_eq] using h_perturb_le
      simpa [hc_eq] using regime1_level_lo hlo_hi h_conc hMstar_ne hMstar_s0 hgap_pos
        ⟨θ_any, hθ_any⟩ hMstar_Ec h_perturb_lo
    · rcases eq_or_lt_of_le hc_Icc.2 with hc_hi_eq | hc_hi
      · have h_perturb_hi : ∀ (v : E → ℝ) (t : ℝ), 0 < t →
            (∀ e ∈ Ec, hi + t * v e ∈ Set.Icc lo hi ∧ |t * v e| < gap / 2) →
            ∑ θ ∈ Θc, μ.μ θ *
              (h θ (hi + t * (if 0 < s θ then (Mstar θ).sup' (hMstar_ne θ) v
                              else if s θ < 0 then (Mstar θ).inf' (hMstar_ne θ) v
                              else v (m₀ θ))) - h θ hi) ≤ 0 := by
          simpa [hc_hi_eq] using h_perturb_le
        simpa [hc_hi_eq] using regime1_level_hi hlo_hi h_conc hMstar_ne hMstar_s0 hgap_pos
          ⟨θ_any, hθ_any⟩ hMstar_Ec h_perturb_hi
      · exact regime1_level_interior hlo_c hc_hi h_conc hMstar_ne hMstar_s0 hgap_pos
          ⟨θ_any, hθ_any⟩ hMstar_Ec h_perturb_le
  -- Step 4: Assemble σ and β across all levels c.
  let σ_lvl : ℝ → Θ → E → ℝ := fun c =>
    if hne : (Finset.univ.filter (fun θ => qstar θ = c)).Nonempty then
      (h_level_exists c hne).choose
    else fun _ _ => 0
  let σ : Θ → E → ℝ := fun θ e => σ_lvl (qstar θ) θ e
  have hσ_strat : IsSenderStrategy S σ := by
    refine ⟨fun θ e => ?_, fun θ => ?_, fun θ e he => ?_⟩
    · have hne : (Finset.univ.filter (fun θ' => qstar θ' = qstar θ)).Nonempty :=
        ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      simp only [σ, σ_lvl, dif_pos hne]
      exact (h_level_exists (qstar θ) hne).choose_spec.1 θ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) e
    · have hne : (Finset.univ.filter (fun θ' => qstar θ' = qstar θ)).Nonempty :=
        ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hspec := (h_level_exists (qstar θ) hne).choose_spec
      have hθmem : θ ∈ Finset.univ.filter (fun θ' => qstar θ' = qstar θ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hsub : ∑ e ∈ Mstar θ, σ θ e = ∑ e, σ θ e := by
        refine Finset.sum_subset (Finset.subset_univ _) fun e _ henot => ?_
        simp only [σ, σ_lvl, dif_pos hne]
        exact hspec.2.2.1 θ hθmem e henot
      rw [← hsub]
      simp only [σ, σ_lvl, dif_pos hne]
      exact hspec.2.1 θ hθmem
    · have hne : (Finset.univ.filter (fun θ' => qstar θ' = qstar θ)).Nonempty :=
        ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hspec := (h_level_exists (qstar θ) hne).choose_spec
      have hθmem : θ ∈ Finset.univ.filter (fun θ' => qstar θ' = qstar θ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      simp only [σ, σ_lvl, dif_pos hne]
      exact hspec.2.2.1 θ hθmem e (fun hM => he (hMstar_sub θ hM))
  have hσ_Mstar : ∀ θ e, 0 < σ θ e → e ∈ Mstar θ := by
    intro θ e hpos
    by_contra hnot
    have hne : (Finset.univ.filter (fun θ' => qstar θ' = qstar θ)).Nonempty :=
      ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hspec := (h_level_exists (qstar θ) hne).choose_spec
    have hθmem : θ ∈ Finset.univ.filter (fun θ' => qstar θ' = qstar θ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have h0 : σ θ e = 0 := by
      simp only [σ, σ_lvl, dif_pos hne]
      exact hspec.2.2.1 θ hθmem e hnot
    linarith
  have hσ_IC : ∀ θ e, 0 < σ θ e → ∀ e' ∈ S.M θ, s θ * astar e' ≤ s θ * astar e := by
    intro θ e hpos e' he'
    have heM : e ∈ Mstar θ := hσ_Mstar θ e hpos
    have hae : astar e = qstar θ := hMstar_val θ e heM
    rw [hae]
    rcases lt_trichotomy (s θ) 0 with hsn | hs0 | hsp
    · have hq : qstar θ = (S.M θ).inf' (S.nonempty_M θ) astar := by
        simp [qstar, not_lt.mpr hsn.le, hsn]
      rw [hq]
      exact mul_le_mul_of_nonpos_left (Finset.inf'_le astar he') hsn.le
    · simp [hs0]
    · have hq : qstar θ = (S.M θ).sup' (S.nonempty_M θ) astar := by simp [qstar, hsp]
      rw [hq]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' astar he') hsp.le
  -- Define belief system β: Bayes' rule on-path, credible belief off-path.
  let β : E → Θ → ℝ := fun e =>
    if hp : 0 < ∑ θ, μ.μ θ * σ θ e then
      fun θ => (μ.μ θ * σ θ e) / (∑ θ', μ.μ θ' * σ θ' e)
    else (h_credible e (astar e) (hastar_mem e)).choose
  refine ⟨astar, σ, β, hastar_box, hσ_strat, hσ_IC, ?_, ?_, ?_, ?_, hastar_opt⟩
  · -- Admissible belief
    refine ⟨fun e θ => ?_, fun e => ?_, fun e θ hnot => ?_⟩
    · simp only [β]; split_ifs with hp
      · exact div_nonneg (mul_nonneg (μ.nonneg θ) (hσ_strat.1 θ e)) hp.le
      · exact (h_credible e (astar e) (hastar_mem e)).choose_spec.1 θ
    · simp only [β]; split_ifs with hp
      · rw [← Finset.sum_div, div_self hp.ne']
      · exact (h_credible e (astar e) (hastar_mem e)).choose_spec.2.1
    · simp only [β]; split_ifs with hp
      · dsimp only
        rw [hσ_strat.2.2 θ e hnot, mul_zero, zero_div]
      · exact (h_credible e (astar e) (hastar_mem e)).choose_spec.2.2.1 θ hnot
  · -- Bayes' rule on-path
    intro e hp θ; simp [β, hp]
  · -- Receiver sequential rationality on every message e
    intro e x hx
    simp only [β]; split_ifs with hp
    · -- On-path message e: every θ with σ θ e > 0 has qstar θ = astar e!
      set p := ∑ θ', μ.μ θ' * σ θ' e
      have hrewrite : ∀ f : Θ → ℝ,
          ∑ θ, ((μ.μ θ * σ θ e) / p) * f θ =
          (∑ θ ∈ Finset.univ.filter (fun θ => qstar θ = astar e), μ.μ θ * σ θ e * f θ) / p := fun f => by
        rw [Finset.sum_div]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun θ => qstar θ = astar e)]
        have h0 : ∑ θ ∈ Finset.univ.filter (fun θ => ¬ qstar θ = astar e),
            ((μ.μ θ * σ θ e) / p) * f θ = 0 := by
          refine Finset.sum_eq_zero fun θ hθ => ?_
          have hne := (Finset.mem_filter.mp hθ).2
          have hσ0 : σ θ e = 0 := by
            by_contra hnz
            have hpos : 0 < σ θ e := lt_of_le_of_ne (hσ_strat.1 θ e) (Ne.symm hnz)
            exact hne (hMstar_val θ e (hσ_Mstar θ e hpos)).symm
          simp [hσ0]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun θ _ => by ring
      change ∑ θ, (μ.μ θ * σ θ e / p) * h θ x ≤ ∑ θ, (μ.μ θ * σ θ e / p) * h θ (astar e)
      rw [hrewrite (fun θ => h θ x), hrewrite (fun θ => h θ (astar e))]
      refine div_le_div_of_nonneg_right ?_ hp.le
      -- Show Θ_{astar e} is nonempty since p > 0!
      have hne : (Finset.univ.filter (fun θ => qstar θ = astar e)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hp0 : p = 0 := by
          refine Finset.sum_eq_zero fun θ _ => ?_
          have hσ0 : σ θ e = 0 := by
            by_contra hnz
            have hpos : 0 < σ θ e := lt_of_le_of_ne (hσ_strat.1 θ e) (Ne.symm hnz)
            have hmem : θ ∈ Finset.univ.filter (fun θ' => qstar θ' = astar e) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hMstar_val θ e (hσ_Mstar θ e hpos)).symm⟩
            rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
          simp [hσ0]
        linarith
      have hspec := (h_level_exists (astar e) hne).choose_spec
      have heEc : e ∈ Finset.univ.filter (fun e' => astar e' = astar e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hineq := hspec.2.2.2 e heEc x hx
      have hσ_eq : ∀ θ ∈ Finset.univ.filter (fun θ' => qstar θ' = astar e),
          σ θ e = (h_level_exists (astar e) hne).choose θ e := fun θ hθ => by
        have hq : qstar θ = astar e := (Finset.mem_filter.mp hθ).2
        simp only [σ, hq, σ_lvl, dif_pos hne]
      calc ∑ θ ∈ Finset.univ.filter (fun θ => qstar θ = astar e), μ.μ θ * σ θ e * h θ x
          = ∑ θ ∈ Finset.univ.filter (fun θ => qstar θ = astar e),
              μ.μ θ * (h_level_exists (astar e) hne).choose θ e * h θ x :=
            Finset.sum_congr rfl fun θ hθ => by rw [hσ_eq θ hθ]
        _ ≤ ∑ θ ∈ Finset.univ.filter (fun θ => qstar θ = astar e),
              μ.μ θ * (h_level_exists (astar e) hne).choose θ e * h θ (astar e) := hineq
        _ = ∑ θ ∈ Finset.univ.filter (fun θ => qstar θ = astar e), μ.μ θ * σ θ e * h θ (astar e) :=
            Finset.sum_congr rfl fun θ hθ => by rw [hσ_eq θ hθ]
    · -- Off-path message e: credible belief from Lemma 1.1
      exact (h_credible e (astar e) (hastar_mem e)).choose_spec.2.2.2 x hx
  · -- Payoff equality = F astar
    rw [hF_astar]
    refine Finset.sum_congr rfl fun θ _ => ?_
    congr 1
    have hsum : ∑ e, σ θ e * h θ (astar e) = ∑ e, σ θ e * h θ (qstar θ) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hpos : 0 < σ θ e
      · rw [hMstar_val θ e (hσ_Mstar θ e hpos)]
      · have h0 : σ θ e = 0 := le_antisymm (not_lt.mp hpos) (hσ_strat.1 θ e)
        simp [h0]
    rw [hsum, ← Finset.sum_mul, hσ_strat.2.1 θ, one_mul]

/-- **Theorem 1 (Regime I — Unconditional Zero Value of Commitment Beyond Normality).**
For EVERY finite evidence structure `(Θ, E, M)` (normal or non-normal), EVERY full-support
prior `μ`, and EVERY preference profile `(uS, uR)` in Regime I (`U_{1D-aff-conc}`), there
exists an exact PBE attaining `V_commit`, so `V_commit = V_PBE`. -/
theorem theorem1_regime1_universal {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A]
    (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ)
    (uS uR : Θ → A → ℝ) (hR1 : InRegime1 uS uR) :
    V_commit S μ uS uR = V_PBE S μ uS uR := by
  obtain ⟨a, σ, β, ha_box, hσ_strat, hσ_IC, hβ_adm, hβ_bayes, hβ_opt, hpay_eq, ha_opt⟩ :=
    regime1_1D_core S μ hR1.h_le hR1.s hR1.h hR1.h_cont hR1.h_conc
  let g : E → ProbMeas A := fun e => hR1.γ (a e)
  have hφ_int : ∀ ν : ProbMeas A, Integrable hR1.φ ν.1 := fun ν =>
    integrable_of_bounded_measurable ν hR1.hφ_meas (B := max |hR1.lo| |hR1.hi|) fun x => by
      have h1 := (hR1.hφ_mem x).1; have h2 := (hR1.hφ_mem x).2
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le hR1.lo]),
             le_trans h2 (le_trans (le_abs_self hR1.hi) (le_max_right _ _))⟩
  have huS_exp : ∀ (ν : ProbMeas A) (θ : Θ), expU ν (uS θ) = hR1.s θ * expU ν hR1.φ + hR1.c θ := by
    intro ν θ
    have heq : uS θ = fun x => hR1.s θ * hR1.φ x + hR1.c θ := funext (hR1.h_uS θ)
    rw [heq, expU_add ν ((hφ_int ν).const_mul _) (integrable_const _), expU_const_mul, expU_const]
  have huR_le_h : ∀ (ν : ProbMeas A) (θ : Θ), expU ν (uR θ) ≤ hR1.h θ (expU ν hR1.φ) := by
    intro ν θ
    obtain ⟨B, hB⟩ := hR1.h_uR_bdd θ
    have huR_int : Integrable (uR θ) ν.1 :=
      integrable_of_bounded_measurable ν (hR1.h_uR_meas θ) hB
    -- Also show h θ ∘ φ is integrable using boundedness on [lo, hi]
    have hhφ_int : Integrable (fun x => hR1.h θ (hR1.φ x)) ν.1 := by
      obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨hR1.lo, le_rfl, hR1.h_le⟩ (hR1.h_cont θ)
      obtain ⟨xmin, _, hxmin⟩ := isCompact_Icc.exists_isMinOn ⟨hR1.lo, le_rfl, hR1.h_le⟩ (hR1.h_cont θ)
      let clamp : ℝ → ℝ := fun z => min hR1.hi (max hR1.lo z)
      have hcc : Continuous (fun z => hR1.h θ (clamp z)) :=
        (hR1.h_cont θ).comp_continuous (continuous_const.min (continuous_const.max continuous_id))
          (fun z => ⟨le_min hR1.h_le (le_max_left _ _), min_le_left _ _⟩)
      have heq : (fun x => hR1.h θ (hR1.φ x)) = fun x => hR1.h θ (clamp (hR1.φ x)) := by
        funext x; simp [clamp, max_eq_right (hR1.hφ_mem x).1, min_eq_right (hR1.hφ_mem x).2]
      rw [heq]
      refine integrable_of_bounded_measurable ν (hcc.measurable.comp hR1.hφ_meas)
        (B := max |hR1.h θ xmin| |hR1.h θ xmax|) fun x => ?_
      have hm : clamp (hR1.φ x) ∈ Set.Icc hR1.lo hR1.hi :=
        ⟨le_min hR1.h_le (le_max_left _ _), min_le_left _ _⟩
      have h1 : hR1.h θ xmin ≤ hR1.h θ (clamp (hR1.φ x)) := hxmin hm
      have h2 : hR1.h θ (clamp (hR1.φ x)) ≤ hR1.h θ xmax := hxmax hm
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (hR1.h θ xmin)]),
             le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
    exact le_trans (expU_mono ν huR_int hhφ_int (hR1.h_ub θ))
      (jensen_concave_Icc ν hR1.hφ_meas hR1.hφ_mem (hR1.h_cont θ) (hR1.h_conc θ))
  -- Verify (σ, g, β) is an exact PBE.
  have hpbe : IsPBE S μ uS uR σ g β := by
    refine ⟨⟨hσ_strat, fun θ e hpos e' he' => ?_⟩, hβ_adm, hβ_bayes, fun e ν => ?_⟩
    · rw [huS_exp, huS_exp, hR1.hγ_φ (a e') (ha_box e'), hR1.hγ_φ (a e) (ha_box e)]
      linarith [hσ_IC θ e hpos e' he']
    · have hν_mem : expU ν hR1.φ ∈ Set.Icc hR1.lo hR1.hi :=
        ⟨const_le_expU ν (hφ_int ν) (fun x => (hR1.hφ_mem x).1),
         expU_le_const ν (hφ_int ν) (fun x => (hR1.hφ_mem x).2)⟩
      calc ∑ θ, β e θ * expU ν (uR θ)
          ≤ ∑ θ, β e θ * hR1.h θ (expU ν hR1.φ) :=
            Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (huR_le_h ν θ) (hβ_adm.1 e θ)
        _ ≤ ∑ θ, β e θ * hR1.h θ (a e) := hβ_opt e (expU ν hR1.φ) hν_mem
        _ = ∑ θ, β e θ * expU (g e) (uR θ) :=
            Finset.sum_congr rfl fun θ _ => by rw [hR1.hγ_uR (a e) (ha_box e) θ]
  -- Verify (σ, g, β) attains the global commitment optimum!
  refine V_commit_eq_V_PBE_of_attained hpbe fun g' σ' hc' => ?_
  let a' : E → ℝ := fun e => expU (g' e) hR1.φ
  have ha'_box : ∀ e, a' e ∈ Set.Icc hR1.lo hR1.hi := fun e =>
    ⟨const_le_expU (g' e) (hφ_int (g' e)) (fun x => (hR1.hφ_mem x).1),
     expU_le_const (g' e) (hφ_int (g' e)) (fun x => (hR1.hφ_mem x).2)⟩
  dsimp only at hpay_eq ha_opt
  have hpay_g : receiverPayoff μ uR g σ =
      ∑ θ, μ.μ θ *
        (if 0 < hR1.s θ then hR1.h θ ((S.M θ).sup' (S.nonempty_M θ) a)
         else if hR1.s θ < 0 then hR1.h θ ((S.M θ).inf' (S.nonempty_M θ) a)
         else (S.M θ).sup' (S.nonempty_M θ) (fun e => hR1.h θ (a e))) := by
    rw [← hpay_eq]
    unfold receiverPayoff
    refine Finset.sum_congr rfl fun θ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hR1.hγ_uR (a e) (ha_box e) θ]
  rw [hpay_g]
  refine le_trans ?_ (ha_opt a' ha'_box)
  unfold receiverPayoff
  refine Finset.sum_le_sum fun θ _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
  have hbound : ∀ e, 0 < σ' θ e →
      expU (g' e) (uR θ) ≤
        (if 0 < hR1.s θ then hR1.h θ ((S.M θ).sup' (S.nonempty_M θ) a')
         else if hR1.s θ < 0 then hR1.h θ ((S.M θ).inf' (S.nonempty_M θ) a')
         else (S.M θ).sup' (S.nonempty_M θ) (fun e' => hR1.h θ (a' e'))) := by
    intro e hpos
    have heM : e ∈ S.M θ := by
      by_contra hnot
      have := hc'.1.2.2 θ e hnot
      linarith
    have hle_h := huR_le_h (g' e) θ
    split_ifs with hsp hsn
    · have ha'_eq : a' e = (S.M θ).sup' (S.nonempty_M θ) a' := by
        apply le_antisymm (Finset.le_sup' a' heM)
        refine Finset.sup'_le _ _ fun e' he' => ?_
        have hic := hc'.2 θ e hpos e' he'
        rw [huS_exp, huS_exp] at hic
        nlinarith
      rwa [← ha'_eq]
    · have ha'_eq : a' e = (S.M θ).inf' (S.nonempty_M θ) a' := by
        apply le_antisymm _ (Finset.inf'_le a' heM)
        refine Finset.le_inf' _ _ fun e' he' => ?_
        have hic := hc'.2 θ e hpos e' he'
        rw [huS_exp, huS_exp] at hic
        nlinarith
      rwa [← ha'_eq]
    · exact le_trans hle_h (Finset.le_sup' (fun e' => hR1.h θ (a' e')) heM)
  calc ∑ e, σ' θ e * expU (g' e) (uR θ)
      ≤ ∑ e, σ' θ e *
          (if 0 < hR1.s θ then hR1.h θ ((S.M θ).sup' (S.nonempty_M θ) a')
           else if hR1.s θ < 0 then hR1.h θ ((S.M θ).inf' (S.nonempty_M θ) a')
           else (S.M θ).sup' (S.nonempty_M θ) (fun e' => hR1.h θ (a' e'))) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hpos : 0 < σ' θ e
        · exact mul_le_mul_of_nonneg_left (hbound e hpos) hpos.le
        · have h0 : σ' θ e = 0 := le_antisymm (not_lt.mp hpos) (hc'.1.1 θ e)
          simp [h0]
    _ = _ := by rw [← Finset.sum_mul, hc'.1.2.1 θ, one_mul]

/-- **Corollary 1.1(1) (Universal Equivalence for All Binary-Action Games):**
For `A = Bool`, EVERY finite evidence structure `(Θ, E, M)` (normal or non-normal), EVERY
full-support prior `μ`, and COMPLETELY ARBITRARY state-dependent utilities `uS, uR`,
`V_commit = V_PBE`. -/
theorem theorem1_binary_arbitrary {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E]
    (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ)
    (uS uR : Θ → Bool → ℝ) :
    V_commit S μ uS uR = V_PBE S μ uS uR := by
  refine theorem1_regime1_universal S μ uS uR ?_
  let φ : Bool → ℝ := fun b => if b then 1 else 0
  let s : Θ → ℝ := fun θ => uS θ true - uS θ false
  let c : Θ → ℝ := fun θ => uS θ false
  let h : Θ → ℝ → ℝ := fun θ x => (1 - x) * uR θ false + x * uR θ true
  let γ : ℝ → ProbMeas Bool := fun x =>
    let p := min 1 (max 0 x)
    mixProb p (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)
      (diracProb true) (diracProb false)
  refine ⟨0, 1, zero_le_one, φ, Measurable.of_discrete, fun b => ?_, s, c, fun θ b => ?_,
    fun _ => Measurable.of_discrete, fun θ => ⟨max |uR θ false| |uR θ true|, fun b => ?_⟩,
    h, fun θ => ?_, fun θ => ?_, γ, fun x hx => ?_, fun x hx θ => ?_, fun θ b => ?_⟩
  · cases b <;> simp [φ]
  · cases b <;> simp [φ, s, c]
  · cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn
  · refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul, h]
    have h1 : a * ((1 - x) * uR θ false + x * uR θ true) +
        b * ((1 - y) * uR θ false + y * uR θ true) =
        (1 - (a * x + b * y)) * uR θ false + (a * x + b * y) * uR θ true := by
      have : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by linarith
      rw [this]; ring
    linarith
  · have hp : min 1 (max 0 x) = x := by rw [max_eq_right hx.1, min_eq_right hx.2]
    have h1 := expU_mixProb (min 1 (max 0 x)) (le_min zero_le_one (le_max_left _ _))
      (min_le_left _ _) (diracProb true) (diracProb false)
      (f := φ) (integrable_of_bounded_measurable _ Measurable.of_discrete (B := 1) fun b => by cases b <;> simp [φ])
      (integrable_of_bounded_measurable _ Measurable.of_discrete (B := 1) fun b => by cases b <;> simp [φ])
    simpa [γ, hp, expU_dirac, φ] using h1
  · have hp : min 1 (max 0 x) = x := by rw [max_eq_right hx.1, min_eq_right hx.2]
    have h1 := expU_mixProb (min 1 (max 0 x)) (le_min zero_le_one (le_max_left _ _))
      (min_le_left _ _) (diracProb true) (diracProb false)
      (f := uR θ)
      (integrable_of_bounded_measurable _ Measurable.of_discrete (B := max |uR θ false| |uR θ true|)
        fun b => by cases b; exact le_max_left _ _; exact le_max_right _ _)
      (integrable_of_bounded_measurable _ Measurable.of_discrete (B := max |uR θ false| |uR θ true|)
        fun b => by cases b; exact le_max_left _ _; exact le_max_right _ _)
    change expU (mixProb (min 1 (max 0 x)) (le_min zero_le_one (le_max_left _ _))
      (min_le_left _ _) (diracProb true) (diracProb false)) (uR θ) = h θ x
    rw [h1, hp, expU_dirac, expU_dirac]
    simp only [h]
    ring
  · cases b <;> simp [φ, h]

/-- **Corollary 1.1(2) (Bidirectional 1D Concave-Receiver Games on Compact Interval `[lo, hi]`):**
For `A = Set.Icc lo hi` (`lo ≤ hi`), EVERY finite evidence structure `(Θ, E, M)`, EVERY
full-support prior `μ`, arbitrary bidirectional linear `uS θ a = s θ * a.1 + c θ`, and
continuous concave `uR θ`, `V_commit = V_PBE`. -/
theorem theorem1_1D_interval_concave {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E]
    (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ)
    {lo hi : ℝ} (hle : lo ≤ hi) (s c : Θ → ℝ)
    (h : Θ → ℝ → ℝ)
    (h_cont : ∀ θ, ContinuousOn (h θ) (Set.Icc lo hi))
    (h_conc : ∀ θ, ConcaveOn ℝ (Set.Icc lo hi) (h θ)) :
    V_commit S μ (fun θ (a : Set.Icc lo hi) => s θ * a.1 + c θ)
      (fun θ (a : Set.Icc lo hi) => h θ a.1) =
    V_PBE S μ (fun θ (a : Set.Icc lo hi) => s θ * a.1 + c θ)
      (fun θ (a : Set.Icc lo hi) => h θ a.1) := by
  refine theorem1_regime1_universal S μ _ _ ?_
  let clamp : ℝ → Set.Icc lo hi := fun x =>
    ⟨min hi (max lo x), le_min hle (le_max_left _ _), min_le_left _ _⟩
  refine ⟨lo, hi, hle, Subtype.val, measurable_subtype_coe, fun a => a.2, s, c,
    fun _ _ => rfl, fun θ => ?_, fun θ => ?_, h, h_cont, h_conc,
    fun x => diracProb (clamp x), fun x hx => ?_, fun x hx θ => ?_, fun _ _ => le_rfl⟩
  · exact ((h_cont θ).comp_continuous continuous_subtype_val (fun a => a.2)).measurable
  · obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨lo, le_rfl, hle⟩ (h_cont θ)
    obtain ⟨xmin, _, hxmin⟩ := isCompact_Icc.exists_isMinOn ⟨lo, le_rfl, hle⟩ (h_cont θ)
    refine ⟨max |h θ xmin| |h θ xmax|, fun a => ?_⟩
    have hmin_le : h θ xmin ≤ h θ a.1 := hxmin a.2
    have hmax_ge : h θ a.1 ≤ h θ xmax := hxmax a.2
    rw [abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (h θ xmin)]),
           le_trans hmax_ge (le_trans (le_abs_self _) (le_max_right _ _))⟩
  · rw [expU_dirac]
    simp [clamp, max_eq_right hx.1, min_eq_right hx.2]
  · rw [expU_dirac]
    simp [clamp, max_eq_right hx.1, min_eq_right hx.2]

/-! ## Section 4: Theorem 2 (Regime II — Exact Characterization `(C_SI)` Across All 5 Classes) -/

/-- Helper: `∑ x ∈ S, f x + ∑ x ∈ univ \ S, f x = ∑ x, f x`. -/
lemma sum_add_sum_sdiff_univ {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (f : α → ℝ) :
    ∑ x ∈ S, f x + ∑ x ∈ Finset.univ \ S, f x = ∑ x, f x := by
  rw [add_comm]
  exact Finset.sum_sdiff (Finset.subset_univ S)

/-- Helper: finset sum of integrable functions is integrable. -/
lemma integrable_finset_sum' {ι A : Type*} [MeasurableSpace A] (ν : ProbMeas A)
    (I : Finset ι) (f : ι → A → ℝ) (hf : ∀ i ∈ I, Integrable (f i) ν.1) :
    Integrable (fun a => ∑ i ∈ I, f i a) ν.1 := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using integrable_const (0 : ℝ)
  | @insert x s hx ih =>
    have h1 : (fun a => ∑ i ∈ insert x s, f i a) = fun a => f x a + ∑ i ∈ s, f i a := by
      funext a; exact Finset.sum_insert hx
    rw [h1]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: `∑ i ∈ I, w i * expU ν (f i) = expU ν (fun a => ∑ i ∈ I, w i * f i a)`. -/
lemma expU_finset_sum_mul {ι A : Type*} [MeasurableSpace A] (ν : ProbMeas A)
    (I : Finset ι) (w : ι → ℝ) (f : ι → A → ℝ) (hf : ∀ i ∈ I, Integrable (f i) ν.1) :
    ∑ i ∈ I, w i * expU ν (f i) = expU ν (fun a => ∑ i ∈ I, w i * f i a) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [expU]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    have h1 : (fun a => ∑ i ∈ insert x s, w i * f i a) =
        fun a => w x * f x a + ∑ i ∈ s, w i * f i a := by
      funext a; exact Finset.sum_insert hx
    rw [h1, expU_add ν ((hf x (Finset.mem_insert_self x s)).const_mul _)
      (integrable_finset_sum' ν s (fun i a => w i * f i a)
        (fun i hi => (hf i (Finset.mem_insert_of_mem hi)).const_mul _)),
      expU_const_mul]

/-- Helper: finset sum of continuous functions is continuous. -/
lemma continuous_finset_sum' {ι X : Type*} [TopologicalSpace X]
    (I : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ I, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert x s hx ih =>
    have h1 : (fun a => ∑ i ∈ insert x s, f i a) = fun a => f x a + ∑ i ∈ s, f i a := by
      funext a; exact Finset.sum_insert hx
    rw [h1]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: on a compact space `A`, any continuous function attains its maximum over `ProbMeas A`
at a deterministic action `a* ∈ A`. -/
lemma exists_det_max_probMeas {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A]
    {f : A → ℝ} (hf : Continuous f) :
    ∃ a₀ : A, ∀ ν : ProbMeas A, expU ν f ≤ f a₀ := by
  obtain ⟨a₀, _, ha₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  obtain ⟨a₁, _, ha₁⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  refine ⟨a₀, fun ν => ?_⟩
  have hint : Integrable f ν.1 :=
    integrable_of_bounded_measurable ν hf.measurable (B := max |f a₁| |f a₀|) fun a => by
      have h1 : f a₁ ≤ f a := ha₁ (Set.mem_univ a)
      have h2 : f a ≤ f a₀ := ha₀ (Set.mem_univ a)
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (f a₁)]),
             le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
  exact expU_le_const ν hint (fun a => ha₀ (Set.mem_univ a))

/-- Helper: on a finite type `A` with discrete measurable space, any function attains its
maximum over `ProbMeas A` at a deterministic action `a₀ ∈ A`. -/
lemma exists_det_max_probMeas_fin {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (f : A → ℝ) :
    ∃ a₀ : A, ∀ ν : ProbMeas A, expU ν f ≤ f a₀ := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨a₁, _, ha₁⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨a₀, fun ν => ?_⟩
  have hint : Integrable f ν.1 :=
    integrable_of_bounded_measurable ν Measurable.of_discrete (B := max |f a₁| |f a₀|) fun a => by
      have h1 : f a₁ ≤ f a := ha₁ a (Finset.mem_univ a)
      have h2 : f a ≤ f a₀ := ha₀ a (Finset.mem_univ a)
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (f a₁)]),
             le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
  exact expU_le_const ν hint (fun a => ha₀ a (Finset.mem_univ a))

/-- Unified Sufficiency Theorem for `(C_SI)`:
If `S.SatisfiesCSI`, first-best and component-pooled deterministic receiver best responses exist,
and sender preferences respect a common deterministic weak order `ord : A → ℝ`, then
`V_commit = V_PBE`. Covers all 5 Regime II preference classes simultaneously. -/
theorem sufficiency_CSI {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A] [MeasurableSingletonClass A]
    {S : EvidenceStruct Θ E} (hCSI : S.SatisfiesCSI) (μ : FullSupportPrior Θ)
    (uS uR : Θ → A → ℝ)
    (h_fb : ∀ θ, ∃ a : A, ∀ ν : ProbMeas A, expU ν (uR θ) ≤ uR θ a)
    (h_pool : ∀ C : Finset Θ, C.Nonempty →
      ∃ a : A, ∀ ν : ProbMeas A,
        ∑ θ ∈ C, μ.μ θ * expU ν (uR θ) ≤ ∑ θ ∈ C, μ.μ θ * uR θ a)
    (ord : A → ℝ) (h_ord : ∀ θ a₁ a₂, ord a₁ ≤ ord a₂ → uS θ a₁ ≤ uS θ a₂) :
    V_commit S μ uS uR = V_PBE S μ uS uR := by
  classical
  let a_fb : Θ → A := fun θ => (h_fb θ).choose
  have ha_fb : ∀ θ (ν : ProbMeas A), expU ν (uR θ) ≤ uR θ (a_fb θ) :=
    fun θ => (h_fb θ).choose_spec
  let a_pool : E → A := fun e => (h_pool (S.Minv e) (S.Minv_nonempty e)).choose
  have ha_pool : ∀ e (ν : ProbMeas A),
      ∑ θ ∈ S.Minv e, μ.μ θ * expU ν (uR θ) ≤ ∑ θ ∈ S.Minv e, μ.μ θ * uR θ (a_pool e) :=
    fun e => (h_pool (S.Minv e) (S.Minv_nonempty e)).choose_spec
  -- Helper: if |compMsgs θ| = 1, then M θ = {e} and Minv e = compTypes θ.
  have h_one_msg : ∀ θ, (S.compMsgs θ).card = 1 →
      ∃ e₀, S.compMsgs θ = {e₀} ∧ S.M θ = {e₀} ∧ S.Minv e₀ = S.compTypes θ := by
    intro θ h1
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
    have hM_sub : S.M θ ⊆ {e₀} := he₀ ▸ S.M_subset_compMsgs θ
    obtain ⟨e', he'⟩ := S.nonempty_M θ
    have he'_eq : e' = e₀ := Finset.mem_singleton.mp (hM_sub he')
    have hM_eq : S.M θ = {e₀} := by
      ext e; simp only [Finset.mem_singleton]
      exact ⟨fun he => Finset.mem_singleton.mp (hM_sub he), fun h => h ▸ he'_eq ▸ he'⟩
    have hMinv_eq : S.Minv e₀ = S.compTypes θ := by
      apply Finset.Subset.antisymm
      · exact S.Minv_subset_compTypes (he₀ ▸ Finset.mem_singleton_self e₀)
      · intro θ' hθ'
        obtain ⟨e₁, he₁⟩ := S.nonempty_M θ'
        have he₁_cm : e₁ ∈ S.compMsgs θ := by
          rw [← S.compMsgs_eq_of_mem hθ']; exact S.M_subset_compMsgs θ' he₁
        rw [he₀, Finset.mem_singleton] at he₁_cm
        exact S.mem_Minv.mpr (he₁_cm ▸ he₁)
    exact ⟨e₀, he₀, hM_eq, hMinv_eq⟩
  -- For each θ, define its equilibrium message f θ ∈ M θ:
  -- if |compMsgs θ| = 1, its unique message; otherwise its singleton message.
  let f : Θ → E := fun θ =>
    if h1 : (S.compMsgs θ).card = 1 then (h_one_msg θ h1).choose
    else ((hCSI θ).resolve_left h1).choose
  have hf_mem : ∀ θ, f θ ∈ S.M θ := fun θ => by
    simp only [f]; split_ifs with h1
    · set e₀ := (h_one_msg θ h1).choose
      have hspec := (h_one_msg θ h1).choose_spec
      rw [hspec.2.1]; exact Finset.mem_singleton_self e₀
    · exact ((hCSI θ).resolve_left h1).choose_spec.1
  have hf_sing : ∀ θ, (S.compMsgs θ).card ≠ 1 → S.Minv (f θ) = {θ} := fun θ hne => by
    simp only [f, dif_neg hne]
    exact ((hCSI θ).resolve_left hne).choose_spec.2
  have hf_one : ∀ θ, (h1 : (S.compMsgs θ).card = 1) →
      S.M θ = {f θ} ∧ S.Minv (f θ) = S.compTypes θ := fun θ h1 => by
    simp only [f, dif_pos h1]
    exact (h_one_msg θ h1).choose_spec.2
  let σ : Θ → E → ℝ := pureStrat f
  -- For each message e, define receiver deterministic action g_det e and belief β e:
  let rep : E → Θ := fun e => (S.Minv_nonempty e).choose
  have hrep_mem : ∀ e, e ∈ S.M (rep e) := fun e => S.mem_Minv.mp (S.Minv_nonempty e).choose_spec
  let offType : E → Θ := fun e =>
    (Finset.exists_min_image (S.Minv e) (fun θ => ord (a_fb θ)) (S.Minv_nonempty e)).choose
  have hoff_mem : ∀ e, offType e ∈ S.Minv e := fun e =>
    (Finset.exists_min_image (S.Minv e) (fun θ => ord (a_fb θ)) (S.Minv_nonempty e)).choose_spec.1
  have hoff_min : ∀ e, ∀ θ ∈ S.Minv e, ord (a_fb (offType e)) ≤ ord (a_fb θ) := fun e =>
    (Finset.exists_min_image (S.Minv e) (fun θ => ord (a_fb θ)) (S.Minv_nonempty e)).choose_spec.2
  let g_det : E → A := fun e =>
    if (S.compMsgs (rep e)).card = 1 then a_pool e
    else if h : ∃ θ, f θ = e then a_fb h.choose
    else a_fb (offType e)
  let g : E → ProbMeas A := fun e => diracProb (g_det e)
  let β : E → Θ → ℝ := fun e =>
    if (S.compMsgs (rep e)).card = 1 then
      fun θ => if θ ∈ S.Minv e then μ.μ θ / (∑ θ' ∈ S.Minv e, μ.μ θ') else 0
    else if h : ∃ θ, f θ = e then pointBelief h.choose
    else pointBelief (offType e)
  -- Key property: if θ sends e (f θ = e), check what compMsgs (rep e) is.
  have hrep_same : ∀ θ e, e ∈ S.M θ → S.compMsgs (rep e) = S.compMsgs θ := fun θ e he => by
    apply S.compMsgs_eq_of_mem
    rw [S.mem_compTypes]
    exact Relation.ReflTransGen.single ⟨e, he, hrep_mem e⟩
  -- Key uniqueness: if |compMsgs (rep e)| ≠ 1 and f θ₁ = e and f θ₂ = e, then θ₁ = θ₂.
  have hf_inj_sing : ∀ e θ₁ θ₂, (S.compMsgs (rep e)).card ≠ 1 → f θ₁ = e → f θ₂ = e → θ₁ = θ₂ := by
    intro e θ₁ θ₂ hne h1 h2
    have hne1 : (S.compMsgs θ₁).card ≠ 1 := by
      rw [← hrep_same θ₁ e (h1 ▸ hf_mem θ₁)]; exact hne
    have hsing1 : S.Minv e = {θ₁} := h1 ▸ hf_sing θ₁ hne1
    have h2mem : θ₂ ∈ S.Minv e := S.mem_Minv.mpr (h2 ▸ hf_mem θ₂)
    rw [hsing1, Finset.mem_singleton] at h2mem
    exact h2mem.symm
  -- Verify (σ, g, β) is an exact PBE.
  have hpbe : IsPBE S μ uS uR σ g β := by
    refine ⟨⟨(isPureSenderStrategy_pureStrat S f hf_mem).1, fun θ e hpos e' he' => ?_⟩, ?_, ?_, ?_⟩
    · -- Sender IC
      have hfe : e = f θ := by
        by_contra hne
        have : σ θ e = 0 := by simp [σ, pureStrat, hne]
        linarith
      subst hfe
      rw [expU_dirac, expU_dirac]
      by_cases h1 : (S.compMsgs θ).card = 1
      · have he'_eq : e' = f θ := Finset.mem_singleton.mp ((hf_one θ h1).1 ▸ he')
        rw [he'_eq]
      · have hne_e : (S.compMsgs (rep (f θ))).card ≠ 1 := by
          rw [hrep_same θ (f θ) (hf_mem θ)]; exact h1
        have hne_e' : (S.compMsgs (rep e')).card ≠ 1 := by
          rw [hrep_same θ e' he']; exact h1
        have hge : g_det (f θ) = a_fb θ := by
          simp only [g_det, if_neg hne_e]
          have hex : ∃ θ', f θ' = f θ := ⟨θ, rfl⟩
          rw [dif_pos hex]
          have heq : hex.choose = θ := hf_inj_sing (f θ) hex.choose θ hne_e hex.choose_spec rfl
          rw [heq]
        rw [hge]
        simp only [g_det, if_neg hne_e']
        split_ifs with hex
        · -- e' = f θ' for some θ' with Minv e' = {θ'}, so θ = θ'!
          set θ' := hex.choose
          have hθ'_eq : f θ' = e' := hex.choose_spec
          have hne' : (S.compMsgs θ').card ≠ 1 := by
            rw [← hrep_same θ' e' (hθ'_eq ▸ hf_mem θ')]; exact hne_e'
          have hsing' : S.Minv e' = {θ'} := hθ'_eq ▸ hf_sing θ' hne'
          have hθmem : θ ∈ S.Minv e' := S.mem_Minv.mpr he'
          rw [hsing', Finset.mem_singleton] at hθmem
          rw [hθmem]
        · exact h_ord θ (a_fb (offType e')) (a_fb θ) (hoff_min e' θ (S.mem_Minv.mpr he'))
    · -- Admissible belief
      refine ⟨fun e θ => ?_, fun e => ?_, fun e θ hnot => ?_⟩
      · simp only [β]; by_cases h1 : (S.compMsgs (rep e)).card = 1
        · simp only [if_pos h1]; split_ifs
          · have hden : 0 ≤ ∑ θ' ∈ S.Minv e, μ.μ θ' := Finset.sum_nonneg fun θ' _ => μ.nonneg θ'
            exact div_nonneg (μ.nonneg θ) hden
          · exact le_rfl
        · simp only [if_neg h1]; split_ifs
          · unfold pointBelief; split_ifs <;> norm_num
          · unfold pointBelief; split_ifs <;> norm_num
      · simp only [β]; by_cases h1 : (S.compMsgs (rep e)).card = 1
        · simp only [if_pos h1]
          have hpos : 0 < ∑ θ' ∈ S.Minv e, μ.μ θ' :=
            Finset.sum_pos (fun θ' _ => μ.pos θ') (S.Minv_nonempty e)
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (fun θ => θ ∈ S.Minv e) = S.Minv e := by ext θ; simp
          rw [hf, ← Finset.sum_div, div_self hpos.ne']
        · simp only [if_neg h1]; split_ifs <;> simp [pointBelief]
      · simp only [β]; by_cases h1 : (S.compMsgs (rep e)).card = 1
        · simp [if_pos h1, S.mem_Minv, hnot]
        · simp only [if_neg h1]; split_ifs with h2
          · unfold pointBelief; split_ifs with hθ
            · set θ' := h2.choose
              have hθ'_eq : f θ' = e := h2.choose_spec
              have hmem_e : e ∈ S.M θ' := hθ'_eq ▸ hf_mem θ'
              rw [hθ] at hnot
              exact absurd hmem_e hnot
            · rfl
          · unfold pointBelief; split_ifs with hθ
            · subst hθ; exact absurd (S.mem_Minv.mp (hoff_mem e)) hnot
            · rfl
    · -- Bayes' rule on-path
      intro e hp θ
      simp only [β]
      by_cases h1 : (S.compMsgs (rep e)).card = 1
      · simp only [if_pos h1]
        have hσ_ind : ∀ θ', μ.μ θ' * σ θ' e = if θ' ∈ S.Minv e then μ.μ θ' else 0 := fun θ' => by
          by_cases hmem : θ' ∈ S.Minv e
          · have h1' : (S.compMsgs θ').card = 1 := by
              rw [← hrep_same θ' e (S.mem_Minv.mp hmem)]; exact h1
            have he_eq : e = f θ' := Finset.mem_singleton.mp ((hf_one θ' h1').1 ▸ S.mem_Minv.mp hmem)
            simp only [σ, pureStrat, if_pos he_eq, mul_one, if_pos hmem]
          · have hnot : e ∉ S.M θ' := fun h => hmem (S.mem_Minv.mpr h)
            have h0 : σ θ' e = 0 := (isPureSenderStrategy_pureStrat S f hf_mem).1.2.2 θ' e hnot
            simp [h0, hmem]
        have hdenom : ∑ θ', μ.μ θ' * σ θ' e = ∑ θ' ∈ S.Minv e, μ.μ θ' := by
          simp_rw [hσ_ind, ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun θ' => θ' ∈ S.Minv e) = S.Minv e := by ext θ'; simp
          rw [hf]
        rw [hdenom, hσ_ind θ]
        split_ifs <;> simp
      · rw [if_neg h1]
        -- Since p > 0, there exists θ₀ with f θ₀ = e
        have hex : ∃ θ₀, f θ₀ = e := by
          by_contra hno
          push Not at hno
          have hp0 : ∑ θ', μ.μ θ' * σ θ' e = 0 := by
            refine Finset.sum_eq_zero fun θ' _ => ?_
            have hne : e ≠ f θ' := (hno θ').symm
            simp [σ, pureStrat, hne]
          linarith
        rw [dif_pos hex]
        set θ₀ := hex.choose
        have hθ₀_eq : f θ₀ = e := hex.choose_spec
        have hσ_only : ∀ θ', μ.μ θ' * σ θ' e = if θ' = θ₀ then μ.μ θ₀ else 0 := fun θ' => by
          by_cases hθ' : θ' = θ₀
          · subst hθ'; simp [σ, pureStrat, hθ₀_eq]
          · have hne : e ≠ f θ' := fun heq => hθ' (hf_inj_sing e θ' θ₀ h1 heq.symm hθ₀_eq)
            simp [σ, pureStrat, hne, hθ']
        have hdenom : ∑ θ', μ.μ θ' * σ θ' e = μ.μ θ₀ := by
          simp_rw [hσ_only]; simp
        rw [hdenom, hσ_only θ]
        unfold pointBelief
        split_ifs with hθ
        · rw [div_self (μ.pos θ₀).ne']
        · simp
    · -- Receiver sequential rationality
      intro e ν
      simp only [g, expU_dirac, β, g_det]
      by_cases h1 : (S.compMsgs (rep e)).card = 1
      · simp only [if_pos h1]
        set D := ∑ θ' ∈ S.Minv e, μ.μ θ'
        have hD_pos : 0 < D := Finset.sum_pos (fun θ' _ => μ.pos θ') (S.Minv_nonempty e)
        have hrew : ∀ val : Θ → ℝ,
            ∑ θ, (if θ ∈ S.Minv e then μ.μ θ / D else 0) * val θ =
            (∑ θ ∈ S.Minv e, μ.μ θ * val θ) / D := fun val => by
          rw [Finset.sum_div]
          have h1' : ∑ θ, (if θ ∈ S.Minv e then μ.μ θ / D else 0) * val θ =
              ∑ θ, if θ ∈ S.Minv e then μ.μ θ * val θ / D else 0 :=
            Finset.sum_congr rfl fun θ _ => by split_ifs <;> ring
          rw [h1', ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun θ => θ ∈ S.Minv e) = S.Minv e := by ext θ; simp
          rw [hf]
        rw [hrew (fun θ => expU ν (uR θ)), hrew (fun θ => uR θ (a_pool e))]
        exact div_le_div_of_nonneg_right (ha_pool e ν) hD_pos.le
      · simp only [if_neg h1]
        split_ifs with hex
        · simp only [sum_pointBelief]; exact ha_fb hex.choose ν
        · simp only [sum_pointBelief]; exact ha_fb (offType e) ν
  -- Verify (σ, g, β) attains the global commitment optimum!
  refine V_commit_eq_V_PBE_of_attained hpbe fun g' σ' hc' => ?_
  rw [receiverPayoff_pureStrat]
  unfold receiverPayoff
  -- Split sum over Θ into single-message components vs singleton-equipped components!
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun θ => (S.compMsgs θ).card = 1)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun θ => (S.compMsgs θ).card = 1)]
  apply add_le_add
  · -- Single-message components: group by unique message e = f θ!
    let Θ₁ := Finset.univ.filter (fun θ => (S.compMsgs θ).card = 1)
    let E₁ := Finset.univ.filter (fun e => (S.compMsgs (rep e)).card = 1)
    have hmaps : ∀ θ ∈ Θ₁, f θ ∈ E₁ := fun θ hθ => by
      have h1 : (S.compMsgs θ).card = 1 := (Finset.mem_filter.mp hθ).2
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hrep_same θ (f θ) (hf_mem θ)]; exact h1
    have hfiber : ∀ e ∈ E₁, Θ₁.filter (fun θ => f θ = e) = S.Minv e := fun e he => by
      have h1 : (S.compMsgs (rep e)).card = 1 := (Finset.mem_filter.mp he).2
      ext θ; simp only [Θ₁, Finset.mem_filter, Finset.mem_univ, true_and, S.mem_Minv]
      constructor
      · rintro ⟨_, rfl⟩; exact hf_mem θ
      · intro heM
        have h1θ : (S.compMsgs θ).card = 1 := by rw [← hrep_same θ e heM]; exact h1
        have hfe : f θ = e := (Finset.mem_singleton.mp ((hf_one θ h1θ).1 ▸ heM)).symm
        exact ⟨h1θ, hfe⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun e he => ?_
    rw [hfiber e he]
    have h1 : (S.compMsgs (rep e)).card = 1 := (Finset.mem_filter.mp he).2
    have h_lhs : ∑ θ ∈ S.Minv e, μ.μ θ * ∑ e', σ' θ e' * expU (g' e') (uR θ) =
        ∑ θ ∈ S.Minv e, μ.μ θ * expU (g' e) (uR θ) := by
      refine Finset.sum_congr rfl fun θ hθ => ?_
      congr 1
      have h1θ : (S.compMsgs θ).card = 1 := by
        rw [← hrep_same θ e (S.mem_Minv.mp hθ)]; exact h1
      have hMθ : S.M θ = {e} := by
        have h := (hf_one θ h1θ).1
        have he_eq : e = f θ := Finset.mem_singleton.mp (h ▸ S.mem_Minv.mp hθ)
        rwa [he_eq]
      have hσ_only : ∀ e', e' ≠ e → σ' θ e' = 0 := fun e' hne =>
        hc'.1.2.2 θ e' (by rw [hMθ, Finset.mem_singleton]; exact hne)
      have hσ_e : σ' θ e = 1 := by
        rw [← hc'.1.2.1 θ, Finset.sum_eq_single e]
        · intro e' _ hne; exact hσ_only e' hne
        · intro h; exact absurd (Finset.mem_univ e) h
      rw [Finset.sum_eq_single e]
      · rw [hσ_e, one_mul]
      · intro e' _ hne; rw [hσ_only e' hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ e) h
    have h_rhs : ∑ θ ∈ S.Minv e, μ.μ θ * expU (g (f θ)) (uR θ) =
        ∑ θ ∈ S.Minv e, μ.μ θ * uR θ (a_pool e) := by
      refine Finset.sum_congr rfl fun θ hθ => ?_
      have h1θ : (S.compMsgs θ).card = 1 := by
        rw [← hrep_same θ e (S.mem_Minv.mp hθ)]; exact h1
      have hfe : f θ = e := (Finset.mem_singleton.mp ((hf_one θ h1θ).1 ▸ S.mem_Minv.mp hθ)).symm
      rw [hfe]
      simp [g, g_det, h1, expU_dirac]
    rw [h_lhs, h_rhs]
    exact ha_pool e (g' e)
  · -- Singleton-equipped components: every type attains unconstrained first-best!
    refine Finset.sum_le_sum fun θ hθ => ?_
    have hne : (S.compMsgs θ).card ≠ 1 := (Finset.mem_filter.mp hθ).2
    have hne_f : (S.compMsgs (rep (f θ))).card ≠ 1 := by
      rw [hrep_same θ (f θ) (hf_mem θ)]; exact hne
    have hgf : expU (g (f θ)) (uR θ) = uR θ (a_fb θ) := by
      simp only [g, g_det, if_neg hne_f, expU_dirac]
      have hex : ∃ θ', f θ' = f θ := ⟨θ, rfl⟩
      rw [dif_pos hex]
      rw [hf_inj_sing (f θ) hex.choose θ hne_f hex.choose_spec rfl]
    rw [hgf]
    refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
    calc ∑ e, σ' θ e * expU (g' e) (uR θ)
        ≤ ∑ e, σ' θ e * uR θ (a_fb θ) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ha_fb θ (g' e)) (hc'.1.1 θ e)
      _ = uR θ (a_fb θ) := by rw [← Finset.sum_mul, hc'.1.2.1 θ, one_mul]

/-! ### Regime II Class 1: `U_SI` (finite `|A| ≥ 3`, state-independent `uS`) -/

/-- Exact iff characterization for `U_SI` on ANY finite action space `A` with `|A| ≥ 3`,
with prior-quantifier invariance. -/
theorem theorem2_U_SI {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (hA : 3 ≤ Fintype.card A) (S : EvidenceStruct Θ E) :
    ((∀ (μ : FullSupportPrior Θ) (uS : A → ℝ) (uR : Θ → A → ℝ),
      V_commit S μ (fun _ => uS) uR = V_PBE S μ (fun _ => uS) uR) ↔ S.SatisfiesCSI) ∧
    ((∃ (μ : FullSupportPrior Θ), ∀ (uS : A → ℝ) (uR : Θ → A → ℝ),
      V_commit S μ (fun _ => uS) uR = V_PBE S μ (fun _ => uS) uR) ↔ S.SatisfiesCSI) := by
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hsuf : S.SatisfiesCSI → ∀ (μ : FullSupportPrior Θ) (uS : A → ℝ) (uR : Θ → A → ℝ),
      V_commit S μ (fun _ => uS) uR = V_PBE S μ (fun _ => uS) uR := by
    intro hCSI μ uS uR
    refine sufficiency_CSI hCSI μ (fun _ => uS) uR
      (fun θ => exists_det_max_probMeas_fin (uR θ))
      (fun C _ => ?_) uS (fun _ _ _ h => h)
    obtain ⟨a₀, ha₀⟩ := exists_det_max_probMeas_fin (fun a => ∑ θ ∈ C, μ.μ θ * uR θ a)
    refine ⟨a₀, fun ν => ?_⟩
    have hint : ∀ θ, Integrable (uR θ) ν.1 := fun θ =>
      integrable_of_bounded_measurable ν Measurable.of_discrete
        (B := ∑ a : A, |uR θ a|) fun a =>
          Finset.single_le_sum (f := fun a' => |uR θ a'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have hlin : ∑ θ ∈ C, μ.μ θ * expU ν (uR θ) = expU ν (fun a => ∑ θ ∈ C, μ.μ θ * uR θ a) :=
      expU_finset_sum_mul ν C μ.μ uR (fun θ _ => hint θ)
    rw [hlin]
    exact ha₀ ν
  have hnec : ¬ S.SatisfiesCSI → ∀ (μ : FullSupportPrior Θ),
      ∃ (uS : A → ℝ) (uR : Θ → A → ℝ),
        V_PBE S μ (fun _ => uS) uR < V_commit S μ (fun _ => uS) uR := by
    intro hnot μ
    -- Extract 3 distinct actions a₀, a₁, a₂ ∈ A.
    have h2lt : 2 < (Finset.univ : Finset A).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨a₀, _, a₁, _, a₂, _, h01, h02, h12⟩ := Finset.two_lt_card.mp h2lt
    obtain ⟨θ₀, S₀, E₀, _, hS₀_ne, hS₀_univ, _, _, _, hM_eq, hsep_in, hsep_out, hleak⟩ :=
      structural_obstruction S hnot
    let S₀c : Finset Θ := Finset.univ \ S₀
    have hS₀c_ne : S₀c.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hS₀_univ (Finset.Subset.antisymm (Finset.subset_univ _) hemp)
    set μS₀ := ∑ θ ∈ S₀, μ.μ θ
    have hμS₀_pos : 0 < μS₀ := Finset.sum_pos (fun θ _ => μ.pos θ) hS₀_ne
    have hμS₀c : ∑ θ ∈ S₀c, μ.μ θ = 1 - μS₀ := by
      have h1 := sum_add_sum_sdiff_univ S₀ μ.μ
      linarith [μ.sum_one]
    obtain ⟨θ_m, hθ_m_mem, hθ_m_min⟩ := Finset.exists_min_image S₀c μ.μ hS₀c_ne
    set μ_min := μ.μ θ_m
    have hμmin_pos : 0 < μ_min := μ.pos θ_m
    have hμmin_le : ∀ θ, θ ∉ S₀ → μ_min ≤ μ.μ θ := fun θ hθ =>
      hθ_m_min θ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hθ⟩)
    set δ := μS₀ / ((S.M θ₀).card : ℝ)
    have hcard_pos : (0 : ℝ) < ((S.M θ₀).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (S.nonempty_M θ₀))
    have hδ_pos : 0 < δ := div_pos hμS₀_pos hcard_pos
    set K := 2 / δ + 1
    set L := μS₀ / μ_min + 1
    have hL_pos : 0 < L := by
      have : 0 < μS₀ / μ_min := div_pos hμS₀_pos hμmin_pos
      linarith
    have hK_pos : 0 < K := by
      have : 0 < 2 / δ := div_pos two_pos hδ_pos
      linarith
    -- Define uS and uR (extra actions beyond {a₀, a₁, a₂} padded as copies of strictly dominated a₀).
    let uS : A → ℝ := fun a => if a = a₂ then 1 else 0
    let uR : Θ → A → ℝ := fun θ a =>
      if θ ∈ S₀ then
        if a = a₂ then K * L else if a = a₁ then 0 else K * L - 1
      else
        if a = a₂ then 0 else if a = a₁ then L else -1
    refine ⟨uS, uR, ?_⟩
    -- Commitment lower bound: g(e) = δ_{a₀} on E₀, δ_{a₁} outside E₀.
    let g_c : E → ProbMeas A := fun e => if e ∈ E₀ then diracProb a₀ else diracProb a₁
    let f_c : Θ → E := fun θ =>
      if hθ : θ ∈ S₀ then (hsep_in θ hθ).choose else (hsep_out θ hθ).choose
    have hf_c_mem : ∀ θ, f_c θ ∈ S.M θ := fun θ => by
      simp only [f_c]; split_ifs with hθ
      · exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).1
      · exact (Finset.mem_sdiff.mp (hsep_out θ hθ).choose_spec).1
    have hgc_uS : ∀ e, expU (g_c e) uS = 0 := fun e => by
      simp only [g_c]; split_ifs <;> rw [expU_dirac] <;> simp [uS, h02, h12]
    have hcommit : IsCommitProfile S (fun _ => uS) g_c (pureStrat f_c) :=
      ⟨(isPureSenderStrategy_pureStrat S f_c hf_c_mem).1,
       fun θ e _ e' _ => by rw [hgc_uS e', hgc_uS e]⟩
    have hvc : receiverPayoff μ uR g_c (pureStrat f_c) = μS₀ * (K * L - 1) + (1 - μS₀) * L := by
      rw [receiverPayoff_pureStrat]
      rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
      have h1 : ∑ θ ∈ S₀, μ.μ θ * expU (g_c (f_c θ)) (uR θ) = μS₀ * (K * L - 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        have hin : f_c θ ∈ E₀ := by
          simp only [f_c, dif_pos hθ]; exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).2
        simp [g_c, hin, expU_dirac, uR, hθ, h02, h01]
      have h2 : ∑ θ ∈ S₀c, μ.μ θ * expU (g_c (f_c θ)) (uR θ) = (1 - μS₀) * L := by
        rw [← hμS₀c, Finset.sum_mul]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        have hnot_θ : θ ∉ S₀ := (Finset.mem_sdiff.mp hθ).2
        have hout : f_c θ ∉ E₀ := by
          simp only [f_c, dif_neg hnot_θ]; exact (Finset.mem_sdiff.mp (hsep_out θ hnot_θ).choose_spec).2
        simp [g_c, hout, expU_dirac, uR, hnot_θ, h12]
      linarith
    -- PBE upper bound:
    refine V_PBE_lt_V_commit_of_gap (c := μS₀ * (K * L - 1) + (1 - μS₀) * L)
      (p := μS₀ * (K * L) + (1 - μS₀ - μ_min) * L) ?_ ⟨g_c, pureStrat f_c, hcommit, hvc.ge⟩ ?_
    · have hmul : μ_min * L = μS₀ + μ_min := by
        simp only [L, mul_add, mul_div_cancel₀ _ hμmin_pos.ne', mul_one]
      nlinarith
    · intro σ g β hpbe
      obtain ⟨e_star, he_star_M, _, hβ_ge⟩ := averaging_principle hpbe hS₀_ne hM_eq
      obtain ⟨θ₁, hθ₁_not, hθ₁_M⟩ := hleak e_star he_star_M
      -- At e_star, a₂ is the unique maximizer of expected uR under β e_star!
      set b := ∑ θ ∈ S₀, β e_star θ
      have hb_ge : δ ≤ b := hβ_ge
      have hb_le1 : b ≤ 1 := by
        rw [← hpbe.2.1.2.1 e_star]
        exact Finset.sum_le_univ_sum_of_nonneg (hpbe.2.1.1 e_star)
      have hb_compl : ∑ θ ∈ S₀c, β e_star θ = 1 - b := by
        have h1 := sum_add_sum_sdiff_univ S₀ (β e_star)
        linarith [hpbe.2.1.2.1 e_star]
      let eval_star : A → ℝ := fun a => ∑ θ, β e_star θ * uR θ a
      have heval_star : ∀ a, eval_star a =
          if a = a₂ then b * (K * L)
          else if a = a₁ then (1 - b) * L
          else b * (K * L - 1) + (1 - b) * (-1) := fun a => by
        unfold eval_star
        rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
        have h1 : ∑ θ ∈ S₀, β e_star θ * uR θ a =
            b * (if a = a₂ then K * L else if a = a₁ then 0 else K * L - 1) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun θ hθ => by simp [uR, hθ]
        have h2 : ∑ θ ∈ S₀c, β e_star θ * uR θ a =
            (1 - b) * (if a = a₂ then 0 else if a = a₁ then L else -1) := by
          rw [← hb_compl, Finset.sum_mul]
          refine Finset.sum_congr rfl fun θ hθ => by simp [uR, (Finset.mem_sdiff.mp hθ).2]
        rw [h1, h2]
        split_ifs <;> ring
      have hint_uR : ∀ (ν : ProbMeas A) (θ : Θ), Integrable (uR θ) ν.1 := fun ν θ =>
        integrable_of_bounded_measurable ν Measurable.of_discrete
          (B := ∑ a : A, |uR θ a|) fun a =>
            Finset.single_le_sum (f := fun a' => |uR θ a'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      have hlin_star : ∀ ν : ProbMeas A, ∑ θ, β e_star θ * expU ν (uR θ) = expU ν eval_star := fun ν =>
        expU_finset_sum_mul ν Finset.univ (β e_star) uR (fun θ _ => hint_uR ν θ)
      have hstar_uS : expU (g e_star) uS = 1 := by
        have hopt := hpbe.2.2.2 e_star (diracProb a₂)
        rw [hlin_star (diracProb a₂), hlin_star (g e_star), expU_dirac] at hopt
        have hint_ev : Integrable eval_star (g e_star).1 :=
          integrable_finset_sum' (g e_star) Finset.univ (fun θ a => β e_star θ * uR θ a)
            (fun θ _ => (hint_uR (g e_star) θ).const_mul _)
        have hδK : δ * K = 2 + δ := by simp only [K, mul_add, mul_div_cancel₀ _ hδ_pos.ne', mul_one]
        have huniq : ∀ a, a ≠ a₂ → eval_star a < eval_star a₂ := fun a ha => by
          rw [heval_star a, heval_star a₂, if_pos rfl, if_neg ha]
          split_ifs
          · have hbKL : (2 + δ) * L ≤ b * (K * L) := by
              have h1 : δ * K ≤ b * K := mul_le_mul_of_nonneg_right hb_ge hK_pos.le
              have h2 : δ * K * L ≤ b * K * L := mul_le_mul_of_nonneg_right h1 hL_pos.le
              have h3 : (2 + δ) * L = δ * K * L := by rw [hδK]
              have h4 : b * K * L = b * (K * L) := by ring
              linarith
            have h1bL : (1 - b) * L ≤ L := by nlinarith
            have hδL : 0 < δ * L := mul_pos hδ_pos hL_pos
            linarith
          · linarith
        have hmax : ∀ a, eval_star a ≤ eval_star a₂ := fun a => by
          by_cases ha : a = a₂
          · rw [ha]
          · exact (huniq a ha).le
        have := expU_eq_of_unique_max (g e_star) hint_ev hmax huniq hopt uS
        simpa [uS] using this
      -- Hence θ₁ must earn uS = 1 on every message e it sends, forcing g e = δ_{a₂} and uR θ₁ = 0!
      have hθ₁_pay : ∀ e, 0 < σ θ₁ e → expU (g e) (uR θ₁) = 0 := fun e hpos => by
        have hic := hpbe.1.2 θ₁ e hpos e_star hθ₁_M
        rw [hstar_uS] at hic
        have hint_uS : Integrable uS (g e).1 :=
          integrable_of_bounded_measurable (g e) Measurable.of_discrete (B := 1) fun a => by
            simp only [uS]; split_ifs <;> norm_num
        have hmax_uS : ∀ a, uS a ≤ uS a₂ := fun a => by simp only [uS]; split_ifs <;> norm_num
        have huniq_uS : ∀ a, a ≠ a₂ → uS a < uS a₂ := fun a ha => by simp [uS, ha]
        have heq := expU_eq_of_unique_max (g e) hint_uS hmax_uS huniq_uS (by simpa [uS] using hic) (uR θ₁)
        simpa [uR, hθ₁_not] using heq
      -- Bound every type's payoff!
      have hθ₁_sum : ∑ e, σ θ₁ e * expU (g e) (uR θ₁) = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        by_cases hpos : 0 < σ θ₁ e
        · rw [hθ₁_pay e hpos, mul_zero]
        · have h0 : σ θ₁ e = 0 := le_antisymm (not_lt.mp hpos) (hpbe.1.1.1 θ₁ e)
          simp [h0]
      have h_in_ub : ∀ θ ∈ S₀, ∑ e, σ θ e * expU (g e) (uR θ) ≤ K * L := fun θ hθ => by
        calc ∑ e, σ θ e * expU (g e) (uR θ)
            ≤ ∑ e, σ θ e * (K * L) := by
              refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hpbe.1.1.1 θ e)
              exact expU_le_const (g e) (hint_uR (g e) θ) fun a => by
                simp only [uR, if_pos hθ]; split_ifs <;> nlinarith
          _ = K * L := by rw [← Finset.sum_mul, hpbe.1.1.2.1 θ, one_mul]
      have h_out_ub : ∀ θ, θ ∉ S₀ → ∑ e, σ θ e * expU (g e) (uR θ) ≤ L := fun θ hθ => by
        calc ∑ e, σ θ e * expU (g e) (uR θ)
            ≤ ∑ e, σ θ e * L := by
              refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hpbe.1.1.1 θ e)
              exact expU_le_const (g e) (hint_uR (g e) θ) fun a => by
                simp only [uR, if_neg hθ]; split_ifs <;> linarith
          _ = L := by rw [← Finset.sum_mul, hpbe.1.1.2.1 θ, one_mul]
      unfold receiverPayoff
      rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
      have hpart1 : ∑ θ ∈ S₀, μ.μ θ * ∑ e, σ θ e * expU (g e) (uR θ) ≤ μS₀ * (K * L) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left (h_in_ub θ hθ) (μ.nonneg θ)
      have hθ₁_S₀c : θ₁ ∈ S₀c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hθ₁_not⟩
      have hpart2 : ∑ θ ∈ S₀c, μ.μ θ * ∑ e, σ θ e * expU (g e) (uR θ) ≤ (1 - μS₀ - μ_min) * L := by
        rw [← Finset.add_sum_erase _ _ hθ₁_S₀c, hθ₁_sum, mul_zero, zero_add]
        have hsum_er : ∑ θ ∈ S₀c.erase θ₁, μ.μ θ = 1 - μS₀ - μ.μ θ₁ := by
          have := Finset.add_sum_erase S₀c μ.μ hθ₁_S₀c
          linarith
        calc ∑ θ ∈ S₀c.erase θ₁, μ.μ θ * ∑ e, σ θ e * expU (g e) (uR θ)
            ≤ ∑ θ ∈ S₀c.erase θ₁, μ.μ θ * L :=
              Finset.sum_le_sum fun θ hθ =>
                mul_le_mul_of_nonneg_left (h_out_ub θ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hθ)).2)
                  (μ.nonneg θ)
          _ = (1 - μS₀ - μ.μ θ₁) * L := by rw [← Finset.sum_mul, hsum_er]
          _ ≤ (1 - μS₀ - μ_min) * L := by
            have := hμmin_le θ₁ hθ₁_not
            nlinarith
      linarith
  refine ⟨⟨fun hall => ?_, hsuf⟩, ⟨?_, fun hCSI => ⟨uniformPrior Θ, hsuf hCSI (uniformPrior Θ)⟩⟩⟩
  · by_contra hnot
    obtain ⟨uS, uR, hlt⟩ := hnec hnot (uniformPrior Θ)
    exact absurd (hall (uniformPrior Θ) uS uR) hlt.ne'
  · rintro ⟨μ, hμ⟩
    by_contra hnot
    obtain ⟨uS, uR, hlt⟩ := hnec hnot μ
    exact absurd (hμ uS uR) hlt.ne'

/-! ### Regime II Class 2: `U_multi_proj` (`A = Fin 3`, `uS = (0, 1, 1)`, `uR θ 0 = 0`) -/

def uS_multi_proj : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1

private def uR_multi_proj {Θ : Type*} [DecidableEq Θ] (S₀ : Finset Θ) (M₂ K₂ : ℝ)
    (θ : Θ) (a : Fin 3) : ℝ :=
  if θ ∈ S₀ then
    if a = 0 then 0 else if a = 1 then -M₂ else K₂
  else
    if a = 0 then 0 else if a = 1 then -1 else -M₂

/-- PBE upper bound helper for `U_multi_proj`. -/
private lemma theorem2_U_multi_proj_pbe_ub {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] {S : EvidenceStruct Θ E} {μ : FullSupportPrior Θ}
    {θ₀ : Θ} {S₀ : Finset Θ} (hS₀_ne : S₀.Nonempty)
    (hM_eq : ∀ θ ∈ S₀, S.M θ = S.M θ₀)
    (hleak : ∀ e ∈ S.M θ₀, ∃ θ₁, θ₁ ∉ S₀ ∧ e ∈ S.M θ₁)
    {μS₀ μ_min δ M₂ K₂ : ℝ}
    (hμS₀ : μS₀ = ∑ θ ∈ S₀, μ.μ θ)
    (hμmin_le : ∀ θ, θ ∉ S₀ → μ_min ≤ μ.μ θ)
    (hδ : δ = μS₀ / ((S.M θ₀).card : ℝ)) (hδ_pos : 0 < δ)
    (hM₂_pos : 0 < M₂) (hK₂_pos : 0 < K₂) (hδK : δ * K₂ = 2 * M₂)
    {σ : Θ → E → ℝ} {g : E → ProbMeas (Fin 3)} {β : E → Θ → ℝ}
    (hpbe : IsPBE S μ (fun _ => uS_multi_proj) (uR_multi_proj S₀ M₂ K₂) σ g β) :
    receiverPayoff μ (uR_multi_proj S₀ M₂ K₂) g σ ≤ μS₀ * K₂ - μ_min * M₂ := by
  let S₀c : Finset Θ := Finset.univ \ S₀
  let uR : Θ → Fin 3 → ℝ := uR_multi_proj S₀ M₂ K₂
  have huR0 : ∀ θ, uR θ 0 = 0 := fun θ => by simp [uR, uR_multi_proj]
  have huR1_in : ∀ θ, θ ∈ S₀ → uR θ 1 = -M₂ := fun θ hθ => by simp [uR, uR_multi_proj, hθ]
  have huR1_out : ∀ θ, θ ∉ S₀ → uR θ 1 = -1 := fun θ hθ => by simp [uR, uR_multi_proj, hθ]
  have huR2_in : ∀ θ, θ ∈ S₀ → uR θ 2 = K₂ := fun θ hθ => by simp [uR, uR_multi_proj, hθ]
  have huR2_out : ∀ θ, θ ∉ S₀ → uR θ 2 = -M₂ := fun θ hθ => by simp [uR, uR_multi_proj, hθ]
  obtain ⟨e_star, he_star_M, _, hβ_ge'⟩ := averaging_principle hpbe hS₀_ne hM_eq
  have hβ_ge : δ ≤ ∑ θ ∈ S₀, β e_star θ := by rwa [hδ, hμS₀]
  obtain ⟨θ₁, hθ₁_not, hθ₁_M⟩ := hleak e_star he_star_M
  have hint_uR : ∀ (ν : ProbMeas (Fin 3)) (θ : Θ), Integrable (uR θ) ν.1 := fun ν θ =>
    integrable_of_bounded_measurable ν Measurable.of_discrete
      (B := ∑ a : Fin 3, |uR θ a|) fun a =>
        Finset.single_le_sum (f := fun a' => |uR θ a'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have h_no_act1 : ∀ e, (fun a : Fin 3 => a ≠ 1) =ᵐ[(g e).1] fun _ => True := by
    intro e
    let eval_e : Fin 3 → ℝ := fun a => ∑ θ, β e θ * uR θ a
    have hev0 : eval_e 0 = 0 := by simp [eval_e, huR0]
    have hev1 : eval_e 1 < 0 := by
      have hpos_sum : 0 < ∑ θ, β e θ * (-uR θ 1) := by
        have h1 : ∀ θ, 0 < -uR θ 1 := fun θ => by
          by_cases hθ : θ ∈ S₀
          · rw [huR1_in θ hθ]; linarith
          · rw [huR1_out θ hθ]; linarith
        have hex : ∃ θ, 0 < β e θ := by
          by_contra hno; push Not at hno
          have h0 : ∑ θ, β e θ = 0 := Finset.sum_eq_zero fun θ _ => le_antisymm (hno θ) (hpbe.2.1.1 e θ)
          linarith [hpbe.2.1.2.1 e]
        obtain ⟨θx, hθx⟩ := hex
        refine lt_of_lt_of_le (mul_pos hθx (h1 θx)) ?_
        exact Finset.single_le_sum (fun θ _ => mul_nonneg (hpbe.2.1.1 e θ) (h1 θ).le) (Finset.mem_univ θx)
      have hneg : ∑ θ, β e θ * (-uR θ 1) = -eval_e 1 := by
        simp [eval_e, mul_neg, Finset.sum_neg_distrib]
      linarith
    let replace1 : Fin 3 → Fin 3 := fun a => if a = 1 then 0 else a
    let ν' : ProbMeas (Fin 3) :=
      ⟨(g e).1.map replace1, ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩⟩
    have hopt := hpbe.2.2.2 e ν'
    have hlin : ∀ ν : ProbMeas (Fin 3), ∑ θ, β e θ * expU ν (uR θ) = expU ν eval_e := fun ν =>
      expU_finset_sum_mul ν Finset.univ (β e) uR (fun θ _ => hint_uR ν θ)
    rw [hlin ν', hlin (g e)] at hopt
    have hmap : expU ν' eval_e = expU (g e) (fun a => eval_e (replace1 a)) :=
      expU_map (g e) Measurable.of_discrete ν'.2 Measurable.of_discrete
    rw [hmap] at hopt
    have hle : ∀ a : Fin 3, eval_e a ≤ eval_e (replace1 a) := fun a => by
      fin_cases a <;> simp [replace1, hev0, hev1.le]
    have hint1 : Integrable eval_e (g e).1 :=
      integrable_finset_sum' (g e) Finset.univ (fun θ a => β e θ * uR θ a)
        (fun θ _ => (hint_uR (g e) θ).const_mul _)
    have hint2 : Integrable (fun a => eval_e (replace1 a)) (g e).1 :=
      integrable_of_bounded_measurable (g e) Measurable.of_discrete
        (B := ∑ a : Fin 3, |eval_e (replace1 a)|) fun a =>
          Finset.single_le_sum (f := fun a' => |eval_e (replace1 a')|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have hae := ae_eq_of_le_and_expU_ge (g e) hint1 hint2 hle hopt
    filter_upwards [hae] with a ha
    simp only [eq_iff_iff, iff_true]
    intro ha1; subst ha1; simp [replace1, hev0] at ha; linarith
  set b := ∑ θ ∈ S₀, β e_star θ
  have hb_le1 : b ≤ 1 := by
    rw [← hpbe.2.1.2.1 e_star]
    exact Finset.sum_le_univ_sum_of_nonneg (hpbe.2.1.1 e_star)
  have hb_compl : ∑ θ ∈ S₀c, β e_star θ = 1 - b := by
    have h1 := sum_add_sum_sdiff_univ S₀ (β e_star)
    linarith [hpbe.2.1.2.1 e_star]
  let eval_star : Fin 3 → ℝ := fun a => ∑ θ, β e_star θ * uR θ a
  have hev0 : eval_star 0 = 0 := by simp [eval_star, huR0]
  have hev1 : eval_star 1 = -(b * M₂ + (1 - b)) := by
    unfold eval_star
    rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
    have h1 : ∑ θ ∈ S₀, β e_star θ * uR θ 1 = b * (-M₂) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun θ hθ => by rw [huR1_in θ hθ]
    have h2 : ∑ θ ∈ S₀c, β e_star θ * uR θ 1 = (1 - b) * (-1) := by
      rw [← hb_compl, Finset.sum_mul]
      exact Finset.sum_congr rfl fun θ hθ => by rw [huR1_out θ (Finset.mem_sdiff.mp hθ).2]
    linarith
  have hev2 : eval_star 2 = b * K₂ - (1 - b) * M₂ := by
    unfold eval_star
    rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
    have h1 : ∑ θ ∈ S₀, β e_star θ * uR θ 2 = b * K₂ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun θ hθ => by rw [huR2_in θ hθ]
    have h2 : ∑ θ ∈ S₀c, β e_star θ * uR θ 2 = (1 - b) * (-M₂) := by
      rw [← hb_compl, Finset.sum_mul]
      exact Finset.sum_congr rfl fun θ hθ => by rw [huR2_out θ (Finset.mem_sdiff.mp hθ).2]
    linarith
  have hstar_uS : expU (g e_star) uS_multi_proj = 1 := by
    have hopt := hpbe.2.2.2 e_star (diracProb 2)
    have hlin : ∀ ν : ProbMeas (Fin 3), ∑ θ, β e_star θ * expU ν (uR θ) = expU ν eval_star := fun ν =>
      expU_finset_sum_mul ν Finset.univ (β e_star) uR (fun θ _ => hint_uR ν θ)
    rw [hlin (diracProb 2), hlin (g e_star), expU_dirac] at hopt
    have hint_ev : Integrable eval_star (g e_star).1 :=
      integrable_finset_sum' (g e_star) Finset.univ (fun θ a => β e_star θ * uR θ a)
        (fun θ _ => (hint_uR (g e_star) θ).const_mul _)
    have hbK : 2 * M₂ ≤ b * K₂ := by
      have : δ * K₂ ≤ b * K₂ := mul_le_mul_of_nonneg_right hβ_ge hK₂_pos.le
      linarith
    have h1bM : (1 - b) * M₂ ≤ M₂ := by
      have hb_nn : 0 ≤ b := le_trans hδ_pos.le hβ_ge
      nlinarith
    have hpos2 : 0 < eval_star 2 := by rw [hev2]; linarith
    have huniq : ∀ a : Fin 3, a ≠ 2 → eval_star a < eval_star 2 := fun a ha => by
      by_cases h0 : a = 0
      · subst h0; rw [hev0]; exact hpos2
      · by_cases h1 : a = 1
        · subst h1; rw [hev1]
          have hb_nn : 0 ≤ b := le_trans hδ_pos.le hβ_ge
          have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb_le1
          have hneg1 : -(b * M₂ + (1 - b)) ≤ 0 := by nlinarith
          linarith
        · exfalso; apply ha; omega
    have hmax : ∀ a, eval_star a ≤ eval_star 2 := fun a => by
      by_cases ha : a = 2
      · rw [ha]
      · exact (huniq a ha).le
    have hres := expU_eq_of_unique_max (g e_star) hint_ev hmax huniq hopt uS_multi_proj
    simpa [uS_multi_proj] using hres
  have hθ₁_pay : ∀ e, 0 < σ θ₁ e → expU (g e) (uR θ₁) = -M₂ := fun e hpos => by
    have hic := hpbe.1.2 θ₁ e hpos e_star hθ₁_M
    rw [hstar_uS] at hic
    have hint_uS : Integrable uS_multi_proj (g e).1 :=
      integrable_of_bounded_measurable (g e) Measurable.of_discrete (B := 1) fun a => by
        fin_cases a <;> simp [uS_multi_proj]
    have hae_uS : uS_multi_proj =ᵐ[(g e).1] fun _ => (1 : ℝ) :=
      ae_eq_of_le_and_expU_ge (g e) hint_uS (integrable_const 1)
        (fun a => by fin_cases a <;> simp [uS_multi_proj])
        (by rw [expU_const]; exact hic)
    have hae_2 : (fun a : Fin 3 => uR θ₁ a) =ᵐ[(g e).1] fun _ => -M₂ := by
      filter_upwards [hae_uS, h_no_act1 e] with a ha1 ha2
      simp only [eq_iff_iff, iff_true] at ha2
      by_cases h0 : a = 0
      · subst h0; simp [uS_multi_proj] at ha1
      · by_cases h1 : a = 1
        · exact absurd h1 ha2
        · have h2 : a = 2 := by omega
          subst h2; exact huR2_out θ₁ hθ₁_not
    rw [expU_congr_ae (g e) hae_2, expU_const]
  have h_in_ub : ∀ θ ∈ S₀, ∑ e, σ θ e * expU (g e) (uR θ) ≤ K₂ := fun θ hθ => by
    calc ∑ e, σ θ e * expU (g e) (uR θ)
        ≤ ∑ e, σ θ e * K₂ := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hpbe.1.1.1 θ e)
          exact expU_le_const (g e) (hint_uR (g e) θ) fun a => by
            by_cases h0 : a = 0
            · subst h0; rw [huR0]; linarith
            · by_cases h1 : a = 1
              · subst h1; rw [huR1_in θ hθ]; linarith
              · have h2 : a = 2 := by omega
                subst h2; rw [huR2_in θ hθ]
      _ = K₂ := by rw [← Finset.sum_mul, hpbe.1.1.2.1 θ, one_mul]
  have h_out_ub : ∀ θ, θ ∉ S₀ → ∑ e, σ θ e * expU (g e) (uR θ) ≤ 0 := fun θ hθ => by
    calc ∑ e, σ θ e * expU (g e) (uR θ)
        ≤ ∑ e, σ θ e * 0 := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hpbe.1.1.1 θ e)
          exact expU_le_const (g e) (hint_uR (g e) θ) fun a => by
            by_cases h0 : a = 0
            · subst h0; rw [huR0]
            · by_cases h1 : a = 1
              · subst h1; rw [huR1_out θ hθ]; linarith
              · have h2 : a = 2 := by omega
                subst h2; rw [huR2_out θ hθ]; linarith
      _ = 0 := by simp
  have hθ₁_sum : ∑ e, σ θ₁ e * expU (g e) (uR θ₁) = -M₂ := by
    have h1 : ∑ e, σ θ₁ e * expU (g e) (uR θ₁) = ∑ e, σ θ₁ e * (-M₂) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hpos : 0 < σ θ₁ e
      · rw [hθ₁_pay e hpos]
      · have h0 : σ θ₁ e = 0 := le_antisymm (not_lt.mp hpos) (hpbe.1.1.1 θ₁ e)
        simp [h0]
    rw [h1, ← Finset.sum_mul, hpbe.1.1.2.1 θ₁, one_mul]
  unfold receiverPayoff
  rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
  have hpart1 : ∑ θ ∈ S₀, μ.μ θ * ∑ e, σ θ e * expU (g e) (uR θ) ≤ μS₀ * K₂ := by
    rw [hμS₀, Finset.sum_mul]
    exact Finset.sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left (h_in_ub θ hθ) (μ.nonneg θ)
  have hθ₁_S₀c : θ₁ ∈ S₀c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hθ₁_not⟩
  have hpart2 : ∑ θ ∈ S₀c, μ.μ θ * ∑ e, σ θ e * expU (g e) (uR θ) ≤ -μ_min * M₂ := by
    rw [← Finset.add_sum_erase _ _ hθ₁_S₀c, hθ₁_sum]
    have hrest : ∑ θ ∈ S₀c.erase θ₁, μ.μ θ * ∑ e, σ θ e * expU (g e) (uR θ) ≤ 0 :=
      Finset.sum_nonpos fun θ hθ =>
        mul_nonpos_of_nonneg_of_nonpos (μ.nonneg θ)
          (h_out_ub θ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hθ)).2)
    have hμ1 := hμmin_le θ₁ hθ₁_not
    nlinarith
  linarith

/-- Necessity helper for `U_multi_proj`. -/
private lemma theorem2_U_multi_proj_nec {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] {S : EvidenceStruct Θ E} (hnot : ¬ S.SatisfiesCSI)
    (μ : FullSupportPrior Θ) :
    ∃ (uR : Θ → Fin 3 → ℝ), (∀ θ, uR θ 0 = 0) ∧
      V_PBE S μ (fun _ => uS_multi_proj) uR < V_commit S μ (fun _ => uS_multi_proj) uR := by
    obtain ⟨θ₀, S₀, E₀, _, hS₀_ne, hS₀_univ, _, _, _, hM_eq, hsep_in, hsep_out, hleak⟩ :=
      structural_obstruction S hnot
    let S₀c : Finset Θ := Finset.univ \ S₀
    have hS₀c_ne : S₀c.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hS₀_univ (Finset.Subset.antisymm (Finset.subset_univ _) hemp)
    set μS₀ := ∑ θ ∈ S₀, μ.μ θ
    have hμS₀_pos : 0 < μS₀ := Finset.sum_pos (fun θ _ => μ.pos θ) hS₀_ne
    have hμS₀c : ∑ θ ∈ S₀c, μ.μ θ = 1 - μS₀ := by
      have h1 := sum_add_sum_sdiff_univ S₀ μ.μ
      linarith [μ.sum_one]
    have hμS₀_lt1 : μS₀ < 1 := by
      have : 0 < ∑ θ ∈ S₀c, μ.μ θ := Finset.sum_pos (fun θ _ => μ.pos θ) hS₀c_ne
      linarith
    obtain ⟨θ_m, _, hθ_m_min⟩ := Finset.exists_min_image S₀c μ.μ hS₀c_ne
    set μ_min := μ.μ θ_m
    have hμmin_pos : 0 < μ_min := μ.pos θ_m
    have hμmin_le : ∀ θ, θ ∉ S₀ → μ_min ≤ μ.μ θ := fun θ hθ =>
      hθ_m_min θ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hθ⟩)
    set δ := μS₀ / ((S.M θ₀).card : ℝ)
    have hcard_pos : (0 : ℝ) < ((S.M θ₀).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (S.nonempty_M θ₀))
    have hδ_pos : 0 < δ := div_pos hμS₀_pos hcard_pos
    set M₂ := (1 - μS₀) / μ_min + 1
    set K₂ := 2 * M₂ / δ
    have hM₂_pos : 0 < M₂ := by
      have : 0 < (1 - μS₀) / μ_min := div_pos (by linarith) hμmin_pos
      linarith
    have hK₂_pos : 0 < K₂ := div_pos (by linarith) hδ_pos
    let uR : Θ → Fin 3 → ℝ := uR_multi_proj S₀ M₂ K₂
    refine ⟨uR, fun θ => by simp [uR, uR_multi_proj], ?_⟩
    let g_c : E → ProbMeas (Fin 3) := fun e => if e ∈ E₀ then diracProb 2 else diracProb 1
    let f_c : Θ → E := fun θ =>
      if hθ : θ ∈ S₀ then (hsep_in θ hθ).choose else (hsep_out θ hθ).choose
    have hf_c_mem : ∀ θ, f_c θ ∈ S.M θ := fun θ => by
      simp only [f_c]; split_ifs with hθ
      · exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).1
      · exact (Finset.mem_sdiff.mp (hsep_out θ hθ).choose_spec).1
    have hgc_uS : ∀ e, expU (g_c e) uS_multi_proj = 1 := fun e => by
      simp only [g_c]; split_ifs <;> rw [expU_dirac] <;> rfl
    have hcommit : IsCommitProfile S (fun _ => uS_multi_proj) g_c (pureStrat f_c) :=
      ⟨(isPureSenderStrategy_pureStrat S f_c hf_c_mem).1,
       fun θ e _ e' _ => by rw [hgc_uS e', hgc_uS e]⟩
    have hvc : receiverPayoff μ uR g_c (pureStrat f_c) = μS₀ * K₂ - (1 - μS₀) := by
      rw [receiverPayoff_pureStrat, ← Finset.sum_sdiff (Finset.subset_univ S₀)]
      have h1 : ∑ θ ∈ S₀, μ.μ θ * expU (g_c (f_c θ)) (uR θ) = μS₀ * K₂ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun θ hθ => ?_
        have hin : f_c θ ∈ E₀ := by
          simp only [f_c, dif_pos hθ]; exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).2
        simp [g_c, hin, expU_dirac, uR, uR_multi_proj, hθ]
      have h2 : ∑ θ ∈ S₀c, μ.μ θ * expU (g_c (f_c θ)) (uR θ) = -(1 - μS₀) := by
        have : -(1 - μS₀) = (1 - μS₀) * (-1) := by ring
        rw [this, ← hμS₀c, Finset.sum_mul]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        have hnot_θ : θ ∉ S₀ := (Finset.mem_sdiff.mp hθ).2
        have hout : f_c θ ∉ E₀ := by
          simp only [f_c, dif_neg hnot_θ]; exact (Finset.mem_sdiff.mp (hsep_out θ hnot_θ).choose_spec).2
        simp [g_c, hout, expU_dirac, uR, uR_multi_proj, hnot_θ]
      linarith
    refine V_PBE_lt_V_commit_of_gap (c := μS₀ * K₂ - (1 - μS₀)) (p := μS₀ * K₂ - μ_min * M₂)
      ?_ ⟨g_c, pureStrat f_c, hcommit, hvc.ge⟩ ?_
    · have hmul : μ_min * M₂ = (1 - μS₀) + μ_min := by
        simp only [M₂, mul_add, mul_div_cancel₀ _ hμmin_pos.ne', mul_one]
      linarith
    · intro σ g β hpbe
      exact theorem2_U_multi_proj_pbe_ub hS₀_ne hM_eq hleak rfl hμmin_le rfl hδ_pos
        hM₂_pos hK₂_pos (mul_div_cancel₀ (2 * M₂) hδ_pos.ne') hpbe

/-- Exact iff characterization for `U_multi_proj`, with prior-quantifier invariance. -/
theorem theorem2_U_multi_proj {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) :
    ((∀ (μ : FullSupportPrior Θ) (uR : Θ → Fin 3 → ℝ), (∀ θ, uR θ 0 = 0) →
      V_commit S μ (fun _ => uS_multi_proj) uR = V_PBE S μ (fun _ => uS_multi_proj) uR) ↔
      S.SatisfiesCSI) ∧
    ((∃ (μ : FullSupportPrior Θ), ∀ (uR : Θ → Fin 3 → ℝ), (∀ θ, uR θ 0 = 0) →
      V_commit S μ (fun _ => uS_multi_proj) uR = V_PBE S μ (fun _ => uS_multi_proj) uR) ↔
      S.SatisfiesCSI) := by
  have hsuf : S.SatisfiesCSI → ∀ (μ : FullSupportPrior Θ) (uR : Θ → Fin 3 → ℝ), (∀ θ, uR θ 0 = 0) →
      V_commit S μ (fun _ => uS_multi_proj) uR = V_PBE S μ (fun _ => uS_multi_proj) uR :=
    fun hCSI μ uR _ => (theorem2_U_SI (A := Fin 3) (by decide) S).1.mpr hCSI μ uS_multi_proj uR
  refine ⟨⟨fun hall => ?_, hsuf⟩, ⟨?_, fun hCSI => ⟨uniformPrior Θ, hsuf hCSI (uniformPrior Θ)⟩⟩⟩
  · by_contra hnot
    obtain ⟨uR, huR0, hlt⟩ := theorem2_U_multi_proj_nec hnot (uniformPrior Θ)
    exact absurd (hall (uniformPrior Θ) uR huR0) hlt.ne'
  · rintro ⟨μ, hμ⟩
    by_contra hnot
    obtain ⟨uR, huR0, hlt⟩ := theorem2_U_multi_proj_nec hnot μ
    exact absurd (hμ uR huR0) hlt.ne'

/-! ### Regime II Class 3: `U_multi_SI_conc` (cube `[-1, 1]^d`, `d ≥ 2`, linear `uS`, quadratic `uR`) -/

/-- Fixed compact convex cube `[-1, 1]^d ⊆ ℝ^d`. -/
abbrev Cube (d : ℕ) := { a : Fin d → ℝ // ∀ i, a i ∈ Set.Icc (-1 : ℝ) 1 }

instance {d : ℕ} : CompactSpace (Cube d) := by
  have hcompact : IsCompact (Set.univ.pi (fun _ : Fin d => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have heq : { a : Fin d → ℝ | ∀ i, a i ∈ Set.Icc (-1 : ℝ) 1 } =
      Set.univ.pi (fun _ : Fin d => Set.Icc (-1 : ℝ) 1) := by
    ext a; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [← heq] at hcompact
  exact isCompact_iff_compactSpace.mp hcompact

instance {d : ℕ} : Nonempty (Cube d) := ⟨⟨fun _ => 0, fun _ => ⟨by norm_num, by norm_num⟩⟩⟩

/-- Exact iff characterization for `U_multi_SI_conc` on the fixed compact cube `[-1, 1]^d` (`d ≥ 2`),
with linear `uS(a) = ∑ i, c i * a i` (`c ≠ 0`) and quadratic `uR(θ, a) = -∑ i, (a i - v θ i)²`,
with prior-quantifier invariance. -/
theorem theorem2_U_multi_SI_conc {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] {d : ℕ} (hd : 2 ≤ d) (S : EvidenceStruct Θ E) :
    ((∀ (μ : FullSupportPrior Θ) (c : Fin d → ℝ) (_ : c ≠ 0) (v : Θ → Cube d),
      V_commit S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
        (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2) =
      V_PBE S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
        (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2)) ↔ S.SatisfiesCSI) ∧
    ((∃ (μ : FullSupportPrior Θ), ∀ (c : Fin d → ℝ) (_ : c ≠ 0) (v : Θ → Cube d),
      V_commit S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
        (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2) =
      V_PBE S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
        (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2)) ↔ S.SatisfiesCSI) := by
  have hcont_uR : ∀ (v : Θ → Cube d) (θ : Θ),
      Continuous (fun a : Cube d => -∑ i, (a.1 i - (v θ).1 i) ^ 2) := fun v θ => by
    have hsum : Continuous (fun a : Cube d => ∑ i : Fin d, (a.1 i - (v θ).1 i) ^ 2) :=
      continuous_finset_sum' Finset.univ (fun i (a : Cube d) => (a.1 i - (v θ).1 i) ^ 2) fun i _ =>
        (((continuous_apply i).comp continuous_subtype_val).sub continuous_const).pow 2
    exact hsum.neg
  have hint_uR : ∀ (v : Θ → Cube d) (ν : ProbMeas (Cube d)) (θ : Θ),
      Integrable (fun a : Cube d => -∑ i, (a.1 i - (v θ).1 i) ^ 2) ν.1 := fun v ν θ => by
    refine integrable_of_bounded_measurable ν (hcont_uR v θ).measurable (B := 4 * (d : ℝ)) fun a => ?_
    rw [abs_neg, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    calc ∑ i : Fin d, (a.1 i - (v θ).1 i) ^ 2
        ≤ ∑ _i : Fin d, (4 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have ha := a.2 i; have hv := (v θ).2 i
          have h1 : -2 ≤ a.1 i - (v θ).1 i := by linarith [ha.1, hv.2]
          have h2 : a.1 i - (v θ).1 i ≤ 2 := by linarith [ha.2, hv.1]
          nlinarith
      _ = 4 * (d : ℝ) := by simp [mul_comm]
  have hsuf : S.SatisfiesCSI → ∀ (μ : FullSupportPrior Θ) (c : Fin d → ℝ) (_ : c ≠ 0) (v : Θ → Cube d),
      V_commit S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
        (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2) =
      V_PBE S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
        (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2) := by
    intro hCSI μ c _ v
    refine sufficiency_CSI hCSI μ _ _
      (fun θ => exists_det_max_probMeas (hcont_uR v θ))
      (fun C _ => ?_) (fun a => ∑ i, c i * a.1 i) (fun _ _ _ h => h)
    have hcont_C : Continuous (fun a : Cube d => ∑ θ ∈ C, μ.μ θ * (-∑ i, (a.1 i - (v θ).1 i) ^ 2)) :=
      continuous_finset_sum' C _ fun θ _ => continuous_const.mul (hcont_uR v θ)
    obtain ⟨a₀, ha₀⟩ := exists_det_max_probMeas hcont_C
    refine ⟨a₀, fun ν => ?_⟩
    have hlin : ∑ θ ∈ C, μ.μ θ * expU ν (fun a : Cube d => -∑ i, (a.1 i - (v θ).1 i) ^ 2) =
        expU ν (fun a : Cube d => ∑ θ ∈ C, μ.μ θ * (-∑ i, (a.1 i - (v θ).1 i) ^ 2)) :=
      expU_finset_sum_mul ν C μ.μ (fun θ a => -∑ i, (a.1 i - (v θ).1 i) ^ 2) (fun θ _ => hint_uR v ν θ)
    rw [hlin]; exact ha₀ ν
  have hnec : ¬ S.SatisfiesCSI → ∀ (μ : FullSupportPrior Θ),
      ∃ (c : Fin d → ℝ) (_ : c ≠ 0) (v : Θ → Cube d),
        V_PBE S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
          (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2) <
        V_commit S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
          (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2) := by
    intro hnot μ
    obtain ⟨θ₀, S₀, E₀, _, hS₀_ne, hS₀_univ, _, _, _, hM_eq, hsep_in, hsep_out, hleak⟩ :=
      structural_obstruction S hnot
    let S₀c : Finset Θ := Finset.univ \ S₀
    have hS₀c_ne : S₀c.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hS₀_univ (Finset.Subset.antisymm (Finset.subset_univ _) hemp)
    set μS₀ := ∑ θ ∈ S₀, μ.μ θ
    have hμS₀_pos : 0 < μS₀ := Finset.sum_pos (fun θ _ => μ.pos θ) hS₀_ne
    obtain ⟨θ_m, _, hθ_m_min⟩ := Finset.exists_min_image S₀c μ.μ hS₀c_ne
    set μ_min := μ.μ θ_m
    have hμmin_pos : 0 < μ_min := μ.pos θ_m
    have hμmin_le1 : μ_min ≤ 1 := μ.le_one θ_m
    have hμmin_le : ∀ θ, θ ∉ S₀ → μ_min ≤ μ.μ θ := fun θ hθ =>
      hθ_m_min θ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hθ⟩)
    set δ := μS₀ / ((S.M θ₀).card : ℝ)
    have hcard_pos : (0 : ℝ) < ((S.M θ₀).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (S.nonempty_M θ₀))
    have hδ_pos : 0 < δ := div_pos hμS₀_pos hcard_pos
    -- Rescaled construction inside fixed cube [-1, 1]^d!
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    set L := 1 / (δ * μ_min) + 1
    have hL_gt1 : 1 < L := by
      have : 0 < 1 / (δ * μ_min) := div_pos one_pos (mul_pos hδ_pos hμmin_pos)
      linarith
    let c : Fin d → ℝ := fun i => if i = i0 ∨ i = i1 then 1 else 0
    have hc_ne : c ≠ 0 := by
      intro h; have := congrFun h i0; simp [c] at this
    let v_in : Cube d :=
      ⟨fun i => if i = i0 then 1 / (4 * L) + 1 / 2 else if i = i1 then 1 / (4 * L) - 1 / 2 else 0,
       fun i => by
         dsimp only; split_ifs
         · have h1 : 0 < 1 / (4 * L) := div_pos one_pos (by linarith)
           have h2 : 1 / (4 * L) < 1 / 4 := by
             rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
           exact ⟨by linarith, by linarith⟩
         · have h1 : 0 < 1 / (4 * L) := div_pos one_pos (by linarith)
           have h2 : 1 / (4 * L) < 1 / 4 := by
             rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
           exact ⟨by linarith, by linarith⟩
         · exact ⟨by norm_num, by norm_num⟩⟩
    let v_out : Cube d :=
      ⟨fun i => if i = i0 then -1 / 2 else if i = i1 then 1 / 2 else 0,
       fun i => by dsimp only; split_ifs <;> exact ⟨by norm_num, by norm_num⟩⟩
    let v : Θ → Cube d := fun θ => if θ ∈ S₀ then v_in else v_out
    let uS : Cube d → ℝ := fun a => ∑ i, c i * a.1 i
    let uR : Θ → Cube d → ℝ := fun θ a => -∑ i, (a.1 i - (v θ).1 i) ^ 2
    refine ⟨c, hc_ne, v, ?_⟩
    -- Helper: uS a = a i0 + a i1
    have huS_eq : ∀ a : Cube d, uS a = a.1 i0 + a.1 i1 := fun a => by
      unfold uS
      have hsub : ∀ i : Fin d, i ∉ ({i0, i1} : Finset (Fin d)) → c i * a.1 i = 0 := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [c, hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d))) (fun i _ hi => hsub i hi)]
      rw [Finset.sum_pair hi01]
      simp [c]
    -- Commitment actions a_in, a_out ∈ Cube d
    let a_in : Cube d :=
      ⟨fun i => if i = i0 then 1 / (8 * L) + 1 / 2 else if i = i1 then 1 / (8 * L) - 1 / 2 else 0,
       fun i => by
         dsimp only; split_ifs
         · have h1 : 0 < 1 / (8 * L) := div_pos one_pos (by linarith)
           have h2 : 1 / (8 * L) < 1 / 8 := by
             rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
           exact ⟨by linarith, by linarith⟩
         · have h1 : 0 < 1 / (8 * L) := div_pos one_pos (by linarith)
           have h2 : 1 / (8 * L) < 1 / 8 := by
             rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
           exact ⟨by linarith, by linarith⟩
         · exact ⟨by norm_num, by norm_num⟩⟩
    let a_out : Cube d :=
      ⟨fun i => if i = i0 then 1 / (8 * L) - 1 / 2 else if i = i1 then 1 / (8 * L) + 1 / 2 else 0,
       fun i => by
         dsimp only; split_ifs
         · have h1 : 0 < 1 / (8 * L) := div_pos one_pos (by linarith)
           have h2 : 1 / (8 * L) < 1 / 8 := by
             rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
           exact ⟨by linarith, by linarith⟩
         · have h1 : 0 < 1 / (8 * L) := div_pos one_pos (by linarith)
           have h2 : 1 / (8 * L) < 1 / 8 := by
             rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
           exact ⟨by linarith, by linarith⟩
         · exact ⟨by norm_num, by norm_num⟩⟩
    let g_c : E → ProbMeas (Cube d) := fun e => if e ∈ E₀ then diracProb a_in else diracProb a_out
    let f_c : Θ → E := fun θ =>
      if hθ : θ ∈ S₀ then (hsep_in θ hθ).choose else (hsep_out θ hθ).choose
    have hf_c_mem : ∀ θ, f_c θ ∈ S.M θ := fun θ => by
      simp only [f_c]; split_ifs with hθ
      · exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).1
      · exact (Finset.mem_sdiff.mp (hsep_out θ hθ).choose_spec).1
    have hgc_uS : ∀ e, expU (g_c e) uS = 1 / (4 * L) := fun e => by
      simp only [g_c]; split_ifs <;> rw [expU_dirac, huS_eq] <;>
        simp [a_in, a_out, hi01.symm] <;> ring
    have hcommit : IsCommitProfile S (fun _ => uS) g_c (pureStrat f_c) :=
      ⟨(isPureSenderStrategy_pureStrat S f_c hf_c_mem).1,
       fun θ e _ e' _ => by rw [hgc_uS e', hgc_uS e]⟩
    -- Clean payoff computation for every θ!
    have hpay_in : ∀ θ ∈ S₀, uR θ a_in = -(1 / (32 * L ^ 2)) := fun θ hθ => by
      unfold uR
      have hL0 : L ≠ 0 := by linarith
      have hsub : ∀ i : Fin d, i ∉ ({i0, i1} : Finset (Fin d)) → (a_in.1 i - (v θ).1 i) ^ 2 = 0 := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [a_in, v, v_in, hθ, hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d))) (fun i _ hi => hsub i hi)]
      rw [Finset.sum_pair hi01]
      have hv0 : (v θ).1 i0 = 1 / (4 * L) + 1 / 2 := by simp [v, v_in, hθ]
      have hv1 : (v θ).1 i1 = 1 / (4 * L) - 1 / 2 := by simp [v, v_in, hθ, hi01.symm]
      have ha0 : a_in.1 i0 = 1 / (8 * L) + 1 / 2 := by simp [a_in]
      have ha1 : a_in.1 i1 = 1 / (8 * L) - 1 / 2 := by simp [a_in, hi01.symm]
      rw [hv0, hv1, ha0, ha1]
      field_simp; ring
    have hpay_out : ∀ θ, θ ∉ S₀ → uR θ a_out = -(1 / (32 * L ^ 2)) := fun θ hθ => by
      unfold uR
      have hL0 : L ≠ 0 := by linarith
      have hsub : ∀ i : Fin d, i ∉ ({i0, i1} : Finset (Fin d)) → (a_out.1 i - (v θ).1 i) ^ 2 = 0 := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [a_out, v, v_out, hθ, hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d))) (fun i _ hi => hsub i hi)]
      rw [Finset.sum_pair hi01]
      have hv0 : (v θ).1 i0 = -1 / 2 := by simp [v, v_out, hθ]
      have hv1 : (v θ).1 i1 = 1 / 2 := by simp [v, v_out, hθ, hi01.symm]
      have ha0 : a_out.1 i0 = 1 / (8 * L) - 1 / 2 := by simp [a_out]
      have ha1 : a_out.1 i1 = 1 / (8 * L) + 1 / 2 := by simp [a_out, hi01.symm]
      rw [hv0, hv1, ha0, ha1]
      field_simp; ring
    have hvc : receiverPayoff μ uR g_c (pureStrat f_c) = -(1 / (32 * L ^ 2)) := by
      rw [receiverPayoff_pureStrat]
      have h1 : ∀ θ, expU (g_c (f_c θ)) (uR θ) = -(1 / (32 * L ^ 2)) := fun θ => by
        by_cases hθ : θ ∈ S₀
        · have hin : f_c θ ∈ E₀ := by
            simp only [f_c, dif_pos hθ]; exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).2
          simp only [g_c, if_pos hin, expU_dirac]; exact hpay_in θ hθ
        · have hout : f_c θ ∉ E₀ := by
            simp only [f_c, dif_neg hθ]; exact (Finset.mem_sdiff.mp (hsep_out θ hθ).choose_spec).2
          simp only [g_c, if_neg hout, expU_dirac]; exact hpay_out θ hθ
      simp_rw [h1, ← Finset.sum_mul, μ.sum_one, one_mul]
    refine V_PBE_lt_V_commit_of_gap (c := -(1 / (32 * L ^ 2))) (p := -(2 * μ_min * δ ^ 2))
      ?_ ⟨g_c, pureStrat f_c, hcommit, hvc.ge⟩ ?_
    · -- Show 1 / (32 * L^2) < 2 * μ_min * δ^2
      have h1 : 1 / (δ * μ_min) < L := by simp only [L]; linarith
      have h2 : 1 < L * (δ * μ_min) := by
        have := mul_lt_mul_of_pos_right h1 (mul_pos hδ_pos hμmin_pos)
        rwa [div_mul_cancel₀ _ (mul_pos hδ_pos hμmin_pos).ne'] at this
      have h3 : 1 < L ^ 2 * δ ^ 2 * μ_min ^ 2 := by nlinarith
      have h4 : μ_min ^ 2 ≤ μ_min := by nlinarith
      have h5 : 1 < L ^ 2 * δ ^ 2 * μ_min := by nlinarith [sq_nonneg (L * δ)]
      have hden : 0 < 32 * L ^ 2 := by positivity
      rw [neg_lt_neg_iff, div_lt_iff₀ hden]
      nlinarith
    · intro σ g β hpbe
      -- For EVERY message e, strict concavity of quadratic uR forces g e to be deterministic at E[v|e]!
      have hbr_det : ∀ e (h : Cube d → ℝ),
          let b := ∑ θ ∈ S₀, β e θ
          let a_bar : Cube d :=
            ⟨fun i => b * v_in.1 i + (1 - b) * v_out.1 i, fun i => by
              have hb0 : 0 ≤ b := Finset.sum_nonneg fun θ _ => hpbe.2.1.1 e θ
              have hb1 : b ≤ 1 := by
                rw [← hpbe.2.1.2.1 e]; exact Finset.sum_le_univ_sum_of_nonneg (hpbe.2.1.1 e)
              have h1 := v_in.2 i; have h2 := v_out.2 i
              exact ⟨by nlinarith [h1.1, h2.1], by nlinarith [h1.2, h2.2]⟩⟩
          expU (g e) h = h a_bar := by
        intro e h b a_bar
        have hb_compl : ∑ θ ∈ S₀c, β e θ = 1 - b := by
          have h1 := sum_add_sum_sdiff_univ S₀ (β e)
          linarith [hpbe.2.1.2.1 e]
        let eval_e : Cube d → ℝ := fun a => ∑ θ, β e θ * uR θ a
        have heval_eq : ∀ a : Cube d,
            eval_e a = eval_e a_bar - ∑ i, (a.1 i - a_bar.1 i) ^ 2 := fun a => by
          -- Algebra: for each coordinate i, b*(x - vi)^2 + (1-b)*(x - vo)^2 - (b*(ab - vi)^2 + (1-b)*(ab - vo)^2) = (x - ab)^2!
          have hsplit : ∀ a' : Cube d, eval_e a' =
              -(b * ∑ i, (a'.1 i - v_in.1 i) ^ 2 + (1 - b) * ∑ i, (a'.1 i - v_out.1 i) ^ 2) := fun a' => by
            unfold eval_e uR
            rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
            have h1 : ∑ θ ∈ S₀, β e θ * (-∑ i, (a'.1 i - (v θ).1 i) ^ 2) =
                -(b * ∑ i, (a'.1 i - v_in.1 i) ^ 2) := by
              rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun θ hθ => by simp [v, hθ]
            have h2 : ∑ θ ∈ S₀c, β e θ * (-∑ i, (a'.1 i - (v θ).1 i) ^ 2) =
                -((1 - b) * ∑ i, (a'.1 i - v_out.1 i) ^ 2) := by
              rw [← hb_compl, Finset.sum_mul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun θ hθ => by simp [v, (Finset.mem_sdiff.mp hθ).2]
            linarith
          rw [hsplit a, hsplit a_bar]
          have hcoord : ∑ i : Fin d, (a.1 i - a_bar.1 i) ^ 2 =
              (b * ∑ i, (a.1 i - v_in.1 i) ^ 2 + (1 - b) * ∑ i, (a.1 i - v_out.1 i) ^ 2) -
              (b * ∑ i, (a_bar.1 i - v_in.1 i) ^ 2 + (1 - b) * ∑ i, (a_bar.1 i - v_out.1 i) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            change (a.1 i - (b * v_in.1 i + (1 - b) * v_out.1 i)) ^ 2 = _
            ring
          linarith
        have hopt := hpbe.2.2.2 e (diracProb a_bar)
        have hlin : ∀ ν : ProbMeas (Cube d), ∑ θ, β e θ * expU ν (uR θ) = expU ν eval_e := fun ν =>
          expU_finset_sum_mul ν Finset.univ (β e) uR (fun θ _ => hint_uR v ν θ)
        rw [hlin (diracProb a_bar), hlin (g e), expU_dirac] at hopt
        have hint_ev : Integrable eval_e (g e).1 :=
          integrable_finset_sum' (g e) Finset.univ (fun θ a => β e θ * uR θ a)
            (fun θ _ => (hint_uR v (g e) θ).const_mul _)
        have hmax : ∀ a, eval_e a ≤ eval_e a_bar := fun a => by
          rw [heval_eq a]
          have : 0 ≤ ∑ i, (a.1 i - a_bar.1 i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
          linarith
        have huniq : ∀ a, a ≠ a_bar → eval_e a < eval_e a_bar := fun a hne => by
          rw [heval_eq a]
          have hex : ∃ i, a.1 i ≠ a_bar.1 i := by
            by_contra hno; push Not at hno
            exact hne (Subtype.ext (funext hno))
          obtain ⟨i, hi⟩ := hex
          have hpos : 0 < (a.1 i - a_bar.1 i) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
          have hsum_pos : 0 < ∑ j, (a.1 j - a_bar.1 j) ^ 2 :=
            lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun j => (a.1 j - a_bar.1 j) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i))
          linarith
        exact expU_eq_of_unique_max (g e) hint_ev hmax huniq hopt h
      -- Now apply Averaging Principle!
      obtain ⟨e_star, he_star_M, _, hβ_ge⟩ := averaging_principle hpbe hS₀_ne hM_eq
      obtain ⟨θ₁, hθ₁_not, hθ₁_M⟩ := hleak e_star he_star_M
      have huS_b : ∀ e, expU (g e) uS = (∑ θ ∈ S₀, β e θ) / (2 * L) := fun e => by
        rw [hbr_det e uS, huS_eq]
        have hvin0 : v_in.1 i0 = 1 / (4 * L) + 1 / 2 := by simp [v_in]
        have hvin1 : v_in.1 i1 = 1 / (4 * L) - 1 / 2 := by simp [v_in, hi01.symm]
        have hvout0 : v_out.1 i0 = -1 / 2 := by simp [v_out]
        have hvout1 : v_out.1 i1 = 1 / 2 := by simp [v_out, hi01.symm]
        dsimp only
        rw [hvin0, hvin1, hvout0, hvout1]
        have hL0 : L ≠ 0 := by linarith
        field_simp; ring
      have hθ₁_pay : ∀ e, 0 < σ θ₁ e → expU (g e) (uR θ₁) ≤ -(2 * δ ^ 2) := fun e hpos => by
        have hic := hpbe.1.2 θ₁ e hpos e_star hθ₁_M
        rw [huS_b e, huS_b e_star] at hic
        set b := ∑ θ ∈ S₀, β e θ
        have hb_ge_star : ∑ θ ∈ S₀, β e_star θ ≤ b := by
          have h2L : 0 < 2 * L := by linarith
          exact (div_le_div_iff_of_pos_right h2L).mp hic
        have hb_ge_δ : δ ≤ b := le_trans hβ_ge hb_ge_star
        rw [hbr_det e (uR θ₁)]
        unfold uR
        have hsub : ∀ i : Fin d, i ∉ ({i0, i1} : Finset (Fin d)) →
            (b * v_in.1 i + (1 - b) * v_out.1 i - (v θ₁).1 i) ^ 2 = 0 := fun i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [v, v_in, v_out, hθ₁_not, hi.1, hi.2]
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d))) (fun i _ hi => hsub i hi)]
        rw [Finset.sum_pair hi01]
        have hvin0 : v_in.1 i0 = 1 / (4 * L) + 1 / 2 := by simp [v_in]
        have hvin1 : v_in.1 i1 = 1 / (4 * L) - 1 / 2 := by simp [v_in, hi01.symm]
        have hvout0 : v_out.1 i0 = -1 / 2 := by simp [v_out]
        have hvout1 : v_out.1 i1 = 1 / 2 := by simp [v_out, hi01.symm]
        have hvθ0 : (v θ₁).1 i0 = -1 / 2 := by simp [v, v_out, hθ₁_not]
        have hvθ1 : (v θ₁).1 i1 = 1 / 2 := by simp [v, v_out, hθ₁_not, hi01.symm]
        rw [hvin0, hvin1, hvout0, hvout1, hvθ0, hvθ1]
        have hL0 : L ≠ 0 := by linarith
        have hsq : (b * (1 / (4 * L) + 1 / 2) + (1 - b) * (-1 / 2) - -1 / 2) ^ 2 +
            (b * (1 / (4 * L) - 1 / 2) + (1 - b) * (1 / 2) - 1 / 2) ^ 2 =
            b ^ 2 * (2 + 1 / (8 * L ^ 2)) := by
          field_simp; ring
        rw [hsq]
        have hpos_ex : 0 < 1 / (8 * L ^ 2) := by positivity
        have hb2 : δ ^ 2 ≤ b ^ 2 := by nlinarith
        nlinarith
      -- Every type has uR ≤ 0 everywhere, and θ₁ gets ≤ -2 δ^2!
      have huR_np : ∀ (θ : Θ) (e : E), expU (g e) (uR θ) ≤ 0 := fun θ e =>
        expU_le_const (g e) (hint_uR v (g e) θ) fun a =>
          neg_nonpos.mpr (Finset.sum_nonneg fun i _ => sq_nonneg _)
      unfold receiverPayoff
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ₁)]
      have hrest : ∑ θ ∈ Finset.univ.erase θ₁, μ.μ θ * ∑ e, σ θ e * expU (g e) (uR θ) ≤ 0 :=
        Finset.sum_nonpos fun θ _ =>
          mul_nonpos_of_nonneg_of_nonpos (μ.nonneg θ)
            (Finset.sum_nonpos fun e _ => mul_nonpos_of_nonneg_of_nonpos (hpbe.1.1.1 θ e) (huR_np θ e))
      have hθ₁_tot : ∑ e, σ θ₁ e * expU (g e) (uR θ₁) ≤ -(2 * δ ^ 2) := by
        calc ∑ e, σ θ₁ e * expU (g e) (uR θ₁)
            ≤ ∑ e, σ θ₁ e * (-(2 * δ ^ 2)) := by
              refine Finset.sum_le_sum fun e _ => ?_
              by_cases hpos : 0 < σ θ₁ e
              · exact mul_le_mul_of_nonneg_left (hθ₁_pay e hpos) hpos.le
              · have h0 : σ θ₁ e = 0 := le_antisymm (not_lt.mp hpos) (hpbe.1.1.1 θ₁ e)
                simp [h0]
          _ = -(2 * δ ^ 2) := by rw [← Finset.sum_mul, hpbe.1.1.2.1 θ₁, one_mul]
      have hμ1 := hμmin_le θ₁ hθ₁_not
      nlinarith
  refine ⟨⟨fun hall => ?_, hsuf⟩, ⟨?_, fun hCSI => ⟨uniformPrior Θ, hsuf hCSI (uniformPrior Θ)⟩⟩⟩
  · by_contra hnot
    obtain ⟨c, hc, v, hlt⟩ := hnec hnot (uniformPrior Θ)
    exact absurd (hall (uniformPrior Θ) c hc v) hlt.ne'
  · rintro ⟨μ, hμ⟩
    by_contra hnot
    obtain ⟨c, hc, v, hlt⟩ := hnec hnot μ
    exact absurd (hμ c hc v) hlt.ne'

/-! ### Regime II Class 4: `U_1D_SI_quasi` (`A = [0, 1]`, `uS a = a`, strictly monotone `uR`) -/

/-- The compact unit interval `[0, 1]`. -/
abbrev UnitInterval := Set.Icc (0 : ℝ) 1

instance : CompactSpace UnitInterval := isCompact_iff_compactSpace.mp isCompact_Icc
instance : Nonempty UnitInterval := ⟨⟨0, le_rfl, zero_le_one⟩⟩

/-- PBE upper bound helper for `U_1D_SI_quasi`. -/
private lemma theorem2_U_1D_SI_quasi_pbe_ub {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] {S : EvidenceStruct Θ E} {μ : FullSupportPrior Θ}
    {θ₀ : Θ} {S₀ : Finset Θ} (hS₀_ne : S₀.Nonempty)
    (hM_eq : ∀ θ ∈ S₀, S.M θ = S.M θ₀)
    (hleak : ∀ e ∈ S.M θ₀, ∃ θ₁, θ₁ ∉ S₀ ∧ e ∈ S.M θ₁)
    {μS₀ μ_min δ K₄ eps eta : ℝ}
    (hμS₀ : μS₀ = ∑ θ ∈ S₀, μ.μ θ)
    (hμS₀c : ∑ θ ∈ Finset.univ \ S₀, μ.μ θ = 1 - μS₀)
    (hμmin_le : ∀ θ, θ ∉ S₀ → μ_min ≤ μ.μ θ)
    (hδ : δ = μS₀ / ((S.M θ₀).card : ℝ)) (hδ_pos : 0 < δ)
    (hK₄_pos : 0 < K₄) (hδK : δ * K₄ = 4)
    (heps_pos : 0 < eps) (heps_le : eps ≤ 1 / 4)
    (heta_eq : eta = eps ^ 2)
    (g4 f4 : ℝ → ℝ)
    (hg4_def : g4 = fun x => K₄ * max (x / 2) ((1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (x - (1 - eta))))
    (hf4_def : f4 = fun x => min (1 - eps * x) (((1 - eps + eps ^ 2) / eps) * (1 - x)))
    (hg4_mono : StrictMono g4) (hf4_anti : StrictAnti f4)
    (hg4_1 : g4 1 = K₄) (hf4_0 : f4 0 = 1) (hf4_1 : f4 1 = 0)
    (hint_val : ∀ ν : ProbMeas UnitInterval, Integrable (fun a : UnitInterval => a.1) ν.1)
    (hint_uR : ∀ (ν : ProbMeas UnitInterval) (θ : Θ),
      Integrable (fun a : UnitInterval => if θ ∈ S₀ then g4 a.1 else f4 a.1) ν.1)
    {σ : Θ → E → ℝ} {g : E → ProbMeas UnitInterval} {β : E → Θ → ℝ}
    (hpbe : IsPBE S μ (fun _ (a : UnitInterval) => a.1)
      (fun θ (a : UnitInterval) => if θ ∈ S₀ then g4 a.1 else f4 a.1) σ g β) :
    receiverPayoff μ (fun θ (a : UnitInterval) => if θ ∈ S₀ then g4 a.1 else f4 a.1) g σ ≤
      μS₀ * K₄ + (1 - μS₀ - μ_min) := by
  let S₀c : Finset Θ := Finset.univ \ S₀
  let uR : Θ → UnitInterval → ℝ := fun θ a => if θ ∈ S₀ then g4 a.1 else f4 a.1
  let a1 : UnitInterval := ⟨1, zero_le_one, le_rfl⟩
  have heta_pos : 0 < eta := by rw [heta_eq]; exact sq_pos_of_pos heps_pos
  have heta_lt_eps : eta < eps := by rw [heta_eq]; nlinarith
  obtain ⟨e_star, he_star_M, _, hβ_ge'⟩ := averaging_principle hpbe hS₀_ne hM_eq
  have hβ_ge : δ ≤ ∑ θ ∈ S₀, β e_star θ := by rwa [hδ, hμS₀]
  obtain ⟨θ₁, hθ₁_not, hθ₁_M⟩ := hleak e_star he_star_M
  set b := ∑ θ ∈ S₀, β e_star θ
  have hb_le1 : b ≤ 1 := by
    rw [← hpbe.2.1.2.1 e_star]; exact Finset.sum_le_univ_sum_of_nonneg (hpbe.2.1.1 e_star)
  have hb_compl : ∑ θ ∈ S₀c, β e_star θ = 1 - b := by
    have h1 := sum_add_sum_sdiff_univ S₀ (β e_star)
    linarith [hpbe.2.1.2.1 e_star]
  let eval_star : UnitInterval → ℝ := fun a => ∑ θ, β e_star θ * uR θ a
  have hev_star : ∀ a : UnitInterval, eval_star a = b * g4 a.1 + (1 - b) * f4 a.1 := fun a => by
    unfold eval_star
    rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
    have h1 : ∑ θ ∈ S₀, β e_star θ * uR θ a = b * g4 a.1 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun θ hθ => by simp [uR, hθ]
    have h2 : ∑ θ ∈ S₀c, β e_star θ * uR θ a = (1 - b) * f4 a.1 := by
      rw [← hb_compl, Finset.sum_mul]
      exact Finset.sum_congr rfl fun θ hθ => by simp [uR, (Finset.mem_sdiff.mp hθ).2]
    linarith
  have hbK_ge4 : 4 ≤ b * K₄ := by
    have h2 : δ * K₄ ≤ b * K₄ := mul_le_mul_of_nonneg_right hβ_ge hK₄_pos.le
    linarith
  have huniq : ∀ a : UnitInterval, a ≠ a1 → eval_star a < eval_star a1 := fun a hne => by
    have ha_lt1 : a.1 < 1 := lt_of_le_of_ne a.2.2 (fun h => hne (Subtype.ext h))
    rw [hev_star a, hev_star a1]
    simp only [a1, hg4_1, hf4_1, mul_zero, add_zero]
    by_cases hcut : a.1 ≤ 1 - eta
    · have hg_le : g4 a.1 ≤ K₄ / 2 := by
        have h1 : g4 a.1 ≤ g4 (1 - eta) := hg4_mono.monotone hcut
        have h2 : g4 (1 - eta) = K₄ * ((1 - eta) / 2) := by
          rw [hg4_def]; simp only [sub_self, mul_zero, add_zero, max_self]
        have h3 : (1 - eta) / 2 ≤ 1 / 2 := by linarith
        have h4 : K₄ * ((1 - eta) / 2) ≤ K₄ * (1 / 2) := mul_le_mul_of_nonneg_left h3 hK₄_pos.le
        linarith
      have hf_le : f4 a.1 ≤ 1 := by rw [← hf4_0]; exact hf4_anti.antitone a.2.1
      have hb_nn : 0 ≤ b := le_trans hδ_pos.le hβ_ge
      have hbg : b * g4 a.1 ≤ b * (K₄ / 2) := mul_le_mul_of_nonneg_left hg_le hb_nn
      have hbf : (1 - b) * f4 a.1 ≤ 1 - b := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hf_le (sub_nonneg.mpr hb_le1)
      linarith
    · push Not at hcut
      have ha_gt_eps : 1 - eps < a.1 := by linarith
      have h2eta : 2 * eta ≠ 0 := by linarith
      have heps0 : eps ≠ 0 := heps_pos.ne'
      have hg_eq : g4 a.1 = K₄ * ((1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (a.1 - (1 - eta))) := by
        rw [hg4_def]; dsimp only; congr 1
        refine max_eq_right ?_
        have hdiff : ((1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (a.1 - (1 - eta))) - a.1 / 2 =
            (1 / (2 * eta)) * (a.1 - (1 - eta)) := by field_simp [h2eta]; ring
        have hpos : 0 ≤ (1 / (2 * eta)) * (a.1 - (1 - eta)) :=
          mul_nonneg (div_nonneg zero_le_one (by linarith)) (by linarith)
        linarith
      have hf_eq : f4 a.1 = ((1 - eps + eps ^ 2) / eps) * (1 - a.1) := by
        rw [hf4_def]; dsimp only
        refine min_eq_right ?_
        have hdiff : (1 - eps * a.1) - ((1 - eps + eps ^ 2) / eps) * (1 - a.1) =
            ((1 - eps) / eps) * (a.1 - (1 - eps)) := by field_simp [heps0]; ring
        have hpos : 0 ≤ ((1 - eps) / eps) * (a.1 - (1 - eps)) :=
          mul_nonneg (div_nonneg (by linarith) heps_pos.le) (by linarith)
        linarith
      rw [hg_eq, hf_eq]
      have hgap_g : K₄ - K₄ * ((1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (a.1 - (1 - eta))) =
          K₄ * ((1 + eta) / (2 * eta)) * (1 - a.1) := by field_simp [h2eta]; ring
      have h1a_pos : 0 < 1 - a.1 := sub_pos.mpr ha_lt1
      have hslope1 : 2 / eps < b * K₄ * ((1 + eta) / (2 * eta)) := by
        have h1 : 2 / eta ≤ b * K₄ * ((1 + eta) / (2 * eta)) := by
          have h2 : (1 : ℝ) / (2 * eta) ≤ (1 + eta) / (2 * eta) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
          have h3 : 4 * (1 / (2 * eta)) ≤ (b * K₄) * ((1 + eta) / (2 * eta)) :=
            mul_le_mul hbK_ge4 h2 (by positivity) (by linarith)
          have h4 : 4 * (1 / (2 * eta)) = 2 / eta := by field_simp [h2eta]; ring
          linarith
        have h2 : 2 / eps < 2 / eta := by
          rw [div_lt_div_iff₀ heps_pos heta_pos]; linarith
        linarith
      have hslope2 : (1 - b) * ((1 - eps + eps ^ 2) / eps) ≤ 1 / eps := by
        have h1 : (1 - eps + eps ^ 2) / eps ≤ 1 / eps :=
          div_le_div_of_nonneg_right (by nlinarith) heps_pos.le
        have h2 : (1 - b) * ((1 - eps + eps ^ 2) / eps) ≤ 1 * (1 / eps) :=
          mul_le_mul (by linarith [hδ_pos, hβ_ge]) h1 (div_nonneg (by nlinarith) heps_pos.le) zero_le_one
        linarith
      have hstrict_slope : (1 - b) * ((1 - eps + eps ^ 2) / eps) < b * K₄ * ((1 + eta) / (2 * eta)) := by
        have h12 : (1 : ℝ) / eps < 2 / eps := by
          rw [div_lt_div_iff₀ heps_pos heps_pos]; linarith
        linarith
      have hmul_gap := mul_lt_mul_of_pos_right hstrict_slope h1a_pos
      have hrew_b : b * K₄ - b * (K₄ * ((1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (a.1 - (1 - eta)))) =
          b * K₄ * ((1 + eta) / (2 * eta)) * (1 - a.1) := by
        calc b * K₄ - b * (K₄ * ((1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (a.1 - (1 - eta))))
            = b * (K₄ - K₄ * ((1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (a.1 - (1 - eta)))) := by ring
          _ = b * (K₄ * ((1 + eta) / (2 * eta)) * (1 - a.1)) := by rw [hgap_g]
          _ = b * K₄ * ((1 + eta) / (2 * eta)) * (1 - a.1) := by ring
      have hrew_f : (1 - b) * (((1 - eps + eps ^ 2) / eps) * (1 - a.1)) =
          (1 - b) * ((1 - eps + eps ^ 2) / eps) * (1 - a.1) := by ring
      linarith
  have hmax : ∀ a, eval_star a ≤ eval_star a1 := fun a => by
    by_cases ha : a = a1
    · rw [ha]
    · exact (huniq a ha).le
  have hstar_uS : expU (g e_star) (fun a : UnitInterval => a.1) = 1 := by
    have hopt := hpbe.2.2.2 e_star (diracProb a1)
    have hlin : ∀ ν : ProbMeas UnitInterval, ∑ θ, β e_star θ * expU ν (uR θ) = expU ν eval_star := fun ν =>
      expU_finset_sum_mul ν Finset.univ (β e_star) uR (fun θ _ => hint_uR ν θ)
    rw [hlin (diracProb a1), hlin (g e_star), expU_dirac] at hopt
    have hint_ev : Integrable eval_star (g e_star).1 :=
      integrable_finset_sum' (g e_star) Finset.univ (fun θ a => β e_star θ * uR θ a)
        (fun θ _ => (hint_uR (g e_star) θ).const_mul _)
    have hres := expU_eq_of_unique_max (g e_star) hint_ev hmax huniq hopt (fun a : UnitInterval => a.1)
    exact hres
  have hθ₁_pay : ∀ e, 0 < σ θ₁ e → expU (g e) (uR θ₁) = 0 := fun e hpos => by
    have hic := hpbe.1.2 θ₁ e hpos e_star hθ₁_M
    rw [hstar_uS] at hic
    have hmax1 : ∀ a : UnitInterval, a.1 ≤ a1.1 := fun a => a.2.2
    have huniq1 : ∀ a : UnitInterval, a ≠ a1 → a.1 < a1.1 := fun a ha =>
      lt_of_le_of_ne a.2.2 (fun h => ha (Subtype.ext h))
    have heq := expU_eq_of_unique_max (g e) (hint_val (g e)) hmax1 huniq1 (by simpa [a1] using hic) (uR θ₁)
    simpa [uR, hθ₁_not, a1, hf4_1] using heq
  have hθ₁_sum : ∑ e, σ θ₁ e * expU (g e) (uR θ₁) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases hpos : 0 < σ θ₁ e
    · rw [hθ₁_pay e hpos, mul_zero]
    · have h0 : σ θ₁ e = 0 := le_antisymm (not_lt.mp hpos) (hpbe.1.1.1 θ₁ e)
      simp [h0]
  have h_in_ub : ∀ θ ∈ S₀, ∑ e, σ θ e * expU (g e) (uR θ) ≤ K₄ := fun θ hθ => by
    calc ∑ e, σ θ e * expU (g e) (uR θ)
        ≤ ∑ e, σ θ e * K₄ := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hpbe.1.1.1 θ e)
          exact expU_le_const (g e) (hint_uR (g e) θ) fun a => by
            simp only [uR, if_pos hθ]; rw [← hg4_1]; exact hg4_mono.monotone a.2.2
      _ = K₄ := by rw [← Finset.sum_mul, hpbe.1.1.2.1 θ, one_mul]
  have h_out_ub : ∀ θ, θ ∉ S₀ → ∑ e, σ θ e * expU (g e) (uR θ) ≤ 1 := fun θ hθ => by
    calc ∑ e, σ θ e * expU (g e) (uR θ)
        ≤ ∑ e, σ θ e * 1 := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hpbe.1.1.1 θ e)
          exact expU_le_const (g e) (hint_uR (g e) θ) fun a => by
            simp only [uR, if_neg hθ]; rw [← hf4_0]; exact hf4_anti.antitone a.2.1
      _ = 1 := by rw [← Finset.sum_mul, hpbe.1.1.2.1 θ, one_mul]
  unfold receiverPayoff
  rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
  have hpart1 : ∑ θ ∈ S₀, μ.μ θ * ∑ e, σ θ e * expU (g e) (uR θ) ≤ μS₀ * K₄ := by
    rw [hμS₀, Finset.sum_mul]
    exact Finset.sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left (h_in_ub θ hθ) (μ.nonneg θ)
  have hθ₁_S₀c : θ₁ ∈ S₀c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hθ₁_not⟩
  have hpart2 : ∑ θ ∈ S₀c, μ.μ θ * ∑ e, σ θ e * expU (g e) (uR θ) ≤ 1 - μS₀ - μ_min := by
    rw [← Finset.add_sum_erase _ _ hθ₁_S₀c, hθ₁_sum, mul_zero, zero_add]
    have hsum_er : ∑ θ ∈ S₀c.erase θ₁, μ.μ θ = 1 - μS₀ - μ.μ θ₁ := by
      have := Finset.add_sum_erase S₀c μ.μ hθ₁_S₀c
      linarith
    calc ∑ θ ∈ S₀c.erase θ₁, μ.μ θ * ∑ e, σ θ e * expU (g e) (uR θ)
        ≤ ∑ θ ∈ S₀c.erase θ₁, μ.μ θ * 1 :=
          Finset.sum_le_sum fun θ hθ =>
            mul_le_mul_of_nonneg_left (h_out_ub θ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hθ)).2)
              (μ.nonneg θ)
      _ = 1 - μS₀ - μ.μ θ₁ := by rw [← Finset.sum_mul, hsum_er, mul_one]
      _ ≤ 1 - μS₀ - μ_min := by linarith [hμmin_le θ₁ hθ₁_not]
  linarith

/-- Necessity helper for `U_1D_SI_quasi`. -/
private lemma theorem2_U_1D_SI_quasi_nec {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] {S : EvidenceStruct Θ E} (hnot : ¬ S.SatisfiesCSI)
    (μ : FullSupportPrior Θ) :
    ∃ (uR : Θ → UnitInterval → ℝ),
      (∀ θ, Continuous (uR θ) ∧ (StrictMono (uR θ) ∨ StrictAnti (uR θ))) ∧
      V_PBE S μ (fun _ (a : UnitInterval) => a.1) uR <
      V_commit S μ (fun _ (a : UnitInterval) => a.1) uR := by
    obtain ⟨θ₀, S₀, E₀, _, hS₀_ne, hS₀_univ, _, _, _, hM_eq, hsep_in, hsep_out, hleak⟩ :=
      structural_obstruction S hnot
    let S₀c : Finset Θ := Finset.univ \ S₀
    have hS₀c_ne : S₀c.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hS₀_univ (Finset.Subset.antisymm (Finset.subset_univ _) hemp)
    set μS₀ := ∑ θ ∈ S₀, μ.μ θ
    have hμS₀_pos : 0 < μS₀ := Finset.sum_pos (fun θ _ => μ.pos θ) hS₀_ne
    have hμS₀c : ∑ θ ∈ S₀c, μ.μ θ = 1 - μS₀ := by
      have h1 := sum_add_sum_sdiff_univ S₀ μ.μ
      linarith [μ.sum_one]
    have hμS₀_lt1 : μS₀ < 1 := by
      have : 0 < ∑ θ ∈ S₀c, μ.μ θ := Finset.sum_pos (fun θ _ => μ.pos θ) hS₀c_ne
      linarith
    obtain ⟨θ_m, _, hθ_m_min⟩ := Finset.exists_min_image S₀c μ.μ hS₀c_ne
    set μ_min := μ.μ θ_m
    have hμmin_pos : 0 < μ_min := μ.pos θ_m
    have hμmin_le : ∀ θ, θ ∉ S₀ → μ_min ≤ μ.μ θ := fun θ hθ =>
      hθ_m_min θ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hθ⟩)
    set cardM : ℝ := ((S.M θ₀).card : ℝ)
    have hcard_pos : 0 < cardM := Nat.cast_pos.mpr (Finset.card_pos.mpr (S.nonempty_M θ₀))
    set δ := μS₀ / cardM
    have hδ_pos : 0 < δ := div_pos hμS₀_pos hcard_pos
    set K₄ := 4 / δ
    have hK₄_pos : 0 < K₄ := div_pos (by norm_num) hδ_pos
    set eps := min (1 / 4 : ℝ) (μ_min / (4 * cardM + 2))
    have heps_pos : 0 < eps := lt_min (by norm_num) (div_pos hμmin_pos (by linarith))
    have heps_le : eps ≤ 1 / 4 := min_le_left _ _
    have heps_le2 : eps ≤ μ_min / (4 * cardM + 2) := min_le_right _ _
    set eta := eps ^ 2
    have heta_pos : 0 < eta := sq_pos_of_pos heps_pos
    have heta_lt_eps : eta < eps := by simp only [eta]; nlinarith
    let g4 : ℝ → ℝ := fun x =>
      K₄ * max (x / 2) ((1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (x - (1 - eta)))
    let f4 : ℝ → ℝ := fun x =>
      min (1 - eps * x) (((1 - eps + eps ^ 2) / eps) * (1 - x))
    have hg4_cont : Continuous g4 :=
      continuous_const.mul ((continuous_id.div_const 2).max
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))))
    have hf4_cont : Continuous f4 :=
      (continuous_const.sub (continuous_const.mul continuous_id)).min
        (continuous_const.mul (continuous_const.sub continuous_id))
    have hg4_mono : StrictMono g4 := by
      intro x y hxy
      refine mul_lt_mul_of_pos_left ?_ hK₄_pos
      have h1 : x / 2 < y / 2 := by linarith
      have hslope : 0 < (1 + eta) / (2 * eta) := div_pos (by linarith) (by linarith)
      have h2 : (1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (x - (1 - eta)) <
          (1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (y - (1 - eta)) := by nlinarith
      exact max_lt_max h1 h2
    have hf4_anti : StrictAnti f4 := by
      intro x y hxy
      have h1 : 1 - eps * y < 1 - eps * x := by nlinarith
      have hslope : 0 < (1 - eps + eps ^ 2) / eps := div_pos (by nlinarith) heps_pos
      have h2 : ((1 - eps + eps ^ 2) / eps) * (1 - y) < ((1 - eps + eps ^ 2) / eps) * (1 - x) := by nlinarith
      exact min_lt_min h1 h2
    have hg4_0 : g4 0 = 0 := by
      simp only [g4, zero_div]
      have hle : (1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (0 - (1 - eta)) ≤ 0 := by
        have h2eta : 2 * eta ≠ 0 := by linarith
        have h1 : (1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (0 - (1 - eta)) =
            -(1 - eta) / (2 * eta) := by field_simp [h2eta]; ring
        rw [h1]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      rw [max_eq_left hle, mul_zero]
    have hg4_1 : g4 1 = K₄ := by
      simp only [g4]
      have h2eta : 2 * eta ≠ 0 := by linarith
      have h1 : (1 - eta) / 2 + ((1 + eta) / (2 * eta)) * (1 - (1 - eta)) = 1 := by
        field_simp [h2eta]; ring
      rw [h1, max_eq_right (by norm_num), mul_one]
    have hf4_0 : f4 0 = 1 := by
      simp only [f4, mul_zero, sub_zero, mul_one]
      have h1 : 1 ≤ (1 - eps + eps ^ 2) / eps := by
        rw [le_div_iff₀ heps_pos]; nlinarith
      exact min_eq_left h1
    have hf4_1 : f4 1 = 0 := by
      simp only [f4, sub_self, mul_zero, mul_one]
      exact min_eq_right (by linarith)
    have hf4_kink : f4 (1 - eps) = 1 - eps + eps ^ 2 := by
      simp only [f4]
      have heps0 : eps ≠ 0 := heps_pos.ne'
      have h1 : 1 - eps * (1 - eps) = 1 - eps + eps ^ 2 := by ring
      have h2 : ((1 - eps + eps ^ 2) / eps) * (1 - (1 - eps)) = 1 - eps + eps ^ 2 := by
        have hsub : 1 - (1 - eps) = eps := by ring
        rw [hsub, div_mul_cancel₀ _ heps0]
      rw [h1, h2, min_self]
    let uR : Θ → UnitInterval → ℝ := fun θ a => if θ ∈ S₀ then g4 a.1 else f4 a.1
    refine ⟨uR, fun θ => ?_, ?_⟩
    · by_cases hθ : θ ∈ S₀
      · refine ⟨by simp only [uR, if_pos hθ]; exact hg4_cont.comp continuous_subtype_val, Or.inl ?_⟩
        intro a b hab; simp only [uR, if_pos hθ]; exact hg4_mono hab
      · refine ⟨by simp only [uR, if_neg hθ]; exact hf4_cont.comp continuous_subtype_val, Or.inr ?_⟩
        intro a b hab; simp only [uR, if_neg hθ]; exact hf4_anti hab
    let a0 : UnitInterval := ⟨0, le_rfl, zero_le_one⟩
    let a1 : UnitInterval := ⟨1, zero_le_one, le_rfl⟩
    let am : UnitInterval := ⟨1 - eps, by linarith, by linarith⟩
    let g_c : E → ProbMeas UnitInterval := fun e =>
      if e ∈ E₀ then mixProb (1 - eps) (by linarith) (by linarith) (diracProb a1) (diracProb a0)
      else diracProb am
    let f_c : Θ → E := fun θ =>
      if hθ : θ ∈ S₀ then (hsep_in θ hθ).choose else (hsep_out θ hθ).choose
    have hf_c_mem : ∀ θ, f_c θ ∈ S.M θ := fun θ => by
      simp only [f_c]; split_ifs with hθ
      · exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).1
      · exact (Finset.mem_sdiff.mp (hsep_out θ hθ).choose_spec).1
    have hint_val : ∀ ν : ProbMeas UnitInterval, Integrable (fun a : UnitInterval => a.1) ν.1 := fun ν =>
      integrable_of_bounded_measurable ν measurable_subtype_coe (B := 1) fun a => by
        rw [abs_of_nonneg a.2.1]; exact a.2.2
    have hgc_uS : ∀ e, expU (g_c e) (fun a : UnitInterval => a.1) = 1 - eps := fun e => by
      simp only [g_c]; split_ifs
      · rw [expU_mixProb _ _ _ _ _ (hint_val _) (hint_val _), expU_dirac, expU_dirac]
        simp [a0, a1]
      · rw [expU_dirac]
    have hcommit : IsCommitProfile S (fun _ (a : UnitInterval) => a.1) g_c (pureStrat f_c) :=
      ⟨(isPureSenderStrategy_pureStrat S f_c hf_c_mem).1,
       fun θ e _ e' _ => by rw [hgc_uS e', hgc_uS e]⟩
    have hint_uR : ∀ (ν : ProbMeas UnitInterval) (θ : Θ), Integrable (uR θ) ν.1 := fun ν θ => by
      by_cases hθ : θ ∈ S₀
      · refine integrable_of_bounded_measurable ν (by simp only [uR, if_pos hθ]; exact (hg4_cont.comp continuous_subtype_val).measurable)
          (B := K₄) fun a => ?_
        simp only [uR, if_pos hθ]
        have hlo : 0 ≤ g4 a.1 := hg4_0 ▸ hg4_mono.monotone a.2.1
        have hhi : g4 a.1 ≤ K₄ := hg4_1 ▸ hg4_mono.monotone a.2.2
        rw [abs_of_nonneg hlo]; exact hhi
      · refine integrable_of_bounded_measurable ν (by simp only [uR, if_neg hθ]; exact (hf4_cont.comp continuous_subtype_val).measurable)
          (B := 1) fun a => ?_
        simp only [uR, if_neg hθ]
        have hlo : 0 ≤ f4 a.1 := hf4_1 ▸ hf4_anti.antitone a.2.2
        have hhi : f4 a.1 ≤ 1 := hf4_0 ▸ hf4_anti.antitone a.2.1
        rw [abs_of_nonneg hlo]; exact hhi
    have hvc : μS₀ * (1 - eps) * K₄ + (1 - μS₀) * (1 - eps) ≤
        receiverPayoff μ uR g_c (pureStrat f_c) := by
      rw [receiverPayoff_pureStrat, ← Finset.sum_sdiff (Finset.subset_univ S₀)]
      have h1 : ∑ θ ∈ S₀, μ.μ θ * expU (g_c (f_c θ)) (uR θ) = μS₀ * (1 - eps) * K₄ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        have hin : f_c θ ∈ E₀ := by
          simp only [f_c, dif_pos hθ]; exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).2
        simp only [g_c, if_pos hin]
        rw [expU_mixProb _ _ _ _ _ (hint_uR _ θ) (hint_uR _ θ), expU_dirac, expU_dirac]
        simp only [uR, if_pos hθ, a0, a1, hg4_0, hg4_1]
        ring
      have h2 : (1 - μS₀) * (1 - eps) ≤ ∑ θ ∈ S₀c, μ.μ θ * expU (g_c (f_c θ)) (uR θ) := by
        rw [← hμS₀c, Finset.sum_mul]
        refine Finset.sum_le_sum fun θ hθ => ?_
        have hnot_θ : θ ∉ S₀ := (Finset.mem_sdiff.mp hθ).2
        have hout : f_c θ ∉ E₀ := by
          simp only [f_c, dif_neg hnot_θ]; exact (Finset.mem_sdiff.mp (hsep_out θ hnot_θ).choose_spec).2
        simp only [g_c, if_neg hout, expU_dirac, uR, if_neg hnot_θ, am, hf4_kink]
        refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
        nlinarith [sq_nonneg eps]
      linarith
    refine V_PBE_lt_V_commit_of_gap (c := μS₀ * (1 - eps) * K₄ + (1 - μS₀) * (1 - eps))
      (p := μS₀ * K₄ + (1 - μS₀ - μ_min)) ?_ ⟨g_c, pureStrat f_c, hcommit, hvc⟩ ?_
    · have hμK : μS₀ * K₄ = 4 * cardM := by simp only [K₄, δ]; field_simp
      have heps_bnd : eps * (4 * cardM + 2) ≤ μ_min := (le_div_iff₀ (by linarith)).mp heps_le2
      have h1 : μS₀ * (1 - eps) * K₄ = 4 * cardM - eps * (4 * cardM) := by
        calc μS₀ * (1 - eps) * K₄ = (μS₀ * K₄) * (1 - eps) := by ring
          _ = 4 * cardM * (1 - eps) := by rw [hμK]
          _ = 4 * cardM - eps * (4 * cardM) := by ring
      have h2 : eps * (1 - μS₀) < eps * 2 := by nlinarith
      linarith
    · intro σ g β hpbe
      exact theorem2_U_1D_SI_quasi_pbe_ub hS₀_ne hM_eq hleak rfl hμS₀c hμmin_le
        (by simp only [δ, μS₀, cardM]) hδ_pos
        hK₄_pos (by simp only [K₄]; field_simp) heps_pos heps_le rfl g4 f4 rfl rfl
        hg4_mono hf4_anti hg4_1 hf4_0 hf4_1 hint_val hint_uR hpbe

/-- Exact iff characterization for `U_1D_SI_quasi`, with prior-quantifier invariance. -/
theorem theorem2_U_1D_SI_quasi {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) :
    ((∀ (μ : FullSupportPrior Θ) (uR : Θ → UnitInterval → ℝ),
      (∀ θ, Continuous (uR θ) ∧ (StrictMono (uR θ) ∨ StrictAnti (uR θ))) →
      V_commit S μ (fun _ (a : UnitInterval) => a.1) uR =
      V_PBE S μ (fun _ (a : UnitInterval) => a.1) uR) ↔ S.SatisfiesCSI) ∧
    ((∃ (μ : FullSupportPrior Θ), ∀ (uR : Θ → UnitInterval → ℝ),
      (∀ θ, Continuous (uR θ) ∧ (StrictMono (uR θ) ∨ StrictAnti (uR θ))) →
      V_commit S μ (fun _ (a : UnitInterval) => a.1) uR =
      V_PBE S μ (fun _ (a : UnitInterval) => a.1) uR) ↔ S.SatisfiesCSI) := by
  have hsuf : S.SatisfiesCSI → ∀ (μ : FullSupportPrior Θ) (uR : Θ → UnitInterval → ℝ),
      (∀ θ, Continuous (uR θ) ∧ (StrictMono (uR θ) ∨ StrictAnti (uR θ))) →
      V_commit S μ (fun _ (a : UnitInterval) => a.1) uR =
      V_PBE S μ (fun _ (a : UnitInterval) => a.1) uR := by
    intro hCSI μ uR huR
    refine sufficiency_CSI hCSI μ (fun _ (a : UnitInterval) => a.1) uR
      (fun θ => exists_det_max_probMeas (huR θ).1) (fun C _ => ?_)
      (fun a => a.1) (fun _ _ _ h => h)
    have hcont_C : Continuous (fun a : UnitInterval => ∑ θ ∈ C, μ.μ θ * uR θ a) :=
      continuous_finset_sum' C _ fun θ _ => continuous_const.mul (huR θ).1
    obtain ⟨a₀, ha₀⟩ := exists_det_max_probMeas hcont_C
    refine ⟨a₀, fun ν => ?_⟩
    have hint : ∀ θ, Integrable (uR θ) ν.1 := fun θ => by
      obtain ⟨x1, _, hx1⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (huR θ).1.continuousOn
      obtain ⟨x2, _, hx2⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (huR θ).1.continuousOn
      refine integrable_of_bounded_measurable ν (huR θ).1.measurable (B := max |uR θ x1| |uR θ x2|) fun a => ?_
      have h1 : uR θ x1 ≤ uR θ a := hx1 (Set.mem_univ a)
      have h2 : uR θ a ≤ uR θ x2 := hx2 (Set.mem_univ a)
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (uR θ x1)]),
             le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
    have hlin : ∑ θ ∈ C, μ.μ θ * expU ν (uR θ) = expU ν (fun a => ∑ θ ∈ C, μ.μ θ * uR θ a) :=
      expU_finset_sum_mul ν C μ.μ uR (fun θ _ => hint θ)
    rw [hlin]; exact ha₀ ν
  refine ⟨⟨fun hall => ?_, hsuf⟩, ⟨?_, fun hCSI => ⟨uniformPrior Θ, hsuf hCSI (uniformPrior Θ)⟩⟩⟩
  · by_contra hnot
    obtain ⟨uR, huR, hlt⟩ := theorem2_U_1D_SI_quasi_nec hnot (uniformPrior Θ)
    exact absurd (hall (uniformPrior Θ) uR huR) hlt.ne'
  · rintro ⟨μ, hμ⟩
    by_contra hnot
    obtain ⟨uR, huR, hlt⟩ := theorem2_U_1D_SI_quasi_nec hnot μ
    exact absurd (hμ uR huR) hlt.ne'

/-! ### Regime II Class 5: `U_1D_SD_mon` (`A = [0, 1]`, strictly increasing concave `uS`, concave `uR`) -/

/-- Exact iff characterization for `U_1D_SD_mon`, with prior-quantifier invariance. -/
theorem theorem2_U_1D_SD_mon {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) :
    ((∀ (μ : FullSupportPrior Θ) (uS uR : Θ → ℝ → ℝ),
      (∀ θ, ContinuousOn (uS θ) (Set.Icc 0 1) ∧ StrictMonoOn (uS θ) (Set.Icc 0 1) ∧
            ConcaveOn ℝ (Set.Icc 0 1) (uS θ)) →
      (∀ θ, ContinuousOn (uR θ) (Set.Icc 0 1) ∧ ConcaveOn ℝ (Set.Icc 0 1) (uR θ)) →
      V_commit S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1) =
      V_PBE S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1)) ↔
      S.SatisfiesCSI) ∧
    ((∃ (μ : FullSupportPrior Θ), ∀ (uS uR : Θ → ℝ → ℝ),
      (∀ θ, ContinuousOn (uS θ) (Set.Icc 0 1) ∧ StrictMonoOn (uS θ) (Set.Icc 0 1) ∧
            ConcaveOn ℝ (Set.Icc 0 1) (uS θ)) →
      (∀ θ, ContinuousOn (uR θ) (Set.Icc 0 1) ∧ ConcaveOn ℝ (Set.Icc 0 1) (uR θ)) →
      V_commit S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1) =
      V_PBE S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1)) ↔
      S.SatisfiesCSI) := by
  have hsuf : S.SatisfiesCSI → ∀ (μ : FullSupportPrior Θ) (uS uR : Θ → ℝ → ℝ),
      (∀ θ, ContinuousOn (uS θ) (Set.Icc 0 1) ∧ StrictMonoOn (uS θ) (Set.Icc 0 1) ∧
            ConcaveOn ℝ (Set.Icc 0 1) (uS θ)) →
      (∀ θ, ContinuousOn (uR θ) (Set.Icc 0 1) ∧ ConcaveOn ℝ (Set.Icc 0 1) (uR θ)) →
      V_commit S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1) =
      V_PBE S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1) := by
    intro hCSI μ uS uR huS huR
    have hcont_uR : ∀ θ, Continuous (fun a : UnitInterval => uR θ a.1) := fun θ =>
      (huR θ).1.comp_continuous continuous_subtype_val (fun a => a.2)
    refine sufficiency_CSI hCSI μ (fun θ (a : UnitInterval) => uS θ a.1)
      (fun θ (a : UnitInterval) => uR θ a.1)
      (fun θ => exists_det_max_probMeas (hcont_uR θ)) (fun C _ => ?_)
      (fun a => a.1) (fun θ a₁ a₂ hle => (huS θ).2.1.monotoneOn a₁.2 a₂.2 hle)
    have hcont_C : Continuous (fun a : UnitInterval => ∑ θ ∈ C, μ.μ θ * uR θ a.1) :=
      continuous_finset_sum' C _ fun θ _ => continuous_const.mul (hcont_uR θ)
    obtain ⟨a₀, ha₀⟩ := exists_det_max_probMeas hcont_C
    refine ⟨a₀, fun ν => ?_⟩
    have hint : ∀ θ, Integrable (fun a : UnitInterval => uR θ a.1) ν.1 := fun θ => by
      obtain ⟨x1, _, hx1⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hcont_uR θ).continuousOn
      obtain ⟨x2, _, hx2⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hcont_uR θ).continuousOn
      refine integrable_of_bounded_measurable ν (hcont_uR θ).measurable (B := max |uR θ x1.1| |uR θ x2.1|) fun a => ?_
      have h1 : uR θ x1.1 ≤ uR θ a.1 := hx1 (Set.mem_univ a)
      have h2 : uR θ a.1 ≤ uR θ x2.1 := hx2 (Set.mem_univ a)
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (uR θ x1.1)]),
             le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))⟩
    have hlin : ∑ θ ∈ C, μ.μ θ * expU ν (fun a : UnitInterval => uR θ a.1) =
        expU ν (fun a => ∑ θ ∈ C, μ.μ θ * uR θ a.1) :=
      expU_finset_sum_mul ν C μ.μ (fun θ a => uR θ a.1) (fun θ _ => hint θ)
    rw [hlin]; exact ha₀ ν
  have hnec : ¬ S.SatisfiesCSI → ∀ (μ : FullSupportPrior Θ),
      ∃ (uS uR : Θ → ℝ → ℝ),
        (∀ θ, ContinuousOn (uS θ) (Set.Icc 0 1) ∧ StrictMonoOn (uS θ) (Set.Icc 0 1) ∧
              ConcaveOn ℝ (Set.Icc 0 1) (uS θ)) ∧
        (∀ θ, ContinuousOn (uR θ) (Set.Icc 0 1) ∧ ConcaveOn ℝ (Set.Icc 0 1) (uR θ)) ∧
        V_PBE S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1) <
        V_commit S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1) := by
    intro hnot μ
    obtain ⟨θ₀, S₀, E₀, _, hS₀_ne, hS₀_univ, _, _, _, hM_eq, hsep_in, hsep_out, hleak⟩ :=
      structural_obstruction S hnot
    let S₀c : Finset Θ := Finset.univ \ S₀
    have hS₀c_ne : S₀c.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hS₀_univ (Finset.Subset.antisymm (Finset.subset_univ _) hemp)
    set μS₀ := ∑ θ ∈ S₀, μ.μ θ
    have hμS₀_pos : 0 < μS₀ := Finset.sum_pos (fun θ _ => μ.pos θ) hS₀_ne
    have hμS₀c : ∑ θ ∈ S₀c, μ.μ θ = 1 - μS₀ := by
      have h1 := sum_add_sum_sdiff_univ S₀ μ.μ
      linarith [μ.sum_one]
    have hμS₀_lt1 : μS₀ < 1 := by
      have : 0 < ∑ θ ∈ S₀c, μ.μ θ := Finset.sum_pos (fun θ _ => μ.pos θ) hS₀c_ne
      linarith
    obtain ⟨θ_m, _, hθ_m_min⟩ := Finset.exists_min_image S₀c μ.μ hS₀c_ne
    set μ_min := μ.μ θ_m
    have hμmin_pos : 0 < μ_min := μ.pos θ_m
    have hμmin_le1 : μ_min ≤ 1 := μ.le_one θ_m
    have hμmin_le : ∀ θ, θ ∉ S₀ → μ_min ≤ μ.μ θ := fun θ hθ =>
      hθ_m_min θ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hθ⟩)
    set cardM : ℝ := ((S.M θ₀).card : ℝ)
    have hcard_pos : 0 < cardM := Nat.cast_pos.mpr (Finset.card_pos.mpr (S.nonempty_M θ₀))
    have hcard_ge1 : 1 ≤ cardM := by
      have hnat : (1 : ℕ) ≤ (S.M θ₀).card := Finset.card_pos.mpr (S.nonempty_M θ₀)
      show (1 : ℝ) ≤ ((S.M θ₀).card : ℝ)
      exact_mod_cast hnat
    set δ := μS₀ / cardM
    have hδ_pos : 0 < δ := div_pos hμS₀_pos hcard_pos
    set K₅ := 2 / δ
    have hK₅_pos : 0 < K₅ := div_pos two_pos hδ_pos
    have hμK₅ : μS₀ * K₅ = 2 * cardM := by simp only [K₅, δ]; field_simp
    set p := 1 - μ_min / (8 * cardM)
    have hp_pos : 0 < p := by
      have : μ_min / (8 * cardM) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hp_lt1 : p < 1 := by
      have : 0 < μ_min / (8 * cardM) := div_pos hμmin_pos (by linarith)
      linarith
    set x := min (p / 2) (μ_min / 4)
    have hx_pos : 0 < x := lt_min (by linarith) (by linarith)
    have hx_lt_p : x < p := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hx_lt1 : x < 1 := lt_trans hx_lt_p hp_lt1
    have hx_le_m : x ≤ μ_min / 4 := min_le_right _ _
    -- Define piecewise-linear strictly increasing concave uS_out(a) = min ((p/x) * a) (p + ((1-p)/(1-x)) * (a - x))!
    let uS_out : ℝ → ℝ := fun a => min ((p / x) * a) (p + ((1 - p) / (1 - x)) * (a - x))
    let uS : Θ → ℝ → ℝ := fun θ a => if θ ∈ S₀ then a else uS_out a
    let uR : Θ → ℝ → ℝ := fun θ a => if θ ∈ S₀ then K₅ * a else -(a ^ 2)
    have huSout_cont : Continuous uS_out :=
      (continuous_const.mul continuous_id).min
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    have huSout_mono : StrictMono uS_out := fun a b hab => by
      have h1 : (p / x) * a < (p / x) * b := mul_lt_mul_of_pos_left hab (div_pos hp_pos hx_pos)
      have h2 : p + ((1 - p) / (1 - x)) * (a - x) < p + ((1 - p) / (1 - x)) * (b - x) := by
        have hs : 0 < (1 - p) / (1 - x) := div_pos (by linarith) (by linarith)
        nlinarith
      exact min_lt_min h1 h2
    have huSout_conc : ConcaveOn ℝ (Set.Icc 0 1) uS_out := by
      refine ⟨convex_Icc 0 1, fun a _ b _ t s ht hs hts => ?_⟩
      simp only [smul_eq_mul, uS_out]
      have h1 : t * min ((p / x) * a) (p + (1 - p) / (1 - x) * (a - x)) +
          s * min ((p / x) * b) (p + (1 - p) / (1 - x) * (b - x)) ≤
          (p / x) * (t * a + s * b) := by
        have ha := mul_le_mul_of_nonneg_left
          (min_le_left ((p / x) * a) (p + (1 - p) / (1 - x) * (a - x))) ht
        have hb := mul_le_mul_of_nonneg_left
          (min_le_left ((p / x) * b) (p + (1 - p) / (1 - x) * (b - x))) hs
        linarith
      have h2 : t * min ((p / x) * a) (p + (1 - p) / (1 - x) * (a - x)) +
          s * min ((p / x) * b) (p + (1 - p) / (1 - x) * (b - x)) ≤
          p + (1 - p) / (1 - x) * (t * a + s * b - x) := by
        have ha := mul_le_mul_of_nonneg_left
          (min_le_right ((p / x) * a) (p + (1 - p) / (1 - x) * (a - x))) ht
        have hb := mul_le_mul_of_nonneg_left
          (min_le_right ((p / x) * b) (p + (1 - p) / (1 - x) * (b - x))) hs
        have hlin : t * (p + (1 - p) / (1 - x) * (a - x)) + s * (p + (1 - p) / (1 - x) * (b - x)) =
            p + (1 - p) / (1 - x) * (t * a + s * b - x) := by
          linear_combination (p - (1 - p) / (1 - x) * x) * hts
        linarith
      exact le_min h1 h2
    have huSout_0 : uS_out 0 = 0 := by
      simp only [uS_out, mul_zero]
      refine min_eq_left ?_
      have h1 : p + (1 - p) / (1 - x) * (0 - x) = (p - x) / (1 - x) := by field_simp; ring
      rw [h1]; exact div_nonneg (by linarith) (by linarith)
    have huSout_1 : uS_out 1 = 1 := by
      simp only [uS_out, mul_one]
      have h1 : p + (1 - p) / (1 - x) * (1 - x) = 1 := by field_simp; ring
      rw [h1]
      refine min_eq_right ?_
      exact (one_le_div hx_pos).mpr hx_lt_p.le
    have huSout_x : uS_out x = p := by
      simp only [uS_out, sub_self, mul_zero, add_zero]
      rw [div_mul_cancel₀ _ hx_pos.ne', min_self]
    refine ⟨uS, uR, fun θ => ?_, fun θ => ?_, ?_⟩
    · by_cases hθ : θ ∈ S₀
      · simp only [uS, if_pos hθ]
        exact ⟨continuousOn_id, strictMonoOn_id, concaveOn_id (convex_Icc 0 1)⟩
      · simp only [uS, if_neg hθ]
        exact ⟨huSout_cont.continuousOn, huSout_mono.strictMonoOn _, huSout_conc⟩
    · by_cases hθ : θ ∈ S₀
      · simp only [uR, if_pos hθ]
        refine ⟨(continuous_const.mul continuous_id).continuousOn, ⟨convex_Icc 0 1, fun a _ b _ t s _ _ _ => ?_⟩⟩
        simp only [smul_eq_mul]; linarith
      · simp only [uR, if_neg hθ]
        refine ⟨(continuous_id.pow 2).neg.continuousOn, ⟨convex_Icc 0 1, fun a _ b _ t s ht hs hts => ?_⟩⟩
        simp only [smul_eq_mul]
        have hsq : (t * a ^ 2 + s * b ^ 2) - (t * a + s * b) ^ 2 = t * s * (a - b) ^ 2 := by
          have ht' : t = 1 - s := by linarith
          rw [ht']; ring
        have hnn : 0 ≤ t * s * (a - b) ^ 2 := mul_nonneg (mul_nonneg ht hs) (sq_nonneg _)
        linarith
    -- Commitment: p * δ_1 + (1 - p) * δ_0 on E₀, δ_x outside E₀!
    let a0 : UnitInterval := ⟨0, le_rfl, zero_le_one⟩
    let a1 : UnitInterval := ⟨1, zero_le_one, le_rfl⟩
    let ax : UnitInterval := ⟨x, hx_pos.le, hx_lt1.le⟩
    let g_c : E → ProbMeas UnitInterval := fun e =>
      if e ∈ E₀ then mixProb p hp_pos.le hp_lt1.le (diracProb a1) (diracProb a0)
      else diracProb ax
    let f_c : Θ → E := fun θ =>
      if hθ : θ ∈ S₀ then (hsep_in θ hθ).choose else (hsep_out θ hθ).choose
    have hf_c_mem : ∀ θ, f_c θ ∈ S.M θ := fun θ => by
      simp only [f_c]; split_ifs with hθ
      · exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).1
      · exact (Finset.mem_sdiff.mp (hsep_out θ hθ).choose_spec).1
    have hint_uS : ∀ (ν : ProbMeas UnitInterval) (θ : Θ),
        Integrable (fun a : UnitInterval => uS θ a.1) ν.1 := fun ν θ => by
      by_cases hθ : θ ∈ S₀
      · refine integrable_of_bounded_measurable ν (by simp only [uS, if_pos hθ]; exact measurable_subtype_coe)
          (B := 1) fun a => by simp only [uS, if_pos hθ, abs_of_nonneg a.2.1]; exact a.2.2
      · refine integrable_of_bounded_measurable ν (by simp only [uS, if_neg hθ]; exact (huSout_cont.comp continuous_subtype_val).measurable)
          (B := 1) fun a => by
            simp only [uS, if_neg hθ]
            have h0 : 0 ≤ uS_out a.1 := huSout_0 ▸ huSout_mono.monotone a.2.1
            have h1 : uS_out a.1 ≤ 1 := huSout_1 ▸ huSout_mono.monotone a.2.2
            rw [abs_of_nonneg h0]; exact h1
    have hint_uR : ∀ (ν : ProbMeas UnitInterval) (θ : Θ),
        Integrable (fun a : UnitInterval => uR θ a.1) ν.1 := fun ν θ => by
      by_cases hθ : θ ∈ S₀
      · refine integrable_of_bounded_measurable ν
          (by simp only [uR, if_pos hθ]; exact (continuous_const.mul continuous_subtype_val).measurable)
          (B := K₅) fun a => by
            simp only [uR, if_pos hθ]
            rw [abs_of_nonneg (mul_nonneg hK₅_pos.le a.2.1)]
            nlinarith [a.2.2]
      · refine integrable_of_bounded_measurable ν
          (by simp only [uR, if_neg hθ]; exact ((continuous_subtype_val.pow 2).neg).measurable)
          (B := 1) fun a => by
            simp only [uR, if_neg hθ, abs_neg, abs_of_nonneg (sq_nonneg a.1)]
            nlinarith [a.2.1, a.2.2]
    have hcommit : IsCommitProfile S (fun θ (a : UnitInterval) => uS θ a.1) g_c (pureStrat f_c) := by
      refine ⟨(isPureSenderStrategy_pureStrat S f_c hf_c_mem).1, fun θ e hpos e' _ => ?_⟩
      have hfe : e = f_c θ := by
        by_contra hne
        have h0 : pureStrat f_c θ e = 0 := by simp [pureStrat, hne]
        linarith
      subst hfe
      by_cases hθ : θ ∈ S₀
      · have hin : f_c θ ∈ E₀ := by
          simp only [f_c, dif_pos hθ]; exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).2
        have hlhs : expU (g_c (f_c θ)) (fun a : UnitInterval => uS θ a.1) = p := by
          simp only [g_c, if_pos hin]
          rw [expU_mixProb _ _ _ _ _ (hint_uS _ θ) (hint_uS _ θ), expU_dirac, expU_dirac]
          simp [uS, hθ, a0, a1]
        rw [hlhs]
        simp only [g_c]; split_ifs
        · rw [expU_mixProb _ _ _ _ _ (hint_uS _ θ) (hint_uS _ θ), expU_dirac, expU_dirac]
          simp [uS, hθ, a0, a1]
        · rw [expU_dirac]; simp [uS, hθ, ax, hx_lt_p.le]
      · have hval : ∀ e'', expU (g_c e'') (fun a : UnitInterval => uS θ a.1) = p := fun e'' => by
          simp only [g_c]; split_ifs
          · rw [expU_mixProb _ _ _ _ _ (hint_uS _ θ) (hint_uS _ θ), expU_dirac, expU_dirac]
            simp [uS, hθ, a0, a1, huSout_0, huSout_1]
          · rw [expU_dirac]; simp [uS, hθ, ax, huSout_x]
        rw [hval e', hval (f_c θ)]
    have hvc : μS₀ * K₅ - μ_min / 2 ≤
        receiverPayoff μ (fun θ (a : UnitInterval) => uR θ a.1) g_c (pureStrat f_c) := by
      rw [receiverPayoff_pureStrat, ← Finset.sum_sdiff (Finset.subset_univ S₀)]
      have h1 : ∑ θ ∈ S₀, μ.μ θ * expU (g_c (f_c θ)) (fun a : UnitInterval => uR θ a.1) =
          μS₀ * K₅ * p := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        have hin : f_c θ ∈ E₀ := by
          simp only [f_c, dif_pos hθ]; exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).2
        simp only [g_c, if_pos hin]
        rw [expU_mixProb _ _ _ _ _ (hint_uR _ θ) (hint_uR _ θ), expU_dirac, expU_dirac]
        simp only [uR, if_pos hθ, a0, a1]
        ring
      have h2 : ∑ θ ∈ S₀c, μ.μ θ * expU (g_c (f_c θ)) (fun a : UnitInterval => uR θ a.1) =
          -(1 - μS₀) * x ^ 2 := by
        have : -(1 - μS₀) * x ^ 2 = (1 - μS₀) * (-(x ^ 2)) := by ring
        rw [this, ← hμS₀c, Finset.sum_mul]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        have hnot_θ : θ ∉ S₀ := (Finset.mem_sdiff.mp hθ).2
        have hout : f_c θ ∉ E₀ := by
          simp only [f_c, dif_neg hnot_θ]; exact (Finset.mem_sdiff.mp (hsep_out θ hnot_θ).choose_spec).2
        simp [g_c, hout, expU_dirac, uR, hnot_θ, ax]
      have hμK₅p : μS₀ * K₅ * p = μS₀ * K₅ - μ_min / 4 := by
        have h1' : μS₀ * K₅ * (μ_min / (8 * cardM)) = μ_min / 4 := by
          rw [hμK₅]; field_simp; ring
        simp only [p]; linarith
      have hx2 : (1 - μS₀) * x ^ 2 ≤ μ_min / 4 := by
        have hx_le1 : x ≤ 1 := hx_lt1.le
        have hx_sq : x ^ 2 ≤ x := by nlinarith
        nlinarith
      linarith
    refine V_PBE_lt_V_commit_of_gap (c := μS₀ * K₅ - μ_min / 2) (p := μS₀ * K₅ - μ_min)
      (by linarith) ⟨g_c, pureStrat f_c, hcommit, hvc⟩ ?_
    intro σ g β hpbe
    obtain ⟨e_star, he_star_M, _, hβ_ge⟩ := averaging_principle hpbe hS₀_ne hM_eq
    obtain ⟨θ₁, hθ₁_not, hθ₁_M⟩ := hleak e_star he_star_M
    set b := ∑ θ ∈ S₀, β e_star θ
    have hb_le1 : b ≤ 1 := by
      rw [← hpbe.2.1.2.1 e_star]; exact Finset.sum_le_univ_sum_of_nonneg (hpbe.2.1.1 e_star)
    have hb_compl : ∑ θ ∈ S₀c, β e_star θ = 1 - b := by
      have h1 := sum_add_sum_sdiff_univ S₀ (β e_star)
      linarith [hpbe.2.1.2.1 e_star]
    let eval_star : UnitInterval → ℝ := fun a => ∑ θ, β e_star θ * uR θ a.1
    have hev_star : ∀ a : UnitInterval, eval_star a = b * K₅ * a.1 - (1 - b) * a.1 ^ 2 := fun a => by
      unfold eval_star
      rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
      have h1 : ∑ θ ∈ S₀, β e_star θ * uR θ a.1 = b * (K₅ * a.1) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun θ hθ => by simp [uR, hθ]
      have h2 : ∑ θ ∈ S₀c, β e_star θ * uR θ a.1 = (1 - b) * (-(a.1 ^ 2)) := by
        rw [← hb_compl, Finset.sum_mul]
        exact Finset.sum_congr rfl fun θ hθ => by simp [uR, (Finset.mem_sdiff.mp hθ).2]
      linarith
    have hbK_ge2 : 2 ≤ b * K₅ := by
      have h1 : δ * K₅ = 2 := by simp only [K₅]; field_simp
      have h2 : δ * K₅ ≤ b * K₅ := mul_le_mul_of_nonneg_right hβ_ge hK₅_pos.le
      linarith
    have huniq : ∀ a : UnitInterval, a ≠ a1 → eval_star a < eval_star a1 := fun a hne => by
      have ha_lt1 : a.1 < 1 := lt_of_le_of_ne a.2.2 (fun h => hne (Subtype.ext h))
      rw [hev_star a, hev_star a1]
      simp only [a1, mul_one, one_pow]
      have hdiff : (b * K₅ - (1 - b)) - (b * K₅ * a.1 - (1 - b) * a.1 ^ 2) =
          (1 - a.1) * (b * K₅ - (1 - b) * (1 + a.1)) := by ring
      have hpos1 : 0 < 1 - a.1 := sub_pos.mpr ha_lt1
      have hpos2 : 0 < b * K₅ - (1 - b) * (1 + a.1) := by
        have : 0 < b := lt_of_lt_of_le hδ_pos hβ_ge
        nlinarith [a.2.1, a.2.2]
      nlinarith
    have hmax : ∀ a, eval_star a ≤ eval_star a1 := fun a => by
      by_cases ha : a = a1; rw [ha]; exact (huniq a ha).le
    have hstar_uS : expU (g e_star) (fun a : UnitInterval => uS θ₁ a.1) = 1 := by
      have hopt := hpbe.2.2.2 e_star (diracProb a1)
      have hlin : ∀ ν : ProbMeas UnitInterval,
          ∑ θ, β e_star θ * expU ν (fun a : UnitInterval => uR θ a.1) = expU ν eval_star := fun ν =>
        expU_finset_sum_mul ν Finset.univ (β e_star) (fun θ a => uR θ a.1) (fun θ _ => hint_uR ν θ)
      rw [hlin (diracProb a1), hlin (g e_star), expU_dirac] at hopt
      have hint_ev : Integrable eval_star (g e_star).1 :=
        integrable_finset_sum' (g e_star) Finset.univ (fun θ a => β e_star θ * uR θ a.1)
          (fun θ _ => (hint_uR (g e_star) θ).const_mul _)
      have := expU_eq_of_unique_max (g e_star) hint_ev hmax huniq hopt (fun a : UnitInterval => uS θ₁ a.1)
      simpa [uS, hθ₁_not, a1, huSout_1] using this
    have hθ₁_pay : ∀ e, 0 < σ θ₁ e → expU (g e) (fun a : UnitInterval => uR θ₁ a.1) = -1 := fun e hpos => by
      have hic := hpbe.1.2 θ₁ e hpos e_star hθ₁_M
      rw [hstar_uS] at hic
      have hmax1 : ∀ a : UnitInterval, uS θ₁ a.1 ≤ uS θ₁ a1.1 := fun a => by
        simp only [uS, if_neg hθ₁_not, a1]; exact huSout_mono.monotone a.2.2
      have huniq1 : ∀ a : UnitInterval, a ≠ a1 → uS θ₁ a.1 < uS θ₁ a1.1 := fun a ha => by
        simp only [uS, if_neg hθ₁_not, a1]
        exact huSout_mono (lt_of_le_of_ne a.2.2 (fun h => ha (Subtype.ext h)))
      have heq := expU_eq_of_unique_max (g e) (hint_uS (g e) θ₁) hmax1 huniq1
        (by simpa [uS, hθ₁_not, a1, huSout_1] using hic) (fun a : UnitInterval => uR θ₁ a.1)
      simpa [uR, hθ₁_not, a1] using heq
    have hθ₁_sum : ∑ e, σ θ₁ e * expU (g e) (fun a : UnitInterval => uR θ₁ a.1) = -1 := by
      have h1 : ∑ e, σ θ₁ e * expU (g e) (fun a : UnitInterval => uR θ₁ a.1) = ∑ e, σ θ₁ e * (-1) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hpos : 0 < σ θ₁ e
        · rw [hθ₁_pay e hpos]
        · have h0 : σ θ₁ e = 0 := le_antisymm (not_lt.mp hpos) (hpbe.1.1.1 θ₁ e)
          simp [h0]
      rw [h1, ← Finset.sum_mul, hpbe.1.1.2.1 θ₁, one_mul]
    have h_in_ub : ∀ θ ∈ S₀, ∑ e, σ θ e * expU (g e) (fun a : UnitInterval => uR θ a.1) ≤ K₅ := fun θ hθ => by
      calc ∑ e, σ θ e * expU (g e) (fun a : UnitInterval => uR θ a.1)
          ≤ ∑ e, σ θ e * K₅ := by
            refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hpbe.1.1.1 θ e)
            exact expU_le_const (g e) (hint_uR (g e) θ) fun a => by
              simp only [uR, if_pos hθ]; nlinarith [a.2.2]
        _ = K₅ := by rw [← Finset.sum_mul, hpbe.1.1.2.1 θ, one_mul]
    have h_out_ub : ∀ θ, θ ∉ S₀ → ∑ e, σ θ e * expU (g e) (fun a : UnitInterval => uR θ a.1) ≤ 0 := fun θ hθ => by
      calc ∑ e, σ θ e * expU (g e) (fun a : UnitInterval => uR θ a.1)
          ≤ ∑ e, σ θ e * 0 := by
            refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hpbe.1.1.1 θ e)
            exact expU_le_const (g e) (hint_uR (g e) θ) fun a => by
              simp only [uR, if_neg hθ]; exact neg_nonpos.mpr (sq_nonneg a.1)
        _ = 0 := by simp
    unfold receiverPayoff
    rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
    have hpart1 : ∑ θ ∈ S₀, μ.μ θ * ∑ e, σ θ e * expU (g e) (fun a : UnitInterval => uR θ a.1) ≤ μS₀ * K₅ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left (h_in_ub θ hθ) (μ.nonneg θ)
    have hθ₁_S₀c : θ₁ ∈ S₀c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hθ₁_not⟩
    have hpart2 : ∑ θ ∈ S₀c, μ.μ θ * ∑ e, σ θ e * expU (g e) (fun a : UnitInterval => uR θ a.1) ≤ -μ_min := by
      rw [← Finset.add_sum_erase _ _ hθ₁_S₀c, hθ₁_sum]
      have hrest : ∑ θ ∈ S₀c.erase θ₁, μ.μ θ * ∑ e, σ θ e * expU (g e) (fun a : UnitInterval => uR θ a.1) ≤ 0 :=
        Finset.sum_nonpos fun θ hθ =>
          mul_nonpos_of_nonneg_of_nonpos (μ.nonneg θ)
            (h_out_ub θ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hθ)).2)
      have hμ1 := hμmin_le θ₁ hθ₁_not
      linarith
    linarith
  refine ⟨⟨fun hall => ?_, hsuf⟩, ⟨?_, fun hCSI => ⟨uniformPrior Θ, hsuf hCSI (uniformPrior Θ)⟩⟩⟩
  · by_contra hnot
    obtain ⟨uS, uR, huS, huR, hlt⟩ := hnec hnot (uniformPrior Θ)
    exact absurd (hall (uniformPrior Θ) uS uR huS huR) hlt.ne'
  · rintro ⟨μ, hμ⟩
    by_contra hnot
    obtain ⟨uS, uR, huS, huR, hlt⟩ := hnec hnot μ
    exact absurd (hμ uS uR huS huR) hlt.ne'

/-- **Theorem 2 (Regime II — Unified Exact Characterization `(C_SI)` Across All 5 Classes):**
For any finite evidence structure `S`, `(C_SI)` is the exact necessary and sufficient condition
for zero value of commitment across ALL FIVE Regime II preference classes (`U_SI` for any finite
`|A| ≥ 3`, `U_multi_proj`, `U_multi_SI_conc` for any `d ≥ 2`, `U_1D_SI_quasi`, and `U_1D_SD_mon`),
with prior-quantifier invariance (`∀ μ ↔ ∃ μ`). -/
theorem theorem2_regime2_iff_CSI {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) :
    (∀ (A : Type) [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A],
      3 ≤ Fintype.card A →
      ((∀ (μ : FullSupportPrior Θ) (uS : A → ℝ) (uR : Θ → A → ℝ),
          V_commit S μ (fun _ => uS) uR = V_PBE S μ (fun _ => uS) uR) ↔ S.SatisfiesCSI) ∧
      ((∃ (μ : FullSupportPrior Θ), ∀ (uS : A → ℝ) (uR : Θ → A → ℝ),
          V_commit S μ (fun _ => uS) uR = V_PBE S μ (fun _ => uS) uR) ↔ S.SatisfiesCSI)) ∧
    (((∀ (μ : FullSupportPrior Θ) (uR : Θ → Fin 3 → ℝ), (∀ θ, uR θ 0 = 0) →
        V_commit S μ (fun _ => uS_multi_proj) uR = V_PBE S μ (fun _ => uS_multi_proj) uR) ↔ S.SatisfiesCSI) ∧
     ((∃ (μ : FullSupportPrior Θ), ∀ (uR : Θ → Fin 3 → ℝ), (∀ θ, uR θ 0 = 0) →
        V_commit S μ (fun _ => uS_multi_proj) uR = V_PBE S μ (fun _ => uS_multi_proj) uR) ↔ S.SatisfiesCSI)) ∧
    (∀ (d : ℕ), 2 ≤ d →
      ((∀ (μ : FullSupportPrior Θ) (c : Fin d → ℝ) (_ : c ≠ 0) (v : Θ → Cube d),
          V_commit S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
            (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2) =
          V_PBE S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
            (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2)) ↔ S.SatisfiesCSI) ∧
      ((∃ (μ : FullSupportPrior Θ), ∀ (c : Fin d → ℝ) (_ : c ≠ 0) (v : Θ → Cube d),
          V_commit S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
            (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2) =
          V_PBE S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
            (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2)) ↔ S.SatisfiesCSI)) ∧
    (((∀ (μ : FullSupportPrior Θ) (uR : Θ → UnitInterval → ℝ),
        (∀ θ, Continuous (uR θ) ∧ (StrictMono (uR θ) ∨ StrictAnti (uR θ))) →
        V_commit S μ (fun _ (a : UnitInterval) => a.1) uR =
        V_PBE S μ (fun _ (a : UnitInterval) => a.1) uR) ↔ S.SatisfiesCSI) ∧
     ((∃ (μ : FullSupportPrior Θ), ∀ (uR : Θ → UnitInterval → ℝ),
        (∀ θ, Continuous (uR θ) ∧ (StrictMono (uR θ) ∨ StrictAnti (uR θ))) →
        V_commit S μ (fun _ (a : UnitInterval) => a.1) uR =
        V_PBE S μ (fun _ (a : UnitInterval) => a.1) uR) ↔ S.SatisfiesCSI)) ∧
    (((∀ (μ : FullSupportPrior Θ) (uS uR : Θ → ℝ → ℝ),
        (∀ θ, ContinuousOn (uS θ) (Set.Icc 0 1) ∧ StrictMonoOn (uS θ) (Set.Icc 0 1) ∧
              ConcaveOn ℝ (Set.Icc 0 1) (uS θ)) →
        (∀ θ, ContinuousOn (uR θ) (Set.Icc 0 1) ∧ ConcaveOn ℝ (Set.Icc 0 1) (uR θ)) →
        V_commit S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1) =
        V_PBE S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1)) ↔ S.SatisfiesCSI) ∧
     ((∃ (μ : FullSupportPrior Θ), ∀ (uS uR : Θ → ℝ → ℝ),
        (∀ θ, ContinuousOn (uS θ) (Set.Icc 0 1) ∧ StrictMonoOn (uS θ) (Set.Icc 0 1) ∧
              ConcaveOn ℝ (Set.Icc 0 1) (uS θ)) →
        (∀ θ, ContinuousOn (uR θ) (Set.Icc 0 1) ∧ ConcaveOn ℝ (Set.Icc 0 1) (uR θ)) →
        V_commit S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1) =
        V_PBE S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1)) ↔ S.SatisfiesCSI)) := by
  exact ⟨fun A _ _ _ _ hA => theorem2_U_SI (A := A) hA S,
    theorem2_U_multi_proj S,
    fun d hd => theorem2_U_multi_SI_conc hd S,
    theorem2_U_1D_SI_quasi S,
    theorem2_U_1D_SD_mon S⟩

/-! ## Section 5: Theorem 3 (Regime III — Exact Characterization `(C_all)`) -/

/-- Unified Sufficiency Theorem for `(C_all)`:
If every connected component of `G_M` satisfies `|Θ_C| = 1` or `|E_C| = 1`, then
`V_commit = V_PBE` for ARBITRARY sender and receiver preferences (requiring only that
deterministic first-best and pooled receiver best responses exist on `A`). -/
theorem sufficiency_Call {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] [MeasurableSpace A] [MeasurableSingletonClass A]
    {S : EvidenceStruct Θ E} (hCall : S.SatisfiesCall) (μ : FullSupportPrior Θ)
    (uS uR : Θ → A → ℝ)
    (h_fb : ∀ θ, ∃ a : A, ∀ ν : ProbMeas A, expU ν (uR θ) ≤ uR θ a)
    (h_pool : ∀ C : Finset Θ, C.Nonempty →
      ∃ a : A, ∀ ν : ProbMeas A,
        ∑ θ ∈ C, μ.μ θ * expU ν (uR θ) ≤ ∑ θ ∈ C, μ.μ θ * uR θ a) :
    V_commit S μ uS uR = V_PBE S μ uS uR := by
  classical
  let a_fb : Θ → A := fun θ => (h_fb θ).choose
  have ha_fb : ∀ θ (ν : ProbMeas A), expU ν (uR θ) ≤ uR θ (a_fb θ) :=
    fun θ => (h_fb θ).choose_spec
  let a_pool : E → A := fun e => (h_pool (S.Minv e) (S.Minv_nonempty e)).choose
  have ha_pool : ∀ e (ν : ProbMeas A),
      ∑ θ ∈ S.Minv e, μ.μ θ * expU ν (uR θ) ≤ ∑ θ ∈ S.Minv e, μ.μ θ * uR θ (a_pool e) :=
    fun e => (h_pool (S.Minv e) (S.Minv_nonempty e)).choose_spec
  let rep : E → Θ := fun e => (S.Minv_nonempty e).choose
  have hrep_mem : ∀ e, e ∈ S.M (rep e) := fun e => S.mem_Minv.mp (S.Minv_nonempty e).choose_spec
  have hrep_sameT : ∀ θ e, e ∈ S.M θ → S.compTypes (rep e) = S.compTypes θ := fun θ e he => by
    apply S.compTypes_eq_of_mem
    rw [S.mem_compTypes]
    exact Relation.ReflTransGen.single ⟨e, he, hrep_mem e⟩
  have hrep_sameM : ∀ θ e, e ∈ S.M θ → S.compMsgs (rep e) = S.compMsgs θ := fun θ e he => by
    apply S.compMsgs_eq_of_mem
    rw [S.mem_compTypes]
    exact Relation.ReflTransGen.single ⟨e, he, hrep_mem e⟩
  have h_one_type : ∀ θ, (S.compTypes θ).card = 1 →
      S.compTypes θ = {θ} ∧ ∀ e ∈ S.M θ, S.Minv e = {θ} ∧ rep e = θ := by
    intro θ h1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hself : θ ∈ S.compTypes θ := S.self_mem_compTypes θ
    rw [hx, Finset.mem_singleton] at hself
    have hct : S.compTypes θ = {θ} := by rw [hx, hself]
    refine ⟨hct, fun e he => ?_⟩
    have hMinv : S.Minv e = {θ} := by
      apply Finset.Subset.antisymm
      · exact hct ▸ S.Minv_subset_compTypes (S.M_subset_compMsgs θ he)
      · exact Finset.singleton_subset_iff.mpr (S.mem_Minv.mpr he)
    have hrep_eq : rep e = θ := by
      have : rep e ∈ S.Minv e := (S.Minv_nonempty e).choose_spec
      rwa [hMinv, Finset.mem_singleton] at this
    exact ⟨hMinv, hrep_eq⟩
  have h_one_msg : ∀ θ, (S.compMsgs θ).card = 1 →
      ∃ e₀, S.compMsgs θ = {e₀} ∧ S.M θ = {e₀} ∧ S.Minv e₀ = S.compTypes θ := by
    intro θ h1
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
    have hM_sub : S.M θ ⊆ {e₀} := he₀ ▸ S.M_subset_compMsgs θ
    obtain ⟨e', he'⟩ := S.nonempty_M θ
    have he'_eq : e' = e₀ := Finset.mem_singleton.mp (hM_sub he')
    have hM_eq : S.M θ = {e₀} := by
      ext e; simp only [Finset.mem_singleton]
      exact ⟨fun he => Finset.mem_singleton.mp (hM_sub he), fun h => h ▸ he'_eq ▸ he'⟩
    have hMinv_eq : S.Minv e₀ = S.compTypes θ := by
      apply Finset.Subset.antisymm
      · exact S.Minv_subset_compTypes (he₀ ▸ Finset.mem_singleton_self e₀)
      · intro θ' hθ'
        obtain ⟨e₁, he₁⟩ := S.nonempty_M θ'
        have he₁_cm : e₁ ∈ S.compMsgs θ := by
          rw [← S.compMsgs_eq_of_mem hθ']; exact S.M_subset_compMsgs θ' he₁
        rw [he₀, Finset.mem_singleton] at he₁_cm
        exact S.mem_Minv.mpr (he₁_cm ▸ he₁)
    exact ⟨e₀, he₀, hM_eq, hMinv_eq⟩
  let f : Θ → E := fun θ => (S.nonempty_M θ).choose
  have hf_mem : ∀ θ, f θ ∈ S.M θ := fun θ => (S.nonempty_M θ).choose_spec
  let σ : Θ → E → ℝ := pureStrat f
  let g_det : E → A := fun e =>
    if (S.compTypes (rep e)).card = 1 then a_fb (rep e) else a_pool e
  let g : E → ProbMeas A := fun e => diracProb (g_det e)
  let β : E → Θ → ℝ := fun e =>
    if (S.compTypes (rep e)).card = 1 then pointBelief (rep e)
    else fun θ => if θ ∈ S.Minv e then μ.μ θ / (∑ θ' ∈ S.Minv e, μ.μ θ') else 0
  have hpbe : IsPBE S μ uS uR σ g β := by
    refine ⟨⟨(isPureSenderStrategy_pureStrat S f hf_mem).1, fun θ e hpos e' he' => ?_⟩, ?_, ?_, ?_⟩
    · -- Sender IC
      have hfe : e = f θ := by
        by_contra hne
        have : σ θ e = 0 := by simp [σ, pureStrat, hne]
        linarith
      subst hfe
      rw [expU_dirac, expU_dirac]
      by_cases h1 : (S.compTypes θ).card = 1
      · have h1e := (h_one_type θ h1).2 (f θ) (hf_mem θ)
        have h1e' := (h_one_type θ h1).2 e' he'
        have hg1 : g_det (f θ) = a_fb θ := by
          simp only [g_det, hrep_sameT θ (f θ) (hf_mem θ), if_pos h1, h1e.2]
        have hg2 : g_det e' = a_fb θ := by
          simp only [g_det, hrep_sameT θ e' he', if_pos h1, h1e'.2]
        rw [hg1, hg2]
      · have hm1 : (S.compMsgs θ).card = 1 := (hCall θ).resolve_left h1
        obtain ⟨e₀, _, hMθ, _⟩ := h_one_msg θ hm1
        have hf0 : f θ = e₀ := Finset.mem_singleton.mp (hMθ ▸ hf_mem θ)
        have he'0 : e' = e₀ := Finset.mem_singleton.mp (hMθ ▸ he')
        rw [hf0, he'0]
    · -- Admissible beliefs
      refine ⟨?_, ?_, ?_⟩
      · intro e θ
        by_cases h1 : (S.compTypes (rep e)).card = 1
        · simp only [β, if_pos h1, pointBelief]; split_ifs <;> norm_num
        · simp only [β, if_neg h1]; split_ifs
          · exact div_nonneg (μ.nonneg θ) (Finset.sum_nonneg fun θ' _ => μ.nonneg θ')
          · exact le_rfl
      · intro e
        by_cases h1 : (S.compTypes (rep e)).card = 1
        · simp [β, h1, pointBelief]
        · simp only [β, if_neg h1]
          have hpos : 0 < ∑ θ' ∈ S.Minv e, μ.μ θ' :=
            Finset.sum_pos (fun θ' _ => μ.pos θ') (S.Minv_nonempty e)
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              ← Finset.sum_div, div_self hpos.ne']
      · intro e θ hθ
        by_cases h1 : (S.compTypes (rep e)).card = 1
        · simp only [β, if_pos h1, pointBelief]; split_ifs with heq
          · exact absurd (heq ▸ hrep_mem e) hθ
          · rfl
        · simp only [β, if_neg h1]; split_ifs with h2
          · exact absurd (S.mem_Minv.mp h2) hθ
          · rfl
    · -- Bayes' rule on path
      intro e hpos θ
      by_cases h1 : (S.compTypes (rep e)).card = 1
      · have h1rep := (h_one_type (rep e) h1).2 e (hrep_mem e)
        have hpos_rep : 0 < μ.μ (rep e) * σ (rep e) e := by
          by_contra hle; push Not at hle
          have h0 : ∑ θ', μ.μ θ' * σ θ' e = 0 := by
            refine Finset.sum_eq_zero fun θ' _ => ?_
            by_cases heq : θ' = rep e
            · subst heq; exact le_antisymm hle (mul_nonneg (μ.nonneg _) ((isPureSenderStrategy_pureStrat S f hf_mem).1.1 _ _))
            · have hnotM : e ∉ S.M θ' := by
                intro hm
                have : θ' ∈ S.Minv e := S.mem_Minv.mpr hm
                rw [h1rep.1, Finset.mem_singleton] at this
                exact heq this
              dsimp only [σ]
              rw [(isPureSenderStrategy_pureStrat S f hf_mem).1.2.2 θ' e hnotM, mul_zero]
          linarith
        have hf_rep : f (rep e) = e := by
          by_contra hne
          have h0 : σ (rep e) e = 0 := by simp [σ, pureStrat, Ne.symm hne]
          rw [h0, mul_zero] at hpos_rep
          linarith
        have hsum_eq : ∑ θ', μ.μ θ' * σ θ' e = μ.μ (rep e) := by
          rw [Finset.sum_eq_single (rep e)]
          · simp [σ, pureStrat, hf_rep]
          · intro θ' _ hne
            have hnotM : e ∉ S.M θ' := by
              intro hm; have : θ' ∈ S.Minv e := S.mem_Minv.mpr hm
              rw [h1rep.1, Finset.mem_singleton] at this; exact hne this
            dsimp only [σ]
            rw [(isPureSenderStrategy_pureStrat S f hf_mem).1.2.2 θ' e hnotM, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp only [β, if_pos h1, hsum_eq]
        by_cases heq : θ = rep e
        · subst heq; simp [pointBelief, σ, pureStrat, hf_rep, div_self (μ.pos _).ne']
        · have hnotM : e ∉ S.M θ := by
            intro hm; have : θ ∈ S.Minv e := S.mem_Minv.mpr hm
            rw [h1rep.1, Finset.mem_singleton] at this; exact heq this
          dsimp only [σ]
          simp [pointBelief, heq, (isPureSenderStrategy_pureStrat S f hf_mem).1.2.2 θ e hnotM]
      · have hm1 : (S.compMsgs (rep e)).card = 1 := (hCall (rep e)).resolve_left h1
        obtain ⟨e₀, he₀_cm, hM_rep, hMinv_eq⟩ := h_one_msg (rep e) hm1
        have he_eq : e = e₀ := Finset.mem_singleton.mp (hM_rep ▸ hrep_mem e)
        subst he_eq
        have hσ_eq : ∀ θ', σ θ' e = if θ' ∈ S.Minv e then 1 else 0 := fun θ' => by
          by_cases hmem : θ' ∈ S.Minv e
          · have hcm' : S.compMsgs θ' = {e} := by
              rw [← hrep_sameM θ' e (S.mem_Minv.mp hmem)]; exact he₀_cm
            have hM' : S.M θ' ⊆ {e} := hcm' ▸ S.M_subset_compMsgs θ'
            have hf' : f θ' = e := Finset.mem_singleton.mp (hM' (hf_mem θ'))
            simp [σ, pureStrat, hmem, hf']
          · have hnotM : e ∉ S.M θ' := fun hm => hmem (S.mem_Minv.mpr hm)
            dsimp only [σ]
            simp [hmem, (isPureSenderStrategy_pureStrat S f hf_mem).1.2.2 θ' e hnotM]
        have hsum_eq : ∑ θ', μ.μ θ' * σ θ' e = ∑ θ' ∈ S.Minv e, μ.μ θ' := by
          trans ∑ θ', if θ' ∈ S.Minv e then μ.μ θ' else 0
          · refine Finset.sum_congr rfl fun θ' _ => by rw [hσ_eq θ']; split_ifs <;> ring
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp only [β, if_neg h1, hsum_eq, hσ_eq θ]
        split_ifs <;> simp
    · -- Receiver sequential rationality
      intro e ν
      by_cases h1 : (S.compTypes (rep e)).card = 1
      · simp only [β, if_pos h1, g, g_det, expU_dirac, sum_pointBelief]
        exact ha_fb (rep e) ν
      · simp only [β, if_neg h1, g, g_det, expU_dirac]
        set Z := ∑ θ' ∈ S.Minv e, μ.μ θ'
        have hZ_pos : 0 < Z := Finset.sum_pos (fun θ' _ => μ.pos θ') (S.Minv_nonempty e)
        have hrew : ∀ (hfun : Θ → ℝ),
            ∑ θ, (if θ ∈ S.Minv e then μ.μ θ / Z else 0) * hfun θ =
            (∑ θ ∈ S.Minv e, μ.μ θ * hfun θ) / Z := fun hfun => by
          rw [Finset.sum_div]
          trans ∑ θ, if θ ∈ S.Minv e then μ.μ θ * hfun θ / Z else 0
          · refine Finset.sum_congr rfl fun θ _ => by split_ifs <;> ring
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hrew (fun θ => expU ν (uR θ)), hrew (fun θ => uR θ (a_pool e))]
        exact div_le_div_of_nonneg_right (ha_pool e ν) hZ_pos.le
  -- Prove optimality against every commitment profile (g', σ').
  refine V_commit_eq_V_PBE_of_attained hpbe fun g' σ' hc' => ?_
  let Θ₁ : Finset Θ := Finset.univ.filter (fun θ => (S.compTypes θ).card = 1)
  let Θ₂ : Finset Θ := Finset.univ \ Θ₁
  rw [receiverPayoff, receiverPayoff_pureStrat]
  rw [← Finset.sum_sdiff (Finset.subset_univ Θ₁),
      ← Finset.sum_sdiff (Finset.subset_univ Θ₁)]
  refine add_le_add ?_ ?_
  · -- Types with |Θ_C| ≠ 1 have |E_C| = 1, so every σ' sends f θ with prob 1
    have hσ'_forced : ∀ θ ∈ Θ₂, ∑ e, σ' θ e * expU (g' e) (uR θ) = expU (g' (f θ)) (uR θ) := by
      intro θ hθ
      have hne1 : (S.compTypes θ).card ≠ 1 := by
        intro h; exact (Finset.mem_sdiff.mp hθ).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hm1 : (S.compMsgs θ).card = 1 := (hCall θ).resolve_left hne1
      obtain ⟨e₀, _, hMθ, _⟩ := h_one_msg θ hm1
      have hf0 : f θ = e₀ := Finset.mem_singleton.mp (hMθ ▸ hf_mem θ)
      have h1_sum : σ' θ (f θ) = 1 := by
        rw [← hc'.1.2.1 θ, Finset.sum_eq_single (f θ)]
        · intro e _ hne
          exact hc'.1.2.2 θ e (by rw [hMθ, ← hf0, Finset.mem_singleton]; exact hne)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_eq_single (f θ), h1_sum, one_mul]
      · intro e _ hne
        rw [hc'.1.2.2 θ e (by rw [hMθ, ← hf0, Finset.mem_singleton]; exact hne), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPBE_val : ∀ θ ∈ Θ₂, expU (g (f θ)) (uR θ) = uR θ (a_pool (f θ)) := by
      intro θ hθ
      have hne1 : (S.compTypes θ).card ≠ 1 := by
        intro h; exact (Finset.mem_sdiff.mp hθ).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [g, g_det, hrep_sameT θ (f θ) (hf_mem θ), if_neg hne1, expU_dirac]
    have hLHS : ∑ θ ∈ Θ₂, μ.μ θ * ∑ e, σ' θ e * expU (g' e) (uR θ) =
        ∑ θ ∈ Θ₂, μ.μ θ * expU (g' (f θ)) (uR θ) :=
      Finset.sum_congr rfl fun θ hθ => by rw [hσ'_forced θ hθ]
    have hRHS : ∑ θ ∈ Θ₂, μ.μ θ * expU (g (f θ)) (uR θ) =
        ∑ θ ∈ Θ₂, μ.μ θ * uR θ (a_pool (f θ)) :=
      Finset.sum_congr rfl fun θ hθ => by rw [hPBE_val θ hθ]
    change ∑ θ ∈ Θ₂, μ.μ θ * ∑ e, σ' θ e * expU (g' e) (uR θ) ≤
      ∑ θ ∈ Θ₂, μ.μ θ * expU (g (f θ)) (uR θ)
    rw [hLHS, hRHS]
    let E₂ : Finset E := Θ₂.image f
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := E₂) (fun θ hθ => Finset.mem_image_of_mem f hθ),
        ← Finset.sum_fiberwise_of_maps_to (g := f) (t := E₂) (fun θ hθ => Finset.mem_image_of_mem f hθ)]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨θ₀, hθ₀_in, rfl⟩ := Finset.mem_image.mp he
    have hne1 : (S.compTypes θ₀).card ≠ 1 := by
      intro h; exact (Finset.mem_sdiff.mp hθ₀_in).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hm1 : (S.compMsgs θ₀).card = 1 := (hCall θ₀).resolve_left hne1
    obtain ⟨e₀, he₀_cm, hM₀, hMinv₀⟩ := h_one_msg θ₀ hm1
    have hf₀ : f θ₀ = e₀ := Finset.mem_singleton.mp (hM₀ ▸ hf_mem θ₀)
    have hfib : Θ₂.filter (fun θ => f θ = f θ₀) = S.Minv (f θ₀) := by
      ext θ; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, hfeq⟩; exact S.mem_Minv.mpr (hfeq ▸ hf_mem θ)
      · intro hmem
        have hcomp : θ ∈ S.compTypes θ₀ := by rwa [← hMinv₀, ← hf₀]
        have hne1' : (S.compTypes θ).card ≠ 1 := by rw [S.compTypes_eq_of_mem hcomp]; exact hne1
        have hcm' : S.compMsgs θ = {e₀} := by rw [S.compMsgs_eq_of_mem hcomp]; exact he₀_cm
        have hf' : f θ = e₀ := Finset.mem_singleton.mp ((hcm' ▸ S.M_subset_compMsgs θ) (hf_mem θ))
        exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hne1' (Finset.mem_filter.mp h).2⟩,
               by rw [hf', hf₀]⟩
    rw [hfib]
    have hcongL : ∑ θ ∈ S.Minv (f θ₀), μ.μ θ * expU (g' (f θ)) (uR θ) =
        ∑ θ ∈ S.Minv (f θ₀), μ.μ θ * expU (g' (f θ₀)) (uR θ) := by
      refine Finset.sum_congr rfl fun θ hθ => ?_
      have hθ_mem : θ ∈ Θ₂.filter (fun θ' => f θ' = f θ₀) := hfib.symm ▸ hθ
      have hfeq : f θ = f θ₀ := (Finset.mem_filter.mp hθ_mem).2
      rw [hfeq]
    have hcongR : ∑ θ ∈ S.Minv (f θ₀), μ.μ θ * uR θ (a_pool (f θ)) =
        ∑ θ ∈ S.Minv (f θ₀), μ.μ θ * uR θ (a_pool (f θ₀)) := by
      refine Finset.sum_congr rfl fun θ hθ => ?_
      have hθ_mem : θ ∈ Θ₂.filter (fun θ' => f θ' = f θ₀) := hfib.symm ▸ hθ
      have hfeq : f θ = f θ₀ := (Finset.mem_filter.mp hθ_mem).2
      rw [hfeq]
    rw [hcongL, hcongR]
    exact ha_pool (f θ₀) (g' (f θ₀))
  · -- Types with |Θ_C| = 1 achieve first-best in PBE
    refine Finset.sum_le_sum fun θ hθ => ?_
    have h1 : (S.compTypes θ).card = 1 := (Finset.mem_filter.mp hθ).2
    have h1f := (h_one_type θ h1).2 (f θ) (hf_mem θ)
    have hge : g_det (f θ) = a_fb θ := by
      simp only [g_det, hrep_sameT θ (f θ) (hf_mem θ), if_pos h1, h1f.2]
    rw [show g (f θ) = diracProb (a_fb θ) by simp [g, hge], expU_dirac]
    refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
    calc ∑ e, σ' θ e * expU (g' e) (uR θ)
        ≤ ∑ e, σ' θ e * uR θ (a_fb θ) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ha_fb θ (g' e)) (hc'.1.1 θ e)
      _ = uR θ (a_fb θ) := by rw [← Finset.sum_mul, hc'.1.2.1 θ, one_mul]

/-- Structural helper for Case 2 of Theorem 3:
If `S` satisfies `(C_SI)` but violates `(C_all)`, then there is a component `C` with
`|Θ_C| ≥ 2` and `|E_C| ≥ 2` in which every type has a singleton message and some shared
message `m₀ ∈ E_C` is available to two distinct types `θ₁ ≠ θ₂` in `Θ_C`. -/
private lemma exists_shared_pair_of_CSI_not_Call {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] {S : EvidenceStruct Θ E}
    (hCSI : S.SatisfiesCSI) (hnotCall : ¬ S.SatisfiesCall) :
    ∃ (θ_c θ₁ θ₂ : Θ) (m₀ : E),
      θ₁ ≠ θ₂ ∧
      θ₁ ∈ S.compTypes θ_c ∧ θ₂ ∈ S.compTypes θ_c ∧
      m₀ ∈ S.M θ₁ ∧ m₀ ∈ S.M θ₂ ∧
      (∀ θ ∈ S.compTypes θ_c, S.HasSingleton θ) := by
  classical
  unfold EvidenceStruct.SatisfiesCall at hnotCall
  push Not at hnotCall
  obtain ⟨θ_c, ht_ne1, hm_ne1⟩ := hnotCall
  have ht_ge2 : 2 ≤ (S.compTypes θ_c).card := by
    have hpos : 1 ≤ (S.compTypes θ_c).card :=
      Finset.card_pos.mpr ⟨θ_c, S.self_mem_compTypes θ_c⟩
    omega
  have hsing : ∀ θ ∈ S.compTypes θ_c, S.HasSingleton θ := fun θ hθ => by
    have hcm : (S.compMsgs θ).card ≠ 1 := by rw [S.compMsgs_eq_of_mem hθ]; exact hm_ne1
    exact (hCSI θ).resolve_left hcm
  -- Pick another type θ_other ≠ θ_c in compTypes θ_c.
  have hother : ∃ θ', θ' ∈ S.compTypes θ_c ∧ θ' ≠ θ_c := by
    by_contra hno; push Not at hno
    have hsub : S.compTypes θ_c ⊆ {θ_c} := fun x hx => Finset.mem_singleton.mpr (hno x hx)
    have hle := Finset.card_le_card hsub
    simp at hle; omega
  obtain ⟨θ', hθ'_comp, hθ'_ne⟩ := hother
  have hreach : Relation.ReflTransGen S.Adj θ_c θ' := S.mem_compTypes.mp hθ'_comp
  -- Along any path from θ_c to θ' ≠ θ_c, there is a step a ~ b with a ≠ b.
  have hstep : ∀ {x y : Θ}, Relation.ReflTransGen S.Adj x y → x ≠ y →
      ∃ a b, Relation.ReflTransGen S.Adj x a ∧ S.Adj a b ∧ a ≠ b := by
    intro x y hxy hne
    induction hxy with
    | refl => exact absurd rfl hne
    | @tail b c hxb hbc ih =>
      by_cases hxb_eq : x = b
      · subst hxb_eq
        exact ⟨x, c, Relation.ReflTransGen.refl, hbc, hne⟩
      · exact ih hxb_eq
  obtain ⟨θ₁, θ₂, h1, ⟨m₀, hm₁, hm₂⟩, hne12⟩ := hstep hreach hθ'_ne.symm
  have hθ₁_c : θ₁ ∈ S.compTypes θ_c := S.mem_compTypes.mpr h1
  have hθ₂_c : θ₂ ∈ S.compTypes θ_c :=
    S.mem_compTypes.mpr (Relation.ReflTransGen.tail h1 ⟨m₀, hm₁, hm₂⟩)
  exact ⟨θ_c, θ₁, θ₂, m₀, hne12, hθ₁_c, hθ₂_c, hm₁, hm₂, hsing⟩

/-! ### Regime III Class 1: `U_all` (Arbitrary preferences on any finite `|A| ≥ 3`) -/

private def uS_all_case2 {Θ A : Type*} [DecidableEq Θ] [DecidableEq A]
    (θ₁ θ₂ : Θ) (a₁ a₂ : A) (θ : Θ) (a : A) : ℝ :=
  if θ = θ₁ then (if a = a₁ then 0 else if a = a₂ then 1 else -10)
  else if θ = θ₂ then (if a = a₁ then 1 else if a = a₂ then 0 else -10)
  else (if a = a₁ ∨ a = a₂ then 0 else -10)

private noncomputable def uR_all_case2 {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [DecidableEq A]
    (μ : FullSupportPrior Θ) (θ₁ θ₂ : Θ) (a₁ a₂ : A) (θ : Θ) (a : A) : ℝ :=
  if θ = θ₁ then (if a = a₁ then 10 / μ.μ θ₁ else if a = a₂ then 0 else -(1 / 100))
  else if θ = θ₂ then (if a = a₁ then 0 else if a = a₂ then 10 / μ.μ θ₂ else -(1 / 100))
  else (if a = a₁ ∨ a = a₂ then 0 else -(1 / 100))

private lemma theorem3_U_all_case2_pbe_ub {Θ E A : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A]
    {S : EvidenceStruct Θ E} {μ : FullSupportPrior Θ}
    {θ₁ θ₂ : Θ} {m₀ : E} {a₁ a₂ : A}
    (hne_θ : θ₁ ≠ θ₂) (hne_a : a₁ ≠ a₂) (hm₁ : m₀ ∈ S.M θ₁) (hm₂ : m₀ ∈ S.M θ₂)
    {σ : Θ → E → ℝ} {g : E → ProbMeas A} {β : E → Θ → ℝ}
    (hpbe : IsPBE S μ (uS_all_case2 θ₁ θ₂ a₁ a₂) (uR_all_case2 μ θ₁ θ₂ a₁ a₂) σ g β) :
    receiverPayoff μ (uR_all_case2 μ θ₁ θ₂ a₁ a₂) g σ ≤ 10 := by
  let uS := uS_all_case2 θ₁ θ₂ a₁ a₂
  let uR := uR_all_case2 μ θ₁ θ₂ a₁ a₂
  have hint_uR : ∀ (ν : ProbMeas A) (θ : Θ), Integrable (uR θ) ν.1 := fun ν θ =>
    integrable_of_bounded_measurable ν Measurable.of_discrete
      (B := ∑ a : A, |uR θ a|) fun a =>
        Finset.single_le_sum (f := fun a' => |uR θ a'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have hint_uS : ∀ (ν : ProbMeas A) (θ : Θ), Integrable (uS θ) ν.1 := fun ν θ =>
    integrable_of_bounded_measurable ν Measurable.of_discrete
      (B := ∑ a : A, |uS θ a|) fun a =>
        Finset.single_le_sum (f := fun a' => |uS θ a'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  -- Every action outside {a₁, a₂} is strictly dominated by a₁ for every θ ∈ Θ.
  have h_supp12 : ∀ e, (fun a : A => a = a₁ ∨ a = a₂) =ᵐ[(g e).1] fun _ => True := by
    intro e
    let eval_e : A → ℝ := fun a => ∑ θ, β e θ * uR θ a
    have hdom_θ : ∀ θ a, ¬ (a = a₁ ∨ a = a₂) → uR θ a < uR θ a₁ := fun θ a hnot => by
      have ha1 : a ≠ a₁ := fun h => hnot (Or.inl h)
      have ha2 : a ≠ a₂ := fun h => hnot (Or.inr h)
      simp only [uR, uR_all_case2]
      by_cases h1 : θ = θ₁
      · simp only [h1, if_true, if_neg ha1, if_neg ha2]
        have : 0 < 10 / μ.μ θ₁ := div_pos (by norm_num) (μ.pos θ₁)
        linarith
      · by_cases h2 : θ = θ₂
        · simp only [h2, hne_θ.symm, if_false, if_true, if_neg ha1, if_neg ha2]; norm_num
        · simp only [h1, h2, if_false, if_neg hnot, true_or, if_true]; norm_num
    have hdom_eval : ∀ a, ¬ (a = a₁ ∨ a = a₂) → eval_e a < eval_e a₁ := fun a hnot => by
      have hex : ∃ θ, 0 < β e θ := by
        by_contra hno; push Not at hno
        have h0 : ∑ θ, β e θ = 0 := Finset.sum_eq_zero fun θ _ => le_antisymm (hno θ) (hpbe.2.1.1 e θ)
        linarith [hpbe.2.1.2.1 e]
      obtain ⟨θx, hθx⟩ := hex
      have hpos : 0 < ∑ θ, β e θ * (uR θ a₁ - uR θ a) := by
        refine lt_of_lt_of_le (mul_pos hθx (sub_pos.mpr (hdom_θ θx a hnot))) ?_
        exact Finset.single_le_sum (fun θ _ => mul_nonneg (hpbe.2.1.1 e θ)
          (sub_nonneg.mpr (hdom_θ θ a hnot).le)) (Finset.mem_univ θx)
      have hsub : ∑ θ, β e θ * (uR θ a₁ - uR θ a) = eval_e a₁ - eval_e a := by
        simp [eval_e, mul_sub, Finset.sum_sub_distrib]
      linarith
    let rep12 : A → A := fun a => if a = a₁ ∨ a = a₂ then a else a₁
    let ν' : ProbMeas A :=
      ⟨(g e).1.map rep12, ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩⟩
    have hopt := hpbe.2.2.2 e ν'
    have hlin : ∀ ν : ProbMeas A, ∑ θ, β e θ * expU ν (uR θ) = expU ν eval_e := fun ν =>
      expU_finset_sum_mul ν Finset.univ (β e) uR (fun θ _ => hint_uR ν θ)
    rw [hlin ν', hlin (g e)] at hopt
    have hmap : expU ν' eval_e = expU (g e) (fun a => eval_e (rep12 a)) :=
      expU_map (g e) Measurable.of_discrete ν'.2 Measurable.of_discrete
    rw [hmap] at hopt
    have hle : ∀ a, eval_e a ≤ eval_e (rep12 a) := fun a => by
      simp only [rep12]; split_ifs with h
      · exact le_rfl
      · exact (hdom_eval a h).le
    have hint1 : Integrable eval_e (g e).1 :=
      integrable_finset_sum' (g e) Finset.univ (fun θ a => β e θ * uR θ a)
        (fun θ _ => (hint_uR (g e) θ).const_mul _)
    have hint2 : Integrable (fun a => eval_e (rep12 a)) (g e).1 :=
      integrable_of_bounded_measurable (g e) Measurable.of_discrete
        (B := ∑ a : A, |eval_e (rep12 a)|) fun a =>
          Finset.single_le_sum (f := fun a' => |eval_e (rep12 a')|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have hae := ae_eq_of_le_and_expU_ge (g e) hint1 hint2 hle hopt
    filter_upwards [hae] with a ha
    simp only [eq_iff_iff, iff_true]
    by_contra hnot
    have hlt := hdom_eval a hnot
    simp only [rep12, if_neg hnot] at ha
    linarith
  -- Key linear identities on {a₁, a₂} integrated against g e:
  have hsum_uS_m₀ : expU (g m₀) (uS θ₁) + expU (g m₀) (uS θ₂) = 1 := by
    rw [← expU_add (g m₀) (hint_uS (g m₀) θ₁) (hint_uS (g m₀) θ₂)]
    have hae : (fun a => uS θ₁ a + uS θ₂ a) =ᵐ[(g m₀).1] fun _ => (1 : ℝ) := by
      filter_upwards [h_supp12 m₀] with a ha
      simp only [eq_iff_iff, iff_true] at ha
      rcases ha with rfl | rfl
      · simp [uS, uS_all_case2, hne_θ.symm]
      · simp [uS, uS_all_case2, hne_θ.symm, hne_a.symm]
    rw [expU_congr_ae (g m₀) hae, expU_const]
  have hR1_eq : ∀ e, μ.μ θ₁ * expU (g e) (uR θ₁) = 10 * (1 - expU (g e) (uS θ₁)) := fun e => by
    rw [← expU_const_mul]
    have hae : (fun a => μ.μ θ₁ * uR θ₁ a) =ᵐ[(g e).1] fun a => 10 * (1 - uS θ₁ a) := by
      filter_upwards [h_supp12 e] with a ha
      simp only [eq_iff_iff, iff_true] at ha
      rcases ha with rfl | rfl
      · simp only [uR, uS, uR_all_case2, uS_all_case2, if_true]
        rw [mul_div_cancel₀ _ (μ.pos θ₁).ne']; ring
      · simp only [uR, uS, uR_all_case2, uS_all_case2, if_true, if_neg hne_a.symm]; ring
    rw [expU_congr_ae (g e) hae, expU_const_mul,
        expU_sub (g e) (integrable_const (1 : ℝ)) (hint_uS (g e) θ₁), expU_const]
  have hR2_eq : ∀ e, μ.μ θ₂ * expU (g e) (uR θ₂) = 10 * (1 - expU (g e) (uS θ₂)) := fun e => by
    rw [← expU_const_mul]
    have hae : (fun a => μ.μ θ₂ * uR θ₂ a) =ᵐ[(g e).1] fun a => 10 * (1 - uS θ₂ a) := by
      filter_upwards [h_supp12 e] with a ha
      simp only [eq_iff_iff, iff_true] at ha
      rcases ha with rfl | rfl
      · simp only [uR, uS, uR_all_case2, uS_all_case2, if_neg hne_θ.symm, if_true]; ring
      · simp only [uR, uS, uR_all_case2, uS_all_case2, if_neg hne_θ.symm, if_true, if_neg hne_a.symm]
        rw [mul_div_cancel₀ _ (μ.pos θ₂).ne']; ring
    rw [expU_congr_ae (g e) hae, expU_const_mul,
        expU_sub (g e) (integrable_const (1 : ℝ)) (hint_uS (g e) θ₂), expU_const]
  have hR_other : ∀ θ, θ ≠ θ₁ → θ ≠ θ₂ → ∀ e, expU (g e) (uR θ) = 0 := fun θ h1 h2 e => by
    have hae : uR θ =ᵐ[(g e).1] fun _ => (0 : ℝ) := by
      filter_upwards [h_supp12 e] with a ha
      simp only [eq_iff_iff, iff_true] at ha
      simp [uR, uR_all_case2, h1, h2, ha]
    rw [expU_congr_ae (g e) hae, expU_const]
  -- Bound the contribution of θ₁ and θ₂ via IC against m₀.
  have hpay1 : μ.μ θ₁ * ∑ e, σ θ₁ e * expU (g e) (uR θ₁) ≤ 10 * (1 - expU (g m₀) (uS θ₁)) := by
    rw [Finset.mul_sum]
    calc ∑ e, μ.μ θ₁ * (σ θ₁ e * expU (g e) (uR θ₁))
        = ∑ e, σ θ₁ e * (μ.μ θ₁ * expU (g e) (uR θ₁)) :=
          Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ∑ e, σ θ₁ e * (10 * (1 - expU (g m₀) (uS θ₁))) := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases hpos : 0 < σ θ₁ e
          · have hic := hpbe.1.2 θ₁ e hpos m₀ hm₁
            rw [hR1_eq e]
            exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
          · have h0 : σ θ₁ e = 0 := le_antisymm (not_lt.mp hpos) (hpbe.1.1.1 θ₁ e)
            simp [h0]
      _ = 10 * (1 - expU (g m₀) (uS θ₁)) := by
          rw [← Finset.sum_mul, hpbe.1.1.2.1 θ₁, one_mul]
  have hpay2 : μ.μ θ₂ * ∑ e, σ θ₂ e * expU (g e) (uR θ₂) ≤ 10 * (1 - expU (g m₀) (uS θ₂)) := by
    rw [Finset.mul_sum]
    calc ∑ e, μ.μ θ₂ * (σ θ₂ e * expU (g e) (uR θ₂))
        = ∑ e, σ θ₂ e * (μ.μ θ₂ * expU (g e) (uR θ₂)) :=
          Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ∑ e, σ θ₂ e * (10 * (1 - expU (g m₀) (uS θ₂))) := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases hpos : 0 < σ θ₂ e
          · have hic := hpbe.1.2 θ₂ e hpos m₀ hm₂
            rw [hR2_eq e]
            exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
          · have h0 : σ θ₂ e = 0 := le_antisymm (not_lt.mp hpos) (hpbe.1.1.1 θ₂ e)
            simp [h0]
      _ = 10 * (1 - expU (g m₀) (uS θ₂)) := by
          rw [← Finset.sum_mul, hpbe.1.1.2.1 θ₂, one_mul]
  unfold receiverPayoff
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ₁)]
  have hθ₂_mem : θ₂ ∈ Finset.univ.erase θ₁ := Finset.mem_erase.mpr ⟨hne_θ.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hθ₂_mem]
  have hrest : ∑ θ ∈ (Finset.univ.erase θ₁).erase θ₂,
      μ.μ θ * ∑ e, σ θ e * expU (g e) (uR θ) = 0 := by
    refine Finset.sum_eq_zero fun θ hθ => ?_
    have h2 : θ ≠ θ₂ := (Finset.mem_erase.mp hθ).1
    have h1 : θ ≠ θ₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hθ)).1
    simp [hR_other θ h1 h2]
  rw [hrest]
  linarith

/-- Exact iff characterization for `U_all` on any finite `|A| ≥ 3`, with prior-quantifier invariance. -/
theorem theorem3_U_all {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] {A : Type} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (hA : 3 ≤ Fintype.card A)
    (S : EvidenceStruct Θ E) :
    ((∀ (μ : FullSupportPrior Θ) (uS uR : Θ → A → ℝ),
      V_commit S μ uS uR = V_PBE S μ uS uR) ↔ S.SatisfiesCall) ∧
    ((∃ (μ : FullSupportPrior Θ), ∀ (uS uR : Θ → A → ℝ),
      V_commit S μ uS uR = V_PBE S μ uS uR) ↔ S.SatisfiesCall) := by
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hsuf : S.SatisfiesCall → ∀ (μ : FullSupportPrior Θ) (uS uR : Θ → A → ℝ),
      V_commit S μ uS uR = V_PBE S μ uS uR := fun hCall μ uS uR =>
    sufficiency_Call hCall μ uS uR
      (fun θ => exists_det_max_probMeas_fin (uR θ))
      (fun C _ => by
        obtain ⟨a₀, ha₀⟩ := exists_det_max_probMeas_fin (fun a => ∑ θ ∈ C, μ.μ θ * uR θ a)
        refine ⟨a₀, fun ν => ?_⟩
        have hlin : ∑ θ ∈ C, μ.μ θ * expU ν (uR θ) = expU ν (fun a => ∑ θ ∈ C, μ.μ θ * uR θ a) :=
          expU_finset_sum_mul ν C μ.μ uR (fun θ _ =>
            integrable_of_bounded_measurable ν Measurable.of_discrete
              (B := ∑ a : A, |uR θ a|) fun a =>
                Finset.single_le_sum (f := fun a' => |uR θ a'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
        rw [hlin]; exact ha₀ ν)
  have hnec : ¬ S.SatisfiesCall → ∀ (μ : FullSupportPrior Θ),
      ∃ (uS uR : Θ → A → ℝ), V_PBE S μ uS uR ≠ V_commit S μ uS uR := by
    intro hnotCall μ
    by_cases hCSI : S.SatisfiesCSI
    · -- Case 2: (C_SI) holds, (C_all) fails
      obtain ⟨θ_c, θ₁, θ₂, m₀, hne_θ, hθ₁_c, hθ₂_c, hm₁, hm₂, hsing⟩ :=
        exists_shared_pair_of_CSI_not_Call hCSI hnotCall
      obtain ⟨e₁, he₁_M, he₁_sing⟩ := hsing θ₁ hθ₁_c
      obtain ⟨e₂, he₂_M, he₂_sing⟩ := hsing θ₂ hθ₂_c
      have he12_ne : e₁ ≠ e₂ := by
        rintro rfl
        have h1 : θ₂ ∈ S.Minv e₁ := S.mem_Minv.mpr he₂_M
        rw [he₁_sing, Finset.mem_singleton] at h1
        exact hne_θ h1.symm
      let eqA := Fintype.equivFin A
      let a₁ : A := eqA.symm ⟨0, by omega⟩
      let a₂ : A := eqA.symm ⟨1, by omega⟩
      let a₃ : A := eqA.symm ⟨2, by omega⟩
      have ha12 : a₁ ≠ a₂ := fun h => by have := eqA.symm.injective h; simp at this
      have ha13 : a₁ ≠ a₃ := fun h => by have := eqA.symm.injective h; simp at this
      have ha23 : a₂ ≠ a₃ := fun h => by have := eqA.symm.injective h; simp at this
      let uS := uS_all_case2 θ₁ θ₂ a₁ a₂
      let uR := uR_all_case2 μ θ₁ θ₂ a₁ a₂
      refine ⟨uS, uR, ne_of_lt ?_⟩
      let g_c : E → ProbMeas A := fun e =>
        if e = e₁ then diracProb a₁ else if e = e₂ then diracProb a₂ else diracProb a₃
      let f_c : Θ → E := fun θ =>
        if θ = θ₁ then e₁ else if θ = θ₂ then e₂ else (S.nonempty_M θ).choose
      have hf_c_mem : ∀ θ, f_c θ ∈ S.M θ := fun θ => by
        simp only [f_c]; split_ifs with h1 h2
        · exact h1 ▸ he₁_M
        · exact h2 ▸ he₂_M
        · exact (S.nonempty_M θ).choose_spec
      have hcommit : IsCommitProfile S uS g_c (pureStrat f_c) := by
        refine ⟨(isPureSenderStrategy_pureStrat S f_c hf_c_mem).1, fun θ e hpos e' he' => ?_⟩
        have hfe : e = f_c θ := by
          by_contra hne
          have h0 : pureStrat f_c θ e = 0 := by simp [pureStrat, hne]
          linarith
        subst hfe
        by_cases h1 : θ = θ₁
        · have hfe1 : f_c θ = e₁ := by simp [f_c, h1]
          rw [hfe1]
          have hne_e2 : e' ≠ e₂ := by
            intro heq
            have : θ₁ ∈ S.Minv e₂ := S.mem_Minv.mpr (h1 ▸ heq ▸ he')
            rw [he₂_sing, Finset.mem_singleton] at this; exact hne_θ this
          simp only [g_c, if_true, if_neg hne_e2, expU_dirac]
          split_ifs with he'1
          · simp only [expU_dirac]; exact le_rfl
          · simp only [expU_dirac, uS, uS_all_case2, h1, if_true, if_neg ha13.symm, if_neg ha23.symm]
            norm_num
        · by_cases h2 : θ = θ₂
          · have hfe2 : f_c θ = e₂ := by simp [f_c, h1, h2, hne_θ.symm]
            rw [hfe2]
            have hne_e1 : e' ≠ e₁ := by
              intro heq
              have : θ₂ ∈ S.Minv e₁ := S.mem_Minv.mpr (h2 ▸ heq ▸ he')
              rw [he₁_sing, Finset.mem_singleton] at this; exact hne_θ this.symm
            simp only [g_c, if_neg he12_ne.symm, if_true, if_neg hne_e1, expU_dirac]
            split_ifs with he'2
            · simp only [expU_dirac]; exact le_rfl
            · simp only [expU_dirac, uS, uS_all_case2, h2, if_neg hne_θ.symm, if_true,
                if_neg ha13.symm, if_neg ha23.symm, if_neg ha12.symm]
              norm_num
          · have hne_e1 : e' ≠ e₁ := by
              intro heq; have : θ ∈ S.Minv e₁ := S.mem_Minv.mpr (heq ▸ he')
              rw [he₁_sing, Finset.mem_singleton] at this; exact h1 this
            have hne_e2 : e' ≠ e₂ := by
              intro heq; have : θ ∈ S.Minv e₂ := S.mem_Minv.mpr (heq ▸ he')
              rw [he₂_sing, Finset.mem_singleton] at this; exact h2 this
            have hf_ne1 : f_c θ ≠ e₁ := by
              intro h; have : θ ∈ S.Minv e₁ := S.mem_Minv.mpr (h ▸ hf_c_mem θ)
              rw [he₁_sing, Finset.mem_singleton] at this; exact h1 this
            have hf_ne2 : f_c θ ≠ e₂ := by
              intro h; have : θ ∈ S.Minv e₂ := S.mem_Minv.mpr (h ▸ hf_c_mem θ)
              rw [he₂_sing, Finset.mem_singleton] at this; exact h2 this
            simp only [g_c, if_neg hne_e1, if_neg hne_e2, if_neg hf_ne1, if_neg hf_ne2, expU_dirac]
            exact le_rfl
      have hvc : (1999 / 100 : ℝ) ≤ receiverPayoff μ uR g_c (pureStrat f_c) := by
        rw [receiverPayoff_pureStrat]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ₁)]
        have hθ₂_mem : θ₂ ∈ Finset.univ.erase θ₁ := Finset.mem_erase.mpr ⟨hne_θ.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hθ₂_mem]
        have h1 : μ.μ θ₁ * expU (g_c (f_c θ₁)) (uR θ₁) = 10 := by
          simp only [f_c, if_true, g_c, expU_dirac, uR, uR_all_case2]
          exact mul_div_cancel₀ 10 (μ.pos θ₁).ne'
        have h2 : μ.μ θ₂ * expU (g_c (f_c θ₂)) (uR θ₂) = 10 := by
          simp only [f_c, if_neg hne_θ.symm, if_true, g_c, if_neg he12_ne.symm,
            expU_dirac, uR, uR_all_case2, if_neg ha12.symm]
          exact mul_div_cancel₀ 10 (μ.pos θ₂).ne'
        have hrest : -(1 / 100 : ℝ) ≤ ∑ θ ∈ (Finset.univ.erase θ₁).erase θ₂,
            μ.μ θ * expU (g_c (f_c θ)) (uR θ) := by
          have heq : ∑ θ ∈ (Finset.univ.erase θ₁).erase θ₂,
              μ.μ θ * expU (g_c (f_c θ)) (uR θ) =
              (∑ θ ∈ (Finset.univ.erase θ₁).erase θ₂, μ.μ θ) * (-(1 / 100)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun θ hθ => ?_
            have h2' : θ ≠ θ₂ := (Finset.mem_erase.mp hθ).1
            have h1' : θ ≠ θ₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hθ)).1
            have hf_ne1 : f_c θ ≠ e₁ := by
              intro h; have : θ ∈ S.Minv e₁ := S.mem_Minv.mpr (h ▸ hf_c_mem θ)
              rw [he₁_sing, Finset.mem_singleton] at this; exact h1' this
            have hf_ne2 : f_c θ ≠ e₂ := by
              intro h; have : θ ∈ S.Minv e₂ := S.mem_Minv.mpr (h ▸ hf_c_mem θ)
              rw [he₂_sing, Finset.mem_singleton] at this; exact h2' this
            have ha3_not : ¬ (a₃ = a₁ ∨ a₃ = a₂) := by
              rintro (h | h); exact ha13 h.symm; exact ha23 h.symm
            simp [g_c, hf_ne1, hf_ne2, expU_dirac, uR, uR_all_case2, h1', h2', ha3_not]
          rw [heq]
          have hsum_le1 : ∑ θ ∈ (Finset.univ.erase θ₁).erase θ₂, μ.μ θ ≤ 1 := by
            rw [← μ.sum_one]
            exact Finset.sum_le_univ_sum_of_nonneg μ.nonneg
          linarith
        linarith
      exact V_PBE_lt_V_commit_of_gap (c := 1999 / 100) (p := 10) (by norm_num)
        ⟨g_c, pureStrat f_c, hcommit, hvc⟩
        (fun σ g β hpbe => theorem3_U_all_case2_pbe_ub hne_θ ha12 hm₁ hm₂ hpbe)
    · -- Case 1: (C_SI) fails -> reuse theorem2_U_SI directly!
      by_contra hno
      push Not at hno
      have hSI : ∃ μ' : FullSupportPrior Θ, ∀ (uS : A → ℝ) (uR : Θ → A → ℝ),
          V_commit S μ' (fun _ => uS) uR = V_PBE S μ' (fun _ => uS) uR :=
        ⟨μ, fun uS uR => (hno (fun _ => uS) uR).symm⟩
      exact hCSI ((theorem2_U_SI hA S).2.mp hSI)
  refine ⟨⟨fun hall => ?_, hsuf⟩, ⟨?_, fun hCall => ⟨uniformPrior Θ, hsuf hCall (uniformPrior Θ)⟩⟩⟩
  · by_contra hnot
    obtain ⟨uS, uR, hne⟩ := hnec hnot (uniformPrior Θ)
    exact hne (hall (uniformPrior Θ) uS uR).symm
  · rintro ⟨μ, hμ⟩
    by_contra hnot
    obtain ⟨uS, uR, hne⟩ := hnec hnot μ
    exact hne (hμ uS uR).symm

/-! ### Regime III Class 2: `U_1D_quad_bias` (`A = [0, 1]`, quadratic loss with bias) -/

/-- Helper: under quadratic receiver loss `uR θ a = -(a - v θ)^2` with `v θ ∈ [0, 1]`,
every receiver best response `ν` to belief `β` puts full measure on the posterior mean
`m = ∑ θ, β θ * v θ ∈ [0, 1]`. -/
private lemma quad_br_eq_mean {Θ : Type*} [Fintype Θ]
    {β : Θ → ℝ} (hβ_nn : ∀ θ, 0 ≤ β θ) (hβ_sum : ∑ θ, β θ = 1)
    {v : Θ → ℝ} (hv_0 : ∀ θ, 0 ≤ v θ) (hv_1 : ∀ θ, v θ ≤ 1)
    (ν : ProbMeas UnitInterval)
    (hopt : ∀ ν' : ProbMeas UnitInterval,
      ∑ θ, β θ * expU ν' (fun a : UnitInterval => -(a.1 - v θ) ^ 2) ≤
      ∑ θ, β θ * expU ν (fun a : UnitInterval => -(a.1 - v θ) ^ 2)) :
    let m : ℝ := ∑ θ, β θ * v θ
    have hm : m ∈ UnitInterval := ⟨Finset.sum_nonneg fun θ _ => mul_nonneg (hβ_nn θ) (hv_0 θ),
      by calc ∑ θ, β θ * v θ ≤ ∑ θ, β θ * 1 :=
                Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hv_1 θ) (hβ_nn θ)
           _ = 1 := by simp [hβ_sum]⟩
    ∀ (f : UnitInterval → ℝ), expU ν f = f ⟨m, hm⟩ := by
  intro m hm f
  let a₀ : UnitInterval := ⟨m, hm⟩
  have hint_uR : ∀ θ, Integrable (fun a : UnitInterval => -(a.1 - v θ) ^ 2) ν.1 := fun θ =>
    integrable_of_bounded_measurable ν
      ((continuous_subtype_val.sub continuous_const).pow 2).neg.measurable (B := 4) fun a => by
        have h1 : -1 ≤ a.1 - v θ := by linarith [a.2.1, hv_1 θ]
        have h2 : a.1 - v θ ≤ 1 := by linarith [a.2.2, hv_0 θ]
        have hsq : (a.1 - v θ) ^ 2 ≤ 1 := by nlinarith
        rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; linarith
  let eval : UnitInterval → ℝ := fun a => ∑ θ, β θ * (-(a.1 - v θ) ^ 2)
  have hlin : ∀ ν' : ProbMeas UnitInterval,
      (∀ θ, Integrable (fun a : UnitInterval => -(a.1 - v θ) ^ 2) ν'.1) →
      ∑ θ, β θ * expU ν' (fun a : UnitInterval => -(a.1 - v θ) ^ 2) = expU ν' eval :=
    fun ν' hi => expU_finset_sum_mul ν' Finset.univ β (fun θ a => -(a.1 - v θ) ^ 2) (fun θ _ => hi θ)
  have hev_diff : ∀ a : UnitInterval, eval a₀ - eval a = (a.1 - m) ^ 2 := fun a => by
    unfold eval
    rw [← Finset.sum_sub_distrib]
    have h1 : ∑ θ, (β θ * (-(a₀.1 - v θ) ^ 2) - β θ * (-(a.1 - v θ) ^ 2)) =
        ∑ θ, (β θ * (a.1 ^ 2 - m ^ 2) - 2 * (a.1 - m) * (β θ * v θ)) := by
      refine Finset.sum_congr rfl fun θ _ => ?_
      simp only [a₀]; ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hβ_sum]
    ring
  have hmax : ∀ a, eval a ≤ eval a₀ := fun a => by
    have := hev_diff a; nlinarith [sq_nonneg (a.1 - m)]
  have huniq : ∀ a, a ≠ a₀ → eval a < eval a₀ := fun a hne => by
    have hne' : a.1 ≠ m := fun h => hne (Subtype.ext h)
    have hpos : 0 < (a.1 - m) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne')
    linarith [hev_diff a]
  have hopt_dirac := hopt (diracProb a₀)
  have hlin_d : ∑ θ, β θ * expU (diracProb a₀) (fun a : UnitInterval => -(a.1 - v θ) ^ 2) =
      eval a₀ := by
    simp only [expU_dirac, eval]
  rw [hlin_d, hlin ν hint_uR] at hopt_dirac
  have hint_ev : Integrable eval ν.1 :=
    integrable_finset_sum' ν Finset.univ (fun θ a => β θ * (-(a.1 - v θ) ^ 2))
      (fun θ _ => (hint_uR θ).const_mul _)
  exact expU_eq_of_unique_max ν hint_ev hmax huniq hopt_dirac f

/-- PBE upper bound helper for `U_1D_quad_bias` Case 1 (`¬ SatisfiesCSI`). -/
private lemma theorem3_quad_case1_pbe_ub {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] {S : EvidenceStruct Θ E} {μ : FullSupportPrior Θ}
    {θ₀ : Θ} {S₀ : Finset Θ} (hS₀_ne : S₀.Nonempty)
    (hM_eq : ∀ θ ∈ S₀, S.M θ = S.M θ₀)
    (hleak : ∀ e ∈ S.M θ₀, ∃ θ₁, θ₁ ∉ S₀ ∧ e ∈ S.M θ₁)
    {μS₀ μ_min δ eta : ℝ}
    (hμS₀ : μS₀ = ∑ θ ∈ S₀, μ.μ θ)
    (hμmin_le : ∀ θ, θ ∉ S₀ → μ_min ≤ μ.μ θ)
    (hδ : δ = μS₀ / ((S.M θ₀).card : ℝ)) (hδ_pos : 0 < δ)
    (heta_pos : 0 < eta) (heta_lt : eta < δ / 4) (heta_le : eta ≤ 1 / 4)
    {σ : Θ → E → ℝ} {g : E → ProbMeas UnitInterval} {β : E → Θ → ℝ}
    (hpbe : IsPBE S μ
      (fun θ (a : UnitInterval) => -(a.1 - (if θ ∈ S₀ then 1 else 1 / 2 + eta)) ^ 2)
      (fun θ (a : UnitInterval) => -(a.1 - (if θ ∈ S₀ then (1 : ℝ) else 0)) ^ 2) σ g β) :
    receiverPayoff μ
      (fun θ (a : UnitInterval) => -(a.1 - (if θ ∈ S₀ then (1 : ℝ) else 0)) ^ 2) g σ ≤
      -(2 * μ_min * eta) := by
  let S₀c : Finset Θ := Finset.univ \ S₀
  let v : Θ → ℝ := fun θ => if θ ∈ S₀ then 1 else 0
  let b : Θ → ℝ := fun θ => if θ ∈ S₀ then 1 else 1 / 2 + eta
  have hv0 : ∀ θ, 0 ≤ v θ := fun θ => by simp only [v]; split_ifs <;> norm_num
  have hv1 : ∀ θ, v θ ≤ 1 := fun θ => by simp only [v]; split_ifs <;> norm_num
  -- Deterministic action a e = ∑ θ ∈ S₀, β e θ on every message e.
  let a_val : E → ℝ := fun e => ∑ θ, β e θ * v θ
  have ha_eq_S₀ : ∀ e, a_val e = ∑ θ ∈ S₀, β e θ := fun e => by
    unfold a_val
    trans ∑ θ, if θ ∈ S₀ then β e θ else 0
    · refine Finset.sum_congr rfl fun θ _ => by simp only [v]; split_ifs <;> ring
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have ha_0 : ∀ e, 0 ≤ a_val e := fun e =>
    Finset.sum_nonneg fun θ _ => mul_nonneg (hpbe.2.1.1 e θ) (hv0 θ)
  have ha_1 : ∀ e, a_val e ≤ 1 := fun e => by
    calc ∑ θ, β e θ * v θ ≤ ∑ θ, β e θ * 1 :=
          Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hv1 θ) (hpbe.2.1.1 e θ)
      _ = 1 := by simp [hpbe.2.1.2.1 e]
  have hge_eval : ∀ e (f : UnitInterval → ℝ), expU (g e) f = f ⟨a_val e, ⟨ha_0 e, ha_1 e⟩⟩ :=
    fun e f => quad_br_eq_mean (hpbe.2.1.1 e) (hpbe.2.1.2.1 e) hv0 hv1 (g e) (hpbe.2.2.2 e) f
  -- Averaging Principle gives e_star ∈ M θ₀ with δ ≤ a_val e_star ≤ 1 and θ₁ ∉ S₀ with e_star ∈ M θ₁.
  obtain ⟨e_star, he_star_M, _, hβ_ge'⟩ := averaging_principle hpbe hS₀_ne hM_eq
  have ha_star_ge : δ ≤ a_val e_star := by rw [ha_eq_S₀, hδ, hμS₀]; exact hβ_ge'
  obtain ⟨θ₁, hθ₁_not, hθ₁_M⟩ := hleak e_star he_star_M
  -- Sender IC for θ₁ against e_star forces 2 * eta ≤ a_val e whenever 0 < σ θ₁ e.
  have hθ₁_a_ge : ∀ e, 0 < σ θ₁ e → 2 * eta ≤ a_val e := fun e hpos => by
    have hic := hpbe.1.2 θ₁ e hpos e_star hθ₁_M
    rw [hge_eval e, hge_eval e_star] at hic
    simp only [if_neg hθ₁_not] at hic
    have hstar_bnd : (a_val e_star - (1 / 2 + eta)) ^ 2 ≤ (1 / 2 - eta) ^ 2 := by
      have h1 := ha_1 e_star
      nlinarith
    have hsq_le : (a_val e - (1 / 2 + eta)) ^ 2 ≤ (1 / 2 - eta) ^ 2 := by linarith
    have hfac : (a_val e - (1 / 2 + eta)) ^ 2 - (1 / 2 - eta) ^ 2 =
        (a_val e - 1) * (a_val e - 2 * eta) := by ring
    by_cases h1 : a_val e = 1
    · linarith
    · have hlt1 : a_val e < 1 := lt_of_le_of_ne (ha_1 e) h1
      nlinarith
  -- Compute -receiverPayoff = ∑ e, p₁ e * a_val e via the exact identity.
  let p₀ : E → ℝ := fun e => ∑ θ ∈ S₀, μ.μ θ * σ θ e
  let p₁ : E → ℝ := fun e => ∑ θ ∈ S₀c, μ.μ θ * σ θ e
  have hp₀_nn : ∀ e, 0 ≤ p₀ e := fun e =>
    Finset.sum_nonneg fun θ _ => mul_nonneg (μ.nonneg θ) (hpbe.1.1.1 θ e)
  have hp₁_nn : ∀ e, 0 ≤ p₁ e := fun e =>
    Finset.sum_nonneg fun θ _ => mul_nonneg (μ.nonneg θ) (hpbe.1.1.1 θ e)
  have hneg_pay : -receiverPayoff μ
      (fun θ (a : UnitInterval) => -(a.1 - v θ) ^ 2) g σ = ∑ e, p₁ e * a_val e := by
    unfold receiverPayoff
    simp_rw [hge_eval, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
    have h1 : ∑ θ ∈ S₀, μ.μ θ * (σ θ e * -((a_val e - v θ) ^ 2)) = -p₀ e * (1 - a_val e) ^ 2 := by
      have : -p₀ e * (1 - a_val e) ^ 2 = p₀ e * -((a_val e - 1) ^ 2) := by ring
      rw [this, Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ hθ => by simp only [v, if_pos hθ]; ring
    have h2 : ∑ θ ∈ S₀c, μ.μ θ * (σ θ e * -((a_val e - v θ) ^ 2)) = -p₁ e * a_val e ^ 2 := by
      have : -p₁ e * a_val e ^ 2 = p₁ e * -(a_val e ^ 2) := by ring
      rw [this, Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ hθ => by
        simp only [v, if_neg (Finset.mem_sdiff.mp hθ).2]; ring
    rw [h1, h2]
    have htot : ∑ θ, μ.μ θ * σ θ e = p₀ e + p₁ e := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]; ring
    by_cases hpos : 0 < p₀ e + p₁ e
    · have ha_bayes : a_val e = p₀ e / (p₀ e + p₁ e) := by
        rw [ha_eq_S₀, ← htot]
        have : ∑ θ ∈ S₀, β e θ = ∑ θ ∈ S₀, (μ.μ θ * σ θ e) / (∑ θ', μ.μ θ' * σ θ' e) :=
          Finset.sum_congr rfl fun θ _ => hpbe.2.2.1 e (htot ▸ hpos) θ
        rw [this, ← Finset.sum_div]
      have hcross : p₀ e * (1 - a_val e) = p₁ e * a_val e := by
        rw [ha_bayes]; field_simp [hpos.ne']; ring
      nlinarith
    · have h0 : p₀ e + p₁ e = 0 := le_antisymm (not_lt.mp hpos) (add_nonneg (hp₀_nn e) (hp₁_nn e))
      have hp0 : p₀ e = 0 := by linarith [hp₀_nn e, hp₁_nn e]
      have hp1 : p₁ e = 0 := by linarith [hp₀_nn e, hp₁_nn e]
      simp [hp0, hp1]
  have hθ₁_S₀c : θ₁ ∈ S₀c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hθ₁_not⟩
  have hlb : 2 * μ_min * eta ≤ ∑ e, p₁ e * a_val e := by
    calc 2 * μ_min * eta
        ≤ 2 * μ.μ θ₁ * eta := by nlinarith [hμmin_le θ₁ hθ₁_not]
      _ = ∑ e, (μ.μ θ₁ * σ θ₁ e) * (2 * eta) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hpbe.1.1.2.1 θ₁]; ring
      _ ≤ ∑ e, p₁ e * a_val e := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases hpos : 0 < σ θ₁ e
          · have hp1_ge : μ.μ θ₁ * σ θ₁ e ≤ p₁ e :=
              Finset.single_le_sum (fun θ _ => mul_nonneg (μ.nonneg θ) (hpbe.1.1.1 θ e)) hθ₁_S₀c
            exact mul_le_mul hp1_ge (hθ₁_a_ge e hpos) (by linarith) (hp₁_nn e)
          · have h0 : σ θ₁ e = 0 := le_antisymm (not_lt.mp hpos) (hpbe.1.1.1 θ₁ e)
            rw [h0, mul_zero, zero_mul]
            exact mul_nonneg (hp₁_nn e) (ha_0 e)
  linarith

/-- PBE upper bound helper for `U_1D_quad_bias` Case 2 (`SatisfiesCSI ∧ ¬ SatisfiesCall`). -/
private lemma theorem3_quad_case2_pbe_ub {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] {S : EvidenceStruct Θ E} {μ : FullSupportPrior Θ}
    {θ₁ θ₂ : Θ} {m₀ : E} (hne_θ : θ₁ ≠ θ₂) (hm₁ : m₀ ∈ S.M θ₁) (hm₂ : m₀ ∈ S.M θ₂)
    {σ : Θ → E → ℝ} {g : E → ProbMeas UnitInterval} {β : E → Θ → ℝ}
    (hpbe : IsPBE S μ
      (fun θ (a : UnitInterval) =>
        -(a.1 - (if θ = θ₁ then (3 / 5 : ℝ) else if θ = θ₂ then 2 / 5 else 1 / 2)) ^ 2)
      (fun θ (a : UnitInterval) =>
        -(a.1 - (if θ = θ₁ then (2 / 5 : ℝ) else if θ = θ₂ then 3 / 5 else 1 / 2)) ^ 2) σ g β) :
    receiverPayoff μ
      (fun θ (a : UnitInterval) =>
        -(a.1 - (if θ = θ₁ then (2 / 5 : ℝ) else if θ = θ₂ then 3 / 5 else 1 / 2)) ^ 2) g σ ≤
      -((1 / 25 : ℝ) * (μ.μ θ₁ * μ.μ θ₂) / (μ.μ θ₁ + μ.μ θ₂)) := by
  let v : Θ → ℝ := fun θ => if θ = θ₁ then 2 / 5 else if θ = θ₂ then 3 / 5 else 1 / 2
  have hv_lo : ∀ θ, (2 / 5 : ℝ) ≤ v θ := fun θ => by simp only [v]; split_ifs <;> norm_num
  have hv_hi : ∀ θ, v θ ≤ (3 / 5 : ℝ) := fun θ => by simp only [v]; split_ifs <;> norm_num
  have hv0 : ∀ θ, 0 ≤ v θ := fun θ => by linarith [hv_lo θ]
  have hv1 : ∀ θ, v θ ≤ 1 := fun θ => by linarith [hv_hi θ]
  let a_val : E → ℝ := fun e => ∑ θ, β e θ * v θ
  have ha_lo : ∀ e, (2 / 5 : ℝ) ≤ a_val e := fun e => by
    calc (2 / 5 : ℝ) = ∑ θ, β e θ * (2 / 5) := by rw [← Finset.sum_mul, hpbe.2.1.2.1 e, one_mul]
      _ ≤ ∑ θ, β e θ * v θ := Finset.sum_le_sum fun θ _ =>
          mul_le_mul_of_nonneg_left (hv_lo θ) (hpbe.2.1.1 e θ)
  have ha_hi : ∀ e, a_val e ≤ (3 / 5 : ℝ) := fun e => by
    calc ∑ θ, β e θ * v θ ≤ ∑ θ, β e θ * (3 / 5) := Finset.sum_le_sum fun θ _ =>
          mul_le_mul_of_nonneg_left (hv_hi θ) (hpbe.2.1.1 e θ)
      _ = 3 / 5 := by rw [← Finset.sum_mul, hpbe.2.1.2.1 e, one_mul]
  have hge_eval : ∀ e (f : UnitInterval → ℝ),
      expU (g e) f = f ⟨a_val e, ⟨by linarith [ha_lo e], by linarith [ha_hi e]⟩⟩ :=
    fun e f => quad_br_eq_mean (hpbe.2.1.1 e) (hpbe.2.1.2.1 e) hv0 hv1 (g e) (hpbe.2.2.2 e) f
  set a₀ := a_val m₀
  have h1_pay : ∑ e, σ θ₁ e * expU (g e) (fun a : UnitInterval => -(a.1 - v θ₁) ^ 2) ≤
      -((a₀ - 2 / 5) ^ 2) := by
    calc ∑ e, σ θ₁ e * expU (g e) (fun a : UnitInterval => -(a.1 - v θ₁) ^ 2)
        ≤ ∑ e, σ θ₁ e * (-((a₀ - 2 / 5) ^ 2)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases hpos : 0 < σ θ₁ e
          · have hic := hpbe.1.2 θ₁ e hpos m₀ hm₁
            rw [hge_eval e, hge_eval m₀] at hic
            simp only [if_true] at hic
            have hage : a₀ ≤ a_val e := by nlinarith [ha_hi e, ha_hi m₀]
            have hle : -((a_val e - 2 / 5) ^ 2) ≤ -((a₀ - 2 / 5) ^ 2) := by
              nlinarith [ha_lo m₀, ha_lo e]
            rw [hge_eval e]
            simp only [v, if_true]
            exact mul_le_mul_of_nonneg_left hle hpos.le
          · have h0 : σ θ₁ e = 0 := le_antisymm (not_lt.mp hpos) (hpbe.1.1.1 θ₁ e)
            simp [h0]
      _ = -((a₀ - 2 / 5) ^ 2) := by rw [← Finset.sum_mul, hpbe.1.1.2.1 θ₁, one_mul]
  have h2_pay : ∑ e, σ θ₂ e * expU (g e) (fun a : UnitInterval => -(a.1 - v θ₂) ^ 2) ≤
      -((3 / 5 - a₀) ^ 2) := by
    calc ∑ e, σ θ₂ e * expU (g e) (fun a : UnitInterval => -(a.1 - v θ₂) ^ 2)
        ≤ ∑ e, σ θ₂ e * (-((3 / 5 - a₀) ^ 2)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases hpos : 0 < σ θ₂ e
          · have hic := hpbe.1.2 θ₂ e hpos m₀ hm₂
            rw [hge_eval e, hge_eval m₀] at hic
            simp only [hne_θ.symm, if_false, if_true] at hic
            have hale : a_val e ≤ a₀ := by nlinarith [ha_lo e, ha_lo m₀]
            have hle : -((a_val e - 3 / 5) ^ 2) ≤ -((3 / 5 - a₀) ^ 2) := by
              nlinarith [ha_hi m₀, ha_hi e]
            rw [hge_eval e]
            simp only [v, hne_θ.symm, if_false, if_true]
            exact mul_le_mul_of_nonneg_left hle hpos.le
          · have h0 : σ θ₂ e = 0 := le_antisymm (not_lt.mp hpos) (hpbe.1.1.1 θ₂ e)
            simp [h0]
      _ = -((3 / 5 - a₀) ^ 2) := by rw [← Finset.sum_mul, hpbe.1.1.2.1 θ₂, one_mul]
  have hother_pay : ∀ θ, ∑ e, σ θ e * expU (g e) (fun a : UnitInterval => -(a.1 - v θ) ^ 2) ≤ 0 :=
    fun θ => Finset.sum_nonpos fun e _ => by
      rw [hge_eval e]
      exact mul_nonpos_of_nonneg_of_nonpos (hpbe.1.1.1 θ e) (neg_nonpos.mpr (sq_nonneg _))
  unfold receiverPayoff
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ₁)]
  have hθ₂_mem : θ₂ ∈ Finset.univ.erase θ₁ := Finset.mem_erase.mpr ⟨hne_θ.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hθ₂_mem]
  have hrest : ∑ θ ∈ (Finset.univ.erase θ₁).erase θ₂,
      μ.μ θ * ∑ e, σ θ e * expU (g e) (fun a : UnitInterval => -(a.1 - v θ) ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun θ _ => mul_nonpos_of_nonneg_of_nonpos (μ.nonneg θ) (hother_pay θ)
  have hsum_pos : 0 < μ.μ θ₁ + μ.μ θ₂ := add_pos (μ.pos θ₁) (μ.pos θ₂)
  have hcs : (1 / 25 : ℝ) * (μ.μ θ₁ * μ.μ θ₂) / (μ.μ θ₁ + μ.μ θ₂) ≤
      μ.μ θ₁ * (a₀ - 2 / 5) ^ 2 + μ.μ θ₂ * (3 / 5 - a₀) ^ 2 := by
    rw [div_le_iff₀ hsum_pos]
    nlinarith [sq_nonneg (μ.μ θ₁ * (a₀ - 2 / 5) - μ.μ θ₂ * (3 / 5 - a₀))]
  have hp1 := mul_le_mul_of_nonneg_left h1_pay (μ.nonneg θ₁)
  have hp2 := mul_le_mul_of_nonneg_left h2_pay (μ.nonneg θ₂)
  linarith

/-- Exact iff characterization for `U_1D_quad_bias` (`A = [0, 1]`, quadratic loss with bias),
with prior-quantifier invariance. -/
theorem theorem3_U_1D_quad_bias {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) :
    ((∀ (μ : FullSupportPrior Θ) (v b : Θ → UnitInterval),
      V_commit S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
        (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2) =
      V_PBE S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
        (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2)) ↔ S.SatisfiesCall) ∧
    ((∃ (μ : FullSupportPrior Θ), ∀ (v b : Θ → UnitInterval),
      V_commit S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
        (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2) =
      V_PBE S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
        (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2)) ↔ S.SatisfiesCall) := by
  have hsuf : S.SatisfiesCall → ∀ (μ : FullSupportPrior Θ) (v b : Θ → UnitInterval),
      V_commit S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
        (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2) =
      V_PBE S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
        (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2) := by
    intro hCall μ v b
    refine sufficiency_Call hCall μ _ _ ?_ ?_
    · intro θ
      exact exists_det_max_probMeas (f := fun a : UnitInterval => -(a.1 - (v θ).1) ^ 2)
        (((continuous_subtype_val.sub continuous_const).pow 2).neg)
    · intro C _
      have hcont : Continuous (fun a : UnitInterval => ∑ θ ∈ C, μ.μ θ * (-(a.1 - (v θ).1) ^ 2)) :=
        continuous_finset_sum' C (fun θ (a : UnitInterval) => μ.μ θ * (-(a.1 - (v θ).1) ^ 2))
          (fun θ _ => continuous_const.mul (((continuous_subtype_val.sub continuous_const).pow 2).neg))
      obtain ⟨a₀, ha₀⟩ := exists_det_max_probMeas hcont
      refine ⟨a₀, fun ν => ?_⟩
      have hlin := expU_finset_sum_mul ν C μ.μ
        (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2) (fun θ _ =>
          integrable_of_bounded_measurable ν
            (((continuous_subtype_val.sub continuous_const).pow 2).neg).measurable (B := 4) fun a => by
              have h1 : -1 ≤ a.1 - (v θ).1 := by linarith [a.2.1, (v θ).2.2]
              have h2 : a.1 - (v θ).1 ≤ 1 := by linarith [a.2.2, (v θ).2.1]
              rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; nlinarith)
      rw [hlin]; exact ha₀ ν
  have hnec : ¬ S.SatisfiesCall → ∀ (μ : FullSupportPrior Θ),
      ∃ (v b : Θ → UnitInterval),
        V_PBE S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
          (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2) <
        V_commit S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
          (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2) := by
    intro hnotCall μ
    by_cases hCSI : S.SatisfiesCSI
    · -- Case 2: (C_SI) holds, (C_all) fails
      classical
      obtain ⟨θ_c, θ₁, θ₂, m₀, hne_θ, hθ₁_c, hθ₂_c, hm₁, hm₂, hsing⟩ :=
        exists_shared_pair_of_CSI_not_Call hCSI hnotCall
      let v : Θ → UnitInterval := fun θ =>
        if θ = θ₁ then ⟨2 / 5, by norm_num, by norm_num⟩
        else if θ = θ₂ then ⟨3 / 5, by norm_num, by norm_num⟩
        else ⟨1 / 2, by norm_num, by norm_num⟩
      let b : Θ → UnitInterval := fun θ =>
        if θ = θ₁ then ⟨3 / 5, by norm_num, by norm_num⟩
        else if θ = θ₂ then ⟨2 / 5, by norm_num, by norm_num⟩
        else ⟨1 / 2, by norm_num, by norm_num⟩
      refine ⟨v, b, ?_⟩
      let a0 : UnitInterval := ⟨0, by norm_num, by norm_num⟩
      let ahalf : UnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      let g_c : E → ProbMeas UnitInterval := fun e =>
        if e ∈ S.compMsgs θ_c then
          if h : ∃ θ, S.Minv e = {θ} then diracProb (v h.choose) else diracProb a0
        else diracProb ahalf
      let f_c : Θ → E := fun θ =>
        if hθ : θ ∈ S.compTypes θ_c then (hsing θ hθ).choose else (S.nonempty_M θ).choose
      have hf_c_mem : ∀ θ, f_c θ ∈ S.M θ := fun θ => by
        simp only [f_c]; split_ifs with hθ
        · exact (hsing θ hθ).choose_spec.1
        · exact (S.nonempty_M θ).choose_spec
      have hgc_fc : ∀ θ, g_c (f_c θ) = diracProb (v θ) := fun θ => by
        by_cases hθ : θ ∈ S.compTypes θ_c
        · have hf_eq : f_c θ = (hsing θ hθ).choose := by simp [f_c, hθ]
          have hcm : f_c θ ∈ S.compMsgs θ_c := by
            rw [← S.compMsgs_eq_of_mem hθ]; exact S.M_subset_compMsgs θ (hf_c_mem θ)
          have hMinv : S.Minv (f_c θ) = {θ} := hf_eq ▸ (hsing θ hθ).choose_spec.2
          have hex : ∃ θ', S.Minv (f_c θ) = {θ'} := ⟨θ, hMinv⟩
          have hch : hex.choose = θ := by
            have h1 : θ ∈ S.Minv (f_c θ) := S.mem_Minv.mpr (hf_c_mem θ)
            rw [hex.choose_spec, Finset.mem_singleton] at h1
            exact h1.symm
          simp only [g_c, if_pos hcm, dif_pos hex, hch]
        · have hncm : f_c θ ∉ S.compMsgs θ_c := by
            intro hm
            exact hθ (S.Minv_subset_compTypes hm (S.mem_Minv.mpr (hf_c_mem θ)))
          have hne1 : θ ≠ θ₁ := fun h => hθ (h ▸ hθ₁_c)
          have hne2 : θ ≠ θ₂ := fun h => hθ (h ▸ hθ₂_c)
          simp only [g_c, if_neg hncm, v, if_neg hne1, if_neg hne2]; rfl
      have hcommit : IsCommitProfile S (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
          g_c (pureStrat f_c) := by
        refine ⟨(isPureSenderStrategy_pureStrat S f_c hf_c_mem).1, fun θ e hpos e' he' => ?_⟩
        have hfe : e = f_c θ := by
          by_contra hne
          have h0 : pureStrat f_c θ e = 0 := by simp [pureStrat, hne]
          linarith
        subst hfe
        rw [hgc_fc θ, expU_dirac]
        by_cases hθ : θ ∈ S.compTypes θ_c
        · have hcm' : e' ∈ S.compMsgs θ_c := by
            rw [← S.compMsgs_eq_of_mem hθ]; exact S.M_subset_compMsgs θ he'
          simp only [g_c, if_pos hcm']
          split_ifs with hex
          · have hch : hex.choose = θ := by
              have h1 : θ ∈ S.Minv e' := S.mem_Minv.mpr he'
              rw [hex.choose_spec, Finset.mem_singleton] at h1
              exact h1.symm
            rw [hch, expU_dirac]
          · rw [expU_dirac]
            simp only [v, b, a0]
            split_ifs <;> norm_num
        · have hncm' : e' ∉ S.compMsgs θ_c := by
            intro hm; exact hθ (S.Minv_subset_compTypes hm (S.mem_Minv.mpr he'))
          have hne1 : θ ≠ θ₁ := fun h => hθ (h ▸ hθ₁_c)
          have hne2 : θ ≠ θ₂ := fun h => hθ (h ▸ hθ₂_c)
          simp only [g_c, if_neg hncm', expU_dirac, v, if_neg hne1, if_neg hne2, ahalf]
          exact le_rfl
      have hvc : receiverPayoff μ (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2)
          g_c (pureStrat f_c) = 0 := by
        rw [receiverPayoff_pureStrat]
        exact Finset.sum_eq_zero fun θ _ => by rw [hgc_fc θ, expU_dirac]; simp
      have hgap_pos : 0 < (1 / 25 : ℝ) * (μ.μ θ₁ * μ.μ θ₂) / (μ.μ θ₁ + μ.μ θ₂) :=
        div_pos (mul_pos (by norm_num) (mul_pos (μ.pos θ₁) (μ.pos θ₂)))
          (add_pos (μ.pos θ₁) (μ.pos θ₂))
      refine V_PBE_lt_V_commit_of_gap (c := 0)
        (p := -((1 / 25 : ℝ) * (μ.μ θ₁ * μ.μ θ₂) / (μ.μ θ₁ + μ.μ θ₂)))
        (by linarith) ⟨g_c, pureStrat f_c, hcommit, hvc.ge⟩ ?_
      intro σ g β hpbe
      have hv_val : ∀ θ, (v θ).1 =
          if θ = θ₁ then (2 / 5 : ℝ) else if θ = θ₂ then 3 / 5 else 1 / 2 := fun θ => by
        simp only [v]; split_ifs <;> rfl
      have hb_val : ∀ θ, (b θ).1 =
          if θ = θ₁ then (3 / 5 : ℝ) else if θ = θ₂ then 2 / 5 else 1 / 2 := fun θ => by
        simp only [b]; split_ifs <;> rfl
      simp_rw [hv_val, hb_val] at hpbe ⊢
      exact theorem3_quad_case2_pbe_ub hne_θ hm₁ hm₂ hpbe
    · -- Case 1: (C_SI) fails -> Lemma 2.1 obstruction
      obtain ⟨θ₀, S₀, E₀, _, hS₀_ne, hS₀_univ, _, _, _, hM_eq, hsep_in, hsep_out, hleak⟩ :=
        structural_obstruction S hCSI
      let S₀c : Finset Θ := Finset.univ \ S₀
      have hS₀c_ne : S₀c.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        exact hS₀_univ (Finset.Subset.antisymm (Finset.subset_univ S₀) hempty)
      set μS₀ := ∑ θ ∈ S₀, μ.μ θ
      have hμS₀_pos : 0 < μS₀ := Finset.sum_pos (fun θ _ => μ.pos θ) hS₀_ne
      have hμS₀c : ∑ θ ∈ S₀c, μ.μ θ = 1 - μS₀ := by
        have h1 := sum_add_sum_sdiff_univ S₀ μ.μ
        linarith [μ.sum_one]
      have hμS₀_lt1 : μS₀ < 1 := by
        have : 0 < ∑ θ ∈ S₀c, μ.μ θ := Finset.sum_pos (fun θ _ => μ.pos θ) hS₀c_ne
        linarith
      obtain ⟨θ_m, _, hθ_m_min⟩ := Finset.exists_min_image S₀c μ.μ hS₀c_ne
      set μ_min := μ.μ θ_m
      have hμmin_pos : 0 < μ_min := μ.pos θ_m
      have hμmin_le : ∀ θ, θ ∉ S₀ → μ_min ≤ μ.μ θ := fun θ hθ =>
        hθ_m_min θ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hθ⟩)
      have hcard_pos : (0 : ℝ) < ((S.M θ₀).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (S.nonempty_M θ₀))
      set δ := μS₀ / ((S.M θ₀).card : ℝ)
      have hδ_pos : 0 < δ := div_pos hμS₀_pos hcard_pos
      have hδ_le1 : δ ≤ 1 := by
        have hcard_ge1 : (1 : ℝ) ≤ ((S.M θ₀).card : ℝ) :=
          Nat.one_le_cast.mpr (Finset.card_pos.mpr (S.nonempty_M θ₀))
        rw [div_le_one hcard_pos]; linarith
      set eta := min (δ / 5) (μ_min / 4)
      have heta_pos : 0 < eta := lt_min (by linarith) (by linarith)
      have heta_lt_δ4 : eta < δ / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have heta_le_μ4 : eta ≤ μ_min / 4 := min_le_right _ _
      have heta_le_half : eta ≤ 1 / 4 := by linarith
      let v : Θ → UnitInterval := fun θ =>
        if θ ∈ S₀ then ⟨1, by norm_num, by norm_num⟩ else ⟨0, by norm_num, by norm_num⟩
      let b : Θ → UnitInterval := fun θ =>
        if θ ∈ S₀ then ⟨1, by norm_num, by norm_num⟩
        else ⟨1 / 2 + eta, by linarith, by linarith⟩
      refine ⟨v, b, ?_⟩
      let a1 : UnitInterval := ⟨1, by norm_num, by norm_num⟩
      let a2e : UnitInterval := ⟨2 * eta, by linarith, by linarith⟩
      let g_c : E → ProbMeas UnitInterval := fun e =>
        if e ∈ E₀ then diracProb a1 else diracProb a2e
      let f_c : Θ → E := fun θ =>
        if hθ : θ ∈ S₀ then (hsep_in θ hθ).choose else (hsep_out θ hθ).choose
      have hf_c_mem : ∀ θ, f_c θ ∈ S.M θ := fun θ => by
        simp only [f_c]; split_ifs with hθ
        · exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).1
        · exact (Finset.mem_sdiff.mp (hsep_out θ hθ).choose_spec).1
      have hcommit : IsCommitProfile S (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
          g_c (pureStrat f_c) := by
        refine ⟨(isPureSenderStrategy_pureStrat S f_c hf_c_mem).1, fun θ e hpos e' he' => ?_⟩
        have hfe : e = f_c θ := by
          by_contra hne
          have h0 : pureStrat f_c θ e = 0 := by simp [pureStrat, hne]
          linarith
        subst hfe
        by_cases hθ : θ ∈ S₀
        · have hin : f_c θ ∈ E₀ := by
            simp only [f_c, dif_pos hθ]; exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).2
          simp only [g_c, if_pos hin, expU_dirac, b, if_pos hθ, a1]
          split_ifs <;> simp [expU_dirac, a1, a2e, sq_nonneg]
        · have hout : f_c θ ∉ E₀ := by
            simp only [f_c, dif_neg hθ]; exact (Finset.mem_sdiff.mp (hsep_out θ hθ).choose_spec).2
          simp only [g_c, if_neg hout, expU_dirac, b, if_neg hθ, a2e]
          split_ifs
          · simp only [expU_dirac, a1]; linarith [show (1 - (1 / 2 + eta)) ^ 2 = (2 * eta - (1 / 2 + eta)) ^ 2 by ring]
          · simp only [expU_dirac, a2e]; exact le_rfl
      have hvc : -(4 * eta ^ 2) ≤
          receiverPayoff μ (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2) g_c (pureStrat f_c) := by
        rw [receiverPayoff_pureStrat, ← Finset.sum_sdiff (Finset.subset_univ S₀)]
        have h1 : ∑ θ ∈ S₀, μ.μ θ * expU (g_c (f_c θ)) (fun a : UnitInterval => -(a.1 - (v θ).1) ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun θ hθ => ?_
          have hin : f_c θ ∈ E₀ := by
            simp only [f_c, dif_pos hθ]; exact (Finset.mem_inter.mp (hsep_in θ hθ).choose_spec).2
          simp [g_c, hin, expU_dirac, v, hθ, a1]
        have h2 : ∑ θ ∈ S₀c, μ.μ θ * expU (g_c (f_c θ)) (fun a : UnitInterval => -(a.1 - (v θ).1) ^ 2) =
            -(1 - μS₀) * (4 * eta ^ 2) := by
          have : -(1 - μS₀) * (4 * eta ^ 2) = (1 - μS₀) * -(4 * eta ^ 2) := by ring
          rw [this, ← hμS₀c, Finset.sum_mul]
          refine Finset.sum_congr rfl fun θ hθ => ?_
          have hnot_θ : θ ∉ S₀ := (Finset.mem_sdiff.mp hθ).2
          have hout : f_c θ ∉ E₀ := by
            simp only [f_c, dif_neg hnot_θ]; exact (Finset.mem_sdiff.mp (hsep_out θ hnot_θ).choose_spec).2
          simp only [g_c, if_neg hout, expU_dirac, v, if_neg hnot_θ, a2e]; ring
        rw [h1, h2]
        nlinarith [sq_nonneg eta]
      refine V_PBE_lt_V_commit_of_gap (c := -(4 * eta ^ 2)) (p := -(2 * μ_min * eta))
        (by nlinarith) ⟨g_c, pureStrat f_c, hcommit, hvc⟩ ?_
      intro σ g β hpbe
      have hv_val : ∀ θ, (v θ).1 = if θ ∈ S₀ then (1 : ℝ) else 0 := fun θ => by
        simp only [v]; split_ifs <;> rfl
      have hb_val : ∀ θ, (b θ).1 = if θ ∈ S₀ then (1 : ℝ) else 1 / 2 + eta := fun θ => by
        simp only [b]; split_ifs <;> rfl
      simp_rw [hv_val, hb_val] at hpbe ⊢
      exact theorem3_quad_case1_pbe_ub hS₀_ne hM_eq hleak rfl hμmin_le rfl hδ_pos heta_pos
        heta_lt_δ4 heta_le_half hpbe
  refine ⟨⟨fun hall => ?_, hsuf⟩, ⟨?_, fun hCall => ⟨uniformPrior Θ, hsuf hCall (uniformPrior Θ)⟩⟩⟩
  · by_contra hnot
    obtain ⟨v, b, hlt⟩ := hnec hnot (uniformPrior Θ)
    exact absurd (hall (uniformPrior Θ) v b) hlt.ne'
  · rintro ⟨μ, hμ⟩
    by_contra hnot
    obtain ⟨v, b, hlt⟩ := hnec hnot μ
    exact absurd (hμ v b) hlt.ne'

/-- **Theorem 3 (Regime III — Unified Exact Characterization `(C_all)`):**
For any finite evidence structure `S`, `(C_all)` is the exact necessary and sufficient condition
for zero value of commitment across BOTH `U_all` (arbitrary `(uS, uR)` on any finite `|A| ≥ 3`)
and `U_1D_quad_bias` (`A = [0, 1]`, quadratic loss with bias), with prior-quantifier invariance. -/
theorem theorem3_regime3_iff_Call {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) :
    (∀ (A : Type) [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A],
      3 ≤ Fintype.card A →
      ((∀ (μ : FullSupportPrior Θ) (uS uR : Θ → A → ℝ),
          V_commit S μ uS uR = V_PBE S μ uS uR) ↔ S.SatisfiesCall) ∧
      ((∃ (μ : FullSupportPrior Θ), ∀ (uS uR : Θ → A → ℝ),
          V_commit S μ uS uR = V_PBE S μ uS uR) ↔ S.SatisfiesCall)) ∧
    (((∀ (μ : FullSupportPrior Θ) (v b : Θ → UnitInterval),
        V_commit S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
          (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2) =
        V_PBE S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
          (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2)) ↔ S.SatisfiesCall) ∧
     ((∃ (μ : FullSupportPrior Θ), ∀ (v b : Θ → UnitInterval),
        V_commit S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
          (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2) =
        V_PBE S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
          (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2)) ↔ S.SatisfiesCall)) :=
  ⟨fun A _ _ _ _ hA => theorem3_U_all (A := A) hA S, theorem3_U_1D_quad_bias S⟩

/-! ## Section 6: Proposition 4 (Pure-Sender PBE vs. Mixed PBE in Regime I) -/

/-- Binary acceptance sender utility `uS(a) = 1` iff `a = true`. -/
def uS_bin (a : Bool) : ℝ := if a then 1 else 0

/-- Binary acceptance receiver utility `uR(θ, a) = v θ` if `a = true`, else `0`. -/
def uR_bin {Θ : Type*} (v : Θ → ℝ) (θ : Θ) (a : Bool) : ℝ := if a then v θ else 0

/-- Acceptance probability `p(ν) = E_{a ~ ν}[1_{a = true}] ∈ [0, 1]`. -/
noncomputable def accProb (ν : ProbMeas Bool) : ℝ := expU ν uS_bin

private lemma accProb_nonneg (ν : ProbMeas Bool) : 0 ≤ accProb ν :=
  const_le_expU ν
    (integrable_of_bounded_measurable ν Measurable.of_discrete (B := 1) fun a => by
      cases a <;> simp [uS_bin])
    fun a => by cases a <;> simp [uS_bin]

private lemma accProb_le_one (ν : ProbMeas Bool) : accProb ν ≤ 1 :=
  expU_le_const ν
    (integrable_of_bounded_measurable ν Measurable.of_discrete (B := 1) fun a => by
      cases a <;> simp [uS_bin])
    fun a => by cases a <;> simp [uS_bin]

private lemma accProb_dirac_true : accProb (diracProb true) = 1 := by
  simp [accProb, expU_dirac, uS_bin]

private lemma accProb_dirac_false : accProb (diracProb false) = 0 := by
  simp [accProb, expU_dirac, uS_bin]

private lemma expU_uR_bin {Θ : Type*} (v : Θ → ℝ) (θ : Θ) (ν : ProbMeas Bool) :
    expU ν (uR_bin v θ) = v θ * accProb ν := by
  have hfun : uR_bin v θ = fun a => v θ * uS_bin a := by
    funext a; cases a <;> simp [uR_bin, uS_bin]
  rw [hfun, accProb, expU_const_mul]

private lemma bin_seq_rat_pos {Θ : Type*} [Fintype Θ] {v : Θ → ℝ} {β : Θ → ℝ} {ν : ProbMeas Bool}
    (hopt : ∀ ν' : ProbMeas Bool,
      ∑ θ, β θ * expU ν' (uR_bin v θ) ≤ ∑ θ, β θ * expU ν (uR_bin v θ))
    (hpos : 0 < ∑ θ, β θ * v θ) :
    accProb ν = 1 := by
  have h1 := hopt (diracProb true)
  simp_rw [expU_uR_bin, accProb_dirac_true, mul_one, ← mul_assoc, ← Finset.sum_mul] at h1
  have hle : accProb ν ≤ 1 := accProb_le_one ν
  nlinarith

private lemma bin_seq_rat_neg {Θ : Type*} [Fintype Θ] {v : Θ → ℝ} {β : Θ → ℝ} {ν : ProbMeas Bool}
    (hopt : ∀ ν' : ProbMeas Bool,
      ∑ θ, β θ * expU ν' (uR_bin v θ) ≤ ∑ θ, β θ * expU ν (uR_bin v θ))
    (hneg : ∑ θ, β θ * v θ < 0) :
    accProb ν = 0 := by
  have h1 := hopt (diracProb false)
  simp_rw [expU_uR_bin, accProb_dirac_false, mul_zero, ← mul_assoc, ← Finset.sum_mul] at h1
  simp only [Finset.sum_const_zero] at h1
  have hnn : 0 ≤ accProb ν := accProb_nonneg ν
  nlinarith

private lemma bin_seq_rat_nonneg {Θ : Type*} [Fintype Θ] {v : Θ → ℝ} {β : Θ → ℝ} {ν : ProbMeas Bool}
    (hopt : ∀ ν' : ProbMeas Bool,
      ∑ θ, β θ * expU ν' (uR_bin v θ) ≤ ∑ θ, β θ * expU ν (uR_bin v θ)) :
    0 ≤ (∑ θ, β θ * v θ) * accProb ν := by
  have h1 := hopt (diracProb false)
  simp_rw [expU_uR_bin, accProb_dirac_false, mul_zero, ← mul_assoc, ← Finset.sum_mul] at h1
  simpa using h1

private lemma extract_pure_fn {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] {S : EvidenceStruct Θ E} {σ : Θ → E → ℝ}
    (hpure : IsPureSenderStrategy S σ) :
    ∃ f : Θ → E, (∀ θ, f θ ∈ S.M θ) ∧ σ = pureStrat f := by
  choose f hfM hf_eq using hpure.2
  refine ⟨f, hfM, ?_⟩
  funext θ e; exact hf_eq θ e

/-! ### Proposition 4(1a): Normal 3-type structure `F3_normal` (`V_pure_PBE = ⊥ < 1 = V_commit = V_PBE`) -/

/-- Normal 3-type evidence structure `F_3 = {{0}, {0,1}, {0,2}}`. -/
def F3_normal : EvidenceStruct (Fin 3) (Fin 3) where
  M
    | 0 => {0, 1, 2}
    | 1 => {1}
    | 2 => {2}
  nonempty_M
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
  effective
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩

/-- Payoff vector `v_3 = (-30, 33/2, 33/2)` so `w = μ * v_3 = (-10, 11/2, 11/2)` under uniform prior. -/
noncomputable def v3_prop4 : Fin 3 → ℝ
  | 0 => -30
  | 1 => 33 / 2
  | 2 => 33 / 2

lemma F3_normal_isNormal : F3_normal.IsNormal := by
  intro θ; fin_cases θ
  · refine ⟨0, by decide, fun θ' h' => ?_⟩
    fin_cases θ' <;> simp [F3_normal] at h' ⊢
  · refine ⟨1, by decide, fun θ' h' => ?_⟩
    fin_cases θ' <;> simp [F3_normal] at h' ⊢
  · refine ⟨2, by decide, fun θ' h' => ?_⟩
    fin_cases θ' <;> simp [F3_normal] at h' ⊢

private lemma F3_normal_no_pure_pbe :
    ¬ ∃ σ g β, IsPurePBE F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) σ g β := by
  rintro ⟨σ, g, β, hpbe, hpure⟩
  obtain ⟨f, hfM, rfl⟩ := extract_pure_fn hpure
  have hf1 : f 1 = 1 := by
    have h := hfM 1; simp [F3_normal] at h; exact h
  have hf2 : f 2 = 2 := by
    have h := hfM 2; simp [F3_normal] at h; exact h
  have hμ_val : ∀ θ : Fin 3, (uniformPrior (Fin 3)).μ θ = 1 / 3 := fun θ => by
    simp [uniformPrior]
  -- Helper: Bayes weight on message e
  have hbayes_sum : ∀ e : Fin 3, 0 < ∑ θ : Fin 3, (uniformPrior (Fin 3)).μ θ * pureStrat f θ e →
      ∑ θ : Fin 3, β e θ * v3_prop4 θ =
      (∑ θ : Fin 3, (if e = f θ then v3_prop4 θ else 0)) /
      (∑ θ : Fin 3, (if e = f θ then (1 : ℝ) else 0)) := fun e hpos => by
    have h1 : ∑ θ : Fin 3, β e θ * v3_prop4 θ =
        (∑ θ : Fin 3, ((uniformPrior (Fin 3)).μ θ * pureStrat f θ e) * v3_prop4 θ) /
        (∑ θ' : Fin 3, (uniformPrior (Fin 3)).μ θ' * pureStrat f θ' e) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun θ _ => by rw [hpbe.2.2.1 e hpos θ]; ring
    rw [h1]
    have hnum : ∑ θ : Fin 3, ((uniformPrior (Fin 3)).μ θ * pureStrat f θ e) * v3_prop4 θ =
        (1 / 3 : ℝ) * ∑ θ : Fin 3, (if e = f θ then v3_prop4 θ else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ => by
        rw [hμ_val θ]; unfold pureStrat; split_ifs <;> ring
    have hden : ∑ θ' : Fin 3, (uniformPrior (Fin 3)).μ θ' * pureStrat f θ' e =
        (1 / 3 : ℝ) * ∑ θ' : Fin 3, (if e = f θ' then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ' _ => by
        rw [hμ_val θ']; unfold pureStrat; split_ifs <;> ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
  -- Case split on f 0 : Fin 3
  have h0_cases : f 0 = 0 ∨ f 0 = 1 ∨ f 0 = 2 := by omega
  rcases h0_cases with hf0 | hf0 | hf0
  · -- f 0 = 0: e=0 gets {-30} -> p 0 = 0; e=1 gets {33/2} -> p 1 = 1; type 0 deviates to 1!
    have hpos0 : 0 < ∑ θ : Fin 3, (uniformPrior (Fin 3)).μ θ * pureStrat f θ 0 := by
      rw [Fin.sum_univ_three]; simp [hμ_val, pureStrat, hf0, hf1, hf2]
    have hpos1 : 0 < ∑ θ : Fin 3, (uniformPrior (Fin 3)).μ θ * pureStrat f θ 1 := by
      rw [Fin.sum_univ_three]; simp [hμ_val, pureStrat, hf0, hf1, hf2]
    have hneg0 : ∑ θ : Fin 3, β 0 θ * v3_prop4 θ < 0 := by
      rw [hbayes_sum 0 hpos0, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [hf0, hf1, hf2, v3_prop4]
    have hgt1 : 0 < ∑ θ : Fin 3, β 1 θ * v3_prop4 θ := by
      rw [hbayes_sum 1 hpos1, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [hf0, hf1, hf2, v3_prop4]
    have hp0 : accProb (g 0) = 0 := bin_seq_rat_neg (hpbe.2.2.2 0) hneg0
    have hp1 : accProb (g 1) = 1 := bin_seq_rat_pos (hpbe.2.2.2 1) hgt1
    have hic := hpbe.1.2 0 0 (by simp [pureStrat, hf0]) 1 (by decide)
    change accProb (g 1) ≤ accProb (g 0) at hic
    linarith
  · -- f 0 = 1: e=1 gets {-30, 33/2} -> p 1 = 0; e=2 gets {33/2} -> p 2 = 1; type 0 deviates to 2!
    have hpos1 : 0 < ∑ θ : Fin 3, (uniformPrior (Fin 3)).μ θ * pureStrat f θ 1 := by
      rw [Fin.sum_univ_three]; simp [hμ_val, pureStrat, hf0, hf1, hf2]
    have hpos2 : 0 < ∑ θ : Fin 3, (uniformPrior (Fin 3)).μ θ * pureStrat f θ 2 := by
      rw [Fin.sum_univ_three]; simp [hμ_val, pureStrat, hf0, hf1, hf2]
    have hneg1 : ∑ θ : Fin 3, β 1 θ * v3_prop4 θ < 0 := by
      rw [hbayes_sum 1 hpos1, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [hf0, hf1, hf2, v3_prop4]; norm_num
    have hgt2 : 0 < ∑ θ : Fin 3, β 2 θ * v3_prop4 θ := by
      rw [hbayes_sum 2 hpos2, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [hf0, hf1, hf2, v3_prop4]
    have hp1 : accProb (g 1) = 0 := bin_seq_rat_neg (hpbe.2.2.2 1) hneg1
    have hp2 : accProb (g 2) = 1 := bin_seq_rat_pos (hpbe.2.2.2 2) hgt2
    have hic := hpbe.1.2 0 1 (by simp [pureStrat, hf0]) 2 (by decide)
    change accProb (g 2) ≤ accProb (g 1) at hic
    linarith
  · -- f 0 = 2: e=2 gets {-30, 33/2} -> p 2 = 0; e=1 gets {33/2} -> p 1 = 1; type 0 deviates to 1!
    have hpos1 : 0 < ∑ θ : Fin 3, (uniformPrior (Fin 3)).μ θ * pureStrat f θ 1 := by
      rw [Fin.sum_univ_three]; simp [hμ_val, pureStrat, hf0, hf1, hf2]
    have hpos2 : 0 < ∑ θ : Fin 3, (uniformPrior (Fin 3)).μ θ * pureStrat f θ 2 := by
      rw [Fin.sum_univ_three]; simp [hμ_val, pureStrat, hf0, hf1, hf2]
    have hgt1 : 0 < ∑ θ : Fin 3, β 1 θ * v3_prop4 θ := by
      rw [hbayes_sum 1 hpos1, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [hf0, hf1, hf2, v3_prop4]
    have hneg2 : ∑ θ : Fin 3, β 2 θ * v3_prop4 θ < 0 := by
      rw [hbayes_sum 2 hpos2, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [hf0, hf1, hf2, v3_prop4]; norm_num
    have hp1 : accProb (g 1) = 1 := bin_seq_rat_pos (hpbe.2.2.2 1) hgt1
    have hp2 : accProb (g 2) = 0 := bin_seq_rat_neg (hpbe.2.2.2 2) hneg2
    have hic := hpbe.1.2 0 2 (by simp [pureStrat, hf0]) 1 (by decide)
    change accProb (g 1) ≤ accProb (g 2) at hic
    linarith

private lemma F3_normal_values :
    V_pure_PBE F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) = ⊥ ∧
    V_commit F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) = (1 : EReal) ∧
    V_PBE F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) = (1 : EReal) := by
  have hbot : V_pure_PBE F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) = ⊥ := by
    unfold V_pure_PBE
    have hempty : { v : EReal | ∃ σ g β,
        IsPurePBE F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) σ g β ∧
        v = (receiverPayoff (uniformPrior (Fin 3)) (uR_bin v3_prop4) g σ : EReal) } = ∅ := by
      ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨σ, g, β, hp, _⟩; exact F3_normal_no_pure_pbe ⟨σ, g, β, hp⟩
    rw [hempty, sSup_empty]
  -- Explicit mixed PBE achieving payoff 1:
  let σ : Fin 3 → Fin 3 → ℝ := fun θ e =>
    if θ = 0 then (if e = 0 then 0 else 1 / 2)
    else if θ = 1 then (if e = 1 then 1 else 0)
    else (if e = 2 then 1 else 0)
  let g : Fin 3 → ProbMeas Bool := fun e => if e = 0 then diracProb false else diracProb true
  let β : Fin 3 → Fin 3 → ℝ := fun e θ =>
    if e = 0 then (if θ = 0 then 1 else 0)
    else if e = 1 then (if θ = 0 then 1 / 3 else if θ = 1 then 2 / 3 else 0)
    else (if θ = 0 then 1 / 3 else if θ = 2 then 2 / 3 else 0)
  have hμ_val : ∀ θ : Fin 3, (uniformPrior (Fin 3)).μ θ = 1 / 3 := fun θ => by
    simp [uniformPrior]
  have hpbe : IsPBE F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) σ g β := by
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro θ e; simp only [σ]; split_ifs <;> norm_num
    · intro θ; rw [Fin.sum_univ_three]; fin_cases θ <;> simp [σ] <;> norm_num
    · intro θ e hnot
      simp only [σ]
      rcases (by omega : θ = 0 ∨ θ = 1 ∨ θ = 2) with rfl | rfl | rfl
      · exfalso; apply hnot; fin_cases e <;> decide
      · have he1 : e ≠ 1 := by rintro rfl; exact hnot (by decide)
        simp [he1]
      · have he2 : e ≠ 2 := by rintro rfl; exact hnot (by decide)
        simp [he2]
    · intro θ e hpos e' _
      have he_ne0 : e ≠ 0 := by
        rintro rfl
        rcases (by omega : θ = 0 ∨ θ = 1 ∨ θ = 2) with rfl | rfl | rfl <;>
          simp [σ] at hpos
      change accProb (g e') ≤ accProb (g e)
      simp only [g, if_neg he_ne0, accProb_dirac_true]
      exact accProb_le_one (g e')
    · intro e θ; simp only [β]; split_ifs <;> norm_num
    · intro e; rw [Fin.sum_univ_three]; fin_cases e <;> simp [β] <;> norm_num
    · intro e θ hnot
      simp only [β]
      rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
      · have hθ0 : θ ≠ 0 := by rintro rfl; exact hnot (by decide)
        simp [hθ0]
      · have hθ0 : θ ≠ 0 := by rintro rfl; exact hnot (by decide)
        have hθ1 : θ ≠ 1 := by rintro rfl; exact hnot (by decide)
        simp [hθ0, hθ1]
      · have hθ0 : θ ≠ 0 := by rintro rfl; exact hnot (by decide)
        have hθ2 : θ ≠ 2 := by rintro rfl; exact hnot (by decide)
        simp [hθ0, hθ2]
    · intro e hpos θ
      rw [Fin.sum_univ_three] at hpos ⊢
      rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
      · simp [hμ_val, σ] at hpos
      · rcases (by omega : θ = 0 ∨ θ = 1 ∨ θ = 2) with rfl | rfl | rfl <;>
          simp [hμ_val, σ, β] <;> norm_num
      · rcases (by omega : θ = 0 ∨ θ = 1 ∨ θ = 2) with rfl | rfl | rfl <;>
          simp [hμ_val, σ, β] <;> norm_num
    · intro e ν
      simp_rw [expU_uR_bin, ← mul_assoc, ← Finset.sum_mul]
      have h0 := accProb_nonneg ν
      have h1 := accProb_le_one ν
      rw [Fin.sum_univ_three]
      fin_cases e
      · simp [β, g, v3_prop4, accProb_dirac_false]; nlinarith
      · simp [β, g, v3_prop4, accProb_dirac_true]; nlinarith
      · simp [β, g, v3_prop4, accProb_dirac_true]; nlinarith
  have hpay1 : receiverPayoff (uniformPrior (Fin 3)) (uR_bin v3_prop4) g σ = 1 := by
    unfold receiverPayoff
    simp_rw [expU_uR_bin]
    simp [Fin.sum_univ_three, hμ_val, σ, g, v3_prop4, accProb_dirac_true, accProb_dirac_false]
    norm_num
  -- Commitment upper bound ≤ 1:
  have hopt : ∀ g' σ', IsCommitProfile F3_normal (fun _ => uS_bin) g' σ' →
      receiverPayoff (uniformPrior (Fin 3)) (uR_bin v3_prop4) g' σ' ≤ 1 := by
    intro g' σ' hc'
    let q : Fin 3 → ℝ := fun e => accProb (g' e)
    let U0 : ℝ := ∑ e : Fin 3, σ' 0 e * q e
    have hU0_ge : ∀ e' : Fin 3, q e' ≤ U0 := fun e' => by
      calc q e' = ∑ e : Fin 3, σ' 0 e * q e' := by rw [← Finset.sum_mul, hc'.1.2.1 0, one_mul]
        _ ≤ ∑ e : Fin 3, σ' 0 e * q e := by
            refine Finset.sum_le_sum fun e _ => ?_
            by_cases hpos : 0 < σ' 0 e
            · have hic := hc'.2 0 e hpos e' (by fin_cases e' <;> decide)
              exact mul_le_mul_of_nonneg_left hic hpos.le
            · have h0 : σ' 0 e = 0 := le_antisymm (not_lt.mp hpos) (hc'.1.1 0 e)
              simp [h0]
    have hU0_le1 : U0 ≤ 1 := by
      calc U0 ≤ ∑ e : Fin 3, σ' 0 e * 1 :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (accProb_le_one (g' e)) (hc'.1.1 0 e)
        _ = 1 := by simp [hc'.1.2.1 0]
    have hσ1_0 : σ' 1 0 = 0 := hc'.1.2.2 1 0 (by decide)
    have hσ1_2 : σ' 1 2 = 0 := hc'.1.2.2 1 2 (by decide)
    have hσ1_1 : σ' 1 1 = 1 := by
      have h := hc'.1.2.1 1; rw [Fin.sum_univ_three] at h; simp [hσ1_0, hσ1_2] at h; exact h
    have hσ2_0 : σ' 2 0 = 0 := hc'.1.2.2 2 0 (by decide)
    have hσ2_1 : σ' 2 1 = 0 := hc'.1.2.2 2 1 (by decide)
    have hσ2_2 : σ' 2 2 = 1 := by
      have h := hc'.1.2.1 2; rw [Fin.sum_univ_three] at h; simp [hσ2_0, hσ2_1] at h; exact h
    have hpay_eq : receiverPayoff (uniformPrior (Fin 3)) (uR_bin v3_prop4) g' σ' =
        -10 * U0 + (11 / 2) * q 1 + (11 / 2) * q 2 := by
      unfold receiverPayoff
      rw [Fin.sum_univ_three]
      simp_rw [Fin.sum_univ_three, expU_uR_bin]
      simp only [hμ_val, v3_prop4, hσ1_0, hσ1_1, hσ1_2, hσ2_0, hσ2_1, hσ2_2, U0, q, Fin.sum_univ_three]
      ring
    linarith [hU0_ge 1, hU0_ge 2, hU0_le1]
  have hvc_le : V_commit F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) ≤ (1 : EReal) := by
    refine sSup_le ?_; rintro v ⟨g', σ', hc', rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hopt g' σ' hc')
  have hvp_ge : (1 : EReal) ≤ V_PBE F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) :=
    le_sSup ⟨σ, g, β, hpbe, by rw [hpay1]; rfl⟩
  have hle := V_PBE_le_V_commit F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4)
  exact ⟨hbot, le_antisymm hvc_le (le_trans hvp_ge hle), le_antisymm (le_trans hle hvc_le) hvp_ge⟩

/-! ### Proposition 4(1b): Normal 4-type structure with grand message `F4_normal` -/

/-- Normal 4-type evidence structure with grand message `F_4 = {{0}, {0,1}, {0,2}, {0,1,2,3}}`. -/
def F4_normal : EvidenceStruct (Fin 4) (Fin 4) where
  M
    | 0 => {0, 1, 2, 3}
    | 1 => {1, 3}
    | 2 => {2, 3}
    | 3 => {3}
  nonempty_M
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
  effective
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩

/-- Payoff vector `v_4 = (-40, 22, 22, -40)` so `w = μ * v_4 = (-10, 11/2, 11/2, -10)` under uniform prior. -/
def v4_prop4 : Fin 4 → ℝ
  | 0 => -40
  | 1 => 22
  | 2 => 22
  | 3 => -40

lemma F4_normal_isNormal : F4_normal.IsNormal := by
  intro θ; fin_cases θ
  · refine ⟨0, by decide, fun θ' h' => ?_⟩
    fin_cases θ' <;> simp [F4_normal] at h' ⊢
  · refine ⟨1, by decide, fun θ' h' => ?_⟩
    fin_cases θ' <;> simp [F4_normal] at h' ⊢ <;> decide
  · refine ⟨2, by decide, fun θ' h' => ?_⟩
    fin_cases θ' <;> simp [F4_normal] at h' ⊢ <;> decide
  · refine ⟨3, by decide, fun θ' h' => ?_⟩
    fin_cases θ' <;> simp [F4_normal] at h' ⊢

private lemma F4_normal_pure_pbe_eq_zero :
    ∀ σ g β, IsPurePBE F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) σ g β →
      receiverPayoff (uniformPrior (Fin 4)) (uR_bin v4_prop4) g σ = 0 := by
  intro σ g β ⟨hpbe, hpure⟩
  obtain ⟨f, hfM, rfl⟩ := extract_pure_fn hpure
  have hf3 : f 3 = 3 := by
    have h := hfM 3; simp [F4_normal] at h; exact h
  have hμ_val : ∀ θ : Fin 4, (uniformPrior (Fin 4)).μ θ = 1 / 4 := fun θ => by
    simp [uniformPrior]
  -- Key claim: accProb (g (f 0)) = 0!
  have hp0 : accProb (g (f 0)) = 0 := by
    by_contra hne
    have hp_pos : 0 < accProb (g (f 0)) := lt_of_le_of_ne (accProb_nonneg _) (Ne.symm hne)
    set e₀ := f 0
    have hmass_pos : 0 < ∑ θ : Fin 4, (uniformPrior (Fin 4)).μ θ * pureStrat f θ e₀ := by
      have h0_pos : 0 < (uniformPrior (Fin 4)).μ 0 * pureStrat f 0 e₀ := by
        simp [hμ_val, pureStrat, e₀]
      refine lt_of_lt_of_le h0_pos ?_
      exact Finset.single_le_sum (fun θ _ => mul_nonneg ((uniformPrior (Fin 4)).nonneg θ)
        (hpbe.1.1.1 θ e₀)) (Finset.mem_univ 0)
    have hsr := bin_seq_rat_nonneg (hpbe.2.2.2 e₀)
    have hβ_nn : 0 ≤ ∑ θ : Fin 4, β e₀ θ * v4_prop4 θ := by nlinarith
    have hnum_nn : 0 ≤ ∑ θ : Fin 4, (if e₀ = f θ then v4_prop4 θ else 0) := by
      have h1 : ∑ θ : Fin 4, β e₀ θ * v4_prop4 θ =
          ((1 / 4 : ℝ) * ∑ θ : Fin 4, (if e₀ = f θ then v4_prop4 θ else 0)) /
          (∑ θ' : Fin 4, (uniformPrior (Fin 4)).μ θ' * pureStrat f θ' e₀) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [hpbe.2.2.1 e₀ hmass_pos θ, hμ_val θ]
        unfold pureStrat; split_ifs <;> ring
      rw [h1, div_nonneg_iff] at hβ_nn
      rcases hβ_nn with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
    -- Every choice of e₀ ∈ Fin 4 yields a strictly negative sum!
    have h1_not0 : f 1 ≠ 0 := by intro h; have := hfM 1; rw [h] at this; simp [F4_normal] at this
    have h1_not2 : f 1 ≠ 2 := by intro h; have := hfM 1; rw [h] at this; simp [F4_normal] at this
    have h2_not0 : f 2 ≠ 0 := by intro h; have := hfM 2; rw [h] at this; simp [F4_normal] at this
    have h2_not1 : f 2 ≠ 1 := by intro h; have := hfM 2; rw [h] at this; simp [F4_normal] at this
    have he0_cases : e₀ = 0 ∨ e₀ = 1 ∨ e₀ = 2 ∨ e₀ = 3 := by omega
    rw [Fin.sum_univ_four] at hnum_nn
    simp only [v4_prop4, hf3] at hnum_nn
    rcases he0_cases with he | he | he | he
    · have h0 : e₀ = f 0 := rfl
      rw [if_pos h0] at hnum_nn
      rw [he] at hnum_nn
      simp only [h1_not0.symm, h2_not0.symm, if_false, show (0 : Fin 4) ≠ 3 by decide] at hnum_nn
      linarith
    · have h0 : e₀ = f 0 := rfl
      rw [if_pos h0] at hnum_nn
      rw [he] at hnum_nn
      simp only [h2_not1.symm, if_false, show (1 : Fin 4) ≠ 3 by decide] at hnum_nn
      split_ifs at hnum_nn <;> linarith
    · have h0 : e₀ = f 0 := rfl
      rw [if_pos h0] at hnum_nn
      rw [he] at hnum_nn
      simp only [h1_not2.symm, if_false, show (2 : Fin 4) ≠ 3 by decide] at hnum_nn
      split_ifs at hnum_nn <;> linarith
    · have h0 : e₀ = f 0 := rfl
      rw [if_pos h0] at hnum_nn
      rw [he] at hnum_nn
      simp only [if_true] at hnum_nn
      split_ifs at hnum_nn <;> linarith
  -- By sender IC for type 0 (who has all messages in M 0), accProb (g e) = 0 for all e!
  have hp_all : ∀ e : Fin 4, accProb (g e) = 0 := fun e => by
    have hic := hpbe.1.2 0 (f 0) (by simp [pureStrat]) e (by fin_cases e <;> decide)
    change accProb (g e) ≤ accProb (g (f 0)) at hic
    linarith [accProb_nonneg (g e)]
  rw [receiverPayoff_pureStrat]
  exact Finset.sum_eq_zero fun θ _ => by rw [expU_uR_bin, hp_all (f θ)]; ring

private lemma F4_normal_values :
    V_pure_PBE F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) = (0 : EReal) ∧
    V_commit F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) = (1 : EReal) ∧
    V_PBE F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) = (1 : EReal) := by
  have hμ_val : ∀ θ : Fin 4, (uniformPrior (Fin 4)).μ θ = 1 / 4 := fun θ => by
    simp [uniformPrior]
  -- 1. Pure PBE achieving 0 (all types send grand message 3, receiver rejects everything)
  let f_pool : Fin 4 → Fin 4 := fun _ => 3
  let g_rej : Fin 4 → ProbMeas Bool := fun _ => diracProb false
  let β_pool : Fin 4 → Fin 4 → ℝ := fun e θ =>
    if e = 3 then 1 / 4 else if θ = 0 then 1 else 0
  have hpure_pbe : IsPurePBE F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4)
      (pureStrat f_pool) g_rej β_pool := by
    refine ⟨⟨⟨(isPureSenderStrategy_pureStrat F4_normal f_pool (fun θ => by fin_cases θ <;> decide)).1,
      fun θ e _ e' _ => by simp [g_rej, expU_dirac, uS_bin]⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩,
      isPureSenderStrategy_pureStrat F4_normal f_pool (fun θ => by fin_cases θ <;> decide)⟩
    · intro e θ; simp only [β_pool]; split_ifs <;> norm_num
    · intro e; rw [Fin.sum_univ_four]; fin_cases e <;> simp [β_pool] <;> norm_num
    · intro e θ hnot
      simp only [β_pool]
      by_cases he3 : e = 3
      · subst he3; exfalso; apply hnot; fin_cases θ <;> decide
      · have hθ0 : θ ≠ 0 := by
          rintro rfl; apply hnot; fin_cases e <;> decide
        simp [he3, hθ0]
    · intro e hpos θ
      rw [Fin.sum_univ_four] at hpos ⊢
      by_cases he3 : e = 3
      · subst he3; simp only [hμ_val, pureStrat, f_pool, β_pool, if_true]; norm_num
      · simp [hμ_val, pureStrat, f_pool, he3] at hpos
    · intro e ν
      simp_rw [expU_uR_bin, ← mul_assoc, ← Finset.sum_mul]
      have h0 := accProb_nonneg ν
      rw [Fin.sum_univ_four]
      fin_cases e <;> simp [β_pool, g_rej, v4_prop4, accProb_dirac_false] <;> nlinarith
  have hpay0 : receiverPayoff (uniformPrior (Fin 4)) (uR_bin v4_prop4) g_rej (pureStrat f_pool) = 0 := by
    rw [receiverPayoff_pureStrat]
    exact Finset.sum_eq_zero fun θ _ => by simp [expU_uR_bin, g_rej, accProb_dirac_false]
  have hpure_val : V_pure_PBE F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) = (0 : EReal) := by
    apply le_antisymm
    · refine sSup_le ?_; rintro v ⟨σ, g, β, hp, rfl⟩
      rw [F4_normal_pure_pbe_eq_zero σ g β hp]; rfl
    · exact le_sSup ⟨pureStrat f_pool, g_rej, β_pool, hpure_pbe, by rw [hpay0]; rfl⟩
  -- 2. Mixed PBE achieving 1 (type 0 splits 1/2, 1/2 on 1 and 2; type 3 sends 3)
  let σ : Fin 4 → Fin 4 → ℝ := fun θ e =>
    if θ = 0 then (if e = 1 ∨ e = 2 then 1 / 2 else 0)
    else if θ = 1 then (if e = 1 then 1 else 0)
    else if θ = 2 then (if e = 2 then 1 else 0)
    else (if e = 3 then 1 else 0)
  let g : Fin 4 → ProbMeas Bool := fun e =>
    if e = 1 ∨ e = 2 then diracProb true else diracProb false
  let β : Fin 4 → Fin 4 → ℝ := fun e θ =>
    if e = 0 then (if θ = 0 then 1 else 0)
    else if e = 1 then (if θ = 0 then 1 / 3 else if θ = 1 then 2 / 3 else 0)
    else if e = 2 then (if θ = 0 then 1 / 3 else if θ = 2 then 2 / 3 else 0)
    else (if θ = 3 then 1 else 0)
  have hpbe : IsPBE F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) σ g β := by
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro θ e; simp only [σ]; split_ifs <;> norm_num
    · intro θ; rw [Fin.sum_univ_four]; fin_cases θ <;> simp [σ] <;> norm_num
    · intro θ e hnot
      simp only [σ]
      rcases (by omega : θ = 0 ∨ θ = 1 ∨ θ = 2 ∨ θ = 3) with rfl | rfl | rfl | rfl
      · exfalso; apply hnot; fin_cases e <;> decide
      · have he1 : e ≠ 1 := by rintro rfl; exact hnot (by decide)
        simp [he1]
      · have he2 : e ≠ 2 := by rintro rfl; exact hnot (by decide)
        simp [he2]
      · have he3 : e ≠ 3 := by rintro rfl; exact hnot (by decide)
        simp [he3]
    · intro θ e hpos e' he'
      change accProb (g e') ≤ accProb (g e)
      rcases (by omega : θ = 0 ∨ θ = 1 ∨ θ = 2 ∨ θ = 3) with rfl | rfl | rfl | rfl
      · have he12 : e = 1 ∨ e = 2 := by
          simp only [σ, if_true] at hpos; by_contra hno; simp [hno] at hpos
        simp only [g, if_pos he12, accProb_dirac_true]; exact accProb_le_one (g e')
      · have he1 : e = 1 := by by_contra hne; simp [σ, hne] at hpos
        simp only [g, he1, true_or, if_true, accProb_dirac_true]; exact accProb_le_one (g e')
      · have he2 : e = 2 := by by_contra hne; simp [σ, hne] at hpos
        simp only [g, he2, or_true, if_true, accProb_dirac_true]; exact accProb_le_one (g e')
      · have he3 : e = 3 := by by_contra hne; simp [σ, hne] at hpos
        have he'3 : e' = 3 := by simp [F4_normal] at he'; exact he'
        rw [he3, he'3]
    · intro e θ; simp only [β]; split_ifs <;> norm_num
    · intro e; rw [Fin.sum_univ_four]; fin_cases e <;> simp [β] <;> norm_num
    · intro e θ hnot
      simp only [β]
      rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl
      · have hθ0 : θ ≠ 0 := by rintro rfl; exact hnot (by decide)
        simp [hθ0]
      · have hθ0 : θ ≠ 0 := by rintro rfl; exact hnot (by decide)
        have hθ1 : θ ≠ 1 := by rintro rfl; exact hnot (by decide)
        simp [hθ0, hθ1]
      · have hθ0 : θ ≠ 0 := by rintro rfl; exact hnot (by decide)
        have hθ2 : θ ≠ 2 := by rintro rfl; exact hnot (by decide)
        simp [hθ0, hθ2]
      · exfalso; apply hnot; fin_cases θ <;> decide
    · intro e hpos θ
      rw [Fin.sum_univ_four] at hpos ⊢
      rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl
      · simp [hμ_val, σ] at hpos
      · rcases (by omega : θ = 0 ∨ θ = 1 ∨ θ = 2 ∨ θ = 3) with rfl | rfl | rfl | rfl <;>
          simp [hμ_val, σ, β] <;> norm_num
      · rcases (by omega : θ = 0 ∨ θ = 1 ∨ θ = 2 ∨ θ = 3) with rfl | rfl | rfl | rfl <;>
          simp [hμ_val, σ, β] <;> norm_num
      · rcases (by omega : θ = 0 ∨ θ = 1 ∨ θ = 2 ∨ θ = 3) with rfl | rfl | rfl | rfl <;>
          simp [hμ_val, σ, β] <;> norm_num
    · intro e ν
      simp_rw [expU_uR_bin, ← mul_assoc, ← Finset.sum_mul]
      have h0 := accProb_nonneg ν
      have h1 := accProb_le_one ν
      rw [Fin.sum_univ_four]
      fin_cases e
      · simp [β, g, v4_prop4, accProb_dirac_false]; nlinarith
      · simp [β, g, v4_prop4, accProb_dirac_true]; nlinarith
      · simp [β, g, v4_prop4, accProb_dirac_true]; nlinarith
      · simp [β, g, v4_prop4, accProb_dirac_false]; nlinarith
  have hpay1 : receiverPayoff (uniformPrior (Fin 4)) (uR_bin v4_prop4) g σ = 1 := by
    unfold receiverPayoff
    simp_rw [expU_uR_bin]
    simp [Fin.sum_univ_four, hμ_val, σ, g, v4_prop4, accProb_dirac_true, accProb_dirac_false]
    norm_num
  -- 3. Commitment upper bound ≤ 1:
  have hopt : ∀ g' σ', IsCommitProfile F4_normal (fun _ => uS_bin) g' σ' →
      receiverPayoff (uniformPrior (Fin 4)) (uR_bin v4_prop4) g' σ' ≤ 1 := by
    intro g' σ' hc'
    let q : Fin 4 → ℝ := fun e => accProb (g' e)
    let U : Fin 4 → ℝ := fun θ => ∑ e : Fin 4, σ' θ e * q e
    have hU0_ge : ∀ e' : Fin 4, q e' ≤ U 0 := fun e' => by
      calc q e' = ∑ e : Fin 4, σ' 0 e * q e' := by rw [← Finset.sum_mul, hc'.1.2.1 0, one_mul]
        _ ≤ ∑ e : Fin 4, σ' 0 e * q e := by
            refine Finset.sum_le_sum fun e _ => ?_
            by_cases hpos : 0 < σ' 0 e
            · exact mul_le_mul_of_nonneg_left (hc'.2 0 e hpos e' (by fin_cases e' <;> decide)) hpos.le
            · have h0 : σ' 0 e = 0 := le_antisymm (not_lt.mp hpos) (hc'.1.1 0 e)
              simp [h0]
    have hU_le_U0 : ∀ θ : Fin 4, U θ ≤ U 0 := fun θ => by
      calc U θ ≤ ∑ e : Fin 4, σ' θ e * U 0 :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hU0_ge e) (hc'.1.1 θ e)
        _ = U 0 := by rw [← Finset.sum_mul, hc'.1.2.1 θ, one_mul]
    have hU0_le1 : U 0 ≤ 1 := by
      calc U 0 ≤ ∑ e : Fin 4, σ' 0 e * 1 :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (accProb_le_one (g' e)) (hc'.1.1 0 e)
        _ = 1 := by simp [hc'.1.2.1 0]
    have hU3_nn : 0 ≤ U 3 :=
      Finset.sum_nonneg fun e _ => mul_nonneg (hc'.1.1 3 e) (accProb_nonneg (g' e))
    have hpay_eq : receiverPayoff (uniformPrior (Fin 4)) (uR_bin v4_prop4) g' σ' =
        -10 * U 0 + (11 / 2) * U 1 + (11 / 2) * U 2 - 10 * U 3 := by
      unfold receiverPayoff
      rw [Fin.sum_univ_four]
      simp_rw [Fin.sum_univ_four, expU_uR_bin]
      simp only [hμ_val, v4_prop4, U, q, Fin.sum_univ_four]
      ring
    linarith [hU_le_U0 1, hU_le_U0 2, hU0_le1, hU3_nn]
  have hvc_le : V_commit F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) ≤ (1 : EReal) := by
    refine sSup_le ?_; rintro v ⟨g', σ', hc', rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hopt g' σ' hc')
  have hvp_ge : (1 : EReal) ≤ V_PBE F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) :=
    le_sSup ⟨σ, g, β, hpbe, by rw [hpay1]; rfl⟩
  have hle := V_PBE_le_V_commit F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4)
  exact ⟨hpure_val, le_antisymm hvc_le (le_trans hvp_ge hle), le_antisymm (le_trans hle hvc_le) hvp_ge⟩

/-! ### Proposition 4(2): Laminarity implies `V_pure_PBE = V_commit` in Binary Acceptance -/

/-- Layer-cake peeling bound: for any `q : E → ℝ` with `0 ≤ q e ≤ B`, the weighted sum of
type-wise maxima `∑ θ, w θ * max_{e ∈ M θ} q e` is bounded by `B * max_{A ⊆ E} ∑_{θ ∈ T(A)} w θ`. -/
private lemma peel_layer_cake {Θ E : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (w : Θ → ℝ)
    {W_star : ℝ} (hW : ∀ A : Finset E, ∑ θ ∈ A.biUnion S.Minv, w θ ≤ W_star) :
    ∀ (n : ℕ) (B : ℝ) (q : E → ℝ) (U : Θ → ℝ),
      0 ≤ B → (∀ e, 0 ≤ q e ∧ q e ≤ B) →
      (Finset.univ.filter (fun e => 0 < q e)).card ≤ n →
      (∀ θ, (∀ e ∈ S.M θ, q e ≤ U θ) ∧ ∃ e ∈ S.M θ, U θ = q e) →
      ∑ θ, w θ * U θ ≤ B * W_star := by
  have hW_nn : 0 ≤ W_star := by simpa using hW ∅
  intro n
  induction n with
  | zero =>
    intro B q U hB hq hcard hU
    have hq0 : ∀ e, q e = 0 := fun e => by
      by_contra hne
      have hpos : 0 < q e := lt_of_le_of_ne (hq e).1 (Ne.symm hne)
      have hmem : e ∈ Finset.univ.filter (fun e => 0 < q e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      have := Finset.card_pos.mpr ⟨e, hmem⟩
      omega
    have hU0 : ∀ θ, U θ = 0 := fun θ => by
      obtain ⟨e, _, heq⟩ := (hU θ).2; rw [heq, hq0 e]
    simp only [hU0, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg hB hW_nn
  | succ n ih =>
    intro B q U hB hq hcard hU
    let Spos : Finset E := Finset.univ.filter (fun e => 0 < q e)
    by_cases hempty : Spos = ∅
    · have hcard0 : Spos.card ≤ 0 := by rw [hempty]; simp
      have hq0 : ∀ e, q e = 0 := fun e => by
        by_contra hne
        have hpos : 0 < q e := lt_of_le_of_ne (hq e).1 (Ne.symm hne)
        have hmem : e ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        rw [hempty] at hmem; exact absurd hmem (Finset.notMem_empty e)
      have hU0 : ∀ θ, U θ = 0 := fun θ => by
        obtain ⟨e, _, heq⟩ := (hU θ).2; rw [heq, hq0 e]
      simp only [hU0, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg hB hW_nn
    · have hne : Spos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨e_min, he_min_mem, he_min_le⟩ := Finset.exists_min_image Spos q hne
      set t := q e_min
      have ht_pos : 0 < t := (Finset.mem_filter.mp he_min_mem).2
      have ht_leB : t ≤ B := (hq e_min).2
      let q' : E → ℝ := fun e => if e ∈ Spos then q e - t else 0
      let Tpos : Finset Θ := Spos.biUnion S.Minv
      let U' : Θ → ℝ := fun θ => if θ ∈ Tpos then U θ - t else 0
      have hq'_bnd : ∀ e, 0 ≤ q' e ∧ q' e ≤ B - t := fun e => by
        simp only [q']; split_ifs with h
        · exact ⟨sub_nonneg.mpr (he_min_le e h), by linarith [(hq e).2]⟩
        · exact ⟨le_rfl, sub_nonneg.mpr ht_leB⟩
      have hcard' : (Finset.univ.filter (fun e => 0 < q' e)).card ≤ n := by
        have hsub : Finset.univ.filter (fun e => 0 < q' e) ⊆ Spos.erase e_min := by
          intro e he
          have hpos : 0 < q' e := (Finset.mem_filter.mp he).2
          have hin : e ∈ Spos := by
            by_contra hnot; simp [q', hnot] at hpos
          have hne_min : e ≠ e_min := by
            rintro rfl; simp [q', hin, t] at hpos
          exact Finset.mem_erase.mpr ⟨hne_min, hin⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem he_min_mem] at h1
        have hcard_spos : Spos.card ≤ n + 1 := hcard
        omega
      have hU'_spec : ∀ θ, (∀ e ∈ S.M θ, q' e ≤ U' θ) ∧ ∃ e ∈ S.M θ, U' θ = q' e := fun θ => by
        by_cases hθ : θ ∈ Tpos
        · obtain ⟨e_s, he_s_pos, hθ_in⟩ := Finset.mem_biUnion.mp hθ
          have hU_ge_t : t ≤ U θ := le_trans (he_min_le e_s he_s_pos) ((hU θ).1 e_s (S.mem_Minv.mp hθ_in))
          obtain ⟨e_max, he_max_M, he_max_eq⟩ := (hU θ).2
          have he_max_pos : e_max ∈ Spos := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by linarith⟩
          refine ⟨fun e he => ?_, ⟨e_max, he_max_M, by simp [U', hθ, q', he_max_pos, he_max_eq]⟩⟩
          simp only [U', if_pos hθ, q']; split_ifs with hin
          · linarith [(hU θ).1 e he]
          · linarith
        · have hno : ∀ e ∈ S.M θ, e ∉ Spos := fun e he hin =>
            hθ (Finset.mem_biUnion.mpr ⟨e, hin, S.mem_Minv.mpr he⟩)
          obtain ⟨e₀, he₀⟩ := S.nonempty_M θ
          refine ⟨fun e he => by simp [U', hθ, q', hno e he],
            ⟨e₀, he₀, by simp [U', hθ, q', hno e₀ he₀]⟩⟩
      have hU_decomp : ∀ θ, U θ = (if θ ∈ Tpos then t else 0) + U' θ := fun θ => by
        by_cases hθ : θ ∈ Tpos
        · simp [U', hθ]
        · have hno : ∀ e ∈ S.M θ, e ∉ Spos := fun e he hin =>
            hθ (Finset.mem_biUnion.mpr ⟨e, hin, S.mem_Minv.mpr he⟩)
          obtain ⟨e_max, he_max_M, he_max_eq⟩ := (hU θ).2
          have hnot_pos : ¬ (0 < q e_max) := fun hp =>
            hno e_max he_max_M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
          have hq0 : q e_max = 0 := le_antisymm (not_lt.mp hnot_pos) (hq e_max).1
          simp [U', hθ, he_max_eq, hq0]
      have hsum_eq : ∑ θ, w θ * U θ = t * (∑ θ ∈ Tpos, w θ) + ∑ θ, w θ * U' θ := by
        have h1 : ∑ θ, w θ * U θ =
            (∑ θ, if θ ∈ Tpos then w θ * t else 0) + ∑ θ, w θ * U' θ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun θ _ => by rw [hU_decomp θ]; split_ifs <;> ring
        rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.sum_mul, mul_comm]
      have hih := ih (B - t) q' U' (sub_nonneg.mpr ht_leB) hq'_bnd hcard' hU'_spec
      have htW : t * (∑ θ ∈ Tpos, w θ) ≤ t * W_star :=
        mul_le_mul_of_nonneg_left (hW Spos) ht_pos.le
      linarith

/-- **Proposition 4(2) (Laminar Pure-PBE Theorem):**
For EVERY laminar finite evidence structure `(Θ, E, M)`, EVERY full-support prior `μ`,
and EVERY binary-acceptance receiver utility `v : Θ → ℝ`, `V_pure_PBE = V_commit`. -/
theorem laminar_pure_pbe_eq_commit {Θ E : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]
    [Fintype E] [DecidableEq E] (S : EvidenceStruct Θ E) (hLam : S.IsLaminar)
    (μ : FullSupportPrior Θ) (v : Θ → ℝ) :
    V_pure_PBE S μ (fun _ => uS_bin) (uR_bin v) = V_commit S μ (fun _ => uS_bin) (uR_bin v) := by
  classical
  let w : Θ → ℝ := fun θ => μ.μ θ * v θ
  let T : Finset E → Finset Θ := fun A => A.biUnion S.Minv
  let val : Finset E → ℝ := fun A => ∑ θ ∈ T A, w θ
  -- Maximize val A over all subsets A ⊆ E.
  obtain ⟨S_star, _, hS_star_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset E).powerset val
      ⟨∅, Finset.empty_mem_powerset _⟩
  have hW_opt : ∀ A : Finset E, val A ≤ val S_star := fun A =>
    hS_star_max A (Finset.mem_powerset.mpr (Finset.subset_univ A))
  let T_star : Finset Θ := T S_star
  -- Replace S_star by S_acc = {e | Minv e ⊆ T_star}.
  let S_acc : Finset E := Finset.univ.filter (fun e => S.Minv e ⊆ T_star)
  have hT_acc : T S_acc = T_star := by
    apply Finset.Subset.antisymm
    · intro θ hθ
      obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp hθ
      exact (Finset.mem_filter.mp he).2 hmem
    · intro θ hθ
      obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp hθ
      refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmem⟩
      intro θ' hθ'; exact Finset.mem_biUnion.mpr ⟨e, he, hθ'⟩
  -- Part A: Inclusion-maximal supports inside S_acc partition T_star.
  let SuppIn : Finset (Finset Θ) := S_acc.image S.Minv
  let MaxIn : Finset (Finset Θ) := SuppIn.filter (fun A => ∀ B ∈ SuppIn, A ⊆ B → A = B)
  have hMaxIn_disj : ∀ A ∈ MaxIn, ∀ B ∈ MaxIn, A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    obtain ⟨eA, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
    obtain ⟨eB, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
    rcases hLam eA eB with hd | hsub | hsub
    · exact hd
    · exact absurd ((Finset.mem_filter.mp hA).2 _ (Finset.mem_filter.mp hB).1 hsub) hne
    · exact absurd ((Finset.mem_filter.mp hB).2 _ (Finset.mem_filter.mp hA).1 hsub).symm hne
  have hMaxIn_cov : ∀ θ ∈ T_star, ∃ A ∈ MaxIn, θ ∈ A := by
    intro θ hθ
    rw [← hT_acc] at hθ
    let Cθ : Finset (Finset Θ) := SuppIn.filter (fun A => θ ∈ A)
    have hCθ_ne : Cθ.Nonempty := by
      obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp hθ
      exact ⟨S.Minv e, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he, hmem⟩⟩
    obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image Cθ Finset.card hCθ_ne
    have hA_in : A ∈ SuppIn := (Finset.mem_filter.mp hA_mem).1
    have hθ_A : θ ∈ A := (Finset.mem_filter.mp hA_mem).2
    refine ⟨A, Finset.mem_filter.mpr ⟨hA_in, fun B hB hsub => ?_⟩, hθ_A⟩
    have hB_C : B ∈ Cθ := Finset.mem_filter.mpr ⟨hB, hsub hθ_A⟩
    exact Finset.eq_of_subset_of_card_le hsub (hA_max B hB_C)
  have hMaxIn_rep : ∀ A ∈ MaxIn, ∃ e ∈ S_acc, S.Minv e = A := fun A hA =>
    Finset.mem_image.mp (Finset.mem_filter.mp hA).1
  -- Weight of every A ∈ MaxIn is ≥ 0.
  have hMaxIn_nonneg : ∀ A ∈ MaxIn, 0 ≤ ∑ θ ∈ A, w θ := by
    intro A hA
    obtain ⟨eA, heA_acc, heA_eq⟩ := hMaxIn_rep A hA
    have hA_sub_T : A ⊆ T_star := heA_eq ▸ (Finset.mem_filter.mp heA_acc).2
    let S' : Finset E := S_acc.filter (fun e => ¬ S.Minv e ⊆ A)
    have hTS' : T S' = T_star \ A := by
      ext θ; simp only [Finset.mem_sdiff]
      constructor
      · intro hθ
        obtain ⟨e, he_S', hmem⟩ := Finset.mem_biUnion.mp hθ
        have he_acc : e ∈ S_acc := (Finset.mem_filter.mp he_S').1
        have hnsub : ¬ S.Minv e ⊆ A := (Finset.mem_filter.mp he_S').2
        refine ⟨(Finset.mem_filter.mp he_acc).2 hmem, fun hθA => ?_⟩
        have hndisj : ¬ Disjoint (S.Minv e) (S.Minv eA) :=
          Finset.not_disjoint_iff.mpr ⟨θ, hmem, heA_eq.symm ▸ hθA⟩
        rcases hLam e eA with hd | hsub | hsub
        · exact hndisj hd
        · exact hnsub (heA_eq ▸ hsub)
        · have heq := (Finset.mem_filter.mp hA).2 (S.Minv e)
            (Finset.mem_image_of_mem _ he_acc) (heA_eq ▸ hsub)
          exact hnsub (heq ▸ Finset.Subset.rfl)
      · rintro ⟨hθT, hθnA⟩
        obtain ⟨B, hB_max, hθB⟩ := hMaxIn_cov θ hθT
        obtain ⟨eB, heB_acc, heB_eq⟩ := hMaxIn_rep B hB_max
        have hnsub : ¬ S.Minv eB ⊆ A := fun hsub => hθnA (hsub (heB_eq.symm ▸ hθB))
        exact Finset.mem_biUnion.mpr ⟨eB, Finset.mem_filter.mpr ⟨heB_acc, hnsub⟩, heB_eq.symm ▸ hθB⟩
    have hle := hW_opt S'
    have hsplit : ∑ θ ∈ T_star \ A, w θ + ∑ θ ∈ A, w θ = ∑ θ ∈ T_star, w θ :=
      Finset.sum_sdiff hA_sub_T
    change ∑ θ ∈ T S', w θ ≤ ∑ θ ∈ T_star, w θ at hle
    rw [hTS'] at hle
    linarith
  -- Part B: Residual sets R e = Minv e \ T_star for e ∈ S_out = univ \ S_acc.
  let S_out : Finset E := Finset.univ \ S_acc
  let R : E → Finset Θ := fun e => S.Minv e \ T_star
  have hR_lam : ∀ e₁ e₂ : E, Disjoint (R e₁) (R e₂) ∨ R e₁ ⊆ R e₂ ∨ R e₂ ⊆ R e₁ := fun e₁ e₂ => by
    rcases hLam e₁ e₂ with hd | hsub | hsub
    · left; exact hd.mono Finset.sdiff_subset Finset.sdiff_subset
    · right; left; exact Finset.sdiff_subset_sdiff hsub Finset.Subset.rfl
    · right; right; exact Finset.sdiff_subset_sdiff hsub Finset.Subset.rfl
  let SuppOut : Finset (Finset Θ) := S_out.image R
  let MaxOut : Finset (Finset Θ) := SuppOut.filter (fun A => ∀ B ∈ SuppOut, A ⊆ B → A = B)
  have hMaxOut_disj : ∀ A ∈ MaxOut, ∀ B ∈ MaxOut, A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    obtain ⟨eA, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
    obtain ⟨eB, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
    rcases hR_lam eA eB with hd | hsub | hsub
    · exact hd
    · exact absurd ((Finset.mem_filter.mp hA).2 _ (Finset.mem_filter.mp hB).1 hsub) hne
    · exact absurd ((Finset.mem_filter.mp hB).2 _ (Finset.mem_filter.mp hA).1 hsub).symm hne
  have hMaxOut_cov : ∀ θ, θ ∉ T_star → ∃ A ∈ MaxOut, θ ∈ A := by
    intro θ hθ
    let Cθ : Finset (Finset Θ) := SuppOut.filter (fun A => θ ∈ A)
    have hCθ_ne : Cθ.Nonempty := by
      obtain ⟨e, he⟩ := S.nonempty_M θ
      have he_out : e ∈ S_out := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hacc => hθ ((Finset.mem_filter.mp hacc).2 (S.mem_Minv.mpr he))⟩
      exact ⟨R e, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ he_out, Finset.mem_sdiff.mpr ⟨S.mem_Minv.mpr he, hθ⟩⟩⟩
    obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image Cθ Finset.card hCθ_ne
    have hA_in : A ∈ SuppOut := (Finset.mem_filter.mp hA_mem).1
    have hθ_A : θ ∈ A := (Finset.mem_filter.mp hA_mem).2
    refine ⟨A, Finset.mem_filter.mpr ⟨hA_in, fun B hB hsub => ?_⟩, hθ_A⟩
    have hB_C : B ∈ Cθ := Finset.mem_filter.mpr ⟨hB, hsub hθ_A⟩
    exact Finset.eq_of_subset_of_card_le hsub (hA_max B hB_C)
  have hMaxOut_rep : ∀ A ∈ MaxOut, ∃ e ∈ S_out, R e = A := fun A hA =>
    Finset.mem_image.mp (Finset.mem_filter.mp hA).1
  -- Weight of every R e (e ∈ S_out) is ≤ 0.
  have hR_nonpos : ∀ e ∈ S_out, ∑ θ ∈ R e, w θ ≤ 0 := by
    intro e _
    have hT_ins : T (insert e S_acc) = T_star ∪ R e := by
      ext θ; simp only [T, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union, R, Finset.mem_sdiff]
      constructor
      · rintro ⟨e', rfl | he', hmem⟩
        · by_cases hθ : θ ∈ T_star
          · exact Or.inl hθ
          · exact Or.inr ⟨hmem, hθ⟩
        · exact Or.inl ((Finset.mem_filter.mp he').2 hmem)
      · rintro (hθ | ⟨hmem, _⟩)
        · rw [← hT_acc] at hθ
          obtain ⟨e', he', hmem⟩ := Finset.mem_biUnion.mp hθ
          exact ⟨e', Or.inr he', hmem⟩
        · exact ⟨e, Or.inl rfl, hmem⟩
    have hdisj : Disjoint T_star (R e) := Finset.disjoint_sdiff
    have hle := hW_opt (insert e S_acc)
    change ∑ θ ∈ T (insert e S_acc), w θ ≤ ∑ θ ∈ T_star, w θ at hle
    rw [hT_ins, Finset.sum_union hdisj] at hle
    linarith
  -- Construct canonical pure sender strategy f : Θ → E.
  let repIn : Finset Θ → E := fun A =>
    if h : A ∈ MaxIn then (hMaxIn_rep A h).choose else (S.nonempty_M (Classical.arbitrary Θ)).choose
  let repOut : Finset Θ → E := fun A =>
    if h : A ∈ MaxOut then (hMaxOut_rep A h).choose else (S.nonempty_M (Classical.arbitrary Θ)).choose
  let f : Θ → E := fun θ =>
    if hθ : θ ∈ T_star then repIn (hMaxIn_cov θ hθ).choose
    else repOut (hMaxOut_cov θ hθ).choose
  have hf_in_spec : ∀ θ (hθ : θ ∈ T_star),
      f θ ∈ S_acc ∧ S.Minv (f θ) ∈ MaxIn ∧ θ ∈ S.Minv (f θ) ∧
      ∀ θ', f θ' = f θ ↔ θ' ∈ S.Minv (f θ) := by
    intro θ hθ
    set A := (hMaxIn_cov θ hθ).choose
    have hA_max : A ∈ MaxIn := (hMaxIn_cov θ hθ).choose_spec.1
    have hθ_A : θ ∈ A := (hMaxIn_cov θ hθ).choose_spec.2
    have hf_eq : f θ = (hMaxIn_rep A hA_max).choose := by
      dsimp only [f]; rw [dif_pos hθ]; change repIn A = _; dsimp only [repIn]; rw [dif_pos hA_max]
    have hf_acc : f θ ∈ S_acc := hf_eq ▸ (hMaxIn_rep A hA_max).choose_spec.1
    have hMinv_eq : S.Minv (f θ) = A := hf_eq ▸ (hMaxIn_rep A hA_max).choose_spec.2
    refine ⟨hf_acc, hMinv_eq ▸ hA_max, hMinv_eq ▸ hθ_A, fun θ' => ?_⟩
    constructor
    · intro heq
      by_cases hθ' : θ' ∈ T_star
      · set B := (hMaxIn_cov θ' hθ').choose
        have hB_max : B ∈ MaxIn := (hMaxIn_cov θ' hθ').choose_spec.1
        have hθ'_B : θ' ∈ B := (hMaxIn_cov θ' hθ').choose_spec.2
        have hf'_eq : f θ' = (hMaxIn_rep B hB_max).choose := by
          dsimp only [f]; rw [dif_pos hθ']; change repIn B = _; dsimp only [repIn]; rw [dif_pos hB_max]
        have hMinv' : S.Minv (f θ') = B := hf'_eq ▸ (hMaxIn_rep B hB_max).choose_spec.2
        rw [← heq, hMinv']; exact hθ'_B
      · -- f θ' ∈ S_out, contradicting f θ ∈ S_acc!
        set B := (hMaxOut_cov θ' hθ').choose
        have hB_max : B ∈ MaxOut := (hMaxOut_cov θ' hθ').choose_spec.1
        have hf'_eq : f θ' = (hMaxOut_rep B hB_max).choose := by
          dsimp only [f]; rw [dif_neg hθ']; change repOut B = _; dsimp only [repOut]; rw [dif_pos hB_max]
        have hf'_out : f θ' ∈ S_out := hf'_eq ▸ (hMaxOut_rep B hB_max).choose_spec.1
        rw [heq] at hf'_out
        exact absurd hf_acc (Finset.mem_sdiff.mp hf'_out).2
    · intro hθ'_in
      have hθ'_T : θ' ∈ T_star := (Finset.mem_filter.mp hf_acc).2 hθ'_in
      set B := (hMaxIn_cov θ' hθ'_T).choose
      have hB_max : B ∈ MaxIn := (hMaxIn_cov θ' hθ'_T).choose_spec.1
      have hθ'_B : θ' ∈ B := (hMaxIn_cov θ' hθ'_T).choose_spec.2
      have hBA : B = A := by
        by_contra hne
        exact Finset.disjoint_left.mp (hMaxIn_disj B hB_max A hA_max hne) hθ'_B (hMinv_eq ▸ hθ'_in)
      simp only [f, dif_pos hθ'_T, dif_pos hθ, repIn, B, A] at hBA ⊢
      simp only [hBA]
  have hf_out_spec : ∀ θ (hθ : θ ∉ T_star),
      f θ ∈ S_out ∧ R (f θ) ∈ MaxOut ∧ θ ∈ R (f θ) ∧
      ∀ θ', f θ' = f θ ↔ θ' ∈ R (f θ) := by
    intro θ hθ
    set A := (hMaxOut_cov θ hθ).choose
    have hA_max : A ∈ MaxOut := (hMaxOut_cov θ hθ).choose_spec.1
    have hθ_A : θ ∈ A := (hMaxOut_cov θ hθ).choose_spec.2
    have hf_eq : f θ = (hMaxOut_rep A hA_max).choose := by
      dsimp only [f]; rw [dif_neg hθ]; change repOut A = _; dsimp only [repOut]; rw [dif_pos hA_max]
    have hf_out : f θ ∈ S_out := hf_eq ▸ (hMaxOut_rep A hA_max).choose_spec.1
    have hR_eq : R (f θ) = A := hf_eq ▸ (hMaxOut_rep A hA_max).choose_spec.2
    refine ⟨hf_out, hR_eq ▸ hA_max, hR_eq ▸ hθ_A, fun θ' => ?_⟩
    constructor
    · intro heq
      by_cases hθ' : θ' ∈ T_star
      · have hf'_acc := (hf_in_spec θ' hθ').1
        rw [heq] at hf'_acc
        exact absurd hf'_acc (Finset.mem_sdiff.mp hf_out).2
      · set B := (hMaxOut_cov θ' hθ').choose
        have hB_max : B ∈ MaxOut := (hMaxOut_cov θ' hθ').choose_spec.1
        have hθ'_B : θ' ∈ B := (hMaxOut_cov θ' hθ').choose_spec.2
        have hf'_eq : f θ' = (hMaxOut_rep B hB_max).choose := by
          dsimp only [f]; rw [dif_neg hθ']; change repOut B = _; dsimp only [repOut]; rw [dif_pos hB_max]
        have hR' : R (f θ') = B := hf'_eq ▸ (hMaxOut_rep B hB_max).choose_spec.2
        rw [← heq, hR']; exact hθ'_B
    · intro hθ'_in
      have hθ'_nT : θ' ∉ T_star := (Finset.mem_sdiff.mp hθ'_in).2
      set B := (hMaxOut_cov θ' hθ'_nT).choose
      have hB_max : B ∈ MaxOut := (hMaxOut_cov θ' hθ'_nT).choose_spec.1
      have hθ'_B : θ' ∈ B := (hMaxOut_cov θ' hθ'_nT).choose_spec.2
      have hBA : B = A := by
        by_contra hne
        exact Finset.disjoint_left.mp (hMaxOut_disj B hB_max A hA_max hne) hθ'_B (hR_eq ▸ hθ'_in)
      simp only [f, dif_neg hθ'_nT, dif_neg hθ, repOut, B, A] at hBA ⊢
      simp only [hBA]
  have hf_mem : ∀ θ, f θ ∈ S.M θ := fun θ => by
    by_cases hθ : θ ∈ T_star
    · exact S.mem_Minv.mp (hf_in_spec θ hθ).2.2.1
    · exact S.mem_Minv.mp (Finset.mem_sdiff.mp (hf_out_spec θ hθ).2.2.1).1
  -- For every e ∉ S_acc, there exists θ ∈ Minv e with v θ ≤ 0.
  have hex_neg_out : ∀ e, e ∉ S_acc → ∃ θ ∈ S.Minv e, v θ ≤ 0 := by
    intro e he_nacc
    have he_out : e ∈ S_out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he_nacc⟩
    have hR_ne : (R e).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact he_nacc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hempty⟩)
    by_contra hno; push Not at hno
    have hpos : 0 < ∑ θ ∈ R e, w θ :=
      Finset.sum_pos (fun θ hθ => mul_pos (μ.pos θ) (hno θ (Finset.mem_sdiff.mp hθ).1)) hR_ne
    linarith [hR_nonpos e he_out]
  -- Define receiver strategy g and belief system β.
  let g : E → ProbMeas Bool := fun e =>
    if e ∈ S_acc then
      if (∃ θ, f θ = e) ∨ (∃ θ ∈ S.Minv e, 0 ≤ v θ) then diracProb true else diracProb false
    else diracProb false
  let β : E → Θ → ℝ := fun e =>
    if h : ∃ θ, f θ = e then
      fun θ => if f θ = e then μ.μ θ / (∑ θ' ∈ Finset.univ.filter (fun θ' => f θ' = e), μ.μ θ') else 0
    else if hacc : e ∈ S_acc then
      if hpos : ∃ θ ∈ S.Minv e, 0 ≤ v θ then pointBelief hpos.choose
      else pointBelief (S.Minv_nonempty e).choose
    else pointBelief (hex_neg_out e hacc).choose
  -- Verify (pureStrat f, g, β) is a pure-sender PBE!
  have hpbe : IsPurePBE S μ (fun _ => uS_bin) (uR_bin v) (pureStrat f) g β := by
    refine ⟨⟨⟨(isPureSenderStrategy_pureStrat S f hf_mem).1, fun θ e hpos e' he' => ?_⟩,
      ⟨?_, ?_, ?_⟩, ?_, ?_⟩, isPureSenderStrategy_pureStrat S f hf_mem⟩
    · -- Sender IC
      have hfe : e = f θ := by
        by_contra hne
        have h0 : pureStrat f θ e = 0 := by simp [pureStrat, hne]
        linarith
      subst hfe
      by_cases hθ : θ ∈ T_star
      · have hacc : f θ ∈ S_acc := (hf_in_spec θ hθ).1
        have hcond : (∃ θ', f θ' = f θ) ∨ (∃ θ' ∈ S.Minv (f θ), 0 ≤ v θ') := Or.inl ⟨θ, rfl⟩
        have hg_true : g (f θ) = diracProb true := by
          simp only [g, if_pos hacc, if_pos hcond]
        change accProb (g e') ≤ accProb (g (f θ))
        rw [hg_true, accProb_dirac_true]
        exact accProb_le_one (g e')
      · have hnacc' : e' ∉ S_acc := fun hacc => hθ ((Finset.mem_filter.mp hacc).2 (S.mem_Minv.mpr he'))
        have hnacc : f θ ∉ S_acc := (Finset.mem_sdiff.mp (hf_out_spec θ hθ).1).2
        simp only [g, if_neg hnacc', if_neg hnacc]; exact le_rfl
    · -- Belief nonnegativity
      intro e θ
      by_cases hex : ∃ θ₀, f θ₀ = e
      · simp only [β, dif_pos hex]; split_ifs
        · exact div_nonneg (μ.nonneg θ) (Finset.sum_nonneg fun _ _ => μ.nonneg _)
        · exact le_rfl
      · by_cases hacc : e ∈ S_acc
        · by_cases hpos : ∃ θ₀ ∈ S.Minv e, 0 ≤ v θ₀
          · simp only [β, dif_neg hex, dif_pos hacc, dif_pos hpos, pointBelief]; split_ifs <;> norm_num
          · simp only [β, dif_neg hex, dif_pos hacc, dif_neg hpos, pointBelief]; split_ifs <;> norm_num
        · simp only [β, dif_neg hex, dif_neg hacc, pointBelief]; split_ifs <;> norm_num
    · -- Belief sums to 1
      intro e
      by_cases hex : ∃ θ₀, f θ₀ = e
      · simp only [β, dif_pos hex]
        obtain ⟨θ₀, hθ₀⟩ := hex
        have hpos : 0 < ∑ θ' ∈ Finset.univ.filter (fun θ' => f θ' = e), μ.μ θ' :=
          Finset.sum_pos (fun θ' _ => μ.pos θ') ⟨θ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ₀⟩⟩
        rw [← Finset.sum_filter, ← Finset.sum_div, div_self hpos.ne']
      · by_cases hacc : e ∈ S_acc
        · by_cases hpos : ∃ θ₀ ∈ S.Minv e, 0 ≤ v θ₀
          · simp [β, hex, hacc, hpos, pointBelief]
          · simp [β, hex, hacc, hpos, pointBelief]
        · simp [β, hex, hacc, pointBelief]
    · -- Belief supported on Minv e
      intro e θ hnot
      by_cases hex : ∃ θ₀, f θ₀ = e
      · simp only [β, dif_pos hex]; split_ifs with hfe
        · exact absurd (hfe ▸ hf_mem θ) hnot
        · rfl
      · by_cases hacc : e ∈ S_acc
        · by_cases hpos : ∃ θ₀ ∈ S.Minv e, 0 ≤ v θ₀
          · simp only [β, dif_neg hex, dif_pos hacc, dif_pos hpos, pointBelief]
            split_ifs with heq
            · exact absurd (S.mem_Minv.mp (heq ▸ hpos.choose_spec.1)) hnot
            · rfl
          · simp only [β, dif_neg hex, dif_pos hacc, dif_neg hpos, pointBelief]
            split_ifs with heq
            · exact absurd (S.mem_Minv.mp (heq ▸ (S.Minv_nonempty e).choose_spec)) hnot
            · rfl
        · simp only [β, dif_neg hex, dif_neg hacc, pointBelief]
          split_ifs with heq
          · exact absurd (S.mem_Minv.mp (heq ▸ (hex_neg_out e hacc).choose_spec.1)) hnot
          · rfl
    · -- Bayes' rule on path
      intro e hpos θ
      have hex : ∃ θ₀, f θ₀ = e := by
        by_contra hno; push Not at hno
        have h0 : ∑ θ', μ.μ θ' * pureStrat f θ' e = 0 :=
          Finset.sum_eq_zero fun θ' _ => by simp [pureStrat, Ne.symm (hno θ')]
        linarith
      have hsum_eq : ∑ θ', μ.μ θ' * pureStrat f θ' e =
          ∑ θ' ∈ Finset.univ.filter (fun θ' => f θ' = e), μ.μ θ' := by
        trans ∑ θ', if f θ' = e then μ.μ θ' else 0
        · refine Finset.sum_congr rfl fun θ' _ => ?_
          unfold pureStrat
          by_cases h : f θ' = e
          · simp [h]
          · simp [h, Ne.symm h]
        · rw [Finset.sum_filter]
      simp only [β, dif_pos hex, hsum_eq]
      unfold pureStrat
      by_cases h : f θ = e
      · simp [h]
      · simp [h, Ne.symm h]
    · -- Receiver sequential rationality
      intro e ν
      simp_rw [expU_uR_bin, ← mul_assoc, ← Finset.sum_mul]
      have h0 := accProb_nonneg ν
      have h1 := accProb_le_one ν
      by_cases hex : ∃ θ₀, f θ₀ = e
      · have hrew : ∑ θ, β e θ * v θ =
            (∑ θ ∈ Finset.univ.filter (fun θ' => f θ' = e), w θ) /
            (∑ θ' ∈ Finset.univ.filter (fun θ' => f θ' = e), μ.μ θ') := by
          simp only [β, dif_pos hex]
          rw [Finset.sum_div]
          trans ∑ θ, if f θ = e then w θ / (∑ θ' ∈ Finset.univ.filter (fun θ' => f θ' = e), μ.μ θ') else 0
          · refine Finset.sum_congr rfl fun θ _ => ?_
            by_cases h : f θ = e
            · simp only [if_pos h, w]; ring
            · simp only [if_neg h, zero_mul]
          · rw [← Finset.sum_filter]
        rw [hrew]
        obtain ⟨θ₀, hθ₀⟩ := hex
        set F := Finset.univ.filter (fun θ' => f θ' = e)
        have hZ_pos : 0 < ∑ θ' ∈ F, μ.μ θ' :=
          Finset.sum_pos (fun θ' _ => μ.pos θ') ⟨θ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ₀⟩⟩
        by_cases hθ₀_T : θ₀ ∈ T_star
        · have hacc : e ∈ S_acc := hθ₀ ▸ (hf_in_spec θ₀ hθ₀_T).1
          have hF_eq : F = S.Minv e := by
            ext θ'; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hθ₀]; exact (hf_in_spec θ₀ hθ₀_T).2.2.2 θ'
          have hW_nn : 0 ≤ ∑ θ ∈ F, w θ := by
            rw [hF_eq]; exact hMaxIn_nonneg (S.Minv e) (hθ₀ ▸ (hf_in_spec θ₀ hθ₀_T).2.1)
          have hdiv_nn : 0 ≤ (∑ θ ∈ F, w θ) / (∑ θ' ∈ F, μ.μ θ') := div_nonneg hW_nn hZ_pos.le
          have hcond : (∃ θ, f θ = e) ∨ (∃ θ ∈ S.Minv e, 0 ≤ v θ) := Or.inl ⟨θ₀, hθ₀⟩
          have hg_t : g e = diracProb true := by simp only [g, if_pos hacc, if_pos hcond]
          rw [hg_t, accProb_dirac_true, mul_one]
          exact mul_le_of_le_one_right hdiv_nn h1
        · have hout : e ∈ S_out := hθ₀ ▸ (hf_out_spec θ₀ hθ₀_T).1
          have hnacc : e ∉ S_acc := (Finset.mem_sdiff.mp hout).2
          have hF_eq : F = R e := by
            ext θ'; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hθ₀]; exact (hf_out_spec θ₀ hθ₀_T).2.2.2 θ'
          have hW_np : ∑ θ ∈ F, w θ ≤ 0 := by rw [hF_eq]; exact hR_nonpos e hout
          have hdiv_np : (∑ θ ∈ F, w θ) / (∑ θ' ∈ F, μ.μ θ') ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hW_np hZ_pos.le
          have hg_f : g e = diracProb false := by simp only [g, if_neg hnacc]
          rw [hg_f, accProb_dirac_false, mul_zero]
          exact mul_nonpos_of_nonpos_of_nonneg hdiv_np h0
      · -- Off-path message e
        by_cases hacc : e ∈ S_acc
        · by_cases hpos : ∃ θ ∈ S.Minv e, 0 ≤ v θ
          · have hβ_eq : β e = pointBelief hpos.choose := by
              simp only [β, dif_neg hex, dif_pos hacc, dif_pos hpos]
            have hcond : (∃ θ, f θ = e) ∨ (∃ θ ∈ S.Minv e, 0 ≤ v θ) := Or.inr hpos
            have hg_t : g e = diracProb true := by
              simp only [g, if_pos hacc, if_pos hcond]
            rw [hβ_eq, sum_pointBelief, hg_t, accProb_dirac_true, mul_one]
            exact mul_le_of_le_one_right hpos.choose_spec.2 h1
          · have hβ_eq : β e = pointBelief (S.Minv_nonempty e).choose := by
              simp only [β, dif_neg hex, dif_pos hacc, dif_neg hpos]
            have hnot_cond : ¬ ((∃ θ, f θ = e) ∨ (∃ θ ∈ S.Minv e, 0 ≤ v θ)) := by
              rintro (h | h); exact hex h; exact hpos h
            have hg_f : g e = diracProb false := by
              simp only [g, if_pos hacc, if_neg hnot_cond]
            have hv_neg : v (S.Minv_nonempty e).choose ≤ 0 := by
              push Not at hpos; exact (hpos _ (S.Minv_nonempty e).choose_spec).le
            rw [hβ_eq, sum_pointBelief, hg_f, accProb_dirac_false, mul_zero]
            exact mul_nonpos_of_nonpos_of_nonneg hv_neg h0
        · have hβ_eq : β e = pointBelief (hex_neg_out e hacc).choose := by
            simp only [β, dif_neg hex, dif_neg hacc]
          have hg_f : g e = diracProb false := by simp only [g, if_neg hacc]
          rw [hβ_eq, sum_pointBelief, hg_f, accProb_dirac_false, mul_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (hex_neg_out e hacc).choose_spec.2 h0
  -- Payoff of (pureStrat f, g) equals val S_star.
  have hpay_eq : receiverPayoff μ (uR_bin v) g (pureStrat f) = val S_star := by
    rw [receiverPayoff_pureStrat]
    simp_rw [expU_uR_bin, ← mul_assoc]
    trans ∑ θ, if θ ∈ T_star then w θ else 0
    · refine Finset.sum_congr rfl fun θ _ => ?_
      by_cases hθ : θ ∈ T_star
      · have hacc : f θ ∈ S_acc := (hf_in_spec θ hθ).1
        have hcond : (∃ θ', f θ' = f θ) ∨ (∃ θ' ∈ S.Minv (f θ), 0 ≤ v θ') := Or.inl ⟨θ, rfl⟩
        have hg_t : g (f θ) = diracProb true := by
          simp only [g, if_pos hacc, if_pos hcond]
        simp only [if_pos hθ, hg_t, accProb_dirac_true, mul_one, w]
      · have hnacc : f θ ∉ S_acc := (Finset.mem_sdiff.mp (hf_out_spec θ hθ).1).2
        have hg_f : g (f θ) = diracProb false := by simp only [g, if_neg hnacc]
        simp only [if_neg hθ, hg_f, accProb_dirac_false, mul_zero]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- Every commitment profile (g', σ') earns ≤ val S_star via layer-cake peeling.
  have hcommit_ub : ∀ g' σ', IsCommitProfile S (fun _ => uS_bin) g' σ' →
      receiverPayoff μ (uR_bin v) g' σ' ≤ val S_star := by
    intro g' σ' hc'
    let q : E → ℝ := fun e => accProb (g' e)
    let U : Θ → ℝ := fun θ => ∑ e, σ' θ e * q e
    have hU_spec : ∀ θ, (∀ e ∈ S.M θ, q e ≤ U θ) ∧ ∃ e ∈ S.M θ, U θ = q e := fun θ => by
      have hge : ∀ e' ∈ S.M θ, q e' ≤ U θ := fun e' he' => by
        calc q e' = ∑ e, σ' θ e * q e' := by rw [← Finset.sum_mul, hc'.1.2.1 θ, one_mul]
          _ ≤ ∑ e, σ' θ e * q e := by
              refine Finset.sum_le_sum fun e _ => ?_
              by_cases hpos : 0 < σ' θ e
              · exact mul_le_mul_of_nonneg_left (hc'.2 θ e hpos e' he') hpos.le
              · have h0 : σ' θ e = 0 := le_antisymm (not_lt.mp hpos) (hc'.1.1 θ e)
                simp [h0]
      -- Pick e₀ with 0 < σ' θ e₀; then e₀ ∈ M θ and q e ≤ q e₀ for all e with 0 < σ' θ e.
      have hex : ∃ e₀, 0 < σ' θ e₀ := by
        by_contra hno; push Not at hno
        have h0 : ∑ e, σ' θ e = 0 := Finset.sum_eq_zero fun e _ => le_antisymm (hno e) (hc'.1.1 θ e)
        linarith [hc'.1.2.1 θ]
      obtain ⟨e₀, he₀_pos⟩ := hex
      have he₀_M : e₀ ∈ S.M θ := by
        by_contra hnot; have := hc'.1.2.2 θ e₀ hnot; linarith
      have hU_le : U θ ≤ q e₀ := by
        calc U θ ≤ ∑ e, σ' θ e * q e₀ := by
              refine Finset.sum_le_sum fun e _ => ?_
              by_cases hpos : 0 < σ' θ e
              · have he_M : e ∈ S.M θ := by
                  by_contra hnot; have := hc'.1.2.2 θ e hnot; linarith
                exact mul_le_mul_of_nonneg_left (hc'.2 θ e₀ he₀_pos e he_M) hpos.le
              · have h0 : σ' θ e = 0 := le_antisymm (not_lt.mp hpos) (hc'.1.1 θ e)
                simp [h0]
          _ = q e₀ := by rw [← Finset.sum_mul, hc'.1.2.1 θ, one_mul]
      exact ⟨hge, ⟨e₀, he₀_M, le_antisymm hU_le (hge e₀ he₀_M)⟩⟩
    have hpay : receiverPayoff μ (uR_bin v) g' σ' = ∑ θ, w θ * U θ := by
      unfold receiverPayoff
      refine Finset.sum_congr rfl fun θ _ => ?_
      simp only [w, U, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [expU_uR_bin]; ring
    rw [hpay]
    have hpeel := peel_layer_cake S w hW_opt (Fintype.card E) 1 q U zero_le_one
      (fun e => ⟨accProb_nonneg (g' e), accProb_le_one (g' e)⟩)
      (Finset.card_le_univ _) hU_spec
    simpa using hpeel
  -- Conclude V_pure_PBE = V_commit.
  apply le_antisymm
  · exact le_trans (V_pure_PBE_le_V_PBE S μ _ _) (V_PBE_le_V_commit S μ _ _)
  · refine sSup_le ?_
    rintro v' ⟨g', σ', hc', rfl⟩
    exact le_trans (EReal.coe_le_coe_iff.mpr (hcommit_ub g' σ' hc'))
      (le_sSup ⟨pureStrat f, g, β, hpbe, by rw [hpay_eq]⟩)

/-- **Proposition 4 (Pure-Sender PBE vs. Mixed PBE in Regime I):**
1. Normality does NOT imply pure-sender PBE equivalence in Regime I (binary acceptance):
   - Normal 3-type `F3_normal`: `V_pure_PBE = ⊥ < 1 = V_commit = V_PBE`.
   - Normal 4-type with grand message `F4_normal`: `V_pure_PBE = 0 < 1 = V_commit = V_PBE`.
2. Laminarity IS sufficient: for every laminar structure `S`, every full-support prior `μ`,
   and every binary-acceptance receiver payoff `v`, `V_pure_PBE = V_commit`. -/
theorem prop4_pure_vs_mixed_pbe :
    (F3_normal.IsNormal ∧
     V_pure_PBE F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) = ⊥ ∧
     V_commit F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) = (1 : EReal) ∧
     V_PBE F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) = (1 : EReal)) ∧
    (F4_normal.IsNormal ∧
     V_pure_PBE F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) = (0 : EReal) ∧
     V_commit F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) = (1 : EReal) ∧
     V_PBE F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) = (1 : EReal)) ∧
    (∀ {Θ E : Type} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ] [Fintype E] [DecidableEq E]
      (S : EvidenceStruct Θ E), S.IsLaminar → ∀ (μ : FullSupportPrior Θ) (v : Θ → ℝ),
      V_pure_PBE S μ (fun _ => uS_bin) (uR_bin v) = V_commit S μ (fun _ => uS_bin) (uR_bin v)) :=
  ⟨⟨F3_normal_isNormal, F3_normal_values⟩,
   ⟨F4_normal_isNormal, F4_normal_values⟩,
   fun S hLam μ v => laminar_pure_pbe_eq_commit S hLam μ v⟩

/-! ## Section 7: Unified Headline Theorem (`FE326.fe326_main`) -/

/-- **FE-326 Main Theorem (Complete Three-Regime Trichotomy + Strict Hierarchy + Proposition 4):**
1. **Strict Combinatorial Hierarchy:** `(C_all) ⊂neq (C_SI) ⊂neq Normal ⊂neq All` with explicit witnesses.
2. **Theorem 1 (Regime I — Universal Zero Value of Commitment):** For EVERY finite evidence
   structure (normal or non-normal), EVERY full-support prior, and EVERY profile in `U_{1D-aff-conc}`
   (including ALL binary-action games on `Bool` with arbitrary `(uS, uR)`), `V_commit = V_PBE`.
3. **Theorem 2 (Regime II — Exact Characterization `(C_SI)`):** Exact iff characterization across
   all 5 Regime II preference classes (`U_SI` for `|A| ≥ 3`, `U_multi_proj`, `U_multi_SI_conc`
   for `d ≥ 2`, `U_1D_SI_quasi`, `U_1D_SD_mon`) with prior-quantifier invariance.
4. **Theorem 3 (Regime III — Exact Characterization `(C_all)`):** Exact iff characterization across
   both `U_all` (`|A| ≥ 3`) and `U_1D_quad_bias` (`A = [0, 1]`) with prior-quantifier invariance.
5. **Proposition 4 (Pure-Sender vs. Mixed PBE):** Normal 3-type (`V_pure_PBE = ⊥`) and normal 4-type
   with grand message (`V_pure_PBE = 0 < 1 = V_commit = V_PBE`) separations, plus laminar sufficiency. -/
theorem fe326_main :
    -- 1. Strict Hierarchy: (C_all) ⊂neq (C_SI) ⊂neq Normal ⊂neq All
    ((∀ {Θ E : Type} [Fintype Θ] [DecidableEq Θ] [Fintype E] [DecidableEq E]
        (S : EvidenceStruct Θ E), S.SatisfiesCall → S.SatisfiesCSI) ∧
     (∀ {Θ E : Type} [Fintype Θ] [DecidableEq Θ] [Fintype E] [DecidableEq E]
        (S : EvidenceStruct Θ E), S.SatisfiesCSI → S.IsNormal) ∧
     (exCSI_not_Call.SatisfiesCSI ∧ ¬ exCSI_not_Call.SatisfiesCall) ∧
     (exNormal_not_CSI.IsNormal ∧ ¬ exNormal_not_CSI.SatisfiesCSI) ∧
     (¬ exAll_not_Normal.IsNormal)) ∧
    -- 2. Theorem 1 (Regime I: U_{1D-aff-conc} & arbitrary binary-action corollary)
    ((∀ {Θ E A : Type} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ] [Fintype E] [DecidableEq E]
        [MeasurableSpace A] [MeasurableSingletonClass A]
        (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ) (uS uR : Θ → A → ℝ),
        Nonempty (InRegime1 uS uR) → V_commit S μ uS uR = V_PBE S μ uS uR) ∧
     (∀ {Θ E : Type} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ] [Fintype E] [DecidableEq E]
        (S : EvidenceStruct Θ E) (μ : FullSupportPrior Θ) (uS uR : Θ → Bool → ℝ),
        V_commit S μ uS uR = V_PBE S μ uS uR)) ∧
    -- 3. Theorem 2 (Regime II: exact iff (C_SI) across all 5 classes + prior invariance)
    (∀ {Θ E : Type} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ] [Fintype E] [DecidableEq E]
      (S : EvidenceStruct Θ E),
      (∀ (A : Type) [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A],
        3 ≤ Fintype.card A →
        ((∀ (μ : FullSupportPrior Θ) (uS : A → ℝ) (uR : Θ → A → ℝ),
            V_commit S μ (fun _ => uS) uR = V_PBE S μ (fun _ => uS) uR) ↔ S.SatisfiesCSI) ∧
        ((∃ (μ : FullSupportPrior Θ), ∀ (uS : A → ℝ) (uR : Θ → A → ℝ),
            V_commit S μ (fun _ => uS) uR = V_PBE S μ (fun _ => uS) uR) ↔ S.SatisfiesCSI)) ∧
      (((∀ (μ : FullSupportPrior Θ) (uR : Θ → Fin 3 → ℝ), (∀ θ, uR θ 0 = 0) →
          V_commit S μ (fun _ => uS_multi_proj) uR = V_PBE S μ (fun _ => uS_multi_proj) uR) ↔ S.SatisfiesCSI) ∧
       ((∃ (μ : FullSupportPrior Θ), ∀ (uR : Θ → Fin 3 → ℝ), (∀ θ, uR θ 0 = 0) →
          V_commit S μ (fun _ => uS_multi_proj) uR = V_PBE S μ (fun _ => uS_multi_proj) uR) ↔ S.SatisfiesCSI)) ∧
      (∀ (d : ℕ), 2 ≤ d →
        ((∀ (μ : FullSupportPrior Θ) (c : Fin d → ℝ) (_ : c ≠ 0) (v : Θ → Cube d),
            V_commit S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
              (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2) =
            V_PBE S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
              (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2)) ↔ S.SatisfiesCSI) ∧
        ((∃ (μ : FullSupportPrior Θ), ∀ (c : Fin d → ℝ) (_ : c ≠ 0) (v : Θ → Cube d),
            V_commit S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
              (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2) =
            V_PBE S μ (fun _ (a : Cube d) => ∑ i, c i * a.1 i)
              (fun θ (a : Cube d) => -∑ i, (a.1 i - (v θ).1 i) ^ 2)) ↔ S.SatisfiesCSI)) ∧
      (((∀ (μ : FullSupportPrior Θ) (uR : Θ → UnitInterval → ℝ),
          (∀ θ, Continuous (uR θ) ∧ (StrictMono (uR θ) ∨ StrictAnti (uR θ))) →
          V_commit S μ (fun _ (a : UnitInterval) => a.1) uR =
          V_PBE S μ (fun _ (a : UnitInterval) => a.1) uR) ↔ S.SatisfiesCSI) ∧
       ((∃ (μ : FullSupportPrior Θ), ∀ (uR : Θ → UnitInterval → ℝ),
          (∀ θ, Continuous (uR θ) ∧ (StrictMono (uR θ) ∨ StrictAnti (uR θ))) →
          V_commit S μ (fun _ (a : UnitInterval) => a.1) uR =
          V_PBE S μ (fun _ (a : UnitInterval) => a.1) uR) ↔ S.SatisfiesCSI)) ∧
      (((∀ (μ : FullSupportPrior Θ) (uS uR : Θ → ℝ → ℝ),
          (∀ θ, ContinuousOn (uS θ) (Set.Icc 0 1) ∧ StrictMonoOn (uS θ) (Set.Icc 0 1) ∧
                ConcaveOn ℝ (Set.Icc 0 1) (uS θ)) →
          (∀ θ, ContinuousOn (uR θ) (Set.Icc 0 1) ∧ ConcaveOn ℝ (Set.Icc 0 1) (uR θ)) →
          V_commit S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1) =
          V_PBE S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1)) ↔ S.SatisfiesCSI) ∧
       ((∃ (μ : FullSupportPrior Θ), ∀ (uS uR : Θ → ℝ → ℝ),
          (∀ θ, ContinuousOn (uS θ) (Set.Icc 0 1) ∧ StrictMonoOn (uS θ) (Set.Icc 0 1) ∧
                ConcaveOn ℝ (Set.Icc 0 1) (uS θ)) →
          (∀ θ, ContinuousOn (uR θ) (Set.Icc 0 1) ∧ ConcaveOn ℝ (Set.Icc 0 1) (uR θ)) →
          V_commit S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1) =
          V_PBE S μ (fun θ (a : UnitInterval) => uS θ a.1) (fun θ (a : UnitInterval) => uR θ a.1)) ↔ S.SatisfiesCSI))) ∧
    -- 4. Theorem 3 (Regime III: exact iff (C_all) across U_all and U_1D_quad_bias + prior invariance)
    (∀ {Θ E : Type} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ] [Fintype E] [DecidableEq E]
      (S : EvidenceStruct Θ E),
      (∀ (A : Type) [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A],
        3 ≤ Fintype.card A →
        ((∀ (μ : FullSupportPrior Θ) (uS uR : Θ → A → ℝ),
            V_commit S μ uS uR = V_PBE S μ uS uR) ↔ S.SatisfiesCall) ∧
        ((∃ (μ : FullSupportPrior Θ), ∀ (uS uR : Θ → A → ℝ),
            V_commit S μ uS uR = V_PBE S μ uS uR) ↔ S.SatisfiesCall)) ∧
      (((∀ (μ : FullSupportPrior Θ) (v b : Θ → UnitInterval),
          V_commit S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
            (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2) =
          V_PBE S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
            (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2)) ↔ S.SatisfiesCall) ∧
       ((∃ (μ : FullSupportPrior Θ), ∀ (v b : Θ → UnitInterval),
          V_commit S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
            (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2) =
          V_PBE S μ (fun θ (a : UnitInterval) => -(a.1 - (b θ).1) ^ 2)
            (fun θ (a : UnitInterval) => -(a.1 - (v θ).1) ^ 2)) ↔ S.SatisfiesCall))) ∧
    -- 5. Proposition 4 (Pure-sender PBE vs. mixed PBE)
    ((F3_normal.IsNormal ∧
      V_pure_PBE F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) = ⊥ ∧
      V_commit F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) = (1 : EReal) ∧
      V_PBE F3_normal (uniformPrior (Fin 3)) (fun _ => uS_bin) (uR_bin v3_prop4) = (1 : EReal)) ∧
     (F4_normal.IsNormal ∧
      V_pure_PBE F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) = (0 : EReal) ∧
      V_commit F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) = (1 : EReal) ∧
      V_PBE F4_normal (uniformPrior (Fin 4)) (fun _ => uS_bin) (uR_bin v4_prop4) = (1 : EReal)) ∧
     (∀ {Θ E : Type} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ] [Fintype E] [DecidableEq E]
       (S : EvidenceStruct Θ E), S.IsLaminar → ∀ (μ : FullSupportPrior Θ) (v : Θ → ℝ),
       V_pure_PBE S μ (fun _ => uS_bin) (uR_bin v) = V_commit S μ (fun _ => uS_bin) (uR_bin v))) :=
  ⟨⟨fun _ h => satisfiesCall_imp_satisfiesCSI h,
    fun _ h => satisfiesCSI_imp_isNormal h,
    exCSI_not_Call_spec, exNormal_not_CSI_spec, exAll_not_Normal_spec⟩,
   ⟨fun S μ uS uR ⟨hreg⟩ => theorem1_regime1_universal S μ uS uR hreg,
    fun S μ uS uR => theorem1_binary_arbitrary S μ uS uR⟩,
   fun S => theorem2_regime2_iff_CSI S,
   fun S => theorem3_regime3_iff_Call S,
   prop4_pure_vs_mixed_pbe⟩

end FE326

#print axioms FE326.fe326_main

