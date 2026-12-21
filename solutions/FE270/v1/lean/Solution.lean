
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum

/-!
FE-270. The payoff-preservation question in the working formulation of
Lipnowski and Ravid, Cheap Talk With Transparent Motives (2020).

The six-cell obstruction uses only the two payoff targets and sender
optimality. In particular it allows randomization over the designated
messages and arbitrary responses to those messages.
-/

open MeasureTheory Filter

noncomputable section

namespace FE270

abbrev Cell := Fin 2 × Fin 3
abbrev Act := Fin 2 ⊕ Fin 3

/-- Use the Borel measurable space of the discrete action sum throughout. -/
scoped instance actMeasurableSpace : MeasurableSpace Act := borel Act
scoped instance actBorelSpace : BorelSpace Act := ⟨rfl⟩

def uS : Act → ℝ
  | .inl _ => 0
  | .inr _ => 1

def uR (a : Act) (t : Cell) : ℝ :=
  match a with
  | .inl i => if i = t.1 then 1 else 0
  | .inr j => if j = t.2 then 1 else 0

theorem receiver_le_one (t : Cell) (a : Act) : uR a t ≤ 1 := by
  cases a <;> simp only [uR] <;> split <;> simp

theorem correct_row {i : Fin 2} {t : Cell}
    (h : uR (.inl i) t = 1) : i = t.1 := by
  by_contra hn
  simp [uR, hn] at h

theorem correct_col {j : Fin 3} {t : Cell}
    (h : uR (.inr j) t = 1) : j = t.2 := by
  by_contra hn
  simp [uR, hn] at h

/-- A single response giving the sender an interior value cannot be
perfect for two different cells. The response can be any probability law. -/
theorem same_cell {p : Measure Act}
    [IsProbabilityMeasure p] {v : ℝ} {x y : Cell}
    (hv0 : 0 < v) (hv1 : v < 1)
    (hs : (∫ a, uS a ∂p) = v)
    (hx : ∀ᵐ a ∂p, uR a x = 1)
    (hy : ∀ᵐ a ∂p, uR a y = 1) : x = y := by
  apply Prod.ext
  · by_contra h
    have e : (∫ a, uS a ∂p) = 1 := by
      calc
        _ = ∫ _a : Act, (1 : ℝ) ∂p := by
          apply integral_congr_ae
          filter_upwards [hx, hy] with a ha hb
          cases a with
          | inl i =>
            exact False.elim (h ((correct_row ha).symm.trans (correct_row hb)))
          | inr j => rfl
        _ = 1 := by simp [integral_const]
    exact (ne_of_lt hv1) (hs.symm.trans e)
  · by_contra h
    have e : (∫ a, uS a ∂p) = 0 := by
      calc
        _ = ∫ _a : Act, (0 : ℝ) ∂p := by
          apply integral_congr_ae
          filter_upwards [hx, hy] with a ha hb
          cases a with
          | inl i => rfl
          | inr j =>
            exact False.elim (h ((correct_col ha).symm.trans (correct_col hb)))
        _ = 0 := by simp
    exact (ne_of_lt hv0) (e.symm.trans hs)

section Expectations

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem mean_le_one (p : Measure X) [IsProbabilityMeasure p]
    (f : X → ℝ) (hb : ∀ x, f x ≤ 1) : (∫ x, f x ∂p) ≤ 1 := by
  by_cases hi : Integrable f p
  · calc
      _ ≤ ∫ _x : X, (1 : ℝ) ∂p := integral_mono hi (integrable_const _) hb
      _ = 1 := by simp [integral_const]
  · rw [integral_undef hi]
    exact zero_le_one

/-- Attaining a pointwise upper bound in expectation implies attainment
almost surely. Integrability follows from the nonzero target itself. -/
theorem ae_at_ceiling (p : Measure X) [IsProbabilityMeasure p]
    (f : X → ℝ) (hb : ∀ x, f x ≤ 1) (he : (∫ x, f x ∂p) = 1) :
    ∀ᵐ x ∂p, f x = 1 := by
  have hi : Integrable f p := by
    by_contra hn
    rw [integral_undef hn] at he
    exact zero_ne_one he
  have hc : Integrable (fun _ : X => (1 : ℝ)) p := integrable_const 1
  have hd : Integrable (fun x => 1 - f x) p := hc.sub hi
  have hn : (0 : X → ℝ) ≤ᵐ[p] (fun x => 1 - f x) :=
    Eventually.of_forall fun x => sub_nonneg.mpr (hb x)
  have hz : (∫ x, 1 - f x ∂p) = 0 := by
    rw [integral_sub hc hi, he]
    simp [integral_const]
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn hd).mp hz
  filter_upwards [ha] with x hx
  change 1 - f x = 0 at hx
  exact (sub_eq_zero.mp hx).symm

/-- Since the sender's objective is state-independent, any maximizing
message gives exactly the ex ante sender payoff. -/
theorem common_sender_value (μ : Measure X) [IsProbabilityMeasure μ]
    (σ : X → Measure Y) (hσ : ∀ x, IsProbabilityMeasure (σ x))
    (s : Y → ℝ) (hopt : ∀ x, ∀ᵐ m ∂σ x, ∀ n, s n ≤ s m)
    {m : Y} (hm : ∀ n, s n ≤ s m) :
    (∫ x, ∫ n, s n ∂σ x ∂μ) = s m := by
  have point (x : X) : (∫ n, s n ∂σ x) = s m := by
    let _ := hσ x
    calc
      _ = ∫ _n : Y, s m ∂σ x := by
        apply integral_congr_ae
        filter_upwards [hopt x] with n hn
        exact le_antisymm (hm n) (hn m)
      _ = s m := by simp [integral_const]
  calc
    _ = ∫ _x : X, s m ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall point
    _ = s m := by simp [integral_const]

end Expectations

/-- The grid cannot attain the two target payoffs with just the action
labels. Even the positive-following and receiver-optimality constraints
can be omitted from this impossibility lemma. -/
theorem grid_obstruction {M : Type*} [MeasurableSpace M]
    (μ : Measure Cell) [IsProbabilityMeasure μ]
    (hμ : ∀ t : Cell, μ {t} ≠ 0)
    (label : Act → M) (σ : Cell → Measure M) (ρ : M → Measure Act)
    (hσ : ∀ t, IsProbabilityMeasure (σ t))
    (hρ : ∀ m, IsProbabilityMeasure (ρ m))
    (hlabels : ∀ t, ∀ᵐ m ∂σ t, m ∈ Set.range label)
    (hopt : ∀ t, ∀ᵐ m ∂σ t, ∀ n : M,
      (∫ a, uS a ∂ρ n) ≤ (∫ a, uS a ∂ρ m))
    {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1)
    (hs : (∫ t, ∫ m, ∫ a, uS a ∂ρ m ∂σ t ∂μ) = v)
    (hr : (∫ t, ∫ m, ∫ a, uR a t ∂ρ m ∂σ t ∂μ) = 1) : False := by
  have hinner (t : Cell) (m : M) : (∫ a, uR a t ∂ρ m) ≤ 1 := by
    let _ := hρ m
    exact mean_le_one (ρ m) (fun a => uR a t) (receiver_le_one t)
  have houter (t : Cell) : (∫ m, ∫ a, uR a t ∂ρ m ∂σ t) ≤ 1 := by
    let _ := hσ t
    exact mean_le_one (σ t) (fun m => ∫ a, uR a t ∂ρ m) (hinner t)
  have hall := ae_at_ceiling μ
    (fun t => ∫ m, ∫ a, uR a t ∂ρ m ∂σ t) houter hr
  have witnesses : ∀ t : Cell, ∃ b : Act,
      (∫ a, uS a ∂ρ (label b)) = v ∧
      (∫ a, uR a t ∂ρ (label b)) = 1 := by
    intro t
    let _ := hσ t
    have ht : (∫ m, ∫ a, uR a t ∂ρ m ∂σ t) = 1 := by
      by_contra hn
      apply hμ t
      refine measure_mono_null ?_ (ae_iff.mp hall)
      intro u hu
      have hut : u = t := Set.mem_singleton_iff.mp hu
      subst u
      exact hn
    have hm := ae_at_ceiling (σ t) (fun m => ∫ a, uR a t ∂ρ m) (hinner t) ht
    obtain ⟨m, hlabel, hbest, hperfect⟩ :=
      ((hlabels t).and ((hopt t).and hm)).exists
    obtain ⟨b, rfl⟩ := hlabel
    refine ⟨b, ?_, hperfect⟩
    exact (common_sender_value μ σ hσ (fun n => ∫ a, uS a ∂ρ n)
      hopt (m := label b) hbest).symm.trans hs
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice witnesses
  have hinj : Function.Injective f := by
    intro x y hxy
    have hy := (hf y).2
    rw [← hxy] at hy
    let _ := hρ (label (f x))
    exact same_cell (p := ρ (label (f x))) (x := x) (y := y)
      hv0 hv1 (hf x).1
      (ae_at_ceiling _ (fun a => uR a x) (receiver_le_one x) (hf x).2)
      (ae_at_ceiling _ (fun a => uR a y) (receiver_le_one y) hy)
  have hc := Fintype.card_le_of_injective f hinj
  norm_num [Cell, Act, Fintype.card_prod, Fintype.card_sum] at hc

end FE270



open scoped ENNReal
open TopologicalSpace

namespace FE270

/-! ## The economic model

Support is defined by positive mass in every open neighborhood.
The kernel condition is measurability of evaluation on each Borel set.
The joint-law identities are given against all nonnegative measurable tests.
In particular they include the indicators of all measurable subsets of the
product, and do not require conditioning on individual positive-mass messages.
-/

def topSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (p : Measure X) : Set X :=
  {x | ∀ U : Set X, IsOpen U → x ∈ U → p U ≠ 0}

theorem ae_topSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] (p : Measure X) :
    ∀ᵐ x ∂p, x ∈ topSupport p := by
  obtain ⟨B, hBc, _, hB⟩ := exists_countable_basis X
  let _ : Countable ↥B := hBc.to_subtype
  have hgood : ∀ᵐ x ∂p, ∀ V : ↥B, x ∈ V.val → p V.val ≠ 0 := by
    rw [ae_all_iff]
    intro V
    by_cases hz : p V.val = 0
    · have hn : ∀ᵐ x ∂p, x ∉ V.val := by
        rw [ae_iff]
        simpa using hz
      exact hn.mono fun _ hx hmem => (hx hmem).elim
    · exact Eventually.of_forall fun _ _ => hz
  filter_upwards [hgood] with x hx
  intro U hU hxU hz
  obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_subset_of_mem_open hxU hU
  exact hx ⟨V, hV⟩ hxV (measure_mono_null hVU hz)

def BorelKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : X → Measure Y) : Prop :=
  (∀ x, IsProbabilityMeasure (κ x)) ∧
  ∀ B : Set Y, MeasurableSet B → Measurable (fun x => κ x B)

structure Game (Θ A : Type*) [TopologicalSpace Θ] [MeasurableSpace Θ]
    [TopologicalSpace A] where
  prior : Measure Θ
  probability : IsProbabilityMeasure prior
  full : ∀ t, t ∈ topSupport prior
  senderUtility : A → ℝ
  receiverUtility : A → Θ → ℝ
  senderContinuous : Continuous senderUtility
  receiverContinuous : Continuous (fun z : A × Θ => receiverUtility z.1 z.2)

structure Profile (Θ A M : Type*) [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace M] where
  σ : Θ → Measure M
  ρ : M → Measure A
  β : M → Measure Θ

def JointLaw {Θ M : Type*} [MeasurableSpace Θ] [MeasurableSpace M]
    (μ : Measure Θ) (σ : Θ → Measure M) (β : M → Measure Θ) : Prop :=
  ∃ ν : Measure M, IsProbabilityMeasure ν ∧
    (∀ g : M → ℝ≥0∞, Measurable g →
      (∫⁻ m, g m ∂ν) = ∫⁻ t, ∫⁻ m, g m ∂σ t ∂μ) ∧
    ∀ F : Θ × M → ℝ≥0∞, Measurable F →
      (∫⁻ t, ∫⁻ m, F (t, m) ∂σ t ∂μ) =
        ∫⁻ m, ∫⁻ t, F (t, m) ∂β m ∂ν

section Model

variable {Θ A M : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [TopologicalSpace A] [MeasurableSpace A]
    [TopologicalSpace M] [MeasurableSpace M]

structure Equilibrium (G : Game Θ A) (k : Profile Θ A M) : Prop where
  senderKernel : BorelKernel k.σ
  receiverKernel : BorelKernel k.ρ
  beliefKernel : BorelKernel k.β
  bayes : JointLaw G.prior k.σ k.β
  receiver : ∀ m a, a ∈ topSupport (k.ρ m) → ∀ b : A,
    (∫ t, G.receiverUtility b t ∂k.β m) ≤
      (∫ t, G.receiverUtility a t ∂k.β m)
  sender : ∀ t m, m ∈ topSupport (k.σ t) → ∀ n : M,
    (∫ a, G.senderUtility a ∂k.ρ n) ≤ (∫ a, G.senderUtility a ∂k.ρ m)

def payoffs (G : Game Θ A) (k : Profile Θ A M) : ℝ × ℝ :=
  ((∫ t, ∫ m, ∫ a, G.senderUtility a ∂k.ρ m ∂k.σ t ∂G.prior),
   (∫ t, ∫ m, ∫ a, G.receiverUtility a t ∂k.ρ m ∂k.σ t ∂G.prior))

def usedMessages (k : Profile Θ A M) : Set M :=
  ⋃ t : Θ, topSupport (k.σ t)

def Recommended (label : A → M) (k : Profile Θ A M) : Prop :=
  usedMessages k ⊆ Set.range label ∧
  ∀ a : A, label a ∈ usedMessages k → 0 < k.ρ (label a) {a}

end Model

/-- A deterministic report with a measurable left inverse has the decoded
Dirac posterior. The induced message law is the pushforward of the prior. -/
theorem separating_bayes {Θ M : Type*} [MeasurableSpace Θ] [MeasurableSpace M]
    [MeasurableSingletonClass Θ] [MeasurableSingletonClass M]
    (μ : Measure Θ) [IsProbabilityMeasure μ]
    (enc : Θ → M) (dec : M → Θ) (he : Measurable enc) (hd : Measurable dec)
    (hl : Function.LeftInverse dec enc) :
    JointLaw μ (fun t => Measure.dirac (enc t)) (fun m => Measure.dirac (dec m)) := by
  refine ⟨Measure.map enc μ, ⟨?_⟩, ?_, ?_⟩
  · rw [Measure.map_apply he MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · intro g hg
    rw [lintegral_map hg he]
    simp only [lintegral_dirac]
  · intro F hF
    have hm : Measurable (fun m => F (dec m, m)) :=
      hF.comp (hd.prodMk measurable_id)
    have hdec (t : Θ) : dec (enc t) = t := hl t
    simp only [lintegral_dirac]
    rw [lintegral_map hm he]
    simp only [hdec]

/-! ## Uniform grid and the revealing equilibrium -/

def gridPrior : Measure Cell :=
  ((Measure.count : Measure Cell) Set.univ)⁻¹ • (Measure.count : Measure Cell)

theorem gridPrior_probability : IsProbabilityMeasure gridPrior := by
  have hn : (Measure.count : Measure Cell) Set.univ ≠ 0 := by
    intro hz
    have hh := measure_mono_null (Set.subset_univ ({(0, 0)} : Set Cell)) hz
    simp at hh
  constructor
  rw [gridPrior, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hn (measure_ne_top _ _)

theorem gridPrior_atom (t : Cell) : gridPrior {t} ≠ 0 := by
  simp [gridPrior, smul_eq_mul]

def grid : Game Cell Act where
  prior := gridPrior
  probability := gridPrior_probability
  full := by
    intro t U _ ht hz
    exact gridPrior_atom t (measure_mono_null (Set.singleton_subset_iff.mpr ht) hz)
  senderUtility := uS
  receiverUtility := uR
  senderContinuous := continuous_of_discreteTopology
  receiverContinuous := continuous_of_discreteTopology

def halfWeight : ℝ≥0∞ := ENNReal.ofReal ((1 : ℝ) / 2)

def lottery (t : Cell) : Measure Act :=
  halfWeight • Measure.dirac (Sum.inl t.1 : Act) +
  halfWeight • Measure.dirac (Sum.inr t.2 : Act)

theorem lottery_probability (t : Cell) : IsProbabilityMeasure (lottery t) := by
  constructor
  simp only [lottery, add_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  unfold halfWeight
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem lottery_integral (t : Cell) (f : Act → ℝ) :
    (∫ a, f a ∂lottery t) =
      (1 / 2 : ℝ) * f (.inl t.1) + (1 / 2 : ℝ) * f (.inr t.2) := by
  have hi (a : Act) : Integrable f (halfWeight • Measure.dirac a) := by
    have h : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
    exact h.smul_measure (by simp [halfWeight])
  unfold lottery
  rw [integral_add_measure (hi _) (hi _), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [halfWeight, smul_eq_mul]

theorem lottery_sender (t : Cell) : (∫ a, uS a ∂lottery t) = 1 / 2 := by
  rw [lottery_integral]
  simp [uS]

theorem lottery_receiver (t : Cell) : (∫ a, uR a t ∂lottery t) = 1 := by
  rw [lottery_integral]
  norm_num [uR]

theorem lottery_supported {t : Cell} {a : Act}
    (ha : a ∈ topSupport (lottery t)) : uR a t = 1 := by
  by_contra hn
  let U : Set Act := {b | uR b t ≠ 1}
  apply ha U (isOpen_discrete _) hn
  have hr : (Sum.inl t.1 : Act) ∉ U := by simp [U, uR]
  have hc : (Sum.inr t.2 : Act) ∉ U := by simp [U, uR]
  simp [lottery, Measure.dirac_apply, hr, hc]

def reveal {M : Type*} [MeasurableSpace M] (enc : Cell → M) (dec : M → Cell) :
    Profile Cell Act M where
  σ t := Measure.dirac (enc t)
  ρ m := lottery (dec m)
  β m := Measure.dirac (dec m)

theorem reveal_equilibrium {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (enc : Cell → M) (dec : M → Cell)
    (hd : Measurable dec) (hl : Function.LeftInverse dec enc) :
    Equilibrium grid (reveal enc dec) := by
  let _ : IsProbabilityMeasure grid.prior := grid.probability
  refine { senderKernel := ?_, receiverKernel := ?_, beliefKernel := ?_,
           bayes := ?_, receiver := ?_, sender := ?_ }
  · constructor
    · intro t
      change IsProbabilityMeasure (Measure.dirac (enc t))
      infer_instance
    · intro B _
      exact measurable_of_countable _
  · refine ⟨fun m => lottery_probability (dec m), ?_⟩
    intro B _
    exact (measurable_of_countable (fun t : Cell => lottery t B)).comp hd
  · constructor
    · intro m
      change IsProbabilityMeasure (Measure.dirac (dec m))
      infer_instance
    · intro B _
      exact (measurable_of_countable (fun t : Cell => Measure.dirac t B)).comp hd
  · exact separating_bayes grid.prior enc dec (measurable_of_countable _) hd hl
  · intro m a ha b
    change a ∈ topSupport (lottery (dec m)) at ha
    change (∫ t, uR b t ∂Measure.dirac (dec m)) ≤
      (∫ t, uR a t ∂Measure.dirac (dec m))
    rw [integral_dirac, integral_dirac, lottery_supported ha]
    exact receiver_le_one _ _
  · intro t m _ n
    change (∫ a, uS a ∂lottery (dec n)) ≤ (∫ a, uS a ∂lottery (dec m))
    simp only [lottery_sender, le_refl]

theorem reveal_payoffs {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    (enc : Cell → M) (dec : M → Cell) (hl : Function.LeftInverse dec enc) :
    payoffs grid (reveal enc dec) = (1 / 2, 1) := by
  let _ : IsProbabilityMeasure gridPrior := gridPrior_probability
  have hdec (t : Cell) : dec (enc t) = t := hl t
  apply Prod.ext
  · change (∫ t, ∫ m, ∫ a, uS a ∂lottery (dec m) ∂Measure.dirac (enc t) ∂gridPrior) =
      1 / 2
    simp [lottery_sender, integral_const]
  · change (∫ t, ∫ m, ∫ a, uR a t ∂lottery (dec m) ∂Measure.dirac (enc t) ∂gridPrior) = 1
    simp [integral_dirac, hdec, lottery_receiver, integral_const]

/-- Convert the statewise support conditions into the almost-sure hypotheses
of the grid obstruction. No measurability of the union of supports is used. -/
theorem no_grid_recommendation {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [SecondCountableTopology M] (label : Act → M) (k : Profile Cell Act M)
    (he : Equilibrium grid k) (hr : Recommended label k)
    {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (hp : payoffs grid k = (v, 1)) : False := by
  let _ : IsProbabilityMeasure gridPrior := gridPrior_probability
  have hL : ∀ t, ∀ᵐ m ∂k.σ t, m ∈ Set.range label := by
    intro t
    filter_upwards [ae_topSupport (k.σ t)] with m hm
    exact hr.1 (Set.mem_iUnion.mpr ⟨t, hm⟩)
  have hO : ∀ t, ∀ᵐ m ∂k.σ t, ∀ n : M,
      (∫ a, uS a ∂k.ρ n) ≤ (∫ a, uS a ∂k.ρ m) := by
    intro t
    filter_upwards [ae_topSupport (k.σ t)] with m hm
    exact he.sender t m hm
  exact grid_obstruction gridPrior gridPrior_atom label k.σ k.ρ
    he.senderKernel.1 he.receiverKernel.1 hL hO hv0 hv1
    (congrArg Prod.fst hp) (congrArg Prod.snd hp)

theorem grid_failure {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [MeasurableSingletonClass M] [SecondCountableTopology M]
    (label : Act → M) (enc : Cell → M) (dec : M → Cell)
    (hd : Measurable dec) (hl : Function.LeftInverse dec enc) :
    ∃ k : Profile Cell Act M, Equilibrium grid k ∧ payoffs grid k = (1 / 2, 1) ∧
      ¬ ∃ k' : Profile Cell Act M, Equilibrium grid k' ∧ Recommended label k' ∧
        payoffs grid k' = payoffs grid k := by
  have hp := reveal_payoffs enc dec hl
  refine ⟨reveal enc dec, reveal_equilibrium enc dec hd hl, hp, ?_⟩
  rintro ⟨k', he, hr, heq⟩
  exact no_grid_recommendation label k' he hr (v := (1 : ℝ) / 2)
    (by norm_num) (by norm_num) (heq.trans hp)

/-- A probability measure on the given measurable space. In the economic
model the measurable space is always the Borel space. -/
structure WeakLaw (X : Type*) [MeasurableSpace X] where
  toMeasure : Measure X
  probability : IsProbabilityMeasure toMeasure

/-- Expectations of all continuous real tests. On each compact space in
our model every such test is bounded. -/
def weakTests {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (p : WeakLaw X) (f : {g : X → ℝ // Continuous g}) : ℝ :=
  ∫ x, f.val x ∂p.toMeasure

/-- The weak topology, defined as the initial topology of the family of
continuous-test expectations. -/
instance weakLawTopology (X : Type*) [TopologicalSpace X] [MeasurableSpace X] :
    TopologicalSpace (WeakLaw X) :=
  TopologicalSpace.induced (weakTests (X := X)) inferInstance

theorem weakLaw_continuous_integral {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (f : X → ℝ) (hf : Continuous f) :
    Continuous (fun p : WeakLaw X => ∫ x, f x ∂p.toMeasure) := by
  have h : Continuous (weakTests (X := X)) := continuous_induced_dom
  exact (continuous_pi_iff.mp h) ⟨f, hf⟩

/-- All three designated copies are topological embeddings, with the
probability spaces carrying the weak topology defined above. -/
structure Copies (Θ A M : Type*) [TopologicalSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace M] where
  label : A → M
  labelEmbedding : Topology.IsEmbedding label
  actionLaw : WeakLaw A → M
  actionLawEmbedding : Topology.IsEmbedding actionLaw
  stateLaw : WeakLaw Θ → M
  stateLawEmbedding : Topology.IsEmbedding stateLaw

/-- The universal assertion in the question, with a single designated
message for each action. The alternative profile must use the same game,
message space and designated embeddings. Only the two payoffs are equated. -/
def PayoffPreservation : Prop :=
  ∀ (Θ A M : Type)
    [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [CompactSpace Θ] [MetrizableSpace Θ] [Nontrivial Θ]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [CompactSpace A] [MetrizableSpace A] [Nontrivial A]
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [MetrizableSpace M] [Nontrivial M]
    (copies : Copies Θ A M) (G : Game Θ A) (k : Profile Θ A M),
    Equilibrium G k → ∃ k' : Profile Θ A M, Equilibrium G k' ∧
      Recommended copies.label k' ∧ payoffs G k' = payoffs G k

end FE270




namespace FE270

/-! ## Weak laws on finite discrete spaces -/

/-- Expand an expectation using the indicators of the individual points. -/
theorem integral_by_atoms {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype X]
    (p : Measure X) [IsProbabilityMeasure p] (f : X → ℝ) :
    (∫ x, f x ∂p) = ∑ i : X, (p {i}).toReal * f i := by
  classical
  let g (i : X) : X → ℝ := ({i} : Set X).indicator (fun _ => f i)
  have hi (i : X) (_ : i ∈ Finset.univ) : Integrable (g i) p := by
    exact (integrable_const (f i)).indicator (measurableSet_singleton i)
  have he (x : X) : f x = ∑ i : X, g i x := by
    simp [g]
  calc
    _ = ∫ x, ∑ i : X, g i x ∂p := by
      apply integral_congr_ae
      exact Eventually.of_forall he
    _ = ∑ i : X, ∫ x, g i x ∂p := integral_finsetSum _ hi
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold g
      rw [integral_indicator (measurableSet_singleton i), setIntegral_const]
      rfl

abbrev Cube (X : Type*) := X → Set.Icc (0 : ℝ) 1

def masses {X : Type*} [MeasurableSpace X] (p : WeakLaw X) : Cube X :=
  fun x => ⟨(p.toMeasure {x}).toReal, ENNReal.toReal_nonneg, by
    let _ := p.probability
    calc
      _ ≤ (p.toMeasure Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by rw [measure_univ, ENNReal.toReal_one]⟩

theorem masses_injective {X : Type*} [MeasurableSpace X] [Countable X] :
    Function.Injective (masses (X := X)) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩ h
  let _ : IsProbabilityMeasure p := hp
  let _ : IsProbabilityMeasure q := hq
  suffices p = q by
    subst q
    rfl
  apply Measure.ext_of_singleton
  intro x
  have hx : (p {x}).toReal = (q {x}).toReal :=
    congrArg (fun z : Cube X => (z x).val) h
  simpa only [ENNReal.ofReal_toReal (measure_ne_top p {x}),
    ENNReal.ofReal_toReal (measure_ne_top q {x})] using congrArg ENNReal.ofReal hx

theorem continuous_masses {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    Continuous (masses (X := X)) := by
  classical
  apply continuous_pi
  intro x
  let f : X → ℝ := ({x} : Set X).indicator (fun _ => (1 : ℝ))
  have hc : Continuous (fun p : WeakLaw X => (masses p x).val) := by
    have h := weakLaw_continuous_integral f continuous_of_discreteTopology
    have e : (fun p : WeakLaw X => ∫ y, f y ∂p.toMeasure) =
        fun p : WeakLaw X => (masses p x).val := by
      funext p
      unfold f
      rw [integral_indicator (measurableSet_singleton x), setIntegral_const]
      change (p.toMeasure {x}).toReal * (1 : ℝ) = (p.toMeasure {x}).toReal
      exact mul_one _
    rw [e] at h
    exact h
  exact hc.subtype_mk (fun p => (masses p x).property)

/-- Factoring a map through a continuous function gives an inequality
between the corresponding initial topologies. -/
theorem induced_through {D B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    (f : D → B) (g : B → C) (h : D → C)
    (cg : Continuous g) (he : ∀ x, g (f x) = h x) :
    induced f ‹TopologicalSpace B› ≤ induced h ‹TopologicalSpace C› := by
  let _ : TopologicalSpace D := induced f ‹TopologicalSpace B›
  have cf : Continuous f := continuous_induced_dom
  have ch : Continuous h := by
    have e : g ∘ f = h := funext he
    rw [← e]
    exact cg.comp cf
  exact continuous_iff_le_induced.mp ch

/-- The continuous extension of the weak tests to the entire coordinate cube. -/
def testsFromMasses {X : Type*} [TopologicalSpace X] [Fintype X]
    (z : Cube X) (f : {g : X → ℝ // Continuous g}) : ℝ :=
  ∑ i : X, (z i).val * f.val i

theorem masses_embedding {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X] :
    Topology.IsEmbedding (masses (X := X)) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp
    (continuous_masses (X := X))) ?_⟩, masses_injective⟩
  refine induced_through (masses (X := X)) (testsFromMasses (X := X))
    (weakTests (X := X)) ?_ ?_
  · apply continuous_pi
    intro f
    unfold testsFromMasses
    apply continuous_finsetSum
    intro i _
    have hi : Continuous (fun z : Cube X => z i) := continuous_apply i
    exact (continuous_subtype_val.comp hi).mul continuous_const
  · intro p
    funext f
    let _ := p.probability
    exact (integral_by_atoms p.toMeasure f.val).symm

end FE270


namespace FE270

/-! ## A message space with separate designated copies

The finite coordinates contain the action labels and a reporting channel.
The two cubes contain respectively the coordinates of mixed actions and
of beliefs. Their unused points are permitted off-path messages.
-/

abbrev Msg := (Act × Cell) × (Cube Act × Cube Cell)

def zeroCube (X : Type*) : Cube X := fun _ => ⟨0, le_rfl, zero_le_one⟩

def actionMessage (a : Act) : Msg :=
  ((a, (0, 0)), (zeroCube Act, zeroCube Cell))

def storeActionLaw (z : Cube Act) : Msg :=
  ((.inl 0, (0, 1)), (z, zeroCube Cell))

def storeStateLaw (z : Cube Cell) : Msg :=
  ((.inl 0, (0, 2)), (zeroCube Act, z))

def report (t : Cell) : Msg :=
  ((.inl 1, t), (zeroCube Act, zeroCube Cell))

def decode (m : Msg) : Cell := m.1.2

theorem decode_report : Function.LeftInverse decode report := fun _ => rfl

theorem embedding_of_decoder {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (g : Y → X) (hf : Continuous f) (hg : Continuous g)
    (hgf : Function.LeftInverse g f) : Topology.IsEmbedding f := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp hf) ?_⟩, hgf.injective⟩
  refine le_trans (induced_through f g (id : X → X) hg hgf) ?_
  intro U hU
  exact ⟨U, hU, rfl⟩

def messageCopies : Copies Cell Act Msg where
  label := actionMessage
  labelEmbedding := by
    apply embedding_of_decoder actionMessage (fun m => m.1.1)
    · exact (continuous_id.prodMk continuous_const).prodMk continuous_const
    · exact continuous_fst.comp continuous_fst
    · intro a
      rfl
  actionLaw := storeActionLaw ∘ masses
  actionLawEmbedding := by
    have he : Topology.IsEmbedding storeActionLaw := by
      apply embedding_of_decoder storeActionLaw (fun m => m.2.1)
      · exact continuous_const.prodMk (continuous_id.prodMk continuous_const)
      · exact continuous_fst.comp continuous_snd
      · intro z
        rfl
    exact he.comp masses_embedding
  stateLaw := storeStateLaw ∘ masses
  stateLawEmbedding := by
    have he : Topology.IsEmbedding storeStateLaw := by
      apply embedding_of_decoder storeStateLaw (fun m => m.2.2)
      · exact continuous_const.prodMk (continuous_const.prodMk continuous_id)
      · exact continuous_snd.comp continuous_snd
      · intro z
        rfl
    exact he.comp masses_embedding

/-- The decoder is a coordinate projection on the Borel product. -/
theorem decode_measurable : Measurable decode := by
  have hd : Continuous decode := continuous_snd.comp continuous_fst
  exact hd.measurable

end FE270


open FE270

/-- Negative answer to the universal payoff-preservation question.
The revealing equilibrium on the six-cell grid earns (1/2, 1).
Any replacement confined to the five designated action messages would
require six distinct labels, even without imposing positive following.
The message space contains separate topological copies of the actions,
weak action laws and weak state laws. -/
theorem resolution : ¬ FE270.PayoffPreservation := by
  intro preserve
  obtain ⟨k, he, _, hfail⟩ :=
    grid_failure messageCopies.label report decode decode_measurable decode_report
  exact hfail (preserve Cell Act Msg messageCopies grid k he)

#print axioms resolution
