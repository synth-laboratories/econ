
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped NNReal ENNReal

namespace FE232

/-! The algebraic calculation for geometric repetition. The ring homomorphism
`s` puts a nonnegative mass at the zero log-likelihood vector. Each `h i`
measures the total mass after tilting by the likelihood of state `i`. -/

section Geometric

variable {ι A : Type*} [CommSemiring A]
variable {s : ℝ≥0 →+* A} {h : ι → A →+* ℝ≥0} {C : A → ℝ}

def UnitMass (h : ι → A →+* ℝ≥0) (p : A) : Prop :=
  ∀ i, h i p = 1

lemma unitMass_mul {p q : A} (hp : UnitMass h p) (hq : UnitMass h q) :
    UnitMass h (p * q) := by
  intro i
  rw [map_mul, hp i, hq i, one_mul]

lemma unitMass_mix (hs : ∀ i x, h i (s x) = x)
    {p q : A} {x y : ℝ≥0} (hp : UnitMass h p) (hq : UnitMass h q)
    (hxy : x + y = 1) : UnitMass h (s x * p + s y * q) := by
  intro i
  rw [map_add, map_mul, map_mul, hs, hs, hp i, hq i, mul_one, mul_one, hxy]

/-- The price is used only on normalized laws. Its values elsewhere play no role. -/
structure PriceRules (s : ℝ≥0 →+* A) (h : ι → A →+* ℝ≥0) (C : A → ℝ) : Prop where
  nonneg : ∀ p, UnitMass h p → 0 ≤ C p
  independent : ∀ p q, UnitMass h p → UnitMass h q → C (p * q) = C p + C q
  dilute : ∀ (t u : ℝ≥0) (p : A), t + u = 1 → UnitMass h p →
    C (s u + s t * p) = (t : ℝ) * C p

lemma price_one (rules : PriceRules s h C) : C 1 = 0 := by
  have h1 : UnitMass h 1 := fun i => map_one (h i)
  have e := rules.independent 1 1 h1 h1
  rw [one_mul] at e
  linarith

/-- Pricing a geometric repetition uses just one application of dilution. -/
lemma geometric_price (rules : PriceRules s h C) {p G : A} {t u : ℝ≥0}
    (hp : UnitMass h p) (hG : UnitMass h G) (htu : t + u = 1)
    (eG : G = s u + s t * (p * G)) :
    (u : ℝ) * C G = (t : ℝ) * C p := by
  have e : C G = (t : ℝ) * (C p + C G) := by
    calc
      C G = C (s u + s t * (p * G)) := congrArg C eG
      _ = _ := by
        rw [rules.dilute t u _ htu (unitMass_mul hp hG),
          rules.independent p G hp hG]
  have htu' : (t : ℝ) + (u : ℝ) = 1 := by exact_mod_cast htu
  have hu : (u : ℝ) = 1 - (t : ℝ) := by linarith only [htu']
  rw [hu]
  linarith only [e]

/-- Two expansions of the same convolution isolate the initial run of `p`.
Cancellation takes place in the space of finite measures, before applying price. -/
lemma geometric_factor (s : ℝ≥0 →+* A)
    (cancel : ∀ x y z : A, x + z = y + z → x = y)
    {p q H J : A} {a b u v : ℝ≥0} (hv : 0 < v)
    (eJ : J = s v + s a * (p * J))
    (eH : H = s u + s a * (p * H) + s b * (q * H)) :
    H = J * (s (u / v) + s (b / v) * (q * H)) := by
  have scale (x : ℝ≥0) : s v * s (x / v) = s x := by
    rw [← map_mul, mul_comm, div_mul_cancel₀ _ hv.ne']
  have e : s v * H = s v * (J * (s (u / v) + s (b / v) * (q * H))) := by
    apply cancel _ _ (s a * (p * J * H))
    calc
      s v * H + s a * (p * J * H) = (s v + s a * (p * J)) * H := by ring
      _ = J * H := congrArg (fun z => z * H) eJ.symm
      _ = J * (s u + s a * (p * H) + s b * (q * H)) :=
        congrArg (fun z => J * z) eH
      _ = _ := by
        rw [← scale u, ← scale b]
        ring
  have inv : s (v⁻¹) * s v = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hv.ne', map_one]
  calc
    H = s (v⁻¹) * (s v * H) := by rw [← mul_assoc, inv, one_mul]
    _ = s (v⁻¹) * (s v * (J * (s (u / v) + s (b / v) * (q * H)))) :=
      congrArg (fun z => s (v⁻¹) * z) e
    _ = _ := by rw [← mul_assoc, inv, one_mul]

/-- Existence of normalized geometric laws is a property of the law domain.
The conclusion is affinity even for a revealed mixture of two informative laws. -/
theorem mixture_price_of_geometric
    (hs : ∀ i x, h i (s x) = x)
    (cancel : ∀ x y z : A, x + z = y + z → x = y)
    (geom : ∀ (p : A) (t u : ℝ≥0), UnitMass h p → t + u = 1 → 0 < u →
      ∃ G, UnitMass h G ∧ G = s u + s t * (p * G))
    (rules : PriceRules s h C) {p q : A} {x y : ℝ≥0}
    (hp : UnitMass h p) (hq : UnitMass h q) (hxy : x + y = 1) :
    C (s x * p + s y * q) = (x : ℝ) * C p + (y : ℝ) * C q := by
  let t : ℝ≥0 := 1 / 2
  let a := t * x
  let b := t * y
  let v := t + b
  let m := s x * p + s y * q
  have ht : 0 < t := by norm_num [t]
  have htt : t + t = 1 := by norm_num [t]
  have hv : 0 < v := add_pos_of_pos_of_nonneg ht b.property
  have hav : a + v = 1 := by
    calc
      a + v = t + t * (x + y) := by
        dsimp only [a, v, b]
        ring
      _ = 1 := by rw [hxy, mul_one, htt]
  have hm : UnitMass h m := unitMass_mix hs hp hq hxy
  obtain ⟨H, hH, eH⟩ := geom m t t hm htt ht
  obtain ⟨J, hJ, eJ⟩ := geom p a v hp hav hv
  have eH' : H = s t + s a * (p * H) + s b * (q * H) := by
    refine eH.trans ?_
    dsimp only [m, a, b]
    rw [map_mul, map_mul]
    ring
  have factor := geometric_factor s cancel hv eJ eH'
  have priceH := geometric_price rules hm hH htt eH
  have priceJ := geometric_price rules hp hJ hav eJ
  have hcoin : b / v + t / v = 1 := by
    rw [← add_div, add_comm b t]
    exact div_self hv.ne'
  have hD : UnitMass h (s (t / v) + s (b / v) * (q * H)) := by
    intro i
    rw [map_add, map_mul, hs, hs, unitMass_mul hq hH i, mul_one, add_comm]
    exact hcoin
  have decomp : C H = C J + ((b / v : ℝ≥0) : ℝ) * (C q + C H) := by
    calc
      C H = C (J * (s (t / v) + s (b / v) * (q * H))) := congrArg C factor
      _ = _ := by
        rw [rules.independent _ _ hJ hD,
          rules.dilute _ _ _ hcoin (unitMass_mul hq hH),
          rules.independent q H hq hH]
  have bv : (v : ℝ) * ((b / v : ℝ≥0) : ℝ) = (b : ℝ) := by
    have e : v * (b / v) = b := by rw [mul_comm, div_mul_cancel₀ _ hv.ne']
    exact_mod_cast e
  have scaled : (v : ℝ) * C H = (a : ℝ) * C p + (b : ℝ) * (C q + C H) := by
    calc
      (v : ℝ) * C H = (v : ℝ) * (C J + ((b / v : ℝ≥0) : ℝ) * (C q + C H)) :=
        congrArg (fun z : ℝ => (v : ℝ) * z) decomp
      _ = _ := by rw [mul_add, ← mul_assoc, priceJ, bv]
  have ve : (v : ℝ) = (t : ℝ) + (b : ℝ) := rfl
  have ae : (a : ℝ) = (t : ℝ) * (x : ℝ) := rfl
  have be : (b : ℝ) = (t : ℝ) * (y : ℝ) := rfl
  rw [ve, ae, be] at scaled
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  apply mul_left_cancel₀ ht'
  change (t : ℝ) * C m = _
  rw [← priceH]
  linarith only [scaled]

end Geometric

/-! The economic primitives on arbitrary measurable signal spaces. -/

noncomputable section

universe u

variable {Θ Ω : Type u} [Fintype Θ] [DecidableEq Θ] [MeasurableSpace Ω]

def logRatio (μ ν : Measure Ω) (ω : Ω) : ℝ :=
  Real.log ((μ.rnDeriv ν ω).toReal)

structure Experiment (Θ Ω : Type u) [Fintype Θ] [DecidableEq Θ] [MeasurableSpace Ω] where
  law : Θ → Measure Ω
  prob : ∀ i, IsProbabilityMeasure (law i)
  ac : ∀ i j, law i ≪ law j
  moments : ∀ (i : Θ) (a : Θ → ℕ),
    Integrable (fun ω => ∏ j ∈ Finset.univ.erase i,
      |logRatio (law i) (law j) ω| ^ a j) (law i)

/-- Bayes' rule for the uniform prior, with both sides multiplied by the
number of states. The same constant multiplies both posterior laws below. -/
def IsPosterior (p : Experiment Θ Ω) (b : Ω → Θ → ℝ≥0∞) : Prop :=
  Measurable b ∧ (∀ ω, ∑ i, b ω i = 1) ∧
    ∀ i, (∑ j, p.law j).withDensity (fun ω => b ω i) = p.law i

structure Cost (Θ : Type u) [Fintype Θ] [DecidableEq Θ] where
  eval : ∀ {S : Type u} [MeasurableSpace S], Experiment Θ S → ℝ

structure ThreeAxioms (K : Cost Θ) : Prop where
  nonneg : ∀ {S : Type u} [MeasurableSpace S] (p : Experiment Θ S), 0 ≤ K.eval p
  invariant : ∀ {S T : Type u} [MeasurableSpace S] [MeasurableSpace T]
    (p : Experiment Θ S) (q : Experiment Θ T)
    (b : S → Θ → ℝ≥0∞) (c : T → Θ → ℝ≥0∞),
    IsPosterior p b → IsPosterior q c →
    (∑ i, p.law i).map b = (∑ i, q.law i).map c → K.eval p = K.eval q
  independent : ∀ {S T : Type u} [MeasurableSpace S] [MeasurableSpace T]
    (p : Experiment Θ S) (q : Experiment Θ T) (r : Experiment Θ (S × T)),
    (∀ i, r.law i = (p.law i).prod (q.law i)) → K.eval r = K.eval p + K.eval q
  dilute : ∀ {S : Type u} [MeasurableSpace S]
    (p : Experiment Θ S) (r : Experiment Θ (S ⊕ Unit)) (t u : ℝ≥0),
    t + u = 1 →
    (∀ i, r.law i = (t : ℝ≥0∞) • (p.law i).map (Sum.inl : S → S ⊕ Unit) +
      (u : ℝ≥0∞) • Measure.dirac (Sum.inr () : S ⊕ Unit)) →
    K.eval r = (t : ℝ) * K.eval p

def Represents (K : Cost Θ) (β : Θ → Θ → ℝ) : Prop :=
  ∀ {S : Type u} [MeasurableSpace S] (p : Experiment Θ S),
    K.eval p = ∑ i, ∑ j ∈ Finset.univ.erase i,
      β i j * ∫ ω, logRatio (p.law i) (p.law j) ω ∂(p.law i)

end

end FE232


namespace FE232

noncomputable section

/-! Extend the price using only positive measures. A fixed positive correction
for each state makes the tilted masses equal. This avoids constructing a
signed measure algebra for the state separation argument. -/

section Extension

variable {ι A : Type*} [CommSemiring A]
variable {s : ℝ≥0 →+* A} {h : ι → A →+* ℝ≥0} {C : A → ℝ}

def Balanced (h : ι → A →+* ℝ≥0) (x : A) : Prop :=
  ∀ i j, h i x = h j x

def AffinePrice (s : ℝ≥0 →+* A) (h : ι → A →+* ℝ≥0) (C : A → ℝ) : Prop :=
  ∀ (p q : A) (a b : ℝ≥0), UnitMass h p → UnitMass h q → a + b = 1 →
    C (s a * p + s b * q) = (a : ℝ) * C p + (b : ℝ) * C q

def massPrice (s : ℝ≥0 →+* A) (h : ι → A →+* ℝ≥0) (C : A → ℝ)
    (o : ι) (x : A) : ℝ :=
  (h o x : ℝ) * C (s ((h o x)⁻¹) * x)

lemma balanced_as_mass {o : ι} (hs : ∀ i a, h i (s a) = a)
    (hz : ∀ x, h o x = 0 → x = 0) {x : A} (hx : Balanced h x) :
    ∃ (a : ℝ≥0) (p : A), UnitMass h p ∧ x = s a * p := by
  by_cases he : h o x = 0
  · refine ⟨0, 1, fun i => map_one (h i), ?_⟩
    rw [hz x he, map_zero, zero_mul]
  refine ⟨h o x, s ((h o x)⁻¹) * x, ?_, ?_⟩
  · intro i
    rw [map_mul, hs, hx i o, inv_mul_cancel₀ he]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ he, map_one, one_mul]

lemma massPrice_scaled (hs : ∀ i a, h i (s a) = a) (o : ι)
    {p : A} (hp : UnitMass h p) (a : ℝ≥0) :
    massPrice s h C o (s a * p) = (a : ℝ) * C p := by
  unfold massPrice
  rw [map_mul, hs, hp o, mul_one]
  by_cases ha : a = 0
  · simp [ha]
  · rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]

lemma massPrice_add {o : ι} (hs : ∀ i a, h i (s a) = a)
    (hz : ∀ x, h o x = 0 → x = 0) (aff : AffinePrice s h C)
    {x y : A} (hx : Balanced h x) (hy : Balanced h y) :
    massPrice s h C o (x + y) = massPrice s h C o x + massPrice s h C o y := by
  obtain ⟨a, p, hp, rfl⟩ := balanced_as_mass hs hz hx
  obtain ⟨b, q, hq, rfl⟩ := balanced_as_mass hs hz hy
  rw [massPrice_scaled hs o hp, massPrice_scaled hs o hq]
  by_cases ha : a = 0
  · simp [ha, massPrice_scaled hs o hq]
  have hpos : 0 < a := pos_iff_ne_zero.mpr ha
  have hsum : 0 < a + b := add_pos_of_pos_of_nonneg hpos b.property
  have hab : a / (a + b) + b / (a + b) = 1 := by
    rw [← add_div, div_self hsum.ne']
  have hm := unitMass_mix hs hp hq hab
  have val (r : ℝ≥0) : (a + b) * (r / (a + b)) = r := by
    rw [mul_comm, div_mul_cancel₀ _ hsum.ne']
  have fac (r : ℝ≥0) : s (a + b) * s (r / (a + b)) = s r := by
    rw [← map_mul, val]
  have rv (r : ℝ≥0) : ((a + b : ℝ≥0) : ℝ) * ((r / (a + b) : ℝ≥0) : ℝ) = (r : ℝ) := by
    exact_mod_cast val r
  have decomp : s (a + b) * (s (a / (a + b)) * p + s (b / (a + b)) * q) =
      s a * p + s b * q := by
    rw [mul_add, ← mul_assoc, fac, ← mul_assoc, fac]
  rw [← decomp, massPrice_scaled hs o hm, aff p q _ _ hp hq hab,
    mul_add, ← mul_assoc, rv, ← mul_assoc, rv]

lemma massPrice_scale {o : ι} (hs : ∀ i a, h i (s a) = a)
    (hz : ∀ x, h o x = 0 → x = 0) (t : ℝ≥0) {x : A} (hx : Balanced h x) :
    massPrice s h C o (s t * x) = (t : ℝ) * massPrice s h C o x := by
  obtain ⟨a, p, hp, rfl⟩ := balanced_as_mass hs hz hx
  rw [← mul_assoc, ← map_mul, massPrice_scaled hs o hp,
    massPrice_scaled hs o hp, NNReal.coe_mul, mul_assoc]

/-- The cross identity expresses annihilation of the product of two
zero-mass differences without ever subtracting measures. -/
structure PositiveExtension (s : ℝ≥0 →+* A) (h : ι → A →+* ℝ≥0)
    (C : A → ℝ) (L : A →+ ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ L x
  scale : ∀ (a : ℝ≥0) x, L (s a * x) = (a : ℝ) * L x
  unit : ∀ p, UnitMass h p → L p = C p + L 1
  cross : ∀ x y z w, (∀ i, h i x = h i y) → (∀ i, h i z = h i w) →
    L (x * z) + L (y * w) = L (x * w) + L (y * z)

lemma extension_cross {o : ι} (hs : ∀ i a, h i (s a) = a)
    (hz : ∀ x, h o x = 0 → x = 0) (rules : PriceRules s h C)
    (L : A →+ ℝ) (scaleL : ∀ (a : ℝ≥0) x, L (s a * x) = (a : ℝ) * L x)
    (priceL : ∀ p, UnitMass h p → L p = C p + L 1)
    (r : A → A) (hr : ∀ x, Balanced h (x + r x))
    (heq : ∀ x y, (∀ i, h i x = h i y) → r x = r y)
    (x y z w : A) (ex : ∀ i, h i x = h i y) (ez : ∀ i, h i z = h i w) :
    L (x * z) + L (y * w) = L (x * w) + L (y * z) := by
  have prod (v u : A) (hv : Balanced h v) (hu : Balanced h u) :
      L (v * u) + (h o v : ℝ) * (h o u : ℝ) * L 1 =
        (h o v : ℝ) * L u + (h o u : ℝ) * L v := by
    obtain ⟨a, p, hp, rfl⟩ := balanced_as_mass hs hz hv
    obtain ⟨b, q, hq, rfl⟩ := balanced_as_mass hs hz hu
    have e : s a * p * (s b * q) = s (a * b) * (p * q) := by
      rw [map_mul]
      ring
    have ep : h o (s a * p) = a := by rw [map_mul, hs, hp o, mul_one]
    have eq : h o (s b * q) = b := by rw [map_mul, hs, hq o, mul_one]
    rw [e, ep, eq, scaleL, scaleL, scaleL, priceL _ (unitMass_mul hp hq),
      priceL p hp, priceL q hq, rules.independent p q hp hq, NNReal.coe_mul]
    ring
  have xy : h o (x + r x) = h o (y + r y) := by
    rw [map_add, map_add, ex o, heq x y ex]
  have zw : h o (z + r z) = h o (w + r w) := by
    rw [map_add, map_add, ez o, heq z w ez]
  have e₁ := prod _ _ (hr x) (hr z)
  have e₂ := prod _ _ (hr y) (hr w)
  have e₃ := prod _ _ (hr x) (hr w)
  have e₄ := prod _ _ (hr y) (hr z)
  rw [xy, zw] at e₁
  rw [xy] at e₃
  rw [zw] at e₄
  have aux : L ((x + r x) * (z + r z)) + L ((y + r y) * (w + r w)) =
      L ((x + r x) * (w + r w)) + L ((y + r y) * (z + r z)) := by
    linarith only [e₁, e₂, e₃, e₄]
  rw [heq x y ex, heq z w ez] at aux
  simp only [add_mul, mul_add, map_add] at aux
  linarith only [aux]

variable [Fintype ι]

def fill (s : ℝ≥0 →+* A) (h : ι → A →+* ℝ≥0) (c : ι → A) (x : A) : A :=
  ∑ j, s (h j x) * c j

lemma fill_add (s : ℝ≥0 →+* A) (h : ι → A →+* ℝ≥0) (c : ι → A) (x y : A) :
    fill s h c (x + y) = fill s h c x + fill s h c y := by
  simp only [fill, map_add, add_mul, Finset.sum_add_distrib]

lemma fill_scale (hs : ∀ i a, h i (s a) = a) (c : ι → A) (a : ℝ≥0) (x : A) :
    fill s h c (s a * x) = s a * fill s h c x := by
  simp only [fill, map_mul, hs, Finset.mul_sum, mul_assoc]

lemma fill_equal (s : ℝ≥0 →+* A) (c : ι → A) {x y : A}
    (e : ∀ i, h i x = h i y) : fill s h c x = fill s h c y := by
  simp only [fill, e]

lemma balanced_fill [DecidableEq ι] (hs : ∀ i a, h i (s a) = a)
    {c : ι → A} (hc : ∀ i j, h i (c j) = if i = j then 1 else 2) (x : A) :
    Balanced h (x + fill s h c x) := by
  have total (i : ι) : h i (x + fill s h c x) = ∑ j, (h j x + h j x) := by
    simp only [fill, map_add, map_sum, map_mul, hs]
    calc
      _ = (∑ j, if i = j then h j x else 0) + ∑ j, h j x * h i (c j) := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hc i j]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, mul_two]
  intro i j
  exact (total i).trans (total j).symm

/-- The correction extends the price up to a common constant on normalized
laws. Its value is nonnegative on every positive measure. -/
theorem positive_extension_of_geometric [DecidableEq ι] {o : ι}
    (hs : ∀ i a, h i (s a) = a) (hz : ∀ x, h o x = 0 → x = 0)
    (c : ι → A) (hc : ∀ i j, h i (c j) = if i = j then 1 else 2)
    (cancel : ∀ x y z : A, x + z = y + z → x = y)
    (geom : ∀ (p : A) (t u : ℝ≥0), UnitMass h p → t + u = 1 → 0 < u →
      ∃ G, UnitMass h G ∧ G = s u + s t * (p * G))
    (rules : PriceRules s h C) : ∃ L : A →+ ℝ, PositiveExtension s h C L := by
  have aff : AffinePrice s h C := by
    intro p q a b hp hq hab
    exact mixture_price_of_geometric hs cancel geom rules hp hq hab
  have hbal := balanced_fill hs hc
  let L : A →+ ℝ :=
    { toFun := fun x => massPrice s h C o (x + fill s h c x)
      map_zero' := by simp [fill, massPrice]
      map_add' := by
        intro x y
        rw [fill_add, add_add_add_comm]
        exact massPrice_add hs hz aff (hbal x) (hbal y) }
  have hn : ∀ x, 0 ≤ L x := by
    intro x
    change 0 ≤ massPrice s h C o (x + fill s h c x)
    obtain ⟨a, p, hp, e⟩ := balanced_as_mass hs hz (hbal x)
    rw [e, massPrice_scaled hs o hp]
    exact mul_nonneg a.property (rules.nonneg p hp)
  have hscale : ∀ (a : ℝ≥0) x, L (s a * x) = (a : ℝ) * L x := by
    intro a x
    change massPrice s h C o (s a * x + fill s h c (s a * x)) =
      (a : ℝ) * massPrice s h C o (x + fill s h c x)
    rw [fill_scale hs, ← mul_add]
    exact massPrice_scale hs hz a (hbal x)
  have hbf : Balanced h (fill s h c 1) := by
    intro i j
    have e := hbal 1 i j
    rw [map_add, map_add, map_one, map_one] at e
    exact add_left_cancel e
  have base (p : A) (hp : UnitMass h p) :
      L p = C p + massPrice s h C o (fill s h c 1) := by
    have e : fill s h c p = fill s h c 1 :=
      fill_equal s c (fun i => (hp i).trans (map_one (h i)).symm)
    have hb : Balanced h p := fun i j => (hp i).trans (hp j).symm
    change massPrice s h C o (p + fill s h c p) = _
    rw [e, massPrice_add hs hz aff hb hbf]
    simp [massPrice, hp o]
  have hu : ∀ p, UnitMass h p → L p = C p + L 1 := by
    intro p hp
    have h1 : UnitMass h 1 := fun i => map_one (h i)
    rw [base p hp, base 1 h1, price_one rules, zero_add]
  refine ⟨L, hn, hscale, hu, ?_⟩
  exact extension_cross hs hz rules L hscale hu (fill s h c) hbal
    (fun _ _ e => fill_equal s c e)

end Extension

/-! State separation by two successive differences of the positive extension. -/

section Separation

variable {ι A : Type*} [CommSemiring A]
variable {s : ℝ≥0 →+* A} {h : ι → A →+* ℝ≥0} {C : A → ℝ}
variable {L : A →+ ℝ} {d : ι → A}

def diffAt (L : A →+ ℝ) (v x : A) : ℝ := L (v * x) - L x

def statePart (h : ι → A →+* ℝ≥0) (d : ι → A) (L : A →+ ℝ)
    (i : ι) (x : A) : ℝ :=
  diffAt L (d i) (d i * x) - diffAt L (d i) x -
    (h i x : ℝ) * (diffAt L (d i) (d i * 1) - diffAt L (d i) 1)

lemma diffAt_add (L : A →+ ℝ) (v x y : A) :
    diffAt L v (x + y) = diffAt L v x + diffAt L v y := by
  simp only [diffAt, mul_add, map_add]
  ring

lemma diffAt_scale (E : PositiveExtension s h C L) (v : A) (a : ℝ≥0) (x : A) :
    diffAt L v (s a * x) = (a : ℝ) * diffAt L v x := by
  unfold diffAt
  rw [mul_left_comm v (s a) x, E.scale, E.scale, mul_sub]

lemma statePart_add (h : ι → A →+* ℝ≥0) (d : ι → A) (L : A →+ ℝ)
    (i : ι) (x y : A) :
    statePart h d L i (x + y) = statePart h d L i x + statePart h d L i y := by
  simp only [statePart, mul_add, diffAt_add, map_add, NNReal.coe_add, add_mul]
  ring

lemma statePart_scale (hs : ∀ i a, h i (s a) = a)
    (E : PositiveExtension s h C L) (d : ι → A) (i : ι) (a : ℝ≥0) (x : A) :
    statePart h d L i (s a * x) = (a : ℝ) * statePart h d L i x := by
  unfold statePart
  rw [mul_left_comm (d i) (s a) x, diffAt_scale E, diffAt_scale E,
    map_mul, hs, NNReal.coe_mul]
  ring

/-- Each state component satisfies the Leibniz rule for its own tilted mass. -/
lemma statePart_mul [DecidableEq ι] (hs : ∀ i a, h i (s a) = a)
    (hd : ∀ i j, h i (d j) = if i = j then 2 else 1)
    (E : PositiveExtension s h C L) (i : ι) (x y : A) :
    statePart h d L i (x * y) =
      (h i x : ℝ) * statePart h d L i y + (h i y : ℝ) * statePart h d L i x := by
  have pair (v : A) (j : ι) :
      h j (d i * v + s (h i v)) = h j (v + s (h i v) * d i) := by
    rw [map_add, map_add, map_mul, map_mul, hs, hd j i]
    by_cases e : j = i
    · rw [ite_eq_left e, e]
      ring
    · rw [ite_eq_right e, one_mul, mul_one]
  have paired (z w : A) (he : ∀ j, h j z = h j w) :
      diffAt L (d i) (x * z) - (h i x : ℝ) * diffAt L (d i) z =
      diffAt L (d i) (x * w) - (h i x : ℝ) * diffAt L (d i) w := by
    have e := E.cross _ _ z w (pair x) he
    simp only [add_mul, mul_assoc, map_add, E.scale] at e
    unfold diffAt
    linarith only [e]
  have e := paired _ _ (pair y)
  have d0 : diffAt L (d i) (s (h i y)) =
      (h i y : ℝ) * diffAt L (d i) 1 := by
    simpa only [mul_one] using diffAt_scale E (d i) (h i y) 1
  rw [mul_add x, mul_add x, mul_left_comm x (d i) y,
    mul_comm x (s (h i y)), mul_left_comm x (s (h i y)) (d i),
    mul_comm x (d i)] at e
  simp only [diffAt_add, diffAt_scale E, d0] at e
  unfold statePart
  rw [map_mul, NNReal.coe_mul, mul_one]
  linarith only [e]

/-- Adding the state components recovers the original price exactly. -/
theorem sum_statePart [Fintype ι] [DecidableEq ι]
    (hd : ∀ i j, h i (d j) = if i = j then 2 else 1)
    (E : PositiveExtension s h C L) {p : A} (hp : UnitMass h p) :
    C p = ∑ i, statePart h d L i p := by
  let P := ∑ i, (d i * d i + 1)
  let Q := ∑ i, (d i + d i)
  have agree (j : ι) : h j P = h j (Q + 1) := by
    simp only [P, Q, map_sum, map_add, map_mul, map_one]
    calc
      _ = ∑ i, (h j (d i) + h j (d i) + if j = i then (1 : ℝ≥0) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hd j i]
        by_cases e : j = i <;> norm_num [e]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp
  have he := E.cross P (Q + 1) p 1 agree (fun i => (hp i).trans (map_one (h i)).symm)
  simp only [P, Q, add_mul, mul_one, one_mul, mul_assoc, Finset.sum_mul,
    map_add, map_sum, Finset.sum_add_distrib] at he
  have hu : ∀ i, h i p = 1 := hp
  simp only [statePart, diffAt, hu, NNReal.coe_one, one_mul, mul_one,
    Finset.sum_sub_distrib]
  linarith only [he, E.unit p hp]

end Separation

end

end FE232


namespace FE232

noncomputable section

/-! Concrete positive laws. The extra common coordinate is harmless because
likelihoods use coordinate differences. Keeping the entire finite product
makes convolution and translation available on the ambient vector space. -/

variable {Θ : Type*} [Fintype Θ]

def tilt (o i : Θ) (x : Θ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (x i - x o))

def radius (x : Θ → ℝ) : ℝ≥0∞ := ENNReal.ofReal ‖x‖

def weight (o i : Θ) (k : ℕ) (x : Θ → ℝ) : ℝ≥0∞ :=
  tilt o i x * radius x ^ k

def moment (o i : Θ) (k : ℕ) (μ : Measure (Θ → ℝ)) : ℝ≥0∞ :=
  ∫⁻ x, weight o i k x ∂μ

lemma tilt_measurable (o i : Θ) : Measurable (tilt o i) := by
  have hf : Continuous (fun x : Θ → ℝ => Real.exp (x i - x o)) := by fun_prop
  exact hf.measurable.ennreal_ofReal

lemma radius_measurable : Measurable (radius (Θ := Θ)) := by
  have hf : Continuous (fun x : Θ → ℝ => ‖x‖) := continuous_norm
  exact hf.measurable.ennreal_ofReal

lemma weight_measurable (o i : Θ) (k : ℕ) : Measurable (weight o i k) := by
  exact (tilt_measurable o i).mul (radius_measurable.pow_const k)

lemma tilt_pos (o i : Θ) (x : Θ → ℝ) : 0 < tilt o i x :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

lemma tilt_finite (o i : Θ) (x : Θ → ℝ) : tilt o i x ≠ ∞ :=
  ENNReal.ofReal_ne_top

lemma weight_finite (o i : Θ) (k : ℕ) (x : Θ → ℝ) : weight o i k x ≠ ∞ := by
  apply ENNReal.mul_ne_top (tilt_finite o i x)
  apply ENNReal.pow_ne_top
  exact ENNReal.ofReal_ne_top

@[simp] lemma tilt_self (o : Θ) (x : Θ → ℝ) : tilt o o x = 1 := by
  simp [tilt]

@[simp] lemma tilt_zero (o i : Θ) : tilt o i 0 = 1 := by
  simp [tilt]

lemma tilt_add (o i : Θ) (x y : Θ → ℝ) :
    tilt o i (x + y) = tilt o i x * tilt o i y := by
  unfold tilt
  simp only [Pi.add_apply]
  rw [show x i + y i - (x o + y o) = (x i - x o) + (y i - y o) by ring,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma radius_add_le (x y : Θ → ℝ) : radius (x + y) ≤ radius x + radius y := by
  unfold radius
  rw [← ENNReal.ofReal_add (norm_nonneg x) (norm_nonneg y)]
  exact ENNReal.ofReal_le_ofReal (norm_add_le x y)

lemma moment_zero (o i : Θ) (μ : Measure (Θ → ℝ)) :
    moment o i 0 μ = ∫⁻ x, tilt o i x ∂μ := by
  simp [moment, weight]

lemma moment_base (o : Θ) (μ : Measure (Θ → ℝ)) :
    moment o o 0 μ = μ Set.univ := by
  simp [moment_zero]

lemma test_finSum {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) (f : κ → α → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) :
    (∫⁻ x, ∑ j ∈ s, f j x ∂μ) = ∑ j ∈ s, ∫⁻ x, f j x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha, lintegral_add_left (hf a), ih]

def lawConv (μ ν : Measure (Θ → ℝ)) : Measure (Θ → ℝ) :=
  (μ.prod ν).map (fun z => z.1 + z.2)

lemma test_lawConv (μ ν : Measure (Θ → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : (Θ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂lawConv μ ν) = ∫⁻ x, ∫⁻ y, f (x + y) ∂ν ∂μ := by
  unfold lawConv
  rw [lintegral_map hf measurable_add]
  exact lintegral_prod _ (hf.comp measurable_add).aemeasurable

/-- The binomial estimate retains the coefficient one on the highest
moment. It applies to finite measures without normalization. -/
lemma moment_lawConv_le (o i : Θ) (k : ℕ) (μ ν : Measure (Θ → ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    moment o i k (lawConv μ ν) ≤
      ∑ j ∈ Finset.range (k + 1),
        moment o i j μ * (moment o i (k - j) ν * (k.choose j : ℝ≥0∞)) := by
  have inner (x : Θ → ℝ) :
      (∫⁻ y, ∑ j ∈ Finset.range (k + 1),
        weight o i j x * (weight o i (k - j) y * (k.choose j : ℝ≥0∞)) ∂ν) =
      ∑ j ∈ Finset.range (k + 1),
        weight o i j x * (moment o i (k - j) ν * (k.choose j : ℝ≥0∞)) := by
    rw [test_finSum _ (fun j y => weight o i j x *
      (weight o i (k - j) y * (k.choose j : ℝ≥0∞)))
      (fun j => measurable_const.mul ((weight_measurable o i (k - j)).mul measurable_const))]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hfc : Measurable (fun y => weight o i (k - j) y * (k.choose j : ℝ≥0∞)) :=
      (weight_measurable o i (k - j)).mul measurable_const
    rw [lintegral_const_mul _ hfc,
      lintegral_mul_const _ (weight_measurable o i (k - j))] <;> rfl
  rw [moment, test_lawConv μ ν (weight_measurable o i k)]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ∑ j ∈ Finset.range (k + 1),
        weight o i j x * (weight o i (k - j) y * (k.choose j : ℝ≥0∞)) ∂ν ∂μ := by
      apply lintegral_mono
      intro x
      apply lintegral_mono
      intro y
      simp only [weight, tilt_add]
      calc
        _ ≤ tilt o i x * tilt o i y * (radius x + radius y) ^ k := by
          gcongr
          exact radius_add_le x y
        _ = _ := by
          rw [add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
    _ = _ := by
      simp_rw [inner]
      rw [test_finSum _ (fun j x => weight o i j x *
        (moment o i (k - j) ν * (k.choose j : ℝ≥0∞)))
        (fun j => (weight_measurable o i j).mul measurable_const)]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [lintegral_mul_const _ (weight_measurable o i j)] <;> rfl

/-- Every state tilt has finite moments of all orders, including order zero. -/
structure LogLaw (o : Θ) where
  μ : Measure (Θ → ℝ)
  fin : ∀ i k, moment o i k μ ≠ ∞

namespace LogLaw

variable {o : Θ}

instance (p : LogLaw o) : IsFiniteMeasure p.μ where
  measure_univ_lt_top := by
    rw [← moment_base o]
    exact lt_top_iff_ne_top.mpr (p.fin o 0)

lemma ext_measure {p q : LogLaw o} (e : p.μ = q.μ) : p = q := by
  cases p
  cases q
  cases e
  rfl

lemma ext_test {p q : LogLaw o}
    (e : ∀ f : (Θ → ℝ) → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂p.μ) = ∫⁻ x, f x ∂q.μ) : p = q := by
  apply ext_measure
  refine Measure.ext fun s hs => ?_
  simpa [lintegral_indicator hs] using
    e (s.indicator fun _ => 1) (measurable_const.indicator hs)

def point (o : Θ) (x : Θ → ℝ) : LogLaw o where
  μ := Measure.dirac x
  fin i k := by
    rw [moment, lintegral_dirac]
    exact weight_finite o i k x

instance : Zero (LogLaw o) := ⟨⟨0, by intro i k; simp [moment]⟩⟩
instance : One (LogLaw o) := ⟨point o 0⟩

instance : Add (LogLaw o) := ⟨fun p q =>
  ⟨p.μ + q.μ, by
    intro i k
    rw [moment, lintegral_add_measure]
    exact ENNReal.add_ne_top.mpr ⟨p.fin i k, q.fin i k⟩⟩⟩

instance : Mul (LogLaw o) := ⟨fun p q =>
  ⟨lawConv p.μ q.μ, by
    intro i k
    apply ne_of_lt
    refine lt_of_le_of_lt (moment_lawConv_le o i k p.μ q.μ) (lt_top_iff_ne_top.mpr ?_)
    apply ENNReal.sum_ne_top.mpr
    intro j _
    exact ENNReal.mul_ne_top (p.fin i j)
      (ENNReal.mul_ne_top (q.fin i (k - j)) (ENNReal.natCast_ne_top _))⟩⟩

@[simp] lemma measure_zero : (0 : LogLaw o).μ = 0 := rfl
@[simp] lemma measure_one : (1 : LogLaw o).μ = Measure.dirac 0 := rfl
@[simp] lemma measure_point (o : Θ) (x : Θ → ℝ) : (point o x).μ = Measure.dirac x := rfl
@[simp] lemma measure_add (p q : LogLaw o) : (p + q).μ = p.μ + q.μ := rfl
lemma measure_mul (p q : LogLaw o) : (p * q).μ = lawConv p.μ q.μ := rfl

lemma test_add (p q : LogLaw o) (f : (Θ → ℝ) → ℝ≥0∞) :
    (∫⁻ x, f x ∂(p + q).μ) = (∫⁻ x, f x ∂p.μ) + ∫⁻ x, f x ∂q.μ := by
  rw [measure_add, lintegral_add_measure]

lemma test_mul (p q : LogLaw o) {f : (Θ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(p * q).μ) = ∫⁻ x, ∫⁻ y, f (x + y) ∂q.μ ∂p.μ :=
  test_lawConv p.μ q.μ hf

lemma conv_comm (p q : LogLaw o) : p * q = q * p := by
  apply ext_test
  intro f hf
  rw [test_mul p q hf, test_mul q p hf]
  have hm : Measurable (Function.uncurry (fun (x y : Θ → ℝ) => f (x + y))) :=
    hf.comp measurable_add
  have e : (∫⁻ x, ∫⁻ y, f (x + y) ∂q.μ ∂p.μ) =
      ∫⁻ y, ∫⁻ x, f (x + y) ∂p.μ ∂q.μ :=
    lintegral_lintegral_swap hm.aemeasurable
  rw [e]
  simp only [add_comm]

lemma conv_assoc (p q r : LogLaw o) : p * q * r = p * (q * r) := by
  apply ext_test
  intro f hf
  have hpair : Measurable (Function.uncurry (fun (x y : Θ → ℝ) => f (x + y))) :=
    hf.comp measurable_add
  have hm : Measurable (fun x => ∫⁻ y, f (x + y) ∂r.μ) :=
    hpair.lintegral_prod_right
  rw [test_mul (p * q) r hf, test_mul p (q * r) hf, test_mul p q hm]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
  have ht : Measurable (fun y => f (x + y)) := hf.comp (measurable_const.add measurable_id)
  change (∫⁻ y, ∫⁻ z, f (x + y + z) ∂r.μ ∂q.μ) = ∫⁻ y, f (x + y) ∂(q * r).μ
  rw [test_mul q r ht]
  simp only [add_assoc]

lemma one_conv (p : LogLaw o) : 1 * p = p := by
  apply ext_test
  intro f hf
  rw [test_mul 1 p hf, measure_one, lintegral_dirac]
  simp

lemma zero_conv (p : LogLaw o) : 0 * p = 0 := by
  apply ext_test
  intro f hf
  rw [test_mul 0 p hf]
  simp

lemma add_conv (p q r : LogLaw o) : (p + q) * r = p * r + q * r := by
  apply ext_test
  intro f hf
  rw [test_mul (p + q) r hf, test_add, test_add, test_mul p r hf, test_mul q r hf]

instance : CommSemiring (LogLaw o) where
  add_assoc p q r := by apply ext_measure; simp only [measure_add, add_assoc]
  add_comm p q := by apply ext_measure; simp only [measure_add, add_comm]
  zero_add p := by apply ext_measure; simp
  add_zero p := by apply ext_measure; simp
  nsmul := nsmulRec
  mul_assoc := conv_assoc
  mul_comm := conv_comm
  one_mul := one_conv
  mul_one p := by rw [conv_comm, one_conv]
  zero_mul := zero_conv
  mul_zero p := by rw [conv_comm, zero_conv]
  right_distrib := add_conv
  left_distrib p q r := by rw [conv_comm, add_conv, conv_comm q p, conv_comm r p]

lemma cancel (p q r : LogLaw o) (e : p + r = q + r) : p = q := by
  apply ext_measure
  refine Measure.ext fun s _ => ?_
  have es : p.μ s + r.μ s = q.μ s + r.μ s := by
    simpa only [measure_add, add_apply] using
      congrArg (fun z : LogLaw o => z.μ s) e
  have er := congrArg ENNReal.toReal es
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at er
  rw [← ENNReal.ofReal_toReal (measure_ne_top p.μ s),
    ← ENNReal.ofReal_toReal (measure_ne_top q.μ s), add_right_cancel er]

lemma point_mul (o : Θ) (x y : Θ → ℝ) : point o x * point o y = point o (x + y) := by
  apply ext_test
  intro f hf
  rw [test_mul _ _ hf]
  simp

def scale (a : ℝ≥0) (p : LogLaw o) : LogLaw o where
  μ := (a : ℝ≥0∞) • p.μ
  fin i k := by
    rw [moment, lintegral_smul_measure]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (p.fin i k)

@[simp] lemma measure_scale (a : ℝ≥0) (p : LogLaw o) :
    (scale a p).μ = (a : ℝ≥0∞) • p.μ := rfl

lemma test_scale (a : ℝ≥0) (p : LogLaw o) (f : (Θ → ℝ) → ℝ≥0∞) :
    (∫⁻ x, f x ∂(scale a p).μ) = (a : ℝ≥0∞) * ∫⁻ x, f x ∂p.μ := by
  rw [measure_scale, lintegral_smul_measure]
  rfl

lemma scale_mul (a : ℝ≥0) (p q : LogLaw o) : scale a p * q = scale a (p * q) := by
  apply ext_test
  intro f hf
  rw [test_mul _ _ hf, test_scale, test_scale, test_mul _ _ hf]

lemma scale_scale (a b : ℝ≥0) (p : LogLaw o) :
    scale a (scale b p) = scale (a * b) p := by
  apply ext_measure
  rw [measure_scale, measure_scale, measure_scale, smul_smul, ENNReal.coe_mul]

def scalar (o : Θ) : ℝ≥0 →+* LogLaw o where
  toFun a := scale a 1
  map_zero' := by apply ext_measure; simp
  map_one' := by apply ext_measure; simp
  map_add' a b := by
    apply ext_measure
    simp only [measure_scale, measure_add, ENNReal.coe_add, add_smul]
  map_mul' a b := by
    change scale (a * b) (1 : LogLaw o) = scale a 1 * scale b 1
    rw [scale_mul, one_mul, scale_scale]

lemma scalar_mul (a : ℝ≥0) (p : LogLaw o) : scalar o a * p = scale a p := by
  change scale a 1 * p = scale a p
  rw [scale_mul, one_mul]

def hVal (i : Θ) (p : LogLaw o) : ℝ≥0 := (moment o i 0 p.μ).toNNReal

lemma coe_hVal (i : Θ) (p : LogLaw o) :
    (hVal i p : ℝ≥0∞) = ∫⁻ x, tilt o i x ∂p.μ := by
  rw [hVal, ENNReal.coe_toNNReal (p.fin i 0), moment_zero]

/-- Total mass in each state is a character of the convolution semiring. -/
def mass (o i : Θ) : LogLaw o →+* ℝ≥0 where
  toFun := hVal i
  map_zero' := by
    apply ENNReal.coe_injective
    rw [coe_hVal, measure_zero, lintegral_zero_measure, ENNReal.coe_zero]
  map_one' := by
    apply ENNReal.coe_injective
    rw [coe_hVal, measure_one, lintegral_dirac, tilt_zero, ENNReal.coe_one]
  map_add' p q := by
    apply ENNReal.coe_injective
    rw [coe_hVal, ENNReal.coe_add, coe_hVal, coe_hVal, test_add]
  map_mul' p q := by
    apply ENNReal.coe_injective
    rw [coe_hVal, ENNReal.coe_mul, coe_hVal, coe_hVal, test_mul p q (tilt_measurable o i)]
    simp_rw [tilt_add, lintegral_const_mul _ (tilt_measurable o i)]
    exact lintegral_mul_const _ (tilt_measurable o i)

lemma coe_mass (i : Θ) (p : LogLaw o) :
    (mass o i p : ℝ≥0∞) = ∫⁻ x, tilt o i x ∂p.μ := coe_hVal i p

lemma mass_scalar (o i : Θ) (a : ℝ≥0) : mass o i (scalar o a) = a := by
  apply ENNReal.coe_injective
  rw [coe_mass]
  change (∫⁻ x, tilt o i x ∂(scale a (1 : LogLaw o)).μ) = _
  rw [test_scale, measure_one, lintegral_dirac, tilt_zero, mul_one]

lemma mass_base (p : LogLaw o) : (mass o o p : ℝ≥0∞) = p.μ Set.univ := by
  rw [coe_mass]
  simp

lemma mass_base_zero (p : LogLaw o) (e : mass o o p = 0) : p = 0 := by
  have he : p.μ Set.univ = 0 := by rw [← mass_base p, e, ENNReal.coe_zero]
  apply ext_measure
  refine Measure.ext fun s _ => ?_
  have hs : p.μ s = 0 := le_antisymm ((measure_mono (Set.subset_univ s)).trans he.le) bot_le
  simp [hs]

/-- A single point, with the appropriate reference mass, realizes any
strictly positive vector of state masses. -/
def atom (o : Θ) (v : Θ → ℝ≥0) : LogLaw o :=
  scalar o (v o) * point o (fun j => Real.log (v j : ℝ))

lemma mass_atom (o i : Θ) (v : Θ → ℝ≥0) (hv : ∀ j, 0 < v j) :
    mass o i (atom o v) = v i := by
  have hpos (j : Θ) : 0 < (v j : ℝ) := by exact_mod_cast hv j
  have hpt : mass o i (point o (fun j => Real.log (v j : ℝ))) = v i / v o := by
    apply ENNReal.coe_injective
    rw [coe_mass, measure_point, lintegral_dirac]
    unfold tilt
    rw [Real.exp_sub, Real.exp_log (hpos i), Real.exp_log (hpos o)]
    change ENNReal.ofReal ((v i / v o : ℝ≥0) : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  rw [atom, map_mul, mass_scalar, hpt, mul_comm, div_mul_cancel₀ _ (hv o).ne']

variable [DecidableEq Θ]

def marker (o j : Θ) : LogLaw o := atom o (fun i => if i = j then 2 else 1)

def correction (o j : Θ) : LogLaw o := atom o (fun i => if i = j then 1 else 2)

lemma mass_marker (o i j : Θ) : mass o i (marker o j) = if i = j then 2 else 1 := by
  unfold marker
  apply mass_atom
  intro k
  split <;> norm_num

lemma mass_correction (o i j : Θ) : mass o i (correction o j) = if i = j then 1 else 2 := by
  unfold correction
  apply mass_atom
  intro k
  split <;> norm_num

end LogLaw

end

end FE232



namespace FE232.LogLaw

noncomputable section

variable {Θ : Type*} [Fintype Θ] {o : Θ}

/-! Geometric repetition on the full moment domain. We bound the partial
sums of the measures, one moment at a time. In the binomial estimate the
coefficient of the highest moment is exactly the continuation probability. -/

lemma test_finset {ι : Type*} (z : ι → LogLaw o) (s : Finset ι)
    (f : (Θ → ℝ) → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ j ∈ s, z j).μ) = ∑ j ∈ s, ∫⁻ x, f x ∂(z j).μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha, test_add, ih]

def geomPartial (a b : LogLaw o) (n : ℕ) : LogLaw o :=
  ∑ j ∈ Finset.range n, a ^ j * b

lemma geomPartial_succ (a b : LogLaw o) (n : ℕ) :
    geomPartial a b (n + 1) = b + geomPartial a b n * a := by
  have step (j : ℕ) : a ^ (j + 1) * b = a ^ j * b * a := by
    rw [pow_succ, mul_right_comm]
  unfold geomPartial
  rw [Finset.sum_range_succ', Finset.sum_mul]
  simp only [step, pow_zero, one_mul] <;> exact add_comm _ _

set_option maxHeartbeats 600000 in
lemma geomPartial_bounded (a b : LogLaw o) (t u : ℝ≥0)
    (htu : t + u = 1) (hu : 0 < u) (i : Θ) (ha : mass o i a = t) (k : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n, moment o i k (geomPartial a b n).μ ≤ B := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have ex (j : ℕ) : ∃ B : ℝ≥0∞, B ≠ ∞ ∧
        (j < k → ∀ n, moment o i j (geomPartial a b n).μ ≤ B) := by
      by_cases hj : j < k
      · obtain ⟨B, hB, hbound⟩ := ih j hj
        exact ⟨B, hB, fun _ => hbound⟩
      · exact ⟨0, ENNReal.zero_ne_top, fun h => (hj h).elim⟩
    let B : ℕ → ℝ≥0∞ := fun j => (ex j).choose
    have hB (j : ℕ) : B j ≠ ∞ := (ex j).choose_spec.1
    have hbound (j : ℕ) (hj : j < k) (n : ℕ) :
        moment o i j (geomPartial a b n).μ ≤ B j := (ex j).choose_spec.2 hj n
    let A : ℝ≥0∞ := moment o i k b.μ + ∑ j ∈ Finset.range k,
      B j * (moment o i (k - j) a.μ * (k.choose j : ℝ≥0∞))
    have hA : A ≠ ∞ := by
      refine ENNReal.add_ne_top.mpr ⟨b.fin i k, ENNReal.sum_ne_top.mpr ?_⟩
      intro j _
      exact ENNReal.mul_ne_top (hB j)
        (ENNReal.mul_ne_top (a.fin i (k - j)) (ENNReal.natCast_ne_top _))
    let D : ℝ≥0∞ := A * ((u⁻¹ : ℝ≥0) : ℝ≥0∞)
    have hD : D * (u : ℝ≥0∞) = A := by
      dsimp only [D]
      rw [mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hu.ne', ENNReal.coe_one, mul_one]
    have hstep : A + D * (t : ℝ≥0∞) = D := by
      calc
        A + D * (t : ℝ≥0∞) = D * (u : ℝ≥0∞) + D * (t : ℝ≥0∞) := by rw [hD]
        _ = D := by rw [← mul_add, ← ENNReal.coe_add, add_comm u t, htu,
          ENNReal.coe_one, mul_one]
    have ma : moment o i 0 a.μ = (t : ℝ≥0∞) := by
      rw [moment_zero, ← coe_mass, ha]
    refine ⟨D, ENNReal.mul_ne_top hA ENNReal.coe_ne_top, ?_⟩
    intro n
    induction n with
    | zero => simp [geomPartial, moment]
    | succ n hn =>
      calc
        moment o i k (geomPartial a b (n + 1)).μ =
            moment o i k b.μ + moment o i k (lawConv (geomPartial a b n).μ a.μ) := by
          rw [geomPartial_succ, measure_add, measure_mul]
          simp only [moment, lintegral_add_measure]
        _ ≤ moment o i k b.μ + ∑ j ∈ Finset.range (k + 1),
            moment o i j (geomPartial a b n).μ *
              (moment o i (k - j) a.μ * (k.choose j : ℝ≥0∞)) :=
          add_le_add le_rfl (moment_lawConv_le o i k (geomPartial a b n).μ a.μ)
        _ ≤ A + D * (t : ℝ≥0∞) := by
          dsimp only [A]
          rw [Finset.sum_range_succ, Nat.sub_self, ma, Nat.choose_self,
            Nat.cast_one, mul_one, ← add_assoc]
          refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum ?_)) ?_
          · intro j hj
            exact mul_le_mul (hbound j (Finset.mem_range.mp hj) n) le_rfl bot_le bot_le
          · exact mul_le_mul hn le_rfl bot_le bot_le
        _ = D := hstep

/-- Countably many convolution powers have finite moments when their
state masses contract by the same factor strictly below one. -/
lemma geom_sum_finite (a b : LogLaw o) (t u : ℝ≥0)
    (htu : t + u = 1) (hu : 0 < u) (ha : ∀ i, mass o i a = t) (i : Θ) (k : ℕ) :
    moment o i k (Measure.sum (fun n : ℕ => (a ^ n * b).μ)) ≠ ∞ := by
  obtain ⟨B, hB, hbound⟩ := geomPartial_bounded a b t u htu hu i (ha i) k
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hB)
  rw [moment, lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  have hn := hbound n
  rw [moment, geomPartial, test_finset] at hn
  exact hn

set_option maxHeartbeats 1000000 in
lemma ennSeries_head (z : ℕ → ℝ≥0∞) :
    (∑' n, z n) = z 0 + ∑' n, z (n + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · apply iSup_le
    intro n
    cases n with
    | zero => simp
    | succ n =>
      refine le_iSup_of_le n ?_
      apply le_of_eq
      rw [Finset.sum_range_succ', add_comm]
  · apply iSup_le
    intro n
    refine le_iSup_of_le (n + 1) ?_
    apply le_of_eq
    rw [Finset.sum_range_succ', add_comm]

set_option maxHeartbeats 1000000 in
lemma measureSeries_head {X : Type*} [MeasurableSpace X] (z : ℕ → Measure X) :
    Measure.sum z = z 0 + Measure.sum (fun n => z (n + 1)) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.sum_apply _ hs, add_apply, Measure.sum_apply _ hs]
  exact ennSeries_head (fun n => z n s)

lemma measureSeries_term {X : Type*} [MeasurableSpace X] (z : ℕ → Measure X) (n : ℕ) :
    ∃ ν : Measure X, Measure.sum z = z n + ν := by
  induction n generalizing z with
  | zero => exact ⟨_, measureSeries_head z⟩
  | succ n ih =>
    obtain ⟨ν, hν⟩ := ih (fun j => z (j + 1))
    refine ⟨z 0 + ν, ?_⟩
    rw [measureSeries_head z, hν, add_left_comm]

set_option maxHeartbeats 1000000 in
lemma geom_sum_eq (a b G : LogLaw o)
    (he : G.μ = Measure.sum (fun n : ℕ => (a ^ n * b).μ)) :
    G = b + G * a := by
  have hz := measureSeries_head (fun n : ℕ => (a ^ n * b).μ)
  simp only [pow_zero, one_mul] at hz
  apply ext_test
  intro f hf
  have step (n : ℕ) :
      (∫⁻ x, f x ∂(a ^ (n + 1) * b).μ) =
        ∫⁻ x, ∫⁻ y, f (x + y) ∂a.μ ∂(a ^ n * b).μ := by
    rw [pow_succ, mul_right_comm (a ^ n) a b, test_mul _ _ hf]
  have tail :
      (∫⁻ x, f x ∂Measure.sum (fun n : ℕ => (a ^ (n + 1) * b).μ)) =
        ∫⁻ x, ∫⁻ y, f (x + y) ∂a.μ ∂G.μ := by
    rw [he, lintegral_sum_measure, lintegral_sum_measure]
    exact tsum_congr step
  rw [test_add, test_mul G a hf, ← tail, he, hz, lintegral_add_measure]

/-- The geometric law exists for every normalized log-coordinate law,
including laws of unbounded support. Its normalization follows from the
same fixed-point equation used to price it. -/
theorem geometric (p : LogLaw o) (t u : ℝ≥0) (hp : UnitMass (mass o) p)
    (htu : t + u = 1) (hu : 0 < u) :
    ∃ G, UnitMass (mass o) G ∧ G = scalar o u + scalar o t * (p * G) := by
  let a := scalar o t * p
  let b := scalar o u
  have ha (i : Θ) : mass o i a = t := by
    dsimp only [a]
    rw [map_mul, mass_scalar, hp i, mul_one]
  have hb (i : Θ) : mass o i b = u := mass_scalar o i u
  let G : LogLaw o := ⟨Measure.sum (fun n : ℕ => (a ^ n * b).μ),
    geom_sum_finite a b t u htu hu ha⟩
  have he : G = b + G * a := geom_sum_eq a b G rfl
  refine ⟨G, ?_, ?_⟩
  · intro i
    have em := congrArg (mass o i) he
    rw [map_add, map_mul, ha i, hb i] at em
    have ec : mass o i G * u + mass o i G * t = u + mass o i G * t := by
      calc
        _ = mass o i G := by rw [← mul_add, add_comm u t, htu, mul_one]
        _ = _ := em
    exact mul_right_cancel₀ hu.ne' ((add_right_cancel ec).trans (one_mul u).symm)
  · refine he.trans ?_
    dsimp only [a, b]
    ring

/-- A price on the entire concrete domain is affine for revealed mixtures. -/
theorem concrete_affine {C : LogLaw o → ℝ} (rules : PriceRules (scalar o) (mass o) C) :
    AffinePrice (scalar o) (mass o) C := by
  intro p q a b hp hq hab
  exact mixture_price_of_geometric (mass_scalar o) cancel geometric rules hp hq hab

/-- The extension and its cross identity now require no closure hypotheses
beyond the defining moment condition on log-coordinate laws. -/
theorem concrete_extension [DecidableEq Θ] {C : LogLaw o → ℝ}
    (rules : PriceRules (scalar o) (mass o) C) :
    ∃ L : LogLaw o →+ ℝ, PositiveExtension (scalar o) (mass o) C L :=
  positive_extension_of_geometric (mass_scalar o) mass_base_zero
    (correction o) (mass_correction o) cancel geometric rules

end

end FE232.LogLaw



namespace FE232.LogLaw

noncomputable section

variable {Θ : Type*} [Fintype Θ] {o : Θ}

/-! A local bound from positivity. Countable sums are used to construct
one law dominating all the individual terms. No infinite sum of prices
is evaluated. -/

lemma geometric_domination (t : ℝ≥0∞) (htt : t + t = 1)
    (z : ℕ → LogLaw o)
    (hz : ∀ n i k, moment o i k (z n).μ ≤ t ^ (n + 1)) :
    ∃ p : LogLaw o, ∀ n, ∃ q : LogLaw o, p = z n + q := by
  have partialTotal (n : ℕ) : (∑ j ∈ Finset.range n, t ^ (j + 1)) + t ^ n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, pow_succ t n, ← mul_add, htt, mul_one, ih]
  have hf (i : Θ) (k : ℕ) :
      moment o i k (Measure.sum (fun n => (z n).μ)) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
    rw [moment, lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro n
    have hsum : (∑ j ∈ Finset.range n, moment o i k (z j).μ) ≤
        ∑ j ∈ Finset.range n, t ^ (j + 1) :=
      Finset.sum_le_sum (fun j _ => hz j i k)
    exact hsum.trans ((le_add_of_nonneg_right bot_le).trans (partialTotal n).le)
  let p : LogLaw o := ⟨Measure.sum (fun n => (z n).μ), hf⟩
  refine ⟨p, ?_⟩
  intro n
  obtain ⟨ν, hν⟩ := measureSeries_term (fun j => (z j).μ) n
  have hfin (i : Θ) (k : ℕ) : moment o i k ν ≠ ∞ := by
    have h := hf i k
    rw [hν, moment, lintegral_add_measure] at h
    exact (ENNReal.add_ne_top.mp h).2
  refine ⟨⟨ν, hfin⟩, ?_⟩
  apply ext_measure
  exact hν

/-- A finite positive homogeneous additive functional is uniformly bounded
on the set where every tilted moment is at most one. -/
lemma bounded_unit_moments (F : LogLaw o →+ ℝ) (hpos : ∀ p, 0 ≤ F p)
    (hscale : ∀ (a : ℝ≥0) p, F (scale a p) = (a : ℝ) * F p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : LogLaw o,
      (∀ i k, moment o i k p.μ ≤ 1) → F p ≤ B := by
  by_contra h
  let t : ℝ≥0 := 1 / 2
  have ht : 0 < t := by norm_num [t]
  have htt : t + t = 1 := by norm_num [t]
  have ex (n : ℕ) : ∃ p : LogLaw o,
      (∀ i k, moment o i k p.μ ≤ (t : ℝ≥0∞) ^ (n + 1)) ∧ (n : ℝ) < F p := by
    let a := t ^ (n + 1)
    have ha0 : 0 < a := pow_pos ht _
    have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
    by_contra he
    apply h
    refine ⟨(n : ℝ) / (a : ℝ), div_nonneg (Nat.cast_nonneg _) ha.le, ?_⟩
    intro p hp
    rw [le_div_iff₀ ha, mul_comm, ← hscale]
    apply le_of_not_gt
    intro hg
    apply he
    refine ⟨scale a p, ?_, hg⟩
    intro i k
    rw [moment, test_scale, ← ENNReal.coe_pow]
    change (a : ℝ≥0∞) * moment o i k p.μ ≤ (a : ℝ≥0∞)
    exact (mul_le_mul le_rfl (hp i k) bot_le bot_le).trans (mul_one _).le
  let z : ℕ → LogLaw o := fun n => (ex n).choose
  have hz (n : ℕ) (i : Θ) (k : ℕ) : moment o i k (z n).μ ≤
      (t : ℝ≥0∞) ^ (n + 1) := (ex n).choose_spec.1 i k
  have ht' : (t : ℝ≥0∞) + (t : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, htt, ENNReal.coe_one]
  obtain ⟨p, hp⟩ := geometric_domination (t : ℝ≥0∞) ht' z hz
  obtain ⟨n, hn⟩ := exists_nat_gt (F p)
  obtain ⟨q, hq⟩ := hp n
  have hn' : (n : ℝ) < F (z n) := (ex n).choose_spec.2
  have hf : F (z n) ≤ F p := by
    rw [hq, map_add]
    exact le_add_of_nonneg_right (hpos q)
  exact (lt_irrefl (F p)) (lt_trans hn (lt_of_lt_of_le hn' hf))

lemma bounded_moments (F : LogLaw o →+ ℝ) (hpos : ∀ p, 0 ≤ F p)
    (hscale : ∀ (a : ℝ≥0) p, F (scale a p) = (a : ℝ) * F p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : LogLaw o) (a : ℝ≥0),
      (∀ i k, moment o i k p.μ ≤ (a : ℝ≥0∞)) → F p ≤ B * (a : ℝ) := by
  obtain ⟨B, hB, hb⟩ := bounded_unit_moments F hpos hscale
  refine ⟨B, hB, ?_⟩
  intro p a hp
  by_cases ha : a = 0
  · have h0 : mass o o p = 0 := by
      apply ENNReal.coe_injective
      rw [mass_base, ENNReal.coe_zero]
      have hh := hp o 0
      rw [moment_base, ha, ENNReal.coe_zero] at hh
      exact le_antisymm hh bot_le
    simp [mass_base_zero p h0, ha]
  have ha0 : 0 < a := pos_iff_ne_zero.mpr ha
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
  have hm (i : Θ) (k : ℕ) : moment o i k (scale a⁻¹ p).μ ≤ 1 := by
    rw [moment, test_scale]
    calc
      _ ≤ ((a⁻¹ : ℝ≥0) : ℝ≥0∞) * (a : ℝ≥0∞) :=
        mul_le_mul le_rfl (hp i k) bot_le bot_le
      _ = 1 := by rw [← ENNReal.coe_mul, inv_mul_cancel₀ ha, ENNReal.coe_one]
  have h1 := hb _ hm
  rw [hscale, NNReal.coe_inv, ← div_eq_inv_mul] at h1
  exact (div_le_iff₀ ha').mp h1

/-! A small-support estimate using convolution powers. This route to
regularity avoids a weighted total-variation approximation by smoothing. -/

def Inside (p : LogLaw o) (r : ℝ) : Prop := ∀ᵐ x ∂p.μ, ‖x‖ ≤ r

lemma inside_mono {p : LogLaw o} {r t : ℝ} (hp : Inside p r) (hrt : r ≤ t) :
    Inside p t := by
  unfold Inside at hp ⊢
  filter_upwards [hp] with x hx
  exact hx.trans hrt

lemma inside_mul {p q : LogLaw o} {r t : ℝ} (hp : Inside p r) (hq : Inside q t) :
    Inside (p * q) (r + t) := by
  let s : Set (Θ → ℝ) := {x | ¬ ‖x‖ ≤ r + t}
  have hs : MeasurableSet s := by
    have h : MeasurableSet {x : Θ → ℝ | ‖x‖ ≤ r + t} :=
      measurableSet_le continuous_norm.measurable measurable_const
    exact h.compl
  let f : ((Θ → ℝ) × (Θ → ℝ)) → (Θ → ℝ) := fun z => z.1 + z.2
  have hf : Measurable f := measurable_add
  rw [Inside, ae_iff]
  change ((p.μ.prod q.μ).map f) s = 0
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  have h0 : ∀ᵐ x ∂p.μ, q.μ (Prod.mk x ⁻¹' (f ⁻¹' s)) = 0 := by
    unfold Inside at hp hq
    filter_upwards [hp] with x hx
    change q.μ {y | ¬ ‖x + y‖ ≤ r + t} = 0
    rw [← ae_iff]
    filter_upwards [hq] with y hy
    exact (norm_add_le x y).trans (add_le_add hx hy)
  exact (lintegral_congr_ae h0).trans (by simp)

lemma inside_pow {p : LogLaw o} {r : ℝ} (hp : Inside p r) (n : ℕ) :
    Inside (p ^ n) ((n : ℝ) * r) := by
  induction n with
  | zero => simp [Inside]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact inside_mul ih hp

lemma moment_unit_ball (p : LogLaw o) (i : Θ) (hp : Inside p 1) (j : Θ) (k : ℕ) :
    moment o j k p.μ ≤ ENNReal.ofReal (Real.exp 2) * (mass o i p : ℝ≥0∞) := by
  rw [moment, coe_mass, ← lintegral_const_mul _ (tilt_measurable o i)]
  apply lintegral_mono_ae
  unfold Inside at hp
  filter_upwards [hp] with x hx
  have hcoord (l : Θ) : |x l| ≤ (1 : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x l).trans hx
  have est : x j - x o ≤ 2 + (x i - x o) := by
    linarith only [(abs_le.mp (hcoord j)).2, (abs_le.mp (hcoord i)).1]
  have et : tilt o j x ≤ ENNReal.ofReal (Real.exp 2) * tilt o i x := by
    unfold tilt
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr est)
  have hr : radius x ≤ 1 := by
    unfold radius
    exact (ENNReal.ofReal_le_ofReal hx).trans (by simp)
  have hrk : radius x ^ k ≤ 1 := by
    calc
      _ ≤ (1 : ℝ≥0∞) ^ k := by gcongr
      _ = 1 := one_pow _
  calc
    weight o j k x ≤ tilt o j x * 1 := mul_le_mul le_rfl hrk bot_le bot_le
    _ ≤ _ := by rw [mul_one]; exact et

variable {C : LogLaw o → ℝ} {L : LogLaw o →+ ℝ}

lemma translated_unit_bound (E : PositiveExtension (scalar o) (mass o) C L)
    (v : LogLaw o) (i : Θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : LogLaw o, Inside p 1 →
      L (v * p) ≤ B * (mass o i p : ℝ) := by
  let F : LogLaw o →+ ℝ :=
    { toFun := fun p => L (v * p)
      map_zero' := by simp
      map_add' := by intro p q; rw [mul_add, map_add] }
  have hpos (p : LogLaw o) : 0 ≤ F p := E.nonneg (v * p)
  have hscale (a : ℝ≥0) (p : LogLaw o) : F (scale a p) = (a : ℝ) * F p := by
    change L (v * scale a p) = (a : ℝ) * L (v * p)
    rw [← scalar_mul, mul_left_comm v (scalar o a) p, E.scale]
  obtain ⟨B, hB, hb⟩ := bounded_moments F hpos hscale
  let c : ℝ≥0 := ⟨Real.exp 2, (Real.exp_pos _).le⟩
  have ec : ENNReal.ofReal (Real.exp 2) = (c : ℝ≥0∞) := by
    change ENNReal.ofReal (c : ℝ) = (c : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  refine ⟨B * (c : ℝ), mul_nonneg hB c.property, ?_⟩
  intro p hp
  change F p ≤ B * (c : ℝ) * (mass o i p : ℝ)
  rw [mul_assoc, ← NNReal.coe_mul]
  apply hb
  intro j k
  rw [ENNReal.coe_mul, ← ec]
  exact moment_unit_ball p i hp j k

lemma statePart_unit_bound (E : PositiveExtension (scalar o) (mass o) C L)
    (d : Θ → LogLaw o) (i : Θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : LogLaw o, Inside p 1 →
      |statePart (mass o) d L i p| ≤ B * (mass o i p : ℝ) := by
  let v := d i
  let f := diffAt L v (v * 1) - diffAt L v 1
  obtain ⟨B, hB, hb⟩ := translated_unit_bound E (v * v + v + v + 1) i
  refine ⟨B + |f|, add_nonneg hB (abs_nonneg _), ?_⟩
  intro p hp
  have hdiff : |diffAt L v (v * p) - diffAt L v p| ≤
      L ((v * v + v + v + 1) * p) := by
    simp only [diffAt, add_mul, one_mul, map_add, mul_assoc]
    rw [abs_le]
    constructor <;> linarith only [E.nonneg (v * (v * p)), E.nonneg (v * p), E.nonneg p]
  have hm : (0 : ℝ) ≤ (mass o i p : ℝ) := (mass o i p).property
  change |diffAt L v (v * p) - diffAt L v p - (mass o i p : ℝ) * f| ≤ _
  calc
    _ ≤ |diffAt L v (v * p) - diffAt L v p| + |(mass o i p : ℝ) * f| := abs_sub _ _
    _ ≤ B * (mass o i p : ℝ) + |(mass o i p : ℝ) * f| :=
      add_le_add (hdiff.trans (hb p hp)) le_rfl
    _ = _ := by rw [abs_mul, abs_of_nonneg hm]; ring

lemma leibniz_pow (i : Θ) (D : LogLaw o → ℝ)
    (hD : ∀ p q, D (p * q) = (mass o i p : ℝ) * D q + (mass o i q : ℝ) * D p)
    (p : LogLaw o) (n : ℕ) :
    D (p ^ (n + 1)) = ((n : ℝ) + 1) * (mass o i p : ℝ) ^ n * D p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p (n + 1), hD, ih, map_pow, NNReal.coe_pow, Nat.cast_succ]
    ring

variable [DecidableEq Θ]

/-- A law supported in radius `1/(n+1)` has its `(n+1)`-fold convolution
supported in the unit ball. The Leibniz rule divides the resulting bound
by the number of draws. This applies to arbitrary diffuse laws as well. -/
theorem statePart_small_bound (E : PositiveExtension (scalar o) (mass o) C L) (i : Θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (p : LogLaw o),
      Inside p (1 / ((n : ℝ) + 1)) →
      ((n : ℝ) + 1) * |statePart (mass o) (marker o) L i p| ≤ B * (mass o i p : ℝ) := by
  obtain ⟨B, hB, hb⟩ := statePart_unit_bound E (marker o) i
  let D := statePart (mass o) (marker o) L i
  have hD : ∀ p q, D (p * q) = (mass o i p : ℝ) * D q + (mass o i q : ℝ) * D p :=
    statePart_mul (mass_scalar o) (mass_marker o) E i
  refine ⟨B, hB, ?_⟩
  intro n p hp
  have hn : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hpow := inside_pow hp (n + 1)
  rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one, div_self hn.ne'] at hpow
  have hm : (0 : ℝ) ≤ (mass o i p : ℝ) := (mass o i p).property
  rcases eq_or_lt_of_le hm with hm0 | hmpos
  · have hu : Inside p 1 := inside_mono hp ((div_le_iff₀ hn).mpr (by
      linarith only [Nat.cast_nonneg (α := ℝ) n]))
    have hsmall := hb p hu
    rw [← hm0, mul_zero] at hsmall ⊢
    exact (mul_le_mul_of_nonneg_left hsmall hn.le).trans (mul_zero _).le
  · change ((n : ℝ) + 1) * |D p| ≤ B * (mass o i p : ℝ)
    by_contra hbad
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hbad) (pow_pos hmpos n)
    apply hlt.not_ge
    calc
      _ = |D (p ^ (n + 1))| := by
        rw [leibniz_pow i D hD p n, abs_mul, abs_mul,
          abs_of_pos hn, abs_of_pos (pow_pos hmpos n)]
        ring
      _ ≤ B * (mass o i (p ^ (n + 1)) : ℝ) := hb _ hpow
      _ = _ := by rw [map_pow, NNReal.coe_pow, pow_succ]; ring

lemma mass_point_real (o i : Θ) (x : Θ → ℝ) :
    (mass o i (point o x) : ℝ) = Real.exp (x i - x o) := by
  have h := coe_mass i (point o x)
  rw [measure_point, lintegral_dirac, tilt] at h
  have e := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at e
  exact e

/-- Each state component on point masses is a continuous additive function
of log coordinates multiplied by that state's likelihood. -/
theorem continuous_point_slope (E : PositiveExtension (scalar o) (mass o) C L) (i : Θ) :
    ∃ a : (Θ → ℝ) →+ ℝ, Continuous a ∧ ∀ x,
      statePart (mass o) (marker o) L i (point o x) =
        (mass o i (point o x) : ℝ) * a x := by
  let D := statePart (mass o) (marker o) L i
  have hD : ∀ p q, D (p * q) = (mass o i p : ℝ) * D q + (mass o i q : ℝ) * D p :=
    statePart_mul (mass_scalar o) (mass_marker o) E i
  have hm (x : Θ → ℝ) : (0 : ℝ) < (mass o i (point o x) : ℝ) := by
    rw [mass_point_real]
    exact Real.exp_pos _
  have hd0 : D 1 = 0 := by
    have e := hD 1 1
    simp only [one_mul, map_one, NNReal.coe_one] at e
    linarith only [e]
  let a : (Θ → ℝ) →+ ℝ :=
    { toFun := fun x => D (point o x) / (mass o i (point o x) : ℝ)
      map_zero' := by
        change D 1 / (mass o i 1 : ℝ) = 0
        rw [hd0, zero_div]
      map_add' := by
        intro x y
        rw [← point_mul, hD, map_mul, NNReal.coe_mul, add_div,
          mul_div_mul_left _ _ (hm x).ne',
          mul_comm (mass o i (point o x) : ℝ) (mass o i (point o y) : ℝ),
          mul_div_mul_left _ _ (hm y).ne', add_comm] }
  refine ⟨a, ?_, ?_⟩
  · obtain ⟨B, _, hb⟩ := statePart_small_bound E i
    apply continuous_iff_continuousAt.mpr
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (B / ε)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    have hlt : B < ((n : ℝ) + 1) * ε :=
      (div_lt_iff₀ hε).mp (by linarith only [hn])
    refine ⟨1 / ((n : ℝ) + 1), one_div_pos.mpr hn1, ?_⟩
    intro y hy
    rw [dist_eq_norm] at hy ⊢
    rw [← map_sub, Real.norm_eq_abs]
    have hxy : Inside (point o (y - x)) (1 / ((n : ℝ) + 1)) := by
      simpa [Inside] using hy.le
    have strict := lt_of_le_of_lt (hb n _ hxy) (mul_lt_mul_of_pos_right hlt (hm (y - x)))
    rw [mul_assoc ((n : ℝ) + 1) ε] at strict
    change |D (point o (y - x)) / (mass o i (point o (y - x)) : ℝ)| < ε
    rw [abs_div, abs_of_pos (hm (y - x)), div_lt_iff₀ (hm (y - x))]
    by_contra hbad
    exact strict.not_ge (mul_le_mul_of_nonneg_left (le_of_not_gt hbad) hn1.le)
  · intro x
    change D (point o x) = (mass o i (point o x) : ℝ) *
      (D (point o x) / (mass o i (point o x) : ℝ))
    rw [mul_comm, div_mul_cancel₀ _ (hm x).ne']

end

end FE232.LogLaw



namespace FE232

noncomputable section

lemma measure_eq_of_tests {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (h : ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂μ) = ∫⁻ x, f x ∂ν) : μ = ν := by
  refine Measure.ext fun s hs => ?_
  simpa [lintegral_indicator hs] using
    h (s.indicator fun _ => 1) (measurable_const.indicator hs)

variable {Θ : Type*} [Fintype Θ]

lemma tilt_chain (o i j : Θ) (x : Θ → ℝ) :
    tilt o i x * tilt i j x = tilt o j x := by
  unfold tilt
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show x i - x o + (x j - x i) = x j - x o by ring]

namespace LogLaw

variable {o : Θ}

/-! The state measures associated with a reference law. The definitions
also apply to unnormalized laws used in the positive extension. -/

def tilted (i : Θ) (p : LogLaw o) : Measure (Θ → ℝ) :=
  p.μ.withDensity (tilt o i)

lemma test_tilted (i : Θ) (p : LogLaw o) {f : (Θ → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x, f x ∂tilted i p) = ∫⁻ x, tilt o i x * f x ∂p.μ := by
  exact lintegral_withDensity_eq_lintegral_mul _ (tilt_measurable o i) hf

lemma tilted_univ (i : Θ) (p : LogLaw o) :
    tilted i p Set.univ = (mass o i p : ℝ≥0∞) := by
  simpa [coe_mass] using test_tilted i p
    (show Measurable (fun _ : Θ → ℝ => (1 : ℝ≥0∞)) from measurable_const)

lemma tilted_real_univ (i : Θ) (p : LogLaw o) :
    (tilted i p).real Set.univ = (mass o i p : ℝ) := by
  have e := congrArg ENNReal.toReal (tilted_univ i p)
  exact e

instance (i : Θ) (p : LogLaw o) : IsFiniteMeasure (tilted i p) where
  measure_univ_lt_top := by
    rw [tilted_univ]
    exact ENNReal.coe_lt_top

lemma tilted_prob (i : Θ) (p : LogLaw o) (hp : UnitMass (mass o) p) :
    IsProbabilityMeasure (tilted i p) := by
  constructor
  rw [tilted_univ, hp i, ENNReal.coe_one]

lemma tilted_base (p : LogLaw o) : tilted o p = p.μ := by
  apply measure_eq_of_tests
  intro f hf
  rw [test_tilted o p hf]
  simp

lemma tilted_ac (i : Θ) (p : LogLaw o) : tilted i p ≪ p.μ :=
  withDensity_absolutelyContinuous _ _

lemma tilted_change (i j : Θ) (p : LogLaw o) :
    (tilted i p).withDensity (tilt i j) = tilted j p := by
  apply measure_eq_of_tests
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (tilt_measurable i j) hf,
    test_tilted i p ((tilt_measurable i j).mul hf), test_tilted j p hf]
  simp only [Pi.mul_apply, ← mul_assoc, tilt_chain]

lemma tilted_mutual (i j : Θ) (p : LogLaw o) : tilted i p ≪ tilted j p := by
  rw [← tilted_change j i p]
  exact withDensity_absolutelyContinuous _ _

lemma tilted_add (i : Θ) (p q : LogLaw o) :
    tilted i (p + q) = tilted i p + tilted i q := by
  apply measure_eq_of_tests
  intro f hf
  rw [test_tilted i (p + q) hf, test_add, lintegral_add_measure,
    test_tilted i p hf, test_tilted i q hf]

lemma tilted_scale (i : Θ) (a : ℝ≥0) (p : LogLaw o) :
    tilted i (scale a p) = (a : ℝ≥0∞) • tilted i p := by
  apply measure_eq_of_tests
  intro f hf
  rw [test_tilted i (scale a p) hf, test_scale, lintegral_smul_measure,
    test_tilted i p hf]
  rfl

lemma tilted_one (o i : Θ) :
    tilted i (1 : LogLaw o) = Measure.dirac 0 := by
  apply measure_eq_of_tests
  intro f hf
  rw [test_tilted _ _ hf, measure_one, lintegral_dirac, lintegral_dirac,
    tilt_zero, one_mul]

lemma tilted_dilute (i : Θ) (p : LogLaw o) (a b : ℝ≥0) :
    tilted i (scalar o b + scalar o a * p) =
      (a : ℝ≥0∞) • tilted i p + (b : ℝ≥0∞) • Measure.dirac 0 := by
  have hb : scalar o b = scale b 1 := rfl
  rw [tilted_add, scalar_mul, hb, tilted_scale, tilted_scale, tilted_one, add_comm]

lemma tilted_mul (i : Θ) (p q : LogLaw o) :
    tilted i (p * q) = lawConv (tilted i p) (tilted i q) := by
  apply measure_eq_of_tests
  intro f hf
  have hpair : Measurable (Function.uncurry (fun (x y : Θ → ℝ) => f (x + y))) :=
    hf.comp measurable_add
  have hg : Measurable (fun x => ∫⁻ y, f (x + y) ∂tilted i q) :=
    hpair.lintegral_prod_right
  have htf : Measurable (fun x => tilt o i x * f x) :=
    (tilt_measurable o i).mul hf
  rw [test_tilted i (p * q) hf, test_mul p q htf,
    test_lawConv _ _ hf, test_tilted i p hg]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
  have hx : Measurable (fun y => f (x + y)) :=
    hf.comp (measurable_const.add measurable_id)
  have htx : Measurable (fun y => tilt o i y * f (x + y)) :=
    (tilt_measurable o i).mul hx
  change (∫⁻ y, tilt o i (x + y) * f (x + y) ∂q.μ) =
    tilt o i x * ∫⁻ y, f (x + y) ∂tilted i q
  rw [test_tilted i q hx, ← lintegral_const_mul _ htx]
  simp only [tilt_add, mul_assoc]

lemma tilted_moment (i : Θ) (p : LogLaw o) (k : ℕ) :
    (∫⁻ x, radius x ^ k ∂tilted i p) = moment o i k p.μ := by
  rw [test_tilted i p (radius_measurable.pow_const k)]
  rfl

lemma integrable_norm_pow (i : Θ) (p : LogLaw o) (k : ℕ) :
    Integrable (fun x => ‖x‖ ^ k) (tilted i p) := by
  have hc : Continuous (fun x : Θ → ℝ => ‖x‖ ^ k) := by fun_prop
  refine ⟨hc.measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he : (fun x : Θ → ℝ => ENNReal.ofReal ‖‖x‖ ^ k‖) =
      fun x => radius x ^ k := by
    funext x
    unfold radius
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg x) _),
      ENNReal.ofReal_pow (norm_nonneg x)]
  rw [he, tilted_moment]
  exact lt_top_iff_ne_top.mpr (p.fin i k)

lemma integrable_slope (i : Θ) (p : LogLaw o) (a : (Θ → ℝ) →L[ℝ] ℝ) :
    Integrable (fun x => a x) (tilted i p) := by
  have hn : Integrable (fun x => ‖x‖) (tilted i p) := by
    simpa only [pow_one] using integrable_norm_pow i p 1
  refine (hn.const_mul ‖a‖).mono' a.continuous.measurable.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => a.le_opNorm x

set_option maxHeartbeats 600000 in
lemma integrable_coordinate_products (i : Θ) (p : LogLaw o)
    (s : Finset Θ) (a : Θ → ℕ) :
    Integrable (fun x => ∏ j ∈ s, |x i - x j| ^ a j) (tilted i p) := by
  let k := ∑ j ∈ s, a j
  have hc : Continuous (fun x : Θ → ℝ => ∏ j ∈ s, |x i - x j| ^ a j) := by
    fun_prop
  refine ((integrable_norm_pow i p k).const_mul ((2 : ℝ) ^ k)).mono'
    hc.measurable.aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have hj (j : Θ) : |x j| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x j
  have hb (j : Θ) : |x i - x j| ≤ 2 * ‖x‖ := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hj i) (hj j))
  have hp : 0 ≤ ∏ j ∈ s, |x i - x j| ^ a j :=
    Finset.prod_nonneg fun j _ => pow_nonneg (abs_nonneg _) _
  rw [Real.norm_eq_abs, abs_of_nonneg hp]
  calc
    _ ≤ ∏ j ∈ s, (2 * ‖x‖) ^ a j := by
      have aux (t : Finset Θ) :
          (∏ j ∈ t, |x i - x j| ^ a j) ≤ ∏ j ∈ t, (2 * ‖x‖) ^ a j := by
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | @insert j t hj ih =>
          rw [Finset.prod_insert hj, Finset.prod_insert hj]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hb j) _) ih
            (Finset.prod_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _))
            (pow_nonneg ((abs_nonneg _).trans (hb j)) _)
      exact aux s
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, mul_pow]

/-! A local-to-global argument for additive functionals. The radial law
has one extra norm factor in its density. All its moments are finite, and
it contains arbitrarily many copies of each sufficiently distant tail. -/

def restrictLaw (p : LogLaw o) (s : Set (Θ → ℝ)) : LogLaw o where
  μ := p.μ.restrict s
  fin i k := by
    apply ne_of_lt
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr (p.fin i k))
    exact lintegral_mono' Measure.restrict_le_self le_rfl

lemma restrictLaw_split (p : LogLaw o) {s : Set (Θ → ℝ)} (hs : MeasurableSet s) :
    restrictLaw p s + restrictLaw p sᶜ = p := by
  apply ext_measure
  exact Measure.restrict_add_restrict_compl hs

def radialLaw (p : LogLaw o) : LogLaw o where
  μ := p.μ.withDensity radius
  fin i k := by
    rw [moment, lintegral_withDensity_eq_lintegral_mul _ radius_measurable
      (weight_measurable o i k)]
    have e : radius * weight o i k = weight o i (k + 1) := by
      funext x
      simp only [Pi.mul_apply, weight, pow_succ]
      ring
    rw [e]
    exact p.fin i (k + 1)

lemma test_radialLaw (p : LogLaw o) {f : (Θ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂(radialLaw p).μ) = ∫⁻ x, radius x * f x ∂p.μ := by
  exact lintegral_withDensity_eq_lintegral_mul _ radius_measurable hf

lemma radialLaw_add (p q : LogLaw o) :
    radialLaw (p + q) = radialLaw p + radialLaw q := by
  apply ext_test
  intro f hf
  rw [test_radialLaw _ hf, test_add, test_add, test_radialLaw _ hf, test_radialLaw _ hf]

lemma radialLaw_contains (p : LogLaw o) (a : ℝ≥0)
    (hp : ∀ᵐ x ∂p.μ, (a : ℝ) ≤ ‖x‖) :
    ∃ w : LogLaw o, radialLaw p = scale a p + w := by
  let g : (Θ → ℝ) → ℝ≥0∞ := fun x => radius x - (a : ℝ≥0∞)
  have hg : Measurable g := radius_measurable.sub measurable_const
  let ν := p.μ.withDensity g
  have he : (radialLaw p).μ = (scale a p).μ + ν := by
    apply measure_eq_of_tests
    intro f hf
    have hcf : Measurable (fun x => (a : ℝ≥0∞) * f x) := measurable_const.mul hf
    dsimp only [ν]
    rw [test_radialLaw p hf, lintegral_add_measure, test_scale,
      ← lintegral_const_mul _ hf, lintegral_withDensity_eq_lintegral_mul _ hg hf,
      ← lintegral_add_left hcf]
    apply lintegral_congr_ae
    filter_upwards [hp] with x hx
    have ha : (a : ℝ≥0∞) ≤ radius x := by
      have h := ENNReal.ofReal_le_ofReal hx
      rw [ENNReal.ofReal_coe_nnreal] at h
      exact h
    simp only [g, Pi.mul_apply]
    rw [← add_mul, add_tsub_cancel_of_le ha]
  have hν (i : Θ) (k : ℕ) : moment o i k ν ≠ ∞ := by
    have h := (radialLaw p).fin i k
    rw [he, moment, lintegral_add_measure] at h
    exact (ENNReal.add_ne_top.mp h).2
  exact ⟨⟨ν, hν⟩, ext_measure he⟩

set_option maxHeartbeats 600000 in
/-- An additive discrepancy with a finite additive majorant is determined
by its values on boundedly supported laws. -/
theorem zero_of_inside_zero (R F : LogLaw o → ℝ)
    (hR : ∀ p q, R (p + q) = R p + R q)
    (hF : ∀ p q, F (p + q) = F p + F q)
    (hdom : ∀ p, |R p| ≤ F p)
    (hinside : ∀ (p : LogLaw o) (r : ℝ), Inside p r → R p = 0)
    (p : LogLaw o) : R p = 0 := by
  let A : LogLaw o →+ ℝ :=
    { toFun := F
      map_zero' := by
        have h := hF 0 0
        rw [zero_add] at h
        linarith only [h]
      map_add' := hF }
  have hnonneg (q : LogLaw o) : 0 ≤ F q := (abs_nonneg _).trans (hdom q)
  have hbound (n : ℕ) : (n : ℝ) * |R p| ≤ F (radialLaw p) := by
    let a : ℝ≥0 := n
    let s : Set (Θ → ℝ) := {x | ‖x‖ ≤ (a : ℝ)}
    have hs : MeasurableSet s := measurableSet_le continuous_norm.measurable measurable_const
    let u := restrictLaw p s
    let v := restrictLaw p sᶜ
    have e : u + v = p := restrictLaw_split p hs
    have hu : Inside u (a : ℝ) := ae_restrict_mem hs
    have hv : ∀ᵐ x ∂v.μ, (a : ℝ) ≤ ‖x‖ := by
      have hvc : ∀ᵐ x ∂v.μ, x ∈ sᶜ := ae_restrict_mem hs.compl
      filter_upwards [hvc] with x hx
      exact (lt_of_not_ge hx).le
    obtain ⟨w, hw⟩ := radialLaw_contains v a hv
    have er : R p = R v := by
      calc
        _ = R (u + v) := congrArg R e.symm
        _ = _ := by rw [hR, hinside u _ hu, zero_add]
    have ew : radialLaw p = scale a v + (radialLaw u + w) := by
      calc
        _ = radialLaw (u + v) := congrArg radialLaw e.symm
        _ = _ := by rw [radialLaw_add, hw, add_left_comm]
    have es : scale a v = n • v := by
      dsimp only [a]
      rw [← scalar_mul, map_natCast, nsmul_eq_mul]
    have ef : (n : ℝ) * F v = F (scale a v) := by
      change (n : ℝ) * A v = A (scale a v)
      rw [es, map_nsmul, nsmul_eq_mul]
    calc
      _ = (n : ℝ) * |R v| := by rw [er]
      _ ≤ (n : ℝ) * F v := mul_le_mul_of_nonneg_left (hdom v) (Nat.cast_nonneg _)
      _ = F (scale a v) := ef
      _ ≤ F (radialLaw p) := by
        rw [ew, hF]
        exact le_add_of_nonneg_right (hnonneg _)
  by_contra hn
  obtain ⟨n, hlt⟩ := exists_nat_gt (F (radialLaw p) / |R p|)
  exact (hbound n).not_gt ((div_lt_iff₀ (abs_pos.mpr hn)).mp hlt)

lemma finite_ball_estimate (i : Θ) (R : LogLaw o → ℝ)
    (hR : ∀ p q, R (p + q) = R p + R q) (δ ε : ℝ)
    (hlocal : ∀ (x : Θ → ℝ) (p : LogLaw o), (∀ᵐ y ∂p.μ, dist y x < δ) →
      |R p| ≤ ε * (mass o i p : ℝ))
    (s : Finset (Θ → ℝ)) (p : LogLaw o)
    (hp : ∀ᵐ y ∂p.μ, ∃ x ∈ s, dist y x < δ) :
    |R p| ≤ ε * (mass o i p : ℝ) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    apply hlocal 0 p
    filter_upwards [hp] with y hy
    simp at hy
  | @insert x s _ ih =>
    let U := Metric.ball x δ
    have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
    let u := restrictLaw p U
    let v := restrictLaw p Uᶜ
    have e : u + v = p := restrictLaw_split p hU
    have hu : ∀ᵐ y ∂u.μ, dist y x < δ := ae_restrict_mem hU
    have hv0 : ∀ᵐ y ∂v.μ, y ∉ U := ae_restrict_mem hU.compl
    have hvle : v.μ ≤ p.μ := Measure.restrict_le_self
    have hv : ∀ᵐ y ∂v.μ, ∃ z ∈ s, dist y z < δ := by
      filter_upwards [hv0, ae_mono hvle hp] with y hy hy'
      obtain ⟨z, hz, hzy⟩ := hy'
      rcases Finset.mem_insert.mp hz with he | hmem
      · subst z
        exact (hy (Metric.mem_ball.mpr hzy)).elim
      · exact ⟨z, hmem, hzy⟩
    calc
      _ = |R u + R v| := by rw [← hR, e]
      _ ≤ |R u| + |R v| := abs_add_le _ _
      _ ≤ ε * (mass o i u : ℝ) + ε * (mass o i v : ℝ) :=
        add_le_add (hlocal x u hu) (ih v hv)
      _ = _ := by rw [← mul_add, ← NNReal.coe_add, ← map_add, e]

set_option maxHeartbeats 600000 in
/-- Uniformly small errors on small balls imply equality on the full
moment domain. Only the finite subcover step uses finite dimensionality. -/
theorem zero_of_local_bound (i : Θ) (R F : LogLaw o → ℝ)
    (hR : ∀ p q, R (p + q) = R p + R q)
    (hF : ∀ p q, F (p + q) = F p + F q)
    (hdom : ∀ p, |R p| ≤ F p)
    (hlocal : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (x : Θ → ℝ) (p : LogLaw o), (∀ᵐ y ∂p.μ, dist y x < δ) →
        |R p| ≤ ε * (mass o i p : ℝ))
    (p : LogLaw o) : R p = 0 := by
  refine zero_of_inside_zero R F hR hF hdom ?_ p
  intro q r hq
  by_contra hne
  let m : ℝ := mass o i q
  have hm : 0 < m + 1 := add_pos_of_nonneg_of_pos (mass o i q).property zero_lt_one
  let ε := |R q| / (m + 1)
  have hε : 0 < ε := div_pos (abs_pos.mpr hne) hm
  have he : ε * (m + 1) = |R q| := div_mul_cancel₀ _ hm.ne'
  obtain ⟨δ, hδ, hb⟩ := hlocal ε hε
  let U : (Θ → ℝ) → Set (Θ → ℝ) := fun x => Metric.ball x δ
  have hcover : Metric.closedBall (0 : Θ → ℝ) r ⊆ ⋃ x, U x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : Θ → ℝ) r).elim_finite_subcover
    U (fun _ => Metric.isOpen_ball) hcover
  have hest : |R q| ≤ ε * m := by
    apply finite_ball_estimate i R hR δ ε hb s q
    unfold Inside at hq
    filter_upwards [hq] with y hy
    have hmem : y ∈ Metric.closedBall (0 : Θ → ℝ) r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs hmem)
    obtain ⟨hxs, hxy⟩ := Set.mem_iUnion.mp hx
    exact ⟨x, hxs, Metric.mem_ball.mp hxy⟩
  linarith only [he, hε, hest]

lemma measure_point_mul (x : Θ → ℝ) (p : LogLaw o) :
    (point o x * p).μ = p.μ.map (fun y => x + y) := by
  apply measure_eq_of_tests
  intro f hf
  have hm : Measurable (fun y => x + y) := measurable_const.add measurable_id
  rw [test_mul _ _ hf, measure_point, lintegral_dirac, lintegral_map hf hm]

lemma translated_inside (p : LogLaw o) (x : Θ → ℝ) (r : ℝ)
    (hp : ∀ᵐ y ∂p.μ, dist y x < r) : Inside (point o (-x) * p) r := by
  have hs : MeasurableSet {y : Θ → ℝ | ¬ ‖y‖ ≤ r} :=
    (measurableSet_le continuous_norm.measurable measurable_const).compl
  have hm : Measurable (fun y => -x + y) := measurable_const.add measurable_id
  rw [Inside, ae_iff, measure_point_mul, Measure.map_apply hm hs]
  change p.μ {y | ¬ ‖-x + y‖ ≤ r} = 0
  rw [← ae_iff]
  filter_upwards [hp] with y hy
  rw [add_comm, ← sub_eq_add_neg, ← dist_eq_norm]
  exact hy.le

lemma integral_near {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a : X → ℝ} (ha : Integrable a μ) (u ε : ℝ)
    (hb : ∀ᵐ x ∂μ, |a x - u| ≤ ε) :
    |(∫ x, a x ∂μ) - μ.real Set.univ * u| ≤ ε * μ.real Set.univ := by
  have hl : ∀ᵐ x ∂μ, u - ε ≤ a x := by
    filter_upwards [hb] with x hx
    linarith only [(abs_le.mp hx).1]
  have hu : ∀ᵐ x ∂μ, a x ≤ u + ε := by
    filter_upwards [hb] with x hx
    linarith only [(abs_le.mp hx).2]
  have l := integral_mono_ae (integrable_const (u - ε)) ha hl
  have h := integral_mono_ae ha (integrable_const (u + ε)) hu
  rw [integral_const, smul_eq_mul] at l h
  rw [abs_le]
  constructor <;> linarith only [l, h]

variable {C : LogLaw o → ℝ} {L : LogLaw o →+ ℝ}

lemma statePart_majorant (E : PositiveExtension (scalar o) (mass o) C L)
    (d : Θ → LogLaw o) (i : Θ) :
    ∃ F : LogLaw o → ℝ, (∀ p q, F (p + q) = F p + F q) ∧
      ∀ p, |statePart (mass o) d L i p| ≤ F p := by
  let v := d i
  let c := diffAt L v (v * 1) - diffAt L v 1
  let w := v * v + v + v + 1
  refine ⟨fun p => L (w * p) + (mass o i p : ℝ) * |c|, ?_, ?_⟩
  · intro p q
    dsimp only
    rw [mul_add, map_add, map_add, NNReal.coe_add]
    ring
  · intro p
    have hm : (0 : ℝ) ≤ (mass o i p : ℝ) := (mass o i p).property
    change |diffAt L v (v * p) - diffAt L v p - (mass o i p : ℝ) * c| ≤
      L (w * p) + (mass o i p : ℝ) * |c|
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simp only [w, diffAt, add_mul, one_mul, map_add, mul_assoc]
      rw [abs_le]
      constructor <;> linarith only [E.nonneg (v * (v * p)), E.nonneg (v * p), E.nonneg p]
    · rw [abs_mul, abs_of_nonneg hm]

variable [DecidableEq Θ]

set_option maxHeartbeats 600000 in
/-- Translation transports the small-ball bound to a ball about any
point. The error is measured relative to the mass in the chosen state. -/
lemma statePart_near (E : PositiveExtension (scalar o) (mass o) C L)
    (i : Θ) (a : (Θ → ℝ) → ℝ)
    (ha : ∀ x, statePart (mass o) (marker o) L i (point o x) =
      (mass o i (point o x) : ℝ) * a x) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x : Θ → ℝ) (p : LogLaw o),
      (∀ᵐ y ∂p.μ, dist y x < δ) →
      |statePart (mass o) (marker o) L i p - (mass o i p : ℝ) * a x| ≤
        ε * (mass o i p : ℝ) := by
  let D := statePart (mass o) (marker o) L i
  obtain ⟨B, _, hb⟩ := statePart_small_bound E i
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ε)
  let t := (n : ℝ) + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hBt : B ≤ t * ε := by
    apply (div_le_iff₀ hε).mp
    dsimp only [t]
    linarith only [hn]
  have hsmall (q : LogLaw o) (hq : Inside q (1 / t)) :
      |D q| ≤ ε * (mass o i q : ℝ) := by
    refine le_of_mul_le_mul_left ?_ ht
    calc
      t * |D q| ≤ B * (mass o i q : ℝ) := hb n q hq
      _ ≤ (t * ε) * (mass o i q : ℝ) :=
        mul_le_mul_of_nonneg_right hBt (mass o i q).property
      _ = _ := mul_assoc _ _ _
  refine ⟨1 / t, one_div_pos.mpr ht, ?_⟩
  intro x p hp
  let q := point o (-x) * p
  have hq : Inside q (1 / t) := translated_inside p x _ hp
  have e : point o x * q = p := by
    dsimp only [q]
    rw [← mul_assoc, point_mul, add_neg_cancel]
    exact one_mul p
  have em : (mass o i p : ℝ) =
      (mass o i (point o x) : ℝ) * (mass o i q : ℝ) := by
    rw [← e, map_mul, NNReal.coe_mul]
  have ed : D p - (mass o i p : ℝ) * a x =
      (mass o i (point o x) : ℝ) * D q := by
    have h := statePart_mul (mass_scalar o) (mass_marker o) E i (point o x) q
    rw [e, ha x] at h
    dsimp only [D]
    rw [h, em]
    ring
  change |D p - (mass o i p : ℝ) * a x| ≤ _
  have hm : (0 : ℝ) ≤ (mass o i (point o x) : ℝ) := (mass o i (point o x)).property
  rw [ed, abs_mul, abs_of_nonneg hm, em, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (hsmall q hq) hm

set_option maxHeartbeats 1000000 in
/-- The Leibniz component equals the integral of its point slope for all
laws, including diffuse laws with unbounded log coordinates. -/
theorem statePart_eq_integral (E : PositiveExtension (scalar o) (mass o) C L)
    (i : Θ) (a : (Θ → ℝ) →L[ℝ] ℝ)
    (ha : ∀ x, statePart (mass o) (marker o) L i (point o x) =
      (mass o i (point o x) : ℝ) * a x) (p : LogLaw o) :
    statePart (mass o) (marker o) L i p = ∫ x, a x ∂tilted i p := by
  let R : LogLaw o → ℝ := fun q =>
    statePart (mass o) (marker o) L i q - ∫ x, a x ∂tilted i q
  have hint (q : LogLaw o) : Integrable (fun x => a x) (tilted i q) :=
    integrable_slope i q a
  have hR (q r : LogLaw o) : R (q + r) = R q + R r := by
    dsimp only [R]
    rw [statePart_add, tilted_add, integral_add_measure (hint q) (hint r)]
    ring
  obtain ⟨F₀, hF₀, hdom₀⟩ := statePart_majorant E (marker o) i
  let F : LogLaw o → ℝ := fun q => F₀ q + ∫ x, ‖a x‖ ∂tilted i q
  have hF (q r : LogLaw o) : F (q + r) = F q + F r := by
    dsimp only [F]
    rw [hF₀, tilted_add, integral_add_measure (hint q).norm (hint r).norm]
    ring
  have hdom (q : LogLaw o) : |R q| ≤ F q := by
    dsimp only [R, F]
    refine (abs_sub _ _).trans (add_le_add (hdom₀ q) ?_)
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have hlocal : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (x : Θ → ℝ) (q : LogLaw o), (∀ᵐ y ∂q.μ, dist y x < δ) →
        |R q| ≤ ε * (mass o i q : ℝ) := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := statePart_near E i a ha (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, ?_⟩
    intro x q hq
    have hosc : ∀ᵐ y ∂tilted i q, |a y - a x| ≤ ε / 2 := by
      filter_upwards [(tilted_ac i q).ae_le hq] with y hy
      have hy' : ∀ᵐ z ∂(point o y).μ, dist z x < δ := by simpa using hy
      have h := hb x (point o y) hy'
      have hm : (0 : ℝ) < (mass o i (point o y) : ℝ) := by
        rw [mass_point_real]
        exact Real.exp_pos _
      rw [ha y, ← mul_sub, abs_mul, abs_of_pos hm, mul_comm (ε / 2)] at h
      exact le_of_mul_le_mul_left h hm
    have he := integral_near (hint q) (a x) (ε / 2) hosc
    rw [tilted_real_univ] at he
    have hd := hb x q hq
    dsimp only [R]
    rw [abs_le] at he hd ⊢
    constructor <;> linarith only [he.1, he.2, hd.1, hd.2]
  exact sub_eq_zero.mp (zero_of_local_bound i R F hR hF hdom hlocal p)

/-- A price satisfying the product and dilution rules on the full
log-coordinate domain is a sum of state-specific linear expectations. -/
theorem concrete_integral_price (rules : PriceRules (scalar o) (mass o) C) :
    ∃ a : Θ → ((Θ → ℝ) →L[ℝ] ℝ), ∀ p : LogLaw o, UnitMass (mass o) p →
      C p = ∑ i, ∫ x, a i x ∂tilted i p := by
  obtain ⟨L, E⟩ := concrete_extension rules
  have ex (i : Θ) : ∃ a : (Θ → ℝ) →L[ℝ] ℝ, ∀ p : LogLaw o,
      statePart (mass o) (marker o) L i p = ∫ x, a x ∂tilted i p := by
    obtain ⟨a, ha, hpoint⟩ := continuous_point_slope E i
    let b : (Θ → ℝ) →L[ℝ] ℝ :=
      { toLinearMap := a.toRealLinearMap ha
        cont := ha }
    refine ⟨b, ?_⟩
    intro p
    exact statePart_eq_integral E i b hpoint p
  let a := fun i => (ex i).choose
  refine ⟨a, ?_⟩
  intro p hp
  refine (sum_statePart (mass_marker o) E hp).trans ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (ex i).choose_spec p

/-! Realization as experiments on the coordinate space. -/

lemma tilted_logRatio_ae (i j : Θ) (p : LogLaw o) :
    ∀ᵐ x ∂tilted i p, logRatio (tilted i p) (tilted j p) x = x i - x j := by
  have hr : (tilted i p).rnDeriv (tilted j p) =ᵐ[tilted j p] tilt j i := by
    rw [← tilted_change j i p]
    exact Measure.rnDeriv_withDensity (tilted j p) (tilt_measurable j i)
  filter_upwards [(tilted_mutual i j p).ae_le hr] with x hx
  rw [logRatio, hx, tilt, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

def realize (p : LogLaw o) (hp : UnitMass (mass o) p) :
    Experiment Θ (Θ → ℝ) where
  law i := tilted i p
  prob i := tilted_prob i p hp
  ac i j := tilted_mutual i j p
  moments i a := by
    refine (integrable_coordinate_products i p (Finset.univ.erase i) a).congr ?_
    have hall : ∀ᵐ x ∂tilted i p, ∀ j,
        logRatio (tilted i p) (tilted j p) x = x i - x j :=
      ae_all_iff.mpr (fun j => tilted_logRatio_ae i j p)
    filter_upwards [hall] with x hx
    simp only [hx]

lemma realize_expected (p : LogLaw o) (hp : UnitMass (mass o) p) (i j : Θ) :
    (∫ x, logRatio ((realize p hp).law i) ((realize p hp).law j) x
      ∂(realize p hp).law i) = ∫ x, x i - x j ∂tilted i p := by
  exact integral_congr_ae (tilted_logRatio_ae i j p)

end LogLaw

end

end FE232



namespace FE232

noncomputable section

universe v

/-! A measurable statistic whose state densities are likelihood tilts
preserves the entire posterior distribution. The same construction applies
to general signals, product signals and signals with an observed null branch. -/

lemma test_measure_finset {κ X : Type*} [MeasurableSpace X]
    (s : Finset κ) (ν : κ → Measure X) (f : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ i ∈ s, ν i)) = ∑ i ∈ s, ∫⁻ x, f x ∂ν i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, lintegral_add_measure, ih]

variable {Θ S : Type v} [Fintype Θ] [MeasurableSpace S]

def totalTilt (o : Θ) (x : Θ → ℝ) : ℝ≥0∞ := ∑ i, tilt o i x

lemma totalTilt_measurable (o : Θ) : Measurable (totalTilt o) := by
  classical
  have aux (s : Finset Θ) : Measurable (fun x => ∑ i ∈ s, tilt o i x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (tilt_measurable o i).add ih
  exact aux Finset.univ

lemma totalTilt_ne_zero (o : Θ) (x : Θ → ℝ) : totalTilt o x ≠ 0 := by
  have h : tilt o o x ≤ totalTilt o x :=
    Finset.single_le_sum (f := fun i => tilt o i x) (fun _ _ => bot_le) (Finset.mem_univ o)
  exact (lt_of_lt_of_le (tilt_pos o o x) h).ne'

lemma totalTilt_ne_top (o : Θ) (x : Θ → ℝ) : totalTilt o x ≠ ∞ := by
  exact ENNReal.sum_ne_top.mpr (fun i _ => tilt_finite o i x)

def uniformPosterior (o : Θ) (x : Θ → ℝ) (i : Θ) : ℝ≥0∞ :=
  tilt o i x * (totalTilt o x)⁻¹

lemma uniformPosterior_measurable (o : Θ) : Measurable (uniformPosterior o) := by
  refine Measurable.of_eval fun i => ?_
  exact (tilt_measurable o i).mul (totalTilt_measurable o).inv

lemma uniformPosterior_sum (o : Θ) (x : Θ → ℝ) :
    ∑ i, uniformPosterior o x i = 1 := by
  unfold uniformPosterior
  rw [← Finset.sum_mul]
  exact ENNReal.mul_inv_cancel (totalTilt_ne_zero o x) (totalTilt_ne_top o x)

lemma totalTilt_posterior (o : Θ) (x : Θ → ℝ) (i : Θ) :
    totalTilt o x * uniformPosterior o x i = tilt o i x := by
  unfold uniformPosterior
  rw [mul_left_comm, ENNReal.mul_inv_cancel (totalTilt_ne_zero o x)
    (totalTilt_ne_top o x), mul_one]

structure LogModel (o : Θ) (ν : Θ → Measure S) (X : S → Θ → ℝ) : Prop where
  meas : Measurable X
  density : ∀ i, (ν o).withDensity (fun s => tilt o i (X s)) = ν i

namespace LogModel

variable {o : Θ} {ν : Θ → Measure S} {X : S → Θ → ℝ}

lemma change_density (M : LogModel o ν X) (i j : Θ) :
    (ν i).withDensity (fun s => tilt i j (X s)) = ν j := by
  have hi : Measurable (fun s => tilt o i (X s)) := (tilt_measurable o i).comp M.meas
  have hj : Measurable (fun s => tilt o j (X s)) := (tilt_measurable o j).comp M.meas
  have hij : Measurable (fun s => tilt i j (X s)) := (tilt_measurable i j).comp M.meas
  apply measure_eq_of_tests
  intro f hf
  rw [← M.density i, ← M.density j,
    lintegral_withDensity_eq_lintegral_mul _ hij hf,
    lintegral_withDensity_eq_lintegral_mul _ hi (hij.mul hf),
    lintegral_withDensity_eq_lintegral_mul _ hj hf]
  simp only [Pi.mul_apply, ← mul_assoc, tilt_chain]

lemma ac_pair (M : LogModel o ν X) (i j : Θ) : ν i ≪ ν j := by
  rw [← M.change_density j i]
  exact withDensity_absolutelyContinuous _ _

lemma log_ae (M : LogModel o ν X) (i j : Θ) [IsFiniteMeasure (ν j)] :
    ∀ᵐ s ∂ν i, logRatio (ν i) (ν j) s = X s i - X s j := by
  have hm : Measurable (fun s => tilt j i (X s)) := (tilt_measurable j i).comp M.meas
  have hr : (ν i).rnDeriv (ν j) =ᵐ[ν j] (fun s => tilt j i (X s)) := by
    rw [← M.change_density j i]
    exact Measure.rnDeriv_withDensity (ν j) hm
  filter_upwards [(M.ac_pair i j).ae_le hr] with s hs
  rw [logRatio, hs, tilt, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

lemma map_reference (M : LogModel o ν X) (i : Θ) :
    (ν i).map X = ((ν o).map X).withDensity (tilt o i) := by
  apply measure_eq_of_tests
  intro f hf
  have ht : Measurable (fun s => tilt o i (X s)) := (tilt_measurable o i).comp M.meas
  have hfx : Measurable (fun s => f (X s)) := hf.comp M.meas
  rw [← M.density i, lintegral_map hf M.meas,
    lintegral_withDensity_eq_lintegral_mul _ ht hfx,
    lintegral_withDensity_eq_lintegral_mul _ (tilt_measurable o i) hf,
    lintegral_map ((tilt_measurable o i).mul hf) M.meas] <;> rfl

lemma map_tilted (M : LogModel o ν X) (p : LogLaw o) (hx : (ν o).map X = p.μ)
    (i : Θ) : (ν i).map X = LogLaw.tilted i p := by
  rw [M.map_reference i, hx]
  rfl

lemma test_prior (M : LogModel o ν X) {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f s ∂(∑ i, ν i)) = ∫⁻ s, totalTilt o (X s) * f s ∂ν o := by
  have hm (i : Θ) : Measurable (fun s => tilt o i (X s) * f s) :=
    ((tilt_measurable o i).comp M.meas).mul hf
  simp only [totalTilt, Finset.sum_mul]
  rw [test_measure_finset, test_finSum _ (fun i s => tilt o i (X s) * f s) hm]
  refine Finset.sum_congr rfl ?_
  intro i _
  have ht : Measurable (fun s => tilt o i (X s)) := (tilt_measurable o i).comp M.meas
  rw [← M.density i, lintegral_withDensity_eq_lintegral_mul _ ht hf] <;> rfl

lemma posterior_density (M : LogModel o ν X) (i : Θ) :
    (∑ j, ν j).withDensity (fun s => uniformPosterior o (X s) i) = ν i := by
  apply measure_eq_of_tests
  intro f hf
  have hb : Measurable (fun s => uniformPosterior o (X s) i) :=
    (measurable_pi_apply i).comp ((uniformPosterior_measurable o).comp M.meas)
  have ht : Measurable (fun s => tilt o i (X s)) := (tilt_measurable o i).comp M.meas
  rw [lintegral_withDensity_eq_lintegral_mul _ hb hf, M.test_prior (hb.mul hf),
    ← M.density i, lintegral_withDensity_eq_lintegral_mul _ ht hf]
  simp only [Pi.mul_apply, ← mul_assoc, totalTilt_posterior]

lemma posterior_map (M : LogModel o ν X) (p : LogLaw o) (hx : (ν o).map X = p.μ) :
    (∑ i, ν i).map (fun s => uniformPosterior o (X s)) =
      (∑ i, LogLaw.tilted i p).map (uniformPosterior o) := by
  apply measure_eq_of_tests
  intro f hf
  have hb : Measurable (fun s => uniformPosterior o (X s)) :=
    (uniformPosterior_measurable o).comp M.meas
  have hfb : Measurable (fun x => f (uniformPosterior o x)) :=
    hf.comp (uniformPosterior_measurable o)
  rw [lintegral_map hf hb, lintegral_map hf (uniformPosterior_measurable o),
    test_measure_finset, test_measure_finset]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← M.map_tilted p hx i, lintegral_map hfb M.meas]

lemma probability (M : LogModel o ν X) (p : LogLaw o)
    (hp : UnitMass (LogLaw.mass o) p) (hx : (ν o).map X = p.μ) (i : Θ) :
    IsProbabilityMeasure (ν i) := by
  constructor
  have h : ((ν i).map X) Set.univ = LogLaw.tilted i p Set.univ := by
    rw [M.map_tilted p hx i]
  rw [Measure.map_apply M.meas MeasurableSet.univ, Set.preimage_univ,
    LogLaw.tilted_univ, hp i, ENNReal.coe_one] at h
  exact h

variable [DecidableEq Θ]

lemma isPosterior (e : Experiment Θ S) (M : LogModel o e.law X) :
    IsPosterior e (fun s => uniformPosterior o (X s)) := by
  exact ⟨(uniformPosterior_measurable o).comp M.meas,
    fun s => uniformPosterior_sum o (X s), M.posterior_density⟩

/-- The pushforward and density identities certify all feasibility
conditions on the original signal space, including every mixed moment. -/
def experiment (M : LogModel o ν X) (p : LogLaw o)
    (hp : UnitMass (LogLaw.mass o) p) (hx : (ν o).map X = p.μ) :
    Experiment Θ S where
  law := ν
  prob := M.probability p hp hx
  ac := M.ac_pair
  moments i a := by
    letI : ∀ j, IsProbabilityMeasure (ν j) := M.probability p hp hx
    have hi := LogLaw.integrable_coordinate_products i p (Finset.univ.erase i) a
    rw [← M.map_tilted p hx i] at hi
    have hg := (integrable_map_measure hi.aestronglyMeasurable M.meas.aemeasurable).mp hi
    refine hg.congr ?_
    have hall : ∀ᵐ s ∂ν i, ∀ j, logRatio (ν i) (ν j) s = X s i - X s j :=
      ae_all_iff.mpr (fun j => M.log_ae i j)
    filter_upwards [hall] with s hs
    simp only [Function.comp_apply, hs]

lemma eval_realize {K : Cost Θ} (A : ThreeAxioms K) (e : Experiment Θ S)
    (M : LogModel o e.law X) (p : LogLaw o) (hp : UnitMass (LogLaw.mass o) p)
    (hx : (e.law o).map X = p.μ) : K.eval e = K.eval (LogLaw.realize p hp) := by
  have N : LogModel o (LogLaw.realize p hp).law (fun x => x) :=
    ⟨measurable_id, fun i => LogLaw.tilted_change o i p⟩
  exact A.invariant e (LogLaw.realize p hp) _ _ (isPosterior e M)
    (isPosterior (LogLaw.realize p hp) N) (M.posterior_map p hx)

end LogModel

namespace LogLaw

variable {o : Θ}

/-! Actual product and dilution signal spaces. Their raw state measures
are exactly the measures in the economic axioms. -/

lemma product_model (p q : LogLaw o) :
    LogModel o (fun i => (tilted i p).prod (tilted i q))
      (fun z => z.1 + z.2) := by
  refine ⟨measurable_add, ?_⟩
  intro i
  apply measure_eq_of_tests
  intro f hf
  have hm : Measurable (fun z : (Θ → ℝ) × (Θ → ℝ) => tilt o i (z.1 + z.2)) :=
    (tilt_measurable o i).comp measurable_add
  have hg : Measurable (fun z : (Θ → ℝ) × (Θ → ℝ) => tilt o i (z.1 + z.2) * f z) :=
    hm.mul hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf]
  simp only [Pi.mul_apply, tilted_base]
  rw [lintegral_prod _ hg.aemeasurable, lintegral_prod _ hf.aemeasurable]
  have hpair : Measurable (Function.uncurry (fun x y : Θ → ℝ => f (x, y))) := hf
  have hint : Measurable (fun x => ∫⁻ y, f (x, y) ∂tilted i q) :=
    hpair.lintegral_prod_right
  rw [test_tilted i p hint]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
  have hx : Measurable (fun y => f (x, y)) := hf.comp (measurable_const.prodMk measurable_id)
  have htx : Measurable (fun y => tilt o i y * f (x, y)) := (tilt_measurable o i).mul hx
  change (∫⁻ y, tilt o i (x + y) * f (x, y) ∂q.μ) =
    tilt o i x * ∫⁻ y, f (x, y) ∂tilted i q
  rw [test_tilted i q hx, ← lintegral_const_mul _ htx]
  simp only [tilt_add, mul_assoc]

def nullChart : ((Θ → ℝ) ⊕ Unit) → Θ → ℝ :=
  Sum.elim id (fun _ => 0)

lemma nullChart_measurable : Measurable (nullChart (Θ := Θ)) := by
  intro s hs
  exact ⟨(show Measurable (id : (Θ → ℝ) → (Θ → ℝ)) from measurable_id) hs,
    (show Measurable (fun _ : Unit => (0 : Θ → ℝ)) from measurable_const) hs⟩

def branchLaw (p : LogLaw o) (t u : ℝ≥0) (i : Θ) : Measure ((Θ → ℝ) ⊕ Unit) :=
  (t : ℝ≥0∞) • (tilted i p).map (Sum.inl : (Θ → ℝ) → (Θ → ℝ) ⊕ Unit) +
    (u : ℝ≥0∞) • Measure.dirac (Sum.inr () : (Θ → ℝ) ⊕ Unit)

lemma test_branchLaw (p : LogLaw o) (t u : ℝ≥0) (i : Θ)
    {f : ((Θ → ℝ) ⊕ Unit) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂branchLaw p t u i) =
      (t : ℝ≥0∞) * (∫⁻ x, f (Sum.inl x) ∂tilted i p) +
        (u : ℝ≥0∞) * f (Sum.inr ()) := by
  rw [branchLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hf measurable_inl, lintegral_dirac' _ hf] <;> rfl

lemma branch_model (p : LogLaw o) (t u : ℝ≥0) :
    LogModel o (branchLaw p t u) nullChart := by
  refine ⟨nullChart_measurable, ?_⟩
  intro i
  apply measure_eq_of_tests
  intro f hf
  have ht : Measurable (fun z => tilt o i (nullChart z)) :=
    (tilt_measurable o i).comp nullChart_measurable
  have hin : Measurable (fun x => f (Sum.inl x)) := hf.comp measurable_inl
  rw [lintegral_withDensity_eq_lintegral_mul _ ht hf,
    test_branchLaw p t u o (ht.mul hf), test_branchLaw p t u i hf,
    tilted_base, test_tilted i p hin]
  simp [Pi.mul_apply, nullChart]

lemma branch_base_map (p : LogLaw o) (t u : ℝ≥0) :
    (branchLaw p t u o).map nullChart = (scalar o u + scalar o t * p).μ := by
  apply measure_eq_of_tests
  intro f hf
  have hm : Measurable (fun z => f (nullChart z)) := hf.comp nullChart_measurable
  rw [lintegral_map hf nullChart_measurable, test_branchLaw p t u o hm,
    ← tilted_base (scalar o u + scalar o t * p), tilted_dilute,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac] <;> rfl

variable [DecidableEq Θ]

/-- The value away from normalized laws is immaterial for `PriceRules`. -/
def induced (K : Cost Θ) (p : LogLaw o) : ℝ := by
  classical
  exact if hp : UnitMass (mass o) p then K.eval (realize p hp) else 0

lemma induced_eq (K : Cost Θ) {p : LogLaw o} (hp : UnitMass (mass o) p) :
    induced K p = K.eval (realize p hp) := by
  classical
  simp [induced, hp]

set_option maxHeartbeats 800000 in
/-- All abstract price rules for normalized laws follow from the original
axioms on experiments, using posterior invariance for the signal changes. -/
theorem induced_rules {K : Cost Θ} (A : ThreeAxioms K) (o : Θ) :
    PriceRules (scalar o) (mass o) (induced K) := by
  constructor
  · intro p hp
    rw [induced_eq K hp]
    exact A.nonneg _
  · intro p q hp hq
    have h := unitMass_mul hp hq
    let ν := fun i => (tilted i p).prod (tilted i q)
    let X : (Θ → ℝ) × (Θ → ℝ) → Θ → ℝ := fun z => z.1 + z.2
    have M : LogModel o ν X := product_model p q
    have hx : (ν o).map X = (p * q).μ := by
      dsimp only [ν, X]
      rw [tilted_base, tilted_base, measure_mul, lawConv]
    let e := M.experiment (p * q) h hx
    have E : LogModel o e.law X := M
    rw [induced_eq K h, induced_eq K hp, induced_eq K hq,
      ← LogModel.eval_realize A e E (p * q) h hx]
    exact A.independent (realize p hp) (realize q hq) e (fun _ => rfl)
  · intro t u p htu hp
    let q := scalar o u + scalar o t * p
    have hq : UnitMass (mass o) q := by
      intro i
      dsimp only [q]
      rw [map_add, map_mul, mass_scalar, mass_scalar, hp i, mul_one, add_comm, htu]
    have M := branch_model p t u
    have hx := branch_base_map p t u
    let e := M.experiment q hq hx
    have E : LogModel o e.law nullChart := M
    rw [induced_eq K hq, induced_eq K hp,
      ← LogModel.eval_realize A e E q hq hx]
    exact A.dilute (realize p hp) e t u htu (fun _ => rfl)

end LogLaw

namespace Experiment

variable [DecidableEq Θ]

/-! Reference coordinates for the original arbitrary measurable space.
The reference state is chosen once and works for every experiment. -/

def coords (e : Experiment Θ S) (o : Θ) (s : S) (i : Θ) : ℝ :=
  logRatio (e.law i) (e.law o) s

lemma coords_measurable (e : Experiment Θ S) (o : Θ) : Measurable (e.coords o) := by
  refine Measurable.of_eval fun i => ?_
  exact Real.measurable_log.comp
    (Measure.measurable_rnDeriv (e.law i) (e.law o)).ennreal_toReal

lemma coords_base (e : Experiment Θ S) (o : Θ) :
    ∀ᵐ s ∂e.law o, e.coords o s o = 0 := by
  letI : IsProbabilityMeasure (e.law o) := e.prob o
  have hself : (e.law o).withDensity (fun _ => (1 : ℝ≥0∞)) = e.law o := by
    apply measure_eq_of_tests
    intro f hf
    rw [lintegral_withDensity_eq_lintegral_mul _ measurable_const hf]
    simp only [Pi.mul_apply, one_mul]
  have h := Measure.rnDeriv_withDensity (e.law o)
    (show Measurable (fun _ : S => (1 : ℝ≥0∞)) from measurable_const)
  rw [hself] at h
  filter_upwards [h] with s hs
  simp [coords, logRatio, hs]

set_option maxHeartbeats 600000 in
lemma coords_model (e : Experiment Θ S) (o : Θ) : LogModel o e.law (e.coords o) := by
  letI : ∀ j, IsProbabilityMeasure (e.law j) := e.prob
  refine ⟨e.coords_measurable o, ?_⟩
  intro i
  let d := (e.law i).rnDeriv (e.law o)
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have he : (e.law o).withDensity d = e.law i := by
    have hsplit : e.law i = (e.law i).singularPart (e.law o) +
        (e.law o).withDensity d :=
      Measure.haveLebesgueDecomposition_add (e.law i) (e.law o)
    have hsing : Measure.MutuallySingular
        ((e.law i).singularPart (e.law o)) (e.law o) := by
      exact Measure.mutuallySingular_singularPart (e.law i) (e.law o)
    obtain ⟨s, hs, hnull, hcompl⟩ := hsing
    have hzero : e.law i sᶜ = 0 := e.ac i o hcompl
    rw [hsplit, add_apply] at hzero
    have hz : (e.law i).singularPart (e.law o) sᶜ = 0 :=
      le_antisymm ((le_add_of_nonneg_right bot_le).trans hzero.le) bot_le
    have hu : (e.law i).singularPart (e.law o) Set.univ = 0 := by
      rw [← measure_add_measure_compl hs, hnull, hz, zero_add]
    have hsing0 : (e.law i).singularPart (e.law o) = 0 := by
      refine Measure.ext fun t _ => ?_
      change (e.law i).singularPart (e.law o) t = 0
      exact le_antisymm ((measure_mono (Set.subset_univ t)).trans hu.le) bot_le
    rw [hsing0, zero_add] at hsplit
    exact hsplit.symm
  have hp : ∀ᵐ s ∂e.law o, 0 < d s := by
    let Z := {s | ¬ 0 < d s}
    have hz : MeasurableSet Z := (measurableSet_lt measurable_const hd).compl
    have hz' : e.law i Z = 0 := by
      rw [← he, withDensity_apply _ hz]
      have hzero : ∀ᵐ s ∂(e.law o).restrict Z, d s = 0 := by
        filter_upwards [ae_restrict_mem hz] with s hs
        exact le_antisymm (le_of_not_gt hs) bot_le
      exact (lintegral_congr_ae hzero).trans (by simp)
    rw [ae_iff]
    exact e.ac o i hz'
  have hfin : ∀ᵐ s ∂e.law o, d s < ∞ :=
    Measure.rnDeriv_lt_top (e.law i) (e.law o)
  have hm : Measurable (fun s => tilt o i (e.coords o s)) :=
    (tilt_measurable o i).comp (e.coords_measurable o)
  refine Eq.trans ?_ he
  apply measure_eq_of_tests
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf,
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  apply lintegral_congr_ae
  filter_upwards [e.coords_base o, hp, hfin] with s hs hpos htop
  have hi : tilt o i (e.coords o s) = d s := by
    rw [tilt, hs, sub_zero]
    change ENNReal.ofReal (Real.exp (Real.log (d s).toReal)) = d s
    rw [Real.exp_log (ENNReal.toReal_pos hpos.ne' htop.ne),
      ENNReal.ofReal_toReal htop.ne]
  simp only [Pi.mul_apply, hi]

lemma integrable_coord_difference (e : Experiment Θ S) (o i j : Θ) (k : ℕ) :
    Integrable (fun s => |e.coords o s i - e.coords o s j| ^ k) (e.law i) := by
  letI : ∀ j, IsProbabilityMeasure (e.law j) := e.prob
  by_cases h : j = i
  · subst j
    simp only [sub_self, abs_zero]
    exact integrable_const _
  refine (e.moments i (fun l => if l = j then k else 0)).congr ?_
  filter_upwards [(e.coords_model o).log_ae i j] with s hs
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)]
  · simp [hs]
  · intro l _ hl
    simp [hl]

set_option maxHeartbeats 800000 in
/-- The mixed-moment hypothesis controls the norm of the whole vector
in every state, even when the reference log ratios are unbounded. -/
lemma integrable_coords_norm (e : Experiment Θ S) (o i : Θ) (k : ℕ) :
    Integrable (fun s => ‖e.coords o s‖ ^ k) (e.law i) := by
  letI : ∀ j, IsProbabilityMeasure (e.law j) := e.prob
  let g : Θ → S → ℝ := fun j s => |e.coords o s i - e.coords o s j| ^ k
  have hsum (t : Finset Θ) : Integrable (fun s => ∑ j ∈ t, g j s) (e.law i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      simp only [Finset.sum_insert hj]
      exact (e.integrable_coord_difference o i j k).add ih
  have hm : Measurable (fun s => ‖e.coords o s‖ ^ k) :=
    (e.coords_measurable o).norm.pow_const k
  refine ((hsum Finset.univ).const_mul ((2 : ℝ) ^ k)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [(e.ac i o).ae_le (e.coords_base o)] with s hs
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => |e.coords o s i - e.coords o s j|) ⟨o, Finset.mem_univ o⟩
  have hn : ‖e.coords o s‖ ≤ 2 * |e.coords o s i - e.coords o s j| := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _))]
    intro l
    rw [Real.norm_eq_abs]
    have hcoord : e.coords o s l =
        (e.coords o s i - e.coords o s o) - (e.coords o s i - e.coords o s l) := by
      rw [hs]
      ring
    calc
      _ = |(e.coords o s i - e.coords o s o) -
          (e.coords o s i - e.coords o s l)| := congrArg abs hcoord
      _ ≤ |e.coords o s i - e.coords o s o| + |e.coords o s i - e.coords o s l| :=
        abs_sub _ _
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add (hmax o (Finset.mem_univ o)) (hmax l (Finset.mem_univ l))
  have hsingle : g j s ≤ ∑ l, g l s :=
    Finset.single_le_sum (f := fun l => g l s)
      (fun _ _ => pow_nonneg (abs_nonneg _) _) hj
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  calc
    _ ≤ (2 * |e.coords o s i - e.coords o s j|) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) hn k
    _ = (2 : ℝ) ^ k * g j s := by rw [mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (pow_nonneg (by norm_num) _)

/-- The reference distribution belongs to the concrete law domain. -/
def reference (e : Experiment Θ S) (o : Θ) : LogLaw o where
  μ := (e.law o).map (e.coords o)
  fin i k := by
    have M := e.coords_model o
    have hi := (e.integrable_coords_norm o i k).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hi
    have eq : (fun s => ENNReal.ofReal ‖‖e.coords o s‖ ^ k‖) =
        fun s => radius (e.coords o s) ^ k := by
      funext s
      unfold radius
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_pow (norm_nonneg _)]
    rw [eq] at hi
    have ht : Measurable (fun s => tilt o i (e.coords o s)) :=
      (tilt_measurable o i).comp M.meas
    have hr : Measurable (fun s => radius (e.coords o s) ^ k) :=
      (radius_measurable.comp M.meas).pow_const k
    rw [← M.density i, lintegral_withDensity_eq_lintegral_mul _ ht hr] at hi
    rw [moment, lintegral_map (weight_measurable o i k) M.meas]
    exact hi.ne

lemma reference_unit (e : Experiment Θ S) (o : Θ) :
    UnitMass (LogLaw.mass o) (e.reference o) := by
  intro i
  letI : IsProbabilityMeasure (e.law i) := e.prob i
  have M := e.coords_model o
  apply ENNReal.coe_injective
  rw [← LogLaw.tilted_univ, ← M.map_tilted (e.reference o) rfl i,
    Measure.map_apply M.meas MeasurableSet.univ, Set.preimage_univ, ENNReal.coe_one]
  exact measure_univ

lemma eval_induced {K : Cost Θ} (A : ThreeAxioms K) (e : Experiment Θ S) (o : Θ) :
    K.eval e = LogLaw.induced K (e.reference o) := by
  rw [LogLaw.induced_eq K (e.reference_unit o)]
  exact LogModel.eval_realize A e (e.coords_model o) (e.reference o)
    (e.reference_unit o) rfl

end Experiment

variable [DecidableEq Θ]

/-- The slopes are fixed across all experiments and all measurable
signal spaces in the original domain. -/
theorem experiment_integral_price {K : Cost Θ} (A : ThreeAxioms K) (o : Θ) :
    ∃ a : Θ → ((Θ → ℝ) →L[ℝ] ℝ),
      ∀ {Ω : Type v} [MeasurableSpace Ω] (e : Experiment Θ Ω),
        K.eval e = ∑ i, ∫ s, a i (e.coords o s) ∂e.law i := by
  obtain ⟨a, ha⟩ := LogLaw.concrete_integral_price (LogLaw.induced_rules A o)
  refine ⟨a, ?_⟩
  intro Ω _ e
  rw [e.eval_induced A o, ha _ (e.reference_unit o)]
  refine Finset.sum_congr rfl ?_
  intro i _
  have M := e.coords_model o
  rw [← M.map_tilted (e.reference o) rfl i]
  exact integral_map M.meas.aemeasurable (a i).continuous.measurable.aestronglyMeasurable

end

end FE232



namespace FE232

noncomputable section

universe w

/-! Conversion from linear coordinate slopes to ordered log ratios. -/

lemma integral_weighted_finset {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (b : ι → ℝ) (f : ι → X → ℝ)
    (hf : ∀ j, Integrable (f j) μ) :
    Integrable (fun x => ∑ j ∈ s, b j * f j x) μ ∧
      (∫ x, ∑ j ∈ s, b j * f j x ∂μ) = ∑ j ∈ s, b j * ∫ x, f j x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    refine ⟨((hf j).const_mul (b j)).add ih.1, ?_⟩
    rw [integral_add ((hf j).const_mul (b j)) ih.1, ih.2, integral_const_mul]

variable {Θ : Type w} [Fintype Θ] [DecidableEq Θ]

def basisDiff (o j : Θ) (k : Θ) : ℝ :=
  (if o = j then 1 else 0) - (if k = j then 1 else 0)

lemma reference_basis_expansion (o i : Θ) (x : Θ → ℝ) (hx : x o = 0) :
    (∑ j ∈ Finset.univ.erase i, (x i - x j) • basisDiff o j) = x := by
  have e : (∑ j : Θ, (x i - x j) • basisDiff o j) = x := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisDiff,
      mul_sub, Finset.sum_sub_distrib]
    simp [mul_ite, hx]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at e
  simpa using e

lemma reference_slope_expansion (o i : Θ) (a : (Θ → ℝ) →L[ℝ] ℝ)
    (x : Θ → ℝ) (hx : x o = 0) :
    a x = ∑ j ∈ Finset.univ.erase i, a (basisDiff o j) * (x i - x j) := by
  calc
    a x = a (∑ j ∈ Finset.univ.erase i, (x i - x j) • basisDiff o j) :=
      congrArg (fun z => a z) (reference_basis_expansion o i x hx).symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [map_smul, smul_eq_mul, mul_comm]

lemma Experiment.integrable_logRatio {S : Type w} [MeasurableSpace S]
    (e : Experiment Θ S) (i j : Θ) :
    Integrable (logRatio (e.law i) (e.law j)) (e.law i) := by
  letI : ∀ k, IsProbabilityMeasure (e.law k) := e.prob
  have hm : Measurable (logRatio (e.law i) (e.law j)) :=
    Real.measurable_log.comp
      (Measure.measurable_rnDeriv (e.law i) (e.law j)).ennreal_toReal
  refine (e.integrable_coord_difference i i j 1).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [(e.coords_model i).log_ae i j] with s hs
  change ‖logRatio (e.law i) (e.law j) s‖ ≤ |e.coords i s i - e.coords i s j| ^ 1
  rw [Real.norm_eq_abs, hs, pow_one]

/-- The rates already work simultaneously on every signal space. The
remaining sign question concerns this single matrix of real numbers. -/
theorem signed_representation {K : Cost Θ} (A : ThreeAxioms K) (o : Θ) :
    ∃ β : Θ → Θ → ℝ, (∀ i, β i i = 0) ∧ Represents K β := by
  obtain ⟨a, ha⟩ := experiment_integral_price A o
  let β : Θ → Θ → ℝ := fun i j => if j = i then 0 else a i (basisDiff o j)
  refine ⟨β, fun i => by simp [β], ?_⟩
  intro S _ e
  letI : ∀ k, IsProbabilityMeasure (e.law k) := e.prob
  rw [ha e]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hall : ∀ᵐ s ∂e.law i, ∀ j,
      logRatio (e.law i) (e.law j) s = e.coords o s i - e.coords o s j :=
    ae_all_iff.mpr (fun j => (e.coords_model o).log_ae i j)
  have he : (fun s => a i (e.coords o s)) =ᵐ[e.law i]
      (fun s => ∑ j ∈ Finset.univ.erase i, β i j * logRatio (e.law i) (e.law j) s) := by
    filter_upwards [(e.ac i o).ae_le (e.coords_base o), hall] with s hs hlog
    rw [reference_slope_expansion o i (a i) _ hs]
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [β, ite_eq_right (Finset.mem_erase.mp hj).1, hlog j]
  refine (integral_congr_ae he).trans ?_
  exact (integral_weighted_finset (Finset.univ.erase i) (β i)
    (fun j => logRatio (e.law i) (e.law j)) (e.integrable_logRatio i)).2

/-! A sign test for arbitrary real coefficient matrices. Positive correction
measures make a point mass into a balanced law. This gives an inequality
on the whole coordinate space with a fixed additive constant in each row. -/

def rowValue (β : Θ → Θ → ℝ) (i : Θ) (x : Θ → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, β i j * (x i - x j)

namespace LogLaw

variable {o : Θ}

lemma integrable_pair (p : LogLaw o) (i j : Θ) :
    Integrable (fun x => x i - x j) (tilted i p) := by
  have hn : Integrable (fun x => ‖x‖) (tilted i p) := by
    simpa only [pow_one] using integrable_norm_pow i p 1
  have hc : Continuous (fun x : Θ → ℝ => x i - x j) := by fun_prop
  refine (hn.const_mul (2 : ℝ)).mono' hc.measurable.aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have h (k : Θ) : |x k| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x k
  change ‖x i - x j‖ ≤ 2 * ‖x‖
  rw [Real.norm_eq_abs, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h i) (h j))

def logPair (p : LogLaw o) (i j : Θ) : ℝ := ∫ x, x i - x j ∂tilted i p

lemma logPair_add (p q : LogLaw o) (i j : Θ) :
    logPair (p + q) i j = logPair p i j + logPair q i j := by
  unfold logPair
  rw [tilted_add, integral_add_measure (integrable_pair p i j) (integrable_pair q i j)]

lemma logPair_zero (o i j : Θ) : logPair (0 : LogLaw o) i j = 0 := by
  have h := logPair_add (0 : LogLaw o) 0 i j
  rw [zero_add] at h
  linarith only [h]

lemma logPair_scaled (a : ℝ≥0) (p : LogLaw o) (i j : Θ) :
    logPair (scalar o a * p) i j = (a : ℝ) * logPair p i j := by
  unfold logPair
  rw [scalar_mul, tilted_scale, integral_smul_measure, smul_eq_mul] <;> rfl

lemma tilted_point (o i : Θ) (x : Θ → ℝ) :
    tilted i (point o x) = tilt o i x • Measure.dirac x := by
  apply measure_eq_of_tests
  intro f hf
  rw [test_tilted _ _ hf, measure_point, lintegral_dirac,
    lintegral_smul_measure, lintegral_dirac] <;> rfl

lemma logPair_point (o i j : Θ) (x : Θ → ℝ) :
    logPair (point o x) i j = Real.exp (x i - x o) * (x i - x j) := by
  rw [logPair, tilted_point, integral_smul_measure, integral_dirac,
    smul_eq_mul, tilt, ENNReal.toReal_ofReal (Real.exp_pos _).le]

def logValue (o : Θ) (β : Θ → Θ → ℝ) : LogLaw o →+ ℝ where
  toFun p := ∑ i, ∑ j ∈ Finset.univ.erase i, β i j * logPair p i j
  map_zero' := by simp [logPair_zero]
  map_add' p q := by
    simp only [logPair_add, mul_add, Finset.sum_add_distrib]

lemma logValue_apply (β : Θ → Θ → ℝ) (p : LogLaw o) :
    logValue o β p = ∑ i, ∑ j ∈ Finset.univ.erase i, β i j * logPair p i j := rfl

lemma logValue_scaled (β : Θ → Θ → ℝ) (a : ℝ≥0) (p : LogLaw o) :
    logValue o β (scalar o a * p) = (a : ℝ) * logValue o β p := by
  simp only [logValue_apply, logPair_scaled, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

lemma logValue_sub (β γ : Θ → Θ → ℝ) (p : LogLaw o) :
    logValue o (fun i j => β i j - γ i j) p = logValue o β p - logValue o γ p := by
  simp only [logValue_apply, sub_mul, Finset.sum_sub_distrib]

lemma logValue_point (o : Θ) (β : Θ → Θ → ℝ) (x : Θ → ℝ) :
    logValue o β (point o x) = ∑ i, Real.exp (x i - x o) * rowValue β i x := by
  simp only [logValue_apply, rowValue, logPair_point, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

lemma logValue_represented {K : Cost Θ} {β : Θ → Θ → ℝ} (hβ : Represents K β)
    (p : LogLaw o) (hp : UnitMass (mass o) p) :
    logValue o β p = K.eval (realize p hp) := by
  rw [hβ (realize p hp)]
  simp only [logValue_apply, logPair, realize_expected]

/-- The correction used to balance each point contributes a fixed
constant to each row, independent of the point's log coordinates. -/
lemma exp_test (o : Θ) (β : Θ → Θ → ℝ)
    (hn : ∀ p : LogLaw o, UnitMass (mass o) p → 0 ≤ logValue o β p) :
    ∃ r : Θ → ℝ, ∀ x : Θ → ℝ,
      0 ≤ ∑ i, Real.exp (x i) * (rowValue β i x + r i) := by
  refine ⟨fun i => logValue o β (correction o i), ?_⟩
  intro x
  have hb := balanced_fill (mass_scalar o) (mass_correction o) (point o x)
  obtain ⟨t, p, hp, he⟩ := balanced_as_mass (mass_scalar o) mass_base_zero hb
  have htest : 0 ≤ logValue o β
      (point o x + fill (scalar o) (mass o) (correction o) (point o x)) := by
    rw [he, logValue_scaled]
    exact mul_nonneg t.property (hn p hp)
  refine le_trans (mul_nonneg (Real.exp_pos (x o)).le htest) (le_of_eq ?_)
  rw [map_add, logValue_point, fill, map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [logValue_scaled, mass_point_real, ← mul_add, ← mul_assoc, ← Real.exp_add,
    show x o + (x i - x o) = x i by ring]

end LogLaw

/-! Sending coordinate `j` down along a ray suppresses the entire `j`
row exponentially. Every other row has constant likelihood weight and
slope exactly its ordered coefficient in column `j`. -/

def shock (j k : Θ) : ℝ := if k = j then -1 else 0

lemma rowValue_line (β : Θ → Θ → ℝ) (i : Θ) (x y : Θ → ℝ) (t : ℝ) :
    rowValue β i (fun k => x k + t * y k) = rowValue β i x + t * rowValue β i y := by
  unfold rowValue
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

lemma rowValue_shock (β : Θ → Θ → ℝ) (i j : Θ) (hij : i ≠ j) :
    rowValue β i (shock j) = β i j := by
  have term (k : Θ) : β i k * (shock j i - shock j k) =
      if k = j then β i k else 0 := by
    by_cases hk : k = j <;> simp [shock, hij, hk]
  simp [rowValue, term, Ne.symm hij]

lemma nonneg_of_nonnegative_ray (b m : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ b + t * m) : 0 ≤ m := by
  by_contra hn
  have hm : m < 0 := lt_of_not_ge hn
  obtain ⟨n, hn⟩ := exists_nat_gt (b / (-m))
  have hlt := (div_lt_iff₀ (neg_pos.mpr hm)).mp hn
  linarith only [hlt, h n (Nat.cast_nonneg n)]

lemma exp_decay_upper (b c t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t) * (b + t * c) ≤ |b| + |c| := by
  have h1 : 1 ≤ Real.exp t := by linarith only [Real.add_one_le_exp t, ht]
  have h2 : t ≤ Real.exp t := by linarith only [Real.add_one_le_exp t]
  rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos t), add_mul]
  refine add_le_add ?_ ?_
  · exact (le_abs_self b).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  · calc
      t * c ≤ t * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) ht
      _ ≤ Real.exp t * |c| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = _ := mul_comm _ _

lemma suppressed_row_slope (j : Θ) (v b c : Θ → ℝ) (hv : ∀ k, 0 < v k)
    (h : ∀ t : ℝ, 0 ≤ ∑ k, v k * Real.exp (t * shock j k) * (b k + t * c k)) :
    0 ≤ ∑ k ∈ Finset.univ.erase j, v k * c k := by
  refine nonneg_of_nonnegative_ray
    ((∑ k ∈ Finset.univ.erase j, v k * b k) + v j * (|b j| + |c j|)) _ ?_
  intro t ht
  have h0 := h t
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at h0
  have hoff : (∑ k ∈ Finset.univ.erase j,
      v k * Real.exp (t * shock j k) * (b k + t * c k)) =
      (∑ k ∈ Finset.univ.erase j, v k * b k) +
        t * (∑ k ∈ Finset.univ.erase j, v k * c k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    simp only [shock, ite_eq_right hkj, mul_zero, Real.exp_zero, mul_one]
    ring
  rw [hoff, show t * shock j j = -t by simp [shock]] at h0
  have hj := mul_le_mul_of_nonneg_left (exp_decay_upper (b j) (c j) t ht) (hv j).le
  linarith only [h0, hj]

lemma nonneg_of_positive_weights (s : Finset Θ) (b : Θ → ℝ)
    (h : ∀ v : Θ → ℝ, (∀ k, 0 < v k) → 0 ≤ ∑ k ∈ s, v k * b k)
    (i : Θ) (hi : i ∈ s) : 0 ≤ b i := by
  refine nonneg_of_nonnegative_ray (∑ k ∈ s, b k) _ ?_
  intro t ht
  let v : Θ → ℝ := fun k => 1 + if k = i then t else 0
  have hv (k : Θ) : 0 < v k := by
    dsimp only [v]
    split
    · exact add_pos_of_pos_of_nonneg zero_lt_one ht
    · simp
  have term (k : Θ) : v k * b k = b k + if k = i then t * b k else 0 := by
    by_cases hk : k = i <;> simp [v, hk, add_mul]
  have hp := h v hv
  simpa [term, Finset.sum_add_distrib, hi] using hp

/-- Nonnegativity on feasible laws alone forces each ordered coefficient
of any real log-ratio formula to be nonnegative. -/
theorem rate_nonnegative_on_laws (o : Θ) (β : Θ → Θ → ℝ)
    (hn : ∀ p : LogLaw o, UnitMass (LogLaw.mass o) p → 0 ≤ LogLaw.logValue o β p)
    (i j : Θ) (hij : i ≠ j) : 0 ≤ β i j := by
  obtain ⟨r, hr⟩ := LogLaw.exp_test o β hn
  have col (v : Θ → ℝ) (hv : ∀ k, 0 < v k) :
      0 ≤ ∑ k ∈ Finset.univ.erase j, v k * rowValue β k (shock j) := by
    let y : Θ → ℝ := fun k => Real.log (v k)
    have ey (k : Θ) : Real.exp (y k) = v k := Real.exp_log (hv k)
    refine suppressed_row_slope j v (fun k => rowValue β k y + r k)
      (fun k => rowValue β k (shock j)) hv ?_
    intro t
    refine le_trans (hr (fun k => y k + t * shock j k)) (le_of_eq ?_)
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Real.exp_add, ey k, rowValue_line]
    ring
  have h := nonneg_of_positive_weights (Finset.univ.erase j)
    (fun k => rowValue β k (shock j)) col i
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  rw [rowValue_shock β i j hij] at h
  exact h

lemma represented_rate_nonnegative {K : Cost Θ} (A : ThreeAxioms K)
    {β : Θ → Θ → ℝ} (hβ : Represents K β) (i j : Θ) (hij : i ≠ j) :
    0 ≤ β i j := by
  refine rate_nonnegative_on_laws i β ?_ i j hij
  intro p hp
  rw [LogLaw.logValue_represented hβ p hp]
  exact A.nonneg _

/-- The difference of two representations vanishes on every normalized
law. Applying the sign test in both orders gives uniqueness. -/
theorem represented_rate_unique {K : Cost Θ} {β γ : Θ → Θ → ℝ}
    (hβ : Represents K β) (hγ : Represents K γ) (i j : Θ) (hij : i ≠ j) :
    β i j = γ i j := by
  have compare (a b : Θ → Θ → ℝ) (ha : Represents K a) (hb : Represents K b) :
      0 ≤ a i j - b i j := by
    refine rate_nonnegative_on_laws i (fun k l => a k l - b k l) ?_ i j hij
    intro p hp
    rw [LogLaw.logValue_sub, LogLaw.logValue_represented ha p hp,
      LogLaw.logValue_represented hb p hp, sub_self]
  exact le_antisymm (sub_nonneg.mp (compare γ β hγ hβ))
    (sub_nonneg.mp (compare β γ hβ hγ))

/-- Diagonal entries are fixed to zero because the economic formula
ranges over distinct ordered pairs only. -/
theorem unique_nonnegative_rates [Nonempty Θ] {K : Cost Θ} (A : ThreeAxioms K) :
    ∃! β : Θ → Θ → ℝ,
      (∀ i, β i i = 0) ∧ (∀ i j, 0 ≤ β i j) ∧ Represents K β := by
  obtain ⟨o⟩ := (inferInstance : Nonempty Θ)
  obtain ⟨β, hzero, hβ⟩ := signed_representation A o
  refine ⟨β, ⟨hzero, ?_, hβ⟩, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      exact (hzero i).symm.le
    · exact represented_rate_nonnegative A hβ i j hij
  · intro γ hγ
    funext i j
    by_cases hij : i = j
    · subst j
      exact (hγ.1 i).trans (hzero i).symm
    · exact represented_rate_unique hγ.2.2 hβ i j hij

end

end FE232










namespace FE232

noncomputable section

universe z

/-! The converse. First establish the four properties of a single
ordered log-ratio expectation directly on the original signal spaces. -/

lemma probability_integral_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (c : ℝ) :
    (∫ _ : X, c ∂μ) = c := by
  rw [integral_const, smul_eq_mul]
  change (μ Set.univ).toReal * c = c
  rw [measure_univ, ENNReal.toReal_one, one_mul]

lemma probability_integral_pair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : Y → ℝ} (hf : Integrable f μ) (hg : Integrable g ν)
    (hfg : Integrable (fun z : X × Y => f z.1 + g z.2) (μ.prod ν)) :
    (∫ z, f z.1 + g z.2 ∂μ.prod ν) = (∫ x, f x ∂μ) + ∫ y, g y ∂ν := by
  have inner (x : X) : (∫ y, f x + g y ∂ν) = f x + ∫ y, g y ∂ν := by
    rw [integral_add (integrable_const (f x)) hg, probability_integral_const]
  rw [integral_prod _ hfg]
  simp only [inner]
  rw [integral_add hf (integrable_const (∫ y, g y ∂ν)), probability_integral_const]

/-- Evaluation at a Dirac law for a measurable real function, without
any singleton measurability assumption on the original signal space. -/
lemma integral_measurable_dirac {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) (x : X) :
    (∫ s, f s ∂Measure.dirac x) = f x := by
  have he : (Measure.dirac x).map f = Measure.dirac (f x) := by
    apply measure_eq_of_tests
    intro g hg
    have hgf : Measurable (fun a : X => g (f a)) := hg.comp hf
    rw [lintegral_map hg hf, lintegral_dirac' x hgf, lintegral_dirac]
  have hi : Measurable (fun y : ℝ => y) := measurable_id
  calc
    _ = (∫ y : ℝ, y ∂(Measure.dirac x).map f) :=
      (integral_map hf.aemeasurable hi.aestronglyMeasurable).symm
    _ = _ := by rw [he, integral_dirac]

variable {Θ S T : Type z} [Fintype Θ] [MeasurableSpace S] [MeasurableSpace T]

lemma LogModel.test_state {o : Θ} {ν : Θ → Measure S} {X : S → Θ → ℝ}
    (M : LogModel o ν X) (i : Θ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f s ∂ν i) = ∫⁻ s, tilt o i (X s) * f s ∂ν o := by
  have ht : Measurable (fun s => tilt o i (X s)) := (tilt_measurable o i).comp M.meas
  rw [← M.density i]
  exact lintegral_withDensity_eq_lintegral_mul _ ht hf

/-- The posterior log difference is defined everywhere. Only its values
on strictly positive posterior coordinates affect the expectation. -/
def posteriorLog (i j : Θ) (u : Θ → ℝ≥0∞) : ℝ :=
  Real.log (u i).toReal - Real.log (u j).toReal

lemma posteriorLog_measurable (i j : Θ) : Measurable (posteriorLog i j) := by
  have hm (k : Θ) : Measurable (fun u : Θ → ℝ≥0∞ => Real.log (u k).toReal) :=
    Real.measurable_log.comp (measurable_pi_apply k).ennreal_toReal
  exact (hm i).sub (hm j)

lemma posteriorLog_chart (i j : Θ) (x : Θ → ℝ) :
    posteriorLog i j (uniformPosterior j x) = x i - x j := by
  have ht : 0 < (totalTilt j x).toReal :=
    ENNReal.toReal_pos (totalTilt_ne_zero j x) (totalTilt_ne_top j x)
  unfold posteriorLog uniformPosterior
  rw [tilt_self, one_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    tilt, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero ht.ne'), Real.log_exp,
    add_sub_cancel_right]

variable [DecidableEq Θ]

namespace Experiment

def expectedLog (p : Experiment Θ S) (i j : Θ) : ℝ :=
  ∫ s, logRatio (p.law i) (p.law j) s ∂p.law i

set_option maxHeartbeats 600000 in
/-- The reverse likelihood ratio has expectation one. The elementary
exponential inequality then gives nonnegativity of the log-ratio cost. -/
lemma expectedLog_nonneg (p : Experiment Θ S) (i j : Θ) :
    0 ≤ p.expectedLog i j := by
  letI : ∀ k, IsProbabilityMeasure (p.law k) := p.prob
  let X := p.coords i
  have M : LogModel i p.law X := p.coords_model i
  let f : S → ℝ := fun s => Real.exp (X s j - X s i)
  have hc : Continuous (fun x : Θ → ℝ => Real.exp (x j - x i)) := by fun_prop
  have hf : Measurable f := hc.measurable.comp M.meas
  have hpos (s : S) : 0 < f s := Real.exp_pos _
  have hmass : (∫⁻ s, ENNReal.ofReal (f s) ∂p.law i) = 1 := by
    have h := M.test_state j
      (show Measurable (fun _ : S => (1 : ℝ≥0∞)) from measurable_const)
    simp only [lintegral_const, one_mul, mul_one, measure_univ] at h
    exact h.symm
  have hfint : Integrable f (p.law i) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hn (s : S) : ‖f s‖ = f s := by rw [Real.norm_eq_abs, abs_of_pos (hpos s)]
    simp only [hn, hmass]
    exact ENNReal.one_lt_top
  have hmean : (∫ s, f s ∂p.law i) = 1 := by
    have hn : ∀ᵐ s ∂p.law i, 0 ≤ f s := ae_of_all _ (fun s => (hpos s).le)
    rw [integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable,
      hmass, ENNReal.toReal_one]
  have hle : ∀ᵐ s ∂p.law i, 1 ≤ logRatio (p.law i) (p.law j) s + f s := by
    filter_upwards [M.log_ae i j] with s hs
    rw [hs]
    change 1 ≤ X s i - X s j + Real.exp (X s j - X s i)
    linarith only [Real.add_one_le_exp (X s j - X s i)]
  have hi := p.integrable_logRatio i j
  have h := integral_mono_ae (integrable_const (1 : ℝ)) (hi.add hfint) hle
  change (∫ _ : S, (1 : ℝ) ∂p.law i) ≤
    ∫ s, logRatio (p.law i) (p.law j) s + f s ∂p.law i at h
  rw [integral_add hi hfint, hmean, probability_integral_const] at h
  unfold expectedLog
  linarith only [h]

lemma prior_finite (p : Experiment Θ S) : IsFiniteMeasure (∑ k, p.law k) := by
  letI : ∀ k, IsProbabilityMeasure (p.law k) := p.prob
  constructor
  have h := test_measure_finset Finset.univ p.law (fun _ => (1 : ℝ≥0∞))
  simp only [lintegral_const, one_mul] at h
  rw [h]
  apply lt_top_iff_ne_top.mpr
  exact ENNReal.sum_ne_top.mpr (fun k _ => measure_ne_top (p.law k) Set.univ)

/-- Posterior coordinates are unique almost everywhere under every state.
This uses only the defining Bayes identities for the proposed posterior. -/
lemma posterior_coord_ae (p : Experiment Θ S) {b : S → Θ → ℝ≥0∞}
    (hb : IsPosterior p b) (o i k : Θ) :
    ∀ᵐ s ∂p.law i, b s k = uniformPosterior o (p.coords o s) k := by
  letI : IsFiniteMeasure (∑ j, p.law j) := p.prior_finite
  have hc := LogModel.isPosterior p (p.coords_model o)
  have hbk : Measurable (fun s => b s k) := (measurable_pi_apply k).comp hb.1
  have hck : Measurable (fun s => uniformPosterior o (p.coords o s) k) :=
    (measurable_pi_apply k).comp hc.1
  have h1 := Measure.rnDeriv_withDensity (∑ j, p.law j) hbk
  have h2 := Measure.rnDeriv_withDensity (∑ j, p.law j) hck
  rw [hb.2.2 k] at h1
  rw [hc.2.2 k] at h2
  have hac : p.law i ≪ (∑ j, p.law j) := by
    rw [← hb.2.2 i]
    exact withDensity_absolutelyContinuous _ _
  exact hac.ae_le (h1.symm.trans h2)

lemma posterior_state_map (p : Experiment Θ S) {b : S → Θ → ℝ≥0∞}
    (hb : IsPosterior p b) (i : Θ) :
    (p.law i).map b = ((∑ k, p.law k).map b).withDensity (fun u => u i) := by
  apply measure_eq_of_tests
  intro f hf
  have hi : Measurable (fun u : Θ → ℝ≥0∞ => u i) := measurable_pi_apply i
  have hbi : Measurable (fun s => b s i) := hi.comp hb.1
  have hfb : Measurable (fun s => f (b s)) := hf.comp hb.1
  rw [← hb.2.2 i, lintegral_map hf hb.1,
    lintegral_withDensity_eq_lintegral_mul _ hbi hfb,
    lintegral_withDensity_eq_lintegral_mul _ hi hf,
    lintegral_map (hi.mul hf) hb.1] <;> rfl

/-- The expectation is a function of the posterior law under the uniform
prior, using the same unnormalized prior convention as `ThreeAxioms`. -/
lemma expectedLog_posterior (p : Experiment Θ S) {b : S → Θ → ℝ≥0∞}
    (hb : IsPosterior p b) (i j : Θ) :
    p.expectedLog i j = ∫ u, posteriorLog i j u
      ∂(((∑ k, p.law k).map b).withDensity (fun u => u i)) := by
  letI : ∀ k, IsProbabilityMeasure (p.law k) := p.prob
  rw [← p.posterior_state_map hb i,
    integral_map hb.1.aemeasurable (posteriorLog_measurable i j).aestronglyMeasurable]
  unfold expectedLog
  apply integral_congr_ae
  filter_upwards [(p.coords_model j).log_ae i j, p.posterior_coord_ae hb j i i,
    p.posterior_coord_ae hb j i j] with s hs hi hj
  rw [hs]
  simpa only [posteriorLog, hi, hj] using (posteriorLog_chart i j (p.coords j s)).symm

/-! Products on arbitrary measurable signal spaces. -/

set_option maxHeartbeats 800000 in
lemma independent_model (p : Experiment Θ S) (q : Experiment Θ T)
    (r : Experiment Θ (S × T)) (hr : ∀ k, r.law k = (p.law k).prod (q.law k))
    (o : Θ) : LogModel o r.law (fun z => p.coords o z.1 + q.coords o z.2) := by
  letI : ∀ k, IsProbabilityMeasure (p.law k) := p.prob
  letI : ∀ k, IsProbabilityMeasure (q.law k) := q.prob
  have M := p.coords_model o
  have N := q.coords_model o
  have hx : Measurable (fun z : S × T => p.coords o z.1 + q.coords o z.2) :=
    (M.meas.comp measurable_fst).add (N.meas.comp measurable_snd)
  refine ⟨hx, ?_⟩
  intro i
  rw [hr o, hr i]
  apply measure_eq_of_tests
  intro f hf
  have hm : Measurable (fun z : S × T => tilt o i (p.coords o z.1 + q.coords o z.2)) :=
    (tilt_measurable o i).comp hx
  have hg : Measurable (fun z : S × T =>
      tilt o i (p.coords o z.1 + q.coords o z.2) * f z) := hm.mul hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ hg.aemeasurable, lintegral_prod _ hf.aemeasurable]
  have hpair : Measurable (Function.uncurry (fun (x : S) (y : T) => f (x, y))) := hf
  have hint : Measurable (fun x => ∫⁻ y, f (x, y) ∂q.law i) :=
    hpair.lintegral_prod_right
  rw [M.test_state i hint]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
  have hfx : Measurable (fun y => f (x, y)) := hf.comp (measurable_const.prodMk measurable_id)
  have htx : Measurable (fun y => tilt o i (q.coords o y) * f (x, y)) :=
    ((tilt_measurable o i).comp N.meas).mul hfx
  change (∫⁻ y, tilt o i (p.coords o x + q.coords o y) * f (x, y) ∂q.law o) =
    tilt o i (p.coords o x) * ∫⁻ y, f (x, y) ∂q.law i
  rw [N.test_state i hfx, ← lintegral_const_mul _ htx]
  simp only [tilt_add, mul_assoc]

lemma expectedLog_independent (p : Experiment Θ S) (q : Experiment Θ T)
    (r : Experiment Θ (S × T)) (hr : ∀ k, r.law k = (p.law k).prod (q.law k))
    (i j : Θ) : r.expectedLog i j = p.expectedLog i j + q.expectedLog i j := by
  letI : ∀ k, IsProbabilityMeasure (p.law k) := p.prob
  letI : ∀ k, IsProbabilityMeasure (q.law k) := q.prob
  letI : ∀ k, IsProbabilityMeasure (r.law k) := r.prob
  let f : S → ℝ := fun s => p.coords j s i - p.coords j s j
  let g : T → ℝ := fun s => q.coords j s i - q.coords j s j
  have ef : logRatio (p.law i) (p.law j) =ᵐ[p.law i] f := (p.coords_model j).log_ae i j
  have eg : logRatio (q.law i) (q.law j) =ᵐ[q.law i] g := (q.coords_model j).log_ae i j
  have er : logRatio (r.law i) (r.law j) =ᵐ[r.law i]
      (fun z => f z.1 + g z.2) := by
    filter_upwards [(p.independent_model q r hr j).log_ae i j] with z hz
    rw [hz]
    simp only [Pi.add_apply, f, g]
    ring
  have hint := (r.integrable_logRatio i j).congr er
  rw [hr i] at hint
  unfold expectedLog
  rw [integral_congr_ae er, integral_congr_ae ef, integral_congr_ae eg, hr i]
  exact probability_integral_pair ((p.integrable_logRatio i j).congr ef)
    ((q.integrable_logRatio i j).congr eg) hint

/-! The distinct null branch is retained in the signal space. -/

lemma dilution_model (p : Experiment Θ S) (r : Experiment Θ (S ⊕ Unit)) (t u : ℝ≥0)
    (hr : ∀ k, r.law k = (t : ℝ≥0∞) • (p.law k).map (Sum.inl : S → S ⊕ Unit) +
      (u : ℝ≥0∞) • Measure.dirac (Sum.inr () : S ⊕ Unit)) (o : Θ) :
    LogModel o r.law (Sum.elim (p.coords o) (fun _ : Unit => 0)) := by
  let X : S ⊕ Unit → Θ → ℝ := Sum.elim (p.coords o) (fun _ => 0)
  have hx : Measurable X := by
    intro s hs
    exact ⟨p.coords_measurable o hs,
      (show Measurable (fun _ : Unit => (0 : Θ → ℝ)) from measurable_const) hs⟩
  have branch (k : Θ) {g : S ⊕ Unit → ℝ≥0∞} (hg : Measurable g) :
      (∫⁻ z, g z ∂r.law k) = (t : ℝ≥0∞) * (∫⁻ s, g (Sum.inl s) ∂p.law k) +
        (u : ℝ≥0∞) * g (Sum.inr ()) := by
    rw [hr k, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_map hg measurable_inl, lintegral_dirac' _ hg] <;> rfl
  refine ⟨hx, ?_⟩
  intro i
  apply measure_eq_of_tests
  intro f hf
  have hm : Measurable (fun z => tilt o i (X z)) := (tilt_measurable o i).comp hx
  have hin : Measurable (fun s => f (Sum.inl s)) := hf.comp measurable_inl
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf,
    branch o (hm.mul hf), branch i hf, (p.coords_model o).test_state i hin]
  simp [Pi.mul_apply, X]

lemma expectedLog_dilute (p : Experiment Θ S) (r : Experiment Θ (S ⊕ Unit)) (t u : ℝ≥0)
    (hr : ∀ k, r.law k = (t : ℝ≥0∞) • (p.law k).map (Sum.inl : S → S ⊕ Unit) +
      (u : ℝ≥0∞) • Measure.dirac (Sum.inr () : S ⊕ Unit)) (i j : Θ) :
    r.expectedLog i j = (t : ℝ) * p.expectedLog i j := by
  letI : ∀ k, IsProbabilityMeasure (p.law k) := p.prob
  letI : ∀ k, IsProbabilityMeasure (r.law k) := r.prob
  let X : S ⊕ Unit → Θ → ℝ := Sum.elim (p.coords j) (fun _ => 0)
  have M : LogModel j r.law X := p.dilution_model r t u hr j
  let F : S ⊕ Unit → ℝ := fun z => X z i - X z j
  have hm : Measurable F :=
    ((measurable_pi_apply i).comp M.meas).sub ((measurable_pi_apply j).comp M.meas)
  have er : logRatio (r.law i) (r.law j) =ᵐ[r.law i] F := M.log_ae i j
  have ep : logRatio (p.law i) (p.law j) =ᵐ[p.law i]
      (fun s => F (Sum.inl s)) := (p.coords_model j).log_ae i j
  have hf : Integrable F (r.law i) := (r.integrable_logRatio i j).congr er
  rw [hr i] at hf
  have hz : F (Sum.inr ()) = 0 := by simp [F, X]
  unfold expectedLog
  rw [integral_congr_ae er, integral_congr_ae ep, hr i,
    integral_add_measure hf.left_of_add_measure hf.right_of_add_measure,
    integral_smul_measure, integral_smul_measure, integral_measurable_dirac hm,
    hz, smul_zero, add_zero, integral_map measurable_inl.aemeasurable hm.aestronglyMeasurable,
    smul_eq_mul] <;> rfl

end Experiment

/-- Every nonnegative ordered log-ratio formula satisfies the original
axioms, including posterior-law invariance on arbitrary measurable spaces. -/
theorem axioms_of_representation {K : Cost Θ} {β : Θ → Θ → ℝ}
    (hn : ∀ i j, i ≠ j → 0 ≤ β i j) (hK : Represents K β) : ThreeAxioms K := by
  have eq : ∀ {Ω : Type z} [MeasurableSpace Ω] (p : Experiment Θ Ω),
      K.eval p = ∑ i, ∑ j ∈ Finset.univ.erase i, β i j * p.expectedLog i j := by
    intro Ω _ p
    exact hK p
  constructor
  · intro Ω _ p
    rw [eq p]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
    exact mul_nonneg (hn i j (Ne.symm (Finset.mem_erase.mp hj).1)) (p.expectedLog_nonneg i j)
  · intro Ω Ξ _ _ p q b c hb hc he
    rw [eq p, eq q]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [p.expectedLog_posterior hb i j, q.expectedLog_posterior hc i j, he]
  · intro Ω Ξ _ _ p q r hr
    rw [eq r, eq p, eq q]
    simp only [Experiment.expectedLog_independent p q r hr, mul_add, Finset.sum_add_distrib]
  · intro Ω _ p r t u _ hr
    rw [eq r, eq p, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [p.expectedLog_dilute r t u hr i j]
    ring

/-- The cost defined by a matrix of ordered rates. -/
def rateCost (β : Θ → Θ → ℝ) : Cost Θ where
  eval p := ∑ i, ∑ j ∈ Finset.univ.erase i, β i j * p.expectedLog i j

lemma rateCost_represents (β : Θ → Θ → ℝ) : Represents (rateCost β) β := by
  intro Ω _ p
  rfl

theorem rateCost_axioms (β : Θ → Θ → ℝ) (hn : ∀ i j, i ≠ j → 0 ≤ β i j) :
    ThreeAxioms (rateCost β) :=
  axioms_of_representation hn (rateCost_represents β)

end

end FE232



universe u232

/-- FE-232, following the question of Pomatto, Strack and Tamuz.
On the full finite-moment domain the three economic conditions characterize
ordered log-likelihood-ratio costs. The diagonal is set to zero to express
uniqueness of the matrix. No continuity or dominance condition is used. -/
theorem resolution {Θ : Type u232} [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    (K : FE232.Cost Θ) :
    FE232.ThreeAxioms K ↔
      ∃! β : Θ → Θ → ℝ,
        (∀ i, β i i = 0) ∧ (∀ i j, 0 ≤ β i j) ∧
        ∀ {S : Type u232} [MeasurableSpace S] (p : FE232.Experiment Θ S),
          K.eval p = ∑ i, ∑ j ∈ Finset.univ.erase i,
            β i j * ∫ s, FE232.logRatio (p.law i) (p.law j) s ∂p.law i := by
  change FE232.ThreeAxioms K ↔
    ∃! β : Θ → Θ → ℝ,
      (∀ i, β i i = 0) ∧ (∀ i j, 0 ≤ β i j) ∧ FE232.Represents K β
  constructor
  · intro hK
    exact FE232.unique_nonnegative_rates hK
  · intro h
    obtain ⟨β, ⟨_, hn, hβ⟩, _⟩ := h
    exact FE232.axioms_of_representation (β := β) (fun i j _ => hn i j) hβ

#print axioms resolution

