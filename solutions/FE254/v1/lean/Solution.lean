
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open MeasureTheory

namespace CVaR

/-- Reports have the full Euclidean coordinate domain. -/
abbrev Report (d : ℕ) := Fin d → ℝ

/-- A probability law represented by its Lebesgue density. -/
structure IsLaw (p : ℝ → ℝ) : Prop where
  cont : Continuous p
  pos : ∀ y : ℝ, 0 < p y
  integrable : Integrable p
  mass : (∫ y : ℝ, p y) = 1
  moment : Integrable (fun y : ℝ => p y * |y|)

/-- Expected loss, expressed using the density of the outcome. -/
def risk {X : Type*} (p : ℝ → ℝ) (L : X → ℝ → ℝ) (u : X) : ℝ :=
  ∫ y : ℝ, p y * L u y

def threshold (α r y : ℝ) : ℝ := max (r - y) 0 / α - r

def target (α : ℝ) (p : ℝ → ℝ) : ℝ :=
  ⨅ r : ℝ, risk p (threshold α) r

def Optimal {X : Type*} (A : X → ℝ) (x : X) : Prop :=
  ∀ y : X, A x ≤ A y

/-- Joint Borel measurability, convexity and lower semicontinuity at every
outcome, finite risks, attainment and exact decoding of every minimizer. -/
structure Elicits (α : ℝ) {d : ℕ} (L : Report d → ℝ → ℝ)
    (ψ : Report d → ℝ) : Prop where
  measurable : Measurable (fun w : Report d × ℝ => L w.1 w.2)
  convex : ∀ y : ℝ, ConvexOn ℝ Set.univ (fun u : Report d => L u y)
  lsc : ∀ y r : ℝ, IsOpen {u : Report d | r < L u y}
  finite : ∀ p, IsLaw p → ∀ u, Integrable (fun y : ℝ => p y * L u y)
  attained : ∀ p, IsLaw p → ∃ u, Optimal (risk p L) u
  decode : ∀ p, IsLaw p → ∀ u, Optimal (risk p L) u → ψ u = target α p

/-- The lower-tail indicator, with the threshold included. -/
def below (q y : ℝ) : ℝ := if y ≤ q then 1 else 0

theorem hinge_lower (a s q y : ℝ) :
    (a - s * y) * below q y ≤ max (a - s * y) 0 := by
  unfold below
  split
  · rw [mul_one]
    exact le_max_left _ _
  · rw [mul_zero]
    exact le_max_right _ _

theorem hinge_contact (s q y : ℝ) (hs : 0 ≤ s) :
    max (s * q - s * y) 0 = (s * q - s * y) * below q y := by
  by_cases h : y ≤ q
  · have hm : 0 ≤ s * q - s * y :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hs)
    simp [below, h, max_eq_left hm]
  · have hm : s * q - s * y ≤ 0 :=
      sub_nonpos.mpr (mul_le_mul_of_nonneg_left (lt_of_not_ge h).le hs)
    simp [below, h, max_eq_right hm]

section Tilt

variable {X : Type*}

def tilt (A z : X → ℝ) (t : ℝ) (x : X) : ℝ := A x + t * z x

def mix (a : ℝ) (A B : X → ℝ) (x : X) : ℝ :=
  a * A x + (1 - a) * B x

/-- A pair of optimality inequalities bounds the change of the difference
of two objective values. -/
theorem tilt_cross_bound {A B z : X → ℝ} {s t : ℝ} {x y : X}
    (hBx : Optimal (tilt B z s) x) (hAy : Optimal (tilt A z t) y) :
    B x - A x - (B y - A y) ≤ (t - s) * (z x - z y) := by
  have h₁ := hBx y
  have h₂ := hAy x
  unfold tilt at h₁ h₂
  linarith only [h₁, h₂]

/-- Repeated bisection sharpens the bound by an arbitrarily large factor.
The choices of common minimizers need no regularity. -/
theorem tilt_estimate {A B z : X → ℝ}
    (common : ∀ t : ℝ, 0 ≤ t → ∃ x, Optimal (tilt A z t) x ∧
      Optimal (tilt B z t) x)
    (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {x y : X}
    (hAx : Optimal (tilt A z s) x) (hBx : Optimal (tilt B z s) x)
    (hAy : Optimal (tilt A z t) y) (hBy : Optimal (tilt B z t) y) :
    ((n : ℝ) + 1) * (B x - A x - (B y - A y)) ≤
      (t - s) * (z x - z y) := by
  induction n generalizing s t x y with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, one_mul] using tilt_cross_bound hBx hAy
  | succ n ih =>
    have hm : 0 ≤ (s + t) / 2 := by linarith only [hs, hst]
    obtain ⟨w, hAw, hBw⟩ := common _ hm
    have hl := ih (s := s) (t := (s + t) / 2) (x := x) (y := w)
      hs (by linarith only [hst]) hAx hBx hAw hBw
    have hr := ih (s := (s + t) / 2) (t := t) (x := w) (y := y)
      hm (by linarith only [hst]) hAw hBw hAy hBy
    rw [Nat.cast_succ]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases hd : 0 ≤ B x - A x - (B y - A y)
    · have he := mul_nonneg hn hd
      linarith only [hl, hr, he]
    · have he := mul_nonpos_of_nonneg_of_nonpos
        (add_nonneg hn zero_le_one) (lt_of_not_ge hd).le
      linarith only [tilt_cross_bound hBx hAy, he]

/-- A common minimizer at every nonnegative tilt implies a uniform lower
bound on B minus A at every minimizer of the tilted A. -/
theorem tilt_compare {A B z : X → ℝ}
    (common : ∀ t : ℝ, 0 ≤ t → ∃ x, Optimal (tilt A z t) x ∧
      Optimal (tilt B z t) x)
    {t : ℝ} (ht : 0 ≤ t) {x v : X}
    (hAx : Optimal (tilt A z 0) x) (hBx : Optimal (tilt B z 0) x)
    (hAv : Optimal (tilt A z t) v) : B x - A x ≤ B v - A v := by
  obtain ⟨y, hAy, hBy⟩ := common t ht
  have hxy : B x - A x ≤ B y - A y := by
    by_contra h
    have hd : 0 < B x - A x - (B y - A y) := sub_pos.mpr (lt_of_not_ge h)
    obtain ⟨n, hn⟩ := exists_nat_gt
      (((t - 0) * (z x - z y)) / (B x - A x - (B y - A y)))
    have hu := (div_lt_iff₀ hd).mp hn
    have hb := tilt_estimate common n (s := 0) (t := t) le_rfl ht hAx hBx hAy hBy
    linarith only [hu, hb, hd]
  have ha := hAv y
  have hb := hBy v
  unfold tilt at ha hb
  linarith only [hxy, ha, hb]

/-- Three pairs of common minimizers and a cancellation identity are
incompatible with an unbounded-below tilt on a finite-valued domain. -/
theorem tilt_obstruction {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {A B C D z : X → ℝ}
    (unbounded : ∀ b : ℝ, ∃ x, z x < b)
    (cancel : ∀ x, a * (B x - A x) + (1 - a) * (D x - C x) = (1 - a) * z x)
    (low : ∀ t : ℝ, 0 ≤ t → ∃ u, Optimal (tilt A z t) u ∧ Optimal (tilt B z t) u)
    (middle : ∀ t : ℝ, 0 ≤ t → ∃ v, Optimal (tilt A z t) v ∧ Optimal (tilt C z t) v)
    (high : ∀ t : ℝ, 0 ≤ t → ∃ w, Optimal (tilt C z t) w ∧ Optimal (tilt D z t) w) :
    False := by
  obtain ⟨u, huA, huB⟩ := low 0 le_rfl
  obtain ⟨w, hwC, hwD⟩ := high 0 le_rfl
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  let K := (a * (B u - A u) + (1 - a) * (D w - C w)) / (1 - a)
  obtain ⟨x, hx⟩ := unbounded (K - 1)
  let t := max 0 (A x - A u + 1)
  have ht : 0 ≤ t := le_max_left _ _
  obtain ⟨v, hvA, hvC⟩ := middle t ht
  have hp := tilt_compare low ht huA huB hvA
  have hq := tilt_compare high ht hwC hwD hvC
  have hv : K ≤ z v := by
    unfold K
    apply (div_le_iff₀ hb).mpr
    rw [mul_comm (z v), ← cancel v]
    exact add_le_add (mul_le_mul_of_nonneg_left hp ha.le)
      (mul_le_mul_of_nonneg_left hq hb.le)
  have hxv : 1 ≤ z v - z x := by linarith only [hx, hv]
  have htv := mul_le_mul_of_nonneg_left hxv ht
  have hu := huA v
  have hopt := hvA x
  unfold tilt at hu hopt
  have ht' : A x - A u + 1 ≤ t := le_max_right _ _
  linarith only [hu, hopt, htv, ht']

/-- The four auxiliary risks in the lower-bound argument. Here z includes
its positive factor α, so the corrections are z and 2z. -/
theorem four_bump_obstruction {α : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (F₀ F₁ F₂ F₃ z : X → ℝ)
    (unbounded : ∀ b : ℝ, ∃ x, z x < b)
    (low : ∀ t : ℝ, 0 ≤ t → ∃ u,
      Optimal (tilt (mix α F₀ F₂) z t) u ∧
      Optimal (tilt (mix α F₀ F₁) z t) u)
    (middle : ∀ t : ℝ, 0 ≤ t → ∃ v,
      Optimal (tilt (mix α F₀ F₂) z t) v ∧
      Optimal (tilt (tilt (mix α F₁ F₃) z 1) z t) v)
    (high : ∀ t : ℝ, 0 ≤ t → ∃ w,
      Optimal (tilt (tilt (mix α F₁ F₃) z 1) z t) w ∧
      Optimal (tilt (tilt (mix α F₂ F₃) z 2) z t) w) : False := by
  refine tilt_obstruction ha ha1 unbounded ?_ low middle high
  intro x
  unfold tilt mix
  ring

end Tilt

end CVaR



namespace CVaR

open Filter
open scoped Topology

/-- Auxiliary probability densities may vanish on intervals. -/
structure IsAux (p : ℝ → ℝ) : Prop where
  cont : Continuous p
  nonneg : ∀ y : ℝ, 0 ≤ p y
  integrable : Integrable p
  mass : (∫ y : ℝ, p y) = 1
  moment : Integrable (fun y : ℝ => p y * |y|)

theorem IsLaw.aux {p : ℝ → ℝ} (hp : IsLaw p) : IsAux p :=
  ⟨hp.cont, fun y => (hp.pos y).le, hp.integrable, hp.mass, hp.moment⟩

section Mixtures

variable {p r : ℝ → ℝ}

theorem integrable_mix (a : ℝ) (hp : Integrable p) (hr : Integrable r) :
    Integrable (mix a p r) :=
  (hp.const_mul a).add (hr.const_mul (1 - a))

theorem integral_mix (a : ℝ) (hp : Integrable p) (hr : Integrable r) :
    (∫ y : ℝ, mix a p r y) = a * (∫ y : ℝ, p y) + (1 - a) * (∫ y : ℝ, r y) := by
  unfold mix
  rw [integral_add (hp.const_mul a) (hr.const_mul (1 - a)),
    integral_const_mul, integral_const_mul]

theorem mix_mul (p r f : ℝ → ℝ) (a : ℝ) :
    (fun y => mix a p r y * f y) =
      mix a (fun y => p y * f y) (fun y => r y * f y) := by
  funext y
  unfold mix
  ring

theorem IsLaw.mix_aux (hp : IsLaw p) (hr : IsAux r) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) : IsLaw (mix a p r) where
  cont := by
    unfold mix
    exact (continuous_const.mul hp.cont).add (continuous_const.mul hr.cont)
  pos y := add_pos_of_pos_of_nonneg (mul_pos ha (hp.pos y))
    (mul_nonneg (sub_nonneg.mpr ha1) (hr.nonneg y))
  integrable := integrable_mix a hp.integrable hr.integrable
  mass := by
    rw [integral_mix a hp.integrable hr.integrable, hp.mass, hr.mass]
    ring
  moment := by
    rw [mix_mul p r (fun y => |y|) a]
    exact integrable_mix a hp.moment hr.moment

theorem risk_mix {X : Type*} (a : ℝ) (L : X → ℝ → ℝ) (u : X)
    (hp : Integrable (fun y : ℝ => p y * L u y))
    (hr : Integrable (fun y : ℝ => r y * L u y)) :
    risk (mix a p r) L u = a * risk p L u + (1 - a) * risk r L u := by
  unfold risk
  rw [mix_mul p r (L u) a]
  exact integral_mix a hp hr

variable {α : ℝ} {d : ℕ} {L : Report d → ℝ → ℝ} {ψ : Report d → ℝ}

/-- Finiteness on the rich class implies finiteness on auxiliary laws.
The argument uses the identity r = 2 ((p+r)/2) - p. -/
theorem Elicits.aux_finite (he : Elicits α L ψ) (hp : IsLaw p)
    (hr : IsAux r) (u : Report d) :
    Integrable (fun y : ℝ => r y * L u y) := by
  have hm : IsLaw (mix (1 / 2) p r) := hp.mix_aux hr (by norm_num) (by norm_num)
  have hf := he.finite _ hm u
  refine ((hf.const_mul 2).sub (he.finite p hp u)).congr ?_
  apply Eventually.of_forall
  intro y
  change 2 * (mix (1 / 2) p r y * L u y) - p y * L u y = r y * L u y
  unfold mix
  ring

theorem Elicits.optimal_mix (he : Elicits α L ψ) (hp : IsLaw p) (hr : IsLaw r)
    {u : Report d} (hpu : Optimal (risk p L) u) (hru : Optimal (risk r L) u)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : Optimal (risk (mix a p r) L) u := by
  intro v
  rw [risk_mix a L u (he.finite p hp u) (he.finite r hr u),
    risk_mix a L v (he.finite p hp v) (he.finite r hr v)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hpu v) ha)
    (mul_le_mul_of_nonneg_left (hru v) (sub_nonneg.mpr ha1))

end Mixtures

section Threshold

variable {p : ℝ → ℝ}

def cdf (p : ℝ → ℝ) (q : ℝ) : ℝ := ∫ y : ℝ, p y * below q y

def tailMoment (p : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ y : ℝ, p y * y * below q y

def hingeRisk (p : ℝ → ℝ) (a s : ℝ) : ℝ :=
  ∫ y : ℝ, p y * max (a - s * y) 0

def scaled (α s a y : ℝ) : ℝ := max (a - s * y) 0 / α - a

theorem scaled_one (α : ℝ) : scaled α 1 = threshold α := by
  funext a y
  simp [scaled, threshold]

theorem integrable_below {f : ℝ → ℝ} (hf : Integrable f) (q : ℝ) :
    Integrable (fun y : ℝ => f y * below q y) := by
  have he : (fun y : ℝ => f y * below q y) = (Set.Iic q).indicator f := by
    funext y
    by_cases h : y ≤ q <;> simp [below, Set.indicator, h]
  rw [he]
  exact hf.indicator measurableSet_Iic

theorem IsAux.signed_moment (hp : IsAux p) :
    Integrable (fun y : ℝ => p y * y) := by
  refine hp.moment.mono' (hp.cont.mul continuous_id).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro y
  simp [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg y)]

theorem IsAux.hinge_integrable (hp : IsAux p) (a s : ℝ) :
    Integrable (fun y : ℝ => p y * max (a - s * y) 0) := by
  have hi : Integrable (fun y : ℝ => p y * (a - s * y)) := by
    refine ((hp.integrable.mul_const a).sub (hp.signed_moment.const_mul s)).congr ?_
    apply Eventually.of_forall
    intro y
    change p y * a - s * (p y * y) = p y * (a - s * y)
    ring
  have hc : Continuous (fun y : ℝ => p y * max (a - s * y) 0) :=
    hp.cont.mul ((continuous_const.sub (continuous_const.mul continuous_id)).max
      continuous_const)
  refine hi.norm.mono' hc.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro y
  change ‖p y * max (a - s * y) 0‖ ≤ ‖p y * (a - s * y)‖
  rcases le_total 0 (a - s * y) with h | h
  · simp only [max_eq_left h, le_refl]
  · rw [max_eq_right h, mul_zero, norm_zero]
    exact norm_nonneg _

theorem weighted_scaled (p : ℝ → ℝ) (α s a : ℝ) :
    (fun y => p y * scaled α s a y) =
      (fun y => α⁻¹ * (p y * max (a - s * y) 0) - a * p y) := by
  funext y
  unfold scaled
  rw [div_eq_mul_inv]
  ring

theorem IsAux.scaled_integrable (hp : IsAux p) (α s a : ℝ) :
    Integrable (fun y : ℝ => p y * scaled α s a y) := by
  rw [weighted_scaled]
  exact ((hp.hinge_integrable a s).const_mul α⁻¹).sub (hp.integrable.const_mul a)

theorem IsAux.threshold_integrable (hp : IsAux p) (α a : ℝ) :
    Integrable (fun y : ℝ => p y * threshold α a y) := by
  rw [← scaled_one α]
  exact hp.scaled_integrable α 1 a

theorem IsAux.risk_scaled (hp : IsAux p) (α s a : ℝ) :
    risk p (scaled α s) a = hingeRisk p a s / α - a := by
  unfold risk
  rw [weighted_scaled, integral_sub ((hp.hinge_integrable a s).const_mul α⁻¹)
    (hp.integrable.const_mul a), integral_const_mul, integral_const_mul, hp.mass,
    mul_one, div_eq_mul_inv, mul_comm α⁻¹]
  rfl

theorem IsAux.risk_threshold (hp : IsAux p) (α a : ℝ) :
    risk p (threshold α) a = hingeRisk p a 1 / α - a := by
  rw [← scaled_one α, hp.risk_scaled]

/-- Integrating the affine lower bound on the hinge over a fixed lower tail. -/
theorem IsAux.cut_data (hp : IsAux p) (q a s : ℝ) :
    Integrable (fun y : ℝ => p y * ((a - s * y) * below q y)) ∧
    (∫ y : ℝ, p y * ((a - s * y) * below q y)) =
      a * cdf p q - s * tailMoment p q := by
  have he : (fun y : ℝ => p y * ((a - s * y) * below q y)) =
      (fun y : ℝ => a * (p y * below q y) - s * (p y * y * below q y)) := by
    funext y
    ring
  have ha := (integrable_below hp.integrable q).const_mul a
  have hs := (integrable_below hp.signed_moment q).const_mul s
  rw [he]
  refine ⟨ha.sub hs, ?_⟩
  unfold cdf tailMoment
  rw [integral_sub ha hs, integral_const_mul, integral_const_mul]

theorem IsAux.hinge_bound (hp : IsAux p) (q a s : ℝ) :
    a * cdf p q - s * tailMoment p q ≤ hingeRisk p a s := by
  rw [← (hp.cut_data q a s).2]
  apply integral_mono (hp.cut_data q a s).1 (hp.hinge_integrable a s)
  intro y
  exact mul_le_mul_of_nonneg_left (hinge_lower a s q y) (hp.nonneg y)

theorem IsAux.hinge_eq (hp : IsAux p) (q : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    hingeRisk p (s * q) s = s * q * cdf p q - s * tailMoment p q := by
  have he : (fun y : ℝ => p y * max (s * q - s * y) 0) =
      (fun y : ℝ => p y * ((s * q - s * y) * below q y)) := by
    funext y
    rw [hinge_contact s q y hs]
  unfold hingeRisk
  rw [he]
  exact (hp.cut_data q (s * q) s).2

variable {α q : ℝ}

/-- The bound is valid even for negative scales. -/
theorem IsAux.scaled_lower (hp : IsAux p) (ha : 0 < α) (hq : cdf p q = α)
    (s a : ℝ) : s * (-tailMoment p q / α) ≤ risk p (scaled α s) a := by
  have h := hp.hinge_bound q a s
  rw [hq] at h
  rw [hp.risk_scaled, le_sub_iff_add_le, le_div_iff₀ ha, add_mul,
    mul_assoc s (-tailMoment p q / α) α, div_mul_cancel₀ _ ha.ne']
  linarith only [h]

theorem IsAux.scaled_at (hp : IsAux p) (ha : 0 < α) (hq : cdf p q = α)
    {s : ℝ} (hs : 0 ≤ s) :
    risk p (scaled α s) (s * q) = s * (-tailMoment p q / α) := by
  rw [hp.risk_scaled, hp.hinge_eq q hs, hq, sub_eq_iff_eq_add,
    div_eq_iff ha.ne', add_mul, mul_assoc s (-tailMoment p q / α) α,
    div_mul_cancel₀ _ ha.ne']
  ring

theorem IsAux.threshold_optimal (hp : IsAux p) (ha : 0 < α) (hq : cdf p q = α) :
    Optimal (risk p (threshold α)) q := by
  intro r
  simpa only [scaled_one, one_mul] using
    ((hp.scaled_at ha hq (s := 1) zero_le_one).le.trans (hp.scaled_lower ha hq 1 r))

theorem target_of_optimal (h : Optimal (risk p (threshold α)) q) :
    target α p = risk p (threshold α) q := by
  unfold target
  refine le_antisymm (ciInf_le ?_ q) (le_ciInf h)
  refine ⟨risk p (threshold α) q, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact h r

theorem IsAux.target_eq (hp : IsAux p) (ha : 0 < α) (hq : cdf p q = α) :
    target α p = -tailMoment p q / α := by
  rw [target_of_optimal (hp.threshold_optimal ha hq)]
  simpa only [scaled_one, one_mul] using hp.scaled_at ha hq (s := 1) zero_le_one

theorem IsAux.target_le (hp : IsAux p) (ha : 0 < α) (hq : cdf p q = α) (r : ℝ) :
    target α p ≤ risk p (threshold α) r := by
  rw [target_of_optimal (hp.threshold_optimal ha hq)]
  exact hp.threshold_optimal ha hq r

/-- A comparison of two threshold risks yields a one-sided secant inequality. -/
theorem IsAux.threshold_secant (hp : IsAux p) (ha : 0 < α) {a r : ℝ}
    (h : risk p (threshold α) a ≤ risk p (threshold α) r) :
    (a - r) * (cdf p r - α) ≤ 0 := by
  rw [hp.risk_threshold, hp.risk_threshold] at h
  have h₁ := hp.hinge_bound r a 1
  have h₂ := hp.hinge_eq r (s := 1) zero_le_one
  simp only [one_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h ha.le
  simp only [sub_mul, div_mul_cancel₀ _ ha.ne'] at h₃
  linarith only [h₁, h₂, h₃]

end Threshold

section Quantiles

variable {p : ℝ → ℝ}

/-- Dominated convergence for the lower-tail mass at an arbitrary real filter. -/
theorem IsAux.cdf_tendsto (hp : IsAux p) {l : Filter ℝ} [l.IsCountablyGenerated]
    {f : ℝ → ℝ}
    (hl : ∀ᵐ y : ℝ ∂volume, Tendsto (fun r : ℝ => p y * below r y) l (𝓝 (f y))) :
    Tendsto (cdf p) l (𝓝 (∫ y : ℝ, f y)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun r y : ℝ => p y * below r y) (f := f) p ?_ ?_ hp.integrable hl
  · exact Eventually.of_forall fun r => (integrable_below hp.integrable r).aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun y => ?_
    by_cases h : y ≤ r
    · simp [below, h, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg y)]
    · simp [below, h, hp.nonneg y]

theorem IsAux.cdf_continuous (hp : IsAux p) : Continuous (cdf p) := by
  rw [continuous_iff_continuousAt]
  intro q
  change Tendsto (cdf p) (𝓝 q) (𝓝 (∫ y : ℝ, p y * below q y))
  apply hp.cdf_tendsto (f := fun y => p y * below q y)
  have hne : ∀ᵐ y : ℝ ∂volume, y ≠ q := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with y hy
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hy with h | h
  · filter_upwards [eventually_gt_nhds h] with r hr
    simp [below, h.le, hr.le]
  · filter_upwards [eventually_lt_nhds h] with r hr
    simp [below, not_le.mpr h, not_le.mpr hr]

theorem IsAux.cdf_atBot (hp : IsAux p) : Tendsto (cdf p) atBot (𝓝 0) := by
  have h : Tendsto (cdf p) atBot (𝓝 (∫ _y : ℝ, (0 : ℝ))) := by
    apply hp.cdf_tendsto (f := fun _ => 0)
    apply Eventually.of_forall
    intro y
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot y] with r hr
    simp [below, not_le.mpr hr]
  simpa only [integral_zero] using h

theorem IsAux.cdf_atTop (hp : IsAux p) : Tendsto (cdf p) atTop (𝓝 1) := by
  have h : Tendsto (cdf p) atTop (𝓝 (∫ y : ℝ, p y)) := by
    apply hp.cdf_tendsto (f := p)
    apply Eventually.of_forall
    intro y
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop y] with r hr
    simp [below, hr]
  rwa [hp.mass] at h

theorem IsLaw.cdf_strictMono (hp : IsLaw p) : StrictMono (cdf p) := by
  intro a b hab
  let f : ℝ → ℝ := fun y => p y * below b y - p y * below a y
  have hf : Integrable f := (integrable_below hp.integrable b).sub
    (integrable_below hp.integrable a)
  have hn : 0 ≤ f := by
    intro y
    change 0 ≤ p y * below b y - p y * below a y
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_left _ (hp.pos y).le
    by_cases h : y ≤ a
    · simp [below, h, h.trans hab.le]
    · by_cases h' : y ≤ b <;> simp [below, h, h']
  have hs : Set.Ioo a b ⊆ Function.support f := by
    intro y hy
    change f y ≠ 0
    simp [f, below, hy.2.le, not_le.mpr hy.1, (hp.pos y).ne']
  have hv : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hi : 0 < ∫ y : ℝ, f y :=
    (integral_pos_iff_support_of_nonneg hn hf).mpr (hv.trans_le (measure_mono hs))
  unfold f at hi
  rw [integral_sub (integrable_below hp.integrable b)
    (integrable_below hp.integrable a)] at hi
  exact sub_pos.mp hi

theorem IsLaw.exists_quantile (hp : IsLaw p) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ q : ℝ, cdf p q = α := by
  obtain ⟨a, ha'⟩ := (hp.aux.cdf_atBot.eventually (eventually_lt_nhds ha)).exists
  obtain ⟨b, hb'⟩ := (hp.aux.cdf_atTop.eventually (eventually_gt_nhds ha1)).exists
  have hab : a ≤ b := by
    by_contra h
    exact (not_lt_of_ge (hp.cdf_strictMono (lt_of_not_ge h)).le) (ha'.trans hb')
  obtain ⟨q, _, hq⟩ := intermediate_value_Icc hab hp.aux.cdf_continuous.continuousOn
    (show α ∈ Set.Icc (cdf p a) (cdf p b) from ⟨ha'.le, hb'.le⟩)
  exact ⟨q, hq⟩

/-- A distinct minimizing threshold would violate the secant inequality
at the midpoint between it and the quantile. -/
theorem IsLaw.optimal_threshold_eq (hp : IsLaw p) {α q r : ℝ}
    (ha : 0 < α) (hq : cdf p q = α) (hr : Optimal (risk p (threshold α)) r) :
    r = q := by
  rcases lt_trichotomy r q with h | h | h
  · let b := (r + q) / 2
    have hrb : r < b := by unfold b; linarith only [h]
    have hbq : b < q := by unfold b; linarith only [h]
    have hc : cdf p b < α := by rw [← hq]; exact hp.cdf_strictMono hbq
    exact False.elim ((not_lt_of_ge (hp.aux.threshold_secant ha (hr b)))
      (mul_pos_of_neg_of_neg (sub_neg.mpr hrb) (sub_neg.mpr hc)))
  · exact h
  · let b := (r + q) / 2
    have hqb : q < b := by unfold b; linarith only [h]
    have hbr : b < r := by unfold b; linarith only [h]
    have hc : α < cdf p b := by rw [← hq]; exact hp.cdf_strictMono hqb
    exact False.elim ((not_lt_of_ge (hp.aux.threshold_secant ha (hr b)))
      (mul_pos (sub_pos.mpr hbr) (sub_pos.mpr hc)))

/-- Sharing a surrogate optimizer fixes both lower-tail coordinates.
Only exact decoding at attained optima is used. -/
theorem Elicits.shared_report {α : ℝ} {d : ℕ} {L : Report d → ℝ → ℝ}
    {ψ : Report d → ℝ} (he : Elicits α L ψ) (ha : 0 < α) (ha1 : α < 1)
    {r : ℝ → ℝ} (hp : IsLaw p) (hr : IsLaw r) {u : Report d}
    (hpu : Optimal (risk p L) u) (hru : Optimal (risk r L) u)
    {q : ℝ} (hq : cdf p q = α) :
    cdf r q = α ∧ tailMoment r q = -α * target α p := by
  let m := mix (1 / 2) p r
  have hm : IsLaw m := hp.mix_aux hr.aux (by norm_num) (by norm_num)
  have hmu : Optimal (risk m L) u :=
    he.optimal_mix hp hr hpu hru (by norm_num) (by norm_num)
  have htr : target α r = target α p :=
    (he.decode r hr u hru).symm.trans (he.decode p hp u hpu)
  have htm : target α m = target α p :=
    (he.decode m hm u hmu).symm.trans (he.decode p hp u hpu)
  obtain ⟨k, hk⟩ := hm.exists_quantile ha ha1
  obtain ⟨j, hj⟩ := hr.exists_quantile ha ha1
  have hval : (1 / 2 : ℝ) * risk p (threshold α) k +
      (1 - 1 / 2) * risk r (threshold α) k = target α p := by
    rw [← risk_mix (1 / 2) (threshold α) k (hp.aux.threshold_integrable α k)
      (hr.aux.threshold_integrable α k)]
    exact (target_of_optimal (hm.aux.threshold_optimal ha hk)).symm.trans htm
  have hlp := hp.aux.target_le ha hq k
  have hlr := hr.aux.target_le ha hj k
  have heqp : risk p (threshold α) k = target α p := by
    linarith only [hlp, hlr, htr, hval]
  have heqr : risk r (threshold α) k = target α r := by
    linarith only [hlp, hlr, htr, hval]
  have hokp : Optimal (risk p (threshold α)) k :=
    fun a => heqp.le.trans (hp.aux.target_le ha hq a)
  have hokr : Optimal (risk r (threshold α)) k :=
    fun a => heqr.le.trans (hr.aux.target_le ha hj a)
  have hkp := hp.optimal_threshold_eq ha hq hokp
  have hkj := hr.optimal_threshold_eq ha hj hokr
  have hrq : cdf r q = α := by rw [← hkp, hkj, hj]
  have e := hr.aux.target_eq ha hrq
  rw [htr] at e
  have hmul := (eq_div_iff ha.ne').mp e
  exact ⟨hrq, by linarith only [hmul]⟩

end Quantiles

section ThreeReports

/-- The quadratic regularizer for the scale and centering coordinates. -/
def quadratic (s c : ℝ) : ℝ := (s - 1) ^ 2 / 2 + c ^ 2 / 2

def threeLoss (α : ℝ) (u : Report 3) (y : ℝ) : ℝ :=
  scaled α (u 1) (u 0) y + quadratic (u 1) (u 2) -
    (u 1 + u 2) * threshold α 0 y

def threeLink (u : Report 3) : ℝ := 1 + u 2 - u 1

theorem threeLoss_continuous (α : ℝ) :
    Continuous (fun w : Report 3 × ℝ => threeLoss α w.1 w.2) := by
  simp only [threeLoss, scaled, quadratic, threshold, div_eq_mul_inv]
  fun_prop

theorem square_combo (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  calc
    _ ≤ (a * x + b * y) ^ 2 + a * b * (x - y) ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    _ = (a + b) * (a * x ^ 2 + b * y ^ 2) := by ring
    _ = _ := by rw [hab, one_mul]

theorem threeLoss_convex {α : ℝ} (hα : 0 < α) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun u : Report 3 => threeLoss α u y) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  have hh : max (a * u 0 + b * v 0 - (a * u 1 + b * v 1) * y) 0 ≤
      a * max (u 0 - u 1 * y) 0 + b * max (v 0 - v 1 * y) 0 := by
    apply max_le
    · linarith only [mul_le_mul_of_nonneg_left (le_max_left (u 0 - u 1 * y) 0) ha,
        mul_le_mul_of_nonneg_left (le_max_left (v 0 - v 1 * y) 0) hb]
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _))
        (mul_nonneg hb (le_max_right _ _))
  have hs : (a * u 1 + b * v 1 - 1) ^ 2 ≤
      a * (u 1 - 1) ^ 2 + b * (v 1 - 1) ^ 2 := by
    have h : a * u 1 + b * v 1 - 1 = a * (u 1 - 1) + b * (v 1 - 1) := by
      linarith only [hab]
    rw [h]
    exact square_combo _ _ _ _ ha hb hab
  have hc := square_combo (u 2) (v 2) a b ha hb hab
  have hg := mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hα.le)
  change threeLoss α (a • u + b • v) y ≤ a * threeLoss α u y + b * threeLoss α v y
  simp only [threeLoss, scaled, quadratic, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    div_eq_mul_inv _ α]
  linarith only [hg, hs, hc]

theorem threeRisk_data {p : ℝ → ℝ} (hp : IsLaw p) (α : ℝ) (u : Report 3) :
    Integrable (fun y : ℝ => p y * threeLoss α u y) ∧
    risk p (threeLoss α) u = risk p (scaled α (u 1)) (u 0) +
      quadratic (u 1) (u 2) - (u 1 + u 2) * risk p (threshold α) 0 := by
  have he : (fun y : ℝ => p y * threeLoss α u y) =
      (fun y : ℝ => p y * scaled α (u 1) (u 0) y + quadratic (u 1) (u 2) * p y -
        (u 1 + u 2) * (p y * threshold α 0 y)) := by
    funext y
    unfold threeLoss
    ring
  have hs := hp.aux.scaled_integrable α (u 1) (u 0)
  have hq := hp.integrable.const_mul (quadratic (u 1) (u 2))
  have hc := (hp.aux.threshold_integrable α 0).const_mul (u 1 + u 2)
  have hsum : Integrable (fun y : ℝ => p y * scaled α (u 1) (u 0) y +
      quadratic (u 1) (u 2) * p y) := hs.add hq
  unfold risk
  rw [he]
  refine ⟨hsum.sub hc, ?_⟩
  rw [integral_sub hsum hc, integral_add hs hq, integral_const_mul,
    integral_const_mul, hp.mass, mul_one]

/-- A single report attains a risk low enough to bound the squared decoding
error of every competitor, including competitors with negative scale. -/
theorem threeLoss_excess {p : ℝ → ℝ} (hp : IsLaw p) {α q : ℝ}
    (ha : 0 < α) (hq : cdf p q = α) :
    ∃ u : Report 3, ∀ v : Report 3,
      risk p (threeLoss α) u + (threeLink v - target α p) ^ 2 / 4 ≤
        risk p (threeLoss α) v := by
  let t := target α p
  let μ := risk p (threshold α) 0
  let s := 1 + μ - t
  have hm : t ≤ μ := hp.aux.target_le ha hq 0
  have hs : 0 ≤ s := by unfold s; linarith only [hm]
  let u : Report 3 := fun i => if i.val = 0 then s * q else if i.val = 1 then s else μ
  have h0 : u 0 = s * q := rfl
  have h1 : u 1 = s := rfl
  have h2 : u 2 = μ := rfl
  have hu : risk p (scaled α s) (s * q) = s * t := by
    unfold t
    rw [hp.aux.target_eq ha hq]
    exact hp.aux.scaled_at ha hq hs
  refine ⟨u, ?_⟩
  intro v
  have hv : v 1 * t ≤ risk p (scaled α (v 1)) (v 0) := by
    unfold t
    rw [hp.aux.target_eq ha hq]
    exact hp.aux.scaled_lower ha hq (v 1) (v 0)
  rw [(threeRisk_data hp α u).2, (threeRisk_data hp α v).2, h0, h1, h2, hu]
  change s * t + quadratic s μ - (s + μ) * μ + (threeLink v - t) ^ 2 / 4 ≤
    risk p (scaled α (v 1)) (v 0) + quadratic (v 1) (v 2) - (v 1 + v 2) * μ
  unfold quadratic threeLink
  have hsq := sq_nonneg (v 1 - s + (v 2 - μ))
  dsimp only [s] at hsq ⊢
  linarith only [hsq, hv]

theorem threeLoss_open (α y r : ℝ) :
    IsOpen {u : Report 3 | r < threeLoss α u y} := by
  have hpair : Continuous (fun u : Report 3 => (u, y)) := by fun_prop
  have hc := (threeLoss_continuous α).comp hpair
  have hr : Continuous (fun _ : Report 3 => r) := continuous_const
  exact isOpen_lt hr hc

set_option maxHeartbeats 600000 in
/-- The explicit three-coordinate loss satisfies all the economic primitives. -/
theorem three_elicits {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    Elicits α (threeLoss α) threeLink := by
  have main (p : ℝ → ℝ) (hp : IsLaw p) : ∃ u : Report 3, ∀ v : Report 3,
      risk p (threeLoss α) u + (threeLink v - target α p) ^ 2 / 4 ≤
        risk p (threeLoss α) v := by
    obtain ⟨q, hq⟩ := hp.exists_quantile ha ha1
    exact threeLoss_excess hp ha hq
  refine ⟨(threeLoss_continuous α).measurable, threeLoss_convex ha,
    threeLoss_open α, ?_, ?_, ?_⟩
  · exact fun p hp u => (threeRisk_data hp α u).1
  · intro p hp
    obtain ⟨u, hu⟩ := main p hp
    refine ⟨u, fun v => ?_⟩
    linarith only [hu v, sq_nonneg (threeLink v - target α p)]
  · intro p hp v hv
    obtain ⟨u, hu⟩ := main p hp
    by_contra hn
    have hsq : 0 < (threeLink v - target α p) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    linarith only [hu v, hv u, hsq]

end ThreeReports

end CVaR



namespace CVaR

open Filter
open scoped Topology

section Richness

variable {p r : ℝ → ℝ}

theorem IsAux.mix_aux (hp : IsAux p) (hr : IsAux r) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) : IsAux (mix a p r) where
  cont := by
    unfold mix
    exact (continuous_const.mul hp.cont).add (continuous_const.mul hr.cont)
  nonneg y := add_nonneg (mul_nonneg ha (hp.nonneg y))
    (mul_nonneg (sub_nonneg.mpr ha1) (hr.nonneg y))
  integrable := integrable_mix a hp.integrable hr.integrable
  mass := by
    rw [integral_mix a hp.integrable hr.integrable, hp.mass, hr.mass]
    ring
  moment := by
    rw [mix_mul p r (fun y => |y|) a]
    exact integrable_mix a hp.moment hr.moment

theorem cdf_mix (hp : IsAux p) (hr : IsAux r) (a q : ℝ) :
    cdf (mix a p r) q = a * cdf p q + (1 - a) * cdf r q := by
  unfold cdf
  rw [mix_mul p r (below q) a]
  exact integral_mix a (integrable_below hp.integrable q) (integrable_below hr.integrable q)

theorem tailMoment_mix (hp : IsAux p) (hr : IsAux r) (a q : ℝ) :
    tailMoment (mix a p r) q = a * tailMoment p q + (1 - a) * tailMoment r q := by
  have h : (fun y => mix a p r y * y * below q y) =
      mix a (fun y => p y * y * below q y) (fun y => r y * y * below q y) := by
    funext y
    unfold mix
    ring
  unfold tailMoment
  rw [h]
  exact integral_mix a (integrable_below hp.signed_moment q)
    (integrable_below hr.signed_moment q)

def normalizeDensity (f : ℝ → ℝ) (y : ℝ) : ℝ := (∫ x : ℝ, f x)⁻¹ * f y

theorem normalizeDensity_data {f : ℝ → ℝ} (hc : Continuous f)
    (hn : ∀ y, 0 ≤ f y) (hi : Integrable f)
    (hm : Integrable (fun y : ℝ => f y * |y|)) {x : ℝ} (hx : 0 < f x) :
    IsAux (normalizeDensity f) ∧ 0 < ∫ y : ℝ, f y := by
  have ho : IsOpen {y : ℝ | 0 < f y} := isOpen_lt continuous_const hc
  have hs : {y : ℝ | 0 < f y} ⊆ Function.support f := by
    intro y hy
    exact ne_of_gt hy
  have hpos : 0 < ∫ y : ℝ, f y :=
    (integral_pos_iff_support_of_nonneg hn hi).mpr
      ((ho.measure_pos volume ⟨x, hx⟩).trans_le (measure_mono hs))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hpos⟩
  · exact continuous_const.mul hc
  · intro y
    exact mul_nonneg (inv_pos.mpr hpos).le (hn y)
  · exact hi.const_mul _
  · unfold normalizeDensity
    rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · unfold normalizeDensity
    simp only [mul_assoc]
    exact hm.const_mul _

open Real in
/-- A strictly positive reference density. The two exponential half-line
integrals control both its mass and its first absolute moment. -/
theorem reference_law : ∃ p : ℝ → ℝ, IsLaw p := by
  let g : ℝ → ℝ := fun y => Real.exp (-|y|)
  have hleft : IntegrableOn g (Set.Iic 0) := by
    refine (integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic
    intro y hy
    simp only [g, abs_of_nonpos (show y ≤ 0 from hy), neg_neg]
  have hright : IntegrableOn g (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi
    intro y hy
    simp only [g, abs_of_pos (show 0 < y from hy)]
  have hall : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact le_or_gt y 0
  have hg : Integrable g := by
    have hu := hleft.union hright
    rwa [hall, integrableOn_univ] at hu
  let f : ℝ → ℝ := fun y => g y / (1 + |y|)
  have hd (y : ℝ) : 0 < 1 + |y| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg y)
  have hf (y : ℝ) : 0 < f y := div_pos (Real.exp_pos _) (hd y)
  have hcg : Continuous g := by unfold g; fun_prop
  have hc : Continuous f := hcg.div (continuous_const.add continuous_id.abs)
    (fun y => (hd y).ne')
  have he (y : ℝ) : f y * (1 + |y|) = g y := div_mul_cancel₀ _ (hd y).ne'
  have hi : Integrable f := by
    refine hg.mono' hc.aestronglyMeasurable (Eventually.of_forall ?_)
    intro y
    rw [Real.norm_eq_abs, abs_of_pos (hf y)]
    linarith only [he y, mul_nonneg (hf y).le (abs_nonneg y)]
  have hm : Integrable (fun y : ℝ => f y * |y|) := by
    refine (hg.sub hi).congr (Eventually.of_forall ?_)
    intro y
    change g y - f y = f y * |y|
    linarith only [he y]
  obtain ⟨hp, hpos⟩ := normalizeDensity_data hc (fun y => (hf y).le) hi hm (hf 0)
  exact ⟨normalizeDensity f, hp.cont, fun y => mul_pos (inv_pos.mpr hpos) (hf y),
    hp.integrable, hp.mass, hp.moment⟩

/-- An auxiliary probability density of prescribed mean, concentrated in
an open interval about that mean. -/
structure Bump (p : ℝ → ℝ) (m δ : ℝ) : Prop where
  aux : IsAux p
  mean : (∫ y : ℝ, p y * y) = m
  inside : ∀ y : ℝ, p y ≠ 0 → |y - m| < δ

set_option maxHeartbeats 600000 in
theorem exists_bump (m : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℝ → ℝ, Bump p m δ := by
  let f : ℝ → ℝ := fun y => max (δ - |y - m|) 0
  have hc : Continuous f := by unfold f; fun_prop
  have hn (y : ℝ) : 0 ≤ f y := le_max_right _ _
  have hm : 0 < f m := by
    unfold f
    rw [sub_self, abs_zero, sub_zero, max_eq_left hδ.le]
    exact hδ
  have hinside (y : ℝ) (hy : f y ≠ 0) : |y - m| < δ := by
    by_contra h
    exact hy (max_eq_right (sub_nonpos.mpr (le_of_not_gt h)))
  have hcompact (g : ℝ → ℝ) (hz : ∀ y, f y = 0 → g y = 0) :
      HasCompactSupport g := by
    have hs : Function.support g ⊆ Set.Icc (m - δ) (m + δ) := by
      intro y hy
      change g y ≠ 0 at hy
      have hh := abs_lt.mp (hinside y (fun h => hy (hz y h)))
      exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
    change IsCompact (closure (Function.support g))
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)
  have hi : Integrable f := hc.integrable_of_hasCompactSupport
    (hcompact f (fun _ h => h))
  have hcm : Continuous (fun y : ℝ => f y * |y|) := hc.mul continuous_id.abs
  have hmi : Integrable (fun y : ℝ => f y * |y|) :=
    hcm.integrable_of_hasCompactSupport (hcompact _ (fun y h => by simp [h]))
  let p := normalizeDensity f
  have hp : IsAux p := (normalizeDensity_data hc hn hi hmi hm).1
  have hsym (y : ℝ) : p (2 * m - y) = p y := by
    have h : 2 * m - y - m = -(y - m) := by ring
    simp only [p, normalizeDensity, f, h, abs_neg]
  refine ⟨p, hp, ?_, ?_⟩
  · have he : (fun y : ℝ => p (2 * m - y) * (2 * m - y)) =
        (fun y : ℝ => 2 * m * p y - p y * y) := by
      funext y
      rw [hsym]
      ring
    have hr : (∫ y : ℝ, p (2 * m - y) * (2 * m - y)) = ∫ y : ℝ, p y * y :=
      integral_sub_left_eq_self (fun y : ℝ => p y * y) (volume : Measure ℝ) (2 * m)
    rw [he, integral_sub (hp.integrable.const_mul (2 * m)) hp.signed_moment,
      integral_const_mul, hp.mass] at hr
    linarith only [hr]
  · intro y hy
    apply hinside y
    intro h
    apply hy
    simp [p, normalizeDensity, h]

theorem Bump.low {m δ q : ℝ} (hp : Bump p m δ) (hq : m + δ ≤ q) :
    cdf p q = 1 ∧ tailMoment p q = m := by
  have h (y : ℝ) : p y * below q y = p y := by
    by_cases hy : p y = 0
    · simp [hy]
    have hle : y ≤ q := by linarith only [(abs_lt.mp (hp.inside y hy)).2, hq]
    simp [below, hle]
  have he : (fun y : ℝ => p y * y * below q y) = (fun y => p y * y) := by
    funext y
    rw [mul_right_comm, h]
  constructor
  · unfold cdf
    rw [funext h]
    exact hp.aux.mass
  · unfold tailMoment
    rw [he]
    exact hp.mean

theorem Bump.high {m δ q : ℝ} (hp : Bump p m δ) (hq : q ≤ m - δ) :
    cdf p q = 0 ∧ tailMoment p q = 0 := by
  have h (y : ℝ) : p y * below q y = 0 := by
    by_cases hy : p y = 0
    · simp [hy]
    have hlt : q < y := by linarith only [(abs_lt.mp (hp.inside y hy)).1, hq]
    simp [below, not_le.mpr hlt]
  have he : (fun y : ℝ => p y * y * below q y) = (fun _ : ℝ => (0 : ℝ)) := by
    funext y
    rw [mul_right_comm, h, zero_mul]
  constructor
  · unfold cdf
    rw [funext h, integral_zero]
  · unfold tailMoment
    rw [he, integral_zero]

/-- Two bumps realize any strictly feasible lower mass and signed moment. -/
theorem exists_aux_cut (q a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : b < a * q) :
    ∃ p : ℝ → ℝ, IsAux p ∧ cdf p q = a ∧ tailMoment p q = b := by
  have hm : b / a < q := (div_lt_iff₀ ha).mpr (by rwa [mul_comm q a])
  obtain ⟨p, hp⟩ := exists_bump (b / a) (sub_pos.mpr hm)
  obtain ⟨r, hr⟩ := exists_bump (q + 1) (show (0 : ℝ) < 1 from zero_lt_one)
  have hl := hp.low (q := q) (by linarith)
  have hu := hr.high (q := q) (by linarith)
  refine ⟨mix a p r, hp.aux.mix_aux hr.aux ha.le ha1.le, ?_, ?_⟩
  · rw [cdf_mix hp.aux hr.aux, hl.1, hu.1]
    ring
  · rw [tailMoment_mix hp.aux hr.aux, hl.2, hu.2, mul_comm a (b / a),
      div_mul_cancel₀ _ ha.ne', mul_zero, add_zero]

theorem positive_near_zero {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : ℝ), P x) :
    ∃ x : ℝ, 0 < x ∧ P x := by
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp
    (show {x : ℝ | P x} ∈ 𝓝 (0 : ℝ) from h)
  refine ⟨δ / 2, half_pos hδ, hs ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

theorem near_zero_lt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : f 0 < g 0) : ∀ᶠ x in 𝓝 (0 : ℝ), f x < g x :=
  (isOpen_lt hf hg).mem_nhds h

set_option maxHeartbeats 600000 in
/-- The reference law can be given a small positive weight while preserving
both specified lower-tail coordinates exactly. -/
theorem exists_law_cut (q a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : b < a * q) :
    ∃ p : ℝ → ℝ, IsLaw p ∧ cdf p q = a ∧ tailMoment p q = b := by
  obtain ⟨p, hp⟩ := reference_law
  let c := cdf p q
  let d := tailMoment p q
  have hsmall : ∀ᶠ e in 𝓝 (0 : ℝ), e < 1 ∧ 0 < a - e * c ∧
      a - e * c < 1 - e ∧ b - e * d < (a - e * c) * q := by
    refine (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).and ?_
    refine (near_zero_lt (f := fun _ => 0) (g := fun e => a - e * c)
      continuous_const (by fun_prop) (by simpa using ha)).and ?_
    refine (near_zero_lt (f := fun e => a - e * c) (g := fun e => 1 - e)
      (by fun_prop) (by fun_prop) (by simpa using ha1)).and ?_
    exact near_zero_lt (f := fun e => b - e * d) (g := fun e => (a - e * c) * q)
      (by fun_prop) (by fun_prop) (by simpa using hb)
  obtain ⟨e, he, he1, h0, h1, h2⟩ := positive_near_zero hsmall
  let a' := (a - e * c) / (1 - e)
  let b' := (b - e * d) / (1 - e)
  have hden := sub_pos.mpr he1
  have ea : (1 - e) * a' = a - e * c := by
    unfold a'
    rw [mul_comm, div_mul_cancel₀ _ hden.ne']
  have eb : (1 - e) * b' = b - e * d := by
    unfold b'
    rw [mul_comm, div_mul_cancel₀ _ hden.ne']
  have ha' : 0 < a' := div_pos h0 hden
  have ha1' : a' < 1 := (div_lt_iff₀ hden).mpr (by simpa using h1)
  have hb' : b' < a' * q := by
    by_contra hn
    have h := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hden.le
    rw [← mul_assoc, ea, eb] at h
    exact (not_le.mpr h2) h
  obtain ⟨r, hr, hrc, hrt⟩ := exists_aux_cut q a' b' ha' ha1' hb'
  refine ⟨mix e p r, hp.mix_aux hr he he1.le, ?_, ?_⟩
  · rw [cdf_mix hp.aux hr, hrc, ea]
    change e * c + (a - e * c) = a
    ring
  · rw [tailMoment_mix hp.aux hr, hrt, eb]
    change e * d + (b - e * d) = b
    ring

theorem exists_law_pair {α q t : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hq : 0 < q) (ht : 0 ≤ t) :
    ∃ p : ℝ → ℝ, IsLaw p ∧ cdf p q = α ∧ target α p = t := by
  have hn : -α * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht
  obtain ⟨p, hp, hc, hm⟩ := exists_law_cut q α (-α * t) ha ha1
    (hn.trans_lt (mul_pos ha hq))
  refine ⟨p, hp, hc, ?_⟩
  rw [hp.aux.target_eq ha hc, hm]
  apply (div_eq_iff ha.ne').mpr
  ring

/-- Three full-support laws with deviations (ε,0), (0,ε), (-ε,-ε)
in the coordinates (lower mass, negative lower moment). -/
structure CutTriangle (α q t ε : ℝ) (p r s : ℝ → ℝ) : Prop where
  pos : 0 < ε
  first : IsLaw p
  second : IsLaw r
  third : IsLaw s
  firstMass : cdf p q = α + ε
  firstMoment : tailMoment p q = -α * t
  secondMass : cdf r q = α
  secondMoment : tailMoment r q = -α * t - ε
  thirdMass : cdf s q = α - ε
  thirdMoment : tailMoment s q = -α * t + ε

theorem exists_cut_triangle {α q t : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hq : 0 < q) (ht : 0 ≤ t) :
    ∃ (ε : ℝ) (p r s : ℝ → ℝ), CutTriangle α q t ε p r s := by
  have hn : -α * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht
  have hm : -α * t < α * q := hn.trans_lt (mul_pos ha hq)
  have hsmall : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < α - e ∧ α + e < 1 ∧
      -α * t + e < (α - e) * q := by
    refine (near_zero_lt (f := fun _ => 0) (g := fun e => α - e)
      continuous_const (by fun_prop) (by simpa using ha)).and ?_
    refine (near_zero_lt (f := fun e => α + e) (g := fun _ => 1)
      (by fun_prop) continuous_const (by simpa using ha1)).and ?_
    exact near_zero_lt (f := fun e => -α * t + e) (g := fun e => (α - e) * q)
      (by fun_prop) (by fun_prop) (by simpa using hm)
  obtain ⟨e, he, h0, h1, h2⟩ := positive_near_zero hsmall
  obtain ⟨p, hp, hpc, hpm⟩ := exists_law_cut q (α + e) (-α * t) (add_pos ha he) h1
    (by linarith only [hm, mul_pos he hq])
  obtain ⟨r, hr, hrc, hrm⟩ := exists_law_cut q α (-α * t - e) ha ha1
    (by linarith only [hm, he])
  obtain ⟨s, hs, hsc, hsm⟩ := exists_law_cut q (α - e) (-α * t + e) h0
    (by linarith only [ha1, he]) h2
  exact ⟨e, p, r, s, he, hp, hr, hs, hpc, hpm, hrc, hrm, hsc, hsm⟩

def centroid {X : Type*} (p r s : X → ℝ) : X → ℝ :=
  mix (1 / 3) p (mix (1 / 2) r s)

variable {α q t ε : ℝ} {s : ℝ → ℝ}

theorem CutTriangle.center_law (h : CutTriangle α q t ε p r s) :
    IsLaw (centroid p r s) := by
  have hrs : IsLaw (mix (1 / 2) r s) := h.second.mix_aux h.third.aux
    (by norm_num) (by norm_num)
  exact h.first.mix_aux hrs.aux (by norm_num) (by norm_num)

theorem CutTriangle.center_data (h : CutTriangle α q t ε p r s) :
    cdf (centroid p r s) q = α ∧ tailMoment (centroid p r s) q = -α * t := by
  have hrs : IsAux (mix (1 / 2) r s) := h.second.aux.mix_aux h.third.aux
    (by norm_num) (by norm_num)
  unfold centroid
  constructor
  · rw [cdf_mix h.first.aux hrs, cdf_mix h.second.aux h.third.aux,
      h.firstMass, h.secondMass, h.thirdMass]
    ring
  · rw [tailMoment_mix h.first.aux hrs, tailMoment_mix h.second.aux h.third.aux,
      h.firstMoment, h.secondMoment, h.thirdMoment]
    ring

variable {d : ℕ} {L : Report d → ℝ → ℝ} {ψ : Report d → ℝ}

theorem CutTriangle.center_risk (h : CutTriangle α q t ε p r s)
    (he : Elicits α L ψ) (u : Report d) :
    risk (centroid p r s) L u = (risk p L u + (risk r L u + risk s L u)) / 3 := by
  have hrs : IsLaw (mix (1 / 2) r s) := h.second.mix_aux h.third.aux
    (by norm_num) (by norm_num)
  unfold centroid
  rw [risk_mix _ L u (he.finite p h.first u) (he.finite _ hrs u),
    risk_mix _ L u (he.finite r h.second u) (he.finite s h.third u)]
  ring

/-- Attainment at the centroid supplies an optimizer of the sum. Every
full-support law sharing this optimizer has the prescribed cut data. -/
theorem CutTriangle.report (h : CutTriangle α q t ε p r s)
    (he : Elicits α L ψ) (ha : 0 < α) (ha1 : α < 1) :
    ∃ u : Report d, Optimal (fun x => risk p L x + (risk r L x + risk s L x)) u ∧
      ∀ f : ℝ → ℝ, IsLaw f → Optimal (risk f L) u →
        cdf f q = α ∧ tailMoment f q = -α * t := by
  obtain ⟨u, hu⟩ := he.attained _ h.center_law
  have ht : target α (centroid p r s) = t := by
    rw [h.center_law.aux.target_eq ha h.center_data.1, h.center_data.2]
    apply (div_eq_iff ha.ne').mpr
    ring
  refine ⟨u, ?_, ?_⟩
  · intro v
    have hv := hu v
    rw [h.center_risk he u, h.center_risk he v] at hv
    change risk p L u + (risk r L u + risk s L u) ≤
      risk p L v + (risk r L v + risk s L v)
    linarith only [hv]
  · intro f hf hv
    have hw := he.shared_report ha ha1 h.center_law hf hu hv h.center_data.1
    rwa [ht] at hw

/-- Convexity is proved directly under the integral, including for laws
whose continuous density vanishes on an interval. -/
theorem Elicits.aux_convex (he : Elicits α L ψ) (hp : IsAux p) :
    ConvexOn ℝ Set.univ (risk p L) := by
  obtain ⟨r, hr⟩ := reference_law
  have hi := he.aux_finite hr hp
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  change risk p L (a • u + b • v) ≤ a * risk p L u + b * risk p L v
  unfold risk
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi u).const_mul a) ((hi v).const_mul b)]
  apply integral_mono (hi _) (((hi u).const_mul a).add ((hi v).const_mul b))
  intro y
  have h : L (a • u + b • v) y ≤ a * L u y + b * L v y :=
    (he.convex y).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  change p y * L (a • u + b • v) y ≤ a * (p y * L u y) + b * (p y * L v y)
  linarith only [mul_le_mul_of_nonneg_left h (hp.nonneg y)]

end Richness

section LinearConstraints

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Eliminating one homogeneous constraint from a convex inequality.
The scalar price is the supremum of the lower bounds from negative values
of the constraint. Convexity makes every positive-side bound an upper bound. -/
theorem one_constraint (S : Submodule ℝ E) (c : E →ₗ[ℝ] ℝ) {F : E → ℝ}
    (hf : ConvexOn ℝ Set.univ F) (h0 : ∀ x ∈ S, c x = 0 → 0 ≤ F x) :
    ∃ a : ℝ, ∀ x ∈ S, a * c x ≤ F x := by
  by_cases ht : ∃ x ∈ S, c x < 0
  · obtain ⟨x, hx, hcx⟩ := ht
    let B := {r : ℝ | ∃ y ∈ S, c y < 0 ∧ r * c y = F y}
    have hn : B.Nonempty := ⟨F x / c x, x, hx, hcx, div_mul_cancel₀ _ hcx.ne⟩
    have hub (z : E) (hz : z ∈ S) (hcz : 0 < c z) :
        ∀ r ∈ B, r ≤ F z / c z := by
      rintro r ⟨y, hy, hcy, hre⟩
      let k := c z - c y
      have hk : 0 < k := sub_pos.mpr (hcy.trans hcz)
      let a := c z / k
      let b := -c y / k
      have ha : 0 ≤ a := div_nonneg hcz.le hk.le
      have hb : 0 ≤ b := div_nonneg (neg_nonneg.mpr hcy.le) hk.le
      have hab : a + b = 1 := by
        unfold a b
        rw [← add_div, ← sub_eq_add_neg]
        exact div_self hk.ne'
      have hc : c (a • y + b • z) = 0 := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        unfold a b
        simp only [div_eq_mul_inv]
        ring
      have h : 0 ≤ a * F y + b * F z :=
        (h0 _ (S.add_mem (S.smul_mem a hy) (S.smul_mem b hz)) hc).trans
          (hf.2 (Set.mem_univ y) (Set.mem_univ z) ha hb hab)
      have hka : k * a = c z := by
        unfold a
        rw [mul_comm, div_mul_cancel₀ _ hk.ne']
      have hkb : k * b = -c y := by
        unfold b
        rw [mul_comm, div_mul_cancel₀ _ hk.ne']
      have hh := mul_nonneg hk.le h
      rw [mul_add, ← mul_assoc k a, ← mul_assoc k b, hka, hkb, ← hre] at hh
      apply (le_div_iff₀ hcz).mpr
      by_contra hnr
      have hbad := mul_lt_mul_of_neg_right (lt_of_not_ge hnr) hcy
      linarith only [hh, hbad]
    have hb : BddAbove B := by
      have hx' : 0 < c (-x) := by rw [map_neg]; exact neg_pos.mpr hcx
      refine ⟨F (-x) / c (-x), ?_⟩
      intro r hr
      exact hub (-x) (S.neg_mem hx) hx' r hr
    refine ⟨sSup B, ?_⟩
    intro y hy
    rcases lt_trichotomy (c y) 0 with h | h | h
    · have hr : F y / c y ∈ B := ⟨y, hy, h, div_mul_cancel₀ _ h.ne⟩
      have hs := mul_le_mul_of_nonpos_right (le_csSup hb hr) h.le
      rwa [div_mul_cancel₀ _ h.ne] at hs
    · rw [h, mul_zero]
      exact h0 y hy h
    · exact (le_div_iff₀ h).mp (csSup_le hn (hub y hy h))
  · refine ⟨0, ?_⟩
    intro y hy
    have hz : c y = 0 := by
      rcases lt_trichotomy (c y) 0 with h | h | h
      · exact (ht ⟨y, hy, h⟩).elim
      · exact h
      · have hneg : c (-y) < 0 := by rw [map_neg]; exact neg_lt_zero.mpr h
        exact (ht ⟨-y, S.neg_mem hy, hneg⟩).elim
    rw [zero_mul]
    exact h0 y hy hz

/-- A finite list of homogeneous constraints admits a linear supporting
functional that vanishes on their common kernel. -/
theorem finite_constraints {ι : Type*} (c : ι → E →ₗ[ℝ] ℝ) (I : Finset ι)
    {F : E → ℝ} (hf : ConvexOn ℝ Set.univ F)
    (h0 : ∀ x : E, (∀ i ∈ I, c i x = 0) → 0 ≤ F x) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ x, (∀ i ∈ I, c i x = 0) → g x = 0) ∧
      ∀ x, g x ≤ F x := by
  classical
  induction I using Finset.induction_on generalizing F with
  | empty =>
    refine ⟨0, fun _ _ => rfl, ?_⟩
    intro x
    exact h0 x (by simp)
  | @insert i I _ ih =>
    let S : Submodule ℝ E :=
      { carrier := {x | ∀ j ∈ I, c j x = 0}
        zero_mem' := by
          intro j _
          exact map_zero (c j)
        add_mem' := by
          intro x y hx hy j hj
          rw [map_add, hx j hj, hy j hj, add_zero]
        smul_mem' := by
          intro a x hx j hj
          rw [map_smul, hx j hj, smul_zero] }
    have hs : ∀ x ∈ S, c i x = 0 → 0 ≤ F x := by
      intro x hx he
      apply h0
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · rw [h]
        exact he
      · exact hx j h
    obtain ⟨a, ha⟩ := one_constraint S (c i) hf hs
    let G : E → ℝ := fun x => F x - a * c i x
    have hg : ConvexOn ℝ Set.univ G := by
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ r s hr hs hrs
      have h : F (r • x + s • y) ≤ r * F x + s * F y :=
        hf.2 (Set.mem_univ x) (Set.mem_univ y) hr hs hrs
      change G (r • x + s • y) ≤ r * G x + s * G y
      simp only [G, map_add, map_smul, smul_eq_mul]
      linarith only [h]
    have hn : ∀ x : E, (∀ j ∈ I, c j x = 0) → 0 ≤ G x :=
      fun x hx => sub_nonneg.mpr (ha x hx)
    obtain ⟨g, hg0, hg1⟩ := ih (F := G) hg hn
    refine ⟨g + a • c i, ?_, ?_⟩
    · intro x hx
      change g x + a * c i x = 0
      rw [hg0 x (fun j hj => hx j (Finset.mem_insert.mpr (Or.inr hj))),
        hx i (Finset.mem_insert_self i I), mul_zero, add_zero]
    · intro x
      change g x + a * c i x ≤ F x
      exact le_sub_iff_add_le.mp (hg1 x)

end LinearConstraints

section Supports

abbrev Form (d : ℕ) := Report d →ₗ[ℝ] ℝ

variable {d : ℕ} {F G : Report d → ℝ} {u : Report d} {g : Form d}

/-- A global supporting inequality for a finite risk on the full report space. -/
def Supports (F : Report d → ℝ) (u : Report d) (g : Form d) : Prop :=
  ∀ v, g v - g u ≤ F v - F u

def increment (F : Report d → ℝ) (u v : Report d) : ℝ := F (u + v) - F u

theorem increment_zero (F : Report d → ℝ) (u : Report d) : increment F u 0 = 0 := by
  simp [increment]

theorem increment_convex (hf : ConvexOn ℝ Set.univ F) (u : Report d) :
    ConvexOn ℝ Set.univ (increment F u) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have he : u + (a • x + b • y) = a • (u + x) + b • (u + y) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h : (a + b) * u i = u i := by rw [hab, one_mul]
    linarith only [h]
  have h : F (a • (u + x) + b • (u + y)) ≤ a * F (u + x) + b * F (u + y) :=
    hf.2 (Set.mem_univ (u + x)) (Set.mem_univ (u + y)) ha hb hab
  have he' : (a + b) * F u = F u := by rw [hab, one_mul]
  change increment F u (a • x + b • y) ≤ a * increment F u x + b * increment F u y
  unfold increment
  rw [he]
  linarith only [h, he']

theorem supports_of_increment (h : ∀ w, g w ≤ increment F u w) : Supports F u g := by
  intro v
  have hv := h (v - u)
  rw [map_sub, increment, add_comm u (v - u), sub_add_cancel] at hv
  exact hv

theorem supports_zero_iff : Supports F u 0 ↔ Optimal F u := by
  constructor
  · intro h v
    have hv := h v
    change (0 : ℝ) - 0 ≤ F v - F u at hv
    linarith only [hv]
  · intro h v
    change (0 : ℝ) - 0 ≤ F v - F u
    linarith only [h v]

/-- Subgradient existence follows by constraining every displacement
coordinate to zero, then eliminating the constraints. -/
theorem supports_exists (hf : ConvexOn ℝ Set.univ F) (u : Report d) :
    ∃ g : Form d, Supports F u g := by
  let c : Fin d → Form d := fun i =>
    { toFun := fun v => v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h0 : ∀ v : Report d, (∀ i ∈ Finset.univ, c i v = 0) → 0 ≤ increment F u v := by
    intro v hv
    have he : v = 0 := by
      funext i
      exact hv i (Finset.mem_univ i)
    simp only [he, increment_zero, le_refl]
  obtain ⟨g, _, hg⟩ := finite_constraints c Finset.univ (increment_convex hf u) h0
  exact ⟨g, supports_of_increment hg⟩

set_option maxHeartbeats 800000 in
/-- A support of a sum splits into supports of its two summands. The
constraints impose equality of the two independent report displacements. -/
theorem supports_split (hf : ConvexOn ℝ Set.univ F) (hg : ConvexOn ℝ Set.univ G)
    (hsum : Supports (fun v => F v + G v) u g) :
    ∃ f k : Form d, Supports F u f ∧ Supports G u k ∧ f + k = g := by
  let H : Report d × Report d → ℝ := fun w =>
    increment F u w.1 + increment G u w.2 - g w.2
  let c : Fin d → ((Report d × Report d) →ₗ[ℝ] ℝ) := fun i =>
    { toFun := fun w => w.1 i - w.2 i
      map_add' := by
        intro x y
        change x.1 i + y.1 i - (x.2 i + y.2 i) = x.1 i - x.2 i + (y.1 i - y.2 i)
        ring
      map_smul' := by
        intro a x
        change a * x.1 i - a * x.2 i = a * (x.1 i - x.2 i)
        ring }
  have hH : ConvexOn ℝ Set.univ H := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have hx : increment F u (a • x.1 + b • y.1) ≤
        a * increment F u x.1 + b * increment F u y.1 :=
      (increment_convex hf u).2 (Set.mem_univ x.1) (Set.mem_univ y.1) ha hb hab
    have hy : increment G u (a • x.2 + b • y.2) ≤
        a * increment G u x.2 + b * increment G u y.2 :=
      (increment_convex hg u).2 (Set.mem_univ x.2) (Set.mem_univ y.2) ha hb hab
    change increment F u (a • x.1 + b • y.1) + increment G u (a • x.2 + b • y.2) -
        g (a • x.2 + b • y.2) ≤ a * (increment F u x.1 + increment G u x.2 - g x.2) +
        b * (increment F u y.1 + increment G u y.2 - g y.2)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith only [hx, hy]
  have h0 : ∀ w : Report d × Report d, (∀ i ∈ Finset.univ, c i w = 0) → 0 ≤ H w := by
    rintro ⟨x, y⟩ h
    have he : x = y := by
      funext i
      exact sub_eq_zero.mp (h i (Finset.mem_univ i))
    subst y
    have hh := hsum (u + x)
    change g (u + x) - g u ≤ F (u + x) + G (u + x) - (F u + G u) at hh
    rw [map_add] at hh
    change 0 ≤ (F (u + x) - F u) + (G (u + x) - G u) - g x
    linarith only [hh]
  obtain ⟨k, hk0, hk⟩ := finite_constraints c Finset.univ hH h0
  let f : Form d := k.comp (LinearMap.inl ℝ (Report d) (Report d))
  refine ⟨f, g - f, ?_, ?_, ?_⟩
  · apply supports_of_increment
    intro v
    have h := hk (v, 0)
    change k (v, 0) ≤ increment F u v + increment G u 0 - g 0 at h
    rw [increment_zero, map_zero, add_zero, sub_zero] at h
    exact h
  · apply supports_of_increment
    intro v
    have h := hk (0, v)
    change k (0, v) ≤ increment F u 0 + increment G u v - g v at h
    rw [increment_zero, zero_add] at h
    have he : k (v, 0) + k (0, v) = 0 := by
      rw [← map_add]
      have he' : ((v, (0 : Report d)) + (0, v)) = (v, v) := by
        change (v + 0, 0 + v) = (v, v)
        rw [add_zero, zero_add]
      rw [he']
      exact hk0 (v, v) (fun i _ => sub_self (v i))
    change g v - k (v, 0) ≤ increment G u v
    linarith only [h, he]
  · apply LinearMap.ext
    intro x
    change f x + (g x - f x) = g x
    ring

end Supports

end CVaR




namespace CVaR

section SupportGeometry

variable {d : ℕ} {F G H : Report d → ℝ} {u v : Report d} {g h : Form d}

theorem supports_triple (hf : ConvexOn ℝ Set.univ F) (hg : ConvexOn ℝ Set.univ G)
    (hh : ConvexOn ℝ Set.univ H) (ho : Optimal (fun x => F x + (G x + H x)) u) :
    ∃ a b c : Form d, Supports F u a ∧ Supports G u b ∧ Supports H u c ∧
      ∀ x, a x + b x + c x = 0 := by
  have hgh : ConvexOn ℝ Set.univ (fun x => G x + H x) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r s hr hs hrs
    have h₁ : G (r • x + s • y) ≤ r * G x + s * G y :=
      hg.2 (Set.mem_univ x) (Set.mem_univ y) hr hs hrs
    have h₂ : H (r • x + s • y) ≤ r * H x + s * H y :=
      hh.2 (Set.mem_univ x) (Set.mem_univ y) hr hs hrs
    change G (r • x + s • y) + H (r • x + s • y) ≤
      r * (G x + H x) + s * (G y + H y)
    linarith only [h₁, h₂]
  obtain ⟨a, k, ha, hk, he⟩ := supports_split hf hgh (supports_zero_iff.mpr ho)
  obtain ⟨b, c, hb, hc, he'⟩ := supports_split hg hh hk
  rw [← he'] at he
  refine ⟨a, b, c, ha, hb, hc, ?_⟩
  intro x
  have hx := congrArg (fun f : Form d => f x) he
  change a x + (b x + c x) = 0 at hx
  rwa [add_assoc]

structure UniqueSupport (F : Report d → ℝ) (u : Report d) (g : Form d) : Prop where
  support : Supports F u g
  unique : ∀ h, Supports F u h → h = g

theorem UniqueSupport.mono (hu : UniqueSupport F u g) (hv : UniqueSupport F v h) :
    h (u - v) ≤ g (u - v) := by
  rw [map_sub, map_sub]
  linarith only [hu.support v, hv.support u]

theorem UniqueSupport.eq_of_le (hu : UniqueSupport F u g) (hv : UniqueSupport F v h)
    (hle : g (u - v) ≤ h (u - v)) : g = h := by
  rw [map_sub, map_sub] at hle
  apply hv.unique g
  intro x
  linarith only [hu.support x, hv.support u, hle]

theorem UniqueSupport.strict (hu : UniqueSupport F u g) (hv : UniqueSupport F v h)
    (hne : g ≠ h) : h (u - v) < g (u - v) :=
  lt_of_not_ge (fun hle => hne (hu.eq_of_le hv hle))

theorem opposite_supports {e : ℝ} (he : 0 < e)
    (hp : ∃ A : Report d → ℝ, UniqueSupport A u (e • g) ∧ UniqueSupport A v (e • h))
    (hn : ∃ B : Report d → ℝ, UniqueSupport B u ((-e) • g) ∧
      UniqueSupport B v ((-e) • h)) : g = h := by
  obtain ⟨A, hau, hav⟩ := hp
  obtain ⟨B, hbu, hbv⟩ := hn
  have hle := hbu.mono hbv
  change -e * h (u - v) ≤ -e * g (u - v) at hle
  have heq : e • g = e • h := hau.eq_of_le hav (by
    change e * g (u - v) ≤ e * h (u - v)
    linarith only [hle])
  apply LinearMap.ext
  intro x
  have hx := congrArg (fun f : Form d => f x) heq
  change e * g x = e * h x at hx
  exact mul_left_cancel₀ he.ne' hx

theorem form_smul_ne_zero {z : ℝ} (hz : z ≠ 0) (hg : g ≠ 0) : z • g ≠ 0 := by
  intro he
  apply hg
  apply LinearMap.ext
  intro x
  have hx := congrArg (fun f : Form d => f x) he
  change z * g x = 0 at hx
  exact (mul_eq_zero.mp hx).resolve_left hz

/-- Independence expressed by evaluating linear forms on every report. -/
def FreePair (g h : Form d) : Prop :=
  ∀ a b : ℝ, (∀ x, a * g x + b * h x = 0) → a = 0 ∧ b = 0

theorem free_of_not_parallel (hg : g ≠ 0) (hn : ¬ ∃ r : ℝ, h = r • g) :
    FreePair g h := by
  intro a b hab
  have hb : b = 0 := by
    by_contra hnb
    apply hn
    refine ⟨-a / b, ?_⟩
    apply LinearMap.ext
    intro x
    change h x = -a / b * g x
    apply mul_right_cancel₀ hnb
    rw [mul_right_comm (-a / b) (g x) b, div_mul_cancel₀ _ hnb]
    linarith only [hab x]
  refine ⟨?_, hb⟩
  by_contra hna
  apply hg
  apply LinearMap.ext
  intro x
  have hx := hab x
  rw [hb, zero_mul, add_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left hna

set_option maxHeartbeats 800000 in
/-- Two independent forms span all forms in dimension at most two.
The coordinate construction also covers empty and singleton report indices. -/
theorem FreePair.expand (hi : FreePair g h) (hd : d ≤ 2) (k : Form d) :
    ∃ a b : ℝ, ∀ x, k x = a * g x + b * h x := by
  let e : ℕ → Report d := fun j i => if i.val = j then 1 else 0
  have rep (x : Report d) : ∃ r s : ℝ, x = r • e 0 + s • e 1 := by
    let f : ℕ → ℝ := fun j => if hj : j < d then x ⟨j, hj⟩ else 0
    refine ⟨f 0, f 1, ?_⟩
    funext i
    have hx : f i.val = x i := by simp [f, i.isLt]
    have hlt : i.val < 2 := lt_of_lt_of_le i.isLt hd
    have hcases : i.val = 0 ∨ i.val = 1 := by
      have hle : i.val ≤ 1 := Nat.le_of_lt_succ hlt
      rcases lt_or_eq_of_le hle with hl | hl
      · exact Or.inl (le_antisymm (Nat.le_of_lt_succ hl) (Nat.zero_le _))
      · exact Or.inr hl
    rw [← hx]
    rcases hcases with hl | hl <;> simp [e, hl]
  have lin (a b : ℝ) (h₀ : a * g (e 0) + b * h (e 0) = 0)
      (h₁ : a * g (e 1) + b * h (e 1) = 0) (x : Report d) :
      a * g x + b * h x = 0 := by
    obtain ⟨r, s, rfl⟩ := rep x
    simp only [map_add, map_smul, smul_eq_mul]
    have hr : r * (a * g (e 0) + b * h (e 0)) = 0 := by rw [h₀, mul_zero]
    have hs : s * (a * g (e 1) + b * h (e 1)) = 0 := by rw [h₁, mul_zero]
    linarith only [hr, hs]
  let D := g (e 0) * h (e 1) - g (e 1) * h (e 0)
  have hD : D ≠ 0 := by
    intro hzero
    unfold D at hzero
    have hp := hi (h (e 0)) (-g (e 0)) (by
      refine lin (h (e 0)) (-g (e 0)) ?_ ?_
      · ring
      · linarith only [hzero])
    have hq := hi (h (e 1)) (-g (e 1)) (by
      refine lin (h (e 1)) (-g (e 1)) ?_ ?_
      · linarith only [hzero]
      · ring)
    have hz := hi 0 1 (by
      refine lin 0 1 ?_ ?_
      · simp [hp.1]
      · simp [hq.1])
    exact one_ne_zero hz.2
  let a := (k (e 0) * h (e 1) - k (e 1) * h (e 0)) / D
  let b := (g (e 0) * k (e 1) - g (e 1) * k (e 0)) / D
  have ha : a * D = k (e 0) * h (e 1) - k (e 1) * h (e 0) := div_mul_cancel₀ _ hD
  have hb : b * D = g (e 0) * k (e 1) - g (e 1) * k (e 0) := div_mul_cancel₀ _ hD
  have h₀ : k (e 0) = a * g (e 0) + b * h (e 0) := by
    apply mul_right_cancel₀ hD
    rw [add_mul, mul_right_comm a (g (e 0)) D, mul_right_comm b (h (e 0)) D, ha, hb]
    unfold D
    ring
  have h₁ : k (e 1) = a * g (e 1) + b * h (e 1) := by
    apply mul_right_cancel₀ hD
    rw [add_mul, mul_right_comm a (g (e 1)) D, mul_right_comm b (h (e 1)) D, ha, hb]
    unfold D
    ring
  refine ⟨a, b, ?_⟩
  intro x
  obtain ⟨r, s, rfl⟩ := rep x
  simp only [map_add, map_smul, smul_eq_mul, h₀, h₁]
  ring

end SupportGeometry

section Weights

variable {d : ℕ} {L : Report d → ℝ → ℝ} {ψ : Report d → ℝ}
  {α q t ε : ℝ} {p r s f : ℝ → ℝ} {u : Report d} {g h : Form d}

/-- A positive total weight together with unnormalized lower mass, lower
moment and a supporting form for the weighted risk. -/
def Weighted (L : Report d → ℝ → ℝ) (u : Report d) (q w x y : ℝ) (g : Form d) : Prop :=
  0 < w ∧ ∃ p : ℝ → ℝ, IsLaw p ∧ w * cdf p q = x ∧ w * tailMoment p q = y ∧
    ∀ v, g v - g u ≤ w * (risk p L v - risk p L u)

theorem Supports.start_weight (hg : Supports (risk p L) u g) (hp : IsLaw p)
    (q : ℝ) {w : ℝ} (hw : 0 < w) :
    Weighted L u q w (w * cdf p q) (w * tailMoment p q) (w • g) := by
  refine ⟨hw, p, hp, rfl, rfl, ?_⟩
  intro v
  change w * g v - w * g u ≤ w * (risk p L v - risk p L u)
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (hg v) hw.le

set_option maxHeartbeats 600000 in
theorem Weighted.add_aux {w x y : ℝ} (hw : Weighted L u q w x y g)
    (he : Elicits α L ψ) (hf : IsAux f) (hh : Supports (risk f L) u h)
    {z : ℝ} (hz : 0 < z) :
    Weighted L u q (w + z) (x + z * cdf f q) (y + z * tailMoment f q) (g + z • h) := by
  obtain ⟨hw0, p, hp, hx, hy, hg⟩ := hw
  have hden := add_pos hw0 hz
  let a := w / (w + z)
  have ha : 0 < a := div_pos hw0 hden
  have ha1 : a ≤ 1 := (div_le_iff₀ hden).mpr (by linarith only [hz])
  have hwa : (w + z) * a = w := by
    unfold a
    rw [mul_comm, div_mul_cancel₀ _ hden.ne']
  have hwz : (w + z) * (1 - a) = z := by linarith only [hwa]
  have scale (b c : ℝ) : (w + z) * (a * b + (1 - a) * c) = w * b + z * c := by
    rw [mul_add, ← mul_assoc (w + z) a b, ← mul_assoc (w + z) (1 - a) c, hwa, hwz]
  refine ⟨hden, mix a p f, hp.mix_aux hf ha ha1, ?_, ?_, ?_⟩
  · rw [cdf_mix hp.aux hf, scale, hx]
  · rw [tailMoment_mix hp.aux hf, scale, hy]
  · intro v
    have hi := he.aux_finite hp hf
    rw [risk_mix a L v (he.finite p hp v) (hi v),
      risk_mix a L u (he.finite p hp u) (hi u), mul_sub (w + z), scale, scale]
    change g v + z * h v - (g u + z * h u) ≤
      w * risk p L v + z * risk f L v - (w * risk p L u + z * risk f L u)
    linarith only [hg v, mul_le_mul_of_nonneg_left (hh v) hz.le]

theorem Weighted.force {w x y : ℝ} (hw : Weighted L u q w x y g)
    (hfix : ∀ f, IsLaw f → Optimal (risk f L) u →
      cdf f q = α ∧ tailMoment f q = -α * t)
    (hz : ∀ v, g v = 0) : w * α = x ∧ w * (-α * t) = y := by
  obtain ⟨hw0, p, hp, hx, hy, hg⟩ := hw
  have ho : Optimal (risk p L) u := by
    intro v
    have hv := hg v
    rw [hz v, hz u, sub_self] at hv
    by_contra hn
    exact (not_lt_of_ge hv) (mul_neg_of_pos_of_neg hw0 (sub_neg.mpr (lt_of_not_ge hn)))
  obtain ⟨hc, hm⟩ := hfix p hp ho
  rw [hc] at hx
  rw [hm] at hy
  exact ⟨hx, hy⟩

set_option maxHeartbeats 800000 in
/-- Adding the same large weight to every triangle vertex keeps the
support sum unchanged. All four weights can thus be made positive. -/
theorem CutTriangle.relation (ht : CutTriangle α q t ε p r s)
    (he : Elicits α L ψ)
    (hfix : ∀ f, IsLaw f → Optimal (risk f L) u →
      cdf f q = α ∧ tailMoment f q = -α * t)
    {g₁ g₂ g₃ : Form d} (h₁ : Supports (risk p L) u g₁)
    (h₂ : Supports (risk r L) u g₂) (h₃ : Supports (risk s L) u g₃)
    (hsum : ∀ v, g₁ v + g₂ v + g₃ v = 0)
    (hf : IsAux f) (hg : Supports (risk f L) u g)
    (a b : ℝ) (hrep : ∀ v, g v = a * g₁ v + b * g₂ v) :
    cdf f q - α = a * ε ∧ -tailMoment f q - α * t = b * ε := by
  obtain ⟨n, hn⟩ := exists_gt (max 0 (max a b))
  have hn0 : 0 < n := (le_max_left _ _).trans_lt hn
  have hn' : max a b < n := (le_max_right _ _).trans_lt hn
  have hna : a < n := (le_max_left _ _).trans_lt hn'
  have hnb : b < n := (le_max_right _ _).trans_lt hn'
  have hw₁ := h₁.start_weight ht.first q (sub_pos.mpr hna)
  have hw₂ := hw₁.add_aux he ht.second.aux h₂ (sub_pos.mpr hnb)
  have hw₃ := hw₂.add_aux he ht.third.aux h₃ hn0
  have hw := hw₃.add_aux he hf hg zero_lt_one
  have hr := hw.force hfix (by
    intro v
    change (n - a) * g₁ v + (n - b) * g₂ v + n * g₃ v + 1 * g v = 0
    rw [hrep v]
    have hnz : n * (g₁ v + g₂ v + g₃ v) = 0 := by rw [hsum v, mul_zero]
    linarith only [hnz])
  rw [ht.firstMass, ht.secondMass, ht.thirdMass, ht.firstMoment, ht.secondMoment,
    ht.thirdMoment] at hr
  exact ⟨by linarith only [hr.1], by linarith only [hr.2]⟩

/-- The two coordinates on which a supporting form can depend. -/
def cutForm (a b : Form d) (α t x y : ℝ) : Form d :=
  (x - α) • a + (-y - α * t) • b

structure Chart (α : ℝ) (L : Report d → ℝ → ℝ) (q t : ℝ)
    (u : Report d) (a b : Form d) : Prop where
  nonzero : b ≠ 0
  tangent : ∀ p, IsAux p →
    UniqueSupport (risk p L) u (cutForm a b α t (cdf p q) (tailMoment p q))

set_option maxHeartbeats 1000000 in
/-- At a centroid optimizer the two independent vertex forms determine
every support of every auxiliary risk, including laws with gaps. -/
theorem Elicits.chart (he : Elicits α L ψ) (hd : d ≤ 2)
    (ha : 0 < α) (ha1 : α < 1) (hq : 0 < q) (ht : 0 ≤ t) :
    ∃ (u : Report d) (a b : Form d), Chart α L q t u a b := by
  obtain ⟨ε, p, r, s, h⟩ := exists_cut_triangle ha ha1 hq ht
  obtain ⟨u, ho, hfix⟩ := h.report he ha ha1
  obtain ⟨g₁, g₂, g₃, h₁, h₂, h₃, hsum⟩ := supports_triple
    (he.aux_convex h.first.aux) (he.aux_convex h.second.aux) (he.aux_convex h.third.aux) ho
  have hc : Supports (risk (centroid p r s) L) u 0 := by
    apply supports_zero_iff.mpr
    intro v
    rw [h.center_risk he u, h.center_risk he v]
    exact div_le_div_of_nonneg_right (ho v) (by norm_num)
  have hi : FreePair g₁ g₂ := by
    intro x y hxy
    obtain ⟨hx, hy⟩ := h.relation he hfix h₁ h₂ h₃ hsum h.center_law.aux hc
      x y (fun v => (hxy v).symm)
    rw [h.center_data.1] at hx
    rw [h.center_data.2] at hy
    have hx0 : x * ε = 0 := by linarith only [hx]
    have hy0 : y * ε = 0 := by linarith only [hy]
    exact ⟨(mul_eq_zero.mp hx0).resolve_right h.pos.ne',
      (mul_eq_zero.mp hy0).resolve_right h.pos.ne'⟩
  have hn : g₂ ≠ 0 := by
    intro hz
    exact one_ne_zero (hi 0 1 (by intro v; simp [hz])).2
  let a := ε⁻¹ • g₁
  let b := ε⁻¹ • g₂
  refine ⟨u, a, b, form_smul_ne_zero (inv_pos.mpr h.pos).ne' hn, ?_⟩
  intro f hf
  have hall : ∀ g : Form d, Supports (risk f L) u g →
      g = cutForm a b α t (cdf f q) (tailMoment f q) := by
    intro g hg
    obtain ⟨x, y, hxy⟩ := hi.expand hd g
    obtain ⟨hx, hy⟩ := h.relation he hfix h₁ h₂ h₃ hsum hf hg x y hxy
    simp only [cutForm, a, b, hx, hy, smul_smul, mul_assoc, mul_inv_cancel₀ h.pos.ne',
      mul_one]
    apply LinearMap.ext
    intro v
    exact hxy v
  obtain ⟨g, hg⟩ := supports_exists (he.aux_convex hf) u
  refine ⟨?_, hall⟩
  rw [← hall g hg]
  exact hg

end Weights

section Comparisons

variable {d : ℕ} {L : Report d → ℝ → ℝ} {ψ : Report d → ℝ}
  {α q r t s : ℝ} {u v : Report d} {a b c k : Form d}

theorem Chart.at_cut (hu : Chart α L q t u a b) {p : ℝ → ℝ} (hp : IsAux p)
    {x y : ℝ} (hc : cdf p q = x) (hm : tailMoment p q = y) :
    UniqueSupport (risk p L) u (cutForm a b α t x y) := by
  have h := hu.tangent p hp
  rwa [hc, hm] at h

/-- An auxiliary density supported off both cuts can realize any feasible
common mass and signed moment. -/
theorem Chart.common (hu : Chart α L q t u a b) (hv : Chart α L r s v c k)
    {x y : ℝ} (hx : 0 < x) (hx1 : x < 1) (hy : y < x * min q r) :
    ∃ F : Report d → ℝ, UniqueSupport F u (cutForm a b α t x y) ∧
      UniqueSupport F v (cutForm c k α s x y) := by
  have hm : y / x < min q r := (div_lt_iff₀ hx).mpr (by rwa [mul_comm (min q r) x])
  obtain ⟨p, hp⟩ := exists_bump (y / x) (sub_pos.mpr hm)
  obtain ⟨w, hw⟩ := exists_bump (max q r + 1) (show (0 : ℝ) < 1 from zero_lt_one)
  let f := mix x p w
  have hf : IsAux f := hp.aux.mix_aux hw.aux hx.le hx1.le
  have hc (z : ℝ) (hl : min q r ≤ z) (hh : z ≤ max q r) :
      cdf f z = x ∧ tailMoment f z = y := by
    have h₁ := hp.low (q := z) (by linarith only [hl])
    have h₂ := hw.high (q := z) (by linarith only [hh])
    unfold f
    constructor
    · rw [cdf_mix hp.aux hw.aux, h₁.1, h₂.1]
      ring
    · rw [tailMoment_mix hp.aux hw.aux, h₁.2, h₂.2, mul_comm x (y / x),
        div_mul_cancel₀ _ hx.ne', mul_zero, add_zero]
  have hq := hc q (min_le_left _ _) (le_max_left _ _)
  have hr := hc r (min_le_right _ _) (le_max_right _ _)
  exact ⟨risk f L, hu.at_cut hf hq.1 hq.2, hv.at_cut hf hr.1 hr.2⟩

set_option maxHeartbeats 600000 in
/-- Opposite changes of mass and opposite changes of moment separately force
agreement of the two columns at every positive quantile of one target. -/
theorem Chart.fixed_target (hu : Chart α L q t u a b) (hv : Chart α L r t v c k)
    (ha : 0 < α) (ha1 : α < 1) (hq : 0 < q) (hr : 0 < r) (ht : 0 ≤ t) :
    a = c ∧ b = k := by
  have hm : 0 < min q r := lt_min hq hr
  have hn : -α * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht
  have mass (z : ℝ) (hz : 0 < α + z) (hz1 : α + z < 1) :
      ∃ F : Report d → ℝ, UniqueSupport F u (z • a) ∧ UniqueSupport F v (z • c) := by
    have hh := hu.common hv hz hz1 (hn.trans_lt (mul_pos hz hm))
    have he : α + z - α = z := by ring
    have he' : -(-α * t) - α * t = 0 := by ring
    simpa only [cutForm, he, he', zero_smul, add_zero] using hh
  have moment (z : ℝ) (hz : -α * t - z < α * min q r) :
      ∃ F : Report d → ℝ, UniqueSupport F u (z • b) ∧ UniqueSupport F v (z • k) := by
    have hh := hu.common hv ha ha1 hz
    have he : -(-α * t - z) - α * t = z := by ring
    simpa only [cutForm, sub_self, he, zero_smul, zero_add] using hh
  let w := min α (1 - α)
  have hw : 0 < w := lt_min ha (sub_pos.mpr ha1)
  have hw₁ : w / 2 < α := (half_lt_self hw).trans_le (min_le_left _ _)
  have hw₂ : w / 2 < 1 - α := (half_lt_self hw).trans_le (min_le_right _ _)
  have hp := mul_pos ha hm
  constructor
  · exact opposite_supports (half_pos hw)
      (mass (w / 2) (by linarith only [ha, hw]) (by linarith only [hw₂]))
      (mass (-(w / 2)) (by linarith only [hw₁]) (by linarith only [ha1, hw]))
  · exact opposite_supports (half_pos hp)
      (moment (α * min q r / 2) (by linarith only [hn, hp]))
      (moment (-(α * min q r / 2)) (by linarith only [hn, hp]))

theorem Chart.common_below (hu : Chart α L q t u a b) (hv : Chart α L r s v c k)
    (ha : 0 < α) (ha1 : α < 1) {m : ℝ} (hm : m < min q r) :
    ∃ F : Report d → ℝ, UniqueSupport F u ((-α * (t + m)) • b) ∧
      UniqueSupport F v ((-α * (s + m)) • k) := by
  have hh := hu.common hv ha ha1 (mul_lt_mul_of_pos_left hm ha)
  have he : -(α * m) - α * t = -α * (t + m) := by ring
  have he' : -(α * m) - α * s = -α * (s + m) := by ring
  simpa only [cutForm, sub_self, zero_smul, zero_add, he, he'] using hh

theorem Chart.compare_below (hu : Chart α L q t u a b) (hv : Chart α L r s v c k)
    (ha : 0 < α) (ha1 : α < 1) {m : ℝ} (hm : m < min q r) :
    (t + m) * b (u - v) ≤ (s + m) * k (u - v) := by
  obtain ⟨F, h₁, h₂⟩ := hu.common_below hv ha ha1 hm
  have h := h₁.mono h₂
  change -α * (s + m) * k (u - v) ≤ -α * (t + m) * b (u - v) at h
  by_contra hn
  linarith only [h, mul_lt_mul_of_pos_left (lt_of_not_ge hn) ha]

/-- For a fixed pair of reports, the lower bump can have arbitrarily
negative mean. At mean -t the two supports are distinct. -/
theorem Chart.projections (hu : Chart α L q t u a b) (hv : Chart α L r s v c k)
    (ha : 0 < α) (ha1 : α < 1) (hq : 0 < q) (hr : 0 < r)
    (ht : 0 ≤ t) (hts : t < s) :
    0 < k (u - v) ∧ k (u - v) ≤ b (u - v) := by
  have hqr : 0 < min q r := lt_min hq hr
  have hm : -t < min q r := (neg_nonpos.mpr ht).trans_lt hqr
  obtain ⟨F, h₁, h₂⟩ := hu.common_below hv ha ha1 hm
  have hzero : UniqueSupport F u 0 := by simpa using h₁
  have hneg : -α * (s + -t) < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (by linarith only [hts])
  have hstrict := hzero.strict h₂ (Ne.symm (form_smul_ne_zero hneg.ne hv.nonzero))
  change -α * (s + -t) * k (u - v) < 0 at hstrict
  constructor
  · by_contra hn
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hneg.le (le_of_not_gt hn))) hstrict
  · let X := b (u - v)
    let Z := k (u - v)
    change Z ≤ X
    by_contra hn
    have hzx : 0 < Z - X := sub_pos.mpr (lt_of_not_ge hn)
    obtain ⟨M, hM⟩ := exists_gt (max 0 ((s * Z - t * X) / (Z - X)))
    have hM0 : 0 < M := (le_max_left _ _).trans_lt hM
    have hM1 : (s * Z - t * X) / (Z - X) < M := (le_max_right _ _).trans_lt hM
    have hbound := (div_lt_iff₀ hzx).mp hM1
    have hcomp := hu.compare_below hv ha ha1 ((neg_lt_zero.mpr hM0).trans hqr)
    change (t + -M) * X ≤ (s + -M) * Z at hcomp
    linarith only [hbound, hcomp]

structure Family (α : ℝ) (L : Report d → ℝ → ℝ) (t : ℝ) (a b : Form d) : Prop where
  nonzero : b ≠ 0
  realize : ∀ q : ℝ, 0 < q → ∃ u, Chart α L q t u a b

theorem Elicits.family (he : Elicits α L ψ) (hd : d ≤ 2)
    (ha : 0 < α) (ha1 : α < 1) (ht : 0 ≤ t) :
    ∃ a b : Form d, Family α L t a b := by
  obtain ⟨u, a, b, hu⟩ := he.chart hd ha ha1 zero_lt_one ht
  refine ⟨a, b, hu.nonzero, ?_⟩
  intro q hq
  obtain ⟨v, c, k, hv⟩ := he.chart hd ha ha1 hq ht
  obtain ⟨hc, hk⟩ := hv.fixed_target hu ha ha1 hq zero_lt_one ht
  rw [hc, hk] at hv
  exact ⟨v, hv⟩

set_option maxHeartbeats 800000 in
/-- A bump between widely separated quantiles rules out independent
second columns. Common lower bumps then identify the proportionality factor. -/
theorem Family.same_column (hf : Family α L t a b) (hg : Family α L s c k)
    (hd : d ≤ 2) (ha : 0 < α) (ha1 : α < 1) (ht : 0 ≤ t) (hts : t < s) :
    k = b := by
  have hpar : ∃ z : ℝ, k = z • b := by
    by_contra hn
    have hi := free_of_not_parallel hf.nonzero hn
    obtain ⟨P, Q, he⟩ := hi.expand hd (cutForm a b α t 1 0 - cutForm c k α s 0 0)
    let m := |P| + |Q| + 3
    have hm : 1 ≤ m - 1 := by unfold m; linarith only [abs_nonneg P, abs_nonneg Q]
    have hq : 0 < m + 1 := by linarith only [hm]
    obtain ⟨u, hu⟩ := hf.realize (m + 1) hq
    obtain ⟨v, hv⟩ := hg.realize 1 zero_lt_one
    obtain ⟨p, hp⟩ := exists_bump m (show (0 : ℝ) < 1 from zero_lt_one)
    have hl := hp.low (q := m + 1) le_rfl
    have hh := hp.high (q := 1) hm
    have hmono := (hu.at_cut hp.aux hl.1 hl.2).mono (hv.at_cut hp.aux hh.1 hh.2)
    let X := b (u - v)
    let Z := k (u - v)
    have hpr := hu.projections hv ha ha1 hq zero_lt_one ht hts
    have hz : 0 < Z := hpr.1
    have hzx : Z ≤ X := hpr.2
    have hx : 0 < X := hz.trans_le hzx
    have hex := he (u - v)
    change cutForm a b α t 1 0 (u - v) - cutForm c k α s 0 0 (u - v) =
      P * X + Q * Z at hex
    have hlow : cutForm a b α t 1 m (u - v) =
        cutForm a b α t 1 0 (u - v) - m * X := by
      change (1 - α) * a (u - v) + (-m - α * t) * X =
        (1 - α) * a (u - v) + (-(0 : ℝ) - α * t) * X - m * X
      ring
    have hle : m * X ≤ P * X + Q * Z := by linarith only [hmono, hex, hlow]
    have hp' := mul_le_mul_of_nonneg_right (le_abs_self P) hx.le
    have hq' := (mul_le_mul_of_nonneg_right (le_abs_self Q) hz.le).trans
      (mul_le_mul_of_nonneg_left hzx (abs_nonneg Q))
    unfold m at hle
    linarith only [hle, hp', hq', hx]
  obtain ⟨z, hz⟩ := hpar
  have hall (m : ℝ) : t + m ≤ (s + m) * z := by
    obtain ⟨q, hq⟩ := exists_gt (max 0 m)
    have hq0 : 0 < q := (le_max_left _ _).trans_lt hq
    have hmq : m < min q q := by rw [min_self]; exact (le_max_right _ _).trans_lt hq
    obtain ⟨u, hu⟩ := hf.realize q hq0
    obtain ⟨v, hv⟩ := hg.realize q hq0
    have hpr := hu.projections hv ha ha1 hq0 hq0 ht hts
    have hx := hpr.1.trans_le hpr.2
    have hcomp := hu.compare_below hv ha ha1 hmq
    rw [hz] at hcomp
    change (t + m) * b (u - v) ≤ (s + m) * (z * b (u - v)) at hcomp
    by_contra hn
    linarith only [hcomp, mul_lt_mul_of_pos_right (lt_of_not_ge hn) hx]
  have hz1 : z = 1 := by
    by_contra hn
    have hden : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
    let m := (s * z - t + 1) / (1 - z)
    have he : m * (1 - z) = s * z - t + 1 := div_mul_cancel₀ _ hden
    linarith only [he, hall m]
  rw [hz, hz1, one_smul]

theorem Elicits.uniform_column (he : Elicits α L ψ) (hd : d ≤ 2)
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ b : Form d, b ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → ∀ q : ℝ, 0 < q →
      ∃ (u : Report d) (a : Form d), Chart α L q t u a b := by
  obtain ⟨a, b, hf⟩ := he.family hd ha ha1 (t := 0) le_rfl
  refine ⟨b, hf.nonzero, ?_⟩
  intro t ht q hq
  by_cases heq : t = 0
  · subst t
    obtain ⟨u, hu⟩ := hf.realize q hq
    exact ⟨u, a, hu⟩
  · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm heq)
    obtain ⟨c, k, hg⟩ := he.family hd ha ha1 ht
    have hk := hf.same_column hg hd ha ha1 le_rfl hpos
    obtain ⟨u, hu⟩ := hg.realize q hq
    rw [hk] at hu
    exact ⟨u, c, hu⟩

end Comparisons

section LowerBound

variable {d : ℕ} {L : Report d → ℝ → ℝ} {ψ : Report d → ℝ}
  {α q t : ℝ} {u : Report d} {a b : Form d}

theorem tilt_zero {X : Type*} (F z : X → ℝ) : tilt F z 0 = F := by
  funext x
  simp [tilt]

set_option maxHeartbeats 600000 in
/-- When the two bumps straddle the cut, the common linear tilt cancels
the weighted supporting forms. The first tilt corrects the lower bump mean. -/
theorem Chart.straddle (hu : Chart α L q t u a b) (ha : 0 < α) (ha1 : α < 1)
    {p r : ℝ → ℝ} {m n δ η : ℝ} (hp : Bump p m δ) (hr : Bump r n η)
    (hl : m + δ ≤ q) (hh : q ≤ n - η) :
    Optimal (tilt (tilt (mix α (risk p L) (risk r L)) (fun x => α * b x) m)
      (fun x => α * b x) t) u := by
  have h₁ := hp.low hl
  have h₂ := hr.high hh
  intro v
  have hlow := (hu.at_cut hp.aux h₁.1 h₁.2).support v
  have hhigh := (hu.at_cut hr.aux h₂.1 h₂.2).support v
  change (1 - α) * a v + (-m - α * t) * b v -
      ((1 - α) * a u + (-m - α * t) * b u) ≤ risk p L v - risk p L u at hlow
  change (0 - α) * a v + (-(0 : ℝ) - α * t) * b v -
      ((0 - α) * a u + (-(0 : ℝ) - α * t) * b u) ≤ risk r L v - risk r L u at hhigh
  change α * risk p L u + (1 - α) * risk r L u + m * (α * b u) + t * (α * b u) ≤
    α * risk p L v + (1 - α) * risk r L v + m * (α * b v) + t * (α * b v)
  linarith only [mul_le_mul_of_nonneg_left hlow ha.le,
    mul_le_mul_of_nonneg_left hhigh (sub_nonneg.mpr ha1.le)]

theorem form_unbounded (hb : b ≠ 0) (ha : 0 < α) :
    ∀ c : ℝ, ∃ x : Report d, α * b x < c := by
  have hex : ∃ x, b x ≠ 0 := by
    by_contra hn
    apply hb
    apply LinearMap.ext
    intro x
    change b x = 0
    by_contra hx
    exact hn ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hex
  intro c
  let z := (c - 1) / (α * b x)
  refine ⟨z • x, ?_⟩
  rw [map_smul, smul_eq_mul, mul_left_comm α z]
  have he : z * (α * b x) = c - 1 := div_mul_cancel₀ _ (mul_ne_zero ha.ne' hx)
  linarith only [he]

set_option maxHeartbeats 800000 in
theorem Elicits.dimension_ge_three (he : Elicits α L ψ) (ha : 0 < α) (ha1 : α < 1) :
    3 ≤ d := by
  by_contra hn
  have hd : d ≤ 2 := Nat.le_of_lt_succ (lt_of_not_ge hn)
  obtain ⟨b, hb, hall⟩ := he.uniform_column hd ha ha1
  have hδ : (0 : ℝ) < 1 / 10 := by norm_num
  obtain ⟨p₀, h₀⟩ := exists_bump 0 hδ
  obtain ⟨p₁, h₁⟩ := exists_bump 1 hδ
  obtain ⟨p₂, h₂⟩ := exists_bump 2 hδ
  obtain ⟨p₃, h₃⟩ := exists_bump 3 hδ
  refine four_bump_obstruction ha ha1 (risk p₀ L) (risk p₁ L) (risk p₂ L) (risk p₃ L)
    (fun x => α * b x) (form_unbounded hb ha) ?_ ?_ ?_
  · intro t ht
    obtain ⟨u, a, hu⟩ := hall t ht (1 / 2) (by norm_num)
    refine ⟨u, ?_, ?_⟩
    · simpa only [tilt_zero] using hu.straddle ha ha1 h₀ h₂ (by norm_num) (by norm_num)
    · simpa only [tilt_zero] using hu.straddle ha ha1 h₀ h₁ (by norm_num) (by norm_num)
  · intro t ht
    obtain ⟨v, a, hv⟩ := hall t ht (3 / 2) (by norm_num)
    refine ⟨v, ?_, hv.straddle ha ha1 h₁ h₃ (by norm_num) (by norm_num)⟩
    simpa only [tilt_zero] using hv.straddle ha ha1 h₀ h₂ (by norm_num) (by norm_num)
  · intro t ht
    obtain ⟨w, a, hw⟩ := hall t ht (5 / 2) (by norm_num)
    exact ⟨w, hw.straddle ha ha1 h₁ h₃ (by norm_num) (by norm_num),
      hw.straddle ha ha1 h₂ h₃ (by norm_num) (by norm_num)⟩

end LowerBound

end CVaR

/-- Exact indirect elicitation of lower-tail CVaR on the entire density
class requires at least three unrestricted real coordinates, and three suffice.
The question is attributed to Finocchiaro, Frongillo and Waggoner (2021),
§4.1 after Corollary 4. -/
theorem resolution (α : ℝ) (ha : 0 < α) (ha1 : α < 1) :
    (∀ (d : ℕ) (L : CVaR.Report d → ℝ → ℝ) (ψ : CVaR.Report d → ℝ),
      CVaR.Elicits α L ψ → 3 ≤ d) ∧
    (∃ (L : CVaR.Report 3 → ℝ → ℝ) (ψ : CVaR.Report 3 → ℝ), CVaR.Elicits α L ψ) := by
  refine ⟨?_, CVaR.threeLoss α, CVaR.threeLink, CVaR.three_elicits ha ha1⟩
  intro d L ψ he
  exact he.dimension_ge_three ha ha1

#print axioms resolution
