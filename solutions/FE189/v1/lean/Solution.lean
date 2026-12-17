
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

set_option Elab.async false

namespace FE189
noncomputable section

/- The directed observation network of the memory-one example. -/
inductive Sector where
  | A | B | C | D
  deriving DecidableEq

instance : Fintype Sector where
  elems := {.A, .B, .C, .D}
  complete i := by cases i <;> simp

/- Keep the population size opaque to simplification of finite sums.
   Its numerical value is used explicitly in the averaging calculation. -/
def cohortSize : ℕ := 2000

theorem cohortSize_eq : cohortSize = 2000 := rfl

attribute [irreducible] cohortSize

abbrev Member := Fin cohortSize
abbrev Site := Sector × Member
abbrev Date := ℤ

theorem cohort_card : Fintype.card Member = 2000 := by
  rw [Fintype.card_fin, cohortSize_eq]

theorem averaging_mass : (∑ _j : Member, (1 / 2000 : ℝ)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, cohort_card, nsmul_eq_mul]
  norm_num

def memory : ℕ := 1

def sources : Sector → Finset Sector
  | .A => {.C, .D}
  | .B => {.C, .D}
  | .C => {.A}
  | .D => {.B}

def Observes (i j : Site) : Prop := j.1 ∈ sources i.1

def privateVar : Sector → ℝ
  | .A => 120
  | .B => 360
  | .C => 520
  | .D => 520

theorem privateVar_pos (i : Sector) : 0 < privateVar i := by
  cases i <;> norm_num [privateVar]

def avgVar (i : Sector) : ℝ := privateVar i / 2000

theorem avgVar_pos (i : Sector) : 0 < avgVar i :=
  div_pos (privateVar_pos i) (by norm_num)

def rho : ℝ := 1 / 20
def V : ℝ := 400 / 399

theorem rho_pos : 0 < rho := by norm_num [rho]
theorem rho_lt_one : rho < 1 := by norm_num [rho]
theorem V_pos : 0 < V := by norm_num [V]
theorem state_variance : V = rho ^ 2 * V + 1 := by norm_num [V, rho]

theorem no_unit_root_variance (r w : ℝ) (hr : r ^ 2 = 1) :
    w ≠ r ^ 2 * w + 1 := by
  rw [hr, one_mul]
  linarith

/- L is the prediction error variance before the private signal. -/
def L (g : ℝ) : ℝ := V - rho ^ 2 * g

theorem L_ge_one {g : ℝ} (hg : g ≤ V) : 1 ≤ L g := by
  unfold L
  have hm := mul_le_mul_of_nonneg_left hg (sq_nonneg rho)
  linarith only [hm, state_variance]

theorem L_pos {g : ℝ} (hg : g ≤ V) : 0 < L g :=
  lt_of_lt_of_le zero_lt_one (L_ge_one hg)

def weight (i : Sector) (g : ℝ) : ℝ := L g / (L g + privateVar i)

theorem weight_pos (i : Sector) {g : ℝ} (hg : g ≤ V) : 0 < weight i g :=
  div_pos (L_pos hg) (add_pos (L_pos hg) (privateVar_pos i))

theorem weight_injective (i : Sector) {x y : ℝ} (hx : x ≤ V) (hy : y ≤ V)
    (he : weight i x = weight i y) : x = y := by
  unfold weight at he
  have hc := (div_eq_div_iff (add_pos (L_pos hx) (privateVar_pos i)).ne'
    (add_pos (L_pos hy) (privateVar_pos i)).ne').mp he
  rw [mul_add, mul_add, mul_comm (L y) (L x)] at hc
  have hn : L x * privateVar i = L y * privateVar i := add_left_cancel hc
  have hl := mul_right_cancel₀ (privateVar_pos i).ne' hn
  unfold L rho at hl
  linarith

/- Covariance formulas for a normalized group average. -/
def b (i : Sector) (g : ℝ) : ℝ := rho * privateVar i / L g

def stateObs (u x : ℝ) : ℝ := V + rho * u * x

def obsVar (u x n : ℝ) : ℝ := V + (2 * rho * u + u ^ 2) * x + n

def B (i : Sector) (g : ℝ) : ℝ := stateObs (b i g) g

def D (i : Sector) (g : ℝ) : ℝ := obsVar (b i g) g (avgVar i)

def k (i : Sector) (g : ℝ) : ℝ := B i g / D i g

def h (i : Sector) (g : ℝ) : ℝ := B i g ^ 2 / D i g

theorem b_pos (i : Sector) {g : ℝ} (hg : g ≤ V) : 0 < b i g :=
  div_pos (mul_pos rho_pos (privateVar_pos i)) (L_pos hg)

theorem D_pos (i : Sector) {g : ℝ} (hg : g ∈ Set.Icc 0 V) : 0 < D i g := by
  have hg0 : 0 ≤ g := hg.1
  have hb := b_pos i hg.2
  have hv := V_pos
  have hr := rho_pos
  have he := avgVar_pos i
  unfold D obsVar
  positivity

theorem projection_slack (i : Sector) (g : ℝ) :
    V * D i g - B i g ^ 2 = L g * g * b i g ^ 2 + V * avgVar i := by
  unfold D obsVar B stateObs L
  ring

theorem h_mem (i : Sector) {g : ℝ} (hg : g ∈ Set.Icc 0 V) :
    h i g ∈ Set.Icc 0 V := by
  have hd := D_pos i hg
  unfold h
  constructor
  · exact div_nonneg (sq_nonneg _) hd.le
  · apply (div_le_iff₀ hd).2
    apply sub_nonneg.mp
    rw [projection_slack]
    exact add_nonneg (mul_nonneg (mul_nonneg (L_pos hg.2).le hg.1)
      (sq_nonneg _)) (mul_pos V_pos (avgVar_pos i)).le

/- The A and B estimates feed the C and D normalized averages respectively.
   C and D have identical private variances. -/
def H (g : ℝ) : ℝ :=
  k .A g * k .B g *
    (V + (rho * (b .A g + b .B g) + b .A g * b .B g) * g)

def p (i : Sector) (g : ℝ) : ℝ := b .C (h i g)

def v (i : Sector) (g : ℝ) : ℝ := stateObs (p i g) (h i g)

def diagM (i : Sector) (g : ℝ) : ℝ := obsVar (p i g) (h i g) (avgVar .C)

def offM (g : ℝ) : ℝ :=
  V + rho * (p .A g * h .A g + p .B g * h .B g) + p .A g * p .B g * H g

def detM (g : ℝ) : ℝ := diagM .A g * diagM .B g - offM g ^ 2

def numM (g : ℝ) : ℝ :=
  v .A g ^ 2 * diagM .B g + v .B g ^ 2 * diagM .A g -
    2 * v .A g * v .B g * offM g

/- This is the fixed point equation with the determinant cleared. -/
def gap (g : ℝ) : ℝ := numM g - g * detM g

private theorem trialConst (c : ℝ) :
    ContinuousOn (fun _ : ℝ => c) (Set.Icc 0 V) := continuousOn_const

private theorem trialId :
    ContinuousOn (fun x : ℝ => x) (Set.Icc 0 V) := continuousOn_id

theorem cont_L : ContinuousOn L (Set.Icc 0 V) :=
  (trialConst V).sub ((trialConst (rho ^ 2)).mul trialId)

theorem cont_b (i : Sector) : ContinuousOn (b i) (Set.Icc 0 V) :=
  (trialConst (rho * privateVar i)).div cont_L (fun _ hg => (L_pos hg.2).ne')

theorem cont_B (i : Sector) : ContinuousOn (B i) (Set.Icc 0 V) :=
  (trialConst V).add (((trialConst rho).mul (cont_b i)).mul trialId)

theorem cont_D (i : Sector) : ContinuousOn (D i) (Set.Icc 0 V) :=
  ((trialConst V).add ((((trialConst (2 * rho)).mul (cont_b i)).add
    ((cont_b i).pow 2)).mul trialId)).add (trialConst (avgVar i))

theorem cont_k (i : Sector) : ContinuousOn (k i) (Set.Icc 0 V) :=
  (cont_B i).div (cont_D i) (fun _ hg => (D_pos i hg).ne')

theorem cont_h (i : Sector) : ContinuousOn (h i) (Set.Icc 0 V) :=
  ((cont_B i).pow 2).div (cont_D i) (fun _ hg => (D_pos i hg).ne')

theorem cont_H : ContinuousOn H (Set.Icc 0 V) := by
  have ca := cont_b .A
  have cb := cont_b .B
  exact ((cont_k .A).mul (cont_k .B)).mul ((trialConst V).add
    ((((trialConst rho).mul (ca.add cb)).add (ca.mul cb)).mul trialId))

theorem cont_p (i : Sector) : ContinuousOn (p i) (Set.Icc 0 V) :=
  (cont_b .C).comp (cont_h i) (fun _ hg => h_mem i hg)

theorem cont_v (i : Sector) : ContinuousOn (v i) (Set.Icc 0 V) :=
  (trialConst V).add (((trialConst rho).mul (cont_p i)).mul (cont_h i))

theorem cont_diagM (i : Sector) : ContinuousOn (diagM i) (Set.Icc 0 V) :=
  ((trialConst V).add ((((trialConst (2 * rho)).mul (cont_p i)).add
    ((cont_p i).pow 2)).mul (cont_h i))).add (trialConst (avgVar .C))

theorem cont_offM : ContinuousOn offM (Set.Icc 0 V) := by
  have ca := cont_p .A
  have cb := cont_p .B
  exact ((trialConst V).add ((trialConst rho).mul
    ((ca.mul (cont_h .A)).add (cb.mul (cont_h .B))))).add ((ca.mul cb).mul cont_H)

theorem cont_detM : ContinuousOn detM (Set.Icc 0 V) :=
  ((cont_diagM .A).mul (cont_diagM .B)).sub (cont_offM.pow 2)

theorem cont_numM : ContinuousOn numM (Set.Icc 0 V) := by
  have ca := cont_v .A
  have cb := cont_v .B
  exact (((ca.pow 2).mul (cont_diagM .B)).add ((cb.pow 2).mul (cont_diagM .A))).sub
    ((((trialConst 2).mul ca).mul cb).mul cont_offM)

theorem cont_gap : ContinuousOn gap (Set.Icc 0 V) :=
  cont_numM.sub (trialId.mul cont_detM)

/- Exact rational evaluations. No numerical approximation is used. -/
set_option maxHeartbeats 2000000 in
theorem gap_zero : 0 < gap 0 := by
  norm_num [gap, numM, detM, diagM, offM, v, p, H, k, h, B, D, stateObs,
    obsVar, b, L, avgVar, privateVar, rho, V]

set_option maxHeartbeats 2000000 in
theorem gap_small : gap (1 / 50) < 0 := by
  norm_num [gap, numM, detM, diagM, offM, v, p, H, k, h, B, D, stateObs,
    obsVar, b, L, avgVar, privateVar, rho, V]

set_option maxHeartbeats 2000000 in
theorem gap_middle : 0 < gap (1 / 5) := by
  norm_num [gap, numM, detM, diagM, offM, v, p, H, k, h, B, D, stateObs,
    obsVar, b, L, avgVar, privateVar, rho, V]

set_option maxHeartbeats 2000000 in
theorem gap_upper : gap V < 0 := by
  norm_num [gap, numM, detM, diagM, offM, v, p, H, k, h, B, D, stateObs,
    obsVar, b, L, avgVar, privateVar, rho, V]

theorem crossing {a b' : ℝ} (ha : 0 ≤ a) (hb : b' ≤ V) (hab : a < b')
    (hs : (gap a < 0 ∧ 0 < gap b') ∨ (0 < gap a ∧ gap b' < 0)) :
    ∃ x ∈ Set.Ioo a b', gap x = 0 := by
  have hc : ContinuousOn gap (Set.Icc a b') :=
    cont_gap.mono (Set.Icc_subset_Icc ha hb)
  have hex : (0 : ℝ) ∈ gap '' Set.Icc a b' := by
    rcases hs with hs | hs
    · exact intermediate_value_Icc hab.le hc ⟨hs.1.le, hs.2.le⟩
    · exact intermediate_value_Icc' hab.le hc ⟨hs.2.le, hs.1.le⟩
  have hna : gap a ≠ 0 := by
    rcases hs with hs | hs
    · exact hs.1.ne
    · exact hs.1.ne'
  have hnb : gap b' ≠ 0 := by
    rcases hs with hs | hs
    · exact hs.2.ne'
    · exact hs.2.ne
  obtain ⟨x, hx, he⟩ := hex
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, he⟩
  · exact fun e => hna ((congrArg gap e).trans he)
  · exact fun e => hnb ((congrArg gap e.symm).trans he)

theorem three_gap_roots :
    (∃ x ∈ Set.Ioo 0 (1 / 50 : ℝ), gap x = 0) ∧
    (∃ y ∈ Set.Ioo (1 / 50 : ℝ) (1 / 5), gap y = 0) ∧
    (∃ z ∈ Set.Ioo (1 / 5 : ℝ) V, gap z = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine crossing ?_ ?_ ?_ (Or.inr ⟨gap_zero, gap_small⟩) <;> norm_num [V]
  · refine crossing ?_ ?_ ?_ (Or.inl ⟨gap_small, gap_middle⟩) <;> norm_num [V]
  · refine crossing ?_ ?_ ?_ (Or.inr ⟨gap_middle, gap_upper⟩) <;> norm_num [V]



/- Normal equations for the two single-input regressions. -/
theorem kD_eq_B (i : Sector) {g : ℝ} (hg : g ∈ Set.Icc 0 V) :
    k i g * D i g = B i g :=
  div_mul_cancel₀ _ (D_pos i hg).ne'

theorem kB_eq_h (i : Sector) (g : ℝ) : k i g * B i g = h i g := by
  unfold k h
  ring

theorem kkD_eq_h (i : Sector) {g : ℝ} (hg : g ∈ Set.Icc 0 V) :
    k i g ^ 2 * D i g = h i g := by
  rw [pow_two, mul_assoc, kD_eq_B i hg, kB_eq_h]

/- A linear combination of the two final normalized actions has coefficients
   u+w on the new state, mix on the intermediate state, and feedback on
   the starting projection. Its four independent noise terms give noiseVar. -/
def load (i : Sector) (g : ℝ) : ℝ := p i g * k i g

def mix (g u w : ℝ) : ℝ := u * load .A g + w * load .B g

def feedback (g u w : ℝ) : ℝ :=
  u * load .A g * b .A g + w * load .B g * b .B g

def noiseVar (g u w : ℝ) : ℝ :=
  (u * load .A g) ^ 2 * avgVar .A + (w * load .B g) ^ 2 * avgVar .B +
    (u ^ 2 + w ^ 2) * avgVar .C

def pairVar (g u w : ℝ) : ℝ :=
  u ^ 2 * diagM .A g + w ^ 2 * diagM .B g + 2 * u * w * offM g

def pairCov (g u w : ℝ) : ℝ := u * v .A g + w * v .B g

theorem v_parts (i : Sector) (g : ℝ) :
    v i g = V + rho * (load i g * B i g) := by
  unfold v stateObs load
  rw [mul_assoc (p i g) (k i g), kB_eq_h]
  ring

theorem diag_parts (i : Sector) {g : ℝ} (hg : g ∈ Set.Icc 0 V) :
    diagM i g = V + 2 * rho * (load i g * B i g) +
      load i g ^ 2 * D i g + avgVar .C := by
  unfold diagM obsVar load
  rw [mul_pow, mul_assoc (p i g ^ 2) (k i g ^ 2), kkD_eq_h i hg,
    mul_assoc (p i g) (k i g), kB_eq_h]
  ring

theorem off_parts (g : ℝ) :
    offM g = V + rho * (load .A g * B .A g + load .B g * B .B g) +
      load .A g * load .B g *
        (V + (rho * (b .A g + b .B g) + b .A g * b .B g) * g) := by
  unfold offM H load
  rw [← kB_eq_h .A g, ← kB_eq_h .B g]
  ring

theorem pairCov_expansion (g u w : ℝ) :
    pairCov g u w = V * (u + w) + rho * (V * mix g u w + rho * g * feedback g u w) := by
  unfold pairCov
  rw [v_parts, v_parts]
  unfold B stateObs mix feedback
  ring

set_option maxHeartbeats 1000000 in
theorem pairVar_expansion {g : ℝ} (hg : g ∈ Set.Icc 0 V) (u w : ℝ) :
    pairVar g u w = V * (u + w) ^ 2 +
      2 * rho * (u + w) * (V * mix g u w + rho * g * feedback g u w) +
      V * mix g u w ^ 2 + 2 * rho * g * mix g u w * feedback g u w +
      g * feedback g u w ^ 2 + noiseVar g u w := by
  unfold pairVar
  rw [diag_parts .A hg, diag_parts .B hg, off_parts]
  unfold B D stateObs obsVar mix feedback noiseVar
  ring

/- The residual variance after projecting a combination on the current
   state is a sum of squares. This identity also bounds the feedback gain. -/
theorem pair_residual {g : ℝ} (hg : g ∈ Set.Icc 0 V) (u w : ℝ) :
    V * pairVar g u w - pairCov g u w ^ 2 =
      g * (V - g) * feedback g u w ^ 2 +
      ((1 - rho ^ 2) * ((V * mix g u w + rho * g * feedback g u w) ^ 2 +
        (g * feedback g u w) ^ 2) + V * noiseVar g u w) := by
  rw [pairVar_expansion hg, pairCov_expansion]
  ring

theorem noiseVar_pos (g : ℝ) {u w : ℝ} (hn : u ≠ 0 ∨ w ≠ 0) :
    0 < noiseVar g u w := by
  have hs : 0 < u ^ 2 + w ^ 2 := by
    rcases hn with hu | hw
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hw)
  unfold noiseVar
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (sq_nonneg _) (avgVar_pos .A).le)
      (mul_nonneg (sq_nonneg _) (avgVar_pos .B).le))
    (mul_pos hs (avgVar_pos .C))

theorem pair_strict {g u w : ℝ} (hg : g ∈ Set.Icc 0 V) (hn : u ≠ 0 ∨ w ≠ 0) :
    g * (V - g) * feedback g u w ^ 2 < V * pairVar g u w - pairCov g u w ^ 2 := by
  rw [pair_residual hg]
  have hr : 0 < 1 - rho ^ 2 := by norm_num [rho]
  exact lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos
    (mul_nonneg hr.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_pos V_pos (noiseVar_pos g hn)))

theorem pairVar_pos {g u w : ℝ} (hg : g ∈ Set.Icc 0 V) (hn : u ≠ 0 ∨ w ≠ 0) :
    0 < pairVar g u w := by
  have h := pair_strict hg hn
  have h0 := mul_nonneg (mul_nonneg hg.1 (sub_nonneg.mpr hg.2))
    (sq_nonneg (feedback g u w))
  have hp : 0 < V * pairVar g u w :=
    lt_of_le_of_lt (sq_nonneg _) (sub_pos.mp (lt_of_le_of_lt h0 h))
  by_contra hh
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos V_pos.le (le_of_not_gt hh))) hp

theorem diagA_pos {g : ℝ} (hg : g ∈ Set.Icc 0 V) : 0 < diagM .A g := by
  have hp := pairVar_pos (u := 1) (w := 0) hg (Or.inl one_ne_zero)
  simpa [pairVar] using hp

theorem detM_pos {g : ℝ} (hg : g ∈ Set.Icc 0 V) : 0 < detM g := by
  have ha := diagA_pos hg
  have hp := pairVar_pos (u := -offM g) (w := diagM .A g) hg (Or.inr ha.ne')
  have he : pairVar g (-offM g) (diagM .A g) = diagM .A g * detM g := by
    unfold pairVar detM
    ring
  rw [he] at hp
  by_contra hh
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hh))) hp

/- The actual coefficients of the two-input regression. -/
def rA (g : ℝ) : ℝ := (v .A g * diagM .B g - v .B g * offM g) / detM g

def rB (g : ℝ) : ℝ := (v .B g * diagM .A g - v .A g * offM g) / detM g

theorem paired_normal_A {g : ℝ} (hg : g ∈ Set.Icc 0 V) :
    rA g * diagM .A g + rB g * offM g = v .A g := by
  unfold rA rB
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (detM_pos hg).ne']
  unfold detM
  ring

theorem paired_normal_B {g : ℝ} (hg : g ∈ Set.Icc 0 V) :
    rA g * offM g + rB g * diagM .B g = v .B g := by
  unfold rA rB
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (detM_pos hg).ne']
  unfold detM
  ring

theorem paired_cov_formula (g : ℝ) :
    pairCov g (rA g) (rB g) = numM g / detM g := by
  unfold pairCov rA rB numM
  ring

theorem paired_var_eq_cov {g : ℝ} (hg : g ∈ Set.Icc 0 V) :
    pairVar g (rA g) (rB g) = pairCov g (rA g) (rB g) := by
  calc
    _ = rA g * (rA g * diagM .A g + rB g * offM g) +
        rB g * (rA g * offM g + rB g * diagM .B g) := by
      unfold pairVar
      ring
    _ = _ := by
      unfold pairCov
      rw [paired_normal_A hg, paired_normal_B hg]

structure Root where
  g : ℝ
  mem : g ∈ Set.Ioo 0 V
  eqn : gap g = 0

theorem Root.closed (R : Root) : R.g ∈ Set.Icc 0 V := ⟨R.mem.1.le, R.mem.2.le⟩

theorem Root.cov_fixed (R : Root) : pairCov R.g (rA R.g) (rB R.g) = R.g := by
  rw [paired_cov_formula, div_eq_iff (detM_pos R.closed).ne']
  exact sub_eq_zero.mp R.eqn

theorem Root.var_fixed (R : Root) : pairVar R.g (rA R.g) (rB R.g) = R.g := by
  rw [paired_var_eq_cov R.closed, R.cov_fixed]

theorem Root.nonzero (R : Root) : rA R.g ≠ 0 ∨ rB R.g ≠ 0 := by
  by_cases ha : rA R.g = 0
  · right
    intro hb
    have hc := R.cov_fixed
    rw [pairCov, ha, hb, zero_mul, zero_mul, add_zero] at hc
    exact R.mem.1.ne hc
  · exact Or.inl ha

def Root.gain (R : Root) : ℝ := feedback R.g (rA R.g) (rB R.g)

/- Scalar stability suffices for solving the two-date recursion, since the
   state equation is autonomous and its own coefficient is already stable. -/
theorem Root.stable (R : Root) : |R.gain| < 1 := by
  have h : R.g * (V - R.g) * R.gain ^ 2 < V * R.g - R.g ^ 2 := by
    have hh := pair_strict R.closed R.nonzero
    rw [R.cov_fixed, R.var_fixed] at hh
    exact hh
  have hp : 0 < R.g * (V - R.g) := mul_pos R.mem.1 (sub_pos.mpr R.mem.2)
  have hs : R.gain ^ 2 < 1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h]
  rw [abs_lt]
  constructor
  · nlinarith only [hs, sq_nonneg (R.gain + 1)]
  · nlinarith only [hs, sq_nonneg (R.gain - 1)]

theorem three_roots : ∃ R S T : Root, R.g < S.g ∧ S.g < T.g := by
  obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩, ⟨z, hz, ez⟩⟩ := three_gap_roots
  have hxy := lt_trans hx.2 hy.1
  have hyz := lt_trans hy.2 hz.1
  have hy0 := lt_trans hx.1 hxy
  have hyV := lt_trans hyz hz.2
  exact ⟨⟨x, ⟨hx.1, lt_trans hxy hyV⟩, ex⟩, ⟨y, ⟨hy0, hyV⟩, ey⟩,
    ⟨z, ⟨lt_trans hy0 hyz, hz.2⟩, ez⟩, hxy, hyz⟩

theorem different_private_weights (R S : Root) (hrs : R.g < S.g) :
    weight .A R.g ≠ weight .A S.g := by
  intro he
  exact hrs.ne (weight_injective .A R.closed.2 S.closed.2 he)

/- Private Bayesian update and the actual memory-one strategy. The same
   formulas act on scalars and on vectors of centered random variables. -/
theorem weight_balance (i : Sector) {g : ℝ} (hg : g ≤ V) :
    weight i g * (L g + privateVar i) = L g :=
  div_mul_cancel₀ _ (add_pos (L_pos hg) (privateVar_pos i)).ne'

theorem weight_b (i : Sector) {g : ℝ} (hg : g ≤ V) :
    weight i g * b i g = (1 - weight i g) * rho := by
  have hl := (L_pos hg).ne'
  have hd := (add_pos (L_pos hg) (privateVar_pos i)).ne'
  unfold weight b
  field_simp <;> ring

def level (g : ℝ) : Sector → ℝ
  | .A => g
  | .B => g
  | .C => h .A g
  | .D => h .B g

theorem level_mem {g : ℝ} (hg : g ∈ Set.Icc 0 V) (i : Sector) :
    level g i ∈ Set.Icc 0 V := by
  cases i with
  | A => exact hg
  | B => exact hg
  | C => exact h_mem .A hg
  | D => exact h_mem .B hg

section LinearRules
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def estimate (i : Sector) (g : ℝ) (s x : E) : E :=
  weight i g • s + ((1 - weight i g) * rho) • x

theorem estimate_normalized (i : Sector) {g : ℝ} (hg : g ≤ V) (s x : E) :
    estimate i g s x = weight i g • (s + b i g • x) := by
  unfold estimate
  rw [smul_add, smul_smul, weight_b i hg]

def meanVec (f : Member → E) : E := ∑ j, (1 / 2000 : ℝ) • f j

theorem meanVec_const (x : E) : meanVec (fun _ => x) = x := by
  unfold meanVec
  rw [← Finset.sum_smul, averaging_mass, one_smul]

theorem meanVec_add (f d : Member → E) :
    meanVec (fun j => f j + d j) = meanVec f + meanVec d := by
  simp only [meanVec, smul_add, Finset.sum_add_distrib]

theorem meanVec_smul (c : ℝ) (f : Member → E) :
    meanVec (fun j => c • f j) = c • meanVec f := by
  unfold meanVec
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)

theorem recover_normalized_average (i : Sector) {g : ℝ} (hg : g ≤ V)
    (θ x : E) (ε : Member → E) :
    (weight i g)⁻¹ • meanVec (fun j => estimate i g (θ + ε j) x) =
      θ + b i g • x + meanVec ε := by
  simp only [estimate_normalized i hg]
  rw [meanVec_smul, smul_smul, inv_mul_cancel₀ (weight_pos i hg).ne', one_smul]
  rw [meanVec_add, meanVec_add, meanVec_const, meanVec_const]
  exact add_right_comm _ _ _

def readGroup (g : ℝ) (a : Site → E) (i : Sector) : E :=
  (weight i (level g i))⁻¹ • meanVec (fun j => a (i, j))

def social (g : ℝ) (a : Site → E) : Sector → E
  | .A => rA g • readGroup g a .C + rB g • readGroup g a .D
  | .B => rA g • readGroup g a .C + rB g • readGroup g a .D
  | .C => k .A g • readGroup g a .A
  | .D => k .B g • readGroup g a .B

theorem readGroup_add (g : ℝ) (a d : Site → E) (i : Sector) :
    readGroup g (a + d) i = readGroup g a i + readGroup g d i := by
  simp only [readGroup, Pi.add_apply, meanVec_add, smul_add]

theorem readGroup_smul (g c : ℝ) (a : Site → E) (i : Sector) :
    readGroup g (c • a) i = c • readGroup g a i := by
  simp only [readGroup, Pi.smul_apply, meanVec_smul]
  rw [smul_comm]

theorem social_add (g : ℝ) (a d : Site → E) (i : Sector) :
    social g (a + d) i = social g a i + social g d i := by
  cases i <;> simp only [social, readGroup_add, smul_add] <;> rw [add_add_add_comm]

theorem social_smul (g c : ℝ) (a : Site → E) (i : Sector) :
    social g (c • a) i = c • social g a i := by
  cases i <;> simp only [social, readGroup_smul, smul_add, smul_smul, mul_comm c]

/- The second input is the preceding cohort's action profile. Locality
   below proves that unobserved entries of that profile are irrelevant. -/
def strategy (g : ℝ) (i : Site) : (E × (Site → E)) →ₗ[ℝ] E where
  toFun data := estimate i.1 (level g i.1) data.1 (social g data.2 i.1)
  map_add' := by
    intro x y
    change estimate i.1 (level g i.1) (x.1 + y.1) (social g (x.2 + y.2) i.1) =
      estimate i.1 (level g i.1) x.1 (social g x.2 i.1) +
      estimate i.1 (level g i.1) y.1 (social g y.2 i.1)
    rw [social_add]
    unfold estimate
    rw [smul_add, smul_add, add_add_add_comm]
  map_smul' := by
    intro c x
    change estimate i.1 (level g i.1) (c • x.1) (social g (c • x.2) i.1) =
      c • estimate i.1 (level g i.1) x.1 (social g x.2 i.1)
    rw [social_smul]
    unfold estimate
    rw [smul_add, smul_comm c, smul_comm c]

theorem strategy_local (g : ℝ) (i : Site) (s : E) (a d : Site → E)
    (ha : ∀ j, Observes i j → a j = d j) :
    strategy g i (s, a) = strategy g i (s, d) := by
  have hr : ∀ q ∈ sources i.1, readGroup g a q = readGroup g d q := by
    intro q hq
    have he : (fun j : Member => a (q, j)) = (fun j => d (q, j)) :=
      funext fun j => ha (q, j) hq
    unfold readGroup
    rw [he]
  have hs : social g a i.1 = social g d i.1 := by
    generalize i.1 = q at hr ⊢
    cases q with
    | A => simp only [social, hr .C (by simp [sources]), hr .D (by simp [sources])]
    | B => simp only [social, hr .C (by simp [sources]), hr .D (by simp [sources])]
    | C => simp only [social, hr .A (by simp [sources])]
    | D => simp only [social, hr .B (by simp [sources])]
  change estimate i.1 (level g i.1) s (social g a i.1) =
    estimate i.1 (level g i.1) s (social g d i.1)
  rw [hs]

end LinearRules

section Projection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Orthogonality conditions in a real inner product space. For centered
   square-integrable random variables the inner product is covariance. -/
theorem estimate_signal_orthogonal (i : Sector) {g : ℝ} (hg : g ≤ V)
    (θ x ε : E) (htt : inner ℝ θ θ = V) (hxt : inner ℝ x θ = rho * g)
    (hte : inner ℝ θ ε = 0) (hxe : inner ℝ x ε = 0)
    (hee : inner ℝ ε ε = privateVar i) :
    inner ℝ (θ - estimate i g (θ + ε) x) (θ + ε) = 0 := by
  have het : inner ℝ ε θ = 0 := by rw [real_inner_comm]; exact hte
  simp only [estimate, inner_sub_left, inner_add_left, inner_add_right,
    real_inner_smul_left, htt, hxt, hte, hxe, hee, het]
  have hw := weight_balance i hg
  unfold L at hw
  linarith only [hw]

theorem estimate_social_orthogonal (i : Sector) (g : ℝ) (θ x ε z : E)
    (htz : inner ℝ θ z = rho * inner ℝ x z) (hez : inner ℝ ε z = 0) :
    inner ℝ (θ - estimate i g (θ + ε) x) z = 0 := by
  simp only [estimate, inner_sub_left, inner_add_left, real_inner_smul_left, htz, hez]
  ring

theorem estimate_fresh_noise (i : Sector) (g : ℝ) (θ x ε : E)
    (hte : inner ℝ θ ε = 0) (hxe : inner ℝ x ε = 0)
    (hee : inner ℝ ε ε = privateVar i) :
    inner ℝ (estimate i g (θ + ε) x) ε = weight i g * privateVar i := by
  simp only [estimate, inner_add_left, real_inner_smul_left, hte, hxe, hee]
  ring

theorem different_estimates (R S : Root) (hrs : R.g < S.g) (θ x y ε : E)
    (hte : inner ℝ θ ε = 0) (hxe : inner ℝ x ε = 0) (hye : inner ℝ y ε = 0)
    (hee : inner ℝ ε ε = privateVar .A) :
    estimate .A R.g (θ + ε) x ≠ estimate .A S.g (θ + ε) y := by
  intro he
  have hc := congrArg (fun z : E => inner ℝ z ε) he
  change inner ℝ (estimate .A R.g (θ + ε) x) ε =
    inner ℝ (estimate .A S.g (θ + ε) y) ε at hc
  rw [estimate_fresh_noise .A R.g θ x ε hte hxe hee,
    estimate_fresh_noise .A S.g θ y ε hte hye hee] at hc
  exact different_private_weights R S hrs (mul_right_cancel₀ (privateVar_pos .A).ne' hc)

theorem mean_noise_one (i : Sector) (ε : Member → E)
    (he : ∀ j l, inner ℝ (ε j) (ε l) = if j = l then privateVar i else 0)
    (l : Member) : inner ℝ (meanVec ε) (ε l) = avgVar i := by
  unfold meanVec
  rw [sum_inner, Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
  · rw [real_inner_smul_left, he, if_pos rfl]
    unfold avgVar
    ring
  · intro j _ hj
    rw [real_inner_smul_left, he, if_neg hj, mul_zero]

theorem mean_noise_self (i : Sector) (ε : Member → E)
    (he : ∀ j l, inner ℝ (ε j) (ε l) = if j = l then privateVar i else 0) :
    inner ℝ (meanVec ε) (meanVec ε) = avgVar i := by
  calc
    _ = ∑ j : Member, (1 / 2000 : ℝ) * inner ℝ (meanVec ε) (ε j) := by
      simp only [meanVec, inner_sum, real_inner_smul_right]
    _ = _ := by
      simp only [mean_noise_one i ε he]
      rw [← Finset.sum_mul, averaging_mass, one_mul]

/- A residual orthogonal to the normalized average is orthogonal to each
   individual report whenever it is orthogonal to the noise contrasts. -/
theorem individual_orthogonal (i : Sector) {g : ℝ} (hg : g ≤ V)
    (z θ x : E) (ε : Member → E) (j : Member)
    (hm : inner ℝ z (θ + b i g • x + meanVec ε) = 0)
    (hc : inner ℝ z (ε j) = inner ℝ z (meanVec ε)) :
    inner ℝ z (estimate i g (θ + ε j) x) = 0 := by
  rw [estimate_normalized i hg]
  simp only [inner_add_right, real_inner_smul_right] at hm ⊢
  rw [hc, add_right_comm _ (inner ℝ z (meanVec ε)), hm, mul_zero]

end Projection
end
end FE189



namespace FE189
noncomputable section

/- A one-sided space of causal linear filters. The isometry moves a filter
   back by one date. Today's shocks are orthogonal to its entire range. -/
structure ShockSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  lag : E →ₗᵢ[ℝ] E
  u : E
  ε : Sector → Member → E
  uu : inner ℝ u u = 1
  u_lag : ∀ z, inner ℝ u (lag z) = 0
  ε_lag : ∀ i j z, inner ℝ (ε i j) (lag z) = 0
  ε_u : ∀ i j, inner ℝ (ε i j) u = 0
  εε : ∀ i j a d, inner ℝ (ε i a) (ε j d) =
    if (i, a) = (j, d) then privateVar i else 0

section Filters
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Scalar stability gives an actual vector solving the causal feedback
   equation in any complete filter space. -/
theorem stable_filter [CompleteSpace E] (T : E →ₗᵢ[ℝ] E) (q : ℝ)
    (hq : |q| < 1) (z : E) : ∃ x : E, x = z + q • T x := by
  let a : ℕ → E := Nat.rec (motive := fun _ => E) z (fun _ y => q • T y)
  have ha : ∀ n : ℕ, ‖a n‖ = |q| ^ n * ‖z‖ := by
    intro n
    induction n with
    | zero =>
      change ‖z‖ = |q| ^ 0 * ‖z‖
      rw [pow_zero, one_mul]
    | succ n ih =>
      change ‖q • T (a n)‖ = |q| ^ (n + 1) * ‖z‖
      rw [norm_smul, Real.norm_eq_abs, T.norm_map, ih, pow_succ]
      ring
  have hs : Summable a := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (abs_nonneg q) hq).mul_right ‖z‖) ?_
    intro n
    exact (ha n).le
  have hm : HasSum (fun n => T (a n)) (T (∑' n, a n)) :=
    hs.hasSum.map T.toLinearMap.toAddMonoidHom T.continuous
  have ht : HasSum (fun n => a (n + 1)) (q • T (∑' n, a n)) :=
    hm.const_smul q
  refine ⟨∑' n, a n, ?_⟩
  exact hs.tsum_eq_zero_add.trans (congrArg (fun y => z + y) ht.tsum_eq)

namespace ShockSpace
variable (W : ShockSpace E)

theorem lag_inner (x y : E) : inner ℝ (W.lag x) (W.lag y) = inner ℝ x y :=
  W.lag.inner_map_map x y

theorem lag_u (x : E) : inner ℝ (W.lag x) W.u = 0 := by
  rw [real_inner_comm, W.u_lag]

theorem lag_ε (x : E) (i : Sector) (j : Member) :
    inner ℝ (W.lag x) (W.ε i j) = 0 := by
  rw [real_inner_comm, W.ε_lag]

theorem u_ε (i : Sector) (j : Member) : inner ℝ W.u (W.ε i j) = 0 := by
  rw [real_inner_comm, W.ε_u]

theorem ε_same (i : Sector) (a d : Member) :
    inner ℝ (W.ε i a) (W.ε i d) = if a = d then privateVar i else 0 := by
  rw [W.εε]
  simp

def avg (i : Sector) : E := meanVec (W.ε i)

theorem avg_lag (i : Sector) (x : E) : inner ℝ (W.avg i) (W.lag x) = 0 := by
  simp only [avg, meanVec, sum_inner, real_inner_smul_left, W.ε_lag, mul_zero,
    Finset.sum_const_zero]

theorem lag_avg (x : E) (i : Sector) : inner ℝ (W.lag x) (W.avg i) = 0 := by
  rw [real_inner_comm, W.avg_lag]

theorem avg_u (i : Sector) : inner ℝ (W.avg i) W.u = 0 := by
  simp only [avg, meanVec, sum_inner, real_inner_smul_left, W.ε_u, mul_zero,
    Finset.sum_const_zero]

theorem avg_ε (i j : Sector) (d : Member) :
    inner ℝ (W.avg i) (W.ε j d) = if i = j then avgVar i else 0 := by
  by_cases hij : i = j
  · subst j
    simpa only [avg, ↓reduceIte] using mean_noise_one i (W.ε i) (W.ε_same i) d
  · simp only [hij, ↓reduceIte]
    unfold avg meanVec
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro a _
    rw [real_inner_smul_left, W.εε]
    simp [hij]

theorem avg_inner (i j : Sector) :
    inner ℝ (W.avg i) (W.avg j) = if i = j then avgVar i else 0 := by
  calc
    _ = ∑ d : Member, (1 / 2000 : ℝ) * inner ℝ (W.avg i) (W.ε j d) := by
      simp only [avg, meanVec, inner_sum, real_inner_smul_right]
    _ = _ := by
      simp only [W.avg_ε]
      rw [← Finset.sum_mul, averaging_mass, one_mul]

/- The first stage uses the preceding joint projection x. The second
   stage uses the preceding single-group projection mid. Both stages
   describe actions at the same current date in stationary coordinates. -/
def early (g : ℝ) (θ x : E) (i : Sector) : E :=
  θ + b i g • W.lag x + W.avg i

def mid (g : ℝ) (θ x : E) (i : Sector) : E :=
  k i g • W.early g θ x i

def late (g : ℝ) (θ x : E) (i q : Sector) : E :=
  θ + p i g • W.lag (W.mid g θ x i) + W.avg q

def output (g : ℝ) (θ x : E) : E :=
  rA g • W.late g θ x .A .C + rB g • W.late g θ x .B .D

theorem output_affine (g : ℝ) (θ x : E) :
    W.output g θ x = W.output g θ 0 + feedback g (rA g) (rB g) • W.lag (W.lag x) := by
  have hl (i q : Sector) : W.late g θ x i q = W.late g θ 0 i q +
      (load i g * b i g) • W.lag (W.lag x) := by
    have he : W.early g θ x i = W.early g θ 0 i + b i g • W.lag x := by
      simp only [early, map_zero, smul_zero, add_zero]
      exact add_right_comm _ _ _
    simp only [late, mid, he, smul_add, map_add, map_smul, smul_smul, load, mul_assoc]
    rw [← add_assoc θ, add_right_comm (θ + _)]
  unfold output
  rw [hl .A .C, hl .B .D, smul_add, smul_add, add_add_add_comm]
  simp only [feedback, add_smul, smul_smul, mul_assoc]

theorem exists_state [CompleteSpace E] : ∃ θ : E, θ = W.u + rho • W.lag θ := by
  exact stable_filter W.lag rho (by rw [abs_of_pos rho_pos]; exact rho_lt_one) W.u

theorem exists_projection [CompleteSpace E] (R : Root) (θ : E) :
    ∃ x : E, x = W.output R.g θ x := by
  obtain ⟨x, hx⟩ := stable_filter (W.lag.comp W.lag) R.gain R.stable
    (W.output R.g θ 0)
  refine ⟨x, ?_⟩
  rw [W.output_affine R.g θ x]
  exact hx

end ShockSpace

/- The two fixed point equations are vector equations. No covariance
   of the endogenous projection is assumed in this definition. -/
structure FilterSol (W : ShockSpace E) (R : Root) where
  θ : E
  x : E
  state_eq : θ = W.u + rho • W.lag θ
  x_eq : x = W.output R.g θ x

theorem simultaneous_filters [CompleteSpace E] (W : ShockSpace E) :
    ∃ θ : E, ∀ R : Root, ∃ P : FilterSol W R, P.θ = θ := by
  obtain ⟨θ, hθ⟩ := W.exists_state
  refine ⟨θ, fun R => ?_⟩
  obtain ⟨x, hx⟩ := W.exists_projection R θ
  exact ⟨⟨θ, x, hθ, hx⟩, rfl⟩

namespace FilterSol
variable {W : ShockSpace E} {R : Root} (P : FilterSol W R)

theorem state_var : inner ℝ P.θ P.θ = V := by
  have he : inner ℝ P.θ P.θ =
      inner ℝ (W.u + rho • W.lag P.θ) (W.u + rho • W.lag P.θ) :=
    congrArg (fun z : E => inner ℝ z z) P.state_eq
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, W.uu, W.u_lag, W.lag_u, W.lag_inner] at he
  unfold rho at he
  unfold V
  linarith only [he]

theorem state_lag (z : E) : inner ℝ P.θ (W.lag z) = rho * inner ℝ P.θ z := by
  calc
    _ = inner ℝ (W.u + rho • W.lag P.θ) (W.lag z) :=
      congrArg (fun y : E => inner ℝ y (W.lag z)) P.state_eq
    _ = _ := by rw [inner_add_left, W.u_lag, real_inner_smul_left, W.lag_inner, zero_add]

theorem lag_state (z : E) : inner ℝ (W.lag z) P.θ = rho * inner ℝ z P.θ := by
  rw [real_inner_comm, P.state_lag]
  exact congrArg (fun a : ℝ => rho * a) (real_inner_comm _ _)

theorem state_ε (i : Sector) (j : Member) : inner ℝ P.θ (W.ε i j) = 0 := by
  rw [P.state_eq, inner_add_left, W.u_ε, real_inner_smul_left, W.lag_ε, mul_zero, add_zero]

theorem avg_state (i : Sector) : inner ℝ (W.avg i) P.θ = 0 := by
  rw [P.state_eq, inner_add_right, W.avg_u, real_inner_smul_right, W.avg_lag,
    mul_zero, add_zero]

theorem state_avg (i : Sector) : inner ℝ P.θ (W.avg i) = 0 := by
  rw [real_inner_comm, P.avg_state]

theorem early_state (i : Sector) :
    inner ℝ (W.early R.g P.θ P.x i) P.θ =
      V + rho * b i R.g * inner ℝ P.x P.θ := by
  simp only [ShockSpace.early, inner_add_left, real_inner_smul_left, P.state_var,
    P.lag_state, P.avg_state]
  ring

theorem late_state_raw (i q : Sector) :
    inner ℝ (W.late R.g P.θ P.x i q) P.θ =
      V + rho * load i R.g * (V + rho * b i R.g * inner ℝ P.x P.θ) := by
  simp only [ShockSpace.late, ShockSpace.mid, inner_add_left, real_inner_smul_left,
    P.state_var, P.lag_state, P.avg_state, P.early_state, load]
  ring

theorem x_inner (z : E) : inner ℝ P.x z =
    rA R.g * inner ℝ (W.late R.g P.θ P.x .A .C) z +
    rB R.g * inner ℝ (W.late R.g P.θ P.x .B .D) z := by
  calc
    _ = inner ℝ (W.output R.g P.θ P.x) z :=
      congrArg (fun y : E => inner ℝ y z) P.x_eq
    _ = _ := by
      rw [ShockSpace.output, inner_add_left, real_inner_smul_left, real_inner_smul_left]

/- Uniqueness of the scalar cross-moment recursion identifies the actual
   covariance with the trial parameter. -/
theorem x_cov : inner ℝ P.x P.θ = R.g := by
  have he := P.x_inner P.θ
  rw [P.late_state_raw, P.late_state_raw] at he
  have hc := R.cov_fixed
  rw [pairCov_expansion] at hc
  have hz : (1 - rho ^ 2 * R.gain) * (inner ℝ P.x P.θ - R.g) = 0 := by
    unfold mix feedback at hc
    unfold Root.gain feedback
    linarith only [he, hc]
  have hp : 0 < 1 - rho ^ 2 * R.gain := by
    unfold rho
    linarith only [(abs_lt.mp R.stable).2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp.ne')

theorem state_early (i : Sector) :
    inner ℝ P.θ (W.early R.g P.θ P.x i) = B i R.g := by
  rw [real_inner_comm, P.early_state, P.x_cov]
  rfl

theorem state_mid (i : Sector) :
    inner ℝ P.θ (W.mid R.g P.θ P.x i) = h i R.g := by
  rw [ShockSpace.mid, real_inner_smul_right, P.state_early, kB_eq_h]

theorem mid_state (i : Sector) :
    inner ℝ (W.mid R.g P.θ P.x i) P.θ = h i R.g := by
  rw [real_inner_comm, P.state_mid]

theorem state_late (i q : Sector) :
    inner ℝ P.θ (W.late R.g P.θ P.x i q) = v i R.g := by
  rw [real_inner_comm, P.late_state_raw, P.x_cov, v_parts]
  simp only [B, stateObs, mul_assoc]

theorem early_cross (i j : Sector) :
    inner ℝ (W.early R.g P.θ P.x i) (W.early R.g P.θ P.x j) =
      V + rho * (b i R.g + b j R.g) * R.g +
        b i R.g * b j R.g * inner ℝ P.x P.x +
        (if i = j then avgVar i else 0) := by
  have ht : inner ℝ P.θ P.x = R.g := by rw [real_inner_comm, P.x_cov]
  simp only [ShockSpace.early, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, P.state_var, P.state_lag, P.lag_state, P.x_cov, ht,
    P.state_avg, P.avg_state, W.lag_avg, W.avg_lag, W.lag_inner, W.avg_inner]
  ring

theorem early_diag (i : Sector) :
    inner ℝ (W.early R.g P.θ P.x i) (W.early R.g P.θ P.x i) =
      D i R.g + b i R.g ^ 2 * (inner ℝ P.x P.x - R.g) := by
  rw [P.early_cross]
  simp only [↓reduceIte, D, obsVar]
  ring

theorem late_cross (i j q s : Sector) :
    inner ℝ (W.late R.g P.θ P.x i q) (W.late R.g P.θ P.x j s) =
      V + rho * (p i R.g * h i R.g + p j R.g * h j R.g) +
        load i R.g * load j R.g *
          inner ℝ (W.early R.g P.θ P.x i) (W.early R.g P.θ P.x j) +
        (if q = s then avgVar q else 0) := by
  simp only [ShockSpace.late, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, P.state_var, P.state_lag, P.lag_state, P.state_mid,
    P.mid_state, P.state_avg, P.avg_state, W.lag_avg, W.avg_lag, W.lag_inner,
    W.avg_inner]
  unfold ShockSpace.mid load
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem late_diag (i q : Sector) (hq : avgVar q = avgVar .C) :
    inner ℝ (W.late R.g P.θ P.x i q) (W.late R.g P.θ P.x i q) =
      diagM i R.g + (load i R.g * b i R.g) ^ 2 * (inner ℝ P.x P.x - R.g) := by
  rw [P.late_cross, P.early_diag, diag_parts i R.closed, ← kB_eq_h i R.g]
  simp only [↓reduceIte, hq, load]
  ring

theorem late_off :
    inner ℝ (W.late R.g P.θ P.x .A .C) (W.late R.g P.θ P.x .B .D) =
      offM R.g + (load .A R.g * b .A R.g) * (load .B R.g * b .B R.g) *
        (inner ℝ P.x P.x - R.g) := by
  rw [P.late_cross, P.early_cross]
  simp [offM, H, load]
  ring

/- The variance discrepancy propagates by the square of the feedback
   coefficient. Stability forces it to vanish. -/
set_option maxHeartbeats 600000 in
theorem x_var : inner ℝ P.x P.x = R.g := by
  have ho : inner ℝ (W.late R.g P.θ P.x .B .D) (W.late R.g P.θ P.x .A .C) =
      offM R.g + (load .A R.g * b .A R.g) * (load .B R.g * b .B R.g) *
        (inner ℝ P.x P.x - R.g) := by
    rw [real_inner_comm]
    exact P.late_off
  have he : inner ℝ P.x P.x = pairVar R.g (rA R.g) (rB R.g) +
      R.gain ^ 2 * (inner ℝ P.x P.x - R.g) := by
    calc
      _ = inner ℝ (W.output R.g P.θ P.x) (W.output R.g P.θ P.x) :=
        congrArg (fun z : E => inner ℝ z z) P.x_eq
      _ = _ := by
        simp only [ShockSpace.output, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, P.late_diag .A .C rfl,
          P.late_diag .B .D rfl, P.late_off, ho]
        unfold pairVar Root.gain feedback
        ring
  rw [R.var_fixed] at he
  have hs := abs_lt.mp R.stable
  have hp : 0 < 1 - R.gain ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hs.1)]
  have hz : (1 - R.gain ^ 2) * (inner ℝ P.x P.x - R.g) = 0 := by
    linarith only [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp.ne')

theorem early_orthogonal (i : Sector) :
    inner ℝ (P.θ - W.mid R.g P.θ P.x i) (W.early R.g P.θ P.x i) = 0 := by
  rw [inner_sub_left, P.state_early, ShockSpace.mid, real_inner_smul_left,
    P.early_diag, P.x_var, sub_self, mul_zero, add_zero, kD_eq_B i R.closed, sub_self]

theorem late_orthogonal :
    inner ℝ (P.θ - P.x) (W.late R.g P.θ P.x .A .C) = 0 ∧
    inner ℝ (P.θ - P.x) (W.late R.g P.θ P.x .B .D) = 0 := by
  have ha := P.late_diag .A .C rfl
  have hb := P.late_diag .B .D rfl
  have ho := P.late_off
  rw [P.x_var, sub_self, mul_zero, add_zero] at ha hb ho
  have ho' : inner ℝ (W.late R.g P.θ P.x .B .D) (W.late R.g P.θ P.x .A .C) =
      offM R.g := by rw [real_inner_comm]; exact ho
  constructor
  · rw [inner_sub_left, P.state_late, P.x_inner, ha, ho', paired_normal_A R.closed,
      sub_self]
  · rw [inner_sub_left, P.state_late, P.x_inner, ho, hb, paired_normal_B R.closed,
      sub_self]

end FilterSol
end Filters
end
end FE189


namespace FE189
noncomputable section

section IndividualReports
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace FilterSol
variable {W : ShockSpace E} {R : Root} (P : FilterSol W R)

/- The prior is stored at the date of the observed reports. Its lag
   supplies the social part of the next cohort's estimator. -/
def prior : Sector → E
  | .A => P.x
  | .B => P.x
  | .C => W.mid R.g P.θ P.x .A
  | .D => W.mid R.g P.θ P.x .B

def signal (i : Site) : E := P.θ + W.ε i.1 i.2

def action (i : Site) : E :=
  estimate i.1 (level R.g i.1) (P.signal i) (W.lag (P.prior i.1))

def normalized (q : Sector) : E :=
  P.θ + b q (level R.g q) • W.lag (P.prior q) + W.avg q

theorem normalized_read (q : Sector) :
    readGroup R.g P.action q = P.normalized q := by
  exact recover_normalized_average q (level_mem R.closed q).2 P.θ
    (W.lag (P.prior q)) (W.ε q)

theorem social_now (q : Sector) : social R.g P.action q = P.prior q := by
  cases q with
  | A =>
    rw [social, P.normalized_read, P.normalized_read]
    exact P.x_eq.symm
  | B =>
    rw [social, P.normalized_read, P.normalized_read]
    exact P.x_eq.symm
  | C =>
    rw [social, P.normalized_read]
    rfl
  | D =>
    rw [social, P.normalized_read]
    rfl

theorem lag_social (q : Sector) :
    social R.g (fun j => W.lag (P.action j)) q = W.lag (P.prior q) := by
  rw [← P.social_now q]
  cases q <;> simp only [social, readGroup, meanVec, map_sum, map_smul, map_add]

/- This equation uses the same strategy at every date and the preceding
   reports themselves, with their actual individual private noises. -/
theorem implements (i : Site) :
    P.action i = strategy R.g i (P.signal i, fun j => W.lag (P.action j)) := by
  exact congrArg (estimate i.1 (level R.g i.1) (P.signal i)) (P.lag_social i.1).symm

theorem prior_state (q : Sector) :
    inner ℝ (P.prior q) P.θ = level R.g q := by
  cases q with
  | A => exact P.x_cov
  | B => exact P.x_cov
  | C => exact P.mid_state .A
  | D => exact P.mid_state .B

theorem prior_orthogonal (q s : Sector) (hs : s ∈ sources q) :
    inner ℝ (P.θ - P.prior q) (P.normalized s) = 0 := by
  cases q with
  | A =>
    simp only [sources, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact P.late_orthogonal.1
    · exact P.late_orthogonal.2
  | B =>
    simp only [sources, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact P.late_orthogonal.1
    · exact P.late_orthogonal.2
  | C =>
    simp only [sources, Finset.mem_singleton] at hs
    subst s
    exact P.early_orthogonal .A
  | D =>
    simp only [sources, Finset.mem_singleton] at hs
    subst s
    exact P.early_orthogonal .B

/- Orthogonality to all contemporaneous within-sector noise contrasts
   follows from the isometry's fresh-shock conditions. -/
theorem normalized_contrast (s i : Sector) (j : Member) :
    inner ℝ (P.normalized s) (W.ε i j) = inner ℝ (P.normalized s) (W.avg i) := by
  simp only [normalized, inner_add_left, real_inner_smul_left, P.state_ε,
    P.state_avg, W.lag_ε, W.lag_avg, W.avg_ε, W.avg_inner]

theorem prior_contrast (q i : Sector) (j : Member) :
    inner ℝ (P.prior q) (W.ε i j) = inner ℝ (P.prior q) (W.avg i) := by
  rw [← P.social_now q]
  cases q <;> simp only [social, P.normalized_read, inner_add_left,
    real_inner_smul_left, P.normalized_contrast]

theorem prior_action_orthogonal (i j : Site) (hj : Observes i j) :
    inner ℝ (P.θ - P.prior i.1) (P.action j) = 0 := by
  refine individual_orthogonal j.1 (level_mem R.closed j.1).2
    (P.θ - P.prior i.1) P.θ (W.lag (P.prior j.1)) (W.ε j.1) j.2
    (P.prior_orthogonal i.1 j.1 hj) ?_
  change inner ℝ (P.θ - P.prior i.1) (W.ε j.1 j.2) =
    inner ℝ (P.θ - P.prior i.1) (W.avg j.1)
  rw [inner_sub_left, inner_sub_left, P.state_ε, P.state_avg, P.prior_contrast]

theorem signal_normal (i : Site) :
    inner ℝ (P.θ - P.action i) (P.signal i) = 0 := by
  refine estimate_signal_orthogonal i.1 (level_mem R.closed i.1).2 P.θ
    (W.lag (P.prior i.1)) (W.ε i.1 i.2) P.state_var ?_
    (P.state_ε _ _) (W.lag_ε _ _ _) ?_
  · rw [P.lag_state, P.prior_state]
  · rw [W.ε_same, if_pos rfl]

theorem observed_normal (i j : Site) (hj : Observes i j) :
    inner ℝ (P.θ - P.action i) (W.lag (P.action j)) = 0 := by
  refine estimate_social_orthogonal i.1 (level R.g i.1) P.θ
    (W.lag (P.prior i.1)) (W.ε i.1 i.2) (W.lag (P.action j)) ?_
    (W.ε_lag _ _ _)
  have he := P.prior_action_orthogonal i j hj
  rw [inner_sub_left] at he
  rw [P.state_lag, W.lag_inner, sub_eq_zero.mp he]

theorem action_fresh (i : Site) :
    inner ℝ (P.action i) (W.ε i.1 i.2) = weight i.1 (level R.g i.1) * privateVar i.1 := by
  refine estimate_fresh_noise i.1 (level R.g i.1) P.θ
    (W.lag (P.prior i.1)) (W.ε i.1 i.2) (P.state_ε _ _) (W.lag_ε _ _ _) ?_
  rw [W.ε_same, if_pos rfl]

theorem separate {S : Root} (Q : FilterSol W S) (hrs : R.g < S.g) (j : Member) :
    P.action (.A, j) ≠ Q.action (.A, j) := by
  intro he
  have hc := congrArg (fun y : E => inner ℝ y (W.ε .A j)) he
  change inner ℝ (P.action (.A, j)) (W.ε .A j) =
    inner ℝ (Q.action (.A, j)) (W.ε .A j) at hc
  have hp : inner ℝ (P.action (.A, j)) (W.ε .A j) =
      weight .A R.g * privateVar .A := P.action_fresh (.A, j)
  have hq : inner ℝ (Q.action (.A, j)) (W.ε .A j) =
      weight .A S.g * privateVar .A := Q.action_fresh (.A, j)
  rw [hp, hq] at hc
  exact different_private_weights R S hrs (mul_right_cancel₀ (privateVar_pos .A).ne' hc)

end FilterSol

theorem member_exists : Nonempty Member := by
  exact ⟨⟨0, by rw [cohortSize_eq]; norm_num⟩⟩

theorem three_filter_solutions [CompleteSpace E] (W : ShockSpace E) :
    ∃ (R S T : Root) (P : FilterSol W R) (Q : FilterSol W S) (U : FilterSol W T),
      P.θ = Q.θ ∧ Q.θ = U.θ ∧
      ∀ j : Member, P.action (.A, j) ≠ Q.action (.A, j) ∧
        Q.action (.A, j) ≠ U.action (.A, j) ∧
        P.action (.A, j) ≠ U.action (.A, j) := by
  obtain ⟨R, S, T, hrs, hst⟩ := three_roots
  obtain ⟨θ, hθ⟩ := simultaneous_filters W
  obtain ⟨P, hp⟩ := hθ R
  obtain ⟨Q, hq⟩ := hθ S
  obtain ⟨U, hu⟩ := hθ T
  refine ⟨R, S, T, P, Q, U, hp.trans hq.symm, hq.trans hu.symm, fun j => ?_⟩
  exact ⟨P.separate Q hrs j, Q.separate U hst j, P.separate U (lt_trans hrs hst) j⟩

end IndividualReports
end
end FE189



namespace FE189
noncomputable section
open MeasureTheory

/- An observation consists of the private signal and the observed reports.
   Unobserved entries are padded with zeros, so this is a fixed finite
   measurable data space for all locations. -/
abbrev DataIndex := Option Site
abbrev DecisionData := DataIndex → ℝ

def observeVec {F : Type*} [Zero F] (i : Site) (s : F) (a : Site → F) : DataIndex → F
  | none => s
  | some j => if j.1 ∈ sources i.1 then a j else 0

def reply (g : ℝ) (i : Site) (d : DecisionData) : ℝ :=
  strategy g i (d none, fun j => d (some j))

theorem reply_observeVec (g : ℝ) (i : Site) (s : ℝ) (a : Site → ℝ) :
    reply g i (observeVec i s a) = strategy g i (s, a) := by
  change strategy g i (s, fun j => if j.1 ∈ sources i.1 then a j else 0) = _
  apply strategy_local
  intro j hj
  simp only [show j.1 ∈ sources i.1 from hj, ↓reduceIte]

theorem read_measurable (g : ℝ) (q : Sector) :
    Measurable (fun d : DecisionData => readGroup g (fun j => d (some j)) q) := by
  have hsum (s : Finset Member) : Measurable (fun d : DecisionData =>
      ∑ j ∈ s, (1 / 2000 : ℝ) * d (some (q, j))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (measurable_const.mul (measurable_pi_apply (some (q, j)))).add ih
  unfold readGroup meanVec
  simp only [smul_eq_mul]
  exact measurable_const.mul (hsum Finset.univ)

theorem social_measurable (g : ℝ) (q : Sector) :
    Measurable (fun d : DecisionData => social g (fun j => d (some j)) q) := by
  cases q <;> simp only [social, smul_eq_mul]
  · exact (measurable_const.mul (read_measurable g .C)).add
      (measurable_const.mul (read_measurable g .D))
  · exact (measurable_const.mul (read_measurable g .C)).add
      (measurable_const.mul (read_measurable g .D))
  · exact measurable_const.mul (read_measurable g .A)
  · exact measurable_const.mul (read_measurable g .B)

theorem reply_measurable (g : ℝ) (i : Site) : Measurable (reply g i) := by
  change Measurable (fun d : DecisionData => weight i.1 (level g i.1) * d none +
    ((1 - weight i.1 (level g i.1)) * rho) * social g (fun j => d (some j)) i.1)
  exact (measurable_const.mul (measurable_pi_apply none)).add
    (measurable_const.mul (social_measurable g i.1))

/- The defining integral property of a conditional mean. The report must
   be a measurable function of the data up to almost sure equality. The
   moment equality is required on every Borel event in the data space. -/
def IsPosterior {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (obs : Ω → DecisionData) (θ a : Ω → ℝ) : Prop :=
  Measurable obs ∧ Integrable θ μ ∧ Integrable a μ ∧
  (∃ f : DecisionData → ℝ, Measurable f ∧ a =ᵐ[μ] fun ω => f (obs ω)) ∧
  ∀ B : Set DecisionData, MeasurableSet B →
    (∫ ω in obs ⁻¹' B, θ ω ∂μ) = ∫ ω in obs ⁻¹' B, a ω ∂μ

section Reflection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/- A centered isonormal Gaussian family has the following finite-dimensional
   invariance. We isolate the precise part of its law used for regression.
   The field need only respect vector operations almost surely. -/
structure RadialField (μ : Measure Ω) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  rv : E → Ω → ℝ
  meas : ∀ x, Measurable (rv x)
  integ : ∀ x, Integrable (rv x) μ
  map_plus : ∀ x y, rv (x + y) =ᵐ[μ] fun ω => rv x ω + rv y ω
  map_scale : ∀ (c : ℝ) x, rv (c • x) =ᵐ[μ] fun ω => c • rv x ω
  gram : ∀ (ι : Type) [Fintype ι] (f g : ι → E),
    (∀ j k, inner ℝ (f j) (f k) = inner ℝ (g j) (g k)) →
    μ.map (fun ω j => rv (f j) ω) = μ.map (fun ω j => rv (g j) ω)

def joinCoords {F : Type*} (x : F) (d : DataIndex → F) : Option DataIndex → F
  | none => x
  | some j => d j

theorem reflection_gram (x : E) (d : DataIndex → E)
    (hx : ∀ j, inner ℝ x (d j) = 0) (a b' : Option DataIndex) :
    inner ℝ (joinCoords x d a) (joinCoords x d b') =
      inner ℝ (joinCoords (-x) d a) (joinCoords (-x) d b') := by
  have hy (j : DataIndex) : inner ℝ (d j) x = 0 := by
    rw [real_inner_comm, hx]
  cases a <;> cases b' <;>
    simp only [joinCoords, inner_neg_left, inner_neg_right, hx, hy, neg_zero, neg_neg]

namespace RadialField
variable (Z : RadialField μ E)

theorem rv_zero : Z.rv 0 =ᵐ[μ] fun _ => 0 := by
  simpa only [zero_smul] using Z.map_scale 0 (0 : E)

theorem rv_neg (x : E) : Z.rv (-x) =ᵐ[μ] fun ω => -Z.rv x ω := by
  simpa only [neg_one_smul] using Z.map_scale (-1) x

theorem transfer_add {x y : E} {f g : Ω → ℝ}
    (hf : Z.rv x =ᵐ[μ] f) (hg : Z.rv y =ᵐ[μ] g) :
    Z.rv (x + y) =ᵐ[μ] fun ω => f ω + g ω := by
  filter_upwards [Z.map_plus x y, hf, hg] with ω he h₁ h₂
  exact he.trans (congrArg₂ (· + ·) h₁ h₂)

theorem transfer_smul (c : ℝ) {x : E} {f : Ω → ℝ}
    (hf : Z.rv x =ᵐ[μ] f) : Z.rv (c • x) =ᵐ[μ] fun ω => c • f ω := by
  filter_upwards [Z.map_scale c x, hf] with ω he h₁
  exact he.trans (congrArg (fun t : ℝ => c • t) h₁)

theorem rv_sub (x y : E) : Z.rv (x - y) =ᵐ[μ] fun ω => Z.rv x ω - Z.rv y ω := by
  simp only [sub_eq_add_neg]
  exact Z.transfer_add Filter.EventuallyEq.rfl (Z.rv_neg y)

theorem transfer_sum {ι : Type} (s : Finset ι) (f : ι → E) (d : ι → Ω → ℝ)
    (hf : ∀ j, Z.rv (f j) =ᵐ[μ] d j) :
    Z.rv (∑ j ∈ s, f j) =ᵐ[μ] fun ω => ∑ j ∈ s, d j ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Z.rv_zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact Z.transfer_add (hf j) ih

theorem rv_mean (f : Member → E) : Z.rv (meanVec f) =ᵐ[μ]
    fun ω => meanVec (fun j => Z.rv (f j) ω) := by
  exact Z.transfer_sum Finset.univ (fun j => (1 / 2000 : ℝ) • f j)
    (fun j ω => (1 / 2000 : ℝ) • Z.rv (f j) ω) (fun j => Z.map_scale _ _)

theorem rv_read (g : ℝ) (a : Site → E) (q : Sector) :
    Z.rv (readGroup g a q) =ᵐ[μ] fun ω => readGroup g (fun j => Z.rv (a j) ω) q := by
  unfold readGroup
  exact Z.transfer_smul _ (Z.rv_mean (fun j => a (q, j)))

theorem rv_social (g : ℝ) (a : Site → E) (q : Sector) :
    Z.rv (social g a q) =ᵐ[μ] fun ω => social g (fun j => Z.rv (a j) ω) q := by
  cases q <;> simp only [social]
  · exact Z.transfer_add (Z.transfer_smul _ (Z.rv_read g a .C))
      (Z.transfer_smul _ (Z.rv_read g a .D))
  · exact Z.transfer_add (Z.transfer_smul _ (Z.rv_read g a .C))
      (Z.transfer_smul _ (Z.rv_read g a .D))
  · exact Z.transfer_smul _ (Z.rv_read g a .A)
  · exact Z.transfer_smul _ (Z.rv_read g a .B)

theorem rv_strategy (g : ℝ) (i : Site) (s : E) (a : Site → E) :
    Z.rv (strategy g i (s, a)) =ᵐ[μ]
      fun ω => strategy g i (Z.rv s ω, fun j => Z.rv (a j) ω) := by
  change Z.rv (estimate i.1 (level g i.1) s (social g a i.1)) =ᵐ[μ]
    fun ω => estimate i.1 (level g i.1) (Z.rv s ω) (social g (fun j => Z.rv (a j) ω) i.1)
  unfold estimate
  exact Z.transfer_add (Z.map_scale _ _) (Z.transfer_smul _ (Z.rv_social g a i.1))

theorem rv_observeVec (i : Site) (s : E) (a : Site → E) :
    (fun ω j => Z.rv (observeVec i s a j) ω) =ᵐ[μ]
      fun ω => observeVec i (Z.rv s ω) (fun j => Z.rv (a j) ω) := by
  filter_upwards [Z.rv_zero] with ω hz
  change Z.rv 0 ω = 0 at hz
  funext j
  cases j with
  | none => rfl
  | some j =>
    by_cases hj : j.1 ∈ sources i.1 <;> simp only [observeVec, hj, ↓reduceIte, hz]

/- Restriction commutes with pushforward along a measurable map. -/
theorem restrict_push {β : Type*} [MeasurableSpace β] (f : Ω → β)
    (hf : Measurable f) (s : Set β) (hs : MeasurableSet s) :
    (μ.map f).restrict s = (μ.restrict (f ⁻¹' s)).map f := by
  apply Measure.ext
  intro t ht
  rw [Measure.restrict_apply ht, Measure.map_apply hf (ht.inter hs),
    Measure.map_apply hf ht, Measure.restrict_apply (hf ht)]
  <;> rfl

/- Invariance under reversing the residual leaves all observations fixed.
   Integrating the residual over a data event therefore gives its own
   negative. This also covers singular observation covariances. -/
theorem reflected_integral (x : E) (d : DataIndex → E)
    (hx : ∀ j, inner ℝ x (d j) = 0) (B : Set DecisionData) (hB : MeasurableSet B) :
    (∫ ω in (fun ω j => Z.rv (d j) ω) ⁻¹' B, Z.rv x ω ∂μ) = 0 := by
  let obs : Ω → DecisionData := fun ω j => Z.rv (d j) ω
  let J : E → Ω → Option DataIndex → ℝ := fun y ω j => Z.rv (joinCoords y d j) ω
  let strip : (Option DataIndex → ℝ) → DecisionData := fun w j => w (some j)
  let test : (Option DataIndex → ℝ) → ℝ := fun w => w none
  have hj (y : E) : Measurable (J y) :=
    Measurable.of_eval (fun j => Z.meas (joinCoords y d j))
  have hs : Measurable strip := Measurable.of_eval (fun j => measurable_pi_apply (some j))
  have ht : Measurable test := measurable_pi_apply none
  have hint (y : E) : (∫ w in strip ⁻¹' B, test w ∂μ.map (J y)) =
      ∫ ω in obs ⁻¹' B, Z.rv y ω ∂μ := by
    rw [restrict_push (J y) (hj y) (strip ⁻¹' B) (hs hB),
      integral_map (hj y).aemeasurable ht.aestronglyMeasurable] <;> rfl
  have hl : μ.map (J x) = μ.map (J (-x)) :=
    Z.gram (Option DataIndex) (joinCoords x d) (joinCoords (-x) d) (reflection_gram x d hx)
  have hn : (∫ ω in obs ⁻¹' B, Z.rv (-x) ω ∂μ) =
      -(∫ ω in obs ⁻¹' B, Z.rv x ω ∂μ) := by
    calc
      _ = ∫ ω in obs ⁻¹' B, -Z.rv x ω ∂μ :=
        integral_congr_ae (ae_restrict_of_ae (Z.rv_neg x))
      _ = _ := by rw [integral_neg]
  have he := hint x
  rw [hl, hint (-x), hn] at he
  change (∫ ω in obs ⁻¹' B, Z.rv x ω ∂μ) = 0
  linarith only [he]

theorem posterior_of_normal (θ a : E) (d : DataIndex → E)
    (hn : ∀ j, inner ℝ (θ - a) (d j) = 0)
    (f : DecisionData → ℝ) (hf : Measurable f)
    (ha : Z.rv a =ᵐ[μ] fun ω => f (fun j => Z.rv (d j) ω)) :
    IsPosterior μ (fun ω j => Z.rv (d j) ω) (Z.rv θ) (Z.rv a) := by
  refine ⟨Measurable.of_eval (fun j => Z.meas (d j)), Z.integ θ, Z.integ a,
    ⟨f, hf, ha⟩, ?_⟩
  intro B hB
  have he := Z.reflected_integral (θ - a) d hn B hB
  have hs : (∫ ω in (fun ω j => Z.rv (d j) ω) ⁻¹' B,
      Z.rv θ ω - Z.rv a ω ∂μ) = 0 := by
    exact (integral_congr_ae (ae_restrict_of_ae (Z.rv_sub θ a).symm)).trans he
  have hi (y : E) : Integrable (Z.rv y)
      (μ.restrict ((fun ω j => Z.rv (d j) ω) ⁻¹' B)) :=
    (Z.integ y).mono_measure Measure.restrict_le_self
  rw [integral_sub (hi θ) (hi a)] at hs
  exact sub_eq_zero.mp hs

end RadialField

namespace FilterSol
variable {W : ShockSpace E} {R : Root} (P : FilterSol W R)

def information (i : Site) : DataIndex → E :=
  observeVec i (P.signal i) (fun j => W.lag (P.action j))

theorem information_normal (i : Site) (j : DataIndex) :
    inner ℝ (P.θ - P.action i) (P.information i j) = 0 := by
  cases j with
  | none => exact P.signal_normal i
  | some j =>
    by_cases hj : j.1 ∈ sources i.1
    · simpa only [information, observeVec, hj, ↓reduceIte] using P.observed_normal i j hj
    · simp only [information, observeVec, hj, ↓reduceIte, inner_zero_right]

theorem field_reply (Z : RadialField μ E) (i : Site) :
    Z.rv (P.action i) =ᵐ[μ] fun ω => reply R.g i (fun j => Z.rv (P.information i j) ω) := by
  have ha := Z.rv_strategy R.g i (P.signal i) (fun j => W.lag (P.action j))
  rw [← P.implements i] at ha
  filter_upwards [ha, Z.rv_observeVec i (P.signal i) (fun j => W.lag (P.action j))]
    with ω hw hv
  exact hw.trans ((reply_observeVec R.g i (Z.rv (P.signal i) ω)
    (fun j => Z.rv (W.lag (P.action j)) ω)).symm.trans (congrArg (reply R.g i) hv.symm))

theorem field_posterior (Z : RadialField μ E) (i : Site) :
    IsPosterior μ (fun ω j => Z.rv (P.information i j) ω) (Z.rv P.θ) (Z.rv (P.action i)) := by
  exact Z.posterior_of_normal P.θ (P.action i) (P.information i) (P.information_normal i)
    (reply R.g i) (reply_measurable R.g i) (P.field_reply Z i)

end FilterSol
end Reflection
end
end FE189



namespace FE189
noncomputable section
open MeasureTheory

/- Real-valued processes on the integer timeline. The innovation uses
   the none coordinate, and each private error uses its own site. -/
def shockVariance : DataIndex → ℝ
  | none => 1
  | some i => privateVar i.1

theorem shockVariance_pos (j : DataIndex) : 0 < shockVariance j := by
  cases j with
  | none => exact zero_lt_one
  | some i => exact privateVar_pos i.1

structure Economy (Ω : Type*) where
  state : Date → Ω → ℝ
  shock : Date → DataIndex → Ω → ℝ

abbrev Reports (Ω : Type*) := Date → Site → Ω → ℝ
abbrev RecordIndex := (Option DataIndex) ⊕ Site

def record {F : Type*} (x : F) (ξ : DataIndex → F) (a : Site → F) : RecordIndex → F
  | .inl j => joinCoords x ξ j
  | .inr i => a i

def replyLinear (g : ℝ) (i : Site) : DecisionData →ₗ[ℝ] ℝ where
  toFun := reply g i
  map_add' := fun x y => map_add (strategy (E := ℝ) g i)
    (x none, fun j => x (some j)) (y none, fun j => y (some j))
  map_smul' := fun c x => map_smul (strategy (E := ℝ) g i) c
    (x none, fun j => x (some j))

section Processes
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Economy
variable (M : Economy Ω)

def signal (t : Date) (i : Site) (ω : Ω) : ℝ :=
  M.state t ω + M.shock t (some i) ω

def data (a : Reports Ω) (t : Date) (i : Site) (ω : Ω) : DecisionData :=
  observeVec i (M.signal t i ω) (fun j => a (t - 1) j ω)

def coord (a : Reports Ω) (t : Date) : RecordIndex → Ω → ℝ :=
  record (M.state t) (M.shock t) (a t)

/- The joint MGF specifies the centered independent Gaussian law on every
   finite list of distinct primitive shocks. Taking d = 0 allows arbitrary
   dates. Taking all dates after t additionally specifies independence
   from the preceding state, including its N(0,V) marginal. -/
structure Admissible (μ : Measure Ω) : Prop where
  probability : IsProbabilityMeasure μ
  state_meas : ∀ t, Measurable (M.state t)
  shock_meas : ∀ t j, Measurable (M.shock t j)
  transition : ∀ t, M.state t =ᵐ[μ] fun ω =>
    M.shock t none ω + rho * M.state (t - 1) ω
  gaussian : ∀ (ι : Type) [Fintype ι] (j : ι → Date × DataIndex),
    Function.Injective j → ∀ (t : Date) (d : ℝ) (c : ι → ℝ),
    (d = 0 ∨ ∀ i, t < (j i).1) →
    (∫ ω, Real.exp (d * M.state t ω +
      ∑ i, c i * M.shock (j i).1 (j i).2 ω) ∂μ) =
    Real.exp ((d ^ 2 * V + ∑ i, c i ^ 2 * shockVariance (j i).2) / 2)

/- Strict stationarity of the state, all shocks and all reports jointly.
   Repeated coordinates and different dates in a finite list are allowed. -/
def Stationary (μ : Measure Ω) (a : Reports Ω) : Prop :=
  ∀ (ι : Type) [Fintype ι] (t : ι → Date) (j : ι → RecordIndex) (c : Date),
    μ.map (fun ω i => M.coord a (t i + c) (j i) ω) =
    μ.map (fun ω i => M.coord a (t i) (j i) ω)

structure Equilibrium (μ : Measure Ω) (a : Reports Ω) : Prop where
  measurable : ∀ t i, Measurable (a t i)
  stationary : M.Stationary μ a
  linear : ∃ rule : Site → DecisionData →ₗ[ℝ] ℝ,
    (∀ i, Measurable (rule i)) ∧
    ∀ t i, a t i =ᵐ[μ] fun ω => rule i (M.data a t i ω)
  optimal : ∀ t i, IsPosterior μ (M.data a t i) (M.state t) (a t i)

theorem data_measurable (a : Reports Ω) (t : Date) (i : Site)
    (hs : Measurable (M.state t)) (he : Measurable (M.shock t (some i)))
    (ha : ∀ j, Measurable (a (t - 1) j)) : Measurable (M.data a t i) := by
  apply Measurable.of_eval
  intro q
  cases q with
  | none => exact hs.add he
  | some j =>
    by_cases hj : j.1 ∈ sources i.1
    · simpa only [data, observeVec, hj, ↓reduceIte] using ha j
    · simp only [data, observeVec, hj, ↓reduceIte]
      exact measurable_const

end Economy

theorem IsPosterior.change_data {obs obs' : Ω → DecisionData} {θ a : Ω → ℝ}
    (h : IsPosterior μ obs θ a) (hm : Measurable obs') (he : obs =ᵐ[μ] obs') :
    IsPosterior μ obs' θ a := by
  obtain ⟨_, ht, ha, ⟨f, hf, hf'⟩, hB⟩ := h
  refine ⟨hm, ht, ha, ⟨f, hf, ?_⟩, ?_⟩
  · filter_upwards [hf', he] with ω hw hw'
    exact hw.trans (congrArg f hw')
  · intro B hb
    have hs : obs ⁻¹' B =ᵐ[μ] obs' ⁻¹' B := by
      filter_upwards [he] with ω hw
      exact Iff.of_eq (congrArg (fun x => x ∈ B) hw)
    rw [← Measure.restrict_congr_set hs]
    exact hB B hb

end Processes

section GaussianMoments
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace RadialField
variable (Z : RadialField μ E)

/- Since scalar multiples are vectors too, this is the full univariate
   MGF condition for an isonormal Gaussian field. -/
def Standard : Prop := ∀ x : E,
  (∫ ω, Real.exp (Z.rv x ω) ∂μ) = Real.exp (inner ℝ x x / 2)

theorem injective_ae [IsProbabilityMeasure μ] (hZ : Z.Standard) {x y : E}
    (he : Z.rv x =ᵐ[μ] Z.rv y) : x = y := by
  have hz : (∫ ω, Real.exp (Z.rv (x - y) ω) ∂μ) = 1 := by
    calc
      _ = ∫ _ω : Ω, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Z.rv_sub x y, he] with ω hw hw'
        rw [hw, hw', sub_self, Real.exp_zero]
      _ = _ := by simp
  rw [hZ (x - y), ← Real.exp_zero] at hz
  have h := Real.exp_injective hz
  have h0 : inner ℝ (x - y) (x - y) = 0 := by linarith only [h]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

theorem orthogonal_mgf (hZ : Z.Standard) {ι : Type} [Fintype ι]
    (x : E) (f : ι → E) (c : ι → ℝ)
    (hx : ∀ i, inner ℝ x (f i) = 0)
    (hf : ∀ i j, i ≠ j → inner ℝ (f i) (f j) = 0) :
    (∫ ω, Real.exp (Z.rv x ω + ∑ i, c i * Z.rv (f i) ω) ∂μ) =
      Real.exp ((inner ℝ x x + ∑ i, c i ^ 2 * inner ℝ (f i) (f i)) / 2) := by
  classical
  let y := ∑ i, c i • f i
  have hxy : inner ℝ x y = 0 := by
    unfold y
    rw [inner_sum]
    exact Finset.sum_eq_zero (fun i _ => by rw [real_inner_smul_right, hx, mul_zero])
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm, hxy]
  have hyy : inner ℝ y y = ∑ i, c i ^ 2 * inner ℝ (f i) (f i) := by
    unfold y
    rw [sum_inner]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [real_inner_smul_left, real_inner_smul_right]
      ring
    · intro j _ hj
      rw [real_inner_smul_left, real_inner_smul_right, hf i j hj.symm, mul_zero, mul_zero]
  have hy : Z.rv y =ᵐ[μ] fun ω => ∑ i, c i * Z.rv (f i) ω := by
    exact Z.transfer_sum Finset.univ (fun i => c i • f i)
      (fun i ω => c i * Z.rv (f i) ω) (fun i => Z.map_scale _ _)
  have hsum : Z.rv (x + y) =ᵐ[μ] fun ω => Z.rv x ω + ∑ i, c i * Z.rv (f i) ω :=
    Z.transfer_add Filter.EventuallyEq.rfl hy
  calc
    _ = ∫ ω, Real.exp (Z.rv (x + y) ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hsum] with ω hw
      exact congrArg Real.exp hw.symm
    _ = _ := by
      rw [hZ (x + y), inner_add_left, inner_add_right, inner_add_right, hxy, hyx, hyy,
        add_zero, zero_add]

end RadialField
end GaussianMoments

section TwoSided
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ShockSpace
variable (W : ShockSpace E)

def shock : DataIndex → E
  | none => W.u
  | some i => W.ε i.1 i.2

theorem shock_lag (i : DataIndex) (z : E) : inner ℝ (W.shock i) (W.lag z) = 0 := by
  cases i with
  | none => exact W.u_lag z
  | some i => exact W.ε_lag _ _ z

theorem shock_inner (i j : DataIndex) : inner ℝ (W.shock i) (W.shock j) =
    if i = j then shockVariance i else 0 := by
  cases i with
  | none =>
    cases j with
    | none => simpa only [shock, shockVariance, ↓reduceIte] using W.uu
    | some j => exact W.u_ε _ _
  | some i =>
    cases j with
    | none => exact W.ε_u _ _
    | some j =>
      obtain ⟨q, a⟩ := i
      obtain ⟨s, d⟩ := j
      simp [shock, shockVariance, W.εε]

end ShockSpace

/- A common ambient space receives the causal filters at every integer
   date. The only compatibility imposed is that lagging a filter and
   dating it one period earlier specify the very same vector. -/
structure Dated (W : ShockSpace E) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  put : Date → E →ₗᵢ[ℝ] H
  back : ∀ t x, put t (W.lag x) = put (t - 1) x

namespace Dated
variable {W : ShockSpace E} (F : Dated W H)

theorem align (s t : Date) (hst : s ≤ t) (x : E) :
    ∃ z : E, ∀ c : Date, F.put (s + c) x = F.put (t + c) z := by
  have h (n : ℕ) : ∃ z : E, ∀ a : Date, F.put a x = F.put (a + (n : ℤ)) z := by
    induction n with
    | zero => exact ⟨x, fun a => by simp⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨W.lag z, fun a => ?_⟩
      rw [F.back, show a + ((n + 1 : ℕ) : ℤ) - 1 = a + (n : ℤ) by
        rw [Nat.cast_succ]
        ring]
      exact hz a
  obtain ⟨z, hz⟩ := h (t - s).toNat
  refine ⟨z, fun c => ?_⟩
  have he := hz (s + c)
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hst), show s + c + (t - s) = t + c by ring] at he
  exact he

theorem shift_inner (s t c : Date) (x y : E) :
    inner ℝ (F.put (s + c) x) (F.put (t + c) y) = inner ℝ (F.put s x) (F.put t y) := by
  have hle (a b' : Date) (hab : a ≤ b') (v w : E) :
      inner ℝ (F.put (a + c) v) (F.put (b' + c) w) = inner ℝ (F.put a v) (F.put b' w) := by
    obtain ⟨z, hz⟩ := F.align a b' hab v
    have h0 : F.put a v = F.put b' z := by simpa using hz 0
    rw [hz c, h0, (F.put (b' + c)).inner_map_map, (F.put b').inner_map_map]
  rcases le_total s t with h | h
  · exact hle s t h x y
  · rw [real_inner_comm, hle t s h y x, real_inner_comm]

theorem fresh_past {s t : Date} (hst : s < t) (i : DataIndex) (x : E) :
    inner ℝ (F.put t (W.shock i)) (F.put s x) = 0 := by
  have hst' : s ≤ t - 1 := le_sub_iff_add_le.mpr (Int.add_one_le_of_lt hst)
  obtain ⟨z, hz⟩ := F.align s (t - 1) hst' x
  have he : F.put s x = F.put t (W.lag z) := by
    rw [F.back]
    simpa using hz 0
  rw [he, (F.put t).inner_map_map, W.shock_lag]

theorem different_shocks (a b' : Date × DataIndex) (hn : a ≠ b') :
    inner ℝ (F.put a.1 (W.shock a.2)) (F.put b'.1 (W.shock b'.2)) = 0 := by
  obtain ⟨s, i⟩ := a
  obtain ⟨t, j⟩ := b'
  change inner ℝ (F.put s (W.shock i)) (F.put t (W.shock j)) = 0
  rcases lt_trichotomy s t with h | h | h
  · rw [real_inner_comm]
    exact F.fresh_past h j (W.shock i)
  · subst s
    have hij : i ≠ j := by
      intro he
      exact hn (by rw [he])
    rw [(F.put t).inner_map_map, W.shock_inner, if_neg hij]
  · exact F.fresh_past h i (W.shock j)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Z : RadialField μ H)

def field (t : Date) : RadialField μ E where
  rv x := Z.rv (F.put t x)
  meas x := Z.meas _
  integ x := Z.integ _
  map_plus := by
    intro x y
    rw [map_add]
    exact Z.map_plus _ _
  map_scale := by
    intro c x
    rw [map_smul]
    exact Z.map_scale _ _
  gram := by
    intro ι _ f g h
    apply Z.gram ι (fun j => F.put t (f j)) (fun j => F.put t (g j))
    intro i j
    rw [(F.put t).inner_map_map, (F.put t).inner_map_map, h]

def market (θ : E) : Economy Ω where
  state t := Z.rv (F.put t θ)
  shock t j := Z.rv (F.put t (W.shock j))

variable {R : Root} (P : FilterSol W R)

def actions : Reports Ω := fun t i => Z.rv (F.put t (P.action i))

theorem transition (t : Date) :
    (F.market Z P.θ).state t =ᵐ[μ] fun ω =>
      (F.market Z P.θ).shock t none ω + rho * (F.market Z P.θ).state (t - 1) ω := by
  have he : F.put t P.θ = F.put t W.u + rho • F.put (t - 1) P.θ := by
    calc
      _ = F.put t (W.u + rho • W.lag P.θ) := congrArg (F.put t) P.state_eq
      _ = _ := by rw [map_add, map_smul, F.back]
  change Z.rv (F.put t P.θ) =ᵐ[μ] fun ω =>
    Z.rv (F.put t W.u) ω + rho * Z.rv (F.put (t - 1) P.θ) ω
  rw [he]
  exact Z.transfer_add Filter.EventuallyEq.rfl (Z.map_scale _ _)

theorem admissible [IsProbabilityMeasure μ] (hZ : Z.Standard) :
    (F.market Z P.θ).Admissible μ := by
  refine ⟨inferInstance, fun _ => Z.meas _, fun _ _ => Z.meas _, F.transition Z P, ?_⟩
  intro ι _ j hj t d c ht
  let f : ι → H := fun i => F.put (j i).1 (W.shock (j i).2)
  have hf (i l : ι) (hil : i ≠ l) : inner ℝ (f i) (f l) = 0 :=
    F.different_shocks (j i) (j l) (fun he => hil (hj he))
  have hx (i : ι) : inner ℝ (d • F.put t P.θ) (f i) = 0 := by
    rw [real_inner_smul_left]
    rcases ht with hd | ht
    · rw [hd, zero_mul]
    · rw [real_inner_comm, show inner ℝ (f i) (F.put t P.θ) = 0 from
        F.fresh_past (ht i) (j i).2 P.θ, mul_zero]
  have hv (i : ι) : inner ℝ (f i) (f i) = shockVariance (j i).2 := by
    unfold f
    rw [(F.put (j i).1).inner_map_map, W.shock_inner, if_pos rfl]
  have hd : inner ℝ (d • F.put t P.θ) (d • F.put t P.θ) = d ^ 2 * V := by
    rw [real_inner_smul_left, real_inner_smul_right, (F.put t).inner_map_map, P.state_var]
    ring
  have hm := Z.orthogonal_mgf hZ (d • F.put t P.θ) f c hx hf
  simp only [hd, hv] at hm
  refine Eq.trans ?_ hm
  apply integral_congr_ae
  filter_upwards [Z.map_scale d (F.put t P.θ)] with ω hw
  rw [hw] <;> rfl

theorem stationary : (F.market Z P.θ).Stationary μ (F.actions Z P) := by
  intro ι _ t j c
  let v : RecordIndex → E := record P.θ W.shock P.action
  have he (s : Date) (q : RecordIndex) (ω : Ω) :
      (F.market Z P.θ).coord (F.actions Z P) s q ω = Z.rv (F.put s (v q)) ω := by
    cases q with
    | inl q => cases q <;> rfl
    | inr i => rfl
  simp only [he]
  exact Z.gram ι (fun i => F.put (t i + c) (v (j i))) (fun i => F.put (t i) (v (j i)))
    (fun i l => F.shift_inner (t i) (t l) c (v (j i)) (v (j l)))

theorem data_match (t : Date) (i : Site) :
    (fun ω j => (F.field Z t).rv (P.information i j) ω) =ᵐ[μ]
      (F.market Z P.θ).data (F.actions Z P) t i := by
  have hs : (F.field Z t).rv (P.signal i) =ᵐ[μ] (F.market Z P.θ).signal t i :=
    (F.field Z t).map_plus P.θ (W.ε i.1 i.2)
  have hl (j : Site) : (F.field Z t).rv (W.lag (P.action j)) = F.actions Z P (t - 1) j :=
    congrArg Z.rv (F.back t (P.action j))
  have hv := (F.field Z t).rv_observeVec i (P.signal i) (fun j => W.lag (P.action j))
  filter_upwards [hv, hs] with ω hω hω'
  refine hω.trans ?_
  change observeVec i ((F.field Z t).rv (P.signal i) ω)
    (fun j => (F.field Z t).rv (W.lag (P.action j)) ω) =
    observeVec i ((F.market Z P.θ).signal t i ω) (fun j => F.actions Z P (t - 1) j ω)
  simp only [hω', hl]

theorem equilibrium : (F.market Z P.θ).Equilibrium μ (F.actions Z P) := by
  refine ⟨fun _ _ => Z.meas _, F.stationary Z P,
    ⟨replyLinear R.g, fun i => reply_measurable R.g i, ?_⟩, ?_⟩
  · intro t i
    filter_upwards [P.field_reply (F.field Z t) i, F.data_match Z P t i] with ω ha hd
    exact ha.trans (congrArg (reply R.g i) hd)
  · intro t i
    have hm := (F.market Z P.θ).data_measurable (F.actions Z P) t i
      (Z.meas _) (Z.meas _) (fun _ => Z.meas _)
    exact (P.field_posterior (F.field Z t) i).change_data hm (F.data_match Z P t i)

theorem distinct [IsProbabilityMeasure μ] (hZ : Z.Standard)
    {S : Root} (Q : FilterSol W S) (t : Date) (i : Site) (hn : P.action i ≠ Q.action i) :
    ¬ F.actions Z P t i =ᵐ[μ] F.actions Z Q t i := by
  intro he
  exact hn ((F.put t).injective (Z.injective_ae hZ he))

/- This theorem is conditional on a concrete Gaussian realization and
   compatible embeddings of the causal space. No equilibrium conditions
   are imposed on these inputs. -/
include F in
theorem three_on_field [CompleteSpace E] [IsProbabilityMeasure μ] (hZ : Z.Standard) :
    ∃ (M : Economy Ω) (a b' d : Reports Ω), M.Admissible μ ∧
      M.Equilibrium μ a ∧ M.Equilibrium μ b' ∧ M.Equilibrium μ d ∧
      ∀ (t : Date) (j : Member),
        (¬ a t (.A, j) =ᵐ[μ] b' t (.A, j)) ∧
        (¬ b' t (.A, j) =ᵐ[μ] d t (.A, j)) ∧
        (¬ a t (.A, j) =ᵐ[μ] d t (.A, j)) := by
  obtain ⟨R, S, T, P, Q, U, hpq, hqu, hne⟩ := three_filter_solutions W
  refine ⟨F.market Z P.θ, F.actions Z P, F.actions Z Q, F.actions Z U,
    F.admissible Z P hZ, F.equilibrium Z P, ?_, ?_, ?_⟩
  · rw [hpq]
    exact F.equilibrium Z Q
  · rw [hpq, hqu]
    exact F.equilibrium Z U
  · intro t j
    exact ⟨F.distinct Z P hZ Q t (.A, j) (hne j).1,
      F.distinct Z Q hZ U t (.A, j) (hne j).2.1,
      F.distinct Z P hZ U t (.A, j) (hne j).2.2⟩

end Dated
end TwoSided
end
end FE189




namespace FE189
noncomputable section

/- Square-summable coefficient arrays for the primitive shocks. The
   causal array is indexed by shock age and site. The common ambient
   array is indexed by calendar date and site. -/
namespace Coeff

def space (ι : Type) : Submodule ℝ (ι → ℝ) where
  carrier := {f | Summable (fun i => f i ^ 2)}
  zero_mem' := by
    change Summable (fun _ : ι => (0 : ℝ) ^ 2)
    simp
  add_mem' := by
    intro f g hf hg
    change Summable (fun i => f i ^ 2) at hf
    change Summable (fun i => g i ^ 2) at hg
    change Summable (fun i => (f i + g i) ^ 2)
    refine Summable.of_norm_bounded ((hf.add hg).mul_left (2 : ℝ)) ?_
    intro i
    change ‖(f i + g i) ^ 2‖ ≤ 2 * (f i ^ 2 + g i ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (f i - g i)]
  smul_mem' := by
    intro c f hf
    change Summable (fun i => f i ^ 2) at hf
    change Summable (fun i => (c * f i) ^ 2)
    simp only [mul_pow]
    exact hf.mul_left (c ^ 2)

variable {ι κ ν : Type}

theorem squares (x : space ι) : Summable (fun i => x.val i ^ 2) := x.property

theorem products (x y : space ι) : Summable (fun i => x.val i * y.val i) := by
  refine Summable.of_norm_bounded ((squares x).add (squares y)) ?_
  intro i
  change ‖x.val i * y.val i‖ ≤ x.val i ^ 2 + y.val i ^ 2
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · nlinarith only [sq_nonneg (x.val i + y.val i), sq_nonneg (x.val i),
      sq_nonneg (y.val i)]
  · nlinarith only [sq_nonneg (x.val i - y.val i), sq_nonneg (x.val i),
      sq_nonneg (y.val i)]

def dot (x y : space ι) : ℝ := ∑' i, x.val i * y.val i

theorem dot_comm (x y : space ι) : dot x y = dot y x := by
  unfold dot
  exact tsum_congr (fun i => mul_comm _ _)

theorem dot_nonneg (x : space ι) : 0 ≤ dot x x :=
  tsum_nonneg (fun _ => mul_self_nonneg _)

theorem dot_add (x y z : space ι) : dot (x + y) z = dot x z + dot y z := by
  change (∑' i, (x.val i + y.val i) * z.val i) = dot x z + dot y z
  simp only [add_mul]
  exact (products x z).tsum_add (products y z)

theorem dot_smul (c : ℝ) (x y : space ι) : dot (c • x) y = c * dot x y := by
  change (∑' i, c * x.val i * y.val i) = c * (∑' i, x.val i * y.val i)
  simp only [mul_assoc]
  exact ((products x y).hasSum.mul_left c).tsum_eq

theorem coord_sq_le (x : space ι) (i : ι) : x.val i ^ 2 ≤ dot x x := by
  classical
  rw [pow_two]
  have h := (products x x).sum_le_tsum ({i} : Finset ι)
    (fun j _ => mul_self_nonneg (x.val j))
  simpa only [Finset.sum_singleton, dot] using h

theorem dot_definite (x : space ι) (h : dot x x = 0) : x = 0 := by
  apply Subtype.ext
  funext i
  change x.val i = 0
  have hi := coord_sq_le x i
  rw [h] at hi
  exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))

/- A coordinate injection acts by extending the array by zero. -/
def pad (e : ι ↪ κ) (x : ι → ℝ) (j : κ) : ℝ := by
  classical
  exact if h : ∃ i, e i = j then x (Classical.choose h) else 0

theorem pad_hit (e : ι ↪ κ) (x : ι → ℝ) (i : ι) :
    pad e x (e i) = x i := by
  have h : ∃ a, e a = e i := ⟨i, rfl⟩
  unfold pad
  rw [dif_pos h, e.injective (Classical.choose_spec h)]

theorem pad_miss (e : ι ↪ κ) (x : ι → ℝ) (j : κ) (hj : j ∉ Set.range e) :
    pad e x j = 0 := by
  unfold pad
  exact dif_neg hj

theorem pad_products (e : ι ↪ κ) (x y : space ι) :
    HasSum (fun j => pad e x.val j * pad e y.val j) (dot x y) := by
  have hz : ∀ j ∉ Set.range e, pad e x.val j * pad e y.val j = 0 := by
    intro j hj
    rw [pad_miss e x.val j hj, zero_mul]
  rw [← e.injective.hasSum_iff hz]
  simpa only [Function.comp_def, pad_hit, dot] using (products x y).hasSum

def move (e : ι ↪ κ) : space ι →ₗ[ℝ] space κ where
  toFun x := ⟨pad e x.val, by
    change Summable (fun j => pad e x.val j ^ 2)
    simpa only [pow_two] using (pad_products e x x).summable⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    funext j
    change pad e (x.val + y.val) j = pad e x.val j + pad e y.val j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [pad_hit, pad_hit, pad_hit]
      <;> rfl
    · rw [pad_miss _ _ _ hj, pad_miss _ _ _ hj, pad_miss _ _ _ hj, add_zero]
  map_smul' := by
    intro c x
    apply Subtype.ext
    funext j
    change pad e (c • x.val) j = c * pad e x.val j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [pad_hit, pad_hit]
      <;> rfl
    · rw [pad_miss _ _ _ hj, pad_miss _ _ _ hj, mul_zero]

theorem move_hit (e : ι ↪ κ) (x : space ι) (i : ι) :
    (move e x).val (e i) = x.val i := pad_hit e x.val i

theorem move_miss (e : ι ↪ κ) (x : space ι) (j : κ) (hj : j ∉ Set.range e) :
    (move e x).val j = 0 := pad_miss e x.val j hj

theorem move_dot (e : ι ↪ κ) (x y : space ι) :
    dot (move e x) (move e y) = dot x y := (pad_products e x y).tsum_eq

theorem move_comp (e : ι ↪ κ) (f : κ ↪ ν) (x : space ι) :
    move f (move e x) = move (e.trans f) x := by
  apply Subtype.ext
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hj
    rw [move_hit]
    by_cases ha : a ∈ Set.range e
    · obtain ⟨i, rfl⟩ := ha
      rw [move_hit]
      exact (move_hit (e.trans f) x i).symm
    · have hn : f a ∉ Set.range (e.trans f) := by
        rintro ⟨i, hi⟩
        exact ha ⟨i, f.injective hi⟩
      rw [move_miss e x a ha, move_miss _ _ _ hn]
  · have hn : j ∉ Set.range (e.trans f) := by
      rintro ⟨i, hi⟩
      exact hj ⟨e i, hi⟩
    rw [move_miss _ _ _ hj, move_miss _ _ _ hn]

/- Single-coordinate vectors give the innovation and every individual
   private error without any finite-dimensional truncation. -/
def point (i : ι) : Unit ↪ ι :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

def singletonValue (c : ℝ) : space Unit :=
  ⟨fun _ => c, by
    change Summable (fun _ : Unit => c ^ 2)
    exact (hasSum_fintype (fun _ : Unit => c ^ 2)).summable⟩

def spike (i : ι) (c : ℝ) : space ι := move (point i) (singletonValue c)

theorem spike_hit (i : ι) (c : ℝ) : (spike i c).val i = c :=
  move_hit (point i) (singletonValue c) ()

theorem spike_miss (i : ι) (c : ℝ) (j : ι) (hj : j ≠ i) :
    (spike i c).val j = 0 := by
  apply move_miss
  rintro ⟨a, ha⟩
  exact hj ha.symm

theorem spike_dot (i : ι) (c : ℝ) (x : space ι) :
    dot (spike i c) x = c * x.val i := by
  unfold dot
  rw [tsum_eq_single i]
  · rw [spike_hit]
  · intro j hj
    rw [spike_miss i c j hj, zero_mul]

abbrev AgeIndex := ℕ × DataIndex
abbrev CalendarIndex := Date × DataIndex

def step : AgeIndex ↪ AgeIndex where
  toFun i := (i.1 + 1, i.2)
  inj' := by
    intro i j h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Nat.succ.inj h₁) h₂

def stamp (t : Date) : AgeIndex ↪ CalendarIndex where
  toFun i := (t - (i.1 : ℤ), i.2)
  inj' := by
    intro i j h
    have he : t - (i.1 : ℤ) = t - (j.1 : ℤ) := congrArg Prod.fst h
    have hi : (i.1 : ℤ) = (j.1 : ℤ) := sub_right_inj.mp he
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Int.ofNat_inj.mp hi) h₂

theorem step_stamp (t : Date) : step.trans (stamp t) = stamp (t - 1) := by
  apply Function.Embedding.ext
  intro i
  apply Prod.ext
  · change t - ((i.1 + 1 : ℕ) : ℤ) = t - 1 - (i.1 : ℤ)
    rw [Nat.cast_succ]
    ring
  · rfl

theorem move_back (t : Date) (x : space AgeIndex) :
    move (stamp t) (move step x) = move (stamp (t - 1)) x := by
  rw [move_comp, step_stamp]

def impulse (i : DataIndex) : space AgeIndex :=
  spike (0, i) (Real.sqrt (shockVariance i))

theorem impulse_lag (i : DataIndex) (x : space AgeIndex) :
    dot (impulse i) (move step x) = 0 := by
  have hn : ((0 : ℕ), i) ∉ Set.range step := by
    rintro ⟨j, hj⟩
    have he : j.1 + 1 = 0 := congrArg Prod.fst hj
    exact Nat.succ_ne_zero _ he
  unfold impulse
  rw [spike_dot, move_miss step x _ hn, mul_zero]

theorem impulse_dot (i j : DataIndex) :
    dot (impulse i) (impulse j) = if i = j then shockVariance i else 0 := by
  unfold impulse
  rw [spike_dot]
  by_cases h : i = j
  · subst j
    rw [spike_hit, ← pow_two, Real.sq_sqrt (shockVariance_pos i).le, if_pos rfl]
  · have hn : ((0 : ℕ), i) ≠ (0, j) := fun e => h (congrArg Prod.snd e)
    rw [spike_miss _ _ _ hn, mul_zero, if_neg h]

/- Construct the Hilbert-space operations from the series inner product.
   Completeness will be proved separately from coordinate limits. -/
def core (ι : Type) : InnerProductSpace.Core ℝ (space ι) where
  inner := dot
  conj_inner_symm := by
    intros
    exact dot_comm _ _
  re_inner_nonneg := fun x => dot_nonneg x
  add_left := fun x y z => dot_add x y z
  smul_left := by
    intros
    exact dot_smul _ _ _
  definite := fun x hx => dot_definite x hx

instance normedSpace (ι : Type) : NormedAddCommGroup (space ι) :=
  (core ι).toNormedAddCommGroup

instance innerSpace (ι : Type) : InnerProductSpace ℝ (space ι) :=
  InnerProductSpace.ofCore (core ι).toCore

theorem inner_dot (x y : space ι) : inner ℝ x y = dot x y := rfl

theorem norm_sq (x : space ι) : ‖x‖ ^ 2 = dot x x := by
  rw [← real_inner_self_eq_norm_sq, inner_dot]

def isometricMove (e : ι ↪ κ) : space ι →ₗᵢ[ℝ] space κ where
  toLinearMap := move e
  norm_map' := by
    intro x
    change ‖move e x‖ = ‖x‖
    have he : ‖move e x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq, norm_sq, move_dot]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt he

/- These are explicit arrays, with one separate independent-shock
   coordinate for every member of every sector at every date. -/
def shocks : ShockSpace (space AgeIndex) where
  lag := isometricMove step
  u := impulse none
  ε i j := impulse (some (i, j))
  uu := by
    rw [inner_dot, impulse_dot]
    simp [shockVariance]
  u_lag x := impulse_lag none x
  ε_lag i j x := impulse_lag (some (i, j)) x
  ε_u i j := by
    rw [inner_dot, impulse_dot]
    simp
  εε i j a d := by
    rw [inner_dot, impulse_dot]
    simp [shockVariance]

def dated : Dated shocks (space CalendarIndex) where
  put t := isometricMove (stamp t)
  back t x := move_back t x

end Coeff
end
end FE189



namespace FE189
noncomputable section
namespace Coeff
open Filter Topology Metric

/- The uniform structure used here is the one from the series norm.
   The ambient function space also carries a product topology. -/
private abbrev uniformFromNorm (X : Type) [NormedAddCommGroup X] : UniformSpace X :=
  inferInstance

private abbrev topologyFromNorm (X : Type) [NormedAddCommGroup X] : TopologicalSpace X :=
  inferInstance

local instance (priority := high) coeffUniform (ι : Type) : UniformSpace (space ι) :=
  uniformFromNorm (space ι)

local instance (priority := high) coeffTopology (ι : Type) : TopologicalSpace (space ι) :=
  topologyFromNorm (space ι)

variable {ι : Type}

theorem coordinate_dist (x y : space ι) (i : ι) :
    dist (x.val i) (y.val i) ≤ dist x y := by
  have hs : (x.val i - y.val i) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sq]
    exact coord_sq_le (x - y) i
  have h := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h
  rw [dist_eq_norm, Real.norm_eq_abs, dist_eq_norm]
  exact h

theorem partial_sq_bound (x : space ι) (s : Finset ι) :
    (∑ i ∈ s, x.val i ^ 2) ≤ ‖x‖ ^ 2 := by
  rw [norm_sq, dot]
  simp only [pow_two]
  exact (products x x).sum_le_tsum s (fun i _ => mul_self_nonneg _)

/- A coordinatewise limit of points eventually in a closed norm ball
   belongs to the coefficient space and to the same closed ball. -/
theorem coordinate_ball (u : ℕ → space ι) (f : ι → ℝ)
    (hf : ∀ i, Tendsto (fun n => (u n).val i) atTop (𝓝 (f i)))
    (x : space ι) (δ : ℝ) (hδ : 0 ≤ δ)
    (hu : ∀ᶠ n in atTop, dist x (u n) ≤ δ) :
    ∃ y : space ι, y.val = f ∧ dist x y ≤ δ := by
  classical
  let w : ι → ℝ := fun i => x.val i - f i
  have hfin (s : Finset ι) : (∑ i ∈ s, w i ^ 2) ≤ δ ^ 2 := by
    have ht : Tendsto (fun n => ∑ i ∈ s, (x.val i - (u n).val i) ^ 2)
        atTop (𝓝 (∑ i ∈ s, w i ^ 2)) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact tendsto_const_nhds
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        have hx : Tendsto (fun _ : ℕ => x.val i) atTop (𝓝 (x.val i)) :=
          tendsto_const_nhds
        exact ((hx.sub (hf i)).pow 2).add ih
    apply le_of_tendsto ht
    filter_upwards [hu] with n hn
    rw [dist_eq_norm] at hn
    exact le_trans (partial_sq_bound (x - u n) s)
      (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  have hs : Summable (fun i => w i ^ 2) :=
    summable_of_sum_le (fun i => sq_nonneg (w i)) hfin
  let z : space ι := ⟨w, hs⟩
  have hsq : ‖z‖ ^ 2 ≤ δ ^ 2 := by
    rw [norm_sq, dot]
    change (∑' i, w i * w i) ≤ δ ^ 2
    simp only [← pow_two]
    exact le_of_tendsto hs.hasSum (Eventually.of_forall hfin)
  refine ⟨x - z, ?_, ?_⟩
  · funext i
    change x.val i - (x.val i - f i) = f i
    exact sub_sub_cancel _ _
  · rw [dist_eq_norm, sub_sub_cancel]
    nlinarith only [hsq, hδ, norm_nonneg z]

/- Construct the Hilbert-space limit coordinatewise. The closed ball
   argument upgrades coordinate convergence to norm convergence. -/
theorem coefficient_limit (u : ℕ → space ι) (hu : CauchySeq u) :
    ∃ x : space ι, Tendsto u atTop (𝓝 x) := by
  have hc := Metric.cauchySeq_iff.mp hu
  have hlim (i : ι) : ∃ a : ℝ, Tendsto (fun n => (u n).val i) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    exact lt_of_le_of_lt (coordinate_dist (u n) (u m) i) (hN n hn m hm)
  let f : ι → ℝ := fun i => Classical.choose (hlim i)
  have hf (i : ι) : Tendsto (fun n => (u n).val i) atTop (𝓝 (f i)) :=
    Classical.choose_spec (hlim i)
  have hball (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∃ y : space ι, y.val = f ∧ dist (u n) y ≤ δ := by
    obtain ⟨N, hN⟩ := hc δ hδ
    filter_upwards [eventually_ge_atTop N] with n hn
    apply coordinate_ball u f hf (u n) δ hδ.le
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hN n hn m hm).le
  obtain ⟨_, x, hx, _⟩ := (hball 1 zero_lt_one).exists
  refine ⟨x, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hball (ε / 2) (half_pos hε)] with n hn
  obtain ⟨y, hy, hd⟩ := hn
  have he : y = x := Subtype.ext (hy.trans hx.symm)
  rw [he] at hd
  exact lt_of_le_of_lt hd (half_lt_self hε)

instance coefficientComplete (ι : Type) : CompleteSpace (space ι) :=
  complete_of_cauchySeq_tendsto (fun u hu => coefficient_limit u hu)

open MeasureTheory

/- The remaining probabilistic realization need only be supplied on
   the explicit calendar array space. The causal space, integer shifts,
   fixed-point solutions and individual observation rules are fixed. -/
theorem three_on_calendar {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Z : RadialField μ (space CalendarIndex))
    (hZ : Z.Standard) :
    ∃ (M : Economy Ω) (a b' d : Reports Ω), M.Admissible μ ∧
      M.Equilibrium μ a ∧ M.Equilibrium μ b' ∧ M.Equilibrium μ d ∧
      ∀ (t : Date) (j : Member),
        (¬ a t (.A, j) =ᵐ[μ] b' t (.A, j)) ∧
        (¬ b' t (.A, j) =ᵐ[μ] d t (.A, j)) ∧
        (¬ a t (.A, j) =ᵐ[μ] d t (.A, j)) := by
  exact dated.three_on_field Z hZ

end Coeff
end
end FE189


namespace FE189
noncomputable section
namespace Coeff
open Filter Topology

/- An orthonormal family of random variables in L² will realize the
   calendar coefficients. First construct the linear extension for an
   arbitrary complete real Hilbert space. No enumeration is needed. -/
section OrthonormalSeries
variable {ι G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable (Y : ι → G) (hdiag : ∀ i, inner ℝ (Y i) (Y i) = 1)
  (hoff : ∀ i j, i ≠ j → inner ℝ (Y i) (Y j) = 0)

def part (x : space ι) (s : Finset ι) : G := ∑ i ∈ s, x.val i • Y i

def energy (x : space ι) (s : Finset ι) : ℝ := ∑ i ∈ s, x.val i ^ 2

include hdiag hoff in
theorem nested_inner (x : space ι) (s t : Finset ι) (hst : s ⊆ t) :
    inner ℝ (part Y x s) (part Y x t) = energy x s := by
  classical
  unfold part energy
  rw [sum_inner]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [inner_sum, Finset.sum_eq_single_of_mem i (hst hi)]
  · rw [real_inner_smul_left, real_inner_smul_right, hdiag, mul_one, pow_two]
  · intro j _ hj
    rw [real_inner_smul_left, real_inner_smul_right, hoff i j hj.symm,
      mul_zero, mul_zero]

include hdiag hoff in
theorem nested_distance (x : space ι) (s t : Finset ι) (hst : s ⊆ t) :
    dist (part Y x s) (part Y x t) ^ 2 = energy x t - energy x s := by
  have hts : inner ℝ (part Y x t) (part Y x s) = energy x s := by
    rw [real_inner_comm]
    exact nested_inner Y hdiag hoff x s t hst
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right, inner_sub_right, nested_inner Y hdiag hoff x s s (by rfl),
    nested_inner Y hdiag hoff x t t (by rfl), nested_inner Y hdiag hoff x s t hst, hts]
  ring

theorem energy_limit (x : space ι) : Tendsto (energy x) atTop (𝓝 (dot x x)) := by
  unfold energy dot
  simp only [pow_two]
  exact (products x x).hasSum

include hdiag hoff in
theorem part_cauchy (x : space ι) : CauchySeq (part Y x) := by
  classical
  have he : CauchySeq (energy x) := (energy_limit x).cauchySeq
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hp := half_pos hε
  obtain ⟨s₀, hs₀⟩ := Metric.cauchySeq_iff.mp he ((ε / 2) ^ 2) (sq_pos_of_pos hp)
  have hd (s t : Finset ι) (hs : s₀ ≤ s) (hst : s ⊆ t) :
      dist (part Y x s) (part Y x t) < ε / 2 := by
    have hh := hs₀ t (le_trans hs hst) s hs
    rw [Real.dist_eq] at hh
    have hq := (abs_lt.mp hh).2
    rw [← nested_distance Y hdiag hoff x s t hst] at hq
    by_contra hn
    exact (not_le_of_gt hq) (pow_le_pow_left₀ hp.le (le_of_not_gt hn) 2)
  refine ⟨s₀, fun s hs t ht => ?_⟩
  have ha := hd s (s ∪ t) hs Finset.subset_union_left
  have hb := hd t (s ∪ t) ht Finset.subset_union_right
  rw [dist_comm] at hb
  have hc := dist_triangle (part Y x s) (part Y x (s ∪ t)) (part Y x t)
  linarith only [ha, hb, hc]

variable [CompleteSpace G]

include hdiag hoff in
theorem series_summable (x : space ι) : Summable (fun i => x.val i • Y i) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (part_cauchy Y hdiag hoff x)
  exact ⟨y, hy⟩

def seriesMap (Y : ι → G) (hd : ∀ i, inner ℝ (Y i) (Y i) = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (Y i) (Y j) = 0) : space ι →ₗ[ℝ] G where
  toFun x := ∑' i, x.val i • Y i
  map_add' := by
    intro x y
    change (∑' i, (x.val i + y.val i) • Y i) =
      (∑' i, x.val i • Y i) + ∑' i, y.val i • Y i
    simp only [add_smul]
    exact (series_summable Y hd ho x).tsum_add (series_summable Y hd ho y)
  map_smul' := by
    intro c x
    change (∑' i, (c * x.val i) • Y i) = c • ∑' i, x.val i • Y i
    simp only [← smul_smul]
    exact ((series_summable Y hd ho x).hasSum.const_smul c).tsum_eq

theorem part_limit (x : space ι) :
    Tendsto (part Y x) atTop (𝓝 (seriesMap Y hdiag hoff x)) :=
  (series_summable Y hdiag hoff x).hasSum

theorem seriesMap_norm_sq (x : space ι) :
    ‖seriesMap Y hdiag hoff x‖ ^ 2 = inner ℝ x x := by
  have ht := (part_limit Y hdiag hoff x).norm.pow 2
  have he : (fun s => ‖part Y x s‖ ^ 2) = energy x := by
    funext s
    rw [← real_inner_self_eq_norm_sq]
    exact nested_inner Y hdiag hoff x s s (by rfl)
  change Tendsto (fun s => ‖part Y x s‖ ^ 2) atTop
    (𝓝 (‖seriesMap Y hdiag hoff x‖ ^ 2)) at ht
  rw [he] at ht
  exact tendsto_nhds_unique ht (energy_limit x)

end OrthonormalSeries
end Coeff

open MeasureTheory ProbabilityTheory

/- A scalar Fourier uniqueness property for finite measures with bounded
   complex weights. The proof below uses bounded trigonometric tests.
   The reduction avoids a multivariate characteristic function API. -/
def phase (x : ℝ) : ℂ := Complex.exp (↑x * Complex.I)

theorem phase_measurable : Measurable phase :=
  (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable

def PhaseCuts (Ω : Type) [MeasurableSpace Ω] : Prop :=
  ∀ (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A B X Y : Ω → ℝ), Measurable A → Measurable B → Measurable X → Measurable Y →
    (∀ u : ℝ, (∫ ω, phase (A ω + u * X ω) ∂μ) =
      ∫ ω, phase (B ω + u * Y ω) ∂ν) →
    ∀ s : Set ℝ, MeasurableSet s →
      (∫ ω in X ⁻¹' s, phase (A ω) ∂μ) = ∫ ω in Y ⁻¹' s, phase (B ω) ∂ν

section VectorLaws
variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]

def projection (c x : ι → ℝ) : ℝ := ∑ i, c i * x i

theorem projection_measurable (c : ι → ℝ) : Measurable (projection c) := by
  classical
  have hm (s : Finset ι) : Measurable (fun x : ι → ℝ => ∑ i ∈ s, c i * x i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (measurable_const.mul (measurable_pi_apply i)).add ih
  exact hm Finset.univ

def rectangle (s : Finset ι) (d : ι → Set ℝ) : Set (ι → ℝ) :=
  {x | ∀ i ∈ s, x i ∈ d i}

theorem rectangle_measurable (s : Finset ι) (d : ι → Set ℝ)
    (hd : ∀ i, MeasurableSet (d i)) : MeasurableSet (rectangle s d) := by
  have he : rectangle s d = ⋂ i, ⋂ (_ : i ∈ s), (fun x : ι → ℝ => x i) ⁻¹' d i := by
    ext x
    simp only [rectangle, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
  rw [he]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter
    (fun _ => measurable_pi_apply i (hd i)))

def rectangles (ι : Type) [Fintype ι] : Set (Set (ι → ℝ)) :=
  {s | ∃ d : ι → Set ℝ, (∀ i, MeasurableSet (d i)) ∧ s = rectangle Finset.univ d}

theorem rectangles_pi : IsPiSystem (rectangles ι) := by
  rintro s ⟨d, hd, rfl⟩ t ⟨e, he, rfl⟩ _
  refine ⟨fun i => d i ∩ e i, fun i => (hd i).inter (he i), ?_⟩
  ext x
  change ((∀ i ∈ Finset.univ, x i ∈ d i) ∧ (∀ i ∈ Finset.univ, x i ∈ e i)) ↔
    ∀ i ∈ Finset.univ, x i ∈ d i ∩ e i
  exact ⟨fun h i hi => ⟨h.1 i hi, h.2 i hi⟩,
    fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩⟩

theorem rectangles_generate : (inferInstance : MeasurableSpace (ι → ℝ)) =
    MeasurableSpace.generateFrom (rectangles ι) := by
  classical
  apply le_antisymm
  · change (⨆ i : ι, MeasurableSpace.comap (fun x : ι → ℝ => x i)
      (inferInstance : MeasurableSpace ℝ)) ≤ _
    apply iSup_le
    intro i s hs
    obtain ⟨v, hv, rfl⟩ := hs
    apply MeasurableSpace.measurableSet_generateFrom
    let d : ι → Set ℝ := fun j => if j = i then v else Set.univ
    refine ⟨d, ?_, ?_⟩
    · intro j
      by_cases h : j = i
      · simpa only [d, h, ↓reduceIte] using hv
      · simp [d, h]
    · ext x
      change x i ∈ v ↔ ∀ j ∈ Finset.univ, x j ∈ d j
      constructor
      · intro hx j _
        by_cases h : j = i
        · simpa only [d, h, ↓reduceIte] using hx
        · simp [d, h]
      · intro hx
        simpa only [d, ↓reduceIte] using hx i (Finset.mem_univ i)
  · apply MeasurableSpace.generateFrom_le
    rintro s ⟨d, hd, rfl⟩
    exact rectangle_measurable _ d hd

/- Equal scalar projection laws first give equal oscillatory integrals.
   Applying the one-coordinate cut repeatedly then gives integral equality
   on every finite rectangle. -/
theorem rectangle_phase {μ : Measure Ω} [IsProbabilityMeasure μ] (hc : PhaseCuts Ω)
    (f g : Ω → ι → ℝ) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ c : ι → ℝ, μ.map (fun ω => ∑ i, c i * f ω i) =
      μ.map (fun ω => ∑ i, c i * g ω i))
    (d : ι → Set ℝ) (hd : ∀ i, MeasurableSet (d i)) (s : Finset ι) (c : ι → ℝ) :
    (∫ ω in f ⁻¹' rectangle s d, phase (projection c (f ω)) ∂μ) =
      ∫ ω in g ⁻¹' rectangle s d, phase (projection c (g ω)) ∂μ := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    have he : rectangle (∅ : Finset ι) d = Set.univ := by
      ext x
      simp [rectangle]
    rw [he, Set.preimage_univ, Set.preimage_univ, Measure.restrict_univ]
    have hmap : μ.map (projection c ∘ f) = μ.map (projection c ∘ g) := h c
    have hm (w : Ω → ι → ℝ) (hw : Measurable w) :
        (∫ r, phase r ∂μ.map (projection c ∘ w)) =
          ∫ ω, phase (projection c (w ω)) ∂μ := by
      rw [integral_map ((projection_measurable c).comp hw).aemeasurable
        phase_measurable.aestronglyMeasurable]
      <;> rfl
    rw [← hm f hf, ← hm g hg, hmap]
  | @insert i s hi ih =>
    have hr (w : Ω → ι → ℝ) (hw : Measurable w) :
        μ.restrict (w ⁻¹' rectangle (insert i s) d) =
          (μ.restrict (w ⁻¹' rectangle s d)).restrict ((fun ω => w ω i) ⁻¹' d i) := by
      have he : w ⁻¹' rectangle (insert i s) d =
          ((fun ω => w ω i) ⁻¹' d i) ∩ (w ⁻¹' rectangle s d) := by
        ext ω
        simp [rectangle]
      have hm : MeasurableSet ((fun ω => w ω i) ⁻¹' d i) :=
        ((measurable_pi_apply i).comp hw) (hd i)
      rw [he, Measure.restrict_restrict hm]
    rw [hr f hf, hr g hg]
    refine hc _ _ (projection c ∘ f) (projection c ∘ g)
      (fun ω => f ω i) (fun ω => g ω i)
      ((projection_measurable c).comp hf) ((projection_measurable c).comp hg)
      ((measurable_pi_apply i).comp hf) ((measurable_pi_apply i).comp hg) ?_ (d i) (hd i)
    intro u
    let c' : ι → ℝ := fun j => c j + if j = i then u else 0
    have hplus (x : ι → ℝ) : projection c x + u * x i = projection c' x := by
      simp [projection, c', add_mul, Finset.sum_add_distrib, ite_mul]
    simp only [Function.comp_apply, hplus]
    exact ih c'

/- Uniqueness on a generating pi-system for finite measures, including
   the empty-index case of the finite-dimensional distribution. -/
theorem finite_ext_pi {α : Type} [m : MeasurableSpace α] {C : Set (Set α)}
    (hm : m = MeasurableSpace.generateFrom C) (hp : IsPiSystem C)
    {ν ξ : Measure α} [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (he : ∀ s ∈ C, ν s = ξ s) (ht : ν Set.univ = ξ Set.univ) : ν = ξ := by
  apply Measure.ext
  intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter hm hp with
  | empty => simp
  | basic s hs => exact he s hs
  | compl s hs ih =>
    rw [measure_compl hs (measure_ne_top ν s), measure_compl hs (measure_ne_top ξ s),
      ht, ih]
  | iUnion f hd hf ih =>
    rw [measure_iUnion hd hf, measure_iUnion hd hf]
    exact tsum_congr ih

theorem same_vector_law {μ : Measure Ω} [IsProbabilityMeasure μ] (hc : PhaseCuts Ω)
    (f g : Ω → ι → ℝ) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ c : ι → ℝ, μ.map (fun ω => ∑ i, c i * f ω i) =
      μ.map (fun ω => ∑ i, c i * g ω i)) : μ.map f = μ.map g := by
  apply finite_ext_pi rectangles_generate rectangles_pi
  · rintro t ⟨d, hd, rfl⟩
    have hm := rectangle_measurable Finset.univ d hd
    rw [Measure.map_apply hf hm, Measure.map_apply hg hm]
    have he := rectangle_phase hc f g hf hg h d hd Finset.univ 0
    have hr : (μ (f ⁻¹' rectangle Finset.univ d)).toReal =
        (μ (g ⁻¹' rectangle Finset.univ d)).toReal := by
      simpa [phase, projection, integral_const, Measure.real, Complex.real_smul] using he
    have ht := congrArg ENNReal.ofReal hr
    simpa only [ENNReal.ofReal_toReal (measure_ne_top μ _)] using ht
  · rw [Measure.map_apply hf MeasurableSet.univ, Measure.map_apply hg MeasurableSet.univ,
      Set.preimage_univ, Set.preimage_univ]

end VectorLaws

section NormalMarginals
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {qExp : ENNReal} [hqExp : Fact (1 ≤ qExp)]

/- Finite sums of representatives of L² classes agree almost surely
   with representatives of the corresponding vector sums. -/
theorem lp_projection (T : E →ₗ[ℝ] Lp ℝ qExp μ) {ι : Type}
    (s : Finset ι) (c : ι → ℝ) (f : ι → E) :
    ⇑(T (∑ i ∈ s, c i • f i)) =ᵐ[μ] fun ω => ∑ i ∈ s, c i * T (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, map_zero]
    apply Lp.coeFn_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (c i • T (f i)) (T (∑ j ∈ s, c j • f j)),
      Lp.coeFn_smul (c i) (T (f i)), ih] with ω ha hb hc
    exact ha.trans (congrArg₂ (fun a b : ℝ => a + b) hb hc)

variable [IsProbabilityMeasure μ]

/- The only distributional hypothesis here is the ordinary univariate
   normal law for each linear combination. Gram invariance is derived. -/
def radialFromL2 (hc : PhaseCuts Ω) (T : E →ₗ[ℝ] Lp ℝ qExp μ) (law : ℝ → Measure ℝ)
    (hT : ∀ x, μ.map ⇑(T x) = law (inner ℝ x x)) :
    RadialField μ E where
  rv x := ⇑(T x)
  meas x := (Lp.stronglyMeasurable (T x)).measurable
  integ x := (Lp.memLp (T x)).integrable hqExp.out
  map_plus := by
    intro x y
    rw [map_add]
    exact Lp.coeFn_add _ _
  map_scale := by
    intro c x
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  gram := by
    intro ι _ f g he
    apply same_vector_law hc (fun ω i => T (f i) ω) (fun ω i => T (g i) ω)
      (Measurable.of_eval (fun i => (Lp.stronglyMeasurable (T (f i))).measurable))
      (Measurable.of_eval (fun i => (Lp.stronglyMeasurable (T (g i))).measurable))
    intro c
    have hs (u : ι → E) : μ.map (fun ω => ∑ i, c i * T (u i) ω) =
        μ.map ⇑(T (∑ i, c i • u i)) :=
      Measure.map_congr (lp_projection T Finset.univ c u).symm
    rw [hs f, hs g, hT, hT]
    have hinner : inner ℝ (∑ i, c i • f i) (∑ i, c i • f i) =
        inner ℝ (∑ i, c i • g i) (∑ i, c i • g i) := by
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, he]
    rw [hinner]

/- The scalar exponential moment needed for admissibility transfers
   directly from the one-dimensional distribution of each L² class. -/
theorem standard_radialFromL2 (hc : PhaseCuts Ω) (T : E →ₗ[ℝ] Lp ℝ qExp μ)
    (law : ℝ → Measure ℝ)
    (hT : ∀ x, μ.map ⇑(T x) = law (inner ℝ x x))
    (hm : ∀ v : ℝ, 0 ≤ v → (∫ r, Real.exp r ∂law v) = Real.exp (v / 2)) :
    (radialFromL2 hc T law hT).Standard := by
  intro x
  change (∫ ω, Real.exp (T x ω) ∂μ) = Real.exp (inner ℝ x x / 2)
  have hv : 0 ≤ inner ℝ x x := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have he := hm (inner ℝ x x) hv
  rw [← hT x, integral_map (Lp.stronglyMeasurable (T x)).measurable.aemeasurable
    Real.continuous_exp.measurable.aestronglyMeasurable] at he
  exact he

end NormalMarginals


end
end FE189





namespace FE189
noncomputable section
open Filter Topology MeasureTheory

/- To prove the scalar Fourier cut property, generate bounded real
   multipliers from shifted sines by algebra and bounded pointwise limits.
   The following approximation is elementary and requires no Fourier
   inversion theorem or polynomial approximation library. -/
inductive TrigTest : (ℝ → ℝ) → Prop where
  | const (c : ℝ) : TrigTest (fun _ => c)
  | sine (a u : ℝ) : TrigTest (fun x => Real.sin (u * (x - a)))
  | add {f g : ℝ → ℝ} : TrigTest f → TrigTest g → TrigTest (fun x => f x + g x)
  | mul {f g : ℝ → ℝ} : TrigTest f → TrigTest g → TrigTest (fun x => f x * g x)
  | limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (M : ℝ) :
      (∀ n, TrigTest (f n)) → (∀ n x, |f n x| ≤ M) →
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → TrigTest g

namespace TrigTest

theorem sub {f g : ℝ → ℝ} (hf : TrigTest f) (hg : TrigTest g) :
    TrigTest (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem half {f : ℝ → ℝ} (hf : TrigTest f) :
    TrigTest (fun x => f x / 2) := by
  simpa only [div_eq_mul_inv] using hf.mul (const (2 : ℝ)⁻¹)

/- This polynomial fixes -1, 0 and 1. On (0,1] its iterates increase
   to 1, and oddness gives the behavior on the negative half interval. -/
def amplify (x : ℝ) : ℝ := x + x * (1 - x * x) / 2

def iterAmp (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => amplify (iterAmp x n)

theorem amplify_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    x ≤ amplify x ∧ amplify x ≤ 1 := by
  constructor
  · have hq : 0 ≤ 1 - x * x := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg zero_le_one hx)]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hx hq) (by norm_num))
  · have he : 1 - amplify x = (1 - x) ^ 2 * (2 + x) / 2 := by
      unfold amplify
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity

theorem amplify_continuous : Continuous amplify := by
  have hi : Continuous (fun x : ℝ => x) := continuous_id
  exact hi.add ((hi.mul (continuous_const.sub (hi.mul hi))).div_const 2)

theorem iterAmp_neg (x : ℝ) (n : ℕ) : iterAmp (-x) n = -iterAmp x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterAmp, iterAmp, ih]
    unfold amplify
    ring

theorem iterAmp_zero (n : ℕ) : iterAmp 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterAmp, ih]; simp [amplify]

theorem iterAmp_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    x ≤ iterAmp x n ∧ iterAmp x n ≤ 1 := by
  induction n with
  | zero => exact ⟨le_rfl, hu⟩
  | succ n ih =>
    have h := amplify_bounds (le_trans hx ih.1) ih.2
    exact ⟨le_trans ih.1 h.1, h.2⟩

theorem iterAmp_abs {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : |iterAmp x n| ≤ 1 := by
  rcases le_total 0 x with h | h
  · have hb := iterAmp_bounds h (abs_le.mp hx).2 n
    rw [abs_of_nonneg (le_trans h hb.1)]
    exact hb.2
  · have hn : 0 ≤ -x := neg_nonneg.mpr h
    have hu : -x ≤ 1 := by linarith only [(abs_le.mp hx).1]
    have hb := iterAmp_bounds hn hu n
    rw [← abs_neg, ← iterAmp_neg, abs_of_nonneg (le_trans hn hb.1)]
    exact hb.2

theorem iterAmp_pos_limit {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    Tendsto (iterAmp x) atTop (𝓝 1) := by
  have hb := iterAmp_bounds hx.le hu
  have hmono : Monotone (iterAmp x) := by
    apply monotone_nat_of_le_succ
    intro n
    exact (amplify_bounds (le_trans hx.le (hb n).1) (hb n).2).1
  have hbd : BddAbove (Set.range (iterAmp x)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hb n).2
  let y : ℝ := ⨆ n, iterAmp x n
  have ht : Tendsto (iterAmp x) atTop (𝓝 y) := tendsto_atTop_ciSup hmono hbd
  have hy : 0 < y := lt_of_lt_of_le hx
    (ge_of_tendsto ht (Eventually.of_forall (fun n => (hb n).1)))
  have ht' : Tendsto (fun n => amplify (iterAmp x n)) atTop (𝓝 y) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have he : amplify y = y :=
    tendsto_nhds_unique ((amplify_continuous.tendsto y).comp ht) ht'
  have hp : y * (1 - y * y) = 0 := by
    unfold amplify at he
    linarith only [he]
  have hq := (mul_eq_zero.mp hp).resolve_left hy.ne'
  have hr : (1 - y) * (1 + y) = 0 := by linarith only [hq]
  have h1 : y = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right (by linarith only [hy]))).symm
  rw [h1] at ht
  exact ht

/- The second polynomial removes both nonpositive limiting values.
   In particular the resulting indicator excludes the threshold itself. -/
def positivePartTest (x : ℝ) : ℝ := (x * x + x) / 2

theorem positivePartTest_continuous : Continuous positivePartTest := by
  have hi : Continuous (fun x : ℝ => x) := continuous_id
  exact ((hi.mul hi).add hi).div_const 2

theorem positivePartTest_bound {x : ℝ} (hx : |x| ≤ 1) :
    |positivePartTest x| ≤ 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have hq := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)
  unfold positivePartTest
  rw [abs_le]
  constructor <;> nlinarith only [hl, hu, hq, sq_nonneg x]

theorem positivePartTest_limit {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (fun n => positivePartTest (iterAmp x n)) atTop
      (𝓝 (if 0 < x then (1 : ℝ) else 0)) := by
  rcases lt_trichotomy x 0 with hn | hz | hp
  · have hu : -x ≤ 1 := by linarith only [(abs_le.mp hx).1]
    have ht : Tendsto (fun n => -iterAmp (-x) n) atTop (𝓝 (-1 : ℝ)) :=
      (iterAmp_pos_limit (neg_pos.mpr hn) hu).neg
    simp only [iterAmp_neg, neg_neg] at ht
    have hc := (positivePartTest_continuous.tendsto (-1)).comp ht
    rw [if_neg (not_lt.mpr hn.le)]
    have he : positivePartTest (-1) = 0 := by norm_num [positivePartTest]
    rw [he] at hc
    exact hc
  · subst x
    simp only [iterAmp_zero, lt_self_iff_false, ↓reduceIte]
    have he : positivePartTest 0 = 0 := by norm_num [positivePartTest]
    rw [he]
    exact tendsto_const_nhds
  · have hc := (positivePartTest_continuous.tendsto 1).comp
      (iterAmp_pos_limit hp (abs_le.mp hx).2)
    have he : positivePartTest 1 = 1 := by norm_num [positivePartTest]
    rw [he] at hc
    rw [if_pos hp]
    exact hc

theorem iterAmp_test {f : ℝ → ℝ} (hf : TrigTest f) (n : ℕ) :
    TrigTest (fun x => iterAmp (f x) n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact ih.add (ih.mul ((const 1).sub (ih.mul ih))).half

theorem positive_indicator {f : ℝ → ℝ} (hf : TrigTest f) (hb : ∀ x, |f x| ≤ 1) :
    TrigTest (fun x => if 0 < f x then 1 else 0) := by
  refine limit (f := fun n x => positivePartTest (iterAmp (f x) n)) 1 ?_ ?_ ?_
  · intro n
    have ht := iterAmp_test hf n
    exact ((ht.mul ht).add ht).half
  · intro n x
    exact positivePartTest_bound (iterAmp_abs (hb x) n)
  · intro x
    exact positivePartTest_limit (hb x)

end TrigTest
end
end FE189


namespace FE189
noncomputable section
open Filter Topology MeasureTheory

namespace TrigTest

theorem measurable {f : ℝ → ℝ} (hf : TrigTest f) : Measurable f := by
  induction hf with
  | const => exact measurable_const
  | sine a u =>
    exact Real.continuous_sin.measurable.comp
      (measurable_const.mul (measurable_id.sub measurable_const))
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig
  | limit M _ _ ht ih =>
    exact measurable_of_tendsto_metrizable ih (tendsto_pi_nhds.mpr ht)

theorem bounded {f : ℝ → ℝ} (hf : TrigTest f) : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  induction hf with
  | const c => exact ⟨|c|, fun _ => le_rfl⟩
  | sine a u => exact ⟨1, fun _ => Real.abs_sin_le_one _⟩
  | add _ _ ih ig =>
    obtain ⟨M, hm⟩ := ih
    obtain ⟨N, hn⟩ := ig
    exact ⟨M + N, fun x => (abs_add_le _ _).trans (add_le_add (hm x) (hn x))⟩
  | mul _ _ ih ig =>
    obtain ⟨M, hm⟩ := ih
    obtain ⟨N, hn⟩ := ig
    refine ⟨M * N, fun x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hm x) (hn x) (abs_nonneg _) ((abs_nonneg _).trans (hm x))
  | limit M _ hb ht _ =>
    exact ⟨M, fun x => le_of_tendsto (ht x).abs (Eventually.of_forall (fun n => hb n x))⟩

/- The positive sine test at frequencies decreasing to zero recovers
   the indicator of an open ray, including the correct value at its endpoint. -/
def hit (s : Set ℝ) : ℝ → ℝ := s.indicator (fun _ => (1 : ℝ))

theorem hit_yes {s : Set ℝ} {x : ℝ} (hx : x ∈ s) : hit s x = 1 :=
  Set.indicator_of_mem hx _

theorem hit_no {s : Set ℝ} {x : ℝ} (hx : x ∉ s) : hit s x = 0 :=
  Set.indicator_of_notMem hx _

theorem hit_bound (s : Set ℝ) (x : ℝ) : |hit s x| ≤ 1 := by
  by_cases hx : x ∈ s
  · rw [hit_yes hx, abs_one]
  · rw [hit_no hx, abs_zero]
    exact zero_le_one

theorem small_sine_sign {y : ℝ} (hy : |y| < 2) : 0 < Real.sin y ↔ 0 < y := by
  constructor
  · intro hs
    rcases lt_trichotomy y 0 with hn | hz | hp
    · have h := Real.sin_pos_of_pos_of_le_two (neg_pos.mpr hn)
        (by linarith only [(abs_lt.mp hy).1])
      rw [Real.sin_neg] at h
      linarith only [h, hs]
    · rw [hz, Real.sin_zero] at hs
      exact False.elim (lt_irrefl _ hs)
    · exact hp
  · intro hp
    exact Real.sin_pos_of_pos_of_le_two hp (abs_lt.mp hy).2.le

theorem hit_Ioi (a : ℝ) : TrigTest (hit (Set.Ioi a)) := by
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < u n := by unfold u; positivity
  let f : ℕ → ℝ → ℝ := fun n x => if 0 < Real.sin (u n * (x - a)) then 1 else 0
  refine limit (f := f) 1 ?_ ?_ ?_
  · intro n
    exact positive_indicator (sine a (u n)) (fun x => Real.abs_sin_le_one _)
  · intro n x
    unfold f
    split <;> norm_num
  · intro x
    have ht : Tendsto (fun n => u n * (x - a)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hu.mul_const (x - a)
    have hc : Tendsto (fun _ : ℕ => hit (Set.Ioi a) x) atTop (𝓝 (hit (Set.Ioi a) x)) :=
      tendsto_const_nhds
    apply hc.congr'
    filter_upwards [Metric.tendsto_nhds.mp ht 2 (by norm_num)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    by_cases hx : a < x
    · have hs := (small_sine_sign hn).2 (mul_pos (hp n) (sub_pos.mpr hx))
      have hm : x ∈ Set.Ioi a := hx
      simp only [hit_yes hm, f, hs, ↓reduceIte]
    · have hs : ¬ 0 < Real.sin (u n * (x - a)) := by
        rw [small_sine_sign hn]
        exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (hp n).le
          (sub_nonpos.mpr (le_of_not_gt hx)))
      have hm : x ∉ Set.Ioi a := hx
      simp only [hit_no hm, f, hs, ↓reduceIte]

theorem hit_empty : TrigTest (hit ∅) := by
  have he : hit ∅ = fun _ => 0 := funext fun _ => hit_no (Set.notMem_empty _)
  rw [he]
  exact const 0

theorem hit_compl {s : Set ℝ} (hs : TrigTest (hit s)) : TrigTest (hit sᶜ) := by
  have he : hit sᶜ = fun x => 1 - hit s x := by
    funext x
    by_cases hx : x ∈ s
    · have hn : x ∉ sᶜ := fun h => h hx
      rw [hit_no hn, hit_yes hx, sub_self]
    · have hy : x ∈ sᶜ := hx
      rw [hit_yes hy, hit_no hx, sub_zero]
  rw [he]
  exact (const 1).sub hs

theorem hit_union {s t : Set ℝ} (hs : TrigTest (hit s)) (ht : TrigTest (hit t)) :
    TrigTest (hit (s ∪ t)) := by
  have he : hit (s ∪ t) = fun x => hit s x + hit t x - hit s x * hit t x := by
    funext x
    by_cases hx : x ∈ s
    · have hu : x ∈ s ∪ t := Or.inl hx
      rw [hit_yes hu, hit_yes hx]
      ring
    · rw [hit_no hx]
      by_cases hy : x ∈ t
      · have hu : x ∈ s ∪ t := Or.inr hy
        rw [hit_yes hu, hit_yes hy]
        ring
      · have hu : x ∉ s ∪ t := fun h => h.elim hx hy
        rw [hit_no hu, hit_no hy]
        ring
  rw [he]
  exact (hs.add ht).sub (hs.mul ht)

theorem hit_iUnion (d : ℕ → Set ℝ) (hd : ∀ n, TrigTest (hit (d n))) :
    TrigTest (hit (⋃ n, d n)) := by
  have hf (s : Finset ℕ) : TrigTest (hit (⋃ k ∈ s, d k)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hit_empty
    | @insert i s hi ih =>
      have he : (⋃ k ∈ insert i s, d k) = d i ∪ ⋃ k ∈ s, d k := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨k, hk, hx⟩
          rcases hk with rfl | hk
          · exact Or.inl hx
          · exact Or.inr ⟨k, hk, hx⟩
        · rintro (hx | ⟨k, hk, hx⟩)
          · exact ⟨i, Or.inl rfl, hx⟩
          · exact ⟨k, Or.inr hk, hx⟩
      rw [he]
      exact hit_union (hd i) ih
  let s : ℕ → Set ℝ := fun n => ⋃ k ∈ Finset.range n, d k
  refine limit (f := fun n => hit (s n)) 1 (fun n => hf _) (fun n => hit_bound _) ?_
  intro x
  have hc : Tendsto (fun _ : ℕ => hit (⋃ n, d n) x) atTop (𝓝 (hit (⋃ n, d n) x)) :=
    tendsto_const_nhds
  apply hc.congr'
  by_cases hx : x ∈ ⋃ n, d n
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hm : x ∈ s n := Set.mem_iUnion.mpr ⟨k,
      Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hn, hk⟩⟩
    exact (hit_yes hx).trans (hit_yes hm).symm
  · refine Eventually.of_forall (fun n => ?_)
    have hm : x ∉ s n := by
      intro h
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      obtain ⟨_, hk'⟩ := Set.mem_iUnion.mp hk
      exact hx (Set.mem_iUnion.mpr ⟨k, hk'⟩)
    exact (hit_no hx).trans (hit_no hm).symm

theorem hit_borel (s : Set ℝ) (hs : MeasurableSet s) : TrigTest (hit s) := by
  have hm : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (Set.range (Set.Ioi : ℝ → Set ℝ)) := by
    rw [← borel_eq_generateFrom_Ioi]
    exact BorelSpace.measurable_eq
  induction s, hs using MeasurableSpace.induction_on_inter hm isPiSystem_Ioi with
  | empty => exact hit_empty
  | basic t ht =>
    obtain ⟨a, rfl⟩ := ht
    exact hit_Ioi a
  | compl t _ ih => exact hit_compl ih
  | iUnion d _ _ ih => exact hit_iUnion d ih

end TrigTest

/- A bounded convergence lemma for complex integrals, derived directly
   from the corresponding theorem for nonnegative extended integrals. -/
section BoundedIntegrals
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem bounded_complex_limit {F : ℕ → Ω → ℂ} {g : Ω → ℂ}
    (hF : ∀ n, Measurable (F n)) (M : ℝ) (hb : ∀ n ω, ‖F n ω‖ ≤ M)
    (ht : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => ∫ ω, F n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  have hg : Measurable g := measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr ht)
  have hgb (ω : Ω) : ‖g ω‖ ≤ M :=
    le_of_tendsto (ht ω).norm (Eventually.of_forall (fun n => hb n ω))
  have hi (w : Ω → ℂ) (hw : Measurable w) (h : ∀ ω, ‖w ω‖ ≤ M) : Integrable w μ :=
    (integrable_const M).mono' hw.aestronglyMeasurable (Eventually.of_forall h)
  let D : ℕ → Ω → ENNReal := fun n ω => ENNReal.ofReal ‖F n ω - g ω‖
  have hD (n : ℕ) : Measurable (D n) :=
    ENNReal.continuous_ofReal.measurable.comp ((hF n).sub hg).norm
  have hDb (n : ℕ) : D n ≤ᵐ[μ] fun _ => ENNReal.ofReal (M + M) := by
    refine Eventually.of_forall (fun ω => ENNReal.ofReal_le_ofReal ?_)
    exact (norm_sub_le _ _).trans (add_le_add (hb n ω) (hgb ω))
  have hfin : (∫⁻ _ω : Ω, ENNReal.ofReal (M + M) ∂μ) ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
  have hlim (ω : Ω) : Tendsto (fun n => D n ω) atTop (𝓝 0) := by
    have he : Tendsto (fun n => ‖F n ω - g ω‖) atTop (𝓝 ‖g ω - g ω‖) :=
      ((ht ω).sub tendsto_const_nhds).norm
    have hh := (ENNReal.continuous_ofReal.tendsto _).comp he
    simpa only [D, Function.comp_def, sub_self, norm_zero, ENNReal.ofReal_zero] using hh
  have hl : Tendsto (fun n => ∫⁻ ω, D n ω ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := D) (f := fun _ => 0) (fun _ => ENNReal.ofReal (M + M)) hD hDb hfin
      (Eventually.of_forall hlim)
    simpa using h
  have hr : Tendsto (fun n => (∫⁻ ω, D n ω ∂μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hr.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm, ← integral_sub (hi _ (hF n) (hb n)) (hi _ hg hgb)]
  apply lt_of_le_of_lt (norm_integral_le_integral_norm _)
  change (∫ ω, ‖(F n - g) ω‖ ∂μ) < ε
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun ω => norm_nonneg _))
    ((hF n).sub hg).norm.aestronglyMeasurable]
  exact hn

end BoundedIntegrals

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem sine_as_phase (x : ℝ) :
    (↑(Real.sin x) : ℂ) = -(Complex.I / 2) * (phase x - phase (-x)) := by
  simp only [phase, Complex.ofReal_sin, Complex.ofReal_neg, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  calc
    _ = -Complex.sin (x : ℂ) * (Complex.I * Complex.I) := by
      rw [Complex.I_mul_I]
      ring
    _ = _ := by ring

theorem sine_modulation (t u a x : ℝ) (w : ℂ) :
    phase (t * x) * ((↑(Real.sin (u * (x - a))) : ℂ) * w) =
      (-(Complex.I / 2) * phase (-(u * a))) * (phase ((t + u) * x) * w) -
      (-(Complex.I / 2) * phase (u * a)) * (phase ((t - u) * x) * w) := by
  rw [sine_as_phase, show -(u * (x - a)) = -(u * x) + u * a by ring,
    show u * (x - a) = u * x + -(u * a) by ring,
    show (t + u) * x = t * x + u * x by ring,
    show (t - u) * x = t * x + -(u * x) by ring]
  simp only [phase_add]
  ring

section WeightedFourier
variable {Ω : Type} [MeasurableSpace Ω]

structure Limited (W : Ω → ℂ) : Prop where
  meas : Measurable W
  bound : ∃ M : ℝ, ∀ ω, ‖W ω‖ ≤ M

def twist (f : ℝ → ℝ) (X : Ω → ℝ) (W : Ω → ℂ) (ω : Ω) : ℂ :=
  ↑(f (X ω)) * W ω

theorem Limited.phase_of {A : Ω → ℝ} (hA : Measurable A) :
    Limited (fun ω => phase (A ω)) :=
  ⟨phase_measurable.comp hA, 1, fun ω => (phase_norm _).le⟩

theorem Limited.integrable {W : Ω → ℂ} (hw : Limited W)
    {μ : Measure Ω} [IsFiniteMeasure μ] : Integrable W μ := by
  obtain ⟨M, hm⟩ := hw.bound
  exact (integrable_const M).mono' hw.meas.aestronglyMeasurable (Eventually.of_forall hm)

theorem Limited.wave {W : Ω → ℂ} (hw : Limited W) {X : Ω → ℝ}
    (hX : Measurable X) (t : ℝ) : Limited (fun ω => phase (t * X ω) * W ω) := by
  obtain ⟨M, hm⟩ := hw.bound
  refine ⟨(phase_measurable.comp (measurable_const.mul hX)).mul hw.meas, M, fun ω => ?_⟩
  rw [norm_mul, phase_norm, one_mul]
  exact hm ω

theorem norm_real_cast (x : ℝ) : ‖(x : ℂ)‖ = |x| := by simp

theorem Limited.twisted {W : Ω → ℂ} (hw : Limited W) {X : Ω → ℝ}
    (hX : Measurable X) {f : ℝ → ℝ} (hf : TrigTest f) : Limited (twist f X W) := by
  obtain ⟨M, hm⟩ := hw.bound
  obtain ⟨N, hn⟩ := hf.bounded
  refine ⟨(Complex.continuous_ofReal.measurable.comp (hf.measurable.comp hX)).mul hw.meas,
    N * M, fun ω => ?_⟩
  rw [twist, norm_mul, norm_real_cast]
  exact mul_le_mul (hn _) (hm ω) (norm_nonneg _) ((abs_nonneg _).trans (hn (X ω)))

variable {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def Matches (μ ν : Measure Ω) (X Y : Ω → ℝ) (W Z : Ω → ℂ) : Prop :=
  ∀ t : ℝ, (∫ ω, phase (t * X ω) * W ω ∂μ) = ∫ ω, phase (t * Y ω) * Z ω ∂ν

theorem twist_limit {X : Ω → ℝ} (hX : Measurable X) {W : Ω → ℂ} (hw : Limited W)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (M : ℝ) (hf : ∀ n, TrigTest (f n))
    (hb : ∀ n x, |f n x| ≤ M) (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (t : ℝ) :
    Tendsto (fun n => ∫ ω, phase (t * X ω) * twist (f n) X W ω ∂μ) atTop
      (𝓝 (∫ ω, phase (t * X ω) * twist g X W ω ∂μ)) := by
  obtain ⟨N, hn⟩ := hw.bound
  refine bounded_complex_limit
    (fun n => ((hw.twisted hX (hf n)).wave hX t).meas) (M * N) ?_ ?_
  · intro n ω
    rw [norm_mul, phase_norm, one_mul, twist, norm_mul, norm_real_cast]
    exact mul_le_mul (hb n _) (hn ω) (norm_nonneg _)
      ((abs_nonneg _).trans (hb n (X ω)))
  · intro ω
    have hc := (Complex.continuous_ofReal.tendsto _).comp (ht (X ω))
    exact (hc.mul_const (W ω)).const_mul (phase (t * X ω))

theorem sine_integral {X : Ω → ℝ} (hX : Measurable X) {W : Ω → ℂ}
    (hw : Limited W) (t u a : ℝ) :
    (∫ ω, phase (t * X ω) * twist (fun x => Real.sin (u * (x - a))) X W ω ∂μ) =
      (-(Complex.I / 2) * phase (-(u * a))) *
        (∫ ω, phase ((t + u) * X ω) * W ω ∂μ) -
      (-(Complex.I / 2) * phase (u * a)) *
        (∫ ω, phase ((t - u) * X ω) * W ω ∂μ) := by
  simp only [twist, sine_modulation]
  rw [integral_sub ((hw.wave hX (t + u)).integrable.const_mul _)
    ((hw.wave hX (t - u)).integrable.const_mul _), integral_const_mul, integral_const_mul]

/- Equality at every frequency is closed under multiplication by a
   common scalar test of the corresponding coordinate on either side.
   Generalizing the weights makes the product step compositional. -/
theorem test_match {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {f : ℝ → ℝ} (hf : TrigTest f) {W Z : Ω → ℂ} (hw : Limited W) (hz : Limited Z)
    (hm : Matches μ ν X Y W Z) : Matches μ ν X Y (twist f X W) (twist f Y Z) := by
  induction hf generalizing W Z with
  | const c =>
    intro t
    have he (x : ℝ) (w : ℂ) : phase (t * x) * ((c : ℂ) * w) =
        (c : ℂ) * (phase (t * x) * w) := mul_left_comm _ _ _
    simp only [twist, he, integral_const_mul, hm t]
  | sine a u =>
    intro t
    rw [sine_integral hX hw, sine_integral hY hz, hm (t + u), hm (t - u)]
  | @add f g hf hg ihf ihg =>
    intro t
    simp only [twist, Complex.ofReal_add, add_mul, mul_add]
    change (∫ ω, phase (t * X ω) * twist f X W ω +
      phase (t * X ω) * twist g X W ω ∂μ) =
      ∫ ω, phase (t * Y ω) * twist f Y Z ω +
        phase (t * Y ω) * twist g Y Z ω ∂ν
    rw [integral_add ((hw.twisted hX hf).wave hX t).integrable
      ((hw.twisted hX hg).wave hX t).integrable,
      integral_add ((hz.twisted hY hf).wave hY t).integrable
      ((hz.twisted hY hg).wave hY t).integrable]
    exact congrArg₂ (· + ·) (ihf hw hz hm t) (ihg hw hz hm t)
  | @mul f g hf hg ihf ihg =>
    have he := ihf (hw.twisted hX hg) (hz.twisted hY hg) (ihg hw hz hm)
    simpa only [Matches, twist, Complex.ofReal_mul, mul_assoc] using he
  | @limit f g M hf hb ht ih =>
    intro t
    have ha := twist_limit (μ := μ) hX hw M hf hb ht t
    have hb' := twist_limit (μ := ν) hY hz M hf hb ht t
    apply tendsto_nhds_unique ha
    exact hb'.congr' (Eventually.of_forall (fun n => (ih n hw hz hm t).symm))

theorem integral_twist_hit {X : Ω → ℝ} (hX : Measurable X) {W : Ω → ℂ}
    (hw : Limited W) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫ ω, twist (TrigTest.hit s) X W ω ∂μ) = ∫ ω in X ⁻¹' s, W ω ∂μ := by
  let S := X ⁻¹' s
  let w := twist (TrigTest.hit s) X W
  have hS : MeasurableSet S := hX hs
  have hi : Integrable w μ := (hw.twisted hX (TrigTest.hit_borel s hs)).integrable
  have h1 : (∫ ω in S, w ω ∂μ) = ∫ ω in S, W ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hS] with ω hω
    have hm : X ω ∈ s := hω
    simp only [w, twist, TrigTest.hit_yes hm, Complex.ofReal_one, one_mul]
  have h0 : (∫ ω in Sᶜ, w ω ∂μ) = 0 := by
    calc
      _ = ∫ _ω in Sᶜ, (0 : ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hS.compl] with ω hω
        have hm : X ω ∉ s := hω
        simp only [w, twist, TrigTest.hit_no hm, Complex.ofReal_zero, zero_mul]
      _ = _ := by simp
  calc
    _ = ∫ ω, w ω ∂(μ.restrict S + μ.restrict Sᶜ) := by
      rw [Measure.restrict_add_restrict_compl hS]
    _ = _ := by
      rw [integral_add_measure (hi.mono_measure Measure.restrict_le_self)
        (hi.mono_measure Measure.restrict_le_self), h1, h0, add_zero]

end WeightedFourier

/- One-dimensional Fourier uniqueness with complex weights. The test
   closure argument works for all finite measures and arbitrary Borel cuts. -/
theorem phaseCuts (Ω : Type) [MeasurableSpace Ω] : PhaseCuts Ω := by
  intro μ ν _ _ A B X Y hA hB hX hY he s hs
  have hw := Limited.phase_of hA
  have hz := Limited.phase_of hB
  have hm : Matches μ ν X Y (fun ω => phase (A ω)) (fun ω => phase (B ω)) := by
    intro t
    have ha (x z : ℝ) : phase (t * x) * phase z = phase (z + t * x) := by
      rw [add_comm, phase_add]
    simp only [ha]
    exact he t
  have hr := test_match hX hY (TrigTest.hit_borel s hs) hw hz hm 0
  simp only [zero_mul, phase_zero, one_mul] at hr
  exact (integral_twist_hit (μ := μ) hX hw s hs).symm.trans
    (hr.trans (integral_twist_hit (μ := ν) hY hz s hs))

/- The ordinary scalar uniqueness theorem follows by taking both
   auxiliary phase variables equal to zero. -/
theorem scalar_fourier_unique {Ω : Type} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ t : ℝ, (∫ ω, phase (t * X ω) ∂μ) = ∫ ω, phase (t * Y ω) ∂ν) :
    μ.map X = ν.map Y := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hX hs, Measure.map_apply hY hs]
  have he := phaseCuts Ω μ ν (fun _ => 0) (fun _ => 0) X Y
    measurable_const measurable_const hX hY (by simpa only [zero_add] using h) s hs
  have hr : (μ (X ⁻¹' s)).toReal = (ν (Y ⁻¹' s)).toReal := by
    simpa [phase_zero, integral_const, Measure.real, Complex.real_smul] using he
  have ht := congrArg ENNReal.ofReal hr
  simpa only [ENNReal.ofReal_toReal (measure_ne_top μ _),
    ENNReal.ofReal_toReal (measure_ne_top ν _)] using ht

end
end FE189



namespace FE189
noncomputable section
open Filter Topology MeasureTheory

/- Continuity of the Fourier integral in L¹. The estimate uses continuity
   of the complex exponential at zero and its global bound on the
   imaginary axis. This avoids any differentiability requirement. -/
theorem phase_modulus (t ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ,
      ‖phase (t * x) - phase (t * y)‖ ≤ ε + C * ‖x - y‖ := by
  have hr : Continuous (fun z : ℝ => t * z) := continuous_const.mul continuous_id
  have hc : Continuous (fun z : ℝ => phase (t * z)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hr).mul continuous_const)
  have ht : Tendsto (fun z : ℝ => phase (t * z)) (𝓝 0) (𝓝 1) := by
    simpa only [mul_zero, phase_zero] using hc.tendsto 0
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp ht ε hε)
  have hC : 0 < 2 / δ := div_pos (by norm_num) hδ
  have hb (z : ℝ) : ‖phase (t * z) - 1‖ ≤ ε + (2 / δ) * ‖z‖ := by
    by_cases hz : ‖z‖ < δ
    · have hm : z ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hz
      have hh : dist (phase (t * z)) 1 < ε := hd hm
      rw [dist_eq_norm] at hh
      exact hh.le.trans (le_add_of_nonneg_right (mul_nonneg hC.le (norm_nonneg _)))
    · have hu : ‖phase (t * z) - 1‖ ≤ 2 := by
        apply le_trans (norm_sub_le _ _)
        norm_num [phase_norm]
      have hl : 2 ≤ 2 / δ * ‖z‖ := by
        calc
          _ = 2 / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hz) hC.le
      exact hu.trans (hl.trans (le_add_of_nonneg_left hε.le))
  refine ⟨2 / δ, hC, fun x y => ?_⟩
  have he : phase (t * x) - phase (t * y) =
      (phase (t * (x - y)) - 1) * phase (t * y) := by
    rw [sub_mul, one_mul, ← phase_add, show t * (x - y) + t * y = t * x by ring]
  rw [he, norm_mul, phase_norm, mul_one]
  exact hb (x - y)

section L1Laws
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem lp1_norm_integral (f : Lp ℝ 1 μ) : ‖f‖ = ∫ ω, ‖f ω‖ ∂μ := by
  have hm : Measurable (fun ω => ‖f ω‖) := (Lp.stronglyMeasurable f).measurable.norm
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun ω => norm_nonneg (f ω)))
      hm.aestronglyMeasurable]
  simp only [ofReal_norm_eq_enorm]
  exact (Lp.stronglyMeasurable f).aestronglyMeasurable

theorem lp1_map_integral {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (f : Lp ℝ 1 μ) (g : ℝ → G) (hg : StronglyMeasurable g) :
    (∫ r, g r ∂μ.map ⇑f) = ∫ ω, g (f ω) ∂μ := by
  rw [integral_map (Lp.stronglyMeasurable f).measurable.aemeasurable
    hg.aestronglyMeasurable] <;> rfl

theorem lp1_norm_of_law {f g : Lp ℝ 1 μ} (h : μ.map ⇑f = μ.map ⇑g) : ‖f‖ = ‖g‖ := by
  have he (w : Lp ℝ 1 μ) : (∫ r, ‖r‖ ∂μ.map ⇑w) = ‖w‖ := by
    rw [lp1_map_integral w (fun r => ‖r‖) continuous_norm.measurable.stronglyMeasurable,
      lp1_norm_integral]
  rw [← he f, ← he g, h]

def phaseMean (t : ℝ) (f : Lp ℝ 1 μ) : ℂ := ∫ ω, phase (t * f ω) ∂μ

theorem phaseMean_of_law {f g : Lp ℝ 1 μ} (t : ℝ) (h : μ.map ⇑f = μ.map ⇑g) :
    phaseMean t f = phaseMean t g := by
  have hm : Measurable (fun r : ℝ => phase (t * r)) :=
    phase_measurable.comp (measurable_const.mul measurable_id)
  have he (w : Lp ℝ 1 μ) : (∫ r, phase (t * r) ∂μ.map ⇑w) = phaseMean t w :=
    lp1_map_integral w (fun r => phase (t * r)) hm.stronglyMeasurable
  rw [← he f, ← he g, h]

variable [IsProbabilityMeasure μ]

theorem phaseMean_continuous (t : ℝ) : Continuous (phaseMean (μ := μ) t) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hC, hb⟩ := phase_modulus t (ε / 2) (half_pos hε)
  have hi (w : Lp ℝ 1 μ) : Integrable (fun ω => phase (t * w ω)) μ := by
    have hm : Measurable (fun ω => t * w ω) :=
      measurable_const.mul (Lp.stronglyMeasurable w).measurable
    exact (Limited.phase_of hm).integrable
  filter_upwards [Metric.ball_mem_nhds f (div_pos (half_pos hε) hC)] with g hg
  rw [Metric.mem_ball, dist_eq_norm] at hg
  have hd := (lt_div_iff₀ hC).mp hg
  have hj : Integrable (fun ω => ‖(g - f) ω‖) μ :=
    ((Lp.memLp (g - f)).integrable (by norm_num)).norm
  have hk : (∫ ω, ε / 2 + C * ‖(g - f) ω‖ ∂μ) < ε := by
    rw [integral_add (integrable_const _) (hj.const_mul C), integral_const_mul,
      ← lp1_norm_integral]
    have hc : (∫ _ω : Ω, ε / 2 ∂μ) = ε / 2 := by simp
    rw [hc]
    linarith only [hd]
  rw [dist_eq_norm, phaseMean, phaseMean, ← integral_sub (hi g) (hi f)]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  refine lt_of_le_of_lt (integral_mono_ae ((hi g).sub (hi f)).norm
    ((integrable_const (ε / 2)).add (hj.const_mul C)) ?_) hk
  filter_upwards [Lp.coeFn_sub g f] with ω hw
  change ‖phase (t * g ω) - phase (t * f ω)‖ ≤ ε / 2 + C * ‖(g - f) ω‖
  rw [hw]
  exact hb (g ω) (f ω)

/- Equality in law passes to limits in L¹. The two approximating
   families need only have matching distributions at each index. -/
theorem lp1_law_limit {α : Type} {l : Filter α} [l.NeBot]
    {f g : α → Lp ℝ 1 μ} {x y : Lp ℝ 1 μ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y))
    (he : ∀ i, μ.map ⇑(f i) = μ.map ⇑(g i)) : μ.map ⇑x = μ.map ⇑y := by
  apply scalar_fourier_unique (Lp.stronglyMeasurable x).measurable
    (Lp.stronglyMeasurable y).measurable
  intro t
  have hx := ((phaseMean_continuous (μ := μ) t).tendsto x).comp hf
  have hy := ((phaseMean_continuous (μ := μ) t).tendsto y).comp hg
  exact tendsto_nhds_unique hx
    (hy.congr' (Eventually.of_forall (fun i => (phaseMean_of_law t (he i)).symm)))

end L1Laws

/- Only finite linear combinations of primitive coordinates occur in
   this input condition. The infinite causal filters and their Gaussian
   laws will be obtained by completion. -/
structure FiniteGaussian {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ι : Type) where
  base : Lp ℝ 1 μ
  coord : ι → Lp ℝ 1 μ
  moment : ∀ t : ℝ, (∫ ω, Real.exp (t * base ω) ∂μ) = Real.exp (t ^ 2 / 2)
  finiteLaw : ∀ (s : Finset ι) (c : ι → ℝ),
    μ.map ⇑(∑ i ∈ s, c i • coord i) =
      μ.map ⇑(Real.sqrt (∑ i ∈ s, c i ^ 2) • base)

namespace FiniteGaussian
open Coeff
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : FiniteGaussian μ ι)

def block (x : space ι) (s : Finset ι) : Lp ℝ 1 μ := ∑ i ∈ s, x.val i • S.coord i

theorem block_norm (x : space ι) (s : Finset ι) :
    ‖S.block x s‖ = Real.sqrt (energy x s) * ‖S.base‖ := by
  unfold block energy
  rw [lp1_norm_of_law (S.finiteLaw s x.val), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem block_distance (x : space ι) (s t : Finset ι) (hst : s ⊆ t) :
    dist (S.block x s) (S.block x t) =
      Real.sqrt (energy x t - energy x s) * ‖S.base‖ := by
  classical
  have hd : S.block x (t \ s) + S.block x s = S.block x t :=
    Finset.sum_sdiff hst
  have he : energy x (t \ s) + energy x s = energy x t := Finset.sum_sdiff hst
  rw [dist_comm, dist_eq_norm, sub_eq_iff_eq_add.mpr hd.symm, S.block_norm,
    sub_eq_iff_eq_add.mpr he.symm]

/- The tail bound follows directly from the finite Gaussian law. It does
   not require a choice of ordering for the primitive coordinates. -/
theorem block_cauchy (x : space ι) : CauchySeq (S.block x) := by
  classical
  have he : CauchySeq (energy x) := (energy_limit x).cauchySeq
  have ht : Tendsto (fun z : ℝ => Real.sqrt z * ‖S.base‖) (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_mul] using
      (Real.continuous_sqrt.tendsto 0).mul_const ‖S.base‖
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp
    (ht.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨s₀, hs₀⟩ := Metric.cauchySeq_iff.mp he δ hδ
  have hb (s t : Finset ι) (hs : s₀ ≤ s) (hst : s ⊆ t) :
      dist (S.block x s) (S.block x t) < ε / 2 := by
    have hm : energy x t - energy x s ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, ← Real.dist_eq]
      exact hs₀ t (le_trans hs hst) s hs
    rw [S.block_distance x s t hst]
    exact hd hm
  refine ⟨s₀, fun s hs t ht' => ?_⟩
  have ha := hb s (s ∪ t) hs Finset.subset_union_left
  have hb' := hb t (s ∪ t) ht' Finset.subset_union_right
  rw [dist_comm] at hb'
  have hc := dist_triangle (S.block x s) (S.block x (s ∪ t)) (S.block x t)
  linarith only [ha, hb', hc]

theorem summable_coord (x : space ι) : Summable (fun i => x.val i • S.coord i) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (S.block_cauchy x)
  exact ⟨y, hy⟩

def transform : space ι →ₗ[ℝ] Lp ℝ 1 μ where
  toFun x := ∑' i, x.val i • S.coord i
  map_add' := by
    intro x y
    change (∑' i, (x.val i + y.val i) • S.coord i) =
      (∑' i, x.val i • S.coord i) + ∑' i, y.val i • S.coord i
    simp only [add_smul]
    exact (S.summable_coord x).tsum_add (S.summable_coord y)
  map_smul' := by
    intro c x
    change (∑' i, (c * x.val i) • S.coord i) = c • ∑' i, x.val i • S.coord i
    simp only [← smul_smul]
    exact ((S.summable_coord x).hasSum.const_smul c).tsum_eq

theorem block_limit (x : space ι) :
    Tendsto (S.block x) atTop (𝓝 (S.transform x)) :=
  (S.summable_coord x).hasSum

def law (v : ℝ) : Measure ℝ := μ.map ⇑(Real.sqrt v • S.base)

theorem law_exp (v : ℝ) (hv : 0 ≤ v) :
    (∫ r, Real.exp r ∂S.law v) = Real.exp (v / 2) := by
  have he := S.moment (Real.sqrt v)
  rw [Real.sq_sqrt hv] at he
  rw [law, lp1_map_integral _ Real.exp Real.continuous_exp.measurable.stronglyMeasurable]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul (Real.sqrt v) S.base] with ω hw
  rw [hw] <;> rfl

variable [IsProbabilityMeasure μ]

theorem transform_law (x : space ι) :
    μ.map ⇑(S.transform x) = S.law (inner ℝ x x) := by
  have ht : Tendsto (fun s => Real.sqrt (energy x s) • S.base) atTop
      (𝓝 (Real.sqrt (inner ℝ x x) • S.base)) :=
    ((Real.continuous_sqrt.tendsto _).comp (energy_limit x)).smul tendsto_const_nhds
  unfold law
  exact lp1_law_limit (S.block_limit x) ht (fun s => S.finiteLaw s x.val)

def field : RadialField μ (space ι) :=
  radialFromL2 (phaseCuts Ω) S.transform S.law S.transform_law

theorem field_standard : S.field.Standard :=
  standard_radialFromL2 (phaseCuts Ω) S.transform S.law S.transform_law S.law_exp

/- In particular, finite-dimensional Gaussian input laws suffice for the
   entire two-sided stationary economic construction. -/
theorem three_from_finite (G : FiniteGaussian μ CalendarIndex) :
    ∃ (M : Economy Ω) (a b' d : Reports Ω), M.Admissible μ ∧
      M.Equilibrium μ a ∧ M.Equilibrium μ b' ∧ M.Equilibrium μ d ∧
      ∀ (t : Date) (j : Member),
        (¬ a t (.A, j) =ᵐ[μ] b' t (.A, j)) ∧
        (¬ b' t (.A, j) =ᵐ[μ] d t (.A, j)) ∧
        (¬ a t (.A, j) =ᵐ[μ] d t (.A, j)) := by
  exact three_on_calendar G.field G.field_standard

end FiniteGaussian
end
end FE189



namespace FE189
noncomputable section
open Filter Topology MeasureTheory

/- A sequence of bounded simple approximations to any measurable real
   function taking values in [-1,1]. The construction uses only Borel
   indicators and linear operations, which will allow a transfer of
   weighted event probabilities to oscillatory integrals. -/
def cutApprox (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => TrigTest.hit ∅
  | n + 1 => fun x => cutApprox f n x - (1 / 2 : ℝ) ^ (n + 1) *
      (TrigTest.hit {y | f y < cutApprox f n y} x -
        TrigTest.hit {y | f y < cutApprox f n y}ᶜ x)

theorem cutApprox_error {f : ℝ → ℝ} (hb : ∀ x, |f x| ≤ 1) (x : ℝ) (n : ℕ) :
    |cutApprox f n x - f x| ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    rw [cutApprox, TrigTest.hit_no (Set.notMem_empty x), zero_sub, abs_neg, pow_zero]
    exact hb x
  | succ n ih =>
    let s := {y | f y < cutApprox f n y}
    change |cutApprox f n x - (1 / 2 : ℝ) ^ (n + 1) *
      (TrigTest.hit s x - TrigTest.hit sᶜ x) - f x| ≤ (1 / 2 : ℝ) ^ (n + 1)
    have hu := abs_le.mp ih
    rw [pow_succ]
    by_cases hx : f x < cutApprox f n x
    · have ha : x ∈ s := hx
      have hc : x ∉ sᶜ := fun h => h ha
      rw [TrigTest.hit_yes ha, TrigTest.hit_no hc, abs_le]
      constructor <;> linarith only [hu.1, hu.2, hx]
    · have ha : x ∉ s := hx
      have hc : x ∈ sᶜ := ha
      rw [TrigTest.hit_no ha, TrigTest.hit_yes hc, abs_le]
      constructor <;> linarith only [hu.1, hu.2, le_of_not_gt hx]

theorem cutApprox_bound {f : ℝ → ℝ} (hb : ∀ x, |f x| ≤ 1) (n : ℕ) (x : ℝ) :
    |cutApprox f n x| ≤ 2 := by
  have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hh := abs_add_le (cutApprox f n x - f x) (f x)
  rw [sub_add_cancel] at hh
  linarith only [hh, cutApprox_error hb x n, hb x, hp]

theorem cutApprox_limit {f : ℝ → ℝ} (hb : ∀ x, |f x| ≤ 1) (x : ℝ) :
    Tendsto (fun n => cutApprox f n x) atTop (𝓝 (f x)) := by
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (cutApprox_error hb x n) hn

section CutTransfer
variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
  {μ : Measure Ω} {ν : Measure Ψ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {X : Ω → ℝ} {Y : Ψ → ℝ} {W : Ω → ℂ} {Z : Ψ → ℂ}

def PairTest (μ : Measure Ω) (ν : Measure Ψ) (X : Ω → ℝ) (Y : Ψ → ℝ)
    (W : Ω → ℂ) (Z : Ψ → ℂ) (f : ℝ → ℝ) : Prop :=
  TrigTest f ∧ (∫ ω, twist f X W ω ∂μ) = ∫ ω, twist f Y Z ω ∂ν

theorem twist_sub_integral (hX : Measurable X) (hw : Limited W)
    {f g : ℝ → ℝ} (hf : TrigTest f) (hg : TrigTest g) :
    (∫ ω, twist (fun x => f x - g x) X W ω ∂μ) =
      (∫ ω, twist f X W ω ∂μ) - ∫ ω, twist g X W ω ∂μ := by
  have he : twist (fun x => f x - g x) X W =
      fun ω => twist f X W ω - twist g X W ω := by
    funext ω
    simp only [twist, Complex.ofReal_sub, sub_mul]
  rw [he]
  exact integral_sub (hw.twisted hX hf).integrable (hw.twisted hX hg).integrable

theorem PairTest.sub (hX : Measurable X) (hY : Measurable Y)
    (hw : Limited W) (hz : Limited Z) {f g : ℝ → ℝ}
    (hf : PairTest μ ν X Y W Z f) (hg : PairTest μ ν X Y W Z g) :
    PairTest μ ν X Y W Z (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [twist_sub_integral hX hw hf.1 hg.1, twist_sub_integral hY hz hf.1 hg.1,
    hf.2, hg.2]

theorem PairTest.scale {f : ℝ → ℝ} (hf : PairTest μ ν X Y W Z f) (a : ℝ) :
    PairTest μ ν X Y W Z (fun x => a * f x) := by
  refine ⟨(TrigTest.const a).mul hf.1, ?_⟩
  have he := hf.2
  simp only [twist] at he
  simp only [twist, Complex.ofReal_mul, mul_assoc, integral_const_mul, he]

/- Matching weighted masses for all Borel cuts determines the integral
   against every bounded real test of absolute value at most one. -/
theorem pairTest_of_events (hX : Measurable X) (hY : Measurable Y)
    (hw : Limited W) (hz : Limited Z)
    (he : ∀ s : Set ℝ, MeasurableSet s →
      (∫ ω in X ⁻¹' s, W ω ∂μ) = ∫ ω in Y ⁻¹' s, Z ω ∂ν)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    PairTest μ ν X Y W Z f := by
  have hh (s : Set ℝ) (hs : MeasurableSet s) :
      PairTest μ ν X Y W Z (TrigTest.hit s) := by
    refine ⟨TrigTest.hit_borel s hs, ?_⟩
    rw [integral_twist_hit hX hw s hs, integral_twist_hit hY hz s hs, he s hs]
  have ha (n : ℕ) : PairTest μ ν X Y W Z (cutApprox f n) := by
    induction n with
    | zero => exact hh ∅ MeasurableSet.empty
    | succ n ih =>
      let s := {y | f y < cutApprox f n y}
      have hs : MeasurableSet s := measurableSet_lt hf ih.1.measurable
      have hd := PairTest.sub hX hY hw hz (hh s hs) (hh sᶜ hs.compl)
      exact PairTest.sub hX hY hw hz ih (hd.scale ((1 / 2 : ℝ) ^ (n + 1)))
  have ht (n : ℕ) := (ha n).1
  have hl := twist_limit (μ := μ) hX hw 2 ht (cutApprox_bound hb) (cutApprox_limit hb) 0
  have hr := twist_limit (μ := ν) hY hz 2 ht (cutApprox_bound hb) (cutApprox_limit hb) 0
  simp only [zero_mul, phase_zero, one_mul] at hl hr
  refine ⟨TrigTest.limit 2 ht (cutApprox_bound hb) (cutApprox_limit hb), ?_⟩
  exact tendsto_nhds_unique hl
    (hr.congr' (Eventually.of_forall (fun n => (ha n).2.symm)))

theorem split_phase_integral (hX : Measurable X) (hw : Limited W) (a : ℝ)
    (hc : TrigTest (fun x => Real.cos (a * x)))
    (hs : TrigTest (fun x => Real.sin (a * x))) :
    (∫ ω, phase (a * X ω) * W ω ∂μ) =
      (∫ ω, twist (fun x => Real.cos (a * x)) X W ω ∂μ) +
      Complex.I * (∫ ω, twist (fun x => Real.sin (a * x)) X W ω ∂μ) := by
  have he : (fun ω => phase (a * X ω) * W ω) =
      fun ω => twist (fun x => Real.cos (a * x)) X W ω +
        Complex.I * twist (fun x => Real.sin (a * x)) X W ω := by
    funext ω
    simp only [twist, phase, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [he, integral_add (hw.twisted hX hc).integrable
    ((hw.twisted hX hs).integrable.const_mul _), integral_const_mul]

theorem phase_transfer_of_events (hX : Measurable X) (hY : Measurable Y)
    (hw : Limited W) (hz : Limited Z)
    (he : ∀ s : Set ℝ, MeasurableSet s →
      (∫ ω in X ⁻¹' s, W ω ∂μ) = ∫ ω in Y ⁻¹' s, Z ω ∂ν) (a : ℝ) :
    (∫ ω, phase (a * X ω) * W ω ∂μ) = ∫ ω, phase (a * Y ω) * Z ω ∂ν := by
  have hc := pairTest_of_events hX hY hw hz he (f := fun x => Real.cos (a * x))
    (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id))
    (fun x => Real.abs_cos_le_one _)
  have hs := pairTest_of_events hX hY hw hz he (f := fun x => Real.sin (a * x))
    (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id))
    (fun x => Real.abs_sin_le_one _)
  rw [split_phase_integral hX hw a hc.1 hs.1, split_phase_integral hY hz a hc.1 hs.1]
  exact congrArg₂ (fun u v : ℂ => u + Complex.I * v) hc.2 hs.2

theorem phase_factor_of_events {ξ : Measure ℝ} [IsFiniteMeasure ξ]
    (hX : Measurable X) (hw : Limited W) (z : ℂ)
    (he : ∀ s : Set ℝ, MeasurableSet s →
      (∫ ω in X ⁻¹' s, W ω ∂μ) = (ξ s).toReal • z) (a : ℝ) :
    (∫ ω, phase (a * X ω) * W ω ∂μ) = (∫ r, phase (a * r) ∂ξ) * z := by
  have hz : Limited (fun _ : ℝ => z) := ⟨measurable_const, ‖z‖, fun _ => le_rfl⟩
  have hh (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ ω in X ⁻¹' s, W ω ∂μ) = ∫ _r in id ⁻¹' s, z ∂ξ := by
    rw [he s hs]
    simp [integral_const, Measure.real]
  calc
    _ = ∫ r, phase (a * r) * z ∂ξ :=
      phase_transfer_of_events hX measurable_id hw hz hh a
    _ = ∫ r, z * phase (a * r) ∂ξ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun _ => mul_comm _ _)
    _ = _ := by rw [integral_const_mul, mul_comm]

end CutTransfer

/- Finite-dimensional independence is specified directly by probabilities
   of cylinder events. This allows restriction to an event involving one
   coordinate without needing a conditional distribution construction. -/
section Cylinders
variable {Ω ι : Type} [MeasurableSpace Ω]

def cylinderEvent (X : ι → Ω → ℝ) (s : Finset ι) (d : ι → Set ℝ) : Set Ω :=
  {ω | ∀ i ∈ s, X i ω ∈ d i}

def ProductAt (μ : Measure Ω) (ν : Measure ℝ) (X : ι → Ω → ℝ) (s : Finset ι) : Prop :=
  ∀ d : ι → Set ℝ, (∀ i, MeasurableSet (d i)) →
    μ (cylinderEvent X s d) = μ Set.univ * ∏ i ∈ s, ν (d i)

theorem cylinder_measurable {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (s : Finset ι) (d : ι → Set ℝ) (hd : ∀ i, MeasurableSet (d i)) :
    MeasurableSet (cylinderEvent X s d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : cylinderEvent X ∅ d = Set.univ := by ext; simp [cylinderEvent]
    rw [he]
    exact MeasurableSet.univ
  | @insert i s hi ih =>
    have he : cylinderEvent X (insert i s) d = X i ⁻¹' d i ∩ cylinderEvent X s d := by
      ext ω
      simp [cylinderEvent]
    rw [he]
    exact (hX i (hd i)).inter ih

theorem sum_coordinate_measurable {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (s : Finset ι) (c : ι → ℝ) : Measurable (fun ω => ∑ i ∈ s, c i * X i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (measurable_const.mul (hX i)).add ih

variable {μ : Measure Ω} {ν : Measure ℝ} {X : ι → Ω → ℝ}

theorem cylinder_restrict [DecidableEq ι] [IsProbabilityMeasure ν]
    (hX : ∀ i, Measurable (X i)) {s : Finset ι} {i : ι} (hi : i ∉ s)
    (hp : ProductAt μ ν X (insert i s)) (B : Set ℝ) (hB : MeasurableSet B) :
    (μ.restrict (X i ⁻¹' B)) Set.univ = μ Set.univ * ν B ∧
      ProductAt (μ.restrict (X i ⁻¹' B)) ν X s := by
  have aux (d : ι → Set ℝ) (hd : ∀ j, MeasurableSet (d j)) :
      (μ.restrict (X i ⁻¹' B)) (cylinderEvent X s d) =
        μ Set.univ * (ν B * ∏ j ∈ s, ν (d j)) := by
    let e : ι → Set ℝ := fun j => if j = i then B else d j
    have hei : e i = B := by simp [e]
    have hem (j : ι) : MeasurableSet (e j) := by
      by_cases hji : j = i
      · simpa only [e, hji, ↓reduceIte] using hB
      · simpa only [e, hji, ↓reduceIte] using hd j
    have hed (j : ι) (hj : j ∈ s) : e j = d j := by
      have hn : j ≠ i := by
        intro hji
        subst j
        exact hi hj
      simp only [e, hn, ↓reduceIte]
    have hc : cylinderEvent X (insert i s) e = cylinderEvent X s d ∩ (X i ⁻¹' B) := by
      ext ω
      change (∀ j ∈ insert i s, X j ω ∈ e j) ↔
        (∀ j ∈ s, X j ω ∈ d j) ∧ X i ω ∈ B
      constructor
      · intro h
        constructor
        · intro j hj
          rw [← hed j hj]
          exact h j (Finset.mem_insert_of_mem hj)
        · rw [← hei]
          exact h i (Finset.mem_insert_self _ _)
      · rintro ⟨h, h'⟩ j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hei]
          exact h'
        · rw [hed j hj]
          exact h j hj
    have heprod : (∏ j ∈ s, ν (e j)) = ∏ j ∈ s, ν (d j) :=
      Finset.prod_congr rfl (fun j hj => congrArg ν (hed j hj))
    have hr := hp e hem
    rw [hc, Finset.prod_insert hi, hei, heprod] at hr
    rw [Measure.restrict_apply (cylinder_measurable hX s d hd)]
    exact hr
  have htotal : (μ.restrict (X i ⁻¹' B)) Set.univ = μ Set.univ * ν B := by
    have h := aux (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    have hu : cylinderEvent X s (fun _ => Set.univ) = Set.univ := by
      ext ω
      simp [cylinderEvent]
    rw [hu] at h
    simpa only [measure_univ, Finset.prod_const_one, mul_one] using h
  refine ⟨htotal, fun d hd => ?_⟩
  rw [aux d hd, htotal, mul_assoc]

/- The finite product characteristic function follows from the cylinder
   identity by successively conditioning on each coordinate's Borel cuts. -/
theorem cylinder_phase [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hX : ∀ i, Measurable (X i)) (s : Finset ι) (c : ι → ℝ)
    (hp : ProductAt μ ν X s) :
    (∫ ω, phase (∑ i ∈ s, c i * X i ω) ∂μ) =
      (μ Set.univ).toReal • (∏ i ∈ s, ∫ r, phase (c i * r) ∂ν) := by
  classical
  induction s using Finset.induction_on generalizing μ with
  | empty => simp [phase_zero, integral_const, Measure.real]
  | @insert i s hi ih =>
    let z : ℂ := ∏ j ∈ s, ∫ r, phase (c j * r) ∂ν
    have hm := sum_coordinate_measurable hX s c
    have hcut (B : Set ℝ) (hB : MeasurableSet B) :
        (∫ ω in X i ⁻¹' B, phase (∑ j ∈ s, c j * X j ω) ∂μ) =
          (ν B).toReal • ((μ Set.univ).toReal • z) := by
      obtain ⟨ht, hp'⟩ := cylinder_restrict hX hi hp B hB
      rw [ih (μ := μ.restrict (X i ⁻¹' B)) hp', ht, ENNReal.toReal_mul,
        mul_comm (μ Set.univ).toReal, mul_smul]
      <;> rfl
    simp only [Finset.sum_insert hi, Finset.prod_insert hi, phase_add]
    rw [phase_factor_of_events (hX i) (Limited.phase_of hm)
      ((μ Set.univ).toReal • z) hcut (c i)]
    simp only [z, Complex.real_smul]
    ring

variable [IsProbabilityMeasure μ]

theorem cylinder_coordinate_law (hX : ∀ i, Measurable (X i))
    (hp : ∀ s, ProductAt μ ν X s) (i : ι) : μ.map (X i) = ν := by
  classical
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply (hX i) hB]
  have hh := hp {i} (fun _ => B) (fun _ => hB)
  have he : cylinderEvent X {i} (fun _ => B) = X i ⁻¹' B := by
    ext ω
    simp [cylinderEvent]
  rw [he, measure_univ, one_mul, Finset.prod_singleton] at hh
  exact hh

theorem cylinder_coordinate_integral {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (hX : ∀ i, Measurable (X i))
    (hp : ∀ s, ProductAt μ ν X s) (i : ι) (g : ℝ → G) (hg : StronglyMeasurable g) :
    (∫ ω, g (X i ω) ∂μ) = ∫ r, g r ∂ν := by
  rw [← cylinder_coordinate_law hX hp i,
    integral_map (hX i).aemeasurable hg.aestronglyMeasurable]

end Cylinders

/- The scalar analytic input is now separated from the independent
   sampling construction. Both equations concern just one real law. -/
structure StandardScalar (ν : Measure ℝ) : Prop where
  moment : ∀ t : ℝ, (∫ x, Real.exp (t * x) ∂ν) = Real.exp (t ^ 2 / 2)
  fourier : ∀ t : ℝ, (∫ x, phase (t * x) ∂ν) = (Real.exp (-(t ^ 2) / 2) : ℂ)

theorem normal_phase_product {ι : Type} (s : Finset ι) (c : ι → ℝ) (t : ℝ) :
    (∏ i ∈ s, (Real.exp (-((t * c i) ^ 2) / 2) : ℂ)) =
      (Real.exp (-(t ^ 2 * (∑ i ∈ s, c i ^ 2)) / 2) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← Complex.ofReal_mul,
      ← Real.exp_add]
    exact congrArg (fun r : ℝ => (Real.exp r : ℂ)) (by ring)

section IndependentNormals
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ι → Ω → ℝ}

theorem normal_coordinate_moment (hn : StandardScalar ν)
    (hX : ∀ i, Measurable (X i)) (hp : ∀ s, ProductAt μ ν X s) (i : ι) (t : ℝ) :
    (∫ ω, Real.exp (t * X i ω) ∂μ) = Real.exp (t ^ 2 / 2) := by
  have hm : Measurable (fun x : ℝ => Real.exp (t * x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  exact (cylinder_coordinate_integral hX hp i (fun x => Real.exp (t * x))
    hm.stronglyMeasurable).trans (hn.moment t)

theorem normal_coordinate_integrable (hn : StandardScalar ν)
    (hX : ∀ i, Measurable (X i)) (hp : ∀ s, ProductAt μ ν X s) (i : ι) :
    Integrable (X i) μ := by
  have hi (t : ℝ) : Integrable (fun ω => Real.exp (t * X i ω)) μ := by
    by_contra h
    have hh := Real.exp_pos (t ^ 2 / 2)
    rw [← normal_coordinate_moment hn hX hp i t, integral_undef h] at hh
    exact lt_irrefl _ hh
  refine ((hi 1).add (hi (-1))).mono' (hX i).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun ω => ?_)
  change ‖X i ω‖ ≤ Real.exp (1 * X i ω) + Real.exp ((-1) * X i ω)
  rw [Real.norm_eq_abs, one_mul, neg_one_mul, abs_le]
  constructor <;> linarith only [Real.add_one_le_exp (X i ω), Real.add_one_le_exp (-X i ω),
    Real.exp_pos (X i ω), Real.exp_pos (-X i ω)]

/- No joint normality assumption is needed here. Independence of the
   coordinates and their scalar Fourier integrals determine every finite
   linear combination, with zero coefficients and empty sums allowed. -/
theorem normal_projection_law (hn : StandardScalar ν)
    (hX : ∀ i, Measurable (X i)) (hp : ∀ s, ProductAt μ ν X s)
    (i₀ : ι) (s : Finset ι) (c : ι → ℝ) :
    μ.map (fun ω => ∑ i ∈ s, c i * X i ω) =
      μ.map (fun ω => Real.sqrt (∑ i ∈ s, c i ^ 2) * X i₀ ω) := by
  apply scalar_fourier_unique (sum_coordinate_measurable hX s c)
    (measurable_const.mul (hX i₀))
  intro t
  have he := cylinder_phase hX s (fun i => t * c i) (hp s)
  rw [measure_univ, ENNReal.toReal_one, one_smul] at he
  simp only [hn.fourier] at he
  rw [normal_phase_product s c t] at he
  have hv : 0 ≤ ∑ i ∈ s, c i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hr (u : ℝ) : (∫ ω, phase (u * X i₀ ω) ∂μ) =
      (Real.exp (-(u ^ 2) / 2) : ℂ) := by
    have hm : Measurable (fun r : ℝ => phase (u * r)) :=
      phase_measurable.comp (measurable_const.mul measurable_id)
    exact (cylinder_coordinate_integral hX hp i₀ (fun r => phase (u * r))
      hm.stronglyMeasurable).trans (hn.fourier u)
  have hh := hr (t * Real.sqrt (∑ i ∈ s, c i ^ 2))
  rw [mul_pow, Real.sq_sqrt hv] at hh
  simpa only [Pi.mul_apply, Finset.mul_sum, ← mul_assoc] using he.trans hh.symm

/- Pass from measurable representatives to L¹ classes while retaining the
   finite projection laws used in the Hilbert-space construction. -/
theorem finiteGaussian_of_cylinders (hn : StandardScalar ν)
    (hX : ∀ i, Measurable (X i)) (hp : ∀ s, ProductAt μ ν X s) (i₀ : ι) :
    Nonempty (FiniteGaussian μ ι) := by
  classical
  have hi (i : ι) := normal_coordinate_integrable hn hX hp i
  have hmem (i : ι) : MemLp (X i) 1 μ := memLp_one_iff_integrable.mpr (hi i)
  let Z : ι → Lp ℝ 1 μ := fun i => (hmem i).toLp (X i)
  have hZ (i : ι) : ⇑(Z i) =ᵐ[μ] X i := (hmem i).coeFn_toLp
  have hscale (i : ι) (r : ℝ) : ⇑(r • Z i) =ᵐ[μ] fun ω => r * X i ω := by
    filter_upwards [Lp.coeFn_smul r (Z i), hZ i] with ω hw he
    exact hw.trans (congrArg (fun v : ℝ => r * v) he)
  have hsum (s : Finset ι) (c : ι → ℝ) :
      ⇑(∑ i ∈ s, c i • Z i) =ᵐ[μ] fun ω => ∑ i ∈ s, c i * X i ω := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 1 μ
    | @insert i s hi' ih =>
      simp only [Finset.sum_insert hi']
      filter_upwards [Lp.coeFn_add (c i • Z i) (∑ j ∈ s, c j • Z j),
        hscale i (c i), ih] with ω ha hb hc
      exact ha.trans (congrArg₂ (fun a b : ℝ => a + b) hb hc)
  refine ⟨⟨Z i₀, Z, ?_, ?_⟩⟩
  · intro t
    refine Eq.trans ?_ (normal_coordinate_moment hn hX hp i₀ t)
    apply integral_congr_ae
    filter_upwards [hZ i₀] with ω hw
    rw [hw]
  · intro s c
    exact (Measure.map_congr (hsum s c)).trans
      ((normal_projection_law hn hX hp i₀ s c).trans
        (Measure.map_congr (hscale i₀ (Real.sqrt (∑ i ∈ s, c i ^ 2))).symm))

/- A reduction of the economic counterexample to scalar normal integration
   and a countable independent sampling space. -/
theorem three_from_cylinders (hn : StandardScalar ν)
    (Y : Coeff.CalendarIndex → Ω → ℝ) (hY : ∀ i, Measurable (Y i))
    (hp : ∀ s, ProductAt μ ν Y s) :
    ∃ (M : Economy Ω) (a b' d : Reports Ω), M.Admissible μ ∧
      M.Equilibrium μ a ∧ M.Equilibrium μ b' ∧ M.Equilibrium μ d ∧
      ∀ (t : Date) (j : Member),
        (¬ a t (.A, j) =ᵐ[μ] b' t (.A, j)) ∧
        (¬ b' t (.A, j) =ᵐ[μ] d t (.A, j)) ∧
        (¬ a t (.A, j) =ᵐ[μ] d t (.A, j)) := by
  obtain ⟨G⟩ := finiteGaussian_of_cylinders hn hY hp (0, none)
  exact FiniteGaussian.three_from_finite G

end IndependentNormals
end
end FE189



namespace FE189
noncomputable section
open Filter Topology MeasureTheory

/- Construct a scalar Gaussian law by normalizing its density. The
   normalizing constant itself need not be evaluated. -/
namespace Bell

def kernel (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

theorem kernel_pos (x : ℝ) : 0 < kernel x := Real.exp_pos _

theorem kernel_continuous : Continuous kernel :=
  Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)

def density (x : ℝ) : ENNReal := ENNReal.ofReal (kernel x)

theorem density_measurable : Measurable density :=
  ENNReal.continuous_ofReal.measurable.comp kernel_continuous.measurable

theorem density_finite (x : ℝ) : density x < ⊤ := ENNReal.ofReal_lt_top

theorem density_real (x : ℝ) : (density x).toReal = kernel x :=
  ENNReal.toReal_ofReal (kernel_pos x).le

/- Completing the square is the translation identity underlying the
   normal moment generating function. -/
theorem kernel_tilt (t x : ℝ) :
    kernel (t + x) * Real.exp (t * (t + x)) = Real.exp (t ^ 2 / 2) * kernel x := by
  unfold kernel
  rw [← Real.exp_add, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

theorem density_tilt (t x : ℝ) :
    density (t + x) * ENNReal.ofReal (Real.exp (t * (t + x))) =
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) * density x := by
  unfold density
  rw [← ENNReal.ofReal_mul (kernel_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, kernel_tilt]

/- Unit-width shells give a summable majorant without a Gaussian
   integral formula or any asymptotic approximation. -/
def shell (n : ℕ) : Set ℝ :=
  Set.Icc (n : ℝ) ((n : ℝ) + 1) ∪ Set.Icc (-((n : ℝ) + 1)) (-(n : ℝ))

theorem shell_measurable (n : ℕ) : MeasurableSet (shell n) :=
  measurableSet_Icc.union measurableSet_Icc

theorem shell_cover : (⋃ n : ℕ, shell n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let n := ⌊|x|⌋₊
  have hl : (n : ℝ) ≤ |x| := Nat.floor_le (abs_nonneg x)
  have hu : |x| < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  apply Set.mem_iUnion.mpr
  refine ⟨n, ?_⟩
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hl hu
    exact Or.inl ⟨hl, hu.le⟩
  · rw [abs_of_nonpos hx] at hl hu
    exact Or.inr ⟨by linarith only [hu], by linarith only [hl]⟩

theorem shell_volume (n : ℕ) : volume (shell n) ≤ ENNReal.ofReal 2 := by
  unfold shell
  refine le_trans (measure_union_le _ _) ?_
  rw [Real.volume_Icc, Real.volume_Icc,
    show (n : ℝ) + 1 - n = 1 by ring,
    show -(n : ℝ) - -((n : ℝ) + 1) = 1 by ring,
    ← ENNReal.ofReal_add zero_le_one zero_le_one]
  norm_num

theorem shell_bound (n : ℕ) (x : ℝ) (hx : x ∈ shell n) :
    kernel x ≤ Real.exp 1 * Real.exp (-1) ^ n := by
  rw [kernel, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  rcases hx with ⟨hl, _⟩ | ⟨_, hu⟩
  · nlinarith only [hl, sq_nonneg (x - 1)]
  · nlinarith only [hu, sq_nonneg (x + 1)]

theorem shell_integral (n : ℕ) :
    (∫⁻ x in shell n, density x) ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-1) ^ n * 2) := by
  have hp : 0 ≤ Real.exp 1 * Real.exp (-1) ^ n := by positivity
  calc
    _ ≤ ∫⁻ _x in shell n, ENNReal.ofReal (Real.exp 1 * Real.exp (-1) ^ n) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (shell_measurable n)] with x hx
      exact ENNReal.ofReal_le_ofReal (shell_bound n x hx)
    _ = ENNReal.ofReal (Real.exp 1 * Real.exp (-1) ^ n) * volume (shell n) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hp]
      exact mul_le_mul_right (shell_volume n) _

theorem shell_majorant_summable :
    Summable (fun n : ℕ => Real.exp 1 * Real.exp (-1) ^ n * 2) := by
  have hlt : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  exact ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
    (Real.exp 1)).mul_right 2

theorem mass_finite : (∫⁻ x : ℝ, density x) ≠ ⊤ := by
  have hh : (∫⁻ x : ℝ, density x) ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp 1 * Real.exp (-1) ^ n * 2) := by
    calc
      _ = ∫⁻ x in ⋃ n : ℕ, shell n, density x := by
        rw [shell_cover, Measure.restrict_univ]
      _ ≤ ∑' n : ℕ, ∫⁻ x in shell n, density x := by
        apply lintegral_iUnion_le
      _ ≤ _ := ENNReal.tsum_le_tsum shell_integral
  have hp (n : ℕ) : 0 ≤ Real.exp 1 * Real.exp (-1) ^ n * 2 := by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hp shell_majorant_summable] at hh
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh

theorem mass_pos : 0 < ∫⁻ x : ℝ, density x := by
  have hl : ENNReal.ofReal (Real.exp (-1)) ≤ ∫⁻ x : ℝ, density x := by
    calc
      _ = ∫⁻ _x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-1)) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
        simp
      _ ≤ ∫⁻ x in Set.Icc (0 : ℝ) 1, density x := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        apply ENNReal.ofReal_le_ofReal
        rw [kernel, Real.exp_le_exp]
        have hsq := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
        nlinarith only [hsq, hx.2]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hl

def raw : Measure ℝ := volume.withDensity density

theorem raw_mass : raw Set.univ = ∫⁻ x : ℝ, density x := by
  rw [raw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem raw_nonzero : raw Set.univ ≠ 0 := by
  rw [raw_mass]
  exact mass_pos.ne'

theorem raw_finite : raw Set.univ ≠ ⊤ := by
  rw [raw_mass]
  exact mass_finite

def normal : Measure ℝ := (raw Set.univ)⁻¹ • raw

instance normal_probability : IsProbabilityMeasure normal where
  measure_univ := by
    rw [normal, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel raw_nonzero raw_finite]

/- The real exponential moment follows directly from translation
   invariance of Lebesgue measure and the completed square. -/
theorem tilted_mass (t : ℝ) :
    (∫⁻ x : ℝ, density x * ENNReal.ofReal (Real.exp (t * x))) =
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) * raw Set.univ := by
  let f : ℝ → ENNReal := fun x => density x * ENNReal.ofReal (Real.exp (t * x))
  have hm : Measurable f := density_measurable.mul
    (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
  have hp : MeasurePreserving (fun x : ℝ => t + x) volume volume :=
    measurePreserving_add_left volume t
  have he : (∫⁻ x : ℝ, f x) = ∫⁻ x : ℝ, f (t + x) := by
    have h := lintegral_map hm hp.measurable (μ := (volume : Measure ℝ))
    rw [hp.map_eq] at h
    exact h
  change (∫⁻ x : ℝ, f x) = _
  rw [he]
  simp only [f, density_tilt]
  rw [lintegral_const_mul _ density_measurable, raw_mass]

theorem normal_moment (t : ℝ) :
    (∫ x, Real.exp (t * x) ∂normal) = Real.exp (t ^ 2 / 2) := by
  have hm : Measurable (fun x : ℝ => Real.exp (t * x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have he : (∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂raw) =
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) * raw Set.univ := by
    exact (lintegral_withDensity_eq_lintegral_mul volume density_measurable
      (ENNReal.continuous_ofReal.measurable.comp hm)).trans (tilted_mass t)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun x => (Real.exp_pos (t * x)).le)) hm.aestronglyMeasurable,
    normal, lintegral_smul_measure, he, smul_eq_mul, mul_left_comm,
    ENNReal.inv_mul_cancel raw_nonzero raw_finite, mul_one,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

end Bell
end
end FE189



namespace FE189
noncomputable section
open Filter Topology MeasureTheory
namespace Bell

/- Extend the real exponential moment identity to complex arguments.
   We compare finite Taylor polynomials with explicit integrated remainder
   bounds. This method only integrates finite sums of monomials. -/
def expPoly (z : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, z ^ k / (k.factorial : ℂ)

theorem expPoly_limit (z : ℂ) : Tendsto (expPoly z) atTop (𝓝 (Complex.exp z)) := by
  have hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ‖expPoly z n - Complex.exp z‖ < ε :=
    CauSeq.equiv_lim (Complex.exp' z)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hc ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [dist_eq_norm]
  exact hN n hn

theorem nat_complex_norm (n : ℕ) : ‖(n : ℂ)‖ = (n : ℝ) := by
  rw [← Complex.ofReal_natCast, norm_real_cast, abs_of_nonneg (Nat.cast_nonneg _)]

theorem real_poly_bound (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)) ≤ Real.exp x := by
  have he (m : ℕ) : ‖expPoly (x : ℂ) m‖ =
      ∑ k ∈ Finset.range m, x ^ k / (k.factorial : ℝ) := by
    have hc : expPoly (x : ℂ) m =
        ((∑ k ∈ Finset.range m, x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
      simp only [expPoly, Complex.ofReal_sum, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [hc, norm_real_cast, abs_of_nonneg]
    exact Finset.sum_nonneg (fun k _ => div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _))
  have ht := (expPoly_limit (x : ℂ)).norm
  rw [← Complex.ofReal_exp, norm_real_cast, abs_of_pos (Real.exp_pos x)] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
    (fun k _ _ => div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _))

theorem term_bound (z : ℂ) (k : ℕ) :
    ‖z ^ k / (k.factorial : ℂ)‖ ≤ Real.exp ‖z‖ := by
  rw [norm_div, norm_pow, nat_complex_norm]
  apply le_trans _ (real_poly_bound ‖z‖ (norm_nonneg _) (k + 1))
  exact Finset.single_le_sum (f := fun j => ‖z‖ ^ j / (j.factorial : ℝ))
    (fun j _ => div_nonneg (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_self k))

/- Scaling by r bounds every omitted term by r^n times the corresponding
   absolute term at the unscaled argument. -/
theorem expPoly_tail (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (n : ℕ) :
    ‖Complex.exp ((r : ℂ) * z) - expPoly ((r : ℂ) * z) n‖ ≤
      r ^ n * Real.exp ‖z‖ := by
  have ht := ((expPoly_limit ((r : ℂ) * z)).sub_const (expPoly ((r : ℂ) * z) n)).norm
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm
  let s := Finset.range m \ Finset.range n
  have he : (∑ k ∈ s, ((r : ℂ) * z) ^ k / (k.factorial : ℂ)) +
      expPoly ((r : ℂ) * z) n = expPoly ((r : ℂ) * z) m :=
    Finset.sum_sdiff (Finset.range_mono hm)
  rw [sub_eq_iff_eq_add.mpr he.symm]
  calc
    _ ≤ ∑ k ∈ s, ‖((r : ℂ) * z) ^ k / (k.factorial : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, r ^ n * (‖z‖ ^ k / (k.factorial : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      have hnk : n ≤ k := Nat.le_of_not_gt (fun h =>
        (Finset.mem_sdiff.mp hk).2 (Finset.mem_range.mpr h))
      rw [norm_div, norm_pow, norm_mul, norm_real_cast, abs_of_nonneg hr,
        nat_complex_norm, mul_pow, mul_div_assoc]
      have hrk : r ^ k ≤ r ^ n := by
        calc
          _ = r ^ n * r ^ (k - n) := by rw [← pow_add, Nat.add_sub_of_le hnk]
          _ ≤ r ^ n * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hu)
            (pow_nonneg hr n)
          _ = _ := mul_one _
      exact mul_le_mul_of_nonneg_right hrk
        (div_nonneg (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
      refine le_trans ?_ (real_poly_bound ‖z‖ (norm_nonneg _) m)
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun k _ _ => div_nonneg (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _))

/- The two real exponential moments at opposite arguments dominate the
   absolute complex exponential and all its Taylor terms. -/
def envelope (a x : ℝ) : ℝ := Real.exp (a * x) + Real.exp ((-a) * x)

theorem tilted_integrable (a : ℝ) : Integrable (fun x => Real.exp (a * x)) normal := by
  by_contra h
  have hp := Real.exp_pos (a ^ 2 / 2)
  rw [← normal_moment a, integral_undef h] at hp
  exact lt_irrefl _ hp

theorem envelope_integrable (a : ℝ) : Integrable (envelope a) normal :=
  (tilted_integrable a).add (tilted_integrable (-a))

theorem envelope_bound (a x : ℝ) : Real.exp (a * |x|) ≤ envelope a x := by
  unfold envelope
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

def monoTerm (k : ℕ) (x : ℝ) : ℂ := (x : ℂ) ^ k / (k.factorial : ℂ)

theorem monoTerm_integrable (k : ℕ) : Integrable (monoTerm k) normal := by
  have hm : Continuous (monoTerm k) := (Complex.continuous_ofReal.pow k).div_const _
  refine (envelope_integrable 1).mono' hm.measurable.aestronglyMeasurable ?_
  refine Eventually.of_forall (fun x => ?_)
  apply le_trans (term_bound (x : ℂ) k)
  rw [norm_real_cast]
  simpa only [one_mul] using envelope_bound 1 x

theorem exp_integrable (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z * (x : ℂ))) normal := by
  have hm : Continuous (fun x : ℝ => Complex.exp (z * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine (envelope_integrable ‖z‖).mono' hm.measurable.aestronglyMeasurable ?_
  refine Eventually.of_forall (fun x => ?_)
  have hh := expPoly_tail (z * (x : ℂ)) (r := 1) zero_le_one le_rfl 0
  simp only [Complex.ofReal_one, one_mul, expPoly, Finset.range_zero,
    Finset.sum_empty, sub_zero, pow_zero, norm_mul, norm_real_cast] at hh
  exact hh.trans (envelope_bound ‖z‖ x)

def momentCoeff (k : ℕ) : ℂ := ∫ x, monoTerm k x ∂normal

def meanPoly (z : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, z ^ k * momentCoeff k

def transform (z : ℂ) : ℂ := ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂normal

theorem integral_poly (z : ℂ) (n : ℕ) :
    Integrable (fun x : ℝ => expPoly (z * (x : ℂ)) n) normal ∧
    (∫ x : ℝ, expPoly (z * (x : ℂ)) n ∂normal) = meanPoly z n := by
  induction n with
  | zero => simp [expPoly, meanPoly]
  | succ n ih =>
    have he : (fun x : ℝ => expPoly (z * (x : ℂ)) (n + 1)) =
        fun x : ℝ => expPoly (z * (x : ℂ)) n + z ^ n * monoTerm n x := by
      funext x
      simp only [expPoly, Finset.sum_range_succ, monoTerm, mul_pow, mul_div_assoc]
    have hj := (monoTerm_integrable n).const_mul (z ^ n)
    rw [he]
    refine ⟨ih.1.add hj, ?_⟩
    rw [integral_add ih.1 hj, integral_const_mul, ih.2]
    simp only [meanPoly, Finset.sum_range_succ, momentCoeff]

theorem transform_tail (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (n : ℕ) :
    ‖transform ((r : ℂ) * z) - meanPoly ((r : ℂ) * z) n‖ ≤
      r ^ n * (∫ x, envelope ‖z‖ x ∂normal) := by
  obtain ⟨hp, he⟩ := integral_poly ((r : ℂ) * z) n
  have hi := exp_integrable ((r : ℂ) * z)
  rw [transform, ← he, ← integral_sub hi hp, ← integral_const_mul]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  apply integral_mono_ae (hi.sub hp).norm ((envelope_integrable ‖z‖).const_mul (r ^ n))
  refine Eventually.of_forall (fun x => ?_)
  have hh := expPoly_tail (z * (x : ℂ)) hr hu n
  simp only [← mul_assoc, norm_mul, norm_real_cast] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (envelope_bound ‖z‖ x) (pow_nonneg hr _))

/- Recover the complex integral of a nonnegative real function using
   only the norm inequality for the Bochner integral. A finite second
   moment bounds the error when comparing with a large constant. -/
theorem integral_cast_nonneg (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hi : Integrable f normal) (h2 : Integrable (fun x => f x ^ 2) normal)
    (hcplx : Integrable (fun x => (f x : ℂ)) normal) :
    (∫ x, (f x : ℂ) ∂normal) = Complex.ofReal (∫ x, f x ∂normal) := by
  let z : ℂ := ∫ x, (f x : ℂ) ∂normal
  let b : ℝ := ∫ x, f x ∂normal
  let q : ℝ := ∫ x, f x ^ 2 ∂normal
  have hq : 0 ≤ q := integral_nonneg (fun x => sq_nonneg (f x))
  have hz : ‖z‖ ≤ b := by
    have he : (fun x => ‖(f x : ℂ)‖) = f := by
      funext x
      rw [norm_real_cast, abs_of_nonneg (hf x)]
    unfold z b
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [he]
  have hbound (c : ℝ) (hc : 0 < c) : c - z.re ≤ c - b + c⁻¹ * q := by
    calc
      _ = ((c : ℂ) - z).re := by rw [Complex.sub_re, Complex.ofReal_re]
      _ ≤ ‖(c : ℂ) - z‖ := Complex.re_le_norm _
      _ = ‖∫ x, (c : ℂ) - (f x : ℂ) ∂normal‖ := by
        rw [integral_sub (integrable_const _) hcplx]
        simp [z]
      _ ≤ ∫ x, ‖(c : ℂ) - (f x : ℂ)‖ ∂normal := norm_integral_le_integral_norm _
      _ ≤ ∫ x, c - f x + c⁻¹ * f x ^ 2 ∂normal := by
        apply integral_mono_ae ((integrable_const (c : ℂ)).sub hcplx).norm
          (((integrable_const c).sub hi).add (h2.const_mul c⁻¹))
        refine Eventually.of_forall (fun x => ?_)
        change ‖(c : ℂ) - (f x : ℂ)‖ ≤ c - f x + c⁻¹ * f x ^ 2
        rw [← Complex.ofReal_sub, norm_real_cast, abs_le]
        have he : c * (c⁻¹ * f x ^ 2) = f x ^ 2 := by
          rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
        constructor
        · apply le_of_mul_le_mul_left _ hc
          nlinarith only [he, sq_nonneg (c - f x), sq_nonneg c]
        · exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hc.le) (sq_nonneg _))
      _ = _ := by
        have hsub : Integrable (fun x => c - f x) normal := (integrable_const c).sub hi
        rw [integral_add hsub (h2.const_mul c⁻¹),
          integral_sub (integrable_const c) hi, integral_const_mul]
        simp [b, q]
  have hl : b ≤ z.re := by
    by_contra hn
    have hp := sub_pos.mpr (lt_of_not_ge hn)
    let c := (q + 1) / (b - z.re)
    have hc : 0 < c := div_pos (by linarith only [hq]) hp
    have he : b - z.re ≤ c⁻¹ * q := by linarith only [hbound c hc]
    rw [inv_mul_eq_div] at he
    have hx := (le_div_iff₀ hc).mp he
    have hcx : c * (b - z.re) = q + 1 := div_mul_cancel₀ _ hp.ne'
    rw [mul_comm, hcx] at hx
    linarith only [hx]
  have hre : z.re = b := le_antisymm ((Complex.re_le_norm z).trans hz) hl
  have him : z.im = 0 := by
    have hs := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [Complex.sq_norm, Complex.normSq_apply, hre] at hs
    apply sq_eq_zero_iff.mp
    nlinarith only [hs, sq_nonneg z.im]
  change z = (b : ℂ)
  apply Complex.ext
  · exact hre
  · exact him

theorem transform_real (r : ℝ) : transform (r : ℂ) = Complex.exp ((r : ℂ) ^ 2 / 2) := by
  have he : (fun x : ℝ => Complex.exp ((r : ℂ) * (x : ℂ))) =
      fun x : ℝ => (Real.exp (r * x) : ℂ) := by
    funext x
    rw [Complex.ofReal_exp, Complex.ofReal_mul]
  have h2 : Integrable (fun x => Real.exp (r * x) ^ 2) normal := by
    have hfun : (fun x => Real.exp (r * x) ^ 2) =
        fun x => Real.exp ((2 * r) * x) := by
      funext x
      rw [pow_two, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    rw [hfun]
    exact tilted_integrable _
  have hc : Integrable (fun x : ℝ => (Real.exp (r * x) : ℂ)) normal := by
    rw [← he]
    exact exp_integrable _
  have hcast := integral_cast_nonneg (fun x => Real.exp (r * x))
    (fun x => (Real.exp_pos _).le) (tilted_integrable r) h2 hc
  rw [transform, he, hcast, normal_moment, Complex.ofReal_exp,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]

/- Pair the consecutive even and odd terms of the transform with one
   term of exp(z²/2). The remainder has order 2n at the origin. -/
def discrepancy (z : ℂ) (n : ℕ) : ℂ :=
  meanPoly z (2 * n) - expPoly (z ^ 2 / 2) n

def errorCap (z : ℂ) : ℝ :=
  (∫ x, envelope ‖z‖ x ∂normal) + Real.exp ‖z ^ 2 / 2‖

theorem expansion_bound (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (n : ℕ) :
    ‖(transform ((r : ℂ) * z) - Complex.exp (((r : ℂ) * z) ^ 2 / 2)) -
      discrepancy ((r : ℂ) * z) n‖ ≤ r ^ (2 * n) * errorCap z := by
  have ht := transform_tail z hr hu (2 * n)
  have he := expPoly_tail (z ^ 2 / 2) (sq_nonneg r) (pow_le_one₀ hr hu) n
  rw [Complex.ofReal_pow, show (r : ℂ) ^ 2 * (z ^ 2 / 2) =
    ((r : ℂ) * z) ^ 2 / 2 by ring, ← pow_mul] at he
  rw [discrepancy, sub_sub_sub_comm, errorCap, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add ht he)

def evenError (n : ℕ) : ℂ :=
  momentCoeff (2 * n) - (1 / 2 : ℂ) ^ n / (n.factorial : ℂ)

theorem discrepancy_succ (z : ℂ) (n : ℕ) :
    discrepancy z (n + 1) = discrepancy z n +
      z ^ (2 * n) * (evenError n + z * momentCoeff (2 * n + 1)) := by
  have he : (z ^ 2 / 2) ^ n = z ^ (2 * n) * (1 / 2 : ℂ) ^ n := by
    rw [pow_mul, ← mul_pow]
    exact congrArg (fun a : ℂ => a ^ n) (by ring)
  unfold discrepancy meanPoly expPoly evenError
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, he, pow_succ z (2 * n)]
  ring

/- An affine polynomial that is O(r²) for positive r near zero vanishes
   identically. Both limits use the same positive sequence. -/
theorem affine_zero {a b : ℂ} {C : ℝ}
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → ‖a + (r : ℂ) * b‖ ≤ r ^ 2 * C) :
    a = 0 ∧ b = 0 := by
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < u n := by unfold u; positivity
  have hu (n : ℕ) : u n ≤ 1 := by
    unfold u
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1), one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hc : Tendsto (fun n => (u n : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp ht
  have hleft : Tendsto (fun n => ‖a + (u n : ℂ) * b‖) atTop (𝓝 ‖a‖) := by
    simpa only [zero_mul, add_zero] using ((hc.mul_const b).const_add a).norm
  have hright : Tendsto (fun n => u n ^ 2 * C) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using (ht.pow 2).mul_const C
  have ha : a = 0 := by
    have hh : ‖a‖ ≤ 0 := le_of_tendsto_of_tendsto hleft hright
      (Eventually.of_forall (fun n => h (u n) (hp n) (hu n)))
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  have hb (n : ℕ) : ‖b‖ ≤ u n * C := by
    have hh := h (u n) (hp n) (hu n)
    rw [ha, zero_add, norm_mul, norm_real_cast, abs_of_pos (hp n), pow_two,
      mul_assoc] at hh
    exact le_of_mul_le_mul_left hh (hp n)
  have hl : Tendsto (fun n => u n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const C
  have hh : ‖b‖ ≤ 0 := ge_of_tendsto hl (Eventually.of_forall hb)
  exact ⟨ha, norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))⟩

theorem discrepancy_zero (n : ℕ) : ∀ z : ℂ, discrepancy z n = 0 := by
  induction n with
  | zero => intro z; simp [discrepancy, meanPoly, expPoly]
  | succ n ih =>
    have hh : evenError n = 0 ∧ momentCoeff (2 * n + 1) = 0 := by
      apply affine_zero (C := errorCap 1)
      intro r hr hu
      have he := expansion_bound 1 hr.le hu (n + 1)
      rw [mul_one, transform_real, sub_self, zero_sub, norm_neg, discrepancy_succ,
        ih, zero_add, norm_mul, norm_pow, norm_real_cast, abs_of_pos hr,
        show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, mul_assoc] at he
      exact le_of_mul_le_mul_left he (pow_pos hr _)
    intro z
    rw [discrepancy_succ, ih, hh.1, hh.2, mul_zero, add_zero, mul_zero, add_zero]

/- Evaluate the expansion at half the argument 2z. Its error decays
   geometrically, giving the identity at every complex argument. -/
theorem transform_exact (z : ℂ) : transform z = Complex.exp (z ^ 2 / 2) := by
  have hb (n : ℕ) : ‖transform z - Complex.exp (z ^ 2 / 2)‖ ≤
      ((1 / 2 : ℝ) ^ 2) ^ n * errorCap (2 * z) := by
    have he := expansion_bound (2 * z) (r := 1 / 2) (by norm_num) (by norm_num) n
    have hz : (((1 / 2 : ℝ) : ℂ) * (2 * z)) = z := by
      push_cast
      ring
    rw [hz, discrepancy_zero, sub_zero, pow_mul] at he
    exact he
  have ht : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : ‖transform z - Complex.exp (z ^ 2 / 2)‖ ≤ 0 * errorCap (2 * z) :=
    ge_of_tendsto (ht.mul_const _) (Eventually.of_forall hb)
  rw [zero_mul] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))

theorem normal_fourier (t : ℝ) :
    (∫ x, phase (t * x) ∂normal) = (Real.exp (-(t ^ 2) / 2) : ℂ) := by
  have he : (fun x : ℝ => phase (t * x)) =
      fun x : ℝ => Complex.exp (((t : ℂ) * Complex.I) * (x : ℂ)) := by
    funext x
    rw [phase, Complex.ofReal_mul]
    exact congrArg Complex.exp (by ring)
  rw [he]
  change transform ((t : ℂ) * Complex.I) = _
  rw [transform_exact, mul_pow, Complex.I_sq, Complex.ofReal_exp]
  push_cast
  exact congrArg Complex.exp (by ring)

theorem normal_standard : StandardScalar normal :=
  ⟨normal_moment, normal_fourier⟩

end Bell
end
end FE189




namespace FE189
noncomputable section
open Filter Topology MeasureTheory

/- Sampling a real probability measure from a uniform coordinate.
   The strict inequality in the generalized inverse works even for laws
   with atoms, using the left-continuous distribution function. -/
namespace Sampling

def uniform : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

instance uniform_probability : IsProbabilityMeasure uniform where
  measure_univ := by
    rw [uniform, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp

theorem uniform_ray {r : ℝ} (hr : r ≤ 1) :
    uniform (Set.Iio r) = ENNReal.ofReal r := by
  have he : Set.Iio r ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 r := by
    ext x
    change (x < r ∧ 0 < x ∧ x < 1) ↔ 0 < x ∧ x < r
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, lt_of_lt_of_le h.2 hr⟩⟩
  rw [uniform, Measure.restrict_apply measurableSet_Iio, he, Real.volume_Ioo, sub_zero]

theorem ray_generator : (inferInstance : MeasurableSpace ℝ) =
    MeasurableSpace.generateFrom (Set.range (Set.Iio : ℝ → Set ℝ)) := by
  rw [← borel_eq_generateFrom_Iio]
  exact BorelSpace.measurable_eq

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

def leftCDF (x : ℝ) : ℝ := (ν (Set.Iio x)).toReal

theorem leftCDF_mono : Monotone (leftCDF ν) := by
  intro x y hxy
  exact ENNReal.toReal_mono (measure_ne_top ν _)
    (measure_mono (Set.Iio_subset_Iio hxy))

theorem leftCDF_le_one (x : ℝ) : leftCDF ν x ≤ 1 := by
  have h := ENNReal.toReal_mono (measure_ne_top ν Set.univ)
    (measure_mono (Set.subset_univ (Set.Iio x)))
  simpa only [leftCDF, measure_univ, ENNReal.toReal_one] using h

/- Strict lower bounds on the mass of an increasing union hold already
   at some finite stage. -/
theorem mass_witness (s : ℕ → Set ℝ) (hs : Monotone s) {u : ℝ}
    (hu : u < (ν (⋃ n, s n)).toReal) : ∃ n, u < (ν (s n)).toReal := by
  by_contra hn
  have hh (n : ℕ) : (ν (s n)).toReal ≤ u :=
    le_of_not_gt (fun h => hn ⟨n, h⟩)
  have hp : 0 ≤ u := ENNReal.toReal_nonneg.trans (hh 0)
  have hb : ν (⋃ n, s n) ≤ ENNReal.ofReal u := by
    have ht : Tendsto (fun n => ν (s n)) atTop (𝓝 (ν (⋃ n, s n))) :=
      tendsto_measure_iUnion_atTop hs
    apply le_of_tendsto ht
    refine Eventually.of_forall (fun n => ?_)
    have he := ENNReal.ofReal_le_ofReal (hh n)
    rw [ENNReal.ofReal_toReal (measure_ne_top ν _)] at he
    exact he
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal hp] at he
  exact (not_le_of_gt hu) he

theorem leftCDF_above {u : ℝ} (hu : u < 1) : ∃ x, u < leftCDF ν x := by
  let s : ℕ → Set ℝ := fun n => Set.Iio (n : ℝ)
  have hm : Monotone s := by
    intro i j hij
    exact Set.Iio_subset_Iio (Nat.cast_le.mpr hij)
  have hc : (⋃ n, s n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hh : u < (ν (⋃ n, s n)).toReal := by
    rw [hc, measure_univ, ENNReal.toReal_one]
    exact hu
  obtain ⟨n, hn⟩ := mass_witness ν s hm hh
  exact ⟨(n : ℝ), hn⟩

theorem leftCDF_below {u : ℝ} (hu : 0 < u) : ∃ x, leftCDF ν x ≤ u := by
  let s : ℕ → Set ℝ := fun n => Set.Ici (-(n : ℝ))
  have hm : Monotone s := by
    intro i j hij
    exact Set.Ici_subset_Ici.mpr (neg_le_neg (Nat.cast_le.mpr hij))
  have hc : (⋃ n, s n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    change -(n : ℝ) ≤ x
    linarith only [hn]
  have hh : 1 - u < (ν (⋃ n, s n)).toReal := by
    rw [hc, measure_univ, ENNReal.toReal_one]
    linarith only [hu]
  obtain ⟨n, hn⟩ := mass_witness ν s hm hh
  have he : leftCDF ν (-(n : ℝ)) + (ν (s n)).toReal = 1 := by
    unfold leftCDF s
    rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
      ← Set.compl_Iio, measure_add_measure_compl measurableSet_Iio,
      measure_univ, ENNReal.toReal_one]
  exact ⟨-(n : ℝ), by linarith only [hn, he]⟩

theorem leftCDF_witness {u x : ℝ} (hu : u < leftCDF ν x) :
    ∃ y, u < leftCDF ν y ∧ y < x := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let s : ℕ → Set ℝ := fun n => Set.Iio (x - a n)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Monotone s := by
    intro i j hij
    apply Set.Iio_subset_Iio
    apply sub_le_sub_left
    exact one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ) + 1)
      (add_le_add_left (Nat.cast_le.mpr hij) 1)
  have hc : (⋃ n, s n) = Set.Iio x := by
    ext y
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      change y < x - a n at hn
      exact lt_trans hn (sub_lt_self _ (ha n))
    · intro hy
      have hp : 0 < x - y := sub_pos.mpr hy
      obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hp)).exists
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change y < x - a n
      change a n < x - y at hn
      linarith only [hn]
  have hh : u < (ν (⋃ n, s n)).toReal := by rw [hc]; exact hu
  obtain ⟨n, hn⟩ := mass_witness ν s hm hh
  exact ⟨x - a n, hn, sub_lt_self _ (ha n)⟩

def quantile (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then sInf {x | u < leftCDF ν x} else 0

theorem quantile_lt {u : ℝ} (hu : 0 < u ∧ u < 1) (x : ℝ) :
    quantile ν u < x ↔ u < leftCDF ν x := by
  let s : Set ℝ := {y | u < leftCDF ν y}
  have hne : s.Nonempty := leftCDF_above ν hu.2
  have hb : BddBelow s := by
    obtain ⟨b, hb⟩ := leftCDF_below ν hu.1
    refine ⟨b, fun y hy => ?_⟩
    change u < leftCDF ν y at hy
    exact le_of_not_gt (fun h => (not_le_of_gt hy) ((leftCDF_mono ν h.le).trans hb))
  rw [quantile, if_pos hu]
  change sInf s < x ↔ u < leftCDF ν x
  constructor
  · intro hx
    have hy : ∃ y ∈ s, y < x := by
      by_contra hn
      apply (not_le_of_gt hx)
      apply le_csInf hne
      intro y hys
      exact le_of_not_gt (fun h => hn ⟨y, hys, h⟩)
    obtain ⟨y, hys, hyx⟩ := hy
    exact lt_of_lt_of_le hys (leftCDF_mono ν hyx.le)
  · intro hx
    obtain ⟨y, hy, hyx⟩ := leftCDF_witness ν hx
    exact lt_of_le_of_lt (csInf_le hb (show y ∈ s from hy)) hyx

theorem quantile_measurable : Measurable (quantile ν) := by
  intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter ray_generator isPiSystem_Iio with
  | empty => simp
  | basic s hs =>
    obtain ⟨x, rfl⟩ := hs
    have he : quantile ν ⁻¹' Set.Iio x =
        (Set.Ioo 0 1 ∩ Set.Iio (leftCDF ν x)) ∪
        ((Set.Ioo (0 : ℝ) 1)ᶜ ∩ (fun _ : ℝ => (0 : ℝ)) ⁻¹' Set.Iio x) := by
      ext u
      change quantile ν u < x ↔
        ((0 < u ∧ u < 1) ∧ u < leftCDF ν x) ∨ (¬ (0 < u ∧ u < 1)) ∧ 0 < x
      by_cases hu : 0 < u ∧ u < 1
      · simp [hu, quantile_lt ν hu]
      · simp [quantile, hu]
    rw [he]
    exact (measurableSet_Ioo.inter measurableSet_Iio).union
      (measurableSet_Ioo.compl.inter (measurable_const measurableSet_Iio))
  | compl s _ ih =>
    rw [Set.preimage_compl]
    exact ih.compl
  | iUnion d _ _ ih =>
    rw [Set.preimage_iUnion]
    exact MeasurableSet.iUnion ih

theorem quantile_law : uniform.map (quantile ν) = ν := by
  apply finite_ext_pi ray_generator isPiSystem_Iio
  · rintro s ⟨x, rfl⟩
    have he : quantile ν ⁻¹' Set.Iio x ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioo 0 (leftCDF ν x) := by
      ext u
      change (quantile ν u < x ∧ 0 < u ∧ u < 1) ↔ 0 < u ∧ u < leftCDF ν x
      constructor
      · rintro ⟨hx, hu⟩
        exact ⟨hu.1, (quantile_lt ν hu x).mp hx⟩
      · rintro ⟨hu, hx⟩
        have h : 0 < u ∧ u < 1 := ⟨hu, lt_of_lt_of_le hx (leftCDF_le_one ν x)⟩
        exact ⟨(quantile_lt ν h x).mpr hx, h⟩
    rw [Measure.map_apply (quantile_measurable ν) measurableSet_Iio, uniform,
      Measure.restrict_apply ((quantile_measurable ν) measurableSet_Iio), he,
      Real.volume_Ioo, sub_zero, leftCDF, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  · rw [Measure.map_apply (quantile_measurable ν) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, measure_univ]

/- Applying the same quantile independently to each uniform coordinate
   preserves the full finite-cylinder factorization. -/
theorem quantile_product {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (U : ι → Ω → ℝ) (hp : ∀ s, ProductAt μ uniform U s) (s : Finset ι) :
    ProductAt μ ν (fun i => quantile ν ∘ U i) s := by
  intro d hd
  let e : ι → Set ℝ := fun i => quantile ν ⁻¹' d i
  have hm (i : ι) : MeasurableSet (e i) := quantile_measurable ν (hd i)
  have he (i : ι) : uniform (e i) = ν (d i) := by
    have h := Measure.map_apply (μ := uniform) (quantile_measurable ν) (hd i)
    rw [quantile_law] at h
    exact h.symm
  have hh := hp s e hm
  simp only [he] at hh
  exact hh

theorem three_from_uniform {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (U : Coeff.CalendarIndex → Ω → ℝ)
    (hU : ∀ i, Measurable (U i)) (hp : ∀ s, ProductAt μ uniform U s) :
    ∃ (M : Economy Ω) (a b' d : Reports Ω), M.Admissible μ ∧
      M.Equilibrium μ a ∧ M.Equilibrium μ b' ∧ M.Equilibrium μ d ∧
      ∀ (t : Date) (j : Member),
        (¬ a t (.A, j) =ᵐ[μ] b' t (.A, j)) ∧
        (¬ b' t (.A, j) =ᵐ[μ] d t (.A, j)) ∧
        (¬ a t (.A, j) =ᵐ[μ] d t (.A, j)) := by
  exact three_from_cylinders Bell.normal_standard
    (fun i => quantile Bell.normal ∘ U i)
    (fun i => (quantile_measurable Bell.normal).comp (hU i))
    (quantile_product Bell.normal U hp)

end Sampling
end
end FE189



namespace FE189
noncomputable section
open Filter Topology MeasureTheory
namespace Sampling

/- Extract binary digits from a single uniform real. The half-open
   convention gives a deterministic choice at every dyadic rational. -/
def digit (x : ℝ) : ℝ := if x < 1 / 2 then 0 else 1

def remainder (x : ℝ) : ℝ := 2 * x - digit x

theorem digit_measurable : Measurable digit := by
  exact Measurable.ite (show MeasurableSet {x : ℝ | x < 1 / 2} from measurableSet_Iio)
    measurable_const measurable_const

theorem remainder_measurable : Measurable remainder :=
  (measurable_const.mul measurable_id).sub digit_measurable

theorem digit_values (x : ℝ) : digit x = 0 ∨ digit x = 1 := by
  unfold digit
  split <;> simp

theorem digit_idem (x : ℝ) : digit (digit x) = digit x := by
  rcases digit_values x with h | h <;> rw [h] <;> norm_num [digit]

theorem remainder_mem {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    remainder x ∈ Set.Ico (0 : ℝ) 1 := by
  unfold remainder digit
  split <;> constructor <;> linarith [hx.1, hx.2]

theorem uniform_ae : ∀ᵐ x ∂uniform, x ∈ Set.Ico (0 : ℝ) 1 := by
  have he : ∀ᵐ x ∂uniform, x ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [he] with x hx
  exact ⟨hx.1.le, hx.2⟩

theorem uniform_ray_all (r : ℝ) :
    uniform (Set.Iio r) = ENNReal.ofReal (min r 1) := by
  have he : Set.Iio r ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (min r 1) := by
    ext x
    change (x < r ∧ 0 < x ∧ x < 1) ↔ 0 < x ∧ x < min r 1
    rw [lt_min_iff]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  rw [uniform, Measure.restrict_apply measurableSet_Iio, he, Real.volume_Ioo, sub_zero]

/- Each branch of the doubling map sends precisely half the original
   mass to a uniform distribution. Compute the mass on generating rays. -/
theorem branch_ray (a : ℝ) (ha : a = 0 ∨ a = 1) (r : ℝ) :
    uniform (remainder ⁻¹' Set.Iio r ∩ digit ⁻¹' {a}) =
      ENNReal.ofReal (1 / 2) * uniform (Set.Iio r) := by
  have hm : MeasurableSet (remainder ⁻¹' Set.Iio r ∩ digit ⁻¹' {a}) :=
    (remainder_measurable measurableSet_Iio).inter
      (digit_measurable (measurableSet_singleton a))
  have hc (x b : ℝ) : x < (min r 1 + b) / 2 ↔ 2 * x - b < r ∧ 2 * x - b < 1 := by
    rw [← lt_min_iff]
    constructor <;> intro h <;> linarith only [h]
  rw [uniform_ray_all, uniform, Measure.restrict_apply hm,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rcases ha with rfl | rfl
  · have he : (remainder ⁻¹' Set.Iio r ∩ digit ⁻¹' {0}) ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioo 0 ((min r 1 + 0) / 2) := by
      ext x
      change ((remainder x < r ∧ digit x = 0) ∧ 0 < x ∧ x < 1) ↔
        0 < x ∧ x < (min r 1 + 0) / 2
      rw [hc x 0]
      constructor
      · rintro ⟨⟨hr, hd⟩, h0, _⟩
        have hx : x < 1 / 2 := by
          by_contra hn
          rw [digit, if_neg hn] at hd
          exact one_ne_zero hd
        rw [remainder, hd] at hr
        exact ⟨h0, hr, by linarith only [hx]⟩
      · rintro ⟨h0, hr, h1⟩
        have hx : x < 1 / 2 := by linarith only [h1]
        have hd : digit x = 0 := by rw [digit, if_pos hx]
        exact ⟨⟨by rw [remainder, hd]; exact hr, hd⟩, h0, by linarith only [hx]⟩
    rw [he, Real.volume_Ioo]
    exact congrArg ENNReal.ofReal (by ring)
  · have he : (remainder ⁻¹' Set.Iio r ∩ digit ⁻¹' {1}) ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ico (1 / 2) ((min r 1 + 1) / 2) := by
      ext x
      change ((remainder x < r ∧ digit x = 1) ∧ 0 < x ∧ x < 1) ↔
        1 / 2 ≤ x ∧ x < (min r 1 + 1) / 2
      rw [hc x 1]
      constructor
      · rintro ⟨⟨hr, hd⟩, _, h1⟩
        have hx : 1 / 2 ≤ x := by
          by_contra hn
          rw [digit, if_pos (lt_of_not_ge hn)] at hd
          exact zero_ne_one hd
        rw [remainder, hd] at hr
        exact ⟨hx, hr, by linarith only [h1]⟩
      · rintro ⟨hx, hr, h1⟩
        have hd : digit x = 1 := by rw [digit, if_neg (not_lt.mpr hx)]
        exact ⟨⟨by rw [remainder, hd]; exact hr, hd⟩,
          by linarith only [hx], by linarith only [h1]⟩
    rw [he, Real.volume_Ico]
    exact congrArg ENNReal.ofReal (by ring)

theorem branch_mass (a : ℝ) (ha : a = 0 ∨ a = 1) :
    uniform (digit ⁻¹' {a}) = ENNReal.ofReal (1 / 2) := by
  have he : uniform (digit ⁻¹' {a}) =
      uniform (remainder ⁻¹' Set.Iio 1 ∩ digit ⁻¹' {a}) := by
    apply measure_congr
    filter_upwards [uniform_ae] with x hx
    have ht : remainder x ∈ Set.Iio (1 : ℝ) := (remainder_mem hx).2
    exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
  rw [he, branch_ray a ha, uniform_ray le_rfl, ENNReal.ofReal_one, mul_one]

theorem branch_cut (a : ℝ) (ha : a = 0 ∨ a = 1) (B : Set ℝ) (hB : MeasurableSet B) :
    uniform (remainder ⁻¹' B ∩ digit ⁻¹' {a}) =
      ENNReal.ofReal (1 / 2) * uniform B := by
  let ξ := ENNReal.ofReal (1 / 2) • uniform
  have hx (s : Set ℝ) : ξ s = ENNReal.ofReal (1 / 2) * uniform s := by
    rw [show ξ = ENNReal.ofReal (1 / 2) • uniform from rfl, Measure.smul_apply, smul_eq_mul]
  haveI : IsFiniteMeasure ξ := ⟨by
    rw [hx, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top⟩
  have he : (uniform.restrict (digit ⁻¹' {a})).map remainder = ξ := by
    apply finite_ext_pi ray_generator isPiSystem_Iio
    · rintro s ⟨r, rfl⟩
      rw [Measure.map_apply remainder_measurable measurableSet_Iio,
        Measure.restrict_apply (remainder_measurable measurableSet_Iio), hx]
      exact branch_ray a ha r
    · rw [Measure.map_apply remainder_measurable MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ, branch_mass a ha, hx, measure_univ, mul_one]
  rw [← hx B, ← he, Measure.map_apply remainder_measurable hB,
    Measure.restrict_apply (remainder_measurable hB)]

/- The first digit and the remaining real coordinate are independent.
   This formulation also handles impossible digit events. -/
theorem digit_split (B D : Set ℝ) (hB : MeasurableSet B) (hD : MeasurableSet D) :
    uniform (remainder ⁻¹' B ∩ digit ⁻¹' D) = uniform (digit ⁻¹' D) * uniform B := by
  let S := fun a : ℝ => digit ⁻¹' (D ∩ {a})
  have hm (a : ℝ) : MeasurableSet (S a) :=
    digit_measurable (hD.inter (measurableSet_singleton a))
  have hs (a : ℝ) (ha : a = 0 ∨ a = 1) :
      uniform (remainder ⁻¹' B ∩ S a) = uniform (S a) * uniform B := by
    by_cases h : a ∈ D
    · have he : D ∩ {a} = {a} := by
        ext x
        change (x ∈ D ∧ x = a) ↔ x = a
        exact ⟨fun hx => hx.2, fun hx => ⟨hx.symm ▸ h, hx⟩⟩
      unfold S
      rw [he, branch_mass a ha, branch_cut a ha B hB]
    · have he : D ∩ {a} = ∅ := by
        ext x
        change (x ∈ D ∧ x = a) ↔ False
        exact ⟨fun hx => h (hx.2 ▸ hx.1), False.elim⟩
      unfold S
      rw [he]
      simp
  have he : digit ⁻¹' D = S 0 ∪ S 1 := by
    ext x
    change digit x ∈ D ↔ (digit x ∈ D ∧ digit x = 0) ∨ (digit x ∈ D ∧ digit x = 1)
    constructor
    · intro hx
      rcases digit_values x with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · exact fun h => h.elim And.left And.left
  have hd : Disjoint (S 0) (S 1) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h0 : digit x = 0 := hx.2
    have h1 : digit x = 1 := hy.2
    exact zero_ne_one (h0.symm.trans h1)
  have hd' : Disjoint (remainder ⁻¹' B ∩ S 0) (remainder ⁻¹' B ∩ S 1) :=
    hd.mono Set.inter_subset_right Set.inter_subset_right
  rw [he, Set.inter_union_distrib_left,
    measure_union hd' ((remainder_measurable hB).inter (hm 1)),
    measure_union hd (hm 1), hs 0 (Or.inl rfl), hs 1 (Or.inr rfl), add_mul]

def digitAt : ℕ → ℝ → ℝ
  | 0 => digit
  | n + 1 => fun x => digitAt n (remainder x)

theorem digitAt_measurable (n : ℕ) : Measurable (digitAt n) := by
  induction n with
  | zero => exact digit_measurable
  | succ n ih => exact ih.comp remainder_measurable

section Patterns
variable {ι : Type}

def pattern (s : Finset ι) (p : ι → ℕ) (d : ι → Set ℝ) : Set ℝ :=
  cylinderEvent (fun i => digitAt (p i)) s d

theorem pattern_measurable (s : Finset ι) (p : ι → ℕ) (d : ι → Set ℝ)
    (hd : ∀ i, MeasurableSet (d i)) : MeasurableSet (pattern s p d) :=
  cylinder_measurable (fun i => digitAt_measurable (p i)) s d hd

theorem pattern_shift (s : Finset ι) (p : ι → ℕ) (d : ι → Set ℝ)
    (h0 : ∀ i ∈ s, p i ≠ 0) :
    pattern s p d = remainder ⁻¹' pattern s (fun i => p i - 1) d := by
  have he (i : ι) (hi : i ∈ s) (x : ℝ) :
      digitAt (p i) x = digitAt (p i - 1) (remainder x) := by
    have h := h0 i hi
    cases hv : p i with
    | zero => exact False.elim (h hv)
    | succ n => rfl
  ext x
  change (∀ i ∈ s, digitAt (p i) x ∈ d i) ↔
    ∀ i ∈ s, digitAt (p i - 1) (remainder x) ∈ d i
  constructor
  · intro h i hi
    rw [← he i hi x]
    exact h i hi
  · intro h i hi
    rw [he i hi x]
    exact h i hi

/- Induction on a bound for the digit positions, allowing arbitrary
   finite selections and any ordering of the selected digits. -/
theorem pattern_mass_aux (d : ι → Set ℝ) (hd : ∀ i, MeasurableSet (d i))
    (N : ℕ) (s : Finset ι) (p : ι → ℕ)
    (hp : ∀ i ∈ s, ∀ j ∈ s, p i = p j → i = j) (hN : ∀ i ∈ s, p i < N) :
    uniform (pattern s p d) = ∏ i ∈ s, uniform (digit ⁻¹' d i) := by
  classical
  induction N generalizing s p with
  | zero =>
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun i hi => Nat.not_lt_zero _ (hN i hi))
    subst s
    have hu : pattern ∅ p d = Set.univ := by ext; simp [pattern, cylinderEvent]
    rw [hu, measure_univ, Finset.prod_empty]
  | succ N ih =>
    have hpos (t : Finset ι) (ht : t ⊆ s) (h0 : ∀ i ∈ t, p i ≠ 0)
        (D : Set ℝ) (hD : MeasurableSet D) :
        uniform (pattern t p d ∩ digit ⁻¹' D) =
          uniform (digit ⁻¹' D) * ∏ i ∈ t, uniform (digit ⁻¹' d i) := by
      let q : ι → ℕ := fun i => p i - 1
      have hq (i : ι) (hi : i ∈ t) (j : ι) (hj : j ∈ t) (he : q i = q j) : i = j := by
        apply hp i (ht hi) j (ht hj)
        have ha := h0 i hi
        have hb := h0 j hj
        unfold q at he
        omega
      have hn (i : ι) (hi : i ∈ t) : q i < N := by
        have ha := h0 i hi
        have hb := hN i (ht hi)
        unfold q
        omega
      rw [pattern_shift t p d h0, digit_split _ D (pattern_measurable t q d hd) hD,
        ih t q hq hn]
    by_cases hz : ∃ i ∈ s, p i = 0
    · obtain ⟨i, hi, hpi⟩ := hz
      have h0 (j : ι) (hj : j ∈ s.erase i) : p j ≠ 0 := by
        obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
        exact fun h => hne (hp j hjs i hi (h.trans hpi.symm))
      have he : pattern s p d = pattern (s.erase i) p d ∩ digit ⁻¹' d i := by
        ext x
        change (∀ j ∈ s, digitAt (p j) x ∈ d j) ↔
          (∀ j ∈ s.erase i, digitAt (p j) x ∈ d j) ∧ digit x ∈ d i
        constructor
        · intro h
          refine ⟨fun j hj => h j (Finset.mem_erase.mp hj).2, ?_⟩
          have hh := h i hi
          rw [hpi] at hh
          exact hh
        · rintro ⟨h, hx⟩ j hj
          by_cases hji : j = i
          · subst j
            rw [hpi]
            exact hx
          · exact h j (Finset.mem_erase.mpr ⟨hji, hj⟩)
      rw [he, hpos (s.erase i) (Finset.erase_subset _ _) h0 (d i) (hd i)]
      exact Finset.mul_prod_erase s (fun j => uniform (digit ⁻¹' d j)) hi
    · have h0 : ∀ i ∈ s, p i ≠ 0 := fun i hi he => hz ⟨i, hi, he⟩
      simpa only [Set.preimage_univ, Set.inter_univ, measure_univ, one_mul] using
        hpos s (by rfl) h0 Set.univ MeasurableSet.univ

theorem pattern_mass (s : Finset ι) (p : ι → ℕ) (hp : Function.Injective p)
    (d : ι → Set ℝ) (hd : ∀ i, MeasurableSet (d i)) :
    uniform (pattern s p d) = ∏ i ∈ s, uniform (digit ⁻¹' d i) := by
  classical
  apply pattern_mass_aux d hd (s.sup p + 1) s p (fun _ _ _ _ h => hp h)
  intro i hi
  exact Nat.lt_succ_of_le (Finset.le_sup hi)

end Patterns

/- Decode a stream by its nested binary prefixes. Clipping each input
   through digit makes the decoder bounded on the entire product space. -/
def digits (x : ℝ) : ℕ → ℝ := fun n => digitAt n x

theorem digits_measurable : Measurable digits :=
  Measurable.of_eval digitAt_measurable

def prefixValue : ℕ → (ℕ → ℝ) → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun w => (digit (w 0) + prefixValue n (fun k => w (k + 1))) / 2

theorem prefix_measurable (n : ℕ) : Measurable (prefixValue n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hs : Measurable (fun w : ℕ → ℝ => fun k : ℕ => w (k + 1)) :=
      Measurable.of_eval (fun k => measurable_pi_apply (k + 1))
    exact ((digit_measurable.comp (measurable_pi_apply 0)).add (ih.comp hs)).div_const 2

theorem prefix_bounds (n : ℕ) (w : ℕ → ℝ) :
    0 ≤ prefixValue n w ∧ prefixValue n w ≤ 1 := by
  induction n generalizing w with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ n ih =>
    have hh := ih (fun k => w (k + 1))
    simp only [prefixValue]
    rcases digit_values (w 0) with h | h <;> rw [h] <;>
      constructor <;> linarith only [hh.1, hh.2]

theorem prefix_mono (w : ℕ → ℝ) : Monotone (fun n => prefixValue n w) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing w with
  | zero => exact (prefix_bounds 1 w).1
  | succ n ih =>
    change (digit (w 0) + prefixValue n (fun k => w (k + 1))) / 2 ≤
      (digit (w 0) + prefixValue (n + 1) (fun k => w (k + 1))) / 2
    linarith only [ih (fun k => w (k + 1))]

def decode (w : ℕ → ℝ) : ℝ := ⨆ n, prefixValue n w

theorem prefix_limit (w : ℕ → ℝ) :
    Tendsto (fun n => prefixValue n w) atTop (𝓝 (decode w)) := by
  have hb : BddAbove (Set.range (fun n => prefixValue n w)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (prefix_bounds n w).2
  exact tendsto_atTop_ciSup (prefix_mono w) hb

theorem decode_measurable : Measurable decode :=
  measurable_of_tendsto_metrizable prefix_measurable (tendsto_pi_nhds.mpr prefix_limit)

theorem prefix_error (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |prefixValue n (digits x) - x| ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing x with
  | zero =>
    rw [prefixValue, zero_sub, abs_neg, abs_of_nonneg hx.1, pow_zero]
    exact hx.2.le
  | succ n ih =>
    have he : prefixValue (n + 1) (digits x) =
        (digit x + prefixValue n (digits (remainder x))) / 2 := by
      change (digit (digit x) + prefixValue n (digits (remainder x))) / 2 = _
      rw [digit_idem]
    have hh := abs_le.mp (ih (remainder x) (remainder_mem hx))
    have hr : remainder x = 2 * x - digit x := rfl
    rw [he, pow_succ, abs_le]
    constructor <;> linarith only [hh.1, hh.2, hr]

theorem decode_digits {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    decode (digits x) = x := by
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply tendsto_nhds_unique (prefix_limit (digits x))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (prefix_error n x hx) hn

theorem decode_law : uniform.map (decode ∘ digits) = uniform := by
  have he : decode ∘ digits =ᵐ[uniform] id := by
    filter_upwards [uniform_ae] with x hx
    exact decode_digits hx
  rw [Measure.map_congr he, Measure.map_id]

end Sampling
end
end FE189



namespace FE189
noncomputable section
open MeasureTheory
namespace Sampling

/- A digit stream is a point of a countable product of real Borel spaces.
   The finite-coordinate boxes below generate its measurable space. -/
abbrev DigitStream := ℕ → ℝ

structure DigitBox where
  support : Finset ℕ
  coord : ℕ → Set ℝ
  meas : ∀ n, MeasurableSet (coord n)
  outside : ∀ n, n ∉ support → coord n = Set.univ

def DigitBox.event (C : DigitBox) : Set DigitStream :=
  {w | ∀ n, w n ∈ C.coord n}

def wholeBox : DigitBox :=
  ⟨∅, fun _ => Set.univ, fun _ => MeasurableSet.univ, fun _ _ => rfl⟩

theorem wholeBox_event : wholeBox.event = Set.univ := by
  ext w
  simp [DigitBox.event, wholeBox]

theorem DigitBox.event_measurable (C : DigitBox) : MeasurableSet C.event := by
  have he : C.event = ⋂ n : ℕ, (fun w : DigitStream => w n) ⁻¹' C.coord n := by
    ext w
    simp only [DigitBox.event, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
  rw [he]
  exact MeasurableSet.iInter (fun n => measurable_pi_apply n (C.meas n))

theorem DigitBox.mem_iff (C : DigitBox) (t : Finset ℕ) (ht : C.support ⊆ t)
    (w : DigitStream) : w ∈ C.event ↔ ∀ n ∈ t, w n ∈ C.coord n := by
  constructor
  · intro h n _
    exact h n
  · intro h n
    by_cases hn : n ∈ t
    · exact h n hn
    · rw [C.outside n (fun h' => hn (ht h'))]
      exact Set.mem_univ _

theorem boxes_pi : IsPiSystem (Set.range DigitBox.event) := by
  rintro s ⟨A, rfl⟩ t ⟨B, rfl⟩ _
  let C : DigitBox :=
    { support := A.support ∪ B.support
      coord := fun n => A.coord n ∩ B.coord n
      meas := fun n => (A.meas n).inter (B.meas n)
      outside := by
        intro n hn
        have ha : n ∉ A.support := fun h => hn (Finset.mem_union.mpr (Or.inl h))
        have hb : n ∉ B.support := fun h => hn (Finset.mem_union.mpr (Or.inr h))
        simp only [A.outside n ha, B.outside n hb, Set.univ_inter] }
  refine ⟨C, ?_⟩
  ext w
  change (∀ n, w n ∈ A.coord n ∩ B.coord n) ↔
    (∀ n, w n ∈ A.coord n) ∧ (∀ n, w n ∈ B.coord n)
  exact ⟨fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩,
    fun h n => ⟨h.1 n, h.2 n⟩⟩

theorem boxes_generate : (inferInstance : MeasurableSpace DigitStream) =
    MeasurableSpace.generateFrom (Set.range DigitBox.event) := by
  apply le_antisymm
  · change (⨆ i : ℕ, MeasurableSpace.comap (fun w : DigitStream => w i)
      (inferInstance : MeasurableSpace ℝ)) ≤ _
    apply iSup_le
    intro i s hs
    obtain ⟨v, hv, rfl⟩ := hs
    apply MeasurableSpace.measurableSet_generateFrom
    let C : DigitBox :=
      { support := {i}
        coord := fun n => if n = i then v else Set.univ
        meas := by
          intro n
          by_cases h : n = i
          · simpa only [h, ↓reduceIte] using hv
          · simp [h]
        outside := by
          intro n hn
          have h : n ≠ i := fun he => hn (Finset.mem_singleton.mpr he)
          simp only [h, ↓reduceIte] }
    refine ⟨C, ?_⟩
    ext w
    change (∀ n, w n ∈ (if n = i then v else Set.univ)) ↔ w i ∈ v
    constructor
    · intro h
      simpa only [↓reduceIte] using h i
    · intro h n
      by_cases hn : n = i
      · simpa only [hn, ↓reduceIte] using h
      · simp [hn]
  · apply MeasurableSpace.generateFrom_le
    rintro s ⟨C, rfl⟩
    exact C.event_measurable

/- The mass of a box can be computed using any finite set containing
   its support. This allows a common support for a finite family of boxes. -/
theorem DigitBox.mass (C : DigitBox) (t : Finset ℕ) (ht : C.support ⊆ t) :
    uniform (digits ⁻¹' C.event) = ∏ n ∈ t, uniform (digit ⁻¹' C.coord n) := by
  have he : digits ⁻¹' C.event = pattern t id C.coord := by
    ext x
    exact C.mem_iff t ht (digits x)
  rw [he]
  exact pattern_mass t id (fun _ _ h => h) C.coord C.meas

/- Extend a factorization from finite digit events to a Borel event
   involving an entire stream. The auxiliary event E may involve any
   number of other streams. Its mass is determined by the whole box. -/
theorem extend_row {f : ℝ → DigitStream} (hf : Measurable f) (E : Set ℝ)
    (k : ENNReal)
    (hb : ∀ C : DigitBox, uniform (f ⁻¹' C.event ∩ E) =
      uniform (digits ⁻¹' C.event) * k)
    (D : Set DigitStream) (hD : MeasurableSet D) :
    uniform (f ⁻¹' D ∩ E) = uniform (digits ⁻¹' D) * k := by
  have ht := hb wholeBox
  rw [wholeBox_event, Set.preimage_univ, Set.univ_inter, Set.preimage_univ,
    measure_univ, one_mul] at ht
  let ξ : Measure DigitStream := k • uniform.map digits
  have hx (s : Set DigitStream) (hs : MeasurableSet s) :
      ξ s = uniform (digits ⁻¹' s) * k := by
    unfold ξ
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply digits_measurable hs, mul_comm]
  haveI : IsFiniteMeasure ξ := ⟨by
    rw [hx _ MeasurableSet.univ, Set.preimage_univ, measure_univ, one_mul, ← ht]
    exact measure_lt_top _ _⟩
  have hr (s : Set DigitStream) (hs : MeasurableSet s) :
      ((uniform.restrict E).map f) s = uniform (f ⁻¹' s ∩ E) := by
    rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs)]
  have hc (C : DigitBox) : ((uniform.restrict E).map f) C.event = ξ C.event := by
    rw [hr _ C.event_measurable, hx _ C.event_measurable, hb C]
  have he : (uniform.restrict E).map f = ξ := by
    apply finite_ext_pi boxes_generate boxes_pi
    · rintro s ⟨C, rfl⟩
      exact hc C
    · simpa only [wholeBox_event] using hc wholeBox
  rw [← hr D hD, he, hx D hD]

section Streams
variable {ι : Type}

/- An injection assigns disjoint digit positions to all pairs consisting
   of a stream index and a digit index within that stream. -/
def takeRow (p : ι × ℕ → ℕ) (i : ι) (x : ℝ) : DigitStream :=
  fun n => digitAt (p (i, n)) x

theorem takeRow_measurable (p : ι × ℕ → ℕ) (i : ι) : Measurable (takeRow p i) :=
  Measurable.of_eval (fun n => digitAt_measurable (p (i, n)))

def batch (p : ι × ℕ → ℕ) (s : Finset ι) (D : ι → Set DigitStream) : Set ℝ :=
  {x | ∀ i ∈ s, takeRow p i x ∈ D i}

/- Flattening finitely many digit boxes into one finite digit pattern
   proves the initial factorization without an infinite product measure. -/
theorem batch_boxes (p : ι × ℕ → ℕ) (hp : Function.Injective p)
    (s : Finset ι) (D : ι → Set DigitStream)
    (hbox : ∀ i ∈ s, D i ∈ Set.range DigitBox.event) :
    uniform (batch p s D) = ∏ i ∈ s, uniform (digits ⁻¹' D i) := by
  classical
  have hex (i : ι) : ∃ C : DigitBox, i ∈ s → D i = C.event := by
    by_cases hi : i ∈ s
    · obtain ⟨C, hC⟩ := hbox i hi
      exact ⟨C, fun _ => hC.symm⟩
    · exact ⟨wholeBox, fun h => False.elim (hi h)⟩
  let C : ι → DigitBox := fun i => Classical.choose (hex i)
  have hC (i : ι) (hi : i ∈ s) : D i = (C i).event :=
    Classical.choose_spec (hex i) hi
  let t : Finset ℕ := s.biUnion (fun i => (C i).support)
  have ht (i : ι) (hi : i ∈ s) : (C i).support ⊆ t := by
    intro n hn
    exact Finset.mem_biUnion.mpr ⟨i, hi, hn⟩
  let d : ι × ℕ → Set ℝ := fun j => (C j.1).coord j.2
  have hd (j : ι × ℕ) : MeasurableSet (d j) := (C j.1).meas j.2
  have he : batch p s D = pattern (s ×ˢ t) p d := by
    ext x
    change (∀ i ∈ s, takeRow p i x ∈ D i) ↔
      ∀ j ∈ s ×ˢ t, digitAt (p j) x ∈ d j
    constructor
    · rintro h ⟨i, n⟩ hj
      obtain ⟨hi, hn⟩ := Finset.mem_product.mp hj
      have hw := h i hi
      rw [hC i hi] at hw
      exact ((C i).mem_iff t (ht i hi) (takeRow p i x)).mp hw n hn
    · intro h i hi
      rw [hC i hi]
      apply ((C i).mem_iff t (ht i hi) (takeRow p i x)).mpr
      intro n hn
      exact h (i, n) (Finset.mem_product.mpr ⟨hi, hn⟩)
  rw [he, pattern_mass (s ×ˢ t) p hp d hd, Finset.prod_product]
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [hC i hi]
  exact ((C i).mass t (ht i hi)).symm

/- Isolate a single row while fixing all other row events. -/
theorem batch_split [DecidableEq ι] (p : ι × ℕ → ℕ) (s : Finset ι)
    (i : ι) (hi : i ∈ s) (F D : ι → Set DigitStream)
    (hFD : ∀ j ∈ s.erase i, F j = D j) :
    batch p s F = takeRow p i ⁻¹' F i ∩ batch p (s.erase i) D ∧
    (∏ j ∈ s, uniform (digits ⁻¹' F j)) =
      uniform (digits ⁻¹' F i) * ∏ j ∈ s.erase i, uniform (digits ⁻¹' D j) := by
  constructor
  · ext x
    change (∀ j ∈ s, takeRow p j x ∈ F j) ↔
      takeRow p i x ∈ F i ∧ (∀ j ∈ s.erase i, takeRow p j x ∈ D j)
    constructor
    · intro h
      refine ⟨h i hi, fun j hj => ?_⟩
      rw [← hFD j hj]
      exact h j (Finset.mem_erase.mp hj).2
    · rintro ⟨h, h'⟩ j hj
      by_cases hji : j = i
      · subst j
        exact h
      · have he := Finset.mem_erase.mpr ⟨hji, hj⟩
        rw [hFD j he]
        exact h' j he
  · calc
      _ = uniform (digits ⁻¹' F i) * ∏ j ∈ s.erase i, uniform (digits ⁻¹' F j) :=
        (Finset.mul_prod_erase s (fun j => uniform (digits ⁻¹' F j)) hi).symm
      _ = _ := by
        apply congrArg (fun z => uniform (digits ⁻¹' F i) * z)
        refine Finset.prod_congr rfl ?_
        intro j hj
        rw [hFD j hj]

/- Induct on the subset of rows for which arbitrary Borel events are
   allowed. All remaining rows initially have finite-coordinate boxes. -/
theorem batch_mass_aux (p : ι × ℕ → ℕ) (hp : Function.Injective p)
    (s u : Finset ι) (hu : u ⊆ s) (D : ι → Set DigitStream)
    (hm : ∀ j, MeasurableSet (D j))
    (hc : ∀ j ∈ s, j ∉ u → D j ∈ Set.range DigitBox.event) :
    uniform (batch p s D) = ∏ j ∈ s, uniform (digits ⁻¹' D j) := by
  classical
  induction u using Finset.induction_on generalizing D with
  | empty =>
    exact batch_boxes p hp s D (fun j hj => hc j hj (by simp))
  | @insert i u hi ih =>
    have his : i ∈ s := hu (Finset.mem_insert_self _ _)
    have hus : u ⊆ s := fun j hj => hu (Finset.mem_insert_of_mem hj)
    obtain ⟨he, hk⟩ := batch_split p s i his D D (fun _ _ => rfl)
    rw [he, hk]
    refine extend_row (takeRow_measurable p i) (batch p (s.erase i) D)
      (∏ j ∈ s.erase i, uniform (digits ⁻¹' D j)) ?_ (D i) (hm i)
    intro C
    let F : ι → Set DigitStream := fun j => if j = i then C.event else D j
    have hFi : F i = C.event := by simp [F]
    have hne (j : ι) (h : j ≠ i) : F j = D j := by simp only [F, h, ↓reduceIte]
    have hFm (j : ι) : MeasurableSet (F j) := by
      by_cases hj : j = i
      · subst j
        rw [hFi]
        exact C.event_measurable
      · rw [hne j hj]
        exact hm j
    have hFc (j : ι) (hj : j ∈ s) (hn : j ∉ u) : F j ∈ Set.range DigitBox.event := by
      by_cases hji : j = i
      · subst j
        exact ⟨C, hFi.symm⟩
      · rw [hne j hji]
        exact hc j hj (fun hh => (Finset.mem_insert.mp hh).elim hji hn)
    have hnew : uniform (batch p s F) = ∏ j ∈ s, uniform (digits ⁻¹' F j) := by
      apply ih <;> assumption
    obtain ⟨he', hk'⟩ := batch_split p s i his F D
      (fun j hj => hne j (Finset.mem_erase.mp hj).1)
    rw [he', hk', hFi] at hnew
    exact hnew

theorem batch_mass (p : ι × ℕ → ℕ) (hp : Function.Injective p)
    (s : Finset ι) (D : ι → Set DigitStream) (hm : ∀ j, MeasurableSet (D j)) :
    uniform (batch p s D) = ∏ j ∈ s, uniform (digits ⁻¹' D j) :=
  batch_mass_aux p hp s s (by rfl) D hm (fun _ hj hn => False.elim (hn hj))

def sample (p : ι × ℕ → ℕ) (i : ι) : ℝ → ℝ := decode ∘ takeRow p i

theorem sample_measurable (p : ι × ℕ → ℕ) (i : ι) : Measurable (sample p i) :=
  decode_measurable.comp (takeRow_measurable p i)

/- Decode disjoint subsequences of the original binary digits. Their
   joint law on every finite collection is a product of uniform laws. -/
theorem sample_product (p : ι × ℕ → ℕ) (hp : Function.Injective p)
    (s : Finset ι) : ProductAt uniform uniform (sample p) s := by
  intro d hd
  let D : ι → Set DigitStream := fun i => decode ⁻¹' d i
  have hm (i : ι) : MeasurableSet (D i) := decode_measurable (hd i)
  have he (i : ι) : uniform (digits ⁻¹' D i) = uniform (d i) := by
    have hh := Measure.map_apply (μ := uniform)
      (decode_measurable.comp digits_measurable) (hd i)
    rw [decode_law] at hh
    exact hh.symm
  have h := batch_mass p hp s D hm
  simp only [he] at h
  rw [measure_univ, one_mul]
  exact h

end Streams

/- There are countably many primitive date-site coordinates. This fixes
   one probability space supporting every one of the equilibrium rules. -/
theorem independent_calendar :
    ∃ U : Coeff.CalendarIndex → ℝ → ℝ, (∀ i, Measurable (U i)) ∧
      ∀ s, ProductAt uniform uniform U s := by
  obtain ⟨p, hp⟩ := Countable.exists_injective_nat (Coeff.CalendarIndex × ℕ)
  exact ⟨sample p, sample_measurable p, sample_product p hp⟩

end Sampling

/- A unit root is incompatible with a stationary finite second moment.
   The zero cross moment is the consequence of a centered independent
   innovation that is needed in this calculation. -/
theorem no_unit_root_process {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (r : ℝ) (hr : r ^ 2 = 1) (X U Y : Ω → ℝ)
    (hx : Integrable (fun ω => X ω ^ 2) μ)
    (hu : Integrable (fun ω => U ω ^ 2) μ)
    (hxu : Integrable (fun ω => X ω * U ω) μ)
    (hv : (∫ ω, U ω ^ 2 ∂μ) = 1)
    (ho : (∫ ω, X ω * U ω ∂μ) = 0)
    (hs : (∫ ω, Y ω ^ 2 ∂μ) = ∫ ω, X ω ^ 2 ∂μ)
    (he : Y =ᵐ[μ] fun ω => U ω + r * X ω) : False := by
  apply no_unit_root_variance r (∫ ω, X ω ^ 2 ∂μ) hr
  have ha : Integrable (fun ω => r ^ 2 * X ω ^ 2) μ := hx.const_mul _
  have hb : Integrable (fun ω => (2 * r) * (X ω * U ω)) μ := hxu.const_mul _
  have hab : Integrable (fun ω => r ^ 2 * X ω ^ 2 + (2 * r) * (X ω * U ω)) μ :=
    ha.add hb
  calc
    _ = ∫ ω, Y ω ^ 2 ∂μ := hs.symm
    _ = ∫ ω, r ^ 2 * X ω ^ 2 + (2 * r) * (X ω * U ω) + U ω ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [he] with ω hw
      rw [hw]
      ring
    _ = _ := by
      rw [integral_add hab hu, integral_add ha hb, integral_const_mul,
        integral_const_mul, ho, hv, mul_zero, add_zero]

theorem site_card : Fintype.card Site = 8000 := by
  have hs : Fintype.card Sector = 4 := by decide
  change Fintype.card (Sector × Member) = 8000
  rw [Fintype.card_prod, hs, cohort_card] <;> norm_num

end
end FE189

open FE189 MeasureTheory

/- Counterexample to universal uniqueness in the stationary conditional
   mean formulation. Observation is directed, with memory one and no
   compulsory self-observation. All three profiles use exactly the same
   state and primitive noises, on the same probability space. -/
theorem resolution :
    Fintype.card Site = 8000 ∧ memory = 1 ∧ rho = 1 / 20 ∧
    0 < |rho| ∧ |rho| < 1 ∧ (∀ i : Sector, 0 < privateVar i) ∧
    ∃ (M : Economy ℝ) (a b' d : Reports ℝ), M.Admissible Sampling.uniform ∧
      M.Equilibrium Sampling.uniform a ∧ M.Equilibrium Sampling.uniform b' ∧
      M.Equilibrium Sampling.uniform d ∧
      ∀ (t : Date) (j : Member),
        (¬ a t (.A, j) =ᵐ[Sampling.uniform] b' t (.A, j)) ∧
        (¬ b' t (.A, j) =ᵐ[Sampling.uniform] d t (.A, j)) ∧
        (¬ a t (.A, j) =ᵐ[Sampling.uniform] d t (.A, j)) := by
  obtain ⟨U, hU, hp⟩ := Sampling.independent_calendar
  refine ⟨site_card, rfl, rfl, ?_, ?_, privateVar_pos, ?_⟩
  · rw [abs_of_pos rho_pos]
    exact rho_pos
  · rw [abs_of_pos rho_pos]
    exact rho_lt_one
  · exact Sampling.three_from_uniform U hU hp

#print axioms resolution
