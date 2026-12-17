
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! FE-188. The economic question is attributed to Goltsman, Hörner,
Pavlov and Squintani (2009). Losses are minimized. -/

open MeasureTheory

-- Elaborate declarations sequentially to bound peak compiler memory.
set_option Elab.async false
set_option linter.all false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option warn.classDefReducibility false

noncomputable section

namespace FE188

def Bias (b : ℝ) : Prop := 1 / 8 < b ∧ b < 1 / 2

def prior : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

def receiverLoss (t a : ℝ) : ℝ := (a - t) ^ 2

def senderLoss (b t a : ℝ) : ℝ := (a - t - b) ^ 2

/-- The part of expected sender utility that varies with the action law,
whose first and second moments are `m` and `q`. -/
def senderScore (b t m q : ℝ) : ℝ := 2 * (t + b) * m - q

theorem senderLoss_score (b t a : ℝ) :
    senderLoss b t a = (t + b) ^ 2 - senderScore b t a (a ^ 2) := by
  unfold senderLoss senderScore
  ring

/-- Two types who can each copy the other's lottery must have ordered
mean actions. This lemma also allows equal types and equal means. -/
theorem ordered_of_imitation {b t s mt ms qt qs : ℝ}
    (ht : senderScore b t ms qs ≤ senderScore b t mt qt)
    (hs : senderScore b s mt qt ≤ senderScore b s ms qs) :
    0 ≤ (t - s) * (mt - ms) := by
  unfold senderScore at ht hs
  linarith

/-- Algebraic consequences of a lower supporting line for the sender's
value. No optimal action at the null type zero is required here. -/
theorem moment_control {b t m q d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hv : m ^ 2 ≤ q)
    (hic : b ^ 2 - d ^ 2 + 2 * t * (b - d) ≤ senderScore b t m q) :
    b - d ≤ m ∧ m ≤ b + 2 * t + d ∧
    (m - b) ^ 2 ≤ q - 2 * b * m + b ^ 2 ∧
    q - 2 * b * m + b ^ 2 ≤ (2 * t + d) ^ 2 := by
  unfold senderScore at hic
  have hf : (m - b + d) * (m - b - 2 * t - d) ≤ 0 := by linarith
  have hlo : b - d ≤ m := by
    by_contra h
    have h₁ : m - b + d < 0 := by linarith
    have h₂ : m - b - 2 * t - d < 0 := by linarith
    exact (not_lt_of_ge hf) (mul_pos_of_neg_of_neg h₁ h₂)
  have hhi : m ≤ b + 2 * t + d := by
    by_contra h
    have h₁ : 0 < m - b + d := by linarith
    have h₂ : 0 < m - b - 2 * t - d := by linarith
    exact (not_lt_of_ge hf) (mul_pos h₁ h₂)
  refine ⟨hlo, hhi, ?_, ?_⟩
  · linarith
  · linarith [mul_le_mul_of_nonneg_left hhi ht]

section BinaryMediation

def cut (b : ℝ) : ℝ := (1 - 2 * b) / 3

def high (b : ℝ) : ℝ := (1 + cut b) / 2

def weight (b : ℝ) : ℝ := 3 / (4 * (1 - cut b))

/-- Probability of recommending `high b` on report `r`. The other
recommendation is `b`. -/
def prHigh (b r : ℝ) : ℝ := if r < cut b then 0 else weight b

def binaryLoss (p lo hi : ℝ) : ℝ := (1 - p) * lo + p * hi

def reportLoss (b t r : ℝ) : ℝ :=
  binaryLoss (prHigh b r) (senderLoss b t b) (senderLoss b t (high b))

theorem cut_range {b : ℝ} (hb : Bias b) : 0 < cut b ∧ cut b < 1 / 4 := by
  rcases hb with ⟨h₁, h₂⟩
  unfold cut
  constructor <;> linarith

theorem weight_range {b : ℝ} (hb : Bias b) : 0 < weight b ∧ weight b < 1 := by
  have hc := (cut_range hb).2
  have hd : 0 < 4 * (1 - cut b) := by linarith
  unfold weight
  exact ⟨div_pos (by norm_num) hd, (div_lt_one hd).2 (by linarith)⟩

theorem prob_bounds {b : ℝ} (hb : Bias b) (r : ℝ) :
    0 ≤ prHigh b r ∧ prHigh b r ≤ weight b := by
  have hp := (weight_range hb).1.le
  unfold prHigh
  split
  · exact ⟨le_rfl, hp⟩
  · exact ⟨hp, le_rfl⟩

theorem high_mass {b : ℝ} (hb : Bias b) :
    (1 - cut b) * weight b = 3 / 4 := by
  have hc := (cut_range hb).2
  have hd : 4 * (1 - cut b) ≠ 0 := by linarith
  have he : weight b * (4 * (1 - cut b)) = 3 := div_mul_cancel₀ _ hd
  linarith

theorem reportLoss_formula (b t r : ℝ) :
    reportLoss b t r = senderLoss b t b + prHigh b r * (4 * cut b * (cut b - t)) := by
  unfold reportLoss binaryLoss senderLoss high cut
  ring

/-- Truthful reporting against obedience, even allowing reports outside
of the state interval. -/
theorem truthful_binary {b : ℝ} (hb : Bias b) (t r : ℝ) :
    reportLoss b t t ≤ reportLoss b t r := by
  rw [reportLoss_formula, reportLoss_formula]
  have hp := prob_bounds hb r
  have hc : 0 ≤ 4 * cut b := by linarith [(cut_range hb).1]
  by_cases ht : t < cut b
  · have hz := mul_nonneg hp.1 (mul_nonneg hc (sub_nonneg.mpr ht.le))
    have he : prHigh b t = 0 := by simp [prHigh, ht]
    rw [he, zero_mul, add_zero]
    exact le_add_of_nonneg_right hz
  · have hz := mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (le_of_not_gt ht))
    have he : prHigh b t = weight b := by simp [prHigh, ht]
    rw [he]
    linarith [mul_le_mul_of_nonpos_right hp.2 hz]

/-- Polynomial for the unnormalized uniform quadratic loss on a cell. -/
def cellCost (l u a : ℝ) : ℝ :=
  (u - l) * (a ^ 2 - a * (l + u) + (l ^ 2 + l * u + u ^ 2) / 3)

/-- Polynomial cost for ideal point `t + s` and responses `y,z` to the
low and high recommendations respectively. -/
def binaryCost (b s y z : ℝ) : ℝ :=
  cellCost 0 (cut b) (y - s) +
  binaryLoss (weight b) (cellCost (cut b) 1 (y - s)) (cellCost (cut b) 1 (z - s))

/-- Completing the two squares gives the best-response losses and the
cost of changing either response. -/
theorem binaryCost_decomposition {b : ℝ} (hb : Bias b) (s y z : ℝ) :
    binaryCost b s y z = b * (1 - b) / 3 +
      (y - s - b) ^ 2 / 4 + 3 / 4 * (z - s - high b) ^ 2 := by
  calc
    binaryCost b s y z = cellCost 0 1 (y - s) +
        ((1 - cut b) * weight b) *
          ((z - s - (y - s)) * (z - s + (y - s) - (cut b + 1))) := by
      unfold binaryCost binaryLoss cellCost
      ring
    _ = _ := by
      rw [high_mass hb]
      unfold cellCost high cut
      ring

theorem binaryCost_obedience {b : ℝ} (hb : Bias b) (y z : ℝ) :
    binaryCost b 0 b (high b) ≤ binaryCost b 0 y z := by
  rw [binaryCost_decomposition hb, binaryCost_decomposition hb]
  linarith [sq_nonneg (y - 0 - b), sq_nonneg (z - 0 - high b)]

theorem binaryCost_payoffs {b : ℝ} (hb : Bias b) :
    binaryCost b 0 b (high b) = b * (1 - b) / 3 ∧
    binaryCost b b b (high b) = b * (1 - b) / 3 + b ^ 2 := by
  constructor <;> rw [binaryCost_decomposition hb] <;> ring

end BinaryMediation



/-- A sequence of feasible plans approaching the best score at zero
provides a supporting line even when that supremum is not attained. -/
theorem support_of_approximate_plans {b d t m q : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hplan : ∀ ε : ℝ, 0 < ε → ∃ p r : ℝ, p ^ 2 ≤ r ∧
      b ^ 2 - d ^ 2 - ε ≤ senderScore b 0 p r ∧
      senderScore b t p r ≤ senderScore b t m q) :
    b ^ 2 - d ^ 2 + 2 * t * (b - d) ≤ senderScore b t m q := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hden : 0 < 1 + 2 * t := by linarith
  let u := min (ε / (1 + 2 * t)) 1
  have hu : 0 < u := lt_min (div_pos hε hden) (by norm_num)
  have hu₁ : u ≤ 1 := min_le_right _ _
  have hu₂ : u * (1 + 2 * t) ≤ ε :=
    (le_div_iff₀ hden).mp (min_le_left _ _)
  obtain ⟨p, r, hv, hzero, hic⟩ := hplan (u ^ 2) (sq_pos_of_pos hu)
  unfold senderScore at hzero hic ⊢
  have hs : (p - b) ^ 2 ≤ (d + u) ^ 2 := by
    linarith [mul_nonneg hd hu.le]
  have hp : b - d - u ≤ p := by
    by_contra h
    have h₁ : 0 < b - d - u - p := by linarith
    have h₂ : 0 < b + d + u - p := by linarith
    linarith [mul_pos h₁ h₂]
  have hu₃ := mul_le_mul_of_nonneg_left hu₁ hu.le
  linarith [mul_le_mul_of_nonneg_left hp ht]

section UniformIntegration

/-- Finite volume on a bounded half-open interval. -/
theorem finite_ico (l u : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ico l u)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Ico]
  exact ENNReal.ofReal_lt_top

theorem integrable_ico_cont {f : ℝ → ℝ} (hf : Continuous f) (l u : ℝ) :
    Integrable f (volume.restrict (Set.Ico l u)) := by
  letI := finite_ico l u
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := l) (b := u)).exists_bound_of_continuousOn
    hf.continuousOn
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
  exact hC t ⟨ht.1, ht.2.le⟩

theorem ico_measure_split {l v u : ℝ} (hl : l ≤ v) (hu : v ≤ u) :
    volume.restrict (Set.Ico l u) =
      volume.restrict (Set.Ico l v) + volume.restrict (Set.Ico v u) := by
  have hd : Disjoint (Set.Ico l v) (Set.Ico v u) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    exact (not_lt_of_ge ht'.1) ht.2
  have hs : Set.Ico l v ∪ Set.Ico v u = Set.Ico l u := by
    ext t
    constructor
    · rintro (h | h)
      · exact ⟨h.1, lt_of_lt_of_le h.2 hu⟩
      · exact ⟨hl.trans h.1, h.2⟩
    · intro h
      rcases lt_or_ge t v with ht | ht
      · exact Or.inl ⟨h.1, ht⟩
      · exact Or.inr ⟨ht, h.2⟩
  rw [← hs, Measure.restrict_union hd measurableSet_Ico]

theorem prior_ico : prior = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  unfold prior
  apply Measure.restrict_congr_set
  apply ae_iff.mpr
  refine measure_mono_null ?_ (measure_singleton (1 : ℝ))
  intro t ht
  change t = 1
  by_contra hne
  apply ht
  exact ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 hne⟩,
    fun h => ⟨h.1, h.2.le⟩⟩

theorem integral_ico_const {l u : ℝ} (h : l ≤ u) (c : ℝ) :
    (∫ _t in Set.Ico l u, c) = (u - l) * c := by
  rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

def cellAverage (l u a : ℝ) : ℝ :=
  a ^ 2 - a * (l + u) + (l ^ 2 + l * u + u ^ 2) / 3

def quadraticBound (L U a : ℝ) : ℝ :=
  2 * |a| + 2 * (|L| + |U|) + (U - L)

/-- A uniform local error bound for the polynomial quadrature rule. -/
theorem quadratic_local_error {L U l u t : ℝ} (a : ℝ)
    (hL : L ≤ l) (hl : l ≤ t) (hu : t ≤ u) (hU : u ≤ U) :
    |(a - t) ^ 2 - cellAverage l u a| ≤ (u - l) * quadraticBound L U a := by
  have h₁ : |(l + u) / 2 - t| ≤ u - l := by
    rw [abs_le]
    constructor <;> linarith
  have h₂ : |2 * a - t - (l + u) / 2| ≤ 2 * |a| + 2 * (|L| + |U|) := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self a, neg_le_abs a, le_abs_self U,
      neg_le_abs L, abs_nonneg L, abs_nonneg U]
  have h₃ : |((l + u) / 2 - t) * (2 * a - t - (l + u) / 2)| ≤
      (u - l) * (2 * |a| + 2 * (|L| + |U|)) := by
    rw [abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (by linarith)
  have h₄ := mul_le_mul_of_nonneg_left (show u - l ≤ U - L by linarith)
    (show 0 ≤ u - l by linarith)
  unfold cellAverage quadraticBound
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h₃).1, (abs_le.mp h₃).2, sq_nonneg (u - l)]

/-- The polynomial cell cost is the Lebesgue integral of squared error.
Dyadic subdivision reduces the error bound to zero, without calculus. -/
theorem integral_cellCost (L U a : ℝ) (hLU : L ≤ U) :
    (∫ t in Set.Ico L U, (a - t) ^ 2) = cellCost L U a := by
  have hc : Continuous (fun t : ℝ => (a - t) ^ 2) :=
    (continuous_const.sub continuous_id').pow 2
  let E : ℝ → ℝ → ℝ := fun l u =>
    (∫ t in Set.Ico l u, (a - t) ^ 2) - cellCost l u a
  let K := quadraticBound L U a
  have hdyad : ∀ n : ℕ, ∀ l u : ℝ, L ≤ l → l ≤ u → u ≤ U →
      |E l u| * (2 : ℝ) ^ n ≤ (u - l) ^ 2 * K := by
    intro n
    induction n with
    | zero =>
      intro l u hL hlu hU
      letI := finite_ico l u
      have hi := integrable_ico_cont hc l u
      have hlo : (∫ _t in Set.Ico l u, cellAverage l u a - (u - l) * K) ≤
          ∫ t in Set.Ico l u, (a - t) ^ 2 := by
        apply integral_mono_ae (integrable_const _) hi
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
        have h := (abs_le.mp (quadratic_local_error a hL ht.1 ht.2.le hU)).1
        dsimp [K]
        linarith
      have hhi : (∫ t in Set.Ico l u, (a - t) ^ 2) ≤
          ∫ _t in Set.Ico l u, cellAverage l u a + (u - l) * K := by
        apply integral_mono_ae hi (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
        have h := (abs_le.mp (quadratic_local_error a hL ht.1 ht.2.le hU)).2
        dsimp [K]
        linarith
      rw [integral_ico_const hlu] at hlo hhi
      rw [pow_zero, mul_one, abs_le]
      unfold cellAverage at hlo hhi
      dsimp [E, cellCost]
      constructor <;> linarith
    | succ n ih =>
      intro l u hL hlu hU
      let v := (l + u) / 2
      have hlv : l ≤ v := by dsimp [v]; linarith
      have hvu : v ≤ u := by dsimp [v]; linarith
      have he : E l u = E l v + E v u := by
        dsimp [E]
        rw [ico_measure_split hlv hvu,
          integral_add_measure (integrable_ico_cont hc l v) (integrable_ico_cont hc v u)]
        unfold cellCost
        ring
      have h₁ := ih l v hL hlv (hvu.trans hU)
      have h₂ := ih v u (hL.trans hlv) hvu hU
      have h₃ := mul_le_mul_of_nonneg_right (abs_add_le (E l v) (E v u))
        (show (0 : ℝ) ≤ 2 ^ n by positivity)
      rw [he, pow_succ]
      dsimp [v] at h₁ h₂ h₃ ⊢
      linarith
  by_contra hne
  have hp : 0 < |E L U| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((U - L) ^ 2 * K / |E L U|)
    (show (1 : ℝ) < 2 by norm_num)
  exact (not_lt_of_ge (hdyad n L U le_rfl hLU le_rfl)) ((div_lt_iff₀' hp).mp hn)

/-- Integrate a rule that switches between two continuous costs at a
public cutoff, assigning the cutoff itself to the upper cell. -/
theorem prior_split {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    {F G H : ℝ → ℝ} (hg : Continuous G) (hh : Continuous H)
    (hfg : Set.EqOn F G (Set.Ico 0 c))
    (hfh : Set.EqOn F H (Set.Ico c 1)) :
    (∫ t, F t ∂prior) = (∫ t in Set.Ico 0 c, G t) + (∫ t in Set.Ico c 1, H t) := by
  have efg : F =ᵐ[volume.restrict (Set.Ico 0 c)] G := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
    exact hfg ht
  have efh : F =ᵐ[volume.restrict (Set.Ico c 1)] H := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
    exact hfh ht
  have ifg := (integrable_ico_cont hg 0 c).congr efg.symm
  have ifh := (integrable_ico_cont hh c 1).congr efh.symm
  rw [prior_ico, ico_measure_split hc hc', integral_add_measure ifg ifh,
    integral_congr_ae efg, integral_congr_ae efh]

/-- Expected loss conditional on the true state, under truthful reporting
and responses `y,z`. The bias of the player being evaluated is `s`. -/
def truthfulStage (b s y z t : ℝ) : ℝ :=
  binaryLoss (prHigh b t) ((y - s - t) ^ 2) ((z - s - t) ^ 2)

theorem integral_binaryCost {b : ℝ} (hb : Bias b) (s y z : ℝ) :
    (∫ t, truthfulStage b s y z t ∂prior) = binaryCost b s y z := by
  have hc := cut_range hb
  have hl : Continuous (fun t : ℝ => (y - s - t) ^ 2) :=
    (continuous_const.sub continuous_id').pow 2
  have hu : Continuous (fun t : ℝ => (z - s - t) ^ 2) :=
    (continuous_const.sub continuous_id').pow 2
  have h₁ : Continuous (fun t : ℝ => (1 - weight b) * (y - s - t) ^ 2) :=
    continuous_const.mul hl
  have h₂ : Continuous (fun t : ℝ => weight b * (z - s - t) ^ 2) :=
    continuous_const.mul hu
  have hlow : Set.EqOn (truthfulStage b s y z)
      (fun t => (y - s - t) ^ 2) (Set.Ico 0 (cut b)) := by
    intro t ht
    simp [truthfulStage, binaryLoss, prHigh, ht.2]
  have hhigh : Set.EqOn (truthfulStage b s y z)
      (fun t => (1 - weight b) * (y - s - t) ^ 2 +
        weight b * (z - s - t) ^ 2) (Set.Ico (cut b) 1) := by
    intro t ht
    simp [truthfulStage, binaryLoss, prHigh, not_lt.mpr ht.1]
  have hc' : cut b ≤ 1 := by linarith [hc.2]
  rw [prior_split hc.1.le hc' hl (h₁.add h₂) hlow hhigh]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_ico_cont h₁ (cut b) 1) (integrable_ico_cont h₂ (cut b) 1),
    integral_const_mul, integral_const_mul,
    integral_cellCost 0 (cut b) (y - s) hc.1.le,
    integral_cellCost (cut b) 1 (y - s) hc',
    integral_cellCost (cut b) 1 (z - s) hc']
  rfl

/-- Obedience minimizes the receiver's actual expected loss over every
pair of real-valued responses to the two recommendations. -/
theorem mediated_obedience {b : ℝ} (hb : Bias b) (y z : ℝ) :
    (∫ t, binaryLoss (prHigh b t) (receiverLoss t b)
        (receiverLoss t (high b)) ∂prior) ≤
      ∫ t, binaryLoss (prHigh b t) (receiverLoss t y) (receiverLoss t z) ∂prior := by
  have h : (∫ t, truthfulStage b 0 b (high b) t ∂prior) ≤
      ∫ t, truthfulStage b 0 y z t ∂prior := by
    rw [integral_binaryCost hb, integral_binaryCost hb]
    exact binaryCost_obedience hb y z
  simpa [truthfulStage, receiverLoss] using h

theorem mediated_losses {b : ℝ} (hb : Bias b) :
    (∫ t, binaryLoss (prHigh b t) (receiverLoss t b)
        (receiverLoss t (high b)) ∂prior) = b * (1 - b) / 3 ∧
    (∫ t, reportLoss b t t ∂prior) = b * (1 - b) / 3 + b ^ 2 := by
  constructor
  · have h := (integral_binaryCost hb 0 b (high b)).trans (binaryCost_payoffs hb).1
    simpa [truthfulStage, receiverLoss] using h
  · have he : (fun t => reportLoss b t t) = truthfulStage b b b (high b) := by
      funext t
      unfold reportLoss truthfulStage binaryLoss senderLoss
      ring
    rw [he, integral_binaryCost hb]
    exact (binaryCost_payoffs hb).2

end UniformIntegration

end FE188



namespace FE188

/-! A supporting slope is expressed in units of mean action. The actual
slope of the sender's value function is twice this number. -/
structure SlopeAt (U : ℝ → ℝ) (t p : ℝ) : Prop where
  nonneg : 0 ≤ p
  le_one : p ≤ 1
  lower : ∀ s : ℝ, U t + 2 * (s - t) * p ≤ U s

theorem SlopeAt.ordered {U : ℝ → ℝ} {s t p q : ℝ}
    (hp : SlopeAt U s p) (hq : SlopeAt U t q) (hst : s < t) : p ≤ q := by
  by_contra hn
  have h := mul_pos (sub_pos.mpr hst) (sub_pos.mpr (lt_of_not_ge hn))
  linarith only [h, hp.lower t, hq.lower s]

theorem ae_ne_real (s : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ s := by
  apply ae_iff.mpr
  simp only [ne_eq, not_not]
  exact measure_singleton s

/-- A rational strictly between two supporting slopes can witness
nonuniqueness at only one type. Thus the exceptional set is null. -/
theorem slope_unique_ae (U : ℝ → ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ p q : ℝ,
      SlopeAt U t p → SlopeAt U t q → p = q := by
  let C : ℚ → ℝ → Prop := fun r t => ∃ p q : ℝ,
    SlopeAt U t p ∧ SlopeAt U t q ∧ p < (r : ℝ) ∧ (r : ℝ) < q
  have hc : ∀ r : ℚ, ∀ᵐ t ∂(volume : Measure ℝ), ¬ C r t := by
    intro r
    by_cases h : ∃ s, C r s
    · obtain ⟨s, p, q, hp, hq, hpr, hrq⟩ := h
      filter_upwards [ae_ne_real s] with t ht
      rintro ⟨v, w, hv, hw, hvr, hrw⟩
      rcases lt_or_gt_of_ne ht with hts | hst
      · linarith [hw.ordered hp hts]
      · linarith [hq.ordered hv hst]
    · exact Filter.Eventually.of_forall (fun t ht => h ⟨t, ht⟩)
  have hfull : ∀ᵐ t ∂(volume : Measure ℝ), ∀ r : ℚ, ¬ C r t :=
    ae_all_iff.mpr hc
  filter_upwards [hfull] with t ht
  intro p q hp hq
  rcases lt_trichotomy p q with h | h | h
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h
    exact (ht r ⟨p, q, hp, hq, hr, hr'⟩).elim
  · exact h
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h
    exact (ht r ⟨q, p, hq, hp, hr, hr'⟩).elim

/-- A common menu of first and second action moments. These moment
restrictions hold for lotteries supported by the unit interval. -/
structure MomentMenu where
  plans : Set (ℝ × ℝ)
  available : plans.Nonempty
  valid : ∀ a ∈ plans, 0 ≤ a.1 ∧ a.1 ≤ 1 ∧ a.1 ^ 2 ≤ a.2

namespace MomentMenu

variable (M : MomentMenu)

def scores (b t : ℝ) : Set ℝ :=
  (fun a : ℝ × ℝ => senderScore b t a.1 a.2) '' M.plans

def value (b t : ℝ) : ℝ := sSup (M.scores b t)

def Best (b t p q : ℝ) : Prop :=
  (p, q) ∈ M.plans ∧ ∀ a ∈ M.plans,
    senderScore b t a.1 a.2 ≤ senderScore b t p q

theorem score_bound (b t : ℝ) {a : ℝ × ℝ} (ha : a ∈ M.plans) :
    senderScore b t a.1 a.2 ≤ (t + b) ^ 2 := by
  unfold senderScore
  linarith [(M.valid a ha).2.2, sq_nonneg (a.1 - (t + b))]

theorem bounded (b t : ℝ) : BddAbove (M.scores b t) := by
  refine ⟨(t + b) ^ 2, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact M.score_bound b t ha

theorem dominates (b t : ℝ) {a : ℝ × ℝ} (ha : a ∈ M.plans) :
    senderScore b t a.1 a.2 ≤ M.value b t := by
  exact le_csSup (M.bounded b t) ⟨a, ha, rfl⟩

theorem value_le (b t : ℝ) {c : ℝ}
    (hc : ∀ a ∈ M.plans, senderScore b t a.1 a.2 ≤ c) : M.value b t ≤ c := by
  unfold value scores
  refine csSup_le (M.available.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact hc a ha

theorem ideal_bound (b t : ℝ) : M.value b t ≤ (t + b) ^ 2 := by
  exact M.value_le b t (fun _ ha => M.score_bound b t ha)

theorem increments (b : ℝ) {s t : ℝ} (hst : s ≤ t) :
    M.value b s ≤ M.value b t ∧ M.value b t ≤ M.value b s + 2 * (t - s) := by
  constructor
  · apply M.value_le
    intro a ha
    have h := M.dominates b t ha
    unfold senderScore at h ⊢
    linarith [mul_nonneg (sub_nonneg.mpr hst) (M.valid a ha).1]
  · apply M.value_le
    intro a ha
    have h := M.dominates b s ha
    unfold senderScore at h ⊢
    linarith [mul_le_mul_of_nonneg_left (M.valid a ha).2.1 (sub_nonneg.mpr hst)]

/-- Convexity follows by comparing each individual affine score to the
supremum at the two endpoints. -/
theorem chord (b : ℝ) {l t u : ℝ} (hl : l < t) (hu : t < u) :
    (u - t) * (M.value b t - M.value b l) ≤
      (t - l) * (M.value b u - M.value b t) := by
  have hd : 0 < u - l := sub_pos.mpr (hl.trans hu)
  have h : M.value b t ≤
      ((u - t) * M.value b l + (t - l) * M.value b u) / (u - l) := by
    apply M.value_le
    intro a ha
    apply (le_div_iff₀ hd).2
    have h₁ := mul_le_mul_of_nonneg_left (M.dominates b l ha) (sub_nonneg.mpr hu.le)
    have h₂ := mul_le_mul_of_nonneg_left (M.dominates b u ha) (sub_nonneg.mpr hl.le)
    unfold senderScore at h₁ h₂ ⊢
    linarith only [h₁, h₂]
  linarith only [(le_div_iff₀ hd).mp h]

/-- The supremum of left secant slopes supports the envelope everywhere,
including types at which the menu has no maximizer. -/
theorem has_slope (b t : ℝ) : ∃ p, SlopeAt (M.value b) t p := by
  let R : Set ℝ := {p | ∃ s : ℝ, s < t ∧
    p = (M.value b t - M.value b s) / (2 * (t - s))}
  have hmem (s : ℝ) (hs : s < t) :
      (M.value b t - M.value b s) / (2 * (t - s)) ∈ R := ⟨s, hs, rfl⟩
  have hs₀ : t - 1 < t := by linarith
  have hz := hmem (t - 1) hs₀
  have hne : R.Nonempty := ⟨_, hz⟩
  have hbound : ∀ p ∈ R, p ≤ 1 := by
    rintro p ⟨s, hs, rfl⟩
    apply (div_le_iff₀ (show 0 < 2 * (t - s) by linarith)).2
    linarith [(M.increments b hs.le).2]
  have hbd : BddAbove R := ⟨1, fun _ hp => hbound _ hp⟩
  refine ⟨sSup R, ⟨?_, csSup_le hne hbound, ?_⟩⟩
  · have hnn := div_nonneg (sub_nonneg.mpr (M.increments b hs₀.le).1)
      (show 0 ≤ 2 * (t - (t - 1)) by linarith)
    exact hnn.trans (le_csSup hbd hz)
  · intro s
    rcases lt_trichotomy s t with hs | hs | hs
    · have h := (div_le_iff₀ (show 0 < 2 * (t - s) by linarith)).mp
        (le_csSup hbd (hmem s hs))
      linarith
    · subst s
      simp
    · have h : sSup R ≤ (M.value b s - M.value b t) / (2 * (s - t)) := by
        apply csSup_le hne
        rintro p ⟨l, hl, rfl⟩
        apply (div_le_div_iff₀ (show 0 < 2 * (t - l) by linarith)
          (show 0 < 2 * (s - t) by linarith)).2
        linarith only [M.chord b hl hs]
      linarith [(le_div_iff₀ (show 0 < 2 * (s - t) by linarith)).mp h]

theorem at_best {b t p q : ℝ} (h : M.Best b t p q) :
    M.value b t = senderScore b t p q ∧ SlopeAt (M.value b) t p := by
  have he : M.value b t = senderScore b t p q :=
    le_antisymm (M.value_le b t h.2) (M.dominates b t h.1)
  have hv := M.valid (p, q) h.1
  refine ⟨he, ⟨hv.1, hv.2.1, ?_⟩⟩
  intro s
  have hs : senderScore b s p q ≤ M.value b s := M.dominates b s h.1
  rw [he]
  unfold senderScore at hs ⊢
  linarith

/-- All optimal plans give the same mean action for almost every root
type, even if the menu is uncountable. -/
theorem best_mean_unique (b : ℝ) :
    ∀ᵐ t ∂prior, ∀ p q p' q' : ℝ,
      M.Best b t p q → M.Best b t p' q' → p = p' := by
  unfold prior
  apply ae_restrict_of_ae
  filter_upwards [slope_unique_ae (M.value b)] with t ht
  intro p q p' q' h h'
  exact ht p p' (M.at_best h).2 (M.at_best h').2

end MomentMenu

section EnvelopeIntegration

/-- A local bound for integration by parts of a convex envelope. Its
error depends on the increase of supporting slopes across the cell. -/
theorem envelope_cell {U F : ℝ → ℝ} {l u p q : ℝ}
    (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1)
    (hp : SlopeAt U l p) (hq : SlopeAt U u q)
    (hi : Integrable F (volume.restrict (Set.Ico l u)))
    (hg : ∀ᵐ t ∂(volume.restrict (Set.Ico l u)),
      ∃ r, SlopeAt U t r ∧ F t = U t - 2 * (1 - t) * r) :
    |(∫ t in Set.Ico l u, F t) - ((1 - l) * U l - (1 - u) * U u)| ≤
      2 * (u - l) * ((u - l) + (q - p)) := by
  letI := finite_ico l u
  have hpq := hp.ordered hq hlu
  have hb : ∀ᵐ t ∂(volume.restrict (Set.Ico l u)),
      U l - 2 * (1 - l) * q ≤ F t ∧ F t ≤ U u - 2 * (1 - u) * p := by
    filter_upwards [hg, ae_restrict_mem (μ := volume) measurableSet_Ico,
      ae_restrict_of_ae (s := Set.Ico l u) (ae_ne_real l)] with t h ht hn
    obtain ⟨r, hr, hF⟩ := h
    have hpr := hp.ordered hr (lt_of_le_of_ne ht.1 (Ne.symm hn))
    have hrq := hr.ordered hq ht.2
    have hlt := sub_nonneg.mpr ht.1
    have htu := sub_nonneg.mpr ht.2.le
    have hut := sub_nonneg.mpr (ht.2.le.trans hu)
    have hUt : U l ≤ U t := by linarith [hp.lower t, mul_nonneg hlt hp.nonneg]
    have hUu : U t ≤ U u := by linarith [hr.lower u, mul_nonneg htu hr.nonneg]
    have hlow := mul_le_mul (show 1 - t ≤ 1 - l by linarith) hrq
      hr.nonneg (show 0 ≤ 1 - l by linarith)
    have hhigh := mul_le_mul (show 1 - u ≤ 1 - t by linarith) hpr hp.nonneg hut
    constructor <;> linarith only [hF, hUt, hUu, hlow, hhigh]
  have hL : (∫ _t in Set.Ico l u, U l - 2 * (1 - l) * q) ≤
      ∫ t in Set.Ico l u, F t :=
    integral_mono_ae (integrable_const _) hi (hb.mono fun _ h => h.1)
  have hH : (∫ t in Set.Ico l u, F t) ≤
      ∫ _t in Set.Ico l u, U u - 2 * (1 - u) * p :=
    integral_mono_ae hi (integrable_const _) (hb.mono fun _ h => h.2)
  rw [integral_ico_const hlu.le] at hL hH
  have hleft := mul_le_mul_of_nonneg_left (hp.lower u) (sub_nonneg.mpr hu)
  have hright := mul_le_mul_of_nonneg_left (hq.lower l)
    (sub_nonneg.mpr (hlu.le.trans hu))
  have h₁ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlu.le) hl) (sub_nonneg.mpr hpq)
  have h₂ := mul_le_mul_of_nonneg_left hp.le_one (sq_nonneg (u - l))
  rw [abs_le]
  constructor
  · linarith only [hL, hleft, h₁, h₂]
  · linarith only [hH, hright, h₁, h₂]

/-- Dyadic subdivision proves the envelope integral identity. Only an
almost-everywhere selection of slopes is needed for the integrand. -/
theorem integrate_envelope {U F : ℝ → ℝ}
    (hs : ∀ t : ℝ, ∃ p, SlopeAt U t p)
    (hi : Integrable F prior)
    (hg : ∀ᵐ t ∂prior, ∃ r, SlopeAt U t r ∧ F t = U t - 2 * (1 - t) * r) :
    (∫ t, F t ∂prior) = U 0 := by
  rw [prior_ico] at hi hg ⊢
  let E : ℝ → ℝ → ℝ := fun l u => (∫ t in Set.Ico l u, F t) -
    ((1 - l) * U l - (1 - u) * U u)
  have hm {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1) :
      volume.restrict (Set.Ico l u) ≤ volume.restrict (Set.Ico (0 : ℝ) 1) := by
    apply Measure.restrict_mono _ le_rfl
    intro t ht
    exact ⟨hl.trans ht.1, lt_of_lt_of_le ht.2 hu⟩
  have hdyad : ∀ n : ℕ, ∀ l u p q : ℝ, 0 ≤ l → l < u → u ≤ 1 →
      SlopeAt U l p → SlopeAt U u q →
      |E l u| * (2 : ℝ) ^ n ≤ 2 * (u - l) * ((u - l) + (q - p)) := by
    intro n
    induction n with
    | zero =>
      intro l u p q hl hlu hu hp hq
      rw [pow_zero, mul_one]
      exact envelope_cell hl hlu hu hp hq (hi.mono_measure (hm hl hu))
        (hg.filter_mono (ae_mono (hm hl hu)))
    | succ n ih =>
      intro l u p q hl hlu hu hp hq
      let v := (l + u) / 2
      have hlv : l < v := by dsimp [v]; linarith
      have hvu : v < u := by dsimp [v]; linarith
      obtain ⟨r, hr⟩ := hs v
      have he : E l u = E l v + E v u := by
        dsimp [E]
        rw [ico_measure_split hlv.le hvu.le,
          integral_add_measure (hi.mono_measure (hm hl (hvu.le.trans hu)))
            (hi.mono_measure (hm (hl.trans hlv.le) hu))]
        ring
      have h₁ := ih l v p r hl hlv (hvu.le.trans hu) hp hr
      have h₂ := ih v u r q (hl.trans hlv.le) hvu hu hr hq
      have h₃ := mul_le_mul_of_nonneg_right (abs_add_le (E l v) (E v u))
        (show (0 : ℝ) ≤ 2 ^ n by positivity)
      rw [he, pow_succ]
      dsimp [v] at h₁ h₂ h₃ ⊢
      linarith only [h₁, h₂, h₃]
  obtain ⟨p, hp⟩ := hs 0
  obtain ⟨q, hq⟩ := hs 1
  have hE : E 0 1 = 0 := by
    by_contra hn
    have ha := abs_pos.mpr hn
    obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt
      (2 * ((1 : ℝ) - 0) * ((1 - 0) + (q - p)) / |E 0 1|)
      (show (1 : ℝ) < 2 by norm_num)
    exact (not_lt_of_ge (hdyad n 0 1 p q le_rfl zero_lt_one le_rfl hp hq))
      ((div_lt_iff₀' ha).mp hn')
  have hx : (∫ t in Set.Ico (0 : ℝ) 1, F t) - U 0 = 0 := by
    simpa [E] using hE
  exact sub_eq_zero.mp hx

/-- Integrated sender incentive identity before imposing receiver
calibration. -/
theorem MomentMenu.moment_identity (M : MomentMenu) {b : ℝ} {m q : ℝ → ℝ}
    (hic : ∀ᵐ t ∂prior, M.Best b t (m t) (q t))
    (im : Integrable m prior) (iq : Integrable q prior)
    (itm : Integrable (fun t => t * m t) prior) :
    4 * (∫ t, t * m t ∂prior) + (2 * b - 2) * (∫ t, m t ∂prior) -
      (∫ t, q t ∂prior) = M.value b 0 := by
  let F : ℝ → ℝ := fun t => 4 * (t * m t) + (2 * b - 2) * m t - q t
  have i₁ : Integrable (fun t => 4 * (t * m t)) prior := itm.const_mul 4
  have i₂ : Integrable (fun t => (2 * b - 2) * m t) prior := im.const_mul _
  have i₃ : Integrable (fun t => 4 * (t * m t) + (2 * b - 2) * m t) prior :=
    i₁.add i₂
  have iF : Integrable F prior := i₃.sub iq
  have hF : ∀ᵐ t ∂prior, ∃ r, SlopeAt (M.value b) t r ∧
      F t = M.value b t - 2 * (1 - t) * r := by
    filter_upwards [hic] with t ht
    obtain ⟨he, hs⟩ := M.at_best ht
    refine ⟨m t, hs, ?_⟩
    rw [he]
    dsimp [F, senderScore]
    ring
  have he := integrate_envelope (M.has_slope b) iF hF
  dsimp [F] at he
  rw [integral_sub i₃ iq, integral_add i₁ i₂, integral_const_mul,
    integral_const_mul] at he
  exact he

theorem prior_second_moment : (∫ t, t ^ 2 ∂prior) = (1 : ℝ) / 3 := by
  rw [prior_ico]
  calc
    _ = ∫ t in Set.Ico (0 : ℝ) 1, ((0 : ℝ) - t) ^ 2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by ring)
    _ = _ := by
      rw [integral_cellCost 0 1 0 zero_le_one]
      norm_num [cellCost]

/-- Receiver expected loss given the state and the first two moments of
the action lottery. -/
def receiverInterim (t p q : ℝ) : ℝ := q - 2 * (t * p) + t ^ 2

theorem MomentMenu.loss_identity (M : MomentMenu) {b : ℝ} {m q : ℝ → ℝ}
    (hic : ∀ᵐ t ∂prior, M.Best b t (m t) (q t))
    (im : Integrable m prior) (iq : Integrable q prior)
    (itm : Integrable (fun t => t * m t) prior)
    (hmean : (∫ t, m t ∂prior) = 1 / 2)
    (hcal : (∫ t, t * m t ∂prior) = (∫ t, q t ∂prior)) :
    (∫ t, receiverInterim t (m t) (q t) ∂prior) =
      (b * (1 - b) + (b ^ 2 - M.value b 0)) / 3 := by
  have he := M.moment_identity hic im iq itm
  rw [hmean, hcal] at he
  have i₂ : Integrable (fun t => 2 * (t * m t)) prior := itm.const_mul 2
  have i₃ : Integrable (fun t : ℝ => t ^ 2) prior := by
    rw [prior_ico]
    exact integrable_ico_cont (continuous_id'.pow 2) 0 1
  have i₄ : Integrable (fun t => q t - 2 * (t * m t)) prior := iq.sub i₂
  unfold receiverInterim
  rw [integral_add i₄ i₃, integral_sub iq i₂, integral_const_mul,
    prior_second_moment, hcal]
  linarith

theorem MomentMenu.loss_lower_bound (M : MomentMenu) {b : ℝ} {m q : ℝ → ℝ}
    (hic : ∀ᵐ t ∂prior, M.Best b t (m t) (q t))
    (im : Integrable m prior) (iq : Integrable q prior)
    (itm : Integrable (fun t => t * m t) prior)
    (hmean : (∫ t, m t ∂prior) = 1 / 2)
    (hcal : (∫ t, t * m t ∂prior) = (∫ t, q t ∂prior)) :
    b * (1 - b) / 3 ≤ ∫ t, receiverInterim t (m t) (q t) ∂prior := by
  rw [M.loss_identity hic im iq itm hmean hcal]
  have hb := M.ideal_bound b 0
  linarith

end EnvelopeIntegration

end FE188


namespace FE188

section PriorFacts

instance priorFinite : IsFiniteMeasure prior := by
  rw [prior_ico]
  exact finite_ico _ _

theorem prior_unit : ∀ᵐ t ∂prior, 0 ≤ t ∧ t < 1 := by
  rw [prior_ico]
  exact ae_restrict_mem (μ := volume) measurableSet_Ico

theorem ico_le_prior {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1) :
    volume.restrict (Set.Ico l u) ≤ prior := by
  rw [prior_ico]
  apply Measure.restrict_mono _ le_rfl
  intro t ht
  exact ⟨hl.trans ht.1, lt_of_lt_of_le ht.2 hu⟩

/-- A full-measure condition can be imposed at some type strictly inside
any nondegenerate subinterval of the state space. -/
theorem prior_witness {P : ℝ → Prop} {l u : ℝ}
    (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1) (hp : ∀ᵐ t ∂prior, P t) :
    ∃ t : ℝ, l < t ∧ t < u ∧ P t := by
  have h : ∀ᵐ t ∂(volume.restrict (Set.Ico l u)), l < t ∧ t < u ∧ P t := by
    filter_upwards [hp.filter_mono (ae_mono (ico_le_prior hl hu)),
      ae_restrict_mem (μ := volume) measurableSet_Ico,
      ae_restrict_of_ae (s := Set.Ico l u) (ae_ne_real l)] with t ht hm hn
    exact ⟨lt_of_le_of_ne hm.1 (Ne.symm hn), hm.2, ht⟩
  have hpos : 0 < (volume.restrict (Set.Ico l u)) Set.univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)
  by_contra hn
  apply ne_of_gt hpos
  refine measure_mono_null ?_ (ae_iff.mp h)
  intro t _ ht
  exact hn ⟨t, ht⟩

theorem integrable_prior_id : Integrable (fun t : ℝ => t) prior := by
  rw [prior_ico]
  exact integrable_ico_cont continuous_id' 0 1

theorem integral_ico_id {l u : ℝ} (h : l ≤ u) :
    (∫ t in Set.Ico l u, t) = (u - l) * ((u + l) / 2) := by
  letI := finite_ico l u
  have i₀ : Integrable (fun t : ℝ => ((0 : ℝ) - t) ^ 2)
      (volume.restrict (Set.Ico l u)) :=
    integrable_ico_cont ((continuous_const.sub continuous_id').pow 2) l u
  have i₁ : Integrable (fun t : ℝ => ((0 : ℝ) - t) ^ 2 + 1)
      (volume.restrict (Set.Ico l u)) := i₀.add (integrable_const _)
  have i₂ : Integrable (fun t : ℝ => 2 * t) (volume.restrict (Set.Ico l u)) :=
    (integrable_ico_cont continuous_id' l u).const_mul 2
  have he : (∫ t in Set.Ico l u, ((1 : ℝ) - t) ^ 2) =
      ∫ t in Set.Ico l u, ((0 : ℝ) - t) ^ 2 + 1 - 2 * t := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => by ring)
  rw [integral_cellCost l u 1 h, integral_sub i₁ i₂,
    integral_add i₀ (integrable_const _), integral_cellCost l u 0 h,
    integral_ico_const h, integral_const_mul] at he
  unfold cellCost at he
  linarith

theorem prior_first_moment : (∫ t, t ∂prior) = (1 : ℝ) / 2 := by
  rw [prior_ico, integral_ico_id zero_le_one]
  norm_num

theorem integral_ico_line {l u : ℝ} (h : l ≤ u) (d a : ℝ) :
    (∫ t in Set.Ico l u, (t - d) * a) =
      (u - l) * (((u + l) / 2 - d) * a) := by
  letI := finite_ico l u
  have hi : Integrable (fun t : ℝ => t) (volume.restrict (Set.Ico l u)) :=
    integrable_ico_cont continuous_id' l u
  rw [integral_mul_const, integral_sub hi (integrable_const _),
    integral_ico_id h, integral_ico_const h]
  ring

end PriorFacts

section ReceiverResponses

/-- Conditional receiver loss from replacing the action A by k A + c.
Here p and q are the first two moments of A conditional on the state. -/
def affineInterim (k c t p q : ℝ) : ℝ :=
  k ^ 2 * q + 2 * k * (c * p - t * p) + (c - t) ^ 2

theorem affineInterim_action (k c t a : ℝ) :
    affineInterim k c t a (a ^ 2) = receiverLoss t (k * a + c) := by
  unfold affineInterim receiverLoss
  ring

def AffineOptimal (m q : ℝ → ℝ) : Prop :=
  ∀ k c : ℝ, (∫ t, affineInterim 1 0 t (m t) (q t) ∂prior) ≤
    ∫ t, affineInterim k c t (m t) (q t) ∂prior

theorem integral_affine {m q : ℝ → ℝ} (im : Integrable m prior)
    (iq : Integrable q prior) (itm : Integrable (fun t => t * m t) prior)
    (k c : ℝ) :
    (∫ t, affineInterim k c t (m t) (q t) ∂prior) =
      k ^ 2 * (∫ t, q t ∂prior) + 2 * k *
        (c * (∫ t, m t ∂prior) - (∫ t, t * m t ∂prior)) +
        (c ^ 2 - c + 1 / 3) := by
  have i₁ : Integrable (fun t => k ^ 2 * q t) prior := iq.const_mul _
  have i₂ : Integrable (fun t => c * m t - t * m t) prior :=
    (im.const_mul c).sub itm
  have i₃ : Integrable (fun t => 2 * k * (c * m t - t * m t)) prior :=
    i₂.const_mul _
  have i₄ : Integrable (fun t => k ^ 2 * q t + 2 * k * (c * m t - t * m t))
      prior := i₁.add i₃
  have i₅ : Integrable (fun t => (c - t) ^ 2) prior := by
    rw [prior_ico]
    exact integrable_ico_cont ((continuous_const.sub continuous_id').pow 2) 0 1
  have h₅ : (∫ t, (c - t) ^ 2 ∂prior) = c ^ 2 - c + 1 / 3 := by
    rw [prior_ico, integral_cellCost 0 1 c zero_le_one]
    unfold cellCost
    ring
  unfold affineInterim
  rw [integral_add i₄ i₅, integral_add i₁ i₃, integral_const_mul,
    integral_const_mul, integral_sub (im.const_mul c) itm, integral_const_mul, h₅]

/-- First-order necessary condition proved using an explicit deviation. -/
theorem quadratic_necessary {a w : ℝ}
    (h : ∀ d : ℝ, 0 ≤ d ^ 2 * a + 2 * d * w) : w = 0 := by
  by_contra hw
  have hpos : 0 < |a| + 1 := by linarith [abs_nonneg a]
  let d := w / (|a| + 1)
  have hn : d ≠ 0 := div_ne_zero hw hpos.ne'
  have hd : d * (|a| + 1) = w := div_mul_cancel₀ _ hpos.ne'
  have hs := h (-d)
  rw [← hd] at hs
  have hp : 0 < 2 * (|a| + 1) - a := by linarith [le_abs_self a, abs_nonneg a]
  linarith only [hs, mul_pos (sq_pos_of_ne_zero hn) hp]

/-- The two unconditional calibration equations follow just from the
receiver's ability to shift and rescale its own final response. -/
theorem affine_calibration {m q : ℝ → ℝ} (im : Integrable m prior)
    (iq : Integrable q prior) (itm : Integrable (fun t => t * m t) prior)
    (hopt : AffineOptimal m q) :
    (∫ t, m t ∂prior) = 1 / 2 ∧
      (∫ t, t * m t ∂prior) = (∫ t, q t ∂prior) := by
  unfold AffineOptimal at hopt
  simp only [integral_affine im iq itm] at hopt
  have hm : (∫ t, m t ∂prior) - 1 / 2 = 0 := by
    apply quadratic_necessary (a := 1)
    intro d
    linarith only [hopt 1 d]
  have hq : (∫ t, q t ∂prior) - (∫ t, t * m t ∂prior) = 0 := by
    apply quadratic_necessary (a := ∫ t, q t ∂prior)
    intro d
    linarith only [hopt (1 + d) 0]
  exact ⟨sub_eq_zero.mp hm, (sub_eq_zero.mp hq).symm⟩

end ReceiverResponses

namespace MomentMenu

variable (M : MomentMenu)

/-- Separate no-gain inequalities for each fixed imitation plan suffice.
The full-measure set on which every plan is dominated is obtained using
rational levels and rational types below the true type. -/
theorem ae_best_of_each {b : ℝ} {m q : ℝ → ℝ}
    (hmem : ∀ᵐ t ∂prior, (m t, q t) ∈ M.plans)
    (hno : ∀ a ∈ M.plans, ∀ᵐ t ∂prior,
      senderScore b t a.1 a.2 ≤ senderScore b t (m t) (q t)) :
    ∀ᵐ t ∂prior, M.Best b t (m t) (q t) := by
  have haux : ∀ r s : ℚ, ∀ᵐ t ∂prior, (s : ℝ) < M.value b r →
      (r : ℝ) ≤ t → (s : ℝ) < senderScore b t (m t) (q t) := by
    intro r s
    by_cases h : (s : ℝ) < M.value b r
    · obtain ⟨a, ha, hg⟩ : ∃ a ∈ M.plans, (s : ℝ) < senderScore b r a.1 a.2 := by
        by_contra hn
        apply (not_le.mpr h)
        apply M.value_le
        intro a ha
        exact le_of_not_gt (fun hgt => hn ⟨a, ha, hgt⟩)
      filter_upwards [hno a ha] with t ht
      intro _ hrt
      have hnn := mul_nonneg (sub_nonneg.mpr hrt) (M.valid a ha).1
      unfold senderScore at hg ht ⊢
      linarith only [hnn, hg, ht]
    · exact Filter.Eventually.of_forall (fun _ hs => (h hs).elim)
  have hall : ∀ᵐ t ∂prior, ∀ r s : ℚ, (s : ℝ) < M.value b r →
      (r : ℝ) ≤ t → (s : ℝ) < senderScore b t (m t) (q t) :=
    ae_all_iff.mpr (fun r => ae_all_iff.mpr (haux r))
  filter_upwards [hmem, hall] with t ht ht'
  refine ⟨ht, ?_⟩
  intro a ha
  apply (M.dominates b t ha).trans
  by_contra hn
  obtain ⟨s, h₁, h₂⟩ := exists_rat_btwn (lt_of_not_ge hn)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn
    (show t - (M.value b t - (s : ℝ)) / 2 < t by linarith)
  have hsr : (s : ℝ) < M.value b r := by
    linarith only [hr, (M.increments b hr'.le).2]
  exact (not_lt_of_ge h₁.le) (ht' r s hsr hr'.le)

/-- A pair of attainable deviations whose equal mixture restores the
original first two moments must each preserve the mean action at almost
every root type. This step uses no differentiability of posterior values. -/
theorem symmetric_deviations (b : ℝ) :
    ∀ᵐ t ∂prior, ∀ p q p₁ q₁ p₂ q₂ : ℝ, M.Best b t p q →
      (p₁, q₁) ∈ M.plans → (p₂, q₂) ∈ M.plans →
      p₁ + p₂ = 2 * p → q₁ + q₂ = 2 * q → p₁ = p ∧ p₂ = p := by
  filter_upwards [M.best_mean_unique b] with t ht
  intro p q p₁ q₁ p₂ q₂ hbest h₁ h₂ hp hq
  have hs₁ : senderScore b t p₁ q₁ ≤ senderScore b t p q := hbest.2 _ h₁
  have hs₂ : senderScore b t p₂ q₂ ≤ senderScore b t p q := hbest.2 _ h₂
  have hs : senderScore b t p₁ q₁ + senderScore b t p₂ q₂ =
      2 * senderScore b t p q := by
    unfold senderScore
    linarith only [congrArg (fun w : ℝ => 2 * (t + b) * w) hp, hq]
  have hbest₁ : M.Best b t p₁ q₁ := by
    refine ⟨h₁, ?_⟩
    intro a ha
    linarith only [hbest.2 a ha, hs, hs₂]
  have he := ht p₁ q₁ p q hbest₁ hbest
  exact ⟨he, by linarith⟩

/-- When the envelope touches the quadratic upper bound at zero, its
supporting slope there is forced, even if there is no maximizing plan. -/
theorem ideal_slope {b : ℝ} (hzero : M.value b 0 = b ^ 2) :
    SlopeAt (M.value b) 0 b := by
  obtain ⟨p, hp⟩ := M.has_slope b 0
  have hlow := hp.lower (p - b)
  rw [hzero] at hlow
  have he : p = b := by
    by_contra hn
    linarith only [hlow, M.ideal_bound b (p - b),
      sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  rw [he] at hp
  exact hp

theorem ideal_bounds {b t p q : ℝ} (hzero : M.value b 0 = b ^ 2)
    (ht : 0 ≤ t) (hbest : M.Best b t p q) :
    b ≤ p ∧ p ≤ b + 2 * t ∧ 0 ≤ q - 2 * b * p + b ^ 2 ∧
      q - 2 * b * p + b ^ 2 ≤ 2 * t * (p - b) ∧
      q - 2 * b * p + b ^ 2 ≤ (2 * t) ^ 2 := by
  have ha := (M.ideal_slope hzero).lower t
  rw [hzero, (M.at_best hbest).1] at ha
  have hs : b ^ 2 - (0 : ℝ) ^ 2 + 2 * t * (b - 0) ≤ senderScore b t p q := by
    simpa using ha
  have hv : p ^ 2 ≤ q := (M.valid _ hbest.1).2.2
  have h := moment_control ht (le_refl (0 : ℝ)) hv hs
  unfold senderScore at ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h.1]
  · linarith only [h.2.1]
  · linarith only [h.2.2.1, sq_nonneg (p - b)]
  · linarith only [ha]
  · linarith only [h.2.2.2]

/-- The lower bound derived from the sender menu only needs the
receiver's affine deviations. Equality forces the envelope to touch the
ideal quadratic at the lowest type. -/
theorem optimality_test {b : ℝ} {m q : ℝ → ℝ}
    (hic : ∀ᵐ t ∂prior, M.Best b t (m t) (q t))
    (im : Integrable m prior) (iq : Integrable q prior)
    (itm : Integrable (fun t => t * m t) prior)
    (hopt : AffineOptimal m q) :
    b * (1 - b) / 3 ≤ (∫ t, receiverInterim t (m t) (q t) ∂prior) ∧
    ((∫ t, receiverInterim t (m t) (q t) ∂prior) ≤ b * (1 - b) / 3 →
      M.value b 0 = b ^ 2) := by
  obtain ⟨hm, hc⟩ := affine_calibration im iq itm hopt
  refine ⟨M.loss_lower_bound hic im iq itm hm hc, ?_⟩
  intro h
  rw [M.loss_identity hic im iq itm hm hc] at h
  linarith [M.ideal_bound b 0]

section ExactAttainment

/-- Common integral estimate for exact and quantitative attainment. -/
theorem calibrated_level {b x z : ℝ} {m q : ℝ → ℝ}
    (hx : 0 < x) (hx' : x < 1)
    (hic : ∀ᵐ t ∂prior, M.Best b t (m t) (q t))
    (im : Integrable m prior) (iq : Integrable q prior)
    (itm : Integrable (fun t => t * m t) prior)
    (hmean : (∫ t, m t ∂prior) = 1 / 2)
    (hcal : (∫ t, t * m t ∂prior) = (∫ t, q t ∂prior))
    (hdom : ∀ᵐ t ∂prior, t < x → m t ≤ z) :
    (1 / 2 - b) * (x - cut b) ≤ x * (z - b) := by
  let y := (1 + x) / 2
  obtain ⟨p, hp⟩ := M.has_slope b y
  let F : ℝ → ℝ := fun t => t * m t - y * m t
  have iF : Integrable F prior := itm.sub (im.const_mul y)
  have hpt : ∀ᵐ t ∂prior, (t < x → (t - y) * z ≤ F t) ∧
      (t - y) * p ≤ F t := by
    filter_upwards [hic, hdom] with t ht hu
    constructor
    · intro htx
      have hty : t - y ≤ 0 := by dsimp [y]; linarith only [htx, hx']
      dsimp only [F]
      linarith only [mul_le_mul_of_nonpos_left (hu htx) hty]
    · have hs := (M.at_best ht).2
      dsimp only [F]
      linarith only [hs.lower y, hp.lower t]
  have hμ₁ := ico_le_prior (l := 0) le_rfl hx'.le
  have hμ₂ := ico_le_prior (u := 1) hx.le le_rfl
  have hlow : (∫ t in Set.Ico (0 : ℝ) x, (t - y) * z) ≤
      ∫ t in Set.Ico (0 : ℝ) x, F t := by
    have hi : Integrable (fun t : ℝ => (t - y) * z)
        (volume.restrict (Set.Ico (0 : ℝ) x)) :=
      integrable_ico_cont ((continuous_id'.sub continuous_const).mul continuous_const) 0 x
    apply integral_mono_ae hi (iF.mono_measure hμ₁)
    filter_upwards [hpt.filter_mono (ae_mono hμ₁),
      ae_restrict_mem (μ := volume) measurableSet_Ico] with t h ht
    exact h.1 ht.2
  have hhigh : (∫ t in Set.Ico x 1, (t - y) * p) ≤
      ∫ t in Set.Ico x 1, F t := by
    have hi : Integrable (fun t : ℝ => (t - y) * p)
        (volume.restrict (Set.Ico x 1)) :=
      integrable_ico_cont ((continuous_id'.sub continuous_const).mul continuous_const) x 1
    apply integral_mono_ae hi (iF.mono_measure hμ₂)
    exact (hpt.filter_mono (ae_mono hμ₂)).mono (fun _ h => h.2)
  rw [integral_ico_line hx.le] at hlow
  rw [integral_ico_line hx'.le] at hhigh
  have hsplit : (∫ t, F t ∂prior) =
      (∫ t in Set.Ico (0 : ℝ) x, F t) + (∫ t in Set.Ico x 1, F t) := by
    rw [prior_ico, ico_measure_split hx.le hx'.le,
      integral_add_measure (iF.mono_measure hμ₁) (iF.mono_measure hμ₂)]
  have hval : (∫ t, F t ∂prior) = (∫ t, q t ∂prior) - y * (1 / 2) := by
    dsimp [F]
    rw [integral_sub itm (im.const_mul y), integral_const_mul, hmean, hcal]
  have he := M.moment_identity hic im iq itm
  rw [hmean, hcal] at he
  dsimp only [y] at hlow hhigh hval
  have hq : 3 * (∫ t, q t ∂prior) ≤ 1 - b + b ^ 2 := by
    linarith only [he, M.ideal_bound b 0]
  have hl : -(x * z) / 2 ≤ ∫ t in Set.Ico (0 : ℝ) x, F t := by
    linarith only [hlow]
  have hh : 0 ≤ ∫ t in Set.Ico x 1, F t := by
    linarith only [hhigh]
  unfold cut
  linarith only [hq, hl, hh, hval, hsplit]

/-- Pooling up to any x above the mediated cutoff is inconsistent with
calibration and the sender envelope. -/
theorem early_rise {b x : ℝ} {m q : ℝ → ℝ} (hb : Bias b)
    (hx : 0 < x) (hx' : x < 1) (hcut : cut b < x)
    (hzero : M.value b 0 = b ^ 2)
    (hic : ∀ᵐ t ∂prior, M.Best b t (m t) (q t))
    (im : Integrable m prior) (iq : Integrable q prior)
    (itm : Integrable (fun t => t * m t) prior)
    (hmean : (∫ t, m t ∂prior) = 1 / 2)
    (hcal : (∫ t, t * m t ∂prior) = (∫ t, q t ∂prior)) :
    ∃ t : ℝ, 0 ≤ t ∧ t < x ∧ M.Best b t (m t) (q t) ∧ b < m t := by
  by_contra hn
  have hdom : ∀ᵐ t ∂prior, t < x → m t ≤ b := by
    filter_upwards [hic, prior_unit] with t ht hu
    intro htx
    exact le_of_not_gt (fun h => hn ⟨t, hu.1, htx, ht, h⟩)
  have h := M.calibrated_level hx hx' hic im iq itm hmean hcal hdom
  rw [sub_self, mul_zero] at h
  exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hb.2) (sub_pos.mpr hcut))

/-- If the proposed upper level z dominates the means below x almost
everywhere, it also dominates the mean of any optimal plan at an interior
type below x. -/
theorem dominates_rise {b x t z : ℝ} {m q : ℝ → ℝ}
    (ht : 0 ≤ t) (htx : t < x) (hx : x ≤ 1)
    (hbest : M.Best b t (m t) (q t)) (hrise : b < m t)
    (hic : ∀ᵐ s ∂prior, M.Best b s (m s) (q s))
    (hdom : ∀ᵐ s ∂prior, s < x → m s ≤ z) : b < z := by
  obtain ⟨s, hts, hsx, hs, hcap⟩ := prior_witness ht htx hx (hic.and hdom)
  have ho := (M.at_best hbest).2.ordered (M.at_best hs).2 hts
  exact hrise.trans_le (ho.trans (hcap hsx))

/-- Evaluate the small-type inequality by choosing a sufficiently small
positive type satisfying all almost-everywhere restrictions. -/
theorem small_type_test {b x z : ℝ} {m q : ℝ → ℝ}
    (hx : 0 < x) (hxb : x < b) (hx' : x ≤ 1)
    (hzero : M.value b 0 = b ^ 2)
    (hic : ∀ᵐ t ∂prior, M.Best b t (m t) (q t))
    (hcap : ∀ᵐ t ∂prior, t < x →
      (b - x) ^ 2 * (z - m t) ≤ q t - 2 * b * m t + b ^ 2) : z ≤ b := by
  by_contra hn
  have hz := lt_of_not_ge hn
  let D := (b - x) ^ 2
  have hD : 0 < D := sq_pos_of_pos (sub_pos.mpr hxb)
  have hd : 0 < 2 * D + 4 := by linarith
  let u := min x (D * (z - b) / (2 * D + 4))
  have hu : 0 < u := lt_min hx (div_pos (mul_pos hD (sub_pos.mpr hz)) hd)
  have hux : u ≤ x := min_le_left _ _
  obtain ⟨t, ht, htu, hbest, hineq⟩ :=
    prior_witness le_rfl hu (hux.trans hx') (hic.and hcap)
  have htx := htu.trans_le hux
  have hv := M.ideal_bounds hzero ht.le hbest
  have h₁ := mul_le_mul_of_nonneg_left hv.2.1 hD.le
  have h₂ := mul_le_mul_of_nonneg_left (htx.le.trans hx') ht.le
  have h₃ : t * (2 * D + 4) < D * (z - b) :=
    (lt_div_iff₀ hd).mp (htu.trans_le (min_le_right _ _))
  have h₄ : D * (z - m t) ≤ q t - 2 * b * m t + b ^ 2 := hineq htx
  linarith only [h₁, h₂, h₃, h₄, hv.2.2.2.2]

/-- Once all types below b pool, a strict rise below x forces a positive
weighted integral. This avoids a limiting argument over equilibria for
the exact-attainment question. -/
theorem positive_weighted_test {b x z : ℝ} {m q : ℝ → ℝ}
    (hx : 0 < x) (hx' : x ≤ 1) (hxb : x < 2 * b) (hz : b < z)
    (hzero : M.value b 0 = b ^ 2)
    (hic : ∀ᵐ t ∂prior, M.Best b t (m t) (q t))
    (im : Integrable m prior) (itm : Integrable (fun t => t * m t) prior)
    (hpool : ∀ᵐ t ∂prior, t < b → m t = b) :
    0 < ∫ t in Set.Ico (0 : ℝ) x, (b - t) * (z - m t) := by
  have hrel : ∀ᵐ t ∂prior, (t - b) * (b - z) ≤ (b - t) * (z - m t) := by
    filter_upwards [prior_unit, hic, hpool] with t ht hbest hs
    rcases lt_or_ge t b with htb | htb
    · rw [hs htb]
      exact le_of_eq (by ring)
    · have hm := (M.ideal_bounds hzero ht.1 hbest).1
      linarith only [mul_nonneg (sub_nonneg.mpr htb) (sub_nonneg.mpr hm)]
  have i₁ : Integrable (fun t : ℝ => (t - b) * (b - z))
      (volume.restrict (Set.Ico (0 : ℝ) x)) :=
    integrable_ico_cont ((continuous_id'.sub continuous_const).mul continuous_const) 0 x
  have i₂ : Integrable (fun t : ℝ => (b - t) * (z - m t)) prior := by
    have hi : Integrable (fun t => b * z - b * m t - z * t + t * m t) prior :=
      (((integrable_const (b * z)).sub (im.const_mul b)).sub
        (integrable_prior_id.const_mul z)).add itm
    apply hi.congr
    exact Filter.Eventually.of_forall (fun t => by ring)
  have hμ := ico_le_prior (l := 0) le_rfl hx'
  have h := integral_mono_ae i₁ (i₂.mono_measure hμ)
    (hrel.filter_mono (ae_mono hμ))
  rw [integral_ico_line hx.le] at h
  apply lt_of_lt_of_le _ h
  exact mul_pos (by linarith) (mul_pos_of_neg_of_neg (by linarith) (by linarith))

/-- A dichotomy forced by exact optimality. Either some cutoff below b
violates the small-type inequality for every dominating level, or all
low types pool and some cutoff below 2b has a strictly positive weighted
test for every dominating level. No public stochastic process or cutoff
inequalities are assumed in this statement. -/
theorem cutoff_obstruction {b : ℝ} {m q : ℝ → ℝ} (hb : Bias b)
    (hic : ∀ᵐ t ∂prior, M.Best b t (m t) (q t))
    (im : Integrable m prior) (iq : Integrable q prior)
    (itm : Integrable (fun t => t * m t) prior)
    (hopt : AffineOptimal m q)
    (hloss : (∫ t, receiverInterim t (m t) (q t) ∂prior) ≤ b * (1 - b) / 3) :
    (∃ x : ℝ, 0 < x ∧ x < b ∧ ∀ z : ℝ,
      (∀ᵐ t ∂prior, t < x → m t ≤ z) →
      ¬ (∀ᵐ t ∂prior, t < x →
        (b - x) ^ 2 * (z - m t) ≤ q t - 2 * b * m t + b ^ 2)) ∨
    ((∀ᵐ t ∂prior, t < b → m t = b ∧ q t - 2 * b * m t + b ^ 2 = 0) ∧
      ∃ x : ℝ, b < x ∧ x < 2 * b ∧ ∀ z : ℝ,
        (∀ᵐ t ∂prior, t < x → m t ≤ z) →
        0 < ∫ t in Set.Ico (0 : ℝ) x, (b - t) * (z - m t)) := by
  obtain ⟨hm, hc⟩ := affine_calibration im iq itm hopt
  have hzero := (M.optimality_test hic im iq itm hopt).2 hloss
  have hb₀ : 0 < b := by linarith [hb.1]
  by_cases he : ∃ t : ℝ, 0 ≤ t ∧ t < b ∧ M.Best b t (m t) (q t) ∧ b < m t
  · left
    obtain ⟨t, ht, htb, hbest, hrise⟩ := he
    let x := (t + b) / 2
    have htx : t < x := by dsimp [x]; linarith
    have hxb : x < b := by dsimp [x]; linarith
    have hx : 0 < x := ht.trans_lt htx
    have hx' : x ≤ 1 := by linarith [hb.2]
    refine ⟨x, hx, hxb, ?_⟩
    intro z hdom hcap
    have hz := M.dominates_rise ht htx hx' hbest hrise hic hdom
    exact (not_lt_of_ge (M.small_type_test hx hxb hx' hzero hic hcap)) hz
  · right
    have hpool : ∀ᵐ t ∂prior, t < b →
        m t = b ∧ q t - 2 * b * m t + b ^ 2 = 0 := by
      filter_upwards [hic, prior_unit] with t hbest ht
      intro htb
      have hv := M.ideal_bounds hzero ht.1 hbest
      have hle : m t ≤ b := le_of_not_gt (fun h => he ⟨t, ht.1, htb, hbest, h⟩)
      have heq := le_antisymm hle hv.1
      refine ⟨heq, ?_⟩
      have hupper := hv.2.2.2.1
      have hlower := hv.2.2.1
      rw [heq] at hupper hlower ⊢
      linarith
    refine ⟨hpool, ?_⟩
    let x := (1 + 4 * b) / 6
    have hbx : b < x := by dsimp [x]; linarith [hb.2]
    have hxb : x < 2 * b := by dsimp [x]; linarith [hb.1]
    have hx : 0 < x := hb₀.trans hbx
    have hx' : x < 1 := by linarith [hb.2]
    have hcut : cut b < x := by dsimp [cut, x]; linarith [hb.1]
    obtain ⟨t, ht, htx, hbest, hrise⟩ :=
      M.early_rise hb hx hx' hcut hzero hic im iq itm hm hc
    refine ⟨x, hbx, hxb, ?_⟩
    intro z hdom
    have hz := M.dominates_rise ht htx hx'.le hbest hrise hic hdom
    exact M.positive_weighted_test hx hx'.le hxb hz hzero hic im itm
      (hpool.mono fun _ h htb => (h htb).1)

end ExactAttainment

end MomentMenu

end FE188


namespace FE188

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Ω → ℝ}

/-- A measurable real random variable taking values in the unit interval
almost surely. Bounds are deliberately imposed only under the given law. -/
structure UnitRV (μ : Measure Ω) (X : Ω → ℝ) : Prop where
  measurable : Measurable X
  bounds : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ X ω ≤ 1

theorem UnitRV.mul (hX : UnitRV μ X) (hY : UnitRV μ Y) :
    UnitRV μ (fun ω => X ω * Y ω) := by
  refine ⟨hX.measurable.mul hY.measurable, ?_⟩
  filter_upwards [hX.bounds, hY.bounds] with ω hx hy
  exact ⟨mul_nonneg hx.1 hy.1,
    (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

theorem UnitRV.square (hX : UnitRV μ X) : UnitRV μ (fun ω => X ω ^ 2) := by
  simpa only [pow_two] using hX.mul hX

theorem UnitRV.one (μ : Measure Ω) : UnitRV μ (fun _ => (1 : ℝ)) := by
  exact ⟨measurable_const, Filter.Eventually.of_forall (fun _ => ⟨zero_le_one, le_rfl⟩)⟩

theorem UnitRV.integrable [IsFiniteMeasure μ] (hX : UnitRV μ X) :
    Integrable X μ := by
  apply (integrable_const (1 : ℝ)).mono' hX.measurable.aestronglyMeasurable
  filter_upwards [hX.bounds] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
  exact hω.2

theorem UnitRV.quadratic [IsProbabilityMeasure μ] (hX : UnitRV μ X) (c : ℝ) :
    Integrable (fun ω => (X ω - c) ^ 2) μ ∧
    (∫ ω, (X ω - c) ^ 2 ∂μ) =
      (∫ ω, X ω ^ 2 ∂μ) - 2 * c * (∫ ω, X ω ∂μ) + c ^ 2 := by
  have i₁ := hX.square.integrable
  have i₂ : Integrable (fun ω => 2 * c * X ω) μ := hX.integrable.const_mul _
  have i₃ : Integrable (fun ω => X ω ^ 2 - 2 * c * X ω) μ := i₁.sub i₂
  have he : (fun ω => (X ω - c) ^ 2) =
      (fun ω => X ω ^ 2 - 2 * c * X ω + c ^ 2) := by
    funext ω
    ring
  rw [he]
  refine ⟨i₃.add (integrable_const _), ?_⟩
  rw [integral_add i₃ (integrable_const _), integral_sub i₁ i₂, integral_const_mul]
  simp

/-- The moment restrictions used for the sender menu hold for every
actual bounded action lottery. -/
theorem UnitRV.moments [IsProbabilityMeasure μ] (hX : UnitRV μ X) :
    0 ≤ (∫ ω, X ω ∂μ) ∧ (∫ ω, X ω ∂μ) ≤ 1 ∧
      (∫ ω, X ω ∂μ) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂μ := by
  refine ⟨integral_nonneg_of_ae (hX.bounds.mono (fun _ h => h.1)), ?_, ?_⟩
  · have h := integral_mono_ae hX.integrable (integrable_const (1 : ℝ))
      (hX.bounds.mono (fun _ h => h.2))
    simpa using h
  · let c := ∫ ω, X ω ∂μ
    have h : 0 ≤ ∫ ω, (X ω - c) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    rw [(hX.quadratic c).2] at h
    dsimp [c] at h
    linarith only [h]

theorem UnitRV.sender_expectation [IsProbabilityMeasure μ] (hX : UnitRV μ X)
    (b t : ℝ) :
    (∫ ω, senderLoss b t (X ω) ∂μ) =
      (t + b) ^ 2 - senderScore b t (∫ ω, X ω ∂μ) (∫ ω, X ω ^ 2 ∂μ) := by
  have he : (fun ω => senderLoss b t (X ω)) =
      (fun ω => (X ω - (t + b)) ^ 2) := by
    funext ω
    unfold senderLoss
    ring
  rw [he, (hX.quadratic (t + b)).2]
  unfold senderScore
  ring

theorem UnitRV.receiver_expectation [IsProbabilityMeasure μ] (hX : UnitRV μ X)
    (t : ℝ) :
    (∫ ω, receiverLoss t (X ω) ∂μ) =
      receiverInterim t (∫ ω, X ω ∂μ) (∫ ω, X ω ^ 2 ∂μ) := by
  unfold receiverLoss receiverInterim
  rw [(hX.quadratic t).2]
  ring

/-- Vanishing expectation of an integrable variable of constant sign
forces the variable to vanish almost surely. -/
theorem vanish_of_sign {f : Ω → ℝ} (hi : Integrable f μ)
    (he : (∫ ω, f ω ∂μ) = 0)
    (hs : (∀ᵐ ω ∂μ, 0 ≤ f ω) ∨ (∀ᵐ ω ∂μ, f ω ≤ 0)) :
    ∀ᵐ ω ∂μ, f ω = 0 := by
  rcases hs with h | h
  · exact (integral_eq_zero_iff_of_nonneg_ae h hi).mp he
  · have hnn : ∀ᵐ ω ∂μ, 0 ≤ -f ω := h.mono (fun _ hω => neg_nonneg.mpr hω)
    have hz : (∫ ω, -f ω ∂μ) = 0 := by rw [integral_neg, he, neg_zero]
    have hzero : ∀ᵐ ω ∂μ, -f ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hi.neg).mp hz
    exact hzero.mono (fun _ hω => neg_eq_zero.mp hω)

end RandomVariables

section TerminalResponses

variable {Ω : Type*} {info : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {T A Y Z : Ω → ℝ}

/-- Receiver optimality over real-valued responses measurable with
respect to its terminal information. The finite-loss requirement is
consistent with the available constant response. -/
structure TerminalOptimal (μ : Measure Ω) (info : MeasurableSpace Ω)
    (T A : Ω → ℝ) : Prop where
  sub : info ≤ mΩ
  observed : Measurable[info] A
  finite : Integrable (fun ω => receiverLoss (T ω) (A ω)) μ
  minimizes : ∀ R : Ω → ℝ, Measurable[info] R →
    Integrable (fun ω => receiverLoss (T ω) (R ω)) μ →
    (∫ ω, receiverLoss (T ω) (A ω) ∂μ) ≤ ∫ ω, receiverLoss (T ω) (R ω) ∂μ

namespace TerminalOptimal

variable [IsFiniteMeasure μ]

/-- The deviation A + dY is feasible for every real d and every observed
unit-interval variable Y. No restriction on the range of A is needed. -/
theorem test (ha : TerminalOptimal μ info T A) (ht : UnitRV μ T)
    (hy : Measurable[info] Y) (hY : UnitRV μ Y) :
    Integrable (fun ω => (A ω - T ω) * Y ω) μ ∧
      (∫ ω, (A ω - T ω) * Y ω ∂μ) = 0 := by
  have hm : Measurable A := ha.observed.mono ha.sub le_rfl
  have iP : Integrable (fun ω => (A ω - T ω) * Y ω) μ := by
    have hi : Integrable (fun ω => receiverLoss (T ω) (A ω) + 1) μ :=
      ha.finite.add (integrable_const _)
    apply hi.mono' (((hm.sub ht.measurable).mul hY.measurable).aestronglyMeasurable)
    filter_upwards [hY.bounds] with ω hω
    change ‖(A ω - T ω) * Y ω‖ ≤ receiverLoss (T ω) (A ω) + 1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hω.1]
    apply (mul_le_of_le_one_right (abs_nonneg _) hω.2).trans
    unfold receiverLoss
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (A ω - T ω - 1 / 2),
      sq_nonneg (A ω - T ω + 1 / 2)]
  refine ⟨iP, ?_⟩
  apply quadratic_necessary (a := ∫ ω, Y ω ^ 2 ∂μ)
  intro d
  let R : Ω → ℝ := fun ω => A ω + d * Y ω
  have hr : Measurable[info] R := ha.observed.add (measurable_const.mul hy)
  have he : (fun ω => receiverLoss (T ω) (R ω)) =
      (fun ω => receiverLoss (T ω) (A ω) + d ^ 2 * Y ω ^ 2 +
        2 * d * ((A ω - T ω) * Y ω)) := by
    funext ω
    dsimp [R, receiverLoss]
    ring
  have i₁ : Integrable (fun ω => d ^ 2 * Y ω ^ 2) μ :=
    hY.square.integrable.const_mul _
  have i₂ : Integrable (fun ω => 2 * d * ((A ω - T ω) * Y ω)) μ := iP.const_mul _
  have i₃ : Integrable (fun ω => receiverLoss (T ω) (A ω) + d ^ 2 * Y ω ^ 2) μ :=
    ha.finite.add i₁
  have iR : Integrable (fun ω => receiverLoss (T ω) (R ω)) μ := by
    rw [he]
    exact i₃.add i₂
  have h := ha.minimizes R hr iR
  rw [he, integral_add i₃ i₂, integral_add ha.finite i₁,
    integral_const_mul, integral_const_mul] at h
  linarith only [h]

/-- On any observable event on which the prediction error has one
sign, the receiver's action must agree with the state almost surely. -/
theorem event (ha : TerminalOptimal μ info T A) (ht : UnitRV μ T)
    {S : Set Ω} (hs : MeasurableSet[info] S)
    (hsign : (∀ᵐ ω ∂μ, ω ∈ S → T ω ≤ A ω) ∨
      (∀ᵐ ω ∂μ, ω ∈ S → A ω ≤ T ω)) :
    ∀ᵐ ω ∂μ, ω ∈ S → A ω = T ω := by
  classical
  let Y := S.indicator (fun _ => (1 : ℝ))
  have hy : Measurable[info] Y := measurable_const.indicator hs
  have hY : UnitRV μ Y := by
    refine ⟨hy.mono ha.sub le_rfl, Filter.Eventually.of_forall ?_⟩
    intro ω
    by_cases h : ω ∈ S <;> simp [Y, h]
  obtain ⟨hi, he⟩ := ha.test ht hy hY
  have hz : ∀ᵐ ω ∂μ, (A ω - T ω) * Y ω = 0 := by
    apply vanish_of_sign hi he
    rcases hsign with h | h
    · left
      filter_upwards [h] with ω hω
      by_cases hw : ω ∈ S
      · simpa [Y, hw] using sub_nonneg.mpr (hω hw)
      · simp [Y, hw]
    · right
      filter_upwards [h] with ω hω
      by_cases hw : ω ∈ S
      · simpa [Y, hw] using sub_nonpos.mpr (hω hw)
      · simp [Y, hw]
  filter_upwards [hz] with ω hω
  intro hw
  apply sub_eq_zero.mp
  simpa [Y, hw] using hω

theorem lower (ha : TerminalOptimal μ info T A) (ht : UnitRV μ T)
    {c : ℝ} (hl : ∀ᵐ ω ∂μ, A ω < c → c ≤ T ω) :
    ∀ᵐ ω ∂μ, c ≤ A ω := by
  have hs : MeasurableSet[info] {ω | A ω < c} :=
    measurableSet_lt ha.observed measurable_const
  have he := ha.event ht hs (Or.inr (hl.mono fun _ h hw =>
    (show A _ < c from hw).le.trans (h hw)))
  filter_upwards [hl, he] with ω hlω heω
  by_contra hn
  have hw := lt_of_not_ge hn
  have h := heω hw
  linarith [hlω hw]

theorem upper_on (ha : TerminalOptimal μ info T A) (ht : UnitRV μ T)
    {S : Set Ω} (hs : MeasurableSet[info] S)
    {c : ℝ} (hu : ∀ᵐ ω ∂μ, ω ∈ S → T ω ≤ c) :
    ∀ᵐ ω ∂μ, ω ∈ S → A ω ≤ c := by
  have hs' : MeasurableSet[info] {ω | c < A ω} :=
    measurableSet_lt measurable_const ha.observed
  have hsign : ∀ᵐ ω ∂μ, ω ∈ S ∩ {ω | c < A ω} → T ω ≤ A ω := by
    filter_upwards [hu] with ω hω
    intro hw
    exact (hω hw.1).trans (show c < A ω from hw.2).le
  have he := ha.event ht (hs.inter hs') (Or.inl hsign)
  filter_upwards [hu, he] with ω huω heω
  intro hw
  by_contra hn
  have h := heω ⟨hw, lt_of_not_ge hn⟩
  linarith [huω hw]

/-- Boundedness is derived from terminal deviations. In particular,
real actions outside the state interval have not been excluded by fiat. -/
theorem unit (ha : TerminalOptimal μ info T A) (ht : UnitRV μ T) :
    UnitRV μ A := by
  have hl := ha.lower ht (c := 0) (ht.bounds.mono fun _ h _ => h.1)
  have hu := ha.upper_on ht (S := Set.univ) MeasurableSet.univ (c := 1)
    (ht.bounds.mono fun _ h _ => h.2)
  refine ⟨ha.observed.mono ha.sub le_rfl, ?_⟩
  filter_upwards [hl, hu] with ω h₁ h₂
  exact ⟨h₁, h₂ (Set.mem_univ ω)⟩

theorem calibration (ha : TerminalOptimal μ info T A) (ht : UnitRV μ T) :
    (∫ ω, A ω ∂μ) = (∫ ω, T ω ∂μ) ∧
      (∫ ω, T ω * A ω ∂μ) = (∫ ω, A ω ^ 2 ∂μ) := by
  have hA := ha.unit ht
  have h₁ := (ha.test ht measurable_const (UnitRV.one μ)).2
  simp only [mul_one] at h₁
  rw [integral_sub hA.integrable ht.integrable] at h₁
  have h₂ := (ha.test ht ha.observed hA).2
  have he : (fun ω => (A ω - T ω) * A ω) =
      (fun ω => A ω ^ 2 - T ω * A ω) := by
    funext ω
    ring
  rw [he, integral_sub hA.square.integrable (ht.mul hA).integrable] at h₂
  exact ⟨sub_eq_zero.mp h₁, (sub_eq_zero.mp h₂).symm⟩

/-- A public variable that is below the action on the upper group can
exceed it only at histories whose posterior mean is at most x. -/
theorem cutoff_upper (ha : TerminalOptimal μ info T A) (ht : UnitRV μ T)
    (hz : Measurable[info] Z) {x : ℝ}
    (hR : ∀ᵐ ω ∂μ, x ≤ T ω → Z ω ≤ A ω) :
    ∀ᵐ ω ∂μ, A ω < Z ω → A ω ≤ x := by
  have hs : MeasurableSet[info] {ω | A ω < Z ω} := measurableSet_lt ha.observed hz
  apply ha.upper_on ht hs
  filter_upwards [hR] with ω hω
  intro hw
  exact le_of_not_gt (fun h => (not_lt_of_ge (hω h.le)) hw)

/-- The pointwise squared-error estimate used at small types. The
hypothesis about the upper group is only needed on the realized path. -/
theorem small_error (ha : TerminalOptimal μ info T A) (ht : UnitRV μ T)
    (hz : Measurable[info] Z) (hZ : UnitRV μ Z) {x b : ℝ} (hxb : x < b)
    (hR : ∀ᵐ ω ∂μ, x ≤ T ω → Z ω ≤ A ω) :
    ∀ᵐ ω ∂μ, (b - x) ^ 2 * (Z ω - A ω) ≤ (A ω - b) ^ 2 := by
  filter_upwards [ha.cutoff_upper ht hz hR, hZ.bounds, (ha.unit ht).bounds]
    with ω hω hzω haω
  rcases le_or_gt (Z ω) (A ω) with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h)).trans
      (sq_nonneg _)
  · have h₁ : Z ω - A ω ≤ 1 := by linarith [hzω.2, haω.1]
    have h₂ := mul_le_of_le_one_right (sq_nonneg (b - x)) h₁
    have h₃ := mul_nonneg (sub_nonneg.mpr (hω h))
      (show 0 ≤ 2 * b - x - A ω by linarith [hω h])
    linarith only [h₂, h₃]

/-- If low states obtain the action b almost surely, terminal optimality
forces every action to be at least b, even on histories reached solely by
other states. -/
theorem lower_of_pooling (ha : TerminalOptimal μ info T A) (ht : UnitRV μ T)
    {b : ℝ} (hpool : ∀ᵐ ω ∂μ, T ω < b → A ω = b) :
    ∀ᵐ ω ∂μ, b ≤ A ω := by
  apply ha.lower ht
  filter_upwards [hpool] with ω hw
  intro h
  exact le_of_not_gt (fun h' => h.ne (hw h'))

/-- Calibration against an observable nonnegative weight, such as the
positive part of a public cutoff variable minus the action. -/
theorem weighted_nonpos (ha : TerminalOptimal μ info T A) (ht : UnitRV μ T)
    {b : ℝ} (hpool : ∀ᵐ ω ∂μ, T ω < b → A ω = b)
    (hy : Measurable[info] Y) (hY : UnitRV μ Y) :
    Integrable (fun ω => (b - T ω) * Y ω) μ ∧
      (∫ ω, (b - T ω) * Y ω ∂μ) ≤ 0 := by
  have hi : Integrable (fun ω => (b - T ω) * Y ω) μ := by
    apply ((hY.integrable.const_mul b).sub (ht.mul hY).integrable).congr
    exact Filter.Eventually.of_forall (fun ω => (sub_mul b (T ω) (Y ω)).symm)
  obtain ⟨hi', he⟩ := ha.test ht hy hY
  refine ⟨hi, ?_⟩
  apply le_trans _ he.le
  apply integral_mono_ae hi hi'
  filter_upwards [ha.lower_of_pooling ht hpool, hY.bounds] with ω hω hw
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right hω _) hw.1

theorem weighted_difference (ha : TerminalOptimal μ info T A) (ht : UnitRV μ T)
    {b : ℝ} (hpool : ∀ᵐ ω ∂μ, T ω < b → A ω = b)
    (hz : Measurable[info] Z) (hZ : UnitRV μ Z) :
    Integrable (fun ω => (b - T ω) * max (Z ω - A ω) 0) μ ∧
      (∫ ω, (b - T ω) * max (Z ω - A ω) 0 ∂μ) ≤ 0 := by
  let Y : Ω → ℝ := fun ω => max (Z ω - A ω) 0
  have hy : Measurable[info] Y := (hz.sub ha.observed).max measurable_const
  have hY : UnitRV μ Y := by
    refine ⟨hy.mono ha.sub le_rfl, ?_⟩
    filter_upwards [hZ.bounds, (ha.unit ht).bounds] with ω hzω haω
    exact ⟨le_max_right _ _, max_le (by linarith [hzω.2, haω.1]) zero_le_one⟩
  exact ha.weighted_nonpos ht hpool hy hY

end TerminalOptimal

end TerminalResponses

section Mixtures

variable {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
  {μ : Measure Ω} {ν : Measure I} {P : I → Measure Ω}

/-- Expectation under an indexed family of probability laws. -/
def avg (P : I → Measure Ω) (F : Ω → ℝ) (i : I) : ℝ := ∫ ω, F ω ∂P i

/-- Integral formulation of a mixture of probability laws. This keeps
track of integrability on both levels, including for general real-valued
payoffs. No incentive or ordering condition is part of this definition. -/
structure Mixes (μ : Measure Ω) (ν : Measure I) (P : I → Measure Ω) : Prop where
  prob : ∀ᵐ i ∂ν, IsProbabilityMeasure (P i)
  split : ∀ F : Ω → ℝ, Integrable F μ →
    (∀ᵐ i ∂ν, Integrable F (P i)) ∧ Integrable (avg P F) ν ∧
      (∫ ω, F ω ∂μ) = ∫ i, avg P F i ∂ν

namespace Mixes

/-- A nonnegative variable is zero under the mixture exactly when it is
zero under almost every component. -/
theorem zero_iff (h : Mixes μ ν P) {F : Ω → ℝ} (hi : Integrable F μ)
    (hn : ∀ ω, 0 ≤ F ω) :
    (∀ᵐ ω ∂μ, F ω = 0) ↔ ∀ᵐ i ∂ν, ∀ᵐ ω ∂P i, F ω = 0 := by
  obtain ⟨hfi, hai, he⟩ := h.split F hi
  have hnn : ∀ i, 0 ≤ avg P F i := fun i => integral_nonneg hn
  constructor
  · intro hz
    have he₀ : (∫ ω, F ω ∂μ) = 0 := by
      rw [integral_congr_ae (show F =ᵐ[μ] (fun _ => (0 : ℝ)) from hz)]
      simp
    have havg := vanish_of_sign hai (he.symm.trans he₀)
      (Or.inl (Filter.Eventually.of_forall hnn))
    filter_upwards [hfi, havg] with i hi' hz'
    exact vanish_of_sign hi' hz' (Or.inl (Filter.Eventually.of_forall hn))
  · intro hz
    have havg : avg P F =ᵐ[ν] (fun _ => (0 : ℝ)) := by
      filter_upwards [hz] with i hi'
      change (∫ ω, F ω ∂P i) = 0
      rw [integral_congr_ae (show F =ᵐ[P i] (fun _ => (0 : ℝ)) from hi')]
      simp
    apply vanish_of_sign hi _ (Or.inl (Filter.Eventually.of_forall hn))
    rw [he, integral_congr_ae havg]
    simp

theorem to_components [IsFiniteMeasure μ] (h : Mixes μ ν P)
    {p : Ω → Prop} (hp : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ i ∂ν, ∀ᵐ ω ∂P i, p ω := by
  classical
  let F : Ω → ℝ := fun ω => if p ω then 0 else 1
  have he : F =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [hp] with ω hω
    simp [F, hω]
  have hi : Integrable F μ := (integrable_const (0 : ℝ)).congr he.symm
  have hn : ∀ ω, 0 ≤ F ω := by
    intro ω
    dsimp [F]
    split <;> norm_num
  have hz := (h.zero_iff hi hn).mp he
  filter_upwards [hz] with i hi'
  filter_upwards [hi'] with ω hω
  by_contra hw
  simp [F, hw] at hω

theorem from_components [IsFiniteMeasure μ] (h : Mixes μ ν P)
    {p : Ω → Prop} (hm : MeasurableSet {ω | p ω})
    (hp : ∀ᵐ i ∂ν, ∀ᵐ ω ∂P i, p ω) : ∀ᵐ ω ∂μ, p ω := by
  classical
  let F : Ω → ℝ := fun ω => if p ω then 0 else 1
  have hf : Measurable F := Measurable.ite hm measurable_const measurable_const
  have hb : UnitRV μ F := by
    refine ⟨hf, Filter.Eventually.of_forall ?_⟩
    intro ω
    dsimp [F]
    split <;> norm_num
  have hn : ∀ ω, 0 ≤ F ω := by
    intro ω
    dsimp [F]
    split <;> norm_num
  have hz : ∀ᵐ i ∂ν, ∀ᵐ ω ∂P i, F ω = 0 := by
    filter_upwards [hp] with i hi
    filter_upwards [hi] with ω hω
    simp [F, hω]
  filter_upwards [(h.zero_iff hb.integrable hn).mpr hz] with ω hω
  by_contra hw
  simp [F, hw] at hω

theorem unit_components [IsFiniteMeasure μ] (h : Mixes μ ν P)
    {F : Ω → ℝ} (hf : UnitRV μ F) : ∀ᵐ i ∂ν, UnitRV (P i) F := by
  filter_upwards [h.to_components hf.bounds] with i hi
  exact ⟨hf.measurable, hi⟩

end Mixes

end Mixtures

end FE188



namespace FE188

section StateDisintegration

variable {Ω : Type*} {info : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {P : ℝ → Measure Ω}
  {T A Z : Ω → ℝ}

/-- Disintegration of a probability law on plays by the uniform state.
The component corresponding to t is concentrated on plays of type t. -/
structure StateLaw (μ : Measure Ω) (T : Ω → ℝ) (P : ℝ → Measure Ω) : Prop where
  measurable : Measurable T
  mix : Mixes μ prior P
  pins : ∀ᵐ t ∂prior, ∀ᵐ ω ∂P t, T ω = t

/-- The sender cannot gain by copying the action lottery of a fixed
other type. The exceptional set of true types may depend on that type. -/
def CopyOptimal (b : ℝ) (P : ℝ → Measure Ω) (A : Ω → ℝ) : Prop :=
  ∀ᵐ r ∂prior, ∀ᵐ t ∂prior,
    (∫ ω, senderLoss b t (A ω) ∂P t) ≤ ∫ ω, senderLoss b t (A ω) ∂P r

/-- The terminal comparison required on each side of a state cutoff. -/
structure Separates (μ : Measure Ω) (T A Z : Ω → ℝ) (x : ℝ) : Prop where
  low : ∀ᵐ ω ∂μ, T ω < x → A ω ≤ Z ω
  high : ∀ᵐ ω ∂μ, x ≤ T ω → Z ω ≤ A ω

variable [IsProbabilityMeasure μ]

theorem TerminalOptimal.sender_loss (ha : TerminalOptimal μ info T A)
    (ht : UnitRV μ T) (b : ℝ) :
    (∫ ω, senderLoss b (T ω) (A ω) ∂μ) =
      (∫ ω, receiverLoss (T ω) (A ω) ∂μ) + b ^ 2 := by
  have hA := ha.unit ht
  have hm := (ha.calibration ht).1
  have ie : Integrable (fun ω => A ω - T ω) μ :=
    hA.integrable.sub ht.integrable
  have he : (fun ω => senderLoss b (T ω) (A ω)) =
      (fun ω => receiverLoss (T ω) (A ω) + b ^ 2 - 2 * b * (A ω - T ω)) := by
    funext ω
    unfold senderLoss receiverLoss
    ring
  have i₁ : Integrable (fun ω => receiverLoss (T ω) (A ω) + b ^ 2) μ :=
    ha.finite.add (integrable_const _)
  have i₂ : Integrable (fun ω => 2 * b * (A ω - T ω)) μ := ie.const_mul _
  rw [he, integral_sub i₁ i₂, integral_add ha.finite (integrable_const _),
    integral_const_mul, integral_sub hA.integrable ht.integrable, hm]
  simp

namespace StateLaw

theorem unit (h : StateLaw μ T P) : UnitRV μ T := by
  refine ⟨h.measurable, h.mix.from_components ?_ ?_⟩
  · exact (measurableSet_le measurable_const h.measurable).inter
      (measurableSet_le h.measurable measurable_const)
  · filter_upwards [prior_unit, h.pins] with t ht hp
    filter_upwards [hp] with ω hω
    rw [hω]
    exact ⟨ht.1, ht.2.le⟩

theorem first (h : StateLaw μ T P) : (∫ ω, T ω ∂μ) = 1 / 2 := by
  have he : avg P T =ᵐ[prior] (fun t => t) := by
    filter_upwards [h.pins, h.mix.prob] with t hp ht
    letI : IsProbabilityMeasure (P t) := ht
    change (∫ ω, T ω ∂P t) = t
    rw [integral_congr_ae (show T =ᵐ[P t] (fun _ => t) from hp)]
    simp
  rw [(h.mix.split T h.unit.integrable).2.2, integral_congr_ae he,
    prior_first_moment]

theorem mixed (h : StateLaw μ T P) (hA : UnitRV μ A) :
    Integrable (fun t => t * avg P A t) prior ∧
      (∫ ω, T ω * A ω ∂μ) = ∫ t, t * avg P A t ∂prior := by
  obtain ⟨_, hi, he⟩ := h.mix.split _ (h.unit.mul hA).integrable
  have hp : avg P (fun ω => T ω * A ω) =ᵐ[prior] (fun t => t * avg P A t) := by
    filter_upwards [h.pins] with t ht
    change (∫ ω, T ω * A ω ∂P t) = t * (∫ ω, A ω ∂P t)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ht] with ω hω
    rw [hω]
  exact ⟨hi.congr hp, he.trans (integral_congr_ae hp)⟩

theorem receiver_loss (h : StateLaw μ T P) (ha : TerminalOptimal μ info T A) :
    (∫ ω, receiverLoss (T ω) (A ω) ∂μ) =
      ∫ t, receiverInterim t (avg P A t) (avg P (fun ω => A ω ^ 2) t) ∂prior := by
  have hA := ha.unit h.unit
  rw [(h.mix.split _ ha.finite).2.2]
  apply integral_congr_ae
  filter_upwards [h.pins, h.mix.unit_components hA, h.mix.prob] with t hp hu ht
  letI : IsProbabilityMeasure (P t) := ht
  change (∫ ω, receiverLoss (T ω) (A ω) ∂P t) = _
  apply Eq.trans _ (hu.receiver_expectation t)
  apply integral_congr_ae
  filter_upwards [hp] with ω hω
  rw [hω]

/-- The calibration consequences of terminal optimality imply the affine
response test stated in terms of conditional action moments. -/
theorem affine_optimal (h : StateLaw μ T P) (ha : TerminalOptimal μ info T A) :
    AffineOptimal (avg P A) (avg P (fun ω => A ω ^ 2)) := by
  have hA := ha.unit h.unit
  obtain ⟨_, im, hm⟩ := h.mix.split A hA.integrable
  obtain ⟨_, iq, hq⟩ := h.mix.split _ hA.square.integrable
  obtain ⟨itm, htm⟩ := h.mixed hA
  obtain ⟨h₁, h₂⟩ := ha.calibration h.unit
  have hv := hA.moments.2.2
  rw [h₁, h.first] at hm hv
  rw [hq] at hv
  rw [htm, hq] at h₂
  intro k c
  rw [integral_affine im iq itm, integral_affine im iq itm, ← hm, h₂]
  linarith only [mul_nonneg (sq_nonneg (k - 1)) (sub_nonneg.mpr hv),
    sq_nonneg (c + (k - 1) / 2)]

/-- Build a common menu from actual conditional lotteries. Only those
reports for which the action law is a bounded probability lottery and
copying is unprofitable almost everywhere are used. -/
theorem copy_menu (h : StateLaw μ T P) (hA : UnitRV μ A) {b : ℝ}
    (hc : CopyOptimal b P A) :
    ∃ M : MomentMenu, ∀ᵐ t ∂prior,
      M.Best b t (avg P A t) (avg P (fun ω => A ω ^ 2) t) := by
  let G : Set ℝ := {s | IsProbabilityMeasure (P s) ∧ UnitRV (P s) A ∧
    ∀ᵐ t ∂prior, (∫ ω, senderLoss b t (A ω) ∂P t) ≤
      ∫ ω, senderLoss b t (A ω) ∂P s}
  have hG : ∀ᵐ s ∂prior, s ∈ G := by
    unfold CopyOptimal at hc
    filter_upwards [h.mix.prob, h.mix.unit_components hA, hc] with s hs hu hn
    exact ⟨hs, hu, hn⟩
  obtain ⟨r, _, _, hr⟩ := prior_witness (le_refl (0 : ℝ)) zero_lt_one le_rfl hG
  let v : ℝ → ℝ × ℝ := fun s => (avg P A s, avg P (fun ω => A ω ^ 2) s)
  have hv : ∀ a ∈ v '' G, 0 ≤ a.1 ∧ a.1 ≤ 1 ∧ a.1 ^ 2 ≤ a.2 := by
    rintro _ ⟨s, hs, rfl⟩
    letI : IsProbabilityMeasure (P s) := hs.1
    exact hs.2.1.moments
  let M : MomentMenu := ⟨v '' G, ⟨v r, r, hr, rfl⟩, hv⟩
  refine ⟨M, M.ae_best_of_each ?_ ?_⟩
  · filter_upwards [hG] with t ht
    exact ⟨t, ht, rfl⟩
  · intro a ha
    change a ∈ v '' G at ha
    obtain ⟨s, hs, rfl⟩ := ha
    letI : IsProbabilityMeasure (P s) := hs.1
    filter_upwards [hG, hs.2.2] with t ht hn
    letI : IsProbabilityMeasure (P t) := ht.1
    rw [ht.2.1.sender_expectation b t, hs.2.1.sender_expectation b t] at hn
    exact (sub_le_sub_iff_left _).mp hn

/-- A lower bound on the receiver's actual expected loss under the fixed
report imitation inequalities and terminal best responses. -/
theorem benchmark (h : StateLaw μ T P) (ha : TerminalOptimal μ info T A)
    {b : ℝ} (hc : CopyOptimal b P A) :
    b * (1 - b) / 3 ≤ ∫ ω, receiverLoss (T ω) (A ω) ∂μ := by
  have hA := ha.unit h.unit
  obtain ⟨M, hic⟩ := h.copy_menu hA hc
  rw [h.receiver_loss ha]
  exact (M.optimality_test hic (h.mix.split _ hA.integrable).2.1
    (h.mix.split _ hA.square.integrable).2.1 (h.mixed hA).1
    (h.affine_optimal ha)).1

/-- Zero conditional second moment about b implies almost sure pooling
on the low-state event in the original play space. -/
theorem pooling (h : StateLaw μ T P) (hA : UnitRV μ A) {b : ℝ}
    (hp : ∀ᵐ t ∂prior, t < b →
      avg P (fun ω => A ω ^ 2) t - 2 * b * avg P A t + b ^ 2 = 0) :
    ∀ᵐ ω ∂μ, T ω < b → A ω = b := by
  have he : ∀ᵐ ω ∂μ, b ≤ T ω ∨ A ω = b := by
    apply h.mix.from_components
    · exact (measurableSet_le measurable_const h.measurable).union
        (measurableSet_eq_fun hA.measurable measurable_const)
    · filter_upwards [h.pins, h.mix.prob, h.mix.unit_components hA, hp]
        with t hT ht hu hzero
      letI : IsProbabilityMeasure (P t) := ht
      rcases le_or_gt b t with hbt | htb
      · filter_upwards [hT] with ω hω
        exact Or.inl (hω.symm ▸ hbt)
      · obtain ⟨hi, he⟩ := hu.quadratic b
        have hz : (∫ ω, (A ω - b) ^ 2 ∂P t) = 0 := he.trans (hzero htb)
        have hv := vanish_of_sign hi hz
          (Or.inl (Filter.Eventually.of_forall (fun _ => sq_nonneg _)))
        filter_upwards [hv] with ω hω
        right
        by_contra hn
        exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)).ne' hω
  filter_upwards [he] with ω hω
  intro hlt
  exact hω.resolve_left (not_le.mpr hlt)

/-- A terminal comparison becomes a domination inequality for the
conditional means if the public variable has constant conditional mean. -/
theorem dominates (h : StateLaw μ T P) (hA : UnitRV μ A) (hZ : UnitRV μ Z)
    {x z : ℝ} (hs : Separates μ T A Z x) (hz : ∀ᵐ t ∂prior, avg P Z t = z) :
    ∀ᵐ t ∂prior, t < x → avg P A t ≤ z := by
  filter_upwards [h.pins, h.mix.prob, h.mix.unit_components hA,
    h.mix.unit_components hZ, h.mix.to_components hs.low, hz]
    with t hp ht hu hv hl he
  letI : IsProbabilityMeasure (P t) := ht
  intro htx
  apply le_trans _ he.le
  apply integral_mono_ae hu.integrable hv.integrable
  filter_upwards [hp, hl] with ω hω hlow
  apply hlow
  rw [hω]
  exact htx

theorem small_estimate (h : StateLaw μ T P) (ha : TerminalOptimal μ info T A)
    (hZ : UnitRV μ Z) (hvis : Measurable[info] Z) {b x z : ℝ} (hxb : x < b)
    (hs : Separates μ T A Z x) (hz : ∀ᵐ t ∂prior, avg P Z t = z) :
    ∀ᵐ t ∂prior, t < x → (b - x) ^ 2 * (z - avg P A t) ≤
      avg P (fun ω => A ω ^ 2) t - 2 * b * avg P A t + b ^ 2 := by
  have hA := ha.unit h.unit
  have hc := ha.small_error h.unit hvis hZ hxb hs.high
  filter_upwards [h.mix.prob, h.mix.unit_components hA, h.mix.unit_components hZ,
    h.mix.to_components hc, hz] with t ht hu hv hbound he
  letI : IsProbabilityMeasure (P t) := ht
  intro _
  have hi : Integrable (fun ω => Z ω - A ω) (P t) :=
    hv.integrable.sub hu.integrable
  have hi' : Integrable (fun ω => (b - x) ^ 2 * (Z ω - A ω)) (P t) :=
    hi.const_mul _
  have hiq := hu.quadratic b
  have hle := integral_mono_ae hi' hiq.1 hbound
  change (∫ ω, Z ω ∂P t) = z at he
  rw [integral_const_mul, integral_sub hv.integrable hu.integrable, he, hiq.2] at hle
  exact hle

/-- Disintegrate the weighted receiver deviation over the two groups.
On the lower group the positive part is the whole difference, and on
the upper group it is zero. -/
theorem weighted_identity (h : StateLaw μ T P) (hA : UnitRV μ A)
    (hZ : UnitRV μ Z) {b x z : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hs : Separates μ T A Z x)
    (hz : ∀ᵐ t ∂prior, avg P Z t = z)
    (iF : Integrable (fun ω => (b - T ω) * max (Z ω - A ω) 0) μ) :
    (∫ t in Set.Ico (0 : ℝ) x, (b - t) * (z - avg P A t)) =
      ∫ ω, (b - T ω) * max (Z ω - A ω) 0 ∂μ := by
  let F : Ω → ℝ := fun ω => (b - T ω) * max (Z ω - A ω) 0
  obtain ⟨_, hi, he⟩ := h.mix.split F iF
  have hpt : ∀ᵐ t ∂prior,
      (t < x → avg P F t = (b - t) * (z - avg P A t)) ∧
      (x ≤ t → avg P F t = 0) := by
    filter_upwards [h.pins, h.mix.prob, h.mix.unit_components hA,
      h.mix.unit_components hZ, h.mix.to_components hs.low,
      h.mix.to_components hs.high, hz] with t hp ht hu hv hl hr hz'
    letI : IsProbabilityMeasure (P t) := ht
    constructor
    · intro htx
      have hlow : F =ᵐ[P t] (fun ω => (b - t) * (Z ω - A ω)) := by
        filter_upwards [hp, hl] with ω hω hw
        have hle := hw (show T ω < x by rw [hω]; exact htx)
        dsimp only [F]
        rw [hω, max_eq_left (sub_nonneg.mpr hle)]
      unfold avg at hz' ⊢
      rw [integral_congr_ae hlow, integral_const_mul,
        integral_sub hv.integrable hu.integrable, hz']
    · intro hxt
      have hhigh : F =ᵐ[P t] (fun _ => (0 : ℝ)) := by
        filter_upwards [hp, hr] with ω hω hw
        have hle := hw (show x ≤ T ω by rw [hω]; exact hxt)
        dsimp only [F]
        rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
      unfold avg
      rw [integral_congr_ae hhigh]
      simp
  have hμ₁ := ico_le_prior (l := 0) le_rfl hx'
  have hμ₂ := ico_le_prior (u := 1) hx le_rfl
  have e₁ : avg P F =ᵐ[volume.restrict (Set.Ico (0 : ℝ) x)]
      (fun t => (b - t) * (z - avg P A t)) := by
    filter_upwards [hpt.filter_mono (ae_mono hμ₁),
      ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht hm
    exact ht.1 hm.2
  have e₂ : avg P F =ᵐ[volume.restrict (Set.Ico x 1)] (fun _ => (0 : ℝ)) := by
    filter_upwards [hpt.filter_mono (ae_mono hμ₂),
      ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht hm
    exact ht.2 hm.1
  have hsplit : (∫ t, avg P F t ∂prior) =
      ∫ t in Set.Ico (0 : ℝ) x, (b - t) * (z - avg P A t) := by
    rw [prior_ico, ico_measure_split hx hx',
      integral_add_measure (hi.mono_measure hμ₁) (hi.mono_measure hμ₂),
      integral_congr_ae e₁, integral_congr_ae e₂]
    simp
  exact hsplit.symm.trans he.symm

/-- The weighted estimate for exact pooling follows from the general
identity and terminal receiver optimality. -/
theorem weighted_estimate (h : StateLaw μ T P) (ha : TerminalOptimal μ info T A)
    (hZ : UnitRV μ Z) (hvis : Measurable[info] Z) {b x z : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hs : Separates μ T A Z x)
    (hz : ∀ᵐ t ∂prior, avg P Z t = z)
    (hpool : ∀ᵐ ω ∂μ, T ω < b → A ω = b) :
    (∫ t in Set.Ico (0 : ℝ) x, (b - t) * (z - avg P A t)) ≤ 0 := by
  obtain ⟨iF, hF⟩ := ha.weighted_difference h.unit hpool hvis hZ
  rw [h.weighted_identity (ha.unit h.unit) hZ hx hx' hs hz iF]
  exact hF

/-- Necessary obstruction to exact attainment, expressed on the original
play space. At least one cutoff cannot be separated by any observed
unit variable with state-independent conditional mean. This theorem
does not postulate that such variables exist. -/
theorem terminal_obstruction (h : StateLaw μ T P) (ha : TerminalOptimal μ info T A)
    {b : ℝ} (hb : Bias b) (hc : CopyOptimal b P A)
    (hloss : (∫ ω, receiverLoss (T ω) (A ω) ∂μ) ≤ b * (1 - b) / 3) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ ∀ (z : ℝ) (Z : Ω → ℝ),
      Measurable[info] Z → UnitRV μ Z → (∀ᵐ t ∂prior, avg P Z t = z) →
      ¬ Separates μ T A Z x := by
  have hA := ha.unit h.unit
  obtain ⟨M, hic⟩ := h.copy_menu hA hc
  rw [h.receiver_loss ha] at hloss
  have hobs := M.cutoff_obstruction hb hic (h.mix.split _ hA.integrable).2.1
    (h.mix.split _ hA.square.integrable).2.1 (h.mixed hA).1
    (h.affine_optimal ha) hloss
  rcases hobs with ⟨x, hx, hxb, hbad⟩ | ⟨hp, x, hbx, hx2, hbad⟩
  · refine ⟨x, hx, by linarith [hb.2], ?_⟩
    intro z Z hvis hZ hz hs
    exact hbad z (h.dominates hA hZ hs hz) (h.small_estimate ha hZ hvis hxb hs hz)
  · have hx : 0 < x := by linarith [hb.1]
    have hx' : x < 1 := by linarith [hb.2]
    have hpool := h.pooling hA (b := b) (hp.mono fun _ ht htb => (ht htb).2)
    refine ⟨x, hx, hx', ?_⟩
    intro z Z hvis hZ hz hs
    exact (not_lt_of_ge (h.weighted_estimate ha hZ hvis hx.le hx'.le hs hz hpool))
      (hbad z (h.dominates hA hZ hs hz))

end StateLaw

end StateDisintegration

end FE188



namespace FE188

section PosteriorEdges

variable {Ω I : Type*} {test : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] [MeasurableSpace I]
  {μ : Measure Ω} {ν : Measure I} {P : I → Measure Ω}
  {S D : Set Ω} {R Y M : Ω → ℝ}

/-- Reflection of a bounded variable reverses its order. -/
theorem UnitRV.reflect (hY : UnitRV μ Y) :
    UnitRV μ (fun ω => 1 - Y ω) := by
  refine ⟨measurable_const.sub hY.measurable, ?_⟩
  filter_upwards [hY.bounds] with ω hω
  constructor <;> linarith [hω.1, hω.2]

theorem UnitRV.indicator (hY : UnitRV μ Y) (hs : MeasurableSet S) :
    UnitRV μ (S.indicator Y) := by
  classical
  refine ⟨hY.measurable.indicator hs, ?_⟩
  filter_upwards [hY.bounds] with ω hω
  by_cases hw : ω ∈ S
  · simpa [hw] using hω
  · simp [hw]

/-- Essential upper bounds on a group. Clipping at one makes the
construction defined at exceptional histories as well. -/
def edgeBounds (μ : Measure Ω) (S : Set Ω) (Y : Ω → ℝ) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ᵐ ω ∂μ, ω ∈ S → min (Y ω) 1 ≤ c}

def topEdge (μ : Measure Ω) (S : Set Ω) (Y : Ω → ℝ) : ℝ :=
  sInf (edgeBounds μ S Y)

/-- The lower endpoint on a group is obtained by reflection. The
convention for an absent group is one. -/
def baseEdge (μ : Measure Ω) (S : Set Ω) (Y : Ω → ℝ) : ℝ :=
  1 - topEdge μ S (fun ω => 1 - Y ω)

theorem edgeBounds_one (μ : Measure Ω) (S : Set Ω) (Y : Ω → ℝ) :
    (1 : ℝ) ∈ edgeBounds μ S Y := by
  exact ⟨zero_le_one, Filter.Eventually.of_forall (fun _ _ => min_le_right _ _)⟩

theorem edgeBounds_bdd (μ : Measure Ω) (S : Set Ω) (Y : Ω → ℝ) :
    BddBelow (edgeBounds μ S Y) := by
  exact ⟨0, fun _ h => h.1⟩

/-- Countably many rational comparisons suffice to show that the
infimum is itself an almost sure upper bound. -/
theorem topEdge_spec (μ : Measure Ω) (S : Set Ω) (Y : Ω → ℝ) :
    topEdge μ S Y ∈ edgeBounds μ S Y := by
  have hne : (edgeBounds μ S Y).Nonempty := ⟨1, edgeBounds_one μ S Y⟩
  refine ⟨le_csInf hne (fun _ h => h.1), ?_⟩
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂μ, topEdge μ S Y < (q : ℝ) →
      ω ∈ S → min (Y ω) 1 ≤ (q : ℝ) := by
    intro q
    by_cases h : topEdge μ S Y < (q : ℝ)
    · obtain ⟨c, hc, hcq⟩ : ∃ c ∈ edgeBounds μ S Y, c < (q : ℝ) := by
        by_contra hn
        apply (not_le.mpr h)
        exact le_csInf hne (fun c hc => le_of_not_gt (fun hlt => hn ⟨c, hc, hlt⟩))
      filter_upwards [hc.2] with ω hω
      exact fun _ hw => (hω hw).trans hcq.le
    · exact Filter.Eventually.of_forall (fun _ h' => (h h').elim)
  have hall : ∀ᵐ ω ∂μ, ∀ q : ℚ, topEdge μ S Y < (q : ℝ) →
      ω ∈ S → min (Y ω) 1 ≤ (q : ℝ) := ae_all_iff.mpr hq
  filter_upwards [hall] with ω hω
  intro hw
  by_contra hn
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (lt_of_not_ge hn)
  exact (not_lt_of_ge (hω q h₁ hw)) h₂

theorem topEdge_range (μ : Measure Ω) (S : Set Ω) (Y : Ω → ℝ) :
    0 ≤ topEdge μ S Y ∧ topEdge μ S Y ≤ 1 := by
  exact ⟨(topEdge_spec μ S Y).1,
    csInf_le (edgeBounds_bdd μ S Y) (edgeBounds_one μ S Y)⟩

theorem topEdge_le_iff {c : ℝ} : topEdge μ S Y ≤ c ↔
    0 ≤ c ∧ ∀ᵐ ω ∂μ, ω ∈ S → min (Y ω) 1 ≤ c := by
  constructor
  · intro h
    have hs := topEdge_spec μ S Y
    exact ⟨hs.1.trans h, hs.2.mono (fun _ hω hw => (hω hw).trans h)⟩
  · intro h
    exact csInf_le (edgeBounds_bdd μ S Y) h

theorem topEdge_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ ω ∂μ, ω ∈ S → Y ω ≤ c) : topEdge μ S Y ≤ c := by
  apply topEdge_le_iff.mpr
  exact ⟨hc, h.mono (fun _ hω hw => (min_le_left _ _).trans (hω hw))⟩

theorem ae_le_topEdge (hY : UnitRV μ Y) (S : Set Ω) :
    ∀ᵐ ω ∂μ, ω ∈ S → Y ω ≤ topEdge μ S Y := by
  filter_upwards [hY.bounds, (topEdge_spec μ S Y).2] with ω hω he
  intro hw
  simpa only [min_eq_left hω.2] using he hw

theorem baseEdge_range (μ : Measure Ω) (S : Set Ω) (Y : Ω → ℝ) :
    0 ≤ baseEdge μ S Y ∧ baseEdge μ S Y ≤ 1 := by
  have h := topEdge_range μ S (fun ω => 1 - Y ω)
  unfold baseEdge
  constructor <;> linarith [h.1, h.2]

theorem baseEdge_le_ae (hY : UnitRV μ Y) (S : Set Ω) :
    ∀ᵐ ω ∂μ, ω ∈ S → baseEdge μ S Y ≤ Y ω := by
  filter_upwards [ae_le_topEdge hY.reflect S] with ω hω
  intro hw
  unfold baseEdge
  linarith only [hω hw]

theorem le_baseEdge {c : ℝ} (hc : c ≤ 1)
    (h : ∀ᵐ ω ∂μ, ω ∈ S → c ≤ Y ω) : c ≤ baseEdge μ S Y := by
  have he : topEdge μ S (fun ω => 1 - Y ω) ≤ 1 - c := by
    apply topEdge_le (sub_nonneg.mpr hc)
    filter_upwards [h] with ω hω
    intro hw
    exact sub_le_sub_left (hω hw) 1
  unfold baseEdge
  linarith only [he]

theorem topEdge_null (hs : μ S = 0) (Y : Ω → ℝ) : topEdge μ S Y = 0 := by
  apply le_antisymm _ (topEdge_range μ S Y).1
  apply topEdge_le le_rfl
  apply ae_iff.mpr
  refine measure_mono_null ?_ hs
  intro ω hω
  by_contra hn
  exact hω (fun hw => (hn hw).elim)

/-- Measurability of the endpoint with respect to the parameter of a
probability kernel. This does not require positive posterior group mass. -/
theorem measurable_topEdge
    (hp : ∀ E : Set Ω, MeasurableSet E → Measurable (fun i => P i E))
    (hs : MeasurableSet S) (hy : Measurable Y) :
    Measurable (fun i => topEdge (P i) S Y) := by
  apply measurable_of_Iic
  intro c
  change MeasurableSet {i | topEdge (P i) S Y ≤ c}
  by_cases hc : 0 ≤ c
  · let B := S ∩ {ω | c < min (Y ω) 1}
    have hB : MeasurableSet B :=
      hs.inter (measurableSet_lt measurable_const (hy.min measurable_const))
    have he : {i | topEdge (P i) S Y ≤ c} = {i | P i B = 0} := by
      ext i
      change topEdge (P i) S Y ≤ c ↔ P i B = 0
      rw [topEdge_le_iff, and_iff_right hc, ae_iff]
      have hset : {ω | ¬ (ω ∈ S → min (Y ω) 1 ≤ c)} = B := by
        ext ω
        simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, not_imp, not_le]
      rw [hset]
    rw [he]
    exact measurableSet_eq_fun (hp B hB) measurable_const
  · have he : {i | topEdge (P i) S Y ≤ c} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro i hi
      exact hc ((topEdge_range (P i) S Y).1.trans hi)
    rw [he]
    exact MeasurableSet.empty

theorem measurable_baseEdge
    (hp : ∀ E : Set Ω, MeasurableSet E → Measurable (fun i => P i E))
    (hs : MeasurableSet S) (hy : Measurable Y) :
    Measurable (fun i => baseEdge (P i) S Y) := by
  exact measurable_const.sub
    (measurable_topEdge hp hs (measurable_const.sub hy))

/-- Ordering includes equality of the conditional means for equal ranks.
The two directions are included to make reflection explicit. -/
def OrderedBy (μ : Measure Ω) (R Y : Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ᵐ ω' ∂μ,
    (R ω ≤ R ω' → Y ω ≤ Y ω') ∧ (R ω' ≤ R ω → Y ω' ≤ Y ω)

theorem OrderedBy.reflect (h : OrderedBy μ R Y) :
    OrderedBy μ (fun ω => 1 - R ω) (fun ω => 1 - Y ω) := by
  unfold OrderedBy at h ⊢
  filter_upwards [h] with ω hω
  filter_upwards [hω] with ω' hω'
  constructor
  · intro hr
    exact sub_le_sub_left (hω'.2 (by linarith)) 1
  · intro hr
    exact sub_le_sub_left (hω'.1 (by linarith)) 1

/-- Ordered continuation means provide a nonempty public interval at
any cutoff. No continuity of the posterior is required. -/
theorem OrderedBy.interval (h : OrderedBy μ R Y) (hY : UnitRV μ Y) (x : ℝ) :
    topEdge μ {ω | R ω < x} Y ≤ baseEdge μ {ω | x ≤ R ω} Y := by
  apply topEdge_le (baseEdge_range _ _ _).1
  unfold OrderedBy at h
  filter_upwards [h, hY.bounds] with ω hω hy
  intro hw
  change R ω < x at hw
  apply le_baseEdge hy.2
  filter_upwards [hω] with ω' hω'
  intro hw'
  exact hω'.1 (hw.le.trans hw')

/-- Conditioning on an additional observation can only loosen a fixed
upper bound if the conditional variable stays unchanged. -/
theorem Mixes.topEdge_le [IsFiniteMeasure μ] (h : Mixes μ ν P)
    (hY : UnitRV μ Y) (S : Set Ω) (he : Y =ᵐ[μ] M) :
    ∀ᵐ i ∂ν, topEdge (P i) S M ≤ topEdge μ S Y := by
  filter_upwards [h.to_components (ae_le_topEdge hY S), h.to_components he]
    with i hi he'
  apply FE188.topEdge_le (topEdge_range μ S Y).1
  filter_upwards [hi, he'] with ω hω hw
  intro hs
  rw [← hw]
  exact hω hs

theorem Mixes.le_baseEdge [IsFiniteMeasure μ] (h : Mixes μ ν P)
    (hY : UnitRV μ Y) (S : Set Ω) (he : Y =ᵐ[μ] M) :
    ∀ᵐ i ∂ν, baseEdge μ S Y ≤ baseEdge (P i) S M := by
  filter_upwards [h.to_components (baseEdge_le_ae hY S), h.to_components he]
    with i hi he'
  apply FE188.le_baseEdge (baseEdge_range μ S Y).2
  filter_upwards [hi, he'] with ω hω hw
  intro hs
  rw [← hw]
  exact hω hs

end PosteriorEdges

section RankProbes

open Filter Topology

variable {Ω I : Type*} {test : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] [MeasurableSpace I]
  {μ : Measure Ω} {ν : Measure I} {P : I → Measure Ω}
  {S D : Set Ω} {R Y M : Ω → ℝ}

theorem witness_on {p : Ω → Prop} (hs : μ S ≠ 0) (hp : ∀ᵐ ω ∂μ, p ω) :
    ∃ ω ∈ S, p ω := by
  by_contra hn
  apply hs
  refine measure_mono_null ?_ (ae_iff.mp hp)
  intro ω hw hω
  exact hn ⟨ω, hw, hω⟩

/-- Every level strictly below the essential endpoint is exceeded on
a positive-mass subset of a present group. -/
theorem topEdge_tail (hY : UnitRV μ Y) (hs : μ S ≠ 0) {c : ℝ}
    (hc : c < topEdge μ S Y) : μ (S ∩ {ω | c < Y ω}) ≠ 0 := by
  intro hn
  have hle : ∀ᵐ ω ∂μ, ω ∈ S → Y ω ≤ c := by
    apply ae_iff.mpr
    refine measure_mono_null ?_ hn
    intro ω hw
    have hp : ¬ (ω ∈ S → Y ω ≤ c) := hw
    simp only [not_imp, not_le] at hp
    exact hp
  obtain ⟨ω, hw, hω, hy⟩ := witness_on hs (hle.and hY.bounds)
  exact (not_le.mpr hc) (topEdge_le (hy.1.trans (hω hw)) hle)

/-- A sequence of positive-mass subsets of the group that eventually
lies above almost every group member in rank. It is chosen solely from
the rank and group, independently of the ordered variable. -/
structure RankProbe (μ : Measure Ω) (S : Set Ω) (R : Ω → ℝ)
    (D : ℕ → Set Ω) : Prop where
  measurable : ∀ n, MeasurableSet (D n)
  sub : ∀ n, D n ⊆ S
  positive : ∀ n, μ (D n) ≠ 0
  cofinal : ∀ᵐ ω ∂μ, ω ∈ S → ∃ N : ℕ, ∀ n ≥ N, ∀ ω' ∈ D n, R ω ≤ R ω'

/-- A top atom is used directly when present. Otherwise the sets are
shrinking upper tails. The construction works for arbitrary posterior
atoms, including a posterior concentrated at one type. -/
theorem rankProbe_exists (hsub : test ≤ mΩ) (hs : MeasurableSet[test] S)
    (hr : Measurable[test] R) (hR : UnitRV μ R) (hpos : μ S ≠ 0) :
    ∃ D : ℕ → Set Ω, RankProbe μ S R D ∧ ∀ n, MeasurableSet[test] (D n) := by
  let d := topEdge μ S R
  by_cases h : ∀ᵐ ω ∂μ, ω ∈ S → R ω < d
  · let D : ℕ → Set Ω := fun n => S ∩ {ω | d - 1 / ((n : ℝ) + 1) < R ω}
    have hm (n : ℕ) : MeasurableSet[test] (D n) :=
      hs.inter (measurableSet_lt measurable_const hr)
    refine ⟨D, ⟨fun n => hsub _ (hm n), fun _ _ hw => hw.1, ?_, ?_⟩, hm⟩
    · intro n
      apply topEdge_tail hR hpos
      change d - 1 / ((n : ℝ) + 1) < d
      exact sub_lt_self _ (by positivity)
    · filter_upwards [h] with ω hω
      intro hw
      have hp : 0 < d - R ω := sub_pos.mpr (hω hw)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (d - R ω))
      refine ⟨N, ?_⟩
      intro n hn ω' hw'
      have hnn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hlt : 1 / ((n : ℝ) + 1) < d - R ω := by
        apply (div_lt_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).2
        have h₁ := (div_lt_iff₀ hp).mp hN
        have h₂ := mul_le_mul_of_nonneg_right hnn hp.le
        linarith only [h₁, h₂, hp]
      have h₃ : d - 1 / ((n : ℝ) + 1) < R ω' := hw'.2
      linarith only [hlt, h₃]
  · let B := S ∩ {ω | d ≤ R ω}
    have hm : MeasurableSet[test] B := hs.inter (measurableSet_le measurable_const hr)
    have hp : μ B ≠ 0 := by
      intro hn
      apply h
      apply ae_iff.mpr
      refine measure_mono_null ?_ hn
      intro ω hw
      have hw' : ¬ (ω ∈ S → R ω < d) := hw
      simp only [not_imp, not_lt] at hw'
      exact hw'
    refine ⟨fun _ => B, ⟨fun _ => hsub _ hm, fun _ _ hw => hw.1,
      fun _ => hp, ?_⟩, fun _ => hm⟩
    filter_upwards [ae_le_topEdge hR S] with ω hω
    intro hw
    exact ⟨0, fun _ _ _ hw' => (hω hw).trans hw'.2⟩

/-- Average over a cell, with the formula used only when its mass is
positive and finite. -/
def cellMean (μ : Measure Ω) (D : Set Ω) (Y : Ω → ℝ) : ℝ :=
  (μ D).toReal⁻¹ * (∫ ω in D, Y ω ∂μ)

theorem cellMean_bounds [IsFiniteMeasure μ] (hY : UnitRV μ Y)
    (hd : MeasurableSet D) (hp : μ D ≠ 0) {l u : ℝ}
    (hb : ∀ᵐ ω ∂μ, ω ∈ D → l ≤ Y ω ∧ Y ω ≤ u) :
    l ≤ cellMean μ D Y ∧ cellMean μ D Y ≤ u := by
  have hmass : 0 < (μ D).toReal := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have hi : Integrable Y (μ.restrict D) :=
    hY.integrable.mono_measure Measure.restrict_le_self
  have h : ∀ᵐ ω ∂μ.restrict D, l ≤ Y ω ∧ Y ω ≤ u := by
    filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem (μ := μ) hd] with ω hω hw
    exact hω hw
  have h₁ : (∫ _ω in D, l ∂μ) ≤ ∫ ω in D, Y ω ∂μ :=
    integral_mono_ae (integrable_const _) hi (h.mono fun _ hω => hω.1)
  have h₂ : (∫ ω in D, Y ω ∂μ) ≤ ∫ _ω in D, u ∂μ :=
    integral_mono_ae hi (integrable_const _) (h.mono fun _ hω => hω.2)
  rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at h₁ h₂
  rw [cellMean, mul_comm (μ D).toReal⁻¹, ← div_eq_mul_inv,
    le_div_iff₀ hmass, div_le_iff₀ hmass]
  constructor <;> linarith only [h₁, h₂]

/-- The same rank probe works for every ordered variable. Thus the
posterior endpoint can be recovered using linear averages, without
assuming that essential suprema commute with integration. -/
theorem RankProbe.limit [IsFiniteMeasure μ] {D : ℕ → Set Ω}
    (hd : RankProbe μ S R D) (hY : UnitRV μ Y) (ho : OrderedBy μ R Y) :
    Tendsto (fun n => cellMean μ (D n) Y) atTop (𝓝 (topEdge μ S Y)) := by
  have hs : μ S ≠ 0 := by
    intro h
    exact hd.positive 0 (measure_mono_null (hd.sub 0) h)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := topEdge_tail hY hs (sub_lt_self (topEdge μ S Y) hε)
  unfold OrderedBy at ho
  obtain ⟨ω, hw, hω, hc⟩ := witness_on hp (ho.and hd.cofinal)
  obtain ⟨N, hN⟩ := hc hw.1
  filter_upwards [eventually_ge_atTop N] with n hn
  have hb : ∀ᵐ ω' ∂μ, ω' ∈ D n →
      Y ω ≤ Y ω' ∧ Y ω' ≤ topEdge μ S Y := by
    filter_upwards [hω, ae_le_topEdge hY S] with ω' hω' hu
    intro hw'
    exact ⟨hω'.1 (hN n hn ω' hw'), hu (hd.sub n hw')⟩
  have hmean := cellMean_bounds hY (hd.measurable n) (hd.positive n) hb
  have hlow : topEdge μ S Y - ε < Y ω := hw.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hlow, hmean.1, hmean.2, hε]

/-- A common rank distribution preserves the probe across receiver
messages. The exceptional set may initially depend on the cell. -/
theorem RankProbe.components [IsFiniteMeasure μ] {D : ℕ → Set Ω}
    (hd : RankProbe μ S R D) (h : Mixes μ ν P)
    (hmass : ∀ n, ∀ᵐ i ∂ν, P i (D n) = μ (D n)) :
    ∀ᵐ i ∂ν, RankProbe (P i) S R D := by
  have hall : ∀ᵐ i ∂ν, ∀ n, P i (D n) = μ (D n) := ae_all_iff.mpr hmass
  filter_upwards [hall, h.to_components hd.cofinal] with i hi hc
  refine ⟨hd.measurable, hd.sub, ?_, hc⟩
  intro n
  rw [hi n]
  exact hd.positive n

end RankProbes

section BoundedLimits

open Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S : Set Ω} {Y : Ω → ℝ}

/-- Relate an indicator payoff to its integral under the restricted law. -/
theorem indicator_cell_integral [IsFiniteMeasure μ] (hY : UnitRV μ Y)
    (hs : MeasurableSet S) :
    (∫ ω, S.indicator Y ω ∂μ) = ∫ ω in S, Y ω ∂μ := by
  classical
  have hi := (hY.indicator hs).integrable
  have i₁ : Integrable (S.indicator Y) (μ.restrict S) :=
    hi.mono_measure Measure.restrict_le_self
  have i₂ : Integrable (S.indicator Y) (μ.restrict Sᶜ) :=
    hi.mono_measure Measure.restrict_le_self
  have e₁ : S.indicator Y =ᵐ[μ.restrict S] Y := by
    filter_upwards [ae_restrict_mem (μ := μ) hs] with ω hw
    simp [hw]
  have e₂ : S.indicator Y =ᵐ[μ.restrict Sᶜ] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := μ) hs.compl] with ω hw
    simp [show ω ∉ S from hw]
  calc
    _ = (∫ ω in S, S.indicator Y ω ∂μ) +
        (∫ ω in Sᶜ, S.indicator Y ω ∂μ) := by
      rw [← integral_add_measure i₁ i₂, Measure.restrict_add_restrict_compl hs]
    _ = _ := by
      rw [integral_congr_ae e₁, integral_congr_ae e₂]
      simp

/-- Bounded convergence in the particular form used for public
variables. The proof uses the increasing events on which all subsequent
errors are small. It requires no bound on a stopping time or its mean. -/
theorem unit_expectation_limit [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ}
    {g : Ω → ℝ} (hf : ∀ n, Integrable (f n) μ) (hg : UnitRV μ g)
    (hb : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ f n ω ∧ f n ω ≤ 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  classical
  have hm (n : ℕ) := (hf n).aestronglyMeasurable.aemeasurable
  let F (n : ℕ) := (hm n).mk (f n)
  have hF (n : ℕ) : Measurable (F n) := (hm n).measurable_mk
  have he : ∀ᵐ ω ∂μ, ∀ n, f n ω = F n ω :=
    ae_all_iff.mpr (fun n => (hm n).ae_eq_mk)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B : ℕ → Set Ω := fun n =>
    ⋂ k : ℕ, ⋂ (_ : n ≤ k), {ω | |F k ω - g ω| ≤ ε / 2}
  have hmB (n : ℕ) : MeasurableSet (B n) := by
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro _
    have hc : Continuous (fun t : ℝ => |t|) := continuous_abs
    exact measurableSet_le (hc.measurable.comp ((hF k).sub hg.measurable)) measurable_const
  have hmon : Monotone B := by
    intro n m hnm ω hw
    simp only [B, Set.mem_iInter, Set.mem_ofPred_eq] at hw ⊢
    exact fun k hk => hw k (hnm.trans hk)
  have hfull : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, B n := by
    filter_upwards [hlim, he] with ω hω heω
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp hω (ε / 2) (by linarith))
    apply Set.mem_iUnion.mpr
    refine ⟨n, ?_⟩
    simp only [B, Set.mem_iInter, Set.mem_ofPred_eq]
    intro k hk
    rw [← heω k, ← Real.dist_eq]
    exact (hn k hk).le
  have hmass : μ (⋃ n, B n) = 1 := by
    calc
      _ = μ Set.univ := by
        apply measure_congr
        apply ae_iff.mpr
        refine measure_mono_null ?_ (ae_iff.mp hfull)
        intro ω hω hw
        apply hω
        exact ⟨fun _ => Set.mem_univ ω, fun _ => hw⟩
      _ = 1 := measure_univ
  have ht : Tendsto (fun n => μ (B n)) atTop (𝓝 1) := by
    rw [← hmass]
    exact tendsto_measure_iUnion_atTop hmon
  have ht' : Tendsto (fun n => (μ (B n)).toReal) atTop (𝓝 1) := by
    have ht₀ := (ENNReal.tendsto_toReal (show (1 : ENNReal) ≠ ⊤ by simp)).comp ht
    simpa only [Function.comp_def, ENNReal.toReal_one] using ht₀
  have hbig : ∀ᶠ n in atTop, 1 - ε / 2 < (μ (B n)).toReal :=
    (tendsto_order.mp ht').1 _ (by linarith)
  filter_upwards [hbig] with n hn
  let H := (B n).indicator (fun _ => (1 : ℝ))
  have hH : UnitRV μ H := (UnitRV.one μ).indicator (hmB n)
  have hmean : (∫ ω, H ω ∂μ) = (μ (B n)).toReal := by
    dsimp only [H]
    rw [indicator_cell_integral (UnitRV.one μ) (hmB n), integral_const,
      smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_one]
  let U : Ω → ℝ := fun ω => 1 + ε / 2 - H ω
  have iU : Integrable U μ := (integrable_const _).sub hH.integrable
  have hU : (∫ ω, U ω ∂μ) < ε := by
    dsimp only [U]
    rw [integral_sub (integrable_const _) hH.integrable, hmean]
    simp only [integral_const, probReal_univ, one_smul]
    linarith only [hn]
  have hbound : ∀ᵐ ω ∂μ, f n ω - g ω ≤ U ω ∧ g ω - f n ω ≤ U ω := by
    filter_upwards [hb n, hg.bounds, he] with ω hfω hgω heω
    by_cases hw : ω ∈ B n
    · have hw' := hw
      simp only [B, Set.mem_iInter, Set.mem_ofPred_eq] at hw'
      have h₀ := hw' n le_rfl
      rw [← heω n, abs_le] at h₀
      simp only [U, H, Set.indicator_of_mem hw]
      constructor <;> linarith only [h₀.1, h₀.2]
    · simp only [U, H, Set.indicator_of_notMem hw]
      constructor <;> linarith only [hfω.1, hfω.2, hgω.1, hgω.2, hε]
  have h₁ : (∫ ω, f n ω - g ω ∂μ) ≤ ∫ ω, U ω ∂μ :=
    integral_mono_ae ((hf n).sub hg.integrable) iU (hbound.mono fun _ h => h.1)
  have h₂ : (∫ ω, g ω - f n ω ∂μ) ≤ ∫ ω, U ω ∂μ :=
    integral_mono_ae (hg.integrable.sub (hf n)) iU (hbound.mono fun _ h => h.2)
  rw [integral_sub (hf n) hg.integrable] at h₁
  rw [integral_sub hg.integrable (hf n)] at h₂
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [h₁, h₂, hU]

end BoundedLimits

section ReceiverEdgeAveraging

open Filter Topology

variable {Ω I : Type*} {test : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] [MeasurableSpace I]
  {μ : Measure Ω} {ν : Measure I} {P : I → Measure Ω}
  {S D : Set Ω} {R Y M : Ω → ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- If a cell has the same probability in every component, and the
integrals of the old and new continuation means agree on the cell,
then the new cell averages integrate to the old cell average. -/
theorem Mixes.cellMean_average (h : Mixes μ ν P)
    (hd : MeasurableSet D) (hY : UnitRV μ Y)
    (hmass : ∀ᵐ i ∂ν, P i D = μ D)
    (hmatch : (∫ ω in D, Y ω ∂μ) = ∫ ω in D, M ω ∂μ) :
    Integrable (fun i => cellMean (P i) D Y) ν ∧
      (∫ i, cellMean (P i) D Y ∂ν) = cellMean μ D M := by
  obtain ⟨_, hi, he⟩ := h.split _ (hY.indicator hd).integrable
  have hcomp : (fun i => (μ D).toReal⁻¹ * avg P (D.indicator Y) i) =ᵐ[ν]
      (fun i => cellMean (P i) D Y) := by
    filter_upwards [hmass, h.prob, h.unit_components hY] with i hm hp hy
    letI : IsProbabilityMeasure (P i) := hp
    unfold cellMean avg
    rw [hm, indicator_cell_integral hy hd]
  have hi' : Integrable (fun i => (μ D).toReal⁻¹ * avg P (D.indicator Y) i) ν :=
    hi.const_mul _
  refine ⟨hi'.congr hcomp, ?_⟩
  rw [integral_congr_ae hcomp.symm, integral_const_mul, ← he,
    indicator_cell_integral hY hd, hmatch]
  rfl

/-- An endpoint averaging theorem for arbitrary posterior laws. The
information `test` contains the rank and group. The hypotheses state
preservation of this information's distribution and equality of the
old and new means integrated on its events. The proof uses one common
sequence of rank probes and bounded convergence. -/
theorem Mixes.topEdge_average (h : Mixes μ ν P)
    (hp : ∀ E : Set Ω, MeasurableSet E → Measurable (fun i => P i E))
    (hsub : test ≤ mΩ) (hs : MeasurableSet[test] S)
    (hr : Measurable[test] R) (hR : UnitRV μ R)
    (hM : UnitRV μ M) (hY : UnitRV μ Y)
    (hmass : ∀ E : Set Ω, MeasurableSet[test] E → ∀ᵐ i ∂ν, P i E = μ E)
    (hmatch : ∀ E : Set Ω, MeasurableSet[test] E →
      (∫ ω in E, Y ω ∂μ) = ∫ ω in E, M ω ∂μ)
    (ho : OrderedBy μ R M) (ho' : ∀ᵐ i ∂ν, OrderedBy (P i) R Y) :
    (∫ i, topEdge (P i) S Y ∂ν) = topEdge μ S M := by
  by_cases hzero : μ S = 0
  · have he : (fun i => topEdge (P i) S Y) =ᵐ[ν] (fun _ => (0 : ℝ)) := by
      filter_upwards [hmass S hs] with i hi
      exact topEdge_null (hi.trans hzero) Y
    rw [topEdge_null hzero M, integral_congr_ae he]
    simp
  obtain ⟨D, hd, htest⟩ := rankProbe_exists hsub hs hr hR hzero
  have hm (n : ℕ) := hmass (D n) (htest n)
  have hprobes := hd.components h hm
  have hcell (n : ℕ) := h.cellMean_average (hd.measurable n) hY
    (hm n) (hmatch (D n) (htest n))
  let f : ℕ → I → ℝ := fun n i => cellMean (P i) (D n) Y
  let g : I → ℝ := fun i => topEdge (P i) S Y
  have hg : UnitRV ν g :=
    ⟨measurable_topEdge hp (hsub _ hs) hY.measurable,
      Filter.Eventually.of_forall (fun i => topEdge_range (P i) S Y)⟩
  have hf (n : ℕ) : Integrable (f n) ν := (hcell n).1
  have hb (n : ℕ) : ∀ᵐ i ∂ν, 0 ≤ f n i ∧ f n i ≤ 1 := by
    filter_upwards [h.prob, h.unit_components hY, hprobes] with i hi hy hd'
    letI : IsProbabilityMeasure (P i) := hi
    exact cellMean_bounds hy (hd'.measurable n) (hd'.positive n)
      (hy.bounds.mono fun _ hω _ => hω)
  have hlim : ∀ᵐ i ∂ν, Tendsto (fun n => f n i) atTop (𝓝 (g i)) := by
    filter_upwards [h.prob, h.unit_components hY, hprobes, ho']
      with i hi hy hd' ho''
    letI : IsProbabilityMeasure (P i) := hi
    exact hd'.limit hy ho''
  have ht := unit_expectation_limit hf hg hb hlim
  have he : (fun n => ∫ i, f n i ∂ν) = (fun n => cellMean μ (D n) M) := by
    funext n
    exact (hcell n).2
  rw [he] at ht
  exact tendsto_nhds_unique ht (hd.limit hM ho)

end ReceiverEdgeAveraging

end FE188



namespace FE188

section LowerEdgeAveraging

variable {Ω I : Type*} {test : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] [MeasurableSpace I]
  {μ : Measure Ω} {ν : Measure I} {P : I → Measure Ω}
  {S : Set Ω} {R Y M : Ω → ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The counterpart of upper-edge averaging for the essential infimum.
Reflection also takes care of empty groups. -/
theorem Mixes.baseEdge_average (h : Mixes μ ν P)
    (hp : ∀ E : Set Ω, MeasurableSet E → Measurable (fun i => P i E))
    (hsub : test ≤ mΩ) (hs : MeasurableSet[test] S)
    (hr : Measurable[test] R) (hR : UnitRV μ R)
    (hM : UnitRV μ M) (hY : UnitRV μ Y)
    (hmass : ∀ E : Set Ω, MeasurableSet[test] E → ∀ᵐ i ∂ν, P i E = μ E)
    (hmatch : ∀ E : Set Ω, MeasurableSet[test] E →
      (∫ ω in E, Y ω ∂μ) = ∫ ω in E, M ω ∂μ)
    (ho : OrderedBy μ R M) (ho' : ∀ᵐ i ∂ν, OrderedBy (P i) R Y) :
    (∫ i, baseEdge (P i) S Y ∂ν) = baseEdge μ S M := by
  have hmatch' : ∀ E : Set Ω, MeasurableSet[test] E →
      (∫ ω in E, 1 - Y ω ∂μ) = ∫ ω in E, 1 - M ω ∂μ := by
    intro E hE
    have iy : Integrable Y (μ.restrict E) :=
      hY.integrable.mono_measure Measure.restrict_le_self
    have im : Integrable M (μ.restrict E) :=
      hM.integrable.mono_measure Measure.restrict_le_self
    rw [integral_sub (integrable_const _) iy, integral_sub (integrable_const _) im,
      hmatch E hE]
  have he := h.topEdge_average hp hsub hs (measurable_const.sub hr)
    hR.reflect hM.reflect hY.reflect hmass hmatch' ho.reflect
    (ho'.mono (fun _ hi => hi.reflect))
  have hu : UnitRV ν (fun i => topEdge (P i) S (fun ω => 1 - Y ω)) :=
    ⟨measurable_topEdge hp (hsub _ hs) hY.reflect.measurable,
      Filter.Eventually.of_forall (fun i => topEdge_range _ _ _)⟩
  unfold baseEdge
  rw [integral_sub (integrable_const _) hu.integrable, he]
  simp

end LowerEdgeAveraging

section Interpolation

/-- Interpolation of the two posterior endpoints. -/
def blend (a l u : ℝ) : ℝ := (1 - a) * l + a * u

/-- Real division is total in Lean. Its value at zero implements the
zero-weight convention for a degenerate interval. -/
def fraction (l u z : ℝ) : ℝ := (z - l) / (u - l)

theorem fraction_spec {l u z : ℝ} (hl : l ≤ z) (hu : z ≤ u) :
    0 ≤ fraction l u z ∧ fraction l u z ≤ 1 ∧
      blend (fraction l u z) l u = z := by
  unfold fraction
  rcases lt_or_eq_of_le (hl.trans hu) with h | h
  · have hd := sub_pos.mpr h
    refine ⟨div_nonneg (sub_nonneg.mpr hl) hd.le,
      (div_le_one hd).2 (sub_le_sub_right hu l), ?_⟩
    unfold blend
    linarith only [div_mul_cancel₀ (z - l) hd.ne']
  · have hz : z = l := by linarith
    subst z
    simp [blend]

theorem blend_inside {a l u : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hlu : l ≤ u) :
    l ≤ blend a l u ∧ blend a l u ≤ u := by
  unfold blend
  constructor
  · linarith only [mul_nonneg ha (sub_nonneg.mpr hlu)]
  · linarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hlu)]

theorem integral_blend {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {L U : Ω → ℝ} (hL : UnitRV μ L) (hU : UnitRV μ U)
    (a : ℝ) :
    (∫ ω, blend a (L ω) (U ω) ∂μ) =
      blend a (∫ ω, L ω ∂μ) (∫ ω, U ω ∂μ) := by
  have i₁ : Integrable (fun ω => (1 - a) * L ω) μ := hL.integrable.const_mul _
  have i₂ : Integrable (fun ω => a * U ω) μ := hU.integrable.const_mul _
  unfold blend
  rw [integral_add i₁ i₂, integral_const_mul, integral_const_mul]

end Interpolation

section PublicInformation

variable {Ω : Type*} {test : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {T M N Z W : Ω → ℝ} {x : ℝ}

/-- A public observation, represented on the space of complete plays.
The conditional law refers to the same space of plays. The last field
says that conditioning fixes every observable real-valued variable. -/
structure PublicView (μ : Measure Ω) where
  post : Ω → Measure Ω
  mix : Mixes μ μ post
  info : MeasurableSpace Ω
  sub : info ≤ mΩ
  kernel : ∀ E : Set Ω, MeasurableSet[mΩ] E → Measurable[info] (fun ω => post ω E)
  fixes : ∀ F : Ω → ℝ, Measurable[info] F →
    ∀ᵐ ω ∂μ, ∀ᵐ v ∂post ω, F v = F ω

/-- Probabilistic relations between the view just after revealing the
sender's message for conditioning and the view after both messages.
The test information will represent the state. The distributional
condition expresses conditional independence of the receiver's message
and the state. No conditional action means occur in these fields. -/
structure ReceiverReveal {Ξ : Type*} (obs : MeasurableSpace Ξ)
    [base : MeasurableSpace Ξ] {ρ : Measure Ξ} (H G : PublicView ρ) : Prop where
  sub : obs ≤ base
  refines : H.info ≤ G.info
  tower : ∀ᵐ ω ∂ρ, Mixes (H.post ω) (H.post ω) G.post
  independent : ∀ᵐ ω ∂ρ, ∀ E : Set Ξ, MeasurableSet[obs] E →
    ∀ᵐ v ∂H.post ω, G.post v E = H.post ω E

namespace PublicView

variable (V : PublicView μ)

def leftEnd (T M : Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  topEdge (V.post ω) {v | T v < x} M

def rightEnd (T M : Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  baseEdge (V.post ω) {v | x ≤ T v} M

theorem kernel_measurable (E : Set Ω) (he : MeasurableSet E) :
    Measurable (fun ω => V.post ω E) :=
  (V.kernel E he).mono V.sub le_rfl

theorem left_visible (ht : Measurable T) (hm : Measurable M) (x : ℝ) :
    Measurable[V.info] (V.leftEnd T M x) := by
  exact @measurable_topEdge Ω Ω mΩ V.info V.post {v | T v < x} M
    V.kernel (measurableSet_lt ht measurable_const) hm

theorem right_visible (ht : Measurable T) (hm : Measurable M) (x : ℝ) :
    Measurable[V.info] (V.rightEnd T M x) := by
  exact @measurable_baseEdge Ω Ω mΩ V.info V.post {v | x ≤ T v} M
    V.kernel (measurableSet_le measurable_const ht) hm

theorem left_unit (ht : Measurable T) (hm : Measurable M) (x : ℝ) :
    UnitRV μ (V.leftEnd T M x) :=
  ⟨(V.left_visible ht hm x).mono V.sub le_rfl,
    Filter.Eventually.of_forall (fun _ => topEdge_range _ _ _)⟩

theorem right_unit (ht : Measurable T) (hm : Measurable M) (x : ℝ) :
    UnitRV μ (V.rightEnd T M x) :=
  ⟨(V.right_visible ht hm x).mono V.sub le_rfl,
    Filter.Eventually.of_forall (fun _ => baseEdge_range _ _ _)⟩

variable [IsProbabilityMeasure μ]

/-- A public variable between the realized continuation means of the
lower and upper groups lies in the conditional interval almost surely. -/
theorem within (hvis : Measurable[V.info] Z) (hZ : UnitRV μ Z)
    (hs : Separates μ T M Z x) :
    ∀ᵐ ω ∂μ, V.leftEnd T M x ω ≤ Z ω ∧ Z ω ≤ V.rightEnd T M x ω := by
  filter_upwards [V.fixes Z hvis, hZ.bounds, V.mix.to_components hs.low,
    V.mix.to_components hs.high] with ω hf hz hl hr
  constructor
  · apply topEdge_le hz.1
    filter_upwards [hl, hf] with v hv he
    intro hw
    exact (hv hw).trans he.le
  · apply le_baseEdge hz.2
    filter_upwards [hr, hf] with v hv he
    intro hw
    exact he.ge.trans (hv hw)

/-- Conversely interval membership implies separation on the actual
play. Measurability permits the return from the conditional laws. -/
theorem separates (ht : Measurable T) (hM : UnitRV μ M)
    (hvis : Measurable[V.info] Z)
    (hin : ∀ᵐ ω ∂μ, V.leftEnd T M x ω ≤ Z ω ∧ Z ω ≤ V.rightEnd T M x ω) :
    Separates μ T M Z x := by
  have hz : Measurable Z := hvis.mono V.sub le_rfl
  have he : ∀ᵐ ω ∂μ, (x ≤ T ω ∨ M ω ≤ Z ω) ∧ (T ω < x ∨ Z ω ≤ M ω) := by
    apply V.mix.from_components
    · exact ((measurableSet_le measurable_const ht).union
        (measurableSet_le hM.measurable hz)).inter
        ((measurableSet_lt ht measurable_const).union
          (measurableSet_le hz hM.measurable))
    · filter_upwards [hin, V.fixes Z hvis, V.mix.unit_components hM]
        with ω hi hf hm
      filter_upwards [hf, ae_le_topEdge hm {v | T v < x},
        baseEdge_le_ae hm {v | x ≤ T v}] with v hev hl hr
      rcases lt_or_ge (T v) x with h | h
      · exact ⟨Or.inr ((hl h).trans (hi.1.trans hev.ge)), Or.inl h⟩
      · exact ⟨Or.inl h, Or.inr (hev.le.trans (hi.2.trans (hr h)))⟩
  exact ⟨he.mono (fun _ h hl => h.1.resolve_left (not_le.mpr hl)),
    he.mono (fun _ h hr => h.2.resolve_left (not_lt.mpr hr))⟩

/-- A visible variable can be taken out of a conditional integral on
any event, including a type event invisible to the public. -/
theorem indicator_average (hvis : Measurable[V.info] Z) (hZ : UnitRV μ Z)
    {E : Set Ω} (he : MeasurableSet E) :
    ∀ᵐ ω ∂μ, avg V.post (E.indicator Z) ω = (V.post ω E).toReal * Z ω := by
  filter_upwards [V.fixes Z hvis, V.mix.prob, V.mix.unit_components hZ]
    with ω hf hp hu
  letI : IsProbabilityMeasure (V.post ω) := hp
  have heq : Z =ᵐ[(V.post ω).restrict E] (fun _ => Z ω) := ae_restrict_of_ae hf
  unfold avg
  rw [indicator_cell_integral hu he, integral_congr_ae heq, integral_const,
    smul_eq_mul, Measure.real, Measure.restrict_apply_univ]

/-- Conditioning fixes the truth value of a public event. -/
theorem fixes_event {E : Set Ω} (he : MeasurableSet[V.info] E) :
    ∀ᵐ ω ∂μ, ∀ᵐ v ∂V.post ω, v ∈ E ↔ ω ∈ E := by
  classical
  let F := E.indicator (fun _ => (1 : ℝ))
  have hf : Measurable[V.info] F := measurable_const.indicator he
  filter_upwards [V.fixes F hf] with ω hω
  filter_upwards [hω] with v hv
  by_cases hw : ω ∈ E <;> by_cases hv' : v ∈ E <;> simp [F, hw, hv'] at hv ⊢

end PublicView

namespace ReceiverReveal

variable [IsProbabilityMeasure μ] {H G : PublicView μ}

/-- Preservation of the integrals on state events follows from the
receiver's conditional independence and one conditional mean equation.
In particular the mean equation need only hold before the receiver's
message, with no state added to the conditioning information. -/
theorem preserve (r : ReceiverReveal test H G)
    (hZ : UnitRV μ Z) (hW : UnitRV μ W)
    (hz : Measurable[H.info] Z) (hw : Measurable[G.info] W)
    (hav : ∀ᵐ ω ∂μ, avg H.post W ω = Z ω)
    {E : Set Ω} (he : MeasurableSet[test] E) :
    (∫ ω in E, W ω ∂μ) = ∫ ω in E, Z ω ∂μ := by
  have hm := r.sub E he
  have hiW := (hW.indicator hm).integrable
  have hiZ := (hZ.indicator hm).integrable
  rw [← indicator_cell_integral hW hm, ← indicator_cell_integral hZ hm,
    (H.mix.split _ hiW).2.2, (H.mix.split _ hiZ).2.2]
  apply integral_congr_ae
  filter_upwards [H.indicator_average hz hZ hm, hav, r.tower, r.independent,
    H.mix.to_components (G.indicator_average hw hW hm),
    (H.mix.split _ hiW).1] with ω h₁ h₂ ht hind hg hi
  have hc : avg G.post (E.indicator W) =ᵐ[H.post ω]
      (fun v => (H.post ω E).toReal * W v) := by
    filter_upwards [hg, hind E he] with v hv hm'
    rw [hv, hm']
  rw [h₁]
  change (∫ v, E.indicator W v ∂H.post ω) = _
  rw [(ht.split _ hi).2.2, integral_congr_ae hc, integral_const_mul]
  exact congrArg (fun y : ℝ => (H.post ω E).toReal * y) h₂

/-- Construct one update of the public cutoff variable. The inputs here
are conditional ordering and integral identities for continuation means.
The endpoint averaging and interpolation are proved within the update. -/
theorem advance (r : ReceiverReveal test H G)
    (ht : Measurable[test] T) (hT : UnitRV μ T)
    (hM : UnitRV μ M) (hN : UnitRV μ N)
    (ho : ∀ᵐ ω ∂μ, OrderedBy (H.post ω) T M)
    (ho' : ∀ᵐ ω ∂μ, OrderedBy (G.post ω) T N)
    (hmatch : ∀ᵐ ω ∂μ, ∀ E : Set Ω, MeasurableSet[test] E →
      (∫ v in E, N v ∂H.post ω) = ∫ v in E, M v ∂H.post ω)
    (hz : Measurable[H.info] Z) (hZ : UnitRV μ Z)
    (hs : Separates μ T M Z x) :
    ∃ W : Ω → ℝ, Measurable[G.info] W ∧ UnitRV μ W ∧
      Separates μ T N W x ∧ (∀ᵐ ω ∂μ, avg H.post W ω = Z ω) := by
  let L := H.leftEnd T M x
  let U := H.rightEnd T M x
  let L' := G.leftEnd T N x
  let U' := G.rightEnd T N x
  let a : Ω → ℝ := fun ω => fraction (L ω) (U ω) (Z ω)
  let W : Ω → ℝ := fun ω => blend (a ω) (L' ω) (U' ω)
  have hL : Measurable[H.info] L := H.left_visible hT.measurable hM.measurable x
  have hU : Measurable[H.info] U := H.right_visible hT.measurable hM.measurable x
  have hL' : Measurable[G.info] L' := G.left_visible hT.measurable hN.measurable x
  have hU' : Measurable[G.info] U' := G.right_visible hT.measurable hN.measurable x
  have huL : UnitRV μ L' := G.left_unit hT.measurable hN.measurable x
  have huU : UnitRV μ U' := G.right_unit hT.measurable hN.measurable x
  have ha : Measurable[H.info] a := (hz.sub hL).div (hU.sub hL)
  have ha' : Measurable[G.info] a := ha.mono r.refines le_rfl
  have hw : Measurable[G.info] W :=
    ((measurable_const.sub ha').mul hL').add (ha'.mul hU')
  have ha_spec : ∀ᵐ ω ∂μ, 0 ≤ a ω ∧ a ω ≤ 1 ∧ blend (a ω) (L ω) (U ω) = Z ω := by
    filter_upwards [H.within hz hZ hs] with ω hω
    exact fraction_spec hω.1 hω.2
  have hinside : ∀ᵐ ω ∂μ, L' ω ≤ W ω ∧ W ω ≤ U' ω := by
    filter_upwards [ha_spec, ho', G.mix.unit_components hN] with ω hω hoω hu
    exact blend_inside hω.1 hω.2.1 (hoω.interval hu x)
  have hW : UnitRV μ W := by
    refine ⟨hw.mono G.sub le_rfl, ?_⟩
    filter_upwards [hinside, huL.bounds, huU.bounds] with ω hω hl hu
    exact ⟨hl.1.trans hω.1, hω.2.trans hu.2⟩
  refine ⟨W, hw, hW, G.separates hT.measurable hN hw hinside, ?_⟩
  have hlset : MeasurableSet[test] {v | T v < x} := measurableSet_lt ht measurable_const
  have hrset : MeasurableSet[test] {v | x ≤ T v} := measurableSet_le measurable_const ht
  filter_upwards [H.mix.prob, r.tower, r.independent, hmatch, ho,
    H.mix.to_components ho', H.mix.unit_components hT,
    H.mix.unit_components hM, H.mix.unit_components hN,
    H.mix.unit_components huL, H.mix.unit_components huU,
    H.fixes a ha, ha_spec] with ω hp hm hind he h₀ h₁ h₂ h₃ h₄ h₅ h₆ hfix hspec
  letI : IsProbabilityMeasure (H.post ω) := hp
  have eL : (∫ v, L' v ∂H.post ω) = L ω :=
    hm.topEdge_average G.kernel_measurable r.sub hlset ht h₂ h₃ h₄ hind he h₀ h₁
  have eU : (∫ v, U' v ∂H.post ω) = U ω :=
    hm.baseEdge_average G.kernel_measurable r.sub hrset ht h₂ h₃ h₄ hind he h₀ h₁
  have eW : W =ᵐ[H.post ω] (fun v => blend (a ω) (L' v) (U' v)) := by
    filter_upwards [hfix] with v hv
    change blend (a v) (L' v) (U' v) = _
    rw [hv]
  unfold avg
  rw [integral_congr_ae eW, integral_blend h₅ h₆, eL, eU]
  exact hspec.2.2

/-- A public stopping event permits freezing the update on that event.
The two continuation means coincide there because both already refer
to the terminal action. -/
theorem advance_frozen (r : ReceiverReveal test H G)
    (ht : Measurable[test] T) (hT : UnitRV μ T)
    (hM : UnitRV μ M) (hN : UnitRV μ N)
    (ho : ∀ᵐ ω ∂μ, OrderedBy (H.post ω) T M)
    (ho' : ∀ᵐ ω ∂μ, OrderedBy (G.post ω) T N)
    (hmatch : ∀ᵐ ω ∂μ, ∀ E : Set Ω, MeasurableSet[test] E →
      (∫ v in E, N v ∂H.post ω) = ∫ v in E, M v ∂H.post ω)
    (hz : Measurable[H.info] Z) (hZ : UnitRV μ Z)
    (hs : Separates μ T M Z x)
    {S : Set Ω} (hS : MeasurableSet[H.info] S)
    (hstop : ∀ᵐ ω ∂μ, ω ∈ S → M ω = N ω) :
    ∃ W : Ω → ℝ, Measurable[G.info] W ∧ UnitRV μ W ∧
      Separates μ T N W x ∧ (∀ ω ∈ S, W ω = Z ω) ∧
      ∀ E : Set Ω, MeasurableSet[test] E →
        (∫ ω in E, W ω ∂μ) = ∫ ω in E, Z ω ∂μ := by
  classical
  obtain ⟨V, hv, hV, hsep, hav⟩ := r.advance ht hT hM hN ho ho' hmatch hz hZ hs
  let W : Ω → ℝ := fun ω => if ω ∈ S then Z ω else V ω
  have hw : Measurable[G.info] W :=
    Measurable.ite (r.refines _ hS) (hz.mono r.refines le_rfl) hv
  have hW : UnitRV μ W := by
    refine ⟨hw.mono G.sub le_rfl, ?_⟩
    filter_upwards [hZ.bounds, hV.bounds] with ω hzω hvω
    by_cases h : ω ∈ S
    · simpa [W, h] using hzω
    · simpa [W, h] using hvω
  have hsW : Separates μ T N W x := by
    constructor
    · filter_upwards [hstop, hs.low, hsep.low] with ω he hl hl'
      intro h
      by_cases hw' : ω ∈ S
      · simpa [W, hw', ← he hw'] using hl h
      · simpa [W, hw'] using hl' h
    · filter_upwards [hstop, hs.high, hsep.high] with ω he hr hr'
      intro h
      by_cases hw' : ω ∈ S
      · simpa [W, hw', ← he hw'] using hr h
      · simpa [W, hw'] using hr' h
  have haW : ∀ᵐ ω ∂μ, avg H.post W ω = Z ω := by
    filter_upwards [H.fixes_event hS, H.fixes Z hz, H.mix.prob, hav]
      with ω hmem hfix hp havω
    letI : IsProbabilityMeasure (H.post ω) := hp
    by_cases h : ω ∈ S
    · have he : W =ᵐ[H.post ω] (fun _ => Z ω) := by
        filter_upwards [hmem, hfix] with v hv' he'
        simp [W, hv'.mpr h, he']
      unfold avg
      rw [integral_congr_ae he]
      simp
    · have he : W =ᵐ[H.post ω] V := by
        filter_upwards [hmem] with v hv'
        simp [W, show v ∉ S from fun h' => h (hv'.mp h')]
      exact (integral_congr_ae he).trans havω
  refine ⟨W, hw, hW, hsW, ?_, ?_⟩
  · intro ω h
    simp [W, h]
  · intro E hE
    exact r.preserve hZ hW hz hw haW hE

end ReceiverReveal

end PublicInformation

section StateTests

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {P : ℝ → Measure Ω} {T Z W : Ω → ℝ} [IsProbabilityMeasure μ]

/-- Disintegration on an arbitrary Borel set of states. -/
theorem StateLaw.indicator_split (h : StateLaw μ T P) (hZ : UnitRV μ Z)
    {D : Set ℝ} (hd : MeasurableSet D) :
    Integrable (D.indicator (avg P Z)) prior ∧
      (∫ ω in T ⁻¹' D, Z ω ∂μ) = ∫ t, D.indicator (avg P Z) t ∂prior := by
  classical
  have he := h.measurable hd
  obtain ⟨_, hi, hs⟩ := h.mix.split _ (hZ.indicator he).integrable
  have heq : avg P ((T ⁻¹' D).indicator Z) =ᵐ[prior] D.indicator (avg P Z) := by
    filter_upwards [h.pins] with t ht
    by_cases htd : t ∈ D
    · have h₁ : (T ⁻¹' D).indicator Z =ᵐ[P t] Z := by
        filter_upwards [ht] with ω hω
        have hmem : ω ∈ T ⁻¹' D := by
          change T ω ∈ D
          rw [hω]
          exact htd
        simp [hmem]
      rw [Set.indicator_of_mem htd]
      exact integral_congr_ae h₁
    · have h₁ : (T ⁻¹' D).indicator Z =ᵐ[P t] (fun _ => (0 : ℝ)) := by
        filter_upwards [ht] with ω hω
        have hmem : ω ∉ T ⁻¹' D := by
          change T ω ∉ D
          rw [hω]
          exact htd
        simp [hmem]
      rw [Set.indicator_of_notMem htd]
      unfold avg
      rw [integral_congr_ae h₁]
      simp
  refine ⟨hi.congr heq, ?_⟩
  rw [← indicator_cell_integral hZ he, hs, integral_congr_ae heq]

/-- Equality of integrals on observable events identifies the two
variables when their comparison has an observable version. -/
theorem observed_integrals_eq {Ξ : Type*} {j : MeasurableSpace Ξ}
    [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ} {f g : Ξ → ℝ} {B : Set Ξ}
    (hb : MeasurableSet[j] B)
    (hpos : ∀ᵐ t ∂ν, t ∈ B → 0 ≤ f t - g t)
    (hneg : ∀ᵐ t ∂ν, t ∈ Bᶜ → f t - g t ≤ 0)
    (h : ∀ D : Set Ξ, MeasurableSet[j] D →
      Integrable (D.indicator f) ν ∧ Integrable (D.indicator g) ν ∧
      (∫ t, D.indicator f t ∂ν) = ∫ t, D.indicator g t ∂ν) :
    f =ᵐ[ν] g := by
  classical
  have htest : ∀ D : Set Ξ, MeasurableSet[j] D →
      ((∀ᵐ t ∂ν, t ∈ D → 0 ≤ f t - g t) ∨
       (∀ᵐ t ∂ν, t ∈ D → f t - g t ≤ 0)) →
      ∀ᵐ t ∂ν, t ∈ D → f t = g t := by
    intro D hd hs
    obtain ⟨i₁, i₂, he⟩ := h D hd
    let Y : Ξ → ℝ := fun t => D.indicator f t - D.indicator g t
    have iY : Integrable Y ν := i₁.sub i₂
    have hz : (∫ t, Y t ∂ν) = 0 := by
      dsimp only [Y]
      rw [integral_sub i₁ i₂, he, sub_self]
    have hsg : (∀ᵐ t ∂ν, 0 ≤ Y t) ∨ (∀ᵐ t ∂ν, Y t ≤ 0) := by
      rcases hs with hs | hs
      · left
        filter_upwards [hs] with t ht
        by_cases hw : t ∈ D
        · simpa only [Y, Set.indicator_of_mem hw] using ht hw
        · simp [Y, hw]
      · right
        filter_upwards [hs] with t ht
        by_cases hw : t ∈ D
        · simpa only [Y, Set.indicator_of_mem hw] using ht hw
        · simp [Y, hw]
    filter_upwards [vanish_of_sign iY hz hsg] with t ht
    intro hw
    apply sub_eq_zero.mp
    simpa only [Y, Set.indicator_of_mem hw] using ht
  filter_upwards [htest B hb (Or.inl hpos), htest Bᶜ hb.compl (Or.inr hneg)]
    with t hp hn
  by_cases ht : t ∈ B
  · exact hp ht
  · exact hn ht

theorem visible_integrals_eq {Ξ : Type*} {j : MeasurableSpace Ξ}
    [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ} {f g : Ξ → ℝ}
    (hf : Measurable[j] f) (hg : Measurable[j] g)
    (h : ∀ D : Set Ξ, MeasurableSet[j] D →
      Integrable (D.indicator f) ν ∧ Integrable (D.indicator g) ν ∧
      (∫ t, D.indicator f t ∂ν) = ∫ t, D.indicator g t ∂ν) :
    f =ᵐ[ν] g := by
  apply observed_integrals_eq (B := {t | g t ≤ f t}) (measurableSet_le hg hf) _ _ h
  · exact Filter.Eventually.of_forall (fun _ ht => sub_nonneg.mpr ht)
  · exact Filter.Eventually.of_forall (fun _ ht => sub_nonpos.mpr (le_of_not_ge ht))

/-- Uniqueness of integrable functions from their integrals on all
measurable events. The functions may be measurable only up to null sets. -/
theorem unique_by_indicators {f g : ℝ → ℝ} (hf : Integrable f prior)
    (hg : Integrable g prior)
    (h : ∀ D : Set ℝ, MeasurableSet D →
      Integrable (D.indicator f) prior ∧ Integrable (D.indicator g) prior ∧
      (∫ t, D.indicator f t ∂prior) = ∫ t, D.indicator g t ∂prior) :
    f =ᵐ[prior] g := by
  classical
  let F : ℝ → ℝ := fun t => f t - g t
  have hi : Integrable F prior := hf.sub hg
  have hm := hi.aestronglyMeasurable.aemeasurable
  let B := {t | 0 ≤ hm.mk F t}
  have hb : MeasurableSet B := measurableSet_le measurable_const hm.measurable_mk
  have hpos : ∀ᵐ t ∂prior, t ∈ B → 0 ≤ F t := by
    filter_upwards [hm.ae_eq_mk] with t ht
    intro hw
    rw [ht]
    exact hw
  have hneg : ∀ᵐ t ∂prior, t ∈ Bᶜ → F t ≤ 0 := by
    filter_upwards [hm.ae_eq_mk] with t ht
    intro hw
    rw [ht]
    exact le_of_not_ge (show ¬ 0 ≤ hm.mk F t from hw)
  exact observed_integrals_eq hb hpos hneg h

/-- Equality of all state-event integrals is sufficient for equality of
conditional means, without choosing pointwise versions at null types. -/
theorem StateLaw.same_means (h : StateLaw μ T P) (hW : UnitRV μ W)
    (hZ : UnitRV μ Z)
    (htest : ∀ D : Set ℝ, MeasurableSet D →
      (∫ ω in T ⁻¹' D, W ω ∂μ) = ∫ ω in T ⁻¹' D, Z ω ∂μ) :
    avg P W =ᵐ[prior] avg P Z := by
  apply unique_by_indicators (h.mix.split _ hW.integrable).2.1
    (h.mix.split _ hZ.integrable).2.1
  intro D hd
  obtain ⟨i₁, e₁⟩ := h.indicator_split hW hd
  obtain ⟨i₂, e₂⟩ := h.indicator_split hZ hd
  exact ⟨i₁, i₂, e₁.symm.trans ((htest D hd).trans e₂)⟩

end StateTests

section UnboundedStopping

open Filter Topology

variable {Ω : Type*} {info : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {P : ℝ → Measure Ω} {T A : Ω → ℝ} [IsProbabilityMeasure μ]

/-- A countably indexed selection of observed variables is observed
when the selecting index is observed. -/
theorem measurable_selection_nat {τ : Ω → ℕ} {Z : ℕ → Ω → ℝ}
    (hτ : Measurable[info] τ) (hz : ∀ n, Measurable[info] (Z n)) :
    Measurable[info] (fun ω => Z (τ ω) ω) := by
  intro D hd
  have he : (fun ω => Z (τ ω) ω) ⁻¹' D =
      ⋃ n : ℕ, (τ ⁻¹' {n}) ∩ (Z n ⁻¹' D) := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨τ ω, rfl, h⟩
    · intro h
      obtain ⟨n, hn, hd'⟩ := Set.mem_iUnion.mp h
      change τ ω = n at hn
      change Z (τ ω) ω ∈ D
      rw [hn]
      exact hd'
  rw [he]
  exact MeasurableSet.iUnion (fun n =>
    (hτ (measurableSet_singleton n)).inter (hz n hd))

/-- Bounded convergence under the conditional laws of the state. The
rounds need no deterministic bound and their expectation need not exist. -/
theorem StateLaw.stopped_mean (h : StateLaw μ T P)
    {Z : ℕ → Ω → ℝ} {W : Ω → ℝ} {z : ℝ}
    (hu : ∀ n, UnitRV μ (Z n)) (hw : UnitRV μ W)
    (hav : ∀ n, ∀ᵐ t ∂prior, avg P (Z n) t = z)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (W ω))) :
    ∀ᵐ t ∂prior, avg P W t = z := by
  have h₁ : ∀ᵐ t ∂prior, ∀ n, UnitRV (P t) (Z n) :=
    ae_all_iff.mpr (fun n => h.mix.unit_components (hu n))
  have h₂ : ∀ᵐ t ∂prior, ∀ n, avg P (Z n) t = z := ae_all_iff.mpr hav
  filter_upwards [h.mix.prob, h₁, h₂, h.mix.unit_components hw,
    h.mix.to_components hlim] with t hp hu' hav' hw' hlim'
  letI : IsProbabilityMeasure (P t) := hp
  have ht := unit_expectation_limit (f := Z) (fun n => (hu' n).integrable)
    hw' (fun n => (hu' n).bounds) hlim'
  have he : (fun n => ∫ ω, Z n ω ∂P t) = (fun _ : ℕ => z) := funext hav'
  rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- A public process obtained by successive frozen updates yields a
terminal separator. `S n` is the event of having stopped by round n.
The index τ can take an arbitrary default value on the null event of
perpetual play. -/
theorem StateLaw.stop_separator (h : StateLaw μ T P)
    {Z M : ℕ → Ω → ℝ} {z x : ℝ} {τ : Ω → ℕ} {S : ℕ → Set Ω}
    (hsub : info ≤ mΩ) (hτ : Measurable[info] τ)
    (hstop : ∀ᵐ ω ∂μ, ω ∈ S (τ ω)) (hmono : Monotone S)
    (hvis : ∀ n, Measurable[info] (Z n)) (hu : ∀ n, UnitRV μ (Z n))
    (hav : ∀ n, ∀ᵐ t ∂prior, avg P (Z n) t = z)
    (hsep : ∀ n, Separates μ T (M n) (Z n) x)
    (hterm : ∀ n, ∀ᵐ ω ∂μ, ω ∈ S n → M n ω = A ω)
    (hfreeze : ∀ n, ∀ ω ∈ S n, Z (n + 1) ω = Z n ω) :
    ∃ W : Ω → ℝ, Measurable[info] W ∧ UnitRV μ W ∧
      (∀ᵐ t ∂prior, avg P W t = z) ∧ Separates μ T A W x := by
  let W : Ω → ℝ := fun ω => Z (τ ω) ω
  have hw : Measurable[info] W := measurable_selection_nat hτ hvis
  have hall : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ Z n ω ∧ Z n ω ≤ 1 :=
    ae_all_iff.mpr (fun n => (hu n).bounds)
  have hW : UnitRV μ W :=
    ⟨hw.mono hsub le_rfl, hall.mono (fun ω hω => hω (τ ω))⟩
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (W ω)) := by
    filter_upwards [hstop] with ω hω
    have he : ∀ n ≥ τ ω, Z n ω = W ω := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => exact (hfreeze n ω (hmono hn hω)).trans ih
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (τ ω)] with n hn
    exact (he n hn).symm
  have ht : ∀ᵐ ω ∂μ, ∀ n, ω ∈ S n → M n ω = A ω := ae_all_iff.mpr hterm
  have hl : ∀ᵐ ω ∂μ, ∀ n, T ω < x → M n ω ≤ Z n ω :=
    ae_all_iff.mpr (fun n => (hsep n).low)
  have hr : ∀ᵐ ω ∂μ, ∀ n, x ≤ T ω → Z n ω ≤ M n ω :=
    ae_all_iff.mpr (fun n => (hsep n).high)
  refine ⟨W, hw, hW, h.stopped_mean hu hW hav hlim, ?_, ?_⟩
  · filter_upwards [ht, hl, hstop] with ω htω hlω hsω
    intro htx
    exact (htω (τ ω) hsω).ge.trans (hlω (τ ω) htx)
  · filter_upwards [ht, hr, hstop] with ω htω hrω hsω
    intro hxt
    exact (hrω (τ ω) hxt).trans (htω (τ ω) hsω).le

end UnboundedStopping

end FE188



namespace FE188

section ContinuationOrder

variable {Ω : Type*} [MeasurableSpace Ω] {ρ μ : Measure Ω}
  {K : Ω → Measure Ω} {T A M H : Ω → ℝ} {b : ℝ}

/-- Continuation imitation comparisons, evaluated at the actual type
of the player contemplating the imitation. K v is the continuation law
conditional on the public history and type of v. -/
def CopyAt (ρ : Measure Ω) (K : Ω → Measure Ω) (b : ℝ)
    (T A : Ω → ℝ) : Prop :=
  ∀ᵐ v ∂ρ, ∀ᵐ w ∂ρ,
    (∫ u, senderLoss b (T w) (A u) ∂K w) ≤
      ∫ u, senderLoss b (T w) (A u) ∂K v

/-- A full-measure set of plays on which the continuation means are
ordered for every pair. This form of the statement is preserved when
an additional public observation is made. -/
def StrongOrder (ρ : Measure Ω) (T M : Ω → ℝ) : Prop :=
  ∃ p : Ω → Prop, (∀ᵐ v ∂ρ, p v) ∧
    ∀ v w, p v → p w → T v ≤ T w → M v ≤ M w

theorem StrongOrder.ordered (h : StrongOrder ρ T M) : OrderedBy ρ T M := by
  obtain ⟨p, hp, ho⟩ := h
  unfold OrderedBy
  filter_upwards [hp] with v hv
  filter_upwards [hp] with w hw
  exact ⟨ho v w hv hw, ho w v hw hv⟩

theorem StrongOrder.components [IsFiniteMeasure ρ] (h : StrongOrder ρ T M)
    (hm : Mixes ρ ρ K) : ∀ᵐ v ∂ρ, StrongOrder (K v) T M := by
  obtain ⟨p, hp, ho⟩ := h
  filter_upwards [hm.to_components hp] with v hv
  exact ⟨p, hv, ho⟩

/-- A countable family of comparisons gives a common full-measure set
of true types for all the eligible continuation lotteries. The type
law may have atoms or be singular. -/
theorem common_score_comparisons {Q : Ω → ℝ} {G : Ω → Prop}
    (hG : ∀ v, G v → 0 ≤ M v ∧ M v ≤ 1 ∧
      ∀ᵐ w ∂ρ, senderScore b (T w) (M v) (Q v) ≤
        senderScore b (T w) (M w) (Q w)) :
    ∀ᵐ w ∂ρ, ∀ v, G v → senderScore b (T w) (M v) (Q v) ≤
      senderScore b (T w) (M w) (Q w) := by
  let B : ℚ → ℚ → Prop := fun r s => ∃ v, G v ∧
    (s : ℝ) < senderScore b r (M v) (Q v)
  have ht : ∀ r s : ℚ, ∀ᵐ w ∂ρ, B r s → (r : ℝ) ≤ T w →
      (s : ℝ) < senderScore b (T w) (M w) (Q w) := by
    intro r s
    by_cases h : B r s
    · obtain ⟨v, hv, hs⟩ := h
      filter_upwards [(hG v hv).2.2] with w hw
      intro _ hr
      have hn := mul_nonneg (sub_nonneg.mpr hr) (hG v hv).1
      unfold senderScore at hs hw ⊢
      linarith only [hn, hs, hw]
    · exact Filter.Eventually.of_forall (fun _ h' => (h h').elim)
  have hall : ∀ᵐ w ∂ρ, ∀ r s : ℚ, B r s → (r : ℝ) ≤ T w →
      (s : ℝ) < senderScore b (T w) (M w) (Q w) :=
    ae_all_iff.mpr (fun r => ae_all_iff.mpr (ht r))
  filter_upwards [hall] with w hw
  intro v hv
  by_contra hn
  obtain ⟨s, hs, hs'⟩ := exists_rat_btwn (lt_of_not_ge hn)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn
    (show T w - (senderScore b (T w) (M v) (Q v) - (s : ℝ)) / 2 < T w by
      linarith only [hs'])
  have hB : B r s := by
    refine ⟨v, hv, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hG v hv).2.1 (sub_nonneg.mpr hr'.le)
    unfold senderScore at hr ⊢
    linarith only [hr, hmul]
  exact (not_lt_of_ge hs.le) (hw r s hB hr'.le)

/-- Derive strong ordering from imitation. H codes the public history.
The continuation kernel uses only that history and the sender's type,
so equal types at the same history have equal means, even at atoms. -/
theorem CopyAt.strong {c : ℝ} (hc : CopyAt ρ K b T A)
    (hp : ∀ᵐ v ∂ρ, IsProbabilityMeasure (K v))
    (ha : ∀ᵐ v ∂ρ, UnitRV (K v) A)
    (hm : ∀ᵐ v ∂ρ, avg K A v = M v)
    (hfix : ∀ᵐ v ∂ρ, H v = c)
    (huse : ∀ v w, H v = H w → T v = T w → K v = K w) :
    StrongOrder ρ T M := by
  let Q := avg K (fun u => A u ^ 2)
  let G : Ω → Prop := fun v => 0 ≤ M v ∧ M v ≤ 1 ∧
    ∀ᵐ w ∂ρ, senderScore b (T w) (M v) (Q v) ≤
      senderScore b (T w) (M w) (Q w)
  have hg : ∀ᵐ v ∂ρ, G v := by
    unfold CopyAt at hc
    filter_upwards [hp, ha, hm, hc] with v hpv hav hmv hv
    letI : IsProbabilityMeasure (K v) := hpv
    have hbnd : 0 ≤ M v ∧ M v ≤ 1 := by
      rw [← hmv]
      exact ⟨hav.moments.1, hav.moments.2.1⟩
    refine ⟨hbnd.1, hbnd.2, ?_⟩
    filter_upwards [hp, ha, hm, hv] with w hpw haw hmw hw
    letI : IsProbabilityMeasure (K w) := hpw
    rw [haw.sender_expectation b (T w), hav.sender_expectation b (T w)] at hw
    rw [← hmv, ← hmw]
    exact (sub_le_sub_iff_left _).mp hw
  have hcomp := common_score_comparisons (ρ := ρ) (T := T) (M := M)
    (Q := Q) (b := b) (G := G) (fun _ h => h)
  let p : Ω → Prop := fun v => G v ∧ avg K A v = M v ∧ H v = c ∧
    ∀ w, G w → senderScore b (T v) (M w) (Q w) ≤
      senderScore b (T v) (M v) (Q v)
  refine ⟨p, ?_, ?_⟩
  · filter_upwards [hg, hm, hfix, hcomp] with v h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  · intro v w hv hw hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have ho := ordered_of_imitation (hv.2.2.2 w hw.1) (hw.2.2.2 v hv.1)
      by_contra hn
      have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hlt)
        (sub_pos.mpr (lt_of_not_ge hn))
      exact (not_lt_of_ge ho) hneg
    · have he := huse v w (hv.2.2.1.trans hw.2.2.1.symm) heq
      rw [← hv.2.1, ← hw.2.1]
      unfold avg
      rw [he]

/-- Rational cutoffs suffice to recover ordering for distinct types.
Equal types are handled separately, allowing posterior atoms. -/
theorem ordered_of_rational_intervals (hM : UnitRV ρ M)
    (hint : ∀ q : ℚ, topEdge ρ {v | T v < (q : ℝ)} M ≤
      baseEdge ρ {v | (q : ℝ) ≤ T v} M)
    (heq : ∀ᵐ v ∂ρ, ∀ᵐ w ∂ρ, T v = T w → M v = M w) :
    OrderedBy ρ T M := by
  let good : Ω → Prop := fun v => ∀ q : ℚ,
    (T v < (q : ℝ) → M v ≤ topEdge ρ {w | T w < (q : ℝ)} M) ∧
    ((q : ℝ) ≤ T v → baseEdge ρ {w | (q : ℝ) ≤ T w} M ≤ M v)
  have hg : ∀ᵐ v ∂ρ, good v := by
    unfold good
    apply ae_all_iff.mpr
    intro q
    exact (ae_le_topEdge hM {v | T v < (q : ℝ)}).and
      (baseEdge_le_ae hM {v | (q : ℝ) ≤ T v})
  have hlt : ∀ v w, good v → good w → T v < T w → M v ≤ M w := by
    intro v w hv hw h
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    exact ((hv q).1 hq).trans ((hint q).trans ((hw q).2 hq'.le))
  unfold OrderedBy
  filter_upwards [hg, heq] with v hv he
  filter_upwards [hg, he] with w hw he'
  constructor
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · exact hlt v w hv hw h
    · exact (he' h).le
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · exact hlt w v hw hv h
    · exact (he' h.symm).ge

end ContinuationOrder

section Forecasts

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {T A M : Ω → ℝ}

/-- The information generated by the state alone. -/
def stateInfo (T : Ω → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap T inferInstance

theorem state_visible (T : Ω → ℝ) : Measurable[stateInfo T] T := by
  intro D hd
  exact ⟨D, hd, rfl⟩

/-- A refinement together with the conditional tower law on the original
play space. -/
structure PosteriorStep (V U : PublicView μ) : Prop where
  sub : V.info ≤ U.info
  tower : ∀ᵐ ω ∂μ, Mixes (V.post ω) (V.post ω) U.post

/-- A version of the conditional mean of the terminal action. -/
structure Forecast (V : PublicView μ) (A M : Ω → ℝ) : Prop where
  visible : Measurable[V.info] M
  mean : ∀ᵐ ω ∂μ, avg V.post A ω = M ω

namespace Forecast

variable {V U : PublicView μ} [IsProbabilityMeasure μ]

theorem unit (h : Forecast V A M) (ha : UnitRV μ A) : UnitRV μ M := by
  refine ⟨h.visible.mono V.sub le_rfl, ?_⟩
  filter_upwards [h.mean, V.mix.prob, V.mix.unit_components ha] with ω he hp hu
  letI : IsProbabilityMeasure (V.post ω) := hp
  rw [← he]
  exact ⟨hu.moments.1, hu.moments.2.1⟩

/-- As soon as the action has been revealed, its forecast equals the
realized action on the stopped event. -/
theorem on_stop (h : Forecast V A M) {S : Set Ω}
    (hs : MeasurableSet[V.info] S) (ha : Measurable[V.info] (S.indicator A)) :
    ∀ᵐ ω ∂μ, ω ∈ S → M ω = A ω := by
  classical
  filter_upwards [V.fixes_event hs, V.fixes _ ha, h.mean, V.mix.prob]
    with ω he hf hm hp
  letI : IsProbabilityMeasure (V.post ω) := hp
  intro hw
  have hc : A =ᵐ[V.post ω] (fun _ => A ω) := by
    filter_upwards [he, hf] with v hev hfv
    simpa [hw, hev.mpr hw] using hfv
  rw [← hm]
  unfold avg
  rw [integral_congr_ae hc]
  simp

/-- A forecast using the state agrees with the action on all state-event
integrals inside an earlier public posterior. State pinning is imposed
once, so the full-measure set works for every Borel state event. -/
theorem state_integrals (h : Forecast U A M) (ha : UnitRV μ A)
    (ht : Measurable[U.info] T) (r : PosteriorStep V U) :
    ∀ᵐ ω ∂μ, ∀ E : Set Ω, MeasurableSet[stateInfo T] E →
      (∫ v in E, A v ∂V.post ω) = ∫ v in E, M v ∂V.post ω := by
  classical
  have hm := h.unit ha
  have he : ∀ᵐ v ∂μ, ∀ E : Set Ω, MeasurableSet[stateInfo T] E →
      avg U.post (E.indicator A) v = avg U.post (E.indicator M) v := by
    filter_upwards [U.fixes T ht, U.fixes M h.visible, h.mean, U.mix.prob]
      with v htv hmv hmean hp
    letI : IsProbabilityMeasure (U.post v) := hp
    have hc : avg U.post A v = avg U.post M v := by
      rw [hmean]
      unfold avg
      rw [integral_congr_ae (show M =ᵐ[U.post v] (fun _ => M v) from hmv)]
      simp
    intro E hE
    change ∃ D : Set ℝ, MeasurableSet D ∧ T ⁻¹' D = E at hE
    obtain ⟨D, _, rfl⟩ := hE
    have pull (F : Ω → ℝ) : avg U.post ((T ⁻¹' D).indicator F) v =
        if T v ∈ D then avg U.post F v else 0 := by
      by_cases hd : T v ∈ D
      · rw [if_pos hd]
        apply integral_congr_ae
        filter_upwards [htv] with w hw
        have hmem : w ∈ T ⁻¹' D := by
          change T w ∈ D
          rw [hw]
          exact hd
        simp [hmem]
      · rw [if_neg hd]
        have hz : (T ⁻¹' D).indicator F =ᵐ[U.post v] (fun _ => (0 : ℝ)) := by
          filter_upwards [htv] with w hw
          have hmem : w ∉ T ⁻¹' D := by
            change T w ∉ D
            rw [hw]
            exact hd
          simp [hmem]
        unfold avg
        rw [integral_congr_ae hz]
        simp
    rw [pull A, pull M, hc]
  filter_upwards [V.mix.prob, V.mix.unit_components ha, V.mix.unit_components hm,
    V.mix.to_components he, r.tower] with ω hp hu hv heω hmix
  letI : IsProbabilityMeasure (V.post ω) := hp
  intro E hE
  have hmE : MeasurableSet E := by
    change ∃ D : Set ℝ, MeasurableSet D ∧ T ⁻¹' D = E at hE
    obtain ⟨D, hd, rfl⟩ := hE
    exact (ht.mono U.sub le_rfl) hd
  rw [← indicator_cell_integral hu hmE, ← indicator_cell_integral hv hmE,
    (hmix.split _ (hu.indicator hmE).integrable).2.2,
    (hmix.split _ (hv.indicator hmE).integrable).2.2]
  exact integral_congr_ae (heω.mono fun _ hω => hω E hE)

end Forecast

end Forecasts

section RoundIteration

variable {Ω : Type*} {info : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {P : ℝ → Measure Ω}
  {T A : Ω → ℝ} {b : ℝ}

/-- Conditional laws indexed by the round and the information disclosed.
`full` is the opening transcript, `half` adds the sender message,
`known` adds the state to the opening transcript, and `sent` adds the
state to the half transcript. The real code represents the opening
public history. These data contain no action moments or cutoff process. -/
structure RoundData (μ : Measure Ω) (T : Ω → ℝ) where
  full : ℕ → PublicView μ
  half : ℕ → PublicView μ
  known : ℕ → PublicView μ
  sent : ℕ → PublicView μ
  code : ℕ → Ω → ℝ
  observed : ∀ n, Measurable[(full n).info] (code n)
  uses : ∀ n v w, code n v = code n w → T v = T w →
    (known n).post v = (known n).post w
  root : ∀ᵐ ω ∂μ, (full 0).post ω = μ
  withType : ∀ n, (full n).info ≤ (known n).info
  seesType : ∀ n, Measurable[(known n).info] T
  remembers : ∀ n, (known n).info ≤ (sent n).info
  sender : ∀ n, PosteriorStep (full n) (half n)
  receiver : ∀ n, ReceiverReveal (stateInfo T) (half n) (full (n + 1))
  halfSent : ∀ n, PosteriorStep (half n) (sent n)
  halfNext : ∀ n, PosteriorStep (half n) (known (n + 1))
  stopped : ℕ → Set Ω
  publicStop : ∀ n, MeasurableSet[(full n).info] (stopped n)
  increasing : Monotone stopped
  time : Ω → ℕ
  terminates : ∀ᵐ ω ∂μ, ω ∈ stopped (time ω)

variable [IsProbabilityMeasure μ]

/-- Transfer a full-measure statement about the realized type to the
uniform type space. The predicate need not be Borel. -/
theorem StateLaw.transport (h : StateLaw μ T P) {p : ℝ → Prop}
    (hp : ∀ᵐ ω ∂μ, p (T ω)) : ∀ᵐ t ∂prior, p t := by
  filter_upwards [h.mix.prob, h.pins, h.mix.to_components hp] with t ht hpin hpt
  letI : IsProbabilityMeasure (P t) := ht
  obtain ⟨ω, _, he, hw⟩ := witness_on (show P t Set.univ ≠ 0 by simp)
    (hpin.and hpt)
  rw [← he]
  exact hw

/-- Copying at the opening history implies the fixed-report inequalities
for the state disintegration. -/
theorem StateLaw.root_copy (h : StateLaw μ T P) {K : Ω → Measure Ω}
    (hk : ∀ᵐ ω ∂μ, K ω = P (T ω)) (hc : CopyAt μ K b T A) :
    CopyOptimal b P A := by
  unfold CopyOptimal
  apply h.transport
  unfold CopyAt at hc
  filter_upwards [hk, hc] with v hv hcv
  apply h.transport
  filter_upwards [hk, hcv] with w hw hcw
  rw [hw, hv] at hcw
  exact hcw

namespace RoundData

variable (R : RoundData μ T) {M : ℕ → Ω → ℝ}

/-- Full-history ordering follows from conditional imitation. The
full-measure version is also inherited by the sender-message posterior. -/
theorem orders (ha : UnitRV μ A)
    (hm : ∀ n, Forecast (R.known n) A (M n))
    (hc : ∀ n, ∀ᵐ ω ∂μ, CopyAt ((R.full n).post ω) (R.known n).post b T A)
    (n : ℕ) :
    (∀ᵐ ω ∂μ, StrongOrder ((R.full n).post ω) T (M n)) ∧
    (∀ᵐ ω ∂μ, OrderedBy ((R.half n).post ω) T (M n)) := by
  have hfull : ∀ᵐ ω ∂μ, StrongOrder ((R.full n).post ω) T (M n) := by
    filter_upwards [hc n, (R.full n).mix.to_components (R.known n).mix.prob,
      (R.full n).mix.to_components ((R.known n).mix.unit_components ha),
      (R.full n).mix.to_components (hm n).mean,
      (R.full n).fixes (R.code n) (R.observed n)] with ω h₁ h₂ h₃ h₄ h₅
    exact h₁.strong h₂ h₃ h₄ h₅ (R.uses n)
  refine ⟨hfull, ?_⟩
  have hhalf : ∀ᵐ ω ∂μ, ∀ᵐ v ∂(R.full n).post ω,
      StrongOrder ((R.half n).post v) T (M n) := by
    filter_upwards [hfull, (R.full n).mix.prob, (R.sender n).tower]
      with ω ho hp ht
    letI : IsProbabilityMeasure ((R.full n).post ω) := hp
    exact ho.components ht
  have htransfer : ∀ᵐ ω ∂μ, ∀ᵐ v ∂(R.full n).post ω,
      OrderedBy ((R.half n).post v) T (M n) := by
    filter_upwards [hhalf] with ω hω
    filter_upwards [hω] with v hv
    exact hv.ordered
  have hu := (hm n).unit ha
  have ht : Measurable T := (R.seesType n).mono (R.known n).sub le_rfl
  have hcut (q : ℚ) : ∀ᵐ v ∂μ,
      (R.half n).leftEnd T (M n) (q : ℝ) v ≤
        (R.half n).rightEnd T (M n) (q : ℝ) v := by
    apply (R.full n).mix.from_components
    · exact measurableSet_le
        (((R.half n).left_visible ht hu.measurable (q : ℝ)).mono
          (R.half n).sub le_rfl)
        (((R.half n).right_visible ht hu.measurable (q : ℝ)).mono
          (R.half n).sub le_rfl)
    · filter_upwards [htransfer,
        (R.full n).mix.to_components ((R.half n).mix.unit_components hu)]
        with ω hω huω
      filter_upwards [hω, huω] with v hv huv
      exact hv.interval huv (q : ℝ)
  have hall : ∀ᵐ v ∂μ, ∀ q : ℚ,
      (R.half n).leftEnd T (M n) (q : ℝ) v ≤
        (R.half n).rightEnd T (M n) (q : ℝ) v := ae_all_iff.mpr hcut
  have hvis : Measurable[(R.half n).info] (R.code n) :=
    (R.observed n).mono (R.sender n).sub le_rfl
  filter_upwards [hall, (R.half n).mix.unit_components hu,
    (R.half n).fixes (R.code n) hvis,
    (R.half n).mix.to_components (hm n).mean] with ω hint hM hfix hav
  apply ordered_of_rational_intervals hM hint
  filter_upwards [hfix, hav] with v hcv hmv
  filter_upwards [hfix, hav] with w hcw hmw
  intro he
  rw [← hmv, ← hmw]
  unfold avg
  rw [R.uses n v w (hcv.trans hcw.symm) he]

end RoundData

end RoundIteration

end FE188



namespace FE188

section ForecastVariation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {V U : PublicView μ} {A M N Y : Ω → ℝ}

/-- A forecast may replace the final action in a product against a
bounded variable observed at the time of the forecast. -/
theorem Forecast.cross (h : Forecast V A M) (ha : UnitRV μ A)
    (hy : Measurable[V.info] Y) (hY : UnitRV μ Y) :
    (∫ ω, Y ω * A ω ∂μ) = ∫ ω, Y ω * M ω ∂μ := by
  have hM := h.unit ha
  rw [(V.mix.split _ (hY.mul ha).integrable).2.2,
    (V.mix.split _ (hY.mul hM).integrable).2.2]
  apply integral_congr_ae
  filter_upwards [V.fixes Y hy, V.fixes M h.visible, h.mean, V.mix.prob]
    with ω hfy hfm hm hp
  letI : IsProbabilityMeasure (V.post ω) := hp
  have e₁ : (fun v => Y v * A v) =ᵐ[V.post ω] (fun v => Y ω * A v) := by
    filter_upwards [hfy] with v hv
    rw [hv]
  have e₂ : (fun v => Y v * M v) =ᵐ[V.post ω] (fun _ => Y ω * M ω) := by
    filter_upwards [hfy, hfm] with v hv hw
    rw [hv, hw]
  unfold avg at hm ⊢
  rw [integral_congr_ae e₁, integral_const_mul, hm, integral_congr_ae e₂]
  simp

/-- The covariance of the forecast increment with the final action is
exactly the second moment of that increment. This identity does not
require any incentive assumptions. -/
theorem Forecast.increment_square (h : Forecast V A M) (h' : Forecast U A N)
    (hsub : V.info ≤ U.info) (ha : UnitRV μ A) :
    Integrable (fun ω => (N ω - M ω) ^ 2) μ ∧
    (∫ ω, (N ω - M ω) ^ 2 ∂μ) = ∫ ω, (N ω - M ω) * A ω ∂μ := by
  have hM := h.unit ha
  have hN := h'.unit ha
  have e₁ := h.cross ha h.visible hM
  have e₂ := h'.cross ha (h.visible.mono hsub le_rfl) hM
  have e₃ := h'.cross ha h'.visible hN
  have i₁ := (hN.mul hN).integrable
  have i₂ := (hM.mul hN).integrable
  have i₃ := (hM.mul hM).integrable
  have i₄ : Integrable (fun ω => N ω * N ω - M ω * N ω) μ := i₁.sub i₂
  have i₅ : Integrable (fun ω => M ω * N ω - M ω * M ω) μ := i₂.sub i₃
  have esq : (fun ω => (N ω - M ω) ^ 2) =
      (fun ω => (N ω * N ω - M ω * N ω) - (M ω * N ω - M ω * M ω)) := by
    funext ω
    ring
  have eprod : (fun ω => (N ω - M ω) * A ω) =
      (fun ω => N ω * A ω - M ω * A ω) := by
    funext ω
    ring
  rw [esq, eprod]
  refine ⟨i₄.sub i₅, ?_⟩
  rw [integral_sub i₄ i₅, integral_sub i₁ i₂, integral_sub i₂ i₃,
    integral_sub (hN.mul ha).integrable (hM.mul ha).integrable]
  linarith only [e₁, e₂, e₃]

/-- If a mean-preserving change of the law by the positive perturbation
leaves the expected action unchanged, the earlier forecast remains a
forecast after revealing the sender's message. -/
theorem Forecast.unchanged_of_tilt (h : Forecast V A M) (h' : Forecast U A N)
    (hsub : V.info ≤ U.info) (ha : UnitRV μ A)
    (he : (∫ ω, (1 + (N ω - M ω) / 2) * A ω ∂μ) = ∫ ω, A ω ∂μ) :
    Forecast U A M := by
  have hM := h.unit ha
  have hN := h'.unit ha
  have ip : Integrable (fun ω => (N ω - M ω) * A ω) μ := by
    apply ((hN.mul ha).integrable.sub (hM.mul ha).integrable).congr
    exact Filter.Eventually.of_forall (fun ω => (sub_mul (N ω) (M ω) (A ω)).symm)
  have ic : Integrable (fun ω => (1 / 2 : ℝ) * ((N ω - M ω) * A ω)) μ :=
    ip.const_mul _
  have ef : (fun ω => (1 + (N ω - M ω) / 2) * A ω) =
      (fun ω => A ω + (1 / 2 : ℝ) * ((N ω - M ω) * A ω)) := by
    funext ω
    ring
  rw [ef, integral_add ha.integrable ic, integral_const_mul] at he
  obtain ⟨hi, hs⟩ := h.increment_square h' hsub ha
  have hz : (∫ ω, (N ω - M ω) ^ 2 ∂μ) = 0 := by linarith only [he, hs]
  have hv := vanish_of_sign hi hz
    (Or.inl (Filter.Eventually.of_forall (fun _ => sq_nonneg _)))
  refine ⟨h.visible.mono hsub le_rfl, ?_⟩
  filter_upwards [h'.mean, hv] with ω hω hvω
  apply hω.trans
  by_contra hn
  exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)).ne' hvω

end ForecastVariation

section IteratePublicUpdates

variable {Ω : Type*} {info : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : ℝ → Measure Ω} {T A : Ω → ℝ} {b : ℝ}

namespace RoundData

variable (R : RoundData μ T) {M N : ℕ → Ω → ℝ}

/-- An opening forecast is already the action on every stopped history
where the action has publicly been determined. -/
theorem forecast_stopped (hm : ∀ n, Forecast (R.known n) A (M n))
    (hact : ∀ n, Measurable[(R.full n).info] ((R.stopped n).indicator A)) :
    ∀ n, ∀ᵐ ω ∂μ, ω ∈ R.stopped n → M n ω = A ω := by
  intro n
  exact (hm n).on_stop ((R.withType n) _ (R.publicStop n))
    ((hact n).mono (R.withType n) le_rfl)

/-- The conditional integral relation used by the receiver update is a
consequence of the two forecast laws and the conditional tower laws. -/
theorem match_forecasts (ha : UnitRV μ A)
    (hm : ∀ n, Forecast (R.known n) A (M n))
    (hs : ∀ n, Forecast (R.sent n) A (M n)) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ E : Set Ω, MeasurableSet[stateInfo T] E →
      (∫ v in E, M (n + 1) v ∂(R.half n).post ω) =
        ∫ v in E, M n v ∂(R.half n).post ω := by
  have ht : Measurable[(R.sent n).info] T :=
    (R.seesType n).mono (R.remembers n) le_rfl
  have h₁ := (hs n).state_integrals ha ht (R.halfSent n)
  have h₂ := (hm (n + 1)).state_integrals ha (R.seesType (n + 1)) (R.halfNext n)
  filter_upwards [h₁, h₂] with ω hω hω'
  intro E he
  exact (hω' E he).symm.trans (hω E he)

/-- Build the entire sequence of public cutoff variables by recursion.
Each successor is selected from the proven one-round construction.
The terminal selection uses almost sure termination only. -/
theorem separator (h : StateLaw μ T P) (ha : UnitRV μ A)
    (hm : ∀ n, Forecast (R.known n) A (M n))
    (hs : ∀ n, Forecast (R.sent n) A (M n))
    (hc : ∀ n, ∀ᵐ ω ∂μ, CopyAt ((R.full n).post ω) (R.known n).post b T A)
    (hsub : info ≤ mΩ) (hpublic : ∀ n, (R.full n).info ≤ info)
    (htime : Measurable[info] R.time)
    (hact : ∀ n, Measurable[(R.full n).info] ((R.stopped n).indicator A))
    (x : ℝ) :
    ∃ (z : ℝ) (W : Ω → ℝ), Measurable[info] W ∧ UnitRV μ W ∧
      (∀ᵐ t ∂prior, avg P W t = z) ∧ Separates μ T A W x := by
  have hu (n : ℕ) := (hm n).unit ha
  have ho (n : ℕ) := R.orders ha hm hc n
  have hend := R.forecast_stopped hm hact
  obtain ⟨ω₀, _, hroot, hord⟩ := witness_on (show μ Set.univ ≠ 0 by simp)
    (R.root.and (ho 0).1)
  rw [hroot] at hord
  let z := topEdge μ {v | T v < x} (M 0)
  have hz : UnitRV μ (fun _ => z) :=
    ⟨measurable_const, Filter.Eventually.of_forall (fun _ => topEdge_range _ _ _)⟩
  have hsep : Separates μ T (M 0) (fun _ => z) x := by
    refine ⟨ae_le_topEdge (hu 0) {v | T v < x}, ?_⟩
    have hi := hord.ordered.interval (hu 0) x
    filter_upwards [baseEdge_le_ae (hu 0) {v | x ≤ T v}] with v hv
    intro hx
    exact hi.trans (hv hx)
  have hav : ∀ᵐ t ∂prior, avg P (fun _ => z) t = z := by
    filter_upwards [h.mix.prob] with t hp
    letI : IsProbabilityMeasure (P t) := hp
    simp [avg]
  let C : ℕ → Type _ := fun n => {Z : Ω → ℝ //
    Measurable[(R.full n).info] Z ∧ UnitRV μ Z ∧
    (∀ᵐ t ∂prior, avg P Z t = z) ∧ Separates μ T (M n) Z x}
  let start : C 0 := ⟨fun _ => z, measurable_const, hz, hav, hsep⟩
  have step : ∀ n : ℕ, ∀ Z : C n, ∃ W : C (n + 1),
      ∀ ω ∈ R.stopped n, W.val ω = Z.val ω := by
    intro n Z
    have hvis : Measurable[(R.half n).info] Z.val :=
      Z.property.1.mono (R.sender n).sub le_rfl
    have hstop : ∀ᵐ ω ∂μ, ω ∈ R.stopped n → M n ω = M (n + 1) ω := by
      filter_upwards [hend n, hend (n + 1)] with ω hn hn'
      intro hw
      exact (hn hw).trans (hn' (R.increasing (Nat.le_succ n) hw)).symm
    have hnext : ∀ᵐ ω ∂μ, OrderedBy ((R.full (n + 1)).post ω) T (M (n + 1)) :=
      (ho (n + 1)).1.mono (fun _ hω => hω.ordered)
    obtain ⟨W, hw, hW, hsepW, hfreeze, htest⟩ :=
      (R.receiver n).advance_frozen (state_visible T) h.unit (hu n) (hu (n + 1))
        (ho n).2 hnext (R.match_forecasts ha hm hs n) hvis Z.property.2.1
        Z.property.2.2.2 ((R.sender n).sub _ (R.publicStop n)) hstop
    have he : avg P W =ᵐ[prior] avg P Z.val := by
      apply h.same_means hW Z.property.2.1
      intro D hd
      exact htest (T ⁻¹' D) ⟨D, hd, rfl⟩
    have hmean : ∀ᵐ t ∂prior, avg P W t = z := by
      filter_upwards [he, Z.property.2.2.1] with t ht ht'
      exact ht.trans ht'
    exact ⟨⟨W, hw, hW, hmean, hsepW⟩, hfreeze⟩
  let next : ∀ n : ℕ, C n → C (n + 1) :=
    fun n Z => Classical.choose (step n Z)
  let run : ∀ n : ℕ, C n := fun n => Nat.rec (motive := C) start next n
  refine ⟨z, h.stop_separator (Z := fun n => (run n).val) (M := M)
    (z := z) (x := x) hsub htime R.terminates R.increasing
    (fun n => (run n).property.1.mono (hpublic n) le_rfl)
    (fun n => (run n).property.2.1) (fun n => (run n).property.2.2.1)
    (fun n => (run n).property.2.2.2) hend ?_⟩
  intro n
  exact Classical.choose_spec (step n (run n))

/-- Conditional impossibility theorem. The remaining incentive inputs
are the continuation imitation inequalities and the invariance of the
mean action under the positive sender-message perturbation. The cutoff
process and all its bounds are constructed in the proof. -/
theorem strict_of_tilt (h : StateLaw μ T P) (ha : TerminalOptimal μ info T A)
    (hb : Bias b)
    (hm : ∀ n, Forecast (R.known n) A (M n))
    (hn : ∀ n, Forecast (R.sent n) A (N n))
    (hc : ∀ n, ∀ᵐ ω ∂μ, CopyAt ((R.full n).post ω) (R.known n).post b T A)
    (htilt : ∀ n, (∫ ω, (1 + (N n ω - M n ω) / 2) * A ω ∂μ) =
      ∫ ω, A ω ∂μ)
    (hk : ∀ᵐ ω ∂μ, (R.known 0).post ω = P (T ω))
    (hpublic : ∀ n, (R.full n).info ≤ info)
    (htime : Measurable[info] R.time)
    (hact : ∀ n, Measurable[(R.full n).info] ((R.stopped n).indicator A)) :
    b * (1 - b) / 3 < ∫ ω, receiverLoss (T ω) (A ω) ∂μ := by
  have hA := ha.unit h.unit
  have hs (n : ℕ) : Forecast (R.sent n) A (M n) :=
    (hm n).unchanged_of_tilt (hn n) (R.remembers n) hA (htilt n)
  obtain ⟨ω, _, hroot, hcopy⟩ := witness_on (show μ Set.univ ≠ 0 by simp)
    (R.root.and (hc 0))
  rw [hroot] at hcopy
  have hrootcopy := h.root_copy hk hcopy
  apply lt_of_not_ge
  intro hloss
  obtain ⟨x, _, _, hbad⟩ := h.terminal_obstruction ha hb hrootcopy hloss
  obtain ⟨z, W, hw, hW, hav, hsep⟩ :=
    R.separator h hA hm hs hc ha.sub hpublic htime hact x
  exact hbad z W hw hW hav hsep

end RoundData

end IteratePublicUpdates

end FE188



namespace FE188

section AlternativePlans

variable {b : ℝ} {m q : ℝ → ℝ}

namespace MomentMenu

variable (M : MomentMenu)

/-- An alternative lottery dominated almost everywhere cannot beat the
value at any interior type. If it ties there, it supports the entire
convex envelope. This allows deviations outside the original menu. -/
theorem alternative_support {s p r : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hdom : ∀ᵐ t ∂prior, senderScore b t p r ≤ M.value b t) :
    senderScore b s p r ≤ M.value b s ∧
      (M.value b s = senderScore b s p r → SlopeAt (M.value b) s p) := by
  constructor
  · by_contra hn
    have hgap := sub_pos.mpr (lt_of_not_ge hn)
    let d := senderScore b s p r - M.value b s
    have hu : s < min 1 (s + d / 2) := by
      apply lt_min hs'
      dsimp [d]
      linarith only [hgap]
    obtain ⟨t, hst, htu, ht⟩ := prior_witness hs.le hu (min_le_left _ _) hdom
    have htu' : t < s + d / 2 := htu.trans_le (min_le_right _ _)
    have hinc := (M.increments b hst.le).2
    have hpos := mul_nonneg (sub_nonneg.mpr hst.le) hp
    dsimp [d] at htu'
    unfold senderScore at htu' ht
    linarith only [htu', ht, hinc, hpos]
  · intro he
    refine ⟨hp, hp', ?_⟩
    intro t
    rcases lt_trichotomy t s with hts | hts | hst
    · have hlow : max 0 t < s := max_lt hs hts
      obtain ⟨u, hlu, hus, hu⟩ := prior_witness (le_max_left _ _) hlow hs'.le hdom
      have htu := lt_of_le_of_lt (le_max_right _ _) hlu
      have hch := M.chord b htu hus
      rw [he] at hch ⊢
      by_contra hn
      have hbad := mul_pos (sub_pos.mpr hus) (sub_pos.mpr (lt_of_not_ge hn))
      have hmul := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hts.le)
      unfold senderScore at hch hbad hmul
      linarith only [hch, hbad, hmul]
    · subst t
      simp
    · have hhigh : s < min 1 t := lt_min hs' hst
      obtain ⟨u, hsu, huh, hu⟩ := prior_witness hs.le hhigh (min_le_left _ _) hdom
      have hut := lt_of_lt_of_le huh (min_le_right _ _)
      have hch := M.chord b hsu hut
      rw [he] at hch ⊢
      by_contra hn
      have hbad := mul_pos (sub_pos.mpr hsu) (sub_pos.mpr (lt_of_not_ge hn))
      have hmul := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hst.le)
      unfold senderScore at hch hbad hmul
      linarith only [hch, hbad, hmul]

/-- Two alternative plans need only be dominated separately at almost
every true type. If their equal mixture restores the original moments,
they preserve the conditional mean action at almost every imitated type.
The null set is uniform over the alternatives. -/
theorem paired_alternatives (hic : ∀ᵐ s ∂prior, M.Best b s (m s) (q s)) :
    ∀ᵐ s ∂prior, ∀ p r p' r' : ℝ,
      0 ≤ p → p ≤ 1 → 0 ≤ p' → p' ≤ 1 →
      p + p' = 2 * m s → r + r' = 2 * q s →
      (∀ᵐ t ∂prior, senderScore b t p r ≤ M.value b t) →
      (∀ᵐ t ∂prior, senderScore b t p' r' ≤ M.value b t) →
      p = m s ∧ p' = m s := by
  have hunique : ∀ᵐ s ∂prior, ∀ a c : ℝ, SlopeAt (M.value b) s a →
      SlopeAt (M.value b) s c → a = c := by
    unfold prior
    exact ae_restrict_of_ae (slope_unique_ae (M.value b))
  have hne : ∀ᵐ s ∂prior, s ≠ 0 := by
    unfold prior
    exact ae_restrict_of_ae (ae_ne_real 0)
  filter_upwards [hic, prior_unit, hne, hunique] with s hs hu hn hslope
  intro p r p' r' hp hp1 hp' hp1' hm hq hdom hdom'
  have hs0 := lt_of_le_of_ne hu.1 (Ne.symm hn)
  obtain ⟨hl, hsupport⟩ := M.alternative_support hs0 hu.2 hp hp1 hdom
  have hl' := (M.alternative_support hs0 hu.2 hp' hp1' hdom').1
  obtain ⟨he, hbest⟩ := M.at_best hs
  have hsum : senderScore b s p r + senderScore b s p' r' =
      2 * senderScore b s (m s) (q s) := by
    unfold senderScore
    linarith only [congrArg (fun y : ℝ => 2 * (s + b) * y) hm, hq]
  have heq : M.value b s = senderScore b s p r := by
    linarith only [hl, hl', he, hsum]
  have hmean := hslope p (m s) (hsupport heq) hbest
  exact ⟨hmean, by linarith only [hmean, hm]⟩

end MomentMenu

end AlternativePlans

section RetryCalculus

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
  {K : Ω → Measure Ω} {D : Set Ω} {F A : Ω → ℝ}

/-- Expected payoff from a single rejection and redraw. The first
proposed sender message is discarded on D. The replacement uses the
original continuation lottery given the opening history and type.
There is only one redraw, even if its new proposal also belongs to D. -/
def retry (K : Ω → Measure Ω) (D : Set Ω) (F : Ω → ℝ) : Ω → ℝ := by
  classical
  exact fun ω => if ω ∈ D then avg K F ω else F ω

namespace Mixes

/-- Integrability of the retry payoff only requires integrability of the
original payoff and the conditional mixture identity. -/
theorem retry_integrable (h : Mixes ρ ρ K) (hd : MeasurableSet D)
    (hi : Integrable F ρ) : Integrable (retry K D F) ρ := by
  classical
  have hg := (h.split F hi).2.1
  have hm := hg.aestronglyMeasurable.aemeasurable
  have hn := hi.aestronglyMeasurable.aemeasurable
  have hmeas : AEMeasurable (retry K D F) ρ := by
    refine ⟨fun ω => if ω ∈ D then hm.mk (avg K F) ω else hn.mk F ω,
      Measurable.ite hd hm.measurable_mk hn.measurable_mk, ?_⟩
    filter_upwards [hm.ae_eq_mk, hn.ae_eq_mk] with ω hω hω'
    by_cases hw : ω ∈ D
    · simpa [retry, hw] using hω
    · simpa [retry, hw] using hω'
  apply (hg.norm.add hi.norm).mono' hmeas.aestronglyMeasurable
  filter_upwards with ω
  change ‖retry K D F ω‖ ≤ ‖avg K F ω‖ + ‖F ω‖
  by_cases hw : ω ∈ D
  · simp only [retry, hw, if_true]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · simp only [retry, hw, if_false]
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- Complementary rejection events restore the original law in equal
mixture, evaluated here against an arbitrary integrable payoff. -/
theorem retry_sum (h : Mixes ρ ρ K) (hd : MeasurableSet D)
    (hi : Integrable F ρ) :
    (∫ ω, retry K D F ω ∂ρ) + (∫ ω, retry K Dᶜ F ω ∂ρ) =
      2 * (∫ ω, F ω ∂ρ) := by
  classical
  obtain ⟨_, hg, he⟩ := h.split F hi
  have e : (fun ω => retry K D F ω + retry K Dᶜ F ω) =
      (fun ω => avg K F ω + F ω) := by
    funext ω
    by_cases hw : ω ∈ D <;> simp [retry, hw, add_comm]
  rw [← integral_add (h.retry_integrable hd hi) (h.retry_integrable hd.compl hi),
    e, integral_add hg hi, ← he]
  ring

variable [IsProbabilityMeasure ρ]

/-- The first moment of the alternative lottery stays in the action
interval, including after conditioning on a root type. -/
theorem retry_bounds (h : Mixes ρ ρ K) (hd : MeasurableSet D)
    (ha : UnitRV ρ A) :
    0 ≤ (∫ ω, retry K D A ω ∂ρ) ∧ (∫ ω, retry K D A ω ∂ρ) ≤ 1 := by
  classical
  have hb : ∀ᵐ ω ∂ρ, 0 ≤ retry K D A ω ∧ retry K D A ω ≤ 1 := by
    filter_upwards [h.prob, h.unit_components ha, ha.bounds] with ω hp hu hw
    letI : IsProbabilityMeasure (K ω) := hp
    by_cases he : ω ∈ D
    · simp only [retry, he, if_true, avg]
      exact ⟨hu.moments.1, hu.moments.2.1⟩
    · simpa [retry, he] using hw
  refine ⟨integral_nonneg_of_ae (hb.mono fun _ hω => hω.1), ?_⟩
  have hu := integral_mono_ae (h.retry_integrable hd ha.integrable)
    (integrable_const (1 : ℝ)) (hb.mono fun _ hω => hω.2)
  simpa using hu

/-- Evaluate the loss of the redraw strategy at an arbitrary true type.
The type may differ from the one whose proposal law is being copied. -/
theorem retry_loss (h : Mixes ρ ρ K) (hd : MeasurableSet D)
    (ha : UnitRV ρ A) (b t : ℝ) :
    (∫ ω, retry K D (fun v => senderLoss b t (A v)) ω ∂ρ) =
      (t + b) ^ 2 - senderScore b t (∫ ω, retry K D A ω ∂ρ)
        (∫ ω, retry K D (fun v => A v ^ 2) ω ∂ρ) := by
  classical
  have hi := h.retry_integrable hd ha.integrable
  have hq := h.retry_integrable hd ha.square.integrable
  have hmul : Integrable (fun ω => 2 * (t + b) * retry K D A ω) ρ :=
    hi.const_mul _
  have hscore : Integrable (fun ω => 2 * (t + b) * retry K D A ω -
      retry K D (fun v => A v ^ 2) ω) ρ := hmul.sub hq
  have he : retry K D (fun v => senderLoss b t (A v)) =ᵐ[ρ]
      (fun ω => (t + b) ^ 2 - (2 * (t + b) * retry K D A ω -
        retry K D (fun v => A v ^ 2) ω)) := by
    filter_upwards [h.prob, h.unit_components ha] with ω hp hu
    letI : IsProbabilityMeasure (K ω) := hp
    by_cases hw : ω ∈ D
    · simpa [retry, hw, avg, senderScore] using hu.sender_expectation b t
    · simpa [retry, hw, senderScore] using senderLoss_score b t (A ω)
  rw [integral_congr_ae he, integral_sub (integrable_const _) hscore,
    integral_sub hmul hq, integral_const_mul]
  simp [senderScore]

end Mixes

end RetryCalculus

section RetryIncentives

variable {Ω : Type*} {proposal : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {P : ℝ → Measure Ω}
  {K : Ω → Measure Ω} {T A : Ω → ℝ} {b : ℝ}

/-- The sender can copy a fixed root plan and, at one prespecified
round, reject its tentative message on a measurable event of the
sender's information. The recommendation to redraw is private. The
receiver sees only the final message. The empty event gives ordinary
imitation. -/
def RetryOptimal {Ξ : Type*} (proposal : MeasurableSpace Ξ)
    [base : MeasurableSpace Ξ] (b : ℝ) (P : ℝ → Measure Ξ)
    (K : Ξ → Measure Ξ) (A : Ξ → ℝ) : Prop :=
  ∀ D : Set Ξ, MeasurableSet[proposal] D → ∀ᵐ s ∂prior, ∀ᵐ t ∂prior,
    (∫ ω, senderLoss b t (A ω) ∂P t) ≤
      ∫ ω, retry K D (fun v => senderLoss b t (A v)) ω ∂P s

theorem RetryOptimal.copy (hopt : RetryOptimal proposal b P K A) :
    CopyOptimal b P A := by
  have he : MeasurableSet[proposal] (∅ : Set Ω) := @MeasurableSet.empty Ω proposal
  simpa [CopyOptimal, retry] using hopt ∅ he

variable [IsProbabilityMeasure μ]

/-- The no-gain inequalities for complementary redraw rules imply mean
invariance. No equality of expected actions following a deviation is
assumed. -/
theorem StateLaw.retry_action (h : StateLaw μ T P) (ha : UnitRV μ A)
    (hmix : Mixes μ μ K) (hsub : proposal ≤ mΩ)
    (htower : ∀ᵐ s ∂prior, Mixes (P s) (P s) K)
    (hopt : RetryOptimal proposal b P K A)
    (D : Set Ω) (hd : MeasurableSet[proposal] D) :
    (∫ ω, retry K D A ω ∂μ) = ∫ ω, A ω ∂μ := by
  obtain ⟨M, hic⟩ := h.copy_menu ha hopt.copy
  have hd' : MeasurableSet D := hsub _ hd
  have hi := hmix.retry_integrable hd' ha.integrable
  rw [(h.mix.split _ hi).2.2, (h.mix.split _ ha.integrable).2.2]
  apply integral_congr_ae
  filter_upwards [h.mix.prob, h.mix.unit_components ha, htower,
    M.paired_alternatives hic, hopt D hd, hopt Dᶜ hd.compl]
    with s hp hu hk hpair h₁ h₂
  letI : IsProbabilityMeasure (P s) := hp
  have compare (B : Set Ω) (hB : MeasurableSet B)
      (hno : ∀ᵐ t ∂prior, (∫ ω, senderLoss b t (A ω) ∂P t) ≤
        ∫ ω, retry K B (fun v => senderLoss b t (A v)) ω ∂P s) :
      ∀ᵐ t ∂prior, senderScore b t (∫ ω, retry K B A ω ∂P s)
        (∫ ω, retry K B (fun v => A v ^ 2) ω ∂P s) ≤ M.value b t := by
    filter_upwards [hic, h.mix.prob, h.mix.unit_components ha, hno]
      with t ht hpt hut hnt
    letI : IsProbabilityMeasure (P t) := hpt
    rw [hut.sender_expectation b t, hk.retry_loss hB hu b t] at hnt
    rw [(M.at_best ht).1]
    exact (sub_le_sub_iff_left _).mp hnt
  have hb := hk.retry_bounds hd' hu
  have hb' := hk.retry_bounds hd'.compl hu
  have he := hpair _ _ _ _ hb.1 hb.2 hb'.1 hb'.2
    (hk.retry_sum hd' hu.integrable) (hk.retry_sum hd' hu.square.integrable)
    (compare D hd' h₁) (compare Dᶜ hd'.compl h₂)
  exact he.1

end RetryIncentives

section RetryForecast

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {V U : PublicView μ} {A M N : Ω → ℝ}

/-- Invariance under rejection on an event identifies the two forecast
integrals on that event. This uses the original conditional action means
and no change-of-density formula. -/
theorem Forecast.retry_event (h : Forecast V A M) (h' : Forecast U A N)
    (ha : UnitRV μ A) {D : Set Ω} (hd : MeasurableSet[U.info] D)
    (he : (∫ ω, retry V.post D A ω ∂μ) = ∫ ω, A ω ∂μ) :
    (∫ ω, D.indicator M ω ∂μ) = ∫ ω, D.indicator N ω ∂μ := by
  classical
  have hm := h.unit ha
  have hd' : MeasurableSet D := U.sub _ hd
  have iM := (hm.indicator hd').integrable
  have iA := (ha.indicator hd').integrable
  have iD : Integrable (fun ω => D.indicator M ω - D.indicator A ω) μ := iM.sub iA
  have e : retry V.post D A =ᵐ[μ]
      (fun ω => A ω + (D.indicator M ω - D.indicator A ω)) := by
    filter_upwards [h.mean] with ω hω
    by_cases hw : ω ∈ D
    · simp only [retry, hw, if_true, Set.indicator_of_mem, hω]
      ring
    · simp [retry, hw]
  rw [integral_congr_ae e, integral_add ha.integrable iD, integral_sub iM iA] at he
  let Y := D.indicator (fun _ => (1 : ℝ))
  have hy : Measurable[U.info] Y := measurable_const.indicator hd
  have hY : UnitRV μ Y := (UnitRV.one μ).indicator hd'
  have hc := h'.cross ha hy hY
  have eA : (fun ω => Y ω * A ω) = D.indicator A := by
    funext ω
    by_cases hw : ω ∈ D <;> simp [Y, hw]
  have eN : (fun ω => Y ω * N ω) = D.indicator N := by
    funext ω
    by_cases hw : ω ∈ D <;> simp [Y, hw]
  rw [eA, eN] at hc
  linarith only [he, hc]

/-- Rejecting on either of the two forecast comparison events forces
the sender's message to leave the conditional mean unchanged. -/
theorem Forecast.unchanged_of_retry (h : Forecast V A M) (h' : Forecast U A N)
    (hsub : V.info ≤ U.info) (ha : UnitRV μ A)
    (he : ∀ D : Set Ω, MeasurableSet[U.info] D →
      (∫ ω, retry V.post D A ω ∂μ) = ∫ ω, A ω ∂μ) :
    Forecast U A M := by
  classical
  have hv := h.visible.mono hsub le_rfl
  have hm := h.unit ha
  have hn := h'.unit ha
  have heq : M =ᵐ[μ] N := by
    apply visible_integrals_eq hv h'.visible
    intro D hd
    have hd' := U.sub _ hd
    exact ⟨(hm.indicator hd').integrable, (hn.indicator hd').integrable,
      h.retry_event h' ha hd (he D hd)⟩
  refine ⟨hv, ?_⟩
  filter_upwards [h'.mean, heq] with ω hmω heω
  exact Eq.trans hmω (Eq.symm heω)

end RetryForecast

section RetryRounds

variable {Ω : Type*} {info : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : ℝ → Measure Ω} {T A : Ω → ℝ} {b : ℝ}

namespace RoundData

variable (R : RoundData μ T) {M N : ℕ → Ω → ℝ}

/-- A sufficient set of unilateral deviation comparisons for strict
loss. It uses conditional continuation imitation and one private redraw
of a tentative message. It assumes neither invariance of the action
mean nor the existence of a public cutoff process. -/
theorem strict_of_retry (h : StateLaw μ T P) (ha : TerminalOptimal μ info T A)
    (hb : Bias b)
    (hm : ∀ n, Forecast (R.known n) A (M n))
    (hn : ∀ n, Forecast (R.sent n) A (N n))
    (hc : ∀ n, ∀ᵐ ω ∂μ, CopyAt ((R.full n).post ω) (R.known n).post b T A)
    (htower : ∀ n, ∀ᵐ s ∂prior, Mixes (P s) (P s) (R.known n).post)
    (hopt : ∀ n, RetryOptimal (R.sent n).info b P (R.known n).post A)
    (hk : ∀ᵐ ω ∂μ, (R.known 0).post ω = P (T ω))
    (hpublic : ∀ n, (R.full n).info ≤ info)
    (htime : Measurable[info] R.time)
    (hact : ∀ n, Measurable[(R.full n).info] ((R.stopped n).indicator A)) :
    b * (1 - b) / 3 < ∫ ω, receiverLoss (T ω) (A ω) ∂μ := by
  have hA := ha.unit h.unit
  have hs (n : ℕ) : Forecast (R.sent n) A (M n) := by
    apply (hm n).unchanged_of_retry (hn n) (R.remembers n) hA
    exact h.retry_action hA (R.known n).mix (R.sent n).sub (htower n) (hopt n)
  apply R.strict_of_tilt h ha hb hm hs hc _ hk hpublic htime hact
  intro n
  simp

end RoundData

end RetryRounds

end FE188



namespace FE188

section RedrawFlow

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
  {K U : Ω → Measure Ω} {D : Set Ω} {F G : Ω → ℝ}

/-- The numerical indicator of an event of plays. -/
def eventValue (E : Set Ω) : Ω → ℝ := E.indicator (fun _ => 1)

theorem product_eventValue (B : Set Ω) (f : Ω → ℝ) :
    (fun v => f v * eventValue B v) = B.indicator f := by
  classical
  funext v
  by_cases hv : v ∈ B <;> simp [eventValue, hv]

/-- A conditional probability, in real units. -/
def eventProb (K : Ω → Measure Ω) (E : Set Ω) (v : Ω) : ℝ :=
  (K v E).toReal

/-- A fresh proposal is drawn if the first proposal triggers D. The
replacement is used without any further rejection. -/
def redrawProb (K : Ω → Measure Ω) (D E : Set Ω) (v : Ω) : ℝ :=
  eventProb K (E ∩ Dᶜ) v + eventProb K D v * eventProb K E v

theorem eventValue_unit (ρ : Measure Ω) {E : Set Ω} (he : MeasurableSet E) :
    UnitRV ρ (eventValue E) := (UnitRV.one ρ).indicator he

theorem integral_eventValue [IsFiniteMeasure ρ] {E : Set Ω} (he : MeasurableSet E) :
    (∫ v, eventValue E v ∂ρ) = (ρ E).toReal := by
  unfold eventValue
  rw [indicator_cell_integral (UnitRV.one ρ) he, integral_const,
    smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_one]

namespace Mixes

/-- A private redraw leaves any already determined quantity unchanged.
This covers all messages strictly before the selected round. -/
theorem retry_fixed (h : Mixes ρ ρ K) (D : Set Ω)
    (hf : ∀ᵐ v ∂ρ, ∀ᵐ w ∂K v, F w = F v) :
    retry K D F =ᵐ[ρ] F := by
  classical
  filter_upwards [h.prob, hf] with v hp hv
  letI : IsProbabilityMeasure (K v) := hp
  by_cases hd : v ∈ D
  · have he : F =ᵐ[K v] (fun _ => F v) := hv
    simp only [retry, hd, ite_true, avg]
    rw [integral_congr_ae he]
    simp
  · simp [retry, hd]

/-- A prediction computed from the redrawn message kernel gives the
correct integral under the altered play law. The prediction itself is
measurable before the proposal is drawn. -/
theorem retry_current (h : Mixes ρ ρ K) (hd : MeasurableSet D)
    (hi : Integrable F ρ)
    (hg : ∀ᵐ v ∂ρ, ∀ᵐ w ∂K v, G w = G v)
    (he : avg K (retry K D F) =ᵐ[ρ] G) :
    (∫ v, retry K D F v ∂ρ) = ∫ v, retry K D G v ∂ρ := by
  rw [(h.split _ (h.retry_integrable hd hi)).2.2,
    integral_congr_ae he, integral_congr_ae (h.retry_fixed D hg)]

variable [IsFiniteMeasure ρ]

/-- The tower identity propagates equality of conditional integrals
backward through an earlier view. -/
theorem avg_of_later (h : Mixes ρ ρ K)
    (ht : ∀ᵐ v ∂ρ, Mixes (K v) (K v) U)
    (hi : Integrable F ρ) (hi' : Integrable G ρ)
    (he : avg U F =ᵐ[ρ] avg U G) : avg K F =ᵐ[ρ] avg K G := by
  filter_upwards [ht, (h.split F hi).1, (h.split G hi').1, h.to_components he]
    with v hv hf hg he'
  unfold avg
  rw [(hv.split F hf).2.2, (hv.split G hg).2.2]
  exact integral_congr_ae he'

/-- A redraw cannot alter a later conditional transition rule. This
also applies to the simultaneous receiver message, since the rejection
event is decided using only the tentative sender message and the past.
No conditioning on a future receiver message is allowed in D. -/
theorem retry_later (h : Mixes ρ ρ K) (hu : Mixes ρ ρ U)
    (ht : ∀ᵐ v ∂ρ, Mixes (K v) (K v) U)
    (hd : MeasurableSet D)
    (hfix : ∀ᵐ v ∂ρ, ∀ᵐ w ∂U v, w ∈ D ↔ v ∈ D)
    (hi : Integrable F ρ) (hi' : Integrable G ρ)
    (he : avg U F =ᵐ[ρ] avg U G) :
    (∫ v, retry K D F v ∂ρ) = ∫ v, retry K D G v ∂ρ := by
  classical
  have hk := h.avg_of_later ht hi hi' he
  rw [(hu.split _ (h.retry_integrable hd hi)).2.2,
    (hu.split _ (h.retry_integrable hd hi')).2.2]
  apply integral_congr_ae
  filter_upwards [hu.to_components hk, hfix, he] with v hv hmem hav
  by_cases hD : v ∈ D
  · apply integral_congr_ae
    filter_upwards [hv, hmem] with w hw hm
    simp only [retry, hm.mpr hD, ite_true]
    exact hw
  · have ef : retry K D F =ᵐ[U v] F := by
      filter_upwards [hmem] with w hw
      simp [retry, show w ∉ D from fun h' => hD (hw.mp h')]
    have eg : retry K D G =ᵐ[U v] G := by
      filter_upwards [hmem] with w hw
      simp [retry, show w ∉ D from fun h' => hD (hw.mp h')]
    unfold avg
    rw [integral_congr_ae ef, integral_congr_ae eg]
    exact hav

end Mixes

end RedrawFlow

section MessagePredictions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {B D E : Set Ω}

namespace PublicView

variable (V : PublicView μ)

theorem visible_prob (he : MeasurableSet E) :
    Measurable[V.info] (eventProb V.post E) := by
  exact ENNReal.measurable_toReal.comp (V.kernel E he)

theorem visible_redraw (hd : MeasurableSet D) (he : MeasurableSet E) :
    Measurable[V.info] (redrawProb V.post D E) := by
  exact (V.visible_prob (he.inter hd.compl)).add
    ((V.visible_prob hd).mul (V.visible_prob he))

variable [IsProbabilityMeasure μ]

theorem prob_unit (he : MeasurableSet E) : UnitRV μ (eventProb V.post E) := by
  refine ⟨(V.visible_prob he).mono V.sub le_rfl, ?_⟩
  filter_upwards [V.mix.prob] with v hp
  letI : IsProbabilityMeasure (V.post v) := hp
  have hv := (eventValue_unit (V.post v) he).moments
  unfold eventProb
  rw [← integral_eventValue he]
  exact ⟨hv.1, hv.2.1⟩

/-- The ordinary probability prediction for the next message, tested
against an arbitrary event of the information available beforehand. -/
theorem signal_prediction (hb : MeasurableSet[V.info] B) (he : MeasurableSet E) :
    avg V.post (E.indicator (eventValue B)) =ᵐ[μ]
      (fun v => eventProb V.post E v * eventValue B v) := by
  have hvis : Measurable[V.info] (eventValue B) := measurable_const.indicator hb
  exact V.indicator_average hvis (eventValue_unit μ (V.sub _ hb)) he

/-- Calculate the actual message prediction after privately rejecting a
proposal. Only the proposal law and the original posterior enter this
formula. B is a test on the opening information. E can be any event of
the proposed sample, in particular an event of the transmitted message. -/
theorem redraw_prediction (hb : MeasurableSet[V.info] B)
    (hd : MeasurableSet D) (he : MeasurableSet E) :
    avg V.post (retry V.post D (E.indicator (eventValue B))) =ᵐ[μ]
      (fun v => redrawProb V.post D E v * eventValue B v) := by
  classical
  let Z := eventValue B
  let F := E.indicator Z
  let Y : Ω → ℝ := fun v => eventProb V.post E v * Z v
  have hz : Measurable[V.info] Z := measurable_const.indicator hb
  have hZ : UnitRV μ Z := eventValue_unit μ (V.sub _ hb)
  have hy : Measurable[V.info] Y := (V.visible_prob he).mul hz
  have hav : avg V.post F =ᵐ[μ] Y := V.signal_prediction hb he
  have hkeep := V.signal_prediction hb (he.inter hd.compl)
  have hu := hZ.indicator (he.inter hd.compl)
  filter_upwards [V.mix.prob, V.mix.to_components hav, V.fixes Y hy,
    hkeep, V.mix.unit_components hu] with v hp hv hf hk hu'
  letI : IsProbabilityMeasure (V.post v) := hp
  have heq : retry V.post D F =ᵐ[V.post v]
      (fun w => (E ∩ Dᶜ).indicator Z w + Y v * eventValue D w) := by
    filter_upwards [hv, hf] with w hw hw'
    have hc : avg V.post F w = Y v := hw.trans hw'
    by_cases hwd : w ∈ D
    · have hnm : w ∉ E ∩ Dᶜ := fun h => h.2 hwd
      simp [retry, hwd, hnm, hc, eventValue]
    · by_cases hwe : w ∈ E <;> simp [retry, hwd, hwe, eventValue, F]
  have iD : Integrable (fun w => Y v * eventValue D w) (V.post v) :=
    (eventValue_unit (V.post v) hd).integrable.const_mul _
  change (∫ w, retry V.post D F w ∂V.post v) =
    redrawProb V.post D E v * Z v
  change (∫ w, (E ∩ Dᶜ).indicator Z w ∂V.post v) =
    eventProb V.post (E ∩ Dᶜ) v * Z v at hk
  rw [integral_congr_ae heq, integral_add hu'.integrable iD,
    integral_const_mul, integral_eventValue hd, hk]
  dsimp only [redrawProb, eventProb, Y]
  ring

/-- The law of a redrawn message satisfies the correct transition
identity also under a conditional root-type law. The only extra input
is the ordinary conditional tower law at that root type. -/
theorem redraw_flow {ρ : Measure Ω} (hm : Mixes ρ ρ V.post)
    (hb : MeasurableSet[V.info] B) (hd : MeasurableSet D) (he : MeasurableSet E)
    [IsProbabilityMeasure ρ]
    (hpred : avg V.post (retry V.post D (E.indicator (eventValue B))) =ᵐ[ρ]
      (fun v => redrawProb V.post D E v * eventValue B v))
    (hfix : ∀ᵐ v ∂ρ, ∀ᵐ w ∂V.post v,
      redrawProb V.post D E w * eventValue B w =
        redrawProb V.post D E v * eventValue B v) :
    (∫ v, retry V.post D (E.indicator (eventValue B)) v ∂ρ) =
      ∫ v, retry V.post D
        (fun w => redrawProb V.post D E w * eventValue B w) v ∂ρ := by
  exact hm.retry_current hd ((eventValue_unit ρ (V.sub _ hb)).indicator he).integrable
    hfix hpred

end PublicView

end MessagePredictions

section PathLaws

/-- A probability lottery over paths represented by two successive
random draws. A single path law is represented by a constant second
kernel. This representation allows a private redraw to be described
without imposing a bound on the length of either sampled play. -/
structure PathLottery (Ω : Type*) [MeasurableSpace Ω] where
  first : Measure Ω
  draw : Ω → Measure Ω
  first_prob : IsProbabilityMeasure first
  draw_prob : ∀ᵐ v ∂first, IsProbabilityMeasure (draw v)
  kernel : ∀ E : Set Ω, MeasurableSet E → Measurable (fun v => draw v E)

namespace PathLottery

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
  {K : Ω → Measure Ω} {D : Set Ω}

def expect (L : PathLottery Ω) (F : Ω → ℝ) : ℝ :=
  ∫ v, avg L.draw F v ∂L.first

def Almost (L : PathLottery Ω) (p : Ω → Prop) : Prop :=
  ∀ᵐ v ∂L.first, ∀ᵐ w ∂L.draw v, p w

def direct (ρ : Measure Ω) [IsProbabilityMeasure ρ] : PathLottery Ω where
  first := ρ
  draw := fun _ => ρ
  first_prob := inferInstance
  draw_prob := Filter.Eventually.of_forall (fun _ => inferInstance)
  kernel := fun _ _ => measurable_const

variable [IsProbabilityMeasure ρ]

theorem direct_expect (F : Ω → ℝ) :
    (direct ρ).expect F = ∫ v, F v ∂ρ := by
  simp [expect, direct, avg]

theorem direct_almost {p : Ω → Prop} (hp : ∀ᵐ v ∂ρ, p v) :
    (direct ρ).Almost p := Filter.Eventually.of_forall (fun _ => hp)

/-- The second draw is used on D and otherwise the first draw is kept.
The event D will be required to be observable by the proposing sender. -/
def refresh (h : Mixes ρ ρ K)
    (hk : ∀ E : Set Ω, MeasurableSet E → Measurable (fun v => K v E))
    (hd : MeasurableSet D) : PathLottery Ω := by
  classical
  refine ⟨ρ, fun v => if v ∈ D then K v else Measure.dirac v,
    inferInstance, ?_, ?_⟩
  · filter_upwards [h.prob] with v hp
    by_cases hv : v ∈ D
    · simpa [hv] using hp
    · simp only [hv, ite_false]
      infer_instance
  · intro E he
    have hm : Measurable (fun v : Ω => Measure.dirac v E) := by
      have heq : (fun v : Ω => Measure.dirac v E) =
          E.indicator (fun _ => (1 : ENNReal)) := by
        funext v
        exact Measure.dirac_apply' v he
      rw [heq]
      exact measurable_const.indicator he
    have heq : (fun v => (if v ∈ D then K v else Measure.dirac v) E) =
        (fun v => if v ∈ D then K v E else Measure.dirac v E) := by
      funext v
      by_cases hv : v ∈ D <;> simp [hv]
    rw [heq]
    exact Measurable.ite hd (hk E he) hm

variable [MeasurableSingletonClass Ω]

theorem refresh_expect (h : Mixes ρ ρ K)
    (hk : ∀ E : Set Ω, MeasurableSet E → Measurable (fun v => K v E))
    (hd : MeasurableSet D) (F : Ω → ℝ) :
    (refresh h hk hd).expect F = ∫ v, retry K D F v ∂ρ := by
  classical
  unfold expect
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  by_cases hv : v ∈ D <;> simp [refresh, avg, retry, hv]

/-- Any almost-sure property of the original law is preserved by this
private redraw. In particular the altered law still terminates almost
surely, regardless of the original distribution of the stopping time. -/
theorem refresh_almost (h : Mixes ρ ρ K)
    (hk : ∀ E : Set Ω, MeasurableSet E → Measurable (fun v => K v E))
    (hd : MeasurableSet D) {p : Ω → Prop} (hp : ∀ᵐ v ∂ρ, p v) :
    (refresh h hk hd).Almost p := by
  classical
  change ∀ᵐ v ∂ρ, ∀ᵐ w ∂(if v ∈ D then K v else Measure.dirac v), p w
  filter_upwards [hp, h.to_components hp] with v hv hc
  by_cases hw : v ∈ D
  · simpa [hw] using hc
  · simp only [hw, ite_false]
    apply ae_iff.mpr
    refine measure_mono_null (t := ({v} : Set Ω)ᶜ) ?_ ?_
    · intro w hn he
      change w = v at he
      exact hn (he.symm ▸ hv)
    · rw [Measure.dirac_apply' _ (measurableSet_singleton v).compl]
      simp

end PathLottery

end PathLaws

end FE188



namespace FE188

section ConditionalViews

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace I]
  {μ ρ : Measure Ω} {ν : Measure I} {P : I → Measure Ω}
  {V K : PublicView μ} {B D E : Set Ω}

/-- The same posterior kernel can be used under a conditional initial
law when the initial information is included in this view. -/
structure ConditionalOn (V : PublicView μ) (ρ : Measure Ω) : Prop where
  mix : Mixes ρ ρ V.post
  fixes : ∀ F : Ω → ℝ, Measurable[V.info] F →
    ∀ᵐ v ∂ρ, ∀ᵐ w ∂V.post v, F w = F v

/-- Countably many real observations determine all the information in
this view. A finite public transcript and the state can be so encoded. -/
def PublicView.Coded (V : PublicView μ) : Prop :=
  ∃ c : ℕ → Ω → ℝ, (∀ i, Measurable[V.info] (c i)) ∧
    ∀ v w, (∀ i, c i w = c i v) →
      ∀ F : Ω → ℝ, Measurable[V.info] F → F w = F v

theorem PublicView.original (V : PublicView μ) : ConditionalOn V μ :=
  ⟨V.mix, V.fixes⟩

/-- Localize the posterior to almost every component simultaneously
for every observable quantity, without intersecting uncountably many
full-measure events. -/
theorem PublicView.Coded.localize [IsProbabilityMeasure μ]
    (hc : V.Coded) (hm : Mixes μ ν P)
    (ht : ∀ᵐ i ∂ν, Mixes (P i) (P i) V.post) :
    ∀ᵐ i ∂ν, ConditionalOn V (P i) := by
  obtain ⟨c, hvis, hdet⟩ := hc
  have hall : ∀ᵐ v ∂μ, ∀ n, ∀ᵐ w ∂V.post v, c n w = c n v :=
    ae_all_iff.mpr (fun n => V.fixes _ (hvis n))
  filter_upwards [ht, hm.to_components hall] with i hi hfix
  refine ⟨hi, ?_⟩
  intro F hf
  filter_upwards [hfix] with v hv
  have h : ∀ᵐ w ∂V.post v, ∀ n, c n w = c n v := ae_all_iff.mpr hv
  filter_upwards [h] with w hw
  exact hdet v w hw F hf

namespace ConditionalOn

/-- Reuse all conditional prediction results with a different initial
law, keeping both the information and the posterior kernel fixed. -/
def view (h : ConditionalOn V ρ) : PublicView ρ where
  post := V.post
  mix := h.mix
  info := V.info
  sub := V.sub
  kernel := V.kernel
  fixes := h.fixes

variable [IsProbabilityMeasure ρ]

/-- Both sides of a transition test have the same conditional mean. -/
theorem signal_equal (h : ConditionalOn V ρ)
    (hb : MeasurableSet[V.info] B) (he : MeasurableSet E) :
    avg V.post (E.indicator (eventValue B)) =ᵐ[ρ]
      avg V.post (fun v => eventProb V.post E v * eventValue B v) := by
  let G : Ω → ℝ := fun v => eventProb V.post E v * eventValue B v
  have hg : Measurable[V.info] G :=
    (V.visible_prob he).mul (measurable_const.indicator hb)
  have hp : avg V.post (E.indicator (eventValue B)) =ᵐ[ρ] G :=
    h.view.signal_prediction hb he
  filter_upwards [hp, h.fixes G hg, h.mix.prob] with v hv hfix hvp
  letI : IsProbabilityMeasure (V.post v) := hvp
  apply hv.trans
  change G v = ∫ w, G w ∂V.post v
  rw [integral_congr_ae (show G =ᵐ[V.post v] (fun _ => G v) from hfix)]
  simp

end ConditionalOn

end ConditionalViews

section TransitionTests

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ρ : Measure Ω}
  {V K : PublicView μ} {B D E : Set Ω}

/-- The conditional probability of the next signal event E is p.
Testing on every event of the preceding information makes this a
transition constraint on the law of the actual transmitted messages. -/
def PathLottery.Predicts (L : PathLottery Ω) (V : PublicView μ)
    (E : Set Ω) (p : Ω → ℝ) : Prop :=
  ∀ B : Set Ω, MeasurableSet[V.info] B →
    L.expect (E.indicator (eventValue B)) =
      L.expect (fun v => p v * eventValue B v)

theorem PathLottery.Predicts.congr {L : PathLottery Ω} {p q : Ω → ℝ}
    (h : L.Predicts V E p) (he : L.Almost (fun v => p v = q v)) :
    L.Predicts V E q := by
  intro B hb
  apply (h B hb).trans
  unfold PathLottery.expect
  apply integral_congr_ae
  unfold PathLottery.Almost at he
  filter_upwards [he] with v hv
  apply integral_congr_ae
  filter_upwards [hv] with w hw
  rw [hw]

namespace ConditionalOn

variable [IsProbabilityMeasure ρ]

/-- An unaltered conditional path law satisfies its own message tests. -/
theorem direct_predicts (h : ConditionalOn V ρ) (he : MeasurableSet E) :
    (PathLottery.direct ρ).Predicts V E (eventProb V.post E) := by
  intro B hb
  have hi := ((eventValue_unit ρ (V.sub _ hb)).indicator he).integrable
  rw [PathLottery.direct_expect, PathLottery.direct_expect,
    (h.mix.split _ hi).2.2]
  exact integral_congr_ae (h.view.signal_prediction hb he)

/-- A path law implementing one possible rejection at the view K. -/
def changed (k : ConditionalOn K ρ) (hd : MeasurableSet D) : PathLottery Ω :=
  PathLottery.refresh k.mix K.kernel_measurable hd

variable [MeasurableSingletonClass Ω]

theorem changed_expect (k : ConditionalOn K ρ) (hd : MeasurableSet D)
    (F : Ω → ℝ) :
    (k.changed hd).expect F = ∫ v, retry K.post D F v ∂ρ :=
  PathLottery.refresh_expect k.mix K.kernel_measurable hd F

theorem changed_almost (k : ConditionalOn K ρ) (hd : MeasurableSet D)
    {p : Ω → Prop} (hp : ∀ᵐ v ∂ρ, p v) : (k.changed hd).Almost p :=
  PathLottery.refresh_almost k.mix K.kernel_measurable hd hp

/-- Tests of earlier messages are unchanged by the private redraw. -/
theorem earlier_predicts (h : ConditionalOn V ρ) (k : ConditionalOn K ρ)
    (hd : MeasurableSet D) (hsub : V.info ≤ K.info)
    (he : MeasurableSet[K.info] E) :
    (k.changed hd).Predicts V E (eventProb V.post E) := by
  intro B hb
  have hf : Measurable[K.info] (E.indicator (eventValue B)) :=
    (measurable_const.indicator (hsub _ hb)).indicator he
  have hg : Measurable[K.info] (fun v => eventProb V.post E v * eventValue B v) :=
    ((V.visible_prob (K.sub _ he)).mono hsub le_rfl).mul
      (measurable_const.indicator (hsub _ hb))
  have horig := h.direct_predicts (K.sub _ he) B hb
  rw [PathLottery.direct_expect, PathLottery.direct_expect] at horig
  rw [k.changed_expect hd, k.changed_expect hd,
    integral_congr_ae (k.mix.retry_fixed D (k.fixes _ hf)),
    integral_congr_ae (k.mix.retry_fixed D (k.fixes _ hg))]
  exact horig

/-- At the selected round the changed law transmits the retained
proposal or, on rejection, an independently redrawn proposal. -/
theorem current_predicts (k : ConditionalOn K ρ) (hd : MeasurableSet D)
    (he : MeasurableSet E) :
    (k.changed hd).Predicts K E (redrawProb K.post D E) := by
  intro B hb
  have hg : Measurable[K.info] (fun v => redrawProb K.post D E v * eventValue B v) :=
    (K.visible_redraw hd he).mul (measurable_const.indicator hb)
  rw [k.changed_expect hd, k.changed_expect hd]
  exact k.mix.retry_current hd
    ((eventValue_unit ρ (K.sub _ hb)).indicator he).integrable
    (k.fixes _ hg) (k.view.redraw_prediction hb hd he)

/-- Tests conditional on a view containing the rejection event are
unchanged. This includes the other player's simultaneous message when
the conditional test first reveals the transmitted sender message. -/
theorem later_predicts (h : ConditionalOn V ρ) (k : ConditionalOn K ρ)
    (hd : MeasurableSet[V.info] D) (he : MeasurableSet E)
    (ht : ∀ᵐ v ∂ρ, Mixes (K.post v) (K.post v) V.post) :
    (k.changed (V.sub _ hd)).Predicts V E (eventProb V.post E) := by
  intro B hb
  have hB := eventValue_unit ρ (V.sub _ hb)
  have hP : UnitRV ρ (eventProb V.post E) := h.view.prob_unit he
  rw [k.changed_expect, k.changed_expect]
  exact k.mix.retry_later h.mix ht (V.sub _ hd) (h.view.fixes_event hd)
    (hB.indicator he).integrable (hP.mul hB).integrable (h.signal_equal hb he)

end ConditionalOn

end TransitionTests

section BehavioralMessages

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ρ : Measure Ω}
  {T : Ω → ℝ} {R : RoundData μ T}

/-- A behavioral rule samples a private token and sends its message
coordinate. One optional rejection is allowed. The token law may depend
only on the information V. The receiver never sees the private token.
The possibility of using an empty rejection set gives ordinary rules. -/
structure ProposalRule (V : PublicView μ) where
  token : Ω → Measure Ω
  probability : ∀ v, IsProbabilityMeasure (token v)
  available : ∀ E : Set Ω, MeasurableSet E → Measurable[V.info] (fun v => token v E)
  reject : Set Ω
  test : MeasurableSet reject

/-- The probability that the token finally used lies in E. -/
def ProposalRule.chance {V : PublicView μ} (p : ProposalRule V) (E : Set Ω) : Ω → ℝ :=
  redrawProb p.token p.reject E

theorem ProposalRule.visible {V : PublicView μ} (p : ProposalRule V)
    {E : Set Ω} (he : MeasurableSet E) : Measurable[V.info] (p.chance E) := by
  have hm (D : Set Ω) (hd : MeasurableSet D) : Measurable[V.info] (eventProb p.token D) :=
    ENNReal.measurable_toReal.comp (p.available D hd)
  exact (hm _ (he.inter p.test.compl)).add ((hm _ p.test).mul (hm _ he))

/-- Real codes for the two public messages. The sender's information
before speaking consists of the opening transcript and the state. The
receiver rule `reply` uses only the opening transcript, even though its
transition will be tested conditional on the state and sender message.
The fields `versions` choose probability versions of posterior kernels
also at exceptional histories. -/
structure Messages (R : RoundData μ T) where
  speak : ℕ → Ω → ℝ
  answer : ℕ → Ω → ℝ
  empty : (R.full 0).info = ⊥
  transcript : ∀ n, (R.full n).info = stateInfo (R.code n)
  opening : ∀ n, (R.known n).info = (R.full n).info ⊔ stateInfo T
  first : ∀ n, (R.half n).info = (R.full n).info ⊔ stateInfo (speak n)
  proposed : ∀ n, (R.sent n).info = (R.half n).info ⊔ stateInfo T
  both : ∀ n, (R.full (n + 1)).info = (R.half n).info ⊔ stateInfo (answer n)
  reply : ℕ → Ω → Measure ℝ
  reply_prob : ∀ n v, IsProbabilityMeasure (reply n v)
  simultaneous : ∀ n B, MeasurableSet B →
    Measurable[(R.full n).info] (fun v => reply n v B)
  versions : ∀ n v, IsProbabilityMeasure ((R.known n).post v)

namespace Messages

theorem speak_visible (C : Messages R) (n : ℕ) :
    Measurable[(R.half n).info] (C.speak n) := by
  have hs : stateInfo (C.speak n) ≤ (R.half n).info := by
    rw [C.first]
    exact le_sup_right
  exact (state_visible _).mono hs le_rfl

theorem answer_visible (C : Messages R) (n : ℕ) :
    Measurable[(R.full (n + 1)).info] (C.answer n) := by
  have hs : stateInfo (C.answer n) ≤ (R.full (n + 1)).info := by
    rw [C.both]
    exact le_sup_right
  exact (state_visible _).mono hs le_rfl

theorem nextInfo (C : Messages R) (n : ℕ) :
    (R.sent n).info ≤ (R.known (n + 1)).info := by
  rw [C.proposed, C.opening]
  exact sup_le_sup (R.receiver n).refines le_rfl

theorem known_mono (C : Messages R) : Monotone (fun n => (R.known n).info) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_trans (R.remembers n) (C.nextInfo n)

/-- A sender who privately simulates a specified type uses the ordinary
proposal law of that type and the transcript. Only the message coordinate
of each sampled token is transmitted. -/
def propose (C : Messages R) (n : ℕ) (D : Set Ω) (hd : MeasurableSet D) :
    ProposalRule (R.known n) where
  token := (R.known n).post
  probability := C.versions n
  available := (R.known n).kernel
  reject := D
  test := hd

def plain (C : Messages R) : ∀ n, ProposalRule (R.known n) :=
  fun n => C.propose n ∅ MeasurableSet.empty

theorem plain_chance (C : Messages R) (n : ℕ) (E : Set Ω) :
    (C.plain n).chance E = eventProb (R.known n).post E := by
  funext v
  simp [plain, propose, ProposalRule.chance, redrawProb, eventProb]

/-- A behavior change in just one round. D is a test of the private
state, the opening transcript and the tentative sender message. -/
def renew (C : Messages R) (k : ℕ) (D : Set Ω)
    (hd : MeasurableSet[(R.sent k).info] D) : ∀ n, ProposalRule (R.known n) :=
  fun n => if n = k then C.propose n D ((R.sent k).sub _ hd) else C.plain n

/-- Sender transition tests from a specified opening round onward. -/
def Sends (C : Messages R) (L : PathLottery Ω) (start : ℕ)
    (σ : ∀ n, ProposalRule (R.known n)) : Prop :=
  ∀ n, start ≤ n → ∀ B : Set ℝ, MeasurableSet B →
    L.Predicts (R.known n) (C.speak n ⁻¹' B) ((σ n).chance (C.speak n ⁻¹' B))

/-- The receiver uses the fixed behavioral kernel at every subsequent
round, including the round of a possible private redraw. -/
def Receives (C : Messages R) (L : PathLottery Ω) (start : ℕ) : Prop :=
  ∀ n, start ≤ n → ∀ B : Set ℝ, MeasurableSet B →
    L.Predicts (R.sent n) (C.answer n ⁻¹' B) (fun v => (C.reply n v B).toReal)

/-- Conditional laws on an unaltered continuation. The last field is
ordinary receiver strategy consistency given the type and sender message.
All three fields concern the original law only. -/
structure Consistent (C : Messages R) (ρ : Measure Ω) (start : ℕ) : Prop where
  known : ∀ n, start ≤ n → ConditionalOn (R.known n) ρ
  sent : ∀ n, start ≤ n → ConditionalOn (R.sent n) ρ
  response : ∀ n, start ≤ n → ∀ᵐ v ∂ρ, ∀ B : Set ℝ, MeasurableSet B →
    eventProb (R.sent n).post (C.answer n ⁻¹' B) v = (C.reply n v B).toReal

/-- Posterior tower laws for views following the opening of round k. -/
structure Downstream (R : RoundData μ T) (ρ : Measure Ω) (k : ℕ) : Prop where
  known : ∀ n, k < n → ∀ᵐ v ∂ρ,
    Mixes ((R.known k).post v) ((R.known k).post v) (R.known n).post
  sent : ∀ n, k ≤ n → ∀ᵐ v ∂ρ,
    Mixes ((R.known k).post v) ((R.known k).post v) (R.sent n).post

namespace Consistent

variable {C : Messages R} {start k : ℕ} {D : Set Ω} [IsProbabilityMeasure ρ]

/-- The direct continuation is generated by copying the ordinary sender
policy against the same receiver policy. -/
theorem direct_sends (h : C.Consistent ρ start) :
    C.Sends (PathLottery.direct ρ) start C.plain := by
  intro n hn B hb
  rw [C.plain_chance]
  exact (h.known n hn).direct_predicts ((R.half n).sub _ (C.speak_visible n hb))

theorem direct_receives (h : C.Consistent ρ start) :
    C.Receives (PathLottery.direct ρ) start := by
  intro n hn B hb
  have he := (R.full (n + 1)).sub _ (C.answer_visible n hb)
  apply ((h.sent n hn).direct_predicts he).congr
  exact PathLottery.direct_almost ((h.response n hn).mono (fun _ hv => hv B hb))

variable [MeasurableSingletonClass Ω]

/-- The private redraw changes exactly the desired sender transition.
This checks every round, including rounds arbitrarily far in the future. -/
theorem changed_sends (h : C.Consistent ρ start) (hk : start ≤ k)
    (hd : MeasurableSet[(R.sent k).info] D) (ht : Downstream R ρ k) :
    C.Sends ((h.known k hk).changed ((R.sent k).sub _ hd)) start (C.renew k D hd) := by
  intro n hn B hb
  have he : MeasurableSet[(R.sent n).info] (C.speak n ⁻¹' B) :=
    (R.halfSent n).sub _ (C.speak_visible n hb)
  have hd' := (R.sent k).sub _ hd
  by_cases hnk : n = k
  · subst n
    simp only [renew, ite_true, propose, ProposalRule.chance]
    exact (h.known k hk).current_predicts hd' ((R.sent k).sub _ he)
  · simp only [renew, hnk, ite_false, plain_chance]
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · have hsub : (R.sent n).info ≤ (R.known k).info :=
        le_trans (C.nextInfo n) (C.known_mono (Nat.succ_le_of_lt hlt))
      exact (h.known n hn).earlier_predicts (h.known k hk) hd'
        (C.known_mono hlt.le) (hsub _ he)
    · have hsub : (R.sent k).info ≤ (R.known n).info :=
        le_trans (C.nextInfo k) (C.known_mono (Nat.succ_le_of_lt hgt))
      exact (h.known n hn).later_predicts (h.known k hk) (hsub _ hd)
        ((R.sent n).sub _ he) (ht.known n hgt)

/-- The receiver's behavioral kernel is unchanged at every round. In
particular, the equality case n = k uses the later-view calculation
because the private decision precedes the disclosure of the reply. -/
theorem changed_receives (h : C.Consistent ρ start) (hk : start ≤ k)
    (hd : MeasurableSet[(R.sent k).info] D) (ht : Downstream R ρ k) :
    C.Receives ((h.known k hk).changed ((R.sent k).sub _ hd)) start := by
  intro n hn B hb
  have he := C.answer_visible n hb
  have hd' := (R.sent k).sub _ hd
  have hp : ((h.known k hk).changed hd').Predicts (R.sent n) (C.answer n ⁻¹' B)
      (eventProb (R.sent n).post (C.answer n ⁻¹' B)) := by
    rcases lt_or_ge n k with hlt | hge
    · have hsub : (R.known (n + 1)).info ≤ (R.known k).info :=
        C.known_mono (Nat.succ_le_of_lt hlt)
      exact (h.sent n hn).earlier_predicts (h.known k hk) hd'
        (le_trans (C.nextInfo n) hsub) (hsub _ ((R.withType (n + 1)) _ he))
    · have hsub : (R.sent k).info ≤ (R.sent n).info := by
        rcases lt_or_eq_of_le hge with hlt | heq
        · exact le_trans (C.nextInfo k)
            (le_trans (C.known_mono (Nat.succ_le_of_lt hlt)) (R.remembers n))
        · subst n
          exact le_rfl
      exact (h.sent n hn).later_predicts (h.known k hk) (hsub _ hd)
        ((R.full (n + 1)).sub _ he) (ht.sent n hge)
  apply hp.congr
  exact (h.known k hk).changed_almost hd' ((h.response n hn).mono (fun _ hv => hv B hb))

end Consistent

end Messages

end BehavioralMessages

end FE188



namespace FE188

section CodedObservations

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Ω → ℝ} {R : RoundData μ T}

/-- The sigma algebra of sets that cannot distinguish two specified
plays. This lets us check information generated by several observations
without making any regularity assumption on their joint distribution. -/
def pairInfo (v w : Ω) : MeasurableSpace Ω := by
  refine ⟨fun E => w ∈ E ↔ v ∈ E, Iff.rfl, ?_, ?_⟩
  · intro E hE
    exact not_congr hE
  · intro f hf
    simp only [Set.mem_iUnion]
    exact exists_congr (fun i => hf i)

theorem stateInfo_pair {v w : Ω} {X : Ω → ℝ} (he : X w = X v) :
    stateInfo X ≤ pairInfo v w := by
  intro E hE
  change ∃ D : Set ℝ, MeasurableSet D ∧ X ⁻¹' D = E at hE
  obtain ⟨D, _, rfl⟩ := hE
  change X w ∈ D ↔ X v ∈ D
  rw [he]

theorem same_of_pair {v w : Ω} {m : MeasurableSpace Ω} {F : Ω → ℝ}
    (h : m ≤ pairInfo v w) (hf : Measurable[m] F) : F w = F v := by
  have he : w ∈ F ⁻¹' {F v} ↔ v ∈ F ⁻¹' {F v} :=
    h _ (hf (measurableSet_singleton (F v)))
  exact he.mpr rfl

/-- Three real observations suffice for a transcript, a new message
and a private state. Repeated observations are allowed. -/
theorem PublicView.coded_three (V : PublicView μ) (X Y Z : Ω → ℝ)
    (hi : V.info = (stateInfo X ⊔ stateInfo Y) ⊔ stateInfo Z) : V.Coded := by
  have hX : stateInfo X ≤ V.info := by
    rw [hi]
    exact le_trans le_sup_left le_sup_left
  have hY : stateInfo Y ≤ V.info := by
    rw [hi]
    exact le_trans le_sup_right le_sup_left
  have hZ : stateInfo Z ≤ V.info := by
    rw [hi]
    exact le_sup_right
  let c : ℕ → Ω → ℝ := fun i => if i = 0 then X else if i = 1 then Y else Z
  refine ⟨c, ?_, ?_⟩
  · intro i
    dsimp only [c]
    split
    · exact (state_visible X).mono hX le_rfl
    · split
      · exact (state_visible Y).mono hY le_rfl
      · exact (state_visible Z).mono hZ le_rfl
  · intro v w he F hf
    have hx : X w = X v := by simpa [c] using he 0
    have hy : Y w = Y v := by simpa [c] using he 1
    have hz : Z w = Z v := by simpa [c] using he 2
    apply same_of_pair _ hf
    rw [hi]
    exact sup_le (sup_le (stateInfo_pair hx) (stateInfo_pair hy))
      (stateInfo_pair hz)

namespace Messages

theorem known_coded (C : Messages R) (n : ℕ) : (R.known n).Coded := by
  apply PublicView.coded_three _ (R.code n) (R.code n) T
  rw [C.opening, C.transcript, sup_idem]

theorem sent_coded (C : Messages R) (n : ℕ) : (R.sent n).Coded := by
  apply PublicView.coded_three _ (R.code n) (C.speak n) T
  rw [C.proposed, C.first, C.transcript]

end Messages

end CodedObservations

section BehavioralLocalization

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace I]
  {μ : Measure Ω} {ν : Measure I} {P : I → Measure Ω}
  {T : Ω → ℝ} {R : RoundData μ T}

namespace Messages

/-- Consistency of the original conditional laws. The first two fields
are the ordinary tower laws between nested observations of a sender.
The last field specifies the distribution of the receiver's message
given the sender's information and current message. It uses the same
kernel depending only on the opening public transcript in every case.
There are no conditions here on deviations or equilibrium payoffs. -/
structure Bayesian (C : Messages R) : Prop where
  known : ∀ k n, k ≤ n → ∀ᵐ v ∂μ,
    Mixes ((R.known k).post v) ((R.known k).post v) (R.known n).post
  sent : ∀ k n, k ≤ n → ∀ᵐ v ∂μ,
    Mixes ((R.known k).post v) ((R.known k).post v) (R.sent n).post
  response : ∀ n, ∀ᵐ v ∂μ, ∀ B : Set ℝ, MeasurableSet B →
    eventProb (R.sent n).post (C.answer n ⁻¹' B) v = (C.reply n v B).toReal

namespace Bayesian

variable {C : Messages R} [IsProbabilityMeasure μ]

/-- Localize all subsequent transition laws to almost every opening
history and type. Countability of the rounds permits a single exceptional
set for the whole continuation, even if the expected duration is infinite. -/
theorem continuation (h : C.Bayesian) (k : ℕ) :
    ∀ᵐ v ∂μ, C.Consistent ((R.known k).post v) k := by
  have hK : ∀ᵐ v ∂μ, ∀ n : ℕ, k ≤ n →
      ConditionalOn (R.known n) ((R.known k).post v) := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : k ≤ n
    · have ht := (C.known_coded n).localize (R.known k).mix (h.known k n hn)
      exact ht.mono (fun _ hv _ => hv)
    · exact Filter.Eventually.of_forall (fun _ h' => (hn h').elim)
  have hS : ∀ᵐ v ∂μ, ∀ n : ℕ, k ≤ n →
      ConditionalOn (R.sent n) ((R.known k).post v) := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : k ≤ n
    · have ht := (C.sent_coded n).localize (R.known k).mix (h.sent k n hn)
      exact ht.mono (fun _ hv _ => hv)
    · exact Filter.Eventually.of_forall (fun _ h' => (hn h').elim)
  have hR : ∀ᵐ v ∂μ, ∀ n : ℕ, ∀ᵐ w ∂(R.known k).post v,
      ∀ B : Set ℝ, MeasurableSet B →
        eventProb (R.sent n).post (C.answer n ⁻¹' B) w = (C.reply n w B).toReal :=
    ae_all_iff.mpr (fun n => (R.known k).mix.to_components (h.response n))
  filter_upwards [hK, hS, hR] with v hk hs hr
  exact ⟨hk, hs, fun n _ => hr n⟩

/-- The downstream tower identities hold under almost every component
of any disintegration of the original play law. -/
theorem downstream (h : C.Bayesian) (hm : Mixes μ ν P) (k : ℕ) :
    ∀ᵐ i ∂ν, Downstream R (P i) k := by
  have hall : ∀ᵐ i ∂ν, ∀ n : ℕ, k ≤ n →
      (∀ᵐ v ∂P i, Mixes ((R.known k).post v) ((R.known k).post v)
        (R.known n).post) ∧
      (∀ᵐ v ∂P i, Mixes ((R.known k).post v) ((R.known k).post v)
        (R.sent n).post) := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : k ≤ n
    · filter_upwards [hm.to_components (h.known k n hn),
        hm.to_components (h.sent k n hn)] with i hi hi'
      exact fun _ => ⟨hi, hi'⟩
    · exact Filter.Eventually.of_forall (fun _ h' => (hn h').elim)
  filter_upwards [hall] with i hi
  exact ⟨fun n hn => (hi n hn.le).1, fun n hn => (hi n hn).2⟩

/-- The simulated type's root lottery supplies all the ordinary
conditional laws used to evaluate its possible private redraws. -/
theorem at_type {Q : ℝ → Measure Ω} (hc : C.Bayesian) (h : StateLaw μ T Q)
    (hk : ∀ᵐ v ∂μ, (R.known 0).post v = Q (T v)) :
    ∀ᵐ s ∂prior, C.Consistent (Q s) 0 := by
  apply h.transport
  filter_upwards [hc.continuation 0, hk] with v hv he
  rw [he] at hv
  exact hv

end Bayesian

end Messages

end BehavioralLocalization

section BehavioralIncentives

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ρ : Measure Ω}
  {P : ℝ → Measure Ω} {T A : Ω → ℝ} {R : RoundData μ T}
  {G : Set Ω} {b : ℝ}

namespace Messages

/-- For the deviations used here it suffices to compare terminating
plays with bounded actions that respect the public protocol. G can
encode the legal transcripts, including history-dependent message
opportunities. It may be any set of full equilibrium probability. -/
def Ends (R : RoundData μ T) (G : Set Ω) (A : Ω → ℝ) (v : Ω) : Prop :=
  v ∈ G ∧ v ∈ R.stopped (R.time v) ∧ 0 ≤ A v ∧ A v ≤ 1

theorem ends_ae (R : RoundData μ T) (hG : ∀ᵐ v ∂μ, v ∈ G)
    (ha : UnitRV μ A) : ∀ᵐ v ∂μ, Ends R G A v := by
  filter_upwards [hG, R.terminates, ha.bounds] with v hg ht hu
  exact ⟨hg, ht, hu⟩

/-- A feasible sender continuation in behavioral form. The label s on
its path space is privately selected by the sender and need not be its
true type. Its role is to index the sender's randomized strategy. The
receiver sees only the public transcript. The two transition tests
specify the actual transmitted messages in every remaining round.
The action is the fixed receiver response on the resulting transcript. -/
structure Continuation (C : Messages R) (G : Set Ω) (A : Ω → ℝ)
    (k : ℕ) (c : ℝ) (L : PathLottery Ω) : Prop where
  history : L.Almost (fun v => R.code k v = c)
  label : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ L.Almost (fun v => T v = s)
  admissible : L.Almost (Ends R G A)
  sender : ∃ σ : ∀ n, ProposalRule (R.known n), C.Sends L k σ
  receiver : C.Receives L k

/-- Sender best response tested against feasible continuation policies.
The realized type enters the objective on both sides. A fixed alternative
may have its own exceptional set of true types at each reached history.
Only policies terminating almost surely are included in these tests. -/
def SenderBest (C : Messages R) (G : Set Ω) (b : ℝ) (A : Ω → ℝ) : Prop :=
  ∀ k : ℕ, ∀ᵐ v ∂μ, ∀ L : PathLottery Ω,
    C.Continuation G A k (R.code k v) L → ∀ᵐ w ∂(R.full k).post v,
      (∫ u, senderLoss b (T w) (A u) ∂(R.known k).post w) ≤
        L.expect (fun u => senderLoss b (T w) (A u))

namespace Consistent

variable {C : Messages R} {k n : ℕ} {s c : ℝ} [IsProbabilityMeasure ρ]

/-- Ordinary play from an imitated type and history is a feasible
continuation, including all future simultaneous receiver transitions. -/
theorem direct_continuation (h : C.Consistent ρ k)
    (hcode : ∀ᵐ v ∂ρ, R.code k v = c)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hpin : ∀ᵐ v ∂ρ, T v = s)
    (hend : ∀ᵐ v ∂ρ, Ends R G A v) :
    C.Continuation G A k c (PathLottery.direct ρ) := by
  exact ⟨PathLottery.direct_almost hcode,
    ⟨s, hs, hs', PathLottery.direct_almost hpin⟩,
    PathLottery.direct_almost hend, ⟨C.plain, h.direct_sends⟩, h.direct_receives⟩

variable [MeasurableSingletonClass Ω]

/-- Rejecting one tentative proposal is implemented by changing just
the corresponding behavioral rule. Absolute continuity preserves all
path restrictions, including termination and the simulated type. -/
theorem changed_continuation (h : C.Consistent ρ k) (hn : k ≤ n)
    {D : Set Ω} (hd : MeasurableSet[(R.sent n).info] D)
    (ht : Downstream R ρ n) (hcode : ∀ᵐ v ∂ρ, R.code k v = c)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hpin : ∀ᵐ v ∂ρ, T v = s)
    (hend : ∀ᵐ v ∂ρ, Ends R G A v) :
    C.Continuation G A k c ((h.known n hn).changed ((R.sent n).sub _ hd)) := by
  have hd' := (R.sent n).sub _ hd
  exact ⟨(h.known n hn).changed_almost hd' hcode,
    ⟨s, hs, hs', (h.known n hn).changed_almost hd' hpin⟩,
    (h.known n hn).changed_almost hd' hend,
    ⟨C.renew n D hd, h.changed_sends hn hd ht⟩, h.changed_receives hn hd ht⟩

end Consistent

namespace SenderBest

variable {C : Messages R} [IsProbabilityMeasure μ]

/-- Derive imitation inequalities at full public histories from the
sender's continuation best responses. The action lottery of the other
type is obtained using its behavioral proposal rules. -/
theorem copy_at (hopt : C.SenderBest G b A) (hc : C.Bayesian)
    (ht : UnitRV μ T) (ha : UnitRV μ A) (hG : ∀ᵐ v ∂μ, v ∈ G) (k : ℕ) :
    ∀ᵐ v ∂μ, CopyAt ((R.full k).post v) (R.known k).post b T A := by
  have hcode : Measurable[(R.known k).info] (R.code k) :=
    (R.observed k).mono (R.withType k) le_rfl
  have hdev : ∀ᵐ w ∂μ, ∃ L : PathLottery Ω,
      C.Continuation G A k (R.code k w) L ∧
      ∀ F : Ω → ℝ, L.expect F = ∫ u, F u ∂(R.known k).post w := by
    filter_upwards [hc.continuation k, ht.bounds,
      (R.known k).fixes _ hcode, (R.known k).fixes T (R.seesType k),
      (R.known k).mix.to_components (ends_ae R hG ha)]
      with w hw hb hwc hwt hwe
    letI : IsProbabilityMeasure ((R.known k).post w) := C.versions k w
    exact ⟨PathLottery.direct ((R.known k).post w),
      hw.direct_continuation hwc hb.1 hb.2 hwt hwe,
      fun F => PathLottery.direct_expect F⟩
  filter_upwards [hopt k, (R.full k).mix.to_components hdev,
    (R.full k).fixes _ (R.observed k)] with v hbest hv hfix
  unfold CopyAt
  filter_upwards [hv, hfix] with w hw he
  obtain ⟨L, hL, hexp⟩ := hw
  rw [he] at hL
  filter_upwards [hbest L hL] with u hu
  rw [hexp] at hu
  exact hu

variable [MeasurableSingletonClass Ω]

/-- At the root, copying a simulated type and using one private redraw
is feasible for almost every simulated type. Consequently the required
redraw inequalities follow from the same continuation best responses.
The proof permits arbitrary measurable rejection sets in the sender's
information at the moment of the proposal. -/
theorem retry_optimal (hopt : C.SenderBest G b A) (hc : C.Bayesian)
    (h : StateLaw μ T P) (ha : UnitRV μ A) (hG : ∀ᵐ v ∂μ, v ∈ G)
    (hk : ∀ᵐ v ∂μ, (R.known 0).post v = P (T v)) (n : ℕ) :
    RetryOptimal (R.sent n).info b P (R.known n).post A := by
  intro D hd
  have hcode := (R.full 0).fixes _ (R.observed 0)
  obtain ⟨v, _, hroot, hfix, hbest⟩ := witness_on (show μ Set.univ ≠ 0 by simp)
    (R.root.and (hcode.and (hopt 0)))
  rw [hroot] at hfix hbest
  filter_upwards [h.mix.prob, h.pins, prior_unit, h.mix.to_components hfix,
    h.mix.to_components (ends_ae R hG ha), hc.at_type h hk, hc.downstream h.mix n]
    with s hp hpin hs hsfix hend hcons hdown
  letI : IsProbabilityMeasure (P s) := hp
  have hdev := hcons.changed_continuation (Nat.zero_le n) hd hdown hsfix
    hs.1 hs.2.le hpin hend
  have hcomp := hbest _ hdev
  apply h.transport
  filter_upwards [hk, hcomp] with w hw hw'
  rw [hw, (hcons.known n (Nat.zero_le n)).changed_expect ((R.sent n).sub _ hd)] at hw'
  exact hw'

end SenderBest

end Messages

end BehavioralIncentives

section BehavioralComparison

variable {Ω : Type*} {info : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ℝ → Measure Ω}
  {T A : Ω → ℝ} {R : RoundData μ T} {C : Messages R}
  {M N : ℕ → Ω → ℝ} {b : ℝ} {G : Set Ω}

/-- Strict comparison for behavioral path laws with coherent posteriors
and forecasts. The best-response hypotheses refer to sender policies
and receiver actions. The imitation comparisons, redraw restrictions,
forecast invariance and bounded public process are all derived. -/
theorem Messages.strict_of_behavior (h : StateLaw μ T P)
    (ha : TerminalOptimal μ info T A) (hb : Bias b)
    (hc : C.Bayesian) (hopt : C.SenderBest G b A) (hG : ∀ᵐ v ∂μ, v ∈ G)
    (hm : ∀ n, Forecast (R.known n) A (M n))
    (hn : ∀ n, Forecast (R.sent n) A (N n))
    (hk : ∀ᵐ v ∂μ, (R.known 0).post v = P (T v))
    (hpublic : ∀ n, (R.full n).info ≤ info)
    (htime : Measurable[info] R.time)
    (hact : ∀ n, Measurable[(R.full n).info] ((R.stopped n).indicator A)) :
    b * (1 - b) / 3 < (∫ v, receiverLoss (T v) (A v) ∂μ) ∧
    b * (1 - b) / 3 + b ^ 2 < (∫ v, senderLoss b (T v) (A v) ∂μ) := by
  have hA := ha.unit h.unit
  have hcopy := hopt.copy_at hc h.unit hA hG
  have hretry := hopt.retry_optimal hc h hA hG hk
  have htower : ∀ n, ∀ᵐ s ∂prior, Mixes (P s) (P s) (R.known n).post := by
    intro n
    filter_upwards [hc.at_type h hk] with s hs
    exact (hs.known n (Nat.zero_le n)).mix
  have hstrict := R.strict_of_retry h ha hb hm hn hcopy htower hretry hk
    hpublic htime hact
  refine ⟨hstrict, ?_⟩
  rw [ha.sender_loss h.unit b]
  exact add_lt_add_left hstrict _

end BehavioralComparison

end FE188



namespace FE188

section ConstructForecasts

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℝ}

/-- Clipping is used only to select versions at exceptional histories. -/
def clipUnit (X : Ω → ℝ) (v : Ω) : ℝ := max (min (X v) 1) 0

theorem clipUnit_unit (ρ : Measure Ω) (hx : Measurable X) :
    UnitRV ρ (clipUnit X) := by
  refine ⟨(hx.min measurable_const).max measurable_const, ?_⟩
  exact Filter.Eventually.of_forall (fun _ =>
    ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩)

/-- One binary digit of a bounded payoff and the residual after removing it. -/
def upperDigit (X : Ω → ℝ) : Set Ω := {v | 1 / 2 ≤ X v}

def digitRest (X : Ω → ℝ) (v : Ω) : ℝ := 2 * X v - eventValue (upperDigit X) v

theorem measurable_upperDigit (hx : Measurable X) : MeasurableSet (upperDigit X) :=
  measurableSet_le measurable_const hx

theorem measurable_digitRest (hx : Measurable X) : Measurable (digitRest X) :=
  (measurable_const.mul hx).sub (measurable_const.indicator (measurable_upperDigit hx))

theorem UnitRV.digitRest_unit (hx : UnitRV μ X) : UnitRV μ (digitRest X) := by
  classical
  refine ⟨measurable_digitRest hx.measurable, ?_⟩
  filter_upwards [hx.bounds] with v hv
  by_cases hd : v ∈ upperDigit X
  · have h : 1 / 2 ≤ X v := hd
    simp only [digitRest, eventValue, Set.indicator_of_mem hd]
    constructor <;> linarith only [h, hv.2]
  · have h : X v < 1 / 2 := lt_of_not_ge hd
    simp only [digitRest, eventValue, Set.indicator_of_notMem hd]
    constructor <;> linarith only [h, hv.1]

/-- Finite lower approximations to a posterior mean, expressed entirely
in terms of conditional probabilities of measurable events. -/
def digitAverage (K : Ω → Measure Ω) : ℕ → (Ω → ℝ) → Ω → ℝ
  | 0, _ => fun _ => 0
  | n + 1, X => fun v =>
      (eventProb K (upperDigit X) v + digitAverage K n (digitRest X) v) / 2

theorem digitAverage_error {K : Ω → Measure Ω} {v : Ω}
    [IsProbabilityMeasure (K v)] (n : ℕ) (hx : UnitRV (K v) X) :
    0 ≤ avg K X v - digitAverage K n X v ∧
      (avg K X v - digitAverage K n X v) * (2 : ℝ) ^ n ≤ 1 := by
  induction n generalizing X with
  | zero =>
    simpa [digitAverage, avg] using And.intro hx.moments.1 hx.moments.2.1
  | succ n ih =>
    have h := ih hx.digitRest_unit
    have hd := measurable_upperDigit hx.measurable
    have i₁ : Integrable (fun w => 2 * X w) (K v) := hx.integrable.const_mul _
    have i₂ := (eventValue_unit (K v) hd).integrable
    have he : avg K (digitRest X) v = 2 * avg K X v - eventProb K (upperDigit X) v := by
      unfold avg digitRest eventProb
      rw [integral_sub i₁ i₂, integral_const_mul, integral_eventValue hd]
    rw [he] at h
    rw [digitAverage, pow_succ]
    constructor <;> linarith only [h.1, h.2]

namespace PublicView

variable (V : PublicView μ)

theorem digit_visible (n : ℕ) (hx : Measurable X) :
    Measurable[V.info] (digitAverage V.post n X) := by
  induction n generalizing X with
  | zero => exact measurable_const
  | succ n ih =>
    exact ((V.visible_prob (measurable_upperDigit hx)).add
      (ih (measurable_digitRest hx))).div measurable_const

/-- A concrete version of the forecast. Assign zero if the posterior
kernel is not a probability measure at the supplied history. -/
def readout (X : Ω → ℝ) (v : Ω) : ℝ := by
  classical
  exact if V.post v Set.univ = 1 then avg V.post (clipUnit X) v else 0

/-- Measurability is proved by a countable intersection of sublevel
sets. It does not require invoking a kernel integration theorem. -/
theorem readout_visible (hx : Measurable X) : Measurable[V.info] (V.readout X) := by
  classical
  let f : ℕ → Ω → ℝ := fun n v =>
    if V.post v Set.univ = 1 then digitAverage V.post n (clipUnit X) v else 0
  have hprob : MeasurableSet[V.info] {v | V.post v Set.univ = 1} :=
    measurableSet_eq_fun (V.kernel _ MeasurableSet.univ) measurable_const
  have hm (n : ℕ) : Measurable[V.info] (f n) :=
    Measurable.ite hprob (V.digit_visible n (clipUnit_unit μ hx).measurable)
      measurable_const
  apply measurable_of_Iic
  intro c
  change MeasurableSet[V.info] {v | V.readout X v ≤ c}
  have he : {v | V.readout X v ≤ c} = ⋂ n : ℕ, {v | f n v ≤ c} := by
    ext v
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    by_cases hp : V.post v Set.univ = 1
    · letI : IsProbabilityMeasure (V.post v) := ⟨hp⟩
      simp only [readout, f, if_pos hp]
      have herr (n : ℕ) := digitAverage_error (K := V.post) (v := v) n
        (clipUnit_unit (V.post v) hx)
      constructor
      · intro h n
        linarith only [h, (herr n).1]
      · intro h
        by_contra hn
        have hd := sub_pos.mpr (lt_of_not_ge hn)
        obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt
          (1 / (avg V.post (clipUnit X) v - c)) (show (1 : ℝ) < 2 by norm_num)
        have hpos : (0 : ℝ) ≤ 2 ^ n := by positivity
        have hmul := mul_le_mul_of_nonneg_right (h n) hpos
        linarith only [(div_lt_iff₀ hd).mp hn', hmul, (herr n).2]
    · simp [readout, f, hp]
  rw [he]
  exact MeasurableSet.iInter (fun n => measurableSet_le (hm n) measurable_const)

/-- All forecasts used in the public update can be constructed from
regular conditional laws and the equilibrium action alone. -/
theorem readout_forecast [IsProbabilityMeasure μ] (hx : UnitRV μ X) :
    Forecast V X (V.readout X) := by
  classical
  refine ⟨V.readout_visible hx.measurable, ?_⟩
  filter_upwards [V.mix.prob, V.mix.unit_components hx] with v hp hu
  letI : IsProbabilityMeasure (V.post v) := hp
  have hp' : V.post v Set.univ = 1 := measure_univ
  have he : X =ᵐ[V.post v] clipUnit X := by
    filter_upwards [hu.bounds] with w hw
    simp only [clipUnit, min_eq_left hw.2, max_eq_left hw.1]
  rw [readout, if_pos hp']
  exact integral_congr_ae he

end PublicView

end ConstructForecasts

section BehavioralForecastComparison

variable {Ω : Type*} {info : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ℝ → Measure Ω}
  {T A : Ω → ℝ} {R : RoundData μ T} {C : Messages R}
  {b : ℝ} {G : Set Ω}

/-- Strict comparison with no supplied conditional action means. -/
theorem Messages.strict_of_policies (h : StateLaw μ T P)
    (ha : TerminalOptimal μ info T A) (hb : Bias b)
    (hc : C.Bayesian) (hopt : C.SenderBest G b A) (hG : ∀ᵐ v ∂μ, v ∈ G)
    (hk : ∀ᵐ v ∂μ, (R.known 0).post v = P (T v))
    (hpublic : ∀ n, (R.full n).info ≤ info)
    (htime : Measurable[info] R.time)
    (hact : ∀ n, Measurable[(R.full n).info] ((R.stopped n).indicator A)) :
    b * (1 - b) / 3 < (∫ v, receiverLoss (T v) (A v) ∂μ) ∧
    b * (1 - b) / 3 + b ^ 2 < (∫ v, senderLoss b (T v) (A v) ∂μ) := by
  have hu := ha.unit h.unit
  exact Messages.strict_of_behavior
    (M := fun n => (R.known n).readout A) (N := fun n => (R.sent n).readout A)
    h ha hb hc hopt hG (fun n => (R.known n).readout_forecast hu)
    (fun n => (R.sent n).readout_forecast hu) hk hpublic htime hact

end BehavioralForecastComparison

section ConditionalInformation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ρ : Measure Ω}
  {V : PublicView μ}

/-- Events having a version in the specified information under a given
law. The law can be a posterior concentrated on one public history. -/
def lawInfo (ρ : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω := by
  refine ⟨fun B => ∃ D : Set Ω, MeasurableSet[m] D ∧
    ∀ᵐ w ∂ρ, w ∈ B ↔ w ∈ D, ?_, ?_, ?_⟩
  · exact ⟨∅, @MeasurableSet.empty Ω m, Filter.Eventually.of_forall (fun _ => Iff.rfl)⟩
  · intro B hB
    obtain ⟨D, hd, he⟩ := hB
    exact ⟨Dᶜ, hd.compl, he.mono (fun _ h => not_congr h)⟩
  · intro f hf
    let g : ℕ → Set Ω := fun n => Classical.choose (hf n)
    have hg (n : ℕ) : MeasurableSet[m] (g n) ∧
        ∀ᵐ w ∂ρ, w ∈ f n ↔ w ∈ g n := Classical.choose_spec (hf n)
    have hall : ∀ᵐ w ∂ρ, ∀ n, w ∈ f n ↔ w ∈ g n :=
      ae_all_iff.mpr (fun n => (hg n).2)
    refine ⟨⋃ n, g n, MeasurableSet.iUnion (fun n => (hg n).1), ?_⟩
    filter_upwards [hall] with w hw
    simp only [Set.mem_iUnion]
    exact exists_congr hw

theorem le_lawInfo (ρ : Measure Ω) (m : MeasurableSpace Ω) : m ≤ @lawInfo Ω mΩ ρ m := by
  intro E he
  exact ⟨E, he, Filter.Eventually.of_forall (fun _ => Iff.rfl)⟩

/-- All public observations are simultaneously fixed on a common
posterior fiber when the public information is countably coded. -/
theorem PublicView.Coded.fiber (hc : V.Coded) :
    ∀ᵐ v ∂μ, ∀ᵐ w ∂V.post v, ∀ F : Ω → ℝ, Measurable[V.info] F → F w = F v := by
  obtain ⟨c, hvis, hdet⟩ := hc
  have hall : ∀ᵐ v ∂μ, ∀ n, ∀ᵐ w ∂V.post v, c n w = c n v :=
    ae_all_iff.mpr (fun n => V.fixes _ (hvis n))
  filter_upwards [hall] with v hv
  have he : ∀ᵐ w ∂V.post v, ∀ n, c n w = c n v := ae_all_iff.mpr hv
  filter_upwards [he] with w hw
  exact hdet v w hw

/-- Under a posterior fixing an observation, its events have constant
versions and can be removed from a join of information fields. -/
theorem frozen_le_lawInfo {m : MeasurableSpace Ω} {v : Ω}
    (hf : ∀ᵐ w ∂ρ, ∀ F : Ω → ℝ, Measurable[m] F → F w = F v)
    (m' : MeasurableSpace Ω) : m ≤ @lawInfo Ω mΩ ρ m' := by
  classical
  intro B hb
  have hm : Measurable[m] (eventValue B) := measurable_const.indicator hb
  by_cases hv : v ∈ B
  · refine ⟨Set.univ, @MeasurableSet.univ Ω m', ?_⟩
    filter_upwards [hf] with w hw
    have he := hw _ hm
    by_cases h : w ∈ B <;> simp [eventValue, h, hv] at he ⊢
  · refine ⟨∅, @MeasurableSet.empty Ω m', ?_⟩
    filter_upwards [hf] with w hw
    have he := hw _ hm
    by_cases h : w ∈ B <;> simp [eventValue, h, hv] at he ⊢

end ConditionalInformation

section ConditionalIndependence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ρ : Measure Ω}
  {U V : PublicView μ} {E : Set Ω} {J : Ω → ℝ}

namespace ConditionalOn

variable [IsProbabilityMeasure ρ]

/-- Uniqueness of a constant conditional probability, proved directly
by testing the two observable comparison events. -/
theorem fixed_chance (h : ConditionalOn V ρ) (he : MeasurableSet E) {p : ℝ}
    (htest : ∀ D : Set Ω, MeasurableSet[V.info] D →
      (∫ w, E.indicator (eventValue D) w ∂ρ) = p * (ρ D).toReal) :
    ∀ᵐ w ∂ρ, eventProb V.post E w = p := by
  classical
  let Q := eventProb V.post E
  have hv : Measurable[V.info] Q := V.visible_prob he
  have hu : UnitRV ρ Q := h.view.prob_unit he
  change Q =ᵐ[ρ] (fun _ => p)
  apply visible_integrals_eq hv measurable_const
  intro D hd
  have hd' := V.sub _ hd
  have hD := eventValue_unit ρ hd'
  have hpred := h.direct_predicts he D hd
  rw [PathLottery.direct_expect, PathLottery.direct_expect, htest D hd] at hpred
  rw [← product_eventValue D Q, ← product_eventValue D (fun _ => p)]
  refine ⟨(hu.mul hD).integrable, hD.integrable.const_mul p, ?_⟩
  rw [integral_const_mul, integral_eventValue hd']
  exact hpred.symm

/-- Bayes' rule in the direction needed for a receiver message. Suppose
that the law of J conditional on U is constant and that every V event
is, up to null sets, an event of J. Then observing V leaves the
probability of any U event unchanged. The argument allows continuous
signals, null singletons and atoms. -/
theorem independent_of_signal (hu : ConditionalOn U ρ) (hv : ConditionalOn V ρ)
    (hj : Measurable J) (hsub : V.info ≤ lawInfo ρ (stateInfo J))
    (hconstant : ∀ B : Set ℝ, MeasurableSet B → ∃ p : ℝ,
      ∀ᵐ w ∂ρ, eventProb U.post (J ⁻¹' B) w = p)
    (he : MeasurableSet[U.info] E) : ∀ᵐ w ∂ρ, V.post w E = ρ E := by
  classical
  have hreal : ∀ᵐ w ∂ρ, eventProb V.post E w = (ρ E).toReal := by
    apply hv.fixed_chance (U.sub _ he)
    intro D hd
    obtain ⟨D', hd', hagree⟩ := hsub _ hd
    change ∃ B : Set ℝ, MeasurableSet B ∧ J ⁻¹' B = D' at hd'
    obtain ⟨B, hb, rfl⟩ := hd'
    obtain ⟨p, hp⟩ := hconstant B hb
    have factor (S : Set Ω) (hs : MeasurableSet[U.info] S) :
        (∫ w, D.indicator (eventValue S) w ∂ρ) = p * (ρ S).toReal := by
      have hpred := hu.direct_predicts (hj hb) S hs
      rw [PathLottery.direct_expect, PathLottery.direct_expect] at hpred
      have e₁ : D.indicator (eventValue S) =ᵐ[ρ]
          (J ⁻¹' B).indicator (eventValue S) := by
        filter_upwards [hagree] with w hw
        by_cases hwd : w ∈ D
        · rw [Set.indicator_of_mem hwd, Set.indicator_of_mem (hw.mp hwd)]
        · rw [Set.indicator_of_notMem hwd,
            Set.indicator_of_notMem (show w ∉ J ⁻¹' B from fun h => hwd (hw.mpr h))]
      have e₂ : (fun w => eventProb U.post (J ⁻¹' B) w * eventValue S w) =ᵐ[ρ]
          (fun w => p * eventValue S w) := by
        filter_upwards [hp] with w hw
        rw [hw]
      rw [integral_congr_ae e₁, hpred, integral_congr_ae e₂,
        integral_const_mul, integral_eventValue (U.sub _ hs)]
    have hmass : (ρ D).toReal = p := by
      have hf := factor Set.univ (@MeasurableSet.univ Ω U.info)
      have hunit : D.indicator (eventValue Set.univ) = eventValue D := by
        funext w
        by_cases hw : w ∈ D <;> simp [eventValue, hw]
      rw [hunit, integral_eventValue (V.sub _ hd), measure_univ,
        ENNReal.toReal_one, mul_one] at hf
      exact hf
    have hswap : E.indicator (eventValue D) = D.indicator (eventValue E) := by
      funext w
      by_cases hw : w ∈ E <;> by_cases hw' : w ∈ D <;> simp [eventValue, hw, hw']
    rw [hswap, factor E he, hmass, mul_comm]
  filter_upwards [hreal, hv.mix.prob] with w hw hp
  letI : IsProbabilityMeasure (V.post w) := hp
  unfold eventProb at hw
  have h := congrArg ENNReal.ofReal hw
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  exact h

end ConditionalOn

/-- Independence in the receiver reveal is a consequence of the
simultaneous behavioral message law. H is the public transcript with
the tentative sender message disclosed for conditioning, K adds the
state, and G adds the receiver reply. The reply kernel q is measurable
already at H. In the simultaneous model it is measurable even before
the sender message. Only posterior tower laws are used here. -/
theorem reveal_of_response [IsProbabilityMeasure μ]
    {H K G : PublicView μ} {T J : Ω → ℝ}
    (hc : H.Coded) (kc : K.Coded) (gc : G.Coded)
    (hk : PosteriorStep H K) (hg : PosteriorStep H G)
    (ht : stateInfo T ≤ K.info) (hj : G.info = H.info ⊔ stateInfo J)
    (q : Ω → Measure ℝ)
    (hq : ∀ B : Set ℝ, MeasurableSet B → Measurable[H.info] (fun v => q v B))
    (hresponse : ∀ᵐ v ∂μ, ∀ B : Set ℝ, MeasurableSet B →
      eventProb K.post (J ⁻¹' B) v = (q v B).toReal) :
    ReceiverReveal (stateInfo T) H G := by
  have hji : stateInfo J ≤ G.info := by
    rw [hj]
    exact le_sup_right
  have hJ : Measurable J := (state_visible J).mono (le_trans hji G.sub) le_rfl
  refine ⟨le_trans ht K.sub, hg.sub, hg.tower, ?_⟩
  filter_upwards [H.mix.prob, hc.fiber, kc.localize H.mix hk.tower,
    gc.localize H.mix hg.tower, H.mix.to_components hresponse]
    with v hp hfix hu hv hr
  letI : IsProbabilityMeasure (H.post v) := hp
  have hsub : G.info ≤ lawInfo (H.post v) (stateInfo J) := by
    rw [hj]
    exact sup_le (frozen_le_lawInfo hfix _) (le_lawInfo _ _)
  have hconst : ∀ B : Set ℝ, MeasurableSet B → ∃ p : ℝ,
      ∀ᵐ w ∂H.post v, eventProb K.post (J ⁻¹' B) w = p := by
    intro B hb
    refine ⟨(q v B).toReal, ?_⟩
    have hm : Measurable[H.info] (fun w => (q w B).toReal) :=
      ENNReal.measurable_toReal.comp (hq B hb)
    filter_upwards [hr, hfix] with w hw hf
    exact (hw B hb).trans (hf _ hm)
  intro E he
  exact hu.independent_of_signal hv hJ hsub hconst (ht _ he)

/-- Instantiate the preceding result with real transcript and message
codes. The response law depends only on the opening transcript c. This
constructor has no hypothesis concerning the posterior distribution of
the state after observing the reply. -/
theorem reveal_of_simultaneous [IsProbabilityMeasure μ]
    {H K G : PublicView μ} {T c i j d : Ω → ℝ}
    (hh : H.info = stateInfo c ⊔ stateInfo i)
    (hk : K.info = H.info ⊔ stateInfo T)
    (hg : G.info = H.info ⊔ stateInfo j)
    (hd : G.info = stateInfo d)
    (htk : PosteriorStep H K) (htg : PosteriorStep H G)
    (q : Ω → Measure ℝ)
    (hq : ∀ B : Set ℝ, MeasurableSet B → Measurable[stateInfo c] (fun v => q v B))
    (hresponse : ∀ᵐ v ∂μ, ∀ B : Set ℝ, MeasurableSet B →
      eventProb K.post (j ⁻¹' B) v = (q v B).toReal) :
    ReceiverReveal (stateInfo T) H G := by
  have hc : H.Coded := by
    apply H.coded_three c c i
    rw [hh, sup_idem]
  have kc : K.Coded := by
    apply K.coded_three c i T
    rw [hk, hh]
  have gc : G.Coded := by
    apply G.coded_three d d d
    rw [hd, sup_idem, sup_idem]
  have ht : stateInfo T ≤ K.info := by
    rw [hk]
    exact le_sup_right
  have hpre : stateInfo c ≤ H.info := by
    rw [hh]
    exact le_sup_left
  exact reveal_of_response hc kc gc htk htg ht hg q
    (fun B hb => (hq B hb).mono hpre le_rfl) hresponse

end ConditionalIndependence

end FE188



namespace FE188

section PublicProtocol

variable {Ω : Type*} {info : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {T A : Ω → ℝ} {P : ℝ → Measure Ω}

/-- A family of regular conditional laws on the play space, chosen with
probability versions everywhere and with the ordinary tower identities
between nested information fields. The family can include the players'
private information as well as the public observations. -/
structure PosteriorFamily (μ : Measure Ω) where
  member : PublicView μ → Prop
  probability : ∀ V, member V → ∀ v, IsProbabilityMeasure (V.post v)
  tower : ∀ V U, member V → member U → V.info ≤ U.info →
    ∀ᵐ v ∂μ, Mixes (V.post v) (V.post v) U.post

namespace PosteriorFamily

theorem step (F : PosteriorFamily μ) {V U : PublicView μ}
    (hv : F.member V) (hu : F.member U) (hle : V.info ≤ U.info) :
    PosteriorStep V U := ⟨hle, F.tower V U hv hu hle⟩

end PosteriorFamily

/-- The public protocol and conditional laws of the original play.
The two messages use real codes. The four observations in a round are
specified by the information they generate. In particular no independence,
ordering, forecast, or incentive restriction is in this structure.
Stopped histories are padded. The time field can have a default value
on the null event of perpetual play. -/
structure PublicTalk (μ : Measure Ω) (T : Ω → ℝ) where
  family : PosteriorFamily μ
  full : ℕ → PublicView μ
  half : ℕ → PublicView μ
  known : ℕ → PublicView μ
  sent : ℕ → PublicView μ
  fullLaw : ∀ n, family.member (full n)
  halfLaw : ∀ n, family.member (half n)
  knownLaw : ∀ n, family.member (known n)
  sentLaw : ∀ n, family.member (sent n)
  code : ℕ → Ω → ℝ
  speak : ℕ → Ω → ℝ
  answer : ℕ → Ω → ℝ
  initial : (full 0).info = ⊥
  root : ∀ᵐ v ∂μ, (full 0).post v = μ
  transcript : ∀ n, (full n).info = stateInfo (code n)
  opening : ∀ n, (known n).info = (full n).info ⊔ stateInfo T
  first : ∀ n, (half n).info = (full n).info ⊔ stateInfo (speak n)
  proposed : ∀ n, (sent n).info = (half n).info ⊔ stateInfo T
  both : ∀ n, (full (n + 1)).info = (half n).info ⊔ stateInfo (answer n)
  stopped : ℕ → Set Ω
  publicStop : ∀ n, MeasurableSet[(full n).info] (stopped n)
  increasing : Monotone stopped
  time : Ω → ℕ
  time_visible : Measurable[⨆ n : ℕ, (full n).info] time
  terminates : ∀ᵐ v ∂μ, v ∈ stopped (time v)

namespace PublicTalk

variable (D : PublicTalk μ T)

theorem code_visible (n : ℕ) : Measurable[(D.full n).info] (D.code n) := by
  rw [D.transcript]
  exact state_visible _

theorem full_known (n : ℕ) : (D.full n).info ≤ (D.known n).info := by
  rw [D.opening]
  exact le_sup_left

theorem type_known (n : ℕ) : stateInfo T ≤ (D.known n).info := by
  rw [D.opening]
  exact le_sup_right

theorem full_half (n : ℕ) : (D.full n).info ≤ (D.half n).info := by
  rw [D.first]
  exact le_sup_left

theorem half_sent (n : ℕ) : (D.half n).info ≤ (D.sent n).info := by
  rw [D.proposed]
  exact le_sup_left

theorem half_full (n : ℕ) : (D.half n).info ≤ (D.full (n + 1)).info := by
  rw [D.both]
  exact le_sup_left

theorem known_sent (n : ℕ) : (D.known n).info ≤ (D.sent n).info := by
  rw [D.opening, D.proposed]
  exact sup_le_sup (D.full_half n) le_rfl

theorem sent_next (n : ℕ) : (D.sent n).info ≤ (D.known (n + 1)).info := by
  rw [D.proposed, D.opening]
  exact sup_le_sup (D.half_full n) le_rfl

theorem known_monotone : Monotone (fun n => (D.known n).info) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (D.known_sent n).trans (D.sent_next n)

theorem answer_visible (n : ℕ) : Measurable[(D.full (n + 1)).info] (D.answer n) := by
  have hi : stateInfo (D.answer n) ≤ (D.full (n + 1)).info := by
    rw [D.both]
    exact le_sup_right
  exact (state_visible _).mono hi le_rfl

theorem answer_measurable (n : ℕ) : Measurable (D.answer n) :=
  (D.answer_visible n).mono (D.full (n + 1)).sub le_rfl

/-- A posterior given the opening transcript and the state is constant
on the fibers of those two observations. This follows from measurability
of the kernel, including when a fiber is null. -/
theorem known_uses (n : ℕ) (v w : Ω)
    (hc : D.code n v = D.code n w) (ht : T v = T w) :
    (D.known n).post v = (D.known n).post w := by
  have hi : (D.known n).info ≤ pairInfo w v := by
    rw [D.opening, D.transcript]
    exact sup_le (stateInfo_pair hc) (stateInfo_pair ht)
  apply Measure.ext
  intro E he
  let f := fun u => (D.known n).post u E
  have hf : Measurable[(D.known n).info] f := (D.known n).kernel E he
  have hiff : v ∈ f ⁻¹' {f w} ↔ w ∈ f ⁻¹' {f w} :=
    hi _ (hf (measurableSet_singleton (f w)))
  exact hiff.mpr rfl

/-- The behavioral reply law at an opening transcript. Its definition
uses the public posterior only. -/
def reply (n : ℕ) (v : Ω) : Measure ℝ :=
  Measure.map (D.answer n) ((D.full n).post v)

theorem reply_apply (n : ℕ) (v : Ω) {B : Set ℝ} (hb : MeasurableSet B) :
    D.reply n v B = (D.full n).post v (D.answer n ⁻¹' B) := by
  exact Measure.map_apply (D.answer_measurable n) hb

theorem reply_prob (n : ℕ) (v : Ω) : IsProbabilityMeasure (D.reply n v) := by
  letI : IsProbabilityMeasure ((D.full n).post v) :=
    D.family.probability _ (D.fullLaw n) v
  constructor
  rw [D.reply_apply n v MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem reply_visible (n : ℕ) (B : Set ℝ) (hb : MeasurableSet B) :
    Measurable[(D.full n).info] (fun v => D.reply n v B) := by
  have he : (fun v => D.reply n v B) =
      (fun v => (D.full n).post v (D.answer n ⁻¹' B)) :=
    funext (fun v => D.reply_apply n v hb)
  rw [he]
  exact (D.full n).kernel _ (D.answer_measurable n hb)

/-- A simultaneous behavioral reply has the same law if we additionally
condition on the state and the sender's current message. This is a
restriction on the distribution of the reply, not a restriction on the
posterior state distribution after its observation. -/
def Simultaneous : Prop :=
  ∀ n, ∀ᵐ v ∂μ, ∀ B : Set ℝ, MeasurableSet B →
    eventProb (D.sent n).post (D.answer n ⁻¹' B) v =
      eventProb (D.full n).post (D.answer n ⁻¹' B) v

theorem response (hs : D.Simultaneous) (n : ℕ) :
    ∀ᵐ v ∂μ, ∀ B : Set ℝ, MeasurableSet B →
      eventProb (D.sent n).post (D.answer n ⁻¹' B) v = (D.reply n v B).toReal := by
  filter_upwards [hs n] with v hv
  intro B hb
  rw [D.reply_apply n v hb]
  exact hv B hb

variable [IsProbabilityMeasure μ]

/-- The state posterior is invariant under the receiver reveal. This
uses the behavioral reply law, the generated information fields and
the regular conditional probability identities. -/
theorem receiver_reveal (hs : D.Simultaneous) (n : ℕ) :
    ReceiverReveal (stateInfo T) (D.half n) (D.full (n + 1)) := by
  have hh : (D.half n).info = stateInfo (D.code n) ⊔ stateInfo (D.speak n) := by
    rw [D.first, D.transcript]
  have hq : ∀ B : Set ℝ, MeasurableSet B →
      Measurable[stateInfo (D.code n)] (fun v => D.reply n v B) := by
    rw [← D.transcript]
    exact D.reply_visible n
  exact reveal_of_simultaneous hh (D.proposed n) (D.both n) (D.transcript (n + 1))
    (D.family.step (D.halfLaw n) (D.sentLaw n) (D.half_sent n))
    (D.family.step (D.halfLaw n) (D.fullLaw (n + 1)) (D.half_full n))
    (D.reply n) hq (D.response hs n)

/-- Construct the round data used in the cutoff argument from the
protocol. In particular its receiver independence field is a theorem. -/
def rounds (hs : D.Simultaneous) : RoundData μ T where
  full := D.full
  half := D.half
  known := D.known
  sent := D.sent
  code := D.code
  observed := D.code_visible
  uses := D.known_uses
  root := D.root
  withType := D.full_known
  seesType := fun n => (state_visible T).mono (D.type_known n) le_rfl
  remembers := D.known_sent
  sender := fun n => D.family.step (D.fullLaw n) (D.halfLaw n) (D.full_half n)
  receiver := D.receiver_reveal hs
  halfSent := fun n => D.family.step (D.halfLaw n) (D.sentLaw n) (D.half_sent n)
  halfNext := fun n => D.family.step (D.halfLaw n) (D.knownLaw (n + 1))
    ((D.half_full n).trans (D.full_known (n + 1)))
  stopped := D.stopped
  publicStop := D.publicStop
  increasing := D.increasing
  time := D.time
  terminates := D.terminates

/-- The message tests use the observed sender message and the receiver
kernel computed from the opening public posterior. -/
def policies (hs : D.Simultaneous) : Messages (D.rounds hs) where
  speak := D.speak
  answer := D.answer
  empty := D.initial
  transcript := D.transcript
  opening := D.opening
  first := D.first
  proposed := D.proposed
  both := D.both
  reply := D.reply
  reply_prob := D.reply_prob
  simultaneous := D.reply_visible
  versions := fun n => D.family.probability _ (D.knownLaw n)

theorem policies_bayesian (hs : D.Simultaneous) : (D.policies hs).Bayesian := by
  constructor
  · intro k n hkn
    exact D.family.tower _ _ (D.knownLaw k) (D.knownLaw n) (D.known_monotone hkn)
  · intro k n hkn
    exact D.family.tower _ _ (D.knownLaw k) (D.sentLaw n)
      ((D.known_monotone hkn).trans (D.known_sent n))
  · exact D.response hs

/-- Comparison for the public protocol in behavioral form. All the
posterior restrictions used to build the public process beyond the
ordinary tower laws are deduced from the message distributions. -/
theorem strict_behavioral [MeasurableSingletonClass Ω]
    {b : ℝ} {G : Set Ω}
    (h : StateLaw μ T P) (hb : Bias b) (hs : D.Simultaneous)
    (hk : ∀ᵐ v ∂μ, (D.known 0).post v = P (T v))
    (hpublic : ∀ n, (D.full n).info ≤ info)
    (hact : ∀ n, Measurable[(D.full n).info] ((D.stopped n).indicator A))
    (ha : TerminalOptimal μ info T A)
    (hG : ∀ᵐ v ∂μ, v ∈ G) (hopt : (D.policies hs).SenderBest G b A) :
    b * (1 - b) / 3 < (∫ v, receiverLoss (T v) (A v) ∂μ) ∧
    b * (1 - b) / 3 + b ^ 2 < (∫ v, senderLoss b (T v) (A v) ∂μ) := by
  have ht : Measurable[info] D.time := D.time_visible.mono (iSup_le hpublic) le_rfl
  exact Messages.strict_of_policies h ha hb (D.policies_bayesian hs) hopt hG
    hk hpublic ht hact

end PublicTalk

end PublicProtocol

end FE188



namespace FE188

section PrivateEvents

variable {Ω : Type*} {L R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ ρ : Measure Ω} {D E D' E' : Set Ω}

/-- Independence of two individual events under a probability law. -/
def Factors (ρ : Measure Ω) (D E : Set Ω) : Prop :=
  (ρ (D ∩ E)).toReal = (ρ D).toReal * (ρ E).toReal

/-- Independence of the private data on the two sides. The state is
included on the sender's side. -/
def PrivateProduct {Ξ : Type*} (L R : MeasurableSpace Ξ)
    [base : MeasurableSpace Ξ] (ρ : Measure Ξ) : Prop :=
  ∀ D E : Set Ξ, MeasurableSet[L] D → MeasurableSet[R] E → Factors ρ D E

/-- Countably many events determining the restriction of finite measures
to an information field. This is a property of the information field
alone, independent of the equilibrium law and of any particular signal. -/
structure EventTests {Ξ : Type*} (small : MeasurableSpace Ξ)
    [base : MeasurableSpace Ξ] where
  sub : small ≤ base
  cell : ℕ → Set Ξ
  seen : ∀ n, MeasurableSet[small] (cell n)
  determines : ∀ ρ σ : Measure Ξ, IsFiniteMeasure ρ → IsFiniteMeasure σ →
    (∀ n, ρ (cell n) = σ (cell n)) →
    ∀ E : Set Ξ, MeasurableSet[small] E → ρ E = σ E

theorem Factors.swap (h : Factors ρ D E) : Factors ρ E D := by
  unfold Factors at h ⊢
  rw [Set.inter_comm, mul_comm]
  exact h

theorem Factors.congr (h : Factors ρ D E)
    (hd : ∀ᵐ v ∂ρ, v ∈ D' ↔ v ∈ D)
    (he : ∀ᵐ v ∂ρ, v ∈ E' ↔ v ∈ E) : Factors ρ D' E' := by
  have mass {A B : Set Ω} (hh : ∀ᵐ v ∂ρ, v ∈ A ↔ v ∈ B) : ρ A = ρ B := by
    apply measure_congr
    apply ae_iff.mpr
    refine measure_mono_null ?_ (ae_iff.mp hh)
    intro v hv hw
    exact hv hw
  have hi : ∀ᵐ v ∂ρ, v ∈ D' ∩ E' ↔ v ∈ D ∩ E := by
    filter_upwards [hd, he] with v hv hw
    exact and_congr hv hw
  unfold Factors
  rw [mass hi, mass hd, mass he]
  exact h

theorem PrivateProduct.symm (h : PrivateProduct L R ρ) : PrivateProduct R L ρ := by
  intro D E hd he
  exact (h E D he hd).swap

/-- Changing either event on a posterior null set preserves independence. -/
theorem PrivateProduct.completed (h : PrivateProduct L R ρ) :
    PrivateProduct (lawInfo ρ L) (lawInfo ρ R) ρ := by
  intro D E hd he
  obtain ⟨D', hd', hD⟩ := hd
  obtain ⟨E', he', hE⟩ := he
  exact (h D' E' hd' he').congr hD hE

/-- To extend a factorization from a determining family, compare the
restriction to E with the original law scaled by the probability of E. -/
theorem EventTests.extend_factor (a : EventTests L) [IsProbabilityMeasure ρ]
    (h : ∀ n, Factors ρ (a.cell n) E) :
    ∀ D : Set Ω, MeasurableSet[L] D → Factors ρ D E := by
  have hfin : IsFiniteMeasure (ρ E • ρ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact measure_lt_top _ _
  have hc : ∀ n, (ρ.restrict E) (a.cell n) = (ρ E • ρ) (a.cell n) := by
    intro n
    rw [Measure.restrict_apply (a.sub _ (a.seen n)), Measure.smul_apply,
      smul_eq_mul, mul_comm]
    have hn := h n
    unfold Factors at hn
    rw [← ENNReal.toReal_mul] at hn
    have he := congrArg ENNReal.ofReal hn
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top _ _)
        (measure_ne_top _ _))] at he
    exact he
  intro D hd
  have hD := a.determines (ρ.restrict E) (ρ E • ρ) inferInstance hfin hc D hd
  rw [Measure.restrict_apply (a.sub _ hd), Measure.smul_apply, smul_eq_mul] at hD
  unfold Factors
  rw [hD, ENNReal.toReal_mul, mul_comm]

/-- A common exceptional set for all pairs of private events. This
avoids taking an uncountable intersection of probability-one sets. -/
theorem private_product_ae (a : EventTests L) (b : EventTests R)
    {V : PublicView μ}
    (h : ∀ D E : Set Ω, MeasurableSet[L] D → MeasurableSet[R] E →
      ∀ᵐ v ∂μ, Factors (V.post v) D E) :
    ∀ᵐ v ∂μ, PrivateProduct L R (V.post v) := by
  have hall : ∀ᵐ v ∂μ, ∀ i j : ℕ, Factors (V.post v) (a.cell i) (b.cell j) :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j =>
      h _ _ (a.seen i) (b.seen j)))
  filter_upwards [hall, V.mix.prob] with v hv hp
  letI : IsProbabilityMeasure (V.post v) := hp
  intro D E hd he
  apply a.extend_factor _ D hd
  intro i
  exact (b.extend_factor (E := a.cell i) (fun j => (hv i j).swap) E he).swap

/-- A joint event indicator, written in the form used by the message
transition tests. -/
theorem joint_indicator (D E : Set Ω) :
    E.indicator (eventValue D) = eventValue (D ∩ E) := by
  classical
  funext v
  by_cases hd : v ∈ D <;> by_cases he : v ∈ E <;> simp [eventValue, hd, he]

end PrivateEvents

section PrivateConditioning

variable {Ω : Type*} {L R J : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ ρ : Measure Ω} {V H U : PublicView μ} {D E : Set Ω}

namespace ConditionalOn

variable [IsProbabilityMeasure ρ]

/-- The conditional probability of an event integrates on any observed
cell to the probability of the intersection. -/
theorem probability_cell (h : ConditionalOn V ρ)
    {B : Set Ω} (hb : MeasurableSet[V.info] B) (he : MeasurableSet E) :
    (∫ w, eventProb V.post E w * eventValue B w ∂ρ) = (ρ (B ∩ E)).toReal := by
  have ht := h.direct_predicts he B hb
  rw [PathLottery.direct_expect, PathLottery.direct_expect, joint_indicator,
    integral_eventValue ((V.sub _ hb).inter he)] at ht
  exact ht.symm

/-- Observing information independent of E does not change its chance. -/
theorem fixed_by_factorization (h : ConditionalOn V ρ) (he : MeasurableSet E)
    (hf : ∀ B : Set Ω, MeasurableSet[V.info] B → Factors ρ B E) :
    ∀ᵐ w ∂ρ, eventProb V.post E w = (ρ E).toReal := by
  apply h.fixed_chance he
  intro B hb
  rw [joint_indicator, integral_eventValue ((V.sub _ hb).inter he), mul_comm]
  exact hf B hb

/-- If the probability of E factors out of every observed cell further
intersected with D, then the posterior joint probability is the posterior
probability of D times the original probability of E. -/
theorem factor_chance (h : ConditionalOn V ρ) (hd : MeasurableSet D)
    (he : MeasurableSet E)
    (hf : ∀ B : Set Ω, MeasurableSet[V.info] B → Factors ρ (B ∩ D) E) :
    ∀ᵐ w ∂ρ, eventProb V.post (D ∩ E) w = eventProb V.post D w * (ρ E).toReal := by
  classical
  let P := eventProb V.post (D ∩ E)
  let Q := eventProb V.post D
  let p := (ρ E).toReal
  have hP : UnitRV ρ P := h.view.prob_unit (hd.inter he)
  have hQ : UnitRV ρ Q := h.view.prob_unit hd
  have hvP : Measurable[V.info] P := V.visible_prob (hd.inter he)
  have hvQ : Measurable[V.info] (fun w => Q w * p) :=
    (V.visible_prob hd).mul measurable_const
  change P =ᵐ[ρ] (fun w => Q w * p)
  apply visible_integrals_eq hvP hvQ
  intro B hb
  have hB := eventValue_unit ρ (V.sub _ hb)
  have e : (fun w => Q w * p * eventValue B w) =
      (fun w => Q w * eventValue B w * p) := by
    funext w
    exact mul_right_comm _ _ _
  rw [← product_eventValue B P, ← product_eventValue B (fun w => Q w * p), e]
  refine ⟨(hP.mul hB).integrable, (hQ.mul hB).integrable.mul_const _, ?_⟩
  rw [integral_mul_const]
  dsimp only [P, Q, p]
  rw [h.probability_cell hb (hd.inter he), h.probability_cell hb hd,
    ← Set.inter_assoc]
  exact hf B hb

/-- Conditioning on a disclosure from one side preserves factorization
for each pair of private events. The disclosure may have a continuous
law. The hypothesis about the disclosure is relative to the current
posterior and accommodates the already fixed public history. -/
theorem factor_after (h : ConditionalOn V ρ)
    (hl : L ≤ mΩ) (hr : R ≤ mΩ) (hi : V.info ≤ lawInfo ρ L)
    (hp : PrivateProduct L R ρ) (hd : MeasurableSet[L] D)
    (he : MeasurableSet[R] E) : ∀ᵐ w ∂ρ, Factors (V.post w) D E := by
  have hd' := (le_lawInfo ρ L) _ hd
  have he' := (le_lawInfo ρ R) _ he
  have hfixed := h.fixed_by_factorization (hr _ he)
    (fun B hb => hp.completed B E (hi _ hb) he')
  have hjoint := h.factor_chance (hl _ hd) (hr _ he)
    (fun B hb => hp.completed (B ∩ D) E ((hi _ hb).inter hd') he')
  filter_upwards [hfixed, hjoint] with w hw hw'
  unfold eventProb at hw hw'
  unfold Factors
  rw [hw]
  exact hw'

end ConditionalOn

namespace PublicView

variable [IsProbabilityMeasure μ]

/-- In the posterior at H, the information disclosed by U has a version
using just the private data of the disclosing party. -/
theorem side_information (hc : H.Coded) (hs : U.info ≤ H.info ⊔ L) :
    ∀ᵐ v ∂μ, U.info ≤ lawInfo (H.post v) L := by
  filter_upwards [hc.fiber] with v hv
  exact hs.trans (sup_le (frozen_le_lawInfo hv _) (le_lawInfo _ _))

/-- One unilateral public disclosure preserves conditional independence
of the two private data sets. The proof first conditions on the opening
history, and then passes back to the original law for fixed events.
Only the countable determining families are used simultaneously. -/
theorem private_step (a : EventTests L) (b : EventTests R)
    (hc : H.Coded) (uc : U.Coded) (step : PosteriorStep H U)
    (hside : U.info ≤ H.info ⊔ L)
    (hprod : ∀ᵐ v ∂μ, PrivateProduct L R (H.post v)) :
    ∀ᵐ v ∂μ, PrivateProduct L R (U.post v) := by
  apply private_product_ae a b
  intro D E hd he
  have hd' := a.sub _ hd
  have he' := b.sub _ he
  apply H.mix.from_components
  · have hf (B : Set Ω) (hb : MeasurableSet B) : Measurable (eventProb U.post B) :=
      (U.visible_prob hb).mono U.sub le_rfl
    exact measurableSet_eq_fun (hf _ (hd'.inter he')) ((hf _ hd').mul (hf _ he'))
  · filter_upwards [H.mix.prob, hprod, uc.localize H.mix step.tower,
      side_information hc hside] with v hp hsplit hu hi
    letI : IsProbabilityMeasure (H.post v) := hp
    exact hu.factor_after a.sub b.sub hi hsplit hd he

/-- A disclosure from the first side does not change the probability of
an event of the other side and the opening transcript. -/
theorem other_chance (hc : H.Coded) (uc : U.Coded) (step : PosteriorStep H U)
    (hside : U.info ≤ H.info ⊔ L) (hr : R ≤ mΩ)
    (hprod : ∀ᵐ v ∂μ, PrivateProduct L R (H.post v))
    (he : MeasurableSet[H.info ⊔ R] E) :
    ∀ᵐ v ∂μ, eventProb U.post E v = eventProb H.post E v := by
  have he' : MeasurableSet E := (sup_le H.sub hr) _ he
  apply H.mix.from_components
  · exact measurableSet_eq_fun ((U.visible_prob he').mono U.sub le_rfl)
      ((H.visible_prob he').mono H.sub le_rfl)
  · filter_upwards [H.mix.prob, hprod, uc.localize H.mix step.tower,
      side_information hc hside, hc.fiber, H.fixes _ (H.visible_prob he')]
      with v hp hsplit hu hi hf hfix
    letI : IsProbabilityMeasure (H.post v) := hp
    have hr' : H.info ⊔ R ≤ lawInfo (H.post v) R :=
      sup_le (frozen_le_lawInfo hf _) (le_lawInfo _ _)
    have hconst := hu.fixed_by_factorization he'
      (fun B hb => hsplit.completed B E (hi _ hb) (hr' _ he))
    filter_upwards [hconst, hfix] with w hw hw'
    exact hw.trans hw'.symm

/-- Equality of conditional probabilities holds on a common set for
all events in a countably tested signal field. -/
theorem other_law (a : @EventTests Ω J mΩ)
    (hc : H.Coded) (uc : U.Coded) (step : PosteriorStep H U)
    (hside : U.info ≤ H.info ⊔ L) (hr : R ≤ mΩ)
    (hprod : ∀ᵐ v ∂μ, PrivateProduct L R (H.post v))
    (hj : J ≤ H.info ⊔ R) :
    ∀ᵐ v ∂μ, ∀ B : Set Ω, MeasurableSet[J] B →
      eventProb U.post B v = eventProb H.post B v := by
  have hall : ∀ᵐ v ∂μ, ∀ n : ℕ,
      eventProb U.post (a.cell n) v = eventProb H.post (a.cell n) v :=
    ae_all_iff.mpr (fun n => other_chance hc uc step hside hr hprod (hj _ (a.seen n)))
  filter_upwards [hall, U.mix.prob, H.mix.prob] with v hv hu hh
  letI : IsProbabilityMeasure (U.post v) := hu
  letI : IsProbabilityMeasure (H.post v) := hh
  have he : ∀ n, U.post v (a.cell n) = H.post v (a.cell n) := by
    intro n
    have h := congrArg ENNReal.ofReal (hv n)
    unfold eventProb at h
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    exact h
  intro B hb
  exact congrArg ENNReal.toReal (a.determines _ _ inferInstance inferInstance he B hb)

end PublicView

end PrivateConditioning

section IndependentPrivatePlay

variable {Ω : Type*} {L R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {T : Ω → ℝ} {D : PublicTalk μ T}

/-- All randomization can be drawn in advance on private tapes. The
sender's data include the state. Both messages may use their own entire
private tape and the opening public transcript. There is no restriction
on memory within a tape and no independence assumption after the root. -/
structure PrivateCoins {Ξ : Type*} (L R : MeasurableSpace Ξ)
    [base : MeasurableSpace Ξ] {ρ : Measure Ξ} {X : Ξ → ℝ}
    (D : PublicTalk ρ X) where
  sender : EventTests L
  receiver : EventTests R
  state : stateInfo X ≤ L
  independent : PrivateProduct L R ρ
  speaks : ∀ n, Measurable[(D.full n).info ⊔ L] (D.speak n)
  replies : ∀ n, Measurable[(D.full n).info ⊔ R] (D.answer n)

theorem stateInfo_le_of_measurable {X : Ω → ℝ} (hx : Measurable[L] X) :
    stateInfo X ≤ L := by
  intro E he
  change ∃ B : Set ℝ, MeasurableSet B ∧ X ⁻¹' B = E at he
  obtain ⟨B, hb, rfl⟩ := he
  exact hx hb

namespace PublicTalk

variable (D : PublicTalk μ T)

theorem full_coded (n : ℕ) : (D.full n).Coded := by
  apply PublicView.coded_three _ (D.code n) (D.code n) (D.code n)
  rw [D.transcript, sup_idem, sup_idem]

theorem half_coded (n : ℕ) : (D.half n).Coded := by
  apply PublicView.coded_three _ (D.code n) (D.code n) (D.speak n)
  rw [D.first, D.transcript, sup_idem]

theorem sent_coded (n : ℕ) : (D.sent n).Coded := by
  apply PublicView.coded_three _ (D.code n) (D.speak n) T
  rw [D.proposed, D.first, D.transcript]

end PublicTalk

namespace PrivateCoins

variable (C : PrivateCoins L R D)

include C

theorem first_side (n : ℕ) : (D.half n).info ≤ (D.full n).info ⊔ L := by
  rw [D.first]
  exact sup_le le_sup_left (stateInfo_le_of_measurable (C.speaks n))

theorem sent_side (n : ℕ) : (D.sent n).info ≤ (D.full n).info ⊔ L := by
  rw [D.proposed]
  exact sup_le (C.first_side n) (C.state.trans le_sup_right)

theorem second_side (n : ℕ) : (D.full (n + 1)).info ≤ (D.half n).info ⊔ R := by
  rw [D.both]
  have h := (stateInfo_le_of_measurable (C.replies n)).trans
    (sup_le_sup (D.full_half n) (le_refl R))
  exact sup_le le_sup_left h

variable [IsProbabilityMeasure μ]

/-- Conditional product structure at every finite history follows by
induction from independent private data and the two message rules.
Revealing the first coordinate for conditioning gives no opportunity
to respond within the round. -/
theorem product_at (n : ℕ) :
    ∀ᵐ v ∂μ, PrivateProduct L R ((D.full n).post v) := by
  induction n with
  | zero =>
    filter_upwards [D.root] with v hv
    rw [hv]
    exact C.independent
  | succ n ih =>
    have hs := PublicView.private_step C.sender C.receiver
      (D.full_coded n) (D.half_coded n)
      (D.family.step (D.fullLaw n) (D.halfLaw n) (D.full_half n))
      (C.first_side n) ih
    have hr := PublicView.private_step C.receiver C.sender
      (D.half_coded n) (D.full_coded (n + 1))
      (D.family.step (D.halfLaw n) (D.fullLaw (n + 1)) (D.half_full n))
      (C.second_side n) (hs.mono (fun _ hv => hv.symm))
    exact hr.mono (fun _ hv => hv.symm)

/-- Derive the behavioral reply law from the independent private tapes.
The supplied tests describe only the measurable space of each real
reply, with no probabilities or incentives specified. -/
theorem simultaneous (tests : ∀ n, EventTests (stateInfo (D.answer n))) :
    D.Simultaneous := by
  intro n
  have step := D.family.step (D.fullLaw n) (D.sentLaw n)
    ((D.full_half n).trans (D.half_sent n))
  have h := PublicView.other_law (tests n) (D.full_coded n) (D.sent_coded n)
    step (C.sent_side n) C.receiver.sub (C.product_at n)
    (stateInfo_le_of_measurable (C.replies n))
  filter_upwards [h] with v hv
  intro B hb
  exact hv _ ⟨B, hb, rfl⟩

end PrivateCoins

end IndependentPrivatePlay

end FE188



namespace FE188

section PrivateMeans

variable {Ω : Type*} {L R info : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {H U : PublicView μ} {X T A Y : Ω → ℝ}

/-- Equality of all finite binary approximations identifies a bounded
conditional expectation, without any assumptions on conditional atoms. -/
theorem avg_eq_of_digits {K K' : Ω → Measure Ω} {v : Ω}
    [IsProbabilityMeasure (K v)] [IsProbabilityMeasure (K' v)]
    (hx : UnitRV (K v) X) (hx' : UnitRV (K' v) X)
    (he : ∀ n, digitAverage K n X v = digitAverage K' n X v) :
    avg K X v = avg K' X v := by
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n, hbig⟩ := pow_unbounded_of_one_lt
    (1 / |avg K X v - avg K' X v|) (show (1 : ℝ) < 2 by norm_num)
  have h₁ := digitAverage_error (K := K) (v := v) n hx
  have h₂ := digitAverage_error (K := K') (v := v) n hx'
  rw [he n] at h₁
  have hpow : (0 : ℝ) ≤ 2 ^ n := by positivity
  have h₃ := mul_nonneg h₁.1 hpow
  have h₄ := mul_nonneg h₂.1 hpow
  have h₅ := (div_lt_iff₀ hp).mp hbig
  rcases le_total (avg K' X v) (avg K X v) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₅
    linarith only [h₁.2, h₄, h₅]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₅
    linarith only [h₂.2, h₃, h₅]

variable [IsProbabilityMeasure μ]

/-- An observation from one side leaves the conditional expectation of
any bounded variable of the opposite side and opening history unchanged.
Binary approximations reduce the assertion to event factorization. -/
theorem PublicView.other_mean (hc : H.Coded) (uc : U.Coded)
    (step : PosteriorStep H U) (hside : U.info ≤ H.info ⊔ L)
    (hr : R ≤ mΩ) (hp : ∀ᵐ v ∂μ, PrivateProduct L R (H.post v))
    (hx : Measurable[H.info ⊔ R] X) (hu : UnitRV μ X) :
    avg U.post X =ᵐ[μ] avg H.post X := by
  have hdigit : ∀ n : ℕ, ∀ Y : Ω → ℝ, Measurable[H.info ⊔ R] Y →
      ∀ᵐ v ∂μ, digitAverage U.post n Y v = digitAverage H.post n Y v := by
    intro n
    induction n with
    | zero =>
      intro Y _
      exact Filter.Eventually.of_forall (fun _ => rfl)
    | succ n ih =>
      intro Y hy
      have hd : MeasurableSet[H.info ⊔ R] (upperDigit Y) :=
        measurableSet_le measurable_const hy
      have hrest : Measurable[H.info ⊔ R] (digitRest Y) :=
        (measurable_const.mul hy).sub (measurable_const.indicator hd)
      filter_upwards [PublicView.other_chance hc uc step hside hr hp hd,
        ih _ hrest] with v hv hw
      simp only [digitAverage, hv, hw]
  have hall : ∀ᵐ v ∂μ, ∀ n, digitAverage U.post n X v = digitAverage H.post n X v :=
    ae_all_iff.mpr (fun n => hdigit n X hx)
  filter_upwards [U.mix.prob, H.mix.prob, U.mix.unit_components hu,
    H.mix.unit_components hu, hall] with v h₁ h₂ h₃ h₄ h₅
  letI : IsProbabilityMeasure (U.post v) := h₁
  letI : IsProbabilityMeasure (H.post v) := h₂
  exact avg_eq_of_digits (K := U.post) (K' := H.post) (v := v) h₃ h₄ h₅

/-- Orthogonality of the receiver's error to any bounded observable
variable, written as equality of the two product integrals. -/
theorem TerminalOptimal.product (ha : TerminalOptimal μ info T A)
    (ht : UnitRV μ T) (hy : Measurable[info] Y) (hu : UnitRV μ Y) :
    (∫ v, A v * Y v ∂μ) = ∫ v, T v * Y v ∂μ := by
  have he := (ha.test ht hy hu).2
  simp only [sub_mul] at he
  rw [integral_sub ((ha.unit ht).mul hu).integrable (ht.mul hu).integrable] at he
  exact sub_eq_zero.mp he

/-- On a stopped event, suppose that conditioning further on the state
leaves the conditional mean of the receiver's action unchanged. Optimality
then forces the action itself to equal its public conditional mean there.
The original action is allowed to use private data. -/
theorem TerminalOptimal.public_cell (ha : TerminalOptimal μ info T A)
    (ht : UnitRV μ T) (hpub : H.info ≤ info) (hsub : H.info ≤ U.info)
    (hstate : Measurable[U.info] T) {S : Set Ω} (hs : MeasurableSet[H.info] S)
    (hmean : avg U.post (S.indicator A) =ᵐ[μ] avg H.post (S.indicator A)) :
    ∃ M : Ω → ℝ, Measurable[H.info] M ∧ M =ᵐ[μ] S.indicator A := by
  classical
  let F := S.indicator A
  let M := H.readout F
  have hF : UnitRV μ F := (ha.unit ht).indicator (H.sub _ hs)
  have hf : Measurable[info] F := ha.observed.indicator (hpub _ hs)
  have hH : Forecast H F M := H.readout_forecast hF
  have hU : Forecast U F M :=
    ⟨hH.visible.mono hsub le_rfl, hmean.trans hH.mean⟩
  have hM := hH.unit hF
  have hm : Measurable[info] M := hH.visible.mono hpub le_rfl
  have hzero : Measurable[H.info] (Sᶜ.indicator F) := by
    have he : Sᶜ.indicator F = (fun _ => (0 : ℝ)) := by
      funext v
      by_cases hv : v ∈ S <;> simp [F, hv]
    rw [he]
    exact measurable_const
  have hoff := hH.on_stop hs.compl hzero
  have h₁ := ha.product ht hf hF
  have h₂ := ha.product ht hm hM
  have h₃ := hU.cross hF hstate ht
  have h₄ := hH.cross hF hH.visible hM
  have e₁ : (fun v => A v * F v) = (fun v => F v * F v) := by
    funext v
    by_cases hv : v ∈ S <;> simp [F, hv]
  have e₂ : (fun v => A v * M v) =ᵐ[μ] (fun v => M v * F v) := by
    filter_upwards [hoff] with v hvo
    by_cases hv : v ∈ S
    · simp [F, hv, mul_comm]
    · have hz : M v = 0 := by simpa [F, hv] using hvo hv
      simp [hz]
  rw [e₁] at h₁
  rw [integral_congr_ae e₂] at h₂
  have i₁ := (hF.mul hF).integrable
  have i₂ := (hM.mul hF).integrable
  have i₃ := (hM.mul hM).integrable
  have i₄ : Integrable (fun v => F v * F v - M v * F v) μ := i₁.sub i₂
  have i₅ : Integrable (fun v => M v * F v - M v * M v) μ := i₂.sub i₃
  let Z : Ω → ℝ := fun v =>
    (F v * F v - M v * F v) - (M v * F v - M v * M v)
  have iZ : Integrable Z μ := i₄.sub i₅
  have hZ : (∫ v, Z v ∂μ) = 0 := by
    dsimp only [Z]
    rw [integral_sub i₄ i₅, integral_sub i₁ i₂, integral_sub i₂ i₃]
    linarith only [h₁, h₂, h₃, h₄]
  have hsq (v : Ω) : Z v = (M v - F v) ^ 2 := by
    dsimp only [Z]
    ring
  have hnn : ∀ᵐ v ∂μ, 0 ≤ Z v :=
    Filter.Eventually.of_forall (fun v => (hsq v).symm ▸ sq_nonneg (M v - F v))
  refine ⟨M, hH.visible, ?_⟩
  filter_upwards [vanish_of_sign iZ hZ (Or.inl hnn)] with v hv
  change M v = F v
  by_contra hn
  rw [hsq v] at hv
  exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)).ne' hv

end PrivateMeans

section PrivateTerminalActions

variable {Ω : Type*} {L R info : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {T A : Ω → ℝ} {D : PublicTalk μ T}

namespace PublicTalk

variable (D : PublicTalk μ T)

theorem known_coded (n : ℕ) : (D.known n).Coded := by
  apply PublicView.coded_three _ (D.code n) (D.code n) T
  rw [D.opening, D.transcript, sup_idem]

theorem full_monotone : Monotone (fun n => (D.full n).info) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (D.full_half n).trans (D.half_full n)

/-- Glue public versions on the stopped events at the first stopping
round. The construction is defined even for a path that never stops.
It gives exact measurability at each date, despite the almost-everywhere
nature of the supplied versions. -/
theorem glue_stopped (hpublic : ∀ n, (D.full n).info ≤ info)
    (hcell : ∀ n, ∃ X : Ω → ℝ, Measurable[(D.full n).info] X ∧
      X =ᵐ[μ] (D.stopped n).indicator A) :
    ∃ Z : Ω → ℝ, Measurable[info] Z ∧ Z =ᵐ[μ] A ∧
      ∀ n, Measurable[(D.full n).info] ((D.stopped n).indicator Z) := by
  classical
  let X : ℕ → Ω → ℝ := fun n => Classical.choose (hcell n)
  have hx (n : ℕ) : Measurable[(D.full n).info] (X n) ∧
      X n =ᵐ[μ] (D.stopped n).indicator A := Classical.choose_spec (hcell n)
  let first : ℕ → Set Ω := fun n => D.stopped n ∩
    (⋃ j : ℕ, ⋃ (_ : j < n), D.stopped j)ᶜ
  have hfirst (n : ℕ) : MeasurableSet[(D.full n).info] (first n) := by
    apply (D.publicStop n).inter
    apply MeasurableSet.compl
    apply MeasurableSet.iUnion
    intro j
    apply MeasurableSet.iUnion
    intro hj
    exact D.full_monotone hj.le _ (D.publicStop j)
  let Z : Ω → ℝ := fun v =>
    if h : ∃ n, v ∈ D.stopped n then X (Nat.find h) v else 0
  have pick {v : Ω} (h : ∃ n, v ∈ D.stopped n) :
      Z v = X (Nat.find h) v := by
    dsimp only [Z]
    rw [dif_pos h]
  have first_iff (n : ℕ) (v : Ω) (h : ∃ j, v ∈ D.stopped j) :
      v ∈ first n ↔ Nat.find h = n := by
    constructor
    · intro hv
      apply le_antisymm (Nat.find_min' h hv.1)
      apply le_of_not_gt
      intro hlt
      exact hv.2 (Set.mem_iUnion.mpr ⟨Nat.find h,
        Set.mem_iUnion.mpr ⟨hlt, Nat.find_spec h⟩⟩)
    · intro he
      subst n
      refine ⟨Nat.find_spec h, ?_⟩
      intro hv
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
      obtain ⟨hlt, hs⟩ := Set.mem_iUnion.mp hj
      exact (not_lt_of_ge (Nat.find_min' h hs)) hlt
  have hseen (n : ℕ) : Measurable[(D.full n).info] ((D.stopped n).indicator Z) := by
    intro B hb
    have he : ((D.stopped n).indicator Z) ⁻¹' B =
        ((D.stopped n)ᶜ ∩ ((fun _ : Ω => (0 : ℝ)) ⁻¹' B)) ∪
        ⋃ k : ℕ, ⋃ (_ : k ≤ n), first k ∩ (X k ⁻¹' B) := by
      ext v
      constructor
      · intro hv
        change (D.stopped n).indicator Z v ∈ B at hv
        by_cases h : v ∈ D.stopped n
        · have hex : ∃ k, v ∈ D.stopped k := ⟨n, h⟩
          rw [Set.indicator_of_mem h, pick hex] at hv
          right
          exact Set.mem_iUnion.mpr ⟨Nat.find hex, Set.mem_iUnion.mpr
            ⟨Nat.find_min' hex h, (first_iff _ _ hex).mpr rfl, hv⟩⟩
        · rw [Set.indicator_of_notMem h] at hv
          exact Or.inl ⟨h, hv⟩
      · rintro (hv | hv)
        · change (D.stopped n).indicator Z v ∈ B
          rw [Set.indicator_of_notMem (show v ∉ D.stopped n from hv.1)]
          exact hv.2
        · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
          obtain ⟨hkn, hw⟩ := Set.mem_iUnion.mp hk
          have hex : ∃ j, v ∈ D.stopped j := ⟨k, hw.1.1⟩
          have heq := (first_iff k v hex).mp hw.1
          change (D.stopped n).indicator Z v ∈ B
          rw [Set.indicator_of_mem (D.increasing hkn hw.1.1), pick hex, heq]
          exact hw.2
    rw [he]
    apply ((D.publicStop n).compl.inter (measurable_const hb)).union
    apply MeasurableSet.iUnion
    intro k
    apply MeasurableSet.iUnion
    intro hkn
    exact D.full_monotone hkn _ ((hfirst k).inter ((hx k).1 hb))
  have hglobal : Measurable[info] Z := by
    intro B hb
    let E := ⋃ n, D.stopped n
    have hm : MeasurableSet[info] E :=
      MeasurableSet.iUnion (fun n => hpublic n _ (D.publicStop n))
    have he : Z ⁻¹' B = (Eᶜ ∩ ((fun _ : Ω => (0 : ℝ)) ⁻¹' B)) ∪
        ⋃ n, D.stopped n ∩ (((D.stopped n).indicator Z) ⁻¹' B) := by
      ext v
      constructor
      · intro hv
        change Z v ∈ B at hv
        by_cases h : v ∈ E
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
          right
          apply Set.mem_iUnion.mpr
          refine ⟨n, hn, ?_⟩
          change (D.stopped n).indicator Z v ∈ B
          rw [Set.indicator_of_mem hn]
          exact hv
        · have hn : ¬ ∃ n, v ∈ D.stopped n := fun h' => h (Set.mem_iUnion.mpr h')
          simp only [Z, dif_neg hn] at hv
          exact Or.inl ⟨h, hv⟩
      · rintro (hv | hv)
        · have hn : ¬ ∃ n, v ∈ D.stopped n :=
            fun h' => hv.1 (Set.mem_iUnion.mpr h')
          change Z v ∈ B
          simp only [Z, dif_neg hn]
          exact hv.2
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
          have hh : (D.stopped n).indicator Z v ∈ B := hn.2
          rw [Set.indicator_of_mem hn.1] at hh
          exact hh
    rw [he]
    exact (hm.compl.inter (measurable_const hb)).union
      (MeasurableSet.iUnion (fun n => hpublic n _
        ((D.publicStop n).inter (hseen n hb))))
  refine ⟨Z, hglobal, ?_, hseen⟩
  have hall : ∀ᵐ v ∂μ, ∀ n, X n v = (D.stopped n).indicator A v :=
    ae_all_iff.mpr (fun n => (hx n).2)
  filter_upwards [D.terminates, hall] with v hv hw
  have hex : ∃ n, v ∈ D.stopped n := ⟨D.time v, hv⟩
  rw [pick hex, hw, Set.indicator_of_mem (Nat.find_spec hex)]

end PublicTalk

namespace PrivateCoins

variable [IsProbabilityMeasure μ] (C : PrivateCoins L R D)

include C

/-- At each stopping date, conditioning additionally on the state
leaves the mean of the private response unchanged. This is derived
from the private data and the simultaneous public conversation. -/
theorem stopped_mean_public (ht : UnitRV μ T) (ha : TerminalOptimal μ info T A)
    (hprivate : ∀ n, Measurable[(D.full n).info ⊔ R] ((D.stopped n).indicator A))
    (n : ℕ) : avg (D.known n).post ((D.stopped n).indicator A) =ᵐ[μ]
      avg (D.full n).post ((D.stopped n).indicator A) := by
  have hside : (D.known n).info ≤ (D.full n).info ⊔ L := by
    rw [D.opening]
    exact sup_le_sup le_rfl C.state
  exact PublicView.other_mean (D.full_coded n) (D.known_coded n)
    (D.family.step (D.fullLaw n) (D.knownLaw n) (D.full_known n))
    hside C.receiver.sub (C.product_at n) (hprivate n)
    ((ha.unit ht).indicator ((D.full n).sub _ (D.publicStop n)))

/-- A potentially randomized terminal response has a single public
version at all finite stopping dates. Only the equilibrium stopping
condition is needed, with no deterministic bound on the duration. -/
theorem public_action (ht : UnitRV μ T) (ha : TerminalOptimal μ info T A)
    (hpublic : ∀ n, (D.full n).info ≤ info)
    (hprivate : ∀ n, Measurable[(D.full n).info ⊔ R] ((D.stopped n).indicator A)) :
    ∃ Z : Ω → ℝ, Measurable[info] Z ∧ Z =ᵐ[μ] A ∧
      ∀ n, Measurable[(D.full n).info] ((D.stopped n).indicator Z) := by
  apply D.glue_stopped hpublic
  intro n
  exact ha.public_cell ht (hpublic n) (D.full_known n)
    ((state_visible T).mono (D.type_known n) le_rfl) (D.publicStop n)
    (C.stopped_mean_public ht ha hprivate n)

end PrivateCoins

/-- Replacing an action by an observable almost-surely equal version
preserves all terminal receiver best-response inequalities. -/
theorem TerminalOptimal.replace_action {Z : Ω → ℝ}
    (ha : TerminalOptimal μ info T A) (hz : Measurable[info] Z)
    (he : Z =ᵐ[μ] A) : TerminalOptimal μ info T Z := by
  have hc : (fun v => receiverLoss (T v) (Z v)) =ᵐ[μ]
      (fun v => receiverLoss (T v) (A v)) := by
    filter_upwards [he] with v hv
    rw [hv]
  refine ⟨ha.sub, hz, ha.finite.congr hc.symm, ?_⟩
  intro Y hy hi
  rw [integral_congr_ae hc]
  exact ha.minimizes Y hy hi

end PrivateTerminalActions

section RealObservationTests

variable {Ω : Type*} {J : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {X : Ω → ℝ}

/-- Rational half-lines generate the information of a real observation.
The argument uses sublevel sets and is valid for arbitrary domains. -/
theorem stateInfo_rational (X : Ω → ℝ) :
    stateInfo X = MeasurableSpace.generateFrom
      (Set.range (fun q : ℚ => {v | X v ≤ (q : ℝ)})) := by
  let B : ℚ → Set Ω := fun q => {v | X v ≤ (q : ℝ)}
  apply le_antisymm
  · apply stateInfo_le_of_measurable
    apply measurable_of_Iic
    intro c
    have he : X ⁻¹' Set.Iic c = ⋂ q : ℚ, ⋂ (_ : c < (q : ℝ)), B q := by
      ext v
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, B, Set.mem_ofPred_eq]
      constructor
      · intro hv q hq
        exact hv.trans hq.le
      · intro hv
        by_contra hn
        obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_of_not_ge hn)
        exact (not_lt_of_ge (hv q hq)) hq'
    rw [he]
    apply MeasurableSet.iInter
    intro q
    apply MeasurableSet.iInter
    intro _
    exact MeasurableSpace.measurableSet_generateFrom ⟨q, rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨q, rfl⟩
    exact measurableSet_le (state_visible X) measurable_const

/-- Finite measures agreeing on total mass and a generating pi-system
agree throughout the smaller information field. -/
theorem agree_on_generated {G : Set (Set Ω)}
    (hsub : J ≤ mΩ) (hgen : J = MeasurableSpace.generateFrom G)
    (hpi : IsPiSystem G) {ρ σ : Measure Ω}
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hu : ρ Set.univ = σ Set.univ) (hg : ∀ s ∈ G, ρ s = σ s)
    (E : Set Ω) (he : MeasurableSet[J] E) : ρ E = σ E := by
  induction E, he using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic s hs => exact hg s hs
  | compl s hs ih =>
    have hm : MeasurableSet[mΩ] s := hsub _ hs
    rw [measure_compl hm (measure_ne_top ρ s), measure_compl hm (measure_ne_top σ s),
      hu, ih]
  | iUnion f h₁ h₂ ih =>
    have hm : ∀ n, MeasurableSet[mΩ] (f n) := by
      intro n
      exact hsub _ (h₂ n)
    have hd : Pairwise (fun i j => Disjoint (f i) (f j)) := by
      exact h₁
    rw [measure_iUnion hd hm, measure_iUnion hd hm]
    exact tsum_congr ih

/-- Construct countable determining events for a real-valued observation.
The first cell records total mass, so the tests work for arbitrary finite
measures, including the restricted measures used in factorization. -/
theorem real_event_tests (hx : Measurable X) :
    Nonempty (EventTests (stateInfo X)) := by
  classical
  let B : ℚ → Set Ω := fun q => {v | X v ≤ (q : ℝ)}
  have hsub : stateInfo X ≤ mΩ := stateInfo_le_of_measurable hx
  have hgen : stateInfo X = MeasurableSpace.generateFrom (Set.range B) :=
    stateInfo_rational X
  have hpi : IsPiSystem (Set.range B) := by
    rintro _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ _
    rcases le_total (q : ℝ) (r : ℝ) with h | h
    · refine ⟨q, ?_⟩
      ext v
      exact ⟨fun hv => ⟨hv, le_trans hv h⟩, fun hv => hv.1⟩
    · refine ⟨r, ?_⟩
      ext v
      exact ⟨fun hv => ⟨le_trans hv h, hv⟩, fun hv => hv.2⟩
  obtain ⟨a, ha⟩ := exists_surjective_nat ℚ
  let cell : ℕ → Set Ω := fun n => Nat.casesOn n Set.univ (fun k => B (a k))
  have hcell (n : ℕ) : MeasurableSet[stateInfo X] (cell n) := by
    cases n with
    | zero => exact MeasurableSet.univ
    | succ k => exact measurableSet_le (state_visible X) measurable_const
  refine ⟨⟨hsub, cell, hcell, ?_⟩⟩
  intro ρ σ hρ hσ hall E he
  letI : IsFiniteMeasure ρ := hρ
  letI : IsFiniteMeasure σ := hσ
  have hu : ρ Set.univ = σ Set.univ := hall 0
  have hB (q : ℚ) : ρ (B q) = σ (B q) := by
    obtain ⟨k, rfl⟩ := ha q
    exact hall (k + 1)
  refine agree_on_generated hsub hgen hpi hu ?_ E he
  rintro _ ⟨q, rfl⟩
  exact hB q

end RealObservationTests

section DerivedSimultaneity

variable {Ω : Type*} {L R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → ℝ} {D : PublicTalk μ T}

/-- No additional tests of receiver messages need to be supplied. -/
theorem PrivateCoins.behavioral (C : PrivateCoins L R D) : D.Simultaneous := by
  apply C.simultaneous
  intro n
  exact Classical.choice (real_event_tests (D.answer_measurable n))

end DerivedSimultaneity

end FE188



namespace FE188

section JointEventTests

variable {Ω : Type*} {L R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω}

/-- Countably many rectangular tests determine a joint information
field. Neither independence nor a product representation of the law
is needed. -/
theorem EventTests.join (a : EventTests L) (b : EventTests R) :
    Nonempty (EventTests (L ⊔ R)) := by
  classical
  let G : Set (Set Ω) := {E | ∃ D F : Set Ω, MeasurableSet[L] D ∧
    MeasurableSet[R] F ∧ E = D ∩ F}
  have hl : L ≤ L ⊔ R := le_sup_left
  have hr : R ≤ L ⊔ R := le_sup_right
  have hsub : L ⊔ R ≤ mΩ := sup_le a.sub b.sub
  have hgen : L ⊔ R = MeasurableSpace.generateFrom G := by
    apply le_antisymm
    · apply sup_le
      · intro D hd
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨D, Set.univ, hd, @MeasurableSet.univ Ω R, (Set.inter_univ D).symm⟩
      · intro F hf
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, F, @MeasurableSet.univ Ω L, hf, (Set.univ_inter F).symm⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨D, F, hd, hf, rfl⟩
      exact (hl _ hd).inter (hr _ hf)
  have hpi : IsPiSystem G := by
    rintro _ ⟨D, F, hd, hf, rfl⟩ _ ⟨D', F', hd', hf', rfl⟩ _
    refine ⟨D ∩ D', F ∩ F', hd.inter hd', hf.inter hf', ?_⟩
    ext v
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
  obtain ⟨p, hp⟩ := exists_surjective_nat (ℕ × ℕ)
  let cells : ℕ → Set Ω := fun n => a.cell (p n).1 ∩ b.cell (p n).2
  have seen (n : ℕ) : MeasurableSet[L ⊔ R] (cells n) :=
    (hl _ (a.seen _)).inter (hr _ (b.seen _))
  refine ⟨⟨hsub, cells, seen, ?_⟩⟩
  intro ρ σ hρ hσ hall E he
  letI : IsFiniteMeasure ρ := hρ
  letI : IsFiniteMeasure σ := hσ
  have hab (i j : ℕ) : ρ (a.cell i ∩ b.cell j) = σ (a.cell i ∩ b.cell j) := by
    obtain ⟨n, hn⟩ := hp (i, j)
    simpa only [cells, hn] using hall n
  have hrow (i : ℕ) (F : Set Ω) (hf : MeasurableSet[R] F) :
      ρ (a.cell i ∩ F) = σ (a.cell i ∩ F) := by
    have hcell (j : ℕ) : ρ.restrict (a.cell i) (b.cell j) =
        σ.restrict (a.cell i) (b.cell j) := by
      rw [Measure.restrict_apply (b.sub _ (b.seen j)),
        Measure.restrict_apply (b.sub _ (b.seen j)), Set.inter_comm]
      exact hab i j
    have h := b.determines (ρ.restrict (a.cell i)) (σ.restrict (a.cell i))
      inferInstance inferInstance hcell F hf
    rw [Measure.restrict_apply (b.sub _ hf), Measure.restrict_apply (b.sub _ hf),
      Set.inter_comm F (a.cell i)] at h
    exact h
  have hrect (D F : Set Ω) (hd : MeasurableSet[L] D) (hf : MeasurableSet[R] F) :
      ρ (D ∩ F) = σ (D ∩ F) := by
    have hcell (i : ℕ) : ρ.restrict F (a.cell i) = σ.restrict F (a.cell i) := by
      rw [Measure.restrict_apply (a.sub _ (a.seen i)),
        Measure.restrict_apply (a.sub _ (a.seen i))]
      exact hrow i F hf
    have h := a.determines (ρ.restrict F) (σ.restrict F)
      inferInstance inferInstance hcell D hd
    rw [Measure.restrict_apply (a.sub _ hd), Measure.restrict_apply (a.sub _ hd)] at h
    exact h
  have hu : ρ Set.univ = σ Set.univ := by
    simpa using hrect Set.univ Set.univ (@MeasurableSet.univ Ω L)
      (@MeasurableSet.univ Ω R)
  refine agree_on_generated hsub hgen hpi hu ?_ E he
  rintro _ ⟨D, F, hd, hf, rfl⟩
  exact hrect D F hd hf

/-- The determining events also give a countable real code for a view.
Apply their determining property to the two Dirac masses. -/
theorem PublicView.coded_of_tests (V : PublicView μ) (a : EventTests V.info) :
    V.Coded := by
  classical
  let c : ℕ → Ω → ℝ := fun n => eventValue (a.cell n)
  have hm (n : ℕ) : Measurable[V.info] (c n) := measurable_const.indicator (a.seen n)
  refine ⟨c, hm, ?_⟩
  intro v w he F hf
  have hcell (n : ℕ) : Measure.dirac w (a.cell n) = Measure.dirac v (a.cell n) := by
    have hn := he n
    rw [Measure.dirac_apply' w (a.sub _ (a.seen n)),
      Measure.dirac_apply' v (a.sub _ (a.seen n))]
    by_cases hw : w ∈ a.cell n <;> by_cases hv : v ∈ a.cell n <;>
      simp [c, eventValue, hw, hv] at hn ⊢
  have hpair : V.info ≤ pairInfo v w := by
    intro E hE
    change w ∈ E ↔ v ∈ E
    have ht := a.determines (Measure.dirac w) (Measure.dirac v)
      inferInstance inferInstance hcell E hE
    rw [Measure.dirac_apply' w (a.sub _ hE), Measure.dirac_apply' v (a.sub _ hE)] at ht
    by_cases hw : w ∈ E <;> by_cases hv : v ∈ E <;> simp [hw, hv] at ht ⊢
  exact same_of_pair hpair hf

end JointEventTests

section JointSenderObservations

variable {Ω : Type*} {L R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {T : Ω → ℝ} {D : PublicTalk μ T}

namespace PublicTalk

variable (D : PublicTalk μ T)

theorem speak_visible (n : ℕ) : Measurable[(D.half n).info] (D.speak n) := by
  have h : stateInfo (D.speak n) ≤ (D.half n).info := by
    rw [D.first]
    exact le_sup_right
  exact (state_visible _).mono h le_rfl

theorem known_tests (n : ℕ) : Nonempty (EventTests (D.known n).info) := by
  have hc : Measurable (D.code n) := (D.code_visible n).mono (D.full n).sub le_rfl
  have ht : Measurable T := (state_visible T).mono
    ((D.type_known n).trans (D.known n).sub) le_rfl
  rw [D.opening, D.transcript]
  exact (Classical.choice (real_event_tests hc)).join (Classical.choice (real_event_tests ht))

theorem sent_tests (n : ℕ) : Nonempty (EventTests (D.sent n).info) := by
  have hc : Measurable (D.code n) := (D.code_visible n).mono (D.full n).sub le_rfl
  have ht : Measurable T := (state_visible T).mono
    ((D.type_known n).trans (D.known n).sub) le_rfl
  have hi : Measurable (D.speak n) := (D.speak_visible n).mono (D.half n).sub le_rfl
  have hh := (Classical.choice (real_event_tests hc)).join
    (Classical.choice (real_event_tests hi))
  rw [D.proposed, D.first, D.transcript]
  exact (Classical.choice hh).join (Classical.choice (real_event_tests ht))

end PublicTalk

/-- An auxiliary posterior for verifying sender deviations against the
actual receiver's tape. The sender does not observe this information.
It is the join of the public transcript, simulated state and receiver
private data, before the current messages. -/
structure TapeViews {Ξ : Type*} (R : MeasurableSpace Ξ)
    [base : MeasurableSpace Ξ] {ρ : Measure Ξ} {X : Ξ → ℝ}
    (D : PublicTalk ρ X) where
  joint : ℕ → PublicView ρ
  law : ∀ n, D.family.member (joint n)
  information : ∀ n, (joint n).info = (D.known n).info ⊔ R

namespace TapeViews

variable (W : TapeViews R D)

theorem known_joint (n : ℕ) : (D.known n).info ≤ (W.joint n).info := by
  rw [W.information]
  exact le_sup_left

theorem tape_joint (n : ℕ) : R ≤ (W.joint n).info := by
  rw [W.information]
  exact le_sup_right

theorem monotone : Monotone (fun n => (W.joint n).info) := by
  intro i j hij
  change (W.joint i).info ≤ (W.joint j).info
  rw [W.information, W.information]
  exact sup_le_sup (D.known_monotone hij) le_rfl

theorem sent_joint_next (n : ℕ) : (D.sent n).info ≤ (W.joint (n + 1)).info :=
  (D.sent_next n).trans (W.known_joint _)

theorem coded (b : EventTests R) (n : ℕ) : (W.joint n).Coded := by
  apply PublicView.coded_of_tests
  rw [W.information]
  exact Classical.choice ((Classical.choice (D.known_tests n)).join b)

/-- Agreement on the complete proposal information, including all
measurable rejection events, at the given opening observation. -/
def Match (n : ℕ) (v : Ω) : Prop :=
  ∀ E : Set Ω, MeasurableSet[(D.sent n).info] E →
    eventProb (W.joint n).post E v = eventProb (D.known n).post E v

end TapeViews

namespace PrivateCoins

variable [IsProbabilityMeasure μ] (C : PrivateCoins L R D)

include C

/-- The conditional law of the receiver's entire tape at an opening
history is unaffected by the sender's type. This is needed when the
sender privately simulates a different type. -/
theorem tape_at_opening (n : ℕ) :
    ∀ᵐ v ∂μ, ∀ E : Set Ω, MeasurableSet[R] E →
      eventProb (D.known n).post E v = eventProb (D.full n).post E v := by
  have hside : (D.known n).info ≤ (D.full n).info ⊔ L := by
    rw [D.opening]
    exact sup_le_sup le_rfl C.state
  exact PublicView.other_law C.receiver (D.full_coded n) (D.known_coded n)
    (D.family.step (D.fullLaw n) (D.knownLaw n) (D.full_known n))
    hside C.receiver.sub (C.product_at n) le_sup_right

/-- Revealing the state for conditioning retains the conditional
product law, even when the sender's strategy has perfect recall. -/
theorem product_known (n : ℕ) :
    ∀ᵐ v ∂μ, PrivateProduct L R ((D.known n).post v) := by
  have hside : (D.known n).info ≤ (D.full n).info ⊔ L := by
    rw [D.opening]
    exact sup_le_sup le_rfl C.state
  exact PublicView.private_step C.sender C.receiver (D.full_coded n) (D.known_coded n)
    (D.family.step (D.fullLaw n) (D.knownLaw n) (D.full_known n))
    hside (C.product_at n)

/-- Conditioning even on the receiver's full tape does not change the
sender's proposal probabilities. The common exceptional set is valid
for all events involving the proposal, state and opening transcript. -/
theorem proposal_match (W : TapeViews R D) (n : ℕ) :
    ∀ᵐ v ∂μ, W.Match n v := by
  have hs : (D.sent n).info ≤ (D.known n).info ⊔ L :=
    (C.sent_side n).trans (sup_le_sup (D.full_known n) le_rfl)
  have hside : (W.joint n).info ≤ (D.known n).info ⊔ R := (W.information n).le
  exact PublicView.other_law (Classical.choice (D.sent_tests n))
    (D.known_coded n) (W.coded C.receiver n)
    (D.family.step (D.knownLaw n) (W.law n) (W.known_joint n))
    hside C.sender.sub ((C.product_known n).mono (fun _ hv => hv.symm)) hs

end PrivateCoins

end JointSenderObservations

section RedrawWithPrivateTape

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ ρ : Measure Ω}
  {V U : PublicView μ} {X : Ω → ℝ} {D : Set Ω}
  [IsProbabilityMeasure ρ]

namespace ConditionalOn

/-- A redraw weights the original continuation by the conditional
probability of rejection, in addition to keeping the accepted plays.
The identity is proved for arbitrary bounded action variables. -/
theorem retry_formula (h : ConditionalOn V ρ) (hx : UnitRV ρ X)
    (hd : MeasurableSet D) :
    (∫ v, retry V.post D X v ∂ρ) =
      (∫ v, Dᶜ.indicator X v ∂ρ) + ∫ v, eventProb V.post D v * X v ∂ρ := by
  classical
  let M := V.readout X
  have hf : Forecast h.view X M := h.view.readout_forecast hx
  have hm : UnitRV ρ M := hf.unit hx
  have hD : UnitRV ρ (eventProb V.post D) := h.view.prob_unit hd
  have hcross := hf.cross hx (V.visible_prob hd) hD
  have hi := (hm.indicator hd).integrable
  have hpred : (∫ v, D.indicator M v ∂ρ) =
      ∫ v, eventProb V.post D v * M v ∂ρ := by
    rw [(h.mix.split _ hi).2.2]
    exact integral_congr_ae (h.view.indicator_average hf.visible hm hd)
  have he : retry V.post D X =ᵐ[ρ]
      (fun v => Dᶜ.indicator X v + D.indicator M v) := by
    filter_upwards [hf.mean] with v hv
    change avg V.post X v = M v at hv
    by_cases hw : v ∈ D <;> simp [retry, hw, hv]
  rw [integral_congr_ae he, integral_add (hx.indicator hd.compl).integrable hi,
    hpred, hcross]

/-- The redraw computed while fixing a private receiver tape has the
same action expectation as the redraw computed at the public history
and state whenever the two rejection probabilities agree. -/
theorem retry_equal (h : ConditionalOn V ρ) (h' : ConditionalOn U ρ)
    (hx : UnitRV ρ X) (hd : MeasurableSet D)
    (hp : eventProb V.post D =ᵐ[ρ] eventProb U.post D) :
    (∫ v, retry V.post D X v ∂ρ) = ∫ v, retry U.post D X v ∂ρ := by
  rw [h.retry_formula hx hd, h'.retry_formula hx hd]
  apply congrArg (fun y : ℝ => (∫ v, Dᶜ.indicator X v ∂ρ) + y)
  apply integral_congr_ae
  filter_upwards [hp] with v hv
  rw [hv]

/-- Equality for sender losses follows by comparing the two action
moments. The true type is arbitrary and need not equal the simulated
one. The rejection may not use the receiver's private tape. -/
theorem retry_sender_equal (h : ConditionalOn V ρ) (h' : ConditionalOn U ρ)
    (hx : UnitRV ρ X) (hd : MeasurableSet D)
    (hp : eventProb V.post D =ᵐ[ρ] eventProb U.post D) (b t : ℝ) :
    (∫ v, retry V.post D (fun w => senderLoss b t (X w)) v ∂ρ) =
      ∫ v, retry U.post D (fun w => senderLoss b t (X w)) v ∂ρ := by
  rw [h.mix.retry_loss hd hx b t, h'.mix.retry_loss hd hx b t,
    h.retry_equal h' hx hd hp, h.retry_equal h' hx.square hd hp]

end ConditionalOn

end RedrawWithPrivateTape

end FE188



namespace FE188

section TapeMarginals

variable {Ω : Type*} {R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ ρ σ : Measure Ω} {V : PublicView μ} {S : Set Ω}

namespace PathLottery

/-- A path lottery leaves the specified private observations distributed
according to the given initial law. The tests involve every event of
that private information field. -/
def HasMarginal (L : PathLottery Ω) (ρ : Measure Ω) (m : MeasurableSpace Ω) : Prop := by
  letI : MeasurableSpace Ω := mΩ
  exact ∀ E : Set Ω, MeasurableSet[m] E → L.expect (eventValue E) = (ρ E).toReal

theorem HasMarginal.change_law {L : PathLottery Ω} (h : L.HasMarginal ρ R)
    (he : ∀ E : Set Ω, MeasurableSet[R] E → (ρ E).toReal = (σ E).toReal) :
    L.HasMarginal σ R := by
  intro E hE
  exact (h E hE).trans (he E hE)

theorem direct_marginal [IsProbabilityMeasure ρ] (hr : R ≤ mΩ) :
    (direct ρ).HasMarginal ρ R := by
  intro E he
  rw [direct_expect, integral_eventValue (hr _ he)]

/-- An almost sure identity under the path lottery can be used inside
its two successive integrals. -/
theorem expect_congr (L : PathLottery Ω) {F G : Ω → ℝ}
    (h : L.Almost (fun v => F v = G v)) : L.expect F = L.expect G := by
  unfold expect
  apply integral_congr_ae
  unfold Almost at h
  filter_upwards [h] with v hv
  exact integral_congr_ae hv

end PathLottery

/-- A private redraw cannot change the law of any information fixed
before that draw. In particular we can hold the entire receiver tape
fixed in the auxiliary posterior used to verify the deviation. -/
theorem ConditionalOn.changed_marginal [IsProbabilityMeasure ρ]
    [MeasurableSingletonClass Ω] (h : ConditionalOn V ρ)
    (hd : MeasurableSet S) (hle : R ≤ V.info) :
    (h.changed hd).HasMarginal ρ R := by
  intro E he
  have he' := hle _ he
  have hf : Measurable[V.info] (eventValue E) := measurable_const.indicator he'
  rw [h.changed_expect hd, integral_congr_ae (h.mix.retry_fixed S (h.fixes _ hf)),
    integral_eventValue (V.sub _ he')]

end TapeMarginals

section TapePolicies

variable {Ω : Type*} {L R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ ρ : Measure Ω} {T : Ω → ℝ} {D : PublicTalk μ T}

namespace PublicTalk

variable (D : PublicTalk μ T)

/-- The sender samples a token privately from the opening conditional
law given the simulated state and public history. Only its sender
message coordinate is sent. The token law uses no receiver tape. -/
def tokenPolicy (n : ℕ) (S : Set Ω) (hs : MeasurableSet S) :
    ProposalRule (D.known n) where
  token := (D.known n).post
  probability := D.family.probability _ (D.knownLaw n)
  available := (D.known n).kernel
  reject := S
  test := hs

/-- The policy that never rejects a proposal. -/
def ordinary : ∀ n, ProposalRule (D.known n) :=
  fun n => D.tokenPolicy n ∅ MeasurableSet.empty

theorem ordinary_chance (n : ℕ) (E : Set Ω) :
    (D.ordinary n).chance E = eventProb (D.known n).post E := by
  funext v
  simp [ordinary, tokenPolicy, ProposalRule.chance, redrawProb, eventProb]

/-- Replace just the k-th sender policy by a rule that can redraw once.
The caller will supply a rejection event observable upon proposing the
sender message, before learning anything about the simultaneous reply. -/
def redrawAt (k : ℕ) (S : Set Ω) (hs : MeasurableSet S) :
    ∀ n, ProposalRule (D.known n) :=
  fun n => if n = k then D.tokenPolicy n S hs else D.ordinary n

end PublicTalk

namespace TapeViews

variable (W : TapeViews R D)

/-- The probability of each transmitted message is tested conditional
on the simulated state, preceding public messages and the receiver's
entire private tape. The proposed policy itself can use only the state
and preceding public transcript. This is the unilateral behavioral
transition constraint against a fixed receiver strategy. -/
def Follows (law : PathLottery Ω) (start : ℕ)
    (policy : ∀ n, ProposalRule (D.known n)) : Prop :=
  ∀ n, start ≤ n → ∀ B : Set ℝ, MeasurableSet B →
    law.Predicts (W.joint n) (D.speak n ⁻¹' B)
      ((policy n).chance (D.speak n ⁻¹' B))

/-- Conditional laws used in verifying a continuation. These are
properties of the original play distribution. The `agrees` field
compares the conditional message probabilities with and without the
receiver's tape. It will follow from independence of private data. -/
structure Aligned (ρ : Measure Ω) (start : ℕ) : Prop where
  joint : ∀ n, start ≤ n → ConditionalOn (W.joint n) ρ
  agrees : ∀ n, start ≤ n → ∀ᵐ v ∂ρ, W.Match n v
  later : ∀ i j, i < j → ∀ᵐ v ∂ρ,
    Mixes ((W.joint i).post v) ((W.joint i).post v) (W.joint j).post

/-- Future joint observations satisfy the tower identities under
almost every component of any disintegration. -/
theorem localized_towers {I : Type*} [MeasurableSpace I]
    {ν : Measure I} {P : I → Measure Ω} [IsProbabilityMeasure μ]
    (hm : Mixes μ ν P) :
    ∀ᵐ s ∂ν, ∀ i j : ℕ, i < j → ∀ᵐ v ∂P s,
      Mixes ((W.joint i).post v) ((W.joint i).post v) (W.joint j).post := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i < j
  · have h := D.family.tower _ _ (W.law i) (W.law j) (W.monotone hij.le)
    exact (hm.to_components h).mono (fun _ hs _ => hs)
  · exact Filter.Eventually.of_forall (fun _ h => (hij h).elim)

namespace Aligned

variable {W : TapeViews R D} {start k : ℕ} {S : Set Ω}
  [IsProbabilityMeasure ρ]

/-- The ordinary plan of an imitated type is implementable using
private proposal samples, even with the other side's tape held fixed. -/
theorem direct_follows (h : W.Aligned ρ start) :
    W.Follows (PathLottery.direct ρ) start D.ordinary := by
  intro n hn B hb
  have he : MeasurableSet[(D.sent n).info] (D.speak n ⁻¹' B) :=
    D.half_sent n _ (D.speak_visible n hb)
  rw [D.ordinary_chance]
  apply ((h.joint n hn).direct_predicts ((D.sent n).sub _ he)).congr
  exact PathLottery.direct_almost ((h.agrees n hn).mono (fun _ hv => hv _ he))

variable [MeasurableSingletonClass Ω]

/-- A single private redraw implements the correct sender policy
conditional even on the receiver's entire tape. Check earlier, current
and later transition tests separately. In the current round, both the
acceptance probability and the replacement distribution agree under
the two information fields. -/
theorem changed_follows (h : W.Aligned ρ start) (hk : start ≤ k)
    (hd : MeasurableSet[(D.sent k).info] S) :
    W.Follows ((h.joint k hk).changed ((D.sent k).sub _ hd)) start
      (D.redrawAt k S ((D.sent k).sub _ hd)) := by
  intro n hn B hb
  have he : MeasurableSet[(D.sent n).info] (D.speak n ⁻¹' B) :=
    D.half_sent n _ (D.speak_visible n hb)
  have he' := (D.sent n).sub _ he
  have hd' := (D.sent k).sub _ hd
  by_cases hnk : n = k
  · subst n
    simp only [PublicTalk.redrawAt, ite_true, PublicTalk.tokenPolicy,
      ProposalRule.chance]
    apply ((h.joint k hk).current_predicts hd' he').congr
    apply (h.joint k hk).changed_almost hd'
    filter_upwards [h.agrees k hk] with v hv
    unfold redrawProb
    rw [hv _ (he.inter hd.compl), hv _ hd, hv _ he]
  · simp only [PublicTalk.redrawAt, hnk, ite_false, PublicTalk.ordinary_chance]
    have hp : ((h.joint k hk).changed hd').Predicts (W.joint n)
        (D.speak n ⁻¹' B) (eventProb (W.joint n).post (D.speak n ⁻¹' B)) := by
      rcases lt_or_gt_of_ne hnk with hlt | hgt
      · have hsub : (D.sent n).info ≤ (W.joint k).info :=
          (W.sent_joint_next n).trans (W.monotone (Nat.succ_le_of_lt hlt))
        exact (h.joint n hn).earlier_predicts (h.joint k hk) hd'
          (W.monotone hlt.le) (hsub _ he)
      · have hsub : (D.sent k).info ≤ (W.joint n).info :=
          (W.sent_joint_next k).trans (W.monotone (Nat.succ_le_of_lt hgt))
        exact (h.joint n hn).later_predicts (h.joint k hk) (hsub _ hd) he'
          (h.later k n hgt)
    apply hp.congr
    exact (h.joint k hk).changed_almost hd'
      ((h.agrees n hn).mono (fun _ hv => hv _ he))

/-- The altered path law preserves the complete distribution of the
receiver's private data, including all coins used in future rounds. -/
theorem changed_tape (h : W.Aligned ρ start) (hk : start ≤ k)
    (hd : MeasurableSet[(D.sent k).info] S) :
    ((h.joint k hk).changed ((D.sent k).sub _ hd)).HasMarginal ρ R :=
  (h.joint k hk).changed_marginal ((D.sent k).sub _ hd) (W.tape_joint k)

end Aligned

end TapeViews

namespace PrivateCoins

variable [IsProbabilityMeasure μ] (C : PrivateCoins L R D)

include C

/-- Simultaneous validity of every future sender transition test under
almost every imitated continuation. The conditional independence used
here was derived from independent initial tapes round by round. -/
theorem aligned (W : TapeViews R D) (k : ℕ) :
    ∀ᵐ v ∂μ, W.Aligned ((D.known k).post v) k := by
  have hj : ∀ᵐ v ∂μ, ∀ n : ℕ, k ≤ n →
      ConditionalOn (W.joint n) ((D.known k).post v) := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : k ≤ n
    · have hs : (D.known k).info ≤ (W.joint n).info :=
        (D.known_monotone hn).trans (W.known_joint n)
      have ht := D.family.tower _ _ (D.knownLaw k) (W.law n) hs
      have h := (W.coded C.receiver n).localize (D.known k).mix ht
      exact h.mono (fun _ hv _ => hv)
    · exact Filter.Eventually.of_forall (fun _ h => (hn h).elim)
  have hm : ∀ᵐ v ∂μ, ∀ n : ℕ, ∀ᵐ w ∂(D.known k).post v, W.Match n w :=
    ae_all_iff.mpr (fun n => (D.known k).mix.to_components (C.proposal_match W n))
  filter_upwards [hj, hm, W.localized_towers (D.known k).mix]
    with v hv hv' ht
  exact ⟨hv, fun n _ => hv' n, ht⟩

/-- Localization to a simulated root type for the single-redraw
strategy. It does not require a fixed bound on the round of the redraw. -/
theorem aligned_at_type (W : TapeViews R D) {P : ℝ → Measure Ω}
    (h : StateLaw μ T P) (hk : ∀ᵐ v ∂μ, (D.known 0).post v = P (T v)) :
    ∀ᵐ s ∂prior, W.Aligned (P s) 0 := by
  apply h.transport
  filter_upwards [C.aligned W 0, hk] with v hv he
  rw [he] at hv
  exact hv

/-- A type sampled from the public posterior induces the same law of
receiver tapes as the public posterior itself. Equality holds for all
receiver events together, so a sender can select an imitation without
conditioning on the receiver's hidden data. -/
theorem continuation_tape (k : ℕ) :
    ∀ᵐ v ∂μ, ∀ᵐ w ∂(D.full k).post v, ∀ E : Set Ω, MeasurableSet[R] E →
      ((D.known k).post w E).toReal = ((D.full k).post v E).toReal := by
  filter_upwards [(D.full_coded k).fiber,
    (D.full k).mix.to_components (C.tape_at_opening k)] with v hf hm
  filter_upwards [hf, hm] with w hw hw'
  intro E he
  exact (hw' E he).trans (hw _ ((D.full k).visible_prob (C.receiver.sub _ he)))

/-- The receiver's tape distribution in a fixed simulated root plan is
the unconditional distribution. -/
theorem type_tape {P : ℝ → Measure Ω} (h : StateLaw μ T P)
    (hk : ∀ᵐ v ∂μ, (D.known 0).post v = P (T v)) :
    ∀ᵐ s ∂prior, ∀ E : Set Ω, MeasurableSet[R] E →
      (P s E).toReal = (μ E).toReal := by
  apply h.transport
  filter_upwards [C.tape_at_opening 0, hk, D.root] with v hv hknown hroot
  intro E he
  have ht := hv E he
  unfold eventProb at ht
  rw [hknown, hroot] at ht
  exact ht

end PrivateCoins

end TapePolicies

end FE188



namespace FE188

section TapeBestResponses

variable {Ω : Type*} {L R info : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ ρ : Measure Ω} {T A Z : Ω → ℝ} {D : PublicTalk μ T}
  {P : ℝ → Measure Ω} {G : Set Ω} {b : ℝ}

/-- A behavioral sender policy against the fixed receiver's private
randomization. Each transmission has its policy's distribution even
conditional on the complete receiver tape. The policy itself is
measurable using only the simulated state and opening transcript.
These tests refer to actual message coordinates of the path law. -/
def RunsAgainst {Ξ : Type*} (R : MeasurableSpace Ξ) [base : MeasurableSpace Ξ]
    {ρ : Measure Ξ} {X : Ξ → ℝ} (D : PublicTalk ρ X)
    (law : PathLottery Ξ) (k : ℕ) (σ : ∀ n, ProposalRule (D.known n)) : Prop :=
  ∀ n, k ≤ n → ∀ B : Set ℝ, MeasurableSet B →
    ∀ E : Set Ξ, MeasurableSet[(D.known n).info ⊔ R] E →
      law.expect ((D.speak n ⁻¹' B).indicator (eventValue E)) =
        law.expect (fun v => (σ n).chance (D.speak n ⁻¹' B) v * eventValue E v)

/-- The auxiliary posterior containing the receiver tape is used only
in verifying the transition tests. It is absent from their definition. -/
theorem TapeViews.Follows.runs {W : TapeViews R D} {law : PathLottery Ω}
    {k : ℕ} {σ : ∀ n, ProposalRule (D.known n)}
    (h : W.Follows law k σ) : RunsAgainst R D law k σ := by
  intro n hn B hb E he
  have he' : MeasurableSet[(W.joint n).info] E := by
    rw [W.information]
    exact he
  exact h n hn B hb E he'

/-- Conditions on a terminating play admissible for the comparisons.
G may impose public protocol restrictions. The proof works for every
choice of G of full equilibrium probability. -/
def PublicTalk.Admissible (D : PublicTalk μ T) (G : Set Ω) (A : Ω → ℝ)
    (w : Ω) : Prop :=
  w ∈ G ∧ w ∈ D.stopped (D.time w) ∧ 0 ≤ A w ∧ A w ≤ 1

theorem PublicTalk.admissible_ae (D : PublicTalk μ T) (hG : ∀ᵐ w ∂μ, w ∈ G)
    (ha : UnitRV μ A) : ∀ᵐ w ∂μ, D.Admissible G A w := by
  filter_upwards [hG, D.terminates, ha.bounds] with w hg ht hw
  exact ⟨hg, ht, hw⟩

/-- A unilateral sender continuation from a given public history. The
sender can privately choose a fixed label s to simulate. The actual
state enters the objective separately. The receiver's tape keeps its
original conditional distribution and its messages and final action
are the fixed functions of that tape and public transcript. The sender
can change all its subsequent behavioral message rules. -/
structure SenderPlay {Ξ : Type*} (R : MeasurableSpace Ξ) [base : MeasurableSpace Ξ]
    {ρ : Measure Ξ} {X : Ξ → ℝ} (D : PublicTalk ρ X) (G : Set Ξ)
    (A : Ξ → ℝ) (k : ℕ) (v : Ξ) (law : PathLottery Ξ) : Prop where
  history : law.Almost (fun w => D.code k w = D.code k v)
  label : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ law.Almost (fun w => X w = s)
  tape : law.HasMarginal ((D.full k).post v) R
  ends : law.Almost (D.Admissible G A)
  policy : ∃ σ : ∀ n, ProposalRule (D.known n), RunsAgainst R D law k σ

/-- Sender continuation best response against the tape-preserving
behavioral alternatives. Each alternative is evaluated at the sender's
true state. The null set of true states may depend on the alternative.
Only terminating alternatives with bounded action are tested. -/
def SenderOptimal {Ξ : Type*} (R : MeasurableSpace Ξ) [base : MeasurableSpace Ξ]
    {ρ : Measure Ξ} {X : Ξ → ℝ} (D : PublicTalk ρ X) (G : Set Ξ)
    (b : ℝ) (A : Ξ → ℝ) : Prop :=
  ∀ k, ∀ᵐ v ∂ρ, ∀ law : PathLottery Ξ, SenderPlay R D G A k v law →
    ∀ᵐ w ∂(D.full k).post v,
      (∫ u, senderLoss b (X w) (A u) ∂(D.known k).post w) ≤
        law.expect (fun u => senderLoss b (X w) (A u))

/-- Replacing the terminal action by a public version is legitimate
for a particular comparison when both its original and alternative
continuation laws give the equality probability one. -/
theorem compare_action_versions {K : Ω → Measure Ω} {law : PathLottery Ω}
    (hbest : ∀ᵐ w ∂ρ, (∫ u, senderLoss b (T w) (A u) ∂K w) ≤
      law.expect (fun u => senderLoss b (T w) (A u)))
    (horig : ∀ᵐ w ∂ρ, ∀ᵐ u ∂K w, Z u = A u)
    (halt : law.Almost (fun u => Z u = A u)) :
    ∀ᵐ w ∂ρ, (∫ u, senderLoss b (T w) (Z u) ∂K w) ≤
      law.expect (fun u => senderLoss b (T w) (Z u)) := by
  filter_upwards [hbest, horig] with w hw he
  have e₁ : (fun u => senderLoss b (T w) (Z u)) =ᵐ[K w]
      (fun u => senderLoss b (T w) (A u)) := by
    filter_upwards [he] with u hu
    rw [hu]
  have e₂ : law.expect (fun u => senderLoss b (T w) (Z u)) =
      law.expect (fun u => senderLoss b (T w) (A u)) := by
    apply law.expect_congr
    unfold PathLottery.Almost at halt ⊢
    filter_upwards [halt] with u hu
    filter_upwards [hu] with z hz
    rw [hz]
  rw [integral_congr_ae e₁, e₂]
  exact hw

namespace PrivateCoins

variable [IsProbabilityMeasure μ] (C : PrivateCoins L R D)

include C

/-- Imitation at a reached public history is feasible against the
receiver's actual tape. The imitated state is drawn from the posterior
only for purposes of the proof. Its continuation is tested separately
as a fixed alternative available to every true type. -/
theorem copy_with_tape (W : TapeViews R D) (ht : UnitRV μ T)
    (ha : UnitRV μ A) (hG : ∀ᵐ w ∂μ, w ∈ G)
    (hopt : SenderOptimal R D G b A) (he : Z =ᵐ[μ] A) (k : ℕ) :
    ∀ᵐ v ∂μ, CopyAt ((D.full k).post v) (D.known k).post b T Z := by
  have hc : Measurable[(D.known k).info] (D.code k) :=
    (D.code_visible k).mono (D.full_known k) le_rfl
  have hT : Measurable[(D.known k).info] T :=
    (state_visible T).mono (D.type_known k) le_rfl
  have hver := (D.known k).mix.to_components he
  have hgood : ∀ᵐ w ∂μ, W.Aligned ((D.known k).post w) k ∧
      (0 ≤ T w ∧ T w ≤ 1) ∧
      (∀ᵐ u ∂(D.known k).post w, D.code k u = D.code k w) ∧
      (∀ᵐ u ∂(D.known k).post w, T u = T w) ∧
      (∀ᵐ u ∂(D.known k).post w, D.Admissible G A u) ∧
      (∀ᵐ u ∂(D.known k).post w, Z u = A u) := by
    filter_upwards [C.aligned W k, ht.bounds, (D.known k).fixes _ hc,
      (D.known k).fixes _ hT, (D.known k).mix.to_components (D.admissible_ae hG ha),
      hver] with w h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  filter_upwards [hopt k, (D.full k).mix.to_components hgood,
    (D.full k).mix.to_components hver, C.continuation_tape k,
    (D.full k).fixes _ (D.code_visible k)] with v hbest hg hv htape hfix
  unfold CopyAt
  filter_upwards [hg, htape, hfix] with w hw htw hcw
  obtain ⟨halign, hb, hcode, hpin, hend, heq⟩ := hw
  letI : IsProbabilityMeasure ((D.known k).post w) :=
    D.family.probability _ (D.knownLaw k) w
  let law := PathLottery.direct ((D.known k).post w)
  have hplay : SenderPlay R D G A k v law := by
    refine ⟨PathLottery.direct_almost (hcode.mono (fun _ hu => hu.trans hcw)),
      ⟨T w, hb.1, hb.2, PathLottery.direct_almost hpin⟩, ?_,
      PathLottery.direct_almost hend, ⟨D.ordinary, halign.direct_follows.runs⟩⟩
    exact (PathLottery.direct_marginal C.receiver.sub).change_law htw
  have hcomp := compare_action_versions (hbest law hplay) hv
    (PathLottery.direct_almost heq)
  filter_upwards [hcomp] with u hu
  dsimp only [law] at hu
  rw [PathLottery.direct_expect] at hu
  exact hu

variable [MeasurableSingletonClass Ω]

/-- Copy a root type and reject a tentative message once. The altered
law fixes the receiver tape before the redraw. Conditional independence
then identifies its expected loss with the expression for redrawing
using the opening sender information alone. -/
theorem retry_with_tape (W : TapeViews R D) (h : StateLaw μ T P)
    (ha : UnitRV μ A) (hZ : UnitRV μ Z) (hG : ∀ᵐ w ∂μ, w ∈ G)
    (hopt : SenderOptimal R D G b A) (he : Z =ᵐ[μ] A)
    (hk : ∀ᵐ v ∂μ, (D.known 0).post v = P (T v)) (n : ℕ) :
    RetryOptimal (D.sent n).info b P (D.known n).post Z := by
  intro S hs
  have hcode := (D.full 0).fixes _ (D.code_visible 0)
  obtain ⟨v, _, hroot, hfix, hbest⟩ := witness_on (show μ Set.univ ≠ 0 by simp)
    (D.root.and (hcode.and (hopt 0)))
  rw [hroot] at hfix hbest
  have hcons := (D.policies_bayesian C.behavioral).at_type h hk
  have hver := (D.known 0).mix.to_components he
  have hn := Nat.zero_le n
  have hs' := (D.sent n).sub _ hs
  filter_upwards [h.mix.prob, h.pins, prior_unit, h.mix.to_components hfix,
    h.mix.to_components (D.admissible_ae hG ha), h.mix.to_components he,
    h.mix.unit_components hZ, C.aligned_at_type W h hk, C.type_tape h hk,
    hcons] with s hp hpin hu hc hend heq hz halign htape hregular
  letI : IsProbabilityMeasure (P s) := hp
  have hj : ConditionalOn (W.joint n) (P s) := halign.joint n hn
  have hu' : ConditionalOn (D.known n) (P s) := hregular.known n hn
  let law := hj.changed hs'
  have hplay : SenderPlay R D G A 0 v law := by
    refine ⟨hj.changed_almost hs' hc,
      ⟨s, hu.1, hu.2.le, hj.changed_almost hs' hpin⟩, ?_,
      hj.changed_almost hs' hend,
      ⟨D.redrawAt n S hs', (halign.changed_follows hn hs).runs⟩⟩
    rw [hroot]
    exact (halign.changed_tape hn hs).change_law htape
  have hcomp := compare_action_versions (hbest law hplay) hver
    (hj.changed_almost hs' heq)
  have hprob : eventProb (W.joint n).post S =ᵐ[P s] eventProb (D.known n).post S :=
    (halign.agrees n hn).mono (fun _ hw => hw S hs)
  apply h.transport
  filter_upwards [hk, hcomp] with w hw hw'
  dsimp only [law] at hw'
  rw [hw, hj.changed_expect hs', hj.retry_sender_equal hu' hz hs' hprob b (T w)] at hw'
  exact hw'

/-- Strict loss for an almost surely terminating public protocol with
independent private tapes and unrestricted real terminal actions.
The action version, incentive restrictions, forecasts and separating
process are constructed from the stated information and best responses.
No deterministic horizon or expected-duration bound is imposed. -/
theorem strict_private (W : TapeViews R D) (h : StateLaw μ T P) (hb : Bias b)
    (hk : ∀ᵐ v ∂μ, (D.known 0).post v = P (T v))
    (hpublic : ∀ n, (D.full n).info ≤ info)
    (hprivate : ∀ n, Measurable[(D.full n).info ⊔ R] ((D.stopped n).indicator A))
    (ha : TerminalOptimal μ info T A) (hG : ∀ᵐ w ∂μ, w ∈ G)
    (hopt : SenderOptimal R D G b A) :
    b * (1 - b) / 3 < (∫ v, receiverLoss (T v) (A v) ∂μ) ∧
    b * (1 - b) / 3 + b ^ 2 < (∫ v, senderLoss b (T v) (A v) ∂μ) := by
  obtain ⟨Z, hvis, he, hact⟩ := C.public_action h.unit ha hpublic hprivate
  have ha' := ha.replace_action hvis he
  have hA := ha.unit h.unit
  have hZ := ha'.unit h.unit
  have hcopy := C.copy_with_tape W h.unit hA hG hopt he
  have hretry := C.retry_with_tape W h hA hZ hG hopt he hk
  have htower : ∀ n, ∀ᵐ s ∂prior, Mixes (P s) (P s) (D.known n).post := by
    intro n
    filter_upwards [(D.policies_bayesian C.behavioral).at_type h hk] with s hs
    exact (hs.known n (Nat.zero_le n)).mix
  have htime : Measurable[info] D.time := D.time_visible.mono (iSup_le hpublic) le_rfl
  have hstrict : b * (1 - b) / 3 < ∫ v, receiverLoss (T v) (Z v) ∂μ :=
    (D.rounds C.behavioral).strict_of_retry
      (M := fun n => (D.known n).readout Z) (N := fun n => (D.sent n).readout Z)
      h ha' hb (fun n => (D.known n).readout_forecast hZ)
      (fun n => (D.sent n).readout_forecast hZ) hcopy htower hretry hk
      hpublic htime hact
  have hrecv : (fun v => receiverLoss (T v) (Z v)) =ᵐ[μ]
      (fun v => receiverLoss (T v) (A v)) := by
    filter_upwards [he] with v hv
    rw [hv]
  rw [integral_congr_ae hrecv] at hstrict
  refine ⟨hstrict, ?_⟩
  rw [ha.sender_loss h.unit b]
  exact add_lt_add_left hstrict _

end PrivateCoins

end TapeBestResponses

end FE188



namespace FE188

section DirectRecommendations

/-- A direct mediator uses a probability kernel from reports to real
recommendations. Values outside the report interval are immaterial. -/
structure Recommendation where
  law : ℝ → Measure ℝ
  probability : ∀ r, IsProbabilityMeasure (law r)
  kernel : ∀ B : Set ℝ, MeasurableSet B → Measurable (fun r => law r B)

namespace Recommendation

variable (K : Recommendation)

instance law_probability (r : ℝ) : IsProbabilityMeasure (K.law r) := K.probability r

/-- Conditional loss at a truthful report, using the receiver's response
function f on the recommendation. -/
def response (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a, receiverLoss t (f a) ∂K.law t

/-- Conditional sender loss from report r at true state t. -/
def report (b t r : ℝ) : ℝ := ∫ a, senderLoss b t a ∂K.law r

def receiverCost : ℝ := ∫ t, K.response (fun a => a) t ∂prior

def senderCost (b : ℝ) : ℝ := ∫ t, K.report b t t ∂prior

/-- Finite expected losses are specified at both levels so that no
comparison can exploit the convention for a divergent Bochner integral. -/
structure Admissible (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  conditional : ∀ᵐ t ∂prior, Integrable (fun a => receiverLoss t (f a)) (K.law t)
  finite : Integrable (K.response f) prior

/-- The receiver may choose any measurable real response of finite loss. -/
structure Obedient : Prop where
  admissible : K.Admissible (fun a => a)
  minimizes : ∀ f : ℝ → ℝ, K.Admissible f →
    K.receiverCost ≤ ∫ t, K.response f t ∂prior

/-- Truthful incentives against every fixed report in the state interval.
A report with infinite loss cannot improve on a finite truthful loss.
The exceptional set of true states may depend on the alternative report. -/
def Truthful (b : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ᵐ t ∂prior,
    Integrable (fun a => senderLoss b t a) (K.law r) →
      K.report b t t ≤ K.report b t r

def Feasible (b : ℝ) : Prop := K.Obedient ∧ K.Truthful b

def mean : ℝ → ℝ := avg K.law (fun a => a)

def second : ℝ → ℝ := avg K.law (fun a => a ^ 2)

/-- Measurability of the finite binary approximations for a direct rule. -/
theorem digits_measurable (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (digitAverage K.law n f) := by
  induction n generalizing f with
  | zero => exact measurable_const
  | succ n ih =>
    have hm : Measurable (eventProb K.law (upperDigit f)) :=
      ENNReal.measurable_toReal.comp (K.kernel _ (measurable_upperDigit hf))
    exact (hm.add (ih (measurable_digitRest hf))).div measurable_const

/-- A bounded response has a measurable expected value conditional on
any report. This uses just the defining event tests of the kernel. -/
theorem averaged_unit {f : ℝ → ℝ} (hf : Measurable f)
    (hu : ∀ t, UnitRV (K.law t) f) : UnitRV prior (avg K.law f) := by
  refine ⟨?_, Filter.Eventually.of_forall (fun t =>
    ⟨(hu t).moments.1, (hu t).moments.2.1⟩)⟩
  apply measurable_of_Iic
  intro c
  change MeasurableSet {t | avg K.law f t ≤ c}
  have he : {t | avg K.law f t ≤ c} =
      ⋂ n : ℕ, {t | digitAverage K.law n f t ≤ c} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    have herr (n : ℕ) := digitAverage_error (K := K.law) (v := t) n (hu t)
    constructor
    · intro h n
      linarith only [h, (herr n).1]
    · intro h
      by_contra hn
      have hd := sub_pos.mpr (lt_of_not_ge hn)
      obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt
        (1 / (avg K.law f t - c)) (show (1 : ℝ) < 2 by norm_num)
      have hmul := mul_le_mul_of_nonneg_right (h n)
        (show (0 : ℝ) ≤ 2 ^ n by positivity)
      linarith only [(div_lt_iff₀ hd).mp hn', hmul, (herr n).2]
  rw [he]
  exact MeasurableSet.iInter (fun n => measurableSet_le
    (K.digits_measurable n hf) measurable_const)

/-- Almost sure bounds on the truthful path suffice for integrability
of the conditional moment and its product with the state. -/
theorem averaged_integrable {f : ℝ → ℝ} (hf : Measurable f)
    (hu : ∀ᵐ t ∂prior, UnitRV (K.law t) f) :
    Integrable (avg K.law f) prior ∧
      Integrable (fun t => t * avg K.law f t) prior := by
  have hc := K.averaged_unit (clipUnit_unit prior hf).measurable
    (fun t => clipUnit_unit (K.law t) hf)
  have ht : UnitRV prior (fun t => t) :=
    ⟨measurable_id, prior_unit.mono (fun _ h => ⟨h.1, h.2.le⟩)⟩
  have he : avg K.law (clipUnit f) =ᵐ[prior] avg K.law f := by
    filter_upwards [hu] with t h
    apply integral_congr_ae
    filter_upwards [h.bounds] with a ha
    simp only [clipUnit, min_eq_left ha.2, max_eq_left ha.1]
  refine ⟨hc.integrable.congr he, (ht.mul hc).integrable.congr ?_⟩
  filter_upwards [he] with t h
  exact congrArg (fun y => t * y) h

/-- The expected cost of an affine transformation of a bounded response
is determined by its two conditional moments. -/
theorem affine_response {f : ℝ → ℝ} (hf : Measurable f)
    (hu : ∀ᵐ t ∂prior, UnitRV (K.law t) f) (k c : ℝ) :
    K.Admissible (fun a => k * f a + c) ∧
    K.response (fun a => k * f a + c) =ᵐ[prior]
      (fun t => affineInterim k c t (avg K.law f t)
        (avg K.law (fun a => f a ^ 2) t)) := by
  have hpt : ∀ᵐ t ∂prior,
      Integrable (fun a => receiverLoss t (k * f a + c)) (K.law t) ∧
      K.response (fun a => k * f a + c) t =
        affineInterim k c t (avg K.law f t) (avg K.law (fun a => f a ^ 2) t) := by
    filter_upwards [hu] with t h
    have i₁ : Integrable (fun a => k ^ 2 * f a ^ 2) (K.law t) :=
      h.square.integrable.const_mul _
    have i₂ : Integrable (fun a => (2 * k * (c - t)) * f a) (K.law t) :=
      h.integrable.const_mul _
    have i₃ : Integrable (fun a => k ^ 2 * f a ^ 2 + (2 * k * (c - t)) * f a)
        (K.law t) := i₁.add i₂
    have he : (fun a => receiverLoss t (k * f a + c)) =
        (fun a => k ^ 2 * f a ^ 2 + (2 * k * (c - t)) * f a + (c - t) ^ 2) := by
      funext a
      unfold receiverLoss
      ring
    unfold response
    rw [he]
    refine ⟨i₃.add (integrable_const _), ?_⟩
    rw [integral_add i₃ (integrable_const _), integral_add i₁ i₂,
      integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul, affineInterim, avg]
    ring
  obtain ⟨im, itm⟩ := K.averaged_integrable hf hu
  have iq := (K.averaged_integrable (hf.pow_const 2)
    (hu.mono (fun _ h => h.square))).1
  have i₁ := iq.const_mul (k ^ 2)
  have i₂ := ((im.const_mul c).sub itm).const_mul (2 * k)
  have i₃ : Integrable (fun t : ℝ => (c - t) ^ 2) prior := by
    rw [prior_ico]
    exact integrable_ico_cont ((continuous_const.sub continuous_id').pow 2) 0 1
  have hi : Integrable (fun t => affineInterim k c t (avg K.law f t)
      (avg K.law (fun a => f a ^ 2) t)) prior := (i₁.add i₂).add i₃
  have he : K.response (fun a => k * f a + c) =ᵐ[prior]
      (fun t => affineInterim k c t (avg K.law f t)
        (avg K.law (fun a => f a ^ 2) t)) := hpt.mono (fun _ h => h.2)
  exact ⟨⟨(measurable_const.mul hf).add measurable_const,
    hpt.mono (fun _ h => h.1), hi.congr he.symm⟩, he⟩

end Recommendation

/-- Equality in a one-sided integral comparison. -/
theorem equal_of_reverse_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ᵐ v ∂μ, f v ≤ g v)
    (hrev : (∫ v, g v ∂μ) ≤ ∫ v, f v ∂μ) : f =ᵐ[μ] g := by
  have he := le_antisymm (integral_mono_ae hf hg hle) hrev
  have hi : Integrable (fun v => f v - g v) μ := hf.sub hg
  have hz : (∫ v, f v - g v ∂μ) = 0 := by
    rw [integral_sub hf hg, he, sub_self]
  have hn : ∀ᵐ v ∂μ, f v - g v ≤ 0 := hle.mono (fun _ h => sub_nonpos.mpr h)
  exact (vanish_of_sign hi hz (Or.inr hn)).mono (fun _ h => sub_eq_zero.mp h)

/-- Projecting a real action to the state interval weakly saves at
least the squared distance to that interval. -/
theorem clip_saving {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (a : ℝ) :
    (a - clipUnit (fun y : ℝ => y) a) ^ 2 +
      receiverLoss t (clipUnit (fun y : ℝ => y) a) ≤ receiverLoss t a := by
  unfold clipUnit receiverLoss
  rcases le_or_gt a 0 with ha | ha
  · rw [min_eq_left (ha.trans zero_le_one), max_eq_right ha]
    linarith only [mul_nonpos_of_nonpos_of_nonneg ha ht]
  · rcases le_or_gt a 1 with ha' | ha'
    · rw [min_eq_left ha', max_eq_left ha.le]
      ring_nf
      exact le_rfl
    · rw [min_eq_right ha'.le, max_eq_left zero_le_one]
      linarith only [mul_nonneg (sub_nonneg.mpr ha'.le) (sub_nonneg.mpr ht')]

namespace Recommendation

variable {K : Recommendation} {b : ℝ}

/-- Bounded recommendations are derived from obedience against the
clipping response. No restriction is imposed on the recommendation
space or on the support of individual off-path reports. -/
theorem Obedient.support (ho : K.Obedient) :
    ∀ᵐ t ∂prior, UnitRV (K.law t) (fun a => a) := by
  let f := clipUnit (fun a : ℝ => a)
  have hf : Measurable f := (clipUnit_unit prior measurable_id).measurable
  have hu : ∀ᵐ t ∂prior, UnitRV (K.law t) f :=
    Filter.Eventually.of_forall (fun t => clipUnit_unit (K.law t) measurable_id)
  have hadm : K.Admissible f := by
    simpa only [one_mul, add_zero] using (K.affine_response hf hu 1 0).1
  have hpoint : ∀ᵐ t ∂prior, ∀ a, receiverLoss t (f a) ≤ receiverLoss t a := by
    filter_upwards [prior_unit] with t ht
    intro a
    have h : (a - f a) ^ 2 + receiverLoss t (f a) ≤ receiverLoss t a :=
      clip_saving ht.1 ht.2.le a
    linarith only [h, sq_nonneg (a - f a)]
  have hle : ∀ᵐ t ∂prior, K.response f t ≤ K.response (fun a => a) t := by
    filter_upwards [hpoint, hadm.conditional, ho.admissible.conditional]
      with t ht hi hi'
    exact integral_mono_ae hi hi' (Filter.Eventually.of_forall ht)
  have he := equal_of_reverse_integral hadm.finite ho.admissible.finite hle
    (ho.minimizes f hadm)
  filter_upwards [prior_unit, hpoint, hadm.conditional, ho.admissible.conditional,
    he, hu] with t ht hpt hi hi' heq hf'
  have he' := equal_of_reverse_integral hi hi' (Filter.Eventually.of_forall hpt) heq.ge
  refine ⟨measurable_id, ?_⟩
  filter_upwards [he', hf'.bounds] with a ha hb
  have h : (a - f a) ^ 2 + receiverLoss t (f a) ≤ receiverLoss t a :=
    clip_saving ht.1 ht.2.le a
  have hfix : a = f a := by
    by_contra hn
    linarith only [h, ha, sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  change 0 ≤ a ∧ a ≤ 1
  rw [hfix]
  exact hb

theorem Obedient.moments (ho : K.Obedient) :
    Integrable K.mean prior ∧ Integrable K.second prior ∧
      Integrable (fun t => t * K.mean t) prior := by
  obtain ⟨im, itm⟩ := K.averaged_integrable measurable_id ho.support
  have iq := (K.averaged_integrable (measurable_id.pow_const 2)
    (ho.support.mono (fun _ h => h.square))).1
  exact ⟨im, iq, itm⟩

/-- The affine comparisons required by the envelope proof follow from
obedience in the direct recommendation game. -/
theorem Obedient.affine (ho : K.Obedient) : AffineOptimal K.mean K.second := by
  intro k c
  have h₀ := (K.affine_response (f := fun a => a) measurable_id ho.support 1 0).2
  have h₁ := K.affine_response (f := fun a => a) measurable_id ho.support k c
  have he : K.receiverCost = ∫ t, affineInterim 1 0 t (K.mean t) (K.second t) ∂prior := by
    unfold receiverCost mean second
    simpa only [one_mul, add_zero] using integral_congr_ae h₀
  rw [← he]
  exact (ho.minimizes _ h₁.1).trans_eq (integral_congr_ae h₁.2)

theorem Obedient.cost (ho : K.Obedient) :
    K.receiverCost = ∫ t, receiverInterim t (K.mean t) (K.second t) ∂prior := by
  apply integral_congr_ae
  filter_upwards [ho.support] with t ht
  exact ht.receiver_expectation t

/-- Construct the sender's menu from the actual recommendation laws.
Only reports with bounded recommendation almost surely are needed. -/
theorem menu (ho : K.Obedient) (hs : K.Truthful b) :
    ∃ M : MomentMenu, ∀ᵐ t ∂prior, M.Best b t (K.mean t) (K.second t) := by
  let G : Set ℝ := {r | 0 ≤ r ∧ r ≤ 1 ∧ UnitRV (K.law r) (fun a => a)}
  have hg : ∀ᵐ r ∂prior, r ∈ G := by
    filter_upwards [prior_unit, ho.support] with r hr hu
    exact ⟨hr.1, hr.2.le, hu⟩
  obtain ⟨r, _, _, hr⟩ := prior_witness (le_refl (0 : ℝ)) zero_lt_one le_rfl hg
  let v := fun t => (K.mean t, K.second t)
  have hv : ∀ a ∈ v '' G, 0 ≤ a.1 ∧ a.1 ≤ 1 ∧ a.1 ^ 2 ≤ a.2 := by
    rintro _ ⟨t, ht, rfl⟩
    exact ht.2.2.moments
  let M : MomentMenu := ⟨v '' G, ⟨v r, r, hr, rfl⟩, hv⟩
  refine ⟨M, M.ae_best_of_each ?_ ?_⟩
  · filter_upwards [hg] with t ht
    exact ⟨t, ht, rfl⟩
  · intro a ha
    change a ∈ v '' G at ha
    obtain ⟨s, hs', rfl⟩ := ha
    filter_upwards [ho.support, hs s hs'.1 hs'.2.1] with t ht hno
    have hi : Integrable (fun a => senderLoss b t a) (K.law s) := by
      apply (hs'.2.2.quadratic (t + b)).1.congr
      exact Filter.Eventually.of_forall (fun a => by unfold senderLoss; ring)
    have h := hno hi
    unfold report at h
    rw [ht.sender_expectation b t, hs'.2.2.sender_expectation b t] at h
    exact (sub_le_sub_iff_left _).mp h

/-- The sender's truthful expected loss is finite and exceeds the
receiver's by the square of the bias. -/
theorem Obedient.sender_cost (ho : K.Obedient) (b : ℝ) :
    Integrable (fun t => K.report b t t) prior ∧
    K.senderCost b = K.receiverCost + b ^ 2 := by
  obtain ⟨im, iq, itm⟩ := ho.moments
  have hm := (affine_calibration im iq itm ho.affine).1
  have he : (fun t => K.report b t t) =ᵐ[prior]
      (fun t => K.response (fun a => a) t + b ^ 2 - 2 * b * (K.mean t - t)) := by
    filter_upwards [ho.support] with t ht
    unfold report response mean avg
    rw [ht.sender_expectation b t, ht.receiver_expectation t]
    unfold senderScore receiverInterim
    ring
  have i₁ : Integrable (fun t => K.response (fun a => a) t + b ^ 2) prior :=
    ho.admissible.finite.add (integrable_const _)
  have i₂ : Integrable (fun t => 2 * b * (K.mean t - t)) prior :=
    (im.sub integrable_prior_id).const_mul _
  have hconst : (∫ _t, b ^ 2 ∂prior) = b ^ 2 := by
    rw [prior_ico, integral_ico_const zero_le_one]
    ring
  refine ⟨(i₁.sub i₂).congr he.symm, ?_⟩
  unfold senderCost receiverCost
  rw [integral_congr_ae he, integral_sub i₁ i₂,
    integral_add ho.admissible.finite (integrable_const _), hconst,
    integral_const_mul, integral_sub im integrable_prior_id, hm, prior_first_moment]
  ring

/-- Lower bounds for every truthful and obedient direct rule with
arbitrary real recommendations and arbitrary real receiver responses. -/
theorem benchmark (hf : K.Feasible b) :
    b * (1 - b) / 3 ≤ K.receiverCost ∧
      b * (1 - b) / 3 + b ^ 2 ≤ K.senderCost b := by
  obtain ⟨ho, hs⟩ := hf
  obtain ⟨M, hic⟩ := menu ho hs
  obtain ⟨im, iq, itm⟩ := ho.moments
  have hr : b * (1 - b) / 3 ≤ K.receiverCost := by
    rw [ho.cost]
    exact (M.optimality_test hic im iq itm ho.affine).1
  refine ⟨hr, ?_⟩
  rw [(ho.sender_cost b).2]
  exact add_le_add_left hr _

end Recommendation

end DirectRecommendations

end FE188



namespace FE188

section BinaryKernel

namespace Recommendation

variable {b : ℝ}

/-- The two atoms of the direct recommendation lottery, with their
report-dependent probability masses. -/
def twoPointLaw (b r : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - prHigh b r) • Measure.dirac b +
    ENNReal.ofReal (prHigh b r) • Measure.dirac (high b)

theorem prHigh_le_one (hb : Bias b) (r : ℝ) : prHigh b r ≤ 1 :=
  (prob_bounds hb r).2.trans (weight_range hb).2.le

theorem twoPoint_probability (hb : Bias b) (r : ℝ) :
    IsProbabilityMeasure (twoPointLaw b r) := by
  constructor
  have h₁ := sub_nonneg.mpr (prHigh_le_one hb r)
  have h₂ := (prob_bounds hb r).1
  rw [twoPointLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add h₁ h₂, sub_add_cancel, ENNReal.ofReal_one]

/-- The law is constant in each of the two report cells. -/
theorem twoPoint_measurable (b : ℝ) (B : Set ℝ) :
    Measurable (fun r => twoPointLaw b r B) := by
  let law : ℝ → Measure ℝ := fun p =>
    ENNReal.ofReal (1 - p) • Measure.dirac b +
      ENNReal.ofReal p • Measure.dirac (high b)
  have he : (fun r => twoPointLaw b r B) =
      (fun r : ℝ => if r < cut b then law 0 B else law (weight b) B) := by
    funext r
    by_cases hr : r < cut b <;> simp [twoPointLaw, prHigh, law, hr]
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

/-- A direct recommendation kernel for every bias in the stated range. -/
def twoPoint (hb : Bias b) : Recommendation where
  law := twoPointLaw b
  probability := twoPoint_probability hb
  kernel := fun B _ => twoPoint_measurable b B

/-- Every real function is integrable under a finite point mass. -/
theorem atom_integrable (f : ℝ → ℝ) (p x : ℝ) :
    Integrable f (ENNReal.ofReal p • Measure.dirac x) := by
  let ρ : Measure ℝ := ENNReal.ofReal p • Measure.dirac x
  letI : IsFiniteMeasure ρ := by
    constructor
    dsimp only [ρ]
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have he : (fun _ => f x) =ᵐ[ρ] f := by
    apply ae_iff.mpr
    refine measure_mono_null (t := ({x} : Set ℝ)ᶜ) ?_ ?_
    · intro y hy heq
      change y = x at heq
      subst y
      exact hy rfl
    · dsimp only [ρ]
      rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton x).compl]
      simp
  exact (integrable_const (μ := ρ) (f x)).congr he

/-- Evaluation of an arbitrary real payoff under the binary kernel. -/
theorem twoPoint_integral (hb : Bias b) (r : ℝ) (f : ℝ → ℝ) :
    (∫ a, f a ∂(twoPoint hb).law r) =
      binaryLoss (prHigh b r) (f b) (f (high b)) := by
  change (∫ a, f a ∂twoPointLaw b r) = _
  rw [twoPointLaw, integral_add_measure (atom_integrable f (1 - prHigh b r) b)
    (atom_integrable f (prHigh b r) (high b)),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (prHigh_le_one hb r)),
    ENNReal.toReal_ofReal (prob_bounds hb r).1]
  rfl

/-- The two possible recommendations are in the state interval. This
holds at every report, including null reports. -/
theorem twoPoint_support (hb : Bias b) (r : ℝ) :
    UnitRV ((twoPoint hb).law r) (fun a => a) := by
  let S : Set ℝ := {b} ∪ {high b}
  have hm : MeasurableSet S :=
    (measurableSet_singleton b).union (measurableSet_singleton (high b))
  have hs : ∀ᵐ a ∂(twoPoint hb).law r, a ∈ S := by
    apply ae_iff.mpr
    change twoPointLaw b r Sᶜ = 0
    rw [twoPointLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply' _ hm.compl, Measure.dirac_apply' _ hm.compl]
    simp [S]
  have hc := cut_range hb
  refine ⟨measurable_id, ?_⟩
  filter_upwards [hs] with a ha
  change a = b ∨ a = high b at ha
  rcases ha with h | h
  · subst a
    constructor <;> linarith only [hb.1, hb.2]
  · subst a
    unfold high
    constructor <;> linarith only [hc.1, hc.2]

theorem twoPoint_report (hb : Bias b) (t r : ℝ) :
    (twoPoint hb).report b t r = reportLoss b t r := by
  exact twoPoint_integral hb r (fun a => senderLoss b t a)

theorem twoPoint_response (hb : Bias b) (f : ℝ → ℝ) :
    (twoPoint hb).response f = (fun t => binaryLoss (prHigh b t)
      (receiverLoss t (f b)) (receiverLoss t (f (high b)))) := by
  funext t
  exact twoPoint_integral hb t (fun a => receiverLoss t (f a))

/-- Truthful reporting holds pointwise, with all real deviations
allowed, which is stronger than the report tests in `Truthful`. -/
theorem twoPoint_pointwise (hb : Bias b) (t r : ℝ) :
    (twoPoint hb).report b t t ≤ (twoPoint hb).report b t r := by
  rw [twoPoint_report hb, twoPoint_report hb]
  exact truthful_binary hb t r

theorem twoPoint_truthful (hb : Bias b) : (twoPoint hb).Truthful b := by
  intro r _ _
  exact Filter.Eventually.of_forall (fun t _ => twoPoint_pointwise hb t r)

/-- Obedience against every admissible real-valued response follows
from the two posterior quadratic comparisons. -/
theorem twoPoint_obedient (hb : Bias b) : (twoPoint hb).Obedient := by
  constructor
  · have hs : ∀ᵐ t ∂prior, UnitRV ((twoPoint hb).law t) (fun a => a) :=
      Filter.Eventually.of_forall (twoPoint_support hb)
    have h := ((twoPoint hb).affine_response (f := fun a => a)
      measurable_id hs 1 0).1
    simpa only [one_mul, add_zero] using h
  · intro f _
    unfold receiverCost
    rw [twoPoint_response hb, twoPoint_response hb]
    exact mediated_obedience hb (f b) (f (high b))

theorem twoPoint_feasible (hb : Bias b) : (twoPoint hb).Feasible b :=
  ⟨twoPoint_obedient hb, twoPoint_truthful hb⟩

theorem twoPoint_costs (hb : Bias b) :
    (twoPoint hb).receiverCost = b * (1 - b) / 3 ∧
      (twoPoint hb).senderCost b = b * (1 - b) / 3 + b ^ 2 := by
  constructor
  · unfold receiverCost
    rw [twoPoint_response hb]
    exact (mediated_losses hb).1
  · unfold senderCost
    have he : (fun t => (twoPoint hb).report b t t) =
        (fun t => reportLoss b t t) := funext (fun t => twoPoint_report hb t t)
    rw [he]
    exact (mediated_losses hb).2

/-- Optimal mediation minimizes both players' ex ante expected losses
among all truthful and obedient direct recommendation kernels. -/
def Optimal (K : Recommendation) (b : ℝ) : Prop :=
  K.Feasible b ∧ ∀ J : Recommendation, J.Feasible b →
    K.receiverCost ≤ J.receiverCost ∧ K.senderCost b ≤ J.senderCost b

theorem twoPoint_optimal (hb : Bias b) : (twoPoint hb).Optimal b := by
  refine ⟨twoPoint_feasible hb, ?_⟩
  intro J hj
  rw [(twoPoint_costs hb).1, (twoPoint_costs hb).2]
  exact benchmark hj

/-- All optimal kernels have the same expected losses. No uniqueness
of the conditional recommendation lottery is asserted. -/
theorem optimal_costs {K : Recommendation} (hb : Bias b) (hk : K.Optimal b) :
    K.receiverCost = b * (1 - b) / 3 ∧
      K.senderCost b = b * (1 - b) / 3 + b ^ 2 := by
  have hlo := benchmark hk.1
  have hhi := hk.2 (twoPoint hb) (twoPoint_feasible hb)
  rw [(twoPoint_costs hb).1, (twoPoint_costs hb).2] at hhi
  exact ⟨le_antisymm hhi.1 hlo.1, le_antisymm hhi.2 hlo.2⟩

end Recommendation

end BinaryKernel

section CompareDirectAndPrivate

variable {Ω : Type*} {L R info : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T A : Ω → ℝ} {D : PublicTalk μ T} {P : ℝ → Measure Ω}
  {G : Set Ω} {b : ℝ}

/-- Compare an arbitrary optimal direct mediation rule to a conversation
with private random tapes and almost sure public stopping. -/
theorem PrivateCoins.strict_vs_optimal (C : PrivateCoins L R D)
    (W : TapeViews R D) (h : StateLaw μ T P) (hb : Bias b)
    (hk : ∀ᵐ v ∂μ, (D.known 0).post v = P (T v))
    (hpublic : ∀ n, (D.full n).info ≤ info)
    (hprivate : ∀ n, Measurable[(D.full n).info ⊔ R] ((D.stopped n).indicator A))
    (ha : TerminalOptimal μ info T A) (hG : ∀ᵐ w ∂μ, w ∈ G)
    (hopt : SenderOptimal R D G b A)
    (K : Recommendation) (hK : K.Optimal b) :
    K.receiverCost < (∫ v, receiverLoss (T v) (A v) ∂μ) ∧
      K.senderCost b < (∫ v, senderLoss b (T v) (A v) ∂μ) := by
  obtain ⟨hr, hs⟩ := Recommendation.optimal_costs hb hK
  rw [hr, hs]
  exact C.strict_private W h hb hk hpublic hprivate ha hG hopt

end CompareDirectAndPrivate

end FE188



namespace FE188

section QuantitativeCutoffs

/-- A choice of two interior cutoffs and positive tolerances for a fixed
bias. The lower cutoff is b minus δ. All tolerances are independent of
the conversation, its message spaces and its duration. -/
theorem gap_parameters {b : ℝ} (hb : Bias b) :
    ∃ x δ d : ℝ, b < x ∧ x < 2 * b ∧ 0 < δ ∧ δ < b ∧
      0 < d ∧ d ≤ 1 ∧ 3 * d ≤ δ ∧ 4 * d ≤ δ ^ 2 ∧ 9 * d ≤ δ ^ 3 ∧
      3 * δ < (b - x / 2) * ((1 / 2 - b) * (x - cut b)) := by
  let x := (1 + 4 * b) / 6
  have hbx : b < x := by dsimp [x]; linarith only [hb.2]
  have hx : x < 2 * b := by dsimp [x]; linarith only [hb.1]
  have hcut : cut b < x := by dsimp [cut, x]; linarith only [hb.1]
  let k := (b - x / 2) * ((1 / 2 - b) * (x - cut b))
  have hk : 0 < k := mul_pos (by linarith only [hx])
    (mul_pos (sub_pos.mpr hb.2) (sub_pos.mpr hcut))
  let δ := min (b / 2) (k / 4)
  have hδ : 0 < δ := lt_min (by linarith only [hb.1]) (by linarith only [hk])
  have hδb : δ < b := (min_le_left _ _).trans_lt (by linarith only [hb.1])
  have hδk : δ ≤ k / 4 := min_le_right _ _
  have hδ₁ : δ ≤ 1 := by linarith only [hδb, hb.2]
  have hδ₂ : δ ^ 2 ≤ δ := by
    linarith only [mul_le_mul_of_nonneg_left hδ₁ hδ.le]
  have hδ₃ : δ ^ 3 ≤ δ ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hδ₁ (sq_nonneg δ)]
  have hpos : 0 < δ ^ 3 := by positivity
  refine ⟨x, δ, δ ^ 3 / 9, hbx, hx, hδ, hδb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hpos]
  · linarith only [hδ₁, hδ₂, hδ₃]
  · linarith only [hpos, hδ₂, hδ₃]
  · linarith only [hpos, hδ₃]
  · linarith
  · change 3 * δ < k
    linarith only [hk, hδk]

namespace MomentMenu

variable (M : MomentMenu) {m q : ℝ → ℝ} {b : ℝ}

/-- A supporting slope at zero is close to b if the envelope is close
to the ideal value there. This uses the global quadratic upper bound,
so there is no need to choose a best plan at a null type. -/
theorem near_bounds {d t p r : ℝ} (hd : 0 ≤ d)
    (hnear : b ^ 2 - d ^ 2 ≤ M.value b 0) (ht : 0 ≤ t)
    (hbest : M.Best b t p r) :
    b - d ≤ p ∧ p ≤ b + 2 * t + d ∧
      r - 2 * b * p + b ^ 2 ≤ d ^ 2 + 2 * t * (p - b + d) ∧
      r - 2 * b * p + b ^ 2 ≤ (2 * t + d) ^ 2 := by
  obtain ⟨a, ha⟩ := M.has_slope b 0
  have hsq : (a - b) ^ 2 ≤ d ^ 2 := by
    linarith only [ha.lower (a - b), M.ideal_bound b (a - b), hnear]
  have hlo : b - d ≤ a := by
    by_contra hn
    have h₁ : 0 < b - d - a := by linarith only [hn]
    have h₂ : 0 < b + d - a := by linarith only [h₁, hd]
    linarith only [mul_pos h₁ h₂, hsq]
  have hline := ha.lower t
  rw [(M.at_best hbest).1] at hline
  have hsupport : b ^ 2 - d ^ 2 + 2 * t * (b - d) ≤ senderScore b t p r := by
    linarith only [hline, hnear, mul_le_mul_of_nonneg_left hlo ht]
  have hv : p ^ 2 ≤ r := (M.valid _ hbest.1).2.2
  have h := moment_control ht hd hv hsupport
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  unfold senderScore at hsupport
  linarith only [hsupport]

/-- Test the small-cutoff inequality at a positive type below d/2.
The estimate is uniform over all menus with the stated envelope slack. -/
theorem low_cutoff_bound {d y z : ℝ} (hd : 0 < d) (hy : 0 < y) (hy' : y ≤ 1)
    (hsmall : 4 * d ≤ (b - y) ^ 2)
    (hnear : b ^ 2 - d ^ 2 ≤ M.value b 0)
    (hic : ∀ᵐ t ∂prior, M.Best b t (m t) (q t))
    (hcap : ∀ᵐ t ∂prior, t < y →
      (b - y) ^ 2 * (z - m t) ≤ q t - 2 * b * m t + b ^ 2) :
    z ≤ b + 3 * d := by
  have hu : 0 < min y (d / 2) := lt_min hy (by linarith only [hd])
  obtain ⟨t, ht, htu, hbest, htest⟩ := prior_witness le_rfl hu
    ((min_le_left _ _).trans hy') (hic.and hcap)
  have hty : t < y := htu.trans_le (min_le_left _ _)
  have htd : t < d / 2 := htu.trans_le (min_le_right _ _)
  have hv := M.near_bounds hd.le hnear ht.le hbest
  have hsq : (2 * t + d) ^ 2 ≤ 4 * d ^ 2 := by
    have h₁ : 0 ≤ d - 2 * t := by linarith only [htd]
    have h₂ : 0 ≤ 3 * d + 2 * t := by linarith only [ht, hd]
    linarith only [mul_nonneg h₁ h₂]
  have h₁ := mul_le_mul_of_nonneg_right hsmall hd.le
  have h₂ : (b - y) ^ 2 * (z - m t) ≤ (b - y) ^ 2 * d := by
    linarith only [htest hty, hv.2.2.2, hsq, h₁]
  have hpos : 0 < (b - y) ^ 2 := by linarith only [hd, hsmall]
  have hdiff : z - m t ≤ d := by
    by_contra hn
    linarith only [h₂, mul_pos hpos (sub_pos.mpr (lt_of_not_ge hn))]
  linarith only [hdiff, hv.2.1, htd]

/-- Quantitative pooling on the lower interval. The first conclusion
also records the bounds needed outside the interval for the weighted
receiver test. The second is a conditional squared-error estimate. -/
theorem low_pooling {d δ z : ℝ} (hb : Bias b) (hδ : 0 < δ) (hδb : δ < b)
    (hd : 0 < d) (hd₁ : d ≤ 1) (hdδ : 3 * d ≤ δ)
    (hsmall : 4 * d ≤ δ ^ 2) (hsmall' : 9 * d ≤ δ ^ 3)
    (hnear : b ^ 2 - d ^ 2 ≤ M.value b 0)
    (hic : ∀ᵐ t ∂prior, M.Best b t (m t) (q t))
    (hdom : ∀ᵐ t ∂prior, t < b - δ → m t ≤ z)
    (hcap : ∀ᵐ t ∂prior, t < b - δ →
      (b - (b - δ)) ^ 2 * (z - m t) ≤ q t - 2 * b * m t + b ^ 2) :
    (∀ᵐ t ∂prior, b - δ ≤ m t ∧ m t ≤ 1 ∧ (t < b - δ → m t ≤ b + δ)) ∧
    (∀ᵐ t ∂prior, t < b - δ → q t - 2 * b * m t + b ^ 2 ≤ δ ^ 3) := by
  have hy : 0 < b - δ := sub_pos.mpr hδb
  have hy' : b - δ ≤ 1 := by linarith only [hδ, hb.2]
  have hsm : 4 * d ≤ (b - (b - δ)) ^ 2 := by
    rw [sub_sub_cancel]
    exact hsmall
  have hz := M.low_cutoff_bound hd hy hy' hsm hnear hic hcap
  constructor
  · filter_upwards [prior_unit, hic, hdom] with t ht hbest hle
    have hv := M.near_bounds hd.le hnear ht.1 hbest
    refine ⟨?_, (M.valid _ hbest.1).2.1, ?_⟩
    · linarith only [hv.1, hdδ, hd]
    · intro hty
      linarith only [hle hty, hz, hdδ]
  · filter_upwards [prior_unit, hic, hdom] with t ht hbest hle
    intro hty
    have hv := M.near_bounds hd.le hnear ht.1 hbest
    have hdiff : m t - b + d ≤ 4 * d := by linarith only [hle hty, hz]
    have h₁ := mul_le_mul_of_nonneg_left hdiff ht.1
    have h₂ := mul_le_mul_of_nonneg_right ht.2.le hd.le
    have h₃ := mul_le_mul_of_nonneg_left hd₁ hd.le
    linarith only [hv.2.2.1, h₁, h₂, h₃, hsmall']

/-- Scalar calculation for the upper-cutoff estimate. Keeping the
integrals opaque in this calculation avoids normalizing their definitions. -/
private theorem rise_from_moments (b x z p Q F₁ F₂ F₀ U : ℝ)
    (hU : U ≤ (0 + b) ^ 2)
    (he : 4 * Q + (2 * b - 2) * (1 / 2) - Q = U)
    (hval : F₀ = Q - (1 + x) / 2 * (1 / 2))
    (hsplit : F₀ = F₁ + F₂)
    (hlow : (x - 0) * (((x + 0) / 2 - (1 + x) / 2) * z) ≤ F₁)
    (hhigh : (1 - x) * (((1 + x) / 2 - (1 + x) / 2) * p) ≤ F₂) :
    (1 / 2 - b) * (x - (1 - 2 * b) / 3) ≤ x * (z - b) := by
  have hq : 3 * Q ≤ 1 - b + b ^ 2 := by linarith only [he, hU]
  have hl : -(x * z) / 2 ≤ F₁ := by linarith only [hlow]
  have hh : 0 ≤ F₂ := by linarith only [hhigh]
  linarith only [hq, hl, hh, hval, hsplit]

/-- Calibration and the sender envelope force a quantitative rise in
any level dominating the means below x. A supporting slope at the
midpoint of the remaining interval controls its entire contribution. -/
theorem high_cutoff_bound {x z : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hic : ∀ᵐ t ∂prior, M.Best b t (m t) (q t))
    (im : Integrable m prior) (iq : Integrable q prior)
    (itm : Integrable (fun t => t * m t) prior)
    (hopt : AffineOptimal m q) (hdom : ∀ᵐ t ∂prior, t < x → m t ≤ z) :
    (1 / 2 - b) * (x - cut b) ≤ x * (z - b) := by
  obtain ⟨hmean, hcal⟩ := affine_calibration im iq itm hopt
  exact M.calibrated_level hx hx' hic im iq itm hmean hcal hdom

end MomentMenu

/-- The low-state bounds control the error of the weighted integral
by δ. On the short strip immediately below b, the small factor b-t
alone suffices. Above b the lower bound on m controls the error. -/
theorem quantitative_weighted_lower {b x δ z : ℝ} {m : ℝ → ℝ}
    (hb : Bias b) (hx : 0 < x) (hx' : x ≤ 1) (hxb : x < 2 * b)
    (hδ : 0 < δ) (im : Integrable m prior)
    (itm : Integrable (fun t => t * m t) prior)
    (hbound : ∀ᵐ t ∂prior, b - δ ≤ m t ∧ m t ≤ 1 ∧
      (t < b - δ → m t ≤ b + δ))
    (hrise : (1 / 2 - b) * (x - cut b) ≤ x * (z - b)) :
    (b - x / 2) * ((1 / 2 - b) * (x - cut b)) - δ ≤
      ∫ t in Set.Ico (0 : ℝ) x, (b - t) * (z - m t) := by
  have hpt : ∀ᵐ t ∂prior, (t - b) * (b - z) - δ ≤ (b - t) * (z - m t) := by
    filter_upwards [prior_unit, hbound] with t ht hm
    have herr : (b - t) * (m t - b) ≤ δ := by
      rcases lt_or_ge t (b - δ) with hlow | hlow
      · have h₁ : 0 ≤ b - t := by linarith only [hlow, hδ]
        have h₂ : b - t ≤ 1 := by linarith only [hb.2, ht.1]
        have h₃ : m t - b ≤ δ := by linarith only [hm.2.2 hlow]
        linarith only [mul_le_mul_of_nonneg_left h₃ h₁,
          mul_le_mul_of_nonneg_right h₂ hδ.le]
      · rcases le_or_gt t b with htb | htb
        · have h₁ : b - t ≤ δ := by linarith only [hlow]
          have h₂ : m t - b ≤ 1 := by linarith only [hm.2.1, hb.1]
          exact (mul_le_of_le_one_right (sub_nonneg.mpr htb) h₂).trans h₁
        · have h₁ : t - b ≤ 1 := by linarith only [ht.2, hb.1]
          have h₂ : b - m t ≤ δ := by linarith only [hm.1]
          linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr htb.le),
            mul_le_mul_of_nonneg_right h₁ hδ.le]
    linarith only [herr]
  letI := finite_ico 0 x
  have i₁ : Integrable (fun t : ℝ => (t - b) * (b - z))
      (volume.restrict (Set.Ico (0 : ℝ) x)) :=
    integrable_ico_cont ((continuous_id'.sub continuous_const).mul continuous_const) 0 x
  have i₂ : Integrable (fun t : ℝ => (b - t) * (z - m t)) prior := by
    have hi : Integrable (fun t => b * z - b * m t - z * t + t * m t) prior :=
      (((integrable_const (b * z)).sub (im.const_mul b)).sub
        (integrable_prior_id.const_mul z)).add itm
    apply hi.congr
    exact Filter.Eventually.of_forall (fun t => by ring)
  have hμ := ico_le_prior (l := 0) le_rfl hx'
  have hi : Integrable (fun t : ℝ => (t - b) * (b - z) - δ)
      (volume.restrict (Set.Ico (0 : ℝ) x)) := i₁.sub (integrable_const _)
  have h := integral_mono_ae hi (i₂.mono_measure hμ)
    (hpt.filter_mono (ae_mono hμ))
  rw [integral_sub i₁ (integrable_const _), integral_ico_line hx.le,
    integral_ico_const hx.le] at h
  have hpos : 0 ≤ b - x / 2 := by linarith only [hxb]
  linarith only [h, mul_le_mul_of_nonneg_left hrise hpos,
    mul_le_mul_of_nonneg_right hx' hδ.le]

end QuantitativeCutoffs

end FE188





namespace FE188

section QuantitativeReceiver

variable {Ω : Type*} {info : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {P : ℝ → Measure Ω} {T A X Y Z : Ω → ℝ}
  {b c δ : ℝ}

/-- The amount by which the action falls below a given threshold. -/
def shortfall (c : ℝ) (A : Ω → ℝ) (v : Ω) : ℝ := max (c - A v) 0

theorem UnitRV.shortfall_unit (hA : UnitRV μ A) (hc : c ≤ 1) :
    UnitRV μ (shortfall c A) := by
  refine ⟨(measurable_const.sub hA.measurable).max measurable_const, ?_⟩
  filter_upwards [hA.bounds] with v hv
  exact ⟨le_max_right _ _, max_le (by linarith only [hc, hv.1]) zero_le_one⟩

/-- A gap δ between the ideal action and the threshold converts the
conditional quadratic error into a linear shortfall estimate. -/
theorem shortfall_penalty (hδ : 0 ≤ δ) (a b : ℝ) :
    δ * max (b - δ - a) 0 ≤ (a - b) ^ 2 := by
  rcases le_total (b - δ - a) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact sq_nonneg _
  · rw [max_eq_left h]
    linarith only [sq_nonneg (a - b + δ / 2), sq_nonneg δ]

theorem UnitRV.shift_product [IsFiniteMeasure μ] (hx : UnitRV μ X)
    (hy : UnitRV μ Y) (c : ℝ) :
    Integrable (fun v => (c - X v) * Y v) μ := by
  apply ((hy.integrable.const_mul c).sub (hx.mul hy).integrable).congr
  exact Filter.Eventually.of_forall (fun v => (sub_mul c (X v) (Y v)).symm)

variable [IsProbabilityMeasure μ]

/-- Receiver calibration in a form suitable for both the shortfall and
public cutoff tests. -/
theorem TerminalOptimal.shifted_product (ha : TerminalOptimal μ info T A)
    (ht : UnitRV μ T) (hy : Measurable[info] Y) (hu : UnitRV μ Y) (c : ℝ) :
    (∫ v, (c - T v) * Y v ∂μ) = ∫ v, (c - A v) * Y v ∂μ := by
  have hA := ha.unit ht
  simp only [sub_mul]
  rw [integral_sub (hu.integrable.const_mul c) (ht.mul hu).integrable,
    integral_sub (hu.integrable.const_mul c) (hA.mul hu).integrable,
    ha.product ht hy hu]

/-- A low-state bound on expected shortfall controls the shortfall
under the entire distribution. This argument uses calibration against
the shortfall itself and the elementary second-moment inequality. -/
theorem TerminalOptimal.shortfall_bound (ha : TerminalOptimal μ info T A)
    (ht : UnitRV μ T) (hc : c ≤ 1) (hδ : 0 < δ)
    (hsmall : (∫ v, ({w | T w < c} : Set Ω).indicator (shortfall c A) v ∂μ) ≤
      δ ^ 2) :
    (∫ v, shortfall c A v ∂μ) ≤ δ := by
  classical
  let S := {w | T w < c}
  let Y := shortfall c A
  have hs : MeasurableSet S := measurableSet_lt ht.measurable measurable_const
  have hY : UnitRV μ Y := (ha.unit ht).shortfall_unit hc
  have hy : Measurable[info] Y :=
    (measurable_const.sub ha.observed).max measurable_const
  have hpt : ∀ᵐ v ∂μ, (c - T v) * Y v ≤ S.indicator Y v := by
    filter_upwards [ht.bounds, hY.bounds] with v hv hw
    by_cases he : v ∈ S
    · rw [Set.indicator_of_mem he]
      exact mul_le_of_le_one_left hw.1 (by linarith only [hc, hv.1])
    · rw [Set.indicator_of_notMem he]
      have hle : c ≤ T v := le_of_not_gt he
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hw.1
  have he : (fun v => (c - A v) * Y v) = (fun v => Y v ^ 2) := by
    funext v
    dsimp only [Y, shortfall]
    rcases le_total (c - A v) 0 with h | h
    · rw [max_eq_right h]
      ring
    · rw [max_eq_left h]
      ring
  have hsq := integral_mono_ae (ht.shift_product hY c)
    (hY.indicator hs).integrable hpt
  rw [ha.shifted_product ht hy hY c, he] at hsq
  have h₂ : (∫ v, Y v ∂μ) ^ 2 ≤ δ ^ 2 :=
    hY.moments.2.2.trans (hsq.trans hsmall)
  exact (le_abs_self _).trans ((sq_le_sq.mp h₂).trans (abs_of_pos hδ).le)

/-- A uniform conditional mean-square bound on the lower interval
implies a bound on its contribution to the expected shortfall. -/
theorem StateLaw.low_shortfall (h : StateLaw μ T P) (hA : UnitRV μ A)
    (hb : Bias b) (hδ : 0 < δ)
    (herr : ∀ᵐ t ∂prior, t < b - δ →
      avg P (fun v => A v ^ 2) t - 2 * b * avg P A t + b ^ 2 ≤ δ ^ 3) :
    (∫ v, ({w | T w < b - δ} : Set Ω).indicator (shortfall (b - δ) A) v ∂μ) ≤
      δ ^ 2 := by
  classical
  let S := {w | T w < b - δ}
  let Y := shortfall (b - δ) A
  have hs : MeasurableSet S := measurableSet_lt h.measurable measurable_const
  have hc : b - δ ≤ 1 := by linarith only [hb.2, hδ]
  have hY : UnitRV μ Y := hA.shortfall_unit hc
  have hF := hY.indicator hs
  obtain ⟨_, hi, he⟩ := h.mix.split _ hF.integrable
  have hpt : ∀ᵐ t ∂prior, avg P (S.indicator Y) t ≤ δ ^ 2 := by
    filter_upwards [h.mix.prob, h.pins, h.mix.unit_components hA,
      h.mix.unit_components hF, herr] with t hp hpin hu hf ht
    letI : IsProbabilityMeasure (P t) := hp
    rcases lt_or_ge t (b - δ) with hlt | hge
    · have hbound : ∀ᵐ v ∂P t, δ * S.indicator Y v ≤ (A v - b) ^ 2 := by
        filter_upwards [hpin] with v hv
        have hw : v ∈ S := by
          change T v < b - δ
          rw [hv]
          exact hlt
        rw [Set.indicator_of_mem hw]
        exact shortfall_penalty hδ.le (A v) b
      have hineq := integral_mono_ae (hf.integrable.const_mul δ)
        (hu.quadratic b).1 hbound
      rw [integral_const_mul, (hu.quadratic b).2] at hineq
      have hupper := hineq.trans (ht hlt)
      rw [show δ ^ 3 = δ * δ ^ 2 by ring] at hupper
      exact le_of_mul_le_mul_left hupper hδ
    · have hz : S.indicator Y =ᵐ[P t] (fun _ => (0 : ℝ)) := by
        filter_upwards [hpin] with v hv
        have hw : v ∉ S := by
          change ¬ T v < b - δ
          rw [hv]
          exact not_lt.mpr hge
        exact Set.indicator_of_notMem hw _
      unfold avg
      rw [integral_congr_ae hz, integral_zero]
      exact sq_nonneg _
  have hle := integral_mono_ae hi (integrable_const (δ ^ 2)) hpt
  have hconst : (∫ _t, δ ^ 2 ∂prior) = δ ^ 2 := by
    rw [prior_ico, integral_ico_const zero_le_one]
    ring
  exact he.le.trans (hle.trans hconst.le)

/-- For every observable weight in the unit interval, the calibrated
weighted difference is at most twice the chosen tolerance. -/
theorem TerminalOptimal.weighted_ceiling (ha : TerminalOptimal μ info T A)
    (ht : UnitRV μ T) (hb : Bias b) (hδ : 0 < δ)
    (hshort : (∫ v, shortfall (b - δ) A v ∂μ) ≤ δ)
    (hy : Measurable[info] Y) (hu : UnitRV μ Y) :
    (∫ v, (b - T v) * Y v ∂μ) ≤ 2 * δ := by
  have hA := ha.unit ht
  have hc : b - δ ≤ 1 := by linarith only [hb.2, hδ]
  have hX := hA.shortfall_unit hc
  have hpt : ∀ᵐ v ∂μ, (b - A v) * Y v ≤ δ + shortfall (b - δ) A v := by
    filter_upwards [hu.bounds, hX.bounds] with v hv hw
    have hle : b - A v ≤ δ + shortfall (b - δ) A v := by
      unfold shortfall
      linarith only [le_max_left (b - δ - A v) (0 : ℝ)]
    exact (mul_le_mul_of_nonneg_right hle hv.1).trans
      (mul_le_of_le_one_right (add_nonneg hδ.le hw.1) hv.2)
  have hi : Integrable (fun v => δ + shortfall (b - δ) A v) μ :=
    (integrable_const _).add hX.integrable
  have h := integral_mono_ae (hA.shift_product hu b) hi hpt
  rw [integral_add (integrable_const _) hX.integrable] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  rw [ha.shifted_product ht hy hu b, two_mul]
  exact h.trans (add_le_add le_rfl hshort)

/-- Quantitative counterpart of the weighted receiver test. The public
variable may be obtained from a conversation of unbounded duration. -/
theorem StateLaw.weighted_upper (h : StateLaw μ T P)
    (ha : TerminalOptimal μ info T A) (hb : Bias b) (hδ : 0 < δ)
    (herr : ∀ᵐ t ∂prior, t < b - δ →
      avg P (fun v => A v ^ 2) t - 2 * b * avg P A t + b ^ 2 ≤ δ ^ 3)
    (hZ : UnitRV μ Z) (hvis : Measurable[info] Z) {x z : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hs : Separates μ T A Z x)
    (hz : ∀ᵐ t ∂prior, avg P Z t = z) :
    (∫ t in Set.Ico (0 : ℝ) x, (b - t) * (z - avg P A t)) ≤ 2 * δ := by
  have hA := ha.unit h.unit
  have hc : b - δ ≤ 1 := by linarith only [hb.2, hδ]
  have hsmall := h.low_shortfall hA hb hδ herr
  have hshort := ha.shortfall_bound h.unit hc hδ hsmall
  let Y : Ω → ℝ := fun v => max (Z v - A v) 0
  have hy : Measurable[info] Y := (hvis.sub ha.observed).max measurable_const
  have hu : UnitRV μ Y := by
    refine ⟨hy.mono ha.sub le_rfl, ?_⟩
    filter_upwards [hZ.bounds, hA.bounds] with v hv hw
    exact ⟨le_max_right _ _, max_le (by linarith only [hv.2, hw.1]) zero_le_one⟩
  rw [h.weighted_identity hA hZ hx hx' hs hz (h.unit.shift_product hu b)]
  exact ha.weighted_ceiling h.unit hb hδ hshort hy hu

end QuantitativeReceiver

end FE188



namespace FE188

section UniformSeparation

/-- Numerical parameters chosen before seeing any conversation or its
probability space. The two cutoffs are b - δ and x. -/
structure GapScales (b x δ d : ℝ) : Prop where
  above : b < x
  upper : x < 2 * b
  tolerance : 0 < δ
  interior : δ < b
  positive : 0 < d
  small : d ≤ 1
  linear : 3 * d ≤ δ
  quadratic : 4 * d ≤ δ ^ 2
  cubic : 9 * d ≤ δ ^ 3
  margin : 3 * δ < (b - x / 2) * ((1 / 2 - b) * (x - cut b))

theorem gap_scales {b : ℝ} (hb : Bias b) :
    ∃ x δ d : ℝ, GapScales b x δ d := by
  obtain ⟨x, δ, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
    gap_parameters hb
  exact ⟨x, δ, d, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩⟩

variable {Ω : Type*} {info : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ℝ → Measure Ω}
  {T A : Ω → ℝ} {b x δ d : ℝ}

/-- A quantitative contradiction using just two public cutoff variables.
The lower one bounds the action shortfall. The upper one gives a
weighted integral strictly larger than the resulting receiver bound. -/
theorem StateLaw.separated_gap (h : StateLaw μ T P)
    (ha : TerminalOptimal μ info T A) (hb : Bias b) (hg : GapScales b x δ d)
    (hc : CopyOptimal b P A)
    (hsep : ∀ y : ℝ, ∃ (z : ℝ) (Z : Ω → ℝ), Measurable[info] Z ∧
      UnitRV μ Z ∧ (∀ᵐ t ∂prior, avg P Z t = z) ∧ Separates μ T A Z y) :
    b * (1 - b) / 3 + d ^ 2 / 3 < ∫ v, receiverLoss (T v) (A v) ∂μ := by
  have hA := ha.unit h.unit
  obtain ⟨M, hic⟩ := h.copy_menu hA hc
  have im := (h.mix.split A hA.integrable).2.1
  have iq := (h.mix.split _ hA.square.integrable).2.1
  have itm := (h.mixed hA).1
  have hopt := h.affine_optimal ha
  obtain ⟨hmean, hcal⟩ := affine_calibration im iq itm hopt
  rw [h.receiver_loss ha, M.loss_identity hic im iq itm hmean hcal]
  apply lt_of_not_ge
  intro hle
  have hnear : b ^ 2 - d ^ 2 ≤ M.value b 0 := by linarith only [hle]
  obtain ⟨z, Z, hz, hZ, hav, hs⟩ := hsep (b - δ)
  have hlow := h.dominates hA hZ hs hav
  have hcap := h.small_estimate ha hZ hz (sub_lt_self b hg.tolerance) hs hav
  obtain ⟨hbound, herr⟩ := M.low_pooling hb hg.tolerance hg.interior
    hg.positive hg.small hg.linear hg.quadratic hg.cubic hnear hic hlow hcap
  obtain ⟨w, W, hw, hW, hav', hs'⟩ := hsep x
  have hx : 0 < x := (hg.tolerance.trans hg.interior).trans hg.above
  have hx' : x < 1 := by linarith only [hg.upper, hb.2]
  have hrise := M.high_cutoff_bound hx hx' hic im iq itm hopt
    (h.dominates hA hW hs' hav')
  have hfloor := quantitative_weighted_lower hb hx hx'.le hg.upper hg.tolerance
    im itm hbound hrise
  have hceil := h.weighted_upper ha hb hg.tolerance herr hW hw hx.le hx'.le hs' hav'
  have hcontra := hfloor.trans hceil
  linarith only [hcontra, hg.margin]

/-- Derive the quantitative comparison from the sender's two classes
of continuation comparisons. All public variables are constructed by
recursion and stopped using almost sure finiteness. -/
theorem RoundData.gap_of_retry (R : RoundData μ T) (h : StateLaw μ T P)
    (ha : TerminalOptimal μ info T A) (hb : Bias b) (hg : GapScales b x δ d)
    (hc : ∀ n, ∀ᵐ v ∂μ, CopyAt ((R.full n).post v) (R.known n).post b T A)
    (htower : ∀ n, ∀ᵐ s ∂prior, Mixes (P s) (P s) (R.known n).post)
    (hopt : ∀ n, RetryOptimal (R.sent n).info b P (R.known n).post A)
    (hpublic : ∀ n, (R.full n).info ≤ info)
    (htime : Measurable[info] R.time)
    (hact : ∀ n, Measurable[(R.full n).info] ((R.stopped n).indicator A)) :
    b * (1 - b) / 3 + d ^ 2 / 3 < ∫ v, receiverLoss (T v) (A v) ∂μ := by
  have hA := ha.unit h.unit
  let M := fun n => (R.known n).readout A
  have hm (n : ℕ) : Forecast (R.known n) A (M n) :=
    (R.known n).readout_forecast hA
  have hs (n : ℕ) : Forecast (R.sent n) A (M n) := by
    apply (hm n).unchanged_of_retry ((R.sent n).readout_forecast hA)
      (R.remembers n) hA
    exact h.retry_action hA (R.known n).mix (R.sent n).sub (htower n) (hopt n)
  exact h.separated_gap ha hb hg (hopt 0).copy
    (R.separator h hA hm hs hc ha.sub hpublic htime hact)

end UniformSeparation

section QuantitativePrivateComparison

variable {Ω : Type*} {L R info : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T A : Ω → ℝ} {D : PublicTalk μ T} {P : ℝ → Measure Ω}
  {G : Set Ω} {b x δ d : ℝ}

/-- A common lower bound for both players' loss increments above
optimal mediation. The scales depend only on the bias. All message
incentive restrictions and the public cutoff process are derived. -/
theorem PrivateCoins.quantitative_gap (C : PrivateCoins L R D)
    (W : TapeViews R D) (h : StateLaw μ T P) (hb : Bias b)
    (hg : GapScales b x δ d)
    (hk : ∀ᵐ v ∂μ, (D.known 0).post v = P (T v))
    (hpublic : ∀ n, (D.full n).info ≤ info)
    (hprivate : ∀ n, Measurable[(D.full n).info ⊔ R] ((D.stopped n).indicator A))
    (ha : TerminalOptimal μ info T A) (hG : ∀ᵐ w ∂μ, w ∈ G)
    (hopt : SenderOptimal R D G b A) :
    b * (1 - b) / 3 + d ^ 2 / 3 < (∫ v, receiverLoss (T v) (A v) ∂μ) ∧
    b * (1 - b) / 3 + b ^ 2 + d ^ 2 / 3 <
      (∫ v, senderLoss b (T v) (A v) ∂μ) := by
  obtain ⟨Z, hvis, he, hact⟩ := C.public_action h.unit ha hpublic hprivate
  have ha' := ha.replace_action hvis he
  have hA := ha.unit h.unit
  have hZ := ha'.unit h.unit
  have hcopy := C.copy_with_tape W h.unit hA hG hopt he
  have hretry := C.retry_with_tape W h hA hZ hG hopt he hk
  have htower : ∀ n, ∀ᵐ s ∂prior, Mixes (P s) (P s) (D.known n).post := by
    intro n
    filter_upwards [(D.policies_bayesian C.behavioral).at_type h hk] with s hs
    exact (hs.known n (Nat.zero_le n)).mix
  have htime : Measurable[info] D.time := D.time_visible.mono (iSup_le hpublic) le_rfl
  have hgap : b * (1 - b) / 3 + d ^ 2 / 3 <
      ∫ v, receiverLoss (T v) (Z v) ∂μ :=
    (D.rounds C.behavioral).gap_of_retry h ha' hb hg hcopy htower hretry
      hpublic htime hact
  have hrecv : (fun v => receiverLoss (T v) (Z v)) =ᵐ[μ]
      (fun v => receiverLoss (T v) (A v)) := by
    filter_upwards [he] with v hv
    rw [hv]
  rw [integral_congr_ae hrecv] at hgap
  refine ⟨hgap, ?_⟩
  rw [ha.sender_loss h.unit b]
  linarith only [hgap]

end QuantitativePrivateComparison

end FE188


namespace FE188

section StoppedInformation

variable {Ω : Type*} {m R U : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {T A X : Ω → ℝ} {S : Set Ω}

/-- An event belongs to this information field if its intersection
with S is observable in m. -/
def onEventInfo (m : MeasurableSpace Ω) (S : Set Ω)
    (hs : MeasurableSet[m] S) : MeasurableSpace Ω := by
  refine ⟨fun E => MeasurableSet[m] (S ∩ E), ?_, ?_, ?_⟩
  · rw [Set.inter_empty]
    exact MeasurableSet.empty
  · intro E he
    have heq : S ∩ Eᶜ = S \ (S ∩ E) := by
      ext v
      exact ⟨fun h => ⟨h.1, fun h' => h.2 h'.2⟩,
        fun h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩⟩
    rw [heq]
    exact hs.diff he
  · intro f hf
    rw [Set.inter_iUnion]
    exact MeasurableSet.iUnion hf

theorem le_onEventInfo (hs : MeasurableSet[m] S) : m ≤ onEventInfo m S hs := by
  intro E he
  exact hs.inter he

/-- A signal constant on S conveys no additional information there. -/
theorem constant_on_event (hs : MeasurableSet[m] S) {c : ℝ}
    (hx : ∀ v ∈ S, X v = c) : stateInfo X ≤ onEventInfo m S hs := by
  intro E he
  change ∃ B : Set ℝ, MeasurableSet B ∧ X ⁻¹' B = E at he
  obtain ⟨B, _, rfl⟩ := he
  change MeasurableSet[m] (S ∩ X ⁻¹' B)
  by_cases hc : c ∈ B
  · have heq : S ∩ X ⁻¹' B = S := by
      ext v
      refine ⟨fun h => h.1, fun hv => ⟨hv, ?_⟩⟩
      change X v ∈ B
      rw [hx v hv]
      exact hc
    rw [heq]
    exact hs
  · have heq : S ∩ X ⁻¹' B = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro v hv
      have h : X v ∈ B := hv.2
      rw [hx v hv.1] at h
      exact hc h
    rw [heq]
    exact @MeasurableSet.empty Ω m

/-- Restrict an observed function to an event on which its observations
are measurable in the smaller information field. -/
theorem indicator_onEvent (hs : MeasurableSet[m] S)
    (hx : Measurable[onEventInfo m S hs] X) :
    Measurable[m] (S.indicator X) := by
  classical
  intro B hb
  have htrace : MeasurableSet[m] (S ∩ X ⁻¹' B) := hx hb
  have he : (S.indicator X) ⁻¹' B = (S ∩ X ⁻¹' B) ∪
      (Sᶜ ∩ ((fun _ : Ω => (0 : ℝ)) ⁻¹' B)) := by
    ext v
    by_cases hv : v ∈ S <;> simp [hv]
  rw [he]
  exact htrace.union (hs.compl.inter (measurable_const hb))

namespace PublicTalk

variable (D : PublicTalk μ T)

/-- Information generated by the padded public transcript. -/
def publicInfo : MeasurableSpace Ω := ⨆ n : ℕ, (D.full n).info

/-- The receiver observes its own private data and the public transcript. -/
def finalInfo : MeasurableSpace Ω → MeasurableSpace Ω := by
  let pub := D.publicInfo
  exact fun r => pub ⊔ r

/-- After a public stop, both subsequent message coordinates are dummy
symbols. Their values may be different at different dates. -/
def Padded : Prop := ∀ n : ℕ, ∃ i j : ℝ, ∀ v ∈ D.stopped n,
  D.speak n v = i ∧ D.answer n v = j

theorem full_final (n : ℕ) :
    (D.full n).info ≤ D.finalInfo R := by
  have h : (D.full n).info ≤ D.publicInfo :=
    le_iSup (fun k => (D.full k).info) n
  exact h.trans le_sup_left

theorem final_sub (hr : R ≤ mΩ) : D.finalInfo R ≤ mΩ := by
  exact sup_le (iSup_le (fun n => (D.full n).sub)) hr

/-- Any information field containing the observations at n and every
signal constant on the stopped event contains each later public view. -/
theorem padded_full_le (hp : D.Padded) (n : ℕ)
    (hbase : (D.full n).info ≤ U)
    (hconst : ∀ X : Ω → ℝ, ∀ c : ℝ,
      (∀ v ∈ D.stopped n, X v = c) → stateInfo X ≤ U)
    (k : ℕ) : (D.full k).info ≤ U := by
  induction k with
  | zero =>
    rw [D.initial]
    exact bot_le
  | succ k ih =>
    rcases le_or_gt (k + 1) n with hkn | hnk
    · exact (D.full_monotone hkn).trans hbase
    · have hnk' : n ≤ k := Nat.le_of_lt_succ hnk
      obtain ⟨i, j, hij⟩ := hp k
      have hi := hconst (D.speak k) i
        (fun v hv => (hij v (D.increasing hnk' hv)).1)
      have hj := hconst (D.answer k) j
        (fun v hv => (hij v (D.increasing hnk' hv)).2)
      rw [D.both, D.first]
      exact sup_le (sup_le ih hi) hj

/-- On a history already stopped by n, no later public observations
are required to compute any terminal receiver response. -/
theorem padded_action (hp : D.Padded) (ha : Measurable[D.finalInfo R] A)
    (n : ℕ) : Measurable[(D.full n).info ⊔ R] ((D.stopped n).indicator A) := by
  have hl : (D.full n).info ≤ (D.full n).info ⊔ R := le_sup_left
  have hr : R ≤ (D.full n).info ⊔ R := le_sup_right
  have hs := hl _ (D.publicStop n)
  have hsub := le_onEventInfo hs
  have hfull := D.padded_full_le hp n (hl.trans hsub)
    (fun X c hx => constant_on_event hs (X := X) (c := c) hx)
  have hfinal : D.finalInfo R ≤ onEventInfo ((D.full n).info ⊔ R) (D.stopped n) hs :=
    sup_le (iSup_le hfull) (hr.trans hsub)
  exact indicator_onEvent hs (ha.mono hfinal le_rfl)

end PublicTalk

end StoppedInformation

section ReachedIncentives

variable {Ω : Type*} {L R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {T A : Ω → ℝ} {D : PublicTalk μ T}
  {G : Set Ω} {b : ℝ}

/-- Pulling information back along the unchanged play leaves it intact. -/
theorem unchanged_information (m : MeasurableSpace Ω) :
    MeasurableSpace.comap (fun v : Ω => v) m = m := by
  apply le_antisymm
  · intro E he
    change ∃ B : Set Ω, MeasurableSet[m] B ∧ (fun v : Ω => v) ⁻¹' B = E at he
    obtain ⟨B, hb, rfl⟩ := he
    exact hb
  · intro E he
    exact ⟨E, he, rfl⟩

/-- A receiver continuation described on the original private draws.
The map f gives the resulting play. It preserves the opening transcript
and the sender's entire private data, including the true state. The
receiver's subsequent messages use its own original tape and the
resulting public past only. The real terminal response Y is an independent
choice of the receiver. Only legal, terminating, finite-loss alternatives
are needed for this test. -/
structure ReceiverChoice {Ξ : Type*} (L R : MeasurableSpace Ξ)
    [base : MeasurableSpace Ξ] {ρ : Measure Ξ} {X : Ξ → ℝ}
    (D : PublicTalk ρ X) (G : Set Ξ) (k : ℕ) (v : Ξ)
    (f : Ξ → Ξ) (Y : Ξ → ℝ) : Prop where
  measurable : Measurable f
  history : ∀ᵐ w ∂(D.full k).post v, D.code k (f w) = D.code k w
  fixed_sender : ∀ᵐ w ∂(D.full k).post v, L ≤ pairInfo w (f w)
  messages : ∀ n, k ≤ n →
    Measurable[MeasurableSpace.comap f (D.full n).info ⊔ R]
      (fun w => D.answer n (f w))
  action : Measurable[MeasurableSpace.comap f D.publicInfo ⊔ R] Y
  legal : ∀ᵐ w ∂(D.full k).post v, f w ∈ G
  terminates : ∀ᵐ w ∂(D.full k).post v, f w ∈ D.stopped (D.time (f w))
  finite : Integrable (fun w => receiverLoss (X w) (Y w)) ((D.full k).post v)

/-- Receiver continuation incentives at all reached public histories.
The comparison includes changes to communication and changes to the
final response alone. The latter already suffice for the loss bound. -/
structure ReceiverBest {Ξ : Type*} (L R : MeasurableSpace Ξ)
    [base : MeasurableSpace Ξ] {ρ : Measure Ξ} {X : Ξ → ℝ}
    (D : PublicTalk ρ X) (G : Set Ξ) (A : Ξ → ℝ) : Prop where
  observed : Measurable[D.finalInfo R] A
  finite : Integrable (fun w => receiverLoss (X w) (A w)) ρ
  compares : ∀ k : ℕ, ∀ᵐ v ∂ρ, ∀ (f : Ξ → Ξ) (Y : Ξ → ℝ),
    ReceiverChoice L R D G k v f Y →
    (∫ w, receiverLoss (X w) (A w) ∂(D.full k).post v) ≤
      ∫ w, receiverLoss (X w) (Y w) ∂(D.full k).post v

/-- Necessary reached-history best-response tests for the two players.
Additional incentives against other deviations only restrict the class
of conversations to which the bound applies. -/
structure ReachedBest {Ξ : Type*} (L R : MeasurableSpace Ξ)
    [base : MeasurableSpace Ξ] {ρ : Measure Ξ} {X : Ξ → ℝ}
    (D : PublicTalk ρ X) (G : Set Ξ) (b : ℝ) (A : Ξ → ℝ) : Prop where
  sender : SenderOptimal R D G b A
  receiver : ReceiverBest L R D G A

/-- The receiver can retain every message and replace only its final
response. Applying the continuation inequalities at the empty history
therefore gives terminal optimality over all observed real actions. -/
theorem ReceiverBest.terminal [IsProbabilityMeasure μ]
    (hr : ReceiverBest L R D G A) (C : PrivateCoins L R D)
    (hG : ∀ᵐ w ∂μ, w ∈ G) : TerminalOptimal μ (D.finalInfo R) T A := by
  refine ⟨D.final_sub C.receiver.sub, hr.observed, hr.finite, ?_⟩
  intro Y hy hi
  obtain ⟨v, _, hroot, hbest⟩ := witness_on (show μ Set.univ ≠ 0 by simp)
    (D.root.and (hr.compares 0))
  have hchoice : ReceiverChoice L R D G 0 v (fun w => w) Y := by
    refine ⟨measurable_id, Filter.Eventually.of_forall (fun _ => rfl),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Filter.Eventually.of_forall (fun _ _ _ => Iff.rfl)
    · intro n _
      rw [unchanged_information]
      exact C.replies n
    · rw [unchanged_information]
      exact hy
    · rw [hroot]
      exact hG
    · rw [hroot]
      exact D.terminates
    · rw [hroot]
      exact hi
  have h := hbest _ _ hchoice
  rw [hroot] at h
  exact h

/-- The gap follows from the two players' reached-history incentive
tests. No separate optimality hypothesis on the terminal action or
public measurability hypothesis on that action is required. -/
theorem PrivateCoins.gap_at_reached [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure μ] {P : ℝ → Measure Ω} {x δ d : ℝ}
    (C : PrivateCoins L R D) (W : TapeViews R D)
    (h : StateLaw μ T P) (hb : Bias b) (hg : GapScales b x δ d)
    (hk : ∀ᵐ v ∂μ, (D.known 0).post v = P (T v))
    (hp : D.Padded) (hG : ∀ᵐ w ∂μ, w ∈ G) (hbest : ReachedBest L R D G b A) :
    b * (1 - b) / 3 + d ^ 2 / 3 < (∫ v, receiverLoss (T v) (A v) ∂μ) ∧
    b * (1 - b) / 3 + b ^ 2 + d ^ 2 / 3 <
      (∫ v, senderLoss b (T v) (A v) ∂μ) := by
  have ha := hbest.receiver.terminal C hG
  exact C.quantitative_gap W h hb hg hk (D.full_final (R := R))
    (D.padded_action hp hbest.receiver.observed) ha hG hbest.sender

end ReachedIncentives

end FE188






namespace FE188

/-- A public conversation, with the probability law and the regular
conditional laws of play supplied as part of its specification. The
state and two private information fields need not be discrete. The
legal set may restrict the available messages at each public history. -/
structure Conversation (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  law : Measure Ω
  probability : IsProbabilityMeasure law
  state : Ω → ℝ
  action : Ω → ℝ
  protocol : PublicTalk law state
  byState : ℝ → Measure Ω
  uniform : StateLaw law state byState
  initial : ∀ᵐ v ∂law, (protocol.known 0).post v = byState (state v)
  padded : protocol.Padded
  legal : Set Ω
  legal_ae : ∀ᵐ v ∂law, v ∈ legal
  senderData : MeasurableSpace Ω
  receiverData : MeasurableSpace Ω
  coins : @PrivateCoins Ω senderData receiverData mΩ law state protocol
  tapeViews : @TapeViews Ω receiverData mΩ law state protocol

namespace Conversation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (C : Conversation Ω)

/-- Reached-history incentive tests. All the sender alternatives in the
tests preserve the receiver's tape and use only private proposals and
past public messages. Receiver alternatives include terminal responses. -/
def Incentives (b : ℝ) : Prop :=
  ReachedBest C.senderData C.receiverData C.protocol C.legal b C.action

def receiverCost : ℝ := ∫ v, receiverLoss (C.state v) (C.action v) ∂C.law

def senderCost (b : ℝ) : ℝ := ∫ v, senderLoss b (C.state v) (C.action v) ∂C.law

theorem gap [MeasurableSingletonClass Ω] {b x δ d : ℝ} (hb : Bias b)
    (hg : GapScales b x δ d) (hc : C.Incentives b) :
    b * (1 - b) / 3 + d ^ 2 / 3 < C.receiverCost ∧
    b * (1 - b) / 3 + b ^ 2 + d ^ 2 / 3 < C.senderCost b := by
  letI : IsProbabilityMeasure C.law := C.probability
  exact C.coins.gap_at_reached C.tapeViews C.uniform hb hg C.initial
    C.padded C.legal_ae hc

theorem cost_difference (b : ℝ) (hc : C.Incentives b) :
    C.senderCost b = C.receiverCost + b ^ 2 := by
  letI : IsProbabilityMeasure C.law := C.probability
  have hr := hc.receiver.terminal C.coins C.legal_ae
  exact hr.sender_loss C.uniform.unit b

end Conversation

section Nonvacuity

/-- A lottery, including a private redraw, preserves constant payoffs. -/
theorem PathLottery.constant_expect {Ω : Type*} [MeasurableSpace Ω]
    (L : PathLottery Ω) (c : ℝ) : L.expect (fun _ => c) = c := by
  letI : IsProbabilityMeasure L.first := L.first_prob
  have he : avg L.draw (fun _ => c) =ᵐ[L.first] (fun _ => c) := by
    filter_upwards [L.draw_prob] with v hv
    letI : IsProbabilityMeasure (L.draw v) := hv
    simp [avg]
  rw [PathLottery.expect, integral_congr_ae he]
  simp

namespace Babbling

local instance uniform_prob : IsProbabilityMeasure prior := by
  constructor
  rw [prior_ico, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one]

/-- The public history carries no information in this example. -/
def blind : PublicView prior where
  post := fun _ => prior
  mix := by
    refine ⟨Filter.Eventually.of_forall (fun _ => inferInstance), ?_⟩
    intro F hi
    refine ⟨Filter.Eventually.of_forall (fun _ => hi), integrable_const _, ?_⟩
    simp [avg]
  info := ⊥
  sub := bot_le
  kernel := fun _ _ => measurable_const
  fixes := by
    intro F hf
    exact Filter.Eventually.of_forall (fun v => Filter.Eventually.of_forall
      (fun w => same_of_pair (show (⊥ : MeasurableSpace ℝ) ≤ pairInfo v w from bot_le) hf))

/-- The sender sees the state itself. -/
def point (t : ℝ) : Measure ℝ := Measure.dirac t

theorem point_mix (ρ : Measure ℝ) : Mixes ρ ρ point := by
  refine ⟨Filter.Eventually.of_forall (fun t => by unfold point; infer_instance), ?_⟩
  intro F hi
  have he : avg point F = F := by
    funext t
    simp [avg, point]
  rw [he]
  refine ⟨Filter.Eventually.of_forall ?_, hi, rfl⟩
  intro t
  simpa [point] using Recommendation.atom_integrable F 1 t

def informed : PublicView prior where
  post := point
  mix := point_mix prior
  info := inferInstance
  sub := le_rfl
  kernel := by
    intro E he
    have h : (fun v => point v E) = E.indicator (fun _ => (1 : ENNReal)) := by
      funext v
      exact Measure.dirac_apply' v he
    rw [h]
    exact measurable_const.indicator he
  fixes := by
    intro F _
    exact Filter.Eventually.of_forall (fun v => by simp [point])

def family : PosteriorFamily prior where
  member := fun V => V = blind ∨ V = informed
  probability := by
    rintro V (rfl | rfl) v
    · change IsProbabilityMeasure prior
      infer_instance
    · change IsProbabilityMeasure (Measure.dirac v)
      infer_instance
  tower := by
    rintro V U (rfl | rfl) (rfl | rfl) h
    · exact Filter.Eventually.of_forall (fun _ => blind.mix)
    · exact Filter.Eventually.of_forall (fun _ => informed.mix)
    · have hsub : informed.info ≤ pairInfo (0 : ℝ) 1 := h.trans bot_le
      have he : (1 : ℝ) = 0 := same_of_pair hsub
        (show Measurable[informed.info] (fun t : ℝ => t) from measurable_id)
      exact (one_ne_zero he).elim
    · exact Filter.Eventually.of_forall (fun v => point_mix (point v))

def mute : ℝ → ℝ := fun _ => 0

theorem mute_info : stateInfo mute = ⊥ := by
  apply le_antisymm _ bot_le
  exact stateInfo_le_of_measurable (L := ⊥)
    (show Measurable[(⊥ : MeasurableSpace ℝ)] mute from measurable_const)

theorem opening_info : informed.info = blind.info ⊔ stateInfo (fun t : ℝ => t) := by
  change (inferInstance : MeasurableSpace ℝ) = ⊥ ⊔ stateInfo (fun t : ℝ => t)
  have he : stateInfo (fun t : ℝ => t) = (inferInstance : MeasurableSpace ℝ) :=
    unchanged_information _
  rw [he]
  exact le_antisymm le_sup_right (sup_le bot_le le_rfl)

theorem message_info : blind.info = blind.info ⊔ stateInfo mute := by
  rw [mute_info]
  simp

/-- One uninformative simultaneous round, with stopping after that round. -/
def protocol : PublicTalk prior (fun t => t) where
  family := family
  full := fun _ => blind
  half := fun _ => blind
  known := fun _ => informed
  sent := fun _ => informed
  fullLaw := fun _ => Or.inl rfl
  halfLaw := fun _ => Or.inl rfl
  knownLaw := fun _ => Or.inr rfl
  sentLaw := fun _ => Or.inr rfl
  code := fun _ => mute
  speak := fun _ => mute
  answer := fun _ => mute
  initial := rfl
  root := Filter.Eventually.of_forall (fun _ => rfl)
  transcript := fun _ => mute_info.symm
  opening := fun _ => opening_info
  first := fun _ => message_info
  proposed := fun _ => opening_info
  both := fun _ => message_info
  stopped := fun n => { v : ℝ | 1 ≤ n }
  publicStop := by
    intro n
    change MeasurableSet[blind.info] { v : ℝ | 1 ≤ n }
    by_cases hn : 1 ≤ n
    · have he : { v : ℝ | 1 ≤ n } = Set.univ := by
        ext v
        exact ⟨fun _ => Set.mem_univ v, fun _ => hn⟩
      rw [he]
      exact @MeasurableSet.univ ℝ blind.info
    · have he : { v : ℝ | 1 ≤ n } = ∅ := by
        ext v
        exact ⟨fun h => (hn h).elim, fun h => False.elim h⟩
      rw [he]
      exact @MeasurableSet.empty ℝ blind.info
  increasing := fun _ _ hij _ hi => Nat.le_trans hi hij
  time := fun _ => 1
  time_visible := measurable_const
  terminates := Filter.Eventually.of_forall (fun _ => Nat.le_refl 1)

theorem independent : PrivateProduct (stateInfo (fun t : ℝ => t)) ⊥ prior := by
  intro B E _ he
  have heq (v : ℝ) : v ∈ E ↔ (0 : ℝ) ∈ E :=
    (show (⊥ : MeasurableSpace ℝ) ≤ pairInfo 0 v from bot_le) _ he
  by_cases h : (0 : ℝ) ∈ E
  · have hE : E = Set.univ := Set.eq_univ_of_forall (fun v => (heq v).mpr h)
    simp [Factors, hE]
  · have hE : E = ∅ := Set.eq_empty_of_forall_notMem (fun v hv => h ((heq v).mp hv))
    simp [Factors, hE]

def coins : PrivateCoins (stateInfo (fun t : ℝ => t)) ⊥ protocol where
  sender := Classical.choice (real_event_tests (X := fun t : ℝ => t) measurable_id)
  receiver := by
    have ht := real_event_tests (X := mute) measurable_const
    rw [mute_info] at ht
    exact Classical.choice ht
  state := le_rfl
  independent := independent
  speaks := fun _ => measurable_const
  replies := fun _ => measurable_const

def tapes : TapeViews ⊥ protocol where
  joint := fun _ => informed
  law := fun _ => Or.inr rfl
  information := by
    intro n
    change informed.info = informed.info ⊔ ⊥
    simp

def play : Conversation ℝ where
  law := prior
  probability := uniform_prob
  state := fun t => t
  action := fun _ => 1 / 2
  protocol := protocol
  byState := point
  uniform := ⟨measurable_id, point_mix prior,
    Filter.Eventually.of_forall (fun t => by simp [point])⟩
  initial := Filter.Eventually.of_forall (fun _ => rfl)
  padded := fun _ => ⟨0, 0, fun _ _ => ⟨rfl, rfl⟩⟩
  legal := Set.univ
  legal_ae := Filter.Eventually.of_forall (fun _ => Set.mem_univ _)
  senderData := stateInfo (fun t : ℝ => t)
  receiverData := ⊥
  coins := coins
  tapeViews := tapes

/-- Every receiver response in this protocol is constant, even when
paired with a change of its communication strategy. -/
theorem constant_response {k : ℕ} {v : ℝ} {f Y : ℝ → ℝ}
    (hc : ReceiverChoice (stateInfo (fun t : ℝ => t)) ⊥ protocol Set.univ k v f Y) :
    Y = fun _ => Y 0 := by
  have hp : protocol.publicInfo ≤ ⊥ := iSup_le (fun _ => le_rfl)
  funext w
  have hsub : MeasurableSpace.comap f protocol.publicInfo ≤ pairInfo 0 w := by
    intro E he
    change ∃ B : Set ℝ, MeasurableSet[protocol.publicInfo] B ∧ f ⁻¹' B = E at he
    obtain ⟨B, hb, rfl⟩ := he
    exact (hp.trans (show (⊥ : MeasurableSpace ℝ) ≤ pairInfo (f 0) (f w) from bot_le)) _ hb
  exact same_of_pair (sup_le hsub bot_le) hc.action

/-- An explicit conversation satisfies every stated incentive test for
all biases. Its receiver optimally chooses the unconditional mean. -/
theorem incentives (b : ℝ) : play.Incentives b := by
  change ReachedBest (stateInfo (fun t : ℝ => t)) ⊥ protocol Set.univ b
    (fun _ => 1 / 2)
  constructor
  · intro k
    refine Filter.Eventually.of_forall (fun v => ?_)
    intro law _
    refine Filter.Eventually.of_forall (fun w => ?_)
    change (∫ _u, senderLoss b w (1 / 2) ∂point w) ≤
      law.expect (fun _ => senderLoss b w (1 / 2))
    rw [law.constant_expect]
    simp [point]
  · refine ⟨measurable_const, ?_, ?_⟩
    · rw [prior_ico]
      exact integrable_ico_cont ((continuous_const.sub continuous_id').pow 2) 0 1
    · intro k
      refine Filter.Eventually.of_forall (fun v => ?_)
      intro f Y hc
      have he := constant_response hc
      change (∫ t, receiverLoss t (1 / 2) ∂prior) ≤ ∫ t, receiverLoss t (Y t) ∂prior
      rw [he]
      unfold receiverLoss
      rw [prior_ico, integral_cellCost 0 1 (1 / 2) zero_le_one,
        integral_cellCost 0 1 (Y 0) zero_le_one]
      unfold cellCost
      linarith only [sq_nonneg (Y 0 - 1 / 2)]

end Babbling

end Nonvacuity

end FE188




open FE188

universe u

/-- FE-188, attributed to Goltsman, Hörner, Pavlov and Squintani (2009).
For every admissible bias there is an optimal truthful and obedient
recommendation kernel. Both players' losses are minimized by this kernel.
The conversation model is nonempty. A strictly positive loss gap can be
chosen before specifying the conversation, its play space, its private
randomization or its stopping-time distribution. The conversation uses
public simultaneous messages with almost sure public stopping and the
reached-history incentive tests defined above. -/
theorem resolution (b : ℝ) (hb : Bias b) :
    (∃ K : Recommendation, K.Optimal b ∧
      (∀ t r : ℝ, K.report b t t ≤ K.report b t r) ∧
      K.receiverCost = b * (1 - b) / 3 ∧
      K.senderCost b = b * (1 - b) / 3 + b ^ 2) ∧
    (∀ K : Recommendation, K.Feasible b →
      K.senderCost b = K.receiverCost + b ^ 2 ∧
      b * (1 - b) / 3 ≤ K.receiverCost ∧
      b * (1 - b) / 3 + b ^ 2 ≤ K.senderCost b) ∧
    (∃ C : Conversation ℝ, C.Incentives b) ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (C : Conversation Ω), C.Incentives b →
        C.senderCost b = C.receiverCost + b ^ 2 ∧
        ∀ K : Recommendation, K.Optimal b →
          K.receiverCost + ε < C.receiverCost ∧
          K.senderCost b + ε < C.senderCost b := by
  refine ⟨⟨Recommendation.twoPoint hb, Recommendation.twoPoint_optimal hb,
    Recommendation.twoPoint_pointwise hb, Recommendation.twoPoint_costs hb⟩,
    ?_, ⟨Babbling.play, Babbling.incentives b⟩, ?_⟩
  · intro K hK
    exact ⟨(hK.1.sender_cost b).2, Recommendation.benchmark hK⟩
  · obtain ⟨x, δ, d, hg⟩ := gap_scales hb
    refine ⟨d ^ 2 / 3, div_pos (sq_pos_of_pos hg.positive) (by norm_num), ?_⟩
    intro Ω mΩ hΩ C hC
    refine ⟨C.cost_difference b hC, ?_⟩
    intro K hK
    obtain ⟨hr, hs⟩ := Recommendation.optimal_costs hb hK
    rw [hr, hs]
    exact C.gap hb hg hC

#print axioms resolution


