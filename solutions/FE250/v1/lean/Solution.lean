
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace FE250

abbrev Prob := Set.Icc (0 : ℝ) 1
abbrev Rule := Prob → Prob → Prob
abbrev Pair := ℕ × ℕ

/-- Zero-probability labels allow finite as well as countably infinite alphabets. -/
structure Law where
  mass : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : HasSum mass 1

/-- The two conditional signal laws of one expert. -/
structure Experiment where
  one : Law
  zero : Law

/-- The experiments may differ. The prior is chosen together with the laws. -/
structure World where
  prior : ℝ
  prior_pos : 0 < prior
  prior_lt : prior < 1
  first : Experiment
  second : Experiment

theorem ratio_mem (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / (a + b) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg ha (add_nonneg ha hb), ?_⟩
  by_cases h : a + b = 0
  · simp [h]
  · have hp : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    exact (div_le_iff₀ hp).2 (by linarith)

/-- On a null label the real division convention gives zero. -/
def report (μ l : ℝ) (E : Experiment) (i : ℕ) (hμ : 0 < μ) (hμ' : μ < 1) : Prob :=
  let a := μ ^ l * E.one.mass i
  let b := (1 - μ) ^ l * E.zero.mass i
  ⟨a / (a + b), ratio_mem a b
    (mul_nonneg (Real.rpow_pos_of_pos hμ l).le (E.one.nonneg i))
    (mul_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hμ') l).le (E.zero.nonneg i))⟩

/-- Joint masses of state and signals, using conditional independence. -/
def World.w1 (W : World) (x : Pair) : ℝ :=
  W.prior * (W.first.one.mass x.1 * W.second.one.mass x.2)

def World.w0 (W : World) (x : Pair) : ℝ :=
  (1 - W.prior) * (W.first.zero.mass x.1 * W.second.zero.mass x.2)

theorem World.w1_nonneg (W : World) (x : Pair) : 0 ≤ W.w1 x :=
  mul_nonneg W.prior_pos.le (mul_nonneg (W.first.one.nonneg x.1) (W.second.one.nonneg x.2))

theorem World.w0_nonneg (W : World) (x : Pair) : 0 ≤ W.w0 x :=
  mul_nonneg (sub_pos.mpr W.prior_lt).le
    (mul_nonneg (W.first.zero.nonneg x.1) (W.second.zero.nonneg x.2))

def World.mass (W : World) (x : Pair) : ℝ := W.w1 x + W.w0 x

def World.posterior (W : World) (x : Pair) : ℝ := W.w1 x / W.mass x

theorem World.posterior_mem (W : World) (x : Pair) :
    W.posterior x ∈ Set.Icc (0 : ℝ) 1 :=
  ratio_mem _ _ (W.w1_nonneg x) (W.w0_nonneg x)

def World.forecast (W : World) (l : ℝ) (f : Rule) (x : Pair) : ℝ :=
  (f (report W.prior l W.first x.1 W.prior_pos W.prior_lt)
     (report W.prior l W.second x.2 W.prior_pos W.prior_lt) : ℝ)

def cellLoss (a b t : ℝ) : ℝ := a * (t - 1) ^ 2 + b * t ^ 2

def World.risk (W : World) (g : Pair → ℝ) : ℝ :=
  ∑' x : Pair, cellLoss (W.w1 x) (W.w0 x) (g x)

def regret (l : ℝ) (f : Rule) (W : World) : ℝ :=
  W.risk (W.forecast l f) - W.risk W.posterior

def worst (l : ℝ) (f : Rule) : ℝ := ⨆ W : World, regret l f W

def R (l : ℝ) : ℝ := ⨅ f : Rule, worst l f

def IsVShaped (F : ℝ → ℝ) : Prop :=
  (¬ MonotoneOn F (Set.Icc (0 : ℝ) 1)) ∧
  (¬ AntitoneOn F (Set.Icc (0 : ℝ) 1)) ∧
  ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 1 → F y ≤ max (F x) (F z)

/-- The posterior minimizes the two state contributions even for a null pair. -/
theorem cell_loss_identity (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cellLoss a b t - cellLoss a b (a / (a + b)) =
      (a + b) * (t - a / (a + b)) ^ 2 := by
  unfold cellLoss
  by_cases h : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · field_simp
    ring

theorem World.cell_regret (W : World) (x : Pair) (t : ℝ) :
    cellLoss (W.w1 x) (W.w0 x) t - cellLoss (W.w1 x) (W.w0 x) (W.posterior x) =
      W.mass x * (t - W.posterior x) ^ 2 :=
  cell_loss_identity _ _ _ (W.w1_nonneg x) (W.w0_nonneg x)

theorem cell_loss_bounds (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cellLoss a b t ∧ cellLoss a b t ≤ a + b := by
  have h0 : 0 ≤ t := ht.1
  have h1 : t ≤ 1 := ht.2
  have ht2 : t ^ 2 ≤ t := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hs : (t - 1) ^ 2 ≤ 1 := by nlinarith
  exact ⟨add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _)),
    add_le_add (mul_le_of_le_one_right ha hs) (mul_le_of_le_one_right hb (ht2.trans h1))⟩

/-- A common forecast cannot beat the midpoint for both complementary posteriors. -/
theorem complementary_lower (p t : ℝ) :
    (p - 1 / 2) ^ 2 ≤ max ((t - p) ^ 2) ((t - (1 - p)) ^ 2) := by
  nlinarith [sq_nonneg (t - 1 / 2),
    le_max_left ((t - p) ^ 2) ((t - (1 - p)) ^ 2),
    le_max_right ((t - p) ^ 2) ((t - (1 - p)) ^ 2)]




/-- A two-label experiment, padded by null labels. -/
def coin (p : Prob) : Law where
  mass i := (if i = 0 then (p : ℝ) else 0) +
    (if i = 1 then 1 - (p : ℝ) else 0)
  nonneg := by
    intro i
    apply add_nonneg
    · split
      · exact p.property.1
      · exact le_rfl
    · split
      · exact sub_nonneg.mpr p.property.2
      · exact le_rfl
  total := by
    have h0 : HasSum (fun i : ℕ => if i = 0 then (p : ℝ) else 0) (p : ℝ) := by
      simpa only [eq_comm] using hasSum_ite_eq (0 : ℕ) (p : ℝ)
    have h1 : HasSum (fun i : ℕ => if i = 1 then 1 - (p : ℝ) else 0) (1 - (p : ℝ)) := by
      simpa only [eq_comm] using hasSum_ite_eq (1 : ℕ) (1 - (p : ℝ))
    have h := h0.add h1
    rw [show (p : ℝ) + (1 - (p : ℝ)) = 1 by ring] at h
    exact h

theorem coin_mass_zero (p : Prob) : (coin p).mass 0 = (p : ℝ) := by
  simp [coin]

def halfProb : Prob := ⟨1 / 2, by constructor <;> norm_num⟩

instance : Nonempty World :=
  ⟨⟨1 / 2, by norm_num, by norm_num,
    ⟨coin halfProb, coin halfProb⟩, ⟨coin halfProb, coin halfProb⟩⟩⟩

/-- Conditional independence preserves total mass on the countable product. -/
theorem Law.prod_hasSum (A B : Law) :
    HasSum (fun x : Pair => A.mass x.1 * B.mass x.2) 1 := by
  have hrow (i : ℕ) : HasSum (fun j : ℕ => A.mass i * B.mass j) (A.mass i) := by
    simpa only [mul_one] using B.total.mul_left (A.mass i)
  have ht (i : ℕ) : ∑' j : ℕ, A.mass i * B.mass j = A.mass i :=
    (hrow i).tsum_eq
  have hn : ∀ x : Pair, 0 ≤ A.mass x.1 * B.mass x.2 :=
    fun x => mul_nonneg (A.nonneg x.1) (B.nonneg x.2)
  have hs : Summable (fun x : Pair => A.mass x.1 * B.mass x.2) := by
    refine (summable_prod_of_nonneg hn).2 ⟨fun i => (hrow i).summable, ?_⟩
    simpa only [ht] using A.total.summable
  have h := hs.hasSum
  rw [hs.tsum_prod] at h
  simpa only [ht, A.total.tsum_eq] using h

theorem World.mass_nonneg (W : World) (x : Pair) : 0 ≤ W.mass x :=
  add_nonneg (W.w1_nonneg x) (W.w0_nonneg x)

theorem World.mass_hasSum (W : World) : HasSum W.mass 1 := by
  have h1 := (W.first.one.prod_hasSum W.second.one).mul_left W.prior
  have h0 := (W.first.zero.prod_hasSum W.second.zero).mul_left (1 - W.prior)
  have h := h1.add h0
  rw [show W.prior * 1 + (1 - W.prior) * 1 = 1 by ring] at h
  exact h

theorem World.forecast_mem (W : World) (l : ℝ) (f : Rule) (x : Pair) :
    W.forecast l f x ∈ Set.Icc (0 : ℝ) 1 :=
  (f (report W.prior l W.first x.1 W.prior_pos W.prior_lt)
     (report W.prior l W.second x.2 W.prior_pos W.prior_lt)).property

theorem World.loss_hasSum (W : World) (g : Pair → ℝ)
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun x => cellLoss (W.w1 x) (W.w0 x) (g x)) (W.risk g) := by
  have hb (x : Pair) := cell_loss_bounds (W.w1 x) (W.w0 x) (g x)
    (W.w1_nonneg x) (W.w0_nonneg x) (hg x)
  have hs : Summable (fun x => cellLoss (W.w1 x) (W.w0 x) (g x)) :=
    Summable.of_nonneg_of_le (fun x => (hb x).1) (fun x => (hb x).2)
      W.mass_hasSum.summable
  exact hs.hasSum

/-- The difference of expected losses is the convergent sum of squared posterior errors. -/
theorem regret_hasSum (l : ℝ) (f : Rule) (W : World) :
    HasSum (fun x => W.mass x * (W.forecast l f x - W.posterior x) ^ 2)
      (regret l f W) := by
  have h := (W.loss_hasSum (W.forecast l f) (W.forecast_mem l f)).sub
    (W.loss_hasSum W.posterior W.posterior_mem)
  change HasSum (fun x => cellLoss (W.w1 x) (W.w0 x) (W.forecast l f x) -
    cellLoss (W.w1 x) (W.w0 x) (W.posterior x)) (regret l f W) at h
  simpa only [World.cell_regret] using h

theorem regret_nonneg (l : ℝ) (f : Rule) (W : World) : 0 ≤ regret l f W := by
  rw [← (regret_hasSum l f W).tsum_eq]
  exact tsum_nonneg fun x => mul_nonneg (W.mass_nonneg x) (sq_nonneg _)

theorem cell_le_regret (l : ℝ) (f : Rule) (W : World) (x : Pair) :
    W.mass x * (W.forecast l f x - W.posterior x) ^ 2 ≤ regret l f W := by
  have h := regret_hasSum l f W
  rw [← h.tsum_eq]
  apply h.summable.le_tsum
  intros
  exact mul_nonneg (W.mass_nonneg _) (sq_nonneg _)

/-- A pointwise bound paid for by any unit-mass distribution suffices. -/
theorem regret_le_budget (l : ℝ) (f : Rule) (W : World) (B : ℝ)
    (g : Pair → ℝ) (hg : HasSum g 1)
    (h : ∀ x, W.mass x * (W.forecast l f x - W.posterior x) ^ 2 ≤ B * g x) :
    regret l f W ≤ B := by
  have hs := hg.mul_left B
  rw [mul_one] at hs
  have ht := regret_hasSum l f W
  rw [← ht.tsum_eq, ← hs.tsum_eq]
  exact ht.summable.tsum_le_tsum h hs.summable

theorem regret_le_one (l : ℝ) (f : Rule) (W : World) : regret l f W ≤ 1 := by
  refine regret_le_budget l f W 1 W.mass W.mass_hasSum ?_
  intro x
  rw [one_mul]
  apply mul_le_of_le_one_right (W.mass_nonneg x)
  have hf := W.forecast_mem l f x
  have hq := W.posterior_mem x
  have ha : 0 ≤ 1 + (W.forecast l f x - W.posterior x) := by
    linarith [hf.1, hq.2]
  have hb : 0 ≤ 1 - (W.forecast l f x - W.posterior x) := by
    linarith [hf.2, hq.1]
  nlinarith [mul_nonneg ha hb]

theorem regret_le_worst (l : ℝ) (f : Rule) (W : World) :
    regret l f W ≤ worst l f := by
  have hb : BddAbove (Set.range (regret l f)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨V, rfl⟩
    exact regret_le_one l f V
  exact le_ciSup hb W

theorem worst_nonneg (l : ℝ) (f : Rule) : 0 ≤ worst l f := by
  obtain ⟨W⟩ := (inferInstance : Nonempty World)
  exact (regret_nonneg l f W).trans (regret_le_worst l f W)

theorem R_lower (l B : ℝ) (h : ∀ f : Rule, B ≤ worst l f) : B ≤ R l := by
  letI : Nonempty Rule := ⟨fun _ _ => halfProb⟩
  exact le_ciInf h

theorem R_nonneg (l : ℝ) : 0 ≤ R l := R_lower l 0 (worst_nonneg l)

theorem R_upper (l B : ℝ) (f : Rule) (h : ∀ W, regret l f W ≤ B) : R l ≤ B := by
  have hb : BddBelow (Set.range (worst l)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact worst_nonneg l g
  have hw : worst l f ≤ B := ciSup_le h
  exact (ciInf_le hb f).trans hw

theorem R_le_quarter (l : ℝ) : R l ≤ 1 / 4 := by
  refine R_upper l (1 / 4) (fun _ _ => halfProb) ?_
  intro W
  refine regret_le_budget _ _ _ _ W.mass W.mass_hasSum ?_
  intro x
  have hq := W.posterior_mem x
  have hs : (1 / 2 - W.posterior x) ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]
  rw [mul_comm (1 / 4 : ℝ)]
  exact mul_le_mul_of_nonneg_left hs (W.mass_nonneg x)

/-- The report identities are valid even when both likelihoods vanish. -/
def reportDen (μ l : ℝ) (E : Experiment) (i : ℕ) : ℝ :=
  μ ^ l * E.one.mass i + (1 - μ) ^ l * E.zero.mass i

theorem report_split (μ l : ℝ) (E : Experiment) (i : ℕ)
    (hμ : 0 < μ) (hμ' : μ < 1) :
    reportDen μ l E i * (report μ l E i hμ hμ' : ℝ) = μ ^ l * E.one.mass i ∧
    reportDen μ l E i * (1 - (report μ l E i hμ hμ' : ℝ)) =
      (1 - μ) ^ l * E.zero.mass i := by
  let a := μ ^ l * E.one.mass i
  let b := (1 - μ) ^ l * E.zero.mass i
  have ha : 0 ≤ a := mul_nonneg (Real.rpow_pos_of_pos hμ l).le (E.one.nonneg i)
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hμ') l).le
    (E.zero.nonneg i)
  have h1 : (a + b) * (a / (a + b)) = a := by
    by_cases h : a + b = 0
    · have ha0 : a = 0 := by linarith
      rw [h, zero_mul, ha0]
    · rw [mul_comm (a + b), div_mul_cancel₀ _ h]
  change (a + b) * (a / (a + b)) = a ∧ (a + b) * (1 - a / (a + b)) = b
  refine ⟨h1, ?_⟩
  rw [mul_sub, mul_one, h1]
  ring

theorem combine_scaled {p l d e x y a b : ℝ} (hp : 0 < p)
    (hx : d * x = p ^ l * a) (hy : e * y = p ^ l * b) :
    d * e * (p ^ (1 - 2 * l) * (x * y)) = p * (a * b) := by
  have hr : p ^ (1 - 2 * l) * p ^ l * p ^ l = p := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp,
      show 1 - 2 * l + l + l = 1 by ring, Real.rpow_one]
  calc
    _ = p ^ (1 - 2 * l) * ((d * x) * (e * y)) := by ring
    _ = (p ^ (1 - 2 * l) * p ^ l * p ^ l) * (a * b) := by rw [hx, hy]; ring
    _ = _ := by rw [hr]

def World.rFirst (W : World) (l : ℝ) (x : Pair) : Prob :=
  report W.prior l W.first x.1 W.prior_pos W.prior_lt

def World.rSecond (W : World) (l : ℝ) (x : Pair) : Prob :=
  report W.prior l W.second x.2 W.prior_pos W.prior_lt

def agreeOne (a b : Prob) : ℝ := (a : ℝ) * (b : ℝ)

def agreeZero (a b : Prob) : ℝ := (1 - (a : ℝ)) * (1 - (b : ℝ))

theorem agreeOne_nonneg (a b : Prob) : 0 ≤ agreeOne a b :=
  mul_nonneg a.property.1 b.property.1

theorem agreeZero_nonneg (a b : Prob) : 0 ≤ agreeZero a b :=
  mul_nonneg (sub_nonneg.mpr a.property.2) (sub_nonneg.mpr b.property.2)

def World.factor (W : World) (l : ℝ) (x : Pair) : ℝ :=
  reportDen W.prior l W.first x.1 * reportDen W.prior l W.second x.2

theorem World.scaled_weights (W : World) (l : ℝ) (x : Pair) :
    W.factor l x * (W.prior ^ (1 - 2 * l) *
      agreeOne (W.rFirst l x) (W.rSecond l x)) = W.w1 x ∧
    W.factor l x * ((1 - W.prior) ^ (1 - 2 * l) *
      agreeZero (W.rFirst l x) (W.rSecond l x)) = W.w0 x := by
  have h := report_split W.prior l W.first x.1 W.prior_pos W.prior_lt
  have k := report_split W.prior l W.second x.2 W.prior_pos W.prior_lt
  exact ⟨combine_scaled W.prior_pos h.1 k.1,
    combine_scaled (sub_pos.mpr W.prior_lt) h.2 k.2⟩

/-- The common prior enters the posterior only with residual exponent 1 - 2l. -/
theorem World.posterior_from_reports (W : World) (l : ℝ) (x : Pair)
    (hp : 0 < W.mass x) :
    W.posterior x =
      (W.prior ^ (1 - 2 * l) * agreeOne (W.rFirst l x) (W.rSecond l x)) /
      (W.prior ^ (1 - 2 * l) * agreeOne (W.rFirst l x) (W.rSecond l x) +
       (1 - W.prior) ^ (1 - 2 * l) * agreeZero (W.rFirst l x) (W.rSecond l x)) := by
  obtain ⟨ha, hb⟩ := W.scaled_weights l x
  have hd : W.factor l x ≠ 0 := by
    intro h
    rw [h, zero_mul] at ha hb
    unfold World.mass at hp
    linarith
  unfold World.posterior World.mass
  rw [← ha, ← hb, ← mul_add, mul_div_mul_left _ _ hd]

def pool : Rule := fun a b =>
  ⟨agreeOne a b / (agreeOne a b + agreeZero a b),
    ratio_mem _ _ (agreeOne_nonneg a b) (agreeZero_nonneg a b)⟩

theorem pool_exact (W : World) (x : Pair) (hp : 0 < W.mass x) :
    W.forecast (1 / 2) pool x = W.posterior x := by
  have he : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
  change agreeOne (W.rFirst (1 / 2) x) (W.rSecond (1 / 2) x) /
    (agreeOne (W.rFirst (1 / 2) x) (W.rSecond (1 / 2) x) +
     agreeZero (W.rFirst (1 / 2) x) (W.rSecond (1 / 2) x)) = W.posterior x
  rw [W.posterior_from_reports (1 / 2) x hp, he]
  simp only [Real.rpow_zero, one_mul]

theorem R_half : R (1 / 2) = 0 := by
  refine le_antisymm (R_upper _ _ pool ?_) (R_nonneg _)
  intro W
  refine regret_le_budget _ _ _ _ W.mass W.mass_hasSum ?_
  intro x
  rcases (W.mass_nonneg x).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [pool_exact W x hp]
    simp

/-- Both experts can have the same two-label experiment in a lower-bound world. -/
def twin (μ : ℝ) (hμ : 0 < μ) (hμ' : μ < 1) (s t : Prob) : World :=
  ⟨μ, hμ, hμ', ⟨coin s, coin t⟩, ⟨coin s, coin t⟩⟩

theorem twin_le_worst (l : ℝ) (f : Rule) (μ : ℝ) (hμ : 0 < μ) (hμ' : μ < 1)
    (s t : Prob) (hs : 0 < (s : ℝ))
    (he : μ ^ l * (s : ℝ) = (1 - μ) ^ l * (t : ℝ)) :
    (μ * ((s : ℝ) * (s : ℝ)) + (1 - μ) * ((t : ℝ) * (t : ℝ))) *
      ((f halfProb halfProb : ℝ) - μ * ((s : ℝ) * (s : ℝ)) /
        (μ * ((s : ℝ) * (s : ℝ)) + (1 - μ) * ((t : ℝ) * (t : ℝ)))) ^ 2 ≤
      worst l f := by
  let W := twin μ hμ hμ' s t
  have hr : report μ l ⟨coin s, coin t⟩ 0 hμ hμ' = halfProb := by
    apply Subtype.ext
    change μ ^ l * (coin s).mass 0 /
      (μ ^ l * (coin s).mass 0 + (1 - μ) ^ l * (coin t).mass 0) = 1 / 2
    rw [coin_mass_zero, coin_mass_zero, ← he]
    have hu := mul_pos (Real.rpow_pos_of_pos hμ l) hs
    apply (div_eq_iff (add_pos hu hu).ne').2
    ring
  have hf : W.forecast l f (0, 0) = (f halfProb halfProb : ℝ) := by
    change (f (report μ l ⟨coin s, coin t⟩ 0 hμ hμ')
      (report μ l ⟨coin s, coin t⟩ 0 hμ hμ') : ℝ) = _
    rw [hr]
  have ha : W.w1 (0, 0) = μ * ((s : ℝ) * (s : ℝ)) := by
    change μ * ((coin s).mass 0 * (coin s).mass 0) = _
    rw [coin_mass_zero]
  have hb : W.w0 (0, 0) = (1 - μ) * ((t : ℝ) * (t : ℝ)) := by
    change (1 - μ) * ((coin t).mass 0 * (coin t).mass 0) = _
    rw [coin_mass_zero]
  have hc := (cell_le_regret l f W (0, 0)).trans (regret_le_worst l f W)
  simpa only [hf, World.posterior, World.mass, ha, hb] using hc

theorem paired_lower (a b t M : ℝ) (hm : 0 < a + b)
    (hf : (a + b) * (t - a / (a + b)) ^ 2 ≤ M)
    (hg : (b + a) * (t - b / (b + a)) ^ 2 ≤ M) :
    (a + b) * (a / (a + b) - 1 / 2) ^ 2 ≤ M := by
  have e : b / (a + b) = 1 - a / (a + b) := by
    apply eq_sub_of_add_eq
    rw [← add_div, add_comm b a, div_self hm.ne']
  rw [add_comm b a, e] at hg
  rcases le_max_iff.mp (complementary_lower (a / (a + b)) t) with h | h
  · exact (mul_le_mul_of_nonneg_left h hm.le).trans hf
  · exact (mul_le_mul_of_nonneg_left h hm.le).trans hg

/-- Nature may choose either the designated experiment or its state reversal. -/
theorem neutral_lower (l μ u : ℝ) (hμ : 0 < μ) (hμ' : μ < 1)
    (hu : 0 < u) (hu' : u ≤ 1) (he : μ ^ l * u = (1 - μ) ^ l) :
    (μ * (u * u) + (1 - μ)) *
      (μ * (u * u) / (μ * (u * u) + (1 - μ)) - 1 / 2) ^ 2 ≤ R l := by
  refine R_lower _ _ ?_
  intro f
  let s : Prob := ⟨u, hu.le, hu'⟩
  let t : Prob := ⟨1, zero_le_one, le_rfl⟩
  have hf := twin_le_worst l f μ hμ hμ' s t hu (by
    change μ ^ l * u = (1 - μ) ^ l * 1
    rw [mul_one, he])
  have hg := twin_le_worst l f (1 - μ) (sub_pos.mpr hμ') (by linarith) t s one_pos (by
    change (1 - μ) ^ l * 1 = (1 - (1 - μ)) ^ l * u
    rw [mul_one, sub_sub_cancel, he])
  simp only [s, t, mul_one, sub_sub_cancel] at hf hg
  exact paired_lower _ _ _ _ (add_pos (mul_pos hμ (mul_pos hu hu))
    (sub_pos.mpr hμ')) hf hg

theorem R_zero_lower : 1 / 16 ≤ R 0 := by
  refine le_trans ?_ (neutral_lower 0 (3 / 4) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [Real.rpow_zero]))
  norm_num

theorem R_one_lower : 1 / 48 ≤ R 1 := by
  refine le_trans ?_ (neutral_lower 1 (3 / 4) (1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [Real.rpow_one]))
  norm_num

theorem R_not_monotone : ¬ MonotoneOn R (Set.Icc (0 : ℝ) 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := halfProb.property
  have hh := h h0 hm hm.1
  linarith [R_half, R_zero_lower]

theorem R_not_antitone : ¬ AntitoneOn R (Set.Icc (0 : ℝ) 1) := by
  intro h
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := halfProb.property
  have hh := h hm h1 hm.2
  linarith [R_half, R_one_lower]




/-- Half log odds and the corresponding probability. -/
def logCoord (a b : ℝ) : ℝ := Real.log (a / b) / 2

def den (t : ℝ) : ℝ := 1 + Real.exp (2 * t)

def logistic (t : ℝ) : ℝ := Real.exp (2 * t) / den t

theorem den_pos (t : ℝ) : 0 < den t :=
  add_pos one_pos (Real.exp_pos _)

theorem logistic_pos (t : ℝ) : 0 < logistic t :=
  div_pos (Real.exp_pos _) (den_pos t)

theorem logistic_lt_one (t : ℝ) : logistic t < 1 := by
  unfold logistic
  apply (div_lt_iff₀ (den_pos t)).2
  unfold den
  linarith

theorem one_sub_logistic (t : ℝ) : 1 - logistic t = 1 / den t := by
  apply (eq_div_iff (den_pos t).ne').2
  rw [sub_mul, one_mul, logistic, div_mul_cancel₀ _ (den_pos t).ne']
  unfold den
  ring

theorem exp_logCoord (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.exp (2 * logCoord a b) = a / b := by
  rw [show 2 * logCoord a b = Real.log (a / b) by unfold logCoord; ring,
    Real.exp_log (div_pos ha hb)]

theorem logistic_ratio (t a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (he : Real.exp (2 * t) = a / b) : logistic t = a / (a + b) := by
  unfold logistic
  apply (div_eq_div_iff (den_pos t).ne' (add_pos ha hb).ne').2
  unfold den
  linarith only [(eq_div_iff hb.ne').mp he]

theorem logistic_neg (t : ℝ) : logistic (-t) = 1 - logistic t := by
  rw [one_sub_logistic]
  exact logistic_ratio (-t) 1 (Real.exp (2 * t)) one_pos (Real.exp_pos _) (by
    rw [mul_neg, Real.exp_neg, one_div])

theorem logistic_scaling {a b μ ν : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : 0 < μ) (hν : 0 < ν) (c : ℝ) :
    logistic (logCoord a b + c * logCoord μ ν) =
      μ ^ c * a / (μ ^ c * a + ν ^ c * b) := by
  apply logistic_ratio _ _ _ (mul_pos (Real.rpow_pos_of_pos hμ c) ha)
    (mul_pos (Real.rpow_pos_of_pos hν c) hb)
  rw [show 2 * (logCoord a b + c * logCoord μ ν) =
      2 * logCoord a b + Real.log (μ / ν) * c by unfold logCoord; ring,
    Real.exp_add, exp_logCoord a b ha hb, ← Real.rpow_def_of_pos (div_pos hμ hν),
    Real.div_rpow hμ.le hν.le, div_mul_div_comm, mul_comm a, mul_comm b]

def World.coord (W : World) : ℝ := logCoord W.prior (1 - W.prior)

theorem World.logistic_coord (W : World) : logistic W.coord = W.prior := by
  have h := sub_pos.mpr W.prior_lt
  rw [World.coord, logistic_ratio _ _ _ W.prior_pos h
    (exp_logCoord _ _ W.prior_pos h),
    show W.prior + (1 - W.prior) = 1 by ring, div_one]

/-- The center of each forecast interval is the actual posterior at that prior. -/
theorem World.posterior_logistic (W : World) (l : ℝ) (x : Pair)
    (hp : 0 < W.mass x)
    (ha : 0 < agreeOne (W.rFirst l x) (W.rSecond l x))
    (hb : 0 < agreeZero (W.rFirst l x) (W.rSecond l x)) :
    W.posterior x = logistic (logCoord (agreeOne (W.rFirst l x) (W.rSecond l x))
      (agreeZero (W.rFirst l x) (W.rSecond l x)) + (1 - 2 * l) * W.coord) := by
  rw [W.posterior_from_reports l x hp]
  exact (logistic_scaling ha hb W.prior_pos (sub_pos.mpr W.prior_lt) _).symm

/-- Neutral-report regret as a function of the residual exponent and prior. -/
def gap (a : ℝ) : ℝ := (a - 1) ^ 2 / (1 + a)

def neutralCost (c h : ℝ) : ℝ := gap (Real.exp (2 * (c * h))) / (4 * den h)

def NeutralCover (c B : ℝ) : Prop := ∀ h : ℝ, 0 ≤ h → neutralCost c h ≤ B

theorem scaled_gap_identity (a d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    (a / d + 1 / d) * (a / d / (a / d + 1 / d) - 1 / 2) ^ 2 =
      gap a / (4 * d) := by
  unfold gap
  rw [← add_div, add_comm (1 : ℝ) a]
  have h := add_pos ha one_pos
  field_simp <;> ring

/-- Every nonnegative log prior produces a feasible pair of lower-bound worlds. -/
theorem neutralCost_le_R (l h : ℝ) (hl : 0 ≤ l) (hh : 0 ≤ h) :
    neutralCost (1 - 2 * l) h ≤ R l := by
  let u := Real.exp (-(2 * h * l))
  have hu : 0 < u := Real.exp_pos _
  have hu' : u ≤ 1 := by
    have he : -(2 * h * l) ≤ 0 := neg_nonpos.mpr
      (mul_nonneg (mul_nonneg (by norm_num) hh) hl)
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr he
  have he : logistic h ^ l * u = (1 - logistic h) ^ l := by
    have e : Real.exp (2 * h) ^ l * u = 1 := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      unfold u
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [one_sub_logistic, logistic,
      Real.div_rpow (Real.exp_pos _).le (den_pos _).le,
      Real.div_rpow zero_le_one (den_pos _).le, Real.one_rpow,
      div_mul_eq_mul_div, e]
  have ha : logistic h * (u * u) = Real.exp (2 * ((1 - 2 * l) * h)) / den h := by
    unfold logistic u
    rw [div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add,
      show 2 * h + (-(2 * h * l) + -(2 * h * l)) = 2 * ((1 - 2 * l) * h) by ring]
  have H := neutral_lower l (logistic h) u (logistic_pos h) (logistic_lt_one h)
    hu hu' he
  rw [ha, one_sub_logistic, scaled_gap_identity _ _ (Real.exp_pos _) (den_pos h)] at H
  exact H

theorem R_covers_neutral (l : ℝ) (hl : 0 ≤ l) : NeutralCover (1 - 2 * l) (R l) :=
  fun h hh => neutralCost_le_R l h hl hh

/-- The half-weight is the unique zero throughout the pilot interval. -/
theorem R_pos_off_half (l : ℝ) (hl : 0 ≤ l) (hne : l ≠ 1 / 2) : 0 < R l := by
  refine lt_of_lt_of_le ?_ (neutralCost_le_R l 1 hl zero_le_one)
  have ht : Real.exp (2 * ((1 - 2 * l) * 1)) ≠ 1 := by
    intro he
    have he' := Real.exp_injective (he.trans Real.exp_zero.symm)
    exact hne (by linarith)
  unfold neutralCost gap
  exact div_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
    (add_pos one_pos (Real.exp_pos _))) (mul_pos (by norm_num) (den_pos _))

/-- The scalar lower bounds move outward on each side of the trough. -/
theorem neutralCost_order {c d h : ℝ} (hh : 0 ≤ h)
    (hcd : (0 ≤ c ∧ c ≤ d) ∨ (d ≤ c ∧ c ≤ 0)) :
    neutralCost c h ≤ neutralCost d h := by
  unfold neutralCost
  refine div_le_div_of_nonneg_right ?_ (mul_pos (by norm_num : (0 : ℝ) < 4) (den_pos h)).le
  let a := Real.exp (2 * (c * h))
  let b := Real.exp (2 * (d * h))
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have aux (x y : ℝ) (hxy : x ≤ y) :
      Real.exp (2 * (x * h)) ≤ Real.exp (2 * (y * h)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hxy hh) (by norm_num))
  have hz : Real.exp (2 * (0 * h)) = 1 := by simp
  have hprod : 0 ≤ (b - a) * ((1 + a) * (1 + b) - 4) := by
    rcases hcd with ⟨hc, hd⟩ | ⟨hd, hc⟩
    · have ha1 : 1 ≤ a := hz.ge.trans (aux 0 c hc)
      have hab : a ≤ b := aux c d hd
      have hb1 := ha1.trans hab
      refine mul_nonneg (sub_nonneg.mpr hab) ?_
      linarith only [ha1, hb1, mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
    · have ha1 : a ≤ 1 := (aux c 0 hc).trans hz.le
      have hba : b ≤ a := aux d c hd
      have hb1 := hba.trans ha1
      refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hba) ?_
      linarith only [ha1, hb1, mul_le_of_le_one_right ha.le hb1]
  change (a - 1) ^ 2 / (1 + a) ≤ (b - 1) ^ 2 / (1 + b)
  apply (div_le_div_iff₀ (add_pos one_pos ha) (add_pos one_pos hb)).2
  linarith only [hprod]

/-- The cutoff selects which of the three probability distributions pays for errors. -/
def cutoff : ℝ := Real.log (15 / 13) / 2

theorem cutoff_pos : 0 < cutoff := by
  unfold cutoff
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem exp_cutoff : Real.exp (2 * cutoff) = 15 / 13 := by
  rw [show 2 * cutoff = Real.log (15 / 13) by unfold cutoff; ring,
    Real.exp_log (by norm_num)]

def width (t : ℝ) : ℝ := Real.sqrt (den t)

theorem width_pos (t : ℝ) : 0 < width t := Real.sqrt_pos.2 (den_pos t)

theorem width_sq (t : ℝ) : width t ^ 2 = den t := Real.sq_sqrt (den_pos t).le

def radius (h s : ℝ) : ℝ :=
  if cutoff ≤ h then width h / width s
  else if cutoff ≤ -h then width (-h) / width (-s)
  else 1

theorem radius_pos (h s : ℝ) : 0 < radius h s := by
  unfold radius
  split
  · exact div_pos (width_pos _) (width_pos _)
  · split
    · exact div_pos (width_pos _) (width_pos _)
    · exact one_pos

theorem radius_neg (h s : ℝ) : radius (-h) (-s) = radius h s := by
  unfold radius
  by_cases hh : cutoff ≤ h
  · have hk : ¬ cutoff ≤ -h := by linarith [cutoff_pos]
    simp only [neg_neg, if_pos hh, if_neg hk]
  · simp only [neg_neg, if_neg hh]

theorem width_ratio_sq (h s : ℝ) :
    (width h / width s) ^ 2 = (1 - logistic s) / (1 - logistic h) := by
  rw [div_pow, width_sq, width_sq, one_sub_logistic, one_sub_logistic]
  have hh := den_pos h
  have hs := den_pos s
  field_simp

theorem width_neg_ratio_sq (h s : ℝ) :
    (width (-h) / width (-s)) ^ 2 = logistic s / logistic h := by
  rw [width_ratio_sq, logistic_neg, logistic_neg, sub_sub_cancel, sub_sub_cancel]

/-- The spending distribution depends on the prior, but not on the signal pair. -/
def World.charge (W : World) : Pair → ℝ :=
  if cutoff ≤ W.coord then
    (fun x => W.first.zero.mass x.1 * W.second.zero.mass x.2)
  else if cutoff ≤ -W.coord then
    (fun x => W.first.one.mass x.1 * W.second.one.mass x.2)
  else W.mass

theorem World.charge_nonneg (W : World) (x : Pair) : 0 ≤ W.charge x := by
  unfold World.charge
  split
  · exact mul_nonneg (W.first.zero.nonneg _) (W.second.zero.nonneg _)
  · split
    · exact mul_nonneg (W.first.one.nonneg _) (W.second.one.nonneg _)
    · exact W.mass_nonneg x

theorem World.charge_total (W : World) : HasSum W.charge 1 := by
  unfold World.charge
  split
  · exact W.first.zero.prod_hasSum W.second.zero
  · split
    · exact W.first.one.prod_hasSum W.second.one
    · exact W.mass_hasSum

theorem World.charge_eq (W : World) (x : Pair) (s : ℝ) (hp : 0 < W.mass x)
    (hq : W.posterior x = logistic s) :
    W.charge x = W.mass x * radius W.coord s ^ 2 := by
  have h1 : W.mass x * W.posterior x = W.w1 x := by
    unfold World.posterior
    rw [mul_comm, div_mul_cancel₀ _ hp.ne']
  have h0 : W.mass x * (1 - W.posterior x) = W.w0 x := by
    rw [mul_sub, mul_one, h1, World.mass]
    ring
  by_cases hh : cutoff ≤ W.coord
  · simp only [World.charge, radius, if_pos hh]
    rw [width_ratio_sq, ← hq, W.logistic_coord, ← mul_div_assoc, h0]
    apply (eq_div_iff (sub_pos.mpr W.prior_lt).ne').2
    unfold World.w0
    ring
  · by_cases hk : cutoff ≤ -W.coord
    · simp only [World.charge, radius, if_neg hh, if_pos hk]
      rw [width_neg_ratio_sq, ← hq, W.logistic_coord, ← mul_div_assoc, h1]
      apply (eq_div_iff W.prior_pos.ne').2
      unfold World.w1
      ring
    · simp [World.charge, radius, hh, hk]

/-- Scalar condition for two proposed priors and posterior coordinates. -/
def Fit (B h k s v : ℝ) : Prop :=
  |logistic s - logistic v| ≤ Real.sqrt B * (radius h s + radius k v)

def Overlap (c B : ℝ) : Prop :=
  ∀ h k s v : ℝ, s - v = c * (h - k) → Fit B h k s v

theorem Fit.swap {B h k s v : ℝ} (H : Fit B h k s v) : Fit B k h v s := by
  unfold Fit
  rw [abs_sub_comm, add_comm (radius k v)]
  exact H

theorem Fit.reflect {B h k s v : ℝ} (H : Fit B h k s v) :
    Fit B (-h) (-k) (-s) (-v) := by
  unfold Fit
  rw [logistic_neg, logistic_neg, radius_neg, radius_neg,
    show 1 - logistic s - (1 - logistic v) = logistic v - logistic s by ring,
    abs_sub_comm]
  exact H

theorem overlap_from_ordered (c B : ℝ)
    (H : ∀ h k s v : ℝ, k ≤ h → -h ≤ k → s - v = c * (h - k) → Fit B h k s v) :
    Overlap c B := by
  have sorted (h k s v : ℝ) (hh : k ≤ h) (he : s - v = c * (h - k)) :
      Fit B h k s v := by
    rcases le_total (-h) k with hk | hk
    · exact H h k s v hh hk he
    · have e := H (-k) (-h) (-v) (-s) (by linarith) (by linarith)
        (by linarith only [he])
      simpa only [neg_neg] using e.reflect.swap
  intro h k s v he
  rcases le_total k h with hk | hk
  · exact sorted h k s v hk he
  · exact (sorted k h v s hk (by linarith only [he])).swap

/-- A single deterministic selection for all candidate priors at a report pair. -/
def lowerEnd (c B u h : ℝ) : ℝ :=
  logistic (u + c * h) - Real.sqrt B * radius h (u + c * h)

theorem lowerEnd_le_one (c B u h : ℝ) : lowerEnd c B u h ≤ 1 := by
  unfold lowerEnd
  exact (sub_le_self _ (mul_nonneg (Real.sqrt_nonneg _) (radius_pos _ _).le)).trans
    (logistic_lt_one _).le

def bandPoint (c B u : ℝ) : Prob :=
  ⟨max 0 (⨆ h : ℝ, lowerEnd c B u h), le_max_left _ _,
    max_le zero_le_one (ciSup_le (lowerEnd_le_one c B u))⟩

theorem bandPoint_bound (c B u h : ℝ) (he : Overlap c B) :
    |(bandPoint c B u : ℝ) - logistic (u + c * h)| ≤
      Real.sqrt B * radius h (u + c * h) := by
  have hb : BddAbove (Set.range (lowerEnd c B u)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact lowerEnd_le_one c B u k
  have hlo : lowerEnd c B u h ≤ (bandPoint c B u : ℝ) := by
    change lowerEnd c B u h ≤ max 0 (⨆ k : ℝ, lowerEnd c B u k)
    exact (le_ciSup hb h).trans (le_max_right _ _)
  have hhi : (bandPoint c B u : ℝ) ≤ logistic (u + c * h) +
      Real.sqrt B * radius h (u + c * h) := by
    change max 0 (⨆ k : ℝ, lowerEnd c B u k) ≤ _
    refine max_le (add_nonneg (logistic_pos _).le
      (mul_nonneg (Real.sqrt_nonneg _) (radius_pos _ _).le)) (ciSup_le ?_)
    intro k
    have hfit := he k h (u + c * k) (u + c * h) (by ring)
    unfold Fit at hfit
    have hkh := (le_abs_self _).trans hfit
    unfold lowerEnd
    linarith only [hkh]
  unfold lowerEnd at hlo
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

theorem bandPoint_sq (c B u h : ℝ) (hB : 0 ≤ B) (he : Overlap c B) :
    ((bandPoint c B u : ℝ) - logistic (u + c * h)) ^ 2 ≤
      B * radius h (u + c * h) ^ 2 := by
  calc
    _ = |(bandPoint c B u : ℝ) - logistic (u + c * h)| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt B * radius h (u + c * h)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (bandPoint_bound c B u h he) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hB]

def bandRule (c B : ℝ) (a b : Prob) : Prob :=
  if 0 < agreeOne a b ∧ 0 < agreeZero a b then
    bandPoint c B (logCoord (agreeOne a b) (agreeZero a b))
  else pool a b

theorem pool_boundary (a b : Prob) (m n : ℝ) (hm : 0 < m)
    (h : ¬ (0 < agreeOne a b ∧ 0 < agreeZero a b)) :
    (pool a b : ℝ) = m * agreeOne a b / (m * agreeOne a b + n * agreeZero a b) := by
  change agreeOne a b / (agreeOne a b + agreeZero a b) = _
  rcases (agreeOne_nonneg a b).eq_or_lt with h0 | h1
  · simp only [← h0, mul_zero, zero_div]
  · have h0 : agreeZero a b = 0 := le_antisymm
      (le_of_not_gt (fun h' => h ⟨h1, h'⟩)) (agreeZero_nonneg a b)
    rw [h0, mul_zero, add_zero, add_zero, div_self h1.ne',
      div_self (mul_pos hm h1).ne']

/-- The scalar interval inequality suffices for all countable experiments. -/
theorem R_upper_overlap (l B : ℝ) (hB : 0 ≤ B) (he : Overlap (1 - 2 * l) B) :
    R l ≤ B := by
  refine R_upper l B (bandRule (1 - 2 * l) B) ?_
  intro W
  refine regret_le_budget _ _ _ _ W.charge W.charge_total ?_
  intro x
  have hb := mul_nonneg hB (W.charge_nonneg x)
  rcases (W.mass_nonneg x).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact hb
  let r := W.rFirst l x
  let t := W.rSecond l x
  change W.mass x * ((bandRule (1 - 2 * l) B r t : ℝ) - W.posterior x) ^ 2 ≤ _
  unfold bandRule
  by_cases hint : 0 < agreeOne r t ∧ 0 < agreeZero r t
  · rw [if_pos hint]
    let u := logCoord (agreeOne r t) (agreeZero r t)
    let s := u + (1 - 2 * l) * W.coord
    have hq : W.posterior x = logistic s := W.posterior_logistic l x hp hint.1 hint.2
    have hsq := bandPoint_sq (1 - 2 * l) B u W.coord hB he
    rw [hq, W.charge_eq x s hp hq]
    calc
      _ ≤ W.mass x * (B * radius W.coord s ^ 2) := mul_le_mul_of_nonneg_left hsq hp.le
      _ = _ := by ring
  · rw [if_neg hint]
    have hq : (pool r t : ℝ) = W.posterior x := by
      rw [W.posterior_from_reports l x hp]
      exact pool_boundary r t _ _ (Real.rpow_pos_of_pos W.prior_pos _) hint
    rw [hq, sub_self]
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using hb

/-- Comparing at each neutral prior avoids any requirement of an attained supremum. -/
theorem quasiconvex_from_overlap
    (H : ∀ c B : ℝ, -1 ≤ c → c ≤ 1 → 0 ≤ B → NeutralCover c B → Overlap c B)
    (x y z : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) :
    R y ≤ max (R x) (R z) := by
  rcases le_total y (1 / 2) with hy | hy
  · refine le_trans ?_ (le_max_left (R x) (R z))
    refine R_upper_overlap y (R x) (R_nonneg x) ?_
    refine H _ _ (by linarith) (by linarith) (R_nonneg x) ?_
    intro h hh
    exact (neutralCost_order (c := 1 - 2 * y) (d := 1 - 2 * x) hh
      (Or.inl ⟨by linarith, by linarith⟩)).trans (neutralCost_le_R x h hx hh)
  · refine le_trans ?_ (le_max_right (R x) (R z))
    refine R_upper_overlap y (R z) (R_nonneg z) ?_
    refine H _ _ (by linarith) (by linarith) (R_nonneg z) ?_
    intro h hh
    exact (neutralCost_order (c := 1 - 2 * y) (d := 1 - 2 * z) hh
      (Or.inr ⟨by linarith, by linarith⟩)).trans
        (neutralCost_le_R z h (by linarith) hh)




/-- Two elementary comparison lemmas used when clearing positive factors. -/
theorem cancel_right_pos {a b t : ℝ} (ht : 0 < t) (h : a * t ≤ b * t) : a ≤ b := by
  apply le_of_not_gt
  intro hab
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hab ht)

theorem le_of_sq_comparison {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  apply le_of_not_gt
  intro hab
  have hs : 0 < a + b := add_pos_of_pos_of_nonneg (lt_of_le_of_lt hb hab) hb
  linarith only [h, mul_pos (sub_pos.mpr hab) hs]

theorem le_of_eighth_comparison {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 8 ≤ b ^ 8) : a ≤ b := by
  apply le_of_sq_comparison hb
  apply le_of_sq_comparison (sq_nonneg b)
  apply le_of_sq_comparison (sq_nonneg (b ^ 2))
  calc
    _ = a ^ 8 := by ring
    _ ≤ b ^ 8 := h
    _ = _ := by ring

/-- The neutral bound with all its denominators cleared. -/
theorem NeutralCover.exp_bound {c B : ℝ} (H : NeutralCover c B) (d : ℝ) (hd : 0 ≤ d) :
    (Real.exp (2 * (c * d)) - 1) ^ 2 ≤ 4 * B * (den d * den (c * d)) := by
  have h := H d hd
  change (Real.exp (2 * (c * d)) - 1) ^ 2 / den (c * d) / (4 * den d) ≤ B at h
  have h1 := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (den_pos d))).mp h
  have h2 := (div_le_iff₀ (den_pos (c * d))).mp h1
  linarith only [h2]

/-- A weaker form which is especially useful near the symmetric prior. -/
theorem NeutralCover.half_exp_bound {c B : ℝ} (H : NeutralCover c B)
    (d : ℝ) (hd : 0 ≤ d) :
    (Real.exp (c * d) - 1) ^ 2 ≤ 4 * B * den d := by
  let a := Real.exp (c * d)
  have ha : 0 < a := Real.exp_pos _
  have h := H.exp_bound d hd
  have he : Real.exp (2 * (c * d)) = a * a := by
    rw [two_mul, Real.exp_add]
  have he' : den (c * d) = 1 + a * a := by rw [den, he]
  rw [he', he] at h
  change (a - 1) ^ 2 ≤ _
  apply cancel_right_pos (add_pos one_pos (mul_pos ha ha))
  linarith only [h, mul_nonneg (sq_nonneg (a - 1)) ha.le]

/-- The product of the two square roots at opposite posterior coordinates. -/
def widthProd (s v : ℝ) : ℝ := width s * width (-v)

theorem widthProd_pos (s v : ℝ) : 0 < widthProd s v :=
  mul_pos (width_pos _) (width_pos _)

theorem widthProd_sq (s v : ℝ) : widthProd s v ^ 2 = den s * den (-v) := by
  rw [widthProd, mul_pow, width_sq, width_sq]

theorem widthProd_bound (s v : ℝ) : 1 + Real.exp (s - v) ≤ widthProd s v := by
  apply le_of_sq_comparison (widthProd_pos s v).le
  rw [widthProd_sq, show Real.exp (s - v) = Real.exp s * Real.exp (-v) by
    rw [sub_eq_add_neg, Real.exp_add]]
  unfold den
  rw [two_mul s, two_mul (-v), Real.exp_add, Real.exp_add]
  linarith only [sq_nonneg (Real.exp s - Real.exp (-v))]

theorem posterior_gap_exact (s v : ℝ) :
    |logistic s - logistic v| * (den s * den (-v)) =
      |Real.exp (2 * (s - v)) - 1| := by
  have hv : logistic v = 1 / den (-v) := by
    simpa only [logistic_neg, sub_sub_cancel] using one_sub_logistic (-v)
  have he : (logistic s - logistic v) * (den s * den (-v)) =
      Real.exp (2 * (s - v)) - 1 := by
    rw [hv, logistic]
    calc
      _ = Real.exp (2 * s) * den (-v) - den s := by
        have hs := den_pos s
        have ht := den_pos (-v)
        field_simp <;> ring
      _ = _ := by
        rw [show 2 * (s - v) = 2 * s + 2 * (-v) by ring, Real.exp_add]
        unfold den
        ring
  rw [← he, abs_mul, abs_of_pos (mul_pos (den_pos s) (den_pos (-v)))]

theorem posterior_gap_width (s v : ℝ) :
    |logistic s - logistic v| * widthProd s v ≤ |Real.exp (s - v) - 1| := by
  apply cancel_right_pos (widthProd_pos s v)
  calc
    _ = |Real.exp (2 * (s - v)) - 1| := by
      rw [mul_assoc, ← pow_two, widthProd_sq, posterior_gap_exact]
    _ = |Real.exp (s - v) - 1| * (1 + Real.exp (s - v)) := by
      have he : Real.exp (2 * (s - v)) - 1 =
          (Real.exp (s - v) - 1) * (1 + Real.exp (s - v)) := by
        rw [two_mul, Real.exp_add]
        ring
      rw [he, abs_mul, abs_of_pos (add_pos one_pos (Real.exp_pos _))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (widthProd_bound s v) (abs_nonneg _)

theorem fit_of_width {B h k s v : ℝ} (hB : 0 ≤ B)
    (H : (Real.exp (s - v) - 1) ^ 2 ≤
      B * ((radius h s + radius k v) * widthProd s v) ^ 2) : Fit B h k s v := by
  have hp := mul_pos (add_pos (radius_pos h s) (radius_pos k v)) (widthProd_pos s v)
  have hb : |Real.exp (s - v) - 1| ≤
      Real.sqrt B * ((radius h s + radius k v) * widthProd s v) := by
    apply le_of_sq_comparison (mul_nonneg (Real.sqrt_nonneg B) hp.le)
    rw [sq_abs, mul_pow, Real.sq_sqrt hB]
    exact H
  unfold Fit
  apply cancel_right_pos (widthProd_pos s v)
  rw [mul_assoc (Real.sqrt B)]
  exact (posterior_gap_width s v).trans hb

/-- Opposite outer priors are covered by the neutral cost at half their separation. -/
theorem fit_opposite {c B h k s v : ℝ} (hB : 0 ≤ B) (H : NeutralCover c B)
    (hh : cutoff ≤ h) (hk : cutoff ≤ -k) (he : s - v = c * (h - k)) :
    Fit B h k s v := by
  let d := (h - k) / 2
  have hd : 0 ≤ d := by unfold d; linarith [cutoff_pos]
  have he1 : 2 * d = h - k := by unfold d; ring
  have he2 : 2 * (c * d) = s - v := by unfold d; linarith only [he]
  have hd1 : den d ≤ widthProd h k := by
    rw [den, he1]
    exact widthProd_bound h k
  have hd2 : den (c * d) ≤ widthProd s v := by
    rw [den, he2]
    exact widthProd_bound s v
  have hr : radius h s * radius k v * widthProd s v = widthProd h k := by
    have hk' : ¬ cutoff ≤ k := by linarith [cutoff_pos]
    have hs := width_pos s
    have hv := width_pos (-v)
    simp only [radius, ite_eq_left hh, ite_eq_right hk', ite_eq_left hk, widthProd]
    field_simp
  have ha : 4 * (widthProd h k * widthProd s v) ≤
      ((radius h s + radius k v) * widthProd s v) ^ 2 := by
    rw [← hr]
    linarith only [sq_nonneg ((radius h s - radius k v) * widthProd s v)]
  have hb := H.exp_bound d hd
  rw [he2] at hb
  apply fit_of_width hB
  calc
    _ ≤ 4 * B * (den d * den (c * d)) := hb
    _ ≤ 4 * B * (widthProd h k * widthProd s v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hd1 hd2 (den_pos _).le (widthProd_pos _ _).le)
        (mul_nonneg (by norm_num) hB)
    _ = B * (4 * (widthProd h k * widthProd s v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha hB

theorem radius_middle (h s : ℝ) (hh : h < cutoff) (hk : -cutoff < h) :
    radius h s = 1 := by
  have h1 : ¬ cutoff ≤ h := not_le_of_gt hh
  have h2 : ¬ cutoff ≤ -h := by linarith
  simp [radius, h1, h2]

theorem exp_neg_cutoff : Real.exp (-(2 * cutoff)) = 13 / 15 := by
  rw [Real.exp_neg, exp_cutoff]
  norm_num

/-- For two middle priors it suffices to test the full separation. -/
theorem fit_middle {c B h k s v : ℝ} (hc : -1 ≤ c) (hB : 0 ≤ B)
    (H : NeutralCover c B) (hh : h < cutoff) (hk : -cutoff < k) (hkh : k ≤ h)
    (he : s - v = c * (h - k)) : Fit B h k s v := by
  have hD : h - k ≤ 2 * cutoff := by linarith
  have hd : Real.exp (2 * (h - k)) ≤ (15 / 13) * (15 / 13) := by
    calc
      _ ≤ Real.exp (2 * cutoff + 2 * cutoff) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add, exp_cutoff]
  have hx : 13 / 15 ≤ Real.exp (s - v) := by
    rw [← exp_neg_cutoff]
    apply Real.exp_le_exp.mpr
    linarith only [he, hD, mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hkh)]
  have hd' : den (h - k) ≤ (1 + Real.exp (s - v)) ^ 2 := by
    unfold den
    linarith only [hd, hx, sq_nonneg (Real.exp (s - v))]
  have hw : den (h - k) ≤ widthProd s v ^ 2 :=
    hd'.trans (pow_le_pow_left₀ (add_pos one_pos (Real.exp_pos _)).le
      (widthProd_bound s v) 2)
  have hb := H.half_exp_bound (h - k) (sub_nonneg.mpr hkh)
  rw [← he] at hb
  apply fit_of_width hB
  rw [radius_middle h s hh (by linarith), radius_middle k v (by linarith) hk]
  calc
    _ ≤ 4 * B * den (h - k) := hb
    _ ≤ 4 * B * widthProd s v ^ 2 := mul_le_mul_of_nonneg_left hw
      (mul_nonneg (by norm_num) hB)
    _ = _ := by ring

/-- A weighted power inequality, including a zero second exponent. -/
def mixConst (j k : ℕ) : ℝ :=
  ((j : ℝ) + (k : ℝ)) ^ (j + k) / ((j : ℝ) ^ j * (k : ℝ) ^ k)

theorem mixConst_nonneg (j k : ℕ) : 0 ≤ mixConst j k := by
  unfold mixConst
  positivity

theorem mix_power (j k : ℕ) (x y : ℝ) (hj : 0 < j) (hx : 0 < x) (hy : 0 ≤ y) :
    mixConst j k * x ^ j * y ^ k ≤ (x + y) ^ (j + k) := by
  have hj' : 0 < (j : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have he : mixConst j 0 = 1 := by
      simp only [mixConst, Nat.cast_zero, add_zero, pow_zero, mul_one,
        div_self (pow_pos hj' j).ne']
    rw [he, one_mul, pow_zero, mul_one, add_zero]
    exact pow_le_pow_left₀ hx.le (by linarith) _
  have hk' : 0 < (k : ℝ) := by positivity
  have hxy : 0 < x + y := add_pos_of_pos_of_nonneg hx hy
  let u := ((j : ℝ) + k) * x / ((j : ℝ) * (x + y))
  let v := ((j : ℝ) + k) * y / ((k : ℝ) * (x + y))
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hsum : (j : ℝ) * (u - 1) + (k : ℝ) * (v - 1) = 0 := by
    unfold u v
    field_simp <;> ring
  have hlin (t : ℝ) : t ≤ Real.exp (t - 1) := by
    linarith only [Real.add_one_le_exp (t - 1)]
  have hprod : u ^ j * v ^ k ≤ 1 := by
    calc
      _ ≤ Real.exp (u - 1) ^ j * Real.exp (v - 1) ^ k :=
        mul_le_mul (pow_le_pow_left₀ hu (hlin u) j) (pow_le_pow_left₀ hv (hlin v) k)
          (pow_nonneg hv k) (pow_pos (Real.exp_pos _) j).le
      _ = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hsum, Real.exp_zero]
  have hr : mixConst j k * x ^ j * y ^ k / (x + y) ^ (j + k) = u ^ j * v ^ k := by
    simp only [mixConst, u, v, div_pow, mul_pow, pow_add]
    field_simp <;> ring
  have ht := (div_le_iff₀ (pow_pos hxy (j + k))).mp (hr.le.trans hprod)
  simpa only [one_mul] using ht

theorem den_power (n j : ℕ) (t : ℝ) (hj : 0 < j) (hjn : j ≤ n) :
    mixConst j (n - j) * Real.exp (2 * (j : ℝ) * t) ≤ den t ^ n := by
  have h := mix_power j (n - j) (Real.exp (2 * t)) 1 hj (Real.exp_pos _) zero_le_one
  rw [one_pow, mul_one, Nat.add_sub_of_le hjn, add_comm (Real.exp (2 * t)) 1] at h
  rw [show 2 * (j : ℝ) * t = (j : ℝ) * (2 * t) by ring, Real.exp_nat_mul]
  exact h

/-- The three choices of powers leave only the prior separation in the bound. -/
def rowCoeff (m j i : ℕ) (Z W : ℝ) : ℝ :=
  mixConst 6 2 * Z ^ 3 * W * mixConst j (5 - j) * mixConst i (m - i)

structure PowerRow where
  j : ℕ
  i : ℕ
  level : ℝ
  jpos : 0 < j
  jle : j ≤ 5
  ipos : 0 < i
  ile : i ≤ 7
  total : (j : ℝ) + (i : ℝ) = 8
  outer : 256 * level ≤ rowCoeff 7 j i (15 / 13) (28 / 13)
  mixed : 256 * level ≤ rowCoeff 8 j i (13 / 15) 1

def rowNegative : PowerRow :=
  ⟨2, 6, 593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [rowCoeff, mixConst], by norm_num [rowCoeff, mixConst]⟩

def rowCentral : PowerRow :=
  ⟨3, 5, 1315, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [rowCoeff, mixConst], by norm_num [rowCoeff, mixConst]⟩

def rowPositive : PowerRow :=
  ⟨5, 3, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [rowCoeff, mixConst], by norm_num [rowCoeff, mixConst]⟩

def tailFactor (D : ℝ) : ℝ := 1 + 13 / 15 * Real.exp (-(2 * D))

theorem tailFactor_pos (D : ℝ) : 0 < tailFactor D := by
  unfold tailFactor
  positivity

theorem tailFactor_one (D : ℝ) : 1 ≤ tailFactor D := by
  unfold tailFactor
  exact le_add_of_nonneg_right (by positivity)

def sideScale (j : ℕ) (D t : ℝ) : ℝ :=
  Real.exp (6 * D + 2 * (j : ℝ) * t) * tailFactor D ^ 3

theorem sideScale_pos (j : ℕ) (D t : ℝ) : 0 < sideScale j D t :=
  mul_pos (Real.exp_pos _) (pow_pos (tailFactor_pos D) 3)

def pairLoad (h k s v : ℝ) : ℝ :=
  (radius h s + radius k v) * (den s * den (-v))

theorem pairLoad_pos (h k s v : ℝ) : 0 < pairLoad h k s v :=
  mul_pos (add_pos (radius_pos _ _) (radius_pos _ _)) (mul_pos (den_pos _) (den_pos _))

theorem fit_of_eighth {B h k s v : ℝ} (hB : 0 ≤ B)
    (H : |Real.exp (2 * (s - v)) - 1| ^ 8 ≤ B ^ 4 * pairLoad h k s v ^ 8) :
    Fit B h k s v := by
  unfold Fit
  apply cancel_right_pos (mul_pos (den_pos s) (den_pos (-v)))
  rw [posterior_gap_exact, mul_assoc (Real.sqrt B)]
  change |Real.exp (2 * (s - v)) - 1| ≤ Real.sqrt B * pairLoad h k s v
  apply le_of_eighth_comparison (mul_nonneg (Real.sqrt_nonneg B) (pairLoad_pos _ _ _ _).le)
  have hs : Real.sqrt B ^ 8 = B ^ 4 := by
    calc
      _ = (Real.sqrt B ^ 2) ^ 4 := by ring
      _ = _ := by rw [Real.sq_sqrt hB]
  rw [mul_pow, hs]
  exact H

theorem den_tail_bound (h k Z : ℝ) (hz : Z ≤ 15 / 13) (hk : Z ≤ Real.exp (2 * k)) :
    Z * Real.exp (2 * (h - k)) * tailFactor (h - k) ≤ den h := by
  have hu : Real.exp (2 * (h - k)) * Real.exp (-(2 * (h - k))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hu' := congrArg (fun x : ℝ => Z * x) hu
  unfold tailFactor den
  rw [show 2 * h = 2 * (h - k) + 2 * k by ring, Real.exp_add]
  linarith only [hu', hz, mul_le_mul_of_nonneg_left hk (Real.exp_pos (2 * (h - k))).le]

theorem den_neg_eighth (v : ℝ) :
    den (-v) ^ 8 = den v ^ 8 * Real.exp (-(16 * v)) := by
  have he : den (-v) = den v * Real.exp (-(2 * v)) := by
    unfold den
    rw [mul_neg, add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  rw [he, mul_pow, ← Real.exp_nat_mul,
    show ((8 : ℕ) : ℝ) * (-(2 * v)) = -(16 * v) by norm_num <;> ring]

theorem radius_upper_sq (h s : ℝ) (hh : cutoff ≤ h) :
    radius h s ^ 2 * den s = den h := by
  rw [radius, ite_eq_left hh, div_pow, width_sq, width_sq, div_mul_cancel₀ _ (den_pos s).ne']

theorem PowerRow.exp_identity (r : PowerRow) (D s v : ℝ) :
    Real.exp (2 * D) ^ 3 * Real.exp (2 * (r.j : ℝ) * s) *
      Real.exp (2 * (r.i : ℝ) * v) * Real.exp (-(16 * v)) =
      Real.exp (6 * D + 2 * (r.j : ℝ) * (s - v)) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply congrArg Real.exp
  have hij : (r.j : ℝ) * v + (r.i : ℝ) * v = 8 * v := by rw [← add_mul, r.total]
  norm_num
  linarith only [hij]

/-- Eliminate the common report coordinate by using complementary exponents. -/
theorem PowerRow.lower (r : PowerRow) (h k s v : ℝ) (m : ℕ) (Z W : ℝ)
    (hh : cutoff ≤ h) (hm : 7 ≤ m) (hZ : 0 ≤ Z) (hW : 0 ≤ W)
    (hz : Z ≤ 15 / 13) (hk : Z ≤ Real.exp (2 * k))
    (hv : W * den v ^ m ≤ radius k v ^ 2 * den v ^ 8)
    (hc : 256 * r.level ≤ rowCoeff m r.j r.i Z W) :
    256 * r.level * sideScale r.j (h - k) (s - v) ≤ pairLoad h k s v ^ 8 := by
  let D := h - k
  have hd : 0 ≤ Z * Real.exp (2 * D) * tailFactor D :=
    mul_nonneg (mul_nonneg hZ (Real.exp_pos _).le) (tailFactor_pos _).le
  have hs := den_power 5 r.j s r.jpos r.jle
  have ht := den_power m r.i v r.ipos (r.ile.trans hm)
  have hxs := mul_le_mul (pow_le_pow_left₀ hd (den_tail_bound h k Z hz hk) 3) hs
    (mul_nonneg (mixConst_nonneg _ _) (Real.exp_pos _).le) (pow_pos (den_pos h) 3).le
  have hxv := (mul_le_mul_of_nonneg_left ht hW).trans hv
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hxs (mixConst_nonneg 6 2)) hxv
    (mul_nonneg hW (mul_nonneg (mixConst_nonneg _ _) (Real.exp_pos _).le))
    (mul_nonneg (mixConst_nonneg _ _)
      (mul_nonneg (pow_pos (den_pos h) 3).le (pow_pos (den_pos s) 5).le))
  have hprod' := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-(16 * v))).le
  have hfold : rowCoeff m r.j r.i Z W * sideScale r.j D (s - v) =
      mixConst 6 2 * ((Z * Real.exp (2 * D) * tailFactor D) ^ 3 *
        (mixConst r.j (5 - r.j) * Real.exp (2 * (r.j : ℝ) * s))) *
        (W * (mixConst r.i (m - r.i) * Real.exp (2 * (r.i : ℝ) * v))) *
        Real.exp (-(16 * v)) := by
    unfold rowCoeff sideScale
    rw [← r.exp_identity D s v]
    ring
  have hmain := hfold.le.trans hprod'
  have h6 : den h ^ 3 * den s ^ 5 = radius h s ^ 6 * den s ^ 8 := by
    calc
      _ = (radius h s ^ 2 * den s) ^ 3 * den s ^ 5 := by rw [radius_upper_sq h s hh]
      _ = _ := by ring
  rw [h6] at hmain
  have hmix := mix_power 6 2 (radius h s) (radius k v) (by norm_num)
    (radius_pos h s) (radius_pos k v).le
  have hlo := mul_le_mul_of_nonneg_right hmix
    (pow_pos (mul_pos (den_pos s) (den_pos (-v))) 8).le
  refine (mul_le_mul_of_nonneg_right hc (sideScale_pos r.j D (s - v)).le).trans ?_
  refine hmain.trans ?_
  unfold pairLoad
  rw [mul_pow (radius h s + radius k v)]
  refine le_trans ?_ hlo
  rw [mul_pow (den s), den_neg_eighth]
  exact le_of_eq (by ring)

theorem PowerRow.uniform (r : PowerRow) (h k s v : ℝ) (hh : cutoff ≤ h)
    (hk : -cutoff < k) :
    256 * r.level * sideScale r.j (h - k) (s - v) ≤ pairLoad h k s v ^ 8 := by
  by_cases hku : cutoff ≤ k
  · have hexp : 15 / 13 ≤ Real.exp (2 * k) := by
      rw [← exp_cutoff]
      exact Real.exp_le_exp.mpr (by linarith)
    have hv : (28 / 13 : ℝ) * den v ^ 7 ≤ radius k v ^ 2 * den v ^ 8 := by
      calc
        _ ≤ den k * den v ^ 7 := mul_le_mul_of_nonneg_right
          (show 28 / 13 ≤ den k by unfold den; linarith only [hexp]) (pow_pos (den_pos v) 7).le
        _ = _ := by rw [← radius_upper_sq k v hku]; ring
    exact r.lower h k s v 7 (15 / 13) (28 / 13) hh le_rfl (by norm_num) (by norm_num)
      le_rfl hexp hv r.outer
  · have hexp : 13 / 15 ≤ Real.exp (2 * k) := by
      rw [← exp_neg_cutoff]
      exact Real.exp_le_exp.mpr (by linarith)
    have hv : 1 * den v ^ 8 ≤ radius k v ^ 2 * den v ^ 8 := by
      rw [radius_middle k v (lt_of_not_ge hku) hk]
      norm_num
    exact r.lower h k s v 8 (13 / 15) 1 hh (by norm_num) (by norm_num) zero_le_one
      (by norm_num) hexp hv r.mixed

/-- The remaining scalar estimate no longer involves the two reports or the prior level. -/
def SideTest (c B : ℝ) : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∃ r : PowerRow,
    |Real.exp (2 * (c * D)) - 1| ^ 8 ≤
      B ^ 4 * (256 * r.level * sideScale r.j D (c * D))

theorem overlap_of_sideTest (c B : ℝ) (hc : -1 ≤ c) (hB : 0 ≤ B)
    (H : NeutralCover c B) (T : SideTest c B) : Overlap c B := by
  refine overlap_from_ordered c B ?_
  intro h k s v hkh hsym he
  by_cases hk : cutoff ≤ -k
  · exact fit_opposite hB H (by linarith) hk he
  have hk' : -cutoff < k := by linarith [lt_of_not_ge hk]
  rcases lt_or_ge h cutoff with hh | hh
  · exact fit_middle hc hB H hh hk' hkh he
  · obtain ⟨r, hr⟩ := T (h - k) (sub_nonneg.mpr hkh)
    have hb := r.uniform h k s v hh hk'
    rw [he] at hb
    apply fit_of_eighth hB
    rw [he]
    exact hr.trans (mul_le_mul_of_nonneg_left hb (pow_nonneg hB 4))

/-- A reusable endpoint certificate for the powers occurring after interpolation. -/
theorem endpoint_simple (j : ℕ) {U K y : ℝ} (hy : 0 < y) (hy' : y ≤ 1)
    (hj : 0 < j) (hK : 0 ≤ K) (hc : U ≤ K * mixConst j 8) :
    U * (y ^ j * (1 - y) ^ 8) ≤ K := by
  have hn := sub_nonneg.mpr hy'
  have hp := mix_power j 8 y (1 - y) hj hy hn
  rw [show y + (1 - y) = 1 by ring, one_pow] at hp
  calc
    _ ≤ K * mixConst j 8 * (y ^ j * (1 - y) ^ 8) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg hy.le _) (pow_nonneg hn _))
    _ = K * (mixConst j 8 * y ^ j * (1 - y) ^ 8) := by ring
    _ ≤ K := mul_le_of_le_one_right hK hp

theorem five_endpoint_checks (y : ℝ) (hy : 0 < y) (hy' : y ≤ 1) :
    (29 / 10 : ℝ) ^ 8 * (7 / 3) ^ 6 * (y ^ 4 * (1 - y) ^ 8) ≤ 593 ∧
    (29 / 10 : ℝ) ^ 8 * (7 / 3) ^ 6 * (y ^ 3 * (1 - y) ^ 8) ≤ 1315 ∧
    (29 / 10 : ℝ) ^ 8 * (7 / 3) ^ 2 * (y ^ 1 * (1 - y) ^ 8) ≤ 1315 ∧
    (29 / 10 : ℝ) ^ 8 * (7 / 3) ^ 2 * (y ^ 3 * (1 - y) ^ 8) ≤ 45 ∧
    (29 / 20 : ℝ) ^ 8 * (1 - y) ^ 8 ≤ 45 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine endpoint_simple 4 hy hy' ?_ ?_ ?_ <;> norm_num [mixConst]
  · refine endpoint_simple 3 hy hy' ?_ ?_ ?_ <;> norm_num [mixConst]
  · refine endpoint_simple 1 hy hy' ?_ ?_ ?_ <;> norm_num [mixConst]
  · refine endpoint_simple 3 hy hy' ?_ ?_ ?_ <;> norm_num [mixConst]
  · have hp := pow_le_pow_left₀ (sub_nonneg.mpr hy') (show 1 - y ≤ 1 by linarith) 8
    rw [one_pow] at hp
    exact (mul_le_of_le_one_right (by norm_num : 0 ≤ (29 / 20 : ℝ) ^ 8) hp).trans
      (by norm_num)

/-- At the tight endpoint, split the squared numerator between two power inequalities.
This keeps the extra denominator factor and needs no maximizer or derivative estimate. -/
theorem negative_endpoint_check (y : ℝ) (hy : 0 < y) (hy' : y ≤ 1) :
    (203 / 60 : ℝ) ^ 8 * (y * (1 - y) ^ 8) ≤ 593 * (1 + 13 / 15 * y) ^ 3 := by
  have hn := sub_nonneg.mpr hy'
  have ha := mix_power 1 5 (28 / 15 * y) (1 - y) (by norm_num) (by positivity) hn
  have hb := mix_power 1 11 y (1 - y) (by norm_num) hy hn
  rw [pow_one, show 28 / 15 * y + (1 - y) = 1 + 13 / 15 * y by ring,
    show (1 : ℕ) + 5 = 6 by norm_num] at ha
  rw [pow_one, show y + (1 - y) = 1 by ring, one_pow] at hb
  have hc : ((203 / 60 : ℝ) ^ 8) ^ 2 ≤
      593 ^ 2 * (mixConst 1 5 * (28 / 15) * mixConst 1 11) := by
    norm_num [mixConst]
  have hprod := mul_le_mul ha hb
    (mul_nonneg (mul_nonneg (mixConst_nonneg _ _) hy.le) (pow_nonneg hn 11))
    (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + 13 / 15 * y) 6)
  apply le_of_sq_comparison (by positivity)
  calc
    _ = ((203 / 60 : ℝ) ^ 8) ^ 2 * (y * (1 - y) ^ 8) ^ 2 := by rw [mul_pow]
    _ ≤ 593 ^ 2 * (mixConst 1 5 * (28 / 15) * mixConst 1 11) *
        (y * (1 - y) ^ 8) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = 593 ^ 2 * ((mixConst 1 5 * (28 / 15 * y) * (1 - y) ^ 5) *
        (mixConst 1 11 * y * (1 - y) ^ 11)) := by ring
    _ ≤ 593 ^ 2 * ((1 + 13 / 15 * y) ^ 6 * 1) :=
      mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
    _ = _ := by ring



/-- A comparison on a closed segment using derivatives at its points. -/
theorem segment_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t : ℝ, a ≤ t → t ≤ b → ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
    f a ≤ f b := by
  have hm : MonotoneOn f (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · intro t ht
      obtain ⟨d, hf, _⟩ := hd t ht.1 ht.2
      exact hf.continuousAt.continuousWithinAt
    · intro t ht
      have hh : t ∈ Set.Icc a b := interior_subset ht
      obtain ⟨d, hf, _⟩ := hd t hh.1 hh.2
      exact hf.differentiableAt.differentiableWithinAt
    · intro t ht
      have hh : t ∈ Set.Icc a b := interior_subset ht
      obtain ⟨d, hf, hd'⟩ := hd t hh.1 hh.2
      rw [hf.deriv]
      exact hd'
  exact hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- The fixed nonnegative prior coordinate used for the uniform lower estimate. -/
def anchor : ℝ := Real.log (7 / 3)

theorem anchor_pos : 0 < anchor := by
  unfold anchor
  exact Real.log_pos (by norm_num)

theorem exp_anchor : Real.exp anchor = 7 / 3 := by
  unfold anchor
  exact Real.exp_log (by norm_num)

def evenExp (t : ℝ) := Real.exp t + Real.exp (-t)
def oddExp (t : ℝ) := Real.exp t - Real.exp (-t)

theorem evenExp_pos (t : ℝ) : 0 < evenExp t :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

theorem oddExp_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ oddExp t := by
  unfold oddExp
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))

theorem exp_pair_one (t : ℝ) : Real.exp t * Real.exp (-t) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem exp_pair_identity (t : ℝ) : evenExp t ^ 2 - oddExp t ^ 2 = 4 := by
  unfold evenExp oddExp
  linarith only [exp_pair_one t]

theorem d_exp_neg (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
  have h : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id' t).neg
  simpa only [mul_neg_one, neg_one_mul] using h.exp

theorem d_evenExp (t : ℝ) : HasDerivAt evenExp (oddExp t) t := by
  have h := (Real.hasDerivAt_exp t).add (d_exp_neg t)
  rw [oddExp, sub_eq_add_neg]
  exact h

theorem d_oddExp (t : ℝ) : HasDerivAt oddExp (evenExp t) t := by
  have h := (Real.hasDerivAt_exp t).sub (d_exp_neg t)
  rw [sub_neg_eq_add] at h
  exact h

/-- The auxiliary difference whose derivative controls the neutral lower estimate. -/
def barrier (t : ℝ) :=
  2 * oddExp t * evenExp t / (evenExp t * evenExp t + 4) - t

theorem barrier_deriv (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ anchor) :
    ∃ d : ℝ, HasDerivAt barrier d t ∧ 0 ≤ d := by
  have h1 := Real.exp_le_exp.mpr ht'
  have h2 := Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
  rw [exp_anchor] at h1
  rw [Real.exp_zero] at h2
  have h3 : evenExp t ≤ 10 / 3 := by unfold evenExp; linarith only [h1, h2]
  have h4 : 0 ≤ 12 - evenExp t ^ 2 := by
    linarith only [pow_le_pow_left₀ (evenExp_pos t).le h3 2]
  have hp : 0 < evenExp t * evenExp t + 4 :=
    add_pos (mul_pos (evenExp_pos t) (evenExp_pos t)) (by norm_num)
  have hs := d_evenExp t
  have hd := d_oddExp t
  have htop := (hd.const_mul (2 : ℝ)).mul hs
  have hbot := (hs.mul hs).add_const (4 : ℝ)
  refine ⟨_, (htop.div hbot hp.ne').sub (hasDerivAt_id' t), ?_⟩
  apply sub_nonneg.mpr
  apply (le_div_iff₀ (pow_pos hp 2)).2
  have hz := congrArg (fun r : ℝ => (evenExp t ^ 2 + 4) * r) (exp_pair_identity t)
  simp only [Pi.mul_apply]
  linarith only [hz, mul_nonneg (sq_nonneg (oddExp t)) h4]

theorem barrier_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ anchor) :
    t * (evenExp t * evenExp t + 4) ≤ 2 * oddExp t * evenExp t := by
  have h := segment_le (f := barrier) ht
    (fun x hx hxt => barrier_deriv x hx (hxt.trans ht'))
  have hz : barrier 0 = 0 := by simp [barrier, oddExp]
  rw [hz] at h
  have hp : 0 < evenExp t * evenExp t + 4 :=
    add_pos (mul_pos (evenExp_pos t) (evenExp_pos t)) (by norm_num)
  exact (le_div_iff₀ hp).mp (sub_nonneg.mp h)

def anchorRatio (t : ℝ) : ℝ :=
  (oddExp t * oddExp t) / (evenExp t * (t * t))

theorem anchorRatio_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ anchor) :
    anchorRatio anchor ≤ anchorRatio t := by
  apply neg_le_neg_iff.mp
  refine segment_le (f := fun x => -anchorRatio x) ht' ?_
  intro x htx hxa
  have hx := ht.trans_le htx
  have hp := mul_pos (evenExp_pos x) (mul_pos hx hx)
  have hs := d_evenExp x
  have hd := d_oddExp x
  have hi := hasDerivAt_id' x
  have h := (hd.mul hd).div (hs.mul (hi.mul hi)) hp.ne'
  refine ⟨_, h.neg, neg_nonneg.mpr ?_⟩
  apply (div_le_iff₀ (pow_pos hp 2)).2
  have h1 := mul_le_mul_of_nonneg_left (barrier_bound hx.le hxa)
    (mul_nonneg (oddExp_nonneg hx.le) hx.le)
  have h2 := congrArg (fun r : ℝ => (oddExp x * x ^ 2) * r) (exp_pair_identity x)
  simp only [Pi.mul_apply]
  linarith only [h1, h2]

theorem anchor_scaled_pos (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    (800 / 609 : ℝ) * c ^ 2 * evenExp (c * anchor) ≤ oddExp (c * anchor) ^ 2 := by
  have ht := mul_pos hc anchor_pos
  have h := anchorRatio_bound ht (mul_le_of_le_one_left anchor_pos.le hc')
  have ha := mul_pos anchor_pos anchor_pos
  unfold anchorRatio at h
  have h' := (div_le_div_iff₀ (mul_pos (evenExp_pos anchor) ha)
    (mul_pos (evenExp_pos (c * anchor)) (mul_pos ht ht))).mp h
  have hs : evenExp anchor = 58 / 21 := by
    rw [evenExp, Real.exp_neg, exp_anchor]; norm_num
  have hd : oddExp anchor = 40 / 21 := by
    rw [oddExp, Real.exp_neg, exp_anchor]; norm_num
  rw [hs, hd] at h'
  apply cancel_right_pos ha
  linarith only [h']

theorem anchor_scaled (c : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1) :
    (800 / 609 : ℝ) * c ^ 2 * evenExp (c * anchor) ≤ oddExp (c * anchor) ^ 2 := by
  rcases lt_trichotomy c 0 with hn | hz | hp
  · have h := anchor_scaled_pos (-c) (neg_pos.mpr hn) (by linarith)
    have he (z : ℝ) : evenExp (-z) = evenExp z := by
      unfold evenExp
      rw [neg_neg, add_comm]
    have ho (z : ℝ) : oddExp (-z) = -oddExp z := by
      unfold oddExp
      rw [neg_neg, neg_sub]
    rw [neg_mul, he, ho] at h
    linarith only [h]
  · subst c
    simp [oddExp]
  · exact anchor_scaled_pos c hp hc'

def testBase (c : ℝ) : ℝ :=
  (10 / 29 : ℝ) ^ 2 * c ^ 2 * Real.exp ((c - 1) * anchor)

theorem testBase_nonneg (c : ℝ) : 0 ≤ testBase c := by
  unfold testBase
  positivity

/-- Testing the neutral experiment at the anchor bounds the squared scale. -/
theorem NeutralCover.testBase_le {c B : ℝ} (H : NeutralCover c B)
    (hc : -1 ≤ c) (hc' : c ≤ 1) : testBase c ≤ B := by
  have h0 (z : ℝ) : Real.exp (2 * z) - 1 = Real.exp z * oddExp z := by
    rw [two_mul, Real.exp_add, oddExp, mul_sub, exp_pair_one]
  have h1 (z : ℝ) : den z = Real.exp z * evenExp z := by
    rw [den, two_mul, Real.exp_add, evenExp, mul_add, exp_pair_one, add_comm]
  have ha : den anchor = 58 / 9 := by
    rw [den, two_mul, Real.exp_add, exp_anchor]
    norm_num
  have he : Real.exp ((c - 1) * anchor) = Real.exp (c * anchor) * (3 / 7) := by
    rw [sub_mul, one_mul, Real.exp_sub, exp_anchor]
    ring
  have h := H.exp_bound anchor anchor_pos.le
  rw [h0, ha, h1] at h
  rw [testBase, he]
  apply cancel_right_pos (mul_pos (Real.exp_pos (c * anchor)) (evenExp_pos (c * anchor)))
  have h' := mul_le_mul_of_nonneg_left (anchor_scaled c hc hc')
    (sq_nonneg (Real.exp (c * anchor)))
  linarith only [h, h']

/-- The exponent normalizing a row is affine in the residual exponent. -/
def tilt (j : ℕ) (D c : ℝ) : ℝ :=
  (1 - c) * anchor / 2 - (6 * D + 2 * (j : ℝ) * (c * D)) / 8

/-- Vary the upper limit t with D held fixed. -/
def flow (j : ℕ) (D c t : ℝ) : ℝ :=
  29 / 20 * ((Real.exp (t * c) - 1) / c) * Real.exp (tilt j D c)

def score (j : ℕ) (D c : ℝ) : ℝ := flow j D c (2 * D)

theorem score_eq (j : ℕ) (D c : ℝ) :
    score j D c = 29 / 20 * ((Real.exp (2 * (c * D)) - 1) / c) *
      Real.exp (tilt j D c) := by
  rw [score, flow, show 2 * D * c = 2 * (c * D) by ring]

theorem flow_zero (j : ℕ) (D c : ℝ) : flow j D c 0 = 0 := by
  simp [flow]

theorem d_flow (j : ℕ) (D c t : ℝ) (hc : c ≠ 0) :
    HasDerivAt (flow j D c) (29 / 20 * Real.exp (t * c + tilt j D c)) t := by
  have hl : HasDerivAt (fun x : ℝ => x * c) c t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const c
  have hd := (((hl.exp.sub_const (1 : ℝ)).div_const c).const_mul (29 / 20 : ℝ)).mul_const
    (Real.exp (tilt j D c))
  have h1 (r : ℝ) : r * c / c = r := (div_eq_iff hc).2 rfl
  unfold flow
  simpa only [Real.exp_add, h1, mul_assoc] using hd

theorem score_nonneg (j : ℕ) (D c : ℝ) (hD : 0 ≤ D) (hc : c ≠ 0) :
    0 ≤ score j D c := by
  rw [score, ← flow_zero j D c]
  refine segment_le (f := flow j D c) (by linarith) ?_
  intro t _ _
  exact ⟨_, d_flow j D c t hc, mul_nonneg (by norm_num) (Real.exp_pos _).le⟩

/-- Convexity via the exponential tangent at the middle argument. -/
theorem exp_chord (x y z u v w : ℝ) (hxy : x ≤ y) (hyz : y ≤ z)
    (he : (z - x) * v = (z - y) * u + (y - x) * w) :
    (z - x) * Real.exp v ≤ (z - y) * Real.exp u + (y - x) * Real.exp w := by
  have tangent (a : ℝ) : (a - v + 1) * Real.exp v ≤ Real.exp a := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a - v)) (Real.exp_pos v).le
    rw [← Real.exp_add, sub_add_cancel] at h
    exact h
  have hu := mul_le_mul_of_nonneg_left (tangent u) (sub_nonneg.mpr hyz)
  have hw := mul_le_mul_of_nonneg_left (tangent w) (sub_nonneg.mpr hxy)
  linarith only [hu, hw, congrArg (fun a : ℝ => a * Real.exp v) he]

/-- Compare the three derivatives on the segment from zero to twice the separation. -/
theorem score_between (j : ℕ) (D x y z : ℝ) (hD : 0 ≤ D)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    score j D y ≤ max (score j D x) (score j D z) := by
  let g : ℝ → ℝ := fun t =>
    (z - y) * flow j D x t + (y - x) * flow j D z t - (z - x) * flow j D y t
  have h : g 0 ≤ g (2 * D) := by
    refine segment_le (f := g) (by linarith) ?_
    intro t _ _
    have dx := (d_flow j D x t hx).const_mul (z - y)
    have dz := (d_flow j D z t hz).const_mul (y - x)
    have dy := (d_flow j D y t hy).const_mul (z - x)
    refine ⟨_, (dx.add dz).sub dy, ?_⟩
    have hch := exp_chord x y z (t * x + tilt j D x) (t * y + tilt j D y)
      (t * z + tilt j D z) hxy hyz (by unfold tilt; ring)
    linarith only [hch]
  have h0 : g 0 = 0 := by simp [g, flow_zero]
  rw [h0] at h
  change 0 ≤ (z - y) * score j D x + (y - x) * score j D z - (z - x) * score j D y at h
  apply cancel_right_pos (sub_pos.mpr hxz)
  have hl := mul_le_mul_of_nonneg_left (le_max_left (score j D x) (score j D z))
    (sub_nonneg.mpr hyz)
  have hr := mul_le_mul_of_nonneg_left (le_max_right (score j D x) (score j D z))
    (sub_nonneg.mpr hxy)
  linarith only [h, hl, hr]

theorem score_interpolate (j : ℕ) (D x y z : ℝ) {K : ℝ} (hD : 0 ≤ D)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z)
    (hl : score j D x ^ 8 ≤ K) (hr : score j D z ^ 8 ≤ K) :
    score j D y ^ 8 ≤ K := by
  have hn := score_nonneg j D y hD hy
  rcases le_max_iff.mp (score_between j D x y z hD hx hy hz hxy hyz hxz) with h | h
  · exact (pow_le_pow_left₀ hn h 8).trans hl
  · exact (pow_le_pow_left₀ hn h 8).trans hr

/-- Convert a normalized endpoint to the corresponding polynomial certificate. -/
theorem score_certificate (j n b : ℕ) (D c t a L : ℝ)
    (hs : 29 / 20 * ((Real.exp (2 * (c * D)) - 1) / c) =
      a * (1 - Real.exp t) * Real.exp L)
    (he : 8 * (L + tilt j D c) = (n : ℝ) * anchor + (b : ℝ) * t) :
    score j D c ^ 8 =
      a ^ 8 * (7 / 3) ^ n * (Real.exp t ^ b * (1 - Real.exp t) ^ 8) := by
  have hh : Real.exp (L + tilt j D c) ^ 8 =
      (7 / 3 : ℝ) ^ n * Real.exp t ^ b := by
    rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) = 8 by norm_num, he,
      Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, exp_anchor]
  rw [score_eq, hs, mul_assoc (a * (1 - Real.exp t)), ← Real.exp_add, mul_pow, hh]
  ring

theorem score_neg_half (D : ℝ) (j b : ℕ) (hj : (j : ℝ) + (b : ℝ) = 6) :
    score j D (-(1 / 2)) ^ 8 =
      (29 / 10 : ℝ) ^ 8 * (7 / 3) ^ 6 * (Real.exp (-D) ^ b * (1 - Real.exp (-D)) ^ 8) := by
  refine score_certificate j 6 b D (-(1 / 2)) (-D) (29 / 10) 0 ?_ ?_
  · rw [show 2 * (-(1 / 2) * D) = -D by ring, Real.exp_zero]
    ring
  · unfold tilt
    rw [show ((6 : ℕ) : ℝ) = 6 by norm_num]
    linarith only [congrArg (fun z : ℝ => z * D) hj]

theorem score_pos_half (D : ℝ) (j b : ℕ) (hj : (j : ℝ) = 2 + (b : ℝ)) :
    score j D (1 / 2) ^ 8 =
      (29 / 10 : ℝ) ^ 8 * (7 / 3) ^ 2 * (Real.exp (-D) ^ b * (1 - Real.exp (-D)) ^ 8) := by
  refine score_certificate j 2 b D (1 / 2) (-D) (29 / 10) D ?_ ?_
  · rw [show 2 * (1 / 2 * D) = D by ring]
    linarith only [exp_pair_one D]
  · unfold tilt
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
    linarith only [congrArg (fun z : ℝ => z * D) hj]

theorem decay_le_one {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 := by
  simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr ht)

theorem score_neg_one (D : ℝ) (hD : 0 ≤ D) :
    score 2 D (-1) ^ 8 ≤ 593 * tailFactor D ^ 3 := by
  have h := score_certificate 2 8 1 D (-1) (-(2 * D)) (29 / 20) 0
    (by rw [show 2 * (-1 * D) = -(2 * D) by ring, Real.exp_zero]; ring)
    (by unfold tilt; norm_num <;> ring)
  rw [h, pow_one, show (29 / 20 : ℝ) ^ 8 * (7 / 3) ^ 8 = (203 / 60 : ℝ) ^ 8 by norm_num]
  exact negative_endpoint_check _ (Real.exp_pos _) (decay_le_one (by linarith))

theorem score_pos_one (D : ℝ) (hD : 0 ≤ D) : score 5 D 1 ^ 8 ≤ 45 := by
  have h := score_certificate 5 0 0 D 1 (-(2 * D)) (29 / 20) (2 * D)
    (by rw [one_mul, div_one]; linarith only [exp_pair_one (2 * D)])
    (by unfold tilt; norm_num <;> ring)
  rw [h, pow_zero, pow_zero, mul_one, one_mul]
  exact (five_endpoint_checks (Real.exp (-(2 * D))) (Real.exp_pos _)
    (decay_le_one (by linarith))).2.2.2.2

theorem score_halves (D : ℝ) (hD : 0 ≤ D) :
    score 2 D (-(1 / 2)) ^ 8 ≤ 593 ∧
    score 3 D (-(1 / 2)) ^ 8 ≤ 1315 ∧
    score 3 D (1 / 2) ^ 8 ≤ 1315 ∧
    score 5 D (1 / 2) ^ 8 ≤ 45 := by
  have h := five_endpoint_checks (Real.exp (-D)) (Real.exp_pos _) (decay_le_one hD)
  rw [score_neg_half D 2 4 (by norm_num), score_neg_half D 3 3 (by norm_num),
    score_pos_half D 3 1 (by norm_num), score_pos_half D 5 3 (by norm_num)]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem attach_tail (D : ℝ) {a k : ℝ} (h : a ≤ k) (hk : 0 ≤ k) :
    a ≤ k * tailFactor D ^ 3 := by
  have ht := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) (tailFactor_one D) 3
  rw [one_pow] at ht
  exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hk)

theorem score_row (D c : ℝ) (hD : 0 ≤ D) (hc : -1 ≤ c) (hc' : c ≤ 1) (hne : c ≠ 0) :
    ∃ r : PowerRow, score r.j D c ^ 8 ≤ r.level * tailFactor D ^ 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := score_halves D hD
  rcases le_total c (-(1 / 2)) with h | h
  · refine ⟨rowNegative, ?_⟩
    change score 2 D c ^ 8 ≤ 593 * tailFactor D ^ 3
    exact score_interpolate 2 D (-1) c (-(1 / 2)) hD (by norm_num) hne (by norm_num)
      hc h (by norm_num) (score_neg_one D hD) (attach_tail D h1 (by norm_num))
  rcases le_total c (1 / 2) with h' | h'
  · refine ⟨rowCentral, ?_⟩
    change score 3 D c ^ 8 ≤ 1315 * tailFactor D ^ 3
    exact attach_tail D (score_interpolate 3 D (-(1 / 2)) c (1 / 2) hD (by norm_num)
      hne (by norm_num) h h' (by norm_num) h2 h3) (by norm_num)
  · refine ⟨rowPositive, ?_⟩
    change score 5 D c ^ 8 ≤ 45 * tailFactor D ^ 3
    exact attach_tail D (score_interpolate 5 D (1 / 2) c 1 hD (by norm_num)
      hne (by norm_num) h' hc' (by norm_num) h4 (score_pos_one D hD)) (by norm_num)

theorem score_cancel (j : ℕ) (D c : ℝ) (hc : c ≠ 0) :
    Real.exp (2 * (c * D)) - 1 = (20 / 29 * c * Real.exp (-tilt j D c)) * score j D c := by
  rw [score_eq, Real.exp_neg]
  have ht := Real.exp_pos (tilt j D c)
  field_simp <;> ring

theorem score_scale (j : ℕ) (D c : ℝ) :
    (20 / 29 * c * Real.exp (-tilt j D c)) ^ 8 =
      256 * testBase c ^ 4 * Real.exp (6 * D + 2 * (j : ℝ) * (c * D)) := by
  have he : Real.exp (-tilt j D c) ^ 8 =
      Real.exp ((c - 1) * anchor) ^ 4 * Real.exp (6 * D + 2 * (j : ℝ) * (c * D)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    apply congrArg Real.exp
    unfold tilt
    norm_num <;> ring
  rw [mul_pow, he]
  unfold testBase
  ring

theorem side_of_score (r : PowerRow) (c B D : ℝ) (hc : c ≠ 0) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hb : testBase c ≤ B)
    (hs : score r.j D c ^ 8 ≤ r.level * tailFactor D ^ 3) :
    |Real.exp (2 * (c * D)) - 1| ^ 8 ≤
      B ^ 4 * (256 * r.level * sideScale r.j D (c * D)) := by
  have h := mul_le_mul (pow_le_pow_left₀ (testBase_nonneg c) hb 4) hs
    (pow_nonneg (score_nonneg r.j D c hD hc) 8) (pow_nonneg hB 4)
  have h' := mul_le_mul_of_nonneg_left h
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 256)
      (Real.exp_pos (6 * D + 2 * (r.j : ℝ) * (c * D))).le)
  have ha (x : ℝ) : |x| ^ 8 = x ^ 8 := by
    calc
      _ = (|x| ^ 2) ^ 4 := by ring
      _ = _ := by rw [sq_abs]; ring
  rw [ha, score_cancel r.j D c hc, mul_pow, score_scale]
  unfold sideScale
  linarith only [h']

theorem sideTest_of_cover (c B : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1) (hB : 0 ≤ B)
    (H : NeutralCover c B) : SideTest c B := by
  intro D hD
  by_cases hz : c = 0
  · subst c
    refine ⟨rowNegative, ?_⟩
    have hp : 0 ≤ rowNegative.level := by change (0 : ℝ) ≤ 593; norm_num
    rw [zero_mul, mul_zero, Real.exp_zero, sub_self, abs_zero,
      zero_pow (by norm_num : (8 : ℕ) ≠ 0)]
    exact mul_nonneg (pow_nonneg hB 4) (mul_nonneg (mul_nonneg (by norm_num) hp)
      (sideScale_pos _ _ _).le)
  obtain ⟨r, hr⟩ := score_row D c hD hc hc' hz
  exact ⟨r, side_of_score r c B D hz hD hB (H.testBase_le hc hc') hr⟩

theorem overlap_of_cover (c B : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1) (hB : 0 ≤ B)
    (H : NeutralCover c B) : Overlap c B :=
  overlap_of_sideTest c B hc hB H (sideTest_of_cover c B hc hc' hB H)

/-- Sharp characterization without requiring an optimizer for nature. -/
theorem R_le_iff_neutral (l B : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    R l ≤ B ↔ NeutralCover (1 - 2 * l) B := by
  constructor
  · intro hb t ht
    exact (neutralCost_le_R l t hl ht).trans hb
  · intro H
    have hB : 0 ≤ B := by
      have h := H 0 le_rfl
      simpa [neutralCost, gap] using h
    exact R_upper_overlap l B hB
      (overlap_of_cover _ _ (by linarith) (by linarith) hB H)

/-- An explicit sharp value, with the symmetric prior omitted. -/
theorem R_eq_neutral_sup (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    R l = ⨆ t : Set.Ioi (0 : ℝ), neutralCost (1 - 2 * l) (t : ℝ) := by
  let F : Set.Ioi (0 : ℝ) → ℝ := fun t => neutralCost (1 - 2 * l) t
  let a : Set.Ioi (0 : ℝ) := ⟨1, by change (0 : ℝ) < 1; norm_num⟩
  letI : Nonempty (Set.Ioi (0 : ℝ)) := ⟨a⟩
  have hu (t : Set.Ioi (0 : ℝ)) : F t ≤ R l :=
    neutralCost_le_R l t hl (le_of_lt (show 0 < (t : ℝ) from t.property))
  have hb : BddAbove (Set.range F) := by
    refine ⟨R l, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hu t
  change R l = ⨆ t, F t
  refine le_antisymm ((R_le_iff_neutral l _ hl hl').2 ?_) (ciSup_le hu)
  intro t ht
  rcases ht.eq_or_lt with hz | hp
  · have hn : 0 ≤ F a := by unfold F neutralCost gap den; positivity
    have he : neutralCost (1 - 2 * l) 0 = 0 := by simp [neutralCost, gap]
    rw [← hz, he]
    exact hn.trans (le_ciSup hb a)
  · exact le_ciSup hb ⟨t, hp⟩

/-- Bound the neutral numerator by the increase in the prior denominator. -/
theorem gap_prior_bound (c h : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1) (hh : 0 ≤ h) :
    gap (Real.exp (2 * (c * h))) ≤ den h - 2 := by
  let a := Real.exp (2 * (c * h))
  let e := Real.exp (2 * h)
  have ha : 0 < a := Real.exp_pos _
  have he : 0 < e := Real.exp_pos _
  have hu : a ≤ e := Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right hc' hh])
  have hl : 1 ≤ a * e := by
    unfold a e
    rw [← Real.exp_add, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hc hh])
  have hs : 2 ≤ a + e := by
    apply le_of_sq_comparison (add_pos ha he).le
    linarith only [hl, sq_nonneg (a - e)]
  change (a - 1) ^ 2 / (1 + a) ≤ 1 + e - 2
  apply (div_le_iff₀ (add_pos one_pos ha)).2
  linarith only [hs, mul_le_mul_of_nonneg_left hu ha.le]

/-- Shortening the prior coordinate preserves the numerator when c = d*q.
Convexity of the denominator then yields a uniform quantitative improvement. -/
theorem contract_cover (c d q B : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (he : c = d * q)
    (hB : 0 ≤ B) (H : NeutralCover d B) :
    NeutralCover c (B / (1 + 4 * (1 - q) * B)) := by
  intro h hh
  have hn := sub_nonneg.mpr hq'
  have hden : den (q * h) + (1 - q) * gap (Real.exp (2 * (c * h))) ≤ den h := by
    have ht := exp_chord 0 q 1 0 (2 * (q * h)) (2 * h) hq hq' (by ring)
    rw [Real.exp_zero] at ht
    unfold den
    have hg := mul_le_mul_of_nonneg_left (gap_prior_bound c h hc hc' hh) hn
    unfold den at hg
    linarith only [ht, hg]
  have hk := H (q * h) (mul_nonneg hq hh)
  unfold neutralCost at hk
  rw [← mul_assoc d q h, ← he] at hk
  have hk' := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (den_pos (q * h)))).mp hk
  have hd := mul_pos (by norm_num : (0 : ℝ) < 4) (den_pos h)
  have hp : 0 < 1 + 4 * (1 - q) * B :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg (by norm_num) hn) hB)
  unfold neutralCost
  apply (div_le_div_iff₀ hd hp).2
  linarith only [hk', mul_le_mul_of_nonneg_left hden hB]

theorem R_strict_scale (l k q : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hk : 0 ≤ k) (hk' : k ≠ 1 / 2) (hq : 0 ≤ q) (hq' : q < 1)
    (he : 1 - 2 * l = (1 - 2 * k) * q) : R l < R k := by
  have hp := R_pos_off_half k hk hk'
  have hb := contract_cover (1 - 2 * l) (1 - 2 * k) q (R k) (by linarith)
    (by linarith) hq hq'.le he hp.le (R_covers_neutral k hk)
  have hgt : 1 < 1 + 4 * (1 - q) * R k := by
    have h := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sub_pos.mpr hq')) hp
    linarith only [h]
  refine lt_of_le_of_lt ((R_le_iff_neutral l _ hl hl').2 hb) ?_
  apply (div_lt_iff₀ (zero_lt_one.trans hgt)).2
  simpa only [mul_one] using mul_lt_mul_of_pos_left hgt hp

theorem R_strict_left : StrictAntiOn R (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hd : 0 < 1 - 2 * x := by linarith [hy.2]
  refine R_strict_scale y x ((1 - 2 * y) / (1 - 2 * x)) hy.1
    (by linarith [hy.2]) hx.1 (by linarith) ?_ ?_ ?_
  · exact div_nonneg (by linarith [hy.2]) hd.le
  · exact (div_lt_iff₀ hd).2 (by linarith)
  · rw [mul_comm (1 - 2 * x), div_mul_cancel₀ _ hd.ne']

theorem R_strict_right : StrictMonoOn R (Set.Icc (1 / 2 : ℝ) 1) := by
  intro x hx y hy hxy
  have hd : 0 < 2 * y - 1 := by linarith [hx.1]
  refine R_strict_scale x y ((2 * x - 1) / (2 * y - 1)) (by linarith [hx.1])
    hx.2 (by linarith) (by linarith) ?_ ?_ ?_
  · exact div_nonneg (by linarith [hx.1]) hd.le
  · exact (div_lt_iff₀ hd).2 (by linarith)
  · linarith only [div_mul_cancel₀ (2 * x - 1) hd.ne']

end FE250
end

/-- The pilot question motivated by Kong, Wang and Wang (2024), section 5.
The aggregator knows the weight and observes only the ordered reports.
The V-shape means quasiconvexity and failure of both global monotonicities. -/
theorem resolution : FE250.IsVShaped FE250.R :=
  ⟨FE250.R_not_monotone, FE250.R_not_antitone,
    FE250.quasiconvex_from_overlap FE250.overlap_of_cover⟩

#print axioms resolution

