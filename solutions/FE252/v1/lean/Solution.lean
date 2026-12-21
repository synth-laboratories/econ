
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace FairSelection

open Finset

/-- There are m challengers and one distinguished candidate, `none`. -/
abbrev Candidate (m : ℕ) := Option (Fin m)

variable {m : ℕ}

/-- Lower-tail sums are taken after computing the ex ante utilities. -/
def lowerTail (u : Candidate m → ℝ) (k : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ T : Finset (Candidate m), T.card = k ∧ (∑ a ∈ T, u a) = x}

/-- The feasible set will consist of utility vectors of admissible policies. -/
def benchmark (F : Set (Candidate m → ℝ)) (k : ℕ) : ℝ :=
  sSup ((fun u => lowerTail u k) '' F)

def Simultaneous (F : Set (Candidate m → ℝ)) (C : ℝ) : Prop :=
  ∃ u ∈ F, ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 → benchmark F k / C ≤ lowerTail u k

private theorem some_inj {α : Type} : Function.Injective (some : α → Option α) := by
  intro i j h
  exact Option.some.inj h

def initialBlock (r : Fin m) : Finset (Candidate m) :=
  (Finset.Iic r).image some

lemma initialBlock_card (r : Fin m) : (initialBlock r).card = r.val + 1 := by
  unfold initialBlock
  rw [Finset.card_image_of_injective _ some_inj, Fin.card_Iic]

lemma lowerTail_le_sum (u : Candidate m → ℝ) (hu : ∀ a, 0 ≤ u a)
    (T : Finset (Candidate m)) : lowerTail u T.card ≤ ∑ a ∈ T, u a := by
  unfold lowerTail
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨S, _, rfl⟩
    exact Finset.sum_nonneg fun a _ => hu a
  · exact ⟨T, rfl, rfl⟩

lemma lowerTail_le_initial (u : Candidate m → ℝ) (hu : ∀ a, 0 ≤ u a)
    (r : Fin m) : lowerTail u (r.val + 1) ≤ ∑ a ∈ initialBlock r, u a := by
  simpa only [initialBlock_card] using lowerTail_le_sum u hu (initialBlock r)

/-- At most r candidates can miss the floor, so every set of size r+1 meets it. -/
lemma lowerTail_cover (u : Candidate m → ℝ) (hu : ∀ a, 0 ≤ u a)
    (r : Fin m) (b : ℝ) (h0 : b ≤ u none)
    (ht : ∀ i : Fin m, r ≤ i → b ≤ u (some i)) :
    b ≤ lowerTail u (r.val + 1) := by
  unfold lowerTail
  apply le_csInf
  · exact ⟨_, initialBlock r, initialBlock_card r, rfl⟩
  · rintro x ⟨T, hT, rfl⟩
    have hex : ∃ a ∈ T, b ≤ u a := by
      by_contra hn
      have hsub : T ⊆ (Finset.Iio r).image some := by
        intro a ha
        cases a with
        | none => exact (hn ⟨none, ha, h0⟩).elim
        | some i =>
          have hi : i < r := lt_of_not_ge fun h => hn ⟨some i, ha, ht i h⟩
          exact Finset.mem_image.mpr ⟨i, Finset.mem_Iio.mpr hi, rfl⟩
      have hc := Finset.card_le_card hsub
      rw [hT, Finset.card_image_of_injective _ some_inj, Fin.card_Iio] at hc
      exact Nat.not_succ_le_self _ hc
    obtain ⟨a, ha, hb⟩ := hex
    exact hb.trans (Finset.single_le_sum (fun j _ => hu j) ha)

lemma lowerTail_le_benchmark {F : Set (Candidate m → ℝ)} {V : ℝ}
    (hbound : ∀ u ∈ F, ∀ a, 0 ≤ u a ∧ u a ≤ V)
    {u : Candidate m → ℝ} (hu : u ∈ F) (r : Fin m) :
    lowerTail u (r.val + 1) ≤ benchmark F (r.val + 1) := by
  unfold benchmark
  apply le_csSup
  · refine ⟨∑ _a ∈ initialBlock r, V, ?_⟩
    rintro x ⟨v, hv, rfl⟩
    exact (lowerTail_le_initial v (fun a => (hbound v hv a).1) r).trans
      (Finset.sum_le_sum fun a _ => (hbound v hv a).2)
  · exact ⟨u, hu, rfl⟩

/-- Total weights of all ranks whose test set includes challenger i. -/
def tailMass (d : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ r : Fin m, if i ≤ r then d r else 0

lemma weighted_lowerTail_le (u : Candidate m → ℝ) (hu : ∀ a, 0 ≤ u a)
    (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (∑ r : Fin m, d r * lowerTail u (r.val + 1)) ≤
      ∑ i : Fin m, tailMass d i * u (some i) := by
  calc
    _ ≤ ∑ r : Fin m, d r * ∑ a ∈ initialBlock r, u a := by
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (lowerTail_le_initial u hu r) (hd r)
    _ = ∑ r : Fin m, ∑ i : Fin m, (if i ≤ r then d r else 0) * u (some i) := by
      apply Finset.sum_congr rfl
      intro r _
      have he : Finset.Iic r = Finset.univ.filter (fun i : Fin m => i ≤ r) := by
        ext i
        simp
      unfold initialBlock
      rw [Finset.sum_image some_inj.injOn, he, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ≤ r <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [tailMass, Finset.sum_mul]

/-- A finite geometric bound requiring only pairwise separation of the weights. -/
lemma separated_sum_le (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i)
    (gap : ∀ i j, i < j → 2 * d j ≤ d i) (T : Finset (Fin m)) :
    ∀ B : ℝ, 0 ≤ B → (∀ i ∈ T, d i ≤ B) → ∑ i ∈ T, d i ≤ 2 * B := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro B hB hb
    by_cases h : T.Nonempty
    · let i := T.min' h
      have hi : i ∈ T := T.min'_mem h
      have hrest : ∑ j ∈ T.erase i, d j ≤ 2 * (d i / 2) := by
        refine ih (T.erase i) (Finset.erase_ssubset hi) (d i / 2) ?_ ?_
        · linarith [hd i]
        · intro j hj
          obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
          have hij : i < j := lt_of_le_of_ne (T.min'_le j hj') (Ne.symm hne)
          linarith [gap i j hij]
      rw [← Finset.add_sum_erase T d hi]
      linarith [hb i hi]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
      linarith

lemma tailMass_le (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i)
    (gap : ∀ i j, i < j → 2 * d j ≤ d i) (r : Fin m) :
    tailMass d r ≤ 2 * d r := by
  unfold tailMass
  rw [← Finset.sum_filter]
  apply separated_sum_le d hd gap _ _ (hd r)
  intro i hi
  have hri := (Finset.mem_filter.mp hi).2
  rcases eq_or_lt_of_le hri with h | h
  · exact le_of_eq (congrArg d h.symm)
  · linarith [gap r i h, hd i]

lemma tailMass_pos (d : Fin m → ℝ) (hd : ∀ i, 0 < d i) (r : Fin m) :
    0 < tailMass d r := by
  unfold tailMass
  apply Finset.sum_pos'
  · intro i _
    split
    · exact (hd i).le
    · exact le_rfl
  · refine ⟨r, Finset.mem_univ _, ?_⟩
    simpa using hd r

/-- Expected utilities under a finite public lottery. -/
def mix (w : Fin m → ℝ) (g : Fin m → Candidate m → ℝ) (a : Candidate m) : ℝ :=
  ∑ i : Fin m, w i * g i a

/-- Construct the separate benchmark lottery from the individual target policies. -/
lemma target_lottery (d : Fin m → ℝ) {s : ℝ} (hs : 0 < s)
    (hsmall : ∀ i, s ≤ d i) (gap : ∀ i j, i < j → 2 * d j ≤ d i)
    (g : Fin m → Candidate m → ℝ) (hg : ∀ i a, 0 ≤ g i a)
    (h0 : ∀ i, 1 / 2 ≤ g i none)
    (ht : ∀ i, s ≤ 8 * (d i * g i (some i))) (r : Fin m) :
    ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      s / (16 * d r) ≤ lowerTail (mix w g) (r.val + 1) := by
  have hd : ∀ i, 0 < d i := fun i => hs.trans_le (hsmall i)
  have hM := tailMass_pos d hd r
  have hupper := tailMass_le d (fun i => (hd i).le) gap r
  let w : Fin m → ℝ := fun i => (if r ≤ i then d i else 0) / tailMass d r
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    dsimp only [w]
    apply div_nonneg _ hM.le
    split
    · exact (hd i).le
    · exact le_rfl
  have hw1 : (∑ i, w i) = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact div_self hM.ne'
  have hden : 0 < 16 * d r := mul_pos (by norm_num) (hd r)
  refine ⟨w, hw, hw1, lowerTail_cover (mix w g) ?_ r _ ?_ ?_⟩
  · intro a
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hg i a)
  · calc
      s / (16 * d r) ≤ (1 : ℝ) / 2 := by
        apply (div_le_iff₀ hden).mpr
        linarith [hsmall r, hd r]
      _ = ∑ i : Fin m, w i * ((1 : ℝ) / 2) := by
        rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ mix w g none := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (h0 i) (hw i)
  · intro i hi
    have hprod : w i * tailMass d r = d i := by
      dsimp only [w]
      rw [ite_eq_left hi, div_mul_cancel₀ _ hM.ne']
    have hcross := mul_le_mul_of_nonneg_right hupper (mul_nonneg (hw i) (hg i (some i)))
    rw [← mul_assoc, mul_comm (tailMass d r) (w i), hprod] at hcross
    calc
      s / (16 * d r) ≤ w i * g i (some i) := by
        apply (div_le_iff₀ hden).mpr
        calc
          s ≤ 8 * (d i * g i (some i)) := ht i
          _ ≤ 8 * (2 * d r * (w i * g i (some i))) :=
            mul_le_mul_of_nonneg_left hcross (by norm_num)
          _ = _ := by ring
      _ ≤ mix w g (some i) := by
        unfold mix
        exact Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hg j (some i)))
          (Finset.mem_univ i)

/-- Finite obstruction. The hypotheses separate the economic construction from
    the lower-tail and public-lottery argument. No attainment of a supremum is used. -/
theorem factor_bound {F : Set (Candidate m → ℝ)} {V s C : ℝ}
    (d : Fin m → ℝ) (hs : 0 < s) (hsmall : ∀ i, s ≤ d i)
    (gap : ∀ i j, i < j → 2 * d j ≤ d i)
    (hbound : ∀ u ∈ F, ∀ a, 0 ≤ u a ∧ u a ≤ V)
    (budget : ∀ u ∈ F, (∑ i : Fin m, d i * u (some i)) ≤ 4 * s)
    (g : Fin m → Candidate m → ℝ) (hg : ∀ i a, 0 ≤ g i a)
    (h0 : ∀ i, 1 / 2 ≤ g i none)
    (ht : ∀ i, s ≤ 8 * (d i * g i (some i)))
    (lottery : ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → mix w g ∈ F)
    (hC : 1 ≤ C) (hgood : Simultaneous F C) : (m : ℝ) ≤ 128 * C := by
  obtain ⟨u, hu, ha⟩ := hgood
  have hCp : 0 < C := by linarith
  have hd : ∀ i, 0 < d i := fun i => hs.trans_le (hsmall i)
  have hn : ∀ a, 0 ≤ u a := fun a => (hbound u hu a).1
  have hb : (∑ r : Fin m, d r * lowerTail u (r.val + 1)) ≤ 8 * s := by
    calc
      _ ≤ ∑ i : Fin m, tailMass d i * u (some i) :=
        weighted_lowerTail_le u hn d (fun i => (hd i).le)
      _ ≤ ∑ i : Fin m, 2 * (d i * u (some i)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (tailMass_le d (fun j => (hd j).le) gap i)
          (hn (some i))
      _ ≤ 8 * s := by
        rw [← Finset.mul_sum]
        linarith [budget u hu]
  have hpoint (r : Fin m) : s ≤ 16 * C * (d r * lowerTail u (r.val + 1)) := by
    obtain ⟨w, hw, hw1, hwfloor⟩ := target_lottery d hs hsmall gap g hg h0 ht r
    have hbench := lowerTail_le_benchmark hbound (lottery w hw hw1) r
    have hap := ha (r.val + 1) (Nat.succ_pos _) (Nat.succ_le_succ (Nat.le_of_lt r.isLt))
    have hq := (hwfloor.trans hbench).trans ((div_le_iff₀ hCp).mp hap)
    calc
      s ≤ lowerTail u (r.val + 1) * C * (16 * d r) :=
        (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) (hd r))).mp hq
      _ = _ := by ring
  have htotal : (m : ℝ) * s ≤ (128 * C) * s := by
    calc
      (m : ℝ) * s = ∑ _r : Fin m, s := by simp [nsmul_eq_mul]
      _ ≤ ∑ r : Fin m, 16 * C * (d r * lowerTail u (r.val + 1)) :=
        Finset.sum_le_sum fun r _ => hpoint r
      _ = 16 * C * (∑ r : Fin m, d r * lowerTail u (r.val + 1)) := by
        rw [Finset.mul_sum]
      _ ≤ 16 * C * (8 * s) := mul_le_mul_of_nonneg_left hb (by linarith)
      _ = _ := by ring
  by_contra h
  exact (not_lt_of_ge htotal) (mul_lt_mul_of_pos_right (lt_of_not_ge h) hs)

end FairSelection



namespace FairSelection

open Finset MeasureTheory

variable {m : ℕ}

/-- Log-concavity is imposed on the positive part of the survival function,
including convexity of that part. The zero extension is then log-concave. -/
def continuousMHR (p : Measure ℝ) : Prop :=
  p ≪ volume ∧
  ∀ x y : ℝ, 0 < p.real (Set.Ioi x) → 0 < p.real (Set.Ioi y) →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      0 < p.real (Set.Ioi (a * x + b * y)) ∧
      a * Real.log (p.real (Set.Ioi x)) + b * Real.log (p.real (Set.Ioi y)) ≤
        Real.log (p.real (Set.Ioi (a * x + b * y)))

/-- The independent prior is specified by its marginal probability laws. -/
def IsInstance (μ : Candidate m → Measure ℝ) (V : ℝ) : Prop :=
  ∀ a, IsProbabilityMeasure (μ a) ∧
    (∀ᵐ x ∂(μ a), x ∈ Set.Icc (1 : ℝ) V) ∧ continuousMHR (μ a)

/-- A scheme is described by local signal kernels and the induced law of
observations. Independence of values and conditional independence of the
local draws give the rectangle product rule. Bayes' identity is tested on
all local signal events against every affine function of the value.
Taking the constant function one gives the signal marginal identity.
The product rule makes the own-signal posterior also the posterior given
the whole signal vector. The receiver can randomize among maximizers. -/
structure Scheme (μ : Candidate m → Measure ℝ) (S : Candidate m → Type)
    [∀ a, MeasurableSpace (S a)] where
  kernel : ∀ a, ℝ → Measure (S a)
  kernelProb : ∀ a x, IsProbabilityMeasure (kernel a x)
  kernelMeas : ∀ a (B : Set (S a)), MeasurableSet B →
    Measurable (fun x => (kernel a x).real B)
  law : Measure (∀ a, S a)
  lawProb : IsProbabilityMeasure law
  independent : ∀ B : ∀ a, Set (S a), (∀ a, MeasurableSet (B a)) →
    law.real {z | ∀ a, z a ∈ B a} = ∏ a, law.real {z | z a ∈ B a}
  post : ∀ a, S a → ℝ
  postMeas : ∀ a, Measurable (post a)
  postInt : ∀ a, Integrable (fun z => post a (z a)) law
  bayes : ∀ a (B : Set (S a)), MeasurableSet B → ∀ b c : ℝ,
    (∫ z in (fun z : (∀ j, S j) => z a) ⁻¹' B, b * post a (z a) + c ∂law) =
      ∫ v, (b * v + c) * (kernel a v).real B ∂(μ a)
  win : Candidate m → (∀ a, S a) → ℝ
  winMeas : ∀ a, Measurable (win a)
  selection : ∀ᵐ z ∂law,
    (∀ a, 0 ≤ win a z) ∧ (∑ a, win a z) = 1 ∧
      ∀ a, 0 < win a z → ∀ j, post j (z j) ≤ post a (z a)
  payoffInt : ∀ a, Integrable (fun z => win a z * post a (z a)) law

/-- By conditional expectation this is the expected value times the
indicator of being chosen, including the receiver's tie randomization. -/
def Scheme.utility {μ : Candidate m → Measure ℝ} {S : Candidate m → Type}
    [∀ a, MeasurableSpace (S a)] (e : Scheme μ S) (a : Candidate m) : ℝ :=
  ∫ z, e.win a z * e.post a (z a) ∂e.law

/-- The signal spaces themselves may depend on the publicly drawn scheme. -/
structure Design (μ : Candidate m → Measure ℝ) where
  S : Candidate m → Type
  space : ∀ a, MeasurableSpace (S a)
  run : @Scheme m μ S space

def Design.utility {μ : Candidate m → Measure ℝ} (D : Design μ) : Candidate m → ℝ :=
  @Scheme.utility m μ D.S D.space D.run

/-- The public draw uses a probability law independent of the values.
Every branch uses the same prior. Utilities are averaged before sorting. -/
def feasible (μ : Candidate m → Measure ℝ) : Set (Candidate m → ℝ) :=
  {u | ∃ (T : Type) (mT : MeasurableSpace T),
    letI : MeasurableSpace T := mT
    ∃ (P : Measure T) (D : T → Design μ), IsProbabilityMeasure P ∧
      (∀ a, Integrable (fun t => (D t).utility a) P) ∧
      u = fun a => ∫ t, (D t).utility a ∂P}

/-- The quantifiers in the universal approximation question. -/
def HasUniversalFactor : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ∀ V : ℝ, 1 < V →
    ∀ μ : Candidate m → Measure ℝ, IsInstance μ V → Simultaneous (feasible μ) C

/-- A measurable score whose integral on every observable event is
nonnegative must be nonnegative almost surely. -/
private lemma ae_nonneg_by_tests {Ω A : Type} [MeasurableSpace Ω]
    [MeasurableSpace A] (P : Measure Ω) (Y : Ω → A) (hY : Measurable Y)
    (f : A → ℝ) (hf : Measurable f) (hi : Integrable (fun w => f (Y w)) P)
    (ht : ∀ B : Set A, MeasurableSet B → 0 ≤ ∫ w in Y ⁻¹' B, f (Y w) ∂P) :
    ∀ᵐ w ∂P, 0 ≤ f (Y w) := by
  let B := {a | f a < 0}
  have hB : MeasurableSet B := measurableSet_lt hf measurable_const
  have hA : MeasurableSet (Y ⁻¹' B) := hY hB
  have hp : ∀ᵐ w ∂(P.restrict (Y ⁻¹' B)), 0 ≤ -f (Y w) := by
    filter_upwards [ae_restrict_mem hA] with w hw
    exact neg_nonneg.mpr (le_of_lt (show f (Y w) < 0 from hw))
  have hz : (∫ w in Y ⁻¹' B, -f (Y w) ∂P) = 0 := by
    apply le_antisymm
    · rw [integral_neg]
      exact neg_nonpos.mpr (ht B hB)
    · exact integral_nonneg_of_ae hp
  have hneg : Integrable (fun w => -f (Y w)) (P.restrict (Y ⁻¹' B)) :=
    hi.neg.integrableOn
  have he : ∀ᵐ w ∂(P.restrict (Y ⁻¹' B)), -f (Y w) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hp hneg).mp hz
  have he' : ∀ᵐ w ∂P, w ∈ Y ⁻¹' B → -f (Y w) = 0 :=
    (ae_restrict_iff' hA).mp he
  filter_upwards [he'] with w hw
  by_contra hn
  have hx := lt_of_not_ge hn
  have hzero := hw (show w ∈ Y ⁻¹' B from hx)
  linarith

namespace Scheme

variable {μ : Candidate m → Measure ℝ} {S : Candidate m → Type}
    [∀ a, MeasurableSpace (S a)]

lemma affine_nonneg (e : Scheme μ S) (a : Candidate m) (b c : ℝ)
    (hv : ∀ᵐ v ∂(μ a), 0 ≤ b * v + c) :
    ∀ᵐ z ∂e.law, 0 ≤ b * e.post a (z a) + c := by
  letI : IsProbabilityMeasure e.law := e.lawProb
  refine ae_nonneg_by_tests e.law (fun z => z a) (measurable_pi_apply a)
    (fun t => b * e.post a t + c)
    ((measurable_const.mul (e.postMeas a)).add measurable_const)
    (((e.postInt a).const_mul b).add (integrable_const c)) ?_
  intro B hB
  rw [e.bayes a B hB b c]
  apply integral_nonneg_of_ae
  filter_upwards [hv] with v h
  exact mul_nonneg h ENNReal.toReal_nonneg

lemma prior_mean (e : Scheme μ S) (a : Candidate m) :
    (∫ z, e.post a (z a) ∂e.law) = ∫ v, v ∂(μ a) := by
  have hk (v : ℝ) : (e.kernel a v).real Set.univ = 1 := by
    letI : IsProbabilityMeasure (e.kernel a v) := e.kernelProb a v
    simp [Measure.real]
  simpa only [Set.preimage_univ, Measure.restrict_univ, one_mul, add_zero, hk, mul_one]
    using e.bayes a Set.univ MeasurableSet.univ 1 0

lemma posterior_interval (e : Scheme μ S) (a : Candidate m) (M : ℝ)
    (hv : ∀ᵐ v ∂(μ a), 0 ≤ v ∧ v ≤ M) :
    ∀ᵐ z ∂e.law, 0 ≤ e.post a (z a) ∧ e.post a (z a) ≤ M := by
  have hlo := e.affine_nonneg a 1 0 (by
    filter_upwards [hv] with v h
    simpa only [one_mul, add_zero] using h.1)
  have hhi := e.affine_nonneg a (-1) M (by
    filter_upwards [hv] with v h
    linarith [h.2])
  filter_upwards [hlo, hhi] with z hl hh
  constructor <;> linarith

end Scheme

/-- In the counterexample the distinguished value is at most two and
challenger i has upper endpoint two minus its cost. -/
def cost (d : Fin m → ℝ) : Candidate m → ℝ
  | none => 0
  | some i => d i

def CapSupport (μ : Candidate m → Measure ℝ) (d : Fin m → ℝ) : Prop :=
  ∀ a, ∀ᵐ v ∂(μ a), 0 ≤ v ∧ v ≤ 2 - cost d a

/-- The same affine constraints hold pointwise, conditionally on the
scheme, and after averaging over the public draw. -/
def PayoffEstimate (d : Fin m → ℝ) (x : ℝ) (u : Candidate m → ℝ) : Prop :=
  (∀ a, 0 ≤ u a ∧ u a ≤ 2) ∧
    (∑ a, cost d a * u a) ≤ 2 * (2 - x)

lemma selection_estimate (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i)
    (x w : Candidate m → ℝ)
    (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 2 - cost d a)
    (hw : ∀ a, 0 ≤ w a) (hw1 : (∑ a, w a) = 1)
    (hmax : ∀ a, 0 < w a → ∀ j, x j ≤ x a) :
    PayoffEstimate d (x none) (fun a => w a * x a) := by
  have hc (a : Candidate m) : 0 ≤ cost d a := by
    cases a with
    | none => exact le_rfl
    | some i => exact hd i
  have hle (a : Candidate m) : x a ≤ 2 := by linarith [(hx a).2, hc a]
  constructor
  · intro a
    have hwa : w a ≤ 1 := by
      rw [← hw1]
      exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ a)
    exact ⟨mul_nonneg (hw a) (hx a).1,
      (mul_le_mul hwa (hle a) (hx a).1 zero_le_one).trans_eq (one_mul _)⟩
  · calc
      _ ≤ ∑ a : Candidate m, w a * (2 * (2 - x none)) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases h : 0 < w a
        · have hb : cost d a * x a ≤ 2 * (2 - x none) := by
            calc
              _ ≤ cost d a * 2 := mul_le_mul_of_nonneg_left (hle a) (hc a)
              _ ≤ _ := by linarith [(hx a).2, hmax a h none]
          calc
            _ = w a * (cost d a * x a) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hb (hw a)
        · have hz := le_antisymm (le_of_not_gt h) (hw a)
          simp [hz]
      _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma integrate_finite_sum {Ω ι : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) P)
    (T : Finset ι) :
    Integrable (fun z => ∑ i ∈ T, f i z) P ∧
    (∫ z, ∑ i ∈ T, f i z ∂P) = ∑ i ∈ T, ∫ z, f i z ∂P := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hf i).add ih.1, ?_⟩
    rw [integral_add (hf i) ih.1, ih.2]

lemma average_estimate {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (d : Fin m → ℝ) (x : Ω → ℝ)
    (u : Ω → Candidate m → ℝ) (hx : Integrable x P)
    (hu : ∀ a, Integrable (fun z => u z a) P)
    (h : ∀ᵐ z ∂P, PayoffEstimate d (x z) (u z)) :
    PayoffEstimate d (∫ z, x z ∂P) (fun a => ∫ z, u z a ∂P) := by
  constructor
  · intro a
    constructor
    · exact integral_nonneg_of_ae (h.mono fun z hz => (hz.1 a).1)
    · calc
        _ ≤ ∫ _z, (2 : ℝ) ∂P :=
          integral_mono_ae (hu a) (integrable_const 2) (h.mono fun z hz => (hz.1 a).2)
        _ = 2 := by simp [integral_const, Measure.real]
  · let f := fun (a : Candidate m) (z : Ω) => cost d a * u z a
    have hf : ∀ a, Integrable (f a) P := fun a => (hu a).const_mul (cost d a)
    have hs := integrate_finite_sum P f hf Finset.univ
    have hi : Integrable (fun z => 2 * (2 - x z)) P :=
      ((integrable_const (2 : ℝ)).sub hx).const_mul 2
    calc
      _ = ∫ z, ∑ a, f a z ∂P := by
        rw [hs.2]
        simp only [f, integral_const_mul]
      _ ≤ ∫ z, 2 * (2 - x z) ∂P :=
        integral_mono_ae hs.1 hi (h.mono fun z hz => hz.2)
      _ = _ := by
        rw [integral_const_mul, integral_sub (integrable_const (2 : ℝ)) hx]
        simp [integral_const, Measure.real]

lemma Scheme.estimate {μ : Candidate m → Measure ℝ} {S : Candidate m → Type}
    [∀ a, MeasurableSpace (S a)] (e : Scheme μ S) (d : Fin m → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hc : CapSupport μ d) :
    PayoffEstimate d (∫ v, v ∂(μ none)) e.utility := by
  letI : IsProbabilityMeasure e.law := e.lawProb
  have ha : ∀ᵐ z ∂e.law, ∀ a,
      0 ≤ e.post a (z a) ∧ e.post a (z a) ≤ 2 - cost d a := by
    exact ae_all_iff.mpr fun a => e.posterior_interval a _ (hc a)
  have h := average_estimate e.law d (fun z => e.post none (z none))
    (fun z a => e.win a z * e.post a (z a)) (e.postInt none) e.payoffInt (by
      filter_upwards [ha, e.selection] with z hz hw
      exact selection_estimate d hd (fun a => e.post a (z a)) (fun a => e.win a z)
        hz hw.1 hw.2.1 hw.2.2)
  rw [e.prior_mean none] at h
  exact h

lemma Design.estimate {μ : Candidate m → Measure ℝ} (D : Design μ)
    (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i) (hc : CapSupport μ d) :
    PayoffEstimate d (∫ v, v ∂(μ none)) D.utility := by
  letI : ∀ a, MeasurableSpace (D.S a) := D.space
  exact D.run.estimate d hd hc

lemma feasible_estimate {μ : Candidate m → Measure ℝ} (d : Fin m → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hc : CapSupport μ d)
    {u : Candidate m → ℝ} (hu : u ∈ feasible μ) :
    PayoffEstimate d (∫ v, v ∂(μ none)) u := by
  rcases hu with ⟨T, mT, P, D, hp, hi, rfl⟩
  letI : MeasurableSpace T := mT
  letI : IsProbabilityMeasure P := hp
  have h := average_estimate P d (fun _ => ∫ v, v ∂(μ none))
    (fun t => (D t).utility) (integrable_const _) hi
    (Filter.Eventually.of_forall fun t => (D t).estimate d hd hc)
  simpa [integral_const, Measure.real] using h

/-- A common budget valid for every public lottery and every admissible
signal space. It only uses the prior mean and the upper endpoints. -/
lemma feasible_budget {μ : Candidate m → Measure ℝ} {s : ℝ}
    (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i) (hc : CapSupport μ d)
    (hmean : 2 - s ≤ ∫ v, v ∂(μ none))
    {u : Candidate m → ℝ} (hu : u ∈ feasible μ) :
    (∑ i : Fin m, d i * u (some i)) ≤ 2 * s := by
  have h := (feasible_estimate d hd hc hu).2
  have hsplit : (Finset.univ : Finset (Candidate m)) =
      insert none ((Finset.univ : Finset (Fin m)).image some) := by
    ext a
    cases a <;> simp
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image some_inj.injOn] at h
  simp only [cost, zero_mul, zero_add] at h
  linarith

/-- Finite probability laws will also be used for the binary signals. -/
def atomLaw {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    (w : ι → ℝ) (z : ι → Ω) : Measure Ω :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (z i)

lemma atomLaw_integral {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (w : ι → ℝ) (z : ι → Ω)
    (hw : ∀ i, 0 ≤ w i) (f : Ω → ℝ) :
    Integrable f (atomLaw w z) ∧
      (∫ x, f x ∂(atomLaw w z)) = ∑ i, w i * f (z i) := by
  classical
  unfold atomLaw
  generalize (Finset.univ : Finset ι) = T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hid : Integrable f (Measure.dirac (z i)) := by
      apply integrable_dirac
      apply eNorm_lt_top
    have hin : Integrable f (ENNReal.ofReal (w i) • Measure.dirac (z i)) :=
      hid.smul_measure ENNReal.ofReal_ne_top
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨hin.add_measure ih.1, ?_⟩
    rw [integral_add_measure hin ih.1, ih.2, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]

lemma atomLaw_prob {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (w : ι → ℝ) (z : ι → Ω)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1) :
    IsProbabilityMeasure (atomLaw w z) := by
  have h : ((atomLaw w z) Set.univ).toReal = 1 := by
    simpa [integral_const, Measure.real, smul_eq_mul, hw1] using
      (atomLaw_integral w z hw (fun _ => (1 : ℝ))).2
  have hf : (atomLaw w z) Set.univ ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.toReal_top] at h
    norm_num at h
  constructor
  rw [← ENNReal.ofReal_toReal hf, h, ENNReal.ofReal_one]

lemma public_mix {μ : Candidate m → Measure ℝ} (D : Fin m → Design μ)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1) :
    mix w (fun i => (D i).utility) ∈ feasible μ := by
  letI : MeasurableSpace (Fin m) := ⊤
  letI : MeasurableSingletonClass (Fin m) := ⟨fun _ => trivial⟩
  let P : Measure (Fin m) := atomLaw w id
  have hp : IsProbabilityMeasure P := atomLaw_prob w id hw hw1
  refine ⟨Fin m, inferInstance, P, D, hp, ?_, ?_⟩
  · intro a
    exact (atomLaw_integral w id hw (fun i => (D i).utility a)).1
  · funext a
    exact (atomLaw_integral w id hw (fun i => (D i).utility a)).2.symm

/-- The remaining construction needs one local targeting scheme for each
challenger. The public lotteries and the upper bound follow from the model. -/
theorem factor_bound_for_designs {μ : Candidate m → Measure ℝ} {s C : ℝ}
    (d : Fin m → ℝ) (hs : 0 < s) (hsmall : ∀ i, s ≤ d i)
    (gap : ∀ i j, i < j → 2 * d j ≤ d i) (hc : CapSupport μ d)
    (hmean : 2 - s ≤ ∫ v, v ∂(μ none))
    (D : Fin m → Design μ)
    (h0 : ∀ i, 1 / 2 ≤ (D i).utility none)
    (ht : ∀ i, s ≤ 8 * (d i * (D i).utility (some i)))
    (hC : 1 ≤ C) (hgood : Simultaneous (feasible μ) C) :
    (m : ℝ) ≤ 128 * C := by
  have hd : ∀ i, 0 ≤ d i := fun i => hs.le.trans (hsmall i)
  refine factor_bound (V := 2) d hs hsmall gap ?_ ?_
    (fun i => (D i).utility) ?_ h0 ht (public_mix D) hC hgood
  · intro u hu
    exact (feasible_estimate d hd hc hu).1
  · intro u hu
    linarith [feasible_budget d hd hc hmean hu]
  · intro i a
    exact (((D i).estimate d hd hc).1 a).1

/-- Arbitrarily many separated positive endpoint gaps are available while
keeping every gap at most one sixteenth. -/
lemma separated_parameters (m : ℕ) :
    ∃ (s : ℝ) (d : Fin m → ℝ), 0 < s ∧ (∀ i, s ≤ d i) ∧
      (∀ i, d i ≤ 1 / 16) ∧ (∀ i j, i < j → 2 * d j ≤ d i) := by
  let f : ℕ → ℝ := fun i => ((1 : ℝ) / 2) ^ (i + 4)
  have hnext (j : ℕ) : f (j + 1) = f j * (1 / 2) := by
    unfold f
    rw [show j + 1 + 4 = j + 4 + 1 by ring, pow_succ]
  have ha : Antitone f := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step j _ ih =>
      have hj : 0 < f j := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _
      refine le_trans ?_ ih
      exact (hnext j).le.trans (by linarith)
  refine ⟨f m, fun i => f i.val, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _,
    fun i => ha (Nat.le_of_lt i.isLt), ?_, ?_⟩
  · intro i
    exact (ha (Nat.zero_le i.val)).trans (by norm_num [f])
  · intro i j hij
    have h := ha (show i.val + 1 ≤ j.val from hij)
    rw [hnext i.val] at h
    linarith

end FairSelection




namespace FairSelection

open MeasureTheory

/-- Uniform mass `p` on the half-open interval `(l,r]`. -/
def slab (l r p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (p / (r - l)) • volume.restrict (Set.Ioc l r)

variable {l r p : ℝ}

lemma slab_mass (hlr : l < r) (hp : 0 ≤ p) :
    slab l r p Set.univ = ENNReal.ofReal p := by
  have h := sub_pos.mpr hlr
  rw [slab, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (div_nonneg hp h.le), div_mul_cancel₀ _ h.ne']

lemma slab_finite (hlr : l < r) (hp : 0 ≤ p) : IsFiniteMeasure (slab l r p) := by
  constructor
  rw [slab_mass hlr hp]
  exact ENNReal.ofReal_lt_top

lemma slab_ac (l r p : ℝ) : slab l r p ≪ volume := by
  intro S hS
  have he : volume (S ∩ Set.Ioc l r) = 0 :=
    measure_mono_null Set.inter_subset_left hS
  rw [slab, Measure.smul_apply, Measure.restrict_apply' measurableSet_Ioc,
    he, smul_zero]

lemma slab_ae (l r p : ℝ) : ∀ᵐ x ∂(slab l r p), x ∈ Set.Ioc l r := by
  rw [ae_iff]
  change slab l r p (Set.Ioc l r)ᶜ = 0
  have he : (Set.Ioc l r)ᶜ ∩ Set.Ioc l r = ∅ := by
    ext x
    simp
  rw [slab, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc.compl,
    he, measure_empty, smul_zero]

lemma slab_survival (hlr : l < r) (hp : 0 ≤ p) (x : ℝ) :
    (slab l r p).real (Set.Ioi x) =
      if x ≤ l then p else if x ≤ r then p / (r - l) * (r - x) else 0 := by
  have he : Set.Ioi x ∩ Set.Ioc l r = Set.Ioc (max x l) r := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, max_lt_iff, and_assoc]
  have h := sub_pos.mpr hlr
  rw [Measure.real, slab, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioi, he, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hp h.le)]
  rcases le_or_gt x l with hx | hx
  · rw [max_eq_right hx, if_pos hx, ENNReal.toReal_ofReal h.le,
      div_mul_cancel₀ _ h.ne']
  · rw [max_eq_left hx.le, if_neg (not_le.mpr hx)]
    rcases le_or_gt x r with hy | hy
    · rw [if_pos hy, ENNReal.toReal_ofReal (sub_nonneg.mpr hy)]
    · rw [if_neg (not_le.mpr hy), ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hy.le),
        ENNReal.toReal_zero, mul_zero]

lemma slab_integrable (l r p : ℝ) : Integrable (fun x : ℝ => x) (slab l r p) := by
  have hi : IntegrableOn (fun x : ℝ => x) (Set.Icc l r) volume :=
    continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  have hj : Integrable (fun x : ℝ => x) (volume.restrict (Set.Ioc l r)) :=
    hi.mono_set Set.Ioc_subset_Icc_self
  exact hj.smul_measure ENNReal.ofReal_ne_top

lemma slab_firstMoment (hlr : l < r) (hp : 0 ≤ p) :
    (∫ x, x ∂(slab l r p)) = p * ((l + r) / 2) := by
  have he : (∫ x in Set.Ioc l r, x) = (r - l) * ((l + r) / 2) := by
    rw [← intervalIntegral.integral_of_le hlr.le, integral_id]
    ring
  have h := sub_pos.mpr hlr
  rw [slab, integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg hp h.le),
    smul_eq_mul, he, ← mul_assoc, div_mul_cancel₀ _ h.ne']

/-- An affine Bayes test for a kernel probability constant on this interval. -/
lemma slab_test (hlr : l < r) (hp : 0 ≤ p) (g : ℝ → ℝ) (q : ℝ)
    (hg : ∀ x ∈ Set.Ioc l r, g x = q) (b c : ℝ) :
    Integrable (fun x => (b * x + c) * g x) (slab l r p) ∧
    (∫ x, (b * x + c) * g x ∂(slab l r p)) =
      p * ((b * ((l + r) / 2) + c) * q) := by
  haveI : IsFiniteMeasure (slab l r p) := slab_finite hlr hp
  have hv := slab_integrable l r p
  have ha : Integrable (fun x => b * x + c) (slab l r p) :=
    (hv.const_mul b).add (integrable_const c)
  have he : (fun x => (b * x + c) * g x) =ᵐ[slab l r p]
      (fun x => (b * x + c) * q) := by
    filter_upwards [slab_ae l r p] with x hx
    simp only [hg x hx]
  refine ⟨(ha.mul_const q).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_mul_const,
    integral_add (hv.const_mul b) (integrable_const c), integral_const_mul,
    slab_firstMoment hlr hp, integral_const, Measure.real, slab_mass hlr hp,
    ENNReal.toReal_ofReal hp, smul_eq_mul]
  ring

/-- A continuous prior with two constant density pieces. Increasing density
makes the survival concave up to the upper endpoint. -/
structure TwoPiece where
  cut : ℝ
  cap : ℝ
  mass : ℝ
  cut_gt : 1 < cut
  cap_gt : cut < cap
  mass_pos : 0 < mass
  mass_lt : mass < 1
  slope : mass / (cut - 1) ≤ (1 - mass) / (cap - cut)

namespace TwoPiece

variable (D : TwoPiece)

def law : Measure ℝ :=
  slab 1 D.cut D.mass + slab D.cut D.cap (1 - D.mass)

def lowMean : ℝ := (1 + D.cut) / 2

def highMean : ℝ := (D.cut + D.cap) / 2

def lowDensity : ℝ := D.mass / (D.cut - 1)

def highDensity : ℝ := (1 - D.mass) / (D.cap - D.cut)

instance law_probability : IsProbabilityMeasure D.law := by
  constructor
  rw [law, Measure.add_apply, slab_mass D.cut_gt D.mass_pos.le,
    slab_mass D.cap_gt (sub_nonneg.mpr D.mass_lt.le),
    ← ENNReal.ofReal_add D.mass_pos.le (sub_nonneg.mpr D.mass_lt.le),
    show D.mass + (1 - D.mass) = 1 by ring, ENNReal.ofReal_one]

lemma law_ac : D.law ≪ volume := by
  intro S hS
  have h₁ : slab 1 D.cut D.mass S = 0 := slab_ac _ _ _ hS
  have h₂ : slab D.cut D.cap (1 - D.mass) S = 0 := slab_ac _ _ _ hS
  rw [law, Measure.add_apply, h₁, h₂, add_zero]

lemma supported : ∀ᵐ x ∂D.law, x ∈ Set.Icc (1 : ℝ) D.cap := by
  rw [law, ae_add_measure_iff]
  constructor
  · filter_upwards [slab_ae 1 D.cut D.mass] with x hx
    exact ⟨hx.1.le, hx.2.trans D.cap_gt.le⟩
  · filter_upwards [slab_ae D.cut D.cap (1 - D.mass)] with x hx
    exact ⟨D.cut_gt.le.trans hx.1.le, hx.2⟩

lemma test (g : ℝ → ℝ) (q₁ q₂ : ℝ)
    (h₁ : ∀ x ∈ Set.Ioc 1 D.cut, g x = q₁)
    (h₂ : ∀ x ∈ Set.Ioc D.cut D.cap, g x = q₂) (b c : ℝ) :
    (∫ x, (b * x + c) * g x ∂D.law) =
      D.mass * ((b * D.lowMean + c) * q₁) +
      (1 - D.mass) * ((b * D.highMean + c) * q₂) := by
  have ha := slab_test D.cut_gt D.mass_pos.le g q₁ h₁ b c
  have hb := slab_test D.cap_gt (sub_nonneg.mpr D.mass_lt.le) g q₂ h₂ b c
  rw [law, integral_add_measure ha.1 hb.1, ha.2, hb.2]
  <;> rfl

lemma mean : (∫ x, x ∂D.law) =
    D.mass * D.lowMean + (1 - D.mass) * D.highMean := by
  simpa only [one_mul, add_zero, mul_one] using
    D.test (fun _ => 1) 1 1 (fun _ _ => rfl) (fun _ _ => rfl) 1 0

/-- The three supporting affine functions of the survival below the cap. -/
def profile (x : ℝ) : ℝ :=
  min 1 (min (D.lowDensity * (D.cut - x) + (1 - D.mass))
    (D.highDensity * (D.cap - x)))

lemma survival (x : ℝ) : D.law.real (Set.Ioi x) =
    if x ≤ D.cap then D.profile x else 0 := by
  haveI : IsFiniteMeasure (slab 1 D.cut D.mass) :=
    slab_finite D.cut_gt D.mass_pos.le
  haveI : IsFiniteMeasure (slab D.cut D.cap (1 - D.mass)) :=
    slab_finite D.cap_gt (sub_nonneg.mpr D.mass_lt.le)
  have hs : D.law.real (Set.Ioi x) =
      (slab 1 D.cut D.mass).real (Set.Ioi x) +
      (slab D.cut D.cap (1 - D.mass)).real (Set.Ioi x) := by
    unfold law Measure.real
    rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [hs, slab_survival D.cut_gt D.mass_pos.le,
    slab_survival D.cap_gt (sub_nonneg.mpr D.mass_lt.le)]
  have hL : D.lowDensity * (D.cut - 1) = D.mass :=
    div_mul_cancel₀ _ (sub_pos.mpr D.cut_gt).ne'
  have hR : D.highDensity * (D.cap - D.cut) = 1 - D.mass :=
    div_mul_cancel₀ _ (sub_pos.mpr D.cap_gt).ne'
  have hpos : 0 ≤ D.lowDensity :=
    div_nonneg D.mass_pos.le (sub_nonneg.mpr D.cut_gt.le)
  have hgap : D.lowDensity ≤ D.highDensity := D.slope
  by_cases hcap : x ≤ D.cap
  · simp only [if_pos hcap, profile]
    by_cases hcut : x ≤ D.cut
    · have hlines : D.lowDensity * (D.cut - x) + (1 - D.mass) ≤
          D.highDensity * (D.cap - x) := by
        have h := mul_le_mul_of_nonneg_right hgap (sub_nonneg.mpr hcut)
        linarith only [h, hR]
      simp only [if_pos hcut, min_eq_left hlines]
      by_cases hx : x ≤ 1
      · have h₁ : 1 ≤ D.lowDensity * (D.cut - x) + (1 - D.mass) := by
          have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hx D.cut) hpos
          linarith only [h, hL]
        rw [if_pos hx, min_eq_left h₁]
        ring
      · have h₁ : D.lowDensity * (D.cut - x) + (1 - D.mass) ≤ 1 := by
          have h := mul_le_mul_of_nonneg_left
            (sub_le_sub_left (lt_of_not_ge hx).le D.cut) hpos
          linarith only [h, hL]
        rw [if_neg hx, min_eq_right h₁] <;> rfl
    · have hx : ¬ x ≤ 1 := fun h => hcut (h.trans D.cut_gt.le)
      have hlines : D.highDensity * (D.cap - x) ≤
          D.lowDensity * (D.cut - x) + (1 - D.mass) := by
        have h := mul_le_mul_of_nonneg_right hgap
          (sub_nonneg.mpr (lt_of_not_ge hcut).le)
        linarith only [h, hR]
      have h₁ : D.lowDensity * (D.cut - x) + (1 - D.mass) ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left
          (sub_le_sub_left (lt_of_not_ge hx).le D.cut) hpos
        linarith only [h, hL]
      simp only [if_neg hx, if_neg hcut, zero_add, min_eq_right hlines,
        min_eq_right (hlines.trans h₁)]
      <;> rfl
  · have hcut : ¬ x ≤ D.cut := fun h => hcap (h.trans D.cap_gt.le)
    have hx : ¬ x ≤ 1 := fun h => hcut (h.trans D.cut_gt.le)
    simp only [if_neg hcap, if_neg hcut, if_neg hx, add_zero]

lemma profile_concave (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * D.profile x + b * D.profile y ≤ D.profile (a * x + b * y) := by
  have part (d c e : ℝ) (h : ∀ z, D.profile z ≤ d * (c - z) + e) :
      a * D.profile x + b * D.profile y ≤ d * (c - (a * x + b * y)) + e := by
    calc
      _ ≤ a * (d * (c - x) + e) + b * (d * (c - y) + e) :=
        add_le_add (mul_le_mul_of_nonneg_left (h x) ha)
          (mul_le_mul_of_nonneg_left (h y) hb)
      _ = d * ((a + b) * c - (a * x + b * y)) + (a + b) * e := by ring
      _ = _ := by rw [hab, one_mul, one_mul]
  refine le_min ?_ (le_min ?_ ?_)
  · have h₁ : ∀ z, D.profile z ≤ 1 := fun _ => min_le_left _ _
    simpa only [mul_one, hab] using
      add_le_add (mul_le_mul_of_nonneg_left (h₁ x) ha)
        (mul_le_mul_of_nonneg_left (h₁ y) hb)
  · apply part D.lowDensity D.cut (1 - D.mass)
    intro z
    unfold profile
    exact (min_le_right _ _).trans (min_le_left _ _)
  · have h₂ : ∀ z, D.profile z ≤ D.highDensity * (D.cap - z) + 0 := by
      intro z
      rw [add_zero]
      unfold profile
      exact (min_le_right _ _).trans (min_le_right _ _)
    simpa only [add_zero] using part D.highDensity D.cap 0 h₂

private lemma log_chord {x y z a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hm : a * x + b * y ≤ z) :
    0 < z ∧ a * Real.log x + b * Real.log y ≤ Real.log z := by
  have hz : 0 < z := by
    rcases eq_or_lt_of_le ha with h | h
    · have hb' : b = 1 := by linarith
      rw [← h, hb', zero_mul, zero_add, one_mul] at hm
      exact hy.trans_le hm
    · exact (add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)).trans_le hm
  have h₁ : Real.log x - Real.log z ≤ x / z - 1 := by
    rw [← Real.log_div hx.ne' hz.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hz)
  have h₂ : Real.log y - Real.log z ≤ y / z - 1 := by
    rw [← Real.log_div hy.ne' hz.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy hz)
  have hs : a * (x / z) + b * (y / z) ≤ 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_one hz]
    exact hm
  have he : (a + b) * Real.log z = Real.log z := by rw [hab, one_mul]
  refine ⟨hz, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb,
    hs, he, hab]

/-- The actual survival, including its zero extension, satisfies the MHR
condition used in the economic statement. -/
theorem mhr : continuousMHR D.law := by
  refine ⟨D.law_ac, ?_⟩
  intro x y hx hy a b ha hb hab
  have hcap (z : ℝ) (hz : 0 < D.law.real (Set.Ioi z)) : z ≤ D.cap := by
    by_contra hn
    rw [D.survival, if_neg hn] at hz
    exact (lt_irrefl 0) hz
  have hxc := hcap x hx
  have hyc := hcap y hy
  have hzc : a * x + b * y ≤ D.cap := by
    calc
      _ ≤ a * D.cap + b * D.cap :=
        add_le_add (mul_le_mul_of_nonneg_left hxc ha)
          (mul_le_mul_of_nonneg_left hyc hb)
      _ = D.cap := by rw [← add_mul, hab, one_mul]
  apply log_chord hx hy ha hb hab
  rw [D.survival x, if_pos hxc, D.survival y, if_pos hyc,
    D.survival (a * x + b * y), if_pos hzc]
  exact D.profile_concave x y a b ha hb hab

end TwoPiece

end FairSelection



namespace FairSelection

open MeasureTheory Finset

/-- A finite Bernoulli observation, with `true` having probability p. -/
local instance bitSpace : MeasurableSpace Bool := ⊤
local instance bitSingleton : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩

def coinWeight (p : ℝ) (t : Bool) : ℝ := if t then p else 1 - p

def coin (p : ℝ) : Measure Bool := atomLaw (coinWeight p) id

lemma coinWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : Bool) :
    0 ≤ coinWeight p t := by
  cases t with
  | false => exact sub_nonneg.mpr hp.2
  | true => exact hp.1

lemma coin_probability {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (coin p) := by
  refine atomLaw_prob (coinWeight p) id (coinWeight_nonneg hp) ?_
  simp [coinWeight]

lemma coin_integral {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    (∫ t, f t ∂(coin p)) = p * f true + (1 - p) * f false := by
  simpa [coin, Fintype.sum_bool, coinWeight, add_comm] using
    (atomLaw_integral (coinWeight p) id (coinWeight_nonneg hp) f).2

def bitMark (B : Set Bool) (t : Bool) : ℝ := B.indicator (fun _ => 1) t

lemma coin_on {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (B : Set Bool) (hB : MeasurableSet B) (f : Bool → ℝ) :
    (∫ t in B, f t ∂(coin p)) =
      p * f true * bitMark B true + (1 - p) * f false * bitMark B false := by
  classical
  have hm (t : Bool) : B.indicator f t = f t * bitMark B t := by
    by_cases h : t ∈ B <;> simp [bitMark, h]
  rw [← integral_indicator hB, coin_integral hp, hm true, hm false]
  ring

lemma coin_event {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (B : Set Bool) (hB : MeasurableSet B) :
    (coin p).real B = p * bitMark B true + (1 - p) * bitMark B false := by
  simpa only [integral_const, Measure.real, smul_eq_mul, mul_one,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using
    coin_on hp B hB (fun _ => (1 : ℝ))

lemma coin_true {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (coin p).real {true} = p := by
  rw [coin_event hp _ (measurableSet_singleton true)]
  simp [bitMark]

lemma coin_false {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (coin p).real {false} = 1 - p := by
  rw [coin_event hp _ (measurableSet_singleton false)]
  simp [bitMark]

/-- A binary experiment specifies the probability of `true` on each density
piece. The last three equations are its mass and first-moment identities. -/
structure Trial (D : TwoPiece) where
  lo : ℝ
  hi : ℝ
  rate : ℝ
  post : Bool → ℝ
  lo_mem : lo ∈ Set.Icc (0 : ℝ) 1
  hi_mem : hi ∈ Set.Icc (0 : ℝ) 1
  rate_mem : rate ∈ Set.Icc (0 : ℝ) 1
  total : rate = D.mass * lo + (1 - D.mass) * hi
  moment_true : rate * post true =
    D.mass * lo * D.lowMean + (1 - D.mass) * hi * D.highMean
  moment_false : (1 - rate) * post false =
    D.mass * (1 - lo) * D.lowMean + (1 - D.mass) * (1 - hi) * D.highMean

namespace Trial

/-- Reveal which of the two intervals contains the candidate's value. -/
def reveal (D : TwoPiece) : Trial D where
  lo := 0
  hi := 1
  rate := 1 - D.mass
  post := fun t => if t then D.highMean else D.lowMean
  lo_mem := ⟨le_rfl, zero_le_one⟩
  hi_mem := ⟨zero_le_one, le_rfl⟩
  rate_mem := ⟨sub_nonneg.mpr D.mass_lt.le, sub_le_self _ D.mass_pos.le⟩
  total := by ring
  moment_true := by simp
  moment_false := by simp

/-- A constant signal with posterior equal to the unconditional mean. -/
def silent (D : TwoPiece) : Trial D where
  lo := 0
  hi := 0
  rate := 0
  post := fun _ => D.mass * D.lowMean + (1 - D.mass) * D.highMean
  lo_mem := ⟨le_rfl, zero_le_one⟩
  hi_mem := ⟨le_rfl, zero_le_one⟩
  rate_mem := ⟨le_rfl, zero_le_one⟩
  total := by ring
  moment_true := by ring
  moment_false := by ring

variable {D : TwoPiece} (E : Trial D)

def kernel (v : ℝ) : Measure Bool :=
  if v ≤ D.cut then coin E.lo else coin E.hi

def obs : Measure Bool := coin E.rate

instance obs_probability : IsProbabilityMeasure E.obs := coin_probability E.rate_mem

lemma kernel_probability (v : ℝ) : IsProbabilityMeasure (E.kernel v) := by
  unfold kernel
  split
  · exact coin_probability E.lo_mem
  · exact coin_probability E.hi_mem

lemma kernel_measurable (B : Set Bool) : Measurable (fun v => (E.kernel v).real B) := by
  have he : (fun v => (E.kernel v).real B) =
      (fun v => if v ≤ D.cut then (coin E.lo).real B else (coin E.hi).real B) := by
    funext v
    by_cases h : v ≤ D.cut <;> simp [kernel, h]
  rw [he]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const measurable_const

/-- Verify the full affine Bayes identity on every local signal event. -/
lemma bayes (B : Set Bool) (hB : MeasurableSet B) (b c : ℝ) :
    (∫ t in B, b * E.post t + c ∂E.obs) =
      ∫ v, (b * v + c) * (E.kernel v).real B ∂D.law := by
  have hlo : ∀ v ∈ Set.Ioc 1 D.cut, (E.kernel v).real B = (coin E.lo).real B := by
    intro v hv
    rw [kernel, ite_eq_left hv.2]
  have hhi : ∀ v ∈ Set.Ioc D.cut D.cap, (E.kernel v).real B = (coin E.hi).real B := by
    intro v hv
    rw [kernel, ite_eq_right (not_le.mpr hv.1)]
  have affine (p x l h : ℝ)
      (hm : p = D.mass * l + (1 - D.mass) * h)
      (hx : p * x = D.mass * l * D.lowMean + (1 - D.mass) * h * D.highMean) :
      p * (b * x + c) =
        D.mass * l * (b * D.lowMean + c) +
        (1 - D.mass) * h * (b * D.highMean + c) := by
    calc
      _ = b * (p * x) + c * p := by ring
      _ = _ := by rw [hx, hm]; ring
  have hfalse : 1 - E.rate =
      D.mass * (1 - E.lo) + (1 - D.mass) * (1 - E.hi) := by
    rw [E.total]
    ring
  rw [obs, coin_on E.rate_mem B hB,
    D.test (fun v => (E.kernel v).real B) _ _ hlo hhi b c,
    coin_event E.lo_mem B hB, coin_event E.hi_mem B hB,
    affine E.rate (E.post true) E.lo E.hi E.total E.moment_true,
    affine (1 - E.rate) (E.post false) (1 - E.lo) (1 - E.hi) hfalse E.moment_false]
  ring

end Trial

/-- The gaps are indexed in decreasing order. The distinguished prior
has mean exactly 2 minus s. -/
structure Gaps (m : ℕ) where
  s : ℝ
  d : Fin m → ℝ
  spos : 0 < s
  small : s ≤ 1 / 16
  lower : ∀ i, s ≤ d i
  upper : ∀ i, d i ≤ 1 / 16
  sep : ∀ i j, i < j → 2 * d j ≤ d i

namespace Gaps

variable {m : ℕ}

lemma available (hm : 1 ≤ m) : Nonempty (Gaps m) := by
  obtain ⟨s, d, hs, hl, hu, hsep⟩ := separated_parameters m
  let i : Fin m := ⟨0, hm⟩
  exact ⟨⟨s, d, hs, (hl i).trans (hu i), hl, hu, hsep⟩⟩

variable (G : Gaps m)

lemma dpos (i : Fin m) : 0 < G.d i := G.spos.trans_le (G.lower i)

/-- The distinguished candidate has a small mass s spread over the
lower interval and the remaining mass within s of the upper endpoint. -/
def base : TwoPiece where
  cut := 2 - G.s
  cap := 2
  mass := G.s
  cut_gt := by linarith [G.small]
  cap_gt := by linarith [G.spos]
  mass_pos := G.spos
  mass_lt := by linarith [G.small]
  slope := by
    apply (div_le_div_iff₀ (by linarith [G.small] : 0 < 2 - G.s - 1)
      (by linarith [G.spos] : 0 < 2 - (2 - G.s))).mpr
    linarith [G.small]

/-- Half the challenger's probability lies in the top interval of width d. -/
def rival (i : Fin m) : TwoPiece where
  cut := 2 - 2 * G.d i
  cap := 2 - G.d i
  mass := 1 / 2
  cut_gt := by linarith [G.upper i]
  cap_gt := by linarith [G.dpos i]
  mass_pos := by norm_num
  mass_lt := by norm_num
  slope := by
    apply (div_le_div_iff₀ (by linarith [G.upper i] : 0 < 2 - 2 * G.d i - 1)
      (by linarith [G.dpos i] : 0 < 2 - G.d i - (2 - 2 * G.d i))).mpr
    linarith [G.upper i]

def pieces : Candidate m → TwoPiece
  | none => G.base
  | some i => G.rival i

def prior (a : Candidate m) : Measure ℝ := (G.pieces a).law

lemma endpoint (a : Candidate m) : (G.pieces a).cap = 2 - cost G.d a := by
  cases a <;> simp [pieces, base, rival, cost]

lemma caps : CapSupport G.prior G.d := by
  intro a
  change ∀ᵐ v ∂((G.pieces a).law), 0 ≤ v ∧ v ≤ 2 - cost G.d a
  filter_upwards [(G.pieces a).supported] with v hv
  exact ⟨zero_le_one.trans hv.1, hv.2.trans_eq (G.endpoint a)⟩

/-- All these priors are valid for the same fixed bound V = 2. -/
theorem valid : IsInstance G.prior 2 := by
  intro a
  refine ⟨(G.pieces a).law_probability, ?_, (G.pieces a).mhr⟩
  have hc : 0 ≤ cost G.d a := by
    cases a with
    | none => exact le_rfl
    | some i => exact (G.dpos i).le
  change ∀ᵐ v ∂((G.pieces a).law), v ∈ Set.Icc (1 : ℝ) 2
  filter_upwards [(G.pieces a).supported] with v hv
  exact ⟨hv.1, hv.2.trans ((G.endpoint a).le.trans (sub_le_self _ hc))⟩

lemma base_mean : (∫ v, v ∂(G.prior none)) = 2 - G.s := by
  change (∫ v, v ∂G.base.law) = 2 - G.s
  rw [TwoPiece.mean]
  simp only [TwoPiece.lowMean, TwoPiece.highMean, base]
  ring

lemma base_high : G.base.highMean = 2 - G.s / 2 := by
  simp only [TwoPiece.highMean, base]
  ring

lemma base_drop : G.base.lowMean = G.base.highMean - 1 / 2 := by
  simp only [TwoPiece.lowMean, TwoPiece.highMean, base]
  ring

/-- The bottom interval always generates `true`. We add a random fraction
of the upper interval to give this signal probability s/(4d). -/
def pool (i : Fin m) : ℝ := G.s / (4 * G.d i)

def extra (i : Fin m) : ℝ := (G.pool i - G.s) / (1 - G.s)

lemma pool_mul (i : Fin m) : G.pool i * (4 * G.d i) = G.s := by
  exact div_mul_cancel₀ _ (mul_pos (by norm_num : (0 : ℝ) < 4) (G.dpos i)).ne'

lemma pool_bounds (i : Fin m) : G.s ≤ G.pool i ∧ G.pool i ≤ 1 / 4 := by
  have hd : 0 < 4 * G.d i := mul_pos (by norm_num) (G.dpos i)
  unfold pool
  constructor
  · apply (le_div_iff₀ hd).mpr
    have h : 4 * G.d i ≤ 1 := by linarith [G.upper i]
    exact (mul_le_mul_of_nonneg_left h G.spos.le).trans_eq (mul_one _)
  · apply (div_le_iff₀ hd).mpr
    linarith [G.lower i]

lemma extra_mem (i : Fin m) : G.extra i ∈ Set.Icc (0 : ℝ) 1 := by
  have h : 0 < 1 - G.s := by linarith [G.small]
  unfold extra
  constructor
  · exact div_nonneg (sub_nonneg.mpr (G.pool_bounds i).1) h.le
  · apply (div_le_iff₀ h).mpr
    linarith [(G.pool_bounds i).2]

lemma extra_mul (i : Fin m) : (1 - G.s) * G.extra i = G.pool i - G.s := by
  have h : 0 < 1 - G.s := by linarith [G.small]
  rw [mul_comm, extra, div_mul_cancel₀ _ h.ne']

/-- The randomized local experiment on the distinguished candidate. -/
def baseTrial (i : Fin m) : Trial G.base where
  lo := 1
  hi := G.extra i
  rate := G.pool i
  post := fun t => if t then G.base.highMean - 2 * G.d i else G.base.highMean
  lo_mem := ⟨zero_le_one, le_rfl⟩
  hi_mem := G.extra_mem i
  rate_mem := ⟨G.spos.le.trans (G.pool_bounds i).1,
    (G.pool_bounds i).2.trans (by norm_num)⟩
  total := by
    change G.pool i = G.s * 1 + (1 - G.s) * G.extra i
    rw [G.extra_mul]
    ring
  moment_true := by
    change G.pool i * (G.base.highMean - 2 * G.d i) =
      G.s * 1 * G.base.lowMean + (1 - G.s) * G.extra i * G.base.highMean
    rw [G.extra_mul, G.base_drop]
    calc
      _ = G.pool i * G.base.highMean - G.pool i * (4 * G.d i) / 2 := by ring
      _ = _ := by rw [G.pool_mul]; ring
  moment_false := by
    change (1 - G.pool i) * G.base.highMean =
      G.s * (1 - 1) * G.base.lowMean + (1 - G.s) * (1 - G.extra i) * G.base.highMean
    rw [mul_sub (1 - G.s) 1 (G.extra i), G.extra_mul i]
    ring

/-- Each coordinate uses only its own value. Only the target reveals the
interval containing its value among the challengers. -/
def experiment (i : Fin m) : (a : Candidate m) → Trial (G.pieces a)
  | none => G.baseTrial i
  | some j => if j = i then Trial.reveal (G.rival j) else Trial.silent (G.rival j)

lemma experiment_self (i : Fin m) :
    G.experiment i (some i) = Trial.reveal (G.rival i) := by
  change (if i = i then Trial.reveal (G.rival i) else Trial.silent (G.rival i)) =
    Trial.reveal (G.rival i)
  simp

lemma experiment_other (i j : Fin m) (h : j ≠ i) :
    G.experiment i (some j) = Trial.silent (G.rival j) := by
  change (if j = i then Trial.reveal (G.rival j) else Trial.silent (G.rival j)) =
    Trial.silent (G.rival j)
  rw [ite_eq_right h]

lemma rate_none (i : Fin m) : (G.experiment i none).rate = G.pool i := rfl

lemma rate_self (i : Fin m) : (G.experiment i (some i)).rate = 1 / 2 := by
  rw [G.experiment_self]
  norm_num [Trial.reveal, rival]

def score (i : Fin m) (z : Candidate m → Bool) (a : Candidate m) : ℝ :=
  (G.experiment i a).post (z a)

lemma score_none (i : Fin m) (z : Candidate m → Bool) :
    G.score i z none = if z none then 2 - G.s / 2 - 2 * G.d i else 2 - G.s / 2 := by
  change (if z none then G.base.highMean - 2 * G.d i else G.base.highMean) = _
  rw [G.base_high]

lemma score_self (i : Fin m) (z : Candidate m → Bool) :
    G.score i z (some i) =
      if z (some i) then 2 - 3 * G.d i / 2 else 3 / 2 - G.d i := by
  have hh : (G.rival i).highMean = 2 - 3 * G.d i / 2 := by
    simp only [TwoPiece.highMean, rival]
    ring
  have hl : (G.rival i).lowMean = 3 / 2 - G.d i := by
    simp only [TwoPiece.lowMean, rival]
    ring
  unfold score
  rw [G.experiment_self]
  change (if z (some i) then (G.rival i).highMean else (G.rival i).lowMean) = _
  rw [hh, hl]

lemma score_other (i j : Fin m) (z : Candidate m → Bool) (h : j ≠ i) :
    G.score i z (some j) ≤ 7 / 4 := by
  unfold score
  rw [G.experiment_other i j h]
  change (1 / 2 : ℝ) * (G.rival j).lowMean +
    (1 - 1 / 2) * (G.rival j).highMean ≤ 7 / 4
  simp only [TwoPiece.lowMean, TwoPiece.highMean, rival]
  linarith [G.dpos j]

lemma score_none_lower (i : Fin m) (z : Candidate m → Bool) :
    7 / 4 ≤ G.score i z none := by
  rw [G.score_none]
  split <;> linarith [G.small, G.upper i]

lemma score_self_lower (i : Fin m) (z : Candidate m → Bool) :
    1 ≤ G.score i z (some i) := by
  rw [G.score_self]
  split <;> linarith [G.upper i]

/-- The target is selected precisely on the conjunction of its upper
signal and the distinguished candidate's pooled signal. -/
def pick (i : Fin m) (z : Candidate m → Bool) : Candidate m :=
  if z none = true ∧ z (some i) = true then some i else none

/-- The explicit decision rule is posterior-optimal on every signal vector,
including vectors with zero probability. -/
theorem pick_maximal (i : Fin m) (z : Candidate m → Bool) (a : Candidate m) :
    G.score i z a ≤ G.score i z (pick i z) := by
  have hp : G.score i z none ≤ G.score i z (pick i z) ∧
      G.score i z (some i) ≤ G.score i z (pick i z) := by
    cases h0 : z none <;> cases ht : z (some i) <;>
      simp [pick, h0, ht, G.score_none, G.score_self] <;>
      linarith [G.spos, G.lower i, G.upper i]
  cases a with
  | none => exact hp.1
  | some j =>
    by_cases h : j = i
    · subst j
      exact hp.2
    · exact ((G.score_other i j z h).trans (G.score_none_lower i z)).trans hp.1

/-- The required payoff inequalities reduce to the two signal event
probabilities. This will be applied to the product observation law. -/
theorem necessary_bound {C : ℝ} (D : Fin m → Design G.prior)
    (h0 : ∀ i, 1 - G.pool i ≤ (D i).utility none)
    (ht : ∀ i, G.pool i * (1 / 2) ≤ (D i).utility (some i))
    (hC : 1 ≤ C) (hgood : Simultaneous (feasible G.prior) C) :
    (m : ℝ) ≤ 128 * C := by
  refine factor_bound_for_designs G.d G.spos G.lower G.sep G.caps
    G.base_mean.ge D ?_ ?_ hC hgood
  · intro i
    linarith [h0 i, (G.pool_bounds i).2]
  · intro i
    calc
      G.s = G.pool i * (4 * G.d i) := (G.pool_mul i).symm
      _ = 8 * (G.d i * (G.pool i * (1 / 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ht i) (G.dpos i).le) (by norm_num)

lemma rate_other (i j : Fin m) (h : j ≠ i) :
    (G.experiment i (some j)).rate = 0 := by
  rw [G.experiment_other i j h] <;> rfl



/-- Only the distinguished candidate and the target have random signals.
The other coordinates always send false. -/
def bits (i : Fin m) (t : Bool × Bool) : Candidate m → Bool
  | none => t.1
  | some j => if j = i then t.2 else false

def pairWeight (i : Fin m) (t : Bool × Bool) : ℝ :=
  coinWeight (G.pool i) t.1 * coinWeight (1 / 2) t.2

lemma pair_nonneg (i : Fin m) (t : Bool × Bool) : 0 ≤ G.pairWeight i t := by
  have hp : G.pool i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨G.spos.le.trans (G.pool_bounds i).1, (G.pool_bounds i).2.trans (by norm_num)⟩
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact mul_nonneg (coinWeight_nonneg hp t.1) (coinWeight_nonneg hh t.2)

/-- The four cells have the product weights of the two active experiments. -/
lemma pair_factor (i : Fin m) (g h : Bool → ℝ) :
    (∑ t : Bool × Bool, G.pairWeight i t * (g t.1 * h t.2)) =
      (G.pool i * g true + (1 - G.pool i) * g false) *
        (1 / 2 * h true + (1 - 1 / 2) * h false) := by
  have hu : (Finset.univ : Finset (Bool × Bool)) =
      {(true, true), (true, false), (false, true), (false, false)} := by
    apply Finset.ext
    rintro ⟨x, y⟩
    cases x <;> cases y <;> simp
  rw [hu, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp [pairWeight, coinWeight] <;> ring

lemma pair_total (i : Fin m) : (∑ t, G.pairWeight i t) = 1 := by
  have h := G.pair_factor i (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  ring

/-- The observation law is a measure on the entire signal vector. -/
def signalLaw (i : Fin m) : Measure (Candidate m → Bool) :=
  atomLaw (G.pairWeight i) (bits i)

lemma signal_probability (i : Fin m) : IsProbabilityMeasure (G.signalLaw i) :=
  atomLaw_prob (G.pairWeight i) (bits i) (G.pair_nonneg i) (G.pair_total i)

lemma signal_integrable (i : Fin m) (f : (Candidate m → Bool) → ℝ) :
    Integrable f (G.signalLaw i) :=
  (atomLaw_integral (G.pairWeight i) (bits i) (G.pair_nonneg i) f).1

lemma signal_product (i : Fin m) (f : (Candidate m → Bool) → ℝ)
    (g h : Bool → ℝ) (he : ∀ t, f (bits i t) = g t.1 * h t.2) :
    (∫ z, f z ∂(G.signalLaw i)) =
      (G.pool i * g true + (1 - G.pool i) * g false) *
        (1 / 2 * h true + (1 - 1 / 2) * h false) := by
  calc
    _ = ∑ t, G.pairWeight i t * f (bits i t) :=
      (atomLaw_integral (G.pairWeight i) (bits i) (G.pair_nonneg i) f).2
    _ = ∑ t, G.pairWeight i t * (g t.1 * h t.2) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [he]
    _ = _ := G.pair_factor i g h

/-- Every signal coordinate has exactly the law implied by its local kernel. -/
lemma signal_marginal (i : Fin m) (a : Candidate m) (f : Bool → ℝ) :
    (∫ z, f (z a) ∂(G.signalLaw i)) =
      ∫ t, f t ∂((G.experiment i a).obs) := by
  rw [Trial.obs, coin_integral (G.experiment i a).rate_mem]
  cases a with
  | none =>
    have he := G.signal_product i (fun z => f (z none)) f (fun _ => 1)
      (by intro t; simp [bits])
    rw [he, G.rate_none]
    ring
  | some j =>
    by_cases hj : j = i
    · subst j
      have he := G.signal_product i (fun z => f (z (some i))) (fun _ => 1) f
        (by intro t; simp [bits])
      rw [he, G.rate_self]
      ring
    · have he := G.signal_product i (fun z => f (z (some j)))
        (fun _ => f false) (fun _ => 1) (by intro t; simp [bits, hj])
      rw [he, G.rate_other i j hj]
      ring

lemma signal_on (i : Fin m) (a : Candidate m) (B : Set Bool)
    (hB : MeasurableSet B) (f : Bool → ℝ) :
    (∫ z in (fun z : Candidate m → Bool => z a) ⁻¹' B, f (z a) ∂(G.signalLaw i)) =
      ∫ t in B, f t ∂((G.experiment i a).obs) := by
  let A := (fun z : Candidate m → Bool => z a) ⁻¹' B
  have hπ : Measurable (fun z : Candidate m → Bool => z a) := measurable_pi_apply a
  have hA : MeasurableSet A := hπ hB
  have he : A.indicator (fun z => f (z a)) =
      (fun z : Candidate m → Bool => B.indicator f (z a)) := by
    funext z
    by_cases hz : z a ∈ B <;> simp [A, Set.indicator, hz]
  change (∫ z in A, f (z a) ∂(G.signalLaw i)) = _
  rw [← integral_indicator hA, ← integral_indicator hB, he]
  exact G.signal_marginal i a (B.indicator f)

lemma signal_event (i : Fin m) (a : Candidate m) (B : Set Bool)
    (hB : MeasurableSet B) :
    (G.signalLaw i).real {z | z a ∈ B} =
      (G.experiment i a).rate * bitMark B true +
        (1 - (G.experiment i a).rate) * bitMark B false := by
  have h : (G.signalLaw i).real {z | z a ∈ B} =
      ((G.experiment i a).obs).real B := by
    have he : {z : Candidate m → Bool | z a ∈ B} =
        (fun z : Candidate m → Bool => z a) ⁻¹' B := by
      apply Set.ext
      intro z
      simp only [Set.mem_setOf_eq, Set.mem_preimage]
    rw [he]
    simpa only [integral_const, Measure.real, smul_eq_mul, mul_one,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using
      G.signal_on i a B hB (fun _ => (1 : ℝ))
  rw [h, Trial.obs, coin_event (G.experiment i a).rate_mem B hB]

private lemma prod_split (i : Fin m) (f : Candidate m → ℝ) :
    (∏ a, f a) = f none * (f (some i) * ∏ j ∈ Finset.univ.erase i, f (some j)) := by
  have hu : (Finset.univ : Finset (Candidate m)) =
      insert none ((Finset.univ : Finset (Fin m)).image some) := by
    ext a
    cases a <;> simp
  rw [hu, Finset.prod_insert (by simp), Finset.prod_image some_inj.injOn,
    Finset.mul_prod_erase _ (fun j => f (some j)) (Finset.mem_univ i)]

/-- Factorization holds for products of arbitrary real functions of the
individual signals, including all constant-signal coordinates. -/
lemma product_test (i : Fin m) (f : Candidate m → Bool → ℝ) :
    (∫ z, (∏ a, f a (z a)) ∂(G.signalLaw i)) =
      ∏ a, ((G.experiment i a).rate * f a true +
        (1 - (G.experiment i a).rate) * f a false) := by
  let c := ∏ j ∈ Finset.univ.erase i, f (some j) false
  let R : Candidate m → ℝ := fun a =>
    (G.experiment i a).rate * f a true + (1 - (G.experiment i a).rate) * f a false
  have hL (t : Bool × Bool) :
      (∏ a, f a (bits i t a)) = f none t.1 * (f (some i) t.2 * c) := by
    have hr : (∏ j ∈ Finset.univ.erase i, f (some j) (bits i t (some j))) = c := by
      unfold c
      apply Finset.prod_congr rfl
      intro j hj
      simp [bits, (Finset.mem_erase.mp hj).1]
    rw [prod_split i (fun a => f a (bits i t a)), hr]
    simp [bits]
  have hR : (∏ j ∈ Finset.univ.erase i, R (some j)) = c := by
    unfold c
    apply Finset.prod_congr rfl
    intro j hj
    simp [R, G.rate_other i j (Finset.mem_erase.mp hj).1]
  change _ = ∏ a, R a
  rw [G.signal_product i (fun z => ∏ a, f a (z a)) (f none)
    (fun b => f (some i) b * c) hL, prod_split i R, hR]
  simp only [R, G.rate_none, G.rate_self]
  ring

/-- The full independence identity required of a scheme, proved on every
measurable rectangle of the signal space. -/
lemma signal_independent (i : Fin m) (B : Candidate m → Set Bool)
    (hB : ∀ a, MeasurableSet (B a)) :
    (G.signalLaw i).real {z | ∀ a, z a ∈ B a} =
      ∏ a, (G.signalLaw i).real {z | z a ∈ B a} := by
  classical
  let A : Set (Candidate m → Bool) := {z | ∀ a, z a ∈ B a}
  let f : Candidate m → Bool → ℝ := fun a => bitMark (B a)
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have he : A.indicator (fun _ => (1 : ℝ)) =
      (fun z : Candidate m → Bool => ∏ a, f a (z a)) := by
    funext z
    by_cases hz : z ∈ A
    · have hz' : ∀ a, z a ∈ B a := hz
      have hp : (∏ a, f a (z a)) = 1 := by
        apply Finset.prod_eq_one
        intro a _
        simp [f, bitMark, hz' a]
      rw [hp]
      simp [Set.indicator, hz]
    · have hn : ¬ (∀ a, z a ∈ B a) := hz
      obtain ⟨a, ha⟩ := not_forall.mp hn
      have hp : (∏ b, f b (z b)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ a)
        simp [f, bitMark, ha]
      rw [hp]
      simp [Set.indicator, hz]
  have hi : (G.signalLaw i).real A =
      ∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂(G.signalLaw i) := by
    rw [integral_indicator hA]
    simp only [integral_const, Measure.real, smul_eq_mul, mul_one,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  change (G.signalLaw i).real A = _
  rw [hi, he, G.product_test i f]
  apply Finset.prod_congr rfl
  intro a _
  exact (G.signal_event i a (B a) (hB a)).symm

/-- The receiver uses deterministic tie-breaking in this construction. -/
def winRule (i : Fin m) (a : Candidate m) (z : Candidate m → Bool) : ℝ :=
  if a = pick i z then 1 else 0

lemma winRule_nonneg (i : Fin m) (a : Candidate m) (z : Candidate m → Bool) :
    0 ≤ winRule i a z := by
  unfold winRule
  split <;> norm_num

/-- A complete signaling scheme with independent local experiments,
correct posterior means, and an optimal receiver decision. -/
def targetScheme (i : Fin m) : Scheme G.prior (fun _ => Bool) where
  kernel := fun a => (G.experiment i a).kernel
  kernelProb := fun a => (G.experiment i a).kernel_probability
  kernelMeas := fun a B _ => (G.experiment i a).kernel_measurable B
  law := G.signalLaw i
  lawProb := G.signal_probability i
  independent := G.signal_independent i
  post := fun a => (G.experiment i a).post
  postMeas := by
    intro a B _
    exact (Set.toFinite _).measurableSet
  postInt := fun _ => G.signal_integrable i _
  bayes := by
    intro a B hB b c
    exact (G.signal_on i a B hB (fun t => b * (G.experiment i a).post t + c)).trans
      ((G.experiment i a).bayes B hB b c)
  win := winRule i
  winMeas := by
    intro a B _
    exact (Set.toFinite _).measurableSet
  selection := by
    apply Filter.Eventually.of_forall
    intro z
    refine ⟨fun a => winRule_nonneg i a z, ?_, ?_⟩
    · simp [winRule]
    · intro a ha j
      have he : a = pick i z := by
        by_contra hn
        simp [winRule, hn] at ha
      subst a
      exact G.pick_maximal i z j
  payoffInt := fun _ => G.signal_integrable i _

def target (i : Fin m) : Design G.prior where
  S := fun _ => Bool
  space := fun _ => bitSpace
  run := G.targetScheme i

lemma target_utility (i : Fin m) (a : Candidate m) :
    (G.target i).utility a =
      ∫ z, winRule i a z * G.score i z a ∂(G.signalLaw i) := rfl

/-- Since values are at least one, the winning probability is a lower
bound on utility whenever the corresponding posterior is at least one. -/
lemma win_le_utility (i : Fin m) (a : Candidate m)
    (h : ∀ z, 1 ≤ G.score i z a) :
    (∫ z, winRule i a z ∂(G.signalLaw i)) ≤ (G.target i).utility a := by
  rw [G.target_utility]
  apply integral_mono (G.signal_integrable i _) (G.signal_integrable i _)
  intro z
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (h z) (winRule_nonneg i a z)

lemma target_probability (i : Fin m) :
    (∫ z, winRule i (some i) z ∂(G.signalLaw i)) = G.pool i * (1 / 2) := by
  let f : Bool → ℝ := fun b => if b then 1 else 0
  have h := G.signal_product i (winRule i (some i)) f f (by
    rintro ⟨x, y⟩
    cases x <;> cases y <;> simp [winRule, pick, bits, f])
  simpa [f] using h

lemma base_probability (i : Fin m) :
    (∫ z, winRule i none z ∂(G.signalLaw i)) = 1 - G.pool i * (1 / 2) := by
  have hcompl : winRule i none = fun z => 1 - winRule i (some i) z := by
    funext z
    by_cases h : z none = true ∧ z (some i) = true <;> simp [winRule, pick, h]
  haveI : IsProbabilityMeasure (G.signalLaw i) := G.signal_probability i
  rw [hcompl, integral_sub (integrable_const (1 : ℝ))
    (G.signal_integrable i (winRule i (some i))), G.target_probability i]
  simp [integral_const, Measure.real]

/-- The obstruction now has no hypotheses about the existence or
performance of targeting policies. All of them were constructed above. -/
theorem obstruction {C : ℝ} (hC : 1 ≤ C)
    (hgood : Simultaneous (feasible G.prior) C) : (m : ℝ) ≤ 128 * C := by
  refine G.necessary_bound G.target ?_ ?_ hC hgood
  · intro i
    have h := G.win_le_utility i none (fun z =>
      (show (1 : ℝ) ≤ 7 / 4 by norm_num).trans (G.score_none_lower i z))
    rw [G.base_probability] at h
    linarith only [h, (G.pool_bounds i).1, G.spos]
  · intro i
    have h := G.win_le_utility i (some i) (G.score_self_lower i)
    rw [G.target_probability] at h
    exact h

end Gaps

/-- Every proposed factor fails on some independent continuous MHR
instance with the fixed common value bound V = 2. -/
theorem counterexample_at_two (C : ℝ) (hC : 1 ≤ C) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ μ : Candidate m → Measure ℝ,
      IsInstance μ 2 ∧ ¬ Simultaneous (feasible μ) C := by
  obtain ⟨m, hm⟩ := exists_nat_gt (128 * C)
  have hm' : 1 ≤ m := by
    cases m with
    | zero =>
      simp only [Nat.cast_zero] at hm
      linarith
    | succ k => exact Nat.succ_pos k
  obtain ⟨G⟩ := Gaps.available hm'
  exact ⟨m, hm', G.prior, G.valid, fun hg => (not_le.mpr hm) (G.obstruction hC hg)⟩

end FairSelection

/-- No absolute simultaneous approximation factor exists. -/
theorem resolution : ¬ FairSelection.HasUniversalFactor := by
  rintro ⟨C, hC, h⟩
  obtain ⟨m, hm, μ, hμ, hbad⟩ := FairSelection.counterexample_at_two C hC
  exact hbad (h m hm 2 (by norm_num) μ hμ)

#print axioms resolution

